/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.FueterSceLocal
public import CliffordAnalysis.CK.RieszSystem
public import CliffordAnalysis.Smooth.CauchyKernel

/-!
# The monogenicity system in special cases: Cauchy–Riemann, and `div f = curl f = 0`

[BDS82, 8.3, pp. 45–47] writes the left monogenicity condition `D f = 0`,
`D = ∑_{i=0}^m eᵢ ∂_{xᵢ}` with `e₀` the identity, in components as the system (8.1) of `2ⁿ`
real first-order equations, and examines it in two special cases:

* `n = m = 1`, `f = f₀e₀ + f₁e₁`: (8.1) reduces to the classical Cauchy–Riemann system
  `∂_{x₀}f₀ − ∂_{x₁}f₁ = 0`, `∂_{x₀}f₁ + ∂_{x₁}f₀ = 0` (p. 46);
* `f(x⃗) = ∑_{i=1}^m eᵢ fᵢ(x⃗)`: the system takes the form `div f = 0`, `curl f = 0` (pp. 46–47).

Both are read here for functions on the CK model `ℝ × EuclideanPoint n` (the source's `ℝ^{m+1}`
with `m = n`), `D` the operator `smoothCKDirac = ∂₀ + ∑ᵢ eᵢ∂ᵢ`, and are derived from one
computation for a paravector-valued `f = f₀ + ∑ᵢ eᵢ fᵢ` with real components differentiable at the
point: `D f = (∂₀f₀ − ∑ᵢ ∂ᵢfᵢ) + ∑ⱼ (∂ⱼf₀ + ∂₀fⱼ) eⱼ + ∑_{i<j} (∂ᵢfⱼ − ∂ⱼfᵢ) eᵢeⱼ`, so `D f = 0` at
the point exactly when the three brackets vanish (`smoothCKDirac_smoothCKParavector_eq_zero_iff`).
This is the smooth, pointwise counterpart of the polynomial Riesz system of
`CK/RieszSystem.lean` (`ckDirac_ckParavectorField_eq_zero_iff`).

## Main results

* `smoothCKDirac_smoothCKParavector_eq_zero_iff` — `D(f₀ + ∑ᵢ eᵢfᵢ) = 0` at a point iff
  `∂₀f₀ = ∑ᵢ ∂ᵢfᵢ`, `∂ⱼf₀ + ∂₀fⱼ = 0` and `∂ᵢfⱼ = ∂ⱼfᵢ` there.
* `smoothCKDirac_cauchyRiemann_eq_zero_iff` — **the Cauchy–Riemann system** [BDS82, 8.3, p. 46],
  `n = m = 1`.
* `smoothCKDirac_vectorField_eq_zero_iff` — **`div f = 0`, `curl f = 0`** [BDS82, 8.3,
  pp. 46–47], for `f(x₀, x⃗) = ∑ᵢ eᵢ fᵢ(x⃗)`; `smoothDirac_vectorField_eq_zero_iff` is the same
  for the Dirac operator `∑ᵢ eᵢ∂ᵢ` of `ℝⁿ`, and `smoothCKMonogenicOnNhd_vectorField_iff` the
  statement on an open set.

## Conventions and deviations

The partial derivatives are Fréchet derivatives in the coordinate directions,
`∂ᵥ g(p) = Dg(p)(ckDirection v)`. The source's `m ≤ n` is taken with `m = n`, the setting of
the CK model; for the vector-field case the source does not say whether `f(x⃗)` is a function on
`ℝ^m` or on `ℝ^{m+1}` independent of `x₀`, and both readings are given. The library's generator
index `0 : Fin 1` is the source's `e₁` in the case `n = m = 1`. "`curl f = 0`" is read as
`∂ᵢfⱼ = ∂ⱼfᵢ` for all `i, j`, the vanishing of the bivector `∑_{i<j} (∂ᵢfⱼ − ∂ⱼfᵢ) eᵢeⱼ`, which for
`m = 3` is the vanishing of the classical curl.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Paravector-valued functions -/

/-- The paravector units `e₀ = 1` (`v = none`) and `eᵢ` (`v = some i`) [BDS82, 8.1, p. 45]. -/
def ckParavectorUnit (v : Option (Fin n)) : EuclideanCliffordAlgebra n :=
  Option.elim v 1 euclideanCliffordGenerator

/-- The coordinate direction of `x_v` in `ℝ × EuclideanPoint n`: `(1, 0)` for `x₀`, `(0, eᵢ)` for
`xᵢ`. -/
def ckDirection (v : Option (Fin n)) : ℝ × EuclideanPoint n :=
  Option.elim v ((1 : ℝ), (0 : EuclideanPoint n)) fun i => ((0 : ℝ), standardBasisVector i)

/-- The paravector-valued function `f₀ + ∑ᵢ eᵢ fᵢ` with real components `f`. -/
def smoothCKParavector (f : Option (Fin n) → ℝ × EuclideanPoint n → ℝ) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => ∑ v, f v p • ckParavectorUnit v

/-- `∂₀(∑ᵥ fᵥ e_v) = ∑ᵥ (∂₀fᵥ) e_v` at a point where the components are differentiable. -/
theorem smoothCKTimeDerivative_smoothCKParavector {f : Option (Fin n) → ℝ × EuclideanPoint n → ℝ}
    {p : ℝ × EuclideanPoint n} (hf : ∀ v, DifferentiableAt ℝ (f v) p) :
    smoothCKTimeDerivative (smoothCKParavector f) p =
      ∑ v, fderiv ℝ (f v) p (ckDirection none) • ckParavectorUnit v := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  funext s
  have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint n)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hv : ∀ v, HasDerivAt (fun t : ℝ => f v (t, p.2)) (fderiv ℝ (f v) p (ckDirection none))
      p.1 := fun v => by
    have h : HasFDerivAt (f v) (fderiv ℝ (f v) p) (p.1, p.2) := (hf v).hasFDerivAt
    exact h.comp_hasDerivAt p.1 hl
  have hs : HasDerivAt
      (fun t : ℝ => ∑ v, f v (t, p.2) * euclideanCliffordCoordinateEquiv n (ckParavectorUnit v) s)
      (∑ v, fderiv ℝ (f v) p (ckDirection none) *
        euclideanCliffordCoordinateEquiv n (ckParavectorUnit v) s) p.1 :=
    HasDerivAt.fun_sum fun v _ => (hv v).mul_const _
  simp only [smoothCKParavector, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact hs.deriv

/-- `D(∑ᵥ fᵥ e_v) = ∑ᵢ ∑ᵥ (∂ᵢfᵥ) eᵢ e_v` for the spatial operator, at a point where the
components are differentiable. -/
theorem smoothCKSpatialDirac_smoothCKParavector {f : Option (Fin n) → ℝ × EuclideanPoint n → ℝ}
    {p : ℝ × EuclideanPoint n} (hf : ∀ v, DifferentiableAt ℝ (f v) p) :
    smoothCKSpatialDirac (smoothCKParavector f) p =
      ∑ i, ∑ v, fderiv ℝ (f v) p (ckDirection (some i)) •
        (euclideanCliffordGenerator i * ckParavectorUnit v) := by
  rw [smoothCKSpatialDirac, smoothDirac]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hl : HasDerivAt (fun t : ℝ => (p.1, Function.update p.2 i t))
      ((0 : ℝ), standardBasisVector i) (p.2 i) :=
    (hasDerivAt_const (p.2 i) p.1).prodMk (hasDerivAt_update p.2 i (p.2 i))
  have hv : ∀ v, HasDerivAt (fun t : ℝ => f v (p.1, Function.update p.2 i t))
      (fderiv ℝ (f v) p (ckDirection (some i))) (p.2 i) := fun v => by
    have h : HasFDerivAt (f v) (fderiv ℝ (f v) p) (p.1, Function.update p.2 i (p.2 i)) := by
      rw [Function.update_eq_self]; exact (hf v).hasFDerivAt
    exact h.comp_hasDerivAt (p.2 i) hl
  have h := smoothPartial_sum_smul_apply i p.2 (fun v y => f v (p.1, y))
    (fun v => fderiv ℝ (f v) p (ckDirection (some i))) ckParavectorUnit hv
  simp only [smoothCKParavector]
  rw [h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [smul_comm, smul_eq_mul]
  rfl

/-! ### The coefficients of `a + ∑ⱼ bⱼ eⱼ + ∑ᵢⱼ cᵢⱼ eᵢeⱼ` -/

/-- `a + ∑ⱼ bⱼ eⱼ + ∑ᵢⱼ cᵢⱼ eᵢeⱼ = 0` iff `a = ∑ᵢ cᵢᵢ`, every `bⱼ = 0` and `c` is symmetric: the
coordinates at `∅`, `{j}` and `{i, j}`, `i < j`, are `a − ∑ᵢ cᵢᵢ`, `bⱼ` and `cᵢⱼ − cⱼᵢ`. -/
theorem smul_one_add_sum_add_sum_sum_eq_zero_iff (a : ℝ) (b : Fin n → ℝ)
    (c : Fin n → Fin n → ℝ) :
    a • (1 : EuclideanCliffordAlgebra n) + ∑ j, b j • euclideanCliffordGenerator j +
        ∑ i, ∑ j, c i j • (euclideanCliffordGenerator i * euclideanCliffordGenerator j) = 0 ↔
      a - ∑ i, c i i = 0 ∧ (∀ j, b j = 0) ∧ ∀ i j, c i j = c j i := by
  set B := (euclideanCliffordBasis n).repr
  constructor
  · intro h
    have h0 : B (a • (1 : EuclideanCliffordAlgebra n) + ∑ j, b j • euclideanCliffordGenerator j +
        ∑ i, ∑ j, c i j • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) ∅ =
        a - ∑ i, c i i := by
      simp only [B, map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, euclideanCliffordBasis_repr_one_eq_single,
        euclideanCliffordBasis_repr_generator, euclideanCliffordBasis_repr_generator_mul_empty,
        Finsupp.single_apply, Finset.singleton_ne_empty, ↓reduceIte, smul_eq_mul, mul_one,
        mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_neg, Finset.sum_ite_eq,
        Finset.mem_univ, Finset.sum_neg_distrib, sub_eq_add_neg]
    have h1 : ∀ k, B (a • (1 : EuclideanCliffordAlgebra n) +
        ∑ j, b j • euclideanCliffordGenerator j +
        ∑ i, ∑ j, c i j • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) {k} =
        b k := fun k => by
      simp only [B, map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, euclideanCliffordBasis_repr_one_eq_single,
        euclideanCliffordBasis_repr_generator, euclideanCliffordBasis_repr_generator_mul_singleton,
        Finsupp.single_apply, (Finset.singleton_ne_empty k).symm, Finset.singleton_inj,
        ↓reduceIte, smul_eq_mul, mul_one, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        mul_ite, Finset.sum_ite_eq', Finset.mem_univ]
    have h2 : ∀ k l, k < l → B (a • (1 : EuclideanCliffordAlgebra n) +
        ∑ j, b j • euclideanCliffordGenerator j +
        ∑ i, ∑ j, c i j • (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) {k, l} =
        c k l - c l k := fun k l hkl => by
      have hne : ∀ j : Fin n, ({j} : Finset (Fin n)) ≠ {k, l} := fun j he => by
        have := congrArg Finset.card he
        rw [Finset.card_pair hkl.ne, Finset.card_singleton] at this
        omega
      simp only [B, map_add, map_sum, map_smul, Finsupp.add_apply, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, euclideanCliffordBasis_repr_one_eq_single,
        euclideanCliffordBasis_repr_generator,
        euclideanCliffordBasis_repr_generator_mul_pair _ _ hkl, Finsupp.single_apply, hne,
        (Finset.insert_ne_empty k {l}).symm, ↓reduceIte, smul_eq_mul, mul_zero,
        Finset.sum_const_zero, zero_add, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
        ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq', Finset.mem_univ]
    rw [h, map_zero] at h0 h1 h2
    refine ⟨h0.symm, fun j => (h1 j).symm, fun i j => ?_⟩
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact sub_eq_zero.mp (h2 i j hij).symm
    · rfl
    · exact (sub_eq_zero.mp (h2 j i hij).symm).symm
  · rintro ⟨ha, hb, hc⟩
    have hs := (standardCliffordFrame n).sum_smul_mul_of_symm c hc
    change ∑ i, ∑ j, c i j • (euclideanCliffordGenerator i * euclideanCliffordGenerator j) =
      _ at hs
    rw [hs, Finset.sum_congr rfl fun j _ => by rw [hb j, zero_smul], Finset.sum_const_zero,
      add_zero, Algebra.algebraMap_eq_smul_one, ← sub_eq_add_neg, ← sub_smul, ha, zero_smul]

/-! ### `D` on paravector-valued functions -/

/-- **`D(f₀ + ∑ᵢ eᵢfᵢ)`** [BDS82, 8.3, (8.1), p. 46]: at a point where the components are
differentiable, `D f = ∂₀f₀ + ∑ⱼ (∂ⱼf₀ + ∂₀fⱼ) eⱼ + ∑ᵢⱼ (∂ᵢfⱼ) eᵢeⱼ`. -/
theorem smoothCKDirac_smoothCKParavector {f : Option (Fin n) → ℝ × EuclideanPoint n → ℝ}
    {p : ℝ × EuclideanPoint n} (hf : ∀ v, DifferentiableAt ℝ (f v) p) :
    smoothCKDirac (smoothCKParavector f) p =
      fderiv ℝ (f none) p (ckDirection none) • (1 : EuclideanCliffordAlgebra n) +
        ∑ j, (fderiv ℝ (f none) p (ckDirection (some j)) +
          fderiv ℝ (f (some j)) p (ckDirection none)) • euclideanCliffordGenerator j +
        ∑ i, ∑ j, fderiv ℝ (f (some j)) p (ckDirection (some i)) •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator j) := by
  rw [smoothCKDirac, smoothCKTimeDerivative_smoothCKParavector hf,
    smoothCKSpatialDirac_smoothCKParavector hf]
  simp only [Fintype.sum_option, ckParavectorUnit, Option.elim, mul_one, add_smul,
    Finset.sum_add_distrib]
  abel

/-- **The monogenicity system for a paravector-valued function** [BDS82, 8.3, (8.1), p. 46]:
at a point where the real components are differentiable, `D(f₀ + ∑ᵢ eᵢfᵢ) = 0` iff
`∂₀f₀ − ∑ᵢ ∂ᵢfᵢ = 0`, `∂ⱼf₀ + ∂₀fⱼ = 0` for every `j` and `∂ᵢfⱼ = ∂ⱼfᵢ` for all `i, j`. -/
theorem smoothCKDirac_smoothCKParavector_eq_zero_iff
    {f : Option (Fin n) → ℝ × EuclideanPoint n → ℝ} {p : ℝ × EuclideanPoint n}
    (hf : ∀ v, DifferentiableAt ℝ (f v) p) :
    smoothCKDirac (smoothCKParavector f) p = 0 ↔
      fderiv ℝ (f none) p (ckDirection none) -
          ∑ i, fderiv ℝ (f (some i)) p (ckDirection (some i)) = 0 ∧
        (∀ j, fderiv ℝ (f none) p (ckDirection (some j)) +
          fderiv ℝ (f (some j)) p (ckDirection none) = 0) ∧
        ∀ i j, fderiv ℝ (f (some j)) p (ckDirection (some i)) =
          fderiv ℝ (f (some i)) p (ckDirection (some j)) := by
  rw [smoothCKDirac_smoothCKParavector hf]
  exact smul_one_add_sum_add_sum_sum_eq_zero_iff _ _
    (fun i j => fderiv ℝ (f (some j)) p (ckDirection (some i)))

/-! ### `n = m = 1`: the Cauchy–Riemann system -/

/-- **The Cauchy–Riemann system** [BDS82, 8.3, p. 46]: for `n = m = 1` and `f = f₀ + f₁e₁` with
real components differentiable at `p`, `D f = 0` at `p` iff `∂₀f₀ − ∂₁f₁ = 0` and
`∂₀f₁ + ∂₁f₀ = 0` there. The library's generator `e₀` (index `0 : Fin 1`) is the source's `e₁`. -/
theorem smoothCKDirac_cauchyRiemann_eq_zero_iff {f₀ f₁ : ℝ × EuclideanPoint 1 → ℝ}
    {p : ℝ × EuclideanPoint 1} (h₀ : DifferentiableAt ℝ f₀ p) (h₁ : DifferentiableAt ℝ f₁ p) :
    smoothCKDirac (fun q => f₀ q • (1 : EuclideanCliffordAlgebra 1) +
        f₁ q • euclideanCliffordGenerator 0) p = 0 ↔
      fderiv ℝ f₀ p ((1 : ℝ), (0 : EuclideanPoint 1)) -
          fderiv ℝ f₁ p ((0 : ℝ), standardBasisVector 0) = 0 ∧
        fderiv ℝ f₁ p ((1 : ℝ), (0 : EuclideanPoint 1)) +
          fderiv ℝ f₀ p ((0 : ℝ), standardBasisVector 0) = 0 := by
  set f : Option (Fin 1) → ℝ × EuclideanPoint 1 → ℝ := fun v => Option.elim v f₀ fun _ => f₁
  have hF : (fun q => f₀ q • (1 : EuclideanCliffordAlgebra 1) +
      f₁ q • euclideanCliffordGenerator 0) = smoothCKParavector f := by
    funext q
    simp [smoothCKParavector, ckParavectorUnit, f]
  have hf : ∀ v, DifferentiableAt ℝ (f v) p := by
    rintro (_ | _)
    · exact h₀
    · exact h₁
  rw [hF, smoothCKDirac_smoothCKParavector_eq_zero_iff hf]
  simp only [f, Option.elim, Fin.sum_univ_one, ckDirection, Fin.forall_fin_one, and_true]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [add_comm]; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [add_comm]; exact h2⟩

/-! ### `f(x⃗) = ∑ᵢ eᵢ fᵢ(x⃗)`: `div f = 0` and `curl f = 0` -/

/-- `x₀`-independent vector fields: `D f = (∑ᵢ eᵢ∂ᵢ) f` on each slice, the `∂₀` term vanishing. -/
theorem smoothCKDirac_vectorField (g : Fin n → EuclideanPoint n → ℝ) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (fun q => ∑ i, g i q.2 • euclideanCliffordGenerator i) p =
      smoothDirac (fun y => ∑ i, g i y • euclideanCliffordGenerator i) p.2 := by
  rw [smoothCKDirac, smoothCKSpatialDirac, smoothCKTimeDerivative]
  simp only [deriv_const']
  rw [show (fun _ : Finset (Fin n) => (0 : ℝ)) = 0 from rfl, map_zero, zero_add]

/-- **`div f = 0` and `curl f = 0`** for the Dirac operator `∑ᵢ eᵢ∂ᵢ` of `ℝⁿ` [BDS82, 8.3,
pp. 46–47]: for `f = ∑ᵢ eᵢ fᵢ` with real components differentiable at `x`, `D f = 0` at `x` iff
`∑ᵢ ∂ᵢfᵢ = 0` and `∂ᵢfⱼ = ∂ⱼfᵢ` for all `i, j` there. -/
theorem smoothDirac_vectorField_eq_zero_iff {g : Fin n → EuclideanPoint n → ℝ}
    {x : EuclideanPoint n} (hg : ∀ i, DifferentiableAt ℝ (g i) x) :
    smoothDirac (fun y => ∑ i, g i y • euclideanCliffordGenerator i) x = 0 ↔
      ∑ i, fderiv ℝ (g i) x (standardBasisVector i) = 0 ∧
        ∀ i j, fderiv ℝ (g j) x (standardBasisVector i) =
          fderiv ℝ (g i) x (standardBasisVector j) := by
  set f : Option (Fin n) → ℝ × EuclideanPoint n → ℝ :=
    fun v => Option.elim v (fun _ => 0) fun i q => g i q.2
  have hF : (fun q : ℝ × EuclideanPoint n => ∑ i, g i q.2 • euclideanCliffordGenerator i) =
      smoothCKParavector f := by
    funext q
    simp [smoothCKParavector, ckParavectorUnit, f, Fintype.sum_option]
  have hd : ∀ i, HasFDerivAt (fun q : ℝ × EuclideanPoint n => g i q.2)
      ((fderiv ℝ (g i) x).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n)))
      ((0 : ℝ), x) := fun i =>
    (hg i).hasFDerivAt.comp ((0 : ℝ), x) hasFDerivAt_snd
  have hf : ∀ v, DifferentiableAt ℝ (f v) ((0 : ℝ), x) := by
    rintro (_ | i)
    · exact differentiableAt_const _
    · exact (hd i).differentiableAt
  have h := smoothCKDirac_smoothCKParavector_eq_zero_iff hf
  rw [← hF, smoothCKDirac_vectorField] at h
  rw [h]
  simp only [f, Option.elim, fderiv_fun_const, Pi.zero_apply, zero_apply, (hd _).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ckDirection, zero_sub, neg_eq_zero, map_zero, add_zero, implies_true, true_and]

/-- **`div f = 0` and `curl f = 0`** [BDS82, 8.3, pp. 46–47], in `ℝ^{n+1}`: for
`f(x₀, x⃗) = ∑ᵢ eᵢ fᵢ(x⃗)` with real components differentiable at `x⃗`, `D f = 0` at `(x₀, x⃗)` iff
`∑ᵢ ∂ᵢfᵢ = 0` and `∂ᵢfⱼ = ∂ⱼfᵢ` for all `i, j` at `x⃗`. -/
theorem smoothCKDirac_vectorField_eq_zero_iff {g : Fin n → EuclideanPoint n → ℝ}
    {p : ℝ × EuclideanPoint n} (hg : ∀ i, DifferentiableAt ℝ (g i) p.2) :
    smoothCKDirac (fun q => ∑ i, g i q.2 • euclideanCliffordGenerator i) p = 0 ↔
      ∑ i, fderiv ℝ (g i) p.2 (standardBasisVector i) = 0 ∧
        ∀ i j, fderiv ℝ (g j) p.2 (standardBasisVector i) =
          fderiv ℝ (g i) p.2 (standardBasisVector j) := by
  rw [smoothCKDirac_vectorField]
  exact smoothDirac_vectorField_eq_zero_iff hg

/-- **Monogenic vector fields on an open set** [BDS82, 8.3, pp. 46–47]: for smooth real `fᵢ`, the
function `f(x₀, x⃗) = ∑ᵢ eᵢ fᵢ(x⃗)` is monogenic on an open `Ω ⊆ ℝ^{n+1}` iff `div f = 0` and
`curl f = 0` at every point of `Ω`. -/
theorem smoothCKMonogenicOnNhd_vectorField_iff {g : Fin n → EuclideanPoint n → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) :
    SmoothCKMonogenicOnNhd (fun q => ∑ i, g i q.2 • euclideanCliffordGenerator i) Ω ↔
      ∀ p ∈ Ω, ∑ i, fderiv ℝ (g i) p.2 (standardBasisVector i) = 0 ∧
        ∀ i j, fderiv ℝ (g j) p.2 (standardBasisVector i) =
          fderiv ℝ (g i) p.2 (standardBasisVector j) := by
  have hs : ContDiff ℝ ∞ (ckCoordinates fun q : ℝ × EuclideanPoint n =>
      ∑ i, g i q.2 • euclideanCliffordGenerator i) := by
    have he : (ckCoordinates fun q : ℝ × EuclideanPoint n =>
        ∑ i, g i q.2 • euclideanCliffordGenerator i) = fun q => ∑ i, g i q.2 •
          euclideanCliffordCoordinateEquiv n (euclideanCliffordGenerator i) := by
      funext q
      simp [ckCoordinates, map_sum, map_smul]
    rw [he]
    exact ContDiff.sum fun i _ => ((hg i).comp contDiff_snd).smul contDiff_const
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen hΩ]
  refine ⟨fun h p hp => ?_, fun h => ⟨hs.contDiffOn, fun p hp => ?_⟩⟩
  · exact (smoothCKDirac_vectorField_eq_zero_iff
      fun i => (hg i).differentiable (by simp) p.2).1 (h.2 hp)
  · exact (smoothCKDirac_vectorField_eq_zero_iff
      fun i => (hg i).differentiable (by simp) p.2).2 (h p hp)

/-! ### The Riesz system as a Stein–Weiss system -/

/-- The Stein–Weiss field `F* = (f₀, −f₁, …, −fₙ)` of a paravector-valued `f₀ + ∑ᵢ eᵢfᵢ`. -/
def steinWeissField (f : Option (Fin n) → ℝ × EuclideanPoint n → ℝ) (v : Option (Fin n)) :
    ℝ × EuclideanPoint n → ℝ :=
  Option.elim v (f none) fun i => -f (some i)

/-- **The Riesz system as a Stein–Weiss system** [BDS02, Remark 5 (1)]: `f₀ + ∑ᵢ eᵢfᵢ` is
monogenic at `p` iff `F* = (f₀, −f₁, …, −fₙ)` has `div F* = 0` and `curl F* = 0` there. -/
theorem smoothCKDirac_smoothCKParavector_eq_zero_iff_steinWeiss
    {f : Option (Fin n) → ℝ × EuclideanPoint n → ℝ} {p : ℝ × EuclideanPoint n}
    (hf : ∀ v, DifferentiableAt ℝ (f v) p) :
    smoothCKDirac (smoothCKParavector f) p = 0 ↔
      ∑ v, fderiv ℝ (steinWeissField f v) p (ckDirection v) = 0 ∧
        ∀ v w, fderiv ℝ (steinWeissField f w) p (ckDirection v) =
          fderiv ℝ (steinWeissField f v) p (ckDirection w) := by
  rw [smoothCKDirac_smoothCKParavector_eq_zero_iff hf, Fintype.sum_option]
  simp only [steinWeissField, Option.elim_none, Option.elim_some]
  simp only [fderiv_neg, neg_apply, Finset.sum_neg_distrib, ← sub_eq_add_neg]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun v w => ?_⟩
    rcases v with _ | i <;> rcases w with _ | j <;>
      simp only [Option.elim_none, Option.elim_some, fderiv_neg, neg_apply]
    · have := h2 j; linarith
    · have := h2 i; linarith
    · rw [h3]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun j => ?_, fun i j => ?_⟩
    · have := h2 none (some j)
      simp only [Option.elim_none, Option.elim_some, fderiv_neg, neg_apply] at this
      linarith
    · have := h2 (some i) (some j)
      simp only [Option.elim_some, fderiv_neg, neg_apply] at this
      linarith

end CliffordAnalysis
