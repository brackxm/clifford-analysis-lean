/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.LinearSubstitution
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Euler operator on smooth functions, and the smooth `D, X, E, Γ` relations

The polynomial layer has `E = ∑ xᵢ ∂ᵢ`, `DX + XD = −2E − n`, `[E, X] = X`, `[E, D] = −D` and
`Γ = −XD − E` (`Polynomial/PositionDirac.lean`, `Polynomial/OperatorRelations.lean`,
`Polynomial/Angular.lean`).  This file proves them for Clifford-valued functions on `ℝⁿ`
(milestone `B6`), each at the regularity it needs:

* `D(x f) + x D f = −2 E f − n f` (`smoothDirac_smoothPosition_add`) and `E(x f) = x f + x E f`
  (`smoothEuler_smoothPosition`) wherever `f` is differentiable;
* `E(D f) = D(E f) − D f` for `C²` `f` (`smoothEuler_smoothDirac_of_cliffordContDiff`), which needs
  the symmetry of second derivatives;
* `D` and `E` preserve smoothness (`CliffordSmooth.smoothDirac`, `CliffordSmooth.smoothEuler`),
  and `E` is additive and odd at points of differentiability (`smoothEuler_add_apply`,
  `smoothEuler_neg_apply`);
* **Euler's identity** `E f(x) = λ f(x)` for `f` differentiable at `x` and positively
  homogeneous of real degree `λ` along the ray through `x` (`smoothEuler_eq_smul_of_homogeneous`)
  — the step the polynomial layer gets for free from `MvPolynomial.IsHomogeneous`, here for any
  real, in particular negative, degree, through the derivative of `t ↦ g(t x)` at `t = 1`
  (`DifferentiableAt.hasDerivAt_comp_smul_one`);
* hence, for `f` monogenic at `x` and homogeneous of degree `λ`, `Γ f = −λ f` and
  `D(x f) = −(2λ + n) f` (`smoothAngular_eq_of_homogeneous`,
  `smoothDirac_smoothPosition_of_homogeneous`).

Euler's identity and its two consequences use homogeneity only for `t` near `1`
(`smoothEuler_eq_smul_of_eventually_homogeneous` and its companions).  The last section states
every relation on an open set `Ω` for `f` smooth only on `Ω` and homogeneous only as far as `Ω`
reaches: `[E, D] = −D` on `Ω` (`CliffordSmoothOn.smoothEuler_smoothDirac_eqOn`, and at `C²`
`CliffordContDiffOn.smoothEuler_smoothDirac_eqOn`) through a local extension, and `E f = λ f`,
`Γ f = −λ f`, `D(x f) = −(2λ + n) f` on `Ω`
(`CliffordSmoothOn.smoothEuler_eqOn_smul`, `SmoothMonogenicOnNhd.smoothAngular_eqOn`,
`SmoothMonogenicOnNhd.smoothDirac_smoothPosition_eqOn`).

The homogeneous consequences are what `Spherical/OuterMonogenic.lean` applies to the outer spherical monogenics,
whose degree `−(k + n − 1)` is negative.  References: the relations are [DSS92, II.1.12.1,
(1.39) and Proposition 1, pp. 215–216], read as in the polynomial files.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The Euler operator `E f (x) = ∑ᵢ xᵢ ∂ᵢ f (x)` on Clifford-valued functions. -/
def smoothEuler (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => ∑ i, x i • smoothPartial i f x

/-- `eᵢ x + x eᵢ = −2 xᵢ`, the polar form of the quadratic form. -/
theorem ι_standardBasisVector_mul_ι_add (x : EuclideanPoint n) (i : Fin n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) x +
      CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (-2 * x i) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) x
    (standardBasisVector i)
  rw [polar_euclideanQuadraticForm_standardBasisVector] at h
  rw [← h, add_comm]

/-- **`D(x f) + x D f = −2 E f − n f`** at every point where `f` is differentiable: the smooth
form of `polynomialDirac_polynomialPosition_anticomm` (`Polynomial/PositionDirac.lean`). -/
theorem smoothDirac_smoothPosition_add {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (smoothPosition f) x +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x * smoothDirac f x =
      -((2 : ℝ) • smoothEuler f x) - (n : ℝ) • f x := by
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x
  set e : Fin n → EuclideanCliffordAlgebra n := fun i =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) with he
  have hterm : ∀ i, e i • smoothPartial i (smoothPosition f) x + X * (e i • smoothPartial i f x) =
      -((2 * x i) • smoothPartial i f x) - f x := by
    intro i
    rw [smoothPartial_smoothPosition i hf, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc,
      ← mul_assoc, ← mul_assoc]
    have hsq : e i * e i = -1 := euclideanCliffordGenerator_sq i
    have hsw : e i * X = algebraMap ℝ (EuclideanCliffordAlgebra n) (-2 * x i) - X * e i := by
      rw [← ι_standardBasisVector_mul_ι_add x i]; abel
    rw [hsq, hsw, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    simp only [neg_mul, one_mul, neg_smul]
    abel
  simp only [smoothDirac, smoothEuler, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp only [smul_smul, Nat.cast_smul_eq_nsmul]

/-- The coordinates of `E f (x)` are the derivative of the coordinates of `f` in the direction
`x`. -/
theorem cliffordCoordinates_smoothEuler_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    euclideanCliffordCoordinateEquiv n (smoothEuler f x) =
      fderiv ℝ (cliffordCoordinates f) x x := by
  have hx : x = ∑ i, x i • standardBasisVector i := by
    funext j
    simp [standardBasisVector, Pi.single_apply]
  set L := fderiv ℝ (cliffordCoordinates f) x
  conv_rhs => rw [hx]
  rw [smoothEuler, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, ← cliffordCoordinates_apply,
    cliffordCoordinates_smoothPartial_apply i f x hf]

/-- **The derivative along the ray**: for `g` differentiable at `x`, `t ↦ g(t x)` has derivative
`Dg(x) x` at `t = 1`. -/
theorem DifferentiableAt.hasDerivAt_comp_smul_one {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {x : E}
    (hg : DifferentiableAt ℝ g x) : HasDerivAt (fun t : ℝ => g (t • x)) (fderiv ℝ g x x) 1 :=
  hg.hasFDerivAt.comp_hasDerivAt_of_eq 1
    (((hasDerivAt_id (1 : ℝ)).smul_const x).congr_deriv (one_smul ℝ x)) (by rw [one_smul])

/-- **Euler's identity, locally**: if `f (t x) = t^λ f (x)` for `t` near `1` and `f` is
differentiable at `x`, then `E f (x) = λ f (x)`.  Only the germ of `t ↦ f (t x)` at `t = 1` is
used, so this is the form that applies on an open set. -/
theorem smoothEuler_eq_smul_of_eventually_homogeneous
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {lam : ℝ} {x : EuclideanPoint n}
    (hhom : ∀ᶠ t in nhds (1 : ℝ), f (t • x) = t ^ lam • f x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler f x = lam • f x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [cliffordCoordinates_smoothEuler_apply hf, map_smul]
  set c := cliffordCoordinates f
  have h1 : HasDerivAt (fun t : ℝ => c (t • x)) (fderiv ℝ c x x) 1 :=
    DifferentiableAt.hasDerivAt_comp_smul_one hf
  have h2 : HasDerivAt (fun t : ℝ => t ^ lam • c x) ((lam * 1 ^ (lam - 1)) • c x) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).smul_const (c x)
  have heq : (fun t : ℝ => c (t • x)) =ᶠ[nhds 1] fun t => t ^ lam • c x := by
    filter_upwards [hhom] with t ht
    simp only [c, cliffordCoordinates_apply, ht, map_smul]
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  rw [this, Real.one_rpow, mul_one]
  rfl

/-- Homogeneity along the whole ray gives it near `t = 1`. -/
theorem eventually_homogeneous_of_forall {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {lam : ℝ} {x : EuclideanPoint n} (hhom : ∀ t : ℝ, 0 < t → f (t • x) = t ^ lam • f x) :
    ∀ᶠ t in nhds (1 : ℝ), f (t • x) = t ^ lam • f x := by
  filter_upwards [Ioi_mem_nhds one_pos] with t ht
  exact hhom t ht

/-- **Euler's identity** for a function positively homogeneous of real degree `λ` along the ray
through `x`, and differentiable at `x`: `E f (x) = λ f (x)`. -/
theorem smoothEuler_eq_smul_of_homogeneous {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {lam : ℝ} {x : EuclideanPoint n} (hhom : ∀ t : ℝ, 0 < t → f (t • x) = t ^ lam • f x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler f x = lam • f x :=
  smoothEuler_eq_smul_of_eventually_homogeneous (eventually_homogeneous_of_forall hhom) hf

/-- **`[E, X] = X`**: `E(x f) = x f + x E f` wherever `f` is differentiable. -/
theorem smoothEuler_smoothPosition {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler (smoothPosition f) x =
      CliffordAlgebra.ι (euclideanQuadraticForm n) x * f x +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x * smoothEuler f x := by
  simp only [smoothEuler, smoothPartial_smoothPosition _ hf, smul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_smul_comm]
  congr 1
  rw [ι_eq_sum_smul_generator x, Finset.sum_mul]
  simp_rw [smul_mul_assoc]

/-! ### The angular operator -/

/-- The angular operator `Γ f = −x D f − E f` on smooth functions, the smooth form of
`polynomialAngular` ([DSS92, II.1.12.1, (1.39)(iv), p. 215]: `x ∂ₓ = −r ∂_r − Γ`). -/
def smoothAngular (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => -(CliffordAlgebra.ι (euclideanQuadraticForm n) x * smoothDirac f x) - smoothEuler f x

/-- **A function monogenic at `x` and positively homogeneous of degree `λ` along the ray is a
`Γ`-eigenfunction there, with eigenvalue `−λ`.** -/
theorem smoothAngular_eq_of_eventually_homogeneous
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {lam : ℝ} {x : EuclideanPoint n}
    (hhom : ∀ᶠ t in nhds (1 : ℝ), f (t • x) = t ^ lam • f x) (hf : SmoothMonogenicAt f x) :
    smoothAngular f x = -(lam • f x) := by
  rw [smoothAngular, hf.2, mul_zero, neg_zero, zero_sub,
    smoothEuler_eq_smul_of_eventually_homogeneous hhom (hf.1.differentiableAt (by simp))]

/-- The ray form of `smoothAngular_eq_of_eventually_homogeneous`. -/
theorem smoothAngular_eq_of_homogeneous {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {lam : ℝ} {x : EuclideanPoint n} (hhom : ∀ t : ℝ, 0 < t → f (t • x) = t ^ lam • f x)
    (hf : SmoothMonogenicAt f x) :
    smoothAngular f x = -(lam • f x) :=
  smoothAngular_eq_of_eventually_homogeneous (eventually_homogeneous_of_forall hhom) hf

/-- **`D(x f) = −(2λ + n) f`** for `f` monogenic at `x` and positively homogeneous of degree `λ`
along the ray: the smooth form of `D(x P_k) = −(2k + n) P_k`, now for real `λ`. -/
theorem smoothDirac_smoothPosition_of_eventually_homogeneous
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {lam : ℝ} {x : EuclideanPoint n}
    (hhom : ∀ᶠ t in nhds (1 : ℝ), f (t • x) = t ^ lam • f x) (hf : SmoothMonogenicAt f x) :
    smoothDirac (smoothPosition f) x = -((2 * lam + n) • f x) := by
  have hd := hf.1.differentiableAt (by simp)
  have h := smoothDirac_smoothPosition_add hd
  rw [hf.2, mul_zero, add_zero, smoothEuler_eq_smul_of_eventually_homogeneous hhom hd] at h
  rw [h, smul_smul, add_smul]
  abel

/-- The ray form of `smoothDirac_smoothPosition_of_eventually_homogeneous`. -/
theorem smoothDirac_smoothPosition_of_homogeneous
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {lam : ℝ} {x : EuclideanPoint n} (hhom : ∀ t : ℝ, 0 < t → f (t • x) = t ^ lam • f x)
    (hf : SmoothMonogenicAt f x) :
    smoothDirac (smoothPosition f) x = -((2 * lam + n) • f x) :=
  smoothDirac_smoothPosition_of_eventually_homogeneous (eventually_homogeneous_of_forall hhom) hf

/-! ### `[E, D] = −D` -/

/-- `y ↦ yᵢ g(y)` is `C^k` when `g` is. -/
theorem CliffordContDiff.coord_smul {k : ℕ} (i : Fin n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordContDiff k g) :
    CliffordContDiff k (fun y => y i • g y) := by
  rw [cliffordContDiff_iff] at hg ⊢
  have h : cliffordCoordinates (fun y => y i • g y) = fun y => y i • cliffordCoordinates g y := by
    funext y; simp [cliffordCoordinates_apply, map_smul]
  rw [h]
  exact (contDiff_apply ℝ (fun _ => ℝ) i).smul hg

/-- `y ↦ yᵢ g(y)` is smooth when `g` is. -/
theorem CliffordSmooth.coord_smul (i : Fin n) {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordSmooth g) : CliffordSmooth (fun y => y i • g y) := by
  rw [cliffordSmooth_iff] at hg ⊢
  have h : cliffordCoordinates (fun y => y i • g y) = fun y => y i • cliffordCoordinates g y := by
    funext y; simp [cliffordCoordinates_apply, map_smul]
  rw [h]
  exact (contDiff_apply ℝ (fun _ => ℝ) i).smul hg

/-- `y ↦ yᵢ g(y)` is smooth on `Ω` when `g` is. -/
theorem CliffordSmoothOn.coord_smul {Ω : Set (EuclideanPoint n)} (i : Fin n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g Ω) :
    CliffordSmoothOn (fun y => y i • g y) Ω := by
  rw [cliffordSmoothOn_iff] at hg ⊢
  have h : cliffordCoordinates (fun y => y i • g y) = fun y => y i • cliffordCoordinates g y := by
    funext y; simp [cliffordCoordinates_apply, map_smul]
  rw [h]
  exact (contDiff_apply ℝ (fun _ => ℝ) i).contDiffOn.smul hg

/-- `∂ⱼ (yᵢ g) = δᵢⱼ g + xᵢ ∂ⱼ g`. -/
theorem smoothPartial_coord_smul_apply (i j : Fin n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothPartial j (fun y => y i • g y) x =
      standardBasisVector j i • g x + x i • smoothPartial j g x := by
  let T : EuclideanPoint n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
    (LinearMap.proj i).smulRight (1 : EuclideanCliffordAlgebra n)
  have hT : (fun y => y i • g y) = fun y => T y * g y := by
    funext y; simp [T]
  rw [hT, smoothPartial_linearMul_apply j T hg]
  simp [T]

/-- The Euler operator lowers the regularity by one: `E f` is `C^k` for `f` `C^(k+1)`. -/
theorem CliffordContDiff.smoothEuler {k : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiff (k + 1) f) : CliffordContDiff k (CliffordAnalysis.smoothEuler f) := by
  have h : CliffordAnalysis.smoothEuler f =
      fun y => ∑ i, y i • CliffordAnalysis.smoothPartial i f y := rfl
  rw [h, cliffordContDiff_iff]
  have hc : cliffordCoordinates (fun y => ∑ i, y i • CliffordAnalysis.smoothPartial i f y) =
      fun y => ∑ i, cliffordCoordinates (fun z => z i • CliffordAnalysis.smoothPartial i f z) y := by
    funext y; simp [cliffordCoordinates_apply, map_sum]
  rw [hc]
  exact ContDiff.sum fun i _ => ((hf.smoothPartial i).coord_smul i : _)

/-- **`[E, D] = −D`** on `C²` functions: `E(D f) = D(E f) − D f`, by the symmetry of the second
derivatives (`smoothPartial_comm_of_cliffordContDiff`). -/
theorem smoothEuler_smoothDirac_of_cliffordContDiff
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (x : EuclideanPoint n) :
    smoothEuler (smoothDirac f) x = smoothDirac (smoothEuler f) x - smoothDirac f x := by
  have hE : smoothEuler f = fun y => ∑ i, y i • smoothPartial i f y := rfl
  have hf1 : ∀ i, CliffordContDiff 1 (smoothPartial i f) := fun i =>
    CliffordContDiff.smoothPartial (k := 1) hf i
  have hDE : ∀ j, smoothPartial j (smoothEuler f) x =
      smoothPartial j f x + ∑ i, x i • smoothPartial i (smoothPartial j f) x := by
    intro j
    have hsum := smoothPartial_sum_of_cliffordContDiff j Finset.univ
      (g := fun i y => y i • smoothPartial i f y) fun i _ => (hf1 i).coord_smul i
    rw [hE, hsum]
    have hd := fun i => ((hf1 i : ContDiff ℝ 1 _).differentiable (by simp)) x
    simp only [smoothPartial_coord_smul_apply _ _ (hd _), Finset.sum_add_distrib]
    have h1 : ∑ i, standardBasisVector j i • smoothPartial i f x = smoothPartial j f x := by
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [standardBasisVector, hb])
        (by simp)]
      simp [standardBasisVector]
    have h2 : ∑ i, x i • smoothPartial j (smoothPartial i f) x =
        ∑ i, x i • smoothPartial i (smoothPartial j f) x :=
      Finset.sum_congr rfl fun i _ => by rw [smoothPartial_comm_of_cliffordContDiff j i hf]
    rw [h1, h2]
  simp only [smoothEuler, smoothPartial_smoothDirac_of_cliffordContDiff _ hf, smoothDirac, hDE,
    smul_add, Finset.sum_add_distrib, add_sub_cancel_left, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm]

/-- **`[E, D] = −D`** on smooth functions: `E(D f) = D(E f) − D f`. -/
theorem smoothEuler_smoothDirac {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (x : EuclideanPoint n) :
    smoothEuler (smoothDirac f) x = smoothDirac (smoothEuler f) x - smoothDirac f x :=
  smoothEuler_smoothDirac_of_cliffordContDiff (hf.cliffordContDiff 2) x

/-- `D` preserves smoothness. -/
theorem CliffordSmooth.smoothDirac {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) : CliffordSmooth (CliffordAnalysis.smoothDirac f) :=
  CliffordSmooth.sum Finset.univ fun i _ => (hf.smoothPartial i).clifford_smul _

/-- `E` preserves smoothness. -/
theorem CliffordSmooth.smoothEuler {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) : CliffordSmooth (CliffordAnalysis.smoothEuler f) := by
  have h : ∀ k : ℕ, CliffordContDiff k (CliffordAnalysis.smoothEuler f) := fun k =>
    (hf.cliffordContDiff (k + 1)).smoothEuler
  exact contDiff_infty.2 fun k => h k

/-- `E` is additive at points of differentiability. -/
theorem smoothEuler_add_apply {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothEuler (fun y => f y + g y) x = smoothEuler f x + smoothEuler g x := by
  have hfg : DifferentiableAt ℝ (cliffordCoordinates fun y => f y + g y) x := by
    rw [cliffordCoordinates_add]; exact hf.add hg
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [cliffordCoordinates_smoothEuler_apply hfg, map_add, cliffordCoordinates_smoothEuler_apply hf,
    cliffordCoordinates_smoothEuler_apply hg, cliffordCoordinates_add, fderiv_add hf hg]
  rfl

/-- `E` commutes with negation at points of differentiability. -/
theorem smoothEuler_neg_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler (fun y => -f y) x = -smoothEuler f x := by
  have hn : DifferentiableAt ℝ (cliffordCoordinates fun y => -f y) x := by
    rw [cliffordCoordinates_neg]; exact hf.neg
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [cliffordCoordinates_smoothEuler_apply hn, map_neg, cliffordCoordinates_smoothEuler_apply hf,
    cliffordCoordinates_neg, fderiv_neg]
  rfl

/-! ### On an open set

The relations above for a function smooth only on an open set `Ω`, and homogeneous only as far
as `Ω` reaches.  `[E, D] = −D` is the one that needed global smoothness; it is transported from
a smooth extension (`CliffordSmoothOn.exists_cliffordSmooth_eventuallyEq`) by the locality of
`E` and `D`. -/

section OpenSet

variable {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}

/-- The Euler operator only sees the germ of its argument. -/
theorem smoothEuler_congr_of_eventuallyEq {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (h : f =ᶠ[nhds x] g) : smoothEuler f x = smoothEuler g x :=
  Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq i h]

/-- **`DX + XD = −2E − n` on `Ω`**, for `f` smooth on `Ω`. -/
theorem CliffordSmoothOn.smoothDirac_smoothPosition_add_eqOn (hf : CliffordSmoothOn f Ω)
    (hΩ : IsOpen Ω) :
    Set.EqOn (fun x => smoothDirac (smoothPosition f) x +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x * smoothDirac f x)
      (fun x => -((2 : ℝ) • smoothEuler f x) - (n : ℝ) • f x) Ω := fun _ hx =>
  smoothDirac_smoothPosition_add ((hf.cliffordSmoothAt hΩ hx).differentiableAt (by simp))

/-- **`[E, X] = X` on `Ω`**, for `f` smooth on `Ω`. -/
theorem CliffordSmoothOn.smoothEuler_smoothPosition_eqOn (hf : CliffordSmoothOn f Ω)
    (hΩ : IsOpen Ω) :
    Set.EqOn (smoothEuler (smoothPosition f))
      (fun x => CliffordAlgebra.ι (euclideanQuadraticForm n) x * f x +
        CliffordAlgebra.ι (euclideanQuadraticForm n) x * smoothEuler f x) Ω := fun _ hx =>
  smoothEuler_smoothPosition ((hf.cliffordSmoothAt hΩ hx).differentiableAt (by simp))

/-- **`[E, D] = −D` on `Ω`**: `E(D f) = D(E f) − D f` for `f` smooth only on the open set `Ω`. -/
theorem CliffordSmoothOn.smoothEuler_smoothDirac_eqOn (hf : CliffordSmoothOn f Ω)
    (hΩ : IsOpen Ω) :
    Set.EqOn (smoothEuler (smoothDirac f))
      (fun x => smoothDirac (smoothEuler f) x - smoothDirac f x) Ω := by
  intro x hx
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hD : smoothDirac f =ᶠ[nhds x] smoothDirac g := by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothDirac_congr_of_eventuallyEq hy
  have hE : smoothEuler f =ᶠ[nhds x] smoothEuler g := by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothEuler_congr_of_eventuallyEq hy
  change smoothEuler (smoothDirac f) x = smoothDirac (smoothEuler f) x - smoothDirac f x
  rw [smoothEuler_congr_of_eventuallyEq hD, smoothDirac_congr_of_eventuallyEq hE,
    smoothDirac_congr_of_eventuallyEq hfg, smoothEuler_smoothDirac hg x]

/-- **`[E, D] = −D` on `Ω` at `C²`**: `E(D f) = D(E f) − D f` for `f` only `C²` on the open set
`Ω`, transported from a local `C²` extension. -/
theorem CliffordContDiffOn.smoothEuler_smoothDirac_eqOn (hf : CliffordContDiffOn 2 f Ω)
    (hΩ : IsOpen Ω) :
    Set.EqOn (smoothEuler (smoothDirac f))
      (fun x => smoothDirac (smoothEuler f) x - smoothDirac f x) Ω := by
  intro x hx
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordContDiff_eventuallyEq hΩ hx
  have hD : smoothDirac f =ᶠ[nhds x] smoothDirac g := by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothDirac_congr_of_eventuallyEq hy
  have hE : smoothEuler f =ᶠ[nhds x] smoothEuler g := by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothEuler_congr_of_eventuallyEq hy
  change smoothEuler (smoothDirac f) x = smoothDirac (smoothEuler f) x - smoothDirac f x
  rw [smoothEuler_congr_of_eventuallyEq hD, smoothDirac_congr_of_eventuallyEq hE,
    smoothDirac_congr_of_eventuallyEq hfg, smoothEuler_smoothDirac_of_cliffordContDiff hg x]

/-- Homogeneity within an open set holds near `t = 1`: if `f (t y) = t^λ f (y)` whenever `y` and
`t y` lie in `Ω`, then for `x ∈ Ω` the identity holds for all `t` near `1`. -/
theorem eventually_homogeneous_of_homogeneousOn {lam : ℝ} (hΩ : IsOpen Ω)
    (hhom : ∀ y ∈ Ω, ∀ t : ℝ, 0 < t → t • y ∈ Ω → f (t • y) = t ^ lam • f y)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    ∀ᶠ t in nhds (1 : ℝ), f (t • x) = t ^ lam • f x := by
  have hcont : Filter.Tendsto (fun t : ℝ => t • x) (nhds 1) (nhds x) := by
    have h : Continuous fun t : ℝ => t • x := continuous_id.smul continuous_const
    simpa using h.tendsto (1 : ℝ)
  filter_upwards [Ioi_mem_nhds one_pos, hcont.eventually (hΩ.mem_nhds hx)] with t ht htx
  exact hhom x hx t ht htx

/-- **Euler's identity on `Ω`**: `E f = λ f` on an open set where `f` is smooth and
homogeneous of real degree `λ`. -/
theorem CliffordSmoothOn.smoothEuler_eqOn_smul (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    {lam : ℝ} (hhom : ∀ y ∈ Ω, ∀ t : ℝ, 0 < t → t • y ∈ Ω → f (t • y) = t ^ lam • f y) :
    Set.EqOn (smoothEuler f) (lam • f) Ω := fun _ hx =>
  smoothEuler_eq_smul_of_eventually_homogeneous (eventually_homogeneous_of_homogeneousOn hΩ hhom hx)
    ((hf.cliffordSmoothAt hΩ hx).differentiableAt (by simp))

/-- **`Γ f = −λ f` on `Ω`** for `f` monogenic on the open set `Ω` and homogeneous of degree `λ`
there. -/
theorem SmoothMonogenicOnNhd.smoothAngular_eqOn (hf : SmoothMonogenicOnNhd f Ω) (hΩ : IsOpen Ω)
    {lam : ℝ} (hhom : ∀ y ∈ Ω, ∀ t : ℝ, 0 < t → t • y ∈ Ω → f (t • y) = t ^ lam • f y) :
    Set.EqOn (smoothAngular f) (-(lam • f)) Ω := fun _ hx =>
  smoothAngular_eq_of_eventually_homogeneous (eventually_homogeneous_of_homogeneousOn hΩ hhom hx)
    (hf _ hx)

/-- **`D(x f) = −(2λ + n) f` on `Ω`** for `f` monogenic on the open set `Ω` and homogeneous of
degree `λ` there. -/
theorem SmoothMonogenicOnNhd.smoothDirac_smoothPosition_eqOn (hf : SmoothMonogenicOnNhd f Ω)
    (hΩ : IsOpen Ω) {lam : ℝ}
    (hhom : ∀ y ∈ Ω, ∀ t : ℝ, 0 < t → t • y ∈ Ω → f (t • y) = t ^ lam • f y) :
    Set.EqOn (smoothDirac (smoothPosition f)) (-((2 * lam + n) • f)) Ω := fun _ hx =>
  smoothDirac_smoothPosition_of_eventually_homogeneous
    (eventually_homogeneous_of_homogeneousOn hΩ hhom hx) (hf _ hx)

/-- `D f` is smooth on an open set where `f` is. -/
theorem CliffordSmoothOn.smoothDirac {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    CliffordSmoothOn (CliffordAnalysis.smoothDirac f) Ω := by
  have h : ∀ s : Finset (Fin n), CliffordSmoothOn (fun x => ∑ i ∈ s,
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        CliffordAnalysis.smoothPartial i f x) Ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using cliffordSmoothOn_const (0 : EuclideanCliffordAlgebra n) Ω
    | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact ((hf.smoothPartial hΩ i).clifford_smul _).add ih
  exact h Finset.univ

/-- A function smooth on an open set is differentiable there. -/
theorem CliffordSmoothOn.differentiableAt {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) {x : EuclideanPoint n}
    (hx : x ∈ Ω) : DifferentiableAt ℝ (cliffordCoordinates f) x :=
  ((hf.cliffordSmoothAt hΩ hx).differentiableAt (by simp))

/-- Real multiples keep smoothness. -/
theorem CliffordSmoothOn.real_smul {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hf : CliffordSmoothOn f Ω) (c : ℝ) :
    CliffordSmoothOn (fun y => c • f y) Ω := by
  rw [cliffordSmoothOn_iff] at hf ⊢
  have hc : cliffordCoordinates (fun y => c • f y) = fun y => c • cliffordCoordinates f y := by
    funext y; simp [cliffordCoordinates_apply, map_smul]
  rw [hc]
  exact hf.const_smul c

end OpenSet

end CliffordAnalysis
