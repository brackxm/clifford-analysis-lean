/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import CliffordAnalysis.CKSmooth.Harmonic
public import CliffordAnalysis.CK.HomogeneousDimension

/-!
# The `e₀` identification

The CK model is `Cl_{0,n}`-valued: "monogenic" for a function of `(x₀, x)` means
`(∂₀ + D) F = 0` with `D = ∑ⱼ eⱼ ∂ⱼ` and `e₀` the identity, the convention of
[DSS92, II.0.1.2, (0.10), p. 135] and [BDS82, 8.1 and 8.3, pp. 44–45]. This file formalizes the
identification that makes it monogenicity for the Dirac operator `D_{n+1} = ∑_{i=0}^{n} eᵢ ∂ᵢ`
of `ℝ^{n+1}` with values in `Cl_{0,n+1}`.

* `ckIdentification n : Cl_{0,n} →ₐ Cl_{0,n+1}`, `eⱼ ↦ eⱼ₊₁ e₀`, is mathlib's
  `CliffordAlgebra.toEven` onto the even subalgebra, carried along the isometry
  `(x, r) ↦ (−r, x)`; it is injective (`ckIdentification_injective`), and
  `eⱼ₊₁ = e₀ ψ(eⱼ)` (`ι_succ_eq_ckE0_mul_ckIdentification`).
  The generators `e₀eᵢ` of [DSS92, II.0.1.3, Remark (4.1), p. 138] differ from `ψ(eⱼ)` by a
  sign and intertwine `∂₀ − D` instead.
* **The intertwining** (`smoothDirac_ckIdentification`): for `G = ψ ∘ F ∘ split`,
  `D_{n+1} G(y) = e₀ ψ((∂₀ + D) F(y₀, y₁, …, yₙ))` wherever the coordinates of `F` are
  differentiable.
* Since `e₀² = −1` and `ψ` is injective, `F` is monogenic of `(x₀, x)` at a point, or near a set,
  exactly when `G` is monogenic on `ℝ^{n+1}` there
  (`smoothCKMonogenicAt_iff_smoothMonogenicAt_ckIdentification`,
  `smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification`); for CK polynomials,
  `f ∈ ker (∂₀ + D)` exactly when its realization is monogenic on `ℝ^{n+1}`
  (`mem_ckMonogenicSubmodule_iff_smoothMonogenicOnNhd_ckIdentification`).
* **All of `Cl_{0,n+1}`**: every element is uniquely `ψ(b) + ψ(c) e₀`
  (`exists_ckIdentification_add_mul_ckE0`, `eq_zero_of_ckIdentification_add_mul_ckE0_eq_zero`),
  through `e₀ ψ(b) = ψ(b̂) e₀` and the evenness of `ψ`; so every `Cl_{0,n+1}`-valued `G` on
  `ℝ^{n+1}` is `ψ ∘ F₁ ∘ split + (ψ ∘ F₂ ∘ split) e₀` (`exists_eq_ckIdentification_add`), and `G`
  is monogenic exactly when `F₁` and `F₂` both solve `(∂₀ + D) F = 0`
  (`smoothMonogenicAt_ckIdentification_add_iff`, `smoothMonogenicOnNhd_ckIdentification_add_iff`).
* **The CK extension for the Dirac operator of `ℝ^{n+1}`**
  (`smoothMonogenicOnNhd_ckIdentification_ckExtension`): `ψ(CK g₁) + ψ(CK g₂) e₀` is monogenic on
  `ℝ^{n+1}` with the values `ψ(g₁) + ψ(g₂) e₀` on `{y₀ = 0}` [DSS92, II.0.2.4, Theorem, p. 151],
  and for `n ≥ 1` the only monogenic function on a connected domain with those values on an open
  piece of `{y₀ = 0}` (`eqOn_ckIdentification_ckExtension`) [DSS92, II.0.2.4, Remark (2), p. 152].
* **On CK polynomials, algebraically** (`ckIdentificationPolynomial`, `a ⊗ q ↦ ψ(a) ⊗ q` with
  `x₀ ↦ y₀`, `xⱼ ↦ yⱼ₊₁`): `D_{n+1} Φ(F) = e₀ Φ((∂₀ + D) F)`
  (`polynomialDirac_ckIdentificationPolynomial`), `Φ` is injective, and so `F` is CK-monogenic
  exactly when `Φ(F)` is monogenic on `ℝ^{n+1}`
  (`ckDirac_eq_zero_iff_polynomialDirac_ckIdentificationPolynomial`).
* **Pairs of CK polynomials** (`ckIdentificationPolynomialPair`, `(F, G) ↦ Φ(F) + Φ(G) e₀`): injective,
  with `D_{n+1}` acting as `e₀` times the pair of `(∂₀ + D)`s; on degree-`d` CK-monogenics it is a
  linear equivalence onto the degree-`d` monogenic `Cl_{0,n+1}`-valued polynomials on `ℝ^{n+1}`
  (`homogeneousMonogenicCKIdentificationEquiv`).
* **The Fueter–Sce theorem and Sommen's generalization for `D_{n+1}`**
  (`smoothMonogenicOnNhd_ckIdentification_fueterSce`, `smoothMonogenicOnNhd_ckIdentification_sommen`),
  [DDG23, Theorem 3.2] and [Som00, Theorem 1] carried through `ψ`.
-/

@[expose] public section

open Filter Topology

open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

open CliffordAlgebra.EquivEven in
/-- The isometry `(x, r) ↦ (−r, x)` from `Q_{0,n}(x) − r²` onto `Q_{0,n+1}`. -/
def ckIdentificationIsometry (n : ℕ) :
    (Q' (euclideanQuadraticForm n)).IsometryEquiv (euclideanQuadraticForm (n + 1)) where
  toFun p := Fin.cons (-p.2) p.1
  invFun y := (Fin.tail y, -y 0)
  map_add' p q := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [add_comm]
  map_smul' c p := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  left_inv p := by simp
  right_inv y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Fin.tail]
  map_app' p := by
    simp only [Q'_apply, euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply,
      Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp [smul_eq_mul]
    ring

@[simp]
theorem ckIdentificationIsometry_apply (p : (Fin n → ℝ) × ℝ) :
    ckIdentificationIsometry n p = Fin.cons (-p.2) p.1 :=
  rfl

open CliffordAlgebra.EquivEven in
/-- **The `e₀` identification** `Cl_{0,n} → Cl_{0,n+1}`, `eⱼ ↦ eⱼ₊₁ e₀`: mathlib's
`CliffordAlgebra.toEven` onto the even subalgebra of `Cl(Q_{0,n} − r²)`, carried to `Cl_{0,n+1}` by
`ckIdentificationIsometry`. -/
def ckIdentification (n : ℕ) : EuclideanCliffordAlgebra n →ₐ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
  (CliffordAlgebra.equivOfIsometry (ckIdentificationIsometry n)).toAlgHom.comp
    ((CliffordAlgebra.even (Q' (euclideanQuadraticForm n))).val.comp
      (CliffordAlgebra.toEven (euclideanQuadraticForm n)))

/-- The generator `e₀ = ι(δ₀)` of `Cl_{0,n+1}`. -/
abbrev ckE0 (n : ℕ) : EuclideanCliffordAlgebra (n + 1) :=
  CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector 0)

theorem ckE0_mul_ckE0 : ckE0 n * ckE0 n = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector, map_neg, map_one]

theorem ckIdentification_ι (v : EuclideanPoint n) :
    ckIdentification n (CliffordAlgebra.ι _ v) =
      -(ckE0 n * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (Fin.cons 0 v)) := by
  simp only [ckIdentification, AlgHom.comp_apply, Subalgebra.coe_val,
    CliffordAlgebra.toEven_ι, CliffordAlgebra.EquivEven.e0, CliffordAlgebra.EquivEven.v]
  have hι : ∀ x, (CliffordAlgebra.equivOfIsometry (ckIdentificationIsometry n))
      (CliffordAlgebra.ι _ x) = CliffordAlgebra.ι _ (ckIdentificationIsometry n x) := fun x =>
    CliffordAlgebra.map_apply_ι _ x
  rw [AlgEquiv.coe_toAlgHom, map_mul, LinearMap.comp_apply, hι, hι]
  have h0 : ckIdentificationIsometry n (0, 1) = -standardBasisVector 0 := by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [standardBasisVector, Fin.succ_ne_zero]
  have h1 : ckIdentificationIsometry n (LinearMap.inl ℝ _ ℝ v) = Fin.cons 0 v := by
    simp
  rw [h0, h1, map_neg, neg_mul]

/-- `eⱼ₊₁ = e₀ ψ(eⱼ)`: the spatial generators of `Cl_{0,n+1}` are `e₀` times the identified ones. -/
theorem ι_succ_eq_ckE0_mul_ckIdentification (j : Fin n) :
    CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector j.succ) =
      ckE0 n * ckIdentification n (CliffordAlgebra.ι _ (standardBasisVector j)) := by
  have h : (Fin.cons 0 (standardBasisVector j) : Fin (n + 1) → ℝ) = standardBasisVector j.succ := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [standardBasisVector, (Fin.succ_ne_zero j).symm]
    · by_cases hk : k = j
      · subst hk; simp [standardBasisVector]
      · simp [standardBasisVector, hk, Fin.succ_inj]
  rw [ckIdentification_ι, h, mul_neg, ← mul_assoc, ckE0_mul_ckE0, neg_one_mul, neg_neg]

/-- The `e₀` identification is injective: `toEven` has the left inverse `ofEven`. -/
theorem ckIdentification_injective : Function.Injective (ckIdentification n) := by
  intro a b h
  simp only [ckIdentification, AlgHom.comp_apply] at h
  have h' := Subtype.val_injective ((CliffordAlgebra.equivOfIsometry _).injective h)
  have hl : ∀ x, CliffordAlgebra.ofEven _ (CliffordAlgebra.toEven (euclideanQuadraticForm n) x) = x :=
    fun x => AlgHom.congr_fun (CliffordAlgebra.ofEven_comp_toEven _) x
  rw [← hl a, ← hl b, h']

/-- The splitting `ℝ^{n+1} → ℝ × ℝⁿ`, `y ↦ (y₀, (y₁, …, yₙ))`. -/
noncomputable def ckSplitCLM (n : ℕ) : EuclideanPoint (n + 1) →L[ℝ] ℝ × EuclideanPoint n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => (y 0, Fin.tail y)
      map_add' := fun y z => by ext <;> simp [Fin.tail]
      map_smul' := fun c y => by ext <;> simp [Fin.tail] }

@[simp]
theorem ckSplitCLM_apply (y : EuclideanPoint (n + 1)) : ckSplitCLM n y = (y 0, Fin.tail y) :=
  rfl

theorem ckSplitCLM_standardBasisVector_zero :
    ckSplitCLM n (standardBasisVector 0) = ((1 : ℝ), (0 : EuclideanPoint n)) := by
  ext j
  · simp [standardBasisVector]
  · simp [standardBasisVector, Fin.tail, Fin.succ_ne_zero]

theorem ckSplitCLM_standardBasisVector_succ (j : Fin n) :
    ckSplitCLM n (standardBasisVector j.succ) = ((0 : ℝ), standardBasisVector j) := by
  ext k
  · simp [standardBasisVector, (Fin.succ_ne_zero j).symm]
  · by_cases hk : k = j
    · subst hk; simp [standardBasisVector, Fin.tail]
    · simp [standardBasisVector, Fin.tail, hk, Fin.succ_inj]

/-- `ψ` in coordinates, as a continuous linear map. -/
noncomputable def ckIdentificationCoordinates (n : ℕ) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv (n + 1)).toLinearMap ∘ₗ (ckIdentification n).toLinearMap ∘ₗ
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

/-- **The `e₀` identification intertwines `∂₀ + D` with the Dirac operator of `ℝ^{n+1}`**: for
`G(y) = ψ(F(y₀, y₁, …, yₙ))`, `D_{n+1} G(y) = e₀ ψ((∂₀ + D) F(y₀, …))` at every point where the
coordinates of `F` are differentiable. -/
theorem smoothDirac_ckIdentification {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {y : EuclideanPoint (n + 1)} (hF : DifferentiableAt ℝ (ckCoordinates F) (ckSplitCLM n y)) :
    smoothDirac (fun z => ckIdentification n (F (ckSplitCLM n z))) y =
      ckE0 n * ckIdentification n (smoothCKDirac F (ckSplitCLM n y)) := by
  set e := euclideanCliffordCoordinateEquiv n
  set D := fderiv ℝ (ckCoordinates F) (ckSplitCLM n y)
  set Ψ := ckIdentificationCoordinates n
  have hc : cliffordCoordinates (fun z => ckIdentification n (F (ckSplitCLM n z))) =
      Ψ ∘ ckCoordinates F ∘ ckSplitCLM n := by
    funext z
    simp [Ψ, ckIdentificationCoordinates, cliffordCoordinates, ckCoordinates]
  have hHas : HasFDerivAt (cliffordCoordinates fun z => ckIdentification n (F (ckSplitCLM n z)))
      (Ψ.comp (D.comp (ckSplitCLM n))) y := by
    rw [hc]
    exact Ψ.hasFDerivAt.comp y (hF.hasFDerivAt.comp y (ckSplitCLM n).hasFDerivAt)
  have hpart : ∀ i, smoothPartial i (fun z => ckIdentification n (F (ckSplitCLM n z))) y =
      ckIdentification n (e.symm (D (ckSplitCLM n (standardBasisVector i)))) := fun i => by
    apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
    rw [← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply i _ y hHas.differentiableAt, hHas.fderiv]
    simp [Ψ, ckIdentificationCoordinates, e]
  have hCK : smoothCKDirac F (ckSplitCLM n y) = e.symm (D ((1 : ℝ), (0 : EuclideanPoint n))) +
      ∑ j, CliffordAlgebra.ι _ (standardBasisVector j) *
        e.symm (D ((0 : ℝ), standardBasisVector j)) := by
    apply e.injective
    rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hF]
    simp [cliffordCoordinateMulι, e, D, map_add, map_sum]
  rw [smoothDirac, Fin.sum_univ_succ, hCK, map_add, map_sum, mul_add, Finset.mul_sum]
  simp only [hpart, smul_eq_mul, ckSplitCLM_standardBasisVector_zero, ckSplitCLM_standardBasisVector_succ,
    ι_succ_eq_ckE0_mul_ckIdentification, map_mul, mul_assoc]

/-- The inverse of the splitting, `(x₀, x) ↦ (x₀, x₁, …, xₙ)`. -/
noncomputable def ckUnsplitCLM (n : ℕ) : ℝ × EuclideanPoint n →L[ℝ] EuclideanPoint (n + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => Fin.cons p.1 p.2
      map_add' := fun p q => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp }

theorem ckUnsplitCLM_ckSplitCLM (y : EuclideanPoint (n + 1)) : ckUnsplitCLM n (ckSplitCLM n y) = y := by
  ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [ckUnsplitCLM, Fin.tail]

theorem ckSplitCLM_ckUnsplitCLM (p : ℝ × EuclideanPoint n) : ckSplitCLM n (ckUnsplitCLM n p) = p := by
  simp [ckUnsplitCLM]

/-- **Monogenicity of `(x₀, x)` is monogenicity on `ℝ^{n+1}` after the `e₀` identification**, at a
point: `F` is smooth near `(y₀, …)` with `(∂₀ + D) F = 0` there exactly when `G = ψ ∘ F ∘ split` is
smooth near `y` with `D_{n+1} G(y) = 0`. -/
theorem smoothCKMonogenicAt_iff_smoothMonogenicAt_ckIdentification
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {y : EuclideanPoint (n + 1)} :
    SmoothCKMonogenicAt F (ckSplitCLM n y) ↔
      SmoothMonogenicAt (fun z => ckIdentification n (F (ckSplitCLM n z))) y := by
  set Ψ := ckIdentificationCoordinates n
  have hc : cliffordCoordinates (fun z => ckIdentification n (F (ckSplitCLM n z))) =
      Ψ ∘ ckCoordinates F ∘ ckSplitCLM n := by
    funext z
    simp [Ψ, ckIdentificationCoordinates, cliffordCoordinates, ckCoordinates]
  have hΨ : Function.Injective Ψ := fun a b h => by
    have h' := congrArg (euclideanCliffordCoordinateEquiv (n + 1)).symm h
    simp only [Ψ, ckIdentificationCoordinates, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply,
      AlgHom.toLinearMap_apply] at h'
    exact (euclideanCliffordCoordinateEquiv n).symm.injective (ckIdentification_injective h')
  obtain ⟨L, hL⟩ := (Ψ : EuclideanCliffordCoordinates n →ₗ[ℝ] EuclideanCliffordCoordinates (n + 1))
    |>.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hΨ)
  have hL' : ∀ c, L (Ψ c) = c := fun c => LinearMap.congr_fun hL c
  have hsmooth : ContDiffAt ℝ ∞ (ckCoordinates F) (ckSplitCLM n y) ↔
      CliffordSmoothAt (fun z => ckIdentification n (F (ckSplitCLM n z))) y := by
    rw [CliffordSmoothAt, hc]
    refine ⟨fun h => Ψ.contDiff.contDiffAt.comp y (h.comp y (ckSplitCLM n).contDiff.contDiffAt),
      fun h => ?_⟩
    have hF : ckCoordinates F = (LinearMap.toContinuousLinearMap L) ∘
        (Ψ ∘ ckCoordinates F ∘ ckSplitCLM n) ∘ ckUnsplitCLM n := by
      funext p
      simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', hL', ckSplitCLM_ckUnsplitCLM]
    rw [hF]
    refine (LinearMap.toContinuousLinearMap L).contDiff.contDiffAt.comp _ (ContDiffAt.comp _ ?_
      (ckUnsplitCLM n).contDiff.contDiffAt)
    rwa [ckUnsplitCLM_ckSplitCLM]
  refine ⟨fun h => ⟨hsmooth.1 h.1, ?_⟩, fun h => ⟨hsmooth.2 h.1, ?_⟩⟩
  · rw [smoothDirac_ckIdentification (h.1.differentiableAt (by simp)), h.2, map_zero, mul_zero]
  · have hd := (hsmooth.2 h.1).differentiableAt (by simp)
    have h2 := h.2
    rw [smoothDirac_ckIdentification hd] at h2
    have h3 := congrArg (ckE0 n * ·) h2
    simp only [mul_zero, ← mul_assoc, ckE0_mul_ckE0, neg_one_mul, neg_eq_zero] at h3
    exact ckIdentification_injective (by rw [h3, map_zero])

/-- **On sets**: `F` solves `(∂₀ + D) F = 0` near `Ω ⊆ ℝ × ℝⁿ` exactly when `ψ ∘ F ∘ split` is
monogenic for the Dirac operator of `ℝ^{n+1}` near the corresponding set. -/
theorem smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)} :
    SmoothCKMonogenicOnNhd F Ω ↔
      SmoothMonogenicOnNhd (fun z => ckIdentification n (F (ckSplitCLM n z))) (ckSplitCLM n ⁻¹' Ω) := by
  refine ⟨fun h y hy => smoothCKMonogenicAt_iff_smoothMonogenicAt_ckIdentification.1 (h _ hy),
    fun h p hp => ?_⟩
  have h' := smoothCKMonogenicAt_iff_smoothMonogenicAt_ckIdentification.2
    (h (ckUnsplitCLM n p) (by rw [Set.mem_preimage, ckSplitCLM_ckUnsplitCLM]; exact hp))
  rwa [ckSplitCLM_ckUnsplitCLM] at h'

/-- **CK-monogenic polynomials are monogenic on `ℝ^{n+1}`**: `f` lies in `ker (∂₀ + D)` exactly when
its realization, carried to `Cl_{0,n+1}` by the `e₀` identification, is monogenic for the Dirac
operator of `ℝ^{n+1}` on all of `ℝ^{n+1}`. -/
theorem mem_ckMonogenicSubmodule_iff_smoothMonogenicOnNhd_ckIdentification (f : CKPolynomial n) :
    f ∈ ckMonogenicSubmodule n ↔
      SmoothMonogenicOnNhd (fun z => ckIdentification n (ckRealize n f (ckSplitCLM n z))) Set.univ := by
  rw [← smoothCKMonogenicOnNhd_univ_ckRealize_iff,
    smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification, Set.preimage_univ]

/-! ### `Cl_{0,n+1} = ψ(Cl_{0,n}) ⊕ ψ(Cl_{0,n}) e₀` -/

/-- `e₀` anticommutes with the spatial vectors `(0, v)`. -/
theorem ckE0_mul_ι_cons (v : EuclideanPoint n) :
    ckE0 n * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (Fin.cons 0 v) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (Fin.cons 0 v) * ckE0 n) := by
  refine CliffordAlgebra.ι_mul_ι_comm_of_isOrtho ?_
  simp only [QuadraticMap.IsOrtho, euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply,
    Fin.sum_univ_succ, standardBasisVector]
  simp [Fin.succ_ne_zero, smul_eq_mul]

/-- `e₀ ψ(b) = ψ(b̂) e₀`, `b̂` the grade involution. -/
theorem ckE0_mul_ckIdentification (b : EuclideanCliffordAlgebra n) :
    ckE0 n * ckIdentification n b =
      ckIdentification n (CliffordAlgebra.involute b) * ckE0 n := by
  induction b using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι v =>
    rw [CliffordAlgebra.involute_ι, map_neg, ckIdentification_ι, neg_neg, mul_neg, ← mul_assoc,
      ckE0_mul_ckE0, neg_one_mul, neg_neg, ckE0_mul_ι_cons, neg_mul, mul_assoc, ckE0_mul_ckE0,
      mul_neg_one, neg_neg]
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul, map_mul]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]

/-- `ψ` lands in the even part: the grade involution fixes it. -/
theorem involute_ckIdentification (b : EuclideanCliffordAlgebra n) :
    CliffordAlgebra.involute (ckIdentification n b) = ckIdentification n b := by
  induction b using CliffordAlgebra.induction with
  | algebraMap r => simp
  | ι v =>
    rw [ckIdentification_ι, map_neg, map_mul, CliffordAlgebra.involute_ι,
      CliffordAlgebra.involute_ι, neg_mul_neg]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

/-- **Uniqueness of the decomposition**: `ψ(b) + ψ(c) e₀ = 0` only for `b = c = 0`. -/
theorem eq_zero_of_ckIdentification_add_mul_ckE0_eq_zero {b c : EuclideanCliffordAlgebra n}
    (h : ckIdentification n b + ckIdentification n c * ckE0 n = 0) : b = 0 ∧ c = 0 := by
  have hi := congrArg CliffordAlgebra.involute h
  rw [map_add, map_mul, involute_ckIdentification, involute_ckIdentification,
    CliffordAlgebra.involute_ι, map_zero, mul_neg] at hi
  have hb : ckIdentification n b = 0 := by
    have h2 := congrArg₂ (· + ·) h hi
    simp only [add_zero] at h2
    have : (2 : ℝ) • ckIdentification n b = 0 := by rw [two_smul]; rw [← h2]; abel
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have hc : ckIdentification n c = 0 := by
    rw [hb, zero_add] at h
    have h3 := congrArg (· * ckE0 n) h
    simpa only [mul_assoc, ckE0_mul_ckE0, mul_neg, mul_one, zero_mul, neg_eq_zero] using h3
  exact ⟨ckIdentification_injective (by rw [hb, map_zero]),
    ckIdentification_injective (by rw [hc, map_zero])⟩

/-- **Existence of the decomposition**: every element of `Cl_{0,n+1}` is `ψ(b) + ψ(c) e₀`. -/
theorem exists_ckIdentification_add_mul_ckE0 (a : EuclideanCliffordAlgebra (n + 1)) :
    ∃ b c, a = ckIdentification n b + ckIdentification n c * ckE0 n := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => exact ⟨algebraMap ℝ _ r, 0, by simp⟩
  | ι y =>
    have hy : y = y 0 • standardBasisVector 0 + Fin.cons 0 (Fin.tail y) := by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [standardBasisVector, Fin.tail,
        Fin.succ_ne_zero]
    have hcons : CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (Fin.cons 0 (Fin.tail y)) =
        -(ckIdentification n (CliffordAlgebra.ι _ (Fin.tail y)) * ckE0 n) := by
      rw [ckIdentification_ι, neg_mul, neg_neg, ckE0_mul_ι_cons, neg_mul, mul_assoc,
        ckE0_mul_ckE0, mul_neg_one, neg_neg]
    refine ⟨0, algebraMap ℝ _ (y 0) - CliffordAlgebra.ι _ (Fin.tail y), ?_⟩
    conv_lhs => rw [hy]
    rw [map_add, map_smul, hcons, map_sub, AlgHom.commutes, sub_mul, map_zero, zero_add,
      Algebra.smul_def]
    abel
  | mul a₁ a₂ h₁ h₂ =>
    obtain ⟨b₁, c₁, rfl⟩ := h₁
    obtain ⟨b₂, c₂, rfl⟩ := h₂
    refine ⟨b₁ * b₂ - c₁ * CliffordAlgebra.involute c₂,
      b₁ * c₂ + c₁ * CliffordAlgebra.involute b₂, ?_⟩
    have e1 : ckIdentification n c₁ * ckE0 n * ckIdentification n b₂ =
        ckIdentification n (c₁ * CliffordAlgebra.involute b₂) * ckE0 n := by
      rw [mul_assoc, ckE0_mul_ckIdentification, ← mul_assoc, map_mul]
    have e2 : ckIdentification n c₁ * ckE0 n * (ckIdentification n c₂ * ckE0 n) =
        -ckIdentification n (c₁ * CliffordAlgebra.involute c₂) := by
      rw [mul_assoc, ← mul_assoc (ckE0 n), ckE0_mul_ckIdentification, mul_assoc,
        ckE0_mul_ckE0, ← mul_assoc, map_mul, mul_neg, mul_one]
    rw [add_mul, mul_add, mul_add, e1, e2, map_sub, map_add, add_mul, ← mul_assoc]
    simp only [map_mul]
    abel
  | add a₁ a₂ h₁ h₂ =>
    obtain ⟨b₁, c₁, rfl⟩ := h₁
    obtain ⟨b₂, c₂, rfl⟩ := h₂
    exact ⟨b₁ + b₂, c₁ + c₂, by rw [map_add, map_add, add_mul]; abel⟩

/-! ### `Cl_{0,n+1}`-valued monogenic functions -/

/-- The coordinates of `ψ ∘ F ∘ split` are `Ψ ∘ (coordinates of F) ∘ split`. -/
theorem cliffordCoordinates_ckIdentification_comp
    (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordCoordinates (fun z => ckIdentification n (F (ckSplitCLM n z))) =
      ckIdentificationCoordinates n ∘ ckCoordinates F ∘ ckSplitCLM n := by
  funext z
  simp [ckIdentificationCoordinates, cliffordCoordinates, ckCoordinates]

/-- **`Cl_{0,n+1}`-valued monogenic functions are pairs of monogenic functions of `(x₀, x)`**: for
`G = ψ ∘ F₁ ∘ split + (ψ ∘ F₂ ∘ split) e₀` — which every `G` is, by
`exists_ckIdentification_add_mul_ckE0` — `G` is monogenic on `ℝ^{n+1}` at `y` exactly when `F₁` and
`F₂` are monogenic of `(x₀, x)` at `split y`. -/
theorem smoothMonogenicAt_ckIdentification_add_iff
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {y : EuclideanPoint (n + 1)} :
    SmoothMonogenicAt (fun z => ckIdentification n (F₁ (ckSplitCLM n z)) +
        ckIdentification n (F₂ (ckSplitCLM n z)) * ckE0 n) y ↔
      SmoothCKMonogenicAt F₁ (ckSplitCLM n y) ∧ SmoothCKMonogenicAt F₂ (ckSplitCLM n y) := by
  set e := euclideanCliffordCoordinateEquiv n
  set e' := euclideanCliffordCoordinateEquiv (n + 1)
  set Φ : EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n →ₗ[ℝ]
      EuclideanCliffordCoordinates (n + 1) :=
    LinearMap.coprod (e'.toLinearMap ∘ₗ (ckIdentification n).toLinearMap ∘ₗ e.symm.toLinearMap)
      (e'.toLinearMap ∘ₗ LinearMap.mulRight ℝ (ckE0 n) ∘ₗ (ckIdentification n).toLinearMap ∘ₗ
        e.symm.toLinearMap)
  have hΦ : ∀ c : EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n,
      Φ c = e' (ckIdentification n (e.symm c.1) + ckIdentification n (e.symm c.2) * ckE0 n) :=
    fun c => by simp [Φ]
  have hΦi : Function.Injective Φ := fun a b h => by
    rw [hΦ, hΦ] at h
    have h' := e'.injective h
    have h0 : ckIdentification n (e.symm a.1 - e.symm b.1) +
        ckIdentification n (e.symm a.2 - e.symm b.2) * ckE0 n = 0 := by
      rw [map_sub, map_sub, sub_mul, sub_add_sub_comm, h', sub_self]
    obtain ⟨h1, h2⟩ := eq_zero_of_ckIdentification_add_mul_ckE0_eq_zero h0
    exact Prod.ext (e.symm.injective (sub_eq_zero.1 h1)) (e.symm.injective (sub_eq_zero.1 h2))
  obtain ⟨L, hL⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hΦi)
  have hL' : ∀ c, L (Φ c) = c := fun c => LinearMap.congr_fun hL c
  set ΦL := LinearMap.toContinuousLinearMap Φ
  set LL := LinearMap.toContinuousLinearMap L
  set H : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n × EuclideanCliffordCoordinates n :=
    fun p => (ckCoordinates F₁ p, ckCoordinates F₂ p)
  have hc : cliffordCoordinates (fun z => ckIdentification n (F₁ (ckSplitCLM n z)) +
      ckIdentification n (F₂ (ckSplitCLM n z)) * ckE0 n) = ΦL ∘ H ∘ ckSplitCLM n := by
    funext z
    simp only [cliffordCoordinates, Function.comp_apply, ΦL, LinearMap.coe_toContinuousLinearMap',
      hΦ, H, ckCoordinates]
    simp [e, e']
  have hsmooth : ContDiffAt ℝ ∞ H (ckSplitCLM n y) ↔
      CliffordSmoothAt (fun z => ckIdentification n (F₁ (ckSplitCLM n z)) +
        ckIdentification n (F₂ (ckSplitCLM n z)) * ckE0 n) y := by
    rw [CliffordSmoothAt, hc]
    refine ⟨fun h => ΦL.contDiff.contDiffAt.comp y (h.comp y (ckSplitCLM n).contDiff.contDiffAt),
      fun h => ?_⟩
    have hH : H = LL ∘ (ΦL ∘ H ∘ ckSplitCLM n) ∘ ckUnsplitCLM n := by
      funext p
      simp only [Function.comp_apply, LL, ΦL, LinearMap.coe_toContinuousLinearMap', hL',
        ckSplitCLM_ckUnsplitCLM]
    rw [hH]
    refine LL.contDiff.contDiffAt.comp _ (ContDiffAt.comp _ ?_ (ckUnsplitCLM n).contDiff.contDiffAt)
    rwa [ckUnsplitCLM_ckSplitCLM]
  have hpair : ContDiffAt ℝ ∞ H (ckSplitCLM n y) ↔ ContDiffAt ℝ ∞ (ckCoordinates F₁) (ckSplitCLM n y) ∧
      ContDiffAt ℝ ∞ (ckCoordinates F₂) (ckSplitCLM n y) :=
    ⟨fun h => ⟨contDiffAt_fst.comp _ h, contDiffAt_snd.comp _ h⟩, fun h => h.1.prodMk h.2⟩
  have hD : ∀ (h₁ : DifferentiableAt ℝ (ckCoordinates F₁) (ckSplitCLM n y))
      (h₂ : DifferentiableAt ℝ (ckCoordinates F₂) (ckSplitCLM n y)),
      smoothDirac (fun z => ckIdentification n (F₁ (ckSplitCLM n z)) +
        ckIdentification n (F₂ (ckSplitCLM n z)) * ckE0 n) y =
      ckE0 n * (ckIdentification n (smoothCKDirac F₁ (ckSplitCLM n y)) +
        ckIdentification n (smoothCKDirac F₂ (ckSplitCLM n y)) * ckE0 n) := fun h₁ h₂ => by
    have d₁ : DifferentiableAt ℝ
        (cliffordCoordinates fun z => ckIdentification n (F₁ (ckSplitCLM n z))) y := by
      rw [cliffordCoordinates_ckIdentification_comp]
      exact (ckIdentificationCoordinates n).differentiableAt.comp y
        (h₁.comp y (ckSplitCLM n).differentiableAt)
    have d₂ : DifferentiableAt ℝ
        (cliffordCoordinates fun z => ckIdentification n (F₂ (ckSplitCLM n z))) y := by
      rw [cliffordCoordinates_ckIdentification_comp]
      exact (ckIdentificationCoordinates n).differentiableAt.comp y
        (h₂.comp y (ckSplitCLM n).differentiableAt)
    have d₃ : DifferentiableAt ℝ
        (cliffordCoordinates fun z => ckIdentification n (F₂ (ckSplitCLM n z)) * ckE0 n) y := by
      rw [show (fun z => ckIdentification n (F₂ (ckSplitCLM n z)) * ckE0 n) =
          fun z => LinearMap.mulRight ℝ (ckE0 n) (ckIdentification n (F₂ (ckSplitCLM n z))) from rfl,
        cliffordCoordinates_comp_linearMap]
      exact (cliffordCoordinateMap _).differentiableAt.comp y d₂
    rw [smoothDirac_add_apply d₁ d₃, smoothDirac_mul_const_apply d₂,
      smoothDirac_ckIdentification h₁, smoothDirac_ckIdentification h₂, mul_add, mul_assoc]
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := hpair.1 (hsmooth.2 h.1)
    have hz := h.2
    rw [hD (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))] at hz
    have hz' := congrArg (ckE0 n * ·) hz
    simp only [mul_zero, ← mul_assoc, ckE0_mul_ckE0, neg_one_mul, neg_eq_zero] at hz'
    obtain ⟨z₁, z₂⟩ := eq_zero_of_ckIdentification_add_mul_ckE0_eq_zero hz'
    exact ⟨⟨h₁, z₁⟩, ⟨h₂, z₂⟩⟩
  · rintro ⟨⟨h₁, z₁⟩, ⟨h₂, z₂⟩⟩
    refine ⟨hsmooth.1 (hpair.2 ⟨h₁, h₂⟩), ?_⟩
    rw [hD (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp)), z₁, z₂]
    simp

/-- Every `Cl_{0,n+1}`-valued function on `ℝ^{n+1}` is `ψ ∘ F₁ ∘ split + (ψ ∘ F₂ ∘ split) e₀`. -/
theorem exists_eq_ckIdentification_add (G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ∃ F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      G = fun z => ckIdentification n (F₁ (ckSplitCLM n z)) +
        ckIdentification n (F₂ (ckSplitCLM n z)) * ckE0 n := by
  choose b c hbc using fun a : EuclideanCliffordAlgebra (n + 1) =>
    exists_ckIdentification_add_mul_ckE0 a
  refine ⟨fun p => b (G (ckUnsplitCLM n p)), fun p => c (G (ckUnsplitCLM n p)), funext fun z => ?_⟩
  simp only [ckUnsplitCLM_ckSplitCLM]
  exact hbc (G z)

/-- **On sets**: `ψ ∘ F₁ ∘ split + (ψ ∘ F₂ ∘ split) e₀` is monogenic on `ℝ^{n+1}` near the set
corresponding to `Ω` exactly when `F₁` and `F₂` solve `(∂₀ + D) F = 0` near `Ω`. -/
theorem smoothMonogenicOnNhd_ckIdentification_add_iff
    {F₁ F₂ : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)} :
    SmoothMonogenicOnNhd (fun z => ckIdentification n (F₁ (ckSplitCLM n z)) +
        ckIdentification n (F₂ (ckSplitCLM n z)) * ckE0 n) (ckSplitCLM n ⁻¹' Ω) ↔
      SmoothCKMonogenicOnNhd F₁ Ω ∧ SmoothCKMonogenicOnNhd F₂ Ω := by
  refine ⟨fun h => ⟨fun p hp => ?_, fun p hp => ?_⟩, fun h y hy =>
    smoothMonogenicAt_ckIdentification_add_iff.2 ⟨h.1 _ hy, h.2 _ hy⟩⟩
  · have h' := (smoothMonogenicAt_ckIdentification_add_iff.1
      (h (ckUnsplitCLM n p) (by rw [Set.mem_preimage, ckSplitCLM_ckUnsplitCLM]; exact hp))).1
    rwa [ckSplitCLM_ckUnsplitCLM] at h'
  · have h' := (smoothMonogenicAt_ckIdentification_add_iff.1
      (h (ckUnsplitCLM n p) (by rw [Set.mem_preimage, ckSplitCLM_ckUnsplitCLM]; exact hp))).2
    rwa [ckSplitCLM_ckUnsplitCLM] at h'

/-- **The Cauchy–Kovalevskaya extension for the Dirac operator of `ℝ^{n+1}`**
[DSS92, II.0.2.4, Theorem, p. 151], `Cl_{0,n+1}`-valued, for polynomial data: for Clifford
polynomials `g₁`, `g₂` on `ℝⁿ`, `G = ψ(CK g₁) + ψ(CK g₂) e₀`, read on `ℝ^{n+1}`, is monogenic on all
of `ℝ^{n+1}` and equals
`ψ(g₁) + ψ(g₂) e₀` on `{y₀ = 0}`; for `n ≥ 1` no other monogenic function on a connected open set
does (`eqOn_ckIdentification_ckExtension`); every polynomial `Cl_{0,n+1}`-valued datum is of this form
(`exists_ckIdentification_add_mul_ckE0`, pointwise). -/
theorem smoothMonogenicOnNhd_ckIdentification_ckExtension (g₁ g₂ : CliffordPolynomial n) :
    SmoothMonogenicOnNhd (fun z => ckIdentification n (ckRealize n (ckExtension g₁) (ckSplitCLM n z)) +
        ckIdentification n (ckRealize n (ckExtension g₂) (ckSplitCLM n z)) * ckE0 n) Set.univ ∧
      ∀ y : EuclideanPoint (n + 1), y 0 = 0 →
        ckIdentification n (ckRealize n (ckExtension g₁) (ckSplitCLM n y)) +
            ckIdentification n (ckRealize n (ckExtension g₂) (ckSplitCLM n y)) * ckE0 n =
          ckIdentification n (cliffordPolynomialRealize n g₁ (Fin.tail y)) +
            ckIdentification n (cliffordPolynomialRealize n g₂ (Fin.tail y)) * ckE0 n := by
  refine ⟨?_, fun y hy => by rw [ckSplitCLM_apply, hy, ckRealize_zero_fst, ckRealize_zero_fst,
    ckBoundaryEval_ckExtension, ckBoundaryEval_ckExtension]⟩
  rw [← Set.preimage_univ (f := ckSplitCLM n), smoothMonogenicOnNhd_ckIdentification_add_iff]
  exact ⟨(smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
      ((mem_ckMonogenicSubmodule).2 (ckDirac_ckExtension g₁)),
    (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
      ((mem_ckMonogenicSubmodule).2 (ckDirac_ckExtension g₂))⟩

/-- **Uniqueness of the CK extension for the Dirac operator of `ℝ^{n+1}`**, `n ≥ 1`: a
`Cl_{0,n+1}`-valued monogenic `G` on the set of `ℝ^{n+1}` corresponding to a connected open `Ω`,
equal to `ψ(g₁) + ψ(g₂) e₀` on an open piece of `{y₀ = 0}`, is `ψ(CK g₁) + ψ(CK g₂) e₀` there
[DSS92, II.0.2.4, Remark (2), p. 152]. -/
theorem eqOn_ckIdentification_ckExtension (hn : 1 ≤ n) {g₁ g₂ : CliffordPolynomial n}
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω W : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hG : SmoothMonogenicOnNhd G (ckSplitCLM n ⁻¹' Ω)) (hW : IsOpen W) (hWΩ : W ⊆ Ω)
    {p₀ : ℝ × EuclideanPoint n} (hp₀W : p₀ ∈ W) (hp₀ : p₀.1 = 0)
    (h : ∀ p ∈ W, p.1 = 0 → G (ckUnsplitCLM n p) =
      ckIdentification n (cliffordPolynomialRealize n g₁ p.2) +
        ckIdentification n (cliffordPolynomialRealize n g₂ p.2) * ckE0 n) :
    ∀ y ∈ ckSplitCLM n ⁻¹' Ω, G y =
      ckIdentification n (ckRealize n (ckExtension g₁) (ckSplitCLM n y)) +
        ckIdentification n (ckRealize n (ckExtension g₂) (ckSplitCLM n y)) * ckE0 n := by
  obtain ⟨F₁, F₂, rfl⟩ := exists_eq_ckIdentification_add G
  obtain ⟨h₁, h₂⟩ := smoothMonogenicOnNhd_ckIdentification_add_iff.1 hG
  have hb : ∀ p ∈ W, p.1 = 0 → F₁ p = cliffordPolynomialRealize n g₁ p.2 ∧
      F₂ p = cliffordPolynomialRealize n g₂ p.2 := fun p hp hp0 => by
    have hp := h p hp hp0
    simp only [ckSplitCLM_ckUnsplitCLM] at hp
    have h0 : ckIdentification n (F₁ p - cliffordPolynomialRealize n g₁ p.2) +
        ckIdentification n (F₂ p - cliffordPolynomialRealize n g₂ p.2) * ckE0 n = 0 := by
      rw [map_sub, map_sub, sub_mul, sub_add_sub_comm, hp, sub_self]
    obtain ⟨e₁, e₂⟩ := eq_zero_of_ckIdentification_add_mul_ckE0_eq_zero h0
    exact ⟨sub_eq_zero.1 e₁, sub_eq_zero.1 e₂⟩
  have e₁ := eqOn_ckRealize_ckExtension hn hΩ hΩc h₁ hW hWΩ hp₀W hp₀ fun p hp hp0 =>
    (hb p hp hp0).1
  have e₂ := eqOn_ckRealize_ckExtension hn hΩ hΩc h₂ hW hWΩ hp₀W hp₀ fun p hp hp0 =>
    (hb p hp hp0).2
  intro y hy
  simp only
  rw [e₁ hy, e₂ hy]

/-! ### The identification on CK polynomials -/

/-- The variables `x₀, x₁, …, xₙ` of the CK model as the coordinates `0, 1, …, n` of `ℝ^{n+1}`. -/
def ckVariableEmbedding (n : ℕ) : Option (Fin n) → Fin (n + 1) :=
  fun v => v.elim 0 Fin.succ

/-- The variable embedding is injective. -/
theorem ckVariableEmbedding_injective : Function.Injective (ckVariableEmbedding n) := by
  rintro (_ | i) (_ | j) h
  · rfl
  · exact absurd h.symm (Fin.succ_ne_zero j)
  · exact absurd h (Fin.succ_ne_zero i)
  · exact congrArg some (Fin.succ_injective _ h)

/-- **The `e₀` identification on CK polynomials**: `a ⊗ q ↦ ψ(a) ⊗ q(x₀ ↦ y₀, xⱼ ↦ yⱼ₊₁)`, from
`CKPolynomial n` to the Clifford polynomials on `ℝ^{n+1}`. -/
noncomputable def ckIdentificationPolynomial (n : ℕ) :
    CKPolynomial n →ₗ[ℝ] CliffordPolynomial (n + 1) :=
  TensorProduct.map (ckIdentification n).toLinearMap
    (MvPolynomial.rename (ckVariableEmbedding n)).toLinearMap

theorem ckIdentificationPolynomial_tmul (a : EuclideanCliffordAlgebra n)
    (q : MvPolynomial (Option (Fin n)) ℝ) :
    ckIdentificationPolynomial n (a ⊗ₜ[ℝ] q) =
      ckIdentification n a ⊗ₜ[ℝ] MvPolynomial.rename (ckVariableEmbedding n) q :=
  rfl

/-- **`D_{n+1} Φ(F) = e₀ Φ((∂₀ + D) F)`** on CK polynomials, with `Φ` the `e₀` identification. -/
theorem polynomialDirac_ckIdentificationPolynomial (F : CKPolynomial n) :
    polynomialDirac (ckIdentificationPolynomial n F) = ckE0 n • ckIdentificationPolynomial n (ckDirac F) := by
  induction F using TensorProduct.inductionOn with
  | add F G hF hG =>
    rw [map_add, ← polynomialDiracLinearMap_apply, map_add, polynomialDiracLinearMap_apply,
      polynomialDiracLinearMap_apply, hF, hG, ckDirac_add, map_add, smul_add]
  | tmul a q =>
    rw [ckIdentificationPolynomial_tmul, polynomialDirac_eq_sum, Fin.sum_univ_succ, ckDirac,
      ckSpatialDirac_eq_sum, map_add, map_sum, smul_add, Finset.smul_sum]
    simp only [ckTimeDerivative, ckSpatialPartialDerivative]
    rw [show a ⊗ₜ[ℝ] q = CKPolynomial.tmul a q from rfl, ckPartialDerivative_tmul]
    simp only [polynomialPartialDerivative_tmul, ckPartialDerivative_tmul]
    have h0 : MvPolynomial.pderiv (0 : Fin (n + 1)) (MvPolynomial.rename (ckVariableEmbedding n) q) =
        MvPolynomial.rename (ckVariableEmbedding n) (MvPolynomial.pderiv none q) :=
      MvPolynomial.pderiv_rename ckVariableEmbedding_injective none q
    have hs : ∀ x : Fin n, MvPolynomial.pderiv x.succ (MvPolynomial.rename (ckVariableEmbedding n) q) =
        MvPolynomial.rename (ckVariableEmbedding n) (MvPolynomial.pderiv (some x) q) := fun x =>
      MvPolynomial.pderiv_rename ckVariableEmbedding_injective (some x) q
    simp only [h0, hs, CKPolynomial.tmul, CliffordPolynomial.tmul, TensorProduct.smul_tmul',
      smul_eq_mul, ckIdentificationPolynomial_tmul, map_mul, ι_succ_eq_ckE0_mul_ckIdentification,
      mul_assoc]

/-- The identification on CK polynomials is injective. -/
theorem ckIdentificationPolynomial_injective : Function.Injective (ckIdentificationPolynomial n) :=
  TensorProduct.map_injective_of_flat_flat' _ _ ckIdentification_injective
    (MvPolynomial.rename_injective _ ckVariableEmbedding_injective)

/-- **CK-monogenic is monogenic on `ℝ^{n+1}`, algebraically**: `(∂₀ + D) F = 0` exactly when the
identified polynomial `Φ(F)` on `ℝ^{n+1}` is monogenic, `D_{n+1} Φ(F) = 0`. This is `R9` item 4 at
the polynomial level. -/
theorem ckDirac_eq_zero_iff_polynomialDirac_ckIdentificationPolynomial (F : CKPolynomial n) :
    ckDirac F = 0 ↔ polynomialDirac (ckIdentificationPolynomial n F) = 0 := by
  rw [polynomialDirac_ckIdentificationPolynomial]
  constructor
  · intro h; rw [h, map_zero, smul_zero]
  · intro h
    have h' := congrArg (ckE0 n • ·) h
    simp only [smul_zero, smul_smul, ckE0_mul_ckE0, neg_smul, one_smul, neg_eq_zero] at h'
    exact ckIdentificationPolynomial_injective (by rw [h', map_zero])

/-! ### The Fueter–Sce theorem for the Dirac operator of `ℝ^{n+1}` -/

/-- **The Fueter–Sce theorem in `Cl_{0,n+1}`**, odd `n = 2m + 1`: [DDG23, Theorem 3.2, p. 8], stated
there for `∂₀ + D`, carried by the `e₀` identification to the Dirac operator of `ℝ^{n+1}`. Under
the axial Cauchy–Riemann equations for smooth `a`, `b` on an open `U` of the `(x₀, s)`-plane,
`ψ ∘ Δ_{n+1}ᵐ (a(x₀, |x|²) + x b(x₀, |x|²))`, read on `ℝ^{n+1}`, is monogenic for the Dirac operator
of `ℝ^{n+1}` on the set corresponding to `axialDomain n U`. -/
theorem smoothMonogenicOnNhd_ckIdentification_fueterSce (m : ℕ) {U : Set (ℝ × ℝ)}
    {a b : ℝ × ℝ → ℝ} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    SmoothMonogenicOnNhd (fun z => ckIdentification (2 * m + 1)
        ((smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) a b)) (ckSplitCLM (2 * m + 1) z)))
      (ckSplitCLM (2 * m + 1) ⁻¹' axialDomain (2 * m + 1) U) :=
  smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification.1
    (smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial m hU ha hb h₀ h₁)

/-- **Sommen's generalization in `Cl_{0,n+1}`**, odd `n = 2m + 1`: [Som00, Theorem 1], stated there
for `∂₀ + D`, carried by the `e₀` identification to the Dirac operator of `ℝ^{n+1}`: for `Q` smooth
monogenic with `E Q = k Q` and `a`, `b` as in the Fueter–Sce theorem,
`ψ ∘ Δ_{n+1}^{k+m} ((a + x b) Q)` is monogenic for `D_{n+1}` on the set corresponding to
`axialDomain n U`. -/
theorem smoothMonogenicOnNhd_ckIdentification_sommen (m k : ℕ) {U : Set (ℝ × ℝ)}
    {a b : ℝ × ℝ → ℝ} (hU : IsOpen U) (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U)
    (h₀ : ∀ q ∈ U, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q ∈ U, axialTimeDeriv b q = -(2 * axialRadialDeriv a q))
    {Q : EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hQ : SmoothMonogenic Q) (hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x) :
    SmoothMonogenicOnNhd (fun z => ckIdentification (2 * m + 1)
        ((smoothCKLaplacian^[k + m] (smoothAxialMul (2 * m + 1) a b Q)) (ckSplitCLM (2 * m + 1) z)))
      (ckSplitCLM (2 * m + 1) ⁻¹' axialDomain (2 * m + 1) U) :=
  smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification.1
    (smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul m k hU ha hb h₀ h₁ hQ hE)

/-! ### Dimensions -/

/-- **The two dimension formulas differ by the factor `2`**: the homogeneous monogenic
`Cl_{0,n+1}`-valued polynomials of degree `d` on `ℝ^{n+1}` have twice the dimension of the
homogeneous CK-monogenic `Cl_{0,n}`-valued ones, `2^{n+1} C(n + d − 1, d)` against
`2^n C(n + d − 1, d)` — the factor `dim Cl_{0,n+1} / dim Cl_{0,n}` of the decomposition
`ψ(F₁) + ψ(F₂) e₀`. Arithmetic from the two closed forms. -/
theorem finrank_homogeneousMonogenicSubmodule_succ (d : ℕ) :
    Module.finrank ℝ ↥(homogeneousMonogenicSubmodule (n + 1) d) =
      2 * Module.finrank ℝ ↥(homogeneousCKMonogenicSubmodule n d) := by
  rw [finrank_homogeneousMonogenic_closedForm (Nat.succ_pos n),
    finrank_homogeneousCKMonogenic_closedForm, show n + 1 + d - 2 = n + d - 1 by omega, pow_succ]
  ring

/-- `(b, c) ↦ ψ(b) + ψ(c) e₀`, the linear map behind the decomposition of `Cl_{0,n+1}`. -/
noncomputable def ckIdentificationPair (n : ℕ) :
    EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra (n + 1) :=
  LinearMap.coprod (ckIdentification n).toLinearMap
    (LinearMap.mulRight ℝ (ckE0 n) ∘ₗ (ckIdentification n).toLinearMap)

theorem ckIdentificationPair_injective : Function.Injective (ckIdentificationPair n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨b, c⟩ h
  obtain ⟨hb, hc⟩ := eq_zero_of_ckIdentification_add_mul_ckE0_eq_zero (by simpa [ckIdentificationPair] using h)
  rw [hb, hc]; rfl

/-- **Pairs of CK polynomials as Clifford polynomials on `ℝ^{n+1}`**: `(F, G) ↦ Φ(F) + Φ(G) e₀`. -/
noncomputable def ckIdentificationPolynomialPair (n : ℕ) :
    CKPolynomial n × CKPolynomial n →ₗ[ℝ] CliffordPolynomial (n + 1) :=
  LinearMap.coprod (ckIdentificationPolynomial n)
    (polynomialRightMul (ckE0 n) ∘ₗ ckIdentificationPolynomial n)

theorem ckIdentificationPolynomialPair_apply (F G : CKPolynomial n) :
    ckIdentificationPolynomialPair n (F, G) =
      ckIdentificationPolynomial n F + polynomialRightMul (ckE0 n) (ckIdentificationPolynomial n G) :=
  rfl

/-- The pair map, read through `(M₁ × M₂) ⊗ P ≃ M₁ ⊗ P × M₂ ⊗ P`, is `θ ⊗ rename`. -/
theorem ckIdentificationPolynomialPair_comp_prodLeft :
    ckIdentificationPolynomialPair n ∘ₗ
        (TensorProduct.prodLeft ℝ ℝ (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)
          (MvPolynomial (Option (Fin n)) ℝ)).toLinearMap =
      TensorProduct.map (ckIdentificationPair n)
        (MvPolynomial.rename (ckVariableEmbedding n)).toLinearMap := by
  refine TensorProduct.ext' fun bc q => ?_
  obtain ⟨b, c⟩ := bc
  simp [ckIdentificationPolynomialPair_apply, ckIdentificationPolynomial_tmul, ckIdentificationPair,
    polynomialRightMul, TensorProduct.add_tmul]

theorem ckIdentificationPolynomialPair_injective :
    Function.Injective (ckIdentificationPolynomialPair n) := by
  set e := TensorProduct.prodLeft ℝ ℝ (EuclideanCliffordAlgebra n) (EuclideanCliffordAlgebra n)
    (MvPolynomial (Option (Fin n)) ℝ)
  have hmap : Function.Injective (TensorProduct.map (ckIdentificationPair n)
      (MvPolynomial.rename (ckVariableEmbedding n)).toLinearMap) :=
    TensorProduct.map_injective_of_flat_flat' _ _ ckIdentificationPair_injective
      (MvPolynomial.rename_injective _ ckVariableEmbedding_injective)
  intro x y h
  apply e.symm.injective
  apply hmap
  have := congrArg (fun L => L (e.symm x)) ckIdentificationPolynomialPair_comp_prodLeft
  have h' := congrArg (fun L => L (e.symm y)) ckIdentificationPolynomialPair_comp_prodLeft
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at this h'
  have ex : e (e.symm x) = x := e.apply_symm_apply x
  have ey : e (e.symm y) = y := e.apply_symm_apply y
  rw [ex] at this
  rw [ey] at h'
  rw [← this, ← h', h]

/-- **`D_{n+1}` on pairs**: `D_{n+1} (Φ(F) + Φ(G) e₀) = e₀ (Φ((∂₀ + D) F) + Φ((∂₀ + D) G) e₀)`. -/
theorem polynomialDirac_ckIdentificationPolynomialPair (F G : CKPolynomial n) :
    polynomialDirac (ckIdentificationPolynomialPair n (F, G)) =
      ckE0 n • ckIdentificationPolynomialPair n (ckDirac F, ckDirac G) := by
  rw [ckIdentificationPolynomialPair_apply, ckIdentificationPolynomialPair_apply,
    ← polynomialDiracLinearMap_apply, map_add, polynomialDiracLinearMap_apply,
    polynomialDiracLinearMap_apply, ← polynomialRightMul_polynomialDirac,
    polynomialDirac_ckIdentificationPolynomial, polynomialDirac_ckIdentificationPolynomial,
    polynomialRightMul_smul, smul_add]

/-- `Φ` preserves homogeneous degree. -/
theorem ckIdentificationPolynomial_mem_homogeneous {d : ℕ} {F : CKPolynomial n}
    (hF : F ∈ homogeneousCKSubmodule n d) :
    ckIdentificationPolynomial n F ∈ homogeneousCliffordSubmodule (n + 1) d := by
  obtain ⟨t, rfl⟩ : ∃ t, homogeneousCKInclusion n d t = F := hF
  induction t using TensorProduct.inductionOn with
  | tmul a p =>
    rw [homogeneousCKInclusion_tmul, ckIdentificationPolynomial_tmul]
    exact CliffordPolynomial.tmul_mem_homogeneous _ (p.2.rename_isHomogeneous)
  | add s t hs ht => rw [map_add, map_add]; exact add_mem hs ht

/-- `(F, G) ↦ Φ(F) + Φ(G) e₀` on pairs of degree-`d` CK-monogenic polynomials, landing in the
degree-`d` monogenic `Cl_{0,n+1}`-valued polynomials on `ℝ^{n+1}`. -/
noncomputable def homogeneousMonogenicCKIdentification (n d : ℕ) :
    (↥(homogeneousCKMonogenicSubmodule n d) × ↥(homogeneousCKMonogenicSubmodule n d)) →ₗ[ℝ]
      ↥(homogeneousMonogenicSubmodule (n + 1) d) :=
  LinearMap.codRestrict (homogeneousMonogenicSubmodule (n + 1) d)
    (ckIdentificationPolynomialPair n ∘ₗ
      ((homogeneousCKMonogenicSubmodule n d).subtype.prodMap
        (homogeneousCKMonogenicSubmodule n d).subtype))
    fun FG => by
      obtain ⟨⟨F, hF⟩, ⟨G, hG⟩⟩ := FG
      rw [mem_homogeneousCKMonogenicSubmodule] at hF hG
      rw [mem_homogeneousMonogenicSubmodule]
      refine ⟨?_, ?_⟩
      · simp only [LinearMap.comp_apply, LinearMap.prodMap_apply, Submodule.coe_subtype,
          ckIdentificationPolynomialPair_apply]
        exact add_mem (ckIdentificationPolynomial_mem_homogeneous hF.1)
          (polynomialRightMul_mem_homogeneous _ (ckIdentificationPolynomial_mem_homogeneous hG.1))
      · simp only [PolynomialMonogenic, LinearMap.comp_apply, LinearMap.prodMap_apply,
          Submodule.coe_subtype]
        rw [polynomialDirac_ckIdentificationPolynomialPair, hF.2, hG.2,
          show ((0 : CKPolynomial n), (0 : CKPolynomial n)) = 0 from rfl, map_zero, smul_zero]

theorem homogeneousMonogenicCKIdentification_injective (n d : ℕ) :
    Function.Injective (homogeneousMonogenicCKIdentification n d) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [homogeneousMonogenicCKIdentification, LinearMap.codRestrict_apply, LinearMap.comp_apply,
    LinearMap.prodMap_apply, Submodule.coe_subtype] at h'
  have := ckIdentificationPolynomialPair_injective h'
  exact Prod.ext (Subtype.ext (congrArg Prod.fst this)) (Subtype.ext (congrArg Prod.snd this))

/-- The pair map is onto the degree-`d` monogenic polynomials on `ℝ^{n+1}`: its image, read in the
coordinates of the CK-monogenic monomial basis, has the dimension of the target
(`finrank_homogeneousMonogenicSubmodule_succ`). -/
theorem homogeneousMonogenicCKIdentification_surjective (n d : ℕ) :
    Function.Surjective (homogeneousMonogenicCKIdentification n d) := by
  have : Finite (Finset (Fin n) × HomogeneousExponent n d) :=
    Module.Finite.finite_basis (homogeneousCKMonogenicMonomialBasis n d)
  let : Fintype (Finset (Fin n) × HomogeneousExponent n d) := Fintype.ofFinite _
  set M := homogeneousMonogenicSubmodule (n + 1) d
  set B := (homogeneousCKMonogenicMonomialBasis n d).equivFun
  set f : ((Finset (Fin n) × HomogeneousExponent n d → ℝ) ×
      (Finset (Fin n) × HomogeneousExponent n d → ℝ)) →ₗ[ℝ] CliffordPolynomial (n + 1) :=
    M.subtype ∘ₗ homogeneousMonogenicCKIdentification n d ∘ₗ
      (B.symm.toLinearMap.prodMap B.symm.toLinearMap)
  have hf : Function.Injective f := Subtype.val_injective.comp
    ((homogeneousMonogenicCKIdentification_injective n d).comp
      (Prod.map_injective.2 ⟨B.symm.injective, B.symm.injective⟩))
  have hle : LinearMap.range f ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact (homogeneousMonogenicCKIdentification n d _).2
  have hdim : Module.finrank ℝ (LinearMap.range f) = Module.finrank ℝ M := by
    rw [LinearMap.finrank_range_of_inj hf, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      finrank_homogeneousMonogenicSubmodule_succ, finrank_homogeneousCKMonogenic,
      Nat.card_eq_fintype_card]
    ring
  have heq := Submodule.eq_of_le_of_finrank_eq hle hdim
  intro H
  obtain ⟨x, hx⟩ : (H : CliffordPolynomial (n + 1)) ∈ LinearMap.range f := heq ▸ H.2
  exact ⟨_, Subtype.ext hx⟩

/-- **Pairs of homogeneous CK-monogenic polynomials are the homogeneous monogenic `Cl_{0,n+1}`-valued
polynomials on `ℝ^{n+1}`**: `(F, G) ↦ Φ(F) + Φ(G) e₀` is a linear equivalence
`M^{CK}_d × M^{CK}_d ≃ M_d(ℝ^{n+1}; Cl_{0,n+1})` — injective by the decomposition of `Cl_{0,n+1}`,
onto by counting dimensions. -/
noncomputable def homogeneousMonogenicCKIdentificationEquiv (n d : ℕ) :
    (↥(homogeneousCKMonogenicSubmodule n d) × ↥(homogeneousCKMonogenicSubmodule n d)) ≃ₗ[ℝ]
      ↥(homogeneousMonogenicSubmodule (n + 1) d) :=
  LinearEquiv.ofBijective (homogeneousMonogenicCKIdentification n d)
    ⟨homogeneousMonogenicCKIdentification_injective n d,
      homogeneousMonogenicCKIdentification_surjective n d⟩

theorem homogeneousMonogenicCKIdentificationEquiv_apply (F G : ↥(homogeneousCKMonogenicSubmodule n d)) :
    (homogeneousMonogenicCKIdentificationEquiv n d (F, G) : CliffordPolynomial (n + 1)) =
      ckIdentificationPolynomial n F + polynomialRightMul (ckE0 n) (ckIdentificationPolynomial n G) := by
  rfl

end CliffordAnalysis
