/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.Harmonic
public import Mathlib.Analysis.Complex.Conformal

/-!
# From Clifford analysis in `ℝ²` to complex analysis in the plane

[DSS92, II.1.13, pp. 224–228]: for `n = 1`, `Cl_{0,1} = ℝ ⊕ ℝ e₁` with `e₁² = −1` is the field `ℂ`
(`cliffordComplexHom`, `e₁ ↦ i`, an isomorphism of `ℝ`-algebras), and the CK operator `∂₀ + e₁ ∂₁` on
functions of `(x₀, x₁)` is the Cauchy–Riemann operator `2 ∂/∂z̄` of `z = x₀ + i x₁`: a function
`F` whose coordinates are differentiable at `(x₀, x₁)` satisfies `(∂₀ + e₁ ∂₁) F = 0` there if and
only if `f(z) = F(Re z, Im z)`, read in `ℂ`, is complex differentiable at `x₀ + i x₁`
(`smoothCKDirac_eq_zero_iff_differentiableAt`). So the monogenic functions of `(x₀, x₁)` on an open set
are the holomorphic functions there (`smoothCKDirac_eqOn_zero_iff_differentiableOn`).

## The argument

In coordinates `(∂₀ + e₁ ∂₁) F = ∂₀ G + M₁ ∂₁ G` (`euclideanCliffordCoordinateEquiv_smoothCKDirac`), `M₁`
left multiplication by `e₁`, which the isomorphism carries to multiplication by `i`. So the equation
reads `∂ₓ f + i ∂_y f = 0`, that is `∂_y f = i ∂ₓ f`, mathlib's Cauchy–Riemann criterion
(`differentiableAt_complex_iff_differentiableAt_real`).

## Main results

* `cliffordComplexHom`, `cliffordComplexHom_bijective`, `cliffordComplexEquiv` — `Cl_{0,1} ≅ ℂ`.
* `smoothCKDirac_eq_zero_iff_differentiableAt`, `smoothCKDirac_eqOn_zero_iff_differentiableOn` —
  **`(∂₀ + e₁ ∂₁) F = 0` is the Cauchy–Riemann equation**.
* `smoothCKDirac_eq_zero_of_differentiableAt` — every holomorphic function, read in `Cl_{0,1}`, is
  monogenic.

## What is not here

The rest of the source's dictionary: the Cauchy kernel `1/(2π z)`, the spherical monogenics `z^k`,
`z^{−k−1}` and the Taylor and Laurent series, whose Clifford side is proved here for `n ≥ 2` or
`n ≥ 3` in the Dirac model rather than in the `(x₀, x)` model with `n = 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex

open ClassicalAnalysis

namespace CliffordAnalysis

/-- **`Cl_{0,1} → ℂ`**, `e₁ ↦ i`: the lift of `v ↦ v₀ i`, whose square is `−v₀² = Q(v)`. -/
def cliffordComplexHom : EuclideanCliffordAlgebra 1 →ₐ[ℝ] ℂ :=
  CliffordAlgebra.lift (euclideanQuadraticForm 1)
    ⟨(LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight I, fun v => by
      simp only [LinearMap.smulRight_apply, LinearMap.proj_apply, euclideanQuadraticForm_eq_neg_sum,
        Fin.sum_univ_one, Complex.real_smul]
      rw [mul_mul_mul_comm, I_mul_I, Complex.coe_algebraMap]
      push_cast
      ring⟩

@[simp]
theorem cliffordComplexHom_ι (v : EuclideanPoint 1) :
    cliffordComplexHom (CliffordAlgebra.ι (euclideanQuadraticForm 1) v) = (v 0 : ℂ) * I := by
  simp [cliffordComplexHom, Complex.real_smul]

/-- `e₁ ↦ i`. -/
theorem cliffordComplexHom_ι_standardBasisVector :
    cliffordComplexHom (CliffordAlgebra.ι (euclideanQuadraticForm 1) (standardBasisVector 0)) = I := by
  simp [standardBasisVector]

/-- **`Cl_{0,1} ≅ ℂ`**: the map is onto (`a + b e₁ ↦ a + b i`), hence bijective, both having
dimension `2`. -/
theorem cliffordComplexHom_bijective : Function.Bijective cliffordComplexHom := by
  have hs : Function.Surjective cliffordComplexHom := fun z => ⟨z.re • 1 +
      z.im • CliffordAlgebra.ι (euclideanQuadraticForm 1) (standardBasisVector 0), by
    rw [map_add, map_smul, map_smul, map_one, cliffordComplexHom_ι_standardBasisVector,
      Complex.real_smul, Complex.real_smul, mul_one, re_add_im]⟩
  have hd : Module.finrank ℝ (EuclideanCliffordAlgebra 1) = Module.finrank ℝ ℂ := by
    rw [finrank_euclideanCliffordAlgebra, Complex.finrank_real_complex]
    rfl
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := cliffordComplexHom.toLinearMap)).2 hs, hs⟩

/-- The isomorphism read on coordinates, a continuous linear map. -/
def cliffordComplexCoord : EuclideanCliffordCoordinates 1 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    (cliffordComplexHom.toLinearMap ∘ₗ (euclideanCliffordCoordinateEquiv 1).symm.toLinearMap)

theorem cliffordComplexCoord_apply (a : EuclideanCliffordAlgebra 1) :
    cliffordComplexCoord (euclideanCliffordCoordinateEquiv 1 a) = cliffordComplexHom a := by
  simp [cliffordComplexCoord]

theorem cliffordComplexCoord_injective : Function.Injective cliffordComplexCoord := by
  intro a b h
  obtain ⟨a, rfl⟩ := (euclideanCliffordCoordinateEquiv 1).surjective a
  obtain ⟨b, rfl⟩ := (euclideanCliffordCoordinateEquiv 1).surjective b
  rw [cliffordComplexCoord_apply, cliffordComplexCoord_apply] at h
  rw [cliffordComplexHom_bijective.1 h]

/-- Left multiplication by `e₁` becomes multiplication by `i`. -/
theorem cliffordComplexCoord_cliffordCoordinateMulι (v : EuclideanCliffordCoordinates 1) :
    cliffordComplexCoord (cliffordCoordinateMulι 0 v) = I * cliffordComplexCoord v := by
  obtain ⟨a, rfl⟩ := (euclideanCliffordCoordinateEquiv 1).surjective v
  simp only [cliffordCoordinateMulι, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply, LinearMap.mulLeft_apply,
    cliffordComplexCoord_apply, map_mul, cliffordComplexHom_ι_standardBasisVector]

/-- The plane `ℂ` as `ℝ × ℝ¹`: `z ↦ (Re z, Im z)`. -/
def complexToCK : ℂ →L[ℝ] ℝ × EuclideanPoint 1 :=
  (Complex.reCLM).prod (ContinuousLinearMap.pi fun _ => Complex.imCLM)

@[simp]
theorem complexToCK_apply (z : ℂ) : complexToCK z = (z.re, fun _ => z.im) := rfl

/-- **The CK equation in the plane is the Cauchy–Riemann equation** [DSS92, II.1.13, pp. 224–226]:
for `F` with coordinates differentiable at `(Re z, Im z)`, `(∂₀ + e₁ ∂₁) F = 0` there if and only if
`w ↦ F(Re w, Im w)`, read in `ℂ` through `e₁ ↦ i`, is complex differentiable at `z`. -/
theorem smoothCKDirac_eq_zero_iff_differentiableAt
    {F : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1} {z : ℂ}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (complexToCK z)) :
    smoothCKDirac F (complexToCK z) = 0 ↔
      DifferentiableAt ℂ (fun w => cliffordComplexHom (F (complexToCK w))) z := by
  have hf : (fun w => cliffordComplexHom (F (complexToCK w))) =
      cliffordComplexCoord ∘ ckCoordinates F ∘ complexToCK := by
    funext w
    simp only [Function.comp_apply, ckCoordinates, cliffordComplexCoord_apply]
  have hd : HasFDerivAt (cliffordComplexCoord ∘ ckCoordinates F ∘ complexToCK)
      (cliffordComplexCoord.comp ((fderiv ℝ (ckCoordinates F) (complexToCK z)).comp complexToCK)) z :=
    cliffordComplexCoord.hasFDerivAt.comp z (hF.hasFDerivAt.comp z complexToCK.hasFDerivAt)
  have hc1 : complexToCK 1 = ((1 : ℝ), (0 : EuclideanPoint 1)) := by
    rw [complexToCK_apply, one_re, one_im]
    rfl
  have hcI : complexToCK I = ((0 : ℝ), standardBasisVector 0) := by
    rw [complexToCK_apply, I_re, I_im]
    congr 1
    funext i
    rw [Subsingleton.elim i 0]
    simp [standardBasisVector]
  rw [hf, differentiableAt_complex_iff_differentiableAt_real, hd.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hc1, hcI, smul_eq_mul]
  have hD := euclideanCliffordCoordinateEquiv_smoothCKDirac hF
  rw [Fin.sum_univ_one] at hD
  constructor
  · intro h0
    refine ⟨hd.differentiableAt, ?_⟩
    rw [h0, map_zero] at hD
    have h := congrArg cliffordComplexCoord hD
    rw [map_zero, map_add, cliffordComplexCoord_cliffordCoordinateMulι] at h
    change _ = I * cliffordComplexCoord (fderiv ℝ (ckCoordinates F) (complexToCK z) ((1 : ℝ), (0 : EuclideanPoint 1)))
    linear_combination (-I) * h.symm + cliffordComplexCoord
      (fderiv ℝ (ckCoordinates F) (complexToCK z) ((0 : ℝ), standardBasisVector 0)) * I_mul_I
  · rintro ⟨-, h⟩
    apply (euclideanCliffordCoordinateEquiv 1).injective
    rw [hD, map_zero]
    apply cliffordComplexCoord_injective
    rw [map_add, cliffordComplexCoord_cliffordCoordinateMulι, map_zero]
    change cliffordComplexCoord (fderiv ℝ (ckCoordinates F) (complexToCK z) ((0 : ℝ), standardBasisVector 0)) =
      I * cliffordComplexCoord (fderiv ℝ (ckCoordinates F) (complexToCK z) ((1 : ℝ), (0 : EuclideanPoint 1))) at h
    rw [h]
    linear_combination (cliffordComplexCoord (fderiv ℝ (ckCoordinates F) (complexToCK z) ((1 : ℝ), (0 : EuclideanPoint 1)))) * I_mul_I

/-- **Monogenic in the plane is holomorphic**, on an open set `U ⊆ ℂ` [DSS92, II.1.13]: for `F` with
coordinates differentiable over `U`, `(∂₀ + e₁ ∂₁) F = 0` on `U` iff `f` is holomorphic on `U`. -/
theorem smoothCKDirac_eqOn_zero_iff_differentiableOn
    {F : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1} {U : Set ℂ} (hU : IsOpen U)
    (hF : ∀ z ∈ U, DifferentiableAt ℝ (ckCoordinates F) (complexToCK z)) :
    (∀ z ∈ U, smoothCKDirac F (complexToCK z) = 0) ↔
      DifferentiableOn ℂ (fun w => cliffordComplexHom (F (complexToCK w))) U := by
  constructor
  · intro h z hz
    exact ((smoothCKDirac_eq_zero_iff_differentiableAt (hF z hz)).1 (h z hz)).differentiableWithinAt
  · intro h z hz
    exact (smoothCKDirac_eq_zero_iff_differentiableAt (hF z hz)).2
      (h.differentiableAt (hU.mem_nhds hz))

/-- The isomorphism `Cl_{0,1} ≃ ℂ` of `ℝ`-algebras. -/
def cliffordComplexEquiv : EuclideanCliffordAlgebra 1 ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofBijective cliffordComplexHom cliffordComplexHom_bijective

/-- `ℝ × ℝ¹` as the plane `ℂ`: `(x₀, x₁) ↦ x₀ + i x₁`. -/
def ckToComplex : ℝ × EuclideanPoint 1 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint 1)) +
    (Complex.ofRealCLM.smulRight I).comp
      ((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint 1)))

theorem ckToComplex_complexToCK (z : ℂ) : ckToComplex (complexToCK z) = z := by
  simp [ckToComplex, re_add_im]

/-- **Every holomorphic function is monogenic in the plane** [DSS92, II.1.13]: for `g : ℂ → ℂ`
complex differentiable at `z`, `F(x₀, x₁) = g(x₀ + i x₁)`, read in `Cl_{0,1}`, satisfies
`(∂₀ + e₁ ∂₁) F = 0` at `(Re z, Im z)`. -/
theorem smoothCKDirac_eq_zero_of_differentiableAt {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) :
    smoothCKDirac (fun p => cliffordComplexEquiv.symm (g (ckToComplex p))) (complexToCK z) = 0 := by
  have hc : DifferentiableAt ℝ (ckCoordinates fun p => cliffordComplexEquiv.symm (g (ckToComplex p)))
      (complexToCK z) := by
    have h1 : DifferentiableAt ℝ (fun p => g (ckToComplex p)) (complexToCK z) := by
      have hg' : DifferentiableAt ℝ g (ckToComplex (complexToCK z)) := by
        rw [ckToComplex_complexToCK]
        exact hg.restrictScalars ℝ
      exact hg'.comp (complexToCK z) ckToComplex.differentiableAt
    set L : ℂ →L[ℝ] EuclideanCliffordCoordinates 1 := LinearMap.toContinuousLinearMap
      ((euclideanCliffordCoordinateEquiv 1).toLinearMap ∘ₗ
        cliffordComplexEquiv.symm.toLinearEquiv.toLinearMap)
    exact L.differentiableAt.comp _ h1
  rw [smoothCKDirac_eq_zero_iff_differentiableAt hc]
  have he : ∀ x, cliffordComplexHom (cliffordComplexEquiv.symm x) = x := fun x =>
    cliffordComplexEquiv.apply_symm_apply x
  simp only [he, ckToComplex_complexToCK]
  exact hg

end CliffordAnalysis
