/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Geometry.ShapeBridge
public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialWeight
public import ClassicalAnalysis.SzegoDiagonals.Geometry.RadialJacobianFormula

@[expose] public section

/-!
# The derivative of the radial perturbations

The gradient of a mapped defining function, the derivative
`1 + ∑ tᵢ D(bᵢ x)` of the radial perturbation `x ↦ x + ∑ tᵢ bᵢ(x) x` as a dilation plus
a rank-one term, and the total first-jet expression for the surface Jacobian. Its
identification with the actual surface Jacobian of the perturbed unit ball follows.
-/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialJacobian

open ExistingRadialFamily

theorem gradient_map_eq_adjoint_symm {m : ℕ} (D : SmoothDomain m)
    (Ψ : EuclideanDiffeo m) (x : Ambient m) :
    gradient (D.map Ψ).ρ (Ψ.toHomeomorph x) =
      ((Ψ.deriv x).symm : Ambient m →L[ℝ] Ambient m).adjoint (gradient D.ρ x) := by
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  simpa only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.coe_coe] using
    (D.inner_gradient_map Ψ x ((Ψ.deriv x).symm v)).symm

/-- The derivative `1 + ∑ tᵢ D(φᵢ x)` at `x` of the radial perturbation `x ↦ x + ∑ tᵢ φᵢ(x) x`. -/
def radialDerivative {m : ℕ} (P : RadialProfiles m) (t : Parameters) (x : Ambient m) :
    Ambient m →L[ℝ] Ambient m :=
  ContinuousLinearMap.id ℝ (Ambient m) +
    ∑ i : Fin 4, t i • fderiv ℝ (P.vectorField i) x

theorem diffeo_deriv_eq_radialDerivative {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) (x : Ambient m) :
    ((P.diffeo t ht).deriv x : Ambient m →L[ℝ] Ambient m) = radialDerivative P t x := by
  change (addIdDeriv (P.field_lipschitz t) ht x : Ambient m →L[ℝ] Ambient m) = _
  rw [coe_addIdDeriv]
  congr 1
  have hfield : HasFDerivAt (P.field t)
      (∑ i : Fin 4, t i • fderiv ℝ (P.vectorField i) x) x := by
    have he : P.field t = ∑ i : Fin 4, t i • P.vectorField i := by
      ext y
      simp only [RadialProfiles.field, Finset.sum_apply, Pi.smul_apply]
    rw [he]
    exact HasFDerivAt.sum (u := Finset.univ) (fun i _ =>
      (((P.smooth_vectorField i).differentiable (by simp)) x).hasFDerivAt.const_smul (t i))
  exact hfield.fderiv

/-- A total first-jet expression for the actual surface Jacobian. -/
def radialJacobian {m : ℕ} (P : RadialProfiles m) (t : Parameters) (x : Ambient m) : ℝ :=
  ‖(radialDerivative P t x).inverse.adjoint x‖ * |(radialDerivative P t x).det|

theorem fderiv_vectorField {m : ℕ} (P : RadialProfiles m) (i : Fin 4) (x : Ambient m) :
    fderiv ℝ (P.vectorField i) x =
      P.bump i x • ContinuousLinearMap.id ℝ (Ambient m) +
        (fderiv ℝ (P.bump i) x).smulRight x := by
  have he : P.vectorField i = P.bump i • (id : Ambient m → Ambient m) := rfl
  rw [he]
  exact ((((P.smooth i).differentiable (by simp)) x).hasFDerivAt.smul
    (hasFDerivAt_id x)).fderiv

/-- The slope `∑ tᵢ ∇φᵢ(x)` of the radial perturbation. -/
def radialSlope {m : ℕ} (P : RadialProfiles m) (t : Parameters) (x : Ambient m) : Ambient m :=
  ∑ i : Fin 4, t i • gradient (P.bump i) x

/-- The derivative is the scalar dilation plus the expected rank-one term. -/
theorem radialDerivative_apply {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (x v : Ambient m) :
    radialDerivative P t x v =
      (1 + P.radialIncrement t x) • v + ⟪radialSlope P t x, v⟫_ℝ • x := by
  simp only [radialDerivative, add_apply, ContinuousLinearMap.id_apply,
    sum_apply, smul_apply, fderiv_vectorField,
    ContinuousLinearMap.smulRight_apply, smul_add, smul_smul,
    Finset.sum_add_distrib, ← Finset.sum_smul, radialSlope, sum_inner,
    real_inner_smul_left, SmoothDomain.inner_gradient_eq_fderiv,
    RadialProfiles.radialIncrement, add_smul, one_smul]
  module

theorem radialDerivative_eq {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (x : Ambient m) :
    radialDerivative P t x =
      (1 + P.radialIncrement t x) • ContinuousLinearMap.id ℝ (Ambient m) +
        (innerSL ℝ (radialSlope P t x)).smulRight x := by
  apply ContinuousLinearMap.ext
  intro v
  simpa only [add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply] using
    radialDerivative_apply P t x v

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialJacobian

/-! ## The actual surface Jacobian of the concrete radial perturbations

The first-jet formula below is proved from `SmoothDomain.mapJacobian` and
the actual diffeomorphism derivative.  Its extension to arbitrary amplitudes
uses the total continuous-linear-map inverse.  It agrees with the actual
surface Jacobian whenever the perturbation is admissible.
-/

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialJacobian

open ExistingRadialFamily ExistingShapeBridge

/-- Surface area transport is determined by the original normal and the
derivative of the diffeomorphism at the boundary point. -/
theorem mapJacobian_unitBall_eq (m : ℕ) (Ψ : EuclideanDiffeo m)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    (unitBallDomain m).mapJacobian Ψ x =
      ‖((Ψ.deriv x).symm : Ambient m →L[ℝ] Ambient m).adjoint x‖ *
        |(Ψ.deriv x : Ambient m →L[ℝ] Ambient m).det| := by
  rw [SmoothDomain.mapJacobian, gradient_map_eq_adjoint_symm]
  change ‖((Ψ.deriv x).symm : Ambient m →L[ℝ] Ambient m).adjoint
      (gradient (unitBallDefining m) x)‖ *
        |(Ψ.deriv x : Ambient m →L[ℝ] Ambient m).det| /
      ‖gradient (unitBallDefining m) x‖ = _
  rw [gradient_unitBallDefining, map_smul, norm_smul, norm_smul,
    norm_eq_one_of_mem_unitBall_boundary hx]
  norm_num
  ring

theorem actual_mapJacobian_eq_radialJacobian {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    (unitBallDomain m).mapJacobian (P.diffeo t ht) x = radialJacobian P t x := by
  rw [mapJacobian_unitBall_eq m _ hx, radialJacobian,
    ← diffeo_deriv_eq_radialDerivative P t ht x, ContinuousLinearMap.inverse_equiv]

theorem radialRadius_pos {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) {x : Ambient m}
    (hx : x ∈ (unitBallDomain m).boundary) : 0 < 1 + P.radialIncrement t x := by
  have h := (P.field_lipschitz t).dist_le_mul x 0
  rw [P.field_zero, dist_zero_right, dist_zero_right, P.field_eq_radialIncrement,
    norm_smul, norm_eq_one_of_mem_unitBall_boundary hx, Real.norm_eq_abs,
    mul_one, mul_one] at h
  have hlow := neg_abs_le (P.radialIncrement t x)
  linarith

/-- The actual surface Jacobian has the standard radial-graph formula. -/
theorem actual_mapJacobian_eq_radial_formula {m : ℕ} (hm : 0 < m)
    (P : RadialProfiles m) (t : Parameters) (ht : (P.lipSum t : ℝ) < 1)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    (unitBallDomain m).mapJacobian (P.diffeo t ht) x =
      (1 + P.radialIncrement t x) ^ (m - 1) *
        Real.sqrt (1 + ‖radialSlope P t x - ⟪radialSlope P t x, x⟫_ℝ • x‖ ^ 2 /
          (1 + P.radialIncrement t x) ^ 2) := by
  rw [mapJacobian_unitBall_eq m _ hx]
  have hlin : ((P.diffeo t ht).deriv x : Ambient m →L[ℝ] Ambient m) =
      RadialJacobianFormula.radialLinear (1 + P.radialIncrement t x) x
        (radialSlope P t x) := by
    rw [diffeo_deriv_eq_radialDerivative, radialDerivative_eq]
    rfl
  simpa only [finrank_euclideanSpace_fin] using
    RadialJacobianFormula.radial_surfaceJacobian ((P.diffeo t ht).deriv x)
      (radialRadius_pos P t ht hx)
      (by simpa only [finrank_euclideanSpace_fin] using hm) x (radialSlope P t x)
      hlin (norm_eq_one_of_mem_unitBall_boundary hx)

theorem slopeLinear_tangentialGradient_eq {m : ℕ} (P : RadialProfiles m)
    (θ : unitSphere m) (t : Parameters) :
    RadialGramDensity.slopeLinear
      (fun i => ExistingRadialWeight.tangentialGradient (P.bump i) θ) t =
        radialSlope P t θ - ⟪radialSlope P t θ, θ.1⟫_ℝ • θ.1 := by
  simp only [RadialGramDensity.slopeLinear, sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    ExistingRadialWeight.tangentialGradient, smul_sub, smul_smul,
    Finset.sum_sub_distrib, ← Finset.sum_smul, radialSlope, sum_inner,
    real_inner_smul_left]

theorem fderiv_vectorField_eq_zero_of_bump_zero {m : ℕ} (P : RadialProfiles m)
    (i : Fin 4) (hnonneg : ∀ y, 0 ≤ P.bump i y) {x : Ambient m}
    (hx : P.bump i x = 0) : fderiv ℝ (P.vectorField i) x = 0 := by
  have hmin : IsLocalMin (P.bump i) x := Eventually.of_forall fun y => by
    simpa only [hx] using hnonneg y
  have h := (((P.smooth i).differentiable (by simp)) x).hasFDerivAt.smul
    (hasFDerivAt_id x)
  have hf : fderiv ℝ (P.bump i) x = 0 := hmin.fderiv_eq_zero
  have he : P.vectorField i = P.bump i • (id : Ambient m → Ambient m) := rfl
  rw [he, h.fderiv, hf, hx]
  simp

/-- At a point where every other profile vanishes, the actual Jacobian
depends only on the single remaining amplitude. -/
theorem radialJacobian_eq_of_single_active {m : ℕ} (P : RadialProfiles m)
    (hnonneg : ∀ i y, 0 ≤ P.bump i y) (i : Fin 4) {x : Ambient m}
    (hinactive : ∀ j, j ≠ i → P.bump j x = 0)
    (t s : Parameters) (hts : t i = s i) :
    radialJacobian P t x = radialJacobian P s x := by
  have he : radialDerivative P t x = radialDerivative P s x := by
    unfold radialDerivative
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · simp only [hji, hts]
    · rw [fderiv_vectorField_eq_zero_of_bump_zero P j (hnonneg j) (hinactive j hji)]
      module
  rw [radialJacobian, radialJacobian, he]

theorem exists_single_active_of_disjoint {m : ℕ} (P : RadialProfiles m)
    (hdisjoint : ∀ i j, i ≠ j → Disjoint (Function.support (P.bump i))
      (Function.support (P.bump j))) (x : Ambient m) :
    ∃ i : Fin 4, ∀ j, j ≠ i → P.bump j x = 0 := by
  classical
  by_cases h : ∃ i : Fin 4, P.bump i x ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, fun j hji => ?_⟩
    by_contra hj
    exact Set.disjoint_left.mp (hdisjoint i j hji.symm) hi hj
  · exact ⟨0, fun j _ => by simpa using not_exists.mp h j⟩

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialJacobian

namespace ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

open ExistingRadialFamily ExistingShapeBridge ExistingRadialWeight ExistingRadialJacobian
open RadialGramDensity

theorem actual_mapJacobian_eq_profileDensity (m : ℕ) (hm : 4 ≤ m)
    (P : RadialProfiles m) (θ : unitSphere m) (t : Parameters)
    (ht : ((P).lipSum t : ℝ) < 1) :
    (unitBallDomain m).mapJacobian
      ((P).diffeo t ht) θ =
        profileDensity m hm P (m - 1) θ t := by
  have hθ : (θ : Ambient m) ∈ (unitBallDomain m).boundary := by
    simp [SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  rw [actual_mapJacobian_eq_radial_formula (by omega) _ t ht hθ,
    profileDensity, RadialGramDensity.density,
    slopeLinear_tangentialGradient_eq]
  have hr : RadialGramDensity.radius
      (fun i => (P).bump i θ) t =
      1 + (P).radialIncrement t θ := by
    simp only [RadialGramDensity.radius, RadialGramDensity.radiusLinear, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, RadialProfiles.radialIncrement]
  rw [hr]

theorem localized_radialJacobian_single_coordinate (m : ℕ) (_hm : 4 ≤ m)
    (P : RadialProfiles m) [SeparatedProfileAssumptions P] (x : Ambient m) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      radialJacobian (P) t x =
        radialJacobian (P) s x := by
  obtain ⟨i, hi⟩ := exists_single_active_of_disjoint
    (P)
    (SeparatedProfileAssumptions.disjoint (P := P)) x
  refine ⟨i, fun t s hts => radialJacobian_eq_of_single_active
    (P) ?_ i hi t s hts⟩
  intro j y
  exact SeparatedProfileAssumptions.nonneg (P := P) j y

theorem localized_actual_mapJacobian_single_coordinate (m : ℕ) (hm : 4 ≤ m)
    (P : RadialProfiles m) [SeparatedProfileAssumptions P] {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    ∃ i : Fin 4, ∀ (t s : Parameters)
      (ht : ((P).lipSum t : ℝ) < 1)
      (hs : ((P).lipSum s : ℝ) < 1),
      t i = s i →
      (unitBallDomain m).mapJacobian
        ((P).diffeo t ht) x =
      (unitBallDomain m).mapJacobian
        ((P).diffeo s hs) x := by
  obtain ⟨i, hi⟩ := localized_radialJacobian_single_coordinate m hm P x
  refine ⟨i, fun t s ht hs hts => ?_⟩
  rw [actual_mapJacobian_eq_radialJacobian _ t ht hx,
    actual_mapJacobian_eq_radialJacobian _ s hs hx]
  exact hi t s hts

end ClassicalAnalysis.SzegoDiagonals.ExistingGeneralRadial

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialJacobian

open ExistingRadialFamily ExistingShapeBridge

/-- The previously explicit cap density is exactly the actual pullback
surface Jacobian of the constructed domain, with exponent `m - 1`. -/
theorem actual_mapJacobian_eq_profileDensity (m : ℕ) (hm : 4 ≤ m)
    (k : ℕ) (θ : unitSphere m) (t : Parameters)
    (ht : ((ExistingLocalizedFamilies.profiles m hm k).lipSum t : ℝ) < 1) :
    (unitBallDomain m).mapJacobian
      ((ExistingLocalizedFamilies.profiles m hm k).diffeo t ht) θ =
        ExistingRadialWeight.profileDensity m hm k (m - 1) θ t :=
  ExistingGeneralRadial.actual_mapJacobian_eq_profileDensity m hm (ExistingLocalizedFamilies.profiles m hm k) θ t ht

/-- The actual normalized caps have a single active amplitude at every
boundary point, including points where all profiles vanish. -/
theorem localized_radialJacobian_single_coordinate (m : ℕ) (hm : 4 ≤ m)
    (k : ℕ) (x : Ambient m) :
    ∃ i : Fin 4, ∀ t s : Parameters, t i = s i →
      radialJacobian (ExistingLocalizedFamilies.profiles m hm k) t x =
        radialJacobian (ExistingLocalizedFamilies.profiles m hm k) s x := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.localized_radialJacobian_single_coordinate m hm (ExistingLocalizedFamilies.profiles m hm k) x

theorem localized_actual_mapJacobian_single_coordinate (m : ℕ) (hm : 4 ≤ m)
    (k : ℕ) {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    ∃ i : Fin 4, ∀ (t s : Parameters)
      (ht : ((ExistingLocalizedFamilies.profiles m hm k).lipSum t : ℝ) < 1)
      (hs : ((ExistingLocalizedFamilies.profiles m hm k).lipSum s : ℝ) < 1),
      t i = s i →
      (unitBallDomain m).mapJacobian
        ((ExistingLocalizedFamilies.profiles m hm k).diffeo t ht) x =
      (unitBallDomain m).mapJacobian
        ((ExistingLocalizedFamilies.profiles m hm k).diffeo s hs) x := by
  let : ExistingGeneralRadial.SeparatedProfileAssumptions (ExistingLocalizedFamilies.profiles m hm k) :=
    ExistingGeneralRadial.plateauProfiles_separated m hm k
  exact ExistingGeneralRadial.localized_actual_mapJacobian_single_coordinate m hm (ExistingLocalizedFamilies.profiles m hm k) hx

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialJacobian
