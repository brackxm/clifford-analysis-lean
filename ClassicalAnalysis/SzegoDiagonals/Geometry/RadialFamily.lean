/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SmoothDomain.ParallelDomain
public import ClassicalAnalysis.SzegoDiagonals.Variation.CounterexampleCore
public import ClassicalAnalysis.SmoothDomain.UnitBallDomain
public import ClassicalAnalysis.Sphere.Polar

@[expose] public section

/-!
# Localized radial perturbations of a smooth domain

Four smooth compactly supported scalar profiles `bᵢ` give the ambient vector field
`x ↦ (Σ i, tᵢ bᵢ(x)) • x`. For small amplitudes the map

`Φ_t(x) = x + (Σ i, tᵢ bᵢ(x)) • x`

is a global diffeomorphism (a Lipschitz perturbation of the identity), it fixes the origin
and moves a smooth domain by `SmoothDomain.map`.
-/

noncomputable section

open Filter Metric Set Topology InnerProductSpace MeasureTheory
open scoped ContDiff NNReal

namespace ClassicalAnalysis.SzegoDiagonals.ExistingRadialFamily

/-- The ambient Euclidean space `ℝ^m`. -/
abbrev Ambient (m : ℕ) := EuclideanSpace ℝ (Fin m)

section Perturbation

variable {m : ℕ} {F : Ambient m → Ambient m} {K : ℝ≥0}

/-- A globally Lipschitz perturbation of the identity approximates the identity
with the same constant. -/
theorem approximates_add_id (hF : LipschitzWith K F) :
    ApproximatesLinearOn (fun x => x + F x)
      ((ContinuousLinearEquiv.refl ℝ (Ambient m) : Ambient m ≃L[ℝ] Ambient m) :
        Ambient m →L[ℝ] Ambient m) univ K := by
  rw [ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith]
  convert hF.lipschitzOnWith using 1
  funext x
  simp

/-- The derivative of `id + F` is injective when the Lipschitz constant of `F`
is less than one. -/
theorem injective_add_id_deriv (hF : LipschitzWith K F) (hK : (K : ℝ) < 1)
    (x : Ambient m) :
    Function.Injective (ContinuousLinearMap.id ℝ (Ambient m) + fderiv ℝ F x) := by
  intro v₁ v₂ hv
  rw [← sub_eq_zero]
  set v := v₁ - v₂
  have hv0 : (ContinuousLinearMap.id ℝ (Ambient m) + fderiv ℝ F x) v = 0 := by
    rw [map_sub, hv, sub_self]
  have hveq : v = -(fderiv ℝ F x v) := by
    rw [add_apply, ContinuousLinearMap.id_apply] at hv0
    exact eq_neg_of_add_eq_zero_left hv0
  have hnorm : ‖v‖ ≤ (K : ℝ) * ‖v‖ := by
    calc
      ‖v‖ = ‖fderiv ℝ F x v‖ := by
        simpa only [norm_neg] using congrArg norm hveq
      _ ≤ ‖fderiv ℝ F x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K : ℝ) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hF) (norm_nonneg v)
  have hz : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp hz

/-- The derivative `id + DF(x)` of the perturbation `id + F` of the identity, for `F` Lipschitz with
constant `K < 1`, as a continuous linear automorphism of `ℝ^m`. -/
def addIdDeriv (hF : LipschitzWith K F) (hK : (K : ℝ) < 1) (x : Ambient m) :
    Ambient m ≃L[ℝ] Ambient m :=
  (LinearEquiv.ofInjectiveEndo _ (injective_add_id_deriv hF hK x)).toContinuousLinearEquiv

theorem coe_addIdDeriv (hF : LipschitzWith K F) (hK : (K : ℝ) < 1) (x : Ambient m) :
    (addIdDeriv hF hK x : Ambient m →L[ℝ] Ambient m) =
      ContinuousLinearMap.id ℝ (Ambient m) + fderiv ℝ F x := by
  ext v
  rfl

theorem add_id_admissible (hK : (K : ℝ) < 1) :
    Subsingleton (Ambient m) ∨ K <
      ‖(((ContinuousLinearEquiv.refl ℝ (Ambient m)).symm :
        Ambient m ≃L[ℝ] Ambient m) : Ambient m →L[ℝ] Ambient m)‖₊⁻¹ := by
  rcases subsingleton_or_nontrivial (Ambient m) with h | h
  · exact Or.inl h
  · right
    have h1 : ‖(((ContinuousLinearEquiv.refl ℝ (Ambient m)).symm :
        Ambient m ≃L[ℝ] Ambient m) : Ambient m →L[ℝ] Ambient m)‖₊ = 1 := by
      rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
        ContinuousLinearMap.nnNorm_id]
    rw [h1, inv_one, ← NNReal.coe_lt_coe]
    exact hK

/-- A genuine global smooth diffeomorphism, obtained from a small smooth
Lipschitz perturbation of the identity. -/
def addIdDiffeo (hFs : ContDiff ℝ ∞ F) (hF : LipschitzWith K F)
    (hK : (K : ℝ) < 1) : EuclideanDiffeo m where
  toHomeomorph := (approximates_add_id hF).toHomeomorph _ (add_id_admissible hK)
  deriv := addIdDeriv hF hK
  contDiff := contDiff_id.add hFs
  hasFDerivAt x := by
    rw [coe_addIdDeriv]
    exact (hasFDerivAt_id x).add ((hFs.differentiable (by simp)) x).hasFDerivAt

@[simp]
theorem addIdDiffeo_apply (hFs : ContDiff ℝ ∞ F) (hF : LipschitzWith K F)
    (hK : (K : ℝ) < 1) (x : Ambient m) :
    (addIdDiffeo hFs hF hK).toHomeomorph x = x + F x := rfl

end Perturbation

/-- Four actual smooth compactly supported scalar profiles. -/
structure RadialProfiles (m : ℕ) where
  /-- The four scalar profiles `bᵢ`. -/
  bump : Fin 4 → Ambient m → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (bump i)
  compact : ∀ i, HasCompactSupport (bump i)

namespace RadialProfiles

variable {m : ℕ} (P : RadialProfiles m)

/-- The radial vector field `bᵢ(x) x` of the `i`-th profile. -/
def vectorField (i : Fin 4) (x : Ambient m) : Ambient m := P.bump i x • x

theorem smooth_vectorField (i : Fin 4) : ContDiff ℝ ∞ (P.vectorField i) :=
  (P.smooth i).smul contDiff_id

theorem compact_vectorField (i : Fin 4) : HasCompactSupport (P.vectorField i) :=
  (P.compact i).smul_right

theorem exists_vectorField_lipschitz (i : Fin 4) : ∃ K, LipschitzWith K (P.vectorField i) :=
  ContDiff.lipschitzWith_of_hasCompactSupport (P.compact_vectorField i)
    (P.smooth_vectorField i) (by simp)

/-- A Lipschitz constant `Lᵢ` of the vector field `bᵢ(x) x`, chosen once and for all. -/
def lip (i : Fin 4) : ℝ≥0 := (P.exists_vectorField_lipschitz i).choose

theorem vectorField_lipschitz (i : Fin 4) : LipschitzWith (P.lip i) (P.vectorField i) :=
  (P.exists_vectorField_lipschitz i).choose_spec

/-- The perturbation field `∑ᵢ tᵢ bᵢ(x) x` at amplitudes `t`. -/
def field (t : Parameters) (x : Ambient m) : Ambient m :=
  ∑ i : Fin 4, t i • P.vectorField i x

/-- The Lipschitz bound `∑ᵢ |tᵢ| Lᵢ` of the perturbation field at amplitudes `t`. -/
def lipSum (t : Parameters) : ℝ≥0 := ∑ i : Fin 4, ‖t i‖₊ * P.lip i

theorem field_lipschitz (t : Parameters) : LipschitzWith (P.lipSum t) (P.field t) := by
  have h (i : Fin 4) := (lipschitzWith_smul (t i)).comp (P.vectorField_lipschitz i)
  unfold lipSum field
  simpa only [Fin.sum_univ_four, Function.comp_apply] using
    (((h 0).add (h 1)).add (h 2)).add (h 3)

theorem smooth_field (t : Parameters) : ContDiff ℝ ∞ (P.field t) :=
  ContDiff.sum fun i _ => (P.smooth_vectorField i).const_smul (t i)

@[simp]
theorem field_zero (t : Parameters) : P.field t 0 = 0 := by
  simp [field, vectorField]

@[simp]
theorem zero_field (x : Ambient m) : P.field 0 x = 0 := by simp [field]

/-- The radial increment `ρ_t(x) = ∑ᵢ tᵢ bᵢ(x)`; the perturbed point is `(1 + ρ_t(x)) x`. -/
def radialIncrement (t : Parameters) (x : Ambient m) : ℝ :=
  ∑ i : Fin 4, t i * P.bump i x

theorem field_eq_radialIncrement (t : Parameters) (x : Ambient m) :
    P.field t x = P.radialIncrement t x • x := by
  simp only [field, vectorField, radialIncrement, smul_smul, Finset.sum_smul]

theorem continuous_lipSum : Continuous (fun t : Parameters => (P.lipSum t : ℝ)) := by
  have heq : (fun t : Parameters => (P.lipSum t : ℝ)) =
      fun t => ∑ i : Fin 4, |t i| * (P.lip i : ℝ) := by
    funext t
    simp [lipSum, Real.norm_eq_abs]
  rw [heq]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).abs.mul continuous_const

theorem exists_amplitude_radius : ∃ r : ℝ, 0 < r ∧
    ∀ t ∈ ball (0 : Parameters) r, (P.lipSum t : ℝ) < 1 := by
  have hopen : IsOpen {t : Parameters | (P.lipSum t : ℝ) < 1} :=
    isOpen_lt P.continuous_lipSum continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simp [lipSum])
  exact ⟨r, hr, fun t ht => hball ht⟩

/-- A radius of amplitudes on whose open ball the Lipschitz bound `lipSum t` stays below `1`. -/
def amplitudeRadius : ℝ := P.exists_amplitude_radius.choose

theorem amplitudeRadius_pos : 0 < P.amplitudeRadius :=
  P.exists_amplitude_radius.choose_spec.1

theorem lipSum_lt_one {t : Parameters} (ht : t ∈ ball 0 P.amplitudeRadius) :
    (P.lipSum t : ℝ) < 1 := P.exists_amplitude_radius.choose_spec.2 t ht

/-- The global smooth diffeomorphism `x ↦ (1 + ∑ᵢ tᵢ bᵢ(x)) x` of `ℝ^m`, for amplitudes whose
Lipschitz bound is below `1`. -/
def diffeo (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) : EuclideanDiffeo m :=
  addIdDiffeo (P.smooth_field t) (P.field_lipschitz t) ht

@[simp]
theorem diffeo_apply (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) (x : Ambient m) :
    (P.diffeo t ht).toHomeomorph x = (1 + P.radialIncrement t x) • x := by
  rw [diffeo, addIdDiffeo_apply, P.field_eq_radialIncrement, add_smul, one_smul]

theorem diffeo_zero (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) :
    (P.diffeo t ht).toHomeomorph 0 = 0 := by simp

@[simp]
theorem diffeo_symm_zero (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) :
    (P.diffeo t ht).toHomeomorph.symm 0 = 0 := by
  apply (P.diffeo t ht).toHomeomorph.injective
  simp

/-- The actual image domain for admissible parameters. The fallback only makes
the definition total outside the open parameter neighborhood. -/
def domain (D : SmoothDomain m) (t : Parameters) : SmoothDomain m :=
  if ht : (P.lipSum t : ℝ) < 1 then D.map (P.diffeo t ht) else D

theorem domain_eq_map (D : SmoothDomain m) {t : Parameters}
    (ht : (P.lipSum t : ℝ) < 1) :
    P.domain D t = D.map (P.diffeo t ht) := by simp [domain, ht]

/-- Only the active scalar profiles contribute to the radial increment. -/
theorem radialIncrement_isometry_of_bump (t : Parameters)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hfix : ∀ i, t i ≠ 0 → ∀ x, P.bump i (e x) = P.bump i x)
    (x : Ambient m) :
    P.radialIncrement t (e x) = P.radialIncrement t x := by
  unfold radialIncrement
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : t i = 0
  · simp [hi]
  · rw [hfix i hi x]

/-- An invariant radial increment gives equivariance of the actual
diffeomorphism and its inverse. -/
theorem diffeo_isometry_comm (t : Parameters)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hinc : ∀ x, P.radialIncrement t (e x) = P.radialIncrement t x)
    (ht : (P.lipSum t : ℝ) < 1) (x : Ambient m) :
    (P.diffeo t ht).toHomeomorph (e x) =
      e ((P.diffeo t ht).toHomeomorph x) := by
  rw [P.diffeo_apply, P.diffeo_apply, hinc, map_smul]

theorem diffeo_symm_isometry_comm (t : Parameters)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hinc : ∀ x, P.radialIncrement t (e x) = P.radialIncrement t x)
    (ht : (P.lipSum t : ℝ) < 1) (x : Ambient m) :
    (P.diffeo t ht).toHomeomorph.symm (e x) =
      e ((P.diffeo t ht).toHomeomorph.symm x) := by
  let h := (P.diffeo t ht).toHomeomorph
  apply h.injective
  change h (h.symm (e x)) = h (e (h.symm x))
  rw [h.apply_symm_apply]
  change e x = (P.diffeo t ht).toHomeomorph (e ((P.diffeo t ht).toHomeomorph.symm x))
  rw [P.diffeo_isometry_comm t e hinc ht, Homeomorph.apply_symm_apply]

/-- Invariant radial profiles preserve every defining-function symmetry of
the original domain, including the total-definition fallback. -/
theorem domain_rho_isometry (D : SmoothDomain m) (t : Parameters)
    (e : Ambient m ≃ₗᵢ[ℝ] Ambient m)
    (hinc : ∀ x, P.radialIncrement t (e x) = P.radialIncrement t x)
    (hD : ∀ x, D.ρ (e x) = D.ρ x) (x : Ambient m) :
    (P.domain D t).ρ (e x) = (P.domain D t).ρ x := by
  by_cases ht : (P.lipSum t : ℝ) < 1
  · rw [P.domain_eq_map D ht]
    simp only [SmoothDomain.map_ρ]
    rw [P.diffeo_symm_isometry_comm t e hinc ht, hD]
  · simpa only [domain, dite_eq_right ht] using hD x

theorem zero_mem_domain (D : SmoothDomain m) (hD : (0 : Ambient m) ∈ D.inner)
    (t : Parameters) : (0 : Ambient m) ∈ (P.domain D t).inner := by
  by_cases ht : (P.lipSum t : ℝ) < 1
  · rw [P.domain_eq_map D ht]
    change D.ρ ((P.diffeo t ht).toHomeomorph.symm 0) < 0
    rw [P.diffeo_symm_zero]
    exact hD
  · simpa [domain, ht] using hD

/-- Exact radial description of the boundary as an image, with no asymptotic
error and no postulated domain geometry. -/
theorem domain_boundary (D : SmoothDomain m) {t : Parameters}
    (ht : (P.lipSum t : ℝ) < 1) :
    (P.domain D t).boundary =
      (fun x => (1 + P.radialIncrement t x) • x) '' D.boundary := by
  rw [P.domain_eq_map D ht, SmoothDomain.map_boundary]
  congr 1
  funext x
  exact P.diffeo_apply t ht x

/-- At zero amplitude the defining function itself is unchanged. -/
theorem domain_zero_rho (D : SmoothDomain m) (x : Ambient m) :
    (P.domain D 0).ρ x = D.ρ x := by
  have ht : (P.lipSum 0 : ℝ) < 1 := by simp [lipSum]
  have heq (y : Ambient m) : (P.diffeo 0 ht).toHomeomorph y = y := by
    simp [diffeo_apply, radialIncrement]
  have hinv : (P.diffeo 0 ht).toHomeomorph.symm x = x := by
    apply (P.diffeo 0 ht).toHomeomorph.injective
    rw [Homeomorph.apply_symm_apply, heq]
  rw [P.domain_eq_map D ht]
  change D.ρ ((P.diffeo 0 ht).toHomeomorph.symm x) = D.ρ x
  rw [hinv]

/-- Zero amplitude gives exactly the original smooth-domain object. -/
@[simp]
theorem domain_zero (D : SmoothDomain m) : P.domain D 0 = D := by
  have hrho : (P.domain D 0).ρ = D.ρ := funext (P.domain_zero_rho D)
  generalize heq : P.domain D 0 = D' at hrho ⊢
  cases D
  cases D'
  cases hrho
  rfl

end RadialProfiles

end ClassicalAnalysis.SzegoDiagonals.ExistingRadialFamily

namespace ClassicalAnalysis

variable {m : ℕ}

namespace SzegoDiagonals.ExistingRadialFamily

/-- A positive displacement at one spherical point produces an actual domain
different from the unit ball. -/
theorem domain_ne_ball_of_increment_pos {m : ℕ} (P : RadialProfiles m) {t : Parameters}
    (ht : (P.lipSum t : ℝ) < 1) (θ : unitSphere m)
    (hinc : 0 < P.radialIncrement t (θ : Ambient m)) :
    P.domain (unitBallDomain m) t ≠ unitBallDomain m := by
  have hnorm : ‖(θ : Ambient m)‖ = 1 := mem_unitSphere_iff.mp θ.property
  have hθ : (θ : Ambient m) ∈ (unitBallDomain m).boundary := by
    change ‖(θ : Ambient m)‖ ^ 2 - 1 = 0
    rw [hnorm]
    norm_num
  let a : ℝ := 1 + P.radialIncrement t (θ : Ambient m)
  have ha : 1 < a := by dsimp [a]; linarith
  have hz : a • (θ : Ambient m) ∈ (P.domain (unitBallDomain m) t).boundary := by
    rw [P.domain_boundary _ ht]
    exact ⟨(θ : Ambient m), hθ, rfl⟩
  intro heq
  rw [heq] at hz
  change ‖a • (θ : Ambient m)‖ ^ 2 - 1 = 0 at hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a), hnorm,
    mul_one] at hz
  nlinarith

/-- The actual spherical integral used to normalize one ambient radial bump. -/
def capMass (v : unitSphere m) (r : ℝ) : ℝ :=
  ∫ θ : unitSphere m, radialBump (v : Ambient m) r (θ : Ambient m) ∂sphereMeasure m

theorem capMass_pos (v : unitSphere m) {r : ℝ} (hr : 0 < r) : 0 < capMass v r := by
  have hc : Continuous (fun θ : unitSphere m =>
      radialBump (v : Ambient m) r (θ : Ambient m)) :=
    (contDiff_radialBump (v : Ambient m) r).continuous.comp continuous_subtype_val
  apply integral_pos_of_integrable_nonneg_ne_zero hc
    (integrable_sphereMeasure_of_continuous hc)
    (fun θ => (radialBump_mem_Icc (v : Ambient m) r (θ : Ambient m)).1)
    (x := v)
  rw [radialBump_eq_one hr (by simpa using hr.le)]
  norm_num

/-- A normalized zonal cap, extended smoothly to the entire ambient space. -/
def capProfile (v : unitSphere m) (r : ℝ) (x : Ambient m) : ℝ :=
  (capMass v r)⁻¹ * radialBump (v : Ambient m) r x

theorem smooth_capProfile (v : unitSphere m) (r : ℝ) :
    ContDiff ℝ ∞ (capProfile v r) :=
  contDiff_const.mul (contDiff_radialBump (v : Ambient m) r)

theorem compact_capProfile (v : unitSphere m) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (capProfile v r) :=
  (hasCompactSupport_radialBump (v : Ambient m) hr).mul_left

theorem capProfile_nonneg (v : unitSphere m) {r : ℝ} (hr : 0 < r) (x : Ambient m) :
    0 ≤ capProfile v r x :=
  mul_nonneg (inv_nonneg.mpr (capMass_pos v hr).le) (radialBump_mem_Icc _ _ _).1

theorem capProfile_self_pos (v : unitSphere m) {r : ℝ} (hr : 0 < r) :
    0 < capProfile v r (v : Ambient m) := by
  rw [capProfile, radialBump_eq_one hr (by simpa using hr.le), mul_one]
  exact inv_pos.mpr (capMass_pos v hr)

theorem integral_capProfile (v : unitSphere m) {r : ℝ} (hr : 0 < r) :
    (∫ θ : unitSphere m, capProfile v r (θ : Ambient m) ∂sphereMeasure m) = 1 := by
  change (∫ θ : unitSphere m,
    (capMass v r)⁻¹ * radialBump (v : Ambient m) r (θ : Ambient m) ∂sphereMeasure m) = 1
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (capMass_pos v hr).ne'

/-- Its support lies in the cap of ambient radius `2r`. -/
theorem support_capProfile_subset (v : unitSphere m) {r : ℝ} (hr : 0 < r) :
    Function.support (capProfile v r) ⊆ ball (v : Ambient m) (2 * r) := by
  intro x hx
  by_contra hball
  have hdist : 2 * r ≤ ‖x - (v : Ambient m)‖ := by
    simpa only [mem_ball, dist_eq_norm, not_lt] using hball
  apply hx
  rw [capProfile, radialBump_eq_zero hr hdist, mul_zero]

/-- Explicit normalized profiles at any four prescribed spherical centers. -/
def normalizedProfiles (v : Fin 4 → unitSphere m) (r : ℝ) (hr : 0 < r) : RadialProfiles m where
  bump i := capProfile (v i) r
  smooth i := smooth_capProfile (v i) r
  compact i := compact_capProfile (v i) hr

theorem normalizedProfiles_disjoint (v : Fin 4 → unitSphere m) {r : ℝ} (hr : 0 < r)
    (hsep : ∀ i j : Fin 4, i ≠ j →
      4 * r ≤ dist (v i : Ambient m) (v j : Ambient m))
    {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (Function.support ((normalizedProfiles v r hr).bump i))
      (Function.support ((normalizedProfiles v r hr).bump j)) := by
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  have hi := support_capProfile_subset (v i) hr hxi
  have hj := support_capProfile_subset (v j) hr hxj
  rw [mem_ball] at hi hj
  have htriangle := dist_triangle (v i : Ambient m) x (v j : Ambient m)
  rw [dist_comm (v i : Ambient m) x] at htriangle
  linarith [hsep i j hij]

/-- A concrete sequence of cap radii tending to zero. -/
def capWidth (k : ℕ) : ℝ := (1 / 16) * (1 / ((k : ℝ) + 1))

theorem capWidth_pos (k : ℕ) : 0 < capWidth k := by
  unfold capWidth
  positivity

theorem capWidth_le (k : ℕ) : capWidth k ≤ 1 / 16 := by
  have hden : 0 < (k : ℝ) + 1 := by positivity
  have hinv : 1 / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one hden]
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  exact mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1 / 16) hinv

theorem capWidth_tendsto : Tendsto capWidth atTop (𝓝 0) := by
  unfold capWidth
  simpa only [mul_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 16 : ℝ)

/-- The normalized profiles at four prescribed centers `v` on the sphere, with cap width `capWidth
k`. -/
def profilesAt (v : Fin 4 → unitSphere m) (k : ℕ) : RadialProfiles m :=
  normalizedProfiles v (capWidth k) (capWidth_pos k)

/-- Varying only one of the four amplitudes. -/
def singleAmplitude (i : Fin 4) (a : ℝ) : Parameters :=
  fun j => if j = i then a else 0

theorem continuous_singleAmplitude (i : Fin 4) : Continuous (singleAmplitude i) := by
  apply continuous_pi
  intro j
  change Continuous (fun a : ℝ => if j = i then a else 0)
  by_cases h : j = i
  · simp only [ite_eq_left h]
    exact continuous_id
  · simp only [ite_eq_right h]
    exact continuous_const

@[simp]
theorem singleAmplitude_zero (i : Fin 4) : singleAmplitude i 0 = 0 := by
  ext j
  simp [singleAmplitude]

theorem radialIncrement_singleAmplitude (P : RadialProfiles m)
    (i : Fin 4) (a : ℝ) (x : Ambient m) :
    P.radialIncrement (singleAmplitude i a) x = a * P.bump i x := by
  classical
  simp [RadialProfiles.radialIncrement, singleAmplitude]

theorem exists_small_singleAmplitude (P : RadialProfiles m) (i : Fin 4) :
    ∃ a : ℝ, 0 < a ∧ singleAmplitude i a ∈ ball 0 P.amplitudeRadius := by
  have hopen : IsOpen ((singleAmplitude i) ⁻¹' ball 0 P.amplitudeRadius) :=
    isOpen_ball.preimage (continuous_singleAmplitude i)
  have hzero : (0 : ℝ) ∈ (singleAmplitude i) ⁻¹' ball 0 P.amplitudeRadius := by
    simpa using P.amplitudeRadius_pos
  obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.mp hopen 0 hzero
  refine ⟨s / 2, half_pos hs, hsub ?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hs)]
  exact half_lt_self hs

/-- Genuine smooth domains obtained by radial perturbation of the existing
unit ball, with normalized caps of shrinking width. -/
def radialDomain (v : Fin 4 → unitSphere m) (k : ℕ) (t : Parameters) : SmoothDomain m :=
  (profilesAt v k).domain (unitBallDomain m) t

@[simp]
theorem radialDomain_zero (v : Fin 4 → unitSphere m) (k : ℕ) :
    radialDomain v k 0 = unitBallDomain m :=
  (profilesAt v k).domain_zero _

/-- Every cap direction genuinely changes the domain for a positive sufficiently
small amplitude; this is not a constant family hidden behind an interface. -/
theorem radialDomain_nonconstant (v : Fin 4 → unitSphere m) (k : ℕ) (i : Fin 4) :
    ∃ a : ℝ, 0 < a ∧
      singleAmplitude i a ∈ ball 0 (profilesAt v k).amplitudeRadius ∧
      radialDomain v k (singleAmplitude i a) ≠ unitBallDomain m := by
  obtain ⟨a, ha, ht⟩ := exists_small_singleAmplitude (profilesAt v k) i
  refine ⟨a, ha, ht, domain_ne_ball_of_increment_pos (profilesAt v k)
    ((profilesAt v k).lipSum_lt_one ht) (v i) ?_⟩
  rw [radialIncrement_singleAmplitude]
  exact mul_pos ha (capProfile_self_pos (v i) (capWidth_pos k))

theorem zero_mem_radialDomain (v : Fin 4 → unitSphere m) (k : ℕ) (t : Parameters) :
    (0 : Ambient m) ∈ (radialDomain v k t).inner := by
  apply (profilesAt v k).zero_mem_domain
  change ‖(0 : Ambient m)‖ ^ 2 - 1 < 0
  norm_num

theorem radialDomain_boundary (v : Fin 4 → unitSphere m) (k : ℕ) {t : Parameters}
    (ht : t ∈ ball 0 (profilesAt v k).amplitudeRadius) :
    (radialDomain v k t).boundary =
      (fun θ => (1 + ∑ i : Fin 4, t i * capProfile (v i) (capWidth k) θ) • θ) ''
        (unitBallDomain m).boundary :=
  (profilesAt v k).domain_boundary _ ((profilesAt v k).lipSum_lt_one ht)

end SzegoDiagonals.ExistingRadialFamily

end ClassicalAnalysis
