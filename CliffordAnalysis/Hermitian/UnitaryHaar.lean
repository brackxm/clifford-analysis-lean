/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.SpecialOrthogonalHaar
public import CliffordAnalysis.Hermitian.ComplexStructureCover
public import ClassicalAnalysis.SphericalHarmonics.UnitaryInvariantPolynomial

/-!
# The Haar measure of `Ũ(n)` and its rotation average

The continuous wavelet transforms of [BDeSDeSS09, §§6–7] integrate over `s ∈ Ũ(n)`, with "the Haar
measure `ds` of `Ũ(n)`". The rotations `X ↦ s X s̄` of `s ∈ Ũ(n)` are the rotations of `ℝ^{2n}` commuting
with the complex structure `J`, the unitary group `U(n) = SO_J(2n)`:

* `unitaryRotation n` — `SO_J(2n)` as a closed subgroup of `SO(2n)`, hence a compact topological group;
* `exists_unitaryRotation_rotationAct_eq` — **`U(n)` is transitive on `S^{2n−1}`**, `n ≥ 1`, from the
  transitivity of `O_J(2n)` (`exists_unitary_linearSubstMap_eq_single`) and `det A = |det(B + iC)|² ≥ 0`
  for the rotations commuting with `J` (`det_eq_normSq`);
* `unitaryHaar n` — its Haar measure, normalized to the total mass `σ(S^{2n−1})` and read on `SO(2n)`;
* `lintegral_unitaryHaar_sphere`, `lintegral_unitaryHaar_Ioi` — **the rotation average**:
  `∫_{U(n)} H(R⁻¹ω₀) dR = ∫_{S^{2n−1}} H dσ` and `∫_{U(n)} ∫₀^∞ h(a R⁻¹ξ) da/a dR = ∫ h(u)/|u|^{2n} du`, as for
  `SO(2n)` (`Axial/SpecialOrthogonalHaar.lean`), the integrand need not be invariant;
* `spinRotation_mem_unitaryRotation_iff` — `s ∈ Spin_J(2n)` iff `X ↦ s X s̄` commutes with `J`, so the lift
  of `U(n)` to `Spin(2n)` lies in `Spin_J(2n) ⊆ Ũ(n)`;
* `unitarySpinHaar n` — the Haar measure `ds` of `Ũ(n)`, carried by `Ũ(n)` (`ae_unitarySpinHaar_mem`),
  with `∫ F(ρ(s)) ds = ∫ F dR` (`lintegral_unitarySpinHaar_comp`, `integral_unitarySpinHaar_comp`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Topology Set Matrix
open scoped ENNReal

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + n))
local notation "J₀" => standardComplexStructure n

/-! ## The group `U(n) = SO_J(2n)` -/

/-- The rotation `R` of `ℝ^{2n}` read in the coordinates `(x, y)` of `hermIdx`. -/
abbrev hermCoords (R : SpecialOrthogonal (n + n)) : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ :=
  (R : Matrix (Fin (n + n)) (Fin (n + n)) ℝ).submatrix (hermIdx n) (hermIdx n)

private theorem hermCoords_mul (R Q : SpecialOrthogonal (n + n)) :
    hermCoords (R * Q) = hermCoords R * hermCoords Q := by
  rw [hermCoords, hermCoords, hermCoords, Submonoid.coe_mul, submatrix_mul_equiv]

private theorem hermCoords_inv (R : SpecialOrthogonal (n + n)) :
    hermCoords R⁻¹ = star (hermCoords R) := by
  rw [hermCoords, hermCoords, coe_inv_specialOrthogonal, star_eq_conjTranspose, star_eq_conjTranspose,
    conjTranspose_submatrix]

variable (n) in
/-- **`U(n) = SO_J(2n)`**: the rotations of `ℝ^{2n}` commuting with the complex structure `J`. -/
def unitaryRotation : Subgroup (SpecialOrthogonal (n + n)) where
  carrier := {R | hermCoords R * J₀ = J₀ * hermCoords R}
  mul_mem' {R Q} hR hQ := by
    change hermCoords (R * Q) * J₀ = J₀ * hermCoords (R * Q)
    rw [hermCoords_mul, mul_assoc, hQ.out, ← mul_assoc, hR.out, mul_assoc]
  one_mem' := by
    change hermCoords 1 * J₀ = J₀ * hermCoords 1
    rw [hermCoords, OneMemClass.coe_one, submatrix_one_equiv, one_mul, mul_one]
  inv_mem' {R} hR := by
    change hermCoords R⁻¹ * J₀ = J₀ * hermCoords R⁻¹
    have hu : hermCoords R ∈ unitaryGroup (Fin 2 × Fin n) ℝ := by
      have h := (mem_specialOrthogonalGroup_iff.1 R.2).1
      rw [mem_unitaryGroup_iff] at h ⊢
      rw [hermCoords, star_eq_conjTranspose, conjTranspose_submatrix, submatrix_mul_equiv,
        ← star_eq_conjTranspose, h, submatrix_one_equiv]
    have hu' := mem_unitaryGroup_iff'.1 hu
    have hu'' := mem_unitaryGroup_iff.1 hu
    have hc : hermCoords R * J₀ = J₀ * hermCoords R := hR
    rw [hermCoords_inv]
    calc star (hermCoords R) * J₀ = star (hermCoords R) * J₀ * (hermCoords R * star (hermCoords R)) := by
          rw [hu'', mul_one]
      _ = star (hermCoords R) * (J₀ * hermCoords R) * star (hermCoords R) := by simp only [mul_assoc]
      _ = star (hermCoords R) * (hermCoords R * J₀) * star (hermCoords R) := by rw [hc]
      _ = J₀ * star (hermCoords R) := by rw [← mul_assoc (star (hermCoords R)), hu', one_mul]

private theorem mem_unitaryRotation_iff (R : SpecialOrthogonal (n + n)) :
    R ∈ unitaryRotation n ↔ hermCoords R * J₀ = J₀ * hermCoords R := Iff.rfl

theorem isClosed_unitaryRotation : IsClosed (unitaryRotation n : Set (SpecialOrthogonal (n + n))) := by
  have hc : Continuous fun R : SpecialOrthogonal (n + n) => hermCoords R :=
    (continuous_subtype_val.matrix_submatrix _ _)
  exact isClosed_eq (hc.mul continuous_const) (continuous_const.mul hc)

instance : CompactSpace (unitaryRotation n) :=
  isCompact_iff_compactSpace.1 isClosed_unitaryRotation.isCompact

/-! ## `U(n)` is transitive on the sphere -/

/-- `(x, y) ↦ x + n y` in `Fin (2n)`. -/
private def hermIdx₂ (n : ℕ) : Fin 2 × Fin n ≃ Fin (2 * n) := finProdFinEquiv

private theorem complexStructureMatrix_hermIdx₂ (p q : Fin 2 × Fin n) :
    complexStructureMatrix n (hermIdx₂ n p) (hermIdx₂ n q) = J₀ p q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have hb := b.isLt
  have hd := d.isLt
  fin_cases a <;> fin_cases c <;>
    simp [complexStructureMatrix, standardComplexStructure, hermIdx₂, finProdFinEquiv, Fin.ext_iff] <;>
    first | (intro h; omega) | (split_ifs <;> first | rfl | (exfalso; omega))

/-- A rotation of `ℝ^{2n}` commuting with `J` sending a unit vector `ω` to a fixed one. -/
private theorem exists_unitaryRotation_eq_single (hn : 0 < n) (ω : unitSphere (n + n)) :
    ∃ R ∈ unitaryRotation n, rotationAct R ω =
      EuclideanSpace.single (finCongr (two_mul n) ⟨0, by omega⟩) 1 := by
  set σ : Fin (2 * n) ≃ Fin (n + n) := finCongr (two_mul n)
  set x : Fin (2 * n) → ℝ := fun i => (ω : E) (σ i)
  obtain ⟨A, hAJ, hAx⟩ := exists_unitary_linearSubstMap_eq_single (by omega : 1 ≤ n) x
  have hx : ∑ k, x k ^ 2 = 1 := by
    have h := sum_sq_euclideanSpaceEquiv ω
    rw [← h]
    exact Equiv.sum_comp σ (fun i => (euclideanSpaceEquiv (n + n) ω) i ^ 2)
  rw [hx, Real.sqrt_one] at hAx
  set B : Matrix (Fin (n + n)) (Fin (n + n)) ℝ := (A : Matrix _ _ ℝ).submatrix σ.symm σ.symm
  have hBo : B ∈ orthogonalGroup (Fin (n + n)) ℝ := by
    have h := A.2
    rw [mem_orthogonalGroup_iff] at h ⊢
    rw [transpose_submatrix, submatrix_mul_equiv, h, submatrix_one_equiv]
  set τ : Fin 2 × Fin n ≃ Fin (2 * n) := (hermIdx n).trans σ.symm
  have hτ : τ = hermIdx₂ n := by
    ext p
    simp [τ, σ, hermIdx, hermIdx₂]
  have hC : B.submatrix (hermIdx n) (hermIdx n) = (A : Matrix _ _ ℝ).submatrix τ τ := rfl
  have hJ : J₀ = (complexStructureMatrix n).submatrix τ τ := by
    ext p q
    rw [submatrix_apply, hτ, complexStructureMatrix_hermIdx₂]
  have hcomm : B.submatrix (hermIdx n) (hermIdx n) * J₀ = J₀ * B.submatrix (hermIdx n) (hermIdx n) := by
    rw [hC, hJ, submatrix_mul_equiv, submatrix_mul_equiv, hAJ]
  have hdet : B.det = 1 := by
    have h1 : (B.submatrix (hermIdx n) (hermIdx n)).det = B.det := det_submatrix_equiv_self _ _
    have h2 := det_eq_normSq hcomm
    have h3 : B.det * B.det = 1 := by
      have h := congrArg det ((mem_orthogonalGroup_iff' _ _).1 hBo)
      rw [det_mul, det_transpose, det_one] at h
      exact h
    have h4 : 0 ≤ B.det := by rw [← h1, h2]; exact Complex.normSq_nonneg _
    nlinarith
  refine ⟨⟨B, mem_specialOrthogonalGroup_iff.2 ⟨hBo, hdet⟩⟩, hcomm, ?_⟩
  ext i
  rw [rotationAct_apply_coord]
  have h := congrFun hAx (σ.symm i)
  rw [linearSubstMap_apply] at h
  simp only [orthogonalMatrix] at h
  change ∑ k, A (σ.symm i) (σ.symm k) * (ω : E) k = _
  rw [← Equiv.sum_comp σ]
  simp only [Equiv.symm_apply_apply]
  rw [h]
  simp [σ, Fin.ext_iff, Pi.single_apply]

/-- **`U(n)` is transitive on `S^{2n−1}`**, `n ≥ 1`. -/
theorem exists_unitaryRotation_rotationAct_eq (hn : 0 < n) (ω η : unitSphere (n + n)) :
    ∃ R ∈ unitaryRotation n, rotationAct R ω = η := by
  obtain ⟨A, hA, hAω⟩ := exists_unitaryRotation_eq_single hn ω
  obtain ⟨B, hB, hBη⟩ := exists_unitaryRotation_eq_single hn η
  refine ⟨B⁻¹ * A, (unitaryRotation n).mul_mem ((unitaryRotation n).inv_mem hB) hA, ?_⟩
  rw [rotationAct_mul, hAω, ← hBη, rotationAct_inv, LinearIsometryEquiv.symm_apply_apply]

/-! ## The Haar measure and the rotation average -/

variable (n) in
/-- The Haar measure of `U(n)` on the subgroup, normalized to total mass `σ(S^{2n−1})`. -/
def unitaryRotationHaar : Measure (unitaryRotation n) :=
  sphereMeasure (n + n) univ • Measure.haarMeasure ⊤

instance : (unitaryRotationHaar n).IsMulLeftInvariant := by
  rw [unitaryRotationHaar]; infer_instance

private theorem unitaryRotationHaar_univ : unitaryRotationHaar n univ = sphereMeasure (n + n) univ := by
  rw [unitaryRotationHaar, smul_apply, smul_eq_mul]
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (unitaryRotation n)))
  rw [TopologicalSpace.PositiveCompacts.coe_top] at h
  rw [h, mul_one]

instance : IsFiniteMeasure (unitaryRotationHaar n) :=
  ⟨by rw [unitaryRotationHaar_univ]; exact sphereMeasure_univ_lt_top⟩

variable (n) in
/-- **The Haar measure of `U(n)`**, normalized to total mass `σ(S^{2n−1})`, as a measure on `SO(2n)`. -/
def unitaryHaar : Measure (SpecialOrthogonal (n + n)) :=
  Measure.map Subtype.val (unitaryRotationHaar n)

instance : IsFiniteMeasure (unitaryHaar n) := by
  rw [unitaryHaar]; infer_instance

/-- `unitaryHaar n` is carried by `U(n)`. -/
private theorem ae_unitaryHaar_mem : ∀ᵐ R ∂unitaryHaar n, R ∈ unitaryRotation n := by
  rw [unitaryHaar]
  exact (ae_map_iff measurable_subtype_coe.aemeasurable isClosed_unitaryRotation.measurableSet).2
    (Filter.Eventually.of_forall fun R => R.2)

private theorem lintegral_unitaryHaar (F : SpecialOrthogonal (n + n) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ R, F R ∂unitaryHaar n = ∫⁻ R, F R ∂unitaryRotationHaar n :=
  lintegral_map hF measurable_subtype_coe

private theorem continuous_unitaryRotationSphereSymm :
    Continuous fun p : unitaryRotation n × unitSphere (n + n) => rotationSphereSymm (p.1 : SpecialOrthogonal (n + n)) p.2 :=
  continuous_rotationSphereSymm.comp
    (f := fun p : unitaryRotation n × unitSphere (n + n) => ((p.1 : SpecialOrthogonal (n + n)), p.2)) (by fun_prop)

/-- The average over `U(n)` does not depend on the point, `n ≥ 1`. -/
private theorem lintegral_unitaryRotationSphereSymm_eq (hn : 0 < n) (H : unitSphere (n + n) → ℝ≥0∞)
    (ω η : unitSphere (n + n)) :
    ∫⁻ R, H (rotationSphereSymm (R : SpecialOrthogonal (n + n)) ω) ∂unitaryRotationHaar n =
      ∫⁻ R, H (rotationSphereSymm (R : SpecialOrthogonal (n + n)) η) ∂unitaryRotationHaar n := by
  obtain ⟨Q, hQK, hQ⟩ := exists_unitaryRotation_rotationAct_eq hn η ω
  have hω : ω = linearIsometrySphereHomeomorph (rotationAct Q) η := Subtype.ext hQ.symm
  rw [← lintegral_mul_left_eq_self _ (⟨Q, hQK⟩ : unitaryRotation n), hω]
  simp_rw [Subgroup.coe_mul, rotationSphereSymm_mul_apply]

/-- **The rotation average over `U(n)`**: for `n ≥ 1`, `ω₀ ∈ S^{2n−1}` and measurable `H ≥ 0`,
`∫_{U(n)} H(R⁻¹ ω₀) dR = ∫_{S^{2n−1}} H dσ`. -/
theorem lintegral_unitaryHaar_sphere (hn : 0 < n) {H : unitSphere (n + n) → ℝ≥0∞} (hH : Measurable H)
    (ω₀ : unitSphere (n + n)) :
    ∫⁻ R, H (rotationSphereSymm R ω₀) ∂unitaryHaar n = ∫⁻ ω, H ω ∂sphereMeasure (n + n) := by
  rw [lintegral_unitaryHaar (fun R => H (rotationSphereSymm R ω₀)) (hH.comp ((continuous_rotationSphereSymm.comp
    (continuous_id.prodMk continuous_const)).measurable))]
  set c := ∫⁻ R, H (rotationSphereSymm (R : SpecialOrthogonal (n + n)) ω₀) ∂unitaryRotationHaar n
  have hmeas : Measurable fun p : unitaryRotation n × unitSphere (n + n) =>
      H (rotationSphereSymm (p.1 : SpecialOrthogonal (n + n)) p.2) :=
    hH.comp continuous_unitaryRotationSphereSymm.measurable
  have hswap := lintegral_lintegral_swap (μ := sphereMeasure (n + n)) (ν := unitaryRotationHaar n)
    (f := fun ω R => H (rotationSphereSymm (R : SpecialOrthogonal (n + n)) ω)) (hmeas.comp measurable_swap).aemeasurable
  have hL : ∫⁻ ω, ∫⁻ R, H (rotationSphereSymm (R : SpecialOrthogonal (n + n)) ω) ∂unitaryRotationHaar n
      ∂sphereMeasure (n + n) = c * sphereMeasure (n + n) univ := by
    simp_rw [lintegral_unitaryRotationSphereSymm_eq hn H _ ω₀]
    rw [lintegral_const, mul_comm]
  have hR : ∫⁻ R, ∫⁻ ω, H (rotationSphereSymm (R : SpecialOrthogonal (n + n)) ω) ∂sphereMeasure (n + n)
      ∂unitaryRotationHaar n = sphereMeasure (n + n) univ * ∫⁻ ω, H ω ∂sphereMeasure (n + n) := by
    have : ∀ R : unitaryRotation n, ∫⁻ ω, H (rotationSphereSymm (R : SpecialOrthogonal (n + n)) ω)
        ∂sphereMeasure (n + n) = ∫⁻ ω, H ω ∂sphereMeasure (n + n) :=
      fun R => (measurePreserving_linearIsometrySphereHomeomorph _).lintegral_comp hH
    simp_rw [this]
    rw [lintegral_const, unitaryRotationHaar_univ, mul_comm]
  rw [hL, hR, mul_comm] at hswap
  exact (ENNReal.mul_right_inj (sphereMeasure_univ_ne_zero (by omega)) sphereMeasure_univ_lt_top.ne).1 hswap

/-- **The rotation average over `U(n)` on `ℝ^{2n} ∖ {0}`**: for `n ≥ 1`, `ξ ≠ 0` and measurable `h ≥ 0`,
`∫_{U(n)} ∫₀^∞ h(a R⁻¹ ξ) da/a dR = ∫ h(u)/|u|^{2n} du`. -/
theorem lintegral_unitaryHaar_Ioi (hn : 0 < n) {h : E → ℝ≥0∞} (hh : Measurable h) {ξ : E} (hξ : ξ ≠ 0) :
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h (a • (rotationAct R).symm ξ)) ∂unitaryHaar n =
      ∫⁻ u, ENNReal.ofReal (‖u‖ ^ (n + n))⁻¹ * h u :=
  lintegral_Ioi_of_lintegral_sphere (by omega) (fun hH ω₀ => lintegral_unitaryHaar_sphere hn hH ω₀) hh hξ

/-! ## The Haar measure of `Ũ(n)` -/

/-- The rotation of `s` is `spinHom s`. -/
private theorem coe_spinRotation (s : spinGroup (euclideanQuadraticForm (n + n))) :
    ((spinRotation s : SpecialOrthogonal (n + n)) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      ((spinHom s : orthogonalGroup (Fin (n + n)) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) := by
  rw [spinHom_apply]
  have h : spinOrthogonal (star s) * spinOrthogonal s = 1 := by
    rw [← spinOrthogonal_mul, spinGroup.mul_star_self, spinOrthogonal_one]
  change ((spinOrthogonal (star s) : orthogonalGroup (Fin (n + n)) ℝ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) = _
  rw [eq_inv_of_mul_eq_one_left h]

/-- **`s ∈ Spin_J(2n)` iff its rotation `X ↦ s X s̄` lies in `U(n)`.** -/
theorem spinRotation_mem_unitaryRotation_iff (s : spinGroup (euclideanQuadraticForm (n + n))) :
    spinRotation s ∈ unitaryRotation n ↔ (s : EuclideanCliffordAlgebra (n + n)) ∈ spinJ n := by
  rw [mem_spinJ_iff_commute, mem_unitaryRotation_iff, hermCoords, coe_spinRotation]
  rfl

variable (n) in
/-- **The Haar measure `ds` of `Ũ(n)`**, the image of `unitaryHaar n` under the section `spinLift` of
`Spin(2n) → SO(2n)`. -/
def unitarySpinHaar : Measure (spinGroup (euclideanQuadraticForm (n + n))) :=
  Measure.map spinLift (unitaryHaar n)

instance : IsFiniteMeasure (unitarySpinHaar n) := by
  rw [unitarySpinHaar]; infer_instance

theorem map_spinRotation_unitarySpinHaar : Measure.map spinRotation (unitarySpinHaar n) = unitaryHaar n := by
  rw [unitarySpinHaar, Measure.map_map measurable_spinRotation measurable_spinLift,
    show spinRotation ∘ spinLift = (id : SpecialOrthogonal (n + n) → SpecialOrthogonal (n + n)) from
      funext spinRotation_spinLift, Measure.map_id]

/-- **`ds` is carried by `Ũ(n)`**: almost every `s` lies in `Spin_J(2n) ⊆ Ũ(n)`. -/
theorem ae_unitarySpinHaar_mem :
    ∀ᵐ s : spinGroup (euclideanQuadraticForm (n + n)) ∂unitarySpinHaar n,
      (s : EuclideanCliffordAlgebra (n + n)) ∈ unitarySpin n := by
  have hm : MeasurableSet {s : spinGroup (euclideanQuadraticForm (n + n)) | spinRotation s ∈ unitaryRotation n} :=
    measurable_spinRotation isClosed_unitaryRotation.measurableSet
  have h : ∀ᵐ s ∂unitarySpinHaar n, spinRotation s ∈ unitaryRotation n := by
    rw [unitarySpinHaar, ae_map_iff measurable_spinLift.aemeasurable hm]
    filter_upwards [ae_unitaryHaar_mem] with R hR
    rw [spinRotation_spinLift]
    exact hR
  filter_upwards [h] with s hs
  exact mem_unitarySpin_of_mem_spinJ ((spinRotation_mem_unitaryRotation_iff s).1 hs)

/-- **`∫_{Ũ(n)} F(ρ(s)) ds = ∫_{U(n)} F dR`** for `F ≥ 0` measurable. -/
theorem lintegral_unitarySpinHaar_comp {F : SpecialOrthogonal (n + n) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F (spinRotation s) ∂unitarySpinHaar n = ∫⁻ R, F R ∂unitaryHaar n := by
  rw [unitarySpinHaar, lintegral_map (f := fun s => F (spinRotation s)) (hF.comp measurable_spinRotation)
    measurable_spinLift]
  simp only [spinRotation_spinLift]

/-- **`∫_{Ũ(n)} F(ρ(s)) ds = ∫_{U(n)} F dR`**. -/
theorem integral_unitarySpinHaar_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : SpecialOrthogonal (n + n) → G} (hF : AEStronglyMeasurable F (unitaryHaar n)) :
    ∫ s, F (spinRotation s) ∂unitarySpinHaar n = ∫ R, F R ∂unitaryHaar n := by
  have h1 : AEStronglyMeasurable (fun s => F (spinRotation s)) (unitarySpinHaar n) := by
    rw [← map_spinRotation_unitarySpinHaar] at hF
    exact hF.comp_aemeasurable measurable_spinRotation.aemeasurable
  rw [unitarySpinHaar] at h1 ⊢
  rw [integral_map measurable_spinLift.aemeasurable h1]
  simp only [spinRotation_spinLift]

/-- **The rotation average over `Ũ(n)`**: for `n ≥ 1`, `ξ ≠ 0` and measurable `h ≥ 0`,
`∫_{Ũ(n)} ∫₀^∞ h(a s̄ξs) da/a ds = ∫ h(u)/|u|^{2n} du`. -/
theorem lintegral_unitarySpinHaar_Ioi (hn : 0 < n) {h : E → ℝ≥0∞} (hh : Measurable h) {ξ : E} (hξ : ξ ≠ 0) :
    ∫⁻ s, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h (a • (rotationAct (spinRotation s)).symm ξ))
        ∂unitarySpinHaar n = ∫⁻ u, ENNReal.ofReal (‖u‖ ^ (n + n))⁻¹ * h u := by
  have hm : Measurable fun q : SpecialOrthogonal (n + n) × ℝ =>
      ENNReal.ofReal q.2⁻¹ * h (q.2 • (rotationAct q.1).symm ξ) :=
    (ENNReal.measurable_ofReal.comp measurable_snd.inv).mul (hh.comp (measurable_snd.smul
      (continuous_rotationAct_symm.comp (continuous_fst.prodMk continuous_const)).measurable))
  rw [lintegral_unitarySpinHaar_comp (F := fun R => ∫⁻ a in Ioi (0 : ℝ),
    ENNReal.ofReal a⁻¹ * h (a • (rotationAct R).symm ξ)) hm.lintegral_prod_right']
  exact lintegral_unitaryHaar_Ioi hn hh hξ

end CliffordAnalysis
