/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.SpecialOrthogonal
public import CliffordAnalysis.Spherical.Spin.SpinSurjective
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CliffordAnalysis.Axial.Domain

/-!
# The Haar measure of `SO(m)` and the rotation average

The continuous wavelet transform of [BS01, §4] integrates over the rotations, with the Haar
measure `ds` of `Spin(m)`.  This file builds that measure.

* `SpecialOrthogonal m` — the rotation group `SO(m)` of orthogonal `m × m` matrices of determinant
  `1`, a compact topological group (`instIsTopologicalGroupSpecialOrthogonal`,
  `instCompactSpaceSpecialOrthogonal`) acting on `ℝᵐ` by `rotationAct` (continuously,
  `continuous_rotationAct`);
* `rotationHaar m` — its Haar measure, normalized to the total mass `a_m = σ(S^{m−1})`
  (`rotationHaar_univ`);
* `lintegral_rotationHaar_sphere` — **the rotation average**: for `m ≥ 2`, `ω₀ ∈ S^{m−1}` and
  measurable `H ≥ 0` on the sphere, `∫_{SO(m)} H(R⁻¹ ω₀) dR = ∫_{S^{m−1}} H dσ`, since the left side is
  constant in `ω₀` (`SO(m)` is transitive on the sphere) and the Haar and surface measures are
  invariant;
* `lintegral_rotationHaar_Ioi` — its form on `ℝᵐ ∖ {0}`: for `ξ ≠ 0` and measurable `h ≥ 0`,
  `∫_{SO(m)} ∫₀^∞ h(a R⁻¹ ξ) da/a dR = ∫_{ℝᵐ} h(u)/|u|ᵐ du`, through polar coordinates;
* `spinRotation`, `spinLift`, `spinHaar` — `Spin(m) → SO(m)`, `s ↦ (x ↦ s x s̄)`, a section of it,
  and the Haar measure of `Spin(m)` on the `σ`-algebra pulled back from `SO(m)`
  (`instMeasurableSpaceSpin`): `∫ F(ρ(s)) ds = ∫ F dR` (`integral_spinHaar_comp`,
  `lintegral_spinHaar_comp`).

`Spin(m)` carries no topology here (`ℝ_{0,m}` has none), and its measure only sees sets that are
unions of fibres `{s, −s}`; every integrand of [BS01] is invariant under `s ↦ −s`
(`neg_mul_mul_star_neg`), so nothing is lost.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Topology Set
open scoped ENNReal

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The group `SO(m)` -/

variable (m) in
/-- **The rotation group** `SO(m)`: orthogonal `m × m` matrices of determinant `1`. -/
abbrev SpecialOrthogonal := ↥(Matrix.specialOrthogonalGroup (Fin m) ℝ)

/-- The inverse of a rotation is its transpose. -/
theorem coe_inv_specialOrthogonal (R : SpecialOrthogonal m) :
    ((R⁻¹ : SpecialOrthogonal m) : Matrix (Fin m) (Fin m) ℝ) = star (R : Matrix (Fin m) (Fin m) ℝ) :=
  rfl

instance instIsTopologicalGroupSpecialOrthogonal : IsTopologicalGroup (SpecialOrthogonal m) where
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, coe_inv_specialOrthogonal]
    exact continuous_star.comp continuous_subtype_val

theorem isCompact_specialOrthogonalGroup :
    IsCompact (Matrix.specialOrthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
  have hcl : IsClosed (Matrix.specialOrthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) := by
    have h : (Matrix.specialOrthogonalGroup (Fin m) ℝ : Set (Matrix (Fin m) (Fin m) ℝ)) =
        {A | star A * A = 1} ∩ {A | A * star A = 1} ∩ {A | A.det = 1} := by
      ext A
      simp only [SetLike.mem_coe, Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
        mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨?_, h1⟩, h2⟩
        exact mul_eq_one_comm.1 h1
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h2, h3⟩
    rw [h]
    refine ((isClosed_eq ?_ continuous_const).inter (isClosed_eq ?_ continuous_const)).inter
      (isClosed_eq (continuous_id.matrix_det) continuous_const)
    · exact continuous_star.mul continuous_id
    · exact continuous_id.mul continuous_star
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    hcl fun A hA => ?_
  have hU : A ∈ Matrix.unitaryGroup (Fin m) ℝ := (Matrix.mem_specialOrthogonalGroup_iff.1 hA).1
  simp only [mem_pi, mem_univ, mem_Icc, forall_const]
  intro i j
  have h := entry_norm_bound_of_unitary hU i j
  rw [Real.norm_eq_abs] at h
  exact abs_le.1 h

instance instCompactSpaceSpecialOrthogonal : CompactSpace (SpecialOrthogonal m) :=
  isCompact_iff_compactSpace.1 isCompact_specialOrthogonalGroup

instance : MeasurableSpace (SpecialOrthogonal m) := borel _

instance : BorelSpace (SpecialOrthogonal m) := ⟨rfl⟩

/-- A rotation as an element of `O(m)`. -/
def SpecialOrthogonal.toOrthogonal (R : SpecialOrthogonal m) : Matrix.orthogonalGroup (Fin m) ℝ :=
  ⟨R, (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).1⟩

theorem SpecialOrthogonal.toOrthogonal_mul (R Q : SpecialOrthogonal m) :
    (R * Q).toOrthogonal = R.toOrthogonal * Q.toOrthogonal := Subtype.ext rfl

theorem SpecialOrthogonal.toOrthogonal_one : (1 : SpecialOrthogonal m).toOrthogonal = 1 := Subtype.ext rfl

theorem SpecialOrthogonal.det_toOrthogonal (R : SpecialOrthogonal m) :
    ((R.toOrthogonal : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ).det = 1 :=
  (Matrix.mem_specialOrthogonalGroup_iff.1 R.2).2

/-- **The action of `SO(m)` on `ℝᵐ`**, `x ↦ R x`. -/
def rotationAct (R : SpecialOrthogonal m) : E ≃ₗᵢ[ℝ] E := orthogonalIsometry R.toOrthogonal

theorem rotationAct_mul (R Q : SpecialOrthogonal m) (x : E) :
    rotationAct (R * Q) x = rotationAct R (rotationAct Q x) := by
  rw [rotationAct, rotationAct, rotationAct, SpecialOrthogonal.toOrthogonal_mul]
  exact orthogonalIsometry_mul _ _ x

theorem rotationAct_one (x : E) : rotationAct (1 : SpecialOrthogonal m) x = x := by
  rw [rotationAct, SpecialOrthogonal.toOrthogonal_one]
  exact orthogonalIsometry_one x

/-- `R⁻¹ x = R⁻¹(x)`, the inverse isometry. -/
theorem rotationAct_inv (R : SpecialOrthogonal m) (x : E) :
    rotationAct R⁻¹ x = (rotationAct R).symm x := by
  rw [LinearIsometryEquiv.eq_symm_apply, ← rotationAct_mul]
  have h : R * R⁻¹ = 1 := mul_inv_cancel R
  rw [h, rotationAct_one]

theorem rotationAct_apply_coord (R : SpecialOrthogonal m) (x : E) (j : Fin m) :
    rotationAct R x j = ∑ k, (R : Matrix (Fin m) (Fin m) ℝ) j k * x k := by
  have h := congrFun (euclideanSpaceEquiv_orthogonalIsometry R.toOrthogonal x) j
  rw [linearSubstMap_apply] at h
  exact h

/-- **The action is jointly continuous.** -/
theorem continuous_rotationAct :
    Continuous fun p : SpecialOrthogonal m × E => rotationAct p.1 p.2 := by
  have hc : Continuous fun p : SpecialOrthogonal m × E =>
      WithLp.toLp 2 fun j => ∑ k, (p.1 : Matrix (Fin m) (Fin m) ℝ) j k * p.2 k := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_finsetSum _ fun k _ => ?_)
    have h1 : Continuous fun p : SpecialOrthogonal m × E => (p.1 : Matrix (Fin m) (Fin m) ℝ) j k :=
      (continuous_subtype_val.comp continuous_fst).matrix_elem j k
    have h2 : Continuous fun p : SpecialOrthogonal m × E => (p.2 : E) k :=
      (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd
    exact h1.mul h2
  refine hc.congr fun p => ?_
  ext j
  rw [rotationAct_apply_coord, PiLp.toLp_apply]

/-- `(R, x) ↦ R⁻¹ x` is jointly continuous. -/
theorem continuous_rotationAct_symm :
    Continuous fun p : SpecialOrthogonal m × E => (rotationAct p.1).symm p.2 := by
  have hi : Continuous fun p : SpecialOrthogonal m × E => (p.1⁻¹, p.2) :=
    (continuous_inv.comp continuous_fst).prodMk continuous_snd
  exact (continuous_rotationAct.comp hi).congr fun p => rotationAct_inv p.1 p.2

/-! ## The Haar measure -/

instance : Nonempty (SpecialOrthogonal m) := ⟨1⟩

variable (m) in
/-- **The Haar measure of `SO(m)`**, normalized to total mass `a_m = σ(S^{m−1})`. -/
def rotationHaar : Measure (SpecialOrthogonal m) :=
  sphereMeasure m univ • Measure.haarMeasure ⊤

theorem sphereMeasure_univ_lt_top : sphereMeasure m univ < ∞ := by
  rw [sphereMeasure]
  exact measure_lt_top _ _

instance : (rotationHaar m).IsMulLeftInvariant := by
  rw [rotationHaar]; infer_instance

/-- The total mass of `rotationHaar m` is `σ(S^{m−1})`. -/
theorem rotationHaar_univ : rotationHaar m univ = sphereMeasure m univ := by
  rw [rotationHaar, smul_apply, smul_eq_mul]
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (SpecialOrthogonal m)))
  rw [TopologicalSpace.PositiveCompacts.coe_top] at h
  rw [h, mul_one]

instance : IsFiniteMeasure (rotationHaar m) :=
  ⟨by rw [rotationHaar_univ]; exact sphereMeasure_univ_lt_top⟩

/-! ## The rotation average -/

/-- `ω ↦ R⁻¹ ω` on the unit sphere. -/
def rotationSphereSymm (R : SpecialOrthogonal m) : unitSphere m ≃ₜ unitSphere m :=
  linearIsometrySphereHomeomorph (rotationAct R).symm

theorem coe_rotationSphereSymm (R : SpecialOrthogonal m) (ω : unitSphere m) :
    (rotationSphereSymm R ω : E) = (rotationAct R).symm ω := rfl

theorem continuous_rotationSphereSymm :
    Continuous fun p : SpecialOrthogonal m × unitSphere m => rotationSphereSymm p.1 p.2 := by
  refine continuous_induced_rng.2 ?_
  have h0 : Continuous fun p : SpecialOrthogonal m × unitSphere m => (p.1, (p.2 : E)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have h1 := continuous_rotationAct_symm.comp h0
  exact h1

/-- **`SO(m)` is transitive on the unit sphere**, `m ≠ 1`. -/
theorem exists_rotationAct_eq (hm : m ≠ 1) (ω η : unitSphere m) :
    ∃ R : SpecialOrthogonal m, rotationAct R ω = η := by
  have h1 := sum_sq_euclideanSpaceEquiv ω
  have h2 := sum_sq_euclideanSpaceEquiv η
  obtain ⟨A, hA, hAω⟩ := exists_specialOrthogonal_linearSubstMap_eq hm
    (x := euclideanSpaceEquiv m ω) (y := euclideanSpaceEquiv m η) (by rw [euclideanNormSq, euclideanNormSq]; simp only [sq] at h1 h2 ⊢; rw [h1, h2])
  refine ⟨⟨A, Matrix.mem_specialOrthogonalGroup_iff.2 ⟨A.2, hA⟩⟩, (euclideanSpaceEquiv m).injective ?_⟩
  rw [rotationAct, euclideanSpaceEquiv_orthogonalIsometry]
  exact hAω

/-- `(Q R)⁻¹ (Q η) = R⁻¹ η`. -/
theorem rotationSphereSymm_mul_apply (Q R : SpecialOrthogonal m) (η : unitSphere m) :
    rotationSphereSymm (Q * R) (linearIsometrySphereHomeomorph (rotationAct Q) η) = rotationSphereSymm R η := by
  apply Subtype.ext
  rw [coe_rotationSphereSymm, coe_rotationSphereSymm, coe_linearIsometrySphereHomeomorph,
    LinearIsometryEquiv.symm_apply_eq, rotationAct_mul, LinearIsometryEquiv.apply_symm_apply]

/-- The rotation average does not depend on the point, `m ≠ 1`. -/
theorem lintegral_rotationSphereSymm_eq (hm : m ≠ 1) (H : unitSphere m → ℝ≥0∞) (ω η : unitSphere m) :
    ∫⁻ R, H (rotationSphereSymm R ω) ∂rotationHaar m = ∫⁻ R, H (rotationSphereSymm R η) ∂rotationHaar m := by
  obtain ⟨Q, hQ⟩ := exists_rotationAct_eq hm η ω
  have hω : ω = linearIsometrySphereHomeomorph (rotationAct Q) η := Subtype.ext hQ.symm
  rw [← lintegral_mul_left_eq_self _ Q, hω]
  simp_rw [rotationSphereSymm_mul_apply]

theorem sphereMeasure_univ_ne_zero (hm : 0 < m) : sphereMeasure m univ ≠ 0 := by
  intro h
  have := sphereMeasure_real_univ_pos hm
  rw [Measure.real, h, ENNReal.toReal_zero] at this
  exact lt_irrefl _ this

/-- **The rotation average**: for `m ≥ 2`, `ω₀ ∈ S^{m−1}` and measurable `H ≥ 0`,
`∫_{SO(m)} H(R⁻¹ ω₀) dR = ∫_{S^{m−1}} H dσ`. -/
theorem lintegral_rotationHaar_sphere (hm : 2 ≤ m) {H : unitSphere m → ℝ≥0∞} (hH : Measurable H)
    (ω₀ : unitSphere m) :
    ∫⁻ R, H (rotationSphereSymm R ω₀) ∂rotationHaar m = ∫⁻ ω, H ω ∂sphereMeasure m := by
  set c := ∫⁻ R, H (rotationSphereSymm R ω₀) ∂rotationHaar m
  have hmeas : Measurable fun p : SpecialOrthogonal m × unitSphere m => H (rotationSphereSymm p.1 p.2) :=
    hH.comp continuous_rotationSphereSymm.measurable
  have hswap := lintegral_lintegral_swap (μ := sphereMeasure m) (ν := rotationHaar m)
    (f := fun ω R => H (rotationSphereSymm R ω)) (hmeas.comp measurable_swap).aemeasurable
  have hL : ∫⁻ ω, ∫⁻ R, H (rotationSphereSymm R ω) ∂rotationHaar m ∂sphereMeasure m = c * sphereMeasure m univ := by
    simp_rw [lintegral_rotationSphereSymm_eq (by omega) H _ ω₀]
    rw [lintegral_const, mul_comm]
  have hR : ∫⁻ R, ∫⁻ ω, H (rotationSphereSymm R ω) ∂sphereMeasure m ∂rotationHaar m =
      sphereMeasure m univ * ∫⁻ ω, H ω ∂sphereMeasure m := by
    have : ∀ R : SpecialOrthogonal m, ∫⁻ ω, H (rotationSphereSymm R ω) ∂sphereMeasure m = ∫⁻ ω, H ω ∂sphereMeasure m :=
      fun R => (measurePreserving_linearIsometrySphereHomeomorph _).lintegral_comp hH
    simp_rw [this]
    rw [lintegral_const, rotationHaar_univ, mul_comm]
  rw [hL, hR, mul_comm] at hswap
  exact (ENNReal.mul_right_inj (sphereMeasure_univ_ne_zero (by omega)) sphereMeasure_univ_lt_top.ne).1 hswap

/-! ## Polar coordinates and the measure `da/a` -/

/-- `∫⁻ g d(r^k dr) = ∫₀^∞ r^k g(r) dr` on `(0, ∞)`. -/
theorem lintegral_volumeIoiPow (k : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ r : Ioi (0 : ℝ), g r ∂Measure.volumeIoiPow k = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ k) * g r := by
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
    (f := fun r : Ioi (0 : ℝ) => ENNReal.ofReal ((r : ℝ) ^ k))
    (ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const k)) (g := fun r : Ioi (0 : ℝ) => g r)
    (hg.comp measurable_subtype_coe)]
  exact lintegral_subtype_comap measurableSet_Ioi (fun r => ENNReal.ofReal (r ^ k) * g r)

/-- **Polar coordinates for `∫⁻`**: `∫ F = ∫_{S^{m−1}} ∫₀^∞ r^{m−1} F(r ω) dr dσ(ω)`, `m ≥ 1`. -/
theorem lintegral_eq_lintegral_unitSphere_Ioi (hm : 0 < m) {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ u, F u = ∫⁻ ω, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) * F (r • (ω : E))) ∂sphereMeasure m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set μ := (volume : Measure E)
  have hmeas : Measurable fun p : unitSphere m × Ioi (0 : ℝ) => F (p.2.1 • (p.1 : E)) :=
    hF.comp ((measurable_subtype_coe.comp measurable_snd).smul (measurable_subtype_coe.comp measurable_fst))
  have h := μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
    (Homeomorph.measurableEmbedding _) (fun p : unitSphere m × Ioi (0 : ℝ) => F (p.2.1 • (p.1 : E)))
  rw [finrank_euclideanSpace_fin] at h
  have hR : ∀ ω : unitSphere m, ∫⁻ r : Ioi (0 : ℝ), F ((r : ℝ) • (ω : E)) ∂Measure.volumeIoiPow (m - 1) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m - 1)) * F (r • (ω : E)) := fun ω =>
    lintegral_volumeIoiPow (m - 1) (g := fun r => F (r • (ω : E))) (hF.comp (measurable_id.smul_const (ω : E)))
  simp_rw [← hR]
  rw [sphereMeasure, ← lintegral_prod (μ := volume.toSphere) (ν := Measure.volumeIoiPow (m - 1))
    (fun p : unitSphere m × Ioi (0 : ℝ) => F (p.2.1 • (p.1 : E))) hmeas.aemeasurable, ← h]
  have h0 : ∫⁻ u, F u ∂μ = ∫⁻ x : ({0}ᶜ : Set E), F x ∂(Measure.comap Subtype.val μ) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  rw [h0]
  refine lintegral_congr fun x => ?_
  simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
    smul_inv_smul₀ (norm_ne_zero_iff.2 x.2)]

/-- `da/a` is invariant under `a ↦ c a`, `c > 0`. -/
theorem lintegral_Ioi_ofReal_inv_mul_comp_mul (g : ℝ → ℝ≥0∞) {c : ℝ} (hc : 0 < c) :
    ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * g (c * a) = ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * g a := by
  set G : ℝ → ℝ≥0∞ := (Ioi (0 : ℝ)).indicator fun b => ENNReal.ofReal b⁻¹ * g b
  have h1 : ∀ a : ℝ, (Ioi (0 : ℝ)).indicator (fun a => ENNReal.ofReal a⁻¹ * g (c * a)) a =
      ENNReal.ofReal c * G (c * a) := fun a => by
    by_cases ha : 0 < a
    · have hca : 0 < c * a := mul_pos hc ha
      have hG : G (c * a) = ENNReal.ofReal (c * a)⁻¹ * g (c * a) :=
        indicator_of_mem (show c * a ∈ Ioi (0 : ℝ) from hca) _
      rw [indicator_of_mem (show a ∈ Ioi (0 : ℝ) from ha), hG, ← mul_assoc, ← ENNReal.ofReal_mul hc.le]
      congr 2
      field_simp
    · have hca : ¬ 0 < c * a := fun h => ha (pos_of_mul_pos_right h hc.le)
      have hG : G (c * a) = 0 := indicator_of_notMem (show c * a ∉ Ioi (0 : ℝ) from hca) _
      rw [indicator_of_notMem (show a ∉ Ioi (0 : ℝ) from ha), hG, mul_zero]
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have he := lintegral_map_equiv G (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv (μ := volume)
  simp only [Homeomorph.toMeasurableEquiv_coe, Homeomorph.coe_mulLeft₀] at he
  rw [← he]
  have hm : Measure.map (c * ·) (volume : Measure ℝ) = ENNReal.ofReal |c⁻¹| • volume :=
    Real.map_volume_mul_left hc.ne'
  rw [show ((c * ·) : ℝ → ℝ) = fun x => c * x from rfl] at hm
  rw [hm, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, abs_of_pos (inv_pos.2 hc),
    ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]

/-- **The rotation average on `ℝᵐ ∖ {0}` from the one on the sphere**: for `m ≥ 1`, a measure `μ` on `SO(m)`
with `∫ H(R⁻¹ ω₀) dμ(R) = ∫_{S^{m−1}} H dσ` for every `ω₀` and measurable `H ≥ 0`, `ξ ≠ 0` and measurable
`h ≥ 0`, `∫ ∫₀^∞ h(a R⁻¹ ξ) da/a dμ(R) = ∫_{ℝᵐ} h(u)/|u|ᵐ du`. -/
theorem lintegral_Ioi_of_lintegral_sphere (hm : 0 < m) {μ : Measure (SpecialOrthogonal m)}
    (hμ : ∀ {H : unitSphere m → ℝ≥0∞}, Measurable H → ∀ ω₀ : unitSphere m,
      ∫⁻ R, H (rotationSphereSymm R ω₀) ∂μ = ∫⁻ ω, H ω ∂sphereMeasure m)
    {h : E → ℝ≥0∞} (hh : Measurable h) {ξ : E} (hξ : ξ ≠ 0) :
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h (a • (rotationAct R).symm ξ)) ∂μ =
      ∫⁻ u, ENNReal.ofReal (‖u‖ ^ m)⁻¹ * h u := by
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  set ω₀ : unitSphere m := ⟨‖ξ‖⁻¹ • ξ, by
    rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  have hξω : ∀ R, (rotationAct R).symm ξ = ‖ξ‖ • (rotationSphereSymm R ω₀ : E) := fun R => by
    rw [coe_rotationSphereSymm, map_smul, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  set H : unitSphere m → ℝ≥0∞ := fun ω => ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h (a • (ω : E))
  have hH : Measurable H := by
    have hm2 : Measurable fun p : unitSphere m × ℝ => ENNReal.ofReal p.2⁻¹ * h (p.2 • (p.1 : E)) :=
      (ENNReal.measurable_ofReal.comp measurable_snd.inv).mul
        (hh.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
    exact hm2.lintegral_prod_right'
  have step : ∀ R, ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h (a • (rotationAct R).symm ξ) =
      H (rotationSphereSymm R ω₀) := fun R => by
    simp_rw [hξω, smul_smul]
    exact (lintegral_congr fun a => by rw [mul_comm a]).trans
      (lintegral_Ioi_ofReal_inv_mul_comp_mul (fun a => h (a • (rotationSphereSymm R ω₀ : E))) hn)
  simp_rw [step]
  rw [hμ hH ω₀,
    lintegral_eq_lintegral_unitSphere_Ioi (F := fun u => ENNReal.ofReal (‖u‖ ^ m)⁻¹ * h u) (by omega)
      ((ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const m).inv)).mul hh)]
  refine lintegral_congr fun ω => setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr0, (mem_unitSphere_iff.1 ω.2), mul_one, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [show r ^ m = r ^ (m - 1) * r by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]]
  field_simp

/-- **The rotation average on `ℝᵐ ∖ {0}`**: for `m ≥ 2`, `ξ ≠ 0` and measurable `h ≥ 0`,
`∫_{SO(m)} ∫₀^∞ h(a R⁻¹ ξ) da/a dR = ∫_{ℝᵐ} h(u)/|u|ᵐ du`. -/
theorem lintegral_rotationHaar_Ioi (hm : 2 ≤ m) {h : E → ℝ≥0∞} (hh : Measurable h) {ξ : E} (hξ : ξ ≠ 0) :
    ∫⁻ R, (∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal a⁻¹ * h (a • (rotationAct R).symm ξ)) ∂rotationHaar m =
      ∫⁻ u, ENNReal.ofReal (‖u‖ ^ m)⁻¹ * h u :=
  lintegral_Ioi_of_lintegral_sphere (by omega) (fun hH ω₀ => lintegral_rotationHaar_sphere hm hH ω₀) hh hξ

/-! ## The Haar measure of `Spin(m)` -/

/-- **`Spin(m) → SO(m)`**, `s ↦ (x ↦ s x s̄)`. -/
def spinRotation (s : spinGroup (euclideanQuadraticForm m)) : SpecialOrthogonal m :=
  ⟨spinOrthogonal (star s), Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(spinOrthogonal (star s)).2,
    det_spinOrthogonal (star s)⟩⟩

theorem exists_spinRotation_eq (R : SpecialOrthogonal m) :
    ∃ s : spinGroup (euclideanQuadraticForm m), spinRotation s = R := by
  obtain ⟨t, ht⟩ := exists_spinOrthogonal_eq R.toOrthogonal R.det_toOrthogonal
  refine ⟨star t, Subtype.ext ?_⟩
  change ((spinOrthogonal (star (star t)) : Matrix.orthogonalGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = R
  rw [star_star, ht]
  rfl

/-- A section of `Spin(m) → SO(m)`. -/
def spinLift (R : SpecialOrthogonal m) : spinGroup (euclideanQuadraticForm m) :=
  (exists_spinRotation_eq R).choose

theorem spinRotation_spinLift (R : SpecialOrthogonal m) : spinRotation (spinLift R) = R :=
  (exists_spinRotation_eq R).choose_spec

/-- The `σ`-algebra of `Spin(m)` pulled back from `SO(m)`: its sets are unions of fibres `{s, −s}`. -/
instance instMeasurableSpaceSpin : MeasurableSpace (spinGroup (euclideanQuadraticForm m)) :=
  MeasurableSpace.comap spinRotation inferInstance

theorem measurable_spinRotation : Measurable (spinRotation (m := m)) :=
  Measurable.of_comap_le le_rfl

theorem measurable_spinLift : Measurable (spinLift (m := m)) := by
  rintro _ ⟨t, ht, rfl⟩
  rw [← Set.preimage_comp, show spinRotation ∘ spinLift = (id : SpecialOrthogonal m → SpecialOrthogonal m) from
    funext spinRotation_spinLift, Set.preimage_id]
  exact ht

variable (m) in
/-- **The Haar measure of `Spin(m)`**, the image of `rotationHaar m` under `spinLift`. -/
def spinHaar : Measure (spinGroup (euclideanQuadraticForm m)) :=
  Measure.map spinLift (rotationHaar m)

instance : IsFiniteMeasure (spinHaar m) := by
  rw [spinHaar]; infer_instance

theorem map_spinRotation_spinHaar : Measure.map spinRotation (spinHaar m) = rotationHaar m := by
  rw [spinHaar, Measure.map_map measurable_spinRotation measurable_spinLift,
    show spinRotation ∘ spinLift = (id : SpecialOrthogonal m → SpecialOrthogonal m) from
      funext spinRotation_spinLift, Measure.map_id]

theorem spinHaar_ne_zero (hm : 0 < m) : spinHaar m ≠ 0 := by
  intro h
  have h1 := map_spinRotation_spinHaar (m := m)
  rw [h, Measure.map_zero] at h1
  have h2 := rotationHaar_univ (m := m)
  rw [← h1] at h2
  exact sphereMeasure_univ_ne_zero hm (h2.symm.trans rfl)

/-- **`∫_{Spin(m)} F(ρ(s)) ds = ∫_{SO(m)} F dR`** for `F ≥ 0` measurable. -/
theorem lintegral_spinHaar_comp {F : SpecialOrthogonal m → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F (spinRotation s) ∂spinHaar m = ∫⁻ R, F R ∂rotationHaar m := by
  rw [spinHaar, lintegral_map (f := fun s => F (spinRotation s)) (hF.comp measurable_spinRotation)
    measurable_spinLift]
  simp only [spinRotation_spinLift]

/-- **`∫_{Spin(m)} F(ρ(s)) ds = ∫_{SO(m)} F dR`**. -/
theorem integral_spinHaar_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : SpecialOrthogonal m → G} (hF : AEStronglyMeasurable F (rotationHaar m)) :
    ∫ s, F (spinRotation s) ∂spinHaar m = ∫ R, F R ∂rotationHaar m := by
  have h1 : AEStronglyMeasurable (fun s => F (spinRotation s)) (spinHaar m) := by
    rw [← map_spinRotation_spinHaar] at hF
    exact hF.comp_aemeasurable measurable_spinRotation.aemeasurable
  rw [spinHaar] at h1 ⊢
  rw [integral_map measurable_spinLift.aemeasurable h1]
  simp only [spinRotation_spinLift]

end CliffordAnalysis
