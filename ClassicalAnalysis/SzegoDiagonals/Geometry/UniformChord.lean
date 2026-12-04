/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.RadialCancellation
public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.KernelCancellation

@[expose] public section

/-!
# Uniform parameter estimates for the actual radial chord denominator

The chord divided by the original endpoint distance is affine in the shape
parameters. Its coefficients have uniform bounds supplied by the actual
profile vector fields. A compact finite-data argument therefore bounds every
parameter derivative of its inverse norm power away from the inadmissible
parameter boundary. No extension of the normalized chord to the diagonal is
used.
-/

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingUniformChord

open ExistingRadialFamily ExistingRadialCancellation ExistingKernelCancellation
open ReproducingDifferentiation

/-- The normalized chord `|u − v|⁻¹ (Φ_t(u) − Φ_t(v))` of the radial perturbation `Φ_t(x) = (1 + ∑ᵢ
tᵢ bᵢ(x)) x`. -/
def normalizedChord {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (u v : Ambient m) : Ambient m :=
  ‖u - v‖⁻¹ • (radialPosition P t u - radialPosition P t v)

/-- The normalized chord `|u − v|⁻¹ (bᵢ(u) u − bᵢ(v) v)` of the `i`-th profile vector field. -/
def normalizedProfileChord {m : ℕ} (P : RadialProfiles m) (u v : Ambient m)
    (i : Fin 4) : Ambient m :=
  ‖u - v‖⁻¹ • (P.vectorField i u - P.vectorField i v)

theorem norm_normalizedChord_lower {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) {u v : Ambient m} (hne : u ≠ v) :
    1 - (P.lipSum t : ℝ) ≤ ‖normalizedChord P t u v‖ := by
  have hd : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [normalizedChord, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  exact (le_div_iff₀ hd).2 (norm_radialMap_sub_lower P t u v)

theorem norm_normalizedChord_upper {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) {u v : Ambient m} (hne : u ≠ v) :
    ‖normalizedChord P t u v‖ ≤ 1 + (P.lipSum t : ℝ) := by
  have hd : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [normalizedChord, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  exact (div_le_iff₀ hd).2 (norm_radialMap_sub_upper P t u v)

theorem normalizedChord_ne_zero {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1)
    {u v : Ambient m} (hne : u ≠ v) : normalizedChord P t u v ≠ 0 := by
  have h := norm_normalizedChord_lower P t hne
  exact norm_pos_iff.mp (by linarith)

theorem norm_normalizedProfileChord_le {m : ℕ} (P : RadialProfiles m)
    {u v : Ambient m} (hne : u ≠ v) (i : Fin 4) :
    ‖normalizedProfileChord P u v i‖ ≤ P.lip i := by
  have hd : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [normalizedProfileChord, norm_smul, norm_inv, norm_norm, inv_mul_eq_div]
  exact (div_le_iff₀ hd).2 (by
    simpa only [dist_eq_norm] using (P.vectorField_lipschitz i).dist_le_mul u v)

/-- Chord data: a base vector and four profile vectors in `ℝ^m`. -/
abbrev ChordData (m : ℕ) := Ambient m × (Fin 4 → Ambient m)

/-- The affine chord `c₀ + ∑ᵢ tᵢ cᵢ` of chord data `(c₀, c)` at amplitudes `t`. -/
def affineChord (m : ℕ) (q : Parameters × ChordData m) : Ambient m :=
  q.2.1 + ∑ i : Fin 4, q.1 i • q.2.2 i

theorem smooth_affineChord (m : ℕ) : ContDiff ℝ ∞ (affineChord m) := by
  apply contDiff_snd.fst.add
  exact ContDiff.sum fun i _ =>
    (((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).comp contDiff_fst).smul
      ((contDiff_apply ℝ (fun _ : Fin 4 => Ambient m) i).comp contDiff_snd.snd))

/-- The chord data of the pair `(u, v)`: the unit chord `(u − v)/|u − v|` and the four normalized
profile chords. -/
def chordData {m : ℕ} (P : RadialProfiles m) (u v : Ambient m) : ChordData m :=
  (‖u - v‖⁻¹ • (u - v), normalizedProfileChord P u v)

theorem affineChord_chordData {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    (u v : Ambient m) :
    affineChord m (t, chordData P u v) = normalizedChord P t u v := by
  simp only [affineChord, chordData, normalizedChord, radialPosition,
    radialMap_sub_eq, RadialProfiles.field, normalizedProfileChord,
    Finset.sum_sub_distrib, smul_add, Finset.smul_sum, smul_sub, smul_smul]
  simp only [mul_comm]

theorem normalizedChord_eq_affine {m : ℕ} (P : RadialProfiles m)
    (u v : Ambient m) (t : Parameters) :
    normalizedChord P t u v = ‖u - v‖⁻¹ • (u - v) +
      RadialGramDensity.slopeLinear (normalizedProfileChord P u v) t := by
  rw [← affineChord_chordData]
  simp [affineChord, chordData, RadialGramDensity.slopeLinear]

theorem hasFDerivAt_normalizedChord {m : ℕ} (P : RadialProfiles m)
    (u v : Ambient m) (t : Parameters) :
    HasFDerivAt (fun s => normalizedChord P s u v)
      (RadialGramDensity.slopeLinear (normalizedProfileChord P u v)) t := by
  have h := (RadialGramDensity.slopeLinear (normalizedProfileChord P u v)).hasFDerivAt
    (x := t)
  simpa only [normalizedChord_eq_affine] using
    h.const_add (‖u - v‖⁻¹ • (u - v))

theorem direction_normalizedChord {m : ℕ} (P : RadialProfiles m)
    (u v : Ambient m) (i : Fin 4) (t : Parameters) :
    direction (coordinateDirection i) (fun s => normalizedChord P s u v) t =
      normalizedProfileChord P u v i := by
  rw [direction, (hasFDerivAt_normalizedChord P u v t).fderiv]
  simp [RadialGramDensity.slopeLinear, coordinateDirection]

theorem norm_direction_normalizedChord_le {m : ℕ} (P : RadialProfiles m)
    {u v : Ambient m} (hne : u ≠ v) (i : Fin 4) (t : Parameters) :
    ‖direction (coordinateDirection i) (fun s => normalizedChord P s u v) t‖ ≤ P.lip i := by
  rw [direction_normalizedChord]
  exact norm_normalizedProfileChord_le P hne i

theorem fderiv_normalizedChord_const {m : ℕ} (P : RadialProfiles m)
    (u v : Ambient m) :
    (fun t => fderiv ℝ (fun s => normalizedChord P s u v) t) =
      fun _ => RadialGramDensity.slopeLinear (normalizedProfileChord P u v) :=
  funext fun t => (hasFDerivAt_normalizedChord P u v t).fderiv

/-- Every derivative of the first derivative vanishes because the actual
normalized chord is affine in all four parameters. -/
theorem fderiv_fderiv_normalizedChord {m : ℕ} (P : RadialProfiles m)
    (u v : Ambient m) (t : Parameters) :
    fderiv ℝ (fun r => fderiv ℝ (fun s => normalizedChord P s u v) r) t = 0 := by
  rw [fderiv_normalizedChord_const]
  exact fderiv_const_apply _

/-- The bound `∑ᵢ Lᵢ` on the normalized profile chords, by the Lipschitz constants of the profile
vector fields. -/
def chordCoefficientBound {m : ℕ} (P : RadialProfiles m) : ℝ :=
  ∑ i : Fin 4, (P.lip i : ℝ)

theorem chordCoefficientBound_nonneg {m : ℕ} (P : RadialProfiles m) :
    0 ≤ chordCoefficientBound P := Finset.sum_nonneg fun i _ => (P.lip i).coe_nonneg

theorem norm_chordData_base {m : ℕ} (P : RadialProfiles m) {u v : Ambient m}
    (hne : u ≠ v) : ‖(chordData P u v).1‖ = 1 := by
  simp only [chordData, norm_smul, norm_inv, norm_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))

theorem norm_chordData_coefficients_le {m : ℕ} (P : RadialProfiles m)
    {u v : Ambient m} (hne : u ≠ v) :
    ‖(chordData P u v).2‖ ≤ chordCoefficientBound P := by
  apply (pi_norm_le_iff_of_nonneg (chordCoefficientBound_nonneg P)).2
  intro i
  exact (norm_normalizedProfileChord_le P hne i).trans
    (Finset.single_le_sum (fun j _ => (P.lip j).coe_nonneg) (Finset.mem_univ i))

/-- The full Fréchet derivative of the normalized chord has a spatially
uniform operator-norm bound, independent of the parameter. -/
theorem norm_fderiv_normalizedChord_le {m : ℕ} (P : RadialProfiles m)
    {u v : Ambient m} (hne : u ≠ v) (t : Parameters) :
    ‖fderiv ℝ (fun s => normalizedChord P s u v) t‖ ≤ chordCoefficientBound P := by
  rw [(hasFDerivAt_normalizedChord P u v t).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (chordCoefficientBound_nonneg P)
  intro h
  have heq : RadialGramDensity.slopeLinear (normalizedProfileChord P u v) h =
      ∑ i : Fin 4, h i • normalizedProfileChord P u v i := by
    simp [RadialGramDensity.slopeLinear]
  rw [heq]
  calc
    ‖∑ i : Fin 4, h i • normalizedProfileChord P u v i‖ ≤
        ∑ i : Fin 4, ‖h i • normalizedProfileChord P u v i‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 4, ‖h‖ * (P.lip i : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm h i) (norm_normalizedProfileChord_le P hne i)
        (norm_nonneg _) (norm_nonneg _)
    _ = chordCoefficientBound P * ‖h‖ := by
      rw [← Finset.mul_sum, mul_comm]
      rfl

/-- The open region of amplitudes and chord data on which the affine chord does not vanish. -/
def chordRegion (m : ℕ) : Set (Parameters × ChordData m) :=
  {q | affineChord m q ≠ 0}

theorem chordRegion_isOpen (m : ℕ) : IsOpen (chordRegion m) :=
  isOpen_ne_fun (smooth_affineChord m).continuous continuous_const

/-- The real power `|c₀ + ∑ᵢ tᵢ cᵢ|^p` of the length of the affine chord; negative `p` gives the
inverse chord powers. -/
def inverseChordPower (m : ℕ) (p : ℝ) (q : Parameters × ChordData m) : ℝ :=
  ‖affineChord m q‖ ^ p

theorem smooth_inverseChordPower (m : ℕ) (p : ℝ) :
    ContDiffOn ℝ ∞ (inverseChordPower m p) (chordRegion m) := by
  intro q hq
  exact (((smooth_affineChord m).contDiffAt.norm ℝ hq).rpow_const_of_ne
    (norm_ne_zero_iff.mpr hq)).contDiffWithinAt

/-- The direction of the `i`-th amplitude in the space of amplitudes and chord data. -/
def chordDirection (m : ℕ) (i : Fin 4) : Parameters × ChordData m :=
  (coordinateDirection i, 0)

/-- The iterated amplitude derivative along the word `w` of the chord power `|c₀ + ∑ᵢ tᵢ cᵢ|^p`. -/
def inverseChordJet (m : ℕ) (p : ℝ) (w : List (Fin 4)) :=
  iterDirection (chordDirection m) w (inverseChordPower m p)

theorem smooth_inverseChordJet (m : ℕ) (p : ℝ) (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (inverseChordJet m p w) (chordRegion m) :=
  contDiffOn_iterDirection (chordRegion_isOpen m) (smooth_inverseChordPower m p)
    (chordDirection m) w

/-- The compact set of amplitudes in `closedBall 0 R`, base chords in the closed unit ball and
profile chords of norm at most `B` on which the affine chord has length at least `c`. -/
def chordCompactSet (m : ℕ) (R B c : ℝ) : Set (Parameters × ChordData m) :=
  (closedBall (0 : Parameters) R ×ˢ
    (closedBall (0 : Ambient m) 1 ×ˢ closedBall (0 : Fin 4 → Ambient m) B)) ∩
    {q | c ≤ ‖affineChord m q‖}

theorem isCompact_chordCompactSet (m : ℕ) (R B c : ℝ) :
    IsCompact (chordCompactSet m R B c) :=
  ((isCompact_closedBall (0 : Parameters) R).prod
    ((isCompact_closedBall (0 : Ambient m) 1).prod
      (isCompact_closedBall (0 : Fin 4 → Ambient m) B))).inter_right
    (isClosed_le continuous_const (smooth_affineChord m).continuous.norm)

theorem chordCompactSet_subset_region (m : ℕ) (R B : ℝ) {c : ℝ} (hc : 0 < c) :
    chordCompactSet m R B c ⊆ chordRegion m := by
  intro q hq
  exact norm_pos_iff.mp (hc.trans_le hq.2)

/-- Every coordinate derivative of the inverse norm power has a uniform
bound on finite data with a positive lower chord bound. -/
theorem inverseChordJet_bounded (m : ℕ) (p : ℝ) (w : List (Fin 4))
    (R B : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ chordCompactSet m R B c,
      ‖inverseChordJet m p w q‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_chordCompactSet m R B c).exists_bound_of_continuousOn
    ((smooth_inverseChordJet m p w).continuousOn.mono
      (chordCompactSet_subset_region m R B hc))
  exact ⟨max C 0, le_max_right _ _, fun q hq => (hC q hq).trans (le_max_left _ _)⟩

theorem profile_admissible_isOpen {m : ℕ} (P : RadialProfiles m) :
    IsOpen {t : Parameters | (P.lipSum t : ℝ) < 1} :=
  isOpen_lt P.continuous_lipSum continuous_const

theorem chordData_mem_chordRegion {m : ℕ} (P : RadialProfiles m)
    {u v : Ambient m} (hne : u ≠ v) (t : Parameters)
    (ht : (P.lipSum t : ℝ) < 1) : (t, chordData P u v) ∈ chordRegion m := by
  change affineChord m (t, chordData P u v) ≠ 0
  rw [affineChord_chordData]
  exact normalizedChord_ne_zero P t ht hne

theorem smoothOn_normalizedChord_power {m : ℕ} (P : RadialProfiles m)
    (p : ℝ) {u v : Ambient m} (hne : u ≠ v) :
    ContDiffOn ℝ ∞ (fun t => ‖normalizedChord P t u v‖ ^ p)
      {t : Parameters | (P.lipSum t : ℝ) < 1} := by
  have h := (smooth_inverseChordPower m p).comp
    ((contDiff_id.prodMk contDiff_const).contDiffOn
      (s := {t : Parameters | (P.lipSum t : ℝ) < 1}))
    (fun t ht => chordData_mem_chordRegion P hne t ht)
  simpa only [Function.comp_def, id_eq, inverseChordPower, affineChord_chordData] using h

/-- The compact finite-data derivatives are the actual successive
coordinate derivatives of the normalized chord denominator. -/
theorem inverseChordJet_chordData {m : ℕ} (P : RadialProfiles m)
    (p : ℝ) (w : List (Fin 4)) {u v : Ambient m} (hne : u ≠ v)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) :
    inverseChordJet m p w (t, chordData P u v) =
      iterDirection coordinateDirection w (fun s => ‖normalizedChord P s u v‖ ^ p) t := by
  have h := iterDirection_prodMk (chordRegion_isOpen m) (smooth_inverseChordPower m p)
    (profile_admissible_isOpen P) (chordData P u v)
    (fun s hs => chordData_mem_chordRegion P hne s hs) coordinateDirection w ht
  unfold inverseChordJet
  have hd : chordDirection m =
      (fun i => (coordinateDirection i, (0 : ChordData m))) := rfl
  rw [hd]
  simpa only [inverseChordPower, affineChord_chordData] using h.symm

theorem chordData_mem_chordCompactSet {m : ℕ} (P : RadialProfiles m)
    {R ρ : ℝ} {t : Parameters} (htR : ‖t‖ ≤ R) (htρ : (P.lipSum t : ℝ) ≤ ρ)
    {u v : Ambient m} (hne : u ≠ v) :
    (t, chordData P u v) ∈ chordCompactSet m R (chordCoefficientBound P) (1 - ρ) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simpa only [mem_closedBall, dist_zero_right] using htR
  · simp only [mem_closedBall, dist_zero_right, norm_chordData_base P hne, le_refl]
  · simpa only [mem_closedBall, dist_zero_right] using norm_chordData_coefficients_le P hne
  · change 1 - ρ ≤ ‖affineChord m (t, chordData P u v)‖
    rw [affineChord_chordData]
    exact (sub_le_sub_left htρ 1).trans (norm_normalizedChord_lower P t hne)

/-- An unconditional bound for every finite parameter word on the actual
normalized denominator. Constants are uniform in both spatial endpoints. -/
theorem normalizedChord_power_jet_bound {m : ℕ} (P : RadialProfiles m)
    (p : ℝ) (w : List (Fin 4)) (R : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Parameters, ‖t‖ ≤ R → (P.lipSum t : ℝ) ≤ ρ →
      ∀ u v : Ambient m, u ≠ v →
        ‖iterDirection coordinateDirection w (fun s => ‖normalizedChord P s u v‖ ^ p) t‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := inverseChordJet_bounded m p w R (chordCoefficientBound P)
    (sub_pos.mpr hρ)
  refine ⟨C, hC, fun t htR htρ u v hne => ?_⟩
  rw [← inverseChordJet_chordData P p w hne t (htρ.trans_lt hρ)]
  exact hbound _ (chordData_mem_chordCompactSet P htR htρ hne)

theorem radialChord_eq_norm_smul_normalizedChord {m : ℕ} (P : RadialProfiles m)
    (t : Parameters) {u v : Ambient m} (hne : u ≠ v) :
    radialPosition P t u - radialPosition P t v =
      ‖u - v‖ • normalizedChord P t u v := by
  rw [normalizedChord, smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)), one_smul]

theorem radialChord_power_eq {m : ℕ} (P : RadialProfiles m) (p : ℝ)
    (t : Parameters) {u v : Ambient m} (hne : u ≠ v) :
    ‖radialPosition P t u - radialPosition P t v‖ ^ p =
      ‖u - v‖ ^ p * ‖normalizedChord P t u v‖ ^ p := by
  rw [radialChord_eq_norm_smul_normalizedChord P t hne, norm_smul, norm_norm,
    Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]

/-- Scaling by the endpoint distance commutes with every actual parameter
derivative, since that distance is independent of the parameters. -/
theorem radialChord_power_jet_eq {m : ℕ} (P : RadialProfiles m) (p : ℝ)
    (w : List (Fin 4)) {u v : Ambient m} (hne : u ≠ v)
    (t : Parameters) (ht : (P.lipSum t : ℝ) < 1) :
    iterDirection coordinateDirection w
        (fun s => ‖radialPosition P s u - radialPosition P s v‖ ^ p) t =
      ‖u - v‖ ^ p * iterDirection coordinateDirection w
        (fun s => ‖normalizedChord P s u v‖ ^ p) t := by
  have heq : (fun s => ‖radialPosition P s u - radialPosition P s v‖ ^ p) =
      (fun s => (‖u - v‖ ^ p • ContinuousLinearMap.id ℝ ℝ)
        (‖normalizedChord P s u v‖ ^ p)) := by
    funext s
    simpa only [smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul] using radialChord_power_eq P p s hne
  rw [heq]
  simpa only [smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul] using iterDirection_comp_clm (profile_admissible_isOpen P)
      (smoothOn_normalizedChord_power P p hne) coordinateDirection w
      (‖u - v‖ ^ p • ContinuousLinearMap.id ℝ ℝ) ht

/-- Uniform all-order estimates for the actual radial denominator. In
particular `p = -m` gives precisely the factor `distance^(-m)` needed in
the Kerzman--Stein estimates, without losing an extra power per derivative. -/
theorem radialChord_power_jet_bound {m : ℕ} (P : RadialProfiles m)
    (p : ℝ) (w : List (Fin 4)) (R : ℝ) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Parameters, ‖t‖ ≤ R → (P.lipSum t : ℝ) ≤ ρ →
      ∀ u v : Ambient m, u ≠ v →
        ‖iterDirection coordinateDirection w
          (fun s => ‖radialPosition P s u - radialPosition P s v‖ ^ p) t‖ ≤
            C * ‖u - v‖ ^ p := by
  obtain ⟨C, hC, hbound⟩ := normalizedChord_power_jet_bound P p w R hρ
  refine ⟨C, hC, fun t htR htρ u v hne => ?_⟩
  rw [radialChord_power_jet_eq P p w hne t (htρ.trans_lt hρ), norm_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact (mul_le_mul_of_nonneg_left (hbound t htR htρ u v hne)
    (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq (mul_comm _ _)

/-- The norm bound and admissibility margin required by the compact
argument exist near every admissible parameter, not only near zero. -/
theorem exists_local_parameter_bounds {m : ℕ} (P : RadialProfiles m)
    (t₀ : Parameters) (ht₀ : (P.lipSum t₀ : ℝ) < 1) :
    ∃ ε R ρ : ℝ, 0 < ε ∧ ρ < 1 ∧
      ∀ t ∈ ball t₀ ε, ‖t‖ ≤ R ∧ (P.lipSum t : ℝ) ≤ ρ := by
  let ρ : ℝ := ((P.lipSum t₀ : ℝ) + 1) / 2
  have hρ : ρ < 1 := by dsimp [ρ]; linarith
  have htρ : (P.lipSum t₀ : ℝ) < ρ := by dsimp [ρ]; linarith
  have hopen : IsOpen {t : Parameters | (P.lipSum t : ℝ) < ρ} :=
    isOpen_lt P.continuous_lipSum continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ htρ
  refine ⟨ε, ‖t₀‖ + ε, ρ, hε, hρ, ?_⟩
  intro t ht
  refine ⟨?_, (hball ht).le⟩
  have hd : ‖t - t₀‖ < ε := by simpa only [mem_ball, dist_eq_norm] using ht
  have htriangle : ‖t‖ ≤ ‖t - t₀‖ + ‖t₀‖ := by
    simpa only [sub_add_cancel] using norm_add_le (t - t₀) t₀
  linarith

/-- Locally uniform all-order estimates for the exact denominator of the
actual deformed Cauchy/Kerzman--Stein kernel. -/
theorem local_radialChord_inverse_power_jet_bound {m : ℕ} (P : RadialProfiles m)
    (w : List (Fin 4)) (t₀ : Parameters) (ht₀ : (P.lipSum t₀ : ℝ) < 1) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 ≤ C ∧ ∀ t ∈ ball t₀ ε,
      (P.lipSum t : ℝ) < 1 ∧ ∀ u v : Ambient m, u ≠ v →
        ‖iterDirection coordinateDirection w
          (fun s => ‖radialPosition P s u - radialPosition P s v‖ ^ (-(m : ℝ))) t‖ ≤
            C * ‖u - v‖ ^ (-(m : ℝ)) := by
  obtain ⟨ε, R, ρ, hε, hρ, hbound⟩ := exists_local_parameter_bounds P t₀ ht₀
  obtain ⟨C, hC, hjet⟩ := radialChord_power_jet_bound P (-(m : ℝ)) w R hρ
  refine ⟨ε, C, hε, hC, fun t ht => ?_⟩
  obtain ⟨htR, htρ⟩ := hbound t ht
  exact ⟨htρ.trans_lt hρ, hjet t htR htρ⟩

theorem radialChord_eq_affine {m : ℕ} (P : RadialProfiles m)
    (u v : Ambient m) (t : Parameters) :
    radialPosition P t u - radialPosition P t v = (u - v) +
      RadialGramDensity.slopeLinear (fun i => P.vectorField i u - P.vectorField i v) t := by
  rw [radialPosition, radialPosition, radialMap_sub_eq]
  simp [RadialProfiles.field, RadialGramDensity.slopeLinear,
    smul_sub, Finset.sum_sub_distrib]

theorem smooth_radialChord {m : ℕ} (P : RadialProfiles m) (u v : Ambient m) :
    ContDiff ℝ ∞ (fun t => radialPosition P t u - radialPosition P t v) := by
  have he : (fun t => radialPosition P t u - radialPosition P t v) =
      fun t => (u - v) +
        RadialGramDensity.slopeLinear (fun i => P.vectorField i u - P.vectorField i v) t :=
    funext (radialChord_eq_affine P u v)
  rw [he]
  exact contDiff_const.add (RadialGramDensity.slopeLinear _).contDiff

theorem direction_radialChord {m : ℕ} (P : RadialProfiles m)
    (u v : Ambient m) (i : Fin 4) (t : Parameters) :
    direction (coordinateDirection i)
      (fun s => radialPosition P s u - radialPosition P s v) t =
        P.vectorField i u - P.vectorField i v := by
  have he : (fun t => radialPosition P t u - radialPosition P t v) =
      fun t => (u - v) +
        RadialGramDensity.slopeLinear (fun j => P.vectorField j u - P.vectorField j v) t :=
    funext (radialChord_eq_affine P u v)
  have hd := (RadialGramDensity.slopeLinear
    (fun j => P.vectorField j u - P.vectorField j v)).hasFDerivAt (x := t)
  rw [he, direction, (hd.const_add (u - v)).fderiv]
  simp [RadialGramDensity.slopeLinear, coordinateDirection]

theorem iterDirection_radialChord_eq_zero {m : ℕ} (P : RadialProfiles m)
    (u v : Ambient m) (w : List (Fin 4)) (hw : 2 ≤ w.length) :
    iterDirection coordinateDirection w
      (fun t => radialPosition P t u - radialPosition P t v) = 0 := by
  induction w with
  | nil => simp at hw
  | cons i w ih =>
      cases w with
      | nil => simp at hw
      | cons j w =>
          cases w with
          | nil =>
              change direction (coordinateDirection i)
                (direction (coordinateDirection j)
                  (fun t => radialPosition P t u - radialPosition P t v)) = 0
              have he : direction (coordinateDirection j)
                  (fun t => radialPosition P t u - radialPosition P t v) =
                  fun _ => P.vectorField j u - P.vectorField j v :=
                funext (direction_radialChord P u v j)
              rw [he]
              funext t
              simp [direction]
          | cons l w =>
              change direction (coordinateDirection i)
                (iterDirection coordinateDirection (j :: l :: w)
                  (fun t => radialPosition P t u - radialPosition P t v)) = 0
              rw [ih (by simp)]
              funext t
              simp [direction]

/-- All parameter jets of the vector chord retain one full power of the
endpoint distance. This holds on the entire admissible region, including
coincident endpoints, with a single constant for all derivative words. -/
theorem norm_iterDirection_radialChord_le {m : ℕ} (P : RadialProfiles m)
    (w : List (Fin 4)) (t : Parameters) (ht : (P.lipSum t : ℝ) < 1)
    (u v : Ambient m) :
    ‖iterDirection coordinateDirection w
      (fun s => radialPosition P s u - radialPosition P s v) t‖ ≤
        max 2 (chordCoefficientBound P) * ‖u - v‖ := by
  cases w with
  | nil =>
      apply (norm_radialMap_sub_upper P t u v).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (show 1 + (P.lipSum t : ℝ) ≤ 2 by linarith).trans (le_max_left _ _)
  | cons i w =>
      cases w with
      | nil =>
          change ‖direction (coordinateDirection i)
            (fun s => radialPosition P s u - radialPosition P s v) t‖ ≤ _
          rw [direction_radialChord]
          apply ((P.vectorField_lipschitz i).norm_sub_le u v).trans
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact (Finset.single_le_sum (fun j _ => (P.lip j).coe_nonneg)
            (Finset.mem_univ i)).trans (le_max_right 2 (chordCoefficientBound P))
      | cons j w =>
          rw [iterDirection_radialChord_eq_zero P u v (i :: j :: w) (by simp)]
          simp only [Pi.zero_apply, norm_zero]
          exact mul_nonneg (le_trans (by norm_num) (le_max_left _ _)) (norm_nonneg _)

end ClassicalAnalysis.SzegoDiagonals.ExistingUniformChord
