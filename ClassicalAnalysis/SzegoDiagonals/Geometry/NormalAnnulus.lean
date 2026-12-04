/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.KerzmanStein.RadialCancellation
public import ClassicalAnalysis.SzegoDiagonals.Geometry.SmoothSurfaceVariation

@[expose] public section

/-!
# A common ambient collar for the actual radial normal

The actual radial conormal is jointly smooth in parameters and ambient space.
At an admissible parameter, compactness of the sphere supplies a common
nonvanishing collar for nearby parameters. These statements concern the
explicit actual profiles, rather than an assumed extension of the normal.
-/

noncomputable section


open Set Metric InnerProductSpace
open scoped Topology ContDiff NNReal
open ClassicalAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingNormalAnnulus

open ExistingRadialFamily ExistingShapeBridge ExistingRadialJacobian
open ExistingRadialNormal ExistingRadialCancellation
open ReproducingDifferentiation ExistingSmoothSurfaceVariation

theorem contDiff_radialIncrement {m : ℕ} (P : RadialProfiles m) :
    ContDiff ℝ ∞ (fun q : Parameters × Ambient m => P.radialIncrement q.1 q.2) := by
  exact ContDiff.sum fun i _ =>
    ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).comp contDiff_fst).mul
      ((P.smooth i).comp contDiff_snd)

theorem contDiff_profileGradient {m : ℕ} (P : RadialProfiles m) (i : Fin 4) :
    ContDiff ℝ ∞ (gradient (P.bump i)) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ (P.bump i)) := (P.smooth i).fderiv_right (by simp)
  exact (toDual ℝ (Ambient m)).symm.toContinuousLinearEquiv.contDiff.comp h

theorem contDiff_radialSlope {m : ℕ} (P : RadialProfiles m) :
    ContDiff ℝ ∞ (fun q : Parameters × Ambient m => radialSlope P q.1 q.2) := by
  exact ContDiff.sum fun i _ =>
    ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i).comp contDiff_fst).smul
      ((contDiff_profileGradient P i).comp contDiff_snd)

theorem contDiff_radialConormal {m : ℕ} (P : RadialProfiles m) :
    ContDiff ℝ ∞ (fun q : Parameters × Ambient m => radialConormal P q.1 q.2) := by
  exact ((contDiff_const.add (contDiff_radialIncrement P)).smul contDiff_snd).sub
    ((contDiff_radialSlope P).sub
      (((contDiff_radialSlope P).inner ℝ contDiff_snd).smul contDiff_snd))

/-- The open region of amplitudes and points on which the radial conormal does not vanish. -/
def normalRegion {m : ℕ} (P : RadialProfiles m) : Set (Parameters × Ambient m) :=
  {q | radialConormal P q.1 q.2 ≠ 0}

theorem isOpen_normalRegion {m : ℕ} (P : RadialProfiles m) :
    IsOpen (normalRegion P) :=
  isOpen_ne_fun (contDiff_radialConormal P).continuous continuous_const

theorem contDiffOn_radialNormalExtension {m : ℕ} (P : RadialProfiles m) :
    ContDiffOn ℝ ∞ (fun q : Parameters × Ambient m =>
      radialNormalExtension P q.1 q.2) (normalRegion P) := by
  intro q hq
  have hC := (contDiff_radialConormal P).contDiffAt (x := q)
  exact (((hC.norm ℝ hq).inv (norm_ne_zero_iff.mpr hq)).smul hC).contDiffWithinAt

theorem contDiffOn_radialNormalFactor {m : ℕ} (P : RadialProfiles m) :
    ContDiffOn ℝ ∞ (fun q : Parameters × Ambient m =>
      radialNormalFactor P q.1 q.2) (normalRegion P) := by
  intro q hq
  have hR : ContDiffAt ℝ ∞
      (fun q : Parameters × Ambient m => 1 + P.radialIncrement q.1 q.2) q :=
    (contDiff_const.add (contDiff_radialIncrement P)).contDiffAt
  have hS := ((contDiff_radialSlope P).inner ℝ contDiff_snd).contDiffAt (x := q)
  have hC := ((contDiff_radialConormal P).contDiffAt (x := q)).norm ℝ hq
  exact ((hR.mul (hR.add hS)).div hC (norm_ne_zero_iff.mpr hq)).contDiffWithinAt

/-- The radial Lipschitz budget controls the conormal uniformly on the sphere. -/
theorem radialConormal_norm_lower {m : ℕ} (P : RadialProfiles m) (t : Parameters)
    {x : Ambient m} (hx : x ∈ (unitBallDomain m).boundary) :
    1 - (P.lipSum t : ℝ) ≤ ‖radialConormal P t x‖ := by
  have h := (P.field_lipschitz t).dist_le_mul x 0
  rw [P.field_zero, dist_zero_right, dist_zero_right, P.field_eq_radialIncrement,
    norm_smul, norm_eq_one_of_mem_unitBall_boundary hx, Real.norm_eq_abs,
    mul_one, mul_one] at h
  have hi := real_inner_le_norm (radialConormal P t x) x
  rw [inner_radialConormal P t hx, norm_eq_one_of_mem_unitBall_boundary hx, mul_one] at hi
  have hlow := neg_abs_le (P.radialIncrement t x)
  linarith

/-- Nearby parameters and a common closed ambient collar have a uniform
positive conormal lower bound. The radius can depend on the base parameter. -/
theorem exists_uniform_conormal_collar {m : ℕ} (P : RadialProfiles m)
    (t₀ : Parameters) (ht₀ : (P.lipSum t₀ : ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ closedBall t₀ ε, (P.lipSum t : ℝ) < 1) ∧
      ∀ t ∈ closedBall t₀ ε, ∀ x ∈ cthickening ε (unitBallDomain m).boundary,
        (1 - (P.lipSum t₀ : ℝ)) / 2 < ‖radialConormal P t x‖ := by
  let c : ℝ := (1 - (P.lipSum t₀ : ℝ)) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hK : IsCompact (({t₀} : Set Parameters) ×ˢ (unitBallDomain m).boundary) :=
    isCompact_singleton.prod (unitBallDomain m).isCompact_boundary
  have hopen : IsOpen {q : Parameters × Ambient m | c < ‖radialConormal P q.1 q.2‖} :=
    isOpen_lt continuous_const (contDiff_radialConormal P).continuous.norm
  have hsub : ({t₀} : Set Parameters) ×ˢ (unitBallDomain m).boundary ⊆
      {q : Parameters × Ambient m | c < ‖radialConormal P q.1 q.2‖} := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    have hteq : t = t₀ := ht
    subst t
    have hl : 1 - (P.lipSum t₀ : ℝ) ≤ ‖radialConormal P t₀ x‖ :=
      radialConormal_norm_lower P t₀ hx
    change c < ‖radialConormal P t₀ x‖
    dsimp only [c]
    linarith
  obtain ⟨δ, hδ, hδsub⟩ := hK.exists_cthickening_subset_open hopen hsub
  have hadm : IsOpen {t : Parameters | (P.lipSum t : ℝ) < 1} :=
    isOpen_lt P.continuous_lipSum continuous_const
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hadm t₀ ht₀
  let ε := min (r / 2) δ
  have hε : 0 < ε := lt_min (half_pos hr) hδ
  refine ⟨ε, hε, ?_, ?_⟩
  · intro t ht
    apply hrsub
    exact (ht.trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  · intro t ht x hx
    rw [(unitBallDomain m).isCompact_boundary.cthickening_eq_biUnion_closedBall hε.le] at hx
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    have hmem : (t, x) ∈
        cthickening δ (({t₀} : Set Parameters) ×ˢ (unitBallDomain m).boundary) := by
      refine mem_cthickening_of_dist_le (t, x) (t₀, v) δ
        (({t₀} : Set Parameters) ×ˢ (unitBallDomain m).boundary) ⟨rfl, hv⟩ ?_
      rw [Prod.dist_eq]
      exact max_le (ht.trans (min_le_right _ _)) (hxv.trans (min_le_right _ _))
    exact hδsub (a := (t, x)) hmem

/-- A compact product neighborhood used to bound all mixed parameter/spatial
derivatives. The ambient factor is a closed thickening of the actual sphere. -/
def normalCollar (m : ℕ) (t₀ : Parameters) (ε : ℝ) :
    Set (Parameters × Ambient m) :=
  closedBall t₀ ε ×ˢ cthickening ε (unitBallDomain m).boundary

theorem isCompact_normalCollar (m : ℕ) (t₀ : Parameters) (ε : ℝ) :
    IsCompact (normalCollar m t₀ ε) :=
  (isCompact_closedBall t₀ ε).prod (unitBallDomain m).isCompact_boundary.cthickening

/-- All joint derivatives of the explicit actual normal extension are
bounded on a compact subset of its nonvanishing region. -/
theorem exists_bound_normal_derivative {m : ℕ} (P : RadialProfiles m)
    {K : Set (Parameters × Ambient m)} (hK : IsCompact K)
    (hsub : K ⊆ normalRegion P) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ K,
      ‖iteratedFDeriv ℝ j
        (fun q : Parameters × Ambient m => radialNormalExtension P q.1 q.2) q‖ ≤ B := by
  have hc := ContinuousOn.continuousOn_iteratedFDeriv
    (contDiffOn_radialNormalExtension P) (k := j) (isOpen_normalRegion P) (by simp)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hsub)
  exact ⟨max B 0, le_max_right _ _, fun q hq => (hB q hq).trans (le_max_left _ _)⟩

/-- The scalar factor in the exact quadratic-cancellation identity has the
same compact derivative bounds. -/
theorem exists_bound_normalFactor_derivative {m : ℕ} (P : RadialProfiles m)
    {K : Set (Parameters × Ambient m)} (hK : IsCompact K)
    (hsub : K ⊆ normalRegion P) (j : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ K,
      ‖iteratedFDeriv ℝ j
        (fun q : Parameters × Ambient m => radialNormalFactor P q.1 q.2) q‖ ≤ B := by
  have hc := ContinuousOn.continuousOn_iteratedFDeriv
    (contDiffOn_radialNormalFactor P) (k := j) (isOpen_normalRegion P) (by simp)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hc.mono hsub)
  exact ⟨max B 0, le_max_right _ _, fun q hq => (hB q hq).trans (le_max_left _ _)⟩

/-- Around each actual admissible parameter there is one compact collar on
which every joint derivative of both normal and scalar factor is bounded.
The derivative bound may depend on the derivative order and base parameter. -/
theorem exists_uniform_normal_collar {m : ℕ} (P : RadialProfiles m)
    (t₀ : Parameters) (ht₀ : (P.lipSum t₀ : ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ closedBall t₀ ε, (P.lipSum t : ℝ) < 1) ∧
      normalCollar m t₀ ε ⊆ normalRegion P ∧
      (∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ normalCollar m t₀ ε,
        ‖iteratedFDeriv ℝ j
          (fun q : Parameters × Ambient m => radialNormalExtension P q.1 q.2) q‖ ≤ B) ∧
      (∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ normalCollar m t₀ ε,
        ‖iteratedFDeriv ℝ j
          (fun q : Parameters × Ambient m => radialNormalFactor P q.1 q.2) q‖ ≤ B) := by
  obtain ⟨ε, hε, hadm, hbound⟩ := exists_uniform_conormal_collar P t₀ ht₀
  have hsub : normalCollar m t₀ ε ⊆ normalRegion P := by
    intro q hq
    have hc : 0 < (1 - (P.lipSum t₀ : ℝ)) / 2 := by linarith
    exact norm_pos_iff.mp (hc.trans (hbound q.1 hq.1 q.2 hq.2))
  exact ⟨ε, hε, hadm, hsub,
    fun j => exists_bound_normal_derivative P (isCompact_normalCollar m t₀ ε) hsub j,
    fun j => exists_bound_normalFactor_derivative P (isCompact_normalCollar m t₀ ε) hsub j⟩

/-- Joint derivatives are uniformly Lipschitz on compact subsets of the
nonvanishing region. No convexity of the ambient collar is required. -/
theorem exists_lipschitzOnWith_normal_derivative {m : ℕ} (P : RadialProfiles m)
    {K : Set (Parameters × Ambient m)} (hK : IsCompact K)
    (hsub : K ⊆ normalRegion P) (j : ℕ) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (iteratedFDeriv ℝ j
        (fun q : Parameters × Ambient m => radialNormalExtension P q.1 q.2)) K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro q hq
  have hN := (contDiffOn_radialNormalExtension P).contDiffAt
    ((isOpen_normalRegion P).mem_nhds (hsub hq))
  have hJ : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j
      (fun q : Parameters × Ambient m => radialNormalExtension P q.1 q.2)) q :=
    hN.iteratedFDeriv_right (by simp)
  obtain ⟨L, U, hU, hL⟩ := hJ.exists_lipschitzOnWith
  exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩

theorem exists_lipschitzOnWith_normalFactor_derivative {m : ℕ} (P : RadialProfiles m)
    {K : Set (Parameters × Ambient m)} (hK : IsCompact K)
    (hsub : K ⊆ normalRegion P) (j : ℕ) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (iteratedFDeriv ℝ j
        (fun q : Parameters × Ambient m => radialNormalFactor P q.1 q.2)) K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro q hq
  have hN := (contDiffOn_radialNormalFactor P).contDiffAt
    ((isOpen_normalRegion P).mem_nhds (hsub hq))
  have hJ : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j
      (fun q : Parameters × Ambient m => radialNormalFactor P q.1 q.2)) q :=
    hN.iteratedFDeriv_right (by simp)
  obtain ⟨L, U, hU, hL⟩ := hJ.exists_lipschitzOnWith
  exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩

/-- A single actual collar works for all derivative orders; each order has
its own uniform Lipschitz constants. -/
theorem exists_uniform_lipschitz_normal_collar {m : ℕ} (P : RadialProfiles m)
    (t₀ : Parameters) (ht₀ : (P.lipSum t₀ : ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ closedBall t₀ ε, (P.lipSum t : ℝ) < 1) ∧
      normalCollar m t₀ ε ⊆ normalRegion P ∧
      (∀ j : ℕ, ∃ L : ℝ≥0, LipschitzOnWith L
        (iteratedFDeriv ℝ j
          (fun q : Parameters × Ambient m => radialNormalExtension P q.1 q.2))
        (normalCollar m t₀ ε)) ∧
      (∀ j : ℕ, ∃ L : ℝ≥0, LipschitzOnWith L
        (iteratedFDeriv ℝ j
          (fun q : Parameters × Ambient m => radialNormalFactor P q.1 q.2))
        (normalCollar m t₀ ε)) := by
  obtain ⟨ε, hε, hadm, hsub, _, _⟩ := exists_uniform_normal_collar P t₀ ht₀
  exact ⟨ε, hε, hadm, hsub,
    fun j => exists_lipschitzOnWith_normal_derivative P
      (isCompact_normalCollar m t₀ ε) hsub j,
    fun j => exists_lipschitzOnWith_normalFactor_derivative P
      (isCompact_normalCollar m t₀ ε) hsub j⟩

/-- The direction of the `i`-th amplitude in the space of amplitudes and points. -/
def normalParameterDirection (m : ℕ) (i : Fin 4) : Parameters × Ambient m :=
  (coordinateDirection i, 0)

/-- The iterated amplitude derivative along the word `w` of the normalized radial conormal, as a
joint function of amplitudes and points. -/
def jointNormalJet {m : ℕ} (P : RadialProfiles m) (w : List (Fin 4)) :=
  iterDirection (normalParameterDirection m) w
    (fun q : Parameters × Ambient m => radialNormalExtension P q.1 q.2)

/-- The iterated amplitude derivative along the word `w` of the radial normal factor, as a joint
function of amplitudes and points. -/
def jointNormalFactorJet {m : ℕ} (P : RadialProfiles m) (w : List (Fin 4)) :=
  iterDirection (normalParameterDirection m) w
    (fun q : Parameters × Ambient m => radialNormalFactor P q.1 q.2)

/-- The iterated amplitude derivative along the word `w` of the normalized radial conormal at the
fixed point `x`, evaluated at `t`. -/
def normalParameterJet {m : ℕ} (P : RadialProfiles m) (w : List (Fin 4))
    (t : Parameters) (x : Ambient m) : Ambient m :=
  iterDirection coordinateDirection w (fun s => radialNormalExtension P s x) t

/-- The iterated amplitude derivative along the word `w` of the radial normal factor at the fixed
point `x`, evaluated at `t`. -/
def normalFactorParameterJet {m : ℕ} (P : RadialProfiles m) (w : List (Fin 4))
    (t : Parameters) (x : Ambient m) : ℝ :=
  iterDirection coordinateDirection w (fun s => radialNormalFactor P s x) t

theorem contDiffOn_jointNormalJet {m : ℕ} (P : RadialProfiles m) (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (jointNormalJet P w) (normalRegion P) :=
  contDiffOn_iterDirection (isOpen_normalRegion P) (contDiffOn_radialNormalExtension P)
    (normalParameterDirection m) w

theorem contDiffOn_jointNormalFactorJet {m : ℕ} (P : RadialProfiles m) (w : List (Fin 4)) :
    ContDiffOn ℝ ∞ (jointNormalFactorJet P w) (normalRegion P) :=
  contDiffOn_iterDirection (isOpen_normalRegion P) (contDiffOn_radialNormalFactor P)
    (normalParameterDirection m) w

theorem normalParameterJet_eq_joint {m : ℕ} (P : RadialProfiles m) (w : List (Fin 4))
    (t : Parameters) (x : Ambient m) (hC : radialConormal P t x ≠ 0) :
    normalParameterJet P w t x = jointNormalJet P w (t, x) := by
  have hU : IsOpen {s : Parameters | (s, x) ∈ normalRegion P} :=
    (isOpen_normalRegion P).preimage (continuous_id.prodMk continuous_const)
  exact iterDirection_prodMk (isOpen_normalRegion P)
    (contDiffOn_radialNormalExtension P) hU x (fun _ hs => hs)
    coordinateDirection w hC

theorem normalFactorParameterJet_eq_joint {m : ℕ} (P : RadialProfiles m) (w : List (Fin 4))
    (t : Parameters) (x : Ambient m) (hC : radialConormal P t x ≠ 0) :
    normalFactorParameterJet P w t x = jointNormalFactorJet P w (t, x) := by
  have hU : IsOpen {s : Parameters | (s, x) ∈ normalRegion P} :=
    (isOpen_normalRegion P).preimage (continuous_id.prodMk continuous_const)
  exact iterDirection_prodMk (isOpen_normalRegion P)
    (contDiffOn_radialNormalFactor P) hU x (fun _ hs => hs)
    coordinateDirection w hC

theorem exists_bound_jointNormalJet {m : ℕ} (P : RadialProfiles m)
    {K : Set (Parameters × Ambient m)} (hK : IsCompact K)
    (hsub : K ⊆ normalRegion P) (w : List (Fin 4)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ K, ‖jointNormalJet P w q‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_jointNormalJet P w).continuousOn.mono hsub)
  exact ⟨max B 0, le_max_right _ _, fun q hq => (hB q hq).trans (le_max_left _ _)⟩

theorem exists_bound_jointNormalFactorJet {m : ℕ} (P : RadialProfiles m)
    {K : Set (Parameters × Ambient m)} (hK : IsCompact K)
    (hsub : K ⊆ normalRegion P) (w : List (Fin 4)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ K, ‖jointNormalFactorJet P w q‖ ≤ B := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    ((contDiffOn_jointNormalFactorJet P w).continuousOn.mono hsub)
  exact ⟨max B 0, le_max_right _ _, fun q hq => (hB q hq).trans (le_max_left _ _)⟩

theorem exists_lipschitzOnWith_jointNormalJet {m : ℕ} (P : RadialProfiles m)
    {K : Set (Parameters × Ambient m)} (hK : IsCompact K)
    (hsub : K ⊆ normalRegion P) (w : List (Fin 4)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (jointNormalJet P w) K := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  intro q hq
  have hN := (contDiffOn_jointNormalJet P w).contDiffAt
    ((isOpen_normalRegion P).mem_nhds (hsub hq))
  obtain ⟨L, U, hU, hL⟩ := (hN.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).exists_lipschitzOnWith
  exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩

/-- Actual parameter-word normal jets are uniformly bounded and spatially
Lipschitz on the whole sphere, on one common parameter neighborhood.
The scalar normal-factor jets are bounded on the same neighborhood. -/
theorem exists_uniform_normal_word_estimates {m : ℕ} (P : RadialProfiles m)
    (t₀ : Parameters) (ht₀ : (P.lipSum t₀ : ℝ) < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ closedBall t₀ ε, (P.lipSum t : ℝ) < 1) ∧
      ∀ w : List (Fin 4), ∃ B L : ℝ, 0 ≤ B ∧ 0 ≤ L ∧
        (∀ t ∈ closedBall t₀ ε, ∀ x ∈ (unitBallDomain m).boundary,
          ‖normalParameterJet P w t x‖ ≤ B ∧ ‖normalFactorParameterJet P w t x‖ ≤ B) ∧
        (∀ t ∈ closedBall t₀ ε, ∀ u ∈ (unitBallDomain m).boundary,
          ∀ v ∈ (unitBallDomain m).boundary,
          ‖normalParameterJet P w t u - normalParameterJet P w t v‖ ≤ L * ‖u - v‖) := by
  obtain ⟨ε, hε, hadm, hsub, _, _⟩ := exists_uniform_normal_collar P t₀ ht₀
  have hmem (t : Parameters) (ht : t ∈ closedBall t₀ ε)
      (x : Ambient m) (hx : x ∈ (unitBallDomain m).boundary) :
      (t, x) ∈ normalCollar m t₀ ε :=
    ⟨ht, self_subset_cthickening (δ := ε) _ hx⟩
  refine ⟨ε, hε, hadm, fun w => ?_⟩
  obtain ⟨B₁, hB₁, hb₁⟩ := exists_bound_jointNormalJet P
    (isCompact_normalCollar m t₀ ε) hsub w
  obtain ⟨B₂, hB₂, hb₂⟩ := exists_bound_jointNormalFactorJet P
    (isCompact_normalCollar m t₀ ε) hsub w
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_jointNormalJet P
    (isCompact_normalCollar m t₀ ε) hsub w
  refine ⟨max B₁ B₂, L, hB₁.trans (le_max_left _ _), L.coe_nonneg, ?_, ?_⟩
  · intro t ht x hx
    rw [normalParameterJet_eq_joint P w t x (radialConormal_ne_zero P t (hadm t ht) hx),
      normalFactorParameterJet_eq_joint P w t x (radialConormal_ne_zero P t (hadm t ht) hx)]
    exact ⟨(hb₁ (t, x) (hmem t ht x hx)).trans (le_max_left _ _),
      (hb₂ (t, x) (hmem t ht x hx)).trans (le_max_right _ _)⟩
  · intro t ht u hu v hv
    rw [normalParameterJet_eq_joint P w t u (radialConormal_ne_zero P t (hadm t ht) hu),
      normalParameterJet_eq_joint P w t v (radialConormal_ne_zero P t (hadm t ht) hv)]
    simpa [dist_eq_norm, Prod.norm_def] using
      hL.dist_le_mul (t, u) (hmem t ht u hu) (t, v) (hmem t ht v hv)

end ClassicalAnalysis.SzegoDiagonals.ExistingNormalAnnulus
