/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Symmetry.EqualAmplitude
public import ClassicalAnalysis.SzegoDiagonals.Geometry.UniformRemainder

@[expose] public section

/-!
# Strict convexity of the closures of the radial domains

For small amplitudes and normalized profiles the closure of the radial domain is strictly
convex: the combination of two boundary points stays at norm less than one after the radial
rescaling, with explicit remainders.  The Clifford statements on the Szegő diagonals of these
domains are `CliffordAnalysis/Hardy/SzegoDiagonals/Geometry/StrictConvexity.lean`.
-/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff

set_option maxRecDepth 4096

namespace ClassicalAnalysis.SzegoDiagonals.ExistingPaperConvexity

open ExistingRadialFamily ExistingRadialJacobian ExistingRadialCancellation
open ExistingKernelCancellation ExistingUniformRemainder
open ExistingLocalizedFamilies ExistingPaperEqualAmplitude ExistingPaperSymmetryConclusion

variable {m : ℕ}

/-- The squared-norm identity for a real convex combination. -/
theorem norm_combo_sq (u v : Ambient m) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) :
    ‖a • u + b • v‖^2 =
      a*‖u‖^2 + b*‖v‖^2 - a*b*‖u-v‖^2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg ha,abs_of_nonneg hb,real_inner_smul_left,real_inner_smul_right,
    norm_sub_sq_real]
  calc
    _ = (a+b)*(a*‖u‖^2+b*‖v‖^2) -
        a*b*(‖u‖^2-2*⟪u,v⟫_ℝ+‖v‖^2) := by ring
    _ = _ := by rw [hab,one_mul]

theorem norm_combo_margin (u v : Ambient m) (hu : ‖u‖ ≤ 1)
    (hv : ‖v‖ ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) :
    ‖a • u + b • v‖ ≤ 1 - (a*b*‖u-v‖^2)/2 := by
  have hu2 : ‖u‖^2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖^2 ≤ 1 := by nlinarith [norm_nonneg v]
  have h1 := mul_le_mul_of_nonneg_left hu2 ha
  have h2 := mul_le_mul_of_nonneg_left hv2 hb
  have hsq := norm_combo_sq u v a b ha hb hab
  simp only [mul_one] at h1 h2
  nlinarith [sq_nonneg (‖a • u + b • v‖ - 1)]

/-- The exact Taylor cancellation at the barycentre, for the actual
radial position map, with both first-order terms cancelling. -/
theorem radial_combo_remainders (P : RadialProfiles m) (t : Parameters)
    (u v : Ambient m) {a b : ℝ} (hab : a+b = 1) :
    let w := a • u + b • v
    a • radialPosition P t u + b • radialPosition P t v - radialPosition P t w =
      a • radialTaylorRemainder P t u w + b • radialTaylorRemainder P t v w := by
  dsimp only
  let w := a • u + b • v
  let L := radialDerivative P t w
  let F := radialPosition P t
  have hw : a • (u-w) + b • (v-w) = 0 := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
    exact sub_self w
  have hL : a • L (u-w) + b • L (v-w) = 0 := by
    rw [← map_smul,← map_smul,← map_add,hw,map_zero]
  have hF : a • F w + b • F w = F w := by
    rw [← add_smul,hab,one_smul]
  change a • F u + b • F v - F w =
    a • (F u - F w - L (u-w)) + b • (F v - F w - L (v-w))
  simp only [smul_sub]
  calc
    _ = a • F u + b • F v - (a • F w+b • F w) -
        (a • L (u-w)+b • L (v-w)) := by rw [hF,hL,sub_zero]
    _ = _ := by abel

theorem norm_radial_combo_error (P : RadialProfiles m) (t : Parameters)
    (u v : Ambient m) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b = 1) :
    let w := a • u + b • v
    ‖a • radialPosition P t u + b • radialPosition P t v -
      radialPosition P t w‖ ≤
        (‖t‖ * remainderBound P) * (a*b*‖u-v‖^2) := by
  dsimp only
  let w := a • u+b • v
  let C := ‖t‖ * remainderBound P
  have huw : u-w = b • (u-v) := calc
    u-w = (a+b) • u - (a • u+b • v) := by rw [hab,one_smul]
    _ = _ := by rw [add_smul,smul_sub]; abel
  have hvw : v-w = a • (v-u) := calc
    v-w = (a+b) • v - (a • u+b • v) := by rw [hab,one_smul]
    _ = _ := by rw [add_smul,smul_sub]; abel
  have hu := norm_radialTaylorRemainder_le_of_norm_le P t u w
    (T := ‖t‖) le_rfl
  have hv := norm_radialTaylorRemainder_le_of_norm_le P t v w
    (T := ‖t‖) le_rfl
  change ‖radialTaylorRemainder P t u w‖ ≤ C * ‖u-w‖^2 at hu
  change ‖radialTaylorRemainder P t v w‖ ≤ C * ‖v-w‖^2 at hv
  rw [huw,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb] at hu
  rw [hvw,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,norm_sub_rev v u] at hv
  change ‖a • radialPosition P t u+b • radialPosition P t v-
    radialPosition P t w‖ ≤ C*(a*b*‖u-v‖^2)
  rw [radial_combo_remainders P t u v hab]
  calc
    _ ≤ ‖a • radialTaylorRemainder P t u w‖ +
        ‖b • radialTaylorRemainder P t v w‖ := norm_add_le _ _
    _ = a*‖radialTaylorRemainder P t u w‖ +
        b*‖radialTaylorRemainder P t v w‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg ha,abs_of_nonneg hb]
    _ ≤ a*(C*(b*‖u-v‖)^2)+b*(C*(a*‖u-v‖)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)
    _ = C*(a*b*‖u-v‖^2)*(a+b) := by ring
    _ = _ := by rw [hab,mul_one]

/-- A chord with distinct preimages in the closed unit ball lies strictly
inside the mapped domain. The smallness bounds are explicit in terms of
already proved actual derivative estimates. -/
theorem radial_combo_inverse_norm_lt_one (P : RadialProfiles m) (t : Parameters)
    (hLip : (P.lipSum t : ℝ) ≤ 1/2)
    (hRem : ‖t‖ * remainderBound P ≤ 1/8)
    {u v : Ambient m} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (huv : u ≠ v)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1) :
    ‖(P.diffeo t (lt_of_le_of_lt hLip (by norm_num))).toHomeomorph.symm
        (a • radialPosition P t u+b • radialPosition P t v)‖ < 1 := by
  let w := a • u+b • v
  let C := ‖t‖ * remainderBound P
  let δ := a*b*‖u-v‖^2
  let h := (P.diffeo t (lt_of_le_of_lt hLip (by norm_num))).toHomeomorph
  let q := h.symm (a • radialPosition P t u+b • radialPosition P t v)
  have hδ : 0 < δ := by
    have hnorm : 0 < ‖u-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huv)
    dsimp [δ]
    positivity
  have hq : radialPosition P t q =
      a • radialPosition P t u+b • radialPosition P t v := by
    rw [radialPosition_eq_diffeo P t (lt_of_le_of_lt hLip (by norm_num))]
    exact h.apply_symm_apply _
  have herr := norm_radial_combo_error P t u v ha.le hb.le hab
  change ‖a • radialPosition P t u+b • radialPosition P t v-radialPosition P t w‖ ≤
    C*δ at herr
  have hlower : (1-(P.lipSum t : ℝ))*‖q-w‖ ≤
      ‖radialPosition P t q-radialPosition P t w‖ :=
    norm_radialMap_sub_lower P t q w
  rw [hq] at hlower
  have hhalf : (1/2 : ℝ)*‖q-w‖ ≤ (1-(P.lipSum t : ℝ))*‖q-w‖ :=
    mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hC : C ≤ 1/8 := hRem
  have herror : ‖q-w‖ ≤ δ/4 := by
    have hbound := hhalf.trans (hlower.trans herr)
    have hCδ := mul_le_mul_of_nonneg_right hC hδ.le
    linarith
  have hw : ‖w‖ ≤ 1-δ/2 := norm_combo_margin u v hu hv ha.le hb.le hab
  have hqnorm : ‖q‖ ≤ ‖q-w‖+‖w‖ := by
    simpa only [sub_add_cancel] using norm_add_le (q-w) w
  change ‖q‖ < 1
  linarith

/-- The actual closure is strictly convex (in particular, its interior
is convex). This is stronger than just StrictConvex of an open set. -/
theorem radialDomain_strictConvex_closure (P : RadialProfiles m) (t : Parameters)
    (hLip : (P.lipSum t : ℝ) ≤ 1/2)
    (hRem : ‖t‖ * remainderBound P ≤ 1/8) :
    StrictConvex ℝ (closure ((P.domain (unitBallDomain m) t).inner)) := by
  let D := P.domain (unitBallDomain m) t
  have ht : (P.lipSum t : ℝ) < 1 := lt_of_le_of_lt hLip (by norm_num)
  let h := (P.diffeo t ht).toHomeomorph
  have hρ (x : Ambient m) : D.ρ x = ‖h.symm x‖^2-1 := by
    dsimp [D,h]
    rw [P.domain_eq_map (unitBallDomain m) ht,SmoothDomain.map_ρ]
    rfl
  change StrictConvex ℝ (closure D.inner)
  intro x hx y hy hxy a b ha hb hab
  let u := h.symm x
  let v := h.symm y
  have hxu : radialPosition P t u = x := by
    rw [radialPosition_eq_diffeo P t ht]
    exact h.apply_symm_apply x
  have hyv : radialPosition P t v = y := by
    rw [radialPosition_eq_diffeo P t ht]
    exact h.apply_symm_apply y
  have hu : ‖u‖ ≤ 1 := by
    rw [D.closure_inner] at hx
    change D.ρ x ≤ 0 at hx
    rw [hρ] at hx
    change ‖h.symm x‖ ≤ 1
    nlinarith [norm_nonneg (h.symm x)]
  have hv : ‖v‖ ≤ 1 := by
    rw [D.closure_inner] at hy
    change D.ρ y ≤ 0 at hy
    rw [hρ] at hy
    change ‖h.symm y‖ ≤ 1
    nlinarith [norm_nonneg (h.symm y)]
  have huv : u ≠ v := by
    intro he
    exact hxy (by rw [← hxu,← hyv,he])
  have hnorm := radial_combo_inverse_norm_lt_one P t hLip hRem hu hv huv ha hb hab
  rw [hxu,hyv] at hnorm
  have hinner : a • x+b • y ∈ D.inner := by
    change D.ρ (a • x+b • y) < 0
    rw [hρ]
    have hlt : ‖h.symm (a • x+b • y)‖ < 1 := hnorm
    nlinarith [norm_nonneg (h.symm (a • x+b • y))]
  apply interior_mono (subset_closure : D.inner ⊆ closure D.inner)
  rwa [D.isOpen_inner.interior_eq]

/-- Both quantitative smallness conditions hold in a neighbourhood
of zero, for each fixed smooth compactly supported profile family. -/
theorem eventually_small_profiles (P : RadialProfiles m) :
    ∀ᶠ t : Parameters in 𝓝 0,
      (P.lipSum t : ℝ) ≤ 1/2 ∧ ‖t‖ * remainderBound P ≤ 1/8 := by
  have h₁ : ContinuousAt (fun t : Parameters => (P.lipSum t : ℝ)) 0 :=
    P.continuous_lipSum.continuousAt
  have h₂ : ContinuousAt (fun t : Parameters => ‖t‖ * remainderBound P) 0 :=
    (continuous_norm.mul continuous_const).continuousAt
  have hLip : ∀ᶠ t : Parameters in 𝓝 0, (P.lipSum t : ℝ) < 1/2 :=
    h₁ (Iio_mem_nhds (by simp [RadialProfiles.lipSum]))
  have hRem : ∀ᶠ t : Parameters in 𝓝 0, ‖t‖ * remainderBound P < 1/8 :=
    h₂ (Iio_mem_nhds (by norm_num))
  filter_upwards [hLip,hRem] with t ht hr
  exact ⟨ht.le,hr.le⟩

end ClassicalAnalysis.SzegoDiagonals.ExistingPaperConvexity
