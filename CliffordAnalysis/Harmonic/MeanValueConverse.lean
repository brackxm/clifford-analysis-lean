/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PoissonRepresentation

/-!
# The mean-value property characterizes harmonic functions

For `n ≥ 2`, a continuous function on an open set with the mean-value property
`u(y) = σ⁻¹ ∫ u(y + rω) dσ(ω)` on every sphere whose closed ball lies in the set
(`HasSphereMeanValueOn`) is harmonic there (`harmonicOnNhd_of_hasSphereMeanValueOn`); conversely
harmonic functions have it (`hasSphereMeanValueOn_of_harmonicOnNhd`).  Small spheres about each
point suffice (`HasLocalSphereMeanValueOn`, `harmonicOnNhd_of_hasLocalSphereMeanValueOn`).

## The argument

At a maximum the mean-value property forces the function to be maximal on the whole sphere
(`eq_of_isMaxOn_of_mean`: a continuous nonnegative function with zero integral vanishes), so
functions with the local mean-value property satisfy the maximum principle on balls
(`le_of_hasLocalSphereMeanValueOn`).  On a ball `B(x, R)` inside the set, `u − P[u]` has the local
mean-value property and is small on the spheres near the boundary (`eventually_abs_sub_poissonIntegral_le`),
hence small inside: `u` is its Poisson integral, which is harmonic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The mean-value property of `w` at `y` on every sphere whose closed ball lies in `B`. -/
def HasSphereMeanValueOn (n : ℕ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ y ∈ B, ∀ r > 0, closedBall y r ⊆ B →
    w y = ((sphereMeasure n).real Set.univ)⁻¹ *
      ∫ ω, w (y + r • (ω : EuclideanSpace ℝ (Fin n))) ∂sphereMeasure n

/-- The local mean-value property of `w` on `B`: at each point of `B`, on every sphere of small
enough radius. -/
def HasLocalSphereMeanValueOn (n : ℕ) (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ y ∈ B, ∀ᶠ r in 𝓝[>] (0 : ℝ), w y = ((sphereMeasure n).real Set.univ)⁻¹ *
    ∫ ω, w (y + r • (ω : EuclideanSpace ℝ (Fin n))) ∂sphereMeasure n

/-- On an open set the mean-value property implies the local one. -/
theorem HasSphereMeanValueOn.hasLocalSphereMeanValueOn {w : 𝔼 → ℝ} {B : Set 𝔼} (hB : IsOpen B)
    (hw : HasSphereMeanValueOn n w B) : HasLocalSphereMeanValueOn n w B := fun y hy => by
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB y hy
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  exact hw y hy r hr.1 ((closedBall_subset_ball hr.2).trans hεB)

/-- At a maximum, the mean-value property forces `w` to be maximal on the whole sphere. -/
theorem eq_of_isMaxOn_of_mean {w : 𝔼 → ℝ} {y : 𝔼} {r : ℝ} (hr : 0 < r) (hn : 0 < n)
    {S : Set 𝔼} (hc : ContinuousOn w S) (hS : closedBall y r ⊆ S) (hmax : ∀ z ∈ S, w z ≤ w y)
    (hmean : w y = ((sphereMeasure n).real Set.univ)⁻¹ *
      ∫ ω, w (y + r • (ω : 𝔼)) ∂sphereMeasure n) (ζ : unitSphere n) :
    w (y + r • (ζ : 𝔼)) = w y := by
  have hφ : ∀ ω : unitSphere n, y + r • (ω : 𝔼) ∈ S := fun ω =>
    hS (add_smul_mem_closedBall y hr.le ω)
  set g : unitSphere n → ℝ := fun ω => w y - w (y + r • (ω : 𝔼))
  have hg : Continuous g := continuous_const.sub (hc.comp_continuous (by fun_prop) hφ)
  have hg0 : 0 ≤ g := fun ω => sub_nonneg.2 (hmax _ (hφ ω))
  have hσ := sphereMeasure_real_univ_pos hn
  have hint : ∫ ω, g ω ∂sphereMeasure n = 0 := by
    have hi : Integrable (fun ω : unitSphere n => w (y + r • (ω : 𝔼))) (sphereMeasure n) :=
      integrable_sphereMeasure_of_continuous (hc.comp_continuous (by fun_prop) hφ)
    simp only [g]
    rw [integral_sub (integrable_const _) hi, integral_const, smul_eq_mul]
    change (sphereMeasure n).real Set.univ * w y - _ = 0
    rw [hmean, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul, sub_self]
  by_contra hne
  have hpos := integral_pos_of_integrable_nonneg_ne_zero hg (integrable_sphereMeasure_of_continuous hg)
    hg0 (x := ζ) (by simp only [g]; exact sub_ne_zero.2 (Ne.symm hne))
  linarith

/-- **The maximum principle for functions with the local mean-value property**: on a ball, a
continuous `w` with the local mean-value property at `≤ δ` on the sphere is `≤ δ` on the closed
ball.  If the maximum
exceeded `δ` it would be attained inside; the maximum set is open by the previous lemma and closed,
so it is the whole ball, and by continuity the maximum is attained on the sphere. -/
theorem le_of_hasLocalSphereMeanValueOn (hn : 0 < n) {w : 𝔼 → ℝ} {c : 𝔼} {ρ : ℝ} (hρ : 0 < ρ)
    (hc : ContinuousOn w (closedBall c ρ)) (hmv : HasLocalSphereMeanValueOn n w (ball c ρ)) {δ : ℝ}
    (hδ : ∀ z, dist z c = ρ → w z ≤ δ) : ∀ z ∈ closedBall c ρ, w z ≤ δ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, hpB, hpmax⟩ := (isCompact_closedBall c ρ).exists_isMaxOn
    ⟨c, mem_closedBall_self hρ.le⟩ hc
  by_contra hne
  push Not at hne
  obtain ⟨z₀, hz₀B, hz₀⟩ := hne
  set M := w p
  have hMδ : δ < M := lt_of_lt_of_le hz₀ (hpmax hz₀B)
  have hpball : p ∈ ball c ρ := by
    rcases (mem_closedBall.1 hpB).lt_or_eq with h | h
    · exact mem_ball.2 h
    · exact absurd (hδ p h) (not_le.2 hMδ)
  set S : Set 𝔼 := {z | z ∈ ball c ρ ∧ w z = M}
  have hSo : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hzb, hzM⟩
    have hr0 : 0 < ρ - dist z c := sub_pos.2 (mem_ball.1 hzb)
    obtain ⟨η, hη, hηmv⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_nhdsWithin_iff.1 (hmv z hzb))
    refine ⟨min (ρ - dist z c) η, lt_min hr0 hη, fun z' hz' => ?_⟩
    have hz'ρ : dist z' z < ρ - dist z c := (mem_ball.1 hz').trans_le (min_le_left _ _)
    have hz'η : dist z' z < η := (mem_ball.1 hz').trans_le (min_le_right _ _)
    have hz'b : z' ∈ ball c ρ := by
      rw [mem_ball]
      linarith [dist_triangle z' z c]
    refine ⟨hz'b, ?_⟩
    by_cases hzz : z' = z
    · rw [hzz, hzM]
    set s := dist z' z
    have hs : 0 < s := dist_pos.2 hzz
    have hsub : closedBall z s ⊆ ball c ρ := fun y hy => by
      rw [mem_ball]; rw [mem_closedBall] at hy
      linarith [dist_triangle y z c]
    have hmean := hηmv s (by
      rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs]; exact hz'η) hs
    set ζ : unitSphere n := ⟨s⁻¹ • (z' - z), by
      rw [mem_unitSphere_iff, norm_smul, ← dist_eq_norm, Real.norm_eq_abs, abs_inv,
        abs_of_pos hs, inv_mul_cancel₀ hs.ne']⟩
    have hz' : z' = z + s • (ζ : 𝔼) := by simp [ζ, smul_smul, mul_inv_cancel₀ hs.ne']
    have hmaxz : ∀ y ∈ closedBall c ρ, w y ≤ w z := fun y hy => hzM ▸ hpmax hy
    rw [hz', eq_of_isMaxOn_of_mean hs hn hc (hsub.trans ball_subset_closedBall) hmaxz
      hmean ζ, hzM]
  have hVo : IsOpen (ball c ρ ∩ w ⁻¹' {M}ᶜ) :=
    (hc.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have hsub := (convex_ball c ρ).isPreconnected.subset_left_of_subset_union hSo hVo
    (Set.disjoint_left.2 fun x hxS hxV => hxV.2 hxS.2)
    (fun x hx => by
      by_cases h : w x = M
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩)
    ⟨p, hpball, hpball, rfl⟩
  -- `w = M` on the ball, hence on the sphere
  have hEq : Set.EqOn w (fun _ => M) (closedBall c ρ) :=
    Set.EqOn.of_subset_closure (fun x hx => (hsub hx).2) hc continuousOn_const
      ball_subset_closedBall (by rw [closure_ball c hρ.ne'])
  obtain ⟨v, hv⟩ := exists_norm_eq 𝔼 hρ.le
  have hzs : dist (c + v) c = ρ := by rw [dist_eq_norm, add_sub_cancel_left, hv]
  have := hδ _ hzs
  rw [hEq (mem_closedBall.2 hzs.le)] at this
  linarith

/-- The mean-value property passes to differences of continuous functions. -/
theorem HasSphereMeanValueOn.sub {v w : 𝔼 → ℝ} {B : Set 𝔼} (hv : HasSphereMeanValueOn n v B)
    (hw : HasSphereMeanValueOn n w B) (hvc : ContinuousOn v B) (hwc : ContinuousOn w B) :
    HasSphereMeanValueOn n (v - w) B := fun y hy r hr hsub => by
  have hφ : ∀ ω : unitSphere n, y + r • (ω : 𝔼) ∈ B := fun ω =>
    hsub (add_smul_mem_closedBall y hr.le ω)
  have hiv : Integrable (fun ω : unitSphere n => v (y + r • (ω : 𝔼))) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (hvc.comp_continuous (by fun_prop) hφ)
  have hiw : Integrable (fun ω : unitSphere n => w (y + r • (ω : 𝔼))) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (hwc.comp_continuous (by fun_prop) hφ)
  simp only [Pi.sub_apply]
  rw [integral_sub hiv hiw, mul_sub, ← hv y hy r hr hsub, ← hw y hy r hr hsub]

/-- The mean-value property passes to negatives. -/
theorem HasSphereMeanValueOn.neg {w : 𝔼 → ℝ} {B : Set 𝔼} (hw : HasSphereMeanValueOn n w B) :
    HasSphereMeanValueOn n (-w) B := fun y hy r hr hsub => by
  simp only [Pi.neg_apply]
  rw [integral_neg, mul_neg, ← hw y hy r hr hsub]

/-- The local mean-value property passes to differences of continuous functions on open sets. -/
theorem HasLocalSphereMeanValueOn.sub {v w : 𝔼 → ℝ} {B : Set 𝔼} (hB : IsOpen B)
    (hv : HasLocalSphereMeanValueOn n v B) (hw : HasLocalSphereMeanValueOn n w B)
    (hvc : ContinuousOn v B) (hwc : ContinuousOn w B) :
    HasLocalSphereMeanValueOn n (v - w) B := fun y hy => by
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 hB y hy
  filter_upwards [hv y hy, hw y hy, Ioo_mem_nhdsGT hε] with r hvr hwr hr
  have hφ : ∀ ω : unitSphere n, y + r • (ω : 𝔼) ∈ B := fun ω =>
    hεB ((closedBall_subset_ball hr.2) (add_smul_mem_closedBall y hr.1.le ω))
  have hiv : Integrable (fun ω : unitSphere n => v (y + r • (ω : 𝔼))) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (hvc.comp_continuous (by fun_prop) hφ)
  have hiw : Integrable (fun ω : unitSphere n => w (y + r • (ω : 𝔼))) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (hwc.comp_continuous (by fun_prop) hφ)
  simp only [Pi.sub_apply]
  rw [integral_sub hiv hiw, mul_sub, ← hvr, ← hwr]

/-- The local mean-value property passes to negatives. -/
theorem HasLocalSphereMeanValueOn.neg {w : 𝔼 → ℝ} {B : Set 𝔼}
    (hw : HasLocalSphereMeanValueOn n w B) : HasLocalSphereMeanValueOn n (-w) B := fun y hy => by
  filter_upwards [hw y hy] with r hr
  simp only [Pi.neg_apply]
  rw [integral_neg, mul_neg, ← hr]

/-- **Harmonic functions have the mean-value property** on every sphere inside the set, `n ≥ 2`. -/
theorem hasSphereMeanValueOn_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {B : Set 𝔼}
    (hu : HarmonicOnNhd u B) : HasSphereMeanValueOn n u B := fun y _ r hr hsub => by
  have h := eq_inv_smul_integral_of_harmonicOnNhd hn hr (hu.continuousOn.mono hsub)
    (hu.mono (ball_subset_closedBall.trans hsub))
  simpa [smul_eq_mul] using h

/-- **The local mean-value property characterizes harmonic functions**, `n ≥ 2`: a continuous
function on an open set with the mean-value property on all small spheres about each of its points
is harmonic there.  On a ball it differs from its Poisson integral by a function with the local
mean-value property, small on the spheres near the boundary, hence small inside by the maximum
principle for such functions. -/
theorem harmonicOnNhd_of_hasLocalSphereMeanValueOn (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hc : ContinuousOn u Ω) (hmv : HasLocalSphereMeanValueOn n u Ω) :
    HarmonicOnNhd u Ω := by
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  set R := ε / 2
  have hR : 0 < R := half_pos hε
  have hB : closedBall x R ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  set g : unitSphere n → ℝ := fun ω => u (x + R • (ω : 𝔼))
  have hg : Continuous g :=
    (hc.mono hB).comp_continuous (by fun_prop) (add_smul_mem_closedBall x hR.le)
  set P : 𝔼 → ℝ := fun y => poissonIntegral n g (R⁻¹ • (y - x))
  have hP : HarmonicOnNhd P (ball x R) := harmonicOnNhd_poissonIntegral_ball hg x hR
  have heq : ∀ y ∈ ball x R, u y = P y := by
    intro y hy
    rw [← sub_eq_zero, ← abs_nonpos_iff]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    rw [zero_add]
    have hS : {z : 𝔼 | R / 2 ≤ dist z x ∧ dist z x ≤ R} ⊆ Ω := fun z hz =>
      hB (mem_closedBall.2 hz.2)
    obtain ⟨ρ, hρδ, hρ⟩ := ((eventually_abs_sub_poissonIntegral_le hn hR (hc.mono hS) hδ).and
      (Ioo_mem_nhdsLT (mem_ball.1 hy))).exists
    obtain ⟨hρy, hρR⟩ := hρ
    have hρ0 : 0 < ρ := lt_of_le_of_lt dist_nonneg hρy
    have hBρ : closedBall x ρ ⊆ ball x R := closedBall_subset_ball hρR
    set w : 𝔼 → ℝ := u - P
    have hwc : ContinuousOn w (closedBall x ρ) :=
      (hc.mono (hBρ.trans (ball_subset_closedBall.trans hB))).sub (hP.continuousOn.mono hBρ)
    have hBρR : ball x ρ ⊆ Ω := (ball_subset_ball hρR.le).trans (ball_subset_closedBall.trans hB)
    have huρ : HasLocalSphereMeanValueOn n u (ball x ρ) := fun z hz => hmv z (hBρR hz)
    have hwmv : HasLocalSphereMeanValueOn n w (ball x ρ) :=
      HasLocalSphereMeanValueOn.sub isOpen_ball huρ
        ((hasSphereMeanValueOn_of_harmonicOnNhd hn (hP.mono (ball_subset_ball hρR.le))).hasLocalSphereMeanValueOn
          isOpen_ball)
        (hc.mono hBρR) (hP.continuousOn.mono (ball_subset_ball hρR.le))
    have hbd : ∀ z, dist z x = ρ → |w z| ≤ δ := fun z hz => hρδ z hz
    have h1 := le_of_hasLocalSphereMeanValueOn (by omega) hρ0 hwc hwmv
      (fun z hz => le_of_abs_le (hbd z hz)) y (mem_closedBall.2 hρy.le)
    have h2 := le_of_hasLocalSphereMeanValueOn (by omega) hρ0 hwc.neg hwmv.neg
      (fun z hz => (neg_le_abs (w z)).trans (hbd z hz)) y (mem_closedBall.2 hρy.le)
    simp only [w, Pi.sub_apply, Pi.neg_apply] at h1 h2
    rw [abs_le]; constructor <;> linarith
  refine (harmonicAt_congr_nhds ?_).2 (hP x (mem_ball_self hR))
  filter_upwards [ball_mem_nhds x hR] with y hy
  exact heq y hy

/-- **The mean-value property characterizes harmonic functions**, `n ≥ 2`: a continuous function
on an open set with the mean-value property on every sphere inside it is harmonic there. -/
theorem harmonicOnNhd_of_hasSphereMeanValueOn (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) (hc : ContinuousOn u Ω) (hmv : HasSphereMeanValueOn n u Ω) :
    HarmonicOnNhd u Ω :=
  harmonicOnNhd_of_hasLocalSphereMeanValueOn hn hΩ hc (hmv.hasLocalSphereMeanValueOn hΩ)

end CliffordAnalysis
