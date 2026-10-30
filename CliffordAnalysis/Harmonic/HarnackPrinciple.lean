/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Harnack
public import CliffordAnalysis.Harmonic.HarmonicConvergence

/-!
# Harnack's principle

For `n ≥ 2`, an increasing sequence of harmonic functions on a connected open set, bounded above at
one point, converges locally uniformly to a harmonic function (`harnack_principle`).  Harnack's
inequality on half balls, `2^{−n} w(c) ≤ w(y) ≤ 2ⁿ w(c)` for `w ≥ 0` harmonic (`harnack_half_ball`),
applied to `u_m − u_k ≥ 0`, makes the set of points where the sequence is bounded both open and
closed in the set, and bounds `f − u_k` near `x` by `2ⁿ (f − u_k)(x)`; the limit is harmonic by
Weierstrass' theorem (`Harmonic/HarmonicConvergence.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Harnack on the half ball**: `w ≥ 0` harmonic on an open set containing `B̄(c, R)` satisfies
`2^{−n} w(c) ≤ w(y) ≤ 2^n w(c)` on `B(c, R/2)`, `n ≥ 2`. -/
theorem harnack_half_ball (hn : 2 ≤ n) {w : 𝔼 → ℝ} {Ω : Set 𝔼} (hw : HarmonicOnNhd w Ω)
    {c : 𝔼} {R : ℝ} (hR : 0 < R) (hB : closedBall c R ⊆ Ω) (hpos : ∀ y ∈ closedBall c R, 0 ≤ w y)
    {y : 𝔼} (hy : y ∈ ball c (R / 2)) :
    (2 : ℝ)⁻¹ ^ n * w c ≤ w y ∧ w y ≤ 2 ^ n * w c := by
  have hyR : y ∈ ball c R := ball_subset_ball (half_le_self hR.le) hy
  obtain ⟨h1, h2⟩ := harnack_of_harmonicOnNhd hn hR (hw.continuousOn.mono hB)
    (hw.mono (ball_subset_closedBall.trans hB)) hpos hyR
  set ρ := dist y c / R
  have hρ0 : 0 ≤ ρ := div_nonneg dist_nonneg hR.le
  have hρ : ρ < 1 / 2 := by
    rw [div_lt_iff₀ hR]; have := mem_ball.1 hy; linarith
  have hwc : 0 ≤ w c := hpos c (mem_closedBall_self hR.le)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2 ⊢
  constructor
  · refine le_trans ?_ h1
    refine mul_le_mul_of_nonneg_right ?_ hwc
    -- `2^{-n} ≤ (1 − ρ)/(1 + ρ)^{n−1}`
    rw [le_div_iff₀ (by positivity)]
    have ha : (1 + ρ) ^ m ≤ 2 ^ m := pow_le_pow_left₀ (by linarith) (by linarith) _
    calc (2 : ℝ)⁻¹ ^ (m + 1) * (1 + ρ) ^ m ≤ (2 : ℝ)⁻¹ ^ (m + 1) * 2 ^ m :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 1 / 2 := by
          rw [inv_pow, pow_succ]; field_simp
      _ ≤ 1 - ρ := by linarith
  · refine h2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hwc
    -- `(1 + ρ)/(1 − ρ)^{n−1} ≤ 2^n`
    rw [div_le_iff₀ (by apply pow_pos; linarith)]
    have hb : (2 : ℝ)⁻¹ ^ m ≤ (1 - ρ) ^ m :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    calc 1 + ρ ≤ 2 := by linarith
      _ = 2 ^ (m + 1) * (2 : ℝ)⁻¹ ^ m := by
          rw [inv_pow, pow_succ]; field_simp
      _ ≤ 2 ^ (m + 1) * (1 - ρ) ^ m := mul_le_mul_of_nonneg_left hb (by positivity)

/-- **Harnack's principle**, `n ≥ 2`: an increasing sequence of harmonic functions on a connected
open set, bounded above at one point, converges locally uniformly on the set to a harmonic
function.  Harnack on half balls makes the set of points where the sequence is bounded open and
closed, and bounds `f − uₖ` near `x` by `2ⁿ (f − uₖ)(x)`. -/
theorem harnack_principle (hn : 2 ≤ n) {u : ℕ → 𝔼 → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hu : ∀ k, HarmonicOnNhd (u k) Ω)
    (hmono : ∀ k, ∀ x ∈ Ω, u k x ≤ u (k + 1) x) {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω)
    (hbdd : BddAbove (Set.range fun k => u k x₀)) :
    ∃ f : 𝔼 → ℝ, HarmonicOnNhd f Ω ∧ TendstoLocallyUniformlyOn u f atTop Ω := by
  have hmon : ∀ x ∈ Ω, Monotone fun k => u k x := fun x hx =>
    monotone_nat_of_le_succ fun k => hmono k x hx
  have hball : ∀ x ∈ Ω, ∃ R > 0, closedBall x R ⊆ Ω := fun x hx => by
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεΩ⟩
  -- Harnack for `u m − u k`, `k ≤ m`, on half balls
  have hH : ∀ x ∈ Ω, ∃ R > 0, closedBall x R ⊆ Ω ∧ ∀ k m, k ≤ m → ∀ y ∈ ball x (R / 2),
      (2 : ℝ)⁻¹ ^ n * (u m x - u k x) ≤ u m y - u k y ∧
        u m y - u k y ≤ 2 ^ n * (u m x - u k x) := fun x hx => by
    obtain ⟨R, hR, hB⟩ := hball x hx
    refine ⟨R, hR, hB, fun k m hkm y hy => ?_⟩
    have := harnack_half_ball hn ((hu m).sub (hu k)) hR hB
      (fun z hz => sub_nonneg.2 (hmon z (hB hz) hkm)) hy
    simpa using this
  -- the set where the sequence is bounded is open and closed in `Ω`
  set S : Set 𝔼 := {x | x ∈ Ω ∧ BddAbove (Set.range fun k => u k x)}
  set T : Set 𝔼 := {x | x ∈ Ω ∧ ¬ BddAbove (Set.range fun k => u k x)}
  have hSo : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, B, hB⟩
    obtain ⟨R, hR, hRΩ, hH'⟩ := hH x hx
    refine ⟨R / 2, half_pos hR, fun y hy => ⟨hRΩ (ball_subset_closedBall
      (ball_subset_ball (half_le_self hR.le) hy)), ?_⟩⟩
    refine ⟨u 0 y + 2 ^ n * (B - u 0 x), ?_⟩
    rintro _ ⟨m, rfl⟩
    have h1 := (hH' 0 m (Nat.zero_le m) y hy).2
    have h2 : u m x ≤ B := hB ⟨m, rfl⟩
    have : 2 ^ n * (u m x - u 0 x) ≤ 2 ^ n * (B - u 0 x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hTo : IsOpen T := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hx, hxb⟩
    obtain ⟨R, hR, hRΩ, hH'⟩ := hH x hx
    refine ⟨R / 2, half_pos hR, fun y hy => ⟨hRΩ (ball_subset_closedBall
      (ball_subset_ball (half_le_self hR.le) hy)), fun ⟨B, hB⟩ => hxb ?_⟩⟩
    refine ⟨u 0 x + 2 ^ n * (B - u 0 y), ?_⟩
    rintro _ ⟨m, rfl⟩
    have h1 := (hH' 0 m (Nat.zero_le m) y hy).1
    have h2 : u m y ≤ B := hB ⟨m, rfl⟩
    have h3 : u m x - u 0 x ≤ 2 ^ n * (u m y - u 0 y) := by
      have hp : (0 : ℝ) < 2 ^ n := by positivity
      have := mul_le_mul_of_nonneg_left h1 hp.le
      rwa [← mul_assoc, inv_pow, mul_inv_cancel₀ hp.ne', one_mul] at this
    have : 2 ^ n * (u m y - u 0 y) ≤ 2 ^ n * (B - u 0 y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hΩS : Ω ⊆ S := hΩc.subset_left_of_subset_union hSo hTo
    (Set.disjoint_left.2 fun x hxS hxT => hxT.2 hxS.2)
    (fun x hx => by
      by_cases h : BddAbove (Set.range fun k => u k x)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩)
    ⟨x₀, hx₀, hx₀, hbdd⟩
  -- the limit
  set f : 𝔼 → ℝ := fun x => ⨆ k, u k x
  have hlim : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (f x)) := fun x hx =>
    tendsto_atTop_ciSup (hmon x hx) (hΩS hx).2
  have hle : ∀ x ∈ Ω, ∀ k, u k x ≤ f x := fun x hx k => le_ciSup (hΩS hx).2 k
  have hU : TendstoLocallyUniformlyOn u f atTop Ω := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨R, hR, hRΩ, hH'⟩ := hH x hx
    refine ⟨ball x (R / 2), mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (half_pos hR)), ?_⟩
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    filter_upwards [(Metric.tendsto_nhds.1 (hlim x hx)) (ε / 2 ^ n) (by positivity)] with k hk
    intro y hy
    have hyΩ : y ∈ Ω := hRΩ (ball_subset_closedBall (ball_subset_ball (half_le_self hR.le) hy))
    rw [Real.dist_eq, abs_sub_comm] at hk
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hle y hyΩ k))]
    have hfx : f x - u k x < ε / 2 ^ n := by
      rw [abs_of_nonneg (sub_nonneg.2 (hle x hx k))] at hk; exact hk
    have hbound : f y ≤ u k y + 2 ^ n * (f x - u k x) := by
      refine ciSup_le fun m => ?_
      rcases le_total k m with hkm | hmk
      · have h1 := (hH' k m hkm y hy).2
        have : 2 ^ n * (u m x - u k x) ≤ 2 ^ n * (f x - u k x) :=
          mul_le_mul_of_nonneg_left (by linarith [hle x hx m]) hp.le
        linarith
      · have h1 : u m y ≤ u k y := hmon y hyΩ hmk
        have : 0 ≤ 2 ^ n * (f x - u k x) :=
          mul_nonneg hp.le (sub_nonneg.2 (hle x hx k))
        linarith
    have : 2 ^ n * (f x - u k x) < ε := by
      have := mul_lt_mul_of_pos_left hfx hp
      rwa [mul_div_cancel₀ _ hp.ne'] at this
    linarith
  exact ⟨f, harmonicOnNhd_of_tendstoLocallyUniformlyOn hn hΩ
    (Eventually.of_forall hu) hU, hU⟩

end CliffordAnalysis
