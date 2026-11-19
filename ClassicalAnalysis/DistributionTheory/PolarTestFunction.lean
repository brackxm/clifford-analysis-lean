/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.ScalingDerivativeBound
public import ClassicalAnalysis.Calculus.TaylorRemainderSmooth
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Test functions from their polar form (after Helgason)

Clifford-free: on a finite-dimensional real inner product space `E`, let `ψ(r, ω)` be smooth on
`ℝ × E`, vanish for `|r|` large on the unit sphere, be even, `ψ(−r, −ω) = ψ(r, ω)`, and have
`∂_rⁿψ(0, ω) = Qₙ(ω)` on the sphere with `Qₙ` smooth and homogeneous of degree `n`. Then
`x ↦ ψ(|x|, x/|x|)` is a smooth compactly supported function `φ` with `φ(rω) = ψ(r, ω)`
(`exists_contDiff_hasCompactSupport_smul_eq`). This is the direction from `V` to `D(ℝ^m)` of
[Bra19, Lemma 1], which the preprint takes from Helgason.

## The argument

Off `0`, `φ = ψ(|x|, x/|x|)` is smooth. Near `0`, for every `N`, Taylor's formula in `r` with a
smooth remainder (`exists_contDiff_taylor_remainder`) and the homogeneity of the `Qₖ` give
`φ − ∑_{k<N} Qₖ/k! = g` with `g(sz) = s^N ‖z‖^N R(s‖z‖, z/‖z‖)`. So `‖Dʲg(x)‖ ≤ M‖x‖^{N−j}`
(`exists_norm_iteratedFDeriv_le_of_smul_eq`), these tend to `0` for `j < N`, and `g` is `C^{N−1}` by
the removable singularity (`contDiff_of_tendsto_iteratedFDeriv`). So `φ` is `C^{N−1}` for every
`N`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped Classical in
/-- The polar recombination `x ↦ ψ(|x|, x/|x|)`, with the value `c` at `0`. -/
def polarRecombine (ψ : ℝ × E → ℝ) (c : ℝ) (x : E) : ℝ :=
  if x = 0 then c else ψ (‖x‖, ‖x‖⁻¹ • x)

theorem polarRecombine_smul (ψ : ℝ × E → ℝ) (c : ℝ) {s : ℝ} (hs : 0 < s) {z : E} (hz : z ≠ 0) :
    polarRecombine ψ c (s • z) = ψ (s * ‖z‖, ‖z‖⁻¹ • z) := by
  have hsz : s • z ≠ 0 := smul_ne_zero hs.ne' hz
  have hn : ‖s • z‖ = s * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  simp only [polarRecombine, hsz, ↓reduceIte]
  rw [hn, smul_smul]
  congr 3
  field_simp

/-- `ψ(|x|, x/|x|)` is smooth off `0`. -/
theorem contDiffOn_polarRecombine {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : ℝ) :
    ContDiffOn ℝ ∞ (polarRecombine ψ c) {0}ᶜ := by
  have h : ContDiffOn ℝ ∞ (fun x : E => ψ (‖x‖, ‖x‖⁻¹ • x)) {0}ᶜ := fun x hx => by
    have hx' : x ≠ 0 := hx
    have hn : ContDiffAt ℝ ∞ (fun x : E => ‖x‖) x := contDiffAt_norm ℝ hx'
    exact (hψ.contDiffAt.comp x
      (hn.prodMk ((hn.inv (norm_ne_zero_iff.mpr hx')).smul contDiffAt_id))).contDiffWithinAt
  refine h.congr fun x hx => ?_
  have hx' : x ≠ 0 := hx
  simp only [polarRecombine, hx', ↓reduceIte]

variable [FiniteDimensional ℝ E]

/-- **Test functions from their polar form** (after Helgason; [Bra19, Lemma 1], the direction from
`V` to `D(ℝ^m)`): `ψ(r, ω)` smooth on `ℝ × E`, vanishing for large `|r|` on the unit sphere, even,
with `∂_rⁿψ(0, ω) = Qₙ(ω)` on the sphere for smooth `Qₙ` homogeneous of degree `n`, is
`ψ(r, ω) = φ(rω)` for a smooth compactly supported `φ`. -/
theorem exists_contDiff_hasCompactSupport_smul_eq {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : ∃ R : ℝ, ∀ (r : ℝ) (w : E), ‖w‖ = 1 → R < |r| → ψ (r, w) = 0)
    (heven : ∀ (r : ℝ) (w : E), ‖w‖ = 1 → ψ (-r, -w) = ψ (r, w))
    (hQ : ∀ n : ℕ, ∃ Q : E → ℝ, ContDiff ℝ ∞ Q ∧ (∀ (c : ℝ) (v : E), Q (c • v) = c ^ n * Q v) ∧
      ∀ w : E, ‖w‖ = 1 → iteratedDeriv n (fun r => ψ (r, w)) 0 = Q w) :
    ∃ φ : E → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∀ (r : ℝ) (w : E), ‖w‖ = 1 → φ (r • w) = ψ (r, w) := by
  choose Q hQs hQh hQd using hQ
  have hQ0 : ∀ k, 1 ≤ k → Q k 0 = 0 := fun k hk => by
    have := hQh k 0 0
    rw [zero_smul, zero_pow (by omega), zero_mul] at this
    exact this
  have hQc : ∀ v : E, Q 0 v = Q 0 0 := fun v => by
    have := hQh 0 0 v
    rwa [zero_smul, pow_zero, one_mul, eq_comm] at this
  set φ := polarRecombine ψ (Q 0 0) with hφ
  have hφs := contDiffOn_polarRecombine hψ (Q 0 0)
  refine ⟨φ, ?_, ?_, fun r w hw => ?_⟩
  · -- smoothness: `C^n` for every `n`
    refine contDiff_infty.2 fun n => ?_
    set N := n + 1 with hN
    obtain ⟨R, hRs, hRt⟩ := exists_contDiff_taylor_remainder hψ N
    set P : E → ℝ := fun x => ∑ k ∈ Finset.range N, Q k x / (k.factorial : ℝ) with hP
    have hPs : ContDiff ℝ ∞ P :=
      ContDiff.sum fun k _ => (hQs k).div_const _
    set g : E → ℝ := fun x => φ x - P x with hg
    have hgs : ContDiffOn ℝ ∞ g {0}ᶜ := hφs.sub hPs.contDiffOn
    set H : ℝ × E → ℝ := fun q => ‖q.2‖ ^ N * R (q.1 * ‖q.2‖, ‖q.2‖⁻¹ • q.2) with hH
    have hHs : ContDiffOn ℝ ∞ H (univ ×ˢ {z | z ≠ 0}) := fun q hq => by
      have hq2 : q.2 ≠ 0 := hq.2
      have hn : ContDiffAt ℝ ∞ (fun q : ℝ × E => ‖q.2‖) q :=
        (contDiffAt_norm ℝ hq2).comp q contDiffAt_snd
      exact ((hn.pow N).mul (hRs.contDiffAt.comp q ((contDiffAt_fst.mul hn).prodMk
        ((hn.inv (norm_ne_zero_iff.mpr hq2)).smul contDiffAt_snd)))).contDiffWithinAt
    have hscale : ∀ s : ℝ, 0 < s → ∀ z : E, z ≠ 0 → g (s • z) = s ^ N • H (s, z) := by
      intro s hs z hz
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have hw1 : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz']
      have hrw : (s * ‖z‖) • (‖z‖⁻¹ • z) = s • z := by
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hz', mul_one]
      simp only [hg, hφ, hP, hH, polarRecombine_smul ψ _ hs hz, smul_eq_mul]
      rw [hRt (s * ‖z‖) (‖z‖⁻¹ • z)]
      have hterm : ∀ k ∈ Finset.range N, (s * ‖z‖) ^ k / (k.factorial : ℝ) *
          iteratedDeriv k (fun r => ψ (r, ‖z‖⁻¹ • z)) 0 = Q k (s • z) / (k.factorial : ℝ) :=
        fun k _ => by
          rw [hQd k _ hw1, ← hrw, hQh k (s * ‖z‖) (‖z‖⁻¹ • z)]
          ring
      rw [Finset.sum_congr rfl hterm, mul_pow]
      ring
    have hbound := fun j (hj : j ≤ N) =>
      exists_norm_iteratedFDeriv_le_of_smul_eq hHs hgs hscale j hj
    -- the derivatives of `g` tend to `0` at `0`
    have htend : ∀ j, j < N → Tendsto (fun x => ‖iteratedFDeriv ℝ j g x‖) (𝓝[≠] 0) (𝓝 0) := by
      intro j hj
      obtain ⟨M, hM⟩ := hbound j hj.le
      have hlim : Tendsto (fun x : E => M * ‖x‖ ^ (N - j)) (𝓝[≠] 0) (𝓝 0) := by
        have hc : Continuous fun x : E => M * ‖x‖ ^ (N - j) := by fun_prop
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa [zero_pow (show N - j ≠ 0 by omega)] using this
      have hball : ∀ᶠ x in 𝓝[≠] (0 : E), ‖iteratedFDeriv ℝ j g x‖ ≤ M * ‖x‖ ^ (N - j) := by
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : E) zero_lt_one)] with x hx hx1
        exact hM x hx (by simpa using hx1)
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hball hlim
    have hg0 : g 0 = 0 := by
      simp only [hg, hφ, hP, polarRecombine, ↓reduceIte]
      rw [Finset.sum_eq_single 0 (fun k _ hk => by rw [hQ0 k (by omega), zero_div])
        (by simp [hN])]
      simp
    have hgc : ContinuousAt g 0 := by
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hg0, tendsto_zero_iff_norm_tendsto_zero]
      simpa only [norm_iteratedFDeriv_zero] using htend 0 (by omega)
    have hgn := contDiff_of_tendsto_iteratedFDeriv n hgs hgc fun j hj1 hjn => htend j (by omega)
    have hφe : φ = fun x => P x + g x := funext fun x => by simp [hg]
    rw [hφe]
    exact (hPs.of_le (by exact_mod_cast le_top)).add hgn
  · -- compact support
    obtain ⟨R₀, hR₀⟩ := hsupp
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (max R₀ 0)) fun x hx => ?_
    have hx' : max R₀ 0 < ‖x‖ := by simpa using hx
    have hx0 : x ≠ 0 := fun h => by simp [h] at hx'
    have hn0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    simp only [hφ, polarRecombine, hx0, ↓reduceIte]
    refine hR₀ _ _ ?_ ?_
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn0]
    · rw [abs_of_nonneg (norm_nonneg _)]
      exact lt_of_le_of_lt (le_max_left _ _) hx'
  · -- `φ(rω) = ψ(r, ω)`
    have hw0 : w ≠ 0 := fun h => by simp [h] at hw
    rcases lt_trichotomy r 0 with hr | rfl | hr
    · have h := polarRecombine_smul ψ (Q 0 0) (s := -r) (by linarith) (z := -w) (neg_ne_zero.mpr hw0)
      rw [neg_smul_neg, norm_neg, hw, mul_one, inv_one, one_smul] at h
      rw [hφ, h, heven r w hw]
    · rw [zero_smul, hφ]
      simp only [polarRecombine, ↓reduceIte]
      rw [← hQc w, ← hQd 0 w hw]
      simp
    · have h := polarRecombine_smul ψ (Q 0 0) hr hw0
      rw [hw, mul_one, inv_one, one_smul] at h
      rw [hφ, h]

end ClassicalAnalysis
