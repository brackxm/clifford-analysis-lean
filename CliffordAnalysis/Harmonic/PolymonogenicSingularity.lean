/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PolymonogenicRegularity
public import CliffordAnalysis.Harmonic.MonogenicSingularity

/-!
# Removable singularities of `(k)`-monogenic functions

[Bra76b, Theorem 6.1, p. 146], `n ≥ 2`: a smooth `f` with `Dᵏ f = 0` on `Ω ∖ {0}`, `Ω` open and
containing `0`, whose `Dʲ f`, `j < k`, are bounded on a punctured neighbourhood of `0`, agrees off
`0` with a smooth function `h` on `Ω` with `Dᵏ h = 0` there
(`exists_smoothDirac_iterate_extension_of_bounded`).

## The argument

By induction on `k`, downwards through `Dʲ f`. For `k + 1`, the theorem for `k` applied to `D f`
gives `G` smooth on `Ω` with `G = D f` off `0` and `Dᵏ G = 0`. Near `0`, `D u = G` for a smooth `u`
(`exists_smoothDirac_eqOn_ball`: `G` cut off by a bump, and `D` onto on the whole space,
`exists_smoothDirac_eq_of_cliffordSmoothOn`). Then `f − u` is monogenic and bounded on a punctured
ball, so its singularity is removable (`exists_update_smoothDirac_eqOn_zero_of_bounded`), and
`h = f` corrected at `0` has `D h = G` on `Ω`, so `D^{k+1} h = Dᵏ G = 0`. The source argues through
the Laurent coefficients of `f`, which tend to `0` with the radius.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {Ω : Set (EuclideanPoint n)}

/-- **`D u = G` near a point**, `n ≥ 2`: for `G` smooth on `Ω` open and `x ∈ Ω`, there are a ball
`B(x, r) ⊆ Ω` and `u` smooth on `ℝⁿ` with `D u = G` on it. -/
theorem exists_smoothDirac_eqOn_ball (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    {G : EuclideanPoint n → EuclideanCliffordAlgebra n} (hG : CliffordSmoothOn G Ω)
    {x : EuclideanPoint n} (hx : x ∈ Ω) :
    ∃ r > 0, Metric.ball x r ⊆ Ω ∧ ∃ u : EuclideanPoint n → EuclideanCliffordAlgebra n,
      CliffordSmoothOn u univ ∧ ∀ y ∈ Metric.ball x r, smoothDirac u y = G y := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  let b : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsupp : tsupport b ⊆ Ω := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp [b]; linarith)).trans hball
  have hbG : CliffordSmoothOn (fun y => b y • G y) univ := by
    have hc : cliffordCoordinates (fun y => b y • G y) =
        fun y => b y • cliffordCoordinates G y := by
      funext y; simp [cliffordCoordinates_apply, map_smul]
    rw [cliffordSmoothOn_iff, hc, contDiffOn_univ, contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ω
    · exact b.contDiff.contDiffAt.smul ((cliffordSmoothOn_iff.1 hG).contDiffAt (hΩ.mem_nhds hy))
    · have hy' : y ∉ tsupport b := fun h => hy (hsupp h)
      refine (contDiffAt_const (c := (0 : EuclideanCliffordCoordinates (m + 1)))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy'] with z hz
      simp [hz]
  obtain ⟨u, hu, hDu⟩ := exists_smoothDirac_eq_of_cliffordSmoothOn hn hbG
  refine ⟨ε / 4, by positivity, (Metric.ball_subset_ball (by linarith)).trans hball, u, hu,
    fun y hy => ?_⟩
  rw [hDu, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]

/-- **The removable singularity theorem for `Dᵏ`** [Bra76b, Theorem 6.1, p. 146], `n ≥ 2`: for `f`
smooth with `Dᵏ f = 0` on `Ω ∖ {0}`, `Ω` open and containing `0`, and the coordinates of `Dʲ f`,
`j < k`, bounded by `Mⱼ` on the punctured ball `0 < |x| < R`, there is `h` smooth on `Ω` with
`Dᵏ h = 0` there and `h = f` on `Ω ∖ {0}`. -/
theorem exists_smoothDirac_iterate_extension_of_bounded (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanPoint n) ∈ Ω) (k : ℕ) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f (Ω \ {0})) (hD : ∀ y ∈ Ω \ {0}, (smoothDirac^[k] f) y = 0)
    {R : ℝ} (hR : 0 < R) {M : ℕ → ℝ}
    (hbd : ∀ j < k, ∀ x, x ≠ 0 → euclideanNorm x < R →
      ‖cliffordCoordinates (smoothDirac^[j] f) x‖ ≤ M j) :
    ∃ h : EuclideanPoint n → EuclideanCliffordAlgebra n, CliffordSmoothOn h Ω ∧
      EqOn h f (Ω \ {0}) ∧ ∀ y ∈ Ω, (smoothDirac^[k] h) y = 0 := by
  have hΩ0 : IsOpen (Ω \ {0}) := hΩ.sdiff isClosed_singleton
  induction k generalizing f M with
  | zero =>
    refine ⟨0, ?_, fun y hy => (hD y hy).symm, fun y _ => rfl⟩
    rw [cliffordSmoothOn_iff]
    exact (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates n))).congr fun y _ => by
      simp [cliffordCoordinates_apply]
  | succ k ih =>
    -- the theorem for `D f`
    obtain ⟨G, hG, hGf, hGD⟩ := ih (f := smoothDirac f) (M := fun j => M (j + 1))
      (hf.smoothDirac hΩ0) (fun y hy => by rw [← Function.iterate_succ_apply]; exact hD y hy)
      (fun j hj x hx hxR => by
        rw [← Function.iterate_succ_apply]; exact hbd (j + 1) (by omega) x hx hxR)
    -- `D u = G` near `0`
    obtain ⟨r, hr, hrΩ, u, hu, hDu⟩ := exists_smoothDirac_eqOn_ball hn hΩ hG h0
    set B := Metric.ball (0 : EuclideanPoint n) r
    have hBo : IsOpen B := Metric.isOpen_ball
    have hB0 : B \ {0} ⊆ Ω \ {0} := sdiff_subset_sdiff_left hrΩ
    set w : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y => f y + -u y
    have hcw : cliffordCoordinates w = fun y => cliffordCoordinates f y + -cliffordCoordinates u y := by
      funext y; simp [w, cliffordCoordinates_apply]
    have hws : CliffordSmoothOn w (B \ {0}) := by
      rw [cliffordSmoothOn_iff, hcw]
      exact (show ContDiffOn ℝ ∞ (cliffordCoordinates f) _ from hf.mono hB0).add
        (show ContDiffOn ℝ ∞ (cliffordCoordinates u) _ from hu.mono (subset_univ _)).neg
    have hdu : ∀ y, DifferentiableAt ℝ (cliffordCoordinates u) y := fun y =>
      (hu.cliffordContDiffOn 1).differentiableAt isOpen_univ (mem_univ y)
    have hdf : ∀ y ∈ Ω \ {0}, DifferentiableAt ℝ (cliffordCoordinates f) y := fun y hy =>
      (hf.cliffordContDiffOn 1).differentiableAt hΩ0 hy
    have hdnu : ∀ y, DifferentiableAt ℝ (cliffordCoordinates fun z => -u z) y := fun y => by
      rw [show cliffordCoordinates (fun z => -u z) = -cliffordCoordinates u by
        funext z; simp [cliffordCoordinates_apply]]
      exact (hdu y).neg
    have hDw : EqOn (smoothDirac w) 0 (B \ {0}) := fun y hy => by
      rw [smoothDirac_add_apply (hdf y (hB0 hy)) (hdnu y), smoothDirac_neg_apply (hdu y),
        hDu y hy.1, ← hGf (hB0 hy), add_neg_cancel]
      rfl
    -- `w` is bounded near `0`
    obtain ⟨C, hC⟩ := (isCompact_euclideanClosedBall (0 : EuclideanPoint n) R).exists_bound_of_continuousOn
      (hu.continuousOn.mono (subset_univ _))
    have hbw : ∀ x, x ≠ 0 → euclideanNorm x < R → ‖cliffordCoordinates w x‖ ≤ M 0 + C := by
      intro x hx hxR
      rw [hcw]
      refine (norm_add_le _ _).trans (add_le_add (hbd 0 (by omega) x hx hxR) ?_)
      rw [norm_neg]
      exact hC x (show euclideanNorm (x - 0) ≤ R by rw [sub_zero]; exact hxR.le)
    obtain ⟨a, ha, haD⟩ := exists_update_smoothDirac_eqOn_zero_of_bounded hn hBo
      (Metric.mem_ball_self hr) (hws.cliffordContDiffOn 2) hDw hR hbw
    have hWs : CliffordSmoothOn (Function.update w 0 a) B :=
      cliffordSmoothOn_of_smoothDirac_eqOn_zero hn hBo (ha.of_le (by norm_num)) haD
    -- the extension
    set h := Function.update f 0 (a + u 0)
    have hhB : EqOn h (fun y => Function.update w 0 a y + u y) B := fun y _ => by
      by_cases hy : y = 0
      · subst hy; simp [h]
      · simp [h, Function.update_of_ne hy, w]
    have hhf : EqOn h f (Ω \ {0}) := fun y hy => Function.update_of_ne hy.2 _ _
    have hsumB : CliffordSmoothOn (fun y => Function.update w 0 a y + u y) B :=
      hWs.add (hu.mono (subset_univ _))
    have hhs : CliffordSmoothOn h Ω := by
      rw [cliffordSmoothOn_iff]
      refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
      by_cases hy0 : y = 0
      · refine ⟨B, hBo, by rw [hy0]; exact Metric.mem_ball_self hr, ?_⟩
        refine ((cliffordSmoothOn_iff.1 hsumB).congr fun z hz => ?_).mono inter_subset_right
        rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hhB hz]
      · refine ⟨Ω \ {0}, hΩ0, ⟨hy, hy0⟩, ?_⟩
        refine ((cliffordSmoothOn_iff.1 hf).congr fun z hz => ?_).mono inter_subset_right
        rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hhf hz]
    have hDh : EqOn (smoothDirac h) G Ω := fun y hy => by
      by_cases hy0 : y = 0
      · subst hy0
        rw [smoothDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          (hBo.mem_nhds (Metric.mem_ball_self hr)) hhB)]
        have hdW : DifferentiableAt ℝ (cliffordCoordinates (Function.update w 0 a)) 0 :=
          (hWs.cliffordContDiffOn 1).differentiableAt hBo (Metric.mem_ball_self hr)
        rw [smoothDirac_add_apply hdW (hdu 0), haD (Metric.mem_ball_self hr),
          hDu 0 (Metric.mem_ball_self hr), Pi.zero_apply, zero_add]
      · rw [smoothDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
          (hΩ0.mem_nhds ⟨hy, hy0⟩) hhf), hGf ⟨hy, hy0⟩]
    refine ⟨h, hhs, hhf, fun y hy => ?_⟩
    rw [Function.iterate_succ_apply, smoothDirac_iterate_eqOn hΩ hDh k hy]
    exact hGD y hy

end CliffordAnalysis
