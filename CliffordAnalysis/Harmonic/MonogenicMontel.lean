/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Harmonic.MonogenicSpace
public import Mathlib.Topology.UniformSpace.Ascoli

/-!
# Montel's theorem for monogenic functions

The space `M(Ω)` of monogenic functions on an open `Ω` (`Harmonic/MonogenicSpace.lean`) is
metrizable, and bounded sets in it are relatively compact.

## Main results

* `abs_sub_le_of_harmonicOnNhd` — the gradient estimate as a Lipschitz bound:
  `|u(y) − u(x₀)| ≤ (n M / r) |y − x₀|` on `B(x₀, r)` for `u` harmonic and bounded by `M` on
  `B̄(x₀, 2r)`.
* `isCompact_closure_of_bounded` — **Montel's theorem**, `n ≥ 2`: a set of monogenic functions
  bounded on each compact subset of `Ω` has compact closure in `M(Ω)`. Route: Arzelà–Ascoli
  (`ArzelaAscoli.isCompact_closure_of_isClosedEmbedding`), with equicontinuity from the Lipschitz
  bound on the harmonic coordinates, values in a compact ball, and `M(Ω)` closed.
* `isCountablyGenerated_uniformity_cliffordFunctionsOn`, `metrizableSpace_cliffordFunctionsOn` —
  a compact exhaustion of `Ω` makes the topology countably generated, hence metrizable.
* `exists_tendsto_subseq_of_bounded` — **Montel's theorem for sequences**: a sequence bounded on
  compacts has a subsequence converging uniformly on compacts to a monogenic function.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **A Lipschitz bound from the gradient estimate**: a harmonic `u` on an open `Ω ⊇ B̄(x₀, 2r)`,
bounded there by `M`, has `|u(y) − u(x₀)| ≤ (n M / r) |y − x₀|` on `B(x₀, r)`, `n ≥ 2`. -/
theorem abs_sub_le_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼} (hu : InnerProductSpace.HarmonicOnNhd u Ω)
    {x₀ : 𝔼} {r M : ℝ} (hr : 0 < r) (hB : closedBall x₀ (2 * r) ⊆ Ω)
    (hM : ∀ y ∈ closedBall x₀ (2 * r), |u y| ≤ M) {y : 𝔼} (hy : y ∈ ball x₀ r) :
    |u y - u x₀| ≤ n * M / r * ‖y - x₀‖ := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (mem_closedBall_self (by positivity)))
  have hsub : ∀ z ∈ ball x₀ r, closedBall z r ⊆ closedBall x₀ (2 * r) := fun z hz w hw => by
    rw [mem_closedBall] at hw ⊢
    rw [mem_ball] at hz
    linarith [dist_triangle w z x₀]
  have hdiff : ∀ z ∈ ball x₀ r, DifferentiableAt ℝ u z := fun z hz =>
    (hu z (hB (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz))).1.differentiableAt
      (by norm_num)
  have hbound : ∀ z ∈ ball x₀ r, ‖fderiv ℝ u z‖ ≤ n * M / r := fun z hz => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h := abs_fderiv_apply_le_of_harmonicOnNhd hn hr
      (hu.continuousOn.mono ((hsub z hz).trans hB))
      (hu.mono ((ball_subset_closedBall.trans (hsub z hz)).trans hB))
      (fun w hw => hM w (hsub z hz hw)) v
    rw [Real.norm_eq_abs]
    calc |fderiv ℝ u z v| ≤ n * M * ‖v‖ / r := h
      _ = n * M / r * ‖v‖ := by ring
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_ball x₀ r)
    (mem_ball_self hr) hy
  rwa [Real.norm_eq_abs] at h

/-- The coordinates of a monogenic function on `Ω`, read on `Ω`, are harmonic there. -/
theorem harmonicOnNhd_cliffordExtension {Ω : Set 𝔼} (hΩ : IsOpen Ω) {G : CliffordFunctionsOn Ω}
    (hG : G ∈ monogenicFunctions Ω) (s : Finset (Fin n)) :
    InnerProductSpace.HarmonicOnNhd
      (fun z => cliffordCoordinatesL2 (cliffordExtension (UniformOnFun.toFun _ G)) z s) Ω := by
  have hΩ' : IsOpen ((euclideanSpaceEquiv n).symm ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv n).symm.continuous
  have hpre : euclideanSpaceEquiv n ⁻¹' ((euclideanSpaceEquiv n).symm ⁻¹' Ω) = Ω := by
    ext y; simp
  have h := (hG.1.harmonicOnNhd hΩ' hG.2).comp_CLM
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s)
  rw [hpre] at h
  exact h

/-- **Montel's theorem for monogenic functions**, `n ≥ 2`: a set of monogenic functions on an
open `Ω`, bounded on each compact subset of `Ω`, has compact closure in the space of monogenic
functions — every net, and every sequence, in it has a subnet converging uniformly on compact
subsets to a monogenic function. By Arzelà–Ascoli: the gradient estimate makes the set
equicontinuous (`abs_sub_le_of_harmonicOnNhd`), the values lie in a compact ball, and the monogenic
functions are closed (`isClosed_monogenicFunctions`). -/
theorem isCompact_closure_of_bounded (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    {S : Set (monogenicFunctions Ω)}
    (hS : ∀ K ∈ compactSubsets Ω, ∃ M, ∀ G ∈ S, ∀ x ∈ K,
      ‖UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) x‖ ≤ M) :
    IsCompact (closure S) := by
  have hcl := isClosed_monogenicFunctions hn hΩ
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (𝔖 := compactSubsets Ω)
    (F := fun G : monogenicFunctions Ω => UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω))
    (fun K hK => hK) ?_ ?_ ?_
  · have h : (UniformOnFun.ofFun (compactSubsets Ω) ∘
        fun G : monogenicFunctions Ω => UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω)) =
        Subtype.val := by
      funext G; rfl
    rw [h]
    exact hcl.isClosedEmbedding_subtypeVal
  · intro K hK x₀ hx₀ U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
    obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hΩ x₀.1 x₀.2
    set r := δ₀ / 4
    have hr : 0 < r := by positivity
    have hB : closedBall x₀.1 (2 * r) ⊆ Ω :=
      (closedBall_subset_ball (by simp only [r]; linarith)).trans hball
    have hK₂ : IsCompact ((Subtype.val : Ω → 𝔼) ⁻¹' closedBall x₀.1 (2 * r)) := by
      rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset (by simpa using hB)]
      exact isCompact_closedBall _ _
    obtain ⟨M₀, hM₀⟩ := hS _ hK₂
    set M := max M₀ 0
    set L : ℝ := n * M / r
    have hL : 0 ≤ L := by positivity
    set δ := min r (ε / (L + 1))
    have hδ : 0 < δ := lt_min hr (by positivity)
    have hev : ∀ᶠ y in 𝓝[K] x₀, dist y x₀ < δ := nhdsWithin_le_nhds (ball_mem_nhds x₀ hδ)
    filter_upwards [hev] with y hy
    rintro ⟨G, hG⟩
    apply hεU
    have hyr : y.1 ∈ ball x₀.1 r := by
      rw [mem_ball]; exact lt_of_lt_of_le hy (min_le_left _ _)
    have hcoord : ∀ s', |UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) x₀ s' -
        UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) y s'| ≤ L * dist y x₀ := fun s' => by
      have hu := harmonicOnNhd_cliffordExtension hΩ G.2 s'
      have hbd : ∀ z ∈ closedBall x₀.1 (2 * r),
          |cliffordCoordinatesL2 (cliffordExtension (UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω))) z s'| ≤ M :=
        fun z hz => by
          rw [cliffordCoordinatesL2_cliffordExtension _ (hB hz)]
          exact ((norm_le_pi_norm _ s').trans (hM₀ G hG ⟨z, hB hz⟩ hz)).trans (le_max_left _ _)
      have h := abs_sub_le_of_harmonicOnNhd hn hu hr hB hbd hyr
      rw [cliffordCoordinatesL2_cliffordExtension _ y.2, cliffordCoordinatesL2_cliffordExtension _ x₀.2,
        abs_sub_comm] at h
      calc _ ≤ n * M / r * ‖y.1 - x₀.1‖ := h
        _ = L * dist y x₀ := by rw [← dist_eq_norm]; rfl
    have hdist : dist (UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) x₀)
        (UniformOnFun.toFun _ (G : CliffordFunctionsOn Ω) y) ≤ L * dist y x₀ :=
      (dist_pi_le_iff (by positivity)).2 fun s' => by rw [Real.dist_eq]; exact hcoord s'
    have hlt : dist y x₀ < ε / (L + 1) := lt_of_lt_of_le hy (min_le_right _ _)
    calc _ ≤ L * dist y x₀ := hdist
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hlt.le hL
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
  · intro K hK x hx
    obtain ⟨M, hM⟩ := hS K hK
    exact ⟨closedBall 0 M, isCompact_closedBall _ _, fun G hG => by
      rw [mem_closedBall, dist_zero_right]; exact hM G hG x hx⟩

/-- **The topology on the functions on an open `Ω` is countably generated**: a compact exhaustion
of `Ω` is cofinal among its compact subsets, so the space is first countable. -/
theorem isCountablyGenerated_uniformity_cliffordFunctionsOn {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    (uniformity (CliffordFunctionsOn Ω)).IsCountablyGenerated := by
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  set K := CompactExhaustion.choice Ω
  exact UniformOnFun.isCountablyGenerated_uniformity (compactSubsets Ω) (t := fun m => K m)
    (fun m => K.isCompact m) K.subset (fun L hL => K.exists_superset_of_isCompact hL)

/-- **The space is metrizable**: countably generated and Hausdorff. -/
theorem metrizableSpace_cliffordFunctionsOn {Ω : Set 𝔼} (hΩ : IsOpen Ω) :
    TopologicalSpace.MetrizableSpace (CliffordFunctionsOn Ω) := by
  have := isCountablyGenerated_uniformity_cliffordFunctionsOn hΩ
  exact UniformSpace.metrizableSpace

/-- **Montel's theorem, for sequences**, `n ≥ 2`: a sequence of monogenic functions on an open `Ω`,
bounded on each compact subset of `Ω`, has a subsequence converging uniformly on compact subsets
of `Ω` to a monogenic function. -/
theorem exists_tendsto_subseq_of_bounded (hn : 2 ≤ n) {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (F : ℕ → monogenicFunctions Ω)
    (hF : ∀ K ∈ compactSubsets Ω, ∃ M, ∀ k, ∀ x ∈ K,
      ‖UniformOnFun.toFun _ (F k : CliffordFunctionsOn Ω) x‖ ≤ M) :
    ∃ G : monogenicFunctions Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 G) := by
  have := isCountablyGenerated_uniformity_cliffordFunctionsOn hΩ
  have : FirstCountableTopology (CliffordFunctionsOn Ω) := UniformSpace.firstCountableTopology _
  have hc := isCompact_closure_of_bounded hn hΩ (S := Set.range F) fun K hK => by
    obtain ⟨M, hM⟩ := hF K hK
    exact ⟨M, by rintro _ ⟨k, rfl⟩ x hx; exact hM k x hx⟩
  obtain ⟨G, -, φ, hφ, h⟩ := hc.tendsto_subseq fun k => subset_closure ⟨k, rfl⟩
  exact ⟨G, φ, hφ, h⟩

end CliffordAnalysis
