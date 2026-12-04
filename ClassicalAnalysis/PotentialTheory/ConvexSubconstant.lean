/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.Subconstant
public import ClassicalAnalysis.Sphere.Polar

/-!
# Convex functions are subconstant; convexity with respect to the affine functions

[BPdom, §3], Clifford-free:

* the maximum of two subconstant functions is subconstant (`IsSubconstantOn.max`);
* **a continuous convex function on a nontrivial real normed space is subconstant** in every
  `ω` (`isSubconstantOn_of_convexOn`): through a point `x` of a compact `K`, a line leaves `K` at
  two points of `∂K` on either side of `x`, and the convex function at `x` is at most its larger
  value there;
* **[BPdom, proof of Proposition 3.8]**: an open convex `Ω` of a finite-dimensional real normed
  space is convex with respect to the absolute values of the affine functions: the hull of a
  compact `K ⊆ Ω` lies in the closed convex hull of `K`, a compact subset of `Ω`
  (`exists_isCompact_familyConvexHull_affine_subset`), by the Hahn–Banach separation;
* as printed, with the *linear* functions the claim fails: in the ball `B(p, |p|/2)`, the hull of
  `{p}` contains the segment `]p/2, p]`, whose closure leaves the ball
  (`not_forall_exists_isCompact_familyConvexHull_linear_subset`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Pointwise

namespace ClassicalAnalysis

/-! ## Maxima and convex functions -/

/-- **The maximum of two subconstant functions is subconstant.** -/
theorem IsSubconstantOn.max {E : Type*} [TopologicalSpace E] {g₁ g₂ : E → EReal} {w : Set E}
    (h₁ : IsSubconstantOn g₁ w) (h₂ : IsSubconstantOn g₂ w) :
    IsSubconstantOn (fun x => max (g₁ x) (g₂ x)) w :=
  ⟨h₁.1.sup h₂.1, fun K hKw hK M hM x hx => max_lt
    (h₁.2 K hKw hK M (fun y hy => (le_max_left _ _).trans_lt (hM y hy)) x hx)
    (h₂.2 K hKw hK M (fun y hy => (le_max_right _ _).trans_lt (hM y hy)) x hx)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a line through a point of a compact set, the extreme parameters give points of the
frontier. -/
theorem exists_frontier_of_line {K : Set E} (hK : IsCompact K) {x v : E} (hx : x ∈ K)
    (hv : v ≠ 0) : ∃ s t : ℝ, s ≤ 0 ∧ 0 ≤ t ∧ x + s • v ∈ frontier K ∧ x + t • v ∈ frontier K := by
  set T := (fun t : ℝ => x + t • v) ⁻¹' K
  have hcont : Continuous fun t : ℝ => x + t • v := by fun_prop
  have hTc : IsCompact T := by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hcont) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := (R + ‖x‖) / ‖v‖)).subset
      fun t ht => ?_
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    have h1 : ‖x + t • v‖ ≤ R := hR _ ht
    have h2 : |t| * ‖v‖ ≤ R + ‖x‖ := by
      have := norm_sub_le (x + t • v) x
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at this
      linarith
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, le_div_iff₀ hv']
    exact h2
  have hT0 : (0 : ℝ) ∈ T := by simp [T, hx]
  have hTne : T.Nonempty := ⟨0, hT0⟩
  have hfr : ∀ t ∈ T, (∀ ε > 0, ∃ t' ∈ Set.Ioo (t - ε) (t + ε), t' ∉ T) →
      x + t • v ∈ frontier K := by
    intro t ht hε
    rw [hK.isClosed.frontier_eq]
    refine ⟨ht, fun hint => ?_⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 isOpen_interior _ hint
    have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
    obtain ⟨t', ht', ht'T⟩ := hε (δ / ‖v‖) (by positivity)
    apply ht'T
    show x + t' • v ∈ K
    refine interior_subset (hball ?_)
    rw [mem_ball, dist_eq_norm, show x + t' • v - (x + t • v) = (t' - t) • v by
      rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs, ← lt_div_iff₀ hv']
    rw [abs_sub_lt_iff]; constructor <;> linarith [ht'.1, ht'.2]
  refine ⟨sInf T, sSup T, csInf_le hTc.bddBelow hT0, le_csSup hTc.bddAbove hT0,
    hfr _ (hTc.sInf_mem hTne) fun ε hε => ⟨sInf T - ε / 2, ⟨by linarith, by linarith⟩,
      fun h => by linarith [csInf_le hTc.bddBelow h]⟩,
    hfr _ (hTc.sSup_mem hTne) fun ε hε => ⟨sSup T + ε / 2, ⟨by linarith, by linarith⟩,
      fun h => by linarith [le_csSup hTc.bddAbove h]⟩⟩

/-- **A continuous convex function is subconstant** in every `ω`, on a nontrivial real normed
space. -/
theorem isSubconstantOn_of_convexOn [Nontrivial E] {g : E → ℝ} (hg : ConvexOn ℝ univ g)
    (hc : Continuous g) (w : Set E) : IsSubconstantOn (fun x => (g x : EReal)) w := by
  refine ⟨(continuous_coe_real_ereal.comp hc).upperSemicontinuous.upperSemicontinuousOn w,
    fun K _ hK M hM x hx => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨s, t, hs, ht, hsK, htK⟩ := exists_frontier_of_line hK hx hv
  have hseg : x ∈ segment ℝ (x + s • v) (x + t • v) := by
    rcases eq_or_lt_of_le hs with rfl | hs'
    · simp [left_mem_segment]
    have hts : 0 < t - s := by linarith
    have e2 : t / (t - s) + -s / (t - s) = 1 := by field_simp; ring
    have e1 : t / (t - s) * s + -s / (t - s) * t = 0 := by field_simp; ring
    refine ⟨t / (t - s), -s / (t - s), div_nonneg ht hts.le, div_nonneg (by linarith) hts.le,
      e2, ?_⟩
    calc (t / (t - s)) • (x + s • v) + (-s / (t - s)) • (x + t • v) =
        (t / (t - s) + -s / (t - s)) • x + (t / (t - s) * s + -s / (t - s) * t) • v := by
          simp only [smul_add, smul_smul, add_smul]; abel
      _ = x := by rw [e1, e2, one_smul, zero_smul, add_zero]
  have hle := hg.le_max_of_mem_segment (mem_univ _) (mem_univ _) hseg
  have h1 := hM _ hsK
  have h2 := hM _ htK
  simp only [EReal.coe_lt_coe_iff] at h1 h2 ⊢
  exact hle.trans_lt (max_lt h1 h2)

/-- Euclidean closed balls are convex. -/
theorem convex_euclideanClosedBall {d : ℕ} (c : EuclideanPoint d) (R : ℝ) :
    Convex ℝ (euclideanClosedBall c R) := by
  have h : euclideanClosedBall c R =
      (euclideanSpaceEquiv d).symm ⁻¹' closedBall ((euclideanSpaceEquiv d).symm c) R := by
    ext x
    simp only [euclideanClosedBall, mem_ofPred_eq, mem_preimage, mem_closedBall, dist_eq_norm,
      ← map_sub, norm_euclideanSpaceEquiv_symm]
  rw [h]
  exact (convex_closedBall _ R).linear_preimage
    (euclideanSpaceEquiv d).symm.toLinearEquiv.toLinearMap

/-! ## The affine and the linear functions -/

/-- The real affine functions `w ↦ φ(w) + c`. -/
def affineFunctions (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (X → ℝ) :=
  {g | ∃ φ : X →L[ℝ] ℝ, ∃ c : ℝ, g = fun w => φ w + c}

/-- The real linear functions `w ↦ φ(w)`. -/
def linearFunctions (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (X → ℝ) :=
  {g | ∃ φ : X →L[ℝ] ℝ, g = fun w => φ w}

/-- **[BPdom, proof of Proposition 3.8], with affine functions**: in a finite-dimensional real
normed space, the hull of a compact `K` in an open convex `Ω` with respect to the absolute values of
the affine functions lies in a compact subset of `Ω`, the closed convex hull of `K`. -/
theorem exists_isCompact_familyConvexHull_affine_subset [FiniteDimensional ℝ E] {Ω K : Set E}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ C, IsCompact C ∧ C ⊆ Ω ∧ familyConvexHull Ω (affineFunctions E) K ⊆ C := by
  set C := closure (convexHull ℝ K)
  have hCc : IsCompact C :=
    (isBounded_convexHull.2 hK.isBounded).isCompact_closure
  obtain ⟨δ, hδ, hδΩ⟩ := hK.exists_thickening_subset_open hΩo hKΩ
  have hCΩ : C ⊆ Ω := by
    refine (closure_subset_thickening hδ _).trans ?_
    rw [← add_ball_zero, ← (convex_ball (0 : E) δ).convexHull_eq, ← convexHull_add, add_ball_zero]
    exact hΩc.convexHull_subset_iff.2 hδΩ
  refine ⟨C, hCc, hCΩ, fun z hz => ?_⟩
  by_contra hzC
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have := hz.2 (fun _ => 1) ⟨0, 1, by simp⟩
    simp at this
  obtain ⟨f, u, hfz, hfC⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ K).closure
    isClosed_closure hzC
  obtain ⟨kM, hkM, hM⟩ := hK.exists_isMaxOn hKne f.continuous.continuousOn
  obtain ⟨km, hkm, hm⟩ := hK.exists_isMinOn hKne f.continuous.continuousOn
  set a : E → ℝ := fun w => (-f) w + (f kM + f km) / 2
  have haK : ∀ k ∈ K, |a k| ≤ (f kM - f km) / 2 := fun k hk => by
    have h1 : f k ≤ f kM := hM hk
    have h2 : f km ≤ f k := hm hk
    simp only [a, neg_apply]
    rw [abs_le]; constructor <;> linarith
  have hkmC : km ∈ C := subset_closure (subset_convexHull ℝ K hkm)
  have haz : (f kM - f km) / 2 < |a z| := by
    have := hfC km hkmC
    simp only [a, neg_apply]
    rw [lt_abs]; left; linarith
  have h := hz.2 a ⟨-f, (f kM + f km) / 2, rfl⟩
  have hB0 : 0 ≤ (f kM - f km) / 2 := (abs_nonneg _).trans (haK km hkm)
  set B : NNReal := ⟨_, hB0⟩
  have hsup : (⨆ q ∈ K, (‖a q‖₊ : ENNReal)) ≤ (B : ENNReal) :=
    iSup₂_le fun q hq => by
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact haK q hq
  have h' := h.trans hsup
  rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs] at h'
  exact absurd h' (not_le.2 haz)

/-- **[BPdom, proof of Proposition 3.8], with linear functions, as printed, fails**: there is an
open ball `Ω` (convex and connected) and a point `K = {p}` whose hull with respect to the absolute
values of the linear functions lies in no compact subset of `Ω`. -/
theorem not_forall_exists_isCompact_familyConvexHull_linear_subset [Nontrivial E] :
    ¬ ∀ Ω : Set E, IsOpen Ω → IsConnected Ω → Convex ℝ Ω → ∀ K ⊆ Ω, IsCompact K →
      ∃ C, IsCompact C ∧ C ⊆ Ω ∧ familyConvexHull Ω (linearFunctions E) K ⊆ C := by
  intro h
  obtain ⟨p, hp⟩ := exists_ne (0 : E)
  have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp
  set Ω := ball p (‖p‖ / 2)
  have hpΩ : p ∈ Ω := mem_ball_self (by positivity)
  obtain ⟨C, hC, hCΩ, hsub⟩ := h Ω isOpen_ball
    ((convex_ball p _).isConnected ⟨p, hpΩ⟩) (convex_ball p _) {p}
    (singleton_subset_iff.2 hpΩ) isCompact_singleton
  have hseg : ∀ t : ℝ, 1 / 2 < t → t ≤ 1 → t • p ∈ C := by
    intro t ht1 ht2
    refine hsub ⟨?_, fun g hg => ?_⟩
    · rw [mem_ball, dist_eq_norm, show t • p - p = (t - 1) • p by rw [sub_smul, one_smul],
        norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      nlinarith
    · obtain ⟨φ, rfl⟩ := hg
      refine le_trans ?_ (le_iSup₂_of_le p rfl le_rfl)
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
      simp only
      rw [map_smul, norm_smul,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact mul_le_of_le_one_left (norm_nonneg _) ht2
  have hlim : Tendsto (fun t : ℝ => t • p) (𝓝[>] (1 / 2)) (𝓝 ((1 / 2 : ℝ) • p)) :=
    ((continuous_id.smul continuous_const).tendsto _).mono_left nhdsWithin_le_nhds
  have hmem : (1 / 2 : ℝ) • p ∈ C := hC.isClosed.mem_of_tendsto hlim (by
    filter_upwards [Ioc_mem_nhdsGT (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    exact hseg t ht.1 ht.2)
  have := hCΩ hmem
  rw [mem_ball, dist_eq_norm, show (1 / 2 : ℝ) • p - p = (-(1 / 2) : ℝ) • p by
    rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, sub_smul, one_smul], norm_smul,
    Real.norm_eq_abs] at this
  norm_num at this
  linarith

/-- `|φ(x) + c|` is convex for `φ` continuous linear. -/
theorem convexOn_abs_clm_add (φ : E →L[ℝ] ℝ) (c : ℝ) : ConvexOn ℝ univ fun x => |φ x + c| := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, map_add, map_smul]
  calc |a * φ x + b * φ y + c| = |a * (φ x + c) + b * (φ y + c)| := by
        congr 1; linear_combination (-c) * hab
    _ ≤ |a * (φ x + c)| + |b * (φ y + c)| := abs_add_le _ _
    _ = a * |φ x + c| + b * |φ y + c| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

end ClassicalAnalysis
