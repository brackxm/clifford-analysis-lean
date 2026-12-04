/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularMetricConvexity
public import ClassicalAnalysis.PotentialTheory.ConvexSubconstant

/-!
# Plurisubconstant domains

[BPdom, §3], for `Ω ⊆ ℝ^{n+1} × ℝ^{n+1}`:

* **[BPdom, Proposition 3.8]**: a geometrically convex domain is `PSC⁺(Ω)`-convex
  (`isCKPSCConvex_of_convex`): for `f` affine, `|f|` is convex, hence subconstant, in each variable
  (`ClassicalAnalysis/PotentialTheory/ConvexSubconstant.lean`), so `K̂(PSC⁺(Ω))` lies in the hull
  with respect to the affine functions, a compact subset of `Ω`;
* **[BPdom, Definition 3.11]**: `Ω` is plurisubconstant if `δ_Ω(x, y)⁻¹` is plurisubconstant in
  `Ω` (`IsCKPlurisubconstantDomain`, `δ_Ω⁻¹ = 0` where `δ_Ω = +∞`);
* **[BPdom, Theorem 3.12]**: a domain with the weak continuity principle is plurisubconstant
  (`IsCKWeakContinuityPrinciple.isCKPlurisubconstantDomain`). The paper sketches the key step,
  `inf_Λ δ_Ω(x*, ·) ≥ inf_{∂Λ} δ_Ω(x*, ·) = ρ`; here: for `y` in the interior of the compact `K`,
  `A` the component of `int K` through `y` (open, connected, `∂A ⊆ ∂K`), the parameters
  `(u, w)` with `|u − x*|, |w| ≤ ρ' < ρ` for which `{u} × (Ā + w) ⊆ Ω` form an open set
  (`Ā + w` is compact), and a relatively closed one in the convex parameter ball: along a sequence
  of them the slices `{u} × (A + w)` are subdomains whose boundaries `{u} × (∂A + w)` stay in the
  compact `{|u − x*|, |w| ≤ ρ''} × ∂K ⊆ Ω`, so the weak continuity principle keeps them in a
  compact subset of `Ω` (`forall_biBall_subset_of_frontier`). So all parameters qualify:
  `B(x*, ρ) × B(y, ρ) ⊆ Ω`;
* **[BPdom, Theorem 3.13]**: a plurisubconstant domain has a positive continuous plurisubconstant
  exhaustion function, `max (δ_Ω⁻¹, ∑ |ξᵢ|₀² + ∑ |ηⱼ|₀²)` (`exists_isCKPSCExhaustion`);
* **[BPdom, Theorem 3.15]**: the four conditions are equivalent, and a domain of biregularity has
  them all (`isCKPlurisubconstantDomain_tfae`), through Theorems 2.9, 2.11, 2.14, 3.7, 3.10, 3.12,
  3.13 and 3.14.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## Proposition 3.8 -/

/-- `|f| ∈ PSC⁺(Ω)` for `f` real affine. -/
theorem abs_mem_ckPositivePlurisubconstant
    (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (φ : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) →L[ℝ] ℝ) (c : ℝ) :
    (fun z => |φ z + c|) ∈ ckPositivePlurisubconstant Ω := by
  refine ⟨fun _ _ => abs_nonneg _, ?_, fun y => ?_, fun x => ?_⟩
  · exact (continuous_coe_real_ereal.comp (by fun_prop)).upperSemicontinuous.upperSemicontinuousOn _
  · have h := isSubconstantOn_of_convexOn
      (convexOn_abs_clm_add (φ.comp (ContinuousLinearMap.inl ℝ _ _)) (φ (0, y) + c))
      (by fun_prop) {x | (x, y) ∈ Ω}
    convert h using 1
    funext x
    have : ((x, y) : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) = (x, 0) + (0, y) := by simp
    simp only [this, map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ← add_assoc]
  · have h := isSubconstantOn_of_convexOn
      (convexOn_abs_clm_add (φ.comp (ContinuousLinearMap.inr ℝ _ _)) (φ (x, 0) + c))
      (by fun_prop) {y | (x, y) ∈ Ω}
    convert h using 1
    funext y
    have : ((x, y) : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) = (x, 0) + (0, y) := by simp
    simp only [this, map_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    congr 2
    ring

/-- **[BPdom, Proposition 3.8], p. 10**: a geometrically convex domain is `PSC⁺(Ω)`-convex. -/
theorem isCKPSCConvex_of_convex {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩo : IsOpen Ω) (hΩc : Convex ℝ Ω) : IsCKPSCConvex Ω := by
  intro K hKΩ hK
  obtain ⟨C, hC, hCΩ, hsub⟩ := exists_isCompact_familyConvexHull_affine_subset hΩo hΩc hK hKΩ
  refine ⟨C, hC, hCΩ, fun z hz => hsub ⟨hz.1, fun g hg => ?_⟩⟩
  obtain ⟨φ, c, rfl⟩ := hg
  have h := hz.2 _ (abs_mem_ckPositivePlurisubconstant Ω φ c)
  have e : ∀ r : ℝ, ‖|r|‖₊ = ‖r‖₊ := fun r => by ext; simp
  simpa only [e] using h

/-! ## Definition 3.11 -/

/-- `δ_Ω(z)⁻¹`, real valued, `0` where `δ_Ω = +∞`. -/
def ckBiBallDistInv (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) : ℝ :=
  ((biBallDist Ω z)⁻¹).toReal

/-- **A plurisubconstant domain** [BPdom, Definition 3.11, p. 11]: `(δ_Ω(x, y))⁻¹` is
plurisubconstant in `Ω`. -/
def IsCKPlurisubconstantDomain (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    Prop :=
  IsPlurisubconstantOn (fun z => (ckBiBallDistInv Ω z : EReal)) Ω

theorem ckBiBallDistInv_nonneg (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) : 0 ≤ ckBiBallDistInv Ω z :=
  ENNReal.toReal_nonneg

theorem continuousOn_ckBiBallDistInv {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) : ContinuousOn (ckBiBallDistInv Ω) Ω := fun z hz => by
  have h1 : Continuous fun w => (biBallDist Ω w)⁻¹ :=
    (continuous_inv : Continuous fun a : ENNReal => a⁻¹).comp (continuous_biBallDist Ω)
  exact ((ENNReal.continuousAt_toReal (ENNReal.inv_ne_top.2 (biBallDist_pos hΩ hz).ne')).comp
    (f := fun w => (biBallDist Ω w)⁻¹) h1.continuousAt).continuousWithinAt

/-! ## Theorem 3.12 -/

theorem dist_ckSliceEmbed (b : Bool) (u v u' v' : EuclideanPoint (n + 1)) :
    dist (ckSliceEmbed b u' v') (ckSliceEmbed b u v) = max (dist u' u) (dist v' v) := by
  cases b
  · simp [ckSliceEmbed, Prod.dist_eq]
  · simp [ckSliceEmbed, Prod.dist_eq, max_comm]

theorem ckSliceEmbed_mem_biBall {b : Bool} {c y u v : EuclideanPoint (n + 1)} {r : ℝ}
    (hu : euclideanNorm (u - c) < r) (hv : euclideanNorm (v - y) < r) :
    ckSliceEmbed b u v ∈ biBall (ckSliceEmbed b c y) r := by
  cases b
  · exact ⟨hu, hv⟩
  · exact ⟨hv, hu⟩

theorem exists_ckSliceEmbed_eq (b : Bool) {c y : EuclideanPoint (n + 1)} {r : ℝ}
    {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hp : p ∈ biBall (ckSliceEmbed b c y) r) :
    ∃ u v, p = ckSliceEmbed b u v ∧ euclideanNorm (u - c) < r ∧ euclideanNorm (v - y) < r := by
  cases b
  · exact ⟨p.1, p.2, rfl, hp.1, hp.2⟩
  · exact ⟨p.2, p.1, rfl, hp.2, hp.1⟩

theorem continuous_ckSliceEmbed_uncurry (b : Bool) :
    Continuous fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      ckSliceEmbed b q.1 q.2 := by
  cases b
  · exact continuous_fst.prodMk continuous_snd
  · exact continuous_snd.prodMk continuous_fst

/-- **The key step of [BPdom, Theorem 3.12]**: under the weak continuity principle, if `K` is
compact in a slice and the bi-balls of radius `ρ` about the points of `∂K` lie in `Ω`, so do those
about the points of `K`. -/
theorem forall_biBall_subset_of_frontier
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hW : IsCKWeakContinuityPrinciple Ω) (b : Bool) (c : EuclideanPoint (n + 1))
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKΩ : ∀ y ∈ K, ckSliceEmbed b c y ∈ Ω)
    {ρ : ℝ} (hfr : ∀ y ∈ frontier K, biBall (ckSliceEmbed b c y) ρ ⊆ Ω) :
    ∀ y ∈ K, biBall (ckSliceEmbed b c y) ρ ⊆ Ω := by
  intro y₀ hy₀
  by_cases hy₀fr : y₀ ∈ frontier K
  · exact hfr y₀ hy₀fr
  have hint : y₀ ∈ interior K := by
    rw [← hK.isClosed.closure_eq, closure_eq_interior_union_frontier] at hy₀
    exact hy₀.resolve_right hy₀fr
  set A := connectedComponentIn (interior K) y₀
  have hAo : IsOpen A := isOpen_interior.connectedComponentIn
  have hAconn : IsConnected A := ⟨⟨y₀, mem_connectedComponentIn hint⟩,
    isPreconnected_connectedComponentIn⟩
  have hAK : closure A ⊆ K :=
    closure_minimal ((connectedComponentIn_subset _ _).trans interior_subset) hK.isClosed
  have hAfr : frontier A ⊆ frontier K :=
    (frontier_connectedComponentIn_subset isOpen_interior y₀).trans frontier_interior_subset
  have hfrK : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier
    hK.isClosed.frontier_subset
  -- the parameters
  set G : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :=
    {q | ∀ a ∈ closure A, ckSliceEmbed b q.1 (a + q.2) ∈ Ω}
  have hGo : IsOpen G := by
    refine Metric.isOpen_iff.2 fun q hq => ?_
    have hQ : IsCompact ((fun a => ckSliceEmbed b q.1 (a + q.2)) '' closure A) :=
      (hK.of_isClosed_subset isClosed_closure hAK).image
        ((continuous_ckSliceEmbed b q.1).comp (continuous_id.add continuous_const))
    obtain ⟨ε, hε, hεΩ⟩ := hQ.exists_thickening_subset_open hΩ (by
      rintro _ ⟨a, ha, rfl⟩; exact hq a ha)
    refine ⟨ε, hε, fun q' hq' a ha => hεΩ (Metric.mem_thickening_iff.2
      ⟨_, ⟨a, ha, rfl⟩, ?_⟩)⟩
    rw [dist_ckSliceEmbed, max_lt_iff, dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
      ← dist_eq_norm, ← dist_eq_norm]
    have h := mem_ball.1 hq'
    rw [Prod.dist_eq] at h
    exact max_lt_iff.1 h
  intro p hp
  obtain ⟨u₁, v₁, rfl, hu₁, hv₁⟩ := exists_ckSliceEmbed_eq b hp
  set ρ' := max (euclideanNorm (u₁ - c)) (euclideanNorm (v₁ - y₀))
  have hρ' : ρ' < ρ := max_lt hu₁ hv₁
  set ρ'' := (ρ' + ρ) / 2
  have hρ'' : ρ' < ρ'' := by simp only [ρ'']; linarith
  have hρ''ρ : ρ'' < ρ := by simp only [ρ'']; linarith
  set P : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :=
    euclideanClosedBall c ρ' ×ˢ euclideanClosedBall 0 ρ'
  have hPpre : IsPreconnected P :=
    ((convex_euclideanClosedBall c ρ').prod (convex_euclideanClosedBall 0 ρ')).isPreconnected
  have hρ'0 : 0 ≤ ρ' := le_max_of_le_left (euclideanNorm_nonneg (u₁ - c))
  have hPG : (P ∩ G).Nonempty := by
    refine ⟨(c, 0), ⟨?_, ?_⟩, fun a ha => by simpa using hKΩ a (hAK ha)⟩
    · show euclideanNorm (c - c) ≤ ρ'
      rw [sub_self]; simpa [euclideanNorm, euclideanNormSq] using hρ'0
    · show euclideanNorm (0 - 0) ≤ ρ'
      rw [sub_self]; simpa [euclideanNorm, euclideanNormSq] using hρ'0
  -- the compact containing the boundaries
  set C₀ := (fun t : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      ckSliceEmbed b t.1 (t.2.1 + t.2.2)) ''
    (euclideanClosedBall c ρ'' ×ˢ (frontier K ×ˢ euclideanClosedBall 0 ρ''))
  have hC₀ : IsCompact C₀ := ((isCompact_euclideanClosedBall c ρ'').prod
    (hfrK.prod (isCompact_euclideanClosedBall 0 ρ''))).image
      ((continuous_ckSliceEmbed_uncurry b).comp (continuous_fst.prodMk
        (continuous_snd.fst.add continuous_snd.snd)))
  have hC₀Ω : C₀ ⊆ Ω := by
    rintro _ ⟨⟨u, a, w⟩, ⟨hu, ha, hw⟩, rfl⟩
    refine hfr a ha (ckSliceEmbed_mem_biBall (lt_of_le_of_lt hu hρ''ρ) ?_)
    rw [add_sub_cancel_left]
    have : euclideanNorm (w - 0) ≤ ρ'' := hw
    rw [sub_zero] at this
    exact lt_of_le_of_lt this hρ''ρ
  have hclG : closure G ∩ P ⊆ G := by
    rintro q ⟨hqcl, hqP⟩
    obtain ⟨qs, hqsG, hqs⟩ := mem_closure_iff_seq_limit.1 hqcl
    set I := {q' : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) //
      q' ∈ G ∧ euclideanNorm (q'.1 - c) < ρ'' ∧ euclideanNorm q'.2 < ρ''}
    set S : I → Set (EuclideanPoint (n + 1)) := fun α => (Homeomorph.addRight α.1.2) '' A
    have hScl : ∀ α : I, S α ∪ frontier (S α) = (Homeomorph.addRight α.1.2) '' closure A := by
      intro α
      rw [← closure_eq_self_union_frontier, (Homeomorph.addRight α.1.2).image_closure]
    obtain ⟨C', hC', hC'Ω, hC'sub⟩ := hW I (fun _ => b) (fun α => α.1.1) S
      (fun α => ⟨(Homeomorph.addRight α.1.2).isOpenMap A hAo,
        hAconn.image _ (Homeomorph.addRight α.1.2).continuous.continuousOn⟩)
      (fun α => by
        rw [hScl α]
        refine ⟨((hK.of_isClosed_subset isClosed_closure hAK).image
          (Homeomorph.addRight α.1.2).continuous).image (continuous_ckSliceEmbed b _), ?_⟩
        rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        exact α.2.1 a ha)
      ⟨C₀, hC₀, hC₀Ω, by
        intro p hp
        obtain ⟨α, y, hy, rfl⟩ : ∃ α : I, ∃ y ∈ frontier (S α),
            ckSliceEmbed b α.1.1 y = p := by simpa only [mem_iUnion, mem_image] using hp
        rw [← (Homeomorph.addRight α.1.2).image_frontier] at hy
        obtain ⟨a, ha, rfl⟩ := hy
        refine ⟨(α.1.1, a, α.1.2), ⟨α.2.2.1.le, hAfr ha, ?_⟩, rfl⟩
        show euclideanNorm (α.1.2 - 0) ≤ ρ''
        rw [sub_zero]; exact α.2.2.2.le⟩
    intro a ha
    rw [closure_eq_self_union_frontier] at ha
    rcases ha with haA | haFr
    · have hq1 : euclideanNorm (q.1 - c) < ρ'' := lt_of_le_of_lt hqP.1 hρ''
      have hq2 : euclideanNorm q.2 < ρ'' := by
        have : euclideanNorm (q.2 - 0) ≤ ρ' := hqP.2
        rw [sub_zero] at this; exact lt_of_le_of_lt this hρ''
      have hev : ∀ᶠ k in atTop, euclideanNorm ((qs k).1 - c) < ρ'' ∧
          euclideanNorm (qs k).2 < ρ'' := by
        have hc1 : Continuous fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
            euclideanNorm (p.1 - c) := by fun_prop
        have hc2 : Continuous fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
            euclideanNorm p.2 := by fun_prop
        have h1 := (hc1.tendsto q).comp hqs
        have h2 := (hc2.tendsto q).comp hqs
        exact (h1.eventually (gt_mem_nhds hq1)).and (h2.eventually (gt_mem_nhds hq2))
      have hlim : Tendsto (fun k => ckSliceEmbed b (qs k).1 (a + (qs k).2)) atTop
          (𝓝 (ckSliceEmbed b q.1 (a + q.2))) :=
        (((continuous_ckSliceEmbed_uncurry b).comp (continuous_fst.prodMk
          (continuous_const.add continuous_snd))).tendsto q).comp hqs
      refine hC'Ω (hC'.isClosed.mem_of_tendsto hlim ?_)
      filter_upwards [hev] with k hk
      refine hC'sub (mem_iUnion.2 ⟨⟨qs k, hqsG k, hk⟩, ⟨a + (qs k).2, ⟨a, haA, rfl⟩, rfl⟩⟩)
    · refine hC₀Ω ⟨(q.1, a, q.2), ⟨hqP.1.trans hρ''.le, hAfr haFr, ?_⟩, rfl⟩
      exact hqP.2.trans hρ''.le
  have hPsub := hPpre.subset_of_closure_inter_subset hGo hPG hclG
  have hmem : ((u₁, v₁ - y₀) : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ∈ P := by
    refine ⟨show euclideanNorm (u₁ - c) ≤ ρ' from le_max_left _ _, ?_⟩
    show euclideanNorm (v₁ - y₀ - 0) ≤ ρ'
    rw [sub_zero]; exact le_max_right _ _
  have := hPsub hmem y₀ (subset_closure (mem_connectedComponentIn hint))
  simpa using this

/-- A nonempty compact subset of `ℝ^{n+1}` has a nonempty frontier. -/
theorem frontier_nonempty_of_isCompact {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hne : K.Nonempty) : (frontier K).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have huniv := (isClopen_iff_frontier_eq_empty.2 h).eq_univ hne
  exact NormedSpace.unbounded_univ ℝ (EuclideanPoint (n + 1)) (huniv ▸ hK.isBounded)

/-- `δ_Ω⁻¹` is subconstant on every slice, under the weak continuity principle. -/
theorem isSubconstantOn_ckBiBallDistInv_slice
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hW : IsCKWeakContinuityPrinciple Ω) (b : Bool) (c : EuclideanPoint (n + 1)) :
    IsSubconstantOn (fun y => (ckBiBallDistInv Ω (ckSliceEmbed b c y) : EReal))
      {y | ckSliceEmbed b c y ∈ Ω} := by
  set e := ckSliceEmbed (n := n) b c
  refine ⟨(continuous_coe_real_ereal.comp_continuousOn ((continuousOn_ckBiBallDistInv hΩ).comp
    (continuous_ckSliceEmbed b c).continuousOn fun y hy => hy)).upperSemicontinuousOn,
    fun K hKw hK M hM y₀ hy₀ => ?_⟩
  have hfrne := frontier_nonempty_of_isCompact hK ⟨y₀, hy₀⟩
  have hfrK : IsCompact (frontier K) :=
    hK.of_isClosed_subset isClosed_frontier hK.isClosed.frontier_subset
  obtain ⟨y₁, hy₁, hmin⟩ := hfrK.exists_isMinOn hfrne
    ((continuous_biBallDist Ω).comp (continuous_ckSliceEmbed b c)).continuousOn
  set D := biBallDist Ω (e y₁)
  -- `δ_Ω ≥ D` on `K`
  have hD : ∀ r : ℝ, ENNReal.ofReal r ≤ D → ENNReal.ofReal r ≤ biBallDist Ω (e y₀) := by
    intro r hr
    refine biBall_subset_iff_le_biBallDist.1 (forall_biBall_subset_of_frontier hΩ hW b c hK
      (fun y hy => hKw hy) (fun y hy => biBall_subset_iff_le_biBallDist.2
        (hr.trans (hmin hy))) y₀ hy₀)
  have hDle : D ≤ biBallDist Ω (e y₀) := by
    rcases eq_or_ne D ⊤ with hDt | hDt
    · rw [hDt]
      refine top_le_iff.2 (ENNReal.eq_top_of_forall_nnreal_le fun r => ?_)
      have := hD r (by rw [hDt]; exact le_top)
      rwa [ENNReal.ofReal_coe_nnreal] at this
    · have := hD D.toReal (by rw [ENNReal.ofReal_toReal hDt])
      rwa [ENNReal.ofReal_toReal hDt] at this
  have hy₁w : e y₁ ∈ Ω := hKw (hK.isClosed.frontier_subset hy₁)
  have hlt := hM y₁ hy₁
  simp only [EReal.coe_lt_coe_iff] at hlt ⊢
  refine lt_of_le_of_lt ?_ hlt
  exact ENNReal.toReal_mono (ENNReal.inv_ne_top.2 (biBallDist_pos hΩ hy₁w).ne')
    (ENNReal.inv_le_inv.2 hDle)

/-- **[BPdom, Theorem 3.12], p. 11**: a domain which satisfies the weak continuity principle is
plurisubconstant. -/
theorem IsCKWeakContinuityPrinciple.isCKPlurisubconstantDomain
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hW : IsCKWeakContinuityPrinciple Ω) : IsCKPlurisubconstantDomain Ω :=
  ⟨(continuous_coe_real_ereal.comp_continuousOn
    (continuousOn_ckBiBallDistInv hΩ)).upperSemicontinuousOn,
    fun y => isSubconstantOn_ckBiBallDistInv_slice hΩ hW true y,
    fun x => isSubconstantOn_ckBiBallDistInv_slice hΩ hW false x⟩

/-! ## Theorems 3.13 and 3.15 -/

/-- `|ξ_l(x)|₀² = 2ⁿ (x₀² + x_l²)`. -/
theorem sq_norm_ofCl_ckFueterZ (l : Fin n) (x : EuclideanPoint (n + 1)) :
    ‖CliffordSelf.ofCl (ckFueterZ l x)‖ ^ 2 = 2 ^ n * (x 0 ^ 2 + x l.succ ^ 2) := by
  rw [← ckParavectorPoint_ckFueterZPoint, norm_ofCl_ckParavectorPoint, euclideanNorm_ckFueterZPoint,
    mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)),
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `x ↦ 2ⁿ ∑ₗ (x₀² + x_l²)`, the sum of the `|ξ_l(x)|₀²`. -/
def ckFueterSqSum (x : EuclideanPoint (n + 1)) : ℝ :=
  2 ^ n * ∑ l : Fin n, (x 0 ^ 2 + x l.succ ^ 2)

theorem continuous_ckFueterSqSum : Continuous (ckFueterSqSum (n := n)) := by
  unfold ckFueterSqSum; fun_prop

theorem convexOn_ckFueterSqSum : ConvexOn ℝ univ (ckFueterSqSum (n := n)) := by
  have hsq : ∀ k : Fin (n + 1), ConvexOn ℝ univ fun x : EuclideanPoint (n + 1) => x k ^ 2 :=
    fun k => by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x k - y k))]
  have hsum : ∀ s : Finset (Fin n), ConvexOn ℝ univ fun x : EuclideanPoint (n + 1) =>
      ∑ l ∈ s, (x 0 ^ 2 + x l.succ ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using convexOn_const (0 : ℝ) convex_univ
    | insert a s ha ih =>
      have e : (fun x : EuclideanPoint (n + 1) => ∑ l ∈ insert a s, (x 0 ^ 2 + x l.succ ^ 2)) =
          fun x => (x 0 ^ 2 + x a.succ ^ 2) + ∑ l ∈ s, (x 0 ^ 2 + x l.succ ^ 2) :=
        funext fun x => Finset.sum_insert ha
      rw [e]
      exact ((hsq 0).add (hsq a.succ)).add ih
  exact (hsum Finset.univ).smul (by positivity)

theorem ckFueterSqSum_nonneg (x : EuclideanPoint (n + 1)) : 0 ≤ ckFueterSqSum x := by
  unfold ckFueterSqSum
  have : 0 ≤ ∑ l : Fin n, (x 0 ^ 2 + x l.succ ^ 2) := Finset.sum_nonneg fun l _ => by positivity
  positivity

theorem ckFueterSqSum_eq (x : EuclideanPoint (n + 1)) :
    ckFueterSqSum x = ∑ l : Fin n, ‖CliffordSelf.ofCl (ckFueterZ l x)‖ ^ 2 := by
  simp only [sq_norm_ofCl_ckFueterZ, ckFueterSqSum, Finset.mul_sum]

theorem abs_apply_le_sqrt_ckFueterSqSum (hn : 1 ≤ n) (x : EuclideanPoint (n + 1))
    (i : Fin (n + 1)) : |x i| ≤ Real.sqrt (ckFueterSqSum x) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hnn : ∀ l : Fin n, 0 ≤ x 0 ^ 2 + x l.succ ^ 2 := fun l => by positivity
  have hS : 0 ≤ ∑ l : Fin n, (x 0 ^ 2 + x l.succ ^ 2) := Finset.sum_nonneg fun l _ => hnn l
  have key : x i ^ 2 ≤ ∑ l : Fin n, (x 0 ^ 2 + x l.succ ^ 2) := by
    refine Fin.cases ?_ (fun l => ?_) i
    · refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnn l) (Finset.mem_univ ⟨0, hn⟩))
      nlinarith [sq_nonneg (x (Fin.succ ⟨0, hn⟩))]
    · refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnn l) (Finset.mem_univ l))
      nlinarith [sq_nonneg (x 0)]
  rw [ckFueterSqSum]
  nlinarith

/-- **[BPdom, Theorem 3.13], p. 12**, `n ≥ 1`: a plurisubconstant domain has a continuous
`φ ∈ PSC⁺(Ω)` with `{φ < c}` relatively compact in `Ω` for each `c`:
`φ = max (δ_Ω⁻¹, ∑ |ξᵢ|₀² + ∑ |ηⱼ|₀²)`. -/
theorem IsCKPlurisubconstantDomain.exists_isCKPSCExhaustion (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (h : IsCKPlurisubconstantDomain Ω) : ∃ φ, IsCKPSCExhaustion Ω φ := by
  set g : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ :=
    fun z => ckFueterSqSum z.1 + ckFueterSqSum z.2 with hgdef
  have hgc : Continuous g := by
    simp only [hgdef]
    exact (continuous_ckFueterSqSum.comp continuous_fst).add
      (continuous_ckFueterSqSum.comp continuous_snd)
  have hg0 : ∀ z, 0 ≤ g z := fun z =>
    add_nonneg (ckFueterSqSum_nonneg _) (ckFueterSqSum_nonneg _)
  set φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → ℝ :=
    fun z => max (ckBiBallDistInv Ω z) (g z) with hφdef
  have hφc : ContinuousOn φ Ω := ContinuousOn.sup (continuousOn_ckBiBallDistInv hΩ) hgc.continuousOn
  have hcoe : ∀ z, ((φ z : ℝ) : EReal) = max (ckBiBallDistInv Ω z : EReal) (g z : EReal) :=
    fun z => by simp only [hφdef]; exact EReal.coe_strictMono.monotone.map_max
  refine ⟨φ, ⟨fun z _ => (ckBiBallDistInv_nonneg Ω z).trans (le_max_left _ _), ?_⟩, hφc, ?_⟩
  · refine ⟨(continuous_coe_real_ereal.comp_continuousOn hφc).upperSemicontinuousOn,
      fun y => ?_, fun x => ?_⟩
    · simp only [hcoe]
      refine (h.2.1 y).max ?_
      have := isSubconstantOn_of_convexOn
        (convexOn_ckFueterSqSum.add_const (ckFueterSqSum y)) (continuous_ckFueterSqSum.add
          continuous_const) {x | (x, y) ∈ Ω}
      simpa [hgdef] using this
    · simp only [hcoe]
      refine (h.2.2 x).max ?_
      have := isSubconstantOn_of_convexOn
        ((convexOn_ckFueterSqSum.add_const (ckFueterSqSum x))) (continuous_ckFueterSqSum.add
          continuous_const) {y | (x, y) ∈ Ω}
      simpa [hgdef, add_comm] using this
  · intro c
    rcases le_or_gt c 0 with hc | hc
    · refine ⟨∅, isCompact_empty, empty_subset _, fun z hz => ?_⟩
      have := (ckBiBallDistInv_nonneg Ω z).trans (le_max_left (ckBiBallDistInv Ω z) (g z))
      exact absurd hz.2 (not_lt.2 (hc.trans this))
    set C := {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) | g z ≤ c} ∩
      {z | ENNReal.ofReal (1 / c) ≤ biBallDist Ω z}
    have hCcl : IsClosed C := (isClosed_le hgc continuous_const).inter
      (isClosed_le continuous_const (continuous_biBallDist Ω))
    have hCb : Bornology.IsBounded C := by
      refine isBounded_iff_forall_norm_le.2 ⟨Real.sqrt c, fun z hz => ?_⟩
      have hzc : ckFueterSqSum z.1 + ckFueterSqSum z.2 ≤ c := hz.1
      have hz1 : ckFueterSqSum z.1 ≤ c := by linarith [ckFueterSqSum_nonneg z.2]
      have hz2 : ckFueterSqSum z.2 ≤ c := by linarith [ckFueterSqSum_nonneg z.1]
      refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_,
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_⟩
      · rw [Real.norm_eq_abs]
        exact (abs_apply_le_sqrt_ckFueterSqSum hn _ i).trans (Real.sqrt_le_sqrt hz1)
      · rw [Real.norm_eq_abs]
        exact (abs_apply_le_sqrt_ckFueterSqSum hn _ i).trans (Real.sqrt_le_sqrt hz2)
    refine ⟨C, Metric.isCompact_of_isClosed_isBounded hCcl hCb, fun z hz => ?_, fun z hz => ?_⟩
    · by_contra hzΩ
      have h0 := biBallDist_le_of_notMem (z := z) hzΩ
      simp only [sub_self, max_self] at h0
      have : euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 := by
        simp [euclideanNorm, euclideanNormSq]
      rw [this, ENNReal.ofReal_zero] at h0
      have h1 := hz.2.trans h0
      simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h1
      have : 0 < 1 / c := by positivity
      linarith
    · have hlt : max (ckBiBallDistInv Ω z) (g z) < c := hz.2
      refine ⟨(le_max_right _ _).trans hlt.le, ?_⟩
      show ENNReal.ofReal (1 / c) ≤ biBallDist Ω z
      rcases eq_or_ne (biBallDist Ω z) ⊤ with htop | htop
      · rw [htop]; exact le_top
      have hpos := biBallDist_pos hΩ hz.1
      have hinv : ckBiBallDistInv Ω z = ((biBallDist Ω z).toReal)⁻¹ := by
        rw [ckBiBallDistInv, ENNReal.toReal_inv]
      have hd : 0 < (biBallDist Ω z).toReal := ENNReal.toReal_pos hpos.ne' htop
      have h1 : ((biBallDist Ω z).toReal)⁻¹ < c := hinv ▸ (le_max_left _ _).trans_lt hlt
      rw [← ENNReal.ofReal_toReal htop]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ hc]
      rw [inv_lt_iff_one_lt_mul₀ hd] at h1
      linarith

/-- **[BPdom, Theorem 3.15], p. 13**, `n ≥ 1`: for a domain `Ω`, (a) `Ω` is plurisubconstant,
(b) `Ω` has a positive, continuous plurisubconstant exhaustion function, (c) `Ω` is convex w.r.t.
the positive plurisubconstant functions, (d) `Ω` satisfies the weak continuity principle, are
equivalent; and a domain of biregularity has all the properties (a) to (d). -/
theorem isCKPlurisubconstantDomain_tfae (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) :
    List.TFAE [IsCKPlurisubconstantDomain Ω, ∃ φ, IsCKPSCExhaustion Ω φ, IsCKPSCConvex Ω,
      IsCKWeakContinuityPrinciple Ω] ∧
      (IsCKDomainOfBiregularity Ω → IsCKPlurisubconstantDomain Ω ∧
        (∃ φ, IsCKPSCExhaustion Ω φ) ∧ IsCKPSCConvex Ω ∧ IsCKWeakContinuityPrinciple Ω) := by
  have htfae : List.TFAE [IsCKPlurisubconstantDomain Ω, ∃ φ, IsCKPSCExhaustion Ω φ,
      IsCKPSCConvex Ω, IsCKWeakContinuityPrinciple Ω] := by
    tfae_have 1 → 2 := fun h => h.exists_isCKPSCExhaustion hn hΩ
    tfae_have 2 → 3 := fun ⟨φ, hφ⟩ => hφ.isCKPSCConvex
    tfae_have 3 → 4 := fun h => h.isCKWeakContinuityPrinciple
    tfae_have 4 → 1 := fun h => h.isCKPlurisubconstantDomain hΩ
    tfae_finish
  refine ⟨htfae, fun hdb => ?_⟩
  have hc : IsCKPSCConvex Ω := ((hdb.isCKMetricallyConvex hΩ).isCKStrongContinuityPrinciple
    |>.isCKBiregularlyConvex hn hΩ).isCKPSCConvex hn hΩ
  exact ⟨(htfae.out 3 1).1 hc, (htfae.out 3 2).1 hc, hc, (htfae.out 3 4).1 hc⟩

end CliffordAnalysis
