/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.Polar

/-!
# The bi-ball distance to the boundary

[BPdom, §2.1, p. 5]: for `Ω ⊆ ℝ^a × ℝ^b` and a point `(x, y)`,
`δ_Ω(x, y) = sup {r > 0 : B(x, r) × B(y, r) ⊆ Ω}` in `]0, +∞]`, the balls Euclidean
(`biBallDist`), and for `A ⊆ Ω`, `δ_Ω(A) = inf {δ_Ω(x, y) : (x, y) ∈ A}` (`biBallDistSet`).

Through `biEuclideanCLE`, the coordinate spaces `EuclideanPoint a = Fin a → ℝ` carried to
`EuclideanSpace ℝ (Fin a)`, the bi-ball `B(x, r) × B(y, r)` is the ball of the product metric
`max (|x − u|, |y − v|)`, and `δ_Ω` is the extended distance to the image of the complement
(`biBallDist_eq_infEDist`). Hence:

* `biBall z r ⊆ Ω ↔ r ≤ δ_Ω(z)` (`biBall_subset_iff_le_biBallDist`);
* `δ_Ω(z) > 0` on an open `Ω`, `δ_Ω < ∞` when `Ω ≠ ℝ^a × ℝ^b`, and `δ_Ω(z) ≤ max(|x − u|, |y − v|)`
  for `(u, v) ∉ Ω` (`biBallDist_pos`, `biBallDist_lt_top`, `biBallDist_le_of_notMem`);
* the open bi-ball of radius `δ_Ω(z)` lies in `Ω` but in no compact subset of `Ω`
  (`biBall_toReal_biBallDist_subset`, `not_biBall_toReal_biBallDist_subset_of_isCompact`);
* `δ_Ω` is `1`-Lipschitz for the product metric, hence continuous where finite, and
  `δ_Ω(Ā) = δ_Ω(A)` (`biBallDistSet_closure`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ENNReal

namespace ClassicalAnalysis

variable {a b : ℕ}

/-- `ℝ^a × ℝ^b` in coordinates carried to `EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)`,
whose product metric `max (|x − u|, |y − v|)` has the bi-balls as balls. -/
def biEuclideanCLE (a b : ℕ) :
    (EuclideanPoint a × EuclideanPoint b) ≃L[ℝ] EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) :=
  (euclideanSpaceEquiv a).symm.prodCongr (euclideanSpaceEquiv b).symm

theorem dist_biEuclideanCLE (p q : EuclideanPoint a × EuclideanPoint b) :
    dist (biEuclideanCLE a b p) (biEuclideanCLE a b q) =
      max (euclideanNorm (p.1 - q.1)) (euclideanNorm (p.2 - q.2)) := by
  simp only [biEuclideanCLE, ContinuousLinearEquiv.prodCongr_apply, dist_eq_norm]
  rw [Prod.mk_sub_mk, Prod.norm_def, ← map_sub, ← map_sub, norm_euclideanSpaceEquiv_symm,
    norm_euclideanSpaceEquiv_symm]

theorem edist_biEuclideanCLE (p q : EuclideanPoint a × EuclideanPoint b) :
    edist (biEuclideanCLE a b p) (biEuclideanCLE a b q) =
      ENNReal.ofReal (max (euclideanNorm (p.1 - q.1)) (euclideanNorm (p.2 - q.2))) := by
  rw [edist_dist, dist_biEuclideanCLE]

/-- The triangle inequality for the Euclidean norm of coordinate points. -/
theorem euclideanNorm_sub_le {m : ℕ} (x y z : EuclideanPoint m) :
    euclideanNorm (x - z) ≤ euclideanNorm (x - y) + euclideanNorm (y - z) := by
  rw [← norm_euclideanSpaceEquiv_symm, ← norm_euclideanSpaceEquiv_symm,
    ← norm_euclideanSpaceEquiv_symm, map_sub, map_sub, map_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- **The bi-ball** `B(x, r) × B(y, r)` about `z = (x, y)`. -/
def biBall (z : EuclideanPoint a × EuclideanPoint b) (r : ℝ) :
    Set (EuclideanPoint a × EuclideanPoint b) :=
  euclideanBall z.1 r ×ˢ euclideanBall z.2 r

theorem mem_biBall {z p : EuclideanPoint a × EuclideanPoint b} {r : ℝ} :
    p ∈ biBall z r ↔ euclideanNorm (p.1 - z.1) < r ∧ euclideanNorm (p.2 - z.2) < r :=
  Iff.rfl

theorem mem_biBall_iff_dist {z p : EuclideanPoint a × EuclideanPoint b} {r : ℝ} :
    p ∈ biBall z r ↔ dist (biEuclideanCLE a b p) (biEuclideanCLE a b z) < r := by
  rw [dist_biEuclideanCLE, max_lt_iff]; rfl

theorem biBall_eq_preimage (z : EuclideanPoint a × EuclideanPoint b) (r : ℝ) :
    biBall z r = biEuclideanCLE a b ⁻¹' ball (biEuclideanCLE a b z) r := by
  ext p; rw [mem_biBall_iff_dist]; rfl

theorem isOpen_biBall (z : EuclideanPoint a × EuclideanPoint b) (r : ℝ) : IsOpen (biBall z r) := by
  rw [biBall_eq_preimage]; exact isOpen_ball.preimage (biEuclideanCLE a b).continuous

theorem convex_biBall (z : EuclideanPoint a × EuclideanPoint b) (r : ℝ) :
    Convex ℝ (biBall z r) := by
  rw [biBall_eq_preimage]
  exact (convex_ball _ r).linear_preimage (biEuclideanCLE a b).toLinearEquiv.toLinearMap

theorem mem_biBall_self {z : EuclideanPoint a × EuclideanPoint b} {r : ℝ} (hr : 0 < r) :
    z ∈ biBall z r := by
  rw [mem_biBall_iff_dist, dist_self]; exact hr

theorem biBall_subset_biBall {z : EuclideanPoint a × EuclideanPoint b} {r s : ℝ} (h : r ≤ s) :
    biBall z r ⊆ biBall z s := by
  rw [biBall_eq_preimage, biBall_eq_preimage]; exact preimage_mono (ball_subset_ball h)

/-- A bi-ball lies in the sup-norm ball of the same radius. -/
theorem biBall_subset_ball (z : EuclideanPoint a × EuclideanPoint b) (r : ℝ) :
    biBall z r ⊆ ball z r := fun p hp => by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
  exact ⟨(norm_le_euclideanNorm _).trans_lt hp.1, (norm_le_euclideanNorm _).trans_lt hp.2⟩

/-- The closed bi-ball `B̄(x, r) × B̄(y, r)`, compact. -/
theorem isCompact_closedBiBall (z : EuclideanPoint a × EuclideanPoint b) (r : ℝ) :
    IsCompact (euclideanClosedBall z.1 r ×ˢ euclideanClosedBall z.2 r) :=
  (isCompact_euclideanClosedBall _ _).prod (isCompact_euclideanClosedBall _ _)

theorem biBall_subset_closedBiBall (z : EuclideanPoint a × EuclideanPoint b) (r : ℝ) :
    biBall z r ⊆ euclideanClosedBall z.1 r ×ˢ euclideanClosedBall z.2 r :=
  prod_mono (euclideanBall_subset_euclideanClosedBall _ _)
    (euclideanBall_subset_euclideanClosedBall _ _)

/-- **The distance `δ_Ω(x, y)`** [BPdom, §2.1 (i), p. 5]:
`sup {r > 0 : B(x, r) × B(y, r) ⊆ Ω}` in `]0, +∞]`. -/
def biBallDist (Ω : Set (EuclideanPoint a × EuclideanPoint b))
    (z : EuclideanPoint a × EuclideanPoint b) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (_ : biBall z r ⊆ Ω), ENNReal.ofReal r

/-- **The distance `δ_Ω(A)`** [BPdom, §2.1 (ii), p. 5]: `inf {δ_Ω(x, y) : (x, y) ∈ A}`. -/
def biBallDistSet (Ω A : Set (EuclideanPoint a × EuclideanPoint b)) : ℝ≥0∞ :=
  ⨅ z ∈ A, biBallDist Ω z

theorem biBall_subset_iff_le_infEDist {Ω : Set (EuclideanPoint a × EuclideanPoint b)}
    {z : EuclideanPoint a × EuclideanPoint b} {r : ℝ} :
    biBall z r ⊆ Ω ↔
      ENNReal.ofReal r ≤ Metric.infEDist (biEuclideanCLE a b z) (biEuclideanCLE a b '' Ωᶜ) := by
  constructor
  · intro h
    refine Metric.le_infEDist.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [edist_comm, edist_dist]
    refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hlt => hq (h ?_))
    rwa [mem_biBall_iff_dist]
  · intro h p hp
    by_contra hpΩ
    have hlt : edist (biEuclideanCLE a b z) (biEuclideanCLE a b p) <
        Metric.infEDist (biEuclideanCLE a b z) (biEuclideanCLE a b '' Ωᶜ) := by
      refine lt_of_lt_of_le ?_ h
      rw [edist_dist, dist_comm]
      have h0 : 0 ≤ dist (biEuclideanCLE a b p) (biEuclideanCLE a b z) := dist_nonneg
      exact (ENNReal.ofReal_lt_ofReal_iff (h0.trans_lt (mem_biBall_iff_dist.1 hp))).2
        (mem_biBall_iff_dist.1 hp)
    exact absurd (Metric.infEDist_le_edist_of_mem (mem_image_of_mem _ hpΩ)) (not_le.2 hlt)

/-- **`δ_Ω` is the distance to the complement** for the metric `max (|x − u|, |y − v|)`. -/
theorem biBallDist_eq_infEDist (Ω : Set (EuclideanPoint a × EuclideanPoint b))
    (z : EuclideanPoint a × EuclideanPoint b) :
    biBallDist Ω z = Metric.infEDist (biEuclideanCLE a b z) (biEuclideanCLE a b '' Ωᶜ) := by
  set X := Metric.infEDist (biEuclideanCLE a b z) (biEuclideanCLE a b '' Ωᶜ)
  refine le_antisymm (iSup₂_le fun r _ => iSup_le fun h => biBall_subset_iff_le_infEDist.1 h) ?_
  have key : ∀ r : ℝ, 0 < r → ENNReal.ofReal r ≤ X → ENNReal.ofReal r ≤ biBallDist Ω z :=
    fun r hr h => le_iSup₂_of_le r hr (le_iSup_of_le (biBall_subset_iff_le_infEDist.2 h) le_rfl)
  rcases eq_or_ne X ⊤ with hX | hX
  · rw [hX, ENNReal.eq_top_of_forall_nnreal_le (x := biBallDist Ω z) fun r => ?_]
    rcases eq_zero_or_pos r with h0 | hr
    · simp [h0]
    · have := key r (by exact_mod_cast hr) (by rw [hX]; exact le_top)
      simpa using this
  · rcases eq_zero_or_pos X with h0 | hpos
    · simp [h0]
    · have hr : 0 < X.toReal := ENNReal.toReal_pos hpos.ne' hX
      have := key X.toReal hr (by rw [ENNReal.ofReal_toReal hX])
      rwa [ENNReal.ofReal_toReal hX] at this

/-- **`B(x, r) × B(y, r) ⊆ Ω` iff `r ≤ δ_Ω(x, y)`**. -/
theorem biBall_subset_iff_le_biBallDist {Ω : Set (EuclideanPoint a × EuclideanPoint b)}
    {z : EuclideanPoint a × EuclideanPoint b} {r : ℝ} :
    biBall z r ⊆ Ω ↔ ENNReal.ofReal r ≤ biBallDist Ω z := by
  rw [biBallDist_eq_infEDist]; exact biBall_subset_iff_le_infEDist

theorem biBallDist_le_of_notMem {Ω : Set (EuclideanPoint a × EuclideanPoint b)}
    {z q : EuclideanPoint a × EuclideanPoint b} (hq : q ∉ Ω) :
    biBallDist Ω z ≤ ENNReal.ofReal (max (euclideanNorm (z.1 - q.1)) (euclideanNorm (z.2 - q.2))) := by
  rw [biBallDist_eq_infEDist, ← edist_biEuclideanCLE]
  exact Metric.infEDist_le_edist_of_mem ⟨q, hq, rfl⟩

theorem biBallDist_lt_top {Ω : Set (EuclideanPoint a × EuclideanPoint b)} (hΩ : Ω ≠ univ)
    (z : EuclideanPoint a × EuclideanPoint b) : biBallDist Ω z < ⊤ := by
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem Ω).1 hΩ
  exact (biBallDist_le_of_notMem hq).trans_lt ENNReal.ofReal_lt_top

theorem biBallDist_pos {Ω : Set (EuclideanPoint a × EuclideanPoint b)} (hΩ : IsOpen Ω)
    {z : EuclideanPoint a × EuclideanPoint b} (hz : z ∈ Ω) : 0 < biBallDist Ω z := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ z hz
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hε) (biBall_subset_iff_le_biBallDist.1 ?_)
  exact (biBall_subset_ball z ε).trans hεΩ

/-- The open bi-ball of radius `δ_Ω(z)` lies in `Ω`, for `Ω ≠ ℝ^a × ℝ^b`. -/
theorem biBall_toReal_biBallDist_subset {Ω : Set (EuclideanPoint a × EuclideanPoint b)}
    (hΩ : Ω ≠ univ) (z : EuclideanPoint a × EuclideanPoint b) :
    biBall z (biBallDist Ω z).toReal ⊆ Ω :=
  biBall_subset_iff_le_biBallDist.2 (ENNReal.ofReal_toReal (biBallDist_lt_top hΩ z).ne).le

theorem toReal_biBallDist_lt_of_notMem {Ω : Set (EuclideanPoint a × EuclideanPoint b)}
    {z q : EuclideanPoint a × EuclideanPoint b} (hq : q ∉ Ω) {ε : ℝ}
    (h₁ : euclideanNorm (z.1 - q.1) < ε) (h₂ : euclideanNorm (z.2 - q.2) < ε) :
    (biBallDist Ω z).toReal < ε := by
  have hle := biBallDist_le_of_notMem (z := z) hq
  have hm := max_lt h₁ h₂
  have h0 : 0 ≤ max (euclideanNorm (z.1 - q.1)) (euclideanNorm (z.2 - q.2)) :=
    le_max_of_le_left (euclideanNorm_nonneg _)
  calc (biBallDist Ω z).toReal
      ≤ max (euclideanNorm (z.1 - q.1)) (euclideanNorm (z.2 - q.2)) := by
        rw [← ENNReal.toReal_ofReal h0]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ < ε := hm

/-- **The bi-ball of radius `δ_Ω(z)` lies in no compact subset of `Ω`**, for `Ω ≠ ℝ^a × ℝ^b`
open: its closure meets the complement. -/
theorem not_biBall_toReal_biBallDist_subset_of_isCompact
    {Ω : Set (EuclideanPoint a × EuclideanPoint b)} (hΩo : IsOpen Ω) (hΩ : Ω ≠ univ)
    {z : EuclideanPoint a × EuclideanPoint b} (hz : z ∈ Ω)
    {K : Set (EuclideanPoint a × EuclideanPoint b)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ¬ biBall z (biBallDist Ω z).toReal ⊆ K := by
  intro hsub
  set e := biEuclideanCLE a b
  have hC : IsClosed (e '' Ωᶜ) := by
    rw [e.image_eq_preimage_symm]
    exact hΩo.isClosed_compl.preimage e.symm.continuous
  obtain ⟨q, hq⟩ := (ne_univ_iff_exists_notMem Ω).1 hΩ
  obtain ⟨w, hw, hdist⟩ := hC.exists_infDist_eq_dist ⟨e q, q, hq, rfl⟩ (e z)
  have hρ : (biBallDist Ω z).toReal = infDist (e z) (e '' Ωᶜ) := by
    rw [biBallDist_eq_infEDist]; rfl
  set ρ := (biBallDist Ω z).toReal
  have hρpos : 0 < ρ := ENNReal.toReal_pos (biBallDist_pos hΩo hz).ne' (biBallDist_lt_top hΩ z).ne
  have hball : ball (e z) ρ ⊆ e '' K := fun v hv => by
    refine ⟨e.symm v, hsub ?_, by simp⟩
    rw [mem_biBall_iff_dist, ContinuousLinearEquiv.apply_symm_apply]; exact hv
  have hcl : closedBall (e z) ρ ⊆ e '' K := by
    rw [← closure_ball (e z) hρpos.ne']
    exact closure_minimal hball ((hK.image e.continuous).isClosed)
  have hwK : w ∈ e '' K := hcl (by rw [mem_closedBall, dist_comm, ← hdist, hρ])
  obtain ⟨k, hk, hke⟩ := hwK
  obtain ⟨u, hu, hue⟩ := hw
  exact hu (by rw [← e.injective (hke.trans hue.symm)]; exact hKΩ hk)

/-- **`δ_Ω` is `1`-Lipschitz** for `max (|x − u|, |y − v|)`. -/
theorem biBallDist_le_biBallDist_add (Ω : Set (EuclideanPoint a × EuclideanPoint b))
    (z w : EuclideanPoint a × EuclideanPoint b) :
    biBallDist Ω z ≤ biBallDist Ω w + edist (biEuclideanCLE a b z) (biEuclideanCLE a b w) := by
  rw [biBallDist_eq_infEDist, biBallDist_eq_infEDist, add_comm]
  exact Metric.infEDist_le_edist_add_infEDist

/-- **`δ_Ω` is continuous** (into `[0, +∞]`). -/
theorem continuous_biBallDist (Ω : Set (EuclideanPoint a × EuclideanPoint b)) :
    Continuous fun w => biBallDist Ω w := by
  have : (fun w => biBallDist Ω w) =
      fun w => Metric.infEDist (biEuclideanCLE a b w) (biEuclideanCLE a b '' Ωᶜ) :=
    funext (biBallDist_eq_infEDist Ω)
  rw [this]
  exact Metric.continuous_infEDist.comp (biEuclideanCLE a b).continuous

/-- **`δ_Ω(Ā) = δ_Ω(A)`**: `δ_Ω` is continuous. -/
theorem biBallDistSet_closure (Ω A : Set (EuclideanPoint a × EuclideanPoint b)) :
    biBallDistSet Ω (closure A) = biBallDistSet Ω A := by
  refine le_antisymm (iInf₂_mono' fun z hz => ⟨z, subset_closure hz, le_rfl⟩) (le_iInf₂ fun z hz => ?_)
  have hc := continuous_biBallDist Ω
  have hcl : IsClosed {w | biBallDistSet Ω A ≤ biBallDist Ω w} := isClosed_le continuous_const hc
  exact closure_minimal (fun w hw => show biBallDistSet Ω A ≤ biBallDist Ω w from
    biInf_le (fun w => biBallDist Ω w) hw) hcl hz

/-- `biBallDistSet Ω` is antitone in the set. -/
theorem biBallDistSet_anti {Ω A B : Set (EuclideanPoint a × EuclideanPoint b)}
    (h : A ⊆ B) : biBallDistSet Ω B ≤ biBallDistSet Ω A :=
  iInf₂_mono' fun z hz => ⟨z, h hz, le_rfl⟩

end ClassicalAnalysis
