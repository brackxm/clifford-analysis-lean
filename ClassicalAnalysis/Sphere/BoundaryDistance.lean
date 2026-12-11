/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.Polar
public import ClassicalAnalysis.Topology.LocallyConnectedFrontier

/-!
# The Euclidean distance to the boundary

[DBP, Theorem 4.4, p. 57]: for `Ω ⊆ ℝᴺ` and `x ∈ Ω`, the ball `B̊(x, d(x, ∂Ω))`, `d` the
Euclidean distance (`EuclideanPoint N` carries the sup norm, so the distance is read through
`euclideanSpaceEquiv`):

* `euclideanBoundaryDist Ω x = d(x, ∂Ω)`, with `d(x, ∂Ω) ≤ |x − q|` for `q ∈ ∂Ω`
  (`euclideanBoundaryDist_le`);
* for `Ω` open and `x ∈ Ω`: the ball `B̊(x, d(x, ∂Ω))` lies in `Ω`
  (`euclideanBall_euclideanBoundaryDist_subset`), so `d(x, ∂Ω) ≤ |x − q|` for every `q ∉ Ω`
  (`euclideanBoundaryDist_le_of_notMem`); if moreover `∅ ≠ Ω ≠ ℝᴺ`, then `d(x, ∂Ω) > 0`
  (`euclideanBoundaryDist_pos`) and the ball lies in no compact subset of `Ω`
  (`not_euclideanBall_euclideanBoundaryDist_subset_of_isCompact`);
* `dist_euclideanSpaceEquiv_symm`, `euclideanBall_eq_preimage`: the Euclidean balls are the balls
  of `EuclideanSpace ℝ (Fin N)`, hence convex (`convex_euclideanBall`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric

namespace ClassicalAnalysis

variable {n : ℕ}

private theorem dist_euclideanSpaceEquiv_symm (x y : EuclideanPoint n) :
    dist ((euclideanSpaceEquiv n).symm x) ((euclideanSpaceEquiv n).symm y) =
      euclideanNorm (x - y) := by
  rw [dist_eq_norm, ← map_sub, norm_euclideanSpaceEquiv_symm]

private theorem euclideanBall_eq_preimage (c : EuclideanPoint n) (r : ℝ) :
    euclideanBall c r =
      (euclideanSpaceEquiv n).symm ⁻¹' ball ((euclideanSpaceEquiv n).symm c) r := by
  ext x
  simp only [mem_preimage, mem_ball, dist_euclideanSpaceEquiv_symm]
  rfl

theorem convex_euclideanBall (c : EuclideanPoint n) (r : ℝ) : Convex ℝ (euclideanBall c r) := by
  rw [euclideanBall_eq_preimage]
  exact (convex_ball _ r).linear_preimage (euclideanSpaceEquiv n).symm.toLinearEquiv.toLinearMap

theorem mem_euclideanBall_self {c : EuclideanPoint n} {r : ℝ} (hr : 0 < r) :
    c ∈ euclideanBall c r := by
  change euclideanNorm (c - c) < r
  rw [sub_self]
  simpa [euclideanNorm, euclideanNormSq] using hr

/-- **The Euclidean distance `d(x, ∂Ω)` to the boundary** [DBP, Theorem 4.4, p. 57]. -/
def euclideanBoundaryDist (Ω : Set (EuclideanPoint n)) (x : EuclideanPoint n) : ℝ :=
  infDist ((euclideanSpaceEquiv n).symm x) ((euclideanSpaceEquiv n).symm '' frontier Ω)

private theorem euclideanBoundaryDist_nonneg (Ω : Set (EuclideanPoint n)) (x : EuclideanPoint n) :
    0 ≤ euclideanBoundaryDist Ω x :=
  infDist_nonneg

theorem euclideanBoundaryDist_le {Ω : Set (EuclideanPoint n)} (x : EuclideanPoint n)
    {q : EuclideanPoint n} (hq : q ∈ frontier Ω) :
    euclideanBoundaryDist Ω x ≤ euclideanNorm (x - q) := by
  rw [← dist_euclideanSpaceEquiv_symm]
  exact infDist_le_dist_of_mem (mem_image_of_mem _ hq)

/-- **`B̊(x, d(x, ∂Ω)) ⊆ Ω`** for `Ω` open and `x ∈ Ω`: the ball is connected and meets no
boundary point. -/
theorem euclideanBall_euclideanBoundaryDist_subset {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {x : EuclideanPoint n} (hx : x ∈ Ω) : euclideanBall x (euclideanBoundaryDist Ω x) ⊆ Ω := by
  by_contra h
  set d := euclideanBoundaryDist Ω x
  have hd : 0 < d := by
    by_contra hd
    push Not at hd
    exact h fun p hp => absurd ((euclideanNorm_nonneg _).trans_lt hp) (not_lt.2 hd)
  obtain ⟨p, hpB, hpfr⟩ := (convex_euclideanBall x d).isPreconnected.inter_frontier_nonempty hΩ
    ⟨x, mem_euclideanBall_self hd, hx⟩ h
  exact absurd (euclideanBoundaryDist_le x hpfr)
    (not_le.2 (by rw [← euclideanNorm_neg, neg_sub]; exact hpB))

/-- **`d(x, ∂Ω) ≤ |x − q|`** for `q ∉ Ω`, `Ω` open, `x ∈ Ω`. -/
theorem euclideanBoundaryDist_le_of_notMem {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {x q : EuclideanPoint n} (hx : x ∈ Ω) (hq : q ∉ Ω) :
    euclideanBoundaryDist Ω x ≤ euclideanNorm (q - x) :=
  not_lt.1 fun h => hq (euclideanBall_euclideanBoundaryDist_subset hΩ hx h)

private theorem nonempty_frontier_of_ne_univ {Ω : Set (EuclideanPoint n)} (hne : Ω.Nonempty)
    (hΩ : Ω ≠ univ) : (frontier Ω).Nonempty :=
  nonempty_frontier_iff.2 ⟨hne, hΩ⟩

/-- **`d(x, ∂Ω) > 0`** for `x` in the open `Ω ≠ ℝᴺ`. -/
theorem euclideanBoundaryDist_pos {Ω : Set (EuclideanPoint n)} (hΩo : IsOpen Ω) (hΩ : Ω ≠ univ)
    {x : EuclideanPoint n} (hx : x ∈ Ω) : 0 < euclideanBoundaryDist Ω x := by
  set e := (euclideanSpaceEquiv n).symm
  have hC : IsClosed (e '' frontier Ω) := by
    rw [e.image_eq_preimage_symm]
    exact isClosed_frontier.preimage e.symm.continuous
  refine (hC.notMem_iff_infDist_pos ((nonempty_frontier_of_ne_univ ⟨x, hx⟩ hΩ).image e)).1 ?_
  rintro ⟨q, hq, hqe⟩
  rw [e.injective hqe] at hq
  rw [hΩo.frontier_eq] at hq
  exact hq.2 hx

/-- **The ball `B̊(x, d(x, ∂Ω))` lies in no compact subset of `Ω`**, for `x` in the open
`Ω ≠ ℝᴺ`: its closure reaches a boundary point. -/
theorem not_euclideanBall_euclideanBoundaryDist_subset_of_isCompact {Ω : Set (EuclideanPoint n)}
    (hΩo : IsOpen Ω) (hΩ : Ω ≠ univ) {x : EuclideanPoint n} (hx : x ∈ Ω)
    {K : Set (EuclideanPoint n)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ¬ euclideanBall x (euclideanBoundaryDist Ω x) ⊆ K := by
  intro hsub
  set e := (euclideanSpaceEquiv n).symm
  set d := euclideanBoundaryDist Ω x
  have hC : IsClosed (e '' frontier Ω) := by
    rw [e.image_eq_preimage_symm]
    exact isClosed_frontier.preimage e.symm.continuous
  obtain ⟨w, ⟨q, hq, rfl⟩, hdist⟩ :=
    hC.exists_infDist_eq_dist ((nonempty_frontier_of_ne_univ ⟨x, hx⟩ hΩ).image e) (e x)
  have hd : 0 < d := euclideanBoundaryDist_pos hΩo hΩ hx
  have hball : ball (e x) d ⊆ e '' K := fun v hv => by
    refine ⟨e.symm v, hsub ?_, by simp⟩
    rw [euclideanBall_eq_preimage, mem_preimage, ContinuousLinearEquiv.apply_symm_apply]
    exact hv
  have hcl : closedBall (e x) d ⊆ e '' K := by
    rw [← closure_ball (e x) hd.ne']
    exact closure_minimal hball ((hK.image e.continuous).isClosed)
  obtain ⟨k, hk, hke⟩ := hcl (show e q ∈ closedBall (e x) d by
    rw [mem_closedBall, dist_comm, ← hdist]; exact le_rfl)
  have hkq : k = q := e.injective hke
  rw [hΩo.frontier_eq] at hq
  exact hq.2 (hkq ▸ hKΩ hk)

end ClassicalAnalysis
