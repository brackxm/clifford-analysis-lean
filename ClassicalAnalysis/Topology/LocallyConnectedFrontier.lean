/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Topology.Connected.LocallyConnected

/-!
# Open sets locally connected at the boundary

[BPdom, §1.3, Remark 4.2, pp. 3, 14] claim that the weak and the strong domains of biregularity
(and biregular existence domains) coincide "on locally connected domains". Every open subset of
`ℝᴺ` is locally connected, so the hypothesis is read as local connectedness **at the boundary**:

* `IsLocallyConnectedAtFrontier Ω` — every point `q ∈ ∂Ω` has arbitrarily small open
  neighbourhoods `V` with `V ∩ Ω` connected (preconnected, which is the same here: `V ∩ Ω ≠ ∅`).

The topology of the proof:

* `IsPreconnected.inter_frontier_nonempty` — a preconnected `s` meeting an open `t` and its
  complement meets `∂t`;
* `exists_mem_frontier_closure_connectedComponentIn` — for `Ω`, `U` open, `U` preconnected and
  `U ⊄ Ω`, the component `W` of `Ω ∩ U` through `u` has a point of `U ∩ W̄` on `∂Ω`;
* `exists_isConnected_union_of_isLocallyConnectedAtFrontier` — if moreover `Ω` is connected and
  locally connected at the boundary, there is an open `C ⊆ U`, `C ⊄ Ω`, with `Ω ∪ C` connected and
  `C ∩ Ω ⊆ W`: a neighbourhood of that point, its component through the point.
-/

@[expose] public section

open Set Filter Topology

namespace ClassicalAnalysis

variable {X : Type*} [TopologicalSpace X]

/-- **`Ω` is locally connected at the boundary**: every `q ∈ ∂Ω` has arbitrarily small open
neighbourhoods `V` with `V ∩ Ω` preconnected. The reading of "locally connected" in
[BPdom, §1.3, Remark 4.2]. -/
def IsLocallyConnectedAtFrontier (Ω : Set X) : Prop :=
  ∀ q ∈ frontier Ω, ∀ U ∈ 𝓝 q, ∃ V, IsOpen V ∧ q ∈ V ∧ V ⊆ U ∧ IsPreconnected (V ∩ Ω)

/-- A preconnected `s` meeting an open `t` and its complement meets the boundary of `t`. -/
theorem _root_.IsPreconnected.inter_frontier_nonempty {s t : Set X} (hs : IsPreconnected s)
    (ht : IsOpen t) (hst : (s ∩ t).Nonempty) (hs't : ¬ s ⊆ t) : (s ∩ frontier t).Nonempty := by
  by_contra hc
  refine hs't (hs.subset_of_closure_inter_subset ht hst fun p hp => ?_)
  by_contra hpt
  exact hc ⟨p, hp.2, by rw [ht.frontier_eq]; exact ⟨hp.1, hpt⟩⟩

/-- For `Ω`, `U` open, `U` preconnected and `U ⊄ Ω`, the component `W` of `Ω ∩ U` through `u`
has a point of `U ∩ W̄` on the boundary of `Ω`. -/
theorem exists_mem_frontier_closure_connectedComponentIn [LocallyConnectedSpace X]
    {Ω U : Set X} (hΩ : IsOpen Ω) (hU : IsOpen U) (hUc : IsPreconnected U) {u : X}
    (hu : u ∈ Ω ∩ U) (hne : ¬ U ⊆ Ω) :
    ∃ q ∈ U, q ∈ frontier Ω ∧ q ∈ closure (connectedComponentIn (Ω ∩ U) u) := by
  set W := connectedComponentIn (Ω ∩ U) u
  have hWo : IsOpen W := (hΩ.inter hU).connectedComponentIn
  have hWsub : W ⊆ Ω ∩ U := connectedComponentIn_subset _ _
  have huW : u ∈ W := mem_connectedComponentIn hu
  obtain ⟨q, hqU, hqfr⟩ := hUc.inter_frontier_nonempty hWo ⟨u, hu.2, huW⟩
    fun h => hne fun p hp => (hWsub (h hp)).1
  rw [hWo.frontier_eq] at hqfr
  obtain ⟨hqcl, hqW⟩ := hqfr
  have hqΩ : q ∉ Ω := by
    intro hqΩ
    obtain ⟨w, hwq, hwW⟩ := mem_closure_iff.1 hqcl _ (hΩ.inter hU).connectedComponentIn
      (mem_connectedComponentIn ⟨hqΩ, hqU⟩)
    apply hqW
    show q ∈ connectedComponentIn (Ω ∩ U) u
    rw [connectedComponentIn_eq hwW, ← connectedComponentIn_eq hwq]
    exact mem_connectedComponentIn ⟨hqΩ, hqU⟩
  refine ⟨q, hqU, ?_, hqcl⟩
  rw [hΩ.frontier_eq]
  exact ⟨closure_mono (fun p hp => (hWsub hp).1) hqcl, hqΩ⟩

/-- **The extension domain** of [BPdom, §1.3, Remark 4.2]: for `Ω` open, connected and locally
connected at the boundary, `U` open and preconnected with `U ⊄ Ω`, and `u ∈ Ω ∩ U`, there is an
open `C ⊆ U` with `Ω ⊊ Ω ∪ C`, `Ω ∪ C` connected and `C ∩ Ω` inside the component of `Ω ∩ U`
through `u`. -/
theorem exists_isConnected_union_of_isLocallyConnectedAtFrontier [LocallyConnectedSpace X]
    {Ω U : Set X} (hΩ : IsOpen Ω) (hΩc : IsConnected Ω) (hU : IsOpen U)
    (hUc : IsPreconnected U) (hloc : IsLocallyConnectedAtFrontier Ω) {u : X} (hu : u ∈ Ω ∩ U)
    (hne : ¬ U ⊆ Ω) :
    ∃ C, IsOpen C ∧ C ⊆ U ∧ Ω ⊂ Ω ∪ C ∧ IsConnected (Ω ∪ C) ∧
      C ∩ Ω ⊆ connectedComponentIn (Ω ∩ U) u := by
  obtain ⟨q, hqU, hqfr, hqcl⟩ :=
    exists_mem_frontier_closure_connectedComponentIn hΩ hU hUc hu hne
  have hqΩ : q ∉ Ω := by rw [hΩ.frontier_eq] at hqfr; exact hqfr.2
  obtain ⟨V, hVo, hqV, hVU, hVc⟩ := hloc q hqfr U (hU.mem_nhds hqU)
  obtain ⟨w, hwV, hwW⟩ := mem_closure_iff.1 hqcl V hVo hqV
  have hwΩ : w ∈ Ω := (connectedComponentIn_subset _ _ hwW).1
  have hVW : V ∩ Ω ⊆ connectedComponentIn (Ω ∩ U) u := by
    rw [connectedComponentIn_eq hwW]
    exact hVc.subset_connectedComponentIn ⟨hwV, hwΩ⟩ fun p hp => ⟨hp.2, hVU hp.1⟩
  set C := connectedComponentIn V q
  have hCV : C ⊆ V := connectedComponentIn_subset _ _
  have hqC : q ∈ C := mem_connectedComponentIn hqV
  have hCo : IsOpen C := hVo.connectedComponentIn
  obtain ⟨v, hvC, hvΩ⟩ :=
    mem_closure_iff.1 (frontier_subset_closure hqfr) C hCo hqC
  refine ⟨C, hCo, hCV.trans hVU, (ssubset_iff_of_subset subset_union_left).2
    ⟨q, Or.inr hqC, hqΩ⟩, hΩc.union ⟨v, hvΩ, hvC⟩ ⟨⟨q, hqC⟩, isPreconnected_connectedComponentIn⟩,
    fun p hp => hVW ⟨hCV hp.1, hp.2⟩⟩

/-- The frontier of a component of an open set lies in the frontier of the set. -/
theorem frontier_connectedComponentIn_subset [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) (y : X) :
    frontier (connectedComponentIn U y) ⊆ frontier U := by
  intro z hz
  have hA : IsOpen (connectedComponentIn U y) := hU.connectedComponentIn
  have hzcl : z ∈ closure U := closure_mono (connectedComponentIn_subset U y) hz.1
  rw [hU.frontier_eq]
  refine ⟨hzcl, fun hzU => ?_⟩
  have hB : IsOpen (connectedComponentIn U z) := hU.connectedComponentIn
  obtain ⟨w, hwB, hwA⟩ := mem_closure_iff.1 hz.1 _ hB (mem_connectedComponentIn hzU)
  have h1 : connectedComponentIn U z = connectedComponentIn U w :=
    connectedComponentIn_eq hwB
  have h2 : connectedComponentIn U y = connectedComponentIn U w :=
    connectedComponentIn_eq hwA
  have hzA : z ∈ connectedComponentIn U y := by
    rw [h2, ← h1]; exact mem_connectedComponentIn hzU
  have h := hz.2
  rw [hA.interior_eq] at h
  exact h hzA

end ClassicalAnalysis
