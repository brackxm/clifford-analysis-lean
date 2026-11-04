/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Subconstant functions and convex hulls with respect to a family

[BPdom, §§2.1, 3.1]. For a family `F` of functions on `Ω` with values in a normed space, the
**`F`-convex hull** of `K ⊆ Ω` is `K̂(F) = {p ∈ Ω : |f(p)| ≤ sup_K |f| for all f ∈ F}`
(`familyConvexHull`, [BPdom, Definition 2.5]), the supremum taken in `ℝ≥0∞`; it contains `K`, is
idempotent and decreases as `F` grows (`subset_familyConvexHull`,
`familyConvexHull_familyConvexHull`, `familyConvexHull_anti`, [BPdom, Proposition 2.6 (iii)–(v)]).

A function `g : ω → ℝ ∪ {−∞}` is **subconstant** in `ω` (`IsSubconstantOn`) if it
is upper semicontinuous and, for each compact `K ⊆ ω` and each real `M`, `g < M` on `∂K` implies
`g < M` on `K`: it behaves with respect to constants as a subharmonic function does with respect
to harmonic ones. Values are taken in `EReal`.

* An upper semicontinuous `g` is subconstant iff `sup_K g = sup_{∂K} g` for every compact `K ⊆ ω`
  (`isSubconstantOn_iff_sSup_image_eq`, [BPdom, Proposition 3.4]).
* **Plurisubconstant functions** of two variables (`IsPlurisubconstantOn`,
  [BPdom, Definition 3.5]).
* The pointwise limit of a decreasing sequence of subconstant functions is subconstant
  (`IsSubconstantOn.of_antitone_tendsto`, [BPdom, Proposition 3.3]): on the compact `∂K` one
  member is already `< M`, by upper semicontinuity and compactness.

The paper's own statements: `Literature/BrackxPincket1985BiregularDomains.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

namespace ClassicalAnalysis

/-! ## Convex hulls with respect to a family -/

section Hull

variable {X V : Type*} [SeminormedAddCommGroup V]

/-- **The `F`-convex hull** `K̂(F) = {p ∈ Ω : |f(p)| ≤ sup_K |f|, f ∈ F}`
[BPdom, Definition 2.5]. -/
def familyConvexHull (Ω : Set X) (F : Set (X → V)) (K : Set X) : Set X :=
  {p | p ∈ Ω ∧ ∀ f ∈ F, (‖f p‖₊ : ENNReal) ≤ ⨆ q ∈ K, (‖f q‖₊ : ENNReal)}

/-- **[BPdom, Proposition 2.6 (iii)]**: `K ⊆ K̂(F)`. -/
theorem subset_familyConvexHull {Ω : Set X} (F : Set (X → V)) {K : Set X} (hK : K ⊆ Ω) :
    K ⊆ familyConvexHull Ω F K := fun p hp =>
  ⟨hK hp, fun f _ => le_iSup₂ (f := fun q (_ : q ∈ K) => (‖f q‖₊ : ENNReal)) p hp⟩

/-- **[BPdom, Proposition 2.6 (iv)]**: `(K̂(F))^(F) = K̂(F)`. -/
theorem familyConvexHull_familyConvexHull {Ω : Set X} (F : Set (X → V)) (K : Set X) :
    familyConvexHull Ω F (familyConvexHull Ω F K) = familyConvexHull Ω F K := by
  refine Subset.antisymm (fun p hp => ⟨hp.1, fun f hf => (hp.2 f hf).trans ?_⟩)
    (subset_familyConvexHull F fun p hp => hp.1)
  exact iSup₂_le fun q hq => hq.2 f hf

/-- **[BPdom, Proposition 2.6 (v)]**: if `F₁ ⊆ F₂` then `K̂(F₂) ⊆ K̂(F₁)`. -/
theorem familyConvexHull_anti {Ω : Set X} {F₁ F₂ : Set (X → V)} (h : F₁ ⊆ F₂) (K : Set X) :
    familyConvexHull Ω F₂ K ⊆ familyConvexHull Ω F₁ K := fun _ hp =>
  ⟨hp.1, fun f hf => hp.2 f (h hf)⟩

end Hull

/-! ## Subconstant functions -/

variable {E : Type*} [TopologicalSpace E]

/-- **Subconstant functions** [BPdom, Definition 3.1]. -/
def IsSubconstantOn (g : E → EReal) (w : Set E) : Prop :=
  UpperSemicontinuousOn g w ∧ ∀ K ⊆ w, IsCompact K → ∀ M : ℝ,
    (∀ x ∈ frontier K, g x < M) → ∀ x ∈ K, g x < M

/-- **[BPdom, Proposition 3.4]**: an upper semicontinuous `g` is subconstant in `ω` iff
`sup_K g = sup_{∂K} g` for every compact `K ⊆ ω`. -/
theorem isSubconstantOn_iff_sSup_image_eq [T2Space E] {g : E → EReal} {w : Set E}
    (hg : UpperSemicontinuousOn g w) :
    IsSubconstantOn g w ↔ ∀ K ⊆ w, IsCompact K → sSup (g '' K) = sSup (g '' frontier K) := by
  constructor
  · intro h K hKw hK
    have hfr : frontier K ⊆ K := hK.isClosed.frontier_subset
    refine le_antisymm ?_ (sSup_le_sSup (image_mono hfr))
    by_contra hlt
    push Not at hlt
    obtain ⟨M, hM1, hM2⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hK' := h.2 K hKw hK M fun x hx => (le_sSup (mem_image_of_mem g hx)).trans_lt hM1
    refine (not_le.2 hM2) (sSup_le ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact (hK' x hx).le
  · intro h
    refine ⟨hg, fun K hKw hK M hM x hx => ?_⟩
    have hfr : frontier K ⊆ K := hK.isClosed.frontier_subset
    have hsup : sSup (g '' frontier K) < M := by
      rcases (frontier K).eq_empty_or_nonempty with he | hne
      · rw [he, image_empty, sSup_empty]
        exact EReal.bot_lt_coe M
      obtain ⟨a, ha, hmax⟩ := (hg.mono (hfr.trans hKw)).exists_isMaxOn hne
        (hK.of_isClosed_subset isClosed_frontier hfr)
      refine (sSup_le ?_).trans_lt (hM a ha)
      rintro _ ⟨y, hy, rfl⟩
      exact hmax hy
    rw [← h K hKw hK] at hsup
    exact (le_sSup (mem_image_of_mem g hx)).trans_lt hsup

/-- **[BPdom, Proposition 3.3]**: the pointwise limit of a decreasing sequence of subconstant
functions in `ω` is subconstant in `ω`. -/
theorem IsSubconstantOn.of_antitone_tendsto [T2Space E] {g : ℕ → E → EReal} {f : E → EReal}
    {w : Set E}
    (hg : ∀ k, IsSubconstantOn (g k) w) (hanti : ∀ x, Antitone fun k => g k x)
    (hlim : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (f x))) : IsSubconstantOn f w := by
  have hinf : ∀ x, f x = ⨅ k, g k x := fun x =>
    tendsto_nhds_unique (hlim x) (tendsto_atTop_iInf (hanti x))
  have husc : UpperSemicontinuousOn f w := by
    have h := upperSemicontinuousOn_iInf fun k => (hg k).1
    have hf : f = fun x => ⨅ k, g k x := funext hinf
    rw [hf]
    exact h
  refine ⟨husc, fun K hKw hK M hM x hx => ?_⟩
  have hfr : frontier K ⊆ K := hK.isClosed.frontier_subset
  have hfrc : IsCompact (frontier K) := hK.of_isClosed_subset isClosed_frontier hfr
  choose v hvc hv using fun k => (upperSemicontinuousOn_iff_preimage_Ici.1 (hg k).1) (M : EReal)
  have hmem : ∀ k, ∀ y ∈ frontier K, y ∈ v k ↔ (M : EReal) ≤ g k y := fun k y hy => by
    have h := Set.ext_iff.1 (hv k) y
    simp only [mem_inter_iff, mem_preimage, mem_Ici] at h
    have hyw : y ∈ w := hKw (hfr hy)
    exact ⟨fun h' => (h.2 ⟨hyw, h'⟩).2, fun h' => (h.1 ⟨hyw, h'⟩).2⟩
  obtain ⟨k, hk⟩ : ∃ k, ∀ y ∈ frontier K, g k y < M := by
    by_contra hcon
    push Not at hcon
    have hne : ∀ k, (frontier K ∩ v k).Nonempty := fun k => by
      obtain ⟨y, hy, hyk⟩ := hcon k
      exact ⟨y, hy, (hmem k y hy).2 hyk⟩
    obtain ⟨y, hy⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun k => frontier K ∩ v k)
      (fun k y hy => ⟨hy.1, (hmem k y hy.1).2 ((((hmem (k + 1) y hy.1).1 hy.2)).trans
        (hanti y (Nat.le_succ k)))⟩) hne (hfrc.inter_right (hvc 0))
      (fun k => isClosed_frontier.inter (hvc k))
    have hy' := mem_iInter.1 hy
    have hf : (M : EReal) ≤ f y := by
      rw [hinf]
      exact le_iInf fun k => (hmem k y (hy' k).1).1 (hy' k).2
    exact (not_lt.2 hf) (hM y (hy' 0).1)
  have hK' := (hg k).2 K hKw hK M hk x hx
  rw [hinf]
  exact (iInf_le _ k).trans_lt hK'

/-- **Plurisubconstant functions** [BPdom, Definition 3.5]: upper semicontinuous in `Ω`, and
subconstant in `x` on every `U_y` and in `y` on every `V_x`. -/
def IsPlurisubconstantOn {Y : Type*} [TopologicalSpace Y] (f : E × Y → EReal) (Ω : Set (E × Y)) :
    Prop :=
  UpperSemicontinuousOn f Ω ∧ (∀ y, IsSubconstantOn (fun x => f (x, y)) {x | (x, y) ∈ Ω}) ∧
    ∀ x, IsSubconstantOn (fun y => f (x, y)) {y | (x, y) ∈ Ω}

end ClassicalAnalysis
