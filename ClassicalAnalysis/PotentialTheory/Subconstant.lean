/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.Normed.Group.Continuity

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

/-- **The hull is relatively closed** for a family of functions continuous on the open `Ω`: a
point of `Ω` in its closure lies in it. -/
theorem familyConvexHull_of_mem_closure [TopologicalSpace X] {Ω : Set X} (hΩ : IsOpen Ω)
    {F : Set (X → V)} (hF : ∀ f ∈ F, ContinuousOn f Ω) {K : Set X} {q : X} (hq : q ∈ Ω)
    (hcl : q ∈ closure (familyConvexHull Ω F K)) : q ∈ familyConvexHull Ω F K := by
  refine ⟨hq, fun f hf => ?_⟩
  have hcq : ContinuousAt (fun r => ((‖f r‖₊ : NNReal) : ENNReal)) q :=
    ENNReal.continuous_coe.continuousAt.comp
      (continuous_nnNorm.continuousAt.comp ((hF f hf).continuousAt (hΩ.mem_nhds hq)))
  have hne : (𝓝[familyConvexHull Ω F K] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  refine le_of_tendsto (hcq.tendsto.mono_left (nhdsWithin_le_nhds (s := familyConvexHull Ω F K)))
    ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using hr.2 f hf

/-- **`F`-convexity** [BPdom, Definition 2.12]: every compact `K ⊆ Ω` has a compact `F`-convex
hull. -/
def IsFamilyConvex [TopologicalSpace X] (Ω : Set X) (F : Set (X → V)) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → IsCompact (familyConvexHull Ω F K)

/-- **[BPdom, Proposition 2.13 (i)]**: an `F`-convex `Ω` is `F'`-convex for `F' ⊇ F`, the
members of `F'` continuous on the open `Ω`. -/
theorem IsFamilyConvex.mono [TopologicalSpace X] [T2Space X] {Ω : Set X} (hΩ : IsOpen Ω)
    {F F' : Set (X → V)} (h : IsFamilyConvex Ω F) (hFF : F ⊆ F')
    (hF' : ∀ f ∈ F', ContinuousOn f Ω) : IsFamilyConvex Ω F' := by
  intro K hKΩ hK
  have hsub := familyConvexHull_anti hFF K (Ω := Ω)
  refine (h K hKΩ hK).of_isClosed_subset (isClosed_of_closure_subset fun q hq => ?_) hsub
  have hq' : q ∈ familyConvexHull Ω F K :=
    closure_minimal hsub (h K hKΩ hK).isClosed hq
  exact familyConvexHull_of_mem_closure hΩ hF' hq'.1 hq

/-- **[BPdom, Proposition 2.13 (ii)]**: an `F`-convex `Ω` is `F'`-convex for `F'` dense in `F`
(each `f ∈ F` is uniformly approximated on each compact `K ⊆ Ω` by members of `F'`), the members
of `F'` continuous on the open `Ω`. -/
theorem IsFamilyConvex.of_dense [TopologicalSpace X] [T2Space X] {Ω : Set X} (hΩ : IsOpen Ω)
    {F F' : Set (X → V)} (h : IsFamilyConvex Ω F)
    (hdense : ∀ f ∈ F, ∀ K ⊆ Ω, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ f' ∈ F', ∀ p ∈ K, ‖f' p - f p‖ < ε)
    (hF' : ∀ f ∈ F', ContinuousOn f Ω) : IsFamilyConvex Ω F' := by
  intro K hKΩ hK
  have hsub : familyConvexHull Ω F' K ⊆ familyConvexHull Ω F K := by
    intro p hp
    refine ⟨hp.1, fun f hf => ?_⟩
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨f', hf', hclose⟩ := hdense f hf (insert p K) (insert_subset hp.1 hKΩ)
      (hK.insert p) (ε / 2) (by positivity)
    have hle : ∀ q ∈ insert p K, (‖f q‖₊ : ENNReal) ≤ ‖f' q‖₊ + ((ε / 2 : NNReal) : ENNReal) ∧
        (‖f' q‖₊ : ENNReal) ≤ ‖f q‖₊ + ((ε / 2 : NNReal) : ENNReal) := by
      intro q hq
      have h1 := hclose q hq
      constructor
      · rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add,
          coe_nnNorm, coe_nnNorm, NNReal.coe_div]
        have := norm_sub_norm_le (f q) (f' q)
        rw [norm_sub_rev] at this
        push_cast; linarith
      · rw [← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_add,
          coe_nnNorm, coe_nnNorm, NNReal.coe_div]
        have := norm_sub_norm_le (f' q) (f q)
        push_cast; linarith
    calc (‖f p‖₊ : ENNReal) ≤ ‖f' p‖₊ + ((ε / 2 : NNReal) : ENNReal) :=
          (hle p (mem_insert p K)).1
      _ ≤ (⨆ q ∈ K, (‖f' q‖₊ : ENNReal)) + ((ε / 2 : NNReal) : ENNReal) := by
          gcongr; exact hp.2 f' hf'
      _ ≤ (⨆ q ∈ K, (‖f q‖₊ : ENNReal)) + ((ε / 2 : NNReal) : ENNReal) +
            ((ε / 2 : NNReal) : ENNReal) :=
          add_le_add (iSup₂_le fun q hq => (hle q (mem_insert_of_mem p hq)).2.trans
            (add_le_add (le_iSup₂ (f := fun q (_ : q ∈ K) => (‖f q‖₊ : ENNReal)) q hq) le_rfl))
            le_rfl
      _ = (⨆ q ∈ K, (‖f q‖₊ : ENNReal)) + ε := by
          rw [add_assoc, ← ENNReal.coe_add, add_halves]
  exact (h K hKΩ hK).of_isClosed_subset (isClosed_of_closure_subset fun q hq =>
    familyConvexHull_of_mem_closure hΩ hF'
      (closure_minimal hsub (h K hKΩ hK).isClosed hq).1 hq) hsub

/-- **The hull is relatively closed in `Ω`** [DBP, Proposition 3.2 (i)], for a family of
functions continuous on the open `Ω`: `K̂(F) = Ω ∩ C` with `C` closed. -/
theorem exists_isClosed_familyConvexHull_eq_inter_of_continuousOn [TopologicalSpace X]
    {Ω : Set X} (hΩ : IsOpen Ω) {F : Set (X → V)} (hF : ∀ f ∈ F, ContinuousOn f Ω) (K : Set X) :
    ∃ C, IsClosed C ∧ familyConvexHull Ω F K = Ω ∩ C :=
  ⟨closure (familyConvexHull Ω F K), isClosed_closure, Subset.antisymm
    (fun _ hp => ⟨hp.1, subset_closure hp⟩)
    fun _ hp => familyConvexHull_of_mem_closure hΩ hF hp.1 hp.2⟩

/-- **`sup_K |f| = sup_{K̂(F)} |f|`** for `f ∈ F` and `K ⊆ Ω` [DBP, Proposition 3.2 (ii)]. -/
theorem iSup_familyConvexHull {Ω : Set X} {F : Set (X → V)} {K : Set X} (hK : K ⊆ Ω)
    {f : X → V} (hf : f ∈ F) :
    ⨆ q ∈ familyConvexHull Ω F K, (‖f q‖₊ : ENNReal) = ⨆ q ∈ K, (‖f q‖₊ : ENNReal) :=
  le_antisymm (iSup₂_le fun _ hq => hq.2 f hf)
    (iSup₂_le fun q hq => le_iSup₂ (f := fun q (_ : q ∈ familyConvexHull Ω F K) =>
      (‖f q‖₊ : ENNReal)) q (subset_familyConvexHull F hK hq))

/-- A bound `|f| ≤ M` on `K` holds on `K̂(F)`, for `f ∈ F`. -/
theorem norm_le_of_mem_familyConvexHull {Ω : Set X} {F : Set (X → V)} {K : Set X} {p : X}
    (hp : p ∈ familyConvexHull Ω F K) {f : X → V} (hf : f ∈ F) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ q ∈ K, ‖f q‖ ≤ M) : ‖f p‖ ≤ M := by
  set B : NNReal := ⟨M, hM0⟩
  have h3 : (⨆ q ∈ K, (‖f q‖₊ : ENNReal)) ≤ (B : ENNReal) :=
    iSup₂_le fun q hq => by
      rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]; exact hM q hq
  have h4 := (hp.2 f hf).trans h3
  rwa [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at h4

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
