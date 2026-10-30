/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.IndependentProofs.Polarization.FueterContextRelabel

/-!
# The positional expansion of the Dirac operator on a Fueter word

This file supplies the theorem audit part 8 records as missing, and on which the whole context
sub-layer depends for its meaning (`P2`, `P7`, `P8`).

`CK/Symmetrized.lean` proves the right-product rule

`D (F zᵢ) = (D F) zᵢ + [eᵢ, F]`

and promises, at `ckGeneratorCommutator_ckFueterWordProduct_cons`, that "iteration gives one
term for each letter".  That iteration is carried out here rather than left as a recursion:
`ckGeneratorCommutator_ckFueterWordProduct_expansion` states the closed sum over positions,

`[eᵢ, W(l)] = ∑_p W(l_{<p}) [eᵢ, z_{l_p}] W(l_{>p})`,

with `W` the ordered ambient Fueter word product.  This is the *single*-letter expansion; the
pair expansion that identifies `ckDirac (ckFueterSymmetrizedSum l)` with the context sum is
built on it.

## Closing `P2`

`P2` asks for

`ckDirac (ckFueterSymmetrizedSum l) = ckFueterPairContextsSum (ckFueterPermutationPairContexts l)`.

`ckDirac` is linear and both sides run over `l.permutations`, so it reduces to a **per-word**
identity, `ckDirac (W m) = ckFueterPairContextsSum (ckFueterPairContexts m)`.

The per-word identity wants induction, and the two sides recursed in opposite directions.
`ckDirac_mul_ckFueterVariable` peels a word from the **right** — it is the only clean product
rule, and `IndependentProofs/Polarization/FueterPairContexts.lean`'s docstring records why the left-recursive
formula a reader expects is false in degree two — while `ckFueterPairContexts` recurses on
`cons`, from the **left**.

Turning the enumeration around is what this file does.  The splits `u ++ c :: v = m` are
isolated as `ckPairSplits`, where the combinatorics actually happens; `ckPairSplits_concat` is
its right-append lemma, and `ckFueterPairContexts_concat_perm` lifts it to contexts.  That lift
holds **only up to permutation** — see its docstring for the element that moves — which suffices
because `ckFueterPairContextsSum_concat` pushes it straight through the sum.  The induction then
matches the two halves: `ckDirac (W m) · z_b` against the old contexts with `b` joining each
trailing block, and `[e_b, W m]` against the new contexts ending at `b`.

## What this makes true

`FueterContextRelabel.lean` proves the context obstruction sum vanishes; until this file, the
identification of that sum with the Dirac image was stated nowhere (audit finding `P2`).
`ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum` supplies it, and
`ckDirac_ckFueterSymmetrizedSum_of_context` draws the conclusion: the context-swap involution
now discharges monogenicity on its own.

**The independence is structural.** Neither `CK/SymmetrizedGeneral.lean`, which holds the
original proof `ckDirac_ckFueterSymmetrizedSum`, nor `IndependentProofs/Polarization/Monogenicity.lean`, which
holds `ckDirac_ckFueterSymmetrizedSum_of_polarization`, is among this module's transitive
imports, so this proof cannot appeal to either.  The route through the context-swap involution is
a third proof of monogenicity, independent of the other two.  As a separate check, the proof
term of `ckDirac_ckFueterSymmetrizedSum_of_context`, theorem bodies included, was walked
transitively on 2026-09-22 (13,640 constants) and contains none of those theorems nor
`ckFueter_positionalPolarization_eq_symmetrizedSum`; the same walk finds the three proofs
pairwise independent.  The import argument is the durable one, since it holds for as long as
this file's `import` line does.

One thing this file does *not* need is the positional expansion at its top: the commutator half
is proved by `cons` induction directly against `ckGeneratorCommutator_ckFueterWordProduct_cons`.
`ckGeneratorCommutator_ckFueterWordProduct_expansion` is kept because it is what audit part 8
records as promised-but-never-written at `CK/Symmetrized.lean`, and it stands on that merit.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- **The commutator of a generator with an ordered Fueter word, expanded.**

One term per letter: the letter at position `p` is replaced by the commutator `[eᵢ, z_{l_p}]`,
with the letters before and after it left as ordered word products.  This is the closed form of
the recursion `ckGeneratorCommutator_ckFueterWordProduct_cons`, and it is what lets the Dirac
operator on a Fueter word be written as a sum over *positions* rather than as an unexpanded
recursion. -/
theorem ckGeneratorCommutator_ckFueterWordProduct_expansion
    {n : ℕ} (i : Fin n) (l : List (Fin n)) :
    ckGeneratorCommutator i (ckFueterWordProduct l) =
      ∑ p : Fin l.length,
        ckFueterWordProduct (l.take p) *
          ckGeneratorCommutator i (ckFueterVariable (l.get p)) *
          ckFueterWordProduct (l.drop (p + 1)) := by
  induction l with
  | nil => simp [ckFueterWordProduct, ckGeneratorCommutator_one]
  | cons j t ih =>
      rw [ckGeneratorCommutator_ckFueterWordProduct_cons, ih]
      conv_rhs => simp only [List.length_cons, Fin.sum_univ_succ]
      congr 1
      · simp
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [ckFueterWordProduct_cons, mul_assoc]

/-! ### Single splits of a word

`ckFueterPairContexts` is built from the enumeration of splits `u ++ c :: v = m`, wrapped twice:
once anchoring the first marked letter at the head, once pairing every letter with a fixed
second one.  Isolating that enumeration is what makes the right-append lemma tractable — both
wrappers inherit it. -/

/-- All ways of writing `m = u ++ c :: v`, as the triple `(u, c, v)`. -/
def ckPairSplits {n : ℕ} (m : List (Fin n)) :
    List (List (Fin n) × Fin n × List (Fin n)) :=
  (m.inits.zip m.tails).filterMap fun p =>
    match p.2 with
    | [] => none
    | c :: v => some (p.1, c, v)

theorem ckPairSplits_nil {n : ℕ} :
    ckPairSplits ([] : List (Fin n)) = [] := by
  simp [ckPairSplits]

/-- Splitting a `cons`: either the head is the marked letter, or the split lies in the tail with
the head carried into the prefix. -/
theorem ckPairSplits_cons {n : ℕ} (a : Fin n) (m : List (Fin n)) :
    ckPairSplits (a :: m) =
      ([], a, m) :: (ckPairSplits m).map (fun q => (a :: q.1, q.2.1, q.2.2)) := by
  simp only [ckPairSplits, List.inits_cons, List.tails_cons, List.zip_cons_cons,
    List.filterMap_cons, List.zip_map_left, List.filterMap_map, List.map_filterMap,
    Function.comp_def]
  refine congrArg _ (congrFun (congrArg _ ?_) _)
  funext p
  obtain ⟨u, r⟩ := p
  cases r <;> simp

/-- **Splitting a right append.** Either the split lies in `m`, with `b` joining its suffix, or
the marked letter *is* `b`, with all of `m` as prefix and nothing after. -/
theorem ckPairSplits_concat {n : ℕ} (m : List (Fin n)) (b : Fin n) :
    ckPairSplits (m ++ [b]) =
      (ckPairSplits m).map (fun q => (q.1, q.2.1, q.2.2 ++ [b])) ++ [(m, b, [])] := by
  induction m with
  | nil => simp [ckPairSplits_cons, ckPairSplits_nil]
  | cons a t ih =>
      rw [List.cons_append, ckPairSplits_cons, ih, ckPairSplits_cons]
      simp [List.map_map, Function.comp_def]

/-! ### The right-append lemma for pair contexts

The four wrappers below are the maps that relate the context enumeration of `l ++ [b]` to that
of `l`.  They are named rather than inlined because each appears in a statement. -/

/-- Append a letter to the trailing block of a pair context. -/
def ckContextExtend {n : ℕ} (b : Fin n) : (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) → (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))
  | (u, c, v, d, w) => (u, c, v, d, w ++ [b])

/-- Prepend a letter to the leading block of a pair context. -/
def ckContextPrepend {n : ℕ} (a : Fin n) : (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) → (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))
  | (u, c, v, d, w) => (a :: u, c, v, d, w)

/-- The context pairing a head letter `a` with a later letter, read off a split of the tail. -/
def ckContextOfHeadSplit {n : ℕ} (a : Fin n) : (List (Fin n) × Fin n × List (Fin n)) → (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))
  | (u, c, v) => ([], a, u, c, v)

/-- The context pairing a letter of `m` with a letter appended after all of `m`. -/
def ckContextOfTailSplit {n : ℕ} (b : Fin n) : (List (Fin n) × Fin n × List (Fin n)) → (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))
  | (u, c, v) => (u, c, v, b, [])

/-- `ckFueterPairContexts` on a `cons`, with its head block rewritten through `ckPairSplits`. -/
theorem ckFueterPairContexts_cons_eq_ckPairSplits {n : ℕ} (a : Fin n) (l : List (Fin n)) :
    ckFueterPairContexts (a :: l) =
      (ckPairSplits l).map (ckContextOfHeadSplit a) ++
        (ckFueterPairContexts l).map (ckContextPrepend a) := by
  rw [ckFueterPairContexts]
  congr 1
  rw [ckPairSplits, List.map_filterMap]
  refine congrFun (congrArg _ ?_) _
  funext p
  obtain ⟨u, r⟩ := p
  cases r <;> simp [ckContextOfHeadSplit]

/-- **The right-append lemma for pair contexts.**

Appending a letter `b` to `l` produces exactly two kinds of pair context: those already present
in `l`, with `b` joining the trailing block, and one new context for every split of `l`, pairing
each letter of `l` with `b` and leaving nothing after it.

This is a *permutation*, not a list equality, and in general it cannot be strengthened to one:
the context pairing the head letter of `l` with `b` is emitted by the head block on the left but
sits after the whole extended block on the right.  The two sides are the same multiset with one
element in a different place.  The displacement needs a nonempty extended block, which first
happens at length three, so for `l.length ≤ 2` the two sides *are* equal;
`ckFueterPairContexts_concat_ne_append_witness` shows the failure at length three.  Since the
only consumer is `ckFueterPairContextsSum`, a sum over the list, permutation is exactly as much
as is needed. -/
theorem ckFueterPairContexts_concat_perm {n : ℕ} (l : List (Fin n)) (b : Fin n) :
    List.Perm (ckFueterPairContexts (l ++ [b]))
      ((ckFueterPairContexts l).map (ckContextExtend b) ++
        (ckPairSplits l).map (ckContextOfTailSplit b)) := by
  induction l with
  | nil => simp [ckFueterPairContexts, ckPairSplits_nil]
  | cons a t ih =>
      rw [List.cons_append, ckFueterPairContexts_cons_eq_ckPairSplits]
      refine List.Perm.trans (List.Perm.append_left _ (ih.map (ckContextPrepend a))) ?_
      rw [ckPairSplits_concat, ckFueterPairContexts_cons_eq_ckPairSplits a t, ckPairSplits_cons]
      simp only [List.map_append, List.map_map, List.map_cons, Function.comp_def,
        ckContextExtend, ckContextPrepend, ckContextOfHeadSplit, ckContextOfTailSplit,
        List.append_assoc, List.map_nil, List.nil_append, List.cons_append]
      exact List.Perm.append_left _ List.perm_middle.symm

/-- **Witness: the right-append lemma is not a list equality.** At length three the context
pairing the head letter with the appended one is displaced past the extended block, so the
`List.Perm` in `ckFueterPairContexts_concat_perm` cannot be replaced by `=`.  At lengths up to
two it could be; this is the shortest word where it cannot. -/
theorem ckFueterPairContexts_concat_ne_append_witness :
    ckFueterPairContexts (([0, 1, 2] : List (Fin 4)) ++ [3]) ≠
      (ckFueterPairContexts [0, 1, 2]).map (ckContextExtend 3) ++
        (ckPairSplits [0, 1, 2]).map (ckContextOfTailSplit 3) := by
  decide

/-- **The context sum splits under a right append.**

The permutation above, pushed through the obstruction sum.  This is the form the per-word
identity consumes: the first summand is what the inductive hypothesis supplies, the second is
what the pairs ending at `b` contribute, and `ckDirac_mul_ckFueterVariable` peels the word on
the other side in exactly the same two pieces. -/
theorem ckFueterPairContextsSum_concat {n : ℕ} (l : List (Fin n)) (b : Fin n) :
    ckFueterPairContextsSum (ckFueterPairContexts (l ++ [b])) =
      ckFueterPairContextsSum ((ckFueterPairContexts l).map (ckContextExtend b)) +
        ckFueterPairContextsSum ((ckPairSplits l).map (ckContextOfTailSplit b)) := by
  unfold ckFueterPairContextsSum
  rw [((ckFueterPairContexts_concat_perm l b).map ckFueterPairContextObstruction).sum_eq,
    List.map_append, List.sum_append]

/-! ### The per-word identity

`ckDirac` of an ordered Fueter word is exactly the sum of its pair obstructions.  The induction
is on the right, matching `ckDirac_mul_ckFueterVariable`; the enumeration is brought to that
side by `ckFueterPairContextsSum_concat` above. -/

@[simp]
theorem ckFueterPairContextsSum_nil {n : ℕ} :
    ckFueterPairContextsSum ([] : List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))) = 0 := rfl

theorem ckFueterPairContextsSum_cons {n : ℕ} (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) (L : List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))) :
    ckFueterPairContextsSum (q :: L) =
      ckFueterPairContextObstruction q + ckFueterPairContextsSum L := rfl

/-- Extending the trailing block multiplies the obstruction on the right. -/
theorem ckFueterPairContextObstruction_ckContextExtend {n : ℕ} (b : Fin n) (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    ckFueterPairContextObstruction (ckContextExtend b q) =
      ckFueterPairContextObstruction q * ckFueterVariable b := by
  obtain ⟨u, c, v, d, w⟩ := q
  simp only [ckContextExtend, ckFueterPairContextObstruction, ckFueterPairObstruction,
    ckFueterWordProduct_concat, mul_assoc]

/-- Prepending to the leading block multiplies the obstruction on the left. -/
theorem ckFueterPairContextObstruction_ckContextPrepend {n : ℕ} (a : Fin n) (q : List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n)) :
    ckFueterPairContextObstruction (ckContextPrepend a q) =
      ckFueterVariable a * ckFueterPairContextObstruction q := by
  obtain ⟨u, c, v, d, w⟩ := q
  simp only [ckContextPrepend, ckFueterPairContextObstruction, ckFueterPairObstruction,
    ckFueterWordProduct_cons, mul_assoc]

theorem ckFueterPairContextsSum_map_ckContextExtend {n : ℕ} (b : Fin n) (L : List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))) :
    ckFueterPairContextsSum (L.map (ckContextExtend b)) =
      ckFueterPairContextsSum L * ckFueterVariable b := by
  induction L with
  | nil => simp
  | cons q t ih =>
      rw [List.map_cons, ckFueterPairContextsSum_cons, ckFueterPairContextsSum_cons, ih,
        ckFueterPairContextObstruction_ckContextExtend, add_mul]

theorem ckFueterPairContextsSum_map_ckContextPrepend {n : ℕ} (a : Fin n) (L : List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))) :
    ckFueterPairContextsSum (L.map (ckContextPrepend a)) =
      ckFueterVariable a * ckFueterPairContextsSum L := by
  induction L with
  | nil => simp
  | cons q t ih =>
      rw [List.map_cons, ckFueterPairContextsSum_cons, ckFueterPairContextsSum_cons, ih,
        ckFueterPairContextObstruction_ckContextPrepend, mul_add]

/-- **The pairs ending at a fixed later letter reassemble the generator commutator.**

This is the half of the per-word identity that the appended letter contributes.  It is proved
by `cons` induction directly against `ckGeneratorCommutator_ckFueterWordProduct_cons`, which is
why the positional expansion at the top of this file is *not* needed for `P2`. -/
theorem ckFueterPairContextsSum_map_ckContextOfTailSplit {n : ℕ}
    (b : Fin n) (m : List (Fin n)) :
    ckFueterPairContextsSum ((ckPairSplits m).map (ckContextOfTailSplit b)) =
      ckGeneratorCommutator b (ckFueterWordProduct m) := by
  induction m with
  | nil => simp [ckPairSplits_nil, ckGeneratorCommutator_one]
  | cons a t ih =>
      have hmap :
          ((ckPairSplits t).map (fun q => (a :: q.1, q.2.1, q.2.2))).map
              (ckContextOfTailSplit b) =
            ((ckPairSplits t).map (ckContextOfTailSplit b)).map (ckContextPrepend a) := by
        simp [List.map_map, Function.comp_def, ckContextOfTailSplit, ckContextPrepend]
      rw [ckPairSplits_cons, List.map_cons, hmap, ckFueterPairContextsSum_cons,
        ckFueterPairContextsSum_map_ckContextPrepend, ih,
        ckGeneratorCommutator_ckFueterWordProduct_cons]
      congr 1
      show ckFueterPairObstruction [] a t b [] = _
      rw [ckFueterPairObstruction]
      simp

/-- **`P2`, per word.** The Dirac operator applied to an ordered Fueter word is the sum of the
pair obstructions of its contexts. -/
theorem ckDirac_ckFueterWordProduct {n : ℕ} (m : List (Fin n)) :
    ckDirac (ckFueterWordProduct m) =
      ckFueterPairContextsSum (ckFueterPairContexts m) := by
  induction m using List.reverseRecOn with
  | nil => simp [ckDirac_one, ckFueterPairContexts]
  | append_singleton l b ih =>
      rw [ckFueterWordProduct_concat, ckDirac_mul_ckFueterVariable, ih,
        ckFueterPairContextsSum_concat, ckFueterPairContextsSum_map_ckContextExtend,
        ckFueterPairContextsSum_map_ckContextOfTailSplit]

/-! ### `P2`, and the identification the context route was missing -/

theorem ckFueterPairContextsSum_append {n : ℕ} (A B : List (List (Fin n) × Fin n × List (Fin n) × Fin n × List (Fin n))) :
    ckFueterPairContextsSum (A ++ B) =
      ckFueterPairContextsSum A + ckFueterPairContextsSum B := by
  unfold ckFueterPairContextsSum
  rw [List.map_append, List.sum_append]

/-- The per-word identity, summed over any list of words. -/
theorem ckDirac_sum_map_ckFueterWordProduct {n : ℕ} (ws : List (List (Fin n))) :
    ckDirac ((ws.map ckFueterWordProduct).sum) =
      ckFueterPairContextsSum (ws.flatMap ckFueterPairContexts) := by
  induction ws with
  | nil => simp [ckFueterPairContextsSum]
  | cons m t ih =>
      rw [List.map_cons, List.sum_cons, ckDirac_add, ih, List.flatMap_cons,
        ckFueterPairContextsSum_append, ckDirac_ckFueterWordProduct]

/-- **`P2`.** The Dirac image of the symmetrized Fueter sum *is* the context obstruction sum.

Audit part 8 recorded this as the central gap: both sides were separately proved zero, by two
independent routes, and the identity connecting them was stated nowhere in the library. -/
theorem ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum {n : ℕ} (l : List (Fin n)) :
    ckDirac (ckFueterSymmetrizedSum l) =
      ckFueterPairContextsSum (ckFueterPermutationPairContexts l) :=
  ckDirac_sum_map_ckFueterWordProduct l.permutations

/-- **Monogenicity of the symmetrized Fueter sum, by the context route.**

`FueterContextRelabel.lean` proves the context obstruction sum vanishes; its identification
with the Dirac image, stated nowhere before this file (audit finding `P2`), is
`P2` above, which supplies it, so the context-swap involution now discharges monogenicity
on its own rather than cancelling a sum with no stated meaning. -/
theorem ckDirac_ckFueterSymmetrizedSum_of_context {n : ℕ} (l : List (Fin n)) :
    ckDirac (ckFueterSymmetrizedSum l) = 0 := by
  rw [ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum,
    ckFueterPermutationPairContextsSum_eq_zero_context_general]

end CliffordAnalysis
