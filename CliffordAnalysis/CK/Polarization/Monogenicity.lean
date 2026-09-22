/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.CK.Polarization.InclusionExclusion
import CliffordAnalysis.CK.Polarization.FueterContextRelabel

/-!
# The analytic end of the positional polarization argument

For a selected set of positions of a coordinate word, the corresponding sum of
degree-one Fueter variables is itself a *directional* Fueter variable: its real
direction records, for each coordinate, how many selected positions carry that
coordinate.  Every selected-position power is therefore CK-monogenic by the
directional-power theorem of `CK/Symmetrized.lean`, with no appeal to the
symmetrization itself.

Combined with `ckFueter_positionalPolarization_eq_symmetrizedSum`, that gives a
second and independent proof that the symmetrized Fueter sum is monogenic in
every degree — a statement `CK/SymmetrizedGeneral.lean` already establishes by a
different argument.  **The value of this layer is the combinatorics, not the
conclusion**: the reusable results are the ordered noncommutative expansion of a
power of a finite sum (`pow_fintype_sum_eq_orderedFunctionSum`) and the
alternating superset cancellation (`alternating_superset_sum_eq_ite_univ`), both
of which are stated without reference to Clifford analysis.  Those are two
*theorems*, not two modules: the files carrying them,
`CK/NoncommutativePowerSum.lean` and `CK/PolarizationInclusionExclusion.lean`,
each also carry Fueter-specific specializations.  The downstream
identifications — `V_α = CK(x^α)` and its corollaries — are the same
propositions over the same definitions as in `CK/SymmetrizedGeneral.lean` and
are deliberately not restated.

Of the three theorems below, only `ckDirac_ckFueterSymmetrizedSum_of_polarization`
is reached by the polarization route.  The other two are a definitional
restatement and a verbatim re-export; their docstrings say which.

**What this layer does not do.**  The context combinatorics of
`FueterPairPrelude`, `FueterPairContexts`, `FueterContextSwapMembership`,
`FueterContextMultiplicity` and `FueterContextRelabel` — the majority of the
layer's lines — is *not* on the path to the monogenicity theorem above.  Those
modules prove that an explicit context-obstruction sum cancels under a swap
involution, including for words with repeated coordinates; identifying that sum
with the Dirac image is a separate theorem still to be supplied.  They stand as
verified combinatorics without an analytic consumer, and nothing here should be
read as closing that gap.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The real direction associated to a selected set of positions of a word.
Its `i`th coordinate is the number of selected positions carrying the letter
`i`, viewed as a real number. -/
def ckFueterPositionDirection {n : ℕ} (l : List (Fin n))
    (s : Finset (Fin l.length)) : Fin n → ℝ :=
  fun i => ∑ p ∈ s, if i = l.get p then 1 else 0

/-- The sum of Fueter variables over selected positions is exactly the
Fueter variable in the corresponding multiplicity direction.  This remains
true when the word has repeated coordinates: repeated selected positions
contribute repeated copies of the same degree-one variable. -/
theorem ckDirectionalFueterVariable_positionDirection
    {n : ℕ} (l : List (Fin n)) (s : Finset (Fin l.length)) :
    ckDirectionalFueterVariable (ckFueterPositionDirection l s) =
      ∑ p ∈ s, ckFueterVariable (l.get p) := by
  classical
  rw [ckDirectionalFueterVariable]
  simp only [ckFueterPositionDirection]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  simp [ite_smul]

/-- Every selected-position power appearing in positional polarization is
CK-monogenic, because it is a power of a directional Fueter variable. -/
theorem ckDirac_ckFueterPositionSetSum_pow
    {n : ℕ} (l : List (Fin n)) (s : Finset (Fin l.length)) (d : ℕ) :
    ckDirac ((∑ p ∈ s, ckFueterVariable (l.get p)) ^ d) = 0 := by
  rw [← ckDirectionalFueterVariable_positionDirection l s]
  exact ckDirac_ckDirectionalFueterVariable_pow
    (ckFueterPositionDirection l s) d

/-- Monogenicity of the unnormalised symmetrized Fueter sum, **re-derived by
polarization**.

`CK/SymmetrizedGeneral.lean` already proves this statement, by the antisymmetry
of the generator commutator under transposing two letters.  The proof here is
independent of it: the positional polarization identity writes the symmetrized
sum as an alternating real-linear combination of selected-position powers, each
of which is a power of a *directional* Fueter variable and monogenic for that
reason alone.

The independence is structural rather than incidental.  `SymmetrizedGeneral` is
not among this module's transitive imports, so this proof cannot appeal to the
result it reproves; the two routes meet only in `CK/Symmetrized.lean`, which
supplies the definitions and `ckDirac_ckDirectionalFueterVariable_pow`.

Downstream consequences — the normalized product, the identification with
`ckFueterMonomial`, the exponent-vector forms — are *not* restated here.  They
are the same propositions `CK/SymmetrizedGeneral.lean` and
`CK/FueterClassical.lean` already carry, and proving them a second time would
add statements without adding content. -/
theorem ckDirac_ckFueterSymmetrizedSum_of_polarization
    {n : ℕ} (l : List (Fin n)) :
    ckDirac (ckFueterSymmetrizedSum l) = 0 := by
  rw [← ckFueter_positionalPolarization_eq_symmetrizedSum l]
  rw [ckDirac_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [ckDirac_real_smul, ckDirac_ckFueterPositionSetSum_pow, smul_zero]

/-- The analytic permutation obstruction vanishes in every degree, as a direct
consequence of the polarization proof.

**This is not new content.**  `ckFueterPermutationPairSum l` is *defined* as
`ckDirac (ckFueterSymmetrizedSum l)` in `CK/FueterPairContexts.lean`, so this
statement is `CK/SymmetrizedGeneral.lean`'s `ckDirac_ckFueterSymmetrizedSum`
after unfolding one definition — either theorem closes the other by `exact`.
It is kept only because the pair-sum spelling is the one the context
combinatorics is phrased in. -/
theorem ckFueterPermutationPairSum_eq_zero_general
    {n : ℕ} (l : List (Fin n)) :
    ckFueterPermutationPairSum l = 0 :=
  (ckFueterPermutationPairSum_eq_zero_iff l).2
    (ckDirac_ckFueterSymmetrizedSum_of_polarization l)

/-- Re-export of `ckFueterPermutationPairContextsSum_eq_zero_context_general`
(`CK/FueterContextRelabel.lean`), whose statement this repeats verbatim: the
exact context-list swap involution cancels the explicit context-obstruction sum
for every word, including words with repeated coordinates.

Note what this does **not** say.  The context sum is never identified with the
Dirac image, so this theorem is not a second route to monogenicity; see the
module docstring. -/
theorem ckFueterPermutationPairContextsSum_eq_zero_general
    {n : ℕ} (l : List (Fin n)) :
    ckFueterPairContextsSum (ckFueterPermutationPairContexts l) = 0 :=
  ckFueterPermutationPairContextsSum_eq_zero_context_general l

end CliffordAnalysis
