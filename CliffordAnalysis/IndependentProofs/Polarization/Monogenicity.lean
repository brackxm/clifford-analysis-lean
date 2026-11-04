/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.IndependentProofs.Polarization.InclusionExclusion
public import CliffordAnalysis.IndependentProofs.Polarization.FueterContextRelabel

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
conclusion**: the reusable result is the ordered noncommutative expansion of a
power of a finite sum (`pow_fintype_sum_eq_orderedFunctionSum`), stated without
reference to Clifford analysis and absent from mathlib.  The alternating superset
cancellation (`alternating_superset_sum_eq_ite_univ`) is also Clifford-free, but
it is mathlib's `Finset.sum_powerset_neg_one_pow_card` reindexed.  The first sits
in the Clifford-free `ClassicalAnalysis/Algebra/NoncommutativePowerSum.lean`, specialized to the
Fueter variables in `FueterPowerSum.lean`; the second in `InclusionExclusion.lean`,
beside its Fueter-specific specialization.  The downstream
identifications — `V_α = CK(x^α)` and its corollaries — are the same
propositions over the same definitions as in `CK/SymmetrizedGeneral.lean` and
are deliberately not restated.

The theorem this route reaches is `ckDirac_ckFueterSymmetrizedSum_of_polarization`,
the last declaration below; the others are the steps to it.

**The context combinatorics is a separate route, closed elsewhere.**  The
modules `FueterPairPrelude`, `FueterPairContexts`, `FueterContextSwapMembership`,
`FueterContextMultiplicity` and `FueterContextRelabel` — the majority of the
layer's lines — are *not* on the path to the monogenicity theorem above.  They
prove that an explicit context-obstruction sum cancels under a swap involution,
including for words with repeated coordinates.  The identification of that sum
with the Dirac image was for a time missing; it is now
`ckDirac_ckFueterSymmetrizedSum_eq_ckFueterPairContextsSum` in
`IndependentProofs/Polarization/DiracExpansion.lean`, which derives monogenicity by that route
as `ckDirac_ckFueterSymmetrizedSum_of_context`.  Neither module imports the
other, so the two routes stay independent.
-/

@[expose] public section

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

end CliffordAnalysis
