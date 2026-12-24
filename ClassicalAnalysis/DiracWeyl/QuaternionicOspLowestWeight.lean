/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.LowestWeightSpan
public import ClassicalAnalysis.DiracWeyl.QuaternionicOspWords

/-!
# `osp(4|2)`-monogenics as lowest weight vectors

[BDeSELS18, §§2–5]. In a Dirac–Weyl system `S` on `ℝ^{4p}`, the 17 generators of `osp(4|2)`
([BDeSELS16, §6]) split into

* the raising operators `z, z†, z^J, z^{†J}, 𝓔†, Q, |z|²` (`ospRaising`),
* the lowering operators `∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}, 𝓔, P, Δ` (`ospLowering`),
* the Cartan operators `E_z, E_z†, β` and the identity (`ospCartan`);

every bracket of a lowering with a raising operator lies in the span of the generators
(`ospLowering_bracket_mem`) and every commutator of a Cartan with a raising operator in the span of
the raising operators (`ospCartan_bracket_mem`), both read off the bracket table of
`QuaternionicOspRelations.lean`. An `osp(4|2)`-monogenic vector of fixed bidegree and spin degree
(`IsOspCellVec`) is killed by the lowering operators and is an eigenvector of the Cartan operators
(`IsOspCellVec.lowering_eq_zero`, `IsOspCellVec.cartan_eigen`), so the raising words on it are
stable under the lowering operators (`IsOspCellVec.lowering_mem_raisingSpan`), and the components
`S^{r,α}_{a,b} = (ospWordExpr α) S` of [BDeSELS16, p. 21] lie in them
(`ospWordExpr_mem_raisingSpan`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {p : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (p + p + (p + p)))

/-- **The raising operators** `z, z†, z^J, z^{†J}, 𝓔†, Q, |z|²` of `osp(4|2)`. -/
def ospRaising : Set (Module.End ℂ M) :=
  {S.hz, S.hzDagger, S.twistHz (twistJ p), S.twistHzDagger (twistJ p), S.sympEDagger,
    S.wittPair.sympQ, S.hNormSq}

/-- **The lowering operators** `∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}, 𝓔, P, Δ` of `osp(4|2)`. -/
def ospLowering : Set (Module.End ℂ M) :=
  {S.hDirac, S.hDiracDagger, S.twistHDirac (twistJ p), S.twistHDiracDagger (twistJ p), S.sympE,
    S.wittPair.sympP, S.laplacian}

/-- **The Cartan operators** `E_z, E_z†, β` of `osp(4|2)`, and the identity. -/
def ospCartan : Set (Module.End ℂ M) := {1, S.hEuler, S.hEulerDagger, S.spinEuler}

section Bracket

variable {W : Submodule ℂ (Module.End ℂ M)} {L X C : Module.End ℂ M}

private theorem of_comm (h : L * X - X * L = C) (hC : C ∈ W) :
    ∃ ε : ℂ, L * X - ε • (X * L) ∈ W := ⟨1, by rwa [one_smul, h]⟩

private theorem of_comm' (h : X * L - L * X = C) (hC : C ∈ W) :
    ∃ ε : ℂ, L * X - ε • (X * L) ∈ W := ⟨1, by rw [one_smul, ← neg_sub, h]; exact W.neg_mem hC⟩

private theorem of_anti (h : L * X + X * L = C) (hC : C ∈ W) :
    ∃ ε : ℂ, L * X - ε • (X * L) ∈ W := ⟨-1, by rwa [neg_smul, one_smul, sub_neg_eq_add, h]⟩

private theorem of_anti' (h : X * L + L * X = C) (hC : C ∈ W) :
    ∃ ε : ℂ, L * X - ε • (X * L) ∈ W :=
  ⟨-1, by rwa [neg_smul, one_smul, sub_neg_eq_add, add_comm, h]⟩

private theorem of_commute (h : Commute L X) : ∃ ε : ℂ, L * X - ε • (X * L) ∈ W :=
  ⟨1, by rw [one_smul, h.eq, sub_self]; exact W.zero_mem⟩

end Bracket

/-- Membership in a span of a set given by `insert`: split sums, multiples and negatives, then
find the generator. -/
local macro "span_mem" : tactic =>
  `(tactic| repeat (first
    | exact Submodule.zero_mem _
    | apply Submodule.add_mem
    | apply Submodule.sub_mem
    | apply Submodule.neg_mem
    | apply Submodule.smul_mem
    | (apply Submodule.subset_span; simp only [ospRaising, ospLowering, ospCartan,
        Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true])))

/-- **Every bracket of a lowering with a raising operator lies in the span of the generators**:
`L X − ε X L ∈ span(raising ∪ Cartan ∪ lowering)`, `ε = 1` or `ε = −1` as `L`, `X` are even or
both odd. -/
theorem ospLowering_bracket_mem :
    ∀ L ∈ S.ospLowering, ∀ X ∈ S.ospRaising, ∃ ε : ℂ,
      L * X - ε • (X * L) ∈ Submodule.span ℂ (S.ospRaising ∪ S.ospCartan ∪ S.ospLowering) := by
  intro L hL X hX
  simp only [ospLowering, ospRaising, Set.mem_insert_iff, Set.mem_singleton_iff] at hL hX
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  -- `∂_z`
  · exact of_anti' S.hz_mul_hDirac_add (by span_mem)
  · exact of_anti' S.hzDagger_mul_hDirac_add (by span_mem)
  · exact of_anti S.hDirac_mul_twistHz_add (by span_mem)
  · exact of_anti S.hDirac_mul_twistHzDagger_add (by span_mem)
  · exact of_comm' S.sympEDagger_comm_hDirac (by span_mem)
  · exact of_comm' S.sympQ_comm_hDirac (by span_mem)
  · exact of_comm S.hDirac_comm_hNormSq (by span_mem)
  -- `∂_z†`
  · exact of_anti' S.hz_mul_hDiracDagger_add (by span_mem)
  · exact of_anti' (S.hzDagger_mul_hDiracDagger_add.trans (by rw [natCast_add_self]))
      (by span_mem)
  · exact of_anti S.hDiracDagger_mul_twistHz_add (by span_mem)
  · exact of_anti S.hDiracDagger_mul_twistHzDagger_add (by span_mem)
  · exact of_comm' S.sympEDagger_comm_hDiracDagger (by span_mem)
  · exact of_comm' S.sympQ_comm_hDiracDagger (by span_mem)
  · exact of_comm S.hDiracDagger_comm_hNormSq (by span_mem)
  -- `∂_z^J`
  · exact of_anti' S.hz_mul_twistHDirac_add (by span_mem)
  · exact of_anti S.twistHDirac_mul_hzDagger_add (by span_mem)
  · exact of_anti (S.twistHDirac_mul_twistHz_add.trans (by rw [natCast_add_self])) (by span_mem)
  · exact of_anti S.twistHDirac_mul_twistHzDagger_add (by span_mem)
  · exact of_comm' S.sympEDagger_comm_twistHDirac (by span_mem)
  · exact of_comm' S.sympQ_comm_twistHDirac (by span_mem)
  · exact of_comm S.twistHDirac_comm_hNormSq (by span_mem)
  -- `∂_z^{†J}`
  · exact of_anti S.twistHDiracDagger_mul_hz_add (by span_mem)
  · exact of_anti' S.hzDagger_mul_twistHDiracDagger_add (by span_mem)
  · exact of_anti S.twistHDiracDagger_mul_twistHz_add (by span_mem)
  · exact of_anti S.twistHDiracDagger_mul_twistHzDagger_add (by span_mem)
  · exact of_comm' S.sympEDagger_comm_twistHDiracDagger (by span_mem)
  · exact of_comm' S.sympQ_comm_twistHDiracDagger (by span_mem)
  · exact of_comm S.twistHDiracDagger_comm_hNormSq (by span_mem)
  -- `𝓔`
  · exact of_comm S.sympE_comm_hz (by span_mem)
  · exact of_comm S.sympE_comm_hzDagger (by span_mem)
  · exact of_comm S.sympE_comm_twistHz (by span_mem)
  · exact of_comm S.sympE_comm_twistHzDagger (by span_mem)
  · exact of_comm S.sympE_comm_sympEDagger (by span_mem)
  · exact of_commute (S.commute_sympQ S.wittDagger_commute_sympE).symm
  · exact of_comm S.sympE_comm_hNormSq (by span_mem)
  -- `P`
  · exact of_comm S.sympP_comm_hz (by span_mem)
  · exact of_comm S.sympP_comm_hzDagger (by span_mem)
  · exact of_comm S.sympP_comm_twistHz (by span_mem)
  · exact of_comm S.sympP_comm_twistHzDagger (by span_mem)
  · exact of_commute (S.commute_sympP S.witt_commute_sympEDagger)
  · exact of_comm S.wittPair_sympP_comm_sympQ (by span_mem)
  · exact of_comm' S.hNormSq_comm_sympP (by span_mem)
  -- `Δ`
  · exact of_comm' S.hz_comm_laplacian (by span_mem)
  · exact of_comm' S.hzDagger_comm_laplacian (by span_mem)
  · exact of_comm' S.twistHz_comm_laplacian (by span_mem)
  · exact of_comm' S.twistHzDagger_comm_laplacian (by span_mem)
  · exact of_comm' S.sympEDagger_comm_laplacian (by span_mem)
  · exact of_comm' S.sympQ_comm_laplacian (by span_mem)
  · exact of_comm S.laplacian_comm_hNormSq (by span_mem)

/-- **Every commutator of a Cartan with a raising operator lies in the span of the raising
operators**. -/
theorem ospCartan_bracket_mem :
    ∀ H ∈ S.ospCartan, ∀ X ∈ S.ospRaising, H * X - X * H ∈ Submodule.span ℂ S.ospRaising := by
  intro H hH X hX
  simp only [ospCartan, ospRaising, Set.mem_insert_iff, Set.mem_singleton_iff] at hH hX
  rcases hH with rfl | rfl | rfl | rfl <;>
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | (rw [one_mul, mul_one, sub_self]; exact Submodule.zero_mem _)
    | (rw [(S.commute_spinEuler S.witt_commute_sympEDagger S.wittDagger_commute_sympEDagger).eq,
        sub_self]; exact Submodule.zero_mem _)
    | (rw [(S.commute_spinEuler S.witt_commute_hNormSq S.wittDagger_commute_hNormSq).eq,
        sub_self]; exact Submodule.zero_mem _)
    | (rw [S.hEuler_comm_hz]; span_mem)
    | (rw [S.hEuler_comm_hzDagger]; span_mem)
    | (rw [S.hEuler_comm_twistHz]; span_mem)
    | (rw [S.hEuler_comm_twistHzDagger]; span_mem)
    | (rw [S.hEuler_comm_sympEDagger]; span_mem)
    | (rw [S.hEuler_comm_sympQ]; span_mem)
    | (rw [S.hEuler_comm_hNormSq]; span_mem)
    | (rw [S.hEulerDagger_comm_hz]; span_mem)
    | (rw [S.hEulerDagger_comm_hzDagger]; span_mem)
    | (rw [S.hEulerDagger_comm_twistHz]; span_mem)
    | (rw [S.hEulerDagger_comm_twistHzDagger]; span_mem)
    | (rw [S.hEulerDagger_comm_sympEDagger]; span_mem)
    | (rw [S.hEulerDagger_comm_sympQ]; span_mem)
    | (rw [S.hEulerDagger_comm_hNormSq]; span_mem)
    | (rw [S.spinEuler_comm_hz]; span_mem)
    | (rw [S.spinEuler_comm_hzDagger]; span_mem)
    | (rw [S.spinEuler_comm_twistHz]; span_mem)
    | (rw [S.spinEuler_comm_twistHzDagger]; span_mem)
    | (rw [S.spinEuler_comm_sympQ]; span_mem)

variable {S}

/-- An `osp(4|2)`-monogenic vector is killed by the lowering operators. -/
theorem IsOspCellVec.lowering_eq_zero {r a b : ℂ} {F : M} (hF : S.IsOspCellVec r a b F) :
    ∀ L ∈ S.ospLowering, L F = 0 := by
  intro L hL
  simp only [ospLowering, Set.mem_insert_iff, Set.mem_singleton_iff] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [hF.hDirac, hF.hDiracDagger, hF.twistHDirac, hF.twistHDiracDagger, hF.sympE, hF.sympP,
    hF.laplacian]

/-- An `osp(4|2)`-monogenic vector of fixed bidegree and spin degree is an eigenvector of the
Cartan operators. -/
theorem IsOspCellVec.cartan_eigen {r a b : ℂ} {F : M} (hF : S.IsOspCellVec r a b F) :
    ∀ H ∈ S.ospCartan, ∃ c : ℂ, H F = c • F := by
  intro H hH
  simp only [ospCartan, Set.mem_insert_iff, Set.mem_singleton_iff] at hH
  rcases hH with rfl | rfl | rfl | rfl
  exacts [⟨1, by rw [one_smul]; rfl⟩, ⟨a, hF.hEuler⟩, ⟨b, hF.hEulerDagger⟩, ⟨r, hF.spinEuler⟩]

/-- **The raising words on an `osp(4|2)`-monogenic vector are stable under the lowering
operators.** -/
theorem IsOspCellVec.lowering_mem_raisingSpan {r a b : ℂ} {F : M} (hF : S.IsOspCellVec r a b F) :
    ∀ y ∈ raisingSpan S.ospRaising F, ∀ L ∈ S.ospLowering, L y ∈ raisingSpan S.ospRaising F :=
  fun y hy => (ClassicalAnalysis.lowering_mem_raisingSpan S.ospLowering_bracket_mem
    S.ospCartan_bracket_mem
    hF.lowering_eq_zero hF.cartan_eigen y hy).1

variable (S) in
/-- The operators keeping the raising words on `F`, a subalgebra. -/
def raisingStab (F : M) : Subalgebra ℂ (Module.End ℂ M) where
  carrier := {T | ∀ x ∈ raisingSpan S.ospRaising F, T x ∈ raisingSpan S.ospRaising F}
  mul_mem' ha hb x hx := ha _ (hb x hx)
  add_mem' ha hb x hx := Submodule.add_mem _ (ha x hx) (hb x hx)
  algebraMap_mem' c x hx := by
    rw [Module.algebraMap_end_apply]; exact Submodule.smul_mem _ c hx

private theorem mem_raisingStab_of_mem {F : M} {X : Module.End ℂ M} (hX : X ∈ S.ospRaising) :
    X ∈ S.raisingStab F := fun _ hx => apply_mem_raisingSpan hX hx

variable (S) in
/-- **The components `S^{r,α}_{a,b} = (ospWordExpr α) S` lie in the raising words on `S`**
([BDeSELS16, p. 21]). -/
theorem ospWordExpr_mem_raisingSpan (α : ℕ) (a b r : ℂ) (F : M) :
    S.ospWordExpr α a b r F ∈ raisingSpan S.ospRaising F := by
  suffices h : S.ospWordExpr α a b r ∈ S.raisingStab F from h F mem_raisingSpan_self
  have g : ∀ X ∈ S.ospRaising, X ∈ S.raisingStab F := fun X hX => mem_raisingStab_of_mem hX
  have g1 := g _ (by simp [ospRaising] : S.hz ∈ S.ospRaising)
  have g2 := g _ (by simp [ospRaising] : S.hzDagger ∈ S.ospRaising)
  have g3 := g _ (by simp [ospRaising] : S.twistHz (twistJ p) ∈ S.ospRaising)
  have g4 := g _ (by simp [ospRaising] : S.twistHzDagger (twistJ p) ∈ S.ospRaising)
  have g5 := g _ (by simp [ospRaising] : S.sympEDagger ∈ S.ospRaising)
  have g6 := g _ (by simp [ospRaising] : S.wittPair.sympQ ∈ S.ospRaising)
  have g7 := g _ (by simp [ospRaising] : S.hNormSq ∈ S.ospRaising)
  have key : ∀ T : Module.End ℂ M, T = S.ospWordExpr α a b r → T ∈ S.raisingStab F := by
    intro T hT
    rw [hT]
    unfold ospWordExpr
    split <;> (try simp only [ospT11]) <;>
    repeat (first
      | exact Subalgebra.zero_mem _
      | with_reducible apply Subalgebra.add_mem
      | with_reducible apply Subalgebra.sub_mem
      | with_reducible apply Subalgebra.mul_mem
      | with_reducible apply Subalgebra.smul_mem
      | with_reducible apply Subalgebra.pow_mem
      | with_reducible assumption)
  exact key _ rfl

end DiracWeylSystem

end ClassicalAnalysis
