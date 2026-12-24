/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.SymplecticSpinorSpanning

/-!
# Howe harmonics for the symplectic group

[BDeSELS18, §3, pp. 8–11]. In a Dirac–Weyl system on `ℝ^{4p}`, the decomposition
`osp(4|2) = Γ'(2,0) ⊕ Γ'(1,1) ⊕ Γ'(0,2)` (`howeInv`, `howeMid`, `howeHarmOps`, the paper's `E + 2p`
read as `E_z + E_z† + 2p`):

* **Proposition 2** (`DiracWeylSystem.proposition_2`, graded brackets on the generators,
  `SuperBracketsIn`): `Γ'(2,0)` and `Γ'(0,2)` are abelian Lie superalgebras and modules for
  `Γ'(1,1)`, as printed.

In the polynomial model `ℂ[z, z̄] ⊗ A` (`A` finite-dimensional, skew generators for the inner
product of a basis, the Fischer form making `z, z^{†J}, 𝓔†` adjoint to `∂_z, ∂_z^{†J}, 𝓔`):

* **Definition 4** (`howeHarm`, `mem_howeHarm_iff`): the Howe harmonics `H^r_{a,b}`; the generators
  of `Γ'(1,1)` keep the common kernel of `Γ'(0,2)` (`howeMid_apply_mem_ker`), so
  `z, z^{†J}, 𝓔†, ∂_z, ∂_z^{†J}, 𝓔` map Howe harmonics to Howe harmonics with the grade shifts
  (`hz_mem_howeHarm`, …, `sympE_mem_howeHarm`; `DiracWeylSystem.howe_shift_hz`, …);
* **Theorem 1** (`ospCellS_sup_eq_howeHarm`, `disjoint_ospCellS_howeHarm`):
  `H^r_{a,b} = S^r_{a,b} ⊕ (z H^{r+1}_{a−1,b} + z^{†J} H^{r+1}_{a,b−1} + 𝓔† H^r_{a+1,b−1})`, by the
  Fischer decomposition for three adjoint pairs (`sup_ker_iSup_map_adjoint_eq`), `S^r_{a,b}` being
  `H^r_{a,b} ∩ ker ∂_z ∩ ker ∂_z^{†J} ∩ ker 𝓔` (`ospCellS_eq_howeK_inf`);
* **Lemma 2** (`howeK`, `howeK_eq_quatMonIn`, `iSup_howeK`, `iSupIndep_howeK`, and for any
  `b ≤ N`, `iSup_howeK_of_le`): `K^r_{a,b} = Q^{r,r}_{a,b} = ⨁_{j ≤ b} 𝓔†^j S^r_{a+j,b−j}`, the
  string decomposition of `cellString`;
* **Lemma 3** (`howeKPiece`, `iSup_howeKPiece`): `H^r_{a,b} = K^r_{a,b} + z K^{r+1}_{a−1,b} +
  z^{†J} K^{r+1}_{a,b−1} + z z^{†J} K^{r+2}_{a−1,b−1}`, and the sum is direct for `r ≥ 1`
  (`iSupIndep_howeKPiece`), by the printed eigenvalue argument (`∂_z^{†J}∂_z z z^{†J} =
  (a + r − 1)(b + r) − 𝓔𝓔†` on `K^r_{a,b}` against the spectrum `(j + 1)(a − b + j)` of `𝓔𝓔†`).
  **For `r = 0` the directness fails** whenever `a, b ≥ 1` and `K¹_{a,b−1} ≠ 0`
  (`iSupIndep_howeKPiece_printed`): `z^{†J} x = z(a⁻¹ 𝓔† x)` for `x ∈ K¹_{a,b−1}`, since
  `z z^{†J} x` has spin degree `−1`; the printed treatment of `r = 0` only covers `a = 0`. Dropping
  `z^{†J} K¹_{a,b−1}` for `r = 0`, `a ≥ 1` (`howeKPieceCorr`) gives a direct sum for every `r`
  (`iSup_howeKPieceCorr`, `iSupIndep_howeKPieceCorr`);
* **Theorem 2** (`howeSPiece`, `iSup_howeSPiece`, `iSupIndep_howeSPiece` for `r ≥ 1`; corrected
  for every `r`: `howeSPieceCorr`, `iSup_howeSPieceCorr`, `iSupIndep_howeSPieceCorr`): the
  refinement of Lemma 3 by Lemma 2, the summands indexed by `(k, i) ∈ Fin (b + 1) × Fin 4`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-! ## Graded brackets -/

/-- **The `ℤ₂`-graded brackets of two graded generating sets lie in `M`**: `[X, Y] ∈ M` for `X`
even (`X ∈ E₁`) or `Y` even (`Y ∈ E₂`), `{X, Y} ∈ M` for `X ∈ O₁`, `Y ∈ O₂` both odd. -/
def SuperBracketsIn {R : Type*} [Ring R] [Module ℂ R] (E₁ O₁ E₂ O₂ : Set R)
    (M : Submodule ℂ R) : Prop :=
  (∀ X ∈ E₁, ∀ Y ∈ E₂ ∪ O₂, X * Y - Y * X ∈ M) ∧ (∀ X ∈ O₁, ∀ Y ∈ E₂, X * Y - Y * X ∈ M) ∧
    ∀ X ∈ O₁, ∀ Y ∈ O₂, X * Y + Y * X ∈ M

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p)))

/-! ## The subspaces `Γ'(2,0)`, `Γ'(1,1)`, `Γ'(0,2)` -/

/-- The even generators `|z|², Q` of `Γ'(2, 0)`. -/
def howeInvEven : Set R := {S.hNormSq, S.wittPair.sympQ}

/-- The odd generators `z†, z^J` of `Γ'(2, 0)`. -/
def howeInvOdd : Set R := {S.hzDagger, S.twistHz (twistJ p)}

/-- The even generators `E_z + E_z† + 2p, E_z − E_z†, 𝓔, 𝓔†, p − β` of `Γ'(1, 1)`. -/
def howeMidEven : Set R :=
  {S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R), S.hEuler - S.hEulerDagger, S.sympE,
    S.sympEDagger, (p : ℂ) • (1 : R) - S.spinEuler}

/-- The odd generators `z, z^{†J}, ∂_z, ∂_z^{†J}` of `Γ'(1, 1)`. -/
def howeMidOdd : Set R :=
  {S.hz, S.twistHzDagger (twistJ p), S.hDirac, S.twistHDiracDagger (twistJ p)}

/-- The even generators `Δ, P` of `Γ'(0, 2)`. -/
def howeHarmEven : Set R := {S.laplacian, S.wittPair.sympP}

/-- The odd generators `∂_z†, ∂_z^J` of `Γ'(0, 2)`. -/
def howeHarmOdd : Set R := {S.hDiracDagger, S.twistHDirac (twistJ p)}

/-- **`Γ'(2, 0) = span(|z|², Q) ⊕ span(z†, z^J)`** [BDeSELS18, p. 8], the dual invariants. -/
def howeInv : Submodule ℂ R := Submodule.span ℂ (S.howeInvEven ∪ S.howeInvOdd)

/-- **`Γ'(1, 1) = span(E_z + E_z† + 2p, E_z − E_z†, 𝓔, 𝓔†, p − β) ⊕
span(z, z^{†J}, ∂_z, ∂_z^{†J})`**
[BDeSELS18, p. 8] (the paper's `E + 2p` read as `E_z + E_z† + 2p`). -/
def howeMid : Submodule ℂ R := Submodule.span ℂ (S.howeMidEven ∪ S.howeMidOdd)

/-- **`Γ'(0, 2) = span(Δ, P) ⊕ span(∂_z†, ∂_z^J)`** [BDeSELS18, p. 8], the operators defining the
Howe harmonics. -/
def howeHarmOps : Submodule ℂ R := Submodule.span ℂ (S.howeHarmEven ∪ S.howeHarmOdd)

omit [Algebra ℝ R] [Algebra ℂ R] in
private theorem comm_swap {X Y c : R} (h : Y * X - X * Y = c) : X * Y - Y * X = -c := by
  rw [← h]; abel

omit [Algebra ℝ R] [Algebra ℂ R] in
private theorem anti_swap {X Y c : R} (h : Y * X + X * Y = c) : X * Y + Y * X = c := by
  rw [← h]; abel

omit [Algebra ℝ R] [Algebra ℂ R] in
private theorem comm_of_commute' {X Y : R} (h : Commute X Y) : X * Y - Y * X = 0 :=
  sub_eq_zero.2 h.eq

omit [Algebra ℝ R] [Algebra ℂ R] in
private theorem sq_anti {X : R} (h : X * X = 0) : X * X + X * X = 0 := by rw [h, add_zero]

omit [Algebra ℝ R] in
/-- `{∂_z, ∂_z†} = Δ/4`. -/
private theorem hDirac_anticomm_hDiracDagger :
    S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac = (1 / 4 : ℂ) • S.laplacian := by
  rw [S.laplacian_eq, smul_smul]; norm_num

/-- **[BDeSELS18, Proposition 2]**: (i) `Γ'(2, 0)` and `Γ'(0, 2)` are abelian Lie superalgebras:
the graded brackets of their generators vanish; (ii) the graded bracket of a generator of
`Γ'(1, 1)` with one of `Γ'(2, 0)` (resp. `Γ'(0, 2)`) lies in `Γ'(2, 0)` (resp. `Γ'(0, 2)`). -/
theorem proposition_2 :
    (SuperBracketsIn S.howeInvEven S.howeInvOdd S.howeInvEven S.howeInvOdd ⊥ ∧
      SuperBracketsIn S.howeHarmEven S.howeHarmOdd S.howeHarmEven S.howeHarmOdd ⊥) ∧
    SuperBracketsIn S.howeMidEven S.howeMidOdd S.howeInvEven S.howeInvOdd S.howeInv ∧
      SuperBracketsIn S.howeMidEven S.howeMidOdd S.howeHarmEven S.howeHarmOdd S.howeHarmOps := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, c11, c12, c13, -, -, c16, c17, -, -, c20, c21, -, c23,
    c24, -, c26, c27⟩ := S.osp_triples_commute
  simp only [SuperBracketsIn, howeInv, howeHarmOps, howeInvEven, howeInvOdd, howeMidEven,
    howeMidOdd, howeHarmEven, howeHarmOdd, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff, forall_eq, or_imp, forall_and]
  repeat' apply And.intro
  all_goals
    simp only [sub_self, neg_zero, neg_neg,
      -- `Γ'(2, 0)`
      S.hNormSq_comm_sympQ, comm_swap S.hNormSq_comm_sympQ, comm_swap S.hzDagger_comm_hNormSq,
      comm_swap S.twistHz_comm_hNormSq, S.sympQ_comm_hzDagger, S.sympQ_comm_twistHz,
      S.hzDagger_comm_hNormSq, comm_swap S.sympQ_comm_hzDagger, S.twistHz_comm_hNormSq,
      comm_swap S.sympQ_comm_twistHz, sq_anti S.hzDagger_mul_hzDagger, S.hzDagger_mul_twistHz_add,
      anti_swap S.hzDagger_mul_twistHz_add, sq_anti S.twistHz_mul_self,
      -- `Γ'(0, 2)`
      comm_of_commute' c17, comm_of_commute' c17.symm, comm_swap S.hDiracDagger_comm_laplacian,
      comm_swap S.twistHDirac_comm_laplacian, S.sympP_comm_hDiracDagger, S.sympP_comm_twistHDirac,
      S.hDiracDagger_comm_laplacian, comm_swap S.sympP_comm_hDiracDagger,
      S.twistHDirac_comm_laplacian, comm_swap S.sympP_comm_twistHDirac,
      sq_anti S.hDiracDagger_mul_hDiracDagger, S.hDiracDagger_mul_twistHDirac_add,
      anti_swap S.hDiracDagger_mul_twistHDirac_add, sq_anti S.twistHDirac_mul_self,
      -- `[Γ'(1, 1), Γ'(2, 0)]`
      S.ospH1_comm_hzDagger, S.ospH1_comm_twistHz, S.ospH2_comm_hzDagger, S.ospH2_comm_twistHz,
      S.ospH3_comm_hzDagger, S.ospH3_comm_twistHz, S.sympE_comm_hzDagger, S.sympE_comm_twistHz,
      S.sympEDagger_comm_hzDagger, S.sympEDagger_comm_twistHz, S.ospH1_comm_hNormSq,
      S.ospH2_comm_hNormSq, S.sympE_comm_hNormSq, S.sympEDagger_comm_hNormSq,
      comm_of_commute' c13.symm, comm_of_commute' c12, comm_of_commute' c21,
      comm_of_commute' c24, comm_of_commute' c27, S.ospH3_comm_sympQ, S.hz_comm_hNormSq,
      comm_swap S.sympQ_comm_hz, S.twistHzDagger_comm_hNormSq,
      comm_swap S.sympQ_comm_twistHzDagger, S.hDirac_comm_hNormSq, comm_swap S.sympQ_comm_hDirac,
      S.twistHDiracDagger_comm_hNormSq, comm_swap S.sympQ_comm_twistHDiracDagger,
      S.hz_mul_hzDagger_add, S.hz_mul_twistHz_add, anti_swap S.hzDagger_mul_twistHzDagger_add,
      anti_swap S.twistHz_mul_twistHzDagger_add, anti_swap S.hzDagger_mul_hDirac_add,
      S.hDirac_mul_twistHz_add, anti_swap S.hzDagger_mul_twistHDiracDagger_add,
      S.twistHDiracDagger_mul_twistHz_add,
      -- `[Γ'(1, 1), Γ'(0, 2)]`
      S.ospH1_comm_laplacian, S.ospH2_comm_laplacian, S.sympE_comm_laplacian,
      S.sympEDagger_comm_laplacian, comm_of_commute' c16.symm, comm_of_commute' c11,
      comm_of_commute' c20, comm_of_commute' c23, comm_of_commute' c26, S.ospH3_comm_sympP,
      S.ospH1_comm_hDiracDagger, S.ospH1_comm_twistHDirac, S.ospH2_comm_hDiracDagger,
      S.ospH2_comm_twistHDirac, S.ospH3_comm_hDiracDagger, S.ospH3_comm_twistHDirac,
      S.sympE_comm_hDiracDagger, S.sympE_comm_twistHDirac, S.sympEDagger_comm_hDiracDagger,
      S.sympEDagger_comm_twistHDirac, S.hz_comm_laplacian, comm_swap S.sympP_comm_hz,
      S.twistHzDagger_comm_laplacian, comm_swap S.sympP_comm_twistHzDagger,
      S.hDirac_comm_laplacian, comm_swap S.sympP_comm_hDirac, S.twistHDiracDagger_comm_laplacian,
      comm_swap S.sympP_comm_twistHDiracDagger, S.hz_mul_hDiracDagger_add,
      S.hz_mul_twistHDirac_add, anti_swap S.hDiracDagger_mul_twistHzDagger_add,
      anti_swap S.twistHDirac_mul_twistHzDagger_add, S.hDirac_anticomm_hDiracDagger,
      S.hDirac_mul_twistHDirac_add, anti_swap S.hDiracDagger_mul_twistHDiracDagger_add,
      anti_swap S.twistHDirac_mul_twistHDiracDagger_add]
  all_goals first
    | exact zero_mem _
    | (apply Submodule.neg_mem; apply Submodule.subset_span; simp)
    | (apply Submodule.smul_mem; apply Submodule.subset_span; simp)
    | (apply Submodule.subset_span; simp)

omit [Algebra ℝ R] [Algebra ℂ R] in
private theorem jac_mixed' {X A B T a b : R} (hT : A * B + B * A = T) (hXA : X * A - A * X = a)
    (hXB : X * B - B * X = b) : X * T - T * X = a * B + B * a + (A * b + b * A) := by
  subst hT hXA hXB; noncomm_ring

/-! ### The shifts of the grades -/

omit [Algebra ℝ R] in
/-- `[E_z, z] = z`, `[E_z†, z] = 0`, `[β, z] = −z`. -/
theorem howe_shift_hz :
    S.hEuler * S.hz - S.hz * S.hEuler = ((1 : ℤ) : ℂ) • S.hz ∧
      S.hEulerDagger * S.hz - S.hz * S.hEulerDagger = ((0 : ℤ) : ℂ) • S.hz ∧
      S.spinEuler * S.hz - S.hz * S.spinEuler = ((-1 : ℤ) : ℂ) • S.hz :=
  ⟨by rw [S.hEuler_comm_hz]; simp, by rw [S.hEulerDagger_comm_hz]; simp,
    by rw [S.spinEuler_comm_hz]; simp⟩

/-- `[E_z, z^{†J}] = 0`, `[E_z†, z^{†J}] = z^{†J}`, `[β, z^{†J}] = −z^{†J}`. -/
theorem howe_shift_twistHzDagger :
    S.hEuler * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.hEuler =
        ((0 : ℤ) : ℂ) • S.twistHzDagger (twistJ p) ∧
      S.hEulerDagger * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.hEulerDagger =
        ((1 : ℤ) : ℂ) • S.twistHzDagger (twistJ p) ∧
      S.spinEuler * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.spinEuler =
        ((-1 : ℤ) : ℂ) • S.twistHzDagger (twistJ p) :=
  ⟨by rw [S.hEuler_comm_twistHzDagger]; simp, by rw [S.hEulerDagger_comm_twistHzDagger]; simp,
    by rw [S.spinEuler_comm_twistHzDagger]; simp⟩

/-- `[E_z, 𝓔†] = −𝓔†`, `[E_z†, 𝓔†] = 𝓔†`, `[β, 𝓔†] = 0`. -/
theorem howe_shift_sympEDagger :
    S.hEuler * S.sympEDagger - S.sympEDagger * S.hEuler = ((-1 : ℤ) : ℂ) • S.sympEDagger ∧
      S.hEulerDagger * S.sympEDagger - S.sympEDagger * S.hEulerDagger =
        ((1 : ℤ) : ℂ) • S.sympEDagger ∧
      S.spinEuler * S.sympEDagger - S.sympEDagger * S.spinEuler =
        ((0 : ℤ) : ℂ) • S.sympEDagger :=
  ⟨by rw [S.hEuler_comm_sympEDagger]; simp, by rw [S.hEulerDagger_comm_sympEDagger]; simp,
    by rw [comm_of_commute' (S.commute_spinEuler S.witt_commute_sympEDagger
      S.wittDagger_commute_sympEDagger)]; simp⟩

omit [Algebra ℝ R] in
/-- `[E_z, ∂_z] = −∂_z`, `[E_z†, ∂_z] = 0`, `[β, ∂_z] = ∂_z`. -/
theorem howe_shift_hDirac :
    S.hEuler * S.hDirac - S.hDirac * S.hEuler = ((-1 : ℤ) : ℂ) • S.hDirac ∧
      S.hEulerDagger * S.hDirac - S.hDirac * S.hEulerDagger = ((0 : ℤ) : ℂ) • S.hDirac ∧
      S.spinEuler * S.hDirac - S.hDirac * S.spinEuler = ((1 : ℤ) : ℂ) • S.hDirac :=
  ⟨by rw [S.hDirac_mul_hEuler]; simp, by rw [S.hDirac_mul_hEulerDagger]; simp,
    by rw [S.spinEuler_mul_hDirac]; simp⟩

/-- `[E_z, ∂_z^{†J}] = 0`, `[E_z†, ∂_z^{†J}] = −∂_z^{†J}`, `[β, ∂_z^{†J}] = ∂_z^{†J}`. -/
theorem howe_shift_twistHDiracDagger :
    S.hEuler * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) * S.hEuler =
        ((0 : ℤ) : ℂ) • S.twistHDiracDagger (twistJ p) ∧
      S.hEulerDagger * S.twistHDiracDagger (twistJ p) -
          S.twistHDiracDagger (twistJ p) * S.hEulerDagger =
        ((-1 : ℤ) : ℂ) • S.twistHDiracDagger (twistJ p) ∧
      S.spinEuler * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) * S.spinEuler =
        ((1 : ℤ) : ℂ) • S.twistHDiracDagger (twistJ p) :=
  ⟨by rw [S.hEuler_comm_twistHDiracDagger]; simp,
    by rw [S.hEulerDagger_comm_twistHDiracDagger]; simp,
    by rw [S.spinEuler_comm_twistHDiracDagger]; simp⟩

/-- `[E_z, 𝓔] = 𝓔`, `[E_z†, 𝓔] = −𝓔`, `[β, 𝓔] = 0`. -/
theorem howe_shift_sympE :
    S.hEuler * S.sympE - S.sympE * S.hEuler = ((1 : ℤ) : ℂ) • S.sympE ∧
      S.hEulerDagger * S.sympE - S.sympE * S.hEulerDagger = ((-1 : ℤ) : ℂ) • S.sympE ∧
      S.spinEuler * S.sympE - S.sympE * S.spinEuler = ((0 : ℤ) : ℂ) • S.sympE := by
  refine ⟨?_, ?_, by rw [comm_of_commute' (S.commute_spinEuler S.witt_commute_sympE
    S.wittDagger_commute_sympE)]; simp⟩
  · rw [jac_mixed' S.twistHDiracDagger_mul_hz_add S.hEuler_comm_twistHDiracDagger S.hEuler_comm_hz,
      ← S.twistHDiracDagger_mul_hz_add]
    simp only [Int.cast_one, one_smul]; noncomm_ring
  · rw [jac_mixed' S.twistHDiracDagger_mul_hz_add S.hEulerDagger_comm_twistHDiracDagger
      S.hEulerDagger_comm_hz, ← S.twistHDiracDagger_mul_hz_add]
    simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, neg_smul, one_smul]; noncomm_ring

end DiracWeylSystem

/-! ## Howe harmonics in the polynomial model -/

section Model

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} (𝔊 : CliffordGens A (p + p + (p + p)))

/-- **[BDeSELS18, Definition 4]: the Howe harmonics `H^r_{a,b}`**: the polynomials of bidegree
`(a, b)` and spin degree `r` annihilated by every operator of `Γ'(0, 2)`. -/
def howeHarm (a b r : ℤ) : Submodule ℂ (HPoly A (p + p)) :=
  hPolyGrade 𝔊 a b r ⊓ ⨅ D ∈ (hPolyDW 𝔊).howeHarmOps, LinearMap.ker D

/-- **[BDeSELS18, p. 10]: `K^r_{a,b} = H^r_{a,b} ∩ ker ∂_z ∩ ker ∂_z^{†J}`**. -/
def howeK (a b r : ℤ) : Submodule ℂ (HPoly A (p + p)) :=
  howeHarm 𝔊 a b r ⊓ LinearMap.ker (hPolyDW 𝔊).hDirac ⊓
    LinearMap.ker ((hPolyDW 𝔊).twistHDiracDagger (twistJ p))

variable {𝔊}

private theorem apply_eq_zero_of_mem_span {s : Set (Module.End ℂ (HPoly A (p + p)))}
    {x : HPoly A (p + p)} (h : ∀ D ∈ s, D x = 0) {D : Module.End ℂ (HPoly A (p + p))}
    (hD : D ∈ Submodule.span ℂ s) : D x = 0 := by
  induction hD using Submodule.span_induction with
  | mem D hD => exact h D hD
  | zero => rfl
  | add D D' _ _ h1 h2 => rw [LinearMap.add_apply, h1, h2, add_zero]
  | smul c D _ h1 => rw [LinearMap.smul_apply, h1, smul_zero]

private theorem mem_howeHarm_iff' {a b r : ℤ} {x : HPoly A (p + p)} :
    x ∈ howeHarm 𝔊 a b r ↔ x ∈ hPolyGrade 𝔊 a b r ∧
      ∀ D ∈ (hPolyDW 𝔊).howeHarmEven ∪ (hPolyDW 𝔊).howeHarmOdd, D x = 0 := by
  simp only [howeHarm, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker]
  exact and_congr Iff.rfl ⟨fun h D hD => h D (Submodule.subset_span hD),
    fun h D hD => apply_eq_zero_of_mem_span h hD⟩

/-- **The Howe harmonics** are the polynomials of the grade in
`ker Δ ∩ ker P ∩ ker ∂_z† ∩ ker ∂_z^J`.
-/
theorem mem_howeHarm_iff {a b r : ℤ} {x : HPoly A (p + p)} :
    x ∈ howeHarm 𝔊 a b r ↔ x ∈ hPolyGrade 𝔊 a b r ∧ (hPolyDW 𝔊).laplacian x = 0 ∧
      (hPolyDW 𝔊).wittPair.sympP x = 0 ∧ (hPolyDW 𝔊).hDiracDagger x = 0 ∧
      (hPolyDW 𝔊).twistHDirac (twistJ p) x = 0 := by
  rw [mem_howeHarm_iff']
  simp only [DiracWeylSystem.howeHarmEven, DiracWeylSystem.howeHarmOdd, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff, or_imp, forall_and, forall_eq]
  tauto

/-- A Howe harmonic has its grade. -/
theorem howeHarm_le_hPolyGrade (a b r : ℤ) : howeHarm 𝔊 a b r ≤ hPolyGrade 𝔊 a b r :=
  inf_le_left

/-- The Howe harmonics of a grade are finite-dimensional. -/
instance [FiniteDimensional ℂ A] (a b r : ℤ) : FiniteDimensional ℂ (howeHarm 𝔊 a b r) :=
  Submodule.finiteDimensional_of_le ((howeHarm_le_hPolyGrade a b r).trans inf_le_left)

/-- `K^r_{a,b} ⊆ H^r_{a,b}`. -/
theorem howeK_le_howeHarm (a b r : ℤ) : howeK 𝔊 a b r ≤ howeHarm 𝔊 a b r :=
  inf_le_left.trans inf_le_left

/-- A Howe harmonic with a negative index is `0`. -/
theorem howeHarm_eq_bot {a b r : ℤ} (h : a < 0 ∨ b < 0 ∨ r < 0) : howeHarm 𝔊 a b r = ⊥ :=
  eq_bot_iff.2 ((howeHarm_le_hPolyGrade a b r).trans (hPolyGrade_eq_bot h).le)

/-- **The generators of `Γ'(1, 1)` preserve the common kernel of `Γ'(0, 2)`** ([BDeSELS18,
Proposition 2 (ii)]). -/
theorem howeMid_apply_mem_ker {X : Module.End ℂ (HPoly A (p + p))}
    (hX : X ∈ (hPolyDW 𝔊).howeMidEven ∪ (hPolyDW 𝔊).howeMidOdd) {x : HPoly A (p + p)}
    (hx : ∀ D ∈ (hPolyDW 𝔊).howeHarmEven ∪ (hPolyDW 𝔊).howeHarmOdd, D x = 0) :
    ∀ D ∈ (hPolyDW 𝔊).howeHarmEven ∪ (hPolyDW 𝔊).howeHarmOdd, D (X x) = 0 := by
  obtain ⟨h1, h2, h3⟩ := ((hPolyDW 𝔊).proposition_2).2.2
  intro D hD
  have ev : ∀ {B : Module.End ℂ (HPoly A (p + p))}, B ∈ (hPolyDW 𝔊).howeHarmOps →
      X * D - D * X = B → D (X x) = 0 := fun hB e => by
    have := LinearMap.congr_fun e x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hx D hD, map_zero, zero_sub,
      neg_eq_iff_eq_neg] at this
    rw [this, apply_eq_zero_of_mem_span hx hB, neg_zero]
  have od : ∀ {B : Module.End ℂ (HPoly A (p + p))}, B ∈ (hPolyDW 𝔊).howeHarmOps →
      X * D + D * X = B → D (X x) = 0 := fun hB e => by
    have := LinearMap.congr_fun e x
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hx D hD, map_zero, zero_add] at this
    rw [this, apply_eq_zero_of_mem_span hx hB]
  rcases hX with hX | hX
  · exact ev (h1 X hX D hD) rfl
  · rcases hD with hD' | hD'
    · exact ev (h2 X hX D hD') rfl
    · exact od (h3 X hX D hD') rfl

private theorem apply_mem_howeHarm {X : Module.End ℂ (HPoly A (p + p))}
    (hX : X ∈ (hPolyDW 𝔊).howeMidEven ∪ (hPolyDW 𝔊).howeMidOdd) {da db dr : ℤ}
    (hs : (hPolyDW 𝔊).hEuler * X - X * (hPolyDW 𝔊).hEuler = (da : ℂ) • X ∧
      (hPolyDW 𝔊).hEulerDagger * X - X * (hPolyDW 𝔊).hEulerDagger = (db : ℂ) • X ∧
      (hPolyDW 𝔊).spinEuler * X - X * (hPolyDW 𝔊).spinEuler = (dr : ℂ) • X)
    {a b r a' b' r' : ℤ} (ha : a' = a + da) (hb : b' = b + db) (hr : r' = r + dr)
    {x : HPoly A (p + p)} (hx : x ∈ howeHarm 𝔊 a b r) : X x ∈ howeHarm 𝔊 a' b' r' := by
  subst ha hb hr
  rw [mem_howeHarm_iff'] at hx ⊢
  exact ⟨apply_mem_hPolyGrade hs.1 hs.2.1 hs.2.2 hx.1, howeMid_apply_mem_ker hX hx.2⟩

private theorem mem_mid {X : Module.End ℂ (HPoly A (p + p))}
    (h : X = (hPolyDW 𝔊).hz ∨ X = (hPolyDW 𝔊).twistHzDagger (twistJ p) ∨ X = (hPolyDW 𝔊).hDirac ∨
      X = (hPolyDW 𝔊).twistHDiracDagger (twistJ p) ∨ X = (hPolyDW 𝔊).sympE ∨
      X = (hPolyDW 𝔊).sympEDagger) :
    X ∈ (hPolyDW 𝔊).howeMidEven ∪ (hPolyDW 𝔊).howeMidOdd := by
  simp only [DiracWeylSystem.howeMidEven, DiracWeylSystem.howeMidOdd, Set.mem_union,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- **`z` maps `H^r_{a,b}` into `H^{r−1}_{a+1,b}`**. -/
theorem hz_mem_howeHarm {a b r : ℤ} {x : HPoly A (p + p)} (hx : x ∈ howeHarm 𝔊 a b r) :
    (hPolyDW 𝔊).hz x ∈ howeHarm 𝔊 (a + 1) b (r - 1) :=
  apply_mem_howeHarm (mem_mid (by tauto)) (hPolyDW 𝔊).howe_shift_hz rfl (by ring) (by ring) hx

/-- **`z^{†J}` maps `H^r_{a,b}` into `H^{r−1}_{a,b+1}`**. -/
theorem twistHzDagger_mem_howeHarm {a b r : ℤ} {x : HPoly A (p + p)}
    (hx : x ∈ howeHarm 𝔊 a b r) :
    (hPolyDW 𝔊).twistHzDagger (twistJ p) x ∈ howeHarm 𝔊 a (b + 1) (r - 1) :=
  apply_mem_howeHarm (mem_mid (by tauto)) (hPolyDW 𝔊).howe_shift_twistHzDagger (by ring) rfl
    (by ring) hx

/-- **`𝓔†` maps `H^r_{a,b}` into `H^r_{a−1,b+1}`**. -/
theorem sympEDagger_mem_howeHarm {a b r : ℤ} {x : HPoly A (p + p)}
    (hx : x ∈ howeHarm 𝔊 a b r) :
    (hPolyDW 𝔊).sympEDagger x ∈ howeHarm 𝔊 (a - 1) (b + 1) r :=
  apply_mem_howeHarm (mem_mid (by tauto)) (hPolyDW 𝔊).howe_shift_sympEDagger (by ring) rfl
    (by ring) hx

/-- **`∂_z` maps `H^r_{a,b}` into `H^{r+1}_{a−1,b}`**. -/
theorem hDirac_mem_howeHarm {a b r : ℤ} {x : HPoly A (p + p)} (hx : x ∈ howeHarm 𝔊 a b r) :
    (hPolyDW 𝔊).hDirac x ∈ howeHarm 𝔊 (a - 1) b (r + 1) :=
  apply_mem_howeHarm (mem_mid (by tauto)) (hPolyDW 𝔊).howe_shift_hDirac (by ring) (by ring) rfl hx

/-- **`∂_z^{†J}` maps `H^r_{a,b}` into `H^{r+1}_{a,b−1}`**. -/
theorem twistHDiracDagger_mem_howeHarm {a b r : ℤ} {x : HPoly A (p + p)}
    (hx : x ∈ howeHarm 𝔊 a b r) :
    (hPolyDW 𝔊).twistHDiracDagger (twistJ p) x ∈ howeHarm 𝔊 a (b - 1) (r + 1) :=
  apply_mem_howeHarm (mem_mid (by tauto)) (hPolyDW 𝔊).howe_shift_twistHDiracDagger (by ring)
    (by ring) rfl hx

/-- **`𝓔` maps `H^r_{a,b}` into `H^r_{a+1,b−1}`**. -/
theorem sympE_mem_howeHarm {a b r : ℤ} {x : HPoly A (p + p)} (hx : x ∈ howeHarm 𝔊 a b r) :
    (hPolyDW 𝔊).sympE x ∈ howeHarm 𝔊 (a + 1) (b - 1) r :=
  apply_mem_howeHarm (mem_mid (by tauto)) (hPolyDW 𝔊).howe_shift_sympE rfl (by ring) (by ring) hx

/-- `S^r_{a,b}` by its defining equations. -/
private theorem mem_ospCellS_iff {r : ℕ} {a b : ℤ} {x : HPoly A (p + p)} :
    x ∈ ospCellS 𝔊 r a b ↔ x ∈ hPolyGrade 𝔊 a b r ∧ (hPolyDW 𝔊).wittPair.sympP x = 0 ∧
      (hPolyDW 𝔊).hDirac x = 0 ∧ (hPolyDW 𝔊).hDiracDagger x = 0 ∧
      (hPolyDW 𝔊).twistHDirac (twistJ p) x = 0 ∧
      (hPolyDW 𝔊).twistHDiracDagger (twistJ p) x = 0 ∧ (hPolyDW 𝔊).sympE x = 0 := by
  simp only [ospCellS, quatMonIn, cellPoly, quatMonPoly, hPolyGrade, Submodule.mem_inf,
    LinearMap.mem_ker, hPolyDW_sympE, Int.cast_natCast]
  tauto

/-- `S^r_{a,b} = H^r_{a,b} ∩ ker ∂_z ∩ ker ∂_z^{†J} ∩ ker 𝓔`. -/
theorem ospCellS_eq_howeK_inf (r : ℕ) (a b : ℤ) :
    ospCellS 𝔊 r a b = howeK 𝔊 a b r ⊓ LinearMap.ker (hPolyDW 𝔊).sympE := by
  ext x
  simp only [howeK, Submodule.mem_inf, LinearMap.mem_ker, mem_howeHarm_iff, mem_ospCellS_iff]
  constructor
  · rintro ⟨hg, hP, h1, h2, h3, h4, hE⟩
    refine ⟨⟨⟨⟨hg, ?_, hP, h2, h3⟩, h1⟩, h4⟩, hE⟩
    rw [(hPolyDW 𝔊).laplacian_eq, LinearMap.smul_apply, LinearMap.add_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, h1, h2, map_zero, map_zero, add_zero, smul_zero]
  · rintro ⟨⟨⟨⟨hg, -, hP, h2, h3⟩, h1⟩, h4⟩, hE⟩
    exact ⟨hg, hP, h1, h2, h3, h4, hE⟩

private theorem iSup_fin_three {α : Type*} [CompleteLattice α] (f : Fin 3 → α) :
    ⨆ i, f i = f 0 ⊔ f 1 ⊔ f 2 :=
  le_antisymm (iSup_le fun i => by
    fin_cases i
    exacts [le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_sup_right])
    (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))

/-! ## Theorem 1 -/

section Fischer

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)

/-- **A raising operator maps into the Fischer orthogonal of the kernel of its adjoint.** -/
private theorem map_le_orthSub {S T : Module.End ℂ (HPoly A (p + p))}
    (hST : ∀ x y, hPolyFischerForm b (S x) y = hPolyFischerForm b x (T y))
    {V W : Submodule ℂ (HPoly A (p + p))} (hV : ∀ v ∈ V, T v = 0) :
    W.map S ≤ orthSub (hPolyFischerForm b) V := by
  rintro _ ⟨w, -, rfl⟩
  refine mem_orthSub.2 fun v hv => ?_
  rw [← hPolyFischerForm_conj, hST, hV v hv, map_zero, map_zero]

private theorem disjoint_of_le_orthSub {V W : Submodule ℂ (HPoly A (p + p))}
    (h : W ≤ orthSub (hPolyFischerForm b) V) : Disjoint V W :=
  Submodule.disjoint_def.2 fun x hx hy => hPolyFischerForm_self_eq_zero b (h hy x hx)

variable (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))
include hG

/-- **[BDeSELS18, Theorem 1], the sum**: for `a, b ≥ 0`,
`H^r_{a,b} = S^r_{a,b} + (z H^{r+1}_{a−1,b} + z^{†J} H^{r+1}_{a,b−1} + 𝓔† H^r_{a+1,b−1})`, by the
Fischer decomposition for the adjoint pairs `(z, ∂_z)`, `(z^{†J}, ∂_z^{†J})`, `(𝓔†, 𝓔)` on
`H^r_{a,b}`. -/
theorem ospCellS_sup_eq_howeHarm [FiniteDimensional ℂ A] (r a c : ℕ) :
    ospCellS 𝔊 r a c ⊔ ((howeHarm 𝔊 ((a : ℤ) - 1) c ((r : ℤ) + 1)).map (hPolyDW 𝔊).hz ⊔
      (howeHarm 𝔊 a ((c : ℤ) - 1) ((r : ℤ) + 1)).map ((hPolyDW 𝔊).twistHzDagger (twistJ p)) ⊔
      (howeHarm 𝔊 ((a : ℤ) + 1) ((c : ℤ) - 1) r).map (hPolyDW 𝔊).sympEDagger) =
        howeHarm 𝔊 a c r := by
  let da : Fin 3 → ℤ := ![-1, 0, 1]
  let dc : Fin 3 → ℤ := ![0, -1, -1]
  let dr : Fin 3 → ℤ := ![1, 1, 0]
  let W : Fin 3 → Submodule ℂ (HPoly A (p + p)) := fun i =>
    howeHarm 𝔊 ((a : ℤ) + da i) ((c : ℤ) + dc i) ((r : ℤ) + dr i)
  let T : Fin 3 → Module.End ℂ (HPoly A (p + p)) :=
    ![(hPolyDW 𝔊).hDirac, (hPolyDW 𝔊).twistHDiracDagger (twistJ p), (hPolyDW 𝔊).sympE]
  let S : Fin 3 → Module.End ℂ (HPoly A (p + p)) :=
    ![(hPolyDW 𝔊).hz, (hPolyDW 𝔊).twistHzDagger (twistJ p), (hPolyDW 𝔊).sympEDagger]
  have key := sup_ker_iSup_map_adjoint_eq (hPolyFischerForm b) (hPolyFischerForm_conj b)
    (hPolyFischerForm_self_eq_ofReal b) (fun v h => hPolyFischerForm_self_eq_zero b h) T S
    (howeHarm 𝔊 a c r) W
    (fun i x y => by
      fin_cases i
      · exact hPolyFischerForm_hz b 𝔊 hG x y
      · exact hPolyFischerForm_twistHzDagger 𝔊 b hG x y
      · exact hPolyFischerForm_sympEDagger 𝔊 b x y)
    (fun i v hv => by
      fin_cases i
      · exact (hDirac_mem_howeHarm hv :)
      · exact (twistHDiracDagger_mem_howeHarm hv :)
      · exact (sympE_mem_howeHarm hv :))
    (fun i w hw => by
      fin_cases i
      · simpa [S, da, dc, dr] using hz_mem_howeHarm hw
      · simpa [S, da, dc, dr] using twistHzDagger_mem_howeHarm hw
      · simpa [S, da, dc, dr] using sympEDagger_mem_howeHarm hw)
  rw [iSup_fin_three] at key
  convert key using 2
  · ext x
    simp only [ospCellS_eq_howeK_inf, howeK, Submodule.mem_inf, Submodule.mem_iInf,
      LinearMap.mem_ker, Fin.forall_fin_succ]
    simp [T, and_assoc]
  · simp [W, S, da, dc, dr, sub_eq_add_neg]

/-- **[BDeSELS18, Theorem 1], the directness**: `S^r_{a,b}` meets the sum of the three images only
in `0`, being Fischer orthogonal to it. -/
theorem disjoint_ospCellS_howeHarm (r a c : ℕ) :
    Disjoint (ospCellS 𝔊 r a c) ((howeHarm 𝔊 ((a : ℤ) - 1) c ((r : ℤ) + 1)).map (hPolyDW 𝔊).hz ⊔
      (howeHarm 𝔊 a ((c : ℤ) - 1) ((r : ℤ) + 1)).map ((hPolyDW 𝔊).twistHzDagger (twistJ p)) ⊔
      (howeHarm 𝔊 ((a : ℤ) + 1) ((c : ℤ) - 1) r).map (hPolyDW 𝔊).sympEDagger) := by
  refine disjoint_of_le_orthSub b (sup_le (sup_le ?_ ?_) ?_)
  · exact map_le_orthSub b (hPolyFischerForm_hz b 𝔊 hG) fun v hv =>
      (mem_ospCellS_iff.1 hv).2.2.1
  · exact map_le_orthSub b (hPolyFischerForm_twistHzDagger 𝔊 b hG) fun v hv =>
      (mem_ospCellS_iff.1 hv).2.2.2.2.2.1
  · exact map_le_orthSub b (hPolyFischerForm_sympEDagger 𝔊 b) fun v hv =>
      (mem_ospCellS_iff.1 hv).2.2.2.2.2.2

end Fischer

/-! ## Lemma 2 -/

/-- **`K^r_{a,b} = Q^{r,r}_{a,b}`**: the Howe harmonics in `ker ∂_z ∩ ker ∂_z^{†J}` are the
quaternionic monogenics of bidegree `(a, b)` with values in `𝕊^r_r = ker P ∩ 𝕊^r`. -/
theorem howeK_eq_quatMonIn (a c : ℤ) (r : ℕ) :
    howeK 𝔊 a c r = quatMonIn 𝔊 (cellPoly 𝔊 r) a c := by
  ext x
  simp only [howeK, Submodule.mem_inf, LinearMap.mem_ker, mem_howeHarm_iff, quatMonIn, cellPoly,
    quatMonPoly, hPolyGrade, Int.cast_natCast]
  constructor
  · rintro ⟨⟨⟨⟨hh, hβ⟩, -, hP, h2, h3⟩, h1⟩, h4⟩
    exact ⟨⟨hh, hP, hβ⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
  · rintro ⟨⟨hh, hP, hβ⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨⟨⟨⟨hh, hβ⟩, ?_, hP, h2, h3⟩, h1⟩, h4⟩
    rw [(hPolyDW 𝔊).laplacian_eq, LinearMap.smul_apply, LinearMap.add_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, h1, h2, map_zero, map_zero, add_zero, smul_zero]

/-- **[BDeSELS18, Lemma 2], the sum**: `K^r_{a,b} = ∑_{j ≤ b} 𝓔†^j S^r_{a+j,b−j}` (the members with
`a + j < b − j` are `0` by [BDeSELS16, Remark 5], `remark_5`). -/
theorem iSup_howeK [FiniteDimensional ℂ A] (a : ℤ) (c r : ℕ) :
    ⨆ j : Fin (c + 1), (ospCellS 𝔊 r (a + (j : ℕ)) ((c : ℤ) - (j : ℕ))).map
      ((hPolyDW 𝔊).sympEDagger ^ (j : ℕ)) = howeK 𝔊 a c r := by
  rw [howeK_eq_quatMonIn, hPolyDW_sympEDagger]
  exact (cellString 𝔊 r).iSup_piece c a

/-- **[BDeSELS18, Lemma 2], the directness**: the sum is direct. -/
theorem iSupIndep_howeK [FiniteDimensional ℂ A] (a : ℤ) (c r : ℕ) :
    iSupIndep fun j : Fin (c + 1) => (ospCellS 𝔊 r (a + (j : ℕ)) ((c : ℤ) - (j : ℕ))).map
      ((hPolyDW 𝔊).sympEDagger ^ (j : ℕ)) := by
  rw [hPolyDW_sympEDagger]
  exact (cellString 𝔊 r).iSupIndep_piece a c

/-! ## Identities on `K^r_{a,b}` -/

private theorem grade_of_mem_howeK {a c r : ℤ} {x : HPoly A (p + p)} (hx : x ∈ howeK 𝔊 a c r) :
    (hPolyDW 𝔊).hEuler x = (a : ℂ) • x ∧ (hPolyDW 𝔊).hEulerDagger x = (c : ℂ) • x ∧
      (hPolyDW 𝔊).spinEuler x = (r : ℂ) • x :=
  mem_hPolyGrade_iff.1 (howeHarm_le_hPolyGrade a c r (howeK_le_howeHarm a c r hx))

private theorem hDirac_mem_howeK {a c r : ℤ} {x : HPoly A (p + p)} (hx : x ∈ howeK 𝔊 a c r) :
    (hPolyDW 𝔊).hDirac x = 0 := hx.1.2

private theorem tDD_mem_howeK {a c r : ℤ} {x : HPoly A (p + p)} (hx : x ∈ howeK 𝔊 a c r) :
    (hPolyDW 𝔊).twistHDiracDagger (twistJ p) x = 0 := hx.2

/-- `∂_z z y = (E_z + β) y − z ∂_z y`. -/
private theorem hDirac_hz_apply {a s : ℂ} {y : HPoly A (p + p)}
    (hE : (hPolyDW 𝔊).hEuler y = a • y) (hβ : (hPolyDW 𝔊).spinEuler y = s • y) :
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz y) =
      (a + s) • y - (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac y) := by
  have h := LinearMap.congr_fun (hPolyDW 𝔊).hz_mul_hDirac_add y
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hE, hβ] at h
  rw [add_smul, add_comm (a • y), ← h]; abel

/-- `∂_z^{†J} z y = 𝓔 y − z ∂_z^{†J} y`. -/
private theorem tDD_hz_apply (y : HPoly A (p + p)) :
    (hPolyDW 𝔊).twistHDiracDagger (twistJ p) ((hPolyDW 𝔊).hz y) =
      (hPolyDW 𝔊).sympE y - (hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHDiracDagger (twistJ p) y) := by
  have h := LinearMap.congr_fun (hPolyDW 𝔊).twistHDiracDagger_mul_hz_add y
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at h
  rw [← h]; abel

/-- `∂_z z x = (a + r) x` on `K^r_{a,b}`. -/
private theorem hDirac_hz_howeK {a c r : ℤ} {x : HPoly A (p + p)} (hx : x ∈ howeK 𝔊 a c r) :
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz x) = ((a + r : ℤ) : ℂ) • x := by
  obtain ⟨hE, -, hβ⟩ := grade_of_mem_howeK hx
  rw [hDirac_hz_apply hE hβ, hDirac_mem_howeK hx, map_zero, sub_zero]; push_cast; rfl

/-- `∂_z z^{†J} x = 𝓔† x` on `K^r_{a,b}`. -/
private theorem hDirac_twistHzDagger_howeK {a c r : ℤ} {x : HPoly A (p + p)}
    (hx : x ∈ howeK 𝔊 a c r) :
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).twistHzDagger (twistJ p) x) = (hPolyDW 𝔊).sympEDagger x := by
  have h := LinearMap.congr_fun (hPolyDW 𝔊).hDirac_mul_twistHzDagger_add x
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hDirac_mem_howeK hx, map_zero,
    add_zero] at h
  exact h

/-- `∂_z^{†J} 𝓔† x = 0` on `K^r_{a,b}`. -/
private theorem tDD_sympEDagger_howeK {a c r : ℤ} {x : HPoly A (p + p)}
    (hx : x ∈ howeK 𝔊 a c r) :
    (hPolyDW 𝔊).twistHDiracDagger (twistJ p) ((hPolyDW 𝔊).sympEDagger x) = 0 := by
  have h := LinearMap.congr_fun (hPolyDW 𝔊).sympEDagger_comm_twistHDiracDagger x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply, tDD_mem_howeK hx,
    hDirac_mem_howeK hx, map_zero, zero_sub, neg_zero, neg_eq_zero] at h
  exact h

/-- `∂_z^{†J} z^{†J} x = (b + r) x` on `K^r_{a,b}`. -/
private theorem tDD_twistHzDagger_howeK {a c r : ℤ} {x : HPoly A (p + p)}
    (hx : x ∈ howeK 𝔊 a c r) :
    (hPolyDW 𝔊).twistHDiracDagger (twistJ p) ((hPolyDW 𝔊).twistHzDagger (twistJ p) x) =
      ((c + r : ℤ) : ℂ) • x := by
  obtain ⟨-, hE, hβ⟩ := grade_of_mem_howeK hx
  have h := LinearMap.congr_fun (hPolyDW 𝔊).twistHDiracDagger_mul_twistHzDagger_add x
  simp only [LinearMap.add_apply, mul_apply_eq_comp, tDD_mem_howeK hx, map_zero, add_zero, hE,
    hβ] at h
  rw [h]; push_cast; rw [add_smul]

/-- **`∂_z^{†J} ∂_z z z^{†J} x = (a + r − 1)(b + r) x − 𝓔𝓔† x`** on `K^r_{a,b}`
[BDeSELS18, p. 10]. -/
private theorem tDD_hDirac_hz_twistHzDagger_howeK {a c r : ℤ} {x : HPoly A (p + p)}
    (hx : x ∈ howeK 𝔊 a c r) :
    (hPolyDW 𝔊).twistHDiracDagger (twistJ p) ((hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz
      ((hPolyDW 𝔊).twistHzDagger (twistJ p) x))) =
      (((a + r - 1) * (c + r) : ℤ) : ℂ) • x - (hPolyDW 𝔊).sympE ((hPolyDW 𝔊).sympEDagger x) := by
  obtain ⟨hE, -, hβ⟩ := mem_hPolyGrade_iff.1 (howeHarm_le_hPolyGrade _ _ _
    (twistHzDagger_mem_howeHarm (howeK_le_howeHarm a c r hx)))
  rw [hDirac_hz_apply hE hβ, hDirac_twistHzDagger_howeK hx, map_sub, map_smul,
    tDD_twistHzDagger_howeK hx, tDD_hz_apply, tDD_sympEDagger_howeK hx, map_zero, sub_zero,
    smul_smul]
  push_cast; ring_nf

/-- **The spectrum of `𝓔𝓔†` on `K^r_{a,b}`** is among the `(j + 1)(a − b + j)`, `j ≤ b`: an
eigenvector of another eigenvalue vanishes. -/
private theorem eq_zero_of_sympE_sympEDagger [FiniteDimensional ℂ A] {a : ℤ} {c r : ℕ}
    {x : HPoly A (p + p)} (hx : x ∈ howeK 𝔊 a c r) {μ : ℤ}
    (hμ : (hPolyDW 𝔊).sympE ((hPolyDW 𝔊).sympEDagger x) = (μ : ℂ) • x)
    (hne : ∀ j : ℕ, j ≤ c → μ ≠ (j + 1) * (a - c + j)) : x = 0 := by
  rw [← iSup_howeK] at hx
  have hle : ∀ j : Fin (c + 1), (ospCellS 𝔊 r (a + (j : ℕ)) ((c : ℤ) - (j : ℕ))).map
      ((hPolyDW 𝔊).sympEDagger ^ (j : ℕ)) ≤ Module.End.eigenspace
        ((hPolyDW 𝔊).sympE * (hPolyDW 𝔊).sympEDagger)
        ((((j : ℕ) + 1) * (a - c + (j : ℕ)) : ℤ) : ℂ) := by
    rintro j _ ⟨h, hh, rfl⟩
    have hh' : h ∈ (cellString 𝔊 r).low ((a - 1) + ((j : ℕ) + 1 : ℕ))
        (((c : ℤ) + 1) - ((j : ℕ) + 1 : ℕ)) := by
      rw [(cellString 𝔊 r).low_congr (a' := a + (j : ℕ)) (b' := (c : ℤ) - (j : ℕ))
        (by push_cast; ring) (by push_cast; ring)]
      exact hh
    have := (cellString 𝔊 r).Y_X_pow_low (j : ℕ) hh'
    simp only [cellString, ospString] at this
    rw [Module.End.mem_eigenspace_iff, mul_apply_eq_comp, hPolyDW_sympE, hPolyDW_sympEDagger,
      ← mul_apply_eq_comp (hzPolyOp A (sympEDagger p)), ← pow_succ', this]
    congr 1; push_cast; ring
  have h0 := mem_iSup_of_le_eigenspace _ _ _ hle hx (by rw [mul_apply_eq_comp]; exact hμ)
  have hbot : (⨆ (j : Fin (c + 1)) (_ : ((((j : ℕ) + 1) * (a - c + (j : ℕ)) : ℤ) : ℂ) = μ),
      (ospCellS 𝔊 r (a + (j : ℕ)) ((c : ℤ) - (j : ℕ))).map
        ((hPolyDW 𝔊).sympEDagger ^ (j : ℕ))) = ⊥ :=
    iSup₂_eq_bot.2 fun j hj => absurd (Int.cast_injective hj).symm
      (hne j (Nat.lt_succ_iff.1 j.2))
  rw [hbot] at h0
  exact (Submodule.mem_bot ℂ).1 h0

/-- `𝓔†` maps `K^r_{a,b}` into `K^r_{a−1,b+1}`. -/
private theorem sympEDagger_mem_howeK {a c r : ℤ} {x : HPoly A (p + p)} (hx : x ∈ howeK 𝔊 a c r) :
    (hPolyDW 𝔊).sympEDagger x ∈ howeK 𝔊 (a - 1) (c + 1) r := by
  refine ⟨⟨sympEDagger_mem_howeHarm (howeK_le_howeHarm a c r hx), ?_⟩,
    tDD_sympEDagger_howeK hx⟩
  have h := LinearMap.congr_fun (hPolyDW 𝔊).sympEDagger_comm_hDirac x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, hDirac_mem_howeK hx, map_zero, zero_sub,
    LinearMap.zero_apply, neg_eq_zero] at h
  exact h

/-- **For spin degree `1`, `z^{†J} K¹_{a,b} ⊆ z K¹_{a−1,b+1}`** (`a ≠ 0`): `z z^{†J} x` has spin
degree `−1`, so vanishes, and `{z, ∂_z} = E_z + β` gives `a z^{†J} x = z 𝓔† x`. -/
private theorem twistHzDagger_eq_hz_howeK {a c : ℤ} (ha : a ≠ 0) {x : HPoly A (p + p)}
    (hx : x ∈ howeK 𝔊 a c 1) :
    (hPolyDW 𝔊).twistHzDagger (twistJ p) x =
      (hPolyDW 𝔊).hz (((a : ℂ)⁻¹) • (hPolyDW 𝔊).sympEDagger x) := by
  have hv := twistHzDagger_mem_howeHarm (howeK_le_howeHarm a c 1 hx)
  have hz0 : (hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHzDagger (twistJ p) x) = 0 := by
    have := hz_mem_howeHarm hv
    rw [howeHarm_eq_bot (Or.inr (Or.inr (by norm_num)))] at this
    exact (Submodule.mem_bot ℂ).1 this
  obtain ⟨hE, -, hβ⟩ := mem_hPolyGrade_iff.1 (howeHarm_le_hPolyGrade _ _ _ hv)
  have h := hDirac_hz_apply hE hβ
  rw [hz0, map_zero, hDirac_twistHzDagger_howeK hx] at h
  have ha' : (a : ℂ) ≠ 0 := Int.cast_ne_zero.2 ha
  rw [map_smul]
  norm_num at h
  rw [eq_comm, sub_eq_zero] at h
  rw [← h, smul_smul, inv_mul_cancel₀ ha', one_smul]

private theorem iSup_fin_two {α : Type*} [CompleteLattice α] (f : Fin 2 → α) :
    ⨆ i, f i = f 0 ⊔ f 1 :=
  le_antisymm (iSup_le fun i => by
    fin_cases i
    exacts [le_sup_left, le_sup_right]) (sup_le (le_iSup f 0) (le_iSup f 1))

variable (𝔊) in
/-- **The four summands of [BDeSELS18, Lemma 3]**: `K^r_{a,b}`, `z K^{r+1}_{a−1,b}`,
`z^{†J} K^{r+1}_{a,b−1}`, `z z^{†J} K^{r+2}_{a−1,b−1}`. -/
def howeKPiece (a c r : ℕ) : Fin 4 → Submodule ℂ (HPoly A (p + p)) :=
  ![howeK 𝔊 a c r, (howeK 𝔊 ((a : ℤ) - 1) c ((r : ℤ) + 1)).map (hPolyDW 𝔊).hz,
    (howeK 𝔊 a ((c : ℤ) - 1) ((r : ℤ) + 1)).map ((hPolyDW 𝔊).twistHzDagger (twistJ p)),
    (howeK 𝔊 ((a : ℤ) - 1) ((c : ℤ) - 1) ((r : ℤ) + 2)).map
      ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).twistHzDagger (twistJ p))]

variable (𝔊) in
/-- **The summands of [BDeSELS18, Lemma 3], corrected**: for `r = 0` and `a ≥ 1` the summand
`z^{†J} K¹_{a,b−1}` lies in `z K¹_{a−1,b}` (`twistHzDagger_eq_hz_howeK`) and is dropped. -/
def howeKPieceCorr (a c r : ℕ) (i : Fin 4) : Submodule ℂ (HPoly A (p + p)) :=
  if i = 2 ∧ r = 0 ∧ 1 ≤ a then ⊥ else howeKPiece 𝔊 a c r i

/-- The corrected summands lie in the printed ones. -/
theorem howeKPieceCorr_le (a c r : ℕ) (i : Fin 4) :
    howeKPieceCorr 𝔊 a c r i ≤ howeKPiece 𝔊 a c r i := by
  unfold howeKPieceCorr; split_ifs <;> simp

/-- The corrected summands are the printed ones for `r ≠ 0`. -/
theorem howeKPieceCorr_eq {a c r : ℕ} (hr : r ≠ 0) : howeKPieceCorr 𝔊 a c r = howeKPiece 𝔊 a c r :=
  funext fun i => by simp [howeKPieceCorr, hr]

section Lemma3

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))
include hG

/-- **The Fischer decomposition
`H^r_{a,b} = K^r_{a,b} + z H^{r+1}_{a−1,b} + z^{†J} H^{r+1}_{a,b−1}`**
for the adjoint pairs `(z, ∂_z)`, `(z^{†J}, ∂_z^{†J})` [BDeSELS18, p. 10]. -/
private theorem howe_split [FiniteDimensional ℂ A] {a c r : ℤ} {x : HPoly A (p + p)}
    (hx : x ∈ howeHarm 𝔊 a c r) :
    ∃ k ∈ howeK 𝔊 a c r, ∃ h₁ ∈ howeHarm 𝔊 (a - 1) c (r + 1),
      ∃ h₂ ∈ howeHarm 𝔊 a (c - 1) (r + 1),
        x = k + (hPolyDW 𝔊).hz h₁ + (hPolyDW 𝔊).twistHzDagger (twistJ p) h₂ := by
  let da : Fin 2 → ℤ := ![-1, 0]
  let dc : Fin 2 → ℤ := ![0, -1]
  let W : Fin 2 → Submodule ℂ (HPoly A (p + p)) := fun i => howeHarm 𝔊 (a + da i) (c + dc i) (r + 1)
  let T : Fin 2 → Module.End ℂ (HPoly A (p + p)) :=
    ![(hPolyDW 𝔊).hDirac, (hPolyDW 𝔊).twistHDiracDagger (twistJ p)]
  let S : Fin 2 → Module.End ℂ (HPoly A (p + p)) :=
    ![(hPolyDW 𝔊).hz, (hPolyDW 𝔊).twistHzDagger (twistJ p)]
  have key := sup_ker_iSup_map_adjoint_eq (hPolyFischerForm b) (hPolyFischerForm_conj b)
    (hPolyFischerForm_self_eq_ofReal b) (fun v h => hPolyFischerForm_self_eq_zero b h) T S
    (howeHarm 𝔊 a c r) W
    (fun i x y => by
      fin_cases i
      · exact hPolyFischerForm_hz b 𝔊 hG x y
      · exact hPolyFischerForm_twistHzDagger 𝔊 b hG x y)
    (fun i v hv => by
      fin_cases i
      · simpa [T, W, da, dc, sub_eq_add_neg] using hDirac_mem_howeHarm hv
      · simpa [T, W, da, dc, sub_eq_add_neg] using twistHDiracDagger_mem_howeHarm hv)
    (fun i w hw => by
      fin_cases i
      · simpa [S, da, dc] using hz_mem_howeHarm hw
      · simpa [S, da, dc] using twistHzDagger_mem_howeHarm hw)
  rw [iSup_fin_two] at key
  rw [← key] at hx
  obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨m₁, ⟨h₁, hh₁, rfl⟩, m₂, ⟨h₂, hh₂, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hm
  obtain ⟨hk, hker⟩ := hk
  have hker' : ∀ i, T i k = 0 := fun i => (Submodule.mem_iInf _).1 hker i
  refine ⟨k, ⟨⟨hk, hker' 0⟩, hker' 1⟩, h₁, by simpa [W, da, dc, sub_eq_add_neg] using hh₁, h₂,
    by simpa [W, da, dc, sub_eq_add_neg] using hh₂, by simp [S, add_assoc]⟩

omit hG in
/-- The summands lie in `H^r_{a,b}`. -/
theorem howeKPiece_le (a c r : ℕ) (i : Fin 4) : howeKPiece 𝔊 a c r i ≤ howeHarm 𝔊 a c r := by
  fin_cases i
  · exact howeK_le_howeHarm _ _ _
  · rintro _ ⟨k, hk, rfl⟩
    simpa using hz_mem_howeHarm (howeK_le_howeHarm _ _ _ hk)
  · rintro _ ⟨k, hk, rfl⟩
    simpa using twistHzDagger_mem_howeHarm (howeK_le_howeHarm _ _ _ hk)
  · rintro _ ⟨k, hk, rfl⟩
    have := hz_mem_howeHarm (twistHzDagger_mem_howeHarm (howeK_le_howeHarm _ _ _ hk))
    rw [mul_apply_eq_comp]
    convert this using 2 <;> ring

omit hG in
private theorem hz_hz_apply (y : HPoly A (p + p)) : (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hz y) = 0 := by
  rw [← mul_apply_eq_comp, (hPolyDW 𝔊).hz_mul_hz, LinearMap.zero_apply]

omit hG in
private theorem tz_tz_apply (y : HPoly A (p + p)) :
    (hPolyDW 𝔊).twistHzDagger (twistJ p) ((hPolyDW 𝔊).twistHzDagger (twistJ p) y) = 0 := by
  rw [← mul_apply_eq_comp, (hPolyDW 𝔊).twistHzDagger_mul_self, LinearMap.zero_apply]

omit hG in
private theorem tz_hz_apply (y : HPoly A (p + p)) :
    (hPolyDW 𝔊).twistHzDagger (twistJ p) ((hPolyDW 𝔊).hz y) =
      -(hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHzDagger (twistJ p) y) := by
  have h := LinearMap.congr_fun (hPolyDW 𝔊).hz_mul_twistHzDagger_add y
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_right h

/-- **[BDeSELS18, Lemma 3], the sum, corrected**: `H^r_{a,b}` is the sum of the corrected
summands. -/
theorem iSup_howeKPieceCorr [FiniteDimensional ℂ A] (a c r : ℕ) :
    ⨆ i, howeKPieceCorr 𝔊 a c r i = howeHarm 𝔊 a c r := by
  refine le_antisymm (iSup_le fun i => (howeKPieceCorr_le a c r i).trans (howeKPiece_le a c r i))
    fun x hx => ?_
  obtain ⟨k, hk, h₁, hh₁, h₂, hh₂, rfl⟩ := howe_split b hG hx
  obtain ⟨k', hk', h₁₁, -, h₁₂, hh₁₂, rfl⟩ := howe_split b hG hh₁
  obtain ⟨k'', hk'', h₂₁, hh₂₁, h₂₂, -, rfl⟩ := howe_split b hG hh₂
  obtain ⟨k₃, hk₃, h₃₁, -, h₃₂, -, e₃⟩ := howe_split b hG (Submodule.sub_mem _ hh₁₂ hh₂₁)
  have e₄ : (hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHzDagger (twistJ p) h₁₂) -
      (hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHzDagger (twistJ p) h₂₁) =
        (hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHzDagger (twistJ p) k₃) := by
    rw [← map_sub, ← map_sub, e₃, map_add, map_add, map_add, map_add, tz_hz_apply, map_neg,
      hz_hz_apply, neg_zero, tz_tz_apply, map_zero, add_zero, add_zero]
  have hmem : ∀ i, ∀ v ∈ howeKPieceCorr 𝔊 a c r i, v ∈ ⨆ i, howeKPieceCorr 𝔊 a c r i :=
    fun i v hv => Submodule.mem_iSup_of_mem i hv
  have hx : k + (hPolyDW 𝔊).hz (k' + (hPolyDW 𝔊).hz h₁₁ + (hPolyDW 𝔊).twistHzDagger (twistJ p) h₁₂)
      + (hPolyDW 𝔊).twistHzDagger (twistJ p) (k'' + (hPolyDW 𝔊).hz h₂₁ +
        (hPolyDW 𝔊).twistHzDagger (twistJ p) h₂₂) =
      k + (hPolyDW 𝔊).hz k' + (hPolyDW 𝔊).twistHzDagger (twistJ p) k'' +
        (hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHzDagger (twistJ p) k₃) := by
    rw [← e₄, map_add, map_add, map_add, map_add, hz_hz_apply, tz_hz_apply, tz_tz_apply]
    abel
  rw [hx]
  have h3 : (hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHzDagger (twistJ p) k₃) ∈
      howeKPieceCorr 𝔊 a c r 3 := by
    simp only [howeKPieceCorr, howeKPiece]
    rw [show (r : ℤ) + 1 + 1 = r + 2 by ring] at hk₃
    exact ⟨k₃, hk₃, rfl⟩
  have h1 : (hPolyDW 𝔊).hz k' ∈ howeKPieceCorr 𝔊 a c r 1 := by
    simp only [howeKPieceCorr, howeKPiece]
    exact ⟨k', hk', rfl⟩
  refine add_mem (add_mem (add_mem (hmem 0 _ (by simpa [howeKPieceCorr, howeKPiece] using hk))
    (hmem 1 _ h1)) ?_) (hmem 3 _ h3)
  by_cases hra : r = 0 ∧ 1 ≤ a
  · obtain ⟨rfl, ha⟩ := hra
    have hk1 : k'' ∈ howeK 𝔊 a ((c : ℤ) - 1) 1 := by simpa using hk''
    rw [twistHzDagger_eq_hz_howeK (by omega) hk1]
    refine hmem 1 _ ?_
    simp only [howeKPieceCorr, howeKPiece]
    refine ⟨_, Submodule.smul_mem _ _ ?_, rfl⟩
    simpa using sympEDagger_mem_howeK hk1
  · refine hmem 2 _ ?_
    simp only [howeKPieceCorr, howeKPiece, hra]
    exact ⟨k'', hk'', rfl⟩

/-- **[BDeSELS18, Lemma 3], the sum, as printed**: `H^r_{a,b} = K^r_{a,b} + z K^{r+1}_{a−1,b} +
z^{†J} K^{r+1}_{a,b−1} + z z^{†J} K^{r+2}_{a−1,b−1}`. -/
theorem iSup_howeKPiece [FiniteDimensional ℂ A] (a c r : ℕ) :
    ⨆ i, howeKPiece 𝔊 a c r i = howeHarm 𝔊 a c r :=
  le_antisymm (iSup_le (howeKPiece_le a c r)) ((iSup_howeKPieceCorr b hG a c r).symm.le.trans
    (iSup_mono (howeKPieceCorr_le a c r)))

omit hG in
private theorem iSupIndep_fin_four {M : Type*} [AddCommGroup M] [Module ℂ M]
    (L : Fin 4 → Submodule ℂ M)
    (h : ∀ v : Fin 4 → M, (∀ i, v i ∈ L i) → v 0 + v 1 + v 2 + v 3 = 0 → ∀ i, v i = 0) :
    iSupIndep L := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv h0 i hi
  have := h (fun j => if j ∈ s then v j else 0) (fun j => by
    split_ifs with hj
    · exact hv j hj
    · exact zero_mem _) (by
      have hs : ∑ j, (if j ∈ s then v j else 0) = ∑ j ∈ s, v j := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [Fin.sum_univ_four] at hs
      rw [hs, h0]) i
  simpa [hi] using this

omit hG in
/-- **`K^{r+2}_{a−1,b−1}` in a relation**: if `k + z k' + w + z z^{†J} k₄ = 0` with
`∂_z^{†J} ∂_z w = 0`, then `k₄ = 0`, by `∂_z^{†J}∂_z z z^{†J} = (a + r)(b + r + 1) − 𝓔𝓔†` on
`K^{r+2}_{a−1,b−1}` [BDeSELS18, p. 10] and the spectrum of `𝓔𝓔†`. -/
private theorem eq_zero_of_relation_four [FiniteDimensional ℂ A] {a c r : ℕ}
    {k k' w k₄ : HPoly A (p + p)} (hk : k ∈ howeK 𝔊 a c r)
    (hk' : k' ∈ howeK 𝔊 ((a : ℤ) - 1) c ((r : ℤ) + 1))
    (hw : (hPolyDW 𝔊).twistHDiracDagger (twistJ p) ((hPolyDW 𝔊).hDirac w) = 0)
    (hk₄ : k₄ ∈ howeK 𝔊 ((a : ℤ) - 1) ((c : ℤ) - 1) ((r : ℤ) + 2))
    (h : k + (hPolyDW 𝔊).hz k' + w +
      (hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHzDagger (twistJ p) k₄) = 0) : k₄ = 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have := howeK_le_howeHarm _ _ _ hk₄
    rw [howeHarm_eq_bot (Or.inl (by norm_num))] at this
    exact (Submodule.mem_bot ℂ).1 this
  rcases c with _ | n
  · have := howeK_le_howeHarm _ _ _ hk₄
    rw [howeHarm_eq_bot (Or.inr (Or.inl (by norm_num)))] at this
    exact (Submodule.mem_bot ℂ).1 this
  have e := congrArg (fun v => (hPolyDW 𝔊).twistHDiracDagger (twistJ p) ((hPolyDW 𝔊).hDirac v)) h
  simp only [map_add, map_zero, hDirac_mem_howeK hk, hw, hDirac_hz_howeK hk', map_smul,
    tDD_mem_howeK hk', smul_zero, zero_add, tDD_hDirac_hz_twistHzDagger_howeK hk₄] at e
  have hk₄' : k₄ ∈ howeK 𝔊 ((a : ℤ) - 1) (n : ℕ) (r + 2 : ℕ) := by
    convert hk₄ using 2 <;> push_cast <;> ring
  refine eq_zero_of_sympE_sympEDagger hk₄' (μ := (a - 1 + (r + 2) - 1) * (n + 1 - 1 + (r + 2)))
    (by rw [sub_eq_zero] at e; rw [← e]; push_cast; ring_nf) fun j hj hμ => ?_
  have hj' : (j : ℤ) ≤ n := by exact_mod_cast hj
  have ha' : (1 : ℤ) ≤ a := by exact_mod_cast ha
  nlinarith

omit hG in
private theorem eq_zero_of_howeK_neg {a c r : ℤ} (h : a < 0 ∨ c < 0 ∨ r < 0) {x : HPoly A (p + p)}
    (hx : x ∈ howeK 𝔊 a c r) : x = 0 := by
  have := howeK_le_howeHarm _ _ _ hx
  rw [howeHarm_eq_bot h] at this
  exact (Submodule.mem_bot ℂ).1 this

omit hG in
/-- **`K^{r+1}_{a,b−1}` in a relation** (`r ≥ 1`): if `z k + z z^{†J} k₃ = 0`, then `k₃ = 0`, by
`∂_z^{†J}∂_z z z^{†J} = (a + r)(b + r) − 𝓔𝓔†` on `K^{r+1}_{a,b−1}` [BDeSELS18, p. 11]. -/
private theorem eq_zero_of_relation_three [FiniteDimensional ℂ A] {a c r : ℕ} (hr : 1 ≤ r)
    {k k₃ : HPoly A (p + p)} (hk : k ∈ howeK 𝔊 a c r)
    (hk₃ : k₃ ∈ howeK 𝔊 a ((c : ℤ) - 1) ((r : ℤ) + 1))
    (h : (hPolyDW 𝔊).hz k + (hPolyDW 𝔊).hz ((hPolyDW 𝔊).twistHzDagger (twistJ p) k₃) = 0) :
    k₃ = 0 := by
  rcases c with _ | n
  · exact eq_zero_of_howeK_neg (Or.inr (Or.inl (by norm_num))) hk₃
  have e := congrArg (fun v => (hPolyDW 𝔊).twistHDiracDagger (twistJ p) ((hPolyDW 𝔊).hDirac v)) h
  simp only [map_add, map_zero, hDirac_hz_howeK hk, map_smul, tDD_mem_howeK hk, smul_zero,
    zero_add, tDD_hDirac_hz_twistHzDagger_howeK hk₃] at e
  have hk₃' : k₃ ∈ howeK 𝔊 (a : ℤ) (n : ℕ) (r + 1 : ℕ) := by
    convert hk₃ using 2 <;> push_cast <;> ring
  refine eq_zero_of_sympE_sympEDagger hk₃' (μ := (a + (r + 1) - 1) * (n + 1 - 1 + (r + 1)))
    (by rw [sub_eq_zero] at e; rw [← e]; push_cast; ring_nf) fun j hj hμ => ?_
  have hj' : (j : ℤ) ≤ n := by exact_mod_cast hj
  have hr' : (1 : ℤ) ≤ r := by exact_mod_cast hr
  nlinarith

omit hG in
/-- **`k + z k₂ = 0` forces `k = k₂ = 0`** for `k ∈ K^r_{a,b}`, `k₂ ∈ K^{r+1}_{a−1,b}`, by
`∂_z z = (a + r)` on `K^{r+1}_{a−1,b}`. -/
private theorem eq_zero_of_relation_two {a c r : ℕ} {k k₂ : HPoly A (p + p)}
    (hk : k ∈ howeK 𝔊 a c r) (hk₂ : k₂ ∈ howeK 𝔊 ((a : ℤ) - 1) c ((r : ℤ) + 1))
    (h : k + (hPolyDW 𝔊).hz k₂ = 0) : k = 0 ∧ k₂ = 0 := by
  have hk₂0 : k₂ = 0 := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact eq_zero_of_howeK_neg (Or.inl (by norm_num)) hk₂
    have e := congrArg (hPolyDW 𝔊).hDirac h
    rw [map_add, hDirac_mem_howeK hk, zero_add, hDirac_hz_howeK hk₂, map_zero] at e
    exact (smul_eq_zero.1 e).resolve_left (Int.cast_ne_zero.2 (by omega))
  refine ⟨?_, hk₂0⟩
  rw [hk₂0, map_zero, add_zero] at h
  exact h

omit hG in
/-- **[BDeSELS18, Lemma 3], the directness, corrected**: the corrected summands are independent.
The steps of the printed proof: `∂_z^{†J}∂_z` kills all but the last summand and is injective on
it; then, for `r ≥ 1`, `z` and `∂_z^{†J}∂_z` give `K^{r+1}_{a,b−1}`; finally `∂_z`. For `r = 0`,
`a = 0` the summand `z^{†J} K¹_{0,b−1}` is detected by `∂_z^{†J}`. -/
theorem iSupIndep_howeKPieceCorr [FiniteDimensional ℂ A] (a c r : ℕ) :
    iSupIndep (howeKPieceCorr 𝔊 a c r) := by
  refine iSupIndep_fin_four _ fun v hv hsum => ?_
  have h0 := hv 0; have h1 := hv 1; have h2 := hv 2; have h3 := hv 3
  simp only [howeKPieceCorr, howeKPiece] at h0 h1 h2 h3
  simp only [Fin.isValue, Fin.reduceEq, false_and, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, true_and] at h0 h1 h2 h3
  obtain ⟨k₂, hk₂, e₁⟩ := h1
  obtain ⟨k₄, hk₄, e₃⟩ := h3
  rw [mul_apply_eq_comp] at e₃
  have hw : (hPolyDW 𝔊).twistHDiracDagger (twistJ p) ((hPolyDW 𝔊).hDirac (v 2)) = 0 := by
    split_ifs at h2 with hc
    · rw [(Submodule.mem_bot ℂ).1 h2, map_zero, map_zero]
    · obtain ⟨k₃, hk₃, e₂⟩ := h2
      rw [← e₂, hDirac_twistHzDagger_howeK hk₃, tDD_sympEDagger_howeK hk₃]
  have hk₄0 := eq_zero_of_relation_four h0 hk₂ hw hk₄ (by rw [e₁, e₃]; exact hsum)
  rw [hk₄0, map_zero, map_zero] at e₃
  have hsum' : v 0 + (hPolyDW 𝔊).hz k₂ + v 2 = 0 := by rw [e₁, ← hsum, ← e₃, add_zero]
  have hv2 : v 2 = 0 := by
    split_ifs at h2 with hc
    · exact (Submodule.mem_bot ℂ).1 h2
    obtain ⟨k₃, hk₃, e₂⟩ := h2
    rw [← e₂]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · obtain rfl : a = 0 := by omega
      rw [eq_zero_of_howeK_neg (Or.inl (by norm_num)) hk₂, map_zero, add_zero, ← e₂] at hsum'
      have e := congrArg ((hPolyDW 𝔊).twistHDiracDagger (twistJ p)) hsum'
      rw [map_add, tDD_mem_howeK h0, zero_add, tDD_twistHzDagger_howeK hk₃, map_zero] at e
      rcases c with _ | n
      · rw [eq_zero_of_howeK_neg (Or.inr (Or.inl (by norm_num))) hk₃, map_zero]
      · rw [(smul_eq_zero.1 e).resolve_left
          (Int.cast_ne_zero.2 (by omega)), map_zero]
    · have e := congrArg (hPolyDW 𝔊).hz hsum'
      rw [map_add, map_add, hz_hz_apply, add_zero, ← e₂, map_zero] at e
      rw [eq_zero_of_relation_three hr h0 hk₃ e, map_zero]
  rw [hv2, add_zero] at hsum'
  obtain ⟨hv0, hk₂0⟩ := eq_zero_of_relation_two h0 hk₂ hsum'
  intro i
  fin_cases i
  · exact hv0
  · show v 1 = 0
    rw [← e₁, hk₂0, map_zero]
  · exact hv2
  · exact e₃.symm

omit hG in
/-- **[BDeSELS18, Lemma 3], the directness, as printed, for `r ≥ 1`**. -/
theorem iSupIndep_howeKPiece [FiniteDimensional ℂ A] {a c r : ℕ} (hr : r ≠ 0) :
    iSupIndep (howeKPiece 𝔊 a c r) := by
  rw [← howeKPieceCorr_eq hr]; exact iSupIndep_howeKPieceCorr a c r

omit hG in
/-- **[BDeSELS18, Lemma 3], the directness, as printed, fails for `r = 0`**: for `a, b ≥ 1` and
`K¹_{a,b−1} ≠ 0`, `z^{†J} K¹_{a,b−1}` meets `z K¹_{a−1,b}` (`z^{†J} x = z(a⁻¹𝓔† x)`, spin degree
`−1` killing `z z^{†J} x`); the printed `r = 0` argument only treats `a = 0`. -/
theorem iSupIndep_howeKPiece_printed {a c : ℕ} (ha : 1 ≤ a) (hc : 1 ≤ c)
    (hK : howeK 𝔊 a ((c : ℤ) - 1) 1 ≠ ⊥) : ¬ iSupIndep (howeKPiece 𝔊 a c 0) := by
  intro hind
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hd := hind.pairwiseDisjoint (show (1 : Fin 4) ≠ 2 by decide)
  have e := twistHzDagger_eq_hz_howeK (a := a) (by omega) hx
  have hm2 : (hPolyDW 𝔊).twistHzDagger (twistJ p) x ∈ howeKPiece 𝔊 a c 0 2 :=
    ⟨x, by simpa using hx, rfl⟩
  have hm1 : (hPolyDW 𝔊).twistHzDagger (twistJ p) x ∈ howeKPiece 𝔊 a c 0 1 := by
    rw [e]
    refine ⟨_, Submodule.smul_mem _ _ ?_, rfl⟩
    simpa using sympEDagger_mem_howeK hx
  have h0 := Submodule.disjoint_def.1 hd _ hm1 hm2
  have e2 := congrArg ((hPolyDW 𝔊).twistHDiracDagger (twistJ p)) h0
  rw [tDD_twistHzDagger_howeK hx, map_zero] at e2
  exact hx0 ((smul_eq_zero.1 e2).resolve_left (Int.cast_ne_zero.2 (by omega)))

end Lemma3

/-! ## Theorem 2 -/

private theorem iSup_extend {M : Type*} [AddCommGroup M] [Module ℂ M] (F : ℕ → Submodule ℂ M)
    {n N : ℕ} (hnN : n ≤ N) (hF : ∀ k, n < k → F k = ⊥) :
    ⨆ k : Fin (N + 1), F k = ⨆ k : Fin (n + 1), F k := by
  refine le_antisymm (iSup_le fun k => ?_) (iSup_le fun k => le_iSup_of_le ⟨k, by omega⟩ le_rfl)
  by_cases hk : (k : ℕ) ≤ n
  · exact le_iSup_of_le ⟨k, by omega⟩ le_rfl
  · rw [hF k (by omega)]; exact bot_le

private theorem iSupIndep_extend {M : Type*} [AddCommGroup M] [Module ℂ M] (F : ℕ → Submodule ℂ M)
    {n N : ℕ} (hF : ∀ k, n < k → F k = ⊥) (h : iSupIndep fun k : Fin (n + 1) => F k) :
    iSupIndep fun k : Fin (N + 1) => F k := by
  rw [← iSupIndep_ne_bot]
  let f : {k : Fin (N + 1) // F k ≠ ⊥} → Fin (n + 1) := fun k =>
    ⟨k.1, Nat.lt_succ_of_le (not_lt.1 fun hk => k.2 (hF _ hk))⟩
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (Fin.ext (congrArg Fin.val hxy :))
  exact h.comp hf

private theorem iSupIndep_map_of_injOn {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    {F : ι → Submodule ℂ M} (h : iSupIndep F) (T : M →ₗ[ℂ] M)
    (hT : ∀ x ∈ ⨆ i, F i, T x = 0 → x = 0) : iSupIndep fun i => (F i).map T := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at h ⊢
  intro s v hv h0 i hi
  choose! w hw hwv using fun j (hj : j ∈ s) => Submodule.mem_map.1 (hv j hj)
  have hsum : ∑ j ∈ s, w j = 0 :=
    hT _ (Submodule.sum_mem _ fun j hj => Submodule.mem_iSup_of_mem j (hw j hj)) (by
      rw [map_sum, Finset.sum_congr rfl hwv, h0])
  rw [← hwv i hi, h s w hw hsum i hi, map_zero]

/-- **[BDeSELS18, Lemma 2] for every `b ≤ N`**: `K^r_{a,b} = ⨁_{j ≤ N} 𝓔†^j S^r_{a+j,b−j}`, the
members with `j > b` being `0` (also for `b < 0`, where `K^r_{a,b} = 0`). -/
theorem iSup_howeK_of_le [FiniteDimensional ℂ A] (a c : ℤ) (r N : ℕ) (hc : c ≤ N) :
    ⨆ j : Fin (N + 1), (ospCellS 𝔊 r (a + (j : ℕ)) (c - (j : ℕ))).map
      ((hPolyDW 𝔊).sympEDagger ^ (j : ℕ)) = howeK 𝔊 a c r ∧
    iSupIndep fun j : Fin (N + 1) => (ospCellS 𝔊 r (a + (j : ℕ)) (c - (j : ℕ))).map
      ((hPolyDW 𝔊).sympEDagger ^ (j : ℕ)) := by
  let F : ℕ → Submodule ℂ (HPoly A (p + p)) := fun j =>
    (ospCellS 𝔊 r (a + (j : ℕ)) (c - (j : ℕ))).map ((hPolyDW 𝔊).sympEDagger ^ (j : ℕ))
  have hbot : ∀ j : ℕ, c < j → F j = ⊥ := fun j hj => by
    simp only [F]
    rw [eq_bot_iff.2 ((ospCellS_le_hPolyHom 𝔊 _ _ _).trans
      (hPolyHom_eq_bot_of_neg_right (by omega)).le), Submodule.map_bot]
  rcases lt_or_ge c 0 with hc0 | hc0
  · have hK : howeK 𝔊 a c r = ⊥ := eq_bot_iff.2 ((howeK_le_howeHarm _ _ _).trans
      (howeHarm_eq_bot (Or.inr (Or.inl hc0))).le)
    refine ⟨?_, fun j => ?_⟩
    · rw [hK]; exact iSup_eq_bot.2 fun j => hbot j (by omega)
    · change Disjoint (F j) _
      rw [hbot j (by omega)]; exact disjoint_bot_left
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hc0
    have hnN : n ≤ N := by exact_mod_cast hc
    refine ⟨?_, iSupIndep_extend F (fun j hj => hbot j (by exact_mod_cast hj))
      (iSupIndep_howeK a n r)⟩
    change ⨆ j : Fin (N + 1), F j = _
    rw [iSup_extend F hnN (fun j hj => hbot j (by exact_mod_cast hj))]
    exact iSup_howeK a n r

variable (𝔊) in
/-- The embedding factors `1, z, z^{†J}, z z^{†J}` of the four summands of [BDeSELS18, Lemma 3]. -/
def howeVarOp : Fin 4 → Module.End ℂ (HPoly A (p + p)) :=
  ![1, (hPolyDW 𝔊).hz, (hPolyDW 𝔊).twistHzDagger (twistJ p),
    (hPolyDW 𝔊).hz * (hPolyDW 𝔊).twistHzDagger (twistJ p)]

/-- The shift of the first degree in the four summands of [BDeSELS18, Lemma 3]. -/
def howeDa : Fin 4 → ℤ := ![0, -1, 0, -1]

/-- The shift of the second degree in the four summands of [BDeSELS18, Lemma 3]. -/
def howeDc : Fin 4 → ℤ := ![0, 0, -1, -1]

/-- The shift of the spin degree in the four summands of [BDeSELS18, Lemma 3]. -/
def howeDr : Fin 4 → ℕ := ![0, 1, 1, 2]

/-- The summands of [BDeSELS18, Lemma 3] by their shifts and embedding factors. -/
theorem howeKPiece_eq (a c r : ℕ) (i : Fin 4) :
    howeKPiece 𝔊 a c r i = (howeK 𝔊 ((a : ℤ) + howeDa i) ((c : ℤ) + howeDc i)
      ((r + howeDr i : ℕ) : ℤ)).map (howeVarOp 𝔊 i) := by
  fin_cases i <;> simp [howeKPiece, howeVarOp, howeDa, howeDc, howeDr, Module.End.one_eq_id,
    sub_eq_add_neg]

variable (𝔊) in
/-- **The summands of [BDeSELS18, Theorem 2]**, indexed by `(k, i)`, `k ≤ b`:
`𝓔†^k S^r_{a+k,b−k}`, `z 𝓔†^k S^{r+1}_{a+k−1,b−k}`, `z^{†J} 𝓔†^k S^{r+1}_{a+k,b−k−1}`,
`z z^{†J} 𝓔†^k S^{r+2}_{a+k−1,b−k−1}` for `i = 0, 1, 2, 3` (members with a negative index are
`0`). -/
def howeSPiece (a c r : ℕ) (x : Fin (c + 1) × Fin 4) : Submodule ℂ (HPoly A (p + p)) :=
  ((ospCellS 𝔊 (r + howeDr x.2) ((a : ℤ) + howeDa x.2 + (x.1 : ℕ))
    ((c : ℤ) + howeDc x.2 - (x.1 : ℕ))).map ((hPolyDW 𝔊).sympEDagger ^ (x.1 : ℕ))).map
      (howeVarOp 𝔊 x.2)

variable (𝔊) in
/-- **The summands of [BDeSELS18, Theorem 2], corrected**: for `r = 0`, `a ≥ 1` the summands
`z^{†J} 𝓔†^k S¹_{a+k,b−k−1}` are dropped, as in `howeKPieceCorr`. -/
def howeSPieceCorr (a c r : ℕ) (x : Fin (c + 1) × Fin 4) : Submodule ℂ (HPoly A (p + p)) :=
  if x.2 = 2 ∧ r = 0 ∧ 1 ≤ a then ⊥ else howeSPiece 𝔊 a c r x

private theorem howeSPiece_fiber [FiniteDimensional ℂ A] (a c r : ℕ) (i : Fin 4) :
    ⨆ k : Fin (c + 1), (ospCellS 𝔊 (r + howeDr i) ((a : ℤ) + howeDa i + (k : ℕ))
      ((c : ℤ) + howeDc i - (k : ℕ))).map ((hPolyDW 𝔊).sympEDagger ^ (k : ℕ)) =
        howeK 𝔊 ((a : ℤ) + howeDa i) ((c : ℤ) + howeDc i) ((r + howeDr i : ℕ) : ℤ) ∧
    iSupIndep fun k : Fin (c + 1) => (ospCellS 𝔊 (r + howeDr i) ((a : ℤ) + howeDa i + (k : ℕ))
      ((c : ℤ) + howeDc i - (k : ℕ))).map ((hPolyDW 𝔊).sympEDagger ^ (k : ℕ)) :=
  iSup_howeK_of_le _ _ _ _ (by fin_cases i <;> simp [howeDc])

/-- The embedding factors are injective on the corresponding `K`. -/
private theorem howeOp_injOn [FiniteDimensional ℂ A] (a c r : ℕ) (i : Fin 4)
    {x : HPoly A (p + p)}
    (hx : x ∈ howeK 𝔊 ((a : ℤ) + howeDa i) ((c : ℤ) + howeDc i) ((r + howeDr i : ℕ) : ℤ))
    (h0 : howeVarOp 𝔊 i x = 0) : x = 0 := by
  fin_cases i
  · simpa [howeVarOp] using h0
  · have hx' : x ∈ howeK 𝔊 ((a : ℤ) - 1) c ((r : ℤ) + 1) := by
      simpa [howeDa, howeDc, howeDr, sub_eq_add_neg] using hx
    exact (eq_zero_of_relation_two (zero_mem (howeK 𝔊 a c r)) hx'
      (by simpa [howeVarOp] using h0)).2
  · have hx' : x ∈ howeK 𝔊 a ((c : ℤ) - 1) ((r : ℤ) + 1) := by
      simpa [howeDa, howeDc, howeDr, sub_eq_add_neg] using hx
    have e := congrArg ((hPolyDW 𝔊).twistHDiracDagger (twistJ p)) (by simpa [howeVarOp] using h0 :
      (hPolyDW 𝔊).twistHzDagger (twistJ p) x = 0)
    rw [tDD_twistHzDagger_howeK hx', map_zero] at e
    rcases c with _ | n
    · exact eq_zero_of_howeK_neg (Or.inr (Or.inl (by norm_num))) hx'
    · exact (smul_eq_zero.1 e).resolve_left (Int.cast_ne_zero.2 (by omega))
  · have hx' : x ∈ howeK 𝔊 ((a : ℤ) - 1) ((c : ℤ) - 1) ((r : ℤ) + 2) := by
      simpa [howeDa, howeDc, howeDr, sub_eq_add_neg] using hx
    refine eq_zero_of_relation_four (zero_mem (howeK 𝔊 a c r)) (k' := 0) (zero_mem _) (w := 0)
      (by simp) hx' ?_
    simpa [howeVarOp, mul_apply_eq_comp] using h0

/-- **[BDeSELS18, Theorem 2], the directness, corrected**: the corrected summands are
independent. -/
theorem iSupIndep_howeSPieceCorr [FiniteDimensional ℂ A] (a c r : ℕ) :
    iSupIndep (howeSPieceCorr 𝔊 a c r) := by
  refine iSupIndep_of_fiber Prod.snd (iSupIndep_howeKPieceCorr (𝔊 := 𝔊) a c r) (fun x => ?_)
    fun i => ?_
  · obtain ⟨k, i⟩ := x
    by_cases h : i = 2 ∧ r = 0 ∧ 1 ≤ a
    · simp [howeSPieceCorr, h]
    · simp only [howeSPieceCorr, howeKPieceCorr, h, ite_false, howeSPiece, howeKPiece_eq]
      exact Submodule.map_mono ((howeSPiece_fiber (𝔊 := 𝔊) a c r i).1 ▸
        le_iSup (fun k : Fin (c + 1) =>
        (ospCellS 𝔊 (r + howeDr i) ((a : ℤ) + howeDa i + (k : ℕ))
          ((c : ℤ) + howeDc i - (k : ℕ))).map ((hPolyDW 𝔊).sympEDagger ^ (k : ℕ))) k)
  · by_cases h : i = 2 ∧ r = 0 ∧ 1 ≤ a
    · intro x
      have : howeSPieceCorr 𝔊 a c r x.1 = ⊥ := by
        obtain ⟨⟨k, j⟩, hj⟩ := x
        simp only at hj
        subst hj
        simp [howeSPieceCorr, h]
      show Disjoint (howeSPieceCorr 𝔊 a c r x.1) _
      rw [this]; exact disjoint_bot_left
    · obtain ⟨hsup, hind⟩ := howeSPiece_fiber (𝔊 := 𝔊) a c r i
      have hm := iSupIndep_map_of_injOn hind (howeVarOp 𝔊 i) fun x hx h0 =>
        howeOp_injOn a c r i (hsup ▸ hx) h0
      have hf : Function.Injective fun x : {x : Fin (c + 1) × Fin 4 // x.2 = i} => x.1.1 :=
        fun x y hxy => Subtype.ext (Prod.ext hxy (x.2.trans y.2.symm))
      convert hm.comp hf using 1
      funext x
      obtain ⟨⟨k, j⟩, rfl⟩ := x
      simp [howeSPieceCorr, h, howeSPiece]

section Theorem2

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))
include hG

/-- **[BDeSELS18, Theorem 2], the sum, corrected**: `H^r_{a,b}` is the sum of the corrected
summands. -/
theorem iSup_howeSPieceCorr [FiniteDimensional ℂ A] (a c r : ℕ) :
    ⨆ x, howeSPieceCorr 𝔊 a c r x = howeHarm 𝔊 a c r := by
  rw [← iSup_howeKPieceCorr b hG a c r, iSup_prod, iSup_comm]
  refine iSup_congr fun i => ?_
  by_cases h : i = 2 ∧ r = 0 ∧ 1 ≤ a
  · simp [howeSPieceCorr, howeKPieceCorr, h]
  · simp only [howeSPieceCorr, howeKPieceCorr, h, ite_false, howeSPiece, howeKPiece_eq]
    rw [← Submodule.map_iSup, (howeSPiece_fiber (𝔊 := 𝔊) a c r i).1]

/-- **[BDeSELS18, Theorem 2], the sum, as printed**: `H^r_{a,b}` is the sum of the summands
`𝓔†^k S^r_{a+k,b−k}`, `z 𝓔†^k S^{r+1}_{a+k−1,b−k}`, `z^{†J} 𝓔†^k S^{r+1}_{a+k,b−k−1}`,
`z z^{†J} 𝓔†^k S^{r+2}_{a+k−1,b−k−1}`, `k ≤ b`. -/
theorem iSup_howeSPiece [FiniteDimensional ℂ A] (a c r : ℕ) :
    ⨆ x, howeSPiece 𝔊 a c r x = howeHarm 𝔊 a c r := by
  refine le_antisymm ?_ ((iSup_howeSPieceCorr b hG a c r).symm.le.trans (iSup_mono fun x => ?_))
  · refine iSup_le fun x => ?_
    rw [← iSup_howeKPiece b hG a c r]
    refine le_trans ?_ (le_iSup _ x.2)
    rw [howeKPiece_eq]
    exact Submodule.map_mono ((howeSPiece_fiber (𝔊 := 𝔊) a c r x.2).1 ▸
      le_iSup (fun k : Fin (c + 1) =>
      (ospCellS 𝔊 (r + howeDr x.2) ((a : ℤ) + howeDa x.2 + (k : ℕ))
        ((c : ℤ) + howeDc x.2 - (k : ℕ))).map ((hPolyDW 𝔊).sympEDagger ^ (k : ℕ))) x.1)
  · unfold howeSPieceCorr; split_ifs <;> simp

end Theorem2

/-- **[BDeSELS18, Theorem 2], the directness, as printed, for `r ≥ 1`**. -/
theorem iSupIndep_howeSPiece [FiniteDimensional ℂ A] {a c r : ℕ} (hr : r ≠ 0) :
    iSupIndep (howeSPiece 𝔊 a c r) := by
  have : howeSPieceCorr 𝔊 a c r = howeSPiece 𝔊 a c r := funext fun x => by simp [howeSPieceCorr, hr]
  rw [← this]; exact iSupIndep_howeSPieceCorr (𝔊 := 𝔊) a c r

end Model

end ClassicalAnalysis
