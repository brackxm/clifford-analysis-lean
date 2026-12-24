/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicDiracWeyl
public import ClassicalAnalysis.DiracWeyl.HermitianIntertwining
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Euclidean, Hermitean and quaternionic Dirac operators

[BDeSELS14, §5]. On `ℝ^{2n}`, with the real indices `Fin.castAdd n k` (the paper's `X_{2k−1} = x_k`)
and `Fin.natAdd n k` (`X_{2k} = y_k`), and on `ℝ^{4p}`, `n = p + p`, with the complex indices
`Fin.castAdd p j` (the paper's `z_{2j−1}`) and `Fin.natAdd p j` (`z_{2j}`), a Dirac–Weyl system `S`
over a complex algebra (`HermitianDiracWeyl.lean`) carries, Clifford-free:

* the structure matrices `𝕀 = twistI n`, `𝕁 = twistJ p`, `𝕂 = twistK p = 𝕁𝕀`, read as maps of
  vectors `M[e_b] = ∑ₐ M_{ab} eₐ` (`twistGen`), so that `M[∂] = ∑_b M[e_b] ∂_b` is the
  `twistDirac M` of `QuaternionicDiracWeyl.lean` (`twistDirac_eq_sum_twistGen`):
  `𝕀[e_{x k}] = e_{y k}`, `𝕀[e_{y k}] = −e_{x k}`, `𝕁[e_{x(2j−1)}] = e_{x(2j)}`,
  `𝕁[e_{y(2j−1)}] = −e_{y(2j)}`, `𝕁[e_{x(2j)}] = −e_{x(2j−1)}`, `𝕁[e_{y(2j)}] = e_{y(2j−1)}`; the
  printed matrices `𝕀_{4p}`, `𝕁_{4p}`, `𝕂_{4p}` of [BDeSELS14, §3] act on row vectors, so these are
  their transposes; `𝕀ᵀ = −𝕀`, `𝕀² = 𝕁² = 𝕂² = −1`, pairwise anticommuting (`twistI_mul_twistJ`, …);
* p. 36: `X| = 𝕀[X]`, `∂| = 𝕀[∂]` in coordinates, and (13) ⇔ (14) (`twistPos_twistI`,
  `twistDirac_twistI`, `dirac_twistI_eq_zero_iff`);
* p. 37: `∂_z` raises and `∂_z†` lowers the spinor degree, and Proposition 12
  (`spinEuler_smul_hDirac_smul`, `spinEuler_smul_hDiracDagger_smul`,
  `hermitianMonogenic_iff_forall_monogenic`);
* p. 38: the images `M[∂_z] = ∑ⱼ M[𝔣ⱼ†] ∂_{zⱼ}`, `M[∂_z†] = ∑ⱼ M[𝔣ⱼ] ∂_{z̄ⱼ}` of the vector parts
  (`twistHDirac`, `twistHDiracDagger`), with `∂_z^J`, `∂_z^{†J}` the case `M = 𝕁`; the `𝕁`-images of
  the Witt vectors and the Witt forms of `∂_z^J`, `∂_z^{†J}` (`twistWitt_twistJ`,
  `twistHDirac_twistJ`, `twistHDiracDagger_twistJ`);
* pp. 38–39: for every `M`, `M[∂_z] = −¼(M[∂] + i(M𝕀)[∂])`, `M[∂_z†] = ¼(M[∂] − i(M𝕀)[∂])`
  (`twistHDirac_eq`, `twistHDiracDagger_eq`), hence the four displays and their converses
  (`hDirac_quaternionic_eq`, `quaternionic_dirac_eq`), Definition 2 and Proposition 13
  (`IsQuaternionicMonogenic`, `isQuaternionicMonogenic_iff`);
* `∂`, `𝕀[∂]`, `𝕁[∂]`, `𝕂[∂]` square to `−Δ` and pairwise anticommute (`quaternionic_dirac_sq`,
  `quaternionic_dirac_anticomm`).

**Signs.** The library's Witt basis `𝔣ⱼ = ½(eⱼ − i e_{n+j})`, `𝔣ⱼ† = −½(eⱼ + i e_{n+j})` is the
negative of the paper's `𝔣_k = −½(e_{2k−1} − i e_{2k})`, `𝔣_k† = ½(e_{2k−1} + i e_{2k})`; so the
library's `∂_z`, `∂_z†`, `∂_z^J`, `∂_z^{†J}` are the negatives of the paper's and every printed
identity holds with those four signs flipped: `∂ = 2(∂_z† − ∂_z)`, `i𝕀[∂] = −2(∂_z + ∂_z†)`,
`∂_z = −¼(1 + i𝕀)[∂]`, `∂_z† = ¼(1 − i𝕀)[∂]`, and the same with `(1, 𝕀)` replaced by `(𝕁, 𝕂)`. The
library's `twistedDirac`, `twistedPos` (the `∂_{X|}`, `X|` of [BDeSS08b]) are `−𝕀[∂]`, `−𝕀[X]`.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace ClassicalAnalysis

/-! ## The structure matrices -/

/-- **The complex structure `𝕀_{2n}`** on `ℝ^{n+n}` as a map of vectors, `M[e_b] = ∑ₐ M_{ab} eₐ`:
`𝕀[e_{x k}] = e_{y k}`, `𝕀[e_{y k}] = −e_{x k}` [BDeSELS14, §3.1, §5]; the block matrix
`[[0, −1], [1, 0]]` (the transpose of the printed `diag [[0, 1], [−1, 0]]`, which acts on rows). -/
def twistI (n : ℕ) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 (-1) 1 0)

/-- **The quaternionic structure `𝕁_{4p}`** on `ℝ^{(p+p)+(p+p)}` as a map of vectors:
`𝕁[e_{x(2j−1)}] = e_{x(2j)}`, `𝕁[e_{x(2j)}] = −e_{x(2j−1)}`, `𝕁[e_{y(2j−1)}] = −e_{y(2j)}`,
`𝕁[e_{y(2j)}] = e_{y(2j−1)}` [BDeSELS14, §3.2] (the transpose of the printed `𝕁_{4p}`, which acts on
rows); the block matrix `diag(𝕀_{2p}, −𝕀_{2p})` in the `(x, y)` blocks. -/
def twistJ (p : ℕ) : Matrix (Fin (p + p + (p + p))) (Fin (p + p + (p + p))) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks (twistI p) 0 0 (-twistI p))

/-- **The third structure `𝕂_{4p} = 𝕀_{4p} 𝕁_{4p}`** [BDeSELS14, §3.2, Remark 2], as a map of
vectors `𝕂 = 𝕁 ∘ 𝕀`: `𝕂[e_{x(2j−1)}] = −e_{y(2j)}`, `𝕂[e_{y(2j−1)}] = −e_{x(2j)}`,
`𝕂[e_{x(2j)}] = e_{y(2j−1)}`, `𝕂[e_{y(2j)}] = e_{x(2j−1)}`. -/
def twistK (p : ℕ) : Matrix (Fin (p + p + (p + p))) (Fin (p + p + (p + p))) ℝ :=
  twistJ p * twistI (p + p)

section Entries

variable {n p : ℕ}

private theorem twistI_cc (i j : Fin n) : twistI n (Fin.castAdd n i) (Fin.castAdd n j) = 0 := by
  simp only [twistI, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    fromBlocks_apply₁₁, Matrix.zero_apply]

private theorem twistI_cn (i j : Fin n) :
    twistI n (Fin.castAdd n i) (Fin.natAdd n j) = -if i = j then 1 else 0 := by
  simp only [twistI, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.one_apply]

private theorem twistI_nc (i j : Fin n) :
    twistI n (Fin.natAdd n i) (Fin.castAdd n j) = if i = j then 1 else 0 := by
  simp only [twistI, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁, Matrix.one_apply]

private theorem twistI_nn (i j : Fin n) : twistI n (Fin.natAdd n i) (Fin.natAdd n j) = 0 := by
  simp only [twistI, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₂₂, Matrix.zero_apply]

private theorem twistJ_cc (a b : Fin (p + p)) :
    twistJ p (Fin.castAdd (p + p) a) (Fin.castAdd (p + p) b) = twistI p a b := by
  simp only [twistJ, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    fromBlocks_apply₁₁]

private theorem twistJ_cn (a b : Fin (p + p)) :
    twistJ p (Fin.castAdd (p + p) a) (Fin.natAdd (p + p) b) = 0 := by
  simp only [twistJ, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, Matrix.zero_apply]

private theorem twistJ_nc (a b : Fin (p + p)) :
    twistJ p (Fin.natAdd (p + p) a) (Fin.castAdd (p + p) b) = 0 := by
  simp only [twistJ, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁, Matrix.zero_apply]

private theorem twistJ_nn (a b : Fin (p + p)) :
    twistJ p (Fin.natAdd (p + p) a) (Fin.natAdd (p + p) b) = -twistI p a b := by
  simp only [twistJ, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₂₂, Matrix.neg_apply]

end Entries

/-! ### The columns: `𝕀[e_b]`, `𝕁[e_b]` -/

section Columns

variable {A : Type*} [Ring A] [Algebra ℝ A] {n p : ℕ}

/-- `𝕀[e_{x j}] = e_{y j}`, on any family `v`: `∑_d 𝕀_{d, x j} v_d = v_{y j}`. -/
private theorem sum_twistI_castAdd (v : Fin (n + n) → A) (j : Fin n) :
    ∑ d, twistI n d (Fin.castAdd n j) • v d = v (Fin.natAdd n j) := by
  simp only [Fin.sum_univ_add, twistI_cc, twistI_nc]
  simp

/-- `𝕀[e_{y j}] = −e_{x j}`, on any family `v`. -/
private theorem sum_twistI_natAdd (v : Fin (n + n) → A) (j : Fin n) :
    ∑ d, twistI n d (Fin.natAdd n j) • v d = -v (Fin.castAdd n j) := by
  simp only [Fin.sum_univ_add, twistI_cn, twistI_nn]
  simp

private theorem sum_twistJ_castAdd (v : Fin (p + p + (p + p)) → A) (b : Fin (p + p)) :
    ∑ d, twistJ p d (Fin.castAdd (p + p) b) • v d =
      ∑ d, twistI p d b • v (Fin.castAdd (p + p) d) := by
  simp only [Fin.sum_univ_add, twistJ_cc, twistJ_nc]
  simp

private theorem sum_twistJ_natAdd (v : Fin (p + p + (p + p)) → A) (b : Fin (p + p)) :
    ∑ d, twistJ p d (Fin.natAdd (p + p) b) • v d =
      -∑ d, twistI p d b • v (Fin.natAdd (p + p) d) := by
  simp only [Fin.sum_univ_add, twistJ_cn, twistJ_nn, neg_smul, sum_neg_distrib]
  simp

/-- `𝕁[e_{x(2j−1)}] = e_{x(2j)}`. -/
private theorem sum_twistJ_xc (v : Fin (p + p + (p + p)) → A) (j : Fin p) :
    ∑ d, twistJ p d (Fin.castAdd (p + p) (Fin.castAdd p j)) • v d =
      v (Fin.castAdd (p + p) (Fin.natAdd p j)) := by
  rw [sum_twistJ_castAdd, sum_twistI_castAdd (fun d => v (Fin.castAdd (p + p) d))]

/-- `𝕁[e_{x(2j)}] = −e_{x(2j−1)}`. -/
private theorem sum_twistJ_xd (v : Fin (p + p + (p + p)) → A) (j : Fin p) :
    ∑ d, twistJ p d (Fin.castAdd (p + p) (Fin.natAdd p j)) • v d =
      -v (Fin.castAdd (p + p) (Fin.castAdd p j)) := by
  rw [sum_twistJ_castAdd, sum_twistI_natAdd (fun d => v (Fin.castAdd (p + p) d))]

/-- `𝕁[e_{y(2j−1)}] = −e_{y(2j)}`. -/
private theorem sum_twistJ_yc (v : Fin (p + p + (p + p)) → A) (j : Fin p) :
    ∑ d, twistJ p d (Fin.natAdd (p + p) (Fin.castAdd p j)) • v d =
      -v (Fin.natAdd (p + p) (Fin.natAdd p j)) := by
  rw [sum_twistJ_natAdd, sum_twistI_castAdd (fun d => v (Fin.natAdd (p + p) d))]

/-- `𝕁[e_{y(2j)}] = e_{y(2j−1)}`. -/
private theorem sum_twistJ_yd (v : Fin (p + p + (p + p)) → A) (j : Fin p) :
    ∑ d, twistJ p d (Fin.natAdd (p + p) (Fin.natAdd p j)) • v d =
      v (Fin.natAdd (p + p) (Fin.castAdd p j)) := by
  rw [sum_twistJ_natAdd, sum_twistI_natAdd (fun d => v (Fin.natAdd (p + p) d)), neg_neg]

end Columns

/-! ### The algebra of `𝕀`, `𝕁`, `𝕂` -/

section MatrixAlgebra

variable {n p : ℕ}

private theorem reindex_mul_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (A B : Matrix ι ι ℝ) :
    reindex e e A * reindex e e B = reindex e e (A * B) :=
  (map_mul (reindexAlgEquiv ℝ ℝ e) A B).symm

private theorem reindex_neg' {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (A : Matrix ι ι ℝ) : reindex e e (-A) = -reindex e e A :=
  map_neg (reindexAlgEquiv ℝ ℝ e) A

private theorem reindex_one' {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) : reindex e e (1 : Matrix ι ι ℝ) = 1 :=
  map_one (reindexAlgEquiv ℝ ℝ e)

private theorem fromBlocks_neg_one {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] :
    fromBlocks (-1 : Matrix ι ι ℝ) 0 0 (-1 : Matrix κ κ ℝ) = -1 := by
  rw [← fromBlocks_one, fromBlocks_neg]
  simp

/-- `𝕀ᵀ = −𝕀`. -/
private theorem twistI_transpose : (twistI n).transpose = -twistI n := by
  rw [twistI, transpose_reindex, fromBlocks_transpose, ← reindex_neg', fromBlocks_neg]
  simp

/-- `𝕀² = −1`. -/
private theorem twistI_mul_self : twistI n * twistI n = -1 := by
  rw [twistI, reindex_mul_reindex, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.mul_one, Matrix.mul_neg, zero_add, add_zero, neg_zero]
  rw [fromBlocks_neg_one, reindex_neg', reindex_one']

/-- `𝕁ᵀ = −𝕁`. -/
private theorem twistJ_transpose : (twistJ p).transpose = -twistJ p := by
  rw [twistJ, transpose_reindex, fromBlocks_transpose, ← reindex_neg', fromBlocks_neg]
  simp [twistI_transpose]

/-- `𝕁² = −1`. -/
private theorem twistJ_mul_self : twistJ p * twistJ p = -1 := by
  rw [twistJ, reindex_mul_reindex, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    twistI_mul_self, zero_add, add_zero, neg_zero]
  rw [fromBlocks_neg_one, reindex_neg', reindex_one']

/-- **`𝕀` and `𝕁` anticommute**: `𝕀𝕁 = −𝕁𝕀` [BDeSELS14, §3.2]. -/
theorem twistI_mul_twistJ : twistI (p + p) * twistJ p = -(twistJ p * twistI (p + p)) := by
  rw [twistI, twistJ, reindex_mul_reindex, reindex_mul_reindex, ← reindex_neg', fromBlocks_multiply,
    fromBlocks_multiply, fromBlocks_neg]
  congr 1
  simp

/-- `𝕂ᵀ = −𝕂`. -/
private theorem twistK_transpose : (twistK p).transpose = -twistK p := by
  rw [twistK, transpose_mul, twistI_transpose, twistJ_transpose, neg_mul_neg, twistI_mul_twistJ]

/-- `𝕂² = −1`. -/
private theorem twistK_mul_self : twistK p * twistK p = -1 := by
  calc twistK p * twistK p = twistJ p * (twistI (p + p) * twistJ p) * twistI (p + p) := by
        simp only [twistK, mul_assoc]
    _ = -(twistJ p * twistJ p * (twistI (p + p) * twistI (p + p))) := by
        rw [twistI_mul_twistJ]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [twistJ_mul_self, twistI_mul_self]; simp

/-- `𝕀𝕂 = −𝕂𝕀`. -/
private theorem twistI_mul_twistK : twistI (p + p) * twistK p = -(twistK p * twistI (p + p)) := by
  rw [twistK, ← mul_assoc, twistI_mul_twistJ, neg_mul]

/-- `𝕁𝕂 = −𝕂𝕁`. -/
private theorem twistJ_mul_twistK : twistJ p * twistK p = -(twistK p * twistJ p) := by
  rw [twistK, ← mul_assoc, mul_assoc (twistJ p) (twistI (p + p)) (twistJ p), twistI_mul_twistJ]
  simp only [mul_neg, neg_neg, mul_assoc]

private theorem transpose_mul_self_of {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (ht : M.transpose = -M) (hs : M * M = -1) : M.transpose * M = 1 := by
  rw [ht, neg_mul, hs, neg_neg]

private theorem transpose_mul_add_of {ι : Type*} [Fintype ι]
    {M N : Matrix ι ι ℝ} (hM : M.transpose = -M) (hN : N.transpose = -N) (h : M * N = -(N * M)) :
    M.transpose * N + N.transpose * M = 0 := by
  rw [hM, hN, neg_mul, neg_mul, h, neg_neg, add_neg_cancel]

private theorem one_transpose_mul_add_of {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.transpose = -M) :
    (1 : Matrix ι ι ℝ).transpose * M + M.transpose * 1 = 0 := by
  rw [transpose_one, hM, one_mul, mul_one, add_neg_cancel]

end MatrixAlgebra

namespace DiracWeylSystem

/-! ## `M[e_b]` and `M[∂]` -/

section Twist

variable {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ} (S : DiracWeylSystem R m)

/-- **The image `M[e_b] = ∑ₐ M_{ab} eₐ`** of a generator under a real matrix read as a map of
vectors (the column `b` of `M`). -/
def twistGen (M : Matrix (Fin m) (Fin m) ℝ) (b : Fin m) : R := ∑ a, M a b • S.G a

/-- `twistOp F M = ∑_b M[e_b] F_b`. -/
private theorem twistOp_eq_sum_twistGen (F : Fin m → R) (M : Matrix (Fin m) (Fin m) ℝ) :
    S.twistOp F M = ∑ b, S.twistGen M b * F b := by
  simp only [twistOp, twistGen, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc]
  exact sum_comm

/-- **`M[∂] = ∑_b M[e_b] ∂_b`** is the twisted Dirac operator `∂_M = ∑ₐ eₐ ∑_b M_{ab} ∂_b`. -/
theorem twistDirac_eq_sum_twistGen (M : Matrix (Fin m) (Fin m) ℝ) :
    S.twistDirac M = ∑ b, S.twistGen M b * S.D b :=
  S.twistOp_eq_sum_twistGen S.D M

/-- **`M[X] = ∑_b M[e_b] X_b`** is the twisted vector variable `X_M`. -/
private theorem twistPos_eq_sum_twistGen (M : Matrix (Fin m) (Fin m) ℝ) :
    S.twistPos M = ∑ b, S.twistGen M b * S.X b :=
  S.twistOp_eq_sum_twistGen S.X M

/-- `1[e_b] = e_b`. -/
theorem twistGen_one (b : Fin m) : S.twistGen 1 b = S.G b := by
  simp [twistGen, Matrix.one_apply]

/-- **Composition**: `(MN)[e_b] = M[N[e_b]] = ∑_d N_{db} M[e_d]`. -/
private theorem twistGen_mul (M N : Matrix (Fin m) (Fin m) ℝ) (b : Fin m) :
    S.twistGen (M * N) b = ∑ d, N d b • S.twistGen M d := by
  simp only [twistGen, Matrix.mul_apply, sum_smul, smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun a _ => by rw [mul_comm]

end Twist

section Hermitean

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

omit [Algebra ℂ R] in
/-- `(M𝕀)[e_{x j}] = M[e_{y j}]`. -/
private theorem twistGen_mul_twistI_castAdd (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (j : Fin n) :
    S.twistGen (M * twistI n) (Fin.castAdd n j) = S.twistGen M (Fin.natAdd n j) := by
  rw [twistGen_mul]
  exact sum_twistI_castAdd (S.twistGen M) j

omit [Algebra ℂ R] in
/-- `(M𝕀)[e_{y j}] = −M[e_{x j}]`. -/
private theorem twistGen_mul_twistI_natAdd (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (j : Fin n) :
    S.twistGen (M * twistI n) (Fin.natAdd n j) = -S.twistGen M (Fin.castAdd n j) := by
  rw [twistGen_mul]
  exact sum_twistI_natAdd (S.twistGen M) j

omit [Algebra ℂ R] in
/-- `𝕀[e_{x j}] = e_{y j}`. -/
private theorem twistGen_twistI_castAdd (j : Fin n) :
    S.twistGen (twistI n) (Fin.castAdd n j) = S.G (Fin.natAdd n j) := by
  rw [← one_mul (twistI n), twistGen_mul_twistI_castAdd, twistGen_one]

omit [Algebra ℂ R] in
/-- `𝕀[e_{y j}] = −e_{x j}`. -/
private theorem twistGen_twistI_natAdd (j : Fin n) :
    S.twistGen (twistI n) (Fin.natAdd n j) = -S.G (Fin.castAdd n j) := by
  rw [← one_mul (twistI n), twistGen_mul_twistI_natAdd, twistGen_one]

/-! ### `X| = 𝕀[X]`, `∂| = 𝕀[∂]` -/

omit [Algebra ℂ R] in
/-- **`X| = 𝕀_{2n}[X] = ∑ₖ (−yₖ e_{2k−1} + xₖ e_{2k})`** [BDeSELS14, §5, p. 36]. The library's
`twistedPos` (the `X|` of [BDeSS08b]) is `−𝕀[X]`. -/
theorem twistPos_twistI :
    S.twistPos (twistI n) =
      ∑ k, (-(S.G (Fin.castAdd n k) * S.X (Fin.natAdd n k)) +
        S.G (Fin.natAdd n k) * S.X (Fin.castAdd n k)) ∧
    S.twistPos (twistI n) = -S.twistedPos := by
  have h : S.twistPos (twistI n) = ∑ k, (-(S.G (Fin.castAdd n k) * S.X (Fin.natAdd n k)) +
      S.G (Fin.natAdd n k) * S.X (Fin.castAdd n k)) := by
    rw [twistPos_eq_sum_twistGen, Fin.sum_univ_add, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [twistGen_twistI_castAdd, twistGen_twistI_natAdd, neg_mul, add_comm]
  refine ⟨h, ?_⟩
  rw [h, twistedPos, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by abel

omit [Algebra ℂ R] in
/-- **`∂| = 𝕀_{2n}[∂] = ∑ₖ (−∂_{yₖ} e_{2k−1} + ∂_{xₖ} e_{2k})`** [BDeSELS14, §5, p. 36]. The
library's `twistedDirac` (the `∂_{X|}` of [BDeSS08b]) is `−𝕀[∂]`. -/
theorem twistDirac_twistI :
    S.twistDirac (twistI n) =
      ∑ k, (-(S.G (Fin.castAdd n k) * S.D (Fin.natAdd n k)) +
        S.G (Fin.natAdd n k) * S.D (Fin.castAdd n k)) ∧
    S.twistDirac (twistI n) = -S.twistedDirac := by
  have h : S.twistDirac (twistI n) = ∑ k, (-(S.G (Fin.castAdd n k) * S.D (Fin.natAdd n k)) +
      S.G (Fin.natAdd n k) * S.D (Fin.castAdd n k)) := by
    rw [twistDirac_eq_sum_twistGen, Fin.sum_univ_add, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [twistGen_twistI_castAdd, twistGen_twistI_natAdd, neg_mul, add_comm]
  refine ⟨h, ?_⟩
  rw [h, twistedDirac, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by abel

/-! ### `M[𝔣ⱼ]`, `M[𝔣ⱼ†]`, `M[∂_z]`, `M[∂_z†]` -/

/-- **`M[𝔣ⱼ] = ½(M[eⱼ] − i M[e_{n+j}])`**, the image of the Witt element `𝔣ⱼ` under the
`ℂ`-linear extension of `M`. -/
def twistWitt (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (j : Fin n) : R :=
  (1 / 2 : ℂ) • (S.twistGen M (Fin.castAdd n j) - Complex.I • S.twistGen M (Fin.natAdd n j))

/-- **`M[𝔣ⱼ†] = −½(M[eⱼ] + i M[e_{n+j}])`**. -/
def twistWittDagger (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (j : Fin n) : R :=
  -((1 / 2 : ℂ) • (S.twistGen M (Fin.castAdd n j) + Complex.I • S.twistGen M (Fin.natAdd n j)))

/-- **`M[∂_z] = ∑ⱼ M[𝔣ⱼ†] ∂_{zⱼ}`**: `M` applied to the vector parts of `∂_z = ∑ⱼ 𝔣ⱼ† ∂_{zⱼ}`
[BDeSELS14, §5, p. 38]; `∂_z^J = 𝕁_{4p}[∂_z]` for `M = 𝕁`. -/
def twistHDirac (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) : R :=
  ∑ j, S.twistWittDagger M j * S.dz j

/-- **`M[∂_z†] = ∑ⱼ M[𝔣ⱼ] ∂_{z̄ⱼ}`** [BDeSELS14, §5, p. 38]; `∂_z^{†J} = 𝕁_{4p}[∂_z†]` for
`M = 𝕁`. -/
def twistHDiracDagger (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) : R :=
  ∑ j, S.twistWitt M j * S.dzc j

/-- `1[𝔣ⱼ] = 𝔣ⱼ`. -/
theorem twistWitt_one (j : Fin n) : S.twistWitt 1 j = S.witt j := by
  rw [twistWitt, twistGen_one, twistGen_one, witt_eq]

/-- `1[𝔣ⱼ†] = 𝔣ⱼ†`. -/
theorem twistWittDagger_one (j : Fin n) : S.twistWittDagger 1 j = S.wittDagger j := by
  rw [twistWittDagger, twistGen_one, twistGen_one, wittDagger_eq]

/-- `1[∂_z] = ∂_z`. -/
private theorem twistHDirac_one : S.twistHDirac 1 = S.hDirac := by
  simp only [twistHDirac, twistWittDagger_one, hDirac]

/-- `1[∂_z†] = ∂_z†`. -/
private theorem twistHDiracDagger_one : S.twistHDiracDagger 1 = S.hDiracDagger := by
  simp only [twistHDiracDagger, twistWitt_one, hDiracDagger]

/-- **`M[∂_z] = −¼(M[∂] + i (M𝕀)[∂])`** for every real matrix `M`: `M = 1` gives
`∂_z = −¼(1 + i𝕀)[∂]`, `M = 𝕁` gives `∂_z^J = −¼(𝕁 + i𝕂)[∂]` [BDeSELS14, §5, pp. 38–39] (library
signs: the paper's `∂_z` is `−∂_z`). -/
theorem twistHDirac_eq (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) :
    S.twistHDirac M =
      (-(1 / 4 : ℂ)) • (S.twistDirac M + Complex.I • S.twistDirac (M * twistI n)) := by
  rw [twistDirac_eq_sum_twistGen, twistDirac_eq_sum_twistGen, Fin.sum_univ_add, Fin.sum_univ_add,
    twistHDirac, ← sum_add_distrib, ← sum_add_distrib, smul_sum, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [twistGen_mul_twistI_castAdd, twistGen_mul_twistI_natAdd, twistWittDagger, dz]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, neg_mul, smul_add,
    smul_sub, smul_smul, smul_neg]
  herm_scalars

/-- **`M[∂_z†] = ¼(M[∂] − i (M𝕀)[∂])`** for every real matrix `M`: `M = 1` gives
`∂_z† = ¼(1 − i𝕀)[∂]`, `M = 𝕁` gives `∂_z^{†J} = ¼(𝕁 − i𝕂)[∂]` [BDeSELS14, §5, pp. 38–39]. -/
theorem twistHDiracDagger_eq (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) :
    S.twistHDiracDagger M =
      (1 / 4 : ℂ) • (S.twistDirac M - Complex.I • S.twistDirac (M * twistI n)) := by
  rw [twistDirac_eq_sum_twistGen, twistDirac_eq_sum_twistGen, Fin.sum_univ_add, Fin.sum_univ_add,
    twistHDiracDagger, ← sum_add_distrib, ← sum_add_distrib, smul_sum, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [twistGen_mul_twistI_castAdd, twistGen_mul_twistI_natAdd, twistWitt, dzc]
  simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, smul_add,
    smul_sub, smul_smul, smul_neg]
  herm_scalars

/-- **Conversely `M[∂] = 2(M[∂_z†] − M[∂_z])`**. -/
private theorem twistDirac_eq_twistHDirac (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) :
    S.twistDirac M = (2 : ℂ) • (S.twistHDiracDagger M - S.twistHDirac M) := by
  rw [twistHDirac_eq, twistHDiracDagger_eq]
  module

/-- **Conversely `i (M𝕀)[∂] = −2(M[∂_z] + M[∂_z†])`**. -/
private theorem I_smul_twistDirac_mul_twistI (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) :
    Complex.I • S.twistDirac (M * twistI n) =
      (-2 : ℂ) • (S.twistHDirac M + S.twistHDiracDagger M) := by
  rw [twistHDirac_eq, twistHDiracDagger_eq]
  module

/-- `(M𝕀)[∂] = 2i(M[∂_z] + M[∂_z†])`. -/
private theorem twistDirac_mul_twistI (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) :
    S.twistDirac (M * twistI n) =
      ((2 : ℂ) * Complex.I) • (S.twistHDirac M + S.twistHDiracDagger M) := by
  rw [twistHDirac_eq, twistHDiracDagger_eq]
  herm_scalars

/-! ### Acting on a module: (13) ⇔ (14), the spinor degree and Proposition 12 -/

section Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

omit [Algebra ℝ R] in
private theorem smul_comm_complex (a : R) (c : ℂ) (v : V) : a • (c • v) = c • (a • v) := by
  rw [← smul_one_smul R c v, ← mul_smul, mul_smul_comm, mul_one, smul_assoc]

private theorem pair_eq_zero_iff {a b x y : V} (ha : a = (2 : ℂ) • (y - x))
    (hb : b = ((2 : ℂ) * Complex.I) • (x + y)) : a = 0 ∧ b = 0 ↔ x = 0 ∧ y = 0 := by
  subst ha hb
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (smul_eq_zero.1 h1).resolve_left two_ne_zero
    have h2' := (smul_eq_zero.1 h2).resolve_left (by simp)
    constructor
    · rw [show x = (1 / 2 : ℂ) • ((x + y) - (y - x)) by module, h1', h2', sub_zero, smul_zero]
    · rw [show y = (1 / 2 : ℂ) • ((x + y) + (y - x)) by module, h1', h2', add_zero, smul_zero]
  · rintro ⟨rfl, rfl⟩
    simp

/-- **`M[∂] F = 0 = (M𝕀)[∂] F` iff `M[∂_z] F = 0 = M[∂_z†] F`**. -/
private theorem twistDirac_eq_zero_iff (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) (F : V) :
    S.twistDirac M • F = 0 ∧ S.twistDirac (M * twistI n) • F = 0 ↔
      S.twistHDirac M • F = 0 ∧ S.twistHDiracDagger M • F = 0 :=
  pair_eq_zero_iff (by rw [twistDirac_eq_twistHDirac, smul_assoc, sub_smul])
    (by rw [twistDirac_mul_twistI, smul_assoc, add_smul])

/-- **[BDeSELS14, (13) ⇔ (14)]**: `∂F = 0 = ∂|F` iff `∂_z F = 0 = ∂_z† F`, here with `∂| = 𝕀[∂]`,
by `∂ = 2(∂_z† − ∂_z)` and `i𝕀[∂] = −2(∂_z + ∂_z†)` (library signs). -/
theorem dirac_twistI_eq_zero_iff (F : V) :
    S.dirac • F = 0 ∧ S.twistDirac (twistI n) • F = 0 ↔
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 := by
  have h := S.twistDirac_eq_zero_iff 1 F
  rwa [one_mul, twistDirac_one, twistHDirac_one, twistHDiracDagger_one] at h

omit [Algebra ℝ R] in
/-- **[BDeSELS14, §5, p. 37]: `∂_z` raises the spinor degree by one**: `β F = r F` gives
`β (∂_z F) = (r + 1) ∂_z F`, from `β ∂_z = ∂_z (β + 1)`. -/
theorem spinEuler_smul_hDirac_smul {F : V} {r : ℂ} (h : S.spinEuler • F = r • F) :
    S.spinEuler • (S.hDirac • F) = (r + 1) • (S.hDirac • F) := by
  rw [← mul_smul, S.spinEuler_mul_hDirac, add_smul, mul_smul, h, smul_comm_complex, add_smul,
    one_smul]

omit [Algebra ℝ R] in
/-- **[BDeSELS14, §5, p. 37]: `∂_z†` lowers the spinor degree by one**: `β F = r F` gives
`β (∂_z† F) = (r − 1) ∂_z† F`, from `β ∂_z† = ∂_z† (β − 1)`. -/
theorem spinEuler_smul_hDiracDagger_smul {F : V} {r : ℂ} (h : S.spinEuler • F = r • F) :
    S.spinEuler • (S.hDiracDagger • F) = (r - 1) • (S.hDiracDagger • F) := by
  rw [← mul_smul, S.spinEuler_mul_hDiracDagger, sub_smul, mul_smul, h, smul_comm_complex, sub_smul,
    one_smul]

omit [Algebra ℝ R] in
/-- **[BDeSELS14, §5, p. 37]: on one spinor degree monogenic and Hermitean monogenic coincide**:
for `β F = r F`, `∂F = 0` iff `∂_z F = 0 = ∂_z† F` (`∂_z F` and `∂_z† F` have the degrees
`r ± 1`). -/
theorem dirac_smul_eq_zero_iff_of_spinEuler {F : V} {r : ℂ} (h : S.spinEuler • F = r • F) :
    S.dirac • F = 0 ↔ S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 := by
  rw [S.dirac_eq, smul_assoc, sub_smul]
  constructor
  · intro h0
    have he : S.hDiracDagger • F = S.hDirac • F :=
      sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left two_ne_zero)
    have h1 := S.spinEuler_smul_hDirac_smul h
    have h2 := S.spinEuler_smul_hDiracDagger_smul h
    rw [he, h1] at h2
    have key : ∀ w : V, (2 : ℂ) • w = (r + 1) • w - (r - 1) • w := fun w => by module
    have h3 : (2 : ℂ) • (S.hDirac • F) = 0 := by rw [key, h2, sub_self]
    have h4 := (smul_eq_zero.1 h3).resolve_left two_ne_zero
    exact ⟨h4, he.trans h4⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, sub_zero, smul_zero]

omit [Algebra ℝ R] in
/-- Vectors of distinct spinor degrees summing to zero vanish. -/
private theorem eq_zero_of_sum_eq_zero {s : Finset ℕ} {v : ℕ → V} (c : ℕ → ℂ)
    (hc : Function.Injective c) (hv : ∀ r ∈ s, S.spinEuler • v r = c r • v r)
    (h0 : ∑ r ∈ s, v r = 0) : ∀ r ∈ s, v r = 0 := by
  let f : Module.End ℂ V := { toFun := fun v => S.spinEuler • v, map_add' := smul_add _
                              map_smul' := fun c v => smul_comm_complex _ c v }
  have hind := (Module.End.eigenspaces_iSupIndep f).comp hc
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind
  exact hind s v (fun r hr => Module.End.mem_eigenspace_iff.2 (hv r hr)) h0

omit [Algebra ℝ R] in
/-- **[BDeSELS14, Proposition 12]**: for `F = ∑_{r=0}^{n} F^r` with `β F^r = r F^r` (the
decomposition of a spinor-valued `F` into the homogeneous parts `F^r : ℂ^{2n} → 𝕊^r`), `F` is
Hermitean monogenic, `∂_z F = 0 = ∂_z† F`, iff every `F^r` is monogenic, `∂F^r = 0`. The paper
restricts to spinor values; any `β`-graded decomposition in a module of the Dirac–Weyl system
works. -/
theorem hermitianMonogenic_iff_forall_monogenic {F : ℕ → V}
    (hβ : ∀ r ∈ range (n + 1), S.spinEuler • F r = (r : ℂ) • F r) :
    S.hDirac • ∑ r ∈ range (n + 1), F r = 0 ∧ S.hDiracDagger • ∑ r ∈ range (n + 1), F r = 0 ↔
      ∀ r ∈ range (n + 1), S.dirac • F r = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ r hr
    rw [smul_sum] at h1 h2
    have e1 := S.eq_zero_of_sum_eq_zero (fun r : ℕ => (r : ℂ) + 1)
      (fun a b h => by simpa using h) (fun r hr => S.spinEuler_smul_hDirac_smul (hβ r hr)) h1
    have e2 := S.eq_zero_of_sum_eq_zero (fun r : ℕ => (r : ℂ) - 1)
      (fun a b h => by simpa using h) (fun r hr => S.spinEuler_smul_hDiracDagger_smul (hβ r hr)) h2
    exact (S.dirac_smul_eq_zero_iff_of_spinEuler (hβ r hr)).2 ⟨e1 r hr, e2 r hr⟩
  · intro h
    rw [smul_sum, smul_sum]
    exact ⟨sum_eq_zero fun r hr => ((S.dirac_smul_eq_zero_iff_of_spinEuler (hβ r hr)).1 (h r hr)).1,
      sum_eq_zero fun r hr => ((S.dirac_smul_eq_zero_iff_of_spinEuler (hβ r hr)).1 (h r hr)).2⟩

end Module

end Hermitean

/-! ## The quaternionic structure: `∂_z^J`, `∂_z^{†J}` -/

section Quaternionic

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p)))

omit [Algebra ℂ R] in
private theorem twistGen_twistJ (j : Fin p) :
    S.twistGen (twistJ p) (Fin.castAdd (p + p) (Fin.castAdd p j)) =
      S.G (Fin.castAdd (p + p) (Fin.natAdd p j)) ∧
    S.twistGen (twistJ p) (Fin.castAdd (p + p) (Fin.natAdd p j)) =
      -S.G (Fin.castAdd (p + p) (Fin.castAdd p j)) ∧
    S.twistGen (twistJ p) (Fin.natAdd (p + p) (Fin.castAdd p j)) =
      -S.G (Fin.natAdd (p + p) (Fin.natAdd p j)) ∧
    S.twistGen (twistJ p) (Fin.natAdd (p + p) (Fin.natAdd p j)) =
      S.G (Fin.natAdd (p + p) (Fin.castAdd p j)) :=
  ⟨sum_twistJ_xc S.G j, sum_twistJ_xd S.G j, sum_twistJ_yc S.G j, sum_twistJ_yd S.G j⟩

/-- **[BDeSELS14, §5, p. 38]: the `𝕁`-images of the Witt vectors**: `𝕁[𝔣_{2j−1}] = −𝔣†_{2j}`,
`𝕁[𝔣_{2j}] = 𝔣†_{2j−1}`, `𝕁[𝔣†_{2j−1}] = −𝔣_{2j}`, `𝕁[𝔣†_{2j}] = 𝔣_{2j−1}` (the same in the
library's Witt basis, the negative of the paper's). -/
theorem twistWitt_twistJ (j : Fin p) :
    S.twistWitt (twistJ p) (Fin.castAdd p j) = -S.wittDagger (Fin.natAdd p j) ∧
    S.twistWitt (twistJ p) (Fin.natAdd p j) = S.wittDagger (Fin.castAdd p j) ∧
    S.twistWittDagger (twistJ p) (Fin.castAdd p j) = -S.witt (Fin.natAdd p j) ∧
    S.twistWittDagger (twistJ p) (Fin.natAdd p j) = S.witt (Fin.castAdd p j) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.twistGen_twistJ j
  simp only [twistWitt, twistWittDagger, h1, h2, h3, h4, witt_eq, wittDagger_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> module

/-- **[BDeSELS14, §5, p. 38]**:
`∂_z^J = 𝕁[∂_z] = ∑ⱼ (∂_{z_{2j}} 𝔣_{2j−1} − ∂_{z_{2j−1}} 𝔣_{2j})`. -/
theorem twistHDirac_twistJ :
    S.twistHDirac (twistJ p) =
      ∑ j, (S.witt (Fin.castAdd p j) * S.dz (Fin.natAdd p j) -
        S.witt (Fin.natAdd p j) * S.dz (Fin.castAdd p j)) := by
  rw [twistHDirac, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [(S.twistWitt_twistJ j).2.2.1, (S.twistWitt_twistJ j).2.2.2, neg_mul]
  abel

/-- **[BDeSELS14, §5, p. 38]**:
`∂_z^{†J} = 𝕁[∂_z†] = ∑ⱼ (∂_{z̄_{2j}} 𝔣†_{2j−1} − ∂_{z̄_{2j−1}} 𝔣†_{2j})`
(the bars are printed on the page; the text layer drops them). -/
theorem twistHDiracDagger_twistJ :
    S.twistHDiracDagger (twistJ p) =
      ∑ j, (S.wittDagger (Fin.castAdd p j) * S.dzc (Fin.natAdd p j) -
        S.wittDagger (Fin.natAdd p j) * S.dzc (Fin.castAdd p j)) := by
  rw [twistHDiracDagger, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [(S.twistWitt_twistJ j).1, (S.twistWitt_twistJ j).2.1, neg_mul]
  abel

/-- **[BDeSELS14, §5, pp. 38–39]: the Hermitean Dirac operators and their `𝕁`-twists through
`∂`, `𝕀[∂]`, `𝕁[∂]`, `𝕂[∂]`**, in the library's signs (the paper's `∂_z`, `∂_z†`, `∂_z^J`,
`∂_z^{†J}` are the negatives of these): `∂_z = −¼(1 + i𝕀)[∂]`, `∂_z† = ¼(1 − i𝕀)[∂]`,
`∂_z^J = −¼(𝕁 + i𝕂)[∂]`, `∂_z^{†J} = ¼(𝕁 − i𝕂)[∂]`. -/
theorem hDirac_quaternionic_eq :
    S.hDirac = (-(1 / 4 : ℂ)) • (S.dirac + Complex.I • S.twistDirac (twistI (p + p))) ∧
    S.hDiracDagger = (1 / 4 : ℂ) • (S.dirac - Complex.I • S.twistDirac (twistI (p + p))) ∧
    S.twistHDirac (twistJ p) =
      (-(1 / 4 : ℂ)) • (S.twistDirac (twistJ p) + Complex.I • S.twistDirac (twistK p)) ∧
    S.twistHDiracDagger (twistJ p) =
      (1 / 4 : ℂ) • (S.twistDirac (twistJ p) - Complex.I • S.twistDirac (twistK p)) := by
  refine ⟨?_, ?_, S.twistHDirac_eq _, S.twistHDiracDagger_eq _⟩
  · rw [← twistHDirac_one, twistHDirac_eq, one_mul, twistDirac_one]
  · rw [← twistHDiracDagger_one, twistHDiracDagger_eq, one_mul, twistDirac_one]

/-- **[BDeSELS14, §5, p. 39]: conversely** `∂ = 2(∂_z† − ∂_z)`, `i𝕀[∂] = −2(∂_z + ∂_z†)`,
`𝕁[∂] = 2(∂_z^{†J} − ∂_z^J)`, `i𝕂[∂] = −2(∂_z^J + ∂_z^{†J})`: the printed
`∂ = 2(∂_z − ∂_z†)`, `i𝕀[∂] = 2(∂_z + ∂_z†)`, `𝕁[∂] = 2(∂_z^J − ∂_z^{†J})`,
`i𝕂[∂] = 2(∂_z^J + ∂_z^{†J})` in the library's signs. -/
theorem quaternionic_dirac_eq :
    S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
    Complex.I • S.twistDirac (twistI (p + p)) = (-2 : ℂ) • (S.hDirac + S.hDiracDagger) ∧
    S.twistDirac (twistJ p) =
      (2 : ℂ) • (S.twistHDiracDagger (twistJ p) - S.twistHDirac (twistJ p)) ∧
    Complex.I • S.twistDirac (twistK p) =
      (-2 : ℂ) • (S.twistHDirac (twistJ p) + S.twistHDiracDagger (twistJ p)) := by
  refine ⟨S.dirac_eq, ?_, S.twistDirac_eq_twistHDirac _, S.I_smul_twistDirac_mul_twistI _⟩
  have h := S.I_smul_twistDirac_mul_twistI 1
  rwa [one_mul, twistHDirac_one, twistHDiracDagger_one] at h

section Module

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

/-- **[BDeSELS14, Definition 2]: quaternionic monogenicity**, the system (15):
`∂F = 0`, `𝕀_{4p}[∂]F = 0`, `𝕁_{4p}[∂]F = 0`, `𝕂_{4p}[∂]F = 0`. -/
def IsQuaternionicMonogenic (F : V) : Prop :=
  S.dirac • F = 0 ∧ S.twistDirac (twistI (p + p)) • F = 0 ∧ S.twistDirac (twistJ p) • F = 0 ∧
    S.twistDirac (twistK p) • F = 0

/-- **[BDeSELS14, Proposition 13]**: `F` is quaternionic monogenic iff
`∂_z F = ∂_z† F = ∂_z^J F = ∂_z^{†J} F = 0`. -/
theorem isQuaternionicMonogenic_iff (F : V) :
    S.IsQuaternionicMonogenic F ↔
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧ S.twistHDirac (twistJ p) • F = 0 ∧
        S.twistHDiracDagger (twistJ p) • F = 0 := by
  have h1 := S.dirac_twistI_eq_zero_iff F
  have h2 := S.twistDirac_eq_zero_iff (twistJ p) F
  rw [← twistK] at h2
  unfold IsQuaternionicMonogenic
  tauto

end Module

omit [Algebra ℂ R] in
/-- **[BDeSELS14, §3.2, §5]: `∂`, `𝕀[∂]`, `𝕁[∂]`, `𝕂[∂]` factorize the Laplacian**: each squares
to `−Δ` (`𝕀`, `𝕁`, `𝕂` orthogonal). -/
theorem quaternionic_dirac_sq :
    S.dirac * S.dirac = -S.laplacian ∧
    S.twistDirac (twistI (p + p)) * S.twistDirac (twistI (p + p)) = -S.laplacian ∧
    S.twistDirac (twistJ p) * S.twistDirac (twistJ p) = -S.laplacian ∧
    S.twistDirac (twistK p) * S.twistDirac (twistK p) = -S.laplacian := by
  refine ⟨?_, S.twistDirac_sq (transpose_mul_self_of twistI_transpose twistI_mul_self),
    S.twistDirac_sq (transpose_mul_self_of twistJ_transpose twistJ_mul_self),
    S.twistDirac_sq (transpose_mul_self_of twistK_transpose twistK_mul_self)⟩
  rw [← twistDirac_one]
  exact S.twistDirac_sq (by rw [transpose_one, one_mul])

omit [Algebra ℂ R] in
/-- **[BDeSELS14, §3.2, §5]: `∂`, `𝕀[∂]`, `𝕁[∂]`, `𝕂[∂]` pairwise anticommute** (`𝕀`, `𝕁`, `𝕂`
skew and pairwise anticommuting). -/
theorem quaternionic_dirac_anticomm :
    S.dirac * S.twistDirac (twistI (p + p)) + S.twistDirac (twistI (p + p)) * S.dirac = 0 ∧
    S.dirac * S.twistDirac (twistJ p) + S.twistDirac (twistJ p) * S.dirac = 0 ∧
    S.dirac * S.twistDirac (twistK p) + S.twistDirac (twistK p) * S.dirac = 0 ∧
    S.twistDirac (twistI (p + p)) * S.twistDirac (twistJ p) +
      S.twistDirac (twistJ p) * S.twistDirac (twistI (p + p)) = 0 ∧
    S.twistDirac (twistI (p + p)) * S.twistDirac (twistK p) +
      S.twistDirac (twistK p) * S.twistDirac (twistI (p + p)) = 0 ∧
    S.twistDirac (twistJ p) * S.twistDirac (twistK p) +
      S.twistDirac (twistK p) * S.twistDirac (twistJ p) = 0 := by
  rw [← twistDirac_one]
  exact ⟨S.twistDirac_anticomm (one_transpose_mul_add_of twistI_transpose),
    S.twistDirac_anticomm (one_transpose_mul_add_of twistJ_transpose),
    S.twistDirac_anticomm (one_transpose_mul_add_of twistK_transpose),
    S.twistDirac_anticomm
      (transpose_mul_add_of twistI_transpose twistJ_transpose twistI_mul_twistJ),
    S.twistDirac_anticomm
      (transpose_mul_add_of twistI_transpose twistK_transpose twistI_mul_twistK),
    S.twistDirac_anticomm
      (transpose_mul_add_of twistJ_transpose twistK_transpose twistJ_mul_twistK)⟩

end Quaternionic

end DiracWeylSystem

end ClassicalAnalysis
