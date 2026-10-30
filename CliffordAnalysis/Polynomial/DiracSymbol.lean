/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Basis
public import CliffordAnalysis.Polynomial.LinearSubstitution
public import Mathlib.LinearAlgebra.Determinant
public import CliffordAnalysis.Euclidean.ComplexStructure
public import CliffordAnalysis.Polynomial.CliffordHStar
public import CliffordAnalysis.Polynomial.SpinAction
public import CliffordAnalysis.Scalar.FischerTheorem
public import Mathlib.Algebra.MvPolynomial.Funext

/-!
# The symbol of the Dirac operator

[BDS82, 8.5, pp. 47–48]: the system of partial differential equations of `D = ∑ eᵢ ∂ᵢ` is (strongly)
elliptic. Its symbol at `ξ` is left multiplication `θ(ξ)` by `ξ = ∑ ξᵢ eᵢ` on `Cl_{0,n}`, and
`θ(ξ)² = −|ξ|²`, so `(det θ(ξ))² = |ξ|^{2·2ⁿ}` — the source's `(det θ(D))² = Δ^{2ⁿ}` — and `θ(ξ)` is
invertible for `ξ ≠ 0`.

## Main results

* `det_mulLeft_ι_sq` — `(det θ(ξ))² = |ξ|^{2·2ⁿ}`.
* `det_mulLeft_ι_ne_zero` — **ellipticity**.
* `det_mulLeft_ι` — **`det θ(ξ) = |ξ|^{2ⁿ}`**, `n ≥ 1`, with its sign: for a unit `u` the matrix of
  `θ(u)` in the basis `e_A` is an orthogonal complex structure, `θ(u)² = −1`, `θ(u)ᵀ = θ(ū) = −θ(u)`
  (`leftMulMatrix_cliffordConj`), so of determinant `1` (`det_mulLeft_ι_of_unit`, through
  `Euclidean/ComplexStructure.lean`).
* `coe_det_diracSymbolMatrix_derivation` — **`det θ(D) = Δ^{2^{n−1}}`**, the source's statement: the
  polynomial matrix `Θ(X) = ∑ᵢ Xᵢ θ(eᵢ)` (`diracSymbolMatrix`) has `det Θ = |X|^{2ⁿ}`
  (`det_diracSymbolMatrix`, both sides agreeing at every real point), and substituting the commuting
  derivations `∂ᵢ` for the `Xᵢ` (`Scalar/FischerOperator.lean`) turns `|X|²` into `Δ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace CliffordAnalysis

variable {n : ℕ}

/-- The symbol squares to a scalar: `ξ ξ a = −|ξ|² a`. -/
theorem mulLeft_ι_sq (ξ : Fin n → ℝ) :
    LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ) ∘ₗ
        LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ) =
      (-∑ k, ξ k ^ 2) • LinearMap.id := by
  ext a
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    CliffordAlgebra.ι_sq_scalar,
    euclideanQuadraticForm_eq_neg_sum, LinearMap.smul_apply, LinearMap.id_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

/-- **`(det θ(ξ))² = |ξ|^{2·2ⁿ}`** [BDS82, 8.5, pp. 47–48], `θ(ξ)` left multiplication by `ξ` on
`Cl_{0,n}`, of dimension `2ⁿ`. -/
theorem det_mulLeft_ι_sq (ξ : Fin n → ℝ) :
    LinearMap.det (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ)) ^ 2 =
      (∑ k, ξ k ^ 2) ^ (2 ^ n) := by
  rw [sq, ← LinearMap.det_comp, mulLeft_ι_sq, LinearMap.det_smul, LinearMap.det_id, mul_one,
    finrank_euclideanCliffordAlgebra, neg_pow]
  rcases n with _ | n
  · simp
  · rw [pow_succ, pow_mul, ← pow_mul, mul_comm (2 ^ n) 2, pow_mul, neg_one_sq, one_pow, one_mul]

/-- **The Dirac operator is elliptic** [BDS82, 8.5, p. 47]: its symbol, left multiplication by
`ξ ≠ 0`, is invertible. -/
theorem det_mulLeft_ι_ne_zero {ξ : Fin n → ℝ} (hξ : ξ ≠ 0) :
    LinearMap.det (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ)) ≠ 0 := by
  intro h
  have h2 := det_mulLeft_ι_sq ξ
  rw [h, zero_pow two_ne_zero] at h2
  have hS : 0 < ∑ k, ξ k ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
    exact Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩
  exact (pow_pos hS _).ne' h2.symm

/-- For a unit vector `u`, the matrix of `θ(u)` in the basis `e_A` is an orthogonal complex
structure, `θ(u)² = −1`, `θ(u)ᵀ = θ(ū) = −θ(u)`, so its determinant is `1`. -/
theorem det_mulLeft_ι_of_unit (hn : 0 < n) {u : Fin n → ℝ} (hu : ∑ k, u k ^ 2 = 1) :
    LinearMap.det (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) u)) = 1 := by
  set M := Algebra.leftMulMatrix (euclideanCliffordBasis n)
    (CliffordAlgebra.ι (euclideanQuadraticForm n) u)
  have hdet :
      LinearMap.det (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) u)) =
        M.det := by
    rw [← LinearMap.det_toMatrix (euclideanCliffordBasis n)]
    rfl
  have hMM : M * M = -1 := by
    rw [← map_mul, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, hu,
      AlgHom.commutes, map_neg, map_one]
  have hMt : Mᵀ * M = 1 := by
    rw [← leftMulMatrix_cliffordConj, cliffordConj_ι, map_neg, neg_mul, hMM, neg_neg]
  have hcard : Fintype.card (Finset (Fin n)) = Fintype.card (Fin 2 × Fin (2 ^ (n - 1))) := by
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, ← pow_succ', Nat.sub_add_cancel hn]
  set e := Fintype.equivOfCardEq hcard
  have h1 : (Matrix.reindex e e M) * (Matrix.reindex e e M) = -1 := by
    rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hMM]
    ext i j
    simp [Matrix.one_apply, e.symm.injective.eq_iff]
  have h2 : (Matrix.reindex e e M)ᵀ * (Matrix.reindex e e M) = 1 := by
    rw [Matrix.transpose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, hMt, Matrix.submatrix_one_equiv]
  rw [hdet, ← Matrix.det_reindex_self e, det_eq_one_of_complexStructure h1 h2]

/-- **`det θ(ξ) = |ξ|^{2ⁿ}`** [BDS82, 8.5, pp. 47–48], `n ≥ 1`: the source's
`det θ(D) = Δ^{2^{n−1}}` at the level of the symbol, with its sign. -/
theorem det_mulLeft_ι (hn : 0 < n) (ξ : Fin n → ℝ) :
    LinearMap.det (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ)) =
      (∑ k, ξ k ^ 2) ^ (2 ^ (n - 1)) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have hS : (∑ k : Fin n, (0 : Fin n → ℝ) k ^ 2) = 0 := by simp
    rw [map_zero, LinearMap.mulLeft_zero_eq_zero, LinearMap.det_zero' (euclideanCliffordBasis n),
      hS, zero_pow (pow_ne_zero _ two_ne_zero)]
  set S := ∑ k, ξ k ^ 2
  have hS : 0 < S := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hξ
    exact Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩
  set r := Real.sqrt S
  have hr : 0 < r := Real.sqrt_pos.mpr hS
  have hr2 : r ^ 2 = S := Real.sq_sqrt hS.le
  set u := r⁻¹ • ξ
  have hu : ∑ k, u k ^ 2 = 1 := by
    simp only [u, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow, hr2]
    exact inv_mul_cancel₀ hS.ne'
  have hξu : ξ = r • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hmul : LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ) =
      r • LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) u) := by
    ext a
    rw [hξu, map_smul, LinearMap.mulLeft_apply, LinearMap.smul_apply, LinearMap.mulLeft_apply,
      smul_mul_assoc]
  rw [hmul, LinearMap.det_smul, det_mulLeft_ι_of_unit hn hu, mul_one,
    finrank_euclideanCliffordAlgebra, ← hr2, ← pow_mul, ← pow_succ', Nat.sub_add_cancel hn]

/-! ### `det θ(D) = Δ^{2^{n−1}}` [BDS82, 8.5] -/

variable (n) in
/-- The symbol as a matrix of linear polynomials, `Θ(X) = ∑ᵢ Xᵢ θ(eᵢ)`. -/
def diracSymbolMatrix : Matrix (Finset (Fin n)) (Finset (Fin n)) (MvPolynomial (Fin n) ℝ) :=
  ∑ i, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) •
    (Algebra.leftMulMatrix (euclideanCliffordBasis n)
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))).map MvPolynomial.C

theorem eval_det_diracSymbolMatrix (hn : 0 < n) (ξ : Fin n → ℝ) :
    MvPolynomial.eval ξ (diracSymbolMatrix n).det = (∑ k, ξ k ^ 2) ^ (2 ^ (n - 1)) := by
  rw [RingHom.map_det]
  have hM : (MvPolynomial.eval ξ).mapMatrix (diracSymbolMatrix n) =
      Algebra.leftMulMatrix (euclideanCliffordBasis n)
        (CliffordAlgebra.ι (euclideanQuadraticForm n) ξ) := by
    rw [ι_eq_sum_smul_generator, map_sum]
    ext A B
    simp [diracSymbolMatrix, Matrix.sum_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [hM, ← det_mulLeft_ι hn ξ, ← LinearMap.det_toMatrix (euclideanCliffordBasis n)]
  rfl

/-- **`det Θ(X) = |X|^{2ⁿ}` as polynomials**, `n ≥ 1`: both sides agree at every real point. -/
theorem det_diracSymbolMatrix (hn : 0 < n) :
    (diracSymbolMatrix n).det = (∑ k, MvPolynomial.X k ^ 2) ^ (2 ^ (n - 1)) :=
  MvPolynomial.funext fun ξ => by
    rw [eval_det_diracSymbolMatrix hn]
    simp

open scoped IsMulCommutative in
/-- **`det θ(D) = Δ^{2^{n−1}}`** [BDS82, 8.5, pp. 47–48], `n ≥ 1`: in the commutative algebra of
constant-coefficient differential operators, the determinant of the matrix `θ(∂) = ∑ᵢ ∂ᵢ θ(eᵢ)` of
the Dirac operator is a power of `|x|²(∂) = Δ` (`fischerOperator_scalarRadiusSquared`). -/
theorem det_diracSymbolMatrix_derivation (hn : 0 < n) :
    ((MvPolynomial.aeval (derivationGenerator n)).mapMatrix (diracSymbolMatrix n)).det =
      MvPolynomial.aeval (derivationGenerator n) (scalarRadiusSquared n) ^ (2 ^ (n - 1)) := by
  rw [← AlgHom.map_det, det_diracSymbolMatrix hn, map_pow]
  rfl

open scoped IsMulCommutative in
/-- `det θ(D)`, as an operator on polynomials, is `Δ^{2^{n−1}}`. -/
theorem coe_det_diracSymbolMatrix_derivation (hn : 0 < n) :
    ((((MvPolynomial.aeval (derivationGenerator n)).mapMatrix (diracSymbolMatrix n)).det :
      derivationAlgebra n) : Module.End ℝ (MvPolynomial (Fin n) ℝ)) =
      (scalarLaplacian (n := n)) ^ (2 ^ (n - 1)) := by
  rw [det_diracSymbolMatrix_derivation hn, SubmonoidClass.coe_pow]
  congr 1
  exact LinearMap.ext fun h => fischerOperator_scalarRadiusSquared h

end CliffordAnalysis
