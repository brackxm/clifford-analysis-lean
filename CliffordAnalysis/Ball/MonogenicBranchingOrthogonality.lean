/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.MonogenicEmbeddingFactor
public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicBasis
public import CliffordAnalysis.Ball.CliffordGegenbauerOrthogonality

/-!
# Orthogonality of the branching of spherical monogenics: [BDeSL12, Theorem 1, p. 305]

Theorem 1 of [BDeSL12] calls the decomposition
`M_k(ℝ^m, Cl_m) = ⨁_{j=0}^k X^{(k−j)}_{m,j} M_j(ℝ^{m−1}, Cl_m)`
(`Polynomial/MonogenicEmbeddingFactor.lean`) orthogonal, with respect to the `L²`-inner product on the
unit ball `B_m`, as for the decomposition (2) of the spherical harmonics ([BDeSL12, p. 305]).  This file proves, for `m = n + 1 ≥ 2`, `j ≠ j'`,
`Q ∈ M_j(ℝ^{m−1}, Cl_m)`, `Q' ∈ M_{j'}(ℝ^{m−1}, Cl_m)` and any `s`, `s'`:

* `ballInner_monogenicBranching_eq_zero`: the Clifford-valued
  `∫_{B_m} (X^{(k−j)}_{m,j} Q)‾ X^{(k−j')}_{m,j'} Q' dx = 0` (`gegenbauerInner 0`, the inner product of
  `Ball/CliffordGegenbauerOrthogonality.lean` at `α = 0`), and more generally with the weight
  `(1 − |x|²)^α`, `α > −1` (`gegenbauerInner_monogenicEmbeddingFactor_mul_eq_zero`);
* the same on the unit sphere (`sphereInner_monogenicEmbeddingFactor_mul_eq_zero`) and for the
  Gaussian pairing (`hermiteInner_monogenicEmbeddingFactor_mul_eq_zero`).
* `monogenicEmbeddingFactor_mul_mem_branchPieceSpan`: for every `Q`, `X^{(s)}_{m,j} Q` is a
  combination of the block Fischer pieces of `Q` and `e_m Q` (`branchPieceSpan`).

Since the pairing is Clifford-valued, its scalar part, the real inner product of `L²(B_m; Cl_m)`,
vanishes too.

The proof uses the splitting `ℝ^m = ℝ^{m−1} × ℝ` of [DSS92, II.4] (`firstBlock n 1`,
`secondBlock n 1`): `M_j(ℝ^{m−1}, Cl_m) ⊆ M⁺_{(j,0)}` (`lowerMonogenicSubmodule_le_separatelyMonogenic`),
and `X^{(s)}_{m,j} Q` is a combination of the block Fischer pieces `x̲^{ε₁} (x_m e_m)^{ε₂} |x̲|^{2i}
x_m^{2i'} f`, `f ∈ M⁺_{(j,0)}`, since `F^{(s)}_{m,j}` is a polynomial in `|x̲|²` and `x_m`; pieces over
`M⁺_{(j,0)}` and `M⁺_{(j',0)}` are orthogonal for the Gaussian pairing (`hermiteInner_sepSpan_eq_zero`,
`Spherical/Polyaxial/SeparatelyMonogenicBasis.lean`), and on homogeneous polynomials the ball and
sphere pairings are multiples of the Gaussian one (`gegenbauerInner_eq_smul_hermiteInner`,
`hermiteInner_eq_zero_iff_sphereInner_eq_zero`).  No hypothesis on `m − 2 + 2j` is needed here.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis Finset MvPolynomial CliffordPolynomial

variable {n : ℕ}

/-! ### `M_j(ℝ^{m−1}, Cl_m)` inside `M⁺_{(j,0)}` -/

/-- `x_T f = e_m x_m f` for the second block `T = {m}`. -/
private theorem blockPosition_secondBlock_one (f : CliffordPolynomial (n + 1)) :
    blockPosition (secondBlock n 1) f =
      ofClifford (euclideanCliffordGenerator (Fin.last n)) * (coordinate (Fin.last n) * f) := by
  rw [blockPosition_apply, secondBlock_one, sum_singleton, smul_eq_ofClifford_mul,
    polynomialCoordinateMultiplication_eq_mul]

/-- `M_j(ℝ^{m−1}, Cl_m) ⊆ M⁺_{(j,0)}` for the splitting `ℝ^m = ℝ^{m−1} × ℝ`. -/
theorem lowerMonogenicSubmodule_le_separatelyMonogenic (j : ℕ) :
    lowerMonogenicSubmodule n j ≤
      separatelyMonogenicSubmodule (firstBlock n 1) (secondBlock n 1) j 0 := by
  intro Q hQ
  obtain ⟨hQh, hQD, hQm⟩ := mem_lowerMonogenicSubmodule.mp hQ
  have hd : Disjoint (firstBlock n 1) (secondBlock n 1) := twoBlocks_disjoint n 1 0 1 (by decide)
  have hc : firstBlock n 1 ∪ secondBlock n 1 = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact Fin.addCases (fun i => Or.inl (castAdd_mem_firstBlock i))
      (fun j => Or.inr (natAdd_mem_secondBlock j)) i
  have hDT : blockDirac (secondBlock n 1) Q = 0 := by
    rw [blockDirac_apply, secondBlock_one, sum_singleton, hQm, smul_zero]
  have hET : blockEuler (secondBlock n 1) Q = 0 := by
    rw [blockEuler_apply, secondBlock_one, sum_singleton, hQm, map_zero]
  refine mem_separatelyMonogenicSubmodule.mpr ⟨?_, hDT, ?_, by rw [hET, Nat.cast_zero, zero_smul]⟩
  · have h := polynomialDirac_eq_blockDirac_add hd hc Q
    rw [hQD, hDT, add_zero] at h
    exact h.symm
  · have h := polynomialEuler_eq_blockEuler_add hd hc Q
    rw [polynomialEuler_eq_nsmul_of_mem_homogeneous hQh, hET, add_zero] at h
    rw [← h, Nat.cast_smul_eq_nsmul]

/-- `M_j(ℝ^{m−1}, Cl_m)` is stable under `Q ↦ e_m Q`. -/
private theorem gen_last_mul_mem_lowerMonogenicSubmodule {j : ℕ} {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ lowerMonogenicSubmodule n j) :
    ofClifford (euclideanCliffordGenerator (Fin.last n)) * Q ∈ lowerMonogenicSubmodule n j := by
  obtain ⟨hQh, hQD, hQm⟩ := mem_lowerMonogenicSubmodule.mp hQ
  have hSQ : blockDirac (firstBlock n 1) Q = 0 :=
    (mem_separatelyMonogenicSubmodule.mp (lowerMonogenicSubmodule_le_separatelyMonogenic j hQ)).1
  have hd : Disjoint (firstBlock n 1) (secondBlock n 1) := twoBlocks_disjoint n 1 0 1 (by decide)
  have hc : firstBlock n 1 ∪ secondBlock n 1 = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact Fin.addCases (fun i => Or.inl (castAdd_mem_firstBlock i))
      (fun j => Or.inr (natAdd_mem_secondBlock j)) i
  rw [← smul_eq_ofClifford_mul]
  refine mem_lowerMonogenicSubmodule.mpr ⟨Submodule.smul_mem _ _ hQh, ?_, by
    rw [LinearMap.map_smul, hQm, smul_zero]⟩
  rw [polynomialDirac_eq_blockDirac_add hd hc, blockDirac_apply, blockDirac_apply, secondBlock_one,
    sum_singleton, LinearMap.map_smul, hQm, smul_zero, smul_zero, add_zero]
  rw [blockDirac_apply] at hSQ
  have : ∀ i ∈ firstBlock n 1, euclideanCliffordGenerator i •
      polynomialPartialDerivative i (euclideanCliffordGenerator (Fin.last n) • Q) =
      -(euclideanCliffordGenerator (Fin.last n) •
        (euclideanCliffordGenerator i • polynomialPartialDerivative i Q)) := by
    intro i hi
    obtain ⟨i, -, rfl⟩ := mem_map.mp hi
    have hne : Fin.castAddEmb 1 i ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
    rw [LinearMap.map_smul, smul_smul, smul_smul,
      eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute hne)]
    exact neg_smul _ _
  rw [sum_congr rfl this, sum_neg_distrib, ← smul_sum, hSQ, smul_zero, neg_zero]

/-! ### The summands as combinations of block Fischer pieces -/

/-- The span `⨆_c W_{j,0,c}` of the block Fischer pieces `x_S^{ε₁} x_T^{ε₂} r_S^{2i} r_T^{2i'} f`,
`f ∈ M⁺_{(j,0)}`, of all codegrees, for the splitting `ℝ^m = ℝ^{m−1} × ℝ`. -/
private def branchSpace (n j : ℕ) : Submodule ℝ (CliffordPolynomial (n + 1)) :=
  ⨆ c, sepSpan n 1 j 0 c

private theorem neg_mul'' (a b : CliffordPolynomial (n + 1)) : -a * b = -(a * b) := neg_mul a b

private theorem mul_neg'' (a b : CliffordPolynomial (n + 1)) : a * -b = -(a * b) := mul_neg a b

private theorem gen_last_mul_self :
    ofClifford (euclideanCliffordGenerator (Fin.last n)) *
      ofClifford (euclideanCliffordGenerator (Fin.last n)) = (-1 : CliffordPolynomial (n + 1)) := by
  rw [ofClifford_mul_ofClifford, euclideanCliffordGenerator_sq]
  change (-1 : EuclideanCliffordAlgebra (n + 1)) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin (n + 1)) ℝ) = _
  rw [TensorProduct.neg_tmul, Algebra.TensorProduct.one_def]

private theorem ofMvPolynomial_smul'(r : ℝ) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    ofMvPolynomial (r • p) = r • ofMvPolynomial p := by
  simp only [ofMvPolynomial, tmul, TensorProduct.tmul_smul]

private theorem pow_apply_eq_ofMvPolynomial_mul
    (L : CliffordPolynomial (n + 1) →ₗ[ℝ] CliffordPolynomial (n + 1))
    (p : MvPolynomial (Fin (n + 1)) ℝ) (hL : ∀ f, L f = ofMvPolynomial p * f) (i : ℕ)
    (f : CliffordPolynomial (n + 1)) : (L ^ i) f = ofMvPolynomial (p ^ i) * f := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_apply_eq_comp, ih, hL, pow_succ', ofMvPolynomial_mul,
      ← mul_assoc]

private theorem gen_mul_ofMvPolynomial (p : MvPolynomial (Fin (n + 1)) ℝ)
    (w : CliffordPolynomial (n + 1)) :
    ofClifford (euclideanCliffordGenerator (Fin.last n)) * (ofMvPolynomial p * w) =
      ofMvPolynomial p * (ofClifford (euclideanCliffordGenerator (Fin.last n)) * w) := by
  rw [← mul_assoc, ← mul_assoc, (commute_ofMvPolynomial p _).eq]

private theorem lowerPosition_mul_ofMvPolynomial (p : MvPolynomial (Fin (n + 1)) ℝ)
    (w : CliffordPolynomial (n + 1)) :
    lowerPosition n * (ofMvPolynomial p * w) = ofMvPolynomial p * (lowerPosition n * w) := by
  rw [← mul_assoc, ← mul_assoc, (commute_ofMvPolynomial p _).eq]

/-- `r_S^{2i} r_T^{2i'} f = |x̲|^{2i} x_m^{2i'} f`. -/
private theorem radialMonomial_eq (i i' : ℕ) (f : CliffordPolynomial (n + 1)) :
    radialMonomial (firstBlock n 1) (secondBlock n 1) i i' f =
      ofMvPolynomial (lowerRadiusSq n ^ i * X (Fin.last n) ^ (2 * i')) * f := by
  have hS : ∀ g, blockRadiusSqMap (firstBlock n 1) g = ofMvPolynomial (lowerRadiusSq n) * g := by
    intro g
    rw [blockRadiusSqMap_apply, blockPosition_firstBlock_eq_mul, blockPosition_firstBlock_eq_mul,
      ← mul_assoc, lowerPosition_mul_self, neg_mul'', neg_neg]
  have hT : ∀ g, blockRadiusSqMap (secondBlock n 1) g = ofMvPolynomial (X (Fin.last n) ^ 2) * g := by
    intro g
    simp only [blockRadiusSqMap_apply, blockPosition_secondBlock_one, coordinate,
      gen_mul_ofMvPolynomial]
    rw [← mul_assoc (ofClifford _) (ofClifford _) g, gen_last_mul_self, neg_mul'', one_mul,
      mul_neg'', mul_neg'', neg_neg, ← mul_assoc, ← ofMvPolynomial_mul, ← pow_two]
  rw [radialMonomial, pow_apply_eq_ofMvPolynomial_mul _ _ hS, pow_apply_eq_ofMvPolynomial_mul _ _ hT,
    ← mul_assoc, ← ofMvPolynomial_mul, ← pow_mul]

/-- **The pieces of `Q` and `e_m Q`**: the span of the block Fischer pieces
`x̲^{ε₁} (x_m e_m)^{ε₂} |x̲|^{2i} x_m^{2i'} R`, `R ∈ {Q, e_m Q}`, for the splitting
`ℝ^m = ℝ^{m−1} × ℝ`. -/
def branchPieceSpan (n : ℕ) (Q : CliffordPolynomial (n + 1)) :
    Submodule ℝ (CliffordPolynomial (n + 1)) :=
  Submodule.span ℝ {x | ∃ (i i' : ℕ) (e₁ e₂ : Bool), x = sepPiece n 1 i i' e₁ e₂ Q ∨
    x = sepPiece n 1 i i' e₁ e₂ (ofClifford (euclideanCliffordGenerator (Fin.last n)) * Q)}

/-- The monomials `|x̲|^{2i} x_m^a R` and `x̲ |x̲|^{2i} x_m^a R` lie in every span containing the pieces
of `R` and of `e_m R`. -/
private theorem monomial_mul_mem_of_sepPiece {W : Submodule ℝ (CliffordPolynomial (n + 1))}
    {R : CliffordPolynomial (n + 1)}
    (hR : ∀ i i' e₁ e₂, sepPiece n 1 i i' e₁ e₂ R ∈ W ∧
      sepPiece n 1 i i' e₁ e₂ (ofClifford (euclideanCliffordGenerator (Fin.last n)) * R) ∈ W)
    (i a : ℕ) :
    ofMvPolynomial (lowerRadiusSq n ^ i * X (Fin.last n) ^ a) * R ∈ W ∧
      lowerPosition n * (ofMvPolynomial (lowerRadiusSq n ^ i * X (Fin.last n) ^ a) * R) ∈ W := by
  rcases Nat.even_or_odd' a with ⟨i', rfl | rfl⟩
  · have h1 := (hR i i' false false).1
    have h2 := (hR i i' true false).1
    rw [sepPiece_ff, radialMonomial_eq] at h1
    rw [sepPiece_tf, radialMonomial_eq, blockPosition_firstBlock_eq_mul] at h2
    exact ⟨h1, h2⟩
  · have heq : blockPosition (secondBlock n 1) (radialMonomial (firstBlock n 1) (secondBlock n 1) i i'
        (-(ofClifford (euclideanCliffordGenerator (Fin.last n)) * R))) =
        ofMvPolynomial (lowerRadiusSq n ^ i * X (Fin.last n) ^ (2 * i' + 1)) * R := by
      rw [radialMonomial_eq, blockPosition_secondBlock_one, coordinate, mul_neg'', mul_neg'',
        mul_neg'', gen_mul_ofMvPolynomial, gen_mul_ofMvPolynomial, ← mul_assoc (ofClifford _),
        gen_last_mul_self, neg_mul'', one_mul, mul_neg'', mul_neg'', neg_neg, ← mul_assoc,
        ← ofMvPolynomial_mul]
      congr 2
      ring
    have h1 := neg_mem (hR i i' false true).2
    have h2 := neg_mem (hR i i' true true).2
    rw [← map_neg, sepPiece_ft, heq] at h1
    rw [← map_neg, sepPiece_tt, heq, blockPosition_firstBlock_eq_mul] at h2
    exact ⟨h1, h2⟩

/-- `p R` and `x̲ p R` lie in such a span for every polynomial `p` in `|x̲|²` and `x_m`. -/
private theorem mul_mem_of_sepPiece {W : Submodule ℝ (CliffordPolynomial (n + 1))}
    {R : CliffordPolynomial (n + 1)}
    (hR : ∀ i i' e₁ e₂, sepPiece n 1 i i' e₁ e₂ R ∈ W ∧
      sepPiece n 1 i i' e₁ e₂ (ofClifford (euclideanCliffordGenerator (Fin.last n)) * R) ∈ W)
    {p : MvPolynomial (Fin (n + 1)) ℝ} (hp : p ∈ Algebra.adjoin ℝ {lowerRadiusSq n, X (Fin.last n)}) :
    ofMvPolynomial p * R ∈ W ∧ lowerPosition n * (ofMvPolynomial p * R) ∈ W := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨i, a, rfl⟩ := (Submonoid.mem_closure_pair _ _ _).mp hx
      exact monomial_mul_mem_of_sepPiece hR i a
  | zero => simp
  | add x y _ _ hx hy =>
      rw [ofMvPolynomial_add, add_mul, mul_add]
      exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
  | smul r x _ hx =>
      rw [ofMvPolynomial_smul', smul_mul_assoc, mul_smul_comm]
      exact ⟨Submodule.smul_mem _ r hx.1, Submodule.smul_mem _ r hx.2⟩

/-- `|x|² = |x̲|² + x_m²`. -/
private theorem polyRadiusSq_eq : polyRadiusSq ℝ (n + 1) = lowerRadiusSq n + X (Fin.last n) ^ 2 := by
  rw [polyRadiusSq, Fin.sum_univ_castSucc, lowerRadiusSq]

/-- `F^{(s)}_{m,j}` is a polynomial in `|x̲|²` and `x_m`. -/
private theorem harmonicEmbeddingFactor_mem_adjoin (j s : ℕ) :
    harmonicEmbeddingFactor ℝ n j s ∈ Algebra.adjoin ℝ {lowerRadiusSq n, X (Fin.last n)} := by
  have hX : X (Fin.last n) ∈ Algebra.adjoin ℝ {lowerRadiusSq n, X (Fin.last n)} :=
    Algebra.subset_adjoin (by simp)
  have hρ : lowerRadiusSq n ∈ Algebra.adjoin ℝ {lowerRadiusSq n, X (Fin.last n)} :=
    Algebra.subset_adjoin (by simp)
  refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ (Subalgebra.mul_mem _
    (Subalgebra.algebraMap_mem _ _) (Subalgebra.pow_mem _ hX _)) (Subalgebra.pow_mem _ ?_ _)
  rw [polyRadiusSq_eq]
  exact Subalgebra.add_mem _ hρ (Subalgebra.pow_mem _ hX _)

/-- **`X^{(s)}_{m,j} Q` is a combination of the pieces of `Q` and `e_m Q`**, for every `Q`. -/
theorem monogenicEmbeddingFactor_mul_mem_branchPieceSpan (j s : ℕ) (Q : CliffordPolynomial (n + 1)) :
    monogenicEmbeddingFactor n j s * Q ∈ branchPieceSpan n Q := by
  set E := ofClifford (euclideanCliffordGenerator (Fin.last n)) (n := n + 1)
  have mem : ∀ {x}, (∃ (i i' : ℕ) (e₁ e₂ : Bool), x = sepPiece n 1 i i' e₁ e₂ Q ∨
      x = sepPiece n 1 i i' e₁ e₂ (E * Q)) → x ∈ branchPieceSpan n Q :=
    fun hx => Submodule.subset_span hx
  have hQ : ∀ i i' e₁ e₂, sepPiece n 1 i i' e₁ e₂ Q ∈ branchPieceSpan n Q ∧
      sepPiece n 1 i i' e₁ e₂ (E * Q) ∈ branchPieceSpan n Q :=
    fun i i' e₁ e₂ => ⟨mem ⟨i, i', e₁, e₂, Or.inl rfl⟩, mem ⟨i, i', e₁, e₂, Or.inr rfl⟩⟩
  have hEQ : ∀ i i' e₁ e₂, sepPiece n 1 i i' e₁ e₂ (E * Q) ∈ branchPieceSpan n Q ∧
      sepPiece n 1 i i' e₁ e₂ (E * (E * Q)) ∈ branchPieceSpan n Q := by
    intro i i' e₁ e₂
    refine ⟨(hQ i i' e₁ e₂).2, ?_⟩
    rw [← mul_assoc, gen_last_mul_self, neg_mul'', one_mul, map_neg]
    exact neg_mem (hQ i i' e₁ e₂).1
  rcases s with _ | s
  · simpa using (mul_mem_of_sepPiece hQ (Subalgebra.one_mem _)).1
  · rw [monogenicEmbeddingFactor_succ, add_mul, smul_mul_assoc, mul_assoc, lowerPositionLast,
      mul_assoc, ← lowerPosition_mul_ofMvPolynomial]
    exact add_mem (mul_mem_of_sepPiece hQ (harmonicEmbeddingFactor_mem_adjoin j (s + 1))).1
      (Submodule.smul_mem _ _ (mul_mem_of_sepPiece hEQ (harmonicEmbeddingFactor_mem_adjoin (j + 1) s)).2)

/-- For `Q ∈ M_j(ℝ^{m−1}, Cl_m)` the pieces of `Q` and `e_m Q` are pieces over `M⁺_{(j,0)}`. -/
private theorem branchPieceSpan_le_branchSpace {j : ℕ} {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ lowerMonogenicSubmodule n j) : branchPieceSpan n Q ≤ branchSpace n j := by
  have hsep := lowerMonogenicSubmodule_le_separatelyMonogenic (n := n) j
  refine Submodule.span_le.mpr ?_
  rintro x ⟨i, i', e₁, e₂, rfl | rfl⟩
  · exact Submodule.mem_iSup_of_mem _ (sepPiece_mem_sepSpan (hsep hQ) rfl)
  · exact Submodule.mem_iSup_of_mem _
      (sepPiece_mem_sepSpan (hsep (gen_last_mul_mem_lowerMonogenicSubmodule hQ)) rfl)

/-- **The summand `X^{(s)}_{m,j} M_j(ℝ^{m−1}, Cl_m)` is a combination of block Fischer pieces over
`M⁺_{(j,0)}`**. -/
private theorem monogenicEmbeddingFactor_mul_mem_branchSpace {j : ℕ} (s : ℕ)
    {Q : CliffordPolynomial (n + 1)} (hQ : Q ∈ lowerMonogenicSubmodule n j) :
    monogenicEmbeddingFactor n j s * Q ∈ branchSpace n j :=
  branchPieceSpan_le_branchSpace hQ (monogenicEmbeddingFactor_mul_mem_branchPieceSpan j s Q)

/-- The spans of the pieces over `M⁺_{(j,0)}` and over `M⁺_{(j',0)}`, `j ≠ j'`, are orthogonal for the
Gaussian pairing. -/
private theorem hermiteInner_branchSpace_eq_zero (hn : 0 < n) {j j' : ℕ} (hjj' : j ≠ j')
    {x y : CliffordPolynomial (n + 1)} (hx : x ∈ branchSpace n j) (hy : y ∈ branchSpace n j') :
    hermiteInner x y = 0 := by
  have h : (j, 0) ≠ (j', 0) := fun h => hjj' (congrArg Prod.fst h)
  refine Submodule.iSup_induction (fun c => sepSpan n 1 j 0 c)
    (motive := fun x => hermiteInner x y = 0) hx (fun c x hx => ?_) (hermiteInner_zero_left _)
    (fun x z hx hz => by rw [hermiteInner_add_left, hx, hz, add_zero])
  exact Submodule.iSup_induction (fun c => sepSpan n 1 j' 0 c)
    (motive := fun y => hermiteInner x y = 0) hy
    (fun c' y hy => hermiteInner_sepSpan_eq_zero hn one_pos h hx hy) (hermiteInner_zero_right _)
    (fun y z hy hz => by rw [hermiteInner_add_right, hy, hz, add_zero])

/-! ### Orthogonality of the summands -/

/-- **Orthogonality of the summands, Gaussian form**: for `m ≥ 2`, `j ≠ j'`, `Q ∈ M_j(ℝ^{m−1}, Cl_m)`,
`Q' ∈ M_{j'}(ℝ^{m−1}, Cl_m)` and any `s`, `s'`, `∫ (X^{(s)}_{m,j} Q)‾ X^{(s')}_{m,j'} Q' e^{−|x|²/2} = 0`. -/
theorem hermiteInner_monogenicEmbeddingFactor_mul_eq_zero (hn : 0 < n) {j j' : ℕ} (hjj' : j ≠ j')
    (s s' : ℕ) {Q Q' : CliffordPolynomial (n + 1)} (hQ : Q ∈ lowerMonogenicSubmodule n j)
    (hQ' : Q' ∈ lowerMonogenicSubmodule n j') :
    hermiteInner (monogenicEmbeddingFactor n j s * Q) (monogenicEmbeddingFactor n j' s' * Q') = 0 :=
  hermiteInner_branchSpace_eq_zero hn hjj' (monogenicEmbeddingFactor_mul_mem_branchSpace s hQ)
    (monogenicEmbeddingFactor_mul_mem_branchSpace s' hQ')

private theorem monogenicEmbeddingFactor_mul_mem_homogeneous {j : ℕ} (s : ℕ)
    {Q : CliffordPolynomial (n + 1)} (hQ : Q ∈ lowerMonogenicSubmodule n j) :
    monogenicEmbeddingFactor n j s * Q ∈ homogeneousCliffordSubmodule (n + 1) (s + j) :=
  mul_mem_homogeneousCliffordSubmodule (monogenicEmbeddingFactor_mem_homogeneous j s)
    (mem_lowerMonogenicSubmodule.mp hQ).1

/-- **Orthogonality of the summands in `L²(B_m; (1 − |x|²)^α)`**: for `m ≥ 2`, `α > −1`, `j ≠ j'`,
`Q ∈ M_j(ℝ^{m−1}, Cl_m)`, `Q' ∈ M_{j'}(ℝ^{m−1}, Cl_m)` and any `s`, `s'`, the Clifford-valued
`∫_{B_m} (X^{(s)}_{m,j} Q)‾ X^{(s')}_{m,j'} Q' (1 − |x|²)^α dx` vanishes. -/
theorem gegenbauerInner_monogenicEmbeddingFactor_mul_eq_zero (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    {j j' : ℕ} (hjj' : j ≠ j') (s s' : ℕ) {Q Q' : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ lowerMonogenicSubmodule n j) (hQ' : Q' ∈ lowerMonogenicSubmodule n j') :
    gegenbauerInner α (monogenicEmbeddingFactor n j s * Q) (monogenicEmbeddingFactor n j' s' * Q') =
      0 := by
  rw [gegenbauerInner_eq_smul_hermiteInner (Nat.succ_pos n) hα
    (monogenicEmbeddingFactor_mul_mem_homogeneous s hQ)
    (monogenicEmbeddingFactor_mul_mem_homogeneous s' hQ'),
    hermiteInner_monogenicEmbeddingFactor_mul_eq_zero hn hjj' s s' hQ hQ', smul_zero]

/-- **Theorem 1 of [BDeSL12] (p. 305), orthogonality**: for `m ≥ 2` and `j ≠ j'`, the summands
`X^{(k−j)}_{m,j} M_j(ℝ^{m−1}, Cl_m)` and `X^{(k−j')}_{m,j'} M_{j'}(ℝ^{m−1}, Cl_m)` are orthogonal in
`L²(B_m)`: `∫_{B_m} (X^{(k−j)}_{m,j} Q)‾ X^{(k−j')}_{m,j'} Q' dx = 0` (Clifford-valued). -/
theorem ballInner_monogenicBranching_eq_zero (hn : 0 < n) {j j' : ℕ} (hjj' : j ≠ j') (k : ℕ)
    {Q Q' : CliffordPolynomial (n + 1)} (hQ : Q ∈ lowerMonogenicSubmodule n j)
    (hQ' : Q' ∈ lowerMonogenicSubmodule n j') :
    gegenbauerInner 0 (monogenicEmbeddingFactor n j (k - j) * Q)
      (monogenicEmbeddingFactor n j' (k - j') * Q') = 0 :=
  gegenbauerInner_monogenicEmbeddingFactor_mul_eq_zero hn (by norm_num) hjj' _ _ hQ hQ'

/-- The same orthogonality in `L²(S^{m−1})`: `∫_{S^{m−1}} (X^{(s)}_{m,j} Q)‾ X^{(s')}_{m,j'} Q' dσ = 0`. -/
theorem sphereInner_monogenicEmbeddingFactor_mul_eq_zero (hn : 0 < n) {j j' : ℕ} (hjj' : j ≠ j')
    (s s' : ℕ) {Q Q' : CliffordPolynomial (n + 1)} (hQ : Q ∈ lowerMonogenicSubmodule n j)
    (hQ' : Q' ∈ lowerMonogenicSubmodule n j') :
    sphereInner (sphereRestrict (n + 1) (monogenicEmbeddingFactor n j s * Q))
      (sphereRestrict (n + 1) (monogenicEmbeddingFactor n j' s' * Q')) = 0 :=
  (hermiteInner_eq_zero_iff_sphereInner_eq_zero (Nat.succ_pos n)
    (monogenicEmbeddingFactor_mul_mem_homogeneous s hQ)
    (monogenicEmbeddingFactor_mul_mem_homogeneous s' hQ')).1
    (hermiteInner_monogenicEmbeddingFactor_mul_eq_zero hn hjj' s s' hQ hQ')

end CliffordAnalysis
