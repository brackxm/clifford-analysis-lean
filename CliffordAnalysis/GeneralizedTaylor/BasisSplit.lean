/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.PolynomialBasis
public import CliffordAnalysis.Harmonic.GeneralizedCKPowerSeries

/-!
# Splitting the polynomials of `T_k` along a basis, with bounds

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, a basis `(P_{k,α})` of `W_k` and a polynomial `F` of
`T_k` homogeneous of degree `d`, written word by word as
`F = ∑_s ∑_{j : Fin d → Fin (a+b)} c_{j,s} e_s x_{j 1} ⋯ x_{j d}` (the Taylor polynomials of an
analytic function are of this form, `c_{j,s} = p_d(e_{j 1}, …, e_{j d})_s`): `F = ∑_α G_α`, each
`G_α` a polynomial of `T_k` homogeneous of degree `d`, the generalized CK extension of a sum of
terms `Q_α y^{γ_j}` with explicit coefficients, and `‖G_α(z)‖ ≤ (a + b)^d C A_α (C' ρ)^{d−k}
‖Q_α(z)‖` for `|zᵢ| ≤ ρ` and `|c_{j,s}| ≤ C` — the splitting of each `Π(k) f_d` along the basis in
the closing expansion of [DSS92, II.5.2, Theorem 5.2.4, p. 270], with the bounds that make the
series in `d` converge (`GeneralizedTaylor/BasisExpansion.lean`).

* `wordExponent`, `eval_monomial_wordExponent`, `degree_wordExponent`, `blockDegree_wordExponent`
  — the monomial `x_{j i₁} ⋯ x_{j i_r}` of a word.
* `taylorPolynomial_eq_sum_word`, `abs_apply_single_le` — **the Taylor polynomials word by word**:
  `f_d = ∑_s ∑_j p_d(e_{j 1}, …, e_{j d})_s e_s x^{γ_j}`, with `|p_d(e_j)_s| ≤ ‖p_d‖`.
* `blockEuler_scalarMul_monomial` — `E_U(y^γ F) = |γ| y^γ F` for `F` free of the variables of `U`.
* `exists_generalizedTaylorBasisPolynomial_free` — polynomials `Q_α ∈ M⁺`, free of `y`, with slices
  `P_{k,α}`.
* `splitCoeff`, `splitLead`, `splitPiece` — the coefficients, the parts of `x`-degree `k` and the
  pieces `G_α`.
* `splitPiece_mem`, `blockComponent_splitPiece`, `sum_splitLead`, `sum_splitPiece` — `G_α ∈ T_k`
  is homogeneous of degree `d`, its part of `x`-degree `k` is `splitLead_α`, and `∑_α G_α = F`.
* `norm_splitPiece_le` — **the bound** of `G_α`.
* `splitLeadCoeff`, `cliffordCoordinates_splitLead`, `sum_mul_blockComponent_eq_splitLeadCoeff` —
  `splitLead_α(x, y) = b_α(y) P_{k,α}(x)`, and `b_α(y)` is the coordinate `α` of the part of
  `x`-degree `k` of `F` at `y`, through the point values that give the coordinates.

## Deviations from the source

The splitting goes word by word through the coefficients of the Taylor polynomials rather than
through the coefficients `T_{k,α}(f)` as analytic functions; a real basis of the real span `W_k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

section Words

variable {n d : ℕ}

/-- The exponent `∑_{i ∈ s} e_{j i}` of the monomial `∏_{i ∈ s} x_{j i}` of a word `j`. -/
def wordExponent (j : Fin d → Fin n) (s : Finset (Fin d)) : Fin n →₀ ℕ :=
  ∑ i ∈ s, Finsupp.single (j i) 1

theorem eval_monomial_wordExponent (j : Fin d → Fin n) (s : Finset (Fin d)) (z : Fin n → ℝ) :
    eval z (monomial (wordExponent j s) (1 : ℝ)) = ∏ i ∈ s, z (j i) := by
  rw [wordExponent, monomial_sum_one, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← X, eval_X]

theorem degree_wordExponent (j : Fin d → Fin n) (s : Finset (Fin d)) :
    (wordExponent j s).degree = s.card := by
  rw [wordExponent, map_sum]
  simp [Finsupp.degree_single]

theorem wordExponent_apply (j : Fin d → Fin n) (s : Finset (Fin d)) (l : Fin n) :
    wordExponent j s l = (s.filter fun i => j i = l).card := by
  classical
  rw [wordExponent, Finsupp.finsetSum_apply, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => by rw [Finsupp.single_apply]

theorem blockDegree_wordExponent (U : Finset (Fin n)) (j : Fin d → Fin n) :
    blockDegree U (wordExponent j Finset.univ) = (Finset.univ.filter fun i => j i ∈ U).card := by
  classical
  rw [blockDegree, Finset.card_filter]
  simp only [wordExponent_apply, Finset.card_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite_eq]

end Words

section Expansion

variable {n : ℕ}

/-- `x = ∑_l x_l e_l` in `EuclideanSpace`. -/
theorem euclideanSpaceEquiv_symm_eq_sum (x : EuclideanPoint n) :
    (euclideanSpaceEquiv n).symm x = ∑ l, x l • EuclideanSpace.single l (1 : ℝ) := by
  ext i
  simp [euclideanSpaceEquiv, Pi.single_apply]

/-- **The Taylor polynomials through the power series, word by word**: if the coordinates of `g`
have the power series `p` at `0`, then
`g_d = ∑_s ∑_{j : Fin d → Fin n} p_d(e_{j 1}, …, e_{j d})_s e_s x_{j 1} ⋯ x_{j d}`. -/
theorem taylorPolynomial_eq_sum_word {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanCliffordCoordinates n)}
    {ρ : ENNReal} (hp : HasFPowerSeriesOnBall (cliffordCoordinatesL2 g) p 0 ρ) (d : ℕ) :
    taylorPolynomial g 0 d = ∑ s, ∑ j : Fin d → Fin n,
      p d (fun i => EuclideanSpace.single (j i) (1 : ℝ)) s •
        cliffordMonomialBasis n (s, wordExponent j Finset.univ) := by
  classical
  refine cliffordPolynomialRealize_injective n (funext fun x => ?_)
  refine (euclideanCliffordCoordinateEquiv n).injective ?_
  have hv : euclideanCliffordCoordinateEquiv n
      (cliffordPolynomialRealize n (taylorPolynomial g 0 d) x) =
      p d (fun _ => (euclideanSpaceEquiv n).symm x) := by
    rw [cliffordPolynomialRealize_taylorPolynomial, Pi.smul_apply, map_smul, cliffordTaylorTerm,
      LinearEquiv.apply_symm_apply, ← hp.factorial_smul ((euclideanSpaceEquiv n).symm x) d,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero d)), one_smul]
  rw [hv, euclideanSpaceEquiv_symm_eq_sum, ContinuousMultilinearMap.map_sum]
  funext s
  simp only [ContinuousMultilinearMap.map_smul_univ, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, cliffordMonomialBasis_apply]
  have ht : ∀ (s' : Finset (Fin n)) (j : Fin d → Fin n),
      euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n
        (euclideanCliffordBasis n s' ⊗ₜ[ℝ] monomial (wordExponent j Finset.univ) (1 : ℝ)) x) s =
        (∏ i, x (j i)) * (if s = s' then 1 else 0) := fun s' j => by
    rw [show (euclideanCliffordBasis n s' ⊗ₜ[ℝ] monomial (wordExponent j Finset.univ) (1 : ℝ) :
        CliffordPolynomial n) = CliffordPolynomial.tmul (euclideanCliffordBasis n s')
          (monomial (wordExponent j Finset.univ) 1) from rfl, cliffordPolynomialRealize_tmul,
      map_smul, euclideanCliffordCoordinateEquiv_euclideanCliffordBasis, eval_monomial_wordExponent,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  simp only [ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- The coefficients of the expansion are bounded by the norm of the multilinear term. -/
theorem abs_apply_single_le {d : ℕ}
    (q : ContinuousMultilinearMap ℝ (fun _ : Fin d => EuclideanSpace ℝ (Fin n))
      (EuclideanCliffordCoordinates n)) (j : Fin d → Fin n) (s : Finset (Fin n)) :
    |q (fun i => EuclideanSpace.single (j i) (1 : ℝ)) s| ≤ ‖q‖ := by
  calc |q (fun i => EuclideanSpace.single (j i) (1 : ℝ)) s|
      = ‖q (fun i => EuclideanSpace.single (j i) (1 : ℝ)) s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖q (fun i => EuclideanSpace.single (j i) (1 : ℝ))‖ := norm_le_pi_norm _ s
    _ ≤ ‖q‖ * ∏ i, ‖EuclideanSpace.single (j i) (1 : ℝ)‖ := q.le_opNorm _
    _ = ‖q‖ := by simp

/-- `E_U (y^γ F) = |γ| y^γ F` for `γ` supported in `U` and `F` free of the variables of `U`. -/
theorem blockEuler_scalarMul_monomial {U : Finset (Fin n)} {γ : Fin n →₀ ℕ}
    (hγ : ∀ l ∉ U, γ l = 0) {F : CliffordPolynomial n}
    (hF : ∀ t ∈ U, polynomialPartialDerivative t F = 0) :
    blockEuler U (polynomialScalarMul (monomial γ 1) F) =
      (γ.degree : ℝ) • polynomialScalarMul (monomial γ 1) F := by
  rw [blockEuler_apply]
  have h : ∀ t ∈ U, polynomialCoordinateMultiplication t
      (polynomialPartialDerivative t (polynomialScalarMul (monomial γ 1) F)) =
        (γ t : ℝ) • polynomialScalarMul (monomial γ 1) F := fun t ht => by
    rw [polynomialPartialDerivative_scalarMul, hF t ht, map_zero, add_zero,
      polynomialCoordinateMultiplication_eq_scalarMul, ← polynomialScalarMul_mul,
      X_mul_pderiv_monomial, ← polynomialScalarMul_smul]
  rw [Finset.sum_congr rfl h, ← Finset.sum_smul]
  congr 1
  show ∑ i ∈ U, ((γ i : ℕ) : ℝ) = ((∑ i ∈ γ.support, γ i : ℕ) : ℝ)
  push_cast
  refine (Finset.sum_subset (fun l hl => ?_) fun l _ hl => ?_).symm
  · by_contra h'
    exact (Finsupp.mem_support_iff.1 hl) (hγ l h')
  · simp [Finsupp.notMem_support_iff.1 hl]

end Expansion

section TwoBlocks

variable {a b : ℕ}

theorem mem_secondBlock_iff_not_mem_firstBlock {l : Fin (a + b)} :
    l ∈ secondBlock a b ↔ l ∉ firstBlock a b := by
  refine Fin.addCases (fun i => ?_) (fun j => ?_) l
  · simp [castAdd_mem_firstBlock, castAdd_not_mem_secondBlock]
  · simp [natAdd_mem_secondBlock, natAdd_not_mem_firstBlock]

theorem append_eq_of_mem_firstBlock {l : Fin (a + b)} (hl : l ∈ firstBlock a b)
    (u : EuclideanPoint a) (y y' : EuclideanPoint b) : Fin.append u y l = Fin.append u y' l := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
  simp [Fin.append_left]

theorem append_eq_of_mem_secondBlock {l : Fin (a + b)} (hl : l ∈ secondBlock a b)
    (u u' : EuclideanPoint a) (y : EuclideanPoint b) : Fin.append u y l = Fin.append u' y l := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hl
  simp [Fin.append_right]

/-- **Free of `y`, polynomials for a basis of `W_k`**: for a basis `(P_{k,α})` of `W_k` there are
polynomials `Q_α ∈ M⁺`, free of the variables of `y`, with slice `P_{k,α}` at every `y`. -/
theorem exists_generalizedTaylorBasisPolynomial_free {ι : Type*} {k : ℕ}
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) :
    ∃ Q : ι → CliffordPolynomial (a + b), ∀ α,
      Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
        (∀ y, blockSlice y (Q α) = (β α : EuclideanPoint a → _)) ∧
          ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q α) = 0 := by
  have h : ∀ α, ∃ P, P ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      blockSlice 0 P = (β α : EuclideanPoint a → _) := fun α =>
    (SetLike.ext_iff.1 (generalizedTaylorSpace_eq_map_blockSlice_zero (a := a) (b := b) k)
      _).1 (β α).2
  choose P hP hPs using h
  refine ⟨fun α => freezeSecondPoly 0 (P α), fun α =>
    ⟨freezeSecondPoly_mem 0 (hP α), fun y => by rw [blockSlice_freezeSecondPoly, hPs], ?_⟩⟩
  intro t ht
  obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 ht
  exact polynomialPartialDerivative_freezeSecondPoly 0 j (P α)

/-- The words of `x`-degree `k`. -/
def wordsOfDegree (a b k d : ℕ) : Finset (Fin d → Fin (a + b)) :=
  Finset.univ.filter fun j => blockDegree (firstBlock a b) (wordExponent j Finset.univ) = k

/-- The letters of a word in the second block. -/
def secondLetters {d : ℕ} (j : Fin d → Fin (a + b)) : Finset (Fin d) :=
  Finset.univ.filter fun i => j i ∈ secondBlock a b

/-- The value at `x` of the letters of a word in the first block. -/
def firstLettersValue {d : ℕ} (j : Fin d → Fin (a + b)) (x : EuclideanPoint a) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i => j i ∈ firstBlock a b),
    Fin.append x (0 : EuclideanPoint b) (j i)

theorem card_secondLetters {k d : ℕ} {j : Fin d → Fin (a + b)} (hj : j ∈ wordsOfDegree a b k d) :
    (secondLetters j).card = d - k := by
  have h := (Finset.mem_filter.1 hj).2
  rw [blockDegree_wordExponent] at h
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin d))) (fun i => j i ∈ firstBlock a b)
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have he : secondLetters j = Finset.univ.filter fun i => ¬ j i ∈ firstBlock a b := by
    ext i; simp [secondLetters, mem_secondBlock_iff_not_mem_firstBlock]
  rw [he]; omega

theorem le_of_mem_wordsOfDegree {k d : ℕ} {j : Fin d → Fin (a + b)}
    (hj : j ∈ wordsOfDegree a b k d) : k ≤ d := by
  have h := (Finset.mem_filter.1 hj).2
  rw [blockDegree_wordExponent] at h
  rw [← h]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- `∏_i z_{j i} = (∏_{x-letters} x_{j i}) (∏_{y-letters} y_{j i})` at `z = (x, y)`. -/
theorem prod_append_eq {d : ℕ} (j : Fin d → Fin (a + b)) (u x : EuclideanPoint a)
    (y : EuclideanPoint b) :
    ∏ i, Fin.append u y (j i) = firstLettersValue j u *
      eval (Fin.append x y) (monomial (wordExponent j (secondLetters j)) (1 : ℝ)) := by
  rw [eval_monomial_wordExponent, firstLettersValue,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => j i ∈ firstBlock a b)]
  congr 1
  · exact Finset.prod_congr rfl fun i hi =>
      append_eq_of_mem_firstBlock (Finset.mem_filter.1 hi).2 u y 0
  · refine Finset.prod_congr
      (by ext i; simp [secondLetters, mem_secondBlock_iff_not_mem_firstBlock])
      fun i hi => ?_
    exact append_eq_of_mem_secondBlock (Finset.mem_filter.1 hi).2 u x y

end TwoBlocks

section Split

variable {a b : ℕ} {ι : Type*} [Fintype ι] {d : ℕ} {Spts : Finset (EuclideanPoint a)}

/-- The coefficient of `Q_α y^{γ_j}` in the splitting: `∑_p c_{α,p} c_{j,s_p} x_p^{j}`. -/
def splitCoeff (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) (α : ι) (j : Fin d → Fin (a + b)) : ℝ :=
  ∑ p : Spts × Finset (Fin (a + b)), cα α p * c j p.2 * firstLettersValue j (p.1 : EuclideanPoint a)

/-- The part of `x`-degree `k` of the piece `α`: `∑_j splitCoeff_{α,j} y^{γ_j} Q_α`. -/
def splitLead (k : ℕ) (Q : ι → CliffordPolynomial (a + b))
    (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) (α : ι) : CliffordPolynomial (a + b) :=
  ∑ j ∈ wordsOfDegree a b k d, splitCoeff cα c α j •
    polynomialScalarMul (monomial (wordExponent j (secondLetters j)) 1) (Q α)

/-- **The piece `α`** of a polynomial of `T_k` of degree `d`: the generalized CK extension of
`splitLead`, term by term. -/
def splitPiece (k : ℕ) (Q : ι → CliffordPolynomial (a + b))
    (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) (α : ι) : CliffordPolynomial (a + b) :=
  ∑ j ∈ wordsOfDegree a b k d, splitCoeff cα c α j •
    generalizedCKExtension (firstBlock a b) (secondBlock a b) k (d - k)
      (polynomialScalarMul (monomial (wordExponent j (secondLetters j)) 1) (Q α))

variable {k : ℕ} {Q : ι → CliffordPolynomial (a + b)}

theorem wordExponent_secondLetters_eq_zero {j : Fin d → Fin (a + b)} {l : Fin (a + b)}
    (hl : l ∉ secondBlock a b) : wordExponent j (secondLetters j) l = 0 := by
  rw [wordExponent_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i hi h
  exact hl (h ▸ (Finset.mem_filter.1 hi).2)

omit [Fintype ι] in
theorem scalarMul_mem_generalizedTaylorLeadingSpace
    (hQ : ∀ α, Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q α) = 0)
    {j : Fin d → Fin (a + b)} (hj : j ∈ wordsOfDegree a b k d) (α : ι) :
    polynomialScalarMul (monomial (wordExponent j (secondLetters j)) 1) (Q α) ∈
      generalizedTaylorLeadingSpace a b k d := by
  have hq : ∀ i ∈ firstBlock a b,
      pderiv i (monomial (wordExponent j (secondLetters j)) (1 : ℝ)) = 0 := fun i hi =>
    pderiv_monomial_eq_zero (wordExponent_secondLetters_eq_zero
      fun h => (mem_secondBlock_iff_not_mem_firstBlock.1 h) hi) 1
  have hD : blockDirac (firstBlock a b) (Q α) = 0 := ((hQ α).1 0).1
  have hE : blockEuler (firstBlock a b) (Q α) = (k : ℝ) • Q α := ((hQ α).1 0).2
  refine (mem_generalizedTaylorLeadingSpace).2 ⟨?_, ?_, ?_⟩
  · rw [blockDirac_scalarMul_of_pderiv_eq_zero _ hq, hD, map_zero]
  · rw [blockEuler_scalarMul_of_pderiv_eq_zero _ hq, hE, LinearMap.map_smul_of_tower]
  · rw [blockEuler_scalarMul_monomial (fun l hl => wordExponent_secondLetters_eq_zero hl) (hQ α).2,
      degree_wordExponent, card_secondLetters hj]

omit [Fintype ι] in
theorem splitPiece_mem (ha : 0 < a) (hb : 0 < b)
    (hQ : ∀ α, Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q α) = 0)
    (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) (α : ι) :
    splitPiece k Q cα c α ∈ generalizedTaylorPolynomialSpace a b k d :=
  Submodule.sum_mem _ fun _ hj => Submodule.smul_mem _ _
    (generalizedCKExtension_mem_generalizedTaylorPolynomialSpace ha hb (le_of_mem_wordsOfDegree hj)
      (scalarMul_mem_generalizedTaylorLeadingSpace hQ hj α))

omit [Fintype ι] in
theorem blockComponent_splitPiece
    (hQ : ∀ α, Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q α) = 0)
    (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) (α : ι) :
    blockComponent (firstBlock a b) k (splitPiece k Q cα c α) = splitLead k Q cα c α := by
  rw [splitPiece, splitLead, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul, blockComponent_generalizedCKExtension_self firstBlock_disjoint_secondBlock
    (mem_generalizedTaylorLeadingSpace.1 (scalarMul_mem_generalizedTaylorLeadingSpace hQ hj α)).2.1]

/-- The part of `x`-degree `k` of a sum over words. -/
theorem blockComponent_sum_word (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) :
    blockComponent (firstBlock a b) k (∑ s, ∑ j : Fin d → Fin (a + b),
      c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ)) =
    ∑ s, ∑ j ∈ wordsOfDegree a b k d,
      c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ) := by
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [wordsOfDegree, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [blockComponent_of_blockEuler (blockEuler_cliffordMonomialBasis _ _) k]
  simp only [Nat.cast_inj]
  split_ifs <;> simp

/-- The coordinates of a sum over words at `(u, y)`. -/
theorem cliffordCoordinates_sum_word (W : Finset (Fin d → Fin (a + b)))
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) (z : EuclideanPoint (a + b))
    (s : Finset (Fin (a + b))) :
    cliffordCoordinates (cliffordPolynomialRealize (a + b) (∑ s', ∑ j ∈ W,
      c j s' • cliffordMonomialBasis (a + b) (s', wordExponent j Finset.univ))) z s =
    ∑ j ∈ W, c j s * ∏ i, z (j i) := by
  classical
  simp only [cliffordCoordinates_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, cliffordMonomialBasis_apply]
  have ht : ∀ (s' : Finset (Fin (a + b))) (j : Fin d → Fin (a + b)),
      euclideanCliffordCoordinateEquiv (a + b) (cliffordPolynomialRealize (a + b)
        (euclideanCliffordBasis (a + b) s' ⊗ₜ[ℝ] monomial (wordExponent j Finset.univ) (1 : ℝ)) z)
          s =
        (∏ i, z (j i)) * (if s = s' then 1 else 0) := fun s' j => by
    rw [show (euclideanCliffordBasis (a + b) s' ⊗ₜ[ℝ]
        monomial (wordExponent j Finset.univ) (1 : ℝ) :
        CliffordPolynomial (a + b)) = CliffordPolynomial.tmul (euclideanCliffordBasis (a + b) s')
          (monomial (wordExponent j Finset.univ) 1) from rfl, cliffordPolynomialRealize_tmul,
      map_smul, euclideanCliffordCoordinateEquiv_euclideanCliffordBasis, eval_monomial_wordExponent,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  simp only [ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The parts of `x`-degree `k` add up**: for `F = ∑_s ∑_j c_{j,s} e_s x^{γ_j}` with
`Π(k) F = F`, `∑_α splitLead_α` is the part of `x`-degree `k` of `F`. -/
theorem sum_splitLead (ha : 0 < a) (hb : 0 < b)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    (hQ : ∀ α, Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      (∀ y, blockSlice y (Q α) = (β α : EuclideanPoint a → _)) ∧
        ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q α) = 0)
    (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (hc : ∀ (w : generalizedTaylorSpace a b k) (α : ι),
      β.repr w α = ∑ p : Spts × Finset (Fin (a + b)),
      cα α p * (w : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) p.1 p.2)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ)
    (hF : blockProjection (twoBlocks a b) 0 k (∑ s, ∑ j : Fin d → Fin (a + b),
      c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ)) =
      ∑ s, ∑ j : Fin d → Fin (a + b),
        c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ)) :
    ∑ α, splitLead k Q cα c α = blockComponent (firstBlock a b) k (∑ s, ∑ j : Fin d → Fin (a + b),
      c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ)) := by
  set F := ∑ s, ∑ j : Fin d → Fin (a + b),
      c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ) with hFdef
  have hH := blockComponent_blockProjection_self_mem ha hb k F
  rw [hF] at hH
  have hHc : ∀ (u : EuclideanPoint a) (y : EuclideanPoint b) (s : Finset (Fin (a + b))),
      cliffordCoordinates (cliffordPolynomialRealize (a + b) (blockComponent (firstBlock a b) k F))
        (Fin.append u y) s = ∑ j ∈ wordsOfDegree a b k d, c j s * ∏ i, Fin.append u y (j i) := by
    intro u y s
    rw [hFdef, blockComponent_sum_word, cliffordCoordinates_sum_word]
  refine cliffordPolynomialRealize_injective (a + b) (funext fun z => ?_)
  obtain ⟨x, y, rfl⟩ : ∃ x y, z = Fin.append x y :=
    ⟨fun i => z (Fin.castAdd b i), fun j => z (Fin.natAdd a j),
      (Fin.append_castAdd_natAdd (f := z)).symm⟩
  refine (euclideanCliffordCoordinateEquiv (a + b)).injective (funext fun s => ?_)
  have hsum := congrArg (fun v : generalizedTaylorSpace a b k =>
    (v : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x s)
    (β.sum_repr ⟨_, blockSlice_mem_generalizedTaylorSpace hH y⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hsum
  rw [blockSlice_apply] at hsum
  change _ = cliffordCoordinates _ (Fin.append x y) s
  rw [← hsum, map_sum, Finset.sum_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hc, splitLead, map_sum, Finset.sum_apply, map_sum, Finset.sum_apply, Finset.sum_mul]
  have hQα : ∀ x' y', cliffordCoordinates (cliffordPolynomialRealize (a + b) (Q α))
      (Fin.append x' y') = (β α : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x' :=
    fun x' y' => congrFun ((hQ α).2.1 y') x'
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, cliffordPolynomialRealize_polynomialScalarMul]
  have hQαs := congrFun (hQα x y) s
  rw [cliffordCoordinates_apply] at hQαs
  simp only [hQαs, splitCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Subtype.coe_mk, blockSlice_apply, hHc, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prod_append_eq j (p.1 : EuclideanPoint a) x y]
  ring

/-- **The pieces add up**: for `F = ∑_s ∑_j c_{j,s} e_s x^{γ_j}` monogenic with `Π(k) F = F`,
`F = ∑_α splitPiece_α`. -/
theorem sum_splitPiece (ha : 0 < a) (hb : 0 < b)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    (hQ : ∀ α, Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      (∀ y, blockSlice y (Q α) = (β α : EuclideanPoint a → _)) ∧
        ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q α) = 0)
    (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (hc : ∀ (w : generalizedTaylorSpace a b k) (α : ι),
      β.repr w α = ∑ p : Spts × Finset (Fin (a + b)),
      cα α p * (w : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) p.1 p.2)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ)
    (hm : PolynomialMonogenic (∑ s, ∑ j : Fin d → Fin (a + b),
      c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ)))
    (hF : blockProjection (twoBlocks a b) 0 k (∑ s, ∑ j : Fin d → Fin (a + b),
      c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ)) =
      ∑ s, ∑ j : Fin d → Fin (a + b),
        c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ)) :
    ∑ α, splitPiece k Q cα c α = ∑ s, ∑ j : Fin d → Fin (a + b),
      c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ) := by
  have hQ' : ∀ α, Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q α) = 0 :=
    fun α => ⟨(hQ α).1, (hQ α).2.2⟩
  have hmem : ∑ α, splitPiece k Q cα c α ∈ generalizedTaylorPolynomialSpace a b k d :=
    Submodule.sum_mem _ fun α _ => splitPiece_mem ha hb hQ' cα c α
  refine eq_of_blockComponent_eq ha hb (mem_generalizedTaylorPolynomialSpace.1 hmem).2.1 hm
    (mem_generalizedTaylorPolynomialSpace.1 hmem).2.2 hF ?_
  rw [map_sum, Finset.sum_congr rfl fun α _ => blockComponent_splitPiece hQ' cα c α]
  exact sum_splitLead ha hb β hQ cα hc c hF

omit [Fintype ι] in
theorem abs_firstLettersValue_le {j : Fin d → Fin (a + b)} (hj : j ∈ wordsOfDegree a b k d)
    (u : EuclideanPoint a) : |firstLettersValue j u| ≤ ‖u‖ ^ k := by
  have h := (Finset.mem_filter.1 hj).2
  rw [blockDegree_wordExponent] at h
  rw [firstLettersValue, Finset.abs_prod, ← h, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ?_
  obtain ⟨l, -, hl⟩ := Finset.mem_map.1 (Finset.mem_filter.1 hi).2
  rw [← hl]
  simp only [Fin.castAddEmb_apply, Fin.append_left]
  exact (Real.norm_eq_abs (u l)).symm.le.trans (norm_le_pi_norm u l)

omit [Fintype ι] in
/-- **The bound of a piece** at `z` with `|zᵢ| ≤ ρ`: `‖G_{d,α}(z)‖ ≤
(a + b)^d C A_α (Cρ)^{d−k} ‖Q_α(z)‖` for coefficients bounded by `C`, `A_α = ∑_p |c_{α,p}| ‖x_p‖^k`,
`C` the constant `generalizedCKRadiusConst`. -/
theorem norm_splitPiece_le (ha : 0 < a)
    (hQ : ∀ α, Q α ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
      ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q α) = 0)
    (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) {Cc : ℝ}
    (hcb : ∀ j s, |c j s| ≤ Cc) (α : ι) {ρ : ℝ} (hρ : 0 ≤ ρ) {z : EuclideanPoint (a + b)}
    (hz : ∀ i, |z i| ≤ ρ) :
    ‖euclideanCliffordCoordinateEquiv (a + b)
        (cliffordPolynomialRealize (a + b) (splitPiece k Q cα c α) z)‖ ≤
      (a + b : ℝ) ^ d * (Cc * ∑ p : Spts × Finset (Fin (a + b)),
        |cα α p| * ‖(p.1 : EuclideanPoint a)‖ ^ k) *
        (generalizedCKRadiusConst (a + b) (secondBlock a b) * ρ) ^ (d - k) *
          ‖euclideanCliffordCoordinateEquiv (a + b)
            (cliffordPolynomialRealize (a + b) (Q α) z)‖ := by
  have hS1 : 1 ≤ (firstBlock a b).card :=
    Finset.card_pos.2 ⟨_, castAdd_mem_firstBlock (b := b) ⟨0, ha⟩⟩
  set A := Cc * ∑ p : Spts × Finset (Fin (a + b)), |cα α p| * ‖(p.1 : EuclideanPoint a)‖ ^ k
  set X := A * (generalizedCKRadiusConst (a + b) (secondBlock a b) * ρ) ^ (d - k) *
    ‖euclideanCliffordCoordinateEquiv (a + b) (cliffordPolynomialRealize (a + b) (Q α) z)‖
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hcb (fun _ => ⟨0, by omega⟩) ∅)
  have hX : 0 ≤ X := by
    have := one_le_generalizedCKRadiusConst (n := a + b) (secondBlock a b)
    positivity
  have hterm : ∀ j ∈ wordsOfDegree a b k d, ‖euclideanCliffordCoordinateEquiv (a + b)
      (cliffordPolynomialRealize (a + b) (splitCoeff cα c α j •
        generalizedCKExtension (firstBlock a b) (secondBlock a b) k (d - k)
          (polynomialScalarMul (monomial (wordExponent j (secondLetters j)) 1) (Q α))) z)‖ ≤ X := by
    intro j hj
    have h := norm_realize_generalizedCKExtension_polyScalarMul_le (S := firstBlock a b)
      (T := secondBlock a b) hS1 k hρ hz (wordExponent j (secondLetters j)) (hQ α).2
    rw [degree_wordExponent, card_secondLetters hj] at h
    have hcoef : |splitCoeff cα c α j| ≤ A := by
      rw [splitCoeff, show A = ∑ p : Spts × Finset (Fin (a + b)),
        Cc * (|cα α p| * ‖(p.1 : EuclideanPoint a)‖ ^ k) from Finset.mul_sum _ _ _]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [abs_mul, abs_mul]
      calc |cα α p| * |c j p.2| * |firstLettersValue j (p.1 : EuclideanPoint a)|
          ≤ |cα α p| * Cc * ‖(p.1 : EuclideanPoint a)‖ ^ k :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hcb j p.2) (abs_nonneg _))
              (abs_firstLettersValue_le hj _) (abs_nonneg _) (by positivity)
        _ = Cc * (|cα α p| * ‖(p.1 : EuclideanPoint a)‖ ^ k) := by ring
    rw [map_smul, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs]
    calc |splitCoeff cα c α j| * ‖euclideanCliffordCoordinateEquiv (a + b)
          (cliffordPolynomialRealize (a + b) (generalizedCKExtension (firstBlock a b)
              (secondBlock a b) k
            (d - k) (polynomialScalarMul (monomial (wordExponent j (secondLetters j)) 1) (Q α)))
              z)‖
        ≤ A * ((generalizedCKRadiusConst (a + b) (secondBlock a b) * ρ) ^ (d - k) *
            ‖euclideanCliffordCoordinateEquiv (a + b)
              (cliffordPolynomialRealize (a + b) (Q α) z)‖) :=
          mul_le_mul hcoef h (norm_nonneg _) ((abs_nonneg _).trans hcoef)
      _ = X := by ring
  rw [splitPiece, map_sum, Finset.sum_apply, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hW : ((wordsOfDegree a b k d).card : ℝ) ≤ (a + b : ℝ) ^ d := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin d → Fin (a + b)))
      (fun j => blockDegree (firstBlock a b) (wordExponent j Finset.univ) = k)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast this
  calc ((wordsOfDegree a b k d).card : ℝ) * X ≤ (a + b : ℝ) ^ d * X :=
        mul_le_mul_of_nonneg_right hW hX
    _ = _ := by ring

/-- The `y`-monomials of the words take the same values at `(x, y)` and at `(0, y)`. -/
theorem eval_wordExponent_secondLetters_append (j : Fin d → Fin (a + b)) (x : EuclideanPoint a)
    (y : EuclideanPoint b) :
    eval (Fin.append x y) (monomial (wordExponent j (secondLetters j)) (1 : ℝ)) =
      eval (Fin.append 0 y) (monomial (wordExponent j (secondLetters j)) (1 : ℝ)) := by
  rw [eval_monomial_wordExponent, eval_monomial_wordExponent]
  exact Finset.prod_congr rfl fun i hi =>
    append_eq_of_mem_secondBlock (Finset.mem_filter.1 hi).2 x 0 y

/-- The coefficient `b_{d,α}(y) = ∑_j splitCoeff_{α,j} y^{γ_j}` of `Q_α` in `splitLead_α`. -/
def splitLeadCoeff (k : ℕ) (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) (α : ι) (y : EuclideanPoint b) : ℝ :=
  ∑ j ∈ wordsOfDegree a b k d, splitCoeff cα c α j *
    eval (Fin.append 0 y) (monomial (wordExponent j (secondLetters j)) (1 : ℝ))

omit [Fintype ι] in
/-- **`splitLead_α(x, y) = b_{d,α}(y) P_{k,α}(x)`**, in coordinates. -/
theorem cliffordCoordinates_splitLead (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    (hQs : ∀ α y, blockSlice y (Q α) = (β α : EuclideanPoint a → _))
    (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) (α : ι) (x : EuclideanPoint a)
    (y : EuclideanPoint b) :
    cliffordCoordinates (cliffordPolynomialRealize (a + b) (splitLead k Q cα c α))
      (Fin.append x y) = splitLeadCoeff k cα c α y •
        (β α : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x := by
  funext s
  have hQαs := congrFun (congrFun (hQs α y) x) s
  rw [blockSlice_apply, cliffordCoordinates_apply] at hQαs
  rw [splitLead, splitLeadCoeff, cliffordCoordinates_apply, map_sum, Finset.sum_apply, map_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, map_smul, Pi.smul_apply,
    cliffordPolynomialRealize_polynomialScalarMul, map_smul, Pi.smul_apply, hQαs,
    eval_wordExponent_secondLetters_append, smul_eq_mul, smul_eq_mul]
  ring

omit [Fintype ι] in
/-- **`b_{d,α}(y)` is the coordinate `α` of the part of `x`-degree `k` of `F` at `y`**, through the
point values: `∑_p c_{α,p} H(x_p, y)_{s_p} = b_{d,α}(y)`. -/
theorem sum_mul_blockComponent_eq_splitLeadCoeff (cα : ι → Spts × Finset (Fin (a + b)) → ℝ)
    (c : (Fin d → Fin (a + b)) → Finset (Fin (a + b)) → ℝ) (α : ι) (y : EuclideanPoint b) :
    ∑ p : Spts × Finset (Fin (a + b)), cα α p *
      cliffordCoordinates (cliffordPolynomialRealize (a + b) (blockComponent (firstBlock a b) k
        (∑ s, ∑ j : Fin d → Fin (a + b),
          c j s • cliffordMonomialBasis (a + b) (s, wordExponent j Finset.univ))))
      (Fin.append (p.1 : EuclideanPoint a) y) p.2 = splitLeadCoeff k cα c α y := by
  simp only [blockComponent_sum_word, cliffordCoordinates_sum_word, splitLeadCoeff, splitCoeff,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  rw [prod_append_eq j (p.1 : EuclideanPoint a) 0 y]
  ring

end Split

end CliffordAnalysis
