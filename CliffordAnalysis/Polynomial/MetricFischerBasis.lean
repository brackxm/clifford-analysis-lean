/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.MetricPolynomial
public import ClassicalAnalysis.PolynomialFischer.FischerIsobaricPolar

/-!
# The orthogonal basis `E_A X^α` of the Fischer inner product

[BDeSS06f, §2.4, (2.3), Proposition 2.19] in the eigenframe `Eⱼ = ∑ₖ Aₖⱼ eₖ`, `X = Aᵀx`
(`CliffordAnalysis/Euclidean/MetricEigenframe.lean`):

* `cliffordScalarCoord_cliffordConj_orderedMonomial_mul` — for pairwise anticommuting vectors
  `vⱼ` with `vⱼ² = −cⱼ`, **`[v_A† v_B]₀ = c_{i₁} ⋯ c_{i_h} δ_{A,B}`**, by the cyclicity of the
  scalar part (`A ≠ B`, `#A + #B` even) and the main involution (`#A + #B` odd);
* `transpose_mul_inv_mul_metricEigenMatrix` — `AᵀG⁻¹A = diag(1/λ₁, …, 1/λₘ)`, and
  `metricFischerDual_eigenCoordinate` — **(2.3)**: the Fischer dual `∑ₖ Aₖⱼ gᵏⁱ∂ᵢ` of `Xʲ` acts as
  `λⱼ⁻¹ ∂_{Xʲ}`;
* `metricFischerPairing_eigenBasis` — **Proposition 2.19**:
  `(E_A X^α, E_B X^β) = α! λ_{i₁} ⋯ λ_{i_h} λ₁^{−α₁} ⋯ λₘ^{−αₘ} δ_{A,B} δ_{α,β}`;
* `metricEigenCliffordBasis`, `metricEigenCoordinateBasis`, `metricEigenPolynomialBasis` — **the
  `E_A` are a basis of the algebra, the `X^α` of the polynomials, and `{E_A X^α}` of `𝒫`** (their
  tensor product), orthogonal for the Fischer form (`metricEigenPolynomialBasis_orthogonal`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis MvPolynomial

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Anticommuting vectors -/

section Anticommuting

variable {v : Fin m → EuclideanCliffordAlgebra m} {c : Fin m → ℝ}

theorem mul_self_of_anticomm
    (hrel : ∀ i k, v i * v k + v k * v i = algebraMap ℝ _ (if i = k then -2 * c i else 0))
    (i : Fin m) : v i * v i = algebraMap ℝ _ (-c i) := by
  have h := hrel i i
  simp only [ite_true] at h
  refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
  simp only
  rw [two_smul, h, two_smul, ← map_add]
  congr 1
  ring

theorem mul_eq_neg_of_anticomm
    (hrel : ∀ i k, v i * v k + v k * v i = algebraMap ℝ _ (if i = k then -2 * c i else 0))
    {i k : Fin m} (h : i ≠ k) : v i * v k = -(v k * v i) :=
  eq_neg_of_add_eq_zero_left (by rw [hrel]; simp [h])

/-- **Moving a vector through a product**: `vᵢ v_L = (−1)^{|L| + [i ∈ L]} v_L vᵢ`. -/
theorem mul_list_prod_of_anticomm
    (hrel : ∀ i k, v i * v k + v k * v i = algebraMap ℝ _ (if i = k then -2 * c i else 0))
    (i : Fin m) (L : List (Fin m)) (hL : L.Nodup) :
    v i * (L.map v).prod =
      ((-1 : ℝ) ^ (L.length + if i ∈ L then 1 else 0)) • ((L.map v).prod * v i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
      obtain ⟨haL, hL⟩ := List.nodup_cons.1 hL
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.mem_cons]
      by_cases hai : a = i
      · subst hai
        have hnot : ¬ a ∈ L := haL
        have e1 := congrArg (v a * ·) (ih hL)
        rw [e1, mul_smul_comm, ← mul_assoc]
        congr 1
        simp only [hnot, true_or, ite_true, ite_false, add_zero, pow_succ]
        ring
      · have hi : (i = a ∨ i ∈ L) ↔ i ∈ L := by
          constructor
          · rintro (h | h)
            · exact absurd h.symm hai
            · exact h
          · exact Or.inr
        have e1 := congrArg (v a * ·) (ih hL)
        rw [← mul_assoc, mul_eq_neg_of_anticomm hrel (Ne.symm hai), neg_mul, mul_assoc, e1,
          mul_smul_comm, ← mul_assoc, ← neg_smul]
        simp only [hi]
        congr 1
        ring

/-- The conjugate of a product of vectors: `(v_{a₁} ⋯ v_{a_h})† = (−1)^h v_{a_h} ⋯ v_{a₁}`. -/
theorem cliffordConj_list_prod_of_vectors (hvec : ∀ i, ∃ w, v i = CliffordAlgebra.ι _ w)
    (L : List (Fin m)) :
    cliffordConj (L.map v).prod = ((-1 : ℝ) ^ L.length) • (L.reverse.map v).prod := by
  induction L with
  | nil => simp [cliffordConj_one]
  | cons a L ih =>
      obtain ⟨w, hw⟩ := hvec a
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.reverse_cons,
        List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one]
      rw [cliffordConj_mul, ih, hw, cliffordConj_ι, mul_neg, smul_mul_assoc, ← neg_smul, pow_succ]
      congr 1
      ring

/-- The main involution on a product of vectors: `(v_L)' = (−1)^{|L|} v_L`. -/
theorem involute_list_prod_of_vectors (hvec : ∀ i, ∃ w, v i = CliffordAlgebra.ι _ w)
    (L : List (Fin m)) :
    CliffordAlgebra.involute (L.map v).prod = ((-1 : ℝ) ^ L.length) • (L.map v).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
      obtain ⟨w, hw⟩ := hvec a
      simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul]
      rw [ih, hw, CliffordAlgebra.involute_ι, mul_smul_comm, neg_mul, smul_neg, ← neg_smul,
        pow_succ, mul_neg_one]

/-- `v_L† v_L = ∏_{a ∈ L} c_a`. -/
theorem cliffordConj_list_prod_mul_self (hvec : ∀ i, ∃ w, v i = CliffordAlgebra.ι _ w)
    (hrel : ∀ i k, v i * v k + v k * v i = algebraMap ℝ _ (if i = k then -2 * c i else 0))
    (L : List (Fin m)) :
    cliffordConj (L.map v).prod * (L.map v).prod = algebraMap ℝ _ ((L.map c).prod) := by
  induction L with
  | nil => simp [cliffordConj_one]
  | cons a L ih =>
      obtain ⟨w, hw⟩ := hvec a
      simp only [List.map_cons, List.prod_cons]
      rw [cliffordConj_mul, mul_assoc, ← mul_assoc (cliffordConj (v a)), hw, cliffordConj_ι,
        neg_mul, ← hw, mul_self_of_anticomm hrel, ← map_neg, neg_neg,
        Algebra.algebraMap_eq_smul_one (c a), smul_mul_assoc, one_mul, mul_smul_comm, ih,
        Algebra.algebraMap_eq_smul_one (c a * _), mul_smul, ← Algebra.algebraMap_eq_smul_one]

/-- The main involution fixes the scalar part. -/
theorem cliffordScalarCoord_involute (a : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (CliffordAlgebra.involute a) = cliffordScalarCoord m a := by
  conv_lhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  conv_rhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  simp only [map_sum, map_smul, euclideanCliffordBasis_eq_monomial,
    involute_euclideanCliffordMonomial]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = ∅
  · subst hs
    simp
  · have h0 : cliffordScalarCoord m (euclideanCliffordMonomial m s) = 0 := by
      rw [cliffordScalarCoord_euclideanCliffordMonomial]
      simp [hs]
    rw [h0, smul_zero, smul_zero]

/-- **`[v_A† v_B]₀ = c_{i₁} ⋯ c_{i_h} δ_{A,B}`** for pairwise anticommuting vectors `vⱼ` with
`vⱼ² = −cⱼ`, `cⱼ ≠ 0`. -/
theorem cliffordScalarCoord_cliffordConj_orderedMonomial_mul
    (hvec : ∀ i, ∃ w, v i = CliffordAlgebra.ι _ w)
    (hrel : ∀ i k, v i * v k + v k * v i = algebraMap ℝ _ (if i = k then -2 * c i else 0))
    (hc : ∀ i, c i ≠ 0) (A B : Finset (Fin m)) :
    cliffordScalarCoord m (cliffordConj (orderedMonomial v A) * orderedMonomial v B) =
      if A = B then ∏ i ∈ A, c i else 0 := by
  classical
  unfold orderedMonomial
  set LA := A.sort (· ≤ ·)
  set LB := B.sort (· ≤ ·)
  by_cases hAB : A = B
  · subst hAB
    simp only [↓reduceIte]
    rw [cliffordConj_list_prod_mul_self hvec hrel, Algebra.algebraMap_eq_smul_one,
      map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one,
      ← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  · simp only [hAB, ↓reduceIte]
    set X := cliffordConj (LA.map v).prod * (LB.map v).prod
    rcases Nat.even_or_odd (A.card + B.card) with heven | hodd
    · obtain ⟨i, hi⟩ : ∃ i, (i ∈ A ∧ i ∉ B) ∨ (i ∈ B ∧ i ∉ A) := by
        by_contra h
        push Not at h
        exact hAB (Finset.ext fun i => ⟨fun hA => (h i).1 hA, fun hB => (h i).2 hB⟩)
      have hcomm : ∀ L : List (Fin m), L.Nodup →
          v i * cliffordConj (L.map v).prod =
            ((-1 : ℝ) ^ (L.length + if i ∈ L then 1 else 0)) •
              (cliffordConj (L.map v).prod * v i) := by
        intro L hL
        obtain ⟨w, hw⟩ := hvec i
        have h := congrArg cliffordConj (mul_list_prod_of_anticomm hrel i L hL)
        rw [cliffordConj_mul, map_smul, cliffordConj_mul, hw, cliffordConj_ι, ← hw, mul_neg,
          neg_mul, smul_neg] at h
        have h2 := congrArg (fun y => ((-1 : ℝ) ^ (L.length + if i ∈ L then 1 else 0)) • y)
          (neg_inj.1 h)
        simp only [smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
          one_smul] at h2
        exact h2.symm
      have hX : v i * X = -(X * v i) := by
        simp only [X]
        rw [← mul_assoc, hcomm LA (Finset.sort_nodup _ _), smul_mul_assoc, mul_assoc,
          mul_list_prod_of_anticomm hrel i LB (Finset.sort_nodup _ _), mul_smul_comm, smul_smul,
          ← mul_assoc, ← pow_add, Finset.length_sort, Finset.length_sort]
        simp only [LA, LB, Finset.mem_sort]
        have hpar :
            Odd (A.card + (if i ∈ A then 1 else 0) + (B.card + if i ∈ B then 1 else 0)) := by
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · simp only [h1, h2, ite_true, ite_false, add_zero]
            rw [show A.card + 1 + B.card = A.card + B.card + 1 by ring]
            exact heven.add_one
          · simp only [h1, h2, ite_true, ite_false, add_zero]
            rw [show A.card + (B.card + 1) = A.card + B.card + 1 by ring]
            exact heven.add_one
        rw [hpar.neg_one_pow, neg_one_smul]
      have h1 : v i * X * v i = c i • X := by
        rw [hX, neg_mul, mul_assoc, mul_self_of_anticomm hrel, map_neg, mul_neg, neg_neg,
          Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      have h2 : cliffordScalarCoord m (v i * X * v i) = -(c i * cliffordScalarCoord m X) := by
        rw [cliffordScalarCoord_mul_comm, ← mul_assoc, mul_self_of_anticomm hrel,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_eq_mul,
          neg_mul]
      rw [h1, map_smul, smul_eq_mul] at h2
      have h3 : (2 * c i) * cliffordScalarCoord m X = 0 := by linarith
      exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero two_ne_zero (hc i))
    · have hinv : CliffordAlgebra.involute X = -X := by
        have hc : CliffordAlgebra.involute (cliffordConj (LA.map v).prod) =
            cliffordConj (CliffordAlgebra.involute (LA.map v).prod) := by
          rw [cliffordConj_apply, cliffordConj_apply, ← CliffordAlgebra.reverse_involute]
        simp only [X]
        rw [map_mul, hc, involute_list_prod_of_vectors hvec, involute_list_prod_of_vectors hvec,
          map_smul, smul_mul_smul_comm, ← pow_add, Finset.length_sort, Finset.length_sort,
          hodd.neg_one_pow, neg_one_smul]
      have h := CliffordAnalysis.cliffordScalarCoord_involute X
      rw [hinv, map_neg] at h
      linarith

end Anticommuting

/-! ## The eigenbasis `Eⱼ` -/

variable {G : Matrix (Fin m) (Fin m) ℝ}

theorem metricInner_metricEigenMatrix (hG : G.PosDef) (j k : Fin m) :
    metricInner G (metricEigenMatrix hG *ᵥ Pi.single j 1) (metricEigenMatrix hG *ᵥ Pi.single k 1) =
      ((metricEigenMatrix hG)ᵀ * G * metricEigenMatrix hG) j k := by
  rw [metricInner, mulVec_single_one, mulVec_single_one]
  simp only [Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by
    simp only [Matrix.col_apply]; ring

/-- **`EⱼEₖ + EₖEⱼ = −2λⱼδⱼₖ`**: the eigenbasis is orthogonal, `⟨Eⱼ, Eⱼ⟩ = λⱼ`. -/
theorem metricEigenBasis_anticomm (hG : G.PosDef) (j k : Fin m) :
    metricEigenBasis hG j * metricEigenBasis hG k + metricEigenBasis hG k * metricEigenBasis hG j =
      algebraMap ℝ _ (if j = k then -2 * metricEigenvalue hG j else 0) := by
  rw [metricEigenBasis_eq_metricVector, metricEigenBasis_eq_metricVector, metricVector_mul_add hG,
    metricInner_metricEigenMatrix, transpose_mul_mul_metricEigenMatrix, diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · simp

theorem metricEigenBasis_isVector (hG : G.PosDef) (j : Fin m) :
    ∃ w, metricEigenBasis hG j = CliffordAlgebra.ι (euclideanQuadraticForm m) w :=
  ⟨_, metricEigenBasis_eq_metricVector hG j⟩

/-- **`E_A = E_{i₁} ⋯ E_{i_h}`**, `A = {i₁ < ⋯ < i_h}`. -/
def metricEigenMonomial (hG : G.PosDef) (A : Finset (Fin m)) : EuclideanCliffordAlgebra m :=
  orderedMonomial (metricEigenBasis hG) A

/-- **`E_A† = (−1)^{|A|} E_{i_h} ⋯ E_{i₂}E_{i₁}`**. -/
theorem cliffordConj_metricEigenMonomial (hG : G.PosDef) (A : Finset (Fin m)) :
    cliffordConj (metricEigenMonomial hG A) =
      ((-1 : ℝ) ^ A.card) • ((A.sort (· ≤ ·)).reverse.map (metricEigenBasis hG)).prod := by
  rw [metricEigenMonomial, orderedMonomial,
    cliffordConj_list_prod_of_vectors (metricEigenBasis_isVector hG), Finset.length_sort]

/-- **`[E_A† E_B]₀ = λ_{i₁} ⋯ λ_{i_h} δ_{A,B}`**. -/
theorem cliffordScalarCoord_cliffordConj_metricEigenMonomial_mul (hG : G.PosDef)
    (A B : Finset (Fin m)) :
    cliffordScalarCoord m (cliffordConj (metricEigenMonomial hG A) * metricEigenMonomial hG B) =
      if A = B then ∏ i ∈ A, metricEigenvalue hG i else 0 :=
  cliffordScalarCoord_cliffordConj_orderedMonomial_mul (metricEigenBasis_isVector hG)
    (metricEigenBasis_anticomm hG) (fun i => (metricEigenvalue_pos hG i).ne') A B

/-! ## Fischer duality in the eigen-coordinates -/

/-- **`AᵀG⁻¹A = diag(1/λ₁, …, 1/λₘ)`**. -/
theorem transpose_mul_inv_mul_metricEigenMatrix (hG : G.PosDef) :
    (metricEigenMatrix hG)ᵀ * G⁻¹ * metricEigenMatrix hG =
      diagonal fun j => (metricEigenvalue hG j)⁻¹ := by
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.2 (det_pos_of_posDef hG).ne'
  set D := (metricEigenMatrix hG)ᵀ * G * metricEigenMatrix hG
  have h1 : ((metricEigenMatrix hG)ᵀ * G⁻¹ * metricEigenMatrix hG) * D = 1 := by
    calc _ = (metricEigenMatrix hG)ᵀ * (G⁻¹ * ((metricEigenMatrix hG * (metricEigenMatrix hG)ᵀ) *
          (G * metricEigenMatrix hG))) := by simp only [D, Matrix.mul_assoc]
      _ = 1 := by
        rw [metricEigenMatrix_mul_transpose, Matrix.one_mul, ← Matrix.mul_assoc G⁻¹,
          nonsing_inv_mul _ hdet, Matrix.one_mul, metricEigenMatrix_transpose_mul_self]
  have h2 : (diagonal fun j => (metricEigenvalue hG j)⁻¹) * D = 1 := by
    rw [show D = _ from transpose_mul_mul_metricEigenMatrix hG, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (metricEigenvalue_pos hG j).ne'
  rw [← Matrix.inv_eq_left_inv h1, Matrix.inv_eq_left_inv h2]

/-- The matrix `(Aᵀ G⁻¹ A)ⱼₗ` as the double sum `∑ₖ∑ᵢ Aₖⱼ gᵏⁱ Aᵢₗ`. -/
theorem sum_metricEigenMatrix_inv_metricEigenMatrix (hG : G.PosDef) (j l : Fin m) :
    ∑ k, ∑ i, metricEigenMatrix hG k j * G⁻¹ k i * metricEigenMatrix hG i l =
      if j = l then (metricEigenvalue hG j)⁻¹ else 0 := by
  have h := congrFun (congrFun (transpose_mul_inv_mul_metricEigenMatrix hG) j) l
  simp only [Matrix.mul_apply, transpose_apply, diagonal_apply, Finset.sum_mul] at h
  rw [← h, Finset.sum_comm]

/-- **(2.3), Fischer duality in the eigen-coordinates**: the Fischer dual
`Xʲ = ∑ₖ Aₖⱼ xᵏ ↦ ∑ₖ Aₖⱼ gᵏⁱ ∂ₓᵢ` acts on `f(x) = F(Aᵀx)` as `λⱼ⁻¹ ∂_{Xʲ}`. -/
theorem metricFischerDual_eigenCoordinate (hG : G.PosDef) (j : Fin m)
    (F : CliffordPolynomial m) :
    ∑ k, metricEigenMatrix hG k j • ∑ i, G⁻¹ k i • polynomialPartialDerivative i
        (cliffordLinearSubst (fun a b => metricEigenMatrix hG b a) F) =
      (metricEigenvalue hG j)⁻¹ • cliffordLinearSubst (fun a b => metricEigenMatrix hG b a)
        (polynomialPartialDerivative j F) := by
  simp only [polynomialPartialDerivative_cliffordLinearSubst, Finset.smul_sum, smul_smul]
  have h : ∀ l, ∑ k, ∑ i, (metricEigenMatrix hG k j * (G⁻¹ k i * metricEigenMatrix hG i l)) •
      cliffordLinearSubst (fun a b => metricEigenMatrix hG b a) (polynomialPartialDerivative l F) =
      (if j = l then (metricEigenvalue hG j)⁻¹ else 0) •
        cliffordLinearSubst (fun a b => metricEigenMatrix hG b a)
          (polynomialPartialDerivative l F) := by
    intro l
    rw [← sum_metricEigenMatrix_inv_metricEigenMatrix hG, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc]
  calc _ = ∑ k, ∑ l, ∑ i, (metricEigenMatrix hG k j * (G⁻¹ k i * metricEigenMatrix hG i l)) •
        cliffordLinearSubst (fun a b => metricEigenMatrix hG b a)
          (polynomialPartialDerivative l F) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ l, ∑ k, ∑ i, (metricEigenMatrix hG k j * (G⁻¹ k i * metricEigenMatrix hG i l)) •
        cliffordLinearSubst (fun a b => metricEigenMatrix hG b a)
          (polynomialPartialDerivative l F) := Finset.sum_comm
    _ = _ := by
        simp only [h]
        rw [Finset.sum_eq_single j (fun l _ hl => by simp [Ne.symm hl]) (by simp)]
        simp

/-! ## Proposition 2.19 -/

/-- **The co-ordinate monomial** `X^α = (X¹)^{α₁} ⋯ (Xᵐ)^{αₘ}`, `X = Aᵀx`, as a polynomial in
`x`. -/
def metricEigenCoordinateMonomial (hG : G.PosDef) (α : Fin m →₀ ℕ) : MvPolynomial (Fin m) ℝ :=
  scalarLinearSubst (fun a b => metricEigenMatrix hG b a) (monomial α 1)

/-- A diagonal substitution on a monomial: `(d₁X₁)^{β₁} ⋯ = d^β X^β`. -/
theorem scalarLinearSubst_diagonal_monomial (d : Fin m → ℝ) (β : Fin m →₀ ℕ) :
    scalarLinearSubst (fun a b => if a = b then d a else 0) (monomial β (1 : ℝ)) =
      (∏ j, d j ^ β j) • monomial β 1 := by
  have hX : ∀ a, (∑ b, C (if a = b then d a else 0) * X b : MvPolynomial (Fin m) ℝ) =
      C (d a) * X a := fun a => by
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  rw [scalarLinearSubst, aeval_monomial]
  simp only [hX, map_one, one_mul, mul_pow]
  rw [MvPolynomial.smul_eq_C_mul, monomial_eq, map_one, one_mul, map_prod]
  simp only [map_pow, Finsupp.prod_mul]
  rw [Finsupp.prod_fintype _ _ (fun i => by simp), Finsupp.prod_fintype _ _ (fun i => by simp)]

/-- **Proposition 2.19**: **the basis `E_A X^α` is orthogonal for the Fischer inner product**,
`(E_A X^α, E_B X^β) = α! λ_{i₁} ⋯ λ_{i_h} (1/λ₁)^{α₁} ⋯ (1/λₘ)^{αₘ} δ_{A,B} δ_{α,β}`. -/
theorem metricFischerInner_eigenBasis (hG : G.PosDef) (A B : Finset (Fin m))
    (α β : Fin m →₀ ℕ) :
    metricFischerInner G
        (CliffordPolynomial.tmul (metricEigenMonomial hG A) (metricEigenCoordinateMonomial hG α))
        (CliffordPolynomial.tmul (metricEigenMonomial hG B) (metricEigenCoordinateMonomial hG β)) =
      fischerWeight α * (∏ i ∈ A, metricEigenvalue hG i) *
        (∏ j, (metricEigenvalue hG j)⁻¹ ^ α j) * (if A = B then 1 else 0) *
          (if α = β then 1 else 0) := by
  have hmat : matrixMul (fun a b => metricEigenMatrix hG b a)
      (fun j k => matrixMul (fun a b => metricEigenMatrix hG b a) (fun j k => G⁻¹ j k) k j) =
      fun a b => if a = b then (metricEigenvalue hG a)⁻¹ else 0 := by
    funext j l
    rw [← sum_metricEigenMatrix_inv_metricEigenMatrix hG]
    simp only [matrixMul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hG.inv.isHermitian.isSymm.apply k i]
    ring
  rw [metricFischerInner, metricFischerPairing, cliffordLinearSubst_tmul,
    metricEigenCoordinateMonomial, metricEigenCoordinateMonomial, scalarLinearSubst_comp,
    cliffordFischerInner_tmul, fischerInner_scalarLinearSubst, scalarLinearSubst_comp, hmat,
    scalarLinearSubst_diagonal_monomial, fischerInner_smul_right, fischerInner_monomial_one,
    coeff_monomial, map_smul, cliffordScalarCoord_cliffordConj_metricEigenMonomial_mul,
    smul_eq_mul]
  simp only [inv_pow]
  split_ifs with h1 h2 h3
  · subst h1
    ring
  all_goals simp_all [eq_comm]

/-! ## `{E_A X^α}` is a basis of `𝒫` -/

/-- The identity substitution. -/
theorem scalarLinearSubst_id (p : MvPolynomial (Fin m) ℝ) :
    scalarLinearSubst (fun a b => if a = b then (1 : ℝ) else 0) p = p := by
  have h : scalarLinearSubst (n := m) (fun a b => if a = b then (1 : ℝ) else 0) =
      AlgHom.id ℝ (MvPolynomial (Fin m) ℝ) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [scalarLinearSubst_X, Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
      (by simp)]
    simp
  rw [h]; rfl

theorem matrixMul_metricEigenMatrix_transpose (hG : G.PosDef) :
    matrixMul (fun a b => metricEigenMatrix hG b a) (fun a b => metricEigenMatrix hG a b) =
      fun a b => if a = b then (1 : ℝ) else 0 := by
  funext j l
  have := congrFun (congrFun (metricEigenMatrix_transpose_mul_self hG) j) l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
  rw [matrixMul, this]

theorem matrixMul_metricEigenMatrix (hG : G.PosDef) :
    matrixMul (fun a b => metricEigenMatrix hG a b) (fun a b => metricEigenMatrix hG b a) =
      fun a b => if a = b then (1 : ℝ) else 0 := by
  funext j l
  have := congrFun (congrFun (metricEigenMatrix_mul_transpose hG) j) l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at this
  rw [matrixMul, this]

/-- **The change to the eigen-co-ordinates** `p ↦ p(Aᵀx)` as a linear equivalence. -/
def metricEigenSubstEquiv (hG : G.PosDef) :
    MvPolynomial (Fin m) ℝ ≃ₗ[ℝ] MvPolynomial (Fin m) ℝ :=
  LinearEquiv.ofLinearMap (scalarLinearSubst (fun a b => metricEigenMatrix hG b a)).toLinearMap
    (scalarLinearSubst (fun a b => metricEigenMatrix hG a b)).toLinearMap
    (LinearMap.ext fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.id_coe, id_eq]
      rw [scalarLinearSubst_comp, matrixMul_metricEigenMatrix, scalarLinearSubst_id])
    (LinearMap.ext fun p => by
      simp only [LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
        LinearMap.id_coe, id_eq]
      rw [scalarLinearSubst_comp, matrixMul_metricEigenMatrix_transpose, scalarLinearSubst_id])

/-- **The monomials `X^α` in the eigen-co-ordinates are a basis** of the real polynomials. -/
def metricEigenCoordinateBasis (hG : G.PosDef) :
    Module.Basis (Fin m →₀ ℕ) ℝ (MvPolynomial (Fin m) ℝ) :=
  (MvPolynomial.basisMonomials (Fin m) ℝ).map (metricEigenSubstEquiv hG)

theorem metricEigenCoordinateBasis_apply (hG : G.PosDef) (α : Fin m →₀ ℕ) :
    metricEigenCoordinateBasis hG α = metricEigenCoordinateMonomial hG α := by
  simp [metricEigenCoordinateBasis, metricEigenSubstEquiv, metricEigenCoordinateMonomial,
    MvPolynomial.coe_basisMonomials]

theorem top_le_span_metricEigenMonomial (hG : G.PosDef) :
    ⊤ ≤ Submodule.span ℝ (Set.range (metricEigenMonomial hG)) := by
  refine top_le_span_orderedMonomial (fun j k => ⟨_, metricEigenBasis_anticomm hG j k⟩) fun v => ?_
  have hU : IsUnit (metricFactor G).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  have hv : CliffordAlgebra.ι (euclideanQuadraticForm m) v = metricVector G
      (metricEigenMatrix hG *ᵥ ((metricEigenMatrix hG)ᵀ *ᵥ ((metricFactor G)⁻¹ *ᵥ v))) := by
    rw [metricVector]
    congr 1
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc (metricFactor G),
      metricEigenMatrix_mul_transpose hG, Matrix.mul_one, mul_nonsing_inv _ hU, one_mulVec]
  set w := (metricEigenMatrix hG)ᵀ *ᵥ ((metricFactor G)⁻¹ *ᵥ v)
  have hw : metricEigenMatrix hG *ᵥ w = ∑ j, w j • (metricEigenMatrix hG *ᵥ Pi.single j 1) := by
    simp only [← mulVec_smul]
    rw [← mulVec_sum]
    congr 1
    ext i; simp [Pi.single_apply]
  rw [hv, hw, metricVector_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [metricVector_smul, ← metricEigenBasis_eq_metricVector]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- **The products `E_A` are a basis** of the Clifford algebra. -/
def metricEigenCliffordBasis (hG : G.PosDef) :
    Module.Basis (Finset (Fin m)) ℝ (EuclideanCliffordAlgebra m) :=
  Module.Basis.mk
    (linearIndependent_of_top_le_span_of_card_eq_finrank (top_le_span_metricEigenMonomial hG)
      (by rw [finrank_euclideanCliffordAlgebra, Fintype.card_finset, Fintype.card_fin]))
    (top_le_span_metricEigenMonomial hG)

theorem metricEigenCliffordBasis_apply (hG : G.PosDef) (A : Finset (Fin m)) :
    metricEigenCliffordBasis hG A = metricEigenMonomial hG A :=
  Module.Basis.mk_apply _ _ _

/-- **`{E_A X^α : A ⊂ M, α ∈ ℕᵐ}` is a basis of the Clifford polynomials** `𝒫`
([BDeSS06f, Proposition 2.19]): the tensor product of the bases `E_A` of the algebra and `X^α`
of the polynomials. -/
def metricEigenPolynomialBasis (hG : G.PosDef) :
    Module.Basis (Finset (Fin m) × (Fin m →₀ ℕ)) ℝ (CliffordPolynomial m) :=
  (metricEigenCliffordBasis hG).tensorProduct (metricEigenCoordinateBasis hG)

theorem metricEigenPolynomialBasis_apply (hG : G.PosDef) (A : Finset (Fin m))
    (α : Fin m →₀ ℕ) :
    metricEigenPolynomialBasis hG (A, α) =
      CliffordPolynomial.tmul (metricEigenMonomial hG A) (metricEigenCoordinateMonomial hG α) := by
  rw [metricEigenPolynomialBasis, Module.Basis.tensorProduct_apply,
    metricEigenCliffordBasis_apply, metricEigenCoordinateBasis_apply]

/-- **Proposition 2.19, as printed**: `{E_A X^α}` is a basis of `𝒫`, orthogonal for the Fischer
inner product, with `(E_A X^α, E_A X^α) = α! λ_{i₁} ⋯ λ_{i_h} ∏ λⱼ^{−αⱼ}`. -/
theorem metricEigenPolynomialBasis_orthogonal (hG : G.PosDef)
    (p q : Finset (Fin m) × (Fin m →₀ ℕ)) :
    metricFischerInner G (metricEigenPolynomialBasis hG p) (metricEigenPolynomialBasis hG q) =
      fischerWeight p.2 * (∏ i ∈ p.1, metricEigenvalue hG i) *
        (∏ j, (metricEigenvalue hG j)⁻¹ ^ p.2 j) * (if p = q then 1 else 0) := by
  rw [metricEigenPolynomialBasis_apply, metricEigenPolynomialBasis_apply,
    metricFischerInner_eigenBasis]
  obtain ⟨A, α⟩ := p
  obtain ⟨B, β⟩ := q
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

end CliffordAnalysis
