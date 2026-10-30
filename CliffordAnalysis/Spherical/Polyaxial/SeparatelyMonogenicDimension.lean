/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.BiaxialDecomposition
public import CliffordAnalysis.Polynomial.HomogeneousDimension
public import CliffordAnalysis.Polynomial.BasisConstruction

/-!
# Lemma 4.1: the dimension of `M⁺_{(k,ℓ)}`

**Lemma 4.1** of [DSS92, II.4, p. 254]: for `ℝ^m = ℝ^{m₁} × ℝ^{m₂}`,
`dim M^{00}_{(k,ℓ)} = dim M⁺(m₁; k; C) dim M⁺(m₂; ℓ; C)`. The source proves it by CK extension in
each block, identifying `M⁺_{(k,ℓ)}` with the polynomials homogeneous of degree `(k, ℓ)` in
`m₁ − 1 + m₂ − 1` variables. Here, for `ℝ^{a+b} = ℝ^a × ℝ^b`, `a, b ≥ 1`, with values in
`Cl_{0,a+b}`, it is counted instead from the biaxial decomposition, Theorem 3.3.3
(`Spherical/Polyaxial/BiaxialDecomposition.lean`).

* `bihomogeneousSubmodule`, `bihomogeneousSubmodule_eq_span`, `finrank_bihomogeneousSubmodule` —
  the polynomials `B(k, ℓ)` homogeneous of degree `k` in `x₁` and `ℓ` in `x₂` are spanned by the
  monomials `e_S xᵘ` of block degrees `(k, ℓ)`, the joint eigenvectors of `E₁`, `E₂`, and
  `dim B(k, ℓ) = 2^{a+b} (a + k − 1 choose k)(b + ℓ − 1 choose ℓ)`
  (`bidegreeExponentEquiv`: such exponents are pairs of homogeneous exponents).
* `biaxialSumMap`, `biaxialSumMap_bijective`, `finrank_bihomogeneousSubmodule_eq_sum` —
  **Theorem 3.3.3 as a linear isomorphism** `∏_{i≤k, j≤ℓ} M⁺_{(k−i,ℓ−j)} ≅ B(k, ℓ)`,
  `(P_{i,j}) ↦ ∑ x₁^i x₂^j P_{i,j}`, so `dim B(k, ℓ) = ∑_{i≤k, j≤ℓ} dim M⁺_{(k−i,ℓ−j)}`.
* `finrank_separatelyMonogenicSubmodule`, `finrank_separatelyMonogenicSubmodule_eq_mul` —
  **Lemma 4.1**: `dim M⁺_{(k,ℓ)} = 2^{a+b} (a + k − 2 choose k)(b + ℓ − 2 choose ℓ)
  = dim M⁺(a; k) · dim M⁺(b; ℓ)`, by induction on `k + ℓ` from the two expressions for
  `dim B(k, ℓ)` and the hockey-stick identity (`sum_range_choose_hockey`).

## Conventions and deviations

Dimensions are real, of spaces of polynomials with values in `Cl_{0,a+b}` for `M⁺_{(k,ℓ)}` and in
`Cl_{0,a}`, `Cl_{0,b}` for `M⁺(a; k)`, `M⁺(b; ℓ)`, as in `finrank_homogeneousMonogenic_add_eq_sum`
(`Polynomial/BasisConstruction.lean`, which states the numerical identity of Lemmas 4.1–4.2
combined); the source counts over a single `C`. The route is the inversion of Theorem 3.3.3
rather than the source's CK isomorphism `M⁺_{(k,ℓ)} ≅ P_{k,ℓ}(m₁ − 1; m₂ − 1; C)`. Lemma 4.2 for
the spaces is `finrank_homogeneousMonogenic_eq_sum_separatelyMonogenic`; Lemma 4.1 as an isomorphism
`M⁺(a; k) ⊗ M⁺(b; ℓ) ≅ M⁺_{(k,ℓ)}` is `Harmonic/Polyaxial/SeparatelyMonogenicProductBasis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {a b : ℕ}

/-! ### The bihomogeneous polynomials -/

/-- The Clifford polynomials on `ℝ^{a+b}` homogeneous of degree `k` in `x₁` and `ℓ` in `x₂`:
`E₁ f = k f`, `E₂ f = ℓ f`. -/
def bihomogeneousSubmodule (a b k l : ℕ) : Submodule ℝ (CliffordPolynomial (a + b)) :=
  LinearMap.ker (blockEuler (firstBlock a b) - (k : ℝ) • LinearMap.id) ⊓
    LinearMap.ker (blockEuler (secondBlock a b) - (l : ℝ) • LinearMap.id)

theorem mem_bihomogeneousSubmodule {k l : ℕ} {f : CliffordPolynomial (a + b)} :
    f ∈ bihomogeneousSubmodule a b k l ↔
      blockEuler (firstBlock a b) f = (k : ℝ) • f ∧ blockEuler (secondBlock a b) f = (l : ℝ) • f := by
  simp [bihomogeneousSubmodule, sub_eq_zero]

/-- The monomial basis `e_S xᵘ` of the Clifford polynomials. -/
def cliffordMonomialBasis (n : ℕ) :
    Module.Basis (Finset (Fin n) × (Fin n →₀ ℕ)) ℝ (CliffordPolynomial n) :=
  (euclideanCliffordBasis n).tensorProduct (MvPolynomial.basisMonomials (Fin n) ℝ)

theorem cliffordMonomialBasis_apply (n : ℕ) (S : Finset (Fin n)) (u : Fin n →₀ ℕ) :
    cliffordMonomialBasis n (S, u) = euclideanCliffordBasis n S ⊗ₜ[ℝ] MvPolynomial.monomial u 1 := by
  simp [cliffordMonomialBasis, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]

/-- The block degree `∑_{i ∈ S} uᵢ` of an exponent. -/
def blockDegree {n : ℕ} (S : Finset (Fin n)) (u : Fin n →₀ ℕ) : ℕ := ∑ i ∈ S, u i

theorem blockEuler_cliffordMonomialBasis {n : ℕ} (S : Finset (Fin n))
    (i : Finset (Fin n) × (Fin n →₀ ℕ)) :
    blockEuler S (cliffordMonomialBasis n i) =
      (blockDegree S i.2 : ℝ) • cliffordMonomialBasis n i := by
  obtain ⟨T, u⟩ := i
  rw [cliffordMonomialBasis_apply, blockEuler_tmul_monomial, blockDegree]

/-- The coordinates of `E_S f` in the monomial basis: the diagonal action. -/
theorem repr_blockEuler {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n)
    (i : Finset (Fin n) × (Fin n →₀ ℕ)) :
    (cliffordMonomialBasis n).repr (blockEuler S f) i =
      (blockDegree S i.2 : ℝ) * (cliffordMonomialBasis n).repr f i := by
  conv_lhs => rw [← (cliffordMonomialBasis n).linearCombination_repr f]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, Finset.sum_apply']
  simp only [map_smul, blockEuler_cliffordMonomialBasis, smul_smul, Module.Basis.repr_self,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp [mul_comm]
  · intro j _ hj; simp [hj]
  · intro hi; simp [Finsupp.notMem_support_iff.1 hi]

/-- The exponents of block degrees `(k, ℓ)`. -/
def bidegreeSet (a b k l : ℕ) : Set (Finset (Fin (a + b)) × (Fin (a + b) →₀ ℕ)) :=
  {i | blockDegree (firstBlock a b) i.2 = k ∧ blockDegree (secondBlock a b) i.2 = l}

/-- **`B(k, ℓ)` is spanned by the monomials of block degrees `(k, ℓ)`**. -/
theorem bihomogeneousSubmodule_eq_span (k l : ℕ) :
    bihomogeneousSubmodule a b k l =
      Submodule.span ℝ (cliffordMonomialBasis (a + b) '' bidegreeSet a b k l) := by
  ext f
  rw [mem_bihomogeneousSubmodule, Module.Basis.mem_span_image]
  constructor
  · rintro ⟨h₁, h₂⟩ i hi
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hi
    have e₁ := congrArg (fun g => (cliffordMonomialBasis (a + b)).repr g i) h₁
    have e₂ := congrArg (fun g => (cliffordMonomialBasis (a + b)).repr g i) h₂
    simp only [repr_blockEuler, map_smul, Finsupp.smul_apply, smul_eq_mul] at e₁ e₂
    refine ⟨?_, ?_⟩
    · exact_mod_cast mul_right_cancel₀ hi e₁
    · exact_mod_cast mul_right_cancel₀ hi e₂
  · intro h
    refine ⟨(cliffordMonomialBasis (a + b)).ext_elem fun i => ?_,
      (cliffordMonomialBasis (a + b)).ext_elem fun i => ?_⟩
    all_goals
      simp only [repr_blockEuler, map_smul, Finsupp.smul_apply, smul_eq_mul]
      by_cases hi : (cliffordMonomialBasis (a + b)).repr f i = 0
      · simp [hi]
      · have := h (Finsupp.mem_support_iff.2 hi)
        simp only [bidegreeSet, Set.mem_ofPred_eq] at this
        simp [this.1, this.2]

theorem blockDegree_firstBlock (u : Fin (a + b) →₀ ℕ) :
    blockDegree (firstBlock a b) u = ∑ j : Fin a, u (Fin.castAdd b j) := by
  simp [blockDegree, firstBlock, Finset.sum_map]

theorem blockDegree_secondBlock (u : Fin (a + b) →₀ ℕ) :
    blockDegree (secondBlock a b) u = ∑ j : Fin b, u (Fin.natAdd a j) := by
  simp [blockDegree, secondBlock, Finset.sum_map]

/-- **Exponents of block degrees `(k, ℓ)` are pairs of homogeneous exponents.** -/
def bidegreeExponentEquiv (a b k l : ℕ) :
    {u : Fin (a + b) →₀ ℕ // blockDegree (firstBlock a b) u = k ∧
        blockDegree (secondBlock a b) u = l} ≃
      HomogeneousExponent a k × HomogeneousExponent b l where
  toFun u := (⟨Finsupp.equivFunOnFinite.symm fun j => u.1 (Fin.castAdd b j), by
      have h := u.2.1
      rw [blockDegree_firstBlock] at h
      rw [Finsupp.degree_eq_sum]; simpa using h⟩,
    ⟨Finsupp.equivFunOnFinite.symm fun j => u.1 (Fin.natAdd a j), by
      have h := u.2.2
      rw [blockDegree_secondBlock] at h
      rw [Finsupp.degree_eq_sum]; simpa using h⟩)
  invFun p := ⟨Finsupp.equivFunOnFinite.symm (Fin.append p.1.1 p.2.1), by
      have h₁ := p.1.2
      have h₂ := p.2.2
      rw [Finsupp.degree_eq_sum] at h₁ h₂
      refine ⟨?_, ?_⟩
      · rw [blockDegree_firstBlock]; simpa using h₁
      · rw [blockDegree_secondBlock]; simpa using h₂⟩
  left_inv u := by
    apply Subtype.ext
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  right_inv p := by
    ext j <;> simp

/-- **The dimension of `B(k, ℓ)`**: `2^{a+b} (a + k − 1 choose k)(b + ℓ − 1 choose ℓ)`. -/
theorem finrank_bihomogeneousSubmodule (k l : ℕ) :
    Module.finrank ℝ (bihomogeneousSubmodule a b k l) =
      2 ^ (a + b) * ((a + k - 1).choose k * (b + l - 1).choose l) := by
  classical
  let E := bidegreeExponentEquiv a b k l
  let e : bidegreeSet a b k l ≃
      Finset (Fin (a + b)) × (HomogeneousExponent a k × HomogeneousExponent b l) :=
    { toFun := fun i => (i.1.1, E ⟨i.1.2, i.2⟩)
      invFun := fun p => ⟨(p.1, (E.symm p.2).1), (E.symm p.2).2⟩
      left_inv := fun i => by simp
      right_inv := fun p => by
        rcases p with ⟨S, q⟩
        exact Prod.ext rfl ((congrArg E (Subtype.coe_eta _ _)).trans (E.apply_symm_apply q)) }
  have : Finite (bidegreeSet a b k l) := Finite.of_equiv _ e.symm
  let _ : Fintype (bidegreeSet a b k l) := Fintype.ofFinite _
  have hli : LinearIndependent ℝ fun i : bidegreeSet a b k l => cliffordMonomialBasis (a + b) i :=
    (cliffordMonomialBasis (a + b)).linearIndependent.comp _ Subtype.val_injective
  rw [bihomogeneousSubmodule_eq_span, Set.image_eq_range, finrank_span_eq_card hli,
    ← Nat.card_eq_fintype_card, Nat.card_congr e, Nat.card_prod, Nat.card_prod,
    natCard_homogeneousExponent, natCard_homogeneousExponent, Nat.card_eq_fintype_card,
    Fintype.card_finset, Fintype.card_fin]

/-! ### `B(k, ℓ) = ⊕ x₁^i x₂^j M⁺_{(k−i,ℓ−j)}` -/

local notation "X₁" => blockPosition (firstBlock a b)
local notation "X₂" => blockPosition (secondBlock a b)

instance finiteDimensional_separatelyMonogenicSubmodule (k l : ℕ) :
    FiniteDimensional ℝ (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) :=
  Submodule.finiteDimensional_of_le
    (separatelyMonogenicSubmodule_le firstBlock_disjoint_secondBlock firstBlock_union_secondBlock k l)

/-- `M⁺_{(k,ℓ)}` is free over `ℝ`; `Module.Free.of_divisionRing` up to the `Real.semiring` instance
path of the ambient polynomial module. -/
instance moduleFree_separatelyMonogenicSubmodule {n : ℕ} (S T : Finset (Fin n)) (k l : ℕ) :
    Module.Free ℝ (separatelyMonogenicSubmodule S T k l) := by
  convert Module.Free.of_divisionRing ℝ (separatelyMonogenicSubmodule S T k l)

/-- `x₁^i x₂^j P ∈ B(k, ℓ)` for `P ∈ M⁺_{(k−i,ℓ−j)}`, `i ≤ k`, `j ≤ ℓ`. -/
theorem pow_pow_mem_bihomogeneousSubmodule {k l i j : ℕ} (hi : i ≤ k) (hj : j ≤ l)
    {P : CliffordPolynomial (a + b)}
    (hP : P ∈ separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) (k - i) (l - j)) :
    (X₁ ^ i) ((X₂ ^ j) P) ∈ bihomogeneousSubmodule a b k l := by
  obtain ⟨-, -, hE₁, hE₂⟩ := mem_separatelyMonogenicSubmodule.mp hP
  have hd := firstBlock_disjoint_secondBlock (a := a) (b := b)
  rw [mem_bihomogeneousSubmodule, Module.End.coe_pow, Module.End.coe_pow]
  refine ⟨?_, ?_⟩
  · rw [blockEuler_blockPosition_iterate_self _
      (blockEuler_blockPosition_iterate_of_eq_smul hd hE₁ j) i]
    congr 1
    push_cast [hi]
    ring
  · have h₂ := blockEuler_blockPosition_iterate_self _ hE₂ j
    rw [blockEuler_blockPosition_iterate_of_eq_smul hd.symm h₂ i]
    congr 1
    push_cast [hj]
    ring

/-- The index set `{(i, j) : i ≤ k, j ≤ ℓ}`. -/
abbrev bidegreeIndex (k l : ℕ) := (range (k + 1) ×ˢ range (l + 1) : Finset (ℕ × ℕ))

/-- **Theorem 3.3.3 as a linear isomorphism**: `(P_{i,j}) ↦ ∑ x₁^i x₂^j P_{i,j}` from
`∏_{i≤k, j≤ℓ} M⁺_{(k−i,ℓ−j)}` onto `B(k, ℓ)`. -/
def biaxialSumMap (a b k l : ℕ) :
    (∀ p : bidegreeIndex k l,
      separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) (k - p.1.1) (l - p.1.2)) →ₗ[ℝ]
      bihomogeneousSubmodule a b k l where
  toFun x := ⟨∑ p, (blockPosition (firstBlock a b) ^ p.1.1)
      ((blockPosition (secondBlock a b) ^ p.1.2) (x p : CliffordPolynomial (a + b))),
    Submodule.sum_mem _ fun p _ => by
      have hp := Finset.mem_product.1 p.2
      exact pow_pow_mem_bihomogeneousSubmodule (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp.1))
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp.2)) (x p).2⟩
  map_add' x y := by
    ext1
    simp [Finset.sum_add_distrib]
  map_smul' c x := by
    ext1
    simp [Finset.smul_sum]

theorem sum_bidegreeIndex {M : Type*} [AddCommMonoid M] (k l : ℕ) (f : ℕ → ℕ → M) :
    ∑ p : bidegreeIndex k l, f p.1.1 p.1.2 = ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1), f i j := by
  rw [Finset.sum_coe_sort (bidegreeIndex k l) (fun q => f q.1 q.2), Finset.sum_product]

theorem biaxialSumMap_bijective (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    Function.Bijective (biaxialSumMap a b k l) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun z hxy => ?_, fun y => ?_⟩
  · -- injectivity: the uniqueness in Theorem 3.3.3
    set P : ℕ → ℕ → CliffordPolynomial (a + b) := fun i j =>
      if h : (i, j) ∈ bidegreeIndex k l then (z ⟨(i, j), h⟩ : CliffordPolynomial (a + b)) else 0
    have hP : ∀ i ≤ k, ∀ j ≤ l, P i j ∈
        separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) (k - i) (l - j) := by
      intro i hi j hj
      simp only [P]
      split_ifs with h
      · exact (z ⟨(i, j), h⟩).2
      · exact zero_mem _
    have hsum : ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1),
        (blockPosition (firstBlock a b) ^ i) ((blockPosition (secondBlock a b) ^ j) (P i j)) = 0 := by
      have h0 := congrArg Subtype.val hxy
      simp only [biaxialSumMap, LinearMap.coe_mk, AddHom.coe_mk, ZeroMemClass.coe_zero] at h0
      rw [← h0, ← sum_bidegreeIndex k l (fun i j =>
        (blockPosition (firstBlock a b) ^ i) ((blockPosition (secondBlock a b) ^ j) (P i j)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [P, p.2, ↓reduceDIte]
    have h0 := eq_zero_of_biaxial_sum_eq_zero ha hb hP hsum
    funext p
    have hp := Finset.mem_product.1 p.2
    have := h0 p.1.1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp.1)) p.1.2
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hp.2))
    simp only [P, p.2, ↓reduceDIte] at this
    exact Subtype.ext this
  · -- surjectivity: the existence in Theorem 3.3.3
    obtain ⟨h₁, h₂⟩ := mem_bihomogeneousSubmodule.1 y.2
    obtain ⟨P, hP, hsum⟩ := exists_biaxial_decomposition ha hb h₁ h₂
    refine ⟨fun p => ⟨P p.1.1 p.1.2, hP _ _⟩, Subtype.ext ?_⟩
    simp only [biaxialSumMap, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsum, sum_bidegreeIndex k l (fun i j =>
      (blockPosition (firstBlock a b) ^ i) ((blockPosition (secondBlock a b) ^ j) (P i j)))]

/-- **`dim B(k, ℓ) = ∑_{i≤k, j≤ℓ} dim M⁺_{(k−i,ℓ−j)}`**, from Theorem 3.3.3. -/
theorem finrank_bihomogeneousSubmodule_eq_sum (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    Module.finrank ℝ (bihomogeneousSubmodule a b k l) =
      ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1), Module.finrank ℝ
        (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) (k - i) (l - j)) := by
  rw [← (LinearEquiv.ofBijective _ (biaxialSumMap_bijective ha hb k l)).finrank_eq,
    Module.finrank_pi_fintype]
  exact sum_bidegreeIndex k l (fun i j => Module.finrank ℝ
    (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) (k - i) (l - j)))

/-! ### Lemma 4.1 -/

/-- The hockey stick: `∑_{i ≤ k} (i + a − 2 choose i) = (a + k − 1 choose k)` for `a ≥ 1`, the dimension
of the scalar homogeneous polynomials of degree `k` in `a` variables as a sum over `a − 1` variables. -/
theorem sum_range_choose_hockey {a : ℕ} (ha : 0 < a) (k : ℕ) :
    ∑ i ∈ range (k + 1), (a + i - 2).choose i = (a + k - 1).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.lt_or_ge a 2 with h | h
    · obtain rfl : a = 1 := by omega
      simp only [show 1 + k - 1 = k by omega, show 1 + (k + 1) - 2 = k by omega,
        show 1 + (k + 1) - 1 = k + 1 by omega, Nat.choose_self, Nat.choose_succ_self, add_zero]
    · rw [show a + (k + 1) - 1 = (a + k - 1) + 1 by omega,
        show a + (k + 1) - 2 = a + k - 1 by omega, Nat.choose_succ_succ', add_comm]

/-- `∑_{i ≤ k} f(k − i) = ∑_{i ≤ k} f(i)`. -/
theorem sum_range_sub_reflect (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ range (k + 1), f (k - i) = ∑ i ∈ range (k + 1), f i := by
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  congr 1
  omega

/-- Peeling the term `(0, 0)` off a double sum. -/
theorem sum_range_sum_range_peel (g : ℕ → ℕ → ℕ) (k l : ℕ) :
    ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1), g i j =
      g 0 0 + (∑ j ∈ range l, g 0 (j + 1) + ∑ i ∈ range k, ∑ j ∈ range (l + 1), g (i + 1) j) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun j => g 0 j)]
  ring

/-- **Lemma 4.1** ([DSS92, II.4, Lemma 4.1, p. 254]), real form: for `ℝ^{a+b} = ℝ^a × ℝ^b`,
`a, b ≥ 1`, `dim M⁺_{(k,ℓ)} = 2^{a+b} (a + k − 2 choose k)(b + ℓ − 2 choose ℓ)`. From
`dim B(k, ℓ) = ∑_{i≤k, j≤ℓ} dim M⁺_{(k−i,ℓ−j)}` (Theorem 3.3.3) and `dim B(k, ℓ)`, by induction on
`k + ℓ`. -/
theorem finrank_separatelyMonogenicSubmodule (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    Module.finrank ℝ (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) =
      2 ^ (a + b) * ((a + k - 2).choose k * (b + l - 2).choose l) := by
  set r : ℕ → ℕ → ℕ := fun k l =>
    Module.finrank ℝ (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) with hr
  set F : ℕ → ℕ → ℕ := fun k l => 2 ^ (a + b) * ((a + k - 2).choose k * (b + l - 2).choose l)
    with hF
  show r k l = F k l
  -- the sums of `F`
  have hFsum : ∀ k l, ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1), F (k - i) (l - j) =
      2 ^ (a + b) * ((a + k - 1).choose k * (b + l - 1).choose l) := by
    intro k l
    simp only [hF, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_range_sub_reflect (fun i => (a + i - 2).choose i) k,
      sum_range_sub_reflect (fun j => (b + j - 2).choose j) l, sum_range_choose_hockey ha,
      sum_range_choose_hockey hb]
  have hrsum : ∀ k l, ∑ i ∈ range (k + 1), ∑ j ∈ range (l + 1), r (k - i) (l - j) =
      2 ^ (a + b) * ((a + k - 1).choose k * (b + l - 1).choose l) := by
    intro k l
    rw [← finrank_bihomogeneousSubmodule_eq_sum ha hb, finrank_bihomogeneousSubmodule]
  induction h : k + l using Nat.strong_induction_on generalizing k l with
  | _ N ih =>
    have h1 := hrsum k l
    rw [← hFsum k l, sum_range_sum_range_peel (fun i j => r (k - i) (l - j)),
      sum_range_sum_range_peel (fun i j => F (k - i) (l - j))] at h1
    have hrest₁ : ∑ j ∈ range l, r (k - 0) (l - (j + 1)) = ∑ j ∈ range l, F (k - 0) (l - (j + 1)) :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj
        exact ih _ (by omega) _ _ rfl
    have hrest₂ : ∑ i ∈ range k, ∑ j ∈ range (l + 1), r (k - (i + 1)) (l - j) =
        ∑ i ∈ range k, ∑ j ∈ range (l + 1), F (k - (i + 1)) (l - j) :=
      Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hi hj
        exact ih _ (by omega) _ _ rfl
    rw [hrest₁, hrest₂] at h1
    simpa only [Nat.sub_zero] using Nat.add_right_cancel h1

/-- **Lemma 4.1** in the source's form: `dim M⁺_{(k,ℓ)} = dim M⁺(a; k) · dim M⁺(b; ℓ)`, the real
dimensions of the homogeneous monogenic polynomials with values in `Cl_{0,a+b}`, `Cl_{0,a}` and
`Cl_{0,b}`. -/
theorem finrank_separatelyMonogenicSubmodule_eq_mul (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    Module.finrank ℝ (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) =
      Module.finrank ℝ (HomogeneousMonogenicPolynomial a k) *
        Module.finrank ℝ (HomogeneousMonogenicPolynomial b l) := by
  rw [finrank_separatelyMonogenicSubmodule ha hb, finrank_homogeneousMonogenic_closedForm ha,
    finrank_homogeneousMonogenic_closedForm hb, pow_add]
  ring

/-- **Lemma 4.2** ([DSS92, II.4, Lemma 4.2, p. 255]), `a, b ≥ 1`:
`dim M⁺(a + b; s) = ∑_{k+ℓ≤s} dim M⁺_{(k,ℓ)}`, the numerical identity
`finrank_homogeneousMonogenic_add_eq_sum` read through Lemma 4.1 for the spaces `M⁺_{(k,ℓ)}`. -/
theorem finrank_homogeneousMonogenic_eq_sum_separatelyMonogenic (ha : 0 < a) (hb : 0 < b) (s : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial (a + b) s) =
      ∑ k ∈ range (s + 1), ∑ l ∈ range (s + 1 - k),
        Module.finrank ℝ (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) := by
  rw [finrank_homogeneousMonogenic_add_eq_sum ha hb]
  simp only [finrank_separatelyMonogenicSubmodule_eq_mul ha hb]

end CliffordAnalysis
