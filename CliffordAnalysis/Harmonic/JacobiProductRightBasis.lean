/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.JacobiProductBasis

/-!
# Theorem 4.5 over the Clifford algebra: the right basis `M^{(i,j)}_{k,ℓ}` of `M⁺(a + b; s)`

The bases of Theorem 4.5 [DSS92, II.4, pp. 262–263] are bases of `M⁺(m; k; C)` over the algebra
`C` of values: `dim M⁺(m₁; k; C)` counts them. This file states the theorem in that form for
`ℝ^{a+b} = ℝ^a × ℝ^b`, `a, b ≥ 1`, values in `Cl_{0,a}`, `Cl_{0,b}` and `Cl_{0,a+b}` acting on the right,
a family `(Pᵢ)` being a basis over `Cl_{0,a}` when `(i, A) ↦ Pᵢ e_A` is a real basis.

* `jacobiFactor_mul` — `S_{s,k,ℓ}(F G) = (S_{s,k,ℓ} F) G`: every factor of `S_{s,k,ℓ}` multiplies on
  the left.
* `cliffordConst_map_basis_mul_polyEmbed` — `e_A Q(x₂) = (−1)^{t|A|} Q(x₂) e_A` for `A` in the first
  block and `Q̂ = (−1)ᵗ Q`; so `(P e_A)(x₁) (Q e_B)(x₂) = (−1)^{t|A|} P(x₁) Q(x₂) e_{A⊔B}`
  (`polyEmbed_mul_cliffordConst_mul`).
* `separatelyMonogenicRightBasis`, `separatelyMonogenicRightBasis_apply` — the products of bases
  over `Cl_{0,a}` and `Cl_{0,b}`, the second of pure parity, are a basis of `M⁺_{(k,ℓ)}` over
  `Cl_{0,a+b}` ([DSS92, II.4, proof of Theorem 4.5, p. 263]), from the real basis of
  `Harmonic/Polyaxial/SeparatelyMonogenicProductBasis.lean` by the signs above and `finsetSplit`,
  `Finset (Fin a) × Finset (Fin b) ≃ Finset (Fin (a + b))`.
* `jacobiProductRightBasis`, `jacobiProductRightBasis_apply` — **Theorem 4.5, the basis over the
  Clifford algebra**: the `M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ} P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)`, `k + ℓ ≤ s`, are a
  basis of `M⁺(a + b; s)` over `Cl_{0,a+b}`.
* `sphereInner_jacobiFactor_polyEmbed_mul_eq_zero_of_ne` — **Theorem 4.5, orthogonality**: for
  mutually orthogonal factors with `(P_k^{(i)}, P_k^{(i)})` real the `M^{(i,j)}_{k,ℓ}` are mutually
  orthogonal in `L₂(S^{a+b−1})`.

## Deviations from the source

The source's `Γ(0, m_j) ∪ {0}`-valuedness enters as two of its consequences: the pure parity of the
second factors, which moves `e_A` across them, and the realness of `(P_k^{(i)}, P_k^{(i)})`. That
the `M^{(i,j)}_{k,ℓ}` are themselves `Γ(0, m) ∪ {0}`-valued (end of the proof, p. 263) is not
formalized; the recursion to `M⁺(1; k)` (p. 263), one coordinate at a time, is
`Harmonic/OrthogonalRightBasis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ### `S_{s,k,ℓ}` commutes with right multiplication -/

section RightMul

variable {n : ℕ}

theorem blockPosition_mul (S : Finset (Fin n)) (F G : CliffordPolynomial n) :
    blockPosition S (F * G) = blockPosition S F * G := by
  rw [blockPosition, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change euclideanCliffordGenerator i • polynomialCoordinateMultiplication i (F * G) =
    (euclideanCliffordGenerator i • polynomialCoordinateMultiplication i F) * G
  rw [polynomialCoordinateMultiplication_mul_left, cliffordSmul_mul]

theorem blockRadiusSqMap_pow_mul (S : Finset (Fin n)) (i : ℕ) (F G : CliffordPolynomial n) :
    (blockRadiusSqMap S ^ i) (F * G) = (blockRadiusSqMap S ^ i) F * G := by
  induction i generalizing F with
  | zero => rfl
  | succ i ih =>
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, blockRadiusSqMap_apply,
        blockRadiusSqMap_apply, blockPosition_mul, blockPosition_mul]
      exact (congrArg _ (neg_mul _ G).symm).trans (ih _)

theorem radialMonomial_mul (S T : Finset (Fin n)) (i j : ℕ) (F G : CliffordPolynomial n) :
    radialMonomial S T i j (F * G) = radialMonomial S T i j F * G := by
  rw [radialMonomial, radialMonomial, blockRadiusSqMap_pow_mul, blockRadiusSqMap_pow_mul]

theorem jacobiHomogeneousMul_mul (S T : Finset (Fin n)) (N : ℕ) (x y : ℝ)
    (F G : CliffordPolynomial n) :
    jacobiHomogeneousMul S T N x y (F * G) = jacobiHomogeneousMul S T N x y F * G := by
  simp only [jacobiHomogeneousMul, Finset.sum_mul, smul_mul_assoc, radialMonomial_mul]

/-- **`S_{s,k,ℓ}(F G) = (S_{s,k,ℓ} F) G`**: `S_{s,k,ℓ}` multiplies on the left. -/
theorem jacobiFactor_mul (S T : Finset (Fin n)) (s k l : ℕ) (F G : CliffordPolynomial n) :
    jacobiFactor S T s k l (F * G) = jacobiFactor S T s k l F * G := by
  unfold jacobiFactor
  split_ifs
  · rfl
  · simp only [jacobiFactorEven, jacobiHomogeneousMul_mul, blockPosition_mul, sub_mul]
  · simp only [jacobiFactorOdd, jacobiHomogeneousMul_mul, blockPosition_mul, smul_mul_assoc,
      sub_mul]

end RightMul

/-! ### Constants -/

section Constants

variable {m n : ℕ}

/-- The constant polynomial `c`. -/
def cliffordConst (c : EuclideanCliffordAlgebra n) : CliffordPolynomial n :=
  c ⊗ₜ[ℝ] (1 : MvPolynomial (Fin n) ℝ)

theorem cliffordConst_mul_eq_smul (c : EuclideanCliffordAlgebra n) (F : CliffordPolynomial n) :
    cliffordConst c * F = c • F := by
  induction F using TensorProduct.inductionOn with
  | tmul d p =>
      rw [cliffordConst, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
        smul_eq_mul]
  | add F G hF hG => rw [mul_add, hF, hG, smul_add]

theorem cliffordConst_mul (c d : EuclideanCliffordAlgebra n) :
    cliffordConst (c * d) = cliffordConst c * cliffordConst d := by
  rw [cliffordConst, cliffordConst, cliffordConst, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem cliffordConst_one : cliffordConst (1 : EuclideanCliffordAlgebra n) = 1 :=
  rfl

theorem polyEmbed_cliffordConst (e : Fin m ↪ Fin n) (c : EuclideanCliffordAlgebra m) :
    polyEmbed e (cliffordConst c) = cliffordConst (CliffordAlgebra.map (coordExtendIsometry e) c) := by
  rw [cliffordConst, polyEmbed_tmul, map_one, cliffordConst]

end Constants

/-! ### Passing a constant of the first block across `Q(x₂)` -/

section TwoBlocks

variable {a b : ℕ}

local notation "L" => polyEmbed (Fin.castAddEmb b)
local notation "R" => polyEmbed (Fin.natAddEmb a)
local notation "map₁" => CliffordAlgebra.map (coordExtendIsometry (Fin.castAddEmb b))
local notation "map₂" => CliffordAlgebra.map (coordExtendIsometry (Fin.natAddEmb a))

theorem castAdd_notMem_range_natAddEmb (i : Fin a) :
    Fin.castAdd b i ∉ Set.range (Fin.natAddEmb a : Fin b ↪ Fin (a + b)) := by
  rintro ⟨j, hj⟩
  exact natAdd_ne_castAdd i j hj

theorem cliffordConst_prod_mul_polyEmbed {Q : CliffordPolynomial b} {t : ℕ}
    (hQ : polyInvolute b Q = (-1 : ℝ) ^ t • Q) (l : List (Fin a)) :
    cliffordConst (l.map fun i => euclideanCliffordGenerator (Fin.castAdd b i)).prod * R Q =
      (-1 : ℝ) ^ (t * l.length) •
        (R Q * cliffordConst (l.map fun i => euclideanCliffordGenerator (Fin.castAdd b i)).prod) := by
  induction l with
  | nil => simp [cliffordConst_one]
  | cons i l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons]
      set g := euclideanCliffordGenerator (Fin.castAdd b i)
      set c := (l.map fun i => euclideanCliffordGenerator (Fin.castAdd b i)).prod
      have h := generator_smul_polyEmbed_mul (Fin.natAddEmb a) (castAdd_notMem_range_natAddEmb i) Q
        (cliffordConst c)
      calc cliffordConst (g * c) * R Q = g • (cliffordConst c * R Q) := by
            rw [cliffordConst_mul, mul_assoc, cliffordConst_mul_eq_smul]
        _ = (-1 : ℝ) ^ (t * l.length) • (g • (R Q * cliffordConst c)) := by
            rw [ih, smul_comm]
        _ = (-1 : ℝ) ^ (t * l.length) • ((-1 : ℝ) ^ t • (R Q * cliffordConst (g * c))) := by
            rw [h, hQ, map_smul, smul_mul_assoc, ← cliffordConst_mul_eq_smul, ← cliffordConst_mul]
        _ = (-1 : ℝ) ^ (t * (l.length + 1)) • (R Q * cliffordConst (g * c)) := by
            rw [smul_smul, ← pow_add]
            congr 2

/-- **`e_A Q(x₂) = (−1)^{t|A|} Q(x₂) e_A`** for `A` in the first block and `Q̂ = (−1)ᵗ Q`. -/
theorem cliffordConst_map_basis_mul_polyEmbed {Q : CliffordPolynomial b} {t : ℕ}
    (hQ : polyInvolute b Q = (-1 : ℝ) ^ t • Q) (A : Finset (Fin a)) :
    cliffordConst (map₁ (euclideanCliffordBasis a A)) * R Q =
      (-1 : ℝ) ^ (t * A.card) • (R Q * cliffordConst (map₁ (euclideanCliffordBasis a A))) := by
  have h : map₁ (euclideanCliffordBasis a A) =
      (A.sort.map fun i => euclideanCliffordGenerator (Fin.castAdd b i)).prod := by
    rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial, map_list_prod, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => cliffordMap_coordExtend_generator _ i)
  rw [h, cliffordConst_prod_mul_polyEmbed hQ, Finset.length_sort]

/-- `(A, B) ↦ A ⊔ B`, the subsets of `Fin (a + b)` as pairs of subsets of the two blocks. -/
def finsetSplit (a b : ℕ) : Finset (Fin a) × Finset (Fin b) ≃ Finset (Fin (a + b)) :=
  Equiv.ofBijective (fun p => p.1.map (Fin.castAddEmb b) ∪ p.2.map (Fin.natAddEmb a)) (by
    refine ⟨?_, fun C => ?_⟩
    · rintro ⟨A, B⟩ ⟨A', B'⟩ h
      have h' : A.map (Fin.castAddEmb b) ∪ B.map (Fin.natAddEmb a) =
          A'.map (Fin.castAddEmb b) ∪ B'.map (Fin.natAddEmb a) := h
      refine Prod.ext (Finset.ext fun i => ?_) (Finset.ext fun j => ?_)
      · rw [← castAdd_mem_union_iff A B, h', castAdd_mem_union_iff]
      · rw [← natAdd_mem_union_iff A B, h', natAdd_mem_union_iff]
    · refine ⟨(univ.filter fun i => Fin.castAdd b i ∈ C, univ.filter fun j => Fin.natAdd a j ∈ C),
        Finset.ext fun x => ?_⟩
      refine Fin.addCases (fun i => ?_) (fun j => ?_) x
      · rw [castAdd_mem_union_iff]; simp
      · rw [natAdd_mem_union_iff]; simp)

theorem finsetSplit_apply (A : Finset (Fin a)) (B : Finset (Fin b)) :
    finsetSplit a b (A, B) = A.map (Fin.castAddEmb b) ∪ B.map (Fin.natAddEmb a) :=
  rfl

/-- From a basis `(−1)^{t(x)|A|} g(x) e_{A⊔B}` to the basis `g(x) e_C`. -/
def rightRebasis {κ : Type*} {V : Submodule ℝ (CliffordPolynomial (a + b))}
    (D : Module.Basis (κ × (Finset (Fin a) × Finset (Fin b))) ℝ V) (t : κ → ℕ) :
    Module.Basis (κ × Finset (Fin (a + b))) ℝ V :=
  (D.reindex ((Equiv.refl κ).prodCongr (finsetSplit a b))).unitsSMul
    fun p => (-1 : ℝˣ) ^ (t p.1 * ((finsetSplit a b).symm p.2).1.card)

theorem rightRebasis_apply {κ : Type*} {V : Submodule ℝ (CliffordPolynomial (a + b))}
    (D : Module.Basis (κ × (Finset (Fin a) × Finset (Fin b))) ℝ V) (t : κ → ℕ)
    (g : κ → CliffordPolynomial (a + b))
    (hD : ∀ x A B, (D (x, (A, B)) : CliffordPolynomial (a + b)) = (-1 : ℝ) ^ (t x * A.card) •
      (g x * cliffordConst (euclideanCliffordBasis (a + b) (finsetSplit a b (A, B)))))
    (x : κ) (C : Finset (Fin (a + b))) :
    (rightRebasis D t (x, C) : CliffordPolynomial (a + b)) =
      g x * cliffordConst (euclideanCliffordBasis (a + b) C) := by
  obtain ⟨⟨A, B⟩, rfl⟩ := (finsetSplit a b).surjective C
  rw [rightRebasis, Module.Basis.unitsSMul_apply, Module.Basis.reindex_apply, Units.smul_def,
    Submodule.coe_smul]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply,
    Equiv.symm_apply_apply, Prod.map]
  rw [hD, smul_smul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_smul]

theorem polyEmbed_mul_cliffordConst_mul (P : CliffordPolynomial a) (Q : CliffordPolynomial b)
    {t : ℕ} (hQ : polyInvolute b Q = (-1 : ℝ) ^ t • Q) (A : Finset (Fin a)) (B : Finset (Fin b)) :
    L (P * cliffordConst (euclideanCliffordBasis a A)) * R (Q * cliffordConst (euclideanCliffordBasis b B)) =
      (-1 : ℝ) ^ (t * A.card) •
        (L P * R Q * cliffordConst (euclideanCliffordBasis (a + b) (finsetSplit a b (A, B)))) := by
  rw [map_mul, map_mul, polyEmbed_cliffordConst, polyEmbed_cliffordConst, mul_assoc (L P),
    ← mul_assoc (cliffordConst _) (R Q), cliffordConst_map_basis_mul_polyEmbed hQ, smul_mul_assoc,
    mul_smul_comm, mul_assoc, mul_assoc, ← cliffordConst_mul, cliffordMap_basis_mul_cliffordMap_basis,
    finsetSplit_apply]

/-- **Theorem 4.5 for `M⁺_{(k,ℓ)}`, over the Clifford algebra** ([DSS92, II.4, proof of Theorem 4.5,
p. 263]): the right basis `Pᵢ(x₁) Q_j(x₂)` of `M⁺_{(k,ℓ)}` (`separatelyMonogenicRightBasis_apply`). -/
def separatelyMonogenicRightBasis (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {ι κ : Type*} (t : κ → ℕ)
    (BP : Module.Basis (ι × Finset (Fin a)) ℝ (HomogeneousMonogenicPolynomial a k))
    (BQ : Module.Basis (κ × Finset (Fin b)) ℝ (HomogeneousMonogenicPolynomial b l)) :
    Module.Basis ((ι × κ) × Finset (Fin (a + b))) ℝ
      (separatelyMonogenicSubmodule (firstBlock a b) (secondBlock a b) k l) :=
  rightRebasis ((separatelyMonogenicProductBasis ha hb BP BQ).reindex
    (Equiv.prodProdProdComm ι (Finset (Fin a)) κ (Finset (Fin b)))) fun x => t x.2

/-- **The products of right bases are a right basis of `M⁺_{(k,ℓ)}`**: if `(i, A) ↦ Pᵢ e_A` and
`(j, B) ↦ Q_j e_B` are real bases of `M⁺(a; k)` and `M⁺(b; ℓ)`, that is, `(Pᵢ)` and `(Q_j)` are
bases over `Cl_{0,a}` and `Cl_{0,b}`, and `Q̂_j = (−1)^{t(j)} Q_j`, then `((i, j), C) ↦
Pᵢ(x₁) Q_j(x₂) e_C` is a real basis of `M⁺_{(k,ℓ)}`: the `Pᵢ(x₁) Q_j(x₂)` are a basis over
`Cl_{0,a+b}`. -/
theorem separatelyMonogenicRightBasis_apply (ha : 0 < a) (hb : 0 < b) {k l : ℕ} {ι κ : Type*}
    (t : κ → ℕ) (BP : Module.Basis (ι × Finset (Fin a)) ℝ (HomogeneousMonogenicPolynomial a k))
    (BQ : Module.Basis (κ × Finset (Fin b)) ℝ (HomogeneousMonogenicPolynomial b l))
    (P : ι → CliffordPolynomial a) (Q : κ → CliffordPolynomial b)
    (hBP : ∀ i A, (BP (i, A) : CliffordPolynomial a) = P i * cliffordConst (euclideanCliffordBasis a A))
    (hBQ : ∀ j B, (BQ (j, B) : CliffordPolynomial b) = Q j * cliffordConst (euclideanCliffordBasis b B))
    (hQ : ∀ j, polyInvolute b (Q j) = (-1 : ℝ) ^ t j • Q j) (i : ι) (j : κ)
    (C : Finset (Fin (a + b))) :
    (separatelyMonogenicRightBasis ha hb t BP BQ ((i, j), C) : CliffordPolynomial (a + b)) =
      L (P i) * R (Q j) * cliffordConst (euclideanCliffordBasis (a + b) C) := by
  refine rightRebasis_apply _ _ (fun x => L (P x.1) * R (Q x.2)) (fun x A B => ?_) (i, j) C
  rw [Module.Basis.reindex_apply]
  change (separatelyMonogenicProductBasis ha hb BP BQ ((x.1, A), (x.2, B)) :
    CliffordPolynomial (a + b)) = _
  rw [separatelyMonogenicProductBasis_apply, hBP, hBQ, polyEmbed_mul_cliffordConst_mul _ _ (hQ x.2)]

/-- Regrouping the index of `jacobiProductBasis` for right bases. -/
def jacobiRightIndexEquiv (s : ℕ) (ι κ : ℕ → Type*) :
    (Σ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s},
        (ι q.1.1 × Finset (Fin a)) × (κ q.1.2 × Finset (Fin b))) ≃
      (Σ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}, ι q.1.1 × κ q.1.2) × (Finset (Fin a) × Finset (Fin b)) where
  toFun x := (⟨x.1, x.2.1.1, x.2.2.1⟩, (x.2.1.2, x.2.2.2))
  invFun y := ⟨y.1.1, (y.1.2.1, y.2.1), (y.1.2.2, y.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Theorem 4.5 over the Clifford algebra**: the right basis `M^{(i,j)}_{k,ℓ}` of `M⁺(a + b; s)`
(`jacobiProductRightBasis_apply`). -/
def jacobiProductRightBasis (ha : 0 < a) (hb : 0 < b) (s : ℕ) {ι κ : ℕ → Type*}
    (t : ∀ l, κ l → ℕ)
    (BP : ∀ k, Module.Basis (ι k × Finset (Fin a)) ℝ (HomogeneousMonogenicPolynomial a k))
    (BQ : ∀ l, Module.Basis (κ l × Finset (Fin b)) ℝ (HomogeneousMonogenicPolynomial b l)) :
    Module.Basis ((Σ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}, ι q.1.1 × κ q.1.2) × Finset (Fin (a + b))) ℝ
      (homogeneousMonogenicSubmodule (a + b) s) :=
  rightRebasis ((jacobiProductBasis ha hb s BP BQ).reindex (jacobiRightIndexEquiv s ι κ))
    fun x => t x.1.1.2 x.2.2

/-- **Theorem 4.5 over the Clifford algebra** ([DSS92, II.4, Theorem 4.5, pp. 262–263]): if
`(i, A) ↦ P_k^{(i)} e_A` and `(j, B) ↦ P_ℓ^{(j)} e_B` are real bases of `M⁺(a; k)` and `M⁺(b; ℓ)`,
that is, the `P_k^{(i)}` and `P_ℓ^{(j)}` are bases over `Cl_{0,a}` and `Cl_{0,b}`, and each
`P_ℓ^{(j)}` has Clifford coefficients of one parity, then `((k, ℓ, i, j), C) ↦ M^{(i,j)}_{k,ℓ} e_C`,
`M^{(i,j)}_{k,ℓ} = S_{s,k,ℓ} P_k^{(i)}(x₁) P_ℓ^{(j)}(x₂)`, is a real basis of `M⁺(a + b; s)`: the
`M^{(i,j)}_{k,ℓ}`, `k + ℓ ≤ s`, are a basis of `M⁺(a + b; s)` over `Cl_{0,a+b}`. -/
theorem jacobiProductRightBasis_apply (ha : 0 < a) (hb : 0 < b) (s : ℕ) {ι κ : ℕ → Type*}
    (t : ∀ l, κ l → ℕ)
    (BP : ∀ k, Module.Basis (ι k × Finset (Fin a)) ℝ (HomogeneousMonogenicPolynomial a k))
    (BQ : ∀ l, Module.Basis (κ l × Finset (Fin b)) ℝ (HomogeneousMonogenicPolynomial b l))
    (P : ∀ k, ι k → CliffordPolynomial a) (Q : ∀ l, κ l → CliffordPolynomial b)
    (hBP : ∀ k i A,
      (BP k (i, A) : CliffordPolynomial a) = P k i * cliffordConst (euclideanCliffordBasis a A))
    (hBQ : ∀ l j B,
      (BQ l (j, B) : CliffordPolynomial b) = Q l j * cliffordConst (euclideanCliffordBasis b B))
    (hQ : ∀ l j, polyInvolute b (Q l j) = (-1 : ℝ) ^ t l j • Q l j)
    (q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}) (i : ι q.1.1) (j : κ q.1.2) (C : Finset (Fin (a + b))) :
    (jacobiProductRightBasis ha hb s t BP BQ (⟨q, i, j⟩, C) : CliffordPolynomial (a + b)) =
      jacobiFactor (firstBlock a b) (secondBlock a b) s q.1.1 q.1.2 (L (P _ i) * R (Q _ j)) *
        cliffordConst (euclideanCliffordBasis (a + b) C) := by
  have hD : ∀ (x : Σ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}, ι q.1.1 × κ q.1.2) A B,
      ((jacobiProductBasis ha hb s BP BQ).reindex (jacobiRightIndexEquiv s ι κ) (x, (A, B)) :
        CliffordPolynomial (a + b)) = (-1 : ℝ) ^ (t x.1.1.2 x.2.2 * A.card) •
        (jacobiFactor (firstBlock a b) (secondBlock a b) s x.1.1.1 x.1.1.2
          (L (P _ x.2.1) * R (Q _ x.2.2)) *
          cliffordConst (euclideanCliffordBasis (a + b) (finsetSplit a b (A, B)))) := by
    intro x A B
    rw [Module.Basis.reindex_apply]
    change (jacobiProductBasis ha hb s BP BQ ⟨x.1, (x.2.1, A), (x.2.2, B)⟩ :
      CliffordPolynomial (a + b)) = _
    rw [jacobiProductBasis_apply, hBP, hBQ, polyEmbed_mul_cliffordConst_mul _ _ (hQ _ x.2.2),
      ← jacobiFactorLinearMap_apply, map_smul, jacobiFactorLinearMap_apply, jacobiFactor_mul]
  rw [jacobiProductRightBasis]
  exact rightRebasis_apply (D := (jacobiProductBasis ha hb s BP BQ).reindex (jacobiRightIndexEquiv s ι κ))
    (t := fun x => t x.1.1.2 x.2.2) (fun x => jacobiFactor (firstBlock a b) (secondBlock a b) s
      x.1.1.1 x.1.1.2 (L (P _ x.2.1) * R (Q _ x.2.2))) hD ⟨q, i, j⟩ C

/-- **Theorem 4.5, orthogonality over the Clifford algebra** ([DSS92, II.4, Theorem 4.5,
pp. 262–263]): for families `P_k^{(i)} ∈ M⁺(a; k)` mutually orthogonal in `L₂(S^{a−1})` with
`(P_k^{(i)}, P_k^{(i)})` real, as for `Γ(0, a) ∪ {0}`-valued ones, and `P_ℓ^{(j)} ∈ M⁺(b; ℓ)`
mutually orthogonal in `L₂(S^{b−1})`, the `M^{(i,j)}_{k,ℓ}`, `k + ℓ ≤ s`, are mutually orthogonal in
`L₂(S^{a+b−1})`. -/
theorem sphereInner_jacobiFactor_polyEmbed_mul_eq_zero_of_ne (ha : 0 < a) (hb : 0 < b) (s : ℕ)
    {ι κ : ℕ → Type*} (P : ∀ k, ι k → CliffordPolynomial a) (Q : ∀ l, κ l → CliffordPolynomial b)
    (hPmem : ∀ k i, P k i ∈ homogeneousMonogenicSubmodule a k)
    (hQmem : ∀ l j, Q l j ∈ homogeneousMonogenicSubmodule b l)
    (hP : ∀ k, Pairwise fun i i' : ι k =>
      sphereInner (sphereRestrict a (P k i)) (sphereRestrict a (P k i')) = 0)
    (hPreal : ∀ k (i : ι k), ∃ c : ℝ,
      sphereInner (sphereRestrict a (P k i)) (sphereRestrict a (P k i)) = algebraMap ℝ _ c)
    (hQ : ∀ l, Pairwise fun j j' : κ l =>
      sphereInner (sphereRestrict b (Q l j)) (sphereRestrict b (Q l j')) = 0) :
    Pairwise fun (x y : Σ q : {q : ℕ × ℕ // q.1 + q.2 ≤ s}, ι q.1.1 × κ q.1.2) => sphereInner
      (sphereRestrict (a + b) (jacobiFactor (firstBlock a b) (secondBlock a b) s x.1.1.1 x.1.1.2
        (L (P _ x.2.1) * R (Q _ x.2.2))))
      (sphereRestrict (a + b) (jacobiFactor (firstBlock a b) (secondBlock a b) s y.1.1.1 y.1.1.2
        (L (P _ y.2.1) * R (Q _ y.2.2)))) = 0 := by
  rintro ⟨q, i, j⟩ ⟨q', i', j'⟩ hne
  by_cases hq : q = q'
  · subst hq
    have hij : (i, j) ≠ (i', j') := fun h => hne (by rw [h])
    refine sphereInner_jacobiFactor_polyEmbed_mul_eq_zero ha hb q.2 (hPmem _ i) (hPmem _ i')
      (hQmem _ j) (hQmem _ j') ?_
    by_cases hi : i = i'
    · subst hi
      exact Or.inr ⟨hPreal _ i, hQ _ fun h => hij (Prod.ext rfl h)⟩
    · exact Or.inl (hP _ hi)
  · exact sphereInner_jacobiFactor_eq_zero ha hb
      (polyEmbed_mul_mem_separatelyMonogenicSubmodule (hPmem _ i) (hQmem _ j))
      (polyEmbed_mul_mem_separatelyMonogenicSubmodule (hPmem _ i') (hQmem _ j')) q.2 q'.2
      fun h => hq (Subtype.ext h)

end TwoBlocks

end CliffordAnalysis
