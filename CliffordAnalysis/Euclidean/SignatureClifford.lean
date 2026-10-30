/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Algebra.CliffordTensorReduction
public import CliffordAnalysis.Algebra.CliffordOrthogonalProduct
public import CliffordAnalysis.Euclidean.Periodicity
public import CliffordAnalysis.Euclidean.Quaternion
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
public import Mathlib.RingTheory.MatrixAlgebra

/-!
# The real Clifford algebras `ℝ_{p,q}` of every signature: reduction and periodicity

The library's Clifford algebras are the Euclidean `Cl_{0,n}`.  [DSS92, I.2, pp. 76–81]
classifies all universal real Clifford algebras `ℝ_{p,q}`, of `ℝ^{p,q}` with `p` generators
squaring to `1` and `q` to `−1`.  Here:

* `sigQuadraticForm`, `SigCliffordAlgebra` — `ℝ^{p,q} = ℝ^p × ℝ^q` with `|x|² − |y|²`, and
  `ℝ_{p,q}`; `sigCliffordCongr` transports along `p = p'`, `q = q'`.
* `sigBasis`, `sigPseudoscalar`, `sigPseudoscalar_mul_self` — the orthonormal basis and
  **`e_N² = (−1)^{n(n−1)/2 + q}`**, `n = p + q` [DSS92, I.1.8, (1.10), p. 68];
  `ι_mul_sigPseudoscalar`, `involute_sigPseudoscalar` — for even `n`, `e_N` is even and
  anticommutes with the vectors.
* `sigReductionEquiv` — **the reduction theorem** [I.2.1.1, p. 76] for `ℝ_{p₁,q₁}`, `p₁ + q₁`
  even, through `tensorReductionEquiv` (`Algebra/CliffordTensorReduction.lean`);
  `sigTensorEquivOfSqOne`, `sigTensorEquivOfSqNegOne` — **Corollary 2.1.2**:
  `ℝ_{p₁+p₂,q₁+q₂} ≅ ℝ_{p₁,q₁} ⊗ ℝ_{p₂,q₂}` when `e_N² = 1`,
  `ℝ_{p₁+q₂,q₁+p₂} ≅ ℝ_{p₁,q₁} ⊗ ℝ_{p₂,q₂}` when `e_N² = −1`.
* `sigTwoZeroTensorEquiv`, `sigZeroTwoTensorEquiv` — **Corollary 2.1.3**:
  `ℝ_{2,0} ⊗ ℝ_{p,q} ≅ ℝ_{q+2,p}` and `ℝ_{0,2} ⊗ ℝ_{p,q} ≅ ℝ_{q,p+2}`;
  `sigFourZeroTensorEquiv`, `sigZeroFourTensorEquiv` — `ℝ_{p+4,q} ≅ ℝ_{4,0} ⊗ ℝ_{p,q}` and
  `ℝ_{p,q+4} ≅ ℝ_{0,4} ⊗ ℝ_{p,q}`.
* `sigFourZeroEquivZeroFour`, `sigEightZeroEquivZeroEight`, `sigEightZeroMatrixEquiv` —
  `ℝ_{4,0} ≅ ℝ_{0,4}`, `ℝ_{8,0} ≅ ℝ_{0,8} ≅ ℝ(16)` (the table, p. 81).
* `sigPeriodicityEquivRight`, `sigPeriodicityEquivLeft` — **the periodicity theorem**
  [I.2.4.1, p. 80]: `ℝ_{p,q+8} ≅ ℝ_{p+8,q} ≅ ℝ_{p,q} ⊗ ℝ(16) ≅ ℝ_{p,q}(16)` for all `p`, `q`.
* `sigZeroOneComplexEquiv`, `sigZeroTwoQuaternionEquiv` — `ℝ_{0,1} ≅ ℂ`, `ℝ_{0,2} ≅ ℍ`
  [I.2.2.1–I.2.2.2, pp. 78–79].
* Auxiliary: `posQuadraticForm`, `finAppendLinearEquiv`, `sigProdIsometryEquiv`
  (`ℝ^{a,b} ⊕ ℝ^{c,d} ≅ ℝ^{a+c,b+d}`), `sigNegIsometryEquiv` (`−ℝ^{p,q} ≅ ℝ^{q,p}`),
  `sigZeroEquivEuclidean` (`ℝ_{0,q} ≅ Cl_{0,q}`), `sixteenTensorEquiv`.

## Deviations from the source

The source proves the periodicity theorem by chaining Corollary 2.1.3 with `ℝ_{0,2} ≅ ℍ`,
`ℝ_{2,0} ≅ ℝ(2)` and the tensor identities (2.1)–(2.2); here `ℝ_{p,q+8}` and `ℝ_{p+8,q}` are reduced
directly by the pseudoscalars of `ℝ_{0,8}` and `ℝ_{8,0}` (both with `e_N² = 1`), and
`ℝ_{8,0} ≅ ℝ_{0,8}` comes from `ℝ_{4,0} ≅ ℝ_{2,0} ⊗ ℝ_{0,2} ≅ ℝ_{0,4}`, so no matrix model of a
low-dimensional `ℝ_{p,q}` other than the library's `Cl_{0,8} ≅ ℝ(16)` is needed.  The matrix
models of `ℝ_{2,0}`, `ℝ_{1,1}`, `ℝ_{1,0}` (I.2.2) are `Euclidean/SignatureMatrix.lean`, the table
`Euclidean/SignatureTable.lean`.  The indices are written `2 + q` for the source's `q + 2`, and
`ℝ(16)` is indexed by `(Fin 2)⁴`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct

namespace CliffordAnalysis

/-! ### The orthogonal spaces `ℝ^{p,q}` -/

/-- The positive definite form `x₁² + ⋯ + x_p²` on `ℝ^p`. -/
def posQuadraticForm (p : ℕ) : QuadraticForm ℝ (Fin p → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (fun _ : Fin p => (1 : ℝ))

/-- **The orthogonal space `ℝ^{p,q}`**: `(x, y) ↦ |x|² − |y|²` on `ℝ^p × ℝ^q`. -/
def sigQuadraticForm (p q : ℕ) : QuadraticForm ℝ ((Fin p → ℝ) × (Fin q → ℝ)) :=
  (posQuadraticForm p).prod (euclideanQuadraticForm q)

/-- **The universal Clifford algebra `ℝ_{p,q}`** of `ℝ^{p,q}`: `p` generators squaring to `1`,
`q` squaring to `−1`. -/
abbrev SigCliffordAlgebra (p q : ℕ) := CliffordAlgebra (sigQuadraticForm p q)

theorem posQuadraticForm_apply {p : ℕ} (x : Fin p → ℝ) :
    posQuadraticForm p x = ∑ i, x i * x i := by
  simp [posQuadraticForm, QuadraticMap.weightedSumSquares_apply]

theorem euclideanQuadraticForm_eq_neg_sum_mul {q : ℕ} (y : Fin q → ℝ) :
    euclideanQuadraticForm q y = -∑ i, y i * y i := by
  simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Finset.sum_neg_distrib]

theorem sigQuadraticForm_apply {p q : ℕ} (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    sigQuadraticForm p q v = ∑ i, v.1 i * v.1 i - ∑ j, v.2 j * v.2 j := by
  rw [sigQuadraticForm, QuadraticMap.prod_apply, posQuadraticForm_apply,
    euclideanQuadraticForm_eq_neg_sum_mul, sub_eq_add_neg]

/-- Transport along `p = p'`, `q = q'`. -/
def sigCliffordCongr {p q p' q' : ℕ} (hp : p = p') (hq : q = q') :
    SigCliffordAlgebra p q ≃ₐ[ℝ] SigCliffordAlgebra p' q' := by
  subst hp hq; exact AlgEquiv.refl

variable {p q : ℕ}

/-! ### Isometries -/

/-- `ℝ^a × ℝ^c ≅ ℝ^{a+c}`, `(x, z) ↦ x ++ z`. -/
def finAppendLinearEquiv (a c : ℕ) : ((Fin a → ℝ) × (Fin c → ℝ)) ≃ₗ[ℝ] (Fin (a + c) → ℝ) where
  toFun v := Fin.append v.1 v.2
  invFun u := (fun i => u (Fin.castAdd c i), fun j => u (Fin.natAdd a j))
  map_add' v w := funext fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  map_smul' r v := funext fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp
  left_inv v := by simp
  right_inv u := funext fun k => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp

theorem sum_mul_self_append {a c : ℕ} (x : Fin a → ℝ) (z : Fin c → ℝ) :
    ∑ k, Fin.append x z k * Fin.append x z k = ∑ i, x i * x i + ∑ j, z j * z j := by
  rw [Fin.sum_univ_add]
  simp

/-- `ℝ^{a,b} ⊕ ℝ^{c,d} ≅ ℝ^{a+c, b+d}`. -/
def sigProdIsometryEquiv (a b c d : ℕ) :
    ((sigQuadraticForm a b).prod (sigQuadraticForm c d)).IsometryEquiv
      (sigQuadraticForm (a + c) (b + d)) where
  toLinearEquiv := (LinearEquiv.prodProdProdComm ℝ _ _ _ _).trans
    ((finAppendLinearEquiv a c).prodCongr (finAppendLinearEquiv b d))
  map_app' v := by
    obtain ⟨⟨x, y⟩, ⟨z, w⟩⟩ := v
    change sigQuadraticForm (a + c) (b + d) (Fin.append x z, Fin.append y w) = _
    rw [sigQuadraticForm_apply, QuadraticMap.prod_apply, sigQuadraticForm_apply,
      sigQuadraticForm_apply]
    dsimp only
    rw [sum_mul_self_append, sum_mul_self_append]
    ring

/-- `−ℝ^{p,q} ≅ ℝ^{q,p}`. -/
def sigNegIsometryEquiv (p q : ℕ) :
    ((-1 : ℝ) • sigQuadraticForm p q).IsometryEquiv (sigQuadraticForm q p) where
  toLinearEquiv := LinearEquiv.prodComm ℝ _ _
  map_app' v := by
    obtain ⟨x, y⟩ := v
    change sigQuadraticForm q p (y, x) = _
    simp only [smul_apply, smul_eq_mul, sigQuadraticForm_apply]
    ring

/-! ### The orthonormal basis and the pseudoscalar of `ℝ_{p,q}` -/

/-- The orthonormal basis `e₁, …, e_p, e_{p+1}, …, e_{p+q}` of `ℝ^{p,q}`, as a list. -/
def sigBasis (p q : ℕ) : List ((Fin p → ℝ) × (Fin q → ℝ)) :=
  (List.finRange p).map (fun i => (Pi.single i 1, 0)) ++
    (List.finRange q).map (fun j => (0, Pi.single j 1))

theorem length_sigBasis (p q : ℕ) : (sigBasis p q).length = p + q := by
  simp [sigBasis]

theorem single_mul_single_of_ne {n : ℕ} {i j : Fin n} (h : i ≠ j) (k : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) k * (Pi.single j (1 : ℝ) : Fin n → ℝ) k = 0 := by
  by_cases hk : k = i <;> simp [Pi.single_apply, hk, h]

theorem sigQuadraticForm_isOrtho {v w : (Fin p → ℝ) × (Fin q → ℝ)}
    (h₁ : ∀ i, v.1 i * w.1 i = 0) (h₂ : ∀ j, v.2 j * w.2 j = 0) :
    (sigQuadraticForm p q).IsOrtho v w := by
  show sigQuadraticForm p q (v + w) = sigQuadraticForm p q v + sigQuadraticForm p q w
  simp only [sigQuadraticForm_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  have e₁ : ∀ i, (v.1 i + w.1 i) * (v.1 i + w.1 i) = v.1 i * v.1 i + w.1 i * w.1 i := fun i => by
    linear_combination 2 * h₁ i
  have e₂ : ∀ j, (v.2 j + w.2 j) * (v.2 j + w.2 j) = v.2 j * v.2 j + w.2 j * w.2 j := fun j => by
    linear_combination 2 * h₂ j
  simp only [e₁, e₂, Finset.sum_add_distrib]
  ring

theorem sigBasis_pairwise (p q : ℕ) : (sigBasis p q).Pairwise (sigQuadraticForm p q).IsOrtho := by
  rw [sigBasis, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨(List.nodup_finRange p).imp fun hij => sigQuadraticForm_isOrtho
      (single_mul_single_of_ne hij) (fun _ => by simp),
    (List.nodup_finRange q).imp fun hij => sigQuadraticForm_isOrtho (fun _ => by simp)
      (single_mul_single_of_ne hij), ?_⟩
  simp only [List.mem_map, List.mem_finRange, true_and]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  exact sigQuadraticForm_isOrtho (fun _ => by simp) (fun _ => by simp)

theorem prod_map_sigBasis (p q : ℕ) :
    ((sigBasis p q).map (sigQuadraticForm p q)).prod = (-1 : ℝ) ^ q := by
  have h₁ : ∀ i : Fin p, sigQuadraticForm p q (Pi.single i 1, 0) = 1 := fun i => by
    simp [sigQuadraticForm_apply, Pi.single_apply]
  have h₂ : ∀ j : Fin q, sigQuadraticForm p q (0, Pi.single j 1) = -1 := fun j => by
    simp [sigQuadraticForm_apply, Pi.single_apply]
  simp [sigBasis, List.map_append, List.map_map, Function.comp_def, h₁, h₂]

theorem mem_span_sigBasis (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    v ∈ Submodule.span ℝ {w | w ∈ sigBasis p q} := by
  have hv : v = ∑ i, v.1 i • ((Pi.single i 1, 0) : (Fin p → ℝ) × (Fin q → ℝ)) +
      ∑ j, v.2 j • ((0, Pi.single j 1) : (Fin p → ℝ) × (Fin q → ℝ)) := by
    refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;>
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_) <;>
    exact Submodule.subset_span (by simp [sigBasis])

/-- **The pseudoscalar** `e_N = e₁ ⋯ e_{p+q}` of `ℝ_{p,q}`. -/
def sigPseudoscalar (p q : ℕ) : SigCliffordAlgebra p q :=
  cliffordListProd (sigQuadraticForm p q) (sigBasis p q)

/-- **`e_N² = (−1)^{n(n−1)/2 + q}`**, `n = p + q` [DSS92, I.1.8, (1.10), p. 68]. -/
theorem sigPseudoscalar_mul_self (p q : ℕ) :
    sigPseudoscalar p q * sigPseudoscalar p q =
      algebraMap ℝ _ ((-1 : ℝ) ^ ((p + q).choose 2 + q)) := by
  rw [sigPseudoscalar, cliffordListProd_mul_self (sigBasis_pairwise p q), length_sigBasis,
    prod_map_sigBasis, pow_add]

/-- For even `p + q` the pseudoscalar anticommutes with every vector. -/
theorem ι_mul_sigPseudoscalar (h : Even (p + q)) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    ι (sigQuadraticForm p q) v * sigPseudoscalar p q =
      -(sigPseudoscalar p q * ι (sigQuadraticForm p q) v) :=
  ι_mul_cliffordListProd_of_mem_span (sigBasis_pairwise p q)
    (by rwa [length_sigBasis]) (mem_span_sigBasis v)

/-- For even `p + q` the pseudoscalar is even. -/
theorem involute_sigPseudoscalar (h : Even (p + q)) :
    involute (sigPseudoscalar p q) = sigPseudoscalar p q := by
  rw [sigPseudoscalar, involute_cliffordListProd, length_sigBasis, h.neg_one_pow, one_smul]

/-! ### The reduction theorem for `ℝ_{p,q}` -/

/-- `c · Q ≅ Q` for `c = 1`. -/
def smulIsometryEquivOfEqOne {M : Type*} [AddCommGroup M] [Module ℝ M] (Q : QuadraticForm ℝ M)
    {c : ℝ} (hc : c = 1) : (c • Q).IsometryEquiv Q where
  toLinearEquiv := LinearEquiv.refl ℝ M
  map_app' v := by simp [hc]

/-- `c · ℝ^{p,q} ≅ ℝ^{q,p}` for `c = −1`. -/
def smulSigIsometryEquivOfEqNegOne (p q : ℕ) {c : ℝ} (hc : c = -1) :
    (c • sigQuadraticForm p q).IsometryEquiv (sigQuadraticForm q p) where
  toLinearEquiv := LinearEquiv.prodComm ℝ _ _
  map_app' v := by
    rw [hc]
    exact (sigNegIsometryEquiv p q).map_app v

/-- **The reduction theorem for `ℝ_{p,q}`** [DSS92, I.2.1.1, p. 76]: for `p₁ + q₁` even and `e_N`
the pseudoscalar of `ℝ_{p₁,q₁}`, `C(ℝ^{p₁,q₁} ⊕ e_N² ℝ^{p₂,q₂}) ≅ ℝ_{p₁,q₁} ⊗ ℝ_{p₂,q₂}`. -/
def sigReductionEquiv (p₁ q₁ p₂ q₂ : ℕ) (h : Even (p₁ + q₁)) :
    CliffordAlgebra ((sigQuadraticForm p₁ q₁).prod
        (((-1 : ℝ) ^ ((p₁ + q₁).choose 2 + q₁)) • sigQuadraticForm p₂ q₂)) ≃ₐ[ℝ]
      SigCliffordAlgebra p₁ q₁ ⊗[ℝ] SigCliffordAlgebra p₂ q₂ :=
  tensorReductionEquiv (Q₂ := sigQuadraticForm p₂ q₂) (ι_mul_sigPseudoscalar h)
    (sigPseudoscalar_mul_self p₁ q₁) (pow_ne_zero _ (by norm_num)) (involute_sigPseudoscalar h)

/-- **Corollary 2.1.2 for `e_N² = 1`** [DSS92, I.2.1.2, p. 77]: for `p₁ + q₁` even with
`(−1)^{n₁(n₁−1)/2 + q₁} = 1`, `ℝ_{p₁+p₂, q₁+q₂} ≅ ℝ_{p₁,q₁} ⊗ ℝ_{p₂,q₂}`. -/
def sigTensorEquivOfSqOne (p₁ q₁ p₂ q₂ : ℕ) (h : Even (p₁ + q₁))
    (hc : (-1 : ℝ) ^ ((p₁ + q₁).choose 2 + q₁) = 1) :
    SigCliffordAlgebra (p₁ + p₂) (q₁ + q₂) ≃ₐ[ℝ]
      SigCliffordAlgebra p₁ q₁ ⊗[ℝ] SigCliffordAlgebra p₂ q₂ :=
  (equivOfIsometry ((QuadraticMap.IsometryEquiv.refl _).prod
      (smulIsometryEquivOfEqOne _ hc) |>.trans (sigProdIsometryEquiv p₁ q₁ p₂ q₂))).symm.trans
    (sigReductionEquiv p₁ q₁ p₂ q₂ h)

/-- **Corollary 2.1.2 for `e_N² = −1`** [DSS92, I.2.1.2, p. 77]: for `p₁ + q₁` even with
`(−1)^{n₁(n₁−1)/2 + q₁} = −1`, `ℝ_{p₁+q₂, q₁+p₂} ≅ ℝ_{p₁,q₁} ⊗ ℝ_{p₂,q₂}`. -/
def sigTensorEquivOfSqNegOne (p₁ q₁ p₂ q₂ : ℕ) (h : Even (p₁ + q₁))
    (hc : (-1 : ℝ) ^ ((p₁ + q₁).choose 2 + q₁) = -1) :
    SigCliffordAlgebra (p₁ + q₂) (q₁ + p₂) ≃ₐ[ℝ]
      SigCliffordAlgebra p₁ q₁ ⊗[ℝ] SigCliffordAlgebra p₂ q₂ :=
  (equivOfIsometry ((QuadraticMap.IsometryEquiv.refl _).prod
      (smulSigIsometryEquivOfEqNegOne p₂ q₂ hc) |>.trans
        (sigProdIsometryEquiv p₁ q₁ q₂ p₂))).symm.trans
    (sigReductionEquiv p₁ q₁ p₂ q₂ h)

/-- **Corollary 2.1.3 (i)** [DSS92, I.2.1.3, p. 77]: `ℝ_{2,0} ⊗ ℝ_{p,q} ≅ ℝ_{q+2,p}`. -/
def sigTwoZeroTensorEquiv (p q : ℕ) :
    SigCliffordAlgebra (2 + q) p ≃ₐ[ℝ] SigCliffordAlgebra 2 0 ⊗[ℝ] SigCliffordAlgebra p q :=
  (sigCliffordCongr rfl (zero_add p)).symm.trans
    (sigTensorEquivOfSqNegOne 2 0 p q (by decide) (by rw [Nat.choose_two_right]; norm_num))

/-- **Corollary 2.1.3 (ii)** [DSS92, I.2.1.3, p. 77]: `ℝ_{0,2} ⊗ ℝ_{p,q} ≅ ℝ_{q,p+2}`. -/
def sigZeroTwoTensorEquiv (p q : ℕ) :
    SigCliffordAlgebra q (2 + p) ≃ₐ[ℝ] SigCliffordAlgebra 0 2 ⊗[ℝ] SigCliffordAlgebra p q :=
  (sigCliffordCongr (zero_add q) rfl).symm.trans
    (sigTensorEquivOfSqNegOne 0 2 p q (by decide) (by rw [Nat.choose_two_right]; norm_num))

/-- `ℝ_{4+p,q} ≅ ℝ_{4,0} ⊗ ℝ_{p,q}`. -/
def sigFourZeroTensorEquiv (p q : ℕ) :
    SigCliffordAlgebra (4 + p) q ≃ₐ[ℝ] SigCliffordAlgebra 4 0 ⊗[ℝ] SigCliffordAlgebra p q :=
  (sigCliffordCongr rfl (zero_add q)).symm.trans
    (sigTensorEquivOfSqOne 4 0 p q (by decide) (by rw [Nat.choose_two_right]; norm_num))

/-- `ℝ_{p,4+q} ≅ ℝ_{0,4} ⊗ ℝ_{p,q}`. -/
def sigZeroFourTensorEquiv (p q : ℕ) :
    SigCliffordAlgebra p (4 + q) ≃ₐ[ℝ] SigCliffordAlgebra 0 4 ⊗[ℝ] SigCliffordAlgebra p q :=
  (sigCliffordCongr (zero_add p) rfl).symm.trans
    (sigTensorEquivOfSqOne 0 4 p q (by decide) (by rw [Nat.choose_two_right]; norm_num))

/-- **`ℝ_{4,0} ≅ ℝ_{0,4}`**: both are `ℝ_{2,0} ⊗ ℝ_{0,2}`, by Corollary 2.1.3 (i) and (ii). -/
def sigFourZeroEquivZeroFour : SigCliffordAlgebra 4 0 ≃ₐ[ℝ] SigCliffordAlgebra 0 4 :=
  (sigTwoZeroTensorEquiv 0 2).trans
    ((Algebra.TensorProduct.comm ℝ _ _).trans (sigZeroTwoTensorEquiv 2 0).symm)

/-- **`ℝ_{8,0} ≅ ℝ_{0,8}`**: `ℝ_{4,0} ⊗ ℝ_{4,0} ≅ ℝ_{0,4} ⊗ ℝ_{0,4}`. -/
def sigEightZeroEquivZeroEight : SigCliffordAlgebra 8 0 ≃ₐ[ℝ] SigCliffordAlgebra 0 8 :=
  (sigFourZeroTensorEquiv 4 0).trans
    ((Algebra.TensorProduct.congr sigFourZeroEquivZeroFour sigFourZeroEquivZeroFour).trans
      (sigZeroFourTensorEquiv 0 4).symm)

/-- `ℝ^{0,q} ≅ ℝ^{0,q}` of the Euclidean model: `ℝ_{0,q} ≅ Cl_{0,q}`. -/
def sigZeroIsometryEquiv (q : ℕ) :
    (sigQuadraticForm 0 q).IsometryEquiv (euclideanQuadraticForm q) where
  toLinearEquiv := LinearEquiv.uniqueProd
  map_app' v := by
    obtain ⟨x, y⟩ := v
    change euclideanQuadraticForm q y = sigQuadraticForm 0 q (x, y)
    simp [sigQuadraticForm, posQuadraticForm]

/-- `ℝ_{0,q} ≅ Cl_{0,q}`. -/
def sigZeroEquivEuclidean (q : ℕ) : SigCliffordAlgebra 0 q ≃ₐ[ℝ] EuclideanCliffordAlgebra q :=
  equivOfIsometry (sigZeroIsometryEquiv q)

/-- `ℝ_{0,8} ≅ ℝ(16)`. -/
def sigZeroEightMatrixEquiv :
    SigCliffordAlgebra 0 8 ≃ₐ[ℝ] Matrix SixteenIndex SixteenIndex ℝ :=
  (sigZeroEquivEuclidean 8).trans cliffordEightMatrixEquiv

/-- **`ℝ_{8,0} ≅ ℝ(16)`** [DSS92, I.2.4, table, p. 81]. -/
def sigEightZeroMatrixEquiv :
    SigCliffordAlgebra 8 0 ≃ₐ[ℝ] Matrix SixteenIndex SixteenIndex ℝ :=
  sigEightZeroEquivZeroEight.trans sigZeroEightMatrixEquiv

/-- `ℝ(16) ⊗ A ≅ A(16)`. -/
def sixteenTensorEquiv (A : Type*) [Ring A] [Algebra ℝ A] :
    Matrix SixteenIndex SixteenIndex ℝ ⊗[ℝ] A ≃ₐ[ℝ] Matrix SixteenIndex SixteenIndex A :=
  (Algebra.TensorProduct.comm ℝ _ _).trans (matrixEquivTensor SixteenIndex ℝ A).symm

/-- **The periodicity theorem, `q ↦ q + 8`** [DSS92, I.2.4.1, p. 80]:
`ℝ_{p,q+8} ≅ ℝ_{p,q} ⊗ ℝ(16) ≅ ℝ_{p,q}(16)`. -/
def sigPeriodicityEquivRight (p q : ℕ) :
    SigCliffordAlgebra p (8 + q) ≃ₐ[ℝ]
      Matrix SixteenIndex SixteenIndex (SigCliffordAlgebra p q) :=
  ((sigCliffordCongr (zero_add p) rfl).symm.trans
    (sigTensorEquivOfSqOne 0 8 p q (by decide) (by rw [Nat.choose_two_right]; norm_num))).trans
    ((Algebra.TensorProduct.congr sigZeroEightMatrixEquiv AlgEquiv.refl).trans
      (sixteenTensorEquiv _))

/-- **The periodicity theorem, `p ↦ p + 8`** [DSS92, I.2.4.1, p. 80]:
`ℝ_{p+8,q} ≅ ℝ_{p,q} ⊗ ℝ(16) ≅ ℝ_{p,q}(16)`. -/
def sigPeriodicityEquivLeft (p q : ℕ) :
    SigCliffordAlgebra (8 + p) q ≃ₐ[ℝ]
      Matrix SixteenIndex SixteenIndex (SigCliffordAlgebra p q) :=
  ((sigCliffordCongr rfl (zero_add q)).symm.trans
    (sigTensorEquivOfSqOne 8 0 p q (by decide) (by rw [Nat.choose_two_right]; norm_num))).trans
    ((Algebra.TensorProduct.congr sigEightZeroMatrixEquiv AlgEquiv.refl).trans
      (sixteenTensorEquiv _))

/-! ### Low-dimensional cases -/

/-- **`ℝ_{0,2} ≅ ℍ`** [DSS92, I.2.2.2 (3), p. 79]. -/
def sigZeroTwoQuaternionEquiv : SigCliffordAlgebra 0 2 ≃ₐ[ℝ] Quaternion ℝ :=
  (sigZeroEquivEuclidean 2).trans cliffordQuaternionEquiv

/-- `ℝ^{0,1} ≅ (ℝ, −x²)`. -/
def sigZeroOneIsometryEquiv :
    (sigQuadraticForm 0 1).IsometryEquiv CliffordAlgebraComplex.Q where
  toLinearEquiv := LinearEquiv.uniqueProd.trans (LinearEquiv.funUnique (Fin 1) ℝ ℝ)
  map_app' v := by
    obtain ⟨x, y⟩ := v
    change CliffordAlgebraComplex.Q (y 0) = sigQuadraticForm 0 1 (x, y)
    simp [sigQuadraticForm_apply]

/-- **`ℝ_{0,1} ≅ ℂ`** [DSS92, I.2.2.1, p. 78]. -/
def sigZeroOneComplexEquiv : SigCliffordAlgebra 0 1 ≃ₐ[ℝ] ℂ :=
  (equivOfIsometry sigZeroOneIsometryEquiv).trans CliffordAlgebraComplex.equiv

end CliffordAnalysis
