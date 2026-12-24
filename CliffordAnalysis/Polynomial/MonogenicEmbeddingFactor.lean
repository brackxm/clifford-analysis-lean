/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.SeparatelyMonogenic
public import ClassicalAnalysis.SphericalHarmonics.EmbeddingFactorRelations
public import ClassicalAnalysis.Sphere.PolySphere

/-!
# The branching of spherical monogenics: [BDeSL12, Theorem 1, p. 305]

For `m = n + 1`, the distinguished last coordinate `x_m = X (Fin.last n)` and its generator
`e_m = e_{Fin.last n}`, Theorem 1 of [BDeSL12] (after [DSS92, Theorem 2.2.3, p. 315]) decomposes the
`Cl_m`-valued spherical monogenics of degree `k` on `ℝ^m` as

`M_k(ℝ^m, Cl_m) = ⨁_{j=0}^k X^{(k−j)}_{m,j} M_j(ℝ^{m−1}, Cl_m)`,

`X^{(s)}_{m,j} = F^{(s)}_{m,j} + (j + 1)/(m + 2j − 1) F^{(s−1)}_{m,j+1} x̲ e_m` ((4)–(5)),
`x̲ = x₁e₁ + ⋯ + x_{m−1}e_{m−1}`, `F^{(s)}_{m,j}` the embedding factors of the spherical harmonics
(`harmonicEmbeddingFactor ℝ n j s`, `ClassicalAnalysis/SphericalHarmonics/EmbeddingFactor.lean`),
`F^{(−1)} = 0`.  This file proves, for `m ≥ 3` (`2 ≤ n`):

* `lowerMonogenicSubmodule n j`: `M_j(ℝ^{m−1}, Cl_m)`, the `Cl_m`-valued polynomials on `ℝ^m`
  homogeneous of degree `j`, monogenic and killed by `∂_{x_m}`;
* `monogenicEmbeddingFactor n j s` (`X^{(s)}_{m,j}`) and its operator `monogenicEmbeddingMap n j s`
  (left multiplication);
* **membership** (`monogenicEmbeddingFactor_mul_mem`): `X^{(k−j)}_{m,j} Q ∈ M_k(ℝ^m, Cl_m)` for
  `Q ∈ M_j(ℝ^{m−1}, Cl_m)`, from `polynomialDirac_monogenicEmbeddingFactor_mul`;
* **the Appell property** (`polynomialPartialDerivative_last_monogenicEmbeddingFactor`,
  `polynomialPartialDerivative_last_monogenicEmbeddingFactor_mul_of_lt`):
  `∂_{x_m} X^{(s+1)}_{m,j} = (s + 1 + j) X^{(s)}_{m,j}`, so
  `∂_{x_m}(X^{(k−j)}_{m,j} Q) = k X^{(k−1−j)}_{m,j} Q`;
* **directness** (`eq_zero_of_sum_monogenicEmbeddingFactor_mul_eq_zero`,
  `iSupIndep_map_monogenicEmbeddingMap`) and **spanning**
  (`exists_eq_sum_monogenicEmbeddingFactor_mul`, `iSup_map_monogenicEmbeddingMap`), packaged as the
  linear isomorphism `monogenicBranchingEquiv : ∏_{j ≤ k} M_j(ℝ^{m−1}, Cl_m) ≃ M_k(ℝ^m, Cl_m)`,
  `(Q_j) ↦ ∑_j X^{(k−j)}_{m,j} Q_j`.

The orthogonality of the summands in `L²(B_m)` is `Ball/MonogenicBranchingOrthogonality.lean`.

## Proofs

Monogenicity is a direct computation, not the source's appeal to [DSS92]: for a scalar `p` with
`∂ᵢ p = xᵢ g` (`i < m`), `∂(p P) = g x̲ P + (∂_m p) e_m P + p ∂P`
(`polynomialDirac_ofMvPolynomial_mul`); with `x̲² = −|x̲|²`, `e_m x̲ e_m = x̲` and
`∂(x̲ e_m Q) = −(m − 1 + 2j) e_m Q` (`polynomialDirac_lowerPositionLast_mul`), `∂(X^{(s+1)}_{m,j} Q)`
is a combination of `x̲ Q` and `e_m Q` whose two scalar coefficients vanish by
`harmonicEmbeddingFactor_dirac_relations` (Gegenbauer coefficient identities).  Directness and
spanning follow from the Appell property by induction on `k`, with no dimension count: `∂_{x_m}` maps
`M_k(ℝ^m, Cl_m)` to `M_{k−1}(ℝ^m, Cl_m)` and its kernel there is `M_k(ℝ^{m−1}, Cl_m)`.

## Conventions and deviations

`M_j(ℝ^{m−1}, Cl_m)` is read inside `CliffordPolynomial (n + 1)`: "independent of `x_m`" is
`∂_{x_m} P = 0` (equivalent over `ℝ`), and on such `P` the Dirac operator of `ℝ^m` is `∂̲`.  The
theorem is stated for `m ≥ 3`; membership and the Appell property only need `m − 2 + 2j > 0`, which
fails exactly for `m = 2`, `j = 0`, where the normalization `(0)_s` of `F^{(s)}_{2,0}` vanishes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis Finset MvPolynomial CliffordPolynomial

variable {n : ℕ}

/-! ### The vector variable `x̲` of the first `m − 1` coordinates -/

/-- **`x̲ = x₁e₁ + ⋯ + x_{m−1}e_{m−1}`**, the vector variable of the first `m − 1 = n` coordinates of
`ℝ^m`, `m = n + 1` ([BDeSL12, (5), p. 305]). -/
def lowerPosition (n : ℕ) : CliffordPolynomial (n + 1) :=
  ∑ i : Fin n, ofClifford (euclideanCliffordGenerator (Fin.castSucc i)) * coordinate (Fin.castSucc i)

/-- **`x̲ e_m`**, `e_m` the generator of the last coordinate ([BDeSL12, (5), p. 305]). -/
def lowerPositionLast (n : ℕ) : CliffordPolynomial (n + 1) :=
  lowerPosition n * ofClifford (euclideanCliffordGenerator (Fin.last n))

/-- Multiplication by a coordinate is multiplication by the scalar polynomial `xᵢ`. -/
theorem polynomialCoordinateMultiplication_eq_mul {m : ℕ} (i : Fin m) (f : CliffordPolynomial m) :
    polynomialCoordinateMultiplication i f = coordinate i * f := by
  induction f using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, hx, hy, mul_add]
  | tmul a p =>
      change polynomialCoordinateMultiplication i (tmul a p) =
        ((1 : EuclideanCliffordAlgebra m) ⊗ₜ[ℝ] X i) * (a ⊗ₜ[ℝ] p)
      rw [polynomialCoordinateMultiplication_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- `ofMvPolynomial` as an algebra map. -/
private theorem ofMvPolynomial_eq {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    ofMvPolynomial p =
      (Algebra.TensorProduct.includeRight : MvPolynomial (Fin m) ℝ →ₐ[ℝ] CliffordPolynomial m) p :=
  rfl

@[simp]
theorem ofMvPolynomial_mul {m : ℕ} (p q : MvPolynomial (Fin m) ℝ) :
    ofMvPolynomial (p * q) = ofMvPolynomial p * ofMvPolynomial q := by
  simp only [ofMvPolynomial_eq, map_mul]

@[simp]
theorem ofMvPolynomial_add {m : ℕ} (p q : MvPolynomial (Fin m) ℝ) :
    ofMvPolynomial (p + q) = ofMvPolynomial p + ofMvPolynomial q := by
  simp only [ofMvPolynomial_eq, map_add]

@[simp]
theorem ofMvPolynomial_neg {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    ofMvPolynomial (-p) = -ofMvPolynomial p := by
  simp only [ofMvPolynomial_eq, map_neg]

@[simp]
theorem ofMvPolynomial_sub {m : ℕ} (p q : MvPolynomial (Fin m) ℝ) :
    ofMvPolynomial (p - q) = ofMvPolynomial p - ofMvPolynomial q := by
  simp only [ofMvPolynomial_eq, map_sub]

@[simp]
theorem ofMvPolynomial_one {m : ℕ} : ofMvPolynomial (1 : MvPolynomial (Fin m) ℝ) = 1 := by
  simp only [ofMvPolynomial_eq, map_one]

private theorem ofMvPolynomial_C_mul {m : ℕ} (r : ℝ) (p : MvPolynomial (Fin m) ℝ) :
    ofMvPolynomial (C r * p) = r • ofMvPolynomial p := by
  rw [ofMvPolynomial_eq, map_mul, ← algebraMap_eq, AlgHom.commutes]
  exact (Algebra.smul_def r _).symm

/-- `x_S f = x̲ f` for the first block `S = {1, …, m − 1}`. -/
theorem blockPosition_firstBlock_eq_mul (f : CliffordPolynomial (n + 1)) :
    blockPosition (firstBlock n 1) f = lowerPosition n * f := by
  rw [blockPosition_apply, lowerPosition, sum_mul, firstBlock, sum_map]
  refine sum_congr rfl fun i _ => ?_
  rw [polynomialCoordinateMultiplication_eq_mul, smul_eq_ofClifford_mul, mul_assoc]
  rfl

/-- `∂_S f = ∑_{i ∈ S} eᵢ ∂ᵢ f` as products. -/
private theorem blockDirac_eq_sum_mul {m : ℕ} (S : Finset (Fin m)) (f : CliffordPolynomial m) :
    blockDirac S f = ∑ i ∈ S, ofClifford (euclideanCliffordGenerator i) *
      polynomialPartialDerivative i f := by
  rw [blockDirac_apply]
  exact sum_congr rfl fun i _ => smul_eq_ofClifford_mul _ _

/-- The second block of `ℝ^{n+1} = ℝ^n × ℝ` is the last coordinate. -/
theorem secondBlock_one : secondBlock n 1 = {Fin.last n} := by
  ext i
  simp only [secondBlock, mem_map, mem_univ, true_and, Fin.natAddEmb_apply, mem_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    ext
    simp [Fin.val_natAdd, Fin.val_last, Fin.fin_one_eq_zero a]
  · rintro rfl
    exact ⟨0, by ext; simp⟩

private theorem firstBlock_disjoint_secondBlock_one : Disjoint (firstBlock n 1) (secondBlock n 1) :=
  twoBlocks_disjoint n 1 0 1 (by decide)

private theorem firstBlock_union_secondBlock_one :
    firstBlock n 1 ∪ secondBlock n 1 = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  refine Fin.addCases (fun i => Or.inl (castAdd_mem_firstBlock i))
    (fun j => Or.inr (natAdd_mem_secondBlock j)) i

private theorem card_firstBlock_one : (firstBlock n 1).card = n := by
  simp [firstBlock]

/-- `∂_T f = e_m ∂_m f` for the second block `T = {m}`. -/
private theorem blockDirac_secondBlock_one (f : CliffordPolynomial (n + 1)) :
    blockDirac (secondBlock n 1) f =
      euclideanCliffordGenerator (Fin.last n) • polynomialPartialDerivative (Fin.last n) f := by
  rw [blockDirac_apply, secondBlock_one, sum_singleton]

/-- `E_T f = x_m ∂_m f` for the second block `T = {m}`. -/
private theorem blockEuler_secondBlock_one (f : CliffordPolynomial (n + 1)) :
    blockEuler (secondBlock n 1) f =
      polynomialCoordinateMultiplication (Fin.last n) (polynomialPartialDerivative (Fin.last n) f) := by
  rw [blockEuler_apply, secondBlock_one, sum_singleton]

/-! ### The Clifford relations -/

private theorem neg_mul' {m : ℕ} (a b : CliffordPolynomial m) : -a * b = -(a * b) := neg_mul a b

/-- `a(−b) = −(ab)` for Clifford polynomials (`rw [mul_neg]` does not see the instances). -/
theorem cliffordPolynomial_mul_neg {m : ℕ} (a b : CliffordPolynomial m) : a * -b = -(a * b) :=
  mul_neg a b

private theorem gen_mul_self {m : ℕ} (i : Fin m) :
    ofClifford (euclideanCliffordGenerator i) * ofClifford (euclideanCliffordGenerator i) =
      (-1 : CliffordPolynomial m) := by
  rw [ofClifford_mul_ofClifford, euclideanCliffordGenerator_sq]
  change (-1 : EuclideanCliffordAlgebra m) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin m) ℝ) = _
  rw [TensorProduct.neg_tmul, Algebra.TensorProduct.one_def]

private theorem gen_mul_gen_of_ne {m : ℕ} {i j : Fin m} (h : i ≠ j) :
    ofClifford (euclideanCliffordGenerator i) * ofClifford (euclideanCliffordGenerator j) =
      -(ofClifford (euclideanCliffordGenerator j) * ofClifford (euclideanCliffordGenerator i) :
        CliffordPolynomial m) := by
  rw [ofClifford_mul_ofClifford, ofClifford_mul_ofClifford,
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute h)]
  change (-_ : EuclideanCliffordAlgebra m) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin m) ℝ) = _
  rw [TensorProduct.neg_tmul]
  rfl

/-- `e_m x̲ = −x̲ e_m`. -/
private theorem gen_last_mul_lowerPosition :
    ofClifford (euclideanCliffordGenerator (Fin.last n)) * lowerPosition n =
      -(lowerPosition n * ofClifford (euclideanCliffordGenerator (Fin.last n))) := by
  rw [lowerPosition, mul_sum, sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, gen_mul_gen_of_ne (Fin.castSucc_lt_last i).ne', neg_mul', mul_assoc, mul_assoc]
  congr 2
  exact ((commute_ofMvPolynomial _ _).eq).symm

/-- **`x̲² = −|x̲|²`**. -/
theorem lowerPosition_mul_self :
    lowerPosition n * lowerPosition n = -ofMvPolynomial (lowerRadiusSq n) := by
  have h := blockPosition_blockPosition_self (firstBlock n 1) (1 : CliffordPolynomial (n + 1))
  rw [blockPosition_firstBlock_eq_mul, blockPosition_firstBlock_eq_mul, mul_one] at h
  rw [h, lowerRadiusSq, firstBlock, sum_map, ofMvPolynomial_eq, map_sum]
  simp only [polynomialCoordinateMultiplication_eq_mul, mul_one]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [pow_two, map_mul]
  rfl

/-- `e_m (x̲ e_m) = x̲`. -/
private theorem gen_last_mul_lowerPositionLast :
    ofClifford (euclideanCliffordGenerator (Fin.last n)) * lowerPositionLast n = lowerPosition n := by
  rw [lowerPositionLast, ← mul_assoc, gen_last_mul_lowerPosition, neg_mul', mul_assoc, gen_mul_self,
    cliffordPolynomial_mul_neg, mul_one, neg_neg]

/-- `x̲ (x̲ e_m) = −|x̲|² e_m`. -/
private theorem lowerPosition_mul_lowerPositionLast :
    lowerPosition n * lowerPositionLast n =
      -(ofMvPolynomial (lowerRadiusSq n) * ofClifford (euclideanCliffordGenerator (Fin.last n))) := by
  rw [lowerPositionLast, ← mul_assoc, lowerPosition_mul_self, neg_mul']

/-! ### The Dirac operator on a scalar multiple -/

/-- **Leibniz rule for a scalar factor**: if `∂ᵢ p = xᵢ g` for all `i ≠ m`, then
`∂(p P) = g x̲ P + (∂_m p) e_m P + p ∂P`. -/
theorem polynomialDirac_ofMvPolynomial_mul {p g : MvPolynomial (Fin (n + 1)) ℝ}
    (hg : ∀ i, i ≠ Fin.last n → pderiv i p = X i * g) (P : CliffordPolynomial (n + 1)) :
    polynomialDirac (ofMvPolynomial p * P) =
      ofMvPolynomial g * (lowerPosition n * P) +
        ofMvPolynomial (pderiv (Fin.last n) p) *
          (ofClifford (euclideanCliffordGenerator (Fin.last n)) * P) +
        ofMvPolynomial p * polynomialDirac P := by
  have hD : ∀ Q : CliffordPolynomial (n + 1), polynomialDirac Q =
      ∑ i, ofClifford (euclideanCliffordGenerator i) * polynomialPartialDerivative i Q := by
    intro Q
    rw [← blockDirac_univ, blockDirac_eq_sum_mul]
  rw [hD, hD]
  simp only [polynomialPartialDerivative_mul, polynomialPartialDerivative_ofMvPolynomial, mul_add,
    sum_add_distrib]
  rw [mul_sum, Fin.sum_univ_castSucc, lowerPosition, sum_mul, mul_sum]
  congr 1
  · congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [hg _ (Fin.castSucc_lt_last i).ne, ofMvPolynomial_mul, ← mul_assoc, ← mul_assoc,
        ← mul_assoc, (commute_ofMvPolynomial g _).eq]
      rfl
    · rw [← mul_assoc, ← mul_assoc, (commute_ofMvPolynomial _ _).eq]
  · refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, (commute_ofMvPolynomial _ _).eq]

/-! ### The spaces `M_j(ℝ^{m−1}, Cl_m)` -/

/-- **`M_j(ℝ^{m−1}, Cl_m)`** ([BDeSL12, p. 305]): the `Cl_m`-valued polynomials on `ℝ^m`, `m = n + 1`,
homogeneous of degree `j`, independent of the last coordinate `x_m` (`∂_m P = 0`) and monogenic;
on them `∂ = ∂̲ = ∑_{i<m} eᵢ∂ᵢ`, so they are the `Cl_m`-valued spherical monogenics of degree `j` in
`x̲ ∈ ℝ^{m−1}`. -/
def lowerMonogenicSubmodule (n j : ℕ) : Submodule ℝ (CliffordPolynomial (n + 1)) :=
  homogeneousMonogenicSubmodule (n + 1) j ⊓
    LinearMap.ker ((polynomialPartialDerivative (Fin.last n)).restrictScalars ℝ)

theorem mem_lowerMonogenicSubmodule {j : ℕ} {Q : CliffordPolynomial (n + 1)} :
    Q ∈ lowerMonogenicSubmodule n j ↔
      Q ∈ homogeneousCliffordSubmodule (n + 1) j ∧ polynomialDirac Q = 0 ∧
        polynomialPartialDerivative (Fin.last n) Q = 0 := by
  simp [lowerMonogenicSubmodule, PolynomialMonogenic, and_assoc]

/-- `∂_S (e_m f) = −e_m ∂_S f` for the first block. -/
private theorem blockDirac_firstBlock_gen_last_smul (f : CliffordPolynomial (n + 1)) :
    blockDirac (firstBlock n 1) (euclideanCliffordGenerator (Fin.last n) • f) =
      -(euclideanCliffordGenerator (Fin.last n) • blockDirac (firstBlock n 1) f) := by
  rw [blockDirac_apply, blockDirac_apply, smul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨i, -, rfl⟩ := mem_map.mp hi
  have hne : Fin.castAddEmb 1 i ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
  rw [LinearMap.map_smul, smul_smul, smul_smul,
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute hne)]
  exact neg_smul _ _

/-- **`∂(x̲ e_m Q) = −(m − 1 + 2j) e_m Q`** for `Q ∈ M_j(ℝ^{m−1}, Cl_m)`. -/
theorem polynomialDirac_lowerPositionLast_mul {j : ℕ} {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ lowerMonogenicSubmodule n j) :
    polynomialDirac (lowerPositionLast n * Q) =
      -(((n : ℝ) + 2 * j) • (ofClifford (euclideanCliffordGenerator (Fin.last n)) * Q)) := by
  obtain ⟨hQh, hQD, hQm⟩ := mem_lowerMonogenicSubmodule.mp hQ
  have hd := firstBlock_disjoint_secondBlock_one (n := n)
  have hc := firstBlock_union_secondBlock_one (n := n)
  set g := euclideanCliffordGenerator (Fin.last n) • Q with hg
  have hY : lowerPositionLast n * Q = blockPosition (firstBlock n 1) g := by
    rw [blockPosition_firstBlock_eq_mul, hg, smul_eq_ofClifford_mul, lowerPositionLast, mul_assoc]
  have hDT : blockDirac (secondBlock n 1) Q = 0 := by
    rw [blockDirac_secondBlock_one, hQm, smul_zero]
  have hDS : blockDirac (firstBlock n 1) Q = 0 := by
    have h := polynomialDirac_eq_blockDirac_add hd hc Q
    rw [hQD, hDT, add_zero] at h
    exact h.symm
  have hDSg : blockDirac (firstBlock n 1) g = 0 := by
    rw [hg, blockDirac_firstBlock_gen_last_smul, hDS, smul_zero, neg_zero]
  have hDTg : blockDirac (secondBlock n 1) g = 0 := by
    rw [blockDirac_secondBlock_one, hg, LinearMap.map_smul, hQm, smul_zero, smul_zero]
  have hET : blockEuler (secondBlock n 1) Q = 0 := by
    rw [blockEuler_secondBlock_one, hQm, map_zero]
  have hES : blockEuler (firstBlock n 1) Q = (j : ℝ) • Q := by
    have h := polynomialEuler_eq_blockEuler_add hd hc Q
    rw [polynomialEuler_eq_nsmul_of_mem_homogeneous hQh, hET, add_zero] at h
    rw [← h, Nat.cast_smul_eq_nsmul]
  have hESg : blockEuler (firstBlock n 1) g = (j : ℝ) • g := by
    rw [hg, blockEuler_clifford_smul, hES, smul_comm]
  rw [hY, polynomialDirac_eq_blockDirac_add hd hc, blockDirac_blockPosition_self,
    blockDirac_blockPosition_of_disjoint hd.symm, hDSg, hDTg, hESg, card_firstBlock_one, map_zero,
    hg, smul_eq_ofClifford_mul]
  module

/-! ### The embedding factors `X^{(s)}_{m,j}` -/

/-- The coefficient `(j + 1)/(m + 2j − 1) = (j + 1)/(n + 2j)` of [BDeSL12, (5), p. 305], `m = n + 1`. -/
def monogenicEmbeddingCoeff (n j : ℕ) : ℝ := ((j : ℝ) + 1) / (n + 2 * j)

/-- **The embedding factor** `X^{(s)}_{m,j} = F^{(s)}_{m,j} + (j + 1)/(m + 2j − 1) F^{(s−1)}_{m,j+1} x̲ e_m`
([BDeSL12, (5), p. 305]), `m = n + 1`, `F^{(s)}_{m,j}` = `harmonicEmbeddingFactor ℝ n j s`,
`F^{(−1)} = 0` (so `X^{(0)}_{m,j} = F^{(0)}_{m,j} = 1`). -/
def monogenicEmbeddingFactor (n j : ℕ) : ℕ → CliffordPolynomial (n + 1)
  | 0 => 1
  | s + 1 => ofMvPolynomial (harmonicEmbeddingFactor ℝ n j (s + 1)) +
      monogenicEmbeddingCoeff n j •
        (ofMvPolynomial (harmonicEmbeddingFactor ℝ n (j + 1) s) * lowerPositionLast n)

@[simp]
theorem monogenicEmbeddingFactor_zero (j : ℕ) : monogenicEmbeddingFactor n j 0 = 1 := rfl

theorem monogenicEmbeddingFactor_succ (j s : ℕ) :
    monogenicEmbeddingFactor n j (s + 1) =
      ofMvPolynomial (harmonicEmbeddingFactor ℝ n j (s + 1)) +
        monogenicEmbeddingCoeff n j •
          (ofMvPolynomial (harmonicEmbeddingFactor ℝ n (j + 1) s) * lowerPositionLast n) := rfl

/-- **The embedding factor as an operator**: `Q ↦ X^{(s)}_{m,j} Q`, left multiplication. -/
def monogenicEmbeddingMap (n j s : ℕ) : CliffordPolynomial (n + 1) →ₗ[ℝ] CliffordPolynomial (n + 1) :=
  LinearMap.mulLeft ℝ (monogenicEmbeddingFactor n j s)

@[simp]
theorem monogenicEmbeddingMap_apply (j s : ℕ) (Q : CliffordPolynomial (n + 1)) :
    monogenicEmbeddingMap n j s Q = monogenicEmbeddingFactor n j s * Q := rfl

/-- **The summands are monogenic** ([BDeSL12, Theorem 1, p. 305]): for `m − 2 + 2j > 0` and
`Q ∈ M_j(ℝ^{m−1}, Cl_m)`, `∂(X^{(s)}_{m,j} Q) = 0`. -/
theorem polynomialDirac_monogenicEmbeddingFactor_mul {j : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j)
    (s : ℕ) {Q : CliffordPolynomial (n + 1)} (hQ : Q ∈ lowerMonogenicSubmodule n j) :
    polynomialDirac (monogenicEmbeddingFactor n j s * Q) = 0 := by
  obtain ⟨-, hQD, -⟩ := mem_lowerMonogenicSubmodule.mp hQ
  rcases s with _ | s
  · rw [monogenicEmbeddingFactor_zero, one_mul, hQD]
  obtain ⟨gF, gG, hF, hG, h1, h2⟩ := harmonicEmbeddingFactor_dirac_relations h s
  set c := monogenicEmbeddingCoeff n j with hcdef
  have hc : ((j : ℝ) + 1) / (n + 2 * j) = c := rfl
  rw [hc] at h1 h2
  set F := harmonicEmbeddingFactor ℝ n j (s + 1)
  set G := harmonicEmbeddingFactor ℝ n (j + 1) s
  have hgF : gF = -(C c * pderiv (Fin.last n) G) := eq_neg_of_add_eq_zero_left h1
  have hdF : pderiv (Fin.last n) F = C c * (lowerRadiusSq n * gG) + C (c * (n + 2 * j)) * G := by
    rw [← sub_eq_zero, ← h2]; ring
  have hsplit : monogenicEmbeddingFactor n j (s + 1) * Q =
      ofMvPolynomial F * Q + c • (ofMvPolynomial G * (lowerPositionLast n * Q)) := by
    rw [monogenicEmbeddingFactor_succ, add_mul, smul_mul_assoc, mul_assoc]
  have hA : lowerPosition n * (lowerPositionLast n * Q) =
      -(ofMvPolynomial (lowerRadiusSq n) * (ofClifford (euclideanCliffordGenerator (Fin.last n)) * Q)) := by
    rw [← mul_assoc, lowerPosition_mul_lowerPositionLast, neg_mul', mul_assoc]
  have hB : ofClifford (euclideanCliffordGenerator (Fin.last n)) * (lowerPositionLast n * Q) =
      lowerPosition n * Q := by
    rw [← mul_assoc, gen_last_mul_lowerPositionLast]
  rw [hsplit, ← polynomialDiracLinearMap_apply, map_add, map_smul, polynomialDiracLinearMap_apply,
    polynomialDiracLinearMap_apply, polynomialDirac_ofMvPolynomial_mul hF,
    polynomialDirac_ofMvPolynomial_mul hG, hQD, polynomialDirac_lowerPositionLast_mul hQ, hA, hB,
    hgF, hdF]
  have e1 : ofMvPolynomial gG *
      -(ofMvPolynomial (lowerRadiusSq n) * (ofClifford (euclideanCliffordGenerator (Fin.last n)) * Q)) =
      -(ofMvPolynomial (lowerRadiusSq n * gG) *
        (ofClifford (euclideanCliffordGenerator (Fin.last n)) * Q)) := by
    rw [cliffordPolynomial_mul_neg, ← mul_assoc, ← ofMvPolynomial_mul, mul_comm]
  have e2 : ofMvPolynomial G *
      -(((n : ℝ) + 2 * j) • (ofClifford (euclideanCliffordGenerator (Fin.last n)) * Q)) =
      -(((n : ℝ) + 2 * j) • (ofMvPolynomial G *
        (ofClifford (euclideanCliffordGenerator (Fin.last n)) * Q))) := by
    rw [cliffordPolynomial_mul_neg, mul_smul_comm]
  rw [e1, e2, ofMvPolynomial_neg, ofMvPolynomial_add, ofMvPolynomial_C_mul, ofMvPolynomial_C_mul,
    ofMvPolynomial_C_mul]
  simp only [add_mul, neg_mul', smul_mul_assoc, mul_zero]
  module

/-! ### Homogeneity and the Appell property -/

private theorem lowerPositionLast_mem_homogeneous :
    lowerPositionLast n ∈ homogeneousCliffordSubmodule (n + 1) 1 := by
  have h1 : lowerPosition n ∈ homogeneousCliffordSubmodule (n + 1) (0 + 1) := by
    rw [lowerPosition]
    exact Submodule.sum_mem _ fun i _ => mul_mem_homogeneousCliffordSubmodule
      (ofClifford_mem_degree_zero (euclideanCliffordGenerator (Fin.castSucc i)))
      (coordinate_mem_degree_one (Fin.castSucc i))
  have h2 := mul_mem_homogeneousCliffordSubmodule h1
    (ofClifford_mem_degree_zero (euclideanCliffordGenerator (Fin.last n)))
  rw [lowerPositionLast]
  simpa only [zero_add, add_zero] using h2

/-- `X^{(s)}_{m,j}` is homogeneous of degree `s`. -/
theorem monogenicEmbeddingFactor_mem_homogeneous (j s : ℕ) :
    monogenicEmbeddingFactor n j s ∈ homogeneousCliffordSubmodule (n + 1) s := by
  rcases s with _ | s
  · exact ofClifford_mem_degree_zero (n := n + 1) 1
  · refine Submodule.add_mem _ (ofMvPolynomial_mem_homogeneous
      (isHomogeneous_harmonicEmbeddingFactor n j (s + 1))) ?_
    exact (homogeneousCliffordSubmodule (n + 1) (s + 1)).smul_of_tower_mem _
      (mul_mem_homogeneousCliffordSubmodule (ofMvPolynomial_mem_homogeneous
        (isHomogeneous_harmonicEmbeddingFactor n (j + 1) s)) lowerPositionLast_mem_homogeneous)

/-- `x̲ e_m` does not depend on `x_m`. -/
private theorem polynomialPartialDerivative_last_lowerPositionLast :
    polynomialPartialDerivative (Fin.last n) (lowerPositionLast n) = 0 := by
  simp only [lowerPositionLast, lowerPosition, polynomialPartialDerivative_mul, map_sum,
    polynomialPartialDerivative_ofClifford, zero_mul, mul_zero, add_zero, zero_add, sum_mul]
  refine sum_eq_zero fun i _ => ?_
  rw [polynomialPartialDerivative_coordinate_of_ne (Fin.castSucc_lt_last i).ne, mul_zero, zero_mul]

/-- **The Appell property of the embedding factors**: `∂_{x_m} X^{(s+1)}_{m,j} = (s + 1 + j) X^{(s)}_{m,j}`,
for `m − 2 + 2j > 0`. -/
theorem polynomialPartialDerivative_last_monogenicEmbeddingFactor {j : ℕ}
    (h : 0 < (n : ℝ) - 1 + 2 * j) (s : ℕ) :
    polynomialPartialDerivative (Fin.last n) (monogenicEmbeddingFactor n j (s + 1)) =
      ((s + 1 + j : ℕ) : ℝ) • monogenicEmbeddingFactor n j s := by
  have h' : 0 < (n : ℝ) - 1 + 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hcast : ∀ (r : ℕ) (p : MvPolynomial (Fin (n + 1)) ℝ),
      ofMvPolynomial ((r : MvPolynomial (Fin (n + 1)) ℝ) * p) = (r : ℝ) • ofMvPolynomial p := by
    intro r p
    rw [← map_natCast (C : ℝ →+* MvPolynomial (Fin (n + 1)) ℝ), ofMvPolynomial_C_mul]
  rw [monogenicEmbeddingFactor_succ, map_add, LinearMap.map_smul_of_tower,
    polynomialPartialDerivative_mul, polynomialPartialDerivative_last_lowerPositionLast, mul_zero,
    add_zero, polynomialPartialDerivative_ofMvPolynomial, polynomialPartialDerivative_ofMvPolynomial,
    pderiv_last_harmonicEmbeddingFactor_succ h s]
  rcases s with _ | s
  · rw [hcast]
    simp only [harmonicEmbeddingFactor_zero, pderiv_one, ofMvPolynomial_zero, zero_mul, smul_zero,
      add_zero, monogenicEmbeddingFactor_zero, ofMvPolynomial_one]
  · rw [pderiv_last_harmonicEmbeddingFactor_succ h' s, monogenicEmbeddingFactor_succ, hcast, hcast,
      smul_add, smul_mul_assoc, smul_comm]
    congr 3
    ring

/-- **The Appell property of the summands**: `∂_{x_m}(X^{(s+1)}_{m,j} Q) = (s + 1 + j) X^{(s)}_{m,j} Q`
for `Q ∈ M_j(ℝ^{m−1}, Cl_m)`. -/
theorem polynomialPartialDerivative_last_monogenicEmbeddingFactor_mul {j : ℕ}
    (h : 0 < (n : ℝ) - 1 + 2 * j) (s : ℕ) {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ lowerMonogenicSubmodule n j) :
    polynomialPartialDerivative (Fin.last n) (monogenicEmbeddingFactor n j (s + 1) * Q) =
      ((s + 1 + j : ℕ) : ℝ) • (monogenicEmbeddingFactor n j s * Q) := by
  obtain ⟨-, -, hQm⟩ := mem_lowerMonogenicSubmodule.mp hQ
  rw [polynomialPartialDerivative_mul, hQm, mul_zero, add_zero,
    polynomialPartialDerivative_last_monogenicEmbeddingFactor h, smul_mul_assoc]

/-- **The Appell property in the paper's indexing** ([BDeSL12, p. 305]): for `j < k`,
`∂_{x_m}(X^{(k−j)}_{m,j} Q) = k X^{(k−1−j)}_{m,j} Q`. -/
theorem polynomialPartialDerivative_last_monogenicEmbeddingFactor_mul_of_lt {j k : ℕ}
    (h : 0 < (n : ℝ) - 1 + 2 * j) (hjk : j < k) {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ lowerMonogenicSubmodule n j) :
    polynomialPartialDerivative (Fin.last n) (monogenicEmbeddingFactor n j (k - j) * Q) =
      (k : ℝ) • (monogenicEmbeddingFactor n j (k - 1 - j) * Q) := by
  obtain ⟨s, rfl⟩ : ∃ s, k = j + s + 1 := ⟨k - j - 1, by omega⟩
  rw [show j + s + 1 - j = s + 1 by omega, show j + s + 1 - 1 - j = s by omega,
    polynomialPartialDerivative_last_monogenicEmbeddingFactor_mul h s hQ]
  congr 2
  ring

/-- **The summands lie in `M_k(ℝ^m, Cl_m)`** ([BDeSL12, Theorem 1, p. 305]): for `m − 2 + 2j > 0`,
`j ≤ k` and `Q ∈ M_j(ℝ^{m−1}, Cl_m)`, `X^{(k−j)}_{m,j} Q ∈ M_k(ℝ^m, Cl_m)`. -/
theorem monogenicEmbeddingFactor_mul_mem {j k : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (hjk : j ≤ k)
    {Q : CliffordPolynomial (n + 1)} (hQ : Q ∈ lowerMonogenicSubmodule n j) :
    monogenicEmbeddingFactor n j (k - j) * Q ∈ homogeneousMonogenicSubmodule (n + 1) k := by
  obtain ⟨hQh, -, -⟩ := mem_lowerMonogenicSubmodule.mp hQ
  rw [mem_homogeneousMonogenicSubmodule]
  refine ⟨?_, polynomialDirac_monogenicEmbeddingFactor_mul h _ hQ⟩
  have hm := mul_mem_homogeneousCliffordSubmodule (monogenicEmbeddingFactor_mem_homogeneous j (k - j))
    hQh
  rwa [Nat.sub_add_cancel hjk] at hm

/-- `∂_{x_m}` maps `M_k(ℝ^m, Cl_m)` to `M_{k−1}(ℝ^m, Cl_m)`. -/
private theorem polynomialPartialDerivative_mem_homogeneousMonogenic {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) (i : Fin (n + 1)) :
    polynomialPartialDerivative i P ∈ homogeneousMonogenicSubmodule (n + 1) (k - 1) := by
  rw [mem_homogeneousMonogenicSubmodule] at hP ⊢
  refine ⟨polynomialPartialDerivative_mem_homogeneous i hP.1, ?_⟩
  have hD : polynomialDirac P = 0 := hP.2
  change polynomialDirac _ = 0
  have hc : polynomialDirac (polynomialPartialDerivative i P) =
      polynomialPartialDerivative i (polynomialDirac P) := by
    rw [polynomialDirac_eq_sum, polynomialDirac_eq_sum, map_sum]
    exact sum_congr rfl fun j _ => by rw [map_smul, polynomialPartialDerivative_comm_apply i j]
  rw [hc, hD, map_zero]

/-! ### Theorem 1: directness and spanning -/

/-- **Directness** ([BDeSL12, Theorem 1, p. 305]): for `m ≥ 3`, if `∑_{j ≤ k} X^{(k−j)}_{m,j} Q_j = 0`
with `Q_j ∈ M_j(ℝ^{m−1}, Cl_m)`, then every `Q_j = 0`.  Proof by the Appell property: `∂_{x_m}`
kills `Q_k` and sends the other summands to `k X^{(k−1−j)}_{m,j} Q_j`. -/
theorem eq_zero_of_sum_monogenicEmbeddingFactor_mul_eq_zero (hn : 2 ≤ n) (k : ℕ)
    (Q : Fin (k + 1) → CliffordPolynomial (n + 1))
    (hQ : ∀ j : Fin (k + 1), Q j ∈ lowerMonogenicSubmodule n j)
    (hsum : ∑ j : Fin (k + 1), monogenicEmbeddingFactor n j (k - j) * Q j = 0) :
    ∀ j, Q j = 0 := by
  induction k with
  | zero =>
      intro j
      rw [Fin.sum_univ_one] at hsum
      simpa [Fin.fin_one_eq_zero j] using hsum
  | succ k ih =>
      rw [Fin.sum_univ_castSucc] at hsum
      simp only [Fin.val_last, Nat.sub_self, monogenicEmbeddingFactor_zero, one_mul,
        Fin.val_castSucc] at hsum
      have hd := congrArg (polynomialPartialDerivative (Fin.last n)) hsum
      rw [map_add, map_sum, map_zero, (mem_lowerMonogenicSubmodule.mp (hQ (Fin.last _))).2.2,
        add_zero] at hd
      have hterm : ∀ j : Fin (k + 1),
          polynomialPartialDerivative (Fin.last n)
              (monogenicEmbeddingFactor n j (k + 1 - j) * Q (Fin.castSucc j)) =
            ((k : ℝ) + 1) • (monogenicEmbeddingFactor n j (k - j) * Q (Fin.castSucc j)) := by
        intro j
        have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.2
        rw [show k + 1 - (j : ℕ) = (k - j) + 1 by omega,
          polynomialPartialDerivative_last_monogenicEmbeddingFactor_mul (sub_one_add_two_mul_pos hn j) _
            (by simpa using hQ (Fin.castSucc j))]
        congr 1
        push_cast [Nat.cast_sub hj]
        ring
      simp_rw [hterm] at hd
      rw [← smul_sum, smul_eq_zero] at hd
      have hlow : ∀ j : Fin (k + 1), Q (Fin.castSucc j) = 0 := by
        refine ih (fun j => Q (Fin.castSucc j)) (fun j => by simpa using hQ (Fin.castSucc j)) ?_
        exact hd.resolve_left (by positivity)
      intro j
      refine Fin.lastCases ?_ (fun j => hlow j) j
      simpa [hlow] using hsum

/-- **Spanning** ([BDeSL12, Theorem 1, p. 305]): for `m ≥ 3`, every `P ∈ M_k(ℝ^m, Cl_m)` is
`∑_{j ≤ k} X^{(k−j)}_{m,j} Q_j` with `Q_j ∈ M_j(ℝ^{m−1}, Cl_m)`.  Proof by induction on `k`
through the Appell property: `∂_{x_m} P ∈ M_{k−1}(ℝ^m, Cl_m)` is decomposed, the decomposition is
integrated termwise, and the remainder is killed by `∂_{x_m}`, so lies in `M_k(ℝ^{m−1}, Cl_m)`. -/
theorem exists_eq_sum_monogenicEmbeddingFactor_mul (hn : 2 ≤ n) (k : ℕ)
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) :
    ∃ Q : Fin (k + 1) → CliffordPolynomial (n + 1),
      (∀ j : Fin (k + 1), Q j ∈ lowerMonogenicSubmodule n j) ∧
        P = ∑ j : Fin (k + 1), monogenicEmbeddingFactor n j (k - j) * Q j := by
  induction k generalizing P with
  | zero =>
      refine ⟨fun _ => P, fun j => ?_, by simp⟩
      rw [Fin.fin_one_eq_zero j]
      rw [mem_homogeneousMonogenicSubmodule] at hP
      exact mem_lowerMonogenicSubmodule.mpr ⟨hP.1, hP.2,
        polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero _ hP.1⟩
  | succ k ih =>
      have hP' := polynomialPartialDerivative_mem_homogeneousMonogenic hP (Fin.last n)
      rw [Nat.add_sub_cancel] at hP'
      obtain ⟨Q', hQ', hsum'⟩ := ih hP'
      set q : Fin (k + 1) → CliffordPolynomial (n + 1) := fun j => ((k : ℝ) + 1)⁻¹ • Q' j with hqdef
      have hq : ∀ j : Fin (k + 1), q j ∈ lowerMonogenicSubmodule n j :=
        fun j => Submodule.smul_mem _ _ (hQ' j)
      set R := P - ∑ j : Fin (k + 1), monogenicEmbeddingFactor n j (k + 1 - j) * q j with hRdef
      have hR : R ∈ lowerMonogenicSubmodule n (k + 1) := by
        have hRM : R ∈ homogeneousMonogenicSubmodule (n + 1) (k + 1) :=
          sub_mem hP (Submodule.sum_mem _ fun j _ => monogenicEmbeddingFactor_mul_mem
            (sub_one_add_two_mul_pos hn j) (by omega) (hq j))
        rw [mem_homogeneousMonogenicSubmodule] at hRM
        refine mem_lowerMonogenicSubmodule.mpr ⟨hRM.1, hRM.2, ?_⟩
        rw [hRdef, map_sub, map_sum, hsum', sub_eq_zero]
        refine sum_congr rfl fun j _ => ?_
        have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.2
        rw [show k + 1 - (j : ℕ) = (k - j) + 1 by omega,
          polynomialPartialDerivative_last_monogenicEmbeddingFactor_mul (sub_one_add_two_mul_pos hn j) _ (hq j),
          hqdef, mul_smul_comm, smul_smul, show ((k - j + 1 + j : ℕ) : ℝ) = (k : ℝ) + 1 by
            push_cast [Nat.cast_sub hj]; ring, mul_inv_cancel₀ (by positivity), one_smul]
      refine ⟨Fin.snoc (α := fun _ => CliffordPolynomial (n + 1)) q R, fun (j : Fin (k + 2)) => ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · simpa using hR
        · simpa using hq j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, Nat.sub_self,
          monogenicEmbeddingFactor_zero, one_mul, hRdef]
        abel

/-! ### Theorem 1 as a linear isomorphism -/

/-- **The branching map** `(Q_j)_{j ≤ k} ↦ ∑_{j ≤ k} X^{(k−j)}_{m,j} Q_j` from
`∏_{j ≤ k} M_j(ℝ^{m−1}, Cl_m)` to the `Cl_m`-valued polynomials. -/
def monogenicBranchingMap (n k : ℕ) :
    (Π j : Fin (k + 1), lowerMonogenicSubmodule n j) →ₗ[ℝ] CliffordPolynomial (n + 1) :=
  ∑ j : Fin (k + 1), (monogenicEmbeddingMap n j (k - j)).comp
    ((lowerMonogenicSubmodule n j).subtype.comp (LinearMap.proj j))

private theorem monogenicBranchingMap_apply (k : ℕ) (Q : Π j : Fin (k + 1), lowerMonogenicSubmodule n j) :
    monogenicBranchingMap n k Q =
      ∑ j : Fin (k + 1), monogenicEmbeddingFactor n j (k - j) * (Q j : CliffordPolynomial (n + 1)) := by
  simp [monogenicBranchingMap]

/-- The branching map is injective (directness). -/
theorem monogenicBranchingMap_injective (hn : 2 ≤ n) (k : ℕ) :
    Function.Injective (monogenicBranchingMap n k) := by
  intro Q₁ Q₂ h
  rw [monogenicBranchingMap_apply, monogenicBranchingMap_apply, ← sub_eq_zero, ← sum_sub_distrib]
    at h
  simp_rw [← mul_sub] at h
  funext j
  exact Subtype.ext (sub_eq_zero.mp (eq_zero_of_sum_monogenicEmbeddingFactor_mul_eq_zero hn k
    (fun j => (Q₁ j : CliffordPolynomial (n + 1)) - Q₂ j) (fun j => sub_mem (Q₁ j).2 (Q₂ j).2) h j))

/-- The range of the branching map is `M_k(ℝ^m, Cl_m)` (membership and spanning). -/
theorem range_monogenicBranchingMap (hn : 2 ≤ n) (k : ℕ) :
    LinearMap.range (monogenicBranchingMap n k) = homogeneousMonogenicSubmodule (n + 1) k := by
  apply le_antisymm
  · rintro _ ⟨Q, rfl⟩
    rw [monogenicBranchingMap_apply]
    exact Submodule.sum_mem _ fun j _ => monogenicEmbeddingFactor_mul_mem (sub_one_add_two_mul_pos hn j)
      (Nat.lt_succ_iff.mp j.2) (Q j).2
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := exists_eq_sum_monogenicEmbeddingFactor_mul hn k hP
    exact ⟨fun j => ⟨Q j, hQ j⟩, by rw [monogenicBranchingMap_apply]⟩

/-- **Theorem 1 of [BDeSL12] (p. 305)**, the branching of spherical monogenics:
for `m = n + 1 ≥ 3`, `(Q_j)_{j ≤ k} ↦ ∑_{j ≤ k} X^{(k−j)}_{m,j} Q_j` is a linear isomorphism
`∏_{j ≤ k} M_j(ℝ^{m−1}, Cl_m) ≃ M_k(ℝ^m, Cl_m)`, i.e.
`M_k(ℝ^m, Cl_m) = ⨁_{j=0}^k X^{(k−j)}_{m,j} M_j(ℝ^{m−1}, Cl_m)`. -/
def monogenicBranchingEquiv (hn : 2 ≤ n) (k : ℕ) :
    (Π j : Fin (k + 1), lowerMonogenicSubmodule n j) ≃ₗ[ℝ] homogeneousMonogenicSubmodule (n + 1) k :=
  (LinearEquiv.ofInjective _ (monogenicBranchingMap_injective hn k)).trans
    (LinearEquiv.ofEq _ _ (range_monogenicBranchingMap hn k))

@[simp]
theorem monogenicBranchingEquiv_apply (hn : 2 ≤ n) (k : ℕ)
    (Q : Π j : Fin (k + 1), lowerMonogenicSubmodule n j) :
    (monogenicBranchingEquiv hn k Q : CliffordPolynomial (n + 1)) =
      ∑ j : Fin (k + 1), monogenicEmbeddingFactor n j (k - j) * (Q j : CliffordPolynomial (n + 1)) := by
  simp [monogenicBranchingEquiv, monogenicBranchingMap_apply]

/-- **Theorem 1, the sum**: `M_k(ℝ^m, Cl_m) = ∑_{j ≤ k} X^{(k−j)}_{m,j} M_j(ℝ^{m−1}, Cl_m)` for `m ≥ 3`. -/
theorem iSup_map_monogenicEmbeddingMap (hn : 2 ≤ n) (k : ℕ) :
    ⨆ j : Fin (k + 1), (lowerMonogenicSubmodule n j).map (monogenicEmbeddingMap n j (k - j)) =
      homogeneousMonogenicSubmodule (n + 1) k := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rintro _ ⟨Q, hQ, rfl⟩
    exact monogenicEmbeddingFactor_mul_mem (sub_one_add_two_mul_pos hn j) (Nat.lt_succ_iff.mp j.2) hQ
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := exists_eq_sum_monogenicEmbeddingFactor_mul hn k hP
    exact Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨Q j, hQ j, rfl⟩

/-- **Theorem 1, directness**: the summands `X^{(k−j)}_{m,j} M_j(ℝ^{m−1}, Cl_m)`, `j ≤ k`, are
independent for `m ≥ 3`. -/
theorem iSupIndep_map_monogenicEmbeddingMap (hn : 2 ≤ n) (k : ℕ) :
    iSupIndep fun j : Fin (k + 1) =>
      (lowerMonogenicSubmodule n j).map (monogenicEmbeddingMap n j (k - j)) := by
  classical
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  rintro _ ⟨q, hq, rfl⟩ hx
  have hx' : monogenicEmbeddingMap n i (k - i) q ∈ ⨆ j ∈ Finset.univ.erase i,
      (lowerMonogenicSubmodule n j).map (monogenicEmbeddingMap n j (k - j)) := by
    simpa only [Finset.mem_erase, Finset.mem_univ, and_true] using hx
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hx'
  have hc : ∀ j : Fin (k + 1), ∃ Q ∈ lowerMonogenicSubmodule n j,
      monogenicEmbeddingMap n j (k - j) Q = μ j := fun j => (μ j).2
  choose Q hQ hQeq using hc
  set R : Fin (k + 1) → CliffordPolynomial (n + 1) := fun j => if j = i then -q else Q j with hR
  have hRmem : ∀ j : Fin (k + 1), R j ∈ lowerMonogenicSubmodule n j := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [hR] using neg_mem hq
    · simpa [hR, hj] using hQ j
  have hsum : ∑ j : Fin (k + 1), monogenicEmbeddingFactor n j (k - j) * R j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have : ∑ j ∈ Finset.univ.erase i, monogenicEmbeddingFactor n j (k - j) * R j =
        ∑ j ∈ Finset.univ.erase i, (μ j : CliffordPolynomial (n + 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [← hQeq j, monogenicEmbeddingMap_apply, hR]
      simp [(Finset.mem_erase.mp hj).1]
    rw [this, hμ, monogenicEmbeddingMap_apply, hR]
    simp only [ite_true]
    rw [cliffordPolynomial_mul_neg, neg_add_cancel]
  have h0 := eq_zero_of_sum_monogenicEmbeddingFactor_mul_eq_zero hn k R hRmem hsum i
  simp only [hR, ite_true, neg_eq_zero] at h0
  rw [monogenicEmbeddingMap_apply, h0, mul_zero]

end CliffordAnalysis
