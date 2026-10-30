/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Angular
public import CliffordAnalysis.Polynomial.OperatorRelations
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Block operators for a splitting `ℝⁿ = ℝ^{m₁} × ⋯ × ℝ^{m_N}`

[DSS92, II.2.1, pp. 229–231] splits `ℝᵐ` into blocks `ℝ^{m_j}`, with coordinate sets `M_j`,
and attaches to each block its vector variable `x_j = ∑_{k ∈ M_j} e_k x_k`, its Dirac operator
`∂_{x_j} = ∑_{k ∈ M_j} e_k ∂_{x_k}` and its spherical Dirac operator `Γ_{ω_j} = −x_j ∧ ∂_{x_j}`.
On Clifford-valued polynomials in `n` variables, for a block given as a `Finset (Fin n)`, this
file defines

* `blockPosition S = ∑_{i ∈ S} eᵢ xᵢ`, `blockDirac S = ∑_{i ∈ S} eᵢ ∂ᵢ`,
  `blockEuler S = ∑_{i ∈ S} xᵢ ∂ᵢ`, and
* `blockAngular S = −X_S D_S − E_S`, the block's `Γ`, by the same reading of `x ∂ₓ = −r∂_r − Γ`
  ([DSS92, II.1.12.1, eq. (1.39)(iv), p. 215]) as `polynomialAngular` (`Polynomial/Angular.lean`),
  which is `blockAngular univ` (`blockAngular_univ`).

The statements proved, with `m_j = #M_j`:

* **`∂ₓ = ∑ⱼ ∂_{x_j}`** and `x = ∑ⱼ x_j` for a splitting of the coordinates into disjoint blocks
  ([DSS92, II.2.1, p. 230]): `polynomialDirac_eq_sum_blockDirac`,
  `polynomialPosition_eq_sum_blockPosition`.
* **The relations (2.1)** for `i ≠ j` ([DSS92, II.2.1, (2.1), p. 231]): `x_i x_j + x_j x_i = 0`
  (`blockPosition_anticomm`), `∂_{x_i} ∂_{x_j} + ∂_{x_j} ∂_{x_i} = 0` (`blockDirac_anticomm`),
  `Γ_{ω_i} Γ_{ω_j} = Γ_{ω_j} Γ_{ω_i}` (`blockAngular_comm`), `Γ_{ω_i} x_j^s = x_j^s Γ_{ω_i}`
  (`blockAngular_blockPosition_iterate_comm`), and `Γ_{ω_i} C(L_j) = C(L_j) Γ_{ω_i}`
  (`blockAngular_blockSpinCasimir_comm`), with `C(L_j) = Γ_{ω_j}(m_j − 1 − Γ_{ω_j}) − ¼ (m_j
  choose 2)` as displayed on [DSS92, II.2.1, p. 230] (`blockSpinCasimir`).
* **`x_j² = −r_j²` and the sign rule (2.8)** ([DSS92, II.2.1, p. 229; II.2.3.4, (2.8),
  p. 238]): `x_j (x_j f) = −∑_{i ∈ M_j} xᵢ² f` (`blockPosition_blockPosition_self`), and for
  exponents `e ∈ ℕᴺ`, `x_j (x_1^{e_1} ⋯ x_N^{e_N} f) = (−1)^{e_1 + ⋯ + e_{j−1}} x_1^{e_1} ⋯
  x_j^{e_j + 1} ⋯ x_N^{e_N} f` (`blockPosition_blockPositionProd_finRange`), the source's
  `ω_j ω^σ` with `ω_j` read as `x_j`.
* **The eigenvalues on separately spherical monogenics** ([DSS92, II.2.2, p. 232, first display;
  II.2.3.4, (2.7), p. 238]): for `P` with `∂_{x_j} P = 0` and `P` homogeneous of degree `k_j` in
  `x_j` for every `j` (an element of `M⁺_{(k)}`, [DSS92, II.2.2, p. 231]), and `σ ∈ {0, 1}ᴺ`,

  `Γ_{ω_j}(x^σ P) = ((−1)^{σ_j + 1} k_j + σ_j (m_j − 1)) x^σ P`,

  `x^σ = x_1^{σ_1} ⋯ x_N^{σ_N}` (`blockAngular_blockPositionMonomial`).  Consequently
  `C(L_j)(x^σ P) = (−k_j (k_j + m_j − 1) − m_j (m_j − 1)/8) x^σ P` for every `σ`: the spaces
  `M_{(k)}` are simultaneous eigenspaces of the `C(L_j)` ([DSS92, II.2.2, p. 232])
  (`blockSpinCasimir_blockPositionMonomial`).

The source's `ω^σ P(ω)` on the product of spheres `S = ∏ S^{m_j − 1}` is read through its
homogeneous extension `x^σ P(x) = (∏ⱼ r_j^{σ_j + k_j}) ω^σ P(ω)`; `Γ_{ω_j}` is angular in the `j`-th
block, so the eigenvalue is the same. The decomposition of `L²(S; V)` (Theorem 2.2.1, which the book
prints as "Theorem 1.2.1") is `Spherical/Polyaxial/PolyaxialCompleteness.lean` for two blocks and
`Spherical/Polyaxial/PolyaxialHilbertSum.lean` for any number, the Laurent expansion of 2.3.3 on a ball about
the origin `Polyaxial/Expansion.lean`; the Laurent equations of 2.3.4 and 2.4.1–2.4.2 are
`Polynomial/PolyaxialLaurent.lean`. The block anticommutator
`∂_{x_j} x_j + x_j ∂_{x_j} = −2E_j − m_j` (`blockDirac_blockPosition_anticomm`) and
`[E_j, x_j] = x_j` (`blockEuler_blockPosition_self`) are the one-block forms of
`Polynomial/PositionDirac.lean` and `Polynomial/OperatorRelations.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The Dirac operator `∂_{x_S} = ∑_{i ∈ S} eᵢ ∂ᵢ` of a block of coordinates
([DSS92, II.2.1, p. 230]). -/
def blockDirac {n : ℕ} (S : Finset (Fin n)) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ∑ i ∈ S, (leftCliffordMulRealLinear (euclideanCliffordGenerator i)).comp
    ((polynomialPartialDerivative i).restrictScalars ℝ)

/-- Multiplication by the vector variable `x_S = ∑_{i ∈ S} eᵢ xᵢ` of a block of coordinates
([DSS92, II.2.1, p. 229]). -/
def blockPosition {n : ℕ} (S : Finset (Fin n)) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ∑ i ∈ S, polynomialPositionTermLinearMap i

/-- The Euler operator `E_S = ∑_{i ∈ S} xᵢ ∂ᵢ` of a block of coordinates. -/
def blockEuler {n : ℕ} (S : Finset (Fin n)) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  ∑ i ∈ S, ((polynomialCoordinateMultiplication i).comp
    (polynomialPartialDerivative i)).restrictScalars ℝ

/-- The spherical Dirac operator `Γ_S = −x_S ∂_{x_S} − E_S` of a block of coordinates
([DSS92, II.2.1, p. 230], `Γ_{ω_j} = −x_j ∧ ∂_{x_j}`, read through
[DSS92, II.1.12.1, eq. (1.39)(iv), p. 215]). -/
def blockAngular {n : ℕ} (S : Finset (Fin n)) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  -((blockPosition S).comp (blockDirac S)) - blockEuler S

/-- The Casimir operator `C(L_S) = Γ_S (m − 1 − Γ_S) − ¼ (m choose 2)`, `m = #S`, of the
representation `L_j` ([DSS92, II.2.1, p. 230]). -/
def blockSpinCasimir {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    CliffordPolynomial n :=
  blockAngular S (((S.card : ℝ) - 1) • f - blockAngular S f) -
    ((S.card.choose 2 : ℝ) / 4) • f

/-- `∂_{x_S} f = ∑_{i ∈ S} eᵢ ∂ᵢ f`, unfolding the definition. -/
theorem blockDirac_apply {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockDirac S f = ∑ i ∈ S, euclideanCliffordGenerator i • polynomialPartialDerivative i f := by
  simp [blockDirac, leftCliffordMulRealLinear]

/-- `x_S f = ∑_{i ∈ S} eᵢ xᵢ f`, unfolding the definition. -/
theorem blockPosition_apply {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockPosition S f =
      ∑ i ∈ S, euclideanCliffordGenerator i • polynomialCoordinateMultiplication i f := by
  simp [blockPosition, polynomialPositionTermLinearMap, leftCliffordMulRealLinear]

/-- `E_S f = ∑_{i ∈ S} xᵢ ∂ᵢ f`, unfolding the definition. -/
theorem blockEuler_apply {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockEuler S f =
      ∑ i ∈ S, polynomialCoordinateMultiplication i (polynomialPartialDerivative i f) := by
  simp [blockEuler]

/-- `Γ_S f = −x_S ∂_{x_S} f − E_S f`, unfolding the definition. -/
theorem blockAngular_apply {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockAngular S f = -blockPosition S (blockDirac S f) - blockEuler S f := by
  simp [blockAngular]

/-- The Dirac operator of the whole coordinate set is `polynomialDirac`. -/
theorem blockDirac_univ {n : ℕ} (f : CliffordPolynomial n) :
    blockDirac Finset.univ f = polynomialDirac f := by
  rw [blockDirac_apply, polynomialDirac_eq_sum]
  rfl

/-- The vector variable of the whole coordinate set is `polynomialPosition`. -/
theorem blockPosition_univ {n : ℕ} (f : CliffordPolynomial n) :
    blockPosition Finset.univ f = polynomialPosition f := by
  rw [blockPosition_apply, polynomialPosition_eq_sum]

/-- The Euler operator of the whole coordinate set is `polynomialEuler`. -/
theorem blockEuler_univ {n : ℕ} (f : CliffordPolynomial n) :
    blockEuler Finset.univ f = polynomialEuler f := by
  rw [blockEuler_apply, polynomialEuler_eq_sum]

/-- The spherical Dirac operator of the whole coordinate set is `polynomialAngular`. -/
theorem blockAngular_univ {n : ℕ} (f : CliffordPolynomial n) :
    blockAngular Finset.univ f = polynomialAngular f := by
  rw [blockAngular_apply, polynomialAngular, blockDirac_univ, blockPosition_univ,
    blockEuler_univ]

/-- `∑_i g i = ∑_j ∑_{i ∈ M_j} g i`: a sum over all coordinates regrouped along a splitting into
disjoint blocks. -/
theorem sum_eq_sum_blocks {n N : ℕ} {α : Type*} [AddCommMonoid α] (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hcover : ∀ i, ∃ j, i ∈ M j)
    (g : Fin n → α) : ∑ i, g i = ∑ j, ∑ i ∈ M j, g i := by
  classical
  have hu : (Finset.univ : Finset (Fin n)) = Finset.univ.biUnion M := by
    ext i
    simpa using hcover i
  rw [hu, Finset.sum_biUnion]
  intro j _ j' _ hne
  exact hdisj j j' hne

/-- **`∂ₓ = ∑ⱼ ∂_{x_j}`** for a splitting of the coordinates into disjoint blocks
([DSS92, II.2.1, p. 230]). -/
theorem polynomialDirac_eq_sum_blockDirac {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hcover : ∀ i, ∃ j, i ∈ M j)
    (f : CliffordPolynomial n) :
    polynomialDirac f = ∑ j, blockDirac (M j) f := by
  rw [← blockDirac_univ, blockDirac_apply, sum_eq_sum_blocks M hdisj hcover]
  simp only [blockDirac_apply]

/-- **`x = ∑ⱼ x_j`** for a splitting of the coordinates into disjoint blocks
([DSS92, II.2.1, p. 229]). -/
theorem polynomialPosition_eq_sum_blockPosition {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hcover : ∀ i, ∃ j, i ∈ M j)
    (f : CliffordPolynomial n) :
    polynomialPosition f = ∑ j, blockPosition (M j) f := by
  rw [← blockPosition_univ, blockPosition_apply, sum_eq_sum_blocks M hdisj hcover]
  simp only [blockPosition_apply]

/-- A polynomial annihilated by every block Dirac operator is monogenic. -/
theorem polynomialMonogenic_of_blockDirac_eq_zero {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hcover : ∀ i, ∃ j, i ∈ M j)
    {f : CliffordPolynomial n} (hf : ∀ j, blockDirac (M j) f = 0) :
    PolynomialMonogenic f := by
  rw [PolynomialMonogenic, polynomialDirac_eq_sum_blockDirac M hdisj hcover]
  simp [hf]

/-- The Clifford anticommutator contracts a double sum over two disjoint blocks to zero. -/
private theorem block_double_sum_anticomm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (g g' : Fin n → Fin n → CliffordPolynomial n) (hg : ∀ i ∈ S, ∀ j ∈ T, g' i j = g i j) :
    (∑ j ∈ T, ∑ i ∈ S,
        (euclideanCliffordGenerator i * euclideanCliffordGenerator j) • g i j) +
      ∑ i ∈ S, ∑ j ∈ T,
        (euclideanCliffordGenerator j * euclideanCliffordGenerator i) • g' i j = 0 := by
  rw [Finset.sum_comm (s := T), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hij : i ≠ j := fun hij => Finset.disjoint_left.mp h hi (hij ▸ hj)
  rw [hg i hi j hj, ← add_smul, euclideanCliffordGenerator_anticommute hij, zero_smul]

/-- **`x_S x_T + x_T x_S = 0`** for disjoint blocks ([DSS92, II.2.1, (2.1), p. 231]). -/
theorem blockPosition_anticomm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockPosition S (blockPosition T f) + blockPosition T (blockPosition S f) = 0 := by
  simp only [blockPosition_apply, map_sum, map_smul, smul_smul]
  exact block_double_sum_anticomm h
    (fun i j => polynomialCoordinateMultiplication i (polynomialCoordinateMultiplication j f))
    (fun i j => polynomialCoordinateMultiplication j (polynomialCoordinateMultiplication i f))
    fun i _ j _ => polynomialCoordinateMultiplication_comm_apply j i f

/-- **`∂_{x_S} ∂_{x_T} + ∂_{x_T} ∂_{x_S} = 0`** for disjoint blocks
([DSS92, II.2.1, (2.1), p. 231]). -/
theorem blockDirac_anticomm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockDirac S (blockDirac T f) + blockDirac T (blockDirac S f) = 0 := by
  simp only [blockDirac_apply, map_sum, map_smul, smul_smul]
  exact block_double_sum_anticomm h
    (fun i j => polynomialPartialDerivative i (polynomialPartialDerivative j f))
    (fun i j => polynomialPartialDerivative j (polynomialPartialDerivative i f))
    fun i _ j _ => polynomialPartialDerivative_comm_apply j i f

/-- `∂_{x_S} x_T + x_T ∂_{x_S} = 0` for disjoint blocks. -/
theorem blockDirac_blockPosition_anticomm_of_disjoint {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) (f : CliffordPolynomial n) :
    blockDirac S (blockPosition T f) + blockPosition T (blockDirac S f) = 0 := by
  simp only [blockDirac_apply, blockPosition_apply, map_sum, map_smul, smul_smul]
  refine block_double_sum_anticomm h
    (fun i j => polynomialPartialDerivative i (polynomialCoordinateMultiplication j f))
    (fun i j => polynomialCoordinateMultiplication j (polynomialPartialDerivative i f))
    fun i hi j hj => ?_
  have hij : i ≠ j := fun hij => Finset.disjoint_left.mp h hi (hij ▸ hj)
  simp only [polynomialPartialDerivative_coordinateMultiplication_apply, hij, ↓reduceIte,
    add_zero]

/-- `E_S x_T = x_T E_S` for disjoint blocks. -/
theorem blockEuler_blockPosition_comm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockEuler S (blockPosition T f) = blockPosition T (blockEuler S f) := by
  simp only [blockEuler_apply, blockPosition_apply, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := fun hij => Finset.disjoint_left.mp h hi (hij ▸ hj)
  simp only [polynomialPartialDerivative_coordinateMultiplication_apply, hij, ↓reduceIte,
    add_zero]
  rw [polynomialCoordinateMultiplication_comm_apply i j]

/-- `E_S ∂_{x_T} = ∂_{x_T} E_S` for disjoint blocks. -/
theorem blockEuler_blockDirac_comm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockEuler S (blockDirac T f) = blockDirac T (blockEuler S f) := by
  simp only [blockEuler_apply, blockDirac_apply, map_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := fun hji => Finset.disjoint_left.mp h hi (hji ▸ hj)
  simp only [polynomialPartialDerivative_coordinateMultiplication_apply, hji, ↓reduceIte,
    add_zero]
  rw [polynomialPartialDerivative_comm_apply i j]

/-- `E_S E_T = E_T E_S` for disjoint blocks. -/
theorem blockEuler_comm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockEuler S (blockEuler T f) = blockEuler T (blockEuler S f) := by
  simp only [blockEuler_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := fun hij => Finset.disjoint_left.mp h hi (hij ▸ hj)
  simp only [polynomialPartialDerivative_coordinateMultiplication_apply, hij, Ne.symm hij,
    ↓reduceIte, add_zero]
  rw [polynomialCoordinateMultiplication_comm_apply i j, polynomialPartialDerivative_comm_apply i j]

/-- `Γ_S x_T = x_T Γ_S` for disjoint blocks, the case `s = 1` of
`blockAngular_blockPosition_iterate_comm`. -/
theorem blockAngular_blockPosition_comm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockAngular S (blockPosition T f) = blockPosition T (blockAngular S f) := by
  have hDX := eq_neg_of_add_eq_zero_left (blockDirac_blockPosition_anticomm_of_disjoint h f)
  have hXX := eq_neg_of_add_eq_zero_left (blockPosition_anticomm h (blockDirac S f))
  rw [blockAngular_apply, blockAngular_apply, hDX, map_neg, hXX, blockEuler_blockPosition_comm h,
    map_sub, map_neg, neg_neg]

/-- **`Γ_S x_T^s = x_T^s Γ_S`** for disjoint blocks ([DSS92, II.2.1, (2.1), p. 231]). -/
theorem blockAngular_blockPosition_iterate_comm {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) (s : ℕ) (f : CliffordPolynomial n) :
    blockAngular S ((blockPosition T)^[s] f) = (blockPosition T)^[s] (blockAngular S f) := by
  induction s with
  | zero => rfl
  | succ s ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        blockAngular_blockPosition_comm h, ih]

/-- `Γ_S ∂_{x_T} = ∂_{x_T} Γ_S` for disjoint blocks. -/
theorem blockAngular_blockDirac_comm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockAngular S (blockDirac T f) = blockDirac T (blockAngular S f) := by
  have hDD := eq_neg_of_add_eq_zero_left (blockDirac_anticomm h f)
  have hXD := eq_neg_of_add_eq_zero_right
    (blockDirac_blockPosition_anticomm_of_disjoint h.symm (blockDirac S f))
  rw [blockAngular_apply, blockAngular_apply, hDD, map_neg, hXD, blockEuler_blockDirac_comm h,
    map_sub, map_neg, neg_neg]

/-- `Γ_S E_T = E_T Γ_S` for disjoint blocks. -/
theorem blockAngular_blockEuler_comm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockAngular S (blockEuler T f) = blockEuler T (blockAngular S f) := by
  rw [blockAngular_apply, blockAngular_apply, ← blockEuler_blockDirac_comm h.symm,
    ← blockEuler_blockPosition_comm h.symm, blockEuler_comm h, map_sub, map_neg]

/-- **`Γ_S Γ_T = Γ_T Γ_S`** for disjoint blocks ([DSS92, II.2.1, (2.1), p. 231]). -/
theorem blockAngular_comm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockAngular S (blockAngular T f) = blockAngular T (blockAngular S f) := by
  conv_rhs => rw [blockAngular_apply]
  rw [blockAngular_apply T f, map_sub, map_neg, blockAngular_blockPosition_comm h,
    blockAngular_blockDirac_comm h, blockAngular_blockEuler_comm h]

/-- **`Γ_S C(L_T) = C(L_T) Γ_S`** for disjoint blocks ([DSS92, II.2.1, (2.1), p. 231]). -/
theorem blockAngular_blockSpinCasimir_comm {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (f : CliffordPolynomial n) :
    blockAngular S (blockSpinCasimir T f) = blockSpinCasimir T (blockAngular S f) := by
  rw [blockSpinCasimir, blockSpinCasimir, map_sub, map_smul, blockAngular_comm h, map_sub,
    map_smul, blockAngular_comm h]

/-- The Clifford anticommutator contracts a double sum over one block to its diagonal. -/
private theorem block_double_sum_self {n : ℕ} (S : Finset (Fin n))
    (g : Fin n → Fin n → CliffordPolynomial n) :
    (∑ x ∈ S, ∑ y ∈ S,
        (euclideanCliffordGenerator y * euclideanCliffordGenerator x) • g x y) +
      ∑ x ∈ S, ∑ y ∈ S,
        (euclideanCliffordGenerator y * euclideanCliffordGenerator x) • g y x =
      -∑ x ∈ S, (2 : ℝ) • g x x := by
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single_of_mem a ha fun b _ hba => ?_]
  · have hm : ∀ h : CliffordPolynomial n, (-1 : EuclideanCliffordAlgebra n) • h = -h :=
      fun h => neg_one_smul _ h
    rw [euclideanCliffordGenerator_sq, hm, two_smul, neg_add]
  · rw [← add_smul, euclideanCliffordGenerator_anticommute hba, zero_smul]

/-- **The block anticommutator** `∂_{x_S} x_S + x_S ∂_{x_S} = −2E_S − #S`. -/
theorem blockDirac_blockPosition_anticomm {n : ℕ} (S : Finset (Fin n))
    (f : CliffordPolynomial n) :
    blockDirac S (blockPosition S f) + blockPosition S (blockDirac S f) =
      -((2 : ℝ) • blockEuler S f) - (S.card : ℝ) • f := by
  classical
  simp only [blockDirac_apply, blockPosition_apply, blockEuler_apply, map_sum, map_smul,
    Finset.smul_sum, smul_smul, polynomialPartialDerivative_coordinateMultiplication_apply,
    smul_add, Finset.sum_add_distrib]
  have hdelta : ∑ x ∈ S, ∑ y ∈ S, (euclideanCliffordGenerator y * euclideanCliffordGenerator x) •
      (if y = x then f else 0) = -((S.card : ℝ) • f) := by
    rw [Finset.sum_congr rfl fun x hx => Finset.sum_eq_single_of_mem x hx fun y _ hyx => by
      simp only [hyx, ↓reduceIte, smul_zero]]
    have hm : ∀ h : CliffordPolynomial n, (-1 : EuclideanCliffordAlgebra n) • h = -h :=
      fun h => neg_one_smul _ h
    simp only [↓reduceIte, euclideanCliffordGenerator_sq, hm, Finset.sum_const, smul_neg,
      Nat.cast_smul_eq_nsmul]
  rw [add_right_comm, block_double_sum_self S
    (fun x y => polynomialCoordinateMultiplication x (polynomialPartialDerivative y f)), hdelta,
    sub_eq_add_neg]

/-- `E_S x_S = x_S E_S + x_S`. -/
theorem blockEuler_blockPosition_self {n : ℕ} (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockEuler S (blockPosition S f) = blockPosition S (blockEuler S f) + blockPosition S f := by
  classical
  simp only [blockEuler_apply, blockPosition_apply, map_sum, map_smul,
    polynomialPartialDerivative_coordinateMultiplication_apply, map_add, smul_add,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [polynomialCoordinateMultiplication_comm_apply a b]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single_of_mem a ha fun b _ hba => by
      simp only [hba, ↓reduceIte, map_zero, smul_zero]]
    simp

/-- **The eigenvalue `−k`**: for `∂_{x_S} f = 0` and `f` homogeneous of degree `k` in the
block, `Γ_S f = −k f` ([DSS92, II.2.2, p. 232], the case `σ_j = 0`). -/
theorem blockAngular_of_blockDirac_eq_zero {n k : ℕ} {S : Finset (Fin n)}
    {f : CliffordPolynomial n} (hD : blockDirac S f = 0) (hE : blockEuler S f = (k : ℝ) • f) :
    blockAngular S f = -(k : ℝ) • f := by
  rw [blockAngular_apply, hD, map_zero, neg_zero, zero_sub, hE]
  module

/-- **The eigenvalue `k + m − 1`**: for `∂_{x_S} f = 0` and `f` homogeneous of degree `k` in
the block, `Γ_S (x_S f) = (k + #S − 1) x_S f` ([DSS92, II.2.2, p. 232], the case
`σ_j = 1`). -/
theorem blockAngular_blockPosition_of_blockDirac_eq_zero {n k : ℕ} {S : Finset (Fin n)}
    {f : CliffordPolynomial n} (hD : blockDirac S f = 0) (hE : blockEuler S f = (k : ℝ) • f) :
    blockAngular S (blockPosition S f) = ((k : ℝ) + S.card - 1) • blockPosition S f := by
  have hDX : blockDirac S (blockPosition S f) = -((2 * (k : ℝ) + S.card) • f) := by
    have h := blockDirac_blockPosition_anticomm S f
    rw [hD, map_zero, add_zero, hE, smul_smul] at h
    rw [h]
    module
  rw [blockAngular_apply, hDX, blockEuler_blockPosition_self, hE, map_neg, map_smul, map_smul]
  module

/-- **`x_S² = −r_S²`**: `x_S (x_S f) = −∑_{i ∈ S} xᵢ² f` ([DSS92, II.2.1, p. 229],
`x_j = r_j ω_j` with `ω_j² = −1`). -/
theorem blockPosition_blockPosition_self {n : ℕ} (S : Finset (Fin n))
    (f : CliffordPolynomial n) :
    blockPosition S (blockPosition S f) =
      -∑ i ∈ S, polynomialCoordinateMultiplication i (polynomialCoordinateMultiplication i f) := by
  have h := block_double_sum_self S
    (fun x y => polynomialCoordinateMultiplication y (polynomialCoordinateMultiplication x f))
  have hL : blockPosition S (blockPosition S f) =
      ∑ x ∈ S, ∑ y ∈ S, (euclideanCliffordGenerator y * euclideanCliffordGenerator x) •
        polynomialCoordinateMultiplication y (polynomialCoordinateMultiplication x f) := by
    simp only [blockPosition_apply, map_sum, map_smul, smul_smul]
  have h2 : ∑ x ∈ S, ∑ y ∈ S, (euclideanCliffordGenerator y * euclideanCliffordGenerator x) •
        polynomialCoordinateMultiplication x (polynomialCoordinateMultiplication y f) =
      ∑ x ∈ S, ∑ y ∈ S, (euclideanCliffordGenerator y * euclideanCliffordGenerator x) •
        polynomialCoordinateMultiplication y (polynomialCoordinateMultiplication x f) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [polynomialCoordinateMultiplication_comm_apply x y]
  rw [h2, ← hL] at h
  refine smul_right_injective (CliffordPolynomial n) (two_ne_zero (α := ℝ)) ?_
  simp only
  rw [two_smul, h, smul_neg, Finset.smul_sum]

/-- An iterate of a real-linear map commutes with real scalars. -/
private theorem iterate_map_smul {n : ℕ} (g : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n)
    (c : ℝ) (f : CliffordPolynomial n) (e : ℕ) : g^[e] (c • f) = c • g^[e] f := by
  induction e with
  | zero => rfl
  | succ e ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_smul]

/-- `x_S x_T^e = (−1)^e x_T^e x_S` for disjoint blocks. -/
theorem blockPosition_blockPosition_iterate {n : ℕ} {S T : Finset (Fin n)} (h : Disjoint S T)
    (e : ℕ) (f : CliffordPolynomial n) :
    blockPosition S ((blockPosition T)^[e] f) =
      ((-1 : ℝ) ^ e) • (blockPosition T)^[e] (blockPosition S f) := by
  induction e with
  | zero => simp
  | succ e ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        eq_neg_of_add_eq_zero_left (blockPosition_anticomm h _), ih, map_smul, pow_succ,
        mul_neg_one]
      module

/-- A block Dirac operator killing `f` kills `x_T^e f` for a disjoint block `T`. -/
theorem blockDirac_blockPosition_iterate_eq_zero {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) {f : CliffordPolynomial n} (hD : blockDirac S f = 0) (e : ℕ) :
    blockDirac S ((blockPosition T)^[e] f) = 0 := by
  induction e with
  | zero => exact hD
  | succ e ih =>
      rw [Function.iterate_succ_apply', eq_neg_of_add_eq_zero_left
        (blockDirac_blockPosition_anticomm_of_disjoint h _), ih, map_zero, neg_zero]

/-- `E_S x_T^e = x_T^e E_S` for disjoint blocks. -/
theorem blockEuler_blockPosition_iterate_of_disjoint {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) (f : CliffordPolynomial n) (e : ℕ) :
    blockEuler S ((blockPosition T)^[e] f) = (blockPosition T)^[e] (blockEuler S f) := by
  induction e with
  | zero => rfl
  | succ e ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        blockEuler_blockPosition_comm h, ih]

/-- The product `x_{l₁}^{e(l₁)} ⋯ x_{l_r}^{e(l_r)} f` of powers of block vector variables along a
list of blocks. -/
def blockPositionProd {n N : ℕ} (M : Fin N → Finset (Fin n)) (e : Fin N → ℕ) :
    List (Fin N) → CliffordPolynomial n → CliffordPolynomial n
  | [], f => f
  | j :: l, f => (blockPosition (M j))^[e j] (blockPositionProd M e l f)

/-- `x^σ f = x_1^{σ_1} ⋯ x_N^{σ_N} f` for `σ ∈ {0, 1}ᴺ` ([DSS92, II.2.2, p. 231],
`ω^σ = ω_1^{σ_1} ⋯ ω_n^{σ_n}`, read through the homogeneous extension). -/
def blockPositionMonomial {n N : ℕ} (M : Fin N → Finset (Fin n)) (s : Fin N → Bool)
    (f : CliffordPolynomial n) : CliffordPolynomial n :=
  blockPositionProd M (fun j => (s j).toNat) (List.finRange N) f

/-- A block Dirac operator kills `x_{l₁}^{e(l₁)} ⋯ f` when it kills `f` and its block is not in
the list. -/
private theorem blockDirac_blockPositionProd {n N : ℕ} {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (e : Fin N → ℕ) {j : Fin N}
    {f : CliffordPolynomial n} (hD : blockDirac (M j) f = 0) :
    ∀ l : List (Fin N), j ∉ l → blockDirac (M j) (blockPositionProd M e l f) = 0
  | [], _ => hD
  | i :: l, hj =>
      blockDirac_blockPosition_iterate_eq_zero (hdisj j i fun h => hj (h ▸ List.mem_cons_self ..))
        (blockDirac_blockPositionProd hdisj e hD l fun h => hj (List.mem_cons_of_mem _ h)) _

/-- The Euler operator of a block outside the list passes through `x_{l₁}^{e(l₁)} ⋯`. -/
private theorem blockEuler_blockPositionProd {n N : ℕ} {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (e : Fin N → ℕ) {j : Fin N} {c : ℝ}
    {f : CliffordPolynomial n} (hE : blockEuler (M j) f = c • f) :
    ∀ l : List (Fin N), j ∉ l →
      blockEuler (M j) (blockPositionProd M e l f) = c • blockPositionProd M e l f
  | [], _ => hE
  | i :: l, hj => by
      rw [blockPositionProd, blockEuler_blockPosition_iterate_of_disjoint
        (hdisj j i fun h => hj (h ▸ List.mem_cons_self ..)),
        blockEuler_blockPositionProd hdisj e hE l fun h => hj (List.mem_cons_of_mem _ h),
        iterate_map_smul]

/-- `x_{l₁}^{e(l₁)} ⋯` only sees the exponents of the blocks in the list. -/
private theorem blockPositionProd_congr {n N : ℕ} (M : Fin N → Finset (Fin n))
    {e e' : Fin N → ℕ} (f : CliffordPolynomial n) :
    ∀ l : List (Fin N), (∀ i ∈ l, e i = e' i) →
      blockPositionProd M e l f = blockPositionProd M e' l f
  | [], _ => rfl
  | i :: l, he => by
      rw [blockPositionProd, blockPositionProd, he i (List.mem_cons_self ..),
        blockPositionProd_congr M f l fun i' hi' => he i' (List.mem_cons_of_mem _ hi')]

/-- A sum over a filtered list as a sum of `if`s. -/
private theorem list_sum_map_filter {N : ℕ} (p : Fin N → Prop) [DecidablePred p]
    (e : Fin N → ℕ) (l : List (Fin N)) :
    ((l.filter (p ·)).map e).sum = (l.map fun i => if p i then e i else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [h, ih]

/-- The sign rule along an increasing list. -/
private theorem blockPosition_blockPositionProd {n N : ℕ} {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (e : Fin N → ℕ) (j : Fin N)
    (f : CliffordPolynomial n) :
    ∀ l : List (Fin N), l.Pairwise (· < ·) → j ∈ l →
      blockPosition (M j) (blockPositionProd M e l f) =
        ((-1 : ℝ) ^ ((l.filter (· < j)).map e).sum) •
          blockPositionProd M (Function.update e j (e j + 1)) l f
  | [], _, hj => absurd hj List.not_mem_nil
  | i :: l, hl, hj => by
      rw [List.pairwise_cons] at hl
      by_cases hji : j = i
      · subst hji
        have hjl : j ∉ l := fun h => lt_irrefl j (hl.1 j h)
        have hfil : l.filter (· < j) = [] :=
          List.filter_eq_nil_iff.mpr fun a ha => by simpa using (hl.1 a ha).le
        simp only [List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceIte,
          hfil, List.map_nil, List.sum_nil, pow_zero, one_smul, blockPositionProd,
          Function.update_self]
        rw [← Function.iterate_succ_apply' (blockPosition (M j)),
          blockPositionProd_congr M f l fun a ha =>
            (Function.update_of_ne (a := a) (fun h : a = j => hjl (h ▸ ha)) _ _).symm]
      · have hjl : j ∈ l := (List.mem_cons.mp hj).resolve_left hji
        have hij : i < j := hl.1 j hjl
        simp only [List.filter_cons, hij, decide_true, ↓reduceIte, List.map_cons, List.sum_cons,
          blockPositionProd, Function.update_of_ne (Ne.symm hji)]
        rw [blockPosition_blockPosition_iterate (hdisj j i hji),
          blockPosition_blockPositionProd hdisj e j f l hl.2 hjl, iterate_map_smul, smul_smul,
          pow_add]

/-- **The sign rule (2.8)** ([DSS92, II.2.3.4, (2.8), p. 238]):
`x_j (x_1^{e_1} ⋯ x_N^{e_N} f) = (−1)^{e_1 + ⋯ + e_{j−1}} x_1^{e_1} ⋯ x_j^{e_j + 1} ⋯ x_N^{e_N} f`
for disjoint blocks. -/
theorem blockPosition_blockPositionProd_finRange {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (e : Fin N → ℕ) (j : Fin N)
    (f : CliffordPolynomial n) :
    blockPosition (M j) (blockPositionProd M e (List.finRange N) f) =
      ((-1 : ℝ) ^ ∑ i ∈ Finset.univ.filter (· < j), e i) •
        blockPositionProd M (Function.update e j (e j + 1)) (List.finRange N) f := by
  rw [blockPosition_blockPositionProd hdisj e j f _ (List.pairwise_lt_finRange N)
    (List.mem_finRange j), list_sum_map_filter (· < j), Finset.sum_filter, Fin.sum_univ_def]

/-- The eigenvalue relation along a list without repetitions. -/
private theorem blockAngular_blockPositionProd {n N : ℕ} {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (s : Fin N → Bool) (j : Fin N) :
    ∀ l : List (Fin N), l.Nodup → j ∈ l →
      blockAngular (M j) (blockPositionProd M (fun i => (s i).toNat) l P) =
        (if s j then (k j : ℝ) + (M j).card - 1 else -(k j : ℝ)) •
          blockPositionProd M (fun i => (s i).toNat) l P
  | [], _, hj => absurd hj List.not_mem_nil
  | i :: l, hl, hj => by
      rw [List.nodup_cons] at hl
      by_cases hji : j = i
      · subst hji
        have hD' := blockDirac_blockPositionProd hdisj (fun i => (s i).toNat) (hD j) l hl.1
        have hE' := blockEuler_blockPositionProd hdisj (fun i => (s i).toNat) (hE j) l hl.1
        cases hs : s j
        · simp only [blockPositionProd, hs, Bool.toNat_false, Function.iterate_zero, id_eq,
            Bool.false_eq_true, ↓reduceIte]
          exact blockAngular_of_blockDirac_eq_zero hD' hE'
        · simp only [blockPositionProd, hs, Bool.toNat_true, Function.iterate_one, ↓reduceIte]
          exact blockAngular_blockPosition_of_blockDirac_eq_zero hD' hE'
      · have hjl : j ∈ l := (List.mem_cons.mp hj).resolve_left hji
        rw [blockPositionProd, blockAngular_blockPosition_iterate_comm (hdisj j i hji),
          blockAngular_blockPositionProd hdisj k hD hE s j l hl.2 hjl, iterate_map_smul]

/-- **The eigenvalues on separately spherical monogenics** ([DSS92, II.2.2, p. 232, first
display; II.2.3.4, (2.7), p. 238]): for blocks `M_j` of a splitting and `P` with
`∂_{x_j} P = 0` and `E_j P = k_j P` for every `j`,
`Γ_{ω_j}(x^σ P) = ((−1)^{σ_j + 1} k_j + σ_j (m_j − 1)) x^σ P`, `m_j = #M_j`. -/
theorem blockAngular_blockPositionMonomial {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (s : Fin N → Bool) (j : Fin N) :
    blockAngular (M j) (blockPositionMonomial M s P) =
      ((-1 : ℝ) ^ ((s j).toNat + 1) * k j + (s j).toNat * ((M j).card - 1)) •
        blockPositionMonomial M s P := by
  rw [blockPositionMonomial, blockAngular_blockPositionProd hdisj k hD hE s j _
    (List.nodup_finRange N) (List.mem_finRange j)]
  cases s j
  · simp
  · simp [add_sub_assoc]

/-- **`M_{(k)}` are simultaneous eigenspaces of the `C(L_j)`** ([DSS92, II.2.2, p. 232]): with
the hypotheses of `blockAngular_blockPositionMonomial`,
`C(L_j)(x^σ P) = (−k_j (k_j + m_j − 1) − m_j (m_j − 1)/8) x^σ P` for every `σ`. -/
theorem blockSpinCasimir_blockPositionMonomial {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (s : Fin N → Bool) (j : Fin N) :
    blockSpinCasimir (M j) (blockPositionMonomial M s P) =
      (-(k j : ℝ) * (k j + (M j).card - 1) - ((M j).card : ℝ) * ((M j).card - 1) / 8) •
        blockPositionMonomial M s P := by
  have hΓ := blockAngular_blockPositionProd hdisj k hD hE s j _ (List.nodup_finRange N)
    (List.mem_finRange j)
  rw [blockSpinCasimir, blockPositionMonomial, map_sub, map_smul, hΓ, map_smul, hΓ,
    Nat.cast_choose_two]
  cases s j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    module
  · simp only [↓reduceIte]
    module

end CliffordAnalysis
