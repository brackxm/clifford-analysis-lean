/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.Polyaxial

/-!
# The Laurent equations for polyaxially monogenic polynomials

[DSS92, II.2.3.4, pp. 238–239] writes a polyaxially monogenic function as
`∑_{(k)} Π_{(k)} f` with `Π_{(k)} f = ∑_σ ω^σ A^σ_{(k)}`, `A^σ_{(k)}(r_1ω_1, …, r_nω_n) ∈ M⁰_{(k)}`
for fixed radii, and derives from `∂_{x_j} = ω_j(∂_{r_j} + Γ_{ω_j}/r_j)`, the eigenvalues (2.7)
and the sign rule (2.8) the *Laurent equations of order `(k)`* (2.9) for the building blocks.
This file proves the polynomial form of that computation, for blocks `M_j` of a splitting
(`Polynomial/Polyaxial.lean`), `P` with `∂_{x_j} P = 0` and `E_j P = k_j P` for every block (an
element of `M⁺_{(k)}`, [DSS92, II.2.2, p. 231]), and building blocks `G_σ(r_1², …, r_N²) x^σ P`
with real polynomials `G_σ` in the squared block radii (`blockRadial`); the source's
`A^σ_{(k)}` is `r^{σ+k} G_σ(r²) P(ω)` in this reading.

* **Scalar polynomial multiples**: `polynomialScalarMul g F = g F`, with the Leibniz rule
  `∂_{x_S}(g F) = g ∂_{x_S} F + ∑_{i ∈ S} eᵢ (∂ᵢ g) F` (`blockDirac_scalarMul`) and, for radial
  `g = G(r²)`, `∂_{x_j}(G(r²) F) = G(r²) ∂_{x_j} F + 2 (∂_j G)(r²) x_j F`
  (`blockDirac_blockRadial_mul`), the polynomial form of `∂_{x_j} = ω_j ∂_{r_j}` on radial
  functions.
* **`∂_{x_j}` on `x^σ P`** ([DSS92, II.2.3.4, p. 238, first display; p. 239]): `0` for
  `σ_j = 0` and `−(−1)^{σ_1 + ⋯ + σ_{j−1}} (2k_j + m_j) x^{σ − e_j} P` for `σ_j = 1`
  (`blockDirac_blockPositionMonomial`), with `x_j (x^σ P) = −(−1)^{σ_1 + ⋯ + σ_{j−1}} r_j²
  x^{σ − e_j} P` for `σ_j = 1` (`blockPosition_blockPositionMonomial_of_true`), the source's
  `ω_j^{σ_j + 1} = (−1)^{σ_j} ω_j^{τ_j}`.
* **The Laurent equations, as an identity** ([DSS92, II.2.3.4, p. 239, the display of
  `∂ₓ Π_{(k)} f = ∑_σ ω^σ B_σ`]):
  `∂ₓ ∑_σ G_σ(r²) x^σ P = ∑_τ B_τ(r²) x^τ P` with
  `B_τ = ∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j})`, `c_j(G) = 2 ∂_j G` for `τ_j = 1` and
  `c_j(G) = −((2k_j + m_j) G + 2 s_j ∂_j G)` for `τ_j = 0`, `s_j = r_j²`
  (`polynomialDirac_polyaxialSum`, `polyaxialLaurentPoly`); hence the equations
  `B_τ = 0`, (2.9) up to the sign `−1` and the substitution above, make `∑_σ G_σ(r²) x^σ P`
  monogenic (`polynomialMonogenic_polyaxialSum`).
* **The biaxial equations** ([DSS92, II.2.4.1, p. 240]): the four `B_τ` for two blocks, in the
  source's two systems (`polyaxialLaurentPoly_biaxial`).
* **The axial case** ([DSS92, II.2.4.2, (2.10)–(2.11), pp. 240–241]): on a block with one
  coordinate there are no nonzero `P` of positive degree, the source's `M⁺_k = {0}` for `k > 0`
  (`eq_zero_of_blockDirac_eq_zero_of_card_eq_one`).

Only the sufficiency of the Laurent equations is proved here; the converse, that monogenicity forces
every `B_τ = 0`, is `Spherical/PolyaxialLaurentConverse.lean`, where `M^σ_{(k)} ∩ M^τ_{(k)} = {0}`
is `Spherical/PolyaxialOrthogonality.lean`. The `L²` decomposition on the product of spheres
(Theorem 2.2.1, printed "Theorem 1.2.1", p. 232) is `Spherical/PolyaxialCompleteness.lean` and
`Spherical/PolyaxialHilbertSum.lean`, the projections `Π_{(k)}` on polynomials with Lemmas
2.3.1–2.3.2 `Spherical/PolyaxialProjection.lean`, and the toroidal form (2.14) of §2.4.3
`Spherical/ToroidalLaurent.lean`; the integral representation (2.2)–(2.5) through the kernels
`C⁺_{m_j,k_j}` and the locally uniform convergence of Theorem 2.3.3 are not formalized.

See the reference key in `references.md`.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- Multiplication `F ↦ g F` of a Clifford polynomial by a scalar polynomial `g`. -/
def polynomialScalarMul {n : ℕ} (g : MvPolynomial (Fin n) ℝ) :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  TensorProduct.AlgebraTensorModule.lTensor (EuclideanCliffordAlgebra n)
    (EuclideanCliffordAlgebra n) (LinearMap.mulLeft ℝ g)

/-- `g (a ⊗ p) = a ⊗ g p`, unfolding the definition. -/
@[simp]
theorem polynomialScalarMul_tmul {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialScalarMul g (CliffordPolynomial.tmul a p) = CliffordPolynomial.tmul a (g * p) :=
  rfl

/-- `(g + h) F = g F + h F`. -/
theorem polynomialScalarMul_add {n : ℕ} (g h : MvPolynomial (Fin n) ℝ)
    (F : CliffordPolynomial n) :
    polynomialScalarMul (g + h) F = polynomialScalarMul g F + polynomialScalarMul h F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p => simp [polynomialScalarMul, add_mul, TensorProduct.tmul_add]
  | add F F' hF hF' => simp only [map_add, hF, hF']; abel

/-- `0 F = 0`. -/
theorem polynomialScalarMul_zero {n : ℕ} (F : CliffordPolynomial n) :
    polynomialScalarMul 0 F = 0 := by
  induction F using TensorProduct.inductionOn with
  | tmul a p => simp [polynomialScalarMul]
  | add F F' hF hF' => simp only [map_add, hF, hF', add_zero]

/-- `c F` for a constant `c`. -/
theorem polynomialScalarMul_C {n : ℕ} (c : ℝ) (F : CliffordPolynomial n) :
    polynomialScalarMul (MvPolynomial.C c) F = c • F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p => simp [polynomialScalarMul, MvPolynomial.C_mul', TensorProduct.tmul_smul]
  | add F F' hF hF' => simp only [map_add, hF, hF', smul_add]

/-- `(c g) F = c (g F)` for real `c`. -/
theorem polynomialScalarMul_smul {n : ℕ} (c : ℝ) (g : MvPolynomial (Fin n) ℝ)
    (F : CliffordPolynomial n) :
    polynomialScalarMul (c • g) F = c • polynomialScalarMul g F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p => simp [polynomialScalarMul, TensorProduct.tmul_smul]
  | add F F' hF hF' => simp only [map_add, hF, hF', smul_add]

/-- `(∑ gᵢ) F = ∑ gᵢ F`. -/
theorem polynomialScalarMul_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) ℝ) (F : CliffordPolynomial n) :
    polynomialScalarMul (∑ i ∈ s, g i) F = ∑ i ∈ s, polynomialScalarMul (g i) F := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [polynomialScalarMul_zero]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi, polynomialScalarMul_add, ih, Finset.sum_insert hi]

/-- `(g h) F = g (h F)`. -/
theorem polynomialScalarMul_mul {n : ℕ} (g h : MvPolynomial (Fin n) ℝ)
    (F : CliffordPolynomial n) :
    polynomialScalarMul (g * h) F = polynomialScalarMul g (polynomialScalarMul h F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p => simp [polynomialScalarMul]
  | add F F' hF hF' => simp only [map_add, hF, hF']

/-- Multiplication by `xᵢ` is multiplication by the scalar polynomial `xᵢ`. -/
theorem polynomialCoordinateMultiplication_eq_scalarMul {n : ℕ} (i : Fin n)
    (F : CliffordPolynomial n) :
    polynomialCoordinateMultiplication i F = polynomialScalarMul (MvPolynomial.X i) F := rfl

/-- Scalar polynomials commute with coordinate multiplication. -/
theorem polynomialScalarMul_coordinateMultiplication {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (i : Fin n) (F : CliffordPolynomial n) :
    polynomialScalarMul g (polynomialCoordinateMultiplication i F) =
      polynomialCoordinateMultiplication i (polynomialScalarMul g F) := by
  repeat rw [polynomialCoordinateMultiplication_eq_scalarMul]
  rw [← polynomialScalarMul_mul, ← polynomialScalarMul_mul, mul_comm]

/-- **Scalar polynomials commute with `x_S`**. -/
theorem polynomialScalarMul_blockPosition {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (S : Finset (Fin n)) (F : CliffordPolynomial n) :
    polynomialScalarMul g (blockPosition S F) = blockPosition S (polynomialScalarMul g F) := by
  simp only [blockPosition_apply, map_sum, map_smul, polynomialScalarMul_coordinateMultiplication]

/-- **The Leibniz rule** `∂ᵢ (g F) = (∂ᵢ g) F + g ∂ᵢ F` for a scalar polynomial `g`. -/
theorem polynomialPartialDerivative_scalarMul {n : ℕ} (i : Fin n)
    (g : MvPolynomial (Fin n) ℝ) (F : CliffordPolynomial n) :
    polynomialPartialDerivative i (polynomialScalarMul g F) =
      polynomialScalarMul (MvPolynomial.pderiv i g) F +
        polynomialScalarMul g (polynomialPartialDerivative i F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      simp only [polynomialScalarMul, polynomialPartialDerivative,
        TensorProduct.AlgebraTensorModule.lTensor_tmul, LinearMap.mulLeft_apply,
        Derivation.coeFn_coe, MvPolynomial.pderiv_mul, TensorProduct.tmul_add]
  | add F F' hF hF' => simp only [map_add, hF, hF']; abel

/-- **The Leibniz rule for `∂_{x_S}`**: `∂_{x_S}(g F) = g ∂_{x_S} F + ∑_{i ∈ S} eᵢ (∂ᵢ g) F`. -/
theorem blockDirac_scalarMul {n : ℕ} (S : Finset (Fin n)) (g : MvPolynomial (Fin n) ℝ)
    (F : CliffordPolynomial n) :
    blockDirac S (polynomialScalarMul g F) =
      polynomialScalarMul g (blockDirac S F) +
        ∑ i ∈ S, euclideanCliffordGenerator i •
          polynomialScalarMul (MvPolynomial.pderiv i g) F := by
  simp only [blockDirac_apply, polynomialPartialDerivative_scalarMul, smul_add,
    Finset.sum_add_distrib, map_sum, map_smul]
  abel

/-! ### Radial factors -/

/-- The squared block radius `r_S² = ∑_{i ∈ S} xᵢ²`. -/
def blockRadiusSq {n : ℕ} (S : Finset (Fin n)) : MvPolynomial (Fin n) ℝ :=
  ∑ i ∈ S, MvPolynomial.X i ^ 2

/-- The radial polynomial `G(r_1², …, r_N²)` of a real polynomial `G` in `N` variables, for
blocks `M_j`. -/
def blockRadial {n N : ℕ} (M : Fin N → Finset (Fin n)) (G : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval (fun j => blockRadiusSq (M j)) G

/-- `∂ᵢ r_S² = 2xᵢ` for `i ∈ S` and `0` otherwise. -/
theorem pderiv_blockRadiusSq {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    MvPolynomial.pderiv i (blockRadiusSq S) =
      if i ∈ S then 2 * MvPolynomial.X i else 0 := by
  classical
  rw [blockRadiusSq, map_sum, Finset.sum_congr rfl fun b _ =>
    (show MvPolynomial.pderiv i (MvPolynomial.X b ^ 2 : MvPolynomial (Fin n) ℝ) =
        if b = i then 2 * MvPolynomial.X i else 0 by
      by_cases hb : b = i
      · subst hb
        simp
      · simp [MvPolynomial.pderiv_X_of_ne hb, hb])]
  simp [Finset.sum_ite_eq']

/-- **The chain rule for radial factors**: for `i ∈ M_j` and disjoint blocks,
`∂ᵢ G(r²) = 2 xᵢ (∂_j G)(r²)`. -/
theorem pderiv_blockRadial {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {i : Fin n} {j : Fin N} (hi : i ∈ M j)
    (G : MvPolynomial (Fin N) ℝ) :
    MvPolynomial.pderiv i (blockRadial M G) =
      2 * MvPolynomial.X i * blockRadial M (MvPolynomial.pderiv j G) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp [blockRadial]
  | add p q hp hq => simp only [blockRadial, map_add] at *; rw [hp, hq]; ring
  | mul_X p l hp =>
      have hil : i ∈ M l ↔ j = l := by
        constructor
        · intro hl
          by_contra hjl
          exact Finset.disjoint_left.mp (hdisj j l hjl) hi hl
        · rintro rfl
          exact hi
      simp only [blockRadial, map_mul, MvPolynomial.aeval_X, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_X, Pi.single_apply, map_add] at *
      rw [hp, pderiv_blockRadiusSq]
      by_cases hjl : j = l
      · subst hjl
        simp [hi]
        ring
      · simp [Ne.symm hjl, (not_congr hil).mpr hjl]
        ring

/-- `r_S² F = −x_S (x_S F)`: `x_S² = −r_S²` with the radius as a scalar polynomial. -/
theorem blockPosition_blockPosition_self_eq_scalarMul {n : ℕ} (S : Finset (Fin n))
    (F : CliffordPolynomial n) :
    blockPosition S (blockPosition S F) = -polynomialScalarMul (blockRadiusSq S) F := by
  rw [blockPosition_blockPosition_self, blockRadiusSq, polynomialScalarMul_sum]
  simp only [polynomialCoordinateMultiplication_eq_scalarMul, ← polynomialScalarMul_mul, sq]

/-- **`∂_{x_j}` on a radial multiple**: for disjoint blocks,
`∂_{x_j}(G(r²) F) = G(r²) ∂_{x_j} F + 2 (∂_j G)(r²) x_j F`. -/
theorem blockDirac_blockRadial_mul {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (j : Fin N) (G : MvPolynomial (Fin N) ℝ)
    (F : CliffordPolynomial n) :
    blockDirac (M j) (polynomialScalarMul (blockRadial M G) F) =
      polynomialScalarMul (blockRadial M G) (blockDirac (M j) F) +
        (2 : ℝ) • polynomialScalarMul (blockRadial M (MvPolynomial.pderiv j G))
          (blockPosition (M j) F) := by
  rw [blockDirac_scalarMul, polynomialScalarMul_blockPosition, blockPosition_apply,
    Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pderiv_blockRadial M hdisj hi, mul_assoc, polynomialScalarMul_mul,
    polynomialScalarMul_mul, ← polynomialCoordinateMultiplication_eq_scalarMul,
    show (2 : MvPolynomial (Fin n) ℝ) = MvPolynomial.C 2 from rfl, polynomialScalarMul_C,
    smul_comm]

/-- `(−g) F = −(g F)`. -/
theorem polynomialScalarMul_neg {n : ℕ} (g : MvPolynomial (Fin n) ℝ) (F : CliffordPolynomial n) :
    polynomialScalarMul (-g) F = -polynomialScalarMul g F := by
  rw [show -g = (-1 : ℝ) • g by simp, polynomialScalarMul_smul]
  exact neg_one_smul ℝ (polynomialScalarMul g F)

/-! ### The block Dirac operators on `x^σ P` -/

/-- A block Dirac operator killing `f` kills `x_T^e f` for a disjoint block `T`. -/
theorem blockDirac_blockPosition_iterate_eq_zero {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) {f : CliffordPolynomial n} (hD : blockDirac S f = 0) (e : ℕ) :
    blockDirac S ((blockPosition T)^[e] f) = 0 := by
  induction e with
  | zero => exact hD
  | succ e ih =>
      rw [Function.iterate_succ_apply', eq_neg_of_add_eq_zero_left
        (blockDirac_blockPosition_anticomm_of_disjoint h _), ih, map_zero, neg_zero]

/-- An eigenfunction of `E_S` stays one, with the same eigenvalue, under `x_T^e` for a disjoint
block `T`. -/
theorem blockEuler_blockPosition_iterate_of_eq_smul {n : ℕ} {S T : Finset (Fin n)}
    (h : Disjoint S T) {c : ℝ} {f : CliffordPolynomial n} (hE : blockEuler S f = c • f)
    (e : ℕ) :
    blockEuler S ((blockPosition T)^[e] f) = c • (blockPosition T)^[e] f := by
  induction e with
  | zero => exact hE
  | succ e ih =>
      rw [Function.iterate_succ_apply', blockEuler_blockPosition_comm h, ih, map_smul]

/-- `∂_{x_j}` kills `x_{l₁}^{e(l₁)} ⋯ f` when it kills `f` and `e_j = 0`. -/
theorem blockDirac_blockPositionProd_eq_zero {n N : ℕ} {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {e : Fin N → ℕ} {j : Fin N}
    (hej : e j = 0) {f : CliffordPolynomial n} (hD : blockDirac (M j) f = 0) :
    ∀ l : List (Fin N), blockDirac (M j) (blockPositionProd M e l f) = 0
  | [] => hD
  | i :: l => by
      rw [blockPositionProd]
      by_cases hij : j = i
      · subst hij
        rw [hej, Function.iterate_zero, id_eq]
        exact blockDirac_blockPositionProd_eq_zero hdisj hej hD l
      · exact blockDirac_blockPosition_iterate_eq_zero (hdisj j i hij)
          (blockDirac_blockPositionProd_eq_zero hdisj hej hD l) _

/-- `E_j (x_{l₁}^{e(l₁)} ⋯ f) = c x_{l₁}^{e(l₁)} ⋯ f` when `E_j f = c f` and `e_j = 0`. -/
theorem blockEuler_blockPositionProd_of_eq_smul {n N : ℕ} {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {e : Fin N → ℕ} {j : Fin N}
    (hej : e j = 0) {c : ℝ} {f : CliffordPolynomial n} (hE : blockEuler (M j) f = c • f) :
    ∀ l : List (Fin N),
      blockEuler (M j) (blockPositionProd M e l f) = c • blockPositionProd M e l f
  | [] => hE
  | i :: l => by
      rw [blockPositionProd]
      by_cases hij : j = i
      · subst hij
        rw [hej, Function.iterate_zero, id_eq]
        exact blockEuler_blockPositionProd_of_eq_smul hdisj hej hE l
      · exact blockEuler_blockPosition_iterate_of_eq_smul (hdisj j i hij)
          (blockEuler_blockPositionProd_of_eq_smul hdisj hej hE l) _

/-- The sign exponent `σ_1 + ⋯ + σ_{j−1}` of the rule (2.8) ([DSS92, II.2.3.4, (2.8),
p. 238]). -/
def blockSignExponent {N : ℕ} (s : Fin N → Bool) (j : Fin N) : ℕ :=
  ∑ i ∈ Finset.univ.filter (· < j), (s i).toNat

/-- The sign exponent does not see `σ_j`. -/
theorem blockSignExponent_update_self {N : ℕ} (s : Fin N → Bool) (j : Fin N) (b : Bool) :
    blockSignExponent (Function.update s j b) j = blockSignExponent s j := by
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.mem_filter.mp hi).2.ne]

/-- **The sign rule (2.8) for `σ_j = 0`** ([DSS92, II.2.3.4, (2.8), p. 238]):
`x_j (x^σ f) = (−1)^{σ_1 + ⋯ + σ_{j−1}} x^{σ + e_j} f`. -/
theorem blockPosition_blockPositionMonomial_of_false {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {s : Fin N → Bool} {j : Fin N}
    (hs : s j = false) (f : CliffordPolynomial n) :
    blockPosition (M j) (blockPositionMonomial M s f) =
      ((-1 : ℝ) ^ blockSignExponent s j) •
        blockPositionMonomial M (Function.update s j true) f := by
  rw [blockPositionMonomial, blockPosition_blockPositionProd_finRange M hdisj,
    blockPositionMonomial, blockSignExponent]
  congr 2
  funext i
  by_cases hij : i = j
  · subst hij
    simp [hs]
  · simp [Function.update_of_ne hij]

/-- For `σ_j = 1`, `x^σ f = (−1)^{σ_1 + ⋯ + σ_{j−1}} x_j (x^{σ − e_j} f)`. -/
theorem blockPositionMonomial_of_true {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {s : Fin N → Bool} {j : Fin N}
    (hs : s j = true) (f : CliffordPolynomial n) :
    blockPositionMonomial M s f =
      ((-1 : ℝ) ^ blockSignExponent s j) •
        blockPosition (M j) (blockPositionMonomial M (Function.update s j false) f) := by
  rw [blockPosition_blockPositionMonomial_of_false M hdisj (Function.update_self ..),
    blockSignExponent_update_self, Function.update_idem, smul_smul, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_smul]
  conv_lhs => rw [← Function.update_eq_self j s, hs]

/-- **`x_j` on `x^σ P`** for `σ_j = 1`: `x_j (x^σ f) = −(−1)^{σ_1 + ⋯ + σ_{j−1}} r_j² x^{σ − e_j} f`
([DSS92, II.2.3.4, p. 239], `ω_j^{σ_j + 1} = (−1)^{σ_j} ω_j^{τ_j}`). -/
theorem blockPosition_blockPositionMonomial_of_true {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {s : Fin N → Bool} {j : Fin N}
    (hs : s j = true) (f : CliffordPolynomial n) :
    blockPosition (M j) (blockPositionMonomial M s f) =
      -((-1 : ℝ) ^ blockSignExponent s j) •
        polynomialScalarMul (blockRadiusSq (M j))
          (blockPositionMonomial M (Function.update s j false) f) := by
  rw [blockPositionMonomial_of_true M hdisj hs, map_smul,
    blockPosition_blockPosition_self_eq_scalarMul]
  module

/-- **`∂_{x_j}` on `x^σ P`** ([DSS92, II.2.3.4, p. 239], `∂_{x_j} = ω_j(∂_{r_j} + Γ_{ω_j}/r_j)`
on `M^σ_{(k)}`): for `P` with `∂_{x_i} P = 0` and `E_i P = k_i P` for every block,
`∂_{x_j}(x^σ P) = 0` if `σ_j = 0` and
`∂_{x_j}(x^σ P) = −(−1)^{σ_1 + ⋯ + σ_{j−1}} (2k_j + m_j) x^{σ − e_j} P` if `σ_j = 1`. -/
theorem blockDirac_blockPositionMonomial {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (s : Fin N → Bool) (j : Fin N) :
    blockDirac (M j) (blockPositionMonomial M s P) =
      if s j then
        -((-1 : ℝ) ^ blockSignExponent s j * (2 * k j + (M j).card)) •
          blockPositionMonomial M (Function.update s j false) P
      else 0 := by
  cases hs : s j
  · exact blockDirac_blockPositionProd_eq_zero hdisj (by simp [hs]) (hD j) _
  · simp only [↓reduceIte]
    have hD' : blockDirac (M j) (blockPositionMonomial M (Function.update s j false) P) = 0 :=
      blockDirac_blockPositionProd_eq_zero hdisj (by simp) (hD j) _
    have hE' := blockEuler_blockPositionProd_of_eq_smul (M := M) hdisj
      (e := fun i => (Function.update s j false i).toNat) (by simp) (hE j) (List.finRange N)
    rw [blockPositionMonomial_of_true M hdisj hs, map_smul,
      eq_sub_of_add_eq (blockDirac_blockPosition_anticomm (M j) _), hD', map_zero, sub_zero]
    rw [blockPositionMonomial] at hD' ⊢
    rw [hE']
    module

/-! ### The Laurent equations -/

/-- The coefficient of `x^{σ ± e_j} P` in `∂_{x_j}(G(r²) x^σ P)`, as a polynomial in
`s_j = r_j²`: `−((2k_j + m_j) G + 2 s_j ∂_j G)` for `σ_j = 1` and `2 ∂_j G` for `σ_j = 0`
([DSS92, II.2.3.4, p. 239]: `(∂_{r_j} + (1/r_j)((−1)^{σ_j+1} k_j + σ_j (m_j − 1)))` on
`r_j^{σ_j + k_j} G(r_j²)`). -/
def polyaxialLaurentCoeff {n N : ℕ} (M : Fin N → Finset (Fin n)) (k : Fin N → ℕ) (j : Fin N)
    (b : Bool) (G : MvPolynomial (Fin N) ℝ) : MvPolynomial (Fin N) ℝ :=
  if b then -((2 * k j + (M j).card : ℝ) • G + (2 : ℝ) • (MvPolynomial.X j *
    MvPolynomial.pderiv j G)) else (2 : ℝ) • MvPolynomial.pderiv j G

/-- **`∂_{x_j}` on a building block `G(r²) x^σ P`** ([DSS92, II.2.3.4, p. 239]):
`∂_{x_j}(G(r²) x^σ P) = (−1)^{σ_1 + ⋯ + σ_{j−1}} c_j(G)(r²) x^{σ ± e_j} P` with `c_j` the
`polyaxialLaurentCoeff` of `σ_j`, for `P` separately monogenic of degree `(k)`. -/
theorem blockDirac_blockRadial_blockPositionMonomial {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (G : MvPolynomial (Fin N) ℝ)
    (s : Fin N → Bool) (j : Fin N) :
    blockDirac (M j) (polynomialScalarMul (blockRadial M G) (blockPositionMonomial M s P)) =
      ((-1 : ℝ) ^ blockSignExponent s j) •
        polynomialScalarMul (blockRadial M (polyaxialLaurentCoeff M k j (s j) G))
          (blockPositionMonomial M (Function.update s j (!s j)) P) := by
  have hX : blockRadial M (MvPolynomial.X j) = blockRadiusSq (M j) := by
    simp [blockRadial]
  rw [blockDirac_blockRadial_mul M hdisj, blockDirac_blockPositionMonomial M hdisj k hD hE]
  cases hs : s j
  · rw [blockPosition_blockPositionMonomial_of_false M hdisj hs]
    simp only [Bool.false_eq_true, ↓reduceIte, map_zero, Bool.not_false, polyaxialLaurentCoeff,
      zero_add, blockRadial, map_smul]
    rw [← blockRadial, polynomialScalarMul_smul, LinearMap.map_smul_of_tower, smul_comm]
  · rw [blockPosition_blockPositionMonomial_of_true M hdisj hs]
    simp only [↓reduceIte, Bool.not_true, polyaxialLaurentCoeff]
    simp only [blockRadial, map_neg, map_add, map_smul, map_mul] at hX ⊢
    rw [hX, mul_comm (blockRadiusSq (M j)), polynomialScalarMul_neg, polynomialScalarMul_add,
      polynomialScalarMul_smul, polynomialScalarMul_smul, polynomialScalarMul_mul,
      LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
    module

/-- The flip `σ ↦ σ ± e_j` of the `j`-th entry, an involution of `{0, 1}ᴺ`. -/
def blockFlip {N : ℕ} (j : Fin N) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm (fun s => Function.update s j (!s j)) fun s => by simp

/-- `σ ↦ σ ± e_j`, unfolding the definition. -/
theorem blockFlip_apply {N : ℕ} (j : Fin N) (s : Fin N → Bool) :
    blockFlip j s = Function.update s j (!s j) := rfl

/-- **The Laurent polynomial of order `(k)`** at `τ ∈ {0, 1}ᴺ`:
`B_τ = ∑_j (−1)^{τ_1 + ⋯ + τ_{j−1}} c_j(G_{τ ± e_j})`, the coefficient of `x^τ P` in
`∂ₓ ∑_σ G_σ(r²) x^σ P` ([DSS92, II.2.3.4, p. 239, the bracket `B_σ`; (2.9)]). -/
def polyaxialLaurentPoly {n N : ℕ} (M : Fin N → Finset (Fin n)) (k : Fin N → ℕ)
    (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ) (t : Fin N → Bool) :
    MvPolynomial (Fin N) ℝ :=
  ∑ j, ((-1 : ℝ) ^ blockSignExponent t j) •
    polyaxialLaurentCoeff M k j (!t j) (G (Function.update t j (!t j)))

/-- **The Laurent equations of order `(k)`, as an identity** ([DSS92, II.2.3.4, pp. 238–239]):
for a splitting of the coordinates into disjoint blocks, `P` separately monogenic and
homogeneous of degree `k_j` in each block, and radial factors `G_σ(r_1², …, r_N²)`,

`∂ₓ ∑_σ G_σ(r²) x^σ P = ∑_τ B_τ(r²) x^τ P`,

`B_τ = polyaxialLaurentPoly M k G τ`. -/
theorem polynomialDirac_polyaxialSum {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hcover : ∀ i, ∃ j, i ∈ M j)
    (k : Fin N → ℕ) {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ) :
    polynomialDirac (∑ s, polynomialScalarMul (blockRadial M (G s))
        (blockPositionMonomial M s P)) =
      ∑ t, polynomialScalarMul (blockRadial M (polyaxialLaurentPoly M k G t))
        (blockPositionMonomial M t P) := by
  rw [polynomialDirac_eq_sum_blockDirac M hdisj hcover]
  simp only [map_sum, blockDirac_blockRadial_blockPositionMonomial M hdisj k hD hE]
  have hre : ∀ j : Fin N, (∑ s, ((-1 : ℝ) ^ blockSignExponent s j) •
      polynomialScalarMul (blockRadial M (polyaxialLaurentCoeff M k j (s j) (G s)))
        (blockPositionMonomial M (Function.update s j (!s j)) P)) =
      ∑ t, ((-1 : ℝ) ^ blockSignExponent t j) •
        polynomialScalarMul (blockRadial M (polyaxialLaurentCoeff M k j (!t j)
          (G (Function.update t j (!t j))))) (blockPositionMonomial M t P) := by
    intro j
    refine Fintype.sum_equiv (blockFlip j) _ _ fun s => ?_
    simp only [blockFlip_apply, blockSignExponent_update_self, Function.update_self,
      Bool.not_not, Function.update_idem, Function.update_eq_self]
  rw [Finset.sum_congr rfl fun j _ => hre j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [polyaxialLaurentPoly, blockRadial, map_sum, map_smul]
  rw [polynomialScalarMul_sum]
  simp only [polynomialScalarMul_smul]

/-- **The Laurent equations are sufficient** ([DSS92, II.2.3.4, (2.9), p. 239]): if
`B_τ = 0` for every `τ ∈ {0, 1}ᴺ`, then `∑_σ G_σ(r²) x^σ P` is monogenic. -/
theorem polynomialMonogenic_polyaxialSum {n N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hcover : ∀ i, ∃ j, i ∈ M j)
    (k : Fin N → ℕ) {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (G : (Fin N → Bool) → MvPolynomial (Fin N) ℝ)
    (hG : ∀ t, polyaxialLaurentPoly M k G t = 0) :
    PolynomialMonogenic (∑ s, polynomialScalarMul (blockRadial M (G s))
        (blockPositionMonomial M s P)) := by
  rw [PolynomialMonogenic, polynomialDirac_polyaxialSum M hdisj hcover k hD hE]
  simp [hG, blockRadial, polynomialScalarMul_zero]

/-! ### The special cases of §2.4 -/

/-- **The biaxial Laurent equations** ([DSS92, II.2.4.1, p. 240]): for two blocks of sizes
`m₁ = #M₁`, `m₂ = #M₂`, degrees `(k, l)` and building blocks `G_{σ₁σ₂}(s₁, s₂)`,
`sⱼ = rⱼ²`, the four Laurent polynomials are, up to sign,

* `(2k + m₁) G₁₀ + 2s₁ ∂₁G₁₀ + (2l + m₂) G₀₁ + 2s₂ ∂₂G₀₁` at `τ = (0, 0)`,
* `−2∂₁G₀₁ + 2∂₂G₁₀` at `τ = (1, 1)`,
* `(2k + m₁) G₁₁ + 2s₁ ∂₁G₁₁ − 2∂₂G₀₀` at `τ = (0, 1)`,
* `−2∂₁G₀₀ − (2l + m₂) G₁₁ − 2s₂ ∂₂G₁₁` at `τ = (1, 0)`,

the source's two systems for `A_{kl}^{σ₁σ₂}(r) = r₁^{σ₁+k} r₂^{σ₂+l} G_{σ₁σ₂}(r₁², r₂²)`, in its
order. -/
theorem polyaxialLaurentPoly_biaxial {n : ℕ} (M : Fin 2 → Finset (Fin n)) (k : Fin 2 → ℕ)
    (G : Bool → Bool → MvPolynomial (Fin 2) ℝ) :
    -polyaxialLaurentPoly M k (fun s => G (s 0) (s 1)) ![false, false] =
        (2 * k 0 + (M 0).card : ℝ) • G true false +
            (2 : ℝ) • (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (G true false)) +
          ((2 * k 1 + (M 1).card : ℝ) • G false true +
            (2 : ℝ) • (MvPolynomial.X 1 * MvPolynomial.pderiv 1 (G false true))) ∧
      -polyaxialLaurentPoly M k (fun s => G (s 0) (s 1)) ![true, true] =
        -((2 : ℝ) • MvPolynomial.pderiv 0 (G false true)) +
          (2 : ℝ) • MvPolynomial.pderiv 1 (G true false) ∧
      -polyaxialLaurentPoly M k (fun s => G (s 0) (s 1)) ![false, true] =
        (2 * k 0 + (M 0).card : ℝ) • G true true +
            (2 : ℝ) • (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (G true true)) -
          (2 : ℝ) • MvPolynomial.pderiv 1 (G false false) ∧
      -polyaxialLaurentPoly M k (fun s => G (s 0) (s 1)) ![true, false] =
        -((2 : ℝ) • MvPolynomial.pderiv 0 (G false false)) -
          ((2 * k 1 + (M 1).card : ℝ) • G true true +
            (2 : ℝ) • (MvPolynomial.X 1 * MvPolynomial.pderiv 1 (G true true))) := by
  have h1 : ∀ t : Fin 2 → Bool, blockSignExponent t 1 = (t 0).toNat := by
    intro t
    simp [blockSignExponent, Finset.sum_filter]
  simp only [polyaxialLaurentPoly, Fin.sum_univ_two, h1, polyaxialLaurentCoeff]
  simp [blockSignExponent]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> abel

/-- **No axial monogenics of positive degree** ([DSS92, II.2.4.2, (2.11), p. 241]): on a block
with one coordinate (`m_j = 1`, the sphere `S⁰`), a polynomial `P` with `∂_{x_j} P = 0` and
`E_j P = k P` for `k > 0` is zero, the source's `M⁺_k = {0}` for `k > 0`.  So for an axial block
only the degree `k_j = 0` contributes to the Laurent equations, as in (2.12)–(2.13). -/
theorem eq_zero_of_blockDirac_eq_zero_of_card_eq_one {n k : ℕ} {S : Finset (Fin n)}
    (hS : S.card = 1) (hk : 0 < k) {P : CliffordPolynomial n} (hD : blockDirac S P = 0)
    (hE : blockEuler S P = (k : ℝ) • P) : P = 0 := by
  obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hS
  rw [blockDirac_apply, Finset.sum_singleton] at hD
  have hd : polynomialPartialDerivative i P = 0 := by
    have h := congrArg (euclideanCliffordGenerator i • ·) hD
    simp only [smul_smul, euclideanCliffordGenerator_sq, smul_zero] at h
    rwa [neg_one_smul, neg_eq_zero] at h
  rw [blockEuler_apply, Finset.sum_singleton, hd, map_zero] at hE
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  exact (smul_eq_zero.mp hE.symm).resolve_left hk'

end CliffordAnalysis
