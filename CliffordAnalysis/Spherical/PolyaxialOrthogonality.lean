/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.PolyaxialLaurent
import CliffordAnalysis.Spherical.SphereIntegral

/-!
# Orthogonality of the separately spherical monogenics on `S^{a−1} × S^{b−1}`

[DSS92, II.2.1–2.2, pp. 229–235] splits `ℝᵐ = ℝ^{m₁} × ⋯ × ℝ^{m_n}` into blocks with vector
variables `x_j = r_j ω_j`, takes the product of spheres `S = ∏ⱼ S^{m_j−1}` with
`dΣ(ω) = ∏ⱼ dΣ(ω_j)` and the inner product `(f, g) = ∫_S f̄(ω) g(ω) dΣ(ω)` of `L₂(S; V)`
(p. 230), and calls `M⁺_{(k)}` the inner separately spherical monogenic polynomials of degree
`(k)`: `∂_{x_j} P = 0` and `P` homogeneous of degree `k_j` in `x_j`, for every `j` (p. 231).
With `ω^σ = ω_1^{σ_1} ⋯ ω_n^{σ_n}`, `σ ∈ {0, 1}ⁿ`, it puts `M^σ_{(k)} = {ω^σ P(ω)}` and
`M_{(k)} = ∑_σ ⊕ M^σ_{(k)}` (p. 231), and Theorem 2.2.1 (printed "Theorem 1.2.1", pp. 232–234)
decomposes `L₂(S; V)` into the `M_{(k)}`; Remarks 2.2.2 (printed "Remarks 1.2.2", pp. 234–235)
record that the `M^σ_{(k)}` are mutually orthogonal and that `Π_{(k)} ⊥ Π_{(l)}` for
`(k) ≠ (l)`. This file proves that orthogonality, and the directness of `∑_σ M^σ_{(k)}` that
[DSS92, II.2.3.4, p. 239] uses, for blocks given as in `Polynomial/Polyaxial.lean`
(`blockDirac`, `blockEuler`, `blockPositionMonomial`).

## Main results

* `hermiteInner_blockDirac_sub_blockPosition` — **`∂_{x_S} − x_S` is adjoint to `∂_{x_S}`** for
  the Gaussian inner product `hermiteInner` on `ℝⁿ`, for every block `S`; hence `x_S A ⊥ B` when
  `∂_{x_S}` kills `A` and `B` (`hermiteInner_blockPosition_left_eq_zero`), and block eigenvectors
  of `E_S` with different eigenvalues are orthogonal (`hermiteInner_eq_zero_of_blockEuler_ne`).
* `hermiteInner_blockPositionMonomial_eq_zero` — **the polynomial form, for any number of
  blocks**: for `P ∈ M⁺_{(k)}`, `Q ∈ M⁺_{(l)}`, `⟨x^σ P, x^τ Q⟩ = 0` unless `σ = τ` and
  `(k) = (l)`; with the definiteness of the Gaussian pairing
  (`eq_zero_of_cliffordScalarCoord_hermiteInner_self`), `x^σ P = x^τ Q` with `σ ≠ τ` forces
  `x^σ P = 0` (`blockPositionMonomial_eq_zero_of_eq`).
* `cliffordPolynomialRealize_blockScale_of_blockEuler` — an eigenvector of `E_S` with eigenvalue
  `d` is homogeneous of degree `d` in the block: `F(t x_S, x_{Sᶜ}) = t^d F(x)`;
  `blockEuler_blockPositionMonomial` — `x^σ P` has degree `k_j + σ_j` in `x_j`.
* `measurePreserving_appendMeasurableEquiv`, `hermiteInner_eq_smul_biSphereInner` — for
  `ℝ^{a+b} = ℝ^a × ℝ^b` (`twoBlocks`), **the Gaussian pairing of polynomials homogeneous in
  each block is a positive multiple of the pairing on `S = S^{a−1} × S^{b−1}`**
  (`biSphereInner`, for the product `biSphereMeasure` of the surface measures): Fubini, and the
  polar formula `integral_gaussian_smul_homogeneous` in each block.
* `biSphereInner_blockPositionMonomial_eq_zero` — **`M^σ_{(k)} ⊥ M^τ_{(l)}` in `L₂(S; V)`**
  unless `σ = τ` and `(k) = (l)` ([DSS92, II.2.2, Theorem 2.2.1, Remarks 2.2.2 (1)]);
  `biSphereInner_sum_blockPositionMonomial_eq_zero` — **`M_{(k)} ⊥ M_{(l)}` for
  `(k) ≠ (l)`** (Remarks 2.2.2 (2)); `biSphereRestrict_blockPositionMonomial_eq_zero_of_eq` —
  **`M^σ_{(k)} ∩ M^τ_{(l)} = {0}`** on `S` for `σ ≠ τ`, from the definiteness of the pairing on
  restrictions of polynomials (`biSphereRestrict_eq_zero_of_biSphereInner_self`).

## Conventions and deviations

`V` is `Cl_{0,m}` itself, real, where the source allows a spinor space or a sum of them over
`ℝ_{0,m} ⊗ ℂ`; the pairing is Clifford-valued and integrated coordinatewise, as `sphereInner`.
`ω^σ P(ω)` is the restriction to `S` of the polynomial `x^σ P` (`x_j = ω_j` on `S`).
Homogeneity of degree `k_j` in `x_j` is `E_j P = k_j P` for the block Euler operator, as in
`Polynomial/PolyaxialLaurent.lean`; `cliffordPolynomialRealize_blockScale_of_blockEuler` turns it
into homogeneity of the realization. The statements on `S` are for two blocks (`ℝ^{a+b}`,
`a, b ≥ 1`, the source's `n = 2`, the case its proof of Theorem 2.2.1 writes out); the
polynomial statements hold for any number of disjoint blocks. The source reads orthogonality off
the projections `P^σ_{(k)}` and their kernels `C⁺_{m_j,k_j}` ((2.2)–(2.3), p. 232); here it comes
from the Gaussian pairing, where `∂_{x_j} − x_j` is adjoint to `∂_{x_j}`, and the bridge to `S`.

## What is not here

The decomposition `f = ∑_{(k)} Π_{(k)} f` of Theorem 2.2.1, the completeness of the `M_{(k)}` in
`L₂(S; V)`, is `Spherical/PolyaxialCompleteness.lean` for two blocks and
`Spherical/PolyaxialHilbertSum.lean` for any number; the integral representation (2.2)–(2.5) of the
projections `P^σ_{(k)}`, `Π_{(k)}` is not formalized here. Lemma 2.3.1 (`L₂(Ω; V) = ∑ Π_{(k)}`),
Lemma 2.3.2 (`Π_{(k)}` commuting with `∂_{r_j}`, `R_j`, `Γ_{ω_j}`, `Ω_j`) and Theorem 2.3.3 (the
locally uniformly convergent Laurent expansion of a polyaxially monogenic function, pp. 235–238) are
built on those projections and are not formalized.

See the reference key in `references.md`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The Gaussian pairing, one block at a time -/

/-- Realization turns coordinate multiplication into multiplication by the coordinate. -/
private theorem realize_coordMul (i : Fin n) (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialCoordinateMultiplication i P) x =
      x i • cliffordPolynomialRealize n P x := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl,
        polynomialCoordinateMultiplication_tmul, cliffordPolynomialRealize_tmul,
        cliffordPolynomialRealize_tmul, MvPolynomial.eval_mul, MvPolynomial.eval_X, mul_smul]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ, smul_add]

/-- Conjugating `(∂_{x_S} − x_S) P` pointwise, one coordinate of the block at a time. -/
theorem cliffordConj_realize_blockDirac_sub_blockPosition (S : Finset (Fin n))
    (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordConj (cliffordPolynomialRealize n (blockDirac S P - blockPosition S P) x) =
      ∑ i ∈ S, (-(cliffordConj (cliffordPolynomialRealize n (polynomialPartialDerivative i P) x) *
          euclideanCliffordGenerator i) +
        x i • (cliffordConj (cliffordPolynomialRealize n P x) * euclideanCliffordGenerator i)) := by
  rw [blockDirac_apply, blockPosition_apply, ← Finset.sum_sub_distrib, map_sum,
    Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, Pi.sub_apply, cliffordPolynomialRealize_clifford_smul,
    cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, Pi.smul_apply, realize_coordMul,
    smul_eq_mul, smul_eq_mul, map_sub, cliffordConj_mul, cliffordConj_mul, cliffordConj_generator,
    map_smul, mul_neg, mul_neg, smul_mul_assoc, sub_eq_add_neg, neg_neg]

/-- The integrand of `⟨(∂_{x_S} − x_S) P, Q⟩`, one coordinate of the block at a time. -/
theorem gaussianTerm_blockDirac_sub_blockPosition (S : Finset (Fin n))
    (P Q : CliffordPolynomial n) :
    gaussianTerm 1 (blockDirac S P - blockPosition S P) 1 Q =
      fun x => ∑ i ∈ S, (-gaussianTerm 1 (polynomialPartialDerivative i P)
          (euclideanCliffordGenerator i) Q x +
        gaussianTerm (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x) := by
  funext x
  simp only [gaussianTerm, cliffordConj_realize_blockDirac_sub_blockPosition, map_one,
    MvPolynomial.eval_X, one_smul, mul_one, Finset.sum_mul, add_mul, neg_mul, smul_mul_assoc,
    Finset.smul_sum, smul_add, smul_neg, map_sum, map_add, map_neg]

/-- The integrand of `⟨P, ∂_{x_S} Q⟩`, one coordinate of the block at a time. -/
theorem gaussianTerm_blockDirac_right (S : Finset (Fin n)) (P Q : CliffordPolynomial n) :
    gaussianTerm 1 P 1 (blockDirac S Q) =
      fun x => ∑ i ∈ S, gaussianTerm 1 P (euclideanCliffordGenerator i)
        (polynomialPartialDerivative i Q) x := by
  funext x
  simp only [gaussianTerm, blockDirac_apply, map_sum, Finset.sum_apply,
    cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul, map_one, one_smul,
    mul_one, Finset.mul_sum, mul_assoc, Finset.smul_sum]

/-- **`∂_{x_S} − x_S` is adjoint to `∂_{x_S}`** for the Gaussian inner product, for every block
`S` of coordinates: `⟨(∂_{x_S} − x_S) P, Q⟩ = ⟨P, ∂_{x_S} Q⟩`.  For `S` all coordinates this is
`hermiteInner_dirac_sub_position`; the proof is the same integration by parts, coordinate by
coordinate. -/
theorem hermiteInner_blockDirac_sub_blockPosition (S : Finset (Fin n))
    (P Q : CliffordPolynomial n) :
    hermiteInner (blockDirac S P - blockPosition S P) Q = hermiteInner P (blockDirac S Q) := by
  rw [hermiteInner_eq, hermiteInner_eq, gaussianTerm_blockDirac_sub_blockPosition,
    gaussianTerm_blockDirac_right]
  congr 1
  rw [integral_finsetSum (f := fun i x => -gaussianTerm 1 (polynomialPartialDerivative i P)
      (euclideanCliffordGenerator i) Q x +
        gaussianTerm (MvPolynomial.X i) P (euclideanCliffordGenerator i) Q x) _ fun i _ =>
      ((integrable_gaussianTerm _ _ _ _).neg.add (integrable_gaussianTerm _ _ _ _)),
    integral_finsetSum (f := fun i x => gaussianTerm 1 P (euclideanCliffordGenerator i)
      (polynomialPartialDerivative i Q) x) _ fun i _ => integrable_gaussianTerm _ _ _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA : Integrable fun x => -gaussianTerm 1 (polynomialPartialDerivative i P)
      (euclideanCliffordGenerator i) Q x := (integrable_gaussianTerm _ _ _ _).neg
  rw [integral_add hA (integrable_gaussianTerm _ _ _ _), integral_neg,
    integral_gaussianTerm_partial]
  abel

/-- **`x_S` across the Gaussian pairing**: `⟨x_S P, Q⟩ = ⟨∂_{x_S} P, Q⟩ − ⟨P, ∂_{x_S} Q⟩`. -/
theorem hermiteInner_blockPosition_left (S : Finset (Fin n)) (P Q : CliffordPolynomial n) :
    hermiteInner (blockPosition S P) Q =
      hermiteInner (blockDirac S P) Q - hermiteInner P (blockDirac S Q) := by
  have hsub : hermiteInner (blockDirac S P - blockPosition S P) Q =
      hermiteInner (blockDirac S P) Q - hermiteInner (blockPosition S P) Q := by
    rw [← cliffordConj_hermiteInner Q, hermiteInner_sub_right, map_sub, cliffordConj_hermiteInner,
      cliffordConj_hermiteInner]
  rw [← hermiteInner_blockDirac_sub_blockPosition, hsub, sub_sub_cancel]

/-- **`x_S A ⊥ B`** for the Gaussian pairing when `∂_{x_S}` kills `A` and `B`. -/
theorem hermiteInner_blockPosition_left_eq_zero (S : Finset (Fin n)) {A B : CliffordPolynomial n}
    (hA : blockDirac S A = 0) (hB : blockDirac S B = 0) :
    hermiteInner (blockPosition S A) B = 0 := by
  rw [hermiteInner_blockPosition_left, hA, hB, ← cliffordConj_hermiteInner B 0,
    hermiteInner_zero_right, hermiteInner_zero_right, map_zero, sub_zero]

/-- `⟨x_S A, x_S B⟩ = (2b + #S) ⟨A, B⟩` when `∂_{x_S}` kills `A` and `B` and `E_S B = b B`. -/
theorem hermiteInner_blockPosition_blockPosition (S : Finset (Fin n))
    {A B : CliffordPolynomial n} {b : ℝ} (hA : blockDirac S A = 0) (hB : blockDirac S B = 0)
    (hEB : blockEuler S B = b • B) :
    hermiteInner (blockPosition S A) (blockPosition S B) =
      (2 * b + S.card) • hermiteInner A B := by
  have hDX : blockDirac S (blockPosition S B) = -((2 * b + S.card) • B) := by
    have h := blockDirac_blockPosition_anticomm S B
    rw [hB, map_zero, add_zero, hEB, smul_smul] at h
    rw [h]
    module
  rw [hermiteInner_blockPosition_left, hA, hDX, hermiteInner_neg_right, hermiteInner_smul_right,
    ← cliffordConj_hermiteInner (blockPosition S B) 0, hermiteInner_zero_right, map_zero,
    zero_sub, neg_neg]

/-- **Different degrees in one block are orthogonal**: if `∂_{x_S}` kills `A` and `B`,
`E_S A = a A` and `E_S B = b B` with `a ≠ b`, then `⟨A, B⟩ = 0`.  As in
`hermiteInner_eq_zero_of_ne`, `⟨x_S A, x_S B⟩` is `(2b + #S) ⟨A, B⟩` from one side and
`(2a + #S) ⟨A, B⟩` from the other. -/
theorem hermiteInner_eq_zero_of_blockEuler_ne (S : Finset (Fin n)) {A B : CliffordPolynomial n}
    {a b : ℝ} (hA : blockDirac S A = 0) (hB : blockDirac S B = 0)
    (hEA : blockEuler S A = a • A) (hEB : blockEuler S B = b • B) (hab : a ≠ b) :
    hermiteInner A B = 0 := by
  have h1 := hermiteInner_blockPosition_blockPosition S hA hB hEB
  have h2 := congrArg cliffordConj (hermiteInner_blockPosition_blockPosition S hB hA hEA)
  rw [cliffordConj_hermiteInner, map_smul, cliffordConj_hermiteInner] at h2
  have h3 : ((2 * b + S.card) - (2 * a + S.card)) • hermiteInner A B = 0 := by
    rw [sub_smul, ← h1, ← h2, sub_self]
  exact (smul_eq_zero.mp h3).resolve_left fun h => hab (by linarith)

/-- With the hypotheses of `hermiteInner_eq_zero_of_blockEuler_ne`, `⟨x_S A, x_S B⟩ = 0`. -/
theorem hermiteInner_blockPosition_eq_zero_of_blockEuler_ne (S : Finset (Fin n))
    {A B : CliffordPolynomial n} {a b : ℝ} (hA : blockDirac S A = 0) (hB : blockDirac S B = 0)
    (hEA : blockEuler S A = a • A) (hEB : blockEuler S B = b • B) (hab : a ≠ b) :
    hermiteInner (blockPosition S A) (blockPosition S B) = 0 := by
  rw [hermiteInner_blockPosition_blockPosition S hA hB hEB,
    hermiteInner_eq_zero_of_blockEuler_ne S hA hB hEA hEB hab, smul_zero]

/-! ## The pieces `x^σ M⁺_{(k)}` are orthogonal for the Gaussian pairing -/

section Pieces

variable {N : ℕ} (M : Fin N → Finset (Fin n))

/-- `∂_{x_j}` kills `x^σ P` when `σ_j = 0` and `∂_{x_j} P = 0`. -/
private theorem blockDirac_monomial_of_false (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    {P : CliffordPolynomial n} {s : Fin N → Bool} {j : Fin N} (hs : s j = false)
    (hD : blockDirac (M j) P = 0) :
    blockDirac (M j) (blockPositionMonomial M s P) = 0 :=
  blockDirac_blockPositionProd_eq_zero hdisj (by simp [hs]) hD _

/-- `E_j (x^σ P) = k_j x^σ P` when `σ_j = 0` and `E_j P = k_j P`. -/
private theorem blockEuler_monomial_of_false (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j'))
    {P : CliffordPolynomial n} {s : Fin N → Bool} {j : Fin N} (hs : s j = false) {c : ℝ}
    (hE : blockEuler (M j) P = c • P) :
    blockEuler (M j) (blockPositionMonomial M s P) = c • blockPositionMonomial M s P :=
  blockEuler_blockPositionProd_of_eq_smul (e := fun i => (s i).toNat) hdisj (by simp [hs]) hE _

/-- One direction of the case `σ ≠ τ`: `⟨x^σ P, x^τ Q⟩ = 0` when `σ_j = 1`, `τ_j = 0`. -/
private theorem hermiteInner_monomial_eq_zero_of_true_false
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {P Q : CliffordPolynomial n}
    {s t : Fin N → Bool} {j : Fin N} (hs : s j = true) (ht : t j = false)
    (hP : blockDirac (M j) P = 0) (hQ : blockDirac (M j) Q = 0) :
    hermiteInner (blockPositionMonomial M s P) (blockPositionMonomial M t Q) = 0 := by
  rw [blockPositionMonomial_of_true M hdisj hs, hermiteInner_smul_left,
    hermiteInner_blockPosition_left_eq_zero (M j)
      (blockDirac_monomial_of_false M hdisj (Function.update_self ..) hP)
      (blockDirac_monomial_of_false M hdisj ht hQ), smul_zero]

/-- **The pieces `M^σ_{(k)}` are mutually orthogonal for the Gaussian pairing** (the polynomial
form of [DSS92, II.2.2, Remarks 2.2.2 (1), p. 234], printed "Remarks 1.2.2"): for disjoint blocks
`M_j`, `P` and `Q` separately monogenic of degrees `(k)` and `(l)` (`∂_{x_j} P = 0`,
`E_j P = k_j P`, and the same for `Q`, `l`), and `σ, τ ∈ {0, 1}ᴺ`,
`⟨x^σ P, x^τ Q⟩ = 0` unless `σ = τ` and `(k) = (l)`. -/
theorem hermiteInner_blockPositionMonomial_eq_zero
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {k l : Fin N → ℕ}
    {P Q : CliffordPolynomial n} (hPD : ∀ j, blockDirac (M j) P = 0)
    (hPE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (hQD : ∀ j, blockDirac (M j) Q = 0)
    (hQE : ∀ j, blockEuler (M j) Q = (l j : ℝ) • Q) {s t : Fin N → Bool}
    (h : s ≠ t ∨ k ≠ l) :
    hermiteInner (blockPositionMonomial M s P) (blockPositionMonomial M t Q) = 0 := by
  by_cases hst : s = t
  · subst hst
    have hkl : k ≠ l := h.resolve_left (not_not.mpr rfl)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hkl
    have hj' : (k j : ℝ) ≠ l j := by exact_mod_cast hj
    cases hs : s j
    · exact hermiteInner_eq_zero_of_blockEuler_ne (M j)
        (blockDirac_monomial_of_false M hdisj hs (hPD j))
        (blockDirac_monomial_of_false M hdisj hs (hQD j))
        (blockEuler_monomial_of_false M hdisj hs (hPE j))
        (blockEuler_monomial_of_false M hdisj hs (hQE j)) hj'
    · rw [blockPositionMonomial_of_true M hdisj hs P, blockPositionMonomial_of_true M hdisj hs Q,
        hermiteInner_smul_left, hermiteInner_smul_right,
        hermiteInner_blockPosition_eq_zero_of_blockEuler_ne (M j)
          (blockDirac_monomial_of_false M hdisj (Function.update_self ..) (hPD j))
          (blockDirac_monomial_of_false M hdisj (Function.update_self ..) (hQD j))
          (blockEuler_monomial_of_false M hdisj (Function.update_self ..) (hPE j))
          (blockEuler_monomial_of_false M hdisj (Function.update_self ..) (hQE j)) hj',
        smul_zero, smul_zero]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hst
    cases hs : s j <;> cases ht : t j
    · exact absurd (hs.trans ht.symm) hj
    · rw [← cliffordConj_hermiteInner, hermiteInner_monomial_eq_zero_of_true_false M hdisj ht hs
        (hQD j) (hPD j), map_zero]
    · exact hermiteInner_monomial_eq_zero_of_true_false M hdisj hs ht (hPD j) (hQD j)
    · exact absurd (hs.trans ht.symm) hj

end Pieces

/-! ## Definiteness, and `M^σ_{(k)} ∩ M^τ_{(k)} = {0}` -/

/-- The coordinates of `x ↦ P̄(x) Q(x)` are continuous. -/
private theorem continuous_conjMul (P Q : CliffordPolynomial n) :
    Continuous fun x => euclideanCliffordCoordinateEquiv n
      (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x) := by
  have hmul : Continuous (cliffordCoordinateMul (n := n)) :=
    LinearMap.continuous_of_finiteDimensional _
  have hP := (cliffordPolynomialRealize_smooth P).continuous
  have hQ := (cliffordPolynomialRealize_smooth Q).continuous
  have hconj : Continuous fun x => euclideanCliffordCoordinateEquiv n
      (cliffordConj (cliffordPolynomialRealize n P x)) := by
    refine ((cliffordConjCoordinates n).continuous.comp hP).congr fun x => ?_
    simp [cliffordConjCoordinates_apply]
  refine ((hmul.comp hconj).clm_apply hQ).congr fun x => ?_
  simp

/-- The scalar part, on coordinates, as a continuous functional. -/
private def scalarCoordCLM (n : ℕ) : EuclideanCliffordCoordinates n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (cliffordScalarCoord n ∘ₗ (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

private theorem scalarCoordCLM_apply (a : EuclideanCliffordAlgebra n) :
    scalarCoordCLM n (euclideanCliffordCoordinateEquiv n a) = cliffordScalarCoord n a := by
  simp [scalarCoordCLM]

/-- The scalar part of `⟨F, F⟩` is `∫ [F̄ F]₀ e^{−|x|²/2} dx`. -/
theorem cliffordScalarCoord_hermiteInner_self_eq_integral (F : CliffordPolynomial n) :
    cliffordScalarCoord n (hermiteInner F F) =
      ∫ x, gaussian x * cliffordScalarCoord n
        (cliffordConj (cliffordPolynomialRealize n F x) * cliffordPolynomialRealize n F x) := by
  have h := (scalarCoordCLM n).integral_comp_comm (integrable_gaussianTerm 1 F 1 F)
  rw [hermiteInner_eq, ← scalarCoordCLM_apply, LinearEquiv.apply_symm_apply, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [gaussianTerm, scalarCoordCLM_apply, map_smul, smul_eq_mul]

/-- **The Gaussian pairing is definite**: `[⟨F, F⟩]₀ = 0` only for `F = 0`. -/
theorem eq_zero_of_cliffordScalarCoord_hermiteInner_self {F : CliffordPolynomial n}
    (h : cliffordScalarCoord n (hermiteInner F F) = 0) : F = 0 := by
  set g : EuclideanPoint n → ℝ := fun x => gaussian x * cliffordScalarCoord n
    (cliffordConj (cliffordPolynomialRealize n F x) * cliffordPolynomialRealize n F x) with hg
  have hgL : ∀ x, g x = scalarCoordCLM n (gaussianTerm 1 F 1 F x) := by
    intro x
    simp [hg, gaussianTerm, scalarCoordCLM_apply, map_smul, smul_eq_mul]
  have hnn : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (gaussian_pos x).le (cliffordScalarCoord_cliffordConj_mul_self_nonneg _)
  have hint : Integrable g := ((scalarCoordCLM n).integrable_comp
    (integrable_gaussianTerm 1 F 1 F)).congr (ae_of_all _ fun x => (hgL x).symm)
  have hcont : Continuous g := by
    have hs : Continuous fun x => cliffordScalarCoord n
        (cliffordConj (cliffordPolynomialRealize n F x) * cliffordPolynomialRealize n F x) :=
      ((scalarCoordCLM n).continuous.comp (continuous_conjMul F F)).congr fun x => by
        simp [scalarCoordCLM_apply]
    exact (contDiff_gaussian.continuous).mul hs
  rw [cliffordScalarCoord_hermiteInner_self_eq_integral] at h
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 h
  have heq := (hcont.ae_eq_iff_eq volume continuous_const).1 hae
  apply cliffordPolynomialRealize_injective n
  funext x
  have h0 := (mul_eq_zero.mp (congrFun heq x)).resolve_left (gaussian_pos x).ne'
  rw [(cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff _).1 h0, map_zero]
  rfl

/-- **`M^σ_{(k)} ∩ M^τ_{(l)} = {0}` for `σ ≠ τ`** ([DSS92, II.2.3.4, p. 239], used there for
`(k) = (l)`), in polynomial form: for disjoint blocks, `P` and `Q` separately monogenic of degrees
`(k)` and `(l)`, and `σ ≠ τ`, `x^σ P = x^τ Q` forces `x^σ P = 0`. -/
theorem blockPositionMonomial_eq_zero_of_eq {N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {k l : Fin N → ℕ}
    {P Q : CliffordPolynomial n} (hPD : ∀ j, blockDirac (M j) P = 0)
    (hPE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (hQD : ∀ j, blockDirac (M j) Q = 0)
    (hQE : ∀ j, blockEuler (M j) Q = (l j : ℝ) • Q) {s t : Fin N → Bool} (hst : s ≠ t)
    (h : blockPositionMonomial M s P = blockPositionMonomial M t Q) :
    blockPositionMonomial M s P = 0 := by
  apply eq_zero_of_cliffordScalarCoord_hermiteInner_self
  nth_rewrite 2 [h]
  rw [hermiteInner_blockPositionMonomial_eq_zero M hdisj hPD hPE hQD hQE (Or.inl hst), map_zero]

/-! ## Homogeneity in one block -/

/-- Scaling the coordinates of one block, `x ↦ (t x_S, x_{Sᶜ})`. -/
def blockScale (S : Finset (Fin n)) (t : ℝ) (x : EuclideanPoint n) : EuclideanPoint n :=
  fun i => if i ∈ S then t * x i else x i

/-- The coefficients of the scalar block Euler operator `∑_{i ∈ S} xᵢ ∂ᵢ`:
the coefficient of `x^α` is multiplied by `∑_{i ∈ S} αᵢ`. -/
private theorem coeff_sum_X_mul_pderiv (S : Finset (Fin n)) (p : MvPolynomial (Fin n) ℝ)
    (α : Fin n →₀ ℕ) :
    (∑ i ∈ S, MvPolynomial.X i * MvPolynomial.pderiv i p).coeff α =
      (∑ i ∈ S, (α i : ℝ)) * p.coeff α := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial β c =>
      simp only [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, Finset.sum_mul]
      by_cases h : β = α <;> simp [h]
  | add p q hp hq =>
      have h : ∀ r r' : MvPolynomial (Fin n) ℝ, (r + r').coeff α = r.coeff α + r'.coeff α :=
        fun r r' => by simp
      simp only [map_add, mul_add, Finset.sum_add_distrib]
      rw [h, h, hp, hq, mul_add]

/-- A scalar polynomial whose monomials all have degree `d` in the block scales by `t^d`. -/
private theorem eval_blockScale_of_support (S : Finset (Fin n)) {p : MvPolynomial (Fin n) ℝ}
    {d : ℕ} (hp : ∀ α ∈ p.support, ∑ i ∈ S, α i = d) (t : ℝ) (x : EuclideanPoint n) :
    MvPolynomial.eval (blockScale S t x) p = t ^ d * MvPolynomial.eval x p := by
  classical
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hprod : ∏ i, blockScale S t x i ^ α i =
      t ^ (∑ i ∈ S, α i) * ∏ i, x i ^ α i := by
    have h1 : ∀ i, blockScale S t x i ^ α i =
        t ^ (if i ∈ S then α i else 0) * x i ^ α i := by
      intro i
      simp only [blockScale]
      split_ifs <;> simp [mul_pow]
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hprod, hp α hα]
  ring

/-- The coordinate polynomials of `E_S F` are the scalar `∑_{i ∈ S} xᵢ ∂ᵢ` of those of `F`. -/
private theorem coordinate_blockEuler (S : Finset (Fin n)) (F : CliffordPolynomial n)
    (s : Finset (Fin n)) :
    cliffordPolynomialCoordinate n (blockEuler S F) s =
      ∑ i ∈ S, MvPolynomial.X i * MvPolynomial.pderiv i (cliffordPolynomialCoordinate n F s) := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      have hc : ∀ q : MvPolynomial (Fin n) ℝ, cliffordPolynomialCoordinate n
          (CliffordPolynomial.tmul a q) s = euclideanCliffordCoordinateEquiv n a s • q :=
        fun q => rfl
      rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl,
        blockEuler_apply]
      simp only [polynomialPartialDerivative_tmul, polynomialCoordinateMultiplication_tmul,
        map_sum, Finset.sum_apply, hc]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.map_smul, mul_smul_comm]
  | add F G hF hG => simp only [map_add, Pi.add_apply, hF, hG, mul_add, Finset.sum_add_distrib]

/-- **An eigenfunction of the block Euler operator is homogeneous in the block**: if
`E_S F = d F` then the realization satisfies `F(t x_S, x_{Sᶜ}) = t^d F(x)` for every real `t`. -/
theorem cliffordPolynomialRealize_blockScale_of_blockEuler (S : Finset (Fin n))
    {F : CliffordPolynomial n} {d : ℕ} (hE : blockEuler S F = (d : ℝ) • F) (t : ℝ)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n F (blockScale S t x) =
      t ^ d • cliffordPolynomialRealize n F x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext s
  rw [map_smul, Pi.smul_apply, euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize,
    euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, smul_eq_mul]
  have hs : ∑ i ∈ S, MvPolynomial.X i * MvPolynomial.pderiv i
      (cliffordPolynomialCoordinate n F s) = (d : ℝ) • cliffordPolynomialCoordinate n F s := by
    rw [← coordinate_blockEuler, hE, map_smul, Pi.smul_apply]
  refine eval_blockScale_of_support S (fun α hα => ?_) t x
  have hc := congrArg (fun q : MvPolynomial (Fin n) ℝ => q.coeff α) hs
  rw [coeff_sum_X_mul_pderiv, MvPolynomial.coeff_smul, smul_eq_mul] at hc
  exact_mod_cast mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hα) hc

/-- **The block degrees of `x^σ P`**: for `P` with `∂_{x_i} P = 0` and `E_i P = k_i P` for every
block, `E_j (x^σ P) = (k_j + σ_j) x^σ P`. -/
theorem blockEuler_blockPositionMonomial {N : ℕ} (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (s : Fin N → Bool) (j : Fin N) :
    blockEuler (M j) (blockPositionMonomial M s P) =
      ((k j + (s j).toNat : ℕ) : ℝ) • blockPositionMonomial M s P := by
  cases hs : s j
  · simpa using blockEuler_monomial_of_false M hdisj hs (hE j)
  · have hA := blockEuler_monomial_of_false M hdisj (s := Function.update s j false)
      (Function.update_self ..) (hE j)
    rw [blockPositionMonomial_of_true M hdisj hs, map_smul, blockEuler_blockPosition_self, hA,
      map_smul, smul_comm]
    simp only [Bool.toNat_true, Nat.cast_add, Nat.cast_one]
    module

/-! ## Two blocks: the product of spheres `S^{a−1} × S^{b−1}` -/

section TwoBlocks

variable {a b : ℕ}

/-- The first block `M₁ = {1, …, a}` of `ℝ^{a+b} = ℝ^a × ℝ^b`. -/
def firstBlock (a b : ℕ) : Finset (Fin (a + b)) :=
  Finset.univ.map (Fin.castAddEmb b)

/-- The second block `M₂ = {a + 1, …, a + b}` of `ℝ^{a+b} = ℝ^a × ℝ^b`. -/
def secondBlock (a b : ℕ) : Finset (Fin (a + b)) :=
  Finset.univ.map (Fin.natAddEmb a)

/-- The splitting `ℝ^{a+b} = ℝ^a × ℝ^b` as a family of two blocks. -/
def twoBlocks (a b : ℕ) : Fin 2 → Finset (Fin (a + b)) :=
  ![firstBlock a b, secondBlock a b]

theorem castAdd_mem_firstBlock (i : Fin a) : Fin.castAdd b i ∈ firstBlock a b := by
  simp [firstBlock]

theorem natAdd_not_mem_firstBlock (j : Fin b) : Fin.natAdd a j ∉ firstBlock a b := by
  simp only [firstBlock, Finset.mem_map, Finset.mem_univ, true_and, Fin.castAddEmb_apply,
    not_exists]
  intro i h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem natAdd_mem_secondBlock (j : Fin b) : Fin.natAdd a j ∈ secondBlock a b := by
  simp [secondBlock]

theorem castAdd_not_mem_secondBlock (i : Fin a) : Fin.castAdd b i ∉ secondBlock a b := by
  simp only [secondBlock, Finset.mem_map, Finset.mem_univ, true_and, Fin.natAddEmb_apply,
    not_exists]
  intro j h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- The two blocks are disjoint. -/
theorem twoBlocks_disjoint (a b : ℕ) :
    ∀ j j', j ≠ j' → Disjoint (twoBlocks a b j) (twoBlocks a b j') := by
  have h : Disjoint (firstBlock a b) (secondBlock a b) := Finset.disjoint_left.2 fun _ hx hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hx
    exact castAdd_not_mem_secondBlock i hy
  intro j j' hjj'
  fin_cases j <;> fin_cases j' <;> first | exact absurd rfl hjj' | exact h | exact h.symm

/-- Scaling the first block of `(u, v)`. -/
theorem blockScale_firstBlock_append (t : ℝ) (u : EuclideanPoint a) (v : EuclideanPoint b) :
    blockScale (firstBlock a b) t (Fin.append u v) = Fin.append (t • u) v := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp [blockScale, castAdd_mem_firstBlock, natAdd_not_mem_firstBlock]

/-- Scaling the second block of `(u, v)`. -/
theorem blockScale_secondBlock_append (t : ℝ) (u : EuclideanPoint a) (v : EuclideanPoint b) :
    blockScale (secondBlock a b) t (Fin.append u v) = Fin.append u (t • v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp [blockScale, castAdd_not_mem_secondBlock, natAdd_mem_secondBlock]

/-- `ℝ^a × ℝ^b ≃ ℝ^{a+b}`, `(u, v) ↦ (u, v)`, as a measurable equivalence. -/
def appendMeasurableEquiv (a b : ℕ) :
    EuclideanPoint a × EuclideanPoint b ≃ᵐ EuclideanPoint (a + b) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin a ⊕ Fin b => ℝ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (a + b) => ℝ) finSumFinEquiv)

theorem appendMeasurableEquiv_apply (p : EuclideanPoint a × EuclideanPoint b) :
    appendMeasurableEquiv a b p = Fin.append p.1 p.2 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
    simp [appendMeasurableEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply,
      MeasurableEquiv.coe_sumPiEquivProdPi_symm]

/-- **Lebesgue measure on `ℝ^{a+b}` is the product of those on `ℝ^a` and `ℝ^b`.** -/
theorem measurePreserving_appendMeasurableEquiv :
    MeasurePreserving (appendMeasurableEquiv a b) :=
  (volume_measurePreserving_sumPiEquivProdPi_symm _).trans
    (volume_measurePreserving_piCongrLeft _ _)

/-- The Gaussian of `(u, v)` is the product of those of `u` and `v`. -/
theorem gaussian_append (u : EuclideanPoint a) (v : EuclideanPoint b) :
    gaussian (Fin.append u v) = gaussian u * gaussian v := by
  rw [gaussian_eq_prod, gaussian_eq_prod, gaussian_eq_prod, Fin.prod_univ_add]
  simp

/-- The point `ω = (ω₁, ω₂)` of `S = S^{a−1} × S^{b−1} ⊂ ℝ^{a+b}` ([DSS92, II.2.1, p. 229]). -/
def biSpherePoint (p : unitSphere a × unitSphere b) : EuclideanPoint (a + b) :=
  Fin.append (euclideanSpaceEquiv a p.1) (euclideanSpaceEquiv b p.2)

theorem continuous_biSpherePoint : Continuous (biSpherePoint (a := a) (b := b)) := by
  refine continuous_pi fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [biSpherePoint, Fin.append_left]
    exact (continuous_apply i).comp ((euclideanSpaceEquiv a).continuous.comp
      (continuous_subtype_val.comp continuous_fst))
  · simp only [biSpherePoint, Fin.append_right]
    exact (continuous_apply j).comp ((euclideanSpaceEquiv b).continuous.comp
      (continuous_subtype_val.comp continuous_snd))

/-- The surface measure `dΣ(ω) = dΣ(ω₁) dΣ(ω₂)` of `S = S^{a−1} × S^{b−1}`
([DSS92, II.2.1, p. 229]). -/
def biSphereMeasure (a b : ℕ) : Measure (unitSphere a × unitSphere b) :=
  (sphereMeasure a).prod (sphereMeasure b)

instance : IsFiniteMeasure (biSphereMeasure a b) := by
  unfold biSphereMeasure; infer_instance

/-- The product of the surface measures charges every nonempty open subset of `S`. -/
instance : (biSphereMeasure a b).IsOpenPosMeasure := by
  unfold biSphereMeasure; infer_instance

/-- The restriction `P(ω)` to `S = S^{a−1} × S^{b−1}` of a Clifford polynomial on `ℝ^{a+b}`. -/
def biSphereRestrict (P : CliffordPolynomial (a + b)) :
    unitSphere a × unitSphere b → EuclideanCliffordAlgebra (a + b) :=
  fun p => cliffordPolynomialRealize (a + b) P (biSpherePoint p)

/-- **The Clifford-valued inner product of `L₂(S; V)`**, `(f, g) = ∫_S f̄(ω) g(ω) dΣ(ω)`
([DSS92, II.2.1, p. 230]), integrated coordinatewise as `sphereInner`. -/
def biSphereInner (f g : unitSphere a × unitSphere b → EuclideanCliffordAlgebra (a + b)) :
    EuclideanCliffordAlgebra (a + b) :=
  (euclideanCliffordCoordinateEquiv (a + b)).symm
    (∫ p, euclideanCliffordCoordinateEquiv (a + b) (cliffordConj (f p) * g p) ∂biSphereMeasure a b)

/-- The constant of the polar formula `integral_gaussian_smul_homogeneous` in degree `d + e`. -/
private theorem gaussianRadialFactor_add_add (m d e : ℕ) :
    2 ^ (((m : ℝ) + ((d + e : ℕ) : ℝ)) / 2 - 1) * Real.Gamma (((m : ℝ) + ((d + e : ℕ) : ℝ)) / 2) =
      gaussianRadialFactor (m + d + e) := by
  rw [gaussianRadialFactor]
  push_cast
  ring_nf

/-- **The Gaussian inner product on `ℝ^{a+b}` is a pairing on `S^{a−1} × S^{b−1}`.**  For `P`, `Q`
homogeneous of degrees `k₁`, `l₁` in the first block and `k₂`, `l₂` in the second (as eigenvectors
of the block Euler operators), and `0 < a`, `0 < b`,

`∫_{ℝ^{a+b}} P̄ Q e^{−|x|²/2} dx = c(a + k₁ + l₁) c(b + k₂ + l₂) · ∫_S P̄(ω) Q(ω) dΣ(ω)`,

`c(m) = 2^{m/2−1} Γ(m/2)` (`gaussianRadialFactor`): Fubini on `ℝ^a × ℝ^b` and the polar formula
`integral_gaussian_smul_homogeneous` in each block. -/
theorem hermiteInner_eq_smul_biSphereInner (ha : 0 < a) (hb : 0 < b)
    {P Q : CliffordPolynomial (a + b)} {k₁ k₂ l₁ l₂ : ℕ}
    (hP₁ : blockEuler (firstBlock a b) P = (k₁ : ℝ) • P)
    (hP₂ : blockEuler (secondBlock a b) P = (k₂ : ℝ) • P)
    (hQ₁ : blockEuler (firstBlock a b) Q = (l₁ : ℝ) • Q)
    (hQ₂ : blockEuler (secondBlock a b) Q = (l₂ : ℝ) • Q) :
    hermiteInner P Q =
      (gaussianRadialFactor (a + k₁ + l₁) * gaussianRadialFactor (b + k₂ + l₂)) •
        biSphereInner (biSphereRestrict P) (biSphereRestrict Q) := by
  set H : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b) := fun x =>
    euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (cliffordPolynomialRealize (a + b) P x) * cliffordPolynomialRealize (a + b) Q x)
    with hH
  have hH₁ : ∀ (r : ℝ) (u : EuclideanPoint a) (v : EuclideanPoint b),
      H (Fin.append (r • u) v) = r ^ (k₁ + l₁) • H (Fin.append u v) := by
    intro r u v
    simp only [hH, ← blockScale_firstBlock_append,
      cliffordPolynomialRealize_blockScale_of_blockEuler _ hP₁,
      cliffordPolynomialRealize_blockScale_of_blockEuler _ hQ₁, map_smul, smul_mul_smul_comm,
      pow_add]
  have hH₂ : ∀ (r : ℝ) (u : EuclideanPoint a) (v : EuclideanPoint b),
      H (Fin.append u (r • v)) = r ^ (k₂ + l₂) • H (Fin.append u v) := by
    intro r u v
    simp only [hH, ← blockScale_secondBlock_append,
      cliffordPolynomialRealize_blockScale_of_blockEuler _ hP₂,
      cliffordPolynomialRealize_blockScale_of_blockEuler _ hQ₂, map_smul, smul_mul_smul_comm,
      pow_add]
  have hterm : ∀ x, gaussianTerm 1 P 1 Q x = gaussian x • H x := by
    intro x
    simp [gaussianTerm, hH, map_smul]
  -- the integral over `ℝ^{a+b}` as an integral over `ℝ^a × ℝ^b`
  have hmp := measurePreserving_appendMeasurableEquiv (a := a) (b := b)
  have hint : Integrable fun p : EuclideanPoint a × EuclideanPoint b =>
      gaussianTerm 1 P 1 Q (appendMeasurableEquiv a b p) :=
    (hmp.integrable_comp_emb (appendMeasurableEquiv a b).measurableEmbedding).mpr
      (integrable_gaussianTerm _ _ _ _)
  have h1 : ∫ x, gaussianTerm 1 P 1 Q x =
      ∫ u, ∫ v, gaussian u • gaussian v • H (Fin.append u v) := by
    rw [← hmp.integral_comp' (gaussianTerm 1 P 1 Q), Measure.volume_eq_prod,
      integral_prod _ (by rw [Measure.volume_eq_prod] at hint; exact hint)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    simp only [hterm, appendMeasurableEquiv_apply, gaussian_append, mul_smul]
  -- the inner integral over `ℝ^b`
  have h2 : ∀ u : EuclideanPoint a, ∫ v, gaussian u • gaussian v • H (Fin.append u v) =
      gaussianRadialFactor (b + k₂ + l₂) • gaussian u •
        ∫ ω, H (Fin.append u (euclideanSpaceEquiv b ω)) ∂sphereMeasure b := by
    intro u
    have h := integral_gaussian_smul_homogeneous hb (fun v => gaussian u • H (Fin.append u v))
      (k₂ + l₂) (fun ω r _ => by simp only [hH₂, smul_comm (gaussian u)])
    rw [gaussianRadialFactor_add_add] at h
    rw [← integral_smul]
    simp only [smul_comm (gaussian u) (gaussian _)]
    rw [h]
  -- the outer integral over `ℝ^a`
  set G : EuclideanPoint a → EuclideanCliffordCoordinates (a + b) := fun u =>
    ∫ ω, H (Fin.append u (euclideanSpaceEquiv b ω)) ∂sphereMeasure b with hG
  have h3 : ∫ u, gaussian u • G u =
      gaussianRadialFactor (a + k₁ + l₁) •
        ∫ ω₁, G (euclideanSpaceEquiv a ω₁) ∂sphereMeasure a := by
    have h := integral_gaussian_smul_homogeneous ha G (k₁ + l₁) (fun ω r _ => by
      simp only [hG, hH₁, integral_smul])
    rwa [gaussianRadialFactor_add_add] at h
  -- Fubini on the product of spheres
  have hcont : Continuous fun p : unitSphere a × unitSphere b => H (biSpherePoint p) :=
    (continuous_conjMul P Q).comp continuous_biSpherePoint
  have h4 : ∫ p, H (biSpherePoint p) ∂biSphereMeasure a b =
      ∫ ω₁, G (euclideanSpaceEquiv a ω₁) ∂sphereMeasure a := by
    rw [biSphereMeasure, integral_prod _ (hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    rfl
  rw [hermiteInner_eq, h1]
  simp only [h2, integral_smul]
  change (euclideanCliffordCoordinateEquiv (a + b)).symm
    (gaussianRadialFactor (b + k₂ + l₂) • ∫ u, gaussian u • G u) = _
  rw [h3, ← h4, biSphereInner, smul_smul, map_smul, mul_comm]
  rfl

/-- Gaussian orthogonality is orthogonality on `S^{a−1} × S^{b−1}`, for polynomials homogeneous in
each block and `0 < a`, `0 < b`: the radial factors are positive. -/
theorem hermiteInner_eq_zero_iff_biSphereInner_eq_zero (ha : 0 < a) (hb : 0 < b)
    {P Q : CliffordPolynomial (a + b)} {k₁ k₂ l₁ l₂ : ℕ}
    (hP₁ : blockEuler (firstBlock a b) P = (k₁ : ℝ) • P)
    (hP₂ : blockEuler (secondBlock a b) P = (k₂ : ℝ) • P)
    (hQ₁ : blockEuler (firstBlock a b) Q = (l₁ : ℝ) • Q)
    (hQ₂ : blockEuler (secondBlock a b) Q = (l₂ : ℝ) • Q) :
    hermiteInner P Q = 0 ↔ biSphereInner (biSphereRestrict P) (biSphereRestrict Q) = 0 := by
  rw [hermiteInner_eq_smul_biSphereInner ha hb hP₁ hP₂ hQ₁ hQ₂,
    smul_eq_zero_iff_right (mul_pos (gaussianRadialFactor_pos (by omega))
      (gaussianRadialFactor_pos (by omega))).ne']

/-- **The spaces `M^σ_{(k)}` are mutually orthogonal in `L₂(S; V)`** ([DSS92, II.2.2,
Theorem 2.2.1 and Remarks 2.2.2 (1), pp. 232–235], printed "Theorem 1.2.1" and "Remarks 1.2.2"),
for the splitting `ℝ^{a+b} = ℝ^a × ℝ^b` and `S = S^{a−1} × S^{b−1}`, `0 < a`, `0 < b`: for `P`,
`Q` inner separately spherical monogenic of degrees `(k)`, `(l)` (`∂_{x_j} P = 0`,
`E_j P = k_j P` for both blocks, and the same for `Q`, `l`) and `σ, τ ∈ {0, 1}²`,

`∫_S (ω^σ P(ω))‾ ω^τ Q(ω) dΣ(ω) = 0`  unless `σ = τ` and `(k) = (l)`.

Here `ω^σ P(ω)` is the restriction to `S` of `x^σ P = x_1^{σ_1} x_2^{σ_2} P`, since
`x_j = ω_j` on `S`. -/
theorem biSphereInner_blockPositionMonomial_eq_zero (ha : 0 < a) (hb : 0 < b)
    {k l : Fin 2 → ℕ} {P Q : CliffordPolynomial (a + b)}
    (hPD : ∀ j, blockDirac (twoBlocks a b j) P = 0)
    (hPE : ∀ j, blockEuler (twoBlocks a b j) P = (k j : ℝ) • P)
    (hQD : ∀ j, blockDirac (twoBlocks a b j) Q = 0)
    (hQE : ∀ j, blockEuler (twoBlocks a b j) Q = (l j : ℝ) • Q) {s t : Fin 2 → Bool}
    (h : s ≠ t ∨ k ≠ l) :
    biSphereInner (biSphereRestrict (blockPositionMonomial (twoBlocks a b) s P))
      (biSphereRestrict (blockPositionMonomial (twoBlocks a b) t Q)) = 0 := by
  have hd := twoBlocks_disjoint a b
  exact (hermiteInner_eq_zero_iff_biSphereInner_eq_zero ha hb
    (blockEuler_blockPositionMonomial _ hd k hPE s 0)
    (blockEuler_blockPositionMonomial _ hd k hPE s 1)
    (blockEuler_blockPositionMonomial _ hd l hQE t 0)
    (blockEuler_blockPositionMonomial _ hd l hQE t 1)).1
    (hermiteInner_blockPositionMonomial_eq_zero _ hd hPD hPE hQD hQE h)

/-- The pairing of restrictions is biadditive over finite sums of polynomials. -/
theorem biSphereInner_biSphereRestrict_sum {ι κ : Type*} (I : Finset ι) (K : Finset κ)
    (F : ι → CliffordPolynomial (a + b)) (G : κ → CliffordPolynomial (a + b)) :
    biSphereInner (biSphereRestrict (∑ i ∈ I, F i)) (biSphereRestrict (∑ j ∈ K, G j)) =
      ∑ i ∈ I, ∑ j ∈ K, biSphereInner (biSphereRestrict (F i)) (biSphereRestrict (G j)) := by
  have hint : ∀ i j, Integrable (fun p => euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (biSphereRestrict (F i) p) * biSphereRestrict (G j) p)) (biSphereMeasure a b) :=
    fun i j => ((continuous_conjMul (F i) (G j)).comp
      continuous_biSpherePoint).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hpt : ∀ p, euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (biSphereRestrict (∑ i ∈ I, F i) p) * biSphereRestrict (∑ j ∈ K, G j) p) =
      ∑ i ∈ I, ∑ j ∈ K, euclideanCliffordCoordinateEquiv (a + b)
        (cliffordConj (biSphereRestrict (F i) p) * biSphereRestrict (G j) p) := by
    intro p
    simp only [biSphereRestrict, map_sum, Finset.sum_apply, Finset.sum_mul_sum]
  simp only [biSphereInner, hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  simp only [integral_finsetSum _ fun j _ => hint _ j, map_sum]

/-- **`M_{(k)} ⊥ M_{(l)}` in `L₂(S; V)` for `(k) ≠ (l)`** ([DSS92, II.2.2, Remarks 2.2.2 (1)–(2),
pp. 234–235], printed "Remarks 1.2.2": `Π_{(k)}` and `Π_{(l)}` are mutually orthogonal), for
`S = S^{a−1} × S^{b−1}`, `0 < a`, `0 < b`: elements `∑_σ ω^σ P_σ(ω)` and `∑_τ ω^τ Q_τ(ω)` of
`M_{(k)} = ∑_σ ⊕ M^σ_{(k)}` and `M_{(l)}`, with every `P_σ` inner separately spherical monogenic
of degree `(k)` and every `Q_τ` of degree `(l)`, are orthogonal. -/
theorem biSphereInner_sum_blockPositionMonomial_eq_zero (ha : 0 < a) (hb : 0 < b)
    {k l : Fin 2 → ℕ} (hkl : k ≠ l) {P Q : (Fin 2 → Bool) → CliffordPolynomial (a + b)}
    (hPD : ∀ s j, blockDirac (twoBlocks a b j) (P s) = 0)
    (hPE : ∀ s j, blockEuler (twoBlocks a b j) (P s) = (k j : ℝ) • P s)
    (hQD : ∀ t j, blockDirac (twoBlocks a b j) (Q t) = 0)
    (hQE : ∀ t j, blockEuler (twoBlocks a b j) (Q t) = (l j : ℝ) • Q t) :
    biSphereInner (biSphereRestrict (∑ s, blockPositionMonomial (twoBlocks a b) s (P s)))
      (biSphereRestrict (∑ t, blockPositionMonomial (twoBlocks a b) t (Q t))) = 0 := by
  rw [biSphereInner_biSphereRestrict_sum]
  exact Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ =>
    biSphereInner_blockPositionMonomial_eq_zero ha hb (hPD s) (hPE s) (hQD t) (hQE t)
      (Or.inr hkl)

/-- **The pairing on `S` is definite on restrictions of polynomials**: `[(f, f)]₀ = 0` forces
`f = 0` on `S`; the product of the surface measures charges every nonempty open set. -/
theorem biSphereRestrict_eq_zero_of_biSphereInner_self {F : CliffordPolynomial (a + b)}
    (h : cliffordScalarCoord (a + b)
      (biSphereInner (biSphereRestrict F) (biSphereRestrict F)) = 0) :
    biSphereRestrict F = 0 := by
  set g : unitSphere a × unitSphere b → ℝ := fun p => cliffordScalarCoord (a + b)
    (cliffordConj (biSphereRestrict F p) * biSphereRestrict F p) with hg
  have hcF := (continuous_conjMul F F).comp (continuous_biSpherePoint (a := a) (b := b))
  have hgL : g = fun p => scalarCoordCLM (a + b) (euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (biSphereRestrict F p) * biSphereRestrict F p)) := by
    funext p
    rw [scalarCoordCLM_apply]
  have hcont : Continuous g := by
    rw [hgL]
    exact (scalarCoordCLM (a + b)).continuous.comp hcF
  have hint : Integrable g (biSphereMeasure a b) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnn : ∀ p, 0 ≤ g p := fun p => cliffordScalarCoord_cliffordConj_mul_self_nonneg _
  have hI : cliffordScalarCoord (a + b) (biSphereInner (biSphereRestrict F) (biSphereRestrict F)) =
      ∫ p, g p ∂biSphereMeasure a b := by
    have hi : Integrable (fun p => euclideanCliffordCoordinateEquiv (a + b)
        (cliffordConj (biSphereRestrict F p) * biSphereRestrict F p)) (biSphereMeasure a b) :=
      hcF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [biSphereInner, ← scalarCoordCLM_apply, LinearEquiv.apply_symm_apply, hgL]
    exact ((scalarCoordCLM (a + b)).integral_comp_comm hi).symm
  rw [hI] at h
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 h
  have heq := (hcont.ae_eq_iff_eq (biSphereMeasure a b) continuous_const).1 hae
  funext p
  exact (cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff _).1 (congrFun heq p)

/-- **`M^σ_{(k)} ∩ M^τ_{(l)} = {0}` in `L₂(S; V)` for `σ ≠ τ`** ([DSS92, II.2.3.4, p. 239], for
`(k) = (l)`; the sum `M_{(k)} = ∑_σ ⊕ M^σ_{(k)}` of [DSS92, II.2.2, p. 231] is direct), for
`S = S^{a−1} × S^{b−1}`, `0 < a`, `0 < b`: if `ω^σ P(ω) = ω^τ Q(ω)` on `S`, with `P`, `Q` inner
separately spherical monogenic of degrees `(k)`, `(l)`, both sides vanish. -/
theorem biSphereRestrict_blockPositionMonomial_eq_zero_of_eq (ha : 0 < a) (hb : 0 < b)
    {k l : Fin 2 → ℕ} {P Q : CliffordPolynomial (a + b)}
    (hPD : ∀ j, blockDirac (twoBlocks a b j) P = 0)
    (hPE : ∀ j, blockEuler (twoBlocks a b j) P = (k j : ℝ) • P)
    (hQD : ∀ j, blockDirac (twoBlocks a b j) Q = 0)
    (hQE : ∀ j, blockEuler (twoBlocks a b j) Q = (l j : ℝ) • Q) {s t : Fin 2 → Bool}
    (hst : s ≠ t)
    (h : biSphereRestrict (blockPositionMonomial (twoBlocks a b) s P) =
      biSphereRestrict (blockPositionMonomial (twoBlocks a b) t Q)) :
    biSphereRestrict (blockPositionMonomial (twoBlocks a b) s P) = 0 := by
  apply biSphereRestrict_eq_zero_of_biSphereInner_self
  nth_rewrite 2 [h]
  rw [biSphereInner_blockPositionMonomial_eq_zero ha hb hPD hPE hQD hQE (Or.inl hst), map_zero]

end TwoBlocks

end CliffordAnalysis
