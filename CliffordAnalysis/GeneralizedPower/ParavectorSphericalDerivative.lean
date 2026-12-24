/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.ParavectorProductPowers

/-!
# The spherical value and derivative of the powers of `x y^c`

[ADW21, Appendix B, pp. 23–26].  For paravectors `x, y ∈ ℝ^{n+1}` and `q = x y^c`
(`paravectorMulConj`), the paper extends the spherical value and derivative of slice functions to

`((xy^c)^k)°_s = ½((xy^c)^k + (yx^c)^k)`   (`paravectorSphericalValue`),
`((xy^c)^k)'_s = [xy^c − yx^c]^{−1}[(xy^c)^k − (yx^c)^k]`   (`paravectorSphericalDerivative`),

the inverse written with `Ring.inverse`.  `xy^c − yx^c` is invertible exactly when
`⟨x, y⟩² ≠ |x|²|y|²`, i.e. when `q` is not real (`isUnit_paravectorMulConj_sub_iff`); the
derivative statements carry this hypothesis, and `paravectorMulConj_pow_succ_sub_pow_succ` gives
the real-polynomial extension `(q^{k+1} − (q^c)^{k+1}) = (|x||y|)ᵏ C¹_k(w) (q − q^c)` everywhere.

* `((xy^c)^k)°_s = ((xy^c)^k)₀` (`paravectorSphericalValue_eq`);
* (B.1) `(xy^c)^k = ((xy^c)^k)°_s + (xy^c)_v ((xy^c)^k)'_s`, `(xy^c)_v = xy^c − (xy^c)₀`
  (`paravectorMulConj_pow_eq_sphericalValue_add`);
* Lemma B.1: `((xy^c)^{k+1})'_s = Z¹_k(x, y)/(k + 1)` (`paravectorSphericalDerivative_succ`);
* Lemma B.2, (B.2): `((xy^c)^k)₀ = ((xy^c)^{k+1})'_s − ⟨x, y⟩((xy^c)^k)'_s`
  (`algebraMap_cliffordScalarCoord_pow_eq_sphericalDerivative`), and the two displays after it
  (`cliffordScalarCoord_paravectorMulConj_pow_succ_eq_solidZonal`,
  `cliffordScalarCoord_paravectorMulConj_pow_succ_eq_gegenbauer`);
* the coefficient identity of the proof of Lemma B.1,
  `∑_ℓ C(k+1, 2(r+ℓ)+1) C(r+ℓ, ℓ) = 2^{k−2r} C(k−r, r)` (`sum_choose_mul_choose_eq`), proved
  through the generating polynomials `∑_m C(n, 2m+1)(1 + X)^m` and their recurrence
  `O_{n+2} = 2O_{n+1} + X O_n` instead of Gauss's hypergeometric theorem.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis InnerProductSpace Polynomial

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Definitions -/

/-- **The spherical value** `((xy^c)^k)°_s = ½((xy^c)^k + (yx^c)^k)` [ADW21, Appendix B, p. 23]. -/
def paravectorSphericalValue (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    EuclideanCliffordAlgebra n :=
  (2⁻¹ : ℝ) • (paravectorMulConj x y ^ k + paravectorMulConj y x ^ k)

/-- **The spherical derivative** `((xy^c)^k)'_s = [xy^c − yx^c]^{−1}[(xy^c)^k − (yx^c)^k]`
[ADW21, Appendix B, p. 23], with `Ring.inverse`. -/
def paravectorSphericalDerivative (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    EuclideanCliffordAlgebra n :=
  Ring.inverse (paravectorMulConj x y - paravectorMulConj y x) *
    (paravectorMulConj x y ^ k - paravectorMulConj y x ^ k)

/-! ## The powers in the basis `{1, q}` -/

/-- `q^{k+1} = (|x||y|)ᵏ C¹_k(w) q + β` with a real `β`. -/
private theorem exists_paravectorMulConj_pow_succ (x y : EuclideanSpace ℝ (Fin (n + 1)))
    (k : ℕ) : ∃ β : ℝ,
      paravectorMulConj x y ^ (k + 1) =
        solidGegenbauer 1 k x y • paravectorMulConj x y + β • 1 := by
  rcases k with _ | k
  · exact ⟨0, by rw [zero_add, pow_one, solidGegenbauer_one_zero, one_smul, zero_smul, add_zero]⟩
  · refine ⟨-(‖x‖ ^ 2 * ‖y‖ ^ 2 * solidGegenbauer 1 k x y), ?_⟩
    rw [paravectorMulConj_pow_add_two, neg_smul, sub_eq_add_neg]

/-- The conjugate powers: `(q^c)^{k+1} = (|x||y|)ᵏ C¹_k(w) q^c + β`. -/
private theorem paravectorMulConj_pow_succ_swap {x y : EuclideanSpace ℝ (Fin (n + 1))} {k : ℕ}
    {β : ℝ} (h : paravectorMulConj x y ^ (k + 1) =
      solidGegenbauer 1 k x y • paravectorMulConj x y + β • 1) :
    paravectorMulConj y x ^ (k + 1) =
      solidGegenbauer 1 k x y • paravectorMulConj y x + β • 1 := by
  have := congrArg cliffordConj h
  rwa [cliffordConj_pow, cliffordConj_paravectorMulConj, map_add, map_smul, map_smul,
    cliffordConj_paravectorMulConj, cliffordConj_one] at this

/-- **The real-polynomial extension of the spherical derivative**:
`(xy^c)^{k+1} − (yx^c)^{k+1} = (|x||y|)ᵏ C¹_k(w) (xy^c − yx^c)` for all `x`, `y`. -/
theorem paravectorMulConj_pow_succ_sub_pow_succ (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    paravectorMulConj x y ^ (k + 1) - paravectorMulConj y x ^ (k + 1) =
      solidGegenbauer 1 k x y • (paravectorMulConj x y - paravectorMulConj y x) := by
  obtain ⟨β, h⟩ := exists_paravectorMulConj_pow_succ x y k
  rw [h, paravectorMulConj_pow_succ_swap h, smul_sub]
  abel

/-- `(q^{k+1})₀ = (|x||y|)ᵏ C¹_k(w) ⟨x, y⟩ + β`. -/
private theorem cliffordScalarCoord_pow_succ_of_eq {x y : EuclideanSpace ℝ (Fin (n + 1))} {k : ℕ}
    {β : ℝ} (h : paravectorMulConj x y ^ (k + 1) =
      solidGegenbauer 1 k x y • paravectorMulConj x y + β • 1) :
    cliffordScalarCoord n (paravectorMulConj x y ^ (k + 1)) =
      solidGegenbauer 1 k x y * inner ℝ x y + β := by
  rw [h, map_add, map_smul, map_smul, cliffordScalarCoord_paravectorMulConj,
    cliffordScalarCoord_one, smul_eq_mul, smul_eq_mul, mul_one]

/-- **The spherical value is the scalar part**: `((xy^c)^k)°_s = ((xy^c)^k)₀`
[ADW21, Appendix B, p. 23]. -/
theorem paravectorSphericalValue_eq (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    paravectorSphericalValue x y k =
      algebraMap ℝ _ (cliffordScalarCoord n (paravectorMulConj x y ^ k)) := by
  rcases k with _ | k
  · simp only [paravectorSphericalValue, pow_zero, cliffordScalarCoord_one, map_one]
    rw [← two_smul ℝ (1 : EuclideanCliffordAlgebra n), smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  obtain ⟨β, h⟩ := exists_paravectorMulConj_pow_succ x y k
  have hsum := paravectorMulConj_add_cliffordConj x y
  rw [cliffordConj_paravectorMulConj] at hsum
  rw [paravectorSphericalValue, cliffordScalarCoord_pow_succ_of_eq h, h,
    paravectorMulConj_pow_succ_swap h,
    show ∀ (a b c : EuclideanCliffordAlgebra n) (G : ℝ), G • a + c + (G • b + c) =
      G • (a + b) + (2 : ℝ) • c from fun a b c G => by module, hsum,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  module

/-! ## The invertibility of `xy^c − yx^c` -/

private theorem paravectorMulConj_sub_mul_self (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    (paravectorMulConj x y - paravectorMulConj y x) *
        (paravectorMulConj x y - paravectorMulConj y x) =
      algebraMap ℝ _ (4 * (inner ℝ x y ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2)) := by
  have hsum := paravectorMulConj_add_cliffordConj x y
  rw [cliffordConj_paravectorMulConj, ← eq_sub_iff_add_eq'] at hsum
  have hq := paravectorMulConj_mul_self x y
  rw [hsum]
  simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, hq]
  module

/-- **`xy^c − yx^c` is invertible exactly when `⟨x, y⟩² ≠ |x|²|y|²`**, i.e. when `xy^c` is not
real: `(xy^c − yx^c)² = 4(⟨x, y⟩² − |x|²|y|²)`. -/
theorem isUnit_paravectorMulConj_sub_iff (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    IsUnit (paravectorMulConj x y - paravectorMulConj y x) ↔
      inner ℝ x y ^ 2 ≠ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have hsq := paravectorMulConj_sub_mul_self x y
  set d := paravectorMulConj x y - paravectorMulConj y x
  have : Nontrivial (EuclideanCliffordAlgebra n) :=
    nontrivial_of_ne _ _ euclideanClifford_one_ne_zero
  constructor
  · intro hu heq
    rw [heq, sub_self, mul_zero, map_zero] at hsq
    exact not_isUnit_zero ((hu.mul_right_eq_zero.1 hsq) ▸ hu)
  · intro hne
    have hc : 4 * (inner ℝ x y ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2) ≠ 0 :=
      mul_ne_zero four_ne_zero (sub_ne_zero.2 hne)
    refine isUnit_iff_exists.2 ⟨(4 * (inner ℝ x y ^ 2 - ‖x‖ ^ 2 * ‖y‖ ^ 2))⁻¹ • d, ?_, ?_⟩
    · rw [mul_smul_comm, hsq, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc,
        one_smul]
    · rw [smul_mul_assoc, hsq, Algebra.algebraMap_eq_smul_one, smul_smul, inv_mul_cancel₀ hc,
        one_smul]

/-! ## The spherical derivative: (B.1), Lemma B.1, Lemma B.2 -/

private theorem paravectorSphericalDerivative_zero (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    paravectorSphericalDerivative x y 0 = 0 := by
  rw [paravectorSphericalDerivative, pow_zero, pow_zero, sub_self, mul_zero]

private theorem paravectorSphericalDerivative_succ_eq {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x)) (k : ℕ) :
    paravectorSphericalDerivative x y (k + 1) = algebraMap ℝ _ (solidGegenbauer 1 k x y) := by
  rw [paravectorSphericalDerivative, paravectorMulConj_pow_succ_sub_pow_succ, mul_smul_comm,
    Ring.inverse_mul_cancel _ hu, Algebra.algebraMap_eq_smul_one]

/-- **Lemma B.1** of [ADW21, p. 23]: `((xy^c)^{k+1})'_s = Z¹_k(x, y)/(k + 1)`, where
`Z¹_k(x, y) = (k + 1) C¹_k(w) (|x||y|)ᵏ` (`solidZonal 1`), in every dimension, wherever
`xy^c − yx^c` is invertible. -/
theorem paravectorSphericalDerivative_succ {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x)) (k : ℕ) :
    paravectorSphericalDerivative x y (k + 1) =
      algebraMap ℝ _ (((k : ℝ) + 1)⁻¹ * solidZonal 1 k x y) := by
  rw [paravectorSphericalDerivative_succ_eq hu, solidZonal]
  congr 1
  field_simp

/-- **(B.1)** of [ADW21, Appendix B, p. 23]: `(xy^c)^k = ((xy^c)^k)°_s + (xy^c)_v ((xy^c)^k)'_s`,
`(xy^c)_v = xy^c − (xy^c)₀` the non-real part of `xy^c`. -/
theorem paravectorMulConj_pow_eq_sphericalValue_add {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x)) (k : ℕ) :
    paravectorMulConj x y ^ k =
      paravectorSphericalValue x y k +
        (paravectorMulConj x y -
            algebraMap ℝ _ (cliffordScalarCoord n (paravectorMulConj x y))) *
          paravectorSphericalDerivative x y k := by
  rw [paravectorSphericalValue_eq]
  rcases k with _ | k
  · rw [paravectorSphericalDerivative_zero, mul_zero, add_zero, pow_zero,
      cliffordScalarCoord_one, map_one]
  obtain ⟨β, h⟩ := exists_paravectorMulConj_pow_succ x y k
  rw [paravectorSphericalDerivative_succ_eq hu, cliffordScalarCoord_pow_succ_of_eq h,
    cliffordScalarCoord_paravectorMulConj, h]
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  module

/-- `(q^{k+1})₀ = (|x||y|)^{k+1} C¹_{k+1}(w) − ⟨x, y⟩ (|x||y|)ᵏ C¹_k(w)`. -/
private theorem cliffordScalarCoord_paravectorMulConj_pow_succ
    (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    cliffordScalarCoord n (paravectorMulConj x y ^ (k + 1)) =
      solidGegenbauer 1 (k + 1) x y - inner ℝ x y * solidGegenbauer 1 k x y := by
  rcases k with _ | k
  · rw [zero_add, pow_one, cliffordScalarCoord_paravectorMulConj, solidGegenbauer_one_one,
      solidGegenbauer_one_zero]
    ring
  · rw [paravectorMulConj_pow_add_two, map_sub, map_smul, map_smul,
      cliffordScalarCoord_paravectorMulConj, cliffordScalarCoord_one, smul_eq_mul, smul_eq_mul,
      solidGegenbauer_one_add_two]
    ring

/-- **Lemma B.2, (B.2)** of [ADW21, p. 25]:
`((xy^c)^k)₀ = ((xy^c)^{k+1})'_s − ⟨x, y⟩((xy^c)^k)'_s`, wherever `xy^c − yx^c` is invertible. -/
theorem algebraMap_cliffordScalarCoord_pow_eq_sphericalDerivative
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : IsUnit (paravectorMulConj x y - paravectorMulConj y x)) (k : ℕ) :
    algebraMap ℝ _ (cliffordScalarCoord n (paravectorMulConj x y ^ k)) =
      paravectorSphericalDerivative x y (k + 1) -
        inner ℝ x y • paravectorSphericalDerivative x y k := by
  rcases k with _ | k
  · rw [paravectorSphericalDerivative_zero, smul_zero, sub_zero,
      paravectorSphericalDerivative_succ_eq hu, solidGegenbauer_one_zero, pow_zero,
      cliffordScalarCoord_one]
  · rw [paravectorSphericalDerivative_succ_eq hu, paravectorSphericalDerivative_succ_eq hu,
      cliffordScalarCoord_paravectorMulConj_pow_succ, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, sub_smul]

/-- **The display after Lemma B.2** [ADW21, p. 26], `k ≥ 1` (written `k + 1`), for all `x`, `y`:
`((xy^c)^{k+1})₀ = Z¹_{k+1}(x, y)/(k + 2) − ⟨x, y⟩ Z¹_k(x, y)/(k + 1)`. -/
theorem cliffordScalarCoord_paravectorMulConj_pow_succ_eq_solidZonal
    (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    cliffordScalarCoord n (paravectorMulConj x y ^ (k + 1)) =
      ((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x y -
        inner ℝ x y * (((k : ℝ) + 1)⁻¹ * solidZonal 1 k x y) := by
  rw [cliffordScalarCoord_paravectorMulConj_pow_succ, solidZonal, solidZonal]
  generalize solidGegenbauer 1 (k + 1) x y = a
  generalize solidGegenbauer 1 k x y = b
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **The second display after Lemma B.2** [ADW21, p. 26], `k ≥ 1` (written `k + 1`):
`((xy^c)^{k+1})₀ = (C¹_{k+1}(w) − w C¹_k(w)) (|x||y|)^{k+1}`, `w = ⟨x, y⟩/(|x||y|)`. -/
theorem cliffordScalarCoord_paravectorMulConj_pow_succ_eq_gegenbauer
    (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    cliffordScalarCoord n (paravectorMulConj x y ^ (k + 1)) =
      ((gegenbauerPolynomial 1 (k + 1)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) -
          inner ℝ x y / (‖x‖ * ‖y‖) *
            (gegenbauerPolynomial 1 k).eval (inner ℝ x y / (‖x‖ * ‖y‖))) *
        (‖x‖ * ‖y‖) ^ (k + 1) := by
  have hs := inner_div_mul_norm_mul_norm x y
  rw [cliffordScalarCoord_paravectorMulConj_pow_succ, solidGegenbauer, solidGegenbauer]
  set w := inner ℝ x y / (‖x‖ * ‖y‖)
  rw [← hs]
  ring

/-! ## The coefficient identity of the proof of Lemma B.1 -/

/-- The generating polynomial `∑_m C(n, 2m+1) (1 + X)^m`. -/
private def oddChoosePoly (n : ℕ) : ℕ[X] :=
  ∑ m ∈ Finset.range (n + 1), (n.choose (2 * m + 1) : ℕ[X]) * (X + 1) ^ m

/-- The generating polynomial `∑_m C(n, 2m) (1 + X)^m`. -/
private def evenChoosePoly (n : ℕ) : ℕ[X] :=
  ∑ m ∈ Finset.range (n + 1), (n.choose (2 * m) : ℕ[X]) * (X + 1) ^ m

private theorem oddChoosePoly_succ (n : ℕ) :
    oddChoosePoly (n + 1) = evenChoosePoly n + oddChoosePoly n := by
  rw [oddChoosePoly, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n + 1 < _),
    Nat.cast_zero, zero_mul, add_zero, evenChoosePoly, oddChoosePoly, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Nat.choose_succ_succ', Nat.cast_add, add_mul]

private theorem evenChoosePoly_succ (n : ℕ) :
    evenChoosePoly (n + 1) = evenChoosePoly n + (X + 1) * oddChoosePoly n := by
  have hA : (X + 1) * oddChoosePoly n =
      ∑ m ∈ Finset.range (n + 1), (n.choose (2 * m + 1) : ℕ[X]) * (X + 1) ^ (m + 1) := by
    rw [oddChoosePoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  have hL : evenChoosePoly (n + 1) =
      ∑ m ∈ Finset.range (n + 1), (n.choose (2 * m + 1) : ℕ[X]) * (X + 1) ^ (m + 1) +
        ∑ m ∈ Finset.range (n + 1), (n.choose (2 * (m + 1)) : ℕ[X]) * (X + 1) ^ (m + 1) + 1 := by
    rw [evenChoosePoly, Finset.sum_range_succ', ← Finset.sum_add_distrib]
    simp only [mul_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ', Nat.cast_add, add_mul]
  have hE : evenChoosePoly n =
      ∑ m ∈ Finset.range (n + 1), (n.choose (2 * (m + 1)) : ℕ[X]) * (X + 1) ^ (m + 1) + 1 := by
    rw [evenChoosePoly, Finset.sum_range_succ',
      Finset.sum_range_succ (fun m => (n.choose (2 * (m + 1)) : ℕ[X]) * (X + 1) ^ (m + 1)) n,
      Nat.choose_eq_zero_of_lt (by omega : n < 2 * (n + 1))]
    simp
  rw [hL, hE, hA]
  ring

private theorem oddChoosePoly_add_two (n : ℕ) :
    oddChoosePoly (n + 2) =
      oddChoosePoly (n + 1) + oddChoosePoly (n + 1) + X * oddChoosePoly n := by
  rw [oddChoosePoly_succ (n + 1), evenChoosePoly_succ, oddChoosePoly_succ]
  ring

private theorem coeff_oddChoosePoly (n r : ℕ) :
    (oddChoosePoly n).coeff r =
      ∑ m ∈ Finset.range (n + 1), n.choose (2 * m + 1) * m.choose r := by
  simp only [oddChoosePoly, finsetSum_coeff, ← C_eq_natCast, coeff_C_mul, coeff_X_add_one_pow,
    Nat.cast_id]

/-- `2^{n−2r} C(n−r, r)` satisfies the recurrence of the coefficients of `oddChoosePoly`. -/
private theorem two_pow_mul_choose_add_two (n r : ℕ) :
    2 ^ (n + 2 - 2 * (r + 1)) * (n + 2 - (r + 1)).choose (r + 1) =
      2 * (2 ^ (n + 1 - 2 * (r + 1)) * (n + 1 - (r + 1)).choose (r + 1)) +
        2 ^ (n - 2 * r) * (n - r).choose r := by
  rcases Nat.lt_or_ge n (2 * r) with h | h
  · have h1 : (n + 2 - (r + 1)).choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (n + 1 - (r + 1)).choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h3 : (n - r).choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h1, h2, h3]; ring
  · rw [show n + 2 - (r + 1) = (n - r) + 1 by omega, Nat.choose_succ_succ',
      show n + 1 - (r + 1) = n - r by omega, show n + 2 - 2 * (r + 1) = n - 2 * r by omega]
    rcases Nat.eq_or_lt_of_le h with h' | h'
    · rw [← h', show 2 * r - r = r by omega, Nat.choose_eq_zero_of_lt (by omega : r < r + 1)]
      ring
    · rw [show n + 1 - 2 * (r + 1) = n - 2 * r - 1 by omega]
      have : 2 ^ (n - 2 * r) = 2 * 2 ^ (n - 2 * r - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; ring

/-- The coefficients of `oddChoosePoly (n + 1)`: `2^{n−2r} C(n−r, r)`. -/
private theorem coeff_oddChoosePoly_succ (n r : ℕ) :
    (oddChoosePoly (n + 1)).coeff r = 2 ^ (n - 2 * r) * (n - r).choose r := by
  induction n using Nat.twoStepInduction generalizing r with
  | zero => rw [coeff_oddChoosePoly]; simp [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt]
  | one =>
      rw [coeff_oddChoosePoly]
      rcases r with _ | r <;> simp [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt]
  | more n ih1 ih2 =>
      rw [show n + 2 + 1 = (n + 1) + 2 by ring, oddChoosePoly_add_two, coeff_add, coeff_add]
      rcases r with _ | r
      · rw [coeff_X_mul_zero, ih2, add_zero]
        simp only [mul_zero, Nat.sub_zero, Nat.choose_zero_right, mul_one]
        ring
      · rw [coeff_X_mul, ih2, ih1, two_pow_mul_choose_add_two]
        ring

/-- **The coefficient identity of the proof of Lemma B.1** [ADW21, p. 25]: for `r ≤ ⌊k/2⌋`,
`∑_{ℓ=0}^{⌊k/2⌋−r} C(k+1, 2(r+ℓ)+1) C(r+ℓ, ℓ) = 2^{k−2r} C(k−r, r)`.  The paper evaluates it with
Gauss's hypergeometric theorem; here it is the coefficient of `Xʳ` in
`∑_m C(k+1, 2m+1)(1 + X)^m`, computed from the recurrence `O_{n+2} = 2O_{n+1} + X O_n`. -/
theorem sum_choose_mul_choose_eq {k r : ℕ} (hr : r ≤ k / 2) :
    ∑ ℓ ∈ Finset.range (k / 2 - r + 1), (k + 1).choose (2 * (r + ℓ) + 1) * (r + ℓ).choose ℓ =
      2 ^ (k - 2 * r) * (k - r).choose r := by
  rw [← coeff_oddChoosePoly_succ, coeff_oddChoosePoly]
  have h1 : ∑ m ∈ Finset.range (k / 2 + 1), (k + 1).choose (2 * m + 1) * m.choose r =
      ∑ m ∈ Finset.range (k + 1 + 1), (k + 1).choose (2 * m + 1) * m.choose r := by
    refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun m hm hm' => ?_
    rw [Finset.mem_range] at hm'
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
  rw [← h1, show k / 2 + 1 = r + (k / 2 - r + 1) by omega,
    Finset.sum_range_add (fun m => (k + 1).choose (2 * m + 1) * m.choose r) r]
  have h0 : ∑ m ∈ Finset.range r, (k + 1).choose (2 * m + 1) * m.choose r = 0 :=
    Finset.sum_eq_zero fun m hm => by
      rw [Finset.mem_range] at hm; rw [Nat.choose_eq_zero_of_lt hm, mul_zero]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Nat.choose_symm_add]

end CliffordAnalysis
