/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.GegenbauerVectorPolynomial
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# The special Clifford–Jacobi polynomials as real polynomials in the vector variable

Clifford-free.  With the Dirac operator `D_μ` on polynomials in the vector variable
(`ClassicalAnalysis/SpecialFunctions/GegenbauerVectorPolynomial.lean`, `μ = m + 2k`) and `1 + |x|² = 1 − x²`:

* `weightedVectorSeq μ γ p` — the polynomials `p_ℓ` with `(−∂)^ℓ((1 + |x|²)^γ p(x) P_k) = (1 + |x|²)^{γ−ℓ} p_ℓ(x) P_k`:
  `p₀ = p`, `p_{ℓ+1} = −2(γ − ℓ) X p_ℓ − (1 − X²) D_μ p_ℓ`; for `p = 1` the Clifford–Gegenbauer polynomials
  (`weightedVectorSeq_one`);
* `jacobiVector μ β ℓ` — **the (generalized) special Clifford–Jacobi polynomials** `J_{ℓ,β,k}` of [BDeSS06d, §4.1]:
  `J₀ = 1`, `J_{ℓ+1} = 2(ℓ − β) X J_ℓ + (X − 1) D_μ((1 + X) J_ℓ)` (the recurrence of [BDeSS06d, p. 192]), so that
  `(1 + X) J_ℓ = p_ℓ` for `p = 1 + X` (`one_add_X_mul_jacobiVector`) and, for `γ ≠ −1`,
  `(1 + X) J_{ℓ,γ} = G_{ℓ,γ} − G_{ℓ+1,γ+1}/(2(γ + 1))` (`one_add_X_mul_jacobiVector_eq_gegenbauer`);
* `jacobiVector_one`, `jacobiVector_two`, `jacobiVector_three` — `J₁`–`J₃` as printed;
* `natDegree_jacobiVector_le`, `coeff_jacobiVector_self` — `J_ℓ` has degree at most `ℓ`, with the top coefficient
  `∏_{i<ℓ} −(2(β − i) + B_{i+1})`;
* `exists_weightedVectorSeq_one_add_X_pow` — [BDeSS06d, Remark 4.1]: for the weight `(1 + x)^n (1 + |x|²)^β` the
  polynomials `p_ℓ` are `(1 + X) J_{ℓ,β,n}` with `J_{ℓ,β,n}` of degree at most `n + ℓ − 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace ClassicalAnalysis

/-! ## The weighted sequence -/

/-- **The weighted sequence** `p₀ = p`, `p_{ℓ+1} = −2(γ − ℓ) X p_ℓ − (1 − X²) D_μ p_ℓ`. -/
def weightedVectorSeq (μ γ : ℝ) (p : ℝ[X]) : ℕ → ℝ[X]
  | 0 => p
  | ℓ + 1 => -(C (2 * (γ - ℓ)) * X * weightedVectorSeq μ γ p ℓ) -
      (1 - X ^ 2) * vectorDirac μ (weightedVectorSeq μ γ p ℓ)

theorem weightedVectorSeq_zero (μ γ : ℝ) (p : ℝ[X]) : weightedVectorSeq μ γ p 0 = p := rfl

theorem weightedVectorSeq_succ (μ γ : ℝ) (p : ℝ[X]) (ℓ : ℕ) :
    weightedVectorSeq μ γ p (ℓ + 1) = -(C (2 * (γ - ℓ)) * X * weightedVectorSeq μ γ p ℓ) -
      (1 - X ^ 2) * vectorDirac μ (weightedVectorSeq μ γ p ℓ) := rfl

/-- For `p = 1` the weighted sequence is the Clifford–Gegenbauer sequence. -/
theorem weightedVectorSeq_one (μ γ : ℝ) (ℓ : ℕ) : weightedVectorSeq μ γ 1 ℓ = gegenbauerVector μ γ ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [weightedVectorSeq_succ, gegenbauerVector_succ, ih]

theorem weightedVectorSeq_add (μ γ : ℝ) (p q : ℝ[X]) (ℓ : ℕ) :
    weightedVectorSeq μ γ (p + q) ℓ = weightedVectorSeq μ γ p ℓ + weightedVectorSeq μ γ q ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [weightedVectorSeq_succ, weightedVectorSeq_succ, weightedVectorSeq_succ, ih, vectorDirac_add]; ring

theorem weightedVectorSeq_C_mul (μ γ c : ℝ) (p : ℝ[X]) (ℓ : ℕ) :
    weightedVectorSeq μ γ (C c * p) ℓ = C c * weightedVectorSeq μ γ p ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih => rw [weightedVectorSeq_succ, weightedVectorSeq_succ, ih, vectorDirac_C_mul]; ring

/-- The shift: the sequence with `γ + 1` started one step later is the sequence with `γ`,
`p^{(γ+1)}_{ℓ+1} = T_ℓ^{(γ)} p^{(γ+1)}_ℓ`-wise: `weightedVectorSeq μ (γ + 1) p (ℓ + 1)` from `p` equals the sequence
with `γ` started at `weightedVectorSeq μ (γ + 1) p 1`. -/
theorem weightedVectorSeq_shift (μ γ : ℝ) (p : ℝ[X]) (ℓ : ℕ) :
    weightedVectorSeq μ (γ + 1) p (ℓ + 1) = weightedVectorSeq μ γ (weightedVectorSeq μ (γ + 1) p 1) ℓ := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [weightedVectorSeq_succ, ih, weightedVectorSeq_succ μ γ]
    push_cast
    ring_nf

/-! ## The special Clifford–Jacobi polynomials -/

/-- **The (generalized) special Clifford–Jacobi polynomials** `J_{ℓ,β,k}` [BDeSS06d, §4.1], `μ = m + 2k`:
`J₀ = 1`, `J_{ℓ+1} = 2(ℓ − β) X J_ℓ + (X − 1) D_μ((1 + X) J_ℓ)`. -/
def jacobiVector (μ β : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | ℓ + 1 => C (2 * (ℓ - β)) * X * jacobiVector μ β ℓ + (X - 1) * vectorDirac μ ((1 + X) * jacobiVector μ β ℓ)

theorem jacobiVector_zero (μ β : ℝ) : jacobiVector μ β 0 = 1 := rfl

theorem jacobiVector_succ (μ β : ℝ) (ℓ : ℕ) :
    jacobiVector μ β (ℓ + 1) =
      C (2 * (ℓ - β)) * X * jacobiVector μ β ℓ + (X - 1) * vectorDirac μ ((1 + X) * jacobiVector μ β ℓ) := rfl

/-- **`(1 + X) J_ℓ` is the weighted sequence of `1 + X`**. -/
theorem one_add_X_mul_jacobiVector (μ β : ℝ) (ℓ : ℕ) :
    (1 + X) * jacobiVector μ β ℓ = weightedVectorSeq μ β (1 + X) ℓ := by
  induction ℓ with
  | zero => simp [jacobiVector_zero, weightedVectorSeq_zero]
  | succ ℓ ih =>
    rw [jacobiVector_succ, weightedVectorSeq_succ, ← ih]
    rw [show (C (2 * (β - ℓ)) : ℝ[X]) = -C (2 * (ℓ - β)) by rw [← C_neg]; congr 1; ring]
    ring

/-- **The Clifford–Gegenbauer form**: for `γ ≠ −1`, `(1 + X) J_{ℓ,γ} = G_{ℓ,γ} − G_{ℓ+1,γ+1}/(2(γ + 1))`. -/
theorem one_add_X_mul_jacobiVector_eq_gegenbauer (μ : ℝ) {γ : ℝ} (hγ : γ + 1 ≠ 0) (ℓ : ℕ) :
    (1 + X) * jacobiVector μ γ ℓ =
      gegenbauerVector μ γ ℓ - C (1 / (2 * (γ + 1))) * gegenbauerVector μ (γ + 1) (ℓ + 1) := by
  have h1 : weightedVectorSeq μ (γ + 1) 1 1 = C (-2 * (γ + 1)) * X := by
    rw [weightedVectorSeq_one, gegenbauerVector_one]
  have hseed : (1 + X : ℝ[X]) = 1 - C (1 / (2 * (γ + 1))) * (C (-2 * (γ + 1)) * X) := by
    rw [← mul_assoc, ← C_mul, show 1 / (2 * (γ + 1)) * (-2 * (γ + 1)) = -1 by field_simp]
    simp
  rw [one_add_X_mul_jacobiVector, ← weightedVectorSeq_one, ← weightedVectorSeq_one, weightedVectorSeq_shift, h1,
    hseed, sub_eq_add_neg, weightedVectorSeq_add, ← neg_mul, ← C_neg, weightedVectorSeq_C_mul, C_neg, neg_mul,
    ← sub_eq_add_neg]

/-! ## `J₁`–`J₃` -/

theorem vectorDirac_X (μ : ℝ) : vectorDirac μ X = C (-μ) := by
  have h := vectorDirac_X_pow μ 0
  rw [zero_add, pow_one, pow_zero, mul_one, vectorDiracConstant_one] at h
  exact h

theorem vectorDirac_X_sq (μ : ℝ) : vectorDirac μ (X ^ 2) = C (-2) * X := by
  have h := vectorDirac_X_pow μ 1
  rwa [show 1 + 1 = 2 from rfl, vectorDiracConstant_two, pow_one] at h

theorem vectorDirac_X_cube (μ : ℝ) : vectorDirac μ (X ^ 3) = C (-(μ + 2)) * X ^ 2 := by
  have h := vectorDirac_X_pow μ 2
  rwa [show 2 + 1 = 3 from rfl, vectorDiracConstant_three] at h

theorem vectorDirac_X_four (μ : ℝ) : vectorDirac μ (X ^ 4) = C (-4) * X ^ 3 := by
  have h := vectorDirac_X_pow μ 3
  rwa [show 3 + 1 = 4 from rfl, vectorDiracConstant_four] at h

theorem vectorDirac_C_mul_X_pow (μ c : ℝ) (j : ℕ) :
    vectorDirac μ (C c * X ^ j) = C c * vectorDirac μ (X ^ j) := vectorDirac_C_mul μ c _

/-- **`J₁ = μ − (2β + μ) X`** [BDeSS06d, p. 193]: `J_{1,β} = m − (2β + m)x`, and for `μ = 2k + m` the generalized
`J_{1,β,k} = 2k + m − (2k + m + 2β)x` of the preprint (p. 29). -/
theorem jacobiVector_one (μ β : ℝ) : jacobiVector μ β 1 = C μ - C (2 * β + μ) * X := by
  simp only [jacobiVector_succ, jacobiVector_zero, mul_one, vectorDirac_add, vectorDirac_one, vectorDirac_X,
    Nat.cast_zero, zero_sub, zero_add, C_neg, C_mul, C_add]
  ring

/-- **`J₂ = −2βμ − 4βX + 2β(2β + μ)X²`** [BDeSS06d, p. 193], and its generalized form of the preprint (p. 29). -/
theorem jacobiVector_two (μ β : ℝ) :
    jacobiVector μ β 2 = C (-2 * β * μ) - C (4 * β) * X + C (2 * β * (2 * β + μ)) * X ^ 2 := by
  rw [show jacobiVector μ β 2 = _ from jacobiVector_succ μ β 1, jacobiVector_one]
  have e : (1 + X) * (C μ - C (2 * β + μ) * X) = C μ + C (-(2 * β)) * X + C (-(2 * β + μ)) * X ^ 2 := by
    simp only [C_neg, C_add, C_mul]; ring
  rw [e, vectorDirac_add, vectorDirac_add, vectorDirac_C, vectorDirac_C_mul, vectorDirac_C_mul, vectorDirac_X,
    vectorDirac_X_sq]
  refine Polynomial.funext fun z => ?_
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_zero, Nat.cast_one]
  ring

/-- **`J₃`** [BDeSS06d, p. 193], as printed, for `μ = m`. -/
theorem jacobiVector_three (μ β : ℝ) :
    jacobiVector μ β 3 = C (-2 * β * μ * (μ + 2)) + C (2 * β * (2 * β * μ + 4 * β - 4 + μ ^ 2)) * X +
      C (2 * β * (-4 + 4 * β + 2 * β * μ + μ ^ 2)) * X ^ 2 + C (2 * β * (2 * β + μ) * (2 - 2 * β - μ)) * X ^ 3 := by
  rw [show jacobiVector μ β 3 = _ from jacobiVector_succ μ β 2, jacobiVector_two]
  have e : (1 + X) * (C (-2 * β * μ) - C (4 * β) * X + C (2 * β * (2 * β + μ)) * X ^ 2) =
      C (-2 * β * μ) + C (-2 * β * μ - 4 * β) * X + C (2 * β * (2 * β + μ) - 4 * β) * X ^ 2 +
        C (2 * β * (2 * β + μ)) * X ^ 3 := by
    simp only [C_neg, C_add, C_mul, C_sub]; ring
  rw [e, vectorDirac_add, vectorDirac_add, vectorDirac_add, vectorDirac_C, vectorDirac_C_mul, vectorDirac_C_mul,
    vectorDirac_C_mul, vectorDirac_X, vectorDirac_X_sq, vectorDirac_X_cube]
  refine Polynomial.funext fun z => ?_
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one, eval_zero, Nat.cast_ofNat]
  ring

/-! ## Degree and top coefficient -/

theorem coeff_vectorDirac_eq_zero_of_le {μ : ℝ} {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) {i : ℕ} (hi : n ≤ i) :
    (vectorDirac μ p).coeff i = 0 := by
  rw [coeff_vectorDirac, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, neg_zero]

/-- **`J_ℓ` has degree at most `ℓ`** and its coefficient of `X^ℓ` is `∏_{i<ℓ} −(2(β − i) + B_{i+1})`. -/
theorem jacobiVector_coeff_top (μ β : ℝ) (ℓ : ℕ) :
    (jacobiVector μ β ℓ).natDegree ≤ ℓ ∧
      (jacobiVector μ β ℓ).coeff ℓ = ∏ i ∈ range ℓ, -(2 * (β - i) + vectorDiracConstant μ (i + 1)) := by
  induction ℓ with
  | zero => simp [jacobiVector_zero]
  | succ ℓ ih =>
    obtain ⟨hd, hc⟩ := ih
    have h1 : ((1 + X) * jacobiVector μ β ℓ).natDegree ≤ ℓ + 1 := by
      refine natDegree_mul_le.trans ?_
      have : (1 + X : ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
      omega
    have hc1 : ((1 + X) * jacobiVector μ β ℓ).coeff (ℓ + 1) = (jacobiVector μ β ℓ).coeff ℓ := by
      rw [add_mul, one_mul, coeff_add, coeff_X_mul, coeff_eq_zero_of_natDegree_lt (by omega), zero_add]
    have hD := (natDegree_le_iff_coeff_eq_zero.2 fun i (hi : ℓ < i) =>
      coeff_vectorDirac_eq_zero_of_le (μ := μ) h1 (by omega : ℓ + 1 ≤ i))
    rw [jacobiVector_succ]
    constructor
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        have : (C (2 * ((ℓ : ℝ) - β)) * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
        omega
      · refine natDegree_mul_le.trans ?_
        have : (X - 1 : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (max_le natDegree_X_le (by simp))
        omega
    · rw [coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, sub_mul, coeff_sub, coeff_X_mul, one_mul,
        coeff_vectorDirac, hc1, coeff_eq_zero_of_natDegree_lt (p := vectorDirac μ _) (by omega),
        Finset.prod_range_succ, hc]
      ring

theorem natDegree_jacobiVector_le (μ β : ℝ) (ℓ : ℕ) : (jacobiVector μ β ℓ).natDegree ≤ ℓ :=
  (jacobiVector_coeff_top μ β ℓ).1

theorem coeff_jacobiVector_self (μ β : ℝ) (ℓ : ℕ) :
    (jacobiVector μ β ℓ).coeff ℓ = ∏ i ∈ range ℓ, -(2 * (β - i) + vectorDiracConstant μ (i + 1)) :=
  (jacobiVector_coeff_top μ β ℓ).2

/-! ## [BDeSS06d, Remark 4.1]: the weight `(1 + x)^n (1 + |x|²)^β` -/

/-- **`1 + X` divides every `p_ℓ` of `(1 + X)p`**. -/
theorem dvd_weightedVectorSeq (μ γ : ℝ) (p : ℝ[X]) (ℓ : ℕ) : (1 + X) ∣ weightedVectorSeq μ γ ((1 + X) * p) ℓ := by
  induction ℓ with
  | zero => exact dvd_mul_right _ _
  | succ ℓ ih =>
    rw [weightedVectorSeq_succ]
    refine dvd_sub (dvd_neg.2 (dvd_mul_of_dvd_right ih _)) ?_
    exact dvd_mul_of_dvd_left ⟨1 - X, by ring⟩ _

theorem natDegree_vectorDirac_le (μ : ℝ) (p : ℝ[X]) : (vectorDirac μ p).natDegree ≤ p.natDegree - 1 :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => coeff_vectorDirac_eq_zero_of_le le_rfl (by
    have : p.natDegree - 1 < i := hi
    omega)

theorem natDegree_weightedVectorSeq_le (μ γ : ℝ) (p : ℝ[X]) (ℓ : ℕ) :
    (weightedVectorSeq μ γ p ℓ).natDegree ≤ p.natDegree + ℓ := by
  induction ℓ with
  | zero => simp [weightedVectorSeq_zero]
  | succ ℓ ih =>
    rw [weightedVectorSeq_succ]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [natDegree_neg]
      refine natDegree_mul_le.trans ?_
      have : (C (2 * (γ - (ℓ : ℝ))) * X : ℝ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
      omega
    · rcases Nat.eq_zero_or_pos (weightedVectorSeq μ γ p ℓ).natDegree with h0 | hpos
      · rw [eq_C_of_natDegree_eq_zero h0, vectorDirac_C, mul_zero, natDegree_zero]; omega
      refine natDegree_mul_le.trans ?_
      have h2 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_pow_le.trans (by simp)))
      have h3 := natDegree_vectorDirac_le μ (weightedVectorSeq μ γ p ℓ)
      omega

/-- **[BDeSS06d, Remark 4.1]**: for the weight `(1 + x)^n (1 + |x|²)^β`, `n ≥ 1`, `p_ℓ = (1 + X) J_{ℓ,β,n}` with
`J_{ℓ,β,n}` of degree at most `n + ℓ − 1`. -/
theorem exists_weightedVectorSeq_one_add_X_pow (μ γ : ℝ) {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) :
    ∃ J : ℝ[X], weightedVectorSeq μ γ ((1 + X) ^ n) ℓ = (1 + X) * J ∧ J.natDegree ≤ n + ℓ - 1 := by
  have hpow : (1 + X : ℝ[X]) ^ n = (1 + X) * (1 + X) ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  obtain ⟨J, hJ⟩ := dvd_weightedVectorSeq μ γ ((1 + X) ^ (n - 1)) ℓ
  rw [← hpow] at hJ
  refine ⟨J, hJ, ?_⟩
  rcases eq_or_ne J 0 with rfl | hJ0
  · simp
  have hd := natDegree_weightedVectorSeq_le μ γ ((1 + X) ^ n) ℓ
  have h1 : (1 + X : ℝ[X]).natDegree = 1 := by rw [add_comm, ← C_1, natDegree_X_add_C]
  have hX : (1 + X : ℝ[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [h1]; exact one_pos)
  rw [hJ, natDegree_mul hX hJ0, h1, natDegree_pow, h1, mul_one] at hd
  omega

/-! ## `(1 + X)^n` does not factor out for `n ≥ 2` -/

/-- `2 D_μ p(−1) = −2p'(−1) + (μ − 1)(p(−1) − p(1))`. -/
theorem two_mul_eval_neg_one_vectorDirac (μ : ℝ) (p : ℝ[X]) :
    2 * (vectorDirac μ p).eval (-1) = -2 * (derivative p).eval (-1) + (μ - 1) * (p.eval (-1) - p.eval 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [vectorDirac_add, derivative_add, eval_add]; linarith
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, vectorDirac_C_mul]
    rcases n with _ | i
    · simp [vectorDirac_one]
    · rw [vectorDirac_X_pow]
      simp only [eval_mul, eval_C, eval_pow, eval_X, derivative_C_mul_X_pow, one_pow, mul_one]
      rcases Nat.even_or_odd i with h | h
      · have h1 : ¬ Even (i + 1) := by simpa [Nat.even_add_one] using h
        simp only [vectorDiracConstant, h1, ↓reduceIte, h.neg_one_pow, (h.add_one).neg_one_pow,
          Nat.add_sub_cancel]
        push_cast; ring
      · have h1 : Even (i + 1) := h.add_one
        simp only [vectorDiracConstant, h1, ↓reduceIte, h.neg_one_pow, h1.neg_one_pow, Nat.add_sub_cancel]
        push_cast; ring

/-- `D_μ((1 + X)^n)(−1) = −(μ − 1) 2^{n−1}`, `n ≥ 2`. -/
theorem eval_neg_one_vectorDirac_one_add_X_pow (μ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (vectorDirac μ ((1 + X) ^ n)).eval (-1) = -(μ - 1) * 2 ^ (n - 1) := by
  have h := two_mul_eval_neg_one_vectorDirac μ ((1 + X) ^ n)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [derivative_pow, derivative_add, derivative_one, derivative_X, eval_mul, eval_pow, eval_add,
    eval_one, eval_X, zero_add, add_neg_cancel] at h
  rw [show k + 2 - 1 = k + 1 by omega]
  norm_num [pow_succ] at h ⊢
  linarith

/-- **[BDeSS06d, Remark 4.1], the obstruction**: for `n ≥ 2` and `μ ≠ 1` the factor `(1 + X)^n` does not divide
the first polynomial of the weight `(1 + X)^n (1 + |x|²)^γ`. -/
theorem not_one_add_X_pow_dvd_weightedVectorSeq {μ : ℝ} (hμ : μ ≠ 1) (γ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ¬ (1 + X) ^ n ∣ weightedVectorSeq μ γ ((1 + X) ^ n) 1 := by
  intro h
  have h2 : (1 + X : ℝ[X]) * (1 + X) ∣ weightedVectorSeq μ γ ((1 + X) ^ n) 1 := by
    rw [← sq]; exact (pow_dvd_pow (1 + X) hn).trans h
  have hfirst : (1 + X : ℝ[X]) * (1 + X) ∣ C (2 * (γ - ((0 : ℕ) : ℝ))) * X * (1 + X) ^ n :=
    Dvd.dvd.mul_left (by rw [← sq]; exact pow_dvd_pow _ hn) _
  rw [weightedVectorSeq_succ, weightedVectorSeq_zero] at h2
  have h3 : (1 + X : ℝ[X]) * (1 + X) ∣ (1 + X) * ((1 - X) * vectorDirac μ ((1 + X) ^ n)) := by
    convert (dvd_neg.2 hfirst).sub h2 using 1
    ring
  have hX : (1 + X : ℝ[X]) ≠ 0 := by
    rw [add_comm, ← C_1]; exact X_add_C_ne_zero 1
  rw [mul_dvd_mul_iff_left hX] at h3
  have h5 : X - C (-1) ∣ (1 - X) * vectorDirac μ ((1 + X) ^ n) := by
    rw [show X - C (-1) = (1 + X : ℝ[X]) by simp [add_comm]]; exact h3
  have h4 := dvd_iff_isRoot.1 h5
  rw [IsRoot, eval_mul, eval_sub, eval_one, eval_X, eval_neg_one_vectorDirac_one_add_X_pow μ hn] at h4
  have : (μ - 1) * 2 ^ (n - 1) ≠ 0 := mul_ne_zero (sub_ne_zero.2 hμ) (by positivity)
  apply this
  linarith

/-- **The degree can drop**: `J_{1,−μ/2} = μ` is constant. -/
theorem jacobiVector_one_natDegree_lt (μ : ℝ) : (jacobiVector μ (-μ / 2) 1).natDegree < 1 := by
  rw [jacobiVector_one, show 2 * (-μ / 2) + μ = 0 by ring, C_0, zero_mul, sub_zero, natDegree_C]
  exact one_pos

end ClassicalAnalysis
