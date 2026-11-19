/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AppellPolynomial
public import Mathlib.RingTheory.Binomial

/-!
# The Appell polynomials in Pochhammer form

[DDG23, (4.8), p. 14] writes the Appell polynomials as `Q_k^m(x) = ∑_j T_j^k(m) x̄^{k−j} xʲ`,

`T_j^k(m) = k!/(m)_k · ((m+1)/2)_{k−j} ((m−1)/2)_j/((k−j)! j!)`   (`appellPochhammerCoeff`),

in the paravector `x = x₀ + x` and `x̄ = x₀ − x`, and states that they are monogenic, Appell and
`1` at `1`, the last as `∑_j T_j^k(m) = 1`. For `n = m ≥ 1`:

* `∑_j T_j^k(n) = 1` (`sum_appellPochhammerCoeff`, (4.8) iii)): Chu–Vandermonde for rising
  factorials,
  `∑_j (c + 1)_{k−j} (c)_j/((k−j)! j!) = (2c + 1)_k/k!` (`sum_appellPochT`, from mathlib's
  `Ring.descPochhammer_smeval_add`);
* with the bars exchanged, `∑_j T_j^k(n) xᵏ⁻ʲ x̄ʲ = Q_k` (`appellPochhammerPolynomial_eq`), the
  library's Appell polynomial of `Axial/AppellPolynomial.lean`, so it is monogenic, Appell and
  `x₀ᵏ` on the axis;
* as printed, `∑_j T_j^k(n) x̄ᵏ⁻ʲ xʲ = Q_k(x₀, −x)` is not monogenic for any `k ≥ 1`
  (`ckDirac_printedAppellPochhammerPolynomial_ne_zero`), extending `Axial/AppellPrinted.lean`
  (`k = 1`).

## The argument

The axial polynomials are modelled by `ℝ[T, V]`, `T ↦ x₀`, `V ↦ x` (`axialModel`, an algebra map
since `x₀` is central). There `x (∂₀ + D)` is `V (∂_T − ∂_V) − c (1 − σ)`, `c = (n − 1)/2`,
`σ : V ↦ −V` (`ckSpatialPosition_mul_ckDirac_axialModel`): `D(xᵇ) = −κ(b) xᵇ⁻¹` with
`κ(b) = b + c (1 − (−1)ᵇ)`. In the paravectors `A = T + V`, `B = T − V`, `∂_T − ∂_V` is `2∂_B`,
`σ` exchanges `A` and `B`, and `2V = A − B`, so for `∑_j t_j A^{k−j} Bʲ` the condition is

`(A − B) ∑_j j t_j A^{k−j} B^{j−1} = c ∑_j t_j (A^{k−j} Bʲ − B^{k−j} Aʲ)`,

which coefficientwise is `2(i + 1) t_{i+1} − 2i t_i = 2c (t_i − t_{k−i})` (`sub_mul_sum_appellTerm`).
For `t_j = (c + 1)_{k−j} (c)_j/((k−j)! j!)` it follows from `(m + 1) w_{m+1} = (c + m) w_m`,
`(m + 1) u_{m+1} = (c + 1 + m) u_m` and `c u_m = (c + m) w_m` (`appellPochT_local`). The factor `x`
cancels by the linear independence of the axial monomials
(`ckAxialSum_eq_zero_of_ckSpatialPosition_mul`), and the uniqueness of the axial monogenic
polynomial that is `x₀ᵏ` on the axis (`ckAxialSum_eq_ckAppellPolynomial`) identifies the sum.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The Pochhammer coefficients -/

theorem descPochhammer_smeval_real (k : ℕ) (x : ℝ) :
    (descPochhammer ℤ k).smeval x = (descPochhammer ℝ k).eval x := by
  rw [← aeval_eq_smeval, aeval_def, ← eval_map, descPochhammer_map]

theorem ascPochhammer_eval_add_real (k : ℕ) (a b : ℝ) :
    (ascPochhammer ℝ k).eval (a + b) = ∑ ij ∈ antidiagonal k,
      (k.choose ij.1 : ℝ) * ((ascPochhammer ℝ ij.1).eval a * (ascPochhammer ℝ ij.2).eval b) := by
  have h := Ring.descPochhammer_smeval_add (R := ℝ) k (Commute.all (-a) (-b))
  simp only [descPochhammer_smeval_real] at h
  have e : ∀ (m : ℕ) (r : ℝ),
      (ascPochhammer ℝ m).eval r = (-1) ^ m * (descPochhammer ℝ m).eval (-r) := by
    intro m r
    have := ascPochhammer_eval_neg_eq_descPochhammer (R := ℝ) (-r) m
    rw [neg_neg] at this
    exact this
  rw [e, show -(a + b) = -a + -b by ring, h, mul_sum]
  refine sum_congr rfl fun ij hij => ?_
  rw [e, e]
  have : ij.1 + ij.2 = k := mem_antidiagonal.1 hij
  subst this
  rw [pow_add]
  ring

/-- `u_m = (c + 1)_m/m!`. -/
noncomputable def appellPochU (c : ℝ) (m : ℕ) : ℝ := (ascPochhammer ℝ m).eval (c + 1) / m.factorial

/-- `w_m = (c)_m/m!`. -/
noncomputable def appellPochW (c : ℝ) (m : ℕ) : ℝ := (ascPochhammer ℝ m).eval c / m.factorial

theorem succ_mul_appellPochU (c : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * appellPochU c (m + 1) = (c + 1 + m) * appellPochU c m := by
  simp only [appellPochU, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

theorem succ_mul_appellPochW (c : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * appellPochW c (m + 1) = (c + m) * appellPochW c m := by
  simp only [appellPochW, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  field_simp

theorem mul_appellPochU (c : ℝ) (m : ℕ) : c * appellPochU c m = (c + m) * appellPochW c m := by
  have h1 := ascPochhammer_succ_eval (S := ℝ) m c
  have h2 : (ascPochhammer ℝ (m + 1)).eval c = c * (ascPochhammer ℝ m).eval (c + 1) := by
    rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]
  simp only [appellPochU, appellPochW]
  rw [mul_div_assoc', mul_div_assoc', ← h2, h1, mul_comm]

theorem appellPochW_zero_left_of_pos {m : ℕ} (hm : m ≠ 0) : appellPochW 0 m = 0 := by
  simp [appellPochW, hm]

theorem appellPochU_zero_right (c : ℝ) : appellPochU c 0 = 1 := by simp [appellPochU]
theorem appellPochW_zero_right (c : ℝ) : appellPochW c 0 = 1 := by simp [appellPochW]

/-- `(c + k − i) u_i w_{k−i} = (c + i) u_{k−i} w_i`, `c ≥ 0`. -/
theorem appellPochU_mul_appellPochW_symm {c : ℝ} (hc : 0 ≤ c) {i k : ℕ} (hik : i ≤ k) :
    (c + (k - i : ℕ)) * (appellPochU c i * appellPochW c (k - i)) =
      (c + i) * (appellPochU c (k - i) * appellPochW c i) := by
  rcases hc.lt_or_eq with hc | rfl
  · have h1 := mul_appellPochU c i
    have h2 := mul_appellPochU c (k - i)
    apply mul_left_cancel₀ hc.ne'
    linear_combination (appellPochW c (k - i) * (c + ((k - i : ℕ) : ℝ))) * h1 -
      (appellPochW c i * (c + (i : ℝ))) * h2
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · simp [appellPochW_zero_left_of_pos (show k ≠ 0 by omega)]
    · rcases (show i = k ∨ i < k by omega) with rfl | hlt
      · simp [appellPochW_zero_left_of_pos hi.ne']
      · simp [appellPochW_zero_left_of_pos hi.ne',
          appellPochW_zero_left_of_pos (show k - i ≠ 0 by omega)]

/-- The unnormalized coefficients `t_j = u_{k−j} w_j` for `j ≤ k`, zero beyond. -/
noncomputable def appellPochT (c : ℝ) (k j : ℕ) : ℝ :=
  if j ≤ k then appellPochU c (k - j) * appellPochW c j else 0

/-- **The local identity** `2(i + 1) t_{i+1} − 2i t_i = 2c (t_i − t_{k−i})`, `i ≤ k`, `c ≥ 0`. -/
theorem appellPochT_local {c : ℝ} (hc : 0 ≤ c) {i k : ℕ} (hik : i ≤ k) :
    2 * ((i : ℝ) + 1) * appellPochT c k (i + 1) - 2 * i * appellPochT c k i =
      2 * c * (appellPochT c k i - appellPochT c k (k - i)) := by
  rcases (show i = k ∨ i < k by omega) with rfl | hlt
  · simp only [appellPochT, show ¬ i + 1 ≤ i by omega, le_refl, ite_true, ite_false, Nat.sub_self,
      Nat.sub_zero, Nat.zero_le, appellPochU_zero_right, appellPochW_zero_right]
    have := mul_appellPochU c i
    linear_combination 2 * this
  · obtain ⟨m, rfl⟩ : ∃ m, k = i + m + 1 := ⟨k - i - 1, by omega⟩
    simp only [appellPochT, show i + 1 ≤ i + m + 1 by omega, show i ≤ i + m + 1 by omega,
      show i + m + 1 - i ≤ i + m + 1 by omega, ite_true]
    rw [show i + m + 1 - (i + 1) = m by omega, show i + m + 1 - i = m + 1 by omega,
      show i + m + 1 - (m + 1) = i by omega]
    have h1 := succ_mul_appellPochW c i
    have h2 := succ_mul_appellPochU c m
    have h3 := appellPochU_mul_appellPochW_symm hc (show i ≤ i + m + 1 by omega)
    rw [show i + m + 1 - i = m + 1 by omega] at h3
    push_cast at h3
    have hpos : ((m : ℝ) + 1) * (c + (m + 1)) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    linear_combination ((m + 1) * (c + m + 1) * 2 * appellPochU c m) * h1 + (2 * c * (m + 1)) * h3 -
      (2 * (c + i) * appellPochW c i * (m + 1)) * h2

/-- **`∑_j t_j = (2c + 1)_k/k!`**, Chu–Vandermonde. -/
theorem sum_appellPochT (c : ℝ) (k : ℕ) :
    ∑ j ∈ range (k + 1), appellPochT c k j =
      (ascPochhammer ℝ k).eval (2 * c + 1) / k.factorial := by
  rw [show 2 * c + 1 = (c + 1) + c by ring, ascPochhammer_eval_add_real, sum_div,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (k.choose i : ℝ) *
      ((ascPochhammer ℝ i).eval (c + 1) * (ascPochhammer ℝ j).eval c) / k.factorial)]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [appellPochT, ite_eq_left (show k + 1 - 1 - j ≤ k by omega),
    show k + 1 - 1 - j = k - j by omega,
    show k - (k - j) = j by omega]
  simp only [appellPochU, appellPochW]
  rw [Nat.choose_eq_factorial_div_factorial (by omega),
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial (by omega : j ≤ k)) (by positivity)]
  push_cast
  field_simp


/-! ## The identity behind monogenicity -/


theorem sub_mul_sum_appellTerm {R : Type*} [CommRing R] [Algebra ℝ R] (A B : R) (c : ℝ) (k : ℕ)
    (t : ℕ → ℝ) (ht : t (k + 1) = 0)
    (hloc : ∀ i ≤ k, 2 * ((i : ℝ) + 1) * t (i + 1) - 2 * i * t i = 2 * c * (t i - t (k - i))) :
    (A - B) * ∑ j ∈ range (k + 1), ((j : ℝ) * t j) • (A ^ (k - j) * B ^ (j - 1)) =
      c • ∑ j ∈ range (k + 1), t j • (A ^ (k - j) * B ^ j - B ^ (k - j) * A ^ j) := by
  have hL : (A - B) * ∑ j ∈ range (k + 1), ((j : ℝ) * t j) • (A ^ (k - j) * B ^ (j - 1)) =
      ∑ i ∈ range (k + 1), (((i : ℝ) + 1) * t (i + 1) - i * t i) • (A ^ (k - i) * B ^ i) := by
    have h1 : ∀ j ∈ range (k + 1), (A - B) * (((j : ℝ) * t j) • (A ^ (k - j) * B ^ (j - 1))) =
        ((j : ℝ) * t j) • (A ^ (k + 1 - j) * B ^ (j - 1)) -
          ((j : ℝ) * t j) • (A ^ (k - j) * B ^ j) := by
      intro j hj
      have hj' := mem_range.1 hj
      rcases j with _ | j
      · simp
      · rw [mul_smul_comm, ← smul_sub]
        congr 1
        rw [show k + 1 - (j + 1) = k - (j + 1) + 1 by omega, Nat.add_sub_cancel, pow_succ, pow_succ]
        ring
    have h2 : ∑ i ∈ range k, (((i + 1 : ℕ) : ℝ) * t (i + 1)) •
        (A ^ (k + 1 - (i + 1)) * B ^ (i + 1 - 1)) =
        ∑ i ∈ range (k + 1), (((i : ℝ) + 1) * t (i + 1)) • (A ^ (k - i) * B ^ i) := by
      rw [sum_range_succ _ k, ht, mul_zero, zero_smul, add_zero]
      refine sum_congr rfl fun i _ => ?_
      rw [show k + 1 - (i + 1) = k - i by omega, Nat.add_sub_cancel]
      push_cast
      rfl
    rw [mul_sum, sum_congr rfl h1, sum_sub_distrib, sum_range_succ' (fun j => ((j : ℝ) * t j) •
      (A ^ (k + 1 - j) * B ^ (j - 1))), h2, Nat.cast_zero, zero_mul, zero_smul, add_zero,
      ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  have hR : ∑ j ∈ range (k + 1), t j • (B ^ (k - j) * A ^ j) =
      ∑ i ∈ range (k + 1), t (k - i) • (A ^ (k - i) * B ^ i) := by
    rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    rw [show k + 1 - 1 - i = k - i by omega, show k - (k - i) = i by omega, mul_comm]
  simp only [smul_sub, sum_sub_distrib]
  rw [hL, hR, smul_sum, smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  have h := hloc i (by have := mem_range.1 hi; omega)
  rw [smul_smul, smul_smul, ← sub_smul]
  congr 1
  linarith

/-! ## The axial model `ℝ[T, V] → CK` -/

theorem ckAxialMonomial_mul (a b a' b' : ℕ) :
    ckAxialMonomial n a b * ckAxialMonomial n a' b' = ckAxialMonomial n (a + a') (b + b') := by
  simp only [ckAxialMonomial]
  rw [mul_assoc, ← mul_assoc (ckSpatialPosition n ^ b), ← ckTimePow_mul_comm a', mul_assoc,
    ← mul_assoc, CKPolynomial.tmul, CKPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, ← pow_add, ← pow_add]

/-- The axial model: `T^a V^b ↦ x₀ᵃ xᵇ`, `ℝ`-linear. -/
def axialModelLinear (n : ℕ) : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] CKPolynomial n :=
  (MvPolynomial.basisMonomials (Fin 2) ℝ).constr ℝ fun s => ckAxialMonomial n (s 0) (s 1)

theorem axialModelLinear_monomial (s : Fin 2 →₀ ℕ) (r : ℝ) :
    axialModelLinear n (MvPolynomial.monomial s r) = r • ckAxialMonomial n (s 0) (s 1) := by
  have h : MvPolynomial.monomial s r = r • MvPolynomial.monomial s (1 : ℝ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hb : MvPolynomial.monomial s (1 : ℝ) = MvPolynomial.basisMonomials (Fin 2) ℝ s := by
    rw [MvPolynomial.coe_basisMonomials]
  rw [h, map_smul, axialModelLinear, hb, Module.Basis.constr_basis]

theorem axialModelLinear_mul (F G : MvPolynomial (Fin 2) ℝ) :
    axialModelLinear n (F * G) = axialModelLinear n F * axialModelLinear n G := by
  induction F using MvPolynomial.induction_on' with
  | monomial s r =>
    induction G using MvPolynomial.induction_on' with
    | monomial s' r' =>
      rw [MvPolynomial.monomial_mul_monomial, axialModelLinear_monomial, axialModelLinear_monomial,
        axialModelLinear_monomial, smul_mul_smul, ckAxialMonomial_mul]
      simp
    | add G G' hG hG' => rw [mul_add, map_add, hG, hG', map_add, mul_add]
  | add F F' hF hF' => rw [add_mul, map_add, hF, hF', map_add, add_mul]

theorem axialModelLinear_one : axialModelLinear n 1 = 1 := by
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, axialModelLinear_monomial, one_smul]
  simpa using ckAxialMonomial_zero_zero

/-- **The axial model** `ℝ[T, V] → CK`, `T ↦ x₀`, `V ↦ x`: an algebra map, `x₀` being central. -/
def axialModel (n : ℕ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] CKPolynomial n :=
  AlgHom.ofLinearMap (axialModelLinear n) axialModelLinear_one axialModelLinear_mul

theorem axialModel_monomial (s : Fin 2 →₀ ℕ) (r : ℝ) :
    axialModel n (MvPolynomial.monomial s r) = r • ckAxialMonomial n (s 0) (s 1) :=
  axialModelLinear_monomial s r

theorem axialModel_X_zero : axialModel n (MvPolynomial.X 0) = CKPolynomial.timeCoordinate := by
  rw [MvPolynomial.X, axialModel_monomial, one_smul]
  simp [ckAxialMonomial, CKPolynomial.timeCoordinate, CKPolynomial.ofMvPolynomial]

theorem axialModel_X_one : axialModel n (MvPolynomial.X 1) = ckSpatialPosition n := by
  rw [MvPolynomial.X, axialModel_monomial, one_smul]
  simp only [Finsupp.single_apply, one_ne_zero, ite_false, ite_true,
    ckAxialMonomial, pow_zero, pow_one]
  exact one_mul _

theorem axialModel_X_pow_mul_X_pow (a b : ℕ) :
    axialModel n (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) = ckAxialMonomial n a b := by
  rw [map_mul, map_pow, map_pow, axialModel_X_zero, axialModel_X_one, ckAxialMonomial,
    CKPolynomial.timeCoordinate, CKPolynomial.ofMvPolynomial, CKPolynomial.tmul,
    Algebra.TensorProduct.tmul_pow, one_pow]

theorem monomial_eq_smul_X_pow_mul_X_pow (s : Fin 2 →₀ ℕ) (r : ℝ) :
    MvPolynomial.monomial s r =
      r • (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 : MvPolynomial (Fin 2) ℝ) := by
  have hs : s = Finsupp.single 0 (s 0) + Finsupp.single 1 (s 1) := by
    ext i; fin_cases i <;> simp
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, ← hs, MvPolynomial.smul_monomial, smul_eq_mul, mul_one,
    mul_one]

/-- `x · x₀ᵃ xᵇ = x₀ᵃ xᵇ⁺¹`. -/
theorem ckSpatialPosition_mul_ckAxialMonomial (a b : ℕ) :
    ckSpatialPosition n * ckAxialMonomial n a b = ckAxialMonomial n a (b + 1) := by
  have h : ckSpatialPosition n = ckAxialMonomial n 0 1 := by
    simp only [ckAxialMonomial, pow_zero, pow_one]
    exact (one_mul _).symm
  rw [h, ckAxialMonomial_mul, zero_add, add_comm]

/-- **`x (∂₀ + D)(x₀ᵃ xᵇ) = a x₀ᵃ⁻¹ xᵇ⁺¹ − (b + c(1 − (−1)ᵇ)) x₀ᵃ xᵇ`**, `c = (n − 1)/2`. -/
theorem ckSpatialPosition_mul_ckDirac_ckAxialMonomial (a b : ℕ) :
    ckSpatialPosition n * ckDirac (ckAxialMonomial n a b) =
      (a : ℝ) • ckAxialMonomial n (a - 1) (b + 1) -
        ((b : ℝ) + ((n : ℝ) - 1) / 2 * (1 - (-1) ^ b)) • ckAxialMonomial n a b := by
  rw [ckDirac, ckTimeDerivative_ckAxialMonomial, mul_add, mul_smul_comm,
    ckSpatialPosition_mul_ckAxialMonomial]
  rcases b with _ | t
  · rw [ckSpatialDirac_ckAxialMonomial_zero, mul_zero]
    simp
  · rw [ckSpatialDirac_ckAxialMonomial_succ, mul_smul_comm, ckSpatialPosition_mul_ckAxialMonomial,
      sub_eq_add_neg]
    have h : positionPowerDiracConstant n 0 (t + 1) =
        ((t + 1 : ℕ) : ℝ) + ((n : ℝ) - 1) / 2 * (1 - (-1) ^ (t + 1)) := by
      simp only [positionPowerDiracConstant, Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero,
        add_zero]
      rcases Nat.even_or_odd (t + 1) with h | h
      · rw [ite_eq_left h, h.neg_one_pow]; ring
      · rw [ite_eq_right (Nat.not_even_iff_odd.2 h), h.neg_one_pow]; ring
    rw [h]
    module

/-- The reflection `V ↦ −V` of the model. -/
def axialModelReflect : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1]

/-- `x (∂₀ + D)` in the model: `V (∂_T − ∂_V) F − c (F − F(T, −V))`, `c = (n − 1)/2`. -/
def axialModelDirac (n : ℕ) (F : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.X 1 * (MvPolynomial.pderiv 0 F - MvPolynomial.pderiv 1 F) -
    (((n : ℝ) - 1) / 2) • (F - axialModelReflect F)

theorem axialModelDirac_add (F G : MvPolynomial (Fin 2) ℝ) :
    axialModelDirac n (F + G) = axialModelDirac n F + axialModelDirac n G := by
  simp only [axialModelDirac, map_add]
  ring_nf
  module

theorem axialModelReflect_X_pow_mul_X_pow {a b : ℕ} :
    axialModelReflect (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      ((-1 : ℝ) ^ b) • (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℝ) := by
  simp only [axialModelReflect, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [neg_pow, MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one]
  ring

theorem axialModelDirac_X_pow_mul_X_pow (a b : ℕ) :
    axialModelDirac n (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b) =
      (a : ℝ) • (MvPolynomial.X 0 ^ (a - 1) * MvPolynomial.X 1 ^ (b + 1)) -
        ((b : ℝ) + ((n : ℝ) - 1) / 2 * (1 - (-1) ^ b)) •
          (MvPolynomial.X 0 ^ a * MvPolynomial.X 1 ^ b : MvPolynomial (Fin 2) ℝ) := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  have hσ := axialModelReflect_X_pow_mul_X_pow (a := a) (b := b)
  simp only [axialModelDirac, hσ, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h01,
    MvPolynomial.pderiv_X_of_ne h01.symm,
    mul_zero, zero_mul, add_zero, zero_add, mul_one, MvPolynomial.smul_eq_C_mul, map_sub, map_mul,
    map_add, map_pow, map_neg, map_one, map_natCast]
  rcases a with _ | a <;> rcases b with _ | b <;>
    simp only [Nat.cast_zero, Nat.cast_succ, Nat.add_sub_cancel, pow_zero, pow_succ] <;> ring

theorem axialModelDirac_smul (r : ℝ) (F : MvPolynomial (Fin 2) ℝ) :
    axialModelDirac n (r • F) = r • axialModelDirac n F := by
  simp only [axialModelDirac, map_smul, Derivation.map_smul, smul_sub, smul_comm r]
  rw [← smul_sub, mul_smul_comm]

/-- **`x (∂₀ + D)` through the model**:
`x (∂₀ + D) ρ(F) = ρ(V (∂_T − ∂_V) F − c (F − F(T, −V)))`. -/
theorem ckSpatialPosition_mul_ckDirac_axialModel (F : MvPolynomial (Fin 2) ℝ) :
    ckSpatialPosition n * ckDirac (axialModel n F) = axialModel n (axialModelDirac n F) := by
  induction F using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [monomial_eq_smul_X_pow_mul_X_pow, map_smul, axialModelDirac_smul, map_smul,
      axialModel_X_pow_mul_X_pow, ckDirac_real_smul, mul_smul_comm,
      ckSpatialPosition_mul_ckDirac_ckAxialMonomial, axialModelDirac_X_pow_mul_X_pow, map_sub,
      map_smul, map_smul, axialModel_X_pow_mul_X_pow, axialModel_X_pow_mul_X_pow]
  | add F G hF hG =>
    rw [map_add, ckDirac_add, mul_add, hF, hG, axialModelDirac_add, map_add]

/-! ## The paravector and its conjugate in the model -/

/-- The conjugate paravector `x̄ = x₀ − x`. -/
def ckConjPosition (n : ℕ) : CKPolynomial n :=
  CKPolynomial.timeCoordinate - ckSpatialPosition n

/-- `T + V`, the model of `x = x₀ + x`. -/
def modelPosition : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 + MvPolynomial.X 1

/-- `T − V`, the model of `x̄ = x₀ − x`. -/
def modelConjPosition : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 - MvPolynomial.X 1

theorem axialModel_modelPosition : axialModel n modelPosition = ckPosition n := by
  rw [modelPosition, map_add, axialModel_X_zero, axialModel_X_one, ckPosition_eq_time_add_spatial]

theorem axialModel_modelConjPosition : axialModel n modelConjPosition = ckConjPosition n := by
  rw [modelConjPosition, map_sub, axialModel_X_zero, axialModel_X_one, ckConjPosition]

theorem axialModelReflect_modelPosition : axialModelReflect modelPosition = modelConjPosition := by
  simp [axialModelReflect, modelPosition, modelConjPosition, sub_eq_add_neg]

theorem axialModelReflect_modelConjPosition :
    axialModelReflect modelConjPosition = modelPosition := by
  simp [axialModelReflect, modelPosition, modelConjPosition]

/-- `(∂_T − ∂_V)(x^p x̄^q) = 2q x^p x̄^{q−1}`. -/
theorem pderiv_sub_pderiv_modelPosition_pow_mul (p q : ℕ) :
    MvPolynomial.pderiv 0 (modelPosition ^ p * modelConjPosition ^ q) -
        MvPolynomial.pderiv 1 (modelPosition ^ p * modelConjPosition ^ q) =
      (2 * (q : ℝ)) • (modelPosition ^ p * modelConjPosition ^ (q - 1)) := by
  have h01 : (1 : Fin 2) ≠ 0 := by decide
  simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, modelPosition, modelConjPosition,
    map_add, map_sub, MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h01,
    MvPolynomial.pderiv_X_of_ne h01.symm, MvPolynomial.smul_eq_C_mul, map_mul, map_ofNat,
    map_natCast]
  ring

/-- The model of `∑_j u_{k−j} w_j x^{k−j} x̄^j`, `u`, `w` the Pochhammer quotients at `c`. -/
def appellModel (c : ℝ) (k : ℕ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j ∈ range (k + 1), appellPochT c k j • (modelPosition ^ (k - j) * modelConjPosition ^ j)

/-- **The model of (4.8) with the bars exchanged is killed by `x (∂₀ + D)`**, `n ≥ 1`. -/
theorem axialModelDirac_appellModel (hn : n ≠ 0) (k : ℕ) :
    axialModelDirac n (appellModel (((n : ℝ) - 1) / 2) k) = 0 := by
  set c : ℝ := ((n : ℝ) - 1) / 2 with hc
  have hc0 : 0 ≤ c := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    rw [hc]; linarith
  have h1 : MvPolynomial.pderiv 0 (appellModel c k) - MvPolynomial.pderiv 1 (appellModel c k) =
      (2 : ℝ) • ∑ j ∈ range (k + 1), ((j : ℝ) * appellPochT c k j) •
        (modelPosition ^ (k - j) * modelConjPosition ^ (j - 1)) := by
    simp only [appellModel, map_sum, Derivation.map_smul, ← sum_sub_distrib, ← smul_sub,
      pderiv_sub_pderiv_modelPosition_pow_mul, smul_smul, Finset.smul_sum]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    ring
  have h2 : appellModel c k - axialModelReflect (appellModel c k) =
      ∑ j ∈ range (k + 1), appellPochT c k j • (modelPosition ^ (k - j) * modelConjPosition ^ j -
        modelConjPosition ^ (k - j) * modelPosition ^ j) := by
    simp only [appellModel, map_sum, map_smul, map_mul, map_pow, axialModelReflect_modelPosition,
      axialModelReflect_modelConjPosition, ← sum_sub_distrib, ← smul_sub]
  have hX : (2 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) * MvPolynomial.X 1 =
      modelPosition - modelConjPosition := by
    simp only [modelPosition, modelConjPosition, MvPolynomial.smul_eq_C_mul, map_ofNat]
    ring
  have hid := sub_mul_sum_appellTerm modelPosition modelConjPosition c k (appellPochT c k)
    (by simp [appellPochT]) fun i hi => appellPochT_local hc0 hi
  rw [axialModelDirac, h1, h2, mul_smul_comm, ← smul_one_mul (2 : ℝ), ← mul_assoc, hX, hid]
  simp only [hc, sub_self]

/-! ## Back to `CK` -/

/-- Every model polynomial realizes as an axial sum. -/
theorem exists_axialModel_eq_ckAxialSum (F : MvPolynomial (Fin 2) ℝ) :
    ∃ N c, AxialSupported N c ∧ axialModel n F = ckAxialSum n N c := by
  induction F using MvPolynomial.induction_on' with
  | monomial s r =>
    refine ⟨max (s 0) (s 1) + 1, fun a b => if a = s 0 ∧ b = s 1 then r else 0,
      fun a b h => ?_, ?_⟩
    · rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; omega
    · rw [axialModel_monomial, ckAxialSum, sum_eq_single (s 0), sum_eq_single (s 1)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_range.2 (by omega)) h
      · intro a _ ha
        exact sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (mem_range.2 (by omega)) h
  | add F G hF hG =>
    obtain ⟨N, c, hc, hFc⟩ := hF
    obtain ⟨M, d, hd, hGd⟩ := hG
    have hc' : AxialSupported (max N M) c := fun a b h => hc a b (by omega)
    have hd' : AxialSupported (max N M) d := fun a b h => hd a b (by omega)
    refine ⟨max N M, c + d, hc'.add hd', ?_⟩
    rw [map_add, hFc, hGd, ← ckAxialSum_of_le hc (le_max_left N M),
      ← ckAxialSum_of_le hd (le_max_right N M), ckAxialSum_add]

/-- `x · ∑ c(a, b) x₀ᵃ xᵇ = ∑ c(a, b − 1) x₀ᵃ xᵇ`. -/
theorem ckSpatialPosition_mul_ckAxialSum {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckSpatialPosition n * ckAxialSum n N c =
      ckAxialSum n (N + 1) fun a b => if b = 0 then 0 else c a (b - 1) := by
  rw [← ckAxialSum_of_le hc (Nat.le_succ N), ckAxialSum, ckAxialSum, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,
    sum_range_succ' (fun b => (if b = 0 then 0 else c a (b - 1)) • ckAxialMonomial n a b),
    sum_range_succ (fun b => ckSpatialPosition n * (c a b • ckAxialMonomial n a b)),
    hc a N (Or.inr le_rfl)]
  simp only [ite_true, zero_smul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false,
    mul_zero]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, ckSpatialPosition_mul_ckAxialMonomial]

/-- **Cancelling `x`**, `n ≥ 1`: `x G = 0` forces `G = 0` for an axial sum `G`. -/
theorem ckAxialSum_eq_zero_of_ckSpatialPosition_mul (hn : n ≠ 0) {N : ℕ} {c : ℕ → ℕ → ℝ}
    (hc : AxialSupported N c) (h : ckSpatialPosition n * ckAxialSum n N c = 0) :
    ckAxialSum n N c = 0 := by
  rw [ckSpatialPosition_mul_ckAxialSum hc] at h
  have hs : AxialSupported (N + 1) fun a b => if b = 0 then 0 else c a (b - 1) :=
    fun a b hab => by
      show (if b = 0 then 0 else c a (b - 1)) = 0
      split_ifs with hb
      · rfl
      · exact hc a (b - 1) (by omega)
  have h0 := eq_zero_of_ckAxialSum_eq_zero hn hs h
  have hc0 : c = 0 := funext fun a => funext fun b => by
    have := congrFun (congrFun h0 a) (b + 1)
    simpa using this
  rw [hc0, ckAxialSum_zero]

/-- A model polynomial killed by the model of `x (∂₀ + D)` realizes as a monogenic polynomial. -/
theorem ckDirac_axialModel_eq_zero (hn : n ≠ 0) {F : MvPolynomial (Fin 2) ℝ}
    (hF : axialModelDirac n F = 0) : ckDirac (axialModel n F) = 0 := by
  obtain ⟨N, c, hc, hFc⟩ := exists_axialModel_eq_ckAxialSum (n := n) F
  have h := ckSpatialPosition_mul_ckDirac_axialModel (n := n) F
  rw [hF, map_zero, hFc, ckDirac_ckAxialSum hc] at h
  rw [hFc, ckDirac_ckAxialSum hc]
  exact ckAxialSum_eq_zero_of_ckSpatialPosition_mul hn (hc.axialTimeShift.add hc.axialDiracShift) h

/-- On the axis the model realizes as its value at `(t, 0)`. -/
theorem ckRealize_axialModel_axis (F : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    ckRealize n (axialModel n F) (t, 0) = MvPolynomial.eval ![t, 0] F • 1 := by
  induction F using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [monomial_eq_smul_X_pow_mul_X_pow, map_smul, axialModel_X_pow_mul_X_pow, map_smul,
      Pi.smul_apply, ckRealize_ckAxialMonomial_axis, smul_smul]
    congr 1
    simp only [MvPolynomial.smul_eval, map_mul, map_pow, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases s 1 with _ | b <;> simp
  | add F G hF hG => rw [map_add, map_add, Pi.add_apply, hF, hG, map_add, add_smul]

/-! ## The Appell polynomials in Pochhammer form -/

/-- **The coefficients of [DDG23, (4.8)]**:
`T_j^k(n) = k!/(n)_k · ((n+1)/2)_{k−j} ((n−1)/2)_j/((k−j)! j!)`. -/
def appellPochhammerCoeff (n k j : ℕ) : ℝ :=
  k.factorial / (ascPochhammer ℝ k).eval (n : ℝ) *
    ((ascPochhammer ℝ (k - j)).eval (((n : ℝ) + 1) / 2) *
      (ascPochhammer ℝ j).eval (((n : ℝ) - 1) / 2)) / ((k - j).factorial * j.factorial)

@[deprecated (since := "2026-11-18")] alias ddg23AppellCoeff := appellPochhammerCoeff

theorem appellPochhammerCoeff_eq {k j : ℕ} (hj : j ≤ k) :
    appellPochhammerCoeff n k j = k.factorial / (ascPochhammer ℝ k).eval (n : ℝ) *
      appellPochT (((n : ℝ) - 1) / 2) k j := by
  rw [appellPochhammerCoeff, appellPochT, ite_eq_left hj, appellPochU, appellPochW,
    show ((n : ℝ) - 1) / 2 + 1 = ((n : ℝ) + 1) / 2 by ring]
  field_simp

@[deprecated (since := "2026-11-18")] alias ddg23AppellCoeff_eq := appellPochhammerCoeff_eq

/-- **`∑_j T_j^k(n) = 1`** [DDG23, (4.8) iii), p. 14], `n ≥ 1`: Chu–Vandermonde,
`∑_j ((n+1)/2)_{k−j} ((n−1)/2)_j/((k−j)! j!) = (n)_k/k!`. -/
theorem sum_appellPochhammerCoeff (hn : n ≠ 0) (k : ℕ) :
    ∑ j ∈ range (k + 1), appellPochhammerCoeff n k j = 1 := by
  have hpos : 0 < (ascPochhammer ℝ k).eval (n : ℝ) :=
    ascPochhammer_pos k _ (by exact_mod_cast Nat.pos_of_ne_zero hn)
  rw [sum_congr rfl fun j hj => appellPochhammerCoeff_eq (n := n)
      (by have := mem_range.1 hj; omega),
    ← mul_sum, sum_appellPochT, show 2 * (((n : ℝ) - 1) / 2) + 1 = n by ring]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

@[deprecated (since := "2026-11-18")] alias sum_ddg23AppellCoeff := sum_appellPochhammerCoeff

/-- **The Appell polynomial of [DDG23, (4.8)] with the bars exchanged**:
`∑_j T_j^k(n) xᵏ⁻ʲ x̄ʲ`, `x = x₀ + x`, `x̄ = x₀ − x`. -/
def appellPochhammerPolynomial (n k : ℕ) : CKPolynomial n :=
  ∑ j ∈ range (k + 1), appellPochhammerCoeff n k j • (ckPosition n ^ (k - j) * ckConjPosition n ^ j)

@[deprecated (since := "2026-11-18")] alias ddg23AppellPolynomial := appellPochhammerPolynomial

theorem appellPochhammerPolynomial_eq_axialModel (k : ℕ) :
    appellPochhammerPolynomial n k = axialModel n ((k.factorial / (ascPochhammer ℝ k).eval (n : ℝ))
        •
      appellModel (((n : ℝ) - 1) / 2) k) := by
  rw [appellPochhammerPolynomial, appellModel, smul_sum, map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [appellPochhammerCoeff_eq (by have := mem_range.1 hj; omega), smul_smul, map_smul, map_mul,
    map_pow, map_pow, axialModel_modelPosition, axialModel_modelConjPosition]

@[deprecated (since := "2026-11-18")] alias ddg23AppellPolynomial_eq_axialModel :=
  appellPochhammerPolynomial_eq_axialModel

/-- **The Appell polynomials in Pochhammer form** [DDG23, (4.8), p. 14], `n ≥ 1`:
`∑_j T_j^k(n) xᵏ⁻ʲ x̄ʲ = Q_k`, the library's Appell polynomial; so it is monogenic, `x₀ᵏ` on the
axis and Appell. -/
theorem appellPochhammerPolynomial_eq (hn : n ≠ 0) (k : ℕ) :
    appellPochhammerPolynomial n k = ckAppellPolynomial n k := by
  obtain ⟨N, c, hc, hNc⟩ := exists_axialModel_eq_ckAxialSum (n := n)
    ((k.factorial / (ascPochhammer ℝ k).eval (n : ℝ)) • appellModel (((n : ℝ) - 1) / 2) k)
  rw [appellPochhammerPolynomial_eq_axialModel, hNc]
  refine ckAxialSum_eq_ckAppellPolynomial hn hc ?_ fun t => ?_
  · rw [← hNc]
    exact ckDirac_axialModel_eq_zero hn (by
      rw [axialModelDirac_smul, axialModelDirac_appellModel hn, smul_zero])
  · rw [← hNc, ckRealize_axialModel_axis]
    congr 1
    have h1 := sum_appellPochhammerCoeff hn k
    rw [sum_congr rfl fun j hj => appellPochhammerCoeff_eq (n := n)
      (by have := mem_range.1 hj; omega), ← mul_sum] at h1
    simp only [appellModel, MvPolynomial.smul_eval, map_sum, map_mul, map_pow, modelPosition,
      modelConjPosition, map_add, map_sub, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, sub_zero, ← pow_add]
    rw [sum_congr rfl fun j hj => by
      rw [show k - j + j = k by have := mem_range.1 hj; omega], ← sum_mul, ← mul_assoc, h1,
      one_mul]

@[deprecated (since := "2026-11-18")] alias ddg23AppellPolynomial_eq :=
  appellPochhammerPolynomial_eq

/-! ## The printed form -/

/-- Every model polynomial and its reflection realize as axial sums with coefficients
`c(a, b)` and `(−1)ᵇ c(a, b)`. -/
theorem exists_axialModel_reflect_eq_ckAxialSum (F : MvPolynomial (Fin 2) ℝ) :
    ∃ N c, AxialSupported N c ∧ axialModel n F = ckAxialSum n N c ∧
      axialModel n (axialModelReflect F) = ckAxialSum n N fun a b => (-1) ^ b * c a b := by
  induction F using MvPolynomial.induction_on' with
  | monomial s r =>
    refine ⟨max (s 0) (s 1) + 1, fun a b => if a = s 0 ∧ b = s 1 then r else 0,
      fun a b h => ?_, ?_, ?_⟩
    · rw [ite_eq_right_iff]; rintro ⟨rfl, rfl⟩; omega
    · rw [axialModel_monomial, ckAxialSum, sum_eq_single (s 0), sum_eq_single (s 1)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_range.2 (by omega)) h
      · intro a _ ha
        exact sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (mem_range.2 (by omega)) h
    · have hσ : axialModelReflect (MvPolynomial.monomial s r) =
          ((-1 : ℝ) ^ s 1 * r) • (MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1) := by
        rw [monomial_eq_smul_X_pow_mul_X_pow, map_smul, axialModelReflect_X_pow_mul_X_pow,
          smul_smul, mul_comm]
      rw [hσ, map_smul, axialModel_X_pow_mul_X_pow, ckAxialSum, sum_eq_single (s 0),
        sum_eq_single (s 1)]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_range.2 (by omega)) h
      · intro a _ ha
        exact sum_eq_zero fun b _ => by simp [ha]
      · intro h; exact absurd (mem_range.2 (by omega)) h
  | add F G hF hG =>
    obtain ⟨N, c, hc, hFc, hFc'⟩ := hF
    obtain ⟨M, d, hd, hGd, hGd'⟩ := hG
    have hc' : AxialSupported (max N M) c := fun a b h => hc a b (by omega)
    have hd' : AxialSupported (max N M) d := fun a b h => hd a b (by omega)
    have hcs : AxialSupported N fun a b => (-1 : ℝ) ^ b * c a b := fun a b h => by
      simp [hc a b h]
    have hds : AxialSupported M fun a b => (-1 : ℝ) ^ b * d a b := fun a b h => by
      simp [hd a b h]
    refine ⟨max N M, c + d, hc'.add hd', ?_, ?_⟩
    · rw [map_add, hFc, hGd, ← ckAxialSum_of_le hc (le_max_left N M),
        ← ckAxialSum_of_le hd (le_max_right N M), ckAxialSum_add]
    · rw [map_add, map_add, hFc', hGd', ← ckAxialSum_of_le hcs (le_max_left N M),
        ← ckAxialSum_of_le hds (le_max_right N M), ← ckAxialSum_add]
      congr 1
      funext a b
      simp only [Pi.add_apply]
      ring

/-- The reflection does not change the value on the axis. -/
theorem eval_axialModelReflect_axis (F : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    MvPolynomial.eval ![t, 0] (axialModelReflect F) = MvPolynomial.eval ![t, 0] F := by
  induction F using MvPolynomial.induction_on' with
  | monomial s r =>
    rw [monomial_eq_smul_X_pow_mul_X_pow, map_smul, axialModelReflect_X_pow_mul_X_pow, smul_smul]
    simp only [MvPolynomial.smul_eval, map_mul, map_pow, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rcases s 1 with _ | b <;> simp
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add]

/-- Axial sums with the same bound are equal only with their coefficients, `n ≥ 1`. -/
theorem eq_of_ckAxialSum_eq (hn : n ≠ 0) {N : ℕ} {c d : ℕ → ℕ → ℝ} (hc : AxialSupported N c)
    (hd : AxialSupported N d) (h : ckAxialSum n N c = ckAxialSum n N d) : c = d := by
  have h0 := eq_zero_of_ckAxialSum_eq_zero hn (hc.add (hd.smul (-1)))
    (by rw [ckAxialSum_add, ckAxialSum_smul, h]; module)
  funext a b
  have := congrFun (congrFun h0 a) b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  linarith

/-- **[DDG23, (4.8)] as printed**: `∑_j T_j^k(n) x̄ᵏ⁻ʲ xʲ`. -/
def printedAppellPochhammerPolynomial (n k : ℕ) : CKPolynomial n :=
  ∑ j ∈ range (k + 1), appellPochhammerCoeff n k j • (ckConjPosition n ^ (k - j) * ckPosition n ^ j)

@[deprecated (since := "2026-11-18")] alias ddg23PrintedAppellPolynomial :=
  printedAppellPochhammerPolynomial

/-- **The printed (4.8) is not monogenic for any `k ≥ 1`**, `n ≥ 1`: it is `Q_k(x₀, −x)`, axial and
`x₀ᵏ` on the axis, so if it were monogenic it would be `Q_k` itself, whose coefficient of
`x₀ᵏ⁻¹ x` is `k/n ≠ 0`. -/
theorem ckDirac_printedAppellPochhammerPolynomial_ne_zero (hn : n ≠ 0) {k : ℕ} (hk : k ≠ 0) :
    ckDirac (printedAppellPochhammerPolynomial n k) ≠ 0 := by
  intro hD
  set G := (k.factorial / (ascPochhammer ℝ k).eval (n : ℝ)) • appellModel (((n : ℝ) - 1) / 2) k
  have hP : printedAppellPochhammerPolynomial n k = axialModel n (axialModelReflect G) := by
    simp only [G, printedAppellPochhammerPolynomial, appellModel, map_sum, map_smul, smul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [appellPochhammerCoeff_eq (by have := mem_range.1 hj; omega), smul_smul,
      map_mul, map_pow, map_pow, axialModelReflect_modelPosition,
      axialModelReflect_modelConjPosition, map_mul, map_pow, map_pow, axialModel_modelPosition,
      axialModel_modelConjPosition]
  obtain ⟨N, c, hc, hGc, hGc'⟩ := exists_axialModel_reflect_eq_ckAxialSum (n := n) G
  have hcs : AxialSupported N fun a b => (-1 : ℝ) ^ b * c a b := fun a b h => by simp [hc a b h]
  have hQ : ckAxialSum n N c = ckAppellPolynomial n k := by
    rw [← hGc, ← appellPochhammerPolynomial_eq_axialModel, appellPochhammerPolynomial_eq hn]
  have hQ' : ckAxialSum n N (fun a b => (-1 : ℝ) ^ b * c a b) = ckAppellPolynomial n k := by
    refine ckAxialSum_eq_ckAppellPolynomial hn hcs (by rw [← hGc', ← hP]; exact hD) fun t => ?_
    rw [← hGc', ckRealize_axialModel_axis, eval_axialModelReflect_axis, ← ckRealize_axialModel_axis,
      ← appellPochhammerPolynomial_eq_axialModel, appellPochhammerPolynomial_eq hn,
      ckRealize_ckAppellPolynomial_axis]
  have hcc := eq_of_ckAxialSum_eq hn hc hcs (hQ.trans hQ'.symm)
  have h1 : c (k - 1) 1 = 0 := by
    have := congrFun (congrFun hcc (k - 1)) 1
    simp only [pow_one, neg_one_mul] at this
    linarith
  have hM : ckAxialSum n (max N (k + 1)) c = ckAxialSum n (max N (k + 1)) (appellCoeff n k) := by
    rw [ckAxialSum_of_le hc (le_max_left _ _),
      ckAxialSum_of_le (axialSupported_appellCoeff k) (le_max_right _ _), hQ, ckAppellPolynomial]
  have hca := eq_of_ckAxialSum_eq hn (fun a b h => hc a b (by omega))
    (fun a b h => axialSupported_appellCoeff k a b (by omega)) hM
  rw [hca] at h1
  simp only [appellCoeff, show k - 1 + 1 = k by omega, ite_true] at h1
  have h2 : ((k - 1).factorial : ℝ) * appellDenominator n 1 ≠ 0 :=
    mul_ne_zero (by positivity) (appellDenominator_ne_zero hn 1)
  exact (div_ne_zero (by positivity) h2) h1

@[deprecated (since := "2026-11-18")] alias ckDirac_ddg23PrintedAppellPolynomial_ne_zero :=
  ckDirac_printedAppellPochhammerPolynomial_ne_zero

end CliffordAnalysis
