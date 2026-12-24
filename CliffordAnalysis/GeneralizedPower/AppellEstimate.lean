/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AppellPochhammer
public import CliffordAnalysis.Polynomial.CliffordHStar
public import CliffordAnalysis.GeneralizedPower.CKInversion

/-!
# The Euclidean norm of the Clifford–Appell polynomials

[DDG23b, §2, p. 4, and (3.10), p. 11]. The Euclidean norm of `a = ∑_A a_A e_A ∈ Cl_{0,n}` is
`|a| = (∑_A a_A²)^{1/2}` (`cliffordAbs`), the norm of the coordinate vector in `ℓ²`; it is
`[ā a]₀^{1/2}` (`cliffordAbs_sq_eq_cliffordScalarCoord`). On `ℝ^{n+1}`, `|x| = (x₀² + |x|²)^{1/2}`
(`ckNorm`).

* `cliffordAbs_mul_of_cliffordConj_mul_self` — if `p̄ p = c` is real, then `|p q| = |p| |q|` for
  every `q`; so the norm is multiplicative on the paravectors `x = x₀ + x` and `x̄ = x₀ − x`, whose
  norm is `|x|` (`cliffordAbs_ckParavector`), and on their powers
  (`cliffordAbs_ckParavector_pow_mul`).
* `ckRealize_ckAppellPolynomial_eq_sum` — the realized Clifford–Appell polynomial in Pochhammer
  form, `P_k(x) = ∑_s T_s^k(n) x^{k−s} x̄ˢ` ((3.1)), with `T_s^k(n) ≥ 0`
  (`appellPochhammerCoeff_nonneg`) and `∑_s T_s^k(n) = 1` ((3.3)).
* `cliffordAbs_ckAppellPolynomial_mul_le` — **(3.10)**, `|P_k(x) a| ≤ |x|ᵏ |a|`, hence
  `|P_k(x)| ≤ |x|ᵏ` (`cliffordAbs_ckAppellPolynomial_le`).
* `ckRealize_ckAppellPolynomial_neg` — `P_k(−x) = (−1)ᵏ P_k(x)`;
  `ckRealize_ckAppellPolynomial_one` — `P₁(x) = ((n + 1) x + (n − 1) x̄)/(2n)` (p. 22).

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The Euclidean norm of a Clifford number -/

/-- **The Euclidean norm** `|a| = (∑_A a_A²)^{1/2}` of `a ∈ Cl_{0,n}` [DDG23b, §2, p. 4]: the
`ℓ²` norm of its coordinates. -/
def cliffordAbs (a : EuclideanCliffordAlgebra n) : ℝ :=
  ‖(WithLp.toLp 2 (𝔈 a) : EuclideanSpace ℝ (Finset (Fin n)))‖

theorem cliffordAbs_sq (a : EuclideanCliffordAlgebra n) :
    cliffordAbs a ^ 2 = ∑ A, (𝔈 a A) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq _

theorem cliffordAbs_nonneg (a : EuclideanCliffordAlgebra n) : 0 ≤ cliffordAbs a :=
  norm_nonneg _

theorem cliffordAbs_add_le (a b : EuclideanCliffordAlgebra n) :
    cliffordAbs (a + b) ≤ cliffordAbs a + cliffordAbs b := by
  unfold cliffordAbs
  rw [map_add, WithLp.toLp_add]
  exact norm_add_le _ _

theorem cliffordAbs_smul (r : ℝ) (a : EuclideanCliffordAlgebra n) :
    cliffordAbs (r • a) = |r| * cliffordAbs a := by
  unfold cliffordAbs
  rw [map_smul, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

theorem cliffordAbs_neg (a : EuclideanCliffordAlgebra n) : cliffordAbs (-a) = cliffordAbs a := by
  rw [← neg_one_smul ℝ a, cliffordAbs_smul, abs_neg, abs_one, one_mul]

@[simp]
theorem cliffordAbs_zero : cliffordAbs (0 : EuclideanCliffordAlgebra n) = 0 := by
  simp [cliffordAbs]

private theorem cliffordAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → EuclideanCliffordAlgebra n) :
    cliffordAbs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cliffordAbs (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [sum_insert hi, sum_insert hi]
      exact (cliffordAbs_add_le _ _).trans (by linarith)

theorem cliffordAbs_sq_eq_cliffordScalarCoord (a : EuclideanCliffordAlgebra n) :
    cliffordAbs a ^ 2 = cliffordScalarCoord n (cliffordConj a * a) := by
  rw [cliffordAbs_sq, cliffordScalarCoord_cliffordConj_mul_self]
  rfl

/-- `|a_A| ≤ |a|`: the coordinates are dominated by the Euclidean norm. -/
theorem abs_coord_le_cliffordAbs (a : EuclideanCliffordAlgebra n) (A : Finset (Fin n)) :
    |𝔈 a A| ≤ cliffordAbs a := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (cliffordAbs_nonneg a), cliffordAbs_sq]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun B => (𝔈 a B) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ A))

/-- The sup norm of the coordinates is at most the Euclidean norm. -/
theorem norm_coord_le_cliffordAbs (a : EuclideanCliffordAlgebra n) :
    ‖𝔈 a‖ ≤ cliffordAbs a :=
  (pi_norm_le_iff_of_nonneg (cliffordAbs_nonneg a)).2 fun A => by
    rw [Real.norm_eq_abs]
    exact abs_coord_le_cliffordAbs a A

/-- The Euclidean norm is at most `2ⁿ` times the sup norm of the coordinates. -/
theorem cliffordAbs_le_norm_coord (a : EuclideanCliffordAlgebra n) :
    cliffordAbs a ≤ 2 ^ n * ‖𝔈 a‖ := by
  have h : ∀ A, |𝔈 a A| ≤ ‖𝔈 a‖ := fun A => by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (𝔈 a) A
  calc cliffordAbs a = √(∑ A, (𝔈 a A) ^ 2) := by
        rw [← cliffordAbs_sq, Real.sqrt_sq (cliffordAbs_nonneg a)]
    _ ≤ √(∑ _A : Finset (Fin n), ‖𝔈 a‖ ^ 2) := Real.sqrt_le_sqrt (sum_le_sum fun A _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h A) 2)
    _ = √((2 ^ n : ℝ)) * ‖𝔈 a‖ := by
        rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        push_cast
        ring_nf
    _ ≤ 2 ^ n * ‖𝔈 a‖ := by
        gcongr
        rw [Real.sqrt_le_left (by positivity)]
        calc (2 : ℝ) ^ n = 2 ^ n * 1 := (mul_one _).symm
          _ ≤ 2 ^ n * 2 ^ n := by gcongr; exact one_le_pow₀ (by norm_num)
          _ = (2 ^ n) ^ 2 := by ring

/-- **`|p q| = |p| |q|` when `p̄ p` is real**, for every `q`. -/
theorem cliffordAbs_mul_of_cliffordConj_mul_self {p : EuclideanCliffordAlgebra n} {c : ℝ}
    (hp : cliffordConj p * p = algebraMap ℝ _ c) (q : EuclideanCliffordAlgebra n) :
    cliffordAbs (p * q) = cliffordAbs p * cliffordAbs q := by
  have hc : cliffordAbs p ^ 2 = c := by
    rw [cliffordAbs_sq_eq_cliffordScalarCoord, hp, Algebra.algebraMap_eq_smul_one, map_smul,
      cliffordScalarCoord_one, smul_eq_mul, mul_one]
  have h2 : cliffordAbs (p * q) ^ 2 = (cliffordAbs p * cliffordAbs q) ^ 2 := by
    rw [mul_pow, hc, cliffordAbs_sq_eq_cliffordScalarCoord, cliffordAbs_sq_eq_cliffordScalarCoord,
      cliffordConj_mul, mul_assoc, ← mul_assoc (cliffordConj p), hp, ← Algebra.smul_def,
      mul_smul_comm, map_smul, smul_eq_mul]
  exact (pow_left_inj₀ (cliffordAbs_nonneg _)
    (mul_nonneg (cliffordAbs_nonneg _) (cliffordAbs_nonneg _)) two_ne_zero).1 h2

/-! ## Paravectors -/

/-- **The Euclidean norm** `|x| = (x₀² + |x|²)^{1/2}` of `x = (x₀, x) ∈ ℝ^{n+1}`. -/
def ckNorm (p : ℝ × EuclideanPoint n) : ℝ := √(ckNormSq p)

theorem ckNorm_nonneg (p : ℝ × EuclideanPoint n) : 0 ≤ ckNorm p := Real.sqrt_nonneg _

theorem ckNorm_sq (p : ℝ × EuclideanPoint n) : ckNorm p ^ 2 = ckNormSq p :=
  Real.sq_sqrt (ckNormSq_nonneg p)

theorem ckNorm_neg (p : ℝ × EuclideanPoint n) : ckNorm (-p) = ckNorm p := by
  simp [ckNorm, ckNormSq, euclideanNormSq]

theorem cliffordConj_ckParavector (p : ℝ × EuclideanPoint n) :
    cliffordConj (ckParavector p) = ckParavectorConj p :=
  cliffordConj_cliffordParavector p.1 p.2

private theorem cliffordConj_ckParavector_mul_self (p : ℝ × EuclideanPoint n) :
    cliffordConj (ckParavector p) * ckParavector p = algebraMap ℝ _ (ckNormSq p) := by
  exact cliffordConj_mul_cliffordParavector p.1 p.2

private theorem cliffordConj_ckParavectorConj_mul_self (p : ℝ × EuclideanPoint n) :
    cliffordConj (ckParavectorConj p) * ckParavectorConj p = algebraMap ℝ _ (ckNormSq p) := by
  rw [← cliffordConj_ckParavector, cliffordConj_cliffordConj]
  exact cliffordParavector_mul_cliffordConj p.1 p.2

theorem cliffordAbs_ckParavector (p : ℝ × EuclideanPoint n) :
    cliffordAbs (ckParavector p) = ckNorm p := by
  have h := cliffordAbs_mul_of_cliffordConj_mul_self (cliffordConj_ckParavector_mul_self p) 1
  have h2 : cliffordAbs (ckParavector p) ^ 2 = ckNormSq p := by
    rw [cliffordAbs_sq_eq_cliffordScalarCoord, cliffordConj_ckParavector_mul_self,
      Algebra.algebraMap_eq_smul_one, map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one]
  rw [ckNorm, ← h2, Real.sqrt_sq (cliffordAbs_nonneg _)]

private theorem cliffordAbs_ckParavectorConj (p : ℝ × EuclideanPoint n) :
    cliffordAbs (ckParavectorConj p) = ckNorm p := by
  have h2 : cliffordAbs (ckParavectorConj p) ^ 2 = ckNormSq p := by
    rw [cliffordAbs_sq_eq_cliffordScalarCoord, cliffordConj_ckParavectorConj_mul_self,
      Algebra.algebraMap_eq_smul_one, map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one]
  rw [ckNorm, ← h2, Real.sqrt_sq (cliffordAbs_nonneg _)]

/-- `|xʲ q| = |x|ʲ |q|`. -/
theorem cliffordAbs_ckParavector_pow_mul (p : ℝ × EuclideanPoint n) (j : ℕ)
    (q : EuclideanCliffordAlgebra n) :
    cliffordAbs (ckParavector p ^ j * q) = ckNorm p ^ j * cliffordAbs q := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', mul_assoc, cliffordAbs_mul_of_cliffordConj_mul_self
        (cliffordConj_ckParavector_mul_self p), ih, cliffordAbs_ckParavector, pow_succ']
      ring

/-- `|x̄ʲ q| = |x|ʲ |q|`. -/
theorem cliffordAbs_ckParavectorConj_pow_mul (p : ℝ × EuclideanPoint n) (j : ℕ)
    (q : EuclideanCliffordAlgebra n) :
    cliffordAbs (ckParavectorConj p ^ j * q) = ckNorm p ^ j * cliffordAbs q := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', mul_assoc, cliffordAbs_mul_of_cliffordConj_mul_self
        (cliffordConj_ckParavectorConj_mul_self p), ih, cliffordAbs_ckParavectorConj, pow_succ']
      ring

/-! ## The Clifford–Appell polynomials -/

theorem ckRealize_ckPosition_eq_ckParavector (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckPosition n) p = ckParavector p := by
  rw [ckRealize_ckPosition, ckParavector, Algebra.algebraMap_eq_smul_one]

private theorem ckRealize_ckConjPosition (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckConjPosition n) p = ckParavectorConj p := by
  rw [ckConjPosition, map_sub, Pi.sub_apply, ckRealize_ckSpatialPosition,
    CKPolynomial.timeCoordinate, CKPolynomial.ofMvPolynomial, ckRealize_tmul, MvPolynomial.eval_X,
    ckParavectorConj, Algebra.algebraMap_eq_smul_one]
  rfl

/-- `T_s^k(n) ≥ 0` for `n ≥ 1`. -/
theorem appellPochhammerCoeff_nonneg (hn : n ≠ 0) (k j : ℕ) : 0 ≤ appellPochhammerCoeff n k j := by
  have hpos : ∀ (i : ℕ) (s : ℝ), 0 ≤ s → 0 ≤ (ascPochhammer ℝ i).eval s := by
    intro i s hs
    rcases hs.lt_or_eq with hs | hs
    · exact (ascPochhammer_pos i s hs).le
    · rw [← hs, ascPochhammer_eval_zero]
      split_ifs <;> norm_num
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  unfold appellPochhammerCoeff
  have h1 := hpos k n (by linarith)
  have h2 := hpos (k - j) (((n : ℝ) + 1) / 2) (by linarith)
  have h3 := hpos j (((n : ℝ) - 1) / 2) (by linarith)
  positivity

/-- **(3.1)**: the realized Clifford–Appell polynomial `P_k(x) = ∑_s T_s^k(n) x^{k−s} x̄ˢ`. -/
theorem ckRealize_ckAppellPolynomial_eq_sum (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckAppellPolynomial n k) p = ∑ j ∈ range (k + 1),
      appellPochhammerCoeff n k j • (ckParavector p ^ (k - j) * ckParavectorConj p ^ j) := by
  rw [← appellPochhammerPolynomial_eq hn, appellPochhammerPolynomial, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, map_mul, Pi.mul_apply, map_pow, map_pow, Pi.pow_apply,
    Pi.pow_apply, ckRealize_ckPosition_eq_ckParavector, ckRealize_ckConjPosition]

/-- `P₀ = 1`. -/
theorem ckRealize_ckAppellPolynomial_zero (hn : n ≠ 0) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckAppellPolynomial n 0) p = 1 := by
  rw [ckRealize_ckAppellPolynomial_eq_sum hn, sum_range_one, pow_zero, pow_zero, mul_one]
  have h := sum_appellPochhammerCoeff hn 0
  rw [sum_range_one] at h
  rw [h, one_smul]

/-- **(3.10)**: `|P_k(x) a| ≤ |x|ᵏ |a|`. -/
theorem cliffordAbs_ckAppellPolynomial_mul_le (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n)
    (a : EuclideanCliffordAlgebra n) :
    cliffordAbs (ckRealize n (ckAppellPolynomial n k) p * a) ≤ ckNorm p ^ k * cliffordAbs a := by
  rw [ckRealize_ckAppellPolynomial_eq_sum hn, sum_mul]
  refine (cliffordAbs_sum_le _ _).trans ?_
  have hterm : ∀ j ∈ range (k + 1), cliffordAbs (appellPochhammerCoeff n k j •
      (ckParavector p ^ (k - j) * ckParavectorConj p ^ j) * a) =
        appellPochhammerCoeff n k j * (ckNorm p ^ k * cliffordAbs a) := fun j hj => by
    rw [smul_mul_assoc, cliffordAbs_smul, abs_of_nonneg (appellPochhammerCoeff_nonneg hn k j),
      mul_assoc, cliffordAbs_ckParavector_pow_mul, cliffordAbs_ckParavectorConj_pow_mul,
      ← mul_assoc (ckNorm p ^ (k - j)), ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (mem_range.1 hj))]
  rw [sum_congr rfl hterm, ← sum_mul, sum_appellPochhammerCoeff hn, one_mul]

@[simp]
theorem cliffordAbs_one : cliffordAbs (1 : EuclideanCliffordAlgebra n) = 1 := by
  simpa [ckParavector, ckNorm, ckNormSq, euclideanNormSq] using
    cliffordAbs_ckParavector (n := n) (1, 0)

/-- `|P_k(x)| ≤ |x|ᵏ`. -/
theorem cliffordAbs_ckAppellPolynomial_le (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    cliffordAbs (ckRealize n (ckAppellPolynomial n k) p) ≤ ckNorm p ^ k := by
  have h := cliffordAbs_ckAppellPolynomial_mul_le hn k p 1
  rwa [mul_one, cliffordAbs_one, mul_one] at h

/-- `P_k(−x) = (−1)ᵏ P_k(x)`: `P_k` is homogeneous of degree `k`. -/
theorem ckRealize_ckAppellPolynomial_neg (hn : n ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckAppellPolynomial n k) (-p) =
      (-1 : ℝ) ^ k • ckRealize n (ckAppellPolynomial n k) p := by
  have h1 : ckParavector (-p) = -ckParavector p := by
    simp [ckParavector, map_neg]; abel
  have h2 : ckParavectorConj (-p) = -ckParavectorConj p := by
    simp [ckParavectorConj, map_neg]; abel
  rw [ckRealize_ckAppellPolynomial_eq_sum hn, ckRealize_ckAppellPolynomial_eq_sum hn, smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hj)
  rw [h1, h2, ← neg_one_smul ℝ (ckParavector p), ← neg_one_smul ℝ (ckParavectorConj p), smul_pow,
    smul_pow, smul_mul_smul_comm, ← pow_add, Nat.sub_add_cancel hjk, smul_comm]

/-- `P₁(x) = ((n + 1) x + (n − 1) x̄)/(2n)` [DDG23b, Definition 5.6, p. 22]. -/
theorem ckRealize_ckAppellPolynomial_one (hn : n ≠ 0) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckAppellPolynomial n 1) p =
      (1 / (2 * n : ℝ)) • (((n : ℝ) + 1) • ckParavector p + ((n : ℝ) - 1) • ckParavectorConj p) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [ckRealize_ckAppellPolynomial_eq_sum hn, sum_range_succ, sum_range_one]
  simp only [appellPochhammerCoeff, ascPochhammer_one, ascPochhammer_zero, Polynomial.eval_X,
    Polynomial.eval_one, Nat.factorial_one, Nat.factorial_zero, Nat.sub_zero, Nat.sub_self,
    pow_one, pow_zero, mul_one, one_mul, Nat.cast_one]
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> field_simp

end CliffordAnalysis
