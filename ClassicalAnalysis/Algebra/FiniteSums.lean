/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

/-!
# Finite sums and products, and small algebraic facts

* `sum_sum_eq_sum_diag_add_sum_Ioi`, `sum_sum_eq_two_smul_sum_Ioi`, `sum_sum_eq_zero_of_antisymm` —
  a double sum over `Fin n` as the diagonal plus the pairs `i < j`.
* `natCast_two_mul_div_two_add_mod_two` — `p = p_e + e` in any additive monoid with one;
  `sum_range_eq_sum_range_half`, `sum_range_eq_sum_range_two_mul` — a sum whose odd terms vanish
  over its even terms; `sum_sum_sum_comm_jik`, `sum_sum_sum_comm_jki` — reordering triple sums.
* `sum_range_choose_hockey` — the hockey stick identity; `ascPochhammer_eval_eq_prod_range` — the
  rising factorial as a product; `finsupp_prod_pow_le_prod_pow` — monotonicity of monomials.
* `iterate_neg_apply` — `(−f)ⁿ = (−1)ⁿ fⁿ` for a map commuting with the scalars;
  `isUnit_of_mul_self_eq_neg_one` — an element of square `−1` is a unit;
  `det_orthogonalGroup_eq_one_or` — an orthogonal matrix has determinant `±1`.

Clifford-free; stated so that they can be offered to mathlib as they stand.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-- `∏ᵢ sᵢ^{αᵢ} ≤ ∏ᵢ rᵢ^{αᵢ}` for `0 ≤ sᵢ ≤ rᵢ`. -/
theorem finsupp_prod_pow_le_prod_pow {n : ℕ} (α : Fin n →₀ ℕ) {s r : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hsr : ∀ i, s i ≤ r i) : (α.prod fun i e => s i ^ e) ≤ α.prod fun i e => r i ^ e :=
  Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hs i) _)
    fun i _ => pow_le_pow_left₀ (hs i) (hsr i) _

/-- An orthogonal matrix has determinant `±1`. -/
theorem det_orthogonalGroup_eq_one_or {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- The hockey stick: `∑_{i ≤ k} (i + a − 2 choose i) = (a + k − 1 choose k)` for `a ≥ 1`, the dimension
of the scalar homogeneous polynomials of degree `k` in `a` variables as a sum over `a − 1` variables. -/
theorem sum_range_choose_hockey {a : ℕ} (ha : 0 < a) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (a + i - 2).choose i = (a + k - 1).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.lt_or_ge a 2 with h | h
    · obtain rfl : a = 1 := by omega
      simp only [show 1 + k - 1 = k by omega, show 1 + (k + 1) - 2 = k by omega,
        show 1 + (k + 1) - 1 = k + 1 by omega, Nat.choose_self, Nat.choose_succ_self, add_zero]
    · rw [show a + (k + 1) - 1 = (a + k - 1) + 1 by omega,
        show a + (k + 1) - 2 = a + k - 1 by omega, Nat.choose_succ_succ', add_comm]

/-! ## Sums over pairs `i < j` -/

/-- A double sum over `Fin n` split into the diagonal and the pairs `i < j`. -/
theorem sum_sum_eq_sum_diag_add_sum_Ioi {n : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin n → Fin n → M) :
    ∑ i, ∑ j, g i j = ∑ i, g i i + ∑ i, ∑ j ∈ Finset.Ioi i, (g i j + g j i) := by
  have hsplit : ∀ i, ∑ j, g i j =
      g i i + (∑ j ∈ Finset.Ioi i, g i j + ∑ j ∈ Finset.Iio i, g i j) := by
    intro i
    rw [← Finset.sum_union (Finset.disjoint_left.2 fun j hj hj' =>
      absurd ((Finset.mem_Ioi.1 hj).trans (Finset.mem_Iio.1 hj')) (lt_irrefl _)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine congrArg _ (Finset.sum_congr (by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩) fun _ _ => rfl)
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 2
  rw [Finset.sum_comm' (s' := fun j => Finset.Ioi j) (t' := Finset.univ) (fun i j => by simp)]

/-- A double sum of a symmetric family vanishing on the diagonal is twice its sum over `i < j`. -/
theorem sum_sum_eq_two_smul_sum_Ioi {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 • ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  rw [sum_sum_eq_sum_diag_add_sum_Ioi]
  simp only [hdiag, Finset.sum_const_zero, zero_add, Finset.smul_sum, two_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]

/-- `∑ᵢⱼ Tᵢⱼ = 0` when `Tᵢᵢ = 0` and `Tᵢⱼ = −Tⱼᵢ`. -/
theorem sum_sum_eq_zero_of_antisymm {n : ℕ} {M : Type*} [AddCommGroup M] (T : Fin n → Fin n → M)
    (hd : ∀ i, T i i = 0) (ha : ∀ i j, i ≠ j → T i j = -T j i) : ∑ i, ∑ j, T i j = 0 := by
  rw [sum_sum_eq_sum_diag_add_sum_Ioi]
  simp only [hd, Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  rw [ha i j (ne_of_lt (Finset.mem_Ioi.1 hj)), neg_add_cancel]

/-- **The powers of `−f`**: `(−f)ⁿ x = (−1)ⁿ fⁿ x` for `f` commuting with the scalars, as the
Laplacian does; it turns `(−Δ)ⁿ` into `Δⁿ`. -/
theorem iterate_neg_apply {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {f : M → M}
    (hf : ∀ (c : R) x, f (c • x) = c • f x) (n : ℕ) (x : M) :
    (fun y => -f y)^[n] x = ((-1 : R) ^ n) • f^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hf, Function.iterate_succ_apply', pow_succ', mul_smul,
      neg_one_smul]

/-- **The rising factorial as a product**: `(x)_m = ∏_{j<m} (x + j)`. -/
theorem ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (m : ℕ) (x : R) :
    (ascPochhammer R m).eval x = ∏ j ∈ Finset.range m, (x + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-! ## Even and odd parts of an index -/

/-- `p = p_e + e`, `p_e = 2⌊p/2⌋` and `e = p mod 2`, read in any additive monoid with one. -/
theorem natCast_two_mul_div_two_add_mod_two {R : Type*} [AddMonoidWithOne R] (p : ℕ) :
    ((2 * (p / 2) : ℕ) : R) + ((p % 2 : ℕ) : R) = p := by
  rw [← Nat.cast_add, Nat.div_add_mod]

/-- A sum whose odd terms vanish runs over the even indices. -/
theorem sum_range_eq_sum_range_half {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : ∀ i, f (2 * i + 1) = 0) (N : ℕ) :
    ∑ j ∈ Finset.range N, f j = ∑ i ∈ Finset.range ((N + 1) / 2), f (2 * i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k + 1 + 1) / 2 = (k + k + 1) / 2 + 1 by omega, Finset.sum_range_succ,
        show (k + k + 1) / 2 = k by omega, show 2 * k = k + k by ring]
    · rw [hf, add_zero, show (2 * k + 1 + 1 + 1) / 2 = (2 * k + 1 + 1) / 2 by omega]

/-- A sum over `range N` of a function vanishing at the odd integers, `2l − 1 ≤ N ≤ 2l`, is the
sum of its even terms `f(2j)`, `j < l`. -/
theorem sum_range_eq_sum_range_two_mul {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : ∀ i, Odd i → f i = 0) {N l : ℕ} (h1 : 2 * l ≤ N + 1) (h2 : N ≤ 2 * l) :
    ∑ i ∈ Finset.range N, f i = ∑ j ∈ Finset.range l, f (2 * j) := by
  rw [sum_range_eq_sum_range_half (fun i => hf _ (odd_two_mul_add_one i)) N,
    show (N + 1) / 2 = l by omega]

/-- Reordering a triple sum: `∑ⱼ∑ᵢ∑ₖ F i k j = ∑ᵢ∑ₖ∑ⱼ F i k j`. -/
theorem sum_sum_sum_comm_jik {V α β γ : Type*} [AddCommMonoid V] [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → V) :
    ∑ j, ∑ i, ∑ k, F i k j = ∑ i, ∑ k, ∑ j, F i k j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Reordering a triple sum: `∑ⱼ∑ᵢ∑ₖ F j k i = ∑ᵢ∑ₖ∑ⱼ F i k j`. -/
theorem sum_sum_sum_comm_jki {V α β γ : Type*} [AddCommMonoid V] [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → V) :
    ∑ j, ∑ i, ∑ k, F j k i = ∑ i, ∑ k, ∑ j, F i k j :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- An element of a ring with square `−1` is a unit. -/
theorem isUnit_of_mul_self_eq_neg_one {R : Type*} [Ring R] {u : R} (h : u * u = -1) :
    IsUnit u :=
  Units.isUnit ⟨u, -u, by rw [mul_neg, h, neg_neg], by rw [neg_mul, h, neg_neg]⟩

end ClassicalAnalysis
