/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.SymplecticWeylDimension
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.LinearCombination

/-!
# The Weyl dimension product of `sp_{2p}(ℂ)` at the weight `(a, b, 0, …, 0)`

[BDeSELS14b, p. 16] computes the dimension of the irreducible `sp_{2p}(ℂ)`-module with highest
weight `(a, b)_s = (a, b, 0, …, 0)` (`spTwoRowWeight`) by the Weyl dimension formula, here the
product `spWeylDim` of `ClassicalAnalysis.Algebra.SymplecticWeylDimension` (the formula itself is a
cited fact and is not formalized). Adding a first coordinate `x` to a weight `μ` multiplies the
product by one row of factors, those of the roots `2L₀` and `L₀ ± Lⱼ` (`spWeylRow`,
`spWeylDim_cons`); with `spWeylDim p 0 = 1` (`spWeylDim_zero`) two rows give the closed form
`(a − b + 1)(a + b + 2p − 1)(a + 2p − 2)!(b + 2p − 3)!/((2p − 1)!(2p − 3)!(a + 1)!b!)` for
`p = q + 2` (`spWeylDim_spTwoRowWeight`), and one row gives `C(b + 2q + 1, b)` for `p = q + 1`
(`spWeylDim_spTwoRowWeight_one`). The value printed on p. 16 lacks the factor `(2p − 1)!` of the
denominator (`spWeylDim_spTwoRowWeight_printed_eq`, `spWeylDim_spTwoRowWeight_printed`).

On the binomial side, with `dim P_k(ℂ^{2p}) = C(2p + k − 1, k)` (`spBidegDim`) and
`dim H_{a,b} = dim P_a dim P_b − dim P_{a−1} dim P_{b−1}` (`spHarmDim`), [BDeSELS14b, Corollary 5]
computes `dim H_{a,b} − dim H_{a+1,b−1}` (`spHarmDim_sub_eq_spBidegDim`, `spHarmDim_sub_eq`,
`spHarmDim_sub_eq_printed`); it is the Weyl product at `(a, b)_s`
(`spWeylDim_spTwoRowWeight_eq_spHarmDim_sub`). The case `p = 1` (`spHarmDim_one_sub_eq`) and the
symmetry `dim H_{a,b} = dim H_{b,a}` (`spHarmDim_comm`) complete the corollary.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace ClassicalAnalysis

/-! ### Adding a first coordinate -/

/-- The row of factors that a new first coordinate `x` adds to the Weyl product of `sp_{2p}(ℂ)`
at `μ`: `(x + p + 1)/(p + 1)` from the root `2L₀` and, for each old coordinate `j`, the factors
`⟨L₀ ± L_{j+1}, μ' + δ⟩/⟨L₀ ± L_{j+1}, δ⟩` of the roots `L₀ ± L_{j+1}`, where
`μ' = (x, μ)` and `δ = (p + 1, δ_p)` ([BDeSELS14b, p. 16]). -/
def spWeylRow (p : ℕ) (x : ℚ) (μ : Fin p → ℚ) : ℚ :=
  (x + p + 1) / (p + 1) * ∏ j, (x + p + 1 + (μ j + spDelta p j)) / (p + 1 + spDelta p j) *
    ((x + p + 1 - (μ j + spDelta p j)) / (p + 1 - spDelta p j))

/-- Adding a first coordinate: the Weyl product of `sp_{2(p+1)}(ℂ)` at `(x, μ)` is the row
`spWeylRow p x μ` of factors of the roots `2L₀`, `L₀ ± L_j` times the Weyl product of
`sp_{2p}(ℂ)` at `μ`. -/
theorem spWeylDim_cons (p : ℕ) (x : ℚ) (μ : Fin p → ℚ) :
    spWeylDim (p + 1) (Fin.cons x μ) = spWeylRow p x μ * spWeylDim p μ := by
  have hL : spWeylLong (p + 1) (Fin.cons x μ) = (x + p + 1) / (p + 1) * spWeylLong p μ := by
    rw [spWeylLong_eq, spWeylLong_eq, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, spDelta_succ_zero, spDelta_succ_succ]
    congr 1; ring
  have hS : spWeylSum (p + 1) (Fin.cons x μ) =
      (∏ j, (x + p + 1 + (μ j + spDelta p j)) / (p + 1 + spDelta p j)) * spWeylSum p μ := by
    rw [spWeylSum_eq, spWeylSum_eq, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    simp only [Fin.prod_Ioi_succ, Fin.cons_zero, Fin.cons_succ, spDelta_succ_zero,
      spDelta_succ_succ]
    congr 1
    exact prod_congr rfl fun j _ => by ring
  have hD : spWeylDiff (p + 1) (Fin.cons x μ) =
      (∏ j, (x + p + 1 - (μ j + spDelta p j)) / (p + 1 - spDelta p j)) * spWeylDiff p μ := by
    rw [spWeylDiff_eq, spWeylDiff_eq, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    simp only [Fin.prod_Ioi_succ, Fin.cons_zero, Fin.cons_succ, spDelta_succ_zero,
      spDelta_succ_succ]
    congr 1
    exact prod_congr rfl fun j _ => by ring
  rw [spWeylDim, spWeylDim, hL, hS, hD, spWeylRow, prod_mul_distrib]
  ring

/-- The Weyl product at the weight `0` is `1` (the trivial representation). -/
theorem spWeylDim_zero (p : ℕ) : spWeylDim p 0 = 1 := by
  have : (0 : Fin p → ℚ) = spHighestWeight p 0 := by ext i; simp [spHighestWeight]
  rw [this, spWeylDim_spHighestWeight_eq_choose_sub_choose (Nat.zero_le p)]
  simp

/-! ### Telescoping products -/

private theorem prod_range_asc (m c n : ℕ) :
    ∏ k ∈ range n, ((m : ℚ) + c + 1 + k) / (c + 1 + k) =
      ((m + c + n).factorial * c.factorial : ℚ) / ((m + c).factorial * (c + n).factorial) := by
  induction n with
  | zero => rw [prod_range_zero, add_zero, add_zero, div_self (by positivity)]
  | succ n ih =>
    rw [prod_range_succ, ih, show m + c + (n + 1) = m + c + n + 1 by ring,
      show c + (n + 1) = c + n + 1 by ring, Nat.factorial_succ (m + c + n),
      Nat.factorial_succ (c + n)]
    push_cast
    field_simp
    ring

private theorem prod_range_desc (m c n : ℕ) :
    ∏ k ∈ range n, ((m : ℚ) + c + n - k) / (c + n - k) =
      ((m + c + n).factorial * c.factorial : ℚ) / ((m + c).factorial * (c + n).factorial) := by
  rw [← prod_range_asc, ← prod_range_reflect (fun k : ℕ => ((m : ℚ) + c + 1 + k) / (c + 1 + k)) n]
  refine prod_congr rfl fun k hk => ?_
  have := mem_range.1 hk
  rw [Nat.sub_sub, Nat.cast_sub (by omega : 1 + k ≤ n)]
  push_cast
  ring

/-! ### The weight `(a, b, 0, …, 0)` -/

/-- The weight `(a, b, 0, …, 0)` of `sp_{2p}(ℂ)` ([BDeSELS14b, p. 16], the highest weight
`(a, b)_s`). -/
def spTwoRowWeight (p a b : ℕ) : Fin p → ℚ :=
  fun i => if i.val = 0 then a else if i.val = 1 then b else 0

private theorem spTwoRowWeight_succ_succ (q a b : ℕ) :
    spTwoRowWeight (q + 2) a b = Fin.cons (a : ℚ) (Fin.cons (b : ℚ) (0 : Fin q → ℚ)) := by
  ext i
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i <;> simp [spTwoRowWeight]

private theorem spTwoRowWeight_succ_zero (q b : ℕ) :
    spTwoRowWeight (q + 1) b 0 = Fin.cons (b : ℚ) (0 : Fin q → ℚ) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [spTwoRowWeight]

private theorem spTwoRowWeight_one (a b : ℕ) :
    spTwoRowWeight 1 a b = Fin.cons (a : ℚ) (0 : Fin 0 → ℚ) := by
  ext i
  refine Fin.cases ?_ (fun i => i.elim0) i
  simp [spTwoRowWeight]

private theorem spWeylRow_zero (q b : ℕ) :
    spWeylRow q b 0 = ((b + (2 * q + 1)).factorial : ℚ) / (b.factorial * (2 * q + 1).factorial) := by
  have h : ∏ j : Fin q, ((b : ℚ) + q + 1 + ((0 : Fin q → ℚ) j + spDelta q j)) /
      (q + 1 + spDelta q j) * (((b : ℚ) + q + 1 - ((0 : Fin q → ℚ) j + spDelta q j)) /
        (q + 1 - spDelta q j)) =
      (∏ k ∈ range q, ((b : ℚ) + ((q + 1 : ℕ) : ℚ) + q - k) / (((q + 1 : ℕ) : ℚ) + q - k)) *
        ∏ k ∈ range q, ((b : ℚ) + ((0 : ℕ) : ℚ) + 1 + k) / (((0 : ℕ) : ℚ) + 1 + k) := by
    rw [← prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
    refine prod_congr rfl fun j _ => ?_
    simp only [Pi.zero_apply, spDelta_apply]
    push_cast
    ring
  rw [spWeylRow, h, prod_range_desc, prod_range_asc, show b + (q + 1) + q = b + (2 * q + 1) by ring,
    show q + 1 + q = 2 * q + 1 by ring, show b + (q + 1) = b + q + 1 by ring, zero_add,
    Nat.factorial_succ (b + q), Nat.factorial_succ q, Nat.factorial_zero]
  push_cast
  field_simp
  ring_nf

private theorem spWeylRow_cons (q a b : ℕ) :
    spWeylRow (q + 1) a (Fin.cons (b : ℚ) (0 : Fin q → ℚ)) =
      ((a : ℚ) - b + 1) * (a + b + 2 * q + 3) * (a + (2 * q + 2)).factorial /
        ((2 * q + 3).factorial * (a + 1).factorial) := by
  have h : ∏ j : Fin (q + 1),
      ((a : ℚ) + ((q + 1 : ℕ) : ℚ) + 1 +
          ((Fin.cons (b : ℚ) (0 : Fin q → ℚ) : Fin (q + 1) → ℚ) j + spDelta (q + 1) j)) /
        (((q + 1 : ℕ) : ℚ) + 1 + spDelta (q + 1) j) *
      (((a : ℚ) + ((q + 1 : ℕ) : ℚ) + 1 -
          ((Fin.cons (b : ℚ) (0 : Fin q → ℚ) : Fin (q + 1) → ℚ) j + spDelta (q + 1) j)) /
        (((q + 1 : ℕ) : ℚ) + 1 - spDelta (q + 1) j)) =
      ((a : ℚ) + b + 2 * q + 3) / (2 * q + 3) * (a - b + 1) *
        ((∏ k ∈ range q, ((a : ℚ) + ((q + 2 : ℕ) : ℚ) + q - k) / (((q + 2 : ℕ) : ℚ) + q - k)) *
          ∏ k ∈ range q, ((a : ℚ) + ((1 : ℕ) : ℚ) + 1 + k) / (((1 : ℕ) : ℚ) + 1 + k)) := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, spDelta_succ_zero, spDelta_succ_succ]
    rw [← prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
    congr 1
    · push_cast; ring
    · refine prod_congr rfl fun j _ => ?_
      rw [spDelta_apply]
      push_cast
      ring
  rw [spWeylRow, h, prod_range_desc, prod_range_asc, show a + (q + 2) + q = a + (2 * q + 2) by ring,
    show q + 2 + q = 2 * q + 2 by ring, show a + (q + 2) = a + q + 1 + 1 by ring,
    show a + 1 + q = a + q + 1 by ring, show 1 + q = q + 1 by ring,
    show 2 * q + 3 = 2 * q + 2 + 1 by ring, Nat.factorial_succ (a + q + 1),
    Nat.factorial_succ (2 * q + 2), show q + 2 = q + 1 + 1 by ring, Nat.factorial_succ (q + 1),
    Nat.factorial_one]
  push_cast
  field_simp
  ring_nf

/-! ### The Weyl product at `(a, b, 0, …, 0)` -/

/-- **[BDeSELS14b, p. 16]** for one row: the Weyl product of `sp_{2(q+1)}(ℂ)` at `(b, 0, …, 0)` is
`C(b + 2q + 1, b)`, the dimension of `Symᵇ ℂ^{2q+2}`. -/
theorem spWeylDim_spTwoRowWeight_one (q b : ℕ) :
    spWeylDim (q + 1) (spTwoRowWeight (q + 1) b 0) = ((b + 2 * q + 1).choose b : ℚ) := by
  rw [spTwoRowWeight_succ_zero, spWeylDim_cons, spWeylDim_zero, mul_one, spWeylRow_zero,
    show b + 2 * q + 1 = b + (2 * q + 1) by ring, Nat.cast_add_choose]

/-- **[BDeSELS14b, p. 16]** for `p = 1`: the Weyl product of `sp₂(ℂ)` at the weight `(a)` (the
second coordinate `b` of `(a, b)_s` is absent) is `a + 1`. -/
private theorem spWeylDim_one_spTwoRowWeight (a b : ℕ) : spWeylDim 1 (spTwoRowWeight 1 a b) = a + 1 := by
  rw [spTwoRowWeight_one, spWeylDim_cons, spWeylRow]
  simp [spWeylDim, spWeylLong, spWeylSum, spWeylDiff]

/-- **[BDeSELS14b, p. 16]**: for `p = q + 2 ≥ 2`, the Weyl product of `sp_{2p}(ℂ)` at the highest
weight `(a, b)_s = (a, b, 0, …, 0)` is
`(a − b + 1)(a + b + 2p − 1)(a + 2p − 2)!(b + 2p − 3)!/((2p − 1)!(2p − 3)!(a + 1)!b!)`. This is
a rational identity for all `a, b` (the paper takes `a ≥ b`). The printed value lacks the factor
`(2p − 1)!` of the denominator (`spWeylDim_spTwoRowWeight_printed`). -/
theorem spWeylDim_spTwoRowWeight (q a b : ℕ) :
    spWeylDim (q + 2) (spTwoRowWeight (q + 2) a b) =
      ((a : ℚ) - b + 1) * (a + b + 2 * q + 3) * (a + 2 * q + 2).factorial *
          (b + 2 * q + 1).factorial /
        ((2 * q + 3).factorial * (2 * q + 1).factorial * (a + 1).factorial * b.factorial) := by
  rw [spTwoRowWeight_succ_succ, spWeylDim_cons, spWeylDim_cons, spWeylDim_zero, mul_one,
    spWeylRow_cons, spWeylRow_zero, show a + 2 * q + 2 = a + (2 * q + 2) by ring,
    show b + 2 * q + 1 = b + (2 * q + 1) by ring]
  field_simp

/-- **[BDeSELS14b, p. 16]**, as printed: `dim (a, b)_s = (a − b + 1)(a + b + 2p − 1)(a + 2p − 2)!
(b + 2p − 3)!/((2p − 3)!(a + 1)!b!)`, with `p = q + 2`, is `(2p − 1)!` times the Weyl product
(`spWeylDim_spTwoRowWeight`): the printed denominator lacks the factor `(2p − 1)!`. -/
theorem spWeylDim_spTwoRowWeight_printed_eq (q a b : ℕ) :
    ((a : ℚ) - b + 1) * (a + b + 2 * q + 3) * (a + 2 * q + 2).factorial *
          (b + 2 * q + 1).factorial /
        ((2 * q + 1).factorial * (a + 1).factorial * b.factorial) =
      (2 * q + 3).factorial * spWeylDim (q + 2) (spTwoRowWeight (q + 2) a b) := by
  rw [spWeylDim_spTwoRowWeight]
  field_simp

/-- **[BDeSELS14b, p. 16]**, as printed, is not the Weyl product: at `p = 2`, `(a, b) = (1, 0)` the
printed `(a − b + 1)(a + b + 2p − 1)(a + 2p − 2)!(b + 2p − 3)!/((2p − 3)!(a + 1)!b!)` is `24`,
while the Weyl product (the dimension `4` of the defining representation of `sp₄(ℂ)`) is `4`. -/
theorem spWeylDim_spTwoRowWeight_printed :
    ((1 : ℚ) - 0 + 1) * (1 + 0 + 2 * 2 - 1) * (1 + 2 * 2 - 2).factorial *
          (0 + 2 * 2 - 3).factorial /
        ((2 * 2 - 3).factorial * (1 + 1).factorial * (0 : ℕ).factorial) = 24 ∧
      spWeylDim 2 (spTwoRowWeight 2 1 0) = 4 := by
  refine ⟨by norm_num [Nat.factorial], ?_⟩
  rw [spWeylDim_spTwoRowWeight 0 1 0]
  norm_num [Nat.factorial]

/-! ### The binomial side -/

/-- `C(2p + k − 1, k)`, the dimension of the space `P_k(ℂ^{2p})` of homogeneous polynomials of
degree `k` in `2p` complex variables (the library's `bidegDim (2p) k`). -/
def spBidegDim (p k : ℕ) : ℕ := (2 * p + k - 1).choose k

/-- `dim P_a · dim P_b − dim P_{a−1} · dim P_{b−1}` (the second term `0` unless `a, b ≥ 1`), the
dimension of the space `H_{a,b}(ℂ^{2p})` of bi-homogeneous harmonic polynomials of bidegree `(a, b)`
(the library's `finrank_hzHarm_add` at `n = 2p`) ([BDeSELS14b, Corollary 5]). -/
def spHarmDim (p a b : ℕ) : ℕ :=
  spBidegDim p a * spBidegDim p b -
    (if 1 ≤ a ∧ 1 ≤ b then spBidegDim p (a - 1) * spBidegDim p (b - 1) else 0)

/-- **[BDeSELS14b, Corollary 5]**, the case `a ≤ b`: `dim H_{a,b} = dim H_{b,a}`. -/
theorem spHarmDim_comm (p a b : ℕ) : spHarmDim p a b = spHarmDim p b a := by
  simp only [spHarmDim, mul_comm, and_comm]

private theorem spBidegDim_succ_eq (q k : ℕ) : spBidegDim (q + 1) k = (k + (2 * q + 1)).choose k := by
  rw [spBidegDim]; congr 1; omega

private theorem spBidegDim_le_succ (q k : ℕ) : spBidegDim (q + 1) k ≤ spBidegDim (q + 1) (k + 1) := by
  rw [spBidegDim_succ_eq, spBidegDim_succ_eq, show k + 1 + (2 * q + 1) = k + (2 * q + 1) + 1 by ring,
    Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

private theorem spHarmDim_cast (q a b : ℕ) :
    (spHarmDim (q + 1) a b : ℚ) = (spBidegDim (q + 1) a : ℚ) * spBidegDim (q + 1) b -
      (if 1 ≤ a ∧ 1 ≤ b then (spBidegDim (q + 1) (a - 1) : ℚ) * spBidegDim (q + 1) (b - 1)
        else 0) := by
  rw [spHarmDim]
  split_ifs with h
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel,
      Nat.cast_sub (Nat.mul_le_mul (spBidegDim_le_succ q a') (spBidegDim_le_succ q b'))]
    push_cast; ring
  · simp

private theorem spBidegDim_zero (p : ℕ) : spBidegDim p 0 = 1 := by simp [spBidegDim]

private theorem spBidegDim_succ (q k : ℕ) :
    (spBidegDim (q + 2) (k + 1) : ℚ) = spBidegDim (q + 2) k * (k + 2 * q + 4) / (k + 1) := by
  rw [spBidegDim_succ_eq (q + 1), spBidegDim_succ_eq (q + 1),
    show k + 1 + (2 * (q + 1) + 1) = k + (2 * (q + 1) + 1) + 1 by ring, eq_div_iff (by positivity)]
  have h : ((k + (2 * (q + 1) + 1) + 1 : ℕ) : ℚ) * ((k + (2 * (q + 1) + 1)).choose k : ℕ) =
      ((k + (2 * (q + 1) + 1) + 1).choose (k + 1) : ℕ) * ((k + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (k + (2 * (q + 1) + 1)) k
  generalize (((k + (2 * (q + 1) + 1)).choose k : ℕ) : ℚ) = A at h ⊢
  generalize (((k + (2 * (q + 1) + 1) + 1).choose (k + 1) : ℕ) : ℚ) = B at h ⊢
  push_cast at h
  linear_combination -h

private theorem spBidegDim_pred (q k : ℕ) (hk : 1 ≤ k) :
    (spBidegDim (q + 2) (k - 1) : ℚ) = spBidegDim (q + 2) k * k / (k + 2 * q + 3) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, spBidegDim_succ]
  push_cast
  field_simp
  ring

private theorem ite_spBidegDim (q a b : ℕ) :
    (if 1 ≤ a ∧ 1 ≤ b then (spBidegDim (q + 2) (a - 1) : ℚ) * spBidegDim (q + 2) (b - 1) else 0) =
      spBidegDim (q + 2) a * a / (a + 2 * q + 3) * (spBidegDim (q + 2) b * b / (b + 2 * q + 3)) := by
  split_ifs with h
  · rw [spBidegDim_pred q a h.1, spBidegDim_pred q b h.2]
  · rcases Nat.lt_or_ge a 1 with ha | ha
    · obtain rfl : a = 0 := by omega
      simp
    · obtain rfl : b = 0 := by omega
      simp

private theorem factorial_eq_spBidegDim (q k : ℕ) :
    ((k + 2 * q + 2).factorial : ℚ) =
      spBidegDim (q + 2) k * k.factorial * (2 * q + 3).factorial / (k + 2 * q + 3) := by
  rw [spBidegDim_succ_eq (q + 1), show 2 * (q + 1) + 1 = 2 * q + 3 by ring, Nat.cast_add_choose,
    show k + (2 * q + 3) = k + 2 * q + 2 + 1 by ring, Nat.factorial_succ (k + 2 * q + 2)]
  push_cast
  field_simp
  ring

/-- **[BDeSELS14b, Corollary 5]**, the middle expression: for `p = q + 2`,
`dim H_{a,b} − dim H_{a+1,b−1} = dim P_{a,b} − dim P_{a−1,b−1} − dim P_{a+1,b−1} + dim P_{a,b−2}`,
with `dim P_{c,d} = dim P_c · dim P_d` and the terms with a negative index read as `0`
(`H_{a+1,b−1}` is absent for `b = 0`). -/
theorem spHarmDim_sub_eq_spBidegDim (q a b : ℕ) :
    (spHarmDim (q + 2) a b : ℚ) - (if 1 ≤ b then (spHarmDim (q + 2) (a + 1) (b - 1) : ℚ) else 0) =
      (spBidegDim (q + 2) a : ℚ) * spBidegDim (q + 2) b -
        (if 1 ≤ a ∧ 1 ≤ b then (spBidegDim (q + 2) (a - 1) : ℚ) * spBidegDim (q + 2) (b - 1)
          else 0) -
        (if 1 ≤ b then (spBidegDim (q + 2) (a + 1) : ℚ) * spBidegDim (q + 2) (b - 1) else 0) +
        (if 2 ≤ b then (spBidegDim (q + 2) a : ℚ) * spBidegDim (q + 2) (b - 2) else 0) := by
  rcases b with _ | _ | b
  · simp [spHarmDim_cast (q + 1)]
  · simp [spHarmDim_cast (q + 1)]
  · simp only [spHarmDim_cast (q + 1)]
    simp
    ring

/-- **[BDeSELS14b, Corollary 5]**: for `p = q + 2`,
`dim H_{a,b} − dim H_{a+1,b−1} = (a − b + 1)(a + b + 2p − 1)(a + 2p − 2)!(b + 2p − 3)!/
((2p − 1)!(2p − 3)!(a + 1)!b!)` (`H_{a+1,b−1}` is absent for `b = 0`), the Weyl product
`spWeylDim_spTwoRowWeight`. The paper takes `a ≥ b`; the identity holds for all `a, b`. -/
theorem spHarmDim_sub_eq (q a b : ℕ) :
    (spHarmDim (q + 2) a b : ℚ) - (if 1 ≤ b then (spHarmDim (q + 2) (a + 1) (b - 1) : ℚ) else 0) =
      ((a : ℚ) - b + 1) * (a + b + 2 * q + 3) * (a + 2 * q + 2).factorial *
          (b + 2 * q + 1).factorial /
        ((2 * q + 3).factorial * (2 * q + 1).factorial * (a + 1).factorial * b.factorial) := by
  have hN : ((2 * q + 3).factorial : ℚ) = (2 * q + 3) * (2 * q + 2) * (2 * q + 1).factorial := by
    rw [show 2 * q + 3 = 2 * q + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rcases b with _ | c
  · rw [spHarmDim_cast (q + 1), ite_spBidegDim, factorial_eq_spBidegDim, Nat.factorial_succ a]
    simp only [spBidegDim_zero, Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false, ite_false,
      Nat.factorial_zero]
    push_cast
    field_simp
    ring_nf
  · rw [ite_eq_left (Nat.le_add_left 1 c), Nat.add_sub_cancel, spHarmDim_cast (q + 1),
      spHarmDim_cast (q + 1), ite_spBidegDim, ite_spBidegDim, spBidegDim_succ, spBidegDim_succ,
      factorial_eq_spBidegDim, show c + 1 + 2 * q + 1 = c + 2 * q + 2 by ring,
      factorial_eq_spBidegDim, Nat.factorial_succ a, Nat.factorial_succ c, hN]
    push_cast
    field_simp
    ring

/-- **[BDeSELS14b, Corollary 5]**, the printed form: for `p = q + 2`,
`dim H_{a,b} − dim H_{a+1,b−1} = (2p − 1)(2p − 2)(a − b + 1)(a + b + 2p − 1)(a + 2p − 2)!
(b + 2p − 3)!/(((2p − 1)!)²(a + 1)!b!)` (`H_{a+1,b−1}` is absent for `b = 0`; the paper takes
`a ≥ b`, the identity holds for all `a, b`). -/
theorem spHarmDim_sub_eq_printed (q a b : ℕ) :
    (spHarmDim (q + 2) a b : ℚ) - (if 1 ≤ b then (spHarmDim (q + 2) (a + 1) (b - 1) : ℚ) else 0) =
      (2 * (q + 2) - 1 : ℚ) * (2 * (q + 2) - 2) * (a - b + 1) * (a + b + 2 * q + 3) *
          (a + 2 * q + 2).factorial * (b + 2 * q + 1).factorial /
        ((2 * q + 3).factorial ^ 2 * (a + 1).factorial * b.factorial) := by
  have hN : ((2 * q + 3).factorial : ℚ) = (2 * q + 3) * (2 * q + 2) * (2 * q + 1).factorial := by
    rw [show 2 * q + 3 = 2 * q + 1 + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [spHarmDim_sub_eq, hN]
  field_simp
  ring

/-- **[BDeSELS14b, Corollary 5 and p. 16]**: for `p = q + 2`, `dim H_{a,b} − dim H_{a+1,b−1}` is the
Weyl product of `sp_{2p}(ℂ)` at `(a, b)_s = (a, b, 0, …, 0)`. -/
theorem spWeylDim_spTwoRowWeight_eq_spHarmDim_sub (q a b : ℕ) :
    spWeylDim (q + 2) (spTwoRowWeight (q + 2) a b) =
      (spHarmDim (q + 2) a b : ℚ) -
        (if 1 ≤ b then (spHarmDim (q + 2) (a + 1) (b - 1) : ℚ) else 0) := by
  rw [spHarmDim_sub_eq, spWeylDim_spTwoRowWeight]

/-- **[BDeSELS14b, Corollary 5]** for `p = 1`: `dim H_{a,0}(ℂ²) = a + 1` and
`dim H_{a,b} − dim H_{a+1,b−1} = 0` for `b ≥ 1` (the printed formula does not apply: its factor
`2p − 2` vanishes and `(b + 2p − 3)!` is undefined at `b = 0`). -/
theorem spHarmDim_one_sub_eq (a b : ℕ) :
    (spHarmDim 1 a b : ℚ) - (if 1 ≤ b then (spHarmDim 1 (a + 1) (b - 1) : ℚ) else 0) =
      if b = 0 then (a : ℚ) + 1 else 0 := by
  have hD : ∀ k, (spBidegDim 1 k : ℚ) = k + 1 := fun k => by
    rw [spBidegDim_succ_eq 0, show k + (2 * 0 + 1) = k + 1 by ring, Nat.choose_succ_self_right]
    push_cast; ring
  rcases b with _ | _ | b
  · simp [spHarmDim_cast 0, hD]
  · rcases a with _ | a <;> simp [spHarmDim_cast 0, hD]
    ring
  · rcases a with _ | a <;> simp [spHarmDim_cast 0, hD] <;> ring

end ClassicalAnalysis
