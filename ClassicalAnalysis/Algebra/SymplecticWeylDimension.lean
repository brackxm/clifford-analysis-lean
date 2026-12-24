/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The Weyl dimension product of `sp_{2p}(ℂ)` at the weight `(1, …, 1, 0, …, 0)`

[BDeSELS14, Lemma 17] computes the dimension of the irreducible `sp_{2p}(ℂ)`-module with highest
weight `μ = (1, …, 1, 0, …, 0)` (`r` ones, `p − r` zeros) by the Weyl dimension formula
`dim = ∏_{α ∈ R⁺} ⟨α, μ + δ⟩ / ⟨α, δ⟩` (the paper's reference [17], Fulton–Harris; the formula
is a cited fact and is not formalized here). This file defines the product and computes it.

The weights `L_i` are the standard basis vectors of `ℚ^p` (`spL`) with the Euclidean inner
product `⟨L_i, L_j⟩ = δ_ij` (`dotProduct`). The positive roots `R⁺ = {2L_i} ∪ {L_i + L_j, i < j} ∪
{L_i − L_j, i < j}` come in three families; `δ`, half the sum of the positive roots, is
`(p, p − 1, …, 1)` (`spDelta`, `spDelta_apply`). The Weyl product `spWeylDim p μ` is the product
of the three partial products over the long roots `2L_i` (`spWeylLong`), the roots `L_i + L_j`
(`spWeylSum`) and the roots `L_i − L_j` (`spWeylDiff`).

The paper's denominators (i)–(iii) (`spL_two_smul_dotProduct_spDelta`,
`spL_add_dotProduct_spDelta`, `spL_sub_dotProduct_spDelta`), `μ + δ` (`spHighestWeight_add_spDelta`)
and the numerators (i)–(iii) (`spL_two_smul_dotProduct_weight_of_le` etc.) are proved with the
paper's 1-based indices `i + 1`, `j + 1`. The three partial products are `(p + 1)/(p − r + 1)`
(`spWeylLong_spHighestWeight`), `(2p + 1)(2p)⋯(2p − r + 3)(2p − 2r + 2)/((p + 1)p⋯(p − r + 2))`
(`spWeylSum_spHighestWeight`, for `1 ≤ r`; for all `r` in `spWeylSum_spHighestWeight_eq`) and
`p(p − 1)⋯(p − r + 1)/r!` (`spWeylDiff_spHighestWeight`). Their product is
`(2/r!)(2p + 1)(2p)⋯(2p + 3 − r)(p − r + 1)` (`spWeylDim_spHighestWeight`, `1 ≤ r`), which equals
`C(2p, r) − C(2p, r − 2)` for all `r ≤ p` (`spWeylDim_spHighestWeight_eq_choose_sub_choose`), the
dimension of [BDeSELS14, Corollary 2]; the paper's chain of identities between the two forms is
`choose_two_mul_sub_choose_eq_factorial_mul`, `factorial_two_mul_mul_sub_eq` and
`factorial_two_mul_mul_eq_descFactorial`.

The induction behind the partial products adds a new first coordinate: the old coordinates keep
both their value of `δ` and of `μ` (with `r − 1` ones), so the product over `Fin (p + 1)` is the
product over `Fin p` times one row of factors, which telescopes.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace ClassicalAnalysis

/-! ### The weights, the positive roots and `δ` -/

/-- The weight `L_i` of `sp_{2p}(ℂ)`, the `i`-th standard basis vector of `ℚ^p`, so that
`⟨L_i, L_j⟩ = δ_ij` for the Euclidean inner product `dotProduct` ([BDeSELS14, Lemma 17]). -/
def spL {p : ℕ} (i : Fin p) : Fin p → ℚ := Pi.single i 1

/-- `⟨L_i, v⟩ = v_i`. -/
private theorem spL_dotProduct {p : ℕ} (i : Fin p) (v : Fin p → ℚ) : spL i ⬝ᵥ v = v i := by
  simp [spL, single_dotProduct]

/-- The inner product `⟨L_i, L_j⟩ = δ_ij` ([BDeSELS14, Lemma 17]). -/
private theorem spL_dotProduct_spL {p : ℕ} (i j : Fin p) : spL i ⬝ᵥ spL j = if i = j then 1 else 0 := by
  rw [spL_dotProduct, spL, Pi.single_apply, eq_comm]

/-- `⟨2L_i, v⟩ = 2v_i`. -/
private theorem spL_two_smul_dotProduct {p : ℕ} (i : Fin p) (v : Fin p → ℚ) :
    ((2 : ℚ) • spL i) ⬝ᵥ v = 2 * v i := by
  rw [smul_dotProduct, spL_dotProduct, smul_eq_mul]

/-- `⟨L_i + L_j, v⟩ = v_i + v_j`. -/
private theorem spL_add_dotProduct {p : ℕ} (i j : Fin p) (v : Fin p → ℚ) :
    (spL i + spL j) ⬝ᵥ v = v i + v j := by
  rw [add_dotProduct, spL_dotProduct, spL_dotProduct]

/-- `⟨L_i − L_j, v⟩ = v_i − v_j`. -/
private theorem spL_sub_dotProduct {p : ℕ} (i j : Fin p) (v : Fin p → ℚ) :
    (spL i - spL j) ⬝ᵥ v = v i - v j := by
  rw [sub_dotProduct, spL_dotProduct, spL_dotProduct]

/-- `δ`, half the sum of the positive roots `2L_i`, `L_i + L_j`, `L_i − L_j` (`i < j`) of
`sp_{2p}(ℂ)` ([BDeSELS14, Lemma 17]). -/
def spDelta (p : ℕ) : Fin p → ℚ :=
  (1 / 2 : ℚ) • (∑ i, (2 : ℚ) • spL i + ∑ i, ∑ j > i, (spL i + spL j) +
    ∑ i, ∑ j > i, (spL i - spL j))

/-- **[BDeSELS14, Lemma 17]**, p. 34: `δ = pL₁ + (p − 1)L₂ + ⋯ + Lₚ = (p, p − 1, …, 1)`, i.e. the
`i`-th coordinate (0-based) is `p − i`. -/
theorem spDelta_apply {p : ℕ} (i : Fin p) : spDelta p i = p - i.val := by
  have h : ∀ k : Fin p, ∑ j > k, ((spL k + spL j) + (spL k - spL j)) =
      #(Ioi k) • ((2 : ℚ) • spL k) := fun k => by
    rw [← sum_const]
    exact sum_congr rfl fun _ _ => by rw [two_smul, add_add_sub_cancel]
  have hc : ((#(Ioi i) : ℕ) : ℚ) = p - 1 - i.val := by
    have := i.isLt
    rw [Fin.card_Ioi, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have e : ∀ k : Fin p, (2 : ℚ) • spL k + #(Ioi k) • ((2 : ℚ) • spL k) =
      Pi.single k (2 * (1 + (#(Ioi k) : ℚ))) := fun k => by
    ext j; simp only [spL, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [nsmul_eq_mul]; split_ifs <;> ring
  rw [spDelta, add_assoc, ← sum_add_distrib]
  simp only [← sum_add_distrib, h, e, univ_sum_single, Pi.smul_apply, smul_eq_mul, hc]
  ring

/-- `δ` is positive: `δ_i = p − i > 0`. -/
private theorem spDelta_pos {p : ℕ} (i : Fin p) : 0 < spDelta p i := by
  rw [spDelta_apply]
  have : (i.val : ℚ) + 1 ≤ p := by exact_mod_cast i.isLt
  linarith

/-! ### The Weyl dimension product -/

/-- The partial Weyl product `∏_{i} ⟨2L_i, μ + δ⟩ / ⟨2L_i, δ⟩` over the long positive roots
`2L_i` of `sp_{2p}(ℂ)` ([BDeSELS14, Lemma 17]). -/
def spWeylLong (p : ℕ) (μ : Fin p → ℚ) : ℚ :=
  ∏ i, ((2 : ℚ) • spL i) ⬝ᵥ (μ + spDelta p) / ((2 : ℚ) • spL i) ⬝ᵥ spDelta p

/-- The partial Weyl product `∏_{i < j} ⟨L_i + L_j, μ + δ⟩ / ⟨L_i + L_j, δ⟩` over the positive
roots `L_i + L_j` of `sp_{2p}(ℂ)` ([BDeSELS14, Lemma 17]). -/
def spWeylSum (p : ℕ) (μ : Fin p → ℚ) : ℚ :=
  ∏ i, ∏ j > i, (spL i + spL j) ⬝ᵥ (μ + spDelta p) / (spL i + spL j) ⬝ᵥ spDelta p

/-- The partial Weyl product `∏_{i < j} ⟨L_i − L_j, μ + δ⟩ / ⟨L_i − L_j, δ⟩` over the positive
roots `L_i − L_j` of `sp_{2p}(ℂ)` ([BDeSELS14, Lemma 17]). -/
def spWeylDiff (p : ℕ) (μ : Fin p → ℚ) : ℚ :=
  ∏ i, ∏ j > i, (spL i - spL j) ⬝ᵥ (μ + spDelta p) / (spL i - spL j) ⬝ᵥ spDelta p

/-- The Weyl dimension product `∏_{α ∈ R⁺} ⟨α, μ + δ⟩ / ⟨α, δ⟩` of `sp_{2p}(ℂ)` at the weight `μ`,
the product of the partial products over the three families `2L_i`, `L_i + L_j`, `L_i − L_j`
(`i < j`) of positive roots ([BDeSELS14, Lemma 17]; by the Weyl dimension formula, the paper's
reference [17], Fulton–Harris, not formalized here, the dimension of the irreducible module of
highest weight `μ`). -/
def spWeylDim (p : ℕ) (μ : Fin p → ℚ) : ℚ :=
  spWeylLong p μ * spWeylSum p μ * spWeylDiff p μ

/-! ### The denominators -/

/-- **[BDeSELS14, Lemma 17]**, denominators (i), p. 35: `⟨2L_i, δ⟩ = 2(p − i + 1)` (the paper's
index is `i + 1`). -/
theorem spL_two_smul_dotProduct_spDelta {p : ℕ} (i : Fin p) :
    ((2 : ℚ) • spL i) ⬝ᵥ spDelta p = 2 * ((p : ℚ) - (i.val + 1) + 1) := by
  rw [spL_two_smul_dotProduct, spDelta_apply]; ring

/-- **[BDeSELS14, Lemma 17]**, denominators (ii), p. 35: `⟨L_i + L_j, δ⟩ = 2p + 2 − (i + j)`
(the paper's indices are `i + 1`, `j + 1`). -/
theorem spL_add_dotProduct_spDelta {p : ℕ} (i j : Fin p) :
    (spL i + spL j) ⬝ᵥ spDelta p = 2 * (p : ℚ) + 2 - ((i.val + 1) + (j.val + 1)) := by
  rw [spL_add_dotProduct, spDelta_apply, spDelta_apply]; ring

/-- **[BDeSELS14, Lemma 17]**, denominators (iii), p. 35: `⟨L_i − L_j, δ⟩ = j − i` (the paper's
indices are `i + 1`, `j + 1`). -/
theorem spL_sub_dotProduct_spDelta {p : ℕ} (i j : Fin p) :
    (spL i - spL j) ⬝ᵥ spDelta p = ((j.val : ℚ) + 1) - (i.val + 1) := by
  rw [spL_sub_dotProduct, spDelta_apply, spDelta_apply]; ring

/-! ### The weight `(1, …, 1, 0, …, 0)` and the numerators -/

/-- The weight `μ = (1, …, 1, 0, …, 0)` of `sp_{2p}(ℂ)`, with `r` ones and `p − r` zeros
([BDeSELS14, Lemma 17]). -/
def spHighestWeight (p r : ℕ) : Fin p → ℚ := fun i => if i.val < r then 1 else 0

/-- **[BDeSELS14, Lemma 17]**, p. 35: `μ + δ = (p + 1, p, …, p − r + 2, p − r, …, 2, 1)`: the
`i`-th coordinate (1-based, the paper's `i` is `i + 1` here) is `p − i + 2` for `i ≤ r` and
`p − i + 1` for `i > r`. -/
theorem spHighestWeight_add_spDelta (p r : ℕ) (i : Fin p) :
    (spHighestWeight p r + spDelta p) i =
      if i.val + 1 ≤ r then (p : ℚ) - (i.val + 1) + 2 else (p : ℚ) - (i.val + 1) + 1 := by
  simp only [Pi.add_apply, spHighestWeight, spDelta_apply, Nat.lt_iff_add_one_le]
  split_ifs <;> ring

/-- **[BDeSELS14, Lemma 17]**, numerators (i), p. 35, `i = 1, …, r`: `⟨2L_i, μ + δ⟩ = 2(p − i + 2)`
(the paper's index is `i + 1`). -/
theorem spL_two_smul_dotProduct_weight_of_le {p r : ℕ} {i : Fin p} (hi : i.val + 1 ≤ r) :
    ((2 : ℚ) • spL i) ⬝ᵥ (spHighestWeight p r + spDelta p) = 2 * ((p : ℚ) - (i.val + 1) + 2) := by
  rw [spL_two_smul_dotProduct, spHighestWeight_add_spDelta, ite_eq_left hi]

/-- **[BDeSELS14, Lemma 17]**, numerators (i), p. 35, `i = r + 1, …, p`:
`⟨2L_i, μ + δ⟩ = 2(p − i + 1)` (the paper's index is `i + 1`). -/
private theorem spL_two_smul_dotProduct_weight_of_lt {p r : ℕ} {i : Fin p} (hi : r < i.val + 1) :
    ((2 : ℚ) • spL i) ⬝ᵥ (spHighestWeight p r + spDelta p) = 2 * ((p : ℚ) - (i.val + 1) + 1) := by
  rw [spL_two_smul_dotProduct, spHighestWeight_add_spDelta, ite_eq_right (by omega)]

/-- **[BDeSELS14, Lemma 17]**, numerators (ii), p. 35, `i < j = 1, …, r`:
`⟨L_i + L_j, μ + δ⟩ = 2p + 4 − (i + j)` (the paper's indices are `i + 1`, `j + 1`). -/
private theorem spL_add_dotProduct_weight_of_le {p r : ℕ} {i j : Fin p} (hij : i < j)
    (hj : j.val + 1 ≤ r) :
    (spL i + spL j) ⬝ᵥ (spHighestWeight p r + spDelta p) =
      2 * (p : ℚ) + 4 - ((i.val + 1) + (j.val + 1)) := by
  have : i.val < j.val := hij
  rw [spL_add_dotProduct, spHighestWeight_add_spDelta, spHighestWeight_add_spDelta, ite_eq_left hj,
    ite_eq_left (by omega)]
  ring

/-- **[BDeSELS14, Lemma 17]**, numerators (ii), p. 35, `i = 1, …, r`, `j = r + 1, …, p`:
`⟨L_i + L_j, μ + δ⟩ = 2p + 3 − (i + j)` (the paper's indices are `i + 1`, `j + 1`). -/
private theorem spL_add_dotProduct_weight_of_le_of_lt {p r : ℕ} {i j : Fin p} (hi : i.val + 1 ≤ r)
    (hj : r < j.val + 1) :
    (spL i + spL j) ⬝ᵥ (spHighestWeight p r + spDelta p) =
      2 * (p : ℚ) + 3 - ((i.val + 1) + (j.val + 1)) := by
  rw [spL_add_dotProduct, spHighestWeight_add_spDelta, spHighestWeight_add_spDelta, ite_eq_left hi,
    ite_eq_right (by omega)]
  ring

/-- **[BDeSELS14, Lemma 17]**, numerators (ii), p. 35, `i < j = r + 1, …, p`:
`⟨L_i + L_j, μ + δ⟩ = 2p + 2 − (i + j)` (the paper's indices are `i + 1`, `j + 1`). -/
private theorem spL_add_dotProduct_weight_of_lt {p r : ℕ} {i j : Fin p} (hij : i < j)
    (hi : r < i.val + 1) :
    (spL i + spL j) ⬝ᵥ (spHighestWeight p r + spDelta p) =
      2 * (p : ℚ) + 2 - ((i.val + 1) + (j.val + 1)) := by
  have : i.val < j.val := hij
  rw [spL_add_dotProduct, spHighestWeight_add_spDelta, spHighestWeight_add_spDelta,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  ring

/-- **[BDeSELS14, Lemma 17]**, numerators (iii), p. 35, `i < j = 1, …, r`:
`⟨L_i − L_j, μ + δ⟩ = j − i` (the paper's indices are `i + 1`, `j + 1`). -/
private theorem spL_sub_dotProduct_weight_of_le {p r : ℕ} {i j : Fin p} (hij : i < j)
    (hj : j.val + 1 ≤ r) :
    (spL i - spL j) ⬝ᵥ (spHighestWeight p r + spDelta p) = ((j.val : ℚ) + 1) - (i.val + 1) := by
  have : i.val < j.val := hij
  rw [spL_sub_dotProduct, spHighestWeight_add_spDelta, spHighestWeight_add_spDelta, ite_eq_left hj,
    ite_eq_left (by omega)]
  ring

/-- **[BDeSELS14, Lemma 17]**, numerators (iii), p. 35, `i = 1, …, r`, `j = r + 1, …, p`:
`⟨L_i − L_j, μ + δ⟩ = j − i + 1` (the paper's indices are `i + 1`, `j + 1`). -/
private theorem spL_sub_dotProduct_weight_of_le_of_lt {p r : ℕ} {i j : Fin p} (hi : i.val + 1 ≤ r)
    (hj : r < j.val + 1) :
    (spL i - spL j) ⬝ᵥ (spHighestWeight p r + spDelta p) =
      ((j.val : ℚ) + 1) - (i.val + 1) + 1 := by
  rw [spL_sub_dotProduct, spHighestWeight_add_spDelta, spHighestWeight_add_spDelta, ite_eq_left hi,
    ite_eq_right (by omega)]
  ring

/-- **[BDeSELS14, Lemma 17]**, numerators (iii), p. 35, `i < j = r + 1, …, p`:
`⟨L_i − L_j, μ + δ⟩ = j − i` (the paper's indices are `i + 1`, `j + 1`). -/
private theorem spL_sub_dotProduct_weight_of_lt {p r : ℕ} {i j : Fin p} (hij : i < j)
    (hi : r < i.val + 1) :
    (spL i - spL j) ⬝ᵥ (spHighestWeight p r + spDelta p) = ((j.val : ℚ) + 1) - (i.val + 1) := by
  have : i.val < j.val := hij
  rw [spL_sub_dotProduct, spHighestWeight_add_spDelta, spHighestWeight_add_spDelta,
    ite_eq_right (by omega), ite_eq_right (by omega)]
  ring

/-! ### The partial products at `(1, …, 1, 0, …, 0)` -/

/-- The long-root partial product as `∏_i (μ_i + δ_i)/δ_i`. -/
theorem spWeylLong_eq {p : ℕ} (μ : Fin p → ℚ) :
    spWeylLong p μ = ∏ i, (μ i + spDelta p i) / spDelta p i := by
  simp only [spWeylLong, spL_two_smul_dotProduct, Pi.add_apply]
  exact prod_congr rfl fun _ _ => mul_div_mul_left _ _ two_ne_zero

/-- The partial product over the roots `L_i + L_j` as
`∏_{i<j} (μ_i + δ_i + μ_j + δ_j)/(δ_i + δ_j)`. -/
theorem spWeylSum_eq {p : ℕ} (μ : Fin p → ℚ) :
    spWeylSum p μ = ∏ i, ∏ j > i,
      (μ i + spDelta p i + (μ j + spDelta p j)) / (spDelta p i + spDelta p j) := by
  simp only [spWeylSum, spL_add_dotProduct, Pi.add_apply]

/-- The partial product over the roots `L_i − L_j` as
`∏_{i<j} (μ_i + δ_i − μ_j − δ_j)/(δ_i − δ_j)`. -/
theorem spWeylDiff_eq {p : ℕ} (μ : Fin p → ℚ) :
    spWeylDiff p μ = ∏ i, ∏ j > i,
      (μ i + spDelta p i - (μ j + spDelta p j)) / (spDelta p i - spDelta p j) := by
  simp only [spWeylDiff, spL_sub_dotProduct, Pi.add_apply]

/-- The first coordinate of `δ` for `sp_{2(p+1)}(ℂ)` is `p + 1`. -/
theorem spDelta_succ_zero (p : ℕ) : spDelta (p + 1) 0 = p + 1 := by
  simp [spDelta_apply]

/-- The coordinates of `δ` for `sp_{2(p+1)}(ℂ)` after the first one are those of `δ` for
`sp_{2p}(ℂ)`. -/
theorem spDelta_succ_succ {p : ℕ} (i : Fin p) : spDelta (p + 1) i.succ = spDelta p i := by
  simp only [spDelta_apply, Fin.val_succ]; push_cast; ring

private theorem spHighestWeight_succ_zero (p r : ℕ) : spHighestWeight (p + 1) (r + 1) 0 = 1 := by
  simp [spHighestWeight]

private theorem spHighestWeight_succ_succ {p r : ℕ} (i : Fin p) :
    spHighestWeight (p + 1) (r + 1) i.succ = spHighestWeight p r i := by
  simp [spHighestWeight]

private theorem spHighestWeight_zero (p : ℕ) : spHighestWeight p 0 = 0 := by
  ext i; simp [spHighestWeight]

private theorem spHighestWeight_add_spDelta_apply (p r : ℕ) (j : Fin p) :
    spHighestWeight p r j + spDelta p j = (if j.val < r then 1 else 0) + ((p : ℚ) - j.val) := by
  rw [spHighestWeight, spDelta_apply]

private theorem spWeylLong_succ (p r : ℕ) :
    spWeylLong (p + 1) (spHighestWeight (p + 1) (r + 1)) =
      ((p : ℚ) + 2) / (p + 1) * spWeylLong p (spHighestWeight p r) := by
  rw [spWeylLong_eq, spWeylLong_eq, Fin.prod_univ_succ, spHighestWeight_succ_zero,
    spDelta_succ_zero]
  simp only [spHighestWeight_succ_succ, spDelta_succ_succ]
  congr 2; ring

private theorem spWeylSum_succ (p r : ℕ) :
    spWeylSum (p + 1) (spHighestWeight (p + 1) (r + 1)) =
      (∏ j ∈ range p, (2 * (p : ℚ) + 2 + (if j < r then 1 else 0) - j) / (2 * p + 1 - j)) *
        spWeylSum p (spHighestWeight p r) := by
  rw [spWeylSum_eq, spWeylSum_eq, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  simp only [Fin.prod_Ioi_succ, spHighestWeight_succ_zero, spHighestWeight_succ_succ,
    spDelta_succ_zero, spDelta_succ_succ]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun j _ => ?_
  rw [spHighestWeight_add_spDelta_apply, spDelta_apply]
  congr 1 <;> ring

private theorem spWeylDiff_succ (p r : ℕ) :
    spWeylDiff (p + 1) (spHighestWeight (p + 1) (r + 1)) =
      (∏ j ∈ range p, ((j : ℚ) + 2 - (if j < r then 1 else 0)) / (j + 1)) *
        spWeylDiff p (spHighestWeight p r) := by
  rw [spWeylDiff_eq, spWeylDiff_eq, Fin.prod_univ_succ, Fin.prod_Ioi_zero]
  simp only [Fin.prod_Ioi_succ, spHighestWeight_succ_zero, spHighestWeight_succ_succ,
    spDelta_succ_zero, spDelta_succ_succ]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range]
  refine prod_congr rfl fun j _ => ?_
  rw [spHighestWeight_add_spDelta_apply, spDelta_apply]
  congr 1 <;> ring

/-- Telescoping: `∏_{k < n} g(k)/g(k + 1) = g(0)/g(n)`. -/
private theorem prod_range_div_succ (g : ℕ → ℚ) :
    ∀ n, (∀ k ≤ n, g k ≠ 0) → ∏ k ∈ range n, g k / g (k + 1) = g 0 / g n
  | 0, h => by simp [div_self (h 0 le_rfl)]
  | n + 1, h => by
    rw [prod_range_succ, prod_range_div_succ g n fun k hk => h k (by omega)]
    rw [div_mul_div_cancel₀ (h n (by omega))]

private theorem row_sum (s r : ℕ) :
    ∏ j ∈ range (s + r),
        (2 * ((s + r : ℕ) : ℚ) + 2 + (if j < r then 1 else 0) - j) / (2 * (s + r : ℕ) + 1 - j) =
      (2 * ((s + r : ℕ) : ℚ) + 3) * (2 * (s + r : ℕ) + 2) /
        ((2 * (s + r : ℕ) + 3 - r) * ((s + r : ℕ) + 2)) := by
  rw [add_comm s r]
  rw [prod_range_add]
  push_cast
  have hs : (0 : ℚ) ≤ s := Nat.cast_nonneg s
  have h1 : ∏ x ∈ range r,
      (2 * ((r : ℚ) + s) + 2 + (if x < r then 1 else 0) - x) / (2 * (r + s) + 1 - x) =
      ∏ k ∈ range r, (fun k : ℕ => (2 * ((r : ℚ) + s) + 3 - k) * (2 * (r + s) + 2 - k)) k /
        (fun k : ℕ => (2 * ((r : ℚ) + s) + 3 - k) * (2 * (r + s) + 2 - k)) (k + 1) := by
    refine prod_congr rfl fun k hk => ?_
    have hk' : (k : ℚ) + 1 ≤ r := by exact_mod_cast mem_range.1 hk
    rw [ite_eq_left (mem_range.1 hk)]
    push_cast
    rw [div_eq_div_iff (by linarith) (mul_ne_zero (by linarith) (by linarith))]
    ring
  have h2 : ∏ x ∈ range s, (2 * ((r : ℚ) + s) + 2 + (if r + x < r then 1 else 0) - ((r : ℚ) + x)) /
      (2 * (r + s) + 1 - ((r : ℚ) + x)) =
      ∏ k ∈ range s, (fun k : ℕ => 2 * ((r : ℚ) + s) + 2 - r - k) k /
        (fun k : ℕ => 2 * ((r : ℚ) + s) + 2 - r - k) (k + 1) := by
    refine prod_congr rfl fun k _ => ?_
    rw [ite_eq_right (by omega)]
    push_cast
    ring_nf
  have hg1 : ∀ k ≤ r, (2 * ((r : ℚ) + s) + 3 - k) * (2 * (r + s) + 2 - k) ≠ 0 := fun k hk => by
    have hk' : (k : ℚ) ≤ r := by exact_mod_cast hk
    exact mul_ne_zero (by linarith) (by linarith)
  have hg2 : ∀ k ≤ s, 2 * ((r : ℚ) + s) + 2 - r - k ≠ 0 := fun k hk => by
    have hk' : (k : ℚ) ≤ s := by exact_mod_cast hk
    linarith
  rw [h1, h2, prod_range_div_succ _ r hg1, prod_range_div_succ _ s hg2]
  push_cast
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (hg1 r le_rfl) (by linarith))
    (mul_ne_zero (by linarith) (by linarith))]
  ring

/-- Telescoping: `∏_{k < n} g(k + 1)/g(k) = g(n)/g(0)`. -/
private theorem prod_range_succ_div (g : ℕ → ℚ) :
    ∀ n, (∀ k ≤ n, g k ≠ 0) → ∏ k ∈ range n, g (k + 1) / g k = g n / g 0
  | 0, h => by simp [div_self (h 0 le_rfl)]
  | n + 1, h => by
    rw [prod_range_succ, prod_range_succ_div g n fun k hk => h k (by omega), mul_comm,
      div_mul_div_cancel₀ (h n (by omega))]

private theorem row_diff (s r : ℕ) :
    ∏ j ∈ range (s + r), ((j : ℚ) + 2 - (if j < r then 1 else 0)) / (j + 1) =
      (((s + r : ℕ) : ℚ) + 1) / (r + 1) := by
  rw [add_comm s r, prod_range_add]
  have h1 : ∏ x ∈ range r, ((x : ℚ) + 2 - (if x < r then 1 else 0)) / (x + 1) = 1 :=
    prod_eq_one fun k hk => by
      rw [ite_eq_left (mem_range.1 hk), div_eq_one_iff_eq (by positivity)]; ring
  have h2 : ∏ x ∈ range s, (((r + x : ℕ) : ℚ) + 2 - (if r + x < r then 1 else 0)) /
      ((r + x : ℕ) + 1) =
      ∏ k ∈ range s, (fun k : ℕ => (r : ℚ) + k + 1) (k + 1) / (fun k : ℕ => (r : ℚ) + k + 1) k :=
    prod_congr rfl fun k _ => by
      rw [ite_eq_right (by omega)]; push_cast; ring_nf
  rw [h1, h2, prod_range_succ_div (fun k : ℕ => (r : ℚ) + k + 1) s fun k _ => by positivity]
  push_cast
  ring

private theorem descFactorial_cast_ne_zero {n k : ℕ} (h : k ≤ n) : (n.descFactorial k : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h' => by rw [Nat.descFactorial_eq_zero_iff_lt] at h'; omega

private theorem spWeylLong_closed (s r : ℕ) :
    spWeylLong (s + r) (spHighestWeight (s + r) r) = ((s : ℚ) + r + 1) / (s + 1) := by
  induction r with
  | zero =>
    simp only [spHighestWeight_zero, spWeylLong_eq, Nat.cast_zero, add_zero]
    rw [div_self (by positivity)]
    exact prod_eq_one fun i _ => by
      rw [Pi.zero_apply, zero_add, div_self (spDelta_pos i).ne']
  | succ r ih =>
    rw [← add_assoc, spWeylLong_succ, ih]
    push_cast
    field_simp
    ring

private theorem spWeylSum_closed (s r : ℕ) :
    spWeylSum (s + r) (spHighestWeight (s + r) r) =
      2 * ((s : ℚ) + 1) * ((2 * (s + r) + 1).descFactorial r : ℕ) /
        ((2 * s + r + 2) * ((s + r + 1).descFactorial r : ℕ)) := by
  induction r with
  | zero =>
    rw [spHighestWeight_zero, spWeylSum_eq]
    simp only [Nat.descFactorial_zero, Nat.cast_one, Nat.cast_zero, add_zero, mul_one]
    rw [show (2 : ℚ) * s + 2 = 2 * (s + 1) by ring, div_self (by positivity)]
    exact prod_eq_one fun i _ => prod_eq_one fun j _ => by
      rw [Pi.zero_apply, Pi.zero_apply, zero_add, zero_add,
        div_self (by linarith [spDelta_pos i, spDelta_pos j])]
  | succ r ih =>
    rw [← add_assoc, spWeylSum_succ, row_sum, ih,
      show 2 * (s + r + 1) + 1 = 2 * (s + r) + 2 + 1 by ring, Nat.succ_descFactorial_succ,
      show s + r + 1 + 1 = s + r + 1 + 1 by rfl, Nat.succ_descFactorial_succ]
    have hB : (2 * s + r + 2) * (2 * (s + r) + 2).descFactorial r =
        (2 * (s + r) + 2) * (2 * (s + r) + 1).descFactorial r := by
      have := Nat.succ_descFactorial (2 * (s + r) + 1) r
      rwa [show 2 * (s + r) + 1 + 1 - r = 2 * s + r + 2 by omega] at this
    have hB' : ((2 * (s + r) + 2).descFactorial r : ℚ) =
        (2 * ((s : ℚ) + r) + 2) * ((2 * (s + r) + 1).descFactorial r : ℕ) / (2 * s + r + 2) := by
      rw [eq_div_iff (by positivity)]
      exact_mod_cast (mul_comm _ _).trans hB
    have hC := descFactorial_cast_ne_zero (show r ≤ s + r + 1 by omega)
    push_cast
    rw [hB']
    have : (2 * ((s : ℚ) + r) + 3 - r) ≠ 0 := by
      rw [show 2 * ((s : ℚ) + r) + 3 - r = 2 * s + r + 3 by ring]; positivity
    field_simp
    ring

private theorem spWeylDiff_closed (s r : ℕ) :
    spWeylDiff (s + r) (spHighestWeight (s + r) r) =
      ((s + r).descFactorial r : ℕ) / (r.factorial : ℚ) := by
  induction r with
  | zero =>
    rw [spHighestWeight_zero, spWeylDiff_eq]
    simp only [Nat.descFactorial_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact prod_eq_one fun i _ => prod_eq_one fun j hj => by
      have hij : (i.val : ℚ) < j.val := by exact_mod_cast (mem_Ioi.1 hj)
      rw [Pi.zero_apply, Pi.zero_apply, zero_add, zero_add, div_self]
      rw [spDelta_apply, spDelta_apply]
      linarith
  | succ r ih =>
    rw [← add_assoc, spWeylDiff_succ, row_diff, ih, Nat.succ_descFactorial_succ,
      Nat.factorial_succ]
    push_cast
    field_simp

/-- **[BDeSELS14, Lemma 17]**, p. 35, the long roots: for `μ = (1, …, 1, 0, …, 0)` with `r ≤ p`
ones, `∏_{α = 2L_i} ⟨α, μ + δ⟩ / ⟨α, δ⟩ = (p + 1)/(p − r + 1)`. -/
theorem spWeylLong_spHighestWeight {p r : ℕ} (hr : r ≤ p) :
    spWeylLong p (spHighestWeight p r) = ((p : ℚ) + 1) / ((p : ℚ) - r + 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + r := ⟨p - r, by omega⟩
  rw [spWeylLong_closed]
  push_cast
  congr 1; ring

/-- **[BDeSELS14, Lemma 17]**, the roots `L_i + L_j` in a form valid for all `r ≤ p` (including
`r = 0`): `∏_{α = L_i + L_j} ⟨α, μ + δ⟩ / ⟨α, δ⟩ = 2(p − r + 1) (2p + 1)(2p)⋯(2p − r + 2) /
((2p + 2 − r) (p + 1)p⋯(p − r + 2))`, the descending products having `r` factors. -/
theorem spWeylSum_spHighestWeight_eq {p r : ℕ} (hr : r ≤ p) :
    spWeylSum p (spHighestWeight p r) =
      2 * ((p : ℚ) - r + 1) * ((2 * p + 1).descFactorial r : ℕ) /
        ((2 * (p : ℚ) + 2 - r) * ((p + 1).descFactorial r : ℕ)) := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + r := ⟨p - r, by omega⟩
  rw [spWeylSum_closed]
  push_cast
  congr 1 <;> ring

/-- **[BDeSELS14, Lemma 17]**, p. 35, the roots `L_i + L_j`: for `μ = (1, …, 1, 0, …, 0)` with
`1 ≤ r ≤ p` ones, `∏_{α = L_i + L_j} ⟨α, μ + δ⟩ / ⟨α, δ⟩ = (2p + 1)(2p)⋯(2p − r + 3)(2p − 2r + 2) /
((p + 1)p⋯(p − r + 2))`, with `r − 1` factors `(2p + 1)⋯(2p − r + 3)` and `r` factors
`(p + 1)⋯(p − r + 2)`. For `r = 0` the printed right side reads `(2p + 2)/1 ≠ 1`; the form valid for
all `r` is `spWeylSum_spHighestWeight_eq`. -/
theorem spWeylSum_spHighestWeight {p r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ p) :
    spWeylSum p (spHighestWeight p r) =
      ((2 * p + 1).descFactorial (r - 1) : ℕ) * (2 * (p : ℚ) - 2 * r + 2) /
        ((p + 1).descFactorial r : ℕ) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  rw [spWeylSum_spHighestWeight_eq hr, Nat.add_sub_cancel, Nat.descFactorial_succ,
    Nat.cast_mul, Nat.cast_sub (by omega)]
  have hp : (k : ℚ) + 1 ≤ p := by exact_mod_cast hr
  have hC := descFactorial_cast_ne_zero (show k + 1 ≤ p + 1 by omega)
  push_cast
  have : 2 * (p : ℚ) + 2 - (k + 1) ≠ 0 := by linarith
  rw [div_eq_div_iff (mul_ne_zero this hC) hC]
  ring

/-- **[BDeSELS14, Lemma 17]**, p. 35, the roots `L_i − L_j`: for `μ = (1, …, 1, 0, …, 0)` with
`r ≤ p` ones, `∏_{α = L_i − L_j} ⟨α, μ + δ⟩ / ⟨α, δ⟩ = p(p − 1)⋯(p − r + 1)/r!` (the paper's
denominator `r(r − 1)⋯2` is `r!`). -/
theorem spWeylDiff_spHighestWeight {p r : ℕ} (hr : r ≤ p) :
    spWeylDiff p (spHighestWeight p r) = (p.descFactorial r : ℕ) / (r.factorial : ℚ) := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + r := ⟨p - r, by omega⟩
  exact spWeylDiff_closed s r

private theorem spWeylDim_spHighestWeight_eq_factorial {p r : ℕ} (hr : r ≤ p) :
    spWeylDim p (spHighestWeight p r) =
      2 * ((2 * p).factorial : ℚ) / (r.factorial * (2 * p - r + 2).factorial) *
        (2 * p + 1) * ((p : ℚ) - r + 1) := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + r := ⟨p - r, by omega⟩
  rw [spWeylDim, spWeylLong_closed, spWeylSum_closed, spWeylDiff_closed,
    show 2 * (s + r) - r + 2 = 2 * s + r + 1 + 1 by omega]
  have hD : ((s + r).descFactorial r : ℚ) =
      (s + 1) * ((s + r + 1).descFactorial r : ℕ) / (s + r + 1) := by
    have := Nat.succ_descFactorial (s + r) r
    rw [show s + r + 1 - r = s + 1 by omega] at this
    rw [eq_div_iff (by positivity)]
    exact_mod_cast ((mul_comm _ _).trans this.symm)
  have hA : ((2 * (s + r) + 1).descFactorial r : ℚ) =
      (2 * (s + r) + 1) * ((2 * (s + r)).factorial : ℕ) / ((2 * s + r + 1).factorial : ℕ) := by
    have := Nat.factorial_mul_descFactorial (show r ≤ 2 * (s + r) + 1 by omega)
    rw [show 2 * (s + r) + 1 - r = 2 * s + r + 1 by omega, Nat.factorial_succ] at this
    rw [eq_div_iff (by positivity)]
    exact_mod_cast ((mul_comm _ _).trans this)
  have hC := descFactorial_cast_ne_zero (show r ≤ s + r + 1 by omega)
  rw [hD, hA, Nat.factorial_succ (2 * s + r + 1)]
  push_cast
  field_simp
  ring

/-- **[BDeSELS14, Corollary 2 and Lemma 17]**, p. 36: `C(2p, r) − C(2p, r − 2) =
(2p)!/(r!(2p − r + 2)!) ((2p − r + 1)(2p − r + 2) − (r − 1)r)` for `r ≤ 2p`, with the convention
`C(2p, r − 2) = 0` for `r < 2`. -/
theorem choose_two_mul_sub_choose_eq_factorial_mul {p r : ℕ} (hr : r ≤ 2 * p) :
    ((2 * p).choose r : ℚ) - (if 2 ≤ r then ((2 * p).choose (r - 2) : ℚ) else 0) =
      ((2 * p).factorial : ℚ) / (r.factorial * (2 * p - r + 2).factorial) *
        ((2 * (p : ℚ) - r + 1) * (2 * p - r + 2) - (r - 1) * r) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * p = r + m := ⟨2 * p - r, by omega⟩
  have hp : 2 * (p : ℚ) = r + m := by exact_mod_cast hm
  rw [hm, hp, Nat.cast_choose ℚ (by omega : r ≤ r + m), Nat.add_sub_cancel_left]
  split_ifs with h2
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
    rw [Nat.cast_choose ℚ (by omega : k + 2 - 2 ≤ k + 2 + m), show k + 2 - 2 = k by omega,
      show k + 2 + m - k = m + 2 by omega]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    all_goals
      simp only [zero_add, Nat.factorial_succ, Nat.factorial_zero]; push_cast; field_simp; ring

/-- **[BDeSELS14, Lemma 17]**, p. 36: `(2p)!/(r!(2p − r + 2)!) ((2p − r + 1)(2p − r + 2) − (r − 1)r)
= 2 (2p)!/(r!(2p − r + 2)!) (2p + 1)(p − r + 1)`. -/
theorem factorial_two_mul_mul_sub_eq (p r : ℕ) :
    ((2 * p).factorial : ℚ) / (r.factorial * (2 * p - r + 2).factorial) *
        ((2 * (p : ℚ) - r + 1) * (2 * p - r + 2) - (r - 1) * r) =
      2 * ((2 * p).factorial : ℚ) / (r.factorial * (2 * p - r + 2).factorial) *
        (2 * p + 1) * ((p : ℚ) - r + 1) := by
  ring

/-- **[BDeSELS14, Lemma 17]**, p. 36: `2 (2p)!/(r!(2p − r + 2)!) (2p + 1)(p − r + 1) =
(2/r!)(2p + 1)(2p)⋯(2p + 3 − r)(p − r + 1)` for `1 ≤ r ≤ 2p`. -/
theorem factorial_two_mul_mul_eq_descFactorial {p r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ 2 * p) :
    2 * ((2 * p).factorial : ℚ) / (r.factorial * (2 * p - r + 2).factorial) *
        (2 * p + 1) * ((p : ℚ) - r + 1) =
      2 / (r.factorial : ℚ) * ((2 * p + 1).descFactorial (r - 1) : ℕ) * ((p : ℚ) - r + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, 2 * p = k + m := ⟨2 * p - k, by omega⟩
  have hp : 2 * (p : ℚ) = k + m := by exact_mod_cast hm
  have hA := Nat.factorial_mul_descFactorial (show k ≤ 2 * p + 1 by omega)
  rw [show 2 * p + 1 - k = m + 1 by omega, Nat.factorial_succ (2 * p)] at hA
  have hA' : ((2 * p + 1).descFactorial k : ℚ) =
      (2 * p + 1) * ((2 * p).factorial : ℕ) / ((m + 1).factorial : ℕ) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast ((mul_comm _ _).trans hA)
  rw [Nat.add_sub_cancel, hA', show 2 * p - (k + 1) + 2 = m + 1 by omega]
  field_simp

/-- **[BDeSELS14, Lemma 17]** with **[BDeSELS14, Corollary 2]**, p. 36: for
`μ = (1, …, 1, 0, …, 0)` with `r ≤ p` ones, the Weyl dimension product is
`C(2p, r) − C(2p, r − 2)` (with `C(2p, r − 2) = 0` for `r < 2`), the dimension of the space
`S_r^{2p−r}` of Corollary 2. -/
theorem spWeylDim_spHighestWeight_eq_choose_sub_choose {p r : ℕ} (hr : r ≤ p) :
    spWeylDim p (spHighestWeight p r) =
      ((2 * p).choose r : ℚ) - (if 2 ≤ r then ((2 * p).choose (r - 2) : ℚ) else 0) := by
  rw [spWeylDim_spHighestWeight_eq_factorial hr,
    choose_two_mul_sub_choose_eq_factorial_mul (by omega),
    factorial_two_mul_mul_sub_eq]

/-- **[BDeSELS14, Lemma 17]**, p. 35: for `μ = (1, …, 1, 0, …, 0)` with `1 ≤ r ≤ p` ones, the Weyl
dimension product is `(2/r!)(2p + 1)(2p)(2p − 1)⋯(2p + 3 − r)(p − r + 1)`, with `r − 1` factors
`(2p + 1)⋯(2p + 3 − r)`. (For `r = 0` the printed range is empty and the right side reads
`2(p + 1) ≠ 1`; `spWeylDim_spHighestWeight_eq_choose_sub_choose` covers all `r ≤ p`.) -/
theorem spWeylDim_spHighestWeight {p r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ p) :
    spWeylDim p (spHighestWeight p r) =
      2 / (r.factorial : ℚ) * ((2 * p + 1).descFactorial (r - 1) : ℕ) * ((p : ℚ) - r + 1) := by
  rw [spWeylDim_spHighestWeight_eq_factorial hr,
    factorial_two_mul_mul_eq_descFactorial h1 (by omega)]

end ClassicalAnalysis
