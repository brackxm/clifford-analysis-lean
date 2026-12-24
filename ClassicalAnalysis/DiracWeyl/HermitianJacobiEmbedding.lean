/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSpinorGelfandTsetlin

/-!
# The Jacobi form of the embedding factors for the branching `U(n) ↓ U(n − 1)`

[BDeSLS15]: the homogenized Jacobi polynomials
`Q^{α,β}_l(x, y) = ∑_{s=0}^l C(l + α, s) C(l + β, l − s) x^{l−s} y^s` in any commutative `ℝ`-algebra
(`jacQ`), with `x = −|z̲|²`, `y = |z_n|²` the paper's `|z|^{2l} P^{α,β}_l(t)`,
`t = (|z_n|² − |z̲|²)/|z|²`.

* `derivation_jacQ` — a derivation `D` acts by
  `D Q^{α,β}_{l+1} = (l + 1 + β) Dx Q^{α+1,β}_l + (l + 1 + α) Dy Q^{α,β+1}_l`, whence Proposition 1
  (i)–(iv);
* `jacQ_rec_beta`, `jacQ_rec_alpha` — Proposition 1 (v)–(vi);
* `jacobiP_rec_*` — Corollary 1 (i)–(iv), recurrences of the Jacobi polynomials `jacobiP`;
* `hjq_mul_zcLast_pow`, `hjq_mul_zLast_pow` — `Q^{N,j}_ℓ z_nᶜ^j` and `Q^{N,j}_ℓ z_n^j` are the
  embedding factors `F^n_{c+ℓ,d+ℓ+j,c,d}`, `F^n_{c+ℓ+j,d+ℓ,c,d}` of [BDeSL15] up to factorials,
  `N = c + d + n − 2`;
* `sEven`, `sOdd` — the operators `S_{2ℓ,j,i}`, `S_{2ℓ+1,j,i}` of (4)–(5);
* `jbX`, `jbXd`, `jbXu`, `jbXdu` — the embedding factors of Theorem 3 (i)–(iv), and
  `jbX_apply` and its siblings: on `M^{n−1,s}_{c,d}` each is a nonzero multiple of [BDeSL15]'s
  `brX`, `brXd`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct Finset

namespace ClassicalAnalysis

/-! ## The homogenized Jacobi polynomials -/

/-- `(r + 1) C(x, r + 1) = x C(x − 1, r)`: `ringChoose_succ_succ_mul` at `x − 1`. -/
private theorem succ_mul_ringChoose_succ_eq (x : ℝ) (r : ℕ) :
    ((r : ℝ) + 1) * Ring.choose x (r + 1) = x * Ring.choose (x - 1) r := by
  simpa using ringChoose_succ_succ_mul (x - 1) r

/-- `(x − j) C(x, j) = x C(x − 1, j)`. -/
private theorem sub_mul_ringChoose_eq (x : ℝ) (j : ℕ) :
    (x - j) * Ring.choose x j = x * Ring.choose (x - 1) j := by
  have h1 := ringChoose_mul_factorial x j
  have h2 := ringChoose_mul_factorial (x - 1) j
  have h3 : (descPochhammer ℝ (j + 1)).eval x = (descPochhammer ℝ j).eval x * (x - j) :=
    descPochhammer_succ_eval j x
  have h4 : (descPochhammer ℝ (j + 1)).eval x = x * (descPochhammer ℝ j).eval (x - 1) := by
    rw [descPochhammer_succ_left]; simp
  have hf : (j.factorial : ℝ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hf
  linear_combination (x - j) * h1 - x * h2 - h3 + h4

section JacQ

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- **The homogenized Jacobi polynomial** `Q^{α,β}_l(x, y) = ∑_{s=0}^l C(l + α, s) C(l + β, l − s)
x^{l−s} y^s`; `P^{α,β}_l(t) = Q^{α,β}_l((t − 1)/2, (t + 1)/2)`. -/
def jacQ (l : ℕ) (α β : ℝ) (x y : R) : R :=
  ∑ q ∈ antidiagonal l, (Ring.choose (l + α) q.1 * Ring.choose (l + β) q.2) • (y ^ q.1 * x ^ q.2)

theorem jacQ_zero (α β : ℝ) (x y : R) : jacQ 0 α β x y = 1 := by
  simp [jacQ]

/-- **A derivation of `Q^{α,β}_{l+1}`**: `D Q^{α,β}_{l+1} = (l + 1 + β) Dx Q^{α+1,β}_l +
(l + 1 + α) Dy Q^{α,β+1}_l`. -/
theorem derivation_jacQ (D : Derivation ℝ R R) (l : ℕ) (α β : ℝ) (x y : R) :
    D (jacQ (l + 1) α β x y) = ((l : ℝ) + 1 + β) • (D x * jacQ l (α + 1) β x y) +
      ((l : ℝ) + 1 + α) • (D y * jacQ l α (β + 1) x y) := by
  set cα : ℕ → ℝ := fun i => Ring.choose (((l + 1 : ℕ) : ℝ) + α) i
  set cβ : ℕ → ℝ := fun i => Ring.choose (((l + 1 : ℕ) : ℝ) + β) i
  have hD : ∀ q ∈ antidiagonal (l + 1), D ((cα q.1 * cβ q.2) • (y ^ q.1 * x ^ q.2)) =
      algebraMap ℝ R (cα q.1 * cβ q.2 * q.1) * (y ^ (q.1 - 1) * x ^ q.2 * D y) +
        algebraMap ℝ R (cα q.1 * cβ q.2 * q.2) * (y ^ q.1 * x ^ (q.2 - 1) * D x) := by
    intro q _
    rw [D.map_smul, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, Algebra.smul_def, map_mul, eq_natCast, map_natCast]
    ring
  unfold jacQ
  rw [map_sum, sum_congr rfl hD, sum_add_distrib, add_comm]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_succ']
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_add, mul_sum, smul_sum]
    refine sum_congr rfl fun q _ => ?_
    have h' := succ_mul_ringChoose_succ_eq ((l : ℝ) + 1 + β) q.2
    have e1 : cα q.1 = Ring.choose ((l : ℝ) + (α + 1)) q.1 := by
      simp only [cα]; congr 1; push_cast; ring
    have e2 : ((q.2 + 1 : ℕ) : ℝ) * cβ (q.2 + 1) = ((l : ℝ) + 1 + β) * Ring.choose ((l : ℝ) + β) q.2 := by
      simp only [cβ]; push_cast
      rw [show (l : ℝ) + 1 + β = ((l : ℝ) + 1 + β) by rfl] at h'
      rw [show (l : ℝ) + β = (l : ℝ) + 1 + β - 1 by ring, ← h']
    rw [Nat.add_sub_cancel, Algebra.smul_def, Algebra.smul_def,
      show cα q.1 * cβ (q.2 + 1) * ((q.2 + 1 : ℕ) : ℝ) = ((l : ℝ) + 1 + β) *
        (Ring.choose ((l : ℝ) + (α + 1)) q.1 * Ring.choose ((l : ℝ) + β) q.2) by
          rw [← e1, mul_assoc, mul_comm (cβ _), e2]; ring]
    simp only [map_mul]; ring
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, zero_add, mul_sum, smul_sum]
    refine sum_congr rfl fun q _ => ?_
    have h' := succ_mul_ringChoose_succ_eq ((l : ℝ) + 1 + α) q.1
    have e1 : cβ q.2 = Ring.choose ((l : ℝ) + (β + 1)) q.2 := by
      simp only [cβ]; congr 1; push_cast; ring
    have e2 : ((q.1 + 1 : ℕ) : ℝ) * cα (q.1 + 1) = ((l : ℝ) + 1 + α) * Ring.choose ((l : ℝ) + α) q.1 := by
      simp only [cα]; push_cast
      rw [show (l : ℝ) + α = (l : ℝ) + 1 + α - 1 by ring, ← h']
    rw [Nat.add_sub_cancel, Algebra.smul_def, Algebra.smul_def,
      show cα (q.1 + 1) * cβ q.2 * ((q.1 + 1 : ℕ) : ℝ) = ((l : ℝ) + 1 + α) *
        (Ring.choose ((l : ℝ) + α) q.1 * Ring.choose ((l : ℝ) + (β + 1)) q.2) by
          rw [← e1, mul_comm (cα _), mul_assoc, mul_comm (cα _), e2]; ring]
    simp only [map_mul]; ring

/-- `Q^{α,β}_l(x, y) = Q^{β,α}_l(y, x)`. -/
private theorem jacQ_swap (l : ℕ) (α β : ℝ) (x y : R) : jacQ l α β x y = jacQ l β α y x := by
  unfold jacQ
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun q _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [mul_comm (Ring.choose _ _), mul_comm (y ^ _)]

/-- **[BDeSLS15, Proposition 1 (v)]**, with `l + 1` for `l`:
`β Q^{α,β}_{l+1} + (l + 1 + α) y Q^{α,β+1}_l = (l + 1 + β) Q^{α,β−1}_{l+1}`. -/
theorem jacQ_rec_beta (l : ℕ) (α β : ℝ) (x y : R) :
    β • jacQ (l + 1) α β x y + ((l : ℝ) + 1 + α) • (y * jacQ l α (β + 1) x y) =
      ((l : ℝ) + 1 + β) • jacQ (l + 1) α (β - 1) x y := by
  unfold jacQ
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
  simp only [smul_add, smul_sum, mul_sum]
  rw [add_assoc, ← sum_add_distrib]
  congr 1
  · simp only [smul_smul, Ring.choose_zero_right, one_mul]
    congr 1
    have h := sub_mul_ringChoose_eq ((l : ℝ) + 1 + β) (l + 1)
    push_cast at h ⊢
    rw [show (l : ℝ) + 1 + β - 1 = (l : ℝ) + 1 + (β - 1) by ring] at h
    linear_combination h
  · refine sum_congr rfl fun q hq => ?_
    rw [mem_antidiagonal] at hq
    have h1 := succ_mul_ringChoose_succ_eq ((l : ℝ) + 1 + α) q.1
    have h2 := sub_mul_ringChoose_eq ((l : ℝ) + 1 + β) q.2
    have hq' : ((q.2 : ℕ) : ℝ) = (l : ℝ) - q.1 := by rw [← hq]; push_cast; ring
    simp only [smul_smul, ← mul_assoc, mul_smul_comm, pow_succ]
    rw [mul_comm y (y ^ q.1), ← add_smul]
    congr 1
    push_cast
    rw [show (l : ℝ) + 1 + α - 1 = (l : ℝ) + α by ring] at h1
    rw [show (l : ℝ) + 1 + β - 1 = (l : ℝ) + 1 + (β - 1) by ring, hq'] at h2
    rw [show (l : ℝ) + (β + 1) = (l : ℝ) + 1 + β by ring,
      show (l : ℝ) + 1 + (β - 1) = (l : ℝ) + β by ring] at *
    linear_combination Ring.choose ((l : ℝ) + 1 + β) q.2 * h1.symm +
      Ring.choose ((l : ℝ) + 1 + α) (q.1 + 1) * h2

/-- **[BDeSLS15, Proposition 1 (vi)]**, with `l + 1` for `l`:
`α Q^{α,β}_{l+1} + (l + 1 + β) x Q^{α+1,β}_l = (l + 1 + α) Q^{α−1,β}_{l+1}`. -/
theorem jacQ_rec_alpha (l : ℕ) (α β : ℝ) (x y : R) :
    α • jacQ (l + 1) α β x y + ((l : ℝ) + 1 + β) • (x * jacQ l (α + 1) β x y) =
      ((l : ℝ) + 1 + α) • jacQ (l + 1) (α - 1) β x y := by
  simpa only [jacQ_swap (x := x)] using jacQ_rec_beta l β α y x

end JacQ

/-! ## Recurrences of the Jacobi polynomials -/

/-- `P^{α,β}_l(t) = Q^{α,β}_l((t − 1)/2, (t + 1)/2)`. -/
private theorem jacobiP_eval_eq_jacQ (l : ℕ) (α β t : ℝ) :
    (jacobiP l α β).eval t = jacQ l α β ((t - 1) / 2) ((t + 1) / 2) := by
  rw [jacobiP_eval, jacQ]
  refine sum_congr rfl fun q _ => ?_
  rw [smul_eq_mul]; ring

/-- `(1 + t)/2 P^{α,β}_l = −(β − 1)/(l + 1 + α) P^{α,β−1}_{l+1} + (l + β)/(l + 1 + α) P^{α,β−2}_{l+1}`. -/
theorem jacobiP_rec_three (l : ℕ) {α : ℝ} (β t : ℝ) (hα : (l : ℝ) + 1 + α ≠ 0) :
    (1 + t) / 2 * (jacobiP l α β).eval t =
      -(β - 1) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 1)).eval t +
        ((l : ℝ) + β) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 2)).eval t := by
  have h := jacQ_rec_beta l α (β - 1) ((t - 1) / 2) ((t + 1) / 2)
  rw [sub_add_cancel, show β - 1 - 1 = β - 2 by ring, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  simp only [jacobiP_eval_eq_jacQ]
  field_simp
  linear_combination 2 * h

/-- `(1 − t)/2 P^{α,β}_l = −(l + α)/(l + 1 + β) P^{α−2,β}_{l+1} + (α − 1)/(l + 1 + β) P^{α−1,β}_{l+1}`. -/
theorem jacobiP_rec_four (l : ℕ) (α : ℝ) {β : ℝ} (t : ℝ) (hβ : (l : ℝ) + 1 + β ≠ 0) :
    (1 - t) / 2 * (jacobiP l α β).eval t =
      -((l : ℝ) + α) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 2) β).eval t +
        (α - 1) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 1) β).eval t := by
  have h := jacQ_rec_alpha l (α - 1) β ((t - 1) / 2) ((t + 1) / 2)
  rw [sub_add_cancel, show α - 1 - 1 = α - 2 by ring, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
  simp only [jacobiP_eval_eq_jacQ]
  field_simp
  linear_combination -2 * h

/-- `P^{α,β}_l = −(l + α)/(l + 1 + β) P^{α−2,β}_{l+1} + (α − 1)/(l + 1 + β) P^{α−1,β}_{l+1}
− (β − 1)/(l + 1 + α) P^{α,β−1}_{l+1} + (l + β)/(l + 1 + α) P^{α,β−2}_{l+1}`. -/
theorem jacobiP_rec_one (l : ℕ) {α β : ℝ} (t : ℝ) (hα : (l : ℝ) + 1 + α ≠ 0)
    (hβ : (l : ℝ) + 1 + β ≠ 0) :
    (jacobiP l α β).eval t =
      -((l : ℝ) + α) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 2) β).eval t +
        (α - 1) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 1) β).eval t -
        (β - 1) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 1)).eval t +
        ((l : ℝ) + β) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 2)).eval t := by
  linear_combination jacobiP_rec_three l β t hα + jacobiP_rec_four l α t hβ

/-- `t P^{α,β}_l = (l + α)/(l + 1 + β) P^{α−2,β}_{l+1} − (α − 1)/(l + 1 + β) P^{α−1,β}_{l+1}
− (β − 1)/(l + 1 + α) P^{α,β−1}_{l+1} + (l + β)/(l + 1 + α) P^{α,β−2}_{l+1}`. -/
theorem jacobiP_rec_two (l : ℕ) {α β : ℝ} (t : ℝ) (hα : (l : ℝ) + 1 + α ≠ 0)
    (hβ : (l : ℝ) + 1 + β ≠ 0) :
    t * (jacobiP l α β).eval t =
      ((l : ℝ) + α) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 2) β).eval t -
        (α - 1) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 1) β).eval t -
        (β - 1) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 1)).eval t +
        ((l : ℝ) + β) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 2)).eval t := by
  linear_combination jacobiP_rec_three l β t hα - jacobiP_rec_four l α t hβ

/-! ## `Q^{α,β}_ℓ` in the variables `z̲`, `z_n` and the embedding factors -/

/-- **`Q^{α,β}_ℓ(z, z†) = |z|^{2ℓ} P^{α,β}_ℓ(t)`**, `t = (|z_n|² − |z̲|²)/|z|²`: `jacQ` at
`x = −|z̲|²`, `y = |z_n|²`, `n = m + 1`. -/
def hjq (m l : ℕ) (α β : ℝ) : HZPoly (m + 1) :=
  jacQ l α β (-zlNormSq m) (X (zLastVar m) * X (zcLastVar m))

/-- The terms of `Q^{N,j}_ℓ` with natural parameters, by the power `i` of `|z̲|²`. -/
theorem hjq_eq_sum (m l N j : ℕ) :
    hjq m l N j = ∑ i ∈ range (l + 1), C ((-1) ^ i * (((l + N).choose (l - i) * (l + j).choose i : ℕ) : ℂ)) *
      (zlNormSq m ^ i * (X (zLastVar m) * X (zcLastVar m)) ^ (l - i)) := by
  rw [hjq, jacQ, ← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun i _ => ?_
  simp only [Prod.swap_prod_mk]
  rw [← Nat.cast_add, ← Nat.cast_add, Ring.choose_natCast, Ring.choose_natCast,
    ← algebraMap_smul ℂ, Algebra.smul_def, MvPolynomial.algebraMap_eq, neg_pow]
  simp only [Complex.coe_algebraMap, Complex.ofReal_natCast, map_mul, map_pow,
    map_neg, map_one, Nat.cast_mul]
  ring

open Nat in
/-- **`Q^{N,j}_ℓ z_nᶜ^j` is `F^n_{c+ℓ,d+ℓ+j,c,d}` up to factorials**, `N = c + d + n − 2`:
`(c + ℓ)! (d + ℓ + j)! N! Q^{N,j}_ℓ z_nᶜ^j = (ℓ + N)! (ℓ + j)! c! d! F^n_{c+ℓ,d+ℓ+j,c,d}`. -/
theorem hjq_mul_zcLast_pow (m c d l j : ℕ) :
    (((c + l)! * (d + (l + j))! * (c + d + m - 1)! : ℕ) : ℂ) •
        (hjq m l (c + d + m - 1 : ℕ) j * X (zcLastVar m) ^ j) =
      (((l + (c + d + m - 1))! * (l + j)! * c ! * d ! : ℕ) : ℂ) • embF m c d l (l + j) := by
  rw [hjq_eq_sum, embF, sum_mul, smul_sum, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hil : i ≤ l := by simp at hi; omega
  rw [efMon_of_le hil (by omega), show l + j - i = (l - i) + j by omega, pow_add, mul_pow,
    smul_eq_C_mul, smul_eq_C_mul]
  have hc : (C (efCoef m c d l (l + j) i) : HZPoly (m + 1)) = C ((-1) ^ i * (((c + l)! * (d + (l + j))! *
      (c + d + m - 1)! : ℕ) : ℂ) / ((c ! * d ! * i ! * (l - i)! * (l + j - i)! *
        (c + d + m - 1 + i)! : ℕ) : ℂ)) := rfl
  rw [hc]
  have key : ((((c + l)! * (d + (l + j))! * (c + d + m - 1)! : ℕ) : ℂ)) *
      ((-1) ^ i * (((l + (c + d + m - 1)).choose (l - i) * (l + j).choose i : ℕ) : ℂ)) =
      (((l + (c + d + m - 1))! * (l + j)! * c ! * d ! : ℕ) : ℂ) * ((-1) ^ i *
        (((c + l)! * (d + (l + j))! * (c + d + m - 1)! : ℕ) : ℂ) /
          ((c ! * d ! * i ! * (l - i)! * (l + j - i)! * (c + d + m - 1 + i)! : ℕ) : ℂ)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := l + (c + d + m - 1)) (k := l - i)
      (by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := l + j) (k := i) (by omega)
    rw [show l + (c + d + m - 1) - (l - i) = c + d + m - 1 + i by omega] at h1
    have hpos : ((c ! * d ! * i ! * (l - i)! * (l + j - i)! * (c + d + m - 1 + i)! : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity)
    rw [mul_div_assoc', eq_div_iff hpos]
    rw [← h1, ← h2]
    push_cast
    ring
  have k2 := congrArg (C : ℂ → HZPoly (m + 1)) key
  simp only [map_mul] at k2 ⊢
  linear_combination (zlNormSq m ^ i * X (zLastVar m) ^ (l - i) * X (zcLastVar m) ^ (l - i) *
    X (zcLastVar m) ^ j) * k2

open Nat in
/-- **`Q^{N,j}_ℓ z_n^j` is `F^n_{c+ℓ+j,d+ℓ,c,d}` up to factorials**, `N = c + d + n − 2`:
`(c + ℓ + j)! (d + ℓ)! N! Q^{N,j}_ℓ z_n^j = (ℓ + N)! (ℓ + j)! c! d! F^n_{c+ℓ+j,d+ℓ,c,d}`. -/
theorem hjq_mul_zLast_pow (m c d l j : ℕ) :
    (((c + (l + j))! * (d + l)! * (c + d + m - 1)! : ℕ) : ℂ) •
        (hjq m l (c + d + m - 1 : ℕ) j * X (zLastVar m) ^ j) =
      (((l + (c + d + m - 1))! * (l + j)! * c ! * d ! : ℕ) : ℂ) • embF m c d (l + j) l := by
  rw [hjq_eq_sum, embF, ← Finset.sum_subset (range_subset_range.2 (by omega : l + 1 ≤ l + j + 1))
    (fun i _ hi => by rw [efMon_eq_zero_of_not (by simp at hi; omega), mul_zero]),
    sum_mul, smul_sum, smul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hil : i ≤ l := by simp at hi; omega
  rw [efMon_of_le (by omega) hil, show l + j - i = (l - i) + j by omega, pow_add, mul_pow,
    smul_eq_C_mul, smul_eq_C_mul]
  have hc : (C (efCoef m c d (l + j) l i) : HZPoly (m + 1)) = C ((-1) ^ i * (((c + (l + j))! * (d + l)! *
      (c + d + m - 1)! : ℕ) : ℂ) / ((c ! * d ! * i ! * (l + j - i)! * (l - i)! *
        (c + d + m - 1 + i)! : ℕ) : ℂ)) := rfl
  rw [hc]
  have key : ((((c + (l + j))! * (d + l)! * (c + d + m - 1)! : ℕ) : ℂ)) *
      ((-1) ^ i * (((l + (c + d + m - 1)).choose (l - i) * (l + j).choose i : ℕ) : ℂ)) =
      (((l + (c + d + m - 1))! * (l + j)! * c ! * d ! : ℕ) : ℂ) * ((-1) ^ i *
        (((c + (l + j))! * (d + l)! * (c + d + m - 1)! : ℕ) : ℂ) /
          ((c ! * d ! * i ! * (l + j - i)! * (l - i)! * (c + d + m - 1 + i)! : ℕ) : ℂ)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (n := l + (c + d + m - 1)) (k := l - i)
      (by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial (n := l + j) (k := i) (by omega)
    rw [show l + (c + d + m - 1) - (l - i) = c + d + m - 1 + i by omega] at h1
    have hpos : ((c ! * d ! * i ! * (l + j - i)! * (l - i)! * (c + d + m - 1 + i)! : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity)
    rw [mul_div_assoc', eq_div_iff hpos]
    rw [← h1, ← h2]
    push_cast
    ring
  have k2 := congrArg (C : ℂ → HZPoly (m + 1)) key
  simp only [map_mul] at k2 ⊢
  linear_combination (zlNormSq m ^ i * X (zLastVar m) ^ (l - i) * X (zcLastVar m) ^ (l - i) *
    X (zLastVar m) ^ j) * k2

open Nat in
/-- `F^n_{c+ℓ,d+ℓ+j,c,d} = (c + ℓ)! (d + ℓ + j)! N!/((ℓ + N)! (ℓ + j)! c! d!) Q^{N,j}_ℓ z_nᶜ^j`. -/
theorem embFactor_eq_hjq_zc (m c d l j : ℕ) :
    embFactor m (c + l) (d + (l + j)) c d =
      ((((c + l)! * (d + (l + j))! * (c + d + m - 1)! : ℕ) : ℂ) /
        (((l + (c + d + m - 1))! * (l + j)! * c ! * d ! : ℕ) : ℂ)) •
        (hjq m l (c + d + m - 1 : ℕ) j * X (zcLastVar m) ^ j) := by
  rw [embFactor_add, div_eq_mul_inv, mul_comm, mul_smul, hjq_mul_zcLast_pow, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by positivity)), one_smul]

open Nat in
/-- `F^n_{c+ℓ+j,d+ℓ,c,d} = (c + ℓ + j)! (d + ℓ)! N!/((ℓ + N)! (ℓ + j)! c! d!) Q^{N,j}_ℓ z_n^j`. -/
theorem embFactor_eq_hjq_z (m c d l j : ℕ) :
    embFactor m (c + (l + j)) (d + l) c d =
      ((((c + (l + j))! * (d + l)! * (c + d + m - 1)! : ℕ) : ℂ) /
        (((l + (c + d + m - 1))! * (l + j)! * c ! * d ! : ℕ) : ℂ)) •
        (hjq m l (c + d + m - 1 : ℕ) j * X (zLastVar m) ^ j) := by
  rw [embFactor_add, div_eq_mul_inv, mul_comm, mul_smul, hjq_mul_zLast_pow, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by positivity)), one_smul]


open Nat in
private theorem embFactor_zc (k c d l j : ℕ) :
    embFactor (k + 1) (c + l) (d + (l + j)) c d =
      ((((c + l)! * (d + (l + j))! * (c + d + k)! : ℕ) : ℂ) /
        (((l + (c + d + k))! * (l + j)! * c ! * d ! : ℕ) : ℂ)) •
        (hjq (k + 1) l (c + d + k : ℕ) j * X (zcLastVar (k + 1)) ^ j) := by
  simpa [show c + d + (k + 1) - 1 = c + d + k by omega] using embFactor_eq_hjq_zc (k + 1) c d l j

open Nat in
private theorem embFactor_z (k c d l j : ℕ) :
    embFactor (k + 1) (c + (l + j)) (d + l) c d =
      ((((c + (l + j))! * (d + l)! * (c + d + k)! : ℕ) : ℂ) /
        (((l + (c + d + k))! * (l + j)! * c ! * d ! : ℕ) : ℂ)) •
        (hjq (k + 1) l (c + d + k : ℕ) j * X (zLastVar (k + 1)) ^ j) := by
  simpa [show c + d + (k + 1) - 1 = c + d + k by omega] using embFactor_eq_hjq_z (k + 1) c d l j

/-- `pderiv` of `Q^{α,β}_{l+1}` through `derivation_jacQ`. -/
private theorem pderiv_hjq (m l : ℕ) (α β : ℝ) (v : Fin (m + 1 + (m + 1))) :
    pderiv v (hjq m (l + 1) α β) =
      ((((l : ℝ) + 1 + β : ℝ) : ℂ)) • (pderiv v (-zlNormSq m) * hjq m l (α + 1) β) +
        ((((l : ℝ) + 1 + α : ℝ) : ℂ)) •
          (pderiv v (X (zLastVar m) * X (zcLastVar m)) * hjq m l α (β + 1)) := by
  have h := derivation_jacQ ((pderiv v).restrictScalars ℝ) l α β (-zlNormSq m)
    (X (zLastVar m) * X (zcLastVar m))
  simp only [Derivation.coe_restrictScalars] at h
  rw [hjq, h, ← algebraMap_smul ℂ ((l : ℝ) + 1 + β), ← algebraMap_smul ℂ ((l : ℝ) + 1 + α)]
  rfl

/-- **[BDeSLS15, Proposition 1 (i)]**, for `zⱼ`, `j < n`, `l + 1` for `l`:
`∂_{zⱼ} Q^{α,β}_{l+1} = −(l + 1 + β) zⱼᶜ Q^{α+1,β}_l`. -/
theorem pderiv_zlVar_hjq (m l : ℕ) (α β : ℝ) (j : Fin m) :
    pderiv (zlVar m j) (hjq m (l + 1) α β) =
      (-(((l : ℝ) + 1 + β : ℝ) : ℂ)) • (X (zlcVar m j) * hjq m l (α + 1) β) := by
  rw [pderiv_hjq, map_neg, pderiv_zlVar_zlNormSq, Derivation.leibniz, pderiv_zlVar_zLast,
    pderiv_zlVar_zcLast]
  simp only [zero_mul, add_zero, smul_zero, neg_mul, smul_neg, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast, neg_smul]

/-- **[BDeSLS15, Proposition 1 (ii)]**: `∂_{zⱼᶜ} Q^{α,β}_{l+1} = −(l + 1 + β) zⱼ Q^{α+1,β}_l`. -/
theorem pderiv_zlcVar_hjq (m l : ℕ) (α β : ℝ) (j : Fin m) :
    pderiv (zlcVar m j) (hjq m (l + 1) α β) =
      (-(((l : ℝ) + 1 + β : ℝ) : ℂ)) • (X (zlVar m j) * hjq m l (α + 1) β) := by
  rw [pderiv_hjq, map_neg, pderiv_zlcVar_zlNormSq, Derivation.leibniz, pderiv_zlcVar_zLast,
    pderiv_zlcVar_zcLast]
  simp only [zero_mul, add_zero, smul_zero, neg_mul, smul_neg, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_natCast, neg_smul]

/-- **[BDeSLS15, Proposition 1 (iii)]**: `∂_{z_n} Q^{α,β}_{l+1} = (l + 1 + α) z_nᶜ Q^{α,β+1}_l`. -/
theorem pderiv_zLast_hjq (m l : ℕ) (α β : ℝ) :
    pderiv (zLastVar m) (hjq m (l + 1) α β) =
      ((((l : ℝ) + 1 + α : ℝ) : ℂ)) • (X (zcLastVar m) * hjq m l α (β + 1)) := by
  rw [pderiv_hjq, map_neg, pderiv_zLast_zlNormSq, Derivation.leibniz, pderiv_X_self,
    pderiv_zLast_zcLast]
  simp

/-- **[BDeSLS15, Proposition 1 (iv)]**: `∂_{z_nᶜ} Q^{α,β}_{l+1} = (l + 1 + α) z_n Q^{α,β+1}_l`. -/
theorem pderiv_zcLast_hjq (m l : ℕ) (α β : ℝ) :
    pderiv (zcLastVar m) (hjq m (l + 1) α β) =
      ((((l : ℝ) + 1 + α : ℝ) : ℂ)) • (X (zLastVar m) * hjq m l α (β + 1)) := by
  rw [pderiv_hjq, map_neg, pderiv_zcLast_zlNormSq, Derivation.leibniz, pderiv_X_self,
    pderiv_zcLast_zLast]
  simp

/-- `Q^{α,β}_{ℓ−1}`, `0` for `ℓ = 0`. -/
def hjqPred (m : ℕ) : ℕ → ℝ → ℝ → HZPoly (m + 1)
  | 0, _, _ => 0
  | l + 1, α, β => hjq m l α β

/-! ## The operators `S_{2ℓ,j,i}`, `S_{2ℓ+1,j,i}` and the embedding factors of Theorem 3 -/

section Operators

variable {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1)))

local notation "T𝔊" => DiracWeylSystem.restrictLast (hPolyDW 𝔊)

/-- `𝔣_n z_n − 𝔣_n† z_nᶜ`, `n = k + 2`. -/
def fzOp : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  (hPolyDW 𝔊).witt (Fin.last (k + 1)) * hzMulOp A (X (zLastVar (k + 1))) -
    (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) * hzMulOp A (X (zcLastVar (k + 1)))

/-- `z̲ − z̲†`. -/
def xlOp : Module.End ℂ (HPoly A (k + 1 + 1)) := (T𝔊).hz - (T𝔊).hzDagger

/-- **`S_{2ℓ,j,i}`** of (4), `n = k + 2`: `Q^{i+n−2,j}_ℓ − (𝔣_n z_n − 𝔣_n† z_nᶜ)(z̲ − z̲†)
Q^{i+n−1,j+1}_{ℓ−1}`, the paper's `|z|^{2ℓ−2}(|z|² P^{i+n−2,j}_ℓ(t) − (𝔣_n z_n − 𝔣_n† z̄_n)(z̲ − z̲†)
P^{i+n−1,j+1}_{ℓ−1}(t))`. -/
def sEven (l j i : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  hzMulOp A (hjq (k + 1) l (i + k : ℕ) j) -
    fzOp 𝔊 * xlOp 𝔊 * hzMulOp A (hjqPred (k + 1) l (i + k + 1 : ℕ) (j + 1 : ℕ))

/-- **`S_{2ℓ+1,j,i}`** of (5), `n = k + 2`: `(ℓ + j + 1)(z̲ − z̲†) Q^{i+n−1,j}_ℓ −
(ℓ + i + n − 1)(𝔣_n z_n − 𝔣_n† z_nᶜ) Q^{i+n−2,j+1}_ℓ`. -/
def sOdd (l j i : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  ((l : ℂ) + j + 1) • (xlOp 𝔊 * hzMulOp A (hjq (k + 1) l (i + k + 1 : ℕ) j)) -
    ((l : ℂ) + i + k + 1) • (fzOp 𝔊 * hzMulOp A (hjq (k + 1) l (i + k : ℕ) (j + 1 : ℕ)))

/-- `S_{2ℓ−1,j,i}`, `0` for `ℓ = 0`. -/
def sOddPred : ℕ → ℕ → ℕ → Module.End ℂ (HPoly A (k + 1 + 1))
  | 0, _, _ => 0
  | l + 1, j, i => sOdd 𝔊 l j i

/-- **The embedding factor of Theorem 3 (i)**, `a = c + ℓ`, `b = d + ℓ + j`, `n = k + 2`:
`X^{r,r}_{a,b;c,d} = (ℓ + n + c + d − 1)(c + r) S_{2ℓ,j,c+d} z_nᶜ^j +
S_{2ℓ−1,j,c+d+1} z_nᶜ^j ((d + n − 1 − r) z̲ + (c + r) z̲†)`. -/
def jbX (r c d l j : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  (((l : ℂ) + (k + 2) + c + d - 1) * ((c : ℂ) + r)) •
      (sEven 𝔊 l j (c + d) * hzMulOp A (X (zcLastVar (k + 1)) ^ j)) +
    sOddPred 𝔊 l j (c + d + 1) * hzMulOp A (X (zcLastVar (k + 1)) ^ j) *
      (((d : ℂ) + (k + 2) - 1 - r) • (T𝔊).hz + ((c : ℂ) + r) • (T𝔊).hzDagger)

/-- **The embedding factor of Theorem 3 (ii)**, `a = c + ℓ`, `b = d + ℓ + j`, `j ≥ 1`:
`X^{r,r−1}_{a,b;c,d} = (ℓ + j) S_{2ℓ,j−1,c+d+1} z_nᶜ^{j−1} ((d + n − r) z̲ + (c + r − 1) z̲†) −
(d + n − r) S_{2ℓ+1,j−1,c+d} z_nᶜ^{j−1}`. -/
def jbXd (r c d l j : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  ((l : ℂ) + j) • (sEven 𝔊 l (j - 1) (c + d + 1) * hzMulOp A (X (zcLastVar (k + 1)) ^ (j - 1)) *
      (((d : ℂ) + (k + 2) - r) • (T𝔊).hz + ((c : ℂ) + r - 1) • (T𝔊).hzDagger)) -
    ((d : ℂ) + (k + 2) - r) • (sOdd 𝔊 l (j - 1) (c + d) * hzMulOp A (X (zcLastVar (k + 1)) ^ (j - 1)))

/-- **The embedding factor of Theorem 3 (iii)**, `a = c + ℓ + j`, `b = d + ℓ`, `j ≥ 1`:
`X^{r,r}_{a,b;c,d} = (ℓ + j) S_{2ℓ,j−1,c+d+1} z_n^{j−1} 𝔣_n† ((d + n − 1 − r) z̲ + (c + r) z̲†) −
(c + r) S_{2ℓ+1,j−1,c+d} z_n^{j−1} 𝔣_n†`. -/
def jbXu (r c d l j : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  ((l : ℂ) + j) • (sEven 𝔊 l (j - 1) (c + d + 1) * hzMulOp A (X (zLastVar (k + 1)) ^ (j - 1)) *
      (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) *
      (((d : ℂ) + (k + 2) - 1 - r) • (T𝔊).hz + ((c : ℂ) + r) • (T𝔊).hzDagger)) -
    ((c : ℂ) + r) • (sOdd 𝔊 l (j - 1) (c + d) * hzMulOp A (X (zLastVar (k + 1)) ^ (j - 1)) *
      (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)))

/-- **The embedding factor of Theorem 3 (iv)**, `a = c + ℓ + j`, `b = d + ℓ`:
`X^{r,r−1}_{a,b;c,d} = (ℓ + n + c + d − 1)(d + n − r) S_{2ℓ,j,c+d} z_n^j 𝔣_n† +
S_{2ℓ−1,j,c+d+1} z_n^j 𝔣_n† ((d + n − r) z̲ + (c + r − 1) z̲†)`. -/
def jbXdu (r c d l j : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  (((l : ℂ) + (k + 2) + c + d - 1) * ((d : ℂ) + (k + 2) - r)) •
      (sEven 𝔊 l j (c + d) * hzMulOp A (X (zLastVar (k + 1)) ^ j) *
        (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) +
    sOddPred 𝔊 l j (c + d + 1) * hzMulOp A (X (zLastVar (k + 1)) ^ j) *
      (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) *
      (((d : ℂ) + (k + 2) - r) • (T𝔊).hz + ((c : ℂ) + r - 1) • (T𝔊).hzDagger)

section Action

variable {𝔊}

local notation "W𝔊" => hPolyDW 𝔊
local notation "L" => Fin.last (k + 1)

theorem restrictLast_hz_wittDagger_last_apply (x : HPoly A (k + 1 + 1)) :
    (T𝔊).hz ((W𝔊).wittDagger L x) = -(W𝔊).wittDagger L ((T𝔊).hz x) := by
  rw [DiracWeylSystem.wittDagger_last_restrictLast_hz_apply, neg_neg]

theorem restrictLast_hzDagger_wittDagger_last_apply (x : HPoly A (k + 1 + 1)) :
    (T𝔊).hzDagger ((W𝔊).wittDagger L x) = -(W𝔊).wittDagger L ((T𝔊).hzDagger x) := by
  rw [DiracWeylSystem.wittDagger_last_restrictLast_hzDagger_apply, neg_neg]

private theorem xzc_mul (P : HZPoly (k + 1 + 1)) (j : ℕ) :
    X (zcLastVar (k + 1)) * (P * X (zcLastVar (k + 1)) ^ j) = P * X (zcLastVar (k + 1)) ^ (j + 1) := by
  ring

private theorem xz_mul (P : HZPoly (k + 1 + 1)) (j : ℕ) :
    X (zLastVar (k + 1)) * (P * X (zLastVar (k + 1)) ^ j) = P * X (zLastVar (k + 1)) ^ (j + 1) := by
  ring

set_option maxRecDepth 8000 in
open Nat in
/-- **[BDeSLS15, Theorem 3 (i)]**: on `M^{n−1,r}_{c,d}`, `X^{r,r}_{c+ℓ,d+ℓ+j;c,d}` is
`(ℓ + N)! (ℓ + j)! c! d!/((c + ℓ)! (d + ℓ + j)! N!) (ℓ + N + 1)(c + r)` times [BDeSL15]'s
`X^{n,r,r}_{c+ℓ,d+ℓ+j,c,d}`, `N = c + d + n − 2`. -/
theorem jbX_apply {r c d l j : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d r)
    (hcr : (c : ℂ) + r ≠ 0) :
    jbX 𝔊 r c d l j M = ((((l + (c + d + k))! * (l + j)! * c ! * d ! : ℕ) : ℂ) /
        (((c + l)! * (d + (l + j))! * (c + d + k)! : ℕ) : ℂ) *
          (((l : ℂ) + (c + d + k) + 1) * ((c : ℂ) + r))) •
      brX 𝔊 r (c + l) (d + (l + j)) c d M := by
  have hf : (W𝔊).witt L M = 0 := (mem_brSub.1 hM).2.2.2.1
  have hfac : ∀ n : ℕ, ((n ! : ℕ) : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [brX_apply, embFactor_zc]
  cases l with
  | zero =>
    rw [embFactor_of_lt_left (by omega), embFactor_of_lt_left (by omega)]
    simp only [jbX, sOddPred, sEven, hjqPred, LinearMap.smul_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, zero_mul, LinearMap.zero_apply,
      hzMulOp_zero, mul_zero, add_zero, sub_zero, hzMulOp_apply_apply, hzMulOp_smul, smul_zero,
      zero_add, LinearMap.zero_apply, smul_smul]
    congr 1
    push_cast
    field_simp [hfac]
    ring
  | succ l =>
    have e1 : (l : ℂ) + (c + d + k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + (c + d + k))
    have e2 : (l : ℂ) + (c + d + k) + 1 + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (l + (c + d + k) + 1)
    have e3 : (l : ℂ) + j + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + j)
    have e4 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
    have e5 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have e6 : (c : ℂ) + d + k + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have e7 : (c : ℂ) + d + k + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k + 1)
    have e8 : (c : ℂ) + d + (k + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have e9 : (c : ℂ) + d + (k + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k + 1)
    have f1 := hfac (l + (c + d + k))
    have f2 := hfac (l + j)
    have f3 := hfac c
    have f4 := hfac d
    have f5 := hfac (c + 1 + l)
    have f6 := hfac (d + 1 + (l + j))
    have f7 := hfac (c + d + k)
    rw [show c + (l + 1) = (c + 1) + l by omega, show d + (l + 1 + j) = d + (l + (j + 1)) by omega,
      embFactor_zc, show d + (l + (j + 1)) = (d + 1) + (l + j) by omega, embFactor_zc]
    simp only [jbX, sOddPred, sEven, sOdd, hjqPred, fzOp, xlOp, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      map_add, map_sub, map_smul, restrictLast_hz_hzMulOp, restrictLast_hzDagger_hzMulOp, restrictLast_hz_wittDagger_last_apply, witt_hzMulOp_apply,
      wittDagger_hzMulOp_apply, DiracWeylSystem.witt_last_restrictLast_hz_apply,
      DiracWeylSystem.witt_last_restrictLast_hzDagger_apply, restrictLast_hz_hz_apply, restrictLast_hzDagger_hzDagger_apply, hf,
      hzMulOp_apply_apply, map_neg, map_zero, neg_zero, sub_zero, zero_sub, smul_neg,
      hzMulOp_smul, xzc_mul, smul_sub, smul_add, smul_smul]
    simp only [show c + d + 1 + k = c + 1 + d + k by omega, show c + d + k + 1 = c + 1 + d + k by omega]
    simp only [show c + 1 + d + k + 1 = c + 1 + (d + 1) + k by omega]
    match_scalars <;>
    try simp only [show l + 1 + (c + d + k) = l + (c + d + k) + 1 by omega,
      show l + 1 + j = l + j + 1 by omega, show l + (j + 1) = l + j + 1 by omega,
      show c + 1 + d + k = c + d + k + 1 by omega,
      show c + 1 + (d + 1) + k = c + d + k + 1 + 1 by omega,
      show l + (c + d + k + 1) = l + (c + d + k) + 1 by omega,
      show l + (c + d + k + 1 + 1) = l + (c + d + k) + 1 + 1 by omega]
    all_goals try simp only [Nat.factorial_succ]
    all_goals try push_cast
    all_goals generalize ((l + (c + d + k))! : ℂ) = F1 at *
    all_goals generalize ((l + j)! : ℂ) = F2 at *
    all_goals generalize ((c)! : ℂ) = F3 at *
    all_goals generalize ((d)! : ℂ) = F4 at *
    all_goals generalize ((c + 1 + l)! : ℂ) = F5 at *
    all_goals generalize ((d + 1 + (l + j))! : ℂ) = F6 at *
    all_goals generalize ((c + d + k)! : ℂ) = F7 at *
    all_goals clear * - hcr e1 e2 e3 e4 e5 e6 e7 e8 e9 f1 f2 f3 f4 f5 f6 f7
    all_goals field_simp
    all_goals ring


set_option maxRecDepth 8000 in
open Nat in
/-- **[BDeSLS15, Theorem 3 (ii)]**: on `M^{n−1,r−1}_{c,d}`, `X^{r,r−1}_{c+ℓ,d+ℓ+j;c,d}`, `j ≥ 1`, is
`−(ℓ + N)! (ℓ + j)! c! d!/((c + ℓ)! (d + ℓ + j)! N!) (ℓ + N + 1)(d + n − r)` times [BDeSL15]'s
`X^{n,r,r−1}_{c+ℓ,d+ℓ+j,c,d}`, `N = c + d + n − 2`, `r = s + 1`. -/
theorem jbXd_apply {s c d l j : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s)
    (hdr : (d : ℂ) + (k + 2) - (s + 1 : ℕ) ≠ 0) :
    jbXd 𝔊 (s + 1) c d l (j + 1) M = (-((((l + (c + d + k))! * (l + (j + 1))! * c ! * d ! : ℕ) : ℂ) /
        (((c + l)! * (d + (l + (j + 1)))! * (c + d + k)! : ℕ) : ℂ) *
          (((l : ℂ) + (c + d + k) + 1) * ((d : ℂ) + (k + 2) - (s + 1 : ℕ))))) •
      brXd 𝔊 (s + 1) (c + l) (d + (l + (j + 1))) c d M := by
  have hf : (W𝔊).witt L M = 0 := (mem_brSub.1 hM).2.2.2.1
  have hfac : ∀ n : ℕ, ((n ! : ℕ) : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [brXd_apply, embFactor_zc, show d + (l + (j + 1)) = (d + 1) + (l + j) by omega, embFactor_zc]
  cases l with
  | zero =>
    rw [embFactor_of_lt_left (by omega)]
    simp only [jbXd, sEven, sOdd, hjqPred, fzOp, xlOp, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      map_add, map_smul, restrictLast_hz_hzMulOp, restrictLast_hzDagger_hzMulOp, restrictLast_hz_wittDagger_last_apply, restrictLast_hzDagger_wittDagger_last_apply, witt_hzMulOp_apply,
      wittDagger_hzMulOp_apply, hf,
      hzMulOp_apply_apply, map_neg, map_zero, neg_zero, sub_zero, zero_sub, smul_zero, smul_neg,
      hzMulOp_smul, xzc_mul, smul_sub, smul_add, smul_smul, Nat.add_sub_cancel,
      hzMulOp_zero, LinearMap.zero_apply, mul_zero, add_zero, zero_add]
    simp only [show c + d + 1 + k = c + d + k + 1 by omega,
      show c + (d + 1) + k = c + d + k + 1 by omega]
    have hdr' : (d : ℂ) + (k + 2) - (s + 1) ≠ 0 := by push_cast at hdr; exact hdr
    have z1 := hfac j
    have z2 := hfac c
    have z3 := hfac d
    have z4 := hfac (c + d + k)
    have z5 := hfac (d + 1 + j)
    have z6 := hfac (c + j)
    have z7 := hfac (c + 1 + j)
    have z8 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have z9 : (c : ℂ) + d + k + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have z10 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have z11 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
    match_scalars
    all_goals simp only [Nat.factorial_succ, zero_add]
    all_goals try push_cast
    all_goals generalize ((j)! : ℂ) = G1 at *
    all_goals generalize ((c)! : ℂ) = G2 at *
    all_goals generalize ((d)! : ℂ) = G3 at *
    all_goals generalize ((c + d + k)! : ℂ) = G4 at *
    all_goals generalize ((d + 1 + j)! : ℂ) = G5 at *
    all_goals generalize ((c + j)! : ℂ) = G6 at *
    all_goals generalize ((c + 1 + j)! : ℂ) = G7 at *
    all_goals clear * - hdr' z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11
    all_goals field_simp
    all_goals ring
  | succ l =>
    have e1 : (l : ℂ) + (c + d + k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + (c + d + k))
    have e2 : (l : ℂ) + (c + d + k) + 1 + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (l + (c + d + k) + 1)
    have e3 : (l : ℂ) + j + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + j)
    have e4 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
    have e5 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have e6 : (c : ℂ) + d + k + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have e7 : (c : ℂ) + d + k + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k + 1)
    have e8 : (c : ℂ) + d + (k + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have e9 : (c : ℂ) + d + (k + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k + 1)
    rw [show c + (l + 1) = (c + 1) + l by omega,
      show (d + 1) + (l + 1 + j) = (d + 1) + (l + (j + 1)) by omega, embFactor_zc]
    simp only [jbXd, sEven, sOdd, hjqPred, fzOp, xlOp, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      map_add, map_smul, restrictLast_hz_hzMulOp, restrictLast_hzDagger_hzMulOp, restrictLast_hz_wittDagger_last_apply, restrictLast_hzDagger_wittDagger_last_apply, witt_hzMulOp_apply,
      wittDagger_hzMulOp_apply, DiracWeylSystem.witt_last_restrictLast_hz_apply,
      DiracWeylSystem.witt_last_restrictLast_hzDagger_apply, restrictLast_hz_hz_apply, restrictLast_hzDagger_hzDagger_apply, hf,
      hzMulOp_apply_apply, map_neg, map_zero, neg_zero, sub_zero, zero_sub, smul_neg,
      hzMulOp_smul, xzc_mul, smul_sub, smul_add, smul_smul, Nat.add_sub_cancel]
    simp only [show c + d + 1 + k + 1 = c + d + k + 1 + 1 by omega,
      show c + 1 + (d + 1) + k = c + d + k + 1 + 1 by omega]
    simp only [show c + d + 1 + k = c + d + k + 1 by omega,
      show c + (d + 1) + k = c + d + k + 1 by omega]
    have hdr' : (d : ℂ) + (k + 2) - (s + 1) ≠ 0 := by push_cast at hdr; exact hdr
    have e10 : (l : ℂ) + j + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + j + 1)
    have g1 := hfac (l + (c + d + k))
    have g2 := hfac (l + j)
    have g3 := hfac c
    have g4 := hfac d
    have g5 := hfac (c + d + k)
    have g6 := hfac (c + 1 + l)
    have g7 := hfac (d + 1 + (l + j + 1))
    have g8 := hfac (c + 1 + (l + j))
    have g9 := hfac (d + 1 + l)
    match_scalars
    all_goals try simp only [show l + 1 + (c + d + k) = l + (c + d + k) + 1 by omega,
      show l + (c + d + k + 1 + 1) = l + (c + d + k) + 1 + 1 by omega,
      show l + 1 + (c + d + k + 1) = l + (c + d + k) + 1 + 1 by omega,
      show l + 1 + (j + 1) = l + j + 1 + 1 by omega, show l + (j + 1) = l + j + 1 by omega,
      show l + 1 + j = l + j + 1 by omega]
    all_goals try simp only [Nat.factorial_succ]
    all_goals try push_cast
    all_goals generalize ((l + (c + d + k))! : ℂ) = G1 at *
    all_goals generalize ((l + j)! : ℂ) = G2 at *
    all_goals generalize ((c)! : ℂ) = G3 at *
    all_goals generalize ((d)! : ℂ) = G4 at *
    all_goals generalize ((c + d + k)! : ℂ) = G5 at *
    all_goals generalize ((c + 1 + l)! : ℂ) = G6 at *
    all_goals generalize ((d + 1 + (l + j + 1))! : ℂ) = G7 at *
    all_goals generalize ((c + 1 + (l + j))! : ℂ) = G8 at *
    all_goals generalize ((d + 1 + l)! : ℂ) = G9 at *
    all_goals clear * - hdr' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 g1 g2 g3 g4 g5 g6 g7 g8 g9
    all_goals field_simp
    all_goals ring

set_option maxRecDepth 8000 in
open Nat in
/-- **[BDeSLS15, Theorem 3 (iv)]**: on `M^{n−1,r−1}_{c,d}`, `X^{r,r−1}_{c+ℓ+j,d+ℓ;c,d}` is
`(ℓ + N)! (ℓ + j)! c! d!/((c + ℓ + j)! (d + ℓ)! N!) (ℓ + N + 1)(d + n − r)` times [BDeSL15]'s
`X^{n,r,r−1}_{c+ℓ+j,d+ℓ,c,d}`, `N = c + d + n − 2`, `r = s + 1`. -/
theorem jbXdu_apply {s c d l j : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s)
    (hdr : (d : ℂ) + (k + 2) - (s + 1 : ℕ) ≠ 0) :
    jbXdu 𝔊 (s + 1) c d l j M = ((((l + (c + d + k))! * (l + j)! * c ! * d ! : ℕ) : ℂ) /
        (((c + (l + j))! * (d + l)! * (c + d + k)! : ℕ) : ℂ) *
          (((l : ℂ) + (c + d + k) + 1) * ((d : ℂ) + (k + 2) - (s + 1 : ℕ)))) •
      brXd 𝔊 (s + 1) (c + (l + j)) (d + l) c d M := by
  have hf : (W𝔊).witt L M = 0 := (mem_brSub.1 hM).2.2.2.1
  have hfac : ∀ n : ℕ, ((n ! : ℕ) : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [brXd_apply, embFactor_z]
  cases l with
  | zero =>
    rw [embFactor_of_lt_right (by omega), embFactor_of_lt_right (by omega)]
    simp only [jbXdu, sOddPred, sEven, hjqPred, fzOp, xlOp, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      restrictLast_hz_wittDagger_last_apply, restrictLast_hzDagger_wittDagger_last_apply, hzMulOp_apply_apply, map_neg, neg_zero, sub_zero, smul_zero, hzMulOp_smul, smul_smul, hzMulOp_zero, LinearMap.zero_apply, zero_mul, mul_zero, add_zero, zero_add]
    have hdr' : (d : ℂ) + (k + 2) - (s + 1) ≠ 0 := by push_cast at hdr; exact hdr
    have z1 := hfac j
    have z2 := hfac c
    have z3 := hfac d
    have z4 := hfac (c + d + k)
    have z5 := hfac (d + 1 + j)
    have z6 := hfac (c + j)
    have z7 := hfac (c + 1 + j)
    have z8 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have z9 : (c : ℂ) + d + k + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have z10 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have z11 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
    match_scalars
    simp only [zero_add]
    generalize ((j)! : ℂ) = G1 at *
    generalize ((c)! : ℂ) = G2 at *
    generalize ((d)! : ℂ) = G3 at *
    generalize ((c + d + k)! : ℂ) = G4 at *
    generalize ((d + 1 + j)! : ℂ) = G5 at *
    generalize ((c + j)! : ℂ) = G6 at *
    generalize ((c + 1 + j)! : ℂ) = G7 at *
    clear * - hdr' z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11
    field_simp
    ring
  | succ l =>
    have e1 : (l : ℂ) + (c + d + k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + (c + d + k))
    have e2 : (l : ℂ) + (c + d + k) + 1 + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (l + (c + d + k) + 1)
    have e3 : (l : ℂ) + j + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + j)
    have e4 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
    have e5 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have e6 : (c : ℂ) + d + k + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have e7 : (c : ℂ) + d + k + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k + 1)
    have e8 : (c : ℂ) + d + (k + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have e9 : (c : ℂ) + d + (k + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k + 1)
    rw [show c + (l + 1 + j) = c + (l + (j + 1)) by omega, show d + (l + 1) = (d + 1) + l by omega,
      embFactor_z, show c + (l + (j + 1)) = (c + 1) + (l + j) by omega, embFactor_z]
    simp only [jbXdu, sOddPred, sEven, sOdd, hjqPred, fzOp, xlOp, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      map_add, map_sub, map_smul, restrictLast_hz_hzMulOp, restrictLast_hzDagger_hzMulOp, restrictLast_hz_wittDagger_last_apply, restrictLast_hzDagger_wittDagger_last_apply, witt_hzMulOp_apply,
      wittDagger_hzMulOp_apply, DiracWeylSystem.witt_last_restrictLast_hz_apply,
      DiracWeylSystem.witt_last_restrictLast_hzDagger_apply, (W𝔊).witt_last_wittDagger_last_apply', wittDagger_last_wittDagger_last_apply, restrictLast_hz_hz_apply, restrictLast_hzDagger_hzDagger_apply, hf,
      hzMulOp_apply_apply, map_neg, map_zero, neg_zero, sub_zero, zero_sub, smul_neg,
      hzMulOp_smul, xz_mul, smul_sub, smul_add, smul_smul]
    simp only [show c + d + 1 + k + 1 = c + d + k + 1 + 1 by omega,
      show c + 1 + (d + 1) + k = c + d + k + 1 + 1 by omega]
    simp only [show c + d + 1 + k = c + d + k + 1 by omega,
      show c + (d + 1) + k = c + d + k + 1 by omega]
    have hdr' : (d : ℂ) + (k + 2) - (s + 1) ≠ 0 := by push_cast at hdr; exact hdr
    have e10 : (l : ℂ) + j + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + j + 1)
    have g1 := hfac (l + (c + d + k))
    have g2 := hfac (l + j)
    have g3 := hfac c
    have g4 := hfac d
    have g5 := hfac (c + d + k)
    have g6 := hfac (c + 1 + l)
    have g7 := hfac (d + 1 + (l + j + 1))
    have g8 := hfac (c + 1 + (l + j))
    have g9 := hfac (d + 1 + l)
    match_scalars
    all_goals try simp only [show l + 1 + (c + d + k) = l + (c + d + k) + 1 by omega,
      show l + (c + d + k + 1) = l + (c + d + k) + 1 by omega,
      show l + (c + d + k + 1 + 1) = l + (c + d + k) + 1 + 1 by omega,
      show l + (j + 1) = l + j + 1 by omega,
      show l + 1 + j = l + j + 1 by omega]
    all_goals try simp only [Nat.factorial_succ]
    all_goals try push_cast
    all_goals generalize ((l + (c + d + k))! : ℂ) = G1 at *
    all_goals generalize ((l + j)! : ℂ) = G2 at *
    all_goals generalize ((c)! : ℂ) = G3 at *
    all_goals generalize ((d)! : ℂ) = G4 at *
    all_goals generalize ((c + d + k)! : ℂ) = G5 at *
    all_goals generalize ((c + 1 + l)! : ℂ) = G6 at *
    all_goals generalize ((d + 1 + (l + j + 1))! : ℂ) = G7 at *
    all_goals generalize ((c + 1 + (l + j))! : ℂ) = G8 at *
    all_goals generalize ((d + 1 + l)! : ℂ) = G9 at *
    all_goals clear * - hdr' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 g1 g2 g3 g4 g5 g6 g7 g8 g9
    all_goals field_simp
    all_goals ring

set_option maxRecDepth 8000 in
open Nat in
/-- **[BDeSLS15, Theorem 3 (iii)]**: on `M^{n−1,r}_{c,d}`, `X^{r,r}_{c+ℓ+j,d+ℓ;c,d}`, `j ≥ 1`, is
`(ℓ + N)! (ℓ + j)! c! d!/((c + ℓ + j)! (d + ℓ)! N!) (ℓ + N + 1)(c + r)` times [BDeSL15]'s
`X^{n,r,r}_{c+ℓ+j,d+ℓ,c,d}`, `N = c + d + n − 2`. -/
theorem jbXu_apply {r c d l j : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d r)
    (hcr : (c : ℂ) + r ≠ 0) :
    jbXu 𝔊 r c d l (j + 1) M = ((((l + (c + d + k))! * (l + (j + 1))! * c ! * d ! : ℕ) : ℂ) /
        (((c + (l + (j + 1)))! * (d + l)! * (c + d + k)! : ℕ) : ℂ) *
          (((l : ℂ) + (c + d + k) + 1) * ((c : ℂ) + r))) •
      brX 𝔊 r (c + (l + (j + 1))) (d + l) c d M := by
  have hf : (W𝔊).witt L M = 0 := (mem_brSub.1 hM).2.2.2.1
  have hfac : ∀ n : ℕ, ((n ! : ℕ) : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [brX_apply, embFactor_z, show c + (l + (j + 1)) = (c + 1) + (l + j) by omega, embFactor_z]
  cases l with
  | zero =>
    rw [embFactor_of_lt_right (by omega)]
    simp only [jbXu, sEven, sOdd, hjqPred, fzOp, xlOp, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      map_add, map_smul, restrictLast_hz_hzMulOp, restrictLast_hzDagger_hzMulOp, restrictLast_hz_wittDagger_last_apply, restrictLast_hzDagger_wittDagger_last_apply, witt_hzMulOp_apply,
      wittDagger_hzMulOp_apply, (W𝔊).witt_last_wittDagger_last_apply', wittDagger_last_wittDagger_last_apply, hf,
      hzMulOp_apply_apply, map_neg, map_zero, sub_zero, smul_zero, smul_neg,
      hzMulOp_smul, xz_mul, smul_sub, smul_add, smul_smul, Nat.add_sub_cancel,
      hzMulOp_zero, LinearMap.zero_apply, mul_zero, add_zero, zero_add]
    simp only [show c + d + 1 + k = c + 1 + d + k by omega, show c + d + k + 1 = c + 1 + d + k by omega]
    have e4 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
    have e6 : (c : ℂ) + d + k + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have e3 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    have f2 := hfac j
    have f3 := hfac c
    have f4 := hfac d
    have f5 := hfac (c + 1 + j)
    have f7 := hfac (c + d + k)
    match_scalars <;>
    try simp only [show c + 1 + d + k = c + d + k + 1 by omega]
    all_goals simp only [Nat.factorial_succ, zero_add]
    all_goals try push_cast
    all_goals generalize ((j)! : ℂ) = F2 at *
    all_goals generalize ((c)! : ℂ) = F3 at *
    all_goals generalize ((d)! : ℂ) = F4 at *
    all_goals generalize ((c + 1 + j)! : ℂ) = F5 at *
    all_goals generalize ((c + d + k)! : ℂ) = F7 at *
    all_goals clear * - hcr e3 e4 e6 f2 f3 f4 f5 f7
    all_goals field_simp
    all_goals ring
  | succ l =>
    have e1 : (l : ℂ) + (c + d + k) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + (c + d + k))
    have e2 : (l : ℂ) + (c + d + k) + 1 + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (l + (c + d + k) + 1)
    have e3 : (l : ℂ) + j + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + j)
    have e4 : (c : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero c
    have e5 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have e6 : (c : ℂ) + d + k + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have e7 : (c : ℂ) + d + k + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k + 1)
    have e8 : (c : ℂ) + d + (k + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k)
    have e9 : (c : ℂ) + d + (k + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (c + d + k + 1)
    rw [show (c + 1) + (l + 1 + j) = (c + 1) + (l + (j + 1)) by omega,
      show d + (l + 1) = (d + 1) + l by omega, embFactor_z]
    simp only [jbXu, sEven, sOdd, hjqPred, fzOp, xlOp, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      map_add, map_smul, restrictLast_hz_hzMulOp, restrictLast_hzDagger_hzMulOp, restrictLast_hz_wittDagger_last_apply, restrictLast_hzDagger_wittDagger_last_apply, witt_hzMulOp_apply,
      wittDagger_hzMulOp_apply, DiracWeylSystem.witt_last_restrictLast_hz_apply,
      DiracWeylSystem.witt_last_restrictLast_hzDagger_apply, (W𝔊).witt_last_wittDagger_last_apply', wittDagger_last_wittDagger_last_apply, restrictLast_hz_hz_apply, restrictLast_hzDagger_hzDagger_apply, hf,
      hzMulOp_apply_apply, map_neg, map_zero, neg_zero, sub_zero, zero_sub, smul_neg,
      hzMulOp_smul, xz_mul, smul_sub, smul_add, smul_smul, Nat.add_sub_cancel]
    simp only [show c + d + 1 + k = c + 1 + d + k by omega, show c + d + k + 1 = c + 1 + d + k by omega]
    simp only [show c + 1 + d + k + 1 = c + 1 + (d + 1) + k by omega]
    have e10 : (l : ℂ) + j + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (l + j + 1)
    have f1 := hfac (l + (c + d + k))
    have f2 := hfac (l + j)
    have f3 := hfac c
    have f4 := hfac d
    have f5 := hfac (c + 1 + (l + j + 1))
    have f6 := hfac (d + 1 + l)
    have f7 := hfac (c + d + k)
    match_scalars <;>
    try simp only [show l + 1 + (c + d + k) = l + (c + d + k) + 1 by omega,
      show l + 1 + (j + 1) = l + j + 1 + 1 by omega, show l + (j + 1) = l + j + 1 by omega,
      show c + 1 + d + k = c + d + k + 1 by omega,
      show c + 1 + (d + 1) + k = c + d + k + 1 + 1 by omega,
      show l + 1 + (c + d + k + 1) = l + (c + d + k) + 1 + 1 by omega,
      show l + (c + d + k + 1 + 1) = l + (c + d + k) + 1 + 1 by omega,
      show l + 1 + j = l + j + 1 by omega]
    all_goals try simp only [Nat.factorial_succ]
    all_goals try push_cast
    all_goals generalize ((l + (c + d + k))! : ℂ) = F1 at *
    all_goals generalize ((l + j)! : ℂ) = F2 at *
    all_goals generalize ((c)! : ℂ) = F3 at *
    all_goals generalize ((d)! : ℂ) = F4 at *
    all_goals generalize ((c + 1 + (l + j + 1))! : ℂ) = F5 at *
    all_goals generalize ((d + 1 + l)! : ℂ) = F6 at *
    all_goals generalize ((c + d + k)! : ℂ) = F7 at *
    all_goals clear * - hcr e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 f1 f2 f3 f4 f5 f6 f7
    all_goals field_simp
    all_goals ring

/-! ## Theorem 3 -/

variable (𝔊) in
/-- **The embedding factor `X^{r,r}_{a,b;c,d}` of Theorem 3**, (i) for `a − c ≤ b − d`, (iii) else. -/
def thmX (r a b c d : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  if a - c ≤ b - d then jbX 𝔊 r c d (a - c) (b - d - (a - c))
  else jbXu 𝔊 r c d (b - d) (a - c - (b - d))

variable (𝔊) in
/-- **The embedding factor `X^{r,r−1}_{a,b;c,d}` of Theorem 3**, (ii) for `a − c < b − d`, (iv)
else. -/
def thmXd (r a b c d : ℕ) : Module.End ℂ (HPoly A (k + 1 + 1)) :=
  if a - c < b - d then jbXd 𝔊 r c d (a - c) (b - d - (a - c))
  else jbXdu 𝔊 r c d (b - d) (a - c - (b - d))

/-- On `M^{n−1,r}_{c,d}`, `c ≤ a`, `d ≤ b`, `0 < r`, Theorem 3's `X^{r,r}_{a,b;c,d}` is a nonzero
multiple of [BDeSL15]'s `X^{n,r,r}_{a,b,c,d}`. -/
theorem thmX_eq_smul_brX {r a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) (hr : 0 < r) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ M ∈ brSub 𝔊 c d r, thmX 𝔊 r a b c d M = κ • brX 𝔊 r a b c d M := by
  have hcr : (c : ℂ) + r ≠ 0 := by exact_mod_cast (by omega : c + r ≠ 0)
  have hfac : ∀ n : ℕ, ((n.factorial : ℕ) : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  unfold thmX
  split_ifs with h
  · obtain ⟨l, rfl⟩ : ∃ l, a = c + l := ⟨a - c, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = d + (l + j) := ⟨b - d - l, by omega⟩
    simp only [Nat.add_sub_cancel_left]
    refine ⟨_, ?_, fun M hM => jbX_apply hM hcr⟩
    refine mul_ne_zero (div_ne_zero (by push_cast; simp [hfac]) (by push_cast; simp [hfac]))
      (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (l + (c + d + k))) hcr)
  · obtain ⟨l, rfl⟩ : ∃ l, b = d + l := ⟨b - d, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, a = c + (l + (j + 1)) := ⟨a - c - l - 1, by omega⟩
    simp only [Nat.add_sub_cancel_left, show l + (j + 1) - l = j + 1 by omega]
    refine ⟨_, ?_, fun M hM => jbXu_apply hM hcr⟩
    refine mul_ne_zero (div_ne_zero (by push_cast; simp [hfac]) (by push_cast; simp [hfac]))
      (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (l + (c + d + k))) hcr)

/-- On `M^{n−1,r−1}_{c,d}`, `c ≤ a`, `d ≤ b`, `r = s + 1 < n`, Theorem 3's `X^{r,r−1}_{a,b;c,d}` is a
nonzero multiple of [BDeSL15]'s `X^{n,r,r−1}_{a,b,c,d}`. -/
theorem thmXd_eq_smul_brXd {s a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) (hs : s ≤ k) :
    ∃ κ : ℂ, κ ≠ 0 ∧ ∀ M ∈ brSub 𝔊 c d s,
      thmXd 𝔊 (s + 1) a b c d M = κ • brXd 𝔊 (s + 1) a b c d M := by
  have hdr : (d : ℂ) + (k + 2) - (s + 1 : ℕ) ≠ 0 := by
    obtain ⟨t, rfl⟩ : ∃ t, k = s + t := ⟨k - s, by omega⟩
    rw [show (d : ℂ) + ((s + t : ℕ) + 2) - (s + 1 : ℕ) = ((d + t + 1 : ℕ) : ℂ) by push_cast; ring]
    exact_mod_cast Nat.succ_ne_zero (d + t)
  have hfac : ∀ n : ℕ, ((n.factorial : ℕ) : ℂ) ≠ 0 := fun n => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  unfold thmXd
  split_ifs with h
  · obtain ⟨l, rfl⟩ : ∃ l, a = c + l := ⟨a - c, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, b = d + (l + (j + 1)) := ⟨b - d - l - 1, by omega⟩
    simp only [Nat.add_sub_cancel_left]
    refine ⟨_, ?_, fun M hM => jbXd_apply hM hdr⟩
    refine neg_ne_zero.2 (mul_ne_zero (div_ne_zero (by push_cast; simp [hfac])
      (by push_cast; simp [hfac])) (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (l + (c + d + k))) hdr))
  · obtain ⟨l, rfl⟩ : ∃ l, b = d + l := ⟨b - d, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, a = c + (l + j) := ⟨a - c - l, by omega⟩
    simp only [Nat.add_sub_cancel_left]
    refine ⟨_, ?_, fun M hM => jbXdu_apply hM hdr⟩
    refine mul_ne_zero (div_ne_zero (by push_cast; simp [hfac]) (by push_cast; simp [hfac]))
      (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (l + (c + d + k))) hdr)

private theorem thmX_choose (s a b : ℕ) : ∀ c d : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧ (c ≤ a → d ≤ b →
    ∀ M ∈ brSub 𝔊 c d (s + 1), thmX 𝔊 (s + 1) a b c d M = κ • brX 𝔊 (s + 1) a b c d M) := by
  intro c d
  by_cases h : c ≤ a ∧ d ≤ b
  · obtain ⟨κ, hκ, h'⟩ := thmX_eq_smul_brX (𝔊 := 𝔊) h.1 h.2 (Nat.succ_pos s)
    exact ⟨κ, hκ, fun _ _ => h'⟩
  · exact ⟨1, one_ne_zero, fun hc hd => absurd ⟨hc, hd⟩ h⟩

private theorem thmXd_choose {s : ℕ} (hs : s ≤ k) (a b : ℕ) : ∀ c d : ℕ, ∃ κ : ℂ, κ ≠ 0 ∧
    (c ≤ a → d ≤ b → ∀ M ∈ brSub 𝔊 c d s,
      thmXd 𝔊 (s + 1) a b c d M = κ • brXd 𝔊 (s + 1) a b c d M) := by
  intro c d
  by_cases h : c ≤ a ∧ d ≤ b
  · obtain ⟨κ, hκ, h'⟩ := thmXd_eq_smul_brXd (𝔊 := 𝔊) h.1 h.2 hs
    exact ⟨κ, hκ, fun _ _ => h'⟩
  · exact ⟨1, one_ne_zero, fun hc hd => absurd ⟨hc, hd⟩ h⟩

/-- **Theorem 3, the summands**: for `0 < r = s + 1 < n`, `c ≤ a`, `d ≤ b`,
`X^{r,r}_{a,b;c,d} M^{n−1,r}_{c,d} ⊆ M^{n,r}_{a,b}` and `X^{r,r−1}_{a,b;c,d} M^{n−1,r−1}_{c,d} ⊆
M^{n,r}_{a,b}`. -/
theorem thmX_mem {s a b c d : ℕ} (hs : s ≤ k) (hc : c ≤ a) (hd : d ≤ b) {M M' : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d (s + 1)) (hM' : M' ∈ brSub 𝔊 c d s) :
    thmX 𝔊 (s + 1) a b c d M ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) ∧
      thmXd 𝔊 (s + 1) a b c d M' ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) := by
  obtain ⟨κ, -, h⟩ := thmX_eq_smul_brX (𝔊 := 𝔊) hc hd (Nat.succ_pos s)
  obtain ⟨κ', -, h'⟩ := thmXd_eq_smul_brXd (𝔊 := 𝔊) hc hd hs
  have hdr : (d : ℂ) + (k + 2) - (s + 1) ≠ 0 := by
    obtain ⟨t, rfl⟩ : ∃ t, k = s + t := ⟨k - s, by omega⟩
    rw [show (d : ℂ) + ((s + t : ℕ) + 2) - (s + 1) = ((d + t + 1 : ℕ) : ℂ) by push_cast; ring]
    exact_mod_cast Nat.succ_ne_zero (d + t)
  rw [h M hM, h' M' hM']
  exact ⟨Submodule.smul_mem _ _ (brX_mem (by exact_mod_cast (by omega : c + (s + 1) ≠ 0)) hM),
    Submodule.smul_mem _ _ (brXd_mem hdr hM')⟩

/-- **Theorem 3, (8), spanning**: for `0 < r = s + 1 < n`, `M^{n,r}_{a,b}` is spanned by the
`X^{r,r}_{a,b;c,d} M^{n−1,r}_{c,d}` and `X^{r,r−1}_{a,b;c,d} M^{n−1,r−1}_{c,d}`, `c ≤ a`, `d ≤ b`. -/
theorem hMonSpin_le_thmSpan {s : ℕ} (hs : s ≤ k) (a b : ℕ) :
    hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) ≤
      ⨆ c ∈ Finset.range (a + 1), ⨆ d ∈ Finset.range (b + 1),
        ((brSub 𝔊 c d (s + 1)).map (thmX 𝔊 (s + 1) a b c d) ⊔
          (brSub 𝔊 c d s).map (thmXd 𝔊 (s + 1) a b c d)) := by
  refine (hMonSpin_le_brSpan hs).trans (iSup₂_mono fun c hc => iSup₂_mono fun d hd => ?_)
  simp only [Finset.mem_range] at hc hd
  obtain ⟨κ, hκ, h⟩ := thmX_eq_smul_brX (𝔊 := 𝔊) (by omega : c ≤ a) (by omega : d ≤ b) (Nat.succ_pos s)
  obtain ⟨κ', hκ', h'⟩ := thmXd_eq_smul_brXd (𝔊 := 𝔊) (by omega : c ≤ a) (by omega : d ≤ b) hs
  refine sup_le_sup ?_ ?_
  · rintro _ ⟨M, hM, rfl⟩
    refine ⟨κ⁻¹ • M, Submodule.smul_mem _ _ hM, ?_⟩
    rw [h _ (Submodule.smul_mem _ _ hM), map_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
  · rintro _ ⟨M, hM, rfl⟩
    refine ⟨κ'⁻¹ • M, Submodule.smul_mem _ _ hM, ?_⟩
    rw [h' _ (Submodule.smul_mem _ _ hM), map_smul, smul_smul, mul_inv_cancel₀ hκ', one_smul]

/-- **Theorem 3, (8)**, the sum of the summands lies in `M^{n,r}_{a,b}`. -/
theorem thmSpan_le {s : ℕ} (hs : s ≤ k) (a b : ℕ) :
    (⨆ c ∈ Finset.range (a + 1), ⨆ d ∈ Finset.range (b + 1),
        ((brSub 𝔊 c d (s + 1)).map (thmX 𝔊 (s + 1) a b c d) ⊔
          (brSub 𝔊 c d s).map (thmXd 𝔊 (s + 1) a b c d))) ≤
      hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) := by
  refine iSup₂_le fun c hc => iSup₂_le fun d hd => sup_le ?_ ?_
  all_goals simp only [Finset.mem_range] at hc hd
  · rintro _ ⟨M, hM, rfl⟩
    exact (thmX_mem hs (by omega) (by omega) hM (Submodule.zero_mem _)).1
  · rintro _ ⟨M, hM, rfl⟩
    exact (thmX_mem hs (by omega) (by omega) (Submodule.zero_mem _) hM).2

/-- **Theorem 3, (8), directness**: a vanishing sum of the summands has all summands zero. -/
theorem thmX_independent {s : ℕ} (hs : s ≤ k) (a b : ℕ) (M M' : ℕ → ℕ → HPoly A (k + 1 + 1))
    (hM : ∀ c d, M c d ∈ brSub 𝔊 c d (s + 1)) (hM' : ∀ c d, M' c d ∈ brSub 𝔊 c d s)
    (h0 : ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      (thmX 𝔊 (s + 1) a b c d (M c d) + thmXd 𝔊 (s + 1) a b c d (M' c d)) = 0) :
    ∀ c ≤ a, ∀ d ≤ b, M c d = 0 ∧ M' c d = 0 := by
  choose κ hκ h using thmX_choose (𝔊 := 𝔊) s a b
  choose κ' hκ' h' using thmXd_choose (𝔊 := 𝔊) hs a b
  have key := brX_independent (fun c d => κ c d • M c d) (fun c d => κ' c d • M' c d)
    (fun c d => Submodule.smul_mem _ _ (hM c d)) (fun c d => Submodule.smul_mem _ _ (hM' c d)) a b
    (by
      rw [← h0]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => ?_
      simp only [Finset.mem_range] at hc hd
      rw [h c d (by omega) (by omega) _ (hM c d), h' c d (by omega) (by omega) _ (hM' c d),
        map_smul, map_smul])
  intro c hc d hd
  obtain ⟨h1, h2⟩ := key c hc d hd
  exact ⟨(smul_eq_zero.1 h1).resolve_left (hκ c d), (smul_eq_zero.1 h2).resolve_left (hκ' c d)⟩

/-! ## The lowest bidegrees (p. 9) -/

private theorem hjq_zero (m : ℕ) (α β : ℝ) : hjq m 0 α β = 1 := jacQ_zero α β _ _

/-- **Theorem 3 for `a = b = 0`**: `X^{r,r}_{0,0;0,0} = (n − 1) r S_{0,0,0} = (n − 1) r` and
`X^{r,r−1}_{0,0;0,0} = (n − 1)(n − r) S_{0,0,0} 𝔣_n† = (n − 1)(n − r) 𝔣_n†`. -/
theorem thmX_zero_zero (r : ℕ) :
    thmX 𝔊 r 0 0 0 0 = (((k : ℂ) + 1) * r) • sEven 𝔊 0 0 0 ∧ sEven 𝔊 0 0 0 = 1 ∧
      thmXd 𝔊 r 0 0 0 0 = (((k : ℂ) + 1) * ((k : ℂ) + 2 - r)) • (W𝔊).wittDagger L := by
  have hS : ∀ j i, sEven 𝔊 0 j i = 1 := fun j i => by
    simp only [sEven, hjqPred, hjq_zero, hzMulOp_one, hzMulOp_zero, mul_zero]; abel
  refine ⟨?_, hS 0 0, ?_⟩ <;>
  · simp only [thmX, thmXd, jbX, jbXdu, le_refl, lt_irrefl, ite_true, ite_false, sOddPred, hS,
      Nat.sub_self, pow_zero, hzMulOp_one, mul_one, one_mul, zero_mul, add_zero]
    congr 1; push_cast; ring

/-- **Theorem 3 for `(a, b) = (1, 0)`**: `X^{r,r}_{1,0;0,0} = (n − 1)(𝔣_n† z̲ + r z_n)` on
`M^{n−1,r}_{0,0}`, `X^{r,r−1}_{1,0;0,0} = (n − 1)(n − r) z_n 𝔣_n†`, `X^{r,r}_{1,0;1,0} = n(r + 1)`,
`X^{r,r−1}_{1,0;1,0} = n(n − r) 𝔣_n†`. -/
theorem thmX_one_zero (r : ℕ) {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 0 0 r) :
    thmX 𝔊 r 1 0 0 0 M = ((k : ℂ) + 1) •
        ((W𝔊).wittDagger L ((T𝔊).hz M) + (r : ℂ) • hzMulOp A (X (zLastVar (k + 1))) M) ∧
      thmXd 𝔊 r 1 0 0 0 = (((k : ℂ) + 1) * ((k : ℂ) + 2 - r)) •
        (hzMulOp A (X (zLastVar (k + 1))) * (W𝔊).wittDagger L) ∧
      thmX 𝔊 r 1 0 1 0 = (((k : ℂ) + 2) * (r + 1)) • 1 ∧
      thmXd 𝔊 r 1 0 1 0 = (((k : ℂ) + 2) * ((k : ℂ) + 2 - r)) • (W𝔊).wittDagger L := by
  have hf : (W𝔊).witt L M = 0 := (mem_brSub.1 hM).2.2.2.1
  have hS : ∀ j i, sEven 𝔊 0 j i = 1 := fun j i => by
    simp only [sEven, hjqPred, hjq_zero, hzMulOp_one, hzMulOp_zero, mul_zero]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [thmX, show ¬ (1 - 0 ≤ 0 - 0) by omega, ite_false, jbXu, sOdd, hS, hjq_zero,
      hzMulOp_one, Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, one_mul, xlOp, fzOp,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
      map_add, map_smul, restrictLast_hz_wittDagger_last_apply, restrictLast_hzDagger_wittDagger_last_apply,
      (W𝔊).witt_last_wittDagger_last_apply', wittDagger_last_wittDagger_last_apply, hf, witt_hzMulOp_apply, wittDagger_hzMulOp_apply, map_zero, sub_zero, smul_neg,
      smul_sub, smul_add, smul_smul]
    push_cast
    module
  all_goals simp only [thmX, thmXd, jbX, jbXdu, show ¬ (1 - 0 < 0 - 0) by omega, le_refl,
    lt_irrefl, ite_true, ite_false, sOddPred, hS, Nat.sub_self, Nat.sub_zero, pow_one, pow_zero,
    hzMulOp_one, mul_one, one_mul, zero_mul, add_zero]
  all_goals congr 1
  all_goals push_cast
  all_goals ring

/-- **Theorem 3 for `(a, b) = (0, 1)`**: `X^{r,r}_{0,1;0,0} = (n − 1) r z_nᶜ`,
`X^{r,r−1}_{0,1;0,0} = (n − 1)(z̲† − (n − r) z_nᶜ 𝔣_n†)` on `M^{n−1,r−1}_{0,0}`,
`X^{r,r}_{0,1;0,1} = n r`, `X^{r,r−1}_{0,1;0,1} = n(n − r + 1) 𝔣_n†`, `r = s + 1`. -/
theorem thmX_zero_one (s : ℕ) {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 0 0 s) :
    thmX 𝔊 (s + 1) 0 1 0 0 = (((k : ℂ) + 1) * (s + 1 : ℕ)) • hzMulOp A (X (zcLastVar (k + 1))) ∧
      thmXd 𝔊 (s + 1) 0 1 0 0 M = ((k : ℂ) + 1) • ((T𝔊).hzDagger M -
        ((k : ℂ) + 2 - (s + 1 : ℕ)) • hzMulOp A (X (zcLastVar (k + 1))) ((W𝔊).wittDagger L M)) ∧
      thmX 𝔊 (s + 1) 0 1 0 1 = (((k : ℂ) + 2) * (s + 1 : ℕ)) • 1 ∧
      thmXd 𝔊 (s + 1) 0 1 0 1 = (((k : ℂ) + 2) * ((k : ℂ) + 2 - (s + 1 : ℕ) + 1)) •
        (W𝔊).wittDagger L := by
  have hf : (W𝔊).witt L M = 0 := (mem_brSub.1 hM).2.2.2.1
  have hS : ∀ j i, sEven 𝔊 0 j i = 1 := fun j i => by
    simp only [sEven, hjqPred, hjq_zero, hzMulOp_one, hzMulOp_zero, mul_zero]; abel
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [thmXd, show 0 - 0 < 1 - 0 by omega, ite_true, jbXd, sOdd, hS, hjq_zero,
      hzMulOp_one, Nat.sub_self, Nat.sub_zero, pow_zero, mul_one, one_mul, xlOp, fzOp,
      LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
      hf, witt_hzMulOp_apply, wittDagger_hzMulOp_apply, map_zero, smul_sub, smul_add, smul_smul, zero_add, Nat.cast_zero]
    push_cast
    module
  all_goals simp only [thmX, thmXd, jbX, jbXdu, le_refl, lt_irrefl, ite_true, ite_false,
    show 0 - 0 ≤ 1 - 0 by omega, Nat.sub_self, Nat.sub_zero, sOddPred, hS, pow_one, pow_zero,
    hzMulOp_one, mul_one, one_mul, zero_mul, add_zero]
  all_goals congr 1
  all_goals push_cast
  all_goals ring

end Action

end Operators

end ClassicalAnalysis
