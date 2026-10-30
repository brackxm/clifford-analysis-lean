/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation

/-!
# Products of pairwise orthogonal vectors in a Clifford algebra

For a list `v₁, …, v_k` of pairwise orthogonal vectors of a quadratic module, the Clifford product
`e = ι v₁ ⋯ ι v_k` (`cliffordListProd`) satisfies, over any commutative ring:

* `ι_mul_cliffordListProd_of_isOrtho` — `v e = (−1)^k e v` for `v` orthogonal to every `vᵢ`;
* `ι_mul_cliffordListProd_of_mem` — `vᵢ e = (−1)^{k+1} e vᵢ`;
* `ι_mul_cliffordListProd_of_mem_span` — for even `k`, `v e = −e v` for every `v` in the span;
* `cliffordListProd_mul_self` — `e² = (−1)^{k(k−1)/2} Q(v₁) ⋯ Q(v_k)`, the sign written
  `(−1)^{C(k, 2)}`;
* `involute_cliffordListProd` — `e` has parity `k`.

For an orthonormal basis `e₁, …, e_n` of `ℝ^{p,q}` these are the pseudoscalar identities of
[DSS92, I.1.7–I.1.8, (1.10), p. 68]: `e_N² = (−1)^{n(n−1)/2 + q}`, and for even `n` the
pseudoscalar anticommutes with the vectors.

## Deviations from the source

The source states the identities for an orthonormal basis of `ℝ^{p,q}`; here for any list of
pairwise orthogonal vectors of any quadratic module.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

/-- The Clifford product `ι v₁ ⋯ ι v_k` of a list of vectors. -/
def cliffordListProd (Q : QuadraticForm R M) (l : List M) : CliffordAlgebra Q :=
  (l.map (ι Q)).prod

@[simp] theorem cliffordListProd_nil : cliffordListProd Q [] = 1 := rfl

@[simp] theorem cliffordListProd_cons (v : M) (l : List M) :
    cliffordListProd Q (v :: l) = ι Q v * cliffordListProd Q l := rfl

/-- A vector orthogonal to every entry passes through the product with the sign
`(−1)^{length}`. -/
theorem ι_mul_cliffordListProd_of_isOrtho {v : M} {l : List M} (h : ∀ w ∈ l, Q.IsOrtho v w) :
    ι Q v * cliffordListProd Q l = ((-1 : R) ^ l.length) • (cliffordListProd Q l * ι Q v) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [cliffordListProd_cons, ← mul_assoc, ι_mul_ι_comm_of_isOrtho (h w (by simp)), neg_mul,
      mul_assoc, ih fun u hu => h u (by simp [hu]), mul_smul_comm, List.length_cons, pow_succ,
      mul_neg_one, neg_smul, ← mul_assoc]

/-- An entry of a pairwise orthogonal list passes through the product with the sign
`(−1)^{length + 1}`. -/
theorem ι_mul_cliffordListProd_of_mem {v : M} {l : List M} (hl : l.Pairwise Q.IsOrtho)
    (hv : v ∈ l) :
    ι Q v * cliffordListProd Q l =
      ((-1 : R) ^ (l.length + 1)) • (cliffordListProd Q l * ι Q v) := by
  induction l with
  | nil => simp at hv
  | cons w l ih =>
    rw [List.pairwise_cons] at hl
    rw [cliffordListProd_cons, List.length_cons]
    rcases List.mem_cons.1 hv with rfl | hv'
    · rw [mul_assoc, ι_mul_cliffordListProd_of_isOrtho hl.1, mul_smul_comm, ← mul_assoc,
        pow_succ, pow_succ]
      congr 1
      ring
    · have hvw : Q.IsOrtho v w := (hl.1 v hv').symm
      rw [← mul_assoc, ι_mul_ι_comm_of_isOrtho hvw, neg_mul, mul_assoc, ih hl.2 hv',
        mul_smul_comm, pow_succ ((-1 : R)) (l.length + 1), mul_neg_one, neg_smul, ← mul_assoc]

/-- **The square of an orthogonal product**: `(ι v₁ ⋯ ι v_k)² = (−1)^{k(k−1)/2} Q(v₁) ⋯ Q(v_k)`
for pairwise orthogonal `vᵢ`. -/
theorem cliffordListProd_mul_self {l : List M} (hl : l.Pairwise Q.IsOrtho) :
    cliffordListProd Q l * cliffordListProd Q l =
      algebraMap R _ ((-1 : R) ^ l.length.choose 2 * (l.map Q).prod) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.pairwise_cons] at hl
    have hw := ι_mul_cliffordListProd_of_isOrtho hl.1
    rw [cliffordListProd_cons, mul_assoc, ← mul_assoc (cliffordListProd Q l)]
    have hsw : cliffordListProd Q l * ι Q w =
        ((-1 : R) ^ l.length) • (ι Q w * cliffordListProd Q l) := by
      rw [hw, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    rw [hsw, smul_mul_assoc, mul_smul_comm, ← mul_assoc, ← mul_assoc, ι_sq_scalar, mul_assoc,
      ih hl.2, ← map_mul]
    rw [Algebra.smul_def, ← map_mul, List.length_cons, Nat.choose_succ_succ, Nat.choose_one_right,
      List.map_cons, List.prod_cons, pow_add]
    congr 1
    ring

/-- The product of `k` vectors has parity `k`: `involute (ι v₁ ⋯ ι v_k) = (−1)^k ι v₁ ⋯ ι v_k`. -/
theorem involute_cliffordListProd (l : List M) :
    involute (cliffordListProd Q l) = ((-1 : R) ^ l.length) • cliffordListProd Q l := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [cliffordListProd_cons, map_mul, involute_ι, ih, List.length_cons, pow_succ, mul_smul_comm,
      neg_mul, smul_neg, mul_neg_one, neg_smul]

/-- **For an even number of pairwise orthogonal factors the product anticommutes with every
vector of their span.** -/
theorem ι_mul_cliffordListProd_of_mem_span {l : List M} (hl : l.Pairwise Q.IsOrtho)
    (heven : Even l.length) {v : M} (hv : v ∈ Submodule.span R {w | w ∈ l}) :
    ι Q v * cliffordListProd Q l = -(cliffordListProd Q l * ι Q v) := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    rw [ι_mul_cliffordListProd_of_mem hl hw, (Odd.neg_one_pow heven.add_one), neg_one_smul]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, add_mul, mul_add, hx, hy, neg_add]
  | smul r x _ hx => rw [map_smul, smul_mul_assoc, hx, mul_smul_comm, smul_neg]

end CliffordAnalysis
