/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianCKExtension

/-!
# The embedding factors `F^n_{a,b,c,d}` of the branching `U(n) ↓ U(n − 1)`

[BDeSL15, §3]: on `ℂⁿ = ℂ^{n−1} × ℂ`, `n = m + 1`, with `|z̲|² = ∑_{j<n} zⱼzⱼᶜ`, the embedding
factor of the branching of the bihomogeneous harmonics `H_{a,b}(ℂⁿ)` is

`F^n_{a,b,c,d} = ∑ᵢ (−1)ⁱ a! b! (c + d + n − 2)! / (c! d! i! (a − c − i)! (b − d − i)! (c + d + n − 2 + i)!)
  |z̲|^{2i} z_n^{a−c−i} (z_nᶜ)^{b−d−i}`,

`i ≤ min(a − c, b − d)`: the paper's sum over `σ = s − i` with its constant
`C = (c + 1)_{a−c}(d + 1)_{b−d}/(S! (c + d + n − 1)_s)` (`embFactor_eq_printed`). Here the polynomial is
written in the parameters `α = a − c`, `β = b − d` (`embF`), the paper's indexing being `embFactor`.

* `efMon` — the monomials `|z̲|^{2i} z_n^{p−i} (z_nᶜ)^{q−i}` (`0` unless `i ≤ p, q`), with their
  derivatives;
* `pderiv_zlVar_embF`, `pderiv_zlcVar_embF`, `pderiv_zLast_embF`, `pderiv_zcLast_embF` — the
  derivatives of `F` (Lemma 1 of the paper);
* `embF_identity_one`, `embF_identity_two`, `embF_identity_three` — the identities (8)–(10);
* `hzLapOp_embF_mul` — **`F^n_{a,b,c,d} h` is harmonic** for `h` harmonic of bidegree `(c, d)` in
  `z̲`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## The variables `z̲`, `z_n`, `z_nᶜ` -/

/-- `zⱼ`, `j < n = m + 1`. -/
abbrev zlVar (m : ℕ) (j : Fin m) : Fin (m + 1 + (m + 1)) := Fin.castAdd (m + 1) j.castSucc

/-- `zⱼᶜ`, `j < n = m + 1`. -/
abbrev zlcVar (m : ℕ) (j : Fin m) : Fin (m + 1 + (m + 1)) := Fin.natAdd (m + 1) j.castSucc

/-- `z_n`. -/
abbrev zLastVar (m : ℕ) : Fin (m + 1 + (m + 1)) := Fin.castAdd (m + 1) (Fin.last m)

/-- `z_nᶜ`. -/
abbrev zcLastVar (m : ℕ) : Fin (m + 1 + (m + 1)) := Fin.natAdd (m + 1) (Fin.last m)

/-- `|z̲|² = ∑_{j<n} zⱼ zⱼᶜ`. -/
def zlNormSq (m : ℕ) : HZPoly (m + 1) := ∑ j : Fin m, X (zlVar m j) * X (zlcVar m j)

private theorem zlVar_ne_zLastVar (j : Fin m) : zlVar m j ≠ zLastVar m := by
  simp [Fin.ext_iff, Fin.val_castSucc]; omega

private theorem zlVar_ne_zcLastVar (j : Fin m) : zlVar m j ≠ zcLastVar m := by
  simp [Fin.ext_iff, Fin.val_castSucc]; omega

private theorem zlcVar_ne_zLastVar (j : Fin m) : zlcVar m j ≠ zLastVar m := by
  simp [Fin.ext_iff, Fin.val_castSucc]; omega

private theorem zlcVar_ne_zcLastVar (j : Fin m) : zlcVar m j ≠ zcLastVar m := by
  simp [Fin.ext_iff, Fin.val_castSucc]; omega

private theorem zlVar_ne_zlcVar (j k : Fin m) : zlVar m j ≠ zlcVar m k := by
  simp [Fin.ext_iff, Fin.val_castSucc]; omega

private theorem zLastVar_ne_zcLastVar : zLastVar m ≠ zcLastVar m := by
  simp [Fin.ext_iff]

private theorem pderiv_zLast_zlNormSq : pderiv (zLastVar m) (zlNormSq m) = 0 := by
  simp only [zlNormSq, map_sum, Derivation.leibniz, pderiv_X_of_ne (zlVar_ne_zLastVar _),
    pderiv_X_of_ne (zlcVar_ne_zLastVar _), smul_zero, add_zero, Finset.sum_const_zero]

private theorem pderiv_zcLast_zlNormSq : pderiv (zcLastVar m) (zlNormSq m) = 0 := by
  simp only [zlNormSq, map_sum, Derivation.leibniz, pderiv_X_of_ne (zlVar_ne_zcLastVar _),
    pderiv_X_of_ne (zlcVar_ne_zcLastVar _), smul_zero, add_zero, Finset.sum_const_zero]

private theorem pderiv_zlVar_zlNormSq (j : Fin m) :
    pderiv (zlVar m j) (zlNormSq m) = X (zlcVar m j) := by
  simp only [zlNormSq, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [pderiv_X_self, pderiv_X_of_ne (zlVar_ne_zlcVar j j).symm]; ring
  · intro k _ hk
    have h1 : zlVar m k ≠ zlVar m j := by
      intro h; apply hk; simpa [Fin.ext_iff, Fin.val_castSucc] using h
    rw [pderiv_X_of_ne h1, pderiv_X_of_ne (zlVar_ne_zlcVar j k).symm]; ring
  · simp

private theorem pderiv_zlcVar_zlNormSq (j : Fin m) :
    pderiv (zlcVar m j) (zlNormSq m) = X (zlVar m j) := by
  simp only [zlNormSq, map_sum, Derivation.leibniz, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [pderiv_X_self, pderiv_X_of_ne (zlVar_ne_zlcVar j j)]; ring
  · intro k _ hk
    have h1 : zlcVar m k ≠ zlcVar m j := by
      intro h; apply hk; simpa [Fin.ext_iff, Fin.val_castSucc] using h
    rw [pderiv_X_of_ne h1, pderiv_X_of_ne (zlVar_ne_zlcVar k j)]; ring
  · simp

private theorem pderiv_zlVar_zLast (j : Fin m) : pderiv (zlVar m j) (X (zLastVar m) : HZPoly (m + 1)) = 0 :=
  pderiv_X_of_ne (zlVar_ne_zLastVar j).symm

private theorem pderiv_zlVar_zcLast (j : Fin m) : pderiv (zlVar m j) (X (zcLastVar m) : HZPoly (m + 1)) = 0 :=
  pderiv_X_of_ne (zlVar_ne_zcLastVar j).symm

private theorem pderiv_zlcVar_zLast (j : Fin m) : pderiv (zlcVar m j) (X (zLastVar m) : HZPoly (m + 1)) = 0 :=
  pderiv_X_of_ne (zlcVar_ne_zLastVar j).symm

private theorem pderiv_zlcVar_zcLast (j : Fin m) : pderiv (zlcVar m j) (X (zcLastVar m) : HZPoly (m + 1)) = 0 :=
  pderiv_X_of_ne (zlcVar_ne_zcLastVar j).symm

private theorem pderiv_zLast_zcLast : pderiv (zLastVar m) (X (zcLastVar m) : HZPoly (m + 1)) = 0 :=
  pderiv_X_of_ne zLastVar_ne_zcLastVar.symm

private theorem pderiv_zcLast_zLast : pderiv (zcLastVar m) (X (zLastVar m) : HZPoly (m + 1)) = 0 :=
  pderiv_X_of_ne zLastVar_ne_zcLastVar

/-! ## The monomials `|z̲|^{2i} z_n^{p−i} (z_nᶜ)^{q−i}` -/

/-- `|z̲|^{2i} z_n^{p−i} (z_nᶜ)^{q−i}`, `0` unless `i ≤ p` and `i ≤ q`. -/
def efMon (m i p q : ℕ) : HZPoly (m + 1) :=
  if i ≤ p ∧ i ≤ q then zlNormSq m ^ i * X (zLastVar m) ^ (p - i) * X (zcLastVar m) ^ (q - i)
  else 0

private theorem efMon_of_lt_left {i p q : ℕ} (h : p < i) : efMon m i p q = 0 := by
  simp [efMon]; omega

theorem efMon_of_lt_right {i p q : ℕ} (h : q < i) : efMon m i p q = 0 := by
  simp [efMon]; omega

theorem efMon_of_le {i p q : ℕ} (hp : i ≤ p) (hq : i ≤ q) :
    efMon m i p q =
      zlNormSq m ^ i * X (zLastVar m) ^ (p - i) * X (zcLastVar m) ^ (q - i) := by
  simp [efMon, hp, hq]

private theorem zlNormSq_mul_efMon (i p q : ℕ) :
    zlNormSq m * efMon m i p q = efMon m (i + 1) (p + 1) (q + 1) := by
  unfold efMon
  by_cases h : i ≤ p ∧ i ≤ q
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    rw [show p + 1 - (i + 1) = p - i by omega, show q + 1 - (i + 1) = q - i by omega]; ring
  · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero]

theorem pderiv_zLast_efMon (i p q : ℕ) :
    pderiv (zLastVar m) (efMon m i p q) = ((p - i : ℕ) : ℂ) • efMon m i (p - 1) q := by
  by_cases h : i ≤ p ∧ i ≤ q
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.1
    rw [efMon_of_le h.1 h.2, Nat.add_sub_cancel_left]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_zLast_zlNormSq,
      pderiv_X_self, pderiv_zLast_zcLast, smul_zero, zero_add, add_zero]
    rcases k with _ | k
    · simp
    · rw [efMon_of_le (by omega) h.2, show i + (k + 1) - 1 - i = k by omega]
      simp only [Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, smul_eq_mul, mul_one]
      ring
  · unfold efMon; rw [ite_eq_right h, ite_eq_right (by omega), map_zero, smul_zero]

theorem pderiv_zcLast_efMon (i p q : ℕ) :
    pderiv (zcLastVar m) (efMon m i p q) = ((q - i : ℕ) : ℂ) • efMon m i p (q - 1) := by
  by_cases h : i ≤ p ∧ i ≤ q
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.2
    rw [efMon_of_le h.1 h.2, Nat.add_sub_cancel_left]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_zcLast_zlNormSq,
      pderiv_X_self, pderiv_zcLast_zLast, smul_zero, add_zero]
    rcases k with _ | k
    · simp
    · rw [efMon_of_le h.1 (by omega), show i + (k + 1) - 1 - i = k by omega]
      simp only [Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, smul_eq_mul, mul_one]
      ring
  · unfold efMon; rw [ite_eq_right h, ite_eq_right (by omega), map_zero, smul_zero]

private theorem pderiv_zlVar_efMon_zero (j : Fin m) (p q : ℕ) : pderiv (zlVar m j) (efMon m 0 p q) = 0 := by
  rw [efMon_of_le (Nat.zero_le _) (Nat.zero_le _)]
  simp only [pow_zero, one_mul, Derivation.leibniz, Derivation.leibniz_pow, pderiv_zlVar_zLast, pderiv_zlVar_zcLast,
    smul_zero, add_zero]

private theorem pderiv_zlVar_efMon_succ (j : Fin m) (i p q : ℕ) :
    pderiv (zlVar m j) (efMon m (i + 1) (p + 1) (q + 1)) =
      ((i + 1 : ℕ) : ℂ) • (X (zlcVar m j) * efMon m i p q) := by
  by_cases h : i ≤ p ∧ i ≤ q
  · rw [efMon_of_le (by omega) (by omega), efMon_of_le h.1 h.2,
      show p + 1 - (i + 1) = p - i by omega, show q + 1 - (i + 1) = q - i by omega]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_zlVar_zlNormSq, pderiv_zlVar_zLast, pderiv_zlVar_zcLast,
      Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, smul_eq_mul]
    ring
  · unfold efMon
    rw [ite_eq_right (by omega), ite_eq_right h, map_zero, mul_zero, smul_zero]

private theorem pderiv_zlcVar_efMon_zero (j : Fin m) (p q : ℕ) : pderiv (zlcVar m j) (efMon m 0 p q) = 0 := by
  rw [efMon_of_le (Nat.zero_le _) (Nat.zero_le _)]
  simp only [pow_zero, one_mul, Derivation.leibniz, Derivation.leibniz_pow, pderiv_zlcVar_zLast, pderiv_zlcVar_zcLast,
    smul_zero, add_zero]

private theorem pderiv_zlcVar_efMon_succ (j : Fin m) (i p q : ℕ) :
    pderiv (zlcVar m j) (efMon m (i + 1) (p + 1) (q + 1)) =
      ((i + 1 : ℕ) : ℂ) • (X (zlVar m j) * efMon m i p q) := by
  by_cases h : i ≤ p ∧ i ≤ q
  · rw [efMon_of_le (by omega) (by omega), efMon_of_le h.1 h.2,
      show p + 1 - (i + 1) = p - i by omega, show q + 1 - (i + 1) = q - i by omega]
    simp only [Derivation.leibniz, Derivation.leibniz_pow, pderiv_zlcVar_zlNormSq, pderiv_zlcVar_zLast, pderiv_zlcVar_zcLast,
      Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul, nsmul_eq_mul, smul_eq_mul]
    ring
  · unfold efMon
    rw [ite_eq_right (by omega), ite_eq_right h, map_zero, mul_zero, smul_zero]

/-! ## The embedding factors -/

private theorem factorial_eq_succ_mul {x y : ℕ} (h : x = y + 1) : x.factorial = (y + 1) * y.factorial := by
  subst h; rfl

private theorem factorial_congr {x y : ℕ} (h : x = y) : x.factorial = y.factorial := by rw [h]

theorem efMon_eq_zero_of_not {i p q : ℕ} (h : ¬(i ≤ p ∧ i ≤ q)) : efMon m i p q = 0 := by
  unfold efMon; rw [ite_eq_right h]

/-- A combination of the monomials `efMon i p q` with coefficients vanishing for `i ≤ p, q`. -/
private theorem sum_efMon_eq_zero {N p q : ℕ} (t : ℕ → ℂ) (ht : ∀ i, i ≤ p → i ≤ q → t i = 0) :
    ∑ i ∈ Finset.range N, C (t i) * efMon m i p q = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases h : i ≤ p ∧ i ≤ q
  · rw [ht i h.1 h.2, map_zero, zero_mul]
  · rw [efMon_eq_zero_of_not h, mul_zero]

open Nat in
/-- The coefficient of `|z̲|^{2i} z_n^{α−i} (z_nᶜ)^{β−i}` in `F^{m+1}_{c+α,d+β,c,d}`:
`(−1)ⁱ (c + α)! (d + β)! (c + d + m − 1)! / (c! d! i! (α − i)! (β − i)! (c + d + m − 1 + i)!)`. -/
def efCoef (m c d α β i : ℕ) : ℂ :=
  (-1) ^ i * ((c + α)! * (d + β)! * (c + d + m - 1)! : ℕ) /
    ((c ! * d ! * i ! * (α - i)! * (β - i)! * (c + d + m - 1 + i)! : ℕ) : ℂ)

/-- **The embedding factor** `F^{m+1}_{c+α,d+β,c,d}`, in the parameters `α = a − c`, `β = b − d`. -/
def embF (m c d α β : ℕ) : HZPoly (m + 1) :=
  ∑ i ∈ Finset.range (α + 1), C (efCoef m c d α β i) * efMon m i α β

/-- **The embedding factor** `F^n_{a,b,c,d}`, `n = m + 1`, `0` unless `c ≤ a` and `d ≤ b`. -/
def embFactor (m a b c d : ℕ) : HZPoly (m + 1) :=
  if c ≤ a ∧ d ≤ b then embF m c d (a - c) (b - d) else 0

theorem embFactor_add (m c d α β : ℕ) : embFactor m (c + α) (d + β) c d = embF m c d α β := by
  simp [embFactor]

theorem embFactor_of_lt_left {m a b c d : ℕ} (h : a < c) : embFactor m a b c d = 0 := by
  simp [embFactor]; omega

theorem embFactor_of_lt_right {m a b c d : ℕ} (h : b < d) : embFactor m a b c d = 0 := by
  simp [embFactor]; omega

/-- The sum defining `embF` may run over any range containing `0, …, α`. -/
theorem embF_eq_sum {m c d α β N : ℕ} (hN : α + 1 ≤ N) :
    embF m c d α β = ∑ i ∈ Finset.range N, C (efCoef m c d α β i) * efMon m i α β := by
  unfold embF
  refine Finset.sum_subset (Finset.range_subset_range.2 hN) fun i _ hi => ?_
  rw [efMon_of_lt_left (by simp at hi; omega), mul_zero]

/-- **`F^n_{a,b,a,b} = 1`**. -/
theorem embF_zero_zero (m c d : ℕ) : embF m c d 0 0 = 1 := by
  have h : efCoef m c d 0 0 0 = 1 := by
    simp only [efCoef]; push_cast; field_simp; simp [Nat.factorial_ne_zero]
  rw [embF, Finset.sum_range_one, efMon_of_le le_rfl le_rfl, h]
  simp

private theorem pderiv_C_mul_efMon (v : Fin (m + 1 + (m + 1))) (x : ℂ) (i p q : ℕ) :
    pderiv v (C x * efMon m i p q) = C x * pderiv v (efMon m i p q) := by
  rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]

private theorem efCoef_zLast {c d α β i : ℕ} (hi : i ≤ α) :
    efCoef m c d (α + 1) β i * ((α + 1 - i : ℕ) : ℂ) =
      ((c + α + 1 : ℕ) : ℂ) * efCoef m c d α β i := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [efCoef, show i + u + 1 - i = u + 1 by omega, Nat.add_sub_cancel_left]
  rw [show (c + (i + u + 1)).factorial = (c + (i + u) + 1) * (c + (i + u)).factorial from
    Nat.factorial_succ _, Nat.factorial_succ u]
  push_cast
  have h1 : ((c + (i + u)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (u.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  generalize ((c + (i + u)).factorial : ℂ) = A at *
  generalize (u.factorial : ℂ) = B at *
  field_simp

/-- **[BDeSL15, (6)]**: `∂_{z_n} F^n_{a,b,c,d} = a F^n_{a−1,b,c,d}` for `a ≥ c + 1`. -/
private theorem pderiv_zLast_embF (c d α β : ℕ) :
    pderiv (zLastVar m) (embF m c d (α + 1) β) = ((c + α + 1 : ℕ) : ℂ) • embF m c d α β := by
  rw [embF, embF_eq_sum (N := α + 1 + 1) (by omega), map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pderiv_C_mul_efMon, pderiv_zLast_efMon, Nat.add_sub_cancel]
  by_cases h : i ≤ α ∧ i ≤ β
  · simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    rw [efCoef_zLast h.1]
  · have h0 : efMon m i α β = 0 := by unfold efMon; rw [ite_eq_right h]
    simp [h0]

private theorem efCoef_zcLast {c d α β i : ℕ} (hi : i ≤ β) :
    efCoef m c d α (β + 1) i * ((β + 1 - i : ℕ) : ℂ) =
      ((d + β + 1 : ℕ) : ℂ) * efCoef m c d α β i := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [efCoef, show i + u + 1 - i = u + 1 by omega, Nat.add_sub_cancel_left]
  rw [show (d + (i + u + 1)).factorial = (d + (i + u) + 1) * (d + (i + u)).factorial from
    Nat.factorial_succ _, Nat.factorial_succ u]
  push_cast
  have h1 : ((d + (i + u)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (u.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  generalize ((d + (i + u)).factorial : ℂ) = A at *
  generalize (u.factorial : ℂ) = B at *
  field_simp

/-- **[BDeSL15, (7)]**: `∂_{z_nᶜ} F^n_{a,b,c,d} = b F^n_{a,b−1,c,d}` for `b ≥ d + 1`. -/
private theorem pderiv_zcLast_embF (c d α β : ℕ) :
    pderiv (zcLastVar m) (embF m c d α (β + 1)) = ((d + β + 1 : ℕ) : ℂ) • embF m c d α β := by
  rw [embF, embF_eq_sum (N := α + 1) le_rfl, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pderiv_C_mul_efMon, pderiv_zcLast_efMon, Nat.add_sub_cancel]
  by_cases h : i ≤ α ∧ i ≤ β
  · simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]
    rw [efCoef_zcLast h.2]
  · simp [efMon_eq_zero_of_not h]

/-- `∂_{z_n} F^n_{a,b,a,d} = 0`. -/
private theorem pderiv_zLast_embF_zero (c d β : ℕ) : pderiv (zLastVar m) (embF m c d 0 β) = 0 := by
  simp [embF, pderiv_zLast_efMon]

/-- `∂_{z_nᶜ} F^n_{a,b,c,b} = 0`. -/
private theorem pderiv_zcLast_embF_zero (c d α : ℕ) : pderiv (zcLastVar m) (embF m c d α 0) = 0 := by
  rw [embF, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [pderiv_C_mul_efMon, pderiv_zcLast_efMon]
  rcases i with _ | i
  · simp
  · simp

private theorem efCoef_zl {c d α β i : ℕ} (hm : 1 ≤ m) (hi : i ≤ α) (hi' : i ≤ β) :
    efCoef m c d (α + 1) (β + 1) (i + 1) * ((i + 1 : ℕ) : ℂ) =
      -(((d + β + 1 : ℕ) : ℂ) * ((c + 1 : ℕ) : ℂ) / ((c + d + m : ℕ) : ℂ)) *
        efCoef m (c + 1) d α β i := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hi'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  simp only [efCoef, show i + u + 1 - (i + 1) = u by omega, show i + v + 1 - (i + 1) = v by omega,
    Nat.add_sub_cancel_left]
  rw [factorial_congr (show c + (i + u + 1) = c + 1 + (i + u) by omega),
    factorial_eq_succ_mul (show d + (i + v + 1) = d + (i + v) + 1 by omega),
    factorial_congr (show c + d + (1 + k) - 1 + (i + 1) = c + d + k + i + 1 by omega),
    factorial_congr (show c + 1 + d + (1 + k) - 1 + i = c + d + k + i + 1 by omega),
    factorial_eq_succ_mul (show c + 1 + d + (1 + k) - 1 = c + d + k + 1 by omega),
    factorial_congr (show c + d + (1 + k) - 1 = c + d + k by omega),
    Nat.factorial_succ c, Nat.factorial_succ i]
  have h0 := Nat.factorial_pos (c + 1 + (i + u))
  generalize (c + 1 + (i + u)).factorial = N0 at *
  have h1 := Nat.factorial_pos (d + (i + v))
  generalize (d + (i + v)).factorial = N1 at *
  have h2 := Nat.factorial_pos (c + d + k + i + 1)
  generalize (c + d + k + i + 1).factorial = N2 at *
  have h3 := Nat.factorial_pos (c + d + k)
  generalize (c + d + k).factorial = N3 at *
  have h4 := Nat.factorial_pos c
  generalize c.factorial = N4 at *
  have h5 := Nat.factorial_pos d
  generalize d.factorial = N5 at *
  have h6 := Nat.factorial_pos i
  generalize i.factorial = N6 at *
  have h7 := Nat.factorial_pos u
  generalize u.factorial = N7 at *
  have h8 := Nat.factorial_pos v
  generalize v.factorial = N8 at *
  push_cast
  have h0' : (N0 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  have h1' : (N1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h1.ne'
  have h2' : (N2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h2.ne'
  have h3' : (N3 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h3.ne'
  have h4' : (N4 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h4.ne'
  have h5' : (N5 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h5.ne'
  have h6' : (N6 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h6.ne'
  have h7' : (N7 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h7.ne'
  have h8' : (N8 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h8.ne'
  have h10 : ((c : ℂ) + d + (1 + k)) ≠ 0 := by norm_cast; omega
  field_simp
  ring

theorem efCoef_succ_c (k c d α β i : ℕ) :
    efCoef (k + 1) (c + 1) d α β i = efCoef (k + 1) c d α β i *
      (((c : ℂ) + α + 1) * ((c : ℂ) + d + k + 1)) / (((c : ℂ) + 1) * ((c : ℂ) + d + k + 1 + i)) := by
  simp only [efCoef]
  rw [factorial_eq_succ_mul (show c + 1 + α = c + α + 1 by omega), Nat.factorial_succ c,
    factorial_eq_succ_mul (show c + 1 + d + (k + 1) - 1 = c + d + k + 1 by omega),
    factorial_congr (show c + d + (k + 1) - 1 = c + d + k by omega),
    factorial_eq_succ_mul (show c + 1 + d + (k + 1) - 1 + i = c + d + k + i + 1 by omega),
    factorial_congr (show c + d + (k + 1) - 1 + i = c + d + k + i by omega)]
  have p0 := Nat.factorial_pos (c + α)
  have p1 := Nat.factorial_pos (d + β)
  have p2 := Nat.factorial_pos (c + d + k)
  have p3 := Nat.factorial_pos (c + d + k + i)
  have p4 := Nat.factorial_pos c
  have p5 := Nat.factorial_pos d
  have p6 := Nat.factorial_pos i
  have p7 := Nat.factorial_pos (α - i)
  have p8 := Nat.factorial_pos (β - i)
  generalize (c + α).factorial = A1 at *
  generalize (d + β).factorial = A2 at *
  generalize (c + d + k).factorial = A3 at *
  generalize (c + d + k + i).factorial = A4 at *
  generalize c.factorial = A5 at *
  generalize d.factorial = A6 at *
  generalize i.factorial = A7 at *
  generalize (α - i).factorial = A8 at *
  generalize (β - i).factorial = A9 at *
  have q0 : (A1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
  have q1 : (A2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p1.ne'
  have q2 : (A3 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p2.ne'
  have q3 : (A4 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p3.ne'
  have q4 : (A5 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p4.ne'
  have q5 : (A6 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p5.ne'
  have q6 : (A7 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p6.ne'
  have q7 : (A8 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p7.ne'
  have q8 : (A9 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p8.ne'
  have : ((c : ℂ) + 1) ≠ 0 := by exact_mod_cast (show c + 1 ≠ 0 by omega)
  have : ((c : ℂ) + d + k + 1 + i) ≠ 0 := by exact_mod_cast (show c + d + k + 1 + i ≠ 0 by omega)
  have : ((c : ℂ) + d + k + i + 1) ≠ 0 := by exact_mod_cast (show c + d + k + i + 1 ≠ 0 by omega)
  have : ((c : ℂ) + d + k + 1) ≠ 0 := by exact_mod_cast (show c + d + k + 1 ≠ 0 by omega)
  push_cast
  field_simp
  ring

private theorem efCoef_symm (m c d α β i : ℕ) : efCoef m c d α β i = efCoef m d c β α i := by
  simp only [efCoef, show d + c = c + d by ring]
  congr 2 <;> ring_nf

theorem efCoef_succ_d (k c d α β i : ℕ) :
    efCoef (k + 1) c (d + 1) α β i = efCoef (k + 1) c d α β i *
      (((d : ℂ) + β + 1) * ((c : ℂ) + d + k + 1)) / (((d : ℂ) + 1) * ((c : ℂ) + d + k + 1 + i)) := by
  rw [efCoef_symm, efCoef_succ_c, efCoef_symm]
  ring

theorem efCoef_succ_i (k c d α β i : ℕ) :
    efCoef (k + 1) c d (α + 1) (β + 1) (i + 1) = -(efCoef (k + 1) c d α β i *
      (((c : ℂ) + α + 1) * ((d : ℂ) + β + 1)) / (((i : ℂ) + 1) * ((c : ℂ) + d + k + i + 1))) := by
  simp only [efCoef, show α + 1 - (i + 1) = α - i by omega, show β + 1 - (i + 1) = β - i by omega]
  rw [factorial_eq_succ_mul (show c + (α + 1) = c + α + 1 by omega),
    factorial_eq_succ_mul (show d + (β + 1) = d + β + 1 by omega), Nat.factorial_succ i,
    factorial_congr (show c + d + (k + 1) - 1 = c + d + k by omega),
    factorial_eq_succ_mul (show c + d + (k + 1) - 1 + (i + 1) = c + d + k + i + 1 by omega),
    factorial_congr (show c + d + (k + 1) - 1 + i = c + d + k + i by omega)]
  have p0 := Nat.factorial_pos (c + α)
  have p1 := Nat.factorial_pos (d + β)
  have p2 := Nat.factorial_pos (c + d + k)
  have p3 := Nat.factorial_pos (c + d + k + i)
  have p4 := Nat.factorial_pos c
  have p5 := Nat.factorial_pos d
  have p6 := Nat.factorial_pos i
  have p7 := Nat.factorial_pos (α - i)
  have p8 := Nat.factorial_pos (β - i)
  generalize (c + α).factorial = A1 at *
  generalize (d + β).factorial = A2 at *
  generalize (c + d + k).factorial = A3 at *
  generalize (c + d + k + i).factorial = A4 at *
  generalize c.factorial = A5 at *
  generalize d.factorial = A6 at *
  generalize i.factorial = A7 at *
  generalize (α - i).factorial = A8 at *
  generalize (β - i).factorial = A9 at *
  have q0 : (A1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p0.ne'
  have q1 : (A2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p1.ne'
  have q2 : (A3 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p2.ne'
  have q3 : (A4 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p3.ne'
  have q4 : (A5 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p4.ne'
  have q5 : (A6 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p5.ne'
  have q6 : (A7 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p6.ne'
  have q7 : (A8 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p7.ne'
  have q8 : (A9 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 p8.ne'
  have : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast (show i + 1 ≠ 0 by omega)
  have : ((c : ℂ) + d + k + i + 1) ≠ 0 := by exact_mod_cast (show c + d + k + i + 1 ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- The coefficient form of (8): `(c + α + 1) t − (c + 1) t' + Q t'' = 0` at `i + 1`. -/
private theorem efCoef_identity_one_succ (k c d α β i : ℕ) :
    ((c + α + 2 : ℕ) : ℂ) * efCoef (k + 1) c d (α + 1) (β + 1) (i + 1) -
      ((c + 1 : ℕ) : ℂ) * efCoef (k + 1) (c + 1) d (α + 1) (β + 1) (i + 1) +
      ((c + α + 2 : ℕ) : ℂ) * ((c + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) /
          (((c + d + k + 1 : ℕ) : ℂ) * ((c + d + k + 2 : ℕ) : ℂ)) *
        efCoef (k + 1) (c + 1) (d + 1) α β i = 0 := by
  rw [efCoef_succ_c, efCoef_succ_d, efCoef_succ_c, efCoef_succ_i]
  have : ((c : ℂ) + 1) ≠ 0 := by exact_mod_cast (show c + 1 ≠ 0 by omega)
  have : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast (show d + 1 ≠ 0 by omega)
  have : ((i : ℂ) + 1) ≠ 0 := by exact_mod_cast (show i + 1 ≠ 0 by omega)
  have : ((c : ℂ) + d + k + 1) ≠ 0 := by exact_mod_cast (show c + d + k + 1 ≠ 0 by omega)
  have : ((c : ℂ) + d + k + 2) ≠ 0 := by exact_mod_cast (show c + d + k + 2 ≠ 0 by omega)
  have : ((c : ℂ) + d + k + 1 + (i + 1)) ≠ 0 := by
    exact_mod_cast (show c + d + k + 1 + (i + 1) ≠ 0 by omega)
  have : ((c : ℂ) + d + k + i + 1) ≠ 0 := by exact_mod_cast (show c + d + k + i + 1 ≠ 0 by omega)
  have : ((c : ℂ) + 1 + d + k + 1 + i) ≠ 0 := by
    exact_mod_cast (show c + 1 + d + k + 1 + i ≠ 0 by omega)
  have : ((c : ℂ) + d + k + 1 + i) ≠ 0 := by exact_mod_cast (show c + d + k + 1 + i ≠ 0 by omega)
  push_cast
  field_simp
  ring

/-- The coefficient form of (8) at `i = 0`. -/
private theorem efCoef_identity_one_zero (k c d α β : ℕ) :
    ((c + α + 1 : ℕ) : ℂ) * efCoef (k + 1) c d α β 0 -
      ((c + 1 : ℕ) : ℂ) * efCoef (k + 1) (c + 1) d α β 0 = 0 := by
  rw [efCoef_succ_c]
  have : ((c : ℂ) + 1) ≠ 0 := by exact_mod_cast (show c + 1 ≠ 0 by omega)
  have : ((c : ℂ) + d + k + 1) ≠ 0 := by exact_mod_cast (show c + d + k + 1 ≠ 0 by omega)
  push_cast
  simp only [add_zero]
  field_simp
  ring

/-- The coefficient form of (10). -/
private theorem efCoef_identity_three (k c d α β i : ℕ) :
    ((d + β + 1 : ℕ) : ℂ) * ((c + 1 : ℕ) : ℂ) * efCoef (k + 1) (c + 1) d α β i -
      ((c + α + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) * efCoef (k + 1) c (d + 1) α β i = 0 := by
  rw [efCoef_succ_c, efCoef_succ_d]
  have : ((c : ℂ) + 1) ≠ 0 := by exact_mod_cast (show c + 1 ≠ 0 by omega)
  have : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast (show d + 1 ≠ 0 by omega)
  have : ((c : ℂ) + d + k + 1 + i) ≠ 0 := by exact_mod_cast (show c + d + k + 1 + i ≠ 0 by omega)
  push_cast
  field_simp
  ring

private theorem smul_sum_C_mul_efMon (x : ℂ) (N p q : ℕ) (t : ℕ → ℂ) :
    x • ∑ i ∈ Finset.range N, C (t i) * efMon m i p q =
      ∑ i ∈ Finset.range N, C (x * t i) * efMon m i p q := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul]

private theorem sum_C_mul_efMon_sub (N p q : ℕ) (t t' : ℕ → ℂ) :
    ∑ i ∈ Finset.range N, C (t i) * efMon m i p q - ∑ i ∈ Finset.range N, C (t' i) * efMon m i p q =
      ∑ i ∈ Finset.range N, C (t i - t' i) * efMon m i p q := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, sub_mul]

private theorem sum_C_mul_efMon_add (N p q : ℕ) (t t' : ℕ → ℂ) :
    ∑ i ∈ Finset.range N, C (t i) * efMon m i p q + ∑ i ∈ Finset.range N, C (t' i) * efMon m i p q =
      ∑ i ∈ Finset.range N, C (t i + t' i) * efMon m i p q := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, add_mul]

/-- `|z̲|² F` as a combination of the monomials of bidegree one higher. -/
private theorem zlNormSq_mul_embF (c d α β : ℕ) :
    zlNormSq m * embF m c d α β = ∑ i ∈ Finset.range (α + 1 + 1),
      C (if i = 0 then 0 else efCoef m c d α β (i - 1)) * efMon m i (α + 1) (β + 1) := by
  rw [embF, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [ite_true, map_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, zlNormSq_mul_efMon]

private theorem embFactor_succ_succ (m c d α β : ℕ) :
    embFactor m (c + (α + 1)) (d + (β + 1)) (c + 1) (d + 1) = embF m (c + 1) (d + 1) α β := by
  rw [show c + (α + 1) = c + 1 + α by ring, show d + (β + 1) = d + 1 + β by ring, embFactor_add]

/-- **[BDeSL15, (8)]**, in the parameters `a = c + α + 1`, `b = d + β`:
`a F_{a−1,b,c,d} − (c + 1) F_{a,b,c+1,d} + a(c+1)(d+1)/((c+d+n−1)(c+d+n)) |z̲|² F_{a−1,b,c+1,d+1} = 0`. -/
theorem embF_identity_one (k c d α β : ℕ) :
    ((c + α + 1 : ℕ) : ℂ) • embF (k + 1) c d α β -
        ((c + 1 : ℕ) : ℂ) • embF (k + 1) (c + 1) d α β +
      (((c + α + 1 : ℕ) : ℂ) * ((c + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) /
          (((c + d + k + 1 : ℕ) : ℂ) * ((c + d + k + 2 : ℕ) : ℂ))) •
        (zlNormSq (k + 1) * embFactor (k + 1) (c + α) (d + β) (c + 1) (d + 1)) = 0 := by
  rcases α with _ | α <;> rcases β with _ | β
  · rw [embFactor_of_lt_left (by omega), mul_zero, smul_zero, add_zero,
      embF, embF, smul_sum_C_mul_efMon, smul_sum_C_mul_efMon, sum_C_mul_efMon_sub]
    refine sum_efMon_eq_zero _ fun i hi hi' => ?_
    obtain rfl : i = 0 := by omega
    exact efCoef_identity_one_zero k c d 0 0
  · rw [embFactor_of_lt_left (by omega), mul_zero, smul_zero, add_zero,
      embF, embF, smul_sum_C_mul_efMon, smul_sum_C_mul_efMon, sum_C_mul_efMon_sub]
    refine sum_efMon_eq_zero _ fun i hi hi' => ?_
    obtain rfl : i = 0 := by omega
    exact efCoef_identity_one_zero k c d 0 (β + 1)
  · rw [embFactor_of_lt_right (by omega), mul_zero, smul_zero, add_zero,
      embF, embF, smul_sum_C_mul_efMon, smul_sum_C_mul_efMon, sum_C_mul_efMon_sub]
    refine sum_efMon_eq_zero _ fun i hi hi' => ?_
    obtain rfl : i = 0 := by omega
    exact efCoef_identity_one_zero k c d (α + 1) 0
  · rw [embFactor_succ_succ, zlNormSq_mul_embF, embF_eq_sum (N := α + 1 + 1) le_rfl,
      embF_eq_sum (N := α + 1 + 1) le_rfl, smul_sum_C_mul_efMon, smul_sum_C_mul_efMon,
      smul_sum_C_mul_efMon, sum_C_mul_efMon_sub, sum_C_mul_efMon_add]
    refine sum_efMon_eq_zero _ fun i _ _ => ?_
    rcases i with _ | i
    · simpa using efCoef_identity_one_zero k c d (α + 1) (β + 1)
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have h := efCoef_identity_one_succ k c d α β i
      rw [show c + (α + 1) + 1 = c + α + 2 by ring]
      linear_combination h

/-- **[BDeSL15, (9)]**, in the parameters `a = c + α`, `b = d + β + 1`:
`b F_{a,b−1,c,d} − (d + 1) F_{a,b,c,d+1} + b(c+1)(d+1)/((c+d+n−1)(c+d+n)) |z̲|² F_{a,b−1,c+1,d+1} = 0`. -/
theorem embF_identity_two (k c d α β : ℕ) :
    ((d + β + 1 : ℕ) : ℂ) • embF (k + 1) c d α β -
        ((d + 1 : ℕ) : ℂ) • embF (k + 1) c (d + 1) α β +
      (((d + β + 1 : ℕ) : ℂ) * ((c + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) /
          (((c + d + k + 1 : ℕ) : ℂ) * ((c + d + k + 2 : ℕ) : ℂ))) •
        (zlNormSq (k + 1) * embFactor (k + 1) (c + α) (d + β) (c + 1) (d + 1)) = 0 := by
  rcases α with _ | α <;> rcases β with _ | β
  · rw [embFactor_of_lt_left (by omega), mul_zero, smul_zero, add_zero,
      embF, embF, smul_sum_C_mul_efMon, smul_sum_C_mul_efMon, sum_C_mul_efMon_sub]
    refine sum_efMon_eq_zero _ fun i hi hi' => ?_
    obtain rfl : i = 0 := by omega
    rw [efCoef_symm, efCoef_symm (c := c)]
    exact efCoef_identity_one_zero k d c 0 0
  · rw [embFactor_of_lt_left (by omega), mul_zero, smul_zero, add_zero,
      embF, embF, smul_sum_C_mul_efMon, smul_sum_C_mul_efMon, sum_C_mul_efMon_sub]
    refine sum_efMon_eq_zero _ fun i hi hi' => ?_
    obtain rfl : i = 0 := by omega
    rw [efCoef_symm, efCoef_symm (c := c)]
    exact efCoef_identity_one_zero k d c (β + 1) 0
  · rw [embFactor_of_lt_right (by omega), mul_zero, smul_zero, add_zero,
      embF, embF, smul_sum_C_mul_efMon, smul_sum_C_mul_efMon, sum_C_mul_efMon_sub]
    refine sum_efMon_eq_zero _ fun i hi hi' => ?_
    obtain rfl : i = 0 := by omega
    rw [efCoef_symm, efCoef_symm (c := c)]
    exact efCoef_identity_one_zero k d c 0 (α + 1)
  · rw [embFactor_succ_succ, zlNormSq_mul_embF, embF_eq_sum (N := α + 1 + 1) le_rfl,
      embF_eq_sum (N := α + 1 + 1) le_rfl, smul_sum_C_mul_efMon, smul_sum_C_mul_efMon,
      smul_sum_C_mul_efMon, sum_C_mul_efMon_sub, sum_C_mul_efMon_add]
    refine sum_efMon_eq_zero _ fun i _ _ => ?_
    rcases i with _ | i
    · simp only [ite_true, mul_zero, add_zero]
      rw [efCoef_symm, efCoef_symm (c := c)]
      exact efCoef_identity_one_zero k d c (β + 1) (α + 1)
    · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
      have h := efCoef_identity_one_succ k d c β α i
      rw [efCoef_symm, efCoef_symm (c := c), efCoef_symm (c := c + 1)]
      rw [show d + (β + 1) + 1 = d + β + 2 by ring]
      push_cast at h ⊢
      linear_combination h

/-- **[BDeSL15, (10)]**, in the parameters `a = c + α + 1`, `b = d + β + 1`:
`b(c + 1) F_{a,b−1,c+1,d} − a(d + 1) F_{a−1,b,c,d+1} = 0`. -/
theorem embF_identity_three (k c d α β : ℕ) :
    (((d + β + 1 : ℕ) : ℂ) * ((c + 1 : ℕ) : ℂ)) • embF (k + 1) (c + 1) d α β -
      (((c + α + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ)) • embF (k + 1) c (d + 1) α β = 0 := by
  rw [embF, embF, smul_sum_C_mul_efMon, smul_sum_C_mul_efMon, sum_C_mul_efMon_sub]
  refine sum_efMon_eq_zero _ fun i _ _ => ?_
  exact efCoef_identity_three k c d α β i

private theorem efCoef_zlc {c d α β i : ℕ} (hm : 1 ≤ m) (hi : i ≤ α) (hi' : i ≤ β) :
    efCoef m c d (α + 1) (β + 1) (i + 1) * ((i + 1 : ℕ) : ℂ) =
      -(((c + α + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) / ((c + d + m : ℕ) : ℂ)) *
        efCoef m c (d + 1) α β i := by
  rw [efCoef_symm, efCoef_zl hm hi' hi, efCoef_symm (c := d + 1)]
  push_cast
  ring

/-- **[BDeSL15, (4)]**: `∂_{zⱼ} F^n_{a,b,c,d} = −b(c + 1)/(c + d + n − 1) zⱼᶜ F^n_{a,b−1,c+1,d}`,
`j < n`, for `a ≥ c + 1`, `b ≥ d + 1`. -/
private theorem pderiv_zlVar_embF (hm : 1 ≤ m) (j : Fin m) (c d α β : ℕ) :
    pderiv (zlVar m j) (embF m c d (α + 1) (β + 1)) =
      (-(((d + β + 1 : ℕ) : ℂ) * ((c + 1 : ℕ) : ℂ) / ((c + d + m : ℕ) : ℂ))) •
        (X (zlcVar m j) * embF m (c + 1) d α β) := by
  rw [embF, Finset.sum_range_succ', map_add, map_sum, pderiv_C_mul_efMon, pderiv_zlVar_efMon_zero,
    mul_zero, add_zero, embF, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_C_mul_efMon, pderiv_zlVar_efMon_succ]
  by_cases h : i ≤ α ∧ i ≤ β
  · have e := efCoef_zl (m := m) (c := c) (d := d) hm h.1 h.2
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [show C (efCoef m c d (α + 1) (β + 1) (i + 1)) * (C ((i + 1 : ℕ) : ℂ) *
        (X (zlcVar m j) * efMon m i α β)) =
        C (efCoef m c d (α + 1) (β + 1) (i + 1) * ((i + 1 : ℕ) : ℂ)) *
        (X (zlcVar m j) * efMon m i α β) by rw [map_mul]; ring, e, map_mul]
    ring
  · simp [efMon_eq_zero_of_not h]

/-- **[BDeSL15, (5)]**: `∂_{zⱼᶜ} F^n_{a,b,c,d} = −a(d + 1)/(c + d + n − 1) zⱼ F^n_{a−1,b,c,d+1}`,
`j < n`, for `a ≥ c + 1`, `b ≥ d + 1`. -/
private theorem pderiv_zlcVar_embF (hm : 1 ≤ m) (j : Fin m) (c d α β : ℕ) :
    pderiv (zlcVar m j) (embF m c d (α + 1) (β + 1)) =
      (-(((c + α + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) / ((c + d + m : ℕ) : ℂ))) •
        (X (zlVar m j) * embF m c (d + 1) α β) := by
  rw [embF, Finset.sum_range_succ', map_add, map_sum, pderiv_C_mul_efMon, pderiv_zlcVar_efMon_zero,
    mul_zero, add_zero, embF, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_C_mul_efMon, pderiv_zlcVar_efMon_succ]
  by_cases h : i ≤ α ∧ i ≤ β
  · have e := efCoef_zlc (m := m) (c := c) (d := d) hm h.1 h.2
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [show C (efCoef m c d (α + 1) (β + 1) (i + 1)) * (C ((i + 1 : ℕ) : ℂ) *
        (X (zlVar m j) * efMon m i α β)) =
        C (efCoef m c d (α + 1) (β + 1) (i + 1) * ((i + 1 : ℕ) : ℂ)) *
        (X (zlVar m j) * efMon m i α β) by rw [map_mul]; ring, e, map_mul]
    ring
  · simp [efMon_eq_zero_of_not h]

/-- `∂_{zⱼ} F^n_{a,b,c,d} = 0` for `a = c`. -/
private theorem pderiv_zlVar_embF_left (j : Fin m) (c d β : ℕ) :
    pderiv (zlVar m j) (embF m c d 0 β) = 0 := by
  rw [embF, Finset.sum_range_one, pderiv_C_mul_efMon, pderiv_zlVar_efMon_zero, mul_zero]

/-- `∂_{zⱼᶜ} F^n_{a,b,c,d} = 0` for `a = c`. -/
private theorem pderiv_zlcVar_embF_left (j : Fin m) (c d β : ℕ) :
    pderiv (zlcVar m j) (embF m c d 0 β) = 0 := by
  rw [embF, Finset.sum_range_one, pderiv_C_mul_efMon, pderiv_zlcVar_efMon_zero, mul_zero]

/-- `∂_{zⱼ} F^n_{a,b,c,d} = 0` for `b = d`. -/
private theorem pderiv_zlVar_embF_right (j : Fin m) (c d α : ℕ) :
    pderiv (zlVar m j) (embF m c d α 0) = 0 := by
  rw [embF, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with _ | i
  · rw [pderiv_C_mul_efMon, pderiv_zlVar_efMon_zero, mul_zero]
  · rw [efMon_of_lt_right (by omega), mul_zero, map_zero]

/-- `∂_{zⱼᶜ} F^n_{a,b,c,d} = 0` for `b = d`. -/
private theorem pderiv_zlcVar_embF_right (j : Fin m) (c d α : ℕ) :
    pderiv (zlcVar m j) (embF m c d α 0) = 0 := by
  rw [embF, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases i with _ | i
  · rw [pderiv_C_mul_efMon, pderiv_zlcVar_efMon_zero, mul_zero]
  · rw [efMon_of_lt_right (by omega), mul_zero, map_zero]

/-! ## Harmonicity of `F^n_{a,b,c,d} h` -/

/-- The polynomials in `(z₁, …, z_{n−1})` among those in `(z₁, …, z_n)`. -/
def liftZ (m : ℕ) : HZPoly m →ₐ[ℂ] HZPoly (m + 1) := rename (hckRestrictIdx m)

theorem hckRestrictIdx_castAdd (j : Fin m) : hckRestrictIdx m (Fin.castAdd m j) = zlVar m j := by
  rw [hckRestrictIdx, Fin.addCases_left]

theorem hckRestrictIdx_natAdd (j : Fin m) : hckRestrictIdx m (Fin.natAdd m j) = zlcVar m j := by
  rw [hckRestrictIdx, Fin.addCases_right]

theorem liftZ_X_castAdd (j : Fin m) : liftZ m (X (Fin.castAdd m j)) = X (zlVar m j) := by
  rw [liftZ, rename_X, hckRestrictIdx_castAdd]

theorem liftZ_X_natAdd (j : Fin m) : liftZ m (X (Fin.natAdd m j)) = X (zlcVar m j) := by
  rw [liftZ, rename_X, hckRestrictIdx_natAdd]

theorem pderiv_zlVar_liftZ (j : Fin m) (h : HZPoly m) :
    pderiv (zlVar m j) (liftZ m h) = liftZ m (pderiv (Fin.castAdd m j) h) := by
  rw [← hckRestrictIdx_castAdd, liftZ, pderiv_rename (hckRestrictIdx_injective m)]

theorem pderiv_zlcVar_liftZ (j : Fin m) (h : HZPoly m) :
    pderiv (zlcVar m j) (liftZ m h) = liftZ m (pderiv (Fin.natAdd m j) h) := by
  rw [← hckRestrictIdx_natAdd, liftZ, pderiv_rename (hckRestrictIdx_injective m)]

private theorem pderiv_liftZ_of_notMem {v : Fin (m + 1 + (m + 1))} (hv : v ∉ Set.range (hckRestrictIdx m))
    (h : HZPoly m) : pderiv v (liftZ m h) = 0 := by
  induction h using MvPolynomial.induction_on with
  | C a => simp [liftZ]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    rw [map_mul, Derivation.leibniz, hp]
    rw [liftZ, rename_X, pderiv_X_of_ne (show hckRestrictIdx m i ≠ v from fun h => hv ⟨i, h⟩)]
    simp

theorem zLastVar_notMem : zLastVar m ∉ Set.range (hckRestrictIdx m) := by
  rintro ⟨i, hi⟩
  induction i using Fin.addCases with
  | left j =>
    have := j.isLt
    rw [hckRestrictIdx, Fin.addCases_left] at hi
    simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_castSucc, Fin.val_last] at hi
    omega
  | right j =>
    have := j.isLt
    rw [hckRestrictIdx, Fin.addCases_right] at hi
    simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc, Fin.val_last] at hi
    omega

theorem zcLastVar_notMem : zcLastVar m ∉ Set.range (hckRestrictIdx m) := by
  rintro ⟨i, hi⟩
  induction i using Fin.addCases with
  | left j =>
    have := j.isLt
    rw [hckRestrictIdx, Fin.addCases_left] at hi
    simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc, Fin.val_last] at hi
    omega
  | right j =>
    have := j.isLt
    rw [hckRestrictIdx, Fin.addCases_right] at hi
    simp only [Fin.ext_iff, Fin.val_natAdd, Fin.val_castSucc, Fin.val_last] at hi
    omega

theorem pderiv_zLast_liftZ (h : HZPoly m) : pderiv (zLastVar m) (liftZ m h) = 0 :=
  pderiv_liftZ_of_notMem zLastVar_notMem h

theorem pderiv_zcLast_liftZ (h : HZPoly m) : pderiv (zcLastVar m) (liftZ m h) = 0 :=
  pderiv_liftZ_of_notMem zcLastVar_notMem h

private theorem sum_zlVar_pderiv_liftZ (h : HZPoly m) :
    ∑ j : Fin m, X (zlVar m j) * pderiv (zlVar m j) (liftZ m h) = liftZ m (hzEulerOp m h) := by
  simp only [hzEulerOp, LinearMap.sum_apply, mul_apply_eq_comp, zVarMul_apply, zVarDer_apply,
    map_sum, map_mul, pderiv_zlVar_liftZ, liftZ_X_castAdd]

private theorem sum_zlcVar_pderiv_liftZ (h : HZPoly m) :
    ∑ j : Fin m, X (zlcVar m j) * pderiv (zlcVar m j) (liftZ m h) =
      liftZ m (hzEulerDaggerOp m h) := by
  simp only [hzEulerDaggerOp, LinearMap.sum_apply, mul_apply_eq_comp, zVarMul_apply,
    zVarDer_apply, map_sum, map_mul, pderiv_zlcVar_liftZ, liftZ_X_natAdd]

private theorem sum_pderiv_pderiv_liftZ (h : HZPoly m) :
    ∑ j : Fin m, pderiv (zlcVar m j) (pderiv (zlVar m j) (liftZ m h)) = liftZ m (hzLapOp m h) := by
  simp only [hzLapOp, LinearMap.sum_apply, mul_apply_eq_comp, zVarDer_apply, map_sum,
    pderiv_zlVar_liftZ, pderiv_zlcVar_liftZ]

private theorem hzLapOp_succ (p : HZPoly (m + 1)) :
    hzLapOp (m + 1) p = ∑ j : Fin m, pderiv (zlcVar m j) (pderiv (zlVar m j) p) +
      pderiv (zcLastVar m) (pderiv (zLastVar m) p) := by
  simp only [hzLapOp, LinearMap.sum_apply, mul_apply_eq_comp, zVarDer_apply]
  rw [Fin.sum_univ_castSucc]

private theorem pderiv_pderiv_mul (u v : Fin (m + 1 + (m + 1))) (F L : HZPoly (m + 1)) :
    pderiv v (pderiv u (F * L)) = pderiv v (pderiv u F) * L + pderiv u F * pderiv v L +
      pderiv v F * pderiv u L + F * pderiv v (pderiv u L) := by
  simp only [Derivation.leibniz, smul_eq_mul, map_add]
  ring

/-- `∂_{zⱼᶜ} F^n_{a,b,c+1,d}` through `F^n_{a,b,c+1,d+1}` in the paper's indexing. -/
private theorem pderiv_zlcVar_embF_succ_c (hm : 1 ≤ m) (j : Fin m) (c d α β : ℕ) :
    pderiv (zlcVar m j) (embF m (c + 1) d α β) =
      (-(((c + α + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) / ((c + d + m + 1 : ℕ) : ℂ))) •
        (X (zlVar m j) * embFactor m (c + α) (d + β) (c + 1) (d + 1)) := by
  rcases α with _ | α
  · rw [pderiv_zlcVar_embF_left, embFactor_of_lt_left (by omega), mul_zero, smul_zero]
  rcases β with _ | β
  · rw [pderiv_zlcVar_embF_right, embFactor_of_lt_right (by omega), mul_zero, smul_zero]
  rw [pderiv_zlcVar_embF hm, embFactor_succ_succ]
  congr 3 <;> push_cast <;> ring

/-- **`F^n_{a,b,c,d} h` is harmonic** for `h` on `ℂ^{n−1}` harmonic of bidegree `(c, d)`. -/
theorem hzLapOp_embF_mul (k : ℕ) {c d : ℕ} {h : HZPoly (k + 1)}
    (hE : hzEulerOp (k + 1) h = (c : ℂ) • h) (hE' : hzEulerDaggerOp (k + 1) h = (d : ℂ) • h)
    (hL : hzLapOp (k + 1) h = 0) (α β : ℕ) :
    hzLapOp (k + 1 + 1) (embF (k + 1) c d α β * liftZ (k + 1) h) = 0 := by
  have hm : 1 ≤ k + 1 := by omega
  rw [hzLapOp_succ]
  simp only [pderiv_pderiv_mul, Finset.sum_add_distrib, pderiv_zLast_liftZ,
    pderiv_zcLast_liftZ, mul_zero, add_zero, ← Finset.mul_sum, sum_pderiv_pderiv_liftZ, hL,
    map_zero]
  rcases α with _ | α
  · simp only [pderiv_zlVar_embF_left, pderiv_zlcVar_embF_left, pderiv_zLast_embF_zero, map_zero,
      zero_mul, Finset.sum_const_zero, add_zero]
  rcases β with _ | β
  · simp only [pderiv_zlVar_embF_right, pderiv_zlcVar_embF_right, pderiv_zLast_embF,
      Derivation.map_smul, pderiv_zcLast_embF_zero, smul_zero, map_zero, zero_mul,
      Finset.sum_const_zero, add_zero]
  set κ1 : ℂ := -(((d + β + 1 : ℕ) : ℂ) * ((c + 1 : ℕ) : ℂ) / ((c + d + (k + 1) : ℕ) : ℂ))
  set κ2 : ℂ := -(((c + α + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) / ((c + d + (k + 1) : ℕ) : ℂ))
  set κ3 : ℂ := -(((c + α + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) / ((c + d + (k + 1) + 1 : ℕ) : ℂ))
  set L := liftZ (k + 1) h
  set G0 := embFactor (k + 1) (c + α) (d + β) (c + 1) (d + 1)
  have s1 : ∑ j : Fin (k + 1), pderiv (zlcVar (k + 1) j) (pderiv (zlVar (k + 1) j)
      (embF (k + 1) c d (α + 1) (β + 1))) * L =
      (κ1 • (((k + 1 : ℕ) : ℂ) • embF (k + 1) (c + 1) d α β + κ3 • (zlNormSq (k + 1) * G0))) * L := by
    rw [← Finset.sum_mul]
    congr 1
    simp only [pderiv_zlVar_embF hm, Derivation.map_smul, Derivation.leibniz, pderiv_X_self,
      pderiv_zlcVar_embF_succ_c hm, smul_eq_mul, mul_one, ← Finset.smul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hs : ∑ j : Fin (k + 1), X (zlcVar (k + 1) j) *
        (-(((c + α + 1 : ℕ) : ℂ) * ((d + 1 : ℕ) : ℂ) / ((c + d + (k + 1) + 1 : ℕ) : ℂ))) •
          (X (zlVar (k + 1) j) * embFactor (k + 1) (c + α) (d + β) (c + 1) (d + 1)) =
        κ3 • (zlNormSq (k + 1) * G0) := by
      simp only [zlNormSq, mul_smul_comm, ← Finset.smul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs, Nat.cast_smul_eq_nsmul]
    abel
  have s2 : ∑ j : Fin (k + 1), pderiv (zlVar (k + 1) j) (embF (k + 1) c d (α + 1) (β + 1)) *
      pderiv (zlcVar (k + 1) j) L = (κ1 * d) • embF (k + 1) (c + 1) d α β * L := by
    simp only [pderiv_zlVar_embF hm, smul_mul_assoc, ← Finset.smul_sum, mul_assoc,
      mul_left_comm (X _), ← Finset.mul_sum, sum_zlcVar_pderiv_liftZ, L, hE', map_smul, mul_smul,
      mul_smul_comm]
    rfl
  have s3 : ∑ j : Fin (k + 1), pderiv (zlcVar (k + 1) j) (embF (k + 1) c d (α + 1) (β + 1)) *
      pderiv (zlVar (k + 1) j) L = (κ2 * c) • embF (k + 1) c (d + 1) α β * L := by
    simp only [pderiv_zlcVar_embF hm, smul_mul_assoc, ← Finset.smul_sum, mul_assoc,
      mul_left_comm (X _), ← Finset.mul_sum, sum_zlVar_pderiv_liftZ, L, hE, map_smul, mul_smul,
      mul_smul_comm]
    rfl
  have s4 : pderiv (zcLastVar (k + 1)) (pderiv (zLastVar (k + 1))
      (embF (k + 1) c d (α + 1) (β + 1))) * L =
      ((((c + α + 1 : ℕ) : ℂ) * ((d + β + 1 : ℕ) : ℂ)) • embF (k + 1) c d α β) * L := by
    rw [pderiv_zLast_embF, Derivation.map_smul, pderiv_zcLast_embF, smul_smul]
  rw [s1, s2, s3, s4, ← add_mul, ← add_mul, ← add_mul]
  convert zero_mul L using 2
  have R9 := embF_identity_two k c d α β
  have R10 := embF_identity_three k c d α β
  linear_combination (norm := skip) (((c + α + 1 : ℕ) : ℂ)) • R9 -
    (((d + (k + 1) : ℕ) : ℂ) / ((c + d + (k + 1) : ℕ) : ℂ)) • R10
  have e1 : ((c + d + (k + 1) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show c + d + (k + 1) ≠ 0 by omega)
  have e2 : ((c + d + k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show c + d + k + 1 ≠ 0 by omega)
  have e3 : ((c + d + k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show c + d + k + 2 ≠ 0 by omega)
  have e4 : ((c + d + (k + 1) + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show c + d + (k + 1) + 1 ≠ 0 by omega)
  simp only [κ1, κ2, κ3]
  match_scalars <;> push_cast at e1 e2 e3 e4 ⊢ <;> field_simp <;> ring

/-! ## The paper's indexing `F^n_{a,b,c,d}`, `n = m + 1` -/

theorem embFactor_of_le {m a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) :
    embFactor m a b c d = embF m c d (a - c) (b - d) := by
  simp [embFactor, hc, hd]

/-- **`F^n_{a,b,a,b} = 1`**. -/
theorem embFactor_self (m a b : ℕ) : embFactor m a b a b = 1 := by
  rw [embFactor_of_le le_rfl le_rfl, Nat.sub_self, Nat.sub_self, embF_zero_zero]

/-- **(4)**: `∂_{zⱼ} F^n_{a,b,c,d} = −b(c + 1)/(c + d + n − 1) zⱼᶜ F^n_{a,b−1,c+1,d}`. -/
theorem pderiv_zlVar_embFactor (hm : 1 ≤ m) (j : Fin m) {a b c d : ℕ} (ha : c + 1 ≤ a)
    (hb : d + 1 ≤ b) :
    pderiv (zlVar m j) (embFactor m a b c d) =
      (-((b : ℂ) * (c + 1) / (c + d + (m + 1 : ℕ) - 1))) •
        (X (zlcVar m j) * embFactor m a (b - 1) (c + 1) d) := by
  obtain ⟨α, rfl⟩ := Nat.exists_eq_add_of_lt ha
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt hb
  rw [embFactor_of_le (by omega) (by omega), embFactor_of_le (by omega) (by omega),
    show c + α + 1 - c = α + 1 by omega, show d + β + 1 - d = β + 1 by omega,
    show c + α + 1 - (c + 1) = α by omega, show d + β + 1 - 1 - d = β by omega,
    pderiv_zlVar_embF hm]
  congr 2
  push_cast
  ring

/-- **(5)**: `∂_{zⱼᶜ} F^n_{a,b,c,d} = −a(d + 1)/(c + d + n − 1) zⱼ F^n_{a−1,b,c,d+1}`. -/
theorem pderiv_zlcVar_embFactor (hm : 1 ≤ m) (j : Fin m) {a b c d : ℕ} (ha : c + 1 ≤ a)
    (hb : d + 1 ≤ b) :
    pderiv (zlcVar m j) (embFactor m a b c d) =
      (-((a : ℂ) * (d + 1) / (c + d + (m + 1 : ℕ) - 1))) •
        (X (zlVar m j) * embFactor m (a - 1) b c (d + 1)) := by
  obtain ⟨α, rfl⟩ := Nat.exists_eq_add_of_lt ha
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt hb
  rw [embFactor_of_le (by omega) (by omega), embFactor_of_le (by omega) (by omega),
    show c + α + 1 - c = α + 1 by omega, show d + β + 1 - d = β + 1 by omega,
    show c + α + 1 - 1 - c = α by omega, show d + β + 1 - (d + 1) = β by omega,
    pderiv_zlcVar_embF hm]
  congr 2
  push_cast
  ring

/-- `∂_{zⱼ} F^n_{a,b,c,d} = 0` and `∂_{zⱼᶜ} F^n_{a,b,c,d} = 0` if `a = c` or `b = d`. -/
theorem pderiv_zlVar_embFactor_eq_zero (j : Fin m) {a b c d : ℕ} (h : a = c ∨ b = d) :
    pderiv (zlVar m j) (embFactor m a b c d) = 0 ∧ pderiv (zlcVar m j) (embFactor m a b c d) = 0 := by
  unfold embFactor
  split_ifs with hcd
  · rcases h with rfl | rfl
    · rw [Nat.sub_self]; exact ⟨pderiv_zlVar_embF_left j _ _ _, pderiv_zlcVar_embF_left j _ _ _⟩
    · rw [Nat.sub_self]; exact ⟨pderiv_zlVar_embF_right j _ _ _, pderiv_zlcVar_embF_right j _ _ _⟩
  · simp

/-- **(6)**: `∂_{z_n} F^n_{a,b,c,d} = a F^n_{a−1,b,c,d}` for `a ≥ c + 1`. -/
theorem pderiv_zLast_embFactor {a b c d : ℕ} (ha : c + 1 ≤ a) :
    pderiv (zLastVar m) (embFactor m a b c d) = (a : ℂ) • embFactor m (a - 1) b c d := by
  obtain ⟨α, rfl⟩ := Nat.exists_eq_add_of_lt ha
  unfold embFactor
  by_cases hd : d ≤ b
  · rw [ite_eq_left ⟨by omega, hd⟩, ite_eq_left ⟨by omega, hd⟩, show c + α + 1 - c = α + 1 by omega,
      show c + α + 1 - 1 - c = α by omega, pderiv_zLast_embF]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero, smul_zero]

/-- **(6)**: `∂_{z_n} F^n_{a,b,a,d} = 0`. -/
theorem pderiv_zLast_embFactor_self (a b d : ℕ) : pderiv (zLastVar m) (embFactor m a b a d) = 0 := by
  unfold embFactor
  split_ifs
  · rw [Nat.sub_self, pderiv_zLast_embF_zero]
  · rw [map_zero]

/-- **(7)**: `∂_{z_nᶜ} F^n_{a,b,c,d} = b F^n_{a,b−1,c,d}` for `b ≥ d + 1`. -/
theorem pderiv_zcLast_embFactor {a b c d : ℕ} (hb : d + 1 ≤ b) :
    pderiv (zcLastVar m) (embFactor m a b c d) = (b : ℂ) • embFactor m a (b - 1) c d := by
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt hb
  unfold embFactor
  by_cases hc : c ≤ a
  · rw [ite_eq_left ⟨hc, by omega⟩, ite_eq_left ⟨hc, by omega⟩, show d + β + 1 - d = β + 1 by omega,
      show d + β + 1 - 1 - d = β by omega, pderiv_zcLast_embF]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), map_zero, smul_zero]

/-- **(7)**: `∂_{z_nᶜ} F^n_{a,b,c,b} = 0`. -/
theorem pderiv_zcLast_embFactor_self (a b c : ℕ) :
    pderiv (zcLastVar m) (embFactor m a b c b) = 0 := by
  unfold embFactor
  split_ifs
  · rw [Nat.sub_self, pderiv_zcLast_embF_zero]
  · rw [map_zero]

/-- **(8)**: `a F_{a−1,b,c,d} − (c + 1) F_{a,b,c+1,d} +
a(c + 1)(d + 1)/((c + d + n − 1)(c + d + n)) |z̲|² F_{a−1,b,c+1,d+1} = 0`, `n = k + 2`. -/
theorem embFactor_identity_one (k a b c d : ℕ) :
    (a : ℂ) • embFactor (k + 1) (a - 1) b c d - ((c : ℂ) + 1) • embFactor (k + 1) a b (c + 1) d +
      ((a : ℂ) * (c + 1) * (d + 1) / ((c + d + (k + 2 : ℕ) - 1) * (c + d + (k + 2 : ℕ)))) •
        (zlNormSq (k + 1) * embFactor (k + 1) (a - 1) b (c + 1) (d + 1)) = 0 := by
  by_cases h : c + 1 ≤ a ∧ d ≤ b
  · obtain ⟨α, rfl⟩ := Nat.exists_eq_add_of_lt h.1
    obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_le h.2
    have e := embF_identity_one k c d α β
    rw [show c + α + 1 - 1 = c + α by omega, embFactor_of_le (by omega) (by omega),
      embFactor_of_le (by omega) (by omega), show c + α - c = α by omega,
      show c + α + 1 - (c + 1) = α by omega, Nat.add_sub_cancel_left]
    convert e using 3 <;> push_cast <;> ring
  · have h0 : embFactor (k + 1) a b (c + 1) d = 0 := by unfold embFactor; rw [ite_eq_right (by omega)]
    have h1 : embFactor (k + 1) (a - 1) b (c + 1) (d + 1) = 0 := by
      unfold embFactor; rw [ite_eq_right (by omega)]
    rw [h0, h1, mul_zero, smul_zero, smul_zero, sub_zero, add_zero]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Nat.cast_zero, zero_smul]
    · unfold embFactor; rw [ite_eq_right (by omega), smul_zero]

/-- **(9)**: `b F_{a,b−1,c,d} − (d + 1) F_{a,b,c,d+1} +
b(c + 1)(d + 1)/((c + d + n − 1)(c + d + n)) |z̲|² F_{a,b−1,c+1,d+1} = 0`, `n = k + 2`. -/
theorem embFactor_identity_two (k a b c d : ℕ) :
    (b : ℂ) • embFactor (k + 1) a (b - 1) c d - ((d : ℂ) + 1) • embFactor (k + 1) a b c (d + 1) +
      ((b : ℂ) * (c + 1) * (d + 1) / ((c + d + (k + 2 : ℕ) - 1) * (c + d + (k + 2 : ℕ)))) •
        (zlNormSq (k + 1) * embFactor (k + 1) a (b - 1) (c + 1) (d + 1)) = 0 := by
  by_cases h : c ≤ a ∧ d + 1 ≤ b
  · obtain ⟨α, rfl⟩ := Nat.exists_eq_add_of_le h.1
    obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt h.2
    have e := embF_identity_two k c d α β
    rw [show d + β + 1 - 1 = d + β by omega, embFactor_of_le (by omega) (by omega),
      embFactor_of_le (by omega) (by omega), show d + β - d = β by omega,
      show d + β + 1 - (d + 1) = β by omega, Nat.add_sub_cancel_left]
    convert e using 3 <;> push_cast <;> ring
  · have h0 : embFactor (k + 1) a b c (d + 1) = 0 := by unfold embFactor; rw [ite_eq_right (by omega)]
    have h1 : embFactor (k + 1) a (b - 1) (c + 1) (d + 1) = 0 := by
      unfold embFactor; rw [ite_eq_right (by omega)]
    rw [h0, h1, mul_zero, smul_zero, smul_zero, sub_zero, add_zero]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [Nat.cast_zero, zero_smul]
    · unfold embFactor; rw [ite_eq_right (by omega), smul_zero]

/-- **(10)**: `b(c + 1) F_{a,b−1,c+1,d} − a(d + 1) F_{a−1,b,c,d+1} = 0`, `n = k + 2`. -/
theorem embFactor_identity_three (k a b c d : ℕ) :
    ((b : ℂ) * (c + 1)) • embFactor (k + 1) a (b - 1) (c + 1) d -
      ((a : ℂ) * (d + 1)) • embFactor (k + 1) (a - 1) b c (d + 1) = 0 := by
  by_cases h : c + 1 ≤ a ∧ d + 1 ≤ b
  · obtain ⟨α, rfl⟩ := Nat.exists_eq_add_of_lt h.1
    obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_lt h.2
    have e := embF_identity_three k c d α β
    rw [embFactor_of_le (by omega) (by omega), embFactor_of_le (by omega) (by omega),
      show c + α + 1 - (c + 1) = α by omega, show d + β + 1 - 1 - d = β by omega,
      show c + α + 1 - 1 - c = α by omega, show d + β + 1 - (d + 1) = β by omega]
    convert e using 3 <;> push_cast <;> ring
  · rcases Nat.eq_zero_or_pos b with rfl | hb
    · rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      · have h1 : embFactor (k + 1) (a - 1) 0 c (d + 1) = 0 := by
          unfold embFactor; rw [ite_eq_right (by omega)]
        simp [h1]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h0 : embFactor (k + 1) 0 (b - 1) (c + 1) d = 0 := by
        unfold embFactor; rw [ite_eq_right (by omega)]
      simp [h0]
    have h0 : embFactor (k + 1) a (b - 1) (c + 1) d = 0 := by
      unfold embFactor; rw [ite_eq_right (by omega)]
    have h1 : embFactor (k + 1) (a - 1) b c (d + 1) = 0 := by
      unfold embFactor; rw [ite_eq_right (by omega)]
    rw [h0, h1, smul_zero, smul_zero, sub_zero]

end ClassicalAnalysis
