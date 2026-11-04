/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Monic orthogonal polynomials for a positive definite form

For a symmetric bilinear form `B` on `ℝ[X]` with `B p p > 0` for `p ≠ 0`, a family `φ` of monic
polynomials with `deg φₙ = n` and `B φₙ φₖ = 0` for `n ≠ k` (`IsMonicOrthogonal`):

* **exists** (`isMonicOrthogonal_gramSchmidtMonic`): `φₙ = Xⁿ − ∑_{k<n} (B Xⁿ φₖ / B φₖ φₖ) φₖ`,
  Gram–Schmidt on the monomials (`gramSchmidtMonic`);
* is a basis degree by degree: a polynomial of degree `≤ n` is `∑_{k≤n} cₖ φₖ`
  (`exists_eq_sum_C_mul`), so `B p φₙ = 0` for `deg p < n` (`apply_eq_zero_of_natDegree_lt`) and
  `B p φₙ = (coeff p n) B φₙ φₙ` for `deg p ≤ n` (`apply_eq_coeff_mul`);
* satisfies, when multiplication by `X` is symmetric for `B`, **the three-term recurrence**
  `φ_{n+1} = (X − αₙ) φₙ − βₙ φ_{n−1}`, `αₙ = B (Xφₙ) φₙ / hₙ`, `βₙ = hₙ/h_{n−1}`, `β₀ = 0`,
  `hₙ = B φₙ φₙ` (`succ_eq_threeTerm`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace ClassicalAnalysis

variable (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ)

/-- A family of monic polynomials, `deg φₙ = n`, pairwise orthogonal for `B`. -/
def IsMonicOrthogonal (φ : ℕ → ℝ[X]) : Prop :=
  (∀ n, (φ n).Monic) ∧ (∀ n, (φ n).natDegree = n) ∧ ∀ n n', n ≠ n' → B (φ n) (φ n') = 0

/-- **Gram–Schmidt on the monomials**: `φₙ = Xⁿ − ∑_{k<n} (B Xⁿ φₖ / B φₖ φₖ) φₖ`. -/
def gramSchmidtMonic : ℕ → ℝ[X]
  | n => X ^ n - ∑ k : Fin n, C (B (X ^ n) (gramSchmidtMonic k) /
      B (gramSchmidtMonic k) (gramSchmidtMonic k)) * gramSchmidtMonic k
termination_by n => n
decreasing_by all_goals exact k.isLt

theorem gramSchmidtMonic_eq (n : ℕ) :
    gramSchmidtMonic B n = X ^ n - ∑ k : Fin n, C (B (X ^ n) (gramSchmidtMonic B k) /
      B (gramSchmidtMonic B k) (gramSchmidtMonic B k)) * gramSchmidtMonic B k := by
  rw [gramSchmidtMonic]

variable {B}

theorem apply_C_mul_left (a : ℝ) (p q : ℝ[X]) : B (C a * p) q = a * B p q := by
  rw [← smul_eq_C_mul, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- **Gram–Schmidt gives a monic orthogonal family** for a symmetric positive definite `B`. -/
theorem isMonicOrthogonal_gramSchmidtMonic (hsymm : ∀ p q, B p q = B q p)
    (hpos : ∀ p, p ≠ 0 → 0 < B p p) : IsMonicOrthogonal B (gramSchmidtMonic B) := by
  set φ := gramSchmidtMonic B
  -- the inductive statement
  have key : ∀ n, (φ n).Monic ∧ (φ n).natDegree = n ∧ ∀ j < n, B (φ n) (φ j) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hmon : ∀ k < n, (φ k).Monic := fun k hk => (ih k hk).1
      have hdeg : ∀ k < n, (φ k).natDegree = k := fun k hk => (ih k hk).2.1
      have horth : ∀ k < n, ∀ j < n, k ≠ j → B (φ k) (φ j) = 0 := by
        intro k hk j hj hkj
        rcases lt_or_gt_of_ne hkj with h | h
        · rw [hsymm]; exact (ih j hj).2.2 k h
        · exact (ih k hk).2.2 j h
      set r : ℝ[X] := ∑ k : Fin n, C (B (X ^ n) (φ k) / B (φ k) (φ k)) * φ k
      have hφn : φ n = X ^ n - r := gramSchmidtMonic_eq B n
      have hr : r.degree < (X ^ n : ℝ[X]).degree := by
        rw [degree_X_pow]
        refine (degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k _ => ?_
        rw [← smul_eq_C_mul]
        refine (degree_smul_le _ _).trans_lt ?_
        rw [degree_eq_natDegree (hmon k k.isLt).ne_zero, hdeg k k.isLt]
        exact WithBot.coe_lt_coe.2 k.isLt
      have hm : (φ n).Monic := by rw [hφn]; exact (monic_X_pow n).sub_of_left hr
      refine ⟨hm, ?_, fun j hj => ?_⟩
      · rw [hφn, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hr), natDegree_X_pow]
      · have hj0 : B (φ j) (φ j) ≠ 0 := (hpos _ (hmon j hj).ne_zero).ne'
        rw [hφn, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
        simp only [apply_C_mul_left]
        rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
        · simp only
          field_simp
          ring
        · intro k _ hk
          rw [horth k k.isLt j hj (fun h => hk (Fin.ext h)), mul_zero]
        · simp
  refine ⟨fun n => (key n).1, fun n => (key n).2.1, fun n n' hnn' => ?_⟩
  rcases lt_or_gt_of_ne hnn' with h | h
  · rw [hsymm]; exact (key n').2.2 n h
  · exact (key n).2.2 n' h

variable {φ : ℕ → ℝ[X]}

theorem IsMonicOrthogonal.eq_one_zero (hφ : IsMonicOrthogonal B φ) : φ 0 = 1 :=
  (hφ.1 0).natDegree_eq_zero.1 (hφ.2.1 0)

theorem IsMonicOrthogonal.ne_zero (hφ : IsMonicOrthogonal B φ) (n : ℕ) : φ n ≠ 0 :=
  (hφ.1 n).ne_zero

theorem IsMonicOrthogonal.coeff_self (hφ : IsMonicOrthogonal B φ) (n : ℕ) : (φ n).coeff n = 1 := by
  have h := (hφ.1 n).leadingCoeff
  rwa [leadingCoeff, hφ.2.1 n] at h

theorem IsMonicOrthogonal.coeff_eq_zero (hφ : IsMonicOrthogonal B φ) {n k : ℕ} (h : n < k) :
    (φ n).coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [hφ.2.1 n]; exact h)

/-- **The family is a basis degree by degree**: `deg p ≤ n` gives `p = ∑_{k≤n} cₖ φₖ`. -/
theorem IsMonicOrthogonal.exists_eq_sum_C_mul (hφ : IsMonicOrthogonal B φ) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) : ∃ c : ℕ → ℝ, p = ∑ k ∈ range (n + 1), C (c k) * φ k := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p.coeff 0, ?_⟩
    rw [sum_range_one, hφ.eq_one_zero, mul_one]
    exact eq_C_of_natDegree_le_zero hp
  | succ n ih =>
    set q := p - C (p.coeff (n + 1)) * φ (n + 1)
    have hq : q.natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      have hN' : n + 1 ≤ N := by exact_mod_cast hN
      rcases hN'.eq_or_lt with rfl | hlt
      · simp only [q, coeff_sub, coeff_C_mul, hφ.coeff_self, mul_one, sub_self]
      · simp only [q, coeff_sub, coeff_C_mul, hφ.coeff_eq_zero hlt, mul_zero, sub_zero]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hlt)
    obtain ⟨c, hc⟩ := ih hq
    refine ⟨Function.update c (n + 1) (p.coeff (n + 1)), ?_⟩
    rw [sum_range_succ, Function.update_self]
    have : ∑ k ∈ range (n + 1), C (Function.update c (n + 1) (p.coeff (n + 1)) k) * φ k =
        ∑ k ∈ range (n + 1), C (c k) * φ k :=
      sum_congr rfl fun k hk => by
        rw [Function.update_of_ne (by simp at hk; omega)]
    rw [this, ← hc]
    ring

/-- `B (∑_{k≤n} cₖ φₖ) φⱼ = cⱼ B φⱼ φⱼ` for `j ≤ n`, and `0` for `j > n`. -/
theorem IsMonicOrthogonal.apply_sum (hφ : IsMonicOrthogonal B φ) (c : ℕ → ℝ) (n j : ℕ) :
    B (∑ k ∈ range (n + 1), C (c k) * φ k) (φ j) = if j ≤ n then c j * B (φ j) (φ j) else 0 := by
  rw [map_sum, LinearMap.sum_apply]
  simp only [apply_C_mul_left]
  split_ifs with hj
  · rw [sum_eq_single j]
    · intro k _ hk; rw [hφ.2.2 k j hk, mul_zero]
    · intro h; simp at h; omega
  · refine sum_eq_zero fun k hk => ?_
    simp at hk
    rw [hφ.2.2 k j (by omega), mul_zero]

/-- `B p φₙ = 0` for `deg p < n`. -/
theorem IsMonicOrthogonal.apply_eq_zero_of_natDegree_lt (hφ : IsMonicOrthogonal B φ) {n : ℕ}
    {p : ℝ[X]} (hp : p.natDegree < n) : B p (φ n) = 0 := by
  obtain ⟨c, hc⟩ := hφ.exists_eq_sum_C_mul (n := n - 1) (by omega : p.natDegree ≤ n - 1)
  rw [hc, hφ.apply_sum, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]

/-- `B p φₙ = (coeff p n) B φₙ φₙ` for `deg p ≤ n`. -/
theorem IsMonicOrthogonal.apply_eq_coeff_mul (hφ : IsMonicOrthogonal B φ) {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) : B p (φ n) = p.coeff n * B (φ n) (φ n) := by
  obtain ⟨c, hc⟩ := hφ.exists_eq_sum_C_mul hp
  have hcoeff : p.coeff n = c n := by
    rw [hc, finsetSum_coeff, sum_eq_single n]
    · rw [coeff_C_mul, hφ.coeff_self, mul_one]
    · intro k hk hkn
      simp at hk
      rw [coeff_C_mul, hφ.coeff_eq_zero (by omega : k < n), mul_zero]
    · intro h; simp at h
  rw [hc, hφ.apply_sum, ite_eq_left_of_eq_true _ _ (eq_true le_rfl), ← hcoeff, hc]

/-- A polynomial of degree `≤ n` orthogonal to `φ₀, …, φₙ` vanishes. -/
theorem IsMonicOrthogonal.eq_zero_of_forall_apply (hφ : IsMonicOrthogonal B φ)
    (hpos : ∀ p, p ≠ 0 → 0 < B p p) {n : ℕ} {d : ℝ[X]} (hd : d.natDegree ≤ n)
    (h : ∀ k ≤ n, B d (φ k) = 0) : d = 0 := by
  obtain ⟨c, hc⟩ := hφ.exists_eq_sum_C_mul hd
  have hc0 : ∀ k ≤ n, c k = 0 := fun k hk => by
    have h1 := h k hk
    rw [hc, hφ.apply_sum, ite_eq_left_of_eq_true _ _ (eq_true hk)] at h1
    exact (mul_eq_zero.1 h1).resolve_right (hpos _ (hφ.ne_zero k)).ne'
  rw [hc]
  exact sum_eq_zero fun k hk => by simp at hk; rw [hc0 k (by omega), C_0, zero_mul]

/-- The recurrence coefficient `αₙ = B (Xφₙ) φₙ / B φₙ φₙ`. -/
def threeTermAlpha (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) (φ : ℕ → ℝ[X]) (n : ℕ) : ℝ :=
  B (X * φ n) (φ n) / B (φ n) (φ n)

/-- The recurrence coefficient `βₙ = B φₙ φₙ / B φ_{n−1} φ_{n−1}`, `β₀ = 0`. -/
def threeTermBeta (B : ℝ[X] →ₗ[ℝ] ℝ[X] →ₗ[ℝ] ℝ) (φ : ℕ → ℝ[X]) : ℕ → ℝ
  | 0 => 0
  | n + 1 => B (φ (n + 1)) (φ (n + 1)) / B (φ n) (φ n)

/-- **The three-term recurrence** `φ_{n+1} = (X − αₙ) φₙ − βₙ φ_{n−1}`, `β₀ = 0` (so at `n = 0`
the last term vanishes), for `B` symmetric, positive definite, with `B (Xp) q = B p (Xq)`. -/
theorem IsMonicOrthogonal.succ_eq_threeTerm (hφ : IsMonicOrthogonal B φ)
    (hsymm : ∀ p q, B p q = B q p) (hpos : ∀ p, p ≠ 0 → 0 < B p p)
    (hX : ∀ p q, B (X * p) q = B p (X * q)) (n : ℕ) :
    φ (n + 1) = (X - C (threeTermAlpha B φ n)) * φ n - C (threeTermBeta B φ n) * φ (n - 1) := by
  set α := threeTermAlpha B φ n
  set β := threeTermBeta B φ n
  set d := X * φ n - C α * φ n - C β * φ (n - 1) - φ (n + 1)
  have hh : ∀ k, B (φ k) (φ k) ≠ 0 := fun k => (hpos _ (hφ.ne_zero k)).ne'
  -- `Xφⱼ` is monic of degree `j + 1`
  have hXmon : ∀ j, (X * φ j).Monic ∧ (X * φ j).natDegree = j + 1 := fun j => by
    refine ⟨monic_X.mul (hφ.1 j), ?_⟩
    rw [(monic_X).natDegree_mul (hφ.1 j), natDegree_X, hφ.2.1 j]; ring
  have hXφ := hXmon n
  have hlead : (X * φ n - φ (n + 1)).natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    have hN' : n + 1 ≤ N := by exact_mod_cast hN
    rcases hN'.eq_or_lt with rfl | hlt
    · rw [coeff_sub, hφ.coeff_self]
      have := hXφ.1.leadingCoeff
      rw [leadingCoeff, hXφ.2] at this
      rw [this, sub_self]
    · rw [coeff_sub, hφ.coeff_eq_zero hlt,
        coeff_eq_zero_of_natDegree_lt (by rw [hXφ.2]; exact hlt), sub_zero]
  have hd : d.natDegree ≤ n := by
    have e : d = (X * φ n - φ (n + 1)) - C α * φ n - C β * φ (n - 1) := by simp only [d]; ring
    rw [e]
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le hlead ?_)) ?_)
    · exact (natDegree_C_mul_le _ _).trans (hφ.2.1 n).le
    · exact (natDegree_C_mul_le _ _).trans (by rw [hφ.2.1]; omega)
  -- `d` is orthogonal to `φ₀, …, φₙ`
  have horth : ∀ k ≤ n, B d (φ k) = 0 := by
    intro k hk
    have e : B d (φ k) = B (φ n) (X * φ k) - α * B (φ n) (φ k) - β * B (φ (n - 1)) (φ k) -
        B (φ (n + 1)) (φ k) := by
      simp only [d, map_sub, LinearMap.sub_apply, apply_C_mul_left, hX]
    rw [e, hφ.2.2 (n + 1) k (by omega), sub_zero]
    rcases hk.eq_or_lt with rfl | hlt
    · -- `k = n`
      have h1 : B (φ k) (X * φ k) = α * B (φ k) (φ k) := by
        rw [← hX]; simp only [α, threeTermAlpha]; field_simp [hh k]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [β, threeTermBeta, h1]
      · rw [h1, hφ.2.2 (k - 1) k (by omega)]; ring
    · rcases (Nat.lt_iff_add_one_le.1 hlt).eq_or_lt with h | h
      · -- `k = n − 1`
        have hn : n = k + 1 := h.symm
        subst hn
        have hc : (X * φ k).coeff (k + 1) = 1 := by
          have := (hXmon k).1.leadingCoeff
          rwa [leadingCoeff, (hXmon k).2] at this
        have h1 : B (φ (k + 1)) (X * φ k) = B (φ (k + 1)) (φ (k + 1)) := by
          rw [hsymm, hφ.apply_eq_coeff_mul (hXmon k).2.le, hc, one_mul]
        have hβ : β * B (φ k) (φ k) = B (φ (k + 1)) (φ (k + 1)) := by
          simp only [β, threeTermBeta]; field_simp [hh k]
        rw [h1, hφ.2.2 (k + 1) k (by omega), Nat.add_sub_cancel, hβ]; ring
      · -- `k < n − 1`
        have h1 : B (φ n) (X * φ k) = 0 := by
          rw [hsymm]
          refine hφ.apply_eq_zero_of_natDegree_lt ?_
          refine (natDegree_mul_le).trans_lt ?_
          rw [natDegree_X, hφ.2.1 k]; omega
        rw [h1, hφ.2.2 n k (by omega), hφ.2.2 (n - 1) k (by omega)]; ring
  have := hφ.eq_zero_of_forall_apply hpos hd horth
  simp only [d] at this
  linear_combination -this

end ClassicalAnalysis
