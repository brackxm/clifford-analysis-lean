/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianHarmonicBranching
public import ClassicalAnalysis.SpecialFunctions.JacobiPolynomial
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The Gel'fand–Tsetlin basis of the bihomogeneous harmonics on `ℂⁿ`

[BDeSL15, §3]: the printed forms of the embedding factors `F^n_{a,b,c,d}`, the polynomials
`h_μ = F^n_{a_n,b_n,a_{n−1},b_{n−1}} ⋯ F^2_{a_2,b_2,a_1,b_1} z₁^{a₁} (z₁ᶜ)^{b₁}` and their Appell
property.

* `embFactor_eq_printed` — `F^n_{a,b,c,d} = C ∑_σ C(s + c + d + n − 2, σ) C(S, s − σ) (−|z̲|²)^{s−σ}
  z_n^{(S−s+k+2σ)/2} (z_nᶜ)^{(S−s−k+2σ)/2}`, `s = min(a − c, b − d)`, `S = max(a − c, b − d)`,
  `k = (a − c) − (b − d)`, `C = (c + 1)_{a−c}(d + 1)_{b−d}/(S! (c + d + n − 1)_s)`;
* `jacobi_homogenized` — `(u + v)^s P_s^{(N, S−s)}((u − v)/(u + v)) =
  ∑_σ C(s + N, σ) C(S, s − σ) u^σ (−v)^{s−σ}`, the Jacobi form of the same sum.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

/-! ## The printed form of `F^n_{a,b,c,d}` -/

open Nat in
/-- The constant `C = (c + 1)_{a−c} (d + 1)_{b−d} / (S! (c + d + n − 1)_s)` of [BDeSL15, p. 6],
`n = m + 1`, `s = min(a − c, b − d)`, `S = max(a − c, b − d)`. -/
def efPrintedConst (m a b c d : ℕ) : ℂ :=
  (((ascPochhammer ℕ (a - c)).eval (c + 1) * (ascPochhammer ℕ (b - d)).eval (d + 1) : ℕ) : ℂ) /
    (((max (a - c) (b - d))! * (ascPochhammer ℕ (min (a - c) (b - d))).eval (c + d + m) : ℕ) : ℂ)

/-- The exponent `(S − s + k + 2σ)/2` of `z_n` in the printed form, `k = α − β`. -/
private theorem printed_exp_left (α β σ : ℕ) :
    ((((max α β : ℕ) : ℤ) - (min α β : ℕ) + ((α : ℤ) - β) + 2 * σ) / 2).toNat =
      α - min α β + σ := by
  omega

/-- The exponent `(S − s − k + 2σ)/2` of `z_nᶜ` in the printed form, `k = α − β`. -/
private theorem printed_exp_right (α β σ : ℕ) :
    ((((max α β : ℕ) : ℤ) - (min α β : ℕ) - ((α : ℤ) - β) + 2 * σ) / 2).toNat =
      β - min α β + σ := by
  omega

open Nat in
/-- The coefficients of the printed sum agree with `efCoef`, for `{s, S} = {α, β}`. -/
theorem efCoef_eq_printed (k c d α β i : ℕ) {s S : ℕ} (hsS : (s = α ∧ S = β) ∨ (s = β ∧ S = α))
    (hsS' : s ≤ S) (hi : i ≤ s) :
    efCoef (k + 1) c d α β i =
      (((c + 1).ascFactorial α * (d + 1).ascFactorial β : ℕ) : ℂ) /
          ((S ! * (c + d + k + 1).ascFactorial s : ℕ) : ℂ) *
        (((s + (c + d + k)).choose (s - i) * S.choose i : ℕ) : ℂ) * (-1) ^ i := by
  have hiS : i ≤ S := by omega
  have e1 := Nat.factorial_mul_ascFactorial c α
  have e2 := Nat.factorial_mul_ascFactorial d β
  have e3 := Nat.factorial_mul_ascFactorial (c + d + k) s
  have e4 := Nat.choose_mul_factorial_mul_factorial (show s - i ≤ s + (c + d + k) by omega)
  have e5 := Nat.choose_mul_factorial_mul_factorial hiS
  rw [show s + (c + d + k) - (s - i) = c + d + k + i by omega] at e4
  have hab : (α - i)! * (β - i)! = (s - i)! * (S - i)! := by
    rcases hsS with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ring
  simp only [efCoef]
  rw [show c + d + (k + 1) - 1 = c + d + k by omega,
    show c ! * d ! * i ! * (α - i)! * (β - i)! * (c + d + k + i)! =
      c ! * d ! * i ! * ((α - i)! * (β - i)!) * (c + d + k + i)! by ring, hab,
    ← e1, ← e2, show S ! = S.choose i * i ! * (S - i)! from e5.symm]
  rw [show c + d + k + s = s + (c + d + k) by ring, ← e4] at e3
  clear e1 e2 e5 hab
  have p1 := Nat.factorial_pos c
  have p2 := Nat.factorial_pos d
  have p3 := Nat.factorial_pos (c + d + k)
  have p4 := Nat.factorial_pos i
  have p5 := Nat.factorial_pos (s - i)
  have p6 := Nat.factorial_pos (S - i)
  have p7 := Nat.factorial_pos (c + d + k + i)
  have p8 : 0 < (s + (c + d + k)).choose (s - i) := Nat.choose_pos (by omega)
  have p9 : 0 < S.choose i := Nat.choose_pos hiS
  have p10 : 0 < (c + d + k + 1).ascFactorial s := Nat.ascFactorial_pos _ _
  generalize c ! = A1 at *
  generalize d ! = A2 at *
  generalize (c + d + k)! = A3 at *
  generalize i ! = A4 at *
  generalize (s - i)! = A5 at *
  generalize (S - i)! = A6 at *
  generalize (c + d + k + i)! = A7 at *
  generalize (s + (c + d + k)).choose (s - i) = B1 at *
  generalize S.choose i = B2 at *
  generalize (c + d + k + 1).ascFactorial s = B3 at *
  generalize (c + 1).ascFactorial α = B4 at *
  generalize (d + 1).ascFactorial β = B5 at *
  have q1 : (A1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q2 : (A2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q3 : (A3 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q4 : (A4 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q5 : (A5 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q6 : (A6 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q7 : (A7 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q8 : (B1 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q9 : (B2 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have q10 : (B3 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have key : (A3 : ℂ) * B3 = B1 * A5 * A7 := by exact_mod_cast e3
  push_cast
  field_simp
  linear_combination (B4 : ℂ) * B5 * key

/-- **The printed form of `F^n_{a,b,c,d}`** [BDeSL15, p. 6], `n = k + 2`, for `c ≤ a`, `d ≤ b`:
`F = C ∑_{σ=0}^s C(s + c + d + n − 2, σ) C(S, s − σ) (−|z̲|²)^{s−σ} z_n^{(S−s+k+2σ)/2}
(z_nᶜ)^{(S−s−k+2σ)/2}`. -/
theorem embFactor_eq_printed (k : ℕ) {a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) :
    embFactor (k + 1) a b c d =
      efPrintedConst (k + 1) a b c d • ∑ σ ∈ Finset.range (min (a - c) (b - d) + 1),
        ((((min (a - c) (b - d)) + c + d + (k + 2) - 2).choose σ *
            (max (a - c) (b - d)).choose (min (a - c) (b - d) - σ) : ℕ) : ℂ) •
          ((-zlNormSq (k + 1)) ^ (min (a - c) (b - d) - σ) *
            X (zLastVar (k + 1)) ^ ((((max (a - c) (b - d) : ℕ) : ℤ) - (min (a - c) (b - d) : ℕ) +
              (((a - c : ℕ) : ℤ) - (b - d : ℕ)) + 2 * σ) / 2).toNat *
            X (zcLastVar (k + 1)) ^ ((((max (a - c) (b - d) : ℕ) : ℤ) - (min (a - c) (b - d) : ℕ) -
              (((a - c : ℕ) : ℤ) - (b - d : ℕ)) + 2 * σ) / 2).toNat) := by
  obtain ⟨α, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨β, rfl⟩ := Nat.exists_eq_add_of_le hd
  simp only [Nat.add_sub_cancel_left, printed_exp_left, printed_exp_right]
  rw [embFactor_add, embF_eq_sum (N := α + 1) le_rfl]
  set s := min α β with hs
  set S := max α β with hS
  have hsS : (s = α ∧ S = β) ∨ (s = β ∧ S = α) := by omega
  -- the printed sum, reindexed by `i = s − σ`
  conv_rhs => rw [← Finset.sum_range_reflect, Finset.smul_sum]
  have hsα : s + 1 ≤ α + 1 := by omega
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hsα) (f := fun i =>
    C (efCoef (k + 1) c d α β i) * efMon (k + 1) i α β) ?_]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ s := by simp at hi; omega
    rw [efCoef_eq_printed k c d α β i hsS (by omega) hi, efMon_of_le (by omega) (by omega),
      show s + 1 - 1 - i = s - i by omega, show s - (s - i) = i by omega,
      show s + c + d + (k + 2) - 2 = s + (c + d + k) by omega,
      show α - s + (s - i) = α - i by omega, show β - s + (s - i) = β - i by omega]
    have hC : efPrintedConst (k + 1) (c + α) (d + β) c d =
        (((c + 1).ascFactorial α * (d + 1).ascFactorial β : ℕ) : ℂ) /
          ((S.factorial * (c + d + k + 1).ascFactorial s : ℕ) : ℂ) := by
      simp only [efPrintedConst, Nat.add_sub_cancel_left, ascPochhammer_nat_eq_ascFactorial]
      rw [show c + d + (k + 1) = c + d + k + 1 by ring]
    rw [hC, smul_smul, MvPolynomial.smul_eq_C_mul, neg_pow]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  · intro i _ hi
    have : s < i := by simp at hi; omega
    rw [efMon_eq_zero_of_not (by omega), mul_zero]

/-! ## The Jacobi form -/

/-- **The Jacobi form of the printed sum**: for `u + v ≠ 0`,
`(u + v)^s P_s^{(N, S−s)}((u − v)/(u + v)) = ∑_σ C(s + N, σ) C(S, s − σ) u^σ (−v)^{s−σ}`, so that
`F^n_{a,b,c,d} = C |z|^{2s} P_s^{(c+d+n−2, S−s)}(t) z_n^{(S−s+k)/2} (z_nᶜ)^{(S−s−k)/2}` with
`u = |z_n|²`, `v = |z̲|²`, `t = (|z_n|² − |z̲|²)/|z|²`. -/
theorem jacobi_homogenized {s S N : ℕ} (hsS : s ≤ S) {u v : ℝ} (huv : u + v ≠ 0) :
    (u + v) ^ s * (jacobiP s N ((S - s : ℕ) : ℝ)).eval ((u - v) / (u + v)) =
      ∑ σ ∈ Finset.range (s + 1),
        ((s + N).choose σ * S.choose (s - σ) : ℕ) * u ^ σ * (-v) ^ (s - σ) := by
  rw [jacobiP_eval, Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hσ : σ ≤ s := by simp at hσ; omega
  have h1 : ((s : ℝ) + N) = ((s + N : ℕ) : ℝ) := by push_cast; ring
  have h2 : ((s : ℝ) + ((S - s : ℕ) : ℝ)) = ((S : ℕ) : ℝ) := by
    rw [← Nat.cast_add, Nat.add_sub_cancel' hsS]
  rw [h1, h2, Ring.choose_natCast, Ring.choose_natCast]
  have e1 : ((u - v) / (u + v) + 1) / 2 = u / (u + v) := by field_simp; ring
  have e2 : ((u - v) / (u + v) - 1) / 2 = -v / (u + v) := by field_simp; ring
  rw [e1, e2, div_pow, div_pow, show (u + v) ^ s = (u + v) ^ σ * (u + v) ^ (s - σ) by
    rw [← pow_add, Nat.add_sub_cancel' hσ]]
  have : (u + v) ^ σ ≠ 0 := pow_ne_zero _ huv
  have : (u + v) ^ (s - σ) ≠ 0 := pow_ne_zero _ huv
  field_simp
  push_cast
  ring

/-! ## Values at a point of `ℂⁿ` -/

/-- The point `(z, zᶜ) = (z, z̄)` at which a polynomial in `z`, `zᶜ` is evaluated. -/
def hzPt {n : ℕ} (z : Fin n → ℂ) : Fin (n + n) → ℂ := Fin.append z fun j => starRingEnd ℂ (z j)

theorem hzPt_castAdd {n : ℕ} (z : Fin n → ℂ) (j : Fin n) : hzPt z (Fin.castAdd n j) = z j := by
  simp [hzPt]

theorem hzPt_natAdd {n : ℕ} (z : Fin n → ℂ) (j : Fin n) :
    hzPt z (Fin.natAdd n j) = starRingEnd ℂ (z j) :=
  Fin.append_right _ _ j

/-- `|z̲|²` at a point: `∑_{j<n} |zⱼ|²`. -/
theorem eval_zlNormSq {m : ℕ} (z : Fin (m + 1) → ℂ) :
    eval (hzPt z) (zlNormSq m) = ((∑ j : Fin m, Complex.normSq (z j.castSucc) : ℝ) : ℂ) := by
  simp only [zlNormSq, map_sum, map_mul, eval_X, zlVar, zlcVar, hzPt_castAdd, hzPt_natAdd,
    Complex.mul_conj, Complex.ofReal_sum]

/-- **The Jacobi form of `F^n_{a,b,c,d}`** [BDeSL15, p. 6], `n = k + 2`, at a point `z ≠ 0`:
`F = C |z|^{2s} P_s^{(c+d+n−2, S−s)}(t) z_n^{(S−s+k)/2} z̄_n^{(S−s−k)/2}`,
`t = (|z_n|² − |z̲|²)/|z|²`. -/
theorem embFactor_eval_jacobi (k : ℕ) {a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b)
    (z : Fin (k + 2) → ℂ)
    (hz : Complex.normSq (z (Fin.last (k + 1))) +
      ∑ j : Fin (k + 1), Complex.normSq (z j.castSucc) ≠ 0) :
    eval (hzPt z) (embFactor (k + 1) a b c d) =
      efPrintedConst (k + 1) a b c d *
        (((Complex.normSq (z (Fin.last (k + 1))) + ∑ j : Fin (k + 1), Complex.normSq (z j.castSucc)) ^
            min (a - c) (b - d) *
          (jacobiP (min (a - c) (b - d)) ((c + d + (k + 2) - 2 : ℕ) : ℝ)
            ((max (a - c) (b - d) - min (a - c) (b - d) : ℕ) : ℝ)).eval
            ((Complex.normSq (z (Fin.last (k + 1))) - ∑ j : Fin (k + 1), Complex.normSq (z j.castSucc)) /
              (Complex.normSq (z (Fin.last (k + 1))) + ∑ j : Fin (k + 1), Complex.normSq (z j.castSucc))) : ℝ) :
          ℂ) *
        z (Fin.last (k + 1)) ^ ((((max (a - c) (b - d) : ℕ) : ℤ) - (min (a - c) (b - d) : ℕ) +
          (((a - c : ℕ) : ℤ) - (b - d : ℕ))) / 2).toNat *
        starRingEnd ℂ (z (Fin.last (k + 1))) ^ ((((max (a - c) (b - d) : ℕ) : ℤ) -
          (min (a - c) (b - d) : ℕ) - (((a - c : ℕ) : ℤ) - (b - d : ℕ))) / 2).toNat := by
  have e1 := printed_exp_left (a - c) (b - d) 0
  have e2 := printed_exp_right (a - c) (b - d) 0
  simp only [Nat.cast_zero, mul_zero, add_zero] at e1 e2
  rw [e1, e2, embFactor_eq_printed k hc hd, jacobi_homogenized (by omega) hz,
    show min (a - c) (b - d) + (c + d + (k + 2) - 2) = min (a - c) (b - d) + c + d + (k + 2) - 2 by
      omega]
  simp only [smul_eval, map_sum, Finset.mul_sum, Finset.sum_mul, eval_mul, eval_pow,
    eval_neg, eval_X, eval_zlNormSq, zLastVar, zcLastVar, hzPt_castAdd, hzPt_natAdd,
    printed_exp_left, printed_exp_right, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_neg, MvPolynomial.smul_eval]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pow_add, pow_add, ← Complex.mul_conj]
  ring

/-! ## The basis `h_μ` -/

/-- **The Gel'fand–Tsetlin polynomial** `h_μ = F^n_{a_n,b_n,a_{n−1},b_{n−1}} ⋯ F^2_{a_2,b_2,a_1,b_1}
z₁^{a₁} (z₁ᶜ)^{b₁}` on `ℂⁿ`, `n = m + 1`, `μ = (a_n, b_n) ⋯ (a_1, b_1)` given by `a j = a_{j+1}`,
`b j = b_{j+1}`. -/
def gtBasis : (m : ℕ) → (Fin (m + 1) → ℕ) → (Fin (m + 1) → ℕ) → HZPoly (m + 1)
  | 0, a, b => X (Fin.castAdd 1 0) ^ a 0 * X (Fin.natAdd 1 0) ^ b 0
  | m + 1, a, b =>
    embFactor (m + 1) (a (Fin.last (m + 1))) (b (Fin.last (m + 1))) (a (Fin.last m).castSucc)
        (b (Fin.last m).castSucc) *
      liftZ (m + 1) (gtBasis m (a ∘ Fin.castSucc) (b ∘ Fin.castSucc))

private theorem gtBasis_succ (m : ℕ) (a b : Fin (m + 2) → ℕ) :
    gtBasis (m + 1) a b =
      embFactor (m + 1) (a (Fin.last (m + 1))) (b (Fin.last (m + 1))) (a (Fin.last m).castSucc)
          (b (Fin.last m).castSucc) *
        liftZ (m + 1) (gtBasis m (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)) := rfl

private theorem update_last_comp_castSucc {m : ℕ} (a : Fin (m + 1) → ℕ) (x : ℕ) :
    Function.update a (Fin.last m) x ∘ Fin.castSucc = a ∘ Fin.castSucc := by
  funext j; simp [Function.update, (Fin.castSucc_lt_last j).ne]

/-- **Proposition 2 (i)**: `∂_{z_n} h_μ = a h_{(a−1,b)μ̲}` if `a = a_n > a_{n−1}`. -/
theorem pderiv_zLast_gtBasis {m : ℕ} (a b : Fin (m + 2) → ℕ)
    (ha : a (Fin.last m).castSucc < a (Fin.last (m + 1))) :
    pderiv (zLastVar (m + 1)) (gtBasis (m + 1) a b) =
      (a (Fin.last (m + 1)) : ℂ) •
        gtBasis (m + 1) (Function.update a (Fin.last (m + 1)) (a (Fin.last (m + 1)) - 1)) b := by
  rw [gtBasis_succ, gtBasis_succ, update_last_comp_castSucc, Function.update_self,
    Function.update_of_ne (Fin.castSucc_lt_last _).ne, Derivation.leibniz, pderiv_zLast_liftZ,
    smul_zero, zero_add, pderiv_zLast_embFactor (by omega), smul_eq_mul, mul_smul_comm, mul_comm]

/-- **Proposition 2 (i)**: `∂_{z_n} h_μ = 0` if `a_n = a_{n−1}`. -/
theorem pderiv_zLast_gtBasis_eq_zero {m : ℕ} (a b : Fin (m + 2) → ℕ)
    (ha : a (Fin.last (m + 1)) = a (Fin.last m).castSucc) :
    pderiv (zLastVar (m + 1)) (gtBasis (m + 1) a b) = 0 := by
  rw [gtBasis_succ, Derivation.leibniz, pderiv_zLast_liftZ, smul_zero, zero_add, ha,
    pderiv_zLast_embFactor_self, smul_zero]

/-- **Proposition 2 (ii)**: `∂_{z_nᶜ} h_μ = b h_{(a,b−1)μ̲}` if `b = b_n > b_{n−1}`. -/
theorem pderiv_zcLast_gtBasis {m : ℕ} (a b : Fin (m + 2) → ℕ)
    (hb : b (Fin.last m).castSucc < b (Fin.last (m + 1))) :
    pderiv (zcLastVar (m + 1)) (gtBasis (m + 1) a b) =
      (b (Fin.last (m + 1)) : ℂ) •
        gtBasis (m + 1) a (Function.update b (Fin.last (m + 1)) (b (Fin.last (m + 1)) - 1)) := by
  rw [gtBasis_succ, gtBasis_succ, update_last_comp_castSucc, Function.update_self,
    Function.update_of_ne (Fin.castSucc_lt_last _).ne, Derivation.leibniz, pderiv_zcLast_liftZ,
    smul_zero, zero_add, pderiv_zcLast_embFactor (by omega), smul_eq_mul, mul_smul_comm, mul_comm]

/-- **Proposition 2 (ii)**: `∂_{z_nᶜ} h_μ = 0` if `b_n = b_{n−1}`. -/
theorem pderiv_zcLast_gtBasis_eq_zero {m : ℕ} (a b : Fin (m + 2) → ℕ)
    (hb : b (Fin.last (m + 1)) = b (Fin.last m).castSucc) :
    pderiv (zcLastVar (m + 1)) (gtBasis (m + 1) a b) = 0 := by
  rw [gtBasis_succ, Derivation.leibniz, pderiv_zcLast_liftZ, smul_zero, zero_add, hb,
    pderiv_zcLast_embFactor_self, smul_zero]

/-! ## `h_μ ∈ H_{a,b}(ℂⁿ)` -/

private theorem gtBasis_zero_mem_hzHarm (a b : Fin 1 → ℕ) (h : a 0 = 0 ∨ b 0 = 0) :
    gtBasis 0 a b ∈ hzHarm 1 (a 0) (b 0) := by
  refine ⟨?_, ?_⟩
  · have := mul_mem_hzBihom (pow_mem_hzBihom (X_castAdd_mem_hzBihom (0 : Fin 1)) (a 0))
      (pow_mem_hzBihom (X_natAdd_mem_hzBihom (0 : Fin 1)) (b 0))
    simpa [gtBasis] using this
  · have hne : (Fin.castAdd 1 (0 : Fin 1)) ≠ Fin.natAdd 1 0 := by decide
    rw [SetLike.mem_coe, LinearMap.mem_ker, hzLapOp, Fin.sum_univ_one, mul_apply_eq_comp,
      zVarDer_apply, zVarDer_apply, gtBasis]
    rcases h with h | h
    · rw [h, pow_zero, one_mul, Derivation.leibniz_pow, pderiv_X_of_ne hne.symm, smul_zero,
        smul_zero, map_zero]
    · rw [h, pow_zero, mul_one, Derivation.leibniz_pow, pderiv_X_self, smul_eq_mul, mul_one, map_nsmul,
        Derivation.leibniz_pow, pderiv_X_of_ne hne, smul_zero, smul_zero, smul_zero]

/-- **Proposition 1**, the membership: for a chain `μ` (`a_n ≥ ⋯ ≥ a_1`, `b_n ≥ ⋯ ≥ b_1`, `a_1 = 0`
or `b_1 = 0`), `h_μ ∈ H_{a_n,b_n}(ℂⁿ)`. -/
theorem gtBasis_mem_hzHarm :
    ∀ (m : ℕ) (a b : Fin (m + 1) → ℕ), Monotone a → Monotone b → (a 0 = 0 ∨ b 0 = 0) →
      gtBasis m a b ∈ hzHarm (m + 1) (a (Fin.last m)) (b (Fin.last m))
  | 0, a, b, _, _, h => gtBasis_zero_mem_hzHarm a b h
  | m + 1, a, b, ha, hb, h => by
    rw [gtBasis_succ]
    exact embFactor_mul_liftZ_mem_hzHarm m (ha (Fin.castSucc_lt_last _).le)
      (hb (Fin.castSucc_lt_last _).le)
      (gtBasis_mem_hzHarm m _ _ (ha.comp Fin.strictMono_castSucc.monotone)
        (hb.comp Fin.strictMono_castSucc.monotone) h)

/-! ## Proposition 1: the patterns and the basis -/

/-- **The Gel'fand–Tsetlin patterns** `μ = (a_n, b_n) ⋯ (a_1, b_1)` with top `(a, b)` on `ℂⁿ`,
`n = m + 1`, by the branching: `(a_{n−1}, b_{n−1}) ≤ (a, b)` and a pattern below it; at the bottom
`a_1 = 0` or `b_1 = 0`. -/
def GTP : ℕ → ℕ → ℕ → Type
  | 0, a, b => {_u : Unit // a = 0 ∨ b = 0}
  | m + 1, a, b => Σ cd : Fin (a + 1) × Fin (b + 1), GTP m cd.1 cd.2

/-- The patterns are finitely many. -/
@[instance_reducible]
def GTP.fintype : ∀ m a b, Fintype (GTP m a b)
  | 0, a, b => (inferInstance : Fintype {_u : Unit // a = 0 ∨ b = 0})
  | m + 1, a, b => by
    letI := fun cd : Fin (a + 1) × Fin (b + 1) => GTP.fintype m cd.1 cd.2
    exact (inferInstance : Fintype (Σ cd : Fin (a + 1) × Fin (b + 1), GTP m cd.1 cd.2))

instance (m a b : ℕ) : Fintype (GTP m a b) := GTP.fintype m a b

/-- The rows `a_n, …, a_1` of a pattern. -/
def GTP.rowA : ∀ {m a b : ℕ}, GTP m a b → Fin (m + 1) → ℕ
  | 0, a, _, _ => fun _ => a
  | _ + 1, a, _, ⟨_, p⟩ => Fin.snoc (GTP.rowA p) a

/-- The rows `b_n, …, b_1` of a pattern. -/
def GTP.rowB : ∀ {m a b : ℕ}, GTP m a b → Fin (m + 1) → ℕ
  | 0, _, b, _ => fun _ => b
  | _ + 1, _, b, ⟨_, p⟩ => Fin.snoc (GTP.rowB p) b

theorem GTP.rowA_last : ∀ {m a b : ℕ} (p : GTP m a b), p.rowA (Fin.last m) = a
  | 0, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, _⟩ => Fin.snoc_last (α := fun _ => ℕ) _ _

theorem GTP.rowB_last : ∀ {m a b : ℕ} (p : GTP m a b), p.rowB (Fin.last m) = b
  | 0, _, _, _ => rfl
  | _ + 1, _, _, ⟨_, _⟩ => Fin.snoc_last (α := fun _ => ℕ) _ _

/-- **The basis polynomial** `h_μ` of a pattern. -/
def gtB : ∀ {m a b : ℕ}, GTP m a b → HZPoly (m + 1)
  | 0, a, b, _ => X (Fin.castAdd 1 0) ^ a * X (Fin.natAdd 1 0) ^ b
  | m + 1, a, b, ⟨cd, p⟩ => embFactor (m + 1) a b cd.1 cd.2 * liftZ (m + 1) (gtB p)

/-- The pattern with top `(a, b)` over `cd` and `p`. -/
def GTP.mk {m a b : ℕ} (cd : Fin (a + 1) × Fin (b + 1)) (p : GTP m cd.1 cd.2) : GTP (m + 1) a b :=
  ⟨cd, p⟩

private theorem GTP.rowA_mk {m a b : ℕ} (cd : Fin (a + 1) × Fin (b + 1)) (p : GTP m cd.1 cd.2) :
    (GTP.mk cd p).rowA = Fin.snoc p.rowA a := rfl

private theorem GTP.rowB_mk {m a b : ℕ} (cd : Fin (a + 1) × Fin (b + 1)) (p : GTP m cd.1 cd.2) :
    (GTP.mk cd p).rowB = Fin.snoc p.rowB b := rfl

theorem gtB_mk {m a b : ℕ} (cd : Fin (a + 1) × Fin (b + 1)) (p : GTP m cd.1 cd.2) :
    gtB (GTP.mk cd p) = embFactor (m + 1) a b cd.1 cd.2 * liftZ (m + 1) (gtB p) := rfl

/-- `gtB` is `h_μ` of the rows of the pattern. -/
theorem gtB_eq_gtBasis : ∀ {m a b : ℕ} (p : GTP m a b), gtB p = gtBasis m p.rowA p.rowB
  | 0, _, _, _ => rfl
  | m + 1, a, b, ⟨cd, p⟩ => by
    change gtB (GTP.mk cd p) = gtBasis (m + 1) (GTP.mk cd p).rowA (GTP.mk cd p).rowB
    rw [gtB_mk, gtBasis_succ, GTP.rowA_mk, GTP.rowB_mk, Fin.snoc_comp_castSucc,
      Fin.snoc_comp_castSucc, Fin.snoc_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_castSucc,
      GTP.rowA_last, GTP.rowB_last, gtB_eq_gtBasis p]

private theorem finrank_hzHarm_one (a b : ℕ) :
    Module.finrank ℂ (hzHarm 1 a b) = if a = 0 ∨ b = 0 then 1 else 0 := by
  have h := finrank_hzHarm_add (n := 1) (by omega) a b
  simp only [bidegDim, Nat.add_sub_cancel_left, Nat.choose_self, mul_one] at h
  split_ifs at h ⊢ <;> omega

theorem gtB_mem : ∀ {m a b : ℕ} (p : GTP m a b), gtB p ∈ hzHarm (m + 1) a b
  | 0, a, b, ⟨_, h⟩ => gtBasis_zero_mem_hzHarm (fun _ => a) (fun _ => b) h
  | m + 1, _, _, ⟨cd, p⟩ =>
    embFactor_mul_liftZ_mem_hzHarm m (Nat.lt_succ_iff.1 cd.1.2) (Nat.lt_succ_iff.1 cd.2.2) (gtB_mem p)

/-- **`dim H_{a,b}(ℂⁿ)` is the number of patterns.** -/
theorem card_GTP : ∀ (m a b : ℕ), Fintype.card (GTP m a b) = Module.finrank ℂ (hzHarm (m + 1) a b)
  | 0, a, b => by
    rw [finrank_hzHarm_one]
    change Fintype.card {_u : Unit // a = 0 ∨ b = 0} = _
    split_ifs with h <;> simp [h]
  | m + 1, a, b => by
    change Fintype.card (Σ cd : Fin (a + 1) × Fin (b + 1), GTP m cd.1 cd.2) = _
    rw [Fintype.card_sigma]
    simp only [card_GTP m]
    rw [sum_fin_prod a b (fun c d => Module.finrank ℂ (hzHarm (m + 1) c d)), sum_finrank_hzHarm]

/-- **The `h_μ` span `H_{a,b}(ℂⁿ)`.** -/
theorem span_gtB : ∀ (m a b : ℕ),
    Submodule.span ℂ (Set.range (gtB (m := m) (a := a) (b := b))) = hzHarm (m + 1) a b
  | 0, a, b => by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 gtB_mem)) ?_
    by_cases h : a = 0 ∨ b = 0
    · have hne : gtB (m := 0) (a := a) (b := b) ⟨(), h⟩ ≠ 0 := by
        simp only [gtB]
        exact mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _))
      have hle : Submodule.span ℂ {gtB (m := 0) (a := a) (b := b) ⟨(), h⟩} ≤
          Submodule.span ℂ (Set.range (gtB (m := 0) (a := a) (b := b))) :=
        Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, rfl⟩)
      refine le_trans (le_of_eq ?_) hle
      refine (Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2
        (Set.singleton_subset_iff.2 (gtB_mem _))) ?_).symm
      rw [finrank_span_singleton hne, finrank_hzHarm_one, ite_eq_left h]
    · have : Module.finrank ℂ (hzHarm 1 a b) = 0 := by rw [finrank_hzHarm_one, ite_eq_right h]
      rw [Submodule.finrank_eq_zero] at this
      rw [this]; exact bot_le
  | m + 1, a, b => by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 gtB_mem)) ?_
    intro G hG
    obtain ⟨h, hh, rfl⟩ := embFactor_lift_spanning m a b hG
    refine Submodule.sum_mem _ fun c hc => Submodule.sum_mem _ fun d hd => ?_
    have hc' : c < a + 1 := Finset.mem_range.1 hc
    have hd' : d < b + 1 := Finset.mem_range.1 hd
    have hmem := hh c d
    rw [← span_gtB m c d] at hmem
    generalize h c d = y at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact Submodule.subset_span ⟨⟨(⟨c, hc'⟩, ⟨d, hd'⟩), p⟩, rfl⟩
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem span_gtB_top (m a b : ℕ) :
    Submodule.span ℂ (Set.range fun p : GTP m a b => (⟨gtB p, gtB_mem p⟩ : hzHarm (m + 1) a b)) =
      ⊤ := by
  have h : (Submodule.span ℂ (Set.range fun p : GTP m a b =>
      (⟨gtB p, gtB_mem p⟩ : hzHarm (m + 1) a b))).map (hzHarm (m + 1) a b).subtype =
      (⊤ : Submodule ℂ (hzHarm (m + 1) a b)).map (hzHarm (m + 1) a b).subtype := by
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    exact span_gtB m a b
  exact Submodule.map_injective_of_injective (hzHarm (m + 1) a b).injective_subtype h

/-- **Proposition 1**, the basis: `{h_μ}` is a basis of `H_{a,b}(ℂⁿ)`. -/
def gtHarmBasis (m a b : ℕ) : Module.Basis (GTP m a b) ℂ (hzHarm (m + 1) a b) :=
  Module.Basis.mk (v := fun p => ⟨gtB p, gtB_mem p⟩)
    (linearIndependent_of_top_le_span_of_card_eq_finrank (span_gtB_top m a b).ge (card_GTP m a b))
    (span_gtB_top m a b).ge

private theorem gtHarmBasis_apply (m a b : ℕ) (p : GTP m a b) :
    (gtHarmBasis m a b p : HZPoly (m + 1)) = gtBasis m p.rowA p.rowB := by
  rw [gtHarmBasis, Module.Basis.mk_apply]
  exact gtB_eq_gtBasis p

/-! ## The operator `∂_μ` and Proposition 2 (iii) -/

/-- `∂_μ` on the polynomials in the variables `ι`: `∂_{z_n}^{a_n−a_{n−1}} ∂_{z_nᶜ}^{b_n−b_{n−1}}`
first, then `∂_{z_{n−1}}^{a_{n−1}−a_{n−2}} ⋯ ∂_{z₁}^{a₁} ∂_{z₁ᶜ}^{b₁}`. -/
def gtDerivAt {N : ℕ} :
    (m : ℕ) → (Fin (m + 1 + (m + 1)) → Fin N) → (Fin (m + 1) → ℕ) → (Fin (m + 1) → ℕ) →
      MvPolynomial (Fin N) ℂ → MvPolynomial (Fin N) ℂ
  | 0, ι, a, b, p => (pderiv (ι (Fin.castAdd 1 0)))^[a 0] ((pderiv (ι (Fin.natAdd 1 0)))^[b 0] p)
  | m + 1, ι, a, b, p =>
    gtDerivAt m (ι ∘ hckRestrictIdx (m + 1)) (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
      ((pderiv (ι (zLastVar (m + 1))))^[a (Fin.last (m + 1)) - a (Fin.last m).castSucc]
        ((pderiv (ι (zcLastVar (m + 1))))^[b (Fin.last (m + 1)) - b (Fin.last m).castSucc] p))

/-- **`∂_μ`** [BDeSL15, p. 8] on `ℂ[z, zᶜ]`, `n = m + 1`. -/
def gtDeriv (m : ℕ) (a b : Fin (m + 1) → ℕ) (p : HZPoly (m + 1)) : HZPoly (m + 1) :=
  gtDerivAt m id a b p

theorem pderiv_iterate_X_pow {N : ℕ} (v : Fin N) (j k : ℕ) :
    (pderiv v)^[j] (X v ^ k : MvPolynomial (Fin N) ℂ) = (k.descFactorial j : ℂ) • X v ^ (k - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Derivation.map_smul, Derivation.leibniz_pow, pderiv_X_self,
      Nat.descFactorial_succ, Nat.sub_sub]
    simp only [smul_eq_mul, mul_one, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul, Nat.cast_mul, map_mul,
      map_natCast]
    ring

private theorem pderiv_iterate_zLast_embFactor {m : ℕ} (a b c d j : ℕ) (hj : j ≤ a - c) :
    (pderiv (zLastVar m))^[j] (embFactor m a b c d) =
      (a.descFactorial j : ℂ) • embFactor m (a - j) b c d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Derivation.map_smul, pderiv_zLast_embFactor (by omega),
      smul_smul, Nat.descFactorial_succ, Nat.sub_sub]
    push_cast [show j ≤ a by omega]
    ring_nf

private theorem pderiv_iterate_zcLast_embFactor {m : ℕ} (a b c d j : ℕ) (hj : j ≤ b - d) :
    (pderiv (zcLastVar m))^[j] (embFactor m a b c d) =
      (b.descFactorial j : ℂ) • embFactor m a (b - j) c d := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), Derivation.map_smul, pderiv_zcLast_embFactor (by omega),
      smul_smul, Nat.descFactorial_succ, Nat.sub_sub]
    push_cast [show j ≤ b by omega]
    ring_nf

theorem pderiv_iterate_rename {N N' : ℕ} {ι : Fin N → Fin N'} (hι : Function.Injective ι)
    (v : Fin N) (j : ℕ) (p : MvPolynomial (Fin N) ℂ) :
    (pderiv (ι v))^[j] (rename ι p) = rename ι ((pderiv v)^[j] p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, pderiv_rename hι, ih, Function.iterate_succ_apply]

private theorem gtDerivAt_smul {N : ℕ} :
    ∀ (m : ℕ) (ι : Fin (m + 1 + (m + 1)) → Fin N) (a b : Fin (m + 1) → ℕ) (x : ℂ)
      (p : MvPolynomial (Fin N) ℂ), gtDerivAt m ι a b (x • p) = x • gtDerivAt m ι a b p
  | 0, ι, a, b, x, p => by simp only [gtDerivAt, pderiv_iterate_smul]
  | m + 1, ι, a, b, x, p => by
    simp only [gtDerivAt, pderiv_iterate_smul, gtDerivAt_smul m]

/-- The chain condition `a_n ≥ a_{n−1} ≥ ⋯ ≥ a_1`. -/
private def GTChain {m : ℕ} (a : Fin (m + 1) → ℕ) : Prop := Monotone a

theorem gtDerivAt_rename_gtBasis :
    ∀ (m : ℕ) {N : ℕ} (ι : Fin (m + 1 + (m + 1)) → Fin N) (_ : Function.Injective ι)
      (a b : Fin (m + 1) → ℕ) (_ : Monotone a) (_ : Monotone b),
      gtDerivAt m ι a b (rename ι (gtBasis m a b)) =
        C ((a (Fin.last m)).factorial * (b (Fin.last m)).factorial : ℂ)
  | 0, N, ι, hι, a, b, _, _ => by
    have hne : ι (Fin.castAdd 1 0) ≠ ι (Fin.natAdd 1 0) := hι.ne (by decide)
    simp only [gtDerivAt, gtBasis, map_mul, map_pow, rename_X]
    rw [mul_comm (X _ ^ a 0), pderiv_iterate_mul_of_eq_zero _ _ _ _ (by
        rw [Derivation.leibniz_pow, pderiv_X_of_ne hne, smul_zero, smul_zero]),
      pderiv_iterate_X_pow, Nat.sub_self, pow_zero, smul_mul_assoc, one_mul,
      pderiv_iterate_smul, pderiv_iterate_X_pow, Nat.sub_self, pow_zero, Nat.descFactorial_self,
      Nat.descFactorial_self, smul_smul, smul_eq_C_mul, mul_one]
    simp [Fin.last, mul_comm]
  | m + 1, N, ι, hι, a, b, ha, hb => by
    have hιr : Function.Injective (ι ∘ hckRestrictIdx (m + 1)) :=
      hι.comp (hckRestrictIdx_injective _)
    have ha' : Monotone (a ∘ Fin.castSucc) := ha.comp Fin.strictMono_castSucc.monotone
    have hb' : Monotone (b ∘ Fin.castSucc) := hb.comp Fin.strictMono_castSucc.monotone
    have hac := ha (Fin.castSucc_lt_last (Fin.last m)).le
    have hbd := hb (Fin.castSucc_lt_last (Fin.last m)).le
    set L := liftZ (m + 1) (gtBasis m (a ∘ Fin.castSucc) (b ∘ Fin.castSucc))
    have hL : rename ι L = rename (ι ∘ hckRestrictIdx (m + 1))
        (gtBasis m (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)) := by
      simp only [L, liftZ, rename_rename]
    have hz : pderiv (ι (zLastVar (m + 1))) (rename ι L) = 0 := by
      rw [pderiv_rename hι, pderiv_zLast_liftZ, map_zero]
    have hzc : pderiv (ι (zcLastVar (m + 1))) (rename ι L) = 0 := by
      rw [pderiv_rename hι, pderiv_zcLast_liftZ, map_zero]
    simp only [gtDerivAt, gtBasis_succ, map_mul]
    rw [pderiv_iterate_mul_of_eq_zero _ _ _ _ hzc, pderiv_iterate_rename hι,
      pderiv_iterate_zcLast_embFactor _ _ _ _ _ le_rfl, map_smul, smul_mul_assoc,
      pderiv_iterate_smul, pderiv_iterate_mul_of_eq_zero _ _ _ _ hz, pderiv_iterate_rename hι,
      pderiv_iterate_zLast_embFactor _ _ _ _ _ le_rfl, Nat.sub_sub_self hac, Nat.sub_sub_self hbd,
      embFactor_self, map_smul, map_one, smul_mul_assoc, one_mul, smul_smul, gtDerivAt_smul, hL,
      gtDerivAt_rename_gtBasis m _ hιr _ _ ha' hb']
    simp only [Function.comp_apply, smul_eq_C_mul, ← map_mul]
    congr 1
    have e1 := Nat.factorial_mul_descFactorial (Nat.sub_le (a (Fin.last (m + 1)))
      (a (Fin.last m).castSucc))
    have e2 := Nat.factorial_mul_descFactorial (Nat.sub_le (b (Fin.last (m + 1)))
      (b (Fin.last m).castSucc))
    rw [Nat.sub_sub_self hac] at e1
    rw [Nat.sub_sub_self hbd] at e2
    rw [← e1, ← e2]
    push_cast
    ring

/-- **Proposition 2 (iii)**: `∂_μ h_μ = μ! = a! b!` for a chain `μ`. -/
theorem gtDeriv_gtBasis (m : ℕ) (a b : Fin (m + 1) → ℕ) (ha : Monotone a) (hb : Monotone b) :
    gtDeriv m a b (gtBasis m a b) =
      C ((a (Fin.last m)).factorial * (b (Fin.last m)).factorial : ℂ) := by
  have := gtDerivAt_rename_gtBasis m (ι := id) Function.injective_id a b ha hb
  rwa [rename_id] at this

/-! ## The coefficients `t_μ[G] = ∂_μ G(0)/μ!` of Theorem 1 fail for `n ≥ 3` -/

/-- `h_{(1,1)(0,0)(0,0)} = z₃z₃ᶜ − ½(z₁z₁ᶜ + z₂z₂ᶜ)` on `ℂ³`. -/
theorem gtBasis_three_witness :
    gtBasis 2 ![0, 0, 1] ![0, 0, 1] =
      X 2 * X 5 + C (-1 / 2 : ℂ) * (X 0 * X 3 + X 1 * X 4) := by
  rw [gtBasis_succ, gtBasis_succ]
  simp [gtBasis, embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq,
    Fin.sum_univ_two]
  rfl

/-- `∂_{z₂}∂_{z₂ᶜ} h_{(1,1)(0,0)(0,0)} = −½`: the derivative `∂_μ`, `μ = (1,1)(1,1)(0,0)`, of another
basis polynomial is not `0`. -/
theorem gtDeriv_three_witness :
    eval 0 (gtDeriv 2 ![0, 1, 1] ![0, 1, 1] (gtBasis 2 ![0, 0, 1] ![0, 0, 1])) = -1 / 2 := by
  rw [gtBasis_three_witness]
  have h1 : gtDeriv 2 ![0, 1, 1] ![0, 1, 1] (X 2 * X 5 + C (-1 / 2 : ℂ) * (X 0 * X 3 + X 1 * X 4)) =
      pderiv 1 (pderiv 4 (X 2 * X 5 + C (-1 / 2 : ℂ) * (X 0 * X 3 + X 1 * X 4))) := rfl
  rw [h1]
  simp [pderiv_X]

/-- The pattern `(1,1)(0,0)(0,0)`. -/
private def gtpWitness₀ : GTP 2 1 1 := GTP.mk (0, 0) (GTP.mk (0, 0) ⟨(), Or.inl rfl⟩)

/-- The pattern `(1,1)(1,1)(0,0)`. -/
private def gtpWitness₁ : GTP 2 1 1 := GTP.mk (1, 1) (GTP.mk (0, 0) ⟨(), Or.inl rfl⟩)

private theorem gtpWitness₀_rows : gtpWitness₀.rowA = ![0, 0, 1] ∧ gtpWitness₀.rowB = ![0, 0, 1] := by
  constructor <;> funext i <;> fin_cases i <;> rfl

private theorem gtpWitness₁_rows : gtpWitness₁.rowA = ![0, 1, 1] ∧ gtpWitness₁.rowB = ![0, 1, 1] := by
  constructor <;> funext i <;> fin_cases i <;> rfl

theorem gtB_linearIndependent (m a b : ℕ) : LinearIndependent ℂ (gtB (m := m) (a := a) (b := b)) := by
  have := (gtHarmBasis m a b).linearIndependent.map' (hzHarm (m + 1) a b).subtype
    (Submodule.ker_subtype _)
  convert this using 1
  funext p
  simp [gtHarmBasis]

/-- **The printed coefficients of Theorem 1 fail for `n = 3`**: `t_μ[G] = ∂_μ G(0)/μ!` does not
expand `G ∈ H_{1,1}(ℂ³)` in the basis `h_μ` (`G = h_{(1,1)(0,0)(0,0)}`, `μ = (1,1)(1,1)(0,0)`). -/
theorem taylor_coeff_ne_printed :
    ¬ ∀ G ∈ hzHarm 3 1 1, G = ∑ p : GTP 2 1 1,
      (eval 0 (gtDeriv 2 p.rowA p.rowB G) / ((Nat.factorial 1 * Nat.factorial 1 : ℕ) : ℂ)) • gtB p := by
  classical
  intro H
  have hG := H _ (gtB_mem gtpWitness₀)
  have hsum : ∑ p : GTP 2 1 1,
      ((eval 0 (gtDeriv 2 p.rowA p.rowB (gtB gtpWitness₀)) / ((Nat.factorial 1 * Nat.factorial 1 : ℕ) : ℂ)) -
        if p = gtpWitness₀ then 1 else 0) • gtB p = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← hG, sub_self]
  have h := Fintype.linearIndependent_iff.1 (gtB_linearIndependent 2 1 1) _ hsum gtpWitness₁
  have hne : gtpWitness₁ ≠ gtpWitness₀ := by
    intro h; have := congrArg (fun p : GTP 2 1 1 => p.rowA 1) h
    simp only [gtpWitness₀_rows.1, gtpWitness₁_rows.1] at this
    exact absurd this (by decide)
  rw [ite_eq_right hne, sub_zero, gtpWitness₁_rows.1, gtpWitness₁_rows.2, gtB_eq_gtBasis,
    gtpWitness₀_rows.1, gtpWitness₀_rows.2, gtDeriv_three_witness] at h
  norm_num at h

/-! ## The examples of p. 8, `n = 2` -/

section Examples

/-- `z₁` on `ℂ²`. -/
abbrev z₁ : HZPoly 2 := X (zlVar 1 0)
/-- `z₂` on `ℂ²`. -/
abbrev z₂ : HZPoly 2 := X (zLastVar 1)
/-- `z₁ᶜ` on `ℂ²`. -/
abbrev z₁c : HZPoly 2 := X (zlcVar 1 0)
/-- `z₂ᶜ` on `ℂ²`. -/
abbrev z₂c : HZPoly 2 := X (zcLastVar 1)

private theorem gtBasis_one (a b : Fin 2 → ℕ) :
    gtBasis 1 a b = embFactor 1 (a 1) (b 1) (a 0) (b 0) * z₁ ^ a 0 * z₁c ^ b 0 := by
  rw [gtBasis_succ, mul_assoc]
  congr 1
  change liftZ 1 (X (Fin.castAdd 1 0) ^ a 0 * X (Fin.natAdd 1 0) ^ b 0) = _
  rw [map_mul, map_pow, map_pow, liftZ_X_castAdd, liftZ_X_natAdd]

/-- Evaluates `gtBasis 1 a b` for numerals `a`, `b`. -/
local macro "gt_eval" : tactic => `(tactic| (
  rw [gtBasis_one]
  norm_num [embFactor, embF, efCoef, efMon, Finset.sum_range_succ, Nat.factorial, zlNormSq, z₁, z₂,
    z₁c, z₂c, zlVar, zcLastVar, zlcVar, zLastVar, show (C 2 : HZPoly 2) = 2 from map_ofNat C 2]
  try ring))

/-- `h_{2,0,0,0} = z₂²` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_2_0_0_0 : gtBasis 1 ![0, 2] ![0, 0] = z₂ ^ 2 := by
  gt_eval

/-- `h_{2,0,1,0} = 2z₁z₂` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_2_0_1_0 : gtBasis 1 ![1, 2] ![0, 0] = 2 * z₁ * z₂ := by
  gt_eval

/-- `h_{2,0,2,0} = z₁²` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_2_0_2_0 : gtBasis 1 ![2, 2] ![0, 0] = z₁ ^ 2 := by
  gt_eval

/-- `h_{1,1,0,0} = −z₁z₁ᶜ + z₂z₂ᶜ` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_1_1_0_0 : gtBasis 1 ![0, 1] ![0, 1] = -(z₁ * z₁c) + z₂ * z₂c := by
  gt_eval

/-- `h_{1,1,0,1} = z₁ᶜz₂` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_1_1_0_1 : gtBasis 1 ![0, 1] ![1, 1] = z₁c * z₂ := by
  gt_eval

/-- `h_{1,1,1,0} = z₁z₂ᶜ` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_1_1_1_0 : gtBasis 1 ![1, 1] ![0, 1] = z₁ * z₂c := by
  gt_eval

/-- `h_{2,1,0,0} = −z₂(2z₁z₁ᶜ − z₂z₂ᶜ)` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_2_1_0_0 : gtBasis 1 ![0, 2] ![0, 1] = -(z₂ * (2 * z₁ * z₁c - z₂ * z₂c)) := by
  gt_eval

/-- `h_{2,1,1,0} = −z₁(z₁z₁ᶜ − 2z₂z₂ᶜ)` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_2_1_1_0 : gtBasis 1 ![1, 2] ![0, 1] = -(z₁ * (z₁ * z₁c - 2 * z₂ * z₂c)) := by
  gt_eval

/-- `h_{2,1,0,1} = z₂²z₁ᶜ` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_2_1_0_1 : gtBasis 1 ![0, 2] ![1, 1] = z₂ ^ 2 * z₁c := by
  gt_eval

/-- `h_{2,1,2,0} = z₁²z₂ᶜ` ([BDeSL15, p. 8], `n = 2`). -/
theorem gtBasis_2_1_2_0 : gtBasis 1 ![2, 2] ![0, 1] = z₁ ^ 2 * z₂c := by
  gt_eval

/-- `h_{1,0,0,0} = z₂` (`n = 2`). -/
private theorem gtBasis_1_0_0_0 : gtBasis 1 ![0, 1] ![0, 0] = z₂ := by
  gt_eval

/-- **The printed `h_{2,0,1,0} = z₁z₂` of p. 8 fails**: it is `2z₁z₂`. -/
theorem gtBasis_2_0_1_0_ne_printed : gtBasis 1 ![1, 2] ![0, 0] ≠ z₁ * z₂ := by
  rw [gtBasis_2_0_1_0]
  intro h
  have := congrArg (eval fun _ => (1 : ℂ)) h
  norm_num at this

/-- **The printed Proposition 2 (ii) "`∂_{z_n} h_μ = 0` if `b_n = b_{n−1}`" fails** (`∂_{z_n}` for
`∂_{z_nᶜ}`): `h_{(1,0)(0,0)} = z₂` on `ℂ²` has `∂_{z₂} z₂ = 1`. -/
theorem pderiv_zLast_gtBasis_ne_printed :
    pderiv (zLastVar 1) (gtBasis 1 ![0, 1] ![0, 0]) ≠ 0 := by
  rw [gtBasis_1_0_0_0, pderiv_X_self]
  exact one_ne_zero

end Examples

end ClassicalAnalysis
