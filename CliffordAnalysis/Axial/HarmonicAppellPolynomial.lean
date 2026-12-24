/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AppellPochhammer
public import CliffordAnalysis.Axial.RealizationIntertwining
public import CliffordAnalysis.CK.HomogeneousHarmonicPotential
public import CliffordAnalysis.CK.SymmetrizedGeneral
public import ClassicalAnalysis.Gegenbauer.UniformBound
public import ClassicalAnalysis.SpecialFunctions.PochhammerVandermonde

/-!
# The harmonic Appell polynomials

[DG26, §6] (De Martino–Guzmán Adán, arXiv:2501.12265v2) introduces, next to the Clifford–Appell
polynomials `Q_k = ∑_s T_s^k(n) x^{k−s} x̄ˢ` (`appellPochhammerPolynomial_eq`), the polynomials

`P_k = ∑_s T̃_s^k(n) x^{k−s} x̄ˢ`,  `T̃_s^k(n) = C(k, s) ((n−1)/2)_{k−s} ((n−1)/2)_s/(n−1)_k`

(`harmonicAppellPolynomial`, `harmonicPochhammerCoeff`; the paper's `m` is `n`), in the paravector
`x = x₀ + x` and `x̄ = x₀ − x`. Here:

* the Pochhammer facts (6.6) and p. 25, multiplied out (`ascPochhammer_eval_eq_mul_pred`,
  `sub_one_mul_ascPochhammer_eval`, `ascPochhammer_eval_sub_mul_pred`,
  `mul_ascPochhammer_eval_add_one`);
* Lemma 6.2, `(n − 1) T̃_s^k = (k + n − 1) T_s^k − k T_s^{k−1}`
  (`sub_one_mul_harmonicPochhammerCoeff`, `sub_one_mul_harmonicPochhammerCoeff_self`), and
  Proposition 6.3, `(n − 1) P_k = (k + n − 1) Q_k − k x Q_{k−1}` (`sub_one_smul_harmonicAppellPolynomial`), `n ≥ 1`;
* Theorem 6.4, `Δ P_k = 0` (`ckLaplacian_harmonicAppellPolynomial`), from (6.7) and
  `Δ(x f) = 2 D f + x Δf`; `P_k` is axial and real-valued, `P_k = a(x₀, |x|²)` for an explicit
  polynomial `a` (`ckRealize_harmonicAppellPolynomial`), for every `n` (Proposition 6.10 has odd
  `m ≥ 3` only);
* Lemma 6.7: the symmetry `T̃_s^k = T̃_{k−s}^k`, `∑_s T̃_s^k = 1` for `n ≥ 2`, the Gamma form (6.11)
  and the Gamma sum of its proof for every `ℓ ∈ ℕ`;
* Proposition 6.6, corrected: `P_k(x) = k!/(n − 1)_k |x|ᵏ C_k^{((n−1)/2)}(x₀/|x|)`
  (`ckRealize_harmonicAppellPolynomial_eq_gegenbauer`); the printed argument `x/|x|` is refuted
  (`ckRealize_harmonicAppellPolynomial_one_ne_printed`);
* Theorem 6.5, the Riesz potential `|1 − x|^{−(n−1)} = ∑_k (n − 1)_k/k! P_k(x)` for `|x| < 1`
  (`hasSum_harmonicAppellPolynomial`);
* Remark 6.11, `T̃_s^k(3) = 1/(k + 1)`, and (6.20)–(6.21) of Proposition 6.13, with the exponent
  `k + 1 − s` (`ckAppellPolynomial_sub_harmonicAppellPolynomial`).

## The argument

Proposition 6.6 is proved directly, not by comparing generating functions as in the paper. In the
complex model `z = x₀ + i|x|`, `(x₀ + x)ʲ = aⱼ + x bⱼ` has `zʲ = aⱼ + i|x| bⱼ`
(`paravectorPowAxial`), so `P_k = Re ∑_s T̃_s^k z^{k−s} z̄ˢ`; with `z = ρ e^{iθ}` and
`T̃_s^k = k!/(n − 1)_k · (μ)_{k−s}(μ)_s/((k−s)! s!)`, `μ = (n − 1)/2`, this is
`k!/(n − 1)_k ρᵏ C_k^μ(cos θ)` by the expansion of the Gegenbauer polynomials on the unit circle
(`ofReal_gegenbauerPolynomial_eval_re_eq_sum`). Theorem 6.5 then follows from the generating
function `∑_k C_k^μ(t) ρᵏ = (1 − 2tρ + ρ²)^{−μ}` at `t = x₀/ρ`, where
`1 − 2x₀ + ρ² = |1 − x|²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Polynomial ClassicalAnalysis

open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The coefficients -/

/-- **The coefficients of [DG26, Definition 6.1, p. 19]**:
`T̃_s^k(n) = C(k, s) ((n−1)/2)_{k−s} ((n−1)/2)_s/(n−1)_k`. -/
def harmonicPochhammerCoeff (n k s : ℕ) : ℝ :=
  (k.choose s : ℝ) * ((ascPochhammer ℝ (k - s)).eval (((n : ℝ) - 1) / 2) *
    (ascPochhammer ℝ s).eval (((n : ℝ) - 1) / 2)) / (ascPochhammer ℝ k).eval ((n : ℝ) - 1)

/-- **The harmonic Appell polynomials of [DG26, Definition 6.1, p. 19]**:
`P_k = ∑_s T̃_s^k(n) x^{k−s} x̄ˢ`, `x = x₀ + x`, `x̄ = x₀ − x`. -/
def harmonicAppellPolynomial (n k : ℕ) : CKPolynomial n :=
  ∑ s ∈ range (k + 1),
    harmonicPochhammerCoeff n k s • (ckPosition n ^ (k - s) * ckConjPosition n ^ s)

/-! ## The Pochhammer facts (6.6) -/

/-- **[DG26, (6.6), p. 19], first fact**: `(a)_ℓ = (ℓ + a − 1)(a)_{ℓ−1}`, `ℓ ≥ 1`. -/
theorem ascPochhammer_eval_eq_mul_pred (a : ℝ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (ascPochhammer ℝ ℓ).eval a = ((ℓ : ℝ) + a - 1) * (ascPochhammer ℝ (ℓ - 1)).eval a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ
  rw [ascPochhammer_succ_eval, Nat.succ_sub_one]
  push_cast
  ring

/-- **[DG26, (6.6), p. 19], second fact, multiplied out**: the printed
`(a − 1)/(a − 1)_ℓ = (a + ℓ − 1)/(a)_ℓ` as `(a − 1)(a)_ℓ = (a + ℓ − 1)(a − 1)_ℓ`, for every real
`a` (the printed quotients are undefined where `(a − 1)_ℓ = 0`). -/
theorem sub_one_mul_ascPochhammer_eval (a : ℝ) (ℓ : ℕ) :
    (a - 1) * (ascPochhammer ℝ ℓ).eval a = (a + ℓ - 1) * (ascPochhammer ℝ ℓ).eval (a - 1) := by
  have h := ascPochhammer_eval_succ ℓ (a - 1)
  rw [sub_add_cancel] at h
  linear_combination h

/-- **[DG26, (6.6), p. 19], third fact**: `(a)_ℓ − ℓ (a)_{ℓ−1} = (a − 1)_ℓ`, `ℓ ≥ 1` (printed
`a_ℓ` for `(a)_ℓ`). -/
theorem ascPochhammer_eval_sub_mul_pred (a : ℝ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    (ascPochhammer ℝ ℓ).eval a - ℓ * (ascPochhammer ℝ (ℓ - 1)).eval a =
      (ascPochhammer ℝ ℓ).eval (a - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hℓ
  rw [Nat.succ_sub_one, ascPochhammer_succ_eval, ascPochhammer_succ_left, eval_mul, eval_X,
    eval_comp, eval_add, eval_X, eval_one, sub_add_cancel]
  push_cast
  ring

/-- **[DG26, p. 25]**: `a (a + 1)_ℓ = (a + ℓ)(a)_ℓ`, the printed `(a + 1)_ℓ = (a + ℓ)/a · (a)_ℓ`
multiplied out (mathlib's `ascPochhammer_eval_succ`). -/
theorem mul_ascPochhammer_eval_add_one (a : ℝ) (ℓ : ℕ) :
    a * (ascPochhammer ℝ ℓ).eval (a + 1) = (a + ℓ) * (ascPochhammer ℝ ℓ).eval a := by
  rw [ascPochhammer_eval_succ, mul_comm]

/-! ## The coefficients through the Pochhammer quotients -/

/-- `T̃_s^k(n) = k!/(n − 1)_k · w_{k−s} w_s`, `w_j = ((n−1)/2)_j/j!`. -/
private theorem harmonicPochhammerCoeff_eq {k s : ℕ} (hs : s ≤ k) :
    harmonicPochhammerCoeff n k s = k.factorial / (ascPochhammer ℝ k).eval ((n : ℝ) - 1) *
      (appellPochW (((n : ℝ) - 1) / 2) (k - s) * appellPochW (((n : ℝ) - 1) / 2) s) := by
  rw [harmonicPochhammerCoeff, appellPochW, appellPochW, Nat.choose_eq_factorial_div_factorial hs,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hs) (by positivity)]
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- `T_s^k(n) = k!/(n)_k · u_{k−s} w_s`, `u_j = ((n+1)/2)_j/j!`. -/
private theorem appellPochhammerCoeff_eq_UW {k s : ℕ} (hs : s ≤ k) :
    appellPochhammerCoeff n k s = k.factorial / (ascPochhammer ℝ k).eval (n : ℝ) *
      (appellPochU (((n : ℝ) - 1) / 2) (k - s) * appellPochW (((n : ℝ) - 1) / 2) s) := by
  rw [appellPochhammerCoeff_eq hs, appellPochT, ite_eq_left hs]

/-- `w_{m+1} = u_{m+1} − u_m`, the third fact of (6.6) at `a = c + 1`. -/
private theorem appellPochW_succ (c : ℝ) (m : ℕ) :
    appellPochW c (m + 1) = appellPochU c (m + 1) - appellPochU c m := by
  have h := ascPochhammer_eval_sub_mul_pred (c + 1) (ℓ := m + 1) (by omega)
  rw [Nat.add_sub_cancel, add_sub_cancel_right] at h
  simp only [appellPochW, appellPochU, ← h, Nat.factorial_succ]
  push_cast
  field_simp

/-- `(n − 1) · k!/(n − 1)_k = (k + n − 1) · k!/(n)_k` for `n ≥ 2`. -/
private theorem sub_one_mul_factorial_div (hn : 2 ≤ n) (k : ℕ) :
    ((n : ℝ) - 1) * (k.factorial / (ascPochhammer ℝ k).eval ((n : ℝ) - 1)) =
      ((k : ℝ) + n - 1) * (k.factorial / (ascPochhammer ℝ k).eval (n : ℝ)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) - 1) := ascPochhammer_pos k _ (by linarith)
  have h2 : 0 < (ascPochhammer ℝ k).eval (n : ℝ) := ascPochhammer_pos k _ (by linarith)
  have h := sub_one_mul_ascPochhammer_eval (n : ℝ) k
  rw [mul_div_assoc', mul_div_assoc', div_eq_div_iff h1.ne' h2.ne']
  linear_combination (k.factorial : ℝ) * h

/-- At `n = 1` the coefficients vanish for `k ≥ 1`, `(0)_k = 0`. -/
private theorem harmonicPochhammerCoeff_one_of_ne_zero {k : ℕ} (hk : k ≠ 0) (s : ℕ) :
    harmonicPochhammerCoeff 1 k s = 0 := by
  simp [harmonicPochhammerCoeff, hk]

/-- At `n = 1`, `T_0^k(1) = 1`. -/
private theorem appellPochhammerCoeff_one_zero (k : ℕ) : appellPochhammerCoeff 1 k 0 = 1 := by
  have h : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  simp only [appellPochhammerCoeff, Nat.cast_one, h, ascPochhammer_eval_one, Nat.sub_zero,
    ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero, Nat.cast_one]
  have : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- At `n = 1`, `T_s^k(1) = 0` for `s ≥ 1`. -/
private theorem appellPochhammerCoeff_one_of_ne_zero (k : ℕ) {s : ℕ} (hs : s ≠ 0) :
    appellPochhammerCoeff 1 k s = 0 := by
  simp [appellPochhammerCoeff, hs]

/-! ## Lemma 6.2 -/

/-- **[DG26, Lemma 6.2, (6.4), p. 19]**: `(n − 1) T̃_k^k(n) = (k + n − 1) T_k^k(n)`, `n ≥ 1` (it
fails at `n = 0`, `k = 1`). -/
theorem sub_one_mul_harmonicPochhammerCoeff_self (hn : n ≠ 0) (k : ℕ) :
    ((n : ℝ) - 1) * harmonicPochhammerCoeff n k k =
      ((k : ℝ) + n - 1) * appellPochhammerCoeff n k k := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [appellPochhammerCoeff_one_of_ne_zero k hk.ne']
      simp
  · rw [harmonicPochhammerCoeff_eq le_rfl, appellPochhammerCoeff_eq_UW le_rfl, ← mul_assoc,
      sub_one_mul_factorial_div hn2, Nat.sub_self, appellPochU_zero_right, appellPochW_zero_right]
    ring

/-- **[DG26, Lemma 6.2, (6.5), p. 19]**: `(n − 1) T̃_s^k(n) = (k + n − 1) T_s^k(n) − k T_s^{k−1}(n)`
for `s < k`, `n ≥ 1`. -/
theorem sub_one_mul_harmonicPochhammerCoeff (hn : n ≠ 0) {k s : ℕ} (hs : s < k) :
    ((n : ℝ) - 1) * harmonicPochhammerCoeff n k s =
      ((k : ℝ) + n - 1) * appellPochhammerCoeff n k s -
        k * appellPochhammerCoeff n (k - 1) s := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · rcases Nat.eq_zero_or_pos s with rfl | hs0
    · rw [appellPochhammerCoeff_one_zero, appellPochhammerCoeff_one_zero]
      push_cast
      ring
    · rw [appellPochhammerCoeff_one_of_ne_zero _ hs0.ne',
        appellPochhammerCoeff_one_of_ne_zero _ hs0.ne']
      push_cast
      ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = s + m + 1 := ⟨k - s - 1, by omega⟩
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    rw [harmonicPochhammerCoeff_eq (by omega), appellPochhammerCoeff_eq_UW (by omega),
      appellPochhammerCoeff_eq_UW (by omega), ← mul_assoc, sub_one_mul_factorial_div hn2,
      show s + m + 1 - s = m + 1 by omega, show s + m + 1 - 1 - s = m by omega,
      show s + m + 1 - 1 = s + m by omega, appellPochW_succ]
    have h2 : 0 < (ascPochhammer ℝ (s + m)).eval (n : ℝ) := ascPochhammer_pos _ _ (by linarith)
    rw [show s + m + 1 = (s + m) + 1 by rfl, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-! ## Lemma 6.7 -/

/-- **[DG26, Lemma 6.7, 1), p. 21]**: `T̃_s^k(n) = T̃_{k−s}^k(n)`, `s ≤ k`, for every `n` (the paper
assumes `m ≥ 3`). -/
theorem harmonicPochhammerCoeff_symm {k s : ℕ} (hs : s ≤ k) :
    harmonicPochhammerCoeff n k s = harmonicPochhammerCoeff n k (k - s) := by
  rw [harmonicPochhammerCoeff, harmonicPochhammerCoeff, Nat.choose_symm hs, Nat.sub_sub_self hs,
    mul_comm ((ascPochhammer ℝ (k - s)).eval _)]

/-- **[DG26, Lemma 6.7, 2), p. 21]**: `∑_s T̃_s^k(n) = 1` for `n ≥ 2` (the paper assumes `m ≥ 3`;
at `n = 1` the sum is `0` for `k ≥ 1`, `(0)_k = 0`): Chu–Vandermonde,
`∑_s C(k, s) (c)_{k−s} (c)_s = (2c)_k`, `c = (n − 1)/2`. -/
theorem sum_harmonicPochhammerCoeff (hn : 2 ≤ n) (k : ℕ) :
    ∑ s ∈ range (k + 1), harmonicPochhammerCoeff n k s = 1 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) - 1) := ascPochhammer_pos k _ (by linarith)
  have hV := ascPochhammer_eval_add_real k (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2)
  rw [show ((n : ℝ) - 1) / 2 + ((n : ℝ) - 1) / 2 = (n : ℝ) - 1 by ring,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (k.choose i : ℝ) *
      ((ascPochhammer ℝ i).eval (((n : ℝ) - 1) / 2) *
        (ascPochhammer ℝ j).eval (((n : ℝ) - 1) / 2)))] at hV
  simp only [harmonicPochhammerCoeff, ← sum_div]
  rw [div_eq_one_iff_eq hP.ne', hV, ← sum_range_reflect]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.1 hs
  rw [show k + 1 - 1 - s = k - s by omega, Nat.choose_symm (by omega),
    show k - (k - s) = s by omega]

/-- **[DG26, Lemma 6.7, (6.11), p. 21]**, `n ≥ 2`:
`T̃_s^k(n) = C(k, s) Γ(n − 1)/Γ(n − 1 + k) · Γ(c + k − s) Γ(c + s)/Γ(c)²`, `c = (n − 1)/2`. -/
theorem harmonicPochhammerCoeff_eq_Gamma (hn : 2 ≤ n) {k s : ℕ} (hs : s ≤ k) :
    harmonicPochhammerCoeff n k s = (k.choose s : ℝ) *
      (Real.Gamma ((n : ℝ) - 1) / Real.Gamma ((n : ℝ) - 1 + k)) *
      (Real.Gamma (((n : ℝ) - 1) / 2 + k - s) * Real.Gamma (((n : ℝ) - 1) / 2 + s) /
        Real.Gamma (((n : ℝ) - 1) / 2) ^ 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have h1 : 0 < (n : ℝ) - 1 := by linarith
  have e1 := Gamma_add_nat_eq_mul_ascPochhammer (y := (n : ℝ) - 1) (n := k)
    fun i _ => (by positivity : (0 : ℝ) < (n : ℝ) - 1 + i).ne'
  have e2 := Gamma_add_nat_eq_mul_ascPochhammer (y := ((n : ℝ) - 1) / 2) (n := k - s)
    fun i _ => (by positivity : (0 : ℝ) < ((n : ℝ) - 1) / 2 + i).ne'
  have e3 := Gamma_add_nat_eq_mul_ascPochhammer (y := ((n : ℝ) - 1) / 2) (n := s)
    fun i _ => (by positivity : (0 : ℝ) < ((n : ℝ) - 1) / 2 + i).ne'
  rw [Nat.cast_sub hs, ← add_sub_assoc] at e2
  have g1 := Real.Gamma_pos_of_pos h1
  have gc := Real.Gamma_pos_of_pos hc
  have hP : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) - 1) := ascPochhammer_pos k _ h1
  rw [e1, e2, e3, harmonicPochhammerCoeff]
  field_simp

/-- **The equality in the proof of [DG26, Lemma 6.7, 2), p. 21]**, for every `ℓ ∈ ℕ` (the paper
says `ℓ ≥ 1`, but uses it at `ℓ = (m − 3)/2`, which is `0` for `m = 3`):
`∑_s C(k, s) Γ(ℓ + 1 + k − s) Γ(ℓ + 1 + s) = Γ(2ℓ + k + 2)/((ℓ + 1) C(2ℓ + 1, ℓ + 1))`. -/
theorem sum_choose_mul_Gamma_mul_Gamma (ℓ k : ℕ) :
    ∑ s ∈ range (k + 1), (k.choose s : ℝ) *
        (Real.Gamma ((ℓ : ℝ) + 1 + k - s) * Real.Gamma ((ℓ : ℝ) + 1 + s)) =
      Real.Gamma (2 * (ℓ : ℝ) + k + 2) / (((ℓ : ℝ) + 1) * ((2 * ℓ + 1).choose (ℓ + 1) : ℝ)) := by
  have hG : ∀ j : ℕ, Real.Gamma ((ℓ : ℝ) + 1 + j) =
      (ascPochhammer ℝ j).eval ((ℓ : ℝ) + 1) * ℓ.factorial := by
    intro j
    rw [Gamma_add_nat_eq_mul_ascPochhammer fun i _ => (by positivity : (0 : ℝ) < ℓ + 1 + i).ne',
      Real.Gamma_nat_eq_factorial]
  have hG2 : Real.Gamma (2 * (ℓ : ℝ) + k + 2) =
      (ascPochhammer ℝ k).eval (((ℓ : ℝ) + 1) + ((ℓ : ℝ) + 1)) * (2 * ℓ + 1).factorial := by
    rw [show 2 * (ℓ : ℝ) + k + 2 = ((2 * ℓ + 1 : ℕ) : ℝ) + 1 + k by push_cast; ring,
      Gamma_add_nat_eq_mul_ascPochhammer fun i _ => (by positivity : (0 : ℝ) < _ + 1 + i).ne',
      Real.Gamma_nat_eq_factorial]
    congr 2
    push_cast
    ring
  have hV := ascPochhammer_eval_add_real k ((ℓ : ℝ) + 1) ((ℓ : ℝ) + 1)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (k.choose i : ℝ) *
      ((ascPochhammer ℝ i).eval ((ℓ : ℝ) + 1) * (ascPochhammer ℝ j).eval ((ℓ : ℝ) + 1)))] at hV
  have hC := Nat.choose_mul_factorial_mul_factorial (show ℓ + 1 ≤ 2 * ℓ + 1 by omega)
  rw [show 2 * ℓ + 1 - (ℓ + 1) = ℓ by omega, Nat.factorial_succ] at hC
  have hC' : ((2 * ℓ + 1).choose (ℓ + 1) : ℝ) * ((ℓ : ℝ) + 1) * ℓ.factorial * ℓ.factorial =
      (2 * ℓ + 1).factorial := by
    rw [← hC]; push_cast; ring
  have hsum : ∑ s ∈ range (k + 1), (k.choose s : ℝ) *
      (Real.Gamma ((ℓ : ℝ) + 1 + k - s) * Real.Gamma ((ℓ : ℝ) + 1 + s)) =
      (ascPochhammer ℝ k).eval (((ℓ : ℝ) + 1) + ((ℓ : ℝ) + 1)) * ℓ.factorial * ℓ.factorial := by
    rw [hV, sum_mul, sum_mul, ← sum_range_reflect]
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.1 hs
    rw [show k + 1 - 1 - s = k - s by omega, Nat.choose_symm (by omega : s ≤ k),
      show (ℓ : ℝ) + 1 + k - ((k - s : ℕ) : ℝ) = (ℓ : ℝ) + 1 + (s : ℝ) by
        rw [Nat.cast_sub (by omega)]; ring, hG, hG]
    ring
  have hpos : (0 : ℝ) < ((2 * ℓ + 1).choose (ℓ + 1) : ℝ) :=
    Nat.cast_pos.2 (Nat.choose_pos (by omega))
  rw [hsum, hG2, ← hC']
  field_simp

/-! ## Remark 6.11: `n = 3` -/

/-- **[DG26, Remark 6.11, p. 24]**: `T̃_s^k(3) = 1/(k + 1)`, `s ≤ k`. -/
theorem harmonicPochhammerCoeff_three {k s : ℕ} (hs : s ≤ k) :
    harmonicPochhammerCoeff 3 k s = 1 / ((k : ℝ) + 1) := by
  have h1 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have h2 : (((3 : ℕ) : ℝ) - 1) / 2 = 1 := by norm_num
  have hF : (ascPochhammer ℝ k).eval (2 : ℝ) = ((k + 1).factorial : ℝ) := by
    have := factorial_mul_ascPochhammer ℝ 1 k
    norm_num at this
    rw [this, add_comm]
  rw [harmonicPochhammerCoeff, h2, h1, ascPochhammer_eval_one, ascPochhammer_eval_one,
    Nat.choose_eq_factorial_div_factorial hs,
    Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hs) (by positivity), hF,
    Nat.factorial_succ]
  push_cast
  field_simp

/-- **[DG26, Remark 6.11, p. 24]**: `P_k^3 = (1/(k + 1)) ∑_s x^{k−s} x̄ˢ`. -/
theorem harmonicAppellPolynomial_three (k : ℕ) :
    harmonicAppellPolynomial 3 k =
      (1 / ((k : ℝ) + 1)) • ∑ s ∈ range (k + 1), ckPosition 3 ^ (k - s) * ckConjPosition 3 ^ s := by
  rw [harmonicAppellPolynomial, smul_sum]
  exact sum_congr rfl fun s hs => by
    rw [harmonicPochhammerCoeff_three (by have := mem_range.1 hs; omega)]

/-! ## Proposition 6.13, (6.21) -/

/-- **[DG26, Proposition 6.13, (6.21), p. 25]**, `n ≥ 2`, `s ≤ k + 1`:
`T_s^{k+1}(n) − T̃_s^{k+1}(n) = T̃_s^{k+1}(n) (k + 1 − 2s)/(n + k)`. The printed last line omits
the factor `1/(n + k)`; it reappears in the printed statement of Proposition 6.13. -/
theorem appellPochhammerCoeff_sub_harmonicPochhammerCoeff (hn : 2 ≤ n) {k s : ℕ}
    (hs : s ≤ k + 1) :
    appellPochhammerCoeff n (k + 1) s - harmonicPochhammerCoeff n (k + 1) s =
      harmonicPochhammerCoeff n (k + 1) s * (((k : ℝ) + 1 - 2 * s) / ((n : ℝ) + k)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < ((n : ℝ) - 1) / 2 := by linarith
  rw [harmonicPochhammerCoeff_eq hs, appellPochhammerCoeff_eq_UW hs]
  have hU := mul_appellPochU (((n : ℝ) - 1) / 2) (k + 1 - s)
  have hK := sub_one_mul_factorial_div hn (k + 1)
  have h1 : 0 < (ascPochhammer ℝ (k + 1)).eval ((n : ℝ) - 1) := ascPochhammer_pos _ _ (by linarith)
  have h2 : 0 < (ascPochhammer ℝ (k + 1)).eval (n : ℝ) := ascPochhammer_pos _ _ (by linarith)
  have h3 : 0 < (n : ℝ) + k := by positivity
  rw [Nat.cast_sub hs] at hU
  push_cast at hU hK
  field_simp at hK ⊢
  linear_combination (-(appellPochW (((n : ℝ) - 1) / 2) s *
      appellPochU (((n : ℝ) - 1) / 2) (k + 1 - s))) * hK +
    (2 * appellPochW (((n : ℝ) - 1) / 2) s * (ascPochhammer ℝ (k + 1)).eval (n : ℝ)) * hU

/-- **[DG26, Proposition 6.13, (6.20)–(6.21), p. 25], corrected**, `n ≥ 2`:
`Q_{k+1} − P_{k+1} = ∑_s (k + 1 − 2s)/(n + k) T̃_s^{k+1}(n) x^{k+1−s} x̄ˢ`. The printed statement
of Proposition 6.13 has `x^{k−s}`; (6.20) has the correct `x^{k+1−s}`. -/
theorem ckAppellPolynomial_sub_harmonicAppellPolynomial (hn : 2 ≤ n) (k : ℕ) :
    ckAppellPolynomial n (k + 1) - harmonicAppellPolynomial n (k + 1) =
      ∑ s ∈ range (k + 2), ((((k : ℝ) + 1 - 2 * s) / ((n : ℝ) + k)) *
        harmonicPochhammerCoeff n (k + 1) s) •
          (ckPosition n ^ (k + 1 - s) * ckConjPosition n ^ s) := by
  rw [← appellPochhammerPolynomial_eq (by omega), appellPochhammerPolynomial,
    harmonicAppellPolynomial, ← sum_sub_distrib]
  refine sum_congr rfl fun s hs => ?_
  have h := appellPochhammerCoeff_sub_harmonicPochhammerCoeff hn (k := k) (s := s)
    (by have := mem_range.1 hs; omega)
  rw [mul_comm] at h
  rw [← h]
  module

/-! ## Proposition 6.3 and Theorem 6.4 -/

/-- **[DG26, Proposition 6.3, (6.7), p. 19]**, `n ≥ 1`:
`(n − 1) P_k = (k + n − 1) Q_k − k x Q_{k−1}`, `Q_k` the Clifford–Appell polynomials; at `k = 0`
both sides are `n − 1`. -/
theorem sub_one_smul_harmonicAppellPolynomial (hn : n ≠ 0) (k : ℕ) :
    ((n : ℝ) - 1) • harmonicAppellPolynomial n k =
      ((k : ℝ) + n - 1) • ckAppellPolynomial n k -
        (k : ℝ) • (ckPosition n * ckAppellPolynomial n (k - 1)) := by
  rw [← appellPochhammerPolynomial_eq hn, ← appellPochhammerPolynomial_eq hn]
  rcases k with _ | j
  · simp [harmonicAppellPolynomial, appellPochhammerPolynomial, harmonicPochhammerCoeff,
      appellPochhammerCoeff]
  · have hx : ckPosition n * appellPochhammerPolynomial n j = ∑ s ∈ range (j + 1),
        appellPochhammerCoeff n j s • (ckPosition n ^ (j + 1 - s) * ckConjPosition n ^ s) := by
      rw [appellPochhammerPolynomial, mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [mul_smul_comm, ← mul_assoc, ← pow_succ',
        show j - s + 1 = j + 1 - s by have := mem_range.1 hs; omega]
    rw [Nat.add_sub_cancel, hx, harmonicAppellPolynomial, appellPochhammerPolynomial,
      sum_range_succ (fun s => harmonicPochhammerCoeff n (j + 1) s •
        (ckPosition n ^ (j + 1 - s) * ckConjPosition n ^ s)) (j + 1),
      sum_range_succ (fun s => appellPochhammerCoeff n (j + 1) s •
        (ckPosition n ^ (j + 1 - s) * ckConjPosition n ^ s)) (j + 1),
      smul_add, smul_add, smul_sum, smul_sum, smul_sum, add_sub_right_comm, ← sum_sub_distrib]
    simp only [smul_smul, ← sub_smul]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      have h := sub_one_mul_harmonicPochhammerCoeff hn (k := j + 1) (s := s)
        (by have := mem_range.1 hs; omega)
      rw [Nat.add_sub_cancel] at h
      rw [h]
    · rw [sub_one_mul_harmonicPochhammerCoeff_self hn (j + 1)]

/-- `P₀ = 1`. -/
theorem harmonicAppellPolynomial_zero : harmonicAppellPolynomial n 0 = 1 := by
  simp [harmonicAppellPolynomial, harmonicPochhammerCoeff]

/-- At `n = 1`, `P_k = 0` for `k ≥ 1`: `(0)_k = 0`. -/
theorem harmonicAppellPolynomial_one_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    harmonicAppellPolynomial 1 k = 0 := by
  simp [harmonicAppellPolynomial, harmonicPochhammerCoeff_one_of_ne_zero hk]

private theorem ckPartialDerivative_ckGenerator (v : Option (Fin n)) (i : Fin n) :
    ckPartialDerivative v (ckGenerator i) = 0 := by
  rw [ckGenerator, ckPartialDerivative_tmul, Derivation.map_one_eq_zero]
  simp [CKPolynomial.tmul]

/-- `Δ(x f) = 2 D f + x Δf`. -/
private theorem ckLaplacian_ckPosition_mul (f : CKPolynomial n) :
    ckLaplacian (ckPosition n * f) = (2 : ℝ) • ckDirac f + ckPosition n * ckLaplacian f := by
  have hT : ckPartialDerivative none (ckPosition n) = 1 := ckTimeDerivative_ckPosition
  have h0 : ∀ v, ckPartialDerivative v (ckPartialDerivative v (ckPosition n)) = 0 := by
    rintro (_ | i)
    · rw [hT, ckPartialDerivative_one]
    · rw [ckPartialDerivative_some_ckPosition, ckPartialDerivative_ckGenerator]
  have hD : ∑ v, ckPartialDerivative v (ckPosition n) * ckPartialDerivative v f = ckDirac f := by
    rw [Fintype.sum_option, ckDirac, ckSpatialDirac_eq_sum_mul, hT, one_mul]
    simp only [ckPartialDerivative_some_ckPosition]
    rfl
  have hv : ∀ v, ckPartialDerivative v (ckPartialDerivative v (ckPosition n * f)) =
      (2 : ℝ) • (ckPartialDerivative v (ckPosition n) * ckPartialDerivative v f) +
        ckPosition n * ckPartialDerivative v (ckPartialDerivative v f) := by
    intro v
    rw [ckPartialDerivative_mul, map_add, ckPartialDerivative_mul, ckPartialDerivative_mul, h0,
      zero_mul, zero_add, two_smul]
    abel
  simp only [ckLaplacian]
  rw [sum_congr rfl fun v _ => hv v, sum_add_distrib, ← smul_sum, hD, ← mul_sum]

/-- **[DG26, Theorem 6.4, p. 20]**: `P_k` is harmonic, `n ≥ 1`: by (6.7), `Δ(x f) = 2 D f + x Δf`
and the monogenicity of `Q_k` for `n ≥ 2`; at `n = 1`, `P_k` is `1` or `0`. -/
theorem ckLaplacian_harmonicAppellPolynomial (hn : n ≠ 0) (k : ℕ) :
    ckLaplacian (harmonicAppellPolynomial n k) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [harmonicAppellPolynomial_zero]
    simp [ckLaplacian, ckPartialDerivative_one]
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · rw [harmonicAppellPolynomial_one_of_ne_zero hk.ne']
    exact ckLaplacian_zero
  · have hn' : (n : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
      linarith
    have hQ : ∀ j, ckLaplacian (ckAppellPolynomial n j) = 0 := fun j =>
      ckLaplacian_eq_zero_of_ckDirac_eq_zero (ckDirac_ckAppellPolynomial hn j)
    have h := congrArg ckLaplacian (sub_one_smul_harmonicAppellPolynomial hn k)
    rw [ckLaplacian_real_smul, ckLaplacian_sub, ckLaplacian_real_smul, ckLaplacian_real_smul,
      ckLaplacian_ckPosition_mul, ckDirac_ckAppellPolynomial hn, hQ, hQ] at h
    simpa [hn'] using h

/-- **[DG26, Theorem 6.4, p. 20], analytically**: `Δ_{n+1} P_k = 0` on `ℝ^{n+1}`, `n ≥ 1`. -/
theorem smoothCKLaplacian_ckRealize_harmonicAppellPolynomial (hn : n ≠ 0) (k : ℕ) :
    smoothCKLaplacian (ckRealize n (harmonicAppellPolynomial n k)) = 0 := by
  rw [smoothCKLaplacian_ckRealize, ckLaplacian_harmonicAppellPolynomial hn, map_zero]

/-! ## `P_k` is real-valued and axial -/

private theorem ckRealize_ckConjPosition_apply (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckConjPosition n) p =
      p.1 • (1 : EuclideanCliffordAlgebra n) -
        CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
  rw [ckConjPosition, map_sub, Pi.sub_apply, ckRealize_ckSpatialPosition,
    CKPolynomial.timeCoordinate, CKPolynomial.ofMvPolynomial, ckRealize_tmul, MvPolynomial.eval_X]
  rfl

/-- `(x₀ − x)ᵏ` is the axial function with coefficients `(aₖ, −bₖ)`. -/
private theorem ckRealize_ckConjPosition_pow (k : ℕ) :
    ckRealize n (ckConjPosition n ^ k) =
      smoothAxial n (paravectorPowAxial k).1 fun q => -(paravectorPowAxial k).2 q := by
  induction k with
  | zero =>
      funext p
      simp [smoothAxial, paravectorPowAxial]
  | succ k ih =>
      funext p
      rw [pow_succ', map_mul, Pi.mul_apply, ih, ckRealize_ckConjPosition_apply]
      simp only [smoothAxial, paravectorPowAxial, sub_mul, mul_add, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, ι_mul_ι_self]
      module

/-- `(a + x b)(a' − x b') = (aa' + |x|² bb') + x (ba' − ab')`. -/
private theorem smoothAxial_mul_smoothAxial_neg (a b a' b' : ℝ × ℝ → ℝ)
    (p : ℝ × EuclideanPoint n) :
    smoothAxial n a b p * smoothAxial n a' (fun q => -b' q) p =
      (a (p.1, euclideanNormSq p.2) * a' (p.1, euclideanNormSq p.2) +
          euclideanNormSq p.2 * (b (p.1, euclideanNormSq p.2) * b' (p.1, euclideanNormSq p.2))) •
        (1 : EuclideanCliffordAlgebra n) +
      (b (p.1, euclideanNormSq p.2) * a' (p.1, euclideanNormSq p.2) -
          a (p.1, euclideanNormSq p.2) * b' (p.1, euclideanNormSq p.2)) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
  simp only [smoothAxial, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, ι_mul_ι_self,
    smul_smul]
  module

/-- **The scalar coefficient of `P_k`**: `P_k = a(x₀, |x|²)` for the polynomial
`a(x₀, s) = ∑_s T̃_s^k(n) (a_{k−s} a_s + s b_{k−s} b_s)`, `(aⱼ, bⱼ) = paravectorPowAxial j` the
coefficients of `(x₀ + x)ʲ = aⱼ + x bⱼ`. -/
def harmonicAppellAxial (n k : ℕ) (q : ℝ × ℝ) : ℝ :=
  ∑ s ∈ range (k + 1), harmonicPochhammerCoeff n k s *
    ((paravectorPowAxial (k - s)).1 q * (paravectorPowAxial s).1 q +
      q.2 * ((paravectorPowAxial (k - s)).2 q * (paravectorPowAxial s).2 q))

/-- The scalar coefficient of `P_k` is a smooth (polynomial) function of `(x₀, s)`. -/
theorem contDiff_harmonicAppellAxial (n k : ℕ) : ContDiff ℝ ∞ (harmonicAppellAxial n k) := by
  have h := fun j => paravectorPowAxial_cauchyRiemann j
  unfold harmonicAppellAxial
  exact ContDiff.sum fun s _ => contDiff_const.mul (((h _).1.mul (h _).1).add
    (contDiff_snd.mul ((h _).2.1.mul (h _).2.1)))

/-- **`P_k` is axial and real-valued** [DG26, Theorem 6.4 and Proposition 6.10, pp. 20, 23], for
every `n` and `k` (the paper proves real-valuedness for odd `m ≥ 3` only):
`P_k = a(x₀, |x|²)` with `a = harmonicAppellAxial n k` and no vector part, the odd part cancelling
by `T̃_s^k = T̃_{k−s}^k`. -/
theorem ckRealize_harmonicAppellPolynomial (k : ℕ) :
    ckRealize n (harmonicAppellPolynomial n k) =
      smoothAxial n (harmonicAppellAxial n k) fun _ => 0 := by
  funext p
  set q : ℝ × ℝ := (p.1, euclideanNormSq p.2) with hq
  set f : ℕ → ℝ := fun s => harmonicPochhammerCoeff n k s *
      ((paravectorPowAxial (k - s)).2 q * (paravectorPowAxial s).1 q -
        (paravectorPowAxial (k - s)).1 q * (paravectorPowAxial s).2 q) with hf
  have hodd : ∑ s ∈ range (k + 1), f s = 0 := by
    have h : ∑ s ∈ range (k + 1), f s = -∑ s ∈ range (k + 1), f s := by
      conv_lhs => rw [← sum_range_reflect]
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun s hs => ?_
      have hs' := mem_range.1 hs
      simp only [hf]
      rw [show k + 1 - 1 - s = k - s by omega, show k - (k - s) = s by omega,
        ← harmonicPochhammerCoeff_symm (by omega)]
      ring
    linarith
  have hterm : ∀ s ∈ range (k + 1), ckRealize n (harmonicPochhammerCoeff n k s •
      (ckPosition n ^ (k - s) * ckConjPosition n ^ s)) p =
      (harmonicPochhammerCoeff n k s *
        ((paravectorPowAxial (k - s)).1 q * (paravectorPowAxial s).1 q +
          q.2 * ((paravectorPowAxial (k - s)).2 q * (paravectorPowAxial s).2 q))) •
        (1 : EuclideanCliffordAlgebra n) +
      f s • CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
    intro s _
    rw [map_smul, Pi.smul_apply, map_mul, Pi.mul_apply, ckRealize_ckPosition_pow,
      ckRealize_ckConjPosition_pow, smoothAxial_mul_smoothAxial_neg, smul_add, smul_smul,
      smul_smul]
  rw [harmonicAppellPolynomial, map_sum, Finset.sum_apply, sum_congr rfl hterm, sum_add_distrib,
    ← sum_smul, ← sum_smul, hodd, zero_smul, add_zero, smoothAxial, zero_smul, add_zero]
  rfl

/-! ## Proposition 6.6: the Gegenbauer form -/

/-- `(t + i r)ʲ = aⱼ(t, r²) + i r bⱼ(t, r²)`. -/
private theorem ofReal_add_mul_I_pow (t r : ℝ) (j : ℕ) :
    ((t : ℂ) + r * Complex.I) ^ j = ((paravectorPowAxial j).1 (t, r ^ 2) : ℂ) +
      ((r * (paravectorPowAxial j).2 (t, r ^ 2) : ℝ) : ℂ) * Complex.I := by
  induction j with
  | zero => simp [paravectorPowAxial]
  | succ j ih =>
      rw [pow_succ', ih]
      simp only [paravectorPowAxial]
      push_cast
      linear_combination ((r : ℂ) ^ 2 * ((paravectorPowAxial j).2 (t, r ^ 2) : ℂ)) * Complex.I_sq

/-- `a(t, r²) = Re ∑_s T̃_s^k(n) z^{k−s} z̄ˢ`, `z = t + i r`. -/
private theorem harmonicAppellAxial_eq_re (n k : ℕ) (t r : ℝ) :
    harmonicAppellAxial n k (t, r ^ 2) =
      (∑ s ∈ range (k + 1), (harmonicPochhammerCoeff n k s : ℂ) *
        (((t : ℂ) + r * Complex.I) ^ (k - s) *
          (starRingEnd ℂ ((t : ℂ) + r * Complex.I)) ^ s)).re := by
  rw [harmonicAppellAxial, Complex.re_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← map_pow, ofReal_add_mul_I_pow, ofReal_add_mul_I_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, map_add, map_mul, Complex.conj_ofReal,
    Complex.conj_I, Complex.neg_re, Complex.neg_im]
  ring

/-- `∑_s T̃_s^k(n) (ρe)^{k−s} (ρē)ˢ = k!/(n − 1)_k ρᵏ C_k^{(n−1)/2}(Re e)` for `‖e‖ = 1`, by the
expansion of the Gegenbauer polynomials on the unit circle. -/
private theorem sum_harmonicPochhammerCoeff_mul_pow (n k : ℕ) (ρ : ℝ) {e : ℂ} (he : ‖e‖ = 1) :
    ∑ s ∈ range (k + 1), (harmonicPochhammerCoeff n k s : ℂ) *
      (((ρ : ℂ) * e) ^ (k - s) * (starRingEnd ℂ ((ρ : ℂ) * e)) ^ s) =
      ((k.factorial / (ascPochhammer ℝ k).eval ((n : ℝ) - 1) * ρ ^ k *
        (gegenbauerPolynomial (((n : ℝ) - 1) / 2) k).eval e.re : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, ofReal_gegenbauerPolynomial_eval_re_eq_sum _ he, gegenbauerCircleCoeff,
    mul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun s hs => ?_
  have hs' := mem_range.1 hs
  rw [show k + 1 - 1 - s = k - s by omega, harmonicPochhammerCoeff_eq (by omega),
    Nat.sub_sub_self (by omega : s ≤ k), map_mul, Complex.conj_ofReal, mul_pow, mul_pow]
  have hρ : (ρ : ℂ) ^ k = (ρ : ℂ) ^ (k - s) * (ρ : ℂ) ^ s := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [appellPochW, gegenbauerBinomialCoeff]
  push_cast
  rw [hρ]
  ring

private theorem harmonicAppellAxial_eq_gegenbauer (n k : ℕ) (t r : ℝ) :
    harmonicAppellAxial n k (t, r ^ 2) = k.factorial / (ascPochhammer ℝ k).eval ((n : ℝ) - 1) *
      √(t ^ 2 + r ^ 2) ^ k *
        (gegenbauerPolynomial (((n : ℝ) - 1) / 2) k).eval (t / √(t ^ 2 + r ^ 2)) := by
  set ρ := √(t ^ 2 + r ^ 2) with hρ
  obtain ⟨e, he, hz, hre⟩ : ∃ e : ℂ, ‖e‖ = 1 ∧ (t : ℂ) + r * Complex.I = (ρ : ℂ) * e ∧
      e.re = t / ρ := by
    by_cases h0 : ρ = 0
    · have h2 : t ^ 2 + r ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).1 (hρ ▸ h0)
      have ht : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg r]
      have hr : r = 0 := by nlinarith [sq_nonneg t, sq_nonneg r]
      exact ⟨Complex.I, by simp, by simp [ht, hr, h0], by simp [ht]⟩
    · have h0' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
      refine ⟨((t : ℂ) + r * Complex.I) / ρ, ?_, ?_, ?_⟩
      · rw [norm_div, Complex.norm_add_mul_I, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), div_self h0]
      · field_simp
      · rw [Complex.div_ofReal_re]
        simp
  rw [harmonicAppellAxial_eq_re, hz, sum_harmonicPochhammerCoeff_mul_pow n k ρ he,
    Complex.ofReal_re, hre]

/-- **[DG26, Proposition 6.6, p. 21], corrected**: for every `n`, `k` and every point,
`P_k(x) = k!/(n − 1)_k |x|ᵏ C_k^{((n−1)/2)}(x₀/|x|)`, `|x| = √(x₀² + |x|²)` the norm of the
paravector (at `x = 0` both sides are `0` for `k ≥ 1`; at `n = 1` both sides are `0` for
`k ≥ 1`). The paper prints the Gegenbauer argument as the paravector `x/|x|`, which is false
(`ckRealize_harmonicAppellPolynomial_one_ne_printed`), and assumes `|x| < 1`, which is not needed.
The proof is the expansion `C_k^μ(cos θ) = ∑_s (μ)_{k−s} (μ)_s/((k−s)! s!) e^{i(k−2s)θ}` in the
complex model `z = x₀ + i|x|`, not the generating-function comparison of the paper. -/
theorem ckRealize_harmonicAppellPolynomial_eq_gegenbauer (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckRealize n (harmonicAppellPolynomial n k) p =
      (k.factorial / (ascPochhammer ℝ k).eval ((n : ℝ) - 1) *
        √(p.1 ^ 2 + euclideanNormSq p.2) ^ k *
          (gegenbauerPolynomial (((n : ℝ) - 1) / 2) k).eval
            (p.1 / √(p.1 ^ 2 + euclideanNormSq p.2))) • (1 : EuclideanCliffordAlgebra n) := by
  rw [ckRealize_harmonicAppellPolynomial]
  simp only [smoothAxial, zero_smul, add_zero]
  congr 1
  have h := harmonicAppellAxial_eq_gegenbauer n k p.1 (√(euclideanNormSq p.2))
  rwa [Real.sq_sqrt (euclideanNormSq_nonneg _)] at h

/-- **[DG26, Proposition 6.6, p. 21] as printed is false**: there the Gegenbauer polynomial is
evaluated at the unit paravector `x/|x|`. For `n ≥ 2`, `k = 1` and every point `(0, x)` with
`x ≠ 0`, the printed right-hand side is `x ≠ 0`, while `P_1 = x₀` vanishes there. -/
theorem ckRealize_harmonicAppellPolynomial_one_ne_printed (hn : 2 ≤ n)
    {p : ℝ × EuclideanPoint n} (h0 : p.1 = 0) (hx : p.2 ≠ 0) :
    ckRealize n (harmonicAppellPolynomial n 1) p ≠
      ((Nat.factorial 1 / (ascPochhammer ℝ 1).eval ((n : ℝ) - 1)) *
          √(p.1 ^ 2 + euclideanNormSq p.2)) •
        Polynomial.aeval ((√(p.1 ^ 2 + euclideanNormSq p.2))⁻¹ •
            (p.1 • (1 : EuclideanCliffordAlgebra n) +
              CliffordAlgebra.ι (euclideanQuadraticForm n) p.2))
          (gegenbauerPolynomial (((n : ℝ) - 1) / 2) 1) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := euclideanNormSq_pos hx
  have hρ : 0 < √(p.1 ^ 2 + euclideanNormSq p.2) := Real.sqrt_pos.2 (by positivity)
  have hι : CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ≠ 0 := by
    intro h
    have h2 := ι_mul_ι_self p.2
    rw [h, zero_mul] at h2
    rcases smul_eq_zero.1 h2.symm with h3 | h3
    · linarith
    · exact one_ne_zero h3
  have hR : ((Nat.factorial 1 / (ascPochhammer ℝ 1).eval ((n : ℝ) - 1)) *
          √(p.1 ^ 2 + euclideanNormSq p.2)) •
        Polynomial.aeval ((√(p.1 ^ 2 + euclideanNormSq p.2))⁻¹ •
            (p.1 • (1 : EuclideanCliffordAlgebra n) +
              CliffordAlgebra.ι (euclideanQuadraticForm n) p.2))
          (gegenbauerPolynomial (((n : ℝ) - 1) / 2) 1) =
        CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
    rw [gegenbauerPolynomial_one, aeval_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, h0, zero_smul, zero_add, smul_smul, smul_smul, ascPochhammer_one,
      eval_X, Nat.factorial_one, Nat.cast_one]
    convert one_smul ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) using 2
    have : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  rw [hR, ckRealize_harmonicAppellPolynomial_eq_gegenbauer, h0, gegenbauerPolynomial_one]
  simp only [zero_div, eval_mul, eval_C, eval_X, mul_zero, zero_smul]
  exact hι.symm

/-! ## Theorem 6.5: the Riesz potential -/

/-- **[DG26, Theorem 6.5, p. 20]**: for `|x| < 1`, in coordinates,
`|1 − x|^{−(n−1)} = ∑_k (n − 1)_k/k! P_k(x)`, `|1 − x| = √((1 − x₀)² + |x|²)`, every `n ≥ 1`
(at `n = 1` only `P₀ = 1` contributes). Proved from Proposition 6.6 and the generating function
of the Gegenbauer polynomials. -/
theorem hasSum_harmonicAppellPolynomial (hn : n ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ^ 2 + euclideanNormSq p.2 < 1) :
    HasSum (fun k => ((ascPochhammer ℝ k).eval ((n : ℝ) - 1) / k.factorial) •
        euclideanCliffordCoordinateEquiv n (ckRealize n (harmonicAppellPolynomial n k) p))
      (√((1 - p.1) ^ 2 + euclideanNormSq p.2) ^ (-((n : ℝ) - 1)) •
        euclideanCliffordCoordinateEquiv n 1) := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · convert hasSum_single 0 fun k hk => ?_ using 1
    · simp [harmonicAppellPolynomial_zero]
    · simp [hk]
  · have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hq := euclideanNormSq_nonneg p.2
    set ρ := √(p.1 ^ 2 + euclideanNormSq p.2) with hρ
    have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρsq : ρ ^ 2 = p.1 ^ 2 + euclideanNormSq p.2 := Real.sq_sqrt (by positivity)
    have hρ1 : ρ < 1 := by nlinarith
    have hp1 : |p.1| ≤ ρ := Real.abs_le_sqrt (by linarith)
    have ht : |p.1 / ρ| ≤ 1 := by
      rw [abs_div, abs_of_nonneg hρ0]
      exact div_le_one_of_le₀ hp1 hρ0
    have htρ : p.1 / ρ * ρ = p.1 := by
      rcases hρ0.lt_or_eq with h | h
      · field_simp
      · have h1 : p.1 = 0 := abs_nonpos_iff.1 (h ▸ hp1)
        rw [h1, zero_div, zero_mul]
    have hD : 1 - 2 * (p.1 / ρ) * ρ + ρ ^ 2 = (1 - p.1) ^ 2 + euclideanNormSq p.2 := by
      linear_combination (-2) * htρ + hρsq
    have hDpos : 0 < (1 - p.1) ^ 2 + euclideanNormSq p.2 := by
      have h1 : 0 < 1 - p.1 := by linarith [le_abs_self p.1]
      have := pow_pos h1 2
      linarith
    have hR : √((1 - p.1) ^ 2 + euclideanNormSq p.2) ^ (-((n : ℝ) - 1)) =
        1 / ((1 - p.1) ^ 2 + euclideanNormSq p.2) ^ (((n : ℝ) - 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hDpos.le,
        show 1 / 2 * -((n : ℝ) - 1) = -(((n : ℝ) - 1) / 2) by ring, Real.rpow_neg hDpos.le,
        one_div]
    have hG := hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one (((n : ℝ) - 1) / 2) ht
      (z := ρ) (by rwa [abs_of_nonneg hρ0])
    rw [hR, ← hD]
    convert hG.smul_const (euclideanCliffordCoordinateEquiv n 1) using 1
    funext k
    rw [ckRealize_harmonicAppellPolynomial_eq_gegenbauer, ← hρ, map_smul, smul_smul]
    congr 1
    have hP : 0 < (ascPochhammer ℝ k).eval ((n : ℝ) - 1) := ascPochhammer_pos k _ (by linarith)
    field_simp

end CliffordAnalysis
