/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PotentialClosedForms
public import ClassicalAnalysis.HalfSpace.PotentialLowDim
public import ClassicalAnalysis.PotentialTheory.LogFundamental
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# The upstream potentials in `ℝ³₊`

The potentials of the chain of [BDeBDeS14] in `ℝ³₊` (`m = 2`), where the Fourier definition of
`ClassicalAnalysis/HalfSpace/PotentialChain.lean` stops at `A₀`, `B₀` (`σ_k` is not locally
integrable for `k ≥ 1`) and [BDeBDeS14b, §3] computes the upstream potentials directly. Points of
`ℝ³₊` are `(x̲, x₀) : ℝ² × ℝ`, `r = |x̲|`, `R = √(x₀² + r²)`.

* `boundaryAlpha3`, `boundaryBeta3`, `boundaryA3` — the boundary values `a_j` of [BDeBDeS14b,
  Remark 3.2], with the recursions of `α_{2k}`, `β_{2k}` and their closed forms
  (`boundaryAlpha3_eq`, `boundaryBeta3_eq`);
* `potA3`, `potentialA3` — **the potentials `A_j`**: Green's function `A₀ = −1/(2πR)` and, for
  `j ≥ 1`, the Taylor form `A_{n+1} = ∑_{p+q=n} (x₀^p/p!)(a_{q+1} − (−1)^q J_q/(2π q!))`,
  `J_q = ∫₀^{x₀} s^q/√(s² + r²) ds` (`potJ3`, the normalized moments, by their reduction formula);
  `hasDerivAt_potA3`, `tendsto_potA3` — the two conditions the paper imposes, `∂_{x₀}A_{j+1} = A_j`
  and `A_{j+1} → a_{j+1}` as `x₀ → 0+`; `eq_potA3_of_hasDerivAt` — they determine `A_{j+1}`;
* **Proposition 3.1**: `two_pi_mul_potentialA3_eq` — `2πA_j = P_j ln(x₀ + R) + Q_j R + S_j` with
  the polynomials `profileP3`, `profileQ3`, `profileS3` of the shapes printed (`profileP3_eq_coeff`,
  `profileQ3_eq_coeff`, `profileS3`, coefficients `coeffP3`, `coeffQ3`, `coeffS3`); the equations
  (3.2)–(3.9): `hasDerivAt_profileP3`, `hasDerivAt_profileS3`, `profileQ3_equation` (the printed
  right side `(x₀² + r²)∂_{x₀}Q_{j−1}` refuted, `not_profileQ3_equation_printed`),
  `profileQ3_two_mul_zero`, `coeffP3_coeffS3_two_mul_add_one`;
* the closed forms `potentialA3_one`, `potentialA3_two`, `two_pi_mul_potentialA3_three` … `_six`;
* Green's function and its conjugate: `chainKernelA_zero_eq_potentialA3`, `upPotF_two` ((3.1)),
  `chainKernelB_zero_eq_potentialB3`; `potentialB3` — `B₀`, `B₁`, `B₂`, with `potentialB3_one_eq`
  the printed forms of `B₁`; their derivatives (`fderiv_potentialA3_one_time`,
  `neg_fderiv_potentialA3_one_coord`, …, `sum_fderiv_potentialB3_two`,
  `fderiv_potentialB3_two_comm`):
  `∂_{x₀}A₁ = A₀`, `−∂ᵢA₁ = B₀⁽ⁱ⁾`, `∂_{x₀}B₁ = B₀`, `div B₁ = A₀`, `curl B₁ = 0`, and the same one
  step up, the data of the generalized Cauchy–Riemann system; `contDiffOn_potentialA3`,
  `contDiffOn_potentialB3` — smoothness on `x₀ > 0`;
* the boundary values: `tendsto_integral_potentialA3` (every `j ≥ 1`), `boundaryB3`,
  `tendsto_potentialB3`, `tendsto_integral_potentialB3` — the limits against Schwartz functions,
  by dominated convergence (`tendsto_integral_of_le_sum_rpow`,
  `integrable_mul_schwartz_of_norm_le_sum`);
* Properties 4 (i), 5 (i) in the families `T*`, `U*` ([BDeS04b]):
  `integral_boundaryA3_one_mul_lineDeriv` (`−∂a₁ = b₀`),
  `sum_integral_boundaryB3_one_mul_lineDeriv`,
  `integral_boundaryB3_one_mul_lineDeriv_comm` (`−∂b₁ = a₀`),
  `integral_boundaryA3_two_mul_lineDeriv` (`−∂a₂ = b₁`),
  `sum_integral_boundaryB3_two_mul_lineDeriv`,
  `integral_boundaryB3_two_mul_lineDeriv_comm` (`−∂b₂ = a₁`, through the derivative in `s` of
  `div(|x|^s ω) = (s + 1)|x|^{s−1}`); `integral_boundaryA3_one_mul_neg_laplacian` — `a₁` is the
  fundamental solution of `−Δ₂`.

The dimension-free tools (Taylor sums, derivatives along lines, dominated convergence) are in
`ClassicalAnalysis/HalfSpace/PotentialLowDim.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Finset
open scoped SchwartzMap LineDeriv InnerProductSpace Nat Laplacian

namespace ClassicalAnalysis

local notation "𝔼₂" => EuclideanSpace ℝ (Fin 2)

/-! ## The boundary values `a_j` -/

/-- **`α_{2k}`** of [BDeBDeS14b, Remark 3.2], at index `k`: `α₀ = −1/(2π²)`,
`α_{2k+2} = −(1/(2π))(1/(2k + 2))α_{2k}`. -/
def boundaryAlpha3 : ℕ → ℝ
  | 0 => -1 / (2 * π ^ 2)
  | k + 1 => -(1 / (2 * π)) * (1 / (2 * (k : ℝ) + 2)) * boundaryAlpha3 k

/-- **`β_{2k}`** of [BDeBDeS14b, Remark 3.2], at index `k`: `β₀ = 0`,
`β_{2k+2} = −(1/(2π))(1/(2k + 2))(β_{2k} − α_{2k}/(k + 1))`. -/
def boundaryBeta3 : ℕ → ℝ
  | 0 => 0
  | k + 1 => -(1 / (2 * π)) * (1 / (2 * (k : ℝ) + 2)) *
      (boundaryBeta3 k - 1 / ((k : ℝ) + 1) * boundaryAlpha3 k)

/-- `α_{2k} = (−1)^{k+1}/(2^{2k+1}π^{k+2}k!)`. -/
theorem boundaryAlpha3_eq (k : ℕ) :
    boundaryAlpha3 k = (-1) ^ (k + 1) / (2 ^ (2 * k + 1) * π ^ (k + 2) * k !) := by
  have hπ := pi_pos
  induction k with
  | zero => simp [boundaryAlpha3]
  | succ k ih =>
    rw [boundaryAlpha3, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The recursions of [BDeBDeS14b, Remark 3.2]: `α₀ = −1/(2π²)`, `β₀ = 0`,
`α_{2k+2} = −(1/(2π))(1/(2k + 2))α_{2k}`,
`β_{2k+2} = −(1/(2π))(1/(2k + 2))(β_{2k} − α_{2k}/(k + 1))`. -/
theorem boundaryAlpha3_beta3_recursion (k : ℕ) :
    boundaryAlpha3 0 = -1 / (2 * π ^ 2) ∧ boundaryBeta3 0 = 0 ∧
      boundaryAlpha3 (k + 1) = -(1 / (2 * π)) * (1 / (2 * k + 2)) * boundaryAlpha3 k ∧
      boundaryBeta3 (k + 1) = -(1 / (2 * π)) * (1 / (2 * k + 2)) *
        (boundaryBeta3 k - 1 / (k + 1) * boundaryAlpha3 k) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `β_{2k} = (−1)^k H_k/(2^{2k+1}π^{k+2}k!)`, `H_k = ∑_{n=1}^k 1/n`. -/
theorem boundaryBeta3_eq (k : ℕ) :
    boundaryBeta3 k = (-1) ^ k * (harmonic k : ℝ) / (2 ^ (2 * k + 1) * π ^ (k + 2) * k !) := by
  have hπ := pi_pos
  induction k with
  | zero => simp [boundaryBeta3]
  | succ k ih =>
    rw [boundaryBeta3, ih, boundaryAlpha3_eq, harmonic_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- **The boundary values `a_j` in `ℝ³₊`** [BDeBDeS14b, Remark 3.2], quoted from the paper's
reference [2]:
`a₀ = −1/(2πr)`, `a_{2k+1} = (α_{2k} ln r + β_{2k})(π^{k+1}/k!) r^{2k}`,
`a_{2k} = (−1)^{k+1}(1/(2π)) r^{2k−1}/((2k − 1)!!)²`. -/
def boundaryA3 : ℕ → ℝ → ℝ
  | 0, r => -1 / (2 * π * r)
  | j + 1, r => if Even j then
      (boundaryAlpha3 (j / 2) * Real.log r + boundaryBeta3 (j / 2)) * π ^ (j / 2 + 1) /
        (j / 2)! * r ^ j
    else (-1) ^ (j / 2) / (2 * π) * r ^ j / ((j‼ : ℕ) : ℝ) ^ 2

theorem boundaryA3_two_mul_add_one (k : ℕ) (r : ℝ) :
    boundaryA3 (2 * k + 1) r =
      (boundaryAlpha3 k * Real.log r + boundaryBeta3 k) * π ^ (k + 1) / k ! * r ^ (2 * k) := by
  simp [boundaryA3, Nat.mul_div_cancel_left k two_pos]

theorem boundaryA3_two_mul_add_two (k : ℕ) (r : ℝ) :
    boundaryA3 (2 * k + 2) r =
      (-1) ^ k / (2 * π) * r ^ (2 * k + 1) / (((2 * k + 1)‼ : ℕ) : ℝ) ^ 2 := by
  have h : ¬ Even (2 * k + 1) := by simp
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp only [boundaryA3, h, ite_false, h2]

/-- `a_{2k} = (−1)^{k+1}(1/(2π)) r^{2k−1}/((2k − 1)!!)²` for `k ≥ 1`, as printed. -/
theorem boundaryA3_two_mul {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    boundaryA3 (2 * k) r =
      (-1) ^ (k + 1) / (2 * π) * r ^ (2 * k - 1) / (((2 * k - 1)‼ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k + 1) = 2 * k + 2 by ring, boundaryA3_two_mul_add_two,
    show 2 * k + 2 - 1 = 2 * k + 1 by omega, pow_succ, pow_succ]
  ring

/-! ## The moments `J_i(t, r)/i! = (1/i!)∫₀ᵗ sⁱ/√(s² + r²) ds` -/

/-- **The normalized moments** `jₙ(i) = J_i/i!`, `J_i(t, r) = ∫₀ᵗ sⁱ/√(s² + r²) ds`, by the
reduction `J_{i+2} = t^{i+1}√(t² + r²)/(i + 2) − ((i + 1)/(i + 2))r²J_i`, `J₀ = ln(t + √(t² + r²))
− ln r`, `J₁ = √(t² + r²) − r` (`hasDerivAt_potJ3`, `potJ3_zero`). -/
def potJ3 : ℕ → ℝ → ℝ → ℝ
  | 0, t, r => Real.log (t + √(t ^ 2 + r ^ 2)) - Real.log r
  | 1, t, r => √(t ^ 2 + r ^ 2) - r
  | i + 2, t, r => t ^ (i + 1) * √(t ^ 2 + r ^ 2) / (((i : ℝ) + 2) * (i + 2)!) -
      r ^ 2 * potJ3 i t r / ((i : ℝ) + 2) ^ 2

/-- The polynomial part `σ_i` of `jₙ(i)`, the coefficient of `√(t² + r²)`. -/
def potSigma3 : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, _, _ => 1
  | i + 2, t, r => t ^ (i + 1) / (((i : ℝ) + 2) * (i + 2)!) -
      r ^ 2 * potSigma3 i t r / ((i : ℝ) + 2) ^ 2

/-- The coefficient `γ_i` of `rⁱ(ln(t + √(t² + r²)) − ln r)` in `jₙ(i)`. -/
def potGamma3 : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | i + 2 => -potGamma3 i / ((i : ℝ) + 2) ^ 2

/-- The coefficient `e_i` of `rⁱ` in `jₙ(i)`. -/
def potE3 : ℕ → ℝ
  | 0 => 0
  | 1 => -1
  | i + 2 => -potE3 i / ((i : ℝ) + 2) ^ 2

theorem sqrt_sq_add_sq_pos (t : ℝ) {r : ℝ} (hr : 0 < r) : 0 < √(t ^ 2 + r ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

theorem sq_sqrt_sq_add_sq (t r : ℝ) : √(t ^ 2 + r ^ 2) ^ 2 = t ^ 2 + r ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- `t + √(t² + r²) > 0` for `r > 0`. -/
theorem add_sqrt_sq_add_sq_pos (t : ℝ) {r : ℝ} (hr : 0 < r) : 0 < t + √(t ^ 2 + r ^ 2) := by
  have h1 : |t| < √(t ^ 2 + r ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  linarith [neg_abs_le t]

theorem hasDerivAt_sqrt_sq_add_sq (t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => √(t ^ 2 + r ^ 2)) (t / √(t ^ 2 + r ^ 2)) t := by
  have h := ((hasDerivAt_pow 2 t).add_const (r ^ 2)).sqrt (by positivity)
  convert h using 1
  field_simp
  ring

/-- `d/dt ln(t + √(t² + r²)) = 1/√(t² + r²)`. -/
theorem hasDerivAt_log_add_sqrt (t : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => Real.log (t + √(t ^ 2 + r ^ 2))) (1 / √(t ^ 2 + r ^ 2)) t := by
  have hR := sqrt_sq_add_sq_pos t hr
  have hS := add_sqrt_sq_add_sq_pos t hr
  have h := ((hasDerivAt_id t).add (hasDerivAt_sqrt_sq_add_sq t hr)).log hS.ne'
  convert h using 1
  · rfl
  show 1 / √(t ^ 2 + r ^ 2) = (1 + t / √(t ^ 2 + r ^ 2)) / (t + √(t ^ 2 + r ^ 2))
  field_simp
  ring

/-- **`d/dt jₙ(i) = tⁱ/(i! √(t² + r²))`**. -/
theorem hasDerivAt_potJ3 {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ∀ i : ℕ, HasDerivAt (fun t => potJ3 i t r) (t ^ i / (i ! * √(t ^ 2 + r ^ 2))) t
  | 0 => by
    simpa [potJ3] using (hasDerivAt_log_add_sqrt t hr).sub_const (Real.log r)
  | 1 => ((hasDerivAt_sqrt_sq_add_sq t hr).sub_const r).congr_deriv (by simp)
  | i + 2 => by
    have hR := sqrt_sq_add_sq_pos t hr
    have hR2 := sq_sqrt_sq_add_sq t r
    have ih := hasDerivAt_potJ3 hr t i
    have h := (((hasDerivAt_pow (i + 1) t).mul (hasDerivAt_sqrt_sq_add_sq t hr)).div_const
      (((i : ℝ) + 2) * (i + 2)!)).sub ((ih.const_mul (r ^ 2)).div_const (((i : ℝ) + 2) ^ 2))
    convert h using 1
    · rfl
    · rw [Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      field_simp
      simp only [hR2]
      ring

theorem potJ3_zero {r : ℝ} (hr : 0 ≤ r) : ∀ i : ℕ, potJ3 i 0 r = 0
  | 0 => by simp [potJ3, Real.sqrt_sq hr]
  | 1 => by simp [potJ3, Real.sqrt_sq hr]
  | i + 2 => by simp [potJ3, potJ3_zero hr i]

/-- `jₙ(i) = σ_i √(t² + r²) + γ_i rⁱ(ln(t + √(t² + r²)) − ln r) + e_i rⁱ`. -/
theorem potJ3_eq (t r : ℝ) : ∀ i : ℕ, potJ3 i t r = potSigma3 i t r * √(t ^ 2 + r ^ 2) +
    potGamma3 i * r ^ i * (Real.log (t + √(t ^ 2 + r ^ 2)) - Real.log r) + potE3 i * r ^ i
  | 0 => by simp [potJ3, potSigma3, potGamma3, potE3]
  | 1 => by simp [potJ3, potSigma3, potGamma3, potE3]; ring
  | i + 2 => by
    rw [potJ3, potJ3_eq t r i, potSigma3, potGamma3, potE3]
    ring

theorem potGamma3_two_mul (l : ℕ) : potGamma3 (2 * l) = (-1) ^ l / (4 ^ l * (l ! : ℝ) ^ 2) := by
  induction l with
  | zero => simp [potGamma3]
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + 2 by ring, potGamma3, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

theorem potGamma3_two_mul_add_one (l : ℕ) : potGamma3 (2 * l + 1) = 0 := by
  induction l with
  | zero => simp [potGamma3]
  | succ l ih => rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, potGamma3, ih]; simp

theorem potE3_two_mul (l : ℕ) : potE3 (2 * l) = 0 := by
  induction l with
  | zero => simp [potE3]
  | succ l ih => rw [show 2 * (l + 1) = 2 * l + 2 by ring, potE3, ih]; simp

theorem potE3_two_mul_add_one (l : ℕ) :
    potE3 (2 * l + 1) = (-1) ^ (l + 1) / (((2 * l + 1)‼ : ℕ) : ℝ) ^ 2 := by
  induction l with
  | zero => simp [potE3]
  | succ l ih =>
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 2 by ring, potE3, ih, Nat.doubleFactorial_add_two]
    push_cast
    have : (((2 * l + 1)‼ : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-! ## The potentials `A_j` -/

/-- **The upstream potentials of `ℝ³₊`** as functions of `(x₀, r)`, `r = |x̲|`: Green's function
`A₀ = −1/(2π√(x₀² + r²))` and, for `j = n + 1`, the Taylor form
`A_{n+1} = ∑_{p+q=n} (x₀^p/p!)(a_{q+1}(r) − (−1)^q jₙ(q)/(2π))`, the function determined by the two
conditions the paper imposes, `∂_{x₀}A_{n+1} = A_n` and `A_{n+1}(0, r) = a_{n+1}(r)`
(`hasDerivAt_potA3`, `potA3_zero_time`, `eq_potA3_of_hasDerivAt`). -/
def potA3 : ℕ → ℝ → ℝ → ℝ
  | 0, t, r => -1 / (2 * π * √(t ^ 2 + r ^ 2))
  | n + 1, t, r => ∑ x ∈ antidiagonal n, t ^ x.1 / x.1 ! *
      (boundaryA3 (x.2 + 1) r - (-1) ^ x.2 * potJ3 x.2 t r / (2 * π))

/-- **The potential `A_j` of `ℝ³₊`** at `(x̲, x₀)`. -/
def potentialA3 (j : ℕ) (q : 𝔼₂ × ℝ) : ℝ := potA3 j q.2 ‖q.1‖

/-- **`∂_{x₀}A_{n+1} = A_n`** in `ℝ³₊`, for every `x₀` and `r > 0`. -/
theorem hasDerivAt_potA3 (n : ℕ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (fun t => potA3 (n + 1) t r) (potA3 n t r) t := by
  have hR := sqrt_sq_add_sq_pos t hr
  have hF : ∀ q, HasDerivAt (fun t => boundaryA3 (q + 1) r - (-1) ^ q * potJ3 q t r / (2 * π))
      (-((-1) ^ q * (t ^ q / (q ! * √(t ^ 2 + r ^ 2))) / (2 * π))) t := fun q => by
    simpa using (((hasDerivAt_potJ3 hr t q).const_mul ((-1 : ℝ) ^ q)).div_const (2 * π)).const_sub
      (boundaryA3 (q + 1) r)
  have hsum : ∀ N, 1 ≤ N → ∑ x ∈ antidiagonal N, t ^ x.1 / x.1 ! *
      (-((-1) ^ x.2 * (t ^ x.2 / (x.2 ! * √(t ^ 2 + r ^ 2))) / (2 * π))) = 0 := fun N hN => by
    have := sum_antidiagonal_neg_one_pow_div_factorial (N := N) hN
    calc _ = ∑ x ∈ antidiagonal N, -(t ^ N / (2 * π * √(t ^ 2 + r ^ 2))) *
          ((-1 : ℝ) ^ x.2 / (x.1 ! * x.2 !)) := Finset.sum_congr rfl fun x hx => by
            rw [← (Finset.mem_antidiagonal.1 hx), pow_add]; field_simp
      _ = 0 := by rw [← Finset.mul_sum, this, mul_zero]
  cases n with
  | zero =>
    convert (hF 0) using 1
    · funext s; simp [potA3]
    · simp [potA3]; field_simp
  | succ n =>
    have h := hasDerivAt_sum_antidiagonal n (t := t)
      (F := fun q t => boundaryA3 (q + 1) r - (-1) ^ q * potJ3 q t r / (2 * π))
      (F' := fun q t => -((-1) ^ q * (t ^ q / (q ! * √(t ^ 2 + r ^ 2))) / (2 * π))) hF
    rw [hsum (n + 1) (by omega), add_zero] at h
    exact h

theorem potA3_zero_time (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    potA3 (n + 1) 0 r = boundaryA3 (n + 1) r := by
  rw [potA3, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
  simp [potJ3_zero hr]

theorem continuous_potA3 (n : ℕ) {r : ℝ} (hr : 0 < r) : Continuous fun t => potA3 n t r := by
  cases n with
  | zero =>
    exact continuous_const.div (continuous_const.mul ((continuous_pow 2).add
      continuous_const).sqrt) fun t => by have := sqrt_sq_add_sq_pos t hr; positivity
  | succ n => exact continuous_iff_continuousAt.2 fun t => (hasDerivAt_potA3 n hr t).continuousAt

/-- **The boundary value**: `A_{n+1}(x₀, r) → a_{n+1}(r)` as `x₀ → 0+`. -/
theorem tendsto_potA3 (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t => potA3 (n + 1) t r) (𝓝[>] 0) (𝓝 (boundaryA3 (n + 1) r)) := by
  rw [← potA3_zero_time n hr.le]
  exact (continuous_potA3 (n + 1) hr).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **The two conditions determine the potential**: a function of `x₀ > 0` with derivative `A_n`
and limit `a_{n+1}` as `x₀ → 0+` is `A_{n+1}`. -/
theorem eq_potA3_of_hasDerivAt (n : ℕ) {r : ℝ} (hr : 0 < r) {F : ℝ → ℝ}
    (hF : ∀ t, 0 < t → HasDerivAt F (potA3 n t r) t)
    (hF0 : Tendsto F (𝓝[>] 0) (𝓝 (boundaryA3 (n + 1) r))) {t : ℝ} (ht : 0 < t) :
    F t = potA3 (n + 1) t r :=
  eq_of_hasDerivAt_of_tendsto_filter (l := 𝓝[>] 0) self_mem_nhdsWithin hF
    (fun s _ => hasDerivAt_potA3 n hr s) hF0 (tendsto_potA3 n hr) ht

/-! ## Proposition 3.1: `2πA_j = P_j ln(x₀ + √(x₀² + r²)) + Q_j √(x₀² + r²) + S_j` -/

/-- The coefficient `p_j` of `r^{2l}x₀^{j−1−2l}` in `P_j`:
`(−1)^{l+1}/(4^l (l!)² (j − 1 − 2l)!)`. -/
def coeffP3 (j l : ℕ) : ℝ := (-1) ^ (l + 1) / (4 ^ l * (l ! : ℝ) ^ 2 * (j - 1 - 2 * l)!)

/-- The coefficient `s_j` of `r^{2l}x₀^{j−1−2l}` in `S_j`: `2πβ_{2l}π^{l+1}/(l!(j − 1 − 2l)!)`. -/
def coeffS3 (j l : ℕ) : ℝ :=
  2 * π * boundaryBeta3 l * π ^ (l + 1) / l ! / (j - 1 - 2 * l)!

/-- **`P_j(x₀, r²) = ∑_l p_j^{j−1−2l} r^{2l}x₀^{j−1−2l}`**, the coefficient of
`ln(x₀ + √(x₀² + r²))`. -/
def profileP3 (j : ℕ) (t r : ℝ) : ℝ :=
  ∑ l ∈ range ((j + 1) / 2), coeffP3 j l * r ^ (2 * l) * t ^ (j - 1 - 2 * l)

/-- **`S_j(x₀, r²) = ∑_{l ≥ 1} s_j^{j−1−2l} r^{2l}x₀^{j−1−2l}`**, the polynomial part. -/
def profileS3 (j : ℕ) (t r : ℝ) : ℝ :=
  ∑ l ∈ Ico 1 ((j + 1) / 2), coeffS3 j l * r ^ (2 * l) * t ^ (j - 1 - 2 * l)

/-- **`Q_j(x₀, r²)`**, the coefficient of `√(x₀² + r²)`:
`Q_{n+1} = −∑_{p+q=n} (x₀^p/p!)(−1)^q σ_q`. -/
def profileQ3 : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, t, r => -∑ x ∈ antidiagonal n, t ^ x.1 / x.1 ! * ((-1) ^ x.2 * potSigma3 x.2 t r)

/-- The coefficients `d_{q,m}` of `σ_q = ∑_m d_{q,m} r^{2m}x₀^{q−1−2m}`. -/
def potSigmaCoeff3 : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ + 1 => 0
  | i + 2, 0 => 1 / (((i : ℝ) + 2) * (i + 2)!)
  | i + 2, m + 1 => -potSigmaCoeff3 i m / ((i : ℝ) + 2) ^ 2

/-- The coefficient `q_j` of `r^{2m}x₀^{j−2−2m}` in `Q_j`. -/
def coeffQ3 (j m : ℕ) : ℝ :=
  -∑ q ∈ Ico (2 * m + 1) j, (-1) ^ q * potSigmaCoeff3 q m / (j - 1 - q)!

theorem profileP3_eq_sum_antidiagonal (n : ℕ) (t r : ℝ) :
    profileP3 (n + 1) t r =
      -∑ x ∈ antidiagonal n, t ^ x.1 / x.1 ! * ((-1) ^ x.2 * potGamma3 x.2 * r ^ x.2) := by
  rw [sum_antidiagonal_eq_sum_range_snd (fun p q => t ^ p / p ! *
    ((-1) ^ q * potGamma3 q * r ^ q)), sum_range_eq_even_add_odd, profileP3]
  simp only [potGamma3_two_mul_add_one, mul_zero, zero_mul, Finset.sum_const_zero, add_zero,
    show n + 1 + 1 = n + 2 by ring, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [potGamma3_two_mul, coeffP3, show n + 1 - 1 - 2 * l = n - 2 * l by omega, pow_mul,
    pow_mul]
  have : ((n - 2 * l)! : ℝ) ≠ 0 := by positivity
  have : (l ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The polynomial part of the Taylor form, term by term. -/
def potSTerm3 (q : ℕ) (r : ℝ) : ℝ :=
  2 * π * boundaryA3 (q + 1) r + (-1) ^ q * potGamma3 q * r ^ q * Real.log r -
    (-1) ^ q * potE3 q * r ^ q

theorem potSTerm3_two_mul (l : ℕ) (r : ℝ) :
    potSTerm3 (2 * l) r = 2 * π * boundaryBeta3 l * π ^ (l + 1) / l ! * r ^ (2 * l) := by
  have hπ := pi_pos
  rw [potSTerm3, boundaryA3_two_mul_add_one, potGamma3_two_mul, potE3_two_mul, boundaryAlpha3_eq,
    pow_mul (-1 : ℝ), neg_one_sq, one_pow]
  have h4 : (4 : ℝ) ^ l = 2 ^ (2 * l) := by rw [pow_mul]; norm_num
  rw [h4]
  have : (l ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem potSTerm3_zero (r : ℝ) : potSTerm3 0 r = 0 := by
  simpa [boundaryBeta3] using potSTerm3_two_mul 0 r

theorem potSTerm3_two_mul_add_one (l : ℕ) (r : ℝ) : potSTerm3 (2 * l + 1) r = 0 := by
  rw [potSTerm3, show 2 * l + 1 + 1 = 2 * l + 2 by ring, boundaryA3_two_mul_add_two,
    potGamma3_two_mul_add_one, potE3_two_mul_add_one, pow_succ (-1 : ℝ) (2 * l), pow_mul,
    neg_one_sq, one_pow]
  have : (((2 * l + 1)‼ : ℕ) : ℝ) ≠ 0 := by positivity
  have := pi_pos
  field_simp
  ring

theorem profileS3_eq_sum_antidiagonal (n : ℕ) (t r : ℝ) :
    profileS3 (n + 1) t r = ∑ x ∈ antidiagonal n, t ^ x.1 / x.1 ! * potSTerm3 x.2 r := by
  rw [sum_antidiagonal_eq_sum_range_snd (fun p q => t ^ p / p ! * potSTerm3 q r),
    sum_range_eq_even_add_odd]
  simp only [potSTerm3_two_mul_add_one, mul_zero, Finset.sum_const_zero, add_zero]
  obtain ⟨M, hM⟩ : ∃ M, (n + 1 + 1) / 2 = M + 1 := ⟨(n + 2) / 2 - 1, by omega⟩
  rw [profileS3, hM, Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range,
    show M + 1 - 1 = M by omega]
  simp only [mul_zero, potSTerm3_zero, add_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [coeffS3, add_comm 1 l, potSTerm3_two_mul,
    show n + 1 - 1 - 2 * (l + 1) = n - 2 * (l + 1) by omega]
  ring

/-- **The representation of Proposition 3.1** in the Taylor form, for every `x₀` and `r > 0`. -/
theorem two_pi_mul_potA3_eq (n : ℕ) (t r : ℝ) :
    2 * π * potA3 (n + 1) t r = profileP3 (n + 1) t r * Real.log (t + √(t ^ 2 + r ^ 2)) +
      profileQ3 (n + 1) t r * √(t ^ 2 + r ^ 2) + profileS3 (n + 1) t r := by
  rw [profileP3_eq_sum_antidiagonal, profileS3_eq_sum_antidiagonal, profileQ3, potA3,
    Finset.mul_sum, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [potJ3_eq, potSTerm3]
  have := pi_pos
  field_simp
  ring

/-! ### The equations (3.2)–(3.9) -/

/-- **(3.2), (3.6)**: `∂_{x₀}P_{j+1} = P_j`, `j ≥ 1`. -/
theorem hasDerivAt_profileP3 {j : ℕ} (hj : 1 ≤ j) (r t : ℝ) :
    HasDerivAt (fun t => profileP3 (j + 1) t r) (profileP3 j t r) t := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  simp only [profileP3_eq_sum_antidiagonal]
  have h := hasDerivAt_sum_antidiagonal n (t := t) (F' := fun _ _ => 0)
    (F := fun q _ => (-1) ^ q * potGamma3 q * r ^ q) fun q => hasDerivAt_const _ _
  convert h.neg using 1
  simp

/-- **(3.3), (3.7)**: `∂_{x₀}S_{j+1} = S_j`, `j ≥ 1`. -/
theorem hasDerivAt_profileS3 {j : ℕ} (hj : 1 ≤ j) (r t : ℝ) :
    HasDerivAt (fun t => profileS3 (j + 1) t r) (profileS3 j t r) t := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  simp only [profileS3_eq_sum_antidiagonal]
  have h := hasDerivAt_sum_antidiagonal n (t := t) (F' := fun _ _ => 0)
    (F := fun q _ => potSTerm3 q r) fun q => hasDerivAt_const _ _
  simpa using h

theorem differentiable_potSigma3 (r : ℝ) : ∀ i : ℕ, Differentiable ℝ fun t => potSigma3 i t r
  | 0 => by simp only [potSigma3]; fun_prop
  | 1 => by simp only [potSigma3]; fun_prop
  | i + 2 => by
    have := differentiable_potSigma3 r i
    simp only [potSigma3]
    fun_prop

theorem differentiable_profileQ3 (j : ℕ) (r : ℝ) : Differentiable ℝ fun t => profileQ3 j t r := by
  cases j with
  | zero => simp only [profileQ3]; fun_prop
  | succ n =>
    simp only [profileQ3]
    have := differentiable_potSigma3 r
    fun_prop

/-- **(3.4), (3.8)**, corrected: `P_{j+1} + x₀Q_{j+1} + (x₀² + r²)∂_{x₀}Q_{j+1} =
(x₀² + r²)Q_j`, `j ≥ 1`, `r > 0`. -/
theorem profileQ3_equation {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    profileP3 (j + 1) t r + t * profileQ3 (j + 1) t r +
        (t ^ 2 + r ^ 2) * deriv (fun t => profileQ3 (j + 1) t r) t =
      (t ^ 2 + r ^ 2) * profileQ3 j t r := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  set R := √(t ^ 2 + r ^ 2) with hRdef
  have hR := sqrt_sq_add_sq_pos t hr
  have hR2 := sq_sqrt_sq_add_sq t r
  have h1 : HasDerivAt (fun t => 2 * π * potA3 (n + 1 + 1) t r) (2 * π * potA3 (n + 1) t r) t :=
    (hasDerivAt_potA3 (n + 1) hr t).const_mul _
  have hQ := (differentiable_profileQ3 (n + 1 + 1) r t).hasDerivAt
  have h2 := (((hasDerivAt_profileP3 (by omega : 1 ≤ n + 1) r t).mul
    (hasDerivAt_log_add_sqrt t hr)).add (hQ.mul (hasDerivAt_sqrt_sq_add_sq t hr))).add
      (hasDerivAt_profileS3 (by omega : 1 ≤ n + 1) r t)
  have he : (fun t => 2 * π * potA3 (n + 1 + 1) t r) = fun t =>
      profileP3 (n + 1 + 1) t r * Real.log (t + √(t ^ 2 + r ^ 2)) +
        profileQ3 (n + 1 + 1) t r * √(t ^ 2 + r ^ 2) + profileS3 (n + 1 + 1) t r :=
    funext fun s => two_pi_mul_potA3_eq (n + 1) s r
  rw [he] at h1
  have hu := h1.unique h2
  rw [two_pi_mul_potA3_eq n t r] at hu
  rw [← hR2]
  field_simp at hu
  linear_combination -hu

/-- **(3.4), (3.8)** as printed, with `∂_{x₀}Q_j` on the right, fails (at `j = 2`, `r = 1`,
`x₀ = 0`): the right side is `(x₀² + r²)Q_j` (`profileQ3_equation`). -/
theorem not_profileQ3_equation_printed :
    ¬ ∀ j : ℕ, 1 ≤ j → ∀ r : ℝ, 0 < r → ∀ t : ℝ,
      profileP3 (j + 1) t r + t * profileQ3 (j + 1) t r +
          (t ^ 2 + r ^ 2) * deriv (fun t => profileQ3 (j + 1) t r) t =
        (t ^ 2 + r ^ 2) * deriv (fun t => profileQ3 j t r) t := by
  intro h
  have h1 := h 2 (by norm_num) 1 one_pos 0
  rw [profileQ3_equation (by norm_num) one_pos] at h1
  have hQ : (fun t => profileQ3 2 t 1) = fun _ => 1 := by
    funext t; simp [profileQ3, Finset.Nat.sum_antidiagonal_succ, potSigma3]
  have h2 : profileQ3 2 0 1 = 1 := by simpa using congrFun hQ 0
  rw [hQ] at h1
  simp [h2] at h1

/-- `P_j(0, r²) = 0` for even `j`. -/
theorem profileP3_two_mul_zero (k : ℕ) (r : ℝ) : profileP3 (2 * k) 0 r = 0 := by
  rw [profileP3]
  refine Finset.sum_eq_zero fun l hl => ?_
  have := Finset.mem_range.1 hl
  rw [zero_pow (by omega), mul_zero]

/-- `S_j(0, r²) = 0` for even `j`. -/
theorem profileS3_two_mul_zero (k : ℕ) (r : ℝ) : profileS3 (2 * k) 0 r = 0 := by
  rw [profileS3]
  refine Finset.sum_eq_zero fun l hl => ?_
  have := (Finset.mem_Ico.1 hl).2
  rw [zero_pow (by omega), mul_zero]

/-- **(3.5)**: `q⁰_{2k} r^{2k−1} = 2πa_{2k}`, read as `Q_{2k}(0, r²) r = 2πa_{2k}(r)` (the
printed `s⁰_{2k}` is absent from `S_{2k}`, which vanishes at `x₀ = 0`), `k ≥ 1`, `r > 0`. -/
theorem profileQ3_two_mul_zero {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    profileQ3 (2 * k) 0 r * r = 2 * π * boundaryA3 (2 * k) r := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * k = n + 1 := ⟨2 * k - 1, by omega⟩
  have h := two_pi_mul_potA3_eq n 0 r
  rw [potA3_zero_time n hr.le, ← hn, profileP3_two_mul_zero, profileS3_two_mul_zero] at h
  rw [h]
  simp [Real.sqrt_sq hr.le]

/-- **(3.9)**: `p⁰_{2k+1} r^{2k} ln r + s⁰_{2k+1} r^{2k} = 2πa_{2k+1}(r)`. -/
theorem coeffP3_coeffS3_two_mul_add_one (k : ℕ) (r : ℝ) :
    coeffP3 (2 * k + 1) k * r ^ (2 * k) * Real.log r + coeffS3 (2 * k + 1) k * r ^ (2 * k) =
      2 * π * boundaryA3 (2 * k + 1) r := by
  rw [coeffP3, coeffS3, boundaryA3_two_mul_add_one, boundaryAlpha3_eq,
    show 2 * k + 1 - 1 - 2 * k = 0 by omega, Nat.factorial_zero, Nat.cast_one]
  have : (k ! : ℝ) ≠ 0 := by positivity
  have := pi_pos
  have h4 : (4 : ℝ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  rw [h4]
  field_simp
  ring

/-- **Proposition 3.1**, the shape of `P_j`: `j = 2k`: `P = p^{2k−1}x₀^{2k−1} + … + p¹r^{2k−2}x₀`,
`j = 2k + 1`: `P = p^{2k}x₀^{2k} + … + p⁰r^{2k}`. -/
theorem profileP3_eq_coeff (j : ℕ) (t r : ℝ) :
    profileP3 j t r = ∑ l ∈ range ((j + 1) / 2), coeffP3 j l * r ^ (2 * l) * t ^ (j - 1 - 2 * l) :=
  rfl

theorem potSigma3_eq_sum (t r : ℝ) : ∀ q : ℕ, potSigma3 q t r =
    ∑ m ∈ range ((q + 1) / 2), potSigmaCoeff3 q m * r ^ (2 * m) * t ^ (q - 1 - 2 * m)
  | 0 => by simp [potSigma3]
  | 1 => by simp [potSigma3, potSigmaCoeff3]
  | i + 2 => by
    rw [potSigma3, potSigma3_eq_sum t r i, show (i + 2 + 1) / 2 = (i + 1) / 2 + 1 by omega,
      Finset.sum_range_succ', Finset.mul_sum, Finset.sum_div, sub_eq_add_neg,
      ← Finset.sum_neg_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun m hm => ?_
      have := Finset.mem_range.1 hm
      rw [potSigmaCoeff3, show i + 2 - 1 - 2 * (m + 1) = i - 1 - 2 * m by omega,
        show 2 * (m + 1) = 2 * m + 2 by ring, pow_add]
      ring
    · simp [potSigmaCoeff3]
      field_simp

theorem potSigma3_two_mul_zero_time (l : ℕ) (r : ℝ) : potSigma3 (2 * l) 0 r = 0 := by
  rw [potSigma3_eq_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have := Finset.mem_range.1 hm
  rw [zero_pow (by omega), mul_zero]

/-- **Proposition 3.1**, the shape of `Q_j`: `j = 2k`: `Q = q^{2k−2}x₀^{2k−2} + … + q⁰r^{2k−2}`,
`j = 2k + 1`: `Q = q^{2k−1}x₀^{2k−1} + … + q¹r^{2k−2}x₀`. -/
theorem profileQ3_eq_coeff (j : ℕ) (t r : ℝ) :
    profileQ3 j t r = ∑ m ∈ range (j / 2), coeffQ3 j m * r ^ (2 * m) * t ^ (j - 2 - 2 * m) := by
  cases j with
  | zero => simp [profileQ3]
  | succ n =>
    rw [profileQ3, sum_antidiagonal_eq_sum_range_snd (fun p q => t ^ p / p ! *
      ((-1) ^ q * potSigma3 q t r))]
    simp only [potSigma3_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm' (t' := range ((n + 1) / 2)) (s' := fun m => Ico (2 * m + 1) (n + 1))
      (fun (q m : ℕ) => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [coeffQ3, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_neg_distrib, neg_inj]
    refine Finset.sum_congr rfl fun q hq => ?_
    have := Finset.mem_Ico.1 hq
    rw [show n + 1 - 1 - q = n - q by omega, show n + 1 - 2 - 2 * m = (n - q) + (q - 1 - 2 * m)
      by omega, pow_add]
    ring

/-- **[BDeBDeS14b, Proposition 3.1]** in the coefficient form of the paper: for `j ≥ 1`,
`2πA_j = P_j ln(x₀ + √(x₀² + r²)) + Q_j √(x₀² + r²) + S_j` with `P_j`, `Q_j`, `S_j` the
polynomials of the given shapes, `x₀ > 0`, `x̲ ≠ 0`. -/
theorem two_pi_mul_potentialA3_eq {j : ℕ} (hj : 1 ≤ j) (x : 𝔼₂) (t : ℝ) :
    2 * π * potentialA3 j (x, t) = profileP3 j t ‖x‖ * Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
      profileQ3 j t ‖x‖ * √(t ^ 2 + ‖x‖ ^ 2) + profileS3 j t ‖x‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact two_pi_mul_potA3_eq n t ‖x‖

/-- **[BDeBDeS14b, Proposition 3.1]** with the coefficients written out: `2πA_j = P_j ln(x₀ + R) +
Q_j R + S_j`, `P_j = ∑_{l<(j+1)/2} p r^{2l}x₀^{j−1−2l}`, `Q_j = ∑_{l<j/2} q r^{2l}x₀^{j−2−2l}`,
`S_j = ∑_{1≤l<(j+1)/2} s r^{2l}x₀^{j−1−2l}`. -/
theorem two_pi_mul_potentialA3_eq_coeff {j : ℕ} (hj : 1 ≤ j) (x : 𝔼₂) (t : ℝ) :
    2 * π * potentialA3 j (x, t) =
      (∑ l ∈ range ((j + 1) / 2), coeffP3 j l * ‖x‖ ^ (2 * l) * t ^ (j - 1 - 2 * l)) *
          Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        (∑ l ∈ range (j / 2), coeffQ3 j l * ‖x‖ ^ (2 * l) * t ^ (j - 2 - 2 * l)) *
          √(t ^ 2 + ‖x‖ ^ 2) +
        ∑ l ∈ Ico 1 ((j + 1) / 2), coeffS3 j l * ‖x‖ ^ (2 * l) * t ^ (j - 1 - 2 * l) := by
  rw [two_pi_mul_potentialA3_eq hj, profileQ3_eq_coeff]; rfl


/-! ### The potentials `A₁, …, A₆` in closed form -/

/-- `A₁ = −(1/(2π)) ln(x₀ + √(x₀² + r²))`. -/
theorem potentialA3_one (x : 𝔼₂) (t : ℝ) :
    potentialA3 1 (x, t) = -(1 / (2 * π)) * Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) := by
  have h := two_pi_mul_potentialA3_eq le_rfl x t
  have := pi_pos
  simp [profileP3, coeffP3, profileQ3, potSigma3, profileS3] at h
  field_simp
  linarith

/-- `A₂ = (1/(2π))(√(x₀² + r²) − x₀ ln(x₀ + √(x₀² + r²)))`. -/
theorem potentialA3_two (x : 𝔼₂) (t : ℝ) :
    potentialA3 2 (x, t) = 1 / (2 * π) * (√(t ^ 2 + ‖x‖ ^ 2) -
      t * Real.log (t + √(t ^ 2 + ‖x‖ ^ 2))) := by
  have h := two_pi_mul_potentialA3_eq (by norm_num : 1 ≤ 2) x t
  have := pi_pos
  simp [profileP3, coeffP3, profileQ3, Finset.Nat.sum_antidiagonal_succ, potSigma3, profileS3]
    at h
  field_simp
  linarith

/-- `2πA₃ = (−x₀²/2 + r²/4) LOG + (3/4)x₀ SQRT − r²/4`. -/
theorem two_pi_mul_potentialA3_three (x : 𝔼₂) (t : ℝ) :
    2 * π * potentialA3 3 (x, t) =
      (-(1 / 2) * t ^ 2 + 1 / 4 * ‖x‖ ^ 2) * Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        3 / 4 * t * √(t ^ 2 + ‖x‖ ^ 2) - 1 / 4 * ‖x‖ ^ 2 := by
  rw [two_pi_mul_potentialA3_eq (by norm_num)]
  have := pi_pos
  simp [profileP3, coeffP3, profileQ3, Finset.Nat.sum_antidiagonal_succ, potSigma3, profileS3,
    coeffS3, Finset.sum_range_succ, boundaryBeta3, boundaryAlpha3,
    Nat.factorial]
  field_simp
  ring

/-- `2πA₄ = (−x₀³/6 + r²x₀/4) LOG + ((11/36)x₀² − r²/9) SQRT − r²x₀/4`. -/
theorem two_pi_mul_potentialA3_four (x : 𝔼₂) (t : ℝ) :
    2 * π * potentialA3 4 (x, t) =
      (-(1 / 6) * t ^ 3 + 1 / 4 * ‖x‖ ^ 2 * t) * Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        (11 / 36 * t ^ 2 - 1 / 9 * ‖x‖ ^ 2) * √(t ^ 2 + ‖x‖ ^ 2) - 1 / 4 * ‖x‖ ^ 2 * t := by
  rw [two_pi_mul_potentialA3_eq (by norm_num)]
  have := pi_pos
  simp [profileP3, coeffP3, profileQ3, Finset.Nat.sum_antidiagonal_succ, potSigma3, profileS3,
    coeffS3, Finset.sum_range_succ, boundaryBeta3, boundaryAlpha3,
    Nat.factorial]
  field_simp
  ring

/-- `2πA₅ = (−x₀⁴/24 + r²x₀²/8 − r⁴/64) LOG + ((25/288)x₀³ − (55/576)r²x₀) SQRT − r²x₀²/8 +
(3/128)r⁴`. -/
theorem two_pi_mul_potentialA3_five (x : 𝔼₂) (t : ℝ) :
    2 * π * potentialA3 5 (x, t) =
      (-(1 / 24) * t ^ 4 + 1 / 8 * ‖x‖ ^ 2 * t ^ 2 - 1 / 64 * ‖x‖ ^ 4) *
          Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        (25 / 288 * t ^ 3 - 55 / 576 * ‖x‖ ^ 2 * t) * √(t ^ 2 + ‖x‖ ^ 2) -
          1 / 8 * ‖x‖ ^ 2 * t ^ 2 + 3 / 128 * ‖x‖ ^ 4 := by
  rw [two_pi_mul_potentialA3_eq (by norm_num)]
  have := pi_pos
  simp [profileP3, coeffP3, profileQ3, Finset.Nat.sum_antidiagonal_succ, potSigma3, profileS3,
    coeffS3, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, boundaryBeta3, boundaryAlpha3,
    Nat.factorial]
  field_simp
  ring

/-- `2πA₆ = (−x₀⁵/120 + r²x₀³/24 − r⁴x₀/64) LOG + ((137/7200)x₀⁴ − (607/14400)r²x₀² +
r⁴/225) SQRT − r²x₀³/24 + (3/128)r⁴x₀`. -/
theorem two_pi_mul_potentialA3_six (x : 𝔼₂) (t : ℝ) :
    2 * π * potentialA3 6 (x, t) =
      (-(1 / 120) * t ^ 5 + 1 / 24 * ‖x‖ ^ 2 * t ^ 3 - 1 / 64 * ‖x‖ ^ 4 * t) *
          Real.log (t + √(t ^ 2 + ‖x‖ ^ 2)) +
        (137 / 7200 * t ^ 4 - 607 / 14400 * ‖x‖ ^ 2 * t ^ 2 + 1 / 225 * ‖x‖ ^ 4) *
          √(t ^ 2 + ‖x‖ ^ 2) - 1 / 24 * ‖x‖ ^ 2 * t ^ 3 + 3 / 128 * ‖x‖ ^ 4 * t := by
  rw [two_pi_mul_potentialA3_eq (by norm_num)]
  have := pi_pos
  simp [profileP3, coeffP3, profileQ3, Finset.Nat.sum_antidiagonal_succ, potSigma3, profileS3,
    coeffS3, Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, boundaryBeta3, boundaryAlpha3,
    Nat.factorial]
  field_simp
  ring

/-! ## Green's function, its conjugate and the potentials `B₁`, `B₂` -/

/-- `c₂ = Γ(3/2)/π^{3/2} = 1/(2π)`. -/
theorem poissonConst_two : poissonConst 2 = 1 / (2 * π) := by
  have hπ := pi_pos
  have hG : Real.Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hP : π ^ (((2 : ℝ) + 1) / 2) = π * √π := by
    rw [show ((2 : ℝ) + 1) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hπ, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs : 0 < √π := Real.sqrt_pos.2 hπ
  simp only [poissonConst, Nat.cast_ofNat, hG, hP]
  field_simp

/-- **Green's function of `ℝ³₊`** [BDeBDeS14b, §3.3]: `A₀ = −1/(2π√(x₀² + r²))` is the
library's `A₀` at `m = 2`. -/
theorem chainKernelA_zero_eq_potentialA3 {t : ℝ} (ht : 0 < t) (x : 𝔼₂) :
    chainKernelA 0 (x, t) = (potentialA3 0 (x, t) : ℂ) := by
  rw [chainKernelA_zero_eq le_rfl ht x, potentialA3, potA3, poissonConst_two]
  congr 1
  have hR : 0 < t ^ 2 + ‖x‖ ^ 2 := by positivity
  rw [show -(((2 : ℕ) : ℝ) - 1) / 2 = -(1 / 2) by norm_num, Real.rpow_neg hR.le,
    ← Real.sqrt_eq_rpow]
  simp only [Nat.cast_ofNat]
  field_simp
  ring

/-- **(3.1)**: `F₂(v) = ∫₀^v η(1 + η²)^{−3/2} dη = v²/(√(1 + v²) + 1 + v²)`. -/
theorem upPotF_two (v : ℝ) : upPotF 2 v = v ^ 2 / (√(1 + v ^ 2) + 1 + v ^ 2) := by
  have hd : ∀ η ∈ uIcc (0 : ℝ) v, HasDerivAt (fun η : ℝ => -(1 + η ^ 2) ^ (-(1 / 2 : ℝ)))
      (η ^ (2 - 1) * (1 + η ^ 2) ^ (-((2 : ℕ) + 1 : ℝ) / 2)) η := fun η _ => by
    have h := (((hasDerivAt_pow 2 η).const_add 1).rpow_const (p := -(1 / 2 : ℝ))
      (Or.inl (by positivity))).neg
    convert h using 1
    rw [show -((2 : ℕ) + 1 : ℝ) / 2 = -(1 / 2) - 1 by norm_num, show (2 : ℕ) - 1 = 1 from rfl]
    push_cast
    ring
  rw [upPotF, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_upPotF_integrand 2).intervalIntegrable _ _)]
  have hs : 0 < √(1 + v ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, sub_neg_eq_add]
  field_simp
  linear_combination hs2

/-- **The conjugate potentials of `ℝ³₊`** [BDeBDeS14b, §3.3], coordinates `B_j⁽ⁱ⁾`, `j = 0, 1, 2`:
`B₀ = (1/(2π)) x̲/(R(x₀ + R))`, `B₁ = −(1/(2π)) x̲/(x₀ + R)`,
`B₂ = (x̲/(4π))(1/2 − x₀/(x₀ + R) − ln(x₀ + R))`, `R = √(x₀² + r²)`. -/
def potentialB3 (j : Fin 3) (i : Fin 2) (q : 𝔼₂ × ℝ) : ℝ :=
  match j with
  | 0 => q.1 i / (2 * π * √(q.2 ^ 2 + ‖q.1‖ ^ 2) * (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)))
  | 1 => -(q.1 i / (2 * π * (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2))))
  | 2 => q.1 i / (4 * π) * (1 / 2 - q.2 / (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) -
      Real.log (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)))

theorem sqrt_one_add_div_sq {t : ℝ} (ht : 0 < t) (r : ℝ) :
    √(1 + (r / t) ^ 2) = √(t ^ 2 + r ^ 2) / t := by
  rw [show 1 + (r / t) ^ 2 = (t ^ 2 + r ^ 2) / t ^ 2 by field_simp,
    Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq ht.le]

/-- **(3.1)**: `B₀ = (2/σ₃)(x̲/|x̲|²)F₂(|x̲|/x₀) = (1/(2π)) x̲/(R(x₀ + R))`, the library's `B₀` at
`m = 2`, `x̲ ≠ 0`. -/
theorem chainKernelB_zero_eq_potentialB3 {t : ℝ} (ht : 0 < t) (i : Fin 2) {x : 𝔼₂} (hx : x ≠ 0) :
    chainKernelB 0 i (x, t) = (potentialB3 0 i (x, t) : ℂ) ∧
      potentialB3 0 i (x, t) = 1 / (2 * π) * (x i / ‖x‖ ^ 2) * upPotF 2 (‖x‖ / t) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hR := sqrt_sq_add_sq_pos t hr
  have hR2 := sq_sqrt_sq_add_sq t ‖x‖
  have h2 : 1 / (2 * π) * (x i / ‖x‖ ^ 2) * upPotF 2 (‖x‖ / t) = potentialB3 0 i (x, t) := by
    rw [upPotF_two, sqrt_one_add_div_sq ht, potentialB3]
    have := pi_pos
    field_simp
    linear_combination (x i) * hR2
  refine ⟨?_, h2.symm⟩
  rw [chainKernelB_zero_eq le_rfl ht i hx, poissonConst_two, ← h2]

/-- **`B₁`** [BDeBDeS14b, §3.3]: `B₁ = (1/(2π))(x₀x̲/r²)F₂(r/x₀) − (1/(2π))x̲/R =
(1/(2π))(x̲/r²)(x₀ − R)`, `x̲ ≠ 0`, `x₀ > 0`. -/
theorem potentialB3_one_eq {t : ℝ} (ht : 0 < t) (i : Fin 2) {x : 𝔼₂} (hx : x ≠ 0) :
    potentialB3 1 i (x, t) = 1 / (2 * π) * (t * x i / ‖x‖ ^ 2) * upPotF 2 (‖x‖ / t) -
        1 / (2 * π) * x i / √(t ^ 2 + ‖x‖ ^ 2) ∧
      potentialB3 1 i (x, t) = 1 / (2 * π) * (x i / ‖x‖ ^ 2) * (t - √(t ^ 2 + ‖x‖ ^ 2)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hR := sqrt_sq_add_sq_pos t hr
  have hR2 := sq_sqrt_sq_add_sq t ‖x‖
  have hS := add_sqrt_sq_add_sq_pos t hr
  have := pi_pos
  rw [upPotF_two, sqrt_one_add_div_sq ht, potentialB3]
  constructor
  · field_simp
    linear_combination (-(x i * t)) * hR2
  · field_simp
    linear_combination (x i) * hR2


theorem potentialA3_one_eq_fun : potentialA3 1 =
    fun q : 𝔼₂ × ℝ => -(1 / (2 * π)) * Real.log (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) :=
  funext fun q => potentialA3_one q.1 q.2

theorem potentialA3_two_eq_fun : potentialA3 2 = fun q : 𝔼₂ × ℝ =>
    1 / (2 * π) * (√(q.2 ^ 2 + ‖q.1‖ ^ 2) - q.2 * Real.log (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2))) :=
  funext fun q => potentialA3_two q.1 q.2

theorem potentialA3_zero_eq (q : 𝔼₂ × ℝ) :
    potentialA3 0 q = -1 / (2 * π * √(q.2 ^ 2 + ‖q.1‖ ^ 2)) := rfl

/-! ### Smoothness and the derivatives -/

theorem contDiffAt_coord {n : WithTop ℕ∞} (i : Fin 2) (q : 𝔼₂ × ℝ) :
    ContDiffAt ℝ n (fun q : 𝔼₂ × ℝ => q.1 i) q :=
  ((EuclideanSpace.proj i : 𝔼₂ →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffAt

theorem add_sqrt_pos_of_snd_pos {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    0 < q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2) := by
  have : 0 ≤ √(q.2 ^ 2 + ‖q.1‖ ^ 2) := Real.sqrt_nonneg _
  linarith

theorem sqrt_pos_of_snd_pos {q : 𝔼₂ × ℝ} (hq : 0 < q.2) : 0 < √(q.2 ^ 2 + ‖q.1‖ ^ 2) :=
  Real.sqrt_pos.2 (by positivity)

theorem contDiffAt_potentialA3_zero {n : WithTop ℕ∞} {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    ContDiffAt ℝ n (potentialA3 0) q := by
  have e : potentialA3 0 =
      (fun _ : 𝔼₂ × ℝ => (-1 : ℝ)) / fun q => 2 * π * √(q.2 ^ 2 + ‖q.1‖ ^ 2) := by
    funext q; rfl
  rw [e]
  exact contDiffAt_const.div ((contDiffAt_const (c := 2 * π)).mul
    (contDiffAt_sqrt_sq_add_norm_sq (n := n) hq))
    (by have := pi_pos; have := sqrt_pos_of_snd_pos hq; positivity)



theorem contDiffAt_potentialA3_one {n : WithTop ℕ∞} {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    ContDiffAt ℝ n (potentialA3 1) q := by
  rw [potentialA3_one_eq_fun]
  exact contDiffAt_const.mul (contDiffAt_log_add_sqrt hq)

theorem contDiffAt_potentialA3_two {n : WithTop ℕ∞} {q : 𝔼₂ × ℝ} (hq : 0 < q.2) :
    ContDiffAt ℝ n (potentialA3 2) q := by
  rw [potentialA3_two_eq_fun]
  exact contDiffAt_const.mul ((contDiffAt_sqrt_sq_add_norm_sq hq).sub
    (contDiff_snd.contDiffAt.mul (contDiffAt_log_add_sqrt hq)))

theorem contDiffAt_potentialB3 {n : WithTop ℕ∞} (j : Fin 3) (i : Fin 2) {q : 𝔼₂ × ℝ}
    (hq : 0 < q.2) : ContDiffAt ℝ n (potentialB3 j i) q := by
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have hπ := pi_pos
  have hsq := contDiffAt_sqrt_sq_add_norm_sq (n := n) hq
  have hS' := contDiff_snd.contDiffAt.add hsq
  fin_cases j
  · exact (contDiffAt_coord i q).div (contDiffAt_const.mul hsq |>.mul hS') (by positivity)
  · exact ((contDiffAt_coord i q).div (contDiffAt_const.mul hS') (by positivity)).neg
  · exact ((contDiffAt_coord i q).div contDiffAt_const (by positivity)).mul
      ((contDiffAt_const.sub (contDiff_snd.contDiffAt.div hS' hS.ne')).sub
        (contDiffAt_log_add_sqrt hq))

/-- The potentials are smooth on `x₀ > 0`. -/
theorem contDiffOn_potentialA3 {n : WithTop ℕ∞} {j : ℕ} (hj : j ≤ 2) :
    ContDiffOn ℝ n (potentialA3 j) {q | 0 < q.2} := fun q hq => by
  interval_cases j
  · exact (contDiffAt_potentialA3_zero hq).contDiffWithinAt
  · exact (contDiffAt_potentialA3_one hq).contDiffWithinAt
  · exact (contDiffAt_potentialA3_two hq).contDiffWithinAt

theorem contDiffOn_potentialB3 {n : WithTop ℕ∞} (j : Fin 3) (i : Fin 2) :
    ContDiffOn ℝ n (potentialB3 j i) {q | 0 < q.2} := fun _ hq =>
  (contDiffAt_potentialB3 j i hq).contDiffWithinAt

theorem hasDerivAt_line_coord (q w : 𝔼₂ × ℝ) (k : Fin 2) :
    HasDerivAt (fun s : ℝ => (q + s • w).1 k) (w.1 k) 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (w.1 k)).const_add (q.1 k)

theorem inner_single_two (x : 𝔼₂) (i : Fin 2) : ⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = x i := by
  simp [EuclideanSpace.inner_single_right]

theorem norm_sq_two (x : 𝔼₂) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]


/-! ### The derivatives along lines -/

section LineDerivatives

variable {q : 𝔼₂ × ℝ} (hq : 0 < q.2) (w : 𝔼₂ × ℝ)
include hq

theorem hasDerivAt_line_potentialA3_one :
    HasDerivAt (fun s : ℝ => potentialA3 1 (q + s • w))
      (-(1 / (2 * π)) * ((w.2 + (q.2 * w.2 + ⟪q.1, w.1⟫_ℝ) / √(q.2 ^ 2 + ‖q.1‖ ^ 2)) /
        (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)))) 0 := by
  rw [potentialA3_one_eq_fun]
  exact (hasDerivAt_line_log hq w).const_mul _

theorem hasDerivAt_line_potentialA3_two :
    HasDerivAt (fun s : ℝ => potentialA3 2 (q + s • w))
      (1 / (2 * π) * ((q.2 * w.2 + ⟪q.1, w.1⟫_ℝ) / √(q.2 ^ 2 + ‖q.1‖ ^ 2) -
        (w.2 * Real.log (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) +
          q.2 * ((w.2 + (q.2 * w.2 + ⟪q.1, w.1⟫_ℝ) / √(q.2 ^ 2 + ‖q.1‖ ^ 2)) /
            (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)))))) 0 := by
  rw [potentialA3_two_eq_fun]
  have h := ((hasDerivAt_line_sqrt hq w).sub ((hasDerivAt_line_snd q w).mul
    (hasDerivAt_line_log hq w))).const_mul (1 / (2 * π))
  simpa using h

theorem hasDerivAt_line_potentialB3_one (k : Fin 2) :
    HasDerivAt (fun s : ℝ => potentialB3 1 k (q + s • w))
      (-((w.1 k * (2 * π * (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2))) -
        q.1 k * (2 * π * (w.2 + (q.2 * w.2 + ⟪q.1, w.1⟫_ℝ) / √(q.2 ^ 2 + ‖q.1‖ ^ 2)))) /
          (2 * π * (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2))) ^ 2)) 0 := by
  have hS := add_sqrt_pos_of_snd_pos hq
  have h := ((hasDerivAt_line_coord q w k).div (((hasDerivAt_line_snd q w).add
    (hasDerivAt_line_sqrt hq w)).const_mul (2 * π))
    (by simp; have := pi_pos; positivity)).neg
  convert h using 1
  · funext s
    simp [potentialB3]
  · simp

theorem hasDerivAt_line_potentialB3_two (k : Fin 2) :
    HasDerivAt (fun s : ℝ => potentialB3 2 k (q + s • w))
      (w.1 k / (4 * π) * (1 / 2 - q.2 / (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) -
          Real.log (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2))) +
        q.1 k / (4 * π) * (-((w.2 * (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) -
            q.2 * (w.2 + (q.2 * w.2 + ⟪q.1, w.1⟫_ℝ) / √(q.2 ^ 2 + ‖q.1‖ ^ 2))) /
              (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) ^ 2) -
          (w.2 + (q.2 * w.2 + ⟪q.1, w.1⟫_ℝ) / √(q.2 ^ 2 + ‖q.1‖ ^ 2)) /
            (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)))) 0 := by
  have hS := add_sqrt_pos_of_snd_pos hq
  have hS' := (hasDerivAt_line_snd q w).add (hasDerivAt_line_sqrt hq w)
  have h := ((hasDerivAt_line_coord q w k).div_const (4 * π)).mul
    (((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).sub ((hasDerivAt_line_snd q w).div hS'
      (by simp; positivity))).sub (hasDerivAt_line_log hq w))
  convert h using 1
  · funext s; simp [potentialB3]
  · simp

end LineDerivatives

/-! ### The Cauchy–Riemann data of `A₁, B₁` and `A₂, B₂` -/

section CauchyRiemann

variable {q : 𝔼₂ × ℝ} (hq : 0 < q.2)
include hq

/-- **`∂_{x₀}A₁ = A₀`**. -/
theorem fderiv_potentialA3_one_time : fderiv ℝ (potentialA3 1) q (0, 1) = potentialA3 0 q := by
  rw [fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialA3_one (n := 1) hq).differentiableAt
    (by norm_num)) (hasDerivAt_line_potentialA3_one hq _), potentialA3_zero_eq]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have := pi_pos
  simp only [inner_zero_right, add_zero, mul_one]
  field_simp
  ring

/-- **`−∂ᵢA₁ = B₀⁽ⁱ⁾`**. -/
theorem neg_fderiv_potentialA3_one_coord (i : Fin 2) :
    -fderiv ℝ (potentialA3 1) q (EuclideanSpace.single i 1, 0) = potentialB3 0 i q := by
  rw [fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialA3_one (n := 1) hq).differentiableAt
    (by norm_num)) (hasDerivAt_line_potentialA3_one hq _), potentialB3, inner_single_two]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have := pi_pos
  simp only [mul_zero, zero_add]
  field_simp

/-- **`∂_{x₀}A₂ = A₁`**. -/
theorem fderiv_potentialA3_two_time : fderiv ℝ (potentialA3 2) q (0, 1) = potentialA3 1 q := by
  rw [fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialA3_two (n := 1) hq).differentiableAt
    (by norm_num)) (hasDerivAt_line_potentialA3_two hq _), potentialA3_one_eq_fun]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have := pi_pos
  simp only [inner_zero_right, add_zero, mul_one]
  field_simp
  ring

/-- **`−∂ᵢA₂ = B₁⁽ⁱ⁾`**. -/
theorem neg_fderiv_potentialA3_two_coord (i : Fin 2) :
    -fderiv ℝ (potentialA3 2) q (EuclideanSpace.single i 1, 0) = potentialB3 1 i q := by
  rw [fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialA3_two (n := 1) hq).differentiableAt
    (by norm_num)) (hasDerivAt_line_potentialA3_two hq _), potentialB3, inner_single_two]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have := pi_pos
  simp only [mul_zero, zero_add, zero_mul]
  field_simp
  ring

/-- **`∂_{x₀}B₁ = B₀`**. -/
theorem fderiv_potentialB3_one_time (k : Fin 2) :
    fderiv ℝ (potentialB3 1 k) q (0, 1) = potentialB3 0 k q := by
  rw [fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialB3 (n := 1) 1 k hq).differentiableAt
    (by norm_num)) (hasDerivAt_line_potentialB3_one hq _ k), potentialB3]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have := pi_pos
  simp only [inner_zero_right, add_zero, mul_one, PiLp.zero_apply, zero_mul, zero_sub]
  field_simp
  ring

/-- **`∂_{x₀}B₂ = B₁`**. -/
theorem fderiv_potentialB3_two_time (k : Fin 2) :
    fderiv ℝ (potentialB3 2 k) q (0, 1) = potentialB3 1 k q := by
  rw [fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialB3 (n := 1) 2 k hq).differentiableAt
    (by norm_num)) (hasDerivAt_line_potentialB3_two hq _ k), potentialB3]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have := pi_pos
  simp only [inner_zero_right, add_zero, mul_one, PiLp.zero_apply, zero_div, zero_mul, zero_add]
  field_simp
  ring

/-- `∂ᵢB₁⁽ᵏ⁾ = −(δᵢₖ(x₀ + R) − xᵢxₖ/R)/(2π(x₀ + R)²)`. -/
theorem fderiv_potentialB3_one_coord (i k : Fin 2) :
    fderiv ℝ (potentialB3 1 k) q (EuclideanSpace.single i 1, 0) =
      -(((EuclideanSpace.single i (1 : ℝ)) k * (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) -
        q.1 k * q.1 i / √(q.2 ^ 2 + ‖q.1‖ ^ 2)) /
          (2 * π * (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) ^ 2)) := by
  rw [fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialB3 (n := 1) 1 k hq).differentiableAt
    (by norm_num)) (hasDerivAt_line_potentialB3_one hq _ k), inner_single_two]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have := pi_pos
  simp only [mul_zero, zero_add]
  field_simp

/-- `∂ᵢB₂⁽ᵏ⁾ = δᵢₖh/(4π) − xᵢxₖ/(4π(x₀ + R)²)`, `h = 1/2 − x₀/(x₀ + R) − ln(x₀ + R)`. -/
theorem fderiv_potentialB3_two_coord (i k : Fin 2) :
    fderiv ℝ (potentialB3 2 k) q (EuclideanSpace.single i 1, 0) =
      (EuclideanSpace.single i (1 : ℝ)) k / (4 * π) * (1 / 2 -
          q.2 / (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) - Real.log (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2))) -
        q.1 k * q.1 i / (4 * π * (q.2 + √(q.2 ^ 2 + ‖q.1‖ ^ 2)) ^ 2) := by
  rw [fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialB3 (n := 1) 2 k hq).differentiableAt
    (by norm_num)) (hasDerivAt_line_potentialB3_two hq _ k), inner_single_two]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have := pi_pos
  simp only [mul_zero, zero_add, zero_mul]
  field_simp
  ring

/-- **The curl of `B₁` vanishes**: `∂ᵢB₁⁽ᵏ⁾ = ∂ₖB₁⁽ⁱ⁾`. -/
theorem fderiv_potentialB3_one_comm (i k : Fin 2) :
    fderiv ℝ (potentialB3 1 k) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (potentialB3 1 i) q (EuclideanSpace.single k 1, 0) := by
  rw [fderiv_potentialB3_one_coord hq, fderiv_potentialB3_one_coord hq]
  simp only [PiLp.single_apply, eq_comm (a := i)]
  ring

/-- **The curl of `B₂` vanishes**: `∂ᵢB₂⁽ᵏ⁾ = ∂ₖB₂⁽ⁱ⁾`. -/
theorem fderiv_potentialB3_two_comm (i k : Fin 2) :
    fderiv ℝ (potentialB3 2 k) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (potentialB3 2 i) q (EuclideanSpace.single k 1, 0) := by
  rw [fderiv_potentialB3_two_coord hq, fderiv_potentialB3_two_coord hq]
  simp only [PiLp.single_apply, eq_comm (a := i)]
  ring

/-- **`div B₁ = A₀`**, the scalar part of `−∂B₁ = A₀`. -/
theorem sum_fderiv_potentialB3_one :
    ∑ i, fderiv ℝ (potentialB3 1 i) q (EuclideanSpace.single i 1, 0) = potentialA3 0 q := by
  simp only [fderiv_potentialB3_one_coord hq, Fin.sum_univ_two, PiLp.single_apply,
    ↓reduceIte, potentialA3_zero_eq]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have hR2 : √(q.2 ^ 2 + ‖q.1‖ ^ 2) ^ 2 = q.2 ^ 2 + ‖q.1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hn := norm_sq_two q.1
  have := pi_pos
  field_simp
  linear_combination (-1 : ℝ) * hR2 + (-1 : ℝ) * hn

/-- **`div B₂ = A₁`**, the scalar part of `−∂B₂ = A₁`. -/
theorem sum_fderiv_potentialB3_two :
    ∑ i, fderiv ℝ (potentialB3 2 i) q (EuclideanSpace.single i 1, 0) = potentialA3 1 q := by
  simp only [fderiv_potentialB3_two_coord hq, Fin.sum_univ_two, PiLp.single_apply,
    ↓reduceIte, potentialA3_one_eq_fun]
  have hR := sqrt_pos_of_snd_pos hq
  have hS := add_sqrt_pos_of_snd_pos hq
  have hR2 : √(q.2 ^ 2 + ‖q.1‖ ^ 2) ^ 2 = q.2 ^ 2 + ‖q.1‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hn := norm_sq_two q.1
  have := pi_pos
  field_simp
  linear_combination (2 : ℝ) * hR2 + (2 : ℝ) * hn

end CauchyRiemann


/-! ## The distributional boundary values -/

/-- `a_j` is of the form `(c ln r + d) r^k`, `j ≥ 1`. -/
theorem boundaryA3_eq_log_form {j : ℕ} (hj : 1 ≤ j) :
    ∃ c d : ℝ, ∃ k : ℕ, ∀ r, boundaryA3 j r = (c * Real.log r + d) * r ^ k := by
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' j
  · obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    refine ⟨0, (-1) ^ k / (2 * π) / (((2 * k + 1)‼ : ℕ) : ℝ) ^ 2, 2 * k + 1, fun r => ?_⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, boundaryA3_two_mul_add_two]
    ring
  · exact ⟨boundaryAlpha3 l * π ^ (l + 1) / l !, boundaryBeta3 l * π ^ (l + 1) / l !, 2 * l,
      fun r => by rw [boundaryA3_two_mul_add_one]; ring⟩

/-- `|(c ln r + d) r^k| ≤ 2|c| r^{k−1/2} + |c| r^{k+1} + |d| r^k`, `r ≥ 0`. -/
theorem abs_log_form_le (c d : ℝ) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    |(c * Real.log r + d) * r ^ k| ≤
      2 * |c| * r ^ ((k : ℝ) - 1 / 2) + |c| * r ^ ((k : ℝ) + 1) + |d| * r ^ (k : ℝ) := by
  have hl := abs_log_le_two_mul_rpow_add r hr
  have hk : (0 : ℝ) ≤ r ^ k := by positivity
  rw [show (k : ℝ) - 1 / 2 = -(1 / 2) + k by ring, show (k : ℝ) + 1 = 1 + k by ring,
    Real.rpow_add' hr (by
      intro h
      have h2 : (2 : ℝ) * k = 1 := by linarith
      norm_cast at h2
      omega), Real.rpow_add' hr (by positivity), Real.rpow_natCast,
    Real.rpow_one, abs_mul, abs_of_nonneg hk]
  have h1 : |c * Real.log r + d| ≤ |c| * (2 * r ^ (-(1 / 2 : ℝ)) + r) + |d| := by
    calc |c * Real.log r + d| ≤ |c * Real.log r| + |d| := abs_add_le _ _
      _ ≤ |c| * (2 * r ^ (-(1 / 2 : ℝ)) + r) + |d| := by
        rw [abs_mul]; gcongr
  nlinarith [abs_nonneg c, abs_nonneg d]

theorem measurable_boundaryA3 {j : ℕ} (hj : 1 ≤ j) : Measurable (boundaryA3 j) := by
  obtain ⟨c, d, k, h⟩ := boundaryA3_eq_log_form hj
  rw [show boundaryA3 j = fun r => (c * Real.log r + d) * r ^ k from funext h]
  fun_prop

theorem measurable_potJ3 (t : ℝ) : ∀ i : ℕ, Measurable (potJ3 i t)
  | 0 => by
    show Measurable fun r => Real.log (t + √(t ^ 2 + r ^ 2)) - Real.log r
    fun_prop
  | 1 => by
    show Measurable fun r => √(t ^ 2 + r ^ 2) - r
    fun_prop
  | i + 2 => by
    have := measurable_potJ3 t i
    show Measurable fun r => t ^ (i + 1) * √(t ^ 2 + r ^ 2) / (((i : ℝ) + 2) * (i + 2)!) -
      r ^ 2 * potJ3 i t r / ((i : ℝ) + 2) ^ 2
    fun_prop

theorem measurable_potA3 (j : ℕ) (t : ℝ) : Measurable (potA3 j t) := by
  cases j with
  | zero =>
    show Measurable fun r => -1 / (2 * π * √(t ^ 2 + r ^ 2))
    fun_prop
  | succ n =>
    show Measurable fun r => ∑ x ∈ antidiagonal n, t ^ x.1 / x.1 ! *
      (boundaryA3 (x.2 + 1) r - (-1) ^ x.2 * potJ3 x.2 t r / (2 * π))
    refine Finset.measurable_sum _ fun x _ => ?_
    have := measurable_boundaryA3 (j := x.2 + 1) (by omega)
    have := measurable_potJ3 t x.2
    fun_prop

/-- `|jₙ(q)(x₀, r)| ≤ x₀/r` for `0 ≤ x₀ ≤ 1`. -/
theorem abs_potJ3_le {r : ℝ} (hr : 0 < r) (q : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |potJ3 q t r| ≤ 1 / r * t := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Icc (0 : ℝ) 1)
    (f := fun t => potJ3 q t r) (C := 1 / r)
    (fun s _ => (hasDerivAt_potJ3 hr s q).hasDerivWithinAt) (fun s hs => ?_) (convex_Icc 0 1)
    (left_mem_Icc.2 zero_le_one) ht
  · simpa [potJ3_zero hr.le, abs_of_nonneg ht.1] using h
  · have hR := sqrt_sq_add_sq_pos s hr
    have hRr : r ≤ √(s ^ 2 + r ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hq : s ^ q ≤ 1 := pow_le_one₀ hs.1 hs.2
    have hf : (1 : ℝ) ≤ q ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero q)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := hs.1; positivity), div_le_div_iff₀
      (by positivity) hr]
    nlinarith [pow_nonneg hs.1 q]

/-- `|A_{n+1}(x₀, r)| ≤ ∑_{q ≤ n}(|a_{q+1}(r)| + 1/(2πr))` for `0 < x₀ ≤ 1`. -/
theorem abs_potA3_le (n : ℕ) {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |potA3 (n + 1) t r| ≤ ∑ x ∈ antidiagonal n, (|boundaryA3 (x.2 + 1) r| + 1 / (2 * π * r)) := by
  rw [potA3]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  have hw : |t ^ x.1 / x.1 !| ≤ 1 := by
    rw [abs_of_nonneg (by have := ht.1; positivity), div_le_one (by positivity)]
    calc t ^ x.1 ≤ 1 := pow_le_one₀ ht.1 ht.2
      _ ≤ x.1 ! := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hJ := abs_potJ3_le hr x.2 ht
  have hπ := pi_pos
  rw [abs_mul]
  calc |t ^ x.1 / x.1 !| * |boundaryA3 (x.2 + 1) r - (-1) ^ x.2 * potJ3 x.2 t r / (2 * π)|
      ≤ 1 * (|boundaryA3 (x.2 + 1) r| + 1 / (2 * π * r)) := by
        refine mul_le_mul hw ?_ (abs_nonneg _) zero_le_one
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (by positivity : 0 < 2 * π), div_le_iff₀ (by positivity)]
        calc |potJ3 x.2 t r| ≤ 1 / r * t := hJ
          _ ≤ 1 / r := mul_le_of_le_one_right (by positivity) ht.2
          _ = 1 / (2 * π * r) * (2 * π) := by field_simp
    _ = _ := one_mul _

/-- **The distributional boundary values of the upstream potentials** [BDeBDeS14b, §3.3]:
`A_j(·, x₀) → a_j` as `x₀ → 0+` against every Schwartz function, `j ≥ 1`. -/
theorem tendsto_integral_potentialA3 {j : ℕ} (hj : 1 ≤ j) (ψ : 𝓢(𝔼₂, ℂ)) :
    Tendsto (fun t => ∫ x, (potentialA3 j (x, t) : ℂ) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, (boundaryA3 j ‖x‖ : ℂ) * ψ x)) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hae : ∀ᵐ x : 𝔼₂, x ≠ 0 := by
    rw [ae_iff]; simp
  set bound : 𝔼₂ → ℝ := fun x => ∑ y ∈ antidiagonal n,
    ‖(((|boundaryA3 (y.2 + 1) ‖x‖| + 1 / (2 * π * ‖x‖) : ℝ) : ℂ) * ψ x)‖ with hbound
  have hfin : (Module.finrank ℝ 𝔼₂ : ℝ) = 2 := by simp
  refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun t => (Complex.measurable_ofReal.comp
      ((measurable_potA3 _ t).comp measurable_norm)).aestronglyMeasurable.mul
        ψ.continuous.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    filter_upwards [hae] with x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    rw [hbound, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_mul]
    gcongr
    refine (abs_potA3_le n hr ⟨ht.1.le, ht.2.le⟩).trans (Finset.sum_le_sum fun y _ => ?_)
    exact le_abs_self _
  · refine integrable_finsetSum _ fun y _ => Integrable.norm ?_
    obtain ⟨c, d, k, h⟩ := boundaryA3_eq_log_form (j := y.2 + 1) (by omega)
    have hm : Measurable fun x : 𝔼₂ => boundaryA3 (y.2 + 1) ‖x‖ :=
      (measurable_boundaryA3 (by omega)).comp measurable_norm
    refine integrable_mul_schwartz_of_norm_le_sum ?_ ψ (Finset.univ : Finset (Fin 4))
      ![2 * |c|, |c|, |d|, 1 / (2 * π)] ![(k : ℝ) - 1 / 2, (k : ℝ) + 1, k, -1] ?_ ?_
    · exact (by fun_prop : Measurable fun x : 𝔼₂ =>
        (((|boundaryA3 (y.2 + 1) ‖x‖| + 1 / (2 * π * ‖x‖)) : ℝ) : ℂ)).aestronglyMeasurable
    · intro i _
      rw [hfin]
      fin_cases i <;> simp <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · filter_upwards [hae] with x hx
      have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), h]
      simp only [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have := abs_log_form_le c d k hr.le
      rw [Real.rpow_neg_one]
      have : 1 / (2 * π * ‖x‖) = 1 / (2 * π) * ‖x‖⁻¹ := by field_simp
      linarith
  · filter_upwards [hae] with x hx
    exact ((Complex.continuous_ofReal.tendsto _).comp
      (tendsto_potA3 n (norm_pos_iff.2 hx))).mul_const _




/-! ### The boundary values `b₀, b₁, b₂` and the limits of `B₀, B₁, B₂` -/

/-- **The boundary values `b_j` in `ℝ³₊`** [BDeBDeS14b, §3.3], coordinates:
`b₀ = (1/(2π)) x̲/r²`, `b₁ = −(1/(2π)) x̲/r`, `b₂ = (x̲/(4π))(1/2 − ln r)`. -/
def boundaryB3 (j : Fin 3) (i : Fin 2) (x : 𝔼₂) : ℝ :=
  match j with
  | 0 => x i / (2 * π * ‖x‖ ^ 2)
  | 1 => -(x i / (2 * π * ‖x‖))
  | 2 => x i / (4 * π) * (1 / 2 - Real.log ‖x‖)

theorem boundaryA3_zero_eq (r : ℝ) : boundaryA3 0 r = -1 / (2 * π * r) := rfl

/-- `a₁ = −(1/(2π)) ln r`. -/
theorem boundaryA3_one (r : ℝ) : boundaryA3 1 r = -(1 / (2 * π)) * Real.log r := by
  have h := boundaryA3_two_mul_add_one 0 r
  simp only [mul_zero, zero_add, boundaryAlpha3, boundaryBeta3, add_zero, pow_one,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one] at h
  rw [h]
  have := pi_pos
  field_simp

/-- `a₂ = (1/(2π)) r`. -/
theorem boundaryA3_two (r : ℝ) : boundaryA3 2 r = 1 / (2 * π) * r := by
  have h := boundaryA3_two_mul_add_two 0 r
  simp only [mul_zero, zero_add, pow_zero, pow_one] at h
  rw [h]
  simp

section BoundaryB

variable {x : 𝔼₂} (hx : x ≠ 0)
include hx

omit hx in
theorem tendsto_sqrt_sq_add_norm_sq :
    Tendsto (fun t : ℝ => √(t ^ 2 + ‖x‖ ^ 2)) (𝓝[>] 0) (𝓝 ‖x‖) := by
  have hc : Continuous fun t : ℝ => √(t ^ 2 + ‖x‖ ^ 2) := by fun_prop
  exact (hc.tendsto' 0 ‖x‖ (by simp [Real.sqrt_sq (norm_nonneg x)])).mono_left nhdsWithin_le_nhds

omit hx in
theorem tendsto_add_sqrt_sq_add_norm_sq :
    Tendsto (fun t : ℝ => t + √(t ^ 2 + ‖x‖ ^ 2)) (𝓝[>] 0) (𝓝 ‖x‖) := by
  simpa using (tendsto_id.mono_left nhdsWithin_le_nhds).add (tendsto_sqrt_sq_add_norm_sq (x := x))

/-- **The pointwise boundary values**: `B_j(x̲, x₀) → b_j(x̲)` as `x₀ → 0+`, `x̲ ≠ 0`. -/
theorem tendsto_potentialB3 (j : Fin 3) (i : Fin 2) :
    Tendsto (fun t => potentialB3 j i (x, t)) (𝓝[>] 0) (𝓝 (boundaryB3 j i x)) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hπ := pi_pos
  have hR := tendsto_sqrt_sq_add_norm_sq (x := x)
  have hS := tendsto_add_sqrt_sq_add_norm_sq (x := x)
  fin_cases j
  · have h := (tendsto_const_nhds (x := x i)).div ((tendsto_const_nhds (x := 2 * π)).mul hR |>.mul
      hS) (by positivity : 2 * π * ‖x‖ * ‖x‖ ≠ 0)
    convert h using 2
    · rfl
    · show x i / (2 * π * ‖x‖ ^ 2) = _
      ring
  · have h := ((tendsto_const_nhds (x := x i)).div ((tendsto_const_nhds (x := 2 * π)).mul hS)
      (by positivity : 2 * π * ‖x‖ ≠ 0)).neg
    convert h using 2
    · rfl
    · rfl
  · have h := (tendsto_const_nhds (x := x i / (4 * π))).mul
      (((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
        ((tendsto_id.mono_left nhdsWithin_le_nhds).div hS hr.ne')).sub (hS.log hr.ne'))
    convert h using 2
    · rfl
    · show x i / (4 * π) * (1 / 2 - Real.log ‖x‖) = _
      simp

theorem abs_potentialB3_zero_le (i : Fin 2) {t : ℝ} (ht : 0 < t) :
    |potentialB3 0 i (x, t)| ≤ 1 / (2 * π) * ‖x‖ ^ (-1 : ℝ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hπ := pi_pos
  have hR0 : 0 < √(t ^ 2 + ‖x‖ ^ 2) := sqrt_sq_add_sq_pos t hr
  have hRr : ‖x‖ ≤ √(t ^ 2 + ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hS0 := add_sqrt_sq_add_sq_pos t hr
  have hD : 0 < 2 * π * √(t ^ 2 + ‖x‖ ^ 2) * (t + √(t ^ 2 + ‖x‖ ^ 2)) :=
    mul_pos (mul_pos (by positivity) hR0) hS0
  simp only [potentialB3]
  rw [abs_div, abs_of_pos hD, Real.rpow_neg_one, div_le_iff₀ hD]
  calc |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    _ = 1 / (2 * π) * ‖x‖⁻¹ * (2 * π * ‖x‖ * ‖x‖) := by field_simp
    _ ≤ _ := by gcongr; linarith

theorem abs_potentialB3_one_le (i : Fin 2) {t : ℝ} (ht : 0 < t) :
    |potentialB3 1 i (x, t)| ≤ 1 / (2 * π) * ‖x‖ ^ (0 : ℝ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hπ := pi_pos
  have hRr : ‖x‖ ≤ √(t ^ 2 + ‖x‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hD : 0 < 2 * π * (t + √(t ^ 2 + ‖x‖ ^ 2)) :=
    mul_pos (by positivity) (add_sqrt_sq_add_sq_pos t hr)
  simp only [potentialB3]
  rw [abs_neg, abs_div, abs_of_pos hD, Real.rpow_zero, div_le_iff₀ hD]
  calc |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    _ ≤ t + √(t ^ 2 + ‖x‖ ^ 2) := by linarith
    _ = 1 / (2 * π) * 1 * (2 * π * (t + √(t ^ 2 + ‖x‖ ^ 2))) := by field_simp

theorem abs_potentialB3_two_le (i : Fin 2) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    |potentialB3 2 i (x, t)| ≤ 7 / (8 * π) * ‖x‖ ^ (1 : ℝ) +
      1 / (2 * π) * ‖x‖ ^ (1 / 2 : ℝ) + 1 / (4 * π) * ‖x‖ ^ (2 : ℝ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hπ := pi_pos
  set R := √(t ^ 2 + ‖x‖ ^ 2) with hRdef
  have hRr : ‖x‖ ≤ R := Real.le_sqrt_of_sq_le (by nlinarith)
  have hRt : R ≤ t + ‖x‖ := by
    rw [hRdef, Real.sqrt_le_left (by linarith [ht.1])]; nlinarith [ht.1]
  have hS : ‖x‖ ≤ t + R := by linarith [ht.1]
  have hS0 : 0 < t + R := by linarith
  simp only [potentialB3]
  have hlog := abs_log_le_two_mul_rpow_add (t + R) hS0.le
  have hsq : (t + R) ^ (-(1 / 2 : ℝ)) ≤ ‖x‖ ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hr hS (by norm_num)
  have htq : t / (t + R) ≤ 1 := div_le_one_of_le₀ (by linarith) hS0.le
  have ht0 : 0 ≤ t / (t + R) := div_nonneg ht.1.le hS0.le
  have hhalf : ‖x‖ * ‖x‖ ^ (-(1 / 2 : ℝ)) = ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hr.le (by norm_num)]; norm_num
  rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * π), Real.rpow_one,
    Real.rpow_two]
  have hh : |1 / 2 - t / (t + R) - Real.log (t + R)| ≤
      7 / 2 + 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) + ‖x‖ := by
    calc |1 / 2 - t / (t + R) - Real.log (t + R)|
        ≤ |1 / 2 - t / (t + R)| + |Real.log (t + R)| := abs_sub _ _
      _ ≤ 3 / 2 + (2 * ‖x‖ ^ (-(1 / 2 : ℝ)) + (2 + ‖x‖)) := by
        gcongr
        · rw [abs_le]; constructor <;> linarith
        · linarith [ht.2]
      _ = _ := by ring
  calc |x i| / (4 * π) * |1 / 2 - t / (t + R) - Real.log (t + R)|
      ≤ ‖x‖ / (4 * π) * (7 / 2 + 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) + ‖x‖) := by
        gcongr
        simpa using PiLp.norm_apply_le x i
    _ = 7 / (8 * π) * ‖x‖ + 1 / (2 * π) * (‖x‖ * ‖x‖ ^ (-(1 / 2 : ℝ))) +
        1 / (4 * π) * ‖x‖ ^ 2 := by field_simp; ring
    _ = _ := by rw [hhalf]

end BoundaryB

theorem measurable_potentialB3 (j : Fin 3) (i : Fin 2) (t : ℝ) :
    Measurable fun x : 𝔼₂ => potentialB3 j i (x, t) := by
  have hc : Measurable fun x : 𝔼₂ => x i :=
    (EuclideanSpace.proj i : 𝔼₂ →L[ℝ] ℝ).continuous.measurable
  fin_cases j <;> simp only [potentialB3] <;> fun_prop

/-- **The distributional boundary values of `B₀`, `B₁`, `B₂`**: `B_j(·, x₀) → b_j` as `x₀ → 0+`
against every Schwartz function, in each coordinate. -/
theorem tendsto_integral_potentialB3 (j : Fin 3) (i : Fin 2) (ψ : 𝓢(𝔼₂, ℂ)) :
    Tendsto (fun t => ∫ x, (potentialB3 j i (x, t) : ℂ) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, (boundaryB3 j i x : ℂ) * ψ x)) := by
  have hπ := pi_pos
  have hlim := fun x (hx : x ≠ 0) => tendsto_potentialB3 hx j i
  fin_cases j
  · exact tendsto_integral_of_le_sum_rpow ψ (measurable_potentialB3 0 i) {0} (fun _ => 1 / (2 * π))
      (fun _ => -1) (fun _ _ => by positivity) (fun _ _ => by norm_num)
      (fun t ht x hx => by simpa using abs_potentialB3_zero_le hx i ht.1) hlim
  · exact tendsto_integral_of_le_sum_rpow ψ (measurable_potentialB3 1 i) {0} (fun _ => 1 / (2 * π))
      (fun _ => 0) (fun _ _ => by positivity) (fun _ _ => by norm_num)
      (fun t ht x hx => by simpa using abs_potentialB3_one_le hx i ht.1) hlim
  · refine tendsto_integral_of_le_sum_rpow ψ (measurable_potentialB3 2 i) Finset.univ
      ![7 / (8 * π), 1 / (2 * π), 1 / (4 * π)] ![1, 1 / 2, 2]
      (fun k _ => by fin_cases k <;> simp <;> positivity)
      (fun k _ => by fin_cases k <;> norm_num) (fun t ht x hx => ?_) hlim
    simpa [Fin.sum_univ_three] using abs_potentialB3_two_le hx i ht


/-! ### Properties 4 (i) and 5 (i): `−∂a₁ = b₀`, `−∂b₁ = a₀`, `−∂a₂ = b₁`, `−∂b₂ = a₁` -/

section Derivatives

/-- `π^{(s+2)/2}/Γ((s+2)/2)` at `s = 0` is `π` on `ℝ²`. -/
theorem radialNormalizer_two_zero : radialNormalizer 𝔼₂ 0 = π := by
  simp [radialNormalizer]

/-- `N(1) = 2πN(−1)` on `ℝ²`. -/
theorem radialNormalizer_two_one :
    radialNormalizer 𝔼₂ 1 = 2 * π * radialNormalizer 𝔼₂ (-1) := by
  have h := radialNormalizer_add_two_mul (V := 𝔼₂) (-1)
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h
  norm_num at h
  linear_combination 2 * h

theorem radialNormalizer_two_ne_zero {s : ℂ} (hs : -2 < s.re) : radialNormalizer 𝔼₂ s ≠ 0 :=
  radialNormalizer_ne_zero_of_re_pos (by simp; linarith)

theorem re_lt_of_two {s : ℂ} (hs : -2 < s.re) : -(Module.finrank ℝ 𝔼₂ : ℝ) < s.re := by
  simp; linarith

theorem ofReal_inner_single_div (x : 𝔼₂) (i : Fin 2) :
    (((⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ / ‖x‖ : ℝ)) : ℂ) = ((x i / ‖x‖ : ℝ) : ℂ) := by
  rw [inner_single_two]

/-- `∫ |x|^s ωᵢ ∂ψ` written with real `|x|^s`, `s = 0`: `∫ (xᵢ/r) χ`. -/
theorem uStar_zero_apply (i : Fin 2) (χ : 𝓢(𝔼₂, ℂ)) :
    uStar 𝔼₂ (EuclideanSpace.single i 1) 0 χ =
      radialNormalizer 𝔼₂ 1 * ∫ x, ((x i / ‖x‖ : ℝ) : ℂ) * χ x := by
  rw [uStar_apply_of_lt _ (re_lt_of_two (by norm_num)), radialDirFunctional_apply _
    (re_lt_of_two (by norm_num)), zero_add]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Complex.cpow_zero, one_mul, ofReal_inner_single_div]

theorem tStar_neg_one_apply (χ : 𝓢(𝔼₂, ℂ)) :
    tStar 𝔼₂ (-1) χ = radialNormalizer 𝔼₂ (-1) * ∫ x, ((‖x‖⁻¹ : ℝ) : ℂ) * χ x := by
  rw [tStar_apply_of_lt (re_lt_of_two (by norm_num)), radialPowerFunctional_apply
    (re_lt_of_two (by norm_num))]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Complex.cpow_neg_one]

theorem tStar_one_apply (χ : 𝓢(𝔼₂, ℂ)) :
    tStar 𝔼₂ 1 χ = radialNormalizer 𝔼₂ 1 * ∫ x, (‖x‖ : ℂ) * χ x := by
  rw [tStar_apply_of_lt (re_lt_of_two (by norm_num)), radialPowerFunctional_apply
    (re_lt_of_two (by norm_num))]
  simp

/-- `∑ᵢ ∫ (xᵢ/r) ∂ᵢψ = −∫ ψ/r`: `div(x̲/r) = 1/r` on `ℝ²`. -/
theorem sum_integral_coord_div_norm_mul_lineDeriv (ψ : 𝓢(𝔼₂, ℂ)) :
    ∑ i : Fin 2, ∫ x, ((x i / ‖x‖ : ℝ) : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      -∫ x, ((‖x‖⁻¹ : ℝ) : ℂ) * ψ x := by
  have h := sum_uStar_lineDerivOp (EuclideanSpace.basisFun (Fin 2) ℝ) 0 ψ
  simp only [EuclideanSpace.basisFun_apply, uStar_zero_apply, zero_sub, tStar_neg_one_apply,
    ← Finset.mul_sum, radialNormalizer_two_one] at h
  have hN := radialNormalizer_two_ne_zero (s := -1) (by norm_num)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hπ) hN)
    (h.trans (by ring : _ = 2 * π * radialNormalizer 𝔼₂ (-1) * -∫ x, ((‖x‖⁻¹ : ℝ) : ℂ) * ψ x))
  exact this

/-- **`−∂a₁ = b₀`** [BDeBDeS14b, Property 4 (i)], in each coordinate: `⟨−∂ᵢa₁, ψ⟩ = ⟨a₁, ∂ᵢψ⟩ =
⟨b₀⁽ⁱ⁾, ψ⟩`, `a₁ = −(1/(2π)) ln r`, `b₀ = (1/(2π)) x̲/r²`. -/
theorem integral_boundaryA3_one_mul_lineDeriv (i : Fin 2) (ψ : 𝓢(𝔼₂, ℂ)) :
    ∫ x, (boundaryA3 1 ‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      ∫ x, (boundaryB3 0 i x : ℂ) * ψ x := by
  have h := neg_integral_log_mul_lineDerivOp (V := 𝔼₂) (EuclideanSpace.single i 1) ψ
  rw [uStar_apply_of_lt _ (re_lt_of_two (by norm_num)), radialDirFunctional_apply _
    (re_lt_of_two (by norm_num)), show (-1 : ℂ) + 1 = 0 by ring, radialNormalizer_two_zero] at h
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h
  norm_num at h
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have e1 : ∫ x, (boundaryA3 1 ‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      1 / (2 * π) * -∫ x, Complex.log ‖x‖ * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [boundaryA3_one]
    push_cast
    rw [← Complex.ofReal_log (norm_nonneg x)]
    ring
  have e2 : ∫ x, (boundaryB3 0 i x : ℂ) * ψ x = 1 / (2 * π) *
      ∫ x, (‖x‖ : ℂ) ^ (-1 : ℂ) * ((⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ : ℂ) / (‖x‖ : ℂ)) *
        ψ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [inner_single_two, Complex.cpow_neg_one, boundaryB3]
    by_cases hx : x = 0
    · simp [hx]
    · have : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
      push_cast
      field_simp
  rw [e1, e2, h]
  field_simp

/-- **The scalar part of `−∂b₁ = a₀`** [BDeBDeS14b, Property 4 (i)]: `∑ᵢ ∂ᵢb₁⁽ⁱ⁾ = a₀`, i.e.
`−∑ᵢ ⟨b₁⁽ⁱ⁾, ∂ᵢψ⟩ = ⟨a₀, ψ⟩`. -/
theorem sum_integral_boundaryB3_one_mul_lineDeriv (ψ : 𝓢(𝔼₂, ℂ)) :
    ∑ i : Fin 2, ∫ x, (boundaryB3 1 i x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      -∫ x, (boundaryA3 0 ‖x‖ : ℂ) * ψ x := by
  have h := sum_integral_coord_div_norm_mul_lineDeriv ψ
  have e1 : ∀ i : Fin 2, ∫ x, (boundaryB3 1 i x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      -(1 / (2 * π)) * ∫ x, ((x i / ‖x‖ : ℝ) : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x :=
    fun i => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [boundaryB3]
      push_cast
      ring
  have e2 : ∫ x, (boundaryA3 0 ‖x‖ : ℂ) * ψ x = -(1 / (2 * π)) * ∫ x, ((‖x‖⁻¹ : ℝ) : ℂ) * ψ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [boundaryA3_zero_eq]
    push_cast
    ring
  simp only [e1, ← Finset.mul_sum, h, e2]
  ring

/-- **The bivector part of `−∂b₁ = a₀`**: `∂ᵢb₁⁽ᵏ⁾ = ∂ₖb₁⁽ⁱ⁾`, i.e.
`⟨b₁⁽ᵏ⁾, ∂ᵢψ⟩ = ⟨b₁⁽ⁱ⁾, ∂ₖψ⟩`. -/
theorem integral_boundaryB3_one_mul_lineDeriv_comm (i k : Fin 2) (ψ : 𝓢(𝔼₂, ℂ)) :
    ∫ x, (boundaryB3 1 k x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      ∫ x, (boundaryB3 1 i x : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} ψ) x := by
  have h := congrArg (fun T : 𝓢'(𝔼₂, ℂ) => T ψ)
    (lineDerivOp_uStar_comm (V := 𝔼₂) (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) 0)
  simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, neg_inj, uStar_zero_apply] at h
  have hN := radialNormalizer_two_ne_zero (s := 1) (by norm_num)
  have h' := mul_left_cancel₀ hN h
  have e : ∀ a b : Fin 2, ∫ x, (boundaryB3 1 a x : ℂ) * (∂_{EuclideanSpace.single b (1 : ℝ)} ψ) x =
      -(1 / (2 * π)) * ∫ x, ((x a / ‖x‖ : ℝ) : ℂ) * (∂_{EuclideanSpace.single b (1 : ℝ)} ψ) x :=
    fun a b => by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [boundaryB3]
      push_cast
      ring
  rw [e, e, h']

/-- **`−∂a₂ = b₁`** [BDeBDeS14b, Property 5 (i)], in each coordinate: `⟨a₂, ∂ᵢψ⟩ = ⟨b₁⁽ⁱ⁾, ψ⟩`,
`a₂ = (1/(2π)) r`. -/
theorem integral_boundaryA3_two_mul_lineDeriv (i : Fin 2) (ψ : 𝓢(𝔼₂, ℂ)) :
    ∫ x, (boundaryA3 2 ‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      ∫ x, (boundaryB3 1 i x : ℂ) * ψ x := by
  have h := congrArg (fun T : 𝓢'(𝔼₂, ℂ) => T ψ)
    (lineDerivOp_tStar (V := 𝔼₂) (EuclideanSpace.single i 1) 1)
  simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, sub_self, one_smul,
    uStar_zero_apply, tStar_one_apply] at h
  have hN := radialNormalizer_two_ne_zero (s := 1) (by norm_num)
  have h' : -∫ x, (‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      ∫ x, ((x i / ‖x‖ : ℝ) : ℂ) * ψ x :=
    mul_left_cancel₀ hN (by rw [mul_neg]; exact h)
  have e1 : ∫ x, (boundaryA3 2 ‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      1 / (2 * π) * ∫ x, (‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [boundaryA3_two]
    push_cast
    ring
  have e2 : ∫ x, (boundaryB3 1 i x : ℂ) * ψ x =
      -(1 / (2 * π)) * ∫ x, ((x i / ‖x‖ : ℝ) : ℂ) * ψ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [boundaryB3]
    push_cast
    ring
  rw [e1, e2, ← h']
  ring

end Derivatives


section DerivativesTwo

theorem abs_coord_div_norm_le_one (x : 𝔼₂) (i : Fin 2) : |x i / ‖x‖| ≤ 1 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [abs_div, abs_norm, div_le_one (norm_pos_iff.2 hx)]
    simpa using PiLp.norm_apply_le x i

/-- `‖x‖^σ |ωᵢ ∂ψ|` is integrable for `σ > −2`. -/
theorem integrable_rpow_mul_coord_div_norm_mul (χ : 𝓢(𝔼₂, ℂ)) (i : Fin 2) {σ : ℝ} (hσ : -2 < σ) :
    Integrable fun x : 𝔼₂ => ‖x‖ ^ σ * ‖((x i / ‖x‖ : ℝ) : ℂ) * χ x‖ := by
  have hc : Measurable fun x : 𝔼₂ => x i :=
    (EuclideanSpace.proj i : 𝔼₂ →L[ℝ] ℝ).continuous.measurable
  refine (integrable_norm_rpow_mul_schwartz χ (by simp; linarith)).mono' ?_
    (Eventually.of_forall fun x => ?_)
  · exact ((measurable_norm.pow_const σ).mul ((Complex.measurable_ofReal.comp
      (hc.div measurable_norm)).mul χ.continuous.measurable).norm).aestronglyMeasurable
  · have h0 : 0 ≤ ‖x‖ ^ σ := by positivity
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_abs, abs_norm,
      abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _)
      (abs_coord_div_norm_le_one x i)) h0

theorem aestronglyMeasurable_coord_div_norm_mul (χ : 𝓢(𝔼₂, ℂ)) (i : Fin 2) :
    AEStronglyMeasurable fun x : 𝔼₂ => ((x i / ‖x‖ : ℝ) : ℂ) * χ x := by
  have hc : Measurable fun x : 𝔼₂ => x i :=
    (EuclideanSpace.proj i : 𝔼₂ →L[ℝ] ℝ).continuous.measurable
  exact ((Complex.measurable_ofReal.comp (hc.div measurable_norm)).mul
    χ.continuous.measurable).aestronglyMeasurable

/-- `∑ᵢ ∫ |x|^s ωᵢ ∂ᵢψ = −(s + 1)∫ |x|^{s−1} ψ` for `Re s > −1`: `div(|x|^s ω) = (s + 1)|x|^{s−1}`
on `ℝ²`. -/
theorem sum_integral_cpow_coord_div_norm_mul_lineDeriv (ψ : 𝓢(𝔼₂, ℂ)) {s : ℂ}
    (hs : -1 < s.re) :
    ∑ i : Fin 2, ∫ x, (‖x‖ : ℂ) ^ s * (((x i / ‖x‖ : ℝ) : ℂ) *
        (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x) =
      -(s + 1) * ∫ x, (‖x‖ : ℂ) ^ (s - 1) * ψ x := by
  have h := sum_uStar_lineDerivOp (EuclideanSpace.basisFun (Fin 2) ℝ) s ψ
  simp only [EuclideanSpace.basisFun_apply] at h
  rw [Finset.sum_congr rfl fun i _ => by
    rw [uStar_apply_of_lt _ (re_lt_of_two (by linarith)), radialDirFunctional_apply _
      (re_lt_of_two (by linarith))], tStar_apply_of_lt (re_lt_of_two (by simp; linarith)),
    radialPowerFunctional_apply (re_lt_of_two (by simp; linarith)), ← Finset.mul_sum] at h
  have hN := radialNormalizer_add_two_mul (V := 𝔼₂) (s - 1)
  simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat,
    show s - 1 + 2 = s + 1 by ring] at hN
  have hN0 := radialNormalizer_two_ne_zero (s := s + 1) (by simp; linarith)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have e : ∀ i : Fin 2, ∫ x, (‖x‖ : ℂ) ^ s * (((x i / ‖x‖ : ℝ) : ℂ) *
      (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x) = ∫ x, (‖x‖ : ℂ) ^ s *
        ((⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
          (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x := fun i =>
    integral_congr_ae (Eventually.of_forall fun x => by
      simp only [ofReal_inner_single_div]; ring)
  simp only [e]
  refine mul_left_cancel₀ hN0 ?_
  rw [h]
  have hN' : radialNormalizer 𝔼₂ (s - 1) = radialNormalizer 𝔼₂ (s + 1) * ((s + 1) / 2) / π := by
    rw [hN]; field_simp
  rw [hN']
  field_simp

/-- `∑ᵢ ∫ xᵢ ∂ᵢψ = −2∫ψ`. -/
theorem sum_integral_norm_mul_coord_div_norm_mul_lineDeriv (ψ : 𝓢(𝔼₂, ℂ)) :
    ∑ i : Fin 2, ∫ x, (‖x‖ : ℂ) * (((x i / ‖x‖ : ℝ) : ℂ) *
        (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x) = -2 * ∫ x, ψ x := by
  have h := sum_integral_cpow_coord_div_norm_mul_lineDeriv ψ (s := 1) (by norm_num)
  simpa [Complex.cpow_one, show (1 : ℂ) + 1 = 2 by norm_num] using h

/-- **The logarithmic divergence**: `∑ᵢ ∫ r ln r ωᵢ ∂ᵢψ = −∫ψ − 2∫ ln r ψ`, the derivative in `s`
at `s = 1` of `sum_integral_cpow_coord_div_norm_mul_lineDeriv`. -/
theorem sum_integral_log_mul_coord_div_norm_mul_lineDeriv (ψ : 𝓢(𝔼₂, ℂ)) :
    ∑ i : Fin 2, ∫ x, (‖x‖ : ℂ) ^ (1 : ℂ) * Complex.log ‖x‖ * (((x i / ‖x‖ : ℝ) : ℂ) *
        (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x) =
      -(∫ x, ψ x) - 2 * ∫ x, Complex.log ‖x‖ * ψ x := by
  have hd : 0 < Module.finrank ℝ 𝔼₂ := by simp
  have hI : HasDerivAt (fun s : ℂ => ∑ i : Fin 2, ∫ x, (‖x‖ : ℂ) ^ s * (((x i / ‖x‖ : ℝ) : ℂ) *
      (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x))
      (∑ i : Fin 2, ∫ x, (‖x‖ : ℂ) ^ (1 : ℂ) * Complex.log ‖x‖ * (((x i / ‖x‖ : ℝ) : ℂ) *
        (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x)) 1 :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_integral_cpow_mul hd
      (aestronglyMeasurable_coord_div_norm_mul _ i) (a := -2)
      (fun σ hσ => integrable_rpow_mul_coord_div_norm_mul _ i hσ) (by norm_num)
  have hJ0 : HasDerivAt (fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ s * ψ x)
      (∫ x, (‖x‖ : ℂ) ^ (0 : ℂ) * Complex.log ‖x‖ * ψ x) 0 :=
    hasDerivAt_integral_cpow_mul hd ψ.continuous.aestronglyMeasurable (a := -2)
      (fun σ hσ => integrable_norm_rpow_mul_schwartz ψ (by simp; linarith)) (by norm_num)
  have hJ : HasDerivAt (fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ (s - 1) * ψ x)
      (∫ x, (‖x‖ : ℂ) ^ (0 : ℂ) * Complex.log ‖x‖ * ψ x) 1 := by
    have hJ0' : HasDerivAt (fun s : ℂ => ∫ x, (‖x‖ : ℂ) ^ s * ψ x)
        (∫ x, (‖x‖ : ℂ) ^ (0 : ℂ) * Complex.log ‖x‖ * ψ x) ((1 : ℂ) - 1) := by
      rw [sub_self]; exact hJ0
    have := hJ0'.comp (h := fun s : ℂ => s - 1) (1 : ℂ) ((hasDerivAt_id (1 : ℂ)).sub_const 1)
    rw [mul_one] at this
    exact this
  have hR := ((hasDerivAt_id (1 : ℂ)).add_const 1).neg.mul hJ
  have hE : (fun s : ℂ => ∑ i : Fin 2, ∫ x, (‖x‖ : ℂ) ^ s * (((x i / ‖x‖ : ℝ) : ℂ) *
      (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x)) =ᶠ[𝓝 1]
      fun s => -(s + 1) * ∫ x, (‖x‖ : ℂ) ^ (s - 1) * ψ x := by
    have hU : IsOpen {s : ℂ | -1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hU.mem_nhds (by norm_num : -1 < (1 : ℂ).re)] with s hs
    exact sum_integral_cpow_coord_div_norm_mul_lineDeriv ψ hs
  rw [hI.unique (hR.congr_of_eventuallyEq hE)]
  simp only [Pi.neg_apply, id, sub_self, Complex.cpow_zero, one_mul]
  norm_num
  ring

/-- `b₂⁽ᵏ⁾ ∂ᵢψ = (1/(8π)) r ωₖ ∂ᵢψ − (1/(4π)) r ln r ωₖ ∂ᵢψ`, pointwise. -/
theorem boundaryB3_two_mul_eq (k : Fin 2) (χ : 𝓢(𝔼₂, ℂ)) (x : 𝔼₂) :
    (boundaryB3 2 k x : ℂ) * χ x = 1 / (8 * π) * ((‖x‖ : ℂ) * (((x k / ‖x‖ : ℝ) : ℂ) * χ x)) -
      1 / (4 * π) * ((‖x‖ : ℂ) ^ (1 : ℂ) * Complex.log ‖x‖ * (((x k / ‖x‖ : ℝ) : ℂ) * χ x)) := by
  rw [Complex.cpow_one, ← Complex.ofReal_log (norm_nonneg x), boundaryB3]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    push_cast
    field_simp
    ring

theorem integrable_norm_mul_coord (χ : 𝓢(𝔼₂, ℂ)) (k : Fin 2) :
    Integrable fun x : 𝔼₂ => (‖x‖ : ℂ) * (((x k / ‖x‖ : ℝ) : ℂ) * χ x) := by
  refine (integrable_rpow_mul_coord_div_norm_mul χ k (σ := 1) (by norm_num)).mono'
    ((Complex.continuous_ofReal.comp continuous_norm).aestronglyMeasurable.mul
      (aestronglyMeasurable_coord_div_norm_mul χ k)) (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_norm, Real.rpow_one]

theorem integrable_log_mul_coord (χ : 𝓢(𝔼₂, ℂ)) (k : Fin 2) :
    Integrable fun x : 𝔼₂ =>
      (‖x‖ : ℂ) ^ (1 : ℂ) * Complex.log ‖x‖ * (((x k / ‖x‖ : ℝ) : ℂ) * χ x) := by
  have h1 := (integrable_rpow_mul_coord_div_norm_mul χ k (σ := 1 / 2) (by norm_num)).const_mul 2
  have h2 := integrable_rpow_mul_coord_div_norm_mul χ k (σ := 2) (by norm_num)
  have hm : Measurable fun x : 𝔼₂ => (‖x‖ : ℂ) ^ (1 : ℂ) * Complex.log ‖x‖ :=
    ((Complex.continuous_ofReal.comp continuous_norm).measurable.pow_const (1 : ℂ)).mul
      (Complex.measurable_log.comp (Complex.measurable_ofReal.comp measurable_norm))
  refine (h1.add h2).mono' (hm.aestronglyMeasurable.mul
    (aestronglyMeasurable_coord_div_norm_mul χ k)) (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]
  rw [Complex.cpow_one, ← Complex.ofReal_log (norm_nonneg x), norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm]
  have hl := abs_log_le_two_mul_rpow_add ‖x‖ (norm_nonneg x)
  have hg : 0 ≤ ‖((x k / ‖x‖ : ℝ) : ℂ) * χ x‖ := norm_nonneg _
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have e1 : ‖x‖ * ‖x‖ ^ (-(1 / 2 : ℝ)) = ‖x‖ ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hr.le (by norm_num)]; norm_num
  have e2 : ‖x‖ ^ (2 : ℝ) = ‖x‖ * ‖x‖ := by rw [Real.rpow_two, sq]
  calc ‖x‖ * |Real.log ‖x‖| * ‖((x k / ‖x‖ : ℝ) : ℂ) * χ x‖
      ≤ ‖x‖ * (2 * ‖x‖ ^ (-(1 / 2 : ℝ)) + ‖x‖) * ‖((x k / ‖x‖ : ℝ) : ℂ) * χ x‖ := by gcongr
    _ = _ := by rw [e2, ← e1]; ring

/-- **The scalar part of `−∂b₂ = a₁`** [BDeBDeS14b, Property 5 (i)]: `∑ᵢ ∂ᵢb₂⁽ⁱ⁾ = a₁`, i.e.
`−∑ᵢ ⟨b₂⁽ⁱ⁾, ∂ᵢψ⟩ = ⟨a₁, ψ⟩`. -/
theorem sum_integral_boundaryB3_two_mul_lineDeriv (ψ : 𝓢(𝔼₂, ℂ)) :
    ∑ i : Fin 2, ∫ x, (boundaryB3 2 i x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      -∫ x, (boundaryA3 1 ‖x‖ : ℂ) * ψ x := by
  have e : ∀ i : Fin 2, ∫ x, (boundaryB3 2 i x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      1 / (8 * π) * (∫ x, (‖x‖ : ℂ) * (((x i / ‖x‖ : ℝ) : ℂ) *
        (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x)) - 1 / (4 * π) * ∫ x, (‖x‖ : ℂ) ^ (1 : ℂ) *
          Complex.log ‖x‖ * (((x i / ‖x‖ : ℝ) : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x) :=
    fun i => by
      simp only [boundaryB3_two_mul_eq]
      rw [integral_sub ((integrable_norm_mul_coord _ i).const_mul _)
        ((integrable_log_mul_coord _ i).const_mul _), integral_const_mul, integral_const_mul]
  have ea : ∫ x, (boundaryA3 1 ‖x‖ : ℂ) * ψ x = -(1 / (2 * π)) * ∫ x, Complex.log ‖x‖ * ψ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [boundaryA3_one]
    push_cast
    rw [← Complex.ofReal_log (norm_nonneg x)]
    ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_integral_norm_mul_coord_div_norm_mul_lineDeriv,
    sum_integral_log_mul_coord_div_norm_mul_lineDeriv, ea]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp
  ring

/-- **The bivector part of `−∂b₂ = a₁`**: `∂ᵢb₂⁽ᵏ⁾ = ∂ₖb₂⁽ⁱ⁾`, i.e.
`⟨b₂⁽ᵏ⁾, ∂ᵢψ⟩ = ⟨b₂⁽ⁱ⁾, ∂ₖψ⟩`. -/
theorem integral_boundaryB3_two_mul_lineDeriv_comm (i k : Fin 2) (ψ : 𝓢(𝔼₂, ℂ)) :
    ∫ x, (boundaryB3 2 k x : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      ∫ x, (boundaryB3 2 i x : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} ψ) x := by
  have e : ∀ a b : Fin 2, ∫ x, (boundaryB3 2 a x : ℂ) * (∂_{EuclideanSpace.single b (1 : ℝ)} ψ) x =
      1 / (8 * π) * (∫ x, (‖x‖ : ℂ) * (((x a / ‖x‖ : ℝ) : ℂ) *
        (∂_{EuclideanSpace.single b (1 : ℝ)} ψ) x)) - 1 / (4 * π) * ∫ x, (‖x‖ : ℂ) ^ (1 : ℂ) *
          Complex.log ‖x‖ * (((x a / ‖x‖ : ℝ) : ℂ) * (∂_{EuclideanSpace.single b (1 : ℝ)} ψ) x) :=
    fun a b => by
      simp only [boundaryB3_two_mul_eq]
      rw [integral_sub ((integrable_norm_mul_coord _ a).const_mul _)
        ((integrable_log_mul_coord _ a).const_mul _), integral_const_mul, integral_const_mul]
  have hP : ∀ a b : Fin 2, ∫ x, (‖x‖ : ℂ) * (((x a / ‖x‖ : ℝ) : ℂ) *
      (∂_{EuclideanSpace.single b (1 : ℝ)} ψ) x) =
      ∫ x, (‖x‖ : ℂ) * (((x b / ‖x‖ : ℝ) : ℂ) * (∂_{EuclideanSpace.single a (1 : ℝ)} ψ) x) := by
    intro a b
    have h := congrArg (fun T : 𝓢'(𝔼₂, ℂ) => T ψ) (lineDerivOp_uStar_comm (V := 𝔼₂)
      (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) 1)
    simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, neg_inj] at h
    rw [uStar_apply_of_lt _ (re_lt_of_two (by norm_num)), uStar_apply_of_lt _
      (re_lt_of_two (by norm_num)), radialDirFunctional_apply _ (re_lt_of_two (by norm_num)),
      radialDirFunctional_apply _ (re_lt_of_two (by norm_num))] at h
    have h' := mul_left_cancel₀ (radialNormalizer_two_ne_zero (s := 1 + 1) (by norm_num)) h
    simp only [ofReal_inner_single_div, Complex.cpow_one] at h'
    simpa only [mul_assoc] using h'
  have hL : ∀ a b : Fin 2, ∫ x, (‖x‖ : ℂ) ^ (1 : ℂ) * Complex.log ‖x‖ * (((x a / ‖x‖ : ℝ) : ℂ) *
      (∂_{EuclideanSpace.single b (1 : ℝ)} ψ) x) = ∫ x, (‖x‖ : ℂ) ^ (1 : ℂ) *
        Complex.log ‖x‖ * (((x b / ‖x‖ : ℝ) : ℂ) * (∂_{EuclideanSpace.single a (1 : ℝ)} ψ) x) := by
    intro a b
    have h := integral_log_inner_lineDerivOp_comm (V := 𝔼₂) (EuclideanSpace.single b 1)
      (EuclideanSpace.single a 1) 0 ψ
    simpa only [ofReal_inner_single_div, Nat.cast_zero, mul_zero, zero_add] using h
  rw [e, e, hP, hL]

end DerivativesTwo


/-- **`a₁ = −(1/(2π)) ln r` is the fundamental solution of `−Δ₂`** [BDeBDeS14b, §3.3]:
`⟨a₁, −Δψ⟩ = ψ(0)`. -/
theorem integral_boundaryA3_one_mul_neg_laplacian (ψ : 𝓢(𝔼₂, ℂ)) :
    ∫ x, (boundaryA3 1 ‖x‖ : ℂ) * (-Δ ψ) x = ψ 0 := by
  have h := fundamental_even_dim_log (V := 𝔼₂) (j := 0) (by simp) 0 0 ψ
  simp only [zero_mul, add_zero, zero_add, Function.iterate_one, pEven, pZero, pow_zero, one_mul,
    Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero, mul_zero, Complex.cpow_zero,
    radialNormalizer_two_zero, finrank_euclideanSpace, Fintype.card_fin] at h
  rw [← h, ← mul_assoc, ← integral_const_mul (μ := (volume : Measure 𝔼₂))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [boundaryA3_one]
  push_cast
  rw [← Complex.ofReal_log (norm_nonneg x)]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

end ClassicalAnalysis
