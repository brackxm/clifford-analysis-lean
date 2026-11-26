/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PotentialClosedForms
public import ClassicalAnalysis.SpecialFunctions.EvenDimensionGammaProducts
public import ClassicalAnalysis.HalfSpace.PotentialLowDim
public import ClassicalAnalysis.PotentialTheory.LogFundamental
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# The upstream potentials of `ℝ⁴₊`

[BDeBDeS14b, §4]: in `ℝ⁴₊` (`m = 3`, points `(x̲, x₀)`, `r = ρ = |x̲|`) the general closed forms of
the upstream potentials of [BDeBDeS14] break down from `A₂` on, logarithms appear, and the
potentials are fixed by the paper's two conditions `∂_{x₀}A_j = A_{j−1}`,
`A_j(x̲, 0+) = a_j(x̲)`, with the
boundary values `a_j` of Remark 4.2 (taken there from [BDeBDeS12]). Clifford-free:

* `momentK4`, `momentK4_eq` — `Kᵢ(t, r) = ∫₀ᵗ sⁱ/(s² + r²) ds =
  Eᵢ + (−1)^{⌊i/2⌋}r^{2⌊i/2⌋}K_{i mod 2}`, `K₀ = (1/r) arctan(t/r)`, `K₁ = ln √(t² + r²) − ln r`;
* `boundaryAlpha4`, `boundaryBeta4`, `boundaryA4` — Remark 4.2: `α_{2k}`, `β_{2k}` by their
  recursions and in closed form (`boundaryAlpha4_eq`, `boundaryBeta4_eq`), the values `a_j`;
* `potentialA4` — `A₀ = −1/(2π²|x|²)` and `A_j`, written by Taylor's formula;
  `hasDerivAt_potentialA4` — **`∂_{x₀}A_{j+1} = A_j`**; `tendsto_potentialA4`,
  `tendsto_integral_potentialA4` — **`A_j → a_j`** pointwise and in `𝓢′`;
  `eq_potentialA4_of_hasDerivAt` — the two conditions determine `A_j`;
* `two_pi_mul_potentialA4_eq`, `two_pi_mul_potentialA4_eq_coeff` — **Proposition 4.1**,
  `2πA_j = U_j (1/r) arctan(r/x₀) + V_j ln √(x₀² + r²) + W_j` with the coefficients `coeffU4`,
  `coeffV4`, `coeffW4`; `hasDerivAt_profileU4`, `hasDerivAt_profileV4`, `profileW4_equation`,
  `coeffV4_coeffW4_boundary`, `coeffU4_boundary` — the equations (4.2)–(4.9);
* `potentialA4_one`, `potentialA4_two`, `two_pi_mul_potentialA4_three`, …, `…_six` — the explicit
  potentials of §4.3;
* `poissonConst_three`, `upPotF_one`, `upPotF_three`, `chainKernelA_zero_dimFour`,
  `chainKernelA_one_dimFour`, `chainKernelB_zero_dimFour`, `chainKernelB_one_dimFour` — at `m = 3`
  the chain's `A₀`, `A₁`, `B₀` ((4.1)), `B₁` are the explicit ones (`potentialB4`);
* `fderiv_potentialA4_two_time`, `fderiv_potentialA4_two_space`, `fderiv_potentialB4_two_time`,
  `sum_fderiv_potentialB4_two`, `fderiv_potentialB4_two_comm` — `∂_{x₀}A₂ = A₁`, `−∂ᵢA₂ = B₁⁽ⁱ⁾`,
  `∂_{x₀}B₂ = B₁`, `div B₂ = A₁`, `∂ᵢB₂⁽ᵏ⁾ = ∂ₖB₂⁽ⁱ⁾`, off the axis `x̲ = 0`;
* `tendsto_integral_potentialB4_two`, `integral_boundaryA4_two_mul_lineDeriv`,
  `sum_integral_boundaryB4_two_mul_lineDeriv`, `integral_boundaryB4_two_mul_lineDeriv_comm` —
  `B₂ → b₂ = (1/(8π))x̲/ρ` in `𝓢′`, and `−∂a₂ = b₁`, `−∂b₂ = a₁` as distributions, through the
  `T*`, `U*` calculus.

The dimension-free tools (Taylor sums, derivatives along lines, dominated convergence) are in
`ClassicalAnalysis/HalfSpace/PotentialLowDim.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Finset
open scoped SchwartzMap InnerProductSpace LineDeriv Nat

namespace ClassicalAnalysis

set_option hygiene false in
local notation "𝔼₃" => EuclideanSpace ℝ (Fin 3)

/-! ## The moments `Kᵢ(t, r) = ∫₀ᵗ sⁱ/(s² + r²) ds` -/

/-- **The moment** `Kᵢ(t, r) = ∫₀ᵗ sⁱ/(s² + r²) ds`, through which the iterated `x₀`-primitives of
`A₀ = −1/(2π²|x|²)` are written. -/
def momentK4 (i : ℕ) (t r : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, s ^ i / (s ^ 2 + r ^ 2)

theorem continuous_momentK4_integrand (i : ℕ) {r : ℝ} (hr : r ≠ 0) :
    Continuous fun s : ℝ => s ^ i / (s ^ 2 + r ^ 2) :=
  (continuous_pow i).div (by fun_prop) fun s => by positivity

theorem hasDerivAt_momentK4 (i : ℕ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => momentK4 i s r) (t ^ i / (t ^ 2 + r ^ 2)) t :=
  ((continuous_momentK4_integrand i hr).integral_hasStrictDerivAt 0 t).hasDerivAt

theorem momentK4_zero_left (i : ℕ) (r : ℝ) : momentK4 i 0 r = 0 := by
  simp [momentK4]

/-- `K_{i+2} = t^{i+1}/(i + 1) − r²Kᵢ`. -/
theorem momentK4_add_two (i : ℕ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    momentK4 (i + 2) t r = t ^ (i + 1) / (i + 1) - r ^ 2 * momentK4 i t r := by
  have hc := continuous_momentK4_integrand i hr
  have e : (fun s : ℝ => s ^ (i + 2) / (s ^ 2 + r ^ 2)) =
      fun s => s ^ i - r ^ 2 * (s ^ i / (s ^ 2 + r ^ 2)) := by
    funext s
    have : s ^ 2 + r ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  rw [momentK4, e, intervalIntegral.integral_sub ((continuous_pow i).intervalIntegrable _ _)
    ((hc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, integral_pow,
    momentK4]
  simp

/-- `K₀ = (1/r) arctan(t/r)`. -/
theorem momentK4_zero {r : ℝ} (hr : 0 < r) (t : ℝ) :
    momentK4 0 t r = arctan (t / r) / r := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s => arctan (s / r) / r)
      (s ^ 0 / (s ^ 2 + r ^ 2)) s := fun s _ => by
    have h := (((hasDerivAt_id' s).div_const r).arctan).div_const r
    convert h using 1
    field_simp
    ring
  rw [momentK4, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_momentK4_integrand 0 hr.ne').intervalIntegrable _ _)]
  simp

/-- `K₁ = log √(t² + r²) − log r`. -/
theorem momentK4_one {r : ℝ} (hr : 0 < r) (t : ℝ) :
    momentK4 1 t r = log √(t ^ 2 + r ^ 2) - log r := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s => log (s ^ 2 + r ^ 2) / 2)
      (s ^ 1 / (s ^ 2 + r ^ 2)) s := fun s _ => by
    have hs : s ^ 2 + r ^ 2 ≠ 0 := by positivity
    have h := ((((hasDerivAt_pow 2 s).add_const (r ^ 2)).log hs)).div_const 2
    convert h using 1
    field_simp
    ring
  rw [momentK4, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_momentK4_integrand 1 hr.ne').intervalIntegrable _ _),
    Real.log_sqrt (by positivity)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  rw [Real.log_pow]
  push_cast
  ring

/-- The polynomial part `Eᵢ(t, r) = ∑_{p < ⌊i/2⌋} (−1)ᵖ r^{2p} t^{i−1−2p}/(i − 1 − 2p)` of `Kᵢ`. -/
def momentPoly4 (i : ℕ) (t r : ℝ) : ℝ :=
  ∑ p ∈ range (i / 2), (-1) ^ p * r ^ (2 * p) * t ^ (i - 1 - 2 * p) / ((i - 1 - 2 * p : ℕ) : ℝ)

theorem momentPoly4_add_two (i : ℕ) (t r : ℝ) :
    momentPoly4 (i + 2) t r = t ^ (i + 1) / (i + 1) - r ^ 2 * momentPoly4 i t r := by
  rw [momentPoly4, show (i + 2) / 2 = i / 2 + 1 by omega, Finset.sum_range_succ',
    momentPoly4, Finset.mul_sum]
  simp only [pow_zero, one_mul, mul_zero, Nat.sub_zero, show i + 2 - 1 = i + 1 by omega]
  push_cast
  rw [sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p < i / 2 := Finset.mem_range.1 hp
  rw [show i + 1 - 2 * (p + 1) = i - 1 - 2 * p by omega]
  ring

/-- **`Kᵢ = Eᵢ + (−1)^{⌊i/2⌋} r^{2⌊i/2⌋} K_{i mod 2}`**. -/
theorem momentK4_eq (i : ℕ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    momentK4 i t r =
      momentPoly4 i t r + (-1) ^ (i / 2) * r ^ (2 * (i / 2)) * momentK4 (i % 2) t r := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i, ih with
    | 0, _ => simp [momentPoly4]
    | 1, _ => simp [momentPoly4]
    | i + 2, ih =>
      rw [momentK4_add_two i hr, ih i (by omega), momentPoly4_add_two,
        show (i + 2) / 2 = i / 2 + 1 by omega, show (i + 2) % 2 = i % 2 by omega]
      ring

/-! ## The boundary values `a_j` of [BDeBDeS14b, Remark 4.2] -/

/-- **`α_{2k}`** of Remark 4.2, by its recursion: `α₀ = −1/(4π³)`,
`α_{2k+2} = −(1/(2π))(1/(2k + 2))α_{2k}`. -/
def boundaryAlpha4 : ℕ → ℝ
  | 0 => -1 / (4 * π ^ 3)
  | k + 1 => -(1 / (2 * π)) * (1 / (2 * (k : ℝ) + 2)) * boundaryAlpha4 k

/-- **`β_{2k}`** of Remark 4.2, by its recursion: `β₀ = 0`, `β_{2k+2} = −(1/(2π))(1/(2k + 2))
(β_{2k} − (4k + 5)/((2k + 2)(2k + 3)) α_{2k})`. -/
def boundaryBeta4 : ℕ → ℝ
  | 0 => 0
  | k + 1 => -(1 / (2 * π)) * (1 / (2 * (k : ℝ) + 2)) *
      (boundaryBeta4 k - (4 * k + 5) / ((2 * k + 2) * (2 * k + 3)) * boundaryAlpha4 k)

/-- **The closed form** `α_{2k} = (−1)^{k+1}/(2^{2k+2}π^{k+3}k!)`. -/
theorem boundaryAlpha4_eq (k : ℕ) :
    boundaryAlpha4 k = (-1) ^ (k + 1) / (2 ^ (2 * k + 2) * π ^ (k + 3) * (k ! : ℝ)) := by
  have hπ := Real.pi_pos.ne'
  induction k with
  | zero => simp [boundaryAlpha4]; ring
  | succ k ih =>
    rw [boundaryAlpha4, ih, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- The recursions of [BDeBDeS14b, Remark 4.2]: `α₀ = −1/(4π³)`, `β₀ = 0`,
`α_{2k+2} = −(1/(2π))(1/(2k + 2))α_{2k}`,
`β_{2k+2} = −(1/(2π))(1/(2k + 2))(β_{2k} − (4k + 5)/((2k + 2)(2k + 3))α_{2k})`. -/
theorem boundaryAlpha4_beta4_recursion (k : ℕ) :
    boundaryAlpha4 0 = -1 / (4 * π ^ 3) ∧ boundaryBeta4 0 = 0 ∧
      boundaryAlpha4 (k + 1) = -(1 / (2 * π)) * (1 / (2 * k + 2)) * boundaryAlpha4 k ∧
      boundaryBeta4 (k + 1) = -(1 / (2 * π)) * (1 / (2 * k + 2)) *
        (boundaryBeta4 k - (4 * k + 5) / ((2 * k + 2) * (2 * k + 3)) * boundaryAlpha4 k) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The closed form** `β_{2k} = (−1)^k(H_{2k+1} − 1)/(2^{2k+2}π^{k+3}k!)`. -/
theorem boundaryBeta4_eq (k : ℕ) :
    boundaryBeta4 k =
      (-1) ^ k * ((harmonic (2 * k + 1) : ℝ) - 1) /
        (2 ^ (2 * k + 2) * π ^ (k + 3) * (k ! : ℝ)) := by
  have hπ := Real.pi_pos.ne'
  induction k with
  | zero => simp [boundaryBeta4, harmonic]
  | succ k ih =>
    have hH : (harmonic (2 * (k + 1) + 1) : ℝ) =
        harmonic (2 * k + 1) + 1 / (2 * k + 2) + 1 / (2 * k + 3) := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, harmonic_succ, harmonic_succ]
      push_cast; ring
    rw [boundaryBeta4, ih, boundaryAlpha4_eq, Nat.factorial_succ, hH]
    push_cast
    field_simp
    ring

/-- **The boundary values** `a_j` of [BDeBDeS14b, Remark 4.2] (from [BDeBDeS12]):
`a_{2k+1} = (−1)ᵏ(1/π)(1/2^{k+2})(1/k!)(1/(2k − 1)!!) r^{2k−1}`,
`a_{2k} = −(α_{2k−2} ln r + β_{2k−2}) 2ᵏπᵏ/(2k − 1)!! r^{2k−2}`, and `a₀ = −1/(2π²r²)`. -/
def boundaryA4 (j : ℕ) (r : ℝ) : ℝ :=
  if j = 0 then -1 / (2 * π ^ 2 * r ^ 2)
  else if Even j then
    -(boundaryAlpha4 (j / 2 - 1) * log r + boundaryBeta4 (j / 2 - 1)) * 2 ^ (j / 2) * π ^ (j / 2) /
      ((j - 1)‼ : ℝ) * r ^ (j - 2)
  else (-1) ^ (j / 2) * (1 / π) * (1 / 2 ^ (j / 2 + 2)) * (1 / ((j / 2)! : ℝ)) *
      (1 / ((j - 2)‼ : ℝ)) * r ^ ((j : ℤ) - 2)

theorem boundaryA4_two_mul_add_one (k : ℕ) (r : ℝ) :
    boundaryA4 (2 * k + 1) r = (-1) ^ k * (1 / π) * (1 / 2 ^ (k + 2)) * (1 / (k ! : ℝ)) *
      (1 / ((2 * k - 1)‼ : ℝ)) * r ^ (2 * (k : ℤ) - 1) := by
  have h1 : ¬ Even (2 * k + 1) := by simp [parity_simps]
  simp only [boundaryA4, Nat.add_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, false_or,
    one_ne_zero, and_false, ↓reduceIte, h1, show (2 * k + 1) / 2 = k by omega,
    show 2 * k + 1 - 2 = 2 * k - 1 by omega]
  push_cast; ring_nf

theorem boundaryA4_two_mul {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    boundaryA4 (2 * k) r = -(boundaryAlpha4 (k - 1) * log r + boundaryBeta4 (k - 1)) * 2 ^ k *
      π ^ k / ((2 * k - 1)‼ : ℝ) * r ^ (2 * k - 2) := by
  have h0 : 2 * k ≠ 0 := by omega
  simp only [boundaryA4, h0, ↓reduceIte, even_two_mul, show 2 * k / 2 = k by omega]

/-- `2π a_{2l+1} = (−1)ˡ r^{2l−1}/(2(2l)!)`. -/
theorem two_pi_mul_boundaryA4_odd (l : ℕ) (r : ℝ) :
    2 * π * boundaryA4 (2 * l + 1) r = (-1) ^ l * r ^ (2 * (l : ℤ) - 1) / (2 * ((2 * l)! : ℝ)) := by
  rw [boundaryA4_two_mul_add_one, factorial_two_mul_eq_doubleFactorial]
  have hπ := Real.pi_pos.ne'
  have h1 : ((2 * l - 1)‼ : ℝ) ≠ 0 := by positivity
  have h2 : (l ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- `β̃_l = −β_{2l} 2^{l+1}π^{l+1}/(2l + 1)!!`: `a_{2l+2} = (−1)ˡ r^{2l} ln r/(2π²(2l + 1)!) +
β̃_l r^{2l}`. -/
def boundaryConst4 (l : ℕ) : ℝ :=
  -boundaryBeta4 l * 2 ^ (l + 1) * π ^ (l + 1) / ((2 * l + 1)‼ : ℝ)

/-- `2π a_{2l+2} = (−1)ˡ r^{2l} ln r/(π(2l + 1)!) + 2π β̃_l r^{2l}`. -/
theorem two_pi_mul_boundaryA4_even (l : ℕ) (r : ℝ) :
    2 * π * boundaryA4 (2 * l + 2) r =
      (-1) ^ l * r ^ (2 * l) * log r / (π * ((2 * l + 1)! : ℝ)) +
        2 * π * boundaryConst4 l * r ^ (2 * l) := by
  rw [show 2 * l + 2 = 2 * (l + 1) by ring, boundaryA4_two_mul (by omega), Nat.add_sub_cancel,
    show 2 * (l + 1) - 2 = 2 * l by omega, show 2 * (l + 1) - 1 = 2 * l + 1 by omega,
    boundaryAlpha4_eq, factorial_two_mul_add_one_eq_doubleFactorial, boundaryConst4]
  have hπ := Real.pi_pos.ne'
  have h1 : ((2 * l + 1)‼ : ℝ) ≠ 0 := by positivity
  have h2 : (l ! : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! ## The upstream potentials `A_j` of `ℝ⁴₊` -/

/-- **The upstream potentials of `ℝ⁴₊`** [BDeBDeS14b, §4.3]: `A₀ = −1/(2π²(x₀² + |x̲|²))` (twice
Green's function of `Δ₄`) and, for `j ≥ 1`, the potential fixed by the paper's two conditions
`∂_{x₀}A_j = A_{j−1}`, `A_j(x̲, 0+) = a_j(x̲)` (`eq_potentialA4_of_hasDerivAt`), written by Taylor's
formula: `A_{n+1} = ∑_{i ≤ n} (x₀^{n−i}/(n − i)!) (a_{i+1} − (−1)ⁱKᵢ(x₀, |x̲|)/(2π² i!))`. -/
def potentialA4 : ℕ → 𝔼₃ × ℝ → ℝ
  | 0, q => -1 / (2 * π ^ 2 * (q.2 ^ 2 + ‖q.1‖ ^ 2))
  | n + 1, q => ∑ i ∈ range (n + 1), q.2 ^ (n - i) / ((n - i)! : ℝ) *
      (boundaryA4 (i + 1) ‖q.1‖ - (-1) ^ i / (2 * π ^ 2 * (i ! : ℝ)) * momentK4 i q.2 ‖q.1‖)

/-- **`∂_{x₀}A_{n+1} = A_n`**, `x̲ ≠ 0`. -/
theorem hasDerivAt_potentialA4 (n : ℕ) {x : 𝔼₃} (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (fun s => potentialA4 (n + 1) (x, s)) (potentialA4 n (x, t)) t := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set c : ℝ := -1 / (2 * π ^ 2 * (t ^ 2 + ‖x‖ ^ 2))
  have hg : ∀ i, HasDerivAt (fun s => boundaryA4 (i + 1) ‖x‖ -
      (-1) ^ i / (2 * π ^ 2 * (i ! : ℝ)) * momentK4 i s ‖x‖)
      (c * ((-1) ^ i * t ^ i / (i ! : ℝ))) t := fun i => by
    have h := ((hasDerivAt_momentK4 i hr t).const_mul
      ((-1) ^ i / (2 * π ^ 2 * (i ! : ℝ)))).const_sub (boundaryA4 (i + 1) ‖x‖)
    convert h using 1
    have : t ^ 2 + ‖x‖ ^ 2 ≠ 0 := by positivity
    have := Real.pi_pos.ne'
    simp only [c]
    field_simp
  have e : ∀ m, (fun s => potentialA4 (m + 1) (x, s)) = fun s => ∑ y ∈ antidiagonal m,
      s ^ y.1 / (y.1 ! : ℝ) * (boundaryA4 (y.2 + 1) ‖x‖ -
        (-1) ^ y.2 / (2 * π ^ 2 * (y.2 ! : ℝ)) * momentK4 y.2 s ‖x‖) := fun m => by
    funext s
    exact (sum_antidiagonal_eq_sum_range_snd (fun p q => s ^ p / (p ! : ℝ) *
      (boundaryA4 (q + 1) ‖x‖ - (-1) ^ q / (2 * π ^ 2 * (q ! : ℝ)) * momentK4 q s ‖x‖)) m).symm
  rcases n with _ | m
  · rw [e 0]
    simpa [potentialA4, c] using hg 0
  · rw [e (m + 1)]
    have h := hasDerivAt_sum_antidiagonal m (F := fun i s => boundaryA4 (i + 1) ‖x‖ -
      (-1) ^ i / (2 * π ^ 2 * (i ! : ℝ)) * momentK4 i s ‖x‖)
      (F' := fun i _ => c * ((-1) ^ i * t ^ i / (i ! : ℝ))) hg
    have hz : ∑ y ∈ antidiagonal (m + 1), t ^ y.1 / (y.1 ! : ℝ) *
        (c * ((-1) ^ y.2 * t ^ y.2 / (y.2 ! : ℝ))) = 0 := by
      have hy : ∀ y ∈ antidiagonal (m + 1), t ^ y.1 / (y.1 ! : ℝ) *
          (c * ((-1) ^ y.2 * t ^ y.2 / (y.2 ! : ℝ))) =
            c * t ^ (m + 1) * ((-1 : ℝ) ^ y.2 / (y.1 ! * y.2 !)) := fun y hy => by
        rw [Finset.mem_antidiagonal] at hy
        rw [← hy, pow_add]
        field_simp
      rw [Finset.sum_congr rfl hy, ← Finset.mul_sum,
        sum_antidiagonal_neg_one_pow_div_factorial (by omega), mul_zero]
    rw [hz, add_zero, ← congrFun (e m) t] at h
    exact h

/-- `A_{n+1}(x̲, 0) = a_{n+1}(x̲)`. -/
theorem potentialA4_time_zero (n : ℕ) (x : 𝔼₃) :
    potentialA4 (n + 1) (x, 0) = boundaryA4 (n + 1) ‖x‖ := by
  simp only [potentialA4]
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi => ?_]
  · simp [momentK4_zero_left]
  · have : n - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
    simp [zero_pow this]

/-- **The boundary value**: `A_{n+1}(x̲, x₀) → a_{n+1}(x̲)` as `x₀ → 0+`, `x̲ ≠ 0`. -/
theorem tendsto_potentialA4 (n : ℕ) {x : 𝔼₃} (hx : x ≠ 0) :
    Tendsto (fun s => potentialA4 (n + 1) (x, s)) (𝓝[>] 0) (𝓝 (boundaryA4 (n + 1) ‖x‖)) := by
  have h := (hasDerivAt_potentialA4 n hx 0).continuousAt.tendsto
  rw [potentialA4_time_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- **The two conditions determine `A_{n+1}`** [BDeBDeS14b, proof of Proposition 4.1]: a function of
`x₀ > 0` with derivative `A_n` and limit `a_{n+1}` at `0+` is `A_{n+1}`. -/
theorem eq_potentialA4_of_hasDerivAt (n : ℕ) {x : 𝔼₃} (hx : x ≠ 0) {F : ℝ → ℝ}
    (hF : ∀ t, 0 < t → HasDerivAt F (potentialA4 n (x, t)) t)
    (hF0 : Tendsto F (𝓝[>] 0) (𝓝 (boundaryA4 (n + 1) ‖x‖))) {t : ℝ} (ht : 0 < t) :
    F t = potentialA4 (n + 1) (x, t) :=
  eq_of_hasDerivAt_of_tendsto_filter (l := 𝓝[>] 0) self_mem_nhdsWithin hF
    (fun s _ => hasDerivAt_potentialA4 n hx s) hF0 (tendsto_potentialA4 n hx) ht

/-! ## Proposition 4.1: the form of `A_j` -/

/-- The coefficient of `QUAT = (1/r) arctan(r/x₀)` in `2π(a_{i+1} − (−1)ⁱKᵢ/(2π² i!))`. -/
def termU4 (i : ℕ) (r : ℝ) : ℝ := if Even i then (-1) ^ (i / 2) * r ^ i / (π * (i ! : ℝ)) else 0

/-- The coefficient of `LNSQ = ln √(x₀² + r²)` in `2π(a_{i+1} − (−1)ⁱKᵢ/(2π² i!))`. -/
def termV4 (i : ℕ) (r : ℝ) : ℝ :=
  if Even i then 0 else (-1) ^ (i / 2) * r ^ (i - 1) / (π * (i ! : ℝ))

/-- The rational part of `2π(a_{i+1} − (−1)ⁱKᵢ/(2π² i!))`. -/
def termW4 (i : ℕ) (t r : ℝ) : ℝ :=
  (-1) ^ (i + 1) * momentPoly4 i t r / (π * (i ! : ℝ)) +
    if Even i then 0 else 2 * π * boundaryConst4 (i / 2) * r ^ (i - 1)

/-- `2π(a_{i+1} − (−1)ⁱKᵢ/(2π² i!)) = uᵢ QUAT + vᵢ LNSQ + wᵢ`, `x₀, r > 0`. -/
theorem two_pi_mul_term_eq (i : ℕ) {t r : ℝ} (ht : 0 < t) (hr : 0 < r) :
    2 * π * (boundaryA4 (i + 1) r - (-1) ^ i / (2 * π ^ 2 * (i ! : ℝ)) * momentK4 i t r) =
      termU4 i r * (arctan (r / t) / r) + termV4 i r * log √(t ^ 2 + r ^ 2) + termW4 i t r := by
  have hπ := Real.pi_pos.ne'
  have hi : (i ! : ℝ) ≠ 0 := by positivity
  rw [momentK4_eq i hr.ne']
  obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' i
  · have hat : arctan (t / r) = π / 2 - arctan (r / t) := by
      rw [← arctan_inv_of_pos (div_pos hr ht), inv_div]
    have hz : r ^ (2 * (l : ℤ) - 1) = r ^ (2 * l) / r := by
      rw [zpow_sub_one₀ hr.ne', show (2 * (l : ℤ)) = ((2 * l : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, div_eq_mul_inv]
    rw [show 2 * l % 2 = 0 by omega, show 2 * l / 2 = l by omega, momentK4_zero hr, hat]
    have ha := two_pi_mul_boundaryA4_odd l r
    rw [hz] at ha
    simp only [termU4, termV4, termW4, even_two_mul, ↓reduceIte, show 2 * l / 2 = l by omega]
    have e1 : ((-1 : ℝ)) ^ (2 * l) = 1 := by rw [pow_mul]; simp
    rw [mul_sub, ha]
    simp only [pow_succ, e1]
    field_simp
    ring
  · have hodd : ¬ Even (2 * l + 1) := by simp [parity_simps]
    rw [show (2 * l + 1) % 2 = 1 by omega, show (2 * l + 1) / 2 = l by omega, momentK4_one hr]
    have ha := two_pi_mul_boundaryA4_even l r
    simp only [termU4, termV4, termW4, hodd, ↓reduceIte, show (2 * l + 1) / 2 = l by omega,
      show 2 * l + 1 + 1 = 2 * l + 2 by ring, show 2 * l + 1 - 1 = 2 * l by omega]
    have e1 : ((-1 : ℝ)) ^ (2 * l) = 1 := by rw [pow_mul]; simp
    rw [mul_sub, ha]
    simp only [pow_succ, e1]
    field_simp
    ring

/-- **The profile `U_n(x₀, r²)`**, the coefficient of `(1/r) arctan(r/x₀)` in `2πA_n`. -/
def profileU4 (n : ℕ) (t r : ℝ) : ℝ :=
  ∑ i ∈ range n, t ^ (n - 1 - i) / ((n - 1 - i)! : ℝ) * termU4 i r

/-- **The profile `V_n(x₀, r²)`**, the coefficient of `ln √(x₀² + r²)` in `2πA_n`. -/
def profileV4 (n : ℕ) (t r : ℝ) : ℝ :=
  ∑ i ∈ range n, t ^ (n - 1 - i) / ((n - 1 - i)! : ℝ) * termV4 i r

/-- **The profile `W_n(x₀, r²)`**, the rational part of `2πA_n`. -/
def profileW4 (n : ℕ) (t r : ℝ) : ℝ :=
  ∑ i ∈ range n, t ^ (n - 1 - i) / ((n - 1 - i)! : ℝ) * termW4 i t r

/-- **[BDeBDeS14b, Proposition 4.1]**: `2πA_j = U_j (1/r) arctan(r/x₀) + V_j ln √(x₀² + r²) + W_j`,
`r = |x̲|`, for `j ≥ 1`, `x₀ > 0`, `x̲ ≠ 0`. -/
theorem two_pi_mul_potentialA4_eq {j : ℕ} (hj : 1 ≤ j) {x : 𝔼₃} (hx : x ≠ 0) {t : ℝ}
    (ht : 0 < t) :
    2 * π * potentialA4 j (x, t) = profileU4 j t ‖x‖ * (arctan (‖x‖ / t) / ‖x‖) +
      profileV4 j t ‖x‖ * log √(t ^ 2 + ‖x‖ ^ 2) + profileW4 j t ‖x‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  simp only [potentialA4, profileU4, profileV4, profileW4, Nat.add_sub_cancel, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, two_pi_mul_term_eq i ht hr]
  ring

/-- **The coefficients `u_n^{n−1−2l}`** of `U_n = ∑_l u_n^{n−1−2l} r^{2l} x₀^{n−1−2l}`. -/
def coeffU4 (n l : ℕ) : ℝ := (-1) ^ l / (π * ((2 * l)! : ℝ) * ((n - 1 - 2 * l)! : ℝ))

/-- **The coefficients `v_n^{n−2−2l}`** of `V_n = ∑_l v_n^{n−2−2l} r^{2l} x₀^{n−2−2l}`. -/
def coeffV4 (n l : ℕ) : ℝ := (-1) ^ l / (π * ((2 * l + 1)! : ℝ) * ((n - 2 - 2 * l)! : ℝ))

/-- **The coefficients `w_n^{n−2−2l}`** of `W_n = ∑_l w_n^{n−2−2l} r^{2l} x₀^{n−2−2l}`. -/
def coeffW4 (n l : ℕ) : ℝ :=
  ∑ i ∈ (range n).filter (fun i => l < i / 2),
      (-1) ^ (i + 1) * (-1) ^ l / (π * (i ! : ℝ) * ((n - 1 - i)! : ℝ) * ((i - 1 - 2 * l : ℕ) : ℝ)) +
    2 * π * boundaryConst4 l / ((n - 2 - 2 * l)! : ℝ)

theorem profileU4_eq (n : ℕ) (t r : ℝ) :
    profileU4 n t r =
      ∑ l ∈ range ((n + 1) / 2), coeffU4 n l * r ^ (2 * l) * t ^ (n - 1 - 2 * l) := by
  rw [profileU4, sum_range_eq_even_add_odd]
  have hπ := Real.pi_pos.ne'
  rw [Finset.sum_eq_zero (s := range (n / 2)) fun l _ => by
    simp [termU4, show ¬ Even (2 * l + 1) by simp [parity_simps]], add_zero]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [termU4, even_two_mul, ↓reduceIte, coeffU4, show 2 * l / 2 = l by omega]
  have : ((2 * l)! : ℝ) ≠ 0 := by positivity
  have : ((n - 1 - 2 * l)! : ℝ) ≠ 0 := by positivity
  field_simp

theorem profileV4_eq (n : ℕ) (t r : ℝ) :
    profileV4 n t r = ∑ l ∈ range (n / 2), coeffV4 n l * r ^ (2 * l) * t ^ (n - 2 - 2 * l) := by
  rw [profileV4, sum_range_eq_even_add_odd]
  have hπ := Real.pi_pos.ne'
  rw [Finset.sum_eq_zero (s := range ((n + 1) / 2)) fun l _ => by simp [termV4], zero_add]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [termV4, show ¬ Even (2 * l + 1) by simp [parity_simps], ↓reduceIte, coeffV4,
    show (2 * l + 1) / 2 = l by omega, show 2 * l + 1 - 1 = 2 * l by omega,
    show n - 1 - (2 * l + 1) = n - 2 - 2 * l by omega]
  have : ((2 * l + 1)! : ℝ) ≠ 0 := by positivity
  have : ((n - 2 - 2 * l)! : ℝ) ≠ 0 := by positivity
  field_simp

theorem profileW4_eq (n : ℕ) (t r : ℝ) :
    profileW4 n t r = ∑ l ∈ range (n / 2), coeffW4 n l * r ^ (2 * l) * t ^ (n - 2 - 2 * l) := by
  have hπ := Real.pi_pos.ne'
  simp only [profileW4, termW4, mul_add, Finset.sum_add_distrib]
  have hβ : ∑ i ∈ range n, t ^ (n - 1 - i) / ((n - 1 - i)! : ℝ) *
      (if Even i then 0 else 2 * π * boundaryConst4 (i / 2) * r ^ (i - 1)) =
      ∑ l ∈ range (n / 2), 2 * π * boundaryConst4 l / ((n - 2 - 2 * l)! : ℝ) *
        r ^ (2 * l) * t ^ (n - 2 - 2 * l) := by
    rw [sum_range_eq_even_add_odd, Finset.sum_eq_zero (s := range ((n + 1) / 2))
      fun l _ => by simp, zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [show ¬ Even (2 * l + 1) by simp [parity_simps], ↓reduceIte,
      show (2 * l + 1) / 2 = l by omega, show 2 * l + 1 - 1 = 2 * l by omega,
      show n - 1 - (2 * l + 1) = n - 2 - 2 * l by omega]
    ring
  have hE : ∑ i ∈ range n, t ^ (n - 1 - i) / ((n - 1 - i)! : ℝ) *
      ((-1) ^ (i + 1) * momentPoly4 i t r / (π * (i ! : ℝ))) =
      ∑ l ∈ range (n / 2), (∑ i ∈ (range n).filter (fun i => l < i / 2),
        (-1) ^ (i + 1) * (-1) ^ l / (π * (i ! : ℝ) * ((n - 1 - i)! : ℝ) *
          ((i - 1 - 2 * l : ℕ) : ℝ))) * r ^ (2 * l) * t ^ (n - 2 - 2 * l) := by
    simp only [momentPoly4, Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm' (t' := range (n / 2))
      (s' := fun l => (range n).filter (fun i => l < i / 2))
      (fun i l => by simp only [Finset.mem_range, Finset.mem_filter]; omega)]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    have hpow : t ^ (n - 1 - i) * t ^ (i - 1 - 2 * l) = t ^ (n - 2 - 2 * l) := by
      rw [← pow_add]; congr 1; omega
    have h1 : ((i - 1 - 2 * l : ℕ) : ℝ) ≠ 0 := by
      have : 0 < i - 1 - 2 * l := by omega
      positivity
    have : (i ! : ℝ) ≠ 0 := by positivity
    have : ((n - 1 - i)! : ℝ) ≠ 0 := by positivity
    rw [← hpow]
    field_simp
  rw [hβ, hE, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [coeffW4]
  ring

/-- **[BDeBDeS14b, Proposition 4.1]** with the coefficients: for `j ≥ 1`, `x₀ > 0`, `x̲ ≠ 0`,
`r = |x̲|`, `2πA_j = (∑_l u_j^{j−1−2l} r^{2l} x₀^{j−1−2l}) (1/r) arctan(r/x₀) +
(∑_l v_j^{j−2−2l} r^{2l} x₀^{j−2−2l}) ln √(x₀² + r²) + ∑_l w_j^{j−2−2l} r^{2l} x₀^{j−2−2l}`, the
`u`, `v`, `w` real constants. -/
theorem two_pi_mul_potentialA4_eq_coeff {j : ℕ} (hj : 1 ≤ j) {x : 𝔼₃} (hx : x ≠ 0) {t : ℝ}
    (ht : 0 < t) :
    2 * π * potentialA4 j (x, t) =
      (∑ l ∈ range ((j + 1) / 2), coeffU4 j l * ‖x‖ ^ (2 * l) * t ^ (j - 1 - 2 * l)) *
          (arctan (‖x‖ / t) / ‖x‖) +
        (∑ l ∈ range (j / 2), coeffV4 j l * ‖x‖ ^ (2 * l) * t ^ (j - 2 - 2 * l)) *
          log √(t ^ 2 + ‖x‖ ^ 2) +
        ∑ l ∈ range (j / 2), coeffW4 j l * ‖x‖ ^ (2 * l) * t ^ (j - 2 - 2 * l) := by
  rw [two_pi_mul_potentialA4_eq hj hx ht, profileU4_eq, profileV4_eq, profileW4_eq]

/-! ## The equations (4.2)–(4.9) -/

/-- **[BDeBDeS14b, (4.2), (4.6)]**: `∂_{x₀}U_{n+1} = U_n`. -/
theorem hasDerivAt_profileU4 (n : ℕ) (t r : ℝ) :
    HasDerivAt (fun s => profileU4 (n + 1) s r) (profileU4 n t r) t := by
  have e : ∀ m s, profileU4 (m + 1) s r =
      ∑ y ∈ antidiagonal m, s ^ y.1 / (y.1 ! : ℝ) * termU4 y.2 r := fun m s => by
    simp only [profileU4, Nat.add_sub_cancel]
    exact (sum_antidiagonal_eq_sum_range_snd (fun p q => s ^ p / (p ! : ℝ) * termU4 q r) m).symm
  rcases n with _ | m
  · simp only [e, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    simpa [profileU4] using hasDerivAt_const t (termU4 0 r)
  · simp only [e]
    simpa using hasDerivAt_sum_antidiagonal m (F := fun q _ => termU4 q r) (F' := fun _ _ => 0)
      fun q => hasDerivAt_const t _

/-- **[BDeBDeS14b, (4.3), (4.7)]**: `∂_{x₀}V_{n+1} = V_n`. -/
theorem hasDerivAt_profileV4 (n : ℕ) (t r : ℝ) :
    HasDerivAt (fun s => profileV4 (n + 1) s r) (profileV4 n t r) t := by
  have e : ∀ m s, profileV4 (m + 1) s r =
      ∑ y ∈ antidiagonal m, s ^ y.1 / (y.1 ! : ℝ) * termV4 y.2 r := fun m s => by
    simp only [profileV4, Nat.add_sub_cancel]
    exact (sum_antidiagonal_eq_sum_range_snd (fun p q => s ^ p / (p ! : ℝ) * termV4 q r) m).symm
  rcases n with _ | m
  · simp only [e, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    simpa [profileV4] using hasDerivAt_const t (termV4 0 r)
  · simp only [e]
    simpa using hasDerivAt_sum_antidiagonal m (F := fun q _ => termV4 q r) (F' := fun _ _ => 0)
      fun q => hasDerivAt_const t _

theorem differentiable_profileW4 (n : ℕ) (r : ℝ) : Differentiable ℝ fun s => profileW4 n s r := by
  unfold profileW4 termW4 momentPoly4
  fun_prop

/-- `d/dx₀ ((1/r) arctan(r/x₀)) = −1/(x₀² + r²)`. -/
theorem hasDerivAt_arctan_div_div {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (fun s => arctan (r / s) / r) (-1 / (t ^ 2 + r ^ 2)) t := by
  have h := (((hasDerivAt_inv ht.ne').const_mul r).arctan).div_const r
  convert h using 1
  · funext s; simp [div_eq_mul_inv]
  · field_simp

/-- `d/dx₀ ln √(x₀² + r²) = x₀/(x₀² + r²)`. -/
theorem hasDerivAt_log_sqrt_sq_add_sq {r : ℝ} (hr : 0 < r) (t : ℝ) :
    HasDerivAt (fun s => log √(s ^ 2 + r ^ 2)) (t / (t ^ 2 + r ^ 2)) t := by
  have hs : t ^ 2 + r ^ 2 ≠ 0 := by positivity
  have h := ((((hasDerivAt_pow 2 t).add_const (r ^ 2)).log hs)).div_const 2
  convert h using 1
  · funext s; rw [Real.log_sqrt (by positivity)]
  · field_simp; ring

/-- **[BDeBDeS14b, (4.4), (4.8)]**: `−U_j + x₀V_j + (x₀² + r²)∂_{x₀}W_j = (x₀² + r²)W_{j−1}`,
`j ≥ 2`, `x₀ > 0`, `r > 0`. -/
theorem profileW4_equation {j : ℕ} (hj : 2 ≤ j) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    -profileU4 j t r + t * profileV4 j t r + (t ^ 2 + r ^ 2) * deriv (fun s => profileW4 j s r) t =
      (t ^ 2 + r ^ 2) * profileW4 (j - 1) t r := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨x, hx⟩ : ∃ x : 𝔼₃, ‖x‖ = r :=
    ⟨r • EuclideanSpace.single 0 1, by simp [norm_smul, abs_of_pos hr]⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx; linarith
  subst hx
  have hW := (differentiable_profileW4 (n + 1) ‖x‖ t).hasDerivAt
  have hR : HasDerivAt (fun s => profileU4 (n + 1) s ‖x‖ * (arctan (‖x‖ / s) / ‖x‖) +
      profileV4 (n + 1) s ‖x‖ * log √(s ^ 2 + ‖x‖ ^ 2) + profileW4 (n + 1) s ‖x‖)
      (profileU4 n t ‖x‖ * (arctan (‖x‖ / t) / ‖x‖) +
        profileU4 (n + 1) t ‖x‖ * (-1 / (t ^ 2 + ‖x‖ ^ 2)) +
        (profileV4 n t ‖x‖ * log √(t ^ 2 + ‖x‖ ^ 2) +
          profileV4 (n + 1) t ‖x‖ * (t / (t ^ 2 + ‖x‖ ^ 2))) +
        deriv (fun s => profileW4 (n + 1) s ‖x‖) t) t :=
    (((hasDerivAt_profileU4 n t ‖x‖).mul (hasDerivAt_arctan_div_div (norm_pos_iff.2 hx0) ht)).add
      ((hasDerivAt_profileV4 n t ‖x‖).mul
        (hasDerivAt_log_sqrt_sq_add_sq (norm_pos_iff.2 hx0) t))).add hW
  have hL : HasDerivAt (fun s => profileU4 (n + 1) s ‖x‖ * (arctan (‖x‖ / s) / ‖x‖) +
      profileV4 (n + 1) s ‖x‖ * log √(s ^ 2 + ‖x‖ ^ 2) + profileW4 (n + 1) s ‖x‖)
      (2 * π * potentialA4 n (x, t)) t := by
    refine ((hasDerivAt_potentialA4 n hx0 t).const_mul (2 * π)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (two_pi_mul_potentialA4_eq (by omega) hx0 hs).symm
  have hu := hL.unique hR
  rw [two_pi_mul_potentialA4_eq (by omega) hx0 ht] at hu
  have : t ^ 2 + ‖x‖ ^ 2 ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]
  field_simp at hu
  have h2 : ‖x‖ * (-profileU4 (n + 1) t ‖x‖ + t * profileV4 (n + 1) t ‖x‖ +
      (t ^ 2 + ‖x‖ ^ 2) * deriv (fun s => profileW4 (n + 1) s ‖x‖) t -
      (t ^ 2 + ‖x‖ ^ 2) * profileW4 n t ‖x‖) = 0 := by linear_combination -hu
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (norm_pos_iff.2 hx0).ne')

/-- **[BDeBDeS14b, (4.5)]**: `v_{2k}⁰ r^{2k−2} ln r + w_{2k}⁰ r^{2k−2} = 2πa_{2k}`, `k ≥ 1`. -/
theorem coeffV4_coeffW4_boundary {k : ℕ} (hk : 1 ≤ k) (r : ℝ) :
    coeffV4 (2 * k) (k - 1) * r ^ (2 * k - 2) * log r + coeffW4 (2 * k) (k - 1) * r ^ (2 * k - 2) =
      2 * π * boundaryA4 (2 * k) r := by
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have hπ := Real.pi_pos.ne'
  rw [show 2 * (l + 1) = 2 * l + 2 by ring, two_pi_mul_boundaryA4_even, coeffV4, coeffW4,
    Finset.sum_eq_zero fun i hi => ?_]
  · simp only [Nat.add_sub_cancel, show 2 * l + 2 - 2 = 2 * l by omega, Nat.sub_self,
      Nat.factorial_zero, Nat.cast_one, mul_one, div_one, zero_add]
    have : ((2 * l + 1)! : ℝ) ≠ 0 := by positivity
    field_simp
  · simp only [Finset.mem_filter, Finset.mem_range] at hi; omega

/-- **[BDeBDeS14b, (4.9)]**: `(π/2) u_{2k+1}⁰ r^{2k−1} = 2πa_{2k+1}`. -/
theorem coeffU4_boundary (k : ℕ) (r : ℝ) :
    π / 2 * coeffU4 (2 * k + 1) k * r ^ (2 * (k : ℤ) - 1) = 2 * π * boundaryA4 (2 * k + 1) r := by
  have hπ := Real.pi_pos.ne'
  rw [two_pi_mul_boundaryA4_odd, coeffU4, show 2 * k + 1 - 1 - 2 * k = 0 by omega]
  have : ((2 * k)! : ℝ) ≠ 0 := by positivity
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one]
  field_simp

/-! ## The distributional boundary values -/

/-- `|Kᵢ(x₀, r)| ≤ r^{−2}` for `0 ≤ x₀ ≤ 1`. -/
theorem abs_momentK4_le (i : ℕ) {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |momentK4 i t r| ≤ r ^ (-2 : ℝ) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
    (C := r ^ (-2 : ℝ)) (f := fun s : ℝ => s ^ i / (s ^ 2 + r ^ 2)) fun s hs => by
      rw [Set.uIoc_of_le ht0] at hs
      have hs0 : 0 < s := hs.1
      have hs1 : s ≤ 1 := hs.2.trans ht1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_neg hr.le,
        Real.rpow_two, div_le_iff₀ (by positivity)]
      calc s ^ i ≤ 1 := pow_le_one₀ hs0.le hs1
        _ ≤ (r ^ 2)⁻¹ * (s ^ 2 + r ^ 2) := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg s]
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht0] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) ht1)

/-- `|a_j(r)| ≤ C(r^{−2} + r^j)`, `j ≥ 1`. -/
theorem exists_abs_boundaryA4_le {j : ℕ} (hj : 1 ≤ j) :
    ∃ C, ∀ r : ℝ, 0 < r → |boundaryA4 j r| ≤ C * (r ^ (-2 : ℝ) + r ^ (j : ℝ)) := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    set c : ℝ := 2 ^ (l + 1) * π ^ (l + 1) / ((2 * l + 1)‼ : ℝ)
    refine ⟨|c| * (3 * |boundaryAlpha4 l| + |boundaryBeta4 l|), fun r hr => ?_⟩
    have hj' : ((2 * (l + 1) : ℕ) : ℝ) = 2 * l + 2 := by push_cast; ring
    rw [boundaryA4_two_mul (by omega), Nat.add_sub_cancel,
      show 2 * (l + 1) - 1 = 2 * l + 1 by omega,
      show 2 * (l + 1) - 2 = 2 * l by omega, hj']
    have hlog := ClassicalAnalysis.abs_log_le_two_mul_rpow_add r hr.le
    have hp : r ^ (2 * l) = r ^ ((2 * l : ℕ) : ℝ) := (Real.rpow_natCast r _).symm
    set B := r ^ (-2 : ℝ) + r ^ (2 * (l : ℝ) + 2)
    have e1 : r ^ (-(1 / 2 : ℝ)) * r ^ ((2 * l : ℕ) : ℝ) ≤ B := by
      rw [← Real.rpow_add hr]; exact rpow_le_rpow_neg_two_add hr (by push_cast; linarith
        [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]) (by push_cast; linarith)
    have e2 : r * r ^ ((2 * l : ℕ) : ℝ) ≤ B := by
      rw [← Real.rpow_one_add' hr.le (by push_cast; positivity)]
      exact rpow_le_rpow_neg_two_add hr (by push_cast; linarith
        [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]) (by push_cast; linarith)
    have e3 : r ^ ((2 * l : ℕ) : ℝ) ≤ B := rpow_le_rpow_neg_two_add hr (by push_cast; linarith
        [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]) (by push_cast; linarith)
    have hrp : 0 ≤ r ^ ((2 * l : ℕ) : ℝ) := by positivity
    have hB : 0 ≤ B := by positivity
    have hA := abs_nonneg (boundaryAlpha4 l)
    have hβ := abs_nonneg (boundaryBeta4 l)
    calc |-(boundaryAlpha4 l * log r + boundaryBeta4 l) * 2 ^ (l + 1) * π ^ (l + 1) /
          ((2 * l + 1)‼ : ℝ) * r ^ (2 * l)|
        = |c| * |boundaryAlpha4 l * log r + boundaryBeta4 l| * r ^ ((2 * l : ℕ) : ℝ) := by
          rw [hp, show -(boundaryAlpha4 l * log r + boundaryBeta4 l) * 2 ^ (l + 1) * π ^ (l + 1) /
            ((2 * l + 1)‼ : ℝ) * r ^ ((2 * l : ℕ) : ℝ) = -((boundaryAlpha4 l * log r +
              boundaryBeta4 l) * c * r ^ ((2 * l : ℕ) : ℝ)) by simp only [c]; ring,
            abs_neg, abs_mul, abs_mul, abs_of_nonneg hrp]
          ring
      _ ≤ |c| * (|boundaryAlpha4 l| * (2 * r ^ (-(1 / 2 : ℝ)) + r) + |boundaryBeta4 l|) *
          r ^ ((2 * l : ℕ) : ℝ) := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_mul]; gcongr)
      _ = |c| * (2 * |boundaryAlpha4 l| * (r ^ (-(1 / 2 : ℝ)) * r ^ ((2 * l : ℕ) : ℝ)) +
          |boundaryAlpha4 l| * (r * r ^ ((2 * l : ℕ) : ℝ)) +
          |boundaryBeta4 l| * r ^ ((2 * l : ℕ) : ℝ)) := by ring
      _ ≤ |c| * (2 * |boundaryAlpha4 l| * B + |boundaryAlpha4 l| * B + |boundaryBeta4 l| * B) := by
          gcongr
      _ = _ := by ring
  · set c : ℝ := (1 / π) * (1 / 2 ^ (k + 2)) * (1 / (k ! : ℝ)) * (1 / ((2 * k - 1)‼ : ℝ))
    refine ⟨|c|, fun r hr => ?_⟩
    rw [boundaryA4_two_mul_add_one]
    have hz : r ^ (2 * (k : ℤ) - 1) = r ^ (2 * (k : ℝ) - 1) := by
      rw [← Real.rpow_intCast]; push_cast; ring_nf
    rw [hz, show (-1 : ℝ) ^ k * (1 / π) * (1 / 2 ^ (k + 2)) * (1 / (k ! : ℝ)) *
      (1 / ((2 * k - 1)‼ : ℝ)) * r ^ (2 * (k : ℝ) - 1) = (-1) ^ k * c * r ^ (2 * (k : ℝ) - 1) by
        simp only [c]; ring, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ (2 * (k : ℝ) - 1))]
    gcongr
    exact rpow_le_rpow_neg_two_add hr (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      (by push_cast; linarith)

/-- `|A_{n+1}(x̲, x₀)| ≤ C(|x̲|^{−2} + |x̲|^{n+1})` for `0 < x₀ ≤ 1`, `x̲ ≠ 0`. -/
theorem exists_abs_potentialA4_le (n : ℕ) :
    ∃ C, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : 𝔼₃, x ≠ 0 →
      |potentialA4 (n + 1) (x, t)| ≤ C * (‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ ((n + 1 : ℕ) : ℝ)) := by
  choose C hC using fun i : ℕ => exists_abs_boundaryA4_le (j := i + 1) (by omega)
  refine ⟨∑ i ∈ range (n + 1), (2 * |C i| + |(-1) ^ i / (2 * π ^ 2 * (i ! : ℝ))|),
    fun t ht x hx => ?_⟩
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  set B := ‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ ((n + 1 : ℕ) : ℝ)
  have hB : 0 ≤ B := by positivity
  simp only [potentialA4]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hτ : |t ^ (n - i) / ((n - i)! : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by have := ht.1.le; positivity), div_le_one (by positivity)]
    exact (pow_le_one₀ ht.1.le ht.2).trans (Nat.one_le_cast.2 (Nat.factorial_pos _))
  have ha : |boundaryA4 (i + 1) ‖x‖| ≤ 2 * |C i| * B := by
    refine (hC i ‖x‖ hr).trans ?_
    have h1 : ‖x‖ ^ ((i + 1 : ℕ) : ℝ) ≤ B := rpow_le_rpow_neg_two_add hr
      (by push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (by push_cast; linarith
        [(Nat.cast_le.2 hi' : (i : ℝ) ≤ n)])
    have h2 : ‖x‖ ^ (-2 : ℝ) ≤ B := le_add_of_nonneg_right (by positivity)
    calc C i * (‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ ((i + 1 : ℕ) : ℝ))
        ≤ |C i| * (‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ ((i + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C i| * (B + B) := by gcongr
      _ = 2 * |C i| * B := by ring
  have hK := abs_momentK4_le i hr ht.1.le ht.2 (r := ‖x‖)
  have hK' : |momentK4 i t ‖x‖| ≤ B := hK.trans (le_add_of_nonneg_right (by positivity))
  rw [abs_mul]
  calc |t ^ (n - i) / ((n - i)! : ℝ)| * |boundaryA4 (i + 1) ‖x‖ -
        (-1) ^ i / (2 * π ^ 2 * (i ! : ℝ)) * momentK4 i t ‖x‖|
      ≤ 1 * (2 * |C i| * B + |(-1) ^ i / (2 * π ^ 2 * (i ! : ℝ))| * B) := by
        gcongr
        exact (abs_sub _ _).trans (add_le_add ha (by rw [abs_mul]; gcongr))
    _ = _ := by ring

/-- **The distributional boundary values** of the upstream potentials: `A_j(·, x₀) → a_j` in `𝓢′`
as `x₀ → 0+`, `j ≥ 1`. -/
theorem tendsto_integral_potentialA4 {j : ℕ} (hj : 1 ≤ j) (ψ : 𝓢(𝔼₃, ℂ)) :
    Tendsto (fun t => ∫ x, (potentialA4 j (x, t) : ℂ) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, (boundaryA4 j ‖x‖ : ℂ) * ψ x)) := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  obtain ⟨C, hC⟩ := exists_abs_potentialA4_le n
  have hfin : (Module.finrank ℝ 𝔼₃ : ℝ) = 3 := by simp
  have hi1 := integrable_norm_rpow_mul_schwartz ψ (σ := -2) (by rw [hfin]; norm_num)
  have hi2 := integrable_norm_rpow_mul_schwartz ψ (σ := ((n + 1 : ℕ) : ℝ))
    (by rw [hfin]; have := (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ _); linarith)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * (‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ ((n + 1 : ℕ) : ℝ)) * ‖ψ x‖) ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    refine AEStronglyMeasurable.mul ?_ ψ.continuous.aestronglyMeasurable
    have hm : Measurable fun x : 𝔼₃ => ((1 / (2 * π) * (profileU4 (n + 1) t ‖x‖ *
        (arctan (‖x‖ / t) / ‖x‖) + profileV4 (n + 1) t ‖x‖ * log √(t ^ 2 + ‖x‖ ^ 2) +
          profileW4 (n + 1) t ‖x‖) : ℝ) : ℂ) := by
      have hU : Continuous fun r => profileU4 (n + 1) t r := by
        unfold profileU4 termU4
        exact continuous_finsetSum _ fun i _ => by split_ifs <;> fun_prop
      have hV : Continuous fun r => profileV4 (n + 1) t r := by
        unfold profileV4 termV4
        exact continuous_finsetSum _ fun i _ => by split_ifs <;> fun_prop
      have hW : Continuous fun r => profileW4 (n + 1) t r := by
        unfold profileW4 termW4 momentPoly4
        exact continuous_finsetSum _ fun i _ => by split_ifs <;> fun_prop
      refine Complex.measurable_ofReal.comp (Measurable.const_mul ?_ _)
      refine ((hU.measurable.comp measurable_norm).mul ?_).add
        ((hV.measurable.comp measurable_norm).mul ?_) |>.add (hW.measurable.comp measurable_norm)
      · exact (continuous_arctan.measurable.comp (measurable_norm.div_const t)).div measurable_norm
      · exact Real.measurable_log.comp (Real.continuous_sqrt.measurable.comp (by fun_prop))
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [Measure.ae_ne volume 0] with x hx
    rw [← two_pi_mul_potentialA4_eq (by omega) hx ht]
    congr 1
    field_simp
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    filter_upwards [Measure.ae_ne volume 0] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC t ht x hx) (norm_nonneg _)
  · simpa [mul_add, add_mul, mul_assoc] using ((hi1.add hi2).const_mul C)
  · filter_upwards [Measure.ae_ne volume 0] with x hx
    exact ((Complex.continuous_ofReal.tendsto _).comp (tendsto_potentialA4 n hx)).mul_const _

/-! ## The potentials `A₁, …, A₆` in closed form -/

section Explicit

variable {x : 𝔼₃} (hx : x ≠ 0) {t : ℝ} (ht : 0 < t)
include hx ht

/-- **[BDeBDeS14b, §4.3], p. 14**: `A₁ = (1/(2π²))(1/ρ) arctan(ρ/x₀)`, `ρ = |x̲|`. -/
theorem potentialA4_one :
    potentialA4 1 (x, t) = 1 / (2 * π ^ 2) * (1 / ‖x‖) * arctan (‖x‖ / t) := by
  have h := two_pi_mul_potentialA4_eq le_rfl hx ht
  simp [profileU4, profileV4, profileW4, termU4, termV4, termW4, momentPoly4] at h
  have := Real.pi_pos.ne'
  field_simp at h ⊢
  linear_combination h

/-- **[BDeBDeS14b, §4.3], p. 15**: `A₂ = (1/(2π²))((x₀/ρ) arctan(ρ/x₀) + ln √(x₀² + ρ²))`. -/
theorem potentialA4_two : potentialA4 2 (x, t) =
    1 / (2 * π ^ 2) * (t / ‖x‖ * arctan (‖x‖ / t) + log √(t ^ 2 + ‖x‖ ^ 2)) := by
  have h := two_pi_mul_potentialA4_eq (j := 2) (by norm_num) hx ht
  simp [profileU4, profileV4, profileW4, termU4, termV4, termW4, momentPoly4, Nat.even_iff,
    Finset.sum_range_succ, boundaryConst4, boundaryBeta4] at h
  have := Real.pi_pos.ne'
  have := norm_ne_zero_iff.2 hx
  field_simp at h ⊢
  linear_combination h

/-- **[BDeBDeS14b, §4.3], p. 17**: `2πA₃ = (1/(2π))(x₀² − r²) QUAT + (1/π)x₀ LNSQ − (1/(2π))x₀`,
`QUAT = (1/r) arctan(r/x₀)`, `LNSQ = ln √(x₀² + r²)`. -/
theorem two_pi_mul_potentialA4_three : 2 * π * potentialA4 3 (x, t) =
    1 / (2 * π) * (t ^ 2 - ‖x‖ ^ 2) * (arctan (‖x‖ / t) / ‖x‖) +
      1 / π * t * log √(t ^ 2 + ‖x‖ ^ 2) - 1 / (2 * π) * t := by
  rw [two_pi_mul_potentialA4_eq (by norm_num) hx ht]
  simp [profileU4, profileV4, profileW4, termU4, termV4, termW4, momentPoly4, Nat.even_iff,
    Finset.sum_range_succ, boundaryConst4, boundaryBeta4, Nat.factorial]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **[BDeBDeS14b, §4.3], p. 17**: `2πA₄ = ((1/(6π))x₀³ − (1/(2π))r²x₀) QUAT +
((1/(2π))x₀² − (1/(6π))r²) LNSQ − (5/(12π))x₀² + (5/(36π))r²`. -/
theorem two_pi_mul_potentialA4_four : 2 * π * potentialA4 4 (x, t) =
    (1 / (6 * π) * t ^ 3 - 1 / (2 * π) * ‖x‖ ^ 2 * t) * (arctan (‖x‖ / t) / ‖x‖) +
      (1 / (2 * π) * t ^ 2 - 1 / (6 * π) * ‖x‖ ^ 2) * log √(t ^ 2 + ‖x‖ ^ 2) -
        5 / (12 * π) * t ^ 2 + 5 / (36 * π) * ‖x‖ ^ 2 := by
  rw [two_pi_mul_potentialA4_eq (by norm_num) hx ht]
  simp [profileU4, profileV4, profileW4, termU4, termV4, termW4, momentPoly4, Nat.even_iff,
    Finset.sum_range_succ, boundaryConst4, boundaryBeta4, boundaryAlpha4, Nat.factorial]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **[BDeBDeS14b, §4.3], p. 17**: `2πA₅ = ((1/(24π))x₀⁴ − (1/(4π))r²x₀² + (1/(24π))r⁴) QUAT +
((1/(6π))x₀³ − (1/(6π))r²x₀) LNSQ − (13/(72π))x₀³ + (13/(72π))r²x₀`. -/
theorem two_pi_mul_potentialA4_five : 2 * π * potentialA4 5 (x, t) =
    (1 / (24 * π) * t ^ 4 - 1 / (4 * π) * ‖x‖ ^ 2 * t ^ 2 + 1 / (24 * π) * ‖x‖ ^ 4) *
        (arctan (‖x‖ / t) / ‖x‖) +
      (1 / (6 * π) * t ^ 3 - 1 / (6 * π) * ‖x‖ ^ 2 * t) * log √(t ^ 2 + ‖x‖ ^ 2) -
        13 / (72 * π) * t ^ 3 + 13 / (72 * π) * ‖x‖ ^ 2 * t := by
  rw [two_pi_mul_potentialA4_eq (by norm_num) hx ht]
  simp [profileU4, profileV4, profileW4, termU4, termV4, termW4, momentPoly4, Nat.even_iff,
    Finset.sum_range_succ, boundaryConst4, boundaryBeta4, boundaryAlpha4, Nat.factorial]
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **[BDeBDeS14b, §4.3], p. 17**: `2πA₆ = ((1/(120π))x₀⁵ − (1/(12π))r²x₀³ + (1/(24π))r⁴x₀) QUAT +
((1/(24π))x₀⁴ − (1/(12π))r²x₀² + (1/(120π))r⁴) LNSQ − (77/(1440π))x₀⁴ + (77/(720π))r²x₀² −
(77/(7200π))r⁴`. -/
theorem two_pi_mul_potentialA4_six : 2 * π * potentialA4 6 (x, t) =
    (1 / (120 * π) * t ^ 5 - 1 / (12 * π) * ‖x‖ ^ 2 * t ^ 3 + 1 / (24 * π) * ‖x‖ ^ 4 * t) *
        (arctan (‖x‖ / t) / ‖x‖) +
      (1 / (24 * π) * t ^ 4 - 1 / (12 * π) * ‖x‖ ^ 2 * t ^ 2 + 1 / (120 * π) * ‖x‖ ^ 4) *
        log √(t ^ 2 + ‖x‖ ^ 2) -
        77 / (1440 * π) * t ^ 4 + 77 / (720 * π) * ‖x‖ ^ 2 * t ^ 2 - 77 / (7200 * π) * ‖x‖ ^ 4 := by
  rw [two_pi_mul_potentialA4_eq (by norm_num) hx ht]
  simp [profileU4, profileV4, profileW4, termU4, termV4, termW4, momentPoly4, Nat.even_iff,
    Finset.sum_range_succ, boundaryConst4, boundaryBeta4, boundaryAlpha4, Nat.factorial]
  have := Real.pi_pos.ne'
  field_simp
  ring

end Explicit

/-! ## The links with the chain of [BDeBDeS14] at `m = 3` -/

/-- `c₃ = Γ(2)/π² = 1/π² = 2/σ₄`. -/
theorem poissonConst_three : poissonConst 3 = 1 / π ^ 2 := by
  rw [poissonConst, show (((3 : ℕ) : ℝ) + 1) / 2 = 2 by norm_num, Real.rpow_two, Real.Gamma_two]

/-- **Green's function**: `A₀` is the chain's `A₀` at `m = 3`. -/
theorem chainKernelA_zero_dimFour {t : ℝ} (ht : 0 < t) (x : 𝔼₃) :
    chainKernelA 0 (x, t) = (potentialA4 0 (x, t) : ℂ) := by
  rw [chainKernelA_zero_eq (by norm_num) ht, potentialA4, poissonConst_three]
  congr 1
  rw [show -(((3 : ℕ) : ℝ) - 1) / 2 = -1 by norm_num, Real.rpow_neg_one]
  field_simp
  norm_num

/-- `F₁(v) = arctan v`. -/
theorem upPotF_one (v : ℝ) : upPotF 1 v = arctan v := by
  have e : ∀ η : ℝ, η ^ (1 - 1) * (1 + η ^ 2) ^ (-(((1 : ℕ) : ℝ) + 1) / 2) = (1 + η ^ 2)⁻¹ :=
    fun η => by rw [show -(((1 : ℕ) : ℝ) + 1) / 2 = -1 by norm_num, Real.rpow_neg_one]; simp
  simp only [upPotF, e]
  rw [integral_inv_one_add_sq, arctan_zero, sub_zero]

/-- `F₃(v) = ½(arctan v − v/(1 + v²))` [BDeBDeS14b, (4.1)]. -/
theorem upPotF_three (v : ℝ) : upPotF 3 v = (arctan v - v / (1 + v ^ 2)) / 2 := by
  have hd : ∀ η ∈ uIcc (0 : ℝ) v, HasDerivAt (fun η => (arctan η - η / (1 + η ^ 2)) / 2)
      (η ^ (3 - 1) * (1 + η ^ 2) ^ (-((3 : ℕ) + 1 : ℝ) / 2)) η := fun η _ => by
    have h1 : (1 + η ^ 2) ≠ 0 := by positivity
    have h := ((hasDerivAt_arctan η).sub ((hasDerivAt_id' η).div
      ((hasDerivAt_pow 2 η).const_add 1) h1)).div_const 2
    convert h using 1
    rw [show -((3 : ℕ) + 1 : ℝ) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    field_simp
    ring
  rw [upPotF, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    refine (Continuous.intervalIntegrable ?_ _ _)
    exact (continuous_pow _).mul (Continuous.rpow_const (by fun_prop) fun η => Or.inl (by
      positivity)))]
  simp

/-- **The explicit conjugate potentials** of `ℝ⁴₊`, `ρ = |x̲|`, in each coordinate:
`B₀ = (1/(2π²))(xᵢ/ρ³)(arctan(ρ/x₀) − x₀ρ/(x₀² + ρ²))` [BDeBDeS14b, (4.1)],
`B₁ = (1/(2π²))(xᵢ/ρ²)((x₀/ρ) arctan(ρ/x₀) − 1)`,
`B₂ = (1/(4π²))((xᵢ/ρ³)(x₀² + ρ²) arctan(ρ/x₀) − xᵢx₀/ρ²)` [BDeBDeS14b, §4.3, p. 15]. -/
def potentialB4 (j i : Fin 3) (q : 𝔼₃ × ℝ) : ℝ :=
  match j with
  | 0 => 1 / (2 * π ^ 2) * (q.1 i / ‖q.1‖ ^ 3) *
      (arctan (‖q.1‖ / q.2) - q.2 * ‖q.1‖ / (q.2 ^ 2 + ‖q.1‖ ^ 2))
  | 1 => 1 / (2 * π ^ 2) * (q.1 i / ‖q.1‖ ^ 2) * (q.2 / ‖q.1‖ * arctan (‖q.1‖ / q.2) - 1)
  | 2 => 1 / (4 * π ^ 2) * (q.1 i / ‖q.1‖ ^ 3 * (q.2 ^ 2 + ‖q.1‖ ^ 2) * arctan (‖q.1‖ / q.2) -
      q.1 i * q.2 / ‖q.1‖ ^ 2)

/-- **[BDeBDeS14b, (4.1)]**: `B₀ = (2/σ₄)(x̲/ρ³)F₃(ρ/x₀)` is the explicit `B₀`. -/
theorem chainKernelB_zero_dimFour {t : ℝ} (ht : 0 < t) (i : Fin 3) {x : 𝔼₃} (hx : x ≠ 0) :
    chainKernelB 0 i (x, t) = (potentialB4 0 i (x, t) : ℂ) := by
  rw [chainKernelB_zero_eq (by norm_num) ht i hx, poissonConst_three, upPotF_three, potentialB4]
  congr 1
  have := norm_ne_zero_iff.2 hx
  have := Real.pi_pos.ne'
  field_simp

/-- `A₁` is the chain's `A₁` at `m = 3`. -/
theorem chainKernelA_one_dimFour {t : ℝ} (ht : 0 < t) {x : 𝔼₃} (hx : x ≠ 0) :
    chainKernelA 1 (x, t) = (potentialA4 1 (x, t) : ℂ) := by
  rw [chainKernelA_one_eq (by norm_num) ht hx, poissonConst_three, upPotF_one,
    potentialA4_one hx ht]
  congr 1
  push_cast
  ring

/-- `B₁` is the chain's `B₁` at `m = 3`. -/
theorem chainKernelB_one_dimFour {t : ℝ} (ht : 0 < t) (i : Fin 3) {x : 𝔼₃} (hx : x ≠ 0) :
    chainKernelB 1 i (x, t) = (potentialB4 1 i (x, t) : ℂ) := by
  rw [chainKernelB_one_eq (by norm_num) ht i hx, poissonConst_three, upPotF_three, potentialB4]
  congr 1
  rw [show -(((3 : ℕ) : ℝ) - 1) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have := norm_ne_zero_iff.2 hx
  have := Real.pi_pos.ne'
  have : t ^ 2 + ‖x‖ ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-! ## The derivatives of `A₂` and `B₂` -/

/-- `∂_{x₀} arctan(ρ/x₀) = −ρ/(x₀² + ρ²)`. -/
theorem hasDerivAt_arctan_div_left (ρ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s => arctan (ρ / s)) (-ρ / (t ^ 2 + ρ ^ 2)) t := by
  have h := ((hasDerivAt_inv ht).const_mul ρ).arctan
  convert h using 1
  · funext s; simp [div_eq_mul_inv]
  · have : t ^ 2 + ρ ^ 2 ≠ 0 := by positivity
    field_simp

/-- `∂_ρ arctan(ρ/x₀) = x₀/(x₀² + ρ²)`. -/
theorem hasDerivAt_arctan_div_right {t : ℝ} (ht : t ≠ 0) (ρ : ℝ) :
    HasDerivAt (fun p => arctan (p / t)) (t / (t ^ 2 + ρ ^ 2)) ρ := by
  have h := ((hasDerivAt_id' ρ).div_const t).arctan
  convert h using 1
  have : t ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  field_simp

/-- The profile of `A₂`: `(x₀/ρ) arctan(ρ/x₀) + ½ ln(x₀² + ρ²)`, its `x₀`-derivative. -/
theorem hasDerivAt_profileA2_time {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    HasDerivAt (fun s => s / ρ * arctan (ρ / s) + log (s ^ 2 + ρ ^ 2) / 2)
      (1 / ρ * arctan (ρ / t)) t := by
  have hs : t ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  have h := (((hasDerivAt_id' t).div_const ρ).mul (hasDerivAt_arctan_div_left ρ ht.ne')).add
    ((((hasDerivAt_pow 2 t).add_const (ρ ^ 2)).log hs).div_const 2)
  convert h using 1
  have := hρ.ne'
  field_simp
  ring

/-- The profile of `A₂`, its `ρ`-derivative `1/ρ − (x₀/ρ²) arctan(ρ/x₀)`. -/
theorem hasDerivAt_profileA2_radius {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    HasDerivAt (fun p => t / p * arctan (p / t) + log (t ^ 2 + p ^ 2) / 2)
      (1 / ρ - t / ρ ^ 2 * arctan (ρ / t)) ρ := by
  have hs : t ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  have h := ((hasDerivAt_inv hρ.ne').const_mul t |>.mul
    (hasDerivAt_arctan_div_right ht.ne' ρ)).add
    ((((hasDerivAt_pow 2 ρ).const_add (t ^ 2)).log hs).div_const 2)
  convert h using 1
  · funext p; simp [div_eq_mul_inv]
  · have := hρ.ne'
    field_simp
    ring

/-- The profile `h = (x₀² + ρ²) arctan(ρ/x₀)/ρ³ − x₀/ρ²` of `B₂ = x̲h/(4π²)`, its
`x₀`-derivative `(2/ρ²)((x₀/ρ) arctan(ρ/x₀) − 1)`. -/
theorem hasDerivAt_profileB2_time {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    HasDerivAt (fun s => (s ^ 2 + ρ ^ 2) * arctan (ρ / s) / ρ ^ 3 - s / ρ ^ 2)
      (2 / ρ ^ 2 * (t / ρ * arctan (ρ / t) - 1)) t := by
  have hs : t ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  have h := ((((hasDerivAt_pow 2 t).add_const (ρ ^ 2)).mul
    (hasDerivAt_arctan_div_left ρ ht.ne')).div_const (ρ ^ 3)).sub
    ((hasDerivAt_id' t).div_const (ρ ^ 2))
  convert h using 1
  have := hρ.ne'
  field_simp
  ring

/-- The profile `h` of `B₂`, its `ρ`-derivative `(3x₀ρ − (3x₀² + ρ²) arctan(ρ/x₀))/ρ⁴`. -/
theorem hasDerivAt_profileB2_radius {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    HasDerivAt (fun p => (t ^ 2 + p ^ 2) * arctan (p / t) / p ^ 3 - t / p ^ 2)
      ((3 * t * ρ - (3 * t ^ 2 + ρ ^ 2) * arctan (ρ / t)) / ρ ^ 4) ρ := by
  have hs : t ^ 2 + ρ ^ 2 ≠ 0 := by positivity
  have h3 : ρ ^ 3 ≠ 0 := by positivity
  have h2 : ρ ^ 2 ≠ 0 := by positivity
  have h := ((((hasDerivAt_pow 2 ρ).const_add (t ^ 2)).mul
    (hasDerivAt_arctan_div_right ht.ne' ρ)).div (hasDerivAt_pow 3 ρ) h3).sub
    ((hasDerivAt_const ρ t).div (hasDerivAt_pow 2 ρ) h2)
  convert h using 1
  have := hρ.ne'
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- The open set `{x₀ > 0, x̲ ≠ 0}`. -/
def offAxis4 : Set (𝔼₃ × ℝ) := {q | 0 < q.2 ∧ q.1 ≠ 0}

theorem isOpen_offAxis4 : IsOpen offAxis4 :=
  (isOpen_lt continuous_const continuous_snd).inter (isOpen_ne_fun continuous_fst continuous_const)

/-- The closed form of `A₂` used off the axis. -/
def potentialA4TwoForm (q : 𝔼₃ × ℝ) : ℝ :=
  1 / (2 * π ^ 2) * (q.2 / ‖q.1‖ * arctan (‖q.1‖ / q.2) + log (q.2 ^ 2 + ‖q.1‖ ^ 2) / 2)

theorem potentialA4_two_eventuallyEq {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) :
    potentialA4 2 =ᶠ[𝓝 q] potentialA4TwoForm := by
  filter_upwards [isOpen_offAxis4.mem_nhds hq] with p hp
  obtain ⟨y, s⟩ := p
  rw [potentialA4_two hp.2 hp.1, potentialA4TwoForm, Real.log_sqrt (by positivity)]

theorem contDiffAt_potentialA4TwoForm {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) :
    ContDiffAt ℝ 1 potentialA4TwoForm q := by
  have h1 : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq.2
  have h2 : q.2 ≠ 0 := hq.1.ne'
  have h3 : q.2 ^ 2 + ‖q.1‖ ^ 2 ≠ 0 := by have := hq.1; positivity
  have hn : ContDiffAt ℝ 1 (fun q : 𝔼₃ × ℝ => ‖q.1‖) q :=
    (contDiffAt_norm ℝ hq.2).comp q contDiffAt_fst
  have ha : ContDiffAt ℝ 1 (fun q : 𝔼₃ × ℝ => arctan (‖q.1‖ / q.2)) q :=
    Real.contDiff_arctan.contDiffAt.comp q (by fun_prop (disch := first | assumption | simp [*]))
  unfold potentialA4TwoForm
  fun_prop (disch := first | assumption | simp [*])

/-- `A₂` is `C¹` off the axis. -/
theorem contDiffOn_potentialA4_two : ContDiffOn ℝ 1 (potentialA4 2) offAxis4 := fun _ hq =>
  ((contDiffAt_potentialA4TwoForm hq).congr_of_eventuallyEq
    (potentialA4_two_eventuallyEq hq)).contDiffWithinAt

theorem differentiableAt_potentialA4_two {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) :
    DifferentiableAt ℝ (potentialA4 2) q :=
  ((contDiffAt_potentialA4TwoForm hq).congr_of_eventuallyEq
    (potentialA4_two_eventuallyEq hq)).differentiableAt one_ne_zero

/-- **`∂_{x₀}A₂ = A₁`**, off the axis. -/
theorem fderiv_potentialA4_two_time {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) :
    fderiv ℝ (potentialA4 2) q (0, 1) = potentialA4 1 q := by
  rw [(potentialA4_two_eventuallyEq hq).fderiv_eq]
  refine fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialA4TwoForm hq).differentiableAt
    one_ne_zero) ?_
  have hρ : 0 < ‖q.1‖ := norm_pos_iff.2 hq.2
  have h := ((hasDerivAt_profileA2_time hρ hq.1).comp_of_eq (x := (0 : ℝ))
    ((hasDerivAt_id (0 : ℝ)).const_add q.2) (by simp)).const_mul (1 / (2 * π ^ 2))
  simp only [Function.comp_def, id, mul_one] at h
  obtain ⟨x, t⟩ := q
  rw [potentialA4_one hq.2 hq.1]
  convert h using 1
  · funext s; simp [potentialA4TwoForm]
  · ring

/-- **`−∂ᵢA₂ = B₁⁽ⁱ⁾`**, off the axis. -/
theorem fderiv_potentialA4_two_space {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) (i : Fin 3) :
    fderiv ℝ (potentialA4 2) q (EuclideanSpace.single i 1, 0) = -potentialB4 1 i q := by
  rw [(potentialA4_two_eventuallyEq hq).fderiv_eq]
  refine fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialA4TwoForm hq).differentiableAt
    one_ne_zero) ?_
  have hρ : 0 < ‖q.1‖ := norm_pos_iff.2 hq.2
  have hn := hasDerivAt_norm_add_smul hq.2 (EuclideanSpace.single i (1 : ℝ))
  have h := ((hasDerivAt_profileA2_radius hρ hq.1).comp_of_eq (x := (0 : ℝ))
    (by simpa using hn) (by simp)).const_mul (1 / (2 * π ^ 2))
  obtain ⟨x, t⟩ := q
  convert h using 1
  · funext s; simp [potentialA4TwoForm]
  · simp only [potentialB4, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    have := hρ.ne'
    field_simp
    ring

/-- `B₂` is `C¹` off the axis. -/
theorem contDiffAt_potentialB4_two {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) (k : Fin 3) :
    ContDiffAt ℝ 1 (potentialB4 2 k) q := by
  have h1 : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq.2
  have h2 : q.2 ≠ 0 := hq.1.ne'
  have hn : ContDiffAt ℝ 1 (fun q : 𝔼₃ × ℝ => ‖q.1‖) q :=
    (contDiffAt_norm ℝ hq.2).comp q contDiffAt_fst
  have ha : ContDiffAt ℝ 1 (fun q : 𝔼₃ × ℝ => arctan (‖q.1‖ / q.2)) q :=
    Real.contDiff_arctan.contDiffAt.comp q (by fun_prop (disch := first | assumption | simp [*]))
  have hk : ContDiffAt ℝ 1 (fun q : 𝔼₃ × ℝ => q.1 k) q :=
    ((EuclideanSpace.proj k : 𝔼₃ →L[ℝ] ℝ).contDiff.comp contDiff_fst).contDiffAt
  show ContDiffAt ℝ 1 (fun q : 𝔼₃ × ℝ => 1 / (4 * π ^ 2) * (q.1 k / ‖q.1‖ ^ 3 *
    (q.2 ^ 2 + ‖q.1‖ ^ 2) * arctan (‖q.1‖ / q.2) - q.1 k * q.2 / ‖q.1‖ ^ 2)) q
  fun_prop (disch := first | assumption | simp [*])

theorem contDiffOn_potentialB4_two (k : Fin 3) : ContDiffOn ℝ 1 (potentialB4 2 k) offAxis4 :=
  fun _ hq => (contDiffAt_potentialB4_two hq k).contDiffWithinAt

/-- **`∂_{x₀}B₂ = B₁`**, off the axis. -/
theorem fderiv_potentialB4_two_time {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) (k : Fin 3) :
    fderiv ℝ (potentialB4 2 k) q (0, 1) = potentialB4 1 k q := by
  refine fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialB4_two hq k).differentiableAt
    one_ne_zero) ?_
  have hρ : 0 < ‖q.1‖ := norm_pos_iff.2 hq.2
  have h := ((hasDerivAt_profileB2_time hρ hq.1).comp_of_eq (x := (0 : ℝ))
    ((hasDerivAt_id (0 : ℝ)).const_add q.2) (by simp)).const_mul (1 / (4 * π ^ 2) * q.1 k)
  simp only [Function.comp_def, id, mul_one] at h
  obtain ⟨x, t⟩ := q
  convert h using 1
  · funext s
    simp only [potentialB4, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, smul_eq_mul, mul_one]
    ring
  · simp only [potentialB4]
    ring

/-- The derivative of `B₂⁽ᵏ⁾` in `xᵢ`: `(1/(4π²))(δᵢₖh + xₖxᵢ ∂_ρh/ρ)`. -/
theorem fderiv_potentialB4_two_space {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) (i k : Fin 3) :
    fderiv ℝ (potentialB4 2 k) q (EuclideanSpace.single i 1, 0) =
      1 / (4 * π ^ 2) * ((if k = i then 1 else 0) * ((q.2 ^ 2 + ‖q.1‖ ^ 2) *
        arctan (‖q.1‖ / q.2) / ‖q.1‖ ^ 3 - q.2 / ‖q.1‖ ^ 2) + q.1 k * q.1 i / ‖q.1‖ *
        ((3 * q.2 * ‖q.1‖ - (3 * q.2 ^ 2 + ‖q.1‖ ^ 2) * arctan (‖q.1‖ / q.2)) / ‖q.1‖ ^ 4)) := by
  refine fderiv_apply_eq_of_hasDerivAt_line ((contDiffAt_potentialB4_two hq k).differentiableAt
    one_ne_zero) ?_
  have hρ : 0 < ‖q.1‖ := norm_pos_iff.2 hq.2
  have hn := hasDerivAt_norm_add_smul hq.2 (EuclideanSpace.single i (1 : ℝ))
  have hh := (hasDerivAt_profileB2_radius hρ hq.1).comp_of_eq (x := (0 : ℝ)) (by simpa using hn)
    (by simp)
  have hc : HasDerivAt (fun s : ℝ => (q.1 + s • EuclideanSpace.single i (1 : ℝ)) k)
      (if k = i then 1 else 0) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const
      (EuclideanSpace.single i (1 : ℝ) k)).const_add (q.1 k)
    simpa [PiLp.single_apply] using this
  have h := (hc.mul hh).const_mul (1 / (4 * π ^ 2))
  obtain ⟨x, t⟩ := q
  convert h using 1
  · funext s; simp only [potentialB4, Pi.mul_apply, Function.comp_apply, Prod.smul_mk, smul_zero,
      Prod.mk_add_mk, add_zero]
    ring
  · simp only [EuclideanSpace.inner_single_right, one_mul, conj_trivial, zero_smul, add_zero,
      Function.comp_apply]
    ring

/-- **`div B₂ = A₁`**, the scalar part of `−∂B₂ = A₁`, off the axis. -/
theorem sum_fderiv_potentialB4_two {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) :
    ∑ i : Fin 3, fderiv ℝ (potentialB4 2 i) q (EuclideanSpace.single i 1, 0) = potentialA4 1 q := by
  simp only [fderiv_potentialB4_two_space hq]
  obtain ⟨x, t⟩ := q
  rw [potentialA4_one hq.2 hq.1]
  have hρ : 0 < ‖x‖ := norm_pos_iff.2 hq.2
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  set A := arctan (‖x‖ / t)
  have hs : ∀ a b c : ℝ, (∑ i : Fin 3, 1 / (4 * π ^ 2) * ((if i = i then 1 else 0) * a +
      x i * x i / b * c)) = 1 / (4 * π ^ 2) * (3 * a + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) / b * c) :=
    fun a b c => by simp only [Fin.sum_univ_three, ↓reduceIte]; ring
  simp only at hs
  rw [hs, hn]
  have := hρ.ne'
  have := Real.pi_pos.ne'
  field_simp
  ring

/-- **The bivector part of `−∂B₂ = A₁` vanishes**: `∂ᵢB₂⁽ᵏ⁾ = ∂ₖB₂⁽ⁱ⁾`, off the axis. -/
theorem fderiv_potentialB4_two_comm {q : 𝔼₃ × ℝ} (hq : q ∈ offAxis4) (i k : Fin 3) :
    fderiv ℝ (potentialB4 2 k) q (EuclideanSpace.single i 1, 0) =
      fderiv ℝ (potentialB4 2 i) q (EuclideanSpace.single k 1, 0) := by
  rw [fderiv_potentialB4_two_space hq, fderiv_potentialB4_two_space hq]
  by_cases h : k = i
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte]
    ring

/-! ## The boundary values `a₁`, `a₂`, `b₂` and their derivatives -/

/-- `a₁ = 1/(4πr)`. -/
theorem boundaryA4_one (r : ℝ) : boundaryA4 1 r = 1 / (4 * π * r) := by
  have h := boundaryA4_two_mul_add_one 0 r
  simp only [mul_zero, zero_add, pow_zero, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
    show (0 - 1 : ℕ)‼ = 1 from rfl, zero_sub, zpow_neg_one] at h
  rw [h]
  field_simp
  ring

/-- `a₂ = (1/(2π²)) ln r`. -/
theorem boundaryA4_two (r : ℝ) : boundaryA4 2 r = 1 / (2 * π ^ 2) * log r := by
  have h := boundaryA4_two_mul (k := 1) le_rfl r
  simp only [mul_one, Nat.sub_self, boundaryAlpha4, boundaryBeta4, pow_one, pow_zero] at h
  rw [h]
  have := Real.pi_pos.ne'
  simp only [show (2 - 1 : ℕ)‼ = 1 from rfl, Nat.cast_one, div_one]
  field_simp
  ring

/-- **The boundary value of `B₂`**: `B₂⁽ⁱ⁾(x̲, x₀) → b₂⁽ⁱ⁾ = (1/(8π))xᵢ/ρ` as `x₀ → 0+`,
`x̲ ≠ 0`. -/
theorem tendsto_potentialB4_two {x : 𝔼₃} (hx : x ≠ 0) (i : Fin 3) :
    Tendsto (fun t => potentialB4 2 i (x, t)) (𝓝[>] 0) (𝓝 (x i / (8 * π * ‖x‖))) := by
  have hρ : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hA : Tendsto (fun t => arctan (‖x‖ / t)) (𝓝[>] 0) (𝓝 (π / 2)) := by
    have h := (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop hρ
    exact (tendsto_nhds_of_tendsto_nhdsWithin tendsto_arctan_atTop).comp
      (h.congr fun t => by simp [div_eq_mul_inv])
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := ((((ht.pow 2).add_const (‖x‖ ^ 2)).const_mul (x i / ‖x‖ ^ 3)).mul hA).sub
    ((ht.const_mul (x i)).div_const (‖x‖ ^ 2)) |>.const_mul (1 / (4 * π ^ 2))
  convert h using 2
  · simp only [potentialB4]
  · have := hρ.ne'
    have := Real.pi_pos.ne'
    field_simp
    ring

/-- **The distributional boundary value of `B₂`**: `B₂⁽ⁱ⁾(·, x₀) → b₂⁽ⁱ⁾ = (1/(8π))xᵢ/ρ` in `𝓢′`. -/
theorem tendsto_integral_potentialB4_two (i : Fin 3) (ψ : 𝓢(𝔼₃, ℂ)) :
    Tendsto (fun t => ∫ x, (potentialB4 2 i (x, t) : ℂ) * ψ x) (𝓝[>] 0)
      (𝓝 (∫ x, ((x i / (8 * π * ‖x‖) : ℝ) : ℂ) * ψ x)) := by
  set C : ℝ := 1 / (4 * π ^ 2) * (π / 2 + 1)
  refine tendsto_integral_of_le_sum_rpow ψ (F := fun t x => potentialB4 2 i (x, t))
    (f := fun x => x i / (8 * π * ‖x‖)) (fun t => ?_) Finset.univ (fun _ : Fin 2 => 2 * C)
    ![-2, 0] (fun _ _ => by positivity) (fun k _ => by fin_cases k <;> norm_num)
    (fun t ht x hx => ?_) (fun x hx => tendsto_potentialB4_two hx i)
  · have hk : Measurable fun x : 𝔼₃ => x i := (EuclideanSpace.proj i : 𝔼₃ →L[ℝ] ℝ).measurable
    simp only [potentialB4]
    exact measurable_const.mul (((hk.div (measurable_norm.pow_const 3)).mul
      ((measurable_norm.pow_const 2).const_add _)).mul (continuous_arctan.measurable.comp
        (measurable_norm.div_const t)) |>.sub ((hk.mul_const t).div (measurable_norm.pow_const 2)))
  · have hρ : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hxi : |x i| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x i
    have harc : |arctan (‖x‖ / t)| ≤ π / 2 := abs_le.2 ⟨(neg_pi_div_two_lt_arctan _).le,
      (arctan_lt_pi_div_two _).le⟩
    have h1 : ‖x‖ ^ (-1 : ℝ) ≤ ‖x‖ ^ (-2 : ℝ) + ‖x‖ ^ (0 : ℝ) :=
      rpow_le_rpow_neg_two_add hρ (by norm_num) (by norm_num)
    have h2 : ‖x‖ ^ (-1 : ℝ) = 1 / ‖x‖ := by rw [Real.rpow_neg_one, one_div]
    have h3 : ‖x‖ ^ (-2 : ℝ) = 1 / ‖x‖ ^ 2 := by
      rw [Real.rpow_neg hρ.le, Real.rpow_two, one_div]
    rw [h2, h3, Real.rpow_zero] at h1
    have ht1 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have hp : 0 < π := Real.pi_pos
    have e1 : |x i / ‖x‖ ^ 3 * (t ^ 2 + ‖x‖ ^ 2) * arctan (‖x‖ / t)| ≤
        π / 2 * (1 / ‖x‖ ^ 2 + 1) := by
      rw [abs_mul, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖x‖ ^ 3),
        abs_of_pos (by have := ht.1; positivity : (0 : ℝ) < t ^ 2 + ‖x‖ ^ 2)]
      calc |x i| / ‖x‖ ^ 3 * (t ^ 2 + ‖x‖ ^ 2) * |arctan (‖x‖ / t)|
          ≤ ‖x‖ / ‖x‖ ^ 3 * (1 + ‖x‖ ^ 2) * (π / 2) := by gcongr
        _ = π / 2 * (1 / ‖x‖ ^ 2 + 1) := by field_simp
    have e2 : |x i * t / ‖x‖ ^ 2| ≤ 1 / ‖x‖ ^ 2 + 1 := by
      rw [abs_div, abs_mul, abs_of_pos ht.1, abs_of_pos (by positivity : (0 : ℝ) < ‖x‖ ^ 2)]
      calc |x i| * t / ‖x‖ ^ 2 ≤ ‖x‖ * 1 / ‖x‖ ^ 2 := by
            exact div_le_div_of_nonneg_right (mul_le_mul hxi ht.2 ht.1.le (norm_nonneg _))
              (by positivity)
        _ = 1 / ‖x‖ := by field_simp
        _ ≤ _ := h1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, potentialB4]
    rw [h3, Real.rpow_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * π ^ 2))]
    calc 1 / (4 * π ^ 2) * |x i / ‖x‖ ^ 3 * (t ^ 2 + ‖x‖ ^ 2) * arctan (‖x‖ / t) -
          x i * t / ‖x‖ ^ 2|
        ≤ 1 / (4 * π ^ 2) * (π / 2 * (1 / ‖x‖ ^ 2 + 1) + (1 / ‖x‖ ^ 2 + 1)) := by
          gcongr; exact (abs_sub _ _).trans (add_le_add e1 e2)
      _ ≤ 2 * C * (1 / ‖x‖ ^ 2) + 2 * C * 1 := by
          have hk : 0 ≤ 1 / (4 * π ^ 2) * (π / 2 + 1) * (1 / ‖x‖ ^ 2 + 1) := by positivity
          simp only [C]
          linarith [hk]

/-- `⟨U*_s, φ⟩_v = N(s + 1) ∫ |x|^s ⟨ω, v⟩ φ` for real `s > −3`, `N` the normalizer. -/
theorem uStar_dimFour_apply (v : 𝔼₃) {s : ℝ} (hs : -3 < s) (ψ : 𝓢(𝔼₃, ℂ)) :
    uStar 𝔼₃ v s ψ = radialNormalizer 𝔼₃ ((s : ℂ) + 1) *
      ∫ x, ((‖x‖ ^ s * (⟪x, v⟫_ℝ / ‖x‖) : ℝ) : ℂ) * ψ x := by
  rw [uStar_apply_of_lt v (by simpa using hs), radialDirFunctional_apply v (by simpa using hs)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (norm_nonneg x)]

/-- `⟨T*_s, φ⟩ = N(s) ∫ |x|^s φ` for real `s > −3`. -/
theorem tStar_dimFour_apply {s : ℝ} (hs : -3 < s) (ψ : 𝓢(𝔼₃, ℂ)) :
    tStar 𝔼₃ s ψ = radialNormalizer 𝔼₃ (s : ℂ) * ∫ x, ((‖x‖ ^ s : ℝ) : ℂ) * ψ x := by
  rw [tStar_apply_of_lt (by simpa using hs), radialPowerFunctional_apply (by simpa using hs)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [Complex.ofReal_cpow (norm_nonneg x)]

theorem radialNormalizer_dimFour_one : radialNormalizer 𝔼₃ 1 = (π : ℂ) ^ 2 := by
  rw [radialNormalizer, finrank_euclideanSpace_fin]
  norm_num [show ((1 : ℂ) + 3) / 2 = ((2 : ℕ) : ℂ) by norm_num, Complex.Gamma_nat_eq_factorial]

theorem radialNormalizer_dimFour_neg_one : radialNormalizer 𝔼₃ (-1) = π := by
  rw [radialNormalizer, finrank_euclideanSpace_fin]
  norm_num [show ((-1 : ℂ) + 3) / 2 = 1 by norm_num]

/-- **`−∂a₂ = b₁`** [BDeBDeS14b, §4.3, Property 5 in `ℝ⁴₊`], in each coordinate, as distributions:
`∫ a₂ ∂ᵢφ = ∫ b₁⁽ⁱ⁾φ`, `a₂ = (1/(2π²)) ln ρ`, `b₁⁽ⁱ⁾ = −xᵢ/(2π²ρ²)`. -/
theorem integral_boundaryA4_two_mul_lineDeriv (i : Fin 3) (ψ : 𝓢(𝔼₃, ℂ)) :
    ∫ x, (boundaryA4 2 ‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      ∫ x, ((-(x i) / (2 * π ^ 2 * ‖x‖ ^ 2) : ℝ) : ℂ) * ψ x := by
  have h := neg_integral_log_mul_lineDerivOp (EuclideanSpace.single i (1 : ℝ)) ψ
  rw [show ((-1 : ℂ)) = ((-1 : ℝ) : ℂ) by push_cast; ring, uStar_dimFour_apply _ (by norm_num)] at h
  have hN : radialNormalizer 𝔼₃ (((-1 : ℝ) : ℂ) + 1) =
      (π : ℂ) ^ ((Module.finrank ℝ 𝔼₃ : ℂ) / 2) /
        Complex.Gamma ((Module.finrank ℝ 𝔼₃ : ℂ) / 2) := by
    rw [radialNormalizer]; push_cast; ring_nf
  rw [hN] at h
  have hG : Complex.Gamma ((Module.finrank ℝ 𝔼₃ : ℂ) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp)
  have hp : (π : ℂ) ^ ((Module.finrank ℝ 𝔼₃ : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => Real.pi_ne_zero (by exact_mod_cast h.1)
  have hc : 2 / (2 * (π : ℂ) ^ ((Module.finrank ℝ 𝔼₃ : ℂ) / 2) /
      Complex.Gamma ((Module.finrank ℝ 𝔼₃ : ℂ) / 2)) * ((π : ℂ) ^ ((Module.finrank ℝ 𝔼₃ : ℂ) / 2) /
      Complex.Gamma ((Module.finrank ℝ 𝔼₃ : ℂ) / 2)) = 1 := by field_simp
  rw [← mul_assoc, hc, one_mul] at h
  have e1 : (fun x : 𝔼₃ => (boundaryA4 2 ‖x‖ : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x) =
      fun x => (1 / (2 * (π : ℂ) ^ 2)) *
        (Complex.log ‖x‖ * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x) := by
    funext x
    rw [boundaryA4_two, ← Complex.ofReal_log (norm_nonneg x)]
    push_cast; ring
  have e2 : (fun x : 𝔼₃ => ((-(x i) / (2 * π ^ 2 * ‖x‖ ^ 2) : ℝ) : ℂ) * ψ x) =
      fun x => (-(1 / (2 * (π : ℂ) ^ 2))) * ((((‖x‖ ^ (-1 : ℝ)) *
        (⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ / ‖x‖) : ℝ) : ℂ) * ψ x) := by
    funext x
    rw [Real.rpow_neg_one, EuclideanSpace.inner_single_right]
    simp only [one_mul, conj_trivial]
    push_cast
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have := norm_ne_zero_iff.2 hx
      have := Real.pi_pos.ne'
      field_simp
  rw [e1, e2, integral_const_mul, integral_const_mul, ← h]
  ring

/-- **`−∂b₂ = a₁`, the scalar part** [BDeBDeS14b, §4.3, Property 5 in `ℝ⁴₊`]: as distributions,
`∑ᵢ ∂ᵢb₂⁽ⁱ⁾ = a₁`, i.e. `∑ᵢ ∫ b₂⁽ⁱ⁾ ∂ᵢφ = −∫ a₁φ`, `b₂⁽ⁱ⁾ = xᵢ/(8πρ)`, `a₁ = 1/(4πρ)`. -/
theorem sum_integral_boundaryB4_two_mul_lineDeriv (ψ : 𝓢(𝔼₃, ℂ)) :
    ∑ i : Fin 3, ∫ x, ((x i / (8 * π * ‖x‖) : ℝ) : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      -∫ x, (boundaryA4 1 ‖x‖ : ℂ) * ψ x := by
  have h := sum_uStar_lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ) 0 ψ
  simp only [EuclideanSpace.basisFun_apply] at h
  rw [show ((0 : ℂ)) = ((0 : ℝ) : ℂ) by simp] at h
  simp only [uStar_dimFour_apply _ (show (-3 : ℝ) < 0 by norm_num)] at h
  rw [show ((0 : ℝ) : ℂ) - 1 = ((-1 : ℝ) : ℂ) by push_cast; ring,
    tStar_dimFour_apply (by norm_num)] at h
  rw [show ((0 : ℝ) : ℂ) + 1 = 1 by simp, radialNormalizer_dimFour_one,
    show (((-1 : ℝ)) : ℂ) = -1 by simp, radialNormalizer_dimFour_neg_one] at h
  have e1 : ∀ i : Fin 3, (fun x : 𝔼₃ => ((x i / (8 * π * ‖x‖) : ℝ) : ℂ) *
      (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x) = fun x => (1 / (8 * (π : ℂ))) *
        ((((‖x‖ ^ (0 : ℝ)) * (⟪x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ / ‖x‖) : ℝ) : ℂ) *
          (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x) := fun i => by
    funext x
    rw [Real.rpow_zero, EuclideanSpace.inner_single_right]
    simp only [one_mul, conj_trivial]
    push_cast; ring
  have e2 : (fun x : 𝔼₃ => (boundaryA4 1 ‖x‖ : ℂ) * ψ x) =
      fun x => (1 / (4 * (π : ℂ))) * (((‖x‖ ^ (-1 : ℝ) : ℝ) : ℂ) * ψ x) := by
    funext x
    rw [boundaryA4_one, Real.rpow_neg_one]
    push_cast; ring
  simp only [e1, e2, integral_const_mul]
  rw [← Finset.mul_sum]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h' := congrArg (fun z => z / (π : ℂ) ^ 2) h
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (pow_ne_zero 2 hπ)] at h'
  rw [h']
  field_simp
  ring

/-- **`−∂b₂ = a₁`, the bivector part vanishes**: `∂ᵢb₂⁽ᵏ⁾ = ∂ₖb₂⁽ⁱ⁾` as distributions,
`∫ b₂⁽ᵏ⁾ ∂ᵢφ = ∫ b₂⁽ⁱ⁾ ∂ₖφ`. -/
theorem integral_boundaryB4_two_mul_lineDeriv_comm (i k : Fin 3) (ψ : 𝓢(𝔼₃, ℂ)) :
    ∫ x, ((x k / (8 * π * ‖x‖) : ℝ) : ℂ) * (∂_{EuclideanSpace.single i (1 : ℝ)} ψ) x =
      ∫ x, ((x i / (8 * π * ‖x‖) : ℝ) : ℂ) * (∂_{EuclideanSpace.single k (1 : ℝ)} ψ) x := by
  have h := congrArg (fun T : 𝓢'(𝔼₃, ℂ) => T ψ) (lineDerivOp_uStar_comm (V := 𝔼₃)
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single k (1 : ℝ)) ((0 : ℝ) : ℂ))
  simp only [TemperedDistribution.lineDerivOp_apply_apply, map_neg, neg_inj] at h
  rw [uStar_dimFour_apply _ (by norm_num), uStar_dimFour_apply _ (by norm_num)] at h
  have hN : radialNormalizer 𝔼₃ (((0 : ℝ) : ℂ) + 1) ≠ 0 := by
    rw [show ((0 : ℝ) : ℂ) + 1 = 1 by simp, radialNormalizer_dimFour_one]
    exact pow_ne_zero 2 (by exact_mod_cast Real.pi_ne_zero)
  have h2 := mul_left_cancel₀ hN h
  have e : ∀ j l : Fin 3, (fun x : 𝔼₃ => ((x j / (8 * π * ‖x‖) : ℝ) : ℂ) *
      (∂_{EuclideanSpace.single l (1 : ℝ)} ψ) x) = fun x => (1 / (8 * (π : ℂ))) *
        ((((‖x‖ ^ (0 : ℝ)) * (⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / ‖x‖) : ℝ) : ℂ) *
          (∂_{EuclideanSpace.single l (1 : ℝ)} ψ) x) := fun j l => by
    funext x
    rw [Real.rpow_zero, EuclideanSpace.inner_single_right]
    simp only [one_mul, conj_trivial]
    push_cast; ring
  rw [e, e, integral_const_mul, integral_const_mul, h2]

end ClassicalAnalysis
