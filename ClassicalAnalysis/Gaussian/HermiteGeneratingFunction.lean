/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HermiteFunctions
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.RingTheory.Polynomial.Tower


/-!
# The generating function of the Hermite polynomials

For mathlib's probabilists' Hermite polynomials `Heₙ` (`Polynomial.hermite`):

* `iteratedDeriv_succ_hermiteGenerating` — `G(s) = e^{xs − s²/2}` satisfies `G′ = (x − s) G`, so
  `G^{(m+1)} = (x − s) G^{(m)} − m G^{(m−1)}`;
* `iteratedDeriv_hermiteGenerating_zero` — `G^{(m)}(0) = Heₘ(x)`, both sides obeying
  `a_{m+2} = x a_{m+1} − (m + 1) aₘ` (`Heₘ₊₁′ = (m + 1) Heₘ`, `derivative_hermite_succ`);
* `hasSum_hermite_mul_pow_div_factorial` — **`∑ₘ Heₘ(x) sᵐ/m! = e^{xs − s²/2}`** for all complex
  `x`, `s`, the Taylor series of the entire `G` (mathlib's `Complex.hasSum_taylorSeries_of_entire`);
* `hasSum_hermiteFunction_mul_pow_div_factorial` — **the generating function of the Hermite
  functions**, `∑ₖ hₖ(y) wᵏ/k! = e^{2yw − w² − y²/2}` for real `y`, `w`, `hₖ = Hₖ e^{−y²/2}` of
  `ClassicalAnalysis/Gaussian/HermiteFunctions.lean` with the physicists' `Hₖ(y) = 2^{k/2} Heₖ(√2 y)`.

Classical; mathlib has the Rodrigues formula but not the generating function. Its Clifford
counterpart, the CK extension of `e^{−|x|²/2} M`, is `CKSmooth/HermiteGenerating.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Complex Nat

namespace ClassicalAnalysis

/-- The generating function `G(s) = e^{xs − s²/2}` of the Hermite polynomials. -/
def hermiteGenerating (x s : ℂ) : ℂ := cexp (x * s - s ^ 2 / 2)

theorem contDiff_hermiteGenerating (x : ℂ) : ContDiff ℂ ⊤ (hermiteGenerating x) := by
  unfold hermiteGenerating; fun_prop

theorem hasDerivAt_hermiteGenerating (x s : ℂ) :
    HasDerivAt (hermiteGenerating x) ((x - s) * hermiteGenerating x s) s := by
  have h1 : HasDerivAt (fun s : ℂ => x * s) x s := by
    simpa using (hasDerivAt_id s).const_mul x
  have h2 : HasDerivAt (fun s : ℂ => s ^ 2 / 2) s s := by
    have := (hasDerivAt_pow 2 s).div_const 2
    convert this using 1
    push_cast; ring
  have h := (h1.sub h2).cexp
  rw [mul_comm] at h
  exact h

theorem differentiable_iteratedDeriv_hermiteGenerating (x : ℂ) (m : ℕ) :
    Differentiable ℂ (iteratedDeriv m (hermiteGenerating x)) :=
  (contDiff_hermiteGenerating x).differentiable_iteratedDeriv m (by exact_mod_cast WithTop.coe_lt_top _)

/-- **The recurrence of the derivatives**: `G^{(m+1)}(s) = (x − s) G^{(m)}(s) − m G^{(m−1)}(s)`. -/
theorem iteratedDeriv_succ_hermiteGenerating (x : ℂ) (m : ℕ) :
    iteratedDeriv (m + 1) (hermiteGenerating x) = fun s =>
      (x - s) * iteratedDeriv m (hermiteGenerating x) s -
        m * iteratedDeriv (m - 1) (hermiteGenerating x) s := by
  induction m with
  | zero =>
    funext s
    simp [(hasDerivAt_hermiteGenerating x s).deriv]
  | succ m ih =>
    funext s
    rw [iteratedDeriv_succ, ih]
    have hD := fun j => differentiable_iteratedDeriv_hermiteGenerating x j
    have h1 : HasDerivAt (iteratedDeriv m (hermiteGenerating x))
        (iteratedDeriv (m + 1) (hermiteGenerating x) s) s := by
      rw [iteratedDeriv_succ]; exact (hD m s).hasDerivAt
    have h2 : HasDerivAt (iteratedDeriv (m - 1) (hermiteGenerating x))
        (iteratedDeriv (m - 1 + 1) (hermiteGenerating x) s) s := by
      rw [iteratedDeriv_succ]; exact (hD (m - 1) s).hasDerivAt
    have h : HasDerivAt (fun s => (x - s) * iteratedDeriv m (hermiteGenerating x) s -
        m * iteratedDeriv (m - 1) (hermiteGenerating x) s)
        (-1 * iteratedDeriv m (hermiteGenerating x) s +
          (x - s) * iteratedDeriv (m + 1) (hermiteGenerating x) s -
          m * iteratedDeriv (m - 1 + 1) (hermiteGenerating x) s) s :=
      (((hasDerivAt_id s).const_sub x).mul h1).sub (h2.const_mul (m : ℂ))
    rw [h.deriv, ih]
    dsimp only
    rcases m with _ | m
    · simp; ring
    · push_cast
      ring

/-- **`G^{(m)}(0) = Heₘ(x)`**. -/
theorem iteratedDeriv_hermiteGenerating_zero (x : ℂ) (m : ℕ) :
    iteratedDeriv m (hermiteGenerating x) 0 = aeval x (hermite m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases m with _ | _ | m
    · simp [hermiteGenerating]
    · rw [iteratedDeriv_succ_hermiteGenerating]
      simp [hermiteGenerating]
    · rw [iteratedDeriv_succ_hermiteGenerating]
      dsimp only
      rw [ih (m + 1) (by omega), show m + 1 - 1 = m by omega, ih m (by omega),
        hermite_succ (m + 1), derivative_hermite_succ]
      simp only [sub_zero, map_sub, map_mul, aeval_X, map_natCast]

/-- **The generating function of the Hermite polynomials**: `∑ₙ Heₙ(x) sⁿ/n! = e^{xs − s²/2}` for
all complex `x`, `s`. -/
theorem hasSum_hermite_mul_pow_div_factorial (x s : ℂ) :
    HasSum (fun m : ℕ => aeval x (hermite m) * s ^ m / m !) (cexp (x * s - s ^ 2 / 2)) := by
  have h := Complex.hasSum_taylorSeries_of_entire
    ((contDiff_hermiteGenerating x).differentiable (by simp)) 0 s
  simp only [sub_zero, iteratedDeriv_hermiteGenerating_zero, smul_eq_mul] at h
  convert h using 1
  · funext m; ring
  · rfl

theorem ofReal_aeval_hermite (r : ℝ) (k : ℕ) :
    ((aeval r (hermite k) : ℝ) : ℂ) = aeval (r : ℂ) (hermite k) := by
  simpa using (aeval_algebraMap_apply ℂ r (hermite k)).symm

/-- **The generating function of the Hermite functions**: `∑ₖ hₖ(y) wᵏ/k! = e^{2yw − w² − y²/2}`
for real `y`, `w`, `hₖ(y) = Hₖ(y) e^{−y²/2}` with the physicists' `Hₖ`. -/
theorem hasSum_hermiteFunction_mul_pow_div_factorial (y w : ℝ) :
    HasSum (fun k : ℕ => hermiteFunction k y * w ^ k / k !)
      (Real.exp (2 * y * w - w ^ 2 - y ^ 2 / 2)) := by
  have h := (hasSum_hermite_mul_pow_div_factorial ((√2 * y : ℝ) : ℂ) ((√2 * w : ℝ) : ℂ)).mul_right
    (cexp (-((y : ℂ) ^ 2) / 2))
  rw [← Complex.hasSum_ofReal]
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; norm_num
  convert h using 1
  · funext k
    rw [hermiteFunction]
    push_cast
    rw [← Complex.ofReal_mul, ofReal_aeval_hermite]
    push_cast
    ring
  · push_cast
    rw [← Complex.exp_add]
    congr 1
    linear_combination (↑w ^ 2 / 2 - ↑y * ↑w : ℂ) * h2

end ClassicalAnalysis
