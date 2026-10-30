/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.HarmonicOscillator
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.PSeries

/-!
# Hermite expansions of Schwartz functions

On the Schwartz space `𝓢(ℝ, ℝ)` the harmonic oscillator `L f = −f″ + y² f` is a continuous linear
map, and the Hermite functions `hₖ` of `Analysis/Gaussian/HermiteFunctions.lean` diagonalize it:

* `schwartzOscillator`, `schwartzOscillator_apply` — `L` on `𝓢(ℝ, ℝ)`, from mathlib's `derivCLM` and
  `smulLeftCLM`;
* `mem_graph_harmonicOscillatorL2_schwartz` — **`H f = −f″ + y² f` on Schwartz space**: a Schwartz
  function lies in the domain of the harmonic oscillator `H` of `Analysis/Gaussian/HarmonicOscillator.lean`;
* `integral_hermiteFunction_mul_iterate_schwartzOscillator` — `∫ hₖ Lᵐ f = (2k + 1)ᵐ ∫ hₖ f`;
* `abs_integral_hermiteFunction_mul_schwartz_le` — **the Hermite coefficients of a Schwartz
  function decay rapidly**: `|∫ hₖ f| / ‖hₖ‖ ≤ ‖Lᵐ f‖ / (2k + 1)ᵐ` for every `m`;
* `summable_pow_mul_abs_integral_hermiteFunction_mul_schwartz` — `∑ₖ (2k + 1)ᵐ |∫ hₖ f| / ‖hₖ‖ < ∞`.

Classical; the converse, that rapidly decreasing coefficients give a Schwartz function, is not
formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap

namespace CliffordAnalysis

theorem hasTemperateGrowth_sq : Function.HasTemperateGrowth fun y : ℝ => y ^ 2 := by
  fun_prop

/-- **The oscillator on Schwartz space**, `f ↦ −f″ + y² f`. -/
def schwartzOscillator : 𝓢(ℝ, ℝ) →L[ℝ] 𝓢(ℝ, ℝ) :=
  -((derivCLM ℝ ℝ).comp (derivCLM ℝ ℝ)) + smulLeftCLM ℝ fun y : ℝ => y ^ 2

theorem coe_derivCLM (f : 𝓢(ℝ, ℝ)) : ⇑(derivCLM ℝ ℝ f) = deriv f := rfl

theorem memLp_deriv_schwartz (f : 𝓢(ℝ, ℝ)) : MemLp (deriv f) 2 volume := by
  rw [← coe_derivCLM]; exact (derivCLM ℝ ℝ f).memLp 2 volume

theorem memLp_deriv_deriv_schwartz (f : 𝓢(ℝ, ℝ)) : MemLp (deriv (deriv f)) 2 volume := by
  rw [← coe_derivCLM, ← coe_derivCLM]; exact (derivCLM ℝ ℝ (derivCLM ℝ ℝ f)).memLp 2 volume

theorem schwartzOscillator_apply (f : 𝓢(ℝ, ℝ)) (y : ℝ) :
    schwartzOscillator f y = -deriv (deriv f) y + y ^ 2 * f y := by
  simp [schwartzOscillator, smulLeftCLM_apply_apply hasTemperateGrowth_sq, coe_derivCLM]

theorem coe_schwartzOscillator (f : 𝓢(ℝ, ℝ)) :
    ⇑(schwartzOscillator f) = fun y => -deriv (deriv f) y + y ^ 2 * f y :=
  funext (schwartzOscillator_apply f)

theorem isWeakDeriv_schwartz (f : 𝓢(ℝ, ℝ)) : IsWeakDeriv f (deriv f) :=
  isWeakDeriv_of_hasDerivAt (f.memLp 2 volume) (memLp_deriv_schwartz f) f.hasDerivAt

/-- **`∫ hₖ (−f″ + y² f) = (2k + 1) ∫ hₖ f`** for Schwartz `f`. -/
theorem integral_hermiteFunction_mul_schwartzOscillator (f : 𝓢(ℝ, ℝ)) (k : ℕ) :
    ∫ y, hermiteFunction k y * schwartzOscillator f y =
      (2 * k + 1 : ℝ) * ∫ y, hermiteFunction k y * f y := by
  have h₂ := isWeakDeriv_schwartz (derivCLM ℝ ℝ f)
  rw [coe_derivCLM] at h₂
  simp only [schwartzOscillator_apply]
  exact integral_hermiteFunction_mul_oscillator (f.memLp 2 volume) (memLp_deriv_schwartz f)
    (memLp_deriv_deriv_schwartz f) (isWeakDeriv_schwartz f) h₂ k

/-- **`H f = −f″ + y² f` on Schwartz space**: a Schwartz function lies in the domain of the
harmonic oscillator. -/
theorem mem_graph_harmonicOscillatorL2_schwartz (f : 𝓢(ℝ, ℝ)) :
    ((f.memLp 2 volume).toLp f, ((schwartzOscillator f).memLp 2 volume).toLp (schwartzOscillator f)) ∈
      harmonicOscillatorL2.graph := by
  have h₂ := isWeakDeriv_schwartz (derivCLM ℝ ℝ f)
  rw [coe_derivCLM] at h₂
  have hg : MemLp (fun y => -deriv (deriv f) y + y ^ 2 * f y) 2 volume := by
    rw [← coe_schwartzOscillator]; exact (schwartzOscillator f).memLp 2 volume
  convert mem_graph_harmonicOscillatorL2 (f.memLp 2 volume) (memLp_deriv_schwartz f)
    (memLp_deriv_deriv_schwartz f) (isWeakDeriv_schwartz f) h₂ hg using 2
  exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall (schwartzOscillator_apply f))

theorem integral_hermiteFunction_mul_iterate_schwartzOscillator (f : 𝓢(ℝ, ℝ)) (k m : ℕ) :
    ∫ y, hermiteFunction k y * (schwartzOscillator^[m] f) y =
      (2 * k + 1 : ℝ) ^ m * ∫ y, hermiteFunction k y * f y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', integral_hermiteFunction_mul_schwartzOscillator, ih, pow_succ]
    ring

/-- **The Hermite coefficients of a Schwartz function decay rapidly**: for every `m`,
`|∫ hₖ f| / ‖hₖ‖ ≤ ‖(−d²/dy² + y²)ᵐ f‖ / (2k + 1)ᵐ`. -/
theorem abs_integral_hermiteFunction_mul_schwartz_le (f : 𝓢(ℝ, ℝ)) (m k : ℕ) :
    |∫ y, hermiteFunction k y * f y| / ‖hermiteLpR k‖ ≤
      ‖((schwartzOscillator^[m] f).memLp 2 volume).toLp (schwartzOscillator^[m] f)‖ / (2 * k + 1 : ℝ) ^ m := by
  set g := schwartzOscillator^[m] f
  have hpos : 0 < (2 * k + 1 : ℝ) ^ m := by positivity
  have hh : 0 < ‖hermiteLpR k‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := inner_hermiteLpR k k
    rw [h, inner_zero_left, ite_eq_left rfl] at this
    have : 0 < √π * 2 ^ k * k.factorial := by positivity
    linarith
  have hg : |∫ y, hermiteFunction k y * g y| ≤ ‖hermiteLpR k‖ * ‖(g.memLp 2 volume).toLp g‖ := by
    rw [← inner_hermiteLpR_toLp (g.memLp 2 volume)]
    exact abs_real_inner_le_norm _ _
  rw [integral_hermiteFunction_mul_iterate_schwartzOscillator, abs_mul, abs_of_pos hpos] at hg
  rw [div_le_div_iff₀ hh hpos]
  nlinarith

/-- **The Hermite coefficients of a Schwartz function are summable against every polynomial
weight**: `∑ₖ (2k + 1)ᵐ |∫ hₖ f| / ‖hₖ‖ < ∞`. -/
theorem summable_pow_mul_abs_integral_hermiteFunction_mul_schwartz (f : 𝓢(ℝ, ℝ)) (m : ℕ) :
    Summable fun k : ℕ =>
      (2 * k + 1 : ℝ) ^ m * (|∫ y, hermiteFunction k y * f y| / ‖hermiteLpR k‖) := by
  set C := ‖((schwartzOscillator^[m + 2] f).memLp 2 volume).toLp (schwartzOscillator^[m + 2] f)‖
  have hs : Summable fun k : ℕ => C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  have hpos : 0 < (2 * k + 1 : ℝ) ^ m := by positivity
  have hb := abs_integral_hermiteFunction_mul_schwartz_le f (m + 2) k
  have hk : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ (2 * k + 1 : ℝ) ^ 2 := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k]) 2
  calc (2 * k + 1 : ℝ) ^ m * (|∫ y, hermiteFunction k y * f y| / ‖hermiteLpR k‖)
      ≤ (2 * k + 1 : ℝ) ^ m * (C / (2 * k + 1 : ℝ) ^ (m + 2)) :=
        mul_le_mul_of_nonneg_left hb hpos.le
    _ = C * (1 / (2 * k + 1 : ℝ) ^ 2) := by
        rw [pow_add]; field_simp
    _ ≤ C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        gcongr

end CliffordAnalysis
