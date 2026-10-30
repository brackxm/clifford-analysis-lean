/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.HermiteSchwartzCharacterization
public import CliffordAnalysis.Analysis.Gaussian.OscillatorBargmann
public import CliffordAnalysis.Analysis.Gaussian.OscillatorCompact


/-!
# The oscillator functional calculus preserves the Schwartz space

Through the Hermite characterization of `𝓢(ℝ)` (`Analysis/Gaussian/HermiteSchwartzCharacterization.lean`),
a multiplier of polynomial growth on the eigenvalues maps Schwartz functions to Schwartz
functions:

* `RapidlyDecreasing.mul_of_le` — a rapidly decreasing sequence times a polynomially bounded one is
  rapidly decreasing;
* `toLp_eq_of_inner_hermiteLpR` — `L²` classes with the same Hermite coefficients are equal;
* `exists_oscillatorSemigroup_schwartz` — **`e^{−tH}` maps `𝓢(ℝ)` into `𝓢(ℝ)`**, `t ≥ 0`, multiplying
  the coefficients by `e^{−(2k+1)t}`;
* `exists_oscillatorResolvent_schwartz` — **`(H − λ)⁻¹` maps `𝓢(ℝ)` into `𝓢(ℝ)`**, `λ < 1`,
  multiplying them by `1/(2k + 1 − λ)`.
* `exists_schwartz_iff` — **the Schwartz functions are the smooth vectors of `H`**: an `L²` class is
  a Schwartz class iff `∑ₖ (k + 1)ᵐ ⟪φₖ, F⟫² < ∞` for every `m`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap Filter Topology

namespace CliffordAnalysis

/-- A rapidly decreasing sequence times a polynomially bounded one is rapidly decreasing. -/
theorem RapidlyDecreasing.mul_of_le {c : ℕ → ℝ} (hc : RapidlyDecreasing c) {a : ℕ → ℝ} {A : ℝ}
    {r : ℕ} (ha : ∀ k, |a k| ≤ A * ((k : ℝ) + 1) ^ r) : RapidlyDecreasing fun k => a k * c k := by
  intro m
  obtain ⟨C, hC⟩ := hc (m + r)
  refine ⟨A * C, fun k => ?_⟩
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (ha 0); simpa using this
  have h1 := hC k
  have hk : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ m := by positivity
  rw [abs_mul, pow_add] at *
  calc |a k| * |c k| * ((k : ℝ) + 1) ^ m ≤ A * ((k : ℝ) + 1) ^ r * |c k| * ((k : ℝ) + 1) ^ m := by
        gcongr; exact ha k
    _ = A * (|c k| * (((k : ℝ) + 1) ^ m * ((k : ℝ) + 1) ^ r)) := by ring
    _ ≤ A * C := mul_le_mul_of_nonneg_left h1 hA

theorem integral_hermiteFunction_mul_eq (f : 𝓢(ℝ, ℝ)) (k : ℕ) :
    ∫ x, hermiteFunction k x * f x = √(hermiteNormSq k) * schwartzHermiteCoeff f k := by
  rw [schwartzHermiteCoeff_eq, mul_div_cancel₀ _ (Real.sqrt_pos.2 (hermiteNormSq_pos k)).ne']

/-- Two Schwartz functions with the same Hermite coefficients after the functional calculus. -/
theorem toLp_eq_of_inner_hermiteLpR {F G : Lp ℝ 2 (volume : Measure ℝ)}
    (h : ∀ k, inner ℝ (hermiteLpR k) F = inner ℝ (hermiteLpR k) G) : F = G := by
  rw [← sub_eq_zero]
  exact eq_zero_of_inner_hermiteLpR fun k => by rw [inner_sub_right, h, sub_self]

/-- **`e^{−tH}` preserves the Schwartz space**: for `f ∈ 𝓢(ℝ)` and `t ≥ 0`, `e^{−tH} f` is (the class
of) a Schwartz function, with Hermite coefficients `e^{−(2k+1)t} (∫ φₖ f)`. -/
theorem exists_oscillatorSemigroup_schwartz {t : ℝ} (ht : 0 ≤ t) (f : 𝓢(ℝ, ℝ)) :
    ∃ g : 𝓢(ℝ, ℝ), oscillatorSemigroup t ((f.memLp 2 volume).toLp f) = (g.memLp 2 volume).toLp g ∧
      ∀ k, schwartzHermiteCoeff g k = rexp (-((2 * k + 1) * t)) * schwartzHermiteCoeff f k := by
  have ha : ∀ k : ℕ, |rexp (-((2 * k + 1) * t))| ≤ 1 * ((k : ℝ) + 1) ^ 0 := fun k => by
    rw [abs_of_pos (Real.exp_pos _), pow_zero, mul_one, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hc := (rapidlyDecreasing_schwartzHermiteCoeff f).mul_of_le ha
  refine ⟨hc.toSchwartz, ?_, fun k => hc.integral_normHermite_mul_toSchwartz k⟩
  refine toLp_eq_of_inner_hermiteLpR fun k => ?_
  rw [inner_hermiteLpR_oscillatorSemigroup ht, inner_hermiteLpR_toLp, inner_hermiteLpR_toLp,
    integral_hermiteFunction_mul_eq, integral_hermiteFunction_mul_eq]
  rw [show schwartzHermiteCoeff hc.toSchwartz k = _ from hc.integral_normHermite_mul_toSchwartz k]
  ring

theorem inner_hermiteLpR_oscillatorResolvent {lam : ℝ} (hl : lam < 1) (F : Lp ℝ 2 (volume : Measure ℝ))
    (k : ℕ) :
    inner ℝ (hermiteLpR k) (oscillatorResolvent lam F) =
      (2 * k + 1 - lam)⁻¹ * inner ℝ (hermiteLpR k) F := by
  rw [oscillatorResolvent, ← inner_diagonalCalc_left hermiteLine_isHilbertSum _
    (abs_oscillatorResolventMultiplier_le hl), ← oscillatorResolvent, oscillatorResolvent_hermiteLpR hl,
    real_inner_smul_left]

/-- **`(H − λ)⁻¹` preserves the Schwartz space**, `λ < 1`, with Hermite coefficients
`(∫ φₖ f)/(2k + 1 − λ)`. -/
theorem exists_oscillatorResolvent_schwartz {lam : ℝ} (hl : lam < 1) (f : 𝓢(ℝ, ℝ)) :
    ∃ g : 𝓢(ℝ, ℝ), oscillatorResolvent lam ((f.memLp 2 volume).toLp f) = (g.memLp 2 volume).toLp g ∧
      ∀ k, schwartzHermiteCoeff g k = (2 * k + 1 - lam)⁻¹ * schwartzHermiteCoeff f k := by
  have ha : ∀ k : ℕ, |(2 * (k : ℝ) + 1 - lam)⁻¹| ≤ (1 - lam)⁻¹ * ((k : ℝ) + 1) ^ 0 := fun k => by
    have h1 : 0 < 1 - lam := by linarith
    have h2 : 1 - lam ≤ 2 * (k : ℝ) + 1 - lam := by linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [pow_zero, mul_one, abs_of_pos (inv_pos.2 (h1.trans_le h2))]
    exact inv_anti₀ h1 h2
  have hc := (rapidlyDecreasing_schwartzHermiteCoeff f).mul_of_le ha
  refine ⟨hc.toSchwartz, ?_, fun k => hc.integral_normHermite_mul_toSchwartz k⟩
  refine toLp_eq_of_inner_hermiteLpR fun k => ?_
  rw [inner_hermiteLpR_oscillatorResolvent hl, inner_hermiteLpR_toLp, inner_hermiteLpR_toLp,
    integral_hermiteFunction_mul_eq, integral_hermiteFunction_mul_eq]
  rw [show schwartzHermiteCoeff hc.toSchwartz k = _ from hc.integral_normHermite_mul_toSchwartz k]
  ring

/-! ## The smooth vectors of `H` -/

/-- The normalized Hermite coefficient `⟪φₖ, F⟫` of an `L²` class. -/
def hermiteCoeffLp (F : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) : ℝ :=
  inner ℝ (hermiteLpR k) F / √(hermiteNormSq k)

theorem hermiteCoeffLp_toLp (f : 𝓢(ℝ, ℝ)) (k : ℕ) :
    hermiteCoeffLp ((f.memLp 2 volume).toLp f) k = schwartzHermiteCoeff f k := by
  rw [hermiteCoeffLp, inner_hermiteLpR_toLp, schwartzHermiteCoeff_eq]

/-- **The Schwartz functions are the smooth vectors of `H`**: an `L²` class `F` is the class of a
Schwartz function iff `∑ₖ (k + 1)ᵐ ⟪φₖ, F⟫² < ∞` for every `m`, i.e. `F` lies in the domain of every
power of `H`. -/
theorem exists_schwartz_iff (F : Lp ℝ 2 (volume : Measure ℝ)) :
    (∃ g : 𝓢(ℝ, ℝ), (g.memLp 2 volume).toLp g = F) ↔
      ∀ m : ℕ, Summable fun k : ℕ => ((k : ℝ) + 1) ^ m * hermiteCoeffLp F k ^ 2 := by
  constructor
  · rintro ⟨g, rfl⟩ m
    have hc := rapidlyDecreasing_schwartzHermiteCoeff g
    obtain ⟨C, hC⟩ := hc (m + 2)
    have hs : Summable fun k : ℕ => C ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
      ((summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 one_lt_two)).mul_left _
    refine hs.of_nonneg_of_le (fun k => by positivity) fun k => ?_
    rw [hermiteCoeffLp_toLp]
    have h1 := hC k
    have hk : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
    have h0 : 0 ≤ |schwartzHermiteCoeff g k| * ((k : ℝ) + 1) ^ (m + 2) := by positivity
    have h2 : (|schwartzHermiteCoeff g k| * ((k : ℝ) + 1) ^ (m + 2)) ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ h0 h1 2
    push_cast
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    calc ((k : ℝ) + 1) ^ m * schwartzHermiteCoeff g k ^ 2 * ((k : ℝ) + 1) ^ 2
        ≤ (|schwartzHermiteCoeff g k| * ((k : ℝ) + 1) ^ (m + 2)) ^ 2 := by
          rw [mul_pow, ← sq_abs (schwartzHermiteCoeff g k), ← pow_mul]
          have : ((k : ℝ) + 1) ^ m * ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ ((m + 2) * 2) := by
            rw [← pow_add]; exact pow_le_pow_right₀ (by linarith) (by omega)
          nlinarith [sq_nonneg |schwartzHermiteCoeff g k|]
      _ ≤ C ^ 2 := h2
  · intro h
    have hc : RapidlyDecreasing (hermiteCoeffLp F) := fun m => by
      have h2 := (h (2 * m)).tendsto_atTop_zero
      obtain ⟨B, hB⟩ := (h2.bddAbove_range)
      refine ⟨√(max B 0), fun k => ?_⟩
      have hk : ((k : ℝ) + 1) ^ (2 * m) * hermiteCoeffLp F k ^ 2 ≤ max B 0 :=
        (hB ⟨k, rfl⟩).trans (le_max_left _ _)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ |hermiteCoeffLp F k| * ((k : ℝ) + 1) ^ m)]
      refine Real.sqrt_le_sqrt ?_
      calc (|hermiteCoeffLp F k| * ((k : ℝ) + 1) ^ m) ^ 2
          = ((k : ℝ) + 1) ^ (2 * m) * hermiteCoeffLp F k ^ 2 := by
            rw [mul_pow, sq_abs, ← pow_mul, mul_comm m 2]; ring
        _ ≤ max B 0 := hk
    refine ⟨hc.toSchwartz, toLp_eq_of_inner_hermiteLpR fun k => ?_⟩
    have hs := Real.sqrt_pos.2 (hermiteNormSq_pos k)
    rw [inner_hermiteLpR_toLp, integral_hermiteFunction_mul_eq,
      show schwartzHermiteCoeff hc.toSchwartz k = _ from hc.integral_normHermite_mul_toSchwartz k,
      hermiteCoeffLp]
    field_simp

end CliffordAnalysis
