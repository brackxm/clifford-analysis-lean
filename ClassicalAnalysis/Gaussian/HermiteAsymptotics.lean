/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HermiteSchwartzPointwise
public import ClassicalAnalysis.HermiteTransform.HermiteTransform
public import Mathlib.Analysis.ODE.Gronwall

/-!
# The asymptotics of the Hermite polynomials for fixed argument

For the Hermite functions `hₙ(x) = Hₙ(x) e^{−x²/2}`, with `K = √(2n + 1)`:

* `hermitePhaseA`, `hermitePhaseB` — the variation-of-constants coordinates
  `A = hₙ cos Kx − (hₙ′/K) sin Kx`, `B = hₙ sin Kx + (hₙ′/K) cos Kx`, with `hₙ = A cos Kx + B sin Kx`,
  `A′ = −x² hₙ sin(Kx)/K`, `B′ = x² hₙ cos(Kx)/K` from `hₙ″ = (x² − K²) hₙ`;
* `hermitePhaseEnergy_le` — `A² + B² ≤ (A(0)² + B(0)²) e^{X²x/K}` on `[0, X]`, by Gronwall;
* `abs_hermiteFunction_sub_le` — `|hₙ(x) − A(0) cos Kx − B(0) sin Kx| ≤ 2X³ e^{X³} √(A(0)² + B(0)²)/K`
  for `0 ≤ x ≤ X`;
* `hermiteFunction_two_mul_zero` — `h_{2s}(0) = (−1)ˢ 2ˢ (2s − 1)!!`, `(2s − 1)!! = ∏_{i<s} (2i + 1)`;
* `abs_physHermite_two_mul_sub_le`, `abs_physHermite_two_mul_add_one_sub_le` — **the asymptotics**
  `H_{2s}(x) = (−1)ˢ 2ˢ (2s−1)!! e^{x²/2} [cos(√(4s+1) x) + O(s^{−1/4})]` and
  `H_{2s+1}(x) = (−1)ˢ 2^{s+1/2} (2s−1)!! √(2s+1) e^{x²/2} [sin(√(4s+3) x) + O(s^{−1/4})]`, uniformly for
  `|x| ≤ X`, as in [GR, 8.954].

Classical (Szegő, *Orthogonal polynomials*, Theorem 8.22.8, with the weaker remainder). See the reference
key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set Finset

namespace ClassicalAnalysis

/-- The derivative `hₙ′ = x hₙ − hₙ₊₁` of the Hermite function. -/
def hermiteFunctionDeriv (n : ℕ) (x : ℝ) : ℝ := x * hermiteFunction n x - hermiteFunction (n + 1) x

/-- The frequency `K = √(2n + 1)`. -/
def hermiteFreq (n : ℕ) : ℝ := √(2 * n + 1)

theorem hermiteFreq_pos (n : ℕ) : 0 < hermiteFreq n := Real.sqrt_pos.2 (by positivity)

theorem hermiteFreq_sq (n : ℕ) : hermiteFreq n ^ 2 = 2 * n + 1 := Real.sq_sqrt (by positivity)

theorem one_le_hermiteFreq (n : ℕ) : 1 ≤ hermiteFreq n := by
  rw [hermiteFreq, Real.one_le_sqrt]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith

/-- `A = hₙ cos Kx − (hₙ′/K) sin Kx`. -/
def hermitePhaseA (n : ℕ) (x : ℝ) : ℝ :=
  hermiteFunction n x * Real.cos (hermiteFreq n * x) -
    hermiteFunctionDeriv n x / hermiteFreq n * Real.sin (hermiteFreq n * x)

/-- `B = hₙ sin Kx + (hₙ′/K) cos Kx`. -/
def hermitePhaseB (n : ℕ) (x : ℝ) : ℝ :=
  hermiteFunction n x * Real.sin (hermiteFreq n * x) +
    hermiteFunctionDeriv n x / hermiteFreq n * Real.cos (hermiteFreq n * x)

/-- `A² + B²`. -/
def hermitePhaseEnergy (n : ℕ) (x : ℝ) : ℝ := hermitePhaseA n x ^ 2 + hermitePhaseB n x ^ 2

theorem hermiteFunction_eq_phase (n : ℕ) (x : ℝ) :
    hermiteFunction n x = hermitePhaseA n x * Real.cos (hermiteFreq n * x) +
      hermitePhaseB n x * Real.sin (hermiteFreq n * x) := by
  have := Real.sin_sq_add_cos_sq (hermiteFreq n * x)
  simp only [hermitePhaseA, hermitePhaseB]
  linear_combination (-hermiteFunction n x) * this

theorem hermitePhaseEnergy_eq (n : ℕ) (x : ℝ) :
    hermitePhaseEnergy n x = hermiteFunction n x ^ 2 + (hermiteFunctionDeriv n x / hermiteFreq n) ^ 2 := by
  have := Real.sin_sq_add_cos_sq (hermiteFreq n * x)
  simp only [hermitePhaseEnergy, hermitePhaseA, hermitePhaseB]
  linear_combination (hermiteFunction n x ^ 2 + (hermiteFunctionDeriv n x / hermiteFreq n) ^ 2) * this

theorem hasDerivAt_hermiteFunctionDeriv (n : ℕ) (x : ℝ) :
    HasDerivAt (hermiteFunctionDeriv n) ((x ^ 2 - hermiteFreq n ^ 2) * hermiteFunction n x) x := by
  rw [hermiteFreq_sq]
  exact hasDerivAt_deriv_hermiteFunction n x

theorem hasDerivAt_hermitePhaseA (n : ℕ) (x : ℝ) :
    HasDerivAt (hermitePhaseA n)
      (-(x ^ 2 * hermiteFunction n x * Real.sin (hermiteFreq n * x) / hermiteFreq n)) x := by
  have hK := (hermiteFreq_pos n).ne'
  have hc : HasDerivAt (fun x => Real.cos (hermiteFreq n * x))
      (-Real.sin (hermiteFreq n * x) * hermiteFreq n) x := by
    simpa using ((hasDerivAt_id x).const_mul (hermiteFreq n)).cos
  have hs : HasDerivAt (fun x => Real.sin (hermiteFreq n * x))
      (Real.cos (hermiteFreq n * x) * hermiteFreq n) x := by
    simpa using ((hasDerivAt_id x).const_mul (hermiteFreq n)).sin
  have h := ((hasDerivAt_hermiteFunction n x).mul hc).sub
    (((hasDerivAt_hermiteFunctionDeriv n x).div_const (hermiteFreq n)).mul hs)
  refine h.congr_deriv ?_
  simp only [hermiteFunctionDeriv]
  field_simp
  ring

theorem hasDerivAt_hermitePhaseB (n : ℕ) (x : ℝ) :
    HasDerivAt (hermitePhaseB n)
      (x ^ 2 * hermiteFunction n x * Real.cos (hermiteFreq n * x) / hermiteFreq n) x := by
  have hK := (hermiteFreq_pos n).ne'
  have hc : HasDerivAt (fun x => Real.cos (hermiteFreq n * x))
      (-Real.sin (hermiteFreq n * x) * hermiteFreq n) x := by
    simpa using ((hasDerivAt_id x).const_mul (hermiteFreq n)).cos
  have hs : HasDerivAt (fun x => Real.sin (hermiteFreq n * x))
      (Real.cos (hermiteFreq n * x) * hermiteFreq n) x := by
    simpa using ((hasDerivAt_id x).const_mul (hermiteFreq n)).sin
  have h := ((hasDerivAt_hermiteFunction n x).mul hs).add
    (((hasDerivAt_hermiteFunctionDeriv n x).div_const (hermiteFreq n)).mul hc)
  refine h.congr_deriv ?_
  simp only [hermiteFunctionDeriv]
  field_simp
  ring

theorem hasDerivAt_hermitePhaseEnergy (n : ℕ) (x : ℝ) :
    HasDerivAt (hermitePhaseEnergy n)
      (2 * x ^ 2 / hermiteFreq n * (hermiteFunction n x * (hermiteFunctionDeriv n x / hermiteFreq n))) x := by
  have h := ((hasDerivAt_hermitePhaseA n x).pow 2).add ((hasDerivAt_hermitePhaseB n x).pow 2)
  refine h.congr_deriv ?_
  have hK := (hermiteFreq_pos n).ne'
  have e1 : hermiteFunctionDeriv n x / hermiteFreq n =
      -hermitePhaseA n x * Real.sin (hermiteFreq n * x) + hermitePhaseB n x * Real.cos (hermiteFreq n * x) := by
    have := Real.sin_sq_add_cos_sq (hermiteFreq n * x)
    simp only [hermitePhaseA, hermitePhaseB]
    linear_combination (-(hermiteFunctionDeriv n x / hermiteFreq n)) * this
  rw [e1]
  simp only [Nat.cast_ofNat]
  field_simp
  ring

/-- `|E′| ≤ (x²/K) E`. -/
theorem abs_deriv_hermitePhaseEnergy_le (n : ℕ) (x : ℝ) :
    |2 * x ^ 2 / hermiteFreq n * (hermiteFunction n x * (hermiteFunctionDeriv n x / hermiteFreq n))| ≤
      x ^ 2 / hermiteFreq n * hermitePhaseEnergy n x := by
  have hK := hermiteFreq_pos n
  rw [hermitePhaseEnergy_eq, abs_mul, abs_of_nonneg (by positivity)]
  set u := hermiteFunction n x
  set w := hermiteFunctionDeriv n x / hermiteFreq n
  have : 2 * |u * w| ≤ u ^ 2 + w ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|u| - |w|), sq_abs u, sq_abs w]
  have hx : 0 ≤ x ^ 2 / hermiteFreq n := by positivity
  calc 2 * x ^ 2 / hermiteFreq n * |u * w| = x ^ 2 / hermiteFreq n * (2 * |u * w|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left this hx

/-- **Gronwall**: `A² + B² ≤ (A(0)² + B(0)²) e^{X²x/K}` on `[0, X]`. -/
theorem hermitePhaseEnergy_le (n : ℕ) {X x : ℝ} (hx : x ∈ Icc 0 X) :
    hermitePhaseEnergy n x ≤
      hermitePhaseEnergy n 0 * Real.exp (X ^ 2 / hermiteFreq n * x) := by
  have hK := hermiteFreq_pos n
  have hE0 : ∀ y, 0 ≤ hermitePhaseEnergy n y := fun y => by
    unfold hermitePhaseEnergy; positivity
  have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := hermitePhaseEnergy n)
    (K := X ^ 2 / hermiteFreq n) (ε := 0) (δ := hermitePhaseEnergy n 0) (a := 0) (b := X)
    (fun y _ => (hasDerivAt_hermitePhaseEnergy n y).continuousAt.continuousWithinAt)
    (fun y _ => (hasDerivAt_hermitePhaseEnergy n y).hasDerivWithinAt)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (hE0 0)])
    (fun y hy => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hE0 y), add_zero]
      refine (abs_deriv_hermitePhaseEnergy_le n y).trans ?_
      have hy2 : y ^ 2 ≤ X ^ 2 := by
        have := hy.1; have := hy.2; nlinarith
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hy2 hK.le) (hE0 y))
    x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hE0 x), gronwallBound_ε0, sub_zero] at h
  exact h

/-- **The variation-of-constants estimate**: for `0 ≤ x ≤ X`,
`|hₙ(x) − A(0) cos Kx − B(0) sin Kx| ≤ 2X³ e^{X³} √(A(0)² + B(0)²)/K`. -/
theorem abs_hermiteFunction_sub_le (n : ℕ) {X x : ℝ} (hx : x ∈ Icc 0 X) :
    |hermiteFunction n x - (hermitePhaseA n 0 * Real.cos (hermiteFreq n * x) +
        hermitePhaseB n 0 * Real.sin (hermiteFreq n * x))| ≤
      2 * X ^ 3 * Real.exp (X ^ 3) * √(hermitePhaseEnergy n 0) / hermiteFreq n := by
  have hK := hermiteFreq_pos n
  have hK1 := one_le_hermiteFreq n
  have hX : 0 ≤ X := hx.1.trans hx.2
  -- the bound on `|hₙ|` on `[0, X]`
  set M := √(hermitePhaseEnergy n 0) * Real.exp (X ^ 3)
  have hu : ∀ y ∈ Icc 0 X, |hermiteFunction n y| ≤ M := by
    intro y hy
    have hE := hermitePhaseEnergy_le n hy
    have h1 : hermiteFunction n y ^ 2 ≤ hermitePhaseEnergy n y := by
      rw [hermitePhaseEnergy_eq]; nlinarith [sq_nonneg (hermiteFunctionDeriv n y / hermiteFreq n)]
    have h2 : Real.exp (X ^ 2 / hermiteFreq n * y) ≤ Real.exp (X ^ 3) ^ 2 := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have : X ^ 2 / hermiteFreq n * y ≤ X ^ 2 * X := by
        have : X ^ 2 / hermiteFreq n ≤ X ^ 2 := div_le_self (by positivity) hK1
        exact mul_le_mul this hy.2 hy.1 (by positivity)
      push_cast; nlinarith [pow_nonneg hX 3]
    have h3 : hermiteFunction n y ^ 2 ≤ M ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by unfold hermitePhaseEnergy; positivity)]
      refine h1.trans (hE.trans ?_)
      exact mul_le_mul_of_nonneg_left h2 (by unfold hermitePhaseEnergy; positivity)
    exact abs_le_of_sq_le_sq' h3 (by positivity) |>.2 |> fun h => by
      rw [abs_le]; exact ⟨(abs_le_of_sq_le_sq' h3 (by positivity)).1, h⟩
  -- the derivative bounds
  set C := X ^ 2 * M / hermiteFreq n
  have hdA : ∀ y ∈ Ico 0 X, ‖-(y ^ 2 * hermiteFunction n y * Real.sin (hermiteFreq n * y) /
      hermiteFreq n)‖ ≤ C := by
    intro y hy
    have hy' : y ∈ Icc 0 X := Ico_subset_Icc_self hy
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos hK, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y)]
    refine div_le_div_of_nonneg_right ?_ hK.le
    have hy2 : y ^ 2 ≤ X ^ 2 := by have := hy'.1; have := hy'.2; nlinarith
    calc y ^ 2 * |hermiteFunction n y| * |Real.sin (hermiteFreq n * y)|
        ≤ X ^ 2 * M * 1 := by
          gcongr
          · exact hu y hy'
          · exact Real.abs_sin_le_one _
      _ = X ^ 2 * M := mul_one _
  have hdB : ∀ y ∈ Ico 0 X, ‖y ^ 2 * hermiteFunction n y * Real.cos (hermiteFreq n * y) /
      hermiteFreq n‖ ≤ C := by
    intro y hy
    have hy' : y ∈ Icc 0 X := Ico_subset_Icc_self hy
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hK, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y)]
    refine div_le_div_of_nonneg_right ?_ hK.le
    have hy2 : y ^ 2 ≤ X ^ 2 := by have := hy'.1; have := hy'.2; nlinarith
    calc y ^ 2 * |hermiteFunction n y| * |Real.cos (hermiteFreq n * y)|
        ≤ X ^ 2 * M * 1 := by
          gcongr
          · exact hu y hy'
          · exact Real.abs_cos_le_one _
      _ = X ^ 2 * M := mul_one _
  have hA := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun y _ => (hasDerivAt_hermitePhaseA n y).hasDerivWithinAt) hdA x hx
  have hB := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun y _ => (hasDerivAt_hermitePhaseB n y).hasDerivWithinAt) hdB x hx
  rw [Real.norm_eq_abs, sub_zero] at hA hB
  rw [hermiteFunction_eq_phase n x]
  have e : hermitePhaseA n x * Real.cos (hermiteFreq n * x) + hermitePhaseB n x * Real.sin (hermiteFreq n * x) -
      (hermitePhaseA n 0 * Real.cos (hermiteFreq n * x) + hermitePhaseB n 0 * Real.sin (hermiteFreq n * x)) =
      (hermitePhaseA n x - hermitePhaseA n 0) * Real.cos (hermiteFreq n * x) +
        (hermitePhaseB n x - hermitePhaseB n 0) * Real.sin (hermiteFreq n * x) := by ring
  rw [e]
  have hCx : C * x ≤ C * X := mul_le_mul_of_nonneg_left hx.2 (by positivity)
  calc |(hermitePhaseA n x - hermitePhaseA n 0) * Real.cos (hermiteFreq n * x) +
        (hermitePhaseB n x - hermitePhaseB n 0) * Real.sin (hermiteFreq n * x)|
      ≤ |hermitePhaseA n x - hermitePhaseA n 0| * 1 + |hermitePhaseB n x - hermitePhaseB n 0| * 1 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_sin_le_one _
    _ ≤ C * X + C * X := by linarith
    _ = 2 * X ^ 3 * Real.exp (X ^ 3) * √(hermitePhaseEnergy n 0) / hermiteFreq n := by
        simp only [C, M]; ring

/-- `(2s − 1)!! = ∏_{i<s} (2i + 1)`. -/
def oddDoubleFactorial (s : ℕ) : ℝ := ∏ i ∈ range s, (2 * (i : ℝ) + 1)

theorem oddDoubleFactorial_pos (s : ℕ) : 0 < oddDoubleFactorial s :=
  prod_pos fun i _ => by positivity

/-- `h_{2s}(0) = (−1)ˢ 2ˢ (2s − 1)!!`. -/
theorem hermiteFunction_two_mul_zero (s : ℕ) :
    hermiteFunction (2 * s) 0 = (-1) ^ s * 2 ^ s * oddDoubleFactorial s := by
  induction s with
  | zero => simp [hermiteFunction_zero, oddDoubleFactorial]
  | succ s ih =>
    rw [show 2 * (s + 1) = 2 * s + 2 by ring, hermiteFunction_add_two, ih]
    simp only [oddDoubleFactorial, prod_range_succ]
    push_cast; ring

/-- `h_{2s+1}(0) = 0`. -/
theorem hermiteFunction_two_mul_add_one_zero (s : ℕ) : hermiteFunction (2 * s + 1) 0 = 0 := by
  have h := physHermite_neg (2 * s + 1) 0
  rw [neg_zero, pow_succ, pow_mul] at h
  simp only [neg_one_sq, one_pow, one_mul] at h
  rw [← physHermite_mul_exp]
  have : physHermite (2 * s + 1) 0 = 0 := by linarith
  rw [this, zero_mul]

theorem hermitePhaseA_zero (n : ℕ) : hermitePhaseA n 0 = hermiteFunction n 0 := by
  simp [hermitePhaseA]

theorem hermitePhaseB_zero (n : ℕ) : hermitePhaseB n 0 = hermiteFunctionDeriv n 0 / hermiteFreq n := by
  simp [hermitePhaseB]

theorem one_div_sqrt_le_rpow {s : ℕ} (hs : 1 ≤ s) {a : ℝ} (ha : (s : ℝ) ≤ a) :
    1 / √a ≤ (s : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hs0 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have ha0 : 0 < a := by linarith
  rw [Real.rpow_neg (by positivity), one_div]
  refine inv_anti₀ (by positivity) ?_
  calc (s : ℝ) ^ (1 / 4 : ℝ) ≤ (s : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs0 (by norm_num)
    _ = √s := (Real.sqrt_eq_rpow _).symm
    _ ≤ √a := Real.sqrt_le_sqrt ha

/-- **The asymptotics of `H_{2s}`**: for every `X ≥ 0` there is `C` with
`|H_{2s}(x) − (−1)ˢ 2ˢ (2s−1)!! e^{x²/2} cos(√(4s+1) x)| ≤ C s^{−1/4} · 2ˢ (2s−1)!! e^{x²/2}` for `s ≥ 1`,
`|x| ≤ X`: `H_{2s}(x) = (−1)ˢ 2ˢ (2s−1)!! e^{x²/2} [cos(√(4s+1) x) + O(s^{−1/4})]`. -/
theorem abs_physHermite_two_mul_sub_le {X : ℝ} (hX : 0 ≤ X) :
    ∃ C, ∀ s : ℕ, 1 ≤ s → ∀ x : ℝ, |x| ≤ X →
      |physHermite (2 * s) x -
          (-1) ^ s * 2 ^ s * oddDoubleFactorial s * Real.exp (x ^ 2 / 2) * Real.cos (√(4 * s + 1) * x)| ≤
        C * (s : ℝ) ^ (-(1 / 4 : ℝ)) * (2 ^ s * oddDoubleFactorial s * Real.exp (x ^ 2 / 2)) := by
  refine ⟨2 * X ^ 3 * Real.exp (X ^ 3), fun s hs x hx => ?_⟩
  set n := 2 * s
  have hK : hermiteFreq n = √(4 * s + 1) := by
    rw [hermiteFreq]; congr 1; simp only [n]; push_cast; ring
  have hB0 : hermitePhaseB n 0 = 0 := by
    rw [hermitePhaseB_zero, hermiteFunctionDeriv, zero_mul, zero_sub, hermiteFunction_two_mul_add_one_zero,
      neg_zero, zero_div]
  have hA0 : hermitePhaseA n 0 = (-1) ^ s * 2 ^ s * oddDoubleFactorial s := by
    rw [hermitePhaseA_zero, hermiteFunction_two_mul_zero]
  have hE0 : √(hermitePhaseEnergy n 0) = 2 ^ s * oddDoubleFactorial s := by
    rw [hermitePhaseEnergy, hA0, hB0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_mul,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_two,
      abs_of_pos (oddDoubleFactorial_pos s)]
  have hpos : 0 < 2 ^ s * oddDoubleFactorial s := by
    have := oddDoubleFactorial_pos s; positivity
  have hexp : physHermite n x = hermiteFunction n x * Real.exp (x ^ 2 / 2) := by
    rw [← physHermite_mul_exp, mul_assoc, ← Real.exp_add]; ring_nf; simp
  -- the estimate at `|x|`
  have key : |hermiteFunction n |x| - (-1) ^ s * 2 ^ s * oddDoubleFactorial s * Real.cos (√(4 * s + 1) * |x|)| ≤
      2 * X ^ 3 * Real.exp (X ^ 3) * (2 ^ s * oddDoubleFactorial s) / √(4 * s + 1) := by
    have h := abs_hermiteFunction_sub_le n (X := X) (x := |x|) ⟨abs_nonneg x, hx⟩
    rwa [hB0, zero_mul, add_zero, hA0, hE0, hK] at h
  have heven : hermiteFunction n |x| = hermiteFunction n x := by
    rcases abs_choice x with h | h
    · rw [h]
    · rw [h, ← physHermite_mul_exp, ← physHermite_mul_exp, physHermite_neg, neg_sq]
      simp only [n, pow_mul, neg_one_sq, one_pow, one_mul]
  have hcos : Real.cos (√(4 * s + 1) * |x|) = Real.cos (√(4 * s + 1) * x) := by
    rcases abs_choice x with h | h <;> rw [h]; rw [mul_neg, Real.cos_neg]
  rw [heven, hcos] at key
  rw [hexp]
  have e : hermiteFunction n x * Real.exp (x ^ 2 / 2) -
      (-1) ^ s * 2 ^ s * oddDoubleFactorial s * Real.exp (x ^ 2 / 2) * Real.cos (√(4 * s + 1) * x) =
      (hermiteFunction n x - (-1) ^ s * 2 ^ s * oddDoubleFactorial s * Real.cos (√(4 * s + 1) * x)) *
        Real.exp (x ^ 2 / 2) := by ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hr := one_div_sqrt_le_rpow hs (a := 4 * s + 1) (by linarith)
  have hC : 0 ≤ 2 * X ^ 3 * Real.exp (X ^ 3) := by positivity
  calc |hermiteFunction n x - (-1) ^ s * 2 ^ s * oddDoubleFactorial s * Real.cos (√(4 * s + 1) * x)| *
        Real.exp (x ^ 2 / 2)
      ≤ 2 * X ^ 3 * Real.exp (X ^ 3) * (2 ^ s * oddDoubleFactorial s) / √(4 * s + 1) *
        Real.exp (x ^ 2 / 2) := mul_le_mul_of_nonneg_right key (Real.exp_pos _).le
    _ = 2 * X ^ 3 * Real.exp (X ^ 3) * (1 / √(4 * s + 1)) *
        (2 ^ s * oddDoubleFactorial s * Real.exp (x ^ 2 / 2)) := by ring
    _ ≤ 2 * X ^ 3 * Real.exp (X ^ 3) * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
        (2 ^ s * oddDoubleFactorial s * Real.exp (x ^ 2 / 2)) := by
      gcongr

/-- **The asymptotics of `H_{2s+1}`**: for every `X ≥ 0` there is `C` with
`|H_{2s+1}(x) − (−1)ˢ 2^{s+1/2} (2s−1)!! √(2s+1) e^{x²/2} sin(√(4s+3) x)| ≤
C s^{−1/4} · 2^{s+1/2} (2s−1)!! √(2s+1) e^{x²/2}` for `s ≥ 1`, `|x| ≤ X`. -/
theorem abs_physHermite_two_mul_add_one_sub_le {X : ℝ} (hX : 0 ≤ X) :
    ∃ C, ∀ s : ℕ, 1 ≤ s → ∀ x : ℝ, |x| ≤ X →
      |physHermite (2 * s + 1) x -
          (-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1) * Real.exp (x ^ 2 / 2) *
            Real.sin (√(4 * s + 3) * x)| ≤
        C * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
          ((2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1) * Real.exp (x ^ 2 / 2)) := by
  refine ⟨2 * X ^ 3 * Real.exp (X ^ 3) + 1, fun s hs x hx => ?_⟩
  set n := 2 * s + 1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hK : hermiteFreq n = √(4 * s + 3) := by
    rw [hermiteFreq]; congr 1; simp only [n]; push_cast; ring
  have hKpos : 0 < √(4 * s + 3) := Real.sqrt_pos.2 (by positivity)
  set d := (-1) ^ s * (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1)
  set D := (2 ^ s * √2) * oddDoubleFactorial s * √(2 * s + 1)
  have hdD : |d| = D := by
    simp only [d, D, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two,
      abs_of_pos (oddDoubleFactorial_pos s), abs_of_nonneg (Real.sqrt_nonneg _)]
  have hDpos : 0 < D := by
    have := oddDoubleFactorial_pos s
    have : 0 < √(2 * (s : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have : 0 < √(2 : ℝ) := by positivity
    positivity
  have hA0 : hermitePhaseA n 0 = 0 := by
    rw [hermitePhaseA_zero, hermiteFunction_two_mul_add_one_zero]
  -- `B(0) = ρ d`, `ρ = √((4s + 2)/(4s + 3))`
  set ρ := √(4 * s + 2) / √(4 * s + 3)
  have hB0 : hermitePhaseB n 0 = ρ * d := by
    rw [hermitePhaseB_zero, hermiteFunctionDeriv, zero_mul, zero_sub, show n + 1 = 2 * s + 2 by ring,
      hK, hermiteFunction_add_two, hermiteFunction_two_mul_zero, hermiteFunction_two_mul_add_one_zero]
    simp only [d, ρ]
    have h1 : √(4 * (s : ℝ) + 2) = √2 * √(2 * s + 1) := by
      rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
    have h2 : √(2 * (s : ℝ) + 1) ^ 2 = 2 * s + 1 := Real.sq_sqrt (by positivity)
    have h3 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [h1]
    field_simp
    push_cast
    rw [h2, h3]
    ring
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [div_le_one hKpos]; exact Real.sqrt_le_sqrt (by linarith)
  have hρ : 1 - ρ ≤ 1 / (4 * s + 3) := by
    have hρsq : ρ ^ 2 = (4 * s + 2) / (4 * s + 3) := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have : 1 - ρ ≤ 1 - ρ ^ 2 := by nlinarith
    calc 1 - ρ ≤ 1 - ρ ^ 2 := this
      _ = 1 / (4 * s + 3) := by rw [hρsq]; field_simp; ring
  have hE0 : √(hermitePhaseEnergy n 0) = ρ * D := by
    rw [hermitePhaseEnergy, hA0, hB0, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs, abs_mul,
      abs_of_nonneg hρ0, hdD]
  have hexp : physHermite n x = hermiteFunction n x * Real.exp (x ^ 2 / 2) := by
    rw [← physHermite_mul_exp, mul_assoc, ← Real.exp_add]; ring_nf; simp
  have key : |hermiteFunction n |x| - ρ * d * Real.sin (√(4 * s + 3) * |x|)| ≤
      2 * X ^ 3 * Real.exp (X ^ 3) * (ρ * D) / √(4 * s + 3) := by
    have h := abs_hermiteFunction_sub_le n (X := X) (x := |x|) ⟨abs_nonneg x, hx⟩
    rwa [hA0, zero_mul, zero_add, hB0, hE0, hK] at h
  have hodd : hermiteFunction n x - ρ * d * Real.sin (√(4 * s + 3) * x) =
      (if 0 ≤ x then 1 else -1) * (hermiteFunction n |x| - ρ * d * Real.sin (√(4 * s + 3) * |x|)) := by
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h), ← physHermite_mul_exp, ← physHermite_mul_exp, physHermite_neg,
        neg_sq, mul_neg, Real.sin_neg]
      simp only [n, pow_succ, pow_mul]
      ring
  have key' : |hermiteFunction n x - ρ * d * Real.sin (√(4 * s + 3) * x)| ≤
      2 * X ^ 3 * Real.exp (X ^ 3) * (ρ * D) / √(4 * s + 3) := by
    rw [hodd, abs_mul]
    split_ifs <;> simpa using key
  -- `|hₙ − d sin| ≤ |hₙ − ρ d sin| + (1 − ρ) D`
  have hsplit : |hermiteFunction n x - d * Real.sin (√(4 * s + 3) * x)| ≤
      2 * X ^ 3 * Real.exp (X ^ 3) * D / √(4 * s + 3) + D / (4 * s + 3) := by
    have e : hermiteFunction n x - d * Real.sin (√(4 * s + 3) * x) =
        (hermiteFunction n x - ρ * d * Real.sin (√(4 * s + 3) * x)) +
          (ρ - 1) * d * Real.sin (√(4 * s + 3) * x) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine key'.trans ?_
      gcongr
      calc ρ * D ≤ 1 * D := mul_le_mul_of_nonneg_right hρ1 hDpos.le
        _ = D := one_mul D
    · rw [abs_mul, abs_mul, hdD]
      calc |ρ - 1| * D * |Real.sin (√(4 * s + 3) * x)| ≤ (1 / (4 * s + 3)) * D * 1 := by
            gcongr
            · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hρ
            · exact Real.abs_sin_le_one _
        _ = D / (4 * s + 3) := by ring
  rw [hexp]
  have e : hermiteFunction n x * Real.exp (x ^ 2 / 2) - d * Real.exp (x ^ 2 / 2) * Real.sin (√(4 * s + 3) * x) =
      (hermiteFunction n x - d * Real.sin (√(4 * s + 3) * x)) * Real.exp (x ^ 2 / 2) := by ring
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hr1 := one_div_sqrt_le_rpow hs (a := 4 * s + 3) (by linarith)
  have hr2 : 1 / (4 * (s : ℝ) + 3) ≤ (s : ℝ) ^ (-(1 / 4 : ℝ)) := by
    refine le_trans ?_ hr1
    rw [one_div_le_one_div (by positivity) hKpos]
    have h43 : 1 ≤ 4 * (s : ℝ) + 3 := by linarith
    calc √(4 * (s : ℝ) + 3) ≤ 4 * s + 3 := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
      _ = 4 * s + 3 := rfl
  have hC : 0 ≤ 2 * X ^ 3 * Real.exp (X ^ 3) := by positivity
  calc |hermiteFunction n x - d * Real.sin (√(4 * s + 3) * x)| * Real.exp (x ^ 2 / 2)
      ≤ (2 * X ^ 3 * Real.exp (X ^ 3) * D / √(4 * s + 3) + D / (4 * s + 3)) * Real.exp (x ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right hsplit (Real.exp_pos _).le
    _ = (2 * X ^ 3 * Real.exp (X ^ 3) * (1 / √(4 * s + 3)) + 1 / (4 * s + 3)) *
          (D * Real.exp (x ^ 2 / 2)) := by ring
    _ ≤ (2 * X ^ 3 * Real.exp (X ^ 3) * (s : ℝ) ^ (-(1 / 4 : ℝ)) + (s : ℝ) ^ (-(1 / 4 : ℝ))) *
          (D * Real.exp (x ^ 2 / 2)) := by
        gcongr
    _ = (2 * X ^ 3 * Real.exp (X ^ 3) + 1) * (s : ℝ) ^ (-(1 / 4 : ℝ)) *
          (D * Real.exp (x ^ 2 / 2)) := by ring

end ClassicalAnalysis
