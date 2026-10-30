/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.HermiteSchwartz
public import Mathlib.Analysis.Normed.Group.FunctionSeries


/-!
# The pointwise Hermite expansion of Schwartz functions

The Hermite series of a Schwartz function, which converges to it in `L²(ℝ)`, converges to it at
every point, absolutely:

* `sq_le_integral_sq_add_integral_deriv_sq` — **a one-dimensional Sobolev inequality**
  `g(x)² ≤ ∫ g² + ∫ g′²` for differentiable `g` with `g`, `g′ ∈ L²(ℝ)`, through `g² → 0` at `−∞`
  and `g(x)² = ∫_{−∞}^x 2 g g′`;
* `mul_hermiteFunction_sub`, `integral_deriv_hermiteFunction_sq` — `hₖ′ = k hₖ₋₁ − hₖ₊₁/2` and
  `∫ hₖ′² = (2k + 1)/2 · √π 2ᵏ k!`, by orthogonality;
* `mul_hermiteFunction`, `integral_sq_mul_hermiteFunction_sq`, `integral_sq_mul_hermiteFunction_sq_eq` —
  **the virial theorem** `∫ y² hₖ² = (2k + 1)/2 · √π 2ᵏ k! = ∫ hₖ′²`, from `y hₖ = k hₖ₋₁ + hₖ₊₁/2`,
  and the uncertainty products `4 ∫ hₖ′² ∫ y² hₖ² = (2k + 1)² (∫ hₖ²)²`
  (`four_mul_integral_deriv_sq_mul_integral_sq_mul`);
* `sq_hermiteFunction_le` — **`hₖ(x)² ≤ (k + 2) √π 2ᵏ k!`** for every `x`: the normalized Hermite
  functions grow at most like `√(k + 2)`;
* `hasSum_hermiteFunction_of_continuous` — **a continuous `g ∈ L²(ℝ)` equals its Hermite series
  everywhere** when `∑ₖ |∫ hₖ g|/‖hₖ‖ · √(k + 2) < ∞`: the series converges absolutely and
  uniformly to a continuous function, which agrees with `g` almost everywhere because the `L²`
  partial sums converge almost everywhere along a subsequence;
* `hasSum_hermiteFunction_schwartz` — **`f(x) = ∑ₖ (∫ hₖ f)/(√π 2ᵏ k!) · hₖ(x)` for every `x`**,
  `f ∈ 𝓢(ℝ)`: the coefficients decay faster than any power
  (`abs_integral_hermiteFunction_mul_schwartz_le`).
* `hasDerivAt_deriv_hermiteFunction`, `hermiteSonine`, `hasDerivAt_hermiteSonine`,
  `monotoneOn_hermiteSonine`, `antitoneOn_hermiteSonine`, `sq_hermiteFunction_le_of_deriv_eq_zero` —
  **Sonine's theorem**: `F = hₖ² + hₖ′²/(2k + 1 − y²)` has `F′ = 2y hₖ′²/(2k + 1 − y²)²`, so it
  increases away from `0` on `|y| < √(2k + 1)`, and the successive maxima of `|hₖ|` there increase
  with `|y|`;
* `hasDerivAt_hermiteSonineDual`, `antitoneOn_hermiteSonineDual`, `sub_sq_mul_hermiteFunction_sq_le` —
  the companion `G = hₖ′² + (2k + 1 − y²) hₖ²` has `G′ = −2y hₖ²`, so it decreases on `[0, ∞)` and
  `(2k + 1 − y²) hₖ(y)² ≤ hₖ′(0)² + (2k + 1) hₖ(0)²` for `y ≥ 0`.

Classical. The sharper bound `|hₖ(x)|/‖hₖ‖ ≤ π^{−1/4}` (Cramér) is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology Set SchwartzMap

namespace CliffordAnalysis

/-- **A one-dimensional Sobolev inequality**: for `g` differentiable with `g`, `g′ ∈ L²(ℝ)`,
`g(x)² ≤ ∫ g² + ∫ g′²` for every `x`. -/
theorem sq_le_integral_sq_add_integral_deriv_sq {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume) (x : ℝ) :
    g x ^ 2 ≤ (∫ y, g y ^ 2) + ∫ y, g' y ^ 2 := by
  have hi : Integrable (fun y => 2 * (g y * g' y)) := (hg.integrable_mul hg').const_mul 2
  have hsq : Integrable (fun y => g y ^ 2) :=
    (hg.integrable_mul hg).congr (ae_of_all _ fun y => by simp [sq])
  have hsq' : Integrable (fun y => g' y ^ 2) :=
    (hg'.integrable_mul hg').congr (ae_of_all _ fun y => by simp [sq])
  have hder : ∀ y, HasDerivAt (fun y => g y ^ 2) (2 * (g y * g' y)) y := fun y => by
    have := (hd y).pow 2
    convert this using 1
    simp; ring
  have hlim : Tendsto (fun y => g y ^ 2) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x) (fun y _ => hder y) hi.integrableOn
      hsq.integrableOn
  have hftc := integral_Iic_of_hasDerivAt_of_tendsto (f := fun y => g y ^ 2) (a := x)
    ((hder x).continuousAt.continuousWithinAt) (fun y _ => hder y) hi.integrableOn hlim
  rw [sub_zero] at hftc
  rw [← hftc, ← integral_add hsq hsq']
  calc ∫ y in Iic x, 2 * (g y * g' y) ≤ ∫ y in Iic x, (g y ^ 2 + g' y ^ 2) :=
        setIntegral_mono_on hi.integrableOn (hsq.add hsq').integrableOn measurableSet_Iic
          fun y _ => by nlinarith [sq_nonneg (g y - g' y)]
    _ ≤ ∫ y, (g y ^ 2 + g' y ^ 2) :=
        setIntegral_le_integral (hsq.add hsq') (ae_of_all _ fun y => by positivity)

/-- `y hₖ − hₖ₊₁ = k hₖ₋₁ − hₖ₊₁/2`: the derivative of `hₖ` in the Hermite functions. -/
theorem mul_hermiteFunction_sub (k : ℕ) (y : ℝ) :
    y * hermiteFunction k y - hermiteFunction (k + 1) y =
      k * hermiteFunction (k - 1) y - hermiteFunction (k + 1) y / 2 := by
  rcases k with _ | m
  · have h1 : hermiteFunction 1 y = 2 * y * hermiteFunction 0 y := by
      have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      simp [hermiteFunction]
      linear_combination y * h2
    rw [zero_add, h1]
    simp
    ring
  · have h := hermiteFunction_add_two m y
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination (-1 / 2 : ℝ) * h

theorem integrable_hermiteFunction_mul_hermiteFunction (j k : ℕ) :
    Integrable (fun y => hermiteFunction j y * hermiteFunction k y) :=
  (memLp_hermiteFunction j).integrable_mul (memLp_hermiteFunction k)

/-- **`∫ hₖ′² = (2k + 1)/2 · √π 2ᵏ k!`**. -/
theorem integral_deriv_hermiteFunction_sq (k : ℕ) :
    ∫ y, (y * hermiteFunction k y - hermiteFunction (k + 1) y) ^ 2 =
      (2 * k + 1) / 2 * (√π * 2 ^ k * k.factorial) := by
  simp_rw [mul_hermiteFunction_sub]
  rcases k with _ | m
  · simp only [CharP.cast_eq_zero, zero_mul, zero_sub, zero_add]
    have h := integral_hermiteFunction_mul 1 1
    rw [ite_eq_left rfl] at h
    have e : ∀ y, (-(hermiteFunction 1 y / 2)) ^ 2 = (1 / 4) * (hermiteFunction 1 y * hermiteFunction 1 y) :=
      fun y => by ring
    simp_rw [e]
    rw [integral_const_mul, h]
    simp
    ring
  · simp only [Nat.add_sub_cancel]
    have e : ∀ y, ((↑(m + 1) : ℝ) * hermiteFunction m y - hermiteFunction (m + 1 + 1) y / 2) ^ 2 =
        ((m + 1 : ℝ) ^ 2 * (hermiteFunction m y * hermiteFunction m y) -
          (m + 1 : ℝ) * (hermiteFunction m y * hermiteFunction (m + 2) y)) +
          (1 / 4) * (hermiteFunction (m + 2) y * hermiteFunction (m + 2) y) := fun y => by
      push_cast; ring
    simp_rw [e]
    have i1 : Integrable fun y => (m + 1 : ℝ) ^ 2 * (hermiteFunction m y * hermiteFunction m y) :=
      (integrable_hermiteFunction_mul_hermiteFunction m m).const_mul _
    have i2 : Integrable fun y => (m + 1 : ℝ) * (hermiteFunction m y * hermiteFunction (m + 2) y) :=
      (integrable_hermiteFunction_mul_hermiteFunction m (m + 2)).const_mul _
    have i3 : Integrable fun y => (1 / 4 : ℝ) *
        (hermiteFunction (m + 2) y * hermiteFunction (m + 2) y) :=
      (integrable_hermiteFunction_mul_hermiteFunction (m + 2) (m + 2)).const_mul _
    have i12 : Integrable fun y => (m + 1 : ℝ) ^ 2 * (hermiteFunction m y * hermiteFunction m y) -
        (m + 1 : ℝ) * (hermiteFunction m y * hermiteFunction (m + 2) y) := i1.sub i2
    rw [integral_add i12 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_hermiteFunction_mul, integral_hermiteFunction_mul,
      integral_hermiteFunction_mul, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (by omega : m ≠ m + 2)]
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    ring

/-- `y hₖ = k hₖ₋₁ + hₖ₊₁/2`. -/
theorem mul_hermiteFunction (k : ℕ) (y : ℝ) :
    y * hermiteFunction k y = k * hermiteFunction (k - 1) y + hermiteFunction (k + 1) y / 2 := by
  linear_combination mul_hermiteFunction_sub k y

/-- **The virial theorem for the harmonic oscillator**: `∫ y² hₖ² = (2k + 1)/2 · √π 2ᵏ k! = ∫ hₖ′²`,
the potential and the kinetic energy of the `k`-th eigenfunction being equal. -/
theorem integral_sq_mul_hermiteFunction_sq (k : ℕ) :
    ∫ y, (y * hermiteFunction k y) ^ 2 = (2 * k + 1) / 2 * (√π * 2 ^ k * k.factorial) := by
  simp_rw [mul_hermiteFunction]
  rcases k with _ | m
  · simp only [CharP.cast_eq_zero, zero_mul, zero_add]
    have h := integral_hermiteFunction_mul 1 1
    rw [ite_eq_left rfl] at h
    have e : ∀ y, (hermiteFunction 1 y / 2) ^ 2 = (1 / 4) * (hermiteFunction 1 y * hermiteFunction 1 y) :=
      fun y => by ring
    simp_rw [e]
    rw [integral_const_mul, h]
    simp
    ring
  · simp only [Nat.add_sub_cancel]
    have e : ∀ y, ((↑(m + 1) : ℝ) * hermiteFunction m y + hermiteFunction (m + 1 + 1) y / 2) ^ 2 =
        ((m + 1 : ℝ) ^ 2 * (hermiteFunction m y * hermiteFunction m y) +
          (m + 1 : ℝ) * (hermiteFunction m y * hermiteFunction (m + 2) y)) +
          (1 / 4) * (hermiteFunction (m + 2) y * hermiteFunction (m + 2) y) := fun y => by
      push_cast; ring
    simp_rw [e]
    have i1 : Integrable fun y => (m + 1 : ℝ) ^ 2 * (hermiteFunction m y * hermiteFunction m y) :=
      (integrable_hermiteFunction_mul_hermiteFunction m m).const_mul _
    have i2 : Integrable fun y => (m + 1 : ℝ) * (hermiteFunction m y * hermiteFunction (m + 2) y) :=
      (integrable_hermiteFunction_mul_hermiteFunction m (m + 2)).const_mul _
    have i3 : Integrable fun y => (1 / 4 : ℝ) *
        (hermiteFunction (m + 2) y * hermiteFunction (m + 2) y) :=
      (integrable_hermiteFunction_mul_hermiteFunction (m + 2) (m + 2)).const_mul _
    have i12 : Integrable fun y => (m + 1 : ℝ) ^ 2 * (hermiteFunction m y * hermiteFunction m y) +
        (m + 1 : ℝ) * (hermiteFunction m y * hermiteFunction (m + 2) y) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_hermiteFunction_mul, integral_hermiteFunction_mul,
      integral_hermiteFunction_mul, ite_eq_left rfl, ite_eq_left rfl,
      ite_eq_right (by omega : m ≠ m + 2)]
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]
    push_cast
    ring

/-- The potential energy equals the kinetic energy: `∫ y² hₖ² = ∫ hₖ′²`. -/
theorem integral_sq_mul_hermiteFunction_sq_eq (k : ℕ) :
    ∫ y, (y * hermiteFunction k y) ^ 2 =
      ∫ y, (y * hermiteFunction k y - hermiteFunction (k + 1) y) ^ 2 := by
  rw [integral_sq_mul_hermiteFunction_sq, integral_deriv_hermiteFunction_sq]

/-- **The uncertainty products of the Hermite functions**:
`4 ∫ hₖ′² ∫ y² hₖ² = (2k + 1)² (∫ hₖ²)²`, so Heisenberg's constant `4` is attained by the ground
state `h₀ = e^{−y²/2}` and by no other `hₖ`. -/
theorem four_mul_integral_deriv_sq_mul_integral_sq_mul (k : ℕ) :
    4 * (∫ y, (y * hermiteFunction k y - hermiteFunction (k + 1) y) ^ 2) *
        ∫ y, (y * hermiteFunction k y) ^ 2 =
      (2 * k + 1) ^ 2 * (∫ y, hermiteFunction k y ^ 2) ^ 2 := by
  have h := integral_hermiteFunction_mul k k
  rw [ite_eq_left rfl] at h
  simp only [← sq] at h
  rw [integral_deriv_hermiteFunction_sq, integral_sq_mul_hermiteFunction_sq, h]
  ring

/-- **The Hermite functions grow polynomially in `k`**: `hₖ(x)² ≤ (k + 2) √π 2ᵏ k!` for every `x`,
by the Sobolev inequality. -/
theorem sq_hermiteFunction_le (k : ℕ) (x : ℝ) :
    hermiteFunction k x ^ 2 ≤ (k + 2) * (√π * 2 ^ k * k.factorial) := by
  have h := sq_le_integral_sq_add_integral_deriv_sq (hasDerivAt_hermiteFunction k)
    (memLp_hermiteFunction k) ((memLp_mul_hermiteFunction k).sub (memLp_hermiteFunction (k + 1))) x
  have h1 := integral_hermiteFunction_mul k k
  rw [ite_eq_left rfl] at h1
  simp only [sq] at h ⊢
  rw [h1] at h
  have h2 := integral_deriv_hermiteFunction_sq k
  simp only [sq] at h2
  rw [h2] at h
  have : 0 ≤ √π * 2 ^ k * k.factorial := by positivity
  nlinarith

theorem norm_hermiteLpR_sq (k : ℕ) : ‖hermiteLpR k‖ ^ 2 = √π * 2 ^ k * k.factorial := by
  rw [← real_inner_self_eq_norm_sq, inner_hermiteLpR, ite_eq_left rfl]

/-- `|hₖ(x)| ≤ √(k + 2) √(√π 2ᵏ k!)`. -/
theorem abs_hermiteFunction_le (k : ℕ) (x : ℝ) :
    |hermiteFunction k x| ≤ √(k + 2) * √(√π * 2 ^ k * k.factorial) := by
  rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_hermiteFunction_le k x)

/-- **A continuous function equals its Hermite series everywhere** when the coefficients are
summable against `√(k + 2)`: for `g ∈ L²(ℝ)` continuous with
`∑ₖ |∫ hₖ g|/‖hₖ‖ · √(k + 2) < ∞`, `g(x) = ∑ₖ (∫ hₖ g)/(√π 2ᵏ k!) · hₖ(x)` for every `x`. The series
converges absolutely and uniformly to a continuous function, which agrees with `g` almost everywhere
because the `L²` partial sums converge almost everywhere along a subsequence. -/
theorem hasSum_hermiteFunction_of_continuous {g : ℝ → ℝ} (hg : MemLp g 2 volume)
    (hgc : Continuous g)
    (hs : Summable fun k : ℕ => |∫ y, hermiteFunction k y * g y| / √(√π * 2 ^ k * k.factorial) *
      √(k + 2)) (x : ℝ) :
    HasSum (fun k => (∫ y, hermiteFunction k y * g y) / (√π * 2 ^ k * k.factorial) *
      hermiteFunction k x) (g x) := by
  set N : ℕ → ℝ := fun k => √π * 2 ^ k * k.factorial
  have hN : ∀ k, 0 < N k := fun k => by positivity
  set a : ℕ → ℝ := fun k => ∫ y, hermiteFunction k y * g y
  set term : ℕ → ℝ → ℝ := fun k x => a k / N k * hermiteFunction k x
  set u : ℕ → ℝ := fun k => |a k| / √(N k) * √(k + 2)
  have hbound : ∀ k x, ‖term k x‖ ≤ u k := fun k x => by
    have habs := abs_hermiteFunction_le k x
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos (hN k)]
    calc |a k| / N k * |hermiteFunction k x| ≤ |a k| / N k * (√(k + 2) * √(N k)) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
      _ = u k := by
          simp only [u]
          have hsN : 0 < √(N k) := Real.sqrt_pos.2 (hN k)
          field_simp
          rw [Real.sq_sqrt (hN k).le]
          exact mul_div_cancel_right₀ _ (hN k).ne'
  have hsum : ∀ x, Summable fun k => term k x := fun x =>
    Summable.of_norm_bounded hs fun k => hbound k x
  have hL2 : HasSum (fun k => (a k / N k) • hermiteLpR k) (hg.toLp g) := by
    have h := hasSum_diagonalCalc hermiteLine_isHilbertSum (fun k : ℕ => (2 * k + 1 : ℝ))
      (φ := fun _ => 1) (C := 1) (fun _ => by simp) (hg.toLp g)
    rw [diagonalCalc_one hermiteLine_isHilbertSum] at h
    refine h.congr_fun fun k => ?_
    rw [calcTerm, one_smul, starProjection_hermiteLine, inner_hermiteLpR_toLp, norm_hermiteLpR_sq]
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (p := 2) hL2.tendsto_sum_nat).exists_seq_tendsto_ae
  have hk : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k, (hermiteLpR k : ℝ → ℝ) x = hermiteFunction k x :=
    ae_all_iff.2 fun k => (memLp_hermiteFunction k).coeFn_toLp
  have hsm : ∀ᵐ x ∂(volume : Measure ℝ), ∀ k,
      (((a k / N k) • hermiteLpR k : Lp ℝ 2 volume) : ℝ → ℝ) x = a k / N k * (hermiteLpR k : ℝ → ℝ) x :=
    ae_all_iff.2 fun k => (Lp.coeFn_smul (a k / N k) (hermiteLpR k)).mono fun x hx => by
      rw [hx, Pi.smul_apply, smul_eq_mul]
  have hfs : ∀ᵐ x ∂(volume : Measure ℝ), ∀ M,
      ((∑ k ∈ Finset.range M, (a k / N k) • hermiteLpR k : Lp ℝ 2 volume) : ℝ → ℝ) x =
        ∑ k ∈ Finset.range M, (((a k / N k) • hermiteLpR k : Lp ℝ 2 volume) : ℝ → ℝ) x :=
    ae_all_iff.2 fun M => Lp.coeFn_fun_finsetSum _ _
  have hf : ∀ᵐ x ∂(volume : Measure ℝ), (hg.toLp g : ℝ → ℝ) x = g x := hg.coeFn_toLp
  have hae' : g =ᵐ[volume] fun x => ∑' k, term k x := by
    filter_upwards [hae, hk, hsm, hfs, hf] with x h1 h2 h3 h4 h5
    have h6 : Tendsto (fun i => ∑ k ∈ Finset.range (ns i), term k x) atTop (𝓝 (∑' k, term k x)) :=
      ((hsum x).hasSum.tendsto_sum_nat).comp hns.tendsto_atTop
    have h7 : (fun i => ((∑ k ∈ Finset.range (ns i), (a k / N k) • hermiteLpR k :
        Lp ℝ 2 volume) : ℝ → ℝ) x) = fun i => ∑ k ∈ Finset.range (ns i), term k x := by
      funext i
      rw [h4]
      exact Finset.sum_congr rfl fun k _ => by rw [h3, h2]
    rw [h5] at h1
    rw [h7] at h1
    exact tendsto_nhds_unique h1 h6
  have hcont : Continuous fun x => ∑' k, term k x :=
    continuous_tsum (fun k => continuous_const.mul (contDiff_hermiteFunction k).continuous) hs hbound
  have heq := (Continuous.ae_eq_iff_eq volume hgc hcont).1 hae'
  have := (hsum x).hasSum
  rw [show (∑' k, term k x) = g x from (congrFun heq x).symm] at this
  exact this

/-- **The Hermite series of a Schwartz function converges to it everywhere**: for `f ∈ 𝓢(ℝ)` and
every `x`, `f(x) = ∑ₖ (∫ hₖ f)/(√π 2ᵏ k!) · hₖ(x)`, absolutely; the coefficients decay faster than
any power (`abs_integral_hermiteFunction_mul_schwartz_le`). -/
theorem hasSum_hermiteFunction_schwartz (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    HasSum (fun k => (∫ y, hermiteFunction k y * f y) / (√π * 2 ^ k * k.factorial) *
      hermiteFunction k x) (f x) := by
  refine hasSum_hermiteFunction_of_continuous (f.memLp 2 volume) f.continuous ?_ x
  set C := ‖((schwartzOscillator^[3] f).memLp 2 volume).toLp (schwartzOscillator^[3] f)‖
  have hC : 0 ≤ C := norm_nonneg _
  have hu : Summable fun k : ℕ => C * (2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    (((summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 one_lt_two)).mul_left 2).mul_left C
  refine hu.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have hdec := abs_integral_hermiteFunction_mul_schwartz_le f 3 k
  have hnorm : ‖hermiteLpR k‖ = √(√π * 2 ^ k * k.factorial) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_hermiteLpR_sq]
  rw [hnorm] at hdec
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hpos : (0 : ℝ) < (2 * k + 1) ^ 3 := by positivity
  calc |∫ y, hermiteFunction k y * f y| / √(√π * 2 ^ k * k.factorial) * √(k + 2)
      ≤ C / (2 * k + 1) ^ 3 * (k + 2) := by
        refine mul_le_mul hdec ?_ (Real.sqrt_nonneg _) (by positivity)
        calc √((k : ℝ) + 2) ≤ √(((k : ℝ) + 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = k + 2 := Real.sqrt_sq (by positivity)
    _ ≤ C * (2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
        push_cast
        rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
        have : (0 : ℝ) < (k + 1) ^ 2 := by positivity
        rw [show C * (2 * (1 / ((k : ℝ) + 1) ^ 2)) * (2 * k + 1) ^ 3 =
          C * (2 * (2 * k + 1) ^ 3 / ((k : ℝ) + 1) ^ 2) by ring]
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [le_div_iff₀ this]
        nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk0 (sq_nonneg (k : ℝ))]

/-- `hₖ″ = (y² − (2k + 1)) hₖ`, as the derivative of `hₖ′ = y hₖ − hₖ₊₁`. -/
theorem hasDerivAt_deriv_hermiteFunction (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => y * hermiteFunction k y - hermiteFunction (k + 1) y)
      ((y ^ 2 - (2 * k + 1)) * hermiteFunction k y) y := by
  refine (((hasDerivAt_id y).mul (hasDerivAt_hermiteFunction k y)).sub
    (hasDerivAt_hermiteFunction_succ k y)).congr_deriv ?_
  simp only [id]; ring

/-- **Sonine's function** `F = hₖ² + hₖ′²/(2k + 1 − y²)` for the Hermite functions. -/
def hermiteSonine (k : ℕ) (y : ℝ) : ℝ :=
  hermiteFunction k y ^ 2 +
    (y * hermiteFunction k y - hermiteFunction (k + 1) y) ^ 2 / (2 * k + 1 - y ^ 2)

/-- `F′ = 2y hₖ′²/(2k + 1 − y²)²` off `y² = 2k + 1`, the terms in `hₖ hₖ′` cancelling by
`hₖ″ = (y² − (2k + 1)) hₖ`. -/
theorem hasDerivAt_hermiteSonine (k : ℕ) {y : ℝ} (hy : 2 * k + 1 - y ^ 2 ≠ 0) :
    HasDerivAt (hermiteSonine k) (2 * y * (y * hermiteFunction k y - hermiteFunction (k + 1) y) ^ 2 /
      (2 * k + 1 - y ^ 2) ^ 2) y := by
  have hq : HasDerivAt (fun y : ℝ => 2 * k + 1 - y ^ 2) (-(2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub (2 * k + 1 : ℝ)
  have := ((hasDerivAt_hermiteFunction k y).pow 2).add
    (((hasDerivAt_deriv_hermiteFunction k y).pow 2).div hq hy)
  refine this.congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- `2k + 1 − y² > 0` for `|y| < √(2k + 1)`. -/
theorem two_mul_add_one_sub_sq_pos {k : ℕ} {y : ℝ} (hy : y ∈ Ioo (-√(2 * k + 1)) √(2 * k + 1)) :
    0 < 2 * k + 1 - y ^ 2 := by
  have := sq_lt_sq' hy.1 hy.2
  rw [Real.sq_sqrt (by positivity)] at this
  linarith

/-- **Sonine's function increases on `[0, √(2k + 1))`.** -/
theorem monotoneOn_hermiteSonine (k : ℕ) : MonotoneOn (hermiteSonine k) (Ico 0 √(2 * k + 1)) := by
  have hsub : Ico 0 √(2 * k + 1) ⊆ Ioo (-√(2 * k + 1)) √(2 * k + 1) := fun y hy =>
    ⟨by linarith [hy.1, Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * k + 1)], hy.2⟩
  have hd : ∀ y ∈ Ico 0 √(2 * k + 1), HasDerivAt (hermiteSonine k) _ y := fun y hy =>
    hasDerivAt_hermiteSonine k (two_mul_add_one_sub_sq_pos (hsub hy)).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) (HasDerivAt.continuousOn hd) ?_ fun y hy => ?_
  · rw [interior_Ico]
    exact fun y hy => (hd y (Ioo_subset_Ico_self hy)).differentiableAt.differentiableWithinAt
  · rw [interior_Ico] at hy
    rw [(hd y (Ioo_subset_Ico_self hy)).deriv]
    have := hy.1
    positivity

/-- **Sonine's function decreases on `(−√(2k + 1), 0]`.** -/
theorem antitoneOn_hermiteSonine (k : ℕ) : AntitoneOn (hermiteSonine k) (Ioc (-√(2 * k + 1)) 0) := by
  have hsub : Ioc (-√(2 * k + 1)) 0 ⊆ Ioo (-√(2 * k + 1)) √(2 * k + 1) := fun y hy =>
    ⟨hy.1, by linarith [hy.2, Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * k + 1)]⟩
  have hd : ∀ y ∈ Ioc (-√(2 * k + 1)) 0, HasDerivAt (hermiteSonine k) _ y := fun y hy =>
    hasDerivAt_hermiteSonine k (two_mul_add_one_sub_sq_pos (hsub hy)).ne'
  refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _) (HasDerivAt.continuousOn hd) ?_ fun y hy => ?_
  · rw [interior_Ioc]
    exact fun y hy => (hd y (Ioo_subset_Ioc_self hy)).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc] at hy
    rw [(hd y (Ioo_subset_Ioc_self hy)).deriv]
    have h0 := hy.2
    have h1 := two_mul_add_one_sub_sq_pos (hsub (Ioo_subset_Ioc_self hy))
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

/-- **Sonine's theorem for the Hermite functions**: the successive maxima of `|hₖ|` increase
away from `0` in the oscillatory region: if `hₖ′(x) = hₖ′(y) = 0` with `x`, `y` on the same side
of `0` and `|x| ≤ |y| < √(2k + 1)`, then `hₖ(x)² ≤ hₖ(y)²`. -/
theorem sq_hermiteFunction_le_of_deriv_eq_zero {k : ℕ} {x y : ℝ}
    (hx : deriv (hermiteFunction k) x = 0) (hy : deriv (hermiteFunction k) y = 0)
    (hxy : |x| ≤ |y|) (hs : 0 ≤ x * y) (hyk : |y| < √(2 * k + 1)) :
    hermiteFunction k x ^ 2 ≤ hermiteFunction k y ^ 2 := by
  rw [(hasDerivAt_hermiteFunction k x).deriv] at hx
  rw [(hasDerivAt_hermiteFunction k y).deriv] at hy
  have hFx : hermiteSonine k x = hermiteFunction k x ^ 2 := by simp [hermiteSonine, hx]
  have hFy : hermiteSonine k y = hermiteFunction k y ^ 2 := by simp [hermiteSonine, hy]
  rw [← hFx, ← hFy]
  have hxk : |x| < √(2 * k + 1) := hxy.trans_lt hyk
  rcases lt_trichotomy y 0 with hy0 | rfl | hy0
  · have hx0 : x ≤ 0 := by nlinarith
    rw [abs_of_nonpos hx0] at hxk
    rw [abs_of_nonpos hx0, abs_of_neg hy0] at hxy
    rw [abs_of_neg hy0] at hyk
    exact antitoneOn_hermiteSonine k ⟨by linarith, hy0.le⟩ ⟨by linarith, hx0⟩ (by linarith)
  · rw [abs_zero] at hxy
    rw [abs_nonpos_iff.1 hxy]
  · have hx0 : 0 ≤ x := by nlinarith
    rw [abs_of_nonneg hx0] at hxk
    rw [abs_of_nonneg hx0, abs_of_pos hy0] at hxy
    rw [abs_of_pos hy0] at hyk
    exact monotoneOn_hermiteSonine k ⟨hx0, hxk⟩ ⟨hy0.le, hyk⟩ hxy

/-- **Sonine's second function** `G = hₖ′² + (2k + 1 − y²) hₖ²` has `G′ = −2y hₖ²`, so it decreases on
`[0, ∞)` and increases on `(−∞, 0]`. -/
theorem hasDerivAt_hermiteSonineDual (k : ℕ) (y : ℝ) :
    HasDerivAt (fun y => (y * hermiteFunction k y - hermiteFunction (k + 1) y) ^ 2 +
      (2 * k + 1 - y ^ 2) * hermiteFunction k y ^ 2) (-(2 * y) * hermiteFunction k y ^ 2) y := by
  have hq : HasDerivAt (fun y : ℝ => 2 * k + 1 - y ^ 2) (-(2 * y)) y := by
    simpa using (hasDerivAt_pow 2 y).const_sub (2 * k + 1 : ℝ)
  have := ((hasDerivAt_deriv_hermiteFunction k y).pow 2).add
    (hq.mul ((hasDerivAt_hermiteFunction k y).pow 2))
  refine this.congr_deriv ?_
  simp only [Nat.cast_ofNat, Pi.pow_apply]
  ring

/-- `G` decreases on `[0, ∞)`. -/
theorem antitoneOn_hermiteSonineDual (k : ℕ) :
    AntitoneOn (fun y => (y * hermiteFunction k y - hermiteFunction (k + 1) y) ^ 2 +
      (2 * k + 1 - y ^ 2) * hermiteFunction k y ^ 2) (Ici 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (HasDerivAt.continuousOn fun y _ => hasDerivAt_hermiteSonineDual k y)
    (fun y _ => (hasDerivAt_hermiteSonineDual k y).differentiableAt.differentiableWithinAt)
    fun y hy => ?_
  rw [interior_Ici] at hy
  rw [(hasDerivAt_hermiteSonineDual k y).deriv]
  have := mem_Ioi.1 hy
  have := sq_nonneg (hermiteFunction k y)
  nlinarith

/-- **A pointwise bound in the oscillatory region**: `(2k + 1 − y²) hₖ(y)² ≤ hₖ′(0)² + (2k + 1) hₖ(0)²`
for every `y ≥ 0`. -/
theorem sub_sq_mul_hermiteFunction_sq_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (2 * k + 1 - y ^ 2) * hermiteFunction k y ^ 2 ≤
      hermiteFunction (k + 1) 0 ^ 2 + (2 * k + 1) * hermiteFunction k 0 ^ 2 := by
  have h := antitoneOn_hermiteSonineDual k (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  simp only [zero_mul, zero_sub, neg_sq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero] at h
  nlinarith [sq_nonneg (y * hermiteFunction k y - hermiteFunction (k + 1) y)]

end CliffordAnalysis
