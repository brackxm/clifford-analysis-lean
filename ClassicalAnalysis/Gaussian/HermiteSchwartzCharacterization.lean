/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HermiteSchwartzPointwise
public import Mathlib.Analysis.Calculus.SmoothSeries


/-!
# The Hermite characterization of the Schwartz space

A function is a Schwartz function exactly when its Hermite coefficients decrease faster than any
power. With the normalized Hermite functions `φₖ = hₖ/‖hₖ‖`:

* `hasDerivAt_normHermite`, `mul_normHermite` — the ladder relations
  `φₖ′ = √(k/2) φₖ₋₁ − √((k + 1)/2) φₖ₊₁` and `x φₖ = √((k + 1)/2) φₖ₊₁ + √(k/2) φₖ₋₁`;
* `iteratedDeriv_mul_id` — Leibniz for the position, `Dⁱ(x g) = x Dⁱ g + i Dⁱ⁻¹ g`;
* `abs_iteratedDeriv_normHermite_le`, `pow_abs_mul_abs_iteratedDeriv_normHermite_le` —
  `|Dⁱ φₖ| ≤ (2(k + i + 2))^{i+1}` and `|x|ʲ |Dⁱ φₖ(x)| ≤ (4(k + i + j + 2))^{i+j+1}`, by induction
  from `|φₖ| ≤ √(k + 2)` (`ClassicalAnalysis/Gaussian/HermiteSchwartzPointwise.lean`);
* `RapidlyDecreasing`, `RapidlyDecreasing.toSchwartz` — for rapidly decreasing `c`, `∑ₖ cₖ φₖ` is
  smooth with every `xʲ Dⁱ` bounded, a Schwartz function, the series differentiated termwise;
* `RapidlyDecreasing.integral_normHermite_mul_toSchwartz` — its Hermite coefficients are the `cₖ`;
* `rapidlyDecreasing_schwartzHermiteCoeff` — conversely the coefficients `∫ φₖ f` of a Schwartz `f`
  are rapidly decreasing (`ClassicalAnalysis/Gaussian/HermiteSchwartz.lean`), and `f = ∑ₖ (∫ φₖ f) φₖ`
  (`hermiteSeries_schwartzHermiteCoeff`);
* `schwartzEquivRapidlyDecreasing` — **the bijection `𝓢(ℝ) ≃ {rapidly decreasing sequences}`**,
  `f ↦ (∫ φₖ f)ₖ`.

Classical. The topologies (the seminorms against the weighted `ℓ^∞` norms) are not compared.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology SchwartzMap
open scoped ContDiff

namespace ClassicalAnalysis

/-- `Nₖ = √π 2ᵏ k! = ‖hₖ‖²`. -/
def hermiteNormSq (k : ℕ) : ℝ := √π * 2 ^ k * k.factorial

theorem hermiteNormSq_pos (k : ℕ) : 0 < hermiteNormSq k := by unfold hermiteNormSq; positivity

theorem hermiteNormSq_succ (k : ℕ) : hermiteNormSq (k + 1) = 2 * (k + 1) * hermiteNormSq k := by
  unfold hermiteNormSq; rw [pow_succ, Nat.factorial_succ]; push_cast; ring

/-- **The normalized Hermite functions** `φₖ = hₖ/‖hₖ‖`. -/
def normHermite (k : ℕ) (x : ℝ) : ℝ := hermiteFunction k x / √(hermiteNormSq k)

theorem contDiff_normHermite (k : ℕ) : ContDiff ℝ ∞ (normHermite k) :=
  (contDiff_hermiteFunction k).div_const _

theorem abs_normHermite_le (k : ℕ) (x : ℝ) : |normHermite k x| ≤ √(k + 2) := by
  have hs := Real.sqrt_pos.2 (hermiteNormSq_pos k)
  rw [normHermite, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  exact abs_hermiteFunction_le k x

/-- The ladder coefficient `√(k/2)`. -/
def ladderLow (k : ℕ) : ℝ := √(k / 2)

/-- The ladder coefficient `√((k + 1)/2)`. -/
def ladderHigh (k : ℕ) : ℝ := √((k + 1) / 2)

theorem ladderLow_nonneg (k : ℕ) : 0 ≤ ladderLow k := Real.sqrt_nonneg _

theorem ladderHigh_nonneg (k : ℕ) : 0 ≤ ladderHigh k := Real.sqrt_nonneg _

theorem ladderLow_le (k : ℕ) : ladderLow k ≤ k + 1 := by
  rw [ladderLow]
  calc √((k : ℝ) / 2) ≤ √(((k : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    _ = k + 1 := Real.sqrt_sq (by positivity)

theorem ladderHigh_le (k : ℕ) : ladderHigh k ≤ k + 1 := by
  rw [ladderHigh]
  calc √(((k : ℝ) + 1) / 2) ≤ √(((k : ℝ) + 1) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    _ = k + 1 := Real.sqrt_sq (by positivity)

/-- `√N_{k+1} = √(2(k + 1)) √Nₖ`. -/
theorem sqrt_hermiteNormSq_succ (k : ℕ) :
    √(hermiteNormSq (k + 1)) = √(2 * (k + 1)) * √(hermiteNormSq k) := by
  rw [hermiteNormSq_succ, Real.sqrt_mul (by positivity)]

/-- The coefficients through `√Nₖ`: `k √N_{k−1} = √(k/2) √Nₖ` and `√N_{k+1}/2 = √((k + 1)/2) √Nₖ`. -/
theorem ladderLow_mul (k : ℕ) :
    ladderLow k * √(hermiteNormSq k) = k * √(hermiteNormSq (k - 1)) := by
  rcases k with _ | m
  · simp [ladderLow]
  · rw [Nat.add_sub_cancel, sqrt_hermiteNormSq_succ, ladderLow, ← mul_assoc, ← Real.sqrt_mul
      (by positivity)]
    congr 1
    rw [show ((m + 1 : ℕ) : ℝ) / 2 * (2 * (m + 1)) = ((m + 1 : ℕ) : ℝ) ^ 2 by push_cast; ring,
      Real.sqrt_sq (by positivity)]

theorem ladderHigh_mul (k : ℕ) :
    ladderHigh k * √(hermiteNormSq k) = √(hermiteNormSq (k + 1)) / 2 := by
  rw [sqrt_hermiteNormSq_succ, ladderHigh,
    show ((k : ℝ) + 1) / 2 = (2 * (k + 1)) / 2 ^ 2 by ring, Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq (by norm_num)]
  ring

/-- **The annihilation–creation form of the derivative**:
`φₖ′ = √(k/2) φₖ₋₁ − √((k + 1)/2) φₖ₊₁`. -/
theorem hasDerivAt_normHermite (k : ℕ) (x : ℝ) :
    HasDerivAt (normHermite k)
      (ladderLow k * normHermite (k - 1) x - ladderHigh k * normHermite (k + 1) x) x := by
  have h := (hasDerivAt_hermiteFunction k x).div_const (√(hermiteNormSq k))
  refine h.congr_deriv ?_
  have hs := Real.sqrt_pos.2 (hermiteNormSq_pos k)
  have hs1 := Real.sqrt_pos.2 (hermiteNormSq_pos (k - 1))
  have hs2 := Real.sqrt_pos.2 (hermiteNormSq_pos (k + 1))
  rw [mul_hermiteFunction_sub, normHermite, normHermite]
  have e1 := ladderLow_mul k
  have e2 := ladderHigh_mul k
  field_simp
  linear_combination (-(2 * hermiteFunction (k - 1) x * √(hermiteNormSq (k + 1)))) * e1 +
    (2 * hermiteFunction (k + 1) x * √(hermiteNormSq (k - 1))) * e2

theorem deriv_normHermite (k : ℕ) :
    deriv (normHermite k) =
      fun x => ladderLow k * normHermite (k - 1) x - ladderHigh k * normHermite (k + 1) x :=
  funext fun x => (hasDerivAt_normHermite k x).deriv

/-- `x φₖ = √((k + 1)/2) φₖ₊₁ + √(k/2) φₖ₋₁`. -/
theorem mul_normHermite (k : ℕ) (x : ℝ) :
    x * normHermite k x = ladderHigh k * normHermite (k + 1) x + ladderLow k * normHermite (k - 1) x := by
  have hs := Real.sqrt_pos.2 (hermiteNormSq_pos k)
  have hs2 := Real.sqrt_pos.2 (hermiteNormSq_pos (k + 1))
  have e := (hasDerivAt_normHermite k x).unique
    ((hasDerivAt_hermiteFunction k x).div_const (√(hermiteNormSq k)))
  have hr : hermiteFunction (k + 1) x / √(hermiteNormSq k) = 2 * ladderHigh k * normHermite (k + 1) x := by
    have hH : 0 < ladderHigh k := Real.sqrt_pos.2 (by positivity)
    rw [normHermite, show √(hermiteNormSq (k + 1)) = 2 * ladderHigh k * √(hermiteNormSq k) by
      rw [mul_assoc, ladderHigh_mul]; ring]
    field_simp
  have hx : x * normHermite k x = (x * hermiteFunction k x - hermiteFunction (k + 1) x) /
      √(hermiteNormSq k) + hermiteFunction (k + 1) x / √(hermiteNormSq k) := by
    rw [normHermite]; field_simp; ring
  rw [hx, ← e, hr]
  ring

/-- **Leibniz for the position**: `Dⁱ(x g) = x Dⁱ g + i Dⁱ⁻¹ g` for smooth `g`. -/
theorem iteratedDeriv_mul_id {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (i : ℕ) (x : ℝ) :
    iteratedDeriv i (fun y => y * g y) x = x * iteratedDeriv i g x + i * iteratedDeriv (i - 1) g x := by
  induction i generalizing g x with
  | zero => simp
  | succ i ih =>
    have hd : deriv (fun y => y * g y) = fun y => g y + y * deriv g y := funext fun y => by
      have h1 : HasDerivAt (fun y => y * g y) (1 * g y + y * deriv g y) y :=
        (hasDerivAt_id' y).mul (hg.differentiable (by simp) y).hasDerivAt
      rw [h1.deriv]; ring
    have hg' : ContDiff ℝ ∞ (deriv g) := hg.iterate_deriv 1
    rw [iteratedDeriv_succ', hd]
    have hm : ContDiff ℝ ∞ fun y => y * deriv g y := contDiff_id.mul hg'
    rw [iteratedDeriv_fun_add ((hg.of_le (by exact_mod_cast le_top)).contDiffAt)
      ((hm.of_le (by exact_mod_cast le_top)).contDiffAt), ih hg' x]
    rcases i with _ | i
    · simp [iteratedDeriv_succ']; ring
    · rw [show i + 1 + 1 - 1 = i + 1 by omega, show i + 1 - 1 = i by omega,
        ← iteratedDeriv_succ', ← iteratedDeriv_succ']
      push_cast; ring

theorem contDiffAt_normHermite (k i : ℕ) (x : ℝ) : ContDiffAt ℝ i (normHermite k) x :=
  ((contDiff_normHermite k).of_le (by exact_mod_cast le_top)).contDiffAt

/-- `Dⁱ⁺¹ φₖ = √(k/2) Dⁱ φₖ₋₁ − √((k + 1)/2) Dⁱ φₖ₊₁`. -/
theorem iteratedDeriv_succ_normHermite (i k : ℕ) (x : ℝ) :
    iteratedDeriv (i + 1) (normHermite k) x =
      ladderLow k * iteratedDeriv i (normHermite (k - 1)) x -
        ladderHigh k * iteratedDeriv i (normHermite (k + 1)) x := by
  rw [iteratedDeriv_succ', deriv_normHermite, iteratedDeriv_fun_sub
    (contDiffAt_const.mul (contDiffAt_normHermite _ i x))
    (contDiffAt_const.mul (contDiffAt_normHermite _ i x)),
    iteratedDeriv_const_mul _ (contDiffAt_normHermite _ i x),
    iteratedDeriv_const_mul _ (contDiffAt_normHermite _ i x)]

/-- `x Dⁱ φₖ = √((k + 1)/2) Dⁱ φₖ₊₁ + √(k/2) Dⁱ φₖ₋₁ − i Dⁱ⁻¹ φₖ`. -/
theorem mul_iteratedDeriv_normHermite (i k : ℕ) (x : ℝ) :
    x * iteratedDeriv i (normHermite k) x =
      ladderHigh k * iteratedDeriv i (normHermite (k + 1)) x +
        ladderLow k * iteratedDeriv i (normHermite (k - 1)) x -
        i * iteratedDeriv (i - 1) (normHermite k) x := by
  have h := iteratedDeriv_mul_id (contDiff_normHermite k) i x
  have hf : (fun y => y * normHermite k y) =
      fun y => ladderHigh k * normHermite (k + 1) y + ladderLow k * normHermite (k - 1) y :=
    funext (mul_normHermite k)
  rw [hf, iteratedDeriv_fun_add (contDiffAt_const.mul (contDiffAt_normHermite _ i x))
    (contDiffAt_const.mul (contDiffAt_normHermite _ i x)), iteratedDeriv_const_mul _
    (contDiffAt_normHermite _ i x), iteratedDeriv_const_mul _ (contDiffAt_normHermite _ i x)] at h
  linarith

/-- **The derivatives of the normalized Hermite functions grow polynomially in `k`**:
`|Dⁱ φₖ(x)| ≤ (2(k + i + 2))^{i+1}`. -/
theorem abs_iteratedDeriv_normHermite_le (i : ℕ) : ∀ (k : ℕ) (x : ℝ),
    |iteratedDeriv i (normHermite k) x| ≤ (2 * ((k : ℝ) + i + 2)) ^ (i + 1) := by
  induction i with
  | zero =>
    intro k x
    simp only [iteratedDeriv_zero, CharP.cast_eq_zero, add_zero, zero_add, pow_one]
    calc |normHermite k x| ≤ √(k + 2) := abs_normHermite_le k x
      _ ≤ √(((k : ℝ) + 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      _ = k + 2 := Real.sqrt_sq (by positivity)
      _ ≤ 2 * (k + 2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  | succ i ih =>
    intro k x
    rw [iteratedDeriv_succ_normHermite]
    have h1 := ih (k - 1) x
    have h2 := ih (k + 1) x
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    have hmono : (2 * (((k - 1 : ℕ) : ℝ) + i + 2)) ^ (i + 1) ≤ (2 * (((k + 1 : ℕ) : ℝ) + i + 2)) ^ (i + 1) :=
      pow_le_pow_left₀ (by positivity) (by
        have : ((k - 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k + 1)
        linarith) _
    have hB : (2 * (((k + 1 : ℕ) : ℝ) + i + 2)) ^ (i + 1) = (2 * ((k : ℝ) + (i + 1 : ℕ) + 2)) ^ (i + 1) := by
      push_cast; ring_nf
    calc |ladderLow k * iteratedDeriv i (normHermite (k - 1)) x -
          ladderHigh k * iteratedDeriv i (normHermite (k + 1)) x|
        ≤ ladderLow k * |iteratedDeriv i (normHermite (k - 1)) x| +
          ladderHigh k * |iteratedDeriv i (normHermite (k + 1)) x| := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (ladderLow_nonneg k), abs_of_nonneg (ladderHigh_nonneg k)]
      _ ≤ (k + 1) * (2 * ((k : ℝ) + (i + 1 : ℕ) + 2)) ^ (i + 1) +
          (k + 1) * (2 * ((k : ℝ) + (i + 1 : ℕ) + 2)) ^ (i + 1) := by
          rw [← hB]
          gcongr
          · exact ladderLow_le k
          · exact h1.trans hmono
          · exact ladderHigh_le k
      _ ≤ (2 * ((k : ℝ) + (i + 1 : ℕ) + 2)) ^ (i + 1 + 1) := by
          set B := 2 * ((k : ℝ) + (i + 1 : ℕ) + 2)
          have hB0 : (0 : ℝ) ≤ B ^ (i + 1) := by positivity
          have hkB : 2 * ((k : ℝ) + 1) ≤ B := by
            simp only [B]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
          rw [pow_succ B (i + 1)]
          nlinarith [mul_le_mul_of_nonneg_left hkB hB0]

/-- **The weighted derivatives of the normalized Hermite functions grow polynomially in `k`**:
`|x|ʲ |Dⁱ φₖ(x)| ≤ (4(k + i + j + 2))^{i+j+1}`. -/
theorem pow_abs_mul_abs_iteratedDeriv_normHermite_le (j : ℕ) : ∀ (i k : ℕ) (x : ℝ),
    |x| ^ j * |iteratedDeriv i (normHermite k) x| ≤ (4 * ((k : ℝ) + i + j + 2)) ^ (i + j + 1) := by
  induction j with
  | zero =>
    intro i k x
    simp only [pow_zero, one_mul, CharP.cast_eq_zero, add_zero]
    refine (abs_iteratedDeriv_normHermite_le i k x).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) i]
  | succ j ih =>
    intro i k x
    set M := (4 * ((k : ℝ) + i + (j + 1 : ℕ) + 2)) ^ (i + j + 1) with hM
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    have hi0 := Nat.cast_nonneg (α := ℝ) i
    have hj0 := Nat.cast_nonneg (α := ℝ) j
    have hM0 : 0 ≤ M := by positivity
    have hle : ∀ k' : ℕ, k' ≤ k + 1 → (4 * ((k' : ℝ) + i + j + 2)) ^ (i + j + 1) ≤ M := fun k' hk' => by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : (k' : ℝ) ≤ k + 1 := by exact_mod_cast hk'
      push_cast; linarith
    have h1 := ih i (k + 1) x
    have h2 := ih i (k - 1) x
    have h3 : |x| ^ j * |iteratedDeriv (i - 1) (normHermite k) x| ≤ M := by
      refine (ih (i - 1) k x).trans ?_
      rcases i with _ | i
      · exact hle k (by omega) |>.trans' (by simp)
      · simp only [Nat.add_sub_cancel] at *
        calc (4 * ((k : ℝ) + i + j + 2)) ^ (i + j + 1)
            ≤ (4 * ((k : ℝ) + i + j + 2)) ^ (i + 1 + j + 1) :=
              pow_le_pow_right₀ (by linarith) (by omega)
          _ ≤ M := by
              refine pow_le_pow_left₀ (by positivity) ?_ _
              push_cast; linarith
    have hx := mul_iteratedDeriv_normHermite i k x
    calc |x| ^ (j + 1) * |iteratedDeriv i (normHermite k) x|
        = |x| ^ j * |x * iteratedDeriv i (normHermite k) x| := by
          rw [abs_mul, pow_succ]; ring
      _ ≤ |x| ^ j * (ladderHigh k * |iteratedDeriv i (normHermite (k + 1)) x| +
            ladderLow k * |iteratedDeriv i (normHermite (k - 1)) x| +
            i * |iteratedDeriv (i - 1) (normHermite k) x|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hx]
          refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg (ladderHigh_nonneg k),
              abs_of_nonneg (ladderLow_nonneg k)]
          · rw [abs_mul, abs_of_nonneg hi0]
      _ = ladderHigh k * (|x| ^ j * |iteratedDeriv i (normHermite (k + 1)) x|) +
            ladderLow k * (|x| ^ j * |iteratedDeriv i (normHermite (k - 1)) x|) +
            i * (|x| ^ j * |iteratedDeriv (i - 1) (normHermite k) x|) := by ring
      _ ≤ (k + 1) * M + (k + 1) * M + i * M := by
          gcongr
          · exact ladderHigh_le k
          · exact h1.trans (by have := hle (k + 1) le_rfl; push_cast at this ⊢; exact this)
          · exact ladderLow_le k
          · exact h2.trans (hle (k - 1) (by omega))
      _ ≤ (4 * ((k : ℝ) + i + (j + 1 : ℕ) + 2)) ^ (i + (j + 1) + 1) := by
          rw [show i + (j + 1) + 1 = (i + j + 1) + 1 by ring, pow_succ, ← hM]
          have : (2 * (k + 1) + i : ℝ) ≤ 4 * ((k : ℝ) + i + (j + 1 : ℕ) + 2) := by
            push_cast; linarith
          nlinarith

/-! ## Rapidly decreasing coefficients -/

/-- `c` is **rapidly decreasing**: `|cₖ| (k + 1)ᵐ` is bounded for every `m`. -/
def RapidlyDecreasing (c : ℕ → ℝ) : Prop := ∀ m : ℕ, ∃ C, ∀ k, |c k| * ((k : ℝ) + 1) ^ m ≤ C

theorem RapidlyDecreasing.summable {c : ℕ → ℝ} (hc : RapidlyDecreasing c) (r : ℕ) :
    Summable fun k : ℕ => |c k| * ((k : ℝ) + 1) ^ r := by
  obtain ⟨C, hC⟩ := hc (r + 2)
  have hs : Summable fun k : ℕ => C * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 one_lt_two)).mul_left C
  refine hs.of_nonneg_of_le (fun k => by positivity) fun k => ?_
  have hk : (0 : ℝ) < (k + 1) ^ 2 := by positivity
  have := hC k
  push_cast
  rw [mul_one_div, le_div_iff₀ hk, mul_assoc, ← pow_add]
  exact this

/-- `(a (k + b))ʳ ≤ (a b)ʳ (k + 1)ʳ` for `a ≥ 0`, `b ≥ 1`. -/
theorem pow_mul_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (k r : ℕ) :
    (a * ((k : ℝ) + b)) ^ r ≤ (a * b) ^ r * ((k : ℝ) + 1) ^ r := by
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ r
  have hk := Nat.cast_nonneg (α := ℝ) k
  nlinarith [mul_nonneg ha hk, mul_nonneg ha (sub_nonneg.2 hb), mul_nonneg (mul_nonneg ha hk) (sub_nonneg.2 hb)]

theorem RapidlyDecreasing.summable_mul {c : ℕ → ℝ} (hc : RapidlyDecreasing c) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 1 ≤ b) (r : ℕ) : Summable fun k : ℕ => |c k| * (a * ((k : ℝ) + b)) ^ r :=
  ((hc.summable r).mul_left ((a * b) ^ r)).of_nonneg_of_le (fun k => by positivity) fun k => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pow_mul_add_le ha hb k r) (abs_nonneg _)

/-- The Hermite series `∑ₖ cₖ φₖ`. -/
def hermiteSeries (c : ℕ → ℝ) (x : ℝ) : ℝ := ∑' k, c k * normHermite k x

theorem norm_iteratedFDeriv_const_mul_normHermite (c : ℝ) (i k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ i (fun y => c * normHermite k y) x‖ = |c| * |iteratedDeriv i (normHermite k) x| := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const_mul _
    (contDiffAt_normHermite k i x), Real.norm_eq_abs, abs_mul]

theorem RapidlyDecreasing.iteratedFDeriv_hermiteSeries {c : ℕ → ℝ} (hc : RapidlyDecreasing c)
    (i : ℕ) (x : ℝ) :
    iteratedFDeriv ℝ i (hermiteSeries c) x =
      ∑' k, iteratedFDeriv ℝ i (fun y => c k * normHermite k y) x :=
  iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞)) (v := fun i k => |c k| * (2 * ((k : ℝ) + (i + 2))) ^ (i + 1))
    (fun k => contDiff_const.mul (contDiff_normHermite k))
    (fun i _ => hc.summable_mul (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i]) (i + 1))
    (fun i k x _ => by
      rw [norm_iteratedFDeriv_const_mul_normHermite, ← add_assoc]
      exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_normHermite_le i k x) (abs_nonneg _))
    (by exact_mod_cast le_top) x

theorem RapidlyDecreasing.contDiff_hermiteSeries {c : ℕ → ℝ} (hc : RapidlyDecreasing c) :
    ContDiff ℝ ∞ (hermiteSeries c) :=
  contDiff_tsum (N := (⊤ : ℕ∞)) (v := fun i k => |c k| * (2 * ((k : ℝ) + (i + 2))) ^ (i + 1))
    (fun k => contDiff_const.mul (contDiff_normHermite k))
    (fun i _ => hc.summable_mul (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i]) (i + 1))
    (fun i k x _ => by
      rw [norm_iteratedFDeriv_const_mul_normHermite, ← add_assoc]
      exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_normHermite_le i k x) (abs_nonneg _))

theorem RapidlyDecreasing.decay_hermiteSeries {c : ℕ → ℝ} (hc : RapidlyDecreasing c) (j i : ℕ) :
    ∃ C, ∀ x, ‖x‖ ^ j * ‖iteratedFDeriv ℝ i (hermiteSeries c) x‖ ≤ C := by
  set u : ℕ → ℝ := fun k => |c k| * (4 * ((k : ℝ) + (i + j + 2))) ^ (i + j + 1)
  have hij : (1 : ℝ) ≤ i + j + 2 := by
    have := Nat.cast_nonneg (α := ℝ) i; have := Nat.cast_nonneg (α := ℝ) j; linarith
  have hu : Summable u := hc.summable_mul (by norm_num) hij _
  refine ⟨∑' k, u k, fun x => ?_⟩
  have hb : ∀ k, ‖x‖ ^ j * ‖iteratedFDeriv ℝ i (fun y => c k * normHermite k y) x‖ ≤ u k := fun k => by
    rw [norm_iteratedFDeriv_const_mul_normHermite, Real.norm_eq_abs, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := pow_abs_mul_abs_iteratedDeriv_normHermite_le j i k x
    rw [show (k : ℝ) + i + j + 2 = k + (i + j + 2) by ring] at this
    exact this
  have hs : Summable fun k => ‖iteratedFDeriv ℝ i (fun y => c k * normHermite k y) x‖ := by
    rcases eq_or_ne x 0 with rfl | hx
    · refine (hc.summable_mul (a := 2) (b := i + 2) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i])
        (i + 1)).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
      rw [norm_iteratedFDeriv_const_mul_normHermite, ← add_assoc]
      exact mul_le_mul_of_nonneg_left (abs_iteratedDeriv_normHermite_le i k 0) (abs_nonneg _)
    · have hxj : 0 < ‖x‖ ^ j := pow_pos (norm_pos_iff.2 hx) j
      refine (hu.div_const (‖x‖ ^ j)).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
      rw [le_div_iff₀ hxj, mul_comm]
      exact hb k
  rw [hc.iteratedFDeriv_hermiteSeries]
  calc ‖x‖ ^ j * ‖∑' k, iteratedFDeriv ℝ i (fun y => c k * normHermite k y) x‖
      ≤ ‖x‖ ^ j * ∑' k, ‖iteratedFDeriv ℝ i (fun y => c k * normHermite k y) x‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hs) (by positivity)
    _ = ∑' k, ‖x‖ ^ j * ‖iteratedFDeriv ℝ i (fun y => c k * normHermite k y) x‖ := by
        rw [tsum_mul_left]
    _ ≤ ∑' k, u k := (hs.mul_left _).tsum_le_tsum hb hu

/-- **The Schwartz function with Hermite coefficients `c`**, for rapidly decreasing `c`. -/
def RapidlyDecreasing.toSchwartz {c : ℕ → ℝ} (hc : RapidlyDecreasing c) : SchwartzMap ℝ ℝ where
  toFun := hermiteSeries c
  smooth' := hc.contDiff_hermiteSeries
  decay' := hc.decay_hermiteSeries

theorem integrable_normHermite (k : ℕ) : Integrable (normHermite k) :=
  (integrable_hermiteFunction k).div_const _

theorem memLp_normHermite (k : ℕ) : MemLp (normHermite k) 2 volume :=
  ((memLp_hermiteFunction k).const_mul (√(hermiteNormSq k))⁻¹).ae_eq
    (ae_of_all _ fun x => by simp [normHermite, div_eq_mul_inv, mul_comm])

theorem integral_normHermite_mul (j k : ℕ) :
    ∫ x, normHermite j x * normHermite k x = if j = k then 1 else 0 := by
  have h := integral_hermiteFunction_mul j k
  have e : ∀ x, normHermite j x * normHermite k x =
      (hermiteFunction j x * hermiteFunction k x) / (√(hermiteNormSq j) * √(hermiteNormSq k)) :=
    fun x => by rw [normHermite, normHermite]; ring
  simp_rw [e]
  rw [integral_div, h]
  split_ifs with hjk
  · subst hjk
    rw [← Real.sqrt_mul (hermiteNormSq_pos j).le, Real.sqrt_mul_self (hermiteNormSq_pos j).le,
      hermiteNormSq, div_self (by positivity)]
  · simp

/-- **The Hermite coefficients of `∑ₖ cₖ φₖ` are the `cₖ`**: `∫ φⱼ f = cⱼ`. -/
theorem RapidlyDecreasing.integral_normHermite_mul_toSchwartz {c : ℕ → ℝ} (hc : RapidlyDecreasing c)
    (j : ℕ) : ∫ x, normHermite j x * hc.toSchwartz x = c j := by
  have hF : ∀ k, Integrable (fun x => normHermite j x * (c k * normHermite k x)) := fun k =>
    (memLp_normHermite j).integrable_mul ((memLp_normHermite k).const_mul (c k))
  have hb : ∀ k, ∫ x, ‖normHermite j x * (c k * normHermite k x)‖ ≤
      (|c k| * √(k + 2)) * ∫ x, |normHermite j x| := fun k => by
    rw [← integral_const_mul]
    refine integral_mono (hF k).norm ((integrable_normHermite j).abs.const_mul _) fun x => ?_
    simp only [Real.norm_eq_abs, abs_mul]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_normHermite_le k x)
      (abs_nonneg (c k))) (abs_nonneg (normHermite j x))
    linarith [show |normHermite j x| * (|c k| * √(k + 2)) = |c k| * √(k + 2) * |normHermite j x| by
      ring]
  have hsum : Summable fun k => ∫ x, ‖normHermite j x * (c k * normHermite k x)‖ := by
    have h2 : Summable fun k : ℕ => |c k| * (1 * ((k : ℝ) + 2)) ^ 1 :=
      hc.summable_mul (by norm_num) (by norm_num) 1
    refine ((h2.mul_right (∫ x, |normHermite j x|))).of_nonneg_of_le
      (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => (hb k).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => abs_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    simp only [one_mul, pow_one]
    calc √((k : ℝ) + 2) ≤ √(((k : ℝ) + 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
      _ = k + 2 := Real.sqrt_sq (by positivity)
  have h := integral_tsum_of_summable_integral_norm hF hsum
  have e : ∀ x, ∑' k, normHermite j x * (c k * normHermite k x) = normHermite j x * hc.toSchwartz x :=
    fun x => by rw [tsum_mul_left]; rfl
  simp_rw [e] at h
  rw [← h]
  have e2 : ∀ k, ∫ x, normHermite j x * (c k * normHermite k x) = c k * if j = k then 1 else 0 :=
    fun k => by
      rw [← integral_normHermite_mul j k, ← integral_const_mul]
      congr 1; funext x; ring
  simp_rw [e2]
  rw [tsum_eq_single j fun k hk => by simp [Ne.symm hk]]
  simp

/-- The Hermite coefficients `∫ φₖ f` of a Schwartz function. -/
def schwartzHermiteCoeff (f : 𝓢(ℝ, ℝ)) (k : ℕ) : ℝ := ∫ x, normHermite k x * f x

theorem schwartzHermiteCoeff_eq (f : 𝓢(ℝ, ℝ)) (k : ℕ) :
    schwartzHermiteCoeff f k = (∫ x, hermiteFunction k x * f x) / √(hermiteNormSq k) := by
  rw [schwartzHermiteCoeff, ← integral_div]
  congr 1; funext x; rw [normHermite]; ring

/-- **The Hermite coefficients of a Schwartz function are rapidly decreasing.** -/
theorem rapidlyDecreasing_schwartzHermiteCoeff (f : 𝓢(ℝ, ℝ)) :
    RapidlyDecreasing (schwartzHermiteCoeff f) := by
  intro m
  refine ⟨‖((schwartzOscillator^[m] f).memLp 2 volume).toLp (schwartzOscillator^[m] f)‖, fun k => ?_⟩
  have h := abs_integral_hermiteFunction_mul_schwartz_le f m k
  have hn : ‖hermiteLpR k‖ = √(hermiteNormSq k) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_hermiteLpR_sq]; rfl
  rw [hn, ← abs_of_pos (Real.sqrt_pos.2 (hermiteNormSq_pos k)), ← abs_div,
    ← schwartzHermiteCoeff_eq] at h
  have hk0 := Nat.cast_nonneg (α := ℝ) k
  have hpos : (0 : ℝ) < (2 * k + 1) ^ m := by positivity
  rw [le_div_iff₀ hpos] at h
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : (k : ℝ) + 1 ≤ 2 * k + 1) m) (abs_nonneg _)) h

/-- `f = ∑ₖ (∫ φₖ f) φₖ` pointwise for Schwartz `f`. -/
theorem hermiteSeries_schwartzHermiteCoeff (f : 𝓢(ℝ, ℝ)) (x : ℝ) :
    hermiteSeries (schwartzHermiteCoeff f) x = f x := by
  refine ((hasSum_hermiteFunction_schwartz f x).congr_fun fun k => ?_).tsum_eq
  have hs := Real.sqrt_pos.2 (hermiteNormSq_pos k)
  rw [schwartzHermiteCoeff_eq, normHermite, show √π * 2 ^ k * k.factorial = hermiteNormSq k from rfl]
  field_simp
  rw [Real.sq_sqrt (hermiteNormSq_pos k).le]
  field_simp [(hermiteNormSq_pos k).ne']

/-- **The Hermite characterization of the Schwartz space**: `f ↦ (∫ φₖ f)ₖ` is a bijection of
`𝓢(ℝ)` onto the rapidly decreasing sequences, inverse `c ↦ ∑ₖ cₖ φₖ`. -/
def schwartzEquivRapidlyDecreasing : 𝓢(ℝ, ℝ) ≃ {c : ℕ → ℝ // RapidlyDecreasing c} where
  toFun f := ⟨schwartzHermiteCoeff f, rapidlyDecreasing_schwartzHermiteCoeff f⟩
  invFun c := c.2.toSchwartz
  left_inv f := by
    ext x
    exact hermiteSeries_schwartzHermiteCoeff f x
  right_inv c := by
    ext k
    exact c.2.integral_normHermite_mul_toSchwartz k

end ClassicalAnalysis
