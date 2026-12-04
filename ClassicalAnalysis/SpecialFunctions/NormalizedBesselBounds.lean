/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.NormalizedBessel
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Distribution.TemperateGrowth
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Bounds for the normalized Bessel function

Clifford-free.  Uniform bounds on `[0, ∞)` for the normalized Bessel function
`Λ_ν(u) = ∑_j (−1)^j u^j / (4^j j! Γ(j + ν + 1))` of `ClassicalAnalysis.SpecialFunctions.NormalizedBessel` and its
derivatives, its values at the half-integer orders `±1/2`, the classical recurrences of
`J_ν(z) = (z/2)^ν Λ_ν(z²)`, and the temperate growth of `x ↦ Λ_ν(q(x))` for a nonnegative `q` of
temperate growth.

## Main results

* `iteratedDeriv_normalizedBessel` — `Λ_ν⁽ⁿ⁾ = (−1/4)ⁿ Λ_{ν+n}`, with
  `neg_quarter_pow_mul_neg_one_pow`, `(−1/4)ⁿ (−1)ⁿ = 1/4ⁿ`.
* `normalizedBessel_energy_le` — **the energy bound**: for `ν ≥ −1/2` and `u ≥ 0`,
  `(Γ(ν + 1) Λ_ν(u))² + (u/4)(Γ(ν + 1) Λ_{ν+1}(u))² ≤ 1`.  The energy
  `Λ_ν² + (u/4) Λ_{ν+1}²` has derivative `−((2ν + 1)/4) Λ_{ν+1}² ≤ 0`
  (`hasDerivAt_normalizedBesselEnergy`) and value `Γ(ν + 1)⁻²` at `0`.
* `abs_gamma_mul_normalizedBessel_le_one`, `sqrt_mul_abs_gamma_mul_normalizedBessel_succ_le`,
  `abs_normalizedBessel_le_inv_gamma` — `|Γ(ν + 1) Λ_ν(u)| ≤ 1`,
  `√u |Γ(ν + 1) Λ_{ν+1}(u)| ≤ 2` and `|Λ_ν(u)| ≤ 1/Γ(ν + 1)` for `ν ≥ −1/2`, `u ≥ 0`.
* `abs_iteratedDeriv_normalizedBessel_le` — `|Λ_ν⁽ⁿ⁾(u)| ≤ 4⁻ⁿ/Γ(ν + n + 1)` for `ν ≥ −1/2`,
  `u ≥ 0`.
* `gamma_mul_normalizedBessel_neg_half_sq`, `mul_gamma_mul_normalizedBessel_half_sq` —
  `Γ(1/2) Λ_{−1/2}(z²) = cos z` and `z Γ(3/2) Λ_{1/2}(z²) = sin z`; `hasSum_sinc`, `sinc_mul_self` —
  `∑_ℓ (−1)^ℓ z^{2ℓ}/(2ℓ + 1)! = sinc z` and `sinc z · z = sin z`.
* `hasDerivAt_rpow_mul_normalizedBessel`, `rpow_mul_normalizedBessel_recurrence` — for `ν > 0`,
  `z > 0` and `J_ν(z) = (z/2)^ν Λ_ν(z²)`: `J_ν′ = J_{ν−1} − (ν/z) J_ν` and
  `J_{ν−1} − (2ν/z) J_ν = −J_{ν+1}`.
* `Function.HasTemperateGrowth.comp_of_iteratedDeriv_bounded` — `g ∘ q` has temperate growth when
  `q ≥ 0` has temperate growth and `g : ℝ → ℝ` is smooth with every derivative bounded on
  `[0, ∞)`; hence `hasTemperateGrowth_normalizedBessel_comp`, `x ↦ Λ_ν(q(x))` has temperate growth
  for `ν ≥ −1/2`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Real
open scoped ContDiff

/-- **Composition with a function of bounded derivatives on `[0, ∞)`**: if `q ≥ 0` has temperate
growth and `g : ℝ → ℝ` is smooth with every derivative bounded on `[0, ∞)`, then `g ∘ q` has
temperate growth. -/
theorem Function.HasTemperateGrowth.comp_of_iteratedDeriv_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {q : E → ℝ} (hq : q.HasTemperateGrowth)
    (hq0 : ∀ x, 0 ≤ q x) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgb : ∀ n, ∃ C, ∀ u, 0 ≤ u → |iteratedDeriv n g u| ≤ C) :
    (fun x => g (q x)).HasTemperateGrowth := by
  choose C hC using hgb
  refine ⟨hg.comp hq.1, fun n => ?_⟩
  obtain ⟨k, A, hA0, hA⟩ := hq.norm_iteratedFDeriv_le_uniform n
  set Cg := ∑ i ∈ Finset.range (n + 1), |C i| with hCg
  refine ⟨k * n, n.factorial * Cg * max 1 A ^ n, fun x => ?_⟩
  set D := max 1 A * (1 + ‖x‖) ^ k with hD
  have h1x : 1 ≤ 1 + ‖x‖ := by simp
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ h1x)
  have hCi : ∀ i, i ≤ n → ‖iteratedFDeriv ℝ i g (q x)‖ ≤ Cg := fun i hi => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    refine (hC i (q x) (hq0 x)).trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hDi : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i q x‖ ≤ D ^ i := fun i hi1 hi =>
    calc ‖iteratedFDeriv ℝ i q x‖ ≤ A * (1 + ‖x‖) ^ k := hA i hi x
      _ ≤ D := by rw [hD]; gcongr; exact le_max_right _ _
      _ ≤ D ^ i := le_self_pow₀ hD1 (by omega)
  calc ‖iteratedFDeriv ℝ n (fun x => g (q x)) x‖ ≤ n.factorial * Cg * D ^ n :=
        norm_iteratedFDeriv_comp_le (N := ∞) (n := n) hg hq.1 (by exact_mod_cast le_top) x hCi hDi
    _ = n.factorial * Cg * max 1 A ^ n * (1 + ‖x‖) ^ (k * n) := by
        rw [hD, mul_pow, ← pow_mul]; ring

namespace ClassicalAnalysis

variable {ν : ℝ}

/-- **`Λ_ν⁽ⁿ⁾ = (−1/4)ⁿ Λ_{ν+n}`**. -/
theorem iteratedDeriv_normalizedBessel (hν : -1 < ν) (n : ℕ) :
    iteratedDeriv n (normalizedBessel ν) =
      fun u => (-(1 / 4 : ℝ)) ^ n * normalizedBessel (ν + n) u := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [iteratedDeriv_succ, ih]
    funext u
    rw [((hasDerivAt_normalizedBessel (ν := ν + n) (by linarith) u).const_mul _).deriv]
    push_cast
    rw [← add_assoc, pow_succ]
    ring

/-- The energy `Λ_ν(u)² + (u/4) Λ_{ν+1}(u)²` has derivative `−((2ν + 1)/4) Λ_{ν+1}(u)²`. -/
theorem hasDerivAt_normalizedBesselEnergy (hν : -1 < ν) (u : ℝ) :
    HasDerivAt (fun u => normalizedBessel ν u ^ 2 + u / 4 * normalizedBessel (ν + 1) u ^ 2)
      (-((2 * ν + 1) / 4) * normalizedBessel (ν + 1) u ^ 2) u := by
  have hA := hasDerivAt_normalizedBessel hν u
  have hB := hasDerivAt_normalizedBessel (ν := ν + 1) (by linarith) u
  rw [show ν + 1 + 1 = ν + 2 by ring] at hB
  have hC : HasDerivAt (fun u : ℝ => u / 4) (1 / 4) u := (hasDerivAt_id' u).div_const 4
  have h := (hA.pow 2).add (hC.mul (hB.pow 2))
  have hrec := normalizedBessel_recurrence hν u
  refine h.congr_deriv ?_
  norm_num
  linear_combination normalizedBessel (ν + 1) u / 2 * hrec

/-- **The energy bound**: `(Γ(ν + 1) Λ_ν(u))² + (u/4)(Γ(ν + 1) Λ_{ν+1}(u))² ≤ 1` for `ν ≥ −1/2`
and `u ≥ 0`. -/
theorem normalizedBessel_energy_le (hν : -1 / 2 ≤ ν) {u : ℝ} (hu : 0 ≤ u) :
    (Gamma (ν + 1) * normalizedBessel ν u) ^ 2 +
      u / 4 * (Gamma (ν + 1) * normalizedBessel (ν + 1) u) ^ 2 ≤ 1 := by
  have hν' : -1 < ν := by linarith
  have hG := Gamma_pos_of_pos (by linarith : (0 : ℝ) < ν + 1)
  have hanti : Antitone
      (fun u => normalizedBessel ν u ^ 2 + u / 4 * normalizedBessel (ν + 1) u ^ 2) := by
    refine antitone_of_deriv_nonpos
      (fun u => (hasDerivAt_normalizedBesselEnergy hν' u).differentiableAt) fun u => ?_
    rw [(hasDerivAt_normalizedBesselEnergy hν' u).deriv]
    have : 0 ≤ (2 * ν + 1) / 4 := by linarith
    have := sq_nonneg (normalizedBessel (ν + 1) u)
    nlinarith
  have h := hanti hu
  simp only [normalizedBessel_zero hν', zero_div, zero_mul, add_zero] at h
  calc (Gamma (ν + 1) * normalizedBessel ν u) ^ 2 +
        u / 4 * (Gamma (ν + 1) * normalizedBessel (ν + 1) u) ^ 2
      = Gamma (ν + 1) ^ 2 *
          (normalizedBessel ν u ^ 2 + u / 4 * normalizedBessel (ν + 1) u ^ 2) := by ring
    _ ≤ Gamma (ν + 1) ^ 2 * (Gamma (ν + 1))⁻¹ ^ 2 := by gcongr
    _ = 1 := by field_simp

/-- `|Γ(ν + 1) Λ_ν(u)| ≤ 1` for `ν ≥ −1/2` and `u ≥ 0`. -/
theorem abs_gamma_mul_normalizedBessel_le_one (hν : -1 / 2 ≤ ν) {u : ℝ} (hu : 0 ≤ u) :
    |Gamma (ν + 1) * normalizedBessel ν u| ≤ 1 := by
  have h := normalizedBessel_energy_le hν hu
  have : 0 ≤ u / 4 * (Gamma (ν + 1) * normalizedBessel (ν + 1) u) ^ 2 := by positivity
  exact (sq_le_one_iff_abs_le_one _).1 (by linarith)

/-- `√u |Γ(ν + 1) Λ_{ν+1}(u)| ≤ 2` for `ν ≥ −1/2` and `u ≥ 0`. -/
theorem sqrt_mul_abs_gamma_mul_normalizedBessel_succ_le (hν : -1 / 2 ≤ ν) {u : ℝ} (hu : 0 ≤ u) :
    √u * |Gamma (ν + 1) * normalizedBessel (ν + 1) u| ≤ 2 := by
  have h := normalizedBessel_energy_le hν hu
  have : 0 ≤ (Gamma (ν + 1) * normalizedBessel ν u) ^ 2 := sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hu, show (2 : ℝ) = √(2 ^ 2) by simp]
  exact Real.sqrt_le_sqrt (by linarith)

/-- `|Λ_ν(u)| ≤ 1/Γ(ν + 1)` for `ν ≥ −1/2` and `u ≥ 0`. -/
theorem abs_normalizedBessel_le_inv_gamma (hν : -1 / 2 ≤ ν) {u : ℝ} (hu : 0 ≤ u) :
    |normalizedBessel ν u| ≤ (Gamma (ν + 1))⁻¹ := by
  have hG := Gamma_pos_of_pos (by linarith : (0 : ℝ) < ν + 1)
  have h := abs_gamma_mul_normalizedBessel_le_one hν hu
  rw [abs_mul, abs_of_pos hG] at h
  rw [← one_div, le_div_iff₀ hG, mul_comm]
  exact h

/-- `|Λ_ν⁽ⁿ⁾(u)| ≤ 4⁻ⁿ/Γ(ν + n + 1)` for `ν ≥ −1/2` and `u ≥ 0`. -/
theorem abs_iteratedDeriv_normalizedBessel_le (hν : -1 / 2 ≤ ν) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |iteratedDeriv n (normalizedBessel ν) u| ≤ (1 / 4 : ℝ) ^ n * (Gamma (ν + n + 1))⁻¹ := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [iteratedDeriv_normalizedBessel (by linarith) n, abs_mul, abs_pow, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  gcongr
  exact abs_normalizedBessel_le_inv_gamma (by linarith) hu

/-- `Γ(j + 1/2) j! 4^j = Γ(1/2) (2j)!`. -/
theorem gamma_add_half_mul_factorial_mul_four_pow (j : ℕ) :
    Gamma (j + 1 / 2) * j.factorial * 4 ^ j = Gamma (1 / 2) * (2 * j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℝ) + 1 / 2 = (j + 1 / 2) + 1 by push_cast; ring,
      Gamma_add_one (by positivity), show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
      Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    linear_combination (((j : ℝ) + 1 / 2) * (j + 1) * 4) * ih

/-- `Γ(j + 3/2) j! 4^j = Γ(3/2) (2j + 1)!`. -/
theorem gamma_add_three_halves_mul_factorial_mul_four_pow (j : ℕ) :
    Gamma (j + 3 / 2) * j.factorial * 4 ^ j = Gamma (3 / 2) * (2 * j + 1).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show ((j + 1 : ℕ) : ℝ) + 3 / 2 = (j + 3 / 2) + 1 by push_cast; ring,
      Gamma_add_one (by positivity), show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring,
      Nat.factorial_succ (2 * j + 1 + 1), Nat.factorial_succ (2 * j + 1), Nat.factorial_succ j]
    push_cast
    linear_combination (((j : ℝ) + 3 / 2) * (j + 1) * 4) * ih

/-- **`Γ(1/2) Λ_{−1/2}(z²) = cos z`**. -/
theorem gamma_mul_normalizedBessel_neg_half_sq (z : ℝ) :
    Gamma (1 / 2) * normalizedBessel (-1 / 2) (z ^ 2) = Real.cos z := by
  have h := (hasSum_normalizedBessel (ν := -1 / 2) (by norm_num) (z ^ 2)).mul_left (Gamma (1 / 2))
  refine h.unique ((Real.hasSum_cos z).congr_fun fun j => ?_)
  have hG : 0 < Gamma (j + 1 / 2) := Gamma_pos_of_pos (by positivity)
  have hf : (0 : ℝ) < j.factorial := by positivity
  have hid := gamma_add_half_mul_factorial_mul_four_pow j
  have hf2 : ((2 * j).factorial : ℝ) = Gamma (j + 1 / 2) * j.factorial * 4 ^ j / Gamma (1 / 2) := by
    rw [hid]; field_simp [(Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']
  have hG2 : (0 : ℝ) < Gamma (1 / 2) := Gamma_pos_of_pos (by norm_num)
  rw [normalizedBesselCoeff, show (j : ℝ) + -1 / 2 + 1 = j + 1 / 2 by ring, hf2, ← pow_mul,
    neg_pow, div_pow, one_pow]
  field_simp

/-- **`z Γ(3/2) Λ_{1/2}(z²) = sin z`**. -/
theorem mul_gamma_mul_normalizedBessel_half_sq (z : ℝ) :
    z * (Gamma (3 / 2) * normalizedBessel (1 / 2) (z ^ 2)) = Real.sin z := by
  have h := ((hasSum_normalizedBessel (ν := 1 / 2) (by norm_num) (z ^ 2)).mul_left
    (Gamma (3 / 2))).mul_left z
  refine h.unique ((Real.hasSum_sin z).congr_fun fun j => ?_)
  have hG : 0 < Gamma (j + 3 / 2) := Gamma_pos_of_pos (by positivity)
  have hf : (0 : ℝ) < j.factorial := by positivity
  have hid := gamma_add_three_halves_mul_factorial_mul_four_pow j
  have hG2 : (0 : ℝ) < Gamma (3 / 2) := Gamma_pos_of_pos (by norm_num)
  have hf2 : ((2 * j + 1).factorial : ℝ) =
      Gamma (j + 3 / 2) * j.factorial * 4 ^ j / Gamma (3 / 2) := by
    rw [hid]; field_simp
  rw [normalizedBesselCoeff, show (j : ℝ) + 1 / 2 + 1 = j + 3 / 2 by ring, hf2, ← pow_mul,
    pow_succ, neg_pow, div_pow, one_pow]
  field_simp

/-- `sinc z · z = sin z`. -/
theorem sinc_mul_self (z : ℝ) : Real.sinc z * z = Real.sin z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [Real.sinc_of_ne_zero hz]; field_simp

/-- **The odd part of the exponential series**: `∑_ℓ (−1)^ℓ z^{2ℓ}/(2ℓ + 1)! = sinc z`. -/
theorem hasSum_sinc (z : ℝ) :
    HasSum (fun ℓ : ℕ => (-1) ^ ℓ * z ^ (2 * ℓ) / (2 * ℓ + 1).factorial) (Real.sinc z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Real.sinc_zero]
    have : (fun ℓ : ℕ => (-1 : ℝ) ^ ℓ * (0 : ℝ) ^ (2 * ℓ) / (2 * ℓ + 1).factorial) =
        fun ℓ => if ℓ = 0 then 1 else 0 := by
      funext ℓ
      rcases ℓ with _ | ℓ
      · simp
      · simp [Nat.mul_succ, pow_succ]
    rw [this]; exact hasSum_ite_eq 0 1
  · have h := (Real.hasSum_sin z).div_const z
    rw [Real.sinc_of_ne_zero hz]
    refine h.congr_fun fun ℓ => ?_
    rw [pow_succ]; field_simp

/-- **`J_ν′ = J_{ν−1} − (ν/z) J_ν`** for `J_ν(z) = (z/2)^ν Λ_ν(z²)`, `ν > 0`, `z > 0`. -/
theorem hasDerivAt_rpow_mul_normalizedBessel (hν : 0 < ν) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun z => (z / 2) ^ ν * normalizedBessel ν (z ^ 2))
      ((z / 2) ^ (ν - 1) * normalizedBessel (ν - 1) (z ^ 2) -
        ν / z * ((z / 2) ^ ν * normalizedBessel ν (z ^ 2))) z := by
  have h1 := ((hasDerivAt_id z).div_const 2).rpow_const (p := ν) (Or.inl (by simp [hz.ne']))
  have h2 := (hasDerivAt_normalizedBessel (by linarith : -1 < ν) (z ^ 2)).comp z
    (hasDerivAt_pow 2 z)
  have hrec := normalizedBessel_recurrence (ν := ν - 1) (by linarith) (z ^ 2)
  rw [show ν - 1 + 1 = ν by ring, show ν - 1 + 2 = ν + 1 by ring] at hrec
  have hw : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
  refine (h1.mul h2).congr_deriv ?_
  simp only [id, Function.comp_apply]
  norm_num
  rw [← hrec, hw]
  field_simp
  ring

/-- **`J_{ν−1} − (2ν/z) J_ν = −J_{ν+1}`** for `J_ν(z) = (z/2)^ν Λ_ν(z²)`, `ν > 0`, `z > 0`. -/
theorem rpow_mul_normalizedBessel_recurrence (hν : 0 < ν) {z : ℝ} (hz : 0 < z) :
    (z / 2) ^ (ν - 1) * normalizedBessel (ν - 1) (z ^ 2) -
        2 * ν / z * ((z / 2) ^ ν * normalizedBessel ν (z ^ 2)) =
      -((z / 2) ^ (ν + 1) * normalizedBessel (ν + 1) (z ^ 2)) := by
  have hrec := normalizedBessel_recurrence (ν := ν - 1) (by linarith) (z ^ 2)
  rw [show ν - 1 + 1 = ν by ring, show ν - 1 + 2 = ν + 1 by ring] at hrec
  have hw : (z / 2) ^ ν = (z / 2) ^ (ν - 1) * (z / 2) := by
    rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
  rw [← hrec, Real.rpow_add_one (by positivity), hw]
  field_simp
  ring

/-- `x ↦ Λ_ν(q(x))` has temperate growth for `ν ≥ −1/2` and `q ≥ 0` of temperate growth. -/
theorem hasTemperateGrowth_normalizedBessel_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hν : -1 / 2 ≤ ν) {q : E → ℝ} (hq : q.HasTemperateGrowth)
    (hq0 : ∀ x, 0 ≤ q x) : (fun x => normalizedBessel ν (q x)).HasTemperateGrowth :=
  hq.comp_of_iteratedDeriv_bounded hq0
    ((contDiff_normalizedBessel (by linarith)).of_le le_top) fun n =>
    ⟨(1 / 4 : ℝ) ^ n * (Gamma (ν + n + 1))⁻¹, fun _ hu =>
      abs_iteratedDeriv_normalizedBessel_le hν n hu⟩

/-- `(−1/4)ⁿ (−1)ⁿ = 1/4ⁿ`. -/
theorem neg_quarter_pow_mul_neg_one_pow (n : ℕ) :
    (-(1 / 4 : ℝ)) ^ n * (-1) ^ n = 1 / 4 ^ n := by
  rw [← mul_pow]; norm_num [div_pow]

end ClassicalAnalysis
