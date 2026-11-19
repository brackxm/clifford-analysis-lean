/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HarmonicOscillator
public import ClassicalAnalysis.Operator.DiagonalCompact
public import Mathlib.Analysis.PSeries

/-!
# The harmonic oscillator has compact resolvent

For the harmonic oscillator `H = −d²/dy² + y²` of `ClassicalAnalysis/Gaussian/HarmonicOscillator.lean`, with
eigenvalues `2k + 1` on the lines `ℝ hₖ`:

* `isCompactOperator_oscillatorResolvent` — **`(H − λ)⁻¹` is compact** for `λ < 1`, since
  `1/(2k + 1 − λ) → 0` (`ClassicalAnalysis/Operator/DiagonalCompact.lean`);
* `isCompactOperator_oscillatorSemigroup` — **`e^{−tH}` is compact** for `t > 0`;
* `oscillatorResolvent_hermiteLpR`, `summable_norm_sq_oscillatorResolvent` — `(H − λ)⁻¹ hₖ =
  hₖ/(2k + 1 − λ)`, and `∑ₖ ‖(H − λ)⁻¹ hₖ‖²/‖hₖ‖² < ∞`: **the resolvent is Hilbert–Schmidt**;
* `hasSum_inner_oscillatorSemigroup` — **the trace of `e^{−tH}`**:
  `∑ₖ ⟪e^{−tH} hₖ, hₖ⟫/‖hₖ‖² = ∑ₖ e^{−(2k + 1)t} = 1/(2 sinh t)` for `t > 0`;
* `norm_oscillatorSemigroup_sub_le` — **the spectral gap**: `‖e^{−tH} x − e^{−t} P₀ x‖ ≤ e^{−3t} ‖x‖`
  for `t ≥ 0`, `P₀` the projection onto the ground state `ℝ h₀`, so `e^{t} e^{−tH} → P₀` in norm
  at the rate `e^{−2t}` of the gap `3 − 1` between the two lowest eigenvalues.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology

namespace ClassicalAnalysis

instance (k : ℕ) : FiniteDimensional ℝ (hermiteLine k) := by
  unfold hermiteLine; infer_instance

theorem tendsto_two_mul_add_one_atTop :
    Tendsto (fun k : ℕ => (2 * k + 1 : ℝ)) cofinite atTop := by
  rw [Nat.cofinite_eq_atTop]
  exact tendsto_atTop_add_const_right _ _
    (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

/-- **The resolvent `(H − λ)⁻¹` is a compact operator** for `λ < 1`. -/
theorem isCompactOperator_oscillatorResolvent {lam : ℝ} (hl : lam < 1) :
    IsCompactOperator (oscillatorResolvent lam) := by
  refine isCompactOperator_diagonalCalc hermiteLine_isHilbertSum _
    (abs_oscillatorResolventMultiplier_le hl) ?_
  have h := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ (-lam) tendsto_two_mul_add_one_atTop)
  refine h.congr fun k => ?_
  simp [oscillatorResolventMultiplier, sub_eq_add_neg]

/-- **The semigroup `e^{−tH}` is a compact operator** for `t > 0`. -/
theorem isCompactOperator_oscillatorSemigroup {t : ℝ} (ht : 0 < t) :
    IsCompactOperator (oscillatorSemigroup t) := by
  refine isCompactOperator_diagonalCalc hermiteLine_isHilbertSum _
    (abs_oscillatorHeatMultiplier_le ht.le) ?_
  have h := Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (tendsto_two_mul_add_one_atTop.const_mul_atTop ht))
  refine h.congr fun k => ?_
  simp [oscillatorHeatMultiplier]

/-- **`(H − λ)⁻¹ hₖ = hₖ/(2k + 1 − λ)`** for `λ < 1`. -/
theorem oscillatorResolvent_hermiteLpR {lam : ℝ} (hl : lam < 1) (k : ℕ) :
    oscillatorResolvent lam (hermiteLpR k) = (2 * k + 1 - lam)⁻¹ • hermiteLpR k := by
  refine eq_of_starProjection_eq hermiteLine_isHilbertSum fun j => ?_
  rw [oscillatorResolvent, starProjection_diagonalCalc hermiteLine_isHilbertSum _
    (abs_oscillatorResolventMultiplier_le hl), map_smul]
  by_cases hjk : j = k
  · subst hjk
    rw [Submodule.starProjection_eq_self_iff.2 (hermiteLpR_mem_hermiteLine j),
      oscillatorResolventMultiplier, max_eq_left (by have := Nat.cast_nonneg (α := ℝ) j; linarith)]
  · rw [starProjection_eq_zero_of_mem hermiteLine_isHilbertSum.OrthogonalFamily (Ne.symm hjk)
      (hermiteLpR_mem_hermiteLine k), smul_zero, smul_zero]

theorem hermiteLpR_ne_zero (k : ℕ) : hermiteLpR k ≠ 0 := by
  intro h
  have := inner_hermiteLpR k k
  rw [h, inner_zero_left, ite_eq_left rfl] at this
  have : 0 < √π * 2 ^ k * k.factorial := by positivity
  linarith

/-- **The resolvent is Hilbert–Schmidt**: `∑ₖ ‖(H − λ)⁻¹ êₖ‖² < ∞` for the orthonormal basis
`êₖ = hₖ/‖hₖ‖`, `λ < 1`; the terms are `1/(2k + 1 − λ)²`. -/
theorem summable_norm_sq_oscillatorResolvent {lam : ℝ} (hl : lam < 1) :
    Summable fun k : ℕ => ‖oscillatorResolvent lam (hermiteLpR k)‖ ^ 2 / ‖hermiteLpR k‖ ^ 2 := by
  set c := min 1 (1 - lam)
  have hc : 0 < c := lt_min one_pos (by linarith)
  have hk : ∀ k : ℕ, c * (k + 1) ≤ 2 * k + 1 - lam := fun k => by
    have h1 : c ≤ 1 := min_le_left _ _
    have h2 : c ≤ 1 - lam := min_le_right _ _
    have hk0 := Nat.cast_nonneg (α := ℝ) k
    calc c * (k + 1) = c * k + c := by ring
      _ ≤ 2 * k + (1 - lam) := add_le_add (mul_le_mul_of_nonneg_right (h1.trans one_le_two) hk0) h2
      _ = 2 * k + 1 - lam := by ring
  have hs : Summable fun k : ℕ => (c ^ 2)⁻¹ * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine hs.of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  have hpos : 0 < c * (k + 1) := by positivity
  have hne : ‖hermiteLpR k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hermiteLpR_ne_zero k))
  have hnorm : ‖oscillatorResolvent lam (hermiteLpR k)‖ ^ 2 / ‖hermiteLpR k‖ ^ 2 =
      ((2 * k + 1 - lam) ^ 2)⁻¹ := by
    rw [oscillatorResolvent_hermiteLpR hl, norm_smul, mul_pow, mul_div_assoc, div_self hne,
      mul_one, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs]
  rw [hnorm]
  calc ((2 * k + 1 - lam) ^ 2)⁻¹ ≤ ((c * (k + 1)) ^ 2)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_left₀ hpos.le (hk k) 2)
    _ = (c ^ 2)⁻¹ * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
        rw [mul_pow, mul_inv, one_div]; push_cast; rfl

/-- `∑ₖ e^{−(2k + 1)t} = 1/(2 sinh t)` for `t > 0`. -/
theorem hasSum_exp_neg_two_mul_add_one {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ => Real.exp (-((2 * k + 1) * t))) (2 * Real.sinh t)⁻¹ := by
  have hq : Real.exp (-(2 * t)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left (Real.exp (-t))
  have hne : 1 - Real.exp (-(2 * t)) ≠ 0 := by linarith
  convert h using 1
  · funext k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  · rw [Real.sinh_eq, show -(2 * t) = -t + -t by ring, Real.exp_add]
    have he := Real.exp_pos t
    have hem : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    have h1 : Real.exp (-t) < Real.exp t := Real.exp_lt_exp.2 (by linarith)
    have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    field_simp
    have h3 : 1 - Real.exp (-t) ^ 2 ≠ 0 := by nlinarith [Real.exp_pos (-t)]
    rw [eq_div_iff h3]
    linear_combination (-1 : ℝ) * hem

/-- **The trace of `e^{−tH}`**: `∑ₖ ⟪e^{−tH} êₖ, êₖ⟫ = 1/(2 sinh t)` for the orthonormal basis
`êₖ = hₖ/‖hₖ‖`, `t > 0` — `e^{−tH}` is trace class. -/
theorem hasSum_inner_oscillatorSemigroup {t : ℝ} (ht : 0 < t) :
    HasSum (fun k : ℕ =>
      inner ℝ (oscillatorSemigroup t (hermiteLpR k)) (hermiteLpR k) / ‖hermiteLpR k‖ ^ 2)
      (2 * Real.sinh t)⁻¹ := by
  refine (hasSum_exp_neg_two_mul_add_one ht).congr_fun fun k => ?_
  rw [oscillatorSemigroup_hermiteLpR ht.le, inner_smul_left, real_inner_self_eq_norm_sq,
    conj_trivial, mul_div_assoc,
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 (hermiteLpR_ne_zero k))), mul_one]

/-- The multiplier of `e^{−tH} − e^{−t} P₀`: zero on the ground state, `e^{−tλ}` above it. -/
def oscillatorGapMultiplier (t lam : ℝ) : ℝ := if lam ≤ 1 then 0 else Real.exp (-(t * max lam 3))

theorem abs_oscillatorGapMultiplier_le {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    |oscillatorGapMultiplier t lam| ≤ Real.exp (-(3 * t)) := by
  rw [oscillatorGapMultiplier]
  split_ifs
  · simpa using (Real.exp_pos _).le
  · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) ht

/-- **The spectral gap**: `‖e^{−tH} x − e^{−t} P₀ x‖ ≤ e^{−3t} ‖x‖` for `t ≥ 0`, `P₀` the orthogonal
projection onto the ground state `ℝ h₀`. -/
theorem norm_oscillatorSemigroup_sub_le {t : ℝ} (ht : 0 ≤ t) (x : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖oscillatorSemigroup t x - Real.exp (-t) • (hermiteLine 0).starProjection x‖ ≤
      Real.exp (-(3 * t)) * ‖x‖ := by
  have heq : oscillatorSemigroup t x - Real.exp (-t) • (hermiteLine 0).starProjection x =
      diagonalCalc hermiteLine (fun k : ℕ => (2 * k + 1 : ℝ)) (oscillatorGapMultiplier t) x :=
    eq_of_starProjection_eq hermiteLine_isHilbertSum fun j => by
      rw [map_sub, map_smul, oscillatorSemigroup, starProjection_diagonalCalc hermiteLine_isHilbertSum _
        (abs_oscillatorHeatMultiplier_le ht), starProjection_diagonalCalc hermiteLine_isHilbertSum _
        (abs_oscillatorGapMultiplier_le ht), oscillatorHeatMultiplier, oscillatorGapMultiplier]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
        simp
      · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
        rw [starProjection_eq_zero_of_mem hermiteLine_isHilbertSum.OrthogonalFamily
          (Nat.pos_iff_ne_zero.1 hj).symm (Submodule.starProjection_apply_mem _ _), smul_zero,
          sub_zero, ite_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
  rw [heq]
  exact norm_diagonalCalc_le hermiteLine_isHilbertSum _ (abs_oscillatorGapMultiplier_le ht) x

end ClassicalAnalysis
