/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.GegenbauerMomentUniqueness
public import ClassicalAnalysis.SpecialFunctions.BesselGegenbauerSeries
public import ClassicalAnalysis.SpecialFunctions.GegenbauerExponentialIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# The Chebyshev expansion of `cos(z√(1 − w²))`

Clifford-free.  [DBDS11, Theorem 4.2 at `m = 2`].  From Gegenbauer's integral in the Chebyshev
case, `∫_{−1}^{1} e^{izx} (1 − x²)^{−1/2} T_j(x) dx = π J_j(z) iʲ`
(`integral_cexp_mul_chebyshev_T`), the orthogonality of the `T_j` and the moment uniqueness of
`ClassicalAnalysis/SpecialFunctions/GegenbauerMomentUniqueness.lean`:

`cos(zx) = J₀(z) + 2 ∑_{q ≥ 1} (−1)^q J_{2q}(z) T_{2q}(x)`, `|x| ≤ 1`
(`hasSum_cos_mul_chebyshevT`),

and at `x = √(1 − w²)`, by `T_{2q}(√(1 − w²)) = (−1)^q T_{2q}(w)`,

`cos(z√(1 − w²)) = J₀(z) + 2 ∑_{q ≥ 1} J_{2q}(z) T_{2q}(w)
  = ∑_{k even} J_k(z) (U_k(w) − U_{k−2}(w))`  (`hasSum_cos_mul_sqrt_chebyshevU`),

and `J̃_{−1/2}(z√(1 − w²)) = √(2/π) cos(z√(1 − w²))` (`hasSum_besselRatio_neg_half`): the paper's
`f̂^0_2` expansion, through `Γ(λ)(k + λ) C_k^λ → 2T_k` (`k ≥ 1`), `→ 1` (`k = 0`).

## Main results

* `hasSum_cos_mul_chebyshevT` — the Chebyshev series of `cos(zx)` on `[−1, 1]`.
* `chebyshevT_eval_sqrt_one_sub_sq` — `T_{2q}(√(1 − w²)) = (−1)^q T_{2q}(w)`.
* `two_mul_chebyshevT_eq_U_sub_U` — `2T_k = U_k − U_{k−2}`, `k ≥ 2`.
* `hasSum_cos_mul_sqrt_chebyshevU`,
  `hasSum_besselRatio_neg_half` — the expansions of `cos(z√(1 − w²))` and `J̃_{−1/2}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Polynomial Topology
open scoped Nat

namespace ClassicalAnalysis

/-- The coefficients `ε_k Re(iᵏ)` of the Chebyshev series of `cos(zx)`: `1` at `k = 0`,
`2(−1)^{k/2}` at even `k ≥ 2`, `0` at odd `k`. -/
def chebyshevCosCoeff (k : ℕ) : ℝ := if Even k then (if k = 0 then 1 else 2) * (-1) ^ (k / 2) else 0

private theorem abs_chebyshevCosCoeff_le (k : ℕ) : |chebyshevCosCoeff k| ≤ 2 := by
  unfold chebyshevCosCoeff
  split_ifs <;> simp [abs_mul]

private theorem weight_eq {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    (1 - x ^ 2) ^ (-(1 / 2) : ℝ) = (√(1 - x ^ 2))⁻¹ := by
  have h0 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  rw [rpow_neg h0, Real.sqrt_eq_rpow]

/-- **Orthogonality of the `T_k`** for the weight `(1 − x²)^{−1/2}`. -/
private theorem integral_chebyshevT_mul_chebyshevT (k j : ℕ) :
    ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval x * (Chebyshev.T ℝ j).eval x *
        (1 - x ^ 2) ^ (-(1 / 2) : ℝ) =
      if k = j then (if j = 0 then π else π / 2) else 0 := by
  have e : ∫ x in (-1 : ℝ)..1, (Chebyshev.T ℝ k).eval x * (Chebyshev.T ℝ j).eval x *
      (1 - x ^ 2) ^ (-(1 / 2) : ℝ) =
      ∫ x, (Chebyshev.T ℝ k).eval x * (Chebyshev.T ℝ j).eval x ∂Chebyshev.measureT := by
    rw [Chebyshev.integral_measureT]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le (by norm_num)] at hx
    simp only [weight_eq hx, Real.sqrt_inv]
  rw [e]
  split_ifs with h1 h2
  · subst h1; subst h2; exact Chebyshev.integral_eval_T_real_mul_self_measureT_zero
  · subst h1; exact Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero h2
  · exact Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne h1

private theorem abs_chebyshevT_le {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (k : ℕ) :
    |(Chebyshev.T ℝ k).eval x| ≤ 1 :=
  Chebyshev.abs_eval_T_real_le_one k (abs_le.2 hx)

private theorem re_I_pow (j : ℕ) :
    (Complex.I ^ j).re = if Even j then (-1) ^ (j / 2) else 0 := by
  rcases Nat.even_or_odd j with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [ite_eq_left (show Even (q + q) from ⟨q, rfl⟩), show q + q = 2 * q by ring, pow_mul,
      Complex.I_sq, show 2 * q / 2 = q by omega]
    norm_cast
  · rw [ite_eq_right (show ¬Even (2 * q + 1) from Nat.not_even_iff_odd.2 ⟨q, rfl⟩), pow_succ,
      pow_mul, Complex.I_sq, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub,
      neg_eq_zero, show ((-1 : ℂ) ^ q) = (((-1 : ℝ) ^ q : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_im, zero_mul]

/-- The real moments of `cos(zx)` against `T_j (1 − x²)^{−1/2}`: `π J_j(z) Re(iʲ)`. -/
private theorem integral_cos_mul_chebyshevT {z : ℝ} (hz : 0 < z) (j : ℕ) :
    ∫ x in (-1 : ℝ)..1, Real.cos (z * x) * (Chebyshev.T ℝ j).eval x *
        (1 - x ^ 2) ^ (-(1 / 2) : ℝ) =
      π * besselJ j z * (if Even j then (-1) ^ (j / 2) else 0) := by
  have h := integral_cexp_mul_chebyshev_T j hz
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * z * x) *
      (((1 - x ^ 2) ^ (-(1 / 2) : ℝ) * (Chebyshev.T ℝ j).eval x : ℝ) : ℂ)) volume (-1) 1 := by
    have hg := intervalIntegrable_gegenbauerIntegrand (μ := 0) (by norm_num) (Chebyshev.T ℝ j)
    rw [show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num] at hg
    have hg' : IntervalIntegrable (fun x : ℝ =>
        (((1 - x ^ 2) ^ (-(1 / 2) : ℝ) * (Chebyshev.T ℝ j).eval x : ℝ) : ℂ)) volume (-1) 1 :=
      ⟨hg.1.ofReal, hg.2.ofReal⟩
    exact hg'.continuousOn_mul (by fun_prop)
  have hre := congrArg Complex.re h
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint] at hre
  simp only [Complex.reCLM_apply] at hre
  rw [Complex.re_ofReal_mul, re_I_pow] at hre
  rw [← hre]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [Complex.re_mul_ofReal, show Complex.I * (z : ℂ) * (x : ℂ) = ((z * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re]
  ring

/-- **The Chebyshev series of `cos(zx)`**: for `z > 0` and `|x| ≤ 1`,
`cos(zx) = J₀(z) + 2 ∑_{q ≥ 1} (−1)^q J_{2q}(z) T_{2q}(x)`. -/
theorem hasSum_cos_mul_chebyshevT {z x : ℝ} (hz : 0 < z) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => chebyshevCosCoeff k * besselJ k z * (Chebyshev.T ℝ k).eval x)
      (Real.cos (z * x)) := by
  set f : ℕ → ℝ → ℝ := fun k x => chebyshevCosCoeff k * besselJ k z * (Chebyshev.T ℝ k).eval x
  have hMs : Summable fun k : ℕ => 2 * 1 ^ k * |besselJ (k + 0) z| :=
    summable_mul_pow_mul_abs_besselJ le_rfl hz 2 zero_le_one
  have hM : ∀ k, ∀ x ∈ Icc (-1 : ℝ) 1, |f k x| ≤ 2 * 1 ^ k * |besselJ (k + 0) z| := by
    intro k x hx
    simp only [f, abs_mul, one_pow, mul_one, add_zero]
    have := abs_chebyshevT_le hx k
    have h2 := abs_chebyshevCosCoeff_le k
    calc |chebyshevCosCoeff k| * |besselJ k z| * |(Chebyshev.T ℝ k).eval x|
        ≤ 2 * |besselJ k z| * 1 := by gcongr
      _ = _ := by ring
  have hsum : ∀ x ∈ Icc (-1 : ℝ) 1, Summable fun k => f k x := fun x hx =>
    Summable.of_norm_bounded hMs fun k => by rw [Real.norm_eq_abs]; exact hM k x hx
  set F : ℝ → ℝ := fun x => Real.cos (z * x) - ∑' k, f k x
  have hcont : ContinuousOn (fun x => ∑' k, f k x) (Icc (-1) 1) :=
    continuousOn_tsum (fun k => by simp only [f]; fun_prop) hMs
      fun k x hx => by rw [Real.norm_eq_abs]; exact hM k x hx
  have hFc : ContinuousOn F (Icc (-1) 1) := (by fun_prop : Continuous fun x => Real.cos (z * x))
    |>.continuousOn.sub hcont
  have hW : IntervalIntegrable (fun x : ℝ => (1 - x ^ 2) ^ (-(1 / 2) : ℝ)) volume (-1) 1 :=
    intervalIntegrable_gegenbauerWeight (by norm_num)
  -- the moments of the series
  have hser : ∀ j : ℕ, ∫ x in (-1 : ℝ)..1, (∑' k, f k x) * ((Chebyshev.T ℝ j).eval x *
      (1 - x ^ 2) ^ (-(1 / 2) : ℝ)) = π * besselJ j z * (if Even j then (-1) ^ (j / 2) else 0) := by
    intro j
    have hG : IntervalIntegrable (fun x : ℝ => (Chebyshev.T ℝ j).eval x *
        (1 - x ^ 2) ^ (-(1 / 2) : ℝ)) volume (-1) 1 :=
      hW.continuousOn_mul (Polynomial.continuous _).continuousOn
    have h := hasSum_integral_mul_of_norm_le (f := f) (fun k => by simp only [f]; fun_prop) hM hMs
      (fun x hx => (hsum x hx).hasSum) hG
    refine h.unique ?_
    have e : ∀ k, ∫ x in (-1 : ℝ)..1, f k x * ((Chebyshev.T ℝ j).eval x *
        (1 - x ^ 2) ^ (-(1 / 2) : ℝ)) = chebyshevCosCoeff k * besselJ k z *
          (if k = j then (if j = 0 then π else π / 2) else 0) := by
      intro k
      rw [← integral_chebyshevT_mul_chebyshevT k j, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [f]; ring
    simp_rw [e]
    have : (fun k => chebyshevCosCoeff k * besselJ k z *
        (if k = j then (if j = 0 then π else π / 2) else 0)) =
        fun k => if k = j then chebyshevCosCoeff j * besselJ j z *
          (if j = 0 then π else π / 2) else 0 := by
      funext k; split_ifs with h <;> simp_all
    rw [this]
    convert hasSum_ite_eq j _ using 1
    unfold chebyshevCosCoeff
    split_ifs <;> simp_all <;> ring
  have hzero := eq_zero_of_forall_integral_mul_eval_mul_eq_zero hW (fun t ht => ?_) ?_ hFc ?_ x hx
  · simp only [F] at hzero
    rw [sub_eq_zero] at hzero
    rw [hzero]; exact (hsum x hx).hasSum
  · exact rpow_pos_of_pos (by nlinarith [ht.1, ht.2]) _
  · intro t ht
    have h0 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
      (Or.inl h0.ne')).continuousWithinAt
  · -- every polynomial moment vanishes: the `T_j` span `ℝ[X]`
    have hspan : Submodule.span ℝ (Set.range (Chebyshev.chebyshevTSequence ℝ)) = ⊤ :=
      Polynomial.Sequence.span _ fun i =>
        (leadingCoeff_ne_zero.2 ((Chebyshev.chebyshevTSequence ℝ).ne_zero i)).isUnit
    have hint : ∀ p : ℝ[X], IntervalIntegrable
        (fun t => F t * p.eval t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ)) volume (-1) 1 := fun p => by
      have hFp : ContinuousOn (fun t => F t * p.eval t) (uIcc (-1) 1) := by
        rw [uIcc_of_le (by norm_num)]; exact hFc.mul p.continuous.continuousOn
      exact hW.continuousOn_mul hFp
    intro p
    have hp : p ∈ Submodule.span ℝ (Set.range (Chebyshev.chebyshevTSequence ℝ)) := by
      rw [hspan]; trivial
    induction hp using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      change ∫ t in (-1 : ℝ)..1, F t * (Chebyshev.T ℝ j).eval t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) = 0
      have hG : IntervalIntegrable (fun x : ℝ => (Chebyshev.T ℝ j).eval x *
          (1 - x ^ 2) ^ (-(1 / 2) : ℝ)) volume (-1) 1 :=
        hW.continuousOn_mul (Polynomial.continuous _).continuousOn
      have hi1 : IntervalIntegrable (fun x => Real.cos (z * x) * ((Chebyshev.T ℝ j).eval x *
          (1 - x ^ 2) ^ (-(1 / 2) : ℝ))) volume (-1) 1 :=
        hG.continuousOn_mul (by fun_prop)
      have hi2 : IntervalIntegrable (fun x => (∑' k, f k x) * ((Chebyshev.T ℝ j).eval x *
          (1 - x ^ 2) ^ (-(1 / 2) : ℝ))) volume (-1) 1 := by
        refine hG.continuousOn_mul ?_
        rw [uIcc_of_le (by norm_num)]; exact hcont
      have e : ∀ t, F t * (Chebyshev.T ℝ j).eval t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) =
          Real.cos (z * t) * ((Chebyshev.T ℝ j).eval t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ)) -
            (∑' k, f k t) * ((Chebyshev.T ℝ j).eval t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ)) :=
        fun t => by simp only [F]; ring
      simp_rw [e]
      rw [intervalIntegral.integral_sub hi1 hi2, hser j]
      have := integral_cos_mul_chebyshevT hz j
      simp only [← mul_assoc] at this ⊢
      rw [this, sub_self]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [eval_add, mul_add, add_mul]
      rw [intervalIntegral.integral_add (hint x) (hint y), hx, hy, add_zero]
    | smul c x _ hx =>
      simp only [eval_smul, smul_eq_mul]
      have e : ∀ t, F t * (c * x.eval t) * (1 - t ^ 2) ^ (-(1 / 2) : ℝ) =
          c * (F t * x.eval t * (1 - t ^ 2) ^ (-(1 / 2) : ℝ)) := fun t => by ring
      simp_rw [e]
      rw [intervalIntegral.integral_const_mul, hx, mul_zero]

/-- **`T_{2q}(√(1 − w²)) = (−1)^q T_{2q}(w)`** for `|w| ≤ 1`: `T_{2q} = T_q ∘ T_2` and
`T_2(√(1 − w²)) = −T_2(w)`. -/
theorem chebyshevT_eval_sqrt_one_sub_sq {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) (q : ℕ) :
    (Chebyshev.T ℝ ((2 * q : ℕ) : ℤ)).eval √(1 - w ^ 2) =
      (-1) ^ q * (Chebyshev.T ℝ ((2 * q : ℕ) : ℤ)).eval w := by
  have hT : ∀ x : ℝ, (Chebyshev.T ℝ ((2 * q : ℕ) : ℤ)).eval x =
      (Chebyshev.T ℝ (q : ℤ)).eval (2 * x ^ 2 - 1) := by
    intro x
    rw [show ((2 * q : ℕ) : ℤ) = (q : ℤ) * 2 by push_cast; ring, Chebyshev.T_mul, eval_comp,
      Chebyshev.T_two]
    simp
  have h0 : 0 ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  rw [hT, hT, show 2 * √(1 - w ^ 2) ^ 2 - 1 = -(2 * w ^ 2 - 1) by rw [sq_sqrt h0]; ring,
    Chebyshev.T_eval_neg, Int.cast_negOnePow_natCast]

/-- **`2T_k = U_k − U_{k−2}`** for `k ≥ 2`. -/
theorem two_mul_chebyshevT_eq_U_sub_U {k : ℕ} (hk : 2 ≤ k) :
    2 * Chebyshev.T ℝ (k : ℤ) = Chebyshev.U ℝ (k : ℤ) - Chebyshev.U ℝ ((k - 2 : ℕ) : ℤ) := by
  have h1 := Chebyshev.T_eq_U_sub_X_mul_U ℝ (k : ℤ)
  have h2 := Chebyshev.U_add_one ℝ ((k : ℤ) - 1)
  rw [show (k : ℤ) - 1 + 1 = k by ring, show (k : ℤ) - 1 - 1 = ((k - 2 : ℕ) : ℤ) by
    push_cast [Nat.cast_sub hk]; ring] at h2
  rw [h1]
  linear_combination h2

/-- **The Chebyshev series of `cos(z√(1 − w²))`**: for `z > 0` and `|w| ≤ 1`,
`cos(z√(1 − w²)) = J₀(z) + 2 ∑_{q ≥ 1} J_{2q}(z) T_{2q}(w)
  = ∑_{k even} J_k(z) (U_k(w) − U_{k−2}(w))`, `U_{−2} = 0`. -/
theorem hasSum_cos_mul_sqrt_chebyshevU {z w : ℝ} (hz : 0 < z) (hw : w ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => if Even k then besselJ k z * ((Chebyshev.U ℝ (k : ℤ)).eval w -
        if 2 ≤ k then (Chebyshev.U ℝ ((k - 2 : ℕ) : ℤ)).eval w else 0) else 0)
      (Real.cos (z * √(1 - w ^ 2))) := by
  have h0 : 0 ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hx : √(1 - w ^ 2) ∈ Icc (-1 : ℝ) 1 := by
    refine ⟨by linarith [Real.sqrt_nonneg (1 - w ^ 2)], ?_⟩
    rw [Real.sqrt_le_one]; nlinarith
  refine (hasSum_cos_mul_chebyshevT hz hx).congr_fun fun k => ?_
  unfold chebyshevCosCoeff
  rcases Nat.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hE : Even (q + q) := ⟨q, rfl⟩
    rw [ite_eq_left hE, ite_eq_left hE, show q + q = 2 * q by ring,
      chebyshevT_eval_sqrt_one_sub_sq hw q, show 2 * q / 2 = q by omega]
    have hsq : ((-1 : ℝ) ^ q) * (-1) ^ q = 1 := by rw [← mul_pow]; norm_num
    rcases q with _ | q
    · simp
    · rw [ite_eq_right (show ¬(2 * (q + 1) = 0) by omega),
        ite_eq_left (show 2 ≤ 2 * (q + 1) by omega)]
      have h2 := congrArg (eval w) (two_mul_chebyshevT_eq_U_sub_U (k := 2 * (q + 1)) (by omega))
      simp only [eval_mul, eval_sub, eval_ofNat] at h2
      rw [← h2]
      linear_combination (-(besselJ ((2 * (q + 1) : ℕ) : ℝ) z * 2 *
        (Chebyshev.T ℝ ((2 * (q + 1) : ℕ) : ℤ)).eval w)) * hsq
  · have hO : ¬Even (2 * q + 1) := Nat.not_even_iff_odd.2 ⟨q, rfl⟩
    rw [ite_eq_right hO, ite_eq_right hO]
    ring

/-- **The `m = 2` expansion**: `J̃_{−1/2}(z√(1 − w²)) = √(2/π) cos(z√(1 − w²))
= √(2/π) ∑_{k even} J_k(z) (C_k^1(w) − C_{k−2}^1(w))`, the normalized limit
`Γ(λ)(k + λ) C_k^λ → C_k^1 − C_{k−2}^1` (`= 2T_k`, `k ≥ 1`; `= 1`, `k = 0`) of the
Gegenbauer–Bessel series at `λ = 0`. -/
theorem hasSum_besselRatio_neg_half {z w : ℝ} (hz : 0 < z) (hw : w ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun k : ℕ => if Even k then √(2 / π) * (besselJ k z *
        ((gegenbauerPolynomial 1 k).eval w -
          if 2 ≤ k then (gegenbauerPolynomial 1 (k - 2)).eval w else 0)) else 0)
      (besselRatio (-1 / 2) (z ^ 2 * (1 - w ^ 2))) := by
  have h0 : 0 ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have e : besselRatio (-1 / 2) (z ^ 2 * (1 - w ^ 2)) =
      √(2 / π) * Real.cos (z * √(1 - w ^ 2)) := by
    have hc := gamma_mul_normalizedBessel_neg_half_sq (z * √(1 - w ^ 2))
    rw [mul_pow, sq_sqrt h0, Real.Gamma_one_half_eq] at hc
    rw [besselRatio, ← hc, show -(-1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_div' 2 pi_pos.le]
    have := Real.sqrt_pos.2 pi_pos
    field_simp
  rw [e]
  refine ((hasSum_cos_mul_sqrt_chebyshevU hz hw).mul_left (√(2 / π))).congr_fun fun k => ?_
  simp only [gegenbauerPolynomial_one_eq_chebyshev_U]
  split_ifs <;> simp

end ClassicalAnalysis
