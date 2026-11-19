/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveNegative
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGamma

/-!
# The plane-wave constants for `α > −1`

[DSS92, III.4.3, Corollary 4.3.4, (4.17), pp. 344–345]; [Som88, p. 109]. The recurrences, closed
forms and Gamma quotients of the constants `λ_k(Re t^α)`, `λ_{k+1}(Im t^α)`
(`GeneralizedPower/PlaneWaveRecurrence.lean`, `GeneralizedPower/PlaneWaveConstants.lean`,
`GeneralizedPower/PlaneWaveGamma.lean`) were proved for `α > 0`; with (4.11) for `−1 < α ≤ 0`
(`GeneralizedPower/PlaneWaveNegative.lean`) and the Funk–Hecke formula for integrable profiles
(`GeneralizedPower/FunkHeckeIntegrable.lean`) they hold for every real `α > −1`, the source's range:

* (4.11) for every `α > −1` (`eqOn_planeWaveIntegral_cpow_generalizedPower`,
  `eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower`);
* the recurrences of Corollary 4.3.4 (`funkHecke_cpow_recurrence_re_succ_of_neg_one_lt`,
  `funkHecke_cpow_recurrence_re_of_neg_one_lt`), by the proofs of the case `α > 0`
  (`funkHecke_cpow_recurrence_re_succ_of_eqOn`, `funkHecke_cpow_recurrence_re_of_eqOn`);
* the one-variable forms of `λ_k(F)` for `F` measurable with `F(⟨·, η⟩)` integrable
  (`funkHeckeCoefficient_eq_intervalIntegral_of_integrable`,
  `funkHeckeCoefficient_two_eq_intervalIntegral_of_integrable`), and so `λ_0`, `λ_1` of
  `Re t^β`, `Im t^β` as Beta integrals for `β > −1`
  (`funkHeckeCoefficient_zero_re_cpow_of_neg_one_lt`,
  `funkHeckeCoefficient_zero_im_cpow_of_neg_one_lt`,
  `funkHeckeCoefficient_one_im_cpow_of_neg_one_lt`);
* the closed forms (4.17) for every `k` (`funkHeckeCoefficient_re_cpow_closedForm_of_neg_one_lt`,
  `funkHeckeCoefficient_im_cpow_closedForm_of_neg_one_lt`);
* the Gamma quotients and Sommen's ratio `σ(η + 1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α)`, `k − 1 < α`,
  `α < k` for the ratio (`betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt`); for `k = 0`
  this is the window `−1 < α < 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter Topology Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- (4.11), upper signs, against `Pₖ`, for every real `α > −1`. -/
theorem eqOn_planeWaveIntegral_cpow_generalizedPower (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGeneralizedPower (α - k) k M p -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGeneralizedPower (α - k - 1) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | 0 < p.1}) := by
  rcases le_or_gt α 0 with h | h
  · exact eqOn_planeWaveIntegral_cpow_generalizedPower_of_mem_Ioc hn hα h hM
  · exact eqOn_planeWaveIntegral_cpow_generalizedPower_of_pos hn h hM

@[deprecated (since := "2026-11-18")]
alias eqOn_planeWaveIntegral_cpow_generalizedPower_of_gt_neg_one :=
  eqOn_planeWaveIntegral_cpow_generalizedPower

/-- (4.11), upper signs, against `ω Pₖ`, for every real `α > −1`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower
    (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGeneralizedPower (α - k - 1) k M p +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGeneralizedPower (α - k) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | 0 < p.1}) := by
  rcases le_or_gt α 0 with h | h
  · exact eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_of_mem_Ioc hn hα h hM
  · exact eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_of_pos hn h hM

@[deprecated (since := "2026-11-18")]
alias eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_of_gt_neg_one :=
  eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower

/-- **The recurrences from `D C_{α+1} = (α + 1) S_α`** [DSS92, III.4.3, Theorem 4.3.3 and
Corollary 4.3.4, pp. 343–344; Som88, Corollary 1, p. 108], `n ≥ 2`, `α > −1`, every `k`:
`(α + 1) λ_{k+1}(Re t^α) = (α + 1 − k) λ_k(Re t^{α+1})`, the sources'
`C_{k+1}(α) = (α + 1 − k)/(α + 1) C_k(α + 1)`, and
`(α + 1) λ_k(Im t^α) = (n + k + α) λ_{k+1}(Im t^{α+1})`, Sommen's
`S_{k−1}(α) = (α + k + m)/(α + 1) S_k(α + 1)`. -/
theorem funkHecke_cpow_recurrence_re_succ_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    (k : ℕ) :
    (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re) ∧
      (α + 1) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (n + k + α) *
          funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) :=
  funkHecke_cpow_recurrence_re_succ_of_eqOn hn hα k fun hM =>
    eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower hn hα hM

/-- **The recurrences from `D S_{α+1} = −(α + 1) C_α`** [DSS92, III.4.3, Theorem 4.3.3 and
Corollary 4.3.4, pp. 343–344], `n ≥ 2`, `α > −1`, every `k`:
`(α + 1) λ_k(Re t^α) = (n + k + α) λ_{k+1}(Re t^{α+1})` and
`(α + 1) λ_{k+1}(Im t^α) = (α + 1 − k) λ_k(Im t^{α+1})`, the source's recurrence for `S_k`. -/
theorem funkHecke_cpow_recurrence_re_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (α + 1) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (n + k + α) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re) ∧
      (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) :=
  funkHecke_cpow_recurrence_re_of_eqOn hn hα k fun hM =>
    eqOn_planeWaveIntegral_cpow_generalizedPower hn hα hM

/-! ## The one-variable forms for integrable profiles -/

/-- **The Funk–Hecke constant as a one-variable integral, `F` integrable**, `n ≥ 3`. -/
theorem funkHeckeCoefficient_eq_intervalIntegral_of_integrable (hn : 3 ≤ n) {F : ℝ → ℝ}
    (hFm : Measurable F)
    (hFi : ∀ η : unitSphere n, Integrable (fun ω : unitSphere n =>
      F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) (sphereMeasure n)) (k : ℕ) :
    funkHeckeCoefficient n k F =
      (sphereMeasure (n - 1)).real univ *
        ∫ t in (-1 : ℝ)..1, F t * ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t /
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1) *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  obtain ⟨u, hu⟩ := unitSphere_nonempty (by omega : 0 < n)
  set η : unitSphere n := ⟨u, hu⟩
  set P := gegenbauerPolynomial (((n : ℝ) - 2) / 2) k
  have hP1 := gegenbauerPolynomial_eval_one_pos hn k
  have h := integral_comp_inner_mul_sphericalHarmonic_of_integrable hFm (hFi η)
    (gegenbauerPolynomial_inner_mem_sphericalHarmonicSubmodule hn k η)
  simp only [real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 η.2, one_pow] at h
  have hlam : funkHeckeCoefficient n k F =
      (∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) *
        P.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n) / P.eval 1 := by
    rw [h, mul_div_cancel_right₀ _ hP1.ne']
  rw [hlam, integral_comp_inner_eq_intervalIntegral_of_aestronglyMeasurable (by omega)
    (G := fun t => F t * P.eval t)
    (hFm.mul (Polynomial.continuous _).measurable).aestronglyMeasurable η, mul_div_assoc,
    ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [P]
  ring

/-- **The Funk–Hecke constant on the circle as a one-variable integral, `F` integrable**. -/
theorem funkHeckeCoefficient_two_eq_intervalIntegral_of_integrable {F : ℝ → ℝ}
    (hFm : Measurable F)
    (hFi : ∀ η : unitSphere 2, Integrable (fun ω : unitSphere 2 =>
      F (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η)) (sphereMeasure 2)) (k : ℕ) :
    funkHeckeCoefficient 2 k F =
      2 * ∫ t in (-1 : ℝ)..1, F t * (Polynomial.Chebyshev.T ℝ k).eval t *
        (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨u, hu⟩ := unitSphere_nonempty (by norm_num : 0 < 2)
  set η : unitSphere 2 := ⟨u, hu⟩
  have h := integral_comp_inner_mul_sphericalHarmonic_of_integrable hFm (hFi η)
    (chebyshev_T_inner_mem_sphericalHarmonicSubmodule k η)
  simp only [real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 η.2, one_pow,
    Polynomial.Chebyshev.T_eval_one, mul_one] at h
  rw [← h, integral_comp_inner_two_eq_intervalIntegral_of_aestronglyMeasurable
    (G := fun t => F t * (Polynomial.Chebyshev.T ℝ k).eval t)
    (hFm.mul (Polynomial.continuous _).measurable).aestronglyMeasurable η]

/-- `λ_0(F) = σ ∫_{−1}^1 F(t) (1 − t²)^{(n−3)/2} dt`, `n ≥ 2`, `F` integrable. -/
theorem funkHeckeCoefficient_zero_eq_intervalIntegral_of_integrable (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hFm : Measurable F)
    (hFi : ∀ η : unitSphere n, Integrable (fun ω : unitSphere n =>
      F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) (sphereMeasure n)) :
    funkHeckeCoefficient n 0 F = (sphereMeasure (n - 1)).real univ *
      ∫ t in (-1 : ℝ)..1, F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · rw [funkHeckeCoefficient_two_eq_intervalIntegral_of_integrable hFm hFi,
      show (2 : ℕ) - 1 = 1 from rfl, sphereMeasure_real_univ_one]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, mul_one]
    norm_num
  · rw [funkHeckeCoefficient_eq_intervalIntegral_of_integrable h3 hFm hFi]
    simp only [gegenbauerPolynomial_zero, Polynomial.eval_one, div_one, mul_one]

/-- `λ_1(F) = σ ∫_{−1}^1 F(t) t (1 − t²)^{(n−3)/2} dt`, `n ≥ 2`, `F` integrable. -/
theorem funkHeckeCoefficient_one_eq_intervalIntegral_of_integrable (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hFm : Measurable F)
    (hFi : ∀ η : unitSphere n, Integrable (fun ω : unitSphere n =>
      F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) (sphereMeasure n)) :
    funkHeckeCoefficient n 1 F = (sphereMeasure (n - 1)).real univ *
      ∫ t in (-1 : ℝ)..1, F t * t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · rw [funkHeckeCoefficient_two_eq_intervalIntegral_of_integrable hFm hFi,
      show (2 : ℕ) - 1 = 1 from rfl, sphereMeasure_real_univ_one]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X]
    norm_num
  · rw [funkHeckeCoefficient_eq_intervalIntegral_of_integrable h3 hFm hFi]
    have hn2 : (n : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast h3
      intro h; linarith
    simp only [gegenbauerPolynomial_one, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, mul_one]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    field_simp

/-- `λ_0(F) = σ (∫₀¹ F(u) w(u) du + ∫₀¹ F(−u) w(u) du)`, `n ≥ 2`, `F` integrable. -/
theorem funkHeckeCoefficient_zero_eq_integral_zero_one_of_integrable (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hFm : Measurable F)
    (hFi : ∀ η : unitSphere n, Integrable (fun ω : unitSphere n =>
      F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) (sphereMeasure n))
    (hf : IntervalIntegrable (fun t => F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) volume (-1) 1) :
    funkHeckeCoefficient n 0 F = (sphereMeasure (n - 1)).real univ *
      ((∫ u in (0 : ℝ)..1, F u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) +
        ∫ u in (0 : ℝ)..1, F (-u) * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
  rw [funkHeckeCoefficient_zero_eq_intervalIntegral_of_integrable hn hFm hFi,
    intervalIntegral_neg_one_one_eq_add hf]
  simp only [neg_sq]

/-- `λ_1(F) = σ (∫₀¹ F(u) u w(u) du − ∫₀¹ F(−u) u w(u) du)`, `n ≥ 2`, `F` integrable. -/
theorem funkHeckeCoefficient_one_eq_integral_zero_one_of_integrable (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hFm : Measurable F)
    (hFi : ∀ η : unitSphere n, Integrable (fun ω : unitSphere n =>
      F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) (sphereMeasure n))
    (hf : IntervalIntegrable (fun t => F t * t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) volume (-1) 1) :
    funkHeckeCoefficient n 1 F = (sphereMeasure (n - 1)).real univ *
      ((∫ u in (0 : ℝ)..1, F u * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) -
        ∫ u in (0 : ℝ)..1, F (-u) * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
  rw [funkHeckeCoefficient_one_eq_intervalIntegral_of_integrable hn hFm hFi,
    intervalIntegral_neg_one_one_eq_add hf]
  simp only [neg_sq, mul_neg, neg_mul, intervalIntegral.integral_neg, ← sub_eq_add_neg]

/-! ## The profiles `Re t^β`, `Im t^β`, `β > −1` -/

/-- `|t|^β (1 − t²)^{(n−3)/2}` is integrable on `[−1, 1]`, `β > −1`, `n ≥ 2`. -/
theorem intervalIntegrable_abs_rpow_mul_funkHeckeWeight (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) :
    IntervalIntegrable (fun t : ℝ => |t| ^ β * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
      volume (-1) 1 := by
  set γ : ℝ := ((n : ℝ) - 3) / 2
  have hγ : -1 < γ := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [γ]; linarith
  set f : ℝ → ℝ := fun t => |t| ^ β * (1 - t ^ 2) ^ γ
  have h01 : IntervalIntegrable f volume 0 1 := by
    refine (intervalIntegrable_congr fun u hu => ?_).1
      (intervalIntegrable_rpow_mul_one_sub_sq_rpow hβ hγ)
    rw [uIoc_of_le zero_le_one] at hu
    simp only [f, abs_of_pos hu.1]
  have hm10 : IntervalIntegrable f volume (-1) 0 := by
    have := (IntervalIntegrable.iff_comp_neg).1 h01
    simp only [neg_zero] at this
    refine (intervalIntegrable_congr fun u _ => ?_).1 this.symm
    simp [f, abs_neg]
  exact hm10.trans h01

theorem measurable_re_cpow (β : ℝ) : Measurable fun t : ℝ => ((t : ℂ) ^ (β : ℂ)).re :=
  Complex.measurable_re.comp (Complex.measurable_ofReal.pow_const _)

theorem measurable_im_cpow (β : ℝ) : Measurable fun t : ℝ => ((t : ℂ) ^ (β : ℂ)).im :=
  Complex.measurable_im.comp (Complex.measurable_ofReal.pow_const _)

/-- `|g(t^β)| ≤ |t|^β` for `g = Re, Im`. -/
theorem abs_re_cpow_le (t β : ℝ) : |((t : ℂ) ^ (β : ℂ)).re| ≤ |t| ^ β := by
  refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
  rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]

theorem abs_im_cpow_le (t β : ℝ) : |((t : ℂ) ^ (β : ℂ)).im| ≤ |t| ^ β := by
  refine (Complex.abs_im_le_norm _).trans (le_of_eq ?_)
  rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]

theorem integrable_comp_inner_of_abs_le_rpow (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) {F : ℝ → ℝ}
    (hFm : Measurable F) (hF : ∀ t, |F t| ≤ |t| ^ β) (η : unitSphere n) :
    Integrable (fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
      (sphereMeasure n) :=
  (integrable_abs_inner_rpow hn hβ η).mono'
    (hFm.comp (continuous_subtype_val.inner continuous_const).measurable).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hF _)

theorem intervalIntegrable_mul_funkHeckeWeight_of_abs_le_rpow (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β)
    {F : ℝ → ℝ} (hFm : Measurable F) (hF : ∀ t, |F t| ≤ |t| ^ β) :
    IntervalIntegrable (fun t => F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) volume (-1) 1 := by
  refine (intervalIntegrable_abs_rpow_mul_funkHeckeWeight hn hβ).mono_fun
    (hFm.mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le (by norm_num)] at ht
  have hw : 0 ≤ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact mul_le_mul_of_nonneg_right (hF t) hw

theorem intervalIntegrable_mul_id_mul_funkHeckeWeight_of_abs_le_rpow (hn : 2 ≤ n) {β : ℝ}
    (hβ : -1 < β) {F : ℝ → ℝ} (hFm : Measurable F) (hF : ∀ t, |F t| ≤ |t| ^ β) :
    IntervalIntegrable (fun t => F t * t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) volume (-1) 1 := by
  refine (intervalIntegrable_abs_rpow_mul_funkHeckeWeight hn hβ).mono_fun
    ((hFm.mul measurable_id).mul (by fun_prop)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [uIoc_of_le (by norm_num)] at ht
  have hw : 0 ≤ (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  have ht1 : |t| ≤ 1 := abs_le.2 ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc |F t| * |t| * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
      ≤ |t| ^ β * 1 * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
        gcongr
        exact hF t
    _ = |t| ^ β * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by ring

/-! ## The closed forms, `β > −1` -/

/-- **`λ_0(Re t^β) = σ (1 + cos πβ) Γ((β+1)/2) Γ((n−1)/2) / (2 Γ((β+n)/2))`** [DSS92, III.4.3,
p. 344, `C_0(α)`], `n ≥ 2`, `β > −1`. -/
theorem funkHeckeCoefficient_zero_re_cpow_of_neg_one_lt (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) :
    funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (β : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ * ((1 + Real.cos (π * β)) *
        (Real.Gamma ((β + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((β + n) / 2)))) := by
  rw [funkHeckeCoefficient_zero_eq_integral_zero_one_of_integrable hn (measurable_re_cpow β)
    (integrable_comp_inner_of_abs_le_rpow hn hβ (measurable_re_cpow β) fun t => abs_re_cpow_le t β)
    (intervalIntegrable_mul_funkHeckeWeight_of_abs_le_rpow hn hβ (measurable_re_cpow β)
      fun t => abs_re_cpow_le t β),
    integral_re_cpow_add_integral_re_neg_cpow hn hβ]

/-- **`λ_0(Im t^β) = σ sin πβ Γ((β+1)/2) Γ((n−1)/2) / (2 Γ((β+n)/2))`**, `n ≥ 2`, `β > −1`. -/
theorem funkHeckeCoefficient_zero_im_cpow_of_neg_one_lt (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) :
    funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (β : ℂ)).im) =
      (sphereMeasure (n - 1)).real univ * (Real.sin (π * β) *
        (Real.Gamma ((β + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((β + n) / 2)))) := by
  rw [funkHeckeCoefficient_zero_eq_integral_zero_one_of_integrable hn (measurable_im_cpow β)
    (integrable_comp_inner_of_abs_le_rpow hn hβ (measurable_im_cpow β) fun t => abs_im_cpow_le t β)
    (intervalIntegrable_mul_funkHeckeWeight_of_abs_le_rpow hn hβ (measurable_im_cpow β)
      fun t => abs_im_cpow_le t β),
    integral_im_cpow_add_integral_im_neg_cpow hn hβ]

/-- **`λ_1(Im t^β) = −σ sin πβ Γ((β+2)/2) Γ((n−1)/2) / (2 Γ((β+n+1)/2))`** [DSS92, III.4.3,
p. 344, `S_0(α)`], `n ≥ 2`, `β > −1`. -/
theorem funkHeckeCoefficient_one_im_cpow_of_neg_one_lt (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) :
    funkHeckeCoefficient n 1 (fun t => ((t : ℂ) ^ (β : ℂ)).im) =
      -((sphereMeasure (n - 1)).real univ * (Real.sin (π * β) *
        (Real.Gamma ((β + 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((β + n + 1) / 2))))) := by
  rw [funkHeckeCoefficient_one_eq_integral_zero_one_of_integrable hn (measurable_im_cpow β)
    (integrable_comp_inner_of_abs_le_rpow hn hβ (measurable_im_cpow β) fun t => abs_im_cpow_le t β)
    (intervalIntegrable_mul_id_mul_funkHeckeWeight_of_abs_le_rpow hn hβ (measurable_im_cpow β)
      fun t => abs_im_cpow_le t β),
    integral_im_cpow_mul_sub_integral_im_neg_cpow_mul hn hβ, mul_neg]

/-! ## Every `k`, `α > −1` -/

/-- **`λ_k(Re t^α) = ∏_{i<k} (α + 2 + 2i − k)/(α + 1 + i) · λ_0(Re t^{α+k})`**, `n ≥ 2`, `α > −1`,
from `(α + 1) λ_{k+1}(Re t^α) = (α + 1 − k) λ_k(Re t^{α+1})`. -/
theorem funkHeckeCoefficient_re_cpow_eq_prod_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) :
    ∀ {α : ℝ}, -1 < α →
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) / (α + 1 + i)) *
          funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ ((α + k : ℝ) : ℂ)).re) :=
  funkHeckeCoefficient_re_cpow_eq_prod_of_recurrence k le_rfl fun hα k =>
    (funkHecke_cpow_recurrence_re_succ_of_neg_one_lt hn hα k).1

/-- **`λ_{k+1}(Im t^α) = ∏_{i<k} (α + 1 + 2i − k)/(α + 1 + i) · λ_1(Im t^{α+k})`**, `n ≥ 2`,
`α > −1`, from `(α + 1) λ_{k+1}(Im t^α) = (α + 1 − k) λ_k(Im t^{α+1})`. -/
theorem funkHeckeCoefficient_im_cpow_eq_prod_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) :
    ∀ {α : ℝ}, -1 < α →
      funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) / (α + 1 + i)) *
          funkHeckeCoefficient n 1 (fun t => ((t : ℂ) ^ ((α + k : ℝ) : ℂ)).im) :=
  funkHeckeCoefficient_im_cpow_eq_prod_of_recurrence k le_rfl fun hα k =>
    (funkHecke_cpow_recurrence_re_of_neg_one_lt hn hα k).2

/-- **The closed form of `λ_k(Re t^α)`** [DSS92, III.4.3, (4.17), p. 344], `n ≥ 2`, `α > −1`:
`∏_{i<k} (α + 2 + 2i − k)/(α + 1 + i) · σ (1 + cos π(α + k)) Γ((α+k+1)/2) Γ((n−1)/2)/
(2Γ((α+k+n)/2))`. -/
theorem funkHeckeCoefficient_re_cpow_closedForm_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) {α : ℝ}
    (hα : -1 < α) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
      (∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) / (α + 1 + i)) *
        ((sphereMeasure (n - 1)).real univ * ((1 + Real.cos (π * (α + k))) *
          (Real.Gamma ((α + k + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (2 * Real.Gamma ((α + k + n) / 2))))) := by
  rw [funkHeckeCoefficient_re_cpow_eq_prod_of_neg_one_lt (by omega) k hα,
    funkHeckeCoefficient_zero_re_cpow_of_neg_one_lt hn
      (by have := k.cast_nonneg (α := ℝ); linarith)]

/-- **The closed form of `λ_{k+1}(Im t^α)`** [DSS92, III.4.3, (4.17), p. 344], `n ≥ 2`, `α > −1`:
`−∏_{i<k} (α + 1 + 2i − k)/(α + 1 + i) · σ sin π(α + k) Γ((α+k+2)/2) Γ((n−1)/2)/
(2Γ((α+k+n+1)/2))`. -/
theorem funkHeckeCoefficient_im_cpow_closedForm_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) {α : ℝ}
    (hα : -1 < α) :
    funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      -((∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) / (α + 1 + i)) *
        ((sphereMeasure (n - 1)).real univ * (Real.sin (π * (α + k)) *
          (Real.Gamma ((α + k + 2) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (2 * Real.Gamma ((α + k + n + 1) / 2)))))) := by
  rw [funkHeckeCoefficient_im_cpow_eq_prod_of_neg_one_lt (by omega) k hα,
    funkHeckeCoefficient_one_im_cpow_of_neg_one_lt hn
      (by have := k.cast_nonneg (α := ℝ); linarith)]
  ring

/-! ## The Gamma forms, `α > −1` -/

/-- **`λ_k(Re t^α)` as a Gamma quotient** [Som88, p. 109, `C_k(α)`; DSS92, III.4.3, (4.17), p. 344],
`n ≥ 2`, `α > 0`, `α > k − 1`. -/
theorem funkHeckeCoefficient_re_cpow_eq_Gamma_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) {α : ℝ}
    (hα : -1 < α)
    (hαk : (k : ℝ) - 1 < α) :
    funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
      (sphereMeasure (n - 1)).real univ *
        ((1 + Real.cos (π * (α - k))) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n) / 2)))) := by
  rw [funkHeckeCoefficient_re_cpow_closedForm_of_neg_one_lt hn k hα,
    re_cpow_closedForm_eq_Gamma hn k hα hαk]

/-- **`λ_{k+1}(Im t^α)` as a Gamma quotient** [Som88, p. 109, `S_k(α)`; DSS92, III.4.3, (4.17),
p. 344], `n ≥ 2`, `α > 0`, `α > k − 1`. -/
theorem funkHeckeCoefficient_im_cpow_eq_Gamma_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) {α : ℝ}
    (hα : -1 < α)
    (hαk : (k : ℝ) - 1 < α) :
    funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      (sphereMeasure (n - 1)).real univ *
        (Real.sin (π * (k - α)) / 2 ^ (k + 1) *
          (Real.Gamma (α + 1) * Real.Gamma ((α - k) / 2 + 1) * Real.Gamma (((n : ℝ) - 1) / 2) /
            (Real.Gamma (α - k + 1) * Real.Gamma ((α + k + n + 1) / 2)))) := by
  rw [funkHeckeCoefficient_im_cpow_closedForm_of_neg_one_lt hn k hα,
    im_cpow_closedForm_eq_Gamma hn k hα hαk]

/-- **Sommen's ratio of the plane-wave constants** [Som88, p. 109; DSS92, III.4.3, Remarks 4.3.2
(1), (4.15), pp. 343, 345], `n ≥ 2`, `0 < α`, `k − 1 < α < k`: with `η = α + k + n − 1` and the
Beta constants `σ(β) = Γ((β+1)/2) Γ(a − (β+1)/2)/(2Γ(a))`, `a = (n + 1)/2 + k`, of
`GeneralizedPower/Integral.lean`, `σ(η + 1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α)`, the source's
`C_k(α)/S_k(α) = σ_{m,k}(η + 1)/σ_{m,k}(η)`: the Gamma quotients and the reflection formula
`Γ(z) Γ(1 − z) = π/sin πz`. -/
theorem betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) {α : ℝ}
    (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) :=
  betaHalf_mul_funkHeckeCoefficient_im_cpow_of_eq_Gamma hn k hαk hαk'
    (funkHeckeCoefficient_re_cpow_eq_Gamma_of_neg_one_lt hn k hα hαk)
    (funkHeckeCoefficient_im_cpow_eq_Gamma_of_neg_one_lt hn k hα hαk)

end CliffordAnalysis
