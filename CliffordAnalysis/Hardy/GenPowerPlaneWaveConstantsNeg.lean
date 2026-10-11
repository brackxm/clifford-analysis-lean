/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.GenPowerPlaneWaveNeg
import CliffordAnalysis.Hardy.GenPowerPlaneWaveGamma

/-!
# The plane-wave constants for `α > −1`

[DSS92, III.4.3, Corollary 4.3.4, (4.17), pp. 344–345]; [Som88, p. 109]. The recurrences, closed
forms and Gamma quotients of the constants `λ_k(Re t^α)`, `λ_{k+1}(Im t^α)`
(`Hardy/GenPowerPlaneWaveRecurrence.lean`, `Hardy/GenPowerPlaneWaveConstants.lean`,
`Hardy/GenPowerPlaneWaveGamma.lean`) were proved for `α > 0`; with (4.11) for `−1 < α ≤ 0`
(`Hardy/GenPowerPlaneWaveNeg.lean`) and the Funk–Hecke formula for integrable profiles
(`Hardy/FunkHeckeIntegrable.lean`) they hold for every real `α > −1`, the source's range:

* (4.11) for every `α > −1` (`eqOn_planeWaveIntegral_cpow_genPower_of_gt_neg_one`,
  `eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_of_gt_neg_one`);
* the recurrences of Corollary 4.3.4 (`funkHecke_cpow_recurrence_re_succ_of_neg_one_lt`,
  `funkHecke_cpow_recurrence_re_of_neg_one_lt`), the proofs of the case `α > 0` verbatim;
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

noncomputable section

open Complex MeasureTheory Set Filter Topology Real

namespace CliffordAnalysis

variable {n : ℕ}

/-- (4.11), upper signs, against `Pₖ`, for every real `α > −1`. -/
theorem eqOn_planeWaveIntegral_cpow_genPower_of_gt_neg_one (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGenPower (α - k) k M p -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGenPower (α - k - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
  rcases le_or_gt α 0 with h | h
  · exact eqOn_planeWaveIntegral_cpow_genPower_of_neg_one_lt hn hα h hM
  · exact eqOn_planeWaveIntegral_cpow_genPower hn h hM

/-- (4.11), upper signs, against `ω Pₖ`, for every real `α > −1`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_of_gt_neg_one (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGenPower (α - k - 1) k M p +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGenPower (α - k) k M p)
      (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
  rcases le_or_gt α 0 with h | h
  · exact eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_of_neg_one_lt hn hα h hM
  · exact eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower hn h hM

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
          funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) := by
  obtain ⟨M, hM, hM0⟩ := exists_ne_zero_mem_homogeneousMonogenicSubmodule hn k
  set h := sphereRestrictCoord n M
  set U := axialDomain n genPowDomain ∩ {p : ℝ × EuclideanPoint n | 0 < p.1}
  set a := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re)
  set b := funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im)
  set a' := funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  set b' := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im)
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have hI := smoothCKMonogenicOnNhd_innerGenPower (α + 1 - k) hM
  have hOu := smoothCKMonogenicOnNhd_outerGenPower (α + 1 - k - 1) hM
  have hG := (hI.const_smul hO a).sub hO (hOu.const_smul hO b)
  have hrep := eqOn_planeWaveIntegral_cpow_genPower hn (α := α + 1) (by linarith) hM
  have hcast : ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 := by push_cast; ring
  have key : ∀ p ∈ U, ((α + 1) * b' - (n + k + α) * b) • innerGenPower (α - k) k M p +
      ((α + 1) * a' - (α + 1 - k) * a) • outerGenPower (α - k - 1) k M p = 0 := by
    intro p hp
    have hpO := hp.1
    have hD := smoothCKSpatialDirac_planeWaveIntegral_cpow α h (p := p) (ne_of_gt hp.2)
    have hS : planeWaveIntegral n (fun z => -I * z ^ (α : ℂ)) h p =
        planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight h) p :=
      congrFun (planeWaveIntegral_neg_I_mul (fun w : ℂ => w ^ (α : ℂ)) h) p
    have hev : planeWaveIntegral n (fun z => z ^ ((α + 1 : ℝ) : ℂ)) h =ᶠ[𝓝 p] fun q =>
        a • innerGenPower (α + 1 - k) k M q - b • outerGenPower (α + 1 - k - 1) k M q := by
      filter_upwards [isOpen_genPowDomain_inter_pos.mem_nhds hp] with q hq
      exact hrep hq
    rw [← hcast, smoothCKSpatialDirac_congr_of_eventuallyEq hev,
      smoothCKSpatialDirac_eq_neg_of_smoothCKMonogenicAt (hG p hpO),
      smoothCKTimeDerivative_smul_sub_smul (hI p hpO) (hOu p hpO),
      eqOn_smoothCKTimeDerivative_innerGenPower hn _ hM hpO,
      eqOn_smoothCKTimeDerivative_outerGenPower hn _ hM hpO, hS,
      eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_of_gt_neg_one hn hα hM hp] at hD
    have e1 : α + 1 - (k : ℝ) - 2 = α - k - 1 := by ring
    have e2 : α + 1 - (k : ℝ) - 1 = α - k := by ring
    simp only [e1, e2] at hD
    linear_combination (norm := module) (-1 : ℝ) • hD
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_innerGenPower_add_smul_outerGenPower hn hM hM0 (α - k) _ _
    isOpen_genPowDomain_inter_pos inter_subset_left (nonempty_genPowDomain_inter_pos (by omega))
    key
  constructor <;> linarith

/-- **The recurrences from `D S_{α+1} = −(α + 1) C_α`** [DSS92, III.4.3, Theorem 4.3.3 and
Corollary 4.3.4, pp. 343–344], `n ≥ 2`, `α > −1`, every `k`:
`(α + 1) λ_k(Re t^α) = (n + k + α) λ_{k+1}(Re t^{α+1})` and
`(α + 1) λ_{k+1}(Im t^α) = (α + 1 − k) λ_k(Im t^{α+1})`, the source's recurrence for `S_k`. -/
theorem funkHecke_cpow_recurrence_re_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (k : ℕ) :
    (α + 1) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (n + k + α) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re) ∧
      (α + 1) * funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (α + 1 - k) * funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im) := by
  obtain ⟨M, hM, hM0⟩ := exists_ne_zero_mem_homogeneousMonogenicSubmodule hn k
  set h := sphereRestrictCoord n M
  set U := axialDomain n genPowDomain ∩ {p : ℝ × EuclideanPoint n | 0 < p.1}
  set a₂ := funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).re)
  set b₂ := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ ((α + 1 : ℝ) : ℂ)).im)
  set a := funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re)
  set b := funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im)
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have hOu := smoothCKMonogenicOnNhd_outerGenPower (α + 1 - k - 1) hM
  have hI := smoothCKMonogenicOnNhd_innerGenPower (α + 1 - k) hM
  have hG := (hOu.const_smul hO a₂).sub hO (hI.const_smul hO (-b₂))
  have hrep := eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower hn (α := α + 1) (by linarith) hM
  have hcast : ((α + 1 : ℝ) : ℂ) = (α : ℂ) + 1 := by push_cast; ring
  have key : ∀ p ∈ U, ((α + 1) * a - (n + k + α) * a₂) • innerGenPower (α - k) k M p +
      ((α + 1 - k) * b₂ - (α + 1) * b) • outerGenPower (α - k - 1) k M p = 0 := by
    intro p hp
    have hpO := hp.1
    have hD := smoothCKSpatialDirac_planeWaveIntegral_cpow_sphereMulWeight α h (p := p)
      (ne_of_gt hp.2)
    have hev : planeWaveIntegral n (fun z => z ^ ((α + 1 : ℝ) : ℂ)) (sphereMulWeight h)
        =ᶠ[𝓝 p] fun q =>
          a₂ • outerGenPower (α + 1 - k - 1) k M q - (-b₂) • innerGenPower (α + 1 - k) k M q := by
      filter_upwards [isOpen_genPowDomain_inter_pos.mem_nhds hp] with q hq
      rw [hrep hq, neg_smul, sub_neg_eq_add]
    rw [← hcast, smoothCKSpatialDirac_congr_of_eventuallyEq hev,
      smoothCKSpatialDirac_eq_neg_of_smoothCKMonogenicAt (hG p hpO),
      smoothCKTimeDerivative_smul_sub_smul (hOu p hpO) (hI p hpO),
      eqOn_smoothCKTimeDerivative_innerGenPower hn _ hM hpO,
      eqOn_smoothCKTimeDerivative_outerGenPower hn _ hM hpO,
      eqOn_planeWaveIntegral_cpow_genPower_of_gt_neg_one hn hα hM hp] at hD
    have e1 : α + 1 - (k : ℝ) - 2 = α - k - 1 := by ring
    have e2 : α + 1 - (k : ℝ) - 1 = α - k := by ring
    simp only [e1, e2] at hD
    linear_combination (norm := module) hD
  obtain ⟨h1, h2⟩ := eq_zero_of_smul_innerGenPower_add_smul_outerGenPower hn hM hM0 (α - k) _ _
    isOpen_genPowDomain_inter_pos inter_subset_left (nonempty_genPowDomain_inter_pos (by omega))
    key
  constructor <;> linarith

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
  rw [funkHeckeCoefficient_zero_eq_intervalIntegral_of_integrable hn hFm hFi]
  set f : ℝ → ℝ := fun t => F t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hneg : ∫ u in (0 : ℝ)..1, F (-u) * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      ∫ t in (-1 : ℝ)..0, f t := by
    rw [← neg_zero, ← intervalIntegral.integral_comp_neg]
    simp only [f, neg_zero, neg_sq]
  have h1 : IntervalIntegrable f MeasureTheory.volume (-1) 0 :=
    hf.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc le_rfl (by norm_num))
  have h2 : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hf.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [hneg, add_comm, intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- `λ_1(F) = σ (∫₀¹ F(u) u w(u) du − ∫₀¹ F(−u) u w(u) du)`, `n ≥ 2`, `F` integrable. -/
theorem funkHeckeCoefficient_one_eq_integral_zero_one_of_integrable (hn : 2 ≤ n) {F : ℝ → ℝ}
    (hFm : Measurable F)
    (hFi : ∀ η : unitSphere n, Integrable (fun ω : unitSphere n =>
      F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) (sphereMeasure n))
    (hf : IntervalIntegrable (fun t => F t * t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) volume (-1) 1) :
    funkHeckeCoefficient n 1 F = (sphereMeasure (n - 1)).real univ *
      ((∫ u in (0 : ℝ)..1, F u * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) -
        ∫ u in (0 : ℝ)..1, F (-u) * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
  rw [funkHeckeCoefficient_one_eq_intervalIntegral_of_integrable hn hFm hFi]
  set f : ℝ → ℝ := fun t => F t * t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)
  have hneg : ∫ u in (0 : ℝ)..1, F (-u) * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      -∫ t in (-1 : ℝ)..0, f t := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) f
    rw [neg_zero] at h
    rw [← h, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [f, neg_sq]
    ring
  have h1 : IntervalIntegrable f MeasureTheory.volume (-1) 0 :=
    hf.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc le_rfl (by norm_num))
  have h2 : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    hf.mono_set (by rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
                    exact Icc_subset_Icc (by norm_num) le_rfl)
  rw [hneg, sub_neg_eq_add, add_comm, intervalIntegral.integral_add_adjacent_intervals h1 h2]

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
      fun t => abs_re_cpow_le t β)]
  have h1 : ∫ u in (0 : ℝ)..1, ((u : ℂ) ^ (β : ℂ)).re * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) :=
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [re_ofReal_cpow_of_nonneg hu.1]
  have h2 : ∫ u in (0 : ℝ)..1, (((-u : ℝ) : ℂ) ^ (β : ℂ)).re * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.cos (π * β) * ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [re_ofReal_cpow_of_nonpos (neg_nonpos.2 hu.1), neg_neg]
    ring
  rw [h1, h2, integral_rpow_mul_funkHeckeWeight hn (by linarith)]
  ring

/-- **`λ_0(Im t^β) = σ sin πβ Γ((β+1)/2) Γ((n−1)/2) / (2 Γ((β+n)/2))`**, `n ≥ 2`, `β > −1`. -/
theorem funkHeckeCoefficient_zero_im_cpow_of_neg_one_lt (hn : 2 ≤ n) {β : ℝ} (hβ : -1 < β) :
    funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ (β : ℂ)).im) =
      (sphereMeasure (n - 1)).real univ * (Real.sin (π * β) *
        (Real.Gamma ((β + 1) / 2) * Real.Gamma (((n : ℝ) - 1) / 2) /
          (2 * Real.Gamma ((β + n) / 2)))) := by
  rw [funkHeckeCoefficient_zero_eq_integral_zero_one_of_integrable hn (measurable_im_cpow β)
    (integrable_comp_inner_of_abs_le_rpow hn hβ (measurable_im_cpow β) fun t => abs_im_cpow_le t β)
    (intervalIntegrable_mul_funkHeckeWeight_of_abs_le_rpow hn hβ (measurable_im_cpow β)
      fun t => abs_im_cpow_le t β)]
  have h1 : ∫ u in (0 : ℝ)..1, ((u : ℂ) ^ (β : ℂ)).im * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [im_ofReal_cpow_of_nonneg hu.1, zero_mul]]
    simp
  have h2 : ∫ u in (0 : ℝ)..1, (((-u : ℝ) : ℂ) ^ (β : ℂ)).im * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.sin (π * β) * ∫ u in (0 : ℝ)..1, u ^ β * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [im_ofReal_cpow_of_nonpos (neg_nonpos.2 hu.1), neg_neg]
    ring
  rw [h1, h2, integral_rpow_mul_funkHeckeWeight hn (by linarith)]
  ring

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
      fun t => abs_im_cpow_le t β)]
  have h1 : ∫ u in (0 : ℝ)..1, ((u : ℂ) ^ (β : ℂ)).im * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun u hu => by
      rw [uIcc_of_le zero_le_one] at hu
      simp only [im_ofReal_cpow_of_nonneg hu.1, zero_mul]]
    simp
  have h2 : ∫ u in (0 : ℝ)..1,
      (((-u : ℝ) : ℂ) ^ (β : ℂ)).im * u * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) =
      Real.sin (π * β) * ∫ u in (0 : ℝ)..1, u ^ (β + 1) * (1 - u ^ 2) ^ (((n : ℝ) - 3) / 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [im_ofReal_cpow_of_nonpos (neg_nonpos.2 hu.1), neg_neg]
    rw [Real.rpow_add_one' hu.1 (by linarith)]
    ring
  rw [h1, h2, integral_rpow_mul_funkHeckeWeight hn (by linarith)]
  have e1 : (β + 1 + 1) / 2 = (β + 2) / 2 := by ring
  have e2 : (β + 1 + n) / 2 = (β + n + 1) / 2 := by ring
  rw [e1, e2]
  ring

/-! ## Every `k`, `α > −1` -/

/-- **`λ_k(Re t^α) = ∏_{i<k} (α + 2 + 2i − k)/(α + 1 + i) · λ_0(Re t^{α+k})`**, `n ≥ 2`, `α > −1`,
from `(α + 1) λ_{k+1}(Re t^α) = (α + 1 − k) λ_k(Re t^{α+1})`. -/
theorem funkHeckeCoefficient_re_cpow_eq_prod_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) :
    ∀ {α : ℝ}, -1 < α →
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) =
        (∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) / (α + 1 + i)) *
          funkHeckeCoefficient n 0 (fun t => ((t : ℂ) ^ ((α + k : ℝ) : ℂ)).re) := by
  induction k with
  | zero => intro α _; simp
  | succ k ih =>
    intro α hα
    have hrec := (funkHecke_cpow_recurrence_re_succ_of_neg_one_lt hn hα k).1
    have hih := ih (α := α + 1) (by linarith)
    have e : α + 1 + (k : ℝ) = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e] at hih
    rw [hih] at hrec
    rw [Finset.prod_range_succ']
    have hprod : ∏ i ∈ Finset.range k, (α + 2 + 2 * ((i + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) /
        (α + 1 + ((i + 1 : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range k, (α + 1 + 2 + 2 * i - k) / (α + 1 + 1 + i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring_nf
    rw [hprod, show (α + 2 + 2 * ((0 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) / (α + 1 + ((0 : ℕ) : ℝ)) =
      (α + 1 - k) / (α + 1) by push_cast; ring]
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp
    linear_combination hrec

/-- **`λ_{k+1}(Im t^α) = ∏_{i<k} (α + 1 + 2i − k)/(α + 1 + i) · λ_1(Im t^{α+k})`**, `n ≥ 2`,
`α > −1`, from `(α + 1) λ_{k+1}(Im t^α) = (α + 1 − k) λ_k(Im t^{α+1})`. -/
theorem funkHeckeCoefficient_im_cpow_eq_prod_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) :
    ∀ {α : ℝ}, -1 < α →
      funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
        (∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) / (α + 1 + i)) *
          funkHeckeCoefficient n 1 (fun t => ((t : ℂ) ^ ((α + k : ℝ) : ℂ)).im) := by
  induction k with
  | zero => intro α _; simp
  | succ k ih =>
    intro α hα
    have hrec := (funkHecke_cpow_recurrence_re_of_neg_one_lt hn hα (k + 1)).2
    have hih := ih (α := α + 1) (by linarith)
    have e : α + 1 + (k : ℝ) = α + ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [e] at hih
    rw [hih] at hrec
    rw [Finset.prod_range_succ']
    have hprod : ∏ i ∈ Finset.range k, (α + 1 + 2 * ((i + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) /
        (α + 1 + ((i + 1 : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range k, (α + 1 + 1 + 2 * i - k) / (α + 1 + 1 + i) :=
      Finset.prod_congr rfl fun i _ => by push_cast; ring_nf
    rw [hprod, show (α + 1 + 2 * ((0 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) / (α + 1 + ((0 : ℕ) : ℝ)) =
      (α + 1 - ((k + 1 : ℕ) : ℝ)) / (α + 1) by push_cast; ring]
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp
    linear_combination hrec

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
  rw [funkHeckeCoefficient_re_cpow_closedForm_of_neg_one_lt hn k hα]
  have hnum : ∏ i ∈ Finset.range k, (α + 2 + 2 * i - k) =
      2 ^ k * (Real.Gamma ((α + k) / 2 + 1) / Real.Gamma ((α - k) / 2 + 1)) := by
    rw [Finset.prod_congr rfl (g := fun i : ℕ => 2 * ((α - k) / 2 + 1 + i)) fun i _ => by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      prod_add_eq_Gamma_div (by linarith) k]
    congr 3; ring
  have hden : ∏ i ∈ Finset.range k, (α + 1 + i) = Real.Gamma (α + k + 1) / Real.Gamma (α + 1) := by
    rw [prod_add_eq_Gamma_div (by linarith) k]; congr 2; ring
  rw [Finset.prod_div_distrib, hnum, hden]
  have hcos : Real.cos (π * (α + k)) = Real.cos (π * (α - k)) := by
    rw [show π * (α + k) = π * (α - k) + k * (2 * π) by ring, Real.cos_add_nat_mul_two_pi]
  rw [hcos]
  have d1 := Real.Gamma_mul_Gamma_add_half ((α + k + 1) / 2)
  have d2 := Real.Gamma_mul_Gamma_add_half ((α - k + 1) / 2)
  rw [show (α + k + 1) / 2 + 1 / 2 = (α + k) / 2 + 1 by ring,
    show 2 * ((α + k + 1) / 2) = α + k + 1 by ring,
    show (1 : ℝ) - (α + k + 1) = -α + -(k : ℝ) by ring] at d1
  rw [show (α - k + 1) / 2 + 1 / 2 = (α - k) / 2 + 1 by ring,
    show 2 * ((α - k + 1) / 2) = α - k + 1 by ring,
    show (1 : ℝ) - (α - k + 1) = -α + (k : ℝ) by ring] at d2
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.rpow_add h2, Real.rpow_neg h2.le (k : ℝ), Real.rpow_natCast] at d1
  rw [Real.rpow_add h2, Real.rpow_natCast] at d2
  have hP : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos h2 _
  have hQ : 0 < (2 : ℝ) ^ k := by positivity
  have g1 := Real.Gamma_pos_of_pos (show 0 < (α + k + 1) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have g3 := Real.Gamma_pos_of_pos (show 0 < (α - k) / 2 + 1 by linarith)
  have g4 := Real.Gamma_pos_of_pos (show 0 < (α - k + 1) / 2 by linarith)
  have gk := Real.Gamma_pos_of_pos (show 0 < α + k + 1 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have gαk := Real.Gamma_pos_of_pos (show 0 < α - k + 1 by linarith)
  have ga := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
  have gd := Real.Gamma_pos_of_pos (show 0 < (α + k + n) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have e2 : Real.Gamma ((α + k) / 2 + 1) =
      Real.Gamma (α + k + 1) * (2 ^ (-α) * (2 ^ k)⁻¹) * √π / Real.Gamma ((α + k + 1) / 2) := by
    rw [eq_div_iff g1.ne', mul_comm, d1]
  have e4 : Real.Gamma ((α - k + 1) / 2) =
      Real.Gamma (α - k + 1) * (2 ^ (-α) * 2 ^ k) * √π / Real.Gamma ((α - k) / 2 + 1) := by
    rw [eq_div_iff g3.ne', d2]
  rw [e2, e4]
  field_simp
  ring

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
  rw [funkHeckeCoefficient_im_cpow_closedForm_of_neg_one_lt hn k hα]
  have hnum : ∏ i ∈ Finset.range k, (α + 1 + 2 * i - k) =
      2 ^ k * (Real.Gamma ((α + k + 1) / 2) / Real.Gamma ((α - k + 1) / 2)) := by
    rw [Finset.prod_congr rfl (g := fun i : ℕ => 2 * ((α - k + 1) / 2 + i)) fun i _ => by ring,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      prod_add_eq_Gamma_div (by linarith) k]
    congr 3; ring
  have hden : ∏ i ∈ Finset.range k, (α + 1 + i) = Real.Gamma (α + k + 1) / Real.Gamma (α + 1) := by
    rw [prod_add_eq_Gamma_div (by linarith) k]; congr 2; ring
  rw [Finset.prod_div_distrib, hnum, hden]
  have hsin : Real.sin (π * (k - α)) = -Real.sin (π * (α + k)) := by
    rw [show π * (k - α) = -(π * (α + k)) + k * (2 * π) by ring, Real.sin_add_nat_mul_two_pi,
      Real.sin_neg]
  rw [hsin, show (α + k + 2) / 2 = (α + k) / 2 + 1 by ring]
  have d1 := Real.Gamma_mul_Gamma_add_half ((α + k + 1) / 2)
  have d2 := Real.Gamma_mul_Gamma_add_half ((α - k + 1) / 2)
  rw [show (α + k + 1) / 2 + 1 / 2 = (α + k) / 2 + 1 by ring,
    show 2 * ((α + k + 1) / 2) = α + k + 1 by ring,
    show (1 : ℝ) - (α + k + 1) = -α + -(k : ℝ) by ring] at d1
  rw [show (α - k + 1) / 2 + 1 / 2 = (α - k) / 2 + 1 by ring,
    show 2 * ((α - k + 1) / 2) = α - k + 1 by ring,
    show (1 : ℝ) - (α - k + 1) = -α + (k : ℝ) by ring] at d2
  have h2 : (0 : ℝ) < 2 := by norm_num
  rw [Real.rpow_add h2, Real.rpow_neg h2.le (k : ℝ), Real.rpow_natCast] at d1
  rw [Real.rpow_add h2, Real.rpow_natCast] at d2
  have hP : 0 < (2 : ℝ) ^ (-α) := Real.rpow_pos_of_pos h2 _
  have hQ : 0 < (2 : ℝ) ^ k := by positivity
  have g1 := Real.Gamma_pos_of_pos (show 0 < (α + k + 1) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have g3 := Real.Gamma_pos_of_pos (show 0 < (α - k) / 2 + 1 by linarith)
  have g4 := Real.Gamma_pos_of_pos (show 0 < (α - k + 1) / 2 by linarith)
  have gk := Real.Gamma_pos_of_pos (show 0 < α + k + 1 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have gαk := Real.Gamma_pos_of_pos (show 0 < α - k + 1 by linarith)
  have ga := Real.Gamma_pos_of_pos (show 0 < α + 1 by linarith)
  have gd := Real.Gamma_pos_of_pos (show 0 < (α + k + n + 1) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have hs : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have e2 : Real.Gamma ((α + k) / 2 + 1) =
      Real.Gamma (α + k + 1) * (2 ^ (-α) * (2 ^ k)⁻¹) * √π / Real.Gamma ((α + k + 1) / 2) := by
    rw [eq_div_iff g1.ne', mul_comm, d1]
  have e4 : Real.Gamma ((α - k) / 2 + 1) =
      Real.Gamma (α - k + 1) * (2 ^ (-α) * 2 ^ k) * √π / Real.Gamma ((α - k + 1) / 2) := by
    rw [eq_div_iff g4.ne', mul_comm, d2]
  rw [e2, e4]
  field_simp
  ring

/-- **Sommen's ratio of the plane-wave constants** [Som88, p. 109; DSS92, III.4.3, Remarks 4.3.2
(1), (4.15), pp. 343, 345], `n ≥ 2`, `0 < α`, `k − 1 < α < k`: with `η = α + k + n − 1` and the
Beta constants `σ(β) = Γ((β+1)/2) Γ(a − (β+1)/2)/(2Γ(a))`, `a = (n + 1)/2 + k`, of
`Hardy/GenPowerIntegral.lean`, `σ(η + 1) λ_{k+1}(Im t^α) = σ(η) λ_k(Re t^α)`, the source's
`C_k(α)/S_k(α) = σ_{m,k}(η + 1)/σ_{m,k}(η)`: the Gamma quotients and the reflection formula
`Γ(z) Γ(1 − z) = π/sin πz`. -/
theorem betaHalf_mul_funkHeckeCoefficient_im_cpow_of_neg_one_lt (hn : 2 ≤ n) (k : ℕ) {α : ℝ}
    (hα : -1 < α) (hαk : (k : ℝ) - 1 < α) (hαk' : α < k) :
    betaHalf (α + k + n) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) =
      betaHalf (α + k + n - 1) (((n : ℝ) + 1) / 2 + k) *
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) := by
  rw [funkHeckeCoefficient_im_cpow_eq_Gamma_of_neg_one_lt hn k hα hαk,
    funkHeckeCoefficient_re_cpow_eq_Gamma_of_neg_one_lt hn k hα hαk]
  simp only [betaHalf]
  rw [show ((n : ℝ) + 1) / 2 + k - (α + k + n + 1) / 2 = (k - α) / 2 by ring,
    show (α + k + n - 1 + 1) / 2 = (α + k + n) / 2 by ring,
    show ((n : ℝ) + 1) / 2 + k - (α + k + n) / 2 = (k - α + 1) / 2 by ring]
  set z : ℝ := (k - α) / 2 with hz
  have hz0 : 0 < z := by simp only [z]; linarith
  have hz1 : z < 1 / 2 := by simp only [z]; linarith
  have r1 := Real.Gamma_mul_Gamma_one_sub z
  have r2 := Real.Gamma_mul_Gamma_one_sub (z + 1 / 2)
  rw [show 1 - z = (α - k) / 2 + 1 by simp only [z]; ring] at r1
  rw [show 1 - (z + 1 / 2) = (α - k + 1) / 2 by simp only [z]; ring,
    show π * (z + 1 / 2) = π * z + π / 2 by ring, Real.sin_add_pi_div_two] at r2
  rw [show (k - α + 1) / 2 = z + 1 / 2 by simp only [z]; ring]
  have hs : 0 < Real.sin (π * z) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hc : 0 < Real.cos (π * z) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hsin : Real.sin (π * (k - α)) = 2 * Real.sin (π * z) * Real.cos (π * z) := by
    rw [show π * (k - α) = 2 * (π * z) by simp only [z]; ring, Real.sin_two_mul]
  have hcos : 1 + Real.cos (π * (α - k)) = 2 * Real.cos (π * z) ^ 2 := by
    rw [show π * (α - k) = -(2 * (π * z)) by simp only [z]; ring, Real.cos_neg, Real.cos_two_mul]
    ring
  rw [hsin, hcos]
  have g1 := Real.Gamma_pos_of_pos hz0
  have g2 := Real.Gamma_pos_of_pos (show 0 < z + 1 / 2 by linarith)
  have g3 := Real.Gamma_pos_of_pos (show 0 < (α - k) / 2 + 1 by linarith)
  have g4 := Real.Gamma_pos_of_pos (show 0 < (α - k + 1) / 2 by linarith)
  have e3 : Real.Gamma ((α - k) / 2 + 1) = π / Real.sin (π * z) / Real.Gamma z := by
    rw [eq_div_iff g1.ne', mul_comm, r1]
  have e4 : Real.Gamma ((α - k + 1) / 2) = π / Real.cos (π * z) / Real.Gamma (z + 1 / 2) := by
    rw [eq_div_iff g2.ne', mul_comm, r2]
  rw [e3, e4]
  have ga := Real.Gamma_pos_of_pos (show 0 < ((n : ℝ) + 1) / 2 + k by positivity)
  have gαk := Real.Gamma_pos_of_pos (show 0 < α - k + 1 by linarith)
  have gd := Real.Gamma_pos_of_pos (show 0 < (α + k + n) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  have gd' := Real.Gamma_pos_of_pos (show 0 < (α + k + n + 1) / 2 by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg; have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith)
  field_simp

end CliffordAnalysis
