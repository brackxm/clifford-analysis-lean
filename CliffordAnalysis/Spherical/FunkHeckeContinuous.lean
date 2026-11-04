/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.FunkHecke
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# The pushforward of `σ` along `⟨·, η⟩`, and Funk–Hecke for continuous `F`

`Spherical/FunkHecke.lean` computes `∫ G(⟨ω, η⟩) dσ(ω)` for polynomials `G`.  Weierstrass on
`[−1, 1]` extends it to continuous `G`, and then to an identity of measures: **the image of the
surface measure `σ` of `S^{n−1}` under `ω ↦ ⟨ω, η⟩` is `σ(S^{n−2}) (1 − t²)^{(n−3)/2} dt` on
`[−1, 1]`** for `n ≥ 2` (`2 (1 − t²)^{−1/2} dt` on the circle).  The one-variable form of the
Funk–Hecke constant follows for every `F` continuous on `[−1, 1]`.

## Main results

* `integral_comp_inner_eq_intervalIntegral` — for `n ≥ 2` and `G` continuous on `[−1, 1]`,
  `∫ G(⟨ω, η⟩) dσ(ω) = σ(S^{n−2}) ∫_{−1}^{1} G(t) (1 − t²)^{(n−3)/2} dt`; on the circle
  `integral_comp_inner_two_eq_intervalIntegral`, with `2 (1 − t²)^{−1/2}`.
* `map_inner_eq_withDensity` — **the pushforward of `σ` under `ω ↦ ⟨ω, η⟩`**, `n ≥ 2`, as a
  measure on `ℝ`: Lebesgue measure on `[−1, 1]` with density `σ(S^{n−2}) (1 − t²)^{(n−3)/2}`
  (`map_inner_two_eq_withDensity`: `2 (1 − t²)^{−1/2}` for `n = 2`).
* `integral_comp_inner_eq_intervalIntegral_of_aestronglyMeasurable` (and `_two_`) — the integral
  formula for every `G` a.e. strongly measurable on `[−1, 1]`; no integrability hypothesis (the
  two sides are integrable together, and `0` together otherwise).
* `funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn`,
  `funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn` — **the one-variable Funk–Hecke
  constant** for `F` continuous on `[−1, 1]`:
  `λ_k(F) = σ(S^{n−2}) ∫_{−1}^{1} F(t) C_k^μ(t)/C_k^μ(1) (1 − t²)^{(n−3)/2} dt`,
  `μ = (n − 2)/2`, `n ≥ 3`, and `λ_k(F) = 2 ∫_{−1}^{1} F(t) T_k(t) (1 − t²)^{−1/2} dt` for `n = 2`.
* `integral_comp_inner_mul_sphericalHarmonic_of_continuousOn` — the Funk–Hecke formula for `F`
  continuous on `[−1, 1]` only (`funkHeckeCoefficient_congr_Icc`: `λ_k(F)` sees only `F` on
  `[−1, 1]`).
* Auxiliary: `inner_unitSphere_mem_Icc` (the Icc extension is in `ClassicalAnalysis/`), the identities
  `integral_eval_inner_eq_intervalIntegral` (`n ≥ 2`) and `_two_`, and the density steps
  `integral_comp_inner_eq_of_forall_polynomial`, `map_inner_eq_withDensity_of_forall_polynomial`,
  `integral_comp_inner_eq_of_map_eq`, for any weight `c (1 − t²)^ν`, `ν > −1`.

## The route

For `sup_{[−1, 1]} |G − p| ≤ ε` (`exists_polynomial_near_continuousMap`) the two sides for `G`
differ from those for the polynomial `p`, which agree, by at most `ε σ(S^{n−1})` and
`ε |c| ∫ (1 − t²)^ν` (`|⟨ω, η⟩| ≤ 1`).  Two finite measures on `ℝ` with the same integrals of
bounded continuous functions are equal (`ext_of_forall_integral_eq_of_IsFiniteMeasure`).

## Hypotheses

`n ≥ 2` is exact for the pushforward: on `S⁰ = {±1}` the image of `σ` is `δ₋₁ + δ₁`.  The
Gegenbauer form of `λ_k` needs `n ≥ 3` (`C_k^0 = 0` for `k ≥ 1`), the Chebyshev form `n = 2`.

## Sources

Classical; nothing here is pinned to a page of the sources.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- `⟨ω, η⟩ ∈ [−1, 1]` on the sphere. -/
theorem inner_unitSphere_mem_Icc (ω η : unitSphere n) :
    inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ∈ Icc (-1 : ℝ) 1 := by
  have h := abs_real_inner_le_norm (ω : EuclideanSpace ℝ (Fin n)) η
  rw [mem_unitSphere_iff.1 ω.2, mem_unitSphere_iff.1 η.2, one_mul] at h
  exact abs_le.1 h

/-! ## From polynomials to continuous functions -/

/-- **The density step**: if `∫ p(⟨ω, η⟩) dσ(ω) = c ∫_{−1}^{1} p(t) (1 − t²)^ν dt` for every
real polynomial `p`, `ν > −1`, the same holds for every `G` continuous on `[−1, 1]`. -/
theorem integral_comp_inner_eq_of_forall_polynomial {ν c : ℝ} (hν : -1 < ν) (η : unitSphere n)
    (hpoly : ∀ p : Polynomial ℝ,
      ∫ ω, p.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n =
        c * ∫ t in (-1 : ℝ)..1, p.eval t * (1 - t ^ 2) ^ ν)
    {G : ℝ → ℝ} (hG : ContinuousOn G (Icc (-1) 1)) :
    ∫ ω, G (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n =
      c * ∫ t in (-1 : ℝ)..1, G t * (1 - t ^ 2) ^ ν := by
  have hw := intervalIntegrable_gegenbauerWeight hν
  have hcomp : ∀ H : ℝ → ℝ, ContinuousOn H (Icc (-1) 1) →
      Integrable (fun ω : unitSphere n => H (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))
        (sphereMeasure n) := fun H hH =>
    integrable_sphereMeasure_of_continuous (hH.comp_continuous
      (continuous_subtype_val.inner continuous_const) fun ω => inner_unitSphere_mem_Icc ω η)
  have hint : ∀ H : ℝ → ℝ, ContinuousOn H (Icc (-1) 1) →
      IntervalIntegrable (fun t => H t * (1 - t ^ 2) ^ ν) volume (-1) 1 := fun H hH =>
    hw.continuousOn_mul (by rwa [uIcc_of_le (by norm_num)])
  set W := ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ν
  have hW : 0 ≤ W := intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
    Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  set S := (sphereMeasure n).real univ
  have hS : 0 ≤ S := measureReal_nonneg
  refine eq_of_forall_dist_le fun ε hε => ?_
  set K := S + |c| * W + 1
  have hK : 0 < K := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1) 1 ⟨_, hG.domRestrict⟩ (ε / K)
    (by positivity)
  have hpt : ∀ t ∈ Icc (-1 : ℝ) 1, |G t - p.eval t| ≤ ε / K := fun t ht => by
    have h := ContinuousMap.norm_coe_le_norm
      (p.toContinuousMapOn (Icc (-1 : ℝ) 1) - ⟨_, hG.domRestrict⟩) ⟨t, ht⟩
    simp only [ContinuousMap.sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, ContinuousMap.coe_mk, domRestrict_apply,
      Real.norm_eq_abs] at h
    rw [abs_sub_comm]
    exact h.trans hp.le
  have hpc : ContinuousOn (fun t => p.eval t) (Icc (-1) 1) := p.continuous.continuousOn
  have e : (∫ ω, G (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n) -
      c * ∫ t in (-1 : ℝ)..1, G t * (1 - t ^ 2) ^ ν =
      (∫ ω, (G (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) -
          p.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) ∂sphereMeasure n) -
        c * ∫ t in (-1 : ℝ)..1, (G t - p.eval t) * (1 - t ^ 2) ^ ν := by
    simp_rw [sub_mul]
    rw [integral_sub (hcomp G hG) (hcomp _ hpc),
      intervalIntegral.integral_sub (hint G hG) (hint _ hpc), hpoly p]
    ring
  have h1 : |∫ ω, (G (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) -
      p.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) ∂sphereMeasure n| ≤ ε / K * S := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact hpt _ (inner_unitSphere_mem_Icc ω η))
  have h2 : |∫ t in (-1 : ℝ)..1, (G t - p.eval t) * (1 - t ^ 2) ^ ν| ≤ ε / K * W := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num)
      (Filter.Eventually.of_forall fun t ht => ?_) (hw.const_mul _)
    have hw0 : 0 ≤ (1 - t ^ 2) ^ ν := Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0]
    exact mul_le_mul_of_nonneg_right (hpt t (Ioc_subset_Icc_self ht)) hw0
  rw [Real.dist_eq, e]
  calc _ ≤ _ + |c| * _ := (abs_sub _ _).trans_eq (by rw [abs_mul])
    _ ≤ ε / K * S + |c| * (ε / K * W) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg c))
    _ = ε / K * (S + |c| * W) := by ring
    _ ≤ ε / K * K := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε := div_mul_cancel₀ _ hK.ne'

/-- **The pushforward from the polynomial identity**: under the hypothesis of
`integral_comp_inner_eq_of_forall_polynomial` and `c ≥ 0`, the image of `σ` under
`ω ↦ ⟨ω, η⟩` is `c (1 − t²)^ν dt` on `[−1, 1]`. -/
theorem map_inner_eq_withDensity_of_forall_polynomial {ν c : ℝ} (hν : -1 < ν) (hc : 0 ≤ c)
    (η : unitSphere n)
    (hpoly : ∀ p : Polynomial ℝ,
      ∫ ω, p.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n =
        c * ∫ t in (-1 : ℝ)..1, p.eval t * (1 - t ^ 2) ^ ν) :
    (sphereMeasure n).map (fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
        fun t => ENNReal.ofReal (c * (1 - t ^ 2) ^ ν) := by
  have hφ : Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_subtype_val.inner continuous_const
  have hdm : Measurable fun t : ℝ => ENNReal.ofReal (c * (1 - t ^ 2) ^ ν) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hwI : IntegrableOn (fun t : ℝ => c * (1 - t ^ 2) ^ ν) (Icc (-1) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (intervalIntegrable_gegenbauerWeight hν).const_mul c
  have : IsFiniteMeasure ((volume.restrict (Icc (-1 : ℝ) 1)).withDensity
      fun t => ENNReal.ofReal (c * (1 - t ^ 2) ^ ν)) :=
    isFiniteMeasure_withDensity_ofReal hwI.2
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map hφ.aemeasurable f.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_comp_inner_eq_of_forall_polynomial hν η hpoly f.continuous.continuousOn,
    setIntegral_congr_fun measurableSet_Icc (g := fun t => c * (f t * (1 - t ^ 2) ^ ν))
      fun t ht => by
        rw [ENNReal.toReal_ofReal (mul_nonneg hc (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)),
          smul_eq_mul]
        ring,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul]

/-- The integral formula from the pushforward, for every `G` a.e. strongly measurable on
`[−1, 1]`. -/
theorem integral_comp_inner_eq_of_map_eq {ν c : ℝ} (hc : 0 ≤ c) (η : unitSphere n)
    (hmap : (sphereMeasure n).map
        (fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity
        fun t => ENNReal.ofReal (c * (1 - t ^ 2) ^ ν))
    {G : ℝ → ℝ} (hG : AEStronglyMeasurable G (volume.restrict (Icc (-1 : ℝ) 1))) :
    ∫ ω, G (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n =
      c * ∫ t in (-1 : ℝ)..1, G t * (1 - t ^ 2) ^ ν := by
  have hφ : Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_subtype_val.inner continuous_const
  have hdm : Measurable fun t : ℝ => ENNReal.ofReal (c * (1 - t ^ 2) ^ ν) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hG' : AEStronglyMeasurable G
      ((sphereMeasure n).map fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) := by
    rw [hmap]
    exact hG.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [← integral_map hφ.aemeasurable hG', hmap,
    integral_withDensity_eq_integral_toReal_smul hdm
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    setIntegral_congr_fun measurableSet_Icc (g := fun t => c * (G t * (1 - t ^ 2) ^ ν))
      fun t ht => by
        rw [ENNReal.toReal_ofReal (mul_nonneg hc (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _)),
          smul_eq_mul]
        ring,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_const_mul]

/-! ## The pushforward, `n ≥ 2` -/

/-- The polynomial identity on the circle with the weight written `(1 − t²)^{−1/2}`. -/
theorem integral_eval_inner_two_eq_intervalIntegral (η : unitSphere 2) (p : Polynomial ℝ) :
    ∫ ω, p.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) ∂sphereMeasure 2 =
      2 * ∫ t in (-1 : ℝ)..1, p.eval t * (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [integral_eval_inner_two_eq_gegenbauerIntegral p η, sphereMeasure_real_univ_one,
    gegenbauerIntegral, show (0 : ℝ) - 1 / 2 = -(1 / 2) by norm_num]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _

/-- The polynomial identity of `Spherical/FunkHecke.lean` with the weight written
`(1 − t²)^{(n−3)/2}`, `n ≥ 2` (`σ(S⁰) = 2` and `(1 − t²)^{−1/2}` for `n = 2`). -/
theorem integral_eval_inner_eq_intervalIntegral (hn : 2 ≤ n) (η : unitSphere n)
    (p : Polynomial ℝ) :
    ∫ ω, p.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n =
      (sphereMeasure (n - 1)).real univ *
        ∫ t in (-1 : ℝ)..1, p.eval t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rcases hn.eq_or_lt with rfl | hn3
  · rw [integral_eval_inner_two_eq_intervalIntegral η p,
      show (sphereMeasure (2 - 1)).real univ = 2 from sphereMeasure_real_univ_one]
    norm_num
  rw [integral_eval_inner_eq_gegenbauerIntegral hn3 p η, gegenbauerIntegral,
    show ((n : ℝ) - 2) / 2 - 1 / 2 = ((n : ℝ) - 3) / 2 by ring]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _

/-- **The pushforward of `σ` on continuous functions**, `n ≥ 2`: for `G` continuous on
`[−1, 1]`, `∫ G(⟨ω, η⟩) dσ(ω) = σ(S^{n−2}) ∫_{−1}^{1} G(t) (1 − t²)^{(n−3)/2} dt`. -/
theorem integral_comp_inner_eq_intervalIntegral (hn : 2 ≤ n) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc (-1) 1)) (η : unitSphere n) :
    ∫ ω, G (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n =
      (sphereMeasure (n - 1)).real univ *
        ∫ t in (-1 : ℝ)..1, G t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact integral_comp_inner_eq_of_forall_polynomial (by linarith) η
    (integral_eval_inner_eq_intervalIntegral hn η) hG

/-- **The pushforward of `σ` under `ω ↦ ⟨ω, η⟩`**, `n ≥ 2`: the image measure on `ℝ` is
`σ(S^{n−2}) (1 − t²)^{(n−3)/2} dt` on `[−1, 1]`. -/
theorem map_inner_eq_withDensity (hn : 2 ≤ n) (η : unitSphere n) :
    (sphereMeasure n).map (fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity fun t =>
        ENNReal.ofReal ((sphereMeasure (n - 1)).real univ * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact map_inner_eq_withDensity_of_forall_polynomial (by linarith) measureReal_nonneg η
    (integral_eval_inner_eq_intervalIntegral hn η)

/-- **The integral formula for measurable `G`**, `n ≥ 2`: for `G` a.e. strongly measurable on
`[−1, 1]`, `∫ G(⟨ω, η⟩) dσ(ω) = σ(S^{n−2}) ∫_{−1}^{1} G(t) (1 − t²)^{(n−3)/2} dt`; if either
side is not integrable, neither is the other and both are `0`. -/
theorem integral_comp_inner_eq_intervalIntegral_of_aestronglyMeasurable (hn : 2 ≤ n)
    {G : ℝ → ℝ} (hG : AEStronglyMeasurable G (volume.restrict (Icc (-1 : ℝ) 1)))
    (η : unitSphere n) :
    ∫ ω, G (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n =
      (sphereMeasure (n - 1)).real univ *
        ∫ t in (-1 : ℝ)..1, G t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) :=
  integral_comp_inner_eq_of_map_eq measureReal_nonneg η (map_inner_eq_withDensity hn η) hG

/-! ## The pushforward on the circle, with `σ(S⁰) = 2` -/

/-- **The pushforward of `σ` on continuous functions on the circle**: for `G` continuous on
`[−1, 1]`, `∫_{S¹} G(⟨ω, η⟩) dσ(ω) = 2 ∫_{−1}^{1} G(t) (1 − t²)^{−1/2} dt`. -/
theorem integral_comp_inner_two_eq_intervalIntegral {G : ℝ → ℝ}
    (hG : ContinuousOn G (Icc (-1) 1)) (η : unitSphere 2) :
    ∫ ω, G (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) ∂sphereMeasure 2 =
      2 * ∫ t in (-1 : ℝ)..1, G t * (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) :=
  integral_comp_inner_eq_of_forall_polynomial (by norm_num) η
    (integral_eval_inner_two_eq_intervalIntegral η) hG

/-- **The pushforward of `σ` under `ω ↦ ⟨ω, η⟩` on the circle**: the image measure on `ℝ` is
`2 (1 − t²)^{−1/2} dt` on `[−1, 1]`. -/
theorem map_inner_two_eq_withDensity (η : unitSphere 2) :
    (sphereMeasure 2).map (fun ω : unitSphere 2 => inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) =
      (volume.restrict (Icc (-1 : ℝ) 1)).withDensity fun t =>
        ENNReal.ofReal (2 * (1 - t ^ 2) ^ (-(1 / 2 : ℝ))) :=
  map_inner_eq_withDensity_of_forall_polynomial (by norm_num) (by norm_num) η
    (integral_eval_inner_two_eq_intervalIntegral η)

/-- **The integral formula for measurable `G` on the circle**: for `G` a.e. strongly measurable
on `[−1, 1]`, `∫_{S¹} G(⟨ω, η⟩) dσ(ω) = 2 ∫_{−1}^{1} G(t) (1 − t²)^{−1/2} dt`. -/
theorem integral_comp_inner_two_eq_intervalIntegral_of_aestronglyMeasurable {G : ℝ → ℝ}
    (hG : AEStronglyMeasurable G (volume.restrict (Icc (-1 : ℝ) 1))) (η : unitSphere 2) :
    ∫ ω, G (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) ∂sphereMeasure 2 =
      2 * ∫ t in (-1 : ℝ)..1, G t * (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) :=
  integral_comp_inner_eq_of_map_eq (by norm_num) η (map_inner_two_eq_withDensity η) hG

/-! ## The Funk–Hecke constant for continuous `F` -/

/-- `λ_k(F)` sees only `F` on `[−1, 1]`. -/
theorem funkHeckeCoefficient_congr_Icc {F F' : ℝ → ℝ} (h : EqOn F F' (Icc (-1) 1)) (k : ℕ) :
    funkHeckeCoefficient n k F = funkHeckeCoefficient n k F' := by
  simp only [funkHeckeCoefficient]
  congr 2
  funext η
  congr 1
  funext ω
  rw [h (inner_unitSphere_mem_Icc ω η)]

/-- **The Funk–Hecke formula for `F` continuous on `[−1, 1]`**: for `Y ∈ H_k` and every `η`,
`∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = λ_k(F) Y(η)`.  No hypothesis on `n`. -/
theorem integral_comp_inner_mul_sphericalHarmonic_of_continuousOn {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) {k : ℕ} {Y : unitSphere n → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule n k) (η : unitSphere n) :
    ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * Y ω ∂sphereMeasure n =
      funkHeckeCoefficient n k F * Y η := by
  obtain ⟨F', hF', hFF'⟩ := exists_continuous_eqOn_Icc hF
  rw [funkHeckeCoefficient_congr_Icc hFF', ← integral_comp_inner_mul_sphericalHarmonic hF' hY η]
  congr 1
  funext ω
  rw [hFF' (inner_unitSphere_mem_Icc ω η)]

/-- **The Funk–Hecke constant as a one-variable integral**, `n ≥ 3`, `μ = (n − 2)/2`: for `F`
continuous on `[−1, 1]`,
`λ_k(F) = σ(S^{n−2}) ∫_{−1}^{1} F(t) C_k^μ(t)/C_k^μ(1) (1 − t²)^{(n−3)/2} dt`. -/
theorem funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn (hn : 3 ≤ n) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (k : ℕ) :
    funkHeckeCoefficient n k F =
      (sphereMeasure (n - 1)).real univ *
        ∫ t in (-1 : ℝ)..1, F t * ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t /
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1) *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  obtain ⟨u, hu⟩ := unitSphere_nonempty (by omega : 0 < n)
  set η : unitSphere n := ⟨u, hu⟩
  obtain ⟨F', hF', hFF'⟩ := exists_continuous_eqOn_Icc hF
  rw [funkHeckeCoefficient_congr_Icc hFF', funkHeckeCoefficient_eq_integral_gegenbauerPolynomial
    hn hF' k η, integral_comp_inner_eq_intervalIntegral (by omega) (G := fun t => F' t *
      (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t)
      (hF'.mul (Polynomial.continuous _)).continuousOn η, mul_div_assoc,
    ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [hFF' ht]
  ring

/-- **The Funk–Hecke constant on the circle as a one-variable integral**: for `F` continuous on
`[−1, 1]`, `λ_k(F) = 2 ∫_{−1}^{1} F(t) T_k(t) (1 − t²)^{−1/2} dt`. -/
theorem funkHeckeCoefficient_two_eq_intervalIntegral_of_continuousOn {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (k : ℕ) :
    funkHeckeCoefficient 2 k F =
      2 * ∫ t in (-1 : ℝ)..1, F t * (Polynomial.Chebyshev.T ℝ k).eval t *
        (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨u, hu⟩ := unitSphere_nonempty (by norm_num : 0 < 2)
  set η : unitSphere 2 := ⟨u, hu⟩
  obtain ⟨F', hF', hFF'⟩ := exists_continuous_eqOn_Icc hF
  rw [funkHeckeCoefficient_congr_Icc hFF', funkHeckeCoefficient_two_eq_integral_chebyshev hF' k η,
    integral_comp_inner_two_eq_intervalIntegral (G := fun t => F' t *
      (Polynomial.Chebyshev.T ℝ k).eval t) (hF'.mul (Polynomial.continuous _)).continuousOn η]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by norm_num)] at ht
  simp only [hFF' ht]

end CliffordAnalysis
