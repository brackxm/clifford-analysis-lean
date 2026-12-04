/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.FunkHeckeContinuous
public import ClassicalAnalysis.Fourier.HyperplaneRadon
public import ClassicalAnalysis.PolynomialFischer.HeckeFourier

/-!
# Deans' formula: the Radon transform of `g(r)S_p(ω)`

[BDKD07, (5.4)], from [Deans 1983, §4.3]: for a spherical harmonic `S_p` of degree `p` on
`S^{m−1}`, `m ≥ 3`, `ν = (m − 2)/2`, and a radial part `g` with `r^{m−1}g(r)` integrable,

  `R[g(r)S_p(ω)](n, s) = a_{m−1} S_p(n)/C_p^ν(1) ∫_{|s|}^∞ r^{2ν} g(r) C_p^ν(s/r) (1 − s²/r²)^{ν−1/2} dr`

for almost every `s`.  Against a test function `ψ`, `∫ R[F](n, s)ψ(s) ds = ∫ F(x)ψ(⟨x, n⟩) dx`; in
polar coordinates the inner integral over the sphere is the Funk–Hecke formula
(`Spherical/FunkHecke.lean`) for `ψ(r ·)`, whose constant is a one-variable integral by the
pushforward of `σ` under `ω ↦ ⟨ω, n⟩` (`integral_comp_inner_eq_intervalIntegral`,
`Spherical/FunkHeckeContinuous.lean`); the substitution `s = rt` and Fubini on `{|s| < r}` give
`∫ D(s)ψ(s) ds`, and the two locally integrable functions agree a.e.

* `radialMulSolidHarmonic` — `g(|x|)|x|^{−p}h(x)`, `g(r)S_p(ω)` for `S_p = h|_{S^{m−1}}`;
* `ae_radonTransform_radialMulSolidHarmonic` — **Deans' formula**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Module Real
open scoped ContDiff InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

variable (m) in
/-- **`g(r)S_p(ω)`**, `S_p` the restriction of the solid harmonic `h` to the sphere:
`g(|x|) |x|^{−p} h(x)`. -/
def radialMulSolidHarmonic (p : ℕ) (g : ℝ → ℝ) (h : MvPolynomial (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  g ‖x‖ * ((‖x‖ ^ p)⁻¹ * polyEval h x)

/-- **Deans' formula** [BDKD07, (5.4)], [Deans 1983, §4.3]: for `S_p = h|_{S^{m−1}}`, `h` a solid
harmonic of degree `p`, `m ≥ 3`, `ν = (m − 2)/2`, `g` continuous with `r^{m−1}g(r)` integrable on
`(0, ∞)` and `|n| = 1`, for almost every `s`,
`R[g(r)S_p(ω)](n, s) = a_{m−1} S_p(n)/C_p^ν(1) ∫_{|s|}^∞ r^{2ν} g(r) C_p^ν(s/r)(1 − s²/r²)^{ν−1/2} dr`. -/
theorem ae_radonTransform_radialMulSolidHarmonic {m p : ℕ} (hm : 3 ≤ m) {g : ℝ → ℝ}
    (hg : Continuous g) (hgi : IntegrableOn (fun r => r ^ (m - 1) * g r) (Ioi 0))
    {h : MvPolynomial (Fin m) ℝ} (hh : h ∈ scalarHarmonicSubmodule m p) (η : unitSphere m) :
    ∀ᵐ s : ℝ, radonTransform (η : EuclideanSpace ℝ (Fin m)) (radialMulSolidHarmonic m p g h) s =
      (sphereMeasure (m - 1)).real Set.univ * polyEval h (η : EuclideanSpace ℝ (Fin m)) /
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) p).eval 1 *
        ∫ r in Ioi |s|, r ^ (m - 2) * g r *
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) p).eval (s / r) *
            (1 - s ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2) := by
  set n : EuclideanSpace ℝ (Fin m) := (η : EuclideanSpace ℝ (Fin m)) with hn_def
  have hn : ‖n‖ = 1 := mem_unitSphere_iff.1 η.2
  set C := gegenbauerPolynomial (((m : ℝ) - 2) / 2) p
  set w : ℝ → ℝ := fun t => (1 - t ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2)
  set K := (sphereMeasure (m - 1)).real Set.univ * polyEval h (η : EuclideanSpace ℝ (Fin m)) / C.eval 1
  set G₀ : ℝ × ℝ → ℝ := fun q => (Ioi |q.1|).indicator
    (fun r => r ^ (m - 2) * g r * C.eval (q.1 / r) * w (q.1 / r)) q.2
  have hhom := ((mem_scalarHarmonicSubmodule h).1 hh).1
  -- the function is integrable
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨M, hM0, hM⟩ := exists_abs_polyEval_le_norm_pow hhom
  have hbound : ∀ x : EuclideanSpace ℝ (Fin m), |(‖x‖ ^ p)⁻¹ * polyEval h x| ≤ M := fun x => by
    rcases eq_or_ne (‖x‖ ^ p) 0 with h0 | h0
    · rw [h0, inv_zero, zero_mul, abs_zero]; exact hM0
    · rw [abs_mul, abs_inv, abs_of_nonneg (by positivity)]
      calc (‖x‖ ^ p)⁻¹ * |polyEval h x| ≤ (‖x‖ ^ p)⁻¹ * (M * ‖x‖ ^ p) :=
            mul_le_mul_of_nonneg_left (hM x) (by positivity)
        _ = M := by field_simp
  have hF : Integrable (radialMulSolidHarmonic m p g h) := by
    have hgn : Integrable fun x : EuclideanSpace ℝ (Fin m) => g ‖x‖ :=
      (integrable_fun_norm_addHaar volume (f := g)).2 (by
        simpa [finrank_euclideanSpace_fin, smul_eq_mul] using hgi)
    refine (hgn.norm.const_mul M).mono' ((hg.comp continuous_norm).measurable.mul
      ((continuous_norm.pow p).measurable.inv.mul
        (continuous_polyEval h).measurable)).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [radialMulSolidHarmonic, Real.norm_eq_abs, abs_mul, mul_comm M, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg _)
  -- the kernel `G₀` is integrable on `ℝ × ℝ`
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (C.continuous.continuousOn : ContinuousOn (fun t => C.eval t) (Icc (-1 : ℝ) 1))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨by norm_num, by norm_num⟩)
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hw01 : ∀ t ∈ Icc (-1 : ℝ) 1, 0 ≤ w t ∧ w t ≤ 1 := fun t ht => by
    have h0 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact ⟨Real.rpow_nonneg h0 _, Real.rpow_le_one h0 (by nlinarith) (by linarith)⟩
  have hdiv : ∀ s r : ℝ, |s| < r → s / r ∈ Icc (-1 : ℝ) 1 := fun s r hsr => by
    have hr : 0 < r := lt_of_le_of_lt (abs_nonneg s) hsr
    rw [mem_Icc, le_div_iff₀ hr, div_le_iff₀ hr]
    constructor <;> linarith [abs_lt.1 hsr]
  have hG₀b : ∀ q : ℝ × ℝ, ‖G₀ q‖ ≤
      {q : ℝ × ℝ | |q.1| < q.2}.indicator (fun q => B * ‖q.2 ^ (m - 2) * g q.2‖) q := fun q => by
    simp only [G₀, Set.indicator_apply, mem_Ioi, Set.mem_ofPred_eq]
    split_ifs with hq
    · have ht := hdiv q.1 q.2 hq
      have h1 : |C.eval (q.1 / q.2)| ≤ B := by simpa [Real.norm_eq_abs] using hB _ ht
      have h2 : |w (q.1 / q.2)| ≤ 1 := by
        rw [abs_of_nonneg (hw01 _ ht).1]; exact (hw01 _ ht).2
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, mul_comm B]
      calc |q.2 ^ (m - 2) * g q.2| * |C.eval (q.1 / q.2)| * |w (q.1 / q.2)|
          ≤ |q.2 ^ (m - 2) * g q.2| * B * 1 := by
            gcongr
        _ = |q.2 ^ (m - 2) * g q.2| * B := mul_one _
    · simp
  have hG₀m : StronglyMeasurable G₀ := by
    have e : G₀ = {q : ℝ × ℝ | |q.1| < q.2}.indicator
        (fun q => q.2 ^ (m - 2) * g q.2 * C.eval (q.1 / q.2) * w (q.1 / q.2)) := funext fun q => by
      simp only [G₀, Set.indicator_apply, mem_Ioi, Set.mem_ofPred_eq]
    rw [e]
    refine (Measurable.indicator ?_ (measurableSet_lt (continuous_abs.measurable.comp measurable_fst) measurable_snd)).stronglyMeasurable
    have hdm : Measurable fun q : ℝ × ℝ => q.1 / q.2 := measurable_fst.div measurable_snd
    exact (((measurable_snd.pow_const _).mul (hg.measurable.comp measurable_snd)).mul
      (C.continuous.measurable.comp hdm)).mul
        (((measurable_const.sub (hdm.pow_const 2)).pow_const _))
  have hfib : ∀ s r : ℝ, ‖G₀ (s, r)‖ ≤
      (Icc (-|r|) |r|).indicator (fun _ => B * ‖r ^ (m - 2) * g r‖) s := fun s r => by
    refine (hG₀b (s, r)).trans ?_
    by_cases h1 : |s| < r
    · have h2 : s ∈ Icc (-|r|) |r| := by
        have := abs_lt.1 (h1.trans_le (le_abs_self r))
        exact ⟨this.1.le, this.2.le⟩
      rw [Set.indicator_of_mem (show (s, r) ∈ {q : ℝ × ℝ | |q.1| < q.2} from h1),
        Set.indicator_of_mem h2]
    · rw [Set.indicator_of_notMem (show (s, r) ∉ {q : ℝ × ℝ | |q.1| < q.2} from h1)]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hB0 (norm_nonneg _)) _
  have hfibi : ∀ r : ℝ, Integrable
      ((Icc (-|r|) |r|).indicator (fun _ => B * ‖r ^ (m - 2) * g r‖)) :=
    fun r => (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hG₀ : Integrable G₀ (volume.prod volume) := by
    refine (integrable_prod_iff' hG₀m.aestronglyMeasurable).2 ⟨Eventually.of_forall fun r =>
      (hfibi r).mono' (hG₀m.comp_measurable measurable_prodMk_right).aestronglyMeasurable
        (Eventually.of_forall fun s => hfib s r), ?_⟩
    have hgr : IntegrableOn (fun r => 2 * B * ‖r ^ (m - 1) * g r‖) (Ioi 0) :=
      hgi.norm.const_mul (2 * B)
    refine ((integrable_indicator_iff measurableSet_Ioi).2 hgr).mono'
      (hG₀m.norm.integral_prod_left').aestronglyMeasurable (Eventually.of_forall fun r => ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    rcases le_or_gt r 0 with hr | hr
    · have h0 : ∀ s, G₀ (s, r) = 0 := fun s => by
        simp only [G₀]
        exact Set.indicator_of_notMem (fun h : |s| < r => by linarith [abs_nonneg s]) _
      simp only [h0, norm_zero, integral_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
    · rw [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
      refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hfibi r)
        (Eventually.of_forall fun s => hfib s r)).trans_eq ?_
      rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [abs_nonneg r]), abs_of_pos hr, smul_eq_mul,
        norm_mul, norm_mul, norm_pow, norm_pow, show m - 1 = (m - 2) + 1 by omega, pow_succ,
        Real.norm_of_nonneg hr.le]
      ring

  -- the pairing with a test function
  have hpair : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ s, ψ s • radonTransform n (radialMulSolidHarmonic m p g h) s =
        ∫ s, ψ s • (K * ∫ r, G₀ (s, r)) := by
    intro ψ hψ hψc
    obtain ⟨c, hc⟩ := hψ.continuous.bounded_above_of_compact_support hψc
    set F := radialMulSolidHarmonic m p g h
    set Φ : EuclideanSpace ℝ (Fin m) → ℝ := fun x => F x * ψ ⟪x, n⟫_ℝ
    have hΦ : Integrable Φ := hF.mul_bdd
      (hψ.continuous.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
      (Eventually.of_forall fun x => hc _)
    set Y := scalarSphereRestrict m h
    have hY : Y ∈ sphericalHarmonicSubmodule m p := Submodule.mem_map_of_mem hh
    have hYe : ∀ ζ : unitSphere m, Y ζ = polyEval h ζ := fun ζ => rfl
    set a := (sphereMeasure (m - 1)).real Set.univ
    -- the inner integral over the sphere
    have hsph : ∀ r : ℝ, 0 < r → ∫ ζ, Φ (r • (ζ : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m =
        K * (r * (r⁻¹ * ∫ t in (-1 : ℝ)..1, ψ (r * t) * C.eval t * (1 - t ^ 2) ^ (((m : ℝ) - 3) /
          2))) * g r := by
      intro r hr
      have hcont : Continuous fun t => ψ (r * t) := hψ.continuous.comp (continuous_const.mul
        continuous_id)
      have e1 : ∀ ζ : unitSphere m, Φ (r • (ζ : EuclideanSpace ℝ (Fin m))) =
          g r * (ψ (r * inner ℝ (ζ : EuclideanSpace ℝ (Fin m)) n) * Y ζ) := fun ζ => by
        have hζ : ‖(ζ : EuclideanSpace ℝ (Fin m))‖ = 1 := mem_unitSphere_iff.1 ζ.2
        simp only [Φ, F, radialMulSolidHarmonic, norm_smul, hζ, mul_one, Real.norm_of_nonneg hr.le,
          polyEval_smul hhom, real_inner_smul_left, hYe]
        rw [← mul_assoc ((r ^ p)⁻¹), inv_mul_cancel₀ (pow_ne_zero p hr.ne'), one_mul]
        ring
      simp_rw [e1]
      rw [integral_const_mul, integral_comp_inner_mul_sphericalHarmonic hcont hY η,
        funkHeckeCoefficient_eq_integral_gegenbauerPolynomial hm hcont p η,
        integral_comp_inner_eq_intervalIntegral (by omega) (G := fun t => ψ (r * t) * C.eval t)
          (hcont.mul C.continuous).continuousOn η, hYe]
      rw [← mul_assoc r, mul_inv_cancel₀ hr.ne', one_mul]
      simp only [K]
      ring
    -- the substitution `s = rt`
    have hsub : ∀ r : ℝ, 0 < r → ∫ t in (-1 : ℝ)..1, ψ (r * t) * C.eval t *
        (1 - t ^ 2) ^ (((m : ℝ) - 3) / 2) =
        r⁻¹ * ∫ s in Ioo (-r) r, ψ s * C.eval (s / r) * w (s / r) := by
      intro r hr
      have e := intervalIntegral.integral_comp_mul_left
        (fun s => ψ s * C.eval (s / r) * w (s / r)) hr.ne' (a := -1) (b := 1)
      simp only [mul_div_cancel_left₀ _ hr.ne', mul_neg, mul_one, smul_eq_mul] at e
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith), ← e]
      congr 1; funext t
      simp only [w, show ((m : ℝ) - 2) / 2 - 1 / 2 = ((m : ℝ) - 3) / 2 by ring]
    -- the left side in polar coordinates
    have hL : ∫ s, ψ s • radonTransform n F s =
        ∫ r in Ioi (0 : ℝ), K * (r ^ (m - 2) * g r * ∫ s in Ioo (-r) r,
          ψ s * C.eval (s / r) * w (s / r)) := by
      calc ∫ s, ψ s • radonTransform n F s = ∫ s, radonTransform n F s * ψ s := by
            congr 1; funext s; rw [smul_eq_mul, mul_comm]
        _ = ∫ x, Φ x := integral_radonTransform_mul hn hF hψ.continuous hc
        _ = ∫ r in Ioi (0 : ℝ), r ^ (m - 1) • ∫ ζ, Φ (r • (ζ : EuclideanSpace ℝ (Fin m)))
              ∂sphereMeasure m := by
            have hP := integral_eq_integral_Ioi_integral_unitSphere (n := m) (by omega)
              (f := Φ ∘ (euclideanSpaceEquiv m).symm)
              (measurePreserving_euclideanSpaceEquiv_symm.integrable_comp_emb
                (euclideanSpaceEquiv m).symm.toHomeomorph.measurableEmbedding |>.2 hΦ)
            rw [← integral_euclideanSpaceEquiv] at hP
            simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply,
              map_smul] at hP
            exact hP
        _ = _ := by
            refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
            rw [hsph r hr, hsub r hr, smul_eq_mul, show m - 1 = (m - 2) + 1 by omega, pow_succ]
            field_simp
    have hΨ : Integrable (Function.uncurry fun s r => ψ s * G₀ (s, r)) (volume.prod volume) :=
      hG₀.bdd_mul (c := c) (hψ.continuous.comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun q => hc _)
    have hfib : ∀ r : ℝ, ∫ s, ψ s * G₀ (s, r) = (Ioi (0 : ℝ)).indicator (fun r => r ^ (m - 2) *
        g r * ∫ s in Ioo (-r) r, ψ s * C.eval (s / r) * w (s / r)) r := fun r => by
      have e : (fun s => ψ s * G₀ (s, r)) = (Ioo (-r) r).indicator
          (fun s => r ^ (m - 2) * g r * (ψ s * C.eval (s / r) * w (s / r))) := funext fun s => by
        simp only [G₀, Set.indicator_apply, mem_Ioi, mem_Ioo, abs_lt]
        split_ifs <;> ring
      rw [e, integral_indicator measurableSet_Ioo, integral_const_mul]
      rcases le_or_gt r 0 with hr | hr
      · rw [Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from not_lt.2 hr),
          Ioo_eq_empty (by linarith), Measure.restrict_empty, integral_zero_measure, mul_zero]
      · rw [Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
    rw [hL, integral_const_mul]
    calc K * ∫ r in Ioi (0 : ℝ), r ^ (m - 2) * g r * ∫ s in Ioo (-r) r,
          ψ s * C.eval (s / r) * w (s / r)
        = K * ∫ r, ∫ s, ψ s * G₀ (s, r) := by
          rw [← integral_indicator measurableSet_Ioi]
          simp only [hfib]
      _ = K * ∫ s, ∫ r, ψ s * G₀ (s, r) := by
          rw [integral_integral_swap hΨ]
      _ = ∫ s, ψ s • (K * ∫ r, G₀ (s, r)) := by
          rw [← integral_const_mul]
          congr 1; funext s
          rw [smul_eq_mul, integral_const_mul]
          ring
  have hD : Integrable fun s => K * ∫ r, G₀ (s, r) := hG₀.integral_prod_left.const_mul K
  filter_upwards [ae_eq_of_integral_contDiff_smul_eq
    (integrable_radonTransform hn hF).locallyIntegrable hD.locallyIntegrable hpair] with s hs
  rw [hs]
  congr 1
  simp only [G₀]
  rw [integral_indicator measurableSet_Ioi]
  congr 1
  funext r
  simp only [w, div_pow]

end CliffordAnalysis
