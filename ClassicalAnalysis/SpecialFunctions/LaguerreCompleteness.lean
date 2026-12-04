/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SpecialFunctions.HypergeometricIntegrals
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The completeness of the generalized Laguerre polynomials

Clifford-free.  For `α > −1` the generalized Laguerre polynomials `L_n^α` (`generalizedLaguerre`)
"constitute an orthogonal basis for `L²([0, ∞[, x^α e^{−x})`" [BDeSS04, §3, p. 6].  The orthogonality
is `integral_laguerre_mul_laguerre`; here is the completeness.

## Main results

* `integral_weight_mul_eval_mul_eq_zero` — if `∫₀^∞ e^{−t} t^α L_n^α(t) f(t) dt = 0` for every `n`, then
  `∫₀^∞ e^{−t} t^α P(t) f(t) dt = 0` for every polynomial `P` (`L_n^α` has degree `n`);
* `ae_eq_zero_of_integral_pow_mul_eq_zero` — a function `G` on `(0, ∞)` with `e^{s t} G(t)`
  integrable for `|s| < 1/2` and all moments `∫₀^∞ tⁿ G(t) dt = 0` vanishes almost everywhere;
* `ae_eq_zero_of_integral_laguerre_mul_eq_zero` — **the completeness**: an `f` with
  `∫₀^∞ e^{−t} t^α f² < ∞` orthogonal to every `L_n^α` vanishes almost everywhere;
* `laguerreHilbertBasis` — the normalized `L_n^α` form a Hilbert basis of `L²((0, ∞), t^α e^{−t} dt)`.

The proof of `ae_eq_zero_of_integral_pow_mul_eq_zero` is the classical one through the
exponential moments: the positive and negative parts `G^±` define finite measures `μ^±` whose complex
moment-generating functions `z ↦ ∫ e^{z t} dμ^±` are holomorphic on the strip `|Re z| < 1/2`
(`ProbabilityTheory.analyticOnNhd_complexMGF`); their Taylor series at `0` have the moments as
coefficients, so they agree on the disc `|z| < 1/2` (`Complex.taylorSeries_eq_on_ball'`), hence on
the strip, in particular on the imaginary axis, where they are the characteristic functions; so
`μ⁺ = μ⁻` (`MeasureTheory.Measure.ext_of_charFun`) and `G⁺ = G⁻` almost everywhere.  For
`G = e^{−t} t^α f` the exponential integrability is Cauchy–Schwarz,
`e^{st}|G| ≤ (e^{−t} t^α f² + t^α e^{−(1 − 2s)t})/2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Set ProbabilityTheory Complex Filter

namespace ClassicalAnalysis

/-! ### Integrability against the Laguerre weight -/

/-- `t^α e^{−(1 − 2s)t}` is integrable on `(0, ∞)` for `α > −1`, `s < 1/2`. -/
theorem integrableOn_weight_mul_exp_two_mul {α s : ℝ} (hα : -1 < α) (hs : s < 1 / 2) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ α * Real.exp (2 * s * t)) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_rpow hα one_pos (b := 1 - 2 * s) (by linarith)).congr_fun
    (fun t ht => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]
  rw [mul_comm (Real.exp (-t)), mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `e^{st} e^{−t} t^α f` is integrable on `(0, ∞)` when `e^{−t} t^α f²` is, `α > −1`, `s < 1/2`:
`e^{st}|f| ≤ (f² + e^{2st})/2`. -/
theorem integrableOn_exp_mul_weight_mul {α s : ℝ} (hα : -1 < α) (hs : s < 1 / 2) {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : Integrable (fun t => Real.exp (-t) * t ^ α * f t ^ 2) (volume.restrict (Ioi 0))) :
    Integrable (fun t => Real.exp (s * t) * (Real.exp (-t) * t ^ α * f t))
      (volume.restrict (Ioi 0)) := by
  refine ((hf.add (integrableOn_weight_mul_exp_two_mul hα hs)).div_const 2).mono' ?_ ?_
  · refine AEStronglyMeasurable.mul (by fun_prop) (AEStronglyMeasurable.mul ?_ hfm)
    exact (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (measurable_id.pow_const α).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : (0 : ℝ) < t := ht
    have hw : 0 ≤ Real.exp (-t) * t ^ α := by positivity
    have he : Real.exp (2 * s * t) = Real.exp (s * t) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hw, he]
    have h2 : Real.exp (s * t) * |f t| ≤ (f t ^ 2 + Real.exp (s * t) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f t| - Real.exp (s * t)), sq_abs (f t)]
    calc Real.exp (s * t) * ((Real.exp (-t) * t ^ α) * |f t|)
        = (Real.exp (-t) * t ^ α) * (Real.exp (s * t) * |f t|) := by ring
      _ ≤ (Real.exp (-t) * t ^ α) * ((f t ^ 2 + Real.exp (s * t) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h2 hw
      _ = _ := by ring

/-- `e^{−t} t^α P(t) f(t)` is integrable on `(0, ∞)` for every polynomial `P` when `e^{−t} t^α f²`
is, `α > −1`: `|P f| ≤ (f² + P²)/2`. -/
theorem integrableOn_weight_mul_eval_mul {α : ℝ} (hα : -1 < α) (P : ℝ[X]) {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : Integrable (fun t => Real.exp (-t) * t ^ α * f t ^ 2) (volume.restrict (Ioi 0))) :
    Integrable (fun t => Real.exp (-t) * t ^ α * P.eval t * f t) (volume.restrict (Ioi 0)) := by
  refine ((hf.add (integrableOn_rpow_mul_exp_neg_mul_eval hα (P ^ 2))).div_const 2).mono' ?_ ?_
  · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ (P.continuous.aestronglyMeasurable)) hfm
    exact (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (measurable_id.pow_const α).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht : (0 : ℝ) < t := ht
    have hw : 0 ≤ Real.exp (-t) * t ^ α := by positivity
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hw, eval_pow,
      mul_comm (t ^ α) (Real.exp (-t))]
    have h2 : |P.eval t| * |f t| ≤ (f t ^ 2 + P.eval t ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f t| - |P.eval t|), sq_abs (f t), sq_abs (P.eval t)]
    calc (Real.exp (-t) * t ^ α) * |P.eval t| * |f t|
        = (Real.exp (-t) * t ^ α) * (|P.eval t| * |f t|) := by ring
      _ ≤ (Real.exp (-t) * t ^ α) * ((f t ^ 2 + P.eval t ^ 2) / 2) :=
          mul_le_mul_of_nonneg_left h2 hw
      _ = _ := by ring

/-! ### From the Laguerre polynomials to all polynomials -/

/-- The leading coefficient of `L_n^α` is `(−1)ⁿ/n! ≠ 0`. -/
theorem coeff_generalizedLaguerre_self (α : ℝ) (n : ℕ) :
    (generalizedLaguerre α n).coeff n = (-1) ^ n / n.factorial := by
  rw [coeff_generalizedLaguerre, ite_eq_left le_rfl, Nat.sub_self, Ring.choose_zero_right, mul_one]

/-- If `∫₀^∞ e^{−t} t^α L_n^α(t) f(t) dt = 0` for every `n`, then `∫₀^∞ e^{−t} t^α P(t) f(t) dt = 0`
for every polynomial `P`, `α > −1`. -/
theorem integral_weight_mul_eval_mul_eq_zero {α : ℝ} (hα : -1 < α) {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : Integrable (fun t => Real.exp (-t) * t ^ α * f t ^ 2) (volume.restrict (Ioi 0)))
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ),
      Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t * f t = 0) (P : ℝ[X]) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ α * P.eval t * f t = 0 := by
  suffices key : ∀ n : ℕ, ∀ P : ℝ[X], P.natDegree ≤ n →
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ α * P.eval t * f t = 0 from key _ P le_rfl
  intro n
  induction n with
  | zero =>
    intro P hP
    rw [eq_C_of_natDegree_le_zero hP]
    have h0 := h 0
    simp only [generalizedLaguerre_zero, eval_one, mul_one] at h0
    simp only [eval_C]
    simp_rw [mul_right_comm _ (P.coeff 0)]
    rw [integral_mul_const, h0, zero_mul]
  | succ n ih =>
    intro P hP
    set c := P.coeff (n + 1) / (generalizedLaguerre α (n + 1)).coeff (n + 1)
    have hc0 : (generalizedLaguerre α (n + 1)).coeff (n + 1) ≠ 0 := by
      rw [coeff_generalizedLaguerre_self]; positivity
    set Q := P - C c * generalizedLaguerre α (n + 1)
    have hQ : Q.natDegree ≤ n := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rcases (Nat.succ_le_of_lt (by exact_mod_cast hN : n < N)).eq_or_lt with hN' | hN'
      · subst hN'
        simp only [Q, coeff_sub, coeff_C_mul, c]
        field_simp
        ring
      · simp only [Q, coeff_sub, coeff_C_mul]
        rw [coeff_eq_zero_of_natDegree_lt (hP.trans_lt hN'),
          coeff_eq_zero_of_natDegree_lt ((natDegree_generalizedLaguerre_le α _).trans_lt hN')]
        ring
    have hPQ : P = Q + C c * generalizedLaguerre α (n + 1) := by simp [Q]
    have hev : ∀ t, Real.exp (-t) * t ^ α * P.eval t * f t =
        Real.exp (-t) * t ^ α * Q.eval t * f t +
          c * (Real.exp (-t) * t ^ α * (generalizedLaguerre α (n + 1)).eval t * f t) := by
      intro t; rw [hPQ, eval_add, eval_mul, eval_C]; ring
    simp_rw [hev]
    rw [integral_add (integrableOn_weight_mul_eval_mul hα Q hfm hf)
      ((integrableOn_weight_mul_eval_mul hα _ hfm hf).const_mul c), integral_const_mul, ih Q hQ,
      h (n + 1), mul_zero, add_zero]

/-! ### Moments determine a function with exponential moments -/

section Moments

variable {D : ℝ → ℝ}

/-- The measure `D⁺ dt` on `(0, ∞)`. -/
def ioiPosPartMeasure (D : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (D t)

/-- `D⁺ dt` is finite for `D` integrable on `(0, ∞)`. -/
theorem isFiniteMeasure_ioiPosPartMeasure (hD : Integrable D (volume.restrict (Ioi 0))) :
    IsFiniteMeasure (ioiPosPartMeasure D) :=
  isFiniteMeasure_withDensity_ofReal hD.2

/-- `g` is integrable against `D⁺ dt` iff `D⁺ g` is integrable on `(0, ∞)`. -/
theorem integrable_ioiPosPartMeasure_iff (hD : AEStronglyMeasurable D (volume.restrict (Ioi 0)))
    {g : ℝ → ℝ} : Integrable g (ioiPosPartMeasure D) ↔
      Integrable (fun t => max (D t) 0 * g t) (volume.restrict (Ioi 0)) := by
  rw [ioiPosPartMeasure, integrable_withDensity_iff_integrable_smul₀'
    (f := fun t => ENNReal.ofReal (D t)) hD.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- `∫ g d(D⁺ dt) = ∫₀^∞ D⁺ g`. -/
theorem integral_ioiPosPartMeasure (hD : AEStronglyMeasurable D (volume.restrict (Ioi 0)))
    (g : ℝ → ℝ) : ∫ t, g t ∂ioiPosPartMeasure D = ∫ t in Ioi 0, max (D t) 0 * g t := by
  rw [ioiPosPartMeasure, integral_withDensity_eq_integral_toReal_smul₀
    (f := fun t => ENNReal.ofReal (D t)) hD.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

/-- If `e^{st} D(t)` is integrable on `(0, ∞)` for `|s| < 1/2`, then `]−1/2, 1/2[` lies in the
interior of the set of `s` with `e^{st}` integrable against `D⁺ dt`. -/
theorem Ioo_subset_interior_integrableExpSet_ioiPosPartMeasure
    (hD : AEStronglyMeasurable D (volume.restrict (Ioi 0)))
    (hexp : ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      Integrable (fun t => Real.exp (s * t) * D t) (volume.restrict (Ioi 0))) :
    Ioo (-(1 / 2) : ℝ) (1 / 2) ⊆ interior (integrableExpSet id (ioiPosPartMeasure D)) := by
  rw [← isOpen_Ioo.interior_eq]
  refine interior_mono fun s hs => ?_
  change Integrable _ _
  rw [integrable_ioiPosPartMeasure_iff hD]
  refine (hexp s hs).norm.mono' ?_ (Eventually.of_forall fun t => ?_)
  · exact (hD.aemeasurable.max aemeasurable_const).aestronglyMeasurable.mul (by fun_prop)
  · simp only [id, Real.norm_eq_abs, norm_mul, abs_of_pos (Real.exp_pos _)]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)) (Real.exp_pos _).le

/-- If `e^{st} D(t)` is integrable on `(0, ∞)` for `|s| < 1/2`, then so is `D⁺(t) tⁿ`. -/
theorem integrable_max_mul_pow_of_integrable_exp (hD : AEStronglyMeasurable D (volume.restrict (Ioi 0)))
    (hexp : ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      Integrable (fun t => Real.exp (s * t) * D t) (volume.restrict (Ioi 0))) (n : ℕ) :
    Integrable (fun t => max (D t) 0 * t ^ n) (volume.restrict (Ioi 0)) := by
  have h0 := Ioo_subset_interior_integrableExpSet_ioiPosPartMeasure hD hexp
    (show (0 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2) by norm_num)
  exact (integrable_ioiPosPartMeasure_iff hD).1 (integrable_pow_of_mem_interior_integrableExpSet h0 n)

/-- The complex moment-generating function of `D⁺ dt` has the moments `∫₀^∞ tⁿ D⁺(t) dt` as its
iterated derivatives at `0`. -/
theorem iteratedDeriv_complexMGF_ioiPosPartMeasure
    (hD : AEStronglyMeasurable D (volume.restrict (Ioi 0)))
    (hexp : ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      Integrable (fun t => Real.exp (s * t) * D t) (volume.restrict (Ioi 0))) (n : ℕ) :
    iteratedDeriv n (complexMGF id (ioiPosPartMeasure D)) 0 =
      ((∫ t in Ioi 0, max (D t) 0 * t ^ n : ℝ) : ℂ) := by
  have h0 := Ioo_subset_interior_integrableExpSet_ioiPosPartMeasure hD hexp
    (show (0 : ℝ) ∈ Ioo (-(1 / 2)) (1 / 2) by norm_num)
  rw [iteratedDeriv_complexMGF (by simpa using h0) n, ← integral_ioiPosPartMeasure hD]
  simp only [id, zero_mul, Complex.exp_zero, mul_one]
  rw [← integral_complex_ofReal]
  simp

/-- **Moments determine a function with exponential moments**: a `G` on `(0, ∞)` with
`e^{st} G(t)` integrable for `|s| < 1/2` and `∫₀^∞ tⁿ G(t) dt = 0` for every `n` vanishes almost
everywhere. -/
theorem ae_eq_zero_of_integral_pow_mul_eq_zero {G : ℝ → ℝ}
    (hGm : AEStronglyMeasurable G (volume.restrict (Ioi 0)))
    (hexp : ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      Integrable (fun t => Real.exp (s * t) * G t) (volume.restrict (Ioi 0)))
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ), t ^ n * G t = 0) :
    G =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hG : Integrable G (volume.restrict (Ioi 0)) := by
    simpa using hexp 0 (by norm_num)
  have hGm' : AEStronglyMeasurable (fun t => -G t) (volume.restrict (Ioi 0)) := hGm.neg
  have hexp' : ∀ s ∈ Ioo (-(1 / 2) : ℝ) (1 / 2),
      Integrable (fun t => Real.exp (s * t) * -G t) (volume.restrict (Ioi 0)) := fun s hs => by
    exact (hexp s hs).neg.congr (Eventually.of_forall fun t => by simp)
  have := isFiniteMeasure_ioiPosPartMeasure hG
  have := isFiniteMeasure_ioiPosPartMeasure (D := fun t => -G t) hG.neg
  set μp := ioiPosPartMeasure G
  set μn := ioiPosPartMeasure fun t => -G t
  -- the moments agree
  have hmom : ∀ n : ℕ, iteratedDeriv n (complexMGF id μp) 0 = iteratedDeriv n (complexMGF id μn) 0 := by
    intro n
    rw [iteratedDeriv_complexMGF_ioiPosPartMeasure hGm hexp,
      iteratedDeriv_complexMGF_ioiPosPartMeasure hGm' hexp']
    congr 1
    rw [← sub_eq_zero, ← integral_sub (integrable_max_mul_pow_of_integrable_exp hGm hexp n)
      (integrable_max_mul_pow_of_integrable_exp hGm' hexp' n)]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (h n)
    have := max_zero_sub_max_neg_zero_eq_self (G t)
    rw [← sub_mul, this, mul_comm]
  -- the strip
  set S : Set ℂ := {z | z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)}
  have hSp : S ⊆ {z | z.re ∈ interior (integrableExpSet id μp)} := fun z hz =>
    Ioo_subset_interior_integrableExpSet_ioiPosPartMeasure hGm hexp hz
  have hSn : S ⊆ {z | z.re ∈ interior (integrableExpSet id μn)} := fun z hz =>
    Ioo_subset_interior_integrableExpSet_ioiPosPartMeasure hGm' hexp' hz
  have hball : Metric.ball (0 : ℂ) (1 / 2) ⊆ S := fun z hz => by
    have h1 := Complex.abs_re_le_norm z
    rw [Metric.mem_ball, dist_zero_right] at hz
    have h2 := abs_lt.1 (h1.trans_lt hz)
    exact ⟨h2.1, h2.2⟩
  have heqball : EqOn (complexMGF id μp) (complexMGF id μn) (Metric.ball 0 (1 / 2)) := by
    intro z hz
    rw [← Complex.taylorSeries_eq_on_ball' hz (differentiableOn_complexMGF.mono (hball.trans hSp)),
      ← Complex.taylorSeries_eq_on_ball' hz (differentiableOn_complexMGF.mono (hball.trans hSn))]
    simp_rw [hmom]
  have hSc : IsPreconnected S :=
    ((convex_Ioo (-(1 / 2) : ℝ) (1 / 2)).linear_preimage Complex.reLm).isPreconnected
  have heqS : EqOn (complexMGF id μp) (complexMGF id μn) S :=
    (analyticOnNhd_complexMGF.mono hSp).eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_complexMGF.mono hSn) hSc (z₀ := 0) (by simp [S])
      (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 (by norm_num)) heqball)
  have hμ : μp = μn := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [← complexMGF_id_mul_I, ← complexMGF_id_mul_I]
    exact heqS (by simp [S])
  have hae := (withDensity_eq_iff hGm.aemeasurable.ennreal_ofReal hGm'.aemeasurable.ennreal_ofReal
    hG.lintegral_lt_top.ne).1 hμ
  filter_upwards [hae] with t ht
  simp only [Pi.zero_apply]
  rcases le_total (G t) 0 with h1 | h1
  · rw [ENNReal.ofReal_of_nonpos h1, eq_comm, ENNReal.ofReal_eq_zero] at ht
    linarith
  · rw [ENNReal.ofReal_of_nonpos (by linarith : -G t ≤ 0), ENNReal.ofReal_eq_zero] at ht
    linarith

end Moments

/-! ### The completeness -/

/-- **The completeness of the generalized Laguerre polynomials** [BDeSS04, §3, p. 6], `α > −1`: a
measurable `f` on `(0, ∞)` with `∫₀^∞ e^{−t} t^α f(t)² dt < ∞` and
`∫₀^∞ e^{−t} t^α L_n^α(t) f(t) dt = 0` for every `n` vanishes almost everywhere. -/
theorem ae_eq_zero_of_integral_laguerre_mul_eq_zero {α : ℝ} (hα : -1 < α) {f : ℝ → ℝ}
    (hfm : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hf : Integrable (fun t => Real.exp (-t) * t ^ α * f t ^ 2) (volume.restrict (Ioi 0)))
    (h : ∀ n : ℕ, ∫ t in Ioi (0 : ℝ),
      Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t * f t = 0) :
    f =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have hGm : AEStronglyMeasurable (fun t => Real.exp (-t) * t ^ α * f t)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (measurable_id.pow_const α).aestronglyMeasurable).mul hfm
  have hG := ae_eq_zero_of_integral_pow_mul_eq_zero hGm
    (fun s hs => integrableOn_exp_mul_weight_mul hα hs.2 hfm hf) fun n => by
      refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans
        (integral_weight_mul_eval_mul_eq_zero hα hfm hf h (X ^ n : ℝ[X]))
      simp only [eval_pow, eval_X]
      ring
  filter_upwards [hG, ae_restrict_mem measurableSet_Ioi] with t ht htp
  have htp : (0 : ℝ) < t := htp
  have hw : Real.exp (-t) * t ^ α ≠ 0 := by positivity
  exact (mul_eq_zero.1 ht).resolve_left hw

/-! ### The Hilbert basis -/

/-- The Laguerre measure `t^α e^{−t} dt` on `(0, ∞)`. -/
def laguerreMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (Real.exp (-t) * t ^ α)

/-- The density `t ↦ e^{−t} t^α` is measurable. -/
theorem measurable_laguerreDensity (α : ℝ) :
    Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-t) * t ^ α) :=
  ENNReal.measurable_ofReal.comp
    ((Real.continuous_exp.comp (continuous_neg (G := ℝ))).measurable.mul (measurable_id.pow_const α))

/-- `g` is integrable against `t^α e^{−t} dt` iff `e^{−t} t^α g` is integrable on `(0, ∞)`. -/
theorem integrable_laguerreMeasure_iff (α : ℝ) {g : ℝ → ℝ} :
    Integrable g (laguerreMeasure α) ↔
      Integrable (fun t => Real.exp (-t) * t ^ α * g t) (volume.restrict (Ioi 0)) := by
  rw [laguerreMeasure, integrable_withDensity_iff (measurable_laguerreDensity α)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : (0 : ℝ) < t := ht
  rw [ENNReal.toReal_ofReal (by positivity), mul_comm]

/-- `∫ g d(t^α e^{−t} dt) = ∫₀^∞ e^{−t} t^α g`. -/
theorem integral_laguerreMeasure (α : ℝ) (g : ℝ → ℝ) :
    ∫ t, g t ∂laguerreMeasure α = ∫ t in Ioi 0, Real.exp (-t) * t ^ α * g t := by
  rw [laguerreMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_laguerreDensity α)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : (0 : ℝ) < t := ht
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

/-- Lebesgue measure on `(0, ∞)` is absolutely continuous with respect to `t^α e^{−t} dt`. -/
theorem absolutelyContinuous_laguerreMeasure (α : ℝ) :
    volume.restrict (Ioi 0) ≪ laguerreMeasure α := by
  refine withDensity_absolutelyContinuous' (measurable_laguerreDensity α).aemeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht : (0 : ℝ) < t := ht
  rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  positivity

/-- `L_n^α ∈ L²((0, ∞), t^α e^{−t} dt)`, `α > −1`. -/
theorem memLp_generalizedLaguerre {α : ℝ} (hα : -1 < α) (n : ℕ) :
    MemLp (fun t => (generalizedLaguerre α n).eval t) 2 (laguerreMeasure α) := by
  rw [memLp_two_iff_integrable_sq (generalizedLaguerre α n).continuous.aestronglyMeasurable,
    integrable_laguerreMeasure_iff]
  refine (integrableOn_rpow_mul_exp_neg_mul_eval hα (generalizedLaguerre α n ^ 2)).congr
    (Eventually.of_forall fun t => ?_)
  simp only [eval_pow]
  ring

/-- `L_n^α` as an element of `L²((0, ∞), t^α e^{−t} dt)`. -/
def laguerreLp {α : ℝ} (hα : -1 < α) (n : ℕ) : Lp ℝ 2 (laguerreMeasure α) :=
  (memLp_generalizedLaguerre hα n).toLp _

/-- `⟨L_n^α, F⟩ = ∫₀^∞ e^{−t} t^α L_n^α(t) F(t) dt`. -/
theorem inner_laguerreLp_left {α : ℝ} (hα : -1 < α) (n : ℕ) (F : Lp ℝ 2 (laguerreMeasure α)) :
    inner ℝ (laguerreLp hα n) F =
      ∫ t in Ioi 0, Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t * F t := by
  rw [L2.inner_def, integral_laguerreMeasure]
  refine integral_congr_ae ?_
  filter_upwards [(absolutelyContinuous_laguerreMeasure α).ae_le
    (memLp_generalizedLaguerre hα n).coeFn_toLp] with t ht
  rw [laguerreLp, ht, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [RCLike.re_to_real]
  ring

/-- The squared norm `Γ(α + 1) C(n + α, n)` of `L_n^α` is positive, `α > −1`. -/
theorem gamma_mul_ringChoose_pos {α : ℝ} (hα : -1 < α) (n : ℕ) :
    0 < Real.Gamma (α + 1) * Ring.choose ((n : ℝ) + α) n := by
  refine mul_pos (Real.Gamma_pos_of_pos (by linarith)) ?_
  rw [ringChoose_eq_prod]
  refine div_pos (Finset.prod_pos fun j hj => ?_) (by positivity)
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
  linarith

/-- **The orthogonality relation** [BDeSS04, §3, p. 6] in `L²((0, ∞), t^α e^{−t} dt)`. -/
theorem inner_laguerreLp {α : ℝ} (hα : -1 < α) (n k : ℕ) :
    inner ℝ (laguerreLp hα n) (laguerreLp hα k) =
      if n = k then Real.Gamma (α + 1) * Ring.choose ((n : ℝ) + α) n else 0 := by
  rw [inner_laguerreLp_left, ← integral_laguerre_mul_laguerre hα n k]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset subset_rfl
    ((absolutelyContinuous_laguerreMeasure α).ae_le (memLp_generalizedLaguerre hα k).coeFn_toLp)]
    with t ht
  rw [laguerreLp, ht]

/-- The normalized Laguerre polynomials `(Γ(α + 1) C(n + α, n))^{−1/2} L_n^α`. -/
def normalizedLaguerreLp {α : ℝ} (hα : -1 < α) (n : ℕ) : Lp ℝ 2 (laguerreMeasure α) :=
  (√(Real.Gamma (α + 1) * Ring.choose ((n : ℝ) + α) n))⁻¹ • laguerreLp hα n

/-- The normalized Laguerre polynomials are orthonormal. -/
theorem orthonormal_normalizedLaguerreLp {α : ℝ} (hα : -1 < α) :
    Orthonormal ℝ (normalizedLaguerreLp hα) := by
  rw [orthonormal_iff_ite]
  intro j k
  simp only [normalizedLaguerreLp, real_inner_smul_left, real_inner_smul_right, inner_laguerreLp]
  split_ifs with hjk
  · subst hjk
    have hp := gamma_mul_ringChoose_pos hα j
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [mul_zero, mul_zero]

/-- **The completeness in `L²`** [BDeSS04, §3, p. 6]: an `F ∈ L²((0, ∞), t^α e^{−t} dt)` orthogonal to
every `L_n^α` vanishes, `α > −1`. -/
theorem eq_zero_of_inner_laguerreLp {α : ℝ} (hα : -1 < α) {F : Lp ℝ 2 (laguerreMeasure α)}
    (h : ∀ n, inner ℝ (laguerreLp hα n) F = 0) : F = 0 := by
  have hac := absolutelyContinuous_laguerreMeasure α
  have hsq := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)
  rw [integrable_laguerreMeasure_iff] at hsq
  have h0 := ae_eq_zero_of_integral_laguerre_mul_eq_zero hα
    ((Lp.aestronglyMeasurable F).mono_ac hac) hsq fun n => by
      rw [← inner_laguerreLp_left hα n F, h n]
  have h0' : (F : ℝ → ℝ) =ᵐ[laguerreMeasure α] 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le h0
  exact Lp.ext (h0'.trans (Lp.coeFn_zero ℝ 2 _).symm)

/-- **The generalized Laguerre polynomials form a Hilbert basis** of `L²((0, ∞), t^α e^{−t} dt)`,
normalized, `α > −1` [BDeSS04, §3, p. 6]. -/
def laguerreHilbertBasis {α : ℝ} (hα : -1 < α) : HilbertBasis ℕ ℝ (Lp ℝ 2 (laguerreMeasure α)) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_normalizedLaguerreLp hα) (by
    rw [Submodule.eq_bot_iff]
    intro F hF
    refine eq_zero_of_inner_laguerreLp hα fun n => ?_
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self n)) hF
    rw [normalizedLaguerreLp, real_inner_smul_left] at h
    have hc : (√(Real.Gamma (α + 1) * Ring.choose ((n : ℝ) + α) n))⁻¹ ≠ 0 :=
      inv_ne_zero (Real.sqrt_pos.2 (gamma_mul_ringChoose_pos hα n)).ne'
    exact (mul_eq_zero.1 h).resolve_left hc)

/-- The vectors of `laguerreHilbertBasis` are the normalized Laguerre polynomials. -/
theorem coe_laguerreHilbertBasis {α : ℝ} (hα : -1 < α) :
    ⇑(laguerreHilbertBasis hα) = normalizedLaguerreLp hα :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

end ClassicalAnalysis
