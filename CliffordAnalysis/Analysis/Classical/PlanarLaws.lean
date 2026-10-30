/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Classical.ClassicalLaws

/-!
# Laws in the plane by Jacobian changes of variables

Laws on `ℝ²` computed by mathlib's change of variables formula for injective differentiable maps
and its polar coordinates:

* `boxMuller`, `boxMullerChart`, `boxMullerChart_image`, `injOn_boxMullerChart`,
  `boxMuller_boxMullerChart`, `hasFDerivAt_boxMullerChart`, `det_boxMullerChart`,
  `map_boxMuller_uniform` — **the Box–Muller transform**: `(√(−2 log U) cos 2πV, √(−2 log U) sin 2πV)`
  is a pair of independent standard Gaussians for independent uniform `U, V`, by the change of
  variables `(r, θ) ↦ (e^{−r²/2}, (θ + π)/(2π))` and polar coordinates.
* `map_polarCoord_prod_gaussianReal` — conversely, under `γ ⊗ γ` the polar radius and angle are
  independent, the radius with the Rayleigh density `r e^{−r²/2}` and the angle uniform on `(−π, π)`.
* `det_prod_eq`, `gammaBetaChart`, `gammaBetaChart_image`, `injOn_gammaBetaChart`,
  `add_div_gammaBetaChart`, `hasFDerivAt_gammaBetaChart`, `det_gammaBetaChart`,
  `map_add_div_add_prod_gammaMeasure` — **the sum and the proportion of two gamma variables are
  independent**: `(X + Y, X/(X + Y)) ~ Γ(a + b, r) ⊗ Beta(a, b)` for independent `X ~ Γ(a, r)`,
  `Y ~ Γ(b, r)`, by the change of variables `(x, y) = (ut, u(1 − t))`.
* `map_add_div_add_prod_expMeasure` — for independent `X, Y ~ Exp(r)`, `X + Y ~ Γ(2, r)` and
  `X/(X + Y)` is uniform on `(0, 1)`, independently.
* `diskMap`, `diskChart`, `diskChart_image`, `injOn_diskChart`, `diskMap_diskChart`,
  `hasFDerivAt_diskChart`, `det_diskChart`, `map_diskMap_uniform` — **the uniform law on the disk**:
  `√U (cos 2πV, sin 2πV)` is uniform on `{x² + y² < 1}` for independent uniform `U, V`.
* `volume_diagonal_real`, `spacingChart`, `spacingChart'`, `spacingChart_apply`, `spacingChart'_apply`,
  `det_spacingChart`, `det_spacingChart'`, `spacingChart_image`, `spacingChart'_image`,
  `map_min_sub_prod_expMeasure` — **the spacings of exponential variables**: for independent
  `X, Y ~ Exp(r)`, `min(X, Y) ~ Exp(2r)` and `max(X, Y) − min(X, Y) ~ Exp(r)` are independent, by the
  two shears `(m, d) ↦ (m, m + d), (m + d, m)` on either side of the null diagonal.
* `map_abs_sub_prod_expMeasure` — so `|X − Y| ~ Exp(r)`.
* `map_min_max_prod_uniform` — **the order statistics of two uniform variables**:
  `(min(U, V), max(U, V))` has density `2` on `{0 < x < y < 1}`.
* `volume_Ioo_inter_eq_add`, `volume_Ioo_neg_pi_pi_inter_tan_preimage`,
  `map_tan_uniform_pi_eq_cauchyMeasure`, `map_sq_rayleigh`, `map_sq_add_sq_div_prod_gaussianReal` —
  the tangent of an angle uniform on `(−π, π)` is Cauchy and the square of a Rayleigh variable is
  `Exp(½)`, so **for a standard Gaussian pair `Y/X` is standard Cauchy and independent of
  `X² + Y²`**; `integral_abs_rpow_cauchyMeasure` — so **the Cauchy law has the fractional moments**
  `E|X|ᵖ = 1/cos(πp/2)`, `−1 < p < 1`.
* `map_sq_add_sq_div_prod_gaussianReal_beta` — **the arcsine law**: `X²/(X² + Y²) ~ Beta(½, ½)`,
  independent of `X² + Y² ~ Exp(½)`.
* `map_mean_var_prod_gaussianReal` — **the sample mean and variance of two Gaussians are
  independent**: `(X + Y)/2 ~ N(0, ½)` and `(X − Y)²/2 ~ χ²₁`, by the rotation through `π/4`.
* `cos_pos_cos_sub_pos_inter_Ioo`, `measureReal_prod_gaussianReal_pos_pos` — **Sheppard's formula**:
  for a centred Gaussian pair of correlation `ρ`, `P(X > 0, Y > 0) = 1/4 + arcsin ρ/(2π)`, the event
  being a sector of angle `π − arccos ρ` for the uniform polar angle.
* `map_neg_prod_gaussianReal`, `measureReal_prod_gaussianReal_mul_pos` — `γ ⊗ γ` is invariant under
  `p ↦ −p`, so the two quadrants are equally likely and `P(XY > 0) = 1/2 + arcsin ρ/π`,
  equivalently `E[sign X sign Y] = (2/π) arcsin ρ`.
* `integral_max_prod_gaussianReal_correlated` — **the mean of the maximum of a correlated Gaussian
  pair**, `E max(X, Y) = √((1 − ρ)/π)`, as `X − Y ~ N(0, 2(1 − ρ))`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal Nat

namespace CliffordAnalysis

/-- The Box–Muller map `(u, v) ↦ (√(−2 log u) cos 2πv, √(−2 log u) sin 2πv)`. -/
def boxMuller (q : ℝ × ℝ) : ℝ × ℝ :=
  (√(-2 * Real.log q.1) * Real.cos (2 * π * q.2), √(-2 * Real.log q.1) * Real.sin (2 * π * q.2))

/-- The change of variables `(r, θ) ↦ (e^{−r²/2}, (θ + π)/(2π))` from the polar target onto the
unit square. -/
def boxMullerChart (p : ℝ × ℝ) : ℝ × ℝ := (rexp (-(p.1 ^ 2 / 2)), (p.2 + π) / (2 * π))

/-- The chart maps the polar target `(0, ∞) × (−π, π)` onto the unit square. -/
theorem boxMullerChart_image :
    boxMullerChart '' polarCoord.target = Ioo 0 1 ×ˢ Ioo 0 1 := by
  have hp := Real.pi_pos
  ext q
  simp only [mem_image, polarCoord_target, mem_prod, mem_Ioi, mem_Ioo, boxMullerChart]
  constructor
  · rintro ⟨p, ⟨hr, hθ1, hθ2⟩, rfl⟩
    refine ⟨⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by nlinarith)⟩, ?_, ?_⟩
    · exact div_pos (by linarith) (by positivity)
    · rw [div_lt_one (by positivity)]; linarith
  · rintro ⟨⟨hu0, hu1⟩, hv0, hv1⟩
    have hl : Real.log q.1 < 0 := Real.log_neg hu0 hu1
    refine ⟨(√(-2 * Real.log q.1), 2 * π * q.2 - π), ⟨Real.sqrt_pos.2 (by linarith), ?_, ?_⟩, ?_⟩
    · simp only; nlinarith
    · simp only; nlinarith
    · simp only
      rw [Real.sq_sqrt (by linarith), show -(-2 * Real.log q.1 / 2) = Real.log q.1 by ring,
        Real.exp_log hu0, show 2 * π * q.2 - π + π = 2 * π * q.2 by ring,
        mul_div_cancel_left₀ _ (by positivity)]

/-- The chart is injective on the polar target. -/
theorem injOn_boxMullerChart : InjOn boxMullerChart polarCoord.target := by
  rintro ⟨r, θ⟩ ⟨hr, -⟩ ⟨r', θ'⟩ ⟨hr', -⟩ h
  simp only [boxMullerChart, Prod.mk.injEq] at h hr hr'
  obtain ⟨h1, h2⟩ := h
  have hp := Real.pi_pos
  have e1 : r ^ 2 = r' ^ 2 := by
    have := Real.exp_injective h1; linarith
  have e2 : θ = θ' := by
    have := (div_left_inj' (by positivity : (2 * π) ≠ 0)).1 h2; linarith
  simp only [mem_Ioi] at hr hr'
  rw [Prod.mk.injEq]
  exact ⟨(pow_left_inj₀ hr.le hr'.le two_ne_zero).1 e1, e2⟩

/-- The Box–Muller transform after the chart is minus the polar map. -/
theorem boxMuller_boxMullerChart {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    boxMuller (boxMullerChart p) = -polarCoord.symm p := by
  obtain ⟨hr, -⟩ := hp
  simp only [mem_Ioi] at hr
  have hpi := Real.pi_pos
  simp only [boxMuller, boxMullerChart, polarCoord_symm_apply, Real.log_exp, Prod.neg_mk]
  rw [show -2 * -(p.1 ^ 2 / 2) = p.1 ^ 2 by ring, Real.sqrt_sq hr.le,
    show 2 * π * ((p.2 + π) / (2 * π)) = p.2 + π by field_simp, Real.cos_add_pi, Real.sin_add_pi]
  simp

/-- The derivative of the chart, `diag(−r e^{−r²/2}, 1/(2π))`. -/
theorem hasFDerivAt_boxMullerChart (p : ℝ × ℝ) :
    HasFDerivAt boxMullerChart
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(p.1 * rexp (-(p.1 ^ 2 / 2))))).prodMap
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / (2 * π)))) p := by
  have h1 : HasDerivAt (fun r : ℝ => rexp (-(r ^ 2 / 2))) (-(p.1 * rexp (-(p.1 ^ 2 / 2)))) p.1 := by
    have h : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-p.1) p.1 := by
      have := ((hasDerivAt_pow 2 p.1).div_const 2).neg
      convert this using 1
      push_cast; ring
    convert h.exp using 1
    ring
  have h2 : HasDerivAt (fun θ : ℝ => (θ + π) / (2 * π)) (1 / (2 * π)) p.2 := by
    have := ((hasDerivAt_id p.2).add_const π).div_const (2 * π)
    simpa using this
  exact h1.hasFDerivAt.prodMap p h2.hasFDerivAt

/-- Its Jacobian determinant `−r e^{−r²/2}/(2π)`. -/
theorem det_boxMullerChart (p : ℝ × ℝ) :
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(p.1 * rexp (-(p.1 ^ 2 / 2))))).prodMap
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / (2 * π)))).det =
      -(p.1 * rexp (-(p.1 ^ 2 / 2))) * (1 / (2 * π)) := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, ContinuousLinearMap.det_smulRight,
    ContinuousLinearMap.det_smulRight]
  simp

/-- **The Box–Muller transform**: for independent `U, V` uniform on `(0, 1)`,
`(√(−2 log U) cos 2πV, √(−2 log U) sin 2πV)` is a pair of independent standard Gaussians. The
square is the image of the polar target under `(r, θ) ↦ (e^{−r²/2}, (θ + π)/(2π))`, of Jacobian
`r e^{−r²/2}/(2π)`, and the transform composed with it is `−(r cos θ, r sin θ)`. -/
theorem map_boxMuller_uniform :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).map
      boxMuller = (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have hBM : Measurable boxMuller := by unfold boxMuller; fun_prop
  have hpi := Real.pi_pos
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, prod_gaussianReal_eq_withDensity]
  ext S hS
  rw [Measure.map_apply hBM hS, withDensity_apply _ hS]
  set f : ℝ × ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal ((2 * π)⁻¹ * rexp (-((x.1 ^ 2 + x.2 ^ 2) / 2))) * S.indicator 1 (-x)
  have e1 : (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1)) (boxMuller ⁻¹' S) =
      ∫⁻ q in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1, S.indicator 1 (boxMuller q) := by
    rw [← lintegral_indicator_one (hBM hS)]
    congr 1
  rw [e1, ← boxMullerChart_image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume polarCoord.open_target.measurableSet
      (fun p _ => (hasFDerivAt_boxMullerChart p).hasFDerivWithinAt) injOn_boxMullerChart]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet
    (g := fun p => ENNReal.ofReal p.1 • f (polarCoord.symm p)) fun p hp => ?_]
  · rw [lintegral_comp_polarCoord_symm f]
    have hneg := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).lintegral_comp_emb
      (MeasurableEquiv.neg _).measurableEmbedding f
    rw [← hneg, ← lintegral_indicator hS]
    congr 1
    funext x
    simp only [f, neg_neg]
    by_cases hx : x ∈ S
    · simp only [indicator, hx, ↓reduceIte, Pi.one_apply, mul_one]
      congr 1
      simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, Prod.fst_neg, Prod.snd_neg,
        neg_sq]
      rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
      congr 2
      ring
    · simp [indicator, hx]
  · rw [det_boxMullerChart, boxMuller_boxMullerChart hp]
    obtain ⟨hr, -⟩ := hp
    simp only [mem_Ioi] at hr
    simp only [f, polarCoord_symm_apply, smul_eq_mul]
    rw [show -(p.1 * rexp (-(p.1 ^ 2 / 2))) * (1 / (2 * π)) =
        -(p.1 * ((2 * π)⁻¹ * rexp (-(p.1 ^ 2 / 2)))) by ring, abs_neg,
      abs_of_pos (by positivity), ENNReal.ofReal_mul hr.le, mul_assoc]
    congr 3
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
      p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one]

/-- **The polar coordinates of a standard Gaussian pair**: under `γ ⊗ γ` the radius and the angle
are independent, the radius with the Rayleigh density `r e^{−r²/2}` on `(0, ∞)` and the angle
uniform on `(−π, π)`. -/
theorem map_polarCoord_prod_gaussianReal :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map polarCoord =
      (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
          (fun r => ENNReal.ofReal (r * rexp (-(r ^ 2 / 2))))).prod
        (((volume : Measure ℝ).restrict (Ioo (-π) π)).withDensity
          (fun _ => ENNReal.ofReal (2 * π)⁻¹)) := by
  have hpi := Real.pi_pos
  have hm : Measurable polarCoord := by
    change Measurable fun q : ℝ × ℝ => (√(q.1 ^ 2 + q.2 ^ 2), Complex.arg (Complex.equivRealProd.symm q))
    refine Measurable.prodMk (by fun_prop) (Complex.measurable_arg.comp ?_)
    exact Complex.equivRealProdCLM.symm.continuous.measurable
  rw [prod_withDensity (by fun_prop) (by fun_prop), Measure.prod_restrict,
    ← Measure.volume_eq_prod, prod_gaussianReal_eq_withDensity]
  ext S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    ← lintegral_indicator (hm hS), ← lintegral_indicator hS, ← lintegral_comp_polarCoord_symm]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  have hinv : polarCoord (polarCoord.symm p) = p := polarCoord.right_inv hp
  obtain ⟨hr, -⟩ := hp
  simp only [mem_Ioi] at hr
  by_cases hpS : p ∈ S
  · have h1 : polarCoord.symm p ∈ polarCoord ⁻¹' S := by rw [mem_preimage, hinv]; exact hpS
    rw [indicator_of_mem h1, indicator_of_mem hpS, smul_eq_mul, ← ENNReal.ofReal_mul hr.le,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, polarCoord_symm_apply]
    rw [mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt (by positivity), ← Real.exp_add]
    rw [show -(p.1 * Real.cos p.2) ^ 2 / 2 + -(p.1 * Real.sin p.2) ^ 2 / 2 =
      -(p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) / 2) by ring, Real.cos_sq_add_sin_sq,
      mul_one]
    ring
  · have h1 : polarCoord.symm p ∉ polarCoord ⁻¹' S := by rw [mem_preimage, hinv]; exact hpS
    rw [indicator_of_notMem h1, indicator_of_notMem hpS, smul_zero]

/-- The determinant of a linear map of `ℝ²` from its values on the standard basis. -/
theorem det_prod_eq (f : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    f.det = (f (1, 0)).1 * (f (0, 1)).2 - (f (0, 1)).1 * (f (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Module.Basis.finTwoProd]

/-- The chart `(u, t) ↦ (ut, u(1 − t))` of the open quadrant by `(0, ∞) × (0, 1)`. -/
def gammaBetaChart (p : ℝ × ℝ) : ℝ × ℝ := (p.1 * p.2, p.1 * (1 - p.2))

/-- The chart maps `(0, ∞) × (0, 1)` onto the open quadrant. -/
theorem gammaBetaChart_image : gammaBetaChart '' (Ioi 0 ×ˢ Ioo 0 1) = Ioi 0 ×ˢ Ioi 0 := by
  ext q
  simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo, gammaBetaChart]
  constructor
  · rintro ⟨p, ⟨hu, ht0, ht1⟩, rfl⟩
    exact ⟨mul_pos hu ht0, mul_pos hu (by linarith)⟩
  · rintro ⟨hx, hy⟩
    have hs : 0 < q.1 + q.2 := by linarith
    refine ⟨(q.1 + q.2, q.1 / (q.1 + q.2)), ⟨hs, div_pos hx hs, (div_lt_one hs).2 (by linarith)⟩, ?_⟩
    simp only
    rw [mul_div_cancel₀ _ hs.ne']
    congr 1
    field_simp
    ring

/-- The chart is injective on `(0, ∞) × (0, 1)`. -/
theorem injOn_gammaBetaChart : InjOn gammaBetaChart (Ioi 0 ×ˢ Ioo 0 1) := by
  rintro ⟨u, t⟩ ⟨hu, -⟩ ⟨u', t'⟩ ⟨hu', -⟩ h
  simp only [gammaBetaChart, Prod.mk.injEq] at h hu hu'
  obtain ⟨h1, h2⟩ := h
  simp only [mem_Ioi] at hu hu'
  have e1 : u = u' := by linarith
  subst e1
  exact Prod.ext rfl (mul_left_cancel₀ hu.ne' h1)

/-- `(x, y) ↦ (x + y, x/(x + y))` inverts the chart. -/
theorem add_div_gammaBetaChart {p : ℝ × ℝ} (hp : p ∈ Ioi 0 ×ˢ Ioo 0 1) :
    ((gammaBetaChart p).1 + (gammaBetaChart p).2,
      (gammaBetaChart p).1 / ((gammaBetaChart p).1 + (gammaBetaChart p).2)) = p := by
  obtain ⟨hu, -⟩ := hp
  simp only [mem_Ioi] at hu
  simp only [gammaBetaChart]
  rw [show p.1 * p.2 + p.1 * (1 - p.2) = p.1 by ring, mul_div_cancel_left₀ _ hu.ne']

/-- The derivative of the chart. -/
theorem hasFDerivAt_gammaBetaChart (p : ℝ × ℝ) :
    HasFDerivAt gammaBetaChart
      ((p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (p.1 • (0 - ContinuousLinearMap.snd ℝ ℝ ℝ) + (1 - p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ))
      p :=
  (hasFDerivAt_fst.mul hasFDerivAt_snd).prodMk
    (hasFDerivAt_fst.mul ((hasFDerivAt_const 1 p).sub hasFDerivAt_snd))

/-- Its Jacobian determinant is `−u`. -/
theorem det_gammaBetaChart (p : ℝ × ℝ) :
    ((p.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (p.1 • (0 - ContinuousLinearMap.snd ℝ ℝ ℝ) + (1 - p.2) •
          ContinuousLinearMap.fst ℝ ℝ ℝ)).det = -p.1 := by
  rw [det_prod_eq]
  simp
  ring

/-- **The sum and the proportion of two gamma variables are independent**: for independent
`X ~ Γ(a, r)`, `Y ~ Γ(b, r)`, `(X + Y, X/(X + Y)) ~ Γ(a + b, r) ⊗ Beta(a, b)`, by the change of
variables `(x, y) = (ut, u(1 − t))` of Jacobian `u`. -/
theorem map_add_div_add_prod_gammaMeasure {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map
        (fun q : ℝ × ℝ => (q.1 + q.2, q.1 / (q.1 + q.2))) =
      (gammaMeasure (a + b) r).prod (betaMeasure a b) := by
  set T := fun q : ℝ × ℝ => (q.1 + q.2, q.1 / (q.1 + q.2))
  have hT : Measurable T := by fun_prop
  set D := Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1
  have hD : MeasurableSet D := measurableSet_Ioi.prod measurableSet_Ioo
  rw [gammaMeasure, gammaMeasure, gammaMeasure, betaMeasure,
    prod_withDensity (f := gammaPDF a r) (g := gammaPDF b r)
      (measurable_gammaPDFReal a r).ennreal_ofReal (measurable_gammaPDFReal b r).ennreal_ofReal,
    prod_withDensity (f := gammaPDF (a + b) r) (g := betaPDF a b)
      (measurable_gammaPDFReal (a + b) r).ennreal_ofReal
      (measurable_betaPDFReal a b).ennreal_ofReal, ← Measure.volume_eq_prod]
  ext S hS
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), withDensity_apply _ hS,
    ← lintegral_indicator (hT hS), ← lintegral_indicator hS]
  have hQ : (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) : Set (ℝ × ℝ)) =ᵐ[volume] Ioi 0 ×ˢ Ioi 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioi_ae_eq_Ici.symm Ioi_ae_eq_Ici.symm
  have hQ' : (Ici (0 : ℝ) ×ˢ Ioo (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] D := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioi_ae_eq_Ici.symm (ae_eq_refl _)
  have hL : ∫⁻ q, (T ⁻¹' S).indicator (fun q : ℝ × ℝ => gammaPDF a r q.1 * gammaPDF b r q.2) q =
      ∫⁻ q in Ioi 0 ×ˢ Ioi 0,
        (T ⁻¹' S).indicator (fun q : ℝ × ℝ => gammaPDF a r q.1 * gammaPDF b r q.2) q := by
    rw [← setLIntegral_congr hQ, setLIntegral_eq_of_support_subset]
    intro q hq
    by_contra hq'
    apply hq
    simp only [mem_prod, mem_Ici, not_and_or, not_le] at hq'
    rcases hq' with h | h
    · simp [indicator, gammaPDF_of_neg h]
    · simp [indicator, gammaPDF_of_neg h]
  have hR : ∫⁻ p, S.indicator (fun p : ℝ × ℝ => gammaPDF (a + b) r p.1 * betaPDF a b p.2) p =
      ∫⁻ p in D, S.indicator (fun p : ℝ × ℝ => gammaPDF (a + b) r p.1 * betaPDF a b p.2) p := by
    rw [← setLIntegral_congr hQ', setLIntegral_eq_of_support_subset]
    intro q hq
    by_contra hq'
    apply hq
    simp only [mem_prod, mem_Ici, mem_Ioo, not_and_or, not_le, not_lt] at hq'
    rcases hq' with h | h | h
    · simp [indicator, gammaPDF_of_neg h]
    · simp [indicator, betaPDF_eq_zero_of_nonpos h]
    · simp [indicator, betaPDF_eq_zero_of_one_le h]
  rw [hL, hR, ← gammaBetaChart_image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
      (fun p _ => (hasFDerivAt_gammaBetaChart p).hasFDerivWithinAt) injOn_gammaBetaChart]
  · refine setLIntegral_congr_fun hD fun p hp => ?_
    rw [det_gammaBetaChart]
    have hinv := add_div_gammaBetaChart hp
    obtain ⟨hu, ht0, ht1⟩ := hp
    simp only [mem_Ioi] at hu
    by_cases hpS : p ∈ S
    · have h1 : gammaBetaChart p ∈ T ⁻¹' S := by
        rw [mem_preimage]; change (_, _) ∈ S; rw [hinv]; exact hpS
      rw [indicator_of_mem h1, indicator_of_mem hpS]
      have ht1' : 0 < 1 - p.2 := by linarith
      have hx : 0 ≤ p.1 * p.2 := (mul_pos hu ht0).le
      have hy : 0 ≤ p.1 * (1 - p.2) := (mul_pos hu ht1').le
      simp only [gammaBetaChart, gammaPDF, abs_neg, abs_of_pos hu, betaPDF_of_pos_lt_one ht0 ht1]
      rw [← ENNReal.ofReal_mul (gammaPDFReal_nonneg ha hr _), ← ENNReal.ofReal_mul hu.le,
        ← ENNReal.ofReal_mul (gammaPDFReal_nonneg (add_pos ha hb) hr _)]
      congr 1
      simp only [gammaPDFReal, hx, hy, hu.le, ↓reduceIte]
      have hGa := (Real.Gamma_pos_of_pos ha).ne'
      have hGb := (Real.Gamma_pos_of_pos hb).ne'
      have hGab := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
      unfold beta
      rw [Real.mul_rpow hu.le ht0.le, Real.mul_rpow hu.le ht1'.le, Real.rpow_add hr,
        show a + b - 1 = (a - 1) + (b - 1) + 1 by ring, Real.rpow_add hu, Real.rpow_add hu,
        Real.rpow_one]
      rw [show rexp (-(r * p.1)) = rexp (-(r * (p.1 * p.2))) * rexp (-(r * (p.1 * (1 - p.2)))) by
        rw [← Real.exp_add]; ring_nf]
      field_simp
    · have h1 : gammaBetaChart p ∉ T ⁻¹' S := by
        rw [mem_preimage]; change (_, _) ∉ S; rw [hinv]; exact hpS
      rw [indicator_of_notMem h1, indicator_of_notMem hpS, mul_zero]

/-- For independent `X, Y ~ Exp(r)`, `X + Y ~ Γ(2, r)` and `X/(X + Y)` is uniform on `(0, 1)`,
independently. -/
theorem map_add_div_add_prod_expMeasure {r : ℝ} (hr : 0 < r) :
    ((expMeasure r).prod (expMeasure r)).map (fun q : ℝ × ℝ => (q.1 + q.2, q.1 / (q.1 + q.2))) =
      (gammaMeasure 2 r).prod ((volume : Measure ℝ).restrict (Ioo 0 1)) := by
  rw [expMeasure, map_add_div_add_prod_gammaMeasure one_pos one_pos hr, betaMeasure_one_one]
  norm_num

/-- The map `(u, v) ↦ √u (cos 2πv, sin 2πv)`. -/
def diskMap (q : ℝ × ℝ) : ℝ × ℝ := (√q.1 * Real.cos (2 * π * q.2), √q.1 * Real.sin (2 * π * q.2))

/-- The chart `(r, θ) ↦ (r², (θ + π)/(2π))`. -/
def diskChart (p : ℝ × ℝ) : ℝ × ℝ := (p.1 ^ 2, (p.2 + π) / (2 * π))

/-- The chart maps `(0, 1) × (−π, π)` onto the unit square. -/
theorem diskChart_image : diskChart '' (Ioo 0 1 ×ˢ Ioo (-π) π) = Ioo 0 1 ×ˢ Ioo 0 1 := by
  have hp := Real.pi_pos
  ext q
  simp only [mem_image, mem_prod, mem_Ioo, diskChart]
  constructor
  · rintro ⟨p, ⟨⟨hr0, hr1⟩, hθ1, hθ2⟩, rfl⟩
    refine ⟨⟨by positivity, by nlinarith⟩, div_pos (by linarith) (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]; linarith
  · rintro ⟨⟨hu0, hu1⟩, hv0, hv1⟩
    refine ⟨(√q.1, 2 * π * q.2 - π), ⟨⟨Real.sqrt_pos.2 hu0, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [Real.sqrt_lt' one_pos]; simpa using hu1
    · simp only; nlinarith
    · simp only; nlinarith
    · simp only
      rw [Real.sq_sqrt hu0.le, show 2 * π * q.2 - π + π = 2 * π * q.2 by ring,
        mul_div_cancel_left₀ _ (by positivity)]

/-- The chart is injective on `(0, 1) × (−π, π)`. -/
theorem injOn_diskChart : InjOn diskChart (Ioo 0 1 ×ˢ Ioo (-π) π) := by
  rintro ⟨r, θ⟩ ⟨⟨hr, -⟩, -⟩ ⟨r', θ'⟩ ⟨⟨hr', -⟩, -⟩ h
  simp only [diskChart, Prod.mk.injEq] at h hr hr'
  obtain ⟨h1, h2⟩ := h
  have hp := Real.pi_pos
  have e2 : θ = θ' := by
    have := (div_left_inj' (by positivity : (2 * π) ≠ 0)).1 h2; linarith
  rw [Prod.mk.injEq]
  exact ⟨(pow_left_inj₀ hr.le hr'.le two_ne_zero).1 h1, e2⟩

/-- The disk map after the chart is minus the polar map. -/
theorem diskMap_diskChart {p : ℝ × ℝ} (hp : p ∈ Ioo 0 1 ×ˢ Ioo (-π) π) :
    diskMap (diskChart p) = -polarCoord.symm p := by
  obtain ⟨⟨hr, -⟩, -⟩ := hp
  have hpi := Real.pi_pos
  simp only [diskMap, diskChart, polarCoord_symm_apply, Prod.neg_mk]
  rw [Real.sqrt_sq hr.le, show 2 * π * ((p.2 + π) / (2 * π)) = p.2 + π by field_simp,
    Real.cos_add_pi, Real.sin_add_pi]
  simp

/-- The derivative of the chart, `diag(2r, 1/(2π))`. -/
theorem hasFDerivAt_diskChart (p : ℝ × ℝ) :
    HasFDerivAt diskChart
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * p.1)).prodMap
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / (2 * π)))) p := by
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * p.1) p.1 := by
    simpa using hasDerivAt_pow 2 p.1
  have h2 : HasDerivAt (fun θ : ℝ => (θ + π) / (2 * π)) (1 / (2 * π)) p.2 := by
    have := ((hasDerivAt_id p.2).add_const π).div_const (2 * π)
    simpa using this
  exact h1.hasFDerivAt.prodMap p h2.hasFDerivAt

/-- Its Jacobian determinant `r/π`. -/
theorem det_diskChart (p : ℝ × ℝ) :
    ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (2 * p.1)).prodMap
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 / (2 * π)))).det = p.1 / π := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.coe_prodMap, LinearMap.det_prodMap,
    ← ContinuousLinearMap.det, ← ContinuousLinearMap.det, ContinuousLinearMap.det_smulRight,
    ContinuousLinearMap.det_smulRight]
  have := Real.pi_pos.ne'
  field_simp
  simp

/-- **The uniform law on the disk**: for independent `U, V` uniform on `(0, 1)`,
`√U (cos 2πV, sin 2πV)` is uniform on the unit disk `{x² + y² < 1}`. -/
theorem map_diskMap_uniform :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).map
      diskMap = ENNReal.ofReal π⁻¹ • (volume : Measure (ℝ × ℝ)).restrict
        {x | x.1 ^ 2 + x.2 ^ 2 < 1} := by
  have hpi := Real.pi_pos
  have hdm : Measurable diskMap := by unfold diskMap; fun_prop
  set Δ : Set (ℝ × ℝ) := {x | x.1 ^ 2 + x.2 ^ 2 < 1}
  have hΔ : MeasurableSet Δ := measurableSet_lt (by fun_prop) (by fun_prop)
  set D : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-π) π
  have hD : MeasurableSet D := measurableSet_Ioo.prod measurableSet_Ioo
  have hDt : D ⊆ polarCoord.target := fun p hp => ⟨hp.1.1, hp.2⟩
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  ext S hS
  rw [Measure.map_apply hdm hS, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul]
  set f : ℝ × ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal π⁻¹ * (Δ.indicator 1 x * S.indicator 1 (-x))
  have e1 : (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1)) (diskMap ⁻¹' S) =
      ∫⁻ q in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 1, S.indicator 1 (diskMap q) := by
    rw [← lintegral_indicator_one (hdm hS)]
    congr 1
  have e2 : ENNReal.ofReal π⁻¹ * volume (S ∩ Δ) = ∫⁻ x, f x := by
    have hneg := (Measure.measurePreserving_neg (volume : Measure (ℝ × ℝ))).lintegral_comp_emb
      (MeasurableEquiv.neg _).measurableEmbedding f
    rw [← hneg, ← lintegral_indicator_one (hS.inter hΔ), ← lintegral_const_mul _ (measurable_one.indicator (hS.inter hΔ))]
    congr 1
    funext x
    simp only [f, neg_neg]
    have hΔx : (-x ∈ Δ) ↔ (x ∈ Δ) := by simp [Δ]
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ Δ <;> simp [indicator, h1, h2, hΔx]
  rw [e1, e2, ← diskChart_image,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hD
      (fun p _ => (hasFDerivAt_diskChart p).hasFDerivWithinAt) injOn_diskChart,
    ← lintegral_comp_polarCoord_symm f, ← lintegral_indicator hD,
    ← setLIntegral_eq_of_support_subset (s := polarCoord.target)
      ((support_indicator_subset).trans hDt)]
  refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
  obtain ⟨hr, hθ⟩ := hp
  simp only [mem_Ioi] at hr
  have hpol : (polarCoord.symm p) ∈ Δ ↔ p.1 < 1 := by
    simp only [Δ, mem_ofPred_eq, polarCoord_symm_apply]
    rw [show (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 =
      p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) by ring, Real.cos_sq_add_sin_sq, mul_one]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  by_cases h1 : p.1 < 1
  · have hpD : p ∈ D := ⟨⟨hr, h1⟩, hθ⟩
    rw [indicator_of_mem hpD, det_diskChart, diskMap_diskChart hpD]
    simp only [f, smul_eq_mul, indicator_of_mem (hpol.2 h1), Pi.one_apply, one_mul]
    rw [abs_of_pos (by positivity), ← mul_assoc, ← ENNReal.ofReal_mul hr.le, div_eq_mul_inv]
  · have hpD : p ∉ D := fun h => h1 h.1.2
    rw [indicator_of_notMem hpD]
    simp only [f, smul_eq_mul, indicator_of_notMem (fun h => h1 (hpol.1 h)), zero_mul, mul_zero]

/-- The diagonal of `ℝ²` is Lebesgue-null. -/
theorem volume_diagonal_real : (volume : Measure (ℝ × ℝ)) {q | q.1 = q.2} = 0 := by
  rw [Measure.volume_eq_prod, Measure.measure_prod_null (measurableSet_eq_fun measurable_fst
    measurable_snd)]
  refine ae_of_all _ fun x => ?_
  have : Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} := by ext y; simp [eq_comm]
  simp [this]

/-- The shear `(m, d) ↦ (m, m + d)`. -/
def spacingChart : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- The shear `(m, d) ↦ (m + d, m)`. -/
def spacingChart' : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

/-- The first shear in coordinates. -/
theorem spacingChart_apply (p : ℝ × ℝ) : spacingChart p = (p.1, p.1 + p.2) := rfl

/-- The second shear in coordinates. -/
theorem spacingChart'_apply (p : ℝ × ℝ) : spacingChart' p = (p.1 + p.2, p.1) := rfl

/-- The first shear has determinant `1`. -/
theorem det_spacingChart : spacingChart.det = 1 := by
  rw [det_prod_eq]; simp [spacingChart_apply]

/-- The second shear has determinant `−1`. -/
theorem det_spacingChart' : spacingChart'.det = -1 := by
  rw [det_prod_eq]; simp [spacingChart'_apply]

/-- The first shear maps the open quadrant onto `{0 < x < y}`. -/
theorem spacingChart_image :
    spacingChart '' (Ioi 0 ×ˢ Ioi 0) = {q : ℝ × ℝ | 0 < q.1 ∧ q.1 < q.2} := by
  ext q
  simp only [mem_image, mem_prod, mem_Ioi, mem_ofPred_eq, spacingChart_apply]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨(q.1, q.2 - q.1), ⟨h1, by linarith⟩, by simp⟩

/-- The second shear maps the open quadrant onto `{0 < y < x}`. -/
theorem spacingChart'_image :
    spacingChart' '' (Ioi 0 ×ˢ Ioi 0) = {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := by
  ext q
  simp only [mem_image, mem_prod, mem_Ioi, mem_ofPred_eq, spacingChart'_apply]
  constructor
  · rintro ⟨p, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, by linarith⟩
  · rintro ⟨h1, h2⟩; exact ⟨(q.2, q.1 - q.2), ⟨h1, by linarith⟩, by simp⟩

/-- **The spacings of two exponential variables**: for independent `X, Y ~ Exp(r)`, the minimum
`min(X, Y) ~ Exp(2r)` and the spacing `max(X, Y) − min(X, Y) ~ Exp(r)` are independent. -/
theorem map_min_sub_prod_expMeasure {r : ℝ} (hr : 0 < r) :
    ((expMeasure r).prod (expMeasure r)).map
        (fun q : ℝ × ℝ => (min q.1 q.2, max q.1 q.2 - min q.1 q.2)) =
      (expMeasure (2 * r)).prod (expMeasure r) := by
  set T := fun q : ℝ × ℝ => (min q.1 q.2, max q.1 q.2 - min q.1 q.2)
  have hT : Measurable T := by fun_prop
  have hr2 : 0 < 2 * r := by linarith
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0
  have hQm : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
  set A : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < q.2}
  set B : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]; rintro q ⟨-, h1⟩ ⟨-, h2⟩; linarith
  have hQ : (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) : Set (ℝ × ℝ)) =ᵐ[volume] Q := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioi_ae_eq_Ici.symm Ioi_ae_eq_Ici.symm
  have hQAB : Q =ᵐ[volume] A ∪ B := by
    refine (ae_eq_set.2 ⟨measure_mono_null ?_ volume_diagonal_real, ?_⟩)
    · rintro q ⟨⟨h1, h2⟩, h3⟩
      simp only [mem_Ioi, A, B, mem_union, mem_ofPred_eq, not_or, not_and, not_lt] at h1 h2 h3 ⊢
      exact le_antisymm (h3.2 h2) (h3.1 h1)
    · rw [sdiff_eq_empty.2]; · exact measure_empty
      rintro q (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, show (0 : ℝ) < q.2 by linarith⟩
      · exact ⟨show (0 : ℝ) < q.1 by linarith, h1⟩
  simp only [expMeasure, gammaMeasure]
  rw [prod_withDensity (f := gammaPDF 1 r) (g := gammaPDF 1 r)
      (measurable_gammaPDFReal 1 r).ennreal_ofReal (measurable_gammaPDFReal 1 r).ennreal_ofReal,
    prod_withDensity (f := gammaPDF 1 (2 * r)) (g := gammaPDF 1 r)
      (measurable_gammaPDFReal 1 (2 * r)).ennreal_ofReal
      (measurable_gammaPDFReal 1 r).ennreal_ofReal, ← Measure.volume_eq_prod]
  ext S hS
  rw [Measure.map_apply hT hS, withDensity_apply _ (hT hS), withDensity_apply _ hS,
    ← lintegral_indicator (hT hS), ← lintegral_indicator hS]
  have hsupp : ∀ (f g : ℝ → ℝ≥0∞) (U : Set (ℝ × ℝ)), (∀ x, x < 0 → f x = 0) →
      (∀ x, x < 0 → g x = 0) →
      ∫⁻ q, U.indicator (fun q : ℝ × ℝ => f q.1 * g q.2) q = ∫⁻ q in Q,
        U.indicator (fun q : ℝ × ℝ => f q.1 * g q.2) q := fun f g U hf hg => by
    rw [← setLIntegral_congr hQ, setLIntegral_eq_of_support_subset]
    intro q hq
    by_contra hq'
    apply hq
    simp only [mem_prod, mem_Ici, not_and_or, not_le] at hq'
    rcases hq' with h | h
    · simp [indicator, hf _ h]
    · simp [indicator, hg _ h]
  rw [hsupp _ _ _ (fun x hx => gammaPDF_of_neg hx) (fun x hx => gammaPDF_of_neg hx),
    hsupp _ _ _ (fun x hx => gammaPDF_of_neg hx) (fun x hx => gammaPDF_of_neg hx),
    setLIntegral_congr hQAB, lintegral_union hB hAB,
    show A = spacingChart '' Q from spacingChart_image.symm,
    show B = spacingChart' '' Q from spacingChart'_image.symm,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQm
      (fun p _ => spacingChart.hasFDerivAt.hasFDerivWithinAt)
      (fun p _ p' _ h => by
        simp only [spacingChart_apply, Prod.mk.injEq] at h
        exact Prod.ext h.1 (by linarith [h.2])),
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hQm
      (fun p _ => spacingChart'.hasFDerivAt.hasFDerivWithinAt)
      (fun p _ p' _ h => by
        simp only [spacingChart'_apply, Prod.mk.injEq] at h
        exact Prod.ext h.2 (by linarith [h.1])),
    det_spacingChart, det_spacingChart', ← lintegral_add_left' ?_]
  · refine setLIntegral_congr_fun hQm fun p hp => ?_
    obtain ⟨hm, hd⟩ := hp
    simp only [mem_Ioi] at hm hd
    have e1 : T (spacingChart p) = p := by
      simp only [T, spacingChart_apply]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      simp
    have e2 : T (spacingChart' p) = p := by
      simp only [T, spacingChart'_apply]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      simp
    simp only [abs_one, abs_neg, ENNReal.ofReal_one, one_mul]
    by_cases hpS : p ∈ S
    · have h1 : spacingChart p ∈ T ⁻¹' S := by rw [mem_preimage, e1]; exact hpS
      have h2 : spacingChart' p ∈ T ⁻¹' S := by rw [mem_preimage, e2]; exact hpS
      rw [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem hpS]
      simp only [spacingChart_apply, spacingChart'_apply]
      have hs : 0 ≤ p.1 + p.2 := by linarith
      rw [gammaPDF_of_nonneg hm.le, gammaPDF_of_nonneg hs, gammaPDF_of_nonneg hm.le,
        gammaPDF_of_nonneg hd.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
      have hE : rexp (-(2 * r * p.1)) * rexp (-(r * p.2)) =
          rexp (-(r * p.1)) * rexp (-(r * (p.1 + p.2))) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      linear_combination (-(2 * r * r)) * hE
    · have h1 : spacingChart p ∉ T ⁻¹' S := by rw [mem_preimage, e1]; exact hpS
      have h2 : spacingChart' p ∉ T ⁻¹' S := by rw [mem_preimage, e2]; exact hpS
      rw [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem hpS, add_zero]
  · exact (measurable_const.mul (((((measurable_gammaPDFReal 1 r).ennreal_ofReal.comp
      measurable_fst).mul ((measurable_gammaPDFReal 1 r).ennreal_ofReal.comp
      measurable_snd)).indicator (hT hS)).comp spacingChart.continuous.measurable)).aemeasurable

/-- **The order statistics of two uniform variables**: `(min(U, V), max(U, V))` is uniform with
density `2` on the triangle `{0 < x < y < 1}`. -/
theorem map_min_max_prod_uniform :
    (((volume : Measure ℝ).restrict (Ioo 0 1)).prod ((volume : Measure ℝ).restrict (Ioo 0 1))).map
        (fun q : ℝ × ℝ => (min q.1 q.2, max q.1 q.2)) =
      (2 : ℝ≥0∞) • (volume : Measure (ℝ × ℝ)).restrict {q | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 1} := by
  set T := fun q : ℝ × ℝ => (min q.1 q.2, max q.1 q.2)
  have hT : Measurable T := by fun_prop
  set Q : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1
  set A : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < 1}
  set B : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 < 1}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const))
  have hAB : Disjoint A B := by
    rw [Set.disjoint_left]; rintro q ⟨-, h1, -⟩ ⟨-, h2, -⟩; linarith
  have hQAB : Q =ᵐ[volume] A ∪ B := by
    refine (ae_eq_set.2 ⟨measure_mono_null ?_ volume_diagonal_real, ?_⟩)
    · rintro q ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
      simp only [A, B, mem_union, mem_ofPred_eq, not_or, not_and, not_lt] at h5
      show q.1 = q.2
      rcases lt_trichotomy q.1 q.2 with h | h | h
      · exact absurd (h5.1 h1 h) (not_le.2 h4)
      · exact h
      · exact absurd (h5.2 h3 h) (not_le.2 h2)
    · rw [sdiff_eq_empty.2]; · exact measure_empty
      rintro q (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨⟨h1, by linarith⟩, by linarith, h3⟩
      · exact ⟨⟨by linarith, h3⟩, h1, by linarith⟩
  have hsw : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  ext S hS
  rw [Measure.map_apply hT hS, Measure.smul_apply, Measure.restrict_apply (hT hS),
    Measure.restrict_apply hS, smul_eq_mul, measure_congr (ae_eq_set_inter (ae_eq_refl _) hQAB),
    inter_union_distrib_left, measure_union (s₁ := T ⁻¹' S ∩ A) (s₂ := T ⁻¹' S ∩ B)
      (hAB.mono inter_subset_right inter_subset_right) ((hT hS).inter hB)]
  have e1 : T ⁻¹' S ∩ A = S ∩ A := by
    ext q
    simp only [mem_inter_iff, mem_preimage, T, A, mem_ofPred_eq]
    constructor
    · rintro ⟨h, h1, h2, h3⟩
      rw [min_eq_left h2.le, max_eq_right h2.le] at h; exact ⟨h, h1, h2, h3⟩
    · rintro ⟨h, h1, h2, h3⟩
      rw [min_eq_left h2.le, max_eq_right h2.le]; exact ⟨h, h1, h2, h3⟩
  have e2 : T ⁻¹' S ∩ B = Prod.swap ⁻¹' (S ∩ A) := by
    ext q
    simp only [mem_inter_iff, mem_preimage, T, A, B, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
    constructor
    · rintro ⟨h, h1, h2, h3⟩
      rw [min_eq_right h2.le, max_eq_left h2.le] at h; exact ⟨h, h1, h2, h3⟩
    · rintro ⟨h, h1, h2, h3⟩
      rw [min_eq_right h2.le, max_eq_left h2.le]; exact ⟨h, h1, h2, h3⟩
  rw [e1, e2, hsw.measure_preimage (hS.inter hA).nullMeasurableSet, ← two_mul]

/-- Splitting an interval at an interior point: `λ((a, c) ∩ P) = λ((a, b) ∩ P) + λ((b, c) ∩ P)`. -/
theorem volume_Ioo_inter_eq_add {a b c : ℝ} (hab : a < b) (hbc : b < c) {P : Set ℝ}
    (hP : MeasurableSet P) :
    volume (Ioo a c ∩ P) = volume (Ioo a b ∩ P) + volume (Ioo b c ∩ P) := by
  rw [← measure_union (Set.disjoint_left.2 fun x hx hx' => by linarith [hx.1.2, hx'.1.1])
    (measurableSet_Ioo.inter hP), ← union_inter_distrib_right]
  refine measure_congr (ae_eq_set_inter (ae_eq_set.2 ⟨measure_mono_null ?_
    (measure_singleton b), ?_⟩) (ae_eq_refl _))
  · rintro x ⟨⟨h1, h2⟩, h3⟩
    simp only [mem_union, mem_Ioo, not_or, not_and, not_lt] at h3
    show x = b
    rcases lt_trichotomy x b with h | h | h
    · exact absurd (h3.1 h1) (not_le.2 h)
    · exact h
    · exact absurd (h3.2 h) (not_le.2 h2)
  · rw [sdiff_eq_empty.2]; · exact measure_empty
    rintro x (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans hbc⟩
    · exact ⟨hab.trans h1, h2⟩

/-- The tangent folds `(−π, π)` twice onto `(−π/2, π/2)`: for measurable `S`,
`λ((−π, π) ∩ tan⁻¹ S) = 2 λ((−π/2, π/2) ∩ tan⁻¹ S)`. -/
theorem volume_Ioo_neg_pi_pi_inter_tan_preimage {S : Set ℝ} (hS : MeasurableSet S) :
    volume (Ioo (-π) π ∩ Real.tan ⁻¹' S) =
      2 * volume (Ioo (-(π / 2)) (π / 2) ∩ Real.tan ⁻¹' S) := by
  have hpi := Real.pi_pos
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    fun_prop
  set P := Real.tan ⁻¹' S
  have hP : MeasurableSet P := htan hS
  -- the pieces
  have hL : volume (Ioo (-π) (-(π / 2)) ∩ P) = volume (Ioo 0 (π / 2) ∩ P) := by
    rw [← measure_preimage_add_right volume π (Ioo 0 (π / 2) ∩ P)]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_preimage, P, Real.tan_periodic x]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hR : volume (Ioo (π / 2) π ∩ P) = volume (Ioo (-(π / 2)) 0 ∩ P) := by
    rw [← measure_preimage_add_right volume (-π) (Ioo (-(π / 2)) 0 ∩ P)]
    congr 1
    ext x
    simp only [mem_inter_iff, mem_Ioo, mem_preimage, P, ← sub_eq_add_neg, Real.tan_sub_pi]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  have hM : volume (Ioo (-(π / 2)) (π / 2) ∩ P) =
      volume (Ioo (-(π / 2)) 0 ∩ P) + volume (Ioo 0 (π / 2) ∩ P) :=
    volume_Ioo_inter_eq_add (by linarith) (by linarith) hP
  have hI : volume (Ioo (-π) π ∩ P) = volume (Ioo (-π) (-(π / 2)) ∩ P) +
      volume (Ioo (-(π / 2)) (π / 2) ∩ P) + volume (Ioo (π / 2) π ∩ P) := by
    rw [volume_Ioo_inter_eq_add (b := -(π / 2)) (by linarith) (by linarith) hP,
      volume_Ioo_inter_eq_add (a := -(π / 2)) (b := π / 2) (by linarith) (by linarith) hP, add_assoc]
  rw [hI, hL, hR, hM]
  ring

/-- The tangent of an angle uniform on `(−π, π)` is standard Cauchy. -/
theorem map_tan_uniform_pi_eq_cauchyMeasure :
    (((volume : Measure ℝ).restrict (Ioo (-π) π)).withDensity
      (fun _ => ENNReal.ofReal (2 * π)⁻¹)).map Real.tan = cauchyMeasure 0 1 := by
  have hpi := Real.pi_pos
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    fun_prop
  rw [← map_tan_uniform_eq_cauchyMeasure]
  ext S hS
  rw [Measure.map_apply htan hS, Measure.map_apply htan hS, withDensity_apply _ (htan hS),
    setLIntegral_const, Measure.smul_apply, Measure.restrict_apply (htan hS),
    Measure.restrict_apply (htan hS), smul_eq_mul, inter_comm, inter_comm _ (Ioo (-(π / 2)) _),
    volume_Ioo_neg_pi_pi_inter_tan_preimage hS, ← mul_assoc]
  congr 1
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The square of a Rayleigh variable is `Exp(½)`: `r ↦ r²` maps `r e^{−r²/2} dr|_{(0,∞)}` to
`Exp(½)`. -/
theorem map_sq_rayleigh :
    (((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun r => ENNReal.ofReal (r * rexp (-(r ^ 2 / 2))))).map (fun r => r ^ 2) =
        expMeasure (1 / 2) := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have := isProbabilityMeasure_expMeasure h12
  symm
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic, withDensity_apply _
    (measurableSet_Iic.preimage (by fun_prop)), Measure.restrict_restrict
      (measurableSet_Iic.preimage (by fun_prop)), ← ofReal_measureReal (measure_ne_top _ _),
    ← cdf_eq_real, cdf_expMeasure_eq h12]
  rcases lt_or_ge t 0 with ht | ht
  · have e : (fun r : ℝ => r ^ 2) ⁻¹' Iic t ∩ Ioi 0 = ∅ := by
      ext r; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; nlinarith [sq_nonneg r]
    rw [e, Measure.restrict_empty, lintegral_zero_measure]
    simp [not_le.2 ht]
  · have e : (fun r : ℝ => r ^ 2) ⁻¹' Iic t ∩ Ioi 0 = Ioc 0 √t := by
      ext r
      simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h2, Real.le_sqrt_of_sq_le h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t], h1⟩
    rw [e, ← ofReal_integral_eq_lintegral_ofReal
      ((Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => by
        have := hr.1; positivity)), ← intervalIntegral.integral_of_le (Real.sqrt_nonneg t),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun r => -rexp (-(r ^ 2 / 2)))
        (fun r _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp only [ht, ↓reduceIte, Real.sq_sqrt ht]
      congr 1
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
        Real.exp_zero]
      ring_nf
    · have hin : HasDerivAt (fun r : ℝ => -(r ^ 2 / 2)) (-r) r := by
        have := ((hasDerivAt_pow 2 r).div_const 2).neg
        convert this using 1
        push_cast; ring
      convert hin.exp.neg using 1
      ring

/-- **For a standard Gaussian pair, `Y/X` is standard Cauchy and independent of `X² + Y² ~ Exp(½)`**,
from the independent polar coordinates, `X² + Y² = R²` and `Y/X = tan Θ`. -/
theorem map_sq_add_sq_div_prod_gaussianReal :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2, q.2 / q.1)) =
      (expMeasure (1 / 2)).prod (cauchyMeasure 0 1) := by
  have htan : Measurable Real.tan := by
    rw [show Real.tan = fun x => Real.sin x / Real.cos x from funext Real.tan_eq_sin_div_cos]
    fun_prop
  have hm : Measurable polarCoord := by
    change Measurable fun q : ℝ × ℝ =>
      (√(q.1 ^ 2 + q.2 ^ 2), Complex.arg (Complex.equivRealProd.symm q))
    refine Measurable.prodMk (by fun_prop) (Complex.measurable_arg.comp ?_)
    exact Complex.equivRealProdCLM.symm.continuous.measurable
  have e : (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2, q.2 / q.1)) =
      Prod.map (fun r : ℝ => r ^ 2) Real.tan ∘ polarCoord := by
    funext q
    simp only [Function.comp_apply, Prod.map, polarCoord_apply, Complex.tan_arg,
      Complex.equivRealProd_symm_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im]
    rw [Real.sq_sqrt (by positivity)]
    congr 1
    ring_nf
  rw [e, ← Measure.map_map (by fun_prop) hm, map_polarCoord_prod_gaussianReal,
    ← Measure.map_prod_map_of_aemeasurable _ _ (by fun_prop) htan.aemeasurable, map_sq_rayleigh,
    map_tan_uniform_pi_eq_cauchyMeasure]

/-- **The arcsine law in a Gaussian pair**: for independent standard Gaussians, `X² + Y² ~ Exp(½)`
and `X²/(X² + Y²) ~ Beta(½, ½)` are independent, as `X², Y² ~ Γ(½, ½)`. -/
theorem map_sq_add_sq_div_prod_gaussianReal_beta :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2, q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2))) =
      (expMeasure (1 / 2)).prod (betaMeasure (1 / 2) (1 / 2)) := by
  have e : (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2, q.1 ^ 2 / (q.1 ^ 2 + q.2 ^ 2))) =
      (fun q : ℝ × ℝ => (q.1 + q.2, q.1 / (q.1 + q.2))) ∘
        Prod.map (fun x : ℝ => x ^ 2) (fun x : ℝ => x ^ 2) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map_of_aemeasurable _ _ (by fun_prop) (by fun_prop), map_sq_gaussianReal,
    map_add_div_add_prod_gammaMeasure (by norm_num) (by norm_num) (by norm_num), expMeasure]
  norm_num

/-- **The sample mean and the sample variance of two Gaussians are independent**: for independent
standard Gaussians, `(X + Y)/2 ~ N(0, ½)` and `(X − Y)²/2 ~ χ²₁ = Γ(½, ½)` are independent, by the
rotation through `π/4`. -/
theorem map_mean_var_prod_gaussianReal :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun q : ℝ × ℝ => ((q.1 + q.2) / 2, (q.1 - q.2) ^ 2 / 2)) =
      (gaussianReal 0 (1 / 2)).prod (gammaMeasure (1 / 2) (1 / 2)) := by
  set c : ℝ := 1 / √2
  have hc2 : c ^ 2 = 1 / 2 := by
    simp only [c, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hab : c ^ 2 + c ^ 2 = 1 := by rw [hc2]; norm_num
  have e : (fun q : ℝ × ℝ => ((q.1 + q.2) / 2, (q.1 - q.2) ^ 2 / 2)) =
      Prod.map (fun v : ℝ => c * v) (fun u : ℝ => u ^ 2) ∘ Prod.swap ∘
        (fun q : ℝ × ℝ => (c * q.1 - c * q.2, c * q.1 + c * q.2)) := by
    funext q
    simp only [Function.comp_apply, Prod.swap_prod_mk, Prod.map]
    have h2 : c * c = 1 / 2 := by rw [← sq, hc2]
    congr 1
    · linear_combination (-(q.1 + q.2)) * h2
    · rw [show (c * q.1 - c * q.2) ^ 2 = c ^ 2 * (q.1 - q.2) ^ 2 by ring, hc2]; ring
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop)
    (by fun_prop), map_rotation_prod_gaussianReal hab, Measure.prod_swap,
    ← Measure.map_prod_map_of_aemeasurable _ _ (by fun_prop) (by fun_prop), map_sq_gaussianReal,
    gaussianReal_map_const_mul]
  congr 2
  · simp
  · ext; simp [hc2]

/-- **The absolute difference of two exponential variables is exponential**: `|X − Y| ~ Exp(r)` for
independent `X, Y ~ Exp(r)`, as `|X − Y| = max(X, Y) − min(X, Y)`. -/
theorem map_abs_sub_prod_expMeasure {r : ℝ} (hr : 0 < r) :
    ((expMeasure r).prod (expMeasure r)).map (fun q : ℝ × ℝ => |q.1 - q.2|) = expMeasure r := by
  have := isProbabilityMeasure_expMeasure hr
  have := isProbabilityMeasure_expMeasure (by linarith : (0 : ℝ) < 2 * r)
  have e : (fun q : ℝ × ℝ => |q.1 - q.2|) =
      Prod.snd ∘ (fun q : ℝ × ℝ => (min q.1 q.2, max q.1 q.2 - min q.1 q.2)) := by
    funext q
    simp only [Function.comp_apply]
    rw [max_sub_min_eq_abs, abs_sub_comm]
  rw [e, ← Measure.map_map measurable_snd (by fun_prop), map_min_sub_prod_expMeasure hr,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- The sector of angles where `cos θ > 0` and `cos(θ − α) > 0`, inside `(−π, π)`, is
`(α − π/2, π/2)` for `0 ≤ α ≤ π`. -/
theorem cos_pos_cos_sub_pos_inter_Ioo {α : ℝ} (h0 : 0 ≤ α) (hπ : α ≤ π) :
    {θ : ℝ | 0 < Real.cos θ ∧ 0 < Real.cos (θ - α)} ∩ Ioo (-π) π = Ioo (α - π / 2) (π / 2) := by
  have hp := Real.pi_pos
  ext θ
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    have hθ : -(π / 2) < θ ∧ θ < π / 2 := by
      by_contra hc
      rw [not_and_or, not_lt, not_lt] at hc
      rcases hc with hc | hc
      · have : Real.cos θ ≤ 0 := by
          rw [← Real.cos_neg]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
        linarith
      · have : Real.cos θ ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith)
        linarith
    refine ⟨?_, hθ.2⟩
    by_contra hc
    rw [not_lt] at hc
    have : Real.cos (θ - α) ≤ 0 := by
      rw [← Real.cos_neg]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩, Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩⟩,
      by linarith, by linarith⟩

/-- **Sheppard's formula**: for a standard Gaussian pair `(X, Z)` and `Y = ρX + √(1 − ρ²) Z`, so that
`(X, Y)` is a centred Gaussian pair of correlation `ρ ∈ [−1, 1]`,
`P(X > 0, Y > 0) = 1/4 + arcsin ρ/(2π)`; the event is the sector `cos θ > 0`, `cos(θ − α) > 0` of
angle `π − α`, `α = arccos ρ`, and the polar angle of `(X, Z)` is uniform. -/
theorem measureReal_prod_gaussianReal_pos_pos {ρ : ℝ} (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | 0 < p.1 ∧ 0 < ρ * p.1 + √(1 - ρ ^ 2) * p.2} =
      1 / 4 + Real.arcsin ρ / (2 * π) := by
  have hpi := Real.pi_pos
  set α := Real.arccos ρ
  have hα0 : 0 ≤ α := Real.arccos_nonneg ρ
  have hαπ : α ≤ π := Real.arccos_le_pi ρ
  have hcos : Real.cos α = ρ := Real.cos_arccos h1 h2
  have hsin : Real.sin α = √(1 - ρ ^ 2) := Real.sin_arccos ρ
  set B := {θ : ℝ | 0 < Real.cos θ ∧ 0 < Real.cos (θ - α)}
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const Real.continuous_cos.measurable).inter
      (measurableSet_lt measurable_const (Real.continuous_cos.comp (continuous_sub_right α)).measurable)
  have hm : Measurable polarCoord := by
    change Measurable fun q : ℝ × ℝ => (√(q.1 ^ 2 + q.2 ^ 2), Complex.arg (Complex.equivRealProd.symm q))
    refine Measurable.prodMk (by fun_prop) (Complex.measurable_arg.comp ?_)
    exact Complex.equivRealProdCLM.symm.continuous.measurable
  have hE : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < ρ * p.1 + √(1 - ρ ^ 2) * p.2} =
      polarCoord ⁻¹' (Ioi 0 ×ˢ B) := by
    ext p
    simp only [mem_ofPred_eq, mem_preimage, mem_prod, mem_Ioi, B]
    change _ ↔ 0 < √(p.1 ^ 2 + p.2 ^ 2) ∧ 0 < Real.cos (Complex.arg (Complex.equivRealProd.symm p)) ∧
      0 < Real.cos (Complex.arg (Complex.equivRealProd.symm p) - α)
    set z := Complex.equivRealProd.symm p
    have hre : z.re = p.1 := by simp [z]
    have him : z.im = p.2 := by simp [z]
    have hnorm : ‖z‖ = √(p.1 ^ 2 + p.2 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply, hre, him]; congr 1; ring
    by_cases hz : z = 0
    · have h1 : p.1 = 0 := by rw [← hre, hz, Complex.zero_re]
      have h2 : p.2 = 0 := by rw [← him, hz, Complex.zero_im]
      simp [h1, h2]
    · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      rw [Real.cos_sub, Complex.cos_arg hz, Complex.sin_arg, hcos, hsin, ← hnorm, hre, him]
      constructor
      · rintro ⟨ha, hb⟩
        refine ⟨hn, div_pos ha hn, ?_⟩
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        exact div_pos (by linarith) hn
      · rintro ⟨-, ha, hb⟩
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div] at hb
        refine ⟨(div_pos_iff_of_pos_right hn).1 ha, ?_⟩
        have := (div_pos_iff_of_pos_right hn).1 hb
        linarith
  rw [hE, measureReal_def, ← Measure.map_apply hm (measurableSet_Ioi.prod hB), ← measureReal_def,
    map_polarCoord_prod_gaussianReal, measureReal_prod_prod]
  set R := ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
    (fun r => ENNReal.ofReal (r * rexp (-(r ^ 2 / 2))))
  set A := ((volume : Measure ℝ).restrict (Ioo (-π) π)).withDensity (fun _ => ENNReal.ofReal (2 * π)⁻¹)
  have hAset : ∀ s, MeasurableSet s → A s = ENNReal.ofReal (2 * π)⁻¹ * volume (s ∩ Ioo (-π) π) :=
    fun s hs => by
      rw [withDensity_apply _ hs, setLIntegral_const, Measure.restrict_apply hs]
  have hAuniv : A univ = 1 := by
    rw [hAset _ MeasurableSet.univ, univ_inter, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    rw [show (2 * π)⁻¹ * (π - -π) = 1 by field_simp; ring, ENNReal.ofReal_one]
  have hP : IsProbabilityMeasure (R.prod A) := by
    rw [← map_polarCoord_prod_gaussianReal]
    infer_instance
  have hRuniv : R univ = 1 := by
    have h := hP.measure_univ
    rw [← univ_prod_univ, Measure.prod_prod, hAuniv, mul_one] at h
    exact h
  have hRI : R (Ioi 0) = 1 := by
    rw [← hRuniv, withDensity_apply _ measurableSet_Ioi, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_restrict measurableSet_Ioi, inter_self, Measure.restrict_univ]
  have hAB : A B = ENNReal.ofReal ((2 * π)⁻¹ * (π - α)) := by
    rw [hAset B hB, cos_pos_cos_sub_pos_inter_Ioo hα0 hαπ, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  rw [measureReal_def, measureReal_def, hRI, hAB, ENNReal.toReal_one, one_mul,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))]
  simp only [α]
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  field_simp
  ring

/-- `γ ⊗ γ` is invariant under `p ↦ −p`. -/
theorem map_neg_prod_gaussianReal :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => -p) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have h := Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
    (f := fun x : ℝ => -x) (g := fun x : ℝ => -x) measurable_neg measurable_neg
  rw [gaussianReal_map_neg, neg_zero] at h
  exact h.symm

/-- **The probability that a correlated Gaussian pair has the same sign**: `P(XY > 0) =
1/2 + arcsin ρ/π` for `Y = ρX + √(1 − ρ²) Z`, as the two quadrants are exchanged by `p ↦ −p`;
equivalently `E[sign X sign Y] = (2/π) arcsin ρ`. -/
theorem measureReal_prod_gaussianReal_mul_pos {ρ : ℝ} (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real
        {p : ℝ × ℝ | 0 < p.1 * (ρ * p.1 + √(1 - ρ ^ 2) * p.2)} =
      1 / 2 + Real.arcsin ρ / π := by
  set μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  set E := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < ρ * p.1 + √(1 - ρ ^ 2) * p.2}
  have hE : MeasurableSet E :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const
        ((measurable_fst.const_mul ρ).add (measurable_snd.const_mul _)))
  have hEn : MeasurableSet ((fun p : ℝ × ℝ => -p) ⁻¹' E) := measurable_neg hE
  have hsplit : {p : ℝ × ℝ | 0 < p.1 * (ρ * p.1 + √(1 - ρ ^ 2) * p.2)} =
      E ∪ (fun p : ℝ × ℝ => -p) ⁻¹' E := by
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_preimage, E, Prod.fst_neg, Prod.snd_neg, mul_neg]
    rw [mul_pos_iff]
    constructor
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    · rintro (⟨a, b⟩ | ⟨a, b⟩)
      · exact Or.inl ⟨a, b⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
  have hdisj : Disjoint E ((fun p : ℝ × ℝ => -p) ⁻¹' E) := by
    rw [Set.disjoint_left]
    rintro p ⟨a, -⟩ ⟨b, -⟩
    simp only [Prod.fst_neg] at b
    linarith
  have hsym : μ.real ((fun p : ℝ × ℝ => -p) ⁻¹' E) = μ.real E := by
    rw [measureReal_def, measureReal_def, ← Measure.map_apply measurable_neg hE,
      map_neg_prod_gaussianReal]
  rw [hsplit, measureReal_union hdisj hEn, hsym, measureReal_prod_gaussianReal_pos_pos h1 h2]
  ring

/-- **The mean of the maximum of a correlated Gaussian pair**: `E max(X, Y) = √((1 − ρ)/π)` for
`Y = ρX + √(1 − ρ²) Z`, `−1 ≤ ρ ≤ 1`, as `max(X, Y) = (X + Y)/2 + |X − Y|/2` and
`X − Y ~ N(0, 2(1 − ρ))`. -/
theorem integral_max_prod_gaussianReal_correlated {ρ : ℝ} (h1 : -1 ≤ ρ) (h2 : ρ ≤ 1) :
    ∫ p, max p.1 (ρ * p.1 + √(1 - ρ ^ 2) * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      √((1 - ρ) / π) := by
  set s := √(1 - ρ ^ 2)
  have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl
  have hlin : ∀ a b : ℝ, Integrable (fun p : ℝ × ℝ => a * p.1 + b * p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := fun a b =>
    ((hi.comp_fst _).const_mul a).add ((hi.comp_snd _).const_mul b)
  have hlin0 : ∀ a b : ℝ,
      ∫ p, (a * p.1 + b * p.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := fun a b => by
    rw [integral_add ((hi.comp_fst _).const_mul a) ((hi.comp_snd _).const_mul b),
      integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ => x),
      integral_fun_snd (fun y : ℝ => y), integral_id_gaussianReal]
    simp
  have e : (fun p : ℝ × ℝ => max p.1 (ρ * p.1 + s * p.2)) = fun p =>
      ((1 + ρ) / 2 * p.1 + s / 2 * p.2) + 1 / 2 * |(1 - ρ) * p.1 + (-s) * p.2| := by
    funext p
    rcases le_total p.1 (ρ * p.1 + s * p.2) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
  rw [e, integral_add (hlin _ _) ((hlin _ _).abs.const_mul _), hlin0, zero_add,
    integral_const_mul]
  rcases h2.lt_or_eq with h2 | rfl
  · set c := √(2 * (1 - ρ))
    have hc : 0 < c := Real.sqrt_pos.2 (by linarith)
    have hc2 : c ^ 2 = 2 * (1 - ρ) := Real.sq_sqrt (by linarith)
    have hs2 : s ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
    have hab : ((1 - ρ) / c) ^ 2 + (-s / c) ^ 2 = 1 := by
      rw [div_pow, div_pow, neg_sq, hs2, hc2]
      field_simp
      ring
    have e2 : (fun p : ℝ × ℝ => |(1 - ρ) * p.1 + (-s) * p.2|) =
        fun p => c * |(1 - ρ) / c * p.1 + -s / c * p.2| := by
      funext p
      rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc]
      congr 1
      field_simp
    have hm : AEMeasurable (fun p : ℝ × ℝ => (1 - ρ) / c * p.1 + -s / c * p.2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by fun_prop
    have hmap := integral_map (f := fun w : ℝ => |w|) hm (by fun_prop)
    rw [map_prod_gaussianReal hab, integral_abs_gaussianReal] at hmap
    rw [e2, integral_const_mul, ← hmap]
    rw [show (1 / 2 : ℝ) * (c * √(2 / π)) = √(1 / 4 * (c ^ 2 * (2 / π))) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le,
        show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], hc2]
    congr 1
    field_simp
    ring
  · simp [s]

/-- **The fractional moments of the Cauchy law**: `E|X|ᵖ = 1/cos(πp/2)` for `X` standard Cauchy and
`−1 < p < 1`. As `X` has the law of `Y/Z` for independent standard Gaussians `Y, Z`, it is
`E|Y|ᵖ E|Z|⁻ᵖ = Γ((1 + p)/2) Γ((1 − p)/2)/π`, and the reflection formula gives `1/sin(π(1 + p)/2)`. -/
theorem integral_abs_rpow_cauchyMeasure {p : ℝ} (hp1 : -1 < p) (hp2 : p < 1) :
    ∫ x, |x| ^ p ∂(cauchyMeasure 0 1) = 1 / cos (π * p / 2) := by
  have hmeas : Measurable fun q : ℝ × ℝ => (q.1 ^ 2 + q.2 ^ 2, q.2 / q.1) := by fun_prop
  have hC : cauchyMeasure 0 1 =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => q.2 / q.1) := by
    have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1 / 2)
    have h := congrArg (Measure.map Prod.snd) map_sq_add_sq_div_prod_gaussianReal
    rw [Measure.map_map measurable_snd hmeas, Measure.map_snd_prod, measure_univ, one_smul] at h
    exact h.symm
  rw [hC, integral_map (by fun_prop)
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable]
  have hsplit : (fun q : ℝ × ℝ => |q.2 / q.1| ^ p) = fun q => |q.1| ^ (-p) * |q.2| ^ p := by
    ext q
    rw [abs_div, Real.div_rpow (abs_nonneg _) (abs_nonneg _), Real.rpow_neg (abs_nonneg _)]
    ring
  rw [hsplit, integral_prod_mul (fun x : ℝ => |x| ^ (-p)) (fun y : ℝ => |y| ^ p),
    integral_abs_rpow_gaussianReal (by linarith), integral_abs_rpow_gaussianReal hp1]
  have hπ : 0 < π := Real.pi_pos
  have hrefl := Real.Gamma_mul_Gamma_one_sub ((p + 1) / 2)
  rw [show 1 - (p + 1) / 2 = (-p + 1) / 2 by ring,
    show π * ((p + 1) / 2) = π * p / 2 + π / 2 by ring, Real.sin_add_pi_div_two] at hrefl
  have hcos : 0 < cos (π * p / 2) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have h2 : (2 : ℝ) ^ (-p / 2) * 2 ^ (p / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), show -p / 2 + p / 2 = 0 by ring, Real.rpow_zero]
  have hs : √π * √π = π := Real.mul_self_sqrt hπ.le
  calc 2 ^ (-p / 2) * Real.Gamma ((-p + 1) / 2) / √π * (2 ^ (p / 2) * Real.Gamma ((p + 1) / 2) / √π)
      = (2 ^ (-p / 2) * 2 ^ (p / 2)) * (Real.Gamma ((p + 1) / 2) * Real.Gamma ((-p + 1) / 2)) /
          (√π * √π) := by ring
    _ = 1 / cos (π * p / 2) := by
      rw [h2, hrefl, hs]
      field_simp


end CliffordAnalysis
