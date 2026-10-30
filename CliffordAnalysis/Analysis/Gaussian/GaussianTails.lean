/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.OrnsteinUhlenbeckKernel
public import Mathlib.Analysis.Convex.Deriv


/-!
# The tails of the Gaussian

Explicit bounds for the standard Gaussian measure `γ` and its density `φ(x) = (2π)^{−1/2} e^{−x²/2}`:

* `hasDerivAt_gaussianPDFReal_zero_one`, `continuous_gaussianPDFReal_zero_one`,
  `gaussianPDFReal_zero_one_neg`, `gaussianPDFReal_zero_one_abs`, `measureReal_gaussianReal_Ioi`,
  `tendsto_gaussianPDFReal_atTop` — `φ′ = −x φ`, `φ` continuous and even, `γ(r, ∞) = ∫_r^∞ φ`;
* `measureReal_gaussianReal_Ioi_le`, `le_measureReal_gaussianReal_Ioi` — **the Mills ratio
  bounds** `r φ(r)/(1 + r²) ≤ γ(r, ∞) ≤ φ(r)/r`, `r > 0`, `φ` the density.
* `integral_sup'_le_sqrt_two_mul_log` — **the Gaussian maximal inequality** `E maxᵢ Xᵢ ≤ √(2 log n)`
  for `n` independent standard Gaussians.
* `measureReal_gaussianReal_Icc`, `measureReal_gaussianReal_Icc_antitone`,
  `measureReal_gaussianReal_Icc_le` — **Anderson's inequality on the line**: `γ[a − r, a + r]`
  decreases in `|a|`, so `γ[a − r, a + r] ≤ γ[−r, r]`.
* `hasDerivAt_measureReal_gaussianReal_Ioi`, `antitone_millsRatio` — **the Mills ratio
  `γ(x, ∞)/φ(x)` is decreasing on `ℝ`**.
* `integral_Ioi_zero_gaussianPDFReal`, `measureReal_gaussianReal_Ioi_le_half_exp`,
  `measureReal_gaussianReal_abs_gt_le` — **the Chernoff bounds** `γ(r, ∞) ≤ ½ e^{−r²/2}` and
  `γ{|x| > r} ≤ e^{−r²/2}`, `r ≥ 0`.
* `mul_gaussianPDFReal_le_measureReal_gaussianReal_Ioi`, `measureReal_gaussianReal_Ioi_le_div` —
  **the bounds of Birnbaum and Sampford** `(√(x² + 4) − x)/2 · φ(x) ≤ γ(x, ∞)` for every `x` and
  `γ(x, ∞) ≤ 4 φ(x)/(3x + √(x² + 8))` for `x > −1`.
* `hasDerivAt_millsRatio`, `convexOn_millsRatio`, `concaveOn_log_measureReal_gaussianReal_Ioi`,
  `tendsto_mul_millsRatio_atTop` — **the Mills ratio `R` is convex**, `R″ = (1 + x²) R − x ≥ 0`,
  **the tail `γ(x, ∞)` is log-concave**, and `x R(x) → 1` as `x → ∞`.
* `measureReal_gaussianReal_Ioi_div` — **the Laplace representation** `R(x) = ∫_0^∞ e^{−xt − t²/2} dt`.
* `measureReal_gaussianReal_Ioi_pos`, `hasDerivAt_gaussianHazard`, `le_gaussianHazard`,
  `gaussianHazard_mul_sub_le_one`, `monotone_gaussianHazard_and_antitone_sub` —
  **the hazard rate** `h = φ/γ(·, ∞)` has `h′ = h (h − x) ∈ [0, 1]`: `h` increases and `h(x) − x`
  decreases, by the Mills bound and Birnbaum's bound; it is the mean of the truncated Gaussian,
  `∫_t^∞ x φ(x) dx = φ(t)` (`integral_Ioi_mul_gaussianPDFReal`), and with
  `∫_t^∞ x² φ = t φ(t) + γ(t, ∞)` (`integral_Ioi_sq_mul_gaussianPDFReal`) **the truncated variance**
  `1 − h(t)(h(t) − t)` lies in `[0, 1]` (`variance_truncated_gaussian`).
* `millsRemainder`, `millsRemainder_eq`, `measureReal_gaussianReal_Ioi_eq_sum`,
  `measureReal_gaussianReal_Ioi_sub_sum_mem` — **the asymptotic expansion of the tail**
  `γ(x, ∞) = φ(x) ∑_{k < n} (−1)ᵏ (2k − 1)‼/x^{2k+1} + (−1)ⁿ (2n − 1)‼ Rₙ(x)`, `Rₙ = ∫_x^∞ φ/t^{2n} ≥ 0`, so
  the partial sums alternate about `γ(x, ∞)` with error at most the first omitted term.
* `integral_Ioi_sub_mul_gaussianPDFReal`, `integral_Ioi_zero_mul_gaussianPDFReal` — **the Gaussian loss
  function** `∫_t^∞ (x − t) φ = φ(t) − t γ(t, ∞)`, and `E X⁺ = (2π)^{−1/2}`.


Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory Filter Topology Set

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- `φ′(x) = −x φ(x)`. -/
theorem hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
  have e : gaussianPDFReal 0 1 = fun x => (√(2 * π))⁻¹ * rexp (-(x ^ 2) / 2) :=
    funext gaussianPDFReal_zero_one
  rw [e]
  have h : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-x) x := by
    convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; push_cast; ring
  convert (h.exp.const_mul (√(2 * π))⁻¹) using 1
  ring

/-- `φ` is continuous. -/
theorem continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  rw [show gaussianPDFReal 0 1 = fun x => (√(2 * π))⁻¹ * rexp (-(x ^ 2) / 2) from
    funext gaussianPDFReal_zero_one]
  fun_prop

/-- `φ(−x) = φ(x)`. -/
theorem gaussianPDFReal_zero_one_neg (x : ℝ) : gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, neg_sq]

/-- `φ(|x|) = φ(x)`. -/
theorem gaussianPDFReal_zero_one_abs (x : ℝ) : gaussianPDFReal 0 1 |x| = gaussianPDFReal 0 1 x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_neg hx, gaussianPDFReal_zero_one_neg]

/-- `γ(r, ∞) = ∫_r^∞ φ`. -/
theorem measureReal_gaussianReal_Ioi (r : ℝ) :
    (γ).real (Ioi r) = ∫ x in Ioi r, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ => gaussianPDFReal_nonneg _ _ _)]

/-- `φ(x) → 0` as `x → ∞`. -/
theorem tendsto_gaussianPDFReal_atTop : Tendsto (gaussianPDFReal 0 1) atTop (𝓝 0) := by
  have e : gaussianPDFReal 0 1 = fun x => (√(2 * π))⁻¹ * rexp (-(x ^ 2) / 2) :=
    funext gaussianPDFReal_zero_one
  rw [e, show (0 : ℝ) = (√(2 * π))⁻¹ * 0 by simp]
  refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
  have : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have h2 := (tendsto_neg_atTop_atBot.comp this).atBot_div_const (by norm_num : (0 : ℝ) < 2)
  exact h2

/-- **The Mills ratio bound**: `γ(r, ∞) ≤ φ(r)/r` for `r > 0`. -/
theorem measureReal_gaussianReal_Ioi_le {r : ℝ} (hr : 0 < r) :
    (γ).real (Ioi r) ≤ gaussianPDFReal 0 1 r / r := by
  rw [measureReal_gaussianReal_Ioi]
  set φ := gaussianPDFReal 0 1
  have hd : ∀ x ∈ Ici r, HasDerivAt (fun x => -φ x) (x * φ x) x := fun x _ => by
    have := (hasDerivAt_gaussianPDFReal_zero_one x).neg
    rw [neg_mul, neg_neg] at this
    exact this
  have hlim : Tendsto (fun x => -φ x) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal_atTop.neg
  have hpos : ∀ x ∈ Ioi r, 0 ≤ x * φ x := fun x hx =>
    mul_nonneg (hr.trans hx).le (gaussianPDFReal_nonneg _ _ _)
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  have hle : ∫ x in Ioi r, φ x ≤ ∫ x in Ioi r, x * φ x / r := by
    refine setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn (hint.div_const r)
      measurableSet_Ioi fun x hx => ?_
    rw [le_div_iff₀ hr, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt hx) (gaussianPDFReal_nonneg _ _ _)
  rw [integral_div, hval] at hle
  simpa using hle

/-- **The lower Mills ratio bound**: `r φ(r)/(1 + r²) ≤ γ(r, ∞)` for `r > 0`, so the exponent in
`γ{x ≥ r} ≤ e^{−r²/2}` cannot be improved. -/
theorem le_measureReal_gaussianReal_Ioi {r : ℝ} (hr : 0 < r) :
    r / (1 + r ^ 2) * gaussianPDFReal 0 1 r ≤ (γ).real (Ioi r) := by
  rw [measureReal_gaussianReal_Ioi]
  set φ := gaussianPDFReal 0 1
  have hd : ∀ x ∈ Ici r, HasDerivAt (fun x => -(φ x / x)) (φ x * (1 + 1 / x ^ 2)) x := fun x hx => by
    have hx0 : x ≠ 0 := (hr.trans_le hx).ne'
    have := ((hasDerivAt_gaussianPDFReal_zero_one x).div (hasDerivAt_id x) hx0).neg
    convert this using 1
    · funext y; simp [φ]
    · simp only [id]; field_simp; ring
  have hlim : Tendsto (fun x => -(φ x / x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using (tendsto_gaussianPDFReal_atTop.mul h1).neg
  have hpos : ∀ x ∈ Ioi r, 0 ≤ φ x * (1 + 1 / x ^ 2) := fun x hx =>
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity)
  have hint := integrableOn_Ioi_deriv_of_nonneg' hd hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
  have hle : ∫ x in Ioi r, φ x * (1 + 1 / x ^ 2) ≤ ∫ x in Ioi r, φ x * (1 + 1 / r ^ 2) := by
    refine setIntegral_mono_on hint ((integrable_gaussianPDFReal 0 1).integrableOn.mul_const _)
      measurableSet_Ioi fun x hx => ?_
    refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg _ _ _)
    have hx : r < x := hx
    gcongr
  rw [hval, integral_mul_const] at hle
  simp only [zero_sub, neg_neg] at hle
  have h1 : 0 < 1 + 1 / r ^ 2 := by positivity
  have h2 : r / (1 + r ^ 2) * φ r = φ r / r / (1 + 1 / r ^ 2) := by
    field_simp; ring
  rw [h2, div_le_iff₀ h1]
  exact hle

/-- **The Gaussian maximal inequality**: for `n` independent standard Gaussians,
`E maxᵢ Xᵢ ≤ √(2 log n)`; by Jensen, `e^{λ E max} ≤ E e^{λ max} ≤ ∑ᵢ E e^{λ Xᵢ} = n e^{λ²/2}`, and
`λ = E max`. -/
theorem integral_sup'_le_sqrt_two_mul_log {n : ℕ} (hn : 0 < n) :
    ∫ x, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => x i)
      ∂(Measure.pi fun _ : Fin n => γ) ≤ √(2 * Real.log n) := by
  set μ := Measure.pi fun _ : Fin n => γ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  set M : (Fin n → ℝ) → ℝ := fun x => Finset.univ.sup' hne fun i => x i
  have hMc : Continuous M := by
    simp only [M]; fun_prop
  have hcoord : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => x i) μ := fun i => by
    have h := (measurePreserving_eval (fun _ : Fin n => γ) i).integrable_comp
      (g := fun t : ℝ => t) (by fun_prop)
    exact h.2 ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl)
  have hexpc : ∀ (c : ℝ) (i : Fin n), Integrable (fun x : Fin n → ℝ => rexp (c * x i)) μ ∧
      ∫ x, rexp (c * x i) ∂μ = rexp (c ^ 2 / 2) := fun c i => by
    refine ⟨?_, ?_⟩
    · have h := (measurePreserving_eval (fun _ : Fin n => γ) i).integrable_comp
        (g := fun t : ℝ => rexp (c * t)) (by fun_prop)
      exact h.2 (integrable_exp_mul_gaussianReal c)
    · rw [show μ = Measure.pi (fun _ : Fin n => γ) from rfl,
        integral_comp_eval (μ := fun _ : Fin n => γ) (i := i) (f := fun t : ℝ => rexp (c * t))
          (by fun_prop : Measurable fun t : ℝ => rexp (c * t)).aestronglyMeasurable,
        integral_exp_mul_gaussianReal]
  have hMb : ∀ x, |M x| ≤ ∑ i, |x i| := fun x => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne fun i => x i
    simp only [M, hi]
    exact Finset.single_le_sum (f := fun i => |x i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
  have hMi : Integrable M μ :=
    (integrable_finsetSum _ fun i _ => (hcoord i).abs).mono' hMc.aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hMb x)
  set E := ∫ x, M x ∂μ
  -- `λ E ≤ log n + λ²/2` for `λ > 0`
  have key : ∀ c : ℝ, 0 < c → c * E ≤ Real.log n + c ^ 2 / 2 := fun c hc => by
    have hsum : ∀ x, rexp (c * M x) ≤ ∑ i, rexp (c * x i) := fun x => by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hne fun i => x i
      simp only [M, hi]
      exact Finset.single_le_sum (f := fun i => rexp (c * x i)) (fun j _ => (Real.exp_pos _).le)
        (Finset.mem_univ i)
    have hsi : Integrable (fun x => ∑ i, rexp (c * x i)) μ :=
      integrable_finsetSum _ fun i _ => (hexpc c i).1
    have hei : Integrable (fun x => rexp (c * M x)) μ :=
      hsi.mono' (by fun_prop) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hsum x)
    have hJ : rexp (c * E) ≤ ∫ x, rexp (c * M x) ∂μ := by
      -- the tangent line `e^y ≥ e^a (1 + y − a)` at `a = c E`
      have hpt : ∀ x, rexp (c * E) * (1 + (c * M x - c * E)) ≤ rexp (c * M x) := fun x => by
        have := Real.add_one_le_exp (c * M x - c * E)
        calc rexp (c * E) * (1 + (c * M x - c * E)) ≤ rexp (c * E) * rexp (c * M x - c * E) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ = rexp (c * M x) := by rw [← Real.exp_add]; ring_nf
      have hli : Integrable (fun x => rexp (c * E) * (1 + (c * M x - c * E))) μ :=
        ((integrable_const 1).add ((hMi.const_mul c).sub (integrable_const _))).const_mul _
      have h := integral_mono hli hei hpt
      have j1 : Integrable (fun x => c * M x) μ := hMi.const_mul c
      have j2 : Integrable (fun x => c * M x - c * E) μ := j1.sub (integrable_const _)
      have j3 : Integrable (fun _ : Fin n → ℝ => (1 : ℝ)) μ := integrable_const 1
      rw [integral_const_mul, integral_add j3 j2, integral_sub j1 (integrable_const _),
        integral_const_mul] at h
      simpa [E] using h
    have hI : ∫ x, rexp (c * M x) ∂μ ≤ n * rexp (c ^ 2 / 2) := by
      refine (integral_mono hei hsi hsum).trans_eq ?_
      rw [integral_finsetSum _ fun i _ => (hexpc c i).1]
      simp [(hexpc c _).2]
    have h := hJ.trans hI
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp, Real.log_mul hn'.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  -- choose `λ = E`
  rcases le_or_gt E 0 with h0 | h0
  · exact h0.trans (Real.sqrt_nonneg _)
  · have := key E h0
    exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- `γ[c, d] = ∫_c^d φ` for `c ≤ d`. -/
theorem measureReal_gaussianReal_Icc {c d : ℝ} (h : c ≤ d) :
    (γ).real (Icc c d) = ∫ x in c..d, gaussianPDFReal 0 1 x := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg _ _ _),
    intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]

/-- **Anderson's inequality on the line**: the Gaussian measure of `[a − r, a + r]` decreases in
`|a|`; for `0 ≤ a ≤ b`, `γ[b − r, b + r] ≤ γ[a − r, a + r]`, as
`d/da γ[a − r, a + r] = φ(a + r) − φ(a − r) ≤ 0` for `a ≥ 0`. -/
theorem measureReal_gaussianReal_Icc_antitone {r : ℝ} (hr : 0 ≤ r) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : (γ).real (Icc (b - r) (b + r)) ≤ (γ).real (Icc (a - r) (a + r)) := by
  set φ := gaussianPDFReal 0 1
  have hφc : Continuous φ := continuous_gaussianPDFReal_zero_one
  set g : ℝ → ℝ := fun s => ∫ x in (s - r)..(s + r), φ x
  have hg : ∀ s, HasDerivAt g (φ (s + r) - φ (s - r)) s := fun s => by
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable 0 (s + r))
      (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt).comp s ((hasDerivAt_id s).add_const r)
    have h2 := (intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable 0 (s - r))
      (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt).comp s ((hasDerivAt_id s).sub_const r)
    have e : g = fun s => (∫ x in (0 : ℝ)..(s + r), φ x) - ∫ x in (0 : ℝ)..(s - r), φ x :=
      funext fun s => by
        simp only [g]
        rw [intervalIntegral.integral_interval_sub_left (hφc.intervalIntegrable _ _)
          (hφc.intervalIntegrable _ _)]
    rw [e]
    convert h1.sub h2 using 1
    · funext y; rfl
    · simp
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun s => (hg s).continuousAt).continuousOn
      (fun s _ => (hg s).differentiableAt.differentiableWithinAt) fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hg s).deriv, sub_nonpos]
    have hs' : 0 < s := hs
    simp only [φ, gaussianPDFReal_zero_one]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have : (s - r) ^ 2 ≤ (s + r) ^ 2 := by nlinarith
    linarith
  rw [measureReal_gaussianReal_Icc (by linarith), measureReal_gaussianReal_Icc (by linarith)]
  exact hanti (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab

/-- **Anderson's inequality on the line**, centred form: `γ[a − r, a + r] ≤ γ[−r, r]` for all `a`. -/
theorem measureReal_gaussianReal_Icc_le {r : ℝ} (hr : 0 ≤ r) (a : ℝ) :
    (γ).real (Icc (a - r) (a + r)) ≤ (γ).real (Icc (-r) r) := by
  have h0 := measureReal_gaussianReal_Icc_antitone hr le_rfl (abs_nonneg a)
  simp only [zero_sub, zero_add] at h0
  rcases le_or_gt 0 a with ha | ha
  · rwa [abs_of_nonneg ha] at h0
  · rw [abs_of_neg ha] at h0
    refine le_trans (le_of_eq ?_) h0
    rw [measureReal_gaussianReal_Icc (by linarith), measureReal_gaussianReal_Icc (by linarith)]
    rw [show -a - r = -(a + r) by ring, show -a + r = -(a - r) by ring,
      ← intervalIntegral.integral_comp_neg]
    simp_rw [gaussianPDFReal_zero_one_neg]

/-- `d/dx γ(x, ∞) = −φ(x)`. -/
theorem hasDerivAt_measureReal_gaussianReal_Ioi (x : ℝ) :
    HasDerivAt (fun y => (γ).real (Ioi y)) (-gaussianPDFReal 0 1 x) x := by
  have hφc := continuous_gaussianPDFReal_zero_one
  have hφi := integrable_gaussianPDFReal 0 1
  have h1 : ∀ y, (γ).real (Ioi y) =
      1 - ((∫ t in Iic 0, gaussianPDFReal 0 1 t) + ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t) :=
    fun y => by
    rw [measureReal_gaussianReal_Ioi]
    have hs := intervalIntegral.integral_Iic_add_Ioi (b := y) hφi.integrableOn hφi.integrableOn
    rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hs
    have hd := intervalIntegral.integral_Iic_sub_Iic (a := 0) (b := y) hφi.integrableOn
      hφi.integrableOn
    linarith
  rw [show (fun y => (γ).real (Ioi y)) = fun y =>
    1 - ((∫ t in Iic 0, gaussianPDFReal 0 1 t) + ∫ t in (0 : ℝ)..y, gaussianPDFReal 0 1 t) from
    funext h1]
  have := ((intervalIntegral.integral_hasDerivAt_right (hφc.intervalIntegrable 0 x)
    (hφc.stronglyMeasurableAtFilter _ _) hφc.continuousAt).const_add
    (∫ t in Iic 0, gaussianPDFReal 0 1 t)).const_sub 1
  simpa using this

/-- `R′ = x R − 1` for the Mills ratio `R(x) = γ(x, ∞)/φ(x)`. -/
theorem hasDerivAt_millsRatio (x : ℝ) :
    HasDerivAt (fun x => (γ).real (Ioi x) / gaussianPDFReal 0 1 x)
      (x * ((γ).real (Ioi x) / gaussianPDFReal 0 1 x) - 1) x := by
  have hφ := gaussianPDFReal_pos 0 1 x one_ne_zero
  have := (hasDerivAt_measureReal_gaussianReal_Ioi x).div
    (hasDerivAt_gaussianPDFReal_zero_one x) hφ.ne'
  refine this.congr_deriv ?_
  field_simp
  ring

/-- **The Mills ratio `γ(x, ∞)/φ(x)` is decreasing on `ℝ`**: its derivative is `x R(x) − 1 ≤ 0`, by
the Mills bound `x γ(x, ∞) ≤ φ(x)` for `x > 0`. -/
theorem antitone_millsRatio : Antitone fun x => (γ).real (Ioi x) / gaussianPDFReal 0 1 x := by
  have hφ : ∀ x, 0 < gaussianPDFReal 0 1 x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  have hR := hasDerivAt_millsRatio
  refine antitone_of_deriv_nonpos (fun x => (hR x).differentiableAt) fun x => ?_
  rw [(hR x).deriv, sub_nonpos]
  rcases le_or_gt x 0 with hx | hx
  · have : 0 ≤ (γ).real (Ioi x) / gaussianPDFReal 0 1 x := div_nonneg measureReal_nonneg (hφ x).le
    nlinarith
  · have hm := measureReal_gaussianReal_Ioi_le hx
    rw [le_div_iff₀ hx] at hm
    rw [mul_div_assoc', div_le_one (hφ x)]
    linarith

/-- `∫_0^∞ φ = ½`, by the symmetry of `φ`. -/
theorem integral_Ioi_zero_gaussianPDFReal : ∫ x in Ioi 0, gaussianPDFReal 0 1 x = 1 / 2 := by
  have hφi := integrable_gaussianPDFReal 0 1
  have hs := intervalIntegral.integral_Iic_add_Ioi (b := 0) hφi.integrableOn hφi.integrableOn
  rw [integral_gaussianPDFReal_eq_one 0 one_ne_zero] at hs
  have hsym : ∫ x in Iic 0, gaussianPDFReal 0 1 x = ∫ x in Ioi 0, gaussianPDFReal 0 1 x := by
    have := integral_comp_neg_Ioi (0 : ℝ) (gaussianPDFReal 0 1)
    simp_rw [gaussianPDFReal_zero_one_neg, neg_zero] at this
    exact this.symm
  linarith

/-- **The Chernoff bound with the factor `½`**: `γ(r, ∞) ≤ ½ e^{−r²/2}` for `r ≥ 0`;
`φ(x) ≤ e^{−r²/2} φ(x − r)` on `(r, ∞)`, as `x² ≥ (x − r)² + r²`. -/
theorem measureReal_gaussianReal_Ioi_le_half_exp {r : ℝ} (hr : 0 ≤ r) :
    (γ).real (Ioi r) ≤ 1 / 2 * rexp (-(r ^ 2) / 2) := by
  rw [measureReal_gaussianReal_Ioi]
  have hφi := integrable_gaussianPDFReal 0 1
  have hpt : ∀ x ∈ Ioi r, gaussianPDFReal 0 1 x ≤ rexp (-(r ^ 2) / 2) * gaussianPDFReal 0 1 (x - r) :=
    fun x hx => by
    have hx' : r < x := hx
    rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith
  have hsh : Integrable (fun x => gaussianPDFReal 0 1 (x - r)) := hφi.comp_sub_right r
  have hshift : ∫ x in Ioi r, gaussianPDFReal 0 1 (x - r) = ∫ x in Ioi 0, gaussianPDFReal 0 1 x := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
    have e : (Ioi r).indicator (fun x => gaussianPDFReal 0 1 (x - r)) =
        fun x => (Ioi 0).indicator (gaussianPDFReal 0 1) (x - r) := funext fun x => by
      by_cases h : r < x
      · rw [indicator_of_mem (show x ∈ Ioi r from h), indicator_of_mem (show x - r ∈ Ioi 0 by
          simp only [mem_Ioi]; linarith)]
      · rw [indicator_of_notMem (show x ∉ Ioi r from h), indicator_of_notMem (show x - r ∉ Ioi 0 by
          simp only [mem_Ioi]; linarith)]
    rw [e, integral_sub_right_eq_self (fun y => (Ioi 0).indicator (gaussianPDFReal 0 1) y) r]
  calc ∫ x in Ioi r, gaussianPDFReal 0 1 x
      ≤ ∫ x in Ioi r, rexp (-(r ^ 2) / 2) * gaussianPDFReal 0 1 (x - r) :=
        setIntegral_mono_on hφi.integrableOn (hsh.integrableOn.const_mul _) measurableSet_Ioi hpt
    _ = rexp (-(r ^ 2) / 2) * (1 / 2) := by
        rw [integral_const_mul, hshift, integral_Ioi_zero_gaussianPDFReal]
    _ = _ := by ring

/-- The two-sided Chernoff bound: `γ{|x| > r} ≤ e^{−r²/2}` for `r ≥ 0`. -/
theorem measureReal_gaussianReal_abs_gt_le {r : ℝ} (hr : 0 ≤ r) :
    (γ).real {x | r < |x|} ≤ rexp (-(r ^ 2) / 2) := by
  have hset : {x : ℝ | r < |x|} = Ioi r ∪ Iio (-r) := by
    ext x; simp only [Set.mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio, lt_abs]
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  have hneg : (γ).real (Iio (-r)) = (γ).real (Ioi r) := by
    have hmap : (γ).map (fun x => -x) = γ := by simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    conv_lhs => rw [← hmap]
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iio]
    congr 1; ext x; simp
  rw [hset]
  refine (measureReal_union_le _ _).trans ?_
  rw [hneg]
  have := measureReal_gaussianReal_Ioi_le_half_exp hr
  linarith

/-- **Birnbaum's lower bound for the Mills ratio**: `(√(x² + 4) − x)/2 · φ(x) ≤ γ(x, ∞)` for every
real `x`, the difference being decreasing with limit `0` at `∞`. -/
theorem mul_gaussianPDFReal_le_measureReal_gaussianReal_Ioi (x : ℝ) :
    (√(x ^ 2 + 4) - x) / 2 * gaussianPDFReal 0 1 x ≤ (γ).real (Ioi x) := by
  have hφ : ∀ x, 0 < gaussianPDFReal 0 1 x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  have hs : ∀ x : ℝ, 0 < √(x ^ 2 + 4) := fun x => Real.sqrt_pos.2 (by positivity)
  have hs2 : ∀ x : ℝ, √(x ^ 2 + 4) ^ 2 = x ^ 2 + 4 := fun x => Real.sq_sqrt (by positivity)
  set g : ℝ → ℝ := fun x => (γ).real (Ioi x) - (√(x ^ 2 + 4) - x) / 2 * gaussianPDFReal 0 1 x
  have hg : ∀ x, HasDerivAt g (gaussianPDFReal 0 1 x *
      ((√(x ^ 2 + 4) - x) / 2 * (1 / √(x ^ 2 + 4) - (√(x ^ 2 + 4) - x) / 2))) x := fun x => by
    have hq : HasDerivAt (fun x : ℝ => x ^ 2 + 4) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const 4
    have hsq := hq.sqrt (by positivity)
    have hc := (hsq.sub (hasDerivAt_id x)).div_const 2
    have := (hasDerivAt_measureReal_gaussianReal_Ioi x).sub
      (hc.mul (hasDerivAt_gaussianPDFReal_zero_one x))
    refine this.congr_deriv ?_
    have h0 := (hs x).ne'
    have h2 := hs2 x
    have hu : √(x ^ 2 + 4) * (√(x ^ 2 + 4))⁻¹ = 1 := mul_inv_cancel₀ h0
    simp only [Pi.sub_apply, id]
    linear_combination (gaussianPDFReal 0 1 x / 4) * h2 - (gaussianPDFReal 0 1 x / 2) * hu
  have hanti : Antitone g := by
    refine antitone_of_deriv_nonpos (fun x => (hg x).differentiableAt) fun x => ?_
    rw [(hg x).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (hφ x).le (mul_nonpos_of_nonneg_of_nonpos ?_ ?_)
    · have : x ≤ √(x ^ 2 + 4) := by
        nlinarith [hs x, hs2 x]
      linarith
    · rw [sub_nonpos, div_le_iff₀ (hs x)]
      nlinarith [hs x, hs2 x, sq_nonneg (x * √(x ^ 2 + 4) - x ^ 2 - 2),
        mul_self_nonneg (x + √(x ^ 2 + 4))]
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h2 : Tendsto (fun x => 2 * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
      simpa using tendsto_gaussianPDFReal_atTop.const_mul 2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 1] with x hx
    have hm := measureReal_gaussianReal_Ioi_le (by linarith : (0 : ℝ) < x)
    have hm' : gaussianPDFReal 0 1 x / x ≤ gaussianPDFReal 0 1 x :=
      div_le_self (hφ x).le hx
    have hc0 : 0 ≤ (√(x ^ 2 + 4) - x) / 2 := by nlinarith [hs x, hs2 x]
    have hc1 : (√(x ^ 2 + 4) - x) / 2 ≤ 1 := by nlinarith [hs x, hs2 x]
    have hp := hφ x
    have hn := (measureReal_nonneg : 0 ≤ (γ).real (Ioi x))
    rw [Real.norm_eq_abs, abs_le]
    simp only [g]
    constructor <;> nlinarith
  have := hanti.le_of_tendsto hlim x
  simp only [g] at this
  linarith

/-- **Sampford's upper bound for the Mills ratio**: `γ(x, ∞) ≤ 4 φ(x)/(3x + √(x² + 8))` for `x > −1`,
the difference being decreasing on `(−1, ∞)` with limit `0` at `∞`. -/
theorem measureReal_gaussianReal_Ioi_le_div {x : ℝ} (hx : -1 < x) :
    (γ).real (Ioi x) ≤ 4 * gaussianPDFReal 0 1 x / (3 * x + √(x ^ 2 + 8)) := by
  have hφ : ∀ x, 0 < gaussianPDFReal 0 1 x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  have hs : ∀ x : ℝ, 0 < √(x ^ 2 + 8) := fun x => Real.sqrt_pos.2 (by positivity)
  have hs2 : ∀ x : ℝ, √(x ^ 2 + 8) ^ 2 = x ^ 2 + 8 := fun x => Real.sq_sqrt (by positivity)
  have ht : ∀ x : ℝ, -1 < x → 0 < 3 * x + √(x ^ 2 + 8) := fun x hx => by
    nlinarith [hs x, hs2 x]
  set h : ℝ → ℝ := fun x => 4 * gaussianPDFReal 0 1 x / (3 * x + √(x ^ 2 + 8)) - (γ).real (Ioi x)
  have hh : ∀ x, -1 < x → HasDerivAt h (gaussianPDFReal 0 1 x *
      (2 * (x * (x ^ 2 + 6) - √(x ^ 2 + 8) * (x ^ 2 + 2)) /
        (√(x ^ 2 + 8) * (3 * x + √(x ^ 2 + 8)) ^ 2))) x := fun x hx => by
    have hq : HasDerivAt (fun x : ℝ => x ^ 2 + 8) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const 8
    have hsq := hq.sqrt (by positivity)
    have htd := ((hasDerivAt_id x).const_mul 3).add hsq
    have := (((hasDerivAt_gaussianPDFReal_zero_one x).const_mul 4).div htd (ht x hx).ne').sub
      (hasDerivAt_measureReal_gaussianReal_Ioi x)
    refine this.congr_deriv ?_
    have h0 := (hs x).ne'
    have h1 := (ht x hx).ne'
    have h2 := hs2 x
    simp only [Pi.add_apply, id]
    field_simp
    have hu : (x * 3 + √(x ^ 2 + 8)) ^ 2 * ((x * 3 + √(x ^ 2 + 8)) ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero 2 (by linarith [ht x hx]))
    linear_combination (gaussianPDFReal 0 1 x * ((x * 3 + √(x ^ 2 + 8)) ^ 2)⁻¹ *
      (2 * x + √(x ^ 2 + 8))) * h2 - (gaussianPDFReal 0 1 x * √(x ^ 2 + 8)) * hu
  have hanti : AntitoneOn h (Ioi (-1)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi _) ?_ ?_ fun y hy => ?_
    · exact HasDerivAt.continuousOn fun y hy => hh y hy
    · exact fun y hy => (hh y (by simpa using interior_subset hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi] at hy
      rw [(hh y hy).deriv]
      refine mul_nonpos_of_nonneg_of_nonpos (hφ y).le (div_nonpos_of_nonpos_of_nonneg ?_ (by
        have := hs y; positivity))
      have : y * (y ^ 2 + 6) ≤ √(y ^ 2 + 8) * (y ^ 2 + 2) := by
        rcases le_or_gt y 0 with hy0 | hy0
        · nlinarith [hs y]
        · have hb : (√(y ^ 2 + 8) * (y ^ 2 + 2)) ^ 2 = (y * (y ^ 2 + 6)) ^ 2 + 32 := by
            rw [mul_pow, hs2]; ring
          have ha : 0 < y * (y ^ 2 + 6) := by positivity
          have hb0 : 0 < √(y ^ 2 + 8) * (y ^ 2 + 2) := by have := hs y; positivity
          nlinarith
      linarith
  have hlim : Tendsto h atTop (𝓝 0) := by
    have h2 : Tendsto (fun x => 2 * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
      simpa using tendsto_gaussianPDFReal_atTop.const_mul 2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [eventually_ge_atTop 1] with y hy
    have hm := measureReal_gaussianReal_Ioi_le (by linarith : (0 : ℝ) < y)
    have hm' : gaussianPDFReal 0 1 y / y ≤ gaussianPDFReal 0 1 y :=
      div_le_self (hφ y).le hy
    have hp := hφ y
    have hn := (measureReal_nonneg : 0 ≤ (γ).real (Ioi y))
    have ht' := ht y (by linarith)
    have hc : 4 * gaussianPDFReal 0 1 y / (3 * y + √(y ^ 2 + 8)) ≤ gaussianPDFReal 0 1 y := by
      have hs1 : 1 ≤ √(y ^ 2 + 8) := by nlinarith [hs y, hs2 y]
      rw [div_le_iff₀ ht']
      nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ 3 * y + √(y ^ 2 + 8) by linarith) hp.le]
    have hc0 : 0 ≤ 4 * gaussianPDFReal 0 1 y / (3 * y + √(y ^ 2 + 8)) := by positivity
    rw [Real.norm_eq_abs, abs_le]
    simp only [h]
    constructor <;> nlinarith
  have hle : ∀ᶠ y in atTop, h y ≤ h x := by
    filter_upwards [eventually_ge_atTop x] with y hy
    exact hanti hx (show -1 < y by linarith) hy
  have := le_of_tendsto hlim hle
  simp only [h] at this
  linarith

/-- **The Mills ratio is convex**: `R″ = (1 + x²) R − x ≥ 0`, by the lower Mills ratio bound. -/
theorem convexOn_millsRatio :
    ConvexOn ℝ univ fun x => (γ).real (Ioi x) / gaussianPDFReal 0 1 x := by
  set R := fun x => (γ).real (Ioi x) / gaussianPDFReal 0 1 x with hRdef
  have hφ : ∀ x, 0 < gaussianPDFReal 0 1 x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  have hR' : deriv R = fun x => x * R x - 1 := funext fun x => (hasDerivAt_millsRatio x).deriv
  have hR'' : ∀ x, HasDerivAt (deriv R) ((1 + x ^ 2) * R x - x) x := fun x => by
    rw [hR']
    have := (((hasDerivAt_id x).mul (hasDerivAt_millsRatio x)).sub_const 1)
    refine this.congr_deriv ?_
    simp only [id]; ring
  refine convexOn_univ_of_deriv2_nonneg (fun x => (hasDerivAt_millsRatio x).differentiableAt)
    (fun x => (hR'' x).differentiableAt) fun x => ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_comp]
  rw [(hR'' x).deriv, sub_nonneg]
  have hR0 : 0 ≤ R x := div_nonneg measureReal_nonneg (hφ x).le
  rcases le_or_gt x 0 with hx | hx
  · nlinarith [sq_nonneg x]
  · have hm := le_measureReal_gaussianReal_Ioi hx
    have : x ≤ (1 + x ^ 2) * R x := by
      simp only [R]
      rw [mul_div_assoc', le_div_iff₀ (hφ x)]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hm
      linarith
    exact this

/-- **The Gaussian tail is log-concave**: `x ↦ log γ(x, ∞)` is concave, its derivative `−1/R` being
decreasing with the Mills ratio `R`. -/
theorem concaveOn_log_measureReal_gaussianReal_Ioi :
    ConcaveOn ℝ univ fun x => Real.log ((γ).real (Ioi x)) := by
  have hφ : ∀ x, 0 < gaussianPDFReal 0 1 x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  have hT : ∀ x, 0 < (γ).real (Ioi x) := fun x => by
    have h := mul_gaussianPDFReal_le_measureReal_gaussianReal_Ioi x
    have hs : x < √(x ^ 2 + 4) := by
      nlinarith [Real.sqrt_nonneg (x ^ 2 + 4), Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + 4 by positivity)]
    have : 0 < (√(x ^ 2 + 4) - x) / 2 * gaussianPDFReal 0 1 x :=
      mul_pos (by linarith) (hφ x)
    linarith
  have hd : ∀ x, HasDerivAt (fun x => Real.log ((γ).real (Ioi x)))
      (-(((γ).real (Ioi x) / gaussianPDFReal 0 1 x)⁻¹)) x := fun x => by
    have := (hasDerivAt_measureReal_gaussianReal_Ioi x).log (hT x).ne'
    refine this.congr_deriv ?_
    rw [inv_div]; ring
  refine AntitoneOn.concaveOn_of_deriv convex_univ
    (HasDerivAt.continuousOn fun x _ => hd x) (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  intro a _ b _ hab
  rw [(hd a).deriv, (hd b).deriv, neg_le_neg_iff]
  exact inv_anti₀ (div_pos (hT b) (hφ b)) (antitone_millsRatio hab)

/-- **The Mills ratio is asymptotic to `1/x`**: `x γ(x, ∞)/φ(x) → 1` as `x → ∞`, squeezed between
`x²/(1 + x²)` and `1` by the Mills ratio bounds. -/
theorem tendsto_mul_millsRatio_atTop :
    Tendsto (fun x => x * ((γ).real (Ioi x) / gaussianPDFReal 0 1 x)) atTop (𝓝 1) := by
  have hφ : ∀ x, 0 < gaussianPDFReal 0 1 x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  have hlow : Tendsto (fun x : ℝ => 1 - 1 / (1 + x ^ 2)) atTop (𝓝 1) := by
    have : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop two_ne_zero)
    simpa using tendsto_const_nhds.sub (this.inv_tendsto_atTop.congr fun x => (one_div _).symm)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hm := le_measureReal_gaussianReal_Ioi hx
    rw [mul_div_assoc', le_div_iff₀ (hφ x)]
    have h1 : 1 - 1 / (1 + x ^ 2) = x * (x / (1 + x ^ 2)) := by field_simp; ring
    rw [h1]
    have := mul_le_mul_of_nonneg_left hm hx.le
    linarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hm := measureReal_gaussianReal_Ioi_le hx
    rw [mul_div_assoc', div_le_one (hφ x)]
    rw [le_div_iff₀ hx] at hm
    linarith

/-- **The Laplace representation of the Mills ratio**: `γ(x, ∞)/φ(x) = ∫_0^∞ e^{−xt − t²/2} dt`,
from `φ(x + t) = φ(x) e^{−xt − t²/2}`. -/
theorem measureReal_gaussianReal_Ioi_div (x : ℝ) :
    (γ).real (Ioi x) / gaussianPDFReal 0 1 x = ∫ t in Ioi 0, rexp (-(x * t) - t ^ 2 / 2) := by
  have hφ := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hshift : ∫ y in Ioi x, gaussianPDFReal 0 1 y = ∫ t in Ioi 0, gaussianPDFReal 0 1 (t + x) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self _ x]
    congr 1
    funext t
    by_cases ht : 0 < t
    · rw [indicator_of_mem (show t + x ∈ Ioi x by simp [ht]), indicator_of_mem (show t ∈ Ioi 0 from ht)]
    · rw [indicator_of_notMem (show t + x ∉ Ioi x by simpa using ht),
        indicator_of_notMem (show t ∉ Ioi 0 from ht)]
  rw [div_eq_iff hφ.ne', measureReal_gaussianReal_Ioi, hshift, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [gaussianPDFReal_zero_one]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- `γ(x, ∞) > 0`, by Birnbaum's bound. -/
theorem measureReal_gaussianReal_Ioi_pos (x : ℝ) : 0 < (γ).real (Ioi x) := by
  have h := mul_gaussianPDFReal_le_measureReal_gaussianReal_Ioi x
  have hs : x < √(x ^ 2 + 4) := by
    nlinarith [Real.sqrt_nonneg (x ^ 2 + 4), Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 + 4 by positivity)]
  have : 0 < (√(x ^ 2 + 4) - x) / 2 * gaussianPDFReal 0 1 x :=
    mul_pos (by linarith) (gaussianPDFReal_pos 0 1 x one_ne_zero)
  linarith

/-- The hazard rate `h = φ/γ(·, ∞)` has `h′ = h (h − x)`. -/
theorem hasDerivAt_gaussianHazard (x : ℝ) :
    HasDerivAt (fun x => gaussianPDFReal 0 1 x / (γ).real (Ioi x))
      (gaussianPDFReal 0 1 x / (γ).real (Ioi x) *
        (gaussianPDFReal 0 1 x / (γ).real (Ioi x) - x)) x := by
  have hT := measureReal_gaussianReal_Ioi_pos x
  refine ((hasDerivAt_gaussianPDFReal_zero_one x).div (hasDerivAt_measureReal_gaussianReal_Ioi x)
    hT.ne').congr_deriv ?_
  field_simp
  ring

/-- `x ≤ h(x) = φ(x)/γ(x, ∞)`, by the Mills bound `x γ(x, ∞) ≤ φ(x)`. -/
theorem le_gaussianHazard (x : ℝ) : x ≤ gaussianPDFReal 0 1 x / (γ).real (Ioi x) := by
  have hφ := gaussianPDFReal_pos 0 1 x one_ne_zero
  have hT := measureReal_gaussianReal_Ioi_pos x
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (div_pos hφ hT).le
  · rw [le_div_iff₀ hT]
    have := measureReal_gaussianReal_Ioi_le hx
    rw [le_div_iff₀ hx] at this
    linarith

/-- `h(x) (h(x) − x) ≤ 1` for `h = φ/γ(·, ∞)`, by Birnbaum's bound: `T² + x φ T − φ² =
(T − c φ)(T + (c + x) φ) ≥ 0`, `c = (√(x² + 4) − x)/2`, `c² + x c = 1`. -/
theorem gaussianHazard_mul_sub_le_one (x : ℝ) :
    gaussianPDFReal 0 1 x / (γ).real (Ioi x) *
      (gaussianPDFReal 0 1 x / (γ).real (Ioi x) - x) ≤ 1 := by
  set T := (γ).real (Ioi x)
  set φx := gaussianPDFReal 0 1 x
  set s := √(x ^ 2 + 4)
  have hs2 : s ^ 2 = x ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hB : (s - x) / 2 * φx ≤ T := mul_gaussianPDFReal_le_measureReal_gaussianReal_Ioi x
  have hT0 : 0 < T := measureReal_gaussianReal_Ioi_pos x
  have hφ0 : 0 < φx := gaussianPDFReal_pos 0 1 x one_ne_zero
  rw [div_mul_eq_mul_div, div_sub' hT0.ne', mul_div_assoc', div_div, div_le_one (by positivity)]
  have hsx : 0 ≤ s + x := by nlinarith
  have key : T * T - φx * (φx - T * x) = (T - (s - x) / 2 * φx) * (T + (s + x) / 2 * φx) +
      φx ^ 2 * (s ^ 2 - x ^ 2 - 4) / 4 := by ring
  have hprod : 0 ≤ (T - (s - x) / 2 * φx) * (T + (s + x) / 2 * φx) :=
    mul_nonneg (sub_nonneg.2 hB) (by positivity)
  rw [hs2, show x ^ 2 + 4 - x ^ 2 - 4 = (0 : ℝ) by ring, mul_zero, zero_div, add_zero] at key
  change φx * (φx - T * x) ≤ T * T
  linarith

/-- **The Gaussian hazard rate**: `h = φ/γ(·, ∞)` is increasing and `x ↦ h(x) − x` is decreasing,
`0 ≤ h′ = h (h − x) ≤ 1`, by the Mills bound `x γ(x, ∞) ≤ φ(x)` and Birnbaum's bound. -/
theorem monotone_gaussianHazard_and_antitone_sub :
    Monotone (fun x => gaussianPDFReal 0 1 x / (γ).real (Ioi x)) ∧
      Antitone (fun x => gaussianPDFReal 0 1 x / (γ).real (Ioi x) - x) := by
  refine ⟨monotone_of_deriv_nonneg (fun x => (hasDerivAt_gaussianHazard x).differentiableAt)
    fun x => ?_, antitone_of_deriv_nonpos (fun x =>
      ((hasDerivAt_gaussianHazard x).sub (hasDerivAt_id' x)).differentiableAt) fun x => ?_⟩
  · rw [(hasDerivAt_gaussianHazard x).deriv]
    exact mul_nonneg (div_pos (gaussianPDFReal_pos 0 1 x one_ne_zero)
      (measureReal_gaussianReal_Ioi_pos x)).le (sub_nonneg.2 (le_gaussianHazard x))
  · have hd : HasDerivAt (fun x => gaussianPDFReal 0 1 x / (γ).real (Ioi x) - x)
        (gaussianPDFReal 0 1 x / (γ).real (Ioi x) *
          (gaussianPDFReal 0 1 x / (γ).real (Ioi x) - x) - 1) x :=
      (hasDerivAt_gaussianHazard x).sub (hasDerivAt_id' x)
    rw [hd.deriv, sub_nonpos]
    exact gaussianHazard_mul_sub_le_one x

/-- **The mean of the truncated Gaussian**: `∫_t^∞ x φ(x) dx = φ(t)` for every `t`, so
`E[X | X > t] = φ(t)/γ(t, ∞)` is the hazard rate. -/
theorem integral_Ioi_mul_gaussianPDFReal (t : ℝ) :
    ∫ x in Ioi t, x * gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 t := by
  have hd : ∀ x ∈ Ici t, HasDerivAt (fun x => -gaussianPDFReal 0 1 x) (x * gaussianPDFReal 0 1 x) x :=
    fun x _ => by
    have := (hasDerivAt_gaussianPDFReal_zero_one x).neg
    rw [neg_mul, neg_neg] at this
    exact this
  have hlim : Tendsto (fun x => -gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
    simpa using tendsto_gaussianPDFReal_atTop.neg
  have hint : Integrable (fun x => x * gaussianPDFReal 0 1 x) := by
    have e : (fun x => x * gaussianPDFReal 0 1 x) =
        fun x => (√(2 * π))⁻¹ * (x * rexp (-(1 / 2) * x ^ 2)) := funext fun x => by
      rw [gaussianPDFReal_zero_one]; ring_nf
    rw [e]
    exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint.integrableOn hlim]
  ring

/-- **The second moment of the truncated Gaussian**: `∫_t^∞ x² φ(x) dx = t φ(t) + γ(t, ∞)`, by parts,
`−x φ − γ(·, ∞)` being an antiderivative of `x² φ`. -/
theorem integral_Ioi_sq_mul_gaussianPDFReal (t : ℝ) :
    ∫ x in Ioi t, x ^ 2 * gaussianPDFReal 0 1 x = t * gaussianPDFReal 0 1 t + (γ).real (Ioi t) := by
  have hd : ∀ x ∈ Ici t, HasDerivAt (fun x => -(x * gaussianPDFReal 0 1 x) - (γ).real (Ioi x))
      (x ^ 2 * gaussianPDFReal 0 1 x) x := fun x _ => by
    have := (((hasDerivAt_id x).mul (hasDerivAt_gaussianPDFReal_zero_one x)).neg).sub
      (hasDerivAt_measureReal_gaussianReal_Ioi x)
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hlim : Tendsto (fun x => -(x * gaussianPDFReal 0 1 x) - (γ).real (Ioi x)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => x * gaussianPDFReal 0 1 x) atTop (𝓝 0) := by
      have e : (fun x => x * gaussianPDFReal 0 1 x) =
          fun x => (√(2 * π))⁻¹ * (x * rexp (-(x ^ 2) / 2)) := funext fun x => by
        rw [gaussianPDFReal_zero_one]; ring
      rw [e, show (0 : ℝ) = (√(2 * π))⁻¹ * 0 by simp]
      refine tendsto_const_nhds.mul ?_
      have := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (1 / 2) (by norm_num)).comp
        (tendsto_pow_atTop (α := ℝ) two_ne_zero)
      refine this.congr' ((eventually_ge_atTop 0).mono fun x hx => ?_)
      simp only [Function.comp_apply]
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hx]
      ring_nf
    have h2 : Tendsto (fun x => (γ).real (Ioi x)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun x => measureReal_nonneg) ?_
        tendsto_gaussianPDFReal_atTop
      filter_upwards [eventually_ge_atTop 1] with x hx
      exact (measureReal_gaussianReal_Ioi_le (by linarith)).trans
        (div_le_self (gaussianPDFReal_nonneg _ _ _) hx)
    simpa using h1.neg.sub h2
  have hint : Integrable (fun x => x ^ 2 * gaussianPDFReal 0 1 x) := by
    have e : (fun x => x ^ 2 * gaussianPDFReal 0 1 x) =
        fun x => (√(2 * π))⁻¹ * (x ^ (2 : ℝ) * rexp (-(1 / 2) * x ^ 2)) := funext fun x => by
      rw [gaussianPDFReal_zero_one, Real.rpow_two]; ring_nf
    rw [e]
    exact (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)).const_mul _
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hint.integrableOn hlim]
  ring

/-- **The variance of the truncated Gaussian**: `Var(X | X > t) = 1 − h(t)(h(t) − t) ∈ [0, 1]`,
`h = φ/γ(·, ∞)`, by the two truncated moments and the two hazard bounds. -/
theorem variance_truncated_gaussian (t : ℝ) :
    (∫ x in Ioi t, x ^ 2 * gaussianPDFReal 0 1 x) / (γ).real (Ioi t) -
        ((∫ x in Ioi t, x * gaussianPDFReal 0 1 x) / (γ).real (Ioi t)) ^ 2 =
      1 - gaussianPDFReal 0 1 t / (γ).real (Ioi t) *
        (gaussianPDFReal 0 1 t / (γ).real (Ioi t) - t) ∧
    0 ≤ (∫ x in Ioi t, x ^ 2 * gaussianPDFReal 0 1 x) / (γ).real (Ioi t) -
        ((∫ x in Ioi t, x * gaussianPDFReal 0 1 x) / (γ).real (Ioi t)) ^ 2 ∧
    (∫ x in Ioi t, x ^ 2 * gaussianPDFReal 0 1 x) / (γ).real (Ioi t) -
        ((∫ x in Ioi t, x * gaussianPDFReal 0 1 x) / (γ).real (Ioi t)) ^ 2 ≤ 1 := by
  have hT := (measureReal_gaussianReal_Ioi_pos t).ne'
  have e : (∫ x in Ioi t, x ^ 2 * gaussianPDFReal 0 1 x) / (γ).real (Ioi t) -
      ((∫ x in Ioi t, x * gaussianPDFReal 0 1 x) / (γ).real (Ioi t)) ^ 2 =
      1 - gaussianPDFReal 0 1 t / (γ).real (Ioi t) *
        (gaussianPDFReal 0 1 t / (γ).real (Ioi t) - t) := by
    rw [integral_Ioi_sq_mul_gaussianPDFReal, integral_Ioi_mul_gaussianPDFReal]
    field_simp
    ring
  refine ⟨e, ?_, ?_⟩ <;> rw [e]
  · linarith [gaussianHazard_mul_sub_le_one t]
  · have h0 : 0 ≤ gaussianPDFReal 0 1 t / (γ).real (Ioi t) :=
      div_nonneg (gaussianPDFReal_nonneg _ _ _) measureReal_nonneg
    nlinarith [le_gaussianHazard t]

/-- **The Gaussian loss function**: `∫_t^∞ (x − t) φ(x) dx = φ(t) − t γ(t, ∞)`, which is `≥ 0`, so
`φ(t) ≥ t γ(t, ∞)` once more, and `E X⁺ = φ(0) = (2π)^{−1/2}`. -/
theorem integral_Ioi_sub_mul_gaussianPDFReal (t : ℝ) :
    ∫ x in Ioi t, (x - t) * gaussianPDFReal 0 1 x =
      gaussianPDFReal 0 1 t - t * (γ).real (Ioi t) := by
  have hint : Integrable (fun x => x * gaussianPDFReal 0 1 x) := by
    have e : (fun x => x * gaussianPDFReal 0 1 x) =
        fun x => (√(2 * π))⁻¹ * (x * rexp (-(1 / 2) * x ^ 2)) := funext fun x => by
      rw [gaussianPDFReal_zero_one]; ring_nf
    rw [e]
    exact (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  have i2 : IntegrableOn (fun x => t * gaussianPDFReal 0 1 x) (Ioi t) :=
    ((integrable_gaussianPDFReal 0 1).const_mul t).integrableOn
  have e : ∀ x, (x - t) * gaussianPDFReal 0 1 x =
      x * gaussianPDFReal 0 1 x - t * gaussianPDFReal 0 1 x := fun x => by ring
  simp_rw [e]
  rw [integral_sub hint.integrableOn i2, integral_Ioi_mul_gaussianPDFReal, integral_const_mul,
    ← measureReal_gaussianReal_Ioi]

/-- `E X⁺ = (2π)^{−1/2}`: `∫_0^∞ x φ(x) dx = φ(0)`. -/
theorem integral_Ioi_zero_mul_gaussianPDFReal :
    ∫ x in Ioi 0, x * gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ := by
  rw [integral_Ioi_mul_gaussianPDFReal, gaussianPDFReal_zero_one]
  simp

/-- The remainders `Rₙ(x) = ∫_x^∞ φ(t)/t^{2n} dt` of the Mills expansion. -/
def millsRemainder (n : ℕ) (x : ℝ) : ℝ := ∫ t in Ioi x, gaussianPDFReal 0 1 t / t ^ (2 * n)

/-- **Integration by parts in the Mills remainders**: `Rₙ(x) = φ(x)/x^{2n+1} − (2n + 1) Rₙ₊₁(x)`,
`x > 0`, `−φ(t)/t^{2n+1}` having derivative `φ(t)/t^{2n} + (2n + 1) φ(t)/t^{2n+2}`. -/
theorem millsRemainder_eq {x : ℝ} (hx : 0 < x) (n : ℕ) :
    millsRemainder n x = gaussianPDFReal 0 1 x / x ^ (2 * n + 1) -
      (2 * n + 1) * millsRemainder (n + 1) x := by
  set g := gaussianPDFReal 0 1
  have hg0 : ∀ t, 0 ≤ g t := fun t => gaussianPDFReal_nonneg _ _ _
  have hd : ∀ t ∈ Ici x, HasDerivAt (fun t => -(g t / t ^ (2 * n + 1)))
      (g t / t ^ (2 * n) + (2 * n + 1) * (g t / t ^ (2 * (n + 1)))) t := fun t ht => by
    have ht0 : t ≠ 0 := (hx.trans_le ht).ne'
    have := ((hasDerivAt_gaussianPDFReal_zero_one t).div (hasDerivAt_pow (2 * n + 1) t)
      (pow_ne_zero _ ht0)).neg
    refine this.congr_deriv ?_
    field_simp
    push_cast
    ring
  have hint : ∀ m : ℕ, IntegrableOn (fun t => g t / t ^ (2 * m)) (Ioi x) := fun m => by
    refine ((integrable_gaussianPDFReal 0 1).integrableOn.div_const (x ^ (2 * m))).mono' ?_ ?_
    · exact ((continuous_gaussianPDFReal_zero_one.continuousOn).div (continuousOn_pow _)
        fun t ht => pow_ne_zero _ (hx.trans ht).ne').aestronglyMeasurable measurableSet_Ioi
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have ht0 : 0 < t := hx.trans ht
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hg0 t) (by positivity))]
      exact div_le_div_of_nonneg_left (hg0 t) (by positivity)
        (pow_le_pow_left₀ hx.le (le_of_lt ht) _)
  have hlim : Tendsto (fun t => -(g t / t ^ (2 * n + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (t ^ (2 * n + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by omega))
    have := (tendsto_gaussianPDFReal_atTop.mul h1).neg
    simpa [div_eq_mul_inv] using this
  have hsum := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((hint n).add ((hint (n + 1)).const_mul _)) hlim
  rw [integral_add (hint n) ((hint (n + 1)).const_mul _), integral_const_mul] at hsum
  unfold millsRemainder
  linarith

/-- `Rₙ(x) ≥ 0` for `x > 0`. -/
theorem millsRemainder_nonneg (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ millsRemainder n x :=
  setIntegral_nonneg measurableSet_Ioi fun _ ht =>
    div_nonneg (gaussianPDFReal_nonneg _ _ _) (pow_nonneg (hx.trans ht).le _)

/-- `R₀(x) = γ(x, ∞)`. -/
theorem millsRemainder_zero (x : ℝ) : millsRemainder 0 x = (γ).real (Ioi x) := by
  simp [millsRemainder, measureReal_gaussianReal_Ioi]

/-- `(2n + 1)‼ = (2n + 1) (2n − 1)‼`, with `(−1)‼ = 1`. -/
theorem doubleFactorial_two_mul_add_one_sub_one (n : ℕ) :
    ((Nat.doubleFactorial (2 * (n + 1) - 1) : ℕ) : ℝ) = (2 * n + 1) * (Nat.doubleFactorial (2 * n - 1) : ℕ) := by
  rcases n with _ | n
  · simp
  · rw [show 2 * (n + 1 + 1) - 1 = (2 * n + 1) + 2 by omega,
      show 2 * (n + 1) - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast; ring

/-- **The asymptotic expansion of the Gaussian tail**: for `x > 0` and every `n`,
`γ(x, ∞) = φ(x) ∑_{k < n} (−1)ᵏ (2k − 1)‼/x^{2k+1} + (−1)ⁿ (2n − 1)‼ Rₙ(x)`. -/
theorem measureReal_gaussianReal_Ioi_eq_sum {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (γ).real (Ioi x) = gaussianPDFReal 0 1 x * ∑ k ∈ Finset.range n,
        (-1) ^ k * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) / x ^ (2 * k + 1) +
      (-1) ^ n * ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℝ) * millsRemainder n x := by
  induction n with
  | zero => simp [millsRemainder_zero]
  | succ n ih =>
    rw [ih, millsRemainder_eq hx n, Finset.sum_range_succ, doubleFactorial_two_mul_add_one_sub_one]
    ring

/-- **The alternating bounds of the expansion**: the error of the `n`-th partial sum has the sign
`(−1)ⁿ` and is at most the first omitted term: `0 ≤ (−1)ⁿ (γ(x, ∞) − Sₙ(x)) ≤ (2n − 1)‼ φ(x)/x^{2n+1}`,
`Sₙ(x) = φ(x) ∑_{k < n} (−1)ᵏ (2k − 1)‼/x^{2k+1}`, `x > 0`. -/
theorem measureReal_gaussianReal_Ioi_sub_sum_mem {x : ℝ} (hx : 0 < x) (n : ℕ) :
    0 ≤ (-1) ^ n * ((γ).real (Ioi x) - gaussianPDFReal 0 1 x * ∑ k ∈ Finset.range n,
        (-1) ^ k * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) / x ^ (2 * k + 1)) ∧
    (-1) ^ n * ((γ).real (Ioi x) - gaussianPDFReal 0 1 x * ∑ k ∈ Finset.range n,
        (-1) ^ k * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) / x ^ (2 * k + 1)) ≤
      ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℝ) * (gaussianPDFReal 0 1 x / x ^ (2 * n + 1)) := by
  have e := measureReal_gaussianReal_Ioi_eq_sum hx n
  have h1 : (-1 : ℝ) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have key : (-1) ^ n * ((γ).real (Ioi x) - gaussianPDFReal 0 1 x * ∑ k ∈ Finset.range n,
      (-1) ^ k * ((Nat.doubleFactorial (2 * k - 1) : ℕ) : ℝ) / x ^ (2 * k + 1)) =
      ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℝ) * millsRemainder n x := by
    rw [e]; linear_combination ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℝ) * millsRemainder n x * h1
  rw [key]
  have hdf : (0 : ℝ) ≤ ((Nat.doubleFactorial (2 * n - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  refine ⟨mul_nonneg hdf (millsRemainder_nonneg n hx), mul_le_mul_of_nonneg_left ?_ hdf⟩
  have := millsRemainder_eq hx n
  have := millsRemainder_nonneg (n + 1) hx
  nlinarith

end CliffordAnalysis
