/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PoissonRepresentation
public import CliffordAnalysis.Smooth.Local
public import CliffordAnalysis.Smooth.FDeriv
public import CliffordAnalysis.Smooth.Inversion
public import CliffordAnalysis.Spherical.Kelvin

/-!
# Locally uniform limits of harmonic and monogenic functions

For `n ≥ 2`, a locally uniform limit of harmonic functions on an open subset of `ℝⁿ` is harmonic
(`harmonicOnNhd_of_tendstoLocallyUniformlyOn`, coordinatewise
`harmonicOnNhd_of_tendstoLocallyUniformlyOn_pi`), and its directional derivatives are the limits of
those of the approximants (`tendsto_fderiv_of_tendstoLocallyUniformlyOn`).  Hence
**Weierstrass' theorem for monogenic functions** [DSS92, II.0.2.2, Theorem 2 (i), p. 149]: a
locally uniform limit of `C²` functions with `D fₖ = 0` is `C²` with `D f = 0`
(`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn`); the convergence of every iterated
derivative, which is (ii), is in `Harmonic/DerivativeConvergence.lean`
(`tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac`).  Locally uniform convergence passes
through the inversion `I*` [DSS92, II.0.2.5, Corollary]
(`tendstoLocallyUniformlyOn_smoothInversion`) and the Kelvin transform
(`tendstoLocallyUniformlyOn_kelvinTransform`).

## The argument

On a closed ball `B̄(c, r) ⊆ Ω` each `uₖ` is the Poisson integral of its values on the sphere
(`eq_poissonIntegral_ball_of_harmonicOnNhd`).  At a point of the open ball, the Poisson integral and
its derivatives are integrals of the data against continuous weights — the kernel and its gradient
(`fderiv_poissonIntegral_apply`) — so they converge with uniformly convergent data
(`tendsto_integral_mul_of_tendstoUniformly`).  The limit is therefore the Poisson integral of its
own boundary values on `B(c, r)`, harmonic, with the derivatives of the limit the limits of the
derivatives; `D` is a fixed linear combination of first derivatives
(`euclideanCliffordCoordinateEquiv_smoothDirac`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The Poisson kernel at a point of the open ball is continuous on the sphere. -/
theorem continuous_poissonKernelFun_sphere {x : 𝔼} (hx : ‖x‖ < 1) :
    Continuous fun ω : unitSphere n => poissonKernelFun n (ω : 𝔼) x := by
  have hne : ∀ ω : unitSphere n, x - (ω : 𝔼) ≠ 0 := fun ω h => by
    have hω : ‖(ω : 𝔼)‖ = 1 := mem_unitSphere_iff.1 ω.2
    rw [sub_eq_zero] at h
    rw [h, hω] at hx
    exact lt_irrefl _ hx
  unfold poissonKernelFun
  refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun ω => Or.inl ?_)
  have := norm_pos_iff.2 (hne ω)
  positivity

/-- The gradient of the Poisson kernel at a point of the open ball is continuous on the sphere. -/
theorem continuous_poissonKernelGrad_sphere {x : 𝔼} (hx : ‖x‖ < 1) :
    Continuous fun ω : unitSphere n => poissonKernelGrad n (ω : 𝔼) x := by
  have hq : ∀ ω : unitSphere n, ‖x - (ω : 𝔼)‖ ^ 2 ≠ 0 := by
    intro ω h0
    have hω : ‖(ω : 𝔼)‖ = 1 := mem_unitSphere_iff.1 ω.2
    have : x = ω := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0))
    rw [this, hω] at hx
    exact lt_irrefl _ hx
  have hc : Continuous fun ω : unitSphere n => ‖x - (ω : 𝔼)‖ ^ 2 := by fun_prop
  have h1 : Continuous fun ω : unitSphere n => -2 * (‖x - (ω : 𝔼)‖ ^ 2) ^ (-(n : ℝ) / 2) :=
    continuous_const.mul (hc.rpow_const fun ω => Or.inl (hq ω))
  have h2 : Continuous fun ω : unitSphere n =>
      -(n : ℝ) * (1 - ‖x‖ ^ 2) * (‖x - (ω : 𝔼)‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) :=
    continuous_const.mul (hc.rpow_const fun ω => Or.inl (hq ω))
  have hv : Continuous fun ω : unitSphere n => x - (ω : 𝔼) := by fun_prop
  exact (h1.smul continuous_const).add (h2.smul hv)

/-- **Integrals against a continuous weight are continuous in uniformly convergent data** on the
sphere, along any filter: `|∫ (fₖ − f) g| ≤ sup |fₖ − f| ∫ |g|`. -/
theorem tendsto_integral_mul_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {F : ι → unitSphere n → ℝ} {f g : unitSphere n → ℝ} (hF : ∀ᶠ k in l, Continuous (F k))
    (hf : Continuous f) (hg : Continuous g) (hlim : TendstoUniformly F f l) :
    Tendsto (fun k => ∫ ω, F k ω * g ω ∂sphereMeasure n) l
      (𝓝 (∫ ω, f ω * g ω ∂sphereMeasure n)) := by
  have hgi : Integrable (fun ω => |g ω|) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous hg.abs
  set C := ∫ ω, |g ω| ∂sphereMeasure n + 1
  have hC : 0 < C := by
    have : 0 ≤ ∫ ω, |g ω| ∂sphereMeasure n := integral_nonneg fun ω => abs_nonneg _
    positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hF, Metric.tendstoUniformly_iff.1 hlim (ε / C) (by positivity)] with k hk hkε
  have hi1 : Integrable (fun ω => F k ω * g ω) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (hk.mul hg)
  have hi2 : Integrable (fun ω => f ω * g ω) (sphereMeasure n) :=
    integrable_sphereMeasure_of_continuous (hf.mul hg)
  rw [Real.dist_eq, ← integral_sub hi1 hi2]
  calc |∫ ω, (F k ω * g ω - f ω * g ω) ∂sphereMeasure n|
      ≤ ∫ ω, ε / C * |g ω| ∂sphereMeasure n := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (hgi.const_mul _) (Eventually.of_forall fun ω => ?_)
        have h1 := (hkε ω).le
        rw [Real.dist_eq, abs_sub_comm] at h1
        rw [Real.norm_eq_abs, show F k ω * g ω - f ω * g ω = (F k ω - f ω) * g ω by ring,
          abs_mul]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = ε / C * ∫ ω, |g ω| ∂sphereMeasure n := integral_const_mul _ _
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hC]
        nlinarith

/-- **The Poisson integral is continuous in its data**: at a point of the open ball, uniform
convergence of continuous data gives convergence of the Poisson integrals. -/
theorem tendsto_poissonIntegral_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {F : ι → unitSphere n → ℝ} {f : unitSphere n → ℝ} (hF : ∀ᶠ k in l, Continuous (F k))
    (hf : Continuous f) (hlim : TendstoUniformly F f l) {x : 𝔼} (hx : ‖x‖ < 1) :
    Tendsto (fun k => poissonIntegral n (F k) x) l (𝓝 (poissonIntegral n f x)) := by
  set σ := (sphereMeasure n).real Set.univ
  have hg : Continuous fun ω : unitSphere n => σ⁻¹ * poissonKernelFun n (ω : 𝔼) x :=
    continuous_const.mul (continuous_poissonKernelFun_sphere hx)
  have h := tendsto_integral_mul_of_tendstoUniformly hF hf hg hlim
  have heq : ∀ h : unitSphere n → ℝ, poissonIntegral n h x =
      ∫ ω, h ω * (σ⁻¹ * poissonKernelFun n (ω : 𝔼) x) ∂sphereMeasure n := fun h => by
    rw [poissonIntegral]
    exact integral_congr_ae (Eventually.of_forall fun ω => by ring)
  rw [heq f]
  exact h.congr' (Eventually.of_forall fun k => (heq (F k)).symm)

/-- **The derivative of the Poisson integral in a direction** `w`, at a point of the open ball:
`Du(x) w = ∫ f(ω) σ⁻¹ ⟨∇ₓ(kernel)(ω, x), w⟩ dσ(ω)`. -/
theorem fderiv_poissonIntegral_apply {f : unitSphere n → ℝ} (hf : Continuous f) {x : 𝔼}
    (hx : ‖x‖ < 1) (w : 𝔼) :
    fderiv ℝ (poissonIntegral n f) x w = ∫ ω, f ω *
      (((sphereMeasure n).real Set.univ)⁻¹ * inner ℝ (poissonKernelGrad n (ω : 𝔼) x) w)
        ∂sphereMeasure n := by
  have hx' : x ∈ ball (0 : 𝔼) 1 := mem_ball_zero_iff.2 hx
  have hc : Continuous fun ω : unitSphere n => (((sphereMeasure n).real Set.univ)⁻¹ * f ω) •
      innerSL ℝ (poissonKernelGrad n (ω : 𝔼) x) :=
    (continuous_const.mul hf).smul ((innerSL ℝ).continuous.comp
      (continuous_poissonKernelGrad_sphere hx))
  rw [(hasFDerivAt_poissonIntegral hf hx').fderiv,
    ContinuousLinearMap.integral_apply (integrable_sphereMeasure_of_continuous hc)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- **Derivatives of the Poisson integral are continuous in its data**: at a point of the open
ball, uniform convergence of continuous data gives convergence of each directional derivative. -/
theorem tendsto_fderiv_poissonIntegral_of_tendstoUniformly {ι : Type*} {l : Filter ι}
    {F : ι → unitSphere n → ℝ} {f : unitSphere n → ℝ} (hF : ∀ᶠ k in l, Continuous (F k))
    (hf : Continuous f) (hlim : TendstoUniformly F f l) {x : 𝔼} (hx : ‖x‖ < 1) (w : 𝔼) :
    Tendsto (fun k => fderiv ℝ (poissonIntegral n (F k)) x w) l
      (𝓝 (fderiv ℝ (poissonIntegral n f) x w)) := by
  have hg : Continuous fun ω : unitSphere n =>
      ((sphereMeasure n).real Set.univ)⁻¹ * inner ℝ (poissonKernelGrad n (ω : 𝔼) x) w :=
    continuous_const.mul ((continuous_poissonKernelGrad_sphere hx).inner continuous_const)
  rw [fderiv_poissonIntegral_apply hf hx]
  refine (tendsto_integral_mul_of_tendstoUniformly hF hf hg hlim).congr' ?_
  filter_upwards [hF] with k hk
  exact (fderiv_poissonIntegral_apply hk hx w).symm

/-- The derivative at the centre of the Poisson integral on `B(x, r)`:
`D[y ↦ P[h]((y − x)/r)](x) v = DP[h](0)(v/r)`. -/
theorem fderiv_poissonIntegral_ball_apply {h : unitSphere n → ℝ} (hh : Continuous h) (x : 𝔼)
    (r : ℝ) (v : 𝔼) :
    fderiv ℝ (fun y => poissonIntegral n h (r⁻¹ • (y - x))) x v =
      fderiv ℝ (poissonIntegral n h) 0 (r⁻¹ • v) := by
  have hA : HasFDerivAt (fun y : 𝔼 => r⁻¹ • (y - x)) (r⁻¹ • ContinuousLinearMap.id ℝ 𝔼) x :=
    ((hasFDerivAt_id x).sub_const x).const_smul r⁻¹
  have h0 : r⁻¹ • (x - x) ∈ ball (0 : 𝔼) 1 := by simp
  have hP := (hasFDerivAt_poissonIntegral hh h0).comp x hA
  have h00 : r⁻¹ • (x - x) = (0 : 𝔼) := by simp
  have hP' : HasFDerivAt (fun y => poissonIntegral n h (r⁻¹ • (y - x))) _ x := hP
  rw [hP'.fderiv, ← (hasFDerivAt_poissonIntegral hh h0).fderiv, h00]
  simp

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → EuclideanSpace ℝ (Fin n) → ℝ}
  {f : EuclideanSpace ℝ (Fin n) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- On a closed ball `B̄(x, r)` inside `Ω`, a locally uniform limit of harmonic functions is the
Poisson integral of its values on the sphere, `n ≥ 2`. -/
theorem eqOn_poissonIntegral_ball_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, HarmonicOnNhd (F k) Ω) (hlim : TendstoLocallyUniformlyOn F f l Ω)
    {x : 𝔼} {r : ℝ} (hr : 0 < r) (hB : closedBall x r ⊆ Ω) :
    Set.EqOn f (fun y => poissonIntegral n (fun ω => f (x + r • (ω : 𝔼))) (r⁻¹ • (y - x)))
      (ball x r) := by
  have hfc : ContinuousOn f Ω :=
    hlim.continuousOn (hF.mono fun _ hk => hk.continuousOn).frequently
  set φ : unitSphere n → 𝔼 := fun ω => x + r • (ω : 𝔼)
  have hφ : ∀ ω, φ ω ∈ closedBall x r := add_smul_mem_closedBall x hr.le
  have hφc : Continuous φ := by fun_prop
  have hg : Continuous (f ∘ φ) := hfc.comp_continuous hφc fun ω => hB (hφ ω)
  have hU : TendstoUniformly (fun k => F k ∘ φ) (f ∘ φ) l := by
    have h := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hlim _ hB
      (isCompact_closedBall x r)).comp φ
    rw [← tendstoUniformlyOn_univ]
    exact h.mono fun ω _ => hφ ω
  intro y hy
  have hz : ‖r⁻¹ • (y - x)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_one₀ hr,
      ← dist_eq_norm]
    exact hy
  have h1 : Tendsto (fun k => F k y) l (𝓝 (f y)) :=
    hlim.tendsto_at (ball_subset_closedBall.trans hB hy)
  have h2 := tendsto_poissonIntegral_of_tendstoUniformly
    (hF.mono fun _ hk => (hk.continuousOn.mono hB).comp_continuous hφc hφ) hg hU hz
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [hF] with k hk
  exact eq_poissonIntegral_ball_of_harmonicOnNhd hn hr (hk.continuousOn.mono hB)
    (hk.mono (ball_subset_closedBall.trans hB)) hy

/-- **Weierstrass's theorem for harmonic functions**: a locally uniform limit of harmonic
functions on an open set is harmonic there, `n ≥ 2`. -/
theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, HarmonicOnNhd (F k) Ω) (hlim : TendstoLocallyUniformlyOn F f l Ω) :
    HarmonicOnNhd f Ω := by
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hr : 0 < ε / 2 := half_pos hε
  have hB : closedBall x (ε / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  have hfc : ContinuousOn f Ω :=
    hlim.continuousOn (hF.mono fun _ hk => hk.continuousOn).frequently
  have hg : Continuous fun ω : unitSphere n => f (x + (ε / 2) • (ω : 𝔼)) :=
    hfc.comp_continuous (by fun_prop) fun ω => hB (add_smul_mem_closedBall x hr.le ω)
  refine (harmonicAt_congr_nhds ?_).2 (harmonicOnNhd_poissonIntegral_ball hg x hr x
    (mem_ball_self hr))
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact eqOn_poissonIntegral_ball_of_tendstoLocallyUniformlyOn hn hΩ hF hlim hr hB hy

/-- **Derivatives converge**: for a locally uniform limit of harmonic functions on an open set,
each directional derivative at each point is the limit of those of the approximants, `n ≥ 2`. -/
theorem tendsto_fderiv_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, HarmonicOnNhd (F k) Ω) (hlim : TendstoLocallyUniformlyOn F f l Ω)
    {x : 𝔼} (hx : x ∈ Ω) (v : 𝔼) :
    Tendsto (fun k => fderiv ℝ (F k) x v) l (𝓝 (fderiv ℝ f x v)) := by
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  set r := ε / 2
  have hr : 0 < r := half_pos hε
  have hB : closedBall x r ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  have hfc : ContinuousOn f Ω :=
    hlim.continuousOn (hF.mono fun _ hk => hk.continuousOn).frequently
  set φ : unitSphere n → 𝔼 := fun ω => x + r • (ω : 𝔼)
  have hφ : ∀ ω, φ ω ∈ closedBall x r := add_smul_mem_closedBall x hr.le
  have hφc : Continuous φ := by fun_prop
  have hg : Continuous (f ∘ φ) := hfc.comp_continuous hφc fun ω => hB (hφ ω)
  have hU : TendstoUniformly (fun k => F k ∘ φ) (f ∘ φ) l := by
    have h := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1 hlim _ hB
      (isCompact_closedBall x r)).comp φ
    rw [← tendstoUniformlyOn_univ]
    exact h.mono fun ω _ => hφ ω
  have hGc : ∀ᶠ k in l, Continuous (F k ∘ φ) :=
    hF.mono fun _ hk => (hk.continuousOn.mono hB).comp_continuous hφc hφ
  have hfP : fderiv ℝ f x v = fderiv ℝ (poissonIntegral n (f ∘ φ)) 0 (r⁻¹ • v) := by
    rw [← fderiv_poissonIntegral_ball_apply hg x r v]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact eqOn_poissonIntegral_ball_of_tendstoLocallyUniformlyOn hn hΩ hF hlim hr hB hy
  rw [hfP]
  refine (tendsto_fderiv_poissonIntegral_of_tendstoUniformly hGc hg hU
    (by simp) (r⁻¹ • v)).congr' ?_
  filter_upwards [hF, hGc] with k hk hkc
  rw [← fderiv_poissonIntegral_ball_apply hkc x r v]
  congr 1
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact (eq_poissonIntegral_ball_of_harmonicOnNhd hn hr (hk.continuousOn.mono hB)
    (hk.mono (ball_subset_closedBall.trans hB)) hy).symm

end Limits

/-- **Weierstrass's theorem for harmonic functions**, for values in `ι' → ℝ`, `ι'` finite,
coordinatewise. -/
theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn_pi (hn : 2 ≤ n) {ι ι' : Type*} [Fintype ι']
    {l : Filter ι} [l.NeBot] {F : ι → 𝔼 → ι' → ℝ} {f : 𝔼 → ι' → ℝ} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hF : ∀ᶠ k in l, HarmonicOnNhd (F k) Ω) (hlim : TendstoLocallyUniformlyOn F f l Ω) :
    HarmonicOnNhd f Ω := fun x hx => harmonicAt_pi fun i =>
  harmonicOnNhd_of_tendstoLocallyUniformlyOn hn hΩ
    (hF.mono fun _ hk => hk.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι' => ℝ) i))
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι' => ℝ) i).uniformContinuous.comp_tendstoLocallyUniformlyOn
      hlim) x hx

/-- **A locally uniform limit of monogenic functions is harmonic**, `n ≥ 2`: `C²` functions with
`D fₖ = 0` on an open `Ω` whose coordinates converge locally uniformly have a harmonic limit. -/
theorem harmonicOnNhd_of_tendstoLocallyUniformlyOn_smoothDirac (hn : 2 ≤ n) {ι : Type*}
    {l : Filter ι} [l.NeBot] {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ᶠ k in l, CliffordContDiffOn 2 (F k) Ω ∧
      Set.EqOn (smoothDirac (F k)) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn (fun k => cliffordCoordinatesL2 (F k))
      (cliffordCoordinatesL2 f) l (euclideanSpaceEquiv n ⁻¹' Ω)) :
    HarmonicOnNhd (cliffordCoordinatesL2 f) (euclideanSpaceEquiv n ⁻¹' Ω) :=
  harmonicOnNhd_of_tendstoLocallyUniformlyOn_pi hn
    (hΩ.preimage (euclideanSpaceEquiv n).continuous)
    (hF.mono fun _ hk => hk.1.harmonicOnNhd hΩ hk.2) hlim

/-! ## Monogenic limits -/

/-- A coordinate of a derivative is the derivative of the coordinate. -/
theorem fderiv_apply_apply_of_differentiableAt {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype ι] {G : E → ι → ℝ} {y : E} (hG : DifferentiableAt ℝ G y)
    (w : E) (s : ι) : fderiv ℝ G y w s = fderiv ℝ (fun z => G z s) y w := by
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) s).hasFDerivAt.comp y
    hG.hasFDerivAt
  rw [show (fun z => G z s) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) s) ∘ G
    from rfl, h.fderiv]
  rfl

/-- Left multiplication by `eᵢ`, read in coordinates, as a continuous linear map. -/
def cliffordCoordinateMulι (i : Fin n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      (LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)))
      ∘ₗ (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

/-- **The Dirac operator in coordinates of the inner-product model**: at a point where the
coordinates of `g` are differentiable, the coordinates of `D g(x)` are
`∑ᵢ eᵢ · ∂ᵢ g`, the partials read on `EuclideanSpace ℝ (Fin n)`. -/
theorem euclideanCliffordCoordinateEquiv_smoothDirac
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    euclideanCliffordCoordinateEquiv n (smoothDirac g x) =
      ∑ i, cliffordCoordinateMulι i (fderiv ℝ (cliffordCoordinatesL2 g)
        ((euclideanSpaceEquiv n).symm x) ((euclideanSpaceEquiv n).symm (standardBasisVector i))) := by
  simp only [smoothDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : fderiv ℝ (cliffordCoordinatesL2 g) ((euclideanSpaceEquiv n).symm x)
      ((euclideanSpaceEquiv n).symm (standardBasisVector i)) =
      euclideanCliffordCoordinateEquiv n (smoothPartial i g x) := by
    have hy : euclideanSpaceEquiv n ((euclideanSpaceEquiv n).symm x) = x := by simp
    have hg' : HasFDerivAt (cliffordCoordinates g) (fderiv ℝ (cliffordCoordinates g) x)
        (euclideanSpaceEquiv n ((euclideanSpaceEquiv n).symm x)) := by
      rw [hy]; exact hg.hasFDerivAt
    have hd := hg'.comp ((euclideanSpaceEquiv n).symm x)
      (euclideanSpaceEquiv n).hasFDerivAt
    rw [show cliffordCoordinatesL2 g = cliffordCoordinates g ∘ euclideanSpaceEquiv n from rfl,
      hd.fderiv]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [← cliffordCoordinates_smoothPartial_apply i g x hg, cliffordCoordinates_apply]
  rw [h1]
  simp [cliffordCoordinateMulι, smul_eq_mul]

/-- **Weierstrass' theorem for monogenic functions** [DSS92, II.0.2.2, Theorem 2 (i), p. 149],
`n ≥ 2`: if `C²` functions with `D fₖ = 0` on an open `Ω` converge locally uniformly,
coordinatewise, the limit is `C²` with `D f = 0` on `Ω`.  The limit is harmonic, hence `C²`; each
partial derivative at each point is the limit of those of the `fₖ`
(`tendsto_fderiv_of_tendstoLocallyUniformlyOn`), so
`D f = lim D fₖ = 0`. -/
theorem smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n) {ι : Type*}
    {l : Filter ι} [l.NeBot] {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hF : ∀ᶠ k in l, CliffordContDiffOn 2 (F k) Ω ∧
      Set.EqOn (smoothDirac (F k)) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn (fun k => cliffordCoordinatesL2 (F k))
      (cliffordCoordinatesL2 f) l (euclideanSpaceEquiv n ⁻¹' Ω)) :
    CliffordContDiffOn 2 f Ω ∧ Set.EqOn (smoothDirac f) 0 Ω := by
  set e := euclideanSpaceEquiv n
  have hΩ' : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  have hH := harmonicOnNhd_of_tendstoLocallyUniformlyOn_smoothDirac hn hΩ hF hlim
  have hHk : ∀ᶠ k in l, HarmonicOnNhd (cliffordCoordinatesL2 (F k)) (e ⁻¹' Ω) :=
    hF.mono fun _ hk => hk.1.harmonicOnNhd hΩ hk.2
  have hcoord : ∀ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      cliffordCoordinates g = cliffordCoordinatesL2 g ∘ e.symm := fun g => by
    funext x; simp [cliffordCoordinatesL2, e]
  have hmaps : Set.MapsTo e.symm Ω (e ⁻¹' Ω) := fun x hx => by simpa using hx
  have hreg : CliffordContDiffOn 2 f Ω := by
    change ContDiffOn ℝ 2 (cliffordCoordinates f) Ω
    rw [hcoord]
    exact hH.contDiffOn.comp e.symm.contDiff.contDiffOn hmaps
  refine ⟨hreg, fun x hx => ?_⟩
  have hy : e.symm x ∈ e ⁻¹' Ω := hmaps hx
  -- partial derivatives converge
  have hpart : ∀ w, Tendsto (fun k => fderiv ℝ (cliffordCoordinatesL2 (F k)) (e.symm x) w) l
      (𝓝 (fderiv ℝ (cliffordCoordinatesL2 f) (e.symm x) w)) := by
    intro w
    refine tendsto_pi_nhds.2 fun s => ?_
    have hs := tendsto_fderiv_of_tendstoLocallyUniformlyOn hn hΩ'
      (hHk.mono fun _ hk =>
        hk.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
        s).uniformContinuous.comp_tendstoLocallyUniformlyOn hlim) hy w
    rw [fderiv_apply_apply_of_differentiableAt ((hH _ hy).1.differentiableAt (by norm_num))]
    refine hs.congr' ?_
    filter_upwards [hHk] with k hk
    exact (fderiv_apply_apply_of_differentiableAt
      ((hk _ hy).1.differentiableAt (by norm_num)) w s).symm
  have hdiff : ∀ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      HarmonicOnNhd (cliffordCoordinatesL2 g) (e ⁻¹' Ω) →
        DifferentiableAt ℝ (cliffordCoordinates g) x := fun g hg => by
    rw [hcoord]
    have h1 := ((hg _ hy).1.differentiableAt (by norm_num))
    exact h1.comp x e.symm.differentiableAt
  have hlimD : Tendsto (fun k => euclideanCliffordCoordinateEquiv n (smoothDirac (F k) x)) l
      (𝓝 (euclideanCliffordCoordinateEquiv n (smoothDirac f x))) := by
    rw [euclideanCliffordCoordinateEquiv_smoothDirac (hdiff f hH)]
    refine (tendsto_finsetSum _ fun i _ =>
      ((cliffordCoordinateMulι i).continuous.tendsto _).comp (hpart _)).congr' ?_
    filter_upwards [hHk] with k hk
    exact (euclideanCliffordCoordinateEquiv_smoothDirac (hdiff (F k) hk)).symm
  have h0 : Tendsto (fun k => euclideanCliffordCoordinateEquiv n (smoothDirac (F k) x)) l (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hF] with k hk
      rw [hk.2 hx, Pi.zero_apply, map_zero])
  have := tendsto_nhds_unique hlimD h0
  rw [Pi.zero_apply]
  exact (euclideanCliffordCoordinateEquiv n).injective (by rw [this, map_zero])

/-! ## Convergence under the inversion -/

/-- Locally uniform convergence survives a bilinear map against a fixed continuous factor. -/
theorem TendstoLocallyUniformlyOn.bilinear_left {α X Y Z ι : Type*} [TopologicalSpace α]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : X →L[ℝ] Y →L[ℝ] Z) {K : α → X} {s : Set α}
    (hK : ContinuousOn K s) {l : Filter ι} {G : ι → α → Y} {g : α → Y}
    (h : TendstoLocallyUniformlyOn G g l s) :
    TendstoLocallyUniformlyOn (fun k y => B (K y) (G k y)) (fun y => B (K y) (g y)) l s := by
  rw [Metric.tendstoLocallyUniformlyOn_iff] at h ⊢
  intro ε hε x hx
  set C : ℝ := ‖B‖ * (‖K x‖ + 1) + 1
  have hC : 0 < C := by positivity
  obtain ⟨t, ht, hev⟩ := h (ε / C) (div_pos hε hC) x hx
  have hKt : ∀ᶠ y in 𝓝[s] x, ‖K y‖ < ‖K x‖ + 1 :=
    (hK x hx).norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨t ∩ {y | ‖K y‖ < ‖K x‖ + 1}, inter_mem ht hKt, ?_⟩
  filter_upwards [hev] with k hk y hy
  have hd := hk y hy.1
  have hKy : ‖K y‖ < ‖K x‖ + 1 := hy.2
  rw [dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at hd
  calc ‖B (K y) (g y - G k y)‖ ≤ ‖B‖ * ‖K y‖ * ‖g y - G k y‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (‖K x‖ + 1) * (ε / C) := by gcongr
    _ < C * (ε / C) := by
        have : 0 < ε / C := div_pos hε hC
        nlinarith [norm_nonneg B, norm_nonneg (K x)]
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- **Locally uniform convergence passes through the inversion** [DSS92, II.0.2.5, Corollary,
p. 156]: if `F_k → f` locally uniformly on `Ω`, in coordinates, then
`I* F_k = E · F_k(x/|x|²) → I* f` locally uniformly on `{y ≠ 0 : y/|y|² ∈ Ω}`.  The source states it
for its inversion `(0.23)`, which differs from `I*` by a sign and `x ↦ −x`, with `Ω = B(R)` and
`Ω = ℝⁿ ∖ B̄(1/R)`. -/
theorem tendstoLocallyUniformlyOn_smoothInversion {ι : Type*} {l : Filter ι}
    {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hlim : TendstoLocallyUniformlyOn (fun k => cliffordCoordinates (F k)) (cliffordCoordinates f)
      l Ω) :
    TendstoLocallyUniformlyOn (fun k => cliffordCoordinates (smoothInversion (F k)))
      (cliffordCoordinates (smoothInversion f)) l {y | y ≠ 0 ∧ inversionMap y ∈ Ω} := by
  set U : Set (EuclideanPoint n) := {y | y ≠ 0 ∧ inversionMap y ∈ Ω}
  set B := LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := n))
  have hcoord : ∀ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      cliffordCoordinates (smoothInversion g) = fun y =>
        B (cliffordCoordinates (cauchyKernel n) y) (cliffordCoordinates g (inversionMap y)) := by
    intro g
    funext y
    simp only [B, LinearMap.coe_toContinuousLinearMap', cliffordCoordinates_apply,
      cliffordCoordinateMul_apply]
    rfl
  have hinv : ContinuousOn inversionMap U := fun y hy =>
    (differentiableAt_inversionMap hy.1).continuousAt.continuousWithinAt
  have h1 := hlim.comp inversionMap (fun y hy => hy.2) hinv
  have hK : ContinuousOn (cliffordCoordinates (cauchyKernel n)) U := fun y hy =>
    (cliffordSmoothAt_cauchyKernel hy.1).continuousAt.continuousWithinAt
  simp only [hcoord]
  exact TendstoLocallyUniformlyOn.bilinear_left B hK h1

/-- **Locally uniform convergence passes through the Kelvin transform**: if `u_k → u` locally
uniformly on `Ω`, in coordinates, then `K[u_k] = |x|^{2−n} u_k(x/|x|²) → K[u]` locally uniformly on
`{y ≠ 0 : y/|y|² ∈ Ω}`. -/
theorem tendstoLocallyUniformlyOn_kelvinTransform {ι : Type*} {l : Filter ι}
    {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hlim : TendstoLocallyUniformlyOn (fun k => cliffordCoordinates (F k)) (cliffordCoordinates f)
      l Ω) :
    TendstoLocallyUniformlyOn (fun k => cliffordCoordinates (kelvinTransform (F k)))
      (cliffordCoordinates (kelvinTransform f)) l {y | y ≠ 0 ∧ inversionMap y ∈ Ω} := by
  set U : Set (EuclideanPoint n) := {y | y ≠ 0 ∧ inversionMap y ∈ Ω}
  set B : ℝ →L[ℝ] EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    ContinuousLinearMap.lsmul ℝ ℝ
  have hcoord : ∀ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      cliffordCoordinates (kelvinTransform g) = fun y =>
        B (euclideanNormSq y ^ ((2 - (n : ℝ)) / 2)) (cliffordCoordinates g (inversionMap y)) := by
    intro g
    funext y
    simp [B, kelvinTransform, cliffordCoordinates_apply]
  have hinv : ContinuousOn inversionMap U := fun y hy =>
    (differentiableAt_inversionMap hy.1).continuousAt.continuousWithinAt
  have h1 := hlim.comp inversionMap (fun y hy => hy.2) hinv
  have hK : ContinuousOn (fun y : EuclideanPoint n => euclideanNormSq y ^ ((2 - (n : ℝ)) / 2)) U :=
    fun y hy => (contDiff_euclideanNormSq.continuous.continuousAt.rpow_const
      (Or.inl (euclideanNormSq_ne_zero hy.1))).continuousWithinAt
  simp only [hcoord]
  exact TendstoLocallyUniformlyOn.bilinear_left B hK h1

end CliffordAnalysis
