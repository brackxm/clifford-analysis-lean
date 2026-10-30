/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.FueterSceSlice
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import CliffordAnalysis.Analysis.ParametricSmooth

/-!
# Fueter–Sce for intrinsic holomorphic functions

[DDG23, Theorems 3.2–3.3]: for `f` holomorphic on an open `D ⊆ ℂ` with `f(z̄) = f(z)‾`, odd
`n = 2m + 1`, `Δᵐ F` is monogenic on `Ω_D = {x₀ + x : x₀ ± i|x| ∈ D}`, axis included, `F` the slice
function of `f` (`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic`); and Sommen's
generalization [Som00, Theorem 1], `Δ^{k+m} [F Pₖ]` monogenic there for `Pₖ` spherical monogenic
of degree `k` (`smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphicMul_polynomial`).

The coefficients of `F`, as functions of `(t, s) = (x₀, |x|²)`, are `a(t, s) = Re (f(t + w) + f(t − w))/2`
and `b(t, s) = Re (f(t + w) − f(t − w))/(2w)` with `w² = −s` (`holA`, `holB`): for `s > 0`, `w = i√s`,
they are `Re f(t + i√s)` and `Im f(t + i√s)/√s`; for `s < 0`, `w = √(−s)` is real. Across `s = 0` they
are smooth, being integrals over a circle `|z| = R` of kernels `z/(z² + s)` and `1/(z² + s)` smooth
in `(t, s)` (`holA_eq_integral`, `holB_eq_integral`, `contDiffOn_holA_holB`): this replaces
Whitney's theorem on smooth even functions for holomorphic data. The axial Cauchy–Riemann
equations hold for `s > 0` by those of `f` (`Axial/FueterSceSlice.lean`), for `s < 0` by the
chain rule, and on `s = 0` by continuity (`holA_holB_cauchyRiemann`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex ComplexConjugate Metric
open scoped ContDiff Real

namespace CliffordAnalysis

/-- A square root of `−s`: `i√s` for `s ≥ 0`, `√(−s)` for `s < 0`. -/
def holW (s : ℝ) : ℂ := if 0 ≤ s then (Real.sqrt s : ℂ) * I else (Real.sqrt (-s) : ℂ)

theorem holW_sq (s : ℝ) : holW s ^ 2 = -(s : ℂ) := by
  unfold holW
  split_ifs with h
  · rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt h]; ring
  · rw [← ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring

/-- The coefficient `a(t, s) = Re (f(t + w) + f(t − w))/2`, `w² = −s`. -/
def holA (f : ℂ → ℂ) (q : ℝ × ℝ) : ℝ := ((f (q.1 + holW q.2) + f (q.1 - holW q.2)) / 2).re

/-- The coefficient `b(t, s) = Re (f(t + w) − f(t − w))/(2w)`, `w² = −s`, and `Re f′(t)` at `s = 0`. -/
def holB (f : ℂ → ℂ) (q : ℝ × ℝ) : ℝ :=
  if q.2 = 0 then (deriv f q.1).re else ((f (q.1 + holW q.2) - f (q.1 - holW q.2)) / (2 * holW q.2)).re

/-! ## The real Cauchy–Riemann equations -/

/-- The real part `α(t, r) = Re f(t + ir)`. -/
def holRe (f : ℂ → ℂ) (p : ℝ × ℝ) : ℝ := (f (p.1 + p.2 * I)).re

/-- The imaginary part `β(t, r) = Im f(t + ir)`. -/
def holIm (f : ℂ → ℂ) (p : ℝ × ℝ) : ℝ := (f (p.1 + p.2 * I)).im

theorem differentiableAt_holRe {f : ℂ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℂ f (p.1 + p.2 * I)) :
    DifferentiableAt ℝ (holRe f) p := by
  have hL : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I) p := by fun_prop
  exact reCLM.differentiableAt.comp p ((hf.restrictScalars ℝ).comp p hL)

theorem differentiableAt_holIm {f : ℂ → ℂ} {p : ℝ × ℝ} (hf : DifferentiableAt ℂ f (p.1 + p.2 * I)) :
    DifferentiableAt ℝ (holIm f) p := by
  have hL : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.1 : ℂ) + q.2 * I) p := by fun_prop
  exact imCLM.differentiableAt.comp p ((hf.restrictScalars ℝ).comp p hL)

/-- **The Cauchy–Riemann equations**: `∂ₜα = ∂ᵣβ`, `∂ᵣα = −∂ₜβ` for `f` complex differentiable. -/
theorem holRe_holIm_cauchyRiemann {f : ℂ → ℂ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℂ f (p.1 + p.2 * I)) :
    axialTimeDeriv (holRe f) p = axialRadialDeriv (holIm f) p ∧
      axialRadialDeriv (holRe f) p = -axialTimeDeriv (holIm f) p := by
  set z : ℂ := p.1 + p.2 * I
  have hd := hf.hasDerivAt
  -- along `t`
  have ht : HasDerivAt (fun t : ℂ => f (t + p.2 * I)) (deriv f z) p.1 := by
    have := hd.comp (p.1 : ℂ) ((hasDerivAt_id (p.1 : ℂ)).add_const ((p.2 : ℂ) * I))
    exact this.congr_deriv (by ring)
  -- along `r`
  have hr : HasDerivAt (fun r : ℂ => f (p.1 + r * I)) (deriv f z * I) p.2 := by
    have := hd.comp (p.2 : ℂ) (((hasDerivAt_id (p.2 : ℂ)).mul_const I).const_add (p.1 : ℂ))
    exact this.congr_deriv (by ring)
  have hαt : axialTimeDeriv (holRe f) p = (deriv f z).re := by
    rw [axialTimeDeriv_eq_deriv (differentiableAt_holRe hf)]
    exact ht.real_of_complex.deriv
  have hαr : axialRadialDeriv (holRe f) p = -(deriv f z).im := by
    rw [axialRadialDeriv_eq_deriv (differentiableAt_holRe hf)]
    have := hr.real_of_complex.deriv
    simpa [holRe] using this
  have hβt : axialTimeDeriv (holIm f) p = (deriv f z).im := by
    rw [axialTimeDeriv_eq_deriv (differentiableAt_holIm hf)]
    have := (ht.const_mul (-I)).real_of_complex.deriv
    simpa [holIm] using this
  have hβr : axialRadialDeriv (holIm f) p = (deriv f z).re := by
    rw [axialRadialDeriv_eq_deriv (differentiableAt_holIm hf)]
    have := (hr.const_mul (-I)).real_of_complex.deriv
    simpa [holIm] using this
  rw [hαt, hαr, hβt, hβr]
  exact ⟨rfl, rfl⟩

/-! ## The two branches -/

theorem holW_of_pos {s : ℝ} (hs : 0 < s) : holW s = (Real.sqrt s : ℂ) * I := by
  simp [holW, hs.le]

theorem holW_of_neg {s : ℝ} (hs : s < 0) : holW s = (Real.sqrt (-s) : ℂ) := by
  simp [holW, not_le.2 hs]

/-- For `s > 0` and `f` intrinsic at `z = t + i√s`, `a = Re f(z)`. -/
theorem holA_eq_sliceA {f : ℂ → ℂ} {q : ℝ × ℝ} (hq : 0 < q.2)
    (hc : f (conj ((q.1 : ℂ) + Real.sqrt q.2 * I)) = conj (f (q.1 + Real.sqrt q.2 * I))) :
    holA f q = sliceA (holRe f) q := by
  have hz : (q.1 : ℂ) - Real.sqrt q.2 * I = conj ((q.1 : ℂ) + Real.sqrt q.2 * I) := by
    simp [map_add, map_mul, conj_ofReal, conj_I]; ring
  simp only [holA, holW_of_pos hq, hz, hc, sliceA, holRe]
  simp [Complex.div_ofNat_re]

/-- For `s > 0` and `f` intrinsic at `z = t + i√s`, `b = Im f(z)/√s`. -/
theorem holB_eq_sliceB {f : ℂ → ℂ} {q : ℝ × ℝ} (hq : 0 < q.2)
    (hc : f (conj ((q.1 : ℂ) + Real.sqrt q.2 * I)) = conj (f (q.1 + Real.sqrt q.2 * I))) :
    holB f q = sliceB (holIm f) q := by
  have hz : (q.1 : ℂ) - Real.sqrt q.2 * I = conj ((q.1 : ℂ) + Real.sqrt q.2 * I) := by
    simp [map_add, map_mul, conj_ofReal, conj_I]; ring
  have hr : (Real.sqrt q.2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne'
  simp only [holB, hq.ne', ite_false, holW_of_pos hq, hz, hc, sliceB, holIm]
  set w := f (q.1 + Real.sqrt q.2 * I)
  have : (w - conj w) / (2 * ((Real.sqrt q.2 : ℂ) * I)) = ((w.im / Real.sqrt q.2 : ℝ) : ℂ) := by
    rw [Complex.sub_conj]
    push_cast
    field_simp
  rw [this, ofReal_re]

/-- For `s < 0`, `a = (u(t + w) + u(t − w))/2` with `u = Re f` on the real line and `w = √(−s)`. -/
theorem holA_of_neg (f : ℂ → ℂ) {q : ℝ × ℝ} (hq : q.2 < 0) :
    holA f q = ((f ↑(q.1 + Real.sqrt (-q.2))).re + (f ↑(q.1 - Real.sqrt (-q.2))).re) / 2 := by
  simp [holA, holW_of_neg hq, Complex.div_ofNat_re]

/-- For `s < 0`, `b = (u(t + w) − u(t − w))/(2w)`. -/
theorem holB_of_neg (f : ℂ → ℂ) {q : ℝ × ℝ} (hq : q.2 < 0) :
    holB f q = ((f ↑(q.1 + Real.sqrt (-q.2))).re - (f ↑(q.1 - Real.sqrt (-q.2))).re) /
      (2 * Real.sqrt (-q.2)) := by
  simp only [holB, hq.ne, ite_false, holW_of_neg hq]
  rw [show (2 : ℂ) * (Real.sqrt (-q.2) : ℂ) = ((2 * Real.sqrt (-q.2) : ℝ) : ℂ) by push_cast; ring,
    Complex.div_ofReal_re]
  push_cast
  simp

/-- **The axial Cauchy–Riemann equations for `s < 0`**: with `u = Re f` on the real line, differentiable
at `t ± w`, `w = √(−s)`, `a` and `b` satisfy `∂ₜa = b + 2s ∂ₛb` and `∂ₜb = −2 ∂ₛa` at `(t, s)`. -/
theorem holA_holB_cauchyRiemann_of_neg {f : ℂ → ℂ} {q : ℝ × ℝ} (hq : q.2 < 0)
    (hf₁ : DifferentiableAt ℂ f ↑(q.1 + Real.sqrt (-q.2)))
    (hf₂ : DifferentiableAt ℂ f ↑(q.1 - Real.sqrt (-q.2))) :
    axialTimeDeriv (holA f) q = holB f q + 2 * q.2 * axialRadialDeriv (holB f) q ∧
      axialTimeDeriv (holB f) q = -(2 * axialRadialDeriv (holA f) q) := by
  set w := Real.sqrt (-q.2) with hwdef
  have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hws : w ^ 2 = -q.2 := Real.sq_sqrt (by linarith)
  obtain ⟨u, hudef⟩ : ∃ u : ℝ → ℝ, u = fun x : ℝ => (f (x : ℂ)).re := ⟨_, rfl⟩
  have hu₁ : HasDerivAt u (deriv f ↑(q.1 + w)).re (q.1 + w) := by
    rw [hudef]; exact hf₁.hasDerivAt.real_of_complex
  have hu₂ : HasDerivAt u (deriv f ↑(q.1 - w)).re (q.1 - w) := by
    rw [hudef]; exact hf₂.hasDerivAt.real_of_complex
  set d₁ := (deriv f ↑(q.1 + w)).re
  set d₂ := (deriv f ↑(q.1 - w)).re
  set A : ℝ × ℝ → ℝ := fun p => (u (p.1 + Real.sqrt (-p.2)) + u (p.1 - Real.sqrt (-p.2))) / 2
  set B : ℝ × ℝ → ℝ := fun p =>
    (u (p.1 + Real.sqrt (-p.2)) - u (p.1 - Real.sqrt (-p.2))) / (2 * Real.sqrt (-p.2))
  have hnhd : {p : ℝ × ℝ | p.2 < 0} ∈ 𝓝 q := (isOpen_lt continuous_snd continuous_const).mem_nhds hq
  have hA : holA f =ᶠ[𝓝 q] A := by
    filter_upwards [hnhd] with p hp; rw [holA_of_neg f hp]; simp [A, hudef]
  have hB : holB f =ᶠ[𝓝 q] B := by
    filter_upwards [hnhd] with p hp; rw [holB_of_neg f hp]; simp [B, hudef]
  -- `√(−s)` along `s`
  have hW : HasDerivAt (fun s : ℝ => Real.sqrt (-s)) (-(1 / (2 * w))) q.2 := by
    have h := (Real.hasDerivAt_sqrt (show -q.2 ≠ 0 by linarith)).comp q.2 (hasDerivAt_neg q.2)
    exact h.congr_deriv (by rw [hwdef]; ring)
  have hsd : DifferentiableAt ℝ (fun p : ℝ × ℝ => Real.sqrt (-p.2)) q :=
    hW.differentiableAt.comp q differentiableAt_snd
  have hAd : DifferentiableAt ℝ A q := by
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => u (p.1 + Real.sqrt (-p.2))) q :=
      hu₁.differentiableAt.comp q (differentiableAt_fst.add hsd)
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => u (p.1 - Real.sqrt (-p.2))) q :=
      hu₂.differentiableAt.comp q (differentiableAt_fst.sub hsd)
    convert (h1.add h2).mul_const ((1 : ℝ) / 2) using 1
    funext p; simp only [A, Pi.add_apply]; ring
  have hBd : DifferentiableAt ℝ B q := by
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ => u (p.1 + Real.sqrt (-p.2))) q :=
      hu₁.differentiableAt.comp q (differentiableAt_fst.add hsd)
    have h2 : DifferentiableAt ℝ (fun p : ℝ × ℝ => u (p.1 - Real.sqrt (-p.2))) q :=
      hu₂.differentiableAt.comp q (differentiableAt_fst.sub hsd)
    convert (h1.sub h2).mul ((hsd.const_mul (2 : ℝ)).inv (by positivity)) using 1
    funext p; simp [B, div_eq_mul_inv]
  -- the four partial derivatives
  have eAt : axialTimeDeriv A q = (d₁ + d₂) / 2 := by
    rw [axialTimeDeriv_eq_deriv hAd]
    have h1 := hu₁.comp q.1 ((hasDerivAt_id q.1).add_const w)
    have h2 := hu₂.comp q.1 ((hasDerivAt_id q.1).sub_const w)
    exact ((h1.add h2).div_const 2).deriv.trans (by simp)
  have eAs : axialRadialDeriv A q = (d₁ * -(1 / (2 * w)) - d₂ * -(1 / (2 * w))) / 2 := by
    rw [axialRadialDeriv_eq_deriv hAd]
    have h1 := hu₁.comp q.2 (hW.const_add q.1)
    have h2 := hu₂.comp q.2 (hW.const_sub q.1)
    exact ((h1.add h2).div_const 2).deriv.trans (by ring)
  have eBt : axialTimeDeriv B q = (d₁ - d₂) / (2 * w) := by
    rw [axialTimeDeriv_eq_deriv hBd]
    have h1 := hu₁.comp q.1 ((hasDerivAt_id q.1).add_const w)
    have h2 := hu₂.comp q.1 ((hasDerivAt_id q.1).sub_const w)
    exact ((h1.sub h2).div_const (2 * w)).deriv.trans (by simp)
  have eBs : axialRadialDeriv B q = ((d₁ * -(1 / (2 * w)) + d₂ * -(1 / (2 * w))) * (2 * w) -
      (u (q.1 + w) - u (q.1 - w)) * (2 * -(1 / (2 * w)))) / (2 * w) ^ 2 := by
    rw [axialRadialDeriv_eq_deriv hBd]
    have h1 := hu₁.comp q.2 (hW.const_add q.1)
    have h2 := hu₂.comp q.2 (hW.const_sub q.1)
    have h3 := hW.const_mul 2
    refine ((h1.sub h2).div h3 (by positivity)).deriv.trans ?_
    simp only [Pi.sub_apply, Function.comp_apply, ← hwdef]
    field_simp
    ring
  have eB : B q = (u (q.1 + w) - u (q.1 - w)) / (2 * w) := rfl
  have t1 : axialTimeDeriv (holA f) q = axialTimeDeriv A q := by
    simp only [axialTimeDeriv, hA.fderiv_eq]
  have t2 : axialRadialDeriv (holA f) q = axialRadialDeriv A q := by
    simp only [axialRadialDeriv, hA.fderiv_eq]
  have t3 : axialTimeDeriv (holB f) q = axialTimeDeriv B q := by
    simp only [axialTimeDeriv, hB.fderiv_eq]
  have t4 : axialRadialDeriv (holB f) q = axialRadialDeriv B q := by
    simp only [axialRadialDeriv, hB.fderiv_eq]
  rw [t1, t2, t3, t4, hB.eq_of_nhds]
  rw [eAt, eAs, eBt, eBs, eB, show q.2 = -w ^ 2 by linarith]
  constructor <;> field_simp <;> ring

/-! ## Three Cauchy formulas on a circle -/

section Circle

variable {g : ℂ → ℂ} {R : ℝ}

theorem circleIntegrable_inv_sub_smul (hR : 0 < R) (hg : ContinuousOn g (closedBall 0 R)) {c : ℂ}
    (hc : ‖c‖ < R) : CircleIntegrable (fun z => (z - c)⁻¹ • g z) 0 R := by
  refine ContinuousOn.circleIntegrable hR.le ?_
  refine ContinuousOn.smul (f := fun z : ℂ => (z - c)⁻¹) ?_ (hg.mono sphere_subset_closedBall)
  refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h => ?_
  simp only [Pi.sub_apply, id, sub_eq_zero] at h
  rw [mem_sphere_zero_iff_norm, h] at hz
  linarith

/-- `(2πi)⁻¹ ∮ (z − c)⁻¹ g(z) dz = g(c)` for `g` holomorphic on the closed disc. -/
theorem cauchy_circle (hg : DifferentiableOn ℂ g (closedBall 0 R)) {c : ℂ} (hc : ‖c‖ < R) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), (z - c)⁻¹ • g z = g c :=
  DiffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul
    ((hg.mono (closure_ball_subset_closedBall)).diffContOnCl)
    (by rwa [mem_ball_zero_iff])

/-- **The even kernel**: `(2πi)⁻¹ ∮ z/(z² − c²) g(z) dz = (g(c) + g(−c))/2`, `|c| < R`. -/
theorem cauchy_circle_even (hR : 0 < R) (hg : DifferentiableOn ℂ g (closedBall 0 R)) {c : ℂ}
    (hc : ‖c‖ < R) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), (z / (z ^ 2 - c ^ 2)) • g z = (g c + g (-c)) / 2 := by
  have hc' : ‖-c‖ < R := by rwa [norm_neg]
  have hk : EqOn (fun z => (z / (z ^ 2 - c ^ 2)) • g z)
      (fun z => (1 / 2 : ℂ) • ((z - c)⁻¹ • g z) + (1 / 2 : ℂ) • ((z - -c)⁻¹ • g z)) (sphere 0 R) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 : z - c ≠ 0 := fun h => by rw [sub_eq_zero] at h; rw [h] at hz; linarith
    have h2 : z - -c ≠ 0 := fun h => by rw [sub_eq_zero] at h; rw [h] at hz; linarith
    have h3 : z ^ 2 - c ^ 2 ≠ 0 := by
      rw [show z ^ 2 - c ^ 2 = (z - c) * (z - -c) by ring]; exact mul_ne_zero h1 h2
    simp only [smul_eq_mul]
    field_simp
    ring
  have i1 : CircleIntegrable (fun z => (1 / 2 : ℂ) • ((z - c)⁻¹ • g z)) 0 R :=
    (circleIntegrable_inv_sub_smul hR hg.continuousOn hc).const_smul
  have i2 : CircleIntegrable (fun z => (1 / 2 : ℂ) • ((z - -c)⁻¹ • g z)) 0 R :=
    (circleIntegrable_inv_sub_smul hR hg.continuousOn hc').const_smul
  rw [circleIntegral.integral_congr hR.le hk, circleIntegral.integral_add i1 i2,
    circleIntegral.integral_smul, circleIntegral.integral_smul, smul_add, smul_comm _ (1 / 2 : ℂ),
    smul_comm _ (1 / 2 : ℂ), cauchy_circle hg hc, cauchy_circle hg hc']
  simp only [smul_eq_mul]; ring

/-- **The odd kernel**: `(2πi)⁻¹ ∮ g(z)/(z² − c²) dz = (g(c) − g(−c))/(2c)`, `0 < |c| < R`. -/
theorem cauchy_circle_odd (hR : 0 < R) (hg : DifferentiableOn ℂ g (closedBall 0 R)) {c : ℂ}
    (hc0 : c ≠ 0) (hc : ‖c‖ < R) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), (1 / (z ^ 2 - c ^ 2)) • g z = (g c - g (-c)) / (2 * c) := by
  have hc' : ‖-c‖ < R := by rwa [norm_neg]
  have hk : EqOn (fun z => (1 / (z ^ 2 - c ^ 2)) • g z)
      (fun z => (1 / (2 * c)) • ((z - c)⁻¹ • g z) - (1 / (2 * c)) • ((z - -c)⁻¹ • g z))
      (sphere 0 R) := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    have h1 : z - c ≠ 0 := fun h => by rw [sub_eq_zero] at h; rw [h] at hz; linarith
    have h2 : z - -c ≠ 0 := fun h => by rw [sub_eq_zero] at h; rw [h] at hz; linarith
    have h3 : z ^ 2 - c ^ 2 ≠ 0 := by
      rw [show z ^ 2 - c ^ 2 = (z - c) * (z - -c) by ring]; exact mul_ne_zero h1 h2
    simp only [smul_eq_mul]
    field_simp
    ring
  have i1 : CircleIntegrable (fun z => (1 / (2 * c)) • ((z - c)⁻¹ • g z)) 0 R :=
    (circleIntegrable_inv_sub_smul hR hg.continuousOn hc).const_smul
  have i2 : CircleIntegrable (fun z => (1 / (2 * c)) • ((z - -c)⁻¹ • g z)) 0 R :=
    (circleIntegrable_inv_sub_smul hR hg.continuousOn hc').const_smul
  rw [circleIntegral.integral_congr hR.le hk, circleIntegral.integral_sub i1 i2,
    circleIntegral.integral_smul, circleIntegral.integral_smul, smul_sub, smul_comm _ (1 / (2 * c)),
    smul_comm _ (1 / (2 * c)), cauchy_circle hg hc, cauchy_circle hg hc']
  simp only [smul_eq_mul]; field_simp

/-- **The odd kernel at `c = 0`**: `(2πi)⁻¹ ∮ g(z)/z² dz = g′(0)`. -/
theorem cauchy_circle_odd_zero (hR : 0 < R) (hg : DifferentiableOn ℂ g (closedBall 0 R)) :
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), (1 / z ^ 2) • g z = deriv g 0 := by
  have h := hg.deriv_eq_smul_circleIntegral hR
  simp only [sub_zero] at h
  rw [h, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero]), one_smul]

end Circle

/-! ## Smoothness across the axis -/

/-- Smoothness of `x ↦ ∫₀^{2π} K(x, θ) dθ` for `K` smooth on an open set containing `U × [0, 2π]`. -/
theorem contDiffOn_intervalIntegral_two_pi {K : (ℝ × ℝ) × ℝ → ℝ} {W : Set ((ℝ × ℝ) × ℝ)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ θ ∈ Icc (0 : ℝ) (2 * π), (x, θ) ∈ W) :
    ContDiffOn ℝ ∞ (fun x => ∫ θ in (0 : ℝ)..2 * π, K (x, θ)) U := by
  have : CompactSpace (Icc (0 : ℝ) (2 * π)) := isCompact_iff_compactSpace.1 isCompact_Icc
  set μ : MeasureTheory.Measure (Icc (0 : ℝ) (2 * π)) :=
    MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume
  have hme := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 2 * π))
  have : MeasureTheory.IsFiniteMeasure μ := ⟨by
    rw [hme.comap_apply, image_univ, Subtype.range_coe]
    exact measure_Icc_lt_top⟩
  have h := contDiffOn_integral_of_contDiffOn (μ := μ) hW hK (j := Subtype.val)
    continuous_subtype_val (c := fun _ => 1) continuous_const hU fun x hx a => hUW x hx a a.2
  refine h.congr fun x _ => ?_
  simp only [one_mul]
  rw [intervalIntegral.integral_of_le (by positivity), ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_subtype_comap measurableSet_Icc]

theorem norm_holW (s : ℝ) : ‖holW s‖ = Real.sqrt |s| := by
  unfold holW
  split_ifs with h
  · rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg h]
  · rw [norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), abs_of_neg (not_le.1 h)]

theorem norm_holW_lt {s R : ℝ} (hR : 0 < R) (hs : |s| < R ^ 2) : ‖holW s‖ < R := by
  rw [norm_holW, Real.sqrt_lt' hR]; exact hs

/-- The kernel of `a` on the circle `|z| = R`. -/
def holKernelA (f : ℂ → ℂ) (R : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  ((2 * π * I : ℂ)⁻¹ * (circleMap 0 R p.2 * I) * (circleMap 0 R p.2 / (circleMap 0 R p.2 ^ 2 + p.1.2)) *
    ((f (p.1.1 + circleMap 0 R p.2) + f (p.1.1 - circleMap 0 R p.2)) / 2)).re

/-- **The integral representation of `a`**: `a(t, s) = Re (2πi)⁻¹ ∮ z/(z² + s) (f(t + z) + f(t − z))/2 dz`
for `|s| < R²` and `f` holomorphic on the closed disc of radius `R` about `t`. -/
theorem holA_eq_integral {f : ℂ → ℂ} {D : Set ℂ} (hf : DifferentiableOn ℂ f D) {t s R : ℝ}
    (hR : 0 < R) (hs : |s| < R ^ 2) (hball : closedBall (t : ℂ) R ⊆ D) :
    holA f (t, s) = ∫ θ in (0 : ℝ)..2 * π, holKernelA f R ((t, s), θ) := by
  set g : ℂ → ℂ := fun z => (f (t + z) + f (t - z)) / 2
  have hg : DifferentiableOn ℂ g (closedBall 0 R) := by
    intro z hz
    have hz' : ‖z‖ ≤ R := by simpa using hz
    have h1 : (t : ℂ) + z ∈ D := hball (by simpa [dist_eq_norm] using hz')
    have h2 : (t : ℂ) - z ∈ D := hball (by simpa [dist_eq_norm, norm_neg] using hz')
    have d1 : DifferentiableWithinAt ℂ (fun z => f (t + z)) (closedBall 0 R) z :=
      ((hf _ h1).comp z (differentiableWithinAt_id.const_add _) (fun w hw => hball (by
        simpa [dist_eq_norm] using (show ‖w‖ ≤ R by simpa using hw))))
    have d2 : DifferentiableWithinAt ℂ (fun z => f (t - z)) (closedBall 0 R) z :=
      ((hf _ h2).comp z (differentiableWithinAt_id.const_sub _) (fun w hw => hball (by
        simpa [dist_eq_norm, norm_neg] using (show ‖w‖ ≤ R by simpa using hw))))
    exact (d1.add d2).div_const 2
  have hc := norm_holW_lt hR hs
  have hrep := cauchy_circle_even hR hg hc
  have hsq : ∀ z : ℂ, z ^ 2 - holW s ^ 2 = z ^ 2 + s := fun z => by rw [holW_sq]; ring
  simp only [hsq] at hrep
  have hgc : (g (holW s) + g (-holW s)) / 2 = (f (t + holW s) + f (t - holW s)) / 2 := by
    simp only [g, sub_neg_eq_add]; ring_nf
  rw [hgc] at hrep
  -- the integrand is continuous in `θ`
  have hcont : Continuous fun θ : ℝ => (2 * π * I : ℂ)⁻¹ • (deriv (circleMap 0 R) θ •
      ((circleMap 0 R θ / (circleMap 0 R θ ^ 2 + s)) • g (circleMap 0 R θ))) := by
    have hcm := continuous_circleMap (0 : ℂ) R
    have hne : ∀ θ : ℝ, circleMap 0 R θ ^ 2 + s ≠ 0 := fun θ h => by
      have h1 : ‖circleMap 0 R θ ^ 2‖ = R ^ 2 := by
        rw [norm_pow, norm_circleMap_zero, abs_of_pos hR]
      rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_real, Real.norm_eq_abs] at h1
      linarith
    have hgc : Continuous fun θ => g (circleMap 0 R θ) :=
      hg.continuousOn.comp_continuous hcm fun θ => by
        simp [abs_of_pos hR]
    simp only [deriv_circleMap, smul_eq_mul]
    exact continuous_const.mul ((hcm.mul continuous_const).mul
      ((hcm.div ((hcm.pow 2).add continuous_const) hne).mul hgc))
  have hint : IntervalIntegrable (fun θ : ℝ => (2 * π * I : ℂ)⁻¹ • (deriv (circleMap 0 R) θ •
      ((circleMap 0 R θ / (circleMap 0 R θ ^ 2 + s)) • g (circleMap 0 R θ)))) MeasureTheory.volume
      0 (2 * π) := hcont.intervalIntegrable _ _
  simp only [holA]
  rw [← hrep, circleIntegral, ← intervalIntegral.integral_smul, ← reCLM_apply,
    ← reCLM.intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [holKernelA, reCLM_apply, deriv_circleMap, smul_eq_mul, g]
  congr 1
  ring

/-- The real part of `(2πi)⁻¹ ∮ F` as a `θ`-integral. -/
theorem re_circleIntegral_eq {F : ℂ → ℂ} {R : ℝ} (hF : Continuous fun θ : ℝ => F (circleMap 0 R θ)) :
    ((2 * π * I : ℂ)⁻¹ • ∮ z in C(0, R), F z).re =
      ∫ θ in (0 : ℝ)..2 * π, ((2 * π * I : ℂ)⁻¹ * (circleMap 0 R θ * I) * F (circleMap 0 R θ)).re := by
  have hcont : Continuous fun θ : ℝ =>
      (2 * π * I : ℂ)⁻¹ • (deriv (circleMap 0 R) θ • F (circleMap 0 R θ)) := by
    simp only [deriv_circleMap, smul_eq_mul]
    exact continuous_const.mul (((continuous_circleMap 0 R).mul continuous_const).mul hF)
  rw [circleIntegral, ← intervalIntegral.integral_smul, ← reCLM_apply,
    ← reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp only [reCLM_apply, deriv_circleMap, smul_eq_mul]
  congr 1
  ring

/-- The kernel of `b` on the circle `|z| = R`. -/
def holKernelB (f : ℂ → ℂ) (R : ℝ) (p : (ℝ × ℝ) × ℝ) : ℝ :=
  ((2 * π * I : ℂ)⁻¹ * (circleMap 0 R p.2 * I) * (1 / (circleMap 0 R p.2 ^ 2 + p.1.2)) *
    ((f (p.1.1 + circleMap 0 R p.2) - f (p.1.1 - circleMap 0 R p.2)) / 2)).re

/-- **The integral representation of `b`**: `b(t, s) = Re (2πi)⁻¹ ∮ 1/(z² + s) (f(t + z) − f(t − z))/2 dz`
for `|s| < R²` and `f` holomorphic on the closed disc of radius `R` about `t`. -/
theorem holB_eq_integral {f : ℂ → ℂ} {D : Set ℂ} (hf : DifferentiableOn ℂ f D) {t s R : ℝ}
    (hR : 0 < R) (hs : |s| < R ^ 2) (hball : closedBall (t : ℂ) R ⊆ D) :
    holB f (t, s) = ∫ θ in (0 : ℝ)..2 * π, holKernelB f R ((t, s), θ) := by
  set g : ℂ → ℂ := fun z => (f (t + z) - f (t - z)) / 2
  have hin : ∀ z ∈ closedBall (0 : ℂ) R, (t : ℂ) + z ∈ D ∧ (t : ℂ) - z ∈ D := fun z hz => by
    have hz' : ‖z‖ ≤ R := by simpa using hz
    exact ⟨hball (by simpa [dist_eq_norm] using hz'), hball (by simpa [dist_eq_norm, norm_neg] using hz')⟩
  have hg : DifferentiableOn ℂ g (closedBall 0 R) := by
    intro z hz
    have d1 : DifferentiableWithinAt ℂ (fun z => f (t + z)) (closedBall 0 R) z :=
      (hf _ (hin z hz).1).comp z (differentiableWithinAt_id.const_add _) fun w hw => (hin w hw).1
    have d2 : DifferentiableWithinAt ℂ (fun z => f (t - z)) (closedBall 0 R) z :=
      (hf _ (hin z hz).2).comp z (differentiableWithinAt_id.const_sub _) fun w hw => (hin w hw).2
    exact (d1.sub d2).div_const 2
  have hne : ∀ θ : ℝ, circleMap 0 R θ ^ 2 + s ≠ 0 := fun θ h => by
    have h1 : ‖circleMap 0 R θ ^ 2‖ = R ^ 2 := by rw [norm_pow, norm_circleMap_zero, abs_of_pos hR]
    rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_real, Real.norm_eq_abs] at h1
    linarith
  have hgc : Continuous fun θ => g (circleMap 0 R θ) :=
    hg.continuousOn.comp_continuous (continuous_circleMap 0 R) fun θ => by simp [abs_of_pos hR]
  have hF : Continuous fun θ : ℝ =>
      (fun z => (1 / (z ^ 2 + s)) * g z) (circleMap 0 R θ) :=
    (continuous_const.div (((continuous_circleMap 0 R).pow 2).add continuous_const) hne).mul hgc
  have hre := re_circleIntegral_eq (F := fun z => (1 / (z ^ 2 + s)) * g z) (R := R) hF
  have hker : ∀ θ, ((2 * π * I : ℂ)⁻¹ * (circleMap 0 R θ * I) *
      ((fun z => (1 / (z ^ 2 + s)) * g z) (circleMap 0 R θ))).re = holKernelB f R ((t, s), θ) :=
    fun θ => by simp only [holKernelB, g]; congr 1; ring
  simp only [hker] at hre
  rw [← hre]
  rcases eq_or_ne s 0 with rfl | hs0
  · have h0 := cauchy_circle_odd_zero hR hg
    simp only [ofReal_zero, add_zero, smul_eq_mul] at h0 ⊢
    rw [h0]
    have hd := (hf.differentiableAt (mem_of_superset (closedBall_mem_nhds _ hR) hball)).hasDerivAt
    have h1 : HasDerivAt (fun z => f (t + z)) (deriv f t) 0 :=
      HasDerivAt.comp_const_add (t : ℂ) 0 (by simpa using hd)
    have h2 : HasDerivAt (fun z => f (t - z)) (-deriv f t) 0 :=
      HasDerivAt.comp_const_sub (t : ℂ) 0 (by simpa using hd)
    have hg0 : deriv g 0 = deriv f t := ((h1.sub h2).div_const 2).deriv.trans (by ring)
    rw [hg0]
    simp [holB]
  · have hc0 : holW s ≠ 0 := by
      intro h; have := norm_holW s; rw [h, norm_zero] at this
      exact hs0 (abs_eq_zero.1 (Real.sqrt_eq_zero (abs_nonneg _) |>.1 this.symm))
    have hrep := cauchy_circle_odd hR hg hc0 (norm_holW_lt hR hs)
    have hsq : ∀ z : ℂ, z ^ 2 - holW s ^ 2 = z ^ 2 + s := fun z => by rw [holW_sq]; ring
    simp only [hsq, smul_eq_mul] at hrep ⊢
    rw [hrep]
    simp only [holB, hs0, ite_false, g, sub_neg_eq_add]
    congr 1
    field_simp
    ring_nf

/-! ## Smoothness of the coefficients -/

theorem circleMap_sq_add_ne {R s : ℝ} (hR : 0 < R) (hs : |s| < R ^ 2) (θ : ℝ) :
    circleMap 0 R θ ^ 2 + s ≠ 0 := fun h => by
  have h1 : ‖circleMap 0 R θ ^ 2‖ = R ^ 2 := by rw [norm_pow, norm_circleMap_zero, abs_of_pos hR]
  rw [eq_neg_of_add_eq_zero_left h, norm_neg, norm_real, Real.norm_eq_abs] at h1
  linarith

theorem contDiffAt_comp_of_mem {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : E → ℂ} {x : E}
    (hL : ContDiffAt ℝ ∞ L x) (hx : L x ∈ D) : ContDiffAt ℝ ∞ (fun y => f (L y)) x :=
  ((hf.contDiffOn hD).restrict_scalars ℝ |>.contDiffAt (hD.mem_nhds hx)).comp x hL

theorem contDiffAt_holKernelA {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (R : ℝ) {p : (ℝ × ℝ) × ℝ} (h₁ : (p.1.1 : ℂ) + circleMap 0 R p.2 ∈ D)
    (h₂ : (p.1.1 : ℂ) - circleMap 0 R p.2 ∈ D) (h₃ : circleMap 0 R p.2 ^ 2 + p.1.2 ≠ 0) :
    ContDiffAt ℝ ∞ (holKernelA f R) p := by
  have hc : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => circleMap 0 R p.2) p :=
    ((contDiff_circleMap 0 R).comp contDiff_snd).contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ((p.1.1 : ℝ) : ℂ)) p :=
    (ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ((p.1.2 : ℝ) : ℂ)) p :=
    (ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
  have hF := (contDiffAt_comp_of_mem hD hf (ht.add hc) h₁).add
    (contDiffAt_comp_of_mem hD hf (ht.sub hc) h₂)
  have hk := ((contDiffAt_const (c := (2 * π * I : ℂ)⁻¹)).mul (hc.mul (contDiffAt_const (c := I)))).mul
    (hc.mul (((hc.pow 2).add hs).inv h₃)) |>.mul (hF.mul (contDiffAt_const (c := (2 : ℂ)⁻¹)))
  have h := reCLM.contDiff.contDiffAt.comp p hk
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [holKernelA, div_eq_mul_inv, Function.comp_apply, reCLM_apply, Pi.inv_apply]

theorem contDiffAt_holKernelB {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (R : ℝ) {p : (ℝ × ℝ) × ℝ} (h₁ : (p.1.1 : ℂ) + circleMap 0 R p.2 ∈ D)
    (h₂ : (p.1.1 : ℂ) - circleMap 0 R p.2 ∈ D) (h₃ : circleMap 0 R p.2 ^ 2 + p.1.2 ≠ 0) :
    ContDiffAt ℝ ∞ (holKernelB f R) p := by
  have hc : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => circleMap 0 R p.2) p :=
    ((contDiff_circleMap 0 R).comp contDiff_snd).contDiffAt
  have ht : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ((p.1.1 : ℝ) : ℂ)) p :=
    (ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  have hs : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ((p.1.2 : ℝ) : ℂ)) p :=
    (ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
  have hF := (contDiffAt_comp_of_mem hD hf (ht.add hc) h₁).sub
    (contDiffAt_comp_of_mem hD hf (ht.sub hc) h₂)
  have hk := ((contDiffAt_const (c := (2 * π * I : ℂ)⁻¹)).mul (hc.mul (contDiffAt_const (c := I)))).mul
    (((hc.pow 2).add hs).inv h₃) |>.mul (hF.mul (contDiffAt_const (c := (2 : ℂ)⁻¹)))
  have h := reCLM.contDiff.contDiffAt.comp p hk
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp only [holKernelB, div_eq_mul_inv, Function.comp_apply, reCLM_apply, Pi.inv_apply, one_mul]

/-- **Smoothness across the axis**: `a` and `b` are smooth at `(t, s)` for `|t − t₀| < δ`, `|s| < R²`,
when `f` is holomorphic on an open set containing the closed disc of radius `R + δ` about `t₀`: they
are integrals over the circle `|z| = R` of smooth kernels (`holA_eq_integral`, `holB_eq_integral`). -/
theorem contDiffOn_holA_holB_near {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    {t₀ R δ : ℝ} (hR : 0 < R) (hball : closedBall (t₀ : ℂ) (R + δ) ⊆ D) :
    ContDiffOn ℝ ∞ (holA f) {q | |q.1 - t₀| < δ ∧ |q.2| < R ^ 2} ∧
      ContDiffOn ℝ ∞ (holB f) {q | |q.1 - t₀| < δ ∧ |q.2| < R ^ 2} := by
  set U : Set (ℝ × ℝ) := {q | |q.1 - t₀| < δ ∧ |q.2| < R ^ 2}
  have hU : IsOpen U :=
    (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hballU : ∀ q ∈ U, closedBall (q.1 : ℂ) R ⊆ D := fun q hq z hz => by
    refine hball ?_
    rw [mem_closedBall] at hz ⊢
    have : dist (q.1 : ℂ) t₀ = |q.1 - t₀| := by rw [dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    linarith [dist_triangle z (q.1 : ℂ) t₀, hq.1]
  set W : Set ((ℝ × ℝ) × ℝ) := {p | (p.1.1 : ℂ) + circleMap 0 R p.2 ∈ D ∧
    (p.1.1 : ℂ) - circleMap 0 R p.2 ∈ D ∧ circleMap 0 R p.2 ^ 2 + p.1.2 ≠ 0}
  have hc : Continuous fun p : (ℝ × ℝ) × ℝ => circleMap 0 R p.2 :=
    (continuous_circleMap 0 R).comp continuous_snd
  have ht : Continuous fun p : (ℝ × ℝ) × ℝ => ((p.1.1 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_fst.comp continuous_fst)
  have hs : Continuous fun p : (ℝ × ℝ) × ℝ => ((p.1.2 : ℝ) : ℂ) :=
    continuous_ofReal.comp (continuous_snd.comp continuous_fst)
  have hW : IsOpen W :=
    (hD.preimage (ht.add hc)).inter ((hD.preimage (ht.sub hc)).inter
      (isOpen_ne_fun ((hc.pow 2).add hs) continuous_const))
  have hUW : ∀ x ∈ U, ∀ θ ∈ Icc (0 : ℝ) (2 * π), (x, θ) ∈ W := fun x hx θ _ => by
    have hn : ‖circleMap 0 R θ‖ = R := by rw [norm_circleMap_zero, abs_of_pos hR]
    refine ⟨hballU x hx ?_, hballU x hx ?_, circleMap_sq_add_ne hR hx.2 θ⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn]
    · rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, hn]
  have hA := contDiffOn_intervalIntegral_two_pi hW
    (fun p hp => (contDiffAt_holKernelA hD hf R hp.1 hp.2.1 hp.2.2).contDiffWithinAt) hU hUW
  have hB := contDiffOn_intervalIntegral_two_pi hW
    (fun p hp => (contDiffAt_holKernelB hD hf R hp.1 hp.2.1 hp.2.2).contDiffWithinAt) hU hUW
  exact ⟨hA.congr fun q hq => holA_eq_integral hf hR hq.2 (hballU q hq),
    hB.congr fun q hq => holB_eq_integral hf hR hq.2 (hballU q hq)⟩

theorem contDiffAt_holW {s : ℝ} (hs : s ≠ 0) : ContDiffAt ℝ ∞ holW s := by
  rcases hs.lt_or_gt with hs | hs
  · have h : ContDiffAt ℝ ∞ (fun s : ℝ => ((Real.sqrt (-s) : ℝ) : ℂ)) s :=
      ofRealCLM.contDiff.contDiffAt.comp s ((Real.contDiffAt_sqrt (by linarith)).comp s contDiff_neg.contDiffAt)
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with x hx using holW_of_neg hx
  · have h : ContDiffAt ℝ ∞ (fun s : ℝ => ((Real.sqrt s : ℝ) : ℂ) * I) s :=
      (ofRealCLM.contDiff.contDiffAt.comp s (Real.contDiffAt_sqrt hs.ne')).mul contDiffAt_const
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with x hx using holW_of_pos hx

theorem holW_ne_zero {s : ℝ} (hs : s ≠ 0) : holW s ≠ 0 := fun h => by
  have := holW_sq s
  rw [h] at this
  simp at this
  exact hs this

/-- Off the axis, `a` and `b` are smooth where `f` is holomorphic at `t ± w`. -/
theorem contDiffAt_holA_holB_of_ne {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) {q : ℝ × ℝ} (hq : q.2 ≠ 0) (h₁ : (q.1 : ℂ) + holW q.2 ∈ D)
    (h₂ : (q.1 : ℂ) - holW q.2 ∈ D) : ContDiffAt ℝ ∞ (holA f) q ∧ ContDiffAt ℝ ∞ (holB f) q := by
  have ht : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ)) q :=
    (ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
  have hw : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => holW p.2) q := (contDiffAt_holW hq).comp q contDiffAt_snd
  have hF₁ := contDiffAt_comp_of_mem hD hf (ht.add hw) h₁
  have hF₂ := contDiffAt_comp_of_mem hD hf (ht.sub hw) h₂
  constructor
  · have h := reCLM.contDiff.contDiffAt.comp q ((hF₁.add hF₂).mul (contDiffAt_const (c := (2 : ℂ)⁻¹)))
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    simp only [holA, div_eq_mul_inv, Function.comp_apply, reCLM_apply]
  · have h := reCLM.contDiff.contDiffAt.comp q ((hF₁.sub hF₂).mul
      ((contDiffAt_const (c := (2 : ℂ))).mul hw |>.inv (mul_ne_zero two_ne_zero (holW_ne_zero hq))))
    refine h.congr_of_eventuallyEq ?_
    have hnhd : {p : ℝ × ℝ | p.2 ≠ 0} ∈ 𝓝 q := (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq
    filter_upwards [hnhd] with x hx
    simp only [holB, hx, ite_false, div_eq_mul_inv, Function.comp_apply, reCLM_apply, Pi.inv_apply]

/-- The open set `{(t, s) : t ± w ∈ D}`, `w² = −s`. -/
def holDomain (D : Set ℂ) : Set (ℝ × ℝ) := {q | (q.1 : ℂ) + holW q.2 ∈ D ∧ (q.1 : ℂ) - holW q.2 ∈ D}

/-- **`a` and `b` are smooth** on `{(t, s) : t ± w ∈ D}`, across the axis `s = 0` too. -/
theorem contDiffOn_holA_holB {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) :
    ContDiffOn ℝ ∞ (holA f) (holDomain D) ∧ ContDiffOn ℝ ∞ (holB f) (holDomain D) := by
  suffices h : ∀ q ∈ holDomain D, ContDiffAt ℝ ∞ (holA f) q ∧ ContDiffAt ℝ ∞ (holB f) q from
    ⟨fun q hq => (h q hq).1.contDiffWithinAt, fun q hq => (h q hq).2.contDiffWithinAt⟩
  intro q hq
  rcases ne_or_eq q.2 0 with hs | hs
  · exact contDiffAt_holA_holB_of_ne hD hf hs hq.1 hq.2
  have h0 : (q.1 : ℂ) ∈ D := by simpa [hs, holW] using hq.1
  obtain ⟨ε, hε, hεD⟩ := Metric.isOpen_iff.1 hD _ h0
  have hball : closedBall (q.1 : ℂ) (ε / 3 + ε / 3) ⊆ D :=
    (closedBall_subset_ball (by linarith)).trans hεD
  have hmem : q ∈ {p : ℝ × ℝ | |p.1 - q.1| < ε / 3 ∧ |p.2| < (ε / 3) ^ 2} :=
    ⟨by simpa using div_pos hε three_pos, by rw [hs, abs_zero]; positivity⟩
  have hopen : IsOpen {p : ℝ × ℝ | |p.1 - q.1| < ε / 3 ∧ |p.2| < (ε / 3) ^ 2} :=
    (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have h := contDiffOn_holA_holB_near hD hf (by positivity) hball
  exact ⟨h.1.contDiffAt (hopen.mem_nhds hmem), h.2.contDiffAt (hopen.mem_nhds hmem)⟩

theorem continuous_holW : Continuous holW :=
  Continuous.if_le (continuous_ofReal.comp Real.continuous_sqrt |>.mul continuous_const)
    (continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_neg)) continuous_const
    continuous_id fun x hx => by simp [← hx]

theorem isOpen_holDomain {D : Set ℂ} (hD : IsOpen D) : IsOpen (holDomain D) := by
  have ht : Continuous fun q : ℝ × ℝ => ((q.1 : ℝ) : ℂ) := continuous_ofReal.comp continuous_fst
  have hw : Continuous fun q : ℝ × ℝ => holW q.2 := continuous_holW.comp continuous_snd
  exact (hD.preimage (ht.add hw)).inter (hD.preimage (ht.sub hw))

/-! ## The axial Cauchy–Riemann equations -/

/-- **The axial Cauchy–Riemann equations off the axis**: for `f` holomorphic and intrinsic on `D`,
`∂ₜa = b + 2s ∂ₛb` and `∂ₜb = −2 ∂ₛa` at `(t, s)`, `s ≠ 0`, `t ± w ∈ D`. -/
theorem holA_holB_cauchyRiemann_of_ne {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {q : ℝ × ℝ}
    (hq : q ∈ holDomain D) (hs : q.2 ≠ 0) :
    axialTimeDeriv (holA f) q = holB f q + 2 * q.2 * axialRadialDeriv (holB f) q ∧
      axialTimeDeriv (holB f) q = -(2 * axialRadialDeriv (holA f) q) := by
  rcases hs.lt_or_gt with hs | hs
  · have h₁ := hq.1
    have h₂ := hq.2
    rw [holW_of_neg hs] at h₁ h₂
    refine holA_holB_cauchyRiemann_of_neg hs (hf.differentiableAt (hD.mem_nhds ?_))
      (hf.differentiableAt (hD.mem_nhds ?_))
    · push_cast; exact h₁
    · push_cast; exact h₂
  -- `s > 0`: `a`, `b` are `sliceA α`, `sliceB β` near `q`
  have hL : Continuous fun p : ℝ × ℝ => ((p.1 : ℝ) : ℂ) + ((Real.sqrt p.2 : ℝ) : ℂ) * I :=
    (continuous_ofReal.comp continuous_fst).add
      ((continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_snd)).mul continuous_const)
  have hV : IsOpen {p : ℝ × ℝ | 0 < p.2 ∧ ((p.1 : ℝ) : ℂ) + ((Real.sqrt p.2 : ℝ) : ℂ) * I ∈ D} :=
    (isOpen_lt continuous_const continuous_snd).inter (hD.preimage hL)
  have hz : ((q.1 : ℝ) : ℂ) + ((Real.sqrt q.2 : ℝ) : ℂ) * I ∈ D := by
    have := hq.1; rwa [holW_of_pos hs] at this
  have hnhd := hV.mem_nhds ⟨hs, hz⟩
  have hA : holA f =ᶠ[𝓝 q] sliceA (holRe f) := by
    filter_upwards [hnhd] with p hp using holA_eq_sliceA hp.1 (hint _ hp.2)
  have hB : holB f =ᶠ[𝓝 q] sliceB (holIm f) := by
    filter_upwards [hnhd] with p hp using holB_eq_sliceB hp.1 (hint _ hp.2)
  have hd : DifferentiableAt ℂ f (((q.1, Real.sqrt q.2) : ℝ × ℝ).1 +
      ((q.1, Real.sqrt q.2) : ℝ × ℝ).2 * I) := hf.differentiableAt (hD.mem_nhds hz)
  have hCR := holRe_holIm_cauchyRiemann hd
  have h := axialCauchyRiemann_sliceA_sliceB hs (differentiableAt_holRe hd) (differentiableAt_holIm hd)
    hCR.1 hCR.2
  simp only [axialTimeDeriv, axialRadialDeriv, hA.fderiv_eq, hB.fderiv_eq, hB.eq_of_nhds] at h ⊢
  exact h

/-- A function continuous at a point `q` of the axis `s = 0`, vanishing off the axis near `q`,
vanishes at `q`. -/
theorem eq_zero_of_continuousAt_of_ne {G : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (hV : V ∈ 𝓝 q) (hG : ContinuousAt G q) (hs : q.2 = 0) (h : ∀ p ∈ V, p.2 ≠ 0 → G p = 0) :
    G q = 0 := by
  have hl : Tendsto (fun ε : ℝ => (q.1, ε)) (𝓝[>] 0) (𝓝 q) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun ε : ℝ => (q.1, ε) := continuous_const.prodMk continuous_id
    simpa [← hs] using this.tendsto 0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), G (q.1, ε) = 0 := by
    filter_upwards [hl.eventually hV, self_mem_nhdsWithin] with ε hε hpos
    exact h _ hε (ne_of_gt hpos)
  exact tendsto_nhds_unique ((hG.tendsto.comp hl)) (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))

/-- **The axial Cauchy–Riemann equations** on `{(t, s) : t ± w ∈ D}`, across the axis `s = 0` by
continuity. -/
theorem holA_holB_cauchyRiemann {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {q : ℝ × ℝ}
    (hq : q ∈ holDomain D) :
    axialTimeDeriv (holA f) q = holB f q + 2 * q.2 * axialRadialDeriv (holB f) q ∧
      axialTimeDeriv (holB f) q = -(2 * axialRadialDeriv (holA f) q) := by
  rcases ne_or_eq q.2 0 with hs | hs
  · exact holA_holB_cauchyRiemann_of_ne hD hf hint hq hs
  have hU := isOpen_holDomain hD
  obtain ⟨hA, hB⟩ := contDiffOn_holA_holB hD hf
  have hdA := hA.continuousOn_fderiv_of_isOpen hU (by simp)
  have hdB := hB.continuousOn_fderiv_of_isOpen hU (by simp)
  have hnhd := hU.mem_nhds hq
  have hc : ∀ v : ℝ × ℝ, ContinuousAt (fun p => fderiv ℝ (holA f) p v) q ∧
      ContinuousAt (fun p => fderiv ℝ (holB f) p v) q := fun v =>
    ⟨((hdA.clm_apply continuousOn_const).continuousAt hnhd),
      ((hdB.clm_apply continuousOn_const).continuousAt hnhd)⟩
  have hBc : ContinuousAt (holB f) q := (hB.continuousOn.continuousAt hnhd)
  constructor
  · have := eq_zero_of_continuousAt_of_ne (G := fun p => axialTimeDeriv (holA f) p -
      (holB f p + 2 * p.2 * axialRadialDeriv (holB f) p)) hnhd
      ((hc _).1.sub (hBc.add ((continuousAt_const.mul continuousAt_snd).mul (hc _).2))) hs
      fun p hp hp0 => sub_eq_zero.2 (holA_holB_cauchyRiemann_of_ne hD hf hint hp hp0).1
    exact sub_eq_zero.1 this
  · have := eq_zero_of_continuousAt_of_ne (G := fun p => axialTimeDeriv (holB f) p +
      2 * axialRadialDeriv (holA f) p) hnhd
      ((hc _).2.add (continuousAt_const.mul (hc _).1)) hs
      fun p hp hp0 => by rw [(holA_holB_cauchyRiemann_of_ne hD hf hint hp hp0).2]; ring
    linarith

/-! ## Fueter–Sce -/

/-- Off the axis, the function of the theorem is the slice function of `f`: with `z = x₀ + i|x|`,
`a(x₀, |x|²) + x b(x₀, |x|²) = Re f(z) + (x/|x|) Im f(z)` when `f(z̄) = f(z)‾`. -/
theorem smoothAxial_holA_holB_of_ne {f : ℂ → ℂ} {n : ℕ} {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0)
    (hc : f (conj ((p.1 : ℂ) + Real.sqrt (euclideanSqNorm p.2) * I)) =
      conj (f (p.1 + Real.sqrt (euclideanSqNorm p.2) * I))) :
    smoothAxial n (holA f) (holB f) p =
      (f (p.1 + Real.sqrt (euclideanSqNorm p.2) * I)).re • (1 : EuclideanCliffordAlgebra n) +
        ((f (p.1 + Real.sqrt (euclideanSqNorm p.2) * I)).im / Real.sqrt (euclideanSqNorm p.2)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 := by
  have hs : 0 < euclideanSqNorm p.2 :=
    (euclideanSqNorm_nonneg _).lt_of_ne' fun h => hp (euclideanSqNorm_eq_zero_iff.1 h)
  have hA := holA_eq_sliceA (f := f) (q := (p.1, euclideanSqNorm p.2)) hs hc
  have hB := holB_eq_sliceB (f := f) (q := (p.1, euclideanSqNorm p.2)) hs hc
  simp only [smoothAxial, hA, hB]
  rfl

/-- On the axis, the function of the theorem is `Re f(x₀)`. -/
theorem smoothAxial_holA_holB_of_eq_zero (f : ℂ → ℂ) {n : ℕ} {p : ℝ × EuclideanPoint n}
    (hp : p.2 = 0) : smoothAxial n (holA f) (holB f) p = (f p.1).re • (1 : EuclideanCliffordAlgebra n) := by
  have h0 : euclideanSqNorm p.2 = 0 := euclideanSqNorm_eq_zero_iff.2 hp
  have hw : holW 0 = 0 := by simp [holW]
  simp only [smoothAxial, h0, holA, hw, add_zero, sub_zero]
  rw [hp, map_zero, smul_zero, add_zero]
  congr 1
  simp

/-- **Fueter–Sce for intrinsic holomorphic functions** [DDG23, Theorems 3.2–3.3], odd `n = 2m + 1`:
for `f` holomorphic on an open `D ⊆ ℂ` with `f(z̄) = f(z)‾`, `Δᵐ F` is monogenic on the axially
symmetric open set `Ω_D = {x₀ + x : x₀ ± i|x| ∈ D}` of `ℝ^{n+1}`, axis included, where `F` is the slice
function `F(x₀ + x) = Re f(x₀ + i|x|) + (x/|x|) Im f(x₀ + i|x|)` off the axis
(`smoothAxial_holA_holB_of_ne`) and `Re f(x₀)` on it (`smoothAxial_holA_holB_of_eq_zero`). -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (axialDomain (2 * m + 1) (holDomain D)) :=
  smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxial m (isOpen_holDomain hD)
    (contDiffOn_holA_holB hD hf).1 (contDiffOn_holA_holB hD hf).2
    (fun _ hq => (holA_holB_cauchyRiemann hD hf hint hq).1)
    (fun _ hq => (holA_holB_cauchyRiemann hD hf hint hq).2)

/-- **The Fueter–Sce function of an intrinsic holomorphic function is axial** [DDG23, Theorem 3.2,
p. 8], odd `n = 2m + 1`: on `Ω_D = {x₀ + x : x₀ ± i|x| ∈ D}`, `Δᵐ F = A(x₀, |x|²) + x B(x₀, |x|²)`
with `A = 4ᵐ m! ∂_sᵐ a`, `B = 4ᵐ m! ∂_sᵐ b` for the axial coefficients `a`, `b` of `F`. -/
theorem eqOn_smoothCKLaplacian_iterate_holomorphic (m : ℕ) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z)) :
    Set.EqOn (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f)))
      (smoothAxial (2 * m + 1) (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holA f) q)
        (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holB f) q))
      (axialDomain (2 * m + 1) (holDomain D)) :=
  smoothCKLaplacian_iterate_smoothAxial_eqOn_odd m (isOpen_holDomain hD)
    (contDiffOn_holA_holB hD hf).1 (contDiffOn_holA_holB hD hf).2
    (fun _ hq => (holA_holB_cauchyRiemann hD hf hint hq).1)
    (fun _ hq => (holA_holB_cauchyRiemann hD hf hint hq).2)

/-- **Sommen's generalization for holomorphic functions** [Som00, Theorem 1], odd `n = 2m + 1`: for
`f` holomorphic on an open `D ⊆ ℂ` with `f(z̄) = f(z)‾` and `Pₖ` a spherical monogenic of degree
`k`, `Δ^{k+m} [F Pₖ]` is monogenic on `Ω_D = {x₀ + x : x₀ ± i|x| ∈ D}`, axis included, `F` the slice
function of `f`; `k = 0` is `smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic`. -/
theorem smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphicMul_polynomial (m : ℕ)
    {k : ℕ} {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {P : CliffordPolynomial (2 * m + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k) (hmono : PolynomialMonogenic P) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + m]
      (smoothAxialMul (2 * m + 1) (holA f) (holB f) (cliffordPolynomialRealize (2 * m + 1) P)))
      (axialDomain (2 * m + 1) (holDomain D)) :=
  smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_smoothAxialMul_polynomial m (isOpen_holDomain hD)
    (contDiffOn_holA_holB hD hf).1 (contDiffOn_holA_holB hD hf).2
    (fun _ hq => (holA_holB_cauchyRiemann hD hf hint hq).1)
    (fun _ hq => (holA_holB_cauchyRiemann hD hf hint hq).2) hP hmono

end CliffordAnalysis
