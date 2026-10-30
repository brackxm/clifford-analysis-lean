/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.SegalBargmann
public import CliffordAnalysis.Analysis.Plancherel
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Bargmann's isometry

[DDG23, §6.1, p. 17]: "the Segal–Bargmann transform `U` is a unitary isomorphism from `L²(ℝ, dx₀)`
onto its image", the square-integrable holomorphic functions for `e^{−y²} dx₀ dy`. For real
`f ∈ L²(ℝ)` and `U[f]` of `Analysis/Gaussian/SegalBargmann.lean`:

* `segalBargmann_add_mul_I` — `U[f](x + iy) = (2π)^{−1/2} e^{y²/2 − ixy} 𝓕 h_x(−y/2π)` with
  `h_x(t) = e^{−(x − t)²/2} f(t)` (`bargmannSection`), which lies in `L¹ ∩ L²`;
* `integral_norm_sq_segalBargmann_line` — `∫ |U[f](x + iy)|² e^{−y²} dy = ∫ e^{−(x − t)²} f(t)² dt`,
  by Plancherel's theorem for `h_x` (`Analysis/Plancherel.lean`);
* `integral_integral_norm_sq_segalBargmann` — **Bargmann's isometry**,
  `∫∫ |U[f](x + iy)|² e^{−y²} dy dx = √π ∫ f²`, the `x`-integral a convolution with the Gaussian;
* `integrable_norm_sq_segalBargmann`, `integral_prod_norm_sq_segalBargmann` — the density
  `|U[f](x + iy)|² e^{−y²}` is integrable on `ℝ × ℝ`, so `U[f]` lies in the weighted `L²` space, and
  its integral over `ℝ²` is `√π ∫ f²`.

* `ae_eq_zero_of_segalBargmann_eq_zero`, `ae_eq_zero_of_heatSemigroup_eq_zero` — `U` and the heat
  semigroup `e^{Δ/2}` are injective on `L²`, the second through the identity theorem for `U[f]`.

With the source's normalization `dx₀ dy` the factor `√π` is the mass of `e^{−y²}`. Clifford-free;
an upstream candidate. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Real FourierTransform

namespace CliffordAnalysis

variable {f : ℝ → ℝ}

/-- `h_x(t) = e^{−(x − t)²/2} f(t)`, as a complex function. -/
def bargmannSection (f : ℝ → ℝ) (x t : ℝ) : ℂ := ((rexp (-((x - t) ^ 2) / 2) * f t : ℝ) : ℂ)

theorem integrable_bargmannSection (hf : MemLp f 2 volume) (x : ℝ) :
    Integrable (bargmannSection f x) := by
  have h := (memLp_two_exp_neg_mul_sq_sub (c := 1 / 2) (by norm_num) x).integrable_mul hf
  refine (h.ofReal (𝕜 := ℂ)).congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [bargmannSection, Pi.mul_apply]
  congr 2
  ring_nf

theorem memLp_bargmannSection (hf : MemLp f 2 volume) (x : ℝ) :
    MemLp (bargmannSection f x) 2 volume := by
  have hm : AEStronglyMeasurable (fun t => rexp (-((x - t) ^ 2) / 2) * f t) volume :=
    ((by fun_prop : Continuous fun t : ℝ => rexp (-((x - t) ^ 2) / 2)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have h : MemLp (fun t => rexp (-((x - t) ^ 2) / 2) * f t) 2 volume := by
    refine hf.of_le hm (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (x - t)]))
  exact h.ofReal

/-- **`U[f](x + iy) = (2π)^{−1/2} e^{y²/2 − ixy} 𝓕 h_x(−y/2π)`**, mathlib's `𝓕 g(ξ) = ∫ e^{−2πitξ} g(t) dt`. -/
theorem segalBargmann_add_mul_I (f : ℝ → ℝ) (x y : ℝ) :
    segalBargmann f ((x : ℂ) + y * I) = (segalBargmannConst : ℂ) *
      (cexp ((y : ℂ) ^ 2 / 2 - I * y * x) * 𝓕 (bargmannSection f x) (-y / (2 * π))) := by
  rw [segalBargmann, Real.fourier_eq']
  congr 1
  rw [← integral_const_mul]
  congr 1
  funext t
  simp only [segalBargmannKernel, bargmannSection, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_exp]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_sq_segalBargmann_add_mul_I (f : ℝ → ℝ) (x y : ℝ) :
    ‖segalBargmann f ((x : ℂ) + y * I)‖ ^ 2 * rexp (-(y ^ 2)) =
      segalBargmannConst ^ 2 * ‖𝓕 (bargmannSection f x) (-y / (2 * π))‖ ^ 2 := by
  rw [segalBargmann_add_mul_I, norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp,
    Real.norm_eq_abs, abs_of_nonneg (by unfold segalBargmannConst; positivity)]
  have hre : ((y : ℂ) ^ 2 / 2 - I * y * x).re = y ^ 2 / 2 := by
    simp [sq]
  rw [hre]
  have : rexp (y ^ 2 / 2) ^ 2 * rexp (-(y ^ 2)) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  calc (segalBargmannConst * (rexp (y ^ 2 / 2) * ‖𝓕 (bargmannSection f x) (-y / (2 * π))‖)) ^ 2 *
        rexp (-(y ^ 2))
      = segalBargmannConst ^ 2 * ‖𝓕 (bargmannSection f x) (-y / (2 * π))‖ ^ 2 *
          (rexp (y ^ 2 / 2) ^ 2 * rexp (-(y ^ 2))) := by ring
    _ = _ := by rw [this, mul_one]

theorem segalBargmannConst_sq : segalBargmannConst ^ 2 = (2 * π)⁻¹ := by
  rw [segalBargmannConst, inv_pow, Real.sq_sqrt (by positivity)]

/-- **The line integral**: `∫ |U[f](x + iy)|² e^{−y²} dy = ∫ e^{−(x − t)²} f(t)² dt`, by
Plancherel's theorem for `h_x`. -/
theorem integral_norm_sq_segalBargmann_line (hf : MemLp f 2 volume) (x : ℝ) :
    ∫ y : ℝ, ‖segalBargmann f ((x : ℂ) + y * I)‖ ^ 2 * rexp (-(y ^ 2)) =
      ∫ t, rexp (-((x - t) ^ 2)) * f t ^ 2 := by
  have hP := memLp_fourier_and_integral_norm_sq (integrable_bargmannSection hf x)
    (memLp_bargmannSection hf x)
  simp_rw [norm_sq_segalBargmann_add_mul_I]
  rw [integral_const_mul]
  have hs : (fun y : ℝ => ‖𝓕 (bargmannSection f x) (-y / (2 * π))‖ ^ 2) =
      fun y => (fun ξ => ‖𝓕 (bargmannSection f x) ξ‖ ^ 2) ((-(2 * π)⁻¹) * y) := by
    funext y; congr 3; field_simp
  rw [hs, Measure.integral_comp_mul_left (fun ξ => ‖𝓕 (bargmannSection f x) ξ‖ ^ 2) (-(2 * π)⁻¹),
    hP.2]
  have hpi : 0 < 2 * π := by positivity
  rw [inv_neg, inv_inv, abs_neg, abs_of_pos hpi, smul_eq_mul, segalBargmannConst_sq, ← mul_assoc,
    inv_mul_cancel₀ hpi.ne', one_mul]
  congr 1
  funext t
  simp only [bargmannSection, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-- **Bargmann's isometry** [DDG23, §6.1, p. 17], for real `f ∈ L²(ℝ)`:
`∫∫ |U[f](x + iy)|² e^{−y²} dy dx = √π ∫ f²`, so `U` is an isometry from `L²(ℝ)` into the
holomorphic functions square integrable for `e^{−y²} dx dy`, up to the factor `√π`. -/
theorem integral_integral_norm_sq_segalBargmann (hf : MemLp f 2 volume) :
    ∫ x : ℝ, ∫ y : ℝ, ‖segalBargmann f ((x : ℂ) + y * I)‖ ^ 2 * rexp (-(y ^ 2)) =
      √π * ∫ t, f t ^ 2 := by
  simp_rw [integral_norm_sq_segalBargmann_line hf]
  have hf2 : Integrable (fun t => f t ^ 2) := hf.integrable_sq
  have hg : Integrable (fun u : ℝ => rexp (-(u ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hc := integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ) (μ := volume) (ν := volume)
    hf2 hg
  have hconv : (fun x => ∫ t, rexp (-((x - t) ^ 2)) * f t ^ 2) =
      convolution (fun t => f t ^ 2) (fun u : ℝ => rexp (-(u ^ 2))) (ContinuousLinearMap.mul ℝ ℝ)
        volume := by
    funext x
    rw [convolution_def]
    congr 1; funext t
    simp only [ContinuousLinearMap.mul_apply']
    ring
  rw [hconv, hc]
  have hgi : ∫ u : ℝ, rexp (-(u ^ 2)) = √π := by
    simpa using integral_gaussian 1
  simp only [ContinuousLinearMap.mul_apply', hgi]
  ring

/-- The Bargmann density `|U[f](x + iy)|² e^{−y²}` is integrable in `y` for every `x`. -/
theorem integrable_norm_sq_segalBargmann_line (hf : MemLp f 2 volume) (x : ℝ) :
    Integrable fun y : ℝ => ‖segalBargmann f ((x : ℂ) + y * I)‖ ^ 2 * rexp (-(y ^ 2)) := by
  have hP := memLp_fourier_and_integral_norm_sq (integrable_bargmannSection hf x)
    (memLp_bargmannSection hf x)
  have h := (hP.1.norm.integrable_sq.comp_mul_left' (R := -(2 * π)⁻¹)
    (by simp [Real.pi_ne_zero])).const_mul (segalBargmannConst ^ 2)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only [norm_sq_segalBargmann_add_mul_I]
  congr 3
  field_simp

/-- **`U[f]` is square integrable for `e^{−y²} dx dy`** [DDG23, Theorem 6.3]: the density
`|U[f](x + iy)|² e^{−y²}` is integrable on `ℝ × ℝ`, its integral `√π ∫ f²`. -/
theorem integrable_norm_sq_segalBargmann (hf : MemLp f 2 volume) :
    Integrable (fun p : ℝ × ℝ => ‖segalBargmann f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)))
      (volume.prod volume) := by
  have hc : Continuous fun p : ℝ × ℝ =>
      ‖segalBargmann f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) :=
    (((differentiable_segalBargmann hf).continuous.comp (by fun_prop)).norm.pow 2).mul
      (by fun_prop)
  refine (integrable_prod_iff hc.aestronglyMeasurable).2
    ⟨Filter.Eventually.of_forall (integrable_norm_sq_segalBargmann_line hf), ?_⟩
  have hnn : ∀ x y : ℝ, ‖‖segalBargmann f ((x : ℂ) + y * I)‖ ^ 2 * rexp (-(y ^ 2))‖ =
      ‖segalBargmann f ((x : ℂ) + y * I)‖ ^ 2 * rexp (-(y ^ 2)) := fun x y =>
    Real.norm_of_nonneg (by positivity)
  simp only [hnn, integral_norm_sq_segalBargmann_line hf]
  have hf2 : Integrable (fun t => f t ^ 2) := hf.integrable_sq
  have hg : Integrable (fun u : ℝ => rexp (-(u ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  refine (hf2.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  congr 1; funext t; ring

/-- **Bargmann's isometry on `ℝ²`**: `∫_{ℝ²} |U[f](x + iy)|² e^{−y²} = √π ∫ f²`. -/
theorem integral_prod_norm_sq_segalBargmann (hf : MemLp f 2 volume) :
    ∫ p : ℝ × ℝ, ‖segalBargmann f ((p.1 : ℂ) + p.2 * I)‖ ^ 2 * rexp (-(p.2 ^ 2)) ∂volume.prod volume =
      √π * ∫ t, f t ^ 2 := by
  rw [integral_prod _ (integrable_norm_sq_segalBargmann hf)]
  exact integral_integral_norm_sq_segalBargmann hf

/-! ## Injectivity -/

theorem integrable_heatKernel_mul (hf : MemLp f 2 volume) (x : ℝ) :
    Integrable (fun y => rexp (-((x - y) ^ 2) / 2) * f y) := by
  have h := (memLp_two_exp_neg_mul_sq_sub (c := 1 / 2) (by norm_num) x).integrable_mul hf
  refine h.congr (Filter.Eventually.of_forall fun t => ?_)
  simp only [Pi.mul_apply]
  congr 2
  ring_nf

/-- The heat semigroup is additive on `L²`. -/
theorem heatSemigroup_sub {g : ℝ → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) (x : ℝ) :
    heatSemigroup (f - g) x = heatSemigroup f x - heatSemigroup g x := by
  simp only [heatSemigroup, Pi.sub_apply, mul_sub]
  rw [integral_sub (integrable_heatKernel_mul hf x) (integrable_heatKernel_mul hg x), mul_sub]

/-- **`U` is injective**: by Bargmann's isometry, `U[f] = 0` gives `f = 0` a.e. -/
theorem ae_eq_zero_of_segalBargmann_eq_zero (hf : MemLp f 2 volume)
    (h : ∀ z, segalBargmann f z = 0) : f =ᵐ[volume] 0 := by
  have hb := integral_integral_norm_sq_segalBargmann hf
  simp only [h, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    integral_zero] at hb
  have hsq : ∫ t, f t ^ 2 = 0 := by
    have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    nlinarith [hb, mul_eq_zero.1 hb.symm]
  have h0 := (integral_eq_zero_iff_of_nonneg (fun t => sq_nonneg (f t)) hf.integrable_sq).1 hsq
  filter_upwards [h0] with t ht
  simpa using ht

/-- **The heat semigroup is injective on `L²`**: `e^{Δ/2} f = 0` on `ℝ` gives `U[f] = 0` by the
identity theorem, so `f = 0` a.e. -/
theorem ae_eq_zero_of_heatSemigroup_eq_zero (hf : MemLp f 2 volume)
    (h : ∀ x, heatSemigroup f x = 0) : f =ᵐ[volume] 0 := by
  refine ae_eq_zero_of_segalBargmann_eq_zero hf fun z => ?_
  have han : AnalyticOnNhd ℂ (segalBargmann f) Set.univ :=
    (differentiable_segalBargmann hf).differentiableOn.analyticOnNhd isOpen_univ
  have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, segalBargmann f w = 0 := by
    have ht : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (nhdsWithin (0 : ℝ) {0}ᶜ)
        (nhdsWithin (0 : ℂ) {0}ᶜ) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.tendsto 0 |>.mono_left nhdsWithin_le_nhds |>.congr'
          (Filter.Eventually.of_forall fun t => rfl) |> fun h => by simpa using h)
        (eventually_nhdsWithin_of_forall fun t ht => by
          simpa using ht)
    have hev : ∀ᶠ t : ℝ in nhdsWithin (0 : ℝ) {0}ᶜ, segalBargmann f (t : ℂ) = 0 :=
      Filter.Eventually.of_forall fun t => by rw [segalBargmann_ofReal, h t, Complex.ofReal_zero]
    exact ht.frequently hev.frequently
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ _)
    hfreq (Set.mem_univ z)

end CliffordAnalysis
