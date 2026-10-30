/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The Segal–Bargmann transform

[DDG23, §6.1, Definition 6.1, p. 17; Lemma 6.6, p. 20]. For real `f ∈ L²(ℝ)`, the
**Segal–Bargmann transform** `U[f](z) = (2π)^{−1/2} ∫ e^{−(z − y)²/2} f(y) dy` and the **heat
semigroup** `e^{Δ/2} f(x) = (2π)^{−1/2} ∫ e^{−(x − y)²/2} f(y) dy`:

* `differentiable_segalBargmann`, `hasDerivAt_segalBargmann` — `U[f]` is entire, by differentiation
  under the integral sign, the kernel and its derivative bounded near `z₀` by multiples of the
  square-integrable Gaussians `e^{−(y − x₀)²/4}`, `e^{−(y − x₀)²/8}` (`norm_segalBargmannKernel_le`,
  `norm_sub_mul_segalBargmannKernel_le`), so dominated by `L² · L²` functions;
* `segalBargmann_conj`, `segalBargmann_ofReal` — `U[f]` is intrinsic, `U[f](z̄) = conj U[f](z)`, and
  is the holomorphic extension of `e^{Δ/2} f`;
* `hasDerivAt_heatSemigroup_eq`, `iteratedDeriv_heatSemigroup` — **Lemma 6.6**,
  `∂ e^{Δ/2} f = e^{Δ/2} ∂ f` for `f` differentiable with `f, f′ ∈ L²`, by integration by parts,
  and `∂ʲ e^{Δ/2} f = e^{Δ/2} ∂ʲ f` for `f ∈ Cᵏ` with `f, …, f⁽ᵏ⁾ ∈ L²`, `j ≤ k`;
* `IsWeakDeriv`, `IsWeakDeriv.integral_mul_deriv`, `hasDerivAt_heatSemigroup_of_isWeakDeriv`,
  `iteratedDeriv_heatSemigroup_of_isWeakDeriv` — **Lemma 6.6 on the Sobolev spaces `W^{k,2}`**, as
  the source states it: `g` is a weak derivative of `f` when `∫ f φ′ = −∫ g φ` for smooth compactly
  supported `φ`; through the cutoffs `v(y) χ(y/(k + 1))` the identity extends to the Gaussian
  `v(y) = e^{−(x − y)²/2}`, so `∂ e^{Δ/2} f = e^{Δ/2} g` for `f, g ∈ L²`; a classical derivative in
  `L²` is a weak one (`isWeakDeriv_of_hasDerivAt`).

* `heatKernel`, `heatSolution`, `heatSolution_heat_equation` — **(6.1)–(6.2)**: for `φ ∈ L²(ℝ)`,
  `u(t, x) = ∫ ρ(t, x − y) φ(y) dy`, `ρ(t, x) = (2πt)^{−1/2} e^{−x²/(2t)}`, solves `∂ₜ u = ½ ∂ₓ² u`
  for `t > 0`, by three differentiations under the integral against the Gaussian bound
  `(1 + u²) ρ(t, u) ≤ C e^{−u²/(4b)}` on `a ≤ t ≤ b`; `u(1, ·) = e^{Δ/2} φ` (`heatSolution_one`);
  `tendsto_heatSolution` — **the initial condition** `u(0, ·) = φ`: `u(t, x) → φ(x)` as `t → 0⁺` where `φ`
  is continuous, `ρ(t, ·)` having mass one and its tail beyond `δ` below `e^{−δ²/(4t)}` times a Gaussian;
  `heatSolution_heatSolution` — **the semigroup property** `u(t, ·)` of `u(s, ·)` is `u(s + t, ·)`, from
  `∫ ρ(t, x − z) ρ(s, z − y) dz = ρ(s + t, x − y)` (`integral_heatKernel_mul_heatKernel`) and Fubini.

Bargmann's isometry is in `Analysis/Gaussian/SegalBargmannIsometry.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate MeasureTheory Filter Topology Real
open scoped ContDiff

namespace CliffordAnalysis

/-! ## The kernel -/

/-- The kernel `e^{−(z − y)²/2}`. -/
def segalBargmannKernel (z : ℂ) (y : ℝ) : ℂ := cexp (-((z - y) ^ 2) / 2)

theorem norm_segalBargmannKernel (z : ℂ) (y : ℝ) :
    ‖segalBargmannKernel z y‖ = rexp (-((z.re - y) ^ 2 - z.im ^ 2) / 2) := by
  rw [segalBargmannKernel, Complex.norm_exp]
  congr 1
  simp [sq, Complex.mul_re]

theorem segalBargmannKernel_ofReal (x y : ℝ) :
    segalBargmannKernel x y = (rexp (-((x - y) ^ 2) / 2) : ℝ) := by
  rw [segalBargmannKernel, Complex.ofReal_exp]
  push_cast
  ring_nf

theorem segalBargmannKernel_conj (z : ℂ) (y : ℝ) :
    segalBargmannKernel (conj z) y = conj (segalBargmannKernel z y) := by
  rw [segalBargmannKernel, segalBargmannKernel, ← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_neg, map_pow, map_sub, Complex.conj_ofReal, map_ofNat]

/-- `|t| e^{−t²/4} ≤ 1`. -/
theorem abs_mul_exp_neg_sq_div_four_le (t : ℝ) : |t| * rexp (-(t ^ 2) / 4) ≤ 1 := by
  have h1 : |t| ≤ 1 + t ^ 2 / 4 := by
    nlinarith [sq_nonneg (|t| - 2), sq_abs t, abs_nonneg t]
  have h2 : 1 + t ^ 2 / 4 ≤ rexp (t ^ 2 / 4) := by
    have := Real.add_one_le_exp (t ^ 2 / 4); linarith
  calc |t| * rexp (-(t ^ 2) / 4) ≤ rexp (t ^ 2 / 4) * rexp (-(t ^ 2) / 4) :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero

/-- A shifted Gaussian is square integrable. -/
theorem memLp_two_exp_neg_mul_sq_sub {c : ℝ} (hc : 0 < c) (x₀ : ℝ) :
    MemLp (fun y : ℝ => rexp (-c * (y - x₀) ^ 2)) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun y : ℝ => rexp (-c * (y - x₀) ^ 2)) volume :=
    (by fun_prop : Continuous fun y : ℝ => rexp (-c * (y - x₀) ^ 2)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have h := (integrable_exp_neg_mul_sq (b := 2 * c) (by positivity)).comp_sub_right x₀
  refine h.congr (Eventually.of_forall fun y => ?_)
  show rexp (-(2 * c) * (y - x₀) ^ 2) = rexp (-c * (y - x₀) ^ 2) ^ 2
  rw [sq (rexp _), ← Real.exp_add]
  ring_nf

theorem sq_sub_le_of_abs_re_sub_le {z : ℂ} {x₀ : ℝ} (hre : |z.re - x₀| ≤ 1) (y : ℝ) :
    (y - x₀) ^ 2 ≤ 2 * (z.re - y) ^ 2 + 2 := by
  have h : (z.re - x₀) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (z.re - x₀)]
  have key : (y - x₀) ^ 2 = ((y - z.re) + (z.re - x₀)) ^ 2 := by ring
  nlinarith [sq_nonneg ((y - z.re) - (z.re - x₀))]

/-- For `|Re z − x₀| ≤ 1`, `|Im z| ≤ β`: `|e^{−(z − y)²/2}| ≤ e^{β²/2 + 1/2} e^{−(y − x₀)²/4}`. -/
theorem norm_segalBargmannKernel_le {z : ℂ} {x₀ β : ℝ} (hre : |z.re - x₀| ≤ 1) (him : |z.im| ≤ β)
    (y : ℝ) :
    ‖segalBargmannKernel z y‖ ≤ rexp (β ^ 2 / 2 + 1 / 2) * rexp (-(1 / 4) * (y - x₀) ^ 2) := by
  rw [norm_segalBargmannKernel, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have h1 := sq_sub_le_of_abs_re_sub_le hre y
  have h2 : z.im ^ 2 ≤ β ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  nlinarith

/-- For `|Re z − x₀| ≤ 1`, `|Im z| ≤ β`:
`|(z − y) e^{−(z − y)²/2}| ≤ (1 + β) e^{β²/2 + 1/4} e^{−(y − x₀)²/8}`. -/
theorem norm_sub_mul_segalBargmannKernel_le {z : ℂ} {x₀ β : ℝ} (hre : |z.re - x₀| ≤ 1)
    (him : |z.im| ≤ β) (y : ℝ) :
    ‖(z - y) * segalBargmannKernel z y‖ ≤
      (1 + β) * rexp (β ^ 2 / 2 + 1 / 4) * rexp (-(1 / 8) * (y - x₀) ^ 2) := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans him
  set t := z.re - y
  rw [norm_mul, norm_segalBargmannKernel]
  have hzy : ‖z - (y : ℂ)‖ ≤ |t| + β :=
    (Complex.norm_le_abs_re_add_abs_im _).trans (by simp [t, him])
  have h2 : z.im ^ 2 ≤ β ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  have hsplit : rexp (-(t ^ 2 - z.im ^ 2) / 2) ≤
      rexp (β ^ 2 / 2) * (rexp (-(t ^ 2) / 4) * rexp (-(t ^ 2) / 4)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith
  have hq : rexp (-(t ^ 2) / 4) ≤ rexp (1 / 4) * rexp (-(1 / 8) * (y - x₀) ^ 2) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have := sq_sub_le_of_abs_re_sub_le hre y
    simp only [t]
    nlinarith
  have hT : (|t| + β) * rexp (-(t ^ 2) / 4) ≤ 1 + β := by
    have := abs_mul_exp_neg_sq_div_four_le t
    have h3 : rexp (-(t ^ 2) / 4) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
    nlinarith
  calc ‖z - (y : ℂ)‖ * rexp (-(t ^ 2 - z.im ^ 2) / 2)
      ≤ (|t| + β) * (rexp (β ^ 2 / 2) * (rexp (-(t ^ 2) / 4) * rexp (-(t ^ 2) / 4))) :=
        mul_le_mul hzy hsplit (Real.exp_pos _).le (by positivity)
    _ = rexp (β ^ 2 / 2) * ((|t| + β) * rexp (-(t ^ 2) / 4)) * rexp (-(t ^ 2) / 4) := by ring
    _ ≤ rexp (β ^ 2 / 2) * (1 + β) * (rexp (1 / 4) * rexp (-(1 / 8) * (y - x₀) ^ 2)) := by
        gcongr
    _ = (1 + β) * rexp (β ^ 2 / 2 + 1 / 4) * rexp (-(1 / 8) * (y - x₀) ^ 2) := by
        rw [Real.exp_add]; ring

/-! ## The transform -/

/-- The normalization `(2π)^{−1/2}`. -/
def segalBargmannConst : ℝ := (Real.sqrt (2 * π))⁻¹

/-- **The Segal–Bargmann transform** `U[f](z) = (2π)^{−1/2} ∫ e^{−(z − y)²/2} f(y) dy`. -/
def segalBargmann (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  (segalBargmannConst : ℂ) * ∫ y, segalBargmannKernel z y * f y

/-- **The heat semigroup at time `1`**, `e^{Δ/2} f(x) = (2π)^{−1/2} ∫ e^{−(x − y)²/2} f(y) dy`. -/
def heatSemigroup (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  segalBargmannConst * ∫ y, rexp (-((x - y) ^ 2) / 2) * f y

variable {f : ℝ → ℝ}

theorem aestronglyMeasurable_segalBargmannKernel_mul (hf : AEStronglyMeasurable f volume)
    (z : ℂ) : AEStronglyMeasurable (fun y : ℝ => segalBargmannKernel z y * f y) volume := by
  have hK : Continuous fun y : ℝ => segalBargmannKernel z y := by
    unfold segalBargmannKernel; fun_prop
  exact hK.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hf)

/-- The integrand of `U[f](z)` is integrable for `f ∈ L²`. -/
theorem integrable_segalBargmannKernel_mul (hf : MemLp f 2 volume) (z : ℂ) :
    Integrable (fun y : ℝ => segalBargmannKernel z y * f y) volume := by
  have hg := (memLp_two_exp_neg_mul_sq_sub (c := 1 / 4) (by norm_num) z.re).integrable_mul hf.norm
  refine (hg.const_mul (rexp (|z.im| ^ 2 / 2 + 1 / 2))).mono'
    (aestronglyMeasurable_segalBargmannKernel_mul hf.aestronglyMeasurable z) (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Complex.norm_real, Pi.mul_apply, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (norm_segalBargmannKernel_le (by simp) le_rfl y)
    (norm_nonneg _)

theorem hasDerivAt_segalBargmannKernel (z : ℂ) (y : ℝ) :
    HasDerivAt (fun w => segalBargmannKernel w y) (-(z - y) * segalBargmannKernel z y) z := by
  have h1 : HasDerivAt (fun w : ℂ => w - y) 1 z := (hasDerivAt_id z).sub_const _
  have h2 : HasDerivAt (fun w : ℂ => (w - y) ^ 2) (2 * (z - y)) z :=
    (h1.pow 2).congr_deriv (by norm_num)
  have h3 : HasDerivAt (fun w : ℂ => -((w - y) ^ 2) / 2) (-(2 * (z - y)) / 2) z :=
    h2.neg.div_const 2
  exact h3.cexp.congr_deriv (by simp only [segalBargmannKernel]; ring)

/-- **The derivative of the Segal–Bargmann transform** for `f ∈ L²`:
`U[f]′(z) = (2π)^{−1/2} ∫ −(z − y) e^{−(z − y)²/2} f(y) dy`. -/
theorem hasDerivAt_segalBargmann (hf : MemLp f 2 volume) (z₀ : ℂ) :
    HasDerivAt (segalBargmann f)
      ((segalBargmannConst : ℂ) * ∫ y, -(z₀ - y) * segalBargmannKernel z₀ y * f y) z₀ := by
  set β := |z₀.im| + 1
  set C := (1 + β) * rexp (β ^ 2 / 2 + 1 / 4)
  have hg := (memLp_two_exp_neg_mul_sq_sub (c := 1 / 8) (by norm_num) z₀.re).integrable_mul hf.norm
  have hmem : ∀ z ∈ Metric.ball z₀ 1, |z.re - z₀.re| ≤ 1 ∧ |z.im| ≤ β := fun z hz => by
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    refine ⟨?_, ?_⟩
    · rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans hz.le
    · have := (Complex.abs_im_le_norm (z - z₀)).trans hz.le
      rw [Complex.sub_im] at this
      have := abs_sub_abs_le_abs_sub z.im z₀.im
      simp only [β]; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z y => segalBargmannKernel z y * f y)
    (F' := fun z y => -(z - y) * segalBargmannKernel z y * f y)
    (bound := fun y => C * (rexp (-(1 / 8) * (y - z₀.re) ^ 2) * ‖f y‖)) (x₀ := z₀)
    (Metric.ball_mem_nhds z₀ one_pos)
    (Eventually.of_forall fun z => aestronglyMeasurable_segalBargmannKernel_mul hf.aestronglyMeasurable z)
    (integrable_segalBargmannKernel_mul hf z₀)
    (by
      have hK : Continuous fun y : ℝ => -(z₀ - y) * segalBargmannKernel z₀ y := by
        unfold segalBargmannKernel; fun_prop
      exact hK.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable))
    (Eventually.of_forall fun y z hz => by
      obtain ⟨h1, h2⟩ := hmem z hz
      rw [norm_mul, Complex.norm_real, neg_mul, norm_neg, ← mul_assoc]
      have := norm_sub_mul_segalBargmannKernel_le h1 h2 y
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _))
    (hg.const_mul C)
    (Eventually.of_forall fun y z _ => (hasDerivAt_segalBargmannKernel z y).mul_const _)
  exact h.2.const_mul _

/-- **The Segal–Bargmann transform of `f ∈ L²` is entire.** -/
theorem differentiable_segalBargmann (hf : MemLp f 2 volume) : Differentiable ℂ (segalBargmann f) :=
  fun z => (hasDerivAt_segalBargmann hf z).differentiableAt

/-- **The Segal–Bargmann transform of a real function is intrinsic**: `U[f](z̄) = conj U[f](z)`. -/
theorem segalBargmann_conj (f : ℝ → ℝ) (z : ℂ) :
    segalBargmann f (conj z) = conj (segalBargmann f z) := by
  rw [segalBargmann, segalBargmann, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 2
  funext y
  rw [segalBargmannKernel_conj, map_mul, Complex.conj_ofReal]

/-- **On the real line `U[f]` is the heat semigroup**: `U[f](x) = e^{Δ/2} f(x)`. -/
theorem segalBargmann_ofReal (f : ℝ → ℝ) (x : ℝ) :
    segalBargmann f x = (heatSemigroup f x : ℂ) := by
  rw [segalBargmann, heatSemigroup, Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 2
  funext y
  rw [segalBargmannKernel_ofReal, Complex.ofReal_mul]

/-! ## Lemma 6.6: the heat semigroup commutes with `∂` -/

theorem heatSemigroup_eq_re (f : ℝ → ℝ) :
    heatSemigroup f = fun x : ℝ => (segalBargmann f x).re := by
  funext x
  rw [segalBargmann_ofReal, Complex.ofReal_re]

/-- `e^{Δ/2} f` is differentiable for `f ∈ L²`, with derivative
`(2π)^{−1/2} ∫ −(x − y) e^{−(x − y)²/2} f(y) dy`. -/
theorem hasDerivAt_heatSemigroup (hf : MemLp f 2 volume) (x : ℝ) :
    HasDerivAt (heatSemigroup f)
      (segalBargmannConst * ∫ y, -(x - y) * rexp (-((x - y) ^ 2) / 2) * f y) x := by
  rw [heatSemigroup_eq_re]
  have h := (hasDerivAt_segalBargmann hf (x : ℂ)).real_of_complex
  convert h using 1
  have hint : (fun y : ℝ => -((x : ℂ) - y) * segalBargmannKernel x y * f y) =
      fun y : ℝ => ((-(x - y) * rexp (-((x - y) ^ 2) / 2) * f y : ℝ) : ℂ) := by
    funext y
    rw [segalBargmannKernel_ofReal]
    push_cast
    ring
  rw [hint, integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-! ### Weak derivatives -/

/-- **`g` is a weak derivative of `f`**: `∫ f φ′ = −∫ g φ` for every smooth compactly supported `φ`. -/
def IsWeakDeriv (f g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∫ y, f y * deriv φ y = -∫ y, g y * φ y

theorem weakCutoff_bump_deriv_bound :
    ∃ C, ∀ y, ‖deriv (⟨1, 2, one_pos, one_lt_two⟩ : ContDiffBump (0 : ℝ)) y‖ ≤ C := by
  set χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  exact χ.hasCompactSupport.deriv.exists_bound_of_continuous
    ((χ.contDiff (n := 1)).continuous_deriv le_rfl)

/-- **Weak derivatives against smooth test functions with integrable products**: for `g` a weak
derivative of `f` and `v` smooth with `f v′`, `f v`, `g v` integrable, `∫ f v′ = −∫ g v`, by the
cutoffs `v(y) χ(y/(k + 1))`. -/
theorem IsWeakDeriv.integral_mul_deriv {f g v : ℝ → ℝ} (h : IsWeakDeriv f g)
    (hv : ContDiff ℝ ∞ v) (hfv' : Integrable fun y => f y * deriv v y)
    (hfv : Integrable fun y => f y * v y) (hgv : Integrable fun y => g y * v y) :
    ∫ y, f y * deriv v y = -∫ y, g y * v y := by
  set χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C, hC⟩ := weakCutoff_bump_deriv_bound
  set c : ℕ → ℝ := fun k => ((k : ℝ) + 1)⁻¹
  have hc0 : ∀ k, 0 < c k := fun k => by simp only [c]; positivity
  have hc1 : ∀ k, c k ≤ 1 := fun k => by
    simp only [c]; exact inv_le_one_of_one_le₀ (by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  have hct : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => by
    simp [c]
  have hχ1 : Continuous χ := χ.continuous
  have hχd : ∀ y, HasDerivAt χ (deriv χ y) y := fun y =>
    ((χ.contDiff (n := 1)).differentiable one_ne_zero y).hasDerivAt
  have hv1 : ∀ y, HasDerivAt v (deriv v y) y := fun y =>
    ((hv.of_le (by exact_mod_cast le_top) : ContDiff ℝ 1 v).differentiable one_ne_zero y).hasDerivAt
  -- the test functions `φₖ = v χ(c_k ·)`
  set φ : ℕ → ℝ → ℝ := fun k y => v y * χ (c k * y)
  have hdm : Continuous (deriv χ) := (χ.contDiff (n := 1)).continuous_deriv le_rfl
  have hm1 : ∀ k, AEStronglyMeasurable (fun y => χ (c k * y)) volume := fun k =>
    (hχ1.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hm2 : ∀ k, AEStronglyMeasurable (fun y => deriv χ (c k * y) * c k) volume := fun k =>
    ((hdm.comp (continuous_const.mul continuous_id)).mul continuous_const).aestronglyMeasurable
  have hb1 : ∀ k y, ‖χ (c k * y)‖ ≤ 1 := fun k y => by
    rw [Real.norm_of_nonneg χ.nonneg]; exact χ.le_one
  have hb2 : ∀ k y, ‖deriv χ (c k * y) * c k‖ ≤ C := fun k y => by
    rw [norm_mul, Real.norm_of_nonneg (hc0 k).le]
    calc ‖deriv χ (c k * y)‖ * c k ≤ C * 1 :=
          mul_le_mul (hC _) (hc1 k) (hc0 k).le ((norm_nonneg _).trans (hC 0))
      _ = C := mul_one C
  have hφd : ∀ k y, deriv (φ k) y = deriv v y * χ (c k * y) + v y * (deriv χ (c k * y) * c k) := by
    intro k y
    have h2 : HasDerivAt (fun y => c k * y) (c k) y := by
      simpa using (hasDerivAt_id y).const_mul (c k)
    have h1 : HasDerivAt (fun y => χ (c k * y)) (deriv χ (c k * y) * c k) y :=
      (hχd (c k * y)).comp y h2
    exact ((hv1 y).mul h1).deriv
  have hφs : ∀ k, ContDiff ℝ ∞ (φ k) := fun k =>
    hv.mul (χ.contDiff.comp (contDiff_const.mul contDiff_id))
  have hφc : ∀ k, HasCompactSupport (φ k) := fun k => by
    have : HasCompactSupport fun y : ℝ => χ (c k • y) := χ.hasCompactSupport.comp_smul (hc0 k).ne'
    simp only [smul_eq_mul] at this
    exact this.mul_left
  have i1 : ∀ k, Integrable fun y => f y * deriv v y * χ (c k * y) := fun k =>
    hfv'.mul_bdd (hm1 k) (Eventually.of_forall (hb1 k))
  have i2 : ∀ k, Integrable fun y => f y * v y * (deriv χ (c k * y) * c k) := fun k =>
    hfv.mul_bdd (hm2 k) (Eventually.of_forall (hb2 k))
  have hk : ∀ k, (∫ y, f y * deriv v y * χ (c k * y)) + ∫ y, f y * v y * (deriv χ (c k * y) * c k) =
      -∫ y, g y * v y * χ (c k * y) := by
    intro k
    have hw := h (φ k) (hφs k) (hφc k)
    simp only [hφd, φ] at hw
    rw [← integral_add (i1 k) (i2 k)]
    convert hw using 2
    · funext y; ring
    · congr 1; funext y; ring
  have hχ0 : χ 0 = 1 := χ.one_of_mem_closedBall (by simp [χ])
  have hpt : ∀ y, Tendsto (fun k => χ (c k * y)) atTop (𝓝 1) := fun y => by
    have : Tendsto (fun k => c k * y) atTop (𝓝 0) := by simpa using hct.mul_const y
    have h3 := (hχ1.tendsto 0).comp this
    rw [hχ0] at h3
    exact h3
  have hpt2 : ∀ y, Tendsto (fun k => deriv χ (c k * y) * c k) atTop (𝓝 0) := fun y => by
    refine squeeze_zero_norm (fun k => ?_) (by simpa using hct.const_mul C)
    rw [norm_mul, Real.norm_of_nonneg (hc0 k).le]
    exact mul_le_mul_of_nonneg_right (hC _) (hc0 k).le
  have L1 : Tendsto (fun k => ∫ y, f y * deriv v y * χ (c k * y)) atTop (𝓝 (∫ y, f y * deriv v y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖f y * deriv v y‖)
      (fun k => (i1 k).aestronglyMeasurable) hfv'.norm (fun k => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => by simpa using (hpt y).const_mul (f y * deriv v y))
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb1 k y)
  have L2 : Tendsto (fun k => ∫ y, f y * v y * (deriv χ (c k * y) * c k)) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun y => ‖f y * v y‖ * C)
      (fun k => (i2 k).aestronglyMeasurable) (hfv.norm.mul_const C)
      (fun k => Eventually.of_forall fun y => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb2 k y) (norm_nonneg _))
      (Eventually.of_forall fun y => by simpa using (hpt2 y).const_mul (f y * v y))
    simpa using this
  have L3 : Tendsto (fun k => ∫ y, g y * v y * χ (c k * y)) atTop (𝓝 (∫ y, g y * v y)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => ‖g y * v y‖)
      (fun k => (hgv.mul_bdd (hm1 k) (Eventually.of_forall (hb1 k))).aestronglyMeasurable) hgv.norm
      (fun k => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => by simpa using (hpt y).const_mul (g y * v y))
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb1 k y)
  have hlim := L1.add L2
  rw [add_zero] at hlim
  simp only [hk] at hlim
  exact tendsto_nhds_unique hlim L3.neg

/-- **Lemma 6.6 with weak derivatives** [DDG23, p. 20]: `∂ e^{Δ/2} f = e^{Δ/2} g` for `f, g ∈ L²`
with `g` a weak derivative of `f`, the Gaussian `e^{−(x − y)²/2}` a test function by
`IsWeakDeriv.integral_mul_deriv`. -/
theorem hasDerivAt_heatSemigroup_of_isWeakDeriv {f' : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hf' : MemLp f' 2 volume) (hw : IsWeakDeriv f f') (x : ℝ) :
    HasDerivAt (heatSemigroup f) (heatSemigroup f' x) x := by
  convert hasDerivAt_heatSemigroup hf x using 1
  set v : ℝ → ℝ := fun y => rexp (-((x - y) ^ 2) / 2)
  set v' : ℝ → ℝ := fun y => (x - y) * rexp (-((x - y) ^ 2) / 2)
  have hv : ∀ y, HasDerivAt v (v' y) y := fun y => by
    have h0 : HasDerivAt (fun y : ℝ => x - y) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub x
    have h2 : HasDerivAt (fun y : ℝ => (x - y) ^ 2) (-(2 * (x - y))) y :=
      (h0.pow 2).congr_deriv (by norm_num)
    have h1 : HasDerivAt (fun y : ℝ => -((x - y) ^ 2) / 2) (x - y) y :=
      (h2.neg.div_const 2).congr_deriv (by ring)
    exact h1.exp.congr_deriv (by simp only [v']; ring)
  have hvL : MemLp v 2 volume := by
    refine (memLp_two_exp_neg_mul_sq_sub (c := 1 / 2) (by norm_num) x).congr_norm
      (by simp only [v]; fun_prop) (Eventually.of_forall fun y => ?_)
    simp only [v]
    congr 2
    ring
  have hv'm : AEStronglyMeasurable v' volume := by
    simp only [v']; exact (by fun_prop : Continuous _).aestronglyMeasurable
  have hv'b : ∀ y, ‖v' y‖ ≤ rexp (-(1 / 4) * (y - x) ^ 2) := fun y => by
    simp only [v', norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h := abs_mul_exp_neg_sq_div_four_le (x - y)
    have hsplit : rexp (-((x - y) ^ 2) / 2) = rexp (-((x - y) ^ 2) / 4) * rexp (-((x - y) ^ 2) / 4) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit, ← mul_assoc]
    calc |x - y| * rexp (-((x - y) ^ 2) / 4) * rexp (-((x - y) ^ 2) / 4)
        ≤ 1 * rexp (-((x - y) ^ 2) / 4) :=
          mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
      _ = rexp (-(1 / 4) * (y - x) ^ 2) := by rw [one_mul]; congr 1; ring
  have hfv' : Integrable (f * v') volume := by
    have hg := hf.norm.integrable_mul (memLp_two_exp_neg_mul_sq_sub (c := 1 / 4) (by norm_num) x)
    refine hg.mono' (hf.aestronglyMeasurable.mul hv'm) (Eventually.of_forall fun y => ?_)
    rw [Pi.mul_apply, Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hv'b y) (norm_nonneg _)
  have hdv : deriv v = v' := funext fun y => (hv y).deriv
  have hvs : ContDiff ℝ ∞ v := by simp only [v]; fun_prop
  have hibp : ∫ y, f y * v' y = -∫ y, f' y * v y := by
    rw [← hdv]
    exact hw.integral_mul_deriv hvs (by rw [hdv]; exact hfv') (hf.integrable_mul hvL)
      (hf'.integrable_mul hvL)
  rw [heatSemigroup]
  congr 1
  have e1 : ∫ y, -(x - y) * rexp (-((x - y) ^ 2) / 2) * f y = -∫ y, f y * v' y := by
    rw [← integral_neg]
    congr 1; funext y; simp only [v']; ring
  have e2 : ∫ y, rexp (-((x - y) ^ 2) / 2) * f' y = ∫ y, f' y * v y := by
    congr 1; funext y; simp only [v]; ring
  rw [e1, e2, hibp, neg_neg]

/-- A classical derivative in `L²` is a weak derivative. -/
theorem isWeakDeriv_of_hasDerivAt {f' : ℝ → ℝ} (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume)
    (hd : ∀ y, HasDerivAt f (f' y) y) : IsWeakDeriv f f' := by
  intro φ hφ hφc
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdφ : Continuous (deriv φ) := hφ1.continuous_deriv le_rfl
  have hL1 : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hL2 : MemLp (deriv φ) 2 volume := hdφ.memLp_of_hasCompactSupport hφc.deriv
  exact integral_mul_deriv_eq_deriv_mul_of_integrable (u := f) (v := φ) (u' := f') (v' := deriv φ)
    (fun y _ => hd y) (fun y _ => (hφ1.differentiable one_ne_zero y).hasDerivAt)
    (hf.integrable_mul hL2) (hf'.integrable_mul hL1) (hf.integrable_mul hL1)

/-- **Lemma 6.6** [DDG23, p. 20]: `∂ e^{Δ/2} f = e^{Δ/2} ∂f` for `f` differentiable with `f`,
`f′ ∈ L²`. -/
theorem hasDerivAt_heatSemigroup_eq {f' : ℝ → ℝ} (hf : MemLp f 2 volume) (hf' : MemLp f' 2 volume)
    (hd : ∀ y, HasDerivAt f (f' y) y) (x : ℝ) :
    HasDerivAt (heatSemigroup f) (heatSemigroup f' x) x :=
  hasDerivAt_heatSemigroup_of_isWeakDeriv hf hf' (isWeakDeriv_of_hasDerivAt hf hf' hd) x

/-- **Lemma 6.6, iterated**: `∂ʲ e^{Δ/2} f = e^{Δ/2} ∂ʲ f` for `f` of class `Cᵏ` with
`f, …, f⁽ᵏ⁾ ∈ L²`, `j ≤ k`. -/
theorem iteratedDeriv_heatSemigroup {k : ℕ} (hf : ContDiff ℝ k f)
    (hL : ∀ j ≤ k, MemLp (iteratedDeriv j f) 2 volume) {j : ℕ} (hj : j ≤ k) :
    iteratedDeriv j (heatSemigroup f) = heatSemigroup (iteratedDeriv j f) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext x
    refine (hasDerivAt_heatSemigroup_eq (hL j (by omega)) (hL (j + 1) hj) (fun y => ?_) x).deriv
    rw [iteratedDeriv_succ]
    exact ((hf.differentiable_iteratedDeriv j (by exact_mod_cast (show j < k by omega))) y).hasDerivAt

/-- **Lemma 6.6 on `W^{k,2}`, iterated** [DDG23, p. 20]: for `F₀, …, F_k ∈ L²` with `F_{j+1}` a weak
derivative of `F_j`, `∂ʲ e^{Δ/2} F₀ = e^{Δ/2} F_j`, `j ≤ k`. -/
theorem iteratedDeriv_heatSemigroup_of_isWeakDeriv {F : ℕ → ℝ → ℝ} {k : ℕ}
    (hw : ∀ j < k, IsWeakDeriv (F j) (F (j + 1))) (hL : ∀ j ≤ k, MemLp (F j) 2 volume) {j : ℕ}
    (hj : j ≤ k) : iteratedDeriv j (heatSemigroup (F 0)) = heatSemigroup (F j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext x
    exact (hasDerivAt_heatSemigroup_of_isWeakDeriv (hL j (by omega)) (hL (j + 1) hj)
      (hw j (by omega)) x).deriv

/-! ## The heat equation -/

/-- **The heat kernel** `ρ(t, x) = (2πt)^{−1/2} e^{−x²/(2t)}` [DDG23, (6.2), p. 17]. -/
def heatKernel (t x : ℝ) : ℝ := (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * rexp (-(x ^ 2) / (2 * t))

theorem hasDerivAt_heatKernel_x (t x : ℝ) :
    HasDerivAt (heatKernel t) (-(x / t) * heatKernel t x) x := by
  have h : HasDerivAt (fun x : ℝ => -(x ^ 2) / (2 * t)) (-(x / t)) x :=
    ((hasDerivAt_pow 2 x).neg.div_const (2 * t)).congr_deriv (by push_cast; ring)
  exact (h.exp.const_mul ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)))).congr_deriv
    (by simp only [heatKernel]; ring)

theorem hasDerivAt_heatKernel_x' (t x : ℝ) :
    HasDerivAt (fun x => -(x / t) * heatKernel t x)
      ((x ^ 2 / t ^ 2 - 1 / t) * heatKernel t x) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x / t)) (-(1 / t)) x :=
    ((hasDerivAt_id x).div_const t).neg.congr_deriv (by simp)
  exact (h1.mul (hasDerivAt_heatKernel_x t x)).congr_deriv (by ring)

theorem hasDerivAt_heatKernel_t {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatKernel s x) ((x ^ 2 / t ^ 2 - 1 / t) / 2 * heatKernel t x) t := by
  have hr : HasDerivAt (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) ((-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ) - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have he : HasDerivAt (fun s : ℝ => -(x ^ 2) / (2 * s)) (x ^ 2 / (2 * t ^ 2)) t := by
    have := (((hasDerivAt_id t).const_mul 2).inv (by positivity : (2 : ℝ) * t ≠ 0)).const_mul
      (-(x ^ 2))
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    · simp only [id]; field_simp
    · simp only [Pi.inv_apply, id]; ring
  have hrt : t ^ (-(1 / 2 : ℝ) - 1) = t ^ (-(1 / 2 : ℝ)) / t := by
    rw [Real.rpow_sub ht, Real.rpow_one]
  have := ((hr.const_mul (√(2 * π))⁻¹).mul he.exp)
  refine this.congr_deriv ?_
  rw [hrt]
  simp only [heatKernel]
  field_simp
  ring

theorem heatKernel_nonneg (t x : ℝ) (ht : 0 ≤ t) : 0 ≤ heatKernel t x := by
  unfold heatKernel; have := Real.rpow_nonneg ht (-(1 / 2 : ℝ)); positivity

/-- `(1 + u²) ρ(t, u) ≤ C e^{−u²/(4b)}` for `0 < a ≤ t ≤ b`. -/
theorem one_add_sq_mul_heatKernel_le {a b t : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b) (u : ℝ) :
    (1 + u ^ 2) * heatKernel t u ≤
      (√(2 * π))⁻¹ * a ^ (-(1 / 2 : ℝ)) * (1 + 4 * b) * rexp (-(u ^ 2) / (4 * b)) := by
  have ht : 0 < t := ha.trans_le hat
  have hb : 0 < b := ht.trans_le htb
  have hc : 0 ≤ (√(2 * π))⁻¹ := by positivity
  have h1 : t ^ (-(1 / 2 : ℝ)) ≤ a ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha hat (by norm_num)
  have h2 : rexp (-(u ^ 2) / (2 * t)) ≤ rexp (-(u ^ 2) / (2 * b)) := by
    rw [Real.exp_le_exp, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg u]
  have h3 : rexp (-(u ^ 2) / (2 * b)) = rexp (-(u ^ 2) / (4 * b)) * rexp (-(u ^ 2) / (4 * b)) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h4 : (1 + u ^ 2) * rexp (-(u ^ 2) / (4 * b)) ≤ 1 + 4 * b := by
    have hx := Real.add_one_le_exp (u ^ 2 / (4 * b))
    have he : rexp (u ^ 2 / (4 * b)) * rexp (-(u ^ 2) / (4 * b)) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hpos := Real.exp_pos (-(u ^ 2) / (4 * b))
    have hle1 : rexp (-(u ^ 2) / (4 * b)) ≤ 1 := Real.exp_le_one_iff.2 (by
      apply div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) (by positivity))
    have hu : u ^ 2 * rexp (-(u ^ 2) / (4 * b)) ≤ 4 * b := by
      have : u ^ 2 / (4 * b) * rexp (-(u ^ 2) / (4 * b)) ≤ 1 := by
        calc u ^ 2 / (4 * b) * rexp (-(u ^ 2) / (4 * b))
            ≤ (u ^ 2 / (4 * b) + 1) * rexp (-(u ^ 2) / (4 * b)) := by nlinarith
          _ ≤ rexp (u ^ 2 / (4 * b)) * rexp (-(u ^ 2) / (4 * b)) :=
            mul_le_mul_of_nonneg_right hx hpos.le
          _ = 1 := he
      have h4b : (0 : ℝ) < 4 * b := by positivity
      rw [div_mul_eq_mul_div, div_le_one h4b] at this
      exact this
    nlinarith
  calc (1 + u ^ 2) * heatKernel t u
      = (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * ((1 + u ^ 2) * rexp (-(u ^ 2) / (2 * t))) := by
        simp only [heatKernel]; ring
    _ ≤ (√(2 * π))⁻¹ * a ^ (-(1 / 2 : ℝ)) * ((1 + u ^ 2) * rexp (-(u ^ 2) / (2 * b))) := by
        gcongr
    _ = (√(2 * π))⁻¹ * a ^ (-(1 / 2 : ℝ)) * ((1 + u ^ 2) * rexp (-(u ^ 2) / (4 * b))) *
          rexp (-(u ^ 2) / (4 * b)) := by rw [h3]; ring
    _ ≤ (√(2 * π))⁻¹ * a ^ (-(1 / 2 : ℝ)) * (1 + 4 * b) * rexp (-(u ^ 2) / (4 * b)) := by
        gcongr

/-- For `|x − x₀| ≤ 1`: `e^{−(x − y)²/(4b)} ≤ e^{1/(4b)} e^{−(y − x₀)²/(8b)}`. -/
theorem exp_neg_sq_sub_le {b x x₀ : ℝ} (hb : 0 < b) (hx : |x - x₀| ≤ 1) (y : ℝ) :
    rexp (-((x - y) ^ 2) / (4 * b)) ≤ rexp (1 / (4 * b)) * rexp (-(1 / (8 * b)) * (y - x₀) ^ 2) := by
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : (x - x₀) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x - x₀)]
  have key : (y - x₀) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 := by
    nlinarith [sq_nonneg ((x - y) + (x - x₀)), sq_nonneg ((y - x) - (x - x₀))]
  have hd : 1 / (4 * b) + -(1 / (8 * b)) * (y - x₀) ^ 2 - -((x - y) ^ 2) / (4 * b) =
      (2 * (x - y) ^ 2 + 2 - (y - x₀) ^ 2) / (8 * b) := by field_simp; ring
  have : 0 ≤ (2 * (x - y) ^ 2 + 2 - (y - x₀) ^ 2) / (8 * b) :=
    div_nonneg (by linarith) (by positivity)
  linarith

/-- **The solution of the heat equation** [DDG23, (6.1)–(6.2), p. 17]:
`u(t, x) = ∫ ρ(t, x − y) φ(y) dy`. -/
def heatSolution (φ : ℝ → ℝ) (t x : ℝ) : ℝ := ∫ y, heatKernel t (x - y) * φ y

section HeatEquation

variable {φ : ℝ → ℝ}

/-- The common dominating function. -/
theorem norm_mul_heatKernel_mul_le {a b t x x₀ L c : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (hx : |x - x₀| ≤ 1) (hL : 0 ≤ L) (y : ℝ) (hc : |c| ≤ L * (1 + (x - y) ^ 2)) :
    ‖c * heatKernel t (x - y) * φ y‖ ≤
      L * ((√(2 * π))⁻¹ * a ^ (-(1 / 2 : ℝ)) * (1 + 4 * b) * rexp (1 / (4 * b))) *
        (rexp (-(1 / (8 * b)) * (y - x₀) ^ 2) * ‖φ y‖) := by
  have ht : 0 < t := ha.trans_le hat
  have hb : 0 < b := ht.trans_le htb
  have hK := one_add_sq_mul_heatKernel_le ha hat htb (x - y)
  have hE := exp_neg_sq_sub_le hb hx y
  have hK0 := heatKernel_nonneg t (x - y) ht.le
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hK0]
  have hC : 0 ≤ (√(2 * π))⁻¹ * a ^ (-(1 / 2 : ℝ)) * (1 + 4 * b) := by
    have := Real.rpow_nonneg ha.le (-(1 / 2 : ℝ)); positivity
  calc |c| * heatKernel t (x - y) * ‖φ y‖ ≤ L * ((1 + (x - y) ^ 2) * heatKernel t (x - y)) * ‖φ y‖ := by
        rw [← mul_assoc]; gcongr
    _ ≤ L * ((√(2 * π))⁻¹ * a ^ (-(1 / 2 : ℝ)) * (1 + 4 * b) * rexp (-((x - y) ^ 2) / (4 * b))) *
          ‖φ y‖ := by gcongr
    _ ≤ L * ((√(2 * π))⁻¹ * a ^ (-(1 / 2 : ℝ)) * (1 + 4 * b) *
          (rexp (1 / (4 * b)) * rexp (-(1 / (8 * b)) * (y - x₀) ^ 2))) * ‖φ y‖ := by gcongr
    _ = _ := by ring

theorem integrable_gaussian_mul_norm (hφ : MemLp φ 2 volume) {b : ℝ} (hb : 0 < b) (x₀ : ℝ) :
    Integrable fun y => rexp (-(1 / (8 * b)) * (y - x₀) ^ 2) * ‖φ y‖ :=
  (memLp_two_exp_neg_mul_sq_sub (c := 1 / (8 * b)) (by positivity) x₀).integrable_mul hφ.norm

theorem continuous_heatKernel_sub (t x : ℝ) : Continuous fun y => heatKernel t (x - y) := by
  unfold heatKernel; fun_prop

theorem abs_le_one_add_sq (u : ℝ) : |u| ≤ 1 + u ^ 2 := by
  nlinarith [sq_nonneg (|u| - 1), sq_abs u, abs_nonneg u]

theorem integrable_mul_heatKernel_mul (hφ : MemLp φ 2 volume) {t x : ℝ} (ht : 0 < t) {c : ℝ → ℝ}
    (hcc : Continuous c) {L : ℝ} (hL : 0 ≤ L) (hc : ∀ y, |c y| ≤ L * (1 + (x - y) ^ 2)) :
    Integrable fun y => c y * heatKernel t (x - y) * φ y := by
  refine ((integrable_gaussian_mul_norm hφ ht x).const_mul
    (L * ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * (1 + 4 * t) * rexp (1 / (4 * t))))).mono'
    ((hcc.mul (continuous_heatKernel_sub t x)).aestronglyMeasurable.mul hφ.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  exact norm_mul_heatKernel_mul_le ht le_rfl le_rfl (by simp) hL y (hc y)

/-- `∂ₓ u(t, x) = ∫ −((x − y)/t) ρ(t, x − y) φ(y) dy`, `t > 0`. -/
theorem hasDerivAt_heatSolution_x (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    HasDerivAt (heatSolution φ t) (∫ y, -((x₀ - y) / t) * heatKernel t (x₀ - y) * φ y) x₀ := by
  have hL : 0 ≤ 1 / t := by positivity
  have hb := fun (x y : ℝ) => (abs_le_one_add_sq (x - y))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x y => heatKernel t (x - y) * φ y)
    (F' := fun x y => -((x - y) / t) * heatKernel t (x - y) * φ y) (x₀ := x₀)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => ((continuous_heatKernel_sub t x).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable))
    ?_ ?_ (Eventually.of_forall fun y x hx => ?_)
    ((integrable_gaussian_mul_norm hφ ht x₀).const_mul
      (1 / t * ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * (1 + 4 * t) * rexp (1 / (4 * t)))))
    (Eventually.of_forall fun y x _ => ?_)).2
  · have := integrable_mul_heatKernel_mul hφ ht (c := fun _ => 1) continuous_const zero_le_one
      (x := x₀) (fun y => by simp; nlinarith [sq_nonneg (x₀ - y)])
    simpa using this
  · exact ((((continuous_const.sub continuous_id).div_const t).neg.mul
      (continuous_heatKernel_sub t x₀))).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  · have hx' : |x - x₀| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx; exact hx.le
    refine norm_mul_heatKernel_mul_le ht le_rfl le_rfl hx' hL y ?_
    rw [abs_neg, abs_div, abs_of_pos ht, div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_left (hb x y) (by positivity)
  · have h1 : HasDerivAt (fun x => heatKernel t (x - y)) (-((x - y) / t) * heatKernel t (x - y)) x := by
      have := (hasDerivAt_heatKernel_x t (x - y)).comp x ((hasDerivAt_id x).sub_const y)
      exact this.congr_deriv (by simp)
    exact h1.mul_const (φ y)

theorem abs_sq_div_sub_le {t : ℝ} (ht : 0 < t) (u : ℝ) :
    |u ^ 2 / t ^ 2 - 1 / t| ≤ (1 / t ^ 2 + 1 / t) * (1 + u ^ 2) := by
  have h1 : 0 ≤ u ^ 2 / t ^ 2 := by positivity
  have h2 : 0 ≤ 1 / t := by positivity
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg u, mul_nonneg h2 (sq_nonneg u), div_nonneg (zero_le_one) (sq_nonneg t)]
  · have : u ^ 2 / t ^ 2 = 1 / t ^ 2 * u ^ 2 := by ring
    nlinarith [sq_nonneg u, mul_nonneg h2 (sq_nonneg u), div_nonneg (zero_le_one) (sq_nonneg t)]

/-- `∂ₓ² u(t, x) = ∫ ((x − y)²/t² − 1/t) ρ(t, x − y) φ(y) dy`, `t > 0`. -/
theorem hasDerivAt_deriv_heatSolution_x (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) (x₀ : ℝ) :
    HasDerivAt (deriv (heatSolution φ t))
      (∫ y, ((x₀ - y) ^ 2 / t ^ 2 - 1 / t) * heatKernel t (x₀ - y) * φ y) x₀ := by
  have hd : deriv (heatSolution φ t) =
      fun x => ∫ y, -((x - y) / t) * heatKernel t (x - y) * φ y :=
    funext fun x => (hasDerivAt_heatSolution_x hφ ht x).deriv
  rw [hd]
  have hL : 0 ≤ 1 / t ^ 2 + 1 / t := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => -((x - y) / t) * heatKernel t (x - y) * φ y)
    (F' := fun x y => ((x - y) ^ 2 / t ^ 2 - 1 / t) * heatKernel t (x - y) * φ y) (x₀ := x₀)
    (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x => (((((continuous_const.sub continuous_id).div_const t).neg.mul
      (continuous_heatKernel_sub t x))).aestronglyMeasurable.mul hφ.aestronglyMeasurable))
    ?_ ?_ (Eventually.of_forall fun y x hx => ?_)
    ((integrable_gaussian_mul_norm hφ ht x₀).const_mul
      ((1 / t ^ 2 + 1 / t) * ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * (1 + 4 * t) * rexp (1 / (4 * t)))))
    (Eventually.of_forall fun y x _ => ?_)).2
  · refine integrable_mul_heatKernel_mul hφ ht (c := fun y => -((x₀ - y) / t))
      ((continuous_const.sub continuous_id).div_const t).neg (by positivity : (0 : ℝ) ≤ 1 / t)
      (fun y => ?_)
    rw [abs_neg, abs_div, abs_of_pos ht, div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_left (abs_le_one_add_sq _) (by positivity)
  · exact (((((continuous_const.sub continuous_id).pow 2).div_const _).sub continuous_const).mul
      (continuous_heatKernel_sub t x₀)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  · have hx' : |x - x₀| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hx; exact hx.le
    exact norm_mul_heatKernel_mul_le ht le_rfl le_rfl hx' hL y (abs_sq_div_sub_le ht _)
  · have := (hasDerivAt_heatKernel_x' t (x - y)).comp x ((hasDerivAt_id x).sub_const y)
    exact (this.congr_deriv (by simp)).mul_const (φ y)

/-- `∂ₜ u(t, x) = ∫ ½((x − y)²/t² − 1/t) ρ(t, x − y) φ(y) dy`, `t > 0`. -/
theorem hasDerivAt_heatSolution_t (hφ : MemLp φ 2 volume) {t₀ : ℝ} (ht₀ : 0 < t₀) (x : ℝ) :
    HasDerivAt (fun t => heatSolution φ t x)
      (∫ y, ((x - y) ^ 2 / t₀ ^ 2 - 1 / t₀) / 2 * heatKernel t₀ (x - y) * φ y) t₀ := by
  set a := t₀ / 2
  have ha : 0 < a := by positivity
  have hb : 0 < 2 * t₀ := by positivity
  set L := (1 / a ^ 2 + 1 / a) / 2
  have hL : 0 ≤ L := by positivity
  have hball : ∀ t ∈ Metric.ball t₀ a, a ≤ t ∧ t ≤ 2 * t₀ := fun t ht => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    have haa : a = t₀ / 2 := rfl
    constructor <;> linarith [ht.1, ht.2]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => heatKernel t (x - y) * φ y)
    (F' := fun t y => ((x - y) ^ 2 / t ^ 2 - 1 / t) / 2 * heatKernel t (x - y) * φ y) (x₀ := t₀)
    (Metric.ball_mem_nhds t₀ ha)
    (Eventually.of_forall fun t => ((continuous_heatKernel_sub t x).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable))
    ?_ ?_ (Eventually.of_forall fun y t htb => ?_)
    ((integrable_gaussian_mul_norm hφ hb x).const_mul
      (L * ((√(2 * π))⁻¹ * a ^ (-(1 / 2 : ℝ)) * (1 + 4 * (2 * t₀)) * rexp (1 / (4 * (2 * t₀))))))
    (Eventually.of_forall fun y t htb => ?_)).2
  · have := integrable_mul_heatKernel_mul hφ ht₀ (c := fun _ => 1) continuous_const zero_le_one
      (x := x) (fun y => by simp; nlinarith [sq_nonneg (x - y)])
    simpa using this
  · exact ((((((continuous_const.sub continuous_id).pow 2).div_const _).sub continuous_const).div_const
      2).mul (continuous_heatKernel_sub t₀ x)).aestronglyMeasurable.mul hφ.aestronglyMeasurable
  · obtain ⟨hat, htb'⟩ := hball t htb
    have ht : 0 < t := ha.trans_le hat
    refine norm_mul_heatKernel_mul_le ha hat htb' (by simp) hL y ?_
    rw [abs_div, abs_two]
    have h := abs_sq_div_sub_le ht (x - y)
    have h1 : 1 / t ≤ 1 / a := one_div_le_one_div_of_le ha hat
    have h2 : 1 / t ^ 2 ≤ 1 / a ^ 2 := one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ ha.le hat 2)
    have hu : 0 ≤ 1 + (x - y) ^ 2 := by positivity
    calc |(x - y) ^ 2 / t ^ 2 - 1 / t| / 2 ≤ (1 / t ^ 2 + 1 / t) * (1 + (x - y) ^ 2) / 2 := by
          gcongr
      _ ≤ (1 / a ^ 2 + 1 / a) * (1 + (x - y) ^ 2) / 2 := by gcongr
      _ = L * (1 + (x - y) ^ 2) := by simp only [L]; ring
  · obtain ⟨hat, _⟩ := hball t htb
    exact (hasDerivAt_heatKernel_t (ha.trans_le hat) (x - y)).mul_const (φ y)

/-- **`u` solves the heat equation** [DDG23, (6.1)–(6.2), p. 17]: for `φ ∈ L²(ℝ)` and `t > 0`,
`∂ₜ u(t, x) = ½ ∂ₓ² u(t, x)`, `u(t, x) = ∫ ρ(t, x − y) φ(y) dy`. -/
theorem heatSolution_heat_equation (hφ : MemLp φ 2 volume) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => heatSolution φ s x) ((1 / 2) * deriv (deriv (heatSolution φ t)) x) t := by
  rw [(hasDerivAt_deriv_heatSolution_x hφ ht x).deriv, ← integral_const_mul]
  refine (hasDerivAt_heatSolution_t hφ ht x).congr_deriv ?_
  congr 1; funext y; ring

/-- At `t = 1` the solution is the heat semigroup: `u(1, ·) = e^{Δ/2} φ`. -/
theorem heatSolution_one (φ : ℝ → ℝ) : heatSolution φ 1 = heatSemigroup φ := by
  funext x
  simp only [heatSolution, heatSemigroup, heatKernel, Real.one_rpow, mul_one]
  rw [← integral_const_mul]
  congr 1; funext y
  rw [segalBargmannConst, mul_assoc]

/-! ### The initial condition -/

/-- `∫ e^{−b u²} = √(π/b)`, shifted. -/
theorem integral_exp_neg_mul_sq_sub (b x : ℝ) :
    ∫ y, rexp (-b * (x - y) ^ 2) = √(π / b) := by
  rw [integral_sub_left_eq_self (fun u : ℝ => rexp (-b * u ^ 2)) (μ := volume) x, integral_gaussian]

theorem integrable_exp_neg_mul_sq_sub {b : ℝ} (hb : 0 < b) (x : ℝ) :
    Integrable fun y => rexp (-b * (x - y) ^ 2) := by
  have := (integrable_exp_neg_mul_sq hb).comp_sub_left x
  exact this

/-- **The heat kernel has mass one**: `∫ ρ(t, x − y) dy = 1`, `t > 0`. -/
theorem integral_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) : ∫ y, heatKernel t (x - y) = 1 := by
  have hk : ∀ y, heatKernel t (x - y) =
      (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * rexp (-(1 / (2 * t)) * (x - y) ^ 2) := fun y => by
    simp only [heatKernel]; congr 2; ring
  simp_rw [hk]
  rw [integral_const_mul, integral_exp_neg_mul_sq_sub]
  rw [show π / (1 / (2 * t)) = 2 * π * t by field_simp,
    Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π by positivity) t, Real.sqrt_eq_rpow t]
  have h2 : (0 : ℝ) < √(2 * π) := by positivity
  have h3 : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by
    rw [← Real.rpow_add ht]; norm_num
  calc (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * (√(2 * π) * t ^ (1 / 2 : ℝ))
      = ((√(2 * π))⁻¹ * √(2 * π)) * (t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by ring
    _ = 1 := by rw [inv_mul_cancel₀ h2.ne', h3, one_mul]

/-- `e^{−c/t} (A t^{−1/2} + C) → 0` as `t → 0⁺`, `c > 0`. -/
theorem tendsto_exp_neg_div_mul (c A C : ℝ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => rexp (-c / t) * (A * t ^ (-(1 / 2 : ℝ)) + C)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => s ^ (1 / 2 : ℝ) * rexp (-c * s)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ c hc
  have h0 : Tendsto (fun s : ℝ => s ^ (0 : ℝ) * rexp (-c * s)) atTop (𝓝 0) :=
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero _ c hc
  have h1' := (h1.comp tendsto_inv_nhdsGT_zero).const_mul A
  have h0' := (h0.comp tendsto_inv_nhdsGT_zero).const_mul C
  have := h1'.add h0'
  rw [mul_zero, mul_zero, add_zero] at this
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, Real.rpow_zero, one_mul]
  rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
  have : -c * t⁻¹ = -c / t := by ring
  rw [this]; ring

/-- The comparison Gaussian `G(t, u) = (2π)^{−1/2} t^{−1/2} e^{−u²/(4t)}`. -/
def heatComparison (t u : ℝ) : ℝ := (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * rexp (-(1 / (4 * t)) * u ^ 2)

theorem heatKernel_le_of_le_abs {t δ u : ℝ} (ht : 0 < t) (hδ : δ ≤ |u|) (hδ0 : 0 ≤ δ) :
    heatKernel t u ≤ rexp (-(δ ^ 2) / (4 * t)) * heatComparison t u := by
  have hu : δ ^ 2 ≤ u ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ hδ0 hδ 2
  have hc : 0 ≤ (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
    have := Real.rpow_nonneg ht.le (-(1 / 2 : ℝ)); positivity
  have he : rexp (-(u ^ 2) / (2 * t)) ≤ rexp (-(δ ^ 2) / (4 * t)) * rexp (-(1 / (4 * t)) * u ^ 2) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : -(u ^ 2) / (2 * t) - (-(δ ^ 2) / (4 * t) + -(1 / (4 * t)) * u ^ 2) =
        (δ ^ 2 - u ^ 2) / (4 * t) := by field_simp; ring
    have h2 : (δ ^ 2 - u ^ 2) / (4 * t) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    linarith
  simp only [heatKernel, heatComparison]
  calc (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * rexp (-(u ^ 2) / (2 * t))
      ≤ (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * (rexp (-(δ ^ 2) / (4 * t)) * rexp (-(1 / (4 * t)) * u ^ 2)) :=
        mul_le_mul_of_nonneg_left he hc
    _ = _ := by ring

theorem integral_heatComparison_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y, heatComparison t (x - y) = √2 := by
  simp only [heatComparison]
  rw [integral_const_mul, integral_exp_neg_mul_sq_sub,
    show π / (1 / (4 * t)) = 2 * (2 * π * t) by field_simp; ring,
    Real.sqrt_mul (show (0 : ℝ) ≤ 2 by norm_num) (2 * π * t),
    Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π by positivity) t, Real.sqrt_eq_rpow t]
  have h2 : (0 : ℝ) < √(2 * π) := by positivity
  have h3 : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add ht]; norm_num
  calc (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * (√2 * (√(2 * π) * t ^ (1 / 2 : ℝ)))
      = √2 * ((√(2 * π))⁻¹ * √(2 * π)) * (t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by ring
    _ = √2 := by rw [inv_mul_cancel₀ h2.ne', h3]; ring

theorem integral_heatComparison_sq_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∫ y, heatComparison t (x - y) ^ 2 = (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) := by
  have hk : ∀ y, heatComparison t (x - y) ^ 2 =
      ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ))) ^ 2 * rexp (-(1 / (2 * t)) * (x - y) ^ 2) := fun y => by
    simp only [heatComparison]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; field_simp; ring
  simp_rw [hk]
  rw [integral_const_mul, integral_exp_neg_mul_sq_sub,
    show π / (1 / (2 * t)) = 2 * π * t by field_simp,
    Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π by positivity) t, Real.sqrt_eq_rpow t]
  have h2 : (0 : ℝ) < √(2 * π) := by positivity
  have h3 : t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) = 1 := by rw [← Real.rpow_add ht]; norm_num
  calc ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ))) ^ 2 * (√(2 * π) * t ^ (1 / 2 : ℝ))
      = (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * ((√(2 * π))⁻¹ * √(2 * π)) *
          (t ^ (-(1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ)) := by ring
    _ = _ := by rw [inv_mul_cancel₀ h2.ne', h3]; ring

theorem integrable_heatComparison_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable fun y => heatComparison t (x - y) := by
  simp only [heatComparison]
  exact (integrable_exp_neg_mul_sq_sub (by positivity) x).const_mul _

theorem integrable_heatComparison_sq_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable fun y => heatComparison t (x - y) ^ 2 := by
  have hk : ∀ y, heatComparison t (x - y) ^ 2 =
      ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ))) ^ 2 * rexp (-(1 / (2 * t)) * (x - y) ^ 2) := fun y => by
    simp only [heatComparison]; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; field_simp; ring
  simp_rw [hk]
  exact (integrable_exp_neg_mul_sq_sub (by positivity) x).const_mul _

theorem integrable_heatKernel_sub {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable fun y => heatKernel t (x - y) := by
  have hk : ∀ y, heatKernel t (x - y) =
      (√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) * rexp (-(1 / (2 * t)) * (x - y) ^ 2) := fun y => by
    simp only [heatKernel]; congr 2; ring
  simp_rw [hk]
  exact (integrable_exp_neg_mul_sq_sub (by positivity) x).const_mul _


/-- **The initial condition** [DDG23, (6.1), p. 17]: `u(t, x) → φ(x)` as `t → 0⁺` at every point `x`
where `φ ∈ L²(ℝ)` is continuous. -/
theorem tendsto_heatSolution (hφ : MemLp φ 2 volume) {x : ℝ} (hc : ContinuousAt φ x) :
    Tendsto (fun t => heatSolution φ t x) (𝓝[>] 0) (𝓝 (φ x)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδφ⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (by positivity)
  set C := (∫ y, φ y ^ 2) / 2 + √2 * |φ x|
  have hlim := tendsto_exp_neg_div_mul (δ ^ 2 / 4) ((√(2 * π))⁻¹ / 2) C (by positivity)
  rw [Metric.tendsto_nhdsWithin_nhds] at hlim
  obtain ⟨η, hη, hηh⟩ := hlim (ε / 2) (by positivity)
  refine ⟨η, hη, fun t ht htη => ?_⟩
  have ht0 : (0 : ℝ) < t := ht
  have hh := hηh ht htη
  rw [Real.dist_eq, sub_zero] at hh
  set h := rexp (-(δ ^ 2 / 4) / t) * ((√(2 * π))⁻¹ / 2 * t ^ (-(1 / 2 : ℝ)) + C)
  have hh' : h < ε / 2 := lt_of_abs_lt hh
  have hexp : rexp (-(δ ^ 2 / 4) / t) = rexp (-(δ ^ 2) / (4 * t)) := by congr 1; ring
  -- `u − φ(x) = ∫ ρ (φ(y) − φ(x))`
  have hiρφ : Integrable fun y => heatKernel t (x - y) * φ y := by
    have := integrable_mul_heatKernel_mul hφ ht0 (c := fun _ => 1) continuous_const zero_le_one
      (x := x) (fun y => by simp; nlinarith [sq_nonneg (x - y)])
    simpa using this
  have hiρ := integrable_heatKernel_sub ht0 x
  have hdiff : heatSolution φ t x - φ x = ∫ y, heatKernel t (x - y) * (φ y - φ x) := by
    simp only [mul_sub]
    rw [integral_sub hiρφ (hiρ.mul_const _), integral_mul_const, integral_heatKernel_sub ht0, one_mul]
    rfl
  -- the pointwise bound
  set E := rexp (-(δ ^ 2) / (4 * t))
  have hpt : ∀ y, ‖heatKernel t (x - y) * (φ y - φ x)‖ ≤ ε / 2 * heatKernel t (x - y) +
      E * (heatComparison t (x - y) ^ 2 / 2 + φ y ^ 2 / 2 + heatComparison t (x - y) * |φ x|) := by
    intro y
    have hK0 := heatKernel_nonneg t (x - y) ht0.le
    have hG0 : 0 ≤ heatComparison t (x - y) := by
      unfold heatComparison; have := Real.rpow_nonneg ht0.le (-(1 / 2 : ℝ)); positivity
    have hE0 : 0 ≤ E := (Real.exp_pos _).le
    rw [norm_mul, Real.norm_of_nonneg hK0, Real.norm_eq_abs]
    by_cases hy : dist y x < δ
    · have h1 := hδφ hy
      rw [Real.dist_eq] at h1
      have : 0 ≤ E * (heatComparison t (x - y) ^ 2 / 2 + φ y ^ 2 / 2 + heatComparison t (x - y) * |φ x|) := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_left h1.le hK0]
    · rw [not_lt, Real.dist_eq, abs_sub_comm] at hy
      have hK := heatKernel_le_of_le_abs ht0 hy hδ.le
      have hab : |φ y - φ x| ≤ |φ y| + |φ x| := abs_sub _ _
      have hamgm : heatComparison t (x - y) * |φ y| ≤ heatComparison t (x - y) ^ 2 / 2 + φ y ^ 2 / 2 := by
        nlinarith [sq_nonneg (heatComparison t (x - y) - |φ y|), sq_abs (φ y)]
      calc heatKernel t (x - y) * |φ y - φ x| ≤ E * heatComparison t (x - y) * (|φ y| + |φ x|) := by
            gcongr
        _ ≤ ε / 2 * heatKernel t (x - y) +
            E * (heatComparison t (x - y) ^ 2 / 2 + φ y ^ 2 / 2 + heatComparison t (x - y) * |φ x|) := by
            have : E * heatComparison t (x - y) * (|φ y| + |φ x|) =
                E * (heatComparison t (x - y) * |φ y| + heatComparison t (x - y) * |φ x|) := by ring
            rw [this]
            have h3 : 0 ≤ ε / 2 * heatKernel t (x - y) := by positivity
            nlinarith [mul_le_mul_of_nonneg_left hamgm hE0]
  have i1 : Integrable fun y => heatComparison t (x - y) ^ 2 / 2 :=
    (integrable_heatComparison_sq_sub ht0 x).div_const 2
  have i2 : Integrable fun y => φ y ^ 2 / 2 := hφ.integrable_sq.div_const 2
  have i3 : Integrable fun y => heatComparison t (x - y) * |φ x| :=
    (integrable_heatComparison_sub ht0 x).mul_const _
  have i12 : Integrable fun y => heatComparison t (x - y) ^ 2 / 2 + φ y ^ 2 / 2 := i1.add i2
  have i123 : Integrable fun y =>
      heatComparison t (x - y) ^ 2 / 2 + φ y ^ 2 / 2 + heatComparison t (x - y) * |φ x| := i12.add i3
  have iE : Integrable fun y => E *
      (heatComparison t (x - y) ^ 2 / 2 + φ y ^ 2 / 2 + heatComparison t (x - y) * |φ x|) :=
    i123.const_mul E
  have iρ' : Integrable fun y => ε / 2 * heatKernel t (x - y) := hiρ.const_mul _
  have hint : Integrable fun y => ε / 2 * heatKernel t (x - y) +
      E * (heatComparison t (x - y) ^ 2 / 2 + φ y ^ 2 / 2 + heatComparison t (x - y) * |φ x|) :=
    iρ'.add iE
  have hbound := norm_integral_le_of_norm_le hint (Eventually.of_forall hpt)
  rw [integral_add iρ' iE, integral_const_mul, integral_heatKernel_sub ht0, integral_const_mul,
    integral_add i12 i3, integral_add i1 i2, integral_div, integral_div, integral_mul_const,
    integral_heatComparison_sq_sub ht0, integral_heatComparison_sub ht0] at hbound
  rw [Real.dist_eq, hdiff]
  have hhE : h = E * ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) / 2 + (∫ y, φ y ^ 2) / 2 + √2 * |φ x|) := by
    simp only [h, C, E, hexp]; ring
  calc |∫ y, heatKernel t (x - y) * (φ y - φ x)| = ‖∫ y, heatKernel t (x - y) * (φ y - φ x)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ε / 2 * 1 + E * ((√(2 * π))⁻¹ * t ^ (-(1 / 2 : ℝ)) / 2 + (∫ y, φ y ^ 2) / 2 + √2 * |φ x|) := hbound
    _ < ε := by rw [← hhE]; linarith

/-! ### The semigroup property -/

theorem heatKernel_eq_sqrt {t : ℝ} (ht : 0 < t) (u : ℝ) :
    heatKernel t u = (√(2 * π * t))⁻¹ * rexp (-(u ^ 2) / (2 * t)) := by
  rw [heatKernel, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity) t,
    mul_inv]

/-- **The Gaussian convolution** `∫ ρ(t, x − z) ρ(s, z − y) dz = ρ(s + t, x − y)`. -/
theorem integral_heatKernel_mul_heatKernel {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    ∫ z, heatKernel t (x - z) * heatKernel s (z - y) = heatKernel (s + t) (x - y) := by
  set m := (s * x + t * y) / (s + t)
  set b := (s + t) / (2 * s * t)
  have hb : 0 < b := by positivity
  have hpt : ∀ z, heatKernel t (x - z) * heatKernel s (z - y) =
      ((√(2 * π * t))⁻¹ * (√(2 * π * s))⁻¹ * rexp (-((x - y) ^ 2) / (2 * (s + t)))) *
        rexp (-b * (m - z) ^ 2) := fun z => by
    rw [heatKernel_eq_sqrt ht, heatKernel_eq_sqrt hs]
    have : -((x - z) ^ 2) / (2 * t) + -((z - y) ^ 2) / (2 * s) =
        -((x - y) ^ 2) / (2 * (s + t)) + -b * (m - z) ^ 2 := by
      simp only [m, b]; field_simp; ring
    calc (√(2 * π * t))⁻¹ * rexp (-((x - z) ^ 2) / (2 * t)) *
          ((√(2 * π * s))⁻¹ * rexp (-((z - y) ^ 2) / (2 * s)))
        = (√(2 * π * t))⁻¹ * (√(2 * π * s))⁻¹ *
          rexp (-((x - z) ^ 2) / (2 * t) + -((z - y) ^ 2) / (2 * s)) := by
          rw [Real.exp_add]; ring
      _ = _ := by rw [this, Real.exp_add]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_exp_neg_mul_sq_sub, heatKernel_eq_sqrt (by positivity)]
  have hc : (√(2 * π * t))⁻¹ * (√(2 * π * s))⁻¹ * √(π / b) = (√(2 * π * (s + t)))⁻¹ := by
    rw [← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    simp only [b]; field_simp
  rw [← hc]; ring

theorem heatKernel_le {t : ℝ} (ht : 0 < t) (u : ℝ) : heatKernel t u ≤ (√(2 * π * t))⁻¹ := by
  rw [heatKernel_eq_sqrt ht]
  have : rexp (-(u ^ 2) / (2 * t)) ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg u]) (by positivity))
  have h0 : 0 ≤ (√(2 * π * t))⁻¹ := by positivity
  nlinarith

/-- **The semigroup property** `e^{tΔ/2} e^{sΔ/2} = e^{(s+t)Δ/2}` of the heat flow [DDG23, (6.2), p. 17]:
for `φ ∈ L²(ℝ)` and `s, t > 0`, `u(t, ·)` of `u(s, ·)` is `u(s + t, ·)`. -/
theorem heatSolution_heatSolution {φ : ℝ → ℝ} (hφ : MemLp φ 2 volume) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (x : ℝ) :
    heatSolution (heatSolution φ s) t x = heatSolution φ (s + t) x := by
  set f : ℝ → ℝ → ℝ := fun z y => heatKernel t (x - z) * (heatKernel s (z - y) * φ y)
  have hcont : Continuous fun q : ℝ × ℝ => heatKernel t (x - q.1) * heatKernel s (q.1 - q.2) := by
    simp only [heatKernel]; fun_prop
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (volume.prod volume) := by
    have := hcont.aestronglyMeasurable.mul (hφ.aestronglyMeasurable.comp_snd (μ := volume))
    refine this.congr (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry, f, Pi.mul_apply]; ring
  have hint : Integrable (Function.uncurry f) (volume.prod volume) := by
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
    · have h1 := (integrable_heatKernel_sub ht x).mul_bdd (c := (√(2 * π * s))⁻¹)
        (g := fun z => heatKernel s (z - y))
        ((by simp only [heatKernel]; fun_prop : Continuous fun z => heatKernel s (z - y))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (heatKernel_nonneg s _ hs.le)]; exact heatKernel_le hs _)
      refine (h1.mul_const (φ y)).congr (Eventually.of_forall fun z => ?_)
      simp only [Function.uncurry, f]; ring
    · have hn : ∀ y, ∫ z, ‖Function.uncurry f (z, y)‖ = heatKernel (s + t) (x - y) * |φ y| := fun y => by
        have : ∀ z, ‖Function.uncurry f (z, y)‖ = heatKernel t (x - z) * heatKernel s (z - y) * |φ y| :=
          fun z => by
            simp only [Function.uncurry, f, norm_mul, Real.norm_eq_abs,
              abs_of_nonneg (heatKernel_nonneg t _ ht.le), abs_of_nonneg (heatKernel_nonneg s _ hs.le)]
            ring
        simp_rw [this]
        rw [integral_mul_const, integral_heatKernel_mul_heatKernel hs ht]
      simp_rw [hn]
      have := integrable_mul_heatKernel_mul (φ := fun y => |φ y|) hφ.abs (by positivity : (0 : ℝ) < s + t)
        (c := fun _ => 1) continuous_const zero_le_one (x := x)
        (fun y => by simp; nlinarith [sq_nonneg (x - y)])
      simpa using this
  have hswap := integral_integral_swap hint
  simp only [heatSolution]
  have hl : ∫ z, heatKernel t (x - z) * ∫ y, heatKernel s (z - y) * φ y = ∫ z, ∫ y, f z y := by
    congr 1; funext z; rw [← integral_const_mul]
  rw [hl, hswap]
  congr 1; funext y
  have : ∀ z, f z y = heatKernel t (x - z) * heatKernel s (z - y) * φ y := fun z => by
    simp only [f]; ring
  simp_rw [this]
  rw [integral_mul_const, integral_heatKernel_mul_heatKernel hs ht]

end HeatEquation

end CliffordAnalysis
