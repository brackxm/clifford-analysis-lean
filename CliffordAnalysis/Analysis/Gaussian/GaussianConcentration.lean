/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.OrnsteinUhlenbeckKernel
public import CliffordAnalysis.Analysis.Gaussian.OrnsteinUhlenbeckDifferential
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct


/-!
# Gaussian concentration for Lipschitz functions

For `f` differentiable with `|f′| ≤ 1` the covariance identity of
`Analysis/Gaussian/OrnsteinUhlenbeckDifferential.lean` and the positivity of the Ornstein–Uhlenbeck semigroup
(`Analysis/Gaussian/OrnsteinUhlenbeckKernel.lean`) bound the Laplace transform `H(λ) = ∫ e^{λ f} dγ`:

* `ornsteinUhlenbeckSemigroup_sub`, `ornsteinUhlenbeckSemigroup_mono` — `Pₜ` is linear and monotone;
* `inner_ornsteinUhlenbeckSemigroup_le` — `⟪f₁, Pₜ g₁⟫ ≤ ∫ u dγ` for `|f₁| ≤ 1`, `|g₁| ≤ u`;
* `memLp_of_abs_le_exp`, `memLp_of_lipschitz`, `memLp_exp_mul_of_lipschitz` — `f` and `e^{λ f}` lie
  in `L²(γ)`;
* `hasDerivAt_integral_exp_mul` — `H′(λ) = ∫ f e^{λ f} dγ`;
* `integral_mul_exp_sub_le` — **the covariance bound** `Cov_γ(f, e^{λ f}) ≤ λ H(λ)`, `λ ≥ 0`;
* `integral_exp_mul_le_of_lipschitz` — **the sub-Gaussian bound** `∫ e^{λ f} dγ ≤ e^{λ²/2}` for
  `∫ f dγ = 0`, `λ ≥ 0`, as `log H − λ²/2` decreases;
* `measureReal_le_exp_of_lipschitz`, `measureReal_abs_le_two_mul_exp_of_lipschitz` — **Gaussian
  concentration** `γ{f − ∫ f dγ ≥ r} ≤ e^{−r²/2}` and `γ{|f − ∫ f dγ| ≥ r} ≤ 2 e^{−r²/2}`, `r ≥ 0`;
* `measureReal_le_exp_of_lipschitz_const` — `γ{f − ∫ f dγ ≥ r} ≤ e^{−r²/(2L²)}` for `|f′| ≤ L`;
* `integral_abs_le_one_gaussianReal`, `abs_integral_comp_sub_integral_le`,
  `exists_abs_ornsteinUhlenbeckSemigroup_sub_integral_le` — **pointwise ergodicity**:
  `|Pₜ f(x) − ∫ f dγ| ≤ e^{−t} (1 + |x|)` for `|f′| ≤ 1`;
* `lipBump`, `lipSmooth`, `hasDerivAt_lipSmooth`, `abs_lipSmooth_sub_le`, `abs_lipSmooth_sub_self_le`
  — the mollification `f_ε = f ⋆ ρ_ε` of a `1`-Lipschitz `f`: differentiable, `1`-Lipschitz, and
  within `ε` of `f`;
* `measureReal_le_exp_of_lipschitzWith`, `measureReal_abs_le_two_mul_exp_of_lipschitzWith` —
  **Gaussian concentration for every `1`-Lipschitz function**, `γ{f − ∫ f dγ ≥ r} ≤ e^{−r²/2}`, by
  letting `ε → 0`.

Classical; the constant `1/2` is sharp (`f(x) = x`, by the lower Mills bound of
`Analysis/Gaussian/GaussianTails.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory Filter Topology Set

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- `Pₜ (F − G) = Pₜ F − Pₜ G`. -/
theorem ornsteinUhlenbeckSemigroup_sub {t : ℝ} (ht : 0 ≤ t) (F G : Lp ℝ 2 γ) :
    ornsteinUhlenbeckSemigroup t (F - G) =
      ornsteinUhlenbeckSemigroup t F - ornsteinUhlenbeckSemigroup t G :=
  eq_of_starProjection_eq hermiteGaussLine_isHilbertSum fun j => by
    simp only [ornsteinUhlenbeckSemigroup, map_sub,
      starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _
        (abs_ornsteinUhlenbeckMultiplier_le ht), smul_sub]

/-- **`Pₜ` is monotone**: `F ≤ G` a.e. gives `Pₜ F ≤ Pₜ G` a.e. -/
theorem ornsteinUhlenbeckSemigroup_mono {t : ℝ} (ht : 0 < t) {F G : Lp ℝ 2 γ}
    (h : (F : ℝ → ℝ) ≤ᵐ[γ] G) :
    (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) ≤ᵐ[γ] ornsteinUhlenbeckSemigroup t G := by
  have h0 : 0 ≤ᵐ[γ] ((G - F : Lp ℝ 2 γ) : ℝ → ℝ) := by
    filter_upwards [Lp.coeFn_sub G F, h] with x hx hFG
    rw [hx, Pi.sub_apply, Pi.zero_apply, sub_nonneg]; exact hFG
  have h1 := ornsteinUhlenbeckSemigroup_nonneg ht h0
  rw [ornsteinUhlenbeckSemigroup_sub ht.le] at h1
  filter_upwards [h1, Lp.coeFn_sub (ornsteinUhlenbeckSemigroup t G) (ornsteinUhlenbeckSemigroup t F)]
    with x hx hs
  rw [hs, Pi.zero_apply, Pi.sub_apply, sub_nonneg] at hx
  exact hx

/-- `⟪f₁, Pₜ g₁⟫ ≤ ∫ u dγ` for `|f₁| ≤ 1` and `|g₁| ≤ u`, by positivity and the invariance of `γ`. -/
theorem inner_ornsteinUhlenbeckSemigroup_le {t : ℝ} (ht : 0 < t) {f₁ g₁ u : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 γ) (hg₁ : MemLp g₁ 2 γ) (hu : MemLp u 2 γ) (h1 : ∀ x, |f₁ x| ≤ 1)
    (hgu : ∀ x, |g₁ x| ≤ u x) :
    inner ℝ (hf₁.toLp f₁) (ornsteinUhlenbeckSemigroup t (hg₁.toLp g₁)) ≤ ∫ x, u x ∂γ := by
  set U := hu.toLp u
  set X := ornsteinUhlenbeckSemigroup t (hg₁.toLp g₁)
  have hX1 : (X : ℝ → ℝ) ≤ᵐ[γ] ornsteinUhlenbeckSemigroup t U :=
    ornsteinUhlenbeckSemigroup_mono ht (by
      filter_upwards [hg₁.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
      rw [h1, h2]; exact (le_abs_self _).trans (hgu x))
  have hX2 : (ornsteinUhlenbeckSemigroup t ((-1 : ℝ) • U) : ℝ → ℝ) ≤ᵐ[γ] X :=
    ornsteinUhlenbeckSemigroup_mono ht (by
      filter_upwards [hg₁.coeFn_toLp, hu.coeFn_toLp, Lp.coeFn_smul (-1 : ℝ) U] with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, neg_one_mul, neg_le]
      exact (neg_le_abs _).trans (hgu x))
  rw [ornsteinUhlenbeckSemigroup_smul ht.le] at hX2
  have habs : (fun x => |(X : ℝ → ℝ) x|) ≤ᵐ[γ] ornsteinUhlenbeckSemigroup t U := by
    filter_upwards [hX1, hX2, Lp.coeFn_smul (-1 : ℝ) (ornsteinUhlenbeckSemigroup t U)] with x a b c
    rw [c, Pi.smul_apply, smul_eq_mul, neg_one_mul] at b
    exact abs_le.2 ⟨by linarith, a⟩
  have hinner : inner ℝ (hf₁.toLp f₁) X = ∫ x, f₁ x * (X : ℝ → ℝ) x ∂γ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf₁.coeFn_toLp] with x hx
    rw [hx, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
    simp
  have hiX : Integrable (fun x => f₁ x * (X : ℝ → ℝ) x) γ := hf₁.integrable_mul (Lp.memLp X)
  have hiU : Integrable (ornsteinUhlenbeckSemigroup t U : ℝ → ℝ) γ :=
    (Lp.memLp _).integrable (by norm_num)
  rw [hinner]
  calc ∫ x, f₁ x * (X : ℝ → ℝ) x ∂γ ≤ ∫ x, (ornsteinUhlenbeckSemigroup t U : ℝ → ℝ) x ∂γ := by
        refine integral_mono_ae hiX hiU ?_
        filter_upwards [habs] with x hx
        calc f₁ x * (X : ℝ → ℝ) x ≤ |f₁ x * (X : ℝ → ℝ) x| := le_abs_self _
          _ = |f₁ x| * |(X : ℝ → ℝ) x| := abs_mul _ _
          _ ≤ 1 * |(X : ℝ → ℝ) x| := mul_le_mul_of_nonneg_right (h1 x) (abs_nonneg _)
          _ ≤ _ := by rw [one_mul]; exact hx
    _ = ∫ x, u x ∂γ := by
        rw [integral_ornsteinUhlenbeckSemigroup ht.le]
        exact integral_congr_ae hu.coeFn_toLp

/-- A continuous function with `|g(x)| ≤ A e^{B |x|}` lies in `L²(γ)`. -/
theorem memLp_of_abs_le_exp {g : ℝ → ℝ} (hg : Continuous g) {A B : ℝ}
    (h : ∀ x, |g x| ≤ A * rexp (B * |x|)) : MemLp g 2 γ := by
  have hA : 0 ≤ A := by
    have := (abs_nonneg _).trans (h 0); simpa using this
  refine MemLp.of_le (((memLp_exp_mul_gaussianReal B).add (memLp_exp_mul_gaussianReal (-B))).const_mul A)
    hg.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  refine (h x).trans ?_
  change A * rexp (B * |x|) ≤ |A * (rexp (B * x) + rexp (-B * x))|
  rw [abs_of_nonneg (mul_nonneg hA (by positivity))]
  refine mul_le_mul_of_nonneg_left ?_ hA
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-B * x)]
  · rw [abs_of_nonpos hx, show B * -x = -B * x by ring]; linarith [Real.exp_pos (B * x)]

/-- For `|f′| ≤ 1`, `|λ f(x)| ≤ |λ| |f(0)| + |λ| |x|`. -/
theorem abs_mul_le_of_lipschitz {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f' x| ≤ 1) (l x : ℝ) : |l * f x| ≤ |l| * |f 0| + |l| * |x| := by
  have h := abs_le_of_hasDerivAt_bound hd h1 x
  rw [abs_mul, one_mul] at *
  nlinarith [abs_nonneg l]

/-- `e^{λ f}` lies in `L²(γ)` for `|f′| ≤ 1`. -/
theorem memLp_exp_mul_of_lipschitz {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f' x| ≤ 1) (l : ℝ) : MemLp (fun x => rexp (l * f x)) 2 γ := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  refine memLp_of_abs_le_exp (by fun_prop) (A := rexp (|l| * |f 0|)) (B := |l|) fun x => ?_
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  exact (le_abs_self _).trans (abs_mul_le_of_lipschitz hd h1 l x)

/-- `|f(x)| e^{c |f(x)|}`-type bounds: for `|f′| ≤ 1`, `e^{c |f(x)|} ≤ e^{c |f(0)|} e^{c |x|}`, `c ≥ 0`. -/
theorem exp_mul_abs_le_of_lipschitz {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f' x| ≤ 1) {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    rexp (c * |f x|) ≤ rexp (c * |f 0|) * rexp (c * |x|) := by
  rw [← Real.exp_add, Real.exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by
    have := abs_le_of_hasDerivAt_bound hd h1 x; rw [one_mul] at this; exact this) hc

/-- **The derivative of the Laplace transform**: `H(λ) = ∫ e^{λ f} dγ` has
`H′(λ) = ∫ f e^{λ f} dγ`, for `|f′| ≤ 1`. -/
theorem hasDerivAt_integral_exp_mul {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f' x| ≤ 1) (l : ℝ) :
    HasDerivAt (fun l => ∫ x, rexp (l * f x) ∂γ) (∫ x, f x * rexp (l * f x) ∂γ) l := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  set c := |l| + 2
  have hc0 : 0 ≤ c := by positivity
  have hb : Integrable (fun x => rexp (c * |f 0|) * rexp (c * |x|)) γ := by
    refine (memLp_of_abs_le_exp (by fun_prop) (A := rexp (c * |f 0|)) (B := c) fun x => ?_).integrable
      (by norm_num)
    rw [abs_of_pos (by positivity)]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (x₀ := l)
    (F := fun l x => rexp (l * f x)) (F' := fun l x => f x * rexp (l * f x))
    (bound := fun x => rexp (c * |f 0|) * rexp (c * |x|)) (Metric.ball_mem_nhds l one_pos)
    (Eventually.of_forall fun l' => (by fun_prop : Continuous fun x => rexp (l' * f x)).aestronglyMeasurable)
    ((memLp_exp_mul_of_lipschitz hd h1 l).integrable (by norm_num))
    (by fun_prop : Continuous fun x => f x * rexp (l * f x)).aestronglyMeasurable
    (ae_of_all _ fun x l' hl' => by
      rw [Metric.mem_ball, Real.dist_eq] at hl'
      have hl'' : |l'| ≤ |l| + 1 := by
        have := abs_sub_abs_le_abs_sub l' l; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have e1 : |f x| ≤ rexp |f x| := (Real.add_one_le_exp _).trans' (by linarith)
      have e2 : l' * f x ≤ (|l| + 1) * |f x| :=
        calc l' * f x ≤ |l' * f x| := le_abs_self _
          _ = |l'| * |f x| := abs_mul _ _
          _ ≤ (|l| + 1) * |f x| := mul_le_mul_of_nonneg_right hl'' (abs_nonneg _)
      calc |f x| * rexp (l' * f x) ≤ rexp |f x| * rexp ((|l| + 1) * |f x|) :=
            mul_le_mul e1 (Real.exp_le_exp.2 e2) (Real.exp_pos _).le (Real.exp_pos _).le
        _ = rexp (c * |f x|) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := exp_mul_abs_le_of_lipschitz hd h1 hc0 x)
    hb
    (ae_of_all _ fun x l' _ => by
      have := ((hasDerivAt_id l').mul_const (f x)).exp
      simpa [mul_comm] using this)
  exact h.2

/-- A function with `|f′| ≤ 1` lies in `L²(γ)`. -/
theorem memLp_of_lipschitz {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f' x| ≤ 1) : MemLp f 2 γ := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  refine memLp_of_abs_le_exp hc (A := |f 0| + 1) (B := 1) fun x => ?_
  have h := abs_le_of_hasDerivAt_bound hd h1 x
  rw [one_mul] at h ⊢
  have he : 1 + |x| ≤ rexp |x| := by linarith [Real.add_one_le_exp |x|]
  have : 1 ≤ rexp |x| := Real.one_le_exp (abs_nonneg x)
  nlinarith [abs_nonneg (f 0), abs_nonneg x]

/-- **The covariance bound**: for `|f′| ≤ 1` and `λ ≥ 0`,
`∫ f e^{λ f} dγ − (∫ f dγ) (∫ e^{λ f} dγ) ≤ λ ∫ e^{λ f} dγ`. -/
theorem integral_mul_exp_sub_le {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f' x| ≤ 1) {l : ℝ} (hl : 0 ≤ l) :
    ∫ x, f x * rexp (l * f x) ∂γ - (∫ x, f x ∂γ) * ∫ x, rexp (l * f x) ∂γ ≤
      l * ∫ x, rexp (l * f x) ∂γ := by
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hm : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  have hf := memLp_of_lipschitz hd h1
  have hf₁ : MemLp f' 2 γ := MemLp.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h1 x)
  have hg := memLp_exp_mul_of_lipschitz hd h1 l
  have hdg : ∀ x, HasDerivAt (fun x => rexp (l * f x)) (rexp (l * f x) * (l * f' x)) x :=
    fun x => ((hd x).const_mul l).exp
  have hg₁ : MemLp (fun x => rexp (l * f x) * (l * f' x)) 2 γ :=
    MemLp.of_le (hg.const_mul l) ((by fun_prop : Continuous fun x => rexp (l * f x)).aestronglyMeasurable.mul
      (hm.const_mul l).aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg hl, abs_mul, abs_of_nonneg hl, abs_of_pos (Real.exp_pos _)]
        calc rexp (l * f x) * (l * |f' x|) ≤ rexp (l * f x) * (l * 1) := by
              gcongr; exact h1 x
          _ = l * rexp (l * f x) := by ring)
  have hcov := integral_mul_sub_mul_integral_eq hd hdg hf hf₁ hg hg₁
  rw [hcov]
  set C := l * ∫ x, rexp (l * f x) ∂γ
  have hC : 0 ≤ C := mul_nonneg hl (integral_nonneg fun _ => (Real.exp_pos _).le)
  have hu : MemLp (fun x => l * rexp (l * f x)) 2 γ := hg.const_mul l
  have hbound : ∀ t ∈ Ioi (0 : ℝ), rexp (-t) * inner ℝ (hf₁.toLp f')
      (ornsteinUhlenbeckSemigroup t (hg₁.toLp _)) ≤ rexp (-t) * C := fun t ht => by
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have := inner_ornsteinUhlenbeckSemigroup_le ht hf₁ hg₁ hu h1 fun x => by
      rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hl]
      calc rexp (l * f x) * (l * |f' x|) ≤ rexp (l * f x) * (l * 1) := by
            gcongr; exact h1 x
        _ = l * rexp (l * f x) := by ring
    rwa [integral_const_mul] at this
  have hRint : IntegrableOn (fun t => rexp (-t) * C) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).mul_const C
  have hR : ∫ t in Ioi (0 : ℝ), rexp (-t) * C = C := by
    rw [integral_mul_const, integral_exp_neg_Ioi_zero, one_mul]
  by_cases hint : IntegrableOn (fun t => rexp (-t) * inner ℝ (hf₁.toLp f')
      (ornsteinUhlenbeckSemigroup t (hg₁.toLp _))) (Ioi 0)
  · rw [← hR]
    exact setIntegral_mono_on hint hRint measurableSet_Ioi hbound
  · rw [integral_undef hint]; exact hC

/-- **The sub-Gaussian bound**: for `|f′| ≤ 1` with `∫ f dγ = 0` and `λ ≥ 0`,
`∫ e^{λ f} dγ ≤ e^{λ²/2}`: `H′ ≤ λ H` by the covariance bound, so `log H − λ²/2` decreases. -/
theorem integral_exp_mul_le_of_lipschitz {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f' x| ≤ 1) (h0 : ∫ x, f x ∂γ = 0) {l : ℝ} (hl : 0 ≤ l) :
    ∫ x, rexp (l * f x) ∂γ ≤ rexp (l ^ 2 / 2) := by
  set H : ℝ → ℝ := fun l => ∫ x, rexp (l * f x) ∂γ
  have hHpos : ∀ l, 0 < H l := fun l =>
    integral_exp_pos ((memLp_exp_mul_of_lipschitz hd h1 l).integrable (by norm_num))
  have hH' : ∀ l, HasDerivAt H (∫ x, f x * rexp (l * f x) ∂γ) l := hasDerivAt_integral_exp_mul hd h1
  set u : ℝ → ℝ := fun l => Real.log (H l) - l ^ 2 / 2
  have hu' : ∀ l, HasDerivAt u ((∫ x, f x * rexp (l * f x) ∂γ) / H l - l) l := fun l => by
    have := ((hH' l).log (hHpos l).ne').sub ((hasDerivAt_pow 2 l).div_const 2)
    convert this using 1
    push_cast; ring
  have hanti : AntitoneOn u (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun l _ => (hu' l).continuousAt.continuousWithinAt)
      (fun l _ => (hu' l).differentiableAt.differentiableWithinAt) fun l hl' => ?_
    rw [interior_Ici] at hl'
    rw [(hu' l).deriv, sub_nonpos, div_le_iff₀ (hHpos l)]
    have h := integral_mul_exp_sub_le hd h1 (le_of_lt hl')
    rw [h0, zero_mul, sub_zero] at h
    exact h
  have hu0 : u 0 = 0 := by simp [u, H]
  have h := hanti (Set.mem_Ici.2 le_rfl) hl hl
  rw [hu0] at h
  have h' : Real.log (H l) ≤ l ^ 2 / 2 := by simp only [u] at h; linarith
  calc H l = rexp (Real.log (H l)) := (Real.exp_log (hHpos l)).symm
    _ ≤ rexp (l ^ 2 / 2) := Real.exp_le_exp.2 h'

/-- **Gaussian concentration for Lipschitz functions**: for `f` differentiable with `|f′| ≤ 1` and
`r ≥ 0`, `γ{f − ∫ f dγ ≥ r} ≤ e^{−r²/2}`. -/
theorem measureReal_le_exp_of_lipschitz {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f' x| ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    (γ).real {x | r ≤ f x - ∫ y, f y ∂γ} ≤ rexp (-(r ^ 2 / 2)) := by
  set m := ∫ y, f y ∂γ
  have hdg : ∀ x, HasDerivAt (fun x => f x - m) (f' x) x := fun x => (hd x).sub_const m
  have hm0 : ∫ x, (f x - m) ∂γ = 0 := by
    rw [integral_sub ((memLp_of_lipschitz hd h1).integrable (by norm_num)) (integrable_const m)]
    simp [m]
  have hint := (memLp_exp_mul_of_lipschitz hdg h1 r).integrable (by norm_num)
  have h := measure_ge_le_exp_mul_mgf (X := fun x => f x - m) (μ := γ) r hr hint
  have hb := integral_exp_mul_le_of_lipschitz hdg h1 hm0 hr
  refine h.trans ?_
  calc rexp (-r * r) * mgf (fun x => f x - m) γ r ≤ rexp (-r * r) * rexp (r ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = rexp (-(r ^ 2 / 2)) := by rw [← Real.exp_add]; congr 1; ring

/-- **Two-sided Gaussian concentration**: `γ{|f − ∫ f dγ| ≥ r} ≤ 2 e^{−r²/2}` for `|f′| ≤ 1`. -/
theorem measureReal_abs_le_two_mul_exp_of_lipschitz {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (h1 : ∀ x, |f' x| ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    (γ).real {x | r ≤ |f x - ∫ y, f y ∂γ|} ≤ 2 * rexp (-(r ^ 2 / 2)) := by
  have hn : ∀ x, HasDerivAt (fun x => -f x) (-f' x) x := fun x => (hd x).neg
  have hn1 : ∀ x, |-f' x| ≤ 1 := fun x => by rw [abs_neg]; exact h1 x
  have hpos := measureReal_le_exp_of_lipschitz hd h1 hr
  have hneg := measureReal_le_exp_of_lipschitz hn hn1 hr
  rw [integral_neg] at hneg
  have hset : {x | r ≤ |f x - ∫ y, f y ∂γ|} =
      {x | r ≤ f x - ∫ y, f y ∂γ} ∪ {x | r ≤ -f x - -∫ y, f y ∂γ} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs']
    constructor
    · rintro (h | h) <;> [right; left] <;> linarith
    · rintro (h | h) <;> [right; left] <;> linarith
  rw [hset]
  refine (measureReal_union_le _ _).trans ?_
  linarith

/-- **Gaussian concentration, Lipschitz constant `L`**: `γ{f − ∫ f dγ ≥ r} ≤ e^{−r²/(2L²)}` for
`|f′| ≤ L`, `L > 0`, `r ≥ 0`. -/
theorem measureReal_le_exp_of_lipschitz_const {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    {L : ℝ} (hL : 0 < L) (h1 : ∀ x, |f' x| ≤ L) {r : ℝ} (hr : 0 ≤ r) :
    (γ).real {x | r ≤ f x - ∫ y, f y ∂γ} ≤ rexp (-(r ^ 2 / (2 * L ^ 2))) := by
  have hdL : ∀ x, HasDerivAt (fun x => L⁻¹ * f x) (L⁻¹ * f' x) x := fun x => (hd x).const_mul _
  have h1L : ∀ x, |L⁻¹ * f' x| ≤ 1 := fun x => by
    rw [abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL, mul_one]; exact h1 x
  have h := measureReal_le_exp_of_lipschitz hdL h1L (div_nonneg hr hL.le : 0 ≤ r / L)
  have hset : {x | r ≤ f x - ∫ y, f y ∂γ} = {x | r / L ≤ L⁻¹ * f x - ∫ y, L⁻¹ * f y ∂γ} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [integral_const_mul, ← mul_sub, div_le_iff₀ hL, inv_mul_eq_div, div_mul_cancel₀ _ hL.ne']
  rw [hset]
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp

/-- `∫ |y| dγ ≤ 1`. -/
theorem integral_abs_le_one_gaussianReal : ∫ y, |y| ∂γ ≤ 1 := by
  have hX : MemLp (fun y : ℝ => |y|) 2 γ := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).abs
  have hv := variance_nonneg (fun y : ℝ => |y|) γ
  rw [variance_eq_sub hX] at hv
  have h2 : ∫ y, |y| ^ 2 ∂γ = 1 := by
    simp_rw [sq_abs]
    have h := integral_aeval_hermite_mul_aeval_hermite_gaussianReal 1 1
    simpa [Polynomial.hermite_one, sq] using h
  simp only [Pi.pow_apply] at hv
  rw [h2] at hv
  have h0 : 0 ≤ ∫ y, |y| ∂γ := integral_nonneg fun y => abs_nonneg (y : ℝ)
  nlinarith

/-- **Pointwise convergence to the mean at rate `e^{−t}`**: for `|f′| ≤ 1` and `t ≥ 0`,
`|∫ f(e^{−t} x + √(1 − e^{−2t}) y) dγ(y) − ∫ f dγ| ≤ e^{−t} (1 + |x|)`. -/
theorem abs_integral_comp_sub_integral_le {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (h1 : ∀ x, |f' x| ≤ 1) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    |∫ y, f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂γ - ∫ y, f y ∂γ| ≤
      rexp (-t) * (1 + |x|) := by
  set r := rexp (-t)
  set b := √(1 - rexp (-(2 * t)))
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hr2 : rexp (-(2 * t)) = r ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb1 : b ≤ 1 := Real.sqrt_le_one.2 (by rw [hr2]; nlinarith)
  have hb2 : 1 - r ^ 2 ≤ b := by
    show 1 - r ^ 2 ≤ √(1 - rexp (-(2 * t)))
    rw [hr2]
    have h0 : 0 ≤ 1 - r ^ 2 := by nlinarith
    calc 1 - r ^ 2 = √((1 - r ^ 2) ^ 2) := (Real.sqrt_sq h0).symm
      _ ≤ √(1 - r ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
  have hlip : ∀ u v, |f u - f v| ≤ |u - v| := fun u v => by
    have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => h1 x) (mem_univ v) (mem_univ u)
    simpa [Real.norm_eq_abs] using h
  have hi1 := integrable_comp_affine_of_hasDerivAt_bound hd h1 (r * x) b
  have hi2 : Integrable f γ := (memLp_of_lipschitz hd h1).integrable (by norm_num)
  have hy : Integrable (fun y : ℝ => |y|) γ :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  rw [← integral_sub hi1 hi2]
  calc |∫ y, (f (r * x + b * y) - f y) ∂γ| ≤ ∫ y, |f (r * x + b * y) - f y| ∂γ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, (r * |x| + (1 - b) * |y|) ∂γ := by
        refine integral_mono (hi1.sub hi2).abs ((integrable_const _).add (hy.const_mul _))
          fun y => (hlip _ _).trans ?_
        calc |r * x + b * y - y| = |r * x + (-(1 - b)) * y| := by ring_nf
          _ ≤ |r * x| + |(-(1 - b)) * y| := abs_add_le _ _
          _ = r * |x| + (1 - b) * |y| := by
              rw [abs_mul, abs_mul, abs_of_pos hr0, abs_neg, abs_of_nonneg (show (0 : ℝ) ≤ 1 - b by linarith)]
    _ = r * |x| + (1 - b) * ∫ y, |y| ∂γ := by
        rw [integral_add (integrable_const _) (hy.const_mul _), integral_const, integral_const_mul]
        simp
    _ ≤ r * |x| + (1 - b) * 1 := by
        have : 0 ≤ 1 - b := by linarith
        gcongr
        exact integral_abs_le_one_gaussianReal
    _ ≤ r * (1 + |x|) := by
        have : 1 - b ≤ r := by nlinarith
        nlinarith [abs_nonneg x]

/-- **`Pₜ f → ∫ f dγ` pointwise at rate `e^{−t}`** for `|f′| ≤ 1`, `t > 0`: `Pₜ f` has a representative
`g` with `|g(x) − ∫ f dγ| ≤ e^{−t} (1 + |x|)` everywhere. -/
theorem exists_abs_ornsteinUhlenbeckSemigroup_sub_integral_le {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (h1 : ∀ x, |f' x| ≤ 1) {t : ℝ} (ht : 0 < t) :
    ∃ g : ℝ → ℝ, (ornsteinUhlenbeckSemigroup t ((memLp_of_lipschitz hd h1).toLp f) : ℝ → ℝ) =ᵐ[γ] g ∧
      ∀ x, |g x - ∫ y, f y ∂γ| ≤ rexp (-t) * (1 + |x|) :=
  ⟨_, ornsteinUhlenbeckSemigroup_toLp_ae_eq ht _, abs_integral_comp_sub_integral_le hd h1 ht.le⟩

/-! ## Lipschitz functions without a derivative -/

section Mollify

open Set Filter Topology
open scoped Convolution

/-- The normed bump of radius `ε` on `ℝ`. -/
def lipBump {ε : ℝ} (hε : 0 < ε) : ℝ → ℝ :=
  (⟨ε / 2, ε, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ)).normed volume

/-- The mollification `f_ε(x) = ∫ f(x − t) ρ_ε(t) dt`. -/
def lipSmooth (f : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) : ℝ := ∫ t, f (x - t) * lipBump hε t

/-- The bump is nonnegative. -/
theorem lipBump_nonneg {ε : ℝ} (hε : 0 < ε) (t : ℝ) : 0 ≤ lipBump hε t :=
  ContDiffBump.nonneg_normed _ _

/-- The bump has integral `1`. -/
theorem integral_lipBump {ε : ℝ} (hε : 0 < ε) : ∫ t, lipBump hε t = 1 :=
  ContDiffBump.integral_normed _

/-- The bump vanishes off `(−ε, ε)`. -/
theorem lipBump_eq_zero {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : ε ≤ |t|) : lipBump hε t = 0 := by
  have h := ContDiffBump.support_normed_eq (μ := volume)
    (⟨ε / 2, ε, by positivity, by linarith⟩ : ContDiffBump (0 : ℝ))
  have : t ∉ Function.support (lipBump hε) := by
    rw [lipBump, h, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]; exact ht
  simpa using this

/-- `g ρ_ε` is integrable for continuous `g`. -/
theorem integrable_mul_lipBump {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun t => g t * lipBump hε t) := by
  have hc : Continuous (lipBump hε) := (ContDiffBump.contDiff_normed _ (n := 0)).continuous
  refine (hg.mul hc).integrable_of_hasCompactSupport (μ := volume) ?_
  exact (ContDiffBump.hasCompactSupport_normed _).mul_left

/-- `f_ε` is the convolution `f ⋆ ρ_ε`. -/
theorem lipSmooth_eq_convolution (f : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    lipSmooth f hε = f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] lipBump hε := by
  funext x
  rw [convolution_eq_swap]
  rfl

/-- `f_ε` is differentiable. -/
theorem hasDerivAt_lipSmooth {f : ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (lipSmooth f hε) (deriv (lipSmooth f hε) x) x := by
  rw [lipSmooth_eq_convolution]
  exact ((ContDiffBump.hasCompactSupport_normed _).hasDerivAt_convolution_right _
    hf.locallyIntegrable (ContDiffBump.contDiff_normed _) x).differentiableAt.hasDerivAt

/-- `f_ε` is `1`-Lipschitz. -/
theorem abs_lipSmooth_sub_le {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    |lipSmooth f hε x - lipSmooth f hε y| ≤ |x - y| := by
  have hc := hf.continuous
  have i1 : Integrable (fun t => f (x - t) * lipBump hε t) :=
    integrable_mul_lipBump (g := fun t => f (x - t)) (hc.comp (by fun_prop)) hε
  have i2 : Integrable (fun t => f (y - t) * lipBump hε t) :=
    integrable_mul_lipBump (g := fun t => f (y - t)) (hc.comp (by fun_prop)) hε
  rw [lipSmooth, lipSmooth, ← integral_sub i1 i2]
  calc |∫ t, (f (x - t) * lipBump hε t - f (y - t) * lipBump hε t)|
      ≤ ∫ t, |f (x - t) * lipBump hε t - f (y - t) * lipBump hε t| := abs_integral_le_integral_abs
    _ ≤ ∫ t, |x - y| * lipBump hε t := by
        refine integral_mono (i1.sub i2).abs
          ((integrable_mul_lipBump (g := fun _ => |x - y|) continuous_const hε)) fun t => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (lipBump_nonneg hε t)]
        refine mul_le_mul_of_nonneg_right ?_ (lipBump_nonneg hε t)
        have := hf.dist_le_mul (x - t) (y - t)
        simp only [Real.dist_eq, NNReal.coe_one, one_mul] at this
        simpa using this
    _ = |x - y| := by rw [integral_const_mul, integral_lipBump, mul_one]

/-- `|f_ε − f| ≤ ε`. -/
theorem abs_lipSmooth_sub_self_le {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : |lipSmooth f hε x - f x| ≤ ε := by
  have hc := hf.continuous
  have hx : f x = ∫ t, f x * lipBump hε t := by rw [integral_const_mul, integral_lipBump, mul_one]
  have i1 : Integrable (fun t => f (x - t) * lipBump hε t) :=
    integrable_mul_lipBump (g := fun t => f (x - t)) (hc.comp (by fun_prop)) hε
  have i2 : Integrable (fun t => f x * lipBump hε t) :=
    integrable_mul_lipBump (g := fun _ => f x) continuous_const hε
  rw [hx, lipSmooth, ← integral_sub i1 i2]
  calc |∫ t, (f (x - t) * lipBump hε t - f x * lipBump hε t)|
      ≤ ∫ t, |f (x - t) * lipBump hε t - f x * lipBump hε t| := abs_integral_le_integral_abs
    _ ≤ ∫ t, ε * lipBump hε t := by
        refine integral_mono (i1.sub i2).abs
          ((integrable_mul_lipBump (g := fun _ => ε) continuous_const hε)) fun t => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (lipBump_nonneg hε t)]
        by_cases ht : ε ≤ |t|
        · rw [lipBump_eq_zero hε ht]; simp
        · refine mul_le_mul_of_nonneg_right ?_ (lipBump_nonneg hε t)
          have := hf.dist_le_mul (x - t) x
          simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_cancel_left, abs_neg] at this
          linarith [not_le.1 ht]
    _ = ε := by rw [integral_const_mul, integral_lipBump, mul_one]

/-- **Gaussian concentration for `1`-Lipschitz functions**: `γ{f − ∫ f dγ ≥ r} ≤ e^{−r²/2}`, `r ≥ 0`,
through the mollifications `f_ε`, `1`-Lipschitz and differentiable with `|f_ε − f| ≤ ε`. -/
theorem measureReal_le_exp_of_lipschitzWith {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {r : ℝ}
    (hr : 0 ≤ r) : (γ).real {x | r ≤ f x - ∫ y, f y ∂γ} ≤ rexp (-(r ^ 2 / 2)) := by
  rcases hr.eq_or_lt with rfl | hr0
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
      Real.exp_zero]
    exact measureReal_le_one
  have hc := hf.continuous
  have hfint : Integrable f γ := by
    refine (memLp_of_abs_le_exp hc (A := |f 0| + 1) (B := 1) fun x => ?_).integrable (by norm_num)
    have := hf.dist_le_mul x 0
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, sub_zero] at this
    have h1 : |f x| ≤ |f 0| + |x| := by have := abs_sub_abs_le_abs_sub (f x) (f 0); linarith
    have he : 1 + |x| ≤ rexp |x| := by linarith [Real.add_one_le_exp |x|]
    have : 1 ≤ rexp |x| := Real.one_le_exp (abs_nonneg x)
    rw [one_mul]
    nlinarith [abs_nonneg (f 0), abs_nonneg x]
  -- the bound at every `ε ∈ (0, r/2)`
  have key : ∀ ε, 0 < ε → 2 * ε < r →
      (γ).real {x | r ≤ f x - ∫ y, f y ∂γ} ≤ rexp (-((r - 2 * ε) ^ 2 / 2)) := fun ε hε hεr => by
    set g := lipSmooth f hε
    have hd : ∀ x, HasDerivAt g (deriv g x) x := hasDerivAt_lipSmooth hc hε
    have h1 : ∀ x, |deriv g x| ≤ 1 := fun x => by
      have hl : LipschitzWith 1 g := LipschitzWith.of_dist_le_mul fun x y => by
        simp only [Real.dist_eq, NNReal.coe_one, one_mul]; exact abs_lipSmooth_sub_le hf hε x y
      have := norm_deriv_le_of_lipschitz (x₀ := x) hl
      simpa using this
    have hconc := measureReal_le_exp_of_lipschitz hd h1 (by linarith : 0 ≤ r - 2 * ε)
    have hgint : Integrable g γ := (memLp_of_lipschitz hd h1).integrable (by norm_num)
    have hmean : |∫ y, g y ∂γ - ∫ y, f y ∂γ| ≤ ε := by
      rw [← integral_sub hgint hfint]
      refine (abs_integral_le_integral_abs).trans ?_
      calc ∫ y, |g y - f y| ∂γ ≤ ∫ _, ε ∂γ :=
            integral_mono (hgint.sub hfint).abs (integrable_const _)
              fun y => abs_lipSmooth_sub_self_le hf hε y
        _ = ε := by simp
    refine le_trans (measureReal_mono (fun x hx => ?_) (measure_ne_top _ _)) hconc
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have := abs_lipSmooth_sub_self_le hf hε x
    rw [abs_le] at this hmean
    linarith [this.1, hmean.1]
  -- let `ε → 0`
  have hlim : Tendsto (fun ε => rexp (-((r - 2 * ε) ^ 2 / 2))) (𝓝[>] 0) (𝓝 (rexp (-(r ^ 2 / 2)))) := by
    have : Continuous fun ε : ℝ => rexp (-((r - 2 * ε) ^ 2 / 2)) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using h
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < r / 2)] with ε hε
  exact key ε hε.1 (by linarith [hε.2])

/-- `γ{|f − ∫ f dγ| ≥ r} ≤ 2 e^{−r²/2}` for `1`-Lipschitz `f`, `r ≥ 0`. -/
theorem measureReal_abs_le_two_mul_exp_of_lipschitzWith {f : ℝ → ℝ} (hf : LipschitzWith 1 f)
    {r : ℝ} (hr : 0 ≤ r) :
    (γ).real {x | r ≤ |f x - ∫ y, f y ∂γ|} ≤ 2 * rexp (-(r ^ 2 / 2)) := by
  have hpos := measureReal_le_exp_of_lipschitzWith hf hr
  have hneg := measureReal_le_exp_of_lipschitzWith (f := fun x => -f x)
    hf.neg hr
  rw [integral_neg] at hneg
  have hset : {x | r ≤ |f x - ∫ y, f y ∂γ|} =
      {x | r ≤ f x - ∫ y, f y ∂γ} ∪ {x | r ≤ -f x - -∫ y, f y ∂γ} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs']
    constructor
    · rintro (h | h) <;> [right; left] <;> linarith
    · rintro (h | h) <;> [right; left] <;> linarith
  rw [hset]
  refine (measureReal_union_le _ _).trans ?_
  linarith

end Mollify

end CliffordAnalysis
