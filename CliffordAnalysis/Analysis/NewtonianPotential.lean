/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import CliffordAnalysis.Analysis.MaximumPrinciple
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Newtonian potential and the comparison on punctured balls

Clifford-free statements on a finite-dimensional real inner product space `E`, `d = dim E`,
offered to mathlib as they stand (`plan.md` §4, M2).

* `Δ (‖x‖²)^a = 2a (2a + d − 2) (‖x‖²)^{a−1}` off the origin (`laplacian_norm_sq_rpow`); at
  `a = (2 − d)/2` the **Newtonian potential** `|x|^{2−d}` is harmonic off the origin
  (`harmonicOnNhd_norm_sq_rpow`), and for `d ≥ 3` it tends to `∞` at the origin
  (`tendsto_norm_sq_rpow_nhdsNE`).
* The **logarithmic potential**: `Δ log ‖x‖² = (2d − 4)/‖x‖²` (`laplacian_log_norm_sq`), so
  `log(1/|x|)` is harmonic off the origin in dimension `2` (`harmonicOnNhd_neg_log_norm`) and tends
  to `∞` at the origin (`tendsto_neg_log_norm_nhdsNE`).
* **The comparison behind the removable singularity**
  (`le_zero_of_harmonicOnNhd_punctured_of_barrier`): a harmonic function on a punctured ball that is
  `o(φ)` at the centre, for a radial barrier `φ(|x|)` harmonic, nonnegative and tending to `∞` there,
  and at most `0` in the limit at the outer sphere, is at most `0`; the maximum principle on annuli.
  With the Newtonian potential as barrier, `d ≥ 3` (`le_zero_of_harmonicOnNhd_punctured`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace

namespace CliffordAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradient of `(‖y‖²)^a` is `2a (‖y‖²)^{a−1} y`, off the origin. -/
theorem hasFDerivAt_norm_sq_rpow (a : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => (‖y‖ ^ 2) ^ a)
      (innerSL ℝ ((2 * a * (‖x‖ ^ 2) ^ (a - 1)) • x)) x := by
  have hq : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h := ((hasFDerivAt_id x).norm_sq).rpow_const (p := a) (Or.inl hq)
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- The derivative of the gradient `2a (‖y‖²)^{a−1} y`, off the origin. -/
theorem hasFDerivAt_norm_sq_rpow_grad (a : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => (2 * a * (‖y‖ ^ 2) ^ (a - 1)) • y)
      ((2 * a * (‖x‖ ^ 2) ^ (a - 1)) • ContinuousLinearMap.id ℝ E +
        ((2 * a * ((a - 1) * (‖x‖ ^ 2) ^ (a - 1 - 1))) • (2 • innerSL ℝ x)).smulRight x) x := by
  have hq : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hs := (((hasFDerivAt_id x).norm_sq).rpow_const (p := a - 1) (Or.inl hq)).const_mul (2 * a)
  have := hs.smul (hasFDerivAt_id x)
  refine this.congr_fderiv ?_
  ext v
  simp
  ring_nf

variable [FiniteDimensional ℝ E]

/-- `Δ (‖x‖²)^a = 2a (2a + d − 2) (‖x‖²)^{a−1}` off the origin, `d = dim E`. -/
theorem laplacian_norm_sq_rpow (a : ℝ) {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => (‖y‖ ^ 2) ^ a) x =
      2 * a * (2 * a + Module.finrank ℝ E - 2) * (‖x‖ ^ 2) ^ (a - 1) := by
  have hq : 0 < ‖x‖ ^ 2 := by positivity
  have hev : ∀ᶠ y in 𝓝 x, HasFDerivAt (fun y : E => (‖y‖ ^ 2) ^ a)
      (innerSL ℝ ((2 * a * (‖y‖ ^ 2) ^ (a - 1)) • y)) y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact hasFDerivAt_norm_sq_rpow a hy
  rw [laplacian_eq_sum_inner_of_hasFDerivAt hev (hasFDerivAt_norm_sq_rpow_grad a hx)
    (stdOrthonormalBasis ℝ E)]
  simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
  rw [sum_inner_smul_id, sum_inner_smulRight]
  have hu : (‖x‖ ^ 2) ^ (a - 1 - 1) * ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ (a - 1) := by
    rw [← Real.rpow_add_one hq.ne']; ring_nf
  simp
  linear_combination (4 * a * (a - 1)) * hu

/-- **The Newtonian potential `|x|^{2−d}` is harmonic off the origin**, `d = dim E`. -/
theorem harmonicOnNhd_norm_sq_rpow :
    HarmonicOnNhd (fun y : E => (‖y‖ ^ 2) ^ ((2 - Module.finrank ℝ E) / 2 : ℝ)) {0}ᶜ := by
  intro x hx
  refine ⟨((contDiff_norm_sq ℝ).contDiffAt.rpow_const_of_ne (by
    have : x ≠ 0 := hx; positivity)), ?_⟩
  filter_upwards [isOpen_ne.mem_nhds (show x ≠ 0 from hx)] with y hy
  rw [laplacian_norm_sq_rpow _ hy]
  simp only [Pi.zero_apply]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `(‖y‖²)^a → ∞` as `y → 0`, `y ≠ 0`, for `a < 0`. -/
theorem tendsto_norm_sq_rpow_nhdsNE {a : ℝ} (ha : a < 0) :
    Tendsto (fun y : E => (‖y‖ ^ 2) ^ a) (𝓝[≠] 0) atTop := by
  have h1 : Tendsto (fun y : E => ‖y‖ ^ 2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun y : E => ‖y‖ ^ 2) (𝓝 0) (𝓝 (‖(0 : E)‖ ^ 2)) :=
        ((continuous_norm.pow 2).tendsto 0)
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have : y ≠ 0 := hy
      show 0 < ‖y‖ ^ 2
      positivity
  exact (tendsto_rpow_neg_nhdsGT_zero ha).comp h1

/-! ## The logarithmic potential -/

section Log

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The gradient of `log ‖y‖²` is `2 y/‖y‖²`, off the origin. -/
theorem hasFDerivAt_log_norm_sq {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => Real.log (‖y‖ ^ 2)) (innerSL ℝ ((2 * (‖x‖ ^ 2)⁻¹) • x)) x := by
  have hq : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h := ((hasFDerivAt_id x).norm_sq).log hq
  refine h.congr_fderiv ?_
  ext v
  simp
  ring

/-- The derivative of the gradient `2 y/‖y‖²`, off the origin. -/
theorem hasFDerivAt_log_norm_sq_grad {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E => (2 * (‖y‖ ^ 2)⁻¹) • y)
      ((2 * (‖x‖ ^ 2)⁻¹) • ContinuousLinearMap.id ℝ E +
        ((2 * (-((‖x‖ ^ 2) ^ 2)⁻¹)) • (2 • innerSL ℝ x)).smulRight x) x := by
  have hq : ‖x‖ ^ 2 ≠ 0 := by positivity
  have hinv := (hasDerivAt_inv hq).comp_hasFDerivAt x ((hasFDerivAt_id x).norm_sq)
  have hs := hinv.const_mul 2
  have := hs.smul (hasFDerivAt_id x)
  refine this.congr_fderiv ?_
  ext v
  simp
  ring_nf

variable [FiniteDimensional ℝ E]

/-- `Δ log ‖x‖² = (2d − 4)/‖x‖²` off the origin, `d = dim E`. -/
theorem laplacian_log_norm_sq {x : E} (hx : x ≠ 0) :
    Δ (fun y : E => Real.log (‖y‖ ^ 2)) x = (2 * Module.finrank ℝ E - 4) * (‖x‖ ^ 2)⁻¹ := by
  have hq : 0 < ‖x‖ ^ 2 := by positivity
  have hev : ∀ᶠ y in 𝓝 x, HasFDerivAt (fun y : E => Real.log (‖y‖ ^ 2))
      (innerSL ℝ ((2 * (‖y‖ ^ 2)⁻¹) • y)) y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact hasFDerivAt_log_norm_sq hy
  rw [laplacian_eq_sum_inner_of_hasFDerivAt hev (hasFDerivAt_log_norm_sq_grad hx)
    (stdOrthonormalBasis ℝ E)]
  simp only [add_apply, inner_add_left, Finset.sum_add_distrib]
  rw [sum_inner_smul_id, sum_inner_smulRight]
  simp
  field_simp
  ring

/-- `log(1/|x|)` is harmonic off the origin in dimension `2`. -/
theorem harmonicOnNhd_neg_log_norm (h2 : Module.finrank ℝ E = 2) :
    HarmonicOnNhd (fun y : E => -Real.log ‖y‖) {0}ᶜ := by
  have heq : (fun y : E => -Real.log ‖y‖) = fun y => (-(1 / 2) : ℝ) * Real.log (‖y‖ ^ 2) := by
    funext y; rw [Real.log_pow]; push_cast; ring
  rw [heq]
  intro x hx
  have hx' : x ≠ 0 := hx
  have hq : ‖x‖ ^ 2 ≠ 0 := by positivity
  refine ⟨contDiffAt_const.mul ((contDiff_norm_sq ℝ).contDiffAt.log hq), ?_⟩
  filter_upwards [isOpen_ne.mem_nhds hx'] with y hy
  have hc : ContDiffAt ℝ 2 (fun y : E => Real.log (‖y‖ ^ 2)) y :=
    (contDiff_norm_sq ℝ).contDiffAt.log (by positivity)
  rw [show (fun y : E => (-(1 / 2) : ℝ) * Real.log (‖y‖ ^ 2)) =
    (-(1 / 2) : ℝ) • fun y : E => Real.log (‖y‖ ^ 2) from rfl, laplacian_smul _ hc,
    laplacian_log_norm_sq hy, h2]
  norm_num

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- `log(1/|y|) → ∞` as `y → 0`, `y ≠ 0`. -/
theorem tendsto_neg_log_norm_nhdsNE :
    Tendsto (fun y : E => -Real.log ‖y‖) (𝓝[≠] 0) atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero)

end Log

open Metric in
/-- **The comparison behind the removable singularity**, for a radial barrier `φ(|y|)` harmonic
and nonnegative on the punctured ball `B(0, r) ∖ {0}` and tending to `∞` at `0`: if `h` is harmonic
on the punctured ball, below `ε φ(|y|)` near `0` for every `ε > 0`, and below any `δ > 0` on the
spheres of radius close to `r`, then `h ≤ 0` in the punctured ball.  On the annulus `t < |y| < ρ`,
`h − ε φ(|y|)` is at most `δ − ε φ(ρ)` on both boundary spheres, so everywhere
(`le_of_forall_frontier_le`); let `ε → 0`, then `δ → 0`. -/
theorem le_zero_of_harmonicOnNhd_punctured_of_barrier {h : E → ℝ} {φ : ℝ → ℝ} {r : ℝ}
    (hh : HarmonicOnNhd h (ball 0 r \ {0}))
    (hφh : HarmonicOnNhd (fun y : E => φ ‖y‖) (ball 0 r \ {0}))
    (hφ0 : ∀ s, 0 < s → s < r → 0 ≤ φ s)
    (hφlim : Tendsto (fun y : E => φ ‖y‖) (𝓝[≠] 0) atTop)
    (hsmall : ∀ ε > 0, ∀ᶠ y in 𝓝[≠] 0, h y ≤ ε * φ ‖y‖)
    (hbdry : ∀ δ > 0, ∀ᶠ ρ in 𝓝[<] r, ∀ y : E, ‖y‖ = ρ → h y ≤ δ)
    {x : E} (hx0 : x ≠ 0) (hxr : ‖x‖ < r) : h x ≤ 0 := by
  set Φ : E → ℝ := fun y => φ ‖y‖
  have : Nontrivial E := ⟨⟨x, 0, hx0⟩⟩
  have hx0' : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hΦx : 0 ≤ Φ x := hφ0 _ hx0' hxr
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ρ, hρb, hρ⟩ := ((hbdry δ hδ).and (Ioo_mem_nhdsLT hxr)).exists
  obtain ⟨hxρ, hρr⟩ := hρ
  have hρ0 : 0 < ρ := (norm_nonneg x).trans_lt hxρ
  set Φρ : ℝ := φ ρ
  have hΦρ : 0 ≤ Φρ := hφ0 ρ hρ0 hρr
  suffices hε : ∀ ε > 0, h x ≤ δ + ε * Φ x by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h1 := hε (η / (Φ x + 1)) (by positivity)
    have h2 : η / (Φ x + 1) * Φ x ≤ η := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  intro ε hε
  -- a small inner radius `t`
  have hev := (hsmall (ε / 2) (by positivity)).and (hφlim.eventually_ge_atTop (2 * Φρ))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨τ, hτ, hτP⟩ := hev
  set t := min τ ‖x‖ / 2
  have ht0 : 0 < t := by positivity
  have htτ : t < τ := by
    have := min_le_left τ ‖x‖; simp only [t]; linarith
  have htx : t < ‖x‖ := by
    have := min_le_right τ ‖x‖; simp only [t]; linarith
  set A : Set E := {y | t < ‖y‖ ∧ ‖y‖ < ρ}
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAb : Bornology.IsBounded A :=
    isBounded_ball.subset fun y hy => mem_ball_zero_iff.2 hy.2
  have hcl : closure A ⊆ {y | t ≤ ‖y‖ ∧ ‖y‖ ≤ ρ} :=
    closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hsub : {y : E | t ≤ ‖y‖ ∧ ‖y‖ ≤ ρ} ⊆ ball 0 r \ {0} := fun y hy =>
    ⟨by simpa using hy.2.trans_lt hρr, fun h0 => by
      rw [Set.mem_singleton_iff] at h0; subst h0; simp at hy; linarith⟩
  set w : E → ℝ := h - ε • Φ
  have hw : HarmonicOnNhd w (ball 0 r \ {0}) := hh.sub (hφh.const_smul (c := ε))
  have key := le_of_forall_frontier_le hAo hAb (u := w) (M := δ - ε * Φρ)
    (hw.continuousOn.mono (hcl.trans hsub))
    (fun y hy => (hw y (hsub ⟨hy.1.le, hy.2.le⟩)).1)
    (fun y hy => ((hw y (hsub ⟨hy.1.le, hy.2.le⟩)).2.self_of_nhds).symm.le)
    ?_ (subset_closure ⟨htx, hxρ⟩)
  · have : 0 ≤ ε * Φρ := mul_nonneg hε.le hΦρ
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at key
    linarith
  · intro y hy
    have hyc := hcl (frontier_subset_closure hy)
    have hyA : y ∉ A := by
      rw [frontier, hAo.interior_eq] at hy; exact hy.2
    simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hyc.2 with hyρ | hyρ
    · have hΦy : Φ y = Φρ := by simp only [Φ, Φρ, hyρ]
      rw [hΦy]
      linarith [hρb y hyρ]
    · have hyt : ‖y‖ = t := by
        by_contra hne
        exact hyA ⟨lt_of_le_of_ne hyc.1 (Ne.symm hne), hyρ⟩
      have hy0 : y ≠ 0 := fun h0 => by subst h0; simp at hyt; linarith
      obtain ⟨h1, h2⟩ := hτP (by simpa [hyt] using htτ) hy0
      have : 0 ≤ ε * Φρ := mul_nonneg hε.le hΦρ
      nlinarith


open Metric in
/-- **The comparison behind the removable singularity**, `d = dim E ≥ 3`, with the Newtonian
potential `|y|^{2−d}` as barrier. -/
theorem le_zero_of_harmonicOnNhd_punctured (hd : 3 ≤ Module.finrank ℝ E) {h : E → ℝ} {r : ℝ}
    (hh : HarmonicOnNhd h (ball 0 r \ {0}))
    (hsmall : ∀ ε > 0, ∀ᶠ y in 𝓝[≠] 0,
      h y ≤ ε * (‖y‖ ^ 2) ^ ((2 - Module.finrank ℝ E) / 2 : ℝ))
    (hbdry : ∀ δ > 0, ∀ᶠ ρ in 𝓝[<] r, ∀ y : E, ‖y‖ = ρ → h y ≤ δ)
    {x : E} (hx0 : x ≠ 0) (hxr : ‖x‖ < r) : h x ≤ 0 := by
  have ha : ((2 - Module.finrank ℝ E) / 2 : ℝ) < 0 := by
    have : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    linarith
  exact le_zero_of_harmonicOnNhd_punctured_of_barrier (φ := fun s => (s ^ 2) ^ ((2 -
    Module.finrank ℝ E) / 2 : ℝ)) hh (harmonicOnNhd_norm_sq_rpow.mono fun y hy => hy.2)
    (fun s _ _ => Real.rpow_nonneg (by positivity) _) (tendsto_norm_sq_rpow_nhdsNE ha) hsmall
    hbdry hx0 hxr
end CliffordAnalysis
