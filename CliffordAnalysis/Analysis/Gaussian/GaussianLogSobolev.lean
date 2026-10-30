/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.GaussianConcentration
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog


/-!
# The Gaussian logarithmic Sobolev inequality

For `f` twice differentiable with `f′`, `f″` bounded and `0 < c ≤ f ≤ M`, Gross's inequality
`Ent_γ(f) = ∫ f log f dγ − (∫ f dγ) log (∫ f dγ) ≤ ½ ∫ f′²/f dγ`, by the semigroup argument of Bakry
and Émery along the Mehler representatives `u_t(x) = ∫ f(e^{−t} x + √(1 − e^{−2t}) y) dγ(y)` of
`Pₜ f`:

* `mehlerRep`, `hasDerivAt_mehlerRep` — **`u_t` solves the Ornstein–Uhlenbeck equation**
  `∂ₜ u = u″ − x u′`, `t > 0`, by differentiation under the integral and Gaussian integration by
  parts in `y` (`integral_id_mul_comp`);
* `hasDerivAt_mehlerRep_space`, `mehlerRep_mem_Icc`, `continuous_mehlerRep_time`,
  `tendsto_mehlerRep_atTop` — `u_t′ = e^{−t} u_t[f′]`, `c ≤ u_t ≤ M`, continuity in `t`, and
  `u_t → ∫ f dγ` as `t → ∞`;
* `entropyFlow`, `hasDerivAt_entropyFlow`, `integral_log_add_one_mul_eq` — **the entropy
  dissipation** `Φ′(t) = −∫ u_t′²/u_t dγ` for `Φ(t) = ∫ u_t log u_t dγ`;
* `sq_integral_comp_le_mul`, `integral_mehlerRep` — Cauchy–Schwarz along the fibre,
  `u_t′²/u_t ≤ e^{−2t} u_t[f′²/f]`, and the invariance `∫ u_t[h] dγ = ∫ h dγ`;
* `integral_mul_log_sub_le` — **the Gaussian logarithmic Sobolev inequality**: `Φ(t) +
  ½(1 − e^{−2t}) ∫ f′²/f dγ` increases on `[0, ∞)`;
* `integral_sq_mul_log_sq_sub_le` — Gross's form `Ent_γ(g²) ≤ 2 ∫ g′² dγ`;
* `integral_id_mul_exp_mul`, `integral_mul_log_sub_eq_exp` — **the constant `½` is sharp**: equality
  for `f = e^{a x}`, both sides `(a²/2) e^{a²/2}`;
* `gaussianReal_eq_map`, `integral_mul_log_sub_le_gaussianReal`,
  `integral_sq_sub_sq_integral_le_gaussianReal` — **every Gaussian `N(m, v)`**: `Ent(f) ≤ (v/2)
  ∫ f′²/f dN(m, v)` and `Var(f) ≤ v ∫ f′² dN(m, v)`, by `N(m, v) = (y ↦ m + √v y)_* γ`.
* `entropyFlow_sub_le`, `entropyFlow_sub_le_exp_mul` — **exponential decay of the entropy**:
  `Ent_γ(u_t) ≤ ½ ∫ u_t′²/u_t dγ = −½ Φ′(t)`, so `Ent_γ(u_t) ≤ e^{−2t} Ent_γ(f)`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory Filter Topology Set
open scoped NNReal

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- The Mehler representative `u_t(x) = ∫ f(e^{−t} x + √(1 − e^{−2t}) y) dγ(y)` of `Pₜ f`. -/
def mehlerRep (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂γ

/-- Gaussian integration by parts along `y ↦ h(a + b y)`: `∫ y h(a + b y) dγ = b ∫ h′(a + b y) dγ`,
for `h` with bounded derivative. -/
theorem integral_id_mul_comp {h h' : ℝ → ℝ} (hd : ∀ x, HasDerivAt h (h' x) x) {C : ℝ}
    (hC : ∀ x, |h' x| ≤ C) (a b : ℝ) :
    ∫ y, y * h (a + b * y) ∂γ = b * ∫ y, h' (a + b * y) ∂γ := by
  have hm : Measurable h' := (funext fun x => (hd x).deriv.symm : h' = deriv h) ▸ measurable_deriv h
  have hd' : ∀ y, HasDerivAt (fun y => h (a + b * y)) (b * h' (a + b * y)) y := fun y => by
    have := (hd (a + b * y)).comp y (((hasDerivAt_id y).const_mul b).const_add a)
    simp only [mul_one] at this
    rwa [mul_comm (h' _) b] at this
  have hh := memLp_comp_affine_of_hasDerivAt_bound hd hC a b
  have hg' : MemLp (fun y => b * h' (a + b * y)) 2 γ :=
    MemLp.of_bound ((hm.comp (by fun_prop)).const_mul b).aestronglyMeasurable (|b| * C)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _))
  have ibp := integral_aeval_hermite_mul_deriv hd' hh hg' 0
  simp only [hermite_zero, hermite_one, zero_add, map_one, one_mul, aeval_X] at ibp
  rw [integral_const_mul] at ibp
  exact ibp.symm

/-- `d/dt √(1 − e^{−2t}) = e^{−2t}/√(1 − e^{−2t})`, `t > 0`. -/
theorem hasDerivAt_sqrt_one_sub_exp {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t => √(1 - rexp (-(2 * t))))
      (rexp (-(2 * t)) / √(1 - rexp (-(2 * t)))) t := by
  have h1 : 0 < 1 - rexp (-(2 * t)) := by
    rw [sub_pos, Real.exp_lt_one_iff]; linarith
  have hf : HasDerivAt (fun t => 1 - rexp (-(2 * t))) (2 * rexp (-(2 * t))) t := by
    have h0 : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) t := by
      have h00 := ((hasDerivAt_id t).const_mul 2).neg
      convert h00 using 1
      · funext s; simp
      · ring
    have := h0.exp.const_sub 1
    convert this using 1; ring
  have h := hf.sqrt h1.ne'
  convert h using 1
  field_simp

/-- **The Mehler representative solves the Ornstein–Uhlenbeck equation**: for `f` with bounded
`f′`, `f″` and `t > 0`, `∂ₜ u_t(x) = e^{−2t} ∫ f″ − x e^{−t} ∫ f′`, i.e. `∂ₜ u = u″ − x u′`. -/
theorem hasDerivAt_mehlerRep {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t => mehlerRep f t x)
      (rexp (-(2 * t)) * ∫ y, f'' (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂γ -
        x * (rexp (-t) * ∫ y, f' (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂γ)) t := by
  have hm : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set r : ℝ → ℝ := fun t => rexp (-t)
  set b : ℝ → ℝ := fun t => √(1 - rexp (-(2 * t)))
  set b' : ℝ → ℝ := fun t => rexp (-(2 * t)) / √(1 - rexp (-(2 * t)))
  set B := (√(1 - rexp (-t)))⁻¹
  have hB : ∀ s ∈ Metric.ball t (t / 2), |b' s| ≤ B := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have h1 : rexp (-(2 * s)) ≤ rexp (-t) := Real.exp_le_exp.2 (by linarith)
    have h2 : 0 < 1 - rexp (-t) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
    have h3 : 0 < √(1 - rexp (-t)) := Real.sqrt_pos.2 h2
    have h4 : √(1 - rexp (-t)) ≤ √(1 - rexp (-(2 * s))) := Real.sqrt_le_sqrt (by linarith)
    simp only [b', B]
    rw [abs_div, abs_of_pos (Real.exp_pos _), abs_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ (h3.trans_le h4)]
    calc rexp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      _ = (√(1 - rexp (-t)))⁻¹ * √(1 - rexp (-t)) := (inv_mul_cancel₀ h3.ne').symm
      _ ≤ (√(1 - rexp (-t)))⁻¹ * √(1 - rexp (-(2 * s))) :=
          mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 h3.le)
  have hy : Integrable (fun y : ℝ => |y|) γ :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (x₀ := t)
    (F := fun s y => f (r s * x + b s * y))
    (F' := fun s y => f' (r s * x + b s * y) * (-(r s) * x + b' s * y))
    (bound := fun y => C * (|x| + B * |y|)) (Metric.ball_mem_nhds t (half_pos ht))
    (Eventually.of_forall fun s =>
      (integrable_comp_affine_of_hasDerivAt_bound hd hC _ _).1)
    (integrable_comp_affine_of_hasDerivAt_bound hd hC _ _)
    ((hm.comp (by fun_prop)).mul (by fun_prop)).aestronglyMeasurable
    (ae_of_all _ fun y s hs => by
      rw [Real.norm_eq_abs, abs_mul]
      have hr : |r s| ≤ 1 := by
        simp only [r]; rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith
      refine mul_le_mul (hC _) ?_ (abs_nonneg _) hC0
      calc |-(r s) * x + b' s * y| ≤ |-(r s) * x| + |b' s * y| := abs_add_le _ _
        _ = |r s| * |x| + |b' s| * |y| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ 1 * |x| + B * |y| := by
            gcongr
            exact hB s hs
        _ = |x| + B * |y| := by ring)
    (((integrable_const _).add (hy.const_mul B)).const_mul C)
    (ae_of_all _ fun y s hs => by
      have hs0 : 0 < s := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith
      have hrd : HasDerivAt r (-(r s)) s := by
        simp only [r]
        have := (hasDerivAt_id s).neg.exp
        simpa using this
      have hbd : HasDerivAt b (b' s) s := hasDerivAt_sqrt_one_sub_exp hs0
      exact (hd (r s * x + b s * y)).comp s ((hrd.mul_const x).add (hbd.mul_const y)))
  obtain ⟨-, h2⟩ := h
  have i1' : Integrable (fun y => f' (r t * x + b t * y)) γ :=
    (MemLp.of_bound (p := 2) (hm.comp (by fun_prop)).aestronglyMeasurable C
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC _)).integrable (by norm_num)
  have hy2 : MemLp (fun y : ℝ => y) 2 γ := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have i2 : Integrable (fun y => y * f' (r t * x + b t * y)) γ :=
    hy2.integrable_mul
      (MemLp.of_bound (p := 2) (hm.comp (by fun_prop)).aestronglyMeasurable C
        (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC (r t * x + b t * y)))
  have expand : ∀ y, f' (r t * x + b t * y) * (-(r t) * x + b' t * y) =
      -(r t * x) * f' (r t * x + b t * y) + b' t * (y * f' (r t * x + b t * y)) := fun y => by ring
  have e : ∫ y, f' (r t * x + b t * y) * (-(r t) * x + b' t * y) ∂γ =
      rexp (-(2 * t)) * ∫ y, f'' (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂γ -
        x * (rexp (-t) * ∫ y, f' (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) ∂γ) := by
    simp_rw [expand]
    rw [integral_add (i1'.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      integral_id_mul_comp hd' hC']
    have hbb : b' t * b t = rexp (-(2 * t)) := by
      simp only [b', b]
      have h1 : 0 < 1 - rexp (-(2 * t)) := by rw [sub_pos, Real.exp_lt_one_iff]; linarith
      field_simp
    simp only [r, b] at hbb ⊢
    rw [← mul_assoc, hbb]
    ring
  rw [e] at h2
  simp only [mehlerRep]
  exact h2

/-- `c ≤ u_t ≤ M` for `c ≤ f ≤ M`. -/
theorem mehlerRep_mem_Icc {f : ℝ → ℝ} (hfc : Continuous f) {c M : ℝ}
    (hf : ∀ x, f x ∈ Icc c M) (t x : ℝ) : mehlerRep f t x ∈ Icc c M := by
  have hint : Integrable (fun y => f (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)) γ :=
    Integrable.of_bound (C := max |c| |M|) (hfc.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_le]
        obtain ⟨h1, h2⟩ := hf (rexp (-t) * x + √(1 - rexp (-(2 * t))) * y)
        constructor
        · linarith [neg_abs_le c, le_max_left |c| |M|]
        · linarith [le_abs_self M, le_max_right |c| |M|])
  constructor
  · calc c = ∫ _, c ∂γ := by simp
      _ ≤ mehlerRep f t x := integral_mono (integrable_const _) hint fun y => (hf _).1
  · calc mehlerRep f t x ≤ ∫ _, M ∂γ := integral_mono hint (integrable_const _) fun y => (hf _).2
      _ = M := by simp

/-- `u₀ = f`. -/
theorem mehlerRep_zero {f : ℝ → ℝ} (x : ℝ) : mehlerRep f 0 x = f x := by
  simp [mehlerRep]

/-- `t ↦ u_t(x)` is continuous on all of `ℝ` for bounded continuous `f`. -/
theorem continuous_mehlerRep_time {f : ℝ → ℝ} (hfc : Continuous f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (x : ℝ) : Continuous fun t => mehlerRep f t x := by
  refine continuous_of_dominated (bound := fun _ => M)
    (fun t => (hfc.comp (by fun_prop)).aestronglyMeasurable)
    (fun t => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM _)
    (integrable_const _) (ae_of_all _ fun y => by fun_prop)

/-- `|u_t[g]| ≤ C` for `|g| ≤ C`. -/
theorem abs_mehlerRep_le {g : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |g x| ≤ C)
    (t x : ℝ) : |mehlerRep g t x| ≤ C := by
  rw [mehlerRep, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := C) (ae_of_all _ fun y => ?_)).trans (by simp)
  rw [Real.norm_eq_abs]; exact hC _

/-- `u_t[g]′ = e^{−t} u_t[g′]`. -/
theorem hasDerivAt_mehlerRep_space {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) {C : ℝ}
    (hC : ∀ x, |g' x| ≤ C) (t x : ℝ) :
    HasDerivAt (mehlerRep g t) (rexp (-t) * mehlerRep g' t x) x :=
  hasDerivAt_integral_comp_ornsteinUhlenbeck hd hC _ _ x

/-- The entropy along the semigroup, `Φ(t) = ∫ u_t log u_t dγ`. -/
def entropyFlow (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, mehlerRep f t x * Real.log (mehlerRep f t x) ∂γ

/-- `|log u + 1|` is bounded on `[c, M]`. -/
theorem abs_log_add_one_le {c M u : ℝ} (hc : 0 < c) (hu : u ∈ Icc c M) :
    |Real.log u + 1| ≤ max |Real.log c| |Real.log M| + 1 := by
  have h1 : Real.log c ≤ Real.log u := Real.log_le_log hc hu.1
  have h2 : Real.log u ≤ Real.log M := Real.log_le_log (hc.trans_le hu.1) hu.2
  refine (abs_add_le _ _).trans ?_
  rw [abs_one]
  gcongr
  rw [abs_le]
  constructor
  · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|]
  · linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]

/-- `u_t[g′]` is measurable, a derivative. -/
theorem measurable_mehlerRep_deriv {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) {C : ℝ}
    (hC : ∀ x, |g' x| ≤ C) (t : ℝ) : Measurable (mehlerRep g' t) := by
  have h : mehlerRep g' t = fun x => rexp t * deriv (mehlerRep g t) x := funext fun x => by
    rw [(hasDerivAt_mehlerRep_space hd hC t x).deriv, ← mul_assoc, ← Real.exp_add]; simp
  rw [h]
  exact (measurable_deriv _).const_mul _

/-- `u_t[g]` is continuous for `g` with bounded derivative. -/
theorem continuous_mehlerRep_space {g g' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x) {C : ℝ}
    (hC : ∀ x, |g' x| ≤ C) (t : ℝ) : Continuous (mehlerRep g t) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_mehlerRep_space hd hC t x).continuousAt

/-- `Φ′(t) = ∫ (log u_t + 1) ∂ₜ u_t dγ`, `t > 0`. -/
theorem hasDerivAt_entropyFlow {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (entropyFlow f) (∫ x, (Real.log (mehlerRep f t x) + 1) *
      (rexp (-(2 * t)) * mehlerRep f'' t x - x * (rexp (-t) * mehlerRep f' t x)) ∂γ) t := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hm' : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  have hm'' : Measurable f'' :=
    (funext fun x => (hd' x).deriv.symm : f'' = deriv f') ▸ measurable_deriv f'
  set K := max |Real.log c| |Real.log M| + 1
  have hK : 0 ≤ K := by positivity
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hy : Integrable (fun y : ℝ => |y|) γ :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  have hu : ∀ s x, mehlerRep f s x ∈ Icc c M := mehlerRep_mem_Icc hfc hf
  have hupos : ∀ s x, 0 < mehlerRep f s x := fun s x => hc.trans_le (hu s x).1
  have hint : ∀ s, Integrable (fun x => mehlerRep f s x * Real.log (mehlerRep f s x)) γ := fun s => by
    refine Integrable.of_bound (C := M * K)
      ((continuous_mehlerRep_space hd hC s).mul
        ((continuous_mehlerRep_space hd hC s).log fun x => (hupos s x).ne')).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hupos s x)]
    have h1 := abs_log_add_one_le hc (hu s x)
    have h2 : |Real.log (mehlerRep f s x)| ≤ K := by
      have l1 : Real.log c ≤ Real.log (mehlerRep f s x) := Real.log_le_log hc (hu s x).1
      have l2 : Real.log (mehlerRep f s x) ≤ Real.log M := Real.log_le_log (hupos s x) (hu s x).2
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|]
      · linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]
    exact mul_le_mul (hu s x).2 h2 (abs_nonneg _) ((hupos s x).le.trans (hu s x).2)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (x₀ := t)
    (F := fun s x => mehlerRep f s x * Real.log (mehlerRep f s x))
    (F' := fun s x => (Real.log (mehlerRep f s x) + 1) *
      (rexp (-(2 * s)) * mehlerRep f'' s x - x * (rexp (-s) * mehlerRep f' s x)))
    (bound := fun x => K * (C' + |x| * C)) (Metric.ball_mem_nhds t (half_pos ht))
    (Eventually.of_forall fun s => (hint s).1) (hint t)
    ((((continuous_mehlerRep_space hd hC t).log fun x => (hupos t x).ne').add_const 1).measurable.mul
      (((measurable_mehlerRep_deriv hd' hC' t).const_mul _).sub
        (measurable_id.mul ((continuous_mehlerRep_space hd' hC' t).measurable.const_mul _)))).aestronglyMeasurable
    (ae_of_all _ fun x s _ => by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (abs_log_add_one_le hc (hu s x)) ?_ (abs_nonneg _) hK
      have e1 : |rexp (-(2 * s)) * mehlerRep f'' s x| ≤ C' := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h2 := abs_mehlerRep_le hC' s x
        have h3 : rexp (-(2 * s)) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ s := by
            have := (Metric.mem_ball.1 ‹_›); rw [Real.dist_eq, abs_lt] at this; linarith
          linarith
        calc rexp (-(2 * s)) * |mehlerRep f'' s x| ≤ 1 * C' :=
              mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
          _ = C' := one_mul _
      have e2 : |rexp (-s) * mehlerRep f' s x| ≤ C := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have h2 := abs_mehlerRep_le hC s x
        have h3 : rexp (-s) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have : 0 ≤ s := by
            have := (Metric.mem_ball.1 ‹_›); rw [Real.dist_eq, abs_lt] at this; linarith
          linarith
        calc rexp (-s) * |mehlerRep f' s x| ≤ 1 * C := mul_le_mul h3 h2 (abs_nonneg _) zero_le_one
          _ = C := one_mul _
      calc |rexp (-(2 * s)) * mehlerRep f'' s x - x * (rexp (-s) * mehlerRep f' s x)|
          ≤ |rexp (-(2 * s)) * mehlerRep f'' s x| + |x * (rexp (-s) * mehlerRep f' s x)| :=
            abs_sub _ _
        _ ≤ C' + |x| * C := by
            rw [abs_mul x]
            exact add_le_add e1 (mul_le_mul_of_nonneg_left e2 (abs_nonneg x)))
    ((integrable_const _).add (hy.mul_const C) |>.const_mul K)
    (ae_of_all _ fun x s hs => by
      have hs0 : 0 < s := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith
      have h1 := hasDerivAt_mehlerRep hd hd' hC hC' hs0 x
      have h2 := (Real.hasDerivAt_mul_log (hupos s x).ne').comp s h1
      simp only [mehlerRep] at h2 ⊢
      exact h2)
  exact h.2

/-- **The entropy dissipation**: `∫ (log u + 1)(u″ − x u′) dγ = −∫ u′²/u dγ` for `u = u_t`,
`t ≥ 0`, by Gaussian integration by parts. -/
theorem integral_log_add_one_mul_eq {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ x, (Real.log (mehlerRep f t x) + 1) *
      (rexp (-(2 * t)) * mehlerRep f'' t x - x * (rexp (-t) * mehlerRep f' t x)) ∂γ =
      -∫ x, (rexp (-t) * mehlerRep f' t x) ^ 2 / mehlerRep f t x ∂γ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hm' : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  have hm'' : Measurable f'' :=
    (funext fun x => (hd' x).deriv.symm : f'' = deriv f') ▸ measurable_deriv f'
  set u := mehlerRep f t
  set A : ℝ → ℝ := fun x => rexp (-t) * mehlerRep f' t x
  set B : ℝ → ℝ := fun x => rexp (-(2 * t)) * mehlerRep f'' t x
  set K := max |Real.log c| |Real.log M| + 1
  have hK : 0 ≤ K := by positivity
  have hu : ∀ x, u x ∈ Icc c M := mehlerRep_mem_Icc hfc hf t
  have hupos : ∀ x, 0 < u x := fun x => hc.trans_le (hu x).1
  have huc : Continuous u := continuous_mehlerRep_space hd hC t
  have hAc : Continuous A := (continuous_mehlerRep_space hd' hC' t).const_mul _
  have hBm : Measurable B := (measurable_mehlerRep_deriv hd' hC' t).const_mul _
  have hud : ∀ x, HasDerivAt u (A x) x := hasDerivAt_mehlerRep_space hd hC t
  have hAd : ∀ x, HasDerivAt A (B x) x := fun x => by
    have := (hasDerivAt_mehlerRep_space hd' hC' t x).const_mul (rexp (-t))
    convert this using 1
    simp only [B]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have he1 : rexp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he2 : rexp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hA : ∀ x, |A x| ≤ C := fun x => by
    simp only [A]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he1 (abs_mehlerRep_le hC t x) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hB : ∀ x, |B x| ≤ C' := fun x => by
    simp only [B]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he2 (abs_mehlerRep_le hC' t x) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hL : ∀ x, |Real.log (u x) + 1| ≤ K := fun x => abs_log_add_one_le hc (hu x)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set g : ℝ → ℝ := fun x => (Real.log (u x) + 1) * A x
  set g' : ℝ → ℝ := fun x => A x / u x * A x + (Real.log (u x) + 1) * B x
  have hgd : ∀ x, HasDerivAt g (g' x) x := fun x =>
    (((hud x).log (hupos x).ne').add_const 1).mul (hAd x)
  have hlc : Continuous fun x => Real.log (u x) + 1 :=
    (huc.log fun x => (hupos x).ne').add_const 1
  have hg : MemLp g 2 γ := MemLp.of_bound (hlc.mul hAc).aestronglyMeasurable (K * C)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hL x) (hA x) (abs_nonneg _) hK)
  have hg'm : Measurable g' := (funext fun x => (hgd x).deriv.symm : g' = deriv g) ▸ measurable_deriv g
  have hAuA : ∀ x, |A x / u x * A x| ≤ C ^ 2 / c := fun x => by
    rw [abs_mul, abs_div, abs_of_pos (hupos x), div_mul_eq_mul_div, sq]
    exact div_le_div₀ (by positivity) (mul_le_mul (hA x) (hA x) (abs_nonneg _) hC0) hc (hu x).1
  have hg' : MemLp g' 2 γ := MemLp.of_bound hg'm.aestronglyMeasurable (C ^ 2 / c + K * C')
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add (hAuA x) ?_)
      rw [abs_mul]; exact mul_le_mul (hL x) (hB x) (abs_nonneg _) hK)
  have ibp := integral_aeval_hermite_mul_deriv hgd hg hg' 0
  simp only [hermite_zero, hermite_one, zero_add, map_one, one_mul, aeval_X] at ibp
  -- integrability
  have i1 : Integrable (fun x => (Real.log (u x) + 1) * B x) γ :=
    Integrable.of_bound (C := K * C') (hlc.measurable.mul hBm).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hL x) (hB x) (abs_nonneg _) hK)
  have hy2 : MemLp (fun y : ℝ => y) 2 γ := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have i2 : Integrable (fun x => x * g x) γ := hy2.integrable_mul hg
  have i3 : Integrable (fun x => A x / u x * A x) γ :=
    Integrable.of_bound (C := C ^ 2 / c) ((hAc.div huc fun x => (hupos x).ne').mul hAc).aestronglyMeasurable
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hAuA x)
  have e : ∀ x, (Real.log (u x) + 1) * (B x - x * A x) = (Real.log (u x) + 1) * B x - x * g x :=
    fun x => by simp only [g]; ring
  have e2 : ∀ x, A x ^ 2 / u x = A x / u x * A x := fun x => by ring
  change ∫ x, (Real.log (u x) + 1) * (B x - x * A x) ∂γ = -∫ x, A x ^ 2 / u x ∂γ
  simp_rw [e, e2]
  rw [integral_sub i1 i2, ← ibp, integral_add i3 i1]
  ring

/-- **Cauchy–Schwarz along the fibre**: `(∫ f′(z_y) dγ)² ≤ (∫ f′²/f (z_y) dγ) (∫ f(z_y) dγ)`, for
`f ≥ c > 0` continuous and `f′` bounded measurable, `z_y = a + b y`. -/
theorem sq_integral_comp_le_mul {f f' : ℝ → ℝ} (hfc : Continuous f) (hm : Measurable f')
    {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) (a b : ℝ) :
    (∫ y, f' (a + b * y) ∂γ) ^ 2 ≤
      (∫ y, f' (a + b * y) ^ 2 / f (a + b * y) ∂γ) * ∫ y, f (a + b * y) ∂γ := by
  have hpos : ∀ x, 0 < f x := fun x => hc.trans_le (hf x).1
  have hsq : ∀ x, √(f x) ^ 2 = f x := fun x => Real.sq_sqrt (hpos x).le
  have hsqpos : ∀ x, 0 < √(f x) := fun x => Real.sqrt_pos.2 (hpos x)
  have hma : Measurable fun y => f' (a + b * y) / √(f (a + b * y)) :=
    (hm.comp (by fun_prop)).div ((hfc.comp (by fun_prop)).sqrt).measurable
  have ha : MemLp (fun y => f' (a + b * y) / √(f (a + b * y))) 2 γ :=
    MemLp.of_bound hma.aestronglyMeasurable (C / √c) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hsqpos _)]
      exact div_le_div₀ ((abs_nonneg _).trans (hC 0)) (hC _) (Real.sqrt_pos.2 hc)
        (Real.sqrt_le_sqrt (hf _).1))
  have hb : MemLp (fun y => √(f (a + b * y))) 2 γ :=
    MemLp.of_bound ((hfc.comp (by fun_prop)).sqrt).aestronglyMeasurable (√M) (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hf _).2)
  have hcs := real_inner_mul_inner_self_le (ha.toLp _) (hb.toLp _)
  rw [inner_toLp_gaussianReal ha hb, inner_toLp_gaussianReal ha ha,
    inner_toLp_gaussianReal hb hb] at hcs
  have e1 : ∀ y, f' (a + b * y) / √(f (a + b * y)) * √(f (a + b * y)) = f' (a + b * y) :=
    fun y => div_mul_cancel₀ _ (hsqpos _).ne'
  have e2 : ∀ y, f' (a + b * y) / √(f (a + b * y)) * (f' (a + b * y) / √(f (a + b * y))) =
      f' (a + b * y) ^ 2 / f (a + b * y) := fun y => by
    rw [div_mul_div_comm, ← sq, ← sq, hsq]
  have e3 : ∀ y, √(f (a + b * y)) * √(f (a + b * y)) = f (a + b * y) := fun y => by
    rw [← sq, hsq]
  simp_rw [e1, e2, e3] at hcs
  rw [sq]; exact hcs

/-- **The invariance of `γ` for Mehler representatives**: `∫ u_t dγ = ∫ h dγ`, `h` bounded
measurable, `t ≥ 0`. -/
theorem integral_mehlerRep {h : ℝ → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ x, |h x| ≤ C) {t : ℝ}
    (ht : 0 ≤ t) : ∫ x, mehlerRep h t x ∂γ = ∫ x, h x ∂γ := by
  set a := rexp (-t)
  set b := √(1 - rexp (-(2 * t)))
  have ha2 : a ^ 2 = rexp (-(2 * t)) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hb2 : b ^ 2 = 1 - rexp (-(2 * t)) :=
    Real.sq_sqrt (by rw [sub_nonneg, Real.exp_le_one_iff]; linarith)
  have hab : a ^ 2 + b ^ 2 = 1 := by rw [ha2, hb2]; ring
  set φ : ℝ × ℝ → ℝ := fun q => a * q.1 + b * q.2
  have hφ : Measurable φ := by fun_prop
  have hint : Integrable (fun q => h (φ q)) ((γ).prod γ) :=
    Integrable.of_bound (C := C) (hm.comp hφ).aestronglyMeasurable
      (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hC _)
  calc ∫ x, mehlerRep h t x ∂γ = ∫ q, h (φ q) ∂((γ).prod γ) := (integral_prod _ hint).symm
    _ = ∫ z, h z ∂(((γ).prod γ).map φ) := (integral_map hφ.aemeasurable hm.aestronglyMeasurable).symm
    _ = ∫ x, h x ∂γ := by rw [map_prod_gaussianReal hab]

/-- `u_t[h]` is measurable for measurable `h`. -/
theorem measurable_mehlerRep {h : ℝ → ℝ} (hm : Measurable h) (t : ℝ) : Measurable (mehlerRep h t) :=
  (StronglyMeasurable.integral_prod_right' (ν := γ)
    (f := fun q : ℝ × ℝ => h (rexp (-t) * q.1 + √(1 - rexp (-(2 * t))) * q.2))
    (hm.comp (by fun_prop)).stronglyMeasurable).measurable

/-- `Φ` is continuous. -/
theorem continuous_entropyFlow {f : ℝ → ℝ} (hfc : Continuous f) {c M : ℝ} (hc : 0 < c)
    (hf : ∀ x, f x ∈ Icc c M) : Continuous (entropyFlow f) := by
  have hM : ∀ x, |f x| ≤ M := fun x => by
    rw [abs_of_pos (hc.trans_le (hf x).1)]; exact (hf x).2
  have hu : ∀ s x, mehlerRep f s x ∈ Icc c M := mehlerRep_mem_Icc hfc hf
  have hupos : ∀ s x, 0 < mehlerRep f s x := fun s x => hc.trans_le (hu s x).1
  set K := max |Real.log c| |Real.log M| + 1
  have hbd : ∀ s x, |mehlerRep f s x * Real.log (mehlerRep f s x)| ≤ M * K := fun s x => by
    rw [abs_mul, abs_of_pos (hupos s x)]
    have l1 : Real.log c ≤ Real.log (mehlerRep f s x) := Real.log_le_log hc (hu s x).1
    have l2 : Real.log (mehlerRep f s x) ≤ Real.log M := Real.log_le_log (hupos s x) (hu s x).2
    have h2 : |Real.log (mehlerRep f s x)| ≤ K := by
      rw [abs_le]
      constructor
      · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|]
      · linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]
    exact mul_le_mul (hu s x).2 h2 (abs_nonneg _) ((hupos s x).le.trans (hu s x).2)
  refine continuous_of_dominated (bound := fun _ => M * K)
    (fun s => ((measurable_mehlerRep hfc.measurable s).mul
      (measurable_mehlerRep hfc.measurable s).log).aestronglyMeasurable)
    (fun s => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hbd s x)
    (integrable_const _) (ae_of_all _ fun x => ?_)
  have h1 := continuous_mehlerRep_time hfc hM x
  exact h1.mul (h1.log fun s => (hupos s x).ne')

/-- `u_t(x) → ∫ f dγ` as `t → ∞`, for bounded continuous `f`. -/
theorem tendsto_mehlerRep_atTop {f : ℝ → ℝ} (hfc : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (x : ℝ) : Tendsto (fun t => mehlerRep f t x) atTop (𝓝 (∫ y, f y ∂γ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => M)
    (Eventually.of_forall fun t => (hfc.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hM _)
    (integrable_const _) (ae_of_all _ fun y => ?_)
  have h1 : Tendsto (fun t : ℝ => rexp (-t)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun t : ℝ => rexp (-(2 * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)
  have h3 : Tendsto (fun t : ℝ => √(1 - rexp (-(2 * t)))) atTop (𝓝 1) := by
    have := ((h2.const_sub 1).sqrt)
    simpa using this
  have h4 : Tendsto (fun t => rexp (-t) * x + √(1 - rexp (-(2 * t))) * y) atTop (𝓝 y) := by
    have := (h1.mul_const x).add (h3.mul_const y)
    simpa using this
  exact (hfc.tendsto y).comp h4

/-- **The Gaussian logarithmic Sobolev inequality** (Gross): for `f` twice differentiable with `f′`,
`f″` bounded and `0 < c ≤ f ≤ M`,
`∫ f log f dγ − (∫ f dγ) log (∫ f dγ) ≤ ½ ∫ f′²/f dγ`. The proof is Bakry–Émery's: along the
Mehler representatives `u_t` of `Pₜ f`, `Φ(t) = ∫ u_t log u_t dγ` has `Φ′ = −∫ u_t′²/u_t dγ ≥
−e^{−2t} ∫ f′²/f dγ` by the commutation `u_t′ = e^{−t} Pₜ f′` and Cauchy–Schwarz, so
`Φ + ½(1 − e^{−2t}) ∫ f′²/f dγ` increases from `∫ f log f dγ` to its limit `(∫ f) log (∫ f) +
½ ∫ f′²/f dγ`. -/
theorem integral_mul_log_sub_le {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) :
    ∫ x, f x * Real.log (f x) ∂γ - (∫ x, f x ∂γ) * Real.log (∫ x, f x ∂γ) ≤
      1 / 2 * ∫ x, f' x ^ 2 / f x ∂γ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hm' : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  have hpos : ∀ x, 0 < f x := fun x => hc.trans_le (hf x).1
  have hM : ∀ x, |f x| ≤ M := fun x => by rw [abs_of_pos (hpos x)]; exact (hf x).2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hu : ∀ s x, mehlerRep f s x ∈ Icc c M := mehlerRep_mem_Icc hfc hf
  have hupos : ∀ s x, 0 < mehlerRep f s x := fun s x => hc.trans_le (hu s x).1
  -- the Fisher information `I = ∫ f′²/f dγ`
  set h : ℝ → ℝ := fun z => f' z ^ 2 / f z
  have hhm : Measurable h := (hm'.pow_const 2).div hfc.measurable
  have hhb : ∀ z, |h z| ≤ C ^ 2 / c := fun z => by
    simp only [h]
    rw [abs_div, abs_of_pos (hpos z), abs_pow]
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (hC z) 2) hc (hf z).1
  set I := ∫ x, h x ∂γ
  have hI : 0 ≤ I := integral_nonneg fun x => div_nonneg (sq_nonneg _) (hpos x).le
  -- `Ψ(t) = Φ(t) + ½ (1 − e^{−2t}) I`
  set Ψ : ℝ → ℝ := fun t => entropyFlow f t + (1 - rexp (-(2 * t))) / 2 * I
  have hcont : Continuous Ψ :=
    (continuous_entropyFlow hfc hc hf).add (by fun_prop)
  have hderiv : ∀ t, 0 < t → HasDerivAt Ψ
      (-∫ x, (rexp (-t) * mehlerRep f' t x) ^ 2 / mehlerRep f t x ∂γ + rexp (-(2 * t)) * I) t :=
    fun t ht => by
    have h1 := hasDerivAt_entropyFlow hd hd' hC hC' hc hf ht
    rw [integral_log_add_one_mul_eq hd hd' hC hC' hc hf ht.le] at h1
    have h0 : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) t := by
      have h00 := ((hasDerivAt_id t).const_mul 2).neg
      convert h00 using 1
      · funext s; simp
      · ring
    have h2 := ((h0.exp.const_sub 1).div_const 2).mul_const I
    refine h1.add ?_
    convert h2 using 1
    ring
  have hnonneg : ∀ t, 0 < t → 0 ≤
      -∫ x, (rexp (-t) * mehlerRep f' t x) ^ 2 / mehlerRep f t x ∂γ + rexp (-(2 * t)) * I :=
    fun t ht => by
    have hQ : Integrable (fun x => rexp (-(2 * t)) * mehlerRep h t x) γ :=
      Integrable.of_bound (C := 1 * (C ^ 2 / c))
        ((measurable_mehlerRep hhm t).const_mul _).aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (Real.exp_le_one_iff.2 (by linarith)) (abs_mehlerRep_le hhb t x)
            (abs_nonneg _) zero_le_one)
    have hA : Integrable (fun x => (rexp (-t) * mehlerRep f' t x) ^ 2 / mehlerRep f t x) γ := by
      refine Integrable.of_bound (C := C ^ 2 / c)
        ((((continuous_mehlerRep_space hd' hC' t).const_mul _).pow 2).div
          (continuous_mehlerRep_space hd hC t) fun x => (hupos t x).ne').aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hupos t x), abs_pow, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      refine div_le_div₀ (by positivity) ?_ hc (hu t x).1
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      exact (mul_le_mul (Real.exp_le_one_iff.2 (by linarith)) (abs_mehlerRep_le hC t x)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hle : ∫ x, (rexp (-t) * mehlerRep f' t x) ^ 2 / mehlerRep f t x ∂γ ≤
        ∫ x, rexp (-(2 * t)) * mehlerRep h t x ∂γ := by
      refine integral_mono hA hQ fun x => ?_
      have hcs := sq_integral_comp_le_mul hfc hm' hC hc hf (rexp (-t) * x)
        (√(1 - rexp (-(2 * t))))
      change mehlerRep f' t x ^ 2 ≤ mehlerRep h t x * mehlerRep f t x at hcs
      rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -t = -(2 * t) by push_cast; ring,
        mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [div_le_iff₀ (hupos t x)]
      exact hcs
    rw [integral_const_mul, integral_mehlerRep hhm hhb ht.le] at hle
    linarith
  have hmono : MonotoneOn Ψ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont.continuousOn
      (fun t ht => (hderiv t (by rwa [interior_Ici] at ht)).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [interior_Ici] at ht
    rw [(hderiv t ht).deriv]
    exact hnonneg t ht
  -- `Ψ(0) = ∫ f log f dγ`
  have hΨ0 : Ψ 0 = ∫ x, f x * Real.log (f x) ∂γ := by
    simp only [Ψ, entropyFlow, mehlerRep_zero]; simp
  -- the limit of `Φ` at `∞`
  set m := ∫ x, f x ∂γ
  have hmpos : 0 < m := by
    calc 0 < c := hc
      _ = ∫ _, c ∂γ := by simp
      _ ≤ m := integral_mono (integrable_const _)
          (Integrable.of_bound (C := M) hfc.aestronglyMeasurable
            (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hM x)) fun x => (hf x).1
  set K := max |Real.log c| |Real.log M| + 1
  have hlim : Tendsto (entropyFlow f) atTop (𝓝 (m * Real.log m)) := by
    have h := tendsto_integral_filter_of_dominated_convergence (μ := γ) (l := atTop)
      (F := fun t x => mehlerRep f t x * Real.log (mehlerRep f t x))
      (f := fun _ => m * Real.log m) (bound := fun _ => M * K)
      (Eventually.of_forall fun s => ((measurable_mehlerRep hfc.measurable s).mul
        (measurable_mehlerRep hfc.measurable s).log).aestronglyMeasurable)
      (Eventually.of_forall fun s => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hupos s x)]
        have l1 : Real.log c ≤ Real.log (mehlerRep f s x) := Real.log_le_log hc (hu s x).1
        have l2 : Real.log (mehlerRep f s x) ≤ Real.log M := Real.log_le_log (hupos s x) (hu s x).2
        have h2 : |Real.log (mehlerRep f s x)| ≤ K := by
          rw [abs_le]
          constructor
          · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|]
          · linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]
        exact mul_le_mul (hu s x).2 h2 (abs_nonneg _) ((hupos s x).le.trans (hu s x).2))
      (integrable_const _)
      (ae_of_all _ fun x => by
        have h1 := tendsto_mehlerRep_atTop hfc hM x
        exact h1.mul (h1.log hmpos.ne'))
    have h2 : ∫ _ : ℝ, m * Real.log m ∂γ = m * Real.log m := by simp
    rw [h2] at h
    exact h
  -- conclusion
  have hbound : ∀ᶠ T in atTop, Ψ 0 ≤ entropyFlow f T + 1 / 2 * I := by
    filter_upwards [eventually_ge_atTop 0] with T hT
    have h1 := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hT) hT
    have h2 : (1 - rexp (-(2 * T))) / 2 * I ≤ 1 / 2 * I := by
      have : 0 < rexp (-(2 * T)) := Real.exp_pos _
      nlinarith
    simp only [Ψ] at h1 ⊢
    linarith
  have := ge_of_tendsto (hlim.add_const (1 / 2 * I)) hbound
  rw [hΨ0] at this
  linarith

/-- **The logarithmic Sobolev inequality in Gross's form**: `Ent_γ(g²) ≤ 2 ∫ g′² dγ` for `g` with
`g′`, `g″` bounded and `0 < c ≤ g ≤ M`; the inequality for `f = g²`, as `(g²)′²/g² = 4 g′²`. -/
theorem integral_sq_mul_log_sq_sub_le {g g' g'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt g (g' x) x)
    (hd' : ∀ x, HasDerivAt g' (g'' x) x) {C : ℝ} (hC : ∀ x, |g' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |g'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hg : ∀ x, g x ∈ Icc c M) :
    ∫ x, g x ^ 2 * Real.log (g x ^ 2) ∂γ -
        (∫ x, g x ^ 2 ∂γ) * Real.log (∫ x, g x ^ 2 ∂γ) ≤ 2 * ∫ x, g' x ^ 2 ∂γ := by
  have hpos : ∀ x, 0 < g x := fun x => hc.trans_le (hg x).1
  have hM : ∀ x, |g x| ≤ M := fun x => by rw [abs_of_pos (hpos x)]; exact (hg x).2
  have hd2 : ∀ x, HasDerivAt (fun x => g x ^ 2) (2 * g x * g' x) x := fun x => by
    exact ((hd x).pow 2).congr_deriv (by push_cast; ring)
  have hd2' : ∀ x, HasDerivAt (fun x => 2 * g x * g' x)
      (2 * (g' x * g' x + g x * g'' x)) x := fun x => by
    have := ((hd x).mul (hd' x)).const_mul 2
    exact (this.congr_deriv (by ring) : HasDerivAt (fun x => 2 * (g x * g' x)) _ x) |>.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)
  have h := integral_mul_log_sub_le hd2 hd2' (C := 2 * M * C)
    (fun x => by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul (hM x) (hC x) (abs_nonneg _) ((abs_nonneg _).trans (hM x))
      nlinarith)
    (C' := 2 * (C * C + M * C'))
    (fun x => by
      rw [abs_mul, abs_two]
      refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul (hC x) (hC x) (abs_nonneg _) ((abs_nonneg _).trans (hC x)))
        (mul_le_mul (hM x) (hC' x) (abs_nonneg _) ((abs_nonneg _).trans (hM x))))
    (c := c ^ 2) (M := M ^ 2) (by positivity)
    (fun x => ⟨pow_le_pow_left₀ hc.le (hg x).1 2, pow_le_pow_left₀ (hpos x).le (hg x).2 2⟩)
  have e : ∀ x, (2 * g x * g' x) ^ 2 / g x ^ 2 = 4 * g' x ^ 2 := fun x => by
    have := (hpos x).ne'
    field_simp; ring
  simp_rw [e] at h
  rw [integral_const_mul] at h
  linarith

/-- `∫ x e^{a x} dγ = a e^{a²/2}`, by Gaussian integration by parts. -/
theorem integral_id_mul_exp_mul (a : ℝ) : ∫ x, x * rexp (a * x) ∂γ = a * rexp (a ^ 2 / 2) := by
  have hd : ∀ x, HasDerivAt (fun x => rexp (a * x)) (a * rexp (a * x)) x := fun x => by
    have := ((hasDerivAt_id x).const_mul a).exp
    simpa [mul_comm] using this
  have ibp := integral_aeval_hermite_mul_deriv hd (memLp_exp_mul_gaussianReal a)
    ((memLp_exp_mul_gaussianReal a).const_mul a) 0
  simp only [hermite_zero, hermite_one, zero_add, map_one, one_mul, aeval_X] at ibp
  rw [← ibp, integral_const_mul, integral_exp_mul_gaussianReal]

/-- **The logarithmic Sobolev inequality is sharp**: exponentials attain it,
`∫ f log f dγ − (∫ f dγ) log (∫ f dγ) = ½ ∫ f′²/f dγ = (a²/2) e^{a²/2}` for `f = e^{a x}`. -/
theorem integral_mul_log_sub_eq_exp (a : ℝ) :
    ∫ x, rexp (a * x) * Real.log (rexp (a * x)) ∂γ -
        (∫ x, rexp (a * x) ∂γ) * Real.log (∫ x, rexp (a * x) ∂γ) =
      1 / 2 * ∫ x, (a * rexp (a * x)) ^ 2 / rexp (a * x) ∂γ := by
  have e1 : ∀ x, rexp (a * x) * Real.log (rexp (a * x)) = a * (x * rexp (a * x)) := fun x => by
    rw [Real.log_exp]; ring
  have e2 : ∀ x, (a * rexp (a * x)) ^ 2 / rexp (a * x) = a ^ 2 * rexp (a * x) := fun x => by
    have := Real.exp_pos (a * x)
    field_simp
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul, integral_id_mul_exp_mul, integral_exp_mul_gaussianReal,
    Real.log_exp]
  ring

/-- `N(m, v)` is the image of `γ` under `y ↦ m + √v y`. -/
theorem gaussianReal_eq_map (m : ℝ) (v : ℝ≥0) :
    gaussianReal m v = (γ).map (fun y => m + √(v : ℝ) * y) := by
  rw [show (fun y => m + √(v : ℝ) * y) = (m + ·) ∘ (√(v : ℝ) * ·) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_const_add]
  congr 1
  · ring
  · ext; simp [Real.sq_sqrt v.coe_nonneg]

/-- `∫ h dN(m, v) = ∫ h(m + √v y) dγ(y)`. -/
theorem integral_gaussianReal_eq {h : ℝ → ℝ} (hm : Measurable h) (m : ℝ) (v : ℝ≥0) :
    ∫ x, h x ∂(gaussianReal m v) = ∫ y, h (m + √(v : ℝ) * y) ∂γ := by
  rw [gaussianReal_eq_map, integral_map (by fun_prop) hm.aestronglyMeasurable]

/-- **The logarithmic Sobolev inequality for `N(m, v)`**: `Ent_{N(m,v)}(f) ≤ (v/2) ∫ f′²/f dN(m, v)`,
for `f` with `f′`, `f″` bounded and `0 < c ≤ f ≤ M`. -/
theorem integral_mul_log_sub_le_gaussianReal {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) (m : ℝ) (v : ℝ≥0) :
    ∫ x, f x * Real.log (f x) ∂(gaussianReal m v) -
        (∫ x, f x ∂(gaussianReal m v)) * Real.log (∫ x, f x ∂(gaussianReal m v)) ≤
      v / 2 * ∫ x, f' x ^ 2 / f x ∂(gaussianReal m v) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hm' : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  set σ := √(v : ℝ)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = v := Real.sq_sqrt v.coe_nonneg
  have hdg : ∀ y, HasDerivAt (fun y => f (m + σ * y)) (σ * f' (m + σ * y)) y := fun y => by
    have := (hd (m + σ * y)).comp y (((hasDerivAt_id y).const_mul σ).const_add m)
    simp only [mul_one] at this; rwa [mul_comm (f' _) σ] at this
  have hdg' : ∀ y, HasDerivAt (fun y => σ * f' (m + σ * y)) (σ * (σ * f'' (m + σ * y))) y :=
    fun y => by
    have := (hd' (m + σ * y)).comp y (((hasDerivAt_id y).const_mul σ).const_add m)
    simp only [mul_one] at this
    rw [mul_comm (f'' _) σ] at this
    exact this.const_mul σ
  have h := integral_mul_log_sub_le hdg hdg'
    (C := σ * C) (fun y => by rw [abs_mul, abs_of_nonneg hσ]; exact mul_le_mul_of_nonneg_left (hC _) hσ)
    (C' := σ * (σ * C')) (fun y => by
      rw [abs_mul, abs_of_nonneg hσ, abs_mul, abs_of_nonneg hσ]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC' _) hσ) hσ)
    hc (fun y => hf _)
  rw [integral_gaussianReal_eq (h := fun x => f x * Real.log (f x)) (hfc.measurable.mul hfc.measurable.log),
    integral_gaussianReal_eq (h := f) hfc.measurable,
    integral_gaussianReal_eq (h := fun x => f' x ^ 2 / f x) ((hm'.pow_const 2).div hfc.measurable)]
  have e : ∀ y, (σ * f' (m + σ * y)) ^ 2 / f (m + σ * y) = σ ^ 2 * (f' (m + σ * y) ^ 2 / f (m + σ * y)) :=
    fun y => by ring
  simp_rw [e] at h
  rw [integral_const_mul, hσ2] at h
  linarith

/-- **The Poincaré inequality for `N(m, v)`**: `Var_{N(m,v)}(f) ≤ v ∫ f′² dN(m, v)`, `f′` bounded. -/
theorem integral_sq_sub_sq_integral_le_gaussianReal {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    {C : ℝ} (hC : ∀ x, |f' x| ≤ C) (m : ℝ) (v : ℝ≥0) :
    ∫ x, f x ^ 2 ∂(gaussianReal m v) - (∫ x, f x ∂(gaussianReal m v)) ^ 2 ≤
      v * ∫ x, f' x ^ 2 ∂(gaussianReal m v) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hm' : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  have h := integral_sq_sub_sq_integral_comp_le hd hC 1 √(v : ℝ) m
  simp only [one_mul] at h
  rw [integral_gaussianReal_eq (h := fun x => f x ^ 2) (hfc.measurable.pow_const 2),
    integral_gaussianReal_eq (h := f) hfc.measurable,
    integral_gaussianReal_eq (h := fun x => f' x ^ 2) (hm'.pow_const 2)]
  rw [Real.sq_sqrt v.coe_nonneg] at h
  simpa using h

/-- **The logarithmic Sobolev inequality along the semigroup**: `Ent_γ(u_t) ≤ ½ ∫ u_t′²/u_t dγ`,
with `u_t′ = e^{−t} u_t[f′]`. -/
theorem entropyFlow_sub_le {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) {t : ℝ}
    (ht : 0 ≤ t) :
    entropyFlow f t - (∫ x, f x ∂γ) * Real.log (∫ x, f x ∂γ) ≤
      1 / 2 * ∫ x, (rexp (-t) * mehlerRep f' t x) ^ 2 / mehlerRep f t x ∂γ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hpos : ∀ x, 0 < f x := fun x => hc.trans_le (hf x).1
  have hM : ∀ x, |f x| ≤ M := fun x => by rw [abs_of_pos (hpos x)]; exact (hf x).2
  have hu1 : ∀ x, HasDerivAt (mehlerRep f t) (rexp (-t) * mehlerRep f' t x) x :=
    hasDerivAt_mehlerRep_space hd hC t
  have hu2 : ∀ x, HasDerivAt (fun x => rexp (-t) * mehlerRep f' t x)
      (rexp (-t) * (rexp (-t) * mehlerRep f'' t x)) x := fun x =>
    (hasDerivAt_mehlerRep_space hd' hC' t x).const_mul _
  have he : rexp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hC0' : 0 ≤ C' := (abs_nonneg _).trans (hC' 0)
  have h := integral_mul_log_sub_le hu1 hu2 (C := C)
    (fun x => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul he (abs_mehlerRep_le hC t x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
    (C' := C')
    (fun x => by
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_pos (Real.exp_pos _)]
      calc rexp (-t) * (rexp (-t) * |mehlerRep f'' t x|) ≤ 1 * (1 * C') := by
            gcongr; exact abs_mehlerRep_le hC' t x
        _ = C' := by ring)
    hc (mehlerRep_mem_Icc hfc hf t)
  rw [integral_mehlerRep hfc.measurable hM ht] at h
  exact h

/-- **Exponential decay of the entropy**: `Ent_γ(u_t) ≤ e^{−2t} Ent_γ(f)` for `t ≥ 0`, where
`Ent_γ(g) = ∫ g log g dγ − (∫ g dγ) log (∫ g dγ)` and `u_t` is the Mehler representative of `Pₜ f`,
for `f` with `f′`, `f″` bounded and `0 < c ≤ f ≤ M`: by the logarithmic Sobolev inequality for `u_t`,
`Ent(u_t) ≤ −½ Φ′(t)`, so `e^{2t} Ent(u_t)` decreases. -/
theorem entropyFlow_sub_le_exp_mul {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) {t : ℝ}
    (ht : 0 ≤ t) :
    entropyFlow f t - (∫ x, f x ∂γ) * Real.log (∫ x, f x ∂γ) ≤
      rexp (-(2 * t)) * (∫ x, f x * Real.log (f x) ∂γ -
        (∫ x, f x ∂γ) * Real.log (∫ x, f x ∂γ)) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  set m := ∫ x, f x ∂γ
  set G : ℝ → ℝ := fun s => rexp (2 * s) * (entropyFlow f s - m * Real.log m)
  have hcont : Continuous G := by
    have := continuous_entropyFlow hfc hc hf
    fun_prop
  have hderiv : ∀ s, 0 < s → HasDerivAt G (rexp (2 * s) * (2 * (entropyFlow f s - m * Real.log m) -
      ∫ x, (rexp (-s) * mehlerRep f' s x) ^ 2 / mehlerRep f s x ∂γ)) s := fun s hs => by
    have h1 := hasDerivAt_entropyFlow hd hd' hC hC' hc hf hs
    rw [integral_log_add_one_mul_eq hd hd' hC hC' hc hf hs.le] at h1
    have h2 : HasDerivAt (fun s : ℝ => rexp (2 * s)) (rexp (2 * s) * 2) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul 2).exp
    convert h2.mul (h1.sub_const (m * Real.log m)) using 1
    ring
  have hanti : AntitoneOn G (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont.continuousOn
      (fun s hs => (hderiv s (by rwa [interior_Ici] at hs)).differentiableAt.differentiableWithinAt)
      fun s hs => ?_
    rw [interior_Ici] at hs
    rw [(hderiv s hs).deriv]
    have := entropyFlow_sub_le hd hd' hC hC' hc hf hs.le
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have hG0 : G 0 = ∫ x, f x * Real.log (f x) ∂γ - m * Real.log m := by
    simp [G, entropyFlow, mehlerRep_zero]
  rw [hG0] at h
  simp only [G] at h
  have he : rexp (-(2 * t)) * rexp (2 * t) = 1 := by rw [← Real.exp_add]; simp
  calc entropyFlow f t - m * Real.log m
      = rexp (-(2 * t)) * (rexp (2 * t) * (entropyFlow f t - m * Real.log m)) := by
        rw [← mul_assoc, he, one_mul]
    _ ≤ rexp (-(2 * t)) * (∫ x, f x * Real.log (f x) ∂γ - m * Real.log m) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

end CliffordAnalysis
