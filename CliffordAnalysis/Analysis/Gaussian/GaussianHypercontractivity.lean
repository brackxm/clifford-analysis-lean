/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.GaussianLogSobolev
public import CliffordAnalysis.Analysis.Gaussian.HermiteChristoffelDarboux
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution


/-!
# Nelson's hypercontractivity theorem

For `f` twice differentiable with `f′`, `f″` bounded and `0 < c ≤ f ≤ M`, `p ≥ 1` and `t > 0`,
`‖Pₜ f‖_q ≤ ‖f‖_p` for `q = 1 + (p − 1) e^{2t}`, by Gross's argument from the logarithmic Sobolev
inequality of `Analysis/Gaussian/GaussianLogSobolev.lean`:

* `rpow_le_rpow_add_rpow`, `integral_rpow_mul_eq` — `∫ u^{q−1} (u″ − x u′) dγ = −(q − 1) ∫ u^{q−2} u′² dγ`
  for the Mehler representatives `u = u_t`, by Gaussian integration by parts;
* `lsi_mehlerRep_rpow` — the logarithmic Sobolev inequality for `u_t^q`:
  `q ∫ u^q log u dγ − N log N ≤ (q²/2) ∫ u^{q−2} u′² dγ`, `N = ∫ u^q dγ`;
* `grossExponent`, `grossNorm`, `hasDerivAt_grossNorm` — `q(t) = 1 + (p − 1) e^{2t}`,
  `N(t) = ∫ u_t^{q(t)} dγ` and its derivative;
* `grossLog`, `hasDerivAt_grossLog_nonpos` — **Gross's monotonicity**: `G = log N/q` has `G′ ≤ 0`,
  as `q′ = 2(q − 1)`;
* `grossNorm_rpow_le`, `integral_abs_ornsteinUhlenbeckSemigroup_rpow_le` — **hypercontractivity**
  `(∫ |Pₜ f|^q dγ)^{1/q} ≤ (∫ |f|^p dγ)^{1/p}`; the time is sharp
  (`Analysis/Gaussian/OrnsteinUhlenbeckKernel.lean`, `sub_one_le_exp_mul_sub_one`);
* `integral_rpow_rpow_le`, `integral_abs_ornsteinUhlenbeckSemigroup_rpow_le_of_le` — by Jensen, the
  same for every `1 ≤ q` with `q − 1 ≤ e^{2t} (p − 1)`;
* `bumpSeq`, `smoothSeq`, `exists_smooth_approx` — a measurable `G ≥ 0` in `L²(γ)` is an `L²(γ)` limit
  of smooth functions in the class above: truncations `min(G, n)` mollified by `ρ_k`, plus a constant;
* `eLpNorm_ornsteinUhlenbeckSemigroup_le_eLpNorm_two` — **hypercontractivity on `L²(γ)`**:
  `‖Pₜ F‖_q ≤ ‖F‖₂` for every `F ∈ L²(γ)` and `1 ≤ q ≤ 1 + e^{2t}`, by `|Pₜ F| ≤ Pₜ |F|`, the
  approximation, and the lower semicontinuity of `‖·‖_q` along an a.e. convergent subsequence;
* `eLpNorm_hermiteGaussLp`, `eLpNorm_hermiteGaussLp_le` — **the Hermite polynomials are
  hypercontractive**: `‖Heₙ‖_q ≤ (q − 1)^{n/2} √(n!) = (q − 1)^{n/2} ‖Heₙ‖₂`, `q > 2`;
* `chaosMultiplier`, `eLpNorm_le_of_inner_hermiteGaussLp_eq_zero`, `eLpNorm_eval_le` — **the
  hypercontractivity of the Wiener chaos**: `‖F‖_q ≤ (q − 1)^{n/2} ‖F‖₂` when `F` has no Hermite
  components above `n`, in particular for every polynomial of degree `≤ n`.

Classical (Nelson 1973, Gross 1975).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Real ProbabilityTheory Filter Topology Set

namespace CliffordAnalysis

local notation "γ" => gaussianReal 0 1

/-- `u^a ≤ c^a + M^a` for `u ∈ [c, M]`, `c > 0`, any real `a`. -/
theorem rpow_le_rpow_add_rpow {c M u : ℝ} (hc : 0 < c) (hu : u ∈ Icc c M) (a : ℝ) :
    u ^ a ≤ c ^ a + M ^ a := by
  have hu0 : 0 < u := hc.trans_le hu.1
  rcases le_total 0 a with ha | ha
  · have := Real.rpow_le_rpow hu0.le hu.2 ha
    linarith [Real.rpow_pos_of_pos hc a]
  · have := Real.rpow_le_rpow_of_nonpos hc hu.1 ha
    linarith [Real.rpow_pos_of_pos (hc.trans_le (hu.1.trans hu.2)) a]

/-- **Integration by parts for `u^{q−1}`**: `∫ u^{q−1} (u″ − x u′) dγ = −(q − 1) ∫ u^{q−2} u′² dγ`
for `u = u_t`, `t ≥ 0`. -/
theorem integral_rpow_mul_eq {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) {t : ℝ}
    (ht : 0 ≤ t) (q : ℝ) :
    ∫ x, mehlerRep f t x ^ (q - 1) *
      (rexp (-(2 * t)) * mehlerRep f'' t x - x * (rexp (-t) * mehlerRep f' t x)) ∂γ =
      -((q - 1) * ∫ x, mehlerRep f t x ^ (q - 1 - 1) * (rexp (-t) * mehlerRep f' t x) ^ 2 ∂γ) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  set u := mehlerRep f t
  set A : ℝ → ℝ := fun x => rexp (-t) * mehlerRep f' t x
  set B : ℝ → ℝ := fun x => rexp (-(2 * t)) * mehlerRep f'' t x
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
    exact (mul_le_mul he1 (abs_mehlerRep_le hC t x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hB : ∀ x, |B x| ≤ C' := fun x => by
    simp only [B]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he2 (abs_mehlerRep_le hC' t x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set R1 := c ^ (q - 1) + M ^ (q - 1)
  set R2 := c ^ (q - 1 - 1) + M ^ (q - 1 - 1)
  have hR1 : ∀ x, |u x ^ (q - 1)| ≤ R1 := fun x => by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hupos x) _)]; exact rpow_le_rpow_add_rpow hc (hu x) _
  have hR2 : ∀ x, |u x ^ (q - 1 - 1)| ≤ R2 := fun x => by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hupos x) _)]; exact rpow_le_rpow_add_rpow hc (hu x) _
  have hR10 : 0 ≤ R1 := (abs_nonneg _).trans (hR1 0)
  have hR20 : 0 ≤ R2 := (abs_nonneg _).trans (hR2 0)
  have hpc : Continuous fun x => u x ^ (q - 1) :=
    huc.rpow_const fun x => Or.inl (hupos x).ne'
  have hpc2 : Continuous fun x => u x ^ (q - 1 - 1) :=
    huc.rpow_const fun x => Or.inl (hupos x).ne'
  set g : ℝ → ℝ := fun x => u x ^ (q - 1) * A x
  set g' : ℝ → ℝ := fun x => A x * (q - 1) * u x ^ (q - 1 - 1) * A x + u x ^ (q - 1) * B x
  have hgd : ∀ x, HasDerivAt g (g' x) x := fun x =>
    ((hud x).rpow_const (Or.inl (hupos x).ne')).mul (hAd x)
  have hg : MemLp g 2 γ := MemLp.of_bound (hpc.mul hAc).aestronglyMeasurable (R1 * C)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hR1 x) (hA x) (abs_nonneg _) hR10)
  have hg'm : Measurable g' := (funext fun x => (hgd x).deriv.symm : g' = deriv g) ▸ measurable_deriv g
  have hg'b : ∀ x, |g' x| ≤ C * |q - 1| * R2 * C + R1 * C' := fun x => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_mul]
      gcongr
      · exact hA x
      · exact hR2 x
      · exact hA x
    · rw [abs_mul]; exact mul_le_mul (hR1 x) (hB x) (abs_nonneg _) hR10
  have hg' : MemLp g' 2 γ := MemLp.of_bound hg'm.aestronglyMeasurable _
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hg'b x)
  have ibp := integral_aeval_hermite_mul_deriv hgd hg hg' 0
  simp only [hermite_zero, hermite_one, zero_add, map_one, one_mul, aeval_X] at ibp
  have i1 : Integrable (fun x => u x ^ (q - 1) * B x) γ :=
    Integrable.of_bound (C := R1 * C') (hpc.measurable.mul hBm).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hR1 x) (hB x) (abs_nonneg _) hR10)
  have hy2 : MemLp (fun y : ℝ => y) 2 γ := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have i2 : Integrable (fun x => x * g x) γ := hy2.integrable_mul hg
  have i3 : Integrable (fun x => u x ^ (q - 1 - 1) * A x ^ 2) γ :=
    Integrable.of_bound (C := R2 * C ^ 2) (hpc2.mul (hAc.pow 2)).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul (hR2 x) (pow_le_pow_left₀ (abs_nonneg _) (hA x) 2) (by positivity) hR20)
  have e : ∀ x, u x ^ (q - 1) * (B x - x * A x) = u x ^ (q - 1) * B x - x * g x :=
    fun x => by simp only [g]; ring
  have e2 : ∀ x, g' x = (q - 1) * (u x ^ (q - 1 - 1) * A x ^ 2) + u x ^ (q - 1) * B x :=
    fun x => by simp only [g']; ring
  change ∫ x, u x ^ (q - 1) * (B x - x * A x) ∂γ =
    -((q - 1) * ∫ x, u x ^ (q - 1 - 1) * A x ^ 2 ∂γ)
  simp_rw [e]
  rw [integral_sub i1 i2, ← ibp]
  simp_rw [e2]
  rw [integral_add (i3.const_mul _) i1, integral_const_mul]
  ring

/-- **The logarithmic Sobolev inequality for `u_t^q`**, `q ≥ 1`, `t ≥ 0`:
`q ∫ u^q log u dγ − N log N ≤ (q²/2) ∫ u^{q−2} u′² dγ`, `N = ∫ u^q dγ`. -/
theorem lsi_mehlerRep_rpow {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) {t : ℝ}
    (ht : 0 ≤ t) {q : ℝ} (hq : 1 ≤ q) :
    q * ∫ x, mehlerRep f t x ^ q * Real.log (mehlerRep f t x) ∂γ -
      (∫ x, mehlerRep f t x ^ q ∂γ) * Real.log (∫ x, mehlerRep f t x ^ q ∂γ) ≤
      q ^ 2 / 2 * ∫ x, mehlerRep f t x ^ (q - 1 - 1) * (rexp (-t) * mehlerRep f' t x) ^ 2 ∂γ := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  set u := mehlerRep f t
  set A : ℝ → ℝ := fun x => rexp (-t) * mehlerRep f' t x
  set B : ℝ → ℝ := fun x => rexp (-(2 * t)) * mehlerRep f'' t x
  have hu : ∀ x, u x ∈ Icc c M := mehlerRep_mem_Icc hfc hf t
  have hupos : ∀ x, 0 < u x := fun x => hc.trans_le (hu x).1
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
    exact (mul_le_mul he1 (abs_mehlerRep_le hC t x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hB : ∀ x, |B x| ≤ C' := fun x => by
    simp only [B]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul he2 (abs_mehlerRep_le hC' t x) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hq0 : 0 ≤ q := by linarith
  set R1 := c ^ (q - 1) + M ^ (q - 1)
  set R2 := c ^ (q - 1 - 1) + M ^ (q - 1 - 1)
  have hR1 : ∀ x, |u x ^ (q - 1)| ≤ R1 := fun x => by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hupos x) _)]; exact rpow_le_rpow_add_rpow hc (hu x) _
  have hR2 : ∀ x, |u x ^ (q - 1 - 1)| ≤ R2 := fun x => by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hupos x) _)]; exact rpow_le_rpow_add_rpow hc (hu x) _
  have hR10 : 0 ≤ R1 := (abs_nonneg _).trans (hR1 0)
  -- `g = u^q` and its derivatives
  set g : ℝ → ℝ := fun x => u x ^ q
  set g' : ℝ → ℝ := fun x => A x * q * u x ^ (q - 1)
  set g'' : ℝ → ℝ := fun x => B x * q * u x ^ (q - 1) + A x * q * (A x * (q - 1) * u x ^ (q - 1 - 1))
  have hgd : ∀ x, HasDerivAt g (g' x) x := fun x => (hud x).rpow_const (Or.inl (hupos x).ne')
  have hgd' : ∀ x, HasDerivAt g' (g'' x) x := fun x =>
    ((hAd x).mul_const q).mul ((hud x).rpow_const (Or.inl (hupos x).ne'))
  have hg'b : ∀ x, |g' x| ≤ C * q * R1 := fun x => by
    simp only [g']
    rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    gcongr
    · exact hA x
    · exact hR1 x
  have hg''b : ∀ x, |g'' x| ≤ C' * q * R1 + C * q * (C * |q - 1| * R2) := fun x => by
    simp only [g'']
    have hC'0 : 0 ≤ C' := (abs_nonneg _).trans (hB 0)
    have hR20 : 0 ≤ R2 := (abs_nonneg _).trans (hR2 0)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul (B x * q), abs_mul (B x) q, abs_of_nonneg hq0]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hB x) hq0) (hR1 x) (abs_nonneg _)
        (mul_nonneg hC'0 hq0)
    · rw [abs_mul (A x * q), abs_mul (A x) q, abs_of_nonneg hq0, abs_mul (A x * (q - 1)),
        abs_mul (A x) (q - 1)]
      have i1 : |A x| * |q - 1| * |u x ^ (q - 1 - 1)| ≤ C * |q - 1| * R2 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hA x) (abs_nonneg _)) (hR2 x) (abs_nonneg _)
          (mul_nonneg hC0 (abs_nonneg _))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hA x) hq0) i1 (by positivity)
        (mul_nonneg hC0 hq0)
  have hgI : ∀ x, g x ∈ Icc (c ^ q) (M ^ q) := fun x =>
    ⟨Real.rpow_le_rpow hc.le (hu x).1 hq0, Real.rpow_le_rpow (hupos x).le (hu x).2 hq0⟩
  have hlsi := integral_mul_log_sub_le hgd hgd' hg'b hg''b (Real.rpow_pos_of_pos hc q) hgI
  -- rewrite the two sides
  have e1 : ∀ x, g x * Real.log (g x) = q * (u x ^ q * Real.log (u x)) := fun x => by
    simp only [g]; rw [Real.log_rpow (hupos x)]; ring
  have e2 : ∀ x, g' x ^ 2 / g x = q ^ 2 * (u x ^ (q - 1 - 1) * A x ^ 2) := fun x => by
    simp only [g', g]
    have h1 : u x ^ (q - 1) = u x ^ (q - 1 - 1) * u x := by
      rw [← Real.rpow_add_one (hupos x).ne']; ring_nf
    have h2 : u x ^ q = u x ^ (q - 1 - 1) * u x * u x := by
      rw [← Real.rpow_add_one (hupos x).ne', ← Real.rpow_add_one (hupos x).ne']; ring_nf
    have hw : 0 < u x ^ (q - 1 - 1) := Real.rpow_pos_of_pos (hupos x) _
    have hu0 : u x ≠ 0 := (hupos x).ne'
    rw [h1, h2]
    field_simp
  simp_rw [e1, e2] at hlsi
  rw [integral_const_mul, integral_const_mul] at hlsi
  linarith

/-- `u^a ≤ (max M 1)^Q` for `u ∈ (0, M]`, `0 ≤ a ≤ Q`. -/
theorem rpow_le_max_one_rpow {u M a Q : ℝ} (hu : 0 < u) (huM : u ≤ M) (ha : 0 ≤ a)
    (haQ : a ≤ Q) : u ^ a ≤ (max M 1) ^ Q :=
  (Real.rpow_le_rpow hu.le (huM.trans (le_max_left _ _)) ha).trans
    (Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) haQ)

/-- The exponent `q(t) = 1 + (p − 1) e^{2t}` of Gross's argument. -/
def grossExponent (p t : ℝ) : ℝ := 1 + (p - 1) * rexp (2 * t)

/-- `q′ = 2(q − 1)`. -/
theorem hasDerivAt_grossExponent (p t : ℝ) :
    HasDerivAt (grossExponent p) (2 * (grossExponent p t - 1)) t := by
  have := (((hasDerivAt_id t).const_mul 2).exp.const_mul (p - 1)).const_add 1
  convert this using 1
  · funext s; simp [grossExponent]
  · simp [grossExponent]; ring

/-- `N(t) = ∫ u_t^{q(t)} dγ`. -/
def grossNorm (f : ℝ → ℝ) (p t : ℝ) : ℝ := ∫ x, mehlerRep f t x ^ grossExponent p t ∂γ

/-- `N′(t) = ∫ (∂ₜ u) q u^{q−1} + q′ u^q log u dγ`, `t > 0`, `p ≥ 1`. -/
theorem hasDerivAt_grossNorm {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) {p : ℝ}
    (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (grossNorm f p)
      (∫ x, (rexp (-(2 * t)) * mehlerRep f'' t x - x * (rexp (-t) * mehlerRep f' t x)) *
          grossExponent p t * mehlerRep f t x ^ (grossExponent p t - 1) +
        2 * (grossExponent p t - 1) * mehlerRep f t x ^ grossExponent p t *
          Real.log (mehlerRep f t x) ∂γ) t := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hm' : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  have hm'' : Measurable f'' :=
    (funext fun x => (hd' x).deriv.symm : f'' = deriv f') ▸ measurable_deriv f'
  have hu : ∀ s x, mehlerRep f s x ∈ Icc c M := mehlerRep_mem_Icc hfc hf
  have hupos : ∀ s x, 0 < mehlerRep f s x := fun s x => hc.trans_le (hu s x).1
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have hC'0 : 0 ≤ C' := (abs_nonneg _).trans (hC' 0)
  set K := max |Real.log c| |Real.log M| + 1
  have hK : 0 ≤ K := by positivity
  set Q := grossExponent p (2 * t)
  set W := (max M 1) ^ Q
  have hq1 : ∀ s, 1 ≤ grossExponent p s := fun s => by
    simp only [grossExponent]; have := Real.exp_pos (2 * s); nlinarith
  have hqQ : ∀ s ∈ Metric.ball t (t / 2), grossExponent p s ≤ Q := fun s hs => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    simp only [Q, grossExponent]
    have := Real.exp_le_exp.2 (show 2 * s ≤ 2 * (2 * t) by linarith)
    nlinarith
  have hW : ∀ s x, s ∈ Metric.ball t (t / 2) → ∀ a, 0 ≤ a → a ≤ grossExponent p s →
      mehlerRep f s x ^ a ≤ W := fun s x hs a ha haq =>
    rpow_le_max_one_rpow (hupos s x) (hu s x).2 ha (haq.trans (hqQ s hs))
  have hW0 : 0 ≤ W := by positivity
  have hy : Integrable (fun y : ℝ => |y|) γ :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  have hint : ∀ s, Integrable (fun x => mehlerRep f s x ^ grossExponent p s) γ := fun s =>
    Integrable.of_bound (C := c ^ grossExponent p s + M ^ grossExponent p s)
      ((continuous_mehlerRep_space hd hC s).rpow_const fun x => Or.inl (hupos s x).ne').aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hupos s x) _)]
        exact rpow_le_rpow_add_rpow hc (hu s x) _)
  have hlog : ∀ s x, |Real.log (mehlerRep f s x)| ≤ K := fun s x => by
    have l1 : Real.log c ≤ Real.log (mehlerRep f s x) := Real.log_le_log hc (hu s x).1
    have l2 : Real.log (mehlerRep f s x) ≤ Real.log M := Real.log_le_log (hupos s x) (hu s x).2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|]
    · linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]
  have hdu : ∀ s x, s ∈ Metric.ball t (t / 2) →
      |rexp (-(2 * s)) * mehlerRep f'' s x - x * (rexp (-s) * mehlerRep f' s x)| ≤
        C' + |x| * C := fun s x hs => by
    have hs0 : 0 ≤ s := by rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith
    have e1 : |rexp (-(2 * s)) * mehlerRep f'' s x| ≤ C' := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (Real.exp_le_one_iff.2 (by linarith)) (abs_mehlerRep_le hC' s x)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have e2 : |rexp (-s) * mehlerRep f' s x| ≤ C := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (Real.exp_le_one_iff.2 (by linarith)) (abs_mehlerRep_le hC s x)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc _ ≤ |rexp (-(2 * s)) * mehlerRep f'' s x| + |x * (rexp (-s) * mehlerRep f' s x)| :=
          abs_sub _ _
      _ ≤ C' + |x| * C := by
          rw [abs_mul x]; exact add_le_add e1 (mul_le_mul_of_nonneg_left e2 (abs_nonneg x))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := γ) (x₀ := t)
    (F := fun s x => mehlerRep f s x ^ grossExponent p s)
    (F' := fun s x => (rexp (-(2 * s)) * mehlerRep f'' s x - x * (rexp (-s) * mehlerRep f' s x)) *
          grossExponent p s * mehlerRep f s x ^ (grossExponent p s - 1) +
        2 * (grossExponent p s - 1) * mehlerRep f s x ^ grossExponent p s *
          Real.log (mehlerRep f s x))
    (bound := fun x => (C' + |x| * C) * Q * W + 2 * (Q - 1) * W * K)
    (Metric.ball_mem_nhds t (half_pos ht))
    (Eventually.of_forall fun s => (hint s).1) (hint t)
    (((((measurable_mehlerRep_deriv hd' hC' t).const_mul _).sub
        (measurable_id.mul ((continuous_mehlerRep_space hd' hC' t).measurable.const_mul _))).mul_const
          _).mul ((continuous_mehlerRep_space hd hC t).rpow_const fun x =>
            Or.inl (hupos t x).ne').measurable |>.add
      ((((continuous_mehlerRep_space hd hC t).rpow_const fun x =>
          Or.inl (hupos t x).ne').measurable.const_mul _).mul
        ((continuous_mehlerRep_space hd hC t).log fun x => (hupos t x).ne').measurable)).aestronglyMeasurable
    (ae_of_all _ fun x s hs => by
      have hq := hq1 s
      have hQs := hqQ s hs
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < grossExponent p s),
          abs_of_pos (Real.rpow_pos_of_pos (hupos s x) _)]
        exact mul_le_mul (mul_le_mul (hdu s x hs) hQs (by linarith) (by positivity))
          (hW s x hs _ (by linarith) (by linarith)) (Real.rpow_pos_of_pos (hupos s x) _).le
          (mul_nonneg (by positivity) (by linarith [hq1 (2 * t)]))
      · rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hupos s x) _),
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg (by linarith : 0 ≤ grossExponent p s - 1)]
        exact mul_le_mul (mul_le_mul (by linarith) (hW s x hs _ (by linarith) le_rfl)
          (Real.rpow_pos_of_pos (hupos s x) _).le (by nlinarith)) (hlog s x) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (by linarith [hq1 (2 * t)])) hW0))
    ((((integrable_const C').add (hy.mul_const C)).mul_const _).mul_const _ |>.add (integrable_const _))
    (ae_of_all _ fun x s hs => by
      have hs0 : 0 < s := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs; linarith
      exact (hasDerivAt_mehlerRep hd hd' hC hC' hs0 x).rpow (hasDerivAt_grossExponent p s)
        (hupos s x))
  exact h.2

/-- `q(t) ≥ 1` for `p ≥ 1`. -/
theorem one_le_grossExponent {p : ℝ} (hp : 1 ≤ p) (s : ℝ) : 1 ≤ grossExponent p s := by
  simp only [grossExponent]; have := Real.exp_pos (2 * s); nlinarith

/-- `N(t) > 0`. -/
theorem grossNorm_pos {f : ℝ → ℝ} (hfc : Continuous f) {c M : ℝ} (hc : 0 < c)
    (hf : ∀ x, f x ∈ Icc c M) (p s : ℝ) : 0 < grossNorm f p s := by
  have hu : ∀ x, mehlerRep f s x ∈ Icc c M := mehlerRep_mem_Icc hfc hf s
  have hupos : ∀ x, 0 < mehlerRep f s x := fun x => hc.trans_le (hu x).1
  have hint : Integrable (fun x => mehlerRep f s x ^ grossExponent p s) γ :=
    Integrable.of_bound (C := c ^ grossExponent p s + M ^ grossExponent p s)
      ((measurable_mehlerRep hfc.measurable s).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hupos x) _)]
        exact rpow_le_rpow_add_rpow hc (hu x) _)
  refine (integral_pos_iff_support_of_nonneg (fun x => (Real.rpow_pos_of_pos (hupos x) _).le)
    hint).2 ?_
  have : Function.support (fun x => mehlerRep f s x ^ grossExponent p s) = univ :=
    Set.eq_univ_of_forall fun x => (Real.rpow_pos_of_pos (hupos x) _).ne'
  rw [this, measure_univ]; exact one_pos

/-- `G(t) = log N(t) / q(t) = log ‖u_t‖_{q(t)}`. -/
def grossLog (f : ℝ → ℝ) (p t : ℝ) : ℝ := Real.log (grossNorm f p t) / grossExponent p t

/-- **Gross's monotonicity**: `G′(t) ≤ 0` for `t > 0`, by the logarithmic Sobolev inequality for
`u_t^{q(t)}` and `q′ = 2(q − 1)`. -/
theorem hasDerivAt_grossLog_nonpos {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) {p : ℝ}
    (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) :
    ∃ d, HasDerivAt (grossLog f p) d t ∧ d ≤ 0 := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hm' : Measurable f' := (funext fun x => (hd x).deriv.symm : f' = deriv f) ▸ measurable_deriv f
  set q := grossExponent p t
  have hq1 : 1 ≤ q := one_le_grossExponent hp t
  set N := grossNorm f p t
  have hN : 0 < N := grossNorm_pos hfc hc hf p t
  have hN' := hasDerivAt_grossNorm hd hd' hC hC' hc hf hp ht
  set N' := ∫ x, (rexp (-(2 * t)) * mehlerRep f'' t x - x * (rexp (-t) * mehlerRep f' t x)) *
          grossExponent p t * mehlerRep f t x ^ (grossExponent p t - 1) +
        2 * (grossExponent p t - 1) * mehlerRep f t x ^ grossExponent p t *
          Real.log (mehlerRep f t x) ∂γ
  have hG := ((hN'.log hN.ne').div (hasDerivAt_grossExponent p t) (by linarith : q ≠ 0))
  refine ⟨_, hG, ?_⟩
  -- the two integrals in `N′`
  set u := mehlerRep f t
  have hu : ∀ x, u x ∈ Icc c M := mehlerRep_mem_Icc hfc hf t
  have hupos : ∀ x, 0 < u x := fun x => hc.trans_le (hu x).1
  set J := ∫ x, u x ^ (q - 1 - 1) * (rexp (-t) * mehlerRep f' t x) ^ 2 ∂γ
  set L := ∫ x, u x ^ q * Real.log (u x) ∂γ
  have hJ : 0 ≤ J := integral_nonneg fun x =>
    mul_nonneg (Real.rpow_pos_of_pos (hupos x) _).le (sq_nonneg _)
  have hibp := integral_rpow_mul_eq hd hd' hC hC' hc hf ht.le q
  have hlsi := lsi_mehlerRep_rpow hd hd' hC hC' hc hf ht.le hq1
  -- integrability of the two parts
  set K := max |Real.log c| |Real.log M| + 1
  have he1 : rexp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have he2 : rexp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hm'' : Measurable f'' :=
    (funext fun x => (hd' x).deriv.symm : f'' = deriv f') ▸ measurable_deriv f'
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set R1 := c ^ (q - 1) + M ^ (q - 1)
  set R := c ^ q + M ^ q
  have hR1 : ∀ x, |u x ^ (q - 1)| ≤ R1 := fun x => by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hupos x) _)]; exact rpow_le_rpow_add_rpow hc (hu x) _
  have hR : ∀ x, |u x ^ q| ≤ R := fun x => by
    rw [abs_of_pos (Real.rpow_pos_of_pos (hupos x) _)]; exact rpow_le_rpow_add_rpow hc (hu x) _
  have hR10 : 0 ≤ R1 := (abs_nonneg _).trans (hR1 0)
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hlog : ∀ x, |Real.log (u x)| ≤ K := fun x => by
    have l1 : Real.log c ≤ Real.log (u x) := Real.log_le_log hc (hu x).1
    have l2 : Real.log (u x) ≤ Real.log M := Real.log_le_log (hupos x) (hu x).2
    rw [abs_le]
    constructor
    · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log M|]
    · linarith [le_abs_self (Real.log M), le_max_right |Real.log c| |Real.log M|]
  have hdu : ∀ x, |rexp (-(2 * t)) * mehlerRep f'' t x - x * (rexp (-t) * mehlerRep f' t x)| ≤
      C' + |x| * C := fun x => by
    have e1 : |rexp (-(2 * t)) * mehlerRep f'' t x| ≤ C' := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul he2 (abs_mehlerRep_le hC' t x) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have e2 : |rexp (-t) * mehlerRep f' t x| ≤ C := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul he1 (abs_mehlerRep_le hC t x) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    calc _ ≤ |rexp (-(2 * t)) * mehlerRep f'' t x| + |x * (rexp (-t) * mehlerRep f' t x)| :=
          abs_sub _ _
      _ ≤ C' + |x| * C := by
          rw [abs_mul x]; exact add_le_add e1 (mul_le_mul_of_nonneg_left e2 (abs_nonneg x))
  have hy : Integrable (fun y : ℝ => |y|) γ :=
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  have huc : Continuous u := continuous_mehlerRep_space hd hC t
  have i1 : Integrable (fun x => u x ^ (q - 1) * (rexp (-(2 * t)) * mehlerRep f'' t x -
      x * (rexp (-t) * mehlerRep f' t x))) γ := by
    refine Integrable.mono' (((integrable_const C').add (hy.mul_const C)).const_mul R1)
      ((huc.rpow_const fun x => Or.inl (hupos x).ne').measurable.mul
        (((measurable_mehlerRep_deriv hd' hC' t).const_mul _).sub
          (measurable_id.mul ((continuous_mehlerRep_space hd' hC' t).measurable.const_mul _)))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hR1 x) (hdu x) (abs_nonneg _) hR10
  have i2 : Integrable (fun x => u x ^ q * Real.log (u x)) γ :=
    Integrable.of_bound (C := R * K) ((huc.rpow_const fun x => Or.inl (hupos x).ne').mul
      (huc.log fun x => (hupos x).ne')).aestronglyMeasurable (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hR x) (hlog x) (abs_nonneg _) hR0)
  have hN'eq : N' = q * (-((q - 1) * J)) + 2 * (q - 1) * L := by
    have e : ∀ x, (rexp (-(2 * t)) * mehlerRep f'' t x - x * (rexp (-t) * mehlerRep f' t x)) *
          grossExponent p t * mehlerRep f t x ^ (grossExponent p t - 1) +
        2 * (grossExponent p t - 1) * mehlerRep f t x ^ grossExponent p t *
          Real.log (mehlerRep f t x) =
        q * (u x ^ (q - 1) * (rexp (-(2 * t)) * mehlerRep f'' t x -
          x * (rexp (-t) * mehlerRep f' t x))) + 2 * (q - 1) * (u x ^ q * Real.log (u x)) :=
      fun x => by ring
    simp only [N']
    simp_rw [e]
    rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
      hibp]
  -- the sign
  have hq0 : (0 : ℝ) < q := by linarith
  rw [hN'eq]
  have key : q * (q * (-((q - 1) * J)) + 2 * (q - 1) * L) - 2 * (q - 1) * (N * Real.log N) ≤ 0 := by
    have h1 : 2 * (q - 1) * (q * L - N * Real.log N) ≤ 2 * (q - 1) * (q ^ 2 / 2 * J) :=
      mul_le_mul_of_nonneg_left hlsi (by linarith)
    nlinarith
  rw [div_nonpos_iff]
  right
  refine ⟨?_, by positivity⟩
  rw [div_mul_eq_mul_div, div_sub' (by positivity), div_nonpos_iff]
  right
  refine ⟨?_, hN.le⟩
  linarith [key]

/-- `q` is continuous. -/
theorem continuous_grossExponent (p : ℝ) : Continuous (grossExponent p) := by
  unfold grossExponent; fun_prop

/-- `q` is monotone for `p ≥ 1`. -/
theorem grossExponent_mono {p : ℝ} (hp : 1 ≤ p) {s s' : ℝ} (h : s ≤ s') :
    grossExponent p s ≤ grossExponent p s' := by
  simp only [grossExponent]
  have := Real.exp_le_exp.2 (show 2 * s ≤ 2 * s' by linarith)
  nlinarith

/-- `N` is continuous. -/
theorem continuous_grossNorm {f : ℝ → ℝ} (hfc : Continuous f) {c M : ℝ} (hc : 0 < c)
    (hf : ∀ x, f x ∈ Icc c M) {p : ℝ} (hp : 1 ≤ p) : Continuous (grossNorm f p) := by
  have hu : ∀ s x, mehlerRep f s x ∈ Icc c M := mehlerRep_mem_Icc hfc hf
  have hupos : ∀ s x, 0 < mehlerRep f s x := fun s x => hc.trans_le (hu s x).1
  have hM : ∀ x, |f x| ≤ M := fun x => by
    rw [abs_of_pos (hc.trans_le (hf x).1)]; exact (hf x).2
  rw [continuous_iff_continuousAt]
  intro s0
  refine continuousAt_of_dominated (bound := fun _ => (max M 1) ^ grossExponent p (s0 + 1))
    (Eventually.of_forall fun s => ((measurable_mehlerRep hfc.measurable s).pow_const _).aestronglyMeasurable)
    ?_ (integrable_const _) (ae_of_all _ fun x => ?_)
  · filter_upwards [Metric.ball_mem_nhds s0 one_pos] with s hs
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hupos s x) _)]
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    exact rpow_le_max_one_rpow (hupos s x) (hu s x).2 (by linarith [one_le_grossExponent hp s])
      (grossExponent_mono hp (by linarith))
  · exact ((continuous_mehlerRep_time hfc hM x).continuousAt).rpow
      (continuous_grossExponent p).continuousAt (Or.inl (hupos s0 x).ne')

/-- **Nelson's hypercontractivity theorem** for the Mehler representatives: for `f` twice
differentiable with `f′`, `f″` bounded, `0 < c ≤ f ≤ M`, `p ≥ 1` and `t ≥ 0`,
`(∫ u_t^{q(t)} dγ)^{1/q(t)} ≤ (∫ f^p dγ)^{1/p}`, `q(t) = 1 + (p − 1) e^{2t}`. -/
theorem grossNorm_rpow_le {f f' f'' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ} (hC : ∀ x, |f' x| ≤ C) {C' : ℝ}
    (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c) (hf : ∀ x, f x ∈ Icc c M) {p : ℝ}
    (hp : 1 ≤ p) {t : ℝ} (ht : 0 ≤ t) :
    grossNorm f p t ^ (1 / grossExponent p t) ≤ (∫ x, f x ^ p ∂γ) ^ (1 / p) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hNpos := grossNorm_pos hfc hc hf p
  have hcont : Continuous (grossLog f p) :=
    ((continuous_grossNorm hfc hc hf hp).log fun s => (hNpos s).ne').div
      (continuous_grossExponent p) fun s => (by linarith [one_le_grossExponent hp s])
  have hanti : AntitoneOn (grossLog f p) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont.continuousOn (fun s hs => ?_) fun s hs => ?_
    · rw [interior_Ici] at hs
      obtain ⟨d, hd, -⟩ := hasDerivAt_grossLog_nonpos hd hd' hC hC' hc hf hp hs
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hs
      obtain ⟨d, hdd, hd0⟩ := hasDerivAt_grossLog_nonpos hd hd' hC hC' hc hf hp hs
      rw [hdd.deriv]; exact hd0
  have h := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  have hq0 : grossExponent p 0 = p := by simp [grossExponent]
  have hN0 : grossNorm f p 0 = ∫ x, f x ^ p ∂γ := by
    simp only [grossNorm, hq0, mehlerRep_zero]
  simp only [grossLog, hq0, hN0] at h
  have hI0 : 0 < ∫ x, f x ^ p ∂γ := by rw [← hN0]; exact hNpos 0
  rw [Real.rpow_def_of_pos (hNpos t), Real.rpow_def_of_pos hI0, Real.exp_le_exp]
  calc Real.log (grossNorm f p t) * (1 / grossExponent p t) =
        Real.log (grossNorm f p t) / grossExponent p t := by ring
    _ ≤ Real.log (∫ x, f x ^ p ∂γ) / p := h
    _ = Real.log (∫ x, f x ^ p ∂γ) * (1 / p) := by ring

/-- **Nelson's hypercontractivity theorem**: for `f` twice differentiable with `f′`, `f″` bounded,
`0 < c ≤ f ≤ M`, `p ≥ 1` and `t > 0`, `‖Pₜ f‖_q ≤ ‖f‖_p` for `q = 1 + (p − 1) e^{2t}`. With
`sub_one_le_exp_mul_sub_one` the time is sharp. -/
theorem integral_abs_ornsteinUhlenbeckSemigroup_rpow_le {f f' f'' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ}
    (hC : ∀ x, |f' x| ≤ C) {C' : ℝ} (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c)
    (hf : ∀ x, f x ∈ Icc c M) (hf2 : MemLp f 2 γ) {p : ℝ} (hp : 1 ≤ p) {t : ℝ} (ht : 0 < t) :
    (∫ x, |(ornsteinUhlenbeckSemigroup t (hf2.toLp f) : ℝ → ℝ) x| ^ (1 + (p - 1) * rexp (2 * t)) ∂γ) ^
        (1 / (1 + (p - 1) * rexp (2 * t))) ≤ (∫ x, |f x| ^ p ∂γ) ^ (1 / p) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hupos : ∀ x, 0 < mehlerRep f t x := fun x =>
    hc.trans_le (mehlerRep_mem_Icc hfc hf t x).1
  have h1 : ∫ x, |(ornsteinUhlenbeckSemigroup t (hf2.toLp f) : ℝ → ℝ) x| ^ (1 + (p - 1) * rexp (2 * t)) ∂γ =
      grossNorm f p t := by
    refine integral_congr_ae ?_
    filter_upwards [ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf2] with x hx
    rw [hx]
    change |mehlerRep f t x| ^ _ = mehlerRep f t x ^ grossExponent p t
    rw [abs_of_pos (hupos x)]; rfl
  have h2 : ∫ x, |f x| ^ p ∂γ = ∫ x, f x ^ p ∂γ :=
    integral_congr_ae (ae_of_all _ fun x => by simp only [abs_of_pos (hc.trans_le (hf x).1)])
  rw [h1, h2]
  exact grossNorm_rpow_le hd hd' hC hC' hc hf hp ht.le

/-- **The monotonicity of `Lᵠ` norms on `(ℝ, γ)`**: `(∫ g^q dγ)^{1/q} ≤ (∫ g^{q'} dγ)^{1/q'}` for a
bounded measurable `g ≥ 0`, `0 < q ≤ q'`. -/
theorem integral_rpow_rpow_le {g : ℝ → ℝ} (hm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) {B : ℝ}
    (hgB : ∀ x, g x ≤ B) {q q' : ℝ} (hq : 0 < q) (hqq : q ≤ q') :
    (∫ x, g x ^ q ∂γ) ^ (1 / q) ≤ (∫ x, g x ^ q' ∂γ) ^ (1 / q') := by
  have hq' : 0 < q' := hq.trans_le hqq
  set r := q' / q
  have hr : 1 ≤ r := by rw [le_div_iff₀ hq]; linarith
  have hB0 : 0 ≤ B := (hg0 0).trans (hgB 0)
  have hint : ∀ a : ℝ, 0 ≤ a → Integrable (fun x => g x ^ a) γ := fun a ha =>
    Integrable.of_bound (C := B ^ a) (hm.pow_const a).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hg0 x) a)]
        exact Real.rpow_le_rpow (hg0 x) (hgB x) ha)
  have hJ := ConvexOn.map_integral_le (μ := γ) (f := fun x => g x ^ q) (convexOn_rpow hr)
    ((Real.continuous_rpow_const (by linarith)).continuousOn) isClosed_Ici
    (ae_of_all _ fun x => Real.rpow_nonneg (hg0 x) _) (hint q hq.le)
    (by
      refine (hint q' hq'.le).congr (ae_of_all _ fun x => ?_)
      simp only [Function.comp_apply]
      rw [← Real.rpow_mul (hg0 x), mul_div_cancel₀ _ hq.ne'])
  have hJ' : (∫ x, g x ^ q ∂γ) ^ r ≤ ∫ x, g x ^ q' ∂γ := by
    refine hJ.trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
    show (g x ^ q) ^ r = g x ^ q'
    rw [← Real.rpow_mul (hg0 x), mul_div_cancel₀ _ hq.ne']
  have hI0 : 0 ≤ ∫ x, g x ^ q ∂γ := integral_nonneg fun x => Real.rpow_nonneg (hg0 x) _
  calc (∫ x, g x ^ q ∂γ) ^ (1 / q) = ((∫ x, g x ^ q ∂γ) ^ r) ^ (1 / q') := by
        rw [← Real.rpow_mul hI0]; congr 1; simp only [r]; field_simp
    _ ≤ (∫ x, g x ^ q' ∂γ) ^ (1 / q') :=
        Real.rpow_le_rpow (Real.rpow_nonneg hI0 _) hJ' (by positivity)

/-- **Hypercontractivity for every `q ≤ 1 + (p − 1) e^{2t}`**: `‖Pₜ f‖_q ≤ ‖f‖_p` whenever
`1 ≤ q` and `q − 1 ≤ e^{2t} (p − 1)`, for `f` as in `integral_abs_ornsteinUhlenbeckSemigroup_rpow_le`.
-/
theorem integral_abs_ornsteinUhlenbeckSemigroup_rpow_le_of_le {f f' f'' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hd' : ∀ x, HasDerivAt f' (f'' x) x) {C : ℝ}
    (hC : ∀ x, |f' x| ≤ C) {C' : ℝ} (hC' : ∀ x, |f'' x| ≤ C') {c M : ℝ} (hc : 0 < c)
    (hf : ∀ x, f x ∈ Icc c M) (hf2 : MemLp f 2 γ) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) {t : ℝ}
    (ht : 0 < t) (hqt : q - 1 ≤ rexp (2 * t) * (p - 1)) :
    (∫ x, |(ornsteinUhlenbeckSemigroup t (hf2.toLp f) : ℝ → ℝ) x| ^ q ∂γ) ^ (1 / q) ≤
      (∫ x, |f x| ^ p ∂γ) ^ (1 / p) := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hu : ∀ x, mehlerRep f t x ∈ Icc c M := mehlerRep_mem_Icc hfc hf t
  have hupos : ∀ x, 0 < mehlerRep f t x := fun x => hc.trans_le (hu x).1
  have hae := ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hf2
  have h1 : ∀ a : ℝ, ∫ x, |(ornsteinUhlenbeckSemigroup t (hf2.toLp f) : ℝ → ℝ) x| ^ a ∂γ =
      ∫ x, mehlerRep f t x ^ a ∂γ := fun a => by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
    change |mehlerRep f t x| ^ a = mehlerRep f t x ^ a
    rw [abs_of_pos (hupos x)]
  have hmono := integral_rpow_rpow_le (measurable_mehlerRep hfc.measurable t)
    (fun x => (hupos x).le) (fun x => (hu x).2) (by linarith : (0 : ℝ) < q)
    (show q ≤ 1 + (p - 1) * rexp (2 * t) by nlinarith)
  have hmain := integral_abs_ornsteinUhlenbeckSemigroup_rpow_le hd hd' hC hC' hc hf hf2 hp ht
  rw [h1] at hmain ⊢
  exact hmono.trans hmain

/-! ## Hypercontractivity on `L²(γ)` -/

section L2

open scoped Convolution ENNReal ContDiff

/-- The normed bump of radius `1/(k + 1)`. -/
def bumpSeq (k : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * (k + 1)), 1 / (k + 1), by positivity, by
    rw [div_lt_div_iff_of_pos_left one_pos (by positivity) (by positivity)]; linarith⟩

/-- The smoothing `ρ_k ⋆ h`. -/
def smoothSeq (h : ℝ → ℝ) (k : ℕ) : ℝ → ℝ :=
  (bumpSeq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h

/-- `ρ_k` is smooth. -/
theorem contDiff_bumpSeq (k : ℕ) : ContDiff ℝ ∞ ((bumpSeq k).normed volume) :=
  ContDiffBump.contDiff_normed _

/-- `ψ ⋆ h` is bounded by `B ∫ |ψ|` for `|h| ≤ B`. -/
theorem abs_convolution_left_le {h ψ : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |h x| ≤ B) (hψ : Integrable ψ)
    (x : ℝ) : |(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x| ≤ B * ∫ t, |ψ t| := by
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => norm_nonneg _)
    (hψ.abs.const_mul B) (ae_of_all _ fun t => ?_)
  show ‖ψ t * h (x - t)‖ ≤ B * |ψ t|
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)

/-- `(ρ_k ⋆ h)′ = ρ_k′ ⋆ h`. -/
theorem hasDerivAt_smoothSeq {h : ℝ → ℝ} (hh : LocallyIntegrable h volume) (k : ℕ) (x : ℝ) :
    HasDerivAt (smoothSeq h k)
      ((deriv ((bumpSeq k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x) x :=
  (ContDiffBump.hasCompactSupport_normed _).hasDerivAt_convolution_left _
    (ContDiffBump.contDiff_normed _) hh x

/-- `ρ′` has compact support. -/
theorem hasCompactSupport_deriv_normed (φ : ContDiffBump (0 : ℝ)) :
    HasCompactSupport (deriv (φ.normed volume)) :=
  HasCompactSupport.deriv (ContDiffBump.hasCompactSupport_normed φ)

/-- `ρ_k′` is `C¹`. -/
theorem contDiff_deriv_bumpSeq (k : ℕ) : ContDiff ℝ 1 (deriv ((bumpSeq k).normed volume)) := by
  have h : ContDiff ℝ (1 + 1) ((bumpSeq k).normed volume) := ContDiffBump.contDiff_normed _
  exact h.deriv'

/-- `(ρ_k′ ⋆ h)′ = ρ_k″ ⋆ h`. -/
theorem hasDerivAt_deriv_smoothSeq {h : ℝ → ℝ} (hh : LocallyIntegrable h volume) (k : ℕ) (x : ℝ) :
    HasDerivAt (deriv ((bumpSeq k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h)
      ((deriv (deriv ((bumpSeq k).normed volume)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x) x :=
  (hasCompactSupport_deriv_normed (bumpSeq k)).hasDerivAt_convolution_left _ (contDiff_deriv_bumpSeq k) hh x

/-- `ρ_k′` is integrable. -/
theorem integrable_deriv_bumpSeq (k : ℕ) : Integrable (deriv ((bumpSeq k).normed volume)) :=
  (contDiff_deriv_bumpSeq k).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_deriv_normed (bumpSeq k))

/-- `ρ_k″` is integrable. -/
theorem integrable_deriv_deriv_bumpSeq (k : ℕ) :
    Integrable (deriv (deriv ((bumpSeq k).normed volume))) :=
  ((contDiff_deriv_bumpSeq k).continuous_deriv le_rfl).integrable_of_hasCompactSupport
    (HasCompactSupport.deriv (hasCompactSupport_deriv_normed (bumpSeq k)))

/-- `ρ_k ⋆ h ∈ [0, B]` for `h ∈ [0, B]`. -/
theorem smoothSeq_mem_Icc {h : ℝ → ℝ} (hm : AEStronglyMeasurable h volume) {B : ℝ}
    (hh : ∀ x, h x ∈ Icc 0 B) (k : ℕ) (x : ℝ) : smoothSeq h k x ∈ Icc 0 B := by
  have hρ0 : ∀ t, 0 ≤ (bumpSeq k).normed volume t := fun t => ContDiffBump.nonneg_normed _ _
  have hρi : Integrable ((bumpSeq k).normed volume) :=
    ContDiffBump.integrable_normed _
  rw [smoothSeq, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hi : Integrable (fun t => (bumpSeq k).normed volume t * h (x - t)) := by
    refine Integrable.mono' (hρi.mul_const B) ?_ (ae_of_all _ fun t => ?_)
    · exact hρi.aestronglyMeasurable.mul
        (hm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left volume x))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ0 t), abs_of_nonneg (hh _).1]
      exact mul_le_mul_of_nonneg_left (hh _).2 (hρ0 t)
  constructor
  · exact integral_nonneg fun t => mul_nonneg (hρ0 t) (hh _).1
  · calc ∫ t, (bumpSeq k).normed volume t * h (x - t) ≤ ∫ t, (bumpSeq k).normed volume t * B :=
          integral_mono hi (hρi.mul_const B) fun t => mul_le_mul_of_nonneg_left (hh _).2 (hρ0 t)
      _ = B := by rw [integral_mul_const, ContDiffBump.integral_normed, one_mul]

/-- `ρ_k ⋆ h → h` almost everywhere, for locally integrable `h`. -/
theorem ae_tendsto_smoothSeq {h : ℝ → ℝ} (hh : LocallyIntegrable h volume) :
    ∀ᵐ x ∂volume, Tendsto (fun k => smoothSeq h k x) atTop (𝓝 (h x)) := by
  have h1 : Tendsto (fun k : ℕ => (bumpSeq k).rOut) atTop (𝓝 0) := by
    simp only [bumpSeq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 : ∀ᶠ k : ℕ in atTop, (bumpSeq k).rOut ≤ 2 * (bumpSeq k).rIn :=
    Eventually.of_forall fun k => by
      simp only [bumpSeq]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable h1 h2 hh

/-- Bounded a.e. convergence gives convergence in `L²(γ)`. -/
theorem tendsto_eLpNorm_two_of_bounded {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ∀ k, AEStronglyMeasurable (fun x => F k x - g x) γ) {D : ℝ}
    (hb : ∀ k x, |F k x - g x| ≤ D)
    (hlim : ∀ᵐ x ∂γ, Tendsto (fun k => F k x) atTop (𝓝 (g x))) :
    Tendsto (fun k => eLpNorm (fun x => F k x - g x) 2 γ) atTop (𝓝 0) := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2' : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2 h2' (hF _)]
  have hint : Tendsto (fun k => ∫⁻ x, ‖F k x - g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂γ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := γ)
      (F := fun k x => ‖F k x - g x‖ₑ ^ (2 : ℝ≥0∞).toReal) (f := fun _ => 0)
      (bound := fun _ => (ENNReal.ofReal D) ^ (2 : ℝ≥0∞).toReal)
      (fun k => ((hF k).enorm.pow_const _))
      (fun k => ae_of_all _ fun x => by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hb k x))
      (by simp) (hlim.mono fun x hx => by
        have h1 : Tendsto (fun k => F k x - g x) atTop (𝓝 0) := by
          have := hx.sub_const (g x); simpa using this
        have h3 : Tendsto (fun k => ‖F k x - g x‖ₑ) atTop (𝓝 0) := by
          have := (continuous_enorm.tendsto 0).comp h1
          simpa [Function.comp_def] using this
        have h4 := (ENNReal.continuous_rpow_const (y := (2 : ℝ≥0∞).toReal).tendsto 0).comp h3
        simpa [ENNReal.zero_rpow_of_pos, Function.comp_def] using h4)
    simpa using this
  have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0 |>.comp hint
  simpa [ENNReal.zero_rpow_of_pos, Function.comp_def] using this

/-- Dominated a.e. convergence gives convergence in `L²(γ)`. -/
theorem tendsto_eLpNorm_two_of_dominated {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ∀ k, AEStronglyMeasurable (fun x => F k x - g x) γ) {D : ℝ → ℝ} (hD : MemLp D 2 γ)
    (hb : ∀ k x, |F k x - g x| ≤ D x)
    (hlim : ∀ᵐ x ∂γ, Tendsto (fun k => F k x) atTop (𝓝 (g x))) :
    Tendsto (fun k => eLpNorm (fun x => F k x - g x) 2 γ) atTop (𝓝 0) := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2' : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2 h2' (hF _)]
  have hDfin : ∫⁻ x, ‖D x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂γ ≠ ⊤ := by
    have := hD.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h2 h2' hD.aestronglyMeasurable] at this
    exact ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)).1
      this).ne
  have hint : Tendsto (fun k => ∫⁻ x, ‖F k x - g x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂γ) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := γ)
      (F := fun k x => ‖F k x - g x‖ₑ ^ (2 : ℝ≥0∞).toReal) (f := fun _ => 0)
      (bound := fun x => ‖D x‖ₑ ^ (2 : ℝ≥0∞).toReal)
      (fun k => ((hF k).enorm.pow_const _))
      (fun k => ae_of_all _ fun x => by
        refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hb k x).trans (le_abs_self _)))
      hDfin (hlim.mono fun x hx => by
        have h1 : Tendsto (fun k => F k x - g x) atTop (𝓝 0) := by
          have := hx.sub_const (g x); simpa using this
        have h3 : Tendsto (fun k => ‖F k x - g x‖ₑ) atTop (𝓝 0) := by
          have := (continuous_enorm.tendsto 0).comp h1
          simpa [Function.comp_def] using this
        have h4 := (ENNReal.continuous_rpow_const (y := (2 : ℝ≥0∞).toReal).tendsto 0).comp h3
        simpa [ENNReal.zero_rpow_of_pos, Function.comp_def] using h4)
    simpa using this
  have := (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ≥0∞).toReal)).tendsto 0 |>.comp hint
  simpa [ENNReal.zero_rpow_of_pos, Function.comp_def] using this

/-- **Smooth positive approximation in `L²(γ)`**: a measurable `G ≥ 0` in `L²(γ)` is within any
`η > 0` of a twice differentiable `g` with `g′`, `g″` bounded and `0 < c ≤ g ≤ M`. -/
theorem exists_smooth_approx {G : ℝ → ℝ} (hGm : Measurable G) (hG0 : ∀ x, 0 ≤ G x)
    (hG2 : MemLp G 2 γ) {η : ℝ} (hη : 0 < η) :
    ∃ g g' g'' : ℝ → ℝ, ∃ C C' c M : ℝ, (∀ x, HasDerivAt g (g' x) x) ∧
      (∀ x, HasDerivAt g' (g'' x) x) ∧ (∀ x, |g' x| ≤ C) ∧ (∀ x, |g'' x| ≤ C') ∧ 0 < c ∧
      (∀ x, g x ∈ Icc c M) ∧ eLpNorm (fun x => g x - G x) 2 γ < ENNReal.ofReal η := by
  have hac := gaussianReal_absolutelyContinuous 0 (one_ne_zero (α := NNReal))
  -- truncation
  have htr : Tendsto (fun n : ℕ => eLpNorm (fun x => min (G x) n - G x) 2 γ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_two_of_dominated (D := G) (fun n => ?_) hG2 (fun n x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact ((hGm.min measurable_const).sub hGm).aestronglyMeasurable
    · rw [abs_of_nonpos (by linarith [min_le_left (G x) n])]; linarith [le_min (hG0 x) (Nat.cast_nonneg n)]
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈G x⌉₊) fun n hn => ?_
      exact min_eq_left ((Nat.le_ceil _).trans (by exact_mod_cast hn))
  have h3 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 3) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨n, hn⟩ := (htr.eventually (gt_mem_nhds h3)).exists
  set h : ℝ → ℝ := fun x => min (G x) n
  have hhm : Measurable h := hGm.min measurable_const
  have hh : ∀ x, h x ∈ Icc 0 (n : ℝ) := fun x => ⟨le_min (hG0 x) (Nat.cast_nonneg n), min_le_right _ _⟩
  have hhl : LocallyIntegrable h volume :=
    (locallyIntegrable_const (n : ℝ)).mono hhm.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hh x).1, abs_of_nonneg (Nat.cast_nonneg n)]
      exact (hh x).2)
  -- smoothing
  have hsm : Tendsto (fun k => eLpNorm (fun x => smoothSeq h k x - h x) 2 γ) atTop (𝓝 0) := by
    refine tendsto_eLpNorm_two_of_bounded (D := n) (fun k => ?_) (fun k x => ?_)
      (hac.ae_le (ae_tendsto_smoothSeq hhl))
    · exact (continuous_iff_continuousAt.2 fun x =>
        (hasDerivAt_smoothSeq hhl k x).continuousAt).aestronglyMeasurable.sub hhm.aestronglyMeasurable
    · have h1 := smoothSeq_mem_Icc hhm.aestronglyMeasurable hh k x
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, (hh x).1, (hh x).2]
  obtain ⟨k, hk⟩ := (hsm.eventually (gt_mem_nhds h3)).exists
  set δ := η / 6
  have hδ : 0 < δ := by positivity
  set ψ1 := deriv ((bumpSeq k).normed volume)
  set ψ2 := deriv (deriv ((bumpSeq k).normed volume))
  refine ⟨fun x => smoothSeq h k x + δ, fun x => (ψ1 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x,
    fun x => (ψ2 ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) x, n * ∫ t, |ψ1 t|, n * ∫ t, |ψ2 t|,
    δ, n + δ, fun x => (hasDerivAt_smoothSeq hhl k x).add_const δ,
    fun x => hasDerivAt_deriv_smoothSeq hhl k x,
    fun x => abs_convolution_left_le (fun y => by rw [abs_of_nonneg (hh y).1]; exact (hh y).2)
      (integrable_deriv_bumpSeq k) x,
    fun x => abs_convolution_left_le (fun y => by rw [abs_of_nonneg (hh y).1]; exact (hh y).2)
      (integrable_deriv_deriv_bumpSeq k) x, hδ, fun x => ?_, ?_⟩
  · have h1 := smoothSeq_mem_Icc hhm.aestronglyMeasurable hh k x
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · have hsc : Continuous (smoothSeq h k) :=
      continuous_iff_continuousAt.2 fun x => (hasDerivAt_smoothSeq hhl k x).continuousAt
    have e : (fun x => smoothSeq h k x + δ - G x) =
        (fun x => smoothSeq h k x - h x) + (fun _ => δ) + (fun x => h x - G x) := by
      funext x; simp only [Pi.add_apply]; ring
    rw [e]
    have m1 : AEStronglyMeasurable (fun x => smoothSeq h k x - h x) γ :=
      (hsc.measurable.sub hhm).aestronglyMeasurable
    have m3 : AEStronglyMeasurable (fun x => h x - G x) γ := (hhm.sub hGm).aestronglyMeasurable
    have hconst : eLpNorm (fun _ : ℝ => δ) 2 γ = ENNReal.ofReal δ := by
      rw [eLpNorm_const _ (by norm_num) (NeZero.ne γ), measure_univ, ENNReal.one_rpow, mul_one,
        Real.enorm_eq_ofReal hδ.le]
    have hn' : eLpNorm (fun x => h x - G x) 2 γ < ENNReal.ofReal (η / 3) := hn
    calc eLpNorm ((fun x => smoothSeq h k x - h x) + (fun _ => δ) + fun x => h x - G x) 2 γ
        ≤ eLpNorm ((fun x => smoothSeq h k x - h x) + fun _ => δ) 2 γ +
            eLpNorm (fun x => h x - G x) 2 γ :=
          eLpNorm_add_le (by norm_num)
      _ ≤ eLpNorm (fun x => smoothSeq h k x - h x) 2 γ + eLpNorm (fun _ : ℝ => δ) 2 γ +
            eLpNorm (fun x => h x - G x) 2 γ := by
          gcongr; exact eLpNorm_add_le (by norm_num)
      _ < ENNReal.ofReal (η / 3) + ENNReal.ofReal δ + ENNReal.ofReal (η / 3) := by
          rw [hconst]
          exact ENNReal.add_lt_add (ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hk) hn'
      _ ≤ ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) hδ.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by simp only [δ]; linarith)

/-- Hypercontractivity `‖Pₜ g‖_q ≤ ‖g‖₂` in `eLpNorm` form for the smooth class. -/
theorem eLpNorm_ornsteinUhlenbeckSemigroup_toLp_le {g g' g'' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt g (g' x) x) (hd' : ∀ x, HasDerivAt g' (g'' x) x) {C : ℝ}
    (hC : ∀ x, |g' x| ≤ C) {C' : ℝ} (hC' : ∀ x, |g'' x| ≤ C') {c M : ℝ} (hc : 0 < c)
    (hg : ∀ x, g x ∈ Icc c M) (hg2 : MemLp g 2 γ) {q : ℝ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t)
    (hqt : q - 1 ≤ rexp (2 * t)) :
    eLpNorm (ornsteinUhlenbeckSemigroup t (hg2.toLp g) : ℝ → ℝ) (ENNReal.ofReal q) γ ≤
      eLpNorm g 2 γ := by
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have hq0 : ENNReal.ofReal q ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  have hqtop : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hM0 : 0 ≤ M := (hc.le.trans (hg 0).1).trans (hg 0).2
  have hbd : ∀ᵐ x ∂γ, ‖(ornsteinUhlenbeckSemigroup t (hg2.toLp g) : ℝ → ℝ) x‖ ≤ M := by
    filter_upwards [ornsteinUhlenbeckSemigroup_toLp_ae_eq ht hg2] with x hx
    rw [hx, Real.norm_eq_abs]
    have := mehlerRep_mem_Icc hgc hg t x
    change |mehlerRep g t x| ≤ M
    rw [abs_of_pos (hc.trans_le this.1)]; exact this.2
  have hmem : MemLp (ornsteinUhlenbeckSemigroup t (hg2.toLp g) : ℝ → ℝ) (ENNReal.ofReal q) γ :=
    MemLp.of_bound (Lp.aestronglyMeasurable _) M hbd
  rw [hmem.eLpNorm_eq_integral_rpow_norm hq0 hqtop, hg2.eLpNorm_eq_integral_rpow_norm (by norm_num)
    (by norm_num), ENNReal.toReal_ofReal (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h := integral_abs_ornsteinUhlenbeckSemigroup_rpow_le_of_le hd hd' hC hC' hc hg hg2
    (p := 2) (by norm_num) hq ht (by linarith)
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat, inv_eq_one_div]
  exact h

/-- **Nelson's hypercontractivity on `L²(γ)`**: for every `F ∈ L²(γ)`, `t > 0` and `1 ≤ q` with
`q − 1 ≤ e^{2t}`, `‖Pₜ F‖_q ≤ ‖F‖₂`. -/
theorem eLpNorm_ornsteinUhlenbeckSemigroup_le_eLpNorm_two {t : ℝ} (ht : 0 < t) (F : Lp ℝ 2 γ)
    {q : ℝ} (hq : 1 ≤ q) (hqt : q - 1 ≤ rexp (2 * t)) :
    eLpNorm (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) (ENNReal.ofReal q) γ ≤
      eLpNorm (F : ℝ → ℝ) 2 γ := by
  -- `G = |F|`, through a measurable representative
  set m := (Lp.aestronglyMeasurable F).mk (F : ℝ → ℝ)
  have hmm : Measurable m := (Lp.aestronglyMeasurable F).stronglyMeasurable_mk.measurable
  have hFm : (F : ℝ → ℝ) =ᵐ[γ] m := (Lp.aestronglyMeasurable F).ae_eq_mk
  set G : ℝ → ℝ := fun x => |m x|
  have hGm : Measurable G := continuous_abs.measurable.comp hmm
  have hG0 : ∀ x, 0 ≤ G x := fun x => abs_nonneg _
  have hG2 : MemLp G 2 γ := ((Lp.memLp F).ae_eq hFm).abs
  set Gl := hG2.toLp G
  have hGF : eLpNorm G 2 γ = eLpNorm (F : ℝ → ℝ) 2 γ := by
    rw [eLpNorm_congr_ae hFm, ← eLpNorm_norm m hmm.aestronglyMeasurable]
    rfl
  -- `|Pₜ F| ≤ Pₜ G`
  have hup : (ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) ≤ᵐ[γ] ornsteinUhlenbeckSemigroup t Gl :=
    ornsteinUhlenbeckSemigroup_mono ht (by
      filter_upwards [hFm, hG2.coeFn_toLp] with x h1 h2
      rw [h1, h2]; exact le_abs_self _)
  have hlo : (ornsteinUhlenbeckSemigroup t ((-1 : ℝ) • Gl) : ℝ → ℝ) ≤ᵐ[γ]
      ornsteinUhlenbeckSemigroup t F :=
    ornsteinUhlenbeckSemigroup_mono ht (by
      filter_upwards [hFm, hG2.coeFn_toLp, Lp.coeFn_smul (-1 : ℝ) Gl] with x h1 h2 h3
      rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul, neg_one_mul, neg_le]
      exact neg_le_abs _)
  rw [ornsteinUhlenbeckSemigroup_smul ht.le] at hlo
  have habs : ∀ᵐ x ∂γ, ‖(ornsteinUhlenbeckSemigroup t F : ℝ → ℝ) x‖ ≤
      ‖(ornsteinUhlenbeckSemigroup t Gl : ℝ → ℝ) x‖ := by
    filter_upwards [hup, hlo, Lp.coeFn_smul (-1 : ℝ) (ornsteinUhlenbeckSemigroup t Gl)] with x a b c
    rw [c, Pi.smul_apply, smul_eq_mul, neg_one_mul] at b
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_le.2 ⟨by linarith, a⟩).trans (le_abs_self _)
  refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) habs).trans ?_
  rw [← hGF]
  -- smooth approximants of `G`
  have happ : ∀ n : ℕ, ∃ g g' g'' : ℝ → ℝ, ∃ C C' c M : ℝ, (∀ x, HasDerivAt g (g' x) x) ∧
      (∀ x, HasDerivAt g' (g'' x) x) ∧ (∀ x, |g' x| ≤ C) ∧ (∀ x, |g'' x| ≤ C') ∧ 0 < c ∧
      (∀ x, g x ∈ Icc c M) ∧ eLpNorm (fun x => g x - G x) 2 γ < ENNReal.ofReal (1 / (n + 1)) :=
    fun n => exists_smooth_approx hGm hG0 hG2 (by positivity)
  choose g g' g'' C C' c M hd hd' hC hC' hc hg hclose using happ
  have hg2 : ∀ n, MemLp (g n) 2 γ := fun n =>
    MemLp.of_bound (continuous_iff_continuousAt.2 fun x =>
      (hd n x).continuousAt).aestronglyMeasurable (M n) (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos ((hc n).trans_le (hg n x).1)]; exact (hg n x).2)
  -- `g n → G` in `L²`
  have hconv : Tendsto (fun n => (hg2 n).toLp (g n)) atTop (𝓝 Gl) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd_eq : ∀ n, dist ((hg2 n).toLp (g n)) Gl = (eLpNorm (fun x => g n x - G x) 2 γ).toReal :=
      fun n => by
      rw [Lp.dist_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hg2 n).coeFn_toLp, hG2.coeFn_toLp] with x h1 h2
      rw [Pi.sub_apply, h1, h2]
    simp_rw [hd_eq]
    refine squeeze_zero (fun n => ENNReal.toReal_nonneg) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    have := (hclose n).le
    calc (eLpNorm (fun x => g n x - G x) 2 γ).toReal ≤ (ENNReal.ofReal (1 / (n + 1))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      _ = 1 / ((n : ℝ) + 1) := ENNReal.toReal_ofReal (by positivity)
  -- `Pₜ g n → Pₜ G` in `L²`, and an a.e. subsequence
  have hPconv : Tendsto (fun n => ornsteinUhlenbeckSemigroup t ((hg2 n).toLp (g n))) atTop
      (𝓝 (ornsteinUhlenbeckSemigroup t Gl)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hconv ⊢
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hconv
    rw [← ornsteinUhlenbeckSemigroup_sub ht.le]
    exact norm_ornsteinUhlenbeckSemigroup_le ht.le _
  obtain ⟨ns, hns, hae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (p := 2) hPconv).exists_seq_tendsto_ae
  have hlim := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal q)
    (fun i => Lp.aestronglyMeasurable (ornsteinUhlenbeckSemigroup t ((hg2 (ns i)).toLp (g (ns i)))))
    _ (Lp.aestronglyMeasurable _) hae
  refine hlim.trans ?_
  -- each term is at most `‖G‖₂ + 1/(n + 1)`
  have hterm : ∀ i, eLpNorm (ornsteinUhlenbeckSemigroup t ((hg2 (ns i)).toLp (g (ns i))) : ℝ → ℝ)
      (ENNReal.ofReal q) γ ≤ eLpNorm G 2 γ + ENNReal.ofReal (1 / (ns i + 1)) := fun i => by
    refine (eLpNorm_ornsteinUhlenbeckSemigroup_toLp_le (hd (ns i)) (hd' (ns i)) (hC (ns i))
      (hC' (ns i)) (hc (ns i)) (hg (ns i)) (hg2 (ns i)) hq ht hqt).trans ?_
    have e : g (ns i) = G + fun x => g (ns i) x - G x := by funext x; simp
    rw [e]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl (hclose (ns i)).le)
  have hT : Tendsto (fun i => eLpNorm G 2 γ + ENNReal.ofReal (1 / ((ns i : ℝ) + 1))) atTop
      (𝓝 (eLpNorm G 2 γ)) := by
    have h1 : Tendsto (fun i => ENNReal.ofReal (1 / ((ns i : ℝ) + 1))) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hns.tendsto_atTop)
      simpa [Function.comp_def] using this
    simpa using tendsto_const_nhds.add h1
  calc atTop.liminf (fun i => eLpNorm (ornsteinUhlenbeckSemigroup t ((hg2 (ns i)).toLp (g (ns i))) :
        ℝ → ℝ) (ENNReal.ofReal q) γ)
      ≤ atTop.liminf (fun i => eLpNorm G 2 γ + ENNReal.ofReal (1 / ((ns i : ℝ) + 1))) :=
        liminf_le_liminf (Eventually.of_forall hterm)
    _ = eLpNorm G 2 γ := hT.liminf_eq

end L2

/-- `‖Heₙ‖₂ = √(n!)` in `L²(γ)`. -/
theorem eLpNorm_hermiteGaussLp (n : ℕ) :
    eLpNorm (hermiteGaussLp n : ℝ → ℝ) 2 γ = ENNReal.ofReal √(n.factorial : ℝ) := by
  have h := Lp.norm_def (hermiteGaussLp n)
  have hn : ‖hermiteGaussLp n‖ = √(n.factorial : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, inner_hermiteGaussLp]
    simp
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (hermiteGaussLp n)), ← h, hn]

/-- **Hypercontractivity of the Hermite polynomials**: `‖Heₙ‖_q ≤ (q − 1)^{n/2} √(n!)`, `q > 2`. -/
theorem eLpNorm_hermiteGaussLp_le {q : ℝ} (hq : 2 < q) (n : ℕ) :
    eLpNorm (hermiteGaussLp n : ℝ → ℝ) (ENNReal.ofReal q) γ ≤
      ENNReal.ofReal ((q - 1) ^ ((n : ℝ) / 2) * √(n.factorial : ℝ)) := by
  set t := Real.log (q - 1) / 2
  have hq1 : 1 < q - 1 := by linarith
  have ht : 0 < t := by have := Real.log_pos hq1; positivity
  have he : rexp (2 * t) = q - 1 := by
    simp only [t]; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
  have h := eLpNorm_ornsteinUhlenbeckSemigroup_le_eLpNorm_two ht (hermiteGaussLp n)
    (q := q) (by linarith) (by rw [he])
  rw [ornsteinUhlenbeckSemigroup_hermiteGaussLp ht.le, eLpNorm_hermiteGaussLp] at h
  have hs : eLpNorm ((rexp (-(n * t)) • hermiteGaussLp n : Lp ℝ 2 γ) : ℝ → ℝ) (ENNReal.ofReal q) γ =
      ENNReal.ofReal (rexp (-(n * t))) * eLpNorm (hermiteGaussLp n : ℝ → ℝ) (ENNReal.ofReal q) γ := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul _ _), eLpNorm_const_smul, Real.enorm_eq_ofReal (Real.exp_pos _).le]
  rw [hs] at h
  have hpos : ENNReal.ofReal (rexp (-(n * t))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact Real.exp_pos _
  have h2 := (ENNReal.mul_le_iff_le_inv hpos ENNReal.ofReal_ne_top).1 h
  refine h2.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← ENNReal.ofReal_mul (inv_nonneg.2 (Real.exp_pos _).le),
    ← Real.exp_neg, neg_neg]
  congr 1
  congr 1
  rw [show (n : ℝ) * t = Real.log (q - 1) * ((n : ℝ) / 2) by simp only [t]; ring,
    Real.exp_mul, Real.exp_log (by linarith)]

/-- The multiplier `λ ↦ e^{t min(max(λ, 0), n)}`, inverting `Pₜ` up to degree `n`. -/
def chaosMultiplier (t : ℝ) (n : ℕ) (lam : ℝ) : ℝ := rexp (t * min (max lam 0) n)

/-- `|e^{t min(max(λ, 0), n)}| ≤ e^{tn}`. -/
theorem abs_chaosMultiplier_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (lam : ℝ) :
    |chaosMultiplier t n lam| ≤ rexp (t * n) := by
  rw [chaosMultiplier, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) ht

/-- **Hypercontractivity of the Wiener chaos**: if `⟪Heₖ, F⟫ = 0` for `k > n`, then
`‖F‖_q ≤ (q − 1)^{n/2} ‖F‖₂`, `q > 2`. -/
theorem eLpNorm_le_of_inner_hermiteGaussLp_eq_zero {q : ℝ} (hq : 2 < q) {n : ℕ}
    {F : Lp ℝ 2 γ} (hF : ∀ k, n < k → inner ℝ (hermiteGaussLp k) F = 0) :
    eLpNorm (F : ℝ → ℝ) (ENNReal.ofReal q) γ ≤
      ENNReal.ofReal ((q - 1) ^ ((n : ℝ) / 2)) * eLpNorm (F : ℝ → ℝ) 2 γ := by
  set t := Real.log (q - 1) / 2
  have hq1 : 1 < q - 1 := by linarith
  have ht : 0 < t := by have := Real.log_pos hq1; positivity
  have he : rexp (2 * t) = q - 1 := by
    simp only [t]; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
  set G := diagonalCalc hermiteGaussLine (fun k : ℕ => (k : ℝ)) (chaosMultiplier t n) F
  have hPG : ornsteinUhlenbeckSemigroup t G = F := by
    refine eq_of_starProjection_eq hermiteGaussLine_isHilbertSum fun k => ?_
    rw [ornsteinUhlenbeckSemigroup, starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _
      (abs_ornsteinUhlenbeckMultiplier_le ht.le), starProjection_diagonalCalc hermiteGaussLine_isHilbertSum _
      (abs_chaosMultiplier_le ht.le n), smul_smul]
    by_cases hk : k ≤ n
    · rw [ornsteinUhlenbeckMultiplier, chaosMultiplier, max_eq_left (Nat.cast_nonneg k),
        min_eq_left (by exact_mod_cast hk), ← Real.exp_add, show -(t * k) + t * k = 0 by ring,
        Real.exp_zero, one_smul]
    · have h0 : (hermiteGaussLine k).starProjection F = 0 := by
        change (ℝ ∙ hermiteGaussLp k).starProjection F = 0
        rw [Submodule.starProjection_singleton, hF k (not_le.1 hk), zero_div, zero_smul]
      rw [h0, smul_zero]
  have hG : eLpNorm (G : ℝ → ℝ) 2 γ ≤ ENNReal.ofReal (rexp (t * n)) * eLpNorm (F : ℝ → ℝ) 2 γ := by
    have h := norm_diagonalCalc_le hermiteGaussLine_isHilbertSum (fun k : ℕ => (k : ℝ))
      (abs_chaosMultiplier_le ht.le n) F
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top G), ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top F),
      ← Lp.norm_def, ← Lp.norm_def, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal h
  have hhc := eLpNorm_ornsteinUhlenbeckSemigroup_le_eLpNorm_two ht G (q := q) (by linarith)
    (by rw [he])
  rw [hPG] at hhc
  refine hhc.trans (hG.trans (le_of_eq ?_))
  congr 2
  rw [show t * n = Real.log (q - 1) * ((n : ℝ) / 2) by simp only [t]; ring, Real.exp_mul,
    Real.exp_log (by linarith)]

/-- **The polynomial form**: `‖p‖_q ≤ (q − 1)^{n/2} ‖p‖₂` for every real polynomial of degree
`≤ n`, `q > 2`. -/
theorem eLpNorm_eval_le {q : ℝ} (hq : 2 < q) {p : ℝ[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    eLpNorm (fun x => p.eval x) (ENNReal.ofReal q) γ ≤
      ENNReal.ofReal ((q - 1) ^ ((n : ℝ) / 2)) * eLpNorm (fun x => p.eval x) 2 γ := by
  have hm := memLp_eval_gaussianReal p
  have h := eLpNorm_le_of_inner_hermiteGaussLp_eq_zero hq (n := n) (F := hm.toLp _) fun k hk => by
    rw [inner_hermiteGaussLp_toLp]
    exact integral_aeval_hermite_mul_eval_eq_zero (lt_of_le_of_lt hp hk)
  rwa [eLpNorm_congr_ae hm.coeFn_toLp, eLpNorm_congr_ae hm.coeFn_toLp] at h

end CliffordAnalysis
