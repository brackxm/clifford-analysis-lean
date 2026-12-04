/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.RieszFourier

/-!
# Integration by parts for a function singular at the origin

Clifford-free.  For `f : V → G` differentiable off `0` with `f`, `∂_v f` integrable and
`|x|⁻¹ |f(x)|` integrable on the unit ball, and a bounded `C¹` scalar `φ` with bounded `∂_v φ`,

`∫ φ ∂_v f = −∫ (∂_v φ) f`

(`integral_smul_fderiv_eq_neg_of_punctured`), through the cut-offs `exists_cutoff_family` of
`ClassicalAnalysis/Fourier/RieszFourier.lean` on the side of `φ` and dominated convergence: the term
`(∂_v h_N) φ f` lives on the shell `|x| < 1/(N + 1)` where `|∂_v h_N| ≤ M|v|/|x|`.  Hence
`(∂ⱼ f)^(u) = i uⱼ f̂(u)` for such `f` (`integral_cexp_smul_fderiv`), the source's
`𝓕(∂f) = iu 𝓕(f)` for functions with a mild singularity at the origin.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- **Integration by parts against a function singular at `0`**: for `f` differentiable off `0` with
`f`, `∂_v f` integrable and `|x|⁻¹|f|` integrable on the unit ball, and `φ` of class `C¹` with
`|φ|, |∂_v φ| ≤ K`, `∫ φ ∂_v f = −∫ (∂_v φ) f`. -/
theorem integral_smul_fderiv_eq_neg_of_punctured [Nontrivial V] {f : V → G} {φ : V → ℂ} {v : V} {K : ℝ}
    (hdiff : ∀ x ≠ 0, DifferentiableAt ℝ f x) (hf : Integrable f)
    (hf' : Integrable fun x => fderiv ℝ f x v)
    (hf0 : IntegrableOn (fun x => ‖x‖⁻¹ * ‖f x‖) (ball 0 1))
    (hφ : ContDiff ℝ 1 φ) (hφb : ∀ x, ‖φ x‖ ≤ K) (hφb' : ∀ x, ‖fderiv ℝ φ x v‖ ≤ K) :
    ∫ x, φ x • fderiv ℝ f x v = -∫ x, fderiv ℝ φ x v • f x := by
  obtain ⟨h, M, hM0, hcd, h01, hz, h1, hdb⟩ := exists_cutoff_family (V := V)
  have hae : ∀ᵐ x : V, x ≠ 0 := by rw [ae_iff]; simp
  have hK : 0 ≤ K := (norm_nonneg _).trans (hφb 0)
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  have hhd : ∀ N, Differentiable ℝ (h N) := fun N => (hcd N).differentiable one_ne_zero
  set F : ℕ → V → ℂ := fun N x => (h N x : ℂ) * φ x with hF
  have hFv : ∀ N x, fderiv ℝ (F N) x v = (fderiv ℝ (h N) x v : ℂ) * φ x + (h N x : ℂ) * fderiv ℝ φ x v := by
    intro N x
    have h1 : HasFDerivAt (fun x => (h N x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ (h N) x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x (hhd N x).hasFDerivAt
    have h2 := h1.mul (hφd x).hasFDerivAt
    rw [show fderiv ℝ (F N) x = _ from h2.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_comp, Function.comp_apply, Complex.ofRealCLM_apply]
    ring
  have hFd : ∀ N, Differentiable ℝ (F N) := fun N =>
    (Complex.ofRealCLM.differentiable.comp (hhd N)).mul hφd
  have htsupp : ∀ N, ∀ x ∈ tsupport (F N), x ≠ 0 := by
    intro N x hx
    have hsub : Function.support (F N) ⊆ {x : V | 1 / (2 * ((N : ℝ) + 1)) ≤ ‖x‖} := by
      intro y hy
      by_contra hc
      simp only [Set.mem_ofPred_eq, not_le] at hc
      exact hy (by simp [hF, hz N y hc])
    have hcl := closure_minimal hsub (isClosed_le continuous_const continuous_norm)
    have hx' := hcl hx
    simp only [Set.mem_ofPred_eq] at hx'
    intro h0
    rw [h0, norm_zero] at hx'
    have : (0 : ℝ) < 1 / (2 * ((N : ℝ) + 1)) := by positivity
    linarith
  have hh1 : ∀ N x, ‖(h N x : ℂ)‖ ≤ 1 := fun N x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (h01 N x).1]; exact (h01 N x).2
  -- measurability
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hhm : ∀ N, AEStronglyMeasurable (fun x => (h N x : ℂ)) volume := fun N =>
    (Complex.continuous_ofReal.comp (hcd N).continuous).aestronglyMeasurable
  have hh'm : ∀ N, AEStronglyMeasurable (fun x => (fderiv ℝ (h N) x v : ℂ)) volume := fun N =>
    (Complex.continuous_ofReal.comp ((hcd N).continuous_fderiv one_ne_zero |>.clm_apply
      continuous_const)).aestronglyMeasurable
  have hφm : AEStronglyMeasurable φ volume := hφ.continuous.aestronglyMeasurable
  have hφ'm : AEStronglyMeasurable (fun x => fderiv ℝ φ x v) volume :=
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
  -- the dominating functions
  have iA : Integrable fun x : V => K * ‖fderiv ℝ f x v‖ := hf'.norm.const_mul K
  have iB : Integrable fun x : V => K * ‖f x‖ := hf.norm.const_mul K
  have iC : Integrable fun x : V => K * M * ‖v‖ * (ball (0 : V) 1).indicator (fun x => ‖x‖⁻¹ * ‖f x‖) x :=
    ((integrable_indicator_iff measurableSet_ball).2 hf0).const_mul (K * M * ‖v‖)
  have bA : ∀ N, ∀ᵐ x : V, ‖F N x • fderiv ℝ f x v‖ ≤ K * ‖fderiv ℝ f x v‖ := fun N =>
    Eventually.of_forall fun x => by
      rw [norm_smul, hF, norm_mul]
      gcongr
      calc ‖(h N x : ℂ)‖ * ‖φ x‖ ≤ 1 * K := by gcongr; exacts [hh1 N x, hφb x]
        _ = K := one_mul K
  have bB : ∀ N, ∀ᵐ x : V, ‖((h N x : ℂ) * fderiv ℝ φ x v) • f x‖ ≤ K * ‖f x‖ := fun N =>
    Eventually.of_forall fun x => by
      rw [norm_smul, norm_mul]
      gcongr
      calc ‖(h N x : ℂ)‖ * ‖fderiv ℝ φ x v‖ ≤ 1 * K := by gcongr; exacts [hh1 N x, hφb' x]
        _ = K := one_mul K
  have bC : ∀ N, ∀ᵐ x : V, ‖((fderiv ℝ (h N) x v : ℂ) * φ x) • f x‖ ≤
      K * M * ‖v‖ * (ball (0 : V) 1).indicator (fun x => ‖x‖⁻¹ * ‖f x‖) x := by
    intro N
    filter_upwards [hae] with x hx
    by_cases hb : x ∈ ball (0 : V) 1
    · rw [indicator_of_mem hb, norm_smul, norm_mul, Complex.norm_real]
      have hd := hdb N x v hx
      calc ‖fderiv ℝ (h N) x v‖ * ‖φ x‖ * ‖f x‖ ≤ (M * ‖v‖ / ‖x‖) * K * ‖f x‖ := by
            gcongr; exact hφb x
        _ = K * M * ‖v‖ * (‖x‖⁻¹ * ‖f x‖) := by rw [div_eq_mul_inv]; ring
    · have hx1 : 1 ≤ ‖x‖ := by simpa using hb
      have hN1 : 1 / ((N : ℝ) + 1) ≤ ‖x‖ :=
        le_trans (div_le_one_of_le₀ (by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]) (by positivity)) hx1
      rw [indicator_of_notMem hb, (h1 N x hN1).2]
      simp
  have mA : ∀ N, AEStronglyMeasurable (fun x => F N x • fderiv ℝ f x v) volume := fun N =>
    ((hhm N).mul hφm).smul hf'.aestronglyMeasurable
  have mB : ∀ N, AEStronglyMeasurable (fun x => ((h N x : ℂ) * fderiv ℝ φ x v) • f x) volume := fun N =>
    ((hhm N).mul hφ'm).smul hfm
  have mC : ∀ N, AEStronglyMeasurable (fun x => ((fderiv ℝ (h N) x v : ℂ) * φ x) • f x) volume :=
    fun N => ((hh'm N).mul hφm).smul hfm
  -- integration by parts for each cut-off
  have hN : ∀ N, ∫ x, F N x • fderiv ℝ f x v =
      -((∫ x, ((fderiv ℝ (h N) x v : ℂ) * φ x) • f x) + ∫ x, ((h N x : ℂ) * fderiv ℝ φ x v) • f x) := by
    intro N
    have hC := iC.mono' (mC N) (bC N)
    have hB := iB.mono' (mB N) (bB N)
    have hF'f : Integrable (fun x => fderiv ℝ (F N) x v • f x) := by
      simp_rw [hFv, add_smul]
      exact hC.add hB
    have hFf : Integrable (fun x => F N x • f x) := by
      refine iB.mono' (((hhm N).mul hφm).smul hfm) (Eventually.of_forall fun x => ?_)
      rw [norm_smul, hF, norm_mul]
      gcongr
      calc ‖(h N x : ℂ)‖ * ‖φ x‖ ≤ 1 * K := by gcongr; exacts [hh1 N x, hφb x]
        _ = K := one_mul K
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := F N) (g := f)
      (v := v) hF'f (iA.mono' (mA N) (bA N)) hFf (fun x _ => hFd N x)
      (fun x hx => hdiff x (htsupp N x hx))
    rw [hibp]
    simp_rw [hFv, add_smul]
    rw [integral_add hC hB]
  -- the limits
  have hev : ∀ x : V, x ≠ 0 → ∀ᶠ N : ℕ in atTop, 1 / ((N : ℝ) + 1) ≤ ‖x‖ := by
    intro x hx
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hx)
    refine eventually_atTop.2 ⟨N₀, fun N hN => ?_⟩
    refine le_trans ?_ hN₀.le
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN)
  have tA : Tendsto (fun N : ℕ => ∫ x, F N x • fderiv ℝ f x v) atTop (𝓝 (∫ x, φ x • fderiv ℝ f x v)) := by
    refine tendsto_integral_of_dominated_convergence _ mA iA bA ?_
    filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev x hx] with N hN
    rw [hF]; simp only; rw [(h1 N x hN).1]; simp
  have tB : Tendsto (fun N : ℕ => ∫ x, ((h N x : ℂ) * fderiv ℝ φ x v) • f x) atTop
      (𝓝 (∫ x, fderiv ℝ φ x v • f x)) := by
    refine tendsto_integral_of_dominated_convergence _ mB iB bB ?_
    filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev x hx] with N hN
    rw [(h1 N x hN).1]; simp
  have tC : Tendsto (fun N : ℕ => ∫ x, ((fderiv ℝ (h N) x v : ℂ) * φ x) • f x) atTop (𝓝 0) := by
    have h0 : (∫ x : V, (0 : G)) = 0 := integral_zero _ _
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence _ mC iC bC ?_
    filter_upwards [hae] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev x hx] with N hN
    rw [(h1 N x hN).2]; simp
  have hlim := tendsto_nhds_unique tA (((tC.add tB).neg).congr fun N => (hN N).symm)
  rw [zero_add] at hlim
  exact hlim

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The plane wave `e^{−i⟨x, u⟩}` and its derivative `∂_v e^{−i⟨x, u⟩} = −i⟨v, u⟩ e^{−i⟨x, u⟩}`. -/
theorem hasFDerivAt_cexp_neg_inner (u x : V) :
    HasFDerivAt (fun y : V => Complex.exp (-(Complex.I * ⟪y, u⟫)))
      (Complex.exp (-(Complex.I * ⟪x, u⟫)) • ((-Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ u)))) x := by
  have h1 : HasFDerivAt (fun y : V => ((⟪y, u⟫ : ℝ) : ℂ)) (Complex.ofRealCLM.comp (innerSL ℝ u)) x := by
    have : HasFDerivAt (fun y : V => ⟪y, u⟫) (innerSL ℝ u) x := by
      have := (innerSL ℝ u).hasFDerivAt (x := x)
      simpa [real_inner_comm] using this
    exact Complex.ofRealCLM.hasFDerivAt.comp x this
  have h2 := ((h1.const_mul Complex.I).neg).cexp
  convert h2 using 1
  ext w
  simp only [smul_apply, neg_apply, smul_eq_mul]
  simp [mul_comm]

/-- **The Fourier transform of a derivative of a function singular at `0`**: under the hypotheses of
`integral_smul_fderiv_eq_neg_of_punctured`,
`∫ e^{−i⟨x, u⟩} ∂_v f(x) dx = i⟨v, u⟩ ∫ e^{−i⟨x, u⟩} f(x) dx`. -/
theorem integral_cexp_smul_fderiv [Nontrivial V] {f : V → G} (v u : V)
    (hdiff : ∀ x ≠ 0, DifferentiableAt ℝ f x) (hf : Integrable f)
    (hf' : Integrable fun x => fderiv ℝ f x v)
    (hf0 : IntegrableOn (fun x => ‖x‖⁻¹ * ‖f x‖) (ball 0 1)) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) • fderiv ℝ f x v =
      (Complex.I * ⟪v, u⟫) • ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) • f x := by
  have hφ : ContDiff ℝ 1 fun y : V => Complex.exp (-(Complex.I * ⟪y, u⟫)) :=
    Complex.contDiff_exp.comp ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_id.inner ℝ contDiff_const))).neg)
  have hder : ∀ x, fderiv ℝ (fun y : V => Complex.exp (-(Complex.I * ⟪y, u⟫))) x v =
      -(Complex.I * ⟪v, u⟫) * Complex.exp (-(Complex.I * ⟪x, u⟫)) := fun x => by
    rw [(hasFDerivAt_cexp_neg_inner u x).fderiv]
    simp only [smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      innerSL_apply_apply, Complex.ofRealCLM_apply, smul_eq_mul, real_inner_comm u v]
    ring
  have hnorm : ∀ x : V, ‖Complex.exp (-(Complex.I * ⟪x, u⟫))‖ = 1 := fun x => by
    rw [Complex.norm_exp]; simp
  rw [integral_smul_fderiv_eq_neg_of_punctured (K := max 1 (‖v‖ * ‖u‖)) hdiff hf hf' hf0 hφ
    (fun x => by rw [hnorm]; exact le_max_left _ _) (fun x => by
      rw [hder, norm_mul, hnorm, mul_one, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (abs_real_inner_le_norm v u).trans (le_max_right _ _))]
  simp_rw [hder, mul_smul]
  rw [integral_smul, neg_smul, neg_neg, mul_smul]

end ClassicalAnalysis
