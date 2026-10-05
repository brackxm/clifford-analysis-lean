/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.Poisson
import CliffordAnalysis.Analysis.PoissonKernel

/-!
# The Poisson integral is harmonic in the ball

For `n ≥ 2` and `f` continuous on `S^{n−1}`, the Poisson integral
`u(x) = ∫ (1 − |x|²)/(σ(S^{n−1}) |x − ω|ⁿ) f(ω) dσ(ω)` is harmonic in the open unit ball, in
mathlib's sense (`harmonicOnNhd_poissonIntegral`), and `u(rη)` is the Poisson integral of
`Spherical/Poisson.lean` (`poissonIntegral_smul`).  With the boundary values proved there, `u`
solves the Dirichlet problem on the ball for continuous data.

## The argument

The kernel is harmonic in `x` off its pole, and derivatives pass under the integral over the
compact sphere (`Analysis/PoissonKernel.lean`).  Twice, with the explicit gradient and Hessian of
the kernel, jointly continuous off the diagonal: `u` is `C²`, and each second derivative
`∂ᵥ∂ᵥ u` is the integral of `∂ᵥ∂ᵥ` of the kernel against `f`, taken through scalar slices, so
`Δu` is the integral of the trace of the Hessian against `f`, which is `0`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Laplacian InnerProductSpace

namespace CliffordAnalysis

/-! ## The Poisson integral -/

section PoissonIntegral

variable {n : ℕ}

/-- **The Poisson integral** of `f` on `S^{n−1}`:
`u(x) = ∫ (1 − |x|²)/(σ(S^{n−1}) |x − ω|ⁿ) f(ω) dσ(ω)`. -/
def poissonIntegral (n : ℕ) (f : unitSphere n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ ω, ((sphereMeasure n).real Set.univ)⁻¹ * f ω * poissonKernelFun n (ω : EuclideanSpace ℝ (Fin n)) x
    ∂sphereMeasure n

/-- `u(rη)` is the Poisson integral of `Spherical/Poisson.lean`. -/
theorem poissonIntegral_smul (f : unitSphere n → ℝ) (r : ℝ) (η : unitSphere n) :
    poissonIntegral n f (r • (η : EuclideanSpace ℝ (Fin n))) =
      ∫ ω, poissonKernel n r ω η * f ω ∂sphereMeasure n := by
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hη : ‖(η : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
  have hswap : ‖r • (η : EuclideanSpace ℝ (Fin n)) - ω‖ ^ 2 =
      ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ 2 := by
    rw [norm_smul_sub_sq_of_mem_unitSphere, norm_sub_rev, ← norm_neg, neg_sub,
      norm_smul_sub_sq_of_mem_unitSphere ω η, real_inner_comm]
  simp only [poissonKernelFun, poissonKernel, norm_smul, hη, mul_one, Real.norm_eq_abs, sq_abs]
  have hpow : ∀ a : ℝ, 0 ≤ a → (a ^ 2) ^ (-(n : ℝ) / 2) = (a ^ n)⁻¹ := fun a ha => by
    rw [← Real.rpow_natCast a 2, ← Real.rpow_mul ha, show ((2 : ℕ) : ℝ) * (-(n : ℝ) / 2) = -n by
      push_cast; ring, Real.rpow_neg ha, Real.rpow_natCast]
  rw [hswap, hpow _ (norm_nonneg _), div_eq_mul_inv, mul_inv]
  ring

/-- **The derivative of the Poisson integral** in the open unit ball:
`Du(x) = ∫ σ⁻¹ f(ω) ⟨∇ₓ(kernel)(ω, x), ·⟩ dσ(ω)`, differentiating under the integral. -/
theorem hasFDerivAt_poissonIntegral {f : unitSphere n → ℝ} (hf : Continuous f)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 1) :
    HasFDerivAt (poissonIntegral n f)
      (∫ ω, (((sphereMeasure n).real Set.univ)⁻¹ * f ω) •
        innerSL ℝ (poissonKernelGrad n (ω : EuclideanSpace ℝ (Fin n)) x) ∂sphereMeasure n) x := by
  set σ := (sphereMeasure n).real Set.univ
  set U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  have hne : ∀ x ∈ U, ∀ ω : unitSphere n, x ≠ (ω : EuclideanSpace ℝ (Fin n)) := by
    intro x hx ω h
    have h1 : ‖x‖ < 1 := by simpa [U] using hx
    have h2 : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    rw [h] at h1
    linarith
  have hmap : ∀ p ∈ U ×ˢ (Set.univ : Set (unitSphere n)),
      (p.1, (p.2 : EuclideanSpace ℝ (Fin n))) ∈
        {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | q.1 ≠ q.2} :=
    fun p hp => hne p.1 hp.1 p.2
  have hcm : Continuous fun p : EuclideanSpace ℝ (Fin n) × unitSphere n =>
      (p.1, (p.2 : EuclideanSpace ℝ (Fin n))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  set c : unitSphere n → ℝ := fun ω => σ⁻¹ * f ω
  have hc : Continuous c := continuous_const.mul hf
  have hK := (continuousOn_poissonKernelFun (E := EuclideanSpace ℝ (Fin n)) n).comp
    hcm.continuousOn hmap
  have hGr := (continuousOn_poissonKernelGrad (E := EuclideanSpace ℝ (Fin n)) n).comp
    hcm.continuousOn hmap
  have hFc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × unitSphere n =>
      c p.2 * poissonKernelFun n (p.2 : EuclideanSpace ℝ (Fin n)) p.1) (U ×ˢ Set.univ) :=
    (hc.comp continuous_snd).continuousOn.mul hK
  have hF'c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × unitSphere n =>
      c p.2 • innerSL ℝ (poissonKernelGrad n (p.2 : EuclideanSpace ℝ (Fin n)) p.1))
      (U ×ˢ Set.univ) :=
    (hc.comp continuous_snd).continuousOn.smul ((innerSL ℝ).continuous.comp_continuousOn hGr)
  have hFs : ∀ x ∈ U, Continuous fun ω : unitSphere n =>
      c ω * poissonKernelFun n (ω : EuclideanSpace ℝ (Fin n)) x := fun x hx =>
    hFc.comp_continuous (continuous_const.prodMk continuous_id) fun ω => ⟨hx, trivial⟩
  have hd1 : ∀ x ∈ U, ∀ ω : unitSphere n,
      HasFDerivAt (fun y => c ω * poissonKernelFun n (ω : EuclideanSpace ℝ (Fin n)) y)
        (c ω • innerSL ℝ (poissonKernelGrad n (ω : EuclideanSpace ℝ (Fin n)) x)) x :=
    fun x hx ω => (hasFDerivAt_poissonKernelFun (n : ℝ) (hne x hx ω)).const_mul (c ω)
  exact hasFDerivAt_integral_of_continuousOn Metric.isOpen_ball hFs hF'c hd1 hx

/-- **The Poisson integral of a continuous function is harmonic in the open unit ball**, in
mathlib's sense: `C²` there, with vanishing Laplacian. -/
theorem harmonicOnNhd_poissonIntegral {f : unitSphere n → ℝ} (hf : Continuous f) :
    HarmonicOnNhd (poissonIntegral n f) (Metric.ball 0 1) := by
  set σ := (sphereMeasure n).real Set.univ
  set U : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  have hU : IsOpen U := Metric.isOpen_ball
  have hne : ∀ x ∈ U, ∀ ω : unitSphere n, x ≠ (ω : EuclideanSpace ℝ (Fin n)) := by
    intro x hx ω h
    have h1 : ‖x‖ < 1 := by simpa [U] using hx
    have h2 : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 := by simp
    rw [h] at h1
    linarith
  have hmap : ∀ p ∈ U ×ˢ (Set.univ : Set (unitSphere n)),
      (p.1, (p.2 : EuclideanSpace ℝ (Fin n))) ∈
        {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | q.1 ≠ q.2} :=
    fun p hp => hne p.1 hp.1 p.2
  have hcm : Continuous fun p : EuclideanSpace ℝ (Fin n) × unitSphere n =>
      (p.1, (p.2 : EuclideanSpace ℝ (Fin n))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  set c : unitSphere n → ℝ := fun ω => σ⁻¹ * f ω
  have hc : Continuous c := continuous_const.mul hf
  set F' : EuclideanSpace ℝ (Fin n) → unitSphere n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ω => c ω • innerSL ℝ (poissonKernelGrad n (ω : EuclideanSpace ℝ (Fin n)) x)
  set G' : EuclideanSpace ℝ (Fin n) → unitSphere n →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun x ω => c ω • (innerSL ℝ).comp (poissonKernelHess n (ω : EuclideanSpace ℝ (Fin n)) x)
  have hGr := (continuousOn_poissonKernelGrad (E := EuclideanSpace ℝ (Fin n)) n).comp
    hcm.continuousOn hmap
  have hHe := (continuousOn_poissonKernelHess (E := EuclideanSpace ℝ (Fin n)) n).comp
    hcm.continuousOn hmap
  have hF'c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × unitSphere n => F' p.1 p.2)
      (U ×ˢ Set.univ) :=
    (hc.comp continuous_snd).continuousOn.smul ((innerSL ℝ).continuous.comp_continuousOn hGr)
  have hG'c : ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × unitSphere n => G' p.1 p.2)
      (U ×ˢ Set.univ) :=
    (hc.comp continuous_snd).continuousOn.smul
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (innerSL ℝ)).continuous.comp_continuousOn hHe)
  have hF's : ∀ x ∈ U, Continuous (F' x) := fun x hx =>
    hF'c.comp_continuous (continuous_const.prodMk continuous_id) fun ω => ⟨hx, trivial⟩
  have hG's : ∀ x ∈ U, Continuous (G' x) := fun x hx =>
    hG'c.comp_continuous (continuous_const.prodMk continuous_id) fun ω => ⟨hx, trivial⟩
  have hd2 : ∀ x ∈ U, ∀ ω, HasFDerivAt (F' · ω) (G' x ω) x := fun x hx ω =>
    ((innerSL ℝ).hasFDerivAt.comp x (hasFDerivAt_poissonKernelGrad (n : ℝ) (hne x hx ω))).const_smul
      (c ω)
  have hD1 : ∀ x ∈ U, HasFDerivAt (poissonIntegral n f)
      (∫ ω, F' x ω ∂sphereMeasure n) x := fun x hx => hasFDerivAt_poissonIntegral hf hx
  have hD2 : ∀ x ∈ U, HasFDerivAt (fun y => ∫ ω, F' y ω ∂sphereMeasure n)
      (∫ ω, G' x ω ∂sphereMeasure n) x := fun x hx =>
    hasFDerivAt_integral_of_continuousOn hU hF's hG'c hd2 hx
  have hC2 : ∀ x ∈ U, ContinuousAt (fun y => ∫ ω, G' y ω ∂sphereMeasure n) x := fun x hx =>
    continuousAt_integral_of_continuousOn hU hG'c hx
  have htr : ∀ x ∈ U, ∀ ω : unitSphere n,
      ∑ i, inner ℝ (poissonKernelHess (n : ℝ) (ω : EuclideanSpace ℝ (Fin n)) x
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i))
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)) i) = 0 := fun x hx ω => by
    exact sum_inner_poissonKernelHess_eq_zero (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n)))
      (by simp) (by simp) (hne x hx ω)
  intro x hx
  refine ⟨?_, ?_⟩
  · have h : ContDiffAt ℝ ((1 : ℕ) + 1) (poissonIntegral n f) x := by
      rw [contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun y => ∫ ω, F' y ω ∂sphereMeasure n, ⟨U, hU.mem_nhds hx, hD1⟩, ?_⟩
      rw [show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
        contDiffAt_succ_iff_hasFDerivAt]
      refine ⟨fun y => ∫ ω, G' y ω ∂sphereMeasure n, ⟨U, hU.mem_nhds hx, hD2⟩, ?_⟩
      exact contDiffAt_zero.2 ⟨U, hU.mem_nhds hx, fun y hy => (hC2 y hy).continuousWithinAt⟩
    exact_mod_cast h
  · filter_upwards [hU.mem_nhds hx] with y hy
    set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hfd : fderiv ℝ (poissonIntegral n f) =ᶠ[𝓝 y]
        fun z => ∫ ω, F' z ω ∂sphereMeasure n := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact (hD1 z hz).fderiv
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (poissonIntegral n f)) y :=
      ((hD2 y hy).congr_of_eventuallyEq hfd).differentiableAt
    have hsec : ∀ v, fderiv ℝ (fderiv ℝ (poissonIntegral n f)) y v v =
        ∫ ω, c ω * inner ℝ (poissonKernelHess (n : ℝ) (ω : EuclideanSpace ℝ (Fin n)) y v) v
          ∂sphereMeasure n := fun v => by
      have h1 : fderiv ℝ (fderiv ℝ (poissonIntegral n f)) y v v =
          fderiv ℝ (fun z => fderiv ℝ (poissonIntegral n f) z v) y v := by
        rw [fderiv_clm_apply hdiff (differentiableAt_const v)]
        simp
      have hgv : (fun z => fderiv ℝ (poissonIntegral n f) z v) =ᶠ[𝓝 y]
          fun z => ∫ ω, F' z ω v ∂sphereMeasure n := by
        filter_upwards [hU.mem_nhds hy] with z hz
        rw [(hD1 z hz).fderiv,
          ContinuousLinearMap.integral_apply (integrable_sphereMeasure_of_continuous (hF's z hz))]
      have hFv : ∀ z ∈ U, Continuous fun ω => F' z ω v := fun z hz =>
        (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (hF's z hz)
      have hGv : ContinuousOn
          (fun p : EuclideanSpace ℝ (Fin n) × unitSphere n => (G' p.1 p.2).flip v)
          (U ×ˢ Set.univ) :=
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) v).continuous.comp
          (ContinuousLinearMap.flipₗᵢ ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
            ℝ).continuous).comp_continuousOn hG'c
      have hdv : ∀ z ∈ U, ∀ ω, HasFDerivAt (fun z => F' z ω v) ((G' z ω).flip v) z :=
        fun z hz ω => by
          have h := (hd2 z hz ω).clm_apply (hasFDerivAt_const v z)
          simpa using h
      have hder := hasFDerivAt_integral_of_continuousOn (μ := sphereMeasure n) hU hFv hGv hdv hy
      have hGvy : Continuous fun ω => (G' y ω).flip v :=
        hGv.comp_continuous (continuous_const.prodMk continuous_id) fun ω => ⟨hy, trivial⟩
      rw [h1, (hder.congr_of_eventuallyEq hgv).fderiv,
        ContinuousLinearMap.integral_apply (integrable_sphereMeasure_of_continuous hGvy)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp [G']
    simp only [hsec, Pi.zero_apply]
    rw [← integral_finsetSum]
    · simp only [← Finset.mul_sum, htr y hy, mul_zero, integral_zero]
    · intro i _
      have hcont : Continuous fun ω => G' y ω (b i) (b i) :=
        (ContinuousLinearMap.apply ℝ ℝ (b i)).continuous.comp
          ((ContinuousLinearMap.apply ℝ _ (b i)).continuous.comp (hG's y hy))
      refine (integrable_sphereMeasure_of_continuous hcont).congr
        (Eventually.of_forall fun ω => ?_)
      simp [G']

/-- **The Dirichlet problem on the ball for continuous data**, the boundary half: `u(rη) → f(η)`
uniformly in `η` as `r → 1⁻`, `n ≥ 2`; with `harmonicOnNhd_poissonIntegral`, `u` is harmonic in
the ball with boundary values `f`. -/
theorem tendstoUniformly_poissonIntegral (hn : 2 ≤ n) {f : unitSphere n → ℝ} (hf : Continuous f) :
    TendstoUniformly (fun (r : ℝ) (η : unitSphere n) =>
      poissonIntegral n f (r • (η : EuclideanSpace ℝ (Fin n))))
      f (𝓝[<] 1) := by
  have h := tendstoUniformly_integral_poissonKernel_mul hn hf
  simpa only [← poissonIntegral_smul] using h

end PoissonIntegral

end CliffordAnalysis
