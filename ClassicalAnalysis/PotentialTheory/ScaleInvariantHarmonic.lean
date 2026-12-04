/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# A scale-invariant harmonic function on `E ∖ {0}` is constant

Let `E` be a finite-dimensional real inner product space and `u : E → ℝ` harmonic on
`E ∖ {0}` and invariant under positive dilations, `u (t • x) = u x` for `t > 0`.  Then
`fderiv u = 0` on `E ∖ {0}` (`fderiv_eq_zero_of_harmonicOnNhd_of_scaleInvariant`), and when
`dim E ≥ 2`, so that `E ∖ {0}` is connected, `u` is constant there
(`exists_const_of_harmonicOnNhd_of_scaleInvariant`).

This is the one analytic input of the converse for outer spherical monogenics
(`Spherical/OuterMonogenic.lean`).  The classical route goes through the sphere: a
degree-zero function is a function on `S^{n-1}`, harmonic becomes annihilated by the
Laplace–Beltrami operator, and integrating against the function itself on the sphere
kills its gradient.  That needs a Laplace–Beltrami operator and Green's formula on the
sphere, which neither mathlib nor the library has (the library's surface measure,
`ClassicalAnalysis/Sphere/Polar.lean`, came later and carries neither), so the proof here integrates over `E`
instead, against a radial cut-off supported in an annulus.

**The argument.**  Fix `x₀ ≠ 0`, and let `φ x = ψ (‖x‖²)` for a bump `ψ` equal to `1` at
`‖x₀‖²` and vanishing on `(−∞, ‖x₀‖²/2]`, so that `φ` is smooth, compactly supported and zero
near `0`.  For an orthonormal basis `bᵢ` and `∂ᵢ` the derivative along `bᵢ`, integration by
parts (mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) against `∂ᵢ u` gives
`∫ φ u ∂ᵢ∂ᵢ u = −∫ ∂ᵢ(φ u) ∂ᵢ u`.  Summing over `i`, the left side is `∫ φ u Δu = 0`.  On the
right, `∂ᵢ(φ u) = (∂ᵢ φ) u + φ ∂ᵢ u` and `∑ᵢ ∂ᵢ φ ∂ᵢ u = 2 ψ'(‖x‖²) · Du(x) x`, which is the
Euler derivative of `u` and vanishes by scale invariance.  What is left is
`∫ φ ∑ᵢ (∂ᵢ u)² = 0`; the integrand is continuous and nonnegative, so it vanishes, and at
`x₀`, where `φ = 1`, every `∂ᵢ u` does.

No integral over a sphere or a boundary appears: every integrand is compactly supported
away from `0`, where `u` need not even be defined sensibly.

**Why `dim E ≥ 2` is needed for constancy.**  On `ℝ ∖ {0}` a function equal to one constant
on each half-line is harmonic and scale-invariant; the derivative statement still holds, but
the two constants are unrelated.
-/

@[expose] public section

open MeasureTheory Filter Set Topology
open scoped ContDiff InnerProductSpace Laplacian

noncomputable section

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ## Products with a factor supported inside an open set -/

/-- A continuous `a` whose closed support lies in the open set `U`, times a function merely
continuous on `U`, is continuous everywhere: off `U`, `a` vanishes on a neighbourhood. -/
theorem continuous_mul_of_tsupport_subset {F : Type*} [TopologicalSpace F] {U : Set F}
    (hU : IsOpen U) {a h : F → ℝ} (ha : Continuous a) (hsupp : tsupport a ⊆ U)
    (hh : ContinuousOn h U) : Continuous fun x => a x * h x := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact ha.continuousAt.mul (hh.continuousAt (hU.mem_nhds hx))
  · have hzero : a =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq).1 fun h => hx (hsupp h)
    refine continuousAt_const.congr (f := fun _ => (0 : ℝ)) ?_
    filter_upwards [hzero] with y hy
    simp [hy]

/-- **The smooth counterpart**: a smooth `φ` with closed support in the open `U`, times a function
smooth on `U`, is smooth everywhere, for `φ` valued in any normed `ℝ`-algebra `𝕜` acting on `G`. -/
theorem contDiff_smul_of_tsupport_subset {E 𝕜 G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedSpace ℝ G] [IsScalarTower ℝ 𝕜 G] {U : Set E} (hU : IsOpen U) {k : WithTop ℕ∞}
    {φ : E → 𝕜} (hφ : ContDiff ℝ k φ) (hφU : tsupport φ ⊆ U) {h : E → G}
    (hh : ContDiffOn ℝ k h U) : ContDiff ℝ k fun ξ => φ ξ • h ξ := by
  refine contDiff_iff_contDiffAt.2 fun ξ => ?_
  by_cases hξ : ξ ∈ U
  · exact hφ.contDiffAt.smul (hh.contDiffAt (hU.mem_nhds hξ))
  · have h0 : (fun ξ => φ ξ • h ξ) =ᶠ[𝓝 ξ] fun _ => (0 : G) := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h' => hξ (hφU h')] with η hη
      simp [hη]
    exact contDiffAt_const.congr_of_eventuallyEq h0

/-- `contDiff_smul_of_tsupport_subset` for real-valued products. -/
theorem contDiff_mul_of_tsupport_subset {U : Set E} (hU : IsOpen U) {k : WithTop ℕ∞}
    {a h : E → ℝ} (ha : ContDiff ℝ k a) (hsupp : tsupport a ⊆ U) (hh : ContDiffOn ℝ k h U) :
    ContDiff ℝ k fun x => a x * h x :=
  contDiff_smul_of_tsupport_subset hU ha hsupp hh

/-! ## The Euler derivative of a scale-invariant function -/

/-- **Euler's identity in degree zero.**  A function invariant under positive dilations has
vanishing radial derivative wherever it is differentiable: `Du(x) x = 0`. -/
theorem fderiv_apply_self_eq_zero_of_scaleInvariant {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {u : E → F} {x : E} (hu : DifferentiableAt ℝ u x)
    (hscale : ∀ t : ℝ, 0 < t → u (t • x) = u x) : fderiv ℝ u x x = 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hcomp : HasDerivAt (fun t : ℝ => u (t • x)) (fderiv ℝ u x x) 1 := by
    have hu' : HasFDerivAt u (fderiv ℝ u x) ((1 : ℝ) • x) := by
      rw [one_smul]
      exact hu.hasFDerivAt
    exact hu'.comp_hasDerivAt 1 hline
  have hconst : HasDerivAt (fun t : ℝ => u (t • x)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (u x)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with t ht
    exact hscale t ht
  exact hcomp.unique hconst

/-! ## The integration-by-parts argument -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **A scale-invariant harmonic function on `E ∖ {0}` has vanishing derivative there.**

The hypotheses ask nothing of `u` at `0`.  See the module docstring for the argument: one
integration by parts on `E` against a radial cut-off supported in an annulus around the
sphere through `x₀`. -/
theorem fderiv_eq_zero_of_harmonicOnNhd_of_scaleInvariant {u : E → ℝ}
    (hu : InnerProductSpace.HarmonicOnNhd u {0}ᶜ)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x : E, x ≠ 0 → u (t • x) = u x) {x₀ : E} (hx₀ : x₀ ≠ 0) :
    fderiv ℝ u x₀ = 0 := by
  classical
  set U : Set E := {0}ᶜ with hUdef
  have hUo : IsOpen U := isOpen_compl_singleton
  have hu2 : ContDiffOn ℝ 2 u U := hu.contDiffOn
  have hudiff : ∀ x ∈ U, DifferentiableAt ℝ u x := fun x hx =>
    (hu2.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hx)
  set μ : Measure E := Measure.addHaar
  set b := stdOrthonormalBasis ℝ E
  -- the radial cut-off
  set c : ℝ := ‖x₀‖ ^ 2 with hcdef
  have hc : 0 < c := by positivity
  set ψ : ContDiffBump c :=
    { rIn := c / 4
      rOut := c / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  set φ : E → ℝ := fun x => ψ (‖x‖ ^ 2) with hφdef
  have hφs : ContDiff ℝ ∞ φ := ψ.contDiff.comp (contDiff_norm_sq ℝ)
  have hφnn : ∀ x, 0 ≤ φ x := fun x => ψ.nonneg
  have hφ0 : ∀ x : E, ‖x‖ ^ 2 < c / 2 → φ x = 0 := fun x hx =>
    ψ.zero_of_le_dist (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      change c / 2 ≤ c - ‖x‖ ^ 2
      linarith)
  have hφtsupp : tsupport φ ⊆ U := by
    intro x hx hx0
    rw [Set.mem_singleton_iff] at hx0
    subst hx0
    refine (notMem_tsupport_iff_eventuallyEq).2 ?_ hx
    have hopen : IsOpen {y : E | ‖y‖ ^ 2 < c / 2} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    filter_upwards [hopen.mem_nhds (by simp; positivity)] with y hy
    exact hφ0 y hy
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (c + 1)) fun x hx => ?_
    have hx' : c + 1 < ‖x‖ := by simpa using hx
    refine ψ.zero_of_le_dist ?_
    rw [Real.dist_eq, abs_of_nonneg (by nlinarith)]
    change c / 2 ≤ ‖x‖ ^ 2 - c
    nlinarith
  have hφx₀ : φ x₀ = 1 :=
    ψ.one_of_mem_closedBall (by rw [Metric.mem_closedBall, dist_self]; exact ψ.rIn_pos.le)
  have hφd : ∀ x v, fderiv ℝ φ x v = deriv ψ (‖x‖ ^ 2) * (2 * ⟪x, v⟫_ℝ) := by
    intro x v
    have hn : HasFDerivAt (fun y : E => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasFDerivAt_id x).norm_sq
    have hψ : HasDerivAt ψ (deriv ψ (‖x‖ ^ 2)) (‖x‖ ^ 2) :=
      ((ψ.contDiff (n := 1)).differentiable (by norm_num) _).hasDerivAt
    have hφx : HasFDerivAt φ (deriv ψ (‖x‖ ^ 2) • (2 • innerSL ℝ x)) x :=
      HasDerivAt.comp_hasFDerivAt (h₂ := (ψ : ℝ → ℝ)) (f := fun y : E => ‖y‖ ^ 2) x hψ hn
    rw [hφx.fderiv]
    simp [innerSL_apply_apply]
  -- the directional derivatives of `u`
  set G : Fin (Module.finrank ℝ E) → E → ℝ := fun i y => fderiv ℝ u y (b i) with hGdef
  have hDu : ContDiffOn ℝ 1 (fderiv ℝ u) U := hu2.fderiv_of_isOpen hUo (by norm_num)
  have hG1 : ∀ i, ContDiffOn ℝ 1 (G i) U := fun i => hDu.clm_apply contDiffOn_const
  have hGd : ∀ i, ∀ x ∈ U, DifferentiableAt ℝ (G i) x := fun i x hx =>
    ((hG1 i).differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hx)
  have hGc : ∀ i, ContinuousOn (G i) U := fun i => (hG1 i).continuousOn
  have hG'c : ∀ i, ContinuousOn (fun x => fderiv ℝ (G i) x (b i)) U := fun i =>
    ((hG1 i).continuousOn_fderiv_of_isOpen hUo (by norm_num)).clm_apply continuousOn_const
  -- the product `F = φ u`
  set F : E → ℝ := fun x => φ x * u x with hFdef
  have hF : ContDiff ℝ 2 F :=
    contDiff_mul_of_tsupport_subset hUo (hφs.of_le (by simp)) hφtsupp hu2
  have hFtsupp : tsupport F ⊆ U := tsupport_mul_subset_left.trans hφtsupp
  have hFc : HasCompactSupport F := hφc.mul_right
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hF'c : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  -- integrability of the three products
  have hA : ∀ i, Integrable (fun x => F x * fderiv ℝ (G i) x (b i)) μ := fun i =>
    (continuous_mul_of_tsupport_subset hUo hF.continuous hFtsupp (hG'c i)).integrable_of_hasCompactSupport
      hFc.mul_right
  have hB : ∀ i, Integrable (fun x => fderiv ℝ F x (b i) * G i x) μ := fun i =>
    (continuous_mul_of_tsupport_subset hUo (hF'c.clm_apply continuous_const)
      ((tsupport_fderiv_apply_subset ℝ (b i)).trans hFtsupp) (hGc i)).integrable_of_hasCompactSupport
      (hFc.fderiv_apply (𝕜 := ℝ) (b i)).mul_right
  have hC : ∀ i, Integrable (fun x => F x * G i x) μ := fun i =>
    (continuous_mul_of_tsupport_subset hUo hF.continuous hFtsupp (hGc i)).integrable_of_hasCompactSupport
      hFc.mul_right
  -- integration by parts in each direction
  have hIBP : ∀ i, ∫ x, F x * fderiv ℝ (G i) x (b i) ∂μ =
      -∫ x, fderiv ℝ F x (b i) * G i x ∂μ := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hB i) (hA i) (hC i)
      (fun x _ => hFd x) (fun x hx => hGd i x (hFtsupp hx))
  -- `Δu = 0` kills the left-hand sides
  have hΔ : ∀ x ∈ U, ∑ i, fderiv ℝ (G i) x (b i) = 0 := by
    intro x hx
    have hlap : Δ u x = 0 := (hu x hx).2.eq_of_nhds
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b] at hlap
    rw [← hlap]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hDux : DifferentiableAt ℝ (fderiv ℝ u) x :=
      (hDu.differentiableOn (by norm_num)).differentiableAt (hUo.mem_nhds hx)
    rw [iteratedFDeriv_two_apply]
    simp [hGdef, fderiv_clm_apply hDux (differentiableAt_const (b i))]
  have hleft : ∑ i, ∫ x, F x * fderiv ℝ (G i) x (b i) ∂μ = 0 := by
    rw [← integral_finsetSum Finset.univ fun i _ => hA i]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    change ∑ i, F x * fderiv ℝ (G i) x (b i) = 0
    rw [← Finset.mul_sum]
    by_cases hx : x ∈ U
    · simp [hΔ x hx]
    · have hx0 : x = 0 := by simpa [hUdef] using hx
      simp [hFdef, hx0, hφ0 0 (by simp; positivity)]
  -- the Euler identity kills the cross term on the right-hand sides
  set Q : E → ℝ := fun x => φ x * ∑ i, G i x ^ 2 with hQdef
  have hright : ∀ x, ∑ i, fderiv ℝ F x (b i) * G i x = Q x := by
    intro x
    by_cases hx : x ∈ U
    · have hφdx : DifferentiableAt ℝ φ x := hφs.differentiable (by simp) x
      have hprod : fderiv ℝ F x = φ x • fderiv ℝ u x + u x • fderiv ℝ φ x :=
        fderiv_fun_mul hφdx (hudiff x hx)
      have heuler : fderiv ℝ u x x = 0 :=
        fderiv_apply_self_eq_zero_of_scaleInvariant (hudiff x hx) fun t ht =>
          hscale t ht x (by simpa [hUdef] using hx)
      have hcross : ∑ i, fderiv ℝ φ x (b i) * G i x = 0 := by
        have hsum : ∑ i, fderiv ℝ φ x (b i) * G i x =
            deriv ψ (‖x‖ ^ 2) * 2 * fderiv ℝ u x (∑ i, ⟪b i, x⟫_ℝ • b i) := by
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hφd, map_smul, smul_eq_mul, real_inner_comm]
          ring
        rw [hsum, b.sum_repr' x, heuler, mul_zero]
      calc ∑ i, fderiv ℝ F x (b i) * G i x
          = φ x * ∑ i, G i x ^ 2 + u x * ∑ i, fderiv ℝ φ x (b i) * G i x := by
            rw [hprod, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [add_apply, smul_apply,
              smul_eq_mul]
            ring
        _ = Q x := by rw [hcross, mul_zero, add_zero]
    · have hx0 : x = 0 := by simpa [hUdef] using hx
      have hnot : x ∉ tsupport F := fun h => hx (hFtsupp h)
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      simp [hQdef, hx0, hφ0 0 (by simp; positivity)]
  -- hence `∫ φ ∑ᵢ (∂ᵢ u)² = 0`
  have hQc : Continuous Q :=
    continuous_mul_of_tsupport_subset hUo hφs.continuous hφtsupp
      (continuousOn_finsetSum _ fun i _ => (hGc i).pow 2)
  have hQint : Integrable Q μ := hQc.integrable_of_hasCompactSupport hφc.mul_right
  have hQnn : 0 ≤ Q := fun x => mul_nonneg (hφnn x) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hQ : ∫ x, Q x ∂μ = 0 := by
    have h1 : ∑ i, ∫ x, fderiv ℝ F x (b i) * G i x ∂μ = ∫ x, Q x ∂μ := by
      rw [← integral_finsetSum Finset.univ fun i _ => hB i]
      exact integral_congr_ae (Eventually.of_forall hright)
    have h2 : ∑ i, ∫ x, fderiv ℝ F x (b i) * G i x ∂μ = 0 := by
      have := hleft
      simp only [hIBP, Finset.sum_neg_distrib, neg_eq_zero] at this
      exact this
    rw [← h1, h2]
  have hQzero : Q = 0 :=
    (Continuous.ae_eq_iff_eq μ hQc continuous_const).1
      ((integral_eq_zero_iff_of_nonneg hQnn hQint).1 hQ)
  -- at `x₀`, where `φ = 1`, every directional derivative vanishes
  have hGx₀ : ∀ i, G i x₀ = 0 := by
    have hsum : ∑ i, G i x₀ ^ 2 = 0 := by
      have := congrFun hQzero x₀
      simpa [hQdef, hφx₀] using this
    intro i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (G i x₀)).1 hsum i
      (Finset.mem_univ i)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  ext v
  rw [← b.sum_repr' v, map_sum]
  simp only [map_smul, smul_eq_mul, zero_apply]
  exact Finset.sum_eq_zero fun i _ => by
    have := hGx₀ i
    simp only [hGdef] at this
    rw [this, mul_zero]

/-- **A scale-invariant harmonic function on `E ∖ {0}` is constant there when `dim E ≥ 2`.**
The dimension hypothesis is what makes `E ∖ {0}` connected, and it is necessary: see the
module docstring. -/
theorem exists_const_of_harmonicOnNhd_of_scaleInvariant (hE : 1 < Module.finrank ℝ E)
    {u : E → ℝ} (hu : InnerProductSpace.HarmonicOnNhd u {0}ᶜ)
    (hscale : ∀ t : ℝ, 0 < t → ∀ x : E, x ≠ 0 → u (t • x) = u x) :
    ∃ a, ∀ x : E, x ≠ 0 → u x = a := by
  have hrank : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hE
  obtain ⟨a, ha⟩ := isOpen_compl_singleton.exists_is_const_of_fderiv_eq_zero
    (isConnected_compl_singleton_of_one_lt_rank hrank (0 : E)).isPreconnected
    (hu.contDiffOn.differentiableOn (by norm_num))
    fun x hx => fderiv_eq_zero_of_harmonicOnNhd_of_scaleInvariant hu hscale hx
  exact ⟨a, fun x hx => ha x hx⟩

end ClassicalAnalysis
