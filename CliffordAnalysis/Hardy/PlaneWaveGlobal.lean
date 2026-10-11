/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.GCKCauchyPlaneWave
import CliffordAnalysis.Hardy.FueterSceGlobal
import CliffordAnalysis.Hardy.CKPrimitive

/-!
# Plane wave decompositions on whole domains

[DDG23, Remark 5.5, p. 16; Theorem 5.3, p. 15]; [Som88, Corollary 1, p. 111]; [DSS92, III.4.1,
(4.5), p. 338; III.4.3, (4.8), p. 341]; [Som88, Theorem 2, p. 108]. The plane wave decompositions of
`Hardy/GCKCauchyPlaneWave.lean` and `Hardy/GCKMonomialPlaneWave.lean`, proved there near each axis
point, hold on whole connected domains, by the identity theorem: both sides are monogenic there
and agree near an axis point. The plane-wave side is monogenic as an integral over
the sphere of monogenic plane waves `ψ_ω(g(x₀ − i⟨x, ω⟩))` with a kernel jointly smooth in the point
and the direction (`smoothCKMonogenicOnNhd_integral_param`, `planeWaveKernel`).

* The Cauchy kernel and its derivatives, on both half spaces `x₀ ≠ 0`:

  `∏_{i<j}(−n − i) ∫_{S^{n−1}} ψ_ω((x₀ − i⟨x, ω⟩)^{−n−j}) dσ(ω)
  = sgn(x₀)^{n+1} σ(S^{n−1}) ∂₀ʲ (x̄/|x|^{n+1})`

  (`integral_planeWave_iterate_ckCauchyKernel_of_ne_zero`; `j = 0`:
  `integral_planeWave_ckCauchyKernel_of_ne_zero`),
  `ψ_ω((x₀ − i⟨x, ω⟩)^{−n}) = (x₀ + ⟨x, ω⟩ ω)^{−n}`.
* Plane-wave integrals `∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω)` of `f` holomorphic on an open `D` are
  monogenic wherever the plane-wave points stay in `D` (`smoothCKMonogenicOnNhd_planeWaveIntegral`),
  the source's (4.5) of [DSS92, III.4.1] for `f` not entire; so the generalized power plane-wave
  integrals `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω)` of [DSS92, III.4.3, (4.8)] are monogenic on both
  half spaces, for every `α` (`smoothCKMonogenicOnNhd_planeWaveIntegral_cpow`), the source's
  `C_α^±(Pₖ)` for real `α`. Differentiating under the integral, `∂₀` of such an integral is
  `∫ ψ_ω(i f'(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω)` and `D` of it `∫ ψ_ω(−i f') h dσ`
  (`smoothCKTimeDerivative_planeWaveIntegral`, `smoothCKSpatialDirac_planeWaveIntegral`), the
  identity `D p^{α+1} = (α + 1) t p^α` behind [Som88, Theorem 2], whose recurrences
  `D C_{α+1} = (α + 1) S_α` and `D S_{α+1} = −(α + 1) C_α` follow for real `α`
  (`smoothCKSpatialDirac_planeWaveIntegral_cpow`,
  `smoothCKSpatialDirac_planeWaveIntegral_cpow_sphereMulWeight`).
* The generalized CK extension of `Re f|_ℝ`, `f` holomorphic on a disc `|z − c| < R` about a
  real `c`, continues from `|x₀ − c| + |x| < R` to the whole ball `(x₀ − c)² + |x|² < R²` as
  `σ⁻¹ ∫ ψ_ω(f(x₀ − i⟨x, ω⟩)) dσ(ω)` (`smoothCKMonogenicOnNhd_integral_planeWave_of_ball`,
  [DDG23, Theorem 5.2]).
* The Fueter–Sce map, `n = 2m + 1`, for `f` intrinsic holomorphic on `D`: on every connected open
  set meeting the axis on which the plane-wave points `x₀ − i⟨x, ω⟩` stay in `D`,
  `γ_m ∫ ψ_ω(f⁽²ᵐ⁾(x₀ − i⟨x, ω⟩)) dσ(ω) = σ(S^{n−1}) Δᵐ [f(x₀ + x)]`
  (`smul_integral_planeWave_iteratedDeriv_eqOn_smoothCKLaplacian_iterate`), in particular on the
  whole ball `(x₀ − c)² + |x|² < R²` when `D` is the disc `|z − c| < R`, `c` real
  (`smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate_of_ball`).

Since `⟨x, ω⟩ − x₀ ω = −ω (x₀ + ⟨x, ω⟩ ω)`, the integrands of [Som88, Corollary 1],
`(⟨x, t⟩ − x₀ t)^{−m}` for `m` even and `(⟨x, t⟩ − x₀ t)^{−m} t` for `m` odd, are
`(−1)^{m/2} (x₀ + ⟨x, t⟩ t)^{−m}` and `(−1)^{(m+1)/2} (x₀ + ⟨x, t⟩ t)^{−m}`; with the source's
constants `(m − 1)!/(2(2π)^m) = 1/(σ(S^{m−1}) ω_{m+1})`
(`factorial_div_two_pi_pow_eq_inv_sphereMeasure`), its two formulas are the case `j = 0`.

See the reference key in `references.md`.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **Parametric integrals of monogenic functions are monogenic**: over a compact parameter
space `α` with a finite measure, for `K` smooth on an open `W ⊆ (ℝ × ℝⁿ) × P`, `j` and `c`
continuous, `U` open with `(p, j(a)) ∈ W` for `p ∈ U`, and each `p ↦ K(p, j(a))` monogenic on `U`
(in coordinates), `p ↦ ∫ c(a) K(p, j(a)) dμ(a)` is monogenic on `U`. -/
theorem smoothCKMonogenicOnNhd_integral_param {α P : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : (ℝ × EuclideanPoint n) × P → EuclideanCliffordCoordinates n}
    {W : Set ((ℝ × EuclideanPoint n) × P)} (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W)
    {j : α → P} (hj : Continuous j) {c : α → ℝ} (hc : Continuous c)
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) (hUW : ∀ p ∈ U, ∀ a, (p, j a) ∈ W)
    (hmono : ∀ a, ∀ p ∈ U, smoothCKDirac (fun q => (𝔈).symm (K (q, j a))) p = 0) :
    SmoothCKMonogenicOnNhd (fun p => (𝔈).symm (∫ a, c a • K (p, j a) ∂μ)) U := by
  have hdK : ContinuousOn (fderiv ℝ K) W := hK.continuousOn_fderiv_of_isOpen hW (by simp)
  have hdiffK : ∀ q ∈ W, HasFDerivAt K (fderiv ℝ K q) q := fun q hq =>
    ((hK.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n,
      Φ = fun p => ∫ a, c a • K (p, j a) ∂μ := ⟨_, rfl⟩
  have hck : ckCoordinates (fun p => (𝔈).symm (Φ p)) = Φ := by
    funext p; simp [ckCoordinates]
  have hcont : ∀ p ∈ U, Continuous fun a => c a • K (p, j a) := fun p hp =>
    hc.smul (hK.continuousOn.comp_continuous (by fun_prop) (hUW p hp))
  have hint : ∀ p ∈ U, Integrable (fun a => c a • K (p, j a)) μ := fun p hp =>
    (hcont p hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- `Φ` is smooth on `U`
  have hΦs : ContDiffOn ℝ ∞ Φ U := by
    rw [contDiffOn_pi]
    intro s
    have hKs : ContDiffOn ℝ ∞ (fun q => K q s) W :=
      (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ).contDiff.comp_contDiffOn
        hK
    have h := contDiffOn_integral_of_contDiffOn (μ := μ) hW hKs hj hc hU hUW
    refine h.congr fun p hp => ?_
    have := (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ).integral_comp_comm
      (hint p hp)
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [hΦdef]
    simp only
    rw [← this]
    simp
  -- the derivative of `Φ`, under the integral
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ × EuclideanPoint n → α →
      (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n,
      D = fun p a => (fderiv ℝ K (p, j a)).comp (ContinuousLinearMap.inl ℝ _ P) := ⟨_, rfl⟩
  have hDK : ∀ p ∈ U, ∀ a, HasFDerivAt (fun q => K (q, j a)) (D p a) p := fun p hp a => by
    rw [hDdef]
    exact (hdiffK _ (hUW p hp a)).comp p (hasFDerivAt_prodMk_left p (j a))
  have hΦd : ∀ p ∈ U, HasFDerivAt Φ (∫ a, c a • D p a ∂μ) p := fun p hp => by
    have hF'c : ContinuousOn
        (fun q : (ℝ × EuclideanPoint n) × α => c q.2 • D q.1 q.2) (U ×ˢ univ) := by
      rw [hDdef]
      exact (hc.comp continuous_snd).continuousOn.smul
        ((hdK.comp (Continuous.continuousOn (by fun_prop)) fun q hq => hUW _ hq.1 _).clm_comp
          continuousOn_const)
    rw [hΦdef]
    exact hasFDerivAt_integral_of_continuousOn hU (fun x hx => hcont x hx) hF'c
      (fun x hx a => (hDK x hx a).const_smul (c a)) hp
  rw [show (fun p => (𝔈).symm (∫ a, c a • K (p, j a) ∂μ)) = fun p => (𝔈).symm (Φ p) by
    rw [hΦdef]]
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen hU, hck]
  refine ⟨hΦs, fun p hp => ?_⟩
  apply (𝔈).injective
  have hL : Continuous fun a => c a • D p a := by
    rw [hDdef]
    exact hc.smul ((hdK.comp_continuous (by fun_prop) (hUW p hp)).clm_comp continuous_const)
  have hLi : Integrable (fun a => c a • D p a) μ :=
    hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac
      (by rw [hck]; exact (hΦd p hp).differentiableAt),
    hck, (hΦd p hp).fderiv, Pi.zero_apply, map_zero, ContinuousLinearMap.integral_apply hLi]
  have hint' : ∀ v : ℝ × EuclideanPoint n, Integrable (fun a => c a • D p a v) μ := fun v =>
    (hL.clm_apply (continuous_const (y := v))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [ContinuousLinearMap.integral_apply hLi]
  simp only [smul_apply]
  simp only [← fun i => (cliffordCoordinateMulι i).integral_comp_comm (hint' ((0 : ℝ),
    standardBasisVector i))]
  rw [← integral_finsetSum _ fun i _ => ((cliffordCoordinateMulι i).integrable_comp
    (hint' ((0 : ℝ), standardBasisVector i))), ← integral_add (hint' _)
    (integrable_finsetSum _ fun i _ => ((cliffordCoordinateMulι i).integrable_comp
      (hint' ((0 : ℝ), standardBasisVector i))))]
  refine (integral_congr_ae (Eventually.of_forall fun a => ?_)).trans (integral_zero _ _)
  have hcka : ckCoordinates (fun q => (𝔈).symm (K (q, j a))) = fun q => K (q, j a) := by
    funext q; simp [ckCoordinates]
  have hCK := euclideanCliffordCoordinateEquiv_smoothCKDirac (n := n)
    (F := fun q => (𝔈).symm (K (q, j a))) (by rw [hcka]; exact (hDK p hp a).differentiableAt)
  rw [hmono a p hp, map_zero, hcka, (hDK p hp a).fderiv] at hCK
  simp only [map_smul, ← Finset.smul_sum, ← smul_add]
  rw [← hCK, smul_zero]

/-- The plane-wave variable `x₀ − i⟨x, v⟩` for any vector `v`. -/
def cauchyPlaneWaveArg (q : (ℝ × EuclideanPoint n) × EuclideanPoint n) : ℂ :=
  (q.1.1 : ℂ) - ((q.1.2 ⬝ᵥ q.2 : ℝ) : ℂ) * I

/-- The kernel `(x, v) ↦ ψ_v(g(x₀ − i⟨x, v⟩))` in coordinates, `ψ_v(a + ib) = a − b v`, for any
vector `v`. -/
def planeWaveKernel (g : ℂ → ℂ) (q : (ℝ × EuclideanPoint n) × EuclideanPoint n) :
    EuclideanCliffordCoordinates n :=
  (g (cauchyPlaneWaveArg q)).re • 𝔈 1 -
    (g (cauchyPlaneWaveArg q)).im • 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) q.2)

theorem planeWaveKernel_spherePoint (g : ℂ → ℂ) (p : ℝ × EuclideanPoint n) (η : unitSphere n) :
    planeWaveKernel g (p, spherePoint η) =
      𝔈 (planeWaveHom η (g ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I))) := by
  rw [planeWaveHom_apply, map_sub, map_smul, Algebra.algebraMap_eq_smul_one, map_smul]
  rfl

theorem contDiff_cauchyPlaneWaveArg : ContDiff ℝ ∞ (cauchyPlaneWaveArg (n := n)) := by
  have hdot : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => q.1.2 ⬝ᵥ q.2 := by
    unfold dotProduct
    exact ContDiff.sum fun i _ => by fun_prop
  exact (ofRealCLM.contDiff.comp (by fun_prop)).sub
    ((ofRealCLM.contDiff.comp hdot).mul contDiff_const)

theorem contDiffOn_planeWaveKernel {g : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g D) :
    ContDiffOn ℝ ∞ (planeWaveKernel (n := n) g) (cauchyPlaneWaveArg ⁻¹' D) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  have hz : ContDiffAt ℝ ∞ (fun q => g (cauchyPlaneWaveArg q)) q :=
    (((hg.contDiffOn hD).contDiffAt (hD.mem_nhds hq)).restrict_scalars ℝ).comp q
      contDiff_cauchyPlaneWaveArg.contDiffAt
  have hι : ContDiff ℝ ∞
      (fun v : EuclideanPoint n => 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) v)) :=
    (LinearMap.toContinuousLinearMap
      ((𝔈).toLinearMap ∘ₗ CliffordAlgebra.ι (euclideanQuadraticForm n))).contDiff
  exact ((reCLM.contDiff.contDiffAt.comp q hz).smul contDiffAt_const).sub
    ((imCLM.contDiff.contDiffAt.comp q hz).smul (hι.contDiffAt.comp q contDiffAt_snd))

/-- Each plane wave `ψ_ω(g(x₀ − i⟨x, ω⟩))` is monogenic where `x₀ − i⟨x, ω⟩ ∈ D`, `g` holomorphic
on `D`. -/
theorem smoothCKMonogenicAt_planeWaveKernel {g : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g D) (η : unitSphere n) {p : ℝ × EuclideanPoint n}
    (hp : cauchyPlaneWaveArg (p, spherePoint η) ∈ D) :
    SmoothCKMonogenicAt (fun q => (𝔈).symm (planeWaveKernel g (q, spherePoint η))) p := by
  have harg : ∀ q : ℝ × EuclideanPoint n,
      cauchyPlaneWaveArg (q, spherePoint η) = -I * planeWaveCoord η q := fun q => by
    rw [planeWaveCoord_apply]
    simp only [cauchyPlaneWaveArg, dotProduct, spherePoint]
    ring_nf
    rw [I_sq]
    ring
  have hfun : (fun q => (𝔈).symm (planeWaveKernel g (q, spherePoint η))) =
      fun q => planeWaveHom η ((fun z : ℂ => g (-I * z)) (planeWaveCoord η q)) := by
    funext q
    rw [planeWaveKernel_spherePoint, LinearEquiv.symm_apply_apply]
    show planeWaveHom η (g (cauchyPlaneWaveArg (q, spherePoint η))) =
      planeWaveHom η (g (-I * planeWaveCoord η q))
    rw [harg]
  have hO : IsOpen {z : ℂ | -I * z ∈ D} := hD.preimage (continuous_const.mul continuous_id)
  have hf : DifferentiableOn ℂ (fun z : ℂ => g (-I * z)) {z | -I * z ∈ D} := fun z hz =>
    ((hg.differentiableAt (hD.mem_nhds hz)).comp z
      ((differentiableAt_id.const_mul (-I)))).differentiableWithinAt
  have hp' : planeWaveCoord η p ∈ {z : ℂ | -I * z ∈ D} := by
    show -I * planeWaveCoord η p ∈ D
    rw [← harg]
    exact hp
  rw [hfun]
  exact smoothCKMonogenicOnNhd_monogenicPlaneWave η hO hf p hp'

theorem smoothCKDirac_planeWaveKernel {g : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hg : DifferentiableOn ℂ g D) (η : unitSphere n) {p : ℝ × EuclideanPoint n}
    (hp : cauchyPlaneWaveArg (p, spherePoint η) ∈ D) :
    smoothCKDirac (fun q => (𝔈).symm (planeWaveKernel g (q, spherePoint η))) p = 0 :=
  (smoothCKMonogenicAt_planeWaveKernel hD hg η hp).2

theorem cauchyPlaneWaveArg_ne_zero {q : (ℝ × EuclideanPoint n) × EuclideanPoint n}
    (hq : q.1.1 ≠ 0) : cauchyPlaneWaveArg q ≠ 0 := fun h => hq (by
  have := congrArg Complex.re h
  simpa [cauchyPlaneWaveArg] using this)

theorem differentiableOn_zpow_neg (k : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ => z ^ (-(k : ℤ))) {z | z ≠ 0} := fun _ hz =>
  (differentiableAt_zpow.2 (Or.inl hz)).differentiableWithinAt

/-- **The plane wave decomposition of `∂₀ʲ` of the Cauchy kernel on a half space** [DDG23,
Remark 5.5, p. 16], `n ≥ 1`: on `{t₀ x₀ > 0}`, `t₀ ≠ 0`, `∏_{i<j}(−n − i) ∫_{S^{n−1}}
ψ_ω((x₀ − i⟨x, ω⟩)^{−n−j}) dσ(ω) = sgn(t₀)^{n+1} σ(S^{n−1}) ∂₀ʲ (x̄/|x|^{n+1})`. -/
theorem integral_planeWave_iterate_ckCauchyKernel_of_mul_pos (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0)
    (j : ℕ) {p : ℝ × EuclideanPoint n} (hp : 0 < t₀ * p.1) :
    (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) •
      ∫ η, 𝔈 (planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) ^
        (-(n : ℤ) - j))) ∂sphereMeasure n =
      (SignType.sign t₀ : ℝ) ^ (n + 1) • (sphereMeasure n).real univ •
        𝔈 ((smoothCKTimeDerivative^[j] (ckCauchyKernel n)) p) := by
  set e : ℝ := (SignType.sign t₀ : ℝ) ^ (n + 1)
  set B : ℝ := ∏ i ∈ Finset.range j, (-(n : ℝ) - i)
  have hexp : -(n : ℤ) - j = -((n + j : ℕ) : ℤ) := by push_cast; ring
  simp only [hexp]
  set Ω : Set (ℝ × EuclideanPoint n) := {p | 0 < t₀ * p.1} with hΩdef
  have hΩ : IsOpen Ω := isOpen_lt continuous_const (by fun_prop)
  have hΩc : IsPreconnected Ω := by
    refine (convex_halfSpace_gt (f := fun p : ℝ × EuclideanPoint n => t₀ * p.1)
      ⟨fun x y => by simp [mul_add], fun c x => by simp only [Prod.smul_fst, smul_eq_mul]; ring⟩
      0).isPreconnected
  have hΩ0 : ∀ q ∈ Ω, q.1 ≠ 0 := fun q hq h => by
    simp only [hΩdef, mem_ofPred_eq, h, mul_zero, lt_irrefl] at hq
  have hF₁ : SmoothCKMonogenicOnNhd (fun p => (𝔈).symm
      (∫ η, B • planeWaveKernel (fun z => z ^ (-((n + j : ℕ) : ℤ))) (p, spherePoint η)
        ∂sphereMeasure n)) Ω :=
    smoothCKMonogenicOnNhd_integral_param
      (isOpen_ne.preimage contDiff_cauchyPlaneWaveArg.continuous)
      (contDiffOn_planeWaveKernel isOpen_ne (differentiableOn_zpow_neg _)) continuous_spherePoint
      continuous_const hΩ (fun q hq _ => cauchyPlaneWaveArg_ne_zero (hΩ0 q hq))
      (fun η q hq => smoothCKDirac_planeWaveKernel isOpen_ne (differentiableOn_zpow_neg _) η
        (cauchyPlaneWaveArg_ne_zero (hΩ0 q hq)))
  have hsub : Ω ⊆ axialDomain n ckKernelDomain := fun q hq => by
    have h1 := hΩ0 q hq
    have h2 := euclideanSqNorm_nonneg q.2
    show 0 < q.1 ^ 2 + euclideanSqNorm q.2
    positivity
  have hE : ∀ i, SmoothCKMonogenicOnNhd (smoothCKTimeDerivative^[i] (ckCauchyKernel n))
      (axialDomain n ckKernelDomain) := by
    intro i
    induction i with
    | zero => exact smoothCKMonogenicOnNhd_ckCauchyKernel
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ih.smoothCKTimeDerivative hn (isOpen_axialDomain isOpen_ckKernelDomain)
  have hF₂ : SmoothCKMonogenicOnNhd (fun p => (e * (sphereMeasure n).real univ) •
      (smoothCKTimeDerivative^[j] (ckCauchyKernel n)) p) Ω :=
    ((hE j).mono hsub).const_smul hΩ _
  obtain ⟨ε, hε, hloc⟩ := integral_planeWave_iterate_ckCauchyKernel hn ht₀ j
  have hA : IsOpen (axialDomain n (Metric.ball ((t₀, 0) : ℝ × ℝ) ε)) :=
    isOpen_axialDomain Metric.isOpen_ball
  have hA0 :
      ((t₀, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n (Metric.ball ((t₀, 0) : ℝ × ℝ) ε) := by
    rw [mem_axialDomain]
    convert Metric.mem_ball_self hε using 2
    simp [euclideanSqNorm, euclideanNormSq]
  have hcoord : ∀ q : ℝ × EuclideanPoint n, 𝔈 ((𝔈).symm
      (∫ η, B • planeWaveKernel (fun z => z ^ (-((n + j : ℕ) : ℤ))) (q, spherePoint η)
        ∂sphereMeasure n)) =
      B • ∫ η, 𝔈 (planeWaveHom η (((q.1 : ℂ) - (q.2 ⬝ᵥ spherePoint η : ℝ) * I) ^
        (-((n + j : ℕ) : ℤ)))) ∂sphereMeasure n := fun q => by
    rw [LinearEquiv.apply_symm_apply, integral_smul]
    simp only [planeWaveKernel_spherePoint]
  have hev : (fun p => (𝔈).symm
      (∫ η, B • planeWaveKernel (fun z => z ^ (-((n + j : ℕ) : ℤ))) (p, spherePoint η)
        ∂sphereMeasure n)) =ᶠ[𝓝 (t₀, 0)]
      fun p => (e * (sphereMeasure n).real univ) •
        (smoothCKTimeDerivative^[j] (ckCauchyKernel n)) p := by
    filter_upwards [hA.mem_nhds hA0] with q hq
    apply (𝔈).injective
    rw [hcoord, ← hexp, hloc q hq, map_smul, mul_smul]
  have h := eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hΩ hΩc hF₁ hF₂
    (by simpa [hΩdef] using mul_self_pos.2 ht₀) hev hp
  have h' := congrArg (𝔈) h
  rw [hcoord] at h'
  rw [h', map_smul, mul_smul]

/-- **The plane wave decomposition of `∂₀ʲ` of the Cauchy kernel off `x₀ = 0`** [DDG23, Remark 5.5,
p. 16], `n ≥ 1`: for `x₀ ≠ 0`, `∏_{i<j}(−n − i) ∫_{S^{n−1}} ψ_ω((x₀ − i⟨x, ω⟩)^{−n−j}) dσ(ω)
= sgn(x₀)^{n+1} σ(S^{n−1}) ∂₀ʲ (x̄/|x|^{n+1})`. -/
theorem integral_planeWave_iterate_ckCauchyKernel_of_ne_zero (hn : n ≠ 0) (j : ℕ)
    {p : ℝ × EuclideanPoint n} (hp : p.1 ≠ 0) :
    (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) •
      ∫ η, 𝔈 (planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) ^
        (-(n : ℤ) - j))) ∂sphereMeasure n =
      (SignType.sign p.1 : ℝ) ^ (n + 1) • (sphereMeasure n).real univ •
        𝔈 ((smoothCKTimeDerivative^[j] (ckCauchyKernel n)) p) :=
  integral_planeWave_iterate_ckCauchyKernel_of_mul_pos hn hp j (mul_self_pos.2 hp)

/-- **The plane wave decomposition of the Cauchy kernel off `x₀ = 0`** [DDG23, Remark 5.5, p. 16,
`k = 1`]; [Som88, Corollary 1, p. 111], `n ≥ 1`: for `x₀ ≠ 0`,
`∫_{S^{n−1}} ψ_ω((x₀ − i⟨x, ω⟩)^{−n}) dσ(ω) = sgn(x₀)^{n+1} σ(S^{n−1}) x̄/|x|^{n+1}`. -/
theorem integral_planeWave_ckCauchyKernel_of_ne_zero (hn : n ≠ 0) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ≠ 0) :
    ∫ η, 𝔈 (planeWaveHom η (((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) ^ (-(n : ℤ))))
        ∂sphereMeasure n = (SignType.sign p.1 : ℝ) ^ (n + 1) •
      (sphereMeasure n).real univ • 𝔈 (ckCauchyKernel n p) := by
  simpa using integral_planeWave_iterate_ckCauchyKernel_of_ne_zero hn 0 hp

/-- **The plane wave form of the Fueter–Sce map on connected domains** [DDG23, Theorem 5.3, p. 15],
`n = 2m + 1`: for `f` holomorphic on an open `D` with `f(z̄) = f(z)‾` and `Ω` open and connected,
inside `Ω_D = {x₀ + x : x₀ ± i|x| ∈ D}`, meeting the axis, with `x₀ − i⟨x, ω⟩ ∈ D` for `x ∈ Ω` and
every direction `ω`, on all of `Ω`
`γ_m ∫ ψ_ω(f⁽²ᵐ⁾(x₀ − i⟨x, ω⟩)) dσ(ω) = σ(S^{n−1}) Δᵐ [f(x₀ + x)]`. -/
theorem smul_integral_planeWave_iteratedDeriv_eqOn_smoothCKLaplacian_iterate (m : ℕ)
    {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {Ω : Set (ℝ × EuclideanPoint (2 * m + 1))} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩD : Ω ⊆ axialDomain (2 * m + 1) (holDomain D))
    (hΩW : ∀ p ∈ Ω, ∀ η : unitSphere (2 * m + 1),
      (p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I ∈ D)
    {t₀ : ℝ} (ht₀ : ((t₀, 0) : ℝ × EuclideanPoint (2 * m + 1)) ∈ Ω)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : p ∈ Ω) :
    fueterSceConst m • ∫ η, euclideanCliffordCoordinateEquiv (2 * m + 1)
      (planeWaveHom η (iteratedDeriv (2 * m) f ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I)))
        ∂sphereMeasure (2 * m + 1) =
      (sphereMeasure (2 * m + 1)).real univ • euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f))) p) := by
  set g := iteratedDeriv (2 * m) f
  set σ := (sphereMeasure (2 * m + 1)).real univ
  have hg : DifferentiableOn ℂ g D := by
    have := (hf.analyticOnNhd hD).iterated_deriv (2 * m)
    rw [← iteratedDeriv_eq_iterate] at this
    exact fun z hz => (this z hz).differentiableAt.differentiableWithinAt
  have ht₀D : (t₀ : ℂ) ∈ D := by
    have h := (hΩD ht₀).1
    simpa [euclideanSqNorm, euclideanNormSq, holW] using h
  have hF₁ : SmoothCKMonogenicOnNhd (fun p => (euclideanCliffordCoordinateEquiv (2 * m + 1)).symm
      (∫ η, fueterSceConst m • planeWaveKernel g (p, spherePoint η)
        ∂sphereMeasure (2 * m + 1))) Ω :=
    smoothCKMonogenicOnNhd_integral_param (hD.preimage contDiff_cauchyPlaneWaveArg.continuous)
      (contDiffOn_planeWaveKernel hD hg) continuous_spherePoint continuous_const hΩ
      (fun q hq η => hΩW q hq η)
      (fun η q hq => smoothCKDirac_planeWaveKernel hD hg η (hΩW q hq η))
  have hF₂ : SmoothCKMonogenicOnNhd (fun p => σ •
      (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f))) p) Ω :=
    ((smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphic m hD hf hint).mono
      hΩD).const_smul hΩ _
  obtain ⟨ε, hε, hloc⟩ :=
    smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate m hD hf hint ht₀D
  have hA : IsOpen (axialDomain (2 * m + 1) (Metric.ball ((t₀, 0) : ℝ × ℝ) ε)) :=
    isOpen_axialDomain Metric.isOpen_ball
  have hA0 :
      ((t₀, 0) : ℝ × EuclideanPoint (2 * m + 1)) ∈
        axialDomain (2 * m + 1) (Metric.ball ((t₀, 0) : ℝ × ℝ) ε) := by
    rw [mem_axialDomain]
    convert Metric.mem_ball_self hε using 2
    simp [euclideanSqNorm, euclideanNormSq]
  have hcoord : ∀ q : ℝ × EuclideanPoint (2 * m + 1), euclideanCliffordCoordinateEquiv (2 * m + 1)
      ((euclideanCliffordCoordinateEquiv (2 * m + 1)).symm
        (∫ η, fueterSceConst m • planeWaveKernel g (q, spherePoint η) ∂sphereMeasure (2 * m + 1))) =
      fueterSceConst m • ∫ η, euclideanCliffordCoordinateEquiv (2 * m + 1)
        (planeWaveHom η (g ((q.1 : ℂ) - (q.2 ⬝ᵥ spherePoint η : ℝ) * I)))
          ∂sphereMeasure (2 * m + 1) :=
    fun q => by
      rw [LinearEquiv.apply_symm_apply, integral_smul]
      simp only [planeWaveKernel_spherePoint]
  have hev : (fun p => (euclideanCliffordCoordinateEquiv (2 * m + 1)).symm
      (∫ η, fueterSceConst m • planeWaveKernel g (p, spherePoint η) ∂sphereMeasure (2 * m + 1)))
      =ᶠ[𝓝 (t₀, 0)]
        fun p => σ • (smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f))) p := by
    filter_upwards [hA.mem_nhds hA0] with q hq
    apply (euclideanCliffordCoordinateEquiv (2 * m + 1)).injective
    rw [hcoord, hloc q hq, map_smul]
  have h := eqOn_of_smoothCKMonogenicOnNhd_of_eventuallyEq (by omega) hΩ hΩc hF₁ hF₂ ht₀ hev hp
  have h' := congrArg (euclideanCliffordCoordinateEquiv (2 * m + 1)) h
  rw [hcoord] at h'
  rw [h', map_smul]

theorem mem_ball_ofReal_add_mul_I_iff {a b c R : ℝ} (hR : 0 < R) :
    (a : ℂ) + b * I ∈ Metric.ball (c : ℂ) R ↔ (a - c) ^ 2 + b ^ 2 < R ^ 2 := by
  have h : (a : ℂ) + b * I - c = ((a - c : ℝ) : ℂ) + b * I := by push_cast; ring
  rw [Metric.mem_ball, Complex.dist_eq, h, ← sq_lt_sq₀ (norm_nonneg _) hR.le, Complex.sq_norm,
    Complex.normSq_add_mul_I]

/-- **The plane wave form of the Fueter–Sce map on a ball** [DDG23, Theorem 5.3, p. 15],
`n = 2m + 1`: for `f` holomorphic on the disc `|z − c| < R`, `c` real, with `f(z̄) = f(z)‾`, on the
whole ball `(x₀ − c)² + |x|² < R²`,
`γ_m ∫ ψ_ω(f⁽²ᵐ⁾(x₀ − i⟨x, ω⟩)) dσ(ω) = σ(S^{n−1}) Δᵐ [f(x₀ + x)]`. -/
theorem smul_integral_planeWave_iteratedDeriv_eq_smoothCKLaplacian_iterate_of_ball (m : ℕ)
    {f : ℂ → ℂ} {c R : ℝ} (hR : 0 < R) (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) R))
    (hint : ∀ z ∈ Metric.ball (c : ℂ) R, f (starRingEnd ℂ z) = starRingEnd ℂ (f z))
    {p : ℝ × EuclideanPoint (2 * m + 1)} (hp : (p.1 - c) ^ 2 + euclideanSqNorm p.2 < R ^ 2) :
    fueterSceConst m • ∫ η, euclideanCliffordCoordinateEquiv (2 * m + 1)
      (planeWaveHom η (iteratedDeriv (2 * m) f ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I)))
        ∂sphereMeasure (2 * m + 1) =
      (sphereMeasure (2 * m + 1)).real univ • euclideanCliffordCoordinateEquiv (2 * m + 1)
        ((smoothCKLaplacian^[m] (smoothAxial (2 * m + 1) (holA f) (holB f))) p) := by
  have hS : ∀ x : EuclideanPoint (2 * m + 1), 0 ≤ euclideanSqNorm x := euclideanSqNorm_nonneg
  have hΩ : IsOpen {q : ℝ × EuclideanPoint (2 * m + 1) |
      (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2} :=
    isOpen_lt (by unfold euclideanSqNorm euclideanNormSq; fun_prop) continuous_const
  have hΩc : IsPreconnected {q : ℝ × EuclideanPoint (2 * m + 1) |
      (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2} := by
    have h0 : ((c, 0) : ℝ × EuclideanPoint (2 * m + 1)) ∈ {q : ℝ × EuclideanPoint (2 * m + 1) |
        (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2} := by
      show (c - c) ^ 2 + euclideanSqNorm (0 : EuclideanPoint (2 * m + 1)) < R ^ 2
      simp [euclideanSqNorm, euclideanNormSq]; positivity
    refine (StarConvex.isPathConnected (a := ((c, 0) : ℝ × EuclideanPoint (2 * m + 1))) ?_
      h0).isConnected.isPreconnected
    intro q hq a b ha hb hab
    have hq' : (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2 := hq
    show (a * c + b * q.1 - c) ^ 2 + euclideanSqNorm (a • (0 : EuclideanPoint (2 * m + 1)) +
      b • q.2) < R ^ 2
    have hsm : euclideanSqNorm (a • (0 : EuclideanPoint (2 * m + 1)) + b • q.2) =
        b ^ 2 * euclideanSqNorm q.2 := by
      simp only [smul_zero, zero_add, euclideanSqNorm, euclideanNormSq, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hsm, show a * c + b * q.1 - c = b * (q.1 - c) by
      rw [show a = 1 - b by linarith]; ring]
    have hb1 : b ≤ 1 := by linarith
    have hb2 : b ^ 2 ≤ 1 := by nlinarith
    have h0 := hS q.2
    nlinarith [sq_nonneg (q.1 - c)]
  have hhol : ∀ q : ℝ × EuclideanPoint (2 * m + 1),
      holW (euclideanSqNorm q.2) = (Real.sqrt (euclideanSqNorm q.2) : ℂ) * I := fun q => by
    unfold holW; rw [ite_eq_left (hS q.2)]
  have hΩD : {q : ℝ × EuclideanPoint (2 * m + 1) | (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2} ⊆
      axialDomain (2 * m + 1) (holDomain (Metric.ball (c : ℂ) R)) := fun q hq => by
    have hq' : (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2 := hq
    have hsq := Real.sq_sqrt (hS q.2)
    refine ⟨?_, ?_⟩
    · show (q.1 : ℂ) + holW (euclideanSqNorm q.2) ∈ Metric.ball (c : ℂ) R
      rw [hhol, mem_ball_ofReal_add_mul_I_iff hR, hsq]
      exact hq'
    · show (q.1 : ℂ) - holW (euclideanSqNorm q.2) ∈ Metric.ball (c : ℂ) R
      rw [hhol, show (q.1 : ℂ) - (Real.sqrt (euclideanSqNorm q.2) : ℂ) * I =
        (q.1 : ℂ) + ((-Real.sqrt (euclideanSqNorm q.2) : ℝ) : ℂ) * I by push_cast; ring,
        mem_ball_ofReal_add_mul_I_iff hR, neg_sq, hsq]
      exact hq'
  have hΩW : ∀ q ∈ {q : ℝ × EuclideanPoint (2 * m + 1) |
      (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2}, ∀ η : unitSphere (2 * m + 1),
      (q.1 : ℂ) - (q.2 ⬝ᵥ spherePoint η : ℝ) * I ∈ Metric.ball (c : ℂ) R := fun q hq η => by
    have hq' : (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2 := hq
    rw [show (q.1 : ℂ) - (q.2 ⬝ᵥ spherePoint η : ℝ) * I =
      (q.1 : ℂ) + ((-(q.2 ⬝ᵥ spherePoint η) : ℝ) : ℂ) * I by push_cast; ring,
      mem_ball_ofReal_add_mul_I_iff hR, neg_sq]
    have h1 := abs_dotProduct_spherePoint_le q.2 η
    have h2 : (q.2 ⬝ᵥ spherePoint η) ^ 2 ≤ euclideanSqNorm q.2 := by
      rw [← sq_abs, euclideanSqNorm, ← sq_euclideanNorm]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  exact smul_integral_planeWave_iteratedDeriv_eqOn_smoothCKLaplacian_iterate m
    Metric.isOpen_ball hf hint hΩ hΩc hΩD hΩW (t₀ := c)
    (by show (c - c) ^ 2 + euclideanSqNorm (0 : EuclideanPoint (2 * m + 1)) < R ^ 2
        simp [euclideanSqNorm, euclideanNormSq]; positivity) hp

/-- The Clifford product in coordinates, a continuous bilinear map. -/
def cliffordCoordMulCLM (n : ℕ) : EuclideanCliffordCoordinates n →L[ℝ]
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    (((LinearMap.mul ℝ (EuclideanCliffordAlgebra n)).compl₁₂
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap).compr₂
        (euclideanCliffordCoordinateEquiv n).toLinearMap))

theorem cliffordCoordMulCLM_apply (a b : EuclideanCliffordCoordinates n) :
    cliffordCoordMulCLM n a b = 𝔈 ((𝔈).symm a * (𝔈).symm b) := by
  simp [cliffordCoordMulCLM]

/-- **Plane-wave integrals of holomorphic functions on domains are monogenic** [DSS92, III.4.1,
(4.5), p. 338]: for `f` holomorphic on an open `D` and `h` continuous on the sphere,
`∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω)` is monogenic on every open `Ω` on which the plane-wave
points `⟨x, ω⟩ + i x₀` stay in `D`. -/
theorem smoothCKMonogenicOnNhd_planeWaveIntegral {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hΩD : ∀ p ∈ Ω, ∀ η : unitSphere n, planeWaveCoord η p ∈ D) :
    SmoothCKMonogenicOnNhd (planeWaveIntegral n f h) Ω := by
  set D' : Set ℂ := {z | I * z ∈ D}
  have hD' : IsOpen D' := hD.preimage (continuous_const.mul continuous_id)
  have hf' : DifferentiableOn ℂ (fun z => f (I * z)) D' := fun z hz =>
    ((hf.differentiableAt (hD.mem_nhds hz)).comp z
      (differentiableAt_id.const_mul I)).differentiableWithinAt
  have harg : ∀ (p : ℝ × EuclideanPoint n) (η : unitSphere n),
      I * cauchyPlaneWaveArg (p, spherePoint η) = planeWaveCoord η p := fun p η => by
    rw [planeWaveCoord_apply]
    simp only [cauchyPlaneWaveArg, dotProduct, spherePoint]
    ring_nf
    rw [I_sq]
    ring
  set K : (ℝ × EuclideanPoint n) × (EuclideanPoint n × EuclideanCliffordCoordinates n) →
      EuclideanCliffordCoordinates n :=
    fun q => cliffordCoordMulCLM n (planeWaveKernel (fun z => f (I * z)) (q.1, q.2.1)) q.2.2
    with hKdef
  have hW : IsOpen {q : (ℝ × EuclideanPoint n) ×
      (EuclideanPoint n × EuclideanCliffordCoordinates n) | cauchyPlaneWaveArg (q.1, q.2.1) ∈ D'} :=
    hD'.preimage (contDiff_cauchyPlaneWaveArg.continuous.comp (by fun_prop))
  have hK : ContDiffOn ℝ ∞ K {q | cauchyPlaneWaveArg (q.1, q.2.1) ∈ D'} := by
    have hpr : ContDiff ℝ ∞ (fun q : (ℝ × EuclideanPoint n) ×
        (EuclideanPoint n × EuclideanCliffordCoordinates n) => (q.1, q.2.1)) := by fun_prop
    have hk := (contDiffOn_planeWaveKernel hD' hf').comp hpr.contDiffOn
      (s := {q : (ℝ × EuclideanPoint n) × (EuclideanPoint n × EuclideanCliffordCoordinates n) |
        cauchyPlaneWaveArg (q.1, q.2.1) ∈ D'}) fun q hq => hq
    exact ((cliffordCoordMulCLM n).contDiff.comp_contDiffOn hk).clm_apply
      (contDiff_snd.snd.contDiffOn)
  have hpw : ∀ p ∈ Ω, ∀ η : unitSphere n, cauchyPlaneWaveArg (p, spherePoint η) ∈ D' :=
    fun p hp η => by
      show I * _ ∈ D
      rw [harg]
      exact hΩD p hp η
  have hj : Continuous fun η : unitSphere n => (spherePoint η, h η) :=
    continuous_spherePoint.prodMk h.continuous
  have hmain := smoothCKMonogenicOnNhd_integral_param (μ := sphereMeasure n) hW hK hj
    (c := fun _ => (1 : ℝ)) continuous_const hΩ (fun p hp η => hpw p hp η)
    (fun η p hp => by
      have hm := (smoothCKMonogenicAt_planeWaveKernel hD' hf' η (hpw p hp η)).mul_const
        ((𝔈).symm (h η))
      have hfun : (fun q => (𝔈).symm (K (q, spherePoint η, h η))) = fun q =>
          (𝔈).symm (planeWaveKernel (fun z => f (I * z)) (q, spherePoint η)) *
            (𝔈).symm (h η) := by
        funext q
        rw [hKdef]
        simp only [cliffordCoordMulCLM_apply, LinearEquiv.symm_apply_apply]
      rw [hfun]
      exact hm.2)
  have hfeq : planeWaveIntegral n f h = fun p => (𝔈).symm
      (∫ η, (1 : ℝ) • K (p, spherePoint η, h η) ∂sphereMeasure n) := by
    funext p
    simp only [planeWaveIntegral, sphereIntegral, sphereCoordinates, one_smul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [hKdef, cliffordCoordMulCLM_apply, planeWaveKernel_spherePoint,
      LinearEquiv.symm_apply_apply]
    congr 3
    exact congrArg f (harg p η).symm
  rw [hfeq]
  exact hmain

/-- **The generalized power plane-wave integrals are monogenic** [DSS92, III.4.3, (4.8), p. 341]:
for every complex `α` and `h` continuous, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) h(ω) dσ(ω)`, principal branch,
is monogenic on both half spaces `x₀ ≠ 0`; for real `α` and `h = Pₖ` these are the source's
`C_α^±(Pₖ)` on `ℝ^{m+1}_±` (for complex `α` the source's `i` is central, not `ψ_ω(i) = −ω`). -/
theorem smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    SmoothCKMonogenicOnNhd (planeWaveIntegral n (fun z => z ^ α) h)
      {p : ℝ × EuclideanPoint n | p.1 ≠ 0} := by
  refine smoothCKMonogenicOnNhd_planeWaveIntegral (D := slitPlane) isOpen_slitPlane
    (fun z hz => (differentiableAt_id.cpow_const hz).differentiableWithinAt) h
    (isOpen_ne_fun continuous_fst continuous_const) fun p hp η => ?_
  refine Or.inr ?_
  rw [planeWaveCoord_apply]
  simpa using hp

/-- The plane-wave kernel differentiated along `x₀`:
`∂₀ ψ_v(g(x₀ − i⟨x, v⟩)) = ψ_v(g'(x₀ − i⟨x, v⟩))`. -/
theorem hasDerivAt_planeWaveKernel_fst {g : ℂ → ℂ} {x v : EuclideanPoint n} {t₀ : ℝ}
    (hg : DifferentiableAt ℂ g (cauchyPlaneWaveArg ((t₀, x), v))) :
    HasDerivAt (fun t : ℝ => planeWaveKernel g ((t, x), v))
      (planeWaveKernel (deriv g) ((t₀, x), v)) t₀ := by
  set c : ℂ := ((x ⬝ᵥ v : ℝ) : ℂ) * I
  have harg : ∀ t : ℝ, cauchyPlaneWaveArg ((t, x), v) = (t : ℂ) - c := fun t => rfl
  have h1 : HasDerivAt (fun z : ℂ => g (z - c)) (deriv g ((t₀ : ℂ) - c)) (t₀ : ℂ) :=
    HasDerivAt.comp_sub_const (t₀ : ℂ) c (by rw [← harg]; exact hg.hasDerivAt)
  have h2 := h1.comp_ofReal
  have hre := reCLM.hasFDerivAt.comp_hasDerivAt t₀ h2
  have him := imCLM.hasFDerivAt.comp_hasDerivAt t₀ h2
  have h3 := (hre.smul_const (𝔈 1)).sub
    (him.smul_const (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) v)))
  simp only [planeWaveKernel, harg]
  exact h3

/-- **The time derivative of a plane-wave integral** [Som88, proof of Theorem 2, p. 108]: for `f`
holomorphic on an open `D`, on every open `Ω` on which the plane-wave points stay in `D`,
`∂₀ ∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω) = ∫ ψ_ω(i f'(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω)`. -/
theorem smoothCKTimeDerivative_planeWaveIntegral {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hΩD : ∀ p ∈ Ω, ∀ η : unitSphere n, planeWaveCoord η p ∈ D) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ Ω) :
    smoothCKTimeDerivative (planeWaveIntegral n f h) p =
      planeWaveIntegral n (fun z => I * deriv f z) h p := by
  set D' : Set ℂ := {z | I * z ∈ D}
  have hD' : IsOpen D' := hD.preimage (continuous_const.mul continuous_id)
  have hf' : DifferentiableOn ℂ (fun z => f (I * z)) D' := fun z hz =>
    ((hf.differentiableAt (hD.mem_nhds hz)).comp z
      (differentiableAt_id.const_mul I)).differentiableWithinAt
  have hdf : DifferentiableOn ℂ (deriv f) D :=
    ((hf.analyticOnNhd hD).deriv).differentiableOn
  have hdf' : DifferentiableOn ℂ (deriv fun z => f (I * z)) D' := by
    have heq : ∀ z ∈ D', deriv (fun z => f (I * z)) z = I * deriv f (I * z) := fun z hz => by
      have := ((hf.differentiableAt (hD.mem_nhds hz)).hasDerivAt).comp z
        ((hasDerivAt_id z).const_mul I)
      simpa [mul_comm, Function.comp_def] using this.deriv
    refine DifferentiableOn.congr (f := fun z => I * deriv f (I * z)) ?_ heq
    exact fun z hz => (((hdf.differentiableAt (hD.mem_nhds hz)).comp z
      (differentiableAt_id.const_mul I)).const_mul I).differentiableWithinAt
  have harg : ∀ (q : ℝ × EuclideanPoint n) (η : unitSphere n),
      I * cauchyPlaneWaveArg (q, spherePoint η) = planeWaveCoord η q := fun q η => by
    rw [planeWaveCoord_apply]
    simp only [cauchyPlaneWaveArg, dotProduct, spherePoint]
    ring_nf
    rw [I_sq]
    ring
  set TS := ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := EuclideanCliffordCoordinates n)
    with hTS
  set U : Set ℝ := {t | (t, p.2) ∈ Ω}
  have hU : IsOpen U := hΩ.preimage (continuous_id.prodMk continuous_const)
  have hpU : p.1 ∈ U := hp
  have hmem : ∀ t ∈ U, ∀ η : unitSphere n, cauchyPlaneWaveArg ((t, p.2), spherePoint η) ∈ D' :=
    fun t ht η => by
      show I * _ ∈ D
      rw [harg]
      exact hΩD _ ht η
  -- the integrand and its `t`-derivative
  set F : ℝ → unitSphere n → EuclideanCliffordCoordinates n := fun t η =>
    cliffordCoordMulCLM n (planeWaveKernel (fun z => f (I * z)) ((t, p.2), spherePoint η)) (h η)
  set F' : ℝ → unitSphere n → EuclideanCliffordCoordinates n := fun t η =>
    cliffordCoordMulCLM n (planeWaveKernel (deriv fun z => f (I * z)) ((t, p.2), spherePoint η))
      (h η)
  have hFc : ∀ t ∈ U, Continuous (F t) := fun t ht =>
    ((cliffordCoordMulCLM n).continuous.comp ((contDiffOn_planeWaveKernel hD' hf').continuousOn
      |>.comp_continuous (continuous_const.prodMk continuous_spherePoint) (hmem t ht))).clm_apply
      h.continuous
  have hF'c : ContinuousOn (fun q : ℝ × unitSphere n =>
      TS (F' q.1 q.2)) (U ×ˢ univ) := by
    refine TS.continuous.comp_continuousOn ?_
    exact ((cliffordCoordMulCLM n).continuous.comp_continuousOn
      ((contDiffOn_planeWaveKernel hD' hdf').continuousOn.comp
        ((continuous_fst.prodMk continuous_const).prodMk
          (continuous_spherePoint.comp continuous_snd)).continuousOn
        fun q hq => hmem q.1 hq.1 q.2)).clm_apply (h.continuous.comp continuous_snd).continuousOn
  have hd : ∀ t ∈ U, ∀ η, HasFDerivAt (fun t => F t η)
      (TS (F' t η)) t := fun t ht η => by
    have hk := hasDerivAt_planeWaveKernel_fst (n := n) (x := p.2) (v := spherePoint η)
      (hf'.differentiableAt (hD'.mem_nhds (hmem t ht η)))
    have hm := ((cliffordCoordMulCLM n).flip (h η)).hasFDerivAt.comp_hasDerivAt t hk
    have hm' : HasDerivAt (fun t => F t η) (F' t η) t := hm
    rw [hasDerivAt_iff_hasFDerivAt] at hm'
    convert hm' using 1
    ext
    simp [hTS]
  have hI := hasFDerivAt_integral_of_continuousOn (μ := sphereMeasure n) hU hFc hF'c hd hpU
  rw [ContinuousLinearEquiv.integral_comp_comm] at hI
  have hderiv : HasDerivAt (fun t => ∫ η, F t η ∂sphereMeasure n)
      (∫ η, F' p.1 η ∂sphereMeasure n) p.1 := by
    rw [hasDerivAt_iff_hasFDerivAt]
    convert hI using 1
    ext
    simp [hTS]
  -- the coordinates of the plane-wave integral along the line
  have hcoordF : ∀ t, 𝔈 (planeWaveIntegral n f h (t, p.2)) = ∫ η, F t η ∂sphereMeasure n :=
    fun t => by
      simp only [planeWaveIntegral, sphereIntegral, sphereCoordinates,
        LinearEquiv.apply_symm_apply, F]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      simp only [cliffordCoordMulCLM_apply, planeWaveKernel_spherePoint,
        LinearEquiv.symm_apply_apply]
      congr 3
      exact congrArg f (harg (t, p.2) η).symm
  have hcoordF' : 𝔈 (planeWaveIntegral n (fun z => I * deriv f z) h p) =
      ∫ η, F' p.1 η ∂sphereMeasure n := by
    simp only [planeWaveIntegral, sphereIntegral, sphereCoordinates,
      LinearEquiv.apply_symm_apply, F']
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [cliffordCoordMulCLM_apply, planeWaveKernel_spherePoint,
      LinearEquiv.symm_apply_apply]
    have hz : I * cauchyPlaneWaveArg (p, spherePoint η) ∈ D := by
      have := hmem p.1 hpU η
      exact this
    have hd := ((hf.differentiableAt (hD.mem_nhds hz)).hasDerivAt).comp
      (cauchyPlaneWaveArg (p, spherePoint η)) ((hasDerivAt_id _).const_mul I)
    have hdd : deriv (fun z => f (I * z)) ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I) =
        I * deriv f (planeWaveCoord η p) := by
      rw [← harg p η]
      exact hd.deriv.trans (by simp [mul_comm])
    rw [hdd]
  rw [smoothCKTimeDerivative]
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, hcoordF']
  funext s
  have hs := ((ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ).hasFDerivAt
    ).comp_hasDerivAt p.1 hderiv
  rw [show (fun t : ℝ => 𝔈 (planeWaveIntegral n f h (t, p.2)) s) =
    (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ) ∘
      fun t => ∫ η, F t η ∂sphereMeasure n by funext t; simp [hcoordF]]
  exact hs.deriv

/-- **The Dirac operator on a plane-wave integral** [Som88, proof of Theorem 2, p. 108]: for `f`
holomorphic on an open `D`, on every open `Ω` on which the plane-wave points stay in `D`,
`D ∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω) = ∫ ψ_ω(−i f'(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω)`; with
`ψ_ω(−i) = ω` this is the source's `D p^{α+1} = (α + 1) t p^α` integrated, `f(z) = z^{α+1}`. -/
theorem smoothCKSpatialDirac_planeWaveIntegral {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hΩD : ∀ p ∈ Ω, ∀ η : unitSphere n, planeWaveCoord η p ∈ D) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ Ω) :
    smoothCKSpatialDirac (planeWaveIntegral n f h) p =
      planeWaveIntegral n (fun z => -I * deriv f z) h p := by
  have hD0 := (smoothCKMonogenicOnNhd_planeWaveIntegral hD hf h hΩ hΩD p hp).2
  rw [smoothCKDirac] at hD0
  rw [eq_neg_of_add_eq_zero_right hD0,
    smoothCKTimeDerivative_planeWaveIntegral hD hf h hΩ hΩD hp]
  simp only [planeWaveIntegral, sphereIntegral, sphereCoordinates]
  rw [← map_neg, ← integral_neg]
  congr 2
  funext η
  simp [neg_mul, map_neg]

/-- **Sommen's recurrence for the generalized power plane-wave integrals** [Som88, Theorem 2,
p. 108]: for real `α`, on `x₀ ≠ 0`,
`D ∫ ψ_ω((⟨x, ω⟩ + i x₀)^{α+1}) h(ω) dσ(ω) = (α + 1) ∫ ψ_ω(−i (⟨x, ω⟩ + i x₀)^α) h(ω) dσ(ω)`;
with `ψ_ω(−i) = ω` and `h = Pₖ` the source's `D C_{α+1}^±(Pₖ) = (α + 1) S_α^±(Pₖ)`. -/
theorem smoothCKSpatialDirac_planeWaveIntegral_cpow (α : ℝ)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ≠ 0) :
    smoothCKSpatialDirac (planeWaveIntegral n (fun z => z ^ ((α : ℂ) + 1)) h) p =
      (α + 1) • planeWaveIntegral n (fun z => -I * z ^ (α : ℂ)) h p := by
  have hslit : ∀ q : ℝ × EuclideanPoint n, q.1 ≠ 0 → ∀ η : unitSphere n,
      planeWaveCoord η q ∈ slitPlane := fun q hq η => Or.inr (by
    rw [planeWaveCoord_apply]
    simpa using hq)
  rw [smoothCKSpatialDirac_planeWaveIntegral (f := fun z => z ^ ((α : ℂ) + 1)) (D := slitPlane)
    isOpen_slitPlane (fun z hz => (differentiableAt_id.cpow_const hz).differentiableWithinAt) h
    (isOpen_ne_fun continuous_fst continuous_const) (fun q hq η => hslit q hq η) hp]
  have hψ : ∀ (η : unitSphere n) (r : ℝ) (w : ℂ),
      planeWaveHom η ((r : ℂ) * w) = r • planeWaveHom η w := fun η r w => by
    rw [map_mul, planeWaveHom_apply η (r : ℂ), Complex.ofReal_re, Complex.ofReal_im, zero_smul,
      sub_zero, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simp only [planeWaveIntegral, sphereIntegral, sphereCoordinates]
  rw [← map_smul, ← integral_smul]
  congr 2
  funext η
  rw [Complex.deriv_cpow_const (hslit p hp η), add_sub_cancel_right,
    show -I * (((α : ℂ) + 1) * planeWaveCoord η p ^ (α : ℂ)) =
      (((α + 1 : ℝ)) : ℂ) * (-I * planeWaveCoord η p ^ (α : ℂ)) by push_cast; ring,
    hψ, smul_mul_assoc, map_smul]

/-- The weight `ω h(ω)` on the sphere. -/
def sphereMulWeight (h : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    C(unitSphere n, EuclideanCliffordCoordinates n) :=
  ⟨fun η => cliffordCoordMulCLM n (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n)
    (spherePoint η))) (h η), by
    have hι : Continuous fun v : EuclideanPoint n =>
        𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) v) :=
      (LinearMap.toContinuousLinearMap
        ((𝔈).toLinearMap ∘ₗ CliffordAlgebra.ι (euclideanQuadraticForm n))).continuous
    exact ((cliffordCoordMulCLM n).continuous.comp (hι.comp continuous_spherePoint)).clm_apply
      h.continuous⟩

/-- **Sommen's second recurrence** [Som88, Theorem 2, p. 108]: for real `α`, on `x₀ ≠ 0`,
`D ∫ ψ_ω((⟨x, ω⟩ + i x₀)^{α+1}) ω h(ω) dσ(ω) = −(α + 1) ∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) h(ω) dσ(ω)`;
for `h = Pₖ` the source's `D S_{α+1}^±(Pₖ) = −(α + 1) C_α^±(Pₖ)`. -/
theorem smoothCKSpatialDirac_planeWaveIntegral_cpow_sphereMulWeight (α : ℝ)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) {p : ℝ × EuclideanPoint n}
    (hp : p.1 ≠ 0) :
    smoothCKSpatialDirac (planeWaveIntegral n (fun z => z ^ ((α : ℂ) + 1)) (sphereMulWeight h)) p =
      -((α + 1) • planeWaveIntegral n (fun z => z ^ (α : ℂ)) h p) := by
  rw [smoothCKSpatialDirac_planeWaveIntegral_cpow α _ hp]
  simp only [planeWaveIntegral, sphereIntegral, sphereCoordinates]
  apply (𝔈).injective
  simp only [LinearEquiv.apply_symm_apply, map_neg, map_smul]
  rw [← integral_smul, ← integral_smul, ← integral_neg]
  congr 1
  funext η
  set e := CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (η : _))
  have he : e * e = -1 := ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv η)
  have hψI : planeWaveHom η (-I) = e := by
    rw [planeWaveHom_apply]
    simp [e]
  have hcomm : ∀ w : ℂ, planeWaveHom η w * e = e * planeWaveHom η w := fun w => by
    rw [planeWaveHom_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      Algebra.commutes]
  have hw : (𝔈).symm (sphereMulWeight h η) = e * (𝔈).symm (h η) := by
    simp [sphereMulWeight, cliffordCoordMulCLM_apply, spherePoint, e]
  have hm : planeWaveHom η (-I * planeWaveCoord η p ^ (α : ℂ)) =
      e * planeWaveHom η (planeWaveCoord η p ^ (α : ℂ)) := by
    rw [_root_.map_mul, hψI]
  rw [hw, hm, ← mul_assoc, mul_assoc e, hcomm, ← mul_assoc e e, he, neg_one_mul, neg_mul,
    map_neg, smul_neg]

/-- On the ball `(x₀ − c)² + |x|² < R²` the plane-wave points `x₀ − i⟨x, ω⟩` lie in the disc
`|z − c| < R`. -/
theorem planeWavePoint_mem_ball {c R : ℝ} (hR : 0 < R) {q : ℝ × EuclideanPoint n}
    (hq : (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2) (η : unitSphere n) :
    (q.1 : ℂ) - (q.2 ⬝ᵥ spherePoint η : ℝ) * I ∈ Metric.ball (c : ℂ) R := by
  rw [show (q.1 : ℂ) - (q.2 ⬝ᵥ spherePoint η : ℝ) * I =
    (q.1 : ℂ) + ((-(q.2 ⬝ᵥ spherePoint η) : ℝ) : ℂ) * I by push_cast; ring,
    mem_ball_ofReal_add_mul_I_iff hR, neg_sq]
  have h1 := abs_dotProduct_spherePoint_le q.2 η
  have h2 : (q.2 ⬝ᵥ spherePoint η) ^ 2 ≤ euclideanSqNorm q.2 := by
    rw [← sq_abs, euclideanSqNorm, ← sq_euclideanNorm]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  linarith

/-- **The generalized CK extension continues to the whole ball** [DDG23, Theorem 5.2, pp. 14–15],
`n ≥ 1`: for `f` holomorphic on the disc `|z − c| < R`, `c` real,
`∫_{S^{n−1}} ψ_ω(f(x₀ − i⟨x, ω⟩)) dσ(ω)` is monogenic on the whole ball `(x₀ − c)² + |x|² < R²`;
with real derivatives at `c` it is `σ(S^{n−1}) GCK[Re f|_ℝ]` on `|x₀ − c| + |x| < R`
(`integral_planeWave_holomorphic_eq_gckAnalytic`), so it continues `GCK` from there. -/
theorem smoothCKMonogenicOnNhd_integral_planeWave_of_ball {f : ℂ → ℂ} {c R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) R)) :
    SmoothCKMonogenicOnNhd (fun p => (𝔈).symm (∫ η, 𝔈 (planeWaveHom η
        (f ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I))) ∂sphereMeasure n))
      {q : ℝ × EuclideanPoint n | (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2} := by
  have hΩ : IsOpen {q : ℝ × EuclideanPoint n | (q.1 - c) ^ 2 + euclideanSqNorm q.2 < R ^ 2} :=
    isOpen_lt (by unfold euclideanSqNorm euclideanNormSq; fun_prop) continuous_const
  have h := smoothCKMonogenicOnNhd_integral_param (μ := sphereMeasure n)
    (Metric.isOpen_ball.preimage contDiff_cauchyPlaneWaveArg.continuous)
    (contDiffOn_planeWaveKernel Metric.isOpen_ball hf) continuous_spherePoint
    (c := fun _ => (1 : ℝ)) continuous_const hΩ (fun q hq η => planeWavePoint_mem_ball hR hq η)
    (fun η q hq => smoothCKDirac_planeWaveKernel Metric.isOpen_ball hf η
      (planeWavePoint_mem_ball hR hq η))
  simpa only [one_smul, planeWaveKernel_spherePoint] using h

/-- **Sommen's constant** [Som88, Corollary 1, p. 111]:
`(m − 1)!/(2(2π)^m) = 1/(σ(S^{m−1}) ω_{m+1})`, `ω_{m+1} = σ(S^m)`, for `m ≥ 1` — by
`σ(S^{n−1}) = 2π^{n/2}/Γ(n/2)` and Legendre's duplication formula
`Γ(m/2) Γ((m+1)/2) = 2^{1−m} √π Γ(m)`. -/
theorem factorial_div_two_pi_pow_eq_inv_sphereMeasure (m : ℕ) (hm : 1 ≤ m) :
    ((m - 1).factorial : ℝ) / (2 * (2 * Real.pi) ^ m) =
      1 / ((sphereMeasure m).real univ * (sphereMeasure (m + 1)).real univ) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  rw [sphereMeasure_real_univ_eq_two_mul, sphereMeasure_real_univ_eq_two_mul]
  have hd := Real.Gamma_mul_Gamma_add_half (((j + 1 : ℕ) : ℝ) / 2)
  rw [show ((j + 1 : ℕ) : ℝ) / 2 + 1 / 2 = ((j + 1 + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
    show 2 * (((j + 1 : ℕ) : ℝ) / 2) = (j : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, show (1 : ℝ) - ((j : ℝ) + 1) = -(j : ℝ) by ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast] at hd
  have g1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((j + 1 : ℕ) : ℝ) / 2 by positivity)
  have g2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((j + 1 + 1 : ℕ) : ℝ) / 2 by positivity)
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  simp only [Nat.add_sub_cancel]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have hπ : Real.sqrt Real.pi ^ (j + 1) * Real.sqrt Real.pi ^ (j + 1 + 1) =
      Real.pi ^ (j + 1) * Real.sqrt Real.pi := by
    rw [← pow_add, show j + 1 + (j + 1 + 1) = 2 * (j + 1) + 1 by ring, pow_succ, pow_mul, hsq]
  field_simp
  rw [hd, mul_assoc ((j.factorial : ℝ) * 2), hπ, mul_pow, pow_succ (2 : ℝ) j]
  field_simp

end CliffordAnalysis
