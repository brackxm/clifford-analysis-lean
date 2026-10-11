/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.InnerFlux
import CliffordAnalysis.Harmonic.Morera

/-!
# The Taylor coefficients as fluxes against the derivatives of the Cauchy kernel

[BDS82, 12.1.2 (ii)–(iii), pp. 85–86], in the model `ℝ^{n+1}` with `Cl_{0,n+1}`, `n ≥ 1`.

* `hasFDerivAt_ballFluxMul_kernel_sub`, `fderiv_ballFluxMul_kernel_sub` — differentiation under
  the flux `x ↦ ∫_{|y−c|=R} K(y − x) dσ_y f(y)` for any kernel `K` smooth off the origin, `x`
  inside the ball: the derivative in the direction `v` is `−∫ (∂ᵥ K)(y − x) dσ_y f(y)`.
* `iteratedFDeriv_cliffordCoordinates_eq_ballFluxMul` — **Cauchy's formula for the derivatives of
  every order** [BDS82, 12.1.2 (ii), (12.1), p. 85]: for `f` monogenic in the open ball
  `|x − c| < R` and continuous up to the sphere, and `x₀` inside,
  `D^k f(x₀)(v₁, …, vₖ) = (−1)^{k+1} σ⁻¹ ∫_{|y−c|=R} D^k K(y − x₀)(v₁, …, vₖ) dσ_y f(y)`,
  `K(z) = z/|z|^{n+1}` the Cauchy kernel and `σ` the area of `Sⁿ`; that is, with
  `E = −σ⁻¹ K` (`fundamentalSolution`), `D^k f(x₀)(v) = ∫ (−1)ᵏ D^k E(y − x₀)(v) dσ_y f(y)`.
  The case `k = 1` is `fderiv_cliffordCoordinates_eq_ballFluxMul` (`Harmonic/CauchyBall.lean`).
* `iteratedFDeriv_zero_eq_ballFluxMul_cauchyKernelPartial` — the same at the centre `0` in the
  coordinate directions, through the derivatives `∂_{l₁} ⋯ ∂_{lₖ} K = cauchyKernelPartial`:
  `∂_{l₁} ⋯ ∂_{lₖ} f(0) = (−1)^{k+1} σ⁻¹ ∫_{|y|=R} ∂_{l₁} ⋯ ∂_{lₖ} K dσ f`, the source's
  `λ_{l₁…lₖ} = ∂_{x_{l₁}} ⋯ ∂_{x_{lₖ}} f(0) = ∫_{∂B(0,R')} W_{l₁…lₖ} dσ f` (12.1).
* `ballFluxMul_cauchyKernelPartial_eq_iteratedFDeriv`, `ballFluxMul_cauchyKernelPartial_eq_ite` —
  **the orthogonality relations (12.2)** [BDS82, 12.1.2 (iii), p. 86], in the form available in
  this model: for `V` entire monogenic and homogeneous of degree `t`,
  `∫_{|y|=R} ∂_{l₁} ⋯ ∂_{lₖ} K dσ V` is `(−1)^{k+1} σ ∂_{l₁} ⋯ ∂_{lₖ} V(0)` when `t = k`
  and `0` when `t ≠ k` (`ballFluxMul_cauchyKernelPartial_eq_zero_of_ne`, `Hardy/InnerFlux.lean`),
  on every sphere.
* `iteratedFDeriv_zero_eq_ballFluxMul_cauchyKernelPartial_right`,
  `ballFluxMul_cauchyKernelPartial_right_eq_ite` — the same for right monogenic functions, the
  kernel on the right: **the orthogonality relations (12.3)**, by reversion, the derivatives of `K`
  being reversion invariant (`smoothReverse_cauchyKernelPartial`).

The functions `(−1)^{k+1} σ⁻¹ ∂_{l₁} ⋯ ∂_{lₖ} K = (−1)ᵏ ∂_{l₁} ⋯ ∂_{lₖ} E` play the role of the
source's `W_{l₁…lₖ} = (−1)ᵏ ω_{m+1}⁻¹ ∂_{x_{l₁}} ⋯ ∂_{x_{lₖ}} x̄/|x|^{m+1}` [BDS82, p. 80].

## Deviations

The source works in `ℝ^{m+1}` with the Fueter-type polynomials `V_{l₁…lₖ}` and the functions
`W_{l₁…lₖ}`, and states (12.2) as `∫ W_{l₁…lₖ} dσ V_{s₁…sₜ} = e₀ δ`. The polynomials `V_{l₁…lₖ}` are
not built in this model, so (12.2) is stated for an arbitrary homogeneous `V`: the source's `δ` is
what this gives for a family whose `k`-th derivatives at `0` are dual to the coordinate directions.
The source's indices run over the spatial coordinates `1, …, m` of `x₀ + x`; here they run over all
`n + 1` coordinates. The coefficient formula (12.5) through the zonal kernels `K_{k,m+1,x}` and the
Cauchy estimate (12.6) of [BDS82, 12.1.4 (ii), p. 87] are `Hardy/OuterTermFlux.lean`, with the whole
`k`-th term of (11.8) for `K_{k,m+1,x}`; the outer terms `Q_k f` of the library's Laurent series
(`Hardy/LaurentAnnulus.lean`) are `x B_k(x)/|x|^{n+1+2k}` with `B_k` homogeneous monogenic, and the
source's (12.6) in its `L²` form is `laurent_coeff_norm_le`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## Differentiation under the flux -/

/-- **Differentiation under the flux** for a kernel `K` smooth off the origin: for `x₀` inside the
ball and `f` continuous on the sphere, `x ↦ ∫_{|y−c|=R} K(y − x) dσ_y f(y)` is differentiable at
`x₀`, the kernel differentiated under the integral. The kernel `K` is the Cauchy kernel in
`hasFDerivAt_ballFluxMul_cauchyKernel_sub`. -/
theorem hasFDerivAt_ballFluxMul_kernel_sub {c x₀ : EuclideanPoint (n + 1)} {R : ℝ}
    (hx₀ : x₀ ∈ euclideanBall c R)
    {K f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hK : ContDiffOn ℝ ∞ (cliffordCoordinates K) {0}ᶜ)
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R}) :
    HasFDerivAt (fun x => ballFluxMul c R (fun y => K (y - x)) f)
      (∫ u, R ^ n • (sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u))).comp
          ((fderiv ℝ (cliffordCoordinates K) (c + R • 𝔢 u - x₀)).comp
            (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))) ∂sphereMeasure (n + 1)) x₀ := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates K := ⟨_, rfl⟩
  rw [← hGdef]
  have hR : 0 ≤ R := (euclideanNorm_nonneg _).trans (le_of_lt hx₀)
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := hGdef ▸ hK
  have hG' : ContinuousOn (fderiv ℝ G) {0}ᶜ :=
    hG.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  obtain ⟨d, hd⟩ : ∃ d, d = euclideanNorm (x₀ - c) := ⟨_, rfl⟩
  have hdR : d < R := hd ▸ hx₀
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (R - d) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hne : ∀ x ∈ euclideanClosedBall x₀ ε, ∀ u : unitSphere (n + 1), c + R • 𝔢 u - x ≠ 0 :=
    fun x hx u h => by
      have h1 := euclideanNorm_sphere_point (c := c) hR u
      rw [sub_eq_zero.1 h] at h1
      have hxx : euclideanNorm (x - x₀) ≤ ε := hx
      have htri := euclideanNorm_add_le' (x - x₀) (x₀ - c)
      rw [show x - x₀ + (x₀ - c) = x - c by abel, h1] at htri
      rw [hεdef] at hxx
      rw [← hd] at htri
      linarith
  have hKc : IsCompact (euclideanClosedBall x₀ ε) := isCompact_euclideanClosedBall x₀ ε
  have hBn : euclideanBall x₀ ε ∈ 𝓝 x₀ := (isOpen_euclideanBall x₀ ε).mem_nhds (by
    show euclideanNorm (x₀ - x₀) < ε
    rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
      simp [euclideanNorm, euclideanNormSq]]; exact hε)
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hfy : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (c + R • 𝔢 u) :=
    hf.comp_continuous hp fun u => euclideanNorm_sphere_point hR u
  have hSc : Continuous fun u : unitSphere (n + 1) =>
      sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u)) :=
    ((𝕄).flip.continuous.comp hfy).clm_comp ((𝕄).flip.continuous.comp hv)
  obtain ⟨F', hF'def⟩ : ∃ F' : EuclideanPoint (n + 1) → unitSphere (n + 1) →
      EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1),
      F' = fun x (u : unitSphere (n + 1)) =>
    R ^ n • (sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
      (cliffordCoordinates f (c + R • 𝔢 u))).comp
      ((fderiv ℝ G (c + R • 𝔢 u - x)).comp (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))) :=
    ⟨_, rfl⟩
  have hF'c : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) => F' q.1 q.2)
      (euclideanClosedBall x₀ ε ×ˢ univ) := by
    have h2 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        fderiv ℝ G (c + R • 𝔢 q.2 - q.1)) (euclideanClosedBall x₀ ε ×ˢ univ) :=
      hG'.comp ((hp.comp continuous_snd).sub continuous_fst).continuousOn
        fun q hq => hne q.1 hq.1 q.2
    have h3 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        (fderiv ℝ G (c + R • 𝔢 q.2 - q.1)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))))
        (euclideanClosedBall x₀ ε ×ˢ univ) := h2.clm_comp continuousOn_const
    have h4 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 q.2))
          (cliffordCoordinates f (c + R • 𝔢 q.2)))
        (euclideanClosedBall x₀ ε ×ˢ univ) := (hSc.comp continuous_snd).continuousOn
    rw [hF'def]
    beta_reduce
    exact (continuousOn_const (c := R ^ n)).smul (h4.clm_comp h3)
  obtain ⟨B, hB⟩ := (hKc.prod isCompact_univ).exists_bound_of_continuousOn hF'c
  have hrep : ∀ x (u : unitSphere (n + 1)), R ^ n • cliffordCoordinates
      (fun y => K (y - x) * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) *
        f y) (c + R • 𝔢 u) =
      R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u)) (G (c + R • 𝔢 u - x)) := fun x u => by
    simp [sphereMulCoord_apply, hGdef, cliffordCoordinates_apply, cliffordMulCoord_apply,
      cliffordVectorCoord_apply]
  have hfun : (fun x => ballFluxMul c R (fun y => K (y - x)) f) = fun x =>
      ∫ u, R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u)) (G (c + R • 𝔢 u - x)) ∂sphereMeasure (n + 1) := by
    funext x
    unfold ballFluxMul
    exact integral_congr_ae (Eventually.of_forall fun u => hrep x u)
  have hFc : ∀ x ∈ euclideanClosedBall x₀ ε, Continuous fun u : unitSphere (n + 1) =>
      R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u)) (G (c + R • 𝔢 u - x)) := by
    intro x hx
    have h1 : Continuous fun u : unitSphere (n + 1) => G (c + R • 𝔢 u - x) :=
      hG.continuousOn.comp_continuous (hp.sub continuous_const) fun u => hne x hx u
    exact (hSc.clm_apply h1).const_smul (R ^ n)
  have hx₀K : x₀ ∈ euclideanClosedBall x₀ ε :=
    euclideanBall_subset_euclideanClosedBall x₀ ε (mem_of_mem_nhds hBn)
  rw [hfun]
  suffices h : HasFDerivAt _ (∫ u, F' x₀ u ∂sphereMeasure (n + 1)) x₀ by
    rw [hF'def] at h; exact h
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => B)
    (F := fun x (u : unitSphere (n + 1)) => R ^ n • sphereMulCoord
      (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u))
        (G (c + R • 𝔢 u - x)))
    (F' := F') hBn ?_ (integrable_sphereMeasure_of_continuous (hFc x₀ hx₀K)) ?_ ?_
    (integrable_const B) ?_
  · filter_upwards [hBn] with x hx
    exact (hFc x (euclideanBall_subset_euclideanClosedBall x₀ ε hx)).aestronglyMeasurable
  · have h : Continuous fun u : unitSphere (n + 1) => F' x₀ u :=
      hF'c.comp_continuous (f := fun u : unitSphere (n + 1) => (x₀, u))
        (continuous_const.prodMk continuous_id) fun u => ⟨hx₀K, trivial⟩
    exact h.aestronglyMeasurable
  · exact Eventually.of_forall fun u x hx =>
      hB (x, u) ⟨euclideanBall_subset_euclideanClosedBall x₀ ε hx, trivial⟩
  · refine Eventually.of_forall fun u x hx => ?_
    have hz := hne x (euclideanBall_subset_euclideanClosedBall x₀ ε hx) u
    have hd : HasFDerivAt G (fderiv ℝ G (c + R • 𝔢 u - x)) (c + R • 𝔢 u - x) :=
      ((hG.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
    have hsub : HasFDerivAt (fun x' : EuclideanPoint (n + 1) => c + R • 𝔢 u - x')
        (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))) x := (hasFDerivAt_id x).const_sub _
    have hGc := hd.comp x hsub
    obtain ⟨L, hL⟩ : ∃ L : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
        EuclideanCliffordCoordinates (n + 1),
        L = R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
          (cliffordCoordinates f (c + R • 𝔢 u)) :=
      ⟨_, rfl⟩
    have hcomp := L.hasFDerivAt.comp x hGc
    subst hL
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)).congr_fderiv ?_
    · simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply]
    · rw [hF'def]
      ext w
      simp [ContinuousLinearMap.comp_apply]

/-- **The derivative of the flux in a direction**: for `K` smooth off the origin, `x₀` inside the
ball and `f` continuous on the sphere, the derivative of `x ↦ ∫_{|y−c|=R} K(y − x) dσ_y f(y)` at
`x₀` in the direction `v` is `−∫_{|y−c|=R} (∂ᵥ K)(y − x₀) dσ_y f(y)`. -/
theorem fderiv_ballFluxMul_kernel_sub {c x₀ : EuclideanPoint (n + 1)} {R : ℝ}
    (hx₀ : x₀ ∈ euclideanBall c R)
    {K f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hK : ContDiffOn ℝ ∞ (cliffordCoordinates K) {0}ᶜ)
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R})
    (v : EuclideanPoint (n + 1)) :
    fderiv ℝ (fun x => ballFluxMul c R (fun y => K (y - x)) f) x₀ v =
      -ballFluxMul c R (fun y => (𝔈).symm (fderiv ℝ (cliffordCoordinates K) (y - x₀) v)) f := by
  rw [(hasFDerivAt_ballFluxMul_kernel_sub hx₀ hK hf).fderiv]
  have hR : 0 ≤ R := (euclideanNorm_nonneg _).trans (le_of_lt hx₀)
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates K := ⟨_, rfl⟩
  rw [← hGdef]
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := hGdef ▸ hK
  have hG' : ContinuousOn (fderiv ℝ G) {0}ᶜ :=
    hG.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hne : ∀ u : unitSphere (n + 1), c + R • 𝔢 u - x₀ ≠ 0 := fun u h => by
    have h1 := euclideanNorm_sphere_point (c := c) hR u
    rw [sub_eq_zero.1 h] at h1
    exact (ne_of_lt hx₀) h1
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hfy : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (c + R • 𝔢 u) :=
    hf.comp_continuous hp fun u => euclideanNorm_sphere_point hR u
  have hSc : Continuous fun u : unitSphere (n + 1) =>
      sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u)) :=
    ((𝕄).flip.continuous.comp hfy).clm_comp ((𝕄).flip.continuous.comp hv)
  have h2 : Continuous fun u : unitSphere (n + 1) => fderiv ℝ G (c + R • 𝔢 u - x₀) :=
    hG'.comp_continuous (hp.sub continuous_const) hne
  have hint : Integrable (fun u : unitSphere (n + 1) => R ^ n •
      (sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u))).comp
        ((fderiv ℝ G (c + R • 𝔢 u - x₀)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))))
      (sphereMeasure (n + 1)) :=
    integrable_sphereMeasure_of_continuous
      ((continuous_const (y := R ^ n)).smul (hSc.clm_comp (h2.clm_comp continuous_const)))
  rw [ContinuousLinearMap.integral_apply hint, ballFluxMul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, sphereMulCoord_apply, cliffordCoordinates_apply,
    smul_neg]
  rw [← cliffordMulCoord_apply, ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply,
    cliffordVectorCoord_apply]

/-! ## Cauchy's formula for the derivatives -/

/-- The derivatives of the Cauchy kernel, applied to fixed directions, are smooth off the origin. -/
theorem contDiffOn_iteratedFDeriv_cauchyKernel_apply (k : ℕ) (w : Fin k → EuclideanPoint (n + 1)) :
    ContDiffOn ℝ ∞
      (fun z => iteratedFDeriv ℝ k (cliffordCoordinates (cauchyKernel (n + 1))) z w) {0}ᶜ := by
  have hG : ContDiffOn ℝ ∞ (cliffordCoordinates (cauchyKernel (n + 1))) {0}ᶜ := fun z hz =>
    (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  intro z hz
  have hza : ContDiffAt ℝ ∞
      (iteratedFDeriv ℝ k (cliffordCoordinates (cauchyKernel (n + 1)))) z :=
    (hG.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).iteratedFDeriv_right (by simp)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
    (EuclideanCliffordCoordinates (n + 1)) w).contDiff.comp_contDiffAt z hza).contDiffWithinAt

/-- **Cauchy's formula for the derivatives of every order** [BDS82, 12.1.2 (ii), (12.1), p. 85],
`n ≥ 1`: for `f` monogenic of class `C¹` in the open ball `|x − c| < R` and continuous up to the
sphere, and `x₀` inside,
`D^k f(x₀)(w₁, …, wₖ) = (−1)^{k+1} σ⁻¹ ∫_{|y−c|=R} D^k K(y − x₀)(w₁, …, wₖ) dσ_y f(y)`,
`K(z) = z/|z|^{n+1}`, in coordinates. By induction on `k`, differentiating under the flux
(`fderiv_ballFluxMul_kernel_sub`); `k = 0` is Cauchy's integral formula
(`ballFluxMul_fundamentalSolution_sub_of_continuousOn`). -/
theorem iteratedFDeriv_cliffordCoordinates_eq_ballFluxMul (hn : 1 ≤ n)
    {c : EuclideanPoint (n + 1)} {R : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (euclideanBall c R))
    (hD : EqOn (smoothDirac f) 0 (euclideanBall c R))
    (hc : ContinuousOn (cliffordCoordinates f) (euclideanClosedBall c R)) (k : ℕ)
    {x₀ : EuclideanPoint (n + 1)} (hx₀ : x₀ ∈ euclideanBall c R)
    (w : Fin k → EuclideanPoint (n + 1)) :
    iteratedFDeriv ℝ k (cliffordCoordinates f) x₀ w =
      ((-1) ^ (k + 1) * ((sphereMeasure (n + 1)).real univ)⁻¹) •
        ballFluxMul c R (fun y => (𝔈).symm
          (iteratedFDeriv ℝ k (cliffordCoordinates (cauchyKernel (n + 1))) (y - x₀) w)) f := by
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  rw [← hσdef]
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates (cauchyKernel (n + 1)) := ⟨_, rfl⟩
  rw [← hGdef]
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := fun z hz => by
    rw [hGdef]; exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  have hB := isOpen_euclideanBall c R
  have hfs : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R} :=
    hc.mono fun y hy => le_of_eq hy
  have hsm : ContDiffOn ℝ ∞ (cliffordCoordinates f) (euclideanBall c R) :=
    cliffordSmoothOn_iff.1 ((smoothMonogenicOnNhd_iff_of_isOpen hB).1
      (smoothMonogenicOnNhd_of_cliffordContDiffOn_one (by omega) hB hf hD)).1
  induction k generalizing x₀ with
  | zero =>
    rw [iteratedFDeriv_zero_apply,
      ← ballFluxMul_fundamentalSolution_sub_of_continuousOn hx₀ hf hD hc, ← ballFluxMul_smul_left]
    refine ballFluxMul_congr fun u => ⟨?_, rfl⟩
    simp [fundamentalSolution, hσdef, hGdef, cliffordCoordinates_apply]
  | succ k ih =>
    have hR : 0 ≤ R := (euclideanNorm_nonneg _).trans (le_of_lt hx₀)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (cliffordCoordinates f)) x₀ :=
      (hsm.contDiffAt (hB.mem_nhds hx₀)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast ENat.natCast_lt_top k)
    obtain ⟨K, hKdef⟩ : ∃ K : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        K = fun z => (𝔈).symm (iteratedFDeriv ℝ k G z (Fin.tail w)) := ⟨_, rfl⟩
    have hKc : cliffordCoordinates K = fun z => iteratedFDeriv ℝ k G z (Fin.tail w) := by
      funext z; simp [hKdef, cliffordCoordinates_apply]
    have hK : ContDiffOn ℝ ∞ (cliffordCoordinates K) {0}ᶜ := by
      rw [hKc, hGdef]; exact contDiffOn_iteratedFDeriv_cauchyKernel_apply k _
    have hev : (fun x => iteratedFDeriv ℝ k (cliffordCoordinates f) x (Fin.tail w)) =ᶠ[𝓝 x₀]
        fun x => ((-1) ^ (k + 1) * σ⁻¹) • ballFluxMul c R (fun y => K (y - x)) f := by
      filter_upwards [hB.mem_nhds hx₀] with x hx
      rw [ih hx (Fin.tail w), hKdef]
    have hdF := (hasFDerivAt_ballFluxMul_kernel_sub hx₀ hK hfs).differentiableAt
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply hdiff,
      hev.fderiv_eq, fderiv_fun_const_smul hdF, FunLike.coe_smul, Pi.smul_apply,
      fderiv_ballFluxMul_kernel_sub hx₀ hK hfs, smul_neg, ← neg_smul]
    congr 1
    · ring
    · refine ballFluxMul_congr fun u => ⟨?_, rfl⟩
      have hne : c + R • 𝔢 u - x₀ ≠ 0 := fun h => by
        have h1 := euclideanNorm_sphere_point (c := c) hR u
        rw [sub_eq_zero.1 h] at h1
        exact (ne_of_lt hx₀) h1
      have hGd : DifferentiableAt ℝ (iteratedFDeriv ℝ k G) (c + R • 𝔢 u - x₀) :=
        (hG.contDiffAt (isOpen_compl_singleton.mem_nhds hne)).differentiableAt_iteratedFDeriv
          (by exact_mod_cast ENat.natCast_lt_top k)
      rw [hKc, fderiv_continuousMultilinear_apply_const_apply hGd,
        ← iteratedFDeriv_succ_apply_left]

/-! ## The coefficients at the centre and the orthogonality relations -/

/-- The origin lies in every ball of positive radius about the origin. -/
theorem zero_mem_euclideanBall {R : ℝ} (hR : 0 < R) :
    (0 : EuclideanPoint (n + 1)) ∈ euclideanBall 0 R := by
  show euclideanNorm ((0 : EuclideanPoint (n + 1)) - 0) < R
  simpa [euclideanNorm, euclideanNormSq] using hR

/-- **The Taylor coefficients as fluxes** [BDS82, 12.1.2 (ii), (12.1), p. 85], `n ≥ 1`: for `f`
monogenic of class `C¹` in the ball `|x| < R` and continuous up to the sphere,
`∂_{l₁} ⋯ ∂_{lₖ} f(0) = (−1)^{k+1} σ⁻¹ ∫_{|y|=R} ∂_{l₁} ⋯ ∂_{lₖ} K dσ f`, `K(z) = z/|z|^{n+1}`,
in coordinates; the source's `λ_{l₁…lₖ} = ∂_{x_{l₁}} ⋯ ∂_{x_{lₖ}} f(0) = ∫ W_{l₁…lₖ} dσ f`. -/
theorem iteratedFDeriv_zero_eq_ballFluxMul_cauchyKernelPartial (hn : 1 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (euclideanBall 0 R))
    (hD : EqOn (smoothDirac f) 0 (euclideanBall 0 R))
    (hc : ContinuousOn (cliffordCoordinates f) (euclideanClosedBall 0 R)) {k : ℕ}
    (i : Fin k → Fin (n + 1)) :
    iteratedFDeriv ℝ k (cliffordCoordinates f) 0
        (fun j => (Pi.single (i j) 1 : EuclideanPoint (n + 1))) =
      ((-1) ^ (k + 1) * ((sphereMeasure (n + 1)).real univ)⁻¹) •
        ballFluxMul 0 R (cauchyKernelPartial k i 0 1) f := by
  rw [iteratedFDeriv_cliffordCoordinates_eq_ballFluxMul hn hf hD hc k (zero_mem_euclideanBall hR)]
  congr 1
  refine ballFluxMul_congr fun u => ⟨?_, rfl⟩
  have hy : (0 : EuclideanPoint (n + 1)) + R • 𝔢 u ≠ 0 := by
    rw [zero_add]
    exact smul_ne_zero hR.ne' (euclideanSpaceEquiv_unitSphere_ne_zero u)
  rw [cauchyKernelPartial_eq_smoothPartialIter i 1 hy, mul_one, sub_zero]
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, ← cliffordCoordinates_apply,
    cliffordCoordinates_smoothPartialIter cliffordSmoothOn_cauchyKernel_compl
      isOpen_compl_singleton i hy]

/-- **The flux of `∂_{l₁} ⋯ ∂_{lₖ} K` against an entire monogenic** [BDS82, 12.1.2 (iii), p. 86],
`n ≥ 1`: `∫_{|y|=R} ∂_{l₁} ⋯ ∂_{lₖ} K dσ V = (−1)^{k+1} σ ∂_{l₁} ⋯ ∂_{lₖ} V(0)` on every sphere. -/
theorem ballFluxMul_cauchyKernelPartial_eq_iteratedFDeriv (hn : 1 ≤ n)
    {V : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hVc : CliffordContDiffOn 1 V univ) (hVD : ∀ x, smoothDirac V x = 0) {k : ℕ}
    (i : Fin k → Fin (n + 1)) {R : ℝ} (hR : 0 < R) :
    ballFluxMul 0 R (cauchyKernelPartial k i 0 1) V =
      ((-1) ^ (k + 1) * (sphereMeasure (n + 1)).real univ) •
        iteratedFDeriv ℝ k (cliffordCoordinates V) 0
          (fun j => (Pi.single (i j) 1 : EuclideanPoint (n + 1))) := by
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 :=
    (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  rw [iteratedFDeriv_zero_eq_ballFluxMul_cauchyKernelPartial hn hR (hVc.mono (subset_univ _))
    (fun x _ => hVD x) (hVc.continuousOn.mono (subset_univ _)) i, smul_smul]
  have h1 : ((-1 : ℝ) ^ (k + 1) * (sphereMeasure (n + 1)).real univ) *
      ((-1) ^ (k + 1) * ((sphereMeasure (n + 1)).real univ)⁻¹) = 1 := by
    rw [show ((-1 : ℝ) ^ (k + 1) * (sphereMeasure (n + 1)).real univ) *
        ((-1) ^ (k + 1) * ((sphereMeasure (n + 1)).real univ)⁻¹) =
        ((-1) ^ (k + 1)) ^ 2 * ((sphereMeasure (n + 1)).real univ *
          ((sphereMeasure (n + 1)).real univ)⁻¹) by ring, mul_inv_cancel₀ hσ, ← pow_mul,
      mul_comm (k + 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [h1, one_smul]

/-- **The orthogonality relations (12.2)** [BDS82, 12.1.2 (iii), p. 86], `n ≥ 1`: for `V` entire
monogenic and homogeneous of degree `t`, on every sphere `|y| = R`,
`∫_{|y|=R} ∂_{l₁} ⋯ ∂_{lₖ} K dσ V` is `(−1)^{k+1} σ ∂_{l₁} ⋯ ∂_{lₖ} V(0)` if `t = k` and `0`
otherwise. The source's `e₀ δ` is this for its Fueter-type polynomials `V_{s₁…sₜ}`, whose
`k`-th derivatives at `0` are dual to the coordinate directions. -/
theorem ballFluxMul_cauchyKernelPartial_eq_ite (hn : 1 ≤ n)
    {V : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hVc : CliffordContDiffOn 1 V univ) (hVD : ∀ x, smoothDirac V x = 0) {t : ℕ}
    (hVh : ∀ s : ℝ, 0 < s → ∀ y, V (s • y) = s ^ t • V y) {k : ℕ}
    (i : Fin k → Fin (n + 1)) {R : ℝ} (hR : 0 < R) :
    ballFluxMul 0 R (cauchyKernelPartial k i 0 1) V =
      if t = k then ((-1) ^ (k + 1) * (sphereMeasure (n + 1)).real univ) •
        iteratedFDeriv ℝ k (cliffordCoordinates V) 0
          (fun j => (Pi.single (i j) 1 : EuclideanPoint (n + 1)))
      else 0 := by
  split_ifs with htk
  · exact ballFluxMul_cauchyKernelPartial_eq_iteratedFDeriv hn hVc hVD i hR
  · exact ballFluxMul_cauchyKernelPartial_eq_zero_of_ne hn i hVc hVD hVh (Ne.symm htk) hR

/-! ## Right monogenic functions -/

/-- The derivatives of the Cauchy kernel are reversion invariant off the origin. -/
theorem smoothReverse_cauchyKernelPartial {k : ℕ} (i : Fin k → Fin (n + 1))
    {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    smoothReverse (cauchyKernelPartial k i 0 1) y = cauchyKernelPartial k i 0 1 y := by
  have h := smoothReverse_smoothPartialIter_eqOn cliffordSmoothOn_cauchyKernel_compl
    isOpen_compl_singleton i (show y ∈ ({0}ᶜ : Set (EuclideanPoint (n + 1))) from hy)
  rw [smoothReverse_cauchyKernel] at h
  simp only [smoothReverse, cauchyKernelPartial_eq_smoothPartialIter i 1 hy, mul_one] at h ⊢
  exact h

/-- **The Taylor coefficients of a right monogenic function as fluxes** [BDS82, 12.1.2 (iii),
p. 86], `n ≥ 1`: for `g` right monogenic of class `C¹` in the ball `|x| < R` and continuous up to
the sphere, `∂_{l₁} ⋯ ∂_{lₖ} g(0) = (−1)^{k+1} σ⁻¹ ∫_{|y|=R} g dσ ∂_{l₁} ⋯ ∂_{lₖ} K`; by reversion
from `iteratedFDeriv_zero_eq_ballFluxMul_cauchyKernelPartial`. -/
theorem iteratedFDeriv_zero_eq_ballFluxMul_cauchyKernelPartial_right (hn : 1 ≤ n) {R : ℝ}
    (hR : 0 < R) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : CliffordContDiffOn 1 g (euclideanBall 0 R))
    (hD : EqOn (smoothRightDirac g) 0 (euclideanBall 0 R))
    (hc : ContinuousOn (cliffordCoordinates g) (euclideanClosedBall 0 R)) {k : ℕ}
    (i : Fin k → Fin (n + 1)) :
    iteratedFDeriv ℝ k (cliffordCoordinates g) 0
        (fun j => (Pi.single (i j) 1 : EuclideanPoint (n + 1))) =
      ((-1) ^ (k + 1) * ((sphereMeasure (n + 1)).real univ)⁻¹) •
        ballFluxMul 0 R g (cauchyKernelPartial k i 0 1) := by
  have hB := isOpen_euclideanBall (0 : EuclideanPoint (n + 1)) R
  have hgc : ContDiffOn ℝ 1 (cliffordCoordinates g) (euclideanBall 0 R) := hg
  have hg' : CliffordContDiffOn 1 (smoothReverse g) (euclideanBall 0 R) := by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).contDiff.comp_contDiffOn hgc
  have hD' : EqOn (smoothDirac (smoothReverse g)) 0 (euclideanBall 0 R) := fun y hy => by
    have hd : DifferentiableAt ℝ (cliffordCoordinates g) y :=
      (hgc.differentiableOn (by simp)).differentiableAt (hB.mem_nhds hy)
    have h := smoothRightDirac_apply_eq_reverse hd
    rw [hD hy, Pi.zero_apply] at h
    have h' := congrArg CliffordAlgebra.reverse h
    rw [CliffordAlgebra.reverse_reverse, map_zero] at h'
    exact h'.symm
  have hc' : ContinuousOn (cliffordCoordinates (smoothReverse g)) (euclideanClosedBall 0 R) := by
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).continuous.comp_continuousOn hc
  have h := iteratedFDeriv_zero_eq_ballFluxMul_cauchyKernelPartial hn hR hg' hD' hc' i
  have hflux : ballFluxMul 0 R (cauchyKernelPartial k i 0 1) (smoothReverse g) =
      reverseCoordEquiv (n + 1) (ballFluxMul 0 R g (cauchyKernelPartial k i 0 1)) := by
    rw [← ballFluxMul_smoothReverse_smoothReverse]
    refine ballFluxMul_congr fun u => ⟨?_, rfl⟩
    have hy : (0 : EuclideanPoint (n + 1)) + R • 𝔢 u ≠ 0 := by
      rw [zero_add]
      exact smul_ne_zero hR.ne' (euclideanSpaceEquiv_unitSphere_ne_zero u)
    exact (smoothReverse_cauchyKernelPartial i hy).symm
  rw [hflux, cliffordCoordinates_smoothReverse, ContinuousLinearEquiv.iteratedFDeriv_comp_left,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← map_smul] at h
  exact (reverseCoordEquiv (n + 1)).injective h

/-- **The orthogonality relations (12.3)** [BDS82, 12.1.2 (iii), p. 86], `n ≥ 1`: for `V` entire
right monogenic and homogeneous of degree `t`, on every sphere `|y| = R`,
`∫_{|y|=R} V dσ ∂_{l₁} ⋯ ∂_{lₖ} K` is `(−1)^{k+1} σ ∂_{l₁} ⋯ ∂_{lₖ} V(0)` if `t = k` and `0`
otherwise. -/
theorem ballFluxMul_cauchyKernelPartial_right_eq_ite (hn : 1 ≤ n)
    {V : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hVc : CliffordContDiffOn 1 V univ) (hVD : ∀ x, smoothRightDirac V x = 0) {t : ℕ}
    (hVh : ∀ s : ℝ, 0 < s → ∀ y, V (s • y) = s ^ t • V y) {k : ℕ}
    (i : Fin k → Fin (n + 1)) {R : ℝ} (hR : 0 < R) :
    ballFluxMul 0 R V (cauchyKernelPartial k i 0 1) =
      if t = k then ((-1) ^ (k + 1) * (sphereMeasure (n + 1)).real univ) •
        iteratedFDeriv ℝ k (cliffordCoordinates V) 0
          (fun j => (Pi.single (i j) 1 : EuclideanPoint (n + 1)))
      else 0 := by
  -- the reverse `Ṽ` is left monogenic, homogeneous of degree `t`
  have hVc' : ContDiffOn ℝ 1 (cliffordCoordinates V) univ := hVc
  have hV' : CliffordContDiffOn 1 (smoothReverse V) univ := by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).contDiff.comp_contDiffOn hVc'
  have hD' : ∀ x, smoothDirac (smoothReverse V) x = 0 := fun y => by
    have hd : DifferentiableAt ℝ (cliffordCoordinates V) y :=
      (hVc'.differentiableOn (by simp)).differentiableAt Filter.univ_mem
    have h := smoothRightDirac_apply_eq_reverse hd
    rw [hVD y] at h
    have h' := congrArg CliffordAlgebra.reverse h
    rw [CliffordAlgebra.reverse_reverse, map_zero] at h'
    exact h'.symm
  have hVh' : ∀ s : ℝ, 0 < s → ∀ y, smoothReverse V (s • y) = s ^ t • smoothReverse V y :=
    fun s hs y => by simp only [smoothReverse, hVh s hs y, map_smul]
  have hflux : ballFluxMul 0 R (cauchyKernelPartial k i 0 1) (smoothReverse V) =
      reverseCoordEquiv (n + 1) (ballFluxMul 0 R V (cauchyKernelPartial k i 0 1)) := by
    rw [← ballFluxMul_smoothReverse_smoothReverse]
    refine ballFluxMul_congr fun u => ⟨?_, rfl⟩
    have hy : (0 : EuclideanPoint (n + 1)) + R • 𝔢 u ≠ 0 := by
      rw [zero_add]
      exact smul_ne_zero hR.ne' (euclideanSpaceEquiv_unitSphere_ne_zero u)
    exact (smoothReverse_cauchyKernelPartial i hy).symm
  have h := ballFluxMul_cauchyKernelPartial_eq_ite hn hV' hD' hVh' i hR
  rw [hflux, cliffordCoordinates_smoothReverse, ContinuousLinearEquiv.iteratedFDeriv_comp_left,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, ← map_smul] at h
  split_ifs at h ⊢
  · exact (reverseCoordEquiv (n + 1)).injective h
  · exact (reverseCoordEquiv (n + 1)).injective (h.trans (map_zero _).symm)

end CliffordAnalysis
