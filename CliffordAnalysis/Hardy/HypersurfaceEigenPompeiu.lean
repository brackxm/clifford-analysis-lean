/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenCauchy
public import CliffordAnalysis.Hardy.HypersurfaceCauchy

/-!
# The Borel–Pompeiu formula for `D − μ` on a smooth domain

For real `μ` and `g` the singular solution of the radial Helmholtz equation
`g'' + (n/r) g' + μ² g = 0` on `(0, ∞)` with `rⁿ g'(r) → −1`, `rⁿ g(r) → 0`
(`ClassicalAnalysis.exists_radial_singular_global`), the kernel `K(y) = (g'(r)/r) y − μ g(r)`
(`eigenKernel`, `Hardy/DiracEigenCauchy.lean`) is right `(D + μ)`-null and left `(D + μ)`-null off
the origin, and `σ⁻¹ K` is a fundamental solution of `D − μ`; on a smooth domain `Ω⁺` of
`ℝ^{n+1}` (`D : SmoothDomain (n + 1)`), for `f` of class `C¹` near `closure Ω⁺`:

* **Stokes' theorem on `Ω⁺` minus a small ball** (`boundaryFlux_eq_integral_diff_add_ballFluxMul`):
  for `g`, `f` of class `C¹` off a point `Y ∈ Ω⁺`,
  `∫_{∂Ω} g ν f dσ = ∫_{Ω⁺ ∖ B(Y, ρ)} ((g D) f + g (D f)) + ∫_{|y − Y| = ρ} g dσ f` for `g`, `f` of
  class `C¹` off a point `Y ∈ Ω⁺`, through a smooth cutoff vanishing near `Y`; the same between two spheres (`ballFluxMul_eq_integral_diff_add`);
* the kernel: `C¹` off the origin, `D K = −μ K` on the left too (`smoothDirac_eigenKernel`, by
  reversion), `|K(z)| ≤ C|z|^{−n}` on bounded sets (`exists_norm_eigenKernel_le`), so
  `K(· − Y) F` is integrable on bounded sets for bounded `F` (`integrableOn_eigenKernel_sub_mul`);
  the flux of `K(· − Y)` through `|y − Y| = ρ` tends to `σ f(Y)`
  (`tendsto_ballFluxMul_eigenKernel_sub`);
* **the Borel–Pompeiu formula** (`smul_cliffordCoordinates_eq_boundaryFlux_eigenKernel_sub`):
  `σ f(Y) = ∫_{∂Ω} K(ζ − Y) ν f dσ − ∫_{Ω⁺} K(y − Y)(D f − μ f)(y) dy` for `Y ∈ Ω⁺`, `0` for
  `Y ∈ Ω⁻` (`boundaryFlux_eigenKernel_sub_sub_of_mem_domainOuter`): the small-ball Stokes formula
  with the Stokes integrand `(K D) f + K (D f) = K (D f − μ f)`, and `ρ → 0`.

For `μ = −k` this is the Borel–Pompeiu formula of the perturbed Dirac operator `D + k` of
[ABBDeSS12b, §4], used in `Hermitian/HelmholtzPompeiu.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝕏" => EuclideanPoint (n + 1)
local notation "ℜ" => EuclideanCliffordAlgebra (n + 1)
local notation "σₙ" => MeasureTheory.Measure.real (sphereMeasure (n + 1)) univ

/-! ## Stokes' theorem minus a small ball -/

private theorem ballCutoff_eq_one_of_le {t y : 𝕏} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ρ ≤ euclideanNorm (y - t)) : ballCutoff t (ρ / 3) (2 * ρ / 3) y = 1 :=
  ballCutoff_eq_one (by linarith) (by linarith) (by linarith)

private theorem eventually_ballCutoff_eq_one {t y : 𝕏} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ρ ≤ euclideanNorm (y - t)) : ∀ᶠ z in 𝓝 y, ballCutoff t (ρ / 3) (2 * ρ / 3) z = 1 := by
  have hFar : IsOpen {z : 𝕏 | 2 * ρ / 3 < euclideanNorm (z - t)} :=
    isOpen_lt continuous_const (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
  filter_upwards [hFar.mem_nhds (show 2 * ρ / 3 < euclideanNorm (y - t) by linarith)] with z hz
  exact ballCutoff_eq_one (by linarith) (by linarith) (le_of_lt hz)

/-- The cutoff data: `ψ g`, `ψ f` are `C¹` on `(U ∖ {t}) ∪ B(t, ρ/3)` for `g` of class `C¹` on
`U ∖ {t}`. -/
private theorem cliffordContDiffOn_ballCutoff_smul {t : 𝕏} {ρ : ℝ} (hρ : 0 < ρ) {U : Set 𝕏}
    (hU : IsOpen U) {h : 𝕏 → ℜ} (hh : CliffordContDiffOn 1 h (U \ {t})) :
    CliffordContDiffOn 1 (fun y => ballCutoff t (ρ / 3) (2 * ρ / 3) y • h y)
      ((U \ {t}) ∪ euclideanBall t (ρ / 3)) :=
  hh.cutoff_smul (contDiff_ballCutoff _ _ _) (hU.sdiff isClosed_singleton)
    (isOpen_euclideanBall _ _) fun y hy =>
      ballCutoff_eq_zero (by linarith) (by linarith) (le_of_lt hy)

private theorem subset_diff_union_ball {t : 𝕏} {ρ : ℝ} (hρ : 0 < ρ) {U S : Set 𝕏} (hS : S ⊆ U) :
    S ⊆ (U \ {t}) ∪ euclideanBall t (ρ / 3) := fun y hy => by
  by_cases hyt : y = t
  · subst hyt
    refine Or.inr ?_
    show euclideanNorm (y - y) < ρ / 3
    rw [sub_self]; simp only [euclideanNorm, euclideanNormSq]; simp; positivity
  · exact Or.inl ⟨hS hy, hyt⟩

/-- The Stokes integrand of the cut-off pair agrees with that of `g`, `f` at distance `≥ ρ`. -/
private theorem stokesIntegrand_ballCutoff_eq {t y : 𝕏} {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ρ ≤ euclideanNorm (y - t)) (g f : 𝕏 → ℜ) :
    cliffordCoordinates (fun y => smoothRightDirac
        (fun y => ballCutoff t (ρ / 3) (2 * ρ / 3) y • g y) y *
          (ballCutoff t (ρ / 3) (2 * ρ / 3) y • f y) +
      (ballCutoff t (ρ / 3) (2 * ρ / 3) y • g y) *
        smoothDirac (fun y => ballCutoff t (ρ / 3) (2 * ρ / 3) y • f y) y) y =
    cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) y :=
  cliffordCoordinates_stokesIntegrand_cutoff_eq (eventually_ballCutoff_eq_one hρ hy)

private theorem ballFluxMul_ballCutoff {t : 𝕏} {ρ : ℝ} (hρ : 0 < ρ) (g f : 𝕏 → ℜ) :
    ballFluxMul t ρ (fun y => ballCutoff t (ρ / 3) (2 * ρ / 3) y • g y)
      (fun y => ballCutoff t (ρ / 3) (2 * ρ / 3) y • f y) = ballFluxMul t ρ g f := by
  refine ballFluxMul_congr fun u => ?_
  have h : ballCutoff t (ρ / 3) (2 * ρ / 3) (t + ρ • 𝔢 u) = 1 :=
    ballCutoff_eq_one_of_le hρ (by rw [euclideanNorm_sphere_point hρ.le])
  simp [h]

/-- **Stokes' theorem on `Ω⁺ ∖ B(Y, ρ)`**: for `g`, `f` of class `C¹` on `U ∖ {Y}`,
`U ⊇ closure Ω⁺` and `|y − Y| ≤ ρ` inside `Ω⁺`,
`∫_{∂Ω} g ν f dσ = ∫_{Ω⁺ ∖ B(Y, ρ)} ((g D) f + g (D f)) + ∫_{|y − Y| = ρ} g dσ f`. -/
theorem boundaryFlux_eq_integral_diff_add_ballFluxMul (D : SmoothDomain (n + 1)) {Y : 𝕏} {ρ : ℝ}
    (hρ : 0 < ρ) (hB : euclideanClosedBall Y ρ ⊆ domainInner D) {U : Set 𝕏} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g f : 𝕏 → ℜ} (hg : CliffordContDiffOn 1 g (U \ {Y}))
    (hf : CliffordContDiffOn 1 f (U \ {Y})) :
    boundaryFlux D g f = (∫ y in domainInner D \ euclideanBall Y ρ,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) y) +
        ballFluxMul Y ρ g f := by
  set ψ := ballCutoff Y (ρ / 3) (2 * ρ / 3) with hψ
  set W := (U \ {Y}) ∪ euclideanBall Y (ρ / 3)
  have hW : IsOpen W := (hU.sdiff isClosed_singleton).union (isOpen_euclideanBall _ _)
  have hg' := cliffordContDiffOn_ballCutoff_smul hρ hU hg
  have hf' := cliffordContDiffOn_ballCutoff_smul (t := Y) hρ hU
    hf
  have hsubW : closure (domainInner D) ⊆ W := subset_diff_union_ball hρ hsub
  have hBW : euclideanClosedBall Y ρ ⊆ W := subset_diff_union_ball hρ (hB.trans
    (subset_closure.trans hsub))
  -- the boundary is far from `Y`
  have hbd : ∀ y ∈ domainBoundary D, ρ < euclideanNorm (y - Y) := fun y hy => by
    by_contra h
    exact notMem_domainBoundary_of_mem_domainInner D (hB (not_lt.1 h)) hy
  have h1 : boundaryFlux D g f = boundaryFlux D (fun y => ψ y • g y) (fun y => ψ y • f y) :=
    boundaryFlux_congr D (fun y hy => by simp [hψ, ballCutoff_eq_one_of_le hρ (hbd y hy).le])
      (fun y hy => by simp [hψ, ballCutoff_eq_one_of_le hρ (hbd y hy).le])
  rw [h1, boundaryFlux_eq_integral_inner D hW hsubW hg' hf']
  have hint : IntegrableOn (cliffordCoordinates (fun y => smoothRightDirac (fun y => ψ y • g y) y *
      (ψ y • f y) + (ψ y • g y) * smoothDirac (fun y => ψ y • f y) y)) (domainInner D) :=
    (((continuousOn_stokesIntegrand hW hg' hf').mono hsubW).integrableOn_compact
      (isCompact_closure_domainInner D)).mono_set subset_closure
  have hBsub : euclideanBall Y ρ ⊆ domainInner D :=
    (euclideanBall_subset_euclideanClosedBall _ _).trans hB
  have hc := setIntegral_congr_fun (μ := volume) ((isOpen_domainInner D).measurableSet.diff
      (measurableSet_euclideanBall Y ρ)) fun y hy =>
        stokesIntegrand_ballCutoff_eq hρ (not_lt.1 hy.2) g f
  rw [← ballFluxMul_ballCutoff hρ g f, ballFluxMul_eq_integral hρ hW hBW hg' hf', ← hc,
    setIntegral_sdiff (measurableSet_euclideanBall _ _) hint hBsub, sub_add_cancel]

/-- **Stokes' theorem between two spheres**: for `|y − t| ≤ ρ` inside `|y − c| < R`, `g` of class
`C¹` on `U ∖ {t}` and `f` too, `U ⊇ |y − c| ≤ R`,
`∫_{|y−c|=R} g dσ f = ∫_{B(c, R) ∖ B(t, ρ)} ((g D) f + g (D f)) + ∫_{|y−t|=ρ} g dσ f`. -/
theorem ballFluxMul_eq_integral_diff_add {c t : 𝕏} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hin : euclideanClosedBall t ρ ⊆ euclideanBall c R) {U : Set 𝕏} (hU : IsOpen U)
    (hsub : euclideanClosedBall c R ⊆ U) {g f : 𝕏 → ℜ} (hg : CliffordContDiffOn 1 g (U \ {t}))
    (hf : CliffordContDiffOn 1 f (U \ {t})) :
    ballFluxMul c R g f = (∫ y in euclideanBall c R \ euclideanBall t ρ,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) y) +
        ballFluxMul t ρ g f := by
  set ψ := ballCutoff t (ρ / 3) (2 * ρ / 3) with hψ
  set W := (U \ {t}) ∪ euclideanBall t (ρ / 3)
  have hW : IsOpen W := (hU.sdiff isClosed_singleton).union (isOpen_euclideanBall _ _)
  have hg' := cliffordContDiffOn_ballCutoff_smul hρ hU hg
  have hf' := cliffordContDiffOn_ballCutoff_smul (t := t) hρ hU
    hf
  have hsubW : euclideanClosedBall c R ⊆ W := subset_diff_union_ball hρ hsub
  have hBW : euclideanClosedBall t ρ ⊆ W :=
    subset_diff_union_ball hρ (hin.trans ((euclideanBall_subset_euclideanClosedBall _ _).trans hsub))
  have hfar : ∀ u : unitSphere (n + 1), ρ < euclideanNorm (c + R • 𝔢 u - t) := fun u => by
    by_contra h
    have : euclideanNorm (c + R • 𝔢 u - c) < R := hin (not_lt.1 h)
    rw [euclideanNorm_sphere_point hR.le] at this
    exact lt_irrefl R this
  have h1 : ballFluxMul c R g f = ballFluxMul c R (fun y => ψ y • g y) (fun y => ψ y • f y) :=
    ballFluxMul_congr fun u => by simp [hψ, ballCutoff_eq_one_of_le hρ (hfar u).le]
  rw [h1, ballFluxMul_eq_integral hR hW hsubW hg' hf']
  have hint : IntegrableOn (cliffordCoordinates (fun y => smoothRightDirac (fun y => ψ y • g y) y *
      (ψ y • f y) + (ψ y • g y) * smoothDirac (fun y => ψ y • f y) y)) (euclideanBall c R) :=
    (((continuousOn_stokesIntegrand hW hg' hf').mono hsubW).integrableOn_compact
      (isCompact_euclideanClosedBall _ _)).mono_set (euclideanBall_subset_euclideanClosedBall _ _)
  have hBsub : euclideanBall t ρ ⊆ euclideanBall c R :=
    (euclideanBall_subset_euclideanClosedBall _ _).trans hin
  have hc := setIntegral_congr_fun (μ := volume) ((measurableSet_euclideanBall c R).diff
      (measurableSet_euclideanBall t ρ)) fun y hy =>
        stokesIntegrand_ballCutoff_eq hρ (not_lt.1 hy.2) g f
  rw [← ballFluxMul_ballCutoff hρ g f, ballFluxMul_eq_integral hρ hW hBW hg' hf', ← hc,
    setIntegral_sdiff (measurableSet_euclideanBall _ _) hint hBsub, sub_add_cancel]

/-! ## The kernel -/

section Kernel

variable {μ : ℝ} {g g' : ℝ → ℝ}

/-- **The kernel is `C¹` off the origin** when `g` solves the radial equation on `(0, ∞)`. -/
theorem cliffordContDiffOn_eigenKernel_ne
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r) :
    CliffordContDiffOn 1 (eigenKernel (n := n) μ g g') {y : 𝕏 | y ≠ 0} := by
  unfold CliffordContDiffOn
  refine contDiffOn_of_locally_contDiffOn fun y hy => ?_
  refine ⟨{z : 𝕏 | z ≠ 0 ∧ euclideanNorm z < euclideanNorm y + 1},
    isOpen_ne.inter (isOpen_lt continuous_euclideanNorm continuous_const), ⟨hy, by linarith⟩, ?_⟩
  exact (show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_eigenKernel (n := n)
    (R := euclideanNorm y + 1) fun r hr => hd r hr.1).mono inter_subset_right

theorem cliffordContDiffOn_eigenKernel_sub
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    (Y : 𝕏) {U : Set 𝕏} :
    CliffordContDiffOn 1 (fun y => eigenKernel (n := n) μ g g' (y - Y)) (U \ {Y}) := by
  have h := cliffordContDiffOn_eigenKernel_ne (n := n) hd
  unfold CliffordContDiffOn at h ⊢
  exact h.comp ((contDiff_id.sub contDiff_const).contDiffOn) fun y hy => sub_ne_zero.2 hy.2

/-- The kernel is a paravector: its own reverse. -/
private theorem smoothReverse_eigenKernel : smoothReverse (eigenKernel (n := n) μ g g') =
    eigenKernel μ g g' := by
  funext y
  simp only [smoothReverse, eigenKernel, Fintype.sum_option, eigenKernelBasis]
  rw [map_add, map_sum, map_smul, CliffordAlgebra.reverse.map_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, CliffordAlgebra.reverse_ι]

/-- **`D K = −μ K` on the left** off the origin, by reversion. -/
theorem smoothDirac_eigenKernel {y : 𝕏} (hy : y ≠ 0)
    (hg : HasDerivAt g (g' (euclideanNorm y)) (euclideanNorm y))
    (hg' : HasDerivAt g' (-(n / euclideanNorm y) * g' (euclideanNorm y) -
      μ ^ 2 * g (euclideanNorm y)) (euclideanNorm y))
    (hdiff : DifferentiableAt ℝ (cliffordCoordinates (eigenKernel (n := n) μ g g')) y) :
    smoothDirac (eigenKernel μ g g') y = -(μ • eigenKernel μ g g' y) := by
  have h := reverse_smoothDirac_apply hdiff
  rw [smoothReverse_eigenKernel, smoothRightDirac_eigenKernel hy hg hg'] at h
  have h2 := congrArg CliffordAlgebra.reverse h
  rw [CliffordAlgebra.reverse_reverse] at h2
  rw [h2, map_neg, map_smul]
  have := congrFun (smoothReverse_eigenKernel (n := n) (μ := μ) (g := g) (g' := g')) y
  simp only [smoothReverse] at this
  rw [this]

/-- `K(z) = (g'(r)/r) z − μ g(r)`, `r = |z|`. -/
theorem eigenKernel_eq (z : 𝕏) :
    eigenKernel μ g g' z = (g' (euclideanNorm z) / euclideanNorm z) • ιₙ z -
      (μ * g (euclideanNorm z)) • 1 := by
  unfold eigenKernel
  simp only [Fintype.sum_option, eigenKernelCoef, eigenKernelBasis]
  rw [sub_eq_add_neg, ← neg_smul, add_comm ((g' _ / _) • _)]
  congr 1
  have hv : z = ∑ j, z j • standardBasisVector j := by
    funext k
    simp [standardBasisVector, Pi.single_apply, Finset.sum_apply]
  have hι : ιₙ z = ∑ j, z j • ιₙ (standardBasisVector j) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [map_smul]
  rw [hι, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]

/-- **`|K(z)| ≤ C |z|^{−n}`** for `0 < |z| ≤ L`. -/
private theorem exists_norm_eigenKernel_le
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) (L : ℝ) :
    ∃ C, ∀ z : 𝕏, z ≠ 0 → euclideanNorm z ≤ L →
      ‖𝔈 (eigenKernel μ g g' z)‖ ≤ C * euclideanNorm z ^ (-(n : ℝ)) := by
  have hc1 : ContinuousOn (fun r => r ^ n * g' r) (Ioi 0) := fun r hr =>
    ((continuous_pow n).continuousAt.mul (hd r hr).2.continuousAt).continuousWithinAt
  have hc2 : ContinuousOn (fun r => r ^ n * g r) (Ioi 0) := fun r hr =>
    ((continuous_pow n).continuousAt.mul (hd r hr).1.continuousAt).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := exists_abs_le_of_tendsto_nhdsGT hlim' hc1 L
  obtain ⟨C₂, hC₂⟩ := exists_abs_le_of_tendsto_nhdsGT hlim hc2 L
  set A := ‖cliffordVectorCoord (n + 1)‖
  set B := ‖𝔈 (1 : ℜ)‖
  refine ⟨A * C₁ + |μ| * B * C₂, fun z hz hzL => ?_⟩
  set r := euclideanNorm z with hr
  have hr0 : 0 < r := euclideanNorm_pos_of_ne_zero hz
  have hrn : 0 < r ^ n := pow_pos hr0 n
  have hrp : r ^ (-(n : ℝ)) = (r ^ n)⁻¹ := by
    rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
  have h1 := hC₁ r ⟨hr0, hzL⟩
  have h2 := hC₂ r ⟨hr0, hzL⟩
  rw [abs_mul, abs_of_pos hrn] at h1 h2
  have hz' : ‖cliffordVectorCoord (n + 1) z‖ ≤ A * r :=
    ((cliffordVectorCoord (n + 1)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (norm_le_euclideanNorm z) (norm_nonneg _))
  rw [eigenKernel_eq, map_sub, map_smul, map_smul, hrp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hr0, abs_mul,
    ← cliffordVectorCoord_apply]
  have e1 : |g' r| / r * ‖cliffordVectorCoord (n + 1) z‖ ≤ A * C₁ * (r ^ n)⁻¹ := by
    calc |g' r| / r * ‖cliffordVectorCoord (n + 1) z‖ ≤ |g' r| / r * (A * r) :=
          mul_le_mul_of_nonneg_left hz' (by positivity)
      _ = A * (r ^ n * |g' r|) * (r ^ n)⁻¹ := by field_simp
      _ ≤ A * C₁ * (r ^ n)⁻¹ := by gcongr
  have e2 : |μ| * |g r| * B ≤ |μ| * B * C₂ * (r ^ n)⁻¹ := by
    calc |μ| * |g r| * B = |μ| * B * (r ^ n * |g r|) * (r ^ n)⁻¹ := by field_simp
      _ ≤ |μ| * B * C₂ * (r ^ n)⁻¹ := by gcongr
  linarith

/-- **`K(· − Y) F` is integrable** on a bounded measurable `S` for `F` continuous and bounded on
`S`. -/
theorem integrableOn_eigenKernel_sub_mul
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) (Y : 𝕏) {S : Set 𝕏}
    (hS : MeasurableSet S) {L : ℝ} (hSb : ∀ y ∈ S, euclideanNorm (y - Y) ≤ L) {F : 𝕏 → ℜ}
    (hF : AEStronglyMeasurable (cliffordCoordinates F) (volume.restrict S)) {M : ℝ}
    (hFb : ∀ y ∈ S, ‖𝔈 (F y)‖ ≤ M) :
    IntegrableOn (fun y => 𝔈 (eigenKernel μ g g' (y - Y) * F y)) S := by
  obtain ⟨C, hC⟩ := exists_norm_eigenKernel_le (n := n) hd hlim' hlim L
  set s : ℝ := -(n : ℝ)
  have hs : -((n + 1 : ℕ) : ℝ) < s := by push_cast; simp only [s]; linarith
  -- the majorant
  have hball : IntegrableOn (fun y : 𝕏 => euclideanNorm (y - Y) ^ s)
      {y | euclideanNorm (y - Y) < L + 1} := by
    have h0 := (integrableOn_euclideanNorm_rpow_ball (n := n + 1) (Nat.succ_pos n) hs (L + 1))
    have hm : MeasurableSet {x : 𝕏 | euclideanNorm x < L + 1} :=
      measurableSet_lt continuous_euclideanNorm.measurable measurable_const
    have h1 := (h0.integrable_indicator hm).comp_sub_right Y
    have hm' : MeasurableSet {y : 𝕏 | euclideanNorm (y - Y) < L + 1} :=
      measurableSet_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).measurable
        measurable_const
    rw [← integrable_indicator_iff hm']
    convert h1 using 1
    funext t
    simp only [Set.indicator, Set.mem_ofPred_eq]
  have hball' : IntegrableOn (fun y : 𝕏 => ‖cliffordMulCoord (n + 1)‖ * C * M *
      euclideanNorm (y - Y) ^ s) {y | euclideanNorm (y - Y) < L + 1} :=
    Integrable.const_mul hball _
  have hmaj : IntegrableOn (fun y : 𝕏 => ‖cliffordMulCoord (n + 1)‖ * C * M *
      euclideanNorm (y - Y) ^ s) S :=
    hball'.mono_set fun y hy => show euclideanNorm (y - Y) < L + 1 by
      linarith [hSb y hy]
  have hK : ContinuousOn (fun y => 𝔈 (eigenKernel μ g g' (y - Y))) (S \ {Y}) :=
    ((cliffordContDiffOn_eigenKernel_sub (n := n) hd Y (U := univ)).continuousOn).mono
      fun y hy => ⟨mem_univ _, hy.2⟩
  have hae : (S \ {Y} : Set 𝕏) =ᵐ[volume] S := sdiff_null_ae_eq_self (measure_singleton Y)
  have hKm : AEStronglyMeasurable (fun y => 𝔈 (eigenKernel μ g g' (y - Y))) (volume.restrict S) := by
    rw [← Measure.restrict_congr_set hae]
    exact hK.aestronglyMeasurable (hS.diff (measurableSet_singleton Y))
  refine Integrable.mono' hmaj ?_ ?_
  · refine ((cliffordMulCoord (n + 1)).aestronglyMeasurable_comp₂ hKm hF).congr
      (.of_forall fun y => ?_)
    simp [cliffordMulCoord_apply, cliffordCoordinates_apply]
  · rw [← Measure.restrict_congr_set hae]
    refine (ae_restrict_iff' (hS.diff (measurableSet_singleton Y))).2 (.of_forall fun y hy => ?_)
    have hy0 : y - Y ≠ 0 := sub_ne_zero.2 hy.2
    have h1 : 𝔈 (eigenKernel μ g g' (y - Y) * F y) =
        cliffordMulCoord (n + 1) (𝔈 (eigenKernel μ g g' (y - Y))) (𝔈 (F y)) := by
      simp [cliffordMulCoord_apply]
    rw [h1]
    refine ((cliffordMulCoord (n + 1)).le_opNorm₂ _ _).trans ?_
    have hk := hC (y - Y) hy0 (hSb y hy.1)
    have hf := hFb y hy.1
    have hM : 0 ≤ M := (norm_nonneg _).trans hf
    calc ‖cliffordMulCoord (n + 1)‖ * ‖𝔈 (eigenKernel μ g g' (y - Y))‖ * ‖𝔈 (F y)‖
        ≤ ‖cliffordMulCoord (n + 1)‖ * (C * euclideanNorm (y - Y) ^ s) * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hk (by positivity)) hf (norm_nonneg _)
            (mul_nonneg (by positivity) ((norm_nonneg _).trans hk))
      _ = _ := by ring

end Kernel

/-! ## The small spheres -/

section Limits

variable {μ : ℝ} {g g' : ℝ → ℝ}

/-- **The flux of `K(· − t)` through `|y − t| = ρ` tends to `σ f(t)`** as `ρ → 0`, for `f`
continuous near `t`: it is `−ρⁿ g'(ρ) ∫ f(t + ρω) − μ ρⁿ g(ρ) ∫ ω f(t + ρω)`
(`ballFluxMul_eigenKernel_sub`). -/
theorem tendsto_ballFluxMul_eigenKernel_sub
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) {t : 𝕏} {f : 𝕏 → ℜ} {U : Set 𝕏}
    (hU : IsOpen U) (ht : t ∈ U) (hfc : ContinuousOn (cliffordCoordinates f) U) :
    Tendsto (fun ρ => ballFluxMul t ρ (fun y => eigenKernel μ g g' (y - t)) f) (𝓝[>] 0)
      (𝓝 (σₙ • cliffordCoordinates f t)) := by
  obtain ⟨ρ₀, hρ₀0, hBt⟩ := exists_euclideanClosedBall_subset hU ht
  obtain ⟨C, hC⟩ := (isCompact_euclideanClosedBall t ρ₀).exists_bound_of_continuousOn
    (hfc.mono hBt)
  have hpt : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ → ∀ u : unitSphere (n + 1), t + ρ • 𝔢 u ∈ euclideanClosedBall t ρ₀ :=
    fun ρ h0 h1 u => by
      show euclideanNorm (t + ρ • 𝔢 u - t) ≤ ρ₀
      rw [euclideanNorm_sphere_point h0]; exact h1
  have hcont : ∀ ρ, 0 ≤ ρ → ρ ≤ ρ₀ →
      Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (t + ρ • 𝔢 u) := by
    intro ρ h0 h1
    have hv : Continuous fun u : unitSphere (n + 1) => 𝔢 u := (𝔢).continuous.comp continuous_subtype_val
    exact (hfc.mono hBt).comp_continuous (continuous_const.add (hv.const_smul ρ))
      fun u => hpt ρ h0 h1 u
  set A : ℝ → EuclideanCliffordCoordinates (n + 1) := fun ρ =>
    ∫ u, cliffordCoordinates f (t + ρ • 𝔢 u) ∂sphereMeasure (n + 1) with hA
  set B : ℝ → EuclideanCliffordCoordinates (n + 1) := fun ρ =>
    ∫ u, 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u)) ∂sphereMeasure (n + 1) with hB
  have hev : ∀ᶠ ρ in 𝓝[>] 0, -(ρ ^ n * g' ρ) • A ρ - (μ * (ρ ^ n * g ρ)) • B ρ =
      ballFluxMul t ρ (fun y => eigenKernel μ g g' (y - t)) f := by
    filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
    rw [ballFluxMul_eigenKernel_sub hρ.1 g g' t (hcont ρ hρ.1.le hρ.2)]
  have hAlim : Tendsto A (𝓝[>] 0) (𝓝 (σₙ • cliffordCoordinates f t)) := by
    rw [← integral_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
      exact (hcont ρ hρ.1.le hρ.2).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
      exact .of_forall fun u => hC _ (hpt ρ hρ.1.le hρ.2 u)
    · refine .of_forall fun u => ?_
      have htc : ContinuousAt (cliffordCoordinates f) t := hfc.continuousAt (hU.mem_nhds ht)
      have hpath : Tendsto (fun ρ : ℝ => t + ρ • 𝔢 u) (𝓝[>] 0) (𝓝 t) := by
        have : Tendsto (fun ρ : ℝ => t + ρ • 𝔢 u) (𝓝 0) (𝓝 (t + (0 : ℝ) • 𝔢 u)) :=
          (continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
        rw [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact htc.tendsto.comp hpath
  have hBb : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (Norm.norm ∘ B) := by
    refine ⟨‖cliffordMulCoord (n + 1)‖ * ‖cliffordVectorCoord (n + 1)‖ * C * σₙ, ?_⟩
    rw [eventually_map]
    filter_upwards [Ioc_mem_nhdsGT hρ₀0] with ρ hρ
    refine norm_integral_le_of_norm_le_const (.of_forall fun u => ?_)
    have hu : ‖𝔢 u‖ ≤ 1 := (norm_le_euclideanNorm _).trans
      (by rw [euclideanNorm_euclideanSpaceEquiv, norm_eq_of_mem_sphere u])
    have h1 : 𝔈 (ιₙ (𝔢 u) * f (t + ρ • 𝔢 u)) = cliffordMulCoord (n + 1)
        (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (t + ρ • 𝔢 u)) := by
      simp [cliffordVectorCoord_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
    rw [h1]
    calc ‖cliffordMulCoord (n + 1) (cliffordVectorCoord (n + 1) (𝔢 u))
          (cliffordCoordinates f (t + ρ • 𝔢 u))‖
        ≤ ‖cliffordMulCoord (n + 1)‖ * ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ *
            ‖cliffordCoordinates f (t + ρ • 𝔢 u)‖ := (cliffordMulCoord (n + 1)).le_opNorm₂ _ _
      _ ≤ ‖cliffordMulCoord (n + 1)‖ * (‖cliffordVectorCoord (n + 1)‖ * 1) * C := by
          gcongr
          · exact (cliffordVectorCoord (n + 1)).le_opNorm_of_le hu
          · exact hC _ (hpt ρ hρ.1.le hρ.2 u)
      _ = _ := by ring
  have hlimit : Tendsto (fun ρ => -(ρ ^ n * g' ρ) • A ρ - (μ * (ρ ^ n * g ρ)) • B ρ) (𝓝[>] 0)
      (𝓝 (σₙ • cliffordCoordinates f t)) := by
    have h1 := (hlim'.neg).smul hAlim
    have hμ : Tendsto (fun x => μ * (x ^ n * g x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hlim.const_mul μ
    have h2 := hμ.zero_smul_isBoundedUnder_le hBb
    have := h1.sub h2
    simpa using this
  exact hlimit.congr' hev

/-- **The integral over a small ball tends to `0`.** -/
theorem tendsto_setIntegral_euclideanBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : 𝕏 → E} (hh : Integrable h) (t : 𝕏) :
    Tendsto (fun ρ => ∫ y in euclideanBall t ρ, h y) (𝓝[>] 0) (𝓝 0) := by
  have e : ∀ ρ, ∫ y in euclideanBall t ρ, h y = ∫ y, (euclideanBall t ρ).indicator h y := fun ρ =>
    (integral_indicator (measurableSet_euclideanBall t ρ)).symm
  simp_rw [e]
  rw [← integral_zero 𝕏 E]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ‖h y‖)
    (.of_forall fun ρ => hh.aestronglyMeasurable.indicator (measurableSet_euclideanBall t ρ))
    (.of_forall fun ρ => .of_forall fun y => norm_indicator_le_norm_self _ _) hh.norm ?_
  have hae : ∀ᵐ y ∂(volume : Measure 𝕏), y ∉ ({t} : Set 𝕏) :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton t)
  filter_upwards [hae] with y hy
  have hy : y ≠ t := fun h => hy (by simp [h])
  have hpos : 0 < euclideanNorm (y - t) := euclideanNorm_pos_of_ne_zero (sub_ne_zero.2 hy)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hpos] with ρ hρ
  rw [indicator_of_notMem (show y ∉ euclideanBall t ρ from fun h' => by
    have : euclideanNorm (y - t) < ρ := h'
    linarith [hρ.2])]

end Limits

/-! ## The Borel–Pompeiu formula -/

section BorelPompeiu

variable {μ : ℝ} {g g' : ℝ → ℝ} (D : SmoothDomain (n + 1))

/-- The Stokes integrand of `K(· − Y)`, `f` off `Y`: `(K D) f + K (D f) = K (D f − μ f)`. -/
private theorem stokesIntegrand_eigenKernel_sub
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    {Y y : 𝕏} (hy : y ≠ Y) (f : 𝕏 → ℜ) :
    cliffordCoordinates (fun y => smoothRightDirac (fun y => eigenKernel μ g g' (y - Y)) y * f y +
      eigenKernel μ g g' (y - Y) * smoothDirac f y) y =
    𝔈 (eigenKernel μ g g' (y - Y) * (smoothDirac f y - μ • f y)) := by
  have hz : y - Y ≠ 0 := sub_ne_zero.2 hy
  have hr := hd (euclideanNorm (y - Y)) (euclideanNorm_pos_of_ne_zero hz)
  rw [cliffordCoordinates_apply, smoothRightDirac_comp_sub_const,
    smoothRightDirac_eigenKernel hz hr.1 hr.2, mul_sub, mul_smul_comm, neg_mul, smul_mul_assoc]
  congr 1
  abel

/-- The volume term is integrable: `K(· − Y)(D f − μ f)` on `Ω⁺`. -/
theorem integrableOn_eigenKernel_sub_mul_domainInner
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) (Y : 𝕏) {U : Set 𝕏}
    (hsub : closure (domainInner D) ⊆ U) {F : 𝕏 → ℜ} (hF : ContinuousOn (cliffordCoordinates F) U) :
    IntegrableOn (fun y => 𝔈 (eigenKernel μ g g' (y - Y) * F y)) (domainInner D) := by
  have hK := isCompact_closure_domainInner D
  obtain ⟨L, hL⟩ := (hK.image (f := fun y : 𝕏 => euclideanNorm (y - Y))
    (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))).isBounded.bddAbove
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.mono hsub)
  refine (integrableOn_eigenKernel_sub_mul hd hlim' hlim Y isClosed_closure.measurableSet
    (L := L) (fun y hy => hL ⟨y, hy, rfl⟩)
    ((hF.mono hsub).aestronglyMeasurable isClosed_closure.measurableSet) (M := M)
    fun y hy => ?_).mono_set
      subset_closure
  simpa [cliffordCoordinates_apply] using hM y hy

/-- **The Borel–Pompeiu formula for `D − μ` on `Ω⁺`**: for `Y ∈ Ω⁺` and `f` of class `C¹` near
`closure Ω⁺`, `σ f(Y) = ∫_{∂Ω} K(ζ − Y) ν f dσ − ∫_{Ω⁺} K(y − Y)(D f − μ f)(y) dy`. -/
theorem smul_cliffordCoordinates_eq_boundaryFlux_eigenKernel_sub
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1)))
    (hlim : Tendsto (fun r => r ^ n * g r) (𝓝[>] 0) (𝓝 0)) {Y : 𝕏} (hY : Y ∈ domainInner D)
    {U : Set 𝕏} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f : 𝕏 → ℜ}
    (hf : CliffordContDiffOn 1 f U) :
    σₙ • cliffordCoordinates f Y = boundaryFlux D (fun y => eigenKernel μ g g' (y - Y)) f -
      ∫ y in domainInner D, 𝔈 (eigenKernel μ g g' (y - Y) * (smoothDirac f y - μ • f y)) := by
  set h : 𝕏 → EuclideanCliffordCoordinates (n + 1) :=
    fun y => 𝔈 (eigenKernel μ g g' (y - Y) * (smoothDirac f y - μ • f y)) with hh
  have hFc : ContinuousOn (cliffordCoordinates fun y => smoothDirac f y - μ • f y) U := by
    have h1 := continuousOn_cliffordCoordinates_smoothDirac hU hf
    have h2 : ContinuousOn (cliffordCoordinates f) U := hf.continuousOn
    refine (h1.sub (h2.const_smul μ)).congr fun y _ => ?_
    simp [cliffordCoordinates_apply]
  have hint : IntegrableOn h (domainInner D) :=
    integrableOn_eigenKernel_sub_mul_domainInner D hd hlim' hlim Y hsub hFc
  obtain ⟨ρ₀, hρ₀, hB₀⟩ := exists_euclideanClosedBall_subset (isOpen_domainInner D) hY
  have hev : ∀ᶠ ρ in 𝓝[>] 0, boundaryFlux D (fun y => eigenKernel μ g g' (y - Y)) f =
      ((∫ y in domainInner D, h y) - ∫ y in euclideanBall Y ρ, (domainInner D).indicator h y) +
        ballFluxMul Y ρ (fun y => eigenKernel μ g g' (y - Y)) f := by
    filter_upwards [Ioc_mem_nhdsGT hρ₀] with ρ hρ
    have hB : euclideanClosedBall Y ρ ⊆ domainInner D := fun y hy =>
      hB₀ (show euclideanNorm (y - Y) ≤ ρ₀ from (show euclideanNorm (y - Y) ≤ ρ from hy).trans hρ.2)
    have hBs : euclideanBall Y ρ ⊆ domainInner D :=
      (euclideanBall_subset_euclideanClosedBall _ _).trans hB
    rw [boundaryFlux_eq_integral_diff_add_ballFluxMul D hρ.1 hB hU hsub
      (cliffordContDiffOn_eigenKernel_sub hd Y) (ContDiffOn.mono hf sdiff_subset)]
    congr 1
    rw [setIntegral_congr_fun (μ := volume) ((isOpen_domainInner D).measurableSet.diff
      (measurableSet_euclideanBall Y ρ)) fun y hy => stokesIntegrand_eigenKernel_sub hd
        (fun h' => by
          have : euclideanNorm (y - Y) < ρ := by
            rw [h', sub_self]; simp only [euclideanNorm, euclideanNormSq]; simp; exact hρ.1
          exact hy.2 this) f,
      setIntegral_sdiff (measurableSet_euclideanBall _ _) hint hBs]
    congr 1
    exact (setIntegral_congr_fun (measurableSet_euclideanBall _ _) fun y hy =>
      (indicator_of_mem (hBs hy) h).symm)
  have hl1 := tendsto_setIntegral_euclideanBall
    ((integrable_indicator_iff (isOpen_domainInner D).measurableSet).2 hint) Y
  have hl2 := tendsto_ballFluxMul_eigenKernel_sub (μ := μ) hlim' hlim hU
    (hsub (subset_closure hY)) hf.continuousOn
  have hlim3 := (tendsto_const_nhds (x := ∫ y in domainInner D, h y)).sub hl1 |>.add hl2
  rw [sub_zero] at hlim3
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) hlim3
  rw [this]
  abel

/-- **The Borel–Pompeiu formula for `D − μ` on `Ω⁻`**: for `Y ∈ Ω⁻`,
`∫_{∂Ω} K(ζ − Y) ν f dσ − ∫_{Ω⁺} K(y − Y)(D f − μ f)(y) dy = 0`. -/
theorem boundaryFlux_eigenKernel_sub_sub_of_mem_domainOuter
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    {Y : 𝕏} (hY : Y ∈ domainOuter D) {U : Set 𝕏} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝕏 → ℜ} (hf : CliffordContDiffOn 1 f U) :
    boundaryFlux D (fun y => eigenKernel μ g g' (y - Y)) f -
      ∫ y in domainInner D, 𝔈 (eigenKernel μ g g' (y - Y) * (smoothDirac f y - μ • f y)) = 0 := by
  have hsubV : closure (domainInner D) ⊆ U \ {Y} := fun y hy =>
    ⟨hsub hy, fun h => notMem_closure_domainInner_of_mem_domainOuter D hY (h ▸ hy)⟩
  rw [boundaryFlux_eq_integral_inner D (hU.sdiff isClosed_singleton) hsubV
    (cliffordContDiffOn_eigenKernel_sub hd Y) (ContDiffOn.mono hf sdiff_subset), sub_eq_zero]
  refine setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun y hy => ?_
  exact stokesIntegrand_eigenKernel_sub hd (hsubV (subset_closure hy)).2 f

end BorelPompeiu

end CliffordAnalysis
