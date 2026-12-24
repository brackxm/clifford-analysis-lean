/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzRiemann
public import CliffordAnalysis.Hardy.DiracEigenTeodorescu

/-!
# The Helmholtz Hermitean Borel–Pompeiu formula and Teodorescu inversion

Propositions 1 and 3 of [ABBDeSS12b] for smooth functions, on a smooth domain `Ω⁺` of `ℝ^{2n}`
(`D : SmoothDomain (n + 1 + n + 1)`, the paper's `n` being `n + 1`), for real `k`.

* **The fundamental solution.** For a radial profile `(g, g')` with the singular specification
  `IsHelmProfile`: `g'' + ((2n − 1)/r) g' + k² g = 0` on `(0, ∞)` with `r^{2n−1} g'(r) → −1`,
  `r^{2n−1} g(r) → 0`, `θ_k = −g(|X|)/σ`, `E_k = −(∂_X − k)θ_k = σ⁻¹((g'(r)/r) X − k g(r))`
  (`helmFundOf`), `E|_k = s_J E_k s̄_J`, and the paper's `𝓔_K = −(E_k + iE|_k)`,
  `𝓔*_K = E_k − iE|_k` (`helmKernelOf`, `helmKernelStarOf`). Every formula below holds for every
  such profile; the names without `Of` are the specializations to the profile `helmRadial`
  chosen by `ClassicalAnalysis.exists_radial_singular_global`, and the real part of the outgoing
  profile and the outgoing kernel itself are treated in `Hermitian/HelmholtzOutgoingPompeiu.lean`.
* **The kernel of the integral operators.** `𝓔_K` is not odd for `k ≠ 0`: its scalar part
  `−k θ_k` is even. The operators `C^K_Γ`, `T^K_Ω` take the kernel `−𝓔_K(V − Z)`, which is
  `𝓔(Z − V)` at `k = 0`; with the printed `𝓔_K(Z − V)` the Borel–Pompeiu formula and
  Proposition 3 hold for `𝒟^{−𝒦}` instead. In terms of `E'_k(X) = −E_k(−X)`
  (`helmFundReflOf`, the kernel of `eigenKernel (−k)`), `−𝓔_K(V − Z) = −(E'_k + iE'|_k)(Z − V)`
  (`neg_helmKernelOf_sub`).
* **Proposition 1** (`helmCauchyPompeiuOf_inner`, `helmCauchyPompeiuOf_outer`): for `G₁₂` of class
  `C¹` near `closure Ω⁺`, `C^K_Γ[G₁₂] + T^K_Ω[𝒟^𝒦 G₁₂]` is `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω⁺`
  and `0` in `Ω⁻`: the Borel–Pompeiu formulae for `∂_X + k` and, rotated by `s_J`, for
  `∂_{X|} + k` (`Hardy/HypersurfaceEigenPompeiu.lean`), assembled as in the case `k = 0`;
  **Proposition 2** follows (`helmMatrixCauchyOf_eq_of_isHelmholtzHMonogenicAt`); the integrands
  are integrable (`cInt_helmMatrixIntegrandOf`, `cInt_helmVolIntegrandOf`).
* **Proposition 3** (`helmMatTeodOf_spec`, `partsDifferentiableAt_helmMatTeodOf`): for `G₁₂` of
  class `C¹` on a bounded open `Ω` and bounded there, `𝒟^𝒦 T^K_Ω[G₁₂]` is `(−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω` and
  `0` off `closure Ω`, from the Teodorescu inversion of `∂_X + k`
  (`Hardy/DiracEigenTeodorescu.lean`) and its rotation.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))
local notation "σₕ" => MeasureTheory.Measure.real (sphereMeasure (n + 1 + n + 1)) univ

/-! ## The radial profiles and the kernels -/

variable (n) in
/-- **The singular specification of a radial profile** `(g, g')`: `g'' + ((2n − 1)/r) g' + k² g = 0`
on `(0, ∞)`, `r^{2n−1} g'(r) → −1`, `r^{2n−1} g(r) → 0`; `θ_k(X) = −g(|X|)/σ` is then a
fundamental solution of `Δ + k²`, and every formula of this module holds for its kernels. -/
def IsHelmProfile (k : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) : Prop :=
  (∀ r ∈ Ioi 0, HasDerivAt p.1 (p.2 r) r ∧
    HasDerivAt p.2 (-(((n + 1 + n : ℕ) : ℝ) / r) * p.2 r - k ^ 2 * p.1 r) r) ∧
  Tendsto (fun r => r ^ (n + 1 + n) * p.2 r) (𝓝[>] 0) (𝓝 (-1)) ∧
  Tendsto (fun r => r ^ (n + 1 + n) * p.1 r) (𝓝[>] 0) (𝓝 0)

variable {p : (ℝ → ℝ) × (ℝ → ℝ)}

/-- The radial equation of a profile for `k` is that for `−k`. -/
private theorem IsHelmProfile.neg {k : ℝ} (hp : IsHelmProfile n k p) :
    ∀ r ∈ Ioi 0, HasDerivAt p.1 (p.2 r) r ∧
      HasDerivAt p.2 (-(((n + 1 + n : ℕ) : ℝ) / r) * p.2 r - (-k) ^ 2 * p.1 r) r := fun r hr => by
  rw [neg_sq]; exact hp.1 r hr

variable (n) in
theorem exists_helmRadial (k : ℝ) : ∃ p : (ℝ → ℝ) × (ℝ → ℝ), IsHelmProfile n k p := by
  obtain ⟨g, g', h⟩ := exists_radial_singular_global (n + 1 + n) (by omega) k
  exact ⟨(g, g'), h⟩

variable (n) in
/-- **The radial solution** `(g, g')` chosen with the singular specification (`IsHelmProfile`). -/
def helmRadial (k : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) := Classical.choose (exists_helmRadial n k)

theorem isHelmProfile_helmRadial (k : ℝ) : IsHelmProfile n k (helmRadial n k) :=
  Classical.choose_spec (exists_helmRadial n k)

variable (n) in
/-- **`E_k = −(∂_X − k)θ_k`**, `θ_k = −g(|X|)/σ`: `E_k(X) = σ⁻¹((g'(r)/r) X − k g(r))`, the
fundamental solution of `∂_X + k` [ABBDeSS12b, §4, p. 9]. -/
def helmFundOf (k : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) (x : 𝔼) : ℛ :=
  σₕ⁻¹ • eigenKernel k p.1 p.2 x

variable (n) in
/-- `E'_k(X) = −E_k(−X)`, the kernel of the Borel–Pompeiu formula of `∂_X + k`. -/
def helmFundReflOf (k : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) (x : 𝔼) : ℛ :=
  σₕ⁻¹ • eigenKernel (-k) p.1 p.2 x

private theorem helmFundRefl_eq (k : ℝ) (x : 𝔼) : helmFundReflOf n k p x = -helmFundOf n k p (-x) := by
  rw [helmFundOf, eigenKernel_neg, smul_neg, neg_neg, helmFundReflOf]

variable (n) in
/-- **`𝓔_K = −(E_k + iE|_k)`** [ABBDeSS12b, §4, p. 10], `E|_k = s_J E_k s̄_J`. -/
def helmKernelOf (k : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) (x : 𝔼) : 𝔸 :=
  -((1 : ℂ) ⊗ₜ helmFundOf n k p x + Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p x)))

variable (n) in
/-- **`𝓔*_K = E_k − iE|_k`**. -/
def helmKernelStarOf (k : ℝ) (p : (ℝ → ℝ) × (ℝ → ℝ)) (x : 𝔼) : 𝔸 :=
  (1 : ℂ) ⊗ₜ helmFundOf n k p x - Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p x))

/-- **The kernel of the operators**: `−𝓔_K(V − Z) = −(E'_k + iE'|_k)(Z − V)` and
`−𝓔*_K(V − Z) = (E'_k − iE'|_k)(Z − V)`. -/
theorem neg_helmKernelOf_sub (k : ℝ) (Y x : 𝔼) :
    -helmKernelOf n k p (Y - x) = -((1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) +
        Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y)))) ∧
      -helmKernelStarOf n k p (Y - x) = (1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) -
        Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y))) := by
  have e : Y - x = -(x - Y) := by abel
  simp only [helmKernelOf, helmKernelStarOf, helmFundRefl_eq, e, neg_neg, map_neg,
    TensorProduct.tmul_neg, smul_neg]
  constructor <;> abel

/-! ## The Borel–Pompeiu formulae for `∂_X + k` and `∂_{X|} + k` -/

section BorelPompeiu

variable (D : SmoothDomain (n + 1 + n + 1)) {U : Set (EuclideanPoint (n + 1 + n + 1))} (k : ℝ)

private theorem sphereMeasure_real_univ_ne_zero : σₕ ≠ 0 :=
  (sphereMeasure_real_univ_pos (n := n + 1 + n + 1) (by omega)).ne'

private theorem continuousOn_coord_helmFundRefl (hp : IsHelmProfile n k p) :
    ContinuousOn (fun x => 𝔈 (helmFundReflOf n k p x)) {x | x ≠ 0} := by
  have h := (cliffordContDiffOn_eigenKernel_ne (n := n + 1 + n) (μ := -k)
    (hp.neg)).continuousOn
  refine ((continuous_const_smul σₕ⁻¹).comp_continuousOn h).congr fun x _ => ?_
  simp [helmFundReflOf, cliffordCoordinates_apply, map_smul]

/-- **The Borel–Pompeiu formula for `∂_X + k` on `Ω⁺`** (real parts):
`∫_{∂Ω} E'_k(ζ − Y) ν f dσ − ∫_{Ω⁺} E'_k(X − Y)(∂_X + k)f = f(Y)`. -/
private theorem realCPk_inner (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (helmFundReflOf n k p (x - Y) * (smoothDirac f x + k • f x)) =
        𝔈 (f Y) := by
  obtain ⟨-, hl', hl⟩ := id hp
  have h := smul_cliffordCoordinates_eq_boundaryFlux_eigenKernel_sub (μ := -k) D
    (hp.neg) hl' hl hY hU hsub hf
  have hσ := sphereMeasure_real_univ_ne_zero (n := n)
  have e1 : ∫ ζ, 𝔈 (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ * f (𝔢 ζ)) ∂D.surfaceMeasure =
      σₕ⁻¹ • boundaryFlux D (fun y => eigenKernel (-k) p.1 p.2
        (y - Y)) f := by
    rw [← boundaryFlux_smul_left]; rfl
  have e2 : ∫ x in domainInner D, 𝔈 (helmFundReflOf n k p (x - Y) * (smoothDirac f x + k • f x)) =
      σₕ⁻¹ • ∫ x in domainInner D, 𝔈 (eigenKernel (-k) p.1 p.2
        (x - Y) * (smoothDirac f x - (-k) • f x)) := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [helmFundReflOf, smul_mul_assoc, map_smul, neg_smul, sub_neg_eq_add]
  rw [e1, e2, ← smul_sub, ← h, smul_smul, inv_mul_cancel₀ hσ, one_smul, cliffordCoordinates_apply]

/-- `Y ∈ Ω⁻`: the same difference vanishes. -/
private theorem realCPk_outer (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (helmFundReflOf n k p (x - Y) * (smoothDirac f x + k • f x)) = 0 := by
  have h := boundaryFlux_eigenKernel_sub_sub_of_mem_domainOuter (μ := -k) D
    (hp.neg) hY hU hsub hf
  have e1 : ∫ ζ, 𝔈 (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ * f (𝔢 ζ)) ∂D.surfaceMeasure =
      σₕ⁻¹ • boundaryFlux D (fun y => eigenKernel (-k) p.1 p.2
        (y - Y)) f := by
    rw [← boundaryFlux_smul_left]; rfl
  have e2 : ∫ x in domainInner D, 𝔈 (helmFundReflOf n k p (x - Y) * (smoothDirac f x + k • f x)) =
      σₕ⁻¹ • ∫ x in domainInner D, 𝔈 (eigenKernel (-k) p.1 p.2
        (x - Y) * (smoothDirac f x - (-k) • f x)) := by
    rw [← integral_smul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [helmFundReflOf, smul_mul_assoc, map_smul, neg_smul, sub_neg_eq_add]
  rw [e1, e2, ← smul_sub, h, smul_zero]

private theorem rotCPk_of {Y : 𝔼} (s : 𝕊) {f : 𝔼 → ℛ} {c : EuclideanCliffordCoordinates (n + 1 + n + 1)}
    (h : ∫ ζ, 𝔈 (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ *
        spinAd (star s) (f (𝔢 ζ))) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (helmFundReflOf n k p (x - Y) *
        (smoothDirac (fun y => spinAd (star s) (f y)) x + k • spinAd (star s) (f x))) = c) :
    ∫ ζ, 𝔈 (spinAd s (helmFundReflOf n k p (𝔢 ζ - Y)) * rotNormal D s ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (spinAd s (helmFundReflOf n k p (x - Y)) * (rotDirac s f x + k • f x)) =
        spinAdCoord s c := by
  rw [← h, map_sub, ← ContinuousLinearEquiv.integral_comp_comm,
    ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [spinAdCoord_apply, spinAd_mul, spinAd_spinAd_star, map_add, map_smul]
  rfl

private theorem rotCPk_inner (hp : IsHelmProfile n k p) (s : 𝕊) {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (spinAd s (helmFundReflOf n k p (𝔢 ζ - Y)) * rotNormal D s ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (spinAd s (helmFundReflOf n k p (x - Y)) * (rotDirac s f x + k • f x)) =
        𝔈 (f Y) := by
  have h := realCPk_inner D k hp hY hU hsub (cliffordContDiffOn_spinAd (star s) hf)
  rw [rotCPk_of D k s h, spinAdCoord_apply, spinAd_spinAd_star]

private theorem rotCPk_outer (hp : IsHelmProfile n k p) (s : 𝕊) {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (spinAd s (helmFundReflOf n k p (𝔢 ζ - Y)) * rotNormal D s ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (spinAd s (helmFundReflOf n k p (x - Y)) * (rotDirac s f x + k • f x)) =
        0 := by
  have h := realCPk_outer D k hp hY hU hsub (cliffordContDiffOn_spinAd (star s) hf)
  rw [rotCPk_of D k s h, map_zero]

private theorem cplx_add_smul (a b c d : ℛ) (k : ℝ) :
    cplx (a + k • b) (c + k • d) = cplx a c + (k : ℂ) • cplx b d := by
  rw [smul_cplx, cplx_add_cplx]
  simp

private theorem cCPk_inner (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ) *
        g (𝔢 ζ)) - hVol D (fun x => (1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) *
          (cDirac g x + (k : ℂ) • g x)) = g Y := by
  have h := cCP_of (P := fun f x => smoothDirac f x + k • f x) (realCPk_inner D k hp hY hU hsub hg.re)
    (realCPk_inner D k hp hY hU hsub hg.im)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  refine Eq.trans ?_ (h.trans (cplx_re_im _))
  congr 2
  funext x
  rw [cplx_add_smul, cDirac]
  conv_lhs => rw [eq_cplx (g x)]
  rfl

private theorem cCPk_outer (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ) *
        g (𝔢 ζ)) - hVol D (fun x => (1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) *
          (cDirac g x + (k : ℂ) • g x)) = 0 := by
  have h := cCP_of (P := fun f x => smoothDirac f x + k • f x) (realCPk_outer D k hp hY hU hsub hg.re)
    (realCPk_outer D k hp hY hU hsub hg.im)
  rw [map_zero] at h
  refine Eq.trans ?_ (h.trans (cplx_eq_zero_iff.2 ⟨rfl, rfl⟩))
  congr 2
  funext x
  rw [cplx_add_smul, cDirac]
  conv_lhs => rw [eq_cplx (g x)]
  rfl

private theorem cCPkJ_inner (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) *
        rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) -
      hVol D (fun x => (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y)) *
        (cDiracJ g x + (k : ℂ) • g x)) = g Y := by
  have h := cCP_of (P := fun f x => rotDirac (sJSpin n) f x + k • f x)
    (rotCPk_inner D k hp _ hY hU hsub hg.re) (rotCPk_inner D k hp _ hY hU hsub hg.im)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  refine Eq.trans ?_ (h.trans (cplx_re_im _))
  congr 2
  funext x
  rw [cplx_add_smul, cDiracJ]
  conv_lhs => rw [eq_cplx (g x)]
  rfl

private theorem cCPkJ_outer (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) *
        rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) -
      hVol D (fun x => (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y)) *
        (cDiracJ g x + (k : ℂ) • g x)) = 0 := by
  have h := cCP_of (P := fun f x => rotDirac (sJSpin n) f x + k • f x)
    (rotCPk_outer D k hp _ hY hU hsub hg.re) (rotCPk_outer D k hp _ hY hU hsub hg.im)
  rw [map_zero] at h
  refine Eq.trans ?_ (h.trans (cplx_eq_zero_iff.2 ⟨rfl, rfl⟩))
  congr 2
  funext x
  rw [cplx_add_smul, cDiracJ]
  conv_lhs => rw [eq_cplx (g x)]
  rfl

end BorelPompeiu

/-! ## Proposition 1 -/

section Proposition1

variable (D : SmoothDomain (n + 1 + n + 1)) {U : Set (EuclideanPoint (n + 1 + n + 1))} (k : ℝ)

variable (n) in
/-- **The Helmholtz Hermitean Cauchy integral** `C^K_Γ[G₁₂](Y) = ∫_{∂Γ} −𝓔_K(V − Z) dΣ G₁₂(X)`
[ABBDeSS12b, §4, p. 11] (the printed `𝓔_K(Z − V)` read as `−𝓔_K(V − Z)`, see the module
docstring), by its first row. -/
def helmMatrixCauchyOf (p : (ℝ → ℝ) × (ℝ → ℝ)) (g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) (Y : 𝔼) : 𝔸 × 𝔸 :=
  (hIntegral D fun ζ => (circMul (circMul (-helmKernelOf n k p (Y - 𝔢 ζ), -helmKernelStarOf n k p (Y - 𝔢 ζ))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).1,
    hIntegral D fun ζ => (circMul (circMul (-helmKernelOf n k p (Y - 𝔢 ζ), -helmKernelStarOf n k p (Y - 𝔢 ζ))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).2)

variable (n) in
/-- The first row of `𝒟^𝒦 G₁₂` [ABBDeSS12b, Definition 3]. -/
def helmDiracRow (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 × 𝔸 :=
  ((hDiracZ g₁ x + helmholtzK k • g₁ x) + (hDiracZDagger g₂ x - helmholtzKDagger k • g₂ x),
    (hDiracZDagger g₁ x - helmholtzKDagger k • g₁ x) + (hDiracZ g₂ x + helmholtzK k • g₂ x))

private theorem hDiracZ_add_helmholtzK (g : 𝔼 → 𝔸) (x : 𝔼) :
    hDiracZ g x + helmholtzK k • g x = (-(1 / 4 : ℂ)) • ((cDirac g x + (k : ℂ) • g x) -
      Complex.I • (cDiracJ g x + (k : ℂ) • g x)) := by
  simp only [hDiracZ, helmholtzK]
  match_scalars <;> ring

private theorem hDiracZDagger_sub_helmholtzKDagger (g : 𝔼 → 𝔸) (x : 𝔼) :
    hDiracZDagger g x - helmholtzKDagger k • g x = (1 / 4 : ℂ) • ((cDirac g x + (k : ℂ) • g x) +
      Complex.I • (cDiracJ g x + (k : ℂ) • g x)) := by
  simp only [hDiracZDagger, helmholtzKDagger]
  match_scalars <;> ring

/-- `ζ ↦ E'_k(ζ − Y)` is continuous on `∂Ω` for `Y ∉ ∂Ω`. -/
theorem continuousOn_coord_helmFundRefl_trace (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    ContinuousOn (fun ζ => 𝔈 (helmFundReflOf n k p (𝔢 ζ - Y))) D.boundary := by
  have h : ContinuousOn (fun y => 𝔈 (helmFundReflOf n k p (y - Y))) {y | y ≠ Y} :=
    (continuousOn_coord_helmFundRefl k hp).comp (continuous_sub_right Y).continuousOn
      fun y hy => sub_ne_zero.2 hy
  exact h.comp (𝔢).continuous.continuousOn fun _ hζ h' =>
    hY (h' ▸ (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)

private theorem cInt_helmKernel_surface (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (helmFundReflOf n k p (𝔢 ζ - Y) *
      cliffordNormal D ζ) * g (𝔢 ζ)) :=
  CCont.cInt_surface ((CCont.real (continuousOn_coord_mul
    (continuousOn_coord_helmFundRefl_trace D k hp hY) (continuousOn_coord_cliffordNormal D))).mul
      (hg.cCont_trace hsub))

private theorem cInt_helmKernelJ_surface (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) *
      rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) :=
  CCont.cInt_surface ((CCont.real (continuousOn_coord_mul
    (continuousOn_coord_spinAd _ (continuousOn_coord_helmFundRefl_trace D k hp hY))
      (continuousOn_coord_spinAd _ (continuousOn_coord_cliffordNormal D)))).mul
        (hg.cCont_trace hsub))

theorem integrableOn_helmFundRefl_mul (hp : IsHelmProfile n k p) (Y : 𝔼) (hsub : closure (domainInner D) ⊆ U)
    {F : 𝔼 → ℛ} (hF : ContinuousOn (fun x => 𝔈 (F x)) U) :
    IntegrableOn (fun x => 𝔈 (helmFundReflOf n k p (x - Y) * F x)) (domainInner D) := by
  obtain ⟨-, hl', hl⟩ := id hp
  have h := integrableOn_eigenKernel_sub_mul_domainInner (μ := -k) D (hp.neg)
    hl' hl Y hsub (F := F) hF
  refine (h.smul σₕ⁻¹).congr (.of_forall fun x => ?_)
  simp only [Pi.smul_apply, helmFundReflOf, smul_mul_assoc, map_smul]

theorem integrableOn_rotHelmFundRefl_mul (hp : IsHelmProfile n k p) (s : 𝕊) (Y : 𝔼) (hsub : closure (domainInner D) ⊆ U)
    {F : 𝔼 → ℛ} (hF : ContinuousOn (fun x => 𝔈 (F x)) U) :
    IntegrableOn (fun x => 𝔈 (spinAd s (helmFundReflOf n k p (x - Y)) * F x)) (domainInner D) := by
  have h := integrableOn_helmFundRefl_mul D k hp Y hsub (continuousOn_coord_spinAd (star s) hF)
  refine ((spinAdCoord s).toContinuousLinearMap.integrable_comp h).congr (.of_forall fun x => ?_)
  simp only [ContinuousLinearEquiv.coe_coe, spinAdCoord_apply, spinAd_mul, spinAd_spinAd_star]

private theorem cInt_helmKernel_vol (hp : IsHelmProfile n k p) {Y : 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt (volume.restrict (domainInner D))
      (fun x => (1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) * (cDirac g x + (k : ℂ) • g x)) := by
  have hc : ∀ f : 𝔼 → ℛ, CliffordContDiffOn 1 f U →
      ContinuousOn (fun x => 𝔈 (smoothDirac f x + k • f x)) U := fun f hf =>
    ((continuousOn_coord_smoothDirac hU hf).add ((hf.continuousOn).const_smul k)).congr
      fun x _ => by simp [cliffordCoordinates_apply]
  refine (cInt_cplx_of (integrableOn_helmFundRefl_mul D k hp Y hsub (hc _ hg.re))
    (integrableOn_helmFundRefl_mul D k hp Y hsub (hc _ hg.im))).congr fun x => ?_
  rw [one_tmul_mul_eq_cplx, cDirac]
  conv_rhs => rw [eq_cplx (g x)]
  rw [← cplx_add_smul, complexifyRe_cplx, complexifyIm_cplx]
  rfl

private theorem cInt_helmKernelJ_vol (hp : IsHelmProfile n k p) {Y : 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt (volume.restrict (domainInner D))
      (fun x => (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y)) *
        (cDiracJ g x + (k : ℂ) • g x)) := by
  have hc : ∀ f : 𝔼 → ℛ, CliffordContDiffOn 1 f U →
      ContinuousOn (fun x => 𝔈 (rotDirac (sJSpin n) f x + k • f x)) U := fun f hf =>
    ((continuousOn_coord_rotDirac (sJSpin n) hU hf).add ((hf.continuousOn).const_smul k)).congr
      fun x _ => by simp [cliffordCoordinates_apply]
  refine (cInt_cplx_of (integrableOn_rotHelmFundRefl_mul D k hp (sJSpin n) Y hsub (hc _ hg.re))
    (integrableOn_rotHelmFundRefl_mul D k hp (sJSpin n) Y hsub (hc _ hg.im))).congr fun x => ?_
  rw [one_tmul_mul_eq_cplx, cDiracJ]
  conv_rhs => rw [eq_cplx (g x)]
  rw [← cplx_add_smul, complexifyRe_cplx, complexifyIm_cplx]
  rfl

/-- The boundary integrand through `E'_k ν` and `E'|_k ν|`. -/
theorem helmMatrixIntegrand_eq (Y : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) (a b : 𝔸) :
    circMul (circMul (-helmKernelOf n k p (Y - 𝔢 ζ), -helmKernelStarOf n k p (Y - 𝔢 ζ))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (a, b) =
      ((hermConst n / 2) • (((1 : ℂ) ⊗ₜ (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ) * a -
          (1 : ℂ) ⊗ₜ (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ) * b) +
        ((1 : ℂ) ⊗ₜ (spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) * rotNormal D (sJSpin n) ζ) * a +
          (1 : ℂ) ⊗ₜ (spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) *
            rotNormal D (sJSpin n) ζ) * b)),
       (hermConst n / 2) • (-((1 : ℂ) ⊗ₜ (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ) * a -
          (1 : ℂ) ⊗ₜ (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ) * b) +
        ((1 : ℂ) ⊗ₜ (spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) * rotNormal D (sJSpin n) ζ) * a +
          (1 : ℂ) ⊗ₜ (spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) *
            rotNormal D (sJSpin n) ζ) * b))) := by
  rw [(neg_helmKernelOf_sub k Y (𝔢 ζ)).1, (neg_helmKernelOf_sub k Y (𝔢 ζ)).2, hermSurface,
    hermSurfaceDagger, hermKernel_entry]
  have hc : (-2 * (-(1 / 4 : ℂ) * hermConst n)) = hermConst n / 2 := by ring
  rw [hc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_sub, mul_add]

/-- The volume integrand through `E'_k (∂_X + k)` and `E'|_k (∂_{X|} + k)`. -/
private theorem helmVolIntegrand_eq (Y : 𝔼) (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x)) (helmDiracRow n k g₁ g₂ x) =
      ((1 / 2 : ℂ) • (((1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) * (cDirac g₁ x + (k : ℂ) • g₁ x) -
          (1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) * (cDirac g₂ x + (k : ℂ) • g₂ x)) +
        ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y)) * (cDiracJ g₁ x + (k : ℂ) • g₁ x) +
          (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y)) *
            (cDiracJ g₂ x + (k : ℂ) • g₂ x))),
       (1 / 2 : ℂ) • (-((1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) * (cDirac g₁ x + (k : ℂ) • g₁ x) -
          (1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) * (cDirac g₂ x + (k : ℂ) • g₂ x)) +
        ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y)) * (cDiracJ g₁ x + (k : ℂ) • g₁ x) +
          (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y)) *
            (cDiracJ g₂ x + (k : ℂ) • g₂ x)))) := by
  rw [(neg_helmKernelOf_sub k Y x).1, (neg_helmKernelOf_sub k Y x).2, helmDiracRow,
    hDiracZ_add_helmholtzK, hDiracZ_add_helmholtzK, hDiracZDagger_sub_helmholtzKDagger,
    hDiracZDagger_sub_helmholtzKDagger, hermKernel_vol_entry]

private theorem helmCauchyPompeiu_core (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∉ domainBoundary D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) {c : ℂ}
    (hc : ∀ {g : 𝔼 → 𝔸}, PartsContDiffOn g U →
      hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (helmFundReflOf n k p (𝔢 ζ - Y) * cliffordNormal D ζ) *
        g (𝔢 ζ)) - hVol D (fun x => (1 : ℂ) ⊗ₜ helmFundReflOf n k p (x - Y) *
          (cDirac g x + (k : ℂ) • g x)) = c • g Y ∧
      hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (spinAd (sJSpin n) (helmFundReflOf n k p (𝔢 ζ - Y)) *
        rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) -
          hVol D (fun x => (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundReflOf n k p (x - Y)) *
            (cDiracJ g x + (k : ℂ) • g x)) = c • g Y) :
    helmMatrixCauchyOf n D k p (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) =
      (hermConst n • c • g₁ Y, hermConst n • c • g₂ Y) := by
  obtain ⟨h₁, h₃⟩ := hc hg₁
  obtain ⟨h₂, h₄⟩ := hc hg₂
  have sA₁ := cInt_helmKernel_surface D k hp hY hsub hg₁
  have sA₂ := cInt_helmKernel_surface D k hp hY hsub hg₂
  have sB₁ := cInt_helmKernelJ_surface D k hp hY hsub hg₁
  have sB₂ := cInt_helmKernelJ_surface D k hp hY hsub hg₂
  have vA₁ := cInt_helmKernel_vol D k hp (Y := Y) hU hsub hg₁
  have vA₂ := cInt_helmKernel_vol D k hp (Y := Y) hU hsub hg₂
  have vB₁ := cInt_helmKernelJ_vol D k hp (Y := Y) hU hsub hg₁
  have vB₂ := cInt_helmKernelJ_vol D k hp (Y := Y) hU hsub hg₂
  simp only [helmMatrixCauchyOf, helmMatrixIntegrand_eq, helmVolIntegrand_eq, Prod.mk_sub_mk,
    Prod.mk.injEq]
  simp only [hVolW, hVol, hIntegral_eq_cInt] at h₁ h₂ h₃ h₄ ⊢
  rw [cInt_smul _ ((sA₁.sub sA₂).add (sB₁.add sB₂)), cInt_add (sA₁.sub sA₂) (sB₁.add sB₂),
    cInt_sub sA₁ sA₂, cInt_add sB₁ sB₂, cInt_smul _ ((sA₁.sub sA₂).neg.add (sB₁.add sB₂)),
    cInt_add (sA₁.sub sA₂).neg (sB₁.add sB₂), cInt_neg, cInt_sub sA₁ sA₂, cInt_add sB₁ sB₂,
    cInt_smul _ ((vA₁.sub vA₂).add (vB₁.add vB₂)), cInt_add (vA₁.sub vA₂) (vB₁.add vB₂),
    cInt_sub vA₁ vA₂, cInt_add vB₁ vB₂, cInt_smul _ ((vA₁.sub vA₂).neg.add (vB₁.add vB₂)),
    cInt_add (vA₁.sub vA₂).neg (vB₁.add vB₂), cInt_neg, cInt_sub vA₁ vA₂, cInt_add vB₁ vB₂]
  constructor
  · linear_combination (norm := module) (hermConst n / 2) • h₁ - (hermConst n / 2) • h₂ +
      (hermConst n / 2) • h₃ + (hermConst n / 2) • h₄
  · linear_combination (norm := module) -(hermConst n / 2) • h₁ + (hermConst n / 2) • h₂ +
      (hermConst n / 2) • h₃ + (hermConst n / 2) • h₄

/-- The boundary integrand of `C^K_Γ` is integrable, both rows, for `Y ∉ ∂Ω`. -/
theorem cInt_helmMatrixIntegrandOf (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    CInt D.surfaceMeasure (fun ζ => (circMul (circMul (-helmKernelOf n k p (Y - 𝔢 ζ),
      -helmKernelStarOf n k p (Y - 𝔢 ζ)) (hermSurface D ζ, -hermSurfaceDagger D ζ))
        (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).1) ∧
    CInt D.surfaceMeasure (fun ζ => (circMul (circMul (-helmKernelOf n k p (Y - 𝔢 ζ),
      -helmKernelStarOf n k p (Y - 𝔢 ζ)) (hermSurface D ζ, -hermSurfaceDagger D ζ))
        (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).2) := by
  have sA₁ := cInt_helmKernel_surface D k hp hY hsub hg₁
  have sA₂ := cInt_helmKernel_surface D k hp hY hsub hg₂
  have sB₁ := cInt_helmKernelJ_surface D k hp hY hsub hg₁
  have sB₂ := cInt_helmKernelJ_surface D k hp hY hsub hg₂
  simp only [helmMatrixIntegrand_eq]
  exact ⟨((sA₁.sub sA₂).add (sB₁.add sB₂)).smul _, ((sA₁.sub sA₂).neg.add (sB₁.add sB₂)).smul _⟩

/-- The volume integrand of `T^K_Ω[𝒟^𝒦 G₁₂]` is integrable, both rows. -/
theorem cInt_helmVolIntegrandOf (hp : IsHelmProfile n k p) (Y : 𝔼) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    CInt (volume.restrict (domainInner D)) (fun x => (circMul (-helmKernelOf n k p (Y - x),
      -helmKernelStarOf n k p (Y - x)) (helmDiracRow n k g₁ g₂ x)).1) ∧
    CInt (volume.restrict (domainInner D)) (fun x => (circMul (-helmKernelOf n k p (Y - x),
      -helmKernelStarOf n k p (Y - x)) (helmDiracRow n k g₁ g₂ x)).2) := by
  have vA₁ := cInt_helmKernel_vol D k hp (Y := Y) hU hsub hg₁
  have vA₂ := cInt_helmKernel_vol D k hp (Y := Y) hU hsub hg₂
  have vB₁ := cInt_helmKernelJ_vol D k hp (Y := Y) hU hsub hg₁
  have vB₂ := cInt_helmKernelJ_vol D k hp (Y := Y) hU hsub hg₂
  simp only [helmVolIntegrand_eq]
  exact ⟨((vA₁.sub vA₂).add (vB₁.add vB₂)).smul _, ((vA₁.sub vA₂).neg.add (vB₁.add vB₂)).smul _⟩

/-- **[ABBDeSS12b, Proposition 1] (Borel–Pompeiu), `Y ∈ Ω⁺`**: for `g₁`, `g₂` of class `C¹` near
`closure Ω⁺`, `C^K_Γ[G₁₂](Y) + T^K_Ω[𝒟^𝒦 G₁₂](Y) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`, with
`T^K_Ω[F₁₂](Y) = −∫_Ω −𝓔_K(V − Z) F₁₂ dW`, on first rows. -/
theorem helmCauchyPompeiuOf_inner (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    helmMatrixCauchyOf n D k p (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  have h := helmCauchyPompeiu_core D k hp (notMem_domainBoundary_of_mem_domainInner D hY) hU hsub
    hg₁ hg₂ (c := 1) fun hg =>
      ⟨(cCPk_inner D k hp hY hU hsub hg).trans (one_smul ℂ _).symm,
        (cCPkJ_inner D k hp hY hU hsub hg).trans (one_smul ℂ _).symm⟩
  simpa only [one_smul] using h

/-- **[ABBDeSS12b, Proposition 1], `Y ∈ Ω⁻`**: the same sum is `0`. -/
theorem helmCauchyPompeiuOf_outer (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    helmMatrixCauchyOf n D k p (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) = 0 := by
  have h := helmCauchyPompeiu_core D k hp (notMem_domainBoundary_of_mem_domainOuter D hY) hU hsub
    hg₁ hg₂ (c := 0) fun hg =>
      ⟨(cCPk_outer D k hp hY hU hsub hg).trans (zero_smul ℂ _).symm,
        (cCPkJ_outer D k hp hY hU hsub hg).trans (zero_smul ℂ _).symm⟩
  simpa only [zero_smul, smul_zero, Prod.mk_zero_zero] using h

private theorem hVolW_helmVol_eq_zero {Y : 𝔼} {g₁ g₂ : 𝔼 → 𝔸}
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    (hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
        (helmDiracRow n k g₁ g₂ x)).1),
      hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
        (helmDiracRow n k g₁ g₂ x)).2)) = 0 := by
  have hrow : ∀ x ∈ domainInner D, helmDiracRow n k g₁ g₂ x = 0 := fun x hx => by
    have h := hmon x hx
    simp only [IsHelmholtzHMonogenicAt] at h
    simp [helmDiracRow, h.1, h.2]
  rw [Prod.mk_eq_zero]
  constructor <;> exact hVolW_eq_zero (D := D) fun x hx => by simp [hrow x hx, circMul]

/-- **[ABBDeSS12b, Proposition 2] (Cauchy formula), `Y ∈ Ω⁺`**: for `G₁₂` of class `C¹` near
`closure Ω⁺` and Helmholtz H-monogenic in `Ω⁺`,
`C^K_Γ[G₁₂](Y) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`. -/
theorem helmMatrixCauchyOf_eq_of_isHelmholtzHMonogenicAt (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainInner D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    helmMatrixCauchyOf n D k p (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  have h := helmCauchyPompeiuOf_inner D k hp hY hU hsub hg₁ hg₂
  rwa [hVolW_helmVol_eq_zero D k hmon, sub_zero] at h

/-- **[ABBDeSS12b, Proposition 2], `Y ∈ Ω⁻`**: `C^K_Γ[G₁₂](Y) = 0`. -/
theorem helmMatrixCauchyOf_eq_zero_of_isHelmholtzHMonogenicAt (hp : IsHelmProfile n k p) {Y : 𝔼} (hY : Y ∈ domainOuter D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    helmMatrixCauchyOf n D k p (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y = 0 := by
  have h := helmCauchyPompeiuOf_outer D k hp hY hU hsub hg₁ hg₂
  rwa [hVolW_helmVol_eq_zero D k hmon, sub_zero] at h

end Proposition1

/-! ## Proposition 3 -/

section Proposition3

variable (k : ℝ)

variable (n) in
/-- **The Teodorescu transform of `∂_X + k`** on real parts: `T_k[f](Y) = ∫_Ω E_k(Y − X) f(X) dV`. -/
def helmEuclidTeodOf (p : (ℝ → ℝ) × (ℝ → ℝ)) (Ω : Set 𝔼) (f : 𝔼 → ℛ) (Y : 𝔼) : ℛ :=
  (𝔈).symm (eigenTransform k p.1 p.2
    (Ω.indicator fun y => σₕ⁻¹ • f y) Y)

variable (n) in
/-- **Its rotation** `T|_k[f] = s T_k[s̄ f s] s̄`, the Teodorescu transform of `∂_{X|} + k` for
`s = s_J`. -/
def helmEuclidTeodRotOf (p : (ℝ → ℝ) × (ℝ → ℝ)) (s : 𝕊) (Ω : Set 𝔼) (f : 𝔼 → ℛ) (Y : 𝔼) : ℛ :=
  spinAd s (helmEuclidTeodOf n k p Ω (fun y => spinAd (star s) (f y)) Y)

/-- **`(∂_X + k) T_k[f] = 𝟏_Ω f`** in `Ω` and off `closure Ω`, for `f` of class `C¹` on a bounded
open `Ω` and bounded there. -/
private theorem helmEuclidTeod_spec (hp : IsHelmProfile n k p) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f Ω) {M : ℝ}
    (hfM : ∀ y ∈ Ω, ‖𝔈 (f y)‖ ≤ M) {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω ∨ x₀ ∉ closure Ω) :
    DifferentiableAt ℝ (cliffordCoordinates (helmEuclidTeodOf n k p Ω f)) x₀ ∧
      smoothDirac (helmEuclidTeodOf n k p Ω f) x₀ + k • helmEuclidTeodOf n k p Ω f x₀ = Ω.indicator f x₀ := by
  obtain ⟨hd, hl', hl⟩ := id hp
  have hσ := sphereMeasure_real_univ_ne_zero (n := n)
  have hu : CliffordContDiffOn 1 (fun y => σₕ⁻¹ • f y) Ω := by
    unfold CliffordContDiffOn at hf ⊢
    have e : cliffordCoordinates (fun y => σₕ⁻¹ • f y) = fun y => σₕ⁻¹ • cliffordCoordinates f y :=
      funext fun y => by simp [cliffordCoordinates_apply, map_smul]
    rw [e]; exact hf.const_smul _
  obtain ⟨h1, h2⟩ := eigenTeodorescu_spec (n := n + 1 + n) (ν := k) hd hl' hl hΩ hΩL hu
    (M := |σₕ⁻¹| * M) (fun y hy => by
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hfM y hy) (abs_nonneg _)) hx₀
  have e : cliffordCoordinates (helmEuclidTeodOf n k p Ω f) =
      eigenTransform k p.1 p.2 (Ω.indicator fun y => σₕ⁻¹ • f y) :=
    funext fun y => by simp [helmEuclidTeodOf, cliffordCoordinates_apply]
  refine ⟨e ▸ h1, ?_⟩
  have h2' : smoothDirac (helmEuclidTeodOf n k p Ω f) x₀ =
      -k • helmEuclidTeodOf n k p Ω f x₀ + σₕ • Ω.indicator (fun y => σₕ⁻¹ • f y) x₀ := h2
  have hind : Ω.indicator (fun y => σₕ⁻¹ • f y) x₀ = σₕ⁻¹ • Ω.indicator f x₀ := by
    by_cases h : x₀ ∈ Ω <;> simp [h]
  rw [h2', hind, smul_smul, mul_inv_cancel₀ hσ, one_smul, neg_smul]
  abel

private theorem helmEuclidTeodRot_spec (hp : IsHelmProfile n k p) (s : 𝕊) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f Ω) {M : ℝ}
    (hfM : ∀ y ∈ Ω, ‖𝔈 (f y)‖ ≤ M) {x₀ : 𝔼} (hx₀ : x₀ ∈ Ω ∨ x₀ ∉ closure Ω) :
    DifferentiableAt ℝ (cliffordCoordinates (helmEuclidTeodRotOf n k p s Ω f)) x₀ ∧
      rotDirac s (helmEuclidTeodRotOf n k p s Ω f) x₀ + k • helmEuclidTeodRotOf n k p s Ω f x₀ =
        Ω.indicator f x₀ := by
  obtain ⟨h1, h2⟩ := helmEuclidTeod_spec k hp hΩ hΩL (cliffordContDiffOn_spinAd (star s) hf)
    (M := ‖(spinAdCoord (star s)).toContinuousLinearMap‖ * M)
    (fun y hy => by
      rw [← spinAdCoord_apply]
      exact ((spinAdCoord (star s)).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hfM y hy) (norm_nonneg _))) hx₀
  refine ⟨?_, ?_⟩
  · have e : cliffordCoordinates (helmEuclidTeodRotOf n k p s Ω f) =
        fun y => spinAdCoord s (cliffordCoordinates
          (helmEuclidTeodOf n k p Ω fun y => spinAd (star s) (f y)) y) :=
      cliffordCoordinates_spinAd s _
    rw [e]
    exact (spinAdCoord s).differentiableAt.comp x₀ h1
  · have e : (fun y => spinAd (star s) (helmEuclidTeodRotOf n k p s Ω f y)) =
        helmEuclidTeodOf n k p Ω fun y => spinAd (star s) (f y) := funext fun y => by
      simp [helmEuclidTeodRotOf, spinAd_star_spinAd]
    rw [rotDirac, e, helmEuclidTeodRotOf, ← map_smul, ← map_add, h2]
    by_cases h : x₀ ∈ Ω
    · simp [h, spinAd_spinAd_star]
    · simp [h]

variable (n) in
/-- `T_k` on `ℂ_{2n}`-valued functions, on the parts. -/
def helmTeodCOf (p : (ℝ → ℝ) × (ℝ → ℝ)) (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 :=
  cplx (helmEuclidTeodOf n k p Ω (reF u) Y) (helmEuclidTeodOf n k p Ω (imF u) Y)

variable (n) in
/-- `T|_k` on `ℂ_{2n}`-valued functions, on the parts. -/
def helmTeodCJOf (p : (ℝ → ℝ) × (ℝ → ℝ)) (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 :=
  cplx (helmEuclidTeodRotOf n k p (sJSpin n) Ω (reF u) Y) (helmEuclidTeodRotOf n k p (sJSpin n) Ω (imF u) Y)

/-- The bounded `ℂ_{2n}`-valued data: both parts bounded by `M` on `Ω`. -/
def PartsBoundedOn (u : 𝔼 → 𝔸) (Ω : Set 𝔼) (M : ℝ) : Prop :=
  ∀ y ∈ Ω, ‖𝔈 (reF u y)‖ ≤ M ∧ ‖𝔈 (imF u y)‖ ≤ M

private theorem cplx_indicator (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) :
    cplx (Ω.indicator (reF u) x) (Ω.indicator (imF u) x) = Ω.indicator u x := by
  by_cases h : x ∈ Ω
  · simp only [indicator_of_mem h]; exact cplx_re_im _
  · simp only [indicator_of_notMem h]; exact cplx_eq_zero_iff.2 ⟨rfl, rfl⟩

private theorem helmTeodC_spec (hp : IsHelmProfile n k p) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ} (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L)
    {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω) {M : ℝ} (huM : PartsBoundedOn u Ω M) {x₀ : 𝔼}
    (hx₀ : x₀ ∈ Ω ∨ x₀ ∉ closure Ω) :
    PartsDifferentiableAt (helmTeodCOf n k p Ω u) x₀ ∧
      cDirac (helmTeodCOf n k p Ω u) x₀ + (k : ℂ) • helmTeodCOf n k p Ω u x₀ = Ω.indicator u x₀ := by
  obtain ⟨d₁, h₁⟩ := helmEuclidTeod_spec k hp hΩ hΩL hu.re (fun y hy => (huM y hy).1) hx₀
  obtain ⟨d₂, h₂⟩ := helmEuclidTeod_spec k hp hΩ hΩL hu.im (fun y hy => (huM y hy).2) hx₀
  have hre : reF (helmTeodCOf n k p Ω u) = helmEuclidTeodOf n k p Ω (reF u) :=
    funext fun y => complexifyRe_cplx _ _
  have him : imF (helmTeodCOf n k p Ω u) = helmEuclidTeodOf n k p Ω (imF u) :=
    funext fun y => complexifyIm_cplx _ _
  refine ⟨⟨hre ▸ d₁, him ▸ d₂⟩, ?_⟩
  rw [cDirac, hre, him, helmTeodCOf, ← cplx_add_smul, h₁, h₂, cplx_indicator]

private theorem helmTeodCJ_spec (hp : IsHelmProfile n k p) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ} (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L)
    {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω) {M : ℝ} (huM : PartsBoundedOn u Ω M) {x₀ : 𝔼}
    (hx₀ : x₀ ∈ Ω ∨ x₀ ∉ closure Ω) :
    PartsDifferentiableAt (helmTeodCJOf n k p Ω u) x₀ ∧
      cDiracJ (helmTeodCJOf n k p Ω u) x₀ + (k : ℂ) • helmTeodCJOf n k p Ω u x₀ = Ω.indicator u x₀ := by
  obtain ⟨d₁, h₁⟩ := helmEuclidTeodRot_spec k hp (sJSpin n) hΩ hΩL hu.re (fun y hy => (huM y hy).1) hx₀
  obtain ⟨d₂, h₂⟩ := helmEuclidTeodRot_spec k hp (sJSpin n) hΩ hΩL hu.im (fun y hy => (huM y hy).2) hx₀
  have hre : reF (helmTeodCJOf n k p Ω u) = helmEuclidTeodRotOf n k p (sJSpin n) Ω (reF u) :=
    funext fun y => complexifyRe_cplx _ _
  have him : imF (helmTeodCJOf n k p Ω u) = helmEuclidTeodRotOf n k p (sJSpin n) Ω (imF u) :=
    funext fun y => complexifyIm_cplx _ _
  refine ⟨⟨hre ▸ d₁, him ▸ d₂⟩, ?_⟩
  rw [cDiracJ, hre, him, helmTeodCJOf, ← cplx_add_smul, h₁, h₂, cplx_indicator]

variable (n) in
/-- `𝒯^{(1)}_K = (−1)^{n(n+1)/2}(2i)ⁿ(−T_k − iT|_k)`. -/
def helmTeod₁Of (p : (ℝ → ℝ) × (ℝ → ℝ)) (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  hermConst n • (-helmTeodCOf n k p Ω u x - Complex.I • helmTeodCJOf n k p Ω u x)

variable (n) in
/-- `𝒯^{(2)}_K = (−1)^{n(n+1)/2}(2i)ⁿ(T_k − iT|_k)`. -/
def helmTeod₂Of (p : (ℝ → ℝ) × (ℝ → ℝ)) (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  hermConst n • (helmTeodCOf n k p Ω u x - Complex.I • helmTeodCJOf n k p Ω u x)

variable (n) in
/-- **The Helmholtz matrix Teodorescu transform** `T^K_Ω[G₁₂]` [ABBDeSS12b, §4, p. 11], on first
rows: `(𝒯^{(1)}_K g₁ + 𝒯^{(2)}_K g₂, 𝒯^{(2)}_K g₁ + 𝒯^{(1)}_K g₂)`, i.e. the integral
`−∫_Ω −𝓔_K(V − Z) G₁₂ dW = ∫_Ω 𝓔_K(V − Z) G₁₂ dW`. -/
def helmMatTeodOf (p : (ℝ → ℝ) × (ℝ → ℝ)) (Ω : Set 𝔼) (g₁ g₂ : 𝔼 → 𝔸) : (𝔼 → 𝔸) × (𝔼 → 𝔸) :=
  (fun x => helmTeod₁Of n k p Ω g₁ x + helmTeod₂Of n k p Ω g₂ x,
    fun x => helmTeod₂Of n k p Ω g₁ x + helmTeod₁Of n k p Ω g₂ x)

private theorem helmTeod₁_eq_smul_add (Ω : Set 𝔼) (u : 𝔼 → 𝔸) : helmTeod₁Of n k p Ω u =
    fun x => (-hermConst n) • helmTeodCOf n k p Ω u x +
      (-(hermConst n * Complex.I)) • helmTeodCJOf n k p Ω u x := by
  funext x; simp only [helmTeod₁Of]; module

private theorem helmTeod₂_eq_smul_add (Ω : Set 𝔼) (u : 𝔼 → 𝔸) : helmTeod₂Of n k p Ω u =
    fun x => hermConst n • helmTeodCOf n k p Ω u x +
      (-(hermConst n * Complex.I)) • helmTeodCJOf n k p Ω u x := by
  funext x; simp only [helmTeod₂Of]; module

private theorem helmTeod_spec (hp : IsHelmProfile n k p) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ} (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L)
    {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω) {M : ℝ} (huM : PartsBoundedOn u Ω M) {x₀ : 𝔼}
    (hx₀ : x₀ ∈ Ω ∨ x₀ ∉ closure Ω) :
    PartsDifferentiableAt (helmTeod₁Of n k p Ω u) x₀ ∧ PartsDifferentiableAt (helmTeod₂Of n k p Ω u) x₀ ∧
    (hDiracZ (helmTeod₁Of n k p Ω u) x₀ + helmholtzK k • helmTeod₁Of n k p Ω u x₀) +
        (hDiracZDagger (helmTeod₂Of n k p Ω u) x₀ - helmholtzKDagger k • helmTeod₂Of n k p Ω u x₀) =
      hermConst n • Ω.indicator u x₀ ∧
    (hDiracZDagger (helmTeod₁Of n k p Ω u) x₀ - helmholtzKDagger k • helmTeod₁Of n k p Ω u x₀) +
        (hDiracZ (helmTeod₂Of n k p Ω u) x₀ + helmholtzK k • helmTeod₂Of n k p Ω u x₀) = 0 := by
  obtain ⟨hd, hT⟩ := helmTeodC_spec k hp hΩ hΩL hu huM hx₀
  obtain ⟨hdJ, hTJ⟩ := helmTeodCJ_spec k hp hΩ hΩL hu huM hx₀
  refine ⟨?_, ?_, ?_⟩
  · rw [helmTeod₁_eq_smul_add]; exact hd.smul_add hdJ _ _
  · rw [helmTeod₂_eq_smul_add]; exact hd.smul_add hdJ _ _
  have e₁ := eq_sub_of_add_eq hT
  have e₂ := eq_sub_of_add_eq hTJ
  simp only [hDiracZ_add_helmholtzK, hDiracZDagger_sub_helmholtzKDagger, helmTeod₁_eq_smul_add,
    helmTeod₂_eq_smul_add, cDirac_smul_add hd hdJ, cDiracJ_smul_add hd hdJ, e₁, e₂]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- **[ABBDeSS12b, Proposition 3]**: for `G₁₂` of class `C¹` on a bounded open `Ω` and bounded
there, `𝒟^𝒦 T^K_Ω[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω`, on first rows. -/
theorem helmMatTeodOf_spec (hp : IsHelmProfile n k p) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) {x : 𝔼} (hx : x ∈ Ω ∨ x ∉ closure Ω) :
    helmDiracRow n k (helmMatTeodOf n k p Ω g₁ g₂).1 (helmMatTeodOf n k p Ω g₁ g₂).2 x =
      (hermConst n • Ω.indicator g₁ x, hermConst n • Ω.indicator g₂ x) := by
  obtain ⟨d₁₁, d₂₁, a₁, b₁⟩ := helmTeod_spec k hp hΩ hΩL hg₁ hM₁ hx
  obtain ⟨d₁₂, d₂₂, a₂, b₂⟩ := helmTeod_spec k hp hΩ hΩL hg₂ hM₂ hx
  simp only [helmDiracRow, helmMatTeodOf]
  rw [hDiracZ_add d₁₁ d₂₂, hDiracZDagger_add d₂₁ d₁₂, hDiracZDagger_add d₁₁ d₂₂,
    hDiracZ_add d₂₁ d₁₂, Prod.mk.injEq]
  constructor
  · rw [← add_zero (hermConst n • Ω.indicator g₁ x), ← a₁, ← b₂]
    simp only [smul_add]; abel
  · rw [← zero_add (hermConst n • Ω.indicator g₂ x), ← b₁, ← a₂]
    simp only [smul_add]; abel

/-- The rows of `T^K_Ω[G₁₂]` are differentiable in `Ω` and off `closure Ω`. -/
theorem partsDifferentiableAt_helmMatTeodOf (hp : IsHelmProfile n k p) {Ω : Set 𝔼}
    (hΩ : IsOpen Ω) {L : ℝ} (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ Ω) (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ}
    (hM₁ : PartsBoundedOn g₁ Ω M) (hM₂ : PartsBoundedOn g₂ Ω M) {x : 𝔼}
    (hx : x ∈ Ω ∨ x ∉ closure Ω) :
    PartsDifferentiableAt (helmMatTeodOf n k p Ω g₁ g₂).1 x ∧
      PartsDifferentiableAt (helmMatTeodOf n k p Ω g₁ g₂).2 x := by
  obtain ⟨d₁₁, d₂₁, -⟩ := helmTeod_spec k hp hΩ hΩL hg₁ hM₁ hx
  obtain ⟨d₁₂, d₂₂, -⟩ := helmTeod_spec k hp hΩ hΩL hg₂ hM₂ hx
  have h₁ := d₁₁.smul_add d₂₂ 1 1
  have h₂ := d₂₁.smul_add d₁₂ 1 1
  simp only [one_smul] at h₁ h₂
  exact ⟨h₁, h₂⟩

end Proposition3

/-! ## The chosen profile `helmRadial` -/

section Chosen

variable (D : SmoothDomain (n + 1 + n + 1)) {U : Set (EuclideanPoint (n + 1 + n + 1))} (k : ℝ)

variable (n) in
/-- **`E_k = −(∂_X − k)θ_k`**, `θ_k = −g(|X|)/σ`: `E_k(X) = σ⁻¹((g'(r)/r) X − k g(r))`, the
fundamental solution of `∂_X + k` [ABBDeSS12b, §4, p. 9], for the chosen profile `helmRadial`. -/
def helmFund (x : 𝔼) : ℛ := helmFundOf n k (helmRadial n k) x

variable (n) in
/-- `E'_k(X) = −E_k(−X)`, the kernel of the Borel–Pompeiu formula of `∂_X + k`. -/
def helmFundRefl (x : 𝔼) : ℛ := helmFundReflOf n k (helmRadial n k) x

variable (n) in
/-- **`𝓔_K = −(E_k + iE|_k)`** [ABBDeSS12b, §4, p. 10], `E|_k = s_J E_k s̄_J`. -/
def helmKernel (x : 𝔼) : 𝔸 := helmKernelOf n k (helmRadial n k) x

variable (n) in
/-- **`𝓔*_K = E_k − iE|_k`**. -/
def helmKernelStar (x : 𝔼) : 𝔸 := helmKernelStarOf n k (helmRadial n k) x

/-- **The kernel of the operators**: `−𝓔_K(V − Z) = −(E'_k + iE'|_k)(Z − V)` and
`−𝓔*_K(V − Z) = (E'_k − iE'|_k)(Z − V)`. -/
theorem neg_helmKernel_sub (Y x : 𝔼) :
    -helmKernel n k (Y - x) = -((1 : ℂ) ⊗ₜ helmFundRefl n k (x - Y) +
        Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundRefl n k (x - Y)))) ∧
      -helmKernelStar n k (Y - x) = (1 : ℂ) ⊗ₜ helmFundRefl n k (x - Y) -
        Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundRefl n k (x - Y))) :=
  neg_helmKernelOf_sub k Y x

variable (n) in
/-- **The Helmholtz Hermitean Cauchy integral** `C^K_Γ[G₁₂](Y) = ∫_{∂Γ} −𝓔_K(V − Z) dΣ G₁₂(X)`
[ABBDeSS12b, §4, p. 11], for the chosen profile, by its first row. -/
def helmMatrixCauchy (g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) (Y : 𝔼) : 𝔸 × 𝔸 :=
  helmMatrixCauchyOf n D k (helmRadial n k) g₁ g₂ Y

/-- **[ABBDeSS12b, Proposition 1] (Borel–Pompeiu), `Y ∈ Ω⁺`**, for the chosen profile. -/
theorem helmCauchyPompeiu_inner {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    helmMatrixCauchy n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernel n k (Y - x), -helmKernelStar n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernel n k (Y - x), -helmKernelStar n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) :=
  helmCauchyPompeiuOf_inner D k (isHelmProfile_helmRadial k) hY hU hsub hg₁ hg₂

/-- **[ABBDeSS12b, Proposition 1], `Y ∈ Ω⁻`**, for the chosen profile. -/
theorem helmCauchyPompeiu_outer {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    helmMatrixCauchy n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernel n k (Y - x), -helmKernelStar n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernel n k (Y - x), -helmKernelStar n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) = 0 :=
  helmCauchyPompeiuOf_outer D k (isHelmProfile_helmRadial k) hY hU hsub hg₁ hg₂

/-- **[ABBDeSS12b, Proposition 2] (Cauchy formula), `Y ∈ Ω⁺`**, for the chosen profile. -/
theorem helmMatrixCauchy_eq_of_isHelmholtzHMonogenicAt {Y : 𝔼} (hY : Y ∈ domainInner D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    helmMatrixCauchy n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) :=
  helmMatrixCauchyOf_eq_of_isHelmholtzHMonogenicAt D k (isHelmProfile_helmRadial k) hY hU hsub
    hg₁ hg₂ hmon

/-- **[ABBDeSS12b, Proposition 2], `Y ∈ Ω⁻`**, for the chosen profile. -/
theorem helmMatrixCauchy_eq_zero_of_isHelmholtzHMonogenicAt {Y : 𝔼} (hY : Y ∈ domainOuter D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    helmMatrixCauchy n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y = 0 :=
  helmMatrixCauchyOf_eq_zero_of_isHelmholtzHMonogenicAt D k (isHelmProfile_helmRadial k) hY hU
    hsub hg₁ hg₂ hmon

variable (n) in
/-- **The Teodorescu transform of `∂_X + k`** on real parts, for the chosen profile. -/
def helmEuclidTeod (Ω : Set 𝔼) (f : 𝔼 → ℛ) (Y : 𝔼) : ℛ :=
  helmEuclidTeodOf n k (helmRadial n k) Ω f Y

variable (n) in
/-- **Its rotation** `T|_k[f] = s T_k[s̄ f s] s̄`, for the chosen profile. -/
def helmEuclidTeodRot (s : 𝕊) (Ω : Set 𝔼) (f : 𝔼 → ℛ) (Y : 𝔼) : ℛ :=
  helmEuclidTeodRotOf n k (helmRadial n k) s Ω f Y

variable (n) in
/-- `T_k` on `ℂ_{2n}`-valued functions, for the chosen profile. -/
def helmTeodC (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 := helmTeodCOf n k (helmRadial n k) Ω u Y

variable (n) in
/-- `T|_k` on `ℂ_{2n}`-valued functions, for the chosen profile. -/
def helmTeodCJ (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 := helmTeodCJOf n k (helmRadial n k) Ω u Y

variable (n) in
/-- `𝒯^{(1)}_K`, for the chosen profile. -/
def helmTeod₁ (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := helmTeod₁Of n k (helmRadial n k) Ω u x

variable (n) in
/-- `𝒯^{(2)}_K`, for the chosen profile. -/
def helmTeod₂ (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := helmTeod₂Of n k (helmRadial n k) Ω u x

variable (n) in
/-- **The Helmholtz matrix Teodorescu transform** `T^K_Ω[G₁₂]` [ABBDeSS12b, §4, p. 11], for the
chosen profile, on first rows. -/
def helmMatTeod (Ω : Set 𝔼) (g₁ g₂ : 𝔼 → 𝔸) : (𝔼 → 𝔸) × (𝔼 → 𝔸) :=
  helmMatTeodOf n k (helmRadial n k) Ω g₁ g₂

/-- **[ABBDeSS12b, Proposition 3]**, for the chosen profile. -/
theorem helmMatTeod_spec {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) {x : 𝔼} (hx : x ∈ Ω ∨ x ∉ closure Ω) :
    helmDiracRow n k (helmMatTeod n k Ω g₁ g₂).1 (helmMatTeod n k Ω g₁ g₂).2 x =
      (hermConst n • Ω.indicator g₁ x, hermConst n • Ω.indicator g₂ x) :=
  helmMatTeodOf_spec k (isHelmProfile_helmRadial k) hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx

end Chosen

end CliffordAnalysis
