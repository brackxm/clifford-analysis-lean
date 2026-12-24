/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallHelmholtzCauchy
public import ClassicalAnalysis.PotentialTheory.TeodorescuSmooth

/-!
# The Teodorescu transform `T^K_Ω` of [ABBDeSS12b]: integral form, linearity, smoothness

For R. Abreu Blaya, J. Bory Reyes, F. Brackx, H. De Schepper and F. Sommen, *Boundary value
problems associated to a Hermitian Helmholtz equation* [ABBDeSS12b], §4, on a bounded open
`Ω ⊂ ℝ^{2n}` (the paper's `n` written `n + 1`), for the Teodorescu transform `T^K_Ω` of
`Hermitian/HelmholtzPompeiu.lean` (`helmMatTeodOf`, and `helmMatTeodOut` for the outgoing kernel):

* **The integral form.** `T_k[u](Y) = ∫_Ω E_k(Y − X) u(X) dV` and its rotation, as `cInt`
  (`helmTeodCOf_eq`, `helmTeodCJOf_eq`), integrable for `u` continuous and bounded on `Ω`
  (`cInt_helmFund_mul`); so `T^K_Ω` is complex-linear on such data (`helmMatTeodOf_add_smul`,
  `helmMatTeodOut_add_smul`), and the volume term `−∫_Ω −𝓔_K(V − Z) F dW` of the Borel–Pompeiu
  formula (Proposition 1) is `T^K_Ω[F]` (`hVolW_helmKernelOf_eq`, `hVolW_helmKernelOut_eq`):
  **Proposition 1 in the form `C^K_Γ[G] + T^K_Ω[𝒟^𝒦 G] = cG`** (`helmMatrixCauchyOut_add_helmMatTeodOut`).
* **Smoothness.** For `u` smooth on `Ω` and integrable there, `T_k[u]` is `C^∞` on `Ω`, a kernel
  transform with a kernel locally integrable and `C^∞` off the origin
  (`ClassicalAnalysis.contDiffOn_setIntegral_kernel`), and `C^∞` off `Ω̄`, the kernel being `C^∞`
  off the diagonal (`ClassicalAnalysis.contDiffOn_integral_clm_apply`)
  (`cliffordSmoothOn_helmEuclidTeodOf`, `cliffordSmoothOn_helmEuclidTeodOf_compl`); hence both
  entries of `T^K_Ω[G₁₂]` for `G₁₂` smooth and bounded on `Ω` (`partsSmoothOn_helmMatTeodOut`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis
open scoped TensorProduct NNReal ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1 + n + 1)
local notation "σₕ" => MeasureTheory.Measure.real (sphereMeasure (n + 1 + n + 1)) univ
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))

/-! ## The integral form and the linearity -/

section Integral

variable {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)} {Ω : Set (EuclideanPoint (n + 1 + n + 1))}

/-- `T_k[f](Y) = ∫_Ω E_k(Y − X) f(X) dV(X)`. -/
private theorem helmEuclidTeodOf_eq (hΩ : MeasurableSet Ω) (f : 𝔼 → ℛ) (Y : 𝔼) :
    helmEuclidTeodOf n k p Ω f Y = (𝔈).symm (∫ x in Ω, 𝔈 (helmFundOf n k p (Y - x) * f x)) := by
  rw [helmEuclidTeodOf, eigenTransform, ← integral_indicator hΩ]
  congr 1; congr 1; funext x
  by_cases hx : x ∈ Ω
  · simp only [indicator_of_mem hx, helmFundOf, smul_mul_assoc, mul_smul_comm]
  · simp only [indicator_of_notMem hx, mul_zero, map_zero]

/-- The rotation commutes with the integral: `s (∫ E f) s̄ = ∫ (s E s̄)(s f s̄)`. -/
private theorem helmEuclidTeodRotOf_eq (hΩ : MeasurableSet Ω) (s : 𝕊) (f : 𝔼 → ℛ) (Y : 𝔼) :
    helmEuclidTeodRotOf n k p s Ω f Y =
      (𝔈).symm (∫ x in Ω, 𝔈 (spinAd s (helmFundOf n k p (Y - x)) * f x)) := by
  rw [helmEuclidTeodRotOf, helmEuclidTeodOf_eq hΩ]
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, ← spinAdCoord_apply, LinearEquiv.apply_symm_apply,
    ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [spinAdCoord_apply, spinAd_mul, spinAd_spinAd_star]

/-- **`T_k` on `ℂ_{2n}`-valued data as an integral**: `T_k[u](Y) = ∫_Ω E_k(Y − X) u(X) dV`. -/
theorem helmTeodCOf_eq (hΩ : MeasurableSet Ω) (u : 𝔼 → 𝔸) (Y : 𝔼) :
    helmTeodCOf n k p Ω u Y =
      cInt (volume.restrict Ω) (fun x => (1 : ℂ) ⊗ₜ helmFundOf n k p (Y - x) * u x) := by
  simp only [one_tmul_mul_eq_cplx, cInt_cplx, helmTeodCOf, helmEuclidTeodOf_eq hΩ]
  rfl

/-- **`T|_k` on `ℂ_{2n}`-valued data as an integral**: `T|_k[u](Y) = ∫_Ω E|_k(Y − X) u(X) dV`. -/
theorem helmTeodCJOf_eq (hΩ : MeasurableSet Ω) (u : 𝔼 → 𝔸) (Y : 𝔼) :
    helmTeodCJOf n k p Ω u Y = cInt (volume.restrict Ω)
      (fun x => (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p (Y - x)) * u x) := by
  simp only [one_tmul_mul_eq_cplx, cInt_cplx, helmTeodCJOf, helmEuclidTeodRotOf_eq hΩ]
  rfl

private theorem helmFundOf_sub_eq (Y x : 𝔼) :
    helmFundOf n k p (Y - x) = -helmFundReflOf n k p (x - Y) := by
  rw [helmFundOf, helmFundReflOf, show Y - x = -(x - Y) by abel, eigenKernel_neg, smul_neg]

private theorem integrableOn_helmFund_mul (hp : IsHelmProfile n k p) (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) (Y : 𝔼) {F : 𝔼 → ℛ}
    (hF : ContinuousOn (fun x => 𝔈 (F x)) Ω) {M : ℝ} (hFM : ∀ y ∈ Ω, ‖𝔈 (F y)‖ ≤ M) :
    IntegrableOn (fun x => 𝔈 (helmFundOf n k p (Y - x) * F x)) Ω := by
  obtain ⟨hd, hl', hl⟩ := hp
  have h := integrableOn_eigenKernel_sub_mul (μ := -k) (fun r hr => by rw [neg_sq]; exact hd r hr)
    hl' hl Y hΩ.measurableSet (L := L + euclideanNorm Y) (fun y hy => by
      have h2 := euclideanNorm_add_le y (-Y)
      rw [euclideanNorm_neg, ← sub_eq_add_neg] at h2
      linarith [hΩL y hy]) (F := F) (hF.aestronglyMeasurable hΩ.measurableSet) hFM
  refine ((h.smul σₕ⁻¹).neg).congr (.of_forall fun x => ?_)
  simp only [Pi.neg_apply, Pi.smul_apply, helmFundOf_sub_eq, helmFundReflOf, smul_mul_assoc,
    map_smul, neg_mul, map_neg]

/-- **The integrands of `T_k`, `T|_k` are integrable** for data continuous and bounded on a bounded
open `Ω`. -/
theorem cInt_helmFund_mul (hp : IsHelmProfile n k p) (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) (Y : 𝔼) {u : 𝔼 → 𝔸} (hu : CCont Ω u) {M : ℝ}
    (huM : PartsBoundedOn u Ω M) :
    CInt (volume.restrict Ω) (fun x => (1 : ℂ) ⊗ₜ helmFundOf n k p (Y - x) * u x) ∧
      CInt (volume.restrict Ω)
        (fun x => (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p (Y - x)) * u x) := by
  have hR : ∀ {F : 𝔼 → ℛ}, ContinuousOn (fun x => 𝔈 (F x)) Ω → (∀ y ∈ Ω, ‖𝔈 (F y)‖ ≤ M) →
      IntegrableOn (fun x => 𝔈 (spinAd (sJSpin n) (helmFundOf n k p (Y - x)) * F x)) Ω :=
    fun {F} hF hFM => by
      have h := integrableOn_helmFund_mul hp hΩ hΩL Y (F := fun x => spinAd (star (sJSpin n)) (F x))
        (continuousOn_coord_spinAd _ hF) (M := ‖(spinAdCoord (star (sJSpin n))).toContinuousLinearMap‖ * M)
        (fun y hy => by
          rw [← spinAdCoord_apply]
          exact ((spinAdCoord _).toContinuousLinearMap.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hFM y hy) (norm_nonneg _)))
      refine ((spinAdCoord (sJSpin n)).toContinuousLinearMap.integrable_comp h).congr
        (.of_forall fun x => ?_)
      simp only [ContinuousLinearEquiv.coe_coe, spinAdCoord_apply, spinAd_mul, spinAd_spinAd_star]
  refine ⟨(cInt_cplx_of (integrableOn_helmFund_mul hp hΩ hΩL Y hu.1 fun y hy => (huM y hy).1)
      (integrableOn_helmFund_mul hp hΩ hΩL Y hu.2 fun y hy => (huM y hy).2)).congr fun x => ?_,
    (cInt_cplx_of (hR hu.1 fun y hy => (huM y hy).1) (hR hu.2 fun y hy => (huM y hy).2)).congr
      fun x => ?_⟩ <;>
  rw [one_tmul_mul_eq_cplx] <;> rfl

private theorem one_tmul_mul_add_smul (a : ℛ) (x y : 𝔸) (z : ℂ) :
    (1 : ℂ) ⊗ₜ a * (x + z • y) = (1 : ℂ) ⊗ₜ a * x + z • ((1 : ℂ) ⊗ₜ a * y) := by
  rw [mul_add, mul_smul_comm]

/-- **`T_k`, `T|_k` are complex-linear** on data continuous and bounded on a bounded open `Ω`. -/
private theorem helmTeodCOf_add_smul (hp : IsHelmProfile n k p) (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {u v : 𝔼 → 𝔸} (hu : CCont Ω u) (hv : CCont Ω v) {M : ℝ}
    (huM : PartsBoundedOn u Ω M) (hvM : PartsBoundedOn v Ω M) (z : ℂ) (Y : 𝔼) :
    helmTeodCOf n k p Ω (fun x => u x + z • v x) Y =
        helmTeodCOf n k p Ω u Y + z • helmTeodCOf n k p Ω v Y ∧
      helmTeodCJOf n k p Ω (fun x => u x + z • v x) Y =
        helmTeodCJOf n k p Ω u Y + z • helmTeodCJOf n k p Ω v Y := by
  obtain ⟨a₁, b₁⟩ := cInt_helmFund_mul hp hΩ hΩL Y hu huM
  obtain ⟨a₂, b₂⟩ := cInt_helmFund_mul hp hΩ hΩL Y hv hvM
  simp only [helmTeodCOf_eq hΩ.measurableSet, helmTeodCJOf_eq hΩ.measurableSet,
    one_tmul_mul_add_smul]
  rw [cInt_add a₁ (a₂.smul z), cInt_smul z a₂, cInt_add b₁ (b₂.smul z), cInt_smul z b₂]
  exact ⟨rfl, rfl⟩

/-- The bound of the parts of `u + z v`. -/
theorem PartsBoundedOn.add_smul {u v : 𝔼 → 𝔸} {M N : ℝ} (hu : PartsBoundedOn u Ω M)
    (hv : PartsBoundedOn v Ω N) (z : ℂ) :
    PartsBoundedOn (fun x => u x + z • v x) Ω (M + (|z.re| + |z.im|) * N) := by
  intro y hy
  obtain ⟨u₁, u₂⟩ := hu y hy
  obtain ⟨v₁, v₂⟩ := hv y hy
  have e₁ : 𝔈 (reF (fun x => u x + z • v x) y) =
      𝔈 (reF u y) + (z.re • 𝔈 (reF v y) - z.im • 𝔈 (imF v y)) := by
    simp [reF, imF, complexifyRe_smul]
  have e₂ : 𝔈 (imF (fun x => u x + z • v x) y) =
      𝔈 (imF u y) + (z.re • 𝔈 (imF v y) + z.im • 𝔈 (reF v y)) := by
    simp [reF, imF, complexifyIm_smul]
  constructor
  · rw [e₁]
    refine (norm_add_le _ _).trans (add_le_add u₁ ((norm_sub_le _ _).trans ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg z.re, abs_nonneg z.im]
  · rw [e₂]
    refine (norm_add_le _ _).trans (add_le_add u₂ ((norm_add_le _ _).trans ?_))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg z.re, abs_nonneg z.im]

theorem PartsBoundedOn.zero : PartsBoundedOn (0 : 𝔼 → 𝔸) Ω 0 := fun y _ => by
  simp [reF, imF]

theorem PartsBoundedOn.mono_bound {u : 𝔼 → 𝔸} {M N : ℝ} (h : PartsBoundedOn u Ω M) (hMN : M ≤ N) :
    PartsBoundedOn u Ω N := fun y hy => ⟨(h y hy).1.trans hMN, (h y hy).2.trans hMN⟩

/-- **`T^K_Ω` is complex-linear** on data continuous and bounded on a bounded open `Ω`, for every
profile with the singular specification. -/
theorem helmMatTeodOf_add_smul (hp : IsHelmProfile n k p) (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ h₁ h₂ : 𝔼 → 𝔸} (hg₁ : CCont Ω g₁)
    (hg₂ : CCont Ω g₂) (hh₁ : CCont Ω h₁) (hh₂ : CCont Ω h₂) {M : ℝ}
    (hMg₁ : PartsBoundedOn g₁ Ω M) (hMg₂ : PartsBoundedOn g₂ Ω M) (hMh₁ : PartsBoundedOn h₁ Ω M)
    (hMh₂ : PartsBoundedOn h₂ Ω M) (z : ℂ) (Y : 𝔼) :
    (helmMatTeodOf n k p Ω (fun x => g₁ x + z • h₁ x) (fun x => g₂ x + z • h₂ x)).1 Y =
        (helmMatTeodOf n k p Ω g₁ g₂).1 Y + z • (helmMatTeodOf n k p Ω h₁ h₂).1 Y ∧
      (helmMatTeodOf n k p Ω (fun x => g₁ x + z • h₁ x) (fun x => g₂ x + z • h₂ x)).2 Y =
        (helmMatTeodOf n k p Ω g₁ g₂).2 Y + z • (helmMatTeodOf n k p Ω h₁ h₂).2 Y := by
  obtain ⟨c₁, j₁⟩ := helmTeodCOf_add_smul hp hΩ hΩL hg₁ hh₁ hMg₁ hMh₁ z Y
  obtain ⟨c₂, j₂⟩ := helmTeodCOf_add_smul hp hΩ hΩL hg₂ hh₂ hMg₂ hMh₂ z Y
  simp only [helmMatTeodOf, helmTeod₁Of, helmTeod₂Of, c₁, j₁, c₂, j₂]
  constructor <;> module

theorem PartsSmoothOn.partsContDiffOn {F : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) :
    PartsContDiffOn F Ω :=
  ⟨hF.1.of_le (by exact_mod_cast le_top), hF.2.of_le (by exact_mod_cast le_top)⟩

theorem PartsSmoothOn.cCont {F : 𝔼 → 𝔸} (hF : PartsSmoothOn F Ω) : CCont Ω F :=
  ⟨hF.1.continuousOn, hF.2.continuousOn⟩

/-- **`T^K_Ω` of the outgoing kernel as a combination**: `T^K = (1 − i)T^{re} + iT^{re+im}` on data
of class `C¹` and bounded on a bounded open `Ω`, `k ≠ 0`. -/
private theorem helmMatTeodOut_eq_comb (hk : k ≠ 0) (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) (Y : 𝔼) :
    (helmMatTeodOut n k Ω g₁ g₂).1 Y =
        (1 - Complex.I) • (helmMatTeodOf n k (helmProfileRe n k) Ω g₁ g₂).1 Y +
          Complex.I • (helmMatTeodOf n k (helmProfileReIm n k) Ω g₁ g₂).1 Y ∧
      (helmMatTeodOut n k Ω g₁ g₂).2 Y =
        (1 - Complex.I) • (helmMatTeodOf n k (helmProfileRe n k) Ω g₁ g₂).2 Y +
          Complex.I • (helmMatTeodOf n k (helmProfileReIm n k) Ω g₁ g₂).2 Y := by
  have h := helmMatTeodOf_im hk hΩ hΩL hg₁ hg₂ hM₁ hM₂
  simp only [helmMatTeodOut, h]
  constructor <;> module

/-- **The outgoing `T^K_Ω` is complex-linear** on data smooth and bounded on a bounded open `Ω`,
`k ≠ 0`. -/
theorem helmMatTeodOut_add_smul (hk : k ≠ 0) (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ h₁ h₂ : 𝔼 → 𝔸} (hg₁ : PartsSmoothOn g₁ Ω)
    (hg₂ : PartsSmoothOn g₂ Ω) (hh₁ : PartsSmoothOn h₁ Ω) (hh₂ : PartsSmoothOn h₂ Ω) {M : ℝ}
    (hMg₁ : PartsBoundedOn g₁ Ω M) (hMg₂ : PartsBoundedOn g₂ Ω M) (hMh₁ : PartsBoundedOn h₁ Ω M)
    (hMh₂ : PartsBoundedOn h₂ Ω M) (z : ℂ) (Y : 𝔼) :
    (helmMatTeodOut n k Ω (fun x => g₁ x + z • h₁ x) (fun x => g₂ x + z • h₂ x)).1 Y =
        (helmMatTeodOut n k Ω g₁ g₂).1 Y + z • (helmMatTeodOut n k Ω h₁ h₂).1 Y ∧
      (helmMatTeodOut n k Ω (fun x => g₁ x + z • h₁ x) (fun x => g₂ x + z • h₂ x)).2 Y =
        (helmMatTeodOut n k Ω g₁ g₂).2 Y + z • (helmMatTeodOut n k Ω h₁ h₂).2 Y := by
  have s₁ := (hg₁.add_smul hh₁ z).partsContDiffOn
  have s₂ := (hg₂.add_smul hh₂ z).partsContDiffOn
  obtain ⟨c₁, c₂⟩ := helmMatTeodOut_eq_comb hk hΩ hΩL s₁ s₂ (hMg₁.add_smul hMh₁ z)
    (hMg₂.add_smul hMh₂ z) Y
  obtain ⟨d₁, d₂⟩ := helmMatTeodOut_eq_comb hk hΩ hΩL hg₁.partsContDiffOn hg₂.partsContDiffOn
    hMg₁ hMg₂ Y
  obtain ⟨e₁, e₂⟩ := helmMatTeodOut_eq_comb hk hΩ hΩL hh₁.partsContDiffOn hh₂.partsContDiffOn
    hMh₁ hMh₂ Y
  obtain ⟨r₁, r₂⟩ := helmMatTeodOf_add_smul (isHelmProfile_helmProfileRe (n := n) hk) hΩ hΩL
    hg₁.cCont hg₂.cCont hh₁.cCont hh₂.cCont hMg₁ hMg₂ hMh₁ hMh₂ z Y
  obtain ⟨t₁, t₂⟩ := helmMatTeodOf_add_smul (isHelmProfile_helmProfileReIm (n := n) hk) hΩ hΩL
    hg₁.cCont hg₂.cCont hh₁.cCont hh₂.cCont hMg₁ hMg₂ hMh₁ hMh₂ z Y
  rw [c₁, c₂, d₁, d₂, e₁, e₂, r₁, r₂, t₁, t₂]
  constructor <;> module

end Integral

/-! ## The volume term of the Borel–Pompeiu formula -/

section Volume

variable {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)} (D : SmoothDomain (n + 1 + n + 1))

theorem exists_euclideanNorm_le_of_domainInner :
    ∃ L : ℝ, ∀ y ∈ domainInner D, euclideanNorm y ≤ L := by
  obtain ⟨L, hL⟩ := ((isCompact_closure_domainInner D).image (f := euclideanNorm)
    continuous_euclideanNorm).isBounded.bddAbove
  exact ⟨L, fun y hy => hL ⟨y, subset_closure hy, rfl⟩⟩

private theorem neg_helmKernelOf_eq (Y x : 𝔼) :
    -helmKernelOf n k p (Y - x) = (1 : ℂ) ⊗ₜ helmFundOf n k p (Y - x) +
        Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p (Y - x))) ∧
      -helmKernelStarOf n k p (Y - x) =
        Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p (Y - x))) -
          (1 : ℂ) ⊗ₜ helmFundOf n k p (Y - x) :=
  ⟨by rw [helmKernelOf, neg_neg], by rw [helmKernelStarOf, neg_sub]⟩

/-- The volume integrand through `E_k(Y − X)` and `E|_k(Y − X)`. -/
private theorem helmVolIntegrandOf_eq (Y x : 𝔼) (a b : 𝔸) :
    circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x)) (a, b) =
      ((1 : ℂ) ⊗ₜ helmFundOf n k p (Y - x) * a - (1 : ℂ) ⊗ₜ helmFundOf n k p (Y - x) * b +
          Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p (Y - x)) * a) +
          Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p (Y - x)) * b),
        -((1 : ℂ) ⊗ₜ helmFundOf n k p (Y - x) * a) + (1 : ℂ) ⊗ₜ helmFundOf n k p (Y - x) * b +
          Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p (Y - x)) * a) +
          Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k p (Y - x)) * b)) := by
  obtain ⟨e₁, e₂⟩ := neg_helmKernelOf_eq (k := k) (p := p) Y x
  simp only [circMul, e₁, e₂, add_mul, sub_mul, smul_mul_assoc]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> abel

/-- **The volume term of Proposition 1 is `T^K_Ω`**: `∫_Ω −𝓔_K(V − Z) F₁₂ dW = −T^K_Ω[F₁₂]` for data
continuous and bounded on `Ω⁺`, every profile with the singular specification; with its
integrability. -/
theorem hVolW_helmKernelOf_eq (hp : IsHelmProfile n k p) {F₁ F₂ : 𝔼 → 𝔸}
    (hF₁ : CCont (domainInner D) F₁) (hF₂ : CCont (domainInner D) F₂) {M : ℝ}
    (hM₁ : PartsBoundedOn F₁ (domainInner D) M) (hM₂ : PartsBoundedOn F₂ (domainInner D) M)
    (Y : 𝔼) :
    ((CInt (volume.restrict (domainInner D)) fun x => (circMul (-helmKernelOf n k p (Y - x),
        -helmKernelStarOf n k p (Y - x)) (F₁ x, F₂ x)).1) ∧
      CInt (volume.restrict (domainInner D)) fun x => (circMul (-helmKernelOf n k p (Y - x),
        -helmKernelStarOf n k p (Y - x)) (F₁ x, F₂ x)).2) ∧
    (hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
        (F₁ x, F₂ x)).1),
      hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
        (F₁ x, F₂ x)).2)) =
      -((helmMatTeodOf n k p (domainInner D) F₁ F₂).1 Y,
        (helmMatTeodOf n k p (domainInner D) F₁ F₂).2 Y) := by
  obtain ⟨L, hL⟩ := exists_euclideanNorm_le_of_domainInner D
  have hΩ := isOpen_domainInner D
  obtain ⟨a₁, b₁⟩ := cInt_helmFund_mul hp hΩ hL Y hF₁ hM₁
  obtain ⟨a₂, b₂⟩ := cInt_helmFund_mul hp hΩ hL Y hF₂ hM₂
  simp only [helmVolIntegrandOf_eq]
  refine ⟨⟨((a₁.sub a₂).add (b₁.smul _)).add (b₂.smul _),
    ((a₁.neg.add a₂).add (b₁.smul _)).add (b₂.smul _)⟩, ?_⟩
  simp only [hVolW, hVol, helmMatTeodOf, helmTeod₁Of, helmTeod₂Of,
    helmTeodCOf_eq hΩ.measurableSet, helmTeodCJOf_eq hΩ.measurableSet]
  rw [cInt_add ((a₁.sub a₂).add (b₁.smul _)) (b₂.smul _), cInt_add (a₁.sub a₂) (b₁.smul _),
    cInt_sub a₁ a₂, cInt_smul _ b₁, cInt_smul _ b₂,
    cInt_add ((a₁.neg.add a₂).add (b₁.smul _)) (b₂.smul _), cInt_add (a₁.neg.add a₂) (b₁.smul _),
    cInt_add a₁.neg a₂, cInt_neg, cInt_smul _ b₁, cInt_smul _ b₂]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.neg_mk] <;> module

/-- **The volume term of Proposition 1 for the outgoing kernel is `T^K_Ω`**:
`∫_Ω −𝓔_K(V − Z) F₁₂ dW = −T^K_Ω[F₁₂]` for data of class `C¹` and bounded on `Ω⁺`, `k ≠ 0`. -/
theorem hVolW_helmKernelOut_eq (hk : k ≠ 0) {F₁ F₂ : 𝔼 → 𝔸}
    (hF₁ : PartsContDiffOn F₁ (domainInner D)) (hF₂ : PartsContDiffOn F₂ (domainInner D)) {M : ℝ}
    (hM₁ : PartsBoundedOn F₁ (domainInner D) M) (hM₂ : PartsBoundedOn F₂ (domainInner D) M)
    (Y : 𝔼) :
    (hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
        (F₁ x, F₂ x)).1),
      hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
        (F₁ x, F₂ x)).2)) =
      -((helmMatTeodOut n k (domainInner D) F₁ F₂).1 Y,
        (helmMatTeodOut n k (domainInner D) F₁ F₂).2 Y) := by
  obtain ⟨L, hL⟩ := exists_euclideanNorm_le_of_domainInner D
  have hΩ := isOpen_domainInner D
  have hK : ∀ x : 𝔼, ((-helmKernelOut n k x, -helmKernelStarOut n k x) : 𝔸 × 𝔸) =
      (1 - Complex.I) • (-helmKernelOf n k (helmProfileRe n k) x,
          -helmKernelStarOf n k (helmProfileRe n k) x) +
        Complex.I • (-helmKernelOf n k (helmProfileReIm n k) x,
          -helmKernelStarOf n k (helmProfileReIm n k) x) := fun x => by
    rw [helmKernelOut, helmKernelStarOut, helmKernelOf_im, helmKernelStarOf_im]
    refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_mk, Prod.mk_add_mk] <;> module
  obtain ⟨⟨a₁, a₂⟩, ea⟩ := hVolW_helmKernelOf_eq D (isHelmProfile_helmProfileRe (n := n) hk)
    hF₁.cCont hF₂.cCont hM₁ hM₂ Y
  obtain ⟨⟨b₁, b₂⟩, eb⟩ := hVolW_helmKernelOf_eq D (isHelmProfile_helmProfileReIm (n := n) hk)
    hF₁.cCont hF₂.cCont hM₁ hM₂ Y
  obtain ⟨c₁, c₂⟩ := helmMatTeodOut_eq_comb hk hΩ hL hF₁ hF₂ hM₁ hM₂ Y
  simp only [Prod.mk.injEq, Prod.neg_mk] at ea eb
  simp only [hK, circMul_smul_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [hVolW, hVol] at ea eb ⊢
  rw [cInt_add (a₁.smul _) (b₁.smul _), cInt_smul _ a₁, cInt_smul _ b₁,
    cInt_add (a₂.smul _) (b₂.smul _), cInt_smul _ a₂, cInt_smul _ b₂, c₁, c₂]
  refine Prod.ext ?_ ?_ <;> simp only [Prod.neg_mk]
  · linear_combination (norm := module) (1 - Complex.I) • ea.1 + Complex.I • eb.1
  · linear_combination (norm := module) (1 - Complex.I) • ea.2 + Complex.I • eb.2

/-- A matrix function continuous on a compact set is bounded there. -/
theorem exists_partsBoundedOn {K : Set 𝔼} (hK : IsCompact K) {u v : 𝔼 → 𝔸} (hu : CCont K u)
    (hv : CCont K v) : ∃ M, PartsBoundedOn u K M ∧ PartsBoundedOn v K M := by
  obtain ⟨M₁, h₁⟩ := hK.exists_bound_of_continuousOn hu.1
  obtain ⟨M₂, h₂⟩ := hK.exists_bound_of_continuousOn hu.2
  obtain ⟨M₃, h₃⟩ := hK.exists_bound_of_continuousOn hv.1
  obtain ⟨M₄, h₄⟩ := hK.exists_bound_of_continuousOn hv.2
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun y hy => ⟨?_, ?_⟩, fun y hy => ⟨?_, ?_⟩⟩
  · exact (h₁ y hy).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h₂ y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h₃ y hy).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h₄ y hy).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem PartsBoundedOn.mono {u : 𝔼 → 𝔸} {S T : Set 𝔼} {M : ℝ} (h : PartsBoundedOn u S M)
    (hT : T ⊆ S) : PartsBoundedOn u T M := fun y hy => h y (hT hy)

/-- **The row of `𝒟^𝒦 G₁₂` is continuous** where `G₁₂` is of class `C¹`. -/
theorem cCont_helmDiracRow {U : Set 𝔼} (hU : IsOpen U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    CCont U (fun x => (helmDiracRow n k g₁ g₂ x).1) ∧
      CCont U (fun x => (helmDiracRow n k g₁ g₂ x).2) := by
  have hD : ∀ {g : 𝔼 → 𝔸}, PartsContDiffOn g U → CCont U (cDirac g) ∧ CCont U (cDiracJ g) :=
    fun {g} hg => ⟨⟨(continuousOn_coord_smoothDirac hU hg.re).congr fun x _ => by
        simp [reF, cDirac], (continuousOn_coord_smoothDirac hU hg.im).congr fun x _ => by
        simp [imF, cDirac]⟩,
      ⟨(continuousOn_coord_rotDirac (sJSpin n) hU hg.re).congr fun x _ => by simp [reF, cDiracJ],
        (continuousOn_coord_rotDirac (sJSpin n) hU hg.im).congr fun x _ => by simp [imF, cDiracJ]⟩⟩
  obtain ⟨d₁, j₁⟩ := hD hg₁
  obtain ⟨d₂, j₂⟩ := hD hg₂
  have hZ : ∀ {g : 𝔼 → 𝔸}, CCont U (cDirac g) → CCont U (cDiracJ g) → CCont U g →
      CCont U (fun x => hDiracZ g x + helmholtzK k • g x) ∧
        CCont U (fun x => hDiracZDagger g x - helmholtzKDagger k • g x) := fun hd hj hc =>
    ⟨((hd.sub (hj.smul _)).smul _).add (hc.smul _), ((hd.add (hj.smul _)).smul _).sub (hc.smul _)⟩
  obtain ⟨a₁, b₁⟩ := hZ d₁ j₁ hg₁.cCont
  obtain ⟨a₂, b₂⟩ := hZ d₂ j₂ hg₂.cCont
  exact ⟨a₁.add b₂, b₁.add a₂⟩

/-- **The row of `𝒟^𝒦 G₁₂` is smooth** where `G₁₂` is. -/
private theorem partsSmoothOn_helmDiracRow {Ω : Set 𝔼} (hΩ : IsOpen Ω) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsSmoothOn g₁ Ω) (hg₂ : PartsSmoothOn g₂ Ω) :
    PartsSmoothOn (fun x => (helmDiracRow n k g₁ g₂ x).1) Ω ∧
      PartsSmoothOn (fun x => (helmDiracRow n k g₁ g₂ x).2) Ω := by
  have hZ : ∀ {g : 𝔼 → 𝔸}, PartsSmoothOn g Ω →
      PartsSmoothOn (fun x => hDiracZ g x + helmholtzK k • g x) Ω ∧
        PartsSmoothOn (fun x => hDiracZDagger g x - helmholtzKDagger k • g x) Ω := fun hg =>
    ⟨((((hg.cDirac hΩ).add (((hg.cDiracJ hΩ).const_smul Complex.I).neg)).const_smul
        (-(1 / 4 : ℂ))).add (hg.const_smul (helmholtzK k))).congr fun x _ => by
          simp only [hDiracZ, sub_eq_add_neg],
      ((((hg.cDirac hΩ).add ((hg.cDiracJ hΩ).const_smul Complex.I)).const_smul (1 / 4 : ℂ)).add
        ((hg.const_smul (helmholtzKDagger k)).neg)).congr fun x _ => by
          simp only [hDiracZDagger, sub_eq_add_neg]⟩
  obtain ⟨a₁, b₁⟩ := hZ hg₁
  obtain ⟨a₂, b₂⟩ := hZ hg₂
  exact ⟨a₁.add b₂, b₁.add a₂⟩

/-- **[ABBDeSS12b, Proposition 1] for the outgoing kernel, with `T^K_Ω`**: for `G₁₂` of class `C¹`
near `closure Ω⁺` and smooth in `Ω⁺`, `C^K_Γ[G₁₂] + T^K_Ω[𝒟^𝒦 G₁₂]` is `cG₁₂` in `Ω⁺` and `0` in
`Ω⁻`, `k ≠ 0`. -/
theorem helmMatrixCauchyOut_add_helmMatTeodOut (hk : k ≠ 0) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) (hs₁ : PartsSmoothOn g₁ (domainInner D))
    (hs₂ : PartsSmoothOn g₂ (domainInner D)) :
    (∀ Y ∈ domainInner D, helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y +
      ((helmMatTeodOut n k (domainInner D) (fun x => (helmDiracRow n k g₁ g₂ x).1)
          (fun x => (helmDiracRow n k g₁ g₂ x).2)).1 Y,
        (helmMatTeodOut n k (domainInner D) (fun x => (helmDiracRow n k g₁ g₂ x).1)
          (fun x => (helmDiracRow n k g₁ g₂ x).2)).2 Y) =
        (hermConst n • g₁ Y, hermConst n • g₂ Y)) ∧
    ∀ Y ∈ domainOuter D, helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y +
      ((helmMatTeodOut n k (domainInner D) (fun x => (helmDiracRow n k g₁ g₂ x).1)
          (fun x => (helmDiracRow n k g₁ g₂ x).2)).1 Y,
        (helmMatTeodOut n k (domainInner D) (fun x => (helmDiracRow n k g₁ g₂ x).1)
          (fun x => (helmDiracRow n k g₁ g₂ x).2)).2 Y) = 0 := by
  obtain ⟨c₁, c₂⟩ := cCont_helmDiracRow (k := k) hU hg₁ hg₂
  obtain ⟨M, hM₁, hM₂⟩ := exists_partsBoundedOn (isCompact_closure_domainInner D)
    (c₁.mono hsub) (c₂.mono hsub)
  obtain ⟨s₁, s₂⟩ := partsSmoothOn_helmDiracRow (k := k) (isOpen_domainInner D) hs₁ hs₂
  have hV := fun Y => hVolW_helmKernelOut_eq D hk s₁.partsContDiffOn s₂.partsContDiffOn
    (hM₁.mono subset_closure) (hM₂.mono subset_closure) Y
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · have h := helmCauchyPompeiuOut_inner D hk hY hU hsub hg₁ hg₂
    simp only [Prod.mk.eta] at hV
    rw [hV Y, sub_neg_eq_add] at h
    exact h
  · have h := helmCauchyPompeiuOut_outer D hk hY hU hsub hg₁ hg₂
    simp only [Prod.mk.eta] at hV
    rw [hV Y, sub_neg_eq_add] at h
    exact h

end Volume

/-! ## Smoothness -/

section Smoothness

variable {k : ℝ} {p : (ℝ → ℝ) × (ℝ → ℝ)} {Ω : Set (EuclideanPoint (n + 1 + n + 1))}

/-- **`T_k[f]` is `C^∞` on `Ω`** for `f` smooth on a bounded open `Ω` and integrable there. -/
theorem cliffordSmoothOn_helmEuclidTeodOf (hp : IsHelmProfile n k p) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {f : 𝔼 → ℛ} (hf : CliffordSmoothOn f Ω)
    (hfi : IntegrableOn (cliffordCoordinates f) Ω) :
    CliffordSmoothOn (helmEuclidTeodOf n k p Ω f) Ω := by
  obtain ⟨hd, hl', hl⟩ := hp
  have hK := (locallyIntegrable_eigenKernel (ν := k) hd hl' hl).smul σₕ⁻¹
  have hKs := (contDiffOn_cliffordCoordinates_eigenKernel (μ := k) hd).const_smul σₕ⁻¹
  have h := contDiffOn_setIntegral_kernel 𝕄 hK hKs hΩ hb hf hfi
  refine h.congr fun Y _ => ?_
  rw [cliffordCoordinates_apply, helmEuclidTeodOf_eq hΩ.measurableSet,
    LinearEquiv.apply_symm_apply]
  refine setIntegral_congr_fun hΩ.measurableSet fun x _ => ?_
  simp only [Pi.smul_apply, cliffordCoordinates_apply, cliffordMulCoord_apply, helmFundOf,
    ← map_smul]

/-- **`T_k[f]` is `C^∞` off `Ω̄`** for `f` integrable on a bounded open `Ω`: the kernel is `C^∞` off the
diagonal. -/
theorem cliffordSmoothOn_helmEuclidTeodOf_compl (hp : IsHelmProfile n k p) (hΩ : IsOpen Ω)
    (hc : IsCompact (closure Ω)) {f : 𝔼 → ℛ} (hfi : IntegrableOn (cliffordCoordinates f) Ω) :
    CliffordSmoothOn (helmEuclidTeodOf n k p Ω f) (closure Ω)ᶜ := by
  obtain ⟨hd, -, -⟩ := hp
  set E : 𝔼 → EuclideanCliffordCoordinates (n + 1 + n + 1) :=
    σₕ⁻¹ • cliffordCoordinates (eigenKernel (n := n + 1 + n) k p.1 p.2) with hEdef
  set K : 𝔼 × 𝔼 → EuclideanCliffordCoordinates (n + 1 + n + 1) := fun q => E (q.1 - q.2)
  set W : Set (𝔼 × 𝔼) := {q | q.1 - q.2 ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  have hE : ContDiffOn ℝ ∞ E {y | y ≠ 0} :=
    (contDiffOn_cliffordCoordinates_eigenKernel (μ := k) hd).const_smul σₕ⁻¹
  have hK : ContDiffOn ℝ ∞ K W :=
    hE.comp (contDiff_fst.sub contDiff_snd).contDiffOn fun q hq => hq
  set w : 𝔼 → EuclideanCliffordCoordinates (n + 1 + n + 1) := Ω.indicator (cliffordCoordinates f)
  have hw : Integrable w := (integrable_indicator_iff hΩ.measurableSet).2 hfi
  have hwS : ∀ y ∉ closure Ω, w y = 0 := fun y hy =>
    indicator_of_notMem (fun h => hy (subset_closure h)) _
  have hUW : ∀ x ∈ (closure Ω)ᶜ, ∀ y ∈ closure Ω, (x, y) ∈ W := fun x hx y hy h =>
    hx (by rw [show x = y from sub_eq_zero.1 h]; exact hy)
  have h := contDiffOn_integral_clm_apply hW hK hc hw hwS 𝕄 isClosed_closure.isOpen_compl hUW
  refine h.congr fun Y _ => ?_
  rw [cliffordCoordinates_apply, helmEuclidTeodOf_eq hΩ.measurableSet,
    LinearEquiv.apply_symm_apply, ← integral_indicator hΩ.measurableSet]
  congr 1; funext x
  by_cases hx : x ∈ Ω
  · simp only [indicator_of_mem hx, K, E, w, Pi.smul_apply, cliffordCoordinates_apply,
      cliffordMulCoord_apply, helmFundOf, ← map_smul]
  · simp only [indicator_of_notMem hx, w, map_zero]

private theorem integrableOn_of_partsBoundedOn (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f : 𝔼 → ℛ}
    (hf : ContinuousOn (cliffordCoordinates f) Ω) {M : ℝ} (hM : ∀ y ∈ Ω, ‖𝔈 (f y)‖ ≤ M) :
    IntegrableOn (cliffordCoordinates f) Ω := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  refine Integrable.mono' (g := fun _ => M) (integrable_const M) ?_ ?_
  · exact hf.aestronglyMeasurable hΩ.measurableSet
  · exact (ae_restrict_iff' hΩ.measurableSet).2 (.of_forall fun y hy => by
      rw [cliffordCoordinates_apply]; exact hM y hy)

/-- **`T^K_Ω[G₁₂]` is `C^∞`** on `Ω` and off `Ω̄` for `G₁₂` smooth and bounded on a bounded open `Ω`,
every profile with the singular specification. -/
private theorem partsSmoothOn_helmMatTeodOf (hp : IsHelmProfile n k p) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {S : Set 𝔼} (hS : S = Ω ∨ S = (closure Ω)ᶜ) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsSmoothOn g₁ Ω) (hg₂ : PartsSmoothOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) :
    PartsSmoothOn (helmMatTeodOf n k p Ω g₁ g₂).1 S ∧
      PartsSmoothOn (helmMatTeodOf n k p Ω g₁ g₂).2 S := by
  have hc : IsCompact (closure Ω) := hb.isCompact_closure
  have hT : ∀ {f : 𝔼 → ℛ} {M' : ℝ}, CliffordSmoothOn f Ω → (∀ y ∈ Ω, ‖𝔈 (f y)‖ ≤ M') →
      CliffordSmoothOn (helmEuclidTeodOf n k p Ω f) S := fun {f} {M'} hf hfM => by
    have hi := integrableOn_of_partsBoundedOn hΩ hb hf.continuousOn hfM
    rcases hS with rfl | rfl
    · exact cliffordSmoothOn_helmEuclidTeodOf hp hΩ hb hf hi
    · exact cliffordSmoothOn_helmEuclidTeodOf_compl hp hΩ hc hi
  have hTR : ∀ {f : 𝔼 → ℛ}, CliffordSmoothOn f Ω → (∀ y ∈ Ω, ‖𝔈 (f y)‖ ≤ M) →
      CliffordSmoothOn (helmEuclidTeodRotOf n k p (sJSpin n) Ω f) S := fun {f} hf hfM =>
    cliffordSmoothOn_spinAd_comp _ (hT (cliffordSmoothOn_spinAd_comp _ hf) (M' := ‖(spinAdCoord
      (star (sJSpin n))).toContinuousLinearMap‖ * M) fun y hy => by
        rw [← spinAdCoord_apply]
        exact ((spinAdCoord _).toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hfM y hy) (norm_nonneg _)))
  have hC : ∀ {u : 𝔼 → 𝔸}, PartsSmoothOn u Ω → PartsBoundedOn u Ω M →
      PartsSmoothOn (helmTeodCOf n k p Ω u) S ∧ PartsSmoothOn (helmTeodCJOf n k p Ω u) S :=
    fun {u} hu huM =>
      ⟨⟨(hT hu.1 fun y hy => (huM y hy).1).congr fun Y _ => by simp [reF, helmTeodCOf],
        (hT hu.2 fun y hy => (huM y hy).2).congr fun Y _ => by simp [imF, helmTeodCOf]⟩,
      ⟨(hTR hu.1 fun y hy => (huM y hy).1).congr fun Y _ => by simp [reF, helmTeodCJOf],
        (hTR hu.2 fun y hy => (huM y hy).2).congr fun Y _ => by simp [imF, helmTeodCJOf]⟩⟩
  have h₁ : ∀ {u : 𝔼 → 𝔸}, PartsSmoothOn u Ω → PartsBoundedOn u Ω M →
      PartsSmoothOn (helmTeod₁Of n k p Ω u) S ∧ PartsSmoothOn (helmTeod₂Of n k p Ω u) S :=
    fun {u} hu huM => by
      obtain ⟨a, b⟩ := hC hu huM
      exact ⟨((a.neg.add ((b.const_smul Complex.I).neg)).const_smul (hermConst n)).congr
          fun Y _ => by simp only [helmTeod₁Of, sub_eq_add_neg],
        ((a.add ((b.const_smul Complex.I).neg)).const_smul (hermConst n)).congr
          fun Y _ => by simp only [helmTeod₂Of, sub_eq_add_neg]⟩
  obtain ⟨a₁, b₁⟩ := h₁ hg₁ hM₁
  obtain ⟨a₂, b₂⟩ := h₁ hg₂ hM₂
  exact ⟨a₁.add b₂, b₁.add a₂⟩

private theorem isBounded_of_euclideanNorm_le {L : ℝ} (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) :
    Bornology.IsBounded Ω := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨L, fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_euclideanNorm y).trans (hΩL y hy)

/-- **The outgoing `T^K_Ω[G₁₂]` is `C^∞`** on `Ω` and off `Ω̄` for `G₁₂` smooth and bounded on a
bounded open `Ω`, `k ≠ 0`. -/
theorem partsSmoothOn_helmMatTeodOut (hk : k ≠ 0) (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {S : Set 𝔼} (hS : S = Ω ∨ S = (closure Ω)ᶜ)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsSmoothOn g₁ Ω) (hg₂ : PartsSmoothOn g₂ Ω) {M : ℝ}
    (hM₁ : PartsBoundedOn g₁ Ω M) (hM₂ : PartsBoundedOn g₂ Ω M) :
    PartsSmoothOn (helmMatTeodOut n k Ω g₁ g₂).1 S ∧
      PartsSmoothOn (helmMatTeodOut n k Ω g₁ g₂).2 S := by
  have hb := isBounded_of_euclideanNorm_le hΩL
  obtain ⟨r₁, r₂⟩ := partsSmoothOn_helmMatTeodOf (isHelmProfile_helmProfileRe (n := n) hk) hΩ hb hS
    hg₁ hg₂ hM₁ hM₂
  obtain ⟨t₁, t₂⟩ := partsSmoothOn_helmMatTeodOf (isHelmProfile_helmProfileReIm (n := n) hk) hΩ hb
    hS hg₁ hg₂ hM₁ hM₂
  refine ⟨((r₁.const_smul (1 - Complex.I)).add (t₁.const_smul Complex.I)).congr fun Y _ =>
    (helmMatTeodOut_eq_comb hk hΩ hΩL hg₁.partsContDiffOn hg₂.partsContDiffOn hM₁ hM₂ Y).1,
    ((r₂.const_smul (1 - Complex.I)).add (t₂.const_smul Complex.I)).congr fun Y _ =>
    (helmMatTeodOut_eq_comb hk hΩ hΩL hg₁.partsContDiffOn hg₂.partsContDiffOn hM₁ hM₂ Y).2⟩

end Smoothness

end CliffordAnalysis
