/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.MartinelliBochner
public import ClassicalAnalysis.PotentialTheory.TeodorescuComponents

/-!
# Integral representation formulae: Cauchy, Borel–Pompeiu, Teodorescu, Koppelman

[BDeSLES09]. On a smooth domain `Ω⁺` of `ℝ^m` (`D : SmoothDomain`, `domainInner D`) and on open
sets `Ω`:

* `euclidTeodorescu` — the Teodorescu operator `T_Ω[u](X) = −∫_Ω E(Y − X) u(Y) dV(Y)` on
  `ℝ_{0,m}`-valued functions; `cliffordContDiffOn_euclidTeodorescu`,
  `smoothDirac_euclidTeodorescu`: for `u` of class `C¹` on an open `Ω` and integrable there,
  `T_Ω[u]` is `C¹` and `∂_X T_Ω[u] = u` in `Ω`; `boundaryFlux_eq_of_monogenic` and
  `boundaryFlux_eq_zero_of_monogenic`, the Cauchy integral formula in `Ω⁺` and its vanishing in
  `Ω⁻`; `euclidKoppelman`, the Clifford–Koppelman formula
  `∫_{∂Ω} E(Y − X) dσ_Y g − ∫_Ω E(Y − X) ∂_Y g dV − ∂_X ∫_Ω E(Y − X) g dV = 2g(X)`;
* on `ℂ_{2n}`-valued functions of `ℝ^{2n}` (dimension `n + 1 + n + 1`), with `E| = s_J E s̄_J`
  and `dσ_{X|} = s_J ν s̄_J dS`: the Teodorescu operators `cTeod`, `cTeodJ` (`T_Ω`, `T|_Ω`),
  `cTeodJ_spec` (`∂_{X|} T|_Ω[u] = u`), the twisted Cauchy and Borel–Pompeiu formulae;
* `hermTeod₁`, `hermTeod₂` — `𝒯^{(1)} = (−1)^{n(n+1)/2}(2i)ⁿ(−T − iT|)`,
  `𝒯^{(2)} = (−1)^{n(n+1)/2}(2i)ⁿ(T − iT|)`; `hermTeod_spec`, the Hermitean Teodorescu inversion
  `∂_Z 𝒯^{(1)} + ∂_{Z†} 𝒯^{(2)} = (−1)^{n(n+1)/2}(2i)ⁿ u`, `∂_{Z†} 𝒯^{(1)} + ∂_Z 𝒯^{(2)} = 0`;
  `hermTeod₁_eq`, `hermTeod₂_eq`, the forms `−∫_Ω 𝓔(W − Z) u dW`, `−∫_Ω 𝓔†(W − Z) u dW`;
* `hermCauchyB₁`, `hermCauchyB₂` — the two entries of `∫_{∂Ω} 𝓔(W − Z) dΣ G₀`, which are
  `½(−1)^{n(n+1)/2}(2i)ⁿ(C ± C|)` up to sign (`hermCauchyB₁_eq`, `hermCauchyB₂_eq`);
  `hermBorelPompeiu`, the Hermitean Borel–Pompeiu formula.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis

open scoped TensorProduct

namespace CliffordAnalysis

/-! ## The Euclidean Teodorescu operator -/

section Euclid

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "ℜ" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔉" => euclideanCliffordCoordinateEquiv (n + 1)

/-- **The Teodorescu operator** `T_Ω[u](X) = −∫_Ω E(Y − X) u(Y) dV(Y)` [BDeSLES09, (7)]. -/
def euclidTeodorescu (Ω : Set 𝕏) (u : 𝕏 → ℜ) (x : 𝕏) : ℜ :=
  (𝔉).symm (-∫ y in Ω, 𝔉 (fundamentalSolution (n + 1) (y - x) * u y))

/-- `T_Ω[u] = ∫ E(X − Y) 𝟏_Ω u(Y) dV(Y)`, the form of `CauchyTransform.lean`. -/
theorem euclidTeodorescu_eq_integral {Ω : Set 𝕏} (hΩ : MeasurableSet Ω) (u : 𝕏 → ℜ) (x : 𝕏) :
    euclidTeodorescu Ω u x = (𝔉).symm
      (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator u y)
          y) := by
  rw [euclidTeodorescu, ← integral_neg, ← integral_indicator hΩ]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ Ω
  · simp only [indicator_of_mem hy, cliffordCoordinates_apply, fundamentalSolution_sub_comm y x,
      neg_mul, map_neg, neg_neg]
  · simp [indicator_of_notMem hy, cliffordCoordinates_apply]

/-- **[BDeSLES09, Theorem 3] (Teodorescu inversion)**: for `u` of class `C¹` on an open `Ω` and
integrable there, `T_Ω[u]` is of class `C¹` in `Ω` and `∂_X T_Ω[u] = u` in `Ω`. -/
theorem euclidTeodorescu_spec (hn : 2 ≤ n + 1) {Ω : Set 𝕏} (hΩ : IsOpen Ω) {u : 𝕏 → ℜ}
    (hu : CliffordContDiffOn 1 u Ω) (hui : Integrable (Ω.indicator (cliffordCoordinates u))) :
    CliffordContDiffOn 1 (euclidTeodorescu Ω u) Ω ∧
      ∀ x ∈ Ω, smoothDirac (euclidTeodorescu Ω u) x = u x := by
  have e : euclidTeodorescu Ω u = fun x => (𝔉).symm
      (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ω.indicator u y)
          y) :=
    funext (euclidTeodorescu_eq_integral hΩ.measurableSet u)
  rw [e]
  exact smoothDirac_integral_fundamentalSolution_mul_indicator hn hΩ hu hui

/-- A continuous function on a neighbourhood of `closure Ω⁺` is integrable on `Ω⁺`. -/
theorem integrable_indicator_domainInner {D : SmoothDomain (n + 1)} {U : Set 𝕏}
    (hsub : closure (domainInner D) ⊆ U) {u : 𝕏 → ℜ}
    (hu : ContinuousOn (cliffordCoordinates u) U) :
    Integrable ((domainInner D).indicator (cliffordCoordinates u)) :=
  (integrable_indicator_iff (isOpen_domainInner D).measurableSet).2
    (((hu.mono hsub).integrableOn_compact (isCompact_closure_domainInner D)).mono_set
        subset_closure)

/-- **[BDeSLES09, Theorem 1, (5)] (Cauchy integral formula)**: for `f` monogenic in `Ω⁺` and of
class `C¹` near `closure Ω⁺`, `∫_{∂Ω} E(Y − X) n_Y f(Y) dS(Y) = f(X)` in `Ω⁺`. -/
theorem boundaryFlux_eq_of_monogenic (D : SmoothDomain (n + 1)) {x : 𝕏} (hx : x ∈ domainInner D)
    {f : 𝕏 → ℜ} {U : Set 𝕏} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hmon : ∀ y ∈ domainInner D, smoothDirac f y = 0) :
    boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x := by
  rw [cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub D hx hU hsub hf,
    setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      simp [cliffordCoordinates_apply, hmon y hy], sub_zero]

/-- **[BDeSLES09, Theorem 1]**: the Cauchy integral vanishes in `Ω⁻`. -/
theorem boundaryFlux_eq_zero_of_monogenic (D : SmoothDomain (n + 1)) {x : 𝕏}
    (hx : x ∈ domainOuter D) {f : 𝕏 → ℜ} {U : Set 𝕏} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hmon : ∀ y ∈ domainInner D, smoothDirac f y = 0) :
    boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) f = 0 := by
  have h := boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter D hx hU hsub hf
  rwa [setIntegral_eq_zero_of_forall_eq_zero fun y hy => by
      simp [cliffordCoordinates_apply, hmon y hy], sub_zero] at h

/-- **[BDeSLES09, (8)] (the Clifford–Koppelman formula)**: for `g` of class `C¹` near
`closure Ω⁺` and `X ∈ Ω⁺`, `∫_{∂Ω} E(Y − X) dσ_Y g(Y) − ∫_Ω E(Y − X) ∂_Y g(Y) dV(Y)
− ∂_X ∫_Ω E(Y − X) g(Y) dV(Y) = 2 g(X)`. -/
theorem euclidKoppelman (hn : 2 ≤ n + 1) (D : SmoothDomain (n + 1)) {x : 𝕏}
    (hx : x ∈ domainInner D) {g : 𝕏 → ℜ} {U : Set 𝕏} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) (hg : CliffordContDiffOn 1 g U) :
    boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x)) g -
        (∫ y in domainInner D, 𝔉 (fundamentalSolution (n + 1) (y - x) * smoothDirac g y)) -
      𝔉 (smoothDirac (fun x' => (𝔉).symm
        (∫ y in domainInner D, 𝔉 (fundamentalSolution (n + 1) (y - x') * g y))) x) =
      (2 : ℝ) • 𝔉 (g x) := by
  have hBP := cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub D hx hU hsub hg
  obtain ⟨hC, hT⟩ := euclidTeodorescu_spec hn (isOpen_domainInner D) (hg.mono
    (subset_closure.trans hsub)) (integrable_indicator_domainInner hsub (hg.continuousOn))
  have hd : DifferentiableAt ℝ (cliffordCoordinates (euclidTeodorescu (domainInner D) g)) x :=
    (hC.differentiableOn one_ne_zero x hx).differentiableAt ((isOpen_domainInner D).mem_nhds hx)
  have e : (fun x' => (𝔉).symm
      (∫ y in domainInner D, 𝔉 (fundamentalSolution (n + 1) (y - x') * g y))) =
      fun x' => -euclidTeodorescu (domainInner D) g x' := funext fun x' => by
    rw [euclidTeodorescu, map_neg, neg_neg]
  rw [e, smoothDirac_neg_apply hd, hT x hx, map_neg]
  simp only [cliffordCoordinates_apply] at hBP
  have key : ∀ a b : EuclideanCliffordCoordinates (n + 1), a = b → b - -a = (2 : ℝ) • a := by
    rintro a b rfl; module
  exact key _ _ hBP

end Euclid

/-! ## `ℂ_{2n}`-valued functions: the Teodorescu operators `T`, `T|` -/

section Hermitean

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))
local notation "𝔠" => EuclideanCliffordCoordinates (n + 1 + n + 1)

/-! ### The Dirac operators through a derivative -/

/-- `∂_X f(x)` read off the derivative `L` of the coordinates of `f` at `x`:
`Σᵢ eᵢ (L eᵢ)`. -/
private def diracOfDeriv (L : 𝔼 →L[ℝ] 𝔠) : ℛ :=
  ∑ i, CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector i) •
    (𝔈).symm (L (Pi.single i 1))

private theorem diracOfDeriv_add (L M : 𝔼 →L[ℝ] 𝔠) :
    diracOfDeriv (L + M) = diracOfDeriv L + diracOfDeriv M := by
  simp only [diracOfDeriv, add_apply, map_add, smul_add, Finset.sum_add_distrib]

private theorem diracOfDeriv_neg (L : 𝔼 →L[ℝ] 𝔠) : diracOfDeriv (-L) = -diracOfDeriv L := by
  simp only [diracOfDeriv, neg_apply, map_neg, smul_neg, Finset.sum_neg_distrib]

private theorem diracOfDeriv_smul (a : ℝ) (L : 𝔼 →L[ℝ] 𝔠) :
    diracOfDeriv (a • L) = a • diracOfDeriv L := by
  simp only [diracOfDeriv, smul_apply, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

private theorem smoothDirac_eq_diracOfDeriv {f : 𝔼 → ℛ} {L : 𝔼 →L[ℝ] 𝔠} {x : 𝔼}
    (h : HasFDerivAt (cliffordCoordinates f) L x) : smoothDirac f x = diracOfDeriv L := by
  simp only [smoothDirac, diracOfDeriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smoothPartial_eq_fderiv i h.differentiableAt]
  change _ • (𝔈).symm (fderiv ℝ (cliffordCoordinates f) x _) = _
  rw [h.fderiv]

private theorem rotDirac_eq_diracOfDeriv (s : 𝕊) {f : 𝔼 → ℛ} {L : 𝔼 →L[ℝ] 𝔠} {x : 𝔼}
    (h : HasFDerivAt (cliffordCoordinates f) L x) :
    rotDirac s f x =
      spinAd s (diracOfDeriv ((spinAdCoord (star s)).toContinuousLinearMap.comp L)) := by
  rw [rotDirac, smoothDirac_eq_diracOfDeriv]
  rw [cliffordCoordinates_spinAd]
  exact (spinAdCoord (star s)).toContinuousLinearMap.hasFDerivAt.comp x h

theorem hasFDerivAt_parts_smul_add {F G : 𝔼 → 𝔸} {x : 𝔼} (z w : ℂ)
    {L₁ L₂ L₃ L₄ : 𝔼 →L[ℝ] 𝔠}
    (h₁ : HasFDerivAt (cliffordCoordinates (reF F)) L₁ x)
    (h₂ : HasFDerivAt (cliffordCoordinates (imF F)) L₂ x)
    (h₃ : HasFDerivAt (cliffordCoordinates (reF G)) L₃ x)
    (h₄ : HasFDerivAt (cliffordCoordinates (imF G)) L₄ x) :
    HasFDerivAt (cliffordCoordinates (reF fun y => z • F y + w • G y))
        (z.re • L₁ - z.im • L₂ + (w.re • L₃ - w.im • L₄)) x ∧
      HasFDerivAt (cliffordCoordinates (imF fun y => z • F y + w • G y))
        (z.re • L₂ + z.im • L₁ + (w.re • L₄ + w.im • L₃)) x := by
  have e₁ : cliffordCoordinates (reF fun y => z • F y + w • G y) = fun y =>
      z.re • cliffordCoordinates (reF F) y - z.im • cliffordCoordinates (imF F) y +
        (w.re • cliffordCoordinates (reF G) y - w.im • cliffordCoordinates (imF G) y) := by
    funext y
    simp only [cliffordCoordinates_apply, reF, imF, map_add, complexifyRe_smul, map_sub, map_smul]
  have e₂ : cliffordCoordinates (imF fun y => z • F y + w • G y) = fun y =>
      z.re • cliffordCoordinates (imF F) y + z.im • cliffordCoordinates (reF F) y +
        (w.re • cliffordCoordinates (imF G) y + w.im • cliffordCoordinates (reF G) y) := by
    funext y
    simp only [cliffordCoordinates_apply, reF, imF, map_add, complexifyIm_smul, map_smul]
  rw [e₁, e₂]
  constructor
  · convert ((h₁.const_smul z.re).sub (h₂.const_smul z.im)).add
      ((h₃.const_smul w.re).sub (h₄.const_smul w.im)) using 1
  · convert ((h₂.const_smul z.re).add (h₁.const_smul z.im)).add
      ((h₄.const_smul w.re).add (h₃.const_smul w.im)) using 1

theorem PartsDifferentiableAt.smul_add {F G : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x)
    (hG : PartsDifferentiableAt G x) (z w : ℂ) :
    PartsDifferentiableAt (fun y => z • F y + w • G y) x := by
  obtain ⟨h₁, h₂⟩ := hasFDerivAt_parts_smul_add z w hF.1.hasFDerivAt hF.2.hasFDerivAt
    hG.1.hasFDerivAt hG.2.hasFDerivAt
  exact ⟨h₁.differentiableAt, h₂.differentiableAt⟩

private theorem cplx_smul_add (z w : ℂ) (a b c d : ℛ) :
    z • cplx a b + w • cplx c d =
      cplx (z.re • a - z.im • b + (w.re • c - w.im • d))
        (z.re • b + z.im • a + (w.re • d + w.im • c)) := by
  refine complexify_ext ?_ ?_ <;>
    simp only [map_add, complexifyRe_smul, complexifyIm_smul, complexifyRe_cplx,
      complexifyIm_cplx]

/-- **`∂_X` is complex linear** at a point where the parts are differentiable. -/
theorem cDirac_smul_add {F G : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x)
    (hG : PartsDifferentiableAt G x) (z w : ℂ) :
    cDirac (fun y => z • F y + w • G y) x = z • cDirac F x + w • cDirac G x := by
  obtain ⟨h₁, h₂⟩ := hasFDerivAt_parts_smul_add z w hF.1.hasFDerivAt hF.2.hasFDerivAt
    hG.1.hasFDerivAt hG.2.hasFDerivAt
  rw [cDirac, cDirac, cDirac, smoothDirac_eq_diracOfDeriv h₁, smoothDirac_eq_diracOfDeriv h₂,
    smoothDirac_eq_diracOfDeriv hF.1.hasFDerivAt, smoothDirac_eq_diracOfDeriv hF.2.hasFDerivAt,
    smoothDirac_eq_diracOfDeriv hG.1.hasFDerivAt, smoothDirac_eq_diracOfDeriv hG.2.hasFDerivAt,
    cplx_smul_add]
  simp only [diracOfDeriv_add, sub_eq_add_neg, diracOfDeriv_neg, diracOfDeriv_smul]

/-- **`∂_{X|}` is complex linear** at a point where the parts are differentiable. -/
theorem cDiracJ_smul_add {F G : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x)
    (hG : PartsDifferentiableAt G x) (z w : ℂ) :
    cDiracJ (fun y => z • F y + w • G y) x = z • cDiracJ F x + w • cDiracJ G x := by
  obtain ⟨h₁, h₂⟩ := hasFDerivAt_parts_smul_add z w hF.1.hasFDerivAt hF.2.hasFDerivAt
    hG.1.hasFDerivAt hG.2.hasFDerivAt
  rw [cDiracJ, cDiracJ, cDiracJ, rotDirac_eq_diracOfDeriv _ h₁, rotDirac_eq_diracOfDeriv _ h₂,
    rotDirac_eq_diracOfDeriv _ hF.1.hasFDerivAt, rotDirac_eq_diracOfDeriv _ hF.2.hasFDerivAt,
    rotDirac_eq_diracOfDeriv _ hG.1.hasFDerivAt, rotDirac_eq_diracOfDeriv _ hG.2.hasFDerivAt,
    cplx_smul_add]
  simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.comp_neg, diracOfDeriv_add, sub_eq_add_neg, diracOfDeriv_neg,
    diracOfDeriv_smul, map_add, map_smul, map_neg]

/-! ### `T` and `T|` -/

/-- Both parts of a `ℂ_{2n}`-valued function are integrable on `Ω`. -/
def PartsIntegrableOn (u : 𝔼 → 𝔸) (Ω : Set 𝔼) : Prop :=
  Integrable (Ω.indicator (cliffordCoordinates (reF u))) ∧
    Integrable (Ω.indicator (cliffordCoordinates (imF u)))

/-- **`T_Ω[u](X) = −∫_Ω E(Y − X) u(Y) dV(Y)`** on `ℂ_{2n}`-valued functions [BDeSLES09, (7)]. -/
def cTeod (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  -cInt (volume.restrict Ω) (fun y => (1 : ℂ) ⊗ₜ fundamentalSolution _ (y - x) * u y)

/-- **`T|_Ω[u](X) = −∫_Ω E|(Y − X) u(Y) dV(Y)`** [BDeSLES09, (10)], `E| = s_J E s̄_J`. -/
def cTeodJ (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  -cInt (volume.restrict Ω)
    (fun y => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (y - x) * u y)

theorem cInt_one_tmul_mul {α : Type*} [MeasurableSpace α] (μ : Measure α) (K : α → ℛ)
    (u : α → 𝔸) : cInt μ (fun a => (1 : ℂ) ⊗ₜ K a * u a) =
      cplx ((𝔈).symm (∫ a, 𝔈 (K a * reF u a) ∂μ)) ((𝔈).symm (∫ a, 𝔈 (K a * imF u a) ∂μ)) := by
  rw [cInt_congr fun a => one_tmul_mul_eq_cplx _ _, cInt_cplx]
  rfl

theorem reF_cTeod (Ω : Set 𝔼) (u : 𝔼 → 𝔸) :
    reF (cTeod Ω u) = euclidTeodorescu Ω (reF u) ∧
      imF (cTeod Ω u) = euclidTeodorescu Ω (imF u) := by
  constructor <;> funext x <;>
    simp only [reF, imF, cTeod, cInt_one_tmul_mul, neg_cplx, complexifyRe_cplx, complexifyIm_cplx,
      euclidTeodorescu, map_neg]

/-- `T|_Ω[v] = s_J T_Ω[s̄_J v s_J] s̄_J` on the real parts. -/
theorem euclidTeodorescu_rot (s : 𝕊) (Ω : Set 𝔼) (v : 𝔼 → ℛ) (x : 𝔼) :
    (𝔈).symm (-∫ y in Ω, 𝔈 (rotFundamentalSolution s (y - x) * v y)) =
      spinAd s (euclidTeodorescu Ω (fun y => spinAd (star s) (v y)) x) := by
  have e : ∀ y, 𝔈 (rotFundamentalSolution s (y - x) * v y) =
      spinAdCoord s (𝔈 (fundamentalSolution _ (y - x) * spinAd (star s) (v y))) := fun y => by
    rw [spinAdCoord_apply, spinAd_mul, spinAd_spinAd_star]; rfl
  simp_rw [e]
  rw [ContinuousLinearEquiv.integral_comp_comm, ← map_neg, euclidTeodorescu]
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, ← spinAdCoord_apply, LinearEquiv.apply_symm_apply]

private theorem reF_cTeodJ (Ω : Set 𝔼) (u : 𝔼 → 𝔸) :
    reF (cTeodJ Ω u) = (fun x => spinAd (sJSpin n)
        (euclidTeodorescu Ω (fun y => spinAd (star (sJSpin n)) (reF u y)) x)) ∧
      imF (cTeodJ Ω u) = (fun x => spinAd (sJSpin n)
        (euclidTeodorescu Ω (fun y => spinAd (star (sJSpin n)) (imF u y)) x)) := by
  constructor <;> funext x <;>
    simp only [reF, imF, cTeodJ, cInt_one_tmul_mul, neg_cplx, complexifyRe_cplx,
      complexifyIm_cplx, ← map_neg] <;> exact euclidTeodorescu_rot _ _ _ _

private theorem integrable_indicator_spinAd (s : 𝕊) {Ω : Set 𝔼} {v : 𝔼 → ℛ}
    (hv : Integrable (Ω.indicator (cliffordCoordinates v))) :
    Integrable (Ω.indicator (cliffordCoordinates fun y => spinAd s (v y))) := by
  rw [cliffordCoordinates_spinAd, show (fun y => spinAdCoord s (cliffordCoordinates v y)) =
    (spinAdCoord s) ∘ cliffordCoordinates v from rfl, indicator_comp_of_zero (map_zero _)]
  exact (spinAdCoord s).toContinuousLinearMap.integrable_comp hv

/-- `∂_s (s T[s̄ v s] s̄) = v`, `C¹`, in `Ω`. -/
private theorem rotTeodorescu_spec (s : 𝕊) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {v : 𝔼 → ℛ}
    (hv : CliffordContDiffOn 1 v Ω) (hvi : Integrable (Ω.indicator (cliffordCoordinates v))) :
    CliffordContDiffOn 1
        (fun x => spinAd s (euclidTeodorescu Ω (fun y => spinAd (star s) (v y)) x)) Ω ∧
      ∀ x ∈ Ω, rotDirac s (fun x => spinAd s
        (euclidTeodorescu Ω (fun y => spinAd (star s) (v y)) x)) x = v x := by
  obtain ⟨hC, hT⟩ := euclidTeodorescu_spec (n := n + 1 + n) (by omega) hΩ
    (cliffordContDiffOn_spinAd (star s) hv) (integrable_indicator_spinAd (star s) hvi)
  refine ⟨cliffordContDiffOn_spinAd s hC, fun x hx => ?_⟩
  simp only [rotDirac, spinAd_star_spinAd]
  rw [hT x hx, spinAd_spinAd_star]

/-- **[BDeSLES09, Theorem 3] on `ℂ_{2n}`-valued functions**: `T_Ω[u]` is `C¹` and
`∂_X T_Ω[u] = u` in `Ω`. -/
theorem cTeod_spec {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω)
    (hui : PartsIntegrableOn u Ω) :
    PartsContDiffOn (cTeod Ω u) Ω ∧ ∀ x ∈ Ω, cDirac (cTeod Ω u) x = u x := by
  obtain ⟨hre, him⟩ := reF_cTeod Ω u
  obtain ⟨hC₁, hT₁⟩ := euclidTeodorescu_spec (n := n + 1 + n) (by omega) hΩ hu.re hui.1
  obtain ⟨hC₂, hT₂⟩ := euclidTeodorescu_spec (n := n + 1 + n) (by omega) hΩ hu.im hui.2
  refine ⟨⟨hre ▸ hC₁, him ▸ hC₂⟩, fun x hx => ?_⟩
  rw [cDirac, hre, him, hT₁ x hx, hT₂ x hx]
  exact cplx_re_im _

/-- **[BDeSLES09, Theorem 5] (twisted Teodorescu inversion)**: `T|_Ω[u]` is `C¹` and
`∂_{X|} T|_Ω[u] = u` in `Ω`. -/
theorem cTeodJ_spec {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω)
    (hui : PartsIntegrableOn u Ω) :
    PartsContDiffOn (cTeodJ Ω u) Ω ∧ ∀ x ∈ Ω, cDiracJ (cTeodJ Ω u) x = u x := by
  obtain ⟨hre, him⟩ := reF_cTeodJ Ω u
  obtain ⟨hC₁, hT₁⟩ := rotTeodorescu_spec (sJSpin n) hΩ hu.re hui.1
  obtain ⟨hC₂, hT₂⟩ := rotTeodorescu_spec (sJSpin n) hΩ hu.im hui.2
  refine ⟨⟨hre ▸ hC₁, him ▸ hC₂⟩, fun x hx => ?_⟩
  rw [cDiracJ, hre, him, hT₁ x hx, hT₂ x hx]
  exact cplx_re_im _

theorem PartsContDiffOn.partsDifferentiableAt {F : 𝔼 → 𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω)
    (hF : PartsContDiffOn F Ω) {x : 𝔼} (hx : x ∈ Ω) : PartsDifferentiableAt F x :=
  ⟨(hF.re.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx),
    (hF.im.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)⟩

/-! ### The Hermitean Teodorescu operators -/

/-- **`𝒯^{(1)}_Ω = (−1)^{n(n+1)/2}(2i)ⁿ(−T_Ω − iT|_Ω)`** [BDeSLES09, §4]. -/
def hermTeod₁ (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  hermConst n • (-cTeod Ω u x - Complex.I • cTeodJ Ω u x)

/-- **`𝒯^{(2)}_Ω = (−1)^{n(n+1)/2}(2i)ⁿ(T_Ω − iT|_Ω)`** [BDeSLES09, §4]. -/
def hermTeod₂ (Ω : Set 𝔼) (u : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  hermConst n • (cTeod Ω u x - Complex.I • cTeodJ Ω u x)

theorem hermTeod₁_eq_smul_add (Ω : Set 𝔼) (u : 𝔼 → 𝔸) : hermTeod₁ Ω u =
    fun x => (-hermConst n) • cTeod Ω u x + (-(hermConst n * Complex.I)) • cTeodJ Ω u x := by
  funext x; simp only [hermTeod₁]; module

theorem hermTeod₂_eq_smul_add (Ω : Set 𝔼) (u : 𝔼 → 𝔸) : hermTeod₂ Ω u =
    fun x => hermConst n • cTeod Ω u x + (-(hermConst n * Complex.I)) • cTeodJ Ω u x := by
  funext x; simp only [hermTeod₂]; module

/-- **[BDeSLES09, Theorem 7] (Hermitean Teodorescu inversion)**: for `u` of class `C¹` on an open
`Ω` and integrable there, in `Ω`:
(i) `∂_Z 𝒯^{(1)}[u] + ∂_{Z†} 𝒯^{(2)}[u] = (−1)^{n(n+1)/2}(2i)ⁿ u`;
(ii) `∂_{Z†} 𝒯^{(1)}[u] + ∂_Z 𝒯^{(2)}[u] = 0`. -/
theorem hermTeod_spec {Ω : Set 𝔼} (hΩ : IsOpen Ω) {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω)
    (hui : PartsIntegrableOn u Ω) {x : 𝔼} (hx : x ∈ Ω) :
    hDiracZ (hermTeod₁ Ω u) x + hDiracZDagger (hermTeod₂ Ω u) x = hermConst n • u x ∧
      hDiracZDagger (hermTeod₁ Ω u) x + hDiracZ (hermTeod₂ Ω u) x = 0 := by
  obtain ⟨hC, hT⟩ := cTeod_spec hΩ hu hui
  obtain ⟨hCJ, hTJ⟩ := cTeodJ_spec hΩ hu hui
  have hd := hC.partsDifferentiableAt hΩ hx
  have hdJ := hCJ.partsDifferentiableAt hΩ hx
  simp only [hDiracZ, hDiracZDagger, hermTeod₁_eq_smul_add, hermTeod₂_eq_smul_add,
    cDirac_smul_add hd hdJ, cDiracJ_smul_add hd hdJ, hT x hx, hTJ x hx]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

end Hermitean

/-! ## Cauchy and Borel–Pompeiu formulae for `ℂ_{2n}`-valued functions -/

section HermiteanCauchy

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))

variable {D : SmoothDomain (n + 1 + n + 1)} {U : Set (EuclideanPoint (n + 1 + n + 1))}

/-- **The Cauchy–Bitsadze operator** `C_{∂Ω}[g](X) = ∫_{∂Ω} E(Y − X) dσ_Y g(Y)` on
`ℂ_{2n}`-valued functions [BDeSLES09, (5)]. -/
def cCauchyB (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 :=
  hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ) * g (𝔢 ζ))

/-- **The twisted Cauchy–Bitsadze operator** `C|_{∂Ω}[g](X) = ∫_{∂Ω} E|(Y − X) dσ_{Y|} g(Y)`,
`dσ_{Y|} = s_J ν s̄_J dS` [BDeSLES09, (9)]. -/
def cCauchyBJ (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 :=
  hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) *
    rotNormal D (sJSpin n) ζ) * g (𝔢 ζ))

private theorem hVol_eq_zero {F : 𝔼 → 𝔸} (h : ∀ x ∈ domainInner D, F x = 0) : hVol D F = 0 :=
  cInt_eq_zero_of_ae ((ae_restrict_iff' (isOpen_domainInner D).measurableSet).2
    (Eventually.of_forall h))

/-- **[BDeSLES09, Theorem 2, (6)] on `ℂ_{2n}`-valued functions**:
`C_{∂Ω}[g] + T_Ω[∂_X g] = g` in `Ω⁺`. -/
theorem cCauchyB_add_cTeod (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    cCauchyB D g Y + cTeod (domainInner D) (cDirac g) Y = g Y := by
  rw [← cCP_inner hY hU hsub hg, sub_eq_add_neg]; rfl

/-- **[BDeSLES09, Theorem 6, (11)] (twisted Borel–Pompeiu formula)**:
`C|_{∂Ω}[g] + T|_Ω[∂_{X|} g] = g` in `Ω⁺`. -/
theorem cCauchyBJ_add_cTeodJ (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    cCauchyBJ D g Y + cTeodJ (domainInner D) (cDiracJ g) Y = g Y := by
  rw [← cCPJ_inner hY hU hsub hg, sub_eq_add_neg]; rfl

/-- **[BDeSLES09, Theorem 1] on `ℂ_{2n}`-valued functions**: `C_{∂Ω}[f] = f` in `Ω⁺` for `f`
`∂_X`-monogenic. -/
private theorem cCauchyB_eq (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hmon : ∀ x ∈ domainInner D, cDirac f x = 0) {Y : 𝔼}
    (hY : Y ∈ domainInner D) : cCauchyB D f Y = f Y := by
  have h := cCP_inner hY hU hsub hf
  rwa [hVol_eq_zero fun x hx => by rw [hmon x hx, mul_zero], sub_zero] at h

/-- **[BDeSLES09, Theorem 4, (9)] (twisted Cauchy integral formula)**: `C|_{∂Ω}[f] = f` in `Ω⁺`
for `f` `∂_{X|}`-monogenic in `Ω⁺` and of class `C¹` near `closure Ω⁺`. -/
theorem cCauchyBJ_eq (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hmon : ∀ x ∈ domainInner D, cDiracJ f x = 0) {Y : 𝔼}
    (hY : Y ∈ domainInner D) : cCauchyBJ D f Y = f Y := by
  have h := cCPJ_inner hY hU hsub hf
  rwa [hVol_eq_zero fun x hx => by rw [hmon x hx, mul_zero], sub_zero] at h

/-! ### Linearity of `T`, `T|` on `Ω⁺` -/

private theorem integrableOn_kernelJ_mul' {Y : 𝔼} (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ}
    (hf : ContinuousOn (fun x => 𝔈 (f x)) U) :
    IntegrableOn (fun x => 𝔈 (rotFundamentalSolution (sJSpin n) (x - Y) * f x)) (domainInner D) :=
        by
  refine ((spinAdCoord (sJSpin n)).toContinuousLinearMap.integrable_comp
    (integrableOn_kernel_mul (Y := Y) hsub (continuousOn_coord_spinAd (star (sJSpin n)) hf))).congr
      (Eventually.of_forall fun x => ?_)
  simp only [ContinuousLinearEquiv.coe_coe, spinAdCoord_apply, spinAd_mul, spinAd_spinAd_star]
  rfl

theorem cInt_kernel_mul {Y : 𝔼} (hsub : closure (domainInner D) ⊆ U) {F : 𝔼 → 𝔸}
    (hF : CCont U F) :
    CInt (volume.restrict (domainInner D))
      (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * F x) :=
  (cInt_cplx_of (integrableOn_kernel_mul hsub hF.1) (integrableOn_kernel_mul hsub hF.2)).congr
    fun _ => (one_tmul_mul_eq_cplx _ _).symm

theorem cInt_kernelJ_mul {Y : 𝔼} (hsub : closure (domainInner D) ⊆ U) {F : 𝔼 → 𝔸}
    (hF : CCont U F) :
    CInt (volume.restrict (domainInner D))
      (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * F x) :=
  (cInt_cplx_of (integrableOn_kernelJ_mul' hsub hF.1) (integrableOn_kernelJ_mul' hsub hF.2)).congr
    fun _ => (one_tmul_mul_eq_cplx _ _).symm

theorem cTeod_smul_add {Y : 𝔼} (hsub : closure (domainInner D) ⊆ U) {p q : 𝔼 → 𝔸}
    (hp : CCont U p) (hq : CCont U q) (a b : ℂ) :
    cTeod (domainInner D) (fun y => a • p y + b • q y) Y =
      a • cTeod (domainInner D) p Y + b • cTeod (domainInner D) q Y := by
  have hp' := cInt_kernel_mul (Y := Y) hsub hp
  have hq' := cInt_kernel_mul (Y := Y) hsub hq
  simp only [cTeod, mul_add, mul_smul_comm]
  rw [cInt_add (hp'.smul a) (hq'.smul b), cInt_smul _ hp', cInt_smul _ hq']
  module

theorem cTeodJ_smul_add {Y : 𝔼} (hsub : closure (domainInner D) ⊆ U) {p q : 𝔼 → 𝔸}
    (hp : CCont U p) (hq : CCont U q) (a b : ℂ) :
    cTeodJ (domainInner D) (fun y => a • p y + b • q y) Y =
      a • cTeodJ (domainInner D) p Y + b • cTeodJ (domainInner D) q Y := by
  have hp' := cInt_kernelJ_mul (Y := Y) hsub hp
  have hq' := cInt_kernelJ_mul (Y := Y) hsub hq
  simp only [cTeodJ, mul_add, mul_smul_comm]
  rw [cInt_add (hp'.smul a) (hq'.smul b), cInt_smul _ hp', cInt_smul _ hq']
  module

/-- **[BDeSLES09, §4], p. 9**: `𝒯^{(1)}_Ω[u](Z) = −∫_Ω 𝓔(W − Z) u(W) dW`, for `u` continuous near
`closure Ω⁺` (`dW = (−1)^{n(n+1)/2}(2i)ⁿ dV`). -/
theorem hermTeod₁_eq_integral (hsub : closure (domainInner D) ⊆ U) {u : 𝔼 → 𝔸} (hu : CCont U u)
    (Y : 𝔼) : hermTeod₁ (domainInner D) u Y = -hVolW D (fun x => hermKernel (x - Y) * u x) := by
  have h₁ := cInt_kernel_mul (Y := Y) hsub hu
  have h₂ := cInt_kernelJ_mul (Y := Y) hsub hu
  have e : (fun x => hermKernel (x - Y) * u x) = fun x =>
      (-1 : ℂ) • ((1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * u x) +
        (-Complex.I) • ((1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * u x) := by
    funext x; rw [hermKernel, neg_mul_tmul, add_mul, smul_mul_assoc]; module
  rw [hermTeod₁, hVolW, hVol, e, cInt_add (h₁.smul _) (h₂.smul _), cInt_smul _ h₁, cInt_smul _ h₂,
    cTeod, cTeodJ]
  module

/-- **[BDeSLES09, §4], p. 9**: `𝒯^{(2)}_Ω[u](Z) = −∫_Ω 𝓔†(W − Z) u(W) dW`. -/
theorem hermTeod₂_eq_integral (hsub : closure (domainInner D) ⊆ U) {u : 𝔼 → 𝔸} (hu : CCont U u)
    (Y : 𝔼) : hermTeod₂ (domainInner D) u Y = -hVolW D (fun x => hermKernelDagger (x - Y) * u x)
        := by
  have h₁ := cInt_kernel_mul (Y := Y) hsub hu
  have h₂ := cInt_kernelJ_mul (Y := Y) hsub hu
  have e : (fun x => hermKernelDagger (x - Y) * u x) = fun x =>
      (1 : ℂ) • ((1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * u x) +
        (-Complex.I) • ((1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * u x) := by
    funext x; rw [hermKernelDagger, sub_mul, smul_mul_assoc]; module
  rw [hermTeod₂, hVolW, hVol, e, cInt_add (h₁.smul _) (h₂.smul _), cInt_smul _ h₁, cInt_smul _ h₂,
    cTeod, cTeodJ]
  module

/-! ### The Hermitean Cauchy–Bitsadze operators -/

/-- **`𝒞^{(1)}_{∂Ω}[g](Z) = ∫_{∂Ω} (𝓔(W − Z) dσ_W − 𝓔†(W − Z) dσ_W†) g(W)`**, the first entry of
`∫_{∂Ω} 𝓔(W − Z) dΣ G₀` [BDeSLES09, §4, p. 10]. -/
def hermCauchyB₁ (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 :=
  (matrixCauchy D (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y).1

/-- **`𝒞^{(2)}_{∂Ω}[g](Z) = ∫_{∂Ω} (𝓔†(W − Z) dσ_W − 𝓔(W − Z) dσ_W†) g(W)`**, the second entry. -/
def hermCauchyB₂ (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) : 𝔸 :=
  (matrixCauchy D (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y).2

theorem hermCauchyB₁_eq_integral (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) :
    hermCauchyB₁ D g Y = hIntegral D (fun ζ => (hermKernel (𝔢 ζ - Y) * hermSurface D ζ -
      hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢 ζ)) := by
  simp only [hermCauchyB₁, matrixCauchy, circMul, mul_zero, add_zero]
  congr 1; funext ζ; congr 1; rw [mul_neg_tmul]; exact (sub_eq_add_neg _ _).symm

theorem hermCauchyB₂_eq_integral (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (Y : 𝔼) :
    hermCauchyB₂ D g Y = hIntegral D (fun ζ => (hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ -
      hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ) * g (𝔢 ζ)) := by
  simp only [hermCauchyB₂, matrixCauchy, circMul, mul_zero, zero_add]
  congr 1; funext ζ; congr 1; rw [mul_neg_tmul]; exact neg_add_eq_sub _ _

/-- `𝒞^{(1)}_{∂Ω} = ½(−1)^{n(n+1)/2}(2i)ⁿ(C_{∂Ω} + C|_{∂Ω})` and
`𝒞^{(2)}_{∂Ω} = ½(−1)^{n(n+1)/2}(2i)ⁿ(C|_{∂Ω} − C_{∂Ω})`. -/
theorem hermCauchyB_eq (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    hermCauchyB₁ D g Y = (hermConst n / 2) • (cCauchyB D g Y + cCauchyBJ D g Y) ∧
      hermCauchyB₂ D g Y = (hermConst n / 2) • (cCauchyBJ D g Y - cCauchyB D g Y) := by
  have sA := cInt_kernel_surface hY hsub hg
  have sB := cInt_kernelJ_surface hY hsub hg
  simp only [hermCauchyB₁, hermCauchyB₂, matrixCauchy, matrixIntegrand_eq', mul_zero, sub_zero,
    add_zero, cCauchyB, cCauchyBJ, hIntegral_eq_cInt]
  rw [cInt_smul _ (sA.add sB), cInt_add sA sB, cInt_smul _ (sA.neg.add sB), cInt_add sA.neg sB,
    cInt_neg]
  constructor
  · rfl
  · congr 1; abel

/-- **[BDeSLES09, Theorem 8] (Hermitean Borel–Pompeiu formula)**: for `g` of class `C¹` near
`closure Ω⁺` and `Z ∈ Ω⁺`,
(i) `𝒞^{(1)}[g] + 𝒯^{(1)}[∂_W g] + 𝒯^{(2)}[∂_W† g] = (−1)^{n(n+1)/2}(2i)ⁿ g`;
(ii) `𝒞^{(2)}[g] + 𝒯^{(1)}[∂_W† g] + 𝒯^{(2)}[∂_W g] = 0`. -/
theorem hermBorelPompeiu (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hermCauchyB₁ D g Y + hermTeod₁ (domainInner D) (hDiracZ g) Y +
        hermTeod₂ (domainInner D) (hDiracZDagger g) Y = hermConst n • g Y ∧
      hermCauchyB₂ D g Y + hermTeod₁ (domainInner D) (hDiracZDagger g) Y +
        hermTeod₂ (domainInner D) (hDiracZ g) Y = 0 := by
  obtain ⟨h₁, h₂⟩ := hermCauchyB_eq hsub hg (notMem_domainBoundary_of_mem_domainInner D hY)
  have hp := cCont_cDirac hU hg
  have hq := cCont_cDiracJ hU hg
  have eZ : hDiracZ g = fun y => (-(1 / 4 : ℂ)) • cDirac g y + (Complex.I / 4) • cDiracJ g y := by
    funext y; simp only [hDiracZ]; module
  have eZd : hDiracZDagger g = fun y => (1 / 4 : ℂ) • cDirac g y + (Complex.I / 4) • cDiracJ g y
      := by
    funext y; simp only [hDiracZDagger]; module
  have hBP := cCauchyB_add_cTeod hU hsub hg hY
  have hBPJ := cCauchyBJ_add_cTeodJ hU hsub hg hY
  simp only [hermTeod₁, hermTeod₂, eZ, eZd, cTeod_smul_add hsub hp hq, cTeodJ_smul_add hsub hp hq,
    h₁, h₂]
  rw [eq_sub_of_add_eq hBP, eq_sub_of_add_eq hBPJ]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem hermConst_ne_zero : hermConst n ≠ 0 := by
  rw [hermConst]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by simp))

/-- **[BDeSLES09, §4, p. 10], the printed `dσ_W†`, is false**: printed as
`dσ_W† = −¼(−1)^{n(n+1)/2}(2i)ⁿ(dσ_Y − i dσ_{Y|}) = Σⱼ 𝔣ⱼ† dŵⱼ`, the line of `dσ_W` repeated, whereas
`dσ_W† = −¼(−1)^{n(n+1)/2}(2i)ⁿ(dσ_Y + i dσ_{Y|}) = Σⱼ 𝔣ⱼ dŵⱼᶜ` ([BDKDeSPS09, (3.3)]); the two differ at
every boundary point (refuted on the unit ball). -/
theorem hermSurfaceDagger_ne_printed :
    ¬ ∀ (D : SmoothDomain (n + 1 + n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))),
      ζ ∈ D.boundary → hermSurfaceDagger D ζ = hermSurface D ζ := by
  intro h
  let D := unitBallDomain (n + 1 + n + 1)
  let ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) := EuclideanSpace.single 0 1
  have hζ : ζ ∈ D.boundary := by
    simp [ζ, D, SmoothDomain.boundary, unitBallDomain, unitBallDefining]
  have e := h D ζ hζ
  rw [hermSurfaceDagger, hermSurface] at e
  have hk : (-(1 / 4 : ℂ) * hermConst n) ≠ 0 := mul_ne_zero (by norm_num) hermConst_ne_zero
  have e2 := smul_right_injective (ℂ ⊗[ℝ] ℛ) hk e
  have e3 : (2 * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] rotNormal D (sJSpin n) ζ) = 0 := by
    rw [← sub_eq_zero] at e2
    rw [← e2]; module
  have e4 : rotNormal D (sJSpin n) ζ = 0 := by
    have := (smul_eq_zero.1 e3).resolve_left (by simp)
    simpa [one_tmul_eq_cplx] using congrArg complexifyRe this
  have e5 : cliffordNormal D ζ = 0 := by
    rw [← spinAd_star_spinAd (sJSpin n) (cliffordNormal D ζ)]
    rw [rotNormal] at e4
    rw [e4, map_zero]
  have e6 := cliffordNormal_mul_self (D := D) hζ
  rw [e5, mul_zero] at e6
  exact one_ne_zero (neg_eq_zero.1 e6.symm)

end HermiteanCauchy

/-! ## The special cases: `u 𝔣₁† ⋯ 𝔣ₙ† I` and `u 𝔣₁ ⋯ 𝔣ₙ K` -/

section SpecialCases

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))

variable {D : SmoothDomain (n + 1 + n + 1)} {U : Set (EuclideanPoint (n + 1 + n + 1))}

variable (n) in
/-- **The Cauchy–Riemann operator** `∂_{zⱼ}φ = ½(∂_{xⱼ} − i∂_{yⱼ})φ`. -/
def dzh (φ : 𝔼 → ℂ) (x : 𝔼) (j : Fin (n + 1)) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ x (standardBasisVector (Fin.castAdd (n + 1) j)) -
    Complex.I * fderiv ℝ φ x (standardBasisVector (Fin.natAdd (n + 1) j)))

/-- **[BDeSLES09, (12)], corrected**: for `f = u 𝔣₁† ⋯ 𝔣ₙ† I`, `∂_Z f = 0` and
`∂_{Z†} f = Σₖ 𝔣ₖ (∂_{zₖᶜ} u) 𝔣₁† ⋯ 𝔣ₙ† I`. -/
theorem hDiracZ_smul_topSpinor {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    hDiracZ (fun y => φ y • topSpinor n) x = 0 ∧
      hDiracZDagger (fun y => φ y • topSpinor n) x =
        ∑ j, dzbar n φ x j • ((𝔖).witt j * topSpinor n) := by
  rw [hDiracZ, hDiracZDagger, cDirac_smul_topSpinor hφ, cDiracJ_smul_topSpinor hφ,
    Finset.smul_sum]
  constructor
  · rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    match_scalars
    ring_nf; simp only [Complex.I_sq]; ring
  · rw [← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    match_scalars
    ring_nf; simp only [Complex.I_sq]; ring

/-- **`u 𝔣₁† ⋯ 𝔣ₙ† I` is h-monogenic iff `u` is holomorphic** [BDeSLES09, §5, p. 12]. -/
theorem hMonogenic_smul_topSpinor_iff' {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    (hDiracZ (fun y => φ y • topSpinor n) x = 0 ∧ hDiracZDagger (fun y => φ y • topSpinor n) x =
        0) ↔
      ∀ j, dzbar n φ x j = 0 := by
  rw [(hDiracZ_smul_topSpinor hφ).2, and_iff_right (hDiracZ_smul_topSpinor hφ).1]
  exact ⟨fun h j => eq_zero_of_sum_witt_mul_topSpinor h j, fun h => by simp [h]⟩

/-- `zⱼ = xⱼ + i yⱼ` has the derivative `v ↦ v_{xⱼ} + i v_{yⱼ}`. -/
private theorem hasFDerivAt_zC (j : Fin (n + 1)) (x : 𝔼) :
    HasFDerivAt (zC n j) (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd (n + 1)
        j)) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.natAdd (n + 1) j))) x := by
  have e : zC n j = ⇑(Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd (n + 1) j)) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.natAdd (n + 1) j)) :
        𝔼 →L[ℝ] ℂ) := by
    funext y; simp [zC]
  rw [e]; exact ContinuousLinearMap.hasFDerivAt _

private theorem castAdd_ne_addNat (j k : Fin (n + 1)) :
    (Fin.castAdd (n + 1) j : Fin (n + 1 + (n + 1))) ≠ k.addNat (n + 1) := by
  intro h; have := congrArg Fin.val h; simp at this; omega

private theorem addNat_ne_castAdd (j k : Fin (n + 1)) :
    (k.addNat (n + 1) : Fin (n + 1 + (n + 1))) ≠ Fin.castAdd (n + 1) j :=
  (castAdd_ne_addNat j k).symm

private theorem dzbar_zC (j : Fin (n + 1)) (x : 𝔼) (k : Fin (n + 1)) : dzbar n (zC n j) x k = 0 := by
  simp only [dzbar, (hasFDerivAt_zC j x).fderiv, add_apply,
    FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Pi.smul_apply, smul_eq_mul,
    standardBasisVector]
  by_cases h : j = k
  · subst h; simp [castAdd_ne_addNat, addNat_ne_castAdd]
  · simp [h, castAdd_ne_addNat, addNat_ne_castAdd]

private theorem dzh_zC_self (j : Fin (n + 1)) (x : 𝔼) : dzh n (zC n j) x j = 1 := by
  simp only [dzh, (hasFDerivAt_zC j x).fderiv, add_apply,
    FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Pi.smul_apply, smul_eq_mul,
    standardBasisVector]
  simp [castAdd_ne_addNat, addNat_ne_castAdd]
  norm_num

private theorem witt_mul_topSpinor_ne_zero (j : Fin (n + 1)) : (𝔖).witt j * topSpinor n ≠ 0 := by
  intro h
  have := wittDagger_mul_witt_mul_topSpinor (n := n) j j
  rw [h, mul_zero] at this
  simp only [↓reduceIte] at this
  exact topSpinor_ne_zero this.symm

/-- **[BDeSLES09, (12)] as printed is false**: `∂_{Z†}(u 𝔣₁† ⋯ 𝔣ₙ† I) = Σₖ 𝔣ₖ(∂_{zₖ}u) 𝔣₁† ⋯ 𝔣ₙ† I`
fails for `u = z₁` (the true coefficient is `∂_{zₖᶜ}u`, `hDiracZ_smul_topSpinor`). -/
theorem hDiracZDagger_smul_topSpinor_ne_printed :
    ¬ ∀ (φ : 𝔼 → ℂ) (x : 𝔼), DifferentiableAt ℝ φ x →
      hDiracZDagger (fun y => φ y • topSpinor n) x = ∑ j, dzh n φ x j • ((𝔖).witt j * topSpinor n)
          := by
  intro h
  have hd : DifferentiableAt ℝ (zC n 0) 0 := (hasFDerivAt_zC 0 0).differentiableAt
  have h1 := h (zC n 0) 0 hd
  rw [(hDiracZ_smul_topSpinor hd).2] at h1
  simp only [dzbar_zC, zero_smul, Finset.sum_const_zero] at h1
  have h2 := congrArg (fun v => (𝔖).wittDagger 0 * v) h1
  simp only [mul_zero, Finset.mul_sum, mul_smul_comm, wittDagger_mul_witt_mul_topSpinor, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dzh_zC_self, one_smul] at h2
  exact topSpinor_ne_zero h2.symm

end SpecialCases

/-! ## The Bochner–Martinelli formula for smooth functions -/

section BochnerMartinelli

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))

variable {D : SmoothDomain (n + 1 + n + 1)} {U : Set (EuclideanPoint (n + 1 + n + 1))}

private theorem hVol_congr {F G : 𝔼 → 𝔸} (h : ∀ x ∈ domainInner D, F x = G x) : hVol D F = hVol D G := by
  have hm := (isOpen_domainInner D).measurableSet
  have h1 : ∫ x in domainInner D, 𝔈 (reF F x) = ∫ x in domainInner D, 𝔈 (reF G x) :=
    setIntegral_congr_fun hm fun x hx => by simp only [reF, h x hx]
  have h2 : ∫ x in domainInner D, 𝔈 (imF F x) = ∫ x in domainInner D, 𝔈 (imF G x) :=
    setIntegral_congr_fun hm fun x hx => by simp only [imF, h x hx]
  simp only [hVol, cInt, h1, h2]

/-- `𝓔†(X) Σⱼ dⱼ 𝔣ⱼ 𝔣₁† ⋯ 𝔣ₙ† I = (2/(a_{2n}|X|^{2n})) Σⱼ zⱼᶜ dⱼ 𝔣₁† ⋯ 𝔣ₙ† I`. -/
private theorem hermKernelDagger_mul_sum_witt_topSpinor (x : 𝔼) (d : Fin (n + 1) → ℂ) :
    hermKernelDagger x * ∑ j, d j • ((𝔖).witt j * topSpinor n) =
      (hermRadial x * ∑ j, zbarC n j x * d j) • topSpinor n := by
  rw [hermKernelDagger_eq, hermZDagger_eq_sum, smul_mul_assoc, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, wittDagger_mul_witt_mul_topSpinor,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hermRadial, smul_smul,
    ← Finset.sum_smul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => by ring

/-- `𝓔(X) Σₖ dₖ 𝔣ₖ 𝔣₁† ⋯ 𝔣ₙ† I = (2/(a_{2n}|X|^{2n})) Σⱼₖ zⱼ dₖ 𝔣ⱼ𝔣ₖ 𝔣₁† ⋯ 𝔣ₙ† I`. -/
private theorem hermKernel_mul_sum_witt_topSpinor (x : 𝔼) (d : Fin (n + 1) → ℂ) :
    hermKernel x * ∑ k, d k • ((𝔖).witt k * topSpinor n) =
      ∑ j, ∑ k, (hermRadial x * (zC n j x * d k)) • ((𝔖).witt j * ((𝔖).witt k * topSpinor n)) := by
  rw [hermKernel_eq, hermZ_eq_sum, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, hermRadial, mul_assoc]

/-- The radial factor times `zⱼᶜ`: `2 zⱼᶜ/(a_{2n}|X|^{2n}) = −2(E_{xⱼ} − i E_{yⱼ})`. -/
private theorem hermRadial_mul_zbarC (j : Fin (n + 1)) (x : 𝔼) :
    hermRadial x * zbarC n j x = (-2 : ℂ) * ((fundamentalSolutionComp (n + 1 + n + 1) (Fin.castAdd
        (n + 1) j) x : ℂ) -
      Complex.I * fundamentalSolutionComp (n + 1 + n + 1) (Fin.natAdd (n + 1) j) x) := by
  simp only [hermRadial, zbarC, fundamentalSolutionComp_eq, sphereArea]
  push_cast
  ring

private theorem hermRadial_mul_zC (j : Fin (n + 1)) (x : 𝔼) :
    hermRadial x * zC n j x = (-2 : ℂ) * ((fundamentalSolutionComp (n + 1 + n + 1) (Fin.castAdd (n
        + 1) j) x : ℂ) +
      Complex.I * fundamentalSolutionComp (n + 1 + n + 1) (Fin.natAdd (n + 1) j) x) := by
  simp only [hermRadial, zC, fundamentalSolutionComp_eq, sphereArea]
  push_cast
  ring

/-- **`𝓔 = Σⱼ 𝔣ⱼ 𝓔ⱼ`**, `𝓔ⱼ = −2(E_{xⱼ} + iE_{yⱼ})`: the vector parts on which the dot and wedge
products of `∂_Z` act. -/
theorem hermKernel_eq_sum_witt (x : 𝔼) :
    hermKernel x = ∑ j, ((-2 : ℂ) * ((fundamentalSolutionComp (n + 1 + n + 1)
      (Fin.castAdd (n + 1) j) x : ℂ) + Complex.I *
        fundamentalSolutionComp (n + 1 + n + 1) (Fin.natAdd (n + 1) j) x)) • (𝔖).witt j := by
  rw [hermKernel_eq, hermZ_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← hermRadial_mul_zC]
  rfl

/-- The kernel component `x ↦ E_α(x − Y)` is integrable on the closure of the domain. -/
theorem integrableOn_fundamentalSolutionComp_sub (α : Fin (n + 1 + n + 1)) (Y : 𝔼) :
    IntegrableOn (fun x => fundamentalSolutionComp _ α (x - Y)) (closure (domainInner D)) := by
  have hK' : IsCompact ((fun y => y - Y) '' closure (domainInner D)) :=
    (isCompact_closure_domainInner D).image (continuous_id.sub continuous_const)
  have hloc := (locallyIntegrable_fundamentalSolutionComp (m := n + 1 + n + 1) (by omega)
    α).integrableOn_isCompact hK'
  exact (((measurePreserving_sub_right volume Y).integrableOn_comp_preimage
    (measurableEmbedding_subRight Y)).2 hloc).mono_set (subset_preimage_image _ _)

private theorem integrableOn_fundamentalSolutionComp_sub_mul (α : Fin (n + 1 + n + 1)) {Y : 𝔼}
    (hsub : closure (domainInner D) ⊆ U) {ψ : 𝔼 → ℂ} (hψ : ContinuousOn ψ U) :
    IntegrableOn (fun x => (fundamentalSolutionComp _ α (x - Y) : ℂ) * ψ x) (domainInner D) :=
  ((integrableOn_fundamentalSolutionComp_sub α Y).ofReal.mul_continuousOn (hψ.mono hsub)
    (isCompact_closure_domainInner D)).mono_set subset_closure

private theorem continuousOn_dzbar {φ : 𝔼 → ℂ} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (j : Fin (n + 1)) : ContinuousOn (fun x => dzbar n φ x j) U := by
  have hc := hφ.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold dzbar
  exact continuousOn_const.mul ((hc.clm_apply continuousOn_const).add
    (continuousOn_const.mul (hc.clm_apply continuousOn_const)))

private theorem continuousOn_dzh {φ : 𝔼 → ℂ} (hU : IsOpen U) (hφ : ContDiffOn ℝ 1 φ U)
    (j : Fin (n + 1)) : ContinuousOn (fun x => dzh n φ x j) U := by
  have hc := hφ.continuousOn_fderiv_of_isOpen hU le_rfl
  unfold dzh
  exact continuousOn_const.mul ((hc.clm_apply continuousOn_const).sub
    (continuousOn_const.mul (hc.clm_apply continuousOn_const)))

private theorem integrableOn_hermRadial_zbarC_mul (j : Fin (n + 1)) {Y : 𝔼}
    (hsub : closure (domainInner D) ⊆ U) {ψ : 𝔼 → ℂ} (hψ : ContinuousOn ψ U) :
    IntegrableOn (fun x => hermRadial (x - Y) * zbarC n j (x - Y) * ψ x) (domainInner D) := by
  simp only [hermRadial_mul_zbarC]
  have h1 := integrableOn_fundamentalSolutionComp_sub_mul (Fin.castAdd (n + 1) j) (Y := Y) hsub hψ
  have h2 := integrableOn_fundamentalSolutionComp_sub_mul (Fin.natAdd (n + 1) j) (Y := Y) hsub hψ
  refine IntegrableOn.congr_fun ((h1.sub (h2.const_mul Complex.I)).const_mul (-2))
    (fun x _ => ?_) (isOpen_domainInner D).measurableSet
  simp only [Pi.sub_apply]; ring

private theorem integrableOn_hermRadial_zC_mul (j : Fin (n + 1)) {Y : 𝔼}
    (hsub : closure (domainInner D) ⊆ U) {ψ : 𝔼 → ℂ} (hψ : ContinuousOn ψ U) :
    IntegrableOn (fun x => hermRadial (x - Y) * zC n j (x - Y) * ψ x) (domainInner D) := by
  simp only [hermRadial_mul_zC]
  have h1 := integrableOn_fundamentalSolutionComp_sub_mul (Fin.castAdd (n + 1) j) (Y := Y) hsub hψ
  have h2 := integrableOn_fundamentalSolutionComp_sub_mul (Fin.natAdd (n + 1) j) (Y := Y) hsub hψ
  refine IntegrableOn.congr_fun ((h1.add (h2.const_mul Complex.I)).const_mul (-2))
    (fun x _ => ?_) (isOpen_domainInner D).measurableSet
  simp only [Pi.add_apply]; ring

/-- The volume integrand of the Bochner–Martinelli formula,
`(2/(a_{2n}ρ^{2n})) Σⱼ (wⱼᶜ − zⱼᶜ) ∂_{wⱼᶜ}u`. -/
def bmVol (φ : 𝔼 → ℂ) (Y x : 𝔼) : ℂ := hermRadial (x - Y) * ∑ j, zbarC n j (x - Y) * dzbar n φ x j

private theorem integrableOn_bmVol (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ}
    (hφ : ContDiffOn ℝ 1 φ U) (Y : 𝔼) : IntegrableOn (bmVol φ Y) (domainInner D) := by
  have h := integrable_finsetSum (Finset.univ : Finset (Fin (n + 1))) fun j _ =>
    integrableOn_hermRadial_zbarC_mul j (Y := Y) hsub (continuousOn_dzbar hU hφ j)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [bmVol, Finset.mul_sum, mul_assoc]

/-- **[BDeSLES09, §5, p. 12] (the Bochner–Martinelli formula for smooth functions)**, corrected:
for `u` of class `C¹` near `closure Ω⁺` and `Z ∈ Ω⁺`,
`(−1)^{n(n+1)/2}(2i)ⁿ u(Z) = −(2/a_{2n}) ∫_{∂Ω} Σⱼ (wⱼᶜ − zⱼᶜ)/ρ^{2n} dŵⱼᶜ u
− (2/a_{2n}) ∫_Ω Σⱼ (wⱼᶜ − zⱼᶜ)/ρ^{2n} ∂_{wⱼᶜ}u dW`, the first entry of the Hermitean Borel–Pompeiu
formula for `f = u 𝔣₁† ⋯ 𝔣ₙ† I`. -/
theorem bochnerMartinelli_smooth (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U) {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hermConst n * φ Y = (∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure) -
      hermConst n * ∫ x in domainInner D, bmVol φ Y x := by
  have hg := partsContDiffOn_smul_const hφ (topSpinor n)
  have h := congrArg Prod.fst (hermCauchyPompeiu_inner hY hU hsub hg (partsContDiffOn_const (U :=
      U) 0))
  have hvol : hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
      (hDiracZ (fun y => φ y • topSpinor n) x + hDiracZDagger (fun _ => (0 : 𝔸)) x,
        hDiracZDagger (fun y => φ y • topSpinor n) x + hDiracZ (fun _ => (0 : 𝔸)) x)).1) =
      (hermConst n * ∫ x in domainInner D, bmVol φ Y x) • topSpinor n := by
    rw [hVolW, hVol_congr (G := fun x => bmVol φ Y x • topSpinor n) fun x hx => ?_, hVol,
      cInt_smul_const (integrableOn_bmVol hU hsub hφ Y), smul_smul]
    have hd : DifferentiableAt ℝ φ x := ((hφ.differentiableOn one_ne_zero) x
      (hsub (subset_closure hx))).differentiableAt (hU.mem_nhds (hsub (subset_closure hx)))
    have h0 : ∀ y, hDiracZ (fun _ => (0 : 𝔸)) y = 0 ∧ hDiracZDagger (fun _ => (0 : 𝔸)) y = 0 :=
      fun y => by
        simp [hDiracZ, hDiracZDagger, show (fun _ : 𝔼 => (0 : 𝔸)) = 0 from rfl, cDirac_zero,
          cDiracJ_zero]
    simp only [circMul, (h0 x).1, (h0 x).2, add_zero, (hDiracZ_smul_topSpinor hd).1,
      (hDiracZ_smul_topSpinor hd).2, mul_zero, zero_add, hermKernelDagger_mul_sum_witt_topSpinor,
      bmVol]
  simp only [matrixCauchy, matrixIntegrand_topSpinor_fst, Prod.fst_sub] at h
  rw [hvol] at h
  have hint := integrable_mbScalar (notMem_domainBoundary_of_mem_domainInner D hY) hsub
      hφ.continuousOn
  rw [show hIntegral D (fun ζ => (-(hermRadial (𝔢 ζ - Y) * φ (𝔢 ζ) * ∑ j, zbarC n j (𝔢 ζ - Y) *
      dzcN D j ζ)) • topSpinor n) = (∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure) • topSpinor n from
      (hIntegral_eq_cInt (D := D) _).trans (cInt_smul_const hint _), ← sub_smul, smul_smul] at h
  exact (smul_left_injective ℂ (topSpinor_ne_zero (n := n)) h).symm.trans (by ring)

/-- **[BDeSLES09, §5, p. 12] (the Bochner–Martinelli formula for holomorphic functions)**,
corrected: for `u` holomorphic in `Ω⁺` and of class `C¹` near `closure Ω⁺`,
`(−1)^{n(n+1)/2}(2i)ⁿ u(Z) = −(2/a_{2n}) ∫_{∂Ω} Σⱼ (wⱼᶜ − zⱼᶜ)/ρ^{2n} dŵⱼᶜ u(W)`. -/
theorem bochnerMartinelli_holomorphic (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U) (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0)
    {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hermConst n * φ Y = ∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure := by
  rw [bochnerMartinelli_smooth hU hsub hφ hY, setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
    simp [bmVol, hhol x hx], mul_zero, sub_zero]

private theorem hermConst_ne_sign : hermConst n ≠ (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) := by
  intro h
  have h1 : (2 * Complex.I) ^ (n + 1) = 1 := by
    have h2 : (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [hermConst] at h
    exact (mul_eq_left₀ h2).1 h
  have h3 := congrArg norm h1
  simp only [norm_pow, norm_mul, Complex.norm_I, mul_one, norm_one, Complex.norm_ofNat] at h3
  have : (1 : ℝ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (by omega)
  linarith

private theorem exists_mem_domainInner (D : SmoothDomain (n + 1 + n + 1)) : ∃ Y, Y ∈ domainInner D := by
  obtain ⟨x, hx⟩ := D.exists_neg
  exact ⟨𝔢 x, by simpa [domainInner, SmoothDomain.inner] using hx⟩

/-- **[BDeSLES09, §5, p. 12], as printed, is false**: the left-hand side
`(−1)^{n(n+1)/2} u(Z)` of the Bochner–Martinelli formula for smooth functions misses the factor
`(2i)ⁿ` of `dW` (refuted at `u = 1` on any domain). -/
theorem bochnerMartinelli_smooth_printed :
    ¬ ∀ (D : SmoothDomain (n + 1 + n + 1)) (φ : 𝔼 → ℂ), ContDiffOn ℝ 1 φ univ →
      ∀ Y ∈ domainInner D, (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) * φ Y =
        (∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure) - hermConst n * ∫ x in domainInner D, bmVol φ Y
            x := by
  intro h
  let D := unitBallDomain (n + 1 + n + 1)
  obtain ⟨Y, hY⟩ := exists_mem_domainInner D
  have hφ : ContDiffOn ℝ 1 (fun _ : 𝔼 => (1 : ℂ)) univ := contDiffOn_const
  have h1 := h D _ hφ Y hY
  rw [← bochnerMartinelli_smooth isOpen_univ (subset_univ _) hφ hY, mul_one, mul_one] at h1
  exact hermConst_ne_sign h1.symm

/-- **[BDeSLES09, §5, p. 12], as printed, is false**: the same factor is missing in the
Bochner–Martinelli formula for holomorphic functions (refuted at `u = 1`). -/
theorem bochnerMartinelli_holomorphic_printed :
    ¬ ∀ (D : SmoothDomain (n + 1 + n + 1)) (φ : 𝔼 → ℂ), ContDiffOn ℝ 1 φ univ →
      (∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) →
      ∀ Y ∈ domainInner D, (-1 : ℂ) ^ ((n + 1) * (n + 2) / 2) * φ Y =
        ∫ ζ, mbScalar D φ Y ζ ∂D.surfaceMeasure := by
  intro h
  let D := unitBallDomain (n + 1 + n + 1)
  obtain ⟨Y, hY⟩ := exists_mem_domainInner D
  have hφ : ContDiffOn ℝ 1 (fun _ : 𝔼 => (1 : ℂ)) univ := contDiffOn_const
  have hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n (fun _ : 𝔼 => (1 : ℂ)) x j = 0 := fun x _ j => by
    simp [dzbar]
  have h1 := h D _ hφ hhol Y hY
  rw [← bochnerMartinelli_holomorphic isOpen_univ (subset_univ _) hφ hhol hY, mul_one,
    mul_one] at h1
  exact hermConst_ne_sign h1.symm

end BochnerMartinelli

/-! ## The second Bochner–Martinelli identity -/

section BochnerMartinelliPair

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))

variable {D : SmoothDomain (n + 1 + n + 1)} {U : Set (EuclideanPoint (n + 1 + n + 1))}

/-- The volume integrands `(2/(a_{2n}ρ^{2n}))(wⱼ − zⱼ) ∂_{wₖᶜ}u` of the second entry. -/
def bmVolPair (φ : 𝔼 → ℂ) (Y : 𝔼) (j k : Fin (n + 1)) (x : 𝔼) : ℂ :=
  hermRadial (x - Y) * zC n j (x - Y) * dzbar n φ x k

/-- **[BDeSLES09, §5, p. 12], the second identity**: for `u` of class `C¹` near `closure Ω⁺`,
`Z ∈ Ω⁺` and `j ≠ k`, `∫_{∂Ω} (u/ρ^{2n})((wⱼ − zⱼ) dŵₖᶜ − (wₖ − zₖ) dŵⱼᶜ)
+ ∫_Ω ((wⱼ − zⱼ) ∂_{wₖᶜ}u − (wₖ − zₖ) ∂_{wⱼᶜ}u)/ρ^{2n} dW = 0`, with the common factor
`2/a_{2n}` (`hermRadial`); the antisymmetric part of the second entry of the Hermitean
Borel–Pompeiu formula for `f = u 𝔣₁† ⋯ 𝔣ₙ† I`. -/
theorem bochnerMartinelli_pair (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U) {Y : 𝔼} (hY : Y ∈ domainInner D) (j k : Fin (n + 1)) :
    (∫ ζ, hermRadial (𝔢 ζ - Y) * φ (𝔢 ζ) *
        (zC n j (𝔢 ζ - Y) * dzcN D k ζ - zC n k (𝔢 ζ - Y) * dzcN D j ζ) ∂D.surfaceMeasure) +
      hermConst n * ((∫ x in domainInner D, bmVolPair φ Y j k x) -
        ∫ x in domainInner D, bmVolPair φ Y k j x) = 0 := by
  have hg := partsContDiffOn_smul_const hφ (topSpinor n)
  have h := congrArg Prod.snd (hermCauchyPompeiu_inner hY hU hsub hg (partsContDiffOn_const (U :=
      U) 0))
  have hbY := notMem_domainBoundary_of_mem_domainInner D hY
  have hint := integrable_mbPair hbY hsub hφ.continuousOn
  have hvint : ∀ p q, IntegrableOn (bmVolPair φ Y p q) (domainInner D) := fun p q =>
    integrableOn_hermRadial_zC_mul p (Y := Y) hsub (continuousOn_dzbar hU hφ q)
  have hc : ∀ p q, CInt D.surfaceMeasure
      (fun ζ => mbPair D φ Y p q ζ • ((𝔖).witt p * ((𝔖).witt q * topSpinor n))) :=
    fun p q => cInt_of_integrable_smul (hint p q) _
  have hcv : ∀ p q, CInt (volume.restrict (domainInner D))
      (fun x => bmVolPair φ Y p q x • ((𝔖).witt p * ((𝔖).witt q * topSpinor n))) :=
    fun p q => cInt_of_integrable_smul (hvint p q) _
  have hvol : hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
      (hDiracZ (fun y => φ y • topSpinor n) x + hDiracZDagger (fun _ => (0 : 𝔸)) x,
        hDiracZDagger (fun y => φ y • topSpinor n) x + hDiracZ (fun _ => (0 : 𝔸)) x)).2) =
      ∑ p, ∑ q, (hermConst n * ∫ x in domainInner D, bmVolPair φ Y p q x) •
        ((𝔖).witt p * ((𝔖).witt q * topSpinor n)) := by
    rw [hVolW, hVol_congr (G := fun x => ∑ p, ∑ q, bmVolPair φ Y p q x •
      ((𝔖).witt p * ((𝔖).witt q * topSpinor n))) fun x hx => ?_, hVol,
      cInt_sum _ fun p => CInt.sum _ fun q => hcv p q, Finset.smul_sum]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [cInt_sum _ fun q => hcv p q, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [cInt_smul_const (hvint p q), smul_smul]
    · have hd : DifferentiableAt ℝ φ x := ((hφ.differentiableOn one_ne_zero) x
        (hsub (subset_closure hx))).differentiableAt (hU.mem_nhds (hsub (subset_closure hx)))
      have h0 : ∀ y, hDiracZ (fun _ => (0 : 𝔸)) y = 0 ∧ hDiracZDagger (fun _ => (0 : 𝔸)) y = 0 :=
        fun y => by
          simp [hDiracZ, hDiracZDagger, show (fun _ : 𝔼 => (0 : 𝔸)) = 0 from rfl, cDirac_zero,
            cDiracJ_zero]
      simp only [circMul, (h0 x).1, (h0 x).2, add_zero, (hDiracZ_smul_topSpinor hd).1,
        (hDiracZ_smul_topSpinor hd).2, mul_zero, add_zero, hermKernel_mul_sum_witt_topSpinor,
        bmVolPair, mul_assoc]
  simp only [matrixCauchy, matrixIntegrand_topSpinor_snd, Prod.snd_sub, smul_zero] at h
  rw [hvol, hIntegral_eq_cInt] at h
  change cInt _ (fun ζ => ∑ p, ∑ q, mbPair D φ Y p q ζ •
    ((𝔖).witt p * ((𝔖).witt q * topSpinor n))) - _ = 0 at h
  rw [cInt_sum _ fun p => CInt.sum _ fun q => hc p q, ← Finset.sum_sub_distrib] at h
  have h2 : ∑ p, ∑ q, ((∫ ζ, mbPair D φ Y p q ζ ∂D.surfaceMeasure) -
      hermConst n * ∫ x in domainInner D, bmVolPair φ Y p q x) •
        ((𝔖).witt p * ((𝔖).witt q * topSpinor n)) = 0 := by
    rw [← h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cInt_sum _ fun q => hc p q, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [cInt_smul_const (hint p q), sub_smul]
  have h3 := congrArg (fun x => (𝔖).wittDagger k * ((𝔖).wittDagger j * x)) h2
  simp only [Finset.mul_sum, mul_smul_comm, wittDagger_mul_wittDagger_mul_pair, mul_zero,
    smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib] at h3
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_irrel, Finset.sum_const_zero] at h3
  rw [← sub_smul] at h3
  have h4 := (smul_eq_zero.1 h3).resolve_right topSpinor_ne_zero
  have e : ∀ p q, ∫ ζ, mbPair D φ Y p q ζ ∂D.surfaceMeasure =
      -∫ ζ, hermRadial (𝔢 ζ - Y) * φ (𝔢 ζ) * (zC n p (𝔢 ζ - Y) * dzcN D q ζ) ∂D.surfaceMeasure :=
    fun p q => by rw [← integral_neg]; rfl
  have hi : ∀ p q, Integrable (fun ζ => hermRadial (𝔢 ζ - Y) * φ (𝔢 ζ) *
      (zC n p (𝔢 ζ - Y) * dzcN D q ζ)) D.surfaceMeasure := fun p q =>
    (hint p q).neg.congr (Eventually.of_forall fun ζ => by simp [mbPair])
  rw [e, e] at h4
  simp_rw [mul_sub]
  rw [integral_sub (hi j k) (hi k j)]
  linear_combination -h4

end BochnerMartinelliPair

/-! ## The second special case `u 𝔣₁ ⋯ 𝔣ₙ K` -/

section SecondCase

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))

/-- The complex conjugation `a + ib ↦ a − ib` of `ℂ_{2n}`, a real algebra automorphism. -/
def complexConjAlg : 𝔸 →ₐ[ℝ] 𝔸 :=
  Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ ℛ)

private theorem complexConjAlg_smul (z : ℂ) (a : 𝔸) :
    complexConjAlg (n := n) (z • a) = (starRingEnd ℂ z) • complexConjAlg a := by
  induction a using TensorProduct.inductionOn with
  | tmul w r => simp [complexConjAlg, TensorProduct.smul_tmul']
  | add a b ha hb => simp only [smul_add, map_add, ha, hb]

private theorem complexConjAlg_G (k : Fin (n + 1 + (n + 1))) :
    complexConjAlg (n := n) ((𝔖).G k) = (𝔖).G k := by
  simp [complexConjAlg, complexEucGens]

private theorem complexConjAlg_witt (j : Fin (n + 1)) :
    complexConjAlg (n := n) ((𝔖).witt j) = (-1 : ℂ) • (𝔖).wittDagger j := by
  rw [CliffordGens.witt_eq, CliffordGens.wittDagger_eq, complexConjAlg_smul, map_sub,
    complexConjAlg_smul, complexConjAlg_G, complexConjAlg_G]
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_I]
  module

private theorem complexConjAlg_wittDagger (j : Fin (n + 1)) :
    complexConjAlg (n := n) ((𝔖).wittDagger j) = (-1 : ℂ) • (𝔖).witt j := by
  rw [CliffordGens.witt_eq, CliffordGens.wittDagger_eq, map_neg, complexConjAlg_smul, map_add,
    complexConjAlg_smul, complexConjAlg_G, complexConjAlg_G]
  simp only [map_div₀, map_one, map_ofNat, Complex.conj_I]
  module

private theorem complexConjAlg_involutive (a : 𝔸) : complexConjAlg (complexConjAlg (n := n) a) = a := by
  induction a using TensorProduct.inductionOn with
  | tmul w r => simp [complexConjAlg]
  | add a b ha hb => simp only [map_add, ha, hb]

variable (n) in
/-- **`K = 𝔣₁†𝔣₁ 𝔣₂†𝔣₂ ⋯ 𝔣ₙ†𝔣ₙ`** [BDeSLES09, §5, p. 12]. -/
def idemK : 𝔸 := (List.ofFn fun j => (𝔖).wittDagger j * (𝔖).witt j).prod

variable (n) in
/-- **`𝔣₁ 𝔣₂ ⋯ 𝔣ₙ K`** [BDeSLES09, §5, p. 12]. -/
def bottomSpinor : 𝔸 := (List.ofFn (𝔖).witt).prod * idemK n

private theorem list_prod_ofFn_smul {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] {m : ℕ} (c : ℂ) (f : Fin m → R) :
    (List.ofFn fun j => c • f j).prod = c ^ m • (List.ofFn f).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ih, smul_mul_assoc,
      mul_smul_comm, smul_smul, pow_succ']

/-- The conjugate of `𝔣₁† ⋯ 𝔣ₙ† I` is `(−1)ⁿ 𝔣₁ ⋯ 𝔣ₙ K`. -/
theorem complexConjAlg_topSpinor :
    complexConjAlg (topSpinor n) = (-1 : ℂ) ^ (n + 1) • bottomSpinor n := by
  rw [topSpinor, bottomSpinor, idemK, CliffordGens.hermIdem, map_mul, map_list_prod,
    map_list_prod, List.map_ofFn, List.map_ofFn]
  simp only [Function.comp_def, complexConjAlg_wittDagger, CliffordGens.wittIdem, map_mul,
    complexConjAlg_witt, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [list_prod_ofFn_smul, list_prod_ofFn_smul (-1 : ℂ) (𝔖).witt, smul_mul_assoc, mul_smul_comm,
    smul_smul]
  norm_num

private theorem bottomSpinor_eq :
    bottomSpinor n = (-1 : ℂ) ^ (n + 1) • complexConjAlg (topSpinor n) := by
  rw [complexConjAlg_topSpinor, smul_smul, ← mul_pow]
  norm_num

private theorem witt_mul_bottomSpinor (j : Fin (n + 1)) : (𝔖).witt j * bottomSpinor n = 0 := by
  have h := congrArg complexConjAlg (wittDagger_mul_topSpinor (n := n) j)
  rw [map_mul, complexConjAlg_wittDagger, complexConjAlg_topSpinor, map_zero, smul_mul_assoc,
    mul_smul_comm, smul_smul] at h
  exact (smul_eq_zero.1 h).resolve_left (mul_ne_zero (by norm_num) (neg_one_pow_ne_zero _))

private theorem witt_mul_wittDagger_mul_bottomSpinor (j k : Fin (n + 1)) :
    (𝔖).witt j * ((𝔖).wittDagger k * bottomSpinor n) = if k = j then bottomSpinor n else 0 := by
  have h := congrArg complexConjAlg (wittDagger_mul_witt_mul_topSpinor (n := n) j k)
  rw [map_mul, map_mul, complexConjAlg_wittDagger, complexConjAlg_witt,
    complexConjAlg_topSpinor] at h
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul] at h
  have hc : ((-1 : ℂ) ^ (n + 1) * -1 * -1) = (-1 : ℂ) ^ (n + 1) := by ring
  rw [hc] at h
  split_ifs at h ⊢ with hkj
  · rw [complexConjAlg_topSpinor] at h
    exact smul_right_injective _ (neg_one_pow_ne_zero _) h
  · rw [map_zero] at h
    exact (smul_eq_zero.1 h).resolve_left (neg_one_pow_ne_zero _)

private theorem bottomSpinor_ne_zero : bottomSpinor n ≠ 0 := by
  intro h
  rw [bottomSpinor_eq] at h
  have h2 := (smul_eq_zero.1 h).resolve_left (neg_one_pow_ne_zero _)
  have h3 := congrArg complexConjAlg h2
  rw [complexConjAlg_involutive, map_zero] at h3
  exact topSpinor_ne_zero h3

/-- **[BDeSLES09, §5, p. 12], corrected**: for `g = u 𝔣₁ ⋯ 𝔣ₙ K`, `∂_{Z†} g = 0` and
`∂_Z g = Σₖ 𝔣ₖ† (∂_{zₖ} u) 𝔣₁ ⋯ 𝔣ₙ K`. -/
theorem hDiracZ_smul_bottomSpinor {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    hDiracZDagger (fun y => φ y • bottomSpinor n) x = 0 ∧
      hDiracZ (fun y => φ y • bottomSpinor n) x =
        ∑ j, dzh n φ x j • ((𝔖).wittDagger j * bottomSpinor n) := by
  have e₁ := cDirac_smul_const hφ (bottomSpinor n)
  have e₂ := cDiracJ_smul_const hφ (bottomSpinor n)
  simp only [← smul_mul_assoc, ← Finset.sum_mul] at e₁ e₂
  change cDirac _ x = (∑ k, _ • (𝔖).G k) * _ at e₁
  change cDiracJ _ x = (∑ k, _ • ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (euclideanCliffordGenerator k))) *
    _ at e₂
  rw [sum_smul_G_eq, Finset.sum_mul] at e₁
  rw [sum_smul_JG_eq, Finset.sum_mul] at e₂
  simp only [add_mul, smul_mul_assoc, sub_mul, witt_mul_bottomSpinor, zero_sub,
    zero_add, smul_neg] at e₁ e₂
  rw [hDiracZ, hDiracZDagger, e₁, e₂]
  constructor
  · rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    match_scalars
    ring_nf; simp only [Complex.I_sq]; ring
  · rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dzh]
    match_scalars
    ring_nf; simp only [Complex.I_sq]; ring

/-- **`u 𝔣₁ ⋯ 𝔣ₙ K` is h-monogenic iff `u` is antiholomorphic** [BDeSLES09, §5, p. 12]. -/
theorem hMonogenic_smul_bottomSpinor_iff {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) :
    (hDiracZ (fun y => φ y • bottomSpinor n) x = 0 ∧
        hDiracZDagger (fun y => φ y • bottomSpinor n) x = 0) ↔ ∀ j, dzh n φ x j = 0 := by
  rw [(hDiracZ_smul_bottomSpinor hφ).2, and_iff_left (hDiracZ_smul_bottomSpinor hφ).1]
  refine ⟨fun h k => ?_, fun h => by simp [h]⟩
  have h1 := congrArg (fun v => (𝔖).witt k * v) h
  simp only [Finset.mul_sum, mul_smul_comm, witt_mul_wittDagger_mul_bottomSpinor, smul_ite,
    smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_zero] at h1
  exact (smul_eq_zero.1 h1).resolve_right bottomSpinor_ne_zero

private theorem hasFDerivAt_zbarC (j : Fin (n + 1)) (x : 𝔼) :
    HasFDerivAt (zbarC n j) (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd (n + 1)
        j)) -
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.natAdd (n + 1) j))) x := by
  have e : zbarC n j = ⇑(Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd (n + 1) j)) -
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.natAdd (n + 1) j)) :
        𝔼 →L[ℝ] ℂ) := by
    funext y; simp [zbarC]
  rw [e]; exact ContinuousLinearMap.hasFDerivAt _

private theorem dzh_zbarC (j : Fin (n + 1)) (x : 𝔼) (k : Fin (n + 1)) : dzh n (zbarC n j) x k = 0 := by
  simp only [dzh, (hasFDerivAt_zbarC j x).fderiv, sub_apply,
    FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Pi.smul_apply, smul_eq_mul,
    standardBasisVector]
  by_cases h : j = k
  · subst h; simp [castAdd_ne_addNat, addNat_ne_castAdd]
  · simp [h, castAdd_ne_addNat, addNat_ne_castAdd]

private theorem dzbar_zbarC_self (j : Fin (n + 1)) (x : 𝔼) : dzbar n (zbarC n j) x j = 1 := by
  simp only [dzbar, (hasFDerivAt_zbarC j x).fderiv, sub_apply,
    FunLike.coe_smul, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply, Pi.smul_apply, smul_eq_mul,
    standardBasisVector]
  simp [castAdd_ne_addNat, addNat_ne_castAdd]
  norm_num

/-- **[BDeSLES09, §5, p. 12], as printed, is false**:
`∂_Z(u 𝔣₁ ⋯ 𝔣ₙ K) = Σₖ 𝔣ₖ†(∂_{zₖᶜ}u) 𝔣₁ ⋯ 𝔣ₙ K` fails for `u = z₁ᶜ` (the true coefficient is
`∂_{zₖ}u`, `hDiracZ_smul_bottomSpinor`). -/
theorem hDiracZ_smul_bottomSpinor_ne_printed :
    ¬ ∀ (φ : 𝔼 → ℂ) (x : 𝔼), DifferentiableAt ℝ φ x →
      hDiracZ (fun y => φ y • bottomSpinor n) x =
        ∑ j, dzbar n φ x j • ((𝔖).wittDagger j * bottomSpinor n) := by
  intro h
  have hd : DifferentiableAt ℝ (zbarC n 0) 0 := (hasFDerivAt_zbarC 0 0).differentiableAt
  have h1 := h (zbarC n 0) 0 hd
  rw [(hDiracZ_smul_bottomSpinor hd).2] at h1
  simp only [dzh_zbarC, zero_smul, Finset.sum_const_zero] at h1
  have h2 := congrArg (fun v => (𝔖).witt 0 * v) h1
  simp only [mul_zero, Finset.mul_sum, mul_smul_comm, witt_mul_wittDagger_mul_bottomSpinor,
    smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, dzbar_zbarC_self,
    one_smul] at h2
  exact bottomSpinor_ne_zero h2.symm

end SecondCase

/-! ## The printed `𝒞^{(1)}` -/

section PrintedCauchyB

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)

private theorem cDirac_const' (a : 𝔸) (x : 𝔼) : cDirac (fun _ => a) x = 0 ∧ cDiracJ (fun _ => a) x = 0 := by
  constructor
  · rw [cDirac, cplx_eq_zero_iff]
    exact ⟨congrFun (smoothDirac_const _) x, congrFun (smoothDirac_const _) x⟩
  · rw [cDiracJ, cplx_eq_zero_iff]
    simp only [rotDirac, reF, imF, smoothDirac_const, Pi.zero_apply, map_zero, and_self]

/-- **[BDeSLES09, Theorem 8 (i)] with the printed `𝒞^{(1)} = (−1)^{n(n+1)/2}(2i)ⁿ(C + C|)` is false**
(refuted at `g = 1`): the first entry of `∫_{∂Ω} 𝓔(W − Z) dΣ G₀` is `½(−1)^{n(n+1)/2}(2i)ⁿ(C + C|)`
(`hermCauchyB_eq`). -/
theorem hermBorelPompeiu_printed :
    ¬ ∀ (D : SmoothDomain (n + 1 + n + 1)) (g : 𝔼 → 𝔸), PartsContDiffOn g univ →
      ∀ Y ∈ domainInner D, hermConst n • (cCauchyB D g Y + cCauchyBJ D g Y) +
        hermTeod₁ (domainInner D) (hDiracZ g) Y + hermTeod₂ (domainInner D) (hDiracZDagger g) Y =
          hermConst n • g Y := by
  intro h
  let D := unitBallDomain (n + 1 + n + 1)
  obtain ⟨Y, hY⟩ := exists_mem_domainInner D
  have hg : PartsContDiffOn (fun _ : 𝔼 => (1 : 𝔸)) univ := partsContDiffOn_const 1
  have hsub : closure (domainInner D) ⊆ univ := subset_univ _
  have h1 := h D _ hg Y hY
  have h2 := (hermBorelPompeiu isOpen_univ hsub hg hY).1
  rw [(hermCauchyB_eq hsub hg (notMem_domainBoundary_of_mem_domainInner D hY)).1] at h2
  rw [cCauchyB_eq isOpen_univ hsub hg (fun x _ => (cDirac_const' 1 x).1) hY,
    cCauchyBJ_eq isOpen_univ hsub hg (fun x _ => (cDirac_const' 1 x).2) hY] at h1 h2
  have h3 : (hermConst n / 2) • ((1 : 𝔸) + 1) = 0 := by
    have := add_right_cancel (add_right_cancel (h1.trans h2.symm))
    rw [← sub_eq_zero, ← sub_smul] at this
    rwa [show hermConst n - hermConst n / 2 = hermConst n / 2 by ring] at this
  rw [← two_smul ℂ (1 : 𝔸), smul_smul] at h3
  have h4 := (smul_eq_zero.1 h3).resolve_left (by
    have := hermConst_ne_zero (n := n); field_simp; simpa using this)
  have h5 := congrArg complexifyRe h4
  rw [Algebra.TensorProduct.one_def, one_tmul_eq_cplx, complexifyRe_cplx, map_zero] at h5
  exact one_ne_zero h5

end PrintedCauchyB

end CliffordAnalysis
