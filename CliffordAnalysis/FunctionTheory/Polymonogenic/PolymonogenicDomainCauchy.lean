/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicRegularExtension
public import CliffordAnalysis.Hardy.HypersurfaceCauchy

/-!
# Cauchy's formula for `D^{k+1}` on a smooth domain

For the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}` and a bounded domain `Ω⁺ = {ρ < 0}` with smooth
defining function `ρ` (`ClassicalAnalysis.SmoothDomain`), exterior `Ω⁻ = {ρ > 0}`, boundary
`∂Ω = {ρ = 0}`, surface measure `σ` and outward unit normal `ν`, with the CK flux
`∫_{∂Ω} g dσ f = ∫_{∂Ω} g ν̃ f dσ`, `ν̃ = ν₀ + ∑ νᵢ₊₁ eᵢ` (`ckBoundaryFlux`):

* `ckCoords_eq_ckBoundaryFlux_sub`, `ckBoundaryFlux_sub_eq_zero_of_mem_domainOuter` — the
  Cauchy–Pompeiu formula for `D`: `∫_{∂Ω} g₁(y − x) dσ_y f(y) − ∫_{Ω⁺} g₁(y − x) Df(y) dy` is
  `f(x)` for `x ∈ Ω⁺` and `0` for `x ∈ Ω⁻`, transported from the Clifford–Stokes theorem of
  `Hardy/HypersurfaceCauchy.lean` through `θ` and `Φ` as on balls
  (`FunctionTheory/Polymonogenic/PolymonogenicCauchy.lean`);
* `indicator_eq_sum_ckBoundaryFlux_add` — **the Cauchy–Pompeiu formula for `D^{k+1}`**,
  `∑_{j ≤ k} (−1)ʲ ∫_{∂Ω} g_{j+1}(y − x) dσ_y Dʲf(y) + (−1)^{k+1} ∫_{Ω⁺} g_{k+1}(y − x) D^{k+1}f(y) dy`
  is `f(x)` in `Ω⁺` and `0` in `Ω⁻`, by the Leibniz rule for `(y₀ − x₀)^{k+1}/(k+1)!` as on balls;
* `ckCoords_eq_sum_ckBoundaryFlux` — **Cauchy's formula on a compact set** [DB79, Corollary of
  Theorem 4.1]: for `f` left `(k+1)`-monogenic near `closure Ω⁺` and `x ∈ Ω⁺`,
  `f(x) = ∑_{j ≤ k} (−1)ʲ ∫_{∂Ω} g_{j+1}(y − x) dσ_y Dʲf(y)`;
* `ckCoords_eq_sum_ckBoundaryFlux_of_mem_ckRegularAtInfinitySet` — **Cauchy's formula outside a
  compact set** [DB79, Corollary of Theorem 4.2]: for `f ∈ M̃_k(∁K; A)`, `K ⊆ Ω⁺` compact, and
  `x ∈ Ω⁻`, `f(x) = ∑_{j ≤ k} (−1)^{j+1} ∫_{∂Ω} g_{j+1}(y − x) dσ_y Dʲf(y)`: the Cauchy–Pompeiu
  formula at the exterior point `x` for `ψf`, `ψ` a cut-off `0` near `K` and `1` near `closure Ω⁻`,
  against `ψf = g_{k+1} ∗ D^{k+1}(ψf)`.

The paper's own statements: `Literature/DelangheBrackx1979RegularAtInfinity.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι'" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## The flux -/

/-- **The CK flux** `∫_{∂Ω} g dσ f = ∫_{∂Ω} g(ζ) ν̃(ζ) f(ζ) dσ(ζ)` through the boundary of a smooth
domain, `ν̃ = ν₀ + ∑ νᵢ₊₁ eᵢ` the paravector of the outward normal, in coordinates. -/
def ckBoundaryFlux (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n :=
  ∫ ζ, 𝔈 n (g (𝔢 ζ) * ckParavectorPoint (𝔢 (D.normal ζ)) * f (𝔢 ζ)) ∂D.surfaceMeasure

/-- The flux depends only on the values of `g` and `f` on the boundary. -/
theorem ckBoundaryFlux_congr {g₁ g₂ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : EqOn g₁ g₂ (domainBoundary D)) (hf : EqOn f₁ f₂ (domainBoundary D)) :
    ckBoundaryFlux D g₁ f₁ = ckBoundaryFlux D g₂ f₂ := by
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  have h := (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ
  simp only [hg h, hf h]

/-- `θ` carries the CK flux of `g`, `f` to the flux of `θ g`, `Φ f`. -/
theorem ckCoordinateMap_ckBoundaryFlux (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    ckCoordinateMap (ckVectorAlgHom n).toLinearMap (ckBoundaryFlux D g f) =
      boundaryFlux D (fun y => ckVectorAlgHom n (g y)) (fun y => ckToVector n (f y)) := by
  rw [ckBoundaryFlux, ← integral_comp_comm_of_injective _ ckVectorAlgHom_coordinateMap_injective,
    boundaryFlux]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  dsimp only
  rw [ckCoordinateMap_apply, AlgHom.toLinearMap_apply, cliffordNormal,
    ckVectorAlgHom_mul_ι_mul_ckToVector]

theorem cliffordCoordinateMap_mulLeft_boundaryFlux (a : EuclideanCliffordAlgebra (n + 1))
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ∫ ζ, cliffordCoordinateMap (LinearMap.mulLeft ℝ a)
      (𝔈 (n + 1) (g (𝔢 ζ) * cliffordNormal D ζ * f (𝔢 ζ))) ∂D.surfaceMeasure =
      boundaryFlux D (fun y => a * g y) f := by
  rw [boundaryFlux]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  dsimp only
  rw [cliffordCoordinateMap_apply, LinearMap.mulLeft_apply, mul_assoc, mul_assoc, mul_assoc]

/-! ## The Cauchy–Pompeiu formula for `D` -/

/-- The Cauchy–Pompeiu formulas of the vector model, read in the CK model: if
`F(x) = ∫_{∂Ω} E(ζ − x) ν Φf dσ − ∫_{Ω⁺} E(y − x) ∂(Φf)(y) dy` in coordinates, then
`e₀ F(x) = θ(∫_{∂Ω} g₁(y − x) dσ_y f(y) − ∫_{Ω⁺} g₁(y − x) Df(y) dy)`. -/
theorem mulLeft_boundaryFlux_sub_eq {x : EuclideanPoint (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) U) :
    cliffordCoordinateMap (LinearMap.mulLeft ℝ (ckAxisGen n))
        (boundaryFlux D (fun y => fundamentalSolution (n + 1) (y - x))
            (fun y => ckToVector n (f y)) -
          ∫ y in domainInner D, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) *
            smoothDirac (fun y => ckToVector n (f y)) y) y) =
      ckCoordinateMap (ckVectorAlgHom n).toLinearMap
        (ckBoundaryFlux D (fun y => ckFundamentalSolution n (y - x)) f -
          ∫ y in domainInner D, 𝔈 n (ckFundamentalSolution n (y - x) * ckPointDirac f y)) := by
  rw [map_sub, boundaryFlux, ← integral_comp_comm_of_injective _ ckAxisGen_mul_injective,
    cliffordCoordinateMap_mulLeft_boundaryFlux D (ckAxisGen n)
      (fun y => fundamentalSolution (n + 1) (y - x)) (fun y => ckToVector n (f y)),
    ← integral_comp_comm_of_injective _ ckAxisGen_mul_injective]
  simp only [ckAxisGen_mul_fundamentalSolution]
  rw [map_sub, ckCoordinateMap_ckBoundaryFlux, ← integral_comp_comm_of_injective _
    ckVectorAlgHom_coordinateMap_injective]
  congr 1
  refine setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun a ha => ?_
  have haU := hsub (subset_closure ha)
  have hfd := (hf.differentiableOn one_ne_zero a haU).differentiableAt (hU.mem_nhds haU)
  rw [cliffordCoordinates_apply, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply, ← mul_assoc,
    ckAxisGen_mul_fundamentalSolution, smoothDirac_ckToVector hfd, ← map_mul, ckCoordinateMap_apply,
    AlgHom.toLinearMap_apply]

/-- **The Cauchy–Pompeiu formula on `Ω⁺`** for the CK operator:
`f(x) = ∫_{∂Ω} g₁(y − x) dσ_y f(y) − ∫_{Ω⁺} g₁(y − x) Df(y) dy` for `x ∈ Ω⁺` and `f` of class `C¹`
near `closure Ω⁺`. -/
theorem ckCoords_eq_ckBoundaryFlux_sub {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) U) :
    𝔈 n (f x) = ckBoundaryFlux D (fun y => ckFundamentalSolution n (y - x)) f -
      ∫ y in domainInner D, 𝔈 n (ckFundamentalSolution n (y - x) * ckPointDirac f y) := by
  apply ckVectorAlgHom_coordinateMap_injective
  rw [← mulLeft_boundaryFlux_sub_eq D hU hsub hf,
    ← cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub D hx hU hsub
      (cliffordContDiffOn_ckLinearMap (ckToVector n) hf),
    cliffordCoordinates_apply, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply,
    ckAxisGen_mul_ckToVector, ckCoordinateMap_apply, AlgHom.toLinearMap_apply]

/-- **The Cauchy–Pompeiu formula on `Ω⁻`** for the CK operator:
`∫_{∂Ω} g₁(y − x) dσ_y f(y) − ∫_{Ω⁺} g₁(y − x) Df(y) dy = 0` for `x ∈ Ω⁻` and `f` of class `C¹` near
`closure Ω⁺`. -/
theorem ckBoundaryFlux_sub_eq_zero_of_mem_domainOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) U) :
    ckBoundaryFlux D (fun y => ckFundamentalSolution n (y - x)) f -
      ∫ y in domainInner D, 𝔈 n (ckFundamentalSolution n (y - x) * ckPointDirac f y) = 0 := by
  apply ckVectorAlgHom_coordinateMap_injective
  rw [← mulLeft_boundaryFlux_sub_eq D hU hsub hf,
    boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter D hx hU hsub
      (cliffordContDiffOn_ckLinearMap (ckToVector n) hf), map_zero, map_zero]

/-- Both Cauchy–Pompeiu formulas for `D`: the left side is `f(x)` in `Ω⁺` and `0` in `Ω⁻`. -/
theorem ckBoundaryFlux_sub_eq_indicator {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D ∨ x ∈ domainOuter D)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : ContDiffOn ℝ 1 (fun y => 𝔈 n (f y)) U) :
    ckBoundaryFlux D (fun y => ckFundamentalSolution n (y - x)) f -
      ∫ y in domainInner D, 𝔈 n (ckFundamentalSolution n (y - x) * ckPointDirac f y) =
      (domainInner D).indicator (fun y => 𝔈 n (f y)) x := by
  rcases hx with hx | hx
  · rw [indicator_of_mem hx, ckCoords_eq_ckBoundaryFlux_sub D hx hU hsub hf]
  · rw [indicator_of_notMem (fun h => notMem_closure_domainInner_of_mem_domainOuter D hx
      (subset_closure h)), ckBoundaryFlux_sub_eq_zero_of_mem_domainOuter D hx hU hsub hf]

/-! ## The Cauchy–Pompeiu formula for `D^{k+1}` -/

/-- `y ↦ g_{k+1}(y − x) h(y)` is integrable on `Ω⁺`, `h` continuous on `closure Ω⁺`. -/
theorem integrableOn_domainInner_ckPolyFundamentalSolution_sub_mul (k : ℕ)
    {x : EuclideanPoint (n + 1)} {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContinuousOn (fun y => 𝔈 n (h y)) (closure (domainInner D))) :
    IntegrableOn (fun y => 𝔈 n (ckPolyFundamentalSolution n k (y - x) * h y)) (domainInner D) := by
  have hg := ((locallyIntegrable_comp_sub_right (locallyIntegrable_ckPolyFundamentalSolution k)
    x).integrableOn_isCompact (isCompact_closure_domainInner D)).mono_set
    (subset_closure (s := domainInner D))
  have h := integrableOn_bilin_continuousOn (cliffordMulCoord n) hg hh
    (isCompact_closure_domainInner D) (isOpen_domainInner D).measurableSet subset_closure
  simpa only [cliffordMulCoord_apply] using h

/-- **The step**: `∫_{Ω⁺} g_{k+1}(y − x) h(y) dy =
∫_{∂Ω} g_{k+2}(y − x) dσ_y h(y) − ∫_{Ω⁺} g_{k+2}(y − x) Dh(y) dy` for `x ∈ Ω⁺ ∪ Ω⁻`, from the
Cauchy–Pompeiu formula for `((y₀ − x₀)^{k+1}/(k+1)!) h`, which vanishes at `x`. -/
theorem setIntegral_domainInner_ckPolyFundamentalSolution_sub_mul {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D ∨ x ∈ domainOuter D)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hh : ContDiffOn ℝ 1 (fun y => 𝔈 n (h y)) U) (k : ℕ) :
    ∫ y in domainInner D, 𝔈 n (ckPolyFundamentalSolution n k (y - x) * h y) =
      ckBoundaryFlux D (fun y => ckPolyFundamentalSolution n (k + 1) (y - x)) h -
        ∫ y in domainInner D,
          𝔈 n (ckPolyFundamentalSolution n (k + 1) (y - x) * ckPointDirac h y) := by
  have hp : ContDiff ℝ 1 (fun y => ckAxisMonomial (n := n) (k + 1) (y - x)) :=
    ((contDiff_ckAxisMonomial (k + 1)).of_le (by simp)).comp (contDiff_id.sub contDiff_const)
  have hH : ContDiffOn ℝ 1 (fun y => 𝔈 n (ckAxisMonomial (k + 1) (y - x) • h y)) U := by
    simp only [map_smul]
    exact hp.contDiffOn.smul hh
  have hCP := ckBoundaryFlux_sub_eq_indicator D hx hU hsub hH
  have h0 : (domainInner D).indicator
      (fun y => 𝔈 n (ckAxisMonomial (k + 1) (y - x) • h y)) x = 0 := by
    by_cases hxi : x ∈ domainInner D
    · rw [indicator_of_mem hxi, sub_self, ckAxisMonomial_succ_apply_zero, zero_smul, map_zero]
    · rw [indicator_of_notMem hxi]
  rw [h0] at hCP
  have hflux : ckBoundaryFlux D (fun y => ckFundamentalSolution n (y - x))
      (fun y => ckAxisMonomial (k + 1) (y - x) • h y) =
      ckBoundaryFlux D (fun y => ckPolyFundamentalSolution n (k + 1) (y - x)) h := by
    rw [ckBoundaryFlux, ckBoundaryFlux]
    refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [ckPolyFundamentalSolution_succ_apply, mul_smul_comm, smul_mul_assoc, smul_mul_assoc]
  have hcont : ∀ {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      ContDiffOn ℝ 0 (fun y => 𝔈 n (F y)) U →
      ContinuousOn (fun y => 𝔈 n (F y)) (closure (domainInner D)) := fun hF =>
    hF.continuousOn.mono hsub
  have hDh : ContDiffOn ℝ 0 (fun y => 𝔈 n (ckPointDirac h y)) U :=
    contDiffOn_ckPointDirac (m := 0) hU (by simpa using hh)
  have hvol : ∫ y in domainInner D,
      𝔈 n (ckFundamentalSolution n (y - x) *
        ckPointDirac (fun z => ckAxisMonomial (k + 1) (z - x) • h z) y) =
      (∫ y in domainInner D, 𝔈 n (ckPolyFundamentalSolution n k (y - x) * h y)) +
        ∫ y in domainInner D,
          𝔈 n (ckPolyFundamentalSolution n (k + 1) (y - x) * ckPointDirac h y) := by
    rw [← integral_add (integrableOn_domainInner_ckPolyFundamentalSolution_sub_mul D k
        (hcont (hh.of_le (by norm_num))))
      (integrableOn_domainInner_ckPolyFundamentalSolution_sub_mul D (k + 1) (hcont hDh))]
    refine setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun y hy => ?_
    have hyU := hsub (subset_closure hy)
    have hhd := (hh.differentiableOn one_ne_zero y hyU).differentiableAt (hU.mem_nhds hyU)
    rw [ckPointDirac_ckAxisMonomial_smul k x hhd, mul_add, mul_smul_comm, mul_smul_comm, ← map_add,
      ckPolyFundamentalSolution, ckPolyFundamentalSolution_succ_apply, smul_mul_assoc,
      smul_mul_assoc]
  rw [hflux, hvol, sub_eq_zero] at hCP
  rw [hCP]
  abel

/-- **The Cauchy–Pompeiu formula for `D^{k+1}`** on a smooth domain:
`∑_{j ≤ k} (−1)ʲ ∫_{∂Ω} g_{j+1}(y − x) dσ_y Dʲf(y) + (−1)^{k+1} ∫_{Ω⁺} g_{k+1}(y − x) D^{k+1}f(y) dy`
is `f(x)` for `x ∈ Ω⁺` and `0` for `x ∈ Ω⁻`, `f` of class `C^{k+1}` near `closure Ω⁺`. -/
theorem indicator_eq_sum_ckBoundaryFlux_add (k : ℕ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D ∨ x ∈ domainOuter D)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    (domainInner D).indicator (fun y => 𝔈 n (f y)) x =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBoundaryFlux D (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) +
      (-1 : ℝ) ^ (k + 1) • ∫ y in domainInner D,
        𝔈 n (ckPolyFundamentalSolution n k (y - x) * ckPointDirac^[k + 1] f y) := by
  induction k with
  | zero =>
    rw [← ckBoundaryFlux_sub_eq_indicator D hx hU hsub (by simpa using hf)]
    simp [ckPolyFundamentalSolution_zero, sub_eq_add_neg]
  | succ k ih =>
    have hh : ContDiffOn ℝ 1 (fun y => 𝔈 n (ckPointDirac^[k + 1] f y)) U :=
      contDiffOn_ckPointDirac_iterate (m := 1) (k + 1) hU
        (by rw [show 1 + (k + 1) = k + 1 + 1 by omega]; exact hf)
    rw [ih (hf.of_le (by exact_mod_cast Nat.le_succ _)),
      setIntegral_domainInner_ckPolyFundamentalSolution_sub_mul D hx hU hsub hh k,
      Finset.sum_range_succ _ (k + 1), Function.iterate_succ' ckPointDirac (k + 1)]
    rw [smul_sub, pow_succ (-1 : ℝ) (k + 1), mul_neg_one, neg_smul, sub_eq_add_neg, add_assoc]
    rfl

/-! ## Cauchy's formulas on and off a compact set -/

/-- **Cauchy's formula on a compact set** [DB79, Corollary of Theorem 4.1], on a smooth domain:
for `f` left `(k+1)`-monogenic near `closure Ω⁺` and `x ∈ Ω⁺`,
`f(x) = ∑_{j ≤ k} (−1)ʲ ∫_{∂Ω} g_{j+1}(y − x) dσ_y Dʲf(y)`. -/
theorem ckCoords_eq_sum_ckBoundaryFlux (k : ℕ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac^[k + 1] f) 0 U) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
      ckBoundaryFlux D (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) := by
  have h := indicator_eq_sum_ckBoundaryFlux_add D k (Or.inl hx) hU hsub hf
  rw [indicator_of_mem hx, setIntegral_congr_fun (isOpen_domainInner D).measurableSet
    (g := fun _ => 0) fun y hy => by simp [hD (hsub (subset_closure hy))]] at h
  simpa using h

/-- **Cauchy's formula outside a compact set** [DB79, Corollary of Theorem 4.2], on a smooth
domain: for `K ⊆ Ω⁺` compact, `f ∈ M̃_k(∁K; A)` and `x ∈ Ω⁻`,
`f(x) = ∑_{j ≤ k} (−1)^{j+1} ∫_{∂Ω} g_{j+1}(y − x) dσ_y Dʲf(y)`. -/
theorem ckCoords_eq_sum_ckBoundaryFlux_of_mem_ckRegularAtInfinitySet (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKD : K ⊆ domainInner D)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckRegularAtInfinitySet k Kᶜ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + 1) •
      ckBoundaryFlux D (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hKc : IsCompact Kᶜᶜ := by rwa [compl_compl]
  obtain ⟨ψ, hψ, hψK, hψc, hψD⟩ := exists_ckCutoff hK (isOpen_domainInner D) hKD
  obtain ⟨hF, -⟩ := contDiff_smul_and_hasCompactSupport hKo hf.1 hf.2.1 hψ hψK hψc
  have hreg := (isCKRegularAtInfinityADist_iff hKo hKc hf.1 hf.2.1).1 hf.2.2
  -- off `Ω⁺`, `ψ = 1` near the point
  have hone : ∀ y ∉ domainInner D, (fun z => ψ z • f z) =ᶠ[𝓝 y] f := fun y hy => by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hy (hψD h)] with z hz
    have : ψ z = 1 := by simp only [Pi.zero_apply] at hz; linarith
    simp [this]
  have hxD : x ∉ domainInner D := fun h =>
    notMem_closure_domainInner_of_mem_domainOuter D hx (subset_closure h)
  have hxψ : ψ x = 1 := by
    have := (hone x hxD).eq_of_nhds
    have h1 : (1 : ℝ) - ψ x = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun y => 1 - ψ y) fun h => hxD (hψD h)
    linarith
  -- `ψf = g_{k+1} ∗ D^{k+1}(ψf)` at `x`
  have hrep := hreg ψ hψ hψK hψc x
  rw [hxψ, one_smul] at hrep
  -- `D^{k+1}(ψf)` vanishes off `Ω⁺`
  have hvan : ∀ t ∉ domainInner D, (ckPointDirac^[k + 1] fun y => ψ y • f y) t = 0 := fun t ht =>
    ckPointDirac_iterate_smul_eq_zero hf.2.1 hψK fun h => ht (hψD h.2)
  have hint : ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) *
      ckPointDirac^[k + 1] (fun y => ψ y • f y) t) = (-1 : ℝ) ^ (k + 1) • ∫ t in domainInner D,
        𝔈 n (ckPolyFundamentalSolution n k (t - x) * ckPointDirac^[k + 1] (fun y => ψ y • f y) t) := by
    rw [← integral_smul, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
      rw [hvan t ht, mul_zero, map_zero]]
    refine setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun t _ => ?_
    rw [show x - t = -(t - x) by abel, ckPolyFundamentalSolution_neg, smul_mul_assoc, map_smul]
  -- the Cauchy–Pompeiu formula at the exterior point
  have hCP := indicator_eq_sum_ckBoundaryFlux_add D k (Or.inr hx) isOpen_univ (subset_univ _)
    hF.contDiffOn
  rw [indicator_of_notMem hxD] at hCP
  -- the fluxes of `ψf` are those of `f`
  have hflux : ∀ j, ckBoundaryFlux D (fun y => ckPolyFundamentalSolution n j (y - x))
      (ckPointDirac^[j] fun y => ψ y • f y) =
      ckBoundaryFlux D (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) :=
    fun j => ckBoundaryFlux_congr D (fun _ _ => rfl) fun y hy =>
      (ckPointDirac_iterate_eventuallyEq j (hone y fun h =>
        notMem_domainBoundary_of_mem_domainInner D h hy)).eq_of_nhds
  simp_rw [hflux] at hCP
  rw [hrep, hint, eq_neg_of_add_eq_zero_right hCP.symm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ, mul_neg_one, neg_smul]

end CliffordAnalysis
