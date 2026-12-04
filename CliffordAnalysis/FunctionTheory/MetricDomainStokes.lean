/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.MetricSigmaIntegral
public import CliffordAnalysis.Hardy.HypersurfaceCauchy

/-!
# Stokes, Cauchy–Pompeiu and Cauchy on a bounded smooth domain, for Clifford forms

[BDeSS06f, §§3.1–3.2]: for a bounded domain `Ω = {ρ < 0}` of `ℝᵐ` with smooth defining function
`ρ` (`ClassicalAnalysis.SmoothDomain`, read in the co-ordinates of the Clifford library as
`domainInner D`), oriented by its outward unit normal `ν`, with surface measure `σ`:

* `domainFormIntegral D ω` — **the integral `∫_{∂Ω} ω` of an `(m − 1)`-form**
  `ω = ∑ⱼ Vⱼ ∂ₓⱼ⌋dx^M`, `∫_{∂Ω} ∑ⱼ Vⱼνⱼ dσ` (the flux of the vector field `(Vⱼ)`, the integral of the
  pulled-back form over the oriented boundary), in Clifford co-ordinates;
* `domainFormIntegral_eq_integral` — **Stokes's theorem** `∫_{∂Ω} ω = ∫_Ω dω` for `ω` of class `C¹`
  near `closure Ω`, from the divergence theorem for operator fields (`integral_inner_ballDiv`);
* `domainFormIntegral_sigmaForm_mul` — **the Cauchy–Pompeiu formula**
  `∫_{∂Ω} f σ(x, dx) g = ∫_Ω ((f∂)g + f(∂g)) dx^M` for the sigma form of a metric tensor `G`,
  its case `f ≡ 1`, and **Cauchy's theorem** (`domainFormIntegral_sigmaForm_mul_eq_zero`).

The metric enters only through the sigma form `σ = ∑ⱼ (−1)ʲ eʲ dx^{M∖{j}}`: the integration of forms
is metric invariant.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Matrix ClassicalAnalysis MeasureTheory Set Filter Topology Metric

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝔢" => euclideanSpaceEquiv m

/-- **The integral of an `(m − 1)`-form over the oriented boundary** `∂Ω` of a smooth domain:
`∫_{∂Ω} ∑ⱼ Vⱼνⱼ dσ` for `ω = ∑ⱼ Vⱼ ∂ₓⱼ⌋dx^M`, in Clifford co-ordinates. -/
def domainFormIntegral (D : SmoothDomain m) (ω : CliffordForm m) :
    EuclideanCliffordCoordinates m :=
  ∫ ζ, 𝔈 (∑ j, (D.normal ζ) j • formFluxField ω j (𝔢 ζ)) ∂D.surfaceMeasure

/-- The flux field of a form as an operator field on `EuclideanSpace`. -/
def domainFluxField (ω : CliffordForm m) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanCliffordCoordinates m :=
  ∑ i, ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m)) (EuclideanCliffordCoordinates m)
    (EuclideanSpace.proj i) (cliffordCoordinates (formFluxField ω i) (𝔢 y))

theorem domainFluxField_apply (ω : CliffordForm m) (y v : EuclideanSpace ℝ (Fin m)) :
    domainFluxField ω y v = 𝔈 (∑ i, v i • formFluxField ω i (𝔢 y)) := by
  simp [domainFluxField, cliffordCoordinates_apply, map_sum, map_smul]

/-- The divergence of the flux field is `dω`. -/
theorem ballDiv_domainFluxField (ω : CliffordForm m) {y : EuclideanSpace ℝ (Fin m)}
    (hω : ∀ j, DifferentiableAt ℝ (cliffordCoordinates (ω (univ.erase j))) (𝔢 y)) :
    ballDiv (domainFluxField ω) y = 𝔈 (formExtDeriv ω univ (𝔢 y)) := by
  set p := 𝔢 y
  have hV : ∀ j, DifferentiableAt ℝ (cliffordCoordinates (formFluxField ω j)) p := fun j => by
    rw [cliffordCoordinates_formFluxField]; exact (hω j).const_smul (wedgeSign j (univ.erase j))
  set Dv : Fin m → EuclideanPoint m →L[ℝ] EuclideanCliffordCoordinates m :=
    fun j => fderiv ℝ (cliffordCoordinates (formFluxField ω j)) p
  set L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanPoint m :=
    (euclideanSpaceEquiv m : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanPoint m)
  have hF : HasFDerivAt (domainFluxField ω) (∑ i, (ContinuousLinearMap.smulRightL ℝ
      (EuclideanSpace ℝ (Fin m)) (EuclideanCliffordCoordinates m) (EuclideanSpace.proj i)).comp
        ((Dv i).comp L)) y := by
    have : domainFluxField ω = fun y => ∑ i, ContinuousLinearMap.smulRightL ℝ
        (EuclideanSpace ℝ (Fin m)) (EuclideanCliffordCoordinates m) (EuclideanSpace.proj i)
        (cliffordCoordinates (formFluxField ω i) (𝔢 y)) := rfl
    rw [this]
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hi : HasFDerivAt (fun y => cliffordCoordinates (formFluxField ω i) (𝔢 y))
        ((Dv i).comp L) y := by
      have h := (hV i).hasFDerivAt.comp y L.hasFDerivAt
      exact h
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanCliffordCoordinates m) (EuclideanSpace.proj i)).hasFDerivAt.comp y hi
  rw [ballDiv, hF.fderiv]
  simp only [sum_smulRightL_proj_apply_single, ContinuousLinearMap.comp_apply]
  have hD : ∀ j, Dv j (L (EuclideanSpace.single j 1)) =
      𝔈 (smoothPartial j (formFluxField ω j) p) := fun j => by
    rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply j _ p (hV j)]
    congr 1
  simp only [hD]
  rw [formExtDeriv_apply, map_sum]
  simp only [Finset.mem_univ, ↓reduceIte]
  refine sum_congr rfl fun j _ => ?_
  rw [show formFluxField ω j = fun y => wedgeSign j (univ.erase j) • ω (univ.erase j) y from rfl,
    smoothPartial_real_smul_fun]

/-- **Stokes's theorem** (Theorem 3.1) on a bounded smooth domain: `∫_{∂Ω} ω = ∫_Ω dω` for an
`(m − 1)`-form `ω` of class `C¹` near `closure Ω`. -/
theorem domainFormIntegral_eq_integral (D : SmoothDomain m) {ω : CliffordForm m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hω : ∀ j, ContDiffOn ℝ 1 (cliffordCoordinates (ω (univ.erase j))) U) :
    domainFormIntegral D ω = ∫ x in domainInner D, 𝔈 (formExtDeriv ω univ x) := by
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hsub' : {x | D.ρ x ≤ 0} ⊆ 𝔢 ⁻¹' U := fun x hx => hsub (by
    rw [closure_domainInner]; simpa using hx)
  have hV : ∀ j, ContDiffOn ℝ 1 (cliffordCoordinates (formFluxField ω j)) U := fun j => by
    rw [cliffordCoordinates_formFluxField]; exact (hω j).const_smul (wedgeSign j (univ.erase j))
  have hF : ContDiffOn ℝ 1 (domainFluxField ω) (𝔢 ⁻¹' U) := by
    unfold domainFluxField
    refine ContDiffOn.sum fun i _ => ?_
    refine (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin m))
      (EuclideanCliffordCoordinates m) (EuclideanSpace.proj i)).contDiff.comp_contDiffOn ?_
    exact (hV i).comp (euclideanSpaceEquiv m).contDiff.contDiffOn fun y hy => hy
  have h := integral_inner_ballDiv D hU' hsub' hF
  rw [domainFormIntegral, ← (integral_congr_ae (Eventually.of_forall fun ζ =>
    domainFluxField_apply ω ζ (D.normal ζ))), ← h]
  refine (setIntegral_congr_fun D.isOpen_inner.measurableSet fun x hx => ?_).trans
    (setIntegral_euclideanSpaceEquiv (fun y => 𝔈 (formExtDeriv ω univ y)) D.inner)
  have hx' : 𝔢 x ∈ U := hsub' (le_of_lt (show D.ρ x < 0 from hx))
  exact ballDiv_domainFluxField ω fun j =>
    (((hω j).contDiffAt (hU.mem_nhds hx')).differentiableAt one_ne_zero)

/-- **The Cauchy–Pompeiu formula** (Theorem 3.9) on a bounded smooth domain:
`∫_{∂Ω} f σ(x, dx) g = ∫_Ω ((f∂)g + f(∂g)) dx^M`, `f`, `g` of class `C¹` near `closure Ω`. -/
theorem domainFormIntegral_sigmaForm_mul (G : Matrix (Fin m) (Fin m) ℝ) (D : SmoothDomain m)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hg : CliffordContDiffOn 1 g U) :
    domainFormIntegral D (formMulRight (formMulLeft f (sigmaForm G)) g) =
      ∫ x in domainInner D, 𝔈 ((∑ k, smoothPartial k f x * metricDualBasis G k) * g x +
        f x * metricDirac G g x) := by
  rw [domainFormIntegral_eq_integral D hU hsub fun j => by
    rw [sigmaForm_mul_univ_erase]; exact contDiffOn_cliffordCoordinates_mul_const_mul hf hg _ _]
  refine setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun x hx => ?_
  have hxU : U ∈ 𝓝 x := hU.mem_nhds (hsub (subset_closure hx))
  rw [formExtDeriv_sigmaForm_mul_univ G ((hf.differentiableOn one_ne_zero).differentiableAt hxU)
    ((hg.differentiableOn one_ne_zero).differentiableAt hxU)]

/-- **Theorem 3.9 for `f ≡ 1`**: `∫_{∂Ω} σ(x, dx) g = ∫_Ω ∂[g] dx^M`. -/
theorem domainFormIntegral_sigmaForm_mul_one (G : Matrix (Fin m) (Fin m) ℝ) (D : SmoothDomain m)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) (hg : CliffordContDiffOn 1 g U) :
    domainFormIntegral D (formMulRight (formMulLeft (fun _ => 1) (sigmaForm G)) g) =
      ∫ x in domainInner D, 𝔈 (metricDirac G g x) := by
  rw [domainFormIntegral_sigmaForm_mul G D hU hsub contDiffOn_const hg]
  refine setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun x _ => ?_
  simp

/-- **Cauchy's theorem** (Corollary 3.10) on a bounded smooth domain: for `f` right monogenic and
`g` left monogenic near `closure Ω`, `∫_{∂Ω} f σ(x, dx) g = 0`. -/
theorem domainFormIntegral_sigmaForm_mul_eq_zero (G : Matrix (Fin m) (Fin m) ℝ)
    (D : SmoothDomain m) {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (EuclideanPoint m)} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hg : CliffordContDiffOn 1 g U)
    (hfr : ∀ x ∈ U, ∑ k, smoothPartial k f x * metricDualBasis G k = 0)
    (hgl : ∀ x ∈ U, metricDirac G g x = 0) :
    domainFormIntegral D (formMulRight (formMulLeft f (sigmaForm G)) g) = 0 := by
  rw [domainFormIntegral_sigmaForm_mul G D hU hsub hf hg]
  refine (setIntegral_congr_fun (isOpen_domainInner D).measurableSet fun x hx => ?_).trans
    (integral_zero _ _)
  have hxU := hsub (subset_closure hx)
  simp [hfr x hxU, hgl x hxU]

end CliffordAnalysis
