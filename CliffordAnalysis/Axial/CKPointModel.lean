/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Axial.FueterSceLocal

/-!
# The point model of the CK operator and its bridge to `ℝ × ℝⁿ`

The CK operator `∂₀ + ∑ eᵢ∂ᵢ` with values in `Cl_{0,n}` has two domain models in the library:
`smoothCKDirac` on `ℝ × EuclideanPoint n` (`Axial/Basic.lean`) and, defined here, `ckPointDirac`
on `EuclideanPoint (n + 1)`, through the partial derivatives `ckPartial j` of the coordinates.
The splitting `ckPointEquiv n : EuclideanPoint (n + 1) ≃L[ℝ] ℝ × EuclideanPoint n` carries one to
the other: for `f` on `ℝ^{n+1}` with differentiable coordinates at `(ckPointEquiv n).symm p`,

* `∂₀(f ∘ split⁻¹)(p) = ∂₀f` (`smoothCKTimeDerivative_comp_ckPointEquiv_symm`),
* `D(f ∘ split⁻¹)(p) = ∑ⱼ eⱼ ∂ⱼ₊₁f` (`smoothCKSpatialDirac_comp_ckPointEquiv_symm`),
* `(∂₀ + D)(f ∘ split⁻¹)(p) = ckPointDirac f` (`smoothCKDirac_comp_ckPointEquiv_symm`), and the
  same read from the other side, `ckPointDirac (F ∘ split) = (∂₀ + D) F ∘ split`
  (`ckPointDirac_comp_ckPointEquiv`);

and monogenicity at a point is the same in the two models
(`smoothCKMonogenicAt_comp_ckPointEquiv_symm_iff`). The splitting preserves the measure
(`measurePreserving_ckPointEquiv`).
-/

@[expose] public section

noncomputable section

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Derivatives of `Cl_{0,n}`-valued functions on `ℝ^{n+1}` -/

/-- The partial derivative `∂ⱼ f` of `f : ℝ^{n+1} → Cl_{0,n}`, through its coordinates. -/
def ckPartial (j : Fin (n + 1)) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  (𝔈 n).symm (fderiv ℝ (fun y => 𝔈 n (f y)) x (standardBasisVector j))

/-- **The CK Dirac operator** `D f = ∂₀ f + ∑ eᵢ ∂ᵢ f` on `ℝ^{n+1}`. -/
def ckPointDirac (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckPartial 0 f x + ∑ i : Fin n, ιₙ (standardBasisVector i) * ckPartial i.succ f x

/-- **The right CK Dirac operator** `f D = ∂₀ f + ∑ (∂ᵢ f) eᵢ`. -/
def ckPointRightDirac (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckPartial 0 f x + ∑ i : Fin n, ckPartial i.succ f x * ιₙ (standardBasisVector i)

/-- `D 0 = 0`. -/
theorem ckPointDirac_zero (x : EuclideanPoint (n + 1)) :
    ckPointDirac (fun _ => (0 : EuclideanCliffordAlgebra n)) x = 0 := by
  simp [ckPointDirac, ckPartial]

/-- `0 D = 0`. -/
theorem ckPointRightDirac_zero (x : EuclideanPoint (n + 1)) :
    ckPointRightDirac (fun _ => (0 : EuclideanCliffordAlgebra n)) x = 0 := by
  simp [ckPointRightDirac, ckPartial]

/-! ## The splitting preserves the measure -/

open MeasureTheory in
/-- The splitting `ℝ^{n+1} ≅ ℝ × ℝⁿ` preserves the measure. -/
theorem measurePreserving_ckPointEquiv :
    MeasurePreserving (ckPointEquiv n) volume (volume.prod volume) := by
  convert volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 using 1
  funext x
  simp [MeasurableEquiv.piFinSuccAbove]

/-! ## The bridge to `ℝ × ℝⁿ` -/

section Bridge

variable {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}

/-- The derivative of the coordinates of `f ∘ split⁻¹` is that of `f`, composed with `split⁻¹`. -/
theorem hasFDerivAt_ckCoordinates_comp_ckPointEquiv_symm
    (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) ((ckPointEquiv n).symm p)) :
    HasFDerivAt (ckCoordinates fun q => f ((ckPointEquiv n).symm q))
      ((fderiv ℝ (fun y => 𝔈 n (f y)) ((ckPointEquiv n).symm p)).comp
        ((ckPointEquiv n).symm : ℝ × EuclideanPoint n →L[ℝ] EuclideanPoint (n + 1))) p :=
  hf.hasFDerivAt.comp p (ckPointEquiv n).symm.hasFDerivAt

/-- **`∂₀` through the splitting**: `∂₀(f ∘ split⁻¹) = ∂₀f`. -/
theorem smoothCKTimeDerivative_comp_ckPointEquiv_symm
    (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) ((ckPointEquiv n).symm p)) :
    smoothCKTimeDerivative (fun q => f ((ckPointEquiv n).symm q)) p =
      ckPartial 0 f ((ckPointEquiv n).symm p) := by
  have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint n)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hc := (hasFDerivAt_ckCoordinates_comp_ckPointEquiv_symm hf).comp_hasDerivAt p.1 hl
  rw [smoothCKTimeDerivative, ckPartial, ← ckPointEquiv_symm_one_zero]
  congr 1
  funext s
  exact (hasDerivAt_pi.1 hc s).deriv

/-- **`D` through the splitting**: `D(f ∘ split⁻¹) = ∑ⱼ eⱼ ∂ⱼ₊₁f`. -/
theorem smoothCKSpatialDirac_comp_ckPointEquiv_symm
    (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) ((ckPointEquiv n).symm p)) :
    smoothCKSpatialDirac (fun q => f ((ckPointEquiv n).symm q)) p =
      ∑ j, ιₙ (standardBasisVector j) * ckPartial j.succ f ((ckPointEquiv n).symm p) := by
  have hr : HasFDerivAt (fun x : EuclideanPoint n => (p.1, x))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) p.2 := hasFDerivAt_prodMk_right p.1 p.2
  have hc : HasFDerivAt (cliffordCoordinates fun x => f ((ckPointEquiv n).symm (p.1, x)))
      (((fderiv ℝ (fun y => 𝔈 n (f y)) ((ckPointEquiv n).symm p)).comp
        ((ckPointEquiv n).symm : ℝ × EuclideanPoint n →L[ℝ] EuclideanPoint (n + 1))).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n))) p.2 :=
    HasFDerivAt.comp (g := ckCoordinates fun q => f ((ckPointEquiv n).symm q)) p.2
      (hasFDerivAt_ckCoordinates_comp_ckPointEquiv_symm hf) hr
  rw [smoothCKSpatialDirac, smoothDirac]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul]
  congr 1
  apply (𝔈 n).injective
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply j _ _ hc.differentiableAt,
    hc.fderiv, ckPartial, LinearEquiv.apply_symm_apply, ← ckPointEquiv_symm_zero_standardBasisVector]
  rfl

/-- **`∂₀ + D` through the splitting**: `(∂₀ + D)(f ∘ split⁻¹) = ckPointDirac f ∘ split⁻¹`. -/
theorem smoothCKDirac_comp_ckPointEquiv_symm
    (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) ((ckPointEquiv n).symm p)) :
    smoothCKDirac (fun q => f ((ckPointEquiv n).symm q)) p =
      ckPointDirac f ((ckPointEquiv n).symm p) := by
  rw [smoothCKDirac, smoothCKTimeDerivative_comp_ckPointEquiv_symm hf,
    smoothCKSpatialDirac_comp_ckPointEquiv_symm hf, ckPointDirac]

/-- **`ckPointDirac` through the splitting**: `ckPointDirac (F ∘ split) = (∂₀ + D) F ∘ split`. -/
theorem ckPointDirac_comp_ckPointEquiv {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {y : EuclideanPoint (n + 1)} (hF : DifferentiableAt ℝ (ckCoordinates F) (ckPointEquiv n y)) :
    ckPointDirac (fun z => F (ckPointEquiv n z)) y = smoothCKDirac F (ckPointEquiv n y) := by
  have hf : DifferentiableAt ℝ (fun z => 𝔈 n (F (ckPointEquiv n z)))
      ((ckPointEquiv n).symm (ckPointEquiv n y)) := by
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact hF.comp y (ckPointEquiv n).differentiableAt
  have h := smoothCKDirac_comp_ckPointEquiv_symm hf
  simp only [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- **Monogenicity through the splitting**: `f ∘ split⁻¹` is monogenic at `p` exactly when the
coordinates of `f` are smooth at `split⁻¹ p` and `ckPointDirac f` vanishes there. -/
theorem smoothCKMonogenicAt_comp_ckPointEquiv_symm_iff :
    SmoothCKMonogenicAt (fun q => f ((ckPointEquiv n).symm q)) p ↔
      ContDiffAt ℝ ∞ (fun y => 𝔈 n (f y)) ((ckPointEquiv n).symm p) ∧
        ckPointDirac f ((ckPointEquiv n).symm p) = 0 := by
  have hs : ContDiffAt ℝ ∞ (ckCoordinates fun q => f ((ckPointEquiv n).symm q)) p ↔
      ContDiffAt ℝ ∞ (fun y => 𝔈 n (f y)) ((ckPointEquiv n).symm p) := by
    refine ⟨fun h => ?_, fun h => h.comp p (ckPointEquiv n).symm.contDiff.contDiffAt⟩
    have h' := h.comp ((ckPointEquiv n).symm p) (ckPointEquiv n).contDiff.contDiffAt
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    simp [ckCoordinates]
  refine ⟨fun h => ⟨hs.1 h.1, ?_⟩, fun h => ⟨hs.2 h.1, ?_⟩⟩
  · rw [← smoothCKDirac_comp_ckPointEquiv_symm ((hs.1 h.1).differentiableAt (by simp))]
    exact h.2
  · rw [smoothCKDirac_comp_ckPointEquiv_symm (h.1.differentiableAt (by simp))]
    exact h.2

end Bridge

end CliffordAnalysis
