/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.CK.CKLogarithmExample
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularSecondCauchy

/-!
# The comparator challenge: [BPst]

Generated from `CliffordAnalysis/Literature/BrackxPincket1986BiregularSpecialTopics.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Complex MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BPst

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **[BPst, §4, Theorem], p. 4**: for `f` of class `C¹` in `Ω`, `f = T_{∂M} f − T_M ∂̄f` in `M`. -/
theorem section_4_theorem {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 1 (fun q => 𝔈 n (f q)) Ω)
    {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hz : ckBMRadiusSq (z - c) < R ^ 2) :
    𝔈 n (f z) = ckBMFlux c R f z - ∫ q in {q | ckBMRadiusSq (q - c) < R ^ 2}, 𝔈 n
        (ckPointRightDirac (fun v => f (q.1, v)) q.2 * ckBMKernelOne (q - z) +
          ckBMKernelTwo (q - z) * ckPointDirac (fun u => f (u, q.2)) q.1) := sorry

/-- **[BPst, §4, Corollary], p. 4**: for `f` biregular in `Ω`, `f = T_{∂M} f` in `M`. -/
theorem section_4_corollary {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {c : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hsub : {q | ckBMRadiusSq (q - c) ≤ R ^ 2} ⊆ Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hz : ckBMRadiusSq (z - c) < R ^ 2) : 𝔈 n (f z) = ckBMFlux c R f z := sorry

/-- **[BPst, §5], p. 5**: the function
`f(x₀, x₁, x₂) = e₀ ln √((x₀² + x₁²)(x₀² + x₂²)) + e₁ arg z₁ + e₂ arg z₂`. -/
theorem section_5 (x : EuclideanPoint (n + 1)) :
    ckLogFunction x = algebraMap ℝ _ (∑ i : Fin n, Real.log √(x 0 ^ 2 + x i.succ ^ 2)) +
      ∑ i : Fin n, arg (ckPlanePoint i x) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := sorry

/-- **[BPst, §5], p. 5**: `f` is monogenic in `Ω = ℝ³ ∖ S`, `S` the union of the half-planes
`{x₂ = 0, x₀ ≤ 0}` and `{x₁ = 0, x₀ ≤ 0}`. -/
theorem section_5_monogenic {x : EuclideanPoint (n + 1)}
    (hx : ∀ i, ckPlanePoint i x ∈ slitPlane) : ckPointDirac ckLogFunction x = 0 := sorry

end CliffordAnalysis.Comparator.BPst
