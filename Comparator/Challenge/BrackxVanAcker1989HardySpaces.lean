/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.PoissonBoundedMeansL1

/-!
# The comparator challenge: [BVA89]

Generated from `CliffordAnalysis/Literature/BrackxVanAcker1989HardySpaces.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BVA89

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv

variable {m : ℕ}

/-- **[BVA89, Lemma 3.1], p. 186**: for each `0 ≠ x ∈ B_m` and each `y ∈ S^{m−1}`,
`P(x, y) = E(y − x) y − (1/|x|^{m−2}) E(y − x*) y`, `x* = x/|x|²`. -/
theorem lemma_3_1 {x y : EuclideanPoint m} (hx : x ≠ 0) (hx1 : euclideanNormSq x < 1)
    (hy : euclideanNormSq y = 1) :
    algebraMap ℝ (EuclideanCliffordAlgebra m)
        ((1 - euclideanNormSq x) / euclideanNorm (x - y) ^ m) =
      (euclideanNorm (y - x) ^ m)⁻¹ •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) (x - y) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) y) -
        (euclideanNormSq x / euclideanNorm x ^ m) •
          ((euclideanNorm (y - (euclideanNormSq x)⁻¹ • x) ^ m)⁻¹ •
            (CliffordAlgebra.ι (euclideanQuadraticForm m) ((euclideanNormSq x)⁻¹ • x - y) *
              CliffordAlgebra.ι (euclideanQuadraticForm m) y)) := sorry

/-- **[BVA89, Theorem 3.4], p. 186**: `H_p^{(1)} = H_p^{(2)}`, `1 ≤ p < ∞`: a left monogenic `f` in
`B_m` has `sup_{r<1} ∫ |f(rξ)|ᵖ dσ(ξ) < ∞` iff `f = P[F]` for an `F ∈ L_p⁺`. -/
theorem theorem_3_4 (hm : 2 ≤ m) {p : ℝ} (hp : 1 ≤ p)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) :
    (∃ M : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ u, ‖𝔈 m (f (r • 𝔢 m u))‖ ^ p ∂sphereMeasure m ≤ M) ↔
    ∃ F : unitSphere m → EuclideanCliffordAlgebra m, IsBallHardyPlus F ∧
      MemLp (fun u => 𝔈 m (F u)) (ENNReal.ofReal p) (sphereMeasure m) ∧
      ∀ x, euclideanNormSq x < 1 →
        𝔈 m (f x) = ((sphereMeasure m).real univ)⁻¹ • ballPoissonIntegral F x := sorry

/-- **[BVA89, Theorem 3.5], p. 187**: `H_p^{(2)} = H_p^{(4)}`: for `F ∈ L_p⁺`,
`∫ P(x, y) dσ(y) F(y) = ∫ E(y − x) dΣ(y) F(y)` in `B_m`. -/
theorem theorem_3_5 {F : unitSphere m → EuclideanCliffordAlgebra m} (hF : IsBallHardyPlus F)
    {x : EuclideanPoint m} (hx : euclideanNormSq x < 1) :
    ballPoissonIntegral F x = ballCauchyIntegral F x := sorry

/-- **[BVA89, Theorem 2.7], p. 181**: let `F ∈ L₁(S^{m−1})`; then almost every point of `S^{m−1}`
is a Lebesgue point. -/
theorem theorem_2_7 {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (fun u => 𝔈 m (F u)) (sphereMeasure m)) :
    ∀ᵐ ξ : unitSphere m ∂sphereMeasure m, Tendsto (fun δ : ℝ =>
      ((sphereMeasure m).real {η : unitSphere m | euclideanNorm (𝔢 m η - 𝔢 m ξ) < δ})⁻¹ *
        ∫ η in {η : unitSphere m | euclideanNorm (𝔢 m η - 𝔢 m ξ) < δ}, ‖𝔈 m (F η) - 𝔈 m (F ξ)‖
          ∂sphereMeasure m) (𝓝[>] 0) (𝓝 0) := sorry

/-- **[BVA89, Theorem 2.12], p. 185**: let `F ∈ L₁(S^{m−1})` and let `ξ` be a Lebesgue point of
`F`; then `(K-lim P[F])(ξ) = F(ξ)`. -/
theorem theorem_2_12 (hm : 2 ≤ m) {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (fun u => 𝔈 m (F u)) (sphereMeasure m)) {ξ : unitSphere m}
    (hξ : Tendsto (fun δ : ℝ =>
      ((sphereMeasure m).real {η : unitSphere m | euclideanNorm (𝔢 m η - 𝔢 m ξ) < δ})⁻¹ *
        ∫ η in {η : unitSphere m | euclideanNorm (𝔢 m η - 𝔢 m ξ) < δ}, ‖𝔈 m (F η) - 𝔈 m (F ξ)‖
          ∂sphereMeasure m) (𝓝[>] 0) (𝓝 0))
    {C : ℝ} (hC : 1 < C) :
    Tendsto (fun x => ((sphereMeasure m).real univ)⁻¹ • ballPoissonIntegral F x)
      (𝓝[{x | euclideanNorm (𝔢 m ξ - x) < C * (1 - euclideanNorm x)}] (𝔢 m ξ))
      (𝓝 (𝔈 m (F ξ))) := sorry

/-- **[BVA89, Theorem 3.6], p. 187**: `H_p^{(2)} ⊆ H_p^{(3)}`: for `F ∈ L_p⁺`, `P[F]` is monogenic
in `B_m` and `(K-lim P[F])(ξ) = F(ξ)` `σ`-a.e. on `S^{m−1}`. -/
theorem theorem_3_6 (hm : 2 ≤ m) {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : IsBallHardyPlus F) :
    SmoothMonogenicOnNhd
        (fun x => (𝔈 m).symm (((sphereMeasure m).real univ)⁻¹ • ballPoissonIntegral F x))
        {x | euclideanNormSq x < 1} ∧
      ∀ C : ℝ, 1 < C → ∀ᵐ ξ : unitSphere m ∂sphereMeasure m,
        Tendsto (fun x => ((sphereMeasure m).real univ)⁻¹ • ballPoissonIntegral F x)
          (𝓝[{x | euclideanNorm (𝔢 m ξ - x) < C * (1 - euclideanNorm x)}] (𝔢 m ξ))
          (𝓝 (𝔈 m (F ξ))) := sorry

end CliffordAnalysis.Comparator.BVA89
