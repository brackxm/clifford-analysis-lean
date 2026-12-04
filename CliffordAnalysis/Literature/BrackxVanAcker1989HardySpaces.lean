/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.PoissonBoundedMeansL1

/-!
# [BVA89]: Hᵖ spaces of monogenic functions

F. Brackx and N. Van Acker, "Hᵖ spaces of monogenic functions," in A. Micali et al. (eds.),
*Clifford Algebras and their Applications in Mathematical Physics*, Kluwer, 177–188, 1992
(the proceedings of the 1989 Montpellier conference).

The paper's numbered results the library proves, each stated as the paper states it and proved by
one declaration of the library.  The setting: `A_m = Cl_{0,m}` (`EuclideanCliffordAlgebra m`),
`D = ∑ⱼ eⱼ ∂ⱼ` on `ℝᵐ`, vectors `x = ∑ eⱼxⱼ` (`CliffordAlgebra.ι`), `E(x) = x̄/|x|ᵐ = −x/|x|ᵐ`,
`P(x, y) = (1 − |x|²)/|x − y|ᵐ`; functions on `S^{m−1}` live on `unitSphere m`, read in
coordinates.

Where the formal statement departs from the paper:

* `σ` is the surface measure `sphereMeasure m`, not normalized; Definitions 1.2 and 1.4 and
  Theorem 3.5 are unchanged by the normalization;
* `L_p⁺` is read as `L⁺` (`IsBallHardyPlus`): integrable densities, `p ≥ 1` making `L_p ⊆ L₁` on
  the sphere; Theorem 3.5 is stated as the equality, for each `F ∈ L⁺`, of the functions of
  Definitions 1.2 and 1.4 in the ball;
* Theorems 2.12, 3.4 and 3.6 are stated for `m ≥ 2`, the sphere `S^{m−1}` being at least a circle;
* Theorem 3.4 is stated with `|·|` read in coordinates and the bound of the means as a bound of the
  integrals; for `p = 1` the paper's proof takes a weakly convergent subsequence in the unit ball
  of `L₁`, which is not weakly compact, and the proof here keeps the limit absolutely continuous by
  the subharmonicity of `|f|^{(m−1)/m}` instead.  Not stated:
  Lemmas 2.1–2.2, 2.4, 2.9, Proposition 2.5, the Theorem of §2.2 (Marcinkiewicz), Theorems 2.8,
  2.10 (Korányi), 2.11 and 2.13 on complex measures, Lemma 3.3 and Definitions 1.1, 1.3 and 3.2,
  which need the maximal function and Poisson integrals of measures on the sphere.

Each declaration's docstring gives the page. This file is [BVA89]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis.BVA89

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
              CliffordAlgebra.ι (euclideanQuadraticForm m) y)) :=
  algebraMap_poisson_eq_sub hx hx1.ne hy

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
        𝔈 m (f x) = ((sphereMeasure m).real univ)⁻¹ • ballPoissonIntegral F x := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  exact bounded_means_iff_poisson_of_one_le (by omega) hp hf

/-- **[BVA89, Theorem 3.5], p. 187**: `H_p^{(2)} = H_p^{(4)}`: for `F ∈ L_p⁺`,
`∫ P(x, y) dσ(y) F(y) = ∫ E(y − x) dΣ(y) F(y)` in `B_m`. -/
theorem theorem_3_5 {F : unitSphere m → EuclideanCliffordAlgebra m} (hF : IsBallHardyPlus F)
    {x : EuclideanPoint m} (hx : euclideanNormSq x < 1) :
    ballPoissonIntegral F x = ballCauchyIntegral F x :=
  ballPoissonIntegral_eq_ballCauchyIntegral hF hx

/-- **[BVA89, Theorem 2.7], p. 181**: let `F ∈ L₁(S^{m−1})`; then almost every point of `S^{m−1}`
is a Lebesgue point. -/
theorem theorem_2_7 {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Integrable (fun u => 𝔈 m (F u)) (sphereMeasure m)) :
    ∀ᵐ ξ : unitSphere m ∂sphereMeasure m, Tendsto (fun δ : ℝ =>
      ((sphereMeasure m).real {η : unitSphere m | euclideanNorm (𝔢 m η - 𝔢 m ξ) < δ})⁻¹ *
        ∫ η in {η : unitSphere m | euclideanNorm (𝔢 m η - 𝔢 m ξ) < δ}, ‖𝔈 m (F η) - 𝔈 m (F ξ)‖
          ∂sphereMeasure m) (𝓝[>] 0) (𝓝 0) :=
  ae_tendsto_sphere_euclideanNorm_average hF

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
      (𝓝 (𝔈 m (F ξ))) :=
  tendsto_ballPoissonIntegral_cone hm hF hξ hC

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
          (𝓝 (𝔈 m (F ξ))) :=
  smoothMonogenicOnNhd_and_ae_tendsto_ballPoissonIntegral hm hF

end CliffordAnalysis.BVA89
