/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.TubeCauchy
public import CliffordAnalysis.GeneralizedTaylor.CKOrderTest
public import CliffordAnalysis.GeneralizedTaylor.LaurentCoefficientLimit

/-!
# Theorem 5.4.2 through the tubes about the axis, for polynomial test functions

[DSS92, II.5.4, Theorem 5.4.2 and its proof, p. 276; (5.4)–(5.6), p. 275], `q = 1`, in the
`(x₀, x)` model with `x ∈ ℝ^{n+1}` (`p = n + 1`). The source computes the generalized Laurent
coefficient of `f` against `φ` as the flux `⟨L_k(f), φ⟩ = ∫_{∂V} ψ dσ f` through a tube
`V = B_ρ × U` about the axis, `ψ = T_k⁻¹(φ)`, and concludes from the weak limits of
`ρ^{k+p−1} f^i_ρ` that it is `⟨f²_0, φ⟩`. Here `φ(x₀) P̃ₖ`, `φ` a real polynomial and
`Pₖ ∈ M⁺(n + 1, k)`, `ψ = GCK_k[φ Pₖ]˜` (`generalizedCKOrderPolyRight`), and `f` monogenic off
`L × {0}`:

* `tubeCoeffOne`, `tubeCoeffTwo` — the source's pieces of `f` on the sphere `{x₀} × S_ρ` paired
  with `P̃ₖ` over the sphere, `∫ P̃ₖ(ω) f(x₀, ρω) dσ` and `∫ P̃ₖ(ω) ω f(x₀, ρω) dσ`.
* `sphereFlux_ckTubeField_generalizedCKOrderPolyRight` — **the four pieces** (p. 275): on the sphere
  bundle, `∫ ψ ω f dσ = ρ^{n+k} (A_ρ ∫ P̃ₖ ω f − B_ρ ∫ P̃ₖ f)` with the real coefficients
  `A_ρ`, `B_ρ` of `ψ = ρᵏ (A_ρ P̃ₖ + B_ρ P̃ₖ ξ)`, by `ξ² = −1`.
* `tubeTestPairing`, `tubeTestPairing_apply`, `intervalIntegrable_IccExtend_smul` —
  `θ ↦ ∫_c^d θ(t) g(t) dt` on the continuous test functions on `[c, d]`.
* `continuous_tubeCoeff`, `continuous_generalizedCKSphereEvenCoeff`,
  `continuous_generalizedCKSphereOddCoeff`, `contDiff_ckCoordinates_generalizedCKOrderPolyRight`,
  `continuous_reverse_realize`, `continuous_ι_unitSphere`,
  `euclideanCliffordCoordinateEquiv_reverse_eq` — regularity of the pieces.
* `integral_sphereFlux_ckTubeField_generalizedCKOrderPolyRight` — **the flux through the sphere
  bundle is `ρ^{n+k} (⟨A_ρ, f²_ρ⟩ − ⟨B_ρ, f¹_ρ⟩)`**.
* `generalizedLaurentCoefficient_eq_of_tendsto` — **Theorem 5.4.2**: if, along `ρⱼ → 0+`,
  `ρⱼ^{n+k} ⟨θ, f^i_{ρⱼ}⟩ → T^i(θ)` for every test function `θ` (the weak limits of the
  source's hypothesis), then the flux `∫_{∂V} ψ dσ f` through the tube `(c, d) × B_{ρ₀}`,
  `c, d ∉ L`,
  is `T²(φ)`: the Laurent coefficient is the weak limit of `ρ^{k+p−1} f²_ρ`. The flux through the
  sphere bundle tends to the flux through the tube (`tendsto_ckTubeLateral`, the caps are
  negligible), it equals `ρ^{n+k} (⟨A_ρ, f²_ρ⟩ − ⟨B_ρ, f¹_ρ⟩)`, `A_ρ → φ` and `B_ρ → 0` uniformly
  ((5.5)–(5.6)), and Banach–Steinhaus (`tendsto_add_generalizedLaurent`) passes to the limit.

## Deviations from the source

The test function is `φ P̃ₖ` with `φ` a real polynomial and one `Pₖ` (the source's `φ` is an
analytic `M_r^+(p, k; C)`-valued function on a neighbourhood of `K`); `ψ` is its generalized CK
extension, entire. The source's `f^i_ρ` are `A(U, M_l^+(p, k))`-valued and paired with `ψ^i_ρ` through
`⟨f, g⟩ = ∫_{S^{p−1}} f g dΣ`; here the pairing with the fixed `P̃ₖ` is taken first
(`tubeCoeffOne`, `tubeCoeffTwo`), which is what the flux sees, and the weak limits are those of
these Clifford-valued functions of `x₀` against real continuous test functions on `[c, d]`. The
source's `L_k(f)` itself, defined through the duality of Theorem 5.3.2, is read as the tube flux.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- `∫_{S^n} P̃ₖ(ω) f(t, ρω) dσ`, in coordinates. -/
def tubeCoeffOne (P : CliffordPolynomial (n + 1))
    (f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (ρ t : ℝ) :
    EuclideanCliffordCoordinates (n + 1) :=
  ∫ u : unitSphere (n + 1), euclideanCliffordCoordinateEquiv (n + 1)
    (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) u)) *
      f (t, ρ • euclideanSpaceEquiv (n + 1) u)) ∂sphereMeasure (n + 1)

/-- `∫_{S^n} P̃ₖ(ω) ω f(t, ρω) dσ`, in coordinates. -/
def tubeCoeffTwo (P : CliffordPolynomial (n + 1))
    (f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (ρ t : ℝ) :
    EuclideanCliffordCoordinates (n + 1) :=
  ∫ u : unitSphere (n + 1), euclideanCliffordCoordinateEquiv (n + 1)
    (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) u)) *
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) u) *
        f (t, ρ • euclideanSpaceEquiv (n + 1) u)) ∂sphereMeasure (n + 1)

theorem euclideanCliffordCoordinateEquiv_reverse_eq (z : EuclideanCliffordAlgebra (n + 1)) :
    𝔈 (CliffordAlgebra.reverse z) = reverseCoordEquiv (n + 1) (𝔈 z) := by
  have := congrFun (cliffordCoordinates_smoothReverse (fun _ : EuclideanPoint (n + 1) => z)) 0
  simpa [smoothReverse, cliffordCoordinates_apply] using this

theorem continuous_reverse_realize (P : CliffordPolynomial (n + 1)) :
    Continuous fun u : unitSphere (n + 1) =>
      𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u))) := by
  simp only [euclideanCliffordCoordinateEquiv_reverse_eq]
  exact (reverseCoordEquiv (n + 1)).continuous.comp
    ((cliffordPolynomialRealize_smooth P).continuous.comp
      ((𝔢).continuous.comp continuous_subtype_val))

theorem continuous_ι_unitSphere :
    Continuous fun u : unitSphere (n + 1) => 𝔈 (ι₁ (𝔢 u)) :=
  (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)

/-- **The four pieces** [DSS92, II.5.4, p. 275] for any `ψ` which on the sphere `{t} × S_ρ` is
`ρᵏ (A P̃ₖ(ξ) + B P̃ₖ(ξ) ξ)`: `∫ ψ ω f dσ = ρ^{n+k} (A ∫ P̃ₖ ω f − B ∫ P̃ₖ f)`. -/
theorem sphereFlux_ckTubeField_of_smul_unit {k : ℕ} (P : CliffordPolynomial (n + 1))
    {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {ψ : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {ρ t A B : ℝ}
    (hψ : ∀ u : unitSphere (n + 1), ψ (t, ρ • 𝔢 u) = ρ ^ k •
      (A • CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) +
        B • (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * ι₁ (𝔢 u))))
    (hf : Continuous fun u : unitSphere (n + 1) => 𝔈 (f (t, ρ • 𝔢 u))) :
    sphereFlux (fun x => ckTubeField ψ f (t, x)) ρ =
      ρ ^ (n + k) • (A • tubeCoeffTwo P f ρ t - B • tubeCoeffOne P f ρ t) := by
  have hpt : ∀ u : unitSphere (n + 1),
      ρ ^ (n + 1 - 1) • ckTubeField ψ f (t, ρ • (u : 𝔼)) u =
        ρ ^ (n + k) • (A • 𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) *
          ι₁ (𝔢 u) * f (t, ρ • 𝔢 u)) - B • 𝔈 (CliffordAlgebra.reverse
            (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * f (t, ρ • 𝔢 u))) := fun u => by
    have hξ : euclideanNormSq (𝔢 u) = 1 := euclideanNormSq_euclideanSpaceEquiv u
    rw [ckTubeField, mulFieldBilin_apply]
    simp only [ckCoordinates, cliffordVectorCoord_apply, cliffordMulCoord_apply, map_smul]
    rw [hψ u]
    set X := CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u))
    set F := f (t, ρ • 𝔢 u)
    have hιι : ι₁ (𝔢 u) * (ι₁ (𝔢 u) * F) = -F := by
      rw [← mul_assoc, ι_mul_ι_self, hξ]; simp
    have hal : (ρ ^ k • (A • X + B • (X * ι₁ (𝔢 u)))) * ι₁ (𝔢 u) * F =
        ρ ^ k • (A • (X * ι₁ (𝔢 u) * F) - B • (X * F)) := by
      simp only [add_mul, smul_mul_assoc, mul_assoc, hιι, mul_neg]
      module
    rw [hal, map_smul, map_sub, map_smul, map_smul, smul_smul, Nat.add_sub_cancel, ← pow_add]
  have hc1 : Continuous fun u : unitSphere (n + 1) =>
      𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * f (t, ρ • 𝔢 u)) := by
    have e : (fun u : unitSphere (n + 1) =>
        𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * f (t, ρ • 𝔢 u))) =
        fun u : unitSphere (n + 1) =>
          𝕄 (𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u))))
            (𝔈 (f (t, ρ • 𝔢 u))) := funext fun u => (cliffordMulCoord_apply _ _).symm
    rw [e]
    exact ((𝕄).continuous.comp (continuous_reverse_realize P)).clm_apply hf
  have hc2 : Continuous fun u : unitSphere (n + 1) =>
      𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * ι₁ (𝔢 u) *
        f (t, ρ • 𝔢 u)) := by
    have e : (fun u : unitSphere (n + 1) =>
        𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * ι₁ (𝔢 u) *
          f (t, ρ • 𝔢 u))) =
        fun u : unitSphere (n + 1) =>
          𝕄 (𝕄 (𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u))))
            (𝔈 (ι₁ (𝔢 u)))) (𝔈 (f (t, ρ • 𝔢 u))) :=
      funext fun u => by rw [cliffordMulCoord_apply, cliffordMulCoord_apply]
    rw [e]
    have hin : Continuous fun u : unitSphere (n + 1) =>
        𝕄 (𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u))))
          (𝔈 (ι₁ (𝔢 u))) :=
      ((𝕄).continuous.comp (continuous_reverse_realize P)).clm_apply continuous_ι_unitSphere
    exact ((𝕄).continuous.comp hin).clm_apply hf
  have h2' : Integrable (fun u : unitSphere (n + 1) => A •
      𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * ι₁ (𝔢 u) *
        f (t, ρ • 𝔢 u))) (sphereMeasure (n + 1)) :=
    (integrable_sphereMeasure_of_continuous hc2).smul A
  have h1' : Integrable (fun u : unitSphere (n + 1) => B •
      𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) *
        f (t, ρ • 𝔢 u))) (sphereMeasure (n + 1)) :=
    (integrable_sphereMeasure_of_continuous hc1).smul B
  rw [sphereFlux, integral_congr_ae (Eventually.of_forall hpt), integral_smul,
    integral_sub h2' h1', integral_smul, integral_smul]
  rfl

/-- **The four pieces** [DSS92, II.5.4, p. 275]: on the sphere `{t} × S_ρ`, the flux density of
`ψ = GCK_k[φ Pₖ]˜` against `f` integrates to `ρ^{n+k} (A_ρ ∫ P̃ₖ ω f − B_ρ ∫ P̃ₖ f)`, for `f`
continuous on the sphere. -/
theorem sphereFlux_ckTubeField_generalizedCKOrderPolyRight {k N : ℕ}
    {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (n + 1) k) (φ : ℝ → ℝ)
    {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (ρ t : ℝ)
    (hf : Continuous fun u : unitSphere (n + 1) => 𝔈 (f (t, ρ • 𝔢 u))) :
    sphereFlux (fun x => ckTubeField (generalizedCKOrderPolyRight (n + 1) k N P φ) f (t, x)) ρ =
      ρ ^ (n + k) • (generalizedCKSphereEvenCoeff (n + 1) k N φ ρ t • tubeCoeffTwo P f ρ t -
        generalizedCKSphereOddCoeff (n + 1) k N φ ρ t • tubeCoeffOne P f ρ t) :=
  sphereFlux_ckTubeField_of_smul_unit P
    (fun u => generalizedCKOrderPolyRight_smul_unit hP (𝔢 u)
        (euclideanNormSq_euclideanSpaceEquiv u) t) hf

/-! ## The pairing with test functions on `[c, d]` -/

section Pairing

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem intervalIntegrable_IccExtend_smul {c d : ℝ} (hcd : c ≤ d) {g : ℝ → V}
    (hg : ContinuousOn g (Icc c d)) (θ : C(Icc c d, ℝ)) :
    IntervalIntegrable (fun t => IccExtend hcd θ t • g t) volume c d := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [uIcc_of_le hcd]
  exact (θ.continuous.Icc_extend').continuousOn.smul hg

/-- **The pairing `⟨θ, g⟩ = ∫_c^d θ(t) g(t) dt`** with the real continuous test functions on
`[c, d]`, a continuous linear functional for `g` continuous on `[c, d]`. -/
def tubeTestPairing {c d : ℝ} (hcd : c ≤ d) {g : ℝ → V} (hg : ContinuousOn g (Icc c d)) :
    C(Icc c d, ℝ) →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun θ => ∫ t in c..d, IccExtend hcd θ t • g t
      map_add' := fun θ₁ θ₂ => by
        rw [← intervalIntegral.integral_add (intervalIntegrable_IccExtend_smul hcd hg θ₁)
          (intervalIntegrable_IccExtend_smul hcd hg θ₂)]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp [IccExtend_apply, add_smul]
      map_smul' := fun r θ => by
        rw [← intervalIntegral.integral_smul]
        refine intervalIntegral.integral_congr fun t _ => ?_
        simp [IccExtend_apply, smul_smul] }
    (∫ t in c..d, ‖g t‖) fun θ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hgi : IntervalIntegrable (fun t => ‖g t‖) volume c d := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hcd]
        exact hg.norm
      calc ‖∫ t in c..d, IccExtend hcd θ t • g t‖ ≤ ∫ t in c..d, ‖θ‖ * ‖g t‖ := by
            refine intervalIntegral.norm_integral_le_of_norm_le hcd
              (Eventually.of_forall fun t _ => ?_) (hgi.const_mul _)
            rw [norm_smul, IccExtend_apply]
            exact mul_le_mul_of_nonneg_right (θ.norm_coe_le_norm _) (norm_nonneg _)
        _ = (∫ t in c..d, ‖g t‖) * ‖θ‖ := by
            rw [intervalIntegral.integral_const_mul]; ring

theorem tubeTestPairing_apply {c d : ℝ} (hcd : c ≤ d) {g : ℝ → V} (hg : ContinuousOn g (Icc c d))
    (θ : C(Icc c d, ℝ)) : tubeTestPairing hcd hg θ = ∫ t in c..d, IccExtend hcd θ t • g t := rfl

end Pairing

/-! ## Theorem 5.4.2 -/

section Main

variable {k N : ℕ} {P : CliffordPolynomial (n + 1)} {φ : ℝ → ℝ}
  {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}

/-- The coefficients `t ↦ ∫ P̃ₖ f(t, ρ ·)`, `t ↦ ∫ P̃ₖ ω f(t, ρ ·)` are continuous for `ρ > 0`,
`f` continuous off the axis. -/
theorem continuous_tubeCoeff (P : CliffordPolynomial (n + 1))
    (hfc : ContinuousOn (ckCoordinates f) {p | p.2 ≠ 0}) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (tubeCoeffOne P f ρ) ∧ Continuous (tubeCoeffTwo P f ρ) := by
  have hF : Continuous fun q : ℝ × unitSphere (n + 1) => 𝔈 (f (q.1, ρ • 𝔢 q.2)) :=
    hfc.comp_continuous (continuous_fst.prodMk
      (((𝔢).continuous.comp (continuous_subtype_val.comp continuous_snd)).const_smul ρ))
      fun q => smul_euclideanSpaceEquiv_ne_zero hρ q.2
  have hX : Continuous fun q : ℝ × unitSphere (n + 1) =>
      𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 q.2))) :=
    (continuous_reverse_realize P).comp continuous_snd
  have hι : Continuous fun q : ℝ × unitSphere (n + 1) => 𝔈 (ι₁ (𝔢 q.2)) :=
    continuous_ι_unitSphere.comp continuous_snd
  constructor
  · have hK : Continuous (Function.uncurry fun (t : ℝ) (u : unitSphere (n + 1)) =>
        𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) *
          f (t, ρ • 𝔢 u))) := by
      have e : (Function.uncurry fun (t : ℝ) (u : unitSphere (n + 1)) =>
          𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) *
            f (t, ρ • 𝔢 u))) = fun q : ℝ × unitSphere (n + 1) =>
          𝕄 (𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 q.2))))
            (𝔈 (f (q.1, ρ • 𝔢 q.2))) := funext fun q => (cliffordMulCoord_apply _ _).symm
      rw [e]
      exact ((𝕄).continuous.comp hX).clm_apply hF
    have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure (n + 1)) hK
      isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact h
  · have hK : Continuous (Function.uncurry fun (t : ℝ) (u : unitSphere (n + 1)) =>
        𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * ι₁ (𝔢 u) *
          f (t, ρ • 𝔢 u))) := by
      have e : (Function.uncurry fun (t : ℝ) (u : unitSphere (n + 1)) =>
          𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * ι₁ (𝔢 u) *
            f (t, ρ • 𝔢 u))) = fun q : ℝ × unitSphere (n + 1) =>
          𝕄 (𝕄 (𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 q.2))))
            (𝔈 (ι₁ (𝔢 q.2)))) (𝔈 (f (q.1, ρ • 𝔢 q.2))) :=
        funext fun q => by
          rw [cliffordMulCoord_apply, cliffordMulCoord_apply]
          rfl
      rw [e]
      have hin : Continuous fun q : ℝ × unitSphere (n + 1) =>
          𝕄 (𝔈 (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 q.2))))
            (𝔈 (ι₁ (𝔢 q.2))) := ((𝕄).continuous.comp hX).clm_apply hι
      exact ((𝕄).continuous.comp hin).clm_apply hF
    have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure (n + 1)) hK
      isCompact_univ
    simp only [Measure.restrict_univ] at h
    exact h

/-- The coefficient `A_ρ` is continuous in `t`. -/
theorem continuous_generalizedCKSphereEvenCoeff (hφ : ContDiff ℝ ∞ φ) (ρ : ℝ) :
    Continuous (generalizedCKSphereEvenCoeff (n + 1) k N φ ρ) := by
  unfold generalizedCKSphereEvenCoeff
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  split_ifs
  · exact continuous_const
  · exact continuous_const.mul
      ((hφ.continuous_iteratedDeriv j (by exact_mod_cast le_top)).div_const _)

/-- The coefficient `B_ρ` is continuous in `t`. -/
theorem continuous_generalizedCKSphereOddCoeff (hφ : ContDiff ℝ ∞ φ) (ρ : ℝ) :
    Continuous (generalizedCKSphereOddCoeff (n + 1) k N φ ρ) := by
  unfold generalizedCKSphereOddCoeff
  refine continuous_finsetSum _ fun j _ => continuous_const.mul ?_
  split_ifs
  · exact continuous_const.mul
      ((hφ.continuous_iteratedDeriv j (by exact_mod_cast le_top)).div_const _)
  · exact continuous_const

/-- `ψ = GCK_k[φ Pₖ]˜` is of class `C¹`, in coordinates. -/
theorem contDiff_ckCoordinates_generalizedCKOrderPolyRight (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ 1 (ckCoordinates (generalizedCKOrderPolyRight (n + 1) k N P φ)) := by
  have he : ckCoordinates (generalizedCKOrderPolyRight (n + 1) k N P φ) = fun q =>
      reverseCoordEquiv (n + 1) (∑ j ∈ Finset.range (N + 1),
        (iteratedDeriv j φ q.1 / generalizedCKOrderConst (n + 1) k j) •
          𝔈 (cliffordPolynomialRealize (n + 1) (polynomialPositionPower j P) q.2)) := by
    funext q
    simp [ckCoordinates, generalizedCKOrderPolyRight, generalizedCKOrderPoly,
      euclideanCliffordCoordinateEquiv_reverse_eq]
  rw [he]
  refine (reverseCoordEquiv (n + 1)).contDiff.comp (ContDiff.sum fun j _ => ?_)
  have ha : ContDiff ℝ 1 fun q : ℝ × EuclideanPoint (n + 1) =>
      iteratedDeriv j φ q.1 / generalizedCKOrderConst (n + 1) k j := by
    rw [iteratedDeriv_eq_iterate]
    exact (((hφ.iterate_deriv j).of_le (by exact_mod_cast le_top)).comp contDiff_fst).div_const _
  have hv : ContDiff ℝ 1 fun q : ℝ × EuclideanPoint (n + 1) =>
      𝔈 (cliffordPolynomialRealize (n + 1) (polynomialPositionPower j P) q.2) :=
    ((cliffordPolynomialRealize_smooth _).of_le (by exact_mod_cast le_top)).comp contDiff_snd
  exact ha.smul hv

/-- **The flux through the sphere bundle** for `ψ = ρᵏ (A_ρ P̃ₖ + B_ρ P̃ₖ ξ)` on the spheres over
`[c, d]`, `A_ρ`, `B_ρ` continuous on `[c, d]`: `ρ^{n+k} (⟨A_ρ, f²_ρ⟩ − ⟨B_ρ, f¹_ρ⟩)`. -/
theorem integral_sphereFlux_ckTubeField_of_smul_unit (P : CliffordPolynomial (n + 1))
    {ψ : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : ContinuousOn (ckCoordinates f) {p | p.2 ≠ 0}) {c d : ℝ} (hcd : c ≤ d) {ρ : ℝ}
    (hρ : 0 < ρ) {A B : ℝ → ℝ} (hA : ContinuousOn A (Icc c d)) (hB : ContinuousOn B (Icc c d))
    (hψ : ∀ t ∈ Icc c d, ∀ u : unitSphere (n + 1), ψ (t, ρ • 𝔢 u) = ρ ^ k •
      (A t • CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) +
        B t • (CliffordAlgebra.reverse (cliffordPolynomialRealize (n + 1) P (𝔢 u)) * ι₁ (𝔢 u)))) :
    (∫ t in c..d, sphereFlux (fun x => ckTubeField ψ f (t, x)) ρ) =
      ρ ^ (n + k) • (tubeTestPairing hcd (continuous_tubeCoeff P hfc hρ).2.continuousOn
        ⟨_, hA.domRestrict⟩ -
      tubeTestPairing hcd (continuous_tubeCoeff P hfc hρ).1.continuousOn ⟨_, hB.domRestrict⟩) := by
  obtain ⟨h1, h2⟩ := continuous_tubeCoeff P hfc hρ
  have hcont : ∀ t, Continuous fun u : unitSphere (n + 1) => 𝔈 (f (t, ρ • 𝔢 u)) := fun t =>
    hfc.comp_continuous (continuous_const.prodMk
      (((𝔢).continuous.comp continuous_subtype_val).const_smul ρ))
      fun u => smul_euclideanSpaceEquiv_ne_zero hρ u
  rw [tubeTestPairing_apply, tubeTestPairing_apply,
    intervalIntegral.integral_congr (g := fun t => ρ ^ (n + k) •
      (A t • tubeCoeffTwo P f ρ t - B t • tubeCoeffOne P f ρ t))
      (fun t ht => sphereFlux_ckTubeField_of_smul_unit P
        (hψ t (by rwa [uIcc_of_le hcd] at ht)) (hcont t)),
    intervalIntegral.integral_smul]
  congr 1
  have i2 : IntervalIntegrable (fun t => A t • tubeCoeffTwo P f ρ t) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd]
    exact hA.smul h2.continuousOn
  have i1 : IntervalIntegrable (fun t => B t • tubeCoeffOne P f ρ t) volume c d := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd]
    exact hB.smul h1.continuousOn
  rw [intervalIntegral.integral_sub i2 i1]
  congr 1 <;> refine intervalIntegral.integral_congr fun t ht => ?_ <;>
    rw [uIcc_of_le hcd] at ht <;> simp [IccExtend_of_mem hcd _ ht]

/-- **The flux through the sphere bundle** [DSS92, II.5.4, proof of Theorem 5.4.2, p. 276]:
`∫_c^d ∫ ψ ω f = ρ^{n+k} (⟨A_ρ, ∫ P̃ₖ ω f(·, ρ ·)⟩ − ⟨B_ρ, ∫ P̃ₖ f(·, ρ ·)⟩)` with the pairing of
`[c, d]`, for `ρ > 0` and `f` continuous off the axis. -/
theorem integral_sphereFlux_ckTubeField_generalizedCKOrderPolyRight
    (hP : P ∈ homogeneousCliffordSubmodule (n + 1) k) (hφ : ContDiff ℝ ∞ φ)
    (hfc : ContinuousOn (ckCoordinates f) {p | p.2 ≠ 0}) {c d : ℝ} (hcd : c ≤ d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    (∫ t in c..d, sphereFlux (fun x => ckTubeField (generalizedCKOrderPolyRight (n + 1) k N P φ)
        f (t, x))
      ρ) = ρ ^ (n + k) • (tubeTestPairing hcd (continuous_tubeCoeff P hfc hρ).2.continuousOn
        ⟨_, (continuous_generalizedCKSphereEvenCoeff (n := n) (k := k) (N := N) hφ ρ).comp
          continuous_subtype_val⟩ -
      tubeTestPairing hcd (continuous_tubeCoeff P hfc hρ).1.continuousOn
        ⟨_, (continuous_generalizedCKSphereOddCoeff (n := n) (k := k) (N := N) hφ ρ).comp
          continuous_subtype_val⟩) :=
  integral_sphereFlux_ckTubeField_of_smul_unit P hfc hcd hρ
    (continuous_generalizedCKSphereEvenCoeff hφ ρ).continuousOn
    (continuous_generalizedCKSphereOddCoeff hφ ρ).continuousOn
    fun t _ u => generalizedCKOrderPolyRight_smul_unit hP (𝔢 u)
        (euclideanNormSq_euclideanSpaceEquiv u) t

/-- **Theorem 5.4.2, through the tubes** [DSS92, II.5.4, Theorem 5.4.2 and its proof, p. 276],
`q = 1`, `p = n + 1`: for `f` monogenic of class `C¹` off `L × {0}`, `L ⊂ ℝ` closed, `c ≤ d` off
`L`, the test function `ψ = GCK_k[φ Pₖ]˜` of a real polynomial `φ` (`φ⁽ᴺ⁺¹⁾ = 0`) and
`Pₖ ∈ M⁺(n + 1, k)`, and `ρⱼ → 0+`: if for every continuous `θ` on `[c, d]` the weak limits
`ρⱼ^{n+k} ⟨θ, ∫ P̃ₖ f(·, ρⱼ ·)⟩ → T¹(θ)` and `ρⱼ^{n+k} ⟨θ, ∫ P̃ₖ ω f(·, ρⱼ ·)⟩ → T²(θ)` exist,
then the flux `∫_{∂V} ψ dσ f` through the tube `(c, d) × B_{ρ₀}` — the source's
`⟨L_k(f), φ⟩` — is `T²(φ)`. -/
theorem generalizedLaurentCoefficient_eq_of_tendsto
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hφ : ContDiff ℝ ∞ φ) (hN : ∀ t, iteratedDeriv (N + 1) φ t = 0) {L : Set ℝ}
    (hL : IsClosed L) (hf : ContDiffOn ℝ 1 (ckCoordinates f) (ckAxisComplement (n + 1) L))
    (hfD : ∀ p ∈ ckAxisComplement (n + 1) L, smoothCKDirac f p = 0) {c d ρ₀ : ℝ} (hcd : c ≤ d)
    (hc : c ∉ L) (hd : d ∉ L) (hρ₀ : 0 < ρ₀) {ρ : ℕ → ℝ} (hρ : ∀ j, 0 < ρ j)
    (hρ0 : Tendsto ρ atTop (𝓝[>] 0))
    {T₁ T₂ : C(Icc c d, ℝ) → EuclideanCliffordCoordinates (n + 1)}
    (h₁ : ∀ θ : C(Icc c d, ℝ), Tendsto (fun j => ρ j ^ (n + k) •
      ∫ t in c..d, IccExtend hcd θ t • tubeCoeffOne P f (ρ j) t) atTop (𝓝 (T₁ θ)))
    (h₂ : ∀ θ : C(Icc c d, ℝ), Tendsto (fun j => ρ j ^ (n + k) •
      ∫ t in c..d, IccExtend hcd θ t • tubeCoeffTwo P f (ρ j) t) atTop (𝓝 (T₂ θ))) :
    ckTubeFlux (generalizedCKOrderPolyRight (n + 1) k N P φ) f c d ρ₀ =
      T₂ ⟨fun t => φ t, hφ.continuous.comp continuous_subtype_val⟩ := by
  have hhom := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hfc : ContinuousOn (ckCoordinates f) {p | p.2 ≠ 0} :=
    hf.continuousOn.mono fun p hp => Or.inl hp
  -- the functionals and the test functions
  set Λ₁ : ℕ → C(Icc c d, ℝ) →L[ℝ] EuclideanCliffordCoordinates (n + 1) := fun j =>
    ρ j ^ (n + k) • tubeTestPairing hcd (continuous_tubeCoeff P hfc (hρ j)).1.continuousOn
    with hΛ₁
  set Λ₂ : ℕ → C(Icc c d, ℝ) →L[ℝ] EuclideanCliffordCoordinates (n + 1) := fun j =>
    ρ j ^ (n + k) • tubeTestPairing hcd (continuous_tubeCoeff P hfc (hρ j)).2.continuousOn
    with hΛ₂
  set ψ₁ : ℕ → C(Icc c d, ℝ) := fun j =>
    ⟨_, (continuous_generalizedCKSphereEvenCoeff (n := n) (k := k) (N := N) hφ (ρ j)).comp
      continuous_subtype_val⟩
    with hψ₁def
  set ψ₂ : ℕ → C(Icc c d, ℝ) := fun j =>
    -⟨_, (continuous_generalizedCKSphereOddCoeff (n := n) (k := k) (N := N) hφ (ρ j)).comp
      continuous_subtype_val⟩
    with hψ₂def
  -- the uniform limits (5.5)–(5.6) of the coefficients
  have hcj : ∀ j, Continuous fun t => (-1 : ℝ) ^ (j / 2) *
      (iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j) := fun j => continuous_const.mul
    ((hφ.continuous_iteratedDeriv j (by exact_mod_cast le_top)).div_const _)
  have hbdE : ∀ j, ∃ M, ∀ t ∈ Icc c d, ‖(if Odd j then 0 else (-1 : ℝ) ^ (j / 2) *
      (iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j))‖ ≤ M := fun j => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcj j).continuousOn
    refine ⟨max M 0, fun t ht => ?_⟩
    split_ifs
    · simp
    · exact (hM t ht).trans (le_max_left _ _)
  have hbdO : ∀ j, ∃ M, ∀ t ∈ Icc c d, ‖(if Odd j then (-1 : ℝ) ^ (j / 2) *
      (iteratedDeriv j φ t / generalizedCKOrderConst (n + 1) k j) else 0)‖ ≤ M := fun j => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcj j).continuousOn
    refine ⟨max M 0, fun t ht => ?_⟩
    split_ifs
    · exact (hM t ht).trans (le_max_left _ _)
    · simp
  have hUE := tendstoUniformlyOn_sum_pow_smul (V := ℝ) N (S := Icc c d) _ hbdE
  have hUO := tendstoUniformlyOn_sum_pow_smul (V := ℝ) N (S := Icc c d) _ hbdO
  replace hUE := fun u hu => (hρ0.mono_right nhdsWithin_le_nhds).eventually (hUE u hu)
  replace hUO := fun u hu => (hρ0.mono_right nhdsWithin_le_nhds).eventually (hUO u hu)
  have hψ₁ : Tendsto ψ₁ atTop (𝓝 ⟨fun t => φ t, hφ.continuous.comp continuous_subtype_val⟩) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly]
    have h : TendstoUniformlyOn (fun j t => ∑ i ∈ Finset.range (N + 1), ρ j ^ i •
        (if Odd i then 0 else (-1 : ℝ) ^ (i / 2) *
          (iteratedDeriv i φ t / generalizedCKOrderConst (n + 1) k i)))
        (fun t => if Odd 0 then 0 else (-1 : ℝ) ^ (0 / 2) *
          (iteratedDeriv 0 φ t / generalizedCKOrderConst (n + 1) k 0)) atTop (Icc c d) := hUE
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe] at h
    have e1 : (fun j (t : Icc c d) => ψ₁ j t) = fun j => (fun t => ∑ i ∈ Finset.range (N + 1),
        ρ j ^ i • (if Odd i then 0 else (-1 : ℝ) ^ (i / 2) *
          (iteratedDeriv i φ t / generalizedCKOrderConst (n + 1) k i))) ∘ Subtype.val := by
      funext j t
      simp [hψ₁def, generalizedCKSphereEvenCoeff, smul_eq_mul]
    have e2 : (⇑(⟨fun t => φ t, hφ.continuous.comp continuous_subtype_val⟩ : C(Icc c d, ℝ))) =
        (fun t => if Odd 0 then 0 else (-1 : ℝ) ^ (0 / 2) *
          (iteratedDeriv 0 φ t / generalizedCKOrderConst (n + 1) k 0)) ∘ Subtype.val := by
      funext t
      simp [generalizedCKOrderConst]
    rw [e1, e2]
    exact h
  have hψ₂ : Tendsto ψ₂ atTop (𝓝 0) := by
    have h0 : Tendsto (fun j => (⟨_, (continuous_generalizedCKSphereOddCoeff (n := n) (k := k)
        (N := N) hφ
        (ρ j)).comp continuous_subtype_val⟩ : C(Icc c d, ℝ))) atTop (𝓝 0) := by
      rw [ContinuousMap.tendsto_iff_tendstoUniformly]
      have h : TendstoUniformlyOn (fun j t => ∑ i ∈ Finset.range (N + 1), ρ j ^ i •
          (if Odd i then (-1 : ℝ) ^ (i / 2) *
            (iteratedDeriv i φ t / generalizedCKOrderConst (n + 1) k i) else 0))
          (fun t => if Odd 0 then (-1 : ℝ) ^ (0 / 2) *
            (iteratedDeriv 0 φ t / generalizedCKOrderConst (n + 1) k 0) else 0) atTop
                (Icc c d) := hUO
      rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe] at h
      have e1 : (fun j (t : Icc c d) => (⟨_, (continuous_generalizedCKSphereOddCoeff (n := n)
          (k := k)
          (N := N) hφ (ρ j)).comp continuous_subtype_val⟩ : C(Icc c d, ℝ)) t) =
          fun j => (fun t => ∑ i ∈ Finset.range (N + 1), ρ j ^ i •
            (if Odd i then (-1 : ℝ) ^ (i / 2) *
              (iteratedDeriv i φ t / generalizedCKOrderConst (n + 1) k i) else 0)) ∘
                  Subtype.val := by
        funext j t
        simp [generalizedCKSphereOddCoeff, smul_eq_mul]
      have e2 : (⇑(0 : C(Icc c d, ℝ))) = (fun t => if Odd 0 then (-1 : ℝ) ^ (0 / 2) *
          (iteratedDeriv 0 φ t / generalizedCKOrderConst (n + 1) k 0) else 0) ∘ Subtype.val := by
        funext t
        simp
      rw [e1, e2]
      exact h
    simpa [hψ₂def] using h0.neg
  have h₁' : ∀ θ, Tendsto (fun j => Λ₁ j θ) atTop (𝓝 (T₁ θ)) := fun θ => by
    simpa [hΛ₁, tubeTestPairing_apply] using h₁ θ
  have h₂' : ∀ θ, Tendsto (fun j => Λ₂ j θ) atTop (𝓝 (T₂ θ)) := fun θ => by
    simpa [hΛ₂, tubeTestPairing_apply] using h₂ θ
  have hT := tendsto_add_generalizedLaurent h₁' h₂' hψ₁ hψ₂
  -- the flux through the sphere bundle
  have hlat := (tendsto_ckTubeLateral hL isOpen_univ
    ((contDiff_ckCoordinates_generalizedCKOrderPolyRight (k := k) (N := N) (P := P) hφ).contDiffOn)
    (fun p _ => smoothCKRightDirac_generalizedCKOrderPolyRight (Nat.succ_pos n) hP hφ hN p) hf
        hfD hcd hc
    hd hρ₀ (subset_univ _)).comp hρ0
  refine tendsto_nhds_unique (hlat.congr fun j => ?_) hT
  rw [Function.comp_apply,
    integral_sphereFlux_ckTubeField_generalizedCKOrderPolyRight hhom hφ hfc hcd (hρ j)]
  simp only [hΛ₁, hΛ₂, hψ₁def, hψ₂def, map_neg, sub_eq_add_neg]
  rw [smul_add, smul_neg]
  rfl

end Main

end CliffordAnalysis
