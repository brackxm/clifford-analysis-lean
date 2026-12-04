/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentAnnulus

/-!
# The inner product of `L²` on the sphere as a flux

[BDS82, 29.2, p. 224] puts on `L_{2(r)}(S^m; A)` the inner product
`(f, g)_{S^m} = ω_{m+1}⁻¹ ∫_{S^m} f̄(ω) g(ω) dS_ω`, and [BDS82, 29.4, p. 227] remarks that, as
`f̃(ω) = f̄(ω) ω̄`, `(f, g)_{S^m} = ω_{m+1}⁻¹ ∫_{S^m} f̃(ω) dσ_ω g(ω)` for all `f`, `g` in
`L_{2(r)}(S^m; A)`, so that this inner product generalizes the one of `α_{(r)}(S^m; A)`
[BDS82, 28.11.1, (28.5), p. 223]. The reason is `dσ_ω = ω dS_ω` on `S^m` [BDS82, 28.11.1, p. 223]
and `ω̄ ω = |ω|² = 1`.

Here `ℝ^{m+1}` with values in `A` is `ℝ^{n+1}` with values in `Cl_{0,n+1}`, the oriented flux
`∫_{|y| = R} g dσ f` is `ballFluxMul` (`Harmonic/CauchyBall.lean`), defined through the outward unit
normal, and the pairing `(f, g)` of `L²(S^n; Cl_{0,n+1})` is `cliffordSphereInnerL2`
(`Spherical/HilbertSumActions.lean`).

## Main results

* `ballFluxMul_zero_eq_smul_sphereIntegral` — **`dσ_ω = ω dS_ω`** [BDS82, 28.11.1, p. 223]:
  `∫_{|y| = R} g dσ f = Rⁿ ∫_{S^n} g(Rω) ω f(Rω) dS_ω`.
* `cliffordSphereInnerL2_eq_sphereInner` — the pairing of two classes of `L²(S^{n−1}; Cl_{0,n})`
  is `∫ f̄ g dS` of their representatives [BDS82, 29.2, p. 224]; for continuous functions this is
  `cliffordSphereInnerL2_sphereContinuousL2`.
* `ballFluxMul_conj_eq_smul_sphereInner` — `∫_{|y| = R} f̃ dσ g = R^{n+1} ∫_{S^n} f̄(Rω) g(Rω) dS_ω`
  with `f̃(y) = f̄(y) ȳ`, for any `f`, `g`.
* `ballFluxMul_zero_one_conj_eq_cliffordSphereInnerL2` — **29.4** [BDS82, 29.4, p. 227]: for
  `f`, `g` representing classes `F`, `G` of `L²(S^n; Cl_{0,n+1})`,
  `(F, G) = ∫_{S^n} f̃(ω) dσ_ω g(ω)`, `f̃(ω) = f̄(ω) ω̄`; on spheres of radius `R`, the factor
  `R^{n+1}` (`ballFluxMul_conj_eq_smul_cliffordSphereInnerL2`), and for continuous data
  (`ballFluxMul_conj_eq_smul_cliffordSphereInnerL2_sphereDataL2`).
* `ballFluxMul_conj_empty_eq_smul_inner`, `ballFluxMul_conj_self_empty_eq_smul_norm_sq` — the scalar
  part: `[∫_{|y| = R} f̃ dσ g]₀ = R^{n+1} ⟪F, G⟫` and `[∫_{|y| = R} f̃ dσ f]₀ = R^{n+1} ‖F‖²`
  [BDS82, 29.2, p. 224].

## Deviations

The source's normalization `1/ω_{m+1}` is dropped on both sides, as in
`AnalyticFunctional/TracePairing.lean`. The flux needs functions defined on the sphere pointwise, so
an `L²` class enters through any function `f` on `ℝ^{n+1}` whose restriction to the sphere
represents it; the identity does not depend on the choice. The source's identity is on the unit
sphere; the spheres `|y| = R` about the origin are added, with the same `f̃(y) = f̄(y) ȳ`, which
brings the factor `R^{n+1}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The pairing of `L²(S^{n−1}; Cl_{0,n})` through representatives -/

/-- **The pairing of `L²` through representatives** [BDS82, 29.2, p. 224]: for classes `F`, `G` of
`L²(S^{n−1}; Cl_{0,n})`, `(F, G) = ∫_{S^{n−1}} F̄ G dσ`, the integral of the representatives. -/
theorem cliffordSphereInnerL2_eq_sphereInner {n : ℕ} (F G : CliffordSphereL2 n) :
    cliffordSphereInnerL2 F G = sphereInner (sphereL2Clifford F) (sphereL2Clifford G) := by
  have hpt : ∀ T : Finset (Fin n), (fun u => sphereCoordinates
      (fun u => cliffordConj (sphereL2Clifford F u) * sphereL2Clifford G u) u T) =ᵐ[sphereMeasure n]
        fun u => inner ℝ (sphereMulRightL2 (monomialUnitary T) F u) (G u) := fun T => by
    rw [sphereMulRightL2, sphereTransformL2Equiv_apply]
    filter_upwards [sphereTransformL2_ae_eq (cliffordMulRightIsometry (monomialUnitary T)) 1 F]
      with u hu
    rw [hu, orthogonalSphereHomeomorph_one]
    have hF : F u = cliffordEuclideanCoord n (sphereL2Clifford F u) :=
      ((cliffordEuclideanCoord n).apply_symm_apply (F u)).symm
    have hG : G u = cliffordEuclideanCoord n (sphereL2Clifford G u) :=
      ((cliffordEuclideanCoord n).apply_symm_apply (G u)).symm
    rw [hF, hG, cliffordMulRightIsometry_cliffordEuclideanCoord, inner_cliffordEuclideanCoord,
      sphereCoordinates_apply, euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord,
      cliffordConj_mul, coe_monomialUnitary, mul_assoc]
  have hint : ∀ T : Finset (Fin n), Integrable (fun u => sphereCoordinates
      (fun u => cliffordConj (sphereL2Clifford F u) * sphereL2Clifford G u) u T)
        (sphereMeasure n) := fun T =>
    (L2.integrable_inner _ G).congr (hpt T).symm
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext T
  rw [euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2, sphereInner,
    euclideanCliffordCoordinateEquiv_sphereIntegral, eval_integral hint, L2.inner_def]
  exact integral_congr_ae (hpt T).symm

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## The oriented surface element on spheres -/

/-- **`dσ_ω = ω dS_ω`** [BDS82, 28.11.1, p. 223]: the flux through the sphere `|y| = R` is
`∫_{|y| = R} g dσ f = Rⁿ ∫_{S^n} g(Rω) ω f(Rω) dS_ω`. -/
theorem ballFluxMul_zero_eq_smul_sphereIntegral (R : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul 0 R g f = R ^ n • 𝔈 (sphereIntegral fun u : unitSphere (n + 1) =>
      g (R • 𝔢 u) * ι (𝔢 u) * f (R • 𝔢 u)) := by
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, ← integral_smul, ballFluxMul]
  simp only [zero_add, cliffordCoordinates_apply, sphereCoordinates_apply]

/-- `(Rω)‾ ω = R` for `ω` on the unit sphere. -/
theorem cliffordConj_ι_smul_mul_ι (R : ℝ) (u : unitSphere (n + 1)) :
    cliffordConj (ι (R • 𝔢 u)) * ι (𝔢 u) = R • (1 : EuclideanCliffordAlgebra (n + 1)) := by
  have hu : euclideanNorm (𝔢 u) = 1 := by
    rw [euclideanNorm_euclideanSpaceEquiv]
    exact mem_unitSphere_iff.1 u.2
  have hsq : ι (𝔢 u) * ι (𝔢 u) =
      -(euclideanNorm (𝔢 u) ^ 2) • (1 : EuclideanCliffordAlgebra (n + 1)) := by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, sq_euclideanNorm,
      euclideanNormSq, Algebra.algebraMap_eq_smul_one]
  rw [map_smul, map_smul, cliffordConj_ι, smul_mul_assoc, neg_mul, hsq, hu]
  simp

/-- **The flux of `f̃ = f̄ ȳ` against `g`** [BDS82, 29.4, p. 227]:
`∫_{|y| = R} f̃ dσ g = R^{n+1} ∫_{S^n} f̄(Rω) g(Rω) dS_ω`, `f̃(y) = f̄(y) ȳ`, for any `f`, `g`. -/
theorem ballFluxMul_conj_eq_smul_sphereInner (R : ℝ)
    (f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul 0 R (fun y => cliffordConj (f y) * cliffordConj (ι y)) g =
      R ^ (n + 1) • 𝔈 (sphereInner (fun u : unitSphere (n + 1) => f (R • 𝔢 u))
        fun u => g (R • 𝔢 u)) := by
  have h : (fun u : unitSphere (n + 1) => cliffordConj (f (R • 𝔢 u)) *
      cliffordConj (ι (R • 𝔢 u)) * ι (𝔢 u) * g (R • 𝔢 u)) =
        fun u : unitSphere (n + 1) => R • (cliffordConj (f (R • 𝔢 u)) * g (R • 𝔢 u)) := by
    funext u
    rw [mul_assoc (cliffordConj _), cliffordConj_ι_smul_mul_ι, mul_smul_comm, mul_one,
      smul_mul_assoc]
  rw [ballFluxMul_zero_eq_smul_sphereIntegral, h, sphereIntegral_smul, map_smul, smul_smul,
    ← pow_succ]
  rfl

/-! ## The inner product of `L²(S^n; Cl_{0,n+1})` as a flux -/

/-- **The pairing of `L²` as a flux** [BDS82, 29.4, p. 227], on the sphere `|y| = R`: for `f`, `g`
whose restrictions `ω ↦ f(Rω)`, `ω ↦ g(Rω)` represent the classes `F`, `G`,
`∫_{|y| = R} f̃ dσ g = R^{n+1} (F, G)`, `f̃(y) = f̄(y) ȳ`. -/
theorem ballFluxMul_conj_eq_smul_cliffordSphereInnerL2 {R : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {F G : CliffordSphereL2 (n + 1)}
    (hF : sphereL2Clifford F =ᵐ[sphereMeasure (n + 1)] fun u => f (R • 𝔢 u))
    (hG : sphereL2Clifford G =ᵐ[sphereMeasure (n + 1)] fun u => g (R • 𝔢 u)) :
    ballFluxMul 0 R (fun y => cliffordConj (f y) * cliffordConj (ι y)) g =
      R ^ (n + 1) • 𝔈 (cliffordSphereInnerL2 F G) := by
  have h : sphereInner (sphereL2Clifford F) (sphereL2Clifford G) =
      sphereInner (fun u : unitSphere (n + 1) => f (R • 𝔢 u)) fun u => g (R • 𝔢 u) := by
    rw [sphereInner, sphereInner, sphereIntegral, sphereIntegral]
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [hF, hG] with u h1 h2
    simp only [sphereCoordinates_apply, h1, h2]
  rw [ballFluxMul_conj_eq_smul_sphereInner, cliffordSphereInnerL2_eq_sphereInner, h]

/-- **29.4** [BDS82, 29.4, p. 227]: for `f`, `g` whose restrictions to `S^n` represent the classes
`F`, `G` of `L²(S^n; Cl_{0,n+1})`, `(F, G) = ∫_{S^n} f̃(ω) dσ_ω g(ω)`, `f̃(ω) = f̄(ω) ω̄`. -/
theorem ballFluxMul_zero_one_conj_eq_cliffordSphereInnerL2
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {F G : CliffordSphereL2 (n + 1)}
    (hF : sphereL2Clifford F =ᵐ[sphereMeasure (n + 1)] fun u => f (𝔢 u))
    (hG : sphereL2Clifford G =ᵐ[sphereMeasure (n + 1)] fun u => g (𝔢 u)) :
    ballFluxMul 0 1 (fun y => cliffordConj (f y) * cliffordConj (ι y)) g =
      𝔈 (cliffordSphereInnerL2 F G) := by
  rw [ballFluxMul_conj_eq_smul_cliffordSphereInnerL2 (R := 1) (by simpa only [one_smul] using hF)
    (by simpa only [one_smul] using hG), one_pow, one_smul]

/-- **The pairing of continuous data as a flux** [BDS82, 29.4, p. 227]:
`∫_{|y| = R} f̃ dσ g = R^{n+1} (f(R ·), g(R ·))` in `L²(S^n; Cl_{0,n+1})`, for `f`, `g` continuous
on the sphere `|y| = R`. -/
theorem ballFluxMul_conj_eq_smul_cliffordSphereInnerL2_sphereDataL2 {R : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 u))
    (hg : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (R • 𝔢 u)) :
    ballFluxMul 0 R (fun y => cliffordConj (f y) * cliffordConj (ι y)) g =
      R ^ (n + 1) • 𝔈 (cliffordSphereInnerL2 (sphereDataL2 hf) (sphereDataL2 hg)) :=
  ballFluxMul_conj_eq_smul_cliffordSphereInnerL2 (sphereL2Clifford_sphereDataL2_ae_eq hf)
    (sphereL2Clifford_sphereDataL2_ae_eq hg)

/-- **The scalar part of the flux is the real inner product** [BDS82, 29.2, 29.4, pp. 224, 227]:
`[∫_{|y| = R} f̃ dσ g]₀ = R^{n+1} ⟪F, G⟫`. -/
theorem ballFluxMul_conj_empty_eq_smul_inner {R : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {F G : CliffordSphereL2 (n + 1)}
    (hF : sphereL2Clifford F =ᵐ[sphereMeasure (n + 1)] fun u => f (R • 𝔢 u))
    (hG : sphereL2Clifford G =ᵐ[sphereMeasure (n + 1)] fun u => g (R • 𝔢 u)) :
    ballFluxMul 0 R (fun y => cliffordConj (f y) * cliffordConj (ι y)) g ∅ =
      R ^ (n + 1) * inner ℝ F G := by
  rw [ballFluxMul_conj_eq_smul_cliffordSphereInnerL2 hF hG, Pi.smul_apply, smul_eq_mul,
    ← cliffordScalarCoord_cliffordSphereInnerL2]
  rfl

/-- **The norm as a flux** [BDS82, 29.2, 29.4, pp. 224–225, 227]:
`[∫_{|y| = R} f̃ dσ f]₀ = R^{n+1} ‖F‖²`. -/
theorem ballFluxMul_conj_self_empty_eq_smul_norm_sq {R : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {F : CliffordSphereL2 (n + 1)}
    (hF : sphereL2Clifford F =ᵐ[sphereMeasure (n + 1)] fun u => f (R • 𝔢 u)) :
    ballFluxMul 0 R (fun y => cliffordConj (f y) * cliffordConj (ι y)) f ∅ =
      R ^ (n + 1) * ‖F‖ ^ 2 := by
  rw [ballFluxMul_conj_empty_eq_smul_inner hF hF, real_inner_self_eq_norm_sq]

end CliffordAnalysis
