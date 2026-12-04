/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.MonogenicKernel

/-!
# Pointwise bounds for spherical harmonics and monogenics

A spherical harmonic `Y` of degree `k` is bounded by its `L²(σ)` norm:
`|Y(ω)| ≤ √(dim H_k / σ(S^{n−1})) ‖Y‖`, the constant being `‖Z_ω‖`, the norm of the zonal
harmonic that represents evaluation at `ω` (`inner_zonalHarmonic`, `zonalKernel_self`); the bound
is attained at `Y = Z_ω`. Coordinatewise the same bound holds for Clifford-valued spherical
harmonics, among them the spherical monogenics, with the norm of `L²(σ; Cl_{0,n})`.

## Main results

* `abs_scalarSphereRestrict_le` — `|p(ω)| ≤ √(dim H_k / σ) ‖p|_S‖` for `p ∈ H_k`.
* `abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le` — each coordinate of a Clifford-valued
  `H ∈ H_k` at `ω`, bounded by `√(dim H_k / σ) ‖H|_S‖` in `L²(σ; Cl_{0,n})`; so for `M_k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- The constant `√(dim H_k / σ(S^{n−1}))`. -/
def sphericalHarmonicSupConst (n k : ℕ) : ℝ :=
  Real.sqrt (Module.finrank ℝ (sphericalHarmonicLp n k) / (sphereMeasure n).real Set.univ)

/-- **A spherical harmonic is bounded by its `L²` norm**: `|p(ω)| ≤ √(dim H_k / σ) ‖p|_S‖` for
`p ∈ H_k`, since `p(ω) = ⟪Z_ω, p|_S⟫` and `‖Z_ω‖² = Z_k(ω, ω) = dim H_k / σ`. -/
theorem abs_scalarSphereRestrict_le {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) (ω : unitSphere n) :
    |scalarSphereRestrict n p ω| ≤ sphericalHarmonicSupConst n k * ‖sphereRestrictLp n p‖ := by
  set f : sphericalHarmonicLp n k := ⟨sphereRestrictLp n p, p, hp, rfl⟩
  have h1 : scalarSphereRestrict n p ω = inner ℝ (zonalHarmonic n k ω) f := by
    rw [inner_zonalHarmonic, sphericalHarmonicEval_sphereRestrictLp hp]
  have h2 : ‖zonalHarmonic n k ω‖ = sphericalHarmonicSupConst n k := by
    rw [sphericalHarmonicSupConst, ← zonalKernel_self k ω, zonalKernel_self_eq_norm_sq,
      Real.sqrt_sq (norm_nonneg _)]
  rw [h1, ← h2]
  exact abs_real_inner_le_norm _ _

/-- `‖p|_S‖² = ∫ p² dσ` in `L²(σ)`. -/
theorem norm_sphereRestrictLp_sq (p : MvPolynomial (Fin n) ℝ) :
    ‖sphereRestrictLp n p‖ ^ 2 = ∫ ω, scalarSphereRestrict n p ω ^ 2 ∂sphereMeasure n := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sphereRestrictLp_ae_eq p] with ω h
  rw [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- `‖P|_S‖² = ∫ ∑_S P_S² dσ` in `L²(σ; Cl_{0,n})`. -/
theorem norm_sphereRestrictL2_sq (P : CliffordPolynomial n) :
    ‖sphereRestrictL2 n P‖ ^ 2 = ∫ ω, ∑ s, (euclideanCliffordCoordinateEquiv n
      (sphereRestrict n P ω) s) ^ 2 ∂sphereMeasure n := by
  rw [← real_inner_self_eq_norm_sq, inner_sphereRestrictL2, sphereScalarInner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  rw [cliffordScalarCoord_cliffordConj_mul_self]
  rfl

/-- **Each coordinate of a Clifford-valued spherical harmonic is bounded by its `L²` norm**: for
`H ∈ H_k` Clifford-valued, `|H(ω)_S| ≤ √(dim H_k / σ) ‖H|_S‖` in `L²(σ; Cl_{0,n})`. -/
theorem abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le {k : ℕ} {H : CliffordPolynomial n}
    (hH : H ∈ homogeneousHarmonicSubmodule n k) (ω : unitSphere n) (s : Finset (Fin n)) :
    |euclideanCliffordCoordinateEquiv n (sphereRestrict n H ω) s| ≤
      sphericalHarmonicSupConst n k * ‖sphereRestrictL2 n H‖ := by
  obtain ⟨hHh, hHΔ⟩ := (mem_homogeneousHarmonicSubmodule H).1 hH
  have hmem : cliffordPolynomialCoordinate n H s ∈ scalarHarmonicSubmodule n k :=
    (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate hHh s,
      PolynomialHarmonic.scalarHarmonic_cliffordPolynomialCoordinate hHΔ s⟩
  rw [euclideanCliffordCoordinateEquiv_sphereRestrict]
  refine (abs_scalarSphereRestrict_le hmem ω).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  have hcont : ∀ t, Continuous fun ω : unitSphere n =>
      euclideanCliffordCoordinateEquiv n (sphereRestrict n H ω) t := fun t =>
    (continuous_apply t).comp (continuous_sphereCoordinates_sphereRestrict H)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sphereRestrictLp_sq, norm_sphereRestrictL2_sq]
  refine integral_mono (integrable_sphereMeasure_of_continuous
      ((continuous_scalarSphereRestrict _).pow 2))
    (integrable_sphereMeasure_of_continuous (continuous_finsetSum _ fun t _ => (hcont t).pow 2))
    fun ω => ?_
  simp only [← euclideanCliffordCoordinateEquiv_sphereRestrict]
  exact Finset.single_le_sum (f := fun t => (euclideanCliffordCoordinateEquiv n
    (sphereRestrict n H ω) t) ^ 2) (fun t _ => sq_nonneg _) (Finset.mem_univ s)

end CliffordAnalysis
