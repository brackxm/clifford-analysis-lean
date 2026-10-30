/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.HilbertSumActions

/-!
# Multiplication by `ω` on `L²(S^{n−1}; Cl_{0,n})` and `Q(k) = −Ω P(k) Ω`

`Spherical/HilbertSum.lean` builds `L²(S^{n−1}; Cl_{0,n})` as `CliffordSphereL2 n` with the
projections `P(k)`, `Q(k)` onto the spherical monogenics `M_k` and their position images `ω M_k`.
[DSS92, II.1.3, p. 166] defines `Ω f = ω f` on `L²(S^m; V)` and notes `Q(k) = −Ω P(k) Ω`.  This
file builds `Ω` and proves that relation, on `S^m ⊂ ℝ^{m+1}` (`m + 1 = n` here).

## Main results

* `spherePositionL2` — **multiplication by `ω` on `L²(σ; Cl_{0,n})`**, `Ω f(ω) = ω f(ω)`
  (`spherePositionL2_ae_eq`), a linear isometry equivalence: on the sphere `ω̄ ω = 1`, so left
  multiplication by `ω` is an isometry of the coordinates of `Cl_{0,n}` (`spherePointUnitary`,
  `cliffordMulLeftIsometry`).  `Ω² = −1` (`spherePositionL2_spherePositionL2`), `Ω⁻¹ = −Ω`
  (`spherePositionL2_symm_apply`), and `Ω` is skew-adjoint (`inner_spherePositionL2_left`).  It
  extends the polynomial position operator: `Ω (P|_S) = (x P)|_S`
  (`spherePositionL2_sphereRestrictL2`).
* `map_spherePositionL2_sphericalMonogenicL2`, `map_spherePositionL2_sphericalMonogenicPositionL2`
  — `Ω` maps `M_k` onto `ω M_k` and `ω M_k` onto `M_k`.
* `sphericalMonogenicPositionProjection_eq_neg`, `sphericalMonogenicPositionProjection_eq_conj`
  — **`Q(k) = −Ω P(k) Ω = Ω P(k) Ω⁻¹`** ([DSS92, II.1.3, p. 166]), with the converse
  `P(k) = −Ω Q(k) Ω` (`sphericalMonogenicProjection_eq_neg`) and the operator form
  `sphericalMonogenicPositionProjection_eq_neg_comp`; so `Ω` commutes with
  `Π(k) = P(k) + Q(k)` (`sphericalMonogenicPairProjection_spherePositionL2`).

## Hypotheses

None: for `n = 0` the sphere is empty and every statement is about the point
`CliffordSphereL2 0`.

## Construction

`Ω f` is the class of `ω ↦ ω f(ω)`, read in the Euclidean coordinates of `Cl_{0,n}`.  The
operator `v ↦ ω v` on the coordinates depends linearly, hence continuously, on the point `ω`
(`spherePointMulCLM`), which gives the measurability; its pointwise isometry gives square
integrability and `‖Ω f‖ = ‖f‖`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The unit vector `ω` as a unitary Clifford number -/

/-- The coordinates of a point of the sphere have squares summing to one. -/
theorem sum_sq_euclideanSpaceEquiv (u : unitSphere n) :
    ∑ k, euclideanSpaceEquiv n u.1 k ^ 2 = 1 :=
  sum_sq_of_mem_unitSphere u.2

/-- **A point `ω` of the sphere is a unitary Clifford number**: `ω̄ ω = ω ω̄ = −ω² = 1`. -/
def spherePointUnitary (u : unitSphere n) : unitary (EuclideanCliffordAlgebra n) :=
  ⟨CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n u.1), Unitary.mem_iff.2
    ⟨by rw [CliffordAlgebra.star_ι, neg_mul, ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv u),
        neg_neg],
      by rw [CliffordAlgebra.star_ι, mul_neg, ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv u),
        neg_neg]⟩⟩

/-- The Clifford number of `spherePointUnitary u` is `ω`; true by `rfl`. -/
@[simp]
theorem coe_spherePointUnitary (u : unitSphere n) :
    (spherePointUnitary u : EuclideanCliffordAlgebra n) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n u.1) :=
  rfl

/-- Left multiplication by `v`, read in the Euclidean coordinates of `Cl_{0,n}`: linear in `v`,
with values in the (continuous) operators on the coordinates. -/
def spherePointMulCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      (EuclideanSpace ℝ (Finset (Fin n)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin n))) where
  toFun v := LinearMap.toContinuousLinearMap ((cliffordEuclideanCoord n).toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n v)) ∘ₗ
      (cliffordEuclideanCoord n).symm.toLinearMap)
  map_add' v w := ContinuousLinearMap.ext fun a => by simp [add_mul]
  map_smul' c v := ContinuousLinearMap.ext fun a => by simp

/-- On the sphere, `spherePointMulCLM` is left multiplication by the unitary `ω`. -/
theorem spherePointMulCLM_apply (u : unitSphere n) (v : EuclideanSpace ℝ (Finset (Fin n))) :
    spherePointMulCLM n u.1 v = cliffordMulLeftIsometry (spherePointUnitary u) v := by
  obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord n).surjective v
  rw [cliffordMulLeftIsometry_cliffordEuclideanCoord]
  simp [spherePointMulCLM]

/-- `ω (ω a) = −a`, in coordinates. -/
theorem cliffordMulLeftIsometry_spherePointUnitary_self (u : unitSphere n)
    (v : EuclideanSpace ℝ (Finset (Fin n))) :
    cliffordMulLeftIsometry (spherePointUnitary u)
      (cliffordMulLeftIsometry (spherePointUnitary u) v) = -v := by
  obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord n).surjective v
  rw [cliffordMulLeftIsometry_cliffordEuclideanCoord,
    cliffordMulLeftIsometry_cliffordEuclideanCoord, ← mul_assoc, coe_spherePointUnitary,
    ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv u), neg_one_mul, map_neg]

/-! ## `Ω` on `L²(σ; Cl_{0,n})` -/

/-- `ω ↦ ω f(ω)` is almost everywhere strongly measurable. -/
theorem aestronglyMeasurable_spherePointMul (f : CliffordSphereL2 n) :
    AEStronglyMeasurable (fun u => cliffordMulLeftIsometry (spherePointUnitary u) (f u))
      (sphereMeasure n) := by
  have hc : Continuous fun u : unitSphere n => spherePointMulCLM n u.1 :=
    (LinearMap.continuous_of_finiteDimensional (spherePointMulCLM n)).comp continuous_subtype_val
  have h := (ContinuousLinearMap.id ℝ _).aestronglyMeasurable_comp₂ hc.aestronglyMeasurable
    (Lp.aestronglyMeasurable f)
  simpa only [ContinuousLinearMap.id_apply, spherePointMulCLM_apply] using h

/-- `ω ↦ ω f(ω)` is square integrable, pointwise of the norm of `f`. -/
theorem memLp_spherePointMul (f : CliffordSphereL2 n) :
    MemLp (fun u => cliffordMulLeftIsometry (spherePointUnitary u) (f u)) 2 (sphereMeasure n) :=
  (Lp.memLp f).of_le (aestronglyMeasurable_spherePointMul f)
    (Filter.Eventually.of_forall fun _ => (LinearIsometryEquiv.norm_map _ _).le)

/-- `Ω` as a linear isometry: the class of `ω ↦ ω f(ω)`. -/
def spherePositionL2Isometry (n : ℕ) : CliffordSphereL2 n →ₗᵢ[ℝ] CliffordSphereL2 n where
  toFun f := (memLp_spherePointMul f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_spherePointMul (f + g)).coeFn_toLp, (memLp_spherePointMul f).coeFn_toLp,
      (memLp_spherePointMul g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_spherePointMul f).toLp _) ((memLp_spherePointMul g).toLp _)]
      with u h₁ h₂ h₃ h₄ h₅
    rw [h₅, Pi.add_apply, h₁, h₂, h₃, h₄, Pi.add_apply, map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_spherePointMul (c • f)).coeFn_toLp, (memLp_spherePointMul f).coeFn_toLp,
      Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_spherePointMul f).toLp _)] with u h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₄, Pi.smul_apply, h₁, h₂, h₃, Pi.smul_apply, map_smul]
  norm_map' f := by
    change ‖(memLp_spherePointMul f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (aestronglyMeasurable_spherePointMul f) (Lp.aestronglyMeasurable f)
      (Filter.Eventually.of_forall fun _ => LinearIsometryEquiv.norm_map _ _)

/-- The class `Ω f` is represented by `ω ↦ ω f(ω)`. -/
theorem spherePositionL2Isometry_ae_eq (f : CliffordSphereL2 n) :
    spherePositionL2Isometry n f =ᵐ[sphereMeasure n]
      fun u => cliffordMulLeftIsometry (spherePointUnitary u) (f u) :=
  (memLp_spherePointMul f).coeFn_toLp

/-- `Ω (Ω f) = −f`. -/
theorem spherePositionL2Isometry_spherePositionL2Isometry (f : CliffordSphereL2 n) :
    spherePositionL2Isometry n (spherePositionL2Isometry n f) = -f := by
  apply Lp.ext
  filter_upwards [spherePositionL2Isometry_ae_eq (spherePositionL2Isometry n f),
    spherePositionL2Isometry_ae_eq f, Lp.coeFn_neg f] with u h₁ h₂ h₃
  rw [h₁, h₂, h₃, Pi.neg_apply, cliffordMulLeftIsometry_spherePointUnitary_self]

/-- **Multiplication by `ω` on `L²(S^{n−1}; Cl_{0,n})`**, `Ω f(ω) = ω f(ω)` ([DSS92, II.1.3,
p. 166]), as a linear isometry equivalence: a unitary operator, onto since `Ω (−Ω f) = f`. -/
def spherePositionL2 (n : ℕ) : CliffordSphereL2 n ≃ₗᵢ[ℝ] CliffordSphereL2 n :=
  LinearIsometryEquiv.ofSurjective (spherePositionL2Isometry n) fun f =>
    ⟨-spherePositionL2Isometry n f, by
      rw [map_neg, spherePositionL2Isometry_spherePositionL2Isometry, neg_neg]⟩

/-- The class `Ω f` is represented by `ω ↦ ω f(ω)`, in the coordinates of `Cl_{0,n}`. -/
theorem spherePositionL2_ae_eq (f : CliffordSphereL2 n) :
    spherePositionL2 n f =ᵐ[sphereMeasure n]
      fun u => cliffordMulLeftIsometry (spherePointUnitary u) (f u) :=
  spherePositionL2Isometry_ae_eq f

/-- **`Ω² = −1`**: `ω² = −1` on the sphere. -/
theorem spherePositionL2_spherePositionL2 (f : CliffordSphereL2 n) :
    spherePositionL2 n (spherePositionL2 n f) = -f :=
  spherePositionL2Isometry_spherePositionL2Isometry f

/-- **`Ω⁻¹ = −Ω`.** -/
theorem spherePositionL2_symm_apply (f : CliffordSphereL2 n) :
    (spherePositionL2 n).symm f = -spherePositionL2 n f := by
  rw [LinearIsometryEquiv.symm_apply_eq, map_neg, spherePositionL2_spherePositionL2, neg_neg]

/-- **`Ω` is skew-adjoint**: `⟪Ω f, g⟫ = −⟪f, Ω g⟫`. -/
theorem inner_spherePositionL2_left (f g : CliffordSphereL2 n) :
    inner ℝ (spherePositionL2 n f) g = -inner ℝ f (spherePositionL2 n g) := by
  rw [← (spherePositionL2 n).inner_map_map, spherePositionL2_spherePositionL2, inner_neg_left]

/-- **`Ω` extends the position operator**: `Ω (P|_S) = (x P)|_S`. -/
theorem spherePositionL2_sphereRestrictL2 (P : CliffordPolynomial n) :
    spherePositionL2 n (sphereRestrictL2 n P) = sphereRestrictL2 n (polynomialPosition P) := by
  apply Lp.ext
  filter_upwards [spherePositionL2_ae_eq (sphereRestrictL2 n P), sphereRestrictL2_ae_eq P,
    sphereRestrictL2_ae_eq (polynomialPosition P)] with u h₁ h₂ h₃
  rw [h₁, h₂, h₃, ← cliffordEuclideanCoord_apply, ← cliffordEuclideanCoord_apply,
    cliffordMulLeftIsometry_cliffordEuclideanCoord, sphereRestrict_polynomialPosition]
  rfl

/-! ## `Ω` exchanges `M_k` and `ω M_k` -/

/-- **`Ω M_k = ω M_k`** in `L²(σ; Cl_{0,n})`. -/
theorem map_spherePositionL2_sphericalMonogenicL2 (k : ℕ) :
    (sphericalMonogenicL2 n k).map
        ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n) =
      sphericalMonogenicPositionL2 n k := by
  have h : ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n) ∘ₗ
      sphereRestrictL2 n = sphereRestrictL2 n ∘ₗ polynomialPositionLinearMap :=
    LinearMap.ext spherePositionL2_sphereRestrictL2
  rw [sphericalMonogenicL2, sphericalMonogenicPositionL2, homogeneousMonogenicPositionSubmodule,
    ← Submodule.map_comp, ← Submodule.map_comp, h]

/-- **`Ω (ω M_k) = M_k`**, from `Ω² = −1`. -/
theorem map_spherePositionL2_sphericalMonogenicPositionL2 (k : ℕ) :
    (sphericalMonogenicPositionL2 n k).map
        ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n) =
      sphericalMonogenicL2 n k := by
  rw [← map_spherePositionL2_sphericalMonogenicL2, ← Submodule.map_comp]
  have h : ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n) ∘ₗ
      ((spherePositionL2 n).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n) =
        -LinearMap.id :=
    LinearMap.ext spherePositionL2_spherePositionL2
  rw [h]
  ext f
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact neg_mem hg
  · intro hf
    exact ⟨-f, neg_mem hf, neg_neg f⟩

/-! ## `Q(k) = −Ω P(k) Ω` -/

/-- **`Q(k) = Ω P(k) Ω⁻¹`**: `Q(k)` projects onto `ω M_k = Ω M_k` and `Ω` is unitary. -/
theorem sphericalMonogenicPositionProjection_eq_conj (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n k f =
      spherePositionL2 n (sphericalMonogenicProjection n k ((spherePositionL2 n).symm f)) := by
  rw [sphericalMonogenicPositionProjection,
    starProjection_apply_of_eq (map_spherePositionL2_sphericalMonogenicL2 k).symm,
    Submodule.starProjection_map_apply]
  rfl

/-- **`Q(k) = −Ω P(k) Ω`** ([DSS92, II.1.3, p. 166]): `Q(k) f(ω) = −ω P(k)(ω f)(ω)`. -/
theorem sphericalMonogenicPositionProjection_eq_neg (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n k f =
      -spherePositionL2 n (sphericalMonogenicProjection n k (spherePositionL2 n f)) := by
  rw [sphericalMonogenicPositionProjection_eq_conj, spherePositionL2_symm_apply, map_neg, map_neg]

/-- **`Q(k) = −Ω P(k) Ω`**, as operators. -/
theorem sphericalMonogenicPositionProjection_eq_neg_comp (k : ℕ) :
    sphericalMonogenicPositionProjection n k =
      -(((spherePositionL2 n).toContinuousLinearEquiv : CliffordSphereL2 n →L[ℝ] _).comp
        ((sphericalMonogenicProjection n k).comp
          ((spherePositionL2 n).toContinuousLinearEquiv : CliffordSphereL2 n →L[ℝ] _))) :=
  ContinuousLinearMap.ext fun f => sphericalMonogenicPositionProjection_eq_neg k f

/-- **`P(k) = −Ω Q(k) Ω`**: the same relation read backwards, `Ω` mapping `ω M_k` onto `M_k`. -/
theorem sphericalMonogenicProjection_eq_neg (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n k f =
      -spherePositionL2 n (sphericalMonogenicPositionProjection n k (spherePositionL2 n f)) := by
  rw [sphericalMonogenicPositionProjection_eq_neg, spherePositionL2_spherePositionL2, map_neg,
    map_neg, spherePositionL2_spherePositionL2, neg_neg, neg_neg]

/-- **`Ω` commutes with `Π(k) = P(k) + Q(k)`**, the projection onto `M(k) = M_k ⊕ ω M_k`. -/
theorem sphericalMonogenicPairProjection_spherePositionL2 (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicPairProjection n k (spherePositionL2 n f) =
      spherePositionL2 n (sphericalMonogenicPairProjection n k f) := by
  rw [sphericalMonogenicPairProjection_apply, sphericalMonogenicPairProjection_apply, map_add,
    sphericalMonogenicPositionProjection_eq_neg k (spherePositionL2 n f),
    spherePositionL2_spherePositionL2, map_neg, map_neg, neg_neg,
    sphericalMonogenicPositionProjection_eq_neg k f, map_neg, spherePositionL2_spherePositionL2,
    neg_neg, add_comm]

end CliffordAnalysis
