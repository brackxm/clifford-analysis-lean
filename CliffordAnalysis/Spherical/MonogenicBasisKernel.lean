/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SupBound
public import CliffordAnalysis.Spherical.CauchyKernel

/-!
# The reproducing kernel of `M_k` from an orthonormal basis, in every dimension

For an orthonormal basis `Yᵢ` over `ℝ` of the spherical monogenics `M_k ⊆ L²(S^{N−1}; Cl_{0,N})`,
`K_k(ω, η) = 2^{−N} ∑ᵢ Yᵢ(ω) \overline{Yᵢ(η)}` (`monogenicBasisKernel`) is the Clifford-valued
reproducing kernel of `M_k` in every dimension `N`, including `N = 2` and `k = 0`, where the
kernel `((k + N − 2) − Γ) Z_k/(2k + N − 2)` of `Spherical/MonogenicKernel.lean` divides by `0`.
It is used for the kernel of the Hardy module of eigenfunctions of the Dirac operator
([BDSVA, §5 (i), p. 8], `Hardy/DiracEigenSzego.lean`).

## Main results

* `sphericalMonogenicProjection_eq_sphereRestrictL2` — **`P(k) G = 2^{−N} ∑ᵢ Yᵢ (Yᵢ, G)`** in `L²`,
  `(·, ·)` the Clifford-valued pairing: the `e_T`-coordinate of `(Yᵢ, G)` is `⟪Yᵢ e_T, G⟫`, right
  multiplication by `e_T` is an isometry commuting with `P(k)`, and there are `2^N` monomials.
* `sphereRestrict_monogenicBasisKernelPolyL2` — **the integral form**: that polynomial takes the
  values `∫ K_k(ω, η) G(η) dσ(η)` (`cliffordSphereInnerL2_sphereRestrictL2_left`).
* `cliffordConj_monogenicBasisKernel` — **Hermitian symmetry** `\overline{K_k(ω, η)} = K_k(η, ω)`.
* `sphereRestrict_monogenicBasisKernelPoly` — `K_k(·, η)` is a spherical monogenic of degree `k`.
* `continuous_monogenicBasisKernel`, `norm_coord_monogenicBasisKernel_le` — continuity, and
  `|K_k| ≤ 2^{−N} dim_ℝ M_k · C · dim H_k/σ`.

For `N ≥ 3` it is the Gegenbauer kernel of `Spherical/MonogenicKernel.lean`
(`monogenicBasisKernel_eq_sphericalMonogenicKernel`, `Hardy/DiracEigenSzego.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ}

/-- A fixed orthonormal basis of `M_k ⊆ L²(S^{N−1}; Cl_{0,N})`. -/
def monogenicBasis (N k : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (sphericalMonogenicL2 N k))) ℝ
      (sphericalMonogenicL2 N k) :=
  stdOrthonormalBasis ℝ (sphericalMonogenicL2 N k)

/-- Homogeneous monogenic polynomials restricting to the basis `monogenicBasis`. -/
def monogenicBasisPoly (N k : ℕ) (i : Fin (Module.finrank ℝ (sphericalMonogenicL2 N k))) :
    CliffordPolynomial N :=
  (Submodule.mem_map.1 (monogenicBasis N k i).2).choose

theorem monogenicBasisPoly_mem (k : ℕ) (i : Fin (Module.finrank ℝ (sphericalMonogenicL2 N k))) :
    monogenicBasisPoly N k i ∈ homogeneousMonogenicSubmodule N k :=
  (Submodule.mem_map.1 (monogenicBasis N k i).2).choose_spec.1

theorem sphereRestrictL2_monogenicBasisPoly (k : ℕ)
    (i : Fin (Module.finrank ℝ (sphericalMonogenicL2 N k))) :
    sphereRestrictL2 N (monogenicBasisPoly N k i) = (monogenicBasis N k i : CliffordSphereL2 N) :=
  (Submodule.mem_map.1 (monogenicBasis N k i).2).choose_spec.2

/-- **The reproducing kernel of `M_k`**, `K_k(ω, η) = 2^{−N} ∑ᵢ Yᵢ(ω) \overline{Yᵢ(η)}` for the
orthonormal basis `Yᵢ` of `M_k` over `ℝ` (`monogenicBasis`). -/
def monogenicBasisKernel (N k : ℕ) (ω η : unitSphere N) : EuclideanCliffordAlgebra N :=
  ((2 : ℝ) ^ N)⁻¹ • ∑ i, sphereRestrict N (monogenicBasisPoly N k i) ω *
    cliffordConj (sphereRestrict N (monogenicBasisPoly N k i) η)

/-- **The kernel is Hermitian**: `\overline{K_k(ω, η)} = K_k(η, ω)`. -/
theorem cliffordConj_monogenicBasisKernel (k : ℕ) (ω η : unitSphere N) :
    cliffordConj (monogenicBasisKernel N k ω η) = monogenicBasisKernel N k η ω := by
  simp only [monogenicBasisKernel, map_smul, map_sum, cliffordConj_mul, cliffordConj_cliffordConj]

/-- The polynomial of `K_k(·, η)`: `2^{−N} ∑ᵢ Yᵢ \overline{Yᵢ(η)}`. -/
def monogenicBasisKernelPoly (N k : ℕ) (η : unitSphere N) : CliffordPolynomial N :=
  ((2 : ℝ) ^ N)⁻¹ • ∑ i, polynomialRightMul (cliffordConj
    (sphereRestrict N (monogenicBasisPoly N k i) η)) (monogenicBasisPoly N k i)

theorem monogenicBasisKernelPoly_mem (k : ℕ) (η : unitSphere N) :
    monogenicBasisKernelPoly N k η ∈ homogeneousMonogenicSubmodule N k := by
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
  rw [← op_smul_eq_polynomialRightMul]
  exact (homogeneousMonogenicRightSubmodule N k).smul_mem _ (monogenicBasisPoly_mem k i)

/-- **`K_k(·, η)` is a spherical monogenic of degree `k`**. -/
theorem sphereRestrict_monogenicBasisKernelPoly (k : ℕ) (ω η : unitSphere N) :
    sphereRestrict N (monogenicBasisKernelPoly N k η) ω = monogenicBasisKernel N k ω η := by
  simp only [monogenicBasisKernelPoly, monogenicBasisKernel, map_smul, map_sum, Pi.smul_apply,
    Finset.sum_apply, sphereRestrict_polynomialRightMul]

/-! ## The kernel represents `P(k)` -/

/-- **The Clifford pairing with a restricted polynomial**:
`(P|_S, G) = ∫ \overline{P(η)} G(η) dσ(η)` for every `G ∈ L²`. -/
theorem cliffordSphereInnerL2_sphereRestrictL2_left (Y : CliffordPolynomial N)
    (G : CliffordSphereL2 N) :
    cliffordSphereInnerL2 (sphereRestrictL2 N Y) G =
      sphereIntegral fun η => cliffordConj (sphereRestrict N Y η) * sphereL2Clifford G η := by
  apply (euclideanCliffordCoordinateEquiv N).injective
  funext T
  set c := euclideanCliffordMonomial N T
  rw [euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2, sphereMulRightL2_sphereRestrictL2,
    euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord, coe_monomialUnitary]
  have hint := integrable_sphereCoordinates_mul_of_continuous (A := fun η =>
    cliffordConj (sphereRestrict N Y η)) ((cliffordCoordinateMap cliffordConj).continuous.comp
      (continuous_sphereCoordinates_sphereRestrict Y) |>.congr fun η => by
        simp [cliffordCoordinateMap_apply]) (integrable_sphereCoordinates_sphereL2Clifford G)
  have hL := linearFunctional_sphereIntegral
    ((cliffordScalarCoord N).comp (LinearMap.mulLeft ℝ (cliffordConj c))) hint
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at hL
  rw [hL, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sphereRestrictL2_ae_eq (polynomialRightMul c Y)] with η h
  rw [h]
  have hG : G η = cliffordEuclideanCoord N (sphereL2Clifford G η) := by
    simp [sphereL2Clifford]
  rw [hG, ← cliffordEuclideanCoord_apply, inner_cliffordEuclideanCoord,
    sphereRestrict_polynomialRightMul, cliffordConj_mul, mul_assoc]

/-- `(Y a)|_S = ∑_T a_T (Y|_S) e_T` in `L²`. -/
theorem sphereRestrictL2_polynomialRightMul (a : EuclideanCliffordAlgebra N)
    (Y : CliffordPolynomial N) :
    sphereRestrictL2 N (polynomialRightMul a Y) = ∑ T, euclideanCliffordCoordinateEquiv N a T •
      sphereMulRightL2 (monomialUnitary T) (sphereRestrictL2 N Y) := by
  simp only [sphereMulRightL2_sphereRestrictL2, coe_monomialUnitary, ← map_smul, ← map_sum]
  refine sphereRestrictL2_eq_of_sphereRestrict_eq ?_
  funext u
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, sphereRestrict_polynomialRightMul,
    ← mul_smul_comm, ← Finset.mul_sum, sum_coord_smul_euclideanCliffordMonomial]

/-- The polynomial `2^{−N} ∑ᵢ Yᵢ (Yᵢ, G)`, whose restriction is `P(k) G`. -/
def monogenicBasisKernelPolyL2 (N k : ℕ) (G : CliffordSphereL2 N) : CliffordPolynomial N :=
  ((2 : ℝ) ^ N)⁻¹ • ∑ i, polynomialRightMul
    (cliffordSphereInnerL2 (monogenicBasis N k i : CliffordSphereL2 N) G) (monogenicBasisPoly N k i)

/-- **`P(k)` through the basis kernel**, in `L²`: `P(k) G = 2^{−N} ∑ᵢ Yᵢ (Yᵢ, G)`, since the
`e_T`-coordinate of `(Yᵢ, G)` is `⟪Yᵢ e_T, G⟫`, `Yᵢ e_T` is again an orthonormal basis of `M_k`
up to the isometry `f ↦ f e_T`, which commutes with `P(k)`, and there are `2^N` monomials. -/
theorem sphericalMonogenicProjection_eq_sphereRestrictL2 (k : ℕ) (G : CliffordSphereL2 N) :
    sphericalMonogenicProjection N k G = sphereRestrictL2 N (monogenicBasisKernelPolyL2 N k G) := by
  set e := monogenicBasis N k
  have hR : ∀ T, ∑ i, inner ℝ (sphereMulRightL2 (monomialUnitary T) (e i : CliffordSphereL2 N)) G •
      sphereMulRightL2 (monomialUnitary T) (e i : CliffordSphereL2 N) =
        sphericalMonogenicProjection N k G := fun T => by
    set R : CliffordSphereL2 N ≃ₗᵢ[ℝ] CliffordSphereL2 N := sphereMulRightL2 (monomialUnitary T)
    have h1 : ∀ i, inner ℝ (R (e i : CliffordSphereL2 N)) G =
        inner ℝ (e i : CliffordSphereL2 N) (R.symm G) := fun i => by
      conv_lhs => rw [← R.apply_symm_apply G]
      exact R.inner_map_map _ _
    simp only [h1, ← map_smul, ← map_sum]
    have h2 : ∑ i, inner ℝ (e i : CliffordSphereL2 N) (R.symm G) • (e i : CliffordSphereL2 N) =
        sphericalMonogenicProjection N k (R.symm G) := by
      rw [sphericalMonogenicProjection, e.starProjection_eq_sum_rankOne]
      simp [InnerProductSpace.rankOne_apply]
    rw [h2, ← sphericalMonogenicProjection_sphereMulRightL2, R.apply_symm_apply]
  rw [monogenicBasisKernelPolyL2, map_smul, map_sum]
  simp only [sphereRestrictL2_polynomialRightMul,
    euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2,
    sphereRestrictL2_monogenicBasisPoly]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun T _ => hR T]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (by positivity), one_smul]

theorem continuous_sphereCoordinates_cliffordConj_sphereRestrict (Y : CliffordPolynomial N) :
    Continuous (sphereCoordinates fun η => cliffordConj (sphereRestrict N Y η)) :=
  (cliffordCoordinateMap cliffordConj).continuous.comp
    (continuous_sphereCoordinates_sphereRestrict Y) |>.congr fun η => by
      simp [cliffordCoordinateMap_apply]

/-- **The integral form of `P(k)`**: `P(k) G` is the restriction of a polynomial whose values are
`∫ K_k(ω, η) G(η) dσ(η)` (`sphericalMonogenicProjection_eq_sphereRestrictL2`). -/
theorem sphereRestrict_monogenicBasisKernelPolyL2 (k : ℕ) (G : CliffordSphereL2 N)
    (ω : unitSphere N) :
    sphereRestrict N (monogenicBasisKernelPolyL2 N k G) ω =
      sphereIntegral fun η => monogenicBasisKernel N k ω η * sphereL2Clifford G η := by
  have hG := integrable_sphereCoordinates_sphereL2Clifford G
  have hi : ∀ i, Integrable (sphereCoordinates fun η =>
      cliffordConj (sphereRestrict N (monogenicBasisPoly N k i) η) * sphereL2Clifford G η)
      (sphereMeasure N) := fun i =>
    integrable_sphereCoordinates_mul_of_continuous
      (continuous_sphereCoordinates_cliffordConj_sphereRestrict _) hG
  have e : (fun η => monogenicBasisKernel N k ω η * sphereL2Clifford G η) = fun η =>
      ∑ i, ((2 : ℝ) ^ N)⁻¹ • (sphereRestrict N (monogenicBasisPoly N k i) ω *
        (cliffordConj (sphereRestrict N (monogenicBasisPoly N k i) η) * sphereL2Clifford G η)) := by
    funext η
    simp only [monogenicBasisKernel, smul_mul_assoc, Finset.sum_mul, Finset.smul_sum, mul_assoc]
  rw [e, sphereIntegral_finset_sum _ fun i _ => ?_]
  · simp only [monogenicBasisKernelPolyL2, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply,
      sphereRestrict_polynomialRightMul, Finset.smul_sum, sphereIntegral_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sphereIntegral_mul_left _ (hi i), ← sphereRestrictL2_monogenicBasisPoly,
      cliffordSphereInnerL2_sphereRestrictL2_left]
  · have := (integrable_sphereCoordinates_mul_of_continuous (A := fun _ =>
      sphereRestrict N (monogenicBasisPoly N k i) ω) continuous_const (hi i))
    refine (this.smul ((2 : ℝ) ^ N)⁻¹).congr (Filter.Eventually.of_forall fun η => ?_)
    simp [sphereCoordinates_apply, map_smul]

/-! ## Continuity and a bound -/

/-- `η ↦ K_k(ω, η)` is continuous. -/
theorem continuous_monogenicBasisKernel (k : ℕ) (ω : unitSphere N) :
    Continuous fun η => euclideanCliffordCoordinateEquiv N (monogenicBasisKernel N k ω η) := by
  have h : ∀ i, Continuous (sphereCoordinates fun η =>
      sphereRestrict N (monogenicBasisPoly N k i) ω *
        cliffordConj (sphereRestrict N (monogenicBasisPoly N k i) η)) := fun i =>
    continuous_sphereCoordinates_mul continuous_const
      (continuous_sphereCoordinates_cliffordConj_sphereRestrict _)
  have hs : Continuous fun η => ∑ i, euclideanCliffordCoordinateEquiv N
      (sphereRestrict N (monogenicBasisPoly N k i) ω *
        cliffordConj (sphereRestrict N (monogenicBasisPoly N k i) η)) :=
    continuous_finsetSum Finset.univ fun i _ => h i
  simp only [monogenicBasisKernel, map_smul, map_sum]
  exact (hs.const_smul ((2 : ℝ) ^ N)⁻¹).congr fun η => rfl

/-- `|Yᵢ(ω)| ≤ √(dim H_k/σ)` in sup-coordinates, `Yᵢ` of norm `1`. -/
theorem norm_coord_sphereRestrict_monogenicBasisPoly_le (k : ℕ)
    (i : Fin (Module.finrank ℝ (sphericalMonogenicL2 N k))) (ω : unitSphere N) :
    ‖euclideanCliffordCoordinateEquiv N (sphereRestrict N (monogenicBasisPoly N k i) ω)‖ ≤
      sphericalHarmonicSupConst N k := by
  obtain ⟨hh, hm⟩ := (mem_homogeneousMonogenicSubmodule _).1 (monogenicBasisPoly_mem (N := N) k i)
  have hH : monogenicBasisPoly N k i ∈ homogeneousHarmonicSubmodule N k :=
    (mem_homogeneousHarmonicSubmodule _).2 ⟨hh, PolynomialMonogenic.polynomialHarmonic _ hm⟩
  have h1 : ‖sphereRestrictL2 N (monogenicBasisPoly N k i)‖ = 1 := by
    rw [sphereRestrictL2_monogenicBasisPoly]
    exact (monogenicBasis N k).orthonormal.1 i
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun T => ?_
  have := abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le hH ω T
  rwa [h1, mul_one] at this

/-- **A bound for the kernel**: `|K_k(ω, η)| ≤ 2^{−N} d_k C (dim H_k/σ)`, `d_k = dim_ℝ M_k`,
`C` the norms of the product and of the conjugation in coordinates. -/
theorem norm_coord_monogenicBasisKernel_le (k : ℕ) (ω η : unitSphere N) :
    ‖euclideanCliffordCoordinateEquiv N (monogenicBasisKernel N k ω η)‖ ≤
      ((2 : ℝ) ^ N)⁻¹ * (Module.finrank ℝ (sphericalMonogenicL2 N k) *
        (‖cliffordMulCoord N‖ * ‖cliffordCoordinateMap (n := N) cliffordConj‖ *
          sphericalHarmonicSupConst N k ^ 2)) := by
  set S := sphericalHarmonicSupConst N k
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  set C := ‖cliffordMulCoord N‖ * ‖cliffordCoordinateMap (n := N) cliffordConj‖
  have hterm : ∀ i, ‖euclideanCliffordCoordinateEquiv N
      (sphereRestrict N (monogenicBasisPoly N k i) ω *
        cliffordConj (sphereRestrict N (monogenicBasisPoly N k i) η))‖ ≤ C * S ^ 2 := fun i => by
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    rw [← cliffordCoordinateMap_apply]
    have h1 := norm_coord_sphereRestrict_monogenicBasisPoly_le (N := N) k i ω
    have h2 := ((cliffordCoordinateMap (n := N) cliffordConj).le_opNorm
      (euclideanCliffordCoordinateEquiv N (sphereRestrict N (monogenicBasisPoly N k i) η))).trans
      (mul_le_mul_of_nonneg_left (norm_coord_sphereRestrict_monogenicBasisPoly_le (N := N) k i η)
        (norm_nonneg _))
    calc ‖cliffordMulCoord N‖ * ‖euclideanCliffordCoordinateEquiv N
          (sphereRestrict N (monogenicBasisPoly N k i) ω)‖ * ‖(cliffordCoordinateMap cliffordConj)
            (euclideanCliffordCoordinateEquiv N (sphereRestrict N (monogenicBasisPoly N k i) η))‖
        ≤ ‖cliffordMulCoord N‖ * S * (‖cliffordCoordinateMap (n := N) cliffordConj‖ * S) := by
          gcongr
      _ = C * S ^ 2 := by ring
  rw [monogenicBasisKernel, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < ((2 : ℝ) ^ N)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

end CliffordAnalysis
