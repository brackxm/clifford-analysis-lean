/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.CauchyKernelTerms
import CliffordAnalysis.Hardy.LaurentKernelEstimate
import CliffordAnalysis.Harmonic.SphericalTransformIntegral

/-!
# The expansions (13.1) and (13.3) of the spherical kernel

[BDS82, 13.2, p. 103] expands the kernel `s(y, u) = E(y − 1/u) |u|^{1−m} D̄_u/(1 − m)` of the
spherical transform through the functions `K_{k,m+1,y}` of (11.8), built from the Legendre
(Gegenbauer) polynomials: for `|u| |y| > 1`

`s(y, u) = ∑ₖ ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(1/u) |u|^{1−m} D̄_u/(1 − m)`  (13.1)

and for `|u| |y| < 1`

`−s(y, u) = ∑ₖ ω_{m+1}⁻¹ C(k+m−1, k+1) |u|^{m+k} K_{k,m+1,1/u}(y) |u|^{1−m} D̄_u/(1 − m)`  (13.3).

The forms (13.2) and (13.4) of the same expansions, in the kernels `qₖ`, are
`hasSum_sphericalKernel` and `hasSum_sphericalKernel_outer`
(`Harmonic/SphericalTransformIntegral.lean`); this file restates them through the library's `K_{k,m+1,y}` (`cauchyKernelK`,
`Hardy/CauchyKernelTerms.lean`) and gives that kernel in closed form through the Gegenbauer
polynomials.

## Main results

In `ℝ^{n+1}` with `Cl_{0,n+1}`, `m = n ≥ 2`, the model of `cauchyKernelK`, and the printed kernel
`sphericalKernel (n + 1)`:

* `laurentKernel_eq_cauchyKernelK` — `qₖ(x, y) = −C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(x)`.
* `hasSum_sphericalKernel_cauchyKernelK` — **the expansion (13.1)**: for `u ≠ 0`, `|u| |y| > 1`,
  `s(y, u) = ∑ₖ −((m + 2k − 1)/(m − 1)) ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} |u|^{−(m+1)}
  K_{k,m+1,y}(u/|u|²) u`.
* `hasSum_neg_sphericalKernel_cauchyKernelK` — **the expansion (13.3)**: for `u ≠ 0`,
  `|u| |y| < 1`, `−s(y, u) = ∑ₖ ((m + 2k + 1)/(m − 1)) ω_{m+1}⁻¹ C(k+m−1, k+1) |u|^{m+k}
  |u|^{−(m+1)} K_{k,m+1,u/|u|²}(y) u`.
* `laurentKernel_eq_smul_sphericalMonogenicKernel_mul` — `qₖ(ξ, η) = σ K_k(ξ, η) η` on the unit
  sphere, `K_k` the reproducing kernel of the spherical monogenics of degree `k`.
* `cauchyKernelK_succ_eq_gegenbauer` — **the Gegenbauer form of `K_{k,m+1,y}`**: for `x, y ≠ 0`,
  `ν = (m + 1)/2`, `t = ⟨x, y⟩/(|x| |y|)`,
  `K_{k+1,m+1,y}(x) = C(k+m, k+2)⁻¹ |x|ᵏ (C_k^ν(t) x − (|x|/|y|) C_{k+1}^ν(t) y)`; with
  `K_{0,m+1,y}(x) = −y/((m − 1)|y|)` (`cauchyKernelK_zero`) the terms of (13.1) and (13.3) are
  explicit in the Gegenbauer polynomials.

## The argument

(13.1) and (13.3) are (13.2) and (13.4) with `qₖ(x, y)`, the `k`-th term of `E(y − x)` up to
`−σ⁻¹`, rewritten through `outerKernel_eq_cauchyKernelK`; in (13.3) the kernel is
`K_{k,m+1,x}(y)` at `x = u/|u|²`, `|x|^{−(m+k)} = |u|^{m+k}`. For the Gegenbauer form, `qₖ` is
homogeneous of degree `k` in `x` and `−(k + m)` in `y` (`laurentKernel_smul`,
`laurentKernel_smul_right`); on the sphere `qₖ(ξ, η) η = −σ K_k(ξ, η)`
(`rightMulCoord_laurentKernel`) and `σ K_{k+1}(ξ, η) = C_{k+1}^ν(t) + C_k^ν(t) ξ η`
[DSS92, II.1.7, Theorem 1.7.2, p. 195] (`sphericalMonogenicKernel_succ_eq_gegenbauer_half`), so
`η² = −1` gives `qₖ₊₁(ξ, η) = C_{k+1}^ν(t) η − C_k^ν(t) ξ`.

## Deviations

The model is the vector model `ℝ^{n+1}`, `m = n`, `σ = σ(Sⁿ)` the source's `ω_{m+1}`, with
`1/u` read as `u/|u|²` and `D̄_u` as `−D_r` as in `Harmonic/SphericalTransformIntegral.lean`;
the operator `|u|^{1−m} D̄_u/(1 − m)` of (13.1) and (13.3) is carried out on each term, which
gives the factors `−(m + 2k − 1)/(m − 1)` and `(m + 2k + 1)/(m − 1)` and the right factor `u`
times `|u|^{−(m+1)}`; the series are stated pointwise, in coordinates, not their normal
convergence (in one variable at a time, `exists_summable_norm_sphericalKernelTerm_le`,
`exists_summable_norm_sphericalKernelOuterTerm_le`). `K_{k,m+1,y}` is the library's
`cauchyKernelK`, defined from the `k`-th term of (11.8); the source's definition through the
Legendre polynomials `L_{k+1,m+1}` [BDS82, 11.4.2, p. 78] is not constructed, and the Gegenbauer
form here is through `C^{(m+1)/2}` of the monogenic reproducing kernel, not through
`L_{k+1,m+1}`, which by (11.6) and the generating function is a multiple of `C_{k+1}^{(m−1)/2}`.

See the reference key in `references.md`.
-/

noncomputable section

open Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- `(|u|²)^{−N/2} = |u|^{−N}`. -/
theorem euclideanNormSq_rpow_neg_half {N : ℕ} (u : EuclideanPoint N) :
    euclideanNormSq u ^ (-(N : ℝ) / 2) = (euclideanNorm u ^ N)⁻¹ := by
  rw [← sq_euclideanNorm, ← Real.rpow_natCast (euclideanNorm u) 2,
    ← Real.rpow_mul (euclideanNorm_nonneg u),
    show ((2 : ℕ) : ℝ) * (-(N : ℝ) / 2) = -(N : ℝ) by push_cast; ring,
    Real.rpow_neg (euclideanNorm_nonneg u), Real.rpow_natCast]

/-- **`qₖ(ω, η) = σ K_k(ω, η) η`** on the unit sphere, `N ≥ 3`: `qₖ(ω, η) η = −σ K_k(ω, η)`
(`rightMulCoord_laurentKernel`) and `η² = −1`. -/
theorem laurentKernel_eq_smul_sphericalMonogenicKernel_mul {N : ℕ} (hN : 3 ≤ N)
    (ω η : unitSphere N) (k : ℕ) :
    laurentKernel N k ω η = (sphereMeasure N).real univ • euclideanCliffordCoordinateEquiv N
      (sphericalMonogenicKernel N k ω η *
        CliffordAlgebra.ι (euclideanQuadraticForm N) (euclideanSpaceEquiv N η)) := by
  have h := congrArg (rightMulCoord η) (rightMulCoord_laurentKernel hN ω η k)
  rw [rightMulCoord_rightMulCoord, map_smul, rightMulCoord_apply, neg_eq_iff_eq_neg] at h
  rw [h, neg_smul, neg_neg]

section KernelK

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **`qₖ(x, y)` through `K_{k,m+1,y}(x)`**, `m = n ≥ 2`, `y ≠ 0`:
`qₖ(x, y) = −C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(x)`, in coordinates. -/
theorem laurentKernel_eq_cauchyKernelK (hn : 2 ≤ n) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0)
    (k : ℕ) (x : EuclideanPoint (n + 1)) :
    laurentKernel (n + 1) k ((𝔢).symm x) ((𝔢).symm y) =
      -(((k + n - 1).choose (k + 1) : ℝ) * (euclideanNorm y ^ (n + k))⁻¹) •
        𝔈 (cauchyKernelK n k y x) := by
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have h0 : laurentKernel (n + 1) k ((𝔢).symm x) ((𝔢).symm y) =
      (-(sphereMeasure (n + 1)).real univ) • 𝔈 (outerKernel n k y x) := by
    rw [euclideanCliffordCoordinateEquiv_outerKernel, smul_smul, neg_mul_neg,
      mul_inv_cancel₀ hσ, one_smul]
  rw [h0, outerKernel_eq_cauchyKernelK hn hy, map_smul, smul_smul]
  congr 1
  field_simp

/-- `1 < |u| |y|` is `|u/|u|²| < |y|`. -/
theorem euclideanNorm_inversionMap_lt_iff {u y : EuclideanPoint (n + 1)} (hu : u ≠ 0) :
    euclideanNorm (inversionMap u) < euclideanNorm y ↔
      1 < euclideanNorm u * euclideanNorm y := by
  rw [euclideanNorm_inversionMap, inv_eq_one_div, div_lt_iff₀ (euclideanNorm_pos_of_ne_zero hu),
    mul_comm]

/-- `|u| |y| < 1` is `|y| < |u/|u|²|`. -/
theorem lt_euclideanNorm_inversionMap_iff {u y : EuclideanPoint (n + 1)} (hu : u ≠ 0) :
    euclideanNorm y < euclideanNorm (inversionMap u) ↔
      euclideanNorm u * euclideanNorm y < 1 := by
  rw [euclideanNorm_inversionMap, inv_eq_one_div, lt_div_iff₀ (euclideanNorm_pos_of_ne_zero hu),
    mul_comm]

/-- **The expansion (13.1) of the spherical kernel** [BDS82, 13.2, (13.1), p. 103], `m = n ≥ 2`:
for `u ≠ 0` and `|u| |y| > 1`,
`s(y, u) = ∑ₖ −((m + 2k − 1)/(m − 1)) ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} |u|^{−(m+1)}
K_{k,m+1,y}(u/|u|²) u`, in coordinates: the `k`-th term of (13.1),
`ω_{m+1}⁻¹ C(k+m−1, k+1) |y|^{−(m+k)} K_{k,m+1,y}(1/u) |u|^{1−m} D̄_u/(1 − m)`, with the operator
carried out (`smul_smoothRightDirac_kelvinTransform_of_homogeneous` for the degree `k`). -/
theorem hasSum_sphericalKernel_cauchyKernelK (hn : 2 ≤ n) {y u : EuclideanPoint (n + 1)}
    (hu : u ≠ 0) (hyu : 1 < euclideanNorm u * euclideanNorm y) :
    HasSum (fun k : ℕ => 𝔈 ((-(((n : ℝ) - 1 + 2 * k) / ((n : ℝ) - 1) *
        ((sphereMeasure (n + 1)).real univ)⁻¹ * ((k + n - 1).choose (k + 1) : ℝ) *
        (euclideanNorm y ^ (n + k))⁻¹ * (euclideanNorm u ^ (n + 1))⁻¹)) •
        (cauchyKernelK n k y (inversionMap u) *
          CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) u)))
      (𝔈 (sphericalKernel (n + 1) y u)) := by
  have hy : y ≠ 0 := by rintro rfl; simp [euclideanNorm, euclideanNormSq] at hyu; linarith
  convert hasSum_sphericalKernel (n := n + 1) (by omega) hu
    ((euclideanNorm_inversionMap_lt_iff hu).2 hyu) using 1
  funext k
  rw [laurentKernel_eq_cauchyKernelK hn hy, ContinuousLinearMap.map_smul_of_tower,
    FunLike.coe_smul, Pi.smul_apply, cliffordMulCoord_apply, smul_smul, map_smul,
    euclideanNormSq_rpow_neg_half]
  congr 1
  push_cast
  ring

/-- **The expansion (13.3) of the spherical kernel** [BDS82, 13.2, (13.3), p. 103], `m = n ≥ 2`:
for `u ≠ 0` and `|u| |y| < 1`,
`−s(y, u) = ∑ₖ ((m + 2k + 1)/(m − 1)) ω_{m+1}⁻¹ C(k+m−1, k+1) |u|^{m+k} |u|^{−(m+1)}
K_{k,m+1,u/|u|²}(y) u`, in coordinates: the `k`-th term of (13.3),
`ω_{m+1}⁻¹ C(k+m−1, k+1) |u|^{m+k} K_{k,m+1,1/u}(y) |u|^{1−m} D̄_u/(1 − m)`, with the operator
carried out (`smul_smoothRightDirac_kelvinTransform_of_homogeneous` for the degree `−(m + k)`). -/
theorem hasSum_neg_sphericalKernel_cauchyKernelK (hn : 2 ≤ n) {y u : EuclideanPoint (n + 1)}
    (hu : u ≠ 0) (hyu : euclideanNorm u * euclideanNorm y < 1) :
    HasSum (fun k : ℕ => 𝔈 (((((n : ℝ) + 1 + 2 * k) / ((n : ℝ) - 1) *
        ((sphereMeasure (n + 1)).real univ)⁻¹ * ((k + n - 1).choose (k + 1) : ℝ) *
        euclideanNorm u ^ (n + k) * (euclideanNorm u ^ (n + 1))⁻¹)) •
        (cauchyKernelK n k (inversionMap u) y *
          CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) u)))
      (𝔈 (-sphericalKernel (n + 1) y u)) := by
  rw [map_neg]
  convert (hasSum_sphericalKernel_outer (n := n + 1) (by omega) hu
    ((lt_euclideanNorm_inversionMap_iff hu).2 hyu)).neg using 1
  funext k
  rw [laurentKernel_eq_cauchyKernelK hn (inversionMap_ne_zero hu),
    ContinuousLinearMap.map_smul_of_tower, FunLike.coe_smul, Pi.smul_apply, cliffordMulCoord_apply,
    smul_smul, map_smul, euclideanNormSq_rpow_neg_half, euclideanNorm_inversionMap, ← neg_smul]
  congr 1
  rw [inv_pow, inv_inv]
  push_cast
  ring

/-- A nonzero point of `ℝ^{n+1}` is `a ξ` with `a > 0` and `ξ` on the unit sphere. -/
theorem exists_eq_smul_unitSphere {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ∃ a : ℝ, 0 < a ∧
      ∃ ξ : unitSphere (n + 1), x = 𝔢 (a • (ξ : EuclideanSpace ℝ (Fin (n + 1)))) := by
  obtain ⟨X, rfl⟩ : ∃ X, 𝔢 X = x := ⟨(𝔢).symm x, by simp⟩
  have hX : X ≠ 0 := by rintro rfl; exact hx (map_zero _)
  refine ⟨‖X‖, norm_pos_iff.2 hX, unitSphereNormalize hX, ?_⟩
  simp [unitSphereNormalize, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hX)]

/-- **The Gegenbauer form of `K_{k+1,m+1,y}`**, `m = n ≥ 2`, `x, y ≠ 0`, `ν = (m + 1)/2`,
`t = ⟨x, y⟩/(|x| |y|)`:
`K_{k+1,m+1,y}(x) = C(k+m, k+2)⁻¹ |x|ᵏ (C_k^ν(t) x − (|x|/|y|) C_{k+1}^ν(t) y)`.
On the sphere `qₖ(ξ, η) = σ K_k(ξ, η) η` with the reproducing kernel `K_k` of the spherical
monogenics, `σ K_{k+1}(ξ, η) = C_{k+1}^ν(t) + C_k^ν(t) ξ η` [DSS92, II.1.7, Theorem 1.7.2,
p. 195] (`sphericalMonogenicKernel_succ_eq_gegenbauer_half`), and `η² = −1`; `qₖ` is homogeneous
of degree `k` in `x` and `−(k + m)` in `y`. The source's
`K_{k,m+1,y}(x) = (m − 1)⁻¹ D̄_x(|x|^{k+1} L_{k+1,m+1}(⟨x/|x|, y/|y|⟩))` [BDS82, 11.4.2, p. 78]
through the Legendre polynomials is not the definition here; `K_{0,m+1,y}` is
`cauchyKernelK_zero`. -/
theorem cauchyKernelK_succ_eq_gegenbauer (hn : 2 ≤ n) {x y : EuclideanPoint (n + 1)}
    (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    cauchyKernelK n (k + 1) y x =
      (((k + n).choose (k + 2) : ℝ)⁻¹ * euclideanNorm x ^ k) •
        ((gegenbauerPolynomial (((n : ℝ) + 1) / 2) k).eval
            (inner ℝ ((𝔢).symm x) ((𝔢).symm y) / (euclideanNorm x * euclideanNorm y)) •
            CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) x -
          (euclideanNorm x / euclideanNorm y *
            (gegenbauerPolynomial (((n : ℝ) + 1) / 2) (k + 1)).eval
              (inner ℝ ((𝔢).symm x) ((𝔢).symm y) / (euclideanNorm x * euclideanNorm y))) •
            CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) y) := by
  obtain ⟨a, ha, ξ, rfl⟩ := exists_eq_smul_unitSphere hx
  obtain ⟨b, hb, η, rfl⟩ := exists_eq_smul_unitSphere hy
  have hξ1 : ‖(ξ : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_unitSphere_iff.1 ξ.2
  have hη1 : ‖(η : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_unitSphere_iff.1 η.2
  have hη0 : (η : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h => by simp [h] at hη1
  have hbη : b • (η : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := smul_ne_zero hb.ne' hη0
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hηη : CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 η) *
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 η) = -1 :=
    ι_mul_ι_self_of_unit (sum_sq_of_mem_unitSphere η.2)
  have hν : (((n + 1 : ℕ) : ℝ) - 2) / 2 + 1 = ((n : ℝ) + 1) / 2 := by push_cast; ring
  have hK := sphericalMonogenicKernel_succ_eq_gegenbauer_half (n := n + 1) (by omega) k ξ η
  rw [hν] at hK
  have hrp : b ^ (-(((k + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) - 1)) = (b ^ (n + (k + 1)))⁻¹ := by
    rw [show -(((k + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) - 1) = -((n + (k + 1) : ℕ) : ℝ) by
      push_cast; ring, Real.rpow_neg hb.le, Real.rpow_natCast]
  have hch : k + 1 + n - 1 = k + n := by omega
  simp only [ContinuousLinearEquiv.symm_apply_apply, euclideanNorm_euclideanSpaceEquiv, norm_smul,
    Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le, hξ1, hη1, mul_one, real_inner_smul_left,
    real_inner_smul_right]
  rw [cauchyKernelK, outerKernel, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearEquiv.symm_apply_apply, laurentKernel_smul (by omega) hbη,
    laurentKernel_smul_right (by omega) hη0 hb, laurentKernel_eq_smul_sphericalMonogenicKernel_mul
      (by omega), hK, hrp, hch, euclideanNorm_euclideanSpaceEquiv, norm_smul,
    Real.norm_of_nonneg hb.le, hη1, mul_one]
  simp only [map_smul, LinearEquiv.symm_apply_apply,
    add_mul, smul_mul_assoc, mul_assoc, hηη, one_mul, mul_neg, mul_one, smul_neg]
  rw [show b * (a * inner ℝ (ξ : EuclideanSpace ℝ (Fin (n + 1))) η) / (a * b) =
    inner ℝ (ξ : EuclideanSpace ℝ (Fin (n + 1))) η by field_simp]
  match_scalars <;> field_simp <;> ring

end KernelK

end CliffordAnalysis
