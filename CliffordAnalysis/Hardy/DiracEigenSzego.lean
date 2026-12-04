/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenBessel
public import CliffordAnalysis.Spherical.MonogenicBasisKernel
public import Mathlib.Analysis.PSeries

/-!
# The reproducing kernel `K_λ` of `H²_λ(B_m(1))`

[BDSVA, §5 (i), pp. 7–8], for real `λ` (written `μ`): the explicit reproducing kernel of the Hardy
module `H²_λ(B_m(1))` of eigenfunctions of the Dirac operator (`IsDiracEigenHardy`,
`Hardy/DiracEigenHardy.lean`), and a counterexample to the paper's proof of condition (M2).

With the expansion `f = ∑_k [α_k − x β_k] P_k` of `Hardy/DiracEigenBessel.lean`,
`u_k(r) = r^k α_k(r²)`, `v_k(r) = −r^{k+1} β_k(r²)` and `D_k = u_k(1)² + v_k(1)²`
(`diracEigenSzegoDenom`, `> 0`), the boundary value `F` of `f` has `P(k) F = u_k(1) P_k|_S`,
`Q(k) F = v_k(1) (x P_k)|_S` (`projection_boundary_of_expansion`), so
`D_k P_k|_S = P(k)(u_k(1) F − v_k(1) ω F)` and, by the integral form of `P(k)` with the kernel
`K_k(ω, η) = 2^{−m} ∑ᵢ Yᵢ(ω) \overline{Yᵢ(η)}` of `M_k` (`Spherical/MonogenicBasisKernel.lean`,
every `m ≥ 2`; for `m ≥ 3` it is the Gegenbauer kernel,
`monogenicBasisKernel_eq_sphericalMonogenicKernel`),
`D_k P_k(ω) = ∫ K_k(ω, η) (u_k(1) − v_k(1) η) F(η) dσ(η)` (`smul_sphereRestrict_eq_sphereIntegral`).

## Main results

* `diracEigenSzegoKernel` — **the kernel** `K_λ(rω′, η) = ∑_k \overline{T_k}`,
  `T_k = D_k⁻¹ (u_k(r) + v_k(r) ω′) K_k(ω′, η) (u_k(1) − v_k(1) η)` (`diracEigenSzegoTerm`); for
  `λ > 0`, `m ≥ 3`, this is the paper's
  `r^{1−m/2} ∑_k [J_ν(λ) − ω J_{ν+1}(λ)] (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))
  [J_ν(λr) + ω′ J_{ν+1}(λr)] / (J_ν(λ)² + J_{ν+1}(λ)²)` divided by `A_{m−1}`
  (`hasSum_diracEigenSzegoBesselTerm`, `exists_diracEigenSzegoKernel_besselJ`).
* `hasSum_diracEigenSzegoKernel`, `exists_summable_bound_diracEigenSzegoTerm` — the series converges
  for `0 ≤ r < 1`, absolutely and uniformly on `S × S`.
* `IsDiracEigenHardy.eq_sphereIntegral_diracEigenSzegoKernel` — **the reproducing property**
  `f(rω′) = ∫ \overline{K_λ(rω′, η)} F(η) dσ(η)`.
* `exists_isDiracEigenHardy_tendsto_diracEigenSzegoKernel` — **`K_λ` belongs to `H²_λ`**, in its
  second variable: `η ↦ K_λ(x, η)` is the boundary value of an element of `H²_λ`.
* `tendsto_diracEigenSzegoKernel_zero`, `tendsto_diracEigenSzegoKernel_szego`,
  `tendsto_diracEigenSzegoKernel_series` — **`λ → 0`**: `K_λ → K_0` (dominated convergence, the
  terms being bounded uniformly for `|λ| ≤ 1`), and `K_0` is the Szegő kernel
  `(1 + η x)/(A_{m−1} |η − x|^m)` (`diracEigenSzegoKernel_zero`, `m ≥ 3`).
* `exists_isDiracEigenHardy_not_summable` — **the paper's argument for (M2) is false**: for real
  `λ ≠ 0` there is `f ∈ H²_λ` whose coefficients have `∑_k D_k ‖P_k‖² < ∞` but `∑_k ‖P_k‖² = ∞`,
  in our normalization and in the paper's.

## Departures

`λ` is real (the paper's `λ ∈ ℂ₀`, see `Hardy/DiracEigenBessel.lean`).  The kernel results hold
for `m ≥ 2`; only the Gegenbauer and closed (Szegő) forms need `m ≥ 3`, where the library's closed
form of `K_k` lives.  The sphere measure is `σ`, not normalized: the paper's
`(1/A_{m−1}) ∫ … dS` puts `A_{m−1} = σ(S^{m−1})` into its kernel, `K_λ^{paper} = A_{m−1} K_λ`.
"`K_λ` belongs to `H²_λ`" is read in the second variable: as a function of `x`, `K_λ(·, η)` is not
in `H²_λ` (at `λ = 0` it is the Szegő kernel, whose boundary values are not square integrable).
Our normalization defines the kernel at `λ = 0` too, and the limit `λ → 0` is proved as a
limit.  The paper's (M2) argument, `|J_μ(λ)| > 1` for large `Im λ`, does
not apply to real `λ`, and fails in general since `J_μ(λ) → 0` as `μ → ∞`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The boundary values of the modes -/

/-- `D_k = u_k(1)² + v_k(1)² = α_k(1)² + β_k(1)²`, the denominator of the kernel; for `λ > 0` it
is `2^{m−2} (2/λ)^{2k} (J_{ν_k}(λ)² + J_{ν_k+1}(λ)²)`. -/
def diracEigenSzegoDenom (n : ℕ) (μ : ℝ) (k : ℕ) : ℝ :=
  modeRadialU n μ k 1 ^ 2 + modeRadialV n μ k 1 ^ 2

theorem diracEigenSzegoDenom_pos (μ : ℝ) (k : ℕ) : 0 < diracEigenSzegoDenom n μ k :=
  lt_of_le_of_ne (by unfold diracEigenSzegoDenom; positivity)
    (modeRadial_sq_add_sq_ne_zero μ k one_ne_zero).symm

/-- **The degree-`k` pieces of the boundary value**: for `f ∈ H²_λ` with expansion `P_k`
(`exists_diracEigenMode_expansion`) and boundary value `F`, `P(k) F = u_k(1) P_k|_S` and
`Q(k) F = v_k(1) (x P_k)|_S`. -/
theorem projection_boundary_of_expansion {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {F : CliffordSphereL2 (n + 1)} (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F))
    {P : ℕ → CliffordPolynomial (n + 1)}
    (hproj : ∀ k, ∀ R ∈ Ioo (0 : ℝ) 1,
      sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
          modeRadialU n μ k R • sphereRestrictL2 (n + 1) (P k) ∧
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
          modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition (P k))) (k : ℕ) :
    sphericalMonogenicProjection (n + 1) k F =
        modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (P k) ∧
      sphericalMonogenicPositionProjection (n + 1) k F =
        modeRadialV n μ k 1 • sphereRestrictL2 (n + 1) (polynomialPosition (P k)) := by
  have hev : ∀ᶠ R in 𝓝[<] (1 : ℝ), R ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  constructor
  · have h1 := ((sphericalMonogenicProjection (n + 1) k).continuous.tendsto F).comp hF
    have h2 : Tendsto (fun R => modeRadialU n μ k R • sphereRestrictL2 (n + 1) (P k)) (𝓝[<] 1)
        (𝓝 (modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (P k))) :=
      (((continuous_modeRadialU μ k).tendsto 1).mono_left nhdsWithin_le_nhds).smul_const _
    exact tendsto_nhds_unique (h1.congr' (hev.mono fun R hR => (hproj k R hR).1)) h2
  · have h1 := ((sphericalMonogenicPositionProjection (n + 1) k).continuous.tendsto F).comp hF
    have h2 : Tendsto (fun R => modeRadialV n μ k R •
        sphereRestrictL2 (n + 1) (polynomialPosition (P k))) (𝓝[<] 1)
        (𝓝 (modeRadialV n μ k 1 • sphereRestrictL2 (n + 1) (polynomialPosition (P k)))) :=
      (((continuous_modeRadialV μ k).tendsto 1).mono_left nhdsWithin_le_nhds).smul_const _
    exact tendsto_nhds_unique (h1.congr' (hev.mono fun R hR => (hproj k R hR).2)) h2

/-- `P(k)(Ω F) = Ω Q(k) F`. -/
theorem sphericalMonogenicProjection_spherePositionL2 {N : ℕ} (k : ℕ) (F : CliffordSphereL2 N) :
    sphericalMonogenicProjection N k (spherePositionL2 N F) =
      spherePositionL2 N (sphericalMonogenicPositionProjection N k F) := by
  rw [sphericalMonogenicPositionProjection_eq_neg, map_neg, spherePositionL2_spherePositionL2,
    neg_neg]

/-- **The coefficients from the boundary value**: `D_k P_k|_S = P(k)(u_k(1) F − v_k(1) Ω F)`. -/
theorem sphericalMonogenicProjection_boundary_eq {μ : ℝ} {F : CliffordSphereL2 (n + 1)} {k : ℕ}
    {Pk : CliffordPolynomial (n + 1)}
    (h1 : sphericalMonogenicProjection (n + 1) k F =
      modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) Pk)
    (h2 : sphericalMonogenicPositionProjection (n + 1) k F =
      modeRadialV n μ k 1 • sphereRestrictL2 (n + 1) (polynomialPosition Pk)) :
    sphericalMonogenicProjection (n + 1) k
        (modeRadialU n μ k 1 • F - modeRadialV n μ k 1 • spherePositionL2 (n + 1) F) =
      diracEigenSzegoDenom n μ k • sphereRestrictL2 (n + 1) Pk := by
  rw [map_sub, map_smul, map_smul, sphericalMonogenicProjection_spherePositionL2, h1, h2,
    (spherePositionL2 (n + 1)).map_smul, ← spherePositionL2_sphereRestrictL2,
    spherePositionL2_spherePositionL2, diracEigenSzegoDenom]
  module

/-- The class `u F − v Ω F`, read as a function: `(u − v η) F(η)` almost everywhere. -/
theorem sphereL2Clifford_sub_spherePositionL2_ae_eq {N : ℕ} (u v : ℝ) (F : CliffordSphereL2 N) :
    sphereL2Clifford (u • F - v • spherePositionL2 N F) =ᵐ[sphereMeasure N] fun η =>
      (u • (1 : EuclideanCliffordAlgebra N) - v • CliffordAlgebra.ι (euclideanQuadraticForm N)
        (euclideanSpaceEquiv N (η : EuclideanSpace ℝ (Fin N)))) * sphereL2Clifford F η := by
  filter_upwards [Lp.coeFn_sub (u • F) (v • spherePositionL2 N F), Lp.coeFn_smul u F,
    Lp.coeFn_smul v (spherePositionL2 N F), sphereL2Clifford_spherePositionL2_ae_eq F]
    with η h1 h2 h3 h4
  simp only [sphereL2Clifford] at h4 ⊢
  rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, Pi.smul_apply, map_sub, map_smul, map_smul, h4,
    sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul]

/-- **The coefficient polynomials as integrals of the boundary value**:
`D_k P_k(ω) = ∫ K_k(ω, η) (u_k(1) − v_k(1) η) F(η) dσ(η)`, `K_k` the reproducing kernel of
`M_k` (`monogenicBasisKernel`, `sphericalMonogenicProjection_eq_sphereRestrictL2`). -/
theorem smul_sphereRestrict_eq_sphereIntegral {μ : ℝ} {F : CliffordSphereL2 (n + 1)}
    {k : ℕ} {Pk : CliffordPolynomial (n + 1)}
    (h1 : sphericalMonogenicProjection (n + 1) k F =
      modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) Pk)
    (h2 : sphericalMonogenicPositionProjection (n + 1) k F =
      modeRadialV n μ k 1 • sphereRestrictL2 (n + 1) (polynomialPosition Pk))
    (ω : unitSphere (n + 1)) :
    diracEigenSzegoDenom n μ k • sphereRestrict (n + 1) Pk ω =
      sphereIntegral fun η => monogenicBasisKernel (n + 1) k ω η *
        ((modeRadialU n μ k 1 • (1 : EuclideanCliffordAlgebra (n + 1)) -
          modeRadialV n μ k 1 • ι₁ (𝔢 η)) * sphereL2Clifford F η) := by
  have hG := sphericalMonogenicProjection_boundary_eq h1 h2
  rw [sphericalMonogenicProjection_eq_sphereRestrictL2,
    ← (sphereRestrictL2 (n + 1)).map_smul] at hG
  have h3 := congrFun (sphereRestrict_eq_of_sphereRestrictL2_eq hG) ω
  rw [sphereRestrict_monogenicBasisKernelPolyL2, map_smul, Pi.smul_apply] at h3
  rw [← h3]
  refine sphereIntegral_congr_ae ?_
  filter_upwards [sphereL2Clifford_sub_spherePositionL2_ae_eq (modeRadialU n μ k 1)
    (modeRadialV n μ k 1) F] with η h
  rw [h]

/-! ## The kernel -/

/-- **A polynomial bound for the monogenic kernels**, `m = n + 1 ≥ 2`:
`|K_k(ω, η)| ≤ A (k + 1)^{2n+2}`, from `dim_ℝ M_k = 2^m (n + k − 1)!/(k! (n − 1)!)` and
`dim H_k ≤ (k + 1)^m` (`norm_coord_monogenicBasisKernel_le`). -/
theorem exists_norm_monogenicBasisKernel_le_pow (hn : 1 ≤ n) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (k : ℕ) (w η : unitSphere (n + 1)),
      ‖𝔈 (monogenicBasisKernel (n + 1) k w η)‖ ≤ A * ((k : ℝ) + 1) ^ (2 * n + 2) := by
  set σ := (sphereMeasure (n + 1)).real Set.univ
  have hσ : 0 ≤ σ := ENNReal.toReal_nonneg
  set C := ‖cliffordMulCoord (n + 1)‖ * ‖cliffordCoordinateMap (n := n + 1) cliffordConj‖
  have hC : 0 ≤ C := by positivity
  refine ⟨C * ((n : ℝ) ^ n * σ⁻¹), by positivity, fun k w η => ?_⟩
  refine (norm_coord_monogenicBasisKernel_le k w η).trans ?_
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hd : (Module.finrank ℝ (sphericalMonogenicL2 (n + 1) k) : ℝ) ≤
      2 ^ (n + 1) * ((n : ℝ) * ((k : ℝ) + 1)) ^ n := by
    have h1 : Module.finrank ℝ (sphericalMonogenicL2 (n + 1) k) ≤
        Module.finrank ℝ (HomogeneousMonogenicPolynomial (n + 1) k) :=
      Submodule.finrank_map_le _ _
    rw [finrank_homogeneousMonogenic_closedForm (by omega),
      show n + 1 + k - 2 = n + k - 1 by omega] at h1
    have h2 : (Module.finrank ℝ (sphericalMonogenicL2 (n + 1) k) : ℝ) ≤
        2 ^ (n + 1) * ((n + k - 1).choose k : ℝ) := by exact_mod_cast h1
    exact h2.trans (mul_le_mul_of_nonneg_left (choose_le_mul_succ_pow hn k) (by positivity))
  have hS : sphericalHarmonicSupConst (n + 1) k ^ 2 ≤ σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1) := by
    rw [sphericalHarmonicSupConst, Real.sq_sqrt (by positivity), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hσ)
    exact_mod_cast finrank_sphericalHarmonicLp_le (n := n + 1) (by omega) k
  have hS0 : 0 ≤ sphericalHarmonicSupConst (n + 1) k ^ 2 := sq_nonneg _
  calc ((2 : ℝ) ^ (n + 1))⁻¹ * ((Module.finrank ℝ (sphericalMonogenicL2 (n + 1) k) : ℝ) *
        (C * sphericalHarmonicSupConst (n + 1) k ^ 2))
      ≤ ((2 : ℝ) ^ (n + 1))⁻¹ * ((2 ^ (n + 1) * ((n : ℝ) * ((k : ℝ) + 1)) ^ n) *
        (C * (σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1)))) := by gcongr
    _ = C * ((n : ℝ) ^ n * σ⁻¹) * (((k : ℝ) + 1) ^ n * ((k : ℝ) + 1) ^ (n + 1)) := by
        rw [mul_pow]; field_simp
    _ ≤ C * ((n : ℝ) ^ n * σ⁻¹) * ((k : ℝ) + 1) ^ (2 * n + 2) := by
        rw [← pow_add]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk1 (by omega)) (by positivity)

/-- The degree-`k` term of `\overline{K_λ(rω′, η)}`:
`D_k⁻¹ (u_k(r) + v_k(r) ω′) K_k(ω′, η) (u_k(1) − v_k(1) η)`, `u_k(r) = r^k α_k(r²)`,
`v_k(r) = −r^{k+1} β_k(r²)`. -/
def diracEigenSzegoTerm (μ : ℝ) (k : ℕ) (r : ℝ) (w η : unitSphere (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  (diracEigenSzegoDenom n μ k)⁻¹ • ((modeRadialU n μ k r • (1 : EuclideanCliffordAlgebra (n + 1))
    + modeRadialV n μ k r • ι₁ (𝔢 w)) * monogenicBasisKernel (n + 1) k w η *
      (modeRadialU n μ k 1 • (1 : EuclideanCliffordAlgebra (n + 1)) -
        modeRadialV n μ k 1 • ι₁ (𝔢 η)))

/-- **The reproducing kernel of `H²_λ(B_m(1))`** [BDSVA, §5 (i), p. 8]:
`K_λ(rω′, η) = ∑_k D_k⁻¹ (u_k(1) + v_k(1) η) \overline{K_k(ω′, η)} (u_k(r) − v_k(r) ω′)`,
the conjugate of `∑_k diracEigenSzegoTerm`; in the paper's notation, for `λ > 0`,
`A_{m−1} K_λ(rω′, ω) = r^{1−m/2} ∑_k [J_ν(λ) − ω J_{ν+1}(λ)] (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))
[J_ν(λr) + ω′ J_{ν+1}(λr)] / (J_ν(λ)² + J_{ν+1}(λ)²)`. -/
def diracEigenSzegoKernel (μ r : ℝ) (w η : unitSphere (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  (𝔈).symm (∑' k, 𝔈 (cliffordConj (diracEigenSzegoTerm μ k r w η)))

/-- `‖a • 1 + b ω‖ ≤ (|a| + C |b|) ‖1‖` in coordinates. -/
theorem norm_coord_smul_one_add_le {C : ℝ}
    (hC : ∀ (u : unitSphere (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)),
      ‖𝔈 (ι₁ (𝔢 u) * a)‖ ≤ C * ‖𝔈 a‖) (a b : ℝ) (u : unitSphere (n + 1)) :
    ‖𝔈 (a • (1 : EuclideanCliffordAlgebra (n + 1)) + b • ι₁ (𝔢 u))‖ ≤
      (|a| + C * |b|) * ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖ := by
  have h := hC u 1
  rw [mul_one] at h
  rw [map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
  have := abs_nonneg b
  nlinarith [norm_nonneg (𝔈 (ι₁ (𝔢 u)))]

/-- The pointwise bound of a term of the kernel, in coordinates. -/
theorem norm_coord_diracEigenSzegoTerm_le {C A : ℝ} (hC0 : 0 ≤ C) (hA0 : 0 ≤ A)
    (hC : ∀ (u : unitSphere (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)),
      ‖𝔈 (ι₁ (𝔢 u) * a)‖ ≤ C * ‖𝔈 a‖)
    (hA : ∀ (k : ℕ) (w η : unitSphere (n + 1)),
      ‖𝔈 (monogenicBasisKernel (n + 1) k w η)‖ ≤ A * ((k : ℝ) + 1) ^ (2 * n + 2))
    (μ : ℝ) (k : ℕ) (r : ℝ) (w η : unitSphere (n + 1)) :
    ‖𝔈 (diracEigenSzegoTerm μ k r w η)‖ ≤ (diracEigenSzegoDenom n μ k)⁻¹ *
      (‖cliffordMulCoord (n + 1)‖ * (‖cliffordMulCoord (n + 1)‖ *
        ((|modeRadialU n μ k r| + C * |modeRadialV n μ k r|) *
          ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖) * (A * ((k : ℝ) + 1) ^ (2 * n + 2))) *
        ((|modeRadialU n μ k 1| + C * |modeRadialV n μ k 1|) *
          ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖)) := by
  set CM := ‖cliffordMulCoord (n + 1)‖
  set E1 := ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖
  have hX1 := norm_coord_smul_one_add_le hC (modeRadialU n μ k r) (modeRadialV n μ k r) w
  have hX2 := norm_coord_smul_one_add_le hC (modeRadialU n μ k 1) (-modeRadialV n μ k 1) η
  rw [abs_neg, neg_smul, ← sub_eq_add_neg] at hX2
  have hK := hA k w η
  have hD0 := inv_nonneg.2 (diracEigenSzegoDenom_pos (n := n) μ k).le
  rw [diracEigenSzegoTerm, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hD0]
  refine mul_le_mul_of_nonneg_left ?_ hD0
  refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
  have h1 := norm_euclideanCliffordCoordinateEquiv_mul_le (n := n + 1)
    (modeRadialU n μ k r • (1 : EuclideanCliffordAlgebra (n + 1)) +
      modeRadialV n μ k r • ι₁ (𝔢 w))
    (monogenicBasisKernel (n + 1) k w η)
  have hCM : 0 ≤ CM := norm_nonneg (cliffordMulCoord (n + 1))
  have hE1 : 0 ≤ E1 := norm_nonneg _
  have hX0 : 0 ≤ (|modeRadialU n μ k r| + C * |modeRadialV n μ k r|) * E1 := by positivity
  have h2 := h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hX1 hCM) hK (norm_nonneg _)
    (mul_nonneg hCM hX0))
  exact mul_le_mul (mul_le_mul_of_nonneg_left h2 hCM) hX2 (norm_nonneg _)
    (mul_nonneg hCM (mul_nonneg (mul_nonneg hCM hX0) (by positivity)))

/-- **A summable bound for the terms of the kernel**, `0 ≤ r < 1`, `m ≥ 2`: uniformly in
`ω′, η`, `|D_k⁻¹ (u_k(r) + v_k(r) ω′) K_k(ω′, η) (u_k(1) − v_k(1) η)| ≤ b_k` with
`b_k = O(r^k (k + 1)^{2n+2})`: for `k` large, `D_k ≥ u_k(1)² ≥ 1/(4Γ²)` while
`|u_k|, |v_k| = O(r^k/Γ)` (`exists_eigenRadial_bound`), `Γ = Γ(ν_k + 1)`. -/
theorem exists_summable_bound_diracEigenSzegoTerm (hn : 1 ≤ n) (μ : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : ∃ b : ℕ → ℝ, Summable b ∧
      ∀ k (w η : unitSphere (n + 1)), ‖𝔈 (diracEigenSzegoTerm μ k r w η)‖ ≤ b k := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_ι_mul_le (n := n)
  obtain ⟨A, hA0, hA⟩ := exists_norm_monogenicBasisKernel_le_pow hn
  set CM := ‖cliffordMulCoord (n + 1)‖
  set E1 := ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖
  set b : ℕ → ℝ := fun k => (diracEigenSzegoDenom n μ k)⁻¹ * (CM * (CM *
    ((|modeRadialU n μ k r| + C * |modeRadialV n μ k r|) * E1) *
      (A * ((k : ℝ) + 1) ^ (2 * n + 2))) *
      ((|modeRadialU n μ k 1| + C * |modeRadialV n μ k 1|) * E1)) with hb
  refine ⟨b, ?_, fun k w η => ?_⟩
  · obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
    set c := 4 * (CM * (CM * ((3 / 2 + C * |μ|) * E1) * A) * ((3 / 2 + C * |μ|) * E1))
    refine Summable.of_norm_bounded_eventually
      ((summable_succ_pow_mul_pow (2 * n + 2) hr0 hr1).mul_left
      c) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k₀] with k hk
    obtain ⟨h1a, h1b, h1c⟩ := hk₀ k hk 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨-, hra, hrb⟩ := hk₀ k hk (r ^ 2) ⟨by positivity, by nlinarith⟩
    set G := Real.Gamma (besselOrder n k + 1)
    have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
    have hrk : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)
    have hu1 : G * |modeRadialU n μ k 1| ≤ 3 / 2 := by
      simpa [modeRadialU] using h1b
    have hv1 : G * |modeRadialV n μ k 1| ≤ |μ| := by
      simpa [modeRadialV] using h1c
    have hur : G * |modeRadialU n μ k r| ≤ 3 / 2 * r ^ k := by
      rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hr0, mul_left_comm]
      nlinarith [pow_nonneg hr0 k]
    have hvr : G * |modeRadialV n μ k r| ≤ |μ| * r ^ k := by
      rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hr0, mul_left_comm]
      nlinarith [pow_nonneg hr0 (k + 1), abs_nonneg μ]
    have hD : 1 / (4 * G ^ 2) ≤ diracEigenSzegoDenom n μ k := by
      have : 1 / 2 ≤ G * modeRadialU n μ k 1 := by simpa [modeRadialU] using h1a
      rw [diracEigenSzegoDenom, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg (modeRadialV n μ k 1)]
    have hDinv : (diracEigenSzegoDenom n μ k)⁻¹ ≤ 4 * G ^ 2 := by
      rw [inv_le_comm₀ (diracEigenSzegoDenom_pos μ k) (by positivity)]
      simpa [one_div] using hD
    set X := |modeRadialU n μ k r| + C * |modeRadialV n μ k r|
    set Y := |modeRadialU n μ k 1| + C * |modeRadialV n μ k 1|
    have hX : G * X ≤ (3 / 2 + C * |μ|) * r ^ k := by
      have := mul_le_mul_of_nonneg_left hvr hC0
      simp only [X]; nlinarith
    have hY : G * Y ≤ 3 / 2 + C * |μ| := by
      have := mul_le_mul_of_nonneg_left hv1 hC0
      simp only [Y]; nlinarith
    have hX0 : 0 ≤ X := by positivity
    have hY0 : 0 ≤ Y := by positivity
    set K := CM * CM * E1 * E1 * (A * ((k : ℝ) + 1) ^ (2 * n + 2))
    have hK0 : 0 ≤ K := by positivity
    have hbk : b k = (diracEigenSzegoDenom n μ k)⁻¹ * (K * (X * Y)) := by simp only [hb]; ring
    have hb0 : 0 ≤ b k := by
      rw [hbk]; exact mul_nonneg (inv_nonneg.2 (diracEigenSzegoDenom_pos μ k).le) (by positivity)
    rw [Real.norm_of_nonneg hb0, hbk]
    calc (diracEigenSzegoDenom n μ k)⁻¹ * (K * (X * Y)) ≤ 4 * G ^ 2 * (K * (X * Y)) :=
          mul_le_mul_of_nonneg_right hDinv (by positivity)
      _ = 4 * K * ((G * X) * (G * Y)) := by ring
      _ ≤ 4 * K * (((3 / 2 + C * |μ|) * r ^ k) * (3 / 2 + C * |μ|)) := by
          gcongr
      _ = c * (((k : ℝ) + 1) ^ (2 * n + 2) * r ^ k) := by simp only [c, K]; ring
  · exact norm_coord_diracEigenSzegoTerm_le hC0 hA0 hC hA μ k r w η

/-- **The series of the kernel converges** for `0 ≤ r < 1`, absolutely and uniformly in `ω′, η`,
`m ≥ 3`. -/
theorem hasSum_diracEigenSzegoKernel (hn : 1 ≤ n) (μ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w η : unitSphere (n + 1)) :
    HasSum (fun k => 𝔈 (cliffordConj (diracEigenSzegoTerm μ k r w η)))
      (𝔈 (diracEigenSzegoKernel μ r w η)) := by
  obtain ⟨b, hbs, hb⟩ := exists_summable_bound_diracEigenSzegoTerm hn μ hr0 hr1
  have hs : Summable fun k => 𝔈 (cliffordConj (diracEigenSzegoTerm μ k r w η)) :=
    Summable.of_norm_bounded (hbs.mul_left ‖cliffordConjCoord (n + 1)‖) fun k => by
      rw [← cliffordConjCoord_apply]
      exact ((cliffordConjCoord (n + 1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hb k w η) (norm_nonneg _))
  rw [diracEigenSzegoKernel, LinearEquiv.apply_symm_apply]
  exact hs.hasSum

/-- The conjugate kernel is the sum of the terms. -/
theorem hasSum_cliffordConj_diracEigenSzegoKernel (hn : 1 ≤ n) (μ : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (w η : unitSphere (n + 1)) :
    HasSum (fun k => 𝔈 (diracEigenSzegoTerm μ k r w η))
      (𝔈 (cliffordConj (diracEigenSzegoKernel μ r w η))) := by
  have h := (cliffordConjCoord (n + 1)).hasSum (hasSum_diracEigenSzegoKernel hn μ hr0 hr1 w η)
  simp only [cliffordConjCoord_apply, cliffordConj_cliffordConj] at h
  exact h

/-- The terms are continuous in `η`. -/
theorem continuous_diracEigenSzegoTerm (μ : ℝ) (k : ℕ) (r : ℝ)
    (w : unitSphere (n + 1)) :
    Continuous fun η => 𝔈 (diracEigenSzegoTerm μ k r w η) := by
  have hK := continuous_monogenicBasisKernel (N := n + 1) k w
  have hX : Continuous fun η : unitSphere (n + 1) => 𝔈 (modeRadialU n μ k 1 •
      (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k 1 • ι₁ (𝔢 η)) := by
    have hL : Continuous fun η : unitSphere (n + 1) => 𝔈 (ι₁ (𝔢 η)) :=
      (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ι₁ ∘ₗ (𝔢).toLinearMap)).continuous.comp
        continuous_subtype_val
    simp only [map_sub, map_smul]
    fun_prop
  have h1 := continuousOn_coord_mul (n := n) (s := univ) (continuousOn_const (c := 𝔈
    (modeRadialU n μ k r • (1 : EuclideanCliffordAlgebra (n + 1)) +
      modeRadialV n μ k r • ι₁ (𝔢 w)))) hK.continuousOn
  have h2 := continuousOn_coord_mul (n := n) (s := univ) h1 hX.continuousOn
  simp only [diracEigenSzegoTerm, map_smul]
  have h3 := continuousOn_univ.1 h2
  fun_prop

/-- **The mode at `rω′` as an integral of the boundary value**:
`[α_k − x β_k] P_k (rω′) =
∫ D_k⁻¹ (u_k(r) + v_k(r) ω′) K_k(ω′, η) (u_k(1) − v_k(1) η) F(η) dσ(η)`. -/
theorem diracEigenMode_eq_sphereIntegral {μ : ℝ} {F : CliffordSphereL2 (n + 1)}
    {k : ℕ} {Pk : CliffordPolynomial (n + 1)} (hPk : Pk ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (h1 : sphericalMonogenicProjection (n + 1) k F =
      modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) Pk)
    (h2 : sphericalMonogenicPositionProjection (n + 1) k F =
      modeRadialV n μ k 1 • sphereRestrictL2 (n + 1) (polynomialPosition Pk))
    (r : ℝ) (w : unitSphere (n + 1)) :
    diracEigenMode μ k Pk (r • 𝔢 w) =
      sphereIntegral fun η => diracEigenSzegoTerm μ k r w η * sphereL2Clifford F η := by
  have hP := smul_sphereRestrict_eq_sphereIntegral h1 h2 w
  set D := diracEigenSzegoDenom n μ k
  have hD : D ≠ 0 := (diracEigenSzegoDenom_pos μ k).ne'
  set c : EuclideanCliffordAlgebra (n + 1) := modeRadialU n μ k r •
    (1 : EuclideanCliffordAlgebra (n + 1)) + modeRadialV n μ k r • ι₁ (𝔢 w)
  set X : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun η =>
    modeRadialU n μ k 1 • (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k 1 • ι₁ (𝔢 η)
  have hXc : Continuous fun η => 𝔈 (X η) := by
    have hL : Continuous fun η : unitSphere (n + 1) => 𝔈 (ι₁ (𝔢 η)) :=
      (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ι₁ ∘ₗ (𝔢).toLinearMap)).continuous.comp
        continuous_subtype_val
    simp only [X, map_sub, map_smul]
    fun_prop
  have hK := continuous_monogenicBasisKernel (N := n + 1) k w
  have hint1 : Integrable (sphereCoordinates fun η => X η * sphereL2Clifford F η)
      (sphereMeasure (n + 1)) :=
    integrable_sphereCoordinates_mul_of_continuous hXc
      (integrable_sphereCoordinates_sphereL2Clifford F)
  have hint2 : Integrable (sphereCoordinates fun η => monogenicBasisKernel (n + 1) k w η *
      (X η * sphereL2Clifford F η)) (sphereMeasure (n + 1)) :=
    integrable_sphereCoordinates_mul_of_continuous hK hint1
  have hmode : diracEigenMode μ k Pk (r • 𝔢 w) = c * sphereRestrict (n + 1) Pk w := by
    rw [diracEigenMode_smul_apply μ ((mem_homogeneousMonogenicSubmodule _).1 hPk).1, add_mul,
      smul_mul_assoc, one_mul, smul_mul_assoc, sphereRestrict_apply, sphereRestrict_apply,
      cliffordPolynomialRealize_polynomialPosition]
    rfl
  have hPw : sphereRestrict (n + 1) Pk w = D⁻¹ • sphereIntegral fun η =>
      monogenicBasisKernel (n + 1) k w η * (X η * sphereL2Clifford F η) := by
    rw [← hP, smul_smul, inv_mul_cancel₀ hD, one_smul]
  rw [hmode, hPw, mul_smul_comm, ← smul_mul_assoc, ← sphereIntegral_mul_left _ hint2]
  congr 1
  funext η
  simp only [diracEigenSzegoTerm, smul_mul_assoc, mul_assoc]
  rfl

/-- **The reproducing property** [BDSVA, §5 (i), p. 8], `m ≥ 2`: for `f ∈ H²_λ(B_m(1))` with
boundary value `F` (the `L²(S^{m−1})` limit of the traces,
`IsDiracEigenHardy.exists_tendsto_hardySlice`),
`f(rω′) = ∫_{S^{m−1}} \overline{K_λ(rω′, η)} F(η) dσ(η)` for `0 ≤ r < 1`.  The paper's
normalization `(1/A_{m−1}) ∫ … dS` puts `A_{m−1}` into its kernel: `K_λ^{paper} = A_{m−1} K_λ`.
Each mode of the expansion (`exists_diracEigenMode_expansion`) is the integral of its term
(`diracEigenMode_eq_sphereIntegral`), and the terms are summable uniformly in `η`
(`exists_summable_bound_diracEigenSzegoTerm`). -/
theorem IsDiracEigenHardy.eq_sphereIntegral_diracEigenSzegoKernel (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenHardy μ f)
    {F : CliffordSphereL2 (n + 1)} (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) :
    f (r • 𝔢 w) = sphereIntegral fun η =>
      cliffordConj (diracEigenSzegoKernel μ r w η) * sphereL2Clifford F η := by
  obtain ⟨P, hP, hproj, -, hsum⟩ := exists_diracEigenMode_expansion (by omega) hf.1 hf.2.1
  have hb := projection_boundary_of_expansion hF hproj
  have hx : euclideanNormSq (r • 𝔢 w) < 1 := by
    rw [euclideanNormSq_smul_euclideanSpaceEquiv]; nlinarith
  have h1 := hsum _ hx
  simp only [fun k => diracEigenMode_eq_sphereIntegral (hP k) (hb k).1 (hb k).2 r w] at h1
  obtain ⟨b, hbs, hbb⟩ := exists_summable_bound_diracEigenSzegoTerm hn μ hr0 hr1
  have h2 := hasSum_sphereIntegral_mul_of_hasSum (n := n + 1)
    (a := fun k η => diracEigenSzegoTerm μ k r w η)
    (A := fun η => cliffordConj (diracEigenSzegoKernel μ r w η))
    (fun k => continuous_diracEigenSzegoTerm μ k r w) hbs (fun k η => hbb k w η)
    (fun η => hasSum_cliffordConj_diracEigenSzegoKernel hn μ hr0 hr1 w η)
    (integrable_sphereCoordinates_sphereL2Clifford F)
  exact (𝔈).injective (h1.unique h2)

/-! ## The limit `λ → 0`: the Szegő kernel -/

/-- **For `m ≥ 3` the basis kernel is the kernel of `Spherical/MonogenicKernel.lean`**, whose
closed form in Gegenbauer polynomials is `sphericalMonogenicKernel_succ_eq_gegenbauer_half`: both
integrate every `G ∈ L²` to the continuous representative of `P(k) G`, so their difference
`D(η)` integrates `\overline{D}` to `0`, and `∫ |D|² = 0`. -/
theorem monogenicBasisKernel_eq_sphericalMonogenicKernel (hn : 2 ≤ n) (k : ℕ)
    (w η : unitSphere (n + 1)) :
    monogenicBasisKernel (n + 1) k w η = sphericalMonogenicKernel (n + 1) k w η := by
  set D : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun η =>
    monogenicBasisKernel (n + 1) k w η - sphericalMonogenicKernel (n + 1) k w η
  have hDc : Continuous (sphereCoordinates D) := by
    have h1 := continuous_monogenicBasisKernel (N := n + 1) k w
    have h2 := continuous_euclideanCliffordCoordinateEquiv_sphericalMonogenicKernel
      (n := n + 1) (by omega) k w
    exact (h1.sub h2).congr fun η => by simp [D, sphereCoordinates_apply, map_sub]
  have hc : (2 * k + (n + 1 : ℕ) - 2 : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  -- both kernels represent `P(k)`
  have hrep : ∀ G : CliffordSphereL2 (n + 1), sphereIntegral (fun η => D η * sphereL2Clifford G η) =
      0 := fun G => by
    have h1 := sphericalMonogenicProjection_eq_sphereRestrictL2 (N := n + 1) k G
    rw [sphericalMonogenicProjection_eq_sphericalMonogenicKernelOp (by omega) hc,
      sphericalMonogenicKernelOp_apply] at h1
    have h2 := congrFun (sphereRestrict_eq_of_sphereRestrictL2_eq h1) w
    rw [sphereRestrict_sphericalMonogenicKernelPolyL2, sphereRestrict_monogenicBasisKernelPolyL2]
      at h2
    have hG := integrable_sphereCoordinates_sphereL2Clifford G
    have hi1 := integrable_sphereCoordinates_mul_of_continuous
      (continuous_monogenicBasisKernel (N := n + 1) k w) hG
    have hi2 := integrable_sphereCoordinates_mul_of_continuous
      (continuous_euclideanCliffordCoordinateEquiv_sphericalMonogenicKernel
        (n := n + 1) (by omega) k w) hG
    have e : (fun η => D η * sphereL2Clifford G η) = fun η =>
        monogenicBasisKernel (n + 1) k w η * sphereL2Clifford G η -
          sphericalMonogenicKernel (n + 1) k w η * sphereL2Clifford G η := by
      funext η; simp only [D, sub_mul]
    rw [e, sphereIntegral_sub hi1 hi2, ← h2, sub_self]
  -- test against `\overline{D}`
  have hcD : Continuous (sphereCoordinates fun η => cliffordConj (D η)) :=
    ((cliffordCoordinateMap cliffordConj).continuous.comp hDc).congr fun η => by
      simp [cliffordCoordinateMap_apply]
  have h0 := hrep (sphereContinuousL2 (n + 1) ⟨_, hcD⟩)
  have hae : (fun η => D η * sphereL2Clifford (sphereContinuousL2 (n + 1) ⟨_, hcD⟩) η) =ᵐ[
      sphereMeasure (n + 1)] fun η => D η * cliffordConj (D η) := by
    filter_upwards [sphereContinuousL2_ae_eq (n := n + 1) ⟨_, hcD⟩] with η h
    simp only [sphereL2Clifford, h]
    congr 1
    simp [cliffordEuclideanCoord, sphereCoordinates_apply]
  rw [sphereIntegral_congr_ae hae] at h0
  have hscal : sphereScalarInner D D = 0 := by
    have hint : Integrable (sphereCoordinates fun η => D η * cliffordConj (D η))
        (sphereMeasure (n + 1)) :=
      integrable_sphereCoordinates (continuous_sphereCoordinates_mul hDc hcD)
    have := linearFunctional_sphereIntegral (cliffordScalarCoord (n + 1)) hint
    rw [h0, map_zero] at this
    rw [sphereScalarInner, this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    exact cliffordScalarCoord_mul_comm _ _
  have hD0 := (sphereScalarInner_self_eq_zero_iff hDc).1 hscal
  exact sub_eq_zero.1 (congrFun hD0 η)

/-- At `λ = 0` the terms are `r^k K_k(ω′, η)`. -/
theorem diracEigenSzegoTerm_zero (k : ℕ) (r : ℝ) (w η : unitSphere (n + 1)) :
    diracEigenSzegoTerm 0 k r w η = r ^ k • monogenicBasisKernel (n + 1) k w η := by
  have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by
    linarith [neg_one_lt_besselOrder n k])
  have hA : ∀ s, eigenRadialA n 0 k s = (Real.Gamma (besselOrder n k + 1))⁻¹ := fun s => by
    simp [eigenRadialA, normalizedBessel_zero (neg_one_lt_besselOrder n k)]
  have hB : ∀ s, eigenRadialB n 0 k s = 0 := fun s => by simp [eigenRadialB]
  simp only [diracEigenSzegoTerm, diracEigenSzegoDenom, modeRadialU, modeRadialV, hA, hB,
    mul_zero, neg_zero, zero_smul, add_zero, sub_zero, one_pow, one_mul, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, smul_smul]
  congr 1
  field_simp
  ring

/-- **The formal limit `λ → 0`** [BDSVA, §5 (i), p. 8]: at `λ = 0`, `K_λ` is the Szegő kernel of
the ball, `K_0(rω′, η) = (1 + η x)/(A_{m−1} |η − x|^m)`, `x = rω′`, `m ≥ 3` — the conjugate of
the Cauchy kernel expansion `∑_k r^k K_k(ω′, η)` (`hasSum_pow_smul_sphericalMonogenicKernel`). -/
theorem diracEigenSzegoKernel_zero (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w η : unitSphere (n + 1)) :
    diracEigenSzegoKernel 0 r w η =
      ((sphereMeasure (n + 1)).real univ * ‖r • (w : EuclideanSpace ℝ (Fin (n + 1))) - η‖ ^
        (n + 1))⁻¹ • ((1 : EuclideanCliffordAlgebra (n + 1)) + r • (ι₁ (𝔢 η) * ι₁ (𝔢 w))) := by
  have h := hasSum_pow_smul_sphericalMonogenicKernel (n := n + 1) (by omega) w η
    (r := r) (by rw [abs_of_nonneg hr0]; exact hr1)
  have h2 := (cliffordConjCoord (n + 1)).hasSum h
  simp only [cliffordConjCoord_apply] at h2
  have e : (fun k => 𝔈 (cliffordConj (diracEigenSzegoTerm 0 k r w η))) =
      fun k => 𝔈 (cliffordConj (r ^ k • sphericalMonogenicKernel (n + 1) k w η)) :=
    funext fun k => by
      rw [diracEigenSzegoTerm_zero, monogenicBasisKernel_eq_sphericalMonogenicKernel hn]
  rw [diracEigenSzegoKernel, e, h2.tsum_eq, LinearEquiv.symm_apply_apply]
  simp only [map_smul, map_add, cliffordConj_one, cliffordConj_mul, cliffordConj_ι, neg_mul_neg]

/-! ## The limit `λ → 0` as a limit -/

/-- For `|λ| ≤ 1` the bounds of `exists_eigenRadial_bound` hold for every `k`, `m ≥ 2`. -/
theorem eigenRadial_bound_of_abs_le_one (hn : 1 ≤ n) {μ : ℝ} (hμ : |μ| ≤ 1) (k : ℕ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ Real.Gamma (besselOrder n k + 1) * eigenRadialA n μ k s ∧
      Real.Gamma (besselOrder n k + 1) * |eigenRadialA n μ k s| ≤ 3 / 2 ∧
      Real.Gamma (besselOrder n k + 1) * |eigenRadialB n μ k s| ≤ |μ| := by
  have hν0 : 0 ≤ besselOrder n k := by
    unfold besselOrder
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith [abs_nonneg μ, sq_abs μ]
  have ht : |μ ^ 2 * s| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg μ) hs.1)]
    nlinarith [hs.1, hs.2, sq_nonneg μ]
  have hA := abs_gamma_mul_normalizedBessel_sub_one_le_half (neg_one_lt_besselOrder n k)
    (t := μ ^ 2 * s) (by linarith)
  have hB := abs_gamma_mul_normalizedBessel_sub_one_le_half (neg_one_lt_besselOrder_add_one n k)
    (t := μ ^ 2 * s) (by linarith)
  have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by linarith)
  have hG2 : Real.Gamma (besselOrder n k + 1 + 1) =
      (besselOrder n k + 1) * Real.Gamma (besselOrder n k + 1) :=
    Real.Gamma_add_one (by linarith)
  simp only [eigenRadialA, eigenRadialB]
  rw [abs_le] at hA hB
  refine ⟨by linarith, ?_, ?_⟩
  · rw [← abs_of_pos hG, ← abs_mul, abs_le]
    constructor <;> linarith
  · rw [abs_mul, abs_div, abs_two, ← mul_assoc, mul_comm (Real.Gamma _), mul_assoc,
      mul_comm (|μ| / 2)]
    have h1 : Real.Gamma (besselOrder n k + 1) *
        |normalizedBessel (besselOrder n k + 1) (μ ^ 2 * s)| ≤ 3 / 2 := by
      have h2 : Real.Gamma (besselOrder n k + 1 + 1) *
          |normalizedBessel (besselOrder n k + 1) (μ ^ 2 * s)| ≤ 3 / 2 := by
        rw [← abs_of_pos (Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 + 1 by linarith)),
          ← abs_mul, abs_le]
        constructor <;> linarith
      rw [hG2, mul_assoc] at h2
      have h3 := le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ Real.Gamma (besselOrder n k + 1)
        * |normalizedBessel (besselOrder n k + 1) (μ ^ 2 * s)|) (show 1 ≤ besselOrder n k + 1 by
          linarith)
      linarith
    have := abs_nonneg μ
    nlinarith

/-- **A bound for the terms uniform in `|λ| ≤ 1`**:
`|T_k| ≤ c (k + 1)^{2n+2} r^k` for all `k`, `0 ≤ r ≤ 1`, `|λ| ≤ 1`, `m ≥ 2`. -/
theorem exists_bound_diracEigenSzegoTerm_of_abs_le_one (hn : 1 ≤ n) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ μ : ℝ, |μ| ≤ 1 → ∀ r ∈ Icc (0 : ℝ) 1, ∀ k (w η : unitSphere (n + 1)),
      ‖𝔈 (diracEigenSzegoTerm μ k r w η)‖ ≤ c * (((k : ℝ) + 1) ^ (2 * n + 2) * r ^ k) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_ι_mul_le (n := n)
  obtain ⟨A, hA0, hA⟩ := exists_norm_monogenicBasisKernel_le_pow hn
  set CM := ‖cliffordMulCoord (n + 1)‖
  set E1 := ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖
  have hCM : 0 ≤ CM := norm_nonneg (cliffordMulCoord (n + 1))
  have hE1 : 0 ≤ E1 := norm_nonneg _
  set c := 4 * (CM * (CM * ((3 / 2 + C) * E1) * A) * ((3 / 2 + C) * E1))
  refine ⟨c, by positivity, fun μ hμ r hr k w η => ?_⟩
  refine (norm_coord_diracEigenSzegoTerm_le hC0 hA0 hC hA μ k r w η).trans ?_
  obtain ⟨h1a, h1b, h1c⟩ := eigenRadial_bound_of_abs_le_one hn hμ k (s := 1)
    ⟨zero_le_one, le_rfl⟩
  obtain ⟨-, hra, hrb⟩ := eigenRadial_bound_of_abs_le_one hn hμ k (s := r ^ 2)
    ⟨by positivity, by nlinarith [hr.1, hr.2]⟩
  set G := Real.Gamma (besselOrder n k + 1)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  have hr0 := hr.1
  have hrk : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr.2 (by omega)
  have hv1 : G * |modeRadialV n μ k 1| ≤ |μ| := by simpa [modeRadialV] using h1c
  have hur : G * |modeRadialU n μ k r| ≤ 3 / 2 * r ^ k := by
    rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hr0, mul_left_comm]
    nlinarith [pow_nonneg hr0 k]
  have hvr : G * |modeRadialV n μ k r| ≤ |μ| * r ^ k := by
    rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hr0, mul_left_comm]
    nlinarith [pow_nonneg hr0 (k + 1), abs_nonneg μ]
  have hu1 : G * |modeRadialU n μ k 1| ≤ 3 / 2 := by simpa [modeRadialU] using h1b
  have hD : 1 / (4 * G ^ 2) ≤ diracEigenSzegoDenom n μ k := by
    have : 1 / 2 ≤ G * modeRadialU n μ k 1 := by simpa [modeRadialU] using h1a
    rw [diracEigenSzegoDenom, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (modeRadialV n μ k 1)]
  have hDinv : (diracEigenSzegoDenom n μ k)⁻¹ ≤ 4 * G ^ 2 := by
    rw [inv_le_comm₀ (diracEigenSzegoDenom_pos μ k) (by positivity)]
    simpa [one_div] using hD
  set X := |modeRadialU n μ k r| + C * |modeRadialV n μ k r|
  set Y := |modeRadialU n μ k 1| + C * |modeRadialV n μ k 1|
  have hX : G * X ≤ (3 / 2 + C) * r ^ k := by
    have h := mul_le_mul_of_nonneg_left hvr hC0
    have h' : C * (|μ| * r ^ k) ≤ C * r ^ k :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (pow_nonneg hr0 k) hμ) hC0
    simp only [X]; nlinarith
  have hY : G * Y ≤ 3 / 2 + C := by
    have h := mul_le_mul_of_nonneg_left hv1 hC0
    have h' : C * |μ| ≤ C := mul_le_of_le_one_right hC0 hμ
    simp only [Y]; nlinarith
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  set K := CM * CM * E1 * E1 * (A * ((k : ℝ) + 1) ^ (2 * n + 2))
  have hK0 : 0 ≤ K := by positivity
  calc (diracEigenSzegoDenom n μ k)⁻¹ * (CM * (CM * (X * E1) * (A * ((k : ℝ) + 1) ^ (2 * n + 2))) *
        (Y * E1)) = (diracEigenSzegoDenom n μ k)⁻¹ * (K * (X * Y)) := by simp only [K]; ring
    _ ≤ 4 * G ^ 2 * (K * (X * Y)) := mul_le_mul_of_nonneg_right hDinv (by positivity)
    _ = 4 * K * ((G * X) * (G * Y)) := by ring
    _ ≤ 4 * K * (((3 / 2 + C) * r ^ k) * (3 / 2 + C)) := by gcongr
    _ = c * (((k : ℝ) + 1) ^ (2 * n + 2) * r ^ k) := by simp only [c, K]; ring

theorem continuous_modeRadialU_param (n k : ℕ) (r : ℝ) :
    Continuous fun μ => modeRadialU n μ k r :=
  continuous_const.mul ((contDiff_normalizedBessel (neg_one_lt_besselOrder n k)).continuous.comp
    ((continuous_pow 2).mul continuous_const))

theorem continuous_modeRadialV_param (n k : ℕ) (r : ℝ) :
    Continuous fun μ => modeRadialV n μ k r :=
  (continuous_const.mul ((continuous_id.div_const 2).mul
    ((contDiff_normalizedBessel (neg_one_lt_besselOrder_add_one n k)).continuous.comp
      ((continuous_pow 2).mul continuous_const)))).neg

/-- The terms are continuous in `λ`. -/
theorem continuous_diracEigenSzegoTerm_param (k : ℕ) (r : ℝ) (w η : unitSphere (n + 1)) :
    Continuous fun μ => 𝔈 (cliffordConj (diracEigenSzegoTerm μ k r w η)) := by
  have hU := continuous_modeRadialU_param n k r
  have hV := continuous_modeRadialV_param n k r
  have hU1 := continuous_modeRadialU_param n k 1
  have hV1 := continuous_modeRadialV_param n k 1
  have hD : Continuous fun μ => (diracEigenSzegoDenom n μ k)⁻¹ :=
    ((hU1.pow 2).add (hV1.pow 2)).inv₀ fun μ => (diracEigenSzegoDenom_pos μ k).ne'
  have hA : Continuous fun μ : ℝ => 𝔈 (modeRadialU n μ k r •
      (1 : EuclideanCliffordAlgebra (n + 1)) + modeRadialV n μ k r • ι₁ (𝔢 w)) := by
    simp only [map_add, map_smul]; fun_prop
  have hB : Continuous fun μ : ℝ => 𝔈 (modeRadialU n μ k 1 •
      (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k 1 • ι₁ (𝔢 η)) := by
    simp only [map_sub, map_smul]; fun_prop
  have h1 := continuousOn_coord_mul (n := n) (s := univ) hA.continuousOn
    (continuousOn_const (c := 𝔈 (monogenicBasisKernel (n + 1) k w η)))
  have h2 := continuousOn_coord_mul (n := n) (s := univ) h1 hB.continuousOn
  have h3 := continuousOn_univ.1 h2
  have h4 : Continuous fun μ => 𝔈 (diracEigenSzegoTerm μ k r w η) := by
    simp only [diracEigenSzegoTerm, map_smul]
    exact hD.smul h3
  exact ((cliffordConjCoord (n + 1)).continuous.comp h4).congr fun μ => by
    simp [cliffordConjCoord_apply]

/-- **The limit `λ → 0` of `K_λ`** [BDSVA, §5 (i), p. 8], `m ≥ 2`, `0 ≤ r < 1`: as `λ → 0`,
`K_λ(rω′, η) → K_0(rω′, η)`, coordinatewise; for `m ≥ 3` the limit is the Szegő kernel
(`tendsto_diracEigenSzegoKernel_szego`).  Dominated convergence of the series: the terms are
continuous in `λ` and bounded by `c (k + 1)^{2n+2} r^k` for `|λ| ≤ 1`. -/
theorem tendsto_diracEigenSzegoKernel_zero (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w η : unitSphere (n + 1)) :
    Tendsto (fun μ => 𝔈 (diracEigenSzegoKernel μ r w η)) (𝓝 0)
      (𝓝 (𝔈 (diracEigenSzegoKernel 0 r w η))) := by
  obtain ⟨c, hc0, hc⟩ := exists_bound_diracEigenSzegoTerm_of_abs_le_one hn
  simp only [diracEigenSzegoKernel, LinearEquiv.apply_symm_apply]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => ‖cliffordConjCoord (n + 1)‖ *
    (c * (((k : ℝ) + 1) ^ (2 * n + 2) * r ^ k)))
    (((summable_succ_pow_mul_pow (2 * n + 2) hr0 hr1).mul_left c).mul_left _)
    (fun k => (continuous_diracEigenSzegoTerm_param k r w η).tendsto 0) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with μ hμ k
  have hμ' : |μ| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ
  rw [← cliffordConjCoord_apply]
  exact ((cliffordConjCoord (n + 1)).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (hc μ hμ' r ⟨hr0, hr1.le⟩ k w η) (norm_nonneg _))

/-- **`K_λ` tends to the Szegő kernel as `λ → 0`**, `m ≥ 3`. -/
theorem tendsto_diracEigenSzegoKernel_szego (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w η : unitSphere (n + 1)) :
    Tendsto (fun μ => 𝔈 (diracEigenSzegoKernel μ r w η)) (𝓝 0)
      (𝓝 (𝔈 (((sphereMeasure (n + 1)).real univ *
        ‖r • (w : EuclideanSpace ℝ (Fin (n + 1))) - η‖ ^ (n + 1))⁻¹ •
          ((1 : EuclideanCliffordAlgebra (n + 1)) + r • (ι₁ (𝔢 η) * ι₁ (𝔢 w)))))) := by
  rw [← diracEigenSzegoKernel_zero hn hr0 hr1]
  exact tendsto_diracEigenSzegoKernel_zero (by omega) hr0 hr1 w η

/-! ## The paper's Bessel–Gegenbauer form of the kernel -/

/-- `C_k^{m/2}(t) + η ω′ C_{k−1}^{m/2}(t)`, `t = ⟨η, ω′⟩`, `C_{−1} = 0`: the factor of
[BVAbv, Theorem 2.3 (ii)] and [BDSVA, §5 (i), p. 8]. -/
def gegenbauerHalfFactor (n k : ℕ) (η w : unitSphere (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) k).eval
      (inner ℝ (η : EuclideanSpace ℝ (Fin (n + 1))) w) • (1 : EuclideanCliffordAlgebra (n + 1)) +
    (if k = 0 then 0 else (gegenbauerPolynomial ((((n + 1 : ℕ) : ℝ) - 2) / 2 + 1) (k - 1)).eval
      (inner ℝ (η : EuclideanSpace ℝ (Fin (n + 1))) w)) •
      (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) η) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) w))

/-- `K_k(η, ω′) = (C_k^{m/2}(t) + η ω′ C_{k−1}^{m/2}(t))/A_{m−1}`, `m ≥ 3`
(`sphericalMonogenicKernel_succ_eq_gegenbauer_half`, `sphericalMonogenicKernel_zero_eq`). -/
theorem monogenicBasisKernel_eq_gegenbauerHalfFactor (hn : 2 ≤ n) (k : ℕ)
    (η w : unitSphere (n + 1)) :
    monogenicBasisKernel (n + 1) k η w =
      ((sphereMeasure (n + 1)).real univ)⁻¹ • gegenbauerHalfFactor n k η w := by
  rw [monogenicBasisKernel_eq_sphericalMonogenicKernel hn]
  rcases k with _ | k
  · rw [sphericalMonogenicKernel_zero_eq (n := n + 1) (by omega), gegenbauerHalfFactor]
    simp [gegenbauerPolynomial_zero]
  · rw [sphericalMonogenicKernel_succ_eq_gegenbauer_half (n := n + 1) (by omega),
      gegenbauerHalfFactor]
    simp

/-- **The paper's term**:
`r^{1−m/2} [J_ν(λ) − η J_{ν+1}(λ)] (C_k^{m/2}(t) + η ω′ C_{k−1}^{m/2}(t)) [J_ν(λr) + ω′ J_{ν+1}(λr)]
/ (A_{m−1} (J_ν(λ)² + J_{ν+1}(λ)²))`, `ν = ν_k`. -/
def diracEigenSzegoBesselTerm (μ r : ℝ) (k : ℕ) (w η : unitSphere (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  (r ^ ((1 - (n : ℝ)) / 2) / ((sphereMeasure (n + 1)).real univ *
      (besselJ (besselOrder n k) μ ^ 2 + besselJ (besselOrder n k + 1) μ ^ 2))) •
    ((besselJ (besselOrder n k) μ • (1 : EuclideanCliffordAlgebra (n + 1)) -
        besselJ (besselOrder n k + 1) μ • ι₁ (𝔢 η)) * gegenbauerHalfFactor n k η w *
      (besselJ (besselOrder n k) (μ * r) • (1 : EuclideanCliffordAlgebra (n + 1)) +
        besselJ (besselOrder n k + 1) (μ * r) • ι₁ (𝔢 w)))

/-- **The paper's term is the conjugate of ours**, `λ > 0`, `0 < r`, `m ≥ 3`
(`rpow_mul_besselJ_eq_modeRadial`, `monogenicBasisKernel_eq_gegenbauerHalfFactor`,
`cliffordConj_monogenicBasisKernel`). -/
theorem diracEigenSzegoBesselTerm_eq (hn : 2 ≤ n) {μ r : ℝ} (hμ : 0 < μ) (hr0 : 0 < r) (k : ℕ)
    (w η : unitSphere (n + 1)) :
    diracEigenSzegoBesselTerm μ r k w η = cliffordConj (diracEigenSzegoTerm μ k r w η) := by
  symm
  set a := (1 - (n : ℝ)) / 2
  set s := (2 : ℝ) ^ a * (μ / 2) ^ k
  have hs : 0 < s := by positivity
  set p := μ ^ a
  set q := r ^ a
  have hp : 0 < p := Real.rpow_pos_of_pos hμ a
  have hq : 0 < q := Real.rpow_pos_of_pos hr0 a
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (by omega)
  set σ := (sphereMeasure (n + 1)).real univ
  obtain ⟨h1, h2⟩ := rpow_mul_besselJ_eq_modeRadial (n := n) hμ one_pos k
  obtain ⟨h3, h4⟩ := rpow_mul_besselJ_eq_modeRadial (n := n) hμ hr0 k
  rw [mul_one] at h1 h2
  have hpq : (μ * r) ^ a = p * q := Real.mul_rpow hμ.le hr0.le
  rw [hpq] at h3 h4
  have e1 : besselJ (besselOrder n k) μ = s / p * modeRadialU n μ k 1 := by
    field_simp; linarith [h1]
  have e2 : besselJ (besselOrder n k + 1) μ = -(s / p * modeRadialV n μ k 1) := by
    field_simp; linarith [h2]
  have e3 : besselJ (besselOrder n k) (μ * r) = s / (p * q) * modeRadialU n μ k r := by
    field_simp; linarith [h3]
  have e4 : besselJ (besselOrder n k + 1) (μ * r) = -(s / (p * q) * modeRadialV n μ k r) := by
    field_simp; linarith [h4]
  have hD := diracEigenSzegoDenom_pos (n := n) μ k
  rw [diracEigenSzegoBesselTerm, e1, e2, e3, e4, diracEigenSzegoTerm, map_smul, cliffordConj_mul,
    cliffordConj_mul, cliffordConj_monogenicBasisKernel,
    monogenicBasisKernel_eq_gegenbauerHalfFactor hn]
  simp only [map_add, map_sub, map_smul, cliffordConj_one, cliffordConj_ι]
  set A := modeRadialU n μ k 1 • (1 : EuclideanCliffordAlgebra (n + 1)) +
    modeRadialV n μ k 1 • ι₁ (𝔢 η)
  set B := modeRadialU n μ k r • (1 : EuclideanCliffordAlgebra (n + 1)) -
    modeRadialV n μ k r • ι₁ (𝔢 w)
  set G := gegenbauerHalfFactor n k η w
  have hA : (s / p * modeRadialU n μ k 1) • (1 : EuclideanCliffordAlgebra (n + 1)) -
      -(s / p * modeRadialV n μ k 1) • ι₁ (𝔢 η) = (s / p) • A := by
    simp only [A]; module
  have hB : (s / (p * q) * modeRadialU n μ k r) • (1 : EuclideanCliffordAlgebra (n + 1)) +
      -(s / (p * q) * modeRadialV n μ k r) • ι₁ (𝔢 w) = (s / (p * q)) • B := by
    simp only [B]; module
  have hA' : modeRadialU n μ k 1 • (1 : EuclideanCliffordAlgebra (n + 1)) -
      modeRadialV n μ k 1 • -ι₁ (𝔢 η) = A := by simp only [A]; module
  have hB' : modeRadialU n μ k r • (1 : EuclideanCliffordAlgebra (n + 1)) +
      modeRadialV n μ k r • -ι₁ (𝔢 w) = B := by simp only [B]; module
  rw [hA, hB, hA', hB']
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  simp only [diracEigenSzegoDenom] at hD ⊢
  field_simp
  ring

/-- **The kernel in the paper's form** [BVAbv, Theorem 2.3 (ii)], [BDSVA, §5 (i), p. 8], for
`λ > 0`, `0 < r < 1`, `m ≥ 3`: `K_λ(rω′, η)` is the sum of the paper's terms
(`diracEigenSzegoBesselTerm`), with `A_{m−1} = σ(S^{m−1})`; each term is the conjugate of
`diracEigenSzegoTerm` (`diracEigenSzegoBesselTerm_eq`). -/
theorem hasSum_diracEigenSzegoBesselTerm (hn : 2 ≤ n) {μ r : ℝ} (hμ : 0 < μ) (hr0 : 0 < r)
    (hr1 : r < 1) (w η : unitSphere (n + 1)) :
    HasSum (fun k => 𝔈 (diracEigenSzegoBesselTerm μ r k w η))
      (𝔈 (diracEigenSzegoKernel μ r w η)) :=
  (hasSum_diracEigenSzegoKernel (by omega) μ hr0.le hr1 w η).congr_fun fun k => by
    rw [diracEigenSzegoBesselTerm_eq hn hμ hr0]

/-- **The reproducing kernel of `H²_λ` in the paper's form** [BVAbv, Theorem 2.3 (ii)],
[BDSVA, §5 (i), p. 8], `λ > 0`, `m ≥ 3`: a kernel `K` whose values for `0 < r < 1` are the sums of
the paper's series (`diracEigenSzegoBesselTerm`) and which reproduces `H²_λ` through the boundary
values. -/
theorem exists_diracEigenSzegoKernel_besselJ (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ K : ℝ → unitSphere (n + 1) → unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ w η : unitSphere (n + 1),
        HasSum (fun k => 𝔈 (diracEigenSzegoBesselTerm μ r k w η))
        (𝔈 (K r w η))) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsDiracEigenHardy μ f →
        ∀ F : CliffordSphereL2 (n + 1), Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F) →
          ∀ r ∈ Ioo (0 : ℝ) 1, ∀ w : unitSphere (n + 1), f (r • 𝔢 w) =
            sphereIntegral fun η => cliffordConj (K r w η) * sphereL2Clifford F η :=
  ⟨diracEigenSzegoKernel μ, fun r hr w η => hasSum_diracEigenSzegoBesselTerm hn hμ hr.1 hr.2 w η,
    fun f hf F hF r hr w =>
      hf.eq_sphereIntegral_diracEigenSzegoKernel (by omega) hF hr.1.le hr.2 w⟩

/-- **The formal limit `λ → 0` of [BVAbv, Theorem 2.3 (ii)], as a limit**, `m ≥ 3`, `0 ≤ r < 1`:
`K_λ(rω′, η) → ∑_k r^k (C_k^{m/2}(t) + η ω′ C_{k−1}^{m/2}(t))/A_{m−1}`, the Szegő kernel of the
ball (`diracEigenSzegoKernel_zero`, `tendsto_diracEigenSzegoKernel_zero`). -/
theorem tendsto_diracEigenSzegoKernel_series (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w η : unitSphere (n + 1)) :
    Tendsto (fun μ => 𝔈 (diracEigenSzegoKernel μ r w η)) (𝓝 0)
      (𝓝 (∑' k, 𝔈 ((r ^ k * ((sphereMeasure (n + 1)).real univ)⁻¹) •
        gegenbauerHalfFactor n k η w))) := by
  have h := tendsto_diracEigenSzegoKernel_zero (by omega) hr0 hr1 w η
  convert h using 2
  simp only [diracEigenSzegoKernel, LinearEquiv.apply_symm_apply]
  refine tsum_congr fun k => ?_
  rw [diracEigenSzegoTerm_zero, LinearMap.map_smul, cliffordConj_monogenicBasisKernel,
    monogenicBasisKernel_eq_gegenbauerHalfFactor hn, smul_smul]

/-! ## The kernel as an element of `H²_λ` -/

/-- The polynomial `Q_k = D_k⁻¹ M_k (u_k(r) − v_k(r) ω′)` with `M_k|_S = K_k(·, ω′)`, so that
`η ↦ K_λ(rω′, η)` is the boundary value of `∑_k [α_k − x β_k] Q_k`. -/
def diracEigenSzegoPoly (μ : ℝ) (k : ℕ) (r : ℝ) (w : unitSphere (n + 1)) :
    CliffordPolynomial (n + 1) :=
  (diracEigenSzegoDenom n μ k)⁻¹ • polynomialRightMul
    (modeRadialU n μ k r • (1 : EuclideanCliffordAlgebra (n + 1)) - modeRadialV n μ k r • ι₁ (𝔢 w))
    (monogenicBasisKernelPoly (n + 1) k w)

theorem diracEigenSzegoPoly_mem (μ : ℝ) (k : ℕ) (r : ℝ) (w : unitSphere (n + 1)) :
    diracEigenSzegoPoly μ k r w ∈ homogeneousMonogenicSubmodule (n + 1) k := by
  have hM := monogenicBasisKernelPoly_mem (N := n + 1) k w
  refine Submodule.smul_mem _ _ ?_
  rw [← op_smul_eq_polynomialRightMul]
  exact (homogeneousMonogenicRightSubmodule (n + 1) k).smul_mem _ hM

theorem sphereRestrict_diracEigenSzegoPoly (μ : ℝ) (k : ℕ) (r : ℝ) (w η : unitSphere (n + 1)) :
    sphereRestrict (n + 1) (diracEigenSzegoPoly μ k r w) η =
      (diracEigenSzegoDenom n μ k)⁻¹ • (monogenicBasisKernel (n + 1) k η w *
        (modeRadialU n μ k r • (1 : EuclideanCliffordAlgebra (n + 1)) -
          modeRadialV n μ k r • ι₁ (𝔢 w))) := by
  rw [diracEigenSzegoPoly, map_smul, Pi.smul_apply, sphereRestrict_apply,
    cliffordPolynomialRealize_polynomialRightMul, ← sphereRestrict_apply,
    sphereRestrict_monogenicBasisKernelPoly]

/-- **The conjugate terms are the modes of `Q_k` on the unit sphere** (the kernel is
Hermitian, `cliffordConj_monogenicBasisKernel`). -/
theorem cliffordConj_diracEigenSzegoTerm (μ : ℝ) (k : ℕ) (r : ℝ)
    (w η : unitSphere (n + 1)) :
    cliffordConj (diracEigenSzegoTerm μ k r w η) =
      diracEigenMode μ k (diracEigenSzegoPoly μ k r w) ((1 : ℝ) • 𝔢 η) := by
  rw [diracEigenMode_smul_apply μ ((mem_homogeneousMonogenicSubmodule _).1
    (diracEigenSzegoPoly_mem μ k r w)).1, sphereRestrict_apply, sphereRestrict_apply,
    cliffordPolynomialRealize_polynomialPosition, smoothPosition, ← sphereRestrict_apply,
    sphereRestrict_diracEigenSzegoPoly, diracEigenSzegoTerm, map_smul, cliffordConj_mul,
    cliffordConj_mul, cliffordConj_monogenicBasisKernel]
  simp only [map_add, map_sub, map_smul, cliffordConj_one, cliffordConj_ι, modeRadialU,
    one_pow, one_mul]
  simp only [smul_neg, sub_neg_eq_add, mul_smul_comm, smul_mul_assoc, add_mul, one_mul, mul_add,
    smul_add]
  simp only [mul_sub, mul_smul_comm, mul_one, mul_neg, smul_sub, smul_neg]
  module

/-- A mode on the sphere `|x| = s` is bounded by `(|u_k(s)| + C |v_k(s)|) |P(ω)|`. -/
theorem norm_coord_diracEigenMode_le_sup {C : ℝ}
    (hC : ∀ (u : unitSphere (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)),
      ‖𝔈 (ι₁ (𝔢 u) * a)‖ ≤ C * ‖𝔈 a‖) (μ : ℝ) {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (n + 1) k) (s : ℝ) (u : unitSphere (n + 1)) :
    ‖𝔈 (diracEigenMode μ k P (s • 𝔢 u))‖ ≤
      (|modeRadialU n μ k s| + C * |modeRadialV n μ k s|) * ‖𝔈 (sphereRestrict (n + 1) P u)‖ := by
  have hxP : sphereRestrict (n + 1) (polynomialPosition P) u =
      ι₁ (𝔢 u) * sphereRestrict (n + 1) P u := by
    rw [sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition]
    rfl
  rw [diracEigenMode_smul_apply μ hP, map_add, map_smul, map_smul, hxP]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC u _) (abs_nonneg _))).trans
    (le_of_eq (by ring))

/-- **Weighted sums of the kernel's modes lie in `H²_λ`**, `m ≥ 2`: for `x = rω′` in the ball and
bounded real weights `a_k`, `∑_k a_k [α_k − y β_k] Q_k(y)` (`diracEigenSzegoPoly`) converges
normally, lies in `H²_λ(B_m(1))`, and its boundary value is the continuous function
`η ↦ ∑_k a_k \overline{T_k(η)}`, `T_k = diracEigenSzegoTerm`.  For `a_k = 1` this is
`η ↦ K_λ(x, η)` (`exists_isDiracEigenHardy_tendsto_diracEigenSzegoKernel`); the weights
`c_k^{−2p}` give the kernel of the Sobolev–Hardy module `W_p^λ`
(`Hardy/DiracEigenSobolevHardy.lean`). -/
theorem exists_isDiracEigenHardy_tendsto_weighted (hn : 1 ≤ n) (μ : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) {a : ℕ → ℝ} {B : ℝ}
    (ha : ∀ k, |a k| ≤ B) :
    NormalOnUnitBall (fun k => diracEigenMode μ k (a k • diracEigenSzegoPoly μ k r w)) ∧
      IsDiracEigenHardy μ (diracEigenModeSum μ fun k => a k • diracEigenSzegoPoly μ k r w) ∧
      ∃ T : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
        (∀ η, HasSum (fun k => 𝔈 (a k • cliffordConj (diracEigenSzegoTerm μ k r w η))) (T η)) ∧
        Tendsto (hardySlice (diracEigenModeSum μ fun k => a k • diracEigenSzegoPoly μ k r w))
          (𝓝[<] 1) (𝓝 (sphereContinuousL2 (n + 1) T)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (ha 0)
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_ι_mul_le (n := n)
  set C₁ := max C 1
  have hC₁ : ∀ (u : unitSphere (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)),
      ‖𝔈 (ι₁ (𝔢 u) * a)‖ ≤ C₁ * ‖𝔈 a‖ := fun u a =>
    (hC u a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  have hC₁0 : 0 ≤ C₁ := by linarith
  obtain ⟨A, hA0, hA⟩ := exists_norm_monogenicBasisKernel_le_pow hn
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  set CM := ‖cliffordMulCoord (n + 1)‖
  have hCM : 0 ≤ CM := norm_nonneg (cliffordMulCoord (n + 1))
  set E1 := ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖
  set L := ‖sphereContinuousL2 (n + 1)‖
  set Q : ℕ → CliffordPolynomial (n + 1) := fun k => a k • diracEigenSzegoPoly μ k r w
  have hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k =>
    Submodule.smul_mem _ _ (diracEigenSzegoPoly_mem μ k r w)
  -- the radial bounds on `[0, 1]`
  have hWc : ∀ k, ∃ B : ℝ, ∀ s ∈ Icc (0 : ℝ) 1,
      |modeRadialU n μ k s| + C₁ * |modeRadialV n μ k s| ≤ B := fun k => by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := fun s =>
      |modeRadialU n μ k s| + C₁ * |modeRadialV n μ k s|)
      (((continuous_modeRadialU μ k).abs.add (continuous_const.mul
        (continuous_modeRadialV μ k).abs)).continuousOn)
    exact ⟨B, fun s hs => (le_abs_self _).trans (hB s hs)⟩
  choose Wc hWc using hWc
  set G : ℕ → ℝ := fun k => Real.Gamma (besselOrder n k + 1)
  have hG : ∀ k, 0 < G k := fun k =>
    Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  set W : ℕ → ℝ := fun k => if k < k₀ then Wc k else (3 / 2 + C₁ * |μ|) / G k
  have hW : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, |modeRadialU n μ k s| + C₁ * |modeRadialV n μ k s| ≤ W k := by
    intro k s hs
    by_cases hk : k < k₀
    · simp only [W, hk, ite_true]; exact hWc k s hs
    · simp only [W, hk, ite_false]
      push Not at hk
      obtain ⟨-, ha, hb⟩ := hk₀ k hk (s ^ 2) ⟨by nlinarith [hs.1], by nlinarith [hs.1, hs.2]⟩
      have hs1 : s ^ k ≤ 1 := pow_le_one₀ hs.1 hs.2
      have hs2 : s ^ (k + 1) ≤ 1 := pow_le_one₀ hs.1 hs.2
      rw [le_div_iff₀ (hG k)]
      have e1 : |modeRadialU n μ k s| * G k ≤ 3 / 2 := by
        rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hs.1, mul_assoc, mul_comm _ (G k)]
        nlinarith [pow_nonneg hs.1 k]
      have e2 : |modeRadialV n μ k s| * G k ≤ |μ| := by
        rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hs.1, mul_assoc,
          mul_comm _ (G k)]
        nlinarith [pow_nonneg hs.1 (k + 1), abs_nonneg μ]
      nlinarith
  -- the coefficient polynomials on the sphere
  set q₀ : ℕ → ℝ := fun k => (diracEigenSzegoDenom n μ k)⁻¹ *
    (CM * (A * ((k : ℝ) + 1) ^ (2 * n + 2)) *
    ((|modeRadialU n μ k r| + C₁ * |modeRadialV n μ k r|) * E1))
  have hq₀0 : ∀ k, 0 ≤ q₀ k := fun k =>
    mul_nonneg (inv_nonneg.2 (diracEigenSzegoDenom_pos μ k).le) (by positivity)
  set q : ℕ → ℝ := fun k => B * q₀ k
  have hq0 : ∀ k, 0 ≤ q k := fun k => mul_nonneg hB0 (hq₀0 k)
  have hQq₀ : ∀ k η, ‖𝔈 (sphereRestrict (n + 1) (diracEigenSzegoPoly μ k r w) η)‖ ≤ q₀ k :=
      fun k η => by
    have hc := norm_coord_smul_one_add_le hC₁ (modeRadialU n μ k r) (-modeRadialV n μ k r) w
    rw [abs_neg, neg_smul, ← sub_eq_add_neg] at hc
    rw [sphereRestrict_diracEigenSzegoPoly, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (diracEigenSzegoDenom_pos μ k).le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (diracEigenSzegoDenom_pos μ k).le)
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    gcongr
    exact hA k η w
  have hQq : ∀ k η, ‖𝔈 (sphereRestrict (n + 1) (Q k) η)‖ ≤ q k := fun k η => by
    simp only [Q, q, map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (ha k) (hQq₀ k η) (norm_nonneg _) hB0
  have hW0 : ∀ k, 0 ≤ W k := fun k => (by positivity : (0 : ℝ) ≤ _).trans (hW k 0 ⟨le_rfl,
    zero_le_one⟩)
  set m₀ : ℕ → ℝ := fun k => W k * q₀ k
  have hm₀0 : ∀ k, 0 ≤ m₀ k := fun k => mul_nonneg (hW0 k) (hq₀0 k)
  -- summability
  have hms₀ : Summable m₀ := by
    set c := 4 * ((3 / 2 + C₁ * |μ|) * (CM * A * ((3 / 2 + C₁ * |μ|) * E1)))
    refine Summable.of_norm_bounded_eventually
      ((summable_succ_pow_mul_pow (2 * n + 2) hr0 hr1).mul_left
      c) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k₀] with k hk
    have hk' : ¬ k < k₀ := by omega
    obtain ⟨h1a, -, -⟩ := hk₀ k hk 1 ⟨zero_le_one, le_rfl⟩
    obtain ⟨-, hra, hrb⟩ := hk₀ k hk (r ^ 2) ⟨by positivity, by nlinarith⟩
    have hGk := hG k
    have hG2 : 0 < 4 * G k ^ 2 := mul_pos four_pos (pow_pos hGk 2)
    have hD : 1 / (4 * G k ^ 2) ≤ diracEigenSzegoDenom n μ k := by
      have : 1 / 2 ≤ G k * modeRadialU n μ k 1 := by simpa [modeRadialU] using h1a
      rw [diracEigenSzegoDenom, div_le_iff₀ hG2]
      nlinarith [sq_nonneg (modeRadialV n μ k 1)]
    have hDinv : (diracEigenSzegoDenom n μ k)⁻¹ ≤ 4 * G k ^ 2 := by
      rw [inv_le_comm₀ (diracEigenSzegoDenom_pos μ k) hG2]
      simpa [one_div] using hD
    have hrk : r ^ (k + 1) ≤ r ^ k := pow_le_pow_of_le_one hr0 hr1.le (by omega)
    have hX : G k * (|modeRadialU n μ k r| + C₁ * |modeRadialV n μ k r|) ≤
        (3 / 2 + C₁ * |μ|) * r ^ k := by
      have e1 : G k * |modeRadialU n μ k r| ≤ 3 / 2 * r ^ k := by
        rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hr0, mul_left_comm]
        nlinarith [pow_nonneg hr0 k]
      have e2 : G k * |modeRadialV n μ k r| ≤ |μ| * r ^ k := by
        rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hr0, mul_left_comm]
        nlinarith [pow_nonneg hr0 (k + 1), abs_nonneg μ]
      have := mul_le_mul_of_nonneg_left e2 hC₁0
      nlinarith
    have hWk : W k = (3 / 2 + C₁ * |μ|) / G k := by simp only [W, hk', ite_false]
    set X := |modeRadialU n μ k r| + C₁ * |modeRadialV n μ k r|
    have hX0 : 0 ≤ X := by positivity
    set K := CM * (A * ((k : ℝ) + 1) ^ (2 * n + 2)) * E1
    have hK0 : 0 ≤ K := by positivity
    have hmk : m₀ k = (3 / 2 + C₁ * |μ|) / G k * ((diracEigenSzegoDenom n μ k)⁻¹ * (K * X)) := by
      simp only [m₀, hWk, q₀, K, X]; ring
    rw [Real.norm_of_nonneg (hm₀0 k), hmk]
    calc (3 / 2 + C₁ * |μ|) / G k * ((diracEigenSzegoDenom n μ k)⁻¹ * (K * X))
        ≤ (3 / 2 + C₁ * |μ|) / G k * (4 * G k ^ 2 * (K * X)) := by
          gcongr
      _ = 4 * (3 / 2 + C₁ * |μ|) * K * (G k * X) := by field_simp
      _ ≤ 4 * (3 / 2 + C₁ * |μ|) * K * ((3 / 2 + C₁ * |μ|) * r ^ k) := by gcongr
      _ = c * (((k : ℝ) + 1) ^ (2 * n + 2) * r ^ k) := by simp only [c, K]; ring
  set m : ℕ → ℝ := fun k => W k * q k
  have hm0 : ∀ k, 0 ≤ m k := fun k => mul_nonneg (hW0 k) (hq0 k)
  have hms : Summable m := (hms₀.mul_left B).congr fun k => by simp only [m, m₀, q]; ring
  -- the modes on the closed unit ball
  have hmode : ∀ k x, euclideanNorm x ≤ 1 → ‖𝔈 (diracEigenMode μ k (Q k) x)‖ ≤ m k := by
    intro k x hx
    obtain ⟨u, hu⟩ := exists_polar_unitSphere x
    rw [hu]
    refine (norm_coord_diracEigenMode_le_sup hC₁ μ ((mem_homogeneousMonogenicSubmodule _).1
      (hQ k)).1 _ u).trans ?_
    exact mul_le_mul (hW k _ ⟨euclideanNorm_nonneg x, hx⟩) (hQq k u) (norm_nonneg _) (hW0 k)
  have hN : NormalOnUnitBall fun k => diracEigenMode μ k (Q k) := fun ρ hρ =>
    ⟨m, hms, fun k x hx => hmode k x (hx.trans hρ.le)⟩
  have hQL : ∀ k, ‖sphereRestrictL2 (n + 1) (Q k)‖ ≤ L * q k := fun k =>
    norm_sphereRestrictL2_le (Q k) (hq0 k) (hQq k)
  have hmT : ∀ k, m k ≤ ∑' j, m j := fun k => hms.le_tsum k fun j _ => hm0 j
  -- `g ∈ H²_λ`
  have hg : IsDiracEigenHardy μ (diracEigenModeSum μ Q) := by
    refine isDiracEigenHardy_diracEigenModeSum hQ hN (C := (L * ∑' j, m j) ^ 2)
      fun R hR t => ?_
    have hterm : ∀ k ∈ t, (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2) *
        ‖sphereRestrictL2 (n + 1) (Q k)‖ ^ 2 ≤ L ^ 2 * (∑' j, m j) * m k := fun k _ => by
      have h1 := hW k R ⟨hR.1, hR.2.le⟩
      have h2 : modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2 ≤ W k ^ 2 := by
        have hv : |modeRadialV n μ k R| ≤ C₁ * |modeRadialV n μ k R| :=
          le_mul_of_one_le_left (abs_nonneg _) hC₁1
        have hu0 := abs_nonneg (modeRadialU n μ k R)
        have hv0 := abs_nonneg (modeRadialV n μ k R)
        rw [← sq_abs (modeRadialU n μ k R), ← sq_abs (modeRadialV n μ k R)]
        nlinarith
      have h3 : ‖sphereRestrictL2 (n + 1) (Q k)‖ ^ 2 ≤ (L * q k) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hQL k) 2
      calc (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2) *
            ‖sphereRestrictL2 (n + 1) (Q k)‖ ^ 2 ≤ W k ^ 2 * (L * q k) ^ 2 :=
            mul_le_mul h2 h3 (by positivity) (by positivity)
        _ = L ^ 2 * m k * m k := by simp only [m]; ring
        _ ≤ L ^ 2 * (∑' j, m j) * m k :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmT k) (sq_nonneg L)) (hm0 k)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum, mul_pow, sq (∑' j, m j), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hms.sum_le_tsum t (fun j _ => hm0 j))
      (mul_nonneg (sq_nonneg L) (tsum_nonneg hm0))
  refine ⟨hN, hg, ?_⟩
  -- the boundary value
  have hGc : ∀ k, Continuous fun η : unitSphere (n + 1) =>
      cliffordCoordinates (diracEigenMode μ k (Q k)) ((1 : ℝ) • 𝔢 η) :=
    fun k => (contDiff_diracEigenMode μ k (Q k)).continuous.comp
      (((𝔢).continuous.comp continuous_subtype_val).const_smul (1 : ℝ))
  set Gk : ℕ → C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)) :=
    fun k => ⟨_, hGc k⟩
  have hGb : ∀ k, ‖Gk k‖ ≤ m k := fun k =>
    (ContinuousMap.norm_le _ (hm0 k)).2 fun η => hmode k _
      (by rw [euclideanNorm_smul_euclideanSpaceEquiv zero_le_one])
  have hGs : Summable Gk := Summable.of_norm_bounded hms hGb
  refine ⟨∑' k, Gk k, fun η => ?_, ?_⟩
  · have e : (fun k => Gk k η) = fun k => 𝔈 (a k • cliffordConj (diracEigenSzegoTerm μ k r w η)) :=
      funext fun k => by
        rw [cliffordConj_diracEigenSzegoTerm, ← diracEigenMode_smul]
        rfl
    rw [← e]
    exact ContinuousMap.hasSum_apply hGs.hasSum η
  · set f : ℝ → ℕ → CliffordSphereL2 (n + 1) := fun R k =>
      modeRadialU n μ k R • sphereRestrictL2 (n + 1) (Q k) +
        modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition (Q k))
    have hslice : ∀ R k, hardySlice (diracEigenMode μ k (Q k)) R = f R k := fun R k =>
      hardySlice_diracEigenMode μ ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).1 R
    have h1 : Tendsto (fun R => ∑' k, f R k) (𝓝[<] 1) (𝓝 (∑' k, f 1 k)) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun k => L * m k)
        (hms.mul_left L) (fun k => ?_) ?_
      · have hu := ((continuous_modeRadialU (n := n) μ k).tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Iio 1))
        have hv := ((continuous_modeRadialV (n := n) μ k).tendsto 1).mono_left
          (nhdsWithin_le_nhds (s := Iio 1))
        exact (hu.smul_const _).add (hv.smul_const _)
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with R hR k
        have h1 := hW k R ⟨hR.1.le, hR.2.le⟩
        have hv : |modeRadialV n μ k R| ≤ C₁ * |modeRadialV n μ k R| :=
          le_mul_of_one_le_left (abs_nonneg _) hC₁1
        calc ‖f R k‖ ≤ |modeRadialU n μ k R| * ‖sphereRestrictL2 (n + 1) (Q k)‖ +
              |modeRadialV n μ k R| * ‖sphereRestrictL2 (n + 1) (Q k)‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, norm_sphereRestrictL2_polynomialPosition,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ W k * (L * q k) := by
              rw [← add_mul]
              exact mul_le_mul (by linarith) (hQL k) (norm_nonneg _) (hW0 k)
          _ = L * m k := by simp only [m]; ring
    have h2 : ∑' k, f 1 k = sphereContinuousL2 (n + 1) (∑' k, Gk k) := by
      rw [ContinuousLinearMap.map_tsum _ hGs]
      refine tsum_congr fun k => ?_
      rw [← hslice, hardySlice_of_continuous (hGc k), sphereDataL2]
    rw [← h2]
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with R hR
    rw [← (hasSum_hardySlice_diracEigenModeSum hN hR.1.le hR.2).tsum_eq]
    exact tsum_congr fun k => (hslice R k).symm

/-- **`K_λ` belongs to `H²_λ`** [BDSVA, §5 (i), p. 8], read in its second variable, `m ≥ 2`: for
`x = rω′` in the ball, `η ↦ K_λ(x, η)` is continuous on the sphere and is the boundary value
(the `L²` limit of the traces) of an element of `H²_λ(B_m(1))`, namely
`∑_k [α_k − y β_k] Q_k(y)` (`diracEigenSzegoPoly`).  So `f(x) = (K_λ(x, ·), F)` is the
reproducing property in `H²_λ` (`IsDiracEigenHardy.eq_sphereIntegral_diracEigenSzegoKernel`).
As a function of its first variable `K_λ(·, η)` is not in `H²_λ`: at `λ = 0` it is the Szegő
kernel, whose boundary values are not square integrable. -/
theorem exists_isDiracEigenHardy_tendsto_diracEigenSzegoKernel (hn : 1 ≤ n) (μ : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) :
    ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsDiracEigenHardy μ g ∧
      ∃ T : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
        (∀ η, T η = 𝔈 (diracEigenSzegoKernel μ r w η)) ∧
        Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 (sphereContinuousL2 (n + 1) T)) := by
  obtain ⟨-, hg, T, hT, hlim⟩ := exists_isDiracEigenHardy_tendsto_weighted hn μ hr0 hr1 w
    (a := fun _ => 1) (B := 1) fun _ => by simp
  refine ⟨_, hg, T, fun η => ?_, hlim⟩
  refine (hT η).unique ?_
  simpa using hasSum_diracEigenSzegoKernel hn μ hr0 hr1 w η

/-! ## The paper's argument for (M2) fails -/

/-- `Γ(ν_0 + 1) k! ≤ Γ(ν_k + 1)` for `m ≥ 2`, `ν_k + 1 = k + m/2`. -/
theorem gamma_mul_factorial_le_gamma_besselOrder (hn : 1 ≤ n) (k : ℕ) :
    Real.Gamma (besselOrder n 0 + 1) * k.factorial ≤ Real.Gamma (besselOrder n k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ besselOrder n k + 1 := by
      unfold besselOrder
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    rw [besselOrder_succ, Real.Gamma_add_one (s := besselOrder n k + 1) (by linarith),
      Nat.factorial_succ]
    push_cast
    have hk : ((k : ℝ) + 1) ≤ besselOrder n k + 1 := by
      unfold besselOrder
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hG0 : 0 ≤ Real.Gamma (besselOrder n 0 + 1) * k.factorial :=
      mul_nonneg (Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n 0])).le
        (Nat.cast_nonneg _)
    calc Real.Gamma (besselOrder n 0 + 1) * (((k : ℝ) + 1) * k.factorial)
        = ((k : ℝ) + 1) * (Real.Gamma (besselOrder n 0 + 1) * k.factorial) := by ring
      _ ≤ (besselOrder n k + 1) * Real.Gamma (besselOrder n k + 1) :=
          mul_le_mul hk ih hG0 (by linarith)

/-- `M_k` has an element of norm `1` in `L²(S^n)`, `m ≥ 2`. -/
theorem exists_norm_sphereRestrictL2_eq_one (hn : 1 ≤ n) (k : ℕ) :
    ∃ Q ∈ homogeneousMonogenicSubmodule (n + 1) k, ‖sphereRestrictL2 (n + 1) Q‖ = 1 := by
  obtain ⟨Q, hQ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (homogeneousMonogenicSubmodule_ne_bot (n := n + 1) (by omega) k)
  have hr : sphereRestrictL2 (n + 1) Q ≠ 0 := fun h =>
    hQ0 (eq_zero_of_sphereRestrictL2_eq_zero hQ h)
  refine ⟨‖sphereRestrictL2 (n + 1) Q‖⁻¹ • Q, Submodule.smul_mem _ _ hQ, ?_⟩
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hr)]

/-- The rescaling `s_k = 2^{1−m/2} (λ/2)^k` between the paper's coefficients and ours:
`P_k^{paper} = s_k⁻¹ P_k` (`rpow_smul_besselJ_eq_diracEigenMode`). -/
def diracEigenSzegoScale (n : ℕ) (μ : ℝ) (k : ℕ) : ℝ := (2 : ℝ) ^ ((1 - (n : ℝ)) / 2) * (μ / 2) ^ k

/-- For `λ > 0`, `s_k² D_k = λ^{1−n} (J_{ν_k}(λ)² + J_{ν_k+1}(λ)²)`: the paper's weights
`|J_{k+m/2−1}(λ)|² + |J_{k+m/2}(λ)|²` up to the constant `λ^{2−m}`. -/
theorem diracEigenSzegoScale_sq_mul_diracEigenSzegoDenom {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    diracEigenSzegoScale n μ k ^ 2 * diracEigenSzegoDenom n μ k =
      μ ^ (1 - (n : ℝ)) * (besselJ (besselOrder n k) μ ^ 2 +
        besselJ (besselOrder n k + 1) μ ^ 2) := by
  obtain ⟨h1, h2⟩ := rpow_mul_besselJ_eq_modeRadial (n := n) hμ one_pos k
  rw [mul_one] at h1 h2
  have e : μ ^ (1 - (n : ℝ)) = (μ ^ ((1 - (n : ℝ)) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]; norm_num
  rw [e, diracEigenSzegoDenom, diracEigenSzegoScale]
  have h1' := congrArg (· ^ 2) h1
  have h2' := congrArg (· ^ 2) h2
  rw [mul_pow] at h1' h2'
  rw [neg_sq, mul_pow] at h2'
  linear_combination -h1' - h2'

/-- **The paper's argument for (M2) fails** [BDSVA, §5 (i), p. 7], real `λ ≠ 0`, `m ≥ 2`: the
paper bounds `∑_k ‖P_k‖²` by `∑_k (|J_{ν_k}(λ)|² + |J_{ν_k+1}(λ)|²) ‖P_k‖²`, claiming
`|J_μ(λ)| > 1` for all `μ = k + m/2 − 1` when `Im λ` is large; but for fixed `λ`, `J_μ(λ) → 0` as
`μ → ∞`.  With `Q_k ∈ M_k` of norm `1` and `P_k = Q_k/((k + 1) D_k^{1/2})`, the sum of the modes is
in `H²_λ` (its energy on `|x| = R` is `∑_k (u_k(R)² + v_k(R)²)/((k + 1)² D_k)`, bounded by
`exists_eigenRadial_bound`), the paper's weighted series `∑_k D_k ‖P_k‖² = ∑_k (k + 1)⁻²`
converges, and yet `∑_k ‖P_k‖² = ∞`, in our normalization and in the paper's
(`P_k^{paper} = s_k⁻¹ P_k`, `diracEigenSzegoScale`): `D_k ≤ (9/4 + λ²)/Γ(ν_k + 1)²` and
`Γ(ν_k + 1) ≥ Γ(ν_0 + 1) k!`.  By `diracEigenMode_expansion_unique` these `P_k` are the
coefficients of the expansion of the function. -/
theorem exists_isDiracEigenHardy_not_summable (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ P : ℕ → CliffordPolynomial (n + 1), (∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      NormalOnUnitBall (fun k => diracEigenMode μ k (P k)) ∧
      IsDiracEigenHardy μ (diracEigenModeSum μ P) ∧
      Summable (fun k => diracEigenSzegoDenom n μ k * ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2) ∧
      ¬ Summable (fun k => ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2) ∧
      ¬ Summable (fun k => ‖sphereRestrictL2 (n + 1) ((diracEigenSzegoScale n μ k)⁻¹ • P k)‖ ^ 2) := by
  choose Q hQ hQ1 using exists_norm_sphereRestrictL2_eq_one (n := n) hn
  set D := diracEigenSzegoDenom n μ
  have hD : ∀ k, 0 < D k := fun k => diracEigenSzegoDenom_pos μ k
  set c : ℕ → ℝ := fun k => 1 / (((k : ℝ) + 1) * √(D k))
  have hc : ∀ k, 0 < c k := fun k => by
    have := Real.sqrt_pos.2 (hD k); positivity
  set P : ℕ → CliffordPolynomial (n + 1) := fun k => c k • Q k
  have hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k =>
    Submodule.smul_mem _ _ (hQ k)
  have hPn : ∀ k, ‖sphereRestrictL2 (n + 1) (P k)‖ = c k := fun k => by
    rw [map_smul, norm_smul, hQ1, mul_one, Real.norm_of_nonneg (hc k).le]
  have hPn2 : ∀ k, ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2 = 1 / (((k : ℝ) + 1) ^ 2 * D k) :=
    fun k => by
      rw [hPn, div_pow, mul_pow, Real.sq_sqrt (hD k).le, one_pow]
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  set G : ℕ → ℝ := fun k => Real.Gamma (besselOrder n k + 1)
  have hG : ∀ k, 0 < G k := fun k =>
    Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  -- the two-sided bounds on `D_k`
  have hDlow : ∀ k ≥ k₀, 1 / (4 * G k ^ 2) ≤ D k := fun k hk => by
    obtain ⟨h1a, -, -⟩ := hk₀ k hk 1 ⟨zero_le_one, le_rfl⟩
    have : 1 / 2 ≤ G k * modeRadialU n μ k 1 := by simpa [modeRadialU] using h1a
    rw [div_le_iff₀ (mul_pos four_pos (pow_pos (hG k) 2))]
    simp only [D, diracEigenSzegoDenom]
    nlinarith [sq_nonneg (modeRadialV n μ k 1)]
  have hDup : ∀ k ≥ k₀, D k ≤ (9 / 4 + μ ^ 2) / G k ^ 2 := fun k hk => by
    obtain ⟨-, h1b, h1c⟩ := hk₀ k hk 1 ⟨zero_le_one, le_rfl⟩
    have hu : G k * |modeRadialU n μ k 1| ≤ 3 / 2 := by simpa [modeRadialU] using h1b
    have hv : G k * |modeRadialV n μ k 1| ≤ |μ| := by simpa [modeRadialV] using h1c
    rw [le_div_iff₀ (pow_pos (hG k) 2)]
    simp only [D, diracEigenSzegoDenom]
    have h1 : (G k * |modeRadialU n μ k 1|) ^ 2 ≤ (3 / 2) ^ 2 :=
      pow_le_pow_left₀ (by have := hG k; positivity) hu 2
    have h2 : (G k * |modeRadialV n μ k 1|) ^ 2 ≤ |μ| ^ 2 :=
      pow_le_pow_left₀ (by have := hG k; positivity) hv 2
    rw [mul_pow, sq_abs] at h1 h2
    rw [sq_abs] at h2
    nlinarith
  have hG0 : 0 < G 0 := hG 0
  have hGk : ∀ k, G 0 * k.factorial ≤ G k := fun k => gamma_mul_factorial_le_gamma_besselOrder hn k
  -- the paper's weighted series converges
  have hsum1 : Summable fun k => D k * ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2 := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine h.congr fun k => ?_
    rw [hPn2]
    push_cast
    field_simp [(hD k).ne']
  -- divergence in our normalization
  have hdiv1 : ¬ Summable fun k => ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2 := by
    intro hs
    have ht := hs.tendsto_atTop_zero
    set δ := G 0 ^ 2 / (9 / 4 + μ ^ 2)
    have hδ : 0 < δ := by positivity
    have hev : ∀ᶠ k in atTop, δ ≤ ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop (max k₀ 3)] with k hk
      have hk0 : k₀ ≤ k := le_of_max_le_left hk
      have hk3 : 3 ≤ k := le_of_max_le_right hk
      rw [hPn2]
      have hf := succ_le_factorial hk3
      have h1 := hDup k hk0
      have h2 : G 0 * ((k : ℝ) + 1) ≤ G k :=
        (mul_le_mul_of_nonneg_left hf hG0.le).trans (hGk k)
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [le_div_iff₀ (mul_pos (pow_pos hk1 2) (hD k))]
      calc δ * (((k : ℝ) + 1) ^ 2 * D k)
          ≤ δ * (((k : ℝ) + 1) ^ 2 * ((9 / 4 + μ ^ 2) / G k ^ 2)) := by
            gcongr
        _ = (G 0 * ((k : ℝ) + 1)) ^ 2 / G k ^ 2 := by
            simp only [δ]; field_simp
        _ ≤ 1 := by
            rw [div_le_one (pow_pos (hG k) 2)]
            exact pow_le_pow_left₀ (by positivity) h2 2
    have := ge_of_tendsto ht hev
    linarith
  -- divergence in the paper's normalization
  have hdiv2 : ¬ Summable fun k =>
      ‖sphereRestrictL2 (n + 1) ((diracEigenSzegoScale n μ k)⁻¹ • P k)‖ ^ 2 := by
    intro hs
    have ht := hs.tendsto_atTop_zero
    set a := ((2 : ℝ) ^ ((1 - (n : ℝ)) / 2)) ^ 2
    have ha : 0 < a := by positivity
    set K := a * (9 / 4 + μ ^ 2) / G 0 ^ 2
    have hK : 0 < K := by positivity
    have hlim := FloorSemiring.tendsto_pow_div_factorial_atTop (μ ^ 2)
    have hev0 : ∀ᶠ k in atTop, (μ ^ 2) ^ k / k.factorial ≤ 1 / K :=
      hlim.eventually (ge_mem_nhds (by positivity))
    have hev : ∀ᶠ k in atTop,
        1 ≤ ‖sphereRestrictL2 (n + 1) ((diracEigenSzegoScale n μ k)⁻¹ • P k)‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop k₀, hev0] with k hk0 hk
      have hs0 : diracEigenSzegoScale n μ k ≠ 0 := by
        unfold diracEigenSzegoScale; exact mul_ne_zero (by positivity) (pow_ne_zero _ (by
          intro h; apply hμ; linarith [div_eq_zero_iff.1 h |>.resolve_right two_ne_zero]))
      have hsq : diracEigenSzegoScale n μ k ^ 2 = a * (μ ^ 2 / 4) ^ k := by
        rw [diracEigenSzegoScale, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        congr 2
        ring
      rw [map_smul, norm_smul, mul_pow, hPn2, norm_inv, Real.norm_eq_abs, inv_pow, sq_abs, hsq]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hf : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
      have h1 := hDup k hk0
      have h2 : (G 0 * k.factorial) ^ 2 ≤ G k ^ 2 :=
        pow_le_pow_left₀ (by positivity) (hGk k) 2
      have h4 := succ_sq_le_four_pow k
      have hμ2 : 0 < μ ^ 2 := by positivity
      have hDk := hD k
      rw [one_div, ← mul_inv_rev, one_le_inv₀ (by positivity), mul_comm]
      have hk' : (μ ^ 2) ^ k ≤ k.factorial / K := by
        have := (div_le_div_iff₀ (by positivity : (0 : ℝ) < k.factorial) hK).1 hk
        rw [le_div_iff₀ hK]; linarith
      calc a * (μ ^ 2 / 4) ^ k * (((k : ℝ) + 1) ^ 2 * D k)
          ≤ a * (μ ^ 2 / 4) ^ k * (4 ^ k * ((9 / 4 + μ ^ 2) / G k ^ 2)) := by
            gcongr
        _ = K * (μ ^ 2) ^ k * (G 0 ^ 2 / G k ^ 2) := by
            simp only [K]; rw [div_pow]; field_simp
        _ ≤ K * (k.factorial / K) * (G 0 ^ 2 / G k ^ 2) := by gcongr
        _ = (k.factorial : ℝ) * G 0 ^ 2 / G k ^ 2 := by field_simp
        _ ≤ 1 := by
            rw [div_le_one (pow_pos (hG k) 2)]
            calc (k.factorial : ℝ) * G 0 ^ 2 ≤ (k.factorial : ℝ) ^ 2 * G 0 ^ 2 := by
                  gcongr; nlinarith
              _ = (G 0 * k.factorial) ^ 2 := by ring
              _ ≤ G k ^ 2 := h2
    have := ge_of_tendsto ht hev
    linarith
  -- `c_k ≤ 2 Γ(ν_k + 1)` for `k ≥ k₀`
  have hcG : ∀ k ≥ k₀, c k ≤ 2 * G k := fun k hk => by
    have hGk2 := hG k
    have hsD : 1 / (2 * G k) ≤ √(D k) := by
      rw [Real.le_sqrt' (by positivity)]
      calc (1 / (2 * G k)) ^ 2 = 1 / (4 * G k ^ 2) := by ring
        _ ≤ D k := hDlow k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
    have hsD0 : 0 < √(D k) := Real.sqrt_pos.2 (hD k)
    simp only [c]
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = 2 * G k * (1 / (2 * G k)) := by field_simp
      _ ≤ 2 * G k * √(D k) := by gcongr
      _ ≤ 2 * G k * (((k : ℝ) + 1) * √(D k)) := by
          gcongr; exact le_mul_of_one_le_left hsD0.le hk1
  -- radial bounds for `k ≥ k₀`, `0 ≤ s ≤ 1`
  have hrad : ∀ k ≥ k₀, ∀ s ∈ Icc (0 : ℝ) 1,
      G k * |modeRadialU n μ k s| ≤ 3 / 2 * s ^ k ∧
        G k * |modeRadialV n μ k s| ≤ |μ| * s ^ k := fun k hk s hs => by
    obtain ⟨-, ha, hb⟩ := hk₀ k hk (s ^ 2) ⟨by positivity, by nlinarith [hs.1, hs.2]⟩
    have hsk : s ^ (k + 1) ≤ s ^ k := pow_le_pow_of_le_one hs.1 hs.2 (by omega)
    constructor
    · rw [modeRadialU, abs_mul, abs_pow, abs_of_nonneg hs.1, mul_left_comm]
      nlinarith [pow_nonneg hs.1 k]
    · rw [modeRadialV, abs_neg, abs_mul, abs_pow, abs_of_nonneg hs.1, mul_left_comm]
      nlinarith [pow_nonneg hs.1 (k + 1), abs_nonneg μ]
  -- normal convergence
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_ι_mul_le (n := n)
  have hS0 : ∀ k, 0 ≤ sphericalHarmonicSupConst (n + 1) k := fun k => Real.sqrt_nonneg _
  choose Wc hWc using fun k => exists_bound_Icc (φ := fun s =>
    |modeRadialU n μ k s| + C * |modeRadialV n μ k s|)
    ((continuous_modeRadialU μ k).abs.add (continuous_const.mul (continuous_modeRadialV μ k).abs))
  have hN : NormalOnUnitBall fun k => diracEigenMode μ k (P k) := by
    intro ρ hρ
    set ρ' := max ρ 0
    have hρ'0 : 0 ≤ ρ' := le_max_right _ _
    have hρ'1 : ρ' < 1 := max_lt hρ one_pos
    refine ⟨fun k => (if k < k₀ then Wc k * (sphericalHarmonicSupConst (n + 1) k * c k) else 0) +
      2 * (3 / 2 + C * |μ|) * (ρ' ^ k * sphericalHarmonicSupConst (n + 1) k), ?_, fun k x hx => ?_⟩
    · refine (summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk => ?_).add
        ((summable_pow_mul_sphericalHarmonicSupConst (by omega) hρ'0 hρ'1).mul_left _)
      rw [Finset.mem_range] at hk
      simp [hk]
    obtain ⟨u, hu⟩ := exists_polar_unitSphere x
    have hs0 := euclideanNorm_nonneg x
    have hsρ : euclideanNorm x ≤ ρ' := hx.trans (le_max_left _ _)
    rw [hu]
    refine (norm_coord_diracEigenMode_le hC hC0 μ (hP k) _ u).trans ?_
    rw [hPn]
    have hpos : 0 ≤ 2 * (3 / 2 + C * |μ|) * (ρ' ^ k * sphericalHarmonicSupConst (n + 1) k) := by
      have := hS0 k; positivity
    by_cases hk : k < k₀
    · simp only [hk, ite_true]
      have h1 := hWc k _ ⟨hs0, by linarith⟩
      have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hS0 k) (hc k).le)
      linarith
    · simp only [hk, ite_false, zero_add]
      push Not at hk
      obtain ⟨h1, h2⟩ := hrad k hk _ ⟨hs0, by linarith⟩
      have hsk : euclideanNorm x ^ k ≤ ρ' ^ k := pow_le_pow_left₀ hs0 hsρ k
      have hGk := hG k
      have hX : G k * (|modeRadialU n μ k (euclideanNorm x)| + C *
          |modeRadialV n μ k (euclideanNorm x)|) ≤ (3 / 2 + C * |μ|) * ρ' ^ k := by
        have e1 := h1.trans (mul_le_mul_of_nonneg_left hsk (by norm_num : (0 : ℝ) ≤ 3 / 2))
        have e2 := h2.trans (mul_le_mul_of_nonneg_left hsk (abs_nonneg μ))
        calc G k * (|modeRadialU n μ k (euclideanNorm x)| + C *
              |modeRadialV n μ k (euclideanNorm x)|) = G k * |modeRadialU n μ k (euclideanNorm x)| +
              C * (G k * |modeRadialV n μ k (euclideanNorm x)|) := by ring
          _ ≤ 3 / 2 * ρ' ^ k + C * (|μ| * ρ' ^ k) :=
              add_le_add e1 (mul_le_mul_of_nonneg_left e2 hC0)
          _ = (3 / 2 + C * |μ|) * ρ' ^ k := by ring
      have hc2 := hcG k hk
      set Sk := sphericalHarmonicSupConst (n + 1) k
      set X := |modeRadialU n μ k (euclideanNorm x)| + C * |modeRadialV n μ k (euclideanNorm x)|
      have hX0 : 0 ≤ X := by positivity
      calc X * (Sk * c k) ≤ X * (Sk * (2 * G k)) := by gcongr; exact hS0 k
        _ = 2 * (G k * X) * Sk := by ring
        _ ≤ 2 * ((3 / 2 + C * |μ|) * ρ' ^ k) * Sk := by gcongr; exact hS0 k
        _ = 2 * (3 / 2 + C * |μ|) * (ρ' ^ k * Sk) := by ring
  -- the energy
  choose Wq hWq using fun k => exists_bound_Icc (φ := fun s =>
    modeRadialU n μ k s ^ 2 + modeRadialV n μ k s ^ 2)
    (((continuous_modeRadialU μ k).pow 2).add ((continuous_modeRadialV μ k).pow 2))
  set e : ℕ → ℝ := fun k => (if k < k₀ then Wq k * c k ^ 2 else 0) +
    4 * (9 / 4 + μ ^ 2) * (1 / ((k : ℝ) + 1) ^ 2)
  have he0 : ∀ k, 0 ≤ e k := fun k => by
    have hW0 : 0 ≤ Wq k := (by positivity : (0 : ℝ) ≤ _).trans (hWq k 0 ⟨le_rfl, zero_le_one⟩)
    simp only [e]
    split_ifs <;> positivity
  have hes : Summable e := by
    refine (summable_of_ne_finset_zero (s := Finset.range k₀) fun k hk => ?_).add
      (((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2
        (by norm_num : 1 < 2))).mul_left (4 * (9 / 4 + μ ^ 2)) |>.congr fun k => by
          push_cast; ring)
    rw [Finset.mem_range] at hk
    simp [hk]
  have hE : ∀ R ∈ Ico (0 : ℝ) 1, ∀ t : Finset ℕ, ∑ k ∈ t, (modeRadialU n μ k R ^ 2 +
      modeRadialV n μ k R ^ 2) * ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2 ≤ ∑' k, e k := by
    intro R hR t
    refine (Finset.sum_le_sum fun k _ => ?_).trans (hes.sum_le_tsum t fun k _ => he0 k)
    have hpos : 0 ≤ 4 * (9 / 4 + μ ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by positivity
    by_cases hk : k < k₀
    · simp only [e, hk, ite_true]
      rw [hPn]
      have h1 := hWq k R ⟨hR.1, hR.2.le⟩
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg (c k))
      linarith
    · simp only [e, hk, ite_false, zero_add]
      push Not at hk
      obtain ⟨h1, h2⟩ := hrad k hk R ⟨hR.1, hR.2.le⟩
      have hRk : R ^ k ≤ 1 := pow_le_one₀ hR.1 hR.2.le
      have hGk := hG k
      have hu : (G k * |modeRadialU n μ k R|) ^ 2 ≤ (3 / 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hGk.le (abs_nonneg _)) (h1.trans (by nlinarith)) 2
      have hv : (G k * |modeRadialV n μ k R|) ^ 2 ≤ |μ| ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hGk.le (abs_nonneg _))
          (h2.trans (by nlinarith [abs_nonneg μ])) 2
      rw [mul_pow, sq_abs] at hu hv
      rw [sq_abs] at hv
      have huv : modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2 ≤ (9 / 4 + μ ^ 2) / G k ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      rw [hPn2]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hDl := hDlow k hk
      have hDk := hD k
      have hG2 : 0 < 4 * G k ^ 2 := mul_pos four_pos (pow_pos hGk 2)
      have hinv : 1 / (((k : ℝ) + 1) ^ 2 * D k) ≤ 4 * G k ^ 2 / ((k : ℝ) + 1) ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos (pow_pos hk1 2) hDk) (pow_pos hk1 2), one_mul]
        rw [div_le_iff₀ hG2] at hDl
        nlinarith [pow_pos hk1 2]
      calc (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2) * (1 / (((k : ℝ) + 1) ^ 2 * D k))
          ≤ (9 / 4 + μ ^ 2) / G k ^ 2 * (4 * G k ^ 2 / ((k : ℝ) + 1) ^ 2) :=
            mul_le_mul huv hinv (by positivity) (div_nonneg (by positivity) (pow_pos hGk 2).le)
        _ = 4 * (9 / 4 + μ ^ 2) * (1 / ((k : ℝ) + 1) ^ 2) := by field_simp
  exact ⟨P, hP, hN, isDiracEigenHardy_diracEigenModeSum hP hN hE, hsum1, hdiv1, hdiv2⟩

end CliffordAnalysis
