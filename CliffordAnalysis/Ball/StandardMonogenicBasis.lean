/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.HarmonicOrthonormalBasis
public import CliffordAnalysis.Spherical.LaplaceBeltrami
public import CliffordAnalysis.Spherical.Moments
public import CliffordAnalysis.Spherical.Zonal

/-!
# The standard spherical harmonics of `S²` and a basis of the paravector-valued monogenics

[Del07, Remark 5, p. 1059], from its reference [12]: in `ℝ³`, applying `½ D̄ₓ` to the solid
forms `r^{n+1} U⁰_{n+1}, r^{n+1} U^m_{n+1}, r^{n+1} V^m_{n+1}` of the standard orthonormal basis
of the spherical harmonics of degree `n + 1` gives an orthogonal basis of the paravector-valued
monogenics `M⁺(ℝ³; ℝ ⊕ ē₀ℝ^{0,2}; n)` for the real part of the ball pairing. The source prints
`½ Dₓ`, `Dₓ = ē₀ ∂ₓ`; it is read as its conjugate `D̄ₓ`, the operator that maps harmonics to
monogenics (`Dₓ D̄ₓ = Δ`), which on real `h` is `(∂ₓ h) ē₀`, the map of [Del07, Remark 7 (iii)]
(`ballParavectorMonogenicBasis`).

The polar axis is `x₀`. The standard harmonics of degree `N` and order `m ≤ N` are
`Q_{N−m,m} Re (x₁ + i x₂)^m` and `Q_{N−m,m} Im (x₁ + i x₂)^m` (`standardHarmonic`), the solid forms
of `P_N^m(cos θ) cos mφ` and `P_N^m(cos θ) sin mφ`, where
`Q_{L,m} = ∑_k c_k x₀^{L−2k} (x₁² + x₂²)^k` with `c₀ = 1`,
`c_{k+1} = −c_k (L − 2k)(L − 2k − 1)/(4(k + 1)(k + m + 1))` (`axialFactor`) is the associated
Legendre factor; the source does not fix the normalization or sign of its basis, and here each is
divided by its positive `L²(S²)` norm.

* `scalarLaplacian_axialFactor_mul`: `Q_{L,m} u` is harmonic for every `u` harmonic, homogeneous
  of degree `m` and free of `x₀`, from `Δ(x₀ᵃ Wᵇ u) = u (a(a − 1) x₀ᵃ⁻² Wᵇ + 4b(b + m) x₀ᵃ Wᵇ⁻¹)`
  (`scalarLaplacian_X_pow_mul_axialRadiusSq_pow_mul`), `W = x₁² + x₂²`; `(x₁ + i x₂)^m` is
  harmonic by the Cauchy–Riemann equations (`scalarLaplacian_spatialPlane`).
* `spherePolyPairing_rotating`: the rotations about the `x₀`-axis (`axisRotation`) turn
  `(Q Re, Q Im)` by `mα` and preserve the pairing `∫_{S²} f g dσ`; rotating by `π/(m + m')` and
  `π/(m − m')` gives the relations among the four pairings of two such pairs, so
  **the standard harmonics are pairwise orthogonal** (`spherePolyPairing_standardHarmonic`) and
  `‖V^m‖ = ‖U^m‖` for `m ≥ 1`.
* `sphereScalarInner_standardOrthonormalHarmonic`: the normalized family
  (`standardOrthonormalHarmonic`), indexed by `StandardIndex N = Unit ⊕ (Fin N × Bool)`, is
  orthonormal in `L²(S²)`, and **there are `2N + 1` spherical harmonics of degree `N` on `S²`**
  (`finrank_sphericalHarmonic_sphere_two_eq`), so it is a basis.
* `standardParavectorMonogenicBasis`: **[Del07, Remark 5]**, `D̄ₓ Y/√(n + 1)` for the standard
  orthonormal harmonics `Y` of degree `n + 1` is a basis of the paravector-valued monogenics of
  degree `n` in `ℝ³`, orthonormal (so orthogonal, as the source states) for the real part of
  `(f, g)_B = ∫_B f̄ g`
  (`cliffordScalarCoord_gegenbauerInner_standardParavectorMonogenicBasis`); the source's `½ D̄ₓ Y`
  differ by the positive factors `√(n + 1)/2`.
-/

@[expose] public section

noncomputable section

open MvPolynomial MeasureTheory

namespace CliffordAnalysis

/-- Real polynomials on `ℝ³`. -/
local notation "ℝ[X₀₁₂]" => MvPolynomial (Fin 3) ℝ

/-! ### The powers of `x₁ + i x₂` -/

/-- `(Re, Im) (x₁ + i x₂)^m` as real polynomials on `ℝ³`: `Scalar/PlaneHarmonic.lean`'s
`planePow` in the variables `x₁, x₂` of `ℝ³`. -/
def spatialPlanePair : ℕ → ℝ[X₀₁₂] × ℝ[X₀₁₂]
  | 0 => (1, 0)
  | m + 1 => (X 1 * (spatialPlanePair m).1 - X 2 * (spatialPlanePair m).2,
      X 2 * (spatialPlanePair m).1 + X 1 * (spatialPlanePair m).2)

/-- `Re (x₁ + i x₂)^m`. -/
def spatialPlaneRe (m : ℕ) : ℝ[X₀₁₂] := (spatialPlanePair m).1

/-- `Im (x₁ + i x₂)^m`. -/
def spatialPlaneIm (m : ℕ) : ℝ[X₀₁₂] := (spatialPlanePair m).2

theorem spatialPlaneRe_succ (m : ℕ) :
    spatialPlaneRe (m + 1) = X 1 * spatialPlaneRe m - X 2 * spatialPlaneIm m := rfl

theorem spatialPlaneIm_succ (m : ℕ) :
    spatialPlaneIm (m + 1) = X 2 * spatialPlaneRe m + X 1 * spatialPlaneIm m := rfl

theorem pderiv_zero_spatialPlane (m : ℕ) :
    pderiv 0 (spatialPlaneRe m) = 0 ∧ pderiv 0 (spatialPlaneIm m) = 0 := by
  induction m with
  | zero => simp [spatialPlaneRe, spatialPlaneIm, spatialPlanePair]
  | succ m ih =>
    rw [spatialPlaneRe_succ, spatialPlaneIm_succ]
    simp [ih.1, ih.2, pderiv_X]

/-- The Cauchy–Riemann equations for `(x₁ + i x₂)^m`. -/
theorem pderiv_spatialPlane_cauchyRiemann (m : ℕ) :
    pderiv 1 (spatialPlaneRe m) = pderiv 2 (spatialPlaneIm m) ∧
      pderiv 2 (spatialPlaneRe m) = -pderiv 1 (spatialPlaneIm m) := by
  induction m with
  | zero => simp [spatialPlaneRe, spatialPlaneIm, spatialPlanePair]
  | succ m ih =>
    rw [spatialPlaneRe_succ, spatialPlaneIm_succ]
    simp only [map_sub, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul]
    simp
    constructor
    · rw [ih.1]; ring_nf; rw [ih.2]; ring
    · rw [ih.2]; ring_nf; rw [← ih.1]

theorem isHomogeneous_spatialPlane (m : ℕ) :
    (spatialPlaneRe m).IsHomogeneous m ∧ (spatialPlaneIm m).IsHomogeneous m := by
  induction m with
  | zero =>
    simp [spatialPlaneRe, spatialPlaneIm, spatialPlanePair, isHomogeneous_one, isHomogeneous_zero]
  | succ m ih =>
    rw [spatialPlaneRe_succ, spatialPlaneIm_succ]
    have hX : ∀ i : Fin 3, (X i : ℝ[X₀₁₂]).IsHomogeneous 1 := fun i => isHomogeneous_X ℝ i
    refine ⟨?_, ?_⟩
    · have h1 := (hX 1).mul ih.1
      have h2 := (hX 2).mul ih.2
      rw [add_comm 1 m] at h1 h2
      exact h1.sub h2
    · have h1 := (hX 2).mul ih.1
      have h2 := (hX 1).mul ih.2
      rw [add_comm 1 m] at h1 h2
      exact h1.add h2

/-- `(x₁ + i x₂)^m` is harmonic. -/
theorem scalarLaplacian_spatialPlane (m : ℕ) :
    scalarLaplacian (spatialPlaneRe m) = 0 ∧ scalarLaplacian (spatialPlaneIm m) = 0 := by
  induction m with
  | zero => simp [spatialPlaneRe, spatialPlaneIm, spatialPlanePair, scalarLaplacian_apply]
  | succ m ih =>
    rw [spatialPlaneRe_succ, spatialPlaneIm_succ]
    have hΓ : ∀ (i : Fin 3) (u : ℝ[X₀₁₂]), scalarGradientPairing (X i) u = pderiv i u := by
      intro i u
      simp [scalarGradientPairing, pderiv_X, Pi.single_apply]
    have hCR := pderiv_spatialPlane_cauchyRiemann m
    simp only [map_sub, map_add, scalarLaplacian_mul, scalarLaplacian_X, hΓ, ih.1, ih.2, mul_zero,
      zero_add, add_zero]
    constructor
    · rw [hCR.1]; ring
    · rw [hCR.2]; ring

/-! ### Harmonicity of `Q(x₀, x₁² + x₂²) u` -/

/-- `Γ(u v, w) = u Γ(v, w) + v Γ(u, w)`. -/
theorem scalarGradientPairing_mul_left {n : ℕ} (u v w : MvPolynomial (Fin n) ℝ) :
    scalarGradientPairing (u * v) w =
      u * scalarGradientPairing v w + v * scalarGradientPairing u w := by
  simp only [scalarGradientPairing, Derivation.leibniz, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Γ(W, u) = 2 m u` for `u` of degree `m` free of `x₀`, `W = x₁² + x₂²`. -/
theorem scalarGradientPairing_axialRadiusSq_of_isHomogeneous {m : ℕ} {u : ℝ[X₀₁₂]}
    (hu : u.IsHomogeneous m) (h0 : pderiv 0 u = 0) :
    scalarGradientPairing (axialRadiusSq 0) u = 2 * (m : ℝ[X₀₁₂]) * u := by
  have he := hu.sum_X_mul_pderiv
  simp only [scalarGradientPairing, pderiv_axialRadiusSq]
  rw [Fin.sum_univ_three] at he ⊢
  simp only [h0, mul_zero, zero_add, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, sub_zero] at he ⊢
  rw [nsmul_eq_mul] at he
  linear_combination 2 * he

@[deprecated (since := "2026-11-18")]
alias scalarGradientPairing_axialRadiusSquared_of_isHomogeneous :=
  scalarGradientPairing_axialRadiusSq_of_isHomogeneous

/-- **The Laplacian of `x₀ᵃ Wᵇ u`**, `u` harmonic, homogeneous of degree `m`, free of `x₀`:
`u (a(a − 1) x₀ᵃ⁻² Wᵇ + 4b(b + m) x₀ᵃ Wᵇ⁻¹)`. -/
theorem scalarLaplacian_X_pow_mul_axialRadiusSq_pow_mul {m : ℕ} {u : ℝ[X₀₁₂]}
    (hu : u.IsHomogeneous m) (h0 : pderiv 0 u = 0) (hΔ : scalarLaplacian u = 0) (a b : ℕ) :
    scalarLaplacian (X 0 ^ a * axialRadiusSq 0 ^ b * u) =
      u * ((a : ℝ[X₀₁₂]) * ((a : ℝ[X₀₁₂]) - 1) * X 0 ^ (a - 2) *
          axialRadiusSq 0 ^ b +
        4 * (b : ℝ[X₀₁₂]) * ((b : ℝ[X₀₁₂]) + (m : ℝ[X₀₁₂])) * X 0 ^ a *
          axialRadiusSq 0 ^ (b - 1)) := by
  rw [scalarLaplacian_mul, hΔ, scalarLaplacian_X_pow_mul_axialRadiusSq_pow,
    scalarGradientPairing_mul_left, scalarGradientPairing_pow_left, scalarGradientPairing_pow_left,
    scalarGradientPairing_axialRadiusSq_of_isHomogeneous hu h0]
  have hX0 : scalarGradientPairing (X 0 : ℝ[X₀₁₂]) u = 0 := by
    simp [scalarGradientPairing, pderiv_X, Pi.single_apply, h0]
  rw [hX0]
  push_cast
  ring

@[deprecated (since := "2026-11-18")]
alias scalarLaplacian_X_pow_mul_axialRadiusSquared_pow_mul :=
  scalarLaplacian_X_pow_mul_axialRadiusSq_pow_mul

/-! ### The associated Legendre factor -/

/-- The coefficients of the axial factor: `c₀ = 1`,
`c_{k+1} = −c_k (L − 2k)(L − 2k − 1)/(4(k + 1)(k + m + 1))`. -/
def axialCoeff (L m : ℕ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => -axialCoeff L m k * (((L - 2 * k : ℕ) : ℝ) * ((L - 2 * k - 1 : ℕ) : ℝ)) /
      (4 * ((k : ℝ) + 1) * ((k : ℝ) + m + 1))

/-- The axial factor `Q_{L,m} = ∑_k c_k x₀^{L−2k} Wᵏ`, `W = x₁² + x₂²`. -/
def axialFactor (L m : ℕ) : ℝ[X₀₁₂] :=
  ∑ k ∈ Finset.range (L + 1), C (axialCoeff L m k) * X 0 ^ (L - 2 * k) * axialRadiusSq 0 ^ k

/-- **`Q_{L,m} u` is harmonic** for `u` harmonic of degree `m` free of `x₀`. -/
theorem scalarLaplacian_axialFactor_mul {L m : ℕ} {u : ℝ[X₀₁₂]}
    (hu : u.IsHomogeneous m) (h0 : pderiv 0 u = 0) (hΔ : scalarLaplacian u = 0) :
    scalarLaplacian (axialFactor L m * u) = 0 := by
  have hterm := scalarLaplacian_X_pow_mul_axialRadiusSq_pow_mul hu h0 hΔ
  simp only [axialFactor, Finset.sum_mul, map_sum]
  have : ∀ k ∈ Finset.range (L + 1), scalarLaplacian (C (axialCoeff L m k) * X 0 ^ (L - 2 * k) *
      axialRadiusSq 0 ^ k * u) = C (axialCoeff L m k) * scalarLaplacian (X 0 ^ (L - 2 * k) *
        axialRadiusSq 0 ^ k * u) := fun k _ => by
    rw [show C (axialCoeff L m k) * X 0 ^ (L - 2 * k) * axialRadiusSq 0 ^ k * u =
      axialCoeff L m k • (X 0 ^ (L - 2 * k) * axialRadiusSq 0 ^ k * u) by
        rw [smul_eq_C_mul]; ring, map_smul, smul_eq_C_mul]
  rw [Finset.sum_congr rfl this]
  simp_rw [hterm]
  -- factor out `u`
  have hfac : ∀ k ∈ Finset.range (L + 1), C (axialCoeff L m k) * (u * ((((L - 2 * k : ℕ) : ℕ) :
      ℝ[X₀₁₂]) * ((((L - 2 * k : ℕ) : ℕ) : ℝ[X₀₁₂]) - 1) * X 0 ^ (L - 2 * k - 2) *
        axialRadiusSq 0 ^ k + 4 * (k : ℝ[X₀₁₂]) * ((k : ℝ[X₀₁₂]) +
          (m : ℝ[X₀₁₂])) * X 0 ^ (L - 2 * k) * axialRadiusSq 0 ^ (k - 1))) =
      u * (C (axialCoeff L m k * (((L - 2 * k : ℕ) : ℝ) * ((L - 2 * k - 1 : ℕ) : ℝ))) *
        X 0 ^ (L - 2 * k - 2) * axialRadiusSq 0 ^ k) +
      u * (C (axialCoeff L m k * (4 * (k : ℝ) * ((k : ℝ) + m))) * X 0 ^ (L - 2 * k) *
        axialRadiusSq 0 ^ (k - 1)) := fun k _ => by
    have hnat : (((L - 2 * k : ℕ) : ℝ[X₀₁₂]) * (((L - 2 * k : ℕ) : ℝ[X₀₁₂]) - 1)) =
        ((L - 2 * k : ℕ) : ℝ[X₀₁₂]) * ((L - 2 * k - 1 : ℕ) : ℝ[X₀₁₂]) := by
      rcases Nat.eq_zero_or_pos (L - 2 * k) with h | h
      · rw [h]; simp
      · rw [Nat.cast_sub (by omega : 1 ≤ L - 2 * k)]; simp
    rw [hnat]
    simp only [map_mul, map_natCast, map_add, map_ofNat]
    ring
  rw [Finset.sum_congr rfl hfac, Finset.sum_add_distrib, Finset.sum_range_succ,
    Finset.sum_range_succ' (fun k => u * (C (axialCoeff L m k * (4 * (k : ℝ) * ((k : ℝ) + m))) *
      X 0 ^ (L - 2 * k) * axialRadiusSq 0 ^ (k - 1)))]
  simp only [CharP.cast_eq_zero, mul_zero, zero_mul, map_zero, add_zero]
  rw [show L - 2 * L = 0 by omega]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, map_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [show L - 2 * (j + 1) = L - 2 * j - 2 by omega, show j + 1 - 1 = j by omega, ← mul_add,
    ← add_mul, ← add_mul, ← map_add]
  have hrec : axialCoeff L m j * (((L - 2 * j : ℕ) : ℝ) * ((L - 2 * j - 1 : ℕ) : ℝ)) +
      axialCoeff L m (j + 1) * (4 * ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) + m)) = 0 := by
    simp only [axialCoeff]
    have hd : (4 * ((j : ℝ) + 1) * ((j : ℝ) + m + 1)) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rw [hrec, map_zero, zero_mul, zero_mul, mul_zero]

/-! ### Rotations about the `x₀`-axis -/

/-- The rotation of `ℝ³` by `α` about the `x₀`-axis. -/
def axisRotation (α : ℝ) : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨!![1, 0, 0; 0, Real.cos α, -Real.sin α; 0, Real.sin α, Real.cos α], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      nlinarith [Real.sin_sq_add_cos_sq α]⟩

theorem scalarLinearSubst_axisRotation_X (α : ℝ) :
    scalarLinearSubst (orthogonalMatrix (axisRotation α)) (X 0) = X 0 ∧
    scalarLinearSubst (orthogonalMatrix (axisRotation α)) (X 1) =
      C (Real.cos α) * X 1 - C (Real.sin α) * X 2 ∧
    scalarLinearSubst (orthogonalMatrix (axisRotation α)) (X 2) =
      C (Real.sin α) * X 1 + C (Real.cos α) * X 2 := by
  simp only [scalarLinearSubst_X, orthogonalMatrix, axisRotation, Fin.sum_univ_three]
  simp [sub_eq_add_neg]

theorem scalarLinearSubst_axisRotation_axialRadiusSq (α : ℝ) :
    scalarLinearSubst (orthogonalMatrix (axisRotation α)) (axialRadiusSq 0) =
      axialRadiusSq 0 := by
  rw [axialRadiusSq, map_sub, scalarLinearSubst_scalarRadiusSq, map_pow,
    (scalarLinearSubst_axisRotation_X α).1]

@[deprecated (since := "2026-11-18")]
alias scalarLinearSubst_axisRotation_axialRadiusSquared :=
  scalarLinearSubst_axisRotation_axialRadiusSq

/-- **The rotation turns `(x₁ + i x₂)^m` by `mα`**. -/
theorem scalarLinearSubst_axisRotation_spatialPlane (α : ℝ) (m : ℕ) :
    scalarLinearSubst (orthogonalMatrix (axisRotation α)) (spatialPlaneRe m) =
      C (Real.cos (m * α)) * spatialPlaneRe m - C (Real.sin (m * α)) * spatialPlaneIm m ∧
    scalarLinearSubst (orthogonalMatrix (axisRotation α)) (spatialPlaneIm m) =
      C (Real.sin (m * α)) * spatialPlaneRe m + C (Real.cos (m * α)) * spatialPlaneIm m := by
  obtain ⟨-, h1, h2⟩ := scalarLinearSubst_axisRotation_X α
  induction m with
  | zero => simp [spatialPlaneRe, spatialPlaneIm, spatialPlanePair]
  | succ m ih =>
    rw [spatialPlaneRe_succ, spatialPlaneIm_succ, map_sub, map_add, map_mul, map_mul, map_mul,
      map_mul, h1, h2, ih.1, ih.2]
    have hc : Real.cos (((m + 1 : ℕ) : ℝ) * α) =
        Real.cos α * Real.cos (m * α) - Real.sin α * Real.sin (m * α) := by
      rw [show ((m + 1 : ℕ) : ℝ) * α = α + m * α by push_cast; ring, Real.cos_add]
    have hs : Real.sin (((m + 1 : ℕ) : ℝ) * α) =
        Real.sin α * Real.cos (m * α) + Real.cos α * Real.sin (m * α) := by
      rw [show ((m + 1 : ℕ) : ℝ) * α = α + m * α by push_cast; ring, Real.sin_add]
    rw [hc, hs]
    simp only [map_sub, map_add, map_mul]
    constructor <;> ring

theorem scalarLinearSubst_axisRotation_axialFactor (α : ℝ) (L m : ℕ) :
    scalarLinearSubst (orthogonalMatrix (axisRotation α)) (axialFactor L m) = axialFactor L m := by
  simp only [axialFactor, map_sum, map_mul, map_pow, scalarLinearSubst_C,
    (scalarLinearSubst_axisRotation_X α).1, scalarLinearSubst_axisRotation_axialRadiusSq]

/-! ### The pairing on `S²` -/

/-- The real pairing `P(f, g) = ∫_{S²} f g dσ` of two polynomials. -/
def spherePolyPairing (f g : ℝ[X₀₁₂]) : ℝ :=
  ∫ ω, scalarSphereRestrict 3 f ω * scalarSphereRestrict 3 g ω ∂sphereMeasure 3

theorem integrable_scalarSphereRestrict_mul (f g : ℝ[X₀₁₂]) :
    Integrable (fun ω => scalarSphereRestrict 3 f ω * scalarSphereRestrict 3 g ω)
      (sphereMeasure 3) :=
  Continuous.integrable_of_hasCompactSupport
    ((continuous_scalarSphereRestrict f).mul (continuous_scalarSphereRestrict g))
    (HasCompactSupport.of_compactSpace _)

theorem spherePolyPairing_comm (f g : ℝ[X₀₁₂]) :
    spherePolyPairing f g = spherePolyPairing g f := by
  simp only [spherePolyPairing, mul_comm]

theorem spherePolyPairing_add_left (a b : ℝ) (u v w : ℝ[X₀₁₂]) :
    spherePolyPairing (C a * u + C b * v) w =
      a * spherePolyPairing u w + b * spherePolyPairing v w := by
  simp only [spherePolyPairing, ← smul_eq_C_mul, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, mul_assoc]
  rw [integral_add ((integrable_scalarSphereRestrict_mul u w).const_mul a)
    ((integrable_scalarSphereRestrict_mul v w).const_mul b), integral_const_mul, integral_const_mul]

theorem spherePolyPairing_add_right (a b : ℝ) (u v w : ℝ[X₀₁₂]) :
    spherePolyPairing w (C a * u + C b * v) =
      a * spherePolyPairing w u + b * spherePolyPairing w v := by
  rw [spherePolyPairing_comm, spherePolyPairing_add_left, spherePolyPairing_comm u,
    spherePolyPairing_comm v]

theorem spherePolyPairing_axisRotation (α : ℝ) (f g : ℝ[X₀₁₂]) :
    spherePolyPairing (scalarLinearSubst (orthogonalMatrix (axisRotation α)) f)
      (scalarLinearSubst (orthogonalMatrix (axisRotation α)) g) = spherePolyPairing f g := by
  simp only [spherePolyPairing, scalarSphereRestrict_scalarLinearSubst]
  exact integral_comp_orthogonalSphereHomeomorph (axisRotation α)
    (fun ω => scalarSphereRestrict 3 f ω * scalarSphereRestrict 3 g ω)

/-- **The pairings of two rotating pairs**: if `(f, g)` turns by `mα` and `(f', g')` by `m'α` under
the rotations about the `x₀`-axis, then `P(f, f') = P(g, g')` and `P(f, g') = −P(g, f')` when
`m + m' ≠ 0`, and `P(f, f') = −P(g, g')`, `P(f, g') = P(g, f')` when `m ≠ m'`. -/
theorem spherePolyPairing_rotating {m m' : ℕ} {f g f' g' : ℝ[X₀₁₂]}
    (hf : ∀ α, scalarLinearSubst (orthogonalMatrix (axisRotation α)) f =
      C (Real.cos (m * α)) * f - C (Real.sin (m * α)) * g)
    (hg : ∀ α, scalarLinearSubst (orthogonalMatrix (axisRotation α)) g =
      C (Real.sin (m * α)) * f + C (Real.cos (m * α)) * g)
    (hf' : ∀ α, scalarLinearSubst (orthogonalMatrix (axisRotation α)) f' =
      C (Real.cos (m' * α)) * f' - C (Real.sin (m' * α)) * g')
    (hg' : ∀ α, scalarLinearSubst (orthogonalMatrix (axisRotation α)) g' =
      C (Real.sin (m' * α)) * f' + C (Real.cos (m' * α)) * g') :
    (m + m' ≠ 0 → spherePolyPairing f f' = spherePolyPairing g g' ∧
        spherePolyPairing f g' = -spherePolyPairing g f') ∧
      (m ≠ m' → spherePolyPairing f f' = -spherePolyPairing g g' ∧
        spherePolyPairing f g' = spherePolyPairing g f') := by
  -- the four relations at an angle `α`
  have hsub : ∀ (a b : ℝ) (u v : ℝ[X₀₁₂]), C a * u - C b * v = C a * u + C (-b) * v :=
    fun a b u v => by rw [map_neg]; ring
  have rel : ∀ α : ℝ,
      let c := Real.cos (m * α); let s := Real.sin (m * α)
      let c' := Real.cos (m' * α); let s' := Real.sin (m' * α)
      spherePolyPairing f f' = c * c' * spherePolyPairing f f' - c * s' * spherePolyPairing f g' -
          s * c' * spherePolyPairing g f' + s * s' * spherePolyPairing g g' ∧
      spherePolyPairing f g' = c * s' * spherePolyPairing f f' + c * c' * spherePolyPairing f g' -
          s * s' * spherePolyPairing g f' - s * c' * spherePolyPairing g g' ∧
      spherePolyPairing g f' = s * c' * spherePolyPairing f f' - s * s' * spherePolyPairing f g' +
          c * c' * spherePolyPairing g f' - c * s' * spherePolyPairing g g' ∧
      spherePolyPairing g g' = s * s' * spherePolyPairing f f' + s * c' * spherePolyPairing f g' +
          c * s' * spherePolyPairing g f' + c * c' * spherePolyPairing g g' := by
    intro α
    simp only
    have e1 := spherePolyPairing_axisRotation α f f'
    have e2 := spherePolyPairing_axisRotation α f g'
    have e3 := spherePolyPairing_axisRotation α g f'
    have e4 := spherePolyPairing_axisRotation α g g'
    rw [hf, hf', hsub, hsub, spherePolyPairing_add_left, spherePolyPairing_add_right,
      spherePolyPairing_add_right] at e1
    rw [hf, hg', hsub, spherePolyPairing_add_left, spherePolyPairing_add_right,
      spherePolyPairing_add_right] at e2
    rw [hg, hf', hsub, spherePolyPairing_add_left, spherePolyPairing_add_right,
      spherePolyPairing_add_right] at e3
    rw [hg, hg', spherePolyPairing_add_left, spherePolyPairing_add_right,
      spherePolyPairing_add_right] at e4
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- rotate by `π/(m + m')`
    set α : ℝ := Real.pi / ((m : ℝ) + m') with hα
    have hm : ((m : ℝ) + m') ≠ 0 := by exact_mod_cast h
    have hsum : (m : ℝ) * α + m' * α = Real.pi := by rw [hα]; field_simp
    obtain ⟨r1, r2, r3, r4⟩ := rel α
    have hc : Real.cos (m * α) * Real.cos (m' * α) - Real.sin (m * α) * Real.sin (m' * α) = -1 := by
      rw [← Real.cos_add, hsum, Real.cos_pi]
    have hs : Real.sin (m * α) * Real.cos (m' * α) + Real.cos (m * α) * Real.sin (m' * α) = 0 := by
      rw [← Real.sin_add, hsum, Real.sin_pi]
    constructor
    · linear_combination (r1 - r4 + (spherePolyPairing f f' - spherePolyPairing g g') * hc -
        (spherePolyPairing f g' + spherePolyPairing g f') * hs) / 2
    · linear_combination (r2 + r3 + (spherePolyPairing f g' + spherePolyPairing g f') * hc +
        (spherePolyPairing f f' - spherePolyPairing g g') * hs) / 2
  · set α : ℝ := Real.pi / ((m : ℝ) - m') with hα
    have hm : ((m : ℝ) - m') ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
    have hdiff : (m : ℝ) * α - m' * α = Real.pi := by rw [hα]; field_simp
    obtain ⟨r1, r2, r3, r4⟩ := rel α
    have hc : Real.cos (m * α) * Real.cos (m' * α) + Real.sin (m * α) * Real.sin (m' * α) = -1 := by
      rw [← Real.cos_sub, hdiff, Real.cos_pi]
    have hs : Real.sin (m * α) * Real.cos (m' * α) - Real.cos (m * α) * Real.sin (m' * α) = 0 := by
      rw [← Real.sin_sub, hdiff, Real.sin_pi]
    constructor
    · linear_combination (r1 + r4 + (spherePolyPairing f f' + spherePolyPairing g g') * hc +
        (spherePolyPairing f g' - spherePolyPairing g f') * hs) / 2
    · linear_combination (r2 - r3 + (spherePolyPairing f g' - spherePolyPairing g f') * hc -
        (spherePolyPairing f f' + spherePolyPairing g g') * hs) / 2

/-! ### The standard harmonics -/

theorem axialRadiusSq_zero_three :
    axialRadiusSq (0 : Fin 3) = X 1 ^ 2 + X 2 ^ 2 := by
  rw [axialRadiusSq, scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, Fin.sum_univ_three]; ring

@[deprecated (since := "2026-11-18")]
alias axialRadiusSquared_zero_three := axialRadiusSq_zero_three

theorem axialCoeff_eq_zero {L m k : ℕ} (hk : L < 2 * k) : axialCoeff L m k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [axialCoeff]
    by_cases h : L < 2 * k
    · rw [ih h]; simp
    · rcases (by omega : L - 2 * k = 0 ∨ L - 2 * k - 1 = 0) with h' | h' <;> rw [h'] <;> simp

theorem isHomogeneous_axialFactor (L m : ℕ) : (axialFactor L m).IsHomogeneous L := by
  refine IsHomogeneous.sum _ _ _ fun k _ => ?_
  by_cases h : L < 2 * k
  · rw [axialCoeff_eq_zero h, map_zero, zero_mul, zero_mul]; exact isHomogeneous_zero _ _ _
  · have hW : (axialRadiusSq 0 : ℝ[X₀₁₂]).IsHomogeneous 2 := by
      rw [axialRadiusSq_zero_three]
      exact ((isHomogeneous_X ℝ 1).pow 2).add ((isHomogeneous_X ℝ 2).pow 2)
    have := ((isHomogeneous_C (Fin 3) (axialCoeff L m k)).mul
      ((isHomogeneous_X ℝ 0).pow (L - 2 * k))).mul (hW.pow k)
    convert this using 1; omega

theorem eval_axialFactor (L m : ℕ) : eval ![1, 0, 0] (axialFactor L m) = 1 := by
  rw [axialFactor, map_sum, Finset.sum_eq_single 0]
  · simp [axialCoeff, axialRadiusSq_zero_three]
  · intro k _ hk
    simp [axialRadiusSq_zero_three, zero_pow hk]
  · simp

theorem eval_spatialPlane (m : ℕ) :
    eval ![0, 1, 0] (spatialPlaneRe m) = 1 ∧ eval ![0, 1, 0] (spatialPlaneIm m) = 0 := by
  induction m with
  | zero => simp [spatialPlaneRe, spatialPlaneIm, spatialPlanePair]
  | succ m ih => rw [spatialPlaneRe_succ, spatialPlaneIm_succ]; simp [ih.1, ih.2]

theorem spatialPlaneIm_zero : spatialPlaneIm 0 = 0 := rfl

/-- The standard spherical harmonics on `S²`: `Q_{N−m,m} Re (x₁ + i x₂)^m` and
`Q_{N−m,m} Im (x₁ + i x₂)^m`, the solid forms of `P_N^m(cos θ) cos mφ` and `P_N^m(cos θ) sin mφ`. -/
def standardHarmonic (N m : ℕ) (b : Bool) : ℝ[X₀₁₂] :=
  axialFactor (N - m) m * (if b then spatialPlaneIm m else spatialPlaneRe m)

theorem standardHarmonic_mem {N m : ℕ} (hm : m ≤ N) (b : Bool) :
    standardHarmonic N m b ∈ scalarHarmonicSubmodule 3 N := by
  have hh : (if b then spatialPlaneIm m else spatialPlaneRe m).IsHomogeneous m := by
    cases b <;> simp [isHomogeneous_spatialPlane m]
  have h0 : pderiv 0 (if b then spatialPlaneIm m else spatialPlaneRe m) = 0 := by
    cases b <;> simp [pderiv_zero_spatialPlane m]
  have hΔ : scalarLaplacian (if b then spatialPlaneIm m else spatialPlaneRe m) = 0 := by
    cases b <;> simp [scalarLaplacian_spatialPlane m]
  refine ⟨?_, ?_⟩
  · have := (isHomogeneous_axialFactor (N - m) m).mul hh
    rw [Nat.sub_add_cancel hm] at this
    exact this
  · exact scalarLaplacian_axialFactor_mul hh h0 hΔ

theorem standardHarmonic_rotate (N m : ℕ) (α : ℝ) :
    scalarLinearSubst (orthogonalMatrix (axisRotation α)) (standardHarmonic N m false) =
      C (Real.cos (m * α)) * standardHarmonic N m false -
        C (Real.sin (m * α)) * standardHarmonic N m true ∧
    scalarLinearSubst (orthogonalMatrix (axisRotation α)) (standardHarmonic N m true) =
      C (Real.sin (m * α)) * standardHarmonic N m false +
        C (Real.cos (m * α)) * standardHarmonic N m true := by
  simp only [standardHarmonic, map_mul, scalarLinearSubst_axisRotation_axialFactor,
    (scalarLinearSubst_axisRotation_spatialPlane α m).1,
    (scalarLinearSubst_axisRotation_spatialPlane α m).2, Bool.false_eq_true, ↓reduceIte]
  constructor <;> ring

theorem standardHarmonic_ne_zero (N m : ℕ) : standardHarmonic N m false ≠ 0 := by
  rw [standardHarmonic]
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · have := eval_axialFactor (N - m) m; rw [h, map_zero] at this; exact zero_ne_one this
  · have := (eval_spatialPlane m).1; simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [h, map_zero] at this; exact zero_ne_one this

/-- **The standard harmonics are pairwise orthogonal on `S²`.** -/
theorem spherePolyPairing_standardHarmonic {N m m' : ℕ} {b b' : Bool} (h : (m, b) ≠ (m', b')) :
    spherePolyPairing (standardHarmonic N m b) (standardHarmonic N m' b') = 0 := by
  have R := spherePolyPairing_rotating (fun α => (standardHarmonic_rotate N m α).1)
    (fun α => (standardHarmonic_rotate N m α).2) (fun α => (standardHarmonic_rotate N m' α).1)
    (fun α => (standardHarmonic_rotate N m' α).2)
  by_cases hm : m = m'
  · subst hm
    have hb : b ≠ b' := fun hb => h (by rw [hb])
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0
      have hz : standardHarmonic N 0 true = 0 := by simp [standardHarmonic, spatialPlaneIm_zero]
      cases b <;> cases b' <;> simp_all [spherePolyPairing]
    · obtain ⟨-, h2⟩ := R.1 (by omega)
      rw [spherePolyPairing_comm (standardHarmonic N m true)] at h2
      cases b <;> cases b' <;> simp only [ne_eq, not_true_eq_false] at hb
      · linarith
      · rw [spherePolyPairing_comm]; linarith
  · obtain ⟨h1, h2⟩ := R.1 (by omega)
    obtain ⟨h3, h4⟩ := R.2 hm
    cases b <;> cases b' <;> linarith

theorem spherePolyPairing_standardHarmonic_true {N m : ℕ} (hm : 0 < m) :
    spherePolyPairing (standardHarmonic N m true) (standardHarmonic N m true) =
      spherePolyPairing (standardHarmonic N m false) (standardHarmonic N m false) :=
  ((spherePolyPairing_rotating (fun α => (standardHarmonic_rotate N m α).1)
    (fun α => (standardHarmonic_rotate N m α).2) (fun α => (standardHarmonic_rotate N m α).1)
    (fun α => (standardHarmonic_rotate N m α).2)).1 (by omega)).1.symm

theorem spherePolyPairing_self_pos {d : ℕ} {p : ℝ[X₀₁₂]} (hp : p.IsHomogeneous d)
    (hp0 : p ≠ 0) : 0 < spherePolyPairing p p := by
  rw [spherePolyPairing, ← sphereScalarInner_ofMvPolynomial]
  exact sphereScalarInner_self_pos (continuous_sphereCoordinates_sphereRestrict _) fun h =>
    hp0 (ofMvPolynomial_injective 3 (by
      rw [eq_zero_of_sphereRestrict_eq_zero (by norm_num)
        (CliffordPolynomial.ofMvPolynomial_mem_homogeneous hp) h]; simp))

theorem spherePolyPairing_standardHarmonic_self_pos {N m : ℕ} (hm : m ≤ N) {b : Bool}
    (hb : b = true → 0 < m) :
    0 < spherePolyPairing (standardHarmonic N m b) (standardHarmonic N m b) := by
  have hf := spherePolyPairing_self_pos (standardHarmonic_mem hm false).1
    (standardHarmonic_ne_zero N m)
  cases b
  · exact hf
  · rw [spherePolyPairing_standardHarmonic_true (hb rfl)]; exact hf

theorem spherePolyPairing_C_mul (a b : ℝ) (u v : ℝ[X₀₁₂]) :
    spherePolyPairing (C a * u) (C b * v) = a * b * spherePolyPairing u v := by
  have h := spherePolyPairing_add_left a 0 u 0 (C b * v)
  have h' := spherePolyPairing_add_right b 0 v 0 u
  simp only [map_zero, zero_mul, add_zero, zero_mul] at h h'
  rw [h, h']; ring

/-- The index set of the standard harmonics of degree `N`: `U_N^0`, and `U_N^m`, `V_N^m` for
`1 ≤ m ≤ N`. -/
abbrev StandardIndex (N : ℕ) := Unit ⊕ (Fin N × Bool)

/-- The order `m` of a standard index. -/
def StandardIndex.order {N : ℕ} : StandardIndex N → ℕ
  | .inl _ => 0
  | .inr (j, _) => j + 1

/-- Whether a standard index is a sine harmonic `V`. -/
def StandardIndex.isSine {N : ℕ} : StandardIndex N → Bool
  | .inl _ => false
  | .inr (_, b) => b

theorem StandardIndex.order_le {N : ℕ} (i : StandardIndex N) : i.order ≤ N := by
  rcases i with _ | ⟨j, _⟩ <;> simp [order]

theorem StandardIndex.order_pos {N : ℕ} (i : StandardIndex N) : i.isSine = true → 0 < i.order := by
  rcases i with _ | ⟨j, _⟩ <;> simp [order, isSine]

theorem StandardIndex.ext' {N : ℕ} {i j : StandardIndex N}
    (h : (i.order, i.isSine) = (j.order, j.isSine)) : i = j := by
  rcases i with _ | ⟨i, b⟩ <;> rcases j with _ | ⟨j, b'⟩ <;> simp_all [order, isSine]
  exact Fin.ext h.1

/-- The standard orthonormal spherical harmonics of degree `N` on `S²`. -/
def standardOrthonormalHarmonic (N : ℕ) (i : StandardIndex N) : ℝ[X₀₁₂] :=
  C (√(spherePolyPairing (standardHarmonic N i.order i.isSine)
      (standardHarmonic N i.order i.isSine)))⁻¹ *
    standardHarmonic N i.order i.isSine

theorem standardOrthonormalHarmonic_mem (N : ℕ) (i : StandardIndex N) :
    standardOrthonormalHarmonic N i ∈ scalarHarmonicSubmodule 3 N := by
  rw [standardOrthonormalHarmonic, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (standardHarmonic_mem i.order_le _)

theorem sphereScalarInner_standardOrthonormalHarmonic (N : ℕ) (i j : StandardIndex N) :
    sphereScalarInner
      (sphereRestrict 3 (CliffordPolynomial.ofMvPolynomial (standardOrthonormalHarmonic N i)))
      (sphereRestrict 3 (CliffordPolynomial.ofMvPolynomial (standardOrthonormalHarmonic N j))) =
      if i = j then 1 else 0 := by
  rw [sphereScalarInner_ofMvPolynomial]
  change spherePolyPairing _ _ = _
  rw [standardOrthonormalHarmonic, standardOrthonormalHarmonic, spherePolyPairing_C_mul]
  split_ifs with h
  · subst h
    have hp := spherePolyPairing_standardHarmonic_self_pos i.order_le i.order_pos
    rw [← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [spherePolyPairing_standardHarmonic fun h' => h (StandardIndex.ext' h'), mul_zero]

/-- **There are `2N + 1` spherical harmonics of degree `N` on `S²`.** -/
theorem finrank_sphericalHarmonic_sphere_two_eq (N : ℕ) :
    Module.finrank ℝ ↥(sphericalHarmonicSubmodule 3 N) = 2 * N + 1 := by
  rcases N with _ | _ | d
  · exact finrank_sphericalHarmonic_degree_zero (by norm_num)
  · exact finrank_sphericalHarmonic_degree_one (by norm_num)
  · rw [finrank_sphericalHarmonic_closedForm (by norm_num)]
    rw [show 3 + d + 1 = 2 + (d + 2) by ring, show 3 + d - 1 = 2 + d by omega,
      ← Nat.choose_symm_add, ← Nat.choose_symm_add]
    simp only [show 2 + (d + 2) = d + 2 + 1 + 1 by ring, show 2 + d = d + 1 + 1 by ring,
      Nat.choose_succ_succ, Nat.choose_one_right, Nat.choose_zero_right]
    omega

theorem card_standardIndex (N : ℕ) :
    Fintype.card (StandardIndex N) = Module.finrank ℝ ↥(sphericalHarmonicSubmodule 3 N) := by
  rw [finrank_sphericalHarmonic_sphere_two_eq]; simp; ring

/-! ### The basis of [Del07, Remark 5] -/

/-- **[Del07, Remark 5]**: the paravector-valued monogenics of degree `k` in `ℝ³` have the basis
`D(Y)/√(k + 1) ē₀` for the standard orthonormal spherical harmonics `Y = U_{k+1}^0, U_{k+1}^m,
V_{k+1}^m` of degree `k + 1`. -/
def standardParavectorMonogenicBasis (k : ℕ) :
    Module.Basis (StandardIndex (k + 1)) ℝ (euclideanParavectorMonogenicSubmodule 2 k) :=
  ballParavectorMonogenicBasis (m := 2) (standardOrthonormalHarmonic_mem (k + 1))
    (sphereScalarInner_standardOrthonormalHarmonic (k + 1)) (card_standardIndex (k + 1))

theorem standardParavectorMonogenicBasis_apply (k : ℕ) (i : StandardIndex (k + 1)) :
    (standardParavectorMonogenicBasis k i : CliffordPolynomial 3) =
      polynomialRightMul (cliffordConj (euclideanCliffordGenerator 0))
        ((√((k : ℝ) + 1))⁻¹ • polynomialDirac
          (CliffordPolynomial.ofMvPolynomial (standardOrthonormalHarmonic (k + 1) i))) :=
  ballParavectorMonogenicBasis_apply _ _ _ i

/-- **[Del07, Remark 5]: the basis is orthonormal** for the real part of the ball pairing. -/
theorem cliffordScalarCoord_gegenbauerInner_standardParavectorMonogenicBasis (k : ℕ)
    (i j : StandardIndex (k + 1)) :
    cliffordScalarCoord 3 (gegenbauerInner 0 (standardParavectorMonogenicBasis k i)
      (standardParavectorMonogenicBasis k j)) = if i = j then 1 else 0 :=
  cliffordScalarCoord_gegenbauerInner_ballParavectorMonogenicBasis _ _ _ i j

end CliffordAnalysis
