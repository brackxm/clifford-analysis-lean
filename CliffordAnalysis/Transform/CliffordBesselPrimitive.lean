/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedTaylorFunctionBessel
public import CliffordAnalysis.CKSmooth.ExponentialPlaneWave
public import CliffordAnalysis.GeneralizedPower.PlaneWaveReflection
public import CliffordAnalysis.Transform.CliffordHermiteWaveletEquation
public import CliffordAnalysis.Hardy.DiracEigenBessel
public import CliffordAnalysis.Axial.VectorPowerEigen

/-!
# The primitive Clifford–Bessel wavelet

[BS02, §3]: the restriction to `x₀ = 0` of the monogenic function
`G(x₀, x) = e^{x₀}(A(r) − ω A′(r))`, `A(r) = r^{1−m/2} J_{m/2−1}(r)` the solution of Bessel's equation
`A″ + ((m − 1)/r) A′ + A = 0` regular at the origin, is the **primitive wavelet**

`φ(x) = A(r) − ω A′(r) = r^{1−m/2}(J_{m/2−1}(r) + ω J_{m/2}(r))`,

`x = rω`.  Here `G` is the axially exponential function of degree `0` of
`Axial/AxialExponential.lean` divided by `c_m = 2^{m/2−1} Γ(m/2)` (`besselPrimitiveCK`), so that
`φ(x) = A(|x|²) + B(|x|²) x` with the entire profiles `A(s) = c_m⁻¹ α(s)`, `B(s) = −2c_m⁻¹ α′(s)`
(`besselProfileA`, `besselProfileB`, functions of `s = r²`).

## Main results

* `besselPrimitive_eq_besselJ` — `φ(x) = r^{1−m/2}(J_{m/2−1}(r) + ω J_{m/2}(r))`, `r > 0`;
  `besselProfileA_sq`, `hasDerivAt_besselProfileA_sq`, `besselProfileA_ode` — `A(r²) = r^{1−m/2}J_{m/2−1}(r)`,
  `(d/dr)A(r²) = −r^{1−m/2}J_{m/2}(r)` and Bessel's equation for `r > 0`.
* `smoothDirac_besselPrimitive`, `smoothRightDirac_besselPrimitive` — **Property 1**:
  `∂φ = −φ = φ∂`; for the conjugate `φ̄(x) = φ(−x)` (`besselPrimitive_conj`),
  `∂φ̄ = φ̄ = φ̄∂` (`smoothDirac_besselPrimitiveConj`, `smoothRightDirac_besselPrimitiveConj`).
* `smoothLaplacian_iterate_besselPrimitive` — **Property 2**: `Δˡφ = (−1)ˡφ`, and for `φ̄`.
* `helmholtz_besselPrimitive` — **Property 3**: `(Δ + k²)φ(k x) = 0`, and for `φ̄`.
* `smoothCKMonogenic_exp_smul_besselPrimitive`, `smoothCKMonogenic_exp_neg_smul_besselPrimitiveConj`,
  `smoothCKMonogenic_besselPrimitiveScalar`, `smoothCKMonogenic_besselPrimitiveVector` — the CK
  extensions `e^{x₀}φ`, `e^{−x₀}φ̄`, `cosh x₀ A − sinh x₀ ωA′` and `−sinh x₀ A + cosh x₀ ωA′`.
* `not_forall_besselPrimitive_eq_printed`, `not_smoothDirac_besselPrimitiveConj_eq_neg_printed` — the
  printed sign of `ωJ_{m/2}` and the printed `∂φ̄ = −φ̄` fail.
* `smoothCKDirac_radial_eq_zero_iff` — **the monogenicity system**: `e^{x₀}(A(r) + ωB(r))` is
  monogenic off the axis iff `A + ((1 − m)/r)B − B′ = 0` and `A′ + B = 0`.
* `sphereIntegral_cos_add_sin` — **the plane-wave integral**
  `∫_{S^{m−1}} (cos⟨x, ξ⟩ + ξ sin⟨x, ξ⟩) dσ(ξ) = (2π)^{m/2} φ(x)`, from the exponential plane wave of
  `CKSmooth/ExponentialPlaneWave.lean` at degree `0`; its value at `x = 0` fixes the constant.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## The profiles -/

variable (m) in
/-- `c_m = 2^{m/2−1} Γ(m/2)`, the value of `α(0)/A(0)`. -/
def besselWaveletConst : ℝ := 2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2)

theorem besselWaveletConst_pos (hm : 0 < m) : 0 < besselWaveletConst m := by
  have : (0 : ℝ) < m / 2 := by positivity
  exact mul_pos (rpow_pos_of_pos two_pos _) (Gamma_pos_of_pos this)

variable (m) in
/-- **The profile** `A(s) = c_m⁻¹ ∑ᵢ cᵢ sⁱ` of `φ`, in `s = r²`. -/
def besselProfileA (s : ℝ) : ℝ := (besselWaveletConst m)⁻¹ * entirePowerSeries (axialExpCoeff m) s

variable (m) in
/-- **The vector profile** `B(s) = −2 c_m⁻¹ α′(s)` of `φ`, in `s = r²`. -/
def besselProfileB (s : ℝ) : ℝ :=
  (besselWaveletConst m)⁻¹ * (-2 * entirePowerSeries (derivCoeffs (axialExpCoeff m)) s)

theorem one_le_cast (hm : 1 ≤ m) : (1 : ℝ) ≤ m := by exact_mod_cast hm

theorem contDiff_besselProfileA (hm : 1 ≤ m) : ContDiff ℝ ∞ (besselProfileA m) :=
  contDiff_const.mul (contDiff_entirePowerSeries (entireCoeffs_axialExpCoeff (one_le_cast hm)))

theorem contDiff_besselProfileB (hm : 1 ≤ m) : ContDiff ℝ ∞ (besselProfileB m) :=
  contDiff_const.mul (contDiff_const.mul
    (contDiff_entirePowerSeries (entireCoeffs_axialExpCoeff (one_le_cast hm)).derivCoeffs))

/-- `A′ = −B/2`. -/
theorem hasDerivAt_besselProfileA (hm : 1 ≤ m) (s : ℝ) :
    HasDerivAt (besselProfileA m) (-(besselProfileB m s) / 2) s := by
  have h := (hasDerivAt_entirePowerSeries (entireCoeffs_axialExpCoeff (one_le_cast hm)) s).const_mul
    (besselWaveletConst m)⁻¹
  convert h using 1
  all_goals try rfl
  simp only [besselProfileB]
  ring

/-- `A(0) = c_m⁻¹`. -/
theorem besselProfileA_zero : besselProfileA m 0 = (besselWaveletConst m)⁻¹ := by
  rw [besselProfileA, entirePowerSeries_axialExpCoeff_zero, mul_one]

/-- `B(0) = (m c_m)⁻¹`. -/
theorem besselProfileB_zero (hm : 0 < m) : besselProfileB m 0 = (m * besselWaveletConst m)⁻¹ := by
  have h0 : entirePowerSeries (derivCoeffs (axialExpCoeff m)) 0 = derivCoeffs (axialExpCoeff m) 0 := by
    rw [entirePowerSeries, tsum_eq_single 0 fun i hi => by simp [zero_pow hi], pow_zero, mul_one]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [besselProfileB, h0, derivCoeffs]
  simp only [axialExpCoeff, CharP.cast_eq_zero, zero_add, one_mul, mul_zero, add_zero, mul_one]
  field_simp

/-! ## The primitive wavelet and its CK extension -/

variable (m) in
/-- **The CK extension** `G(x₀, x) = e^{x₀}(A(r) − ωA′(r))` of the primitive wavelet: the axially
exponential function of degree `0` divided by `c_m`. -/
def besselPrimitiveCK (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (besselWaveletConst m)⁻¹ • axialExponential m 0 (cliffordPolynomialRealize m 1) p

variable (m) in
/-- **The primitive wavelet** `φ(x) = G(0, x)` [BS02, §3]. -/
def besselPrimitive (x : EuclideanPoint m) : EuclideanCliffordAlgebra m := besselPrimitiveCK m (0, x)

theorem cast_add_two_mul_zero : ((m : ℝ) + 2 * ((0 : ℕ) : ℝ)) = m := by simp

/-- `G(x₀, x) = e^{x₀}(A(|x|²) + B(|x|²) x)`. -/
theorem besselPrimitiveCK_apply (x₀ : ℝ) (x : EuclideanPoint m) :
    besselPrimitiveCK m (x₀, x) =
      exp x₀ • (besselProfileA m (euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) +
        besselProfileB m (euclideanNormSq x) • ιₘ x) := by
  simp only [besselPrimitiveCK, axialExponential, smoothAxialMul_apply, cliffordPolynomialRealize_one,
    mul_one, cast_add_two_mul_zero, besselProfileA, besselProfileB]
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> ring

/-- `φ(x) = A(|x|²) + B(|x|²) x`. -/
theorem besselPrimitive_apply (x : EuclideanPoint m) :
    besselPrimitive m x = besselProfileA m (euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) +
      besselProfileB m (euclideanNormSq x) • ιₘ x := by
  rw [besselPrimitive, besselPrimitiveCK_apply, exp_zero, one_smul]

/-- `G(x₀, x) = e^{x₀} φ(x)`. -/
theorem besselPrimitiveCK_eq_exp_smul (x₀ : ℝ) (x : EuclideanPoint m) :
    besselPrimitiveCK m (x₀, x) = exp x₀ • besselPrimitive m x := by
  rw [besselPrimitiveCK_apply, besselPrimitive_apply]

/-- `φ(0) = A(0) = c_m⁻¹`. -/
theorem besselPrimitive_zero : besselPrimitive m 0 = (besselWaveletConst m)⁻¹ • (1 : EuclideanCliffordAlgebra m) := by
  rw [besselPrimitive_apply, show euclideanNormSq (0 : EuclideanPoint m) = 0 by simp [euclideanNormSq],
    besselProfileA_zero, map_zero, smul_zero, add_zero]

theorem cliffordSmooth_besselPrimitive (hm : 1 ≤ m) : CliffordSmooth (besselPrimitive m) := by
  unfold CliffordSmooth
  simp_rw [besselPrimitive_apply, map_add, map_smul]
  have hA := (contDiff_besselProfileA hm).comp (contDiff_euclideanNormSq (n := m))
  have hB := (contDiff_besselProfileB hm).comp (contDiff_euclideanNormSq (n := m))
  have hι : ContDiff ℝ ∞ fun x : EuclideanPoint m => 𝔈 (ιₘ x) :=
    (LinearMap.toContinuousLinearMap
      ((𝔈).toLinearMap ∘ₗ CliffordAlgebra.ι (euclideanQuadraticForm m))).contDiff
  exact (hA.smul contDiff_const).add (hB.smul hι)

/-! ## Bessel forms -/

/-- **`φ(x) = r^{1−m/2}(J_{m/2−1}(r) + ω J_{m/2}(r))`** [BS02, §3], `r = |x| > 0`, `ω = x/r`. -/
theorem besselPrimitive_eq_besselJ (hm : 0 < m) {x : EuclideanPoint m} (hx : 0 < euclideanNorm x) :
    besselPrimitive m x = euclideanNorm x ^ (1 - (m : ℝ) / 2) •
      (besselJ ((m : ℝ) / 2 - 1) (euclideanNorm x) • (1 : EuclideanCliffordAlgebra m) +
        besselJ ((m : ℝ) / 2) (euclideanNorm x) • ((euclideanNorm x)⁻¹ • ιₘ x)) := by
  have h := axialExponential_eq_besselJ (k := 0) (by simpa using hm.ne') (cliffordPolynomialRealize m 1) 0 hx
  simp only [cliffordPolynomialRealize_one, mul_one, CharP.cast_eq_zero, zero_add, exp_zero] at h
  rw [besselPrimitive, besselPrimitiveCK, h, smul_smul]
  congr 1
  rw [besselWaveletConst]
  have h2 : (0 : ℝ) < 2 ^ ((m : ℝ) / 2 - 1) := rpow_pos_of_pos two_pos _
  have hG : 0 < Gamma ((m : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  field_simp

/-- `A(r²) = r^{1−m/2} J_{m/2−1}(r)`, `r > 0`. -/
theorem besselProfileA_sq (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    besselProfileA m (r ^ 2) = r ^ (1 - (m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) r := by
  rw [besselProfileA, entirePowerSeries_axialExpCoeff_sq (by omega) hr, generalizedCKBesselEven,
    besselWaveletConst]
  have h := rpow_neg_mul_half hr ((m : ℝ) / 2)
  have h2 : (0 : ℝ) < 2 ^ ((m : ℝ) / 2 - 1) := rpow_pos_of_pos two_pos _
  have hG : 0 < Gamma ((m : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  calc (2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2))⁻¹ *
        (Gamma ((m : ℝ) / 2) * (r / 2) ^ (-((m : ℝ) / 2)) * (r / 2 * besselJ ((m : ℝ) / 2 - 1) r))
      = (2 ^ ((m : ℝ) / 2 - 1) * Gamma ((m : ℝ) / 2))⁻¹ *
        (Gamma ((m : ℝ) / 2) * ((r / 2) ^ (-((m : ℝ) / 2)) * (r / 2)) * besselJ ((m : ℝ) / 2 - 1) r) := by
          ring
    _ = _ := by rw [h]; field_simp

/-- `B(r²) = r^{−m/2} J_{m/2}(r)`, `r > 0`. -/
theorem besselProfileB_sq (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    besselProfileB m (r ^ 2) = r ^ (-((m : ℝ) / 2)) * besselJ ((m : ℝ) / 2) r := by
  rw [besselProfileB, neg_two_mul_entirePowerSeries_derivCoeffs_sq (by omega) hr, generalizedCKBesselOdd,
    besselWaveletConst]
  have h2 : (0 : ℝ) < 2 ^ ((m : ℝ) / 2 - 1) := rpow_pos_of_pos two_pos _
  have hG : 0 < Gamma ((m : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hr2 : (r / 2) ^ (-((m : ℝ) / 2)) = 2 ^ ((m : ℝ) / 2) * r ^ (-((m : ℝ) / 2)) := by
    rw [div_rpow hr.le zero_le_two, rpow_neg hr.le, rpow_neg zero_le_two]
    field_simp
  have h22 : (2 : ℝ) ^ ((m : ℝ) / 2) = 2 * 2 ^ ((m : ℝ) / 2 - 1) := by
    rw [rpow_sub two_pos, rpow_one]; field_simp
  rw [hr2, h22]
  field_simp

/-- **`(d/dr) A(r²) = −r^{1−m/2} J_{m/2}(r)`**, `r > 0`: the paper's `A′(r)`. -/
theorem hasDerivAt_besselProfileA_sq (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t => besselProfileA m (t ^ 2)) (-(r ^ (1 - (m : ℝ) / 2) * besselJ ((m : ℝ) / 2) r)) r := by
  have h := (hasDerivAt_besselProfileA (Nat.one_le_iff_ne_zero.2 hm.ne') (r ^ 2)).comp r
    (hasDerivAt_pow 2 r)
  convert h using 1
  all_goals try rfl
  rw [besselProfileB_sq hm hr, rpow_sub hr, rpow_one, rpow_neg hr.le]
  have : 0 < r ^ ((m : ℝ) / 2) := rpow_pos_of_pos hr _
  field_simp
  ring

/-- **Bessel's equation** `A″ + ((m − 1)/r) A′ + A = 0` for `A(r) = A(r²)`, `r ≠ 0`. -/
theorem besselProfileA_ode (hm : 1 ≤ m) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv fun t => besselProfileA m (t ^ 2)) r +
        ((m : ℝ) - 1) / r * deriv (fun t => besselProfileA m (t ^ 2)) r +
      besselProfileA m (r ^ 2) = 0 := by
  have hc := entireCoeffs_axialExpCoeff (one_le_cast hm)
  set c := (besselWaveletConst m)⁻¹
  have h1 : ∀ t, HasDerivAt (fun t => besselProfileA m (t ^ 2))
      (c * entirePowerSeries (derivCoeffs (axialExpCoeff m)) (t ^ 2) * (2 * t)) t := fun t => by
    have h := ((hasDerivAt_entirePowerSeries hc (t ^ 2)).const_mul c).comp t (hasDerivAt_pow 2 t)
    convert h using 1
    all_goals try rfl
    push_cast; ring
  have hd1 : deriv (fun t => besselProfileA m (t ^ 2)) =
      fun t => c * entirePowerSeries (derivCoeffs (axialExpCoeff m)) (t ^ 2) * (2 * t) :=
    funext fun t => (h1 t).deriv
  have h2 : HasDerivAt (fun t => c * entirePowerSeries (derivCoeffs (axialExpCoeff m)) (t ^ 2) * (2 * t))
      (c * entirePowerSeries (derivCoeffs (derivCoeffs (axialExpCoeff m))) (r ^ 2) * (2 * r) * (2 * r) +
        c * entirePowerSeries (derivCoeffs (axialExpCoeff m)) (r ^ 2) * 2) r := by
    have ha := ((hasDerivAt_entirePowerSeries hc.derivCoeffs (r ^ 2)).const_mul c).comp r
      (hasDerivAt_pow 2 r)
    have hb : HasDerivAt (fun t : ℝ => 2 * t) (2 * 1) r := (hasDerivAt_id r).const_mul (2 : ℝ)
    convert ha.mul hb using 1
    all_goals try rfl
    simp only [Function.comp_apply]
    push_cast; ring
  rw [hd1, h2.deriv]
  have hode := axialExpCoeff_ode (one_le_cast hm) (r ^ 2)
  have key : ((m : ℝ) - 1) / r * (c * entirePowerSeries (derivCoeffs (axialExpCoeff m)) (r ^ 2) * (2 * r)) =
      c * (2 * ((m : ℝ) - 1) * entirePowerSeries (derivCoeffs (axialExpCoeff m)) (r ^ 2)) := by
    field_simp
  rw [key]
  simp only [besselProfileA]
  linear_combination c * hode

/-! ## Property 1: eigenfunctions of the Dirac operator -/

theorem one_mem_homogeneousCliffordSubmodule_zero :
    (1 : CliffordPolynomial m) ∈ homogeneousCliffordSubmodule m 0 :=
  ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).1

theorem polynomialMonogenic_one : PolynomialMonogenic (1 : CliffordPolynomial m) :=
  ((mem_homogeneousMonogenicSubmodule _).1 one_mem_homogeneousMonogenicSubmodule).2

/-- **Property 1** [BS02, §3]: `∂φ = −φ`. -/
theorem smoothDirac_besselPrimitive (hm : 1 ≤ m) : smoothDirac (besselPrimitive m) = -besselPrimitive m := by
  funext x
  have h := smoothCKSpatialDirac_axialExponential (k := 0) (by simpa using hm)
    one_mem_homogeneousCliffordSubmodule_zero polynomialMonogenic_one (0, x)
  have he : besselPrimitive m = (besselWaveletConst m)⁻¹ •
      fun y => axialExponential m 0 (cliffordPolynomialRealize m 1) (0, y) := rfl
  rw [he, smoothDirac_real_smul, Pi.smul_apply, Pi.neg_apply, Pi.smul_apply]
  change _ • smoothCKSpatialDirac _ (0, x) = _
  rw [h, smul_neg]

theorem differentiableAt_cliffordCoordinates_besselPrimitive (hm : 1 ≤ m) (x : EuclideanPoint m) :
    DifferentiableAt ℝ (cliffordCoordinates (besselPrimitive m)) x :=
  ((cliffordSmooth_besselPrimitive hm).differentiable (by simp)).differentiableAt

theorem reverse_besselPrimitive (x : EuclideanPoint m) :
    CliffordAlgebra.reverse (besselPrimitive m x) = besselPrimitive m x := by
  rw [besselPrimitive_apply, map_add, map_smul, map_smul, CliffordAlgebra.reverse.map_one,
    CliffordAlgebra.reverse_ι]

/-- **Property 1** [BS02, §3]: `φ∂ = −φ`, the right Dirac operator. -/
theorem smoothRightDirac_besselPrimitive (hm : 1 ≤ m) :
    smoothRightDirac (besselPrimitive m) = -besselPrimitive m := by
  funext x
  have hr : smoothReverse (besselPrimitive m) = besselPrimitive m :=
    funext reverse_besselPrimitive
  rw [smoothRightDirac_apply_eq_reverse (differentiableAt_cliffordCoordinates_besselPrimitive hm x), hr,
    smoothDirac_besselPrimitive hm, Pi.neg_apply, map_neg, reverse_besselPrimitive]

/-- **The conjugate** `φ̄(x) = A(r) + ωA′(r) = φ(−x)`. -/
theorem besselPrimitive_conj (x : EuclideanPoint m) :
    cliffordConj (besselPrimitive m x) = besselPrimitive m (-x) := by
  rw [besselPrimitive_apply, besselPrimitive_apply, euclideanNormSq_neg, map_add, map_smul, map_smul,
    cliffordConj_one, cliffordConj_ι, map_neg, smul_neg]

/-- **Property 1 for the conjugate** (corrected): `∂φ̄ = φ̄`. -/
theorem smoothDirac_besselPrimitiveConj (hm : 1 ≤ m) :
    smoothDirac (fun x => cliffordConj (besselPrimitive m x)) = fun x => cliffordConj (besselPrimitive m x) := by
  funext x
  simp_rw [besselPrimitive_conj]
  have h := smoothDirac_comp_smul (besselPrimitive m) (-1) x
  have he : (fun y => besselPrimitive m ((-1 : ℝ) • y)) = fun y => besselPrimitive m (-y) :=
    funext fun y => by rw [neg_one_smul]
  rw [he, neg_one_smul] at h
  rw [h, smoothDirac_besselPrimitive hm, Pi.neg_apply, neg_neg, neg_one_smul]

/-- **Property 1 for the conjugate** (corrected): `φ̄∂ = φ̄`. -/
theorem smoothRightDirac_besselPrimitiveConj (hm : 1 ≤ m) :
    smoothRightDirac (fun x => cliffordConj (besselPrimitive m x)) =
      fun x => cliffordConj (besselPrimitive m x) := by
  funext x
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun x => cliffordConj (besselPrimitive m x)) x := by
    simp_rw [besselPrimitive_conj]
    have : (cliffordCoordinates fun x => besselPrimitive m (-x)) =
        fun x => cliffordCoordinates (besselPrimitive m) (-x) := rfl
    rw [this]
    exact (differentiableAt_cliffordCoordinates_besselPrimitive hm (-x)).comp x differentiableAt_id.neg
  have hr : smoothReverse (fun x => cliffordConj (besselPrimitive m x)) =
      fun x => cliffordConj (besselPrimitive m x) := by
    funext y
    simp only [smoothReverse, besselPrimitive_conj, reverse_besselPrimitive]
  rw [smoothRightDirac_apply_eq_reverse hd, hr, smoothDirac_besselPrimitiveConj hm]
  simp only [besselPrimitive_conj, reverse_besselPrimitive]

/-! ## Properties 2 and 3: the Laplacian and the Helmholtz equation -/

/-- `Δφ = −φ`. -/
theorem smoothLaplacian_besselPrimitive (hm : 1 ≤ m) :
    smoothLaplacian (besselPrimitive m) = -besselPrimitive m := by
  have h := smoothDirac_sq (cliffordSmooth_besselPrimitive hm)
  rw [smoothDirac_besselPrimitive hm, show -besselPrimitive m = (-1 : ℝ) • besselPrimitive m by
    rw [neg_one_smul], smoothDirac_real_smul, smoothDirac_besselPrimitive hm] at h
  rw [← neg_neg (smoothLaplacian (besselPrimitive m)), ← h, smul_neg, neg_one_smul, neg_neg]

/-- **Property 2** [BS02, §3]: `Δˡφ = (−1)ˡ φ`. -/
theorem smoothLaplacian_iterate_besselPrimitive (hm : 1 ≤ m) (l : ℕ) :
    smoothLaplacian^[l] (besselPrimitive m) = ((-1 : ℝ) ^ l) • besselPrimitive m := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih,
      smoothLaplacian_real_smul (cliffordSmooth_besselPrimitive hm), smoothLaplacian_besselPrimitive hm,
      smul_neg, pow_succ, mul_neg_one, neg_smul]

theorem cliffordSmooth_besselPrimitiveConj (hm : 1 ≤ m) :
    CliffordSmooth fun x => cliffordConj (besselPrimitive m x) := by
  simp_rw [besselPrimitive_conj]
  unfold CliffordSmooth
  exact (cliffordSmooth_besselPrimitive hm).comp contDiff_neg

/-- `Δφ̄ = −φ̄`. -/
theorem smoothLaplacian_besselPrimitiveConj (hm : 1 ≤ m) :
    smoothLaplacian (fun x => cliffordConj (besselPrimitive m x)) =
      -fun x => cliffordConj (besselPrimitive m x) := by
  have h := smoothDirac_sq (cliffordSmooth_besselPrimitiveConj hm)
  rw [smoothDirac_besselPrimitiveConj hm, smoothDirac_besselPrimitiveConj hm] at h
  have h' := congrArg Neg.neg h
  rw [neg_neg] at h'
  exact h'.symm

/-- **Property 2 for the conjugate** [BS02, §3]: `Δˡφ̄ = (−1)ˡ φ̄`. -/
theorem smoothLaplacian_iterate_besselPrimitiveConj (hm : 1 ≤ m) (l : ℕ) :
    smoothLaplacian^[l] (fun x => cliffordConj (besselPrimitive m x)) =
      ((-1 : ℝ) ^ l) • fun x => cliffordConj (besselPrimitive m x) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih,
      smoothLaplacian_real_smul (cliffordSmooth_besselPrimitiveConj hm),
      smoothLaplacian_besselPrimitiveConj hm, smul_neg, pow_succ, mul_neg_one, neg_smul]

/-- **Property 3** [BS02, §3]: `(Δ + k²) φ(k x) = 0`. -/
theorem helmholtz_besselPrimitive (hm : 1 ≤ m) (k : ℝ) (x : EuclideanPoint m) :
    smoothLaplacian (fun y => besselPrimitive m (k • y)) x + (k ^ 2) • besselPrimitive m (k • x) = 0 := by
  have h := smoothLaplacian_comp_smul_sub_left (cliffordSmooth_besselPrimitive hm) k x 0
  simp only [sub_zero] at h
  rw [h, smoothLaplacian_besselPrimitive hm, Pi.neg_apply, smul_neg, neg_add_cancel]

/-- **Property 3 for the conjugate** [BS02, §3]: `(Δ + k²) φ̄(k x) = 0`. -/
theorem helmholtz_besselPrimitiveConj (hm : 1 ≤ m) (k : ℝ) (x : EuclideanPoint m) :
    smoothLaplacian (fun y => cliffordConj (besselPrimitive m (k • y))) x +
      (k ^ 2) • cliffordConj (besselPrimitive m (k • x)) = 0 := by
  have h := smoothLaplacian_comp_smul_sub_left (cliffordSmooth_besselPrimitiveConj hm) k x 0
  simp only [sub_zero] at h
  rw [h, smoothLaplacian_besselPrimitiveConj hm, Pi.neg_apply, smul_neg, neg_add_cancel]

/-! ## The scalar and vector parts `A(r)` and `ωA′(r)` -/

variable (m) in
/-- The scalar part `A(r) = ½(φ + φ̄)`. -/
def besselPrimitiveScalar (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  besselProfileA m (euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m)

variable (m) in
/-- The vector part `ωA′(r) = ½(φ̄ − φ) = −B(|x|²) x`. -/
def besselPrimitiveVector (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  -(besselProfileB m (euclideanNormSq x) • ιₘ x)

/-- `ωA′(r)` is `ω (d/dr)A(r²)`, `r = |x| > 0`. -/
theorem besselPrimitiveVector_eq (hm : 0 < m) {x : EuclideanPoint m} (hx : 0 < euclideanNorm x) :
    besselPrimitiveVector m x =
      deriv (fun t => besselProfileA m (t ^ 2)) (euclideanNorm x) • ((euclideanNorm x)⁻¹ • ιₘ x) := by
  rw [(hasDerivAt_besselProfileA_sq hm hx).deriv, besselPrimitiveVector, ← sq_euclideanNorm,
    besselProfileB_sq hm hx, smul_smul, ← neg_smul]
  congr 1
  rw [rpow_sub hx, rpow_one, rpow_neg hx.le]
  have : 0 < euclideanNorm x ^ ((m : ℝ) / 2) := rpow_pos_of_pos hx _
  field_simp

theorem besselPrimitive_eq_scalar_sub_vector (x : EuclideanPoint m) :
    besselPrimitive m x = besselPrimitiveScalar m x - besselPrimitiveVector m x := by
  rw [besselPrimitive_apply, besselPrimitiveScalar, besselPrimitiveVector, sub_neg_eq_add]

theorem besselPrimitiveConj_eq_scalar_add_vector (x : EuclideanPoint m) :
    cliffordConj (besselPrimitive m x) = besselPrimitiveScalar m x + besselPrimitiveVector m x := by
  rw [besselPrimitive_conj, besselPrimitive_apply, besselPrimitiveScalar, besselPrimitiveVector,
    euclideanNormSq_neg, map_neg, smul_neg]

theorem besselPrimitiveScalar_eq_half (x : EuclideanPoint m) :
    besselPrimitiveScalar m x = (1 / 2 : ℝ) • (besselPrimitive m x + cliffordConj (besselPrimitive m x)) := by
  rw [besselPrimitiveConj_eq_scalar_add_vector, besselPrimitive_eq_scalar_sub_vector]
  module

theorem besselPrimitiveVector_eq_half (x : EuclideanPoint m) :
    besselPrimitiveVector m x = (1 / 2 : ℝ) • (cliffordConj (besselPrimitive m x) - besselPrimitive m x) := by
  rw [besselPrimitiveConj_eq_scalar_add_vector, besselPrimitive_eq_scalar_sub_vector]
  module

theorem differentiableAt_cliffordCoordinates_besselPrimitiveConj (hm : 1 ≤ m) (x : EuclideanPoint m) :
    DifferentiableAt ℝ (cliffordCoordinates fun x => cliffordConj (besselPrimitive m x)) x :=
  ((cliffordSmooth_besselPrimitiveConj hm).differentiable (by simp)).differentiableAt

/-- `∂ A(r) = ωA′(r)`: the paper's `φ = (1 − ∂)A(r)`. -/
theorem smoothDirac_besselPrimitiveScalar (hm : 1 ≤ m) :
    smoothDirac (besselPrimitiveScalar m) = besselPrimitiveVector m := by
  funext x
  have he : besselPrimitiveScalar m =
      (1 / 2 : ℝ) • fun y => besselPrimitive m y + cliffordConj (besselPrimitive m y) :=
    funext besselPrimitiveScalar_eq_half
  rw [he, smoothDirac_real_smul, Pi.smul_apply,
    smoothDirac_add_apply (differentiableAt_cliffordCoordinates_besselPrimitive hm x)
      (differentiableAt_cliffordCoordinates_besselPrimitiveConj hm x),
    smoothDirac_besselPrimitive hm, smoothDirac_besselPrimitiveConj hm, besselPrimitiveVector_eq_half,
    Pi.neg_apply]
  congr 1
  abel

/-- `∂ (ωA′(r)) = A(r)`. -/
theorem smoothDirac_besselPrimitiveVector (hm : 1 ≤ m) :
    smoothDirac (besselPrimitiveVector m) = besselPrimitiveScalar m := by
  funext x
  have he : besselPrimitiveVector m =
      (1 / 2 : ℝ) • fun y => cliffordConj (besselPrimitive m y) + -besselPrimitive m y :=
    funext fun y => by rw [besselPrimitiveVector_eq_half, sub_eq_add_neg]; rfl
  have hdn : DifferentiableAt ℝ (cliffordCoordinates fun y => -besselPrimitive m y) x := by
    have : (cliffordCoordinates fun y => -besselPrimitive m y) = -cliffordCoordinates (besselPrimitive m) := by
      funext y; simp [cliffordCoordinates]
    rw [this]; exact (differentiableAt_cliffordCoordinates_besselPrimitive hm x).neg
  rw [he, smoothDirac_real_smul, Pi.smul_apply,
    smoothDirac_add_apply (differentiableAt_cliffordCoordinates_besselPrimitiveConj hm x) hdn,
    smoothDirac_neg_apply (differentiableAt_cliffordCoordinates_besselPrimitive hm x),
    smoothDirac_besselPrimitive hm, smoothDirac_besselPrimitiveConj hm, besselPrimitiveScalar_eq_half,
    Pi.neg_apply, neg_neg, add_comm]

/-! ## The CK operator on separated functions -/

/-- `(∂₀ + D)(g₁(x₀) h₁(x) + g₂(x₀) h₂(x)) = g₁′h₁ + g₁ Dh₁ + g₂′h₂ + g₂ Dh₂`. -/
theorem smoothCKDirac_separated {g₁ g₂ g₁' g₂' : ℝ → ℝ} {h₁ h₂ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg₁ : ∀ t, HasDerivAt g₁ (g₁' t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₂' t) t)
    (hh₁ : CliffordSmooth h₁) (hh₂ : CliffordSmooth h₂) (p : ℝ × EuclideanPoint m) :
    smoothCKDirac (fun q => g₁ q.1 • h₁ q.2 + g₂ q.1 • h₂ q.2) p =
      g₁' p.1 • h₁ p.2 + g₁ p.1 • smoothDirac h₁ p.2 + (g₂' p.1 • h₂ p.2 + g₂ p.1 • smoothDirac h₂ p.2) := by
  obtain ⟨t, x⟩ := p
  have hT : smoothCKTimeDerivative (fun q => g₁ q.1 • h₁ q.2 + g₂ q.1 • h₂ q.2) (t, x) =
      g₁' t • h₁ x + g₂' t • h₂ x := by
    apply (𝔈).injective
    simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
    funext s
    have h : HasDerivAt (fun u : ℝ => 𝔈 (g₁ u • h₁ x + g₂ u • h₂ x) s)
        (g₁' t * 𝔈 (h₁ x) s + g₂' t * 𝔈 (h₂ x) s) t := by
      have := ((hg₁ t).mul_const (𝔈 (h₁ x) s)).add ((hg₂ t).mul_const (𝔈 (h₂ x) s))
      convert this using 1
      funext u
      simp [map_add, map_smul]
    rw [h.deriv]
    simp [map_add, map_smul]
  have hd₁ : DifferentiableAt ℝ (cliffordCoordinates fun y => g₁ t • h₁ y) x := by
    have : (cliffordCoordinates fun y => g₁ t • h₁ y) = g₁ t • cliffordCoordinates h₁ := by
      funext y; simp [cliffordCoordinates]
    rw [this]; exact ((hh₁.differentiable (by simp)) x).const_smul _
  have hd₂ : DifferentiableAt ℝ (cliffordCoordinates fun y => g₂ t • h₂ y) x := by
    have : (cliffordCoordinates fun y => g₂ t • h₂ y) = g₂ t • cliffordCoordinates h₂ := by
      funext y; simp [cliffordCoordinates]
    rw [this]; exact ((hh₂.differentiable (by simp)) x).const_smul _
  have hS : smoothCKSpatialDirac (fun q => g₁ q.1 • h₁ q.2 + g₂ q.1 • h₂ q.2) (t, x) =
      g₁ t • smoothDirac h₁ x + g₂ t • smoothDirac h₂ x := by
    simp only [smoothCKSpatialDirac]
    rw [smoothDirac_add_apply hd₁ hd₂]
    congr 1
    · exact congrFun (smoothDirac_real_smul (g₁ t) h₁) x
    · exact congrFun (smoothDirac_real_smul (g₂ t) h₂) x
  rw [smoothCKDirac, hT, hS]
  abel

theorem cKSmooth_separated {g₁ g₂ : ℝ → ℝ} {h₁ h₂ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg₁ : ContDiff ℝ ∞ g₁) (hg₂ : ContDiff ℝ ∞ g₂) (hh₁ : CliffordSmooth h₁) (hh₂ : CliffordSmooth h₂) :
    CKSmooth (fun q : ℝ × EuclideanPoint m => g₁ q.1 • h₁ q.2 + g₂ q.1 • h₂ q.2) := by
  unfold CKSmooth ckCoordinates
  simp only [map_add, map_smul]
  exact ((hg₁.comp contDiff_fst).smul (hh₁.comp contDiff_snd)).add
    ((hg₂.comp contDiff_fst).smul (hh₂.comp contDiff_snd))

/-! ## The CK extensions -/

/-- A separated function is monogenic when its factors satisfy `g₁′h₁ + g₁Dh₁ + g₂′h₂ + g₂Dh₂ = 0`. -/
theorem smoothCKMonogenic_separated {g₁ g₂ g₁' g₂' : ℝ → ℝ} {h₁ h₂ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg₁ : ∀ t, HasDerivAt g₁ (g₁' t) t) (hg₂ : ∀ t, HasDerivAt g₂ (g₂' t) t)
    (hc₁ : ContDiff ℝ ∞ g₁) (hc₂ : ContDiff ℝ ∞ g₂) (hh₁ : CliffordSmooth h₁) (hh₂ : CliffordSmooth h₂)
    (h : ∀ t x, g₁' t • h₁ x + g₁ t • smoothDirac h₁ x + (g₂' t • h₂ x + g₂ t • smoothDirac h₂ x) = 0) :
    CKSmooth (fun q : ℝ × EuclideanPoint m => g₁ q.1 • h₁ q.2 + g₂ q.1 • h₂ q.2) ∧
      smoothCKDirac (fun q : ℝ × EuclideanPoint m => g₁ q.1 • h₁ q.2 + g₂ q.1 • h₂ q.2) = 0 :=
  ⟨cKSmooth_separated hc₁ hc₂ hh₁ hh₂, funext fun p =>
    (smoothCKDirac_separated hg₁ hg₂ hh₁ hh₂ p).trans (h p.1 p.2)⟩

/-- **The CK extension of `φ`** [BS02, §§3, 7]: `e^{x₀} φ(x)` is monogenic on `ℝ^{m+1}`. -/
theorem smoothCKMonogenic_exp_smul_besselPrimitive (hm : 1 ≤ m) :
    CKSmooth (fun q : ℝ × EuclideanPoint m => exp q.1 • besselPrimitive m q.2) ∧
      smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp q.1 • besselPrimitive m q.2) = 0 := by
  have h := smoothCKMonogenic_separated (g₁ := exp) (g₂ := fun _ => 0) (g₁' := exp) (g₂' := fun _ => 0)
    (h₁ := besselPrimitive m) (h₂ := besselPrimitive m) (fun t => hasDerivAt_exp t)
    (fun t => hasDerivAt_const t 0) contDiff_exp contDiff_const (cliffordSmooth_besselPrimitive hm)
    (cliffordSmooth_besselPrimitive hm) (fun t x => by simp [smoothDirac_besselPrimitive hm])
  simpa using h

/-- **The CK extension of `φ̄`** [BS02, §7]: `e^{−x₀} φ̄(x)` is monogenic on `ℝ^{m+1}`. -/
theorem smoothCKMonogenic_exp_neg_smul_besselPrimitiveConj (hm : 1 ≤ m) :
    CKSmooth (fun q : ℝ × EuclideanPoint m => exp (-q.1) • cliffordConj (besselPrimitive m q.2)) ∧
      smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp (-q.1) • cliffordConj (besselPrimitive m q.2)) = 0 := by
  have h := smoothCKMonogenic_separated (g₁ := fun t => exp (-t)) (g₂ := fun _ => 0)
    (g₁' := fun t => -exp (-t)) (g₂' := fun _ => 0)
    (h₁ := fun x => cliffordConj (besselPrimitive m x)) (h₂ := fun x => cliffordConj (besselPrimitive m x))
    (fun t => by simpa using (hasDerivAt_neg t).exp) (fun t => hasDerivAt_const t 0)
    (contDiff_exp.comp contDiff_neg) contDiff_const (cliffordSmooth_besselPrimitiveConj hm)
    (cliffordSmooth_besselPrimitiveConj hm) (fun t x => by simp [smoothDirac_besselPrimitiveConj hm])
  simpa using h

theorem cliffordSmooth_besselPrimitiveScalar (hm : 1 ≤ m) : CliffordSmooth (besselPrimitiveScalar m) := by
  unfold CliffordSmooth besselPrimitiveScalar
  simp_rw [map_smul]
  exact ((contDiff_besselProfileA hm).comp (contDiff_euclideanNormSq (n := m))).smul contDiff_const

theorem cliffordSmooth_besselPrimitiveVector (hm : 1 ≤ m) : CliffordSmooth (besselPrimitiveVector m) := by
  have he : besselPrimitiveVector m = fun x => besselPrimitiveScalar m x - besselPrimitive m x :=
    funext fun x => by rw [besselPrimitive_eq_scalar_sub_vector]; abel
  rw [he]
  unfold CliffordSmooth
  simp_rw [map_sub]
  exact (cliffordSmooth_besselPrimitiveScalar hm).sub (cliffordSmooth_besselPrimitive hm)

/-- **The CK extension of `A(r)`** [BS02, §7]: `cosh x₀ A(r) − sinh x₀ ωA′(r)` is monogenic. -/
theorem smoothCKMonogenic_besselPrimitiveScalar (hm : 1 ≤ m) :
    CKSmooth (fun q : ℝ × EuclideanPoint m =>
        cosh q.1 • besselPrimitiveScalar m q.2 + (-sinh q.1) • besselPrimitiveVector m q.2) ∧
      smoothCKDirac (fun q : ℝ × EuclideanPoint m =>
        cosh q.1 • besselPrimitiveScalar m q.2 + (-sinh q.1) • besselPrimitiveVector m q.2) = 0 :=
  smoothCKMonogenic_separated (g₁ := cosh) (g₂ := fun t => -sinh t) (g₁' := sinh) (g₂' := fun t => -cosh t)
    (h₁ := besselPrimitiveScalar m) (h₂ := besselPrimitiveVector m) (fun t => hasDerivAt_cosh t)
    (fun t => (hasDerivAt_sinh t).neg) contDiff_cosh contDiff_sinh.neg
    (cliffordSmooth_besselPrimitiveScalar hm) (cliffordSmooth_besselPrimitiveVector hm) (fun t x => by
      rw [smoothDirac_besselPrimitiveScalar hm, smoothDirac_besselPrimitiveVector hm]
      simp only [neg_smul]
      abel)

/-- **The CK extension of `ωA′(r)`** [BS02, §7]: `−sinh x₀ A(r) + cosh x₀ ωA′(r)` is monogenic. -/
theorem smoothCKMonogenic_besselPrimitiveVector (hm : 1 ≤ m) :
    CKSmooth (fun q : ℝ × EuclideanPoint m =>
        (-sinh q.1) • besselPrimitiveScalar m q.2 + cosh q.1 • besselPrimitiveVector m q.2) ∧
      smoothCKDirac (fun q : ℝ × EuclideanPoint m =>
        (-sinh q.1) • besselPrimitiveScalar m q.2 + cosh q.1 • besselPrimitiveVector m q.2) = 0 :=
  smoothCKMonogenic_separated (g₁ := fun t => -sinh t) (g₂ := cosh) (g₁' := fun t => -cosh t) (g₂' := sinh)
    (h₁ := besselPrimitiveScalar m) (h₂ := besselPrimitiveVector m) (fun t => (hasDerivAt_sinh t).neg)
    (fun t => hasDerivAt_cosh t) contDiff_sinh.neg contDiff_cosh
    (cliffordSmooth_besselPrimitiveScalar hm) (cliffordSmooth_besselPrimitiveVector hm) (fun t x => by
      rw [smoothDirac_besselPrimitiveScalar hm, smoothDirac_besselPrimitiveVector hm]
      simp only [neg_smul]
      abel)

/-! ## The monogenicity system -/

theorem smoothDirac_const_apply (c : EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    smoothDirac (fun _ : EuclideanPoint m => c) x = 0 := by
  simp [smoothDirac, smoothPartial_const]

/-- `∂x = −m`. -/
theorem smoothDirac_ι_apply (x : EuclideanPoint m) :
    smoothDirac (fun y => ιₘ y) x = -(m : ℝ) • (1 : EuclideanCliffordAlgebra m) := by
  have h1 : (fun y => ιₘ y) = cliffordPolynomialRealize m (polynomialPosition 1) := by
    rw [cliffordPolynomialRealize_polynomialPosition]
    funext y
    simp [smoothPosition, cliffordPolynomialRealize_one]
  rw [h1, smoothDirac_cliffordPolynomialRealize,
    polynomialDirac_polynomialPosition_of_homogeneous_monogenic one_mem_homogeneousCliffordSubmodule_zero
      polynomialMonogenic_one, map_neg, map_nsmul, Pi.neg_apply, Pi.smul_apply,
    cliffordPolynomialRealize_one, ← Nat.cast_smul_eq_nsmul ℝ]
  simp

theorem differentiableAt_cliffordCoordinates_radial_smul_one {a : ℝ → ℝ} {x : EuclideanPoint m}
    (ha : DifferentiableAt ℝ a (euclideanNormSq x)) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => a (euclideanNormSq y) • (1 : EuclideanCliffordAlgebra m)) x := by
  have : (cliffordCoordinates fun y => a (euclideanNormSq y) • (1 : EuclideanCliffordAlgebra m)) =
      fun y => a (euclideanNormSq y) • 𝔈 1 := by
    funext y; simp [cliffordCoordinates]
  rw [this]
  exact (ha.comp x ((contDiff_euclideanNormSq (k := 1)).differentiable one_ne_zero x)).smul_const _

theorem differentiableAt_cliffordCoordinates_ι : ∀ x : EuclideanPoint m,
    DifferentiableAt ℝ (cliffordCoordinates fun y => ιₘ y) x :=
  (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ CliffordAlgebra.ι (euclideanQuadraticForm m))).differentiable

theorem differentiableAt_cliffordCoordinates_radial_smul_ι {b : ℝ → ℝ} {x : EuclideanPoint m}
    (hb : DifferentiableAt ℝ b (euclideanNormSq x)) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => b (euclideanNormSq y) • ιₘ y) x := by
  have : (cliffordCoordinates fun y => b (euclideanNormSq y) • ιₘ y) =
      fun y => b (euclideanNormSq y) • cliffordCoordinates (fun y => ιₘ y) y := by
    funext y; simp [cliffordCoordinates]
  rw [this]
  exact (hb.comp x ((contDiff_euclideanNormSq (k := 1)).differentiable one_ne_zero x)).smul
    (differentiableAt_cliffordCoordinates_ι x)

/-- **The Dirac operator on functions of radial type**: for `a`, `b` differentiable at `s = |x|²`,
`∂(a(|x|²) + b(|x|²) x) = −2s b′(s) − m b(s) + 2a′(s) x`. -/
theorem smoothDirac_radialType_apply {a b : ℝ → ℝ} {x : EuclideanPoint m}
    (ha : DifferentiableAt ℝ a (euclideanNormSq x)) (hb : DifferentiableAt ℝ b (euclideanNormSq x)) :
    smoothDirac (fun y => a (euclideanNormSq y) • (1 : EuclideanCliffordAlgebra m) +
        b (euclideanNormSq y) • ιₘ y) x =
      (-(2 * euclideanNormSq x * deriv b (euclideanNormSq x)) - m * b (euclideanNormSq x)) •
          (1 : EuclideanCliffordAlgebra m) +
        (2 * deriv a (euclideanNormSq x)) • ιₘ x := by
  rw [smoothDirac_add_apply (differentiableAt_cliffordCoordinates_radial_smul_one ha)
      (differentiableAt_cliffordCoordinates_radial_smul_ι hb),
    smoothDirac_radial_smul_apply (h := fun _ => (1 : EuclideanCliffordAlgebra m)) ha
      (by simp [cliffordCoordinates]),
    smoothDirac_radial_smul_apply (h := fun y => ιₘ y) hb (differentiableAt_cliffordCoordinates_ι x),
    smoothDirac_const_apply, smoothDirac_ι_apply, ι_mul_ι_self]
  simp only [mul_one, smul_zero, add_zero, smul_smul]
  module

/-- `∂₀(e^{x₀} h(x)) = e^{x₀} h(x)`, with no regularity of `h`. -/
theorem smoothCKTimeDerivative_exp_smul (h : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (p : ℝ × EuclideanPoint m) :
    smoothCKTimeDerivative (fun q : ℝ × EuclideanPoint m => exp q.1 • h q.2) p = exp p.1 • h p.2 := by
  apply (𝔈).injective
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  funext s
  have hd : HasDerivAt (fun u : ℝ => 𝔈 (exp u • h p.2) s) (exp p.1 * 𝔈 (h p.2) s) p.1 := by
    have := (hasDerivAt_exp p.1).mul_const (𝔈 (h p.2) s)
    convert this using 1
    funext u; simp
  rw [hd.deriv]
  simp

/-- `(∂₀ + D)(e^{x₀} h(x)) = e^{x₀}(h + Dh)`, with no regularity of `h`. -/
theorem smoothCKDirac_exp_smul_apply (h : EuclideanPoint m → EuclideanCliffordAlgebra m) (p : ℝ × EuclideanPoint m) :
    smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp q.1 • h q.2) p =
      exp p.1 • (h p.2 + smoothDirac h p.2) := by
  rw [smoothCKDirac, smoothCKTimeDerivative_exp_smul, smul_add]
  congr 1
  exact congrFun (smoothDirac_real_smul (exp p.1) h) p.2

/-- The radial form `A(r) + ωB(r) = a(r²) + b(r²) x`, `a(s) = A(√s)`, `b(s) = B(√s)/√s`. -/
theorem radial_eq_radialType (A B : ℝ → ℝ) (y : EuclideanPoint m) :
    A (euclideanNorm y) • (1 : EuclideanCliffordAlgebra m) + B (euclideanNorm y) • ((euclideanNorm y)⁻¹ • ιₘ y) =
      (fun s => A (√s)) (euclideanNormSq y) • (1 : EuclideanCliffordAlgebra m) +
        (fun s => B (√s) * (√s)⁻¹) (euclideanNormSq y) • ιₘ y := by
  simp only [euclideanNorm, smul_smul]

/-- **The monogenicity system** [BS02, §3]: for `A`, `B` differentiable on `r > 0`,
`G(x₀, x) = e^{x₀}(A(r) + ωB(r))` satisfies `(∂₀ + ∂)G = 0` off the axis iff
`A + ((1 − m)/r) B − B′ = 0` and `A′ + B = 0` for `r > 0`. -/
theorem smoothCKDirac_radial_eq_zero_iff (hm : 1 ≤ m) {A B : ℝ → ℝ}
    (hA : ∀ r, 0 < r → DifferentiableAt ℝ A r) (hB : ∀ r, 0 < r → DifferentiableAt ℝ B r) :
    (∀ (t : ℝ) (x : EuclideanPoint m), x ≠ 0 →
        smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp q.1 •
          (A (euclideanNorm q.2) • (1 : EuclideanCliffordAlgebra m) +
            B (euclideanNorm q.2) • ((euclideanNorm q.2)⁻¹ • ιₘ q.2))) (t, x) = 0) ↔
      ∀ r, 0 < r → A r + (1 - m) / r * B r - deriv B r = 0 ∧ deriv A r + B r = 0 := by
  -- the value of the CK operator at `(t, x)`, `x ≠ 0`
  have key : ∀ (t : ℝ) (x : EuclideanPoint m), 0 < euclideanNorm x →
      smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp q.1 •
          (A (euclideanNorm q.2) • (1 : EuclideanCliffordAlgebra m) +
            B (euclideanNorm q.2) • ((euclideanNorm q.2)⁻¹ • ιₘ q.2))) (t, x) =
        exp t • ((A (euclideanNorm x) + (1 - m) / euclideanNorm x * B (euclideanNorm x) -
            deriv B (euclideanNorm x)) • (1 : EuclideanCliffordAlgebra m) +
          ((deriv A (euclideanNorm x) + B (euclideanNorm x)) / euclideanNorm x) • ιₘ x) := by
    intro t x hx
    set r := euclideanNorm x with hr
    have hs : euclideanNormSq x = r ^ 2 := by rw [hr, sq_euclideanNorm]
    have hsqrt : √(euclideanNormSq x) = r := rfl
    have hspos : 0 < euclideanNormSq x := by rw [hs]; positivity
    have hCK := smoothCKDirac_exp_smul_apply (fun y : EuclideanPoint m =>
      A (euclideanNorm y) • (1 : EuclideanCliffordAlgebra m) +
        B (euclideanNorm y) • ((euclideanNorm y)⁻¹ • ιₘ y)) (t, x)
    simp only at hCK
    rw [hCK]
    have hfun : (fun y : EuclideanPoint m => A (euclideanNorm y) • (1 : EuclideanCliffordAlgebra m) +
        B (euclideanNorm y) • ((euclideanNorm y)⁻¹ • ιₘ y)) = fun y =>
          (fun s => A (√s)) (euclideanNormSq y) • (1 : EuclideanCliffordAlgebra m) +
            (fun s => B (√s) * (√s)⁻¹) (euclideanNormSq y) • ιₘ y :=
      funext (radial_eq_radialType A B)
    have hsq : HasDerivAt (fun s : ℝ => √s) (1 / (2 * r)) (euclideanNormSq x) := by
      have := Real.hasDerivAt_sqrt hspos.ne'
      rwa [hsqrt] at this
    have ha : HasDerivAt (fun s => A (√s)) (deriv A r * (1 / (2 * r))) (euclideanNormSq x) := by
      have := (hA r hx).hasDerivAt.comp (euclideanNormSq x) (hsqrt ▸ hsq)
      exact this
    have hb : HasDerivAt (fun s => B (√s) * (√s)⁻¹)
        (deriv B r * (1 / (2 * r)) * r⁻¹ + B r * (-(1 / (2 * r)) / r ^ 2)) (euclideanNormSq x) := by
      have h1 : HasDerivAt (fun s => B (√s)) (deriv B r * (1 / (2 * r))) (euclideanNormSq x) :=
        (hB r hx).hasDerivAt.comp (euclideanNormSq x) (hsqrt ▸ hsq)
      have h2 : HasDerivAt (fun s : ℝ => (√s)⁻¹) (-(1 / (2 * r)) / r ^ 2) (euclideanNormSq x) := by
        have := hsq.inv (by rw [hsqrt]; exact hx.ne')
        rwa [hsqrt] at this
      have := h1.mul h2
      rwa [hsqrt] at this
    rw [hfun, smoothDirac_radialType_apply ha.differentiableAt hb.differentiableAt, ha.deriv, hb.deriv,
      hsqrt, ← hr, hs, smul_smul]
    congr 1
    have hr0 : r ≠ 0 := hx.ne'
    match_scalars <;> field_simp <;> ring
  have hpos : ∀ x : EuclideanPoint m, x ≠ 0 → 0 < euclideanNorm x := fun x hx => by
    rw [euclideanNorm]
    refine Real.sqrt_pos.2 ?_
    rw [euclideanNormSq]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hx (funext hne)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
      (Finset.mem_univ i))
  constructor
  · intro h r hr
    have : NeZero m := ⟨by omega⟩
    set x : EuclideanPoint m := Pi.single 0 r
    have hx0 : x ≠ 0 := fun h0 => hr.ne' (by simpa [x] using congrFun h0 0)
    have hxr : euclideanNorm x = r := by
      rw [euclideanNorm, euclideanNormSq]
      simp only [x, Pi.single_apply]
      rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
      simp [Real.sqrt_sq hr.le]
    have h0 := h 0 x hx0
    rw [key 0 x (hpos x hx0), exp_zero, one_smul, hxr] at h0
    obtain ⟨h1, h2⟩ := eq_zero_of_smul_one_add_smul_ι_eq_zero hx0 h0
    exact ⟨h1, by simpa [hr.ne'] using h2⟩
  · intro h t x hx
    obtain ⟨h1, h2⟩ := h _ (hpos x hx)
    rw [key t x (hpos x hx), h1, h2, zero_div, zero_smul, zero_smul, add_zero, smul_zero]

/-- **`B = −A′`** [BS02, §3]: the second equation of the system. -/
theorem eq_neg_deriv_of_system {A B : ℝ → ℝ} {r : ℝ} (h : deriv A r + B r = 0) : B r = -deriv A r := by
  linarith

/-- **Bessel's equation** [BS02, §3]: with `B = −A′` near `r`, the first equation of the system is
`A″ + ((m − 1)/r) A′ + A = 0`. -/
theorem bessel_of_system {A B : ℝ → ℝ} {r : ℝ} (hBA : B =ᶠ[nhds r] fun t => -deriv A t)
    (h : A r + (1 - m) / r * B r - deriv B r = 0) :
    deriv (deriv A) r + ((m : ℝ) - 1) / r * deriv A r + A r = 0 := by
  have hd : deriv B r = -deriv (deriv A) r := by
    rw [hBA.deriv_eq, deriv.fun_neg]
  rw [hBA.eq_of_nhds, hd] at h
  linear_combination h

/-- `G = e^{x₀}(A(r) − ∂A(r))`: `ωA′(r) = ∂ A(r)` [BS02, §3]. -/
theorem besselPrimitive_eq_sub_smoothDirac (hm : 1 ≤ m) (x : EuclideanPoint m) :
    besselPrimitive m x = besselPrimitiveScalar m x - smoothDirac (besselPrimitiveScalar m) x := by
  rw [smoothDirac_besselPrimitiveScalar hm, besselPrimitive_eq_scalar_sub_vector]

/-- `φ̄ = A(r) + ∂A(r)`. -/
theorem besselPrimitiveConj_eq_add_smoothDirac (hm : 1 ≤ m) (x : EuclideanPoint m) :
    cliffordConj (besselPrimitive m x) = besselPrimitiveScalar m x + smoothDirac (besselPrimitiveScalar m) x := by
  rw [smoothDirac_besselPrimitiveScalar hm, besselPrimitiveConj_eq_scalar_add_vector]

/-! ## Errata -/

/-- `J_ν` does not vanish identically on `(0, ∞)`, `ν > −1`. -/
theorem exists_besselJ_ne_zero {ν : ℝ} (hν : -1 < ν) : ∃ r : ℝ, 0 < r ∧ besselJ ν r ≠ 0 := by
  have hc : ContinuousAt (normalizedBessel ν) 0 := (contDiff_normalizedBessel hν).continuous.continuousAt
  have h0 : 0 < normalizedBessel ν 0 := by
    rw [normalizedBessel_zero hν]; exact inv_pos.2 (Gamma_pos_of_pos (by linarith))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds h0))
  refine ⟨√(δ / 2), Real.sqrt_pos.2 (by positivity), ?_⟩
  rw [besselJ_eq_rpow_mul_normalizedBessel ν (Real.sqrt_pos.2 (by positivity)),
    Real.sq_sqrt (by positivity)]
  refine mul_ne_zero (rpow_pos_of_pos (by positivity) _).ne' (hδ' ?_).ne'
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  linarith

/-- **The printed form of `φ` fails** [BS02, §3, p. 6]: `φ(x) = r^{1−m/2}(J_{m/2−1}(r) − ωJ_{m/2}(r))` is
false; the sign of `ωJ_{m/2}` is `+`. -/
theorem not_forall_besselPrimitive_eq_printed (hm : 1 ≤ m) :
    ¬ ∀ x : EuclideanPoint m, 0 < euclideanNorm x → besselPrimitive m x = euclideanNorm x ^ (1 - (m : ℝ) / 2) •
      (besselJ ((m : ℝ) / 2 - 1) (euclideanNorm x) • (1 : EuclideanCliffordAlgebra m) -
        besselJ ((m : ℝ) / 2) (euclideanNorm x) • ((euclideanNorm x)⁻¹ • ιₘ x)) := by
  intro h
  have : NeZero m := ⟨by omega⟩
  obtain ⟨r, hr, hJ⟩ := exists_besselJ_ne_zero (ν := (m : ℝ) / 2) (neg_one_lt_zero.trans_le (by positivity))
  set x : EuclideanPoint m := Pi.single 0 r
  have hx0 : x ≠ 0 := fun h0 => hr.ne' (by simpa [x] using congrFun h0 0)
  have hxr : euclideanNorm x = r := by
    rw [euclideanNorm, euclideanNormSq]
    simp only [x, Pi.single_apply]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
    simp [Real.sqrt_sq hr.le]
  have h1 := h x (hxr ▸ hr)
  rw [besselPrimitive_eq_besselJ (by omega) (hxr ▸ hr)] at h1
  have h2 : (0 : ℝ) • (1 : EuclideanCliffordAlgebra m) +
      (2 * euclideanNorm x ^ (1 - (m : ℝ) / 2) * besselJ ((m : ℝ) / 2) (euclideanNorm x) *
        (euclideanNorm x)⁻¹) • ιₘ x = 0 := by
    have h3 := sub_eq_zero.2 h1
    rw [← h3, zero_smul, zero_add]
    simp only [smul_add, smul_sub, smul_smul]
    rw [add_sub_sub_cancel, ← add_smul]
    congr 1; ring
  have := (eq_zero_of_smul_one_add_smul_ι_eq_zero hx0 h2).2
  rw [hxr] at this
  have hrp : 0 < r ^ (1 - (m : ℝ) / 2) := rpow_pos_of_pos hr _
  have : besselJ ((m : ℝ) / 2) r = 0 := by
    have hr' : r⁻¹ ≠ 0 := inv_ne_zero hr.ne'
    have := this
    simp only [mul_eq_zero, two_ne_zero, hrp.ne', hr', false_or, or_false] at this
    exact this
  exact hJ this

/-- **The printed Property 1 for `φ̄` fails** [BS02, §3, p. 6]: `∂φ̄ = −φ̄` is false (`∂φ̄ = φ̄`). -/
theorem not_smoothDirac_besselPrimitiveConj_eq_neg_printed (hm : 1 ≤ m) :
    smoothDirac (fun x => cliffordConj (besselPrimitive m x)) ≠
      -fun x => cliffordConj (besselPrimitive m x) := by
  intro h
  rw [smoothDirac_besselPrimitiveConj hm] at h
  have h0 := congrFun h 0
  simp only [Pi.neg_apply, besselPrimitive_conj, neg_zero, besselPrimitive_zero, map_smul,
    cliffordConj_one] at h0
  have h1 := congrArg (cliffordScalarCoord m) h0
  simp only [map_smul, map_neg, cliffordScalarCoord_one, smul_eq_mul, mul_one] at h1
  have hc := (inv_pos.2 (besselWaveletConst_pos (m := m) (by omega))).ne'
  exact hc (by linarith)

/-! ## The plane-wave integral -/

theorem planeWaveHom_exp_neg_I_mul (u : unitSphere m) (t : ℝ) :
    planeWaveHom u (Complex.exp (-Complex.I * ((t : ℂ) + (0 : ℝ) * Complex.I))) =
      cos t • (1 : EuclideanCliffordAlgebra m) + sin t • ιₘ (euclideanSpaceEquiv m u) := by
  have he : Complex.exp (-Complex.I * ((t : ℂ) + (0 : ℝ) * Complex.I)) = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
    congr 1; push_cast; ring
  rw [he, planeWaveHom_apply, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg,
    Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add]

/-- The axially exponential function of degree `0` at `(0, 0)` is `1`. -/
theorem axialExponential_zero_zero :
    axialExponential m 0 (cliffordPolynomialRealize m 1) (0, 0) = 1 := by
  simp only [axialExponential, smoothAxialMul_apply, cliffordPolynomialRealize_one, mul_one,
    show euclideanNormSq (0 : EuclideanPoint m) = 0 by simp [euclideanNormSq], entirePowerSeries_axialExpCoeff_zero,
    exp_zero, map_zero, smul_zero, add_zero, one_smul]

/-- `∫ (cos⟨x, ξ⟩ + ξ sin⟨x, ξ⟩) dσ(ξ) = λ₀ G(0, x)`, `λ₀ = expPlaneWaveCoeff m 0 0`. -/
theorem sphereIntegral_cos_add_sin_eq_coeff (hm : 0 < m) (x : EuclideanPoint m) :
    sphereIntegral (fun u : unitSphere m => cos (∑ j, x j * euclideanSpaceEquiv m u j) • (1 : EuclideanCliffordAlgebra m) +
        sin (∑ j, x j * euclideanSpaceEquiv m u j) • ιₘ (euclideanSpaceEquiv m u)) =
      expPlaneWaveCoeff m 0 0 • axialExponential m 0 (cliffordPolynomialRealize m 1) (0, x) := by
  have h := planeWaveIntegral_exp_eq_smul_axialExponential hm (k := 0) (P := 1)
    one_mem_homogeneousMonogenicSubmodule (0, x)
  simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one] at h
  rw [← h, planeWaveIntegral]
  congr 1
  funext u
  rw [sphereRestrictCoord_apply, sphereCoordinates_apply, LinearEquiv.symm_apply_apply, sphereRestrict_apply,
    cliffordPolynomialRealize_one, mul_one, planeWaveCoord_apply]
  simp only
  rw [planeWaveHom_exp_neg_I_mul]

/-- `λ₀ = σ(S^{m−1})`: the plane-wave identity at `x = 0`. -/
theorem expPlaneWaveCoeff_zero_zero (hm : 0 < m) :
    expPlaneWaveCoeff m 0 0 = (sphereMeasure m).real univ := by
  have h := sphereIntegral_cos_add_sin_eq_coeff hm (0 : EuclideanPoint m)
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, cos_zero, sin_zero, one_smul, zero_smul,
    add_zero, axialExponential_zero_zero, sphereIntegral_const] at h
  have h1 := congrArg (cliffordScalarCoord m) h
  simp only [map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one] at h1
  exact h1.symm

/-- `σ(S^{m−1}) c_m = (2π)^{m/2}`. -/
theorem sphereMeasure_real_univ_mul_besselWaveletConst (hm : 0 < m) :
    (sphereMeasure m).real univ * besselWaveletConst m = (2 * π) ^ ((m : ℝ) / 2) := by
  rw [sphereMeasure_real_univ_eq_two_mul, besselWaveletConst]
  have hG : 0 < Gamma ((m : ℝ) / 2) := Gamma_pos_of_pos (by positivity)
  have hs : √π ^ m = π ^ ((m : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul pi_pos.le]; ring_nf
  have h2 : (2 : ℝ) ^ ((m : ℝ) / 2) = 2 * 2 ^ ((m : ℝ) / 2 - 1) := by
    rw [rpow_sub two_pos, rpow_one]; field_simp
  rw [hs, mul_rpow zero_le_two pi_pos.le, h2]
  field_simp

/-- **The plane-wave integral** [BS02, §4]:
`∫_{S^{m−1}} (cos⟨x, ξ⟩ + ξ sin⟨x, ξ⟩) dσ(ξ) = (2π)^{m/2} φ(x)`. -/
theorem sphereIntegral_cos_add_sin (hm : 0 < m) (x : EuclideanPoint m) :
    sphereIntegral (fun u : unitSphere m => cos (∑ j, x j * euclideanSpaceEquiv m u j) • (1 : EuclideanCliffordAlgebra m) +
        sin (∑ j, x j * euclideanSpaceEquiv m u j) • ιₘ (euclideanSpaceEquiv m u)) =
      (2 * π) ^ ((m : ℝ) / 2) • besselPrimitive m x := by
  rw [sphereIntegral_cos_add_sin_eq_coeff hm, expPlaneWaveCoeff_zero_zero hm, besselPrimitive, besselPrimitiveCK,
    smul_smul, ← sphereMeasure_real_univ_mul_besselWaveletConst hm, mul_assoc,
    mul_inv_cancel₀ (besselWaveletConst_pos hm).ne', mul_one]

/-- The odd part: `∫ (sin⟨x, ξ⟩ − ξ cos⟨x, ξ⟩) dσ(ξ) = 0`, by `ξ ↦ −ξ`. -/
theorem sphereIntegral_sin_sub_cos (x : EuclideanPoint m) :
    sphereIntegral (fun u : unitSphere m => sin (∑ j, x j * euclideanSpaceEquiv m u j) • (1 : EuclideanCliffordAlgebra m) -
        cos (∑ j, x j * euclideanSpaceEquiv m u j) • ιₘ (euclideanSpaceEquiv m u)) = 0 := by
  set F : unitSphere m → EuclideanCliffordAlgebra m := fun u => sin (∑ j, x j * euclideanSpaceEquiv m u j) •
    (1 : EuclideanCliffordAlgebra m) - cos (∑ j, x j * euclideanSpaceEquiv m u j) • ιₘ (euclideanSpaceEquiv m u)
  have hodd : ∀ u, F (sphereAntipode m u) = -F u := fun u => by
    simp only [F, coe_sphereAntipode, map_neg, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, sin_neg, cos_neg,
      neg_smul, smul_neg]
    abel
  have h := sphereIntegral_comp_sphereAntipode F
  simp only [hodd, sphereIntegral_neg] at h
  have h2 : (2 : ℝ) • sphereIntegral F = 0 := by rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end CliffordAnalysis
