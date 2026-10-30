/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AppellPlaneWave
public import CliffordAnalysis.Axial.AxialExponential
public import CliffordAnalysis.CKSmooth.PlaneWaveFunkHecke
public import CliffordAnalysis.Polynomial.PositionPowerDirac
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.RingTheory.Flat.Basic

/-!
# Exponential plane waves give the axial exponentials

[DSS92, III.4.2, pp. 339–340]: integrating the exponential plane wave against a spherical
monogenic `P ∈ M_k` gives the axially exponential function of degree `k` of
`Axial/AxialExponential.lean`. In the library's real form, with `ψ_ω(i) = −ω`,

`∫ ψ_ω((−i)ᵏ e^{−i(⟨x, ω⟩ + i x₀)}) P(ω) dσ(ω) = c_k e^{x₀} (α(|x|²) − 2x α'(|x|²)) P(x)`,

`c_k = (−1)ᵏ λ_k(tᵏ)/k!`, `n ≥ 1` (`planeWaveIntegral_exp_eq_smul_axialExponential`). The
integrand is `e^{x₀} ωᵏ (cos⟨x, ω⟩ + ω sin⟨x, ω⟩) P(ω) = e^{x₀} ∑_b ⟨x, ω⟩ᵇ ω^{b+k} P(ω)/b!`; the
weight `ωᵏ`, the image of the source's `iᵏ`-type constant, keeps odd `k` from integrating to `0`.

## The argument

The source evaluates the integral through Bessel functions and the Funk–Hecke constants of
`e^{ipt}`. Here neither is computed: both sides are `e^{x₀}` times a power series in `x`, and
their coefficients obey the same recursion.

* `K_b(x) = ∫ ⟨x, ω⟩ᵇ ω^{b+k} P(ω) dσ(ω)` (`expPlaneWaveMoment`). By Funk–Hecke and homogeneity,
  `K_b = 0` for `b < k` (`expPlaneWaveMoment_eq_zero`, from `λ_j(tᵇ) = 0` for `b < j`) and
  `K_{k+j} = μ_{k+j} xʲ P` (`expPlaneWaveMoment_eq`), `μ_{k+j} = (−1)ᵏ λ(t^{k+j})` with `λ_k` or
  `λ_{k+1}` by the parity of `j`.
* The plane wave of `(−i)ᵏ (−i z)ᵇ` is the polynomial wave `ωᵏ (x₀ + ⟨x, ω⟩ ω)ᵇ`; its integral is
  `∑_c C(b, c) x₀^{b−c} K_c(x)` (`planeWaveIntegral_polyPlaneWave`) and is monogenic
  (`smoothCKDirac_planeWaveIntegral`). On `x₀ = 0` this reads
  `(k + j + 1) K_{k+j} + D K_{k+j+1} = 0`, and `D(x^{j+1} P) = −κ(j + 1) xʲ P` turns it into
  `(k + j + 1) μ_{k+j} = κ(j + 1) μ_{k+j+1}` on the line of `xʲ P`
  (`expPlaneWaveCoeff_succ_smul`). Since `x^{j+1} P = x · xʲ P`, the relation carries to the next
  line without knowing `P ≠ 0`, and `μ_{k+j}/(k+j)!` is `c_k (−1)ⁱ αᵢ` for `j = 2i` and
  `c_k (−1)ⁱ αᵢ/(n + 2k + 2i)` for `j = 2i + 1` (`expPlaneWaveCoeff_div_factorial`) — the
  coefficients of `α` and `−2α'` against `x^{2i} = (−|x|²)ⁱ`.
* The series of the integrand is integrated termwise under the bound `e^{x₀} Rᵇ/b!`
  (`hasSum_expPlaneWaveIntegral`).

The source writes `E_± = ½(1 ∓ i t/|t|) e^{i⟨x, t⟩ ∓ x₀|t|}` (p. 339); these do not sum to its
`(4.6)` and are not monogenic. The exponent is `± x₀|t|`: then `E_+ + E_− = Exp`, each is
monogenic, and `E_+` carries the `e^{x₀}` of `E_k`. The real form above is the corrected `E_+`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped Matrix

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### Moments against `xʲ P` -/

/-- On the sphere, `ωᵐ P(ω) = (−1)^{⌊m/2⌋} (P(ω) or ω P(ω))`. -/
theorem sphereRestrict_polynomialPositionPower (m : ℕ) (P : CliffordPolynomial n)
    (ω : unitSphere n) :
    sphereRestrict n (polynomialPositionPower m P) ω =
      (-1 : ℝ) ^ (m / 2) • (if Even m then sphereRestrict n P ω else
        ιₙ (spherePoint ω) * sphereRestrict n P ω) := by
  rw [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPositionPower, ← sphereRestrict_apply]
  change ιₙ (spherePoint ω) ^ m * _ = _
  rw [ι_pow_eq_parity, spherePoint_dotProduct_self]
  split_ifs <;> simp

/-- The moments of the exponential plane wave against `P ∈ M_k`:
`K_b(x) = ∫ ⟨x, ω⟩ᵇ ω^{b+k} P(ω) dσ(ω)`. -/
def expPlaneWaveMoment (k b : ℕ) (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  sphereIntegral fun ω =>
    (x ⬝ᵥ spherePoint ω) ^ b • sphereRestrict n (polynomialPositionPower (b + k) P) ω

theorem integrable_dotProduct_pow_smul_sphereRestrict (x : EuclideanPoint n) (b : ℕ)
    (Q : CliffordPolynomial n) :
    Integrable (sphereCoordinates fun ω => (x ⬝ᵥ spherePoint ω) ^ b • sphereRestrict n Q ω)
      (sphereMeasure n) :=
  integrable_sphereCoordinates_smul ((continuous_dotProduct_spherePoint x).pow b)
    (integrable_sphereCoordinates (continuous_sphereCoordinates_sphereRestrict Q))

/-- `K_b` is homogeneous of degree `b`. -/
theorem expPlaneWaveMoment_smul (k b : ℕ) (P : CliffordPolynomial n) (r : ℝ)
    (x : EuclideanPoint n) :
    expPlaneWaveMoment k b P (r • x) = r ^ b • expPlaneWaveMoment k b P x := by
  rw [expPlaneWaveMoment, expPlaneWaveMoment, ← sphereIntegral_smul]
  congr 1
  funext ω
  rw [smul_dotProduct, smul_eq_mul, mul_pow, smul_smul]

/-- `λ_j(tᵇ) = 0` for `b < j`: `tᵇ` is a combination of `Z_0, …, Z_b`, orthogonal to `Z_j`. -/
theorem funkHeckeCoefficient_pow_eq_zero {b j : ℕ} (hbj : b < j) :
    funkHeckeCoefficient n j (fun t => t ^ b) = 0 := by
  rcases isEmpty_or_nonempty (unitSphere n) with h | hne
  · exact funkHeckeCoefficient_of_isEmpty j _
  obtain ⟨η⟩ := hne
  rw [funkHeckeCoefficient_eq j _ η]
  have hsum : ∀ ω : unitSphere n, inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ^ b =
      ∑ i ∈ Finset.range (b + 1), funkHeckeCoefficient n i (fun t => t ^ b) *
        zonalKernel n i η ω := fun ω => by
    have h := eval_inner_eq_sum_funkHeckeCoefficient_mul_zonalKernel (Polynomial.X ^ b) ω η
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.natDegree_X_pow] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [zonalKernel_comm]
  have hint : ∀ i, Integrable (fun ω => funkHeckeCoefficient n i (fun t => t ^ b) *
      zonalKernel n i η ω * zonalKernel n j ω η) (sphereMeasure n) := fun i =>
    integrable_sphereMeasure_of_continuous
      ((continuous_const.mul (continuous_zonalKernel_right i η)).mul
        (continuous_zonalKernel_left j η))
  simp_rw [hsum, Finset.sum_mul]
  rw [integral_finsetSum _ fun i _ => hint i, Finset.sum_eq_zero, zero_div]
  intro i hi
  have hij : i ≠ j := by simp at hi; omega
  simp_rw [mul_assoc]
  rw [integral_const_mul]
  have h0 := integral_zonalKernel_mul_eq_zero_of_ne
    (zonalKernel_mem_sphericalHarmonicSubmodule i η) hij η
  simp_rw [zonalKernel_comm j _ η, mul_comm (zonalKernel n i η _)] at h0 ⊢
  rw [h0, mul_zero]

/-- The constant `μ_{k+j} = (−1)ᵏ λ(t^{k+j})` of `K_{k+j} = μ_{k+j} xʲ P`, with `λ = λ_k` for even `j`
and `λ_{k+1}` for odd `j`. -/
def expPlaneWaveCoeff (n k j : ℕ) : ℝ :=
  (-1) ^ k * funkHeckeCoefficient n (if Even j then k else k + 1) (fun t => t ^ (k + j))

theorem spherePoint_dotProduct_spherePoint (η ω : unitSphere n) :
    spherePoint η ⬝ᵥ spherePoint ω = inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η := by
  rw [real_inner_comm, inner_eq_dotProduct_spherePoint]
  rfl

/-- **The moments by Funk–Hecke**, at a point of the sphere. -/
theorem expPlaneWaveMoment_spherePoint {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (j : ℕ) (η : unitSphere n) :
    expPlaneWaveMoment k (k + j) P (spherePoint η) =
      expPlaneWaveCoeff n k j • cliffordPolynomialRealize n (polynomialPositionPower j P)
        (spherePoint η) := by
  have hrw : cliffordPolynomialRealize n (polynomialPositionPower j P) (spherePoint η) =
      sphereRestrict n (polynomialPositionPower j P) η := rfl
  rw [hrw, sphereRestrict_polynomialPositionPower, expPlaneWaveMoment]
  simp_rw [sphereRestrict_polynomialPositionPower, spherePoint_dotProduct_spherePoint]
  rw [show (k + j + k) / 2 = k + j / 2 by omega]
  have hFc : ContinuousOn (fun t : ℝ => t ^ (k + j)) (Icc (-1) 1) := (continuous_pow _).continuousOn
  by_cases hj : Even j
  · have he : Even (k + j + k) := Nat.even_iff.2 (by have := Nat.even_iff.1 hj; omega)
    simp only [he, hj, ite_true, smul_smul]
    simp_rw [mul_comm _ ((-1 : ℝ) ^ (k + j / 2)), ← smul_smul]
    have h := sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic hFc hP η
    rw [sphereIntegral_smul, h, expPlaneWaveCoeff, ite_eq_left hj, smul_smul,
      smul_smul, pow_add]
    congr 1
    ring
  · have he : ¬Even (k + j + k) := fun h => hj (Nat.even_iff.2 (by have := Nat.even_iff.1 h; omega))
    simp only [he, hj, ite_false, smul_smul]
    simp_rw [mul_comm _ ((-1 : ℝ) ^ (k + j / 2)), ← smul_smul]
    have h := sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic hFc hP η
    simp only [spherePoint] at h ⊢
    rw [sphereIntegral_smul, h, expPlaneWaveCoeff, ite_eq_right hj, smul_smul, smul_smul, pow_add]
    congr 1
    ring

/-- For `b < k` the moments vanish: `λ_k(tᵇ) = λ_{k+1}(tᵇ) = 0`. -/
theorem expPlaneWaveMoment_spherePoint_of_lt {k b : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (hb : b < k) (η : unitSphere n) :
    expPlaneWaveMoment k b P (spherePoint η) = 0 := by
  rw [expPlaneWaveMoment]
  simp_rw [sphereRestrict_polynomialPositionPower, spherePoint_dotProduct_spherePoint, smul_smul,
    mul_comm _ ((-1 : ℝ) ^ ((b + k) / 2)), ← smul_smul]
  have hFc : ContinuousOn (fun t : ℝ => t ^ b) (Icc (-1) 1) := (continuous_pow _).continuousOn
  rw [sphereIntegral_smul]
  split_ifs
  · have h := sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic hFc hP η
    rw [h, funkHeckeCoefficient_pow_eq_zero hb, zero_smul, smul_zero]
  · have h := sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic hFc hP η
    simp only [spherePoint] at h ⊢
    rw [h, funkHeckeCoefficient_pow_eq_zero (by omega), zero_smul, smul_zero]

/-- Every point is `r η` with `η` on the sphere, `n ≥ 1`. -/
theorem exists_eq_smul_spherePoint (hn : 0 < n) (x : EuclideanPoint n) :
    ∃ (r : ℝ) (η : unitSphere n), x = r • spherePoint η := by
  obtain ⟨r, u, hu, hy⟩ := exists_smul_mem_unitSphere hn ((euclideanSpaceEquiv n).symm x)
  refine ⟨r, ⟨u, hu⟩, ?_⟩
  apply (euclideanSpaceEquiv n).symm.injective
  simp [spherePoint, hy]

/-- **The moments are `K_{k+j} = μ_{k+j} xʲ P`**, by Funk–Hecke and homogeneity. -/
theorem expPlaneWaveMoment_eq (hn : 0 < n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (j : ℕ) (x : EuclideanPoint n) :
    expPlaneWaveMoment k (k + j) P x =
      expPlaneWaveCoeff n k j • cliffordPolynomialRealize n (polynomialPositionPower j P) x := by
  obtain ⟨r, η, rfl⟩ := exists_eq_smul_spherePoint hn x
  rw [expPlaneWaveMoment_smul, expPlaneWaveMoment_spherePoint hP,
    cliffordPolynomialRealize_smul_of_mem_homogeneous
      (polynomialPositionPower_mem_homogeneous j ((mem_homogeneousMonogenicSubmodule P).1 hP).1),
    smul_comm]

/-- `K_b = 0` for `b < k`. -/
theorem expPlaneWaveMoment_eq_zero (hn : 0 < n) {k b : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (hb : b < k) (x : EuclideanPoint n) :
    expPlaneWaveMoment k b P x = 0 := by
  obtain ⟨r, η, rfl⟩ := exists_eq_smul_spherePoint hn x
  rw [expPlaneWaveMoment_smul, expPlaneWaveMoment_spherePoint_of_lt hP hb, smul_zero]

/-! ### The recursion from monogenicity -/

/-- `(t + s v)ᵇ = ∑_c C(b, c) t^{b−c} s^c v^c`. -/
theorem algebraMap_add_smul_pow {A : Type*} [Ring A] [Algebra ℝ A] (t s : ℝ) (v : A) (b : ℕ) :
    (algebraMap ℝ A t + s • v) ^ b =
      ∑ c ∈ Finset.range (b + 1), ((b.choose c : ℝ) * t ^ (b - c) * s ^ c) • v ^ c := by
  rw [add_comm, (Commute.add_pow (Algebra.commutes t (s • v)).symm b)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_pow, ← map_pow, ← map_natCast (algebraMap ℝ A), smul_mul_assoc, smul_mul_assoc,
    mul_assoc, ← map_mul, ← Algebra.commutes, ← Algebra.smul_def, smul_smul]
  congr 1
  ring

theorem planeWaveHom_neg_I (ω : unitSphere n) : planeWaveHom ω (-I) = ιₙ (spherePoint ω) := by
  rw [map_neg, planeWaveHom_I, neg_neg]
  rfl

/-- **The polynomial plane waves**: `∫ ωᵏ (x₀ + ⟨x, ω⟩ ω)ᵇ P(ω) dσ(ω) = ∑_c C(b, c) x₀^{b−c} K_c(x)`,
the plane wave of `(−i)ᵏ (−i z)ᵇ`. -/
theorem planeWaveIntegral_polyPlaneWave (k b : ℕ) (P : CliffordPolynomial n) (t : ℝ)
    (x : EuclideanPoint n) :
    planeWaveIntegral n (fun z => (-I) ^ k * (-I * z) ^ b) (sphereRestrictCoord n P) (t, x) =
      ∑ c ∈ Finset.range (b + 1),
        ((b.choose c : ℝ) * t ^ (b - c)) • expPlaneWaveMoment k c P x := by
  have hpt : ∀ ω : unitSphere n,
      planeWaveHom ω ((-I) ^ k * (-I * planeWaveCoord ω (t, x)) ^ b) *
          (euclideanCliffordCoordinateEquiv n).symm (sphereRestrictCoord n P ω) =
        ∑ c ∈ Finset.range (b + 1), ((b.choose c : ℝ) * t ^ (b - c)) •
          ((x ⬝ᵥ spherePoint ω) ^ c • sphereRestrict n (polynomialPositionPower (c + k) P) ω) := by
    intro ω
    have hι : ιₙ (spherePoint ω) * ιₙ (euclideanSpaceEquiv n ω) = -1 :=
      ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv ω)
    have hz : planeWaveHom ω (-I * planeWaveCoord ω (t, x)) =
        algebraMap ℝ _ t + (x ⬝ᵥ spherePoint ω) • ιₙ (spherePoint ω) := by
      rw [map_mul, planeWaveHom_neg_I, planeWaveCoord_apply, planeWaveHom_apply]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      rw [mul_sub, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, mul_smul_comm, hι,
        Algebra.algebraMap_eq_smul_one, smul_neg, sub_neg_eq_add, add_comm]
      rfl
    rw [sphereRestrictCoord_apply, sphereCoordinates_apply, LinearEquiv.symm_apply_apply, map_mul,
      map_pow, map_pow, planeWaveHom_neg_I, hz, algebraMap_add_smul_pow, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPositionPower]
    rw [mul_smul_comm, smul_mul_assoc, ← pow_add, smul_smul, add_comm k c]
    congr 1
  rw [planeWaveIntegral]
  simp_rw [hpt]
  rw [sphereIntegral_finset_sum _ fun c _ => integrable_sphereCoordinates_smul
    continuous_const (integrable_dotProduct_pow_smul_sphereRestrict x c _)]
  exact Finset.sum_congr rfl fun c _ => sphereIntegral_smul _ _

/-- On `x₀ = 0` the polynomial plane wave is the moment `K_b`. -/
theorem planeWaveIntegral_polyPlaneWave_zero (k b : ℕ) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    planeWaveIntegral n (fun z => (-I) ^ k * (-I * z) ^ b) (sphereRestrictCoord n P) (0, x) =
      expPlaneWaveMoment k b P x := by
  rw [planeWaveIntegral_polyPlaneWave, Finset.sum_eq_single b]
  · simp
  · intro c hc hcb
    have : b - c ≠ 0 := by simp at hc; omega
    simp [zero_pow this]
  · simp

/-- `∂₀` of the polynomial plane wave on `x₀ = 0`: `(m + 1) K_m`. -/
theorem smoothCKTimeDerivative_polyPlaneWave (k m : ℕ) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    smoothCKTimeDerivative
        (planeWaveIntegral n (fun z => (-I) ^ k * (-I * z) ^ (m + 1)) (sphereRestrictCoord n P))
        (0, x) = ((m + 1 : ℕ) : ℝ) • expPlaneWaveMoment k m P x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply, map_smul]
  funext s
  simp only [planeWaveIntegral_polyPlaneWave, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  have hd : HasDerivAt (fun t : ℝ => ∑ c ∈ Finset.range (m + 1 + 1), ((m + 1).choose c : ℝ) *
        t ^ (m + 1 - c) * euclideanCliffordCoordinateEquiv n (expPlaneWaveMoment k c P x) s)
      (∑ c ∈ Finset.range (m + 1 + 1), ((m + 1).choose c : ℝ) *
        (((m + 1 - c : ℕ) : ℝ) * (0 : ℝ) ^ (m + 1 - c - 1)) *
          euclideanCliffordCoordinateEquiv n (expPlaneWaveMoment k c P x) s) 0 :=
    HasDerivAt.fun_sum fun c _ => ((hasDerivAt_pow _ 0).const_mul _).mul_const _
  rw [hd.deriv, Finset.sum_eq_single m]
  · simp
  · intro c hc hcm
    simp only [Finset.mem_range] at hc
    rcases Nat.lt_or_ge c m with h | h
    · rw [zero_pow (by omega)]
      simp
    · rw [show m + 1 - c = 0 by omega]
      simp
  · simp

/-- **The recursion** `(k + j + 1) μ_{k+j} = κ(j + 1) μ_{k+j+1}`, on the line of `xʲ P`: on
`x₀ = 0`, `(∂₀ + D)` of the polynomial plane wave of degree `k + j + 1` is
`(k + j + 1) K_{k+j} − μ_{k+j+1} κ(j + 1) xʲ P = 0` (`polynomialDirac_polynomialPositionPower_succ`). -/
theorem expPlaneWaveCoeff_succ_smul (hn : 0 < n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (j : ℕ) (x : EuclideanPoint n) :
    (((k + j + 1 : ℕ) : ℝ) * expPlaneWaveCoeff n k j) •
        cliffordPolynomialRealize n (polynomialPositionPower j P) x =
      (positionPowerDiracConstant n k (j + 1) * expPlaneWaveCoeff n k (j + 1)) •
        cliffordPolynomialRealize n (polynomialPositionPower j P) x := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hf : Differentiable ℂ fun z : ℂ => (-I) ^ k * (-I * z) ^ (k + j + 1) :=
    by fun_prop
  have h0 := smoothCKDirac_planeWaveIntegral hf (sphereRestrictCoord n P) (0, x)
  rw [smoothCKDirac, smoothCKTimeDerivative_polyPlaneWave, expPlaneWaveMoment_eq hn hP] at h0
  have hslice : (fun y => planeWaveIntegral n (fun z => (-I) ^ k * (-I * z) ^ (k + j + 1))
      (sphereRestrictCoord n P) (0, y)) = cliffordPolynomialRealize n
        (expPlaneWaveCoeff n k (j + 1) • polynomialPositionPower (j + 1) P) := by
    funext y
    rw [planeWaveIntegral_polyPlaneWave_zero, map_smul, show k + j + 1 = k + (j + 1) from rfl,
      expPlaneWaveMoment_eq hn hP]
    rfl
  rw [smoothCKSpatialDirac] at h0
  simp only at h0
  rw [hslice, smoothDirac_cliffordPolynomialRealize, ← polynomialDiracLinearMap_apply, map_smul,
    polynomialDiracLinearMap_apply, polynomialDirac_polynomialPositionPower_succ hPh hPm, map_smul,
    map_neg, map_smul] at h0
  simp only [Pi.smul_apply, Pi.neg_apply] at h0
  rw [← sub_eq_zero, ← h0]
  module

/-! ### The coefficients -/

/-- Cancel a nonzero scalar factor on both sides. -/
theorem smul_eq_smul_of_mul_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {c a b : ℝ} (hc : c ≠ 0)
    {v : V} (h : (c * a) • v = (c * b) • v) : a • v = b • v := by
  have := congrArg (c⁻¹ • ·) h
  simpa [smul_smul, ← mul_assoc, inv_mul_cancel₀ hc] using this

/-- **One step of the coefficients**: if `μ_{k+j}/(k+j)!` acts on the line of `xʲ P` as `w`, then
`μ_{k+j+1}/(k+j+1)!` acts on that of `x^{j+1} P` as `w/κ(j + 1)`. -/
theorem expPlaneWaveCoeff_div_factorial_succ (hn : 0 < n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (j : ℕ) {w : ℝ}
    (hw : ∀ x, (expPlaneWaveCoeff n k j / (k + j).factorial) •
      cliffordPolynomialRealize n (polynomialPositionPower j P) x =
        w • cliffordPolynomialRealize n (polynomialPositionPower j P) x)
    (x : EuclideanPoint n) :
    (expPlaneWaveCoeff n k (j + 1) / (k + j + 1).factorial) •
        cliffordPolynomialRealize n (polynomialPositionPower (j + 1) P) x =
      (w / positionPowerDiracConstant n k (j + 1)) •
        cliffordPolynomialRealize n (polynomialPositionPower (j + 1) P) x := by
  have hκ := (positionPowerDiracConstant_succ_pos hn k j).ne'
  have hF : ((k + j + 1).factorial : ℝ) ≠ 0 := by positivity
  have hF' : ((k + j).factorial : ℝ) ≠ 0 := by positivity
  have hstep : ∀ y, (expPlaneWaveCoeff n k (j + 1) / (k + j + 1).factorial) •
      cliffordPolynomialRealize n (polynomialPositionPower j P) y =
        (w / positionPowerDiracConstant n k (j + 1)) •
          cliffordPolynomialRealize n (polynomialPositionPower j P) y := fun y => by
    have h := expPlaneWaveCoeff_succ_smul hn hP j y
    rw [show (((k + j + 1 : ℕ) : ℝ) * expPlaneWaveCoeff n k j) =
        (k + j + 1).factorial * (expPlaneWaveCoeff n k j / (k + j).factorial) by
          rw [Nat.factorial_succ]; push_cast; field_simp,
      show positionPowerDiracConstant n k (j + 1) * expPlaneWaveCoeff n k (j + 1) =
        (k + j + 1).factorial * (positionPowerDiracConstant n k (j + 1) *
          (expPlaneWaveCoeff n k (j + 1) / (k + j + 1).factorial)) by field_simp] at h
    have h' := smul_eq_smul_of_mul_smul hF h
    rw [hw] at h'
    refine smul_eq_smul_of_mul_smul hκ ?_
    rw [← h', mul_div_cancel₀ _ hκ]
  rw [cliffordPolynomialRealize_polynomialPositionPower, pow_succ', mul_assoc,
    ← cliffordPolynomialRealize_polynomialPositionPower, ← mul_smul_comm, ← mul_smul_comm, hstep]

/-- **The coefficients of the expansion**: `μ_{k+j}/(k+j)!` acts on the line of `xʲ P` as
`c (−1)ⁱ αᵢ` for `j = 2i` and `c (−1)ⁱ αᵢ/(n + 2k + 2i)` for `j = 2i + 1`, `c = μ_k/k!`. -/
theorem expPlaneWaveCoeff_div_factorial (hn : 0 < n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (i : ℕ) :
    (∀ x, (expPlaneWaveCoeff n k (2 * i) / (k + 2 * i).factorial) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * i) P) x =
      (expPlaneWaveCoeff n k 0 / k.factorial * (-1) ^ i *
          axialExpCoeff ((n : ℝ) + 2 * k) i) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * i) P) x) ∧
    (∀ x, (expPlaneWaveCoeff n k (2 * i + 1) / (k + 2 * i + 1).factorial) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * i + 1) P) x =
      (expPlaneWaveCoeff n k 0 / k.factorial * (-1) ^ i *
          axialExpCoeff ((n : ℝ) + 2 * k) i / ((n : ℝ) + 2 * k + 2 * i)) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * i + 1) P) x) := by
  have hodd : ∀ i, (∀ x, (expPlaneWaveCoeff n k (2 * i) / (k + 2 * i).factorial) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * i) P) x =
      (expPlaneWaveCoeff n k 0 / k.factorial * (-1) ^ i *
          axialExpCoeff ((n : ℝ) + 2 * k) i) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * i) P) x) →
      ∀ x, (expPlaneWaveCoeff n k (2 * i + 1) / (k + 2 * i + 1).factorial) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * i + 1) P) x =
      (expPlaneWaveCoeff n k 0 / k.factorial * (-1) ^ i *
          axialExpCoeff ((n : ℝ) + 2 * k) i / ((n : ℝ) + 2 * k + 2 * i)) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * i + 1) P) x := fun i h x => by
    have hκ : positionPowerDiracConstant n k (2 * i + 1) = (n : ℝ) + 2 * k + 2 * i := by
      simp only [positionPowerDiracConstant, Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i),
        ite_false]
      push_cast
      ring
    rw [expPlaneWaveCoeff_div_factorial_succ hn hP (2 * i) h x, hκ]
  induction i with
  | zero =>
    refine ⟨fun x => by simp [axialExpCoeff], hodd 0 fun x => by simp [axialExpCoeff]⟩
  | succ i ih =>
    have heven : ∀ x, (expPlaneWaveCoeff n k (2 * (i + 1)) / (k + 2 * (i + 1)).factorial) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * (i + 1)) P) x =
      (expPlaneWaveCoeff n k 0 / k.factorial * (-1) ^ (i + 1) *
          axialExpCoeff ((n : ℝ) + 2 * k) (i + 1)) •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * (i + 1)) P) x := fun x => by
      have hκ : positionPowerDiracConstant n k (2 * i + 1 + 1) = 2 * (i : ℝ) + 2 := by
        simp only [positionPowerDiracConstant, show Even (2 * i + 1 + 1) from ⟨i + 1, by ring⟩,
          ite_true]
        push_cast
        ring
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring,
        show k + (2 * i + 1 + 1) = k + (2 * i + 1) + 1 by ring,
        expPlaneWaveCoeff_div_factorial_succ hn hP (2 * i + 1)
          (w := expPlaneWaveCoeff n k 0 / k.factorial * (-1) ^ i *
            axialExpCoeff ((n : ℝ) + 2 * k) i / ((n : ℝ) + 2 * k + 2 * i)) (fun y => by
          rw [show k + (2 * i + 1) = k + 2 * i + 1 by ring]; exact ih.2 y) x, hκ]
      have h1 : (n : ℝ) + 2 * k + 2 * i ≠ 0 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        positivity
      have h2 : (2 * (i : ℝ) + 2) ≠ 0 := by positivity
      congr 1
      simp only [axialExpCoeff]
      field_simp
      ring
    exact ⟨heven, hodd (i + 1) heven⟩

/-! ### The exponential plane wave as a series -/

/-- Termwise integration over the sphere, under a summable uniform bound. -/
theorem hasSum_sphereIntegral_of_bound {F : ℕ → unitSphere n → EuclideanCliffordAlgebra n}
    {G : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : ∀ b, Continuous (sphereCoordinates (F b))) {c : ℕ → ℝ} (hc : Summable c)
    (hb : ∀ b ω, ‖sphereCoordinates (F b) ω‖ ≤ c b)
    (hs : ∀ ω, HasSum (fun b => sphereCoordinates (F b) ω) (sphereCoordinates G ω)) :
    HasSum (fun b => euclideanCliffordCoordinateEquiv n (sphereIntegral (F b)))
      (euclideanCliffordCoordinateEquiv n (sphereIntegral G)) := by
  simp only [euclideanCliffordCoordinateEquiv_sphereIntegral]
  exact hasSum_integral_of_dominated_convergence (fun b _ => c b)
    (fun b => (hF b).aestronglyMeasurable) (fun b => ae_of_all _ (hb b))
    (ae_of_all _ fun _ => hc) (integrable_const _) (ae_of_all _ hs)

/-- `ωᵐ P(ω)` as a product. -/
theorem sphereRestrict_polynomialPositionPower_eq_mul (m : ℕ) (P : CliffordPolynomial n)
    (ω : unitSphere n) :
    sphereRestrict n (polynomialPositionPower m P) ω =
      ιₙ (spherePoint ω) ^ m * sphereRestrict n P ω := by
  rw [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPositionPower]
  rfl

theorem ι_spherePoint_pow_two_mul (ω : unitSphere n) (m : ℕ) :
    ιₙ (spherePoint ω) ^ (2 * m) = (-1 : ℝ) ^ m • (1 : EuclideanCliffordAlgebra n) := by
  rw [ι_pow_eq_parity, spherePoint_dotProduct_self, ite_eq_left (even_two_mul m),
    show 2 * m / 2 = m by omega]

/-- **The exponential plane wave as a series, pointwise**: `ψ_ω((−i)ᵏ e^{−i z}) P(ω)`, with
`z = ⟨x, ω⟩ + i x₀`, is `e^{x₀} ∑_b ⟨x, ω⟩ᵇ/b! ω^{b+k} P(ω)`. -/
theorem hasSum_expPlaneWave_pointwise (k : ℕ) (P : CliffordPolynomial n) (x₀ : ℝ)
    (x : EuclideanPoint n) (ω : unitSphere n) :
    HasSum (fun b => euclideanCliffordCoordinateEquiv n
        ((Real.exp x₀ / b.factorial * (x ⬝ᵥ spherePoint ω) ^ b) •
          sphereRestrict n (polynomialPositionPower (b + k) P) ω))
      (euclideanCliffordCoordinateEquiv n
        (planeWaveHom ω ((-I) ^ k * Complex.exp (-I * planeWaveCoord ω (x₀, x))) *
          (euclideanCliffordCoordinateEquiv n).symm (sphereRestrictCoord n P ω))) := by
  obtain ⟨s, hs⟩ : ∃ s, s = x ⬝ᵥ spherePoint ω := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = ιₙ (spherePoint ω) ^ k * sphereRestrict n P ω := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ιₙ (spherePoint ω) ^ (k + 1) * sphereRestrict n P ω := ⟨_, rfl⟩
  simp only [← hs]
  have he : HasSum (fun m => euclideanCliffordCoordinateEquiv n
      ((Real.exp x₀ / (2 * m).factorial * s ^ (2 * m)) •
        sphereRestrict n (polynomialPositionPower (2 * m + k) P) ω))
      ((Real.exp x₀ * Real.cos s) • euclideanCliffordCoordinateEquiv n V) := by
    convert ((Real.hasSum_cos s).mul_left (Real.exp x₀)).smul_const
      (euclideanCliffordCoordinateEquiv n V) using 1
    funext m
    rw [sphereRestrict_polynomialPositionPower_eq_mul, pow_add, ι_spherePoint_pow_two_mul,
      smul_mul_assoc, one_mul, smul_mul_assoc, ← hV, map_smul, map_smul, smul_smul]
    congr 1
    ring
  have ho : HasSum (fun m => euclideanCliffordCoordinateEquiv n
      ((Real.exp x₀ / (2 * m + 1).factorial * s ^ (2 * m + 1)) •
        sphereRestrict n (polynomialPositionPower (2 * m + 1 + k) P) ω))
      ((Real.exp x₀ * Real.sin s) • euclideanCliffordCoordinateEquiv n W) := by
    convert ((Real.hasSum_sin s).mul_left (Real.exp x₀)).smul_const
      (euclideanCliffordCoordinateEquiv n W) using 1
    funext m
    rw [sphereRestrict_polynomialPositionPower_eq_mul, show 2 * m + 1 + k = 2 * m + (k + 1) by ring,
      pow_add (ιₙ (spherePoint ω)), ι_spherePoint_pow_two_mul, smul_mul_assoc, one_mul,
      smul_mul_assoc, ← hW, map_smul,
      map_smul, smul_smul]
    congr 1
    ring
  have hre : (Complex.exp (-I * planeWaveCoord ω (x₀, x))).re = Real.exp x₀ * Real.cos s := by
    rw [planeWaveCoord_apply, Complex.exp_re]
    simp [hs, dotProduct, spherePoint]
  have him : (Complex.exp (-I * planeWaveCoord ω (x₀, x))).im = -(Real.exp x₀ * Real.sin s) := by
    rw [planeWaveCoord_apply, Complex.exp_im]
    simp [hs, dotProduct, spherePoint]
  have key : euclideanCliffordCoordinateEquiv n
      (planeWaveHom ω ((-I) ^ k * Complex.exp (-I * planeWaveCoord ω (x₀, x))) *
        (euclideanCliffordCoordinateEquiv n).symm (sphereRestrictCoord n P ω)) =
      (Real.exp x₀ * Real.cos s) • euclideanCliffordCoordinateEquiv n V +
        (Real.exp x₀ * Real.sin s) • euclideanCliffordCoordinateEquiv n W := by
    rw [sphereRestrictCoord_apply, sphereCoordinates_apply, LinearEquiv.symm_apply_apply,
      ← map_smul, ← map_smul, ← map_add]
    congr 1
    rw [map_mul, map_pow, planeWaveHom_neg_I, planeWaveHom_apply, hre, him,
      Algebra.algebraMap_eq_smul_one, neg_smul, sub_neg_eq_add, mul_add, add_mul, mul_smul_comm,
      mul_one, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hV, hW, pow_succ]
    rfl
  rw [key]
  exact HasSum.even_add_odd (f := fun b => euclideanCliffordCoordinateEquiv n
    ((Real.exp x₀ / b.factorial * s ^ b) •
      sphereRestrict n (polynomialPositionPower (b + k) P) ω)) he ho

/-- **The exponential plane wave as a series**: `∫ ψ_ω((−i)ᵏ e^{−i z}) P(ω) dσ(ω) = e^{x₀} ∑_b K_b(x)/b!`,
integrated termwise. -/
theorem hasSum_expPlaneWaveIntegral (hn : 0 < n) (k : ℕ) (P : CliffordPolynomial n) (x₀ : ℝ)
    (x : EuclideanPoint n) :
    HasSum (fun b => euclideanCliffordCoordinateEquiv n
        ((Real.exp x₀ / b.factorial) • expPlaneWaveMoment k b P x))
      (euclideanCliffordCoordinateEquiv n (planeWaveIntegral n
        (fun z => (-I) ^ k * Complex.exp (-I * z)) (sphereRestrictCoord n P) (x₀, x))) := by
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_dotProduct_spherePoint x).continuousOn
  obtain ⟨C₁, hC₁⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sphereCoordinates_sphereRestrict P).continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sphereCoordinates_sphereRestrict (polynomialPositionPower 1 P)).continuousOn
  obtain ⟨u, hu⟩ := unitSphere_nonempty hn
  have hC : ∀ m ω, ‖euclideanCliffordCoordinateEquiv n
      (sphereRestrict n (polynomialPositionPower m P) ω)‖ ≤ C₁ + C₂ := fun m ω => by
    have h1 := hC₁ ω (mem_univ _)
    have h2 := hC₂ ω (mem_univ _)
    have h1' : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ ⟨u, hu⟩ (mem_univ _))
    have h2' : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ ⟨u, hu⟩ (mem_univ _))
    rw [sphereCoordinates_apply] at h1 h2
    rw [sphereRestrict_polynomialPositionPower, map_smul, norm_smul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul]
    split_ifs
    · linarith
    · rw [← pow_one (ιₙ (spherePoint ω)), ← sphereRestrict_polynomialPositionPower_eq_mul]
      linarith
  have hint : ∀ b, sphereIntegral (fun ω => (Real.exp x₀ / b.factorial *
      (x ⬝ᵥ spherePoint ω) ^ b) • sphereRestrict n (polynomialPositionPower (b + k) P) ω) =
      (Real.exp x₀ / b.factorial) • expPlaneWaveMoment k b P x := fun b => by
    rw [expPlaneWaveMoment, ← sphereIntegral_smul]
    simp_rw [smul_smul]
  have H := hasSum_sphereIntegral_of_bound
    (F := fun b ω => (Real.exp x₀ / b.factorial * (x ⬝ᵥ spherePoint ω) ^ b) •
      sphereRestrict n (polynomialPositionPower (b + k) P) ω)
    (G := fun ω => planeWaveHom ω ((-I) ^ k * Complex.exp (-I * planeWaveCoord ω (x₀, x))) *
      (euclideanCliffordCoordinateEquiv n).symm (sphereRestrictCoord n P ω))
    (c := fun b => Real.exp x₀ * (R ^ b / b.factorial) * (C₁ + C₂))
    (fun b => by
      rw [sphereCoordinates_smul]
      exact (continuous_const.mul ((continuous_dotProduct_spherePoint x).pow b)).smul
        (continuous_sphereCoordinates_sphereRestrict _))
    (((Real.summable_pow_div_factorial R).mul_left _).mul_right _)
    (fun b ω => by
      rw [sphereCoordinates_apply, map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
        abs_of_pos (Real.exp_pos x₀), Nat.abs_cast, abs_pow]
      have hs := hR ω (mem_univ _)
      rw [Real.norm_eq_abs] at hs
      calc Real.exp x₀ / b.factorial * |x ⬝ᵥ spherePoint ω| ^ b *
            ‖euclideanCliffordCoordinateEquiv n
              (sphereRestrict n (polynomialPositionPower (b + k) P) ω)‖
          ≤ Real.exp x₀ / b.factorial * R ^ b * (C₁ + C₂) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs b)
              (by positivity)) (hC _ ω) (norm_nonneg _)
              (mul_nonneg (by positivity) (pow_nonneg ((norm_nonneg _).trans (hR ω (mem_univ _))) b))
        _ = Real.exp x₀ * (R ^ b / b.factorial) * (C₁ + C₂) := by ring)
    (fun ω => hasSum_expPlaneWave_pointwise k P x₀ x ω)
  simp only [hint] at H
  exact H

/-! ### The axial exponential -/

theorem euclideanSqNorm_eq_dotProduct (x : EuclideanPoint n) : euclideanSqNorm x = x ⬝ᵥ x := by
  simp [euclideanSqNorm, euclideanNormSq, dotProduct, sq]

/-- **Exponential plane waves give the axial exponentials** [DSS92, III.4.2, pp. 339–340], in real
form: for `P ∈ M_k`, `n ≥ 1`,

`∫ ψ_ω((−i)ᵏ e^{−i(⟨x, ω⟩ + i x₀)}) P(ω) dσ(ω) = c_k e^{x₀} (α(|x|²) − 2x α'(|x|²)) P(x)`,

with `c_k = μ_k/k! = (−1)ᵏ λ_k(tᵏ)/k!`. Both sides are `e^{x₀}` times a power series in `x`; the
left one is `∑_b K_b(x)/b!` (`hasSum_expPlaneWaveIntegral`), with `K_b = 0` for `b < k` and
`K_{k+j} = μ_{k+j} xʲ P` (`expPlaneWaveMoment_eq`), and the coefficients `μ_{k+j}/(k+j)!` are
those of `α` and `−2α'` (`expPlaneWaveCoeff_div_factorial`). -/
theorem planeWaveIntegral_exp_eq_smul_axialExponential (hn : 0 < n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    (p : ℝ × EuclideanPoint n) :
    planeWaveIntegral n (fun z => (-I) ^ k * Complex.exp (-I * z)) (sphereRestrictCoord n P) p =
      (expPlaneWaveCoeff n k 0 / k.factorial) •
        axialExponential n k (cliffordPolynomialRealize n P) p := by
  obtain ⟨x₀, x⟩ := p
  apply (euclideanCliffordCoordinateEquiv n).injective
  obtain ⟨c, hc⟩ : ∃ c, c = expPlaneWaveCoeff n k 0 / k.factorial := ⟨_, rfl⟩
  have hν : (1 : ℝ) ≤ n + 2 * k := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hcoef := expPlaneWaveCoeff_div_factorial hn hP
  rw [← hc] at hcoef
  have hshift := (hasSum_nat_add_iff' k).2 (hasSum_expPlaneWaveIntegral hn k P x₀ x)
  rw [Finset.sum_eq_zero fun i hi => by
    rw [expPlaneWaveMoment_eq_zero hn hP (Finset.mem_range.1 hi), smul_zero, map_zero],
    sub_zero] at hshift
  refine hshift.unique ?_
  have hsq : ∀ i : ℕ, ((-1 : ℝ) ^ i) * (-1) ^ i = 1 := fun i => by
    rw [← mul_pow]; norm_num
  have hα : HasSum (fun i => axialExpCoeff ((n : ℝ) + 2 * k) i * euclideanSqNorm x ^ i)
      (entirePowerSeries (axialExpCoeff ((n : ℝ) + 2 * k)) (euclideanSqNorm x)) :=
    ((entireCoeffs_axialExpCoeff hν).summable _).hasSum
  have hα' : HasSum (fun i => derivCoeffs (axialExpCoeff ((n : ℝ) + 2 * k)) i *
      euclideanSqNorm x ^ i)
      (entirePowerSeries (derivCoeffs (axialExpCoeff ((n : ℝ) + 2 * k))) (euclideanSqNorm x)) :=
    ((entireCoeffs_axialExpCoeff hν).derivCoeffs.summable _).hasSum
  have he : HasSum (fun i => euclideanCliffordCoordinateEquiv n
      ((Real.exp x₀ / (2 * i + k).factorial) • expPlaneWaveMoment k (2 * i + k) P x))
      ((c * Real.exp x₀ * entirePowerSeries (axialExpCoeff ((n : ℝ) + 2 * k))
        (euclideanSqNorm x)) • euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x)) := by
    refine ((hα.mul_left (c * Real.exp x₀)).smul_const _).congr_fun fun i => ?_
    rw [add_comm (2 * i) k, expPlaneWaveMoment_eq hn hP, smul_smul,
      show Real.exp x₀ / (k + 2 * i).factorial * expPlaneWaveCoeff n k (2 * i) =
        Real.exp x₀ * (expPlaneWaveCoeff n k (2 * i) / (k + 2 * i).factorial) by ring,
      ← smul_smul, (hcoef i).1 x, cliffordPolynomialRealize_polynomialPositionPower,
      ι_pow_eq_parity, ite_eq_left (even_two_mul i), show 2 * i / 2 = i by omega,
      smul_mul_assoc, one_mul, smul_smul, smul_smul, map_smul, euclideanSqNorm_eq_dotProduct]
    congr 1
    rw [neg_pow]
    linear_combination (Real.exp x₀ * c * axialExpCoeff ((n : ℝ) + 2 * k) i * (x ⬝ᵥ x) ^ i) *
      hsq i
  have ho : HasSum (fun i => euclideanCliffordCoordinateEquiv n
      ((Real.exp x₀ / (2 * i + 1 + k).factorial) • expPlaneWaveMoment k (2 * i + 1 + k) P x))
      ((c * Real.exp x₀ * -2 * entirePowerSeries (derivCoeffs (axialExpCoeff ((n : ℝ) + 2 * k)))
        (euclideanSqNorm x)) • euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x * cliffordPolynomialRealize n P x)) := by
    refine ((hα'.mul_left (c * Real.exp x₀ * -2)).smul_const _).congr_fun fun i => ?_
    have hi : (n : ℝ) + 2 * k + 2 * i ≠ 0 := by positivity
    rw [add_comm (2 * i + 1) k, expPlaneWaveMoment_eq hn hP, smul_smul,
      show k + (2 * i + 1) = k + 2 * i + 1 by ring,
      show Real.exp x₀ / (k + 2 * i + 1).factorial * expPlaneWaveCoeff n k (2 * i + 1) =
        Real.exp x₀ * (expPlaneWaveCoeff n k (2 * i + 1) / (k + 2 * i + 1).factorial) by ring,
      ← smul_smul, (hcoef i).2 x, cliffordPolynomialRealize_polynomialPositionPower,
      ι_pow_eq_parity, ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i)),
      show (2 * i + 1) / 2 = i by omega, smul_mul_assoc, smul_smul, smul_smul, map_smul,
      euclideanSqNorm_eq_dotProduct, derivCoeffs, axialExpCoeff]
    congr 1
    rw [neg_pow]
    have hsq' : ((-1 : ℝ) ^ (i * 2)) = 1 := by rw [pow_mul']; norm_num
    field_simp
    linear_combination (c * axialExpCoeff ((n : ℝ) + 2 * k) i * (x ⬝ᵥ x) ^ i) * hsq'
  have key : euclideanCliffordCoordinateEquiv n
      (c • axialExponential n k (cliffordPolynomialRealize n P) (x₀, x)) =
      (c * Real.exp x₀ * entirePowerSeries (axialExpCoeff ((n : ℝ) + 2 * k))
        (euclideanSqNorm x)) • euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x) +
      (c * Real.exp x₀ * -2 * entirePowerSeries (derivCoeffs (axialExpCoeff ((n : ℝ) + 2 * k)))
        (euclideanSqNorm x)) • euclideanCliffordCoordinateEquiv n
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x * cliffordPolynomialRealize n P x) := by
    rw [axialExponential, smoothAxialMul_apply, smul_add, map_add, map_smul, map_smul, map_smul,
      map_smul, smul_smul, smul_smul]
    congr 1 <;> congr 1 <;> ring
  rw [← hc, key]
  exact HasSum.even_add_odd (f := fun j => euclideanCliffordCoordinateEquiv n
    ((Real.exp x₀ / (j + k).factorial) • expPlaneWaveMoment k (j + k) P x)) he ho

/-! ### The printed halves `E_±` -/

section PrintedHalves

open TensorProduct

/-- **The printed halves of the exponential plane wave fail** [DSS92, III.4.2, p. 339]: in
`ℂ ⊗ Cl_{0,n}`, with the exponents `i⟨x, t⟩ ∓ x₀|t|` as printed,
`E_± = ½(1 ∓ i t/|t|) e^{i⟨x, t⟩ ∓ x₀|t|}` do not sum to (4.6),
`Exp = e^{i⟨x, t⟩}(ch(x₀|t|) − i (t/|t|) sh(x₀|t|))`, at any `x₀ ≠ 0`, `t ≠ 0`: the difference is
`2 e^{i⟨x, t⟩} sh(x₀|t|) i t/|t|`, and `(1 ⊗ t)² = −|t|² ≠ 0`. -/
theorem printedExpPlaneWaveHalves_add_ne {t : EuclideanPoint n} (ht : t ≠ 0) {x₀ : ℝ}
    (hx₀ : x₀ ≠ 0) (x : EuclideanPoint n) :
    (1 / 2 : ℂ) • Complex.exp (I * ((∑ j, x j * t j : ℝ) : ℂ) - x₀ * euclideanNorm t) •
          (1 - (I / euclideanNorm t) •
            ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) t)) +
        (1 / 2 : ℂ) • Complex.exp (I * ((∑ j, x j * t j : ℝ) : ℂ) + x₀ * euclideanNorm t) •
          (1 + (I / euclideanNorm t) •
            ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) t)) ≠
      Complex.exp (I * ((∑ j, x j * t j : ℝ) : ℂ)) •
        ((Real.cosh (x₀ * euclideanNorm t) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) -
          (I / euclideanNorm t * Real.sinh (x₀ * euclideanNorm t)) •
            ((1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) t)) := by
  set w := (1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm n) t with hw
  set r := euclideanNorm t with hr
  have hr0 : r ≠ 0 := fun h => by
    have h2 := sq_euclideanNorm t
    rw [← hr, h, zero_pow two_ne_zero, eq_comm] at h2
    exact ht (euclideanSqNorm_eq_zero_iff.1 h2)
  have h1 : (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) ≠ 0 := by
    rw [← map_one (Algebra.TensorProduct.includeLeft (R := ℝ) (S := ℂ) (A := ℂ)
      (B := EuclideanCliffordAlgebra n))]
    exact fun h => one_ne_zero ((Algebra.TensorProduct.includeLeft_injective
      (algebraMap ℝ (EuclideanCliffordAlgebra n)).injective) (h.trans (map_zero _).symm))
  have hww : w * w = ((-euclideanSqNorm t : ℝ) : ℂ) • 1 := by
    rw [hw, Algebra.TensorProduct.tmul_mul_tmul, ι_mul_ι_self, tmul_smul,
      Algebra.TensorProduct.one_def, smul_tmul', smul_tmul', mul_one, Complex.real_smul, mul_one, smul_eq_mul, mul_one]
  have hsh : Real.sinh (x₀ * r) ≠ 0 := by
    intro h0
    rw [Real.sinh_eq] at h0
    have he := Real.exp_injective (show Real.exp (x₀ * r) = Real.exp (-(x₀ * r)) by linarith)
    exact mul_ne_zero hx₀ hr0 (by linarith)
  intro h
  have hE : ∀ s : ℂ, Complex.exp (I * ((∑ j, x j * t j : ℝ) : ℂ) + s) =
      Complex.exp (I * ((∑ j, x j * t j : ℝ) : ℂ)) * (Complex.cosh s + Complex.sinh s) :=
    fun s => by rw [Complex.exp_add, Complex.cosh_add_sinh]
  have hE' : ∀ s : ℂ, Complex.exp (I * ((∑ j, x j * t j : ℝ) : ℂ) - s) =
      Complex.exp (I * ((∑ j, x j * t j : ℝ) : ℂ)) * (Complex.cosh s - Complex.sinh s) :=
    fun s => by rw [sub_eq_add_neg, Complex.exp_add, ← Complex.cosh_sub_sinh]
  rw [hE, hE', Complex.ofReal_cosh, Complex.ofReal_sinh, Complex.ofReal_mul] at h
  have h0 : (2 * Complex.exp (I * ((∑ j, x j * t j : ℝ) : ℂ)) * (I / r) *
      Complex.sinh (x₀ * r)) • w = 0 := by
    linear_combination (norm := module) h
  have hc : 2 * Complex.exp (I * ((∑ j, x j * t j : ℝ) : ℂ)) * (I / r) *
      Complex.sinh (x₀ * r) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _))
      (div_ne_zero I_ne_zero (Complex.ofReal_ne_zero.2 hr0))) ?_
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.2 hsh
  have hw0 : w = 0 := (smul_eq_zero.1 h0).resolve_left hc
  rw [hw0, zero_mul, eq_comm, smul_eq_zero] at hww
  rcases hww with h2 | h2
  · rw [Complex.ofReal_eq_zero, neg_eq_zero, euclideanSqNorm_eq_zero_iff] at h2
    exact ht h2
  · exact h1 h2

end PrintedHalves

end CliffordAnalysis
