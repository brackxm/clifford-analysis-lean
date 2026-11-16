/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.QuaternionHermite
public import CliffordAnalysis.Spherical.CliffordHermiteReconstruction

/-!
# The `ℍ`-Hermite wavelets

[BDeSSqh, §5.2] calls `ψ_n(x) = e^{−|x|²/2} H_n(x) = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`, `H_n` the `ℍ`-Hermite
polynomials and `x = x e₁ + y e₂ + z e₁₂` a pure quaternion, the `ℍ`-Hermite wavelets, and lists
their properties; [BDeSSqh, §5.3] dilates and translates them,
`ψ_n^{a,b}(x) = a^{−3/2} ψ_n((x − b)/a)`, and defines the transform (7)
`F_n(a, b) = ∫ \overline{ψ_n^{a,b}}(x) F(x) dV(x)`.  Everything is transported from the
Clifford–Hermite wavelets of `ℝ³` ([BDeSS03, §8], `Spherical/CliffordHermiteWavelet.lean`) by the
algebra map `φ : Cl_{0,3} → ℍ` of `Spherical/QuaternionHermite.lean`: `φ` intertwines the Dirac
operators, the conjugations and the integrals.

## Main results

* `quaternionHermiteWavelet_eq_iterate_spaceQuaternionDirac` — `ψ_n = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`;
* `integrable_quaternionHermiteWavelet`, `memLp_two_quaternionHermiteWavelet` — `ψ_n ∈ L¹ ∩ L²`, through
  `quaternionHermiteWaveletSchwartz`, `ψ_n` as a Schwartz function;
* `quaternionHermiteWavelet_eq_re_of_even`, `quaternionHermiteWavelet_re_of_odd` — `ψ_n` is scalar for
  even `n` and `ℍ^{(p)}`-valued for odd `n`, from `star_quaternionHermiteWavelet` (`ψ̄_n(x) = ψ_n(−x)`)
  and `quaternionHermiteWavelet_neg` (`ψ_n(−x) = (−1)ⁿ ψ_n(x)`);
* `integral_exp_smul_quaternionHermite` — `∫ e^{−|x|²/2} H_n(x) dV(x) = 0` for `n > 0`, and
  `integral_pow_mul_quaternionHermiteWavelet` — the vanishing moments `∫ xʲ ψ_n(x) dV(x) = 0`,
  `j < n`, from the orthogonality of the Clifford–Hermite polynomials to the lower powers;
* `quaternionFourier_quaternionHermiteWavelet` — `ψ̂_n(u) = (2π)^{3/2} (−i)ⁿ uⁿ e^{−|u|²/2}` in the
  complex quaternions;
* `quaternionFourier_smul_dilate_translate`, `quaternionFourier_quaternionHermiteWaveletFamily` —
  `ψ̂_n^{a,b}(u) = a^{3/2} e^{−i⟨b, u⟩} ψ̂_n(a u)`;
* `quaternionHermiteCWT_eq` — **(7)**,
  `F_n(a, b) = a^{−3/2} ∫ e^{−|x − b|²/(2a²)} \overline{H_n}((x − b)/a) F(x) dV(x)`.

The Fourier form of the transform, the admissibility constant, the Parseval formula and the
reconstruction (8) are in `Spherical/QuaternionHermiteParseval.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real SchwartzMap
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "ι₃" => CliffordAlgebra.ι (euclideanQuadraticForm 3)
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The wavelets as images of the Clifford–Hermite wavelets -/

/-- `φ(ψ_n(x)) = ψ_n(x)`: the `ℍ`-Hermite wavelets are the images of the Clifford–Hermite wavelets
of `ℝ³`. -/
theorem quaternionCornerHom_cliffordHermiteWavelet (n : ℕ) (x : EuclideanPoint 3) :
    quaternionCornerHom (cliffordHermiteWavelet 3 n x) = quaternionHermiteWavelet n x := by
  rw [cliffordHermiteWavelet, map_smul, quaternionCornerHom_cliffordHermiteRadial]
  rfl

/-- **[BDeSSqh, §5.2]**: `ψ_n(x) = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`. -/
theorem quaternionHermiteWavelet_eq_iterate_spaceQuaternionDirac (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteWavelet n x =
      ((-1 : ℝ) ^ n) • spaceQuaternionDirac^[n]
        (fun y => Real.exp (-euclideanNormSq y / 2) • (1 : Quaternion ℝ)) x := by
  rw [← quaternionCornerHom_cliffordHermiteWavelet, cliffordHermiteWavelet_eq_iterate_smoothDirac,
    map_smul, quaternionCornerHom_iterate_smoothDirac (cliffordSmooth_gaussian_smul_one 2)]
  simp only [quaternionCornerHom_smul_one]

/-! ## Parity -/

/-- `H̄_n(x) = H_n(−x)`. -/
theorem star_quaternionHermite (n : ℕ) (x : EuclideanPoint 3) :
    star (quaternionHermite n x) = quaternionHermite n (-x) := by
  rw [← quaternionCornerHom_cliffordHermiteRadial, ← quaternionCornerHom_cliffordConj,
    cliffordConj_cliffordHermiteRadial, quaternionCornerHom_cliffordHermiteRadial]

/-- `H_n(−x) = (−1)ⁿ H_n(x)`. -/
theorem quaternionHermite_neg (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermite n (-x) = ((-1 : ℝ) ^ n) • quaternionHermite n x := by
  rw [← quaternionCornerHom_cliffordHermiteRadial, cliffordHermiteRadial_neg, map_smul,
    quaternionCornerHom_cliffordHermiteRadial]

/-- `ψ̄_n(x) = ψ_n(−x)`. -/
theorem star_quaternionHermiteWavelet (n : ℕ) (x : EuclideanPoint 3) :
    star (quaternionHermiteWavelet n x) = quaternionHermiteWavelet n (-x) := by
  rw [quaternionHermiteWavelet, Quaternion.star_smul, star_quaternionHermite, quaternionHermiteWavelet,
    euclideanNormSq_neg]

/-- `ψ_n(−x) = (−1)ⁿ ψ_n(x)`. -/
theorem quaternionHermiteWavelet_neg (n : ℕ) (x : EuclideanPoint 3) :
    quaternionHermiteWavelet n (-x) = ((-1 : ℝ) ^ n) • quaternionHermiteWavelet n x := by
  rw [quaternionHermiteWavelet, quaternionHermite_neg, euclideanNormSq_neg, quaternionHermiteWavelet,
    smul_comm]

/-- **[BDeSSqh, §5.2]**: the `ℍ`-Hermite wavelets of even order are scalar. -/
theorem quaternionHermiteWavelet_eq_re_of_even {n : ℕ} (hn : Even n) (x : EuclideanPoint 3) :
    quaternionHermiteWavelet n x = ((quaternionHermiteWavelet n x).re : Quaternion ℝ) := by
  rw [← Quaternion.star_eq_self, star_quaternionHermiteWavelet, quaternionHermiteWavelet_neg, hn.neg_one_pow,
    one_smul]

/-- **[BDeSSqh, §5.2]**: the `ℍ`-Hermite wavelets of odd order are `ℍ^{(p)}`-valued (pure
quaternions). -/
theorem quaternionHermiteWavelet_re_of_odd {n : ℕ} (hn : Odd n) (x : EuclideanPoint 3) :
    (quaternionHermiteWavelet n x).re = 0 := by
  rw [← Quaternion.star_eq_neg, star_quaternionHermiteWavelet, quaternionHermiteWavelet_neg, hn.neg_one_pow,
    neg_one_smul]

/-! ## Complex coordinates of quaternions -/

/-! ## Integrability -/

/-- The map `φ` from the complex coordinates of `ℂ_3` to `ℍ`, on real Clifford numbers. -/
def cliffordQuaternionReCLM : CliffordCoordVec 3 →L[ℝ] Quaternion ℝ :=
  quaternionReCLM ∘L (cliffordQuaternionCoordVecCLM.restrictScalars ℝ)

theorem cliffordQuaternionReCLM_cliffordC (a : EuclideanCliffordAlgebra 3) :
    cliffordQuaternionReCLM (cliffordC 3 a) = quaternionCornerHom a := by
  simp only [cliffordQuaternionReCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', cliffordQuaternionCoordVecCLM_cliffordC,
    quaternionReCLM_quaternionCoordC]

/-- **The `ℍ`-Hermite wavelets as Schwartz functions** on `EuclideanSpace ℝ (Fin 3)`. -/
def quaternionHermiteWaveletSchwartz (n : ℕ) : 𝓢(E3, Quaternion ℝ) :=
  postcompCLM (𝕜 := ℝ) cliffordQuaternionReCLM
    (genCliffordHermiteWaveletSchwartz 3 (CliffordPolynomial.ofClifford 1) 0 n)

theorem quaternionHermiteWaveletSchwartz_apply (n : ℕ) (x : E3) :
    quaternionHermiteWaveletSchwartz n x = quaternionHermiteWavelet n (WithLp.ofLp x) := by
  rw [quaternionHermiteWaveletSchwartz, postcompCLM_apply,
    genCliffordHermiteWaveletSchwartz_apply (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1), genCliffordHermiteWavelet_one, cliffordQuaternionReCLM_cliffordC,
    quaternionCornerHom_cliffordHermiteWavelet]

theorem quaternionHermiteWavelet_eq_schwartz (n : ℕ) :
    quaternionHermiteWavelet n = quaternionHermiteWaveletSchwartz n ∘ (euclideanSpaceEquiv 3).symm := by
  funext x
  rw [Function.comp_apply, quaternionHermiteWaveletSchwartz_apply]
  rfl

/-- **[BDeSSqh, §5.2]**: `ψ_n ∈ L¹`. -/
theorem integrable_quaternionHermiteWavelet (n : ℕ) : Integrable (quaternionHermiteWavelet n) := by
  rw [quaternionHermiteWavelet_eq_schwartz]
  exact measurePreserving_euclideanSpaceEquiv_symm.integrable_comp_of_integrable
    (quaternionHermiteWaveletSchwartz n).integrable

/-- **[BDeSSqh, §5.2]**: `ψ_n ∈ L²`. -/
theorem memLp_two_quaternionHermiteWavelet (n : ℕ) : MemLp (quaternionHermiteWavelet n) 2 := by
  rw [quaternionHermiteWavelet_eq_schwartz]
  exact ((quaternionHermiteWaveletSchwartz n).memLp 2).comp_measurePreserving
    measurePreserving_euclideanSpaceEquiv_symm

/-! ## Vanishing moments -/

/-- **[BDeSSqh, §5.2]**, the vanishing moments: `∫ xʲ ψ_n(x) dV(x) = 0` for `j = 0, …, n − 1`, `xʲ` the
quaternion power of the pure quaternion `x`. -/
theorem integral_pow_mul_quaternionHermiteWavelet {n j : ℕ} (hj : j < n) :
    ∫ x, pureQuaternion x ^ j * quaternionHermiteWavelet n x = 0 := by
  set P : CliffordPolynomial 3 := polynomialPositionPower j (CliffordPolynomial.ofClifford 1)
  set Q : CliffordPolynomial 3 := cliffordHermite n (CliffordPolynomial.ofClifford 1)
  have hP : P ∈ homogeneousCliffordSubmodule 3 (0 + j) :=
    polynomialPositionPower_mem_homogeneous j (CliffordPolynomial.ofClifford_mem_degree_zero 1)
  have hzero : hermiteInner P Q = 0 := by
    rw [← cliffordConj_hermiteInner, hermiteInner_cliffordHermite, polynomialDiracLinearMap_pow_apply,
      polynomialDiracIterate_eq_zero_of_mem_homogeneous_of_lt hP (by omega), hermiteInner_zero_right,
      smul_zero, map_zero]
  have hint := integrable_gaussianTerm 1 P 1 Q
  have hφ := quaternionCornerHom_cliffordIntegral hint
  simp only [map_one, one_smul, mul_one] at hφ
  have hP' : ∀ x, cliffordPolynomialRealize 3 P x = ι₃ x ^ j := fun x => by
    simp [P, cliffordPolynomialRealize_polynomialPositionPower, CliffordPolynomial.ofClifford,
      cliffordPolynomialRealize_tmul]
  have hpt : ∀ x : EuclideanPoint 3, quaternionCornerHom (gaussian x •
      (cliffordConj (cliffordPolynomialRealize 3 P x) * cliffordPolynomialRealize 3 Q x)) =
        ((-1 : ℝ) ^ j) • (pureQuaternion x ^ j * quaternionHermiteWavelet n x) := fun x => by
    rw [hP', ← cliffordHermiteRadial_zero, map_smul, map_mul, cliffordConj_pow, cliffordConj_ι, map_pow,
      map_neg, quaternionCornerHom_ι_eq_pureQuaternion, quaternionCornerHom_cliffordHermiteRadial, neg_pow,
      quaternionHermiteWavelet, gaussian, mul_smul_comm, smul_comm, mul_assoc,
      show (-1 : Quaternion ℝ) ^ j = (((-1 : ℝ) ^ j : ℝ) : Quaternion ℝ) by push_cast; rfl,
      Quaternion.coe_mul_eq_smul]
  simp only [hpt] at hφ
  rw [integral_smul] at hφ
  have h0 : quaternionCornerHom (cliffordIntegral fun x => gaussian x •
      (cliffordConj (cliffordPolynomialRealize 3 P x) * cliffordPolynomialRealize 3 Q x)) = 0 := by
    change quaternionCornerHom (hermiteInner P Q) = 0
    rw [hzero, map_zero]
  rw [h0, eq_comm, smul_eq_zero] at hφ
  exact hφ.resolve_left (pow_ne_zero _ (by norm_num))

/-- **[BDeSSqh, §5.2]**: `∫ e^{−|x|²/2} H_n(x) dV(x) = 0` for `n > 0` (zero momentum). -/
theorem integral_exp_smul_quaternionHermite {n : ℕ} (hn : 0 < n) :
    ∫ x, Real.exp (-euclideanNormSq x / 2) • quaternionHermite n x = 0 := by
  have h := integral_pow_mul_quaternionHermiteWavelet (j := 0) hn
  simp only [pow_zero, one_mul] at h
  exact h

/-! ## The Fourier transform -/

/-- **[BDeSSqh, §5.2]**, the Fourier transform of the `ℍ`-Hermite wavelets:
`ψ̂_n(u) = (2π)^{3/2} (−i)ⁿ uⁿ e^{−|u|²/2}`, `uⁿ` the quaternion power of the pure quaternion `u`. -/
theorem quaternionFourier_quaternionHermiteWavelet (n : ℕ) (u : E3) :
    quaternionFourier (quaternionHermiteWavelet n) u =
      (((2 * π) ^ ((3 : ℝ) / 2) : ℝ) * (-Complex.I) ^ n *
          (Real.exp (-euclideanNormSq (WithLp.ofLp u) / 2) : ℂ)) •
        quaternionToComplex (pureQuaternion (WithLp.ofLp u) ^ n) := by
  set Ψ := genCliffordHermiteWaveletSchwartz 3 (CliffordPolynomial.ofClifford 1) 0 n
  have hΨ : ∀ x : E3, Ψ x = cliffordC 3 (cliffordHermiteWavelet 3 n (WithLp.ofLp x)) := fun x => by
    rw [genCliffordHermiteWaveletSchwartz_apply (CliffordPolynomial.ofClifford_mem_degree_zero 1)
      (polynomialDirac_ofClifford 1), genCliffordHermiteWavelet_one]
  have hpt : ∀ x : E3, Complex.exp (-(Complex.I * (⟪x, u⟫ : ℝ))) •
      quaternionCoordC (quaternionHermiteWavelet n (WithLp.ofLp x)) =
        cliffordQuaternionCoordVecCLM (Complex.exp (-(Complex.I * (⟪x, u⟫ : ℝ))) • Ψ x) := fun x => by
    rw [map_smul, hΨ, cliffordQuaternionCoordVecCLM_cliffordC, quaternionCornerHom_cliffordHermiteWavelet]
  rw [quaternionFourier]
  simp_rw [hpt]
  rw [cliffordQuaternionCoordVecCLM.integral_comp_comm (integrable_cexp_smul Ψ u)]
  simp_rw [hΨ]
  rw [integral_cexp_smul_cliffordHermiteWavelet (by norm_num), map_smul, cliffordQuaternionCoordVecCLM_cliffordC,
    map_pow, quaternionCornerHom_ι_eq_pureQuaternion, map_smul, quaternionOfCoordC_quaternionCoordC]
  norm_num

/-- **The Fourier transform of a dilate translate**: for `a > 0`,
`(c F((· − b)/a))^(u) = c a³ e^{−i⟨b, u⟩} F̂(a u)`, with no hypothesis on `F`. -/
theorem quaternionFourier_smul_dilate_translate (F : EuclideanPoint 3 → Quaternion ℝ) (c : ℝ) {a : ℝ}
    (ha : 0 < a) (b : EuclideanPoint 3) (u : E3) :
    quaternionFourier (fun x => c • F (a⁻¹ • (x - b))) u =
      ((c * a ^ 3 : ℝ) * Complex.exp (-(Complex.I * (⟪WithLp.toLp 2 b, u⟫ : ℝ)))) •
        quaternionFourier F (a • u) := by
  set b' : E3 := WithLp.toLp 2 b
  set h : E3 → EuclideanSpace ℂ (Fin 4) := fun x => Complex.exp (-(Complex.I * (⟪x, u⟫ : ℝ))) •
    quaternionCoordC (c • F (a⁻¹ • (WithLp.ofLp x - b)))
  have h1 := Measure.integral_comp_smul volume (fun z => h (z + b')) a
  rw [integral_add_right_eq_self h b', finrank_euclideanSpace_fin] at h1
  have hsub : ∫ x, h x = (a ^ 3 : ℝ) • ∫ y, h (a • y + b') := by
    rw [h1, smul_smul, abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity), one_smul]
  have hpt : ∀ y : E3, h (a • y + b') =
      ((c : ℂ) * Complex.exp (-(Complex.I * (⟪b', u⟫ : ℝ)))) •
        (Complex.exp (-(Complex.I * (⟪y, a • u⟫ : ℝ))) • quaternionCoordC (F (WithLp.ofLp y))) := fun y => by
    simp only [h, b', WithLp.ofLp_add, WithLp.ofLp_smul, add_sub_cancel_right,
      inv_smul_smul₀ ha.ne', map_smul, inner_add_left, real_inner_smul_left, real_inner_smul_right,
      smul_smul, ← Complex.coe_smul]
    congr 1
    simp only [Complex.ofReal_add, mul_add, neg_add, Complex.exp_add]
    ring
  rw [quaternionFourier, quaternionFourier, hsub]
  simp_rw [hpt]
  rw [integral_smul, ← Complex.coe_smul, smul_smul, map_smul]
  congr 1
  push_cast
  ring

theorem quaternionHermiteWaveletFamily_eq_fun (n : ℕ) (a : ℝ) (b : EuclideanPoint 3) :
    quaternionHermiteWaveletFamily n a b =
      fun x => (a ^ (-(3 : ℝ) / 2)) • quaternionHermiteWavelet n (a⁻¹ • (x - b)) := rfl

/-- **[BDeSSqh, §5.3]**, the Fourier transform of the wavelet family:
`ψ̂_n^{a,b}(u) = a^{3/2} e^{−i⟨b, u⟩} ψ̂_n(a u)`. -/
theorem quaternionFourier_quaternionHermiteWaveletFamily (n : ℕ) {a : ℝ} (ha : 0 < a) (b : EuclideanPoint 3)
    (u : E3) :
    quaternionFourier (quaternionHermiteWaveletFamily n a b) u =
      ((a ^ ((3 : ℝ) / 2) : ℝ) * Complex.exp (-(Complex.I * (⟪WithLp.toLp 2 b, u⟫ : ℝ)))) •
        quaternionFourier (quaternionHermiteWavelet n) (a • u) := by
  rw [quaternionHermiteWaveletFamily_eq_fun, quaternionFourier_smul_dilate_translate _ _ ha]
  have h32 : a ^ (-(3 : ℝ) / 2) * a ^ 3 = a ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add ha]; norm_num
  rw [h32]

/-! ## The continuous wavelet transform -/

/-- **[BDeSSqh, (7)]**, the second form:
`F_n(a, b) = a^{−3/2} ∫ e^{−|x − b|²/(2a²)} H̄_n((x − b)/a) F(x) dV(x)`. -/
theorem quaternionHermiteCWT_eq (F : EuclideanPoint 3 → Quaternion ℝ) (n : ℕ) (a : ℝ) (b : EuclideanPoint 3) :
    quaternionHermiteCWT F n a b =
      (a ^ (-(3 : ℝ) / 2)) • ∫ x, Real.exp (-euclideanNormSq (x - b) / (2 * a ^ 2)) •
        (star (quaternionHermite n (a⁻¹ • (x - b))) * F x) := by
  rw [quaternionHermiteCWT, ← integral_smul]
  congr 1
  funext x
  rw [quaternionHermiteWaveletFamily, quaternionHermiteWavelet, Quaternion.star_smul, Quaternion.star_smul,
    smul_mul_assoc, smul_mul_assoc, euclideanNormSq_smul]
  congr 2
  rw [show -(a⁻¹ ^ 2 * euclideanNormSq (x - b)) / 2 = -euclideanNormSq (x - b) / (2 * a ^ 2) by ring]

end CliffordAnalysis
