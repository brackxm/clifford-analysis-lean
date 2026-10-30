/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.CauchyKernelPlaneWaveNegative

/-!
# Plane-wave integrals under `ω ↦ −ω`, and the Cauchy kernel on the plane

Two items of [DSS92, III.4] not covered by the general-dimension modules.

**The reflection `ω ↦ −ω`** [DSS92, III.4.2, p. 339]. To evaluate `∫ Exp(x₀, x, ω) Pₖ(ω) dΣ(ω)`
the source splits `Exp = 𝓔₊ + 𝓔₋` and reduces `𝓔₋` to `𝓔₊`,
`∫ 𝓔₋(x₀, x, ω) Pₖ(ω) dΣ(ω) = (−1)ᵏ ∫ 𝓔₊(−x₀, −x, ω) Pₖ(ω) dΣ(ω)`, by substituting `−ω` for `ω`.
In the real form of the library (`ψ_ω(f(⟨x, ω⟩ + i x₀))`, `ψ_ω(i) = −ω`, no central `i`) the
substitution reads: `ψ_{−ω}(c) = ψ_ω(c̄)` and `⟨x, −ω⟩ + i x₀ = −(⟨x, ω⟩ − i x₀)`, so for a weight
with `h(−ω) = c h(ω)`,

`∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω) = c ∫ ψ_ω(f*(⟨−x, ω⟩ − i x₀)) h(ω) dσ(ω)`,
`f*(w) = conj f(conj w)` (`planeWaveIntegral_eq_smul_planeWaveIntegral_conj_neg`),

with `c = (−1)ᵏ` for `h = Pₖ` and `c = (−1)^{k+1}` for `h = ω Pₖ`
(`planeWaveIntegral_sphereRestrict_reflect`, `planeWaveIntegral_sphereMulWeight_reflect`). For
the exponential, `f(z) = e^{iz}` has `f*(w) = e^{−iw}`: the two exponential plane waves
`ψ_ω(e^{±i(⟨x, ω⟩ + i x₀)})` are exchanged (`planeWaveIntegral_exp_reflect`).

**Theorem 4.3.9 (ii) for `m = 1`** [DSS92, III.4.3, Theorem 4.3.9 (ii), p. 347]. The library's
`GeneralizedPower/CauchyKernelPlaneWaveNegative.lean` covers `m ≥ 2`, through Theorem 4.3.8. For `m
= 1` the sphere `S⁰ = {±e₁}` has two points, `⟨x, ω⟩ ω = x`, and the integrand `ψ_ω((⟨x, ω⟩ + i
x₀)^{−1}) ω = (x − x₀)/(x₀² + |x|²) = −E(x)` does not depend on `ω`:

`∫_{S⁰} ψ_ω((⟨x, ω⟩ + i x₀)^{−1}) ω dσ(ω) = −σ(S⁰) E(x) = −2 E(x)`
  (`planeWaveIntegral_zpow_neg_one_sphereMulWeight_eq_ckCauchyKernel`),

and `E(x)/A₂ = (−1)¹ 0!/(2(2π)) ∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−1}) ω dσ(ω)`, the source's formula at
`m = 1` (`inv_smul_ckCauchyKernel_eq_planeWaveIntegral_sphereMulWeight_one`). Both hold at every
point, the origin included (both sides vanish there by the conventions `0⁻¹ = 0`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Set MeasureTheory

namespace CliffordAnalysis

/-! ## The reflection `ω ↦ −ω` -/

section Reflection

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The antipodal map `ω ↦ −ω` of the sphere. -/
def sphereAntipode (n : ℕ) : unitSphere n ≃ₜ unitSphere n :=
  linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ)

@[simp]
theorem coe_sphereAntipode (ω : unitSphere n) :
    (sphereAntipode n ω : EuclideanSpace ℝ (Fin n)) = -(ω : EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- **`σ` is invariant under `ω ↦ −ω`**. -/
theorem sphereIntegral_comp_sphereAntipode (F : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereIntegral (fun ω => F (sphereAntipode n ω)) = sphereIntegral F := by
  rw [sphereIntegral, sphereIntegral]
  exact congrArg _ (integral_comp_linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ)
    (sphereCoordinates F))

/-- `ψ_{−ω}(c) = ψ_ω(c̄)`. -/
theorem planeWaveHom_sphereAntipode (ω : unitSphere n) (c : ℂ) :
    planeWaveHom (sphereAntipode n ω) c = planeWaveHom ω ((starRingEnd ℂ) c) := by
  rw [planeWaveHom_apply, planeWaveHom_apply, coe_sphereAntipode, map_neg, map_neg,
    conj_re, conj_im, smul_neg, neg_smul, sub_neg_eq_add]

/-- `⟨x, −ω⟩ + i x₀ = conj(⟨−x, ω⟩ − i x₀)`, i.e. the plane-wave variable at `(−x₀, −x)`. -/
theorem planeWaveCoord_sphereAntipode (ω : unitSphere n) (p : ℝ × EuclideanPoint n) :
    planeWaveCoord (sphereAntipode n ω) p = (starRingEnd ℂ) (planeWaveCoord ω (-p)) := by
  rw [planeWaveCoord_apply, planeWaveCoord_apply, coe_sphereAntipode, map_neg]
  apply Complex.ext <;> simp [Finset.sum_neg_distrib]

/-- **The reflection of plane-wave integrals** [DSS92, III.4.2, p. 339], real form: for a
continuous weight with `h(−ω) = c h(ω)`,
`∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω) = c ∫ ψ_ω(f*(⟨−x, ω⟩ − i x₀)) h(ω) dσ(ω)`,
`f*(w) = conj f(conj w)`. -/
theorem planeWaveIntegral_eq_smul_planeWaveIntegral_conj_neg (f : ℂ → ℂ)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) {c : ℝ}
    (hh : ∀ ω, h (sphereAntipode n ω) = c • h ω) (p : ℝ × EuclideanPoint n) :
    planeWaveIntegral n f h p =
      c • planeWaveIntegral n (fun w => (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) h (-p) := by
  rw [planeWaveIntegral, ← sphereIntegral_comp_sphereAntipode, planeWaveIntegral,
    ← sphereIntegral_smul]
  congr 1
  funext ω
  rw [planeWaveHom_sphereAntipode, planeWaveCoord_sphereAntipode, hh, map_smul, mul_smul_comm]

/-- **The reflection against `Pₖ`** [DSS92, III.4.2, p. 339]: for `M` homogeneous of degree `k`,
`∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) Pₖ(ω) dσ(ω) = (−1)ᵏ ∫ ψ_ω(f*(⟨−x, ω⟩ − i x₀)) Pₖ(ω) dσ(ω)`, the source's
`∫ 𝓔₋(x₀, x, ω) Pₖ(ω) dΣ(ω) = (−1)ᵏ ∫ 𝓔₊(−x₀, −x, ω) Pₖ(ω) dΣ(ω)`. -/
theorem planeWaveIntegral_sphereRestrict_reflect (f : ℂ → ℂ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (p : ℝ × EuclideanPoint n) :
    planeWaveIntegral n f (sphereRestrictCoord n M) p =
      ((-1 : ℝ) ^ k) • planeWaveIntegral n (fun w => (starRingEnd ℂ) (f ((starRingEnd ℂ) w)))
        (sphereRestrictCoord n M) (-p) := by
  refine planeWaveIntegral_eq_smul_planeWaveIntegral_conj_neg f _ (fun ω => ?_) p
  simp only [sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_apply,
    coe_sphereAntipode, map_neg]
  rw [show -(euclideanSpaceEquiv n ω) = (-1 : ℝ) • euclideanSpaceEquiv n ω by simp,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hM, map_smul]

/-- **The reflection against `ω Pₖ`**: for `M` homogeneous of degree `k`,
`∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) ω Pₖ(ω) dσ(ω) = (−1)^{k+1} ∫ ψ_ω(f*(⟨−x, ω⟩ − i x₀)) ω Pₖ(ω) dσ(ω)`. -/
theorem planeWaveIntegral_sphereMulWeight_reflect (f : ℂ → ℂ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (p : ℝ × EuclideanPoint n) :
    planeWaveIntegral n f (sphereMulWeight (sphereRestrictCoord n M)) p =
      ((-1 : ℝ) ^ (k + 1)) • planeWaveIntegral n
        (fun w => (starRingEnd ℂ) (f ((starRingEnd ℂ) w)))
        (sphereMulWeight (sphereRestrictCoord n M)) (-p) := by
  refine planeWaveIntegral_eq_smul_planeWaveIntegral_conj_neg f _ (fun ω => ?_) p
  simp only [sphereMulWeight, ContinuousMap.coe_mk, cliffordMulCoord_apply_coords, spherePoint,
    sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_apply,
    LinearEquiv.symm_apply_apply, coe_sphereAntipode, map_neg]
  rw [show -(euclideanSpaceEquiv n ω) = (-1 : ℝ) • euclideanSpaceEquiv n ω by simp,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hM, mul_smul_comm, neg_mul, ← map_smul]
  congr 1
  rw [pow_succ, smul_neg, mul_neg_one, neg_smul]

/-- **The two exponential plane waves are exchanged** [DSS92, III.4.2, p. 339], real form:
`∫ ψ_ω(e^{i(⟨x, ω⟩ + i x₀)}) Pₖ(ω) dσ(ω) = (−1)ᵏ ∫ ψ_ω(e^{−i(⟨−x, ω⟩ − i x₀)}) Pₖ(ω) dσ(ω)`. -/
theorem planeWaveIntegral_exp_reflect {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (p : ℝ × EuclideanPoint n) :
    planeWaveIntegral n (fun z => Complex.exp (I * z)) (sphereRestrictCoord n M) p =
      ((-1 : ℝ) ^ k) • planeWaveIntegral n (fun z => Complex.exp (-I * z))
        (sphereRestrictCoord n M) (-p) := by
  rw [planeWaveIntegral_sphereRestrict_reflect _ hM]
  congr 2
  funext w
  rw [← Complex.exp_conj, map_mul, conj_I, Complex.conj_conj]

end Reflection

/-! ## Theorem 4.3.9 (ii) at `m = 1` -/

section Line

local notation "𝔈₁" => euclideanCliffordCoordinateEquiv 1

/-- On `S⁰` the integrand `ψ_ω((⟨x, ω⟩ + i x₀)^{−1}) ω` is `−E(x)`, independent of `ω`. -/
theorem planeWaveHom_zpow_neg_one_mul_eq_neg_ckCauchyKernel (ω : unitSphere 1)
    (p : ℝ × EuclideanPoint 1) :
    planeWaveHom ω (planeWaveCoord ω p ^ (-1 : ℤ)) *
        (𝔈₁).symm (sphereMulWeight (sphereRestrictCoord 1 1) ω) = -ckCauchyKernel 1 p := by
  set u := euclideanSpaceEquiv 1 (ω : EuclideanSpace ℝ (Fin 1))
  set e := CliffordAlgebra.ι (euclideanQuadraticForm 1) u
  have hu : u 0 ^ 2 = 1 := by
    have := sum_sq_euclideanSpaceEquiv ω
    rwa [Fin.sum_univ_one] at this
  have he : e * e = -1 := ι_mul_ι_self_of_unit (by rw [Fin.sum_univ_one]; exact hu)
  have hw : (𝔈₁).symm (sphereMulWeight (sphereRestrictCoord 1 1) ω) = e := by
    simp [sphereMulWeight, cliffordMulCoord_apply_coords, spherePoint, e, u, sphereRestrict_apply,
      Algebra.TensorProduct.one_def, cliffordPolynomialRealize_tmul]
  have hx : (p.2 0 * u 0) • e = CliffordAlgebra.ι (euclideanQuadraticForm 1) p.2 := by
    rw [← map_smul]
    congr 1
    funext i
    fin_cases i
    simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, smul_eq_mul]
    rw [mul_assoc, ← sq, hu, mul_one]
  have hz : planeWaveCoord ω p = ((p.2 0 * u 0 : ℝ) : ℂ) + p.1 * I := by
    rw [planeWaveCoord_apply]
    simp [u]
  have hN : normSq (planeWaveCoord ω p) = ckSqNorm p := by
    rw [hz, normSq_add_mul_I, ckSqNorm, euclideanSqNorm]
    simp [euclideanNormSq, mul_pow, hu]
    ring
  rw [hw, zpow_neg_one, planeWaveHom_apply, inv_re, inv_im, hN, ckCauchyKernel_eq_smul_conj,
    ckParavectorConj, hz]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [show -(((1 : ℕ) : ℝ) + 1) / 2 = -1 by norm_num, Real.rpow_neg_one,
    show CliffordAlgebra.ι (euclideanQuadraticForm 1) (euclideanSpaceEquiv 1 ω) = e from rfl, ← hx,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, sub_mul, smul_mul_assoc,
    smul_mul_assoc, one_mul, he]
  simp only [div_eq_mul_inv]
  module

/-- **The plane wave decomposition of the Cauchy kernel, `m = 1`** [DSS92, III.4.3,
Theorem 4.3.9 (ii), p. 347]: on the plane `ℝ²`,
`∫_{S⁰} ψ_ω((⟨x, ω⟩ + i x₀)^{−1}) ω dσ(ω) = −σ(S⁰) E(x)`, `E(x) = x̄/|x|²` — the case `j = 0` of
`planeWaveIntegral_zpow_neg_dim_sphereMulWeight_eq_ckCauchyKernel`. -/
theorem planeWaveIntegral_zpow_neg_one_sphereMulWeight_eq_ckCauchyKernel
    (p : ℝ × EuclideanPoint 1) :
    planeWaveIntegral 1 (fun z => z ^ (-((1 : ℕ) : ℤ)))
        (sphereMulWeight (sphereRestrictCoord 1 1)) p =
      ((-1) ^ (0 + 1) * (sphereMeasure 1).real univ) • ckCauchyKernel 1 p := by
  rw [planeWaveIntegral]
  simp only [Nat.cast_one]
  simp_rw [planeWaveHom_zpow_neg_one_mul_eq_neg_ckCauchyKernel _ p]
  rw [sphereIntegral_const]
  simp only [zero_add, pow_one, neg_one_mul, neg_smul, smul_neg]

/-- **Theorem 4.3.9 (ii) as printed, `m = 1`** [DSS92, III.4.3, Theorem 4.3.9 (ii), p. 347]:
`E(x)/A₂ = (−1)¹ 0!/(2(2π)) ∫_{S⁰} ψ_ω((⟨x, ω⟩ + i x₀)^{−1}) ω dσ(ω)`, `A₂ = σ(S¹) = 2π`. -/
theorem inv_smul_ckCauchyKernel_eq_planeWaveIntegral_sphereMulWeight_one
    (p : ℝ × EuclideanPoint 1) :
    ((sphereMeasure (1 + 1)).real univ)⁻¹ • ckCauchyKernel 1 p =
      ((-1) ^ ((1 + 1) / 2) * (((1 - 1).factorial : ℝ) / (2 * (2 * Real.pi) ^ 1))) •
        planeWaveIntegral 1 (fun z => z ^ (-((1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord 1 1)) p := by
  have hA := sphereMeasure_real_univ_mul_factorial_div (n := 1) le_rfl
  rw [planeWaveIntegral_zpow_neg_one_sphereMulWeight_eq_ckCauchyKernel, smul_smul, ← hA,
    sphereMeasure_real_univ_one]
  congr 1
  have : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  norm_num

end Line

end CliffordAnalysis
