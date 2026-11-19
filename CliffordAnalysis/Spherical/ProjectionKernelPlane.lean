/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CauchyKernel

/-!
# The Gegenbauer form of the projections `P(k)`, `Q(k)` in every dimension `n ≥ 2`

`Spherical/CauchyKernel.lean` writes the reproducing kernel of the spherical monogenics of degree
`k + 1` through the Gegenbauer polynomials `C^{n/2}`,
`K_{k+1}(ω, η) = (C_{k+1}^{n/2}(t) + C_k^{n/2}(t) ω η)/σ(S^{n−1})`, `t = ⟨ω, η⟩`, for `n ≥ 3`
([DSS92, II.1.7, Theorem 1.7.2, p. 195]). This file adds the plane, `n = 2`, where `n/2 = 1` and
`C_k^1 = U_k` are the Chebyshev polynomials of the second kind: there the zonal kernel is
`Z_{k+1} = T_{k+1}(t)/π` (`zonalKernel_two_eq_chebyshev`),
`Γ T_{k+1}(⟨x, η⟩) = −T'_{k+1}(x η + ⟨x, η⟩)` with `T'_{k+1} = (k + 1) U_k`, and
`T_{k+1} + t U_k = U_{k+1}`; and the projection `P(0)` onto the constants, the mean `σ⁻¹ ∫ f`, for
every `n ≥ 1` (for `n = 2` the kernel formula `K_0 = ((n − 2) − Γ)Z_0/(n − 2)` is `0/0`).

## Main results

* `sphericalMonogenicKernel_two_succ_eq` — `K_{k+1}(ω, η) = (U_{k+1}(t) + U_k(t) ω η)/(2π)`,
  `n = 2`.
* `sphericalMonogenicKernel_succ_eq_gegenbauer_half'` — the Gegenbauer form for every `n ≥ 2`.
* `sphericalMonogenicProjection_succ_ae_eq_gegenbauer_half`,
  `sphericalMonogenicPositionProjection_succ_ae_eq_gegenbauer_half` — `P(k + 1)` and `Q(k + 1)` as
  integrals with the kernel through `C^{n/2}`, `n ≥ 2`.
* `sphericalMonogenicProjection_zero_ae_eq`, `sphericalMonogenicPositionProjection_zero_ae_eq` —
  `P(0) f = σ⁻¹ ∫ f` and `Q(0) f (ω) = −ω σ⁻¹ ∫ η f(η) dσ(η)`, `n ≥ 1`.
* `zonalKernel_two_eq_finrank_chebyshev`, `sphericalHarmonicProjection_two_eval_eq_integral` —
  `Z_k = (dim H_k/σ) T_k(t)`, all `k`, and the integral formula of `S(k)` in the plane with the
  Legendre polynomials `P_{k,2} = T_k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **The kernel of `M_{k+1}` in the plane**: `K_{k+1}(ω, η) = (U_{k+1}(t) + U_k(t) ω η)/(2π)`,
`t = ⟨ω, η⟩`, `U` the Chebyshev polynomials of the second kind. -/
theorem sphericalMonogenicKernel_two_succ_eq (k : ℕ) (ω η : unitSphere 2) :
    sphericalMonogenicKernel 2 (k + 1) ω η =
      ((sphereMeasure 2).real Set.univ)⁻¹ •
        ((Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) • (1 : EuclideanCliffordAlgebra 2) +
          (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm 2) (euclideanSpaceEquiv 2 ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm 2) (euclideanSpaceEquiv 2 η))) := by
  set T := Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)
  set v := euclideanSpaceEquiv 2 η
  set P' := Real.pi⁻¹ • CliffordPolynomial.ofMvPolynomial
    (Polynomial.aeval (linearFormPolynomial v) T)
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hres : sphereRestrict 2 (CliffordPolynomial.ofMvPolynomial (zonalPolynomial 2 (k + 1) η)) =
      sphereRestrict 2 P' := by
    funext ω'
    rw [sphereRestrict_ofMvPolynomial, scalarSphereRestrict_zonalPolynomial,
      zonalKernel_two_eq_chebyshev (by omega), map_smul, Pi.smul_apply, sphereRestrict_apply,
      CliffordPolynomial.ofMvPolynomial, cliffordPolynomialRealize_tmul, eval_aeval_mvPolynomial,
      eval_linearFormPolynomial, ← inner_unitSphere_eq_sum, Algebra.algebraMap_eq_smul_one,
      smul_smul, div_eq_inv_mul]
  have h := sphereRestrict_smul_sub_polynomialAngular_eq hres
    (((k + 1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 2)
  rw [sphericalMonogenicKernel, h]
  rw [show polynomialAngular P' = Real.pi⁻¹ • polynomialAngular (CliffordPolynomial.ofMvPolynomial
      (Polynomial.aeval (linearFormPolynomial v) T)) by
    rw [← polynomialAngularLinearMap_apply, map_smul, polynomialAngularLinearMap_apply]]
  rw [map_sub, map_smul, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, sphereRestrict_apply, sphereRestrict_apply,
    cliffordPolynomialRealize_polynomialAngular_ofMvPolynomial_aeval,
    CliffordPolynomial.ofMvPolynomial,
    cliffordPolynomialRealize_tmul, eval_aeval_mvPolynomial, eval_linearFormPolynomial,
    ← inner_unitSphere_eq_sum, sphereMeasure_real_univ_two]
  set t := inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η
  have hd : (Polynomial.derivative T).eval t =
      ((k : ℝ) + 1) * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t := by
    rw [Polynomial.Chebyshev.T_derivative_eq_U]
    simp
  have hU : T.eval t = (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval t -
      t * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval t := by
    have := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.T_eq_U_sub_X_mul_U ℝ
      ((k + 1 : ℕ) : ℤ))
    simpa [T] using this
  rw [hd, hU, Algebra.algebraMap_eq_smul_one]
  have hk : ((2 * ((k + 1 : ℕ) : ℝ) + 2 - 2 : ℝ)) ≠ 0 :=
    ne_of_gt (by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  push_cast at hk ⊢
  match_scalars <;> field_simp <;> ring

/-- **The kernel through `C^{n/2}`** for every `n ≥ 2`, `ν = n/2`:
`K_{k+1}(ω, η) = (C_{k+1}^ν(t) + C_k^ν(t) ω η)/σ(S^{n−1})`. -/
theorem sphericalMonogenicKernel_succ_eq_gegenbauer_half' (hn : 2 ≤ n) (k : ℕ)
    (ω η : unitSphere n) :
    sphericalMonogenicKernel n (k + 1) ω η =
      ((sphereMeasure n).real Set.univ)⁻¹ •
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • (1 : EuclideanCliffordAlgebra n) +
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (ιₙ (euclideanSpaceEquiv n ω) * ιₙ (euclideanSpaceEquiv n η))) := by
  rcases hn.eq_or_lt with rfl | h3
  · rw [sphericalMonogenicKernel_two_succ_eq]
    norm_num [gegenbauerPolynomial_one_eq_chebyshev_U]
  · exact sphericalMonogenicKernel_succ_eq_gegenbauer_half h3 k ω η

theorem continuous_euclideanCliffordCoordinateEquiv_sphericalMonogenicKernel_succ (hn : 2 ≤ n)
    (k : ℕ) (ω : unitSphere n) :
    Continuous fun η =>
      euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n (k + 1) ω η) := by
  have hi : Continuous fun η : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_const.inner continuous_subtype_val
  have hι := continuous_euclideanCliffordCoordinateEquiv_ι_mul_ι ω
  simp_rw [sphericalMonogenicKernel_succ_eq_gegenbauer_half' hn, map_smul, map_add, map_smul]
  fun_prop

/-- `P(k + 1) f (ω) = σ⁻¹ ∫ (C_{k+1}^ν(⟨ω, η⟩) + C_k^ν(⟨ω, η⟩) ω η) f(η) dσ(η)`, `ν = n/2`, for
every `n ≥ 2`. -/
theorem sphericalMonogenicProjection_succ_ae_eq_gegenbauer_half (hn : 2 ≤ n) (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n (k + 1) f =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (sphereIntegral fun η => (((sphereMeasure n).real Set.univ)⁻¹ •
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • (1 : EuclideanCliffordAlgebra n) +
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (ιₙ (euclideanSpaceEquiv n ω) * ιₙ (euclideanSpaceEquiv n η)))) *
        sphereL2Clifford f η) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (2 * ((k + 1 : ℕ) : ℝ) + n - 2 : ℝ) ≠ 0 :=
    ne_of_gt (by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  have h := sphericalMonogenicProjection_ae_eq (by omega) hc f
  simp_rw [sphericalMonogenicKernel_succ_eq_gegenbauer_half' hn] at h
  exact h

@[deprecated (since := "2026-11-18")] alias sphericalMonogenicProjection_succ_ae_eq_gegenbauer_half' :=
  sphericalMonogenicProjection_succ_ae_eq_gegenbauer_half

/-- `cliffordEuclideanCoord` of a sphere integral of an `L²` class is the integral of the class. -/
theorem cliffordEuclideanCoord_sphereIntegral_sphereL2Clifford (f : CliffordSphereL2 n) :
    cliffordEuclideanCoord n (sphereIntegral (sphereL2Clifford f)) = ∫ η, f η ∂sphereMeasure n := by
  rw [cliffordEuclideanCoord_apply, euclideanCliffordCoordinateEquiv_sphereIntegral,
    sphereCoordinates_sphereL2Clifford]
  have h := (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap.integral_comp_comm
    ((cliffordCoordinatesEuclideanEquiv n).symm.toContinuousLinearMap.integrable_comp
      ((Lp.memLp f).integrable one_le_two)) (μ := sphereMeasure n)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- **`P(0)` is the mean**: `P(0) f = σ⁻¹ ∫ f dσ`, `n ≥ 1`, for every `f ∈ L²`. -/
theorem sphericalMonogenicProjection_zero_eq (hn : 1 ≤ n) (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n 0 f = sphereRestrictL2 n (CliffordPolynomial.ofClifford
      (((sphereMeasure n).real Set.univ)⁻¹ • sphereIntegral (sphereL2Clifford f))) := by
  set σ := (sphereMeasure n).real Set.univ
  have hσ : σ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  set c := σ⁻¹ • sphereIntegral (sphereL2Clifford f)
  have hconst : ∀ b : EuclideanCliffordAlgebra n,
      sphereRestrictL2 n (CliffordPolynomial.ofClifford b) =ᵐ[sphereMeasure n]
        fun _ => cliffordEuclideanCoord n b := fun b => by
    filter_upwards [sphereRestrictL2_ae_eq (CliffordPolynomial.ofClifford b)] with u hu
    rw [hu, sphereRestrict_apply, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
    simp [cliffordEuclideanCoord_apply]
  have hmem : sphereRestrictL2 n (CliffordPolynomial.ofClifford c) ∈ sphericalMonogenicL2 n 0 :=
    ⟨_, (mem_homogeneousMonogenicSubmodule _).2
      ⟨CliffordPolynomial.ofClifford_mem_degree_zero c, polynomialDirac_ofClifford c⟩, rfl⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun w hw => ?_
  obtain ⟨Q, hQ, rfl⟩ := hw
  have hQ0 : Q ∈ homogeneousCliffordSubmodule n 0 := ((mem_homogeneousMonogenicSubmodule Q).1 hQ).1
  set b := cliffordPolynomialRealize n Q 0
  have hQb : sphereRestrictL2 n Q = sphereRestrictL2 n (CliffordPolynomial.ofClifford b) := by
    refine sphereRestrictL2_eq_of_sphereRestrict_eq (funext fun u => ?_)
    rw [sphereRestrict_apply, sphereRestrict_apply, CliffordPolynomial.ofClifford,
      cliffordPolynomialRealize_tmul]
    have h := cliffordPolynomialRealize_smul_of_mem_homogeneous hQ0 0 (euclideanSpaceEquiv n u.1)
    rw [zero_smul, pow_zero, one_smul] at h
    simp [b, h]
  rw [hQb, L2.inner_def]
  have hfi : Integrable (fun u => (f : unitSphere n → EuclideanSpace ℝ (Finset (Fin n))) u)
      (sphereMeasure n) := (Lp.memLp f).integrable one_le_two
  calc ∫ u, inner ℝ ((f - sphereRestrictL2 n (CliffordPolynomial.ofClifford c)) u)
        (sphereRestrictL2 n (CliffordPolynomial.ofClifford b) u) ∂sphereMeasure n
      = ∫ u, (inner ℝ (cliffordEuclideanCoord n b) (f u) -
          inner ℝ (cliffordEuclideanCoord n b) (cliffordEuclideanCoord n c)) ∂sphereMeasure n := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub f (sphereRestrictL2 n (CliffordPolynomial.ofClifford c)),
          hconst c, hconst b] with u h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3, inner_sub_left, real_inner_comm (f u),
          real_inner_comm (cliffordEuclideanCoord n c)]
    _ = inner ℝ (cliffordEuclideanCoord n b) (∫ u, f u ∂sphereMeasure n) -
          σ * inner ℝ (cliffordEuclideanCoord n b) (cliffordEuclideanCoord n c) := by
        rw [integral_sub (hfi.const_inner _) (integrable_const _), integral_const, smul_eq_mul,
          integral_inner hfi]
    _ = 0 := by
        rw [← cliffordEuclideanCoord_sphereIntegral_sphereL2Clifford]
        have hc : sphereIntegral (sphereL2Clifford f) = σ • c := by
          simp only [c, smul_smul, mul_inv_cancel₀ hσ, one_smul]
        rw [hc, map_smul, inner_smul_right]
        ring

/-- `P(0) f = σ⁻¹ ∫ f dσ` almost everywhere, `n ≥ 1`: the kernel `K_0 = 1/σ`, `C_0 = 1`,
`C_{−1} = 0`. -/
theorem sphericalMonogenicProjection_zero_ae_eq (hn : 1 ≤ n) (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n 0 f =ᵐ[sphereMeasure n] fun _ => cliffordEuclideanCoord n
      (sphereIntegral fun η =>
        (((sphereMeasure n).real Set.univ)⁻¹ • (1 : EuclideanCliffordAlgebra n)) *
          sphereL2Clifford f η) := by
  rw [sphericalMonogenicProjection_zero_eq hn]
  filter_upwards [sphereRestrictL2_ae_eq (CliffordPolynomial.ofClifford
    (((sphereMeasure n).real Set.univ)⁻¹ • sphereIntegral (sphereL2Clifford f)))] with u hu
  rw [hu, sphereRestrict_apply, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
  simp only [smul_mul_assoc, one_mul, sphereIntegral_smul]
  simp [cliffordEuclideanCoord_apply]

/-- `Q(0) f (ω) = −ω σ⁻¹ ∫ η f(η) dσ(η)` almost everywhere, `n ≥ 1`: `Q(0) = −Ω P(0) Ω`. -/
theorem sphericalMonogenicPositionProjection_zero_ae_eq (hn : 1 ≤ n) (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n 0 f =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (-(ιₙ (euclideanSpaceEquiv n (ω : EuclideanSpace ℝ (Fin n))) *
        sphereIntegral fun η => (((sphereMeasure n).real Set.univ)⁻¹ •
          (1 : EuclideanCliffordAlgebra n)) *
          (ιₙ (euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n))) * sphereL2Clifford f η))) := by
  rw [sphericalMonogenicPositionProjection_eq_neg]
  set g := sphericalMonogenicProjection n 0 (spherePositionL2 n f)
  filter_upwards [Lp.coeFn_neg (spherePositionL2 n g), spherePositionL2_ae_eq g,
    sphericalMonogenicProjection_zero_ae_eq hn (spherePositionL2 n f)] with ω h₁ h₂ h₃
  rw [h₁, Pi.neg_apply, h₂, h₃, cliffordMulLeftIsometry_cliffordEuclideanCoord, ← map_neg,
    coe_spherePointUnitary]
  have hI : (sphereIntegral fun η => (((sphereMeasure n).real Set.univ)⁻¹ •
      (1 : EuclideanCliffordAlgebra n)) * sphereL2Clifford (spherePositionL2 n f) η) =
      sphereIntegral fun η => (((sphereMeasure n).real Set.univ)⁻¹ •
        (1 : EuclideanCliffordAlgebra n)) * (ιₙ (euclideanSpaceEquiv n
          (η : EuclideanSpace ℝ (Fin n))) * sphereL2Clifford f η) :=
    sphereIntegral_congr_ae (by
      filter_upwards [sphereL2Clifford_spherePositionL2_ae_eq f] with η hη
      rw [hη])
  rw [hI]

/-! ## The spherical harmonics in the plane -/

/-- **The zonal kernel of the circle**, every `k`: `Z_k(ω, η) = (dim H_k/σ) T_k(⟨ω, η⟩)`. -/
theorem zonalKernel_two_eq_finrank_chebyshev (k : ℕ) (ω η : unitSphere 2) :
    zonalKernel 2 k ω η = Module.finrank ℝ (scalarHarmonicSubmodule 2 k) /
      (sphereMeasure 2).real Set.univ *
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) := by
  have hdiag := zonalKernel_self_eq_finrank_div (by norm_num : 0 < 2) k ω
  rcases k with _ | k
  · rw [zonalKernel_zero le_rfl, ← zonalKernel_self_eq_finrank_div (by norm_num) 0 ω,
      zonalKernel_zero le_rfl]
    simp
  · rw [zonalKernel_two_eq_chebyshev (by omega), ← hdiag, zonalKernel_two_eq_chebyshev (by omega)]
    have hω : inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) ω = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 ω.2, one_pow]
    rw [hω]
    simp only [Polynomial.Chebyshev.T_eval_one]
    ring

/-- **The projection onto the spherical harmonics in the plane** [DSS92, II.1.3, p. 164], the
Legendre polynomials of `ℝ²` being the Chebyshev polynomials `P_{k,2} = T_k`:
`S(k) f (ξ) = (N(2, k)/A_2) ∫ T_k(⟨ω, ξ⟩) f(ω) dσ(ω)`. -/
theorem sphericalHarmonicProjection_two_eval_eq_integral (k : ℕ)
    (f : Lp ℝ 2 (sphereMeasure 2)) (ξ : unitSphere 2) :
    sphericalHarmonicEval 2 k ξ
        ⟨sphericalHarmonicProjection 2 k f, sphericalHarmonicProjection_mem k f⟩ =
      Module.finrank ℝ (scalarHarmonicSubmodule 2 k) / (sphereMeasure 2).real Set.univ *
        ∫ ω, (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval
          (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) ξ) * f ω ∂sphereMeasure 2 := by
  rw [← integral_zonalKernel_mul, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [zonalKernel_two_eq_finrank_chebyshev, real_inner_comm]
  ring

/-- `Q(k + 1) f (ω) = −σ⁻¹ ∫ (C_k^ν(⟨ω, η⟩) + C_{k+1}^ν(⟨ω, η⟩) ω η) f(η) dσ(η)`, `ν = n/2`, for
every `n ≥ 2`. -/
theorem sphericalMonogenicPositionProjection_succ_ae_eq_gegenbauer_half (hn : 2 ≤ n) (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n (k + 1) f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n (sphereIntegral fun η => -(((sphereMeasure n).real Set.univ)⁻¹ •
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • (1 : EuclideanCliffordAlgebra n) +
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereL2Clifford f η) :=
  sphericalMonogenicPositionProjection_succ_ae_eq_of_kernel_eq hn k
    (sphericalMonogenicKernel_succ_eq_gegenbauer_half' hn k)
    (continuous_euclideanCliffordCoordinateEquiv_sphericalMonogenicKernel_succ hn k) f

@[deprecated (since := "2026-11-18")] alias sphericalMonogenicPositionProjection_succ_ae_eq_gegenbauer_half' :=
  sphericalMonogenicPositionProjection_succ_ae_eq_gegenbauer_half

/-! ## The projections in the form `−σ⁻¹ ω ∫ (C_k^ν(t) ω − C_{k−1}^ν(t) η) f(η) dσ(η)` -/

theorem continuous_euclideanCliffordCoordinateEquiv_gegenbauer_sub (μ : ℝ) (a b : ℕ)
    (ω : unitSphere n) :
    Continuous fun η : unitSphere n => euclideanCliffordCoordinateEquiv n
      ((gegenbauerPolynomial μ a).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
          ιₙ (euclideanSpaceEquiv n ω) -
        (gegenbauerPolynomial μ b).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
          ιₙ (euclideanSpaceEquiv n η)) := by
  have hi : Continuous fun η : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_const.inner continuous_subtype_val
  have hι : Continuous fun η : unitSphere n => euclideanCliffordCoordinateEquiv n
      (ιₙ (euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)))) := by
    set L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanCliffordCoordinates n :=
      (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ ιₙ ∘ₗ (euclideanSpaceEquiv n).toLinearMap
    exact (LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val
  simp only [map_sub, map_smul]
  fun_prop

theorem neg_smul_ι_mul_gegenbauer_sub (σ s t : ℝ) (ω η : unitSphere n)
    (F : EuclideanCliffordAlgebra n) :
    -(σ • ιₙ (euclideanSpaceEquiv n ω)) *
        ((s • ιₙ (euclideanSpaceEquiv n ω) - t • ιₙ (euclideanSpaceEquiv n η)) * F) =
      (σ • (s • (1 : EuclideanCliffordAlgebra n) +
        t • (ιₙ (euclideanSpaceEquiv n ω) * ιₙ (euclideanSpaceEquiv n η)))) * F := by
  have hω := ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv ω)
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hω, neg_mul,
    add_mul, one_mul, smul_add, smul_smul]
  simp only [mul_assoc, smul_neg, neg_neg]
  module

/-- **[BDeSE06, §4], p. 7**, `P_{k+1}` as printed: `P(k + 1) f (ω) =
−σ⁻¹ ω ∫ (C_{k+1}^ν(t) ω − C_k^ν(t) η) f(η) dσ(η)`, `ν = n/2`, `n ≥ 2`. -/
theorem sphericalMonogenicProjection_succ_ae_eq_neg_mul (hn : 2 ≤ n) (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n (k + 1) f =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (-(((sphereMeasure n).real Set.univ)⁻¹ • ιₙ (euclideanSpaceEquiv n ω)) *
        sphereIntegral fun η =>
          ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
              (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • ιₙ (euclideanSpaceEquiv n ω) -
            (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
              (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • ιₙ (euclideanSpaceEquiv n η)) *
          sphereL2Clifford f η) := by
  filter_upwards [sphericalMonogenicProjection_succ_ae_eq_gegenbauer_half hn k f] with ω h
  rw [h]
  congr 1
  rw [← sphereIntegral_mul_left _ (integrable_sphereCoordinates_mul_of_continuous
    (continuous_euclideanCliffordCoordinateEquiv_gegenbauer_sub _ _ _ ω)
    (integrable_sphereCoordinates_sphereL2Clifford f))]
  congr 1
  funext η
  rw [neg_smul_ι_mul_gegenbauer_sub]

/-- **[BDeSE06, §4], p. 7**, `P_0` as printed: `P(0) f (ω) = −σ⁻¹ ω ∫ C_0^ν(t) ω f(η) dσ(η)`
(`C_{−1} = 0`), the mean `σ⁻¹ ∫ f`, `n ≥ 1`. -/
theorem sphericalMonogenicProjection_zero_ae_eq_neg_mul (hn : 1 ≤ n) (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n 0 f =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (-(((sphereMeasure n).real Set.univ)⁻¹ • ιₙ (euclideanSpaceEquiv n ω)) *
        sphereIntegral fun η =>
          ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) 0).eval
              (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • ιₙ (euclideanSpaceEquiv n ω)) *
          sphereL2Clifford f η) := by
  filter_upwards [sphericalMonogenicProjection_zero_ae_eq hn f] with ω h
  rw [h]
  congr 1
  have hω := ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv ω)
  simp only [gegenbauerPolynomial_zero, Polynomial.eval_one, one_smul]
  rw [sphereIntegral_mul_left _ (integrable_sphereCoordinates_sphereL2Clifford f),
    sphereIntegral_mul_left _ (integrable_sphereCoordinates_sphereL2Clifford f)]
  simp only [← mul_assoc, neg_mul, smul_mul_assoc, hω, smul_neg, neg_neg, one_mul]

/-- **[BDeSE06, §4], p. 7**, `Q_{k+1}` as printed: `Q(k + 1) f (ω) =
−σ⁻¹ ∫ (C_{k+1}^ν(t) ω − C_k^ν(t) η) η f(η) dσ(η)`, `n ≥ 2`. -/
theorem sphericalMonogenicPositionProjection_succ_ae_eq_printed (hn : 2 ≤ n) (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n (k + 1) f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n (-((sphereMeasure n).real Set.univ)⁻¹ • sphereIntegral fun η =>
        (((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • ιₙ (euclideanSpaceEquiv n ω) -
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • ιₙ (euclideanSpaceEquiv n η)) *
          ιₙ (euclideanSpaceEquiv n η)) * sphereL2Clifford f η) := by
  filter_upwards [sphericalMonogenicPositionProjection_succ_ae_eq_gegenbauer_half hn k f]
    with ω h
  rw [h, ← sphereIntegral_smul]
  congr 2
  funext η
  have hη := ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv η)
  simp only [sub_mul, add_mul, smul_mul_assoc, mul_assoc, hη, one_mul, smul_neg, neg_smul,
    neg_mul]
  module

/-- **[BDeSE06, §4], p. 7**, `Q_0` as printed: `Q(0) f (ω) = −σ⁻¹ ∫ C_0^ν(t) ω η f(η) dσ(η)`,
`n ≥ 1`. -/
theorem sphericalMonogenicPositionProjection_zero_ae_eq_printed (hn : 1 ≤ n)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n 0 f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n (-((sphereMeasure n).real Set.univ)⁻¹ • sphereIntegral fun η =>
        (((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) 0).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • ιₙ (euclideanSpaceEquiv n ω)) *
          ιₙ (euclideanSpaceEquiv n η)) * sphereL2Clifford f η) := by
  filter_upwards [sphericalMonogenicPositionProjection_zero_ae_eq hn f] with ω h
  rw [h]
  congr 1
  have hint : Integrable (sphereCoordinates fun η =>
      ιₙ (euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n))) * sphereL2Clifford f η)
      (sphereMeasure n) := by
    refine integrable_sphereCoordinates_mul_of_continuous ?_
      (integrable_sphereCoordinates_sphereL2Clifford f)
    set L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanCliffordCoordinates n :=
      (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ ιₙ ∘ₗ (euclideanSpaceEquiv n).toLinearMap
    exact (LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val
  simp only [gegenbauerPolynomial_zero, Polynomial.eval_one, one_smul, mul_assoc]
  rw [sphereIntegral_mul_left _ hint, sphereIntegral_mul_left _ hint, smul_mul_assoc, one_mul]
  simp only [neg_smul, mul_smul_comm]

end CliffordAnalysis
