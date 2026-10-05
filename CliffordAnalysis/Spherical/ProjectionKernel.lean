/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.MonogenicKernel
import CliffordAnalysis.Spherical.OmegaMultiplication

/-!
# The integral representation of the projections `P(k)`

`Spherical/MonogenicKernel.lean` proves that `K_k` reproduces `M_k`. Here `K_k` is evaluated on
every other piece of `L²(S^{n−1}; Cl_{0,n}) = ⨁̂ M_j ⊕ ⨁̂ ω M_j` [DSS92, II.1.7, proof of
Theorem 1.7.1, pp. 193–194]: `∫ K_k(ω, η) F(η) dσ(η) = 0` for `F` in `M_j`, `j ≠ k`, and in every
`ω M_j` — so the integral operator with kernel `K_k` is `P(k)` on the restricted polynomials, and,
by density, on all continuous functions and then on all of `L²` [DSS92, II.1.7, Theorem 1.7.1,
p. 192]: `P(k) f = ∫ K_k(·, η) f(η) dσ(η)`.

## The argument

For any integrable `F`, `∫ K_k(ω, η) F(η) dσ(η) = ((k + n − 2) − Γ) G (ω) / (2k + n − 2)`, `G` any
polynomial whose restriction is the `k`-th zonal projection `∫ Z_k(·, η) F(η) dσ(η)`
(`sphereIntegral_sphericalMonogenicKernel_mul_eq`). That projection is `0` on harmonics of degree
`≠ k` (`sphereIntegral_zonalKernel_smul_sphereRestrict_eq_zero`); on `ω M_{k−1} ⊆ H_k` it is `F`
itself, and `Γ = k + n − 2` there.

On `L²` the zonal coefficients `∫ Yᵢ f dσ` are inner products with `Yᵢ e_t`, so continuous in `f`;
the integral operator with kernel `K_k` is then a finite-rank operator on `L²` that agrees with `P(k)`
on the dense continuous classes.

## Main results

* `sphereIntegral_sphericalMonogenicKernel_mul_eq` — the kernel integral through the zonal
  projection.
* `sphereIntegral_sphericalMonogenicKernel_mul_eq_zero_of_ne`,
  `sphereIntegral_sphericalMonogenicKernel_mul_position_eq_zero` — **`K_k` annihilates `M_j`,
  `j ≠ k`, and every `ω M_j`**.
* `zonalCoeff`, `zonalProjectionPoly`, `sphericalMonogenicKernelPoly`,
  `sphereRestrict_sphericalMonogenicKernelPoly` — for continuous `F`, `ω ↦ ∫ K_k(ω, η) F(η) dσ(η)` is
  the restriction of a polynomial, linear and continuous in `F` (`sphericalMonogenicKernelL2`).
* `sphericalMonogenicProjection_sphereContinuousL2` — **`P(k) F = ∫ K_k(·, η) F(η) dσ(η)`** for
  continuous `F`, `n ≥ 1`, `2k + n − 2 ≠ 0`.
* `spherePositionL2_sphereContinuousL2`, `sphericalMonogenicPositionProjection_sphereContinuousL2`,
  `sphereRestrict_neg_polynomialPosition_sphericalMonogenicKernelPoly` — **`Q(k) F (ω) =
  −ω ∫ K_k(ω, η) η F(η) dσ(η)`**, from `Q(k) = −Ω P(k) Ω`.
* `sphericalMonogenicProjection_eq_sphericalMonogenicKernelOp`, `sphericalMonogenicProjection_ae_eq`,
  `sphericalMonogenicPositionProjection_ae_eq` — **the same for every `f ∈ L²`**, almost everywhere,
  the integral being the restriction of a polynomial (`sphereRestrict_sphericalMonogenicKernelPolyL2`).

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-- **`Z_k` annihilates Clifford-valued harmonics of other degrees**: for `H` homogeneous harmonic of
degree `j ≠ k`, `∫ Z_k(ω, η) H(η) dσ(η) = 0`, coordinatewise. -/
theorem sphereIntegral_zonalKernel_smul_sphereRestrict_eq_zero {j k : ℕ} (hjk : j ≠ k)
    {H : CliffordPolynomial n} (hH : H ∈ homogeneousHarmonicSubmodule n j) (ω : unitSphere n) :
    sphereIntegral (fun η => zonalKernel n k ω η • sphereRestrict n H η) = 0 := by
  obtain ⟨hHh, hHΔ⟩ := (mem_homogeneousHarmonicSubmodule H).1 hH
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, map_zero]
  funext s
  have hmem : scalarSphereRestrict n (cliffordPolynomialCoordinate n H s) ∈
      sphericalHarmonicSubmodule n j :=
    ⟨_, (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate hHh s,
      PolynomialHarmonic.scalarHarmonic_cliffordPolynomialCoordinate hHΔ s⟩, rfl⟩
  have hint : Integrable (sphereCoordinates
      (fun η => zonalKernel n k ω η • sphereRestrict n H η)) (sphereMeasure n) :=
    integrable_sphereCoordinates (continuous_sphereCoordinates_smul_sphereRestrict
      (continuous_zonalKernel_right k ω) H)
  have hs := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).integral_comp_comm
    hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [sphereCoordinates_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    euclideanCliffordCoordinateEquiv_sphereRestrict, Pi.zero_apply]
  exact integral_zonalKernel_mul_eq_zero_of_ne hmem hjk ω

/-- The coordinates of a real multiple. -/
theorem sphereCoordinates_smul (g : unitSphere n → ℝ) (F : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereCoordinates (fun η => g η • F η) = fun η => g η • sphereCoordinates F η := by
  funext η; simp [sphereCoordinates_apply]

/-- A continuous real function times an integrable Clifford-valued function is integrable. -/
theorem integrable_sphereCoordinates_smul {g : unitSphere n → ℝ} (hg : Continuous g)
    {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) :
    Integrable (sphereCoordinates fun η => g η • F η) (sphereMeasure n) := by
  rw [sphereCoordinates_smul]
  exact hF.bdd_smul ‖(⟨g, hg⟩ : C(unitSphere n, ℝ))‖ hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun η => (⟨g, hg⟩ : C(unitSphere n, ℝ)).norm_coe_le_norm η)

/-- A constant on the left times an integrable function is integrable. -/
theorem integrable_sphereCoordinates_mul_left (a : EuclideanCliffordAlgebra n)
    {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) :
    Integrable (sphereCoordinates fun η => a * F η) (sphereMeasure n) := by
  have h : sphereCoordinates (fun η => a * F η) =
      fun η => cliffordCoordinateMap (LinearMap.mulLeft ℝ a) (sphereCoordinates F η) := by
    funext η; simp [sphereCoordinates_apply, cliffordCoordinateMap_apply]
  rw [h]
  exact (cliffordCoordinateMap (LinearMap.mulLeft ℝ a)).integrable_comp hF

/-- The integral of a finite sum of integrable Clifford-valued functions is the sum of the
integrals. -/
theorem sphereIntegral_finset_sum_of_integrable {ι : Type*} (t : Finset ι)
    {F : ι → unitSphere n → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ t, Integrable (sphereCoordinates (F i)) (sphereMeasure n)) :
    sphereIntegral (fun η => ∑ i ∈ t, F i η) = ∑ i ∈ t, sphereIntegral (F i) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, map_sum]
  have h : sphereCoordinates (fun η => ∑ i ∈ t, F i η) = fun η => ∑ i ∈ t, sphereCoordinates (F i) η := by
    funext η; simp [sphereCoordinates_apply]
  rw [h, integral_finsetSum _ hF]
  exact Finset.sum_congr rfl fun i _ => (euclideanCliffordCoordinateEquiv_sphereIntegral _).symm

/-- **The kernel integral through the zonal projection**: for `F` with integrable coordinates and `G`
a polynomial restricting to `∫ Z_k(·, η) F(η) dσ(η)`,
`∫ K_k(ω, η) F(η) dσ(η) = ((k + n − 2) − Γ) G (ω) / (2k + n − 2)`. The proof of
`sphereIntegral_sphericalMonogenicKernel_mul`, without its last step. -/
theorem sphereIntegral_sphericalMonogenicKernel_mul_eq {k : ℕ}
    {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) {G : CliffordPolynomial n}
    (hG : ∀ ω', sphereIntegral (fun η => zonalKernel n k ω' η • F η) = sphereRestrict n G ω')
    (ω : unitSphere n) :
    sphereIntegral (fun η => sphericalMonogenicKernel n k ω η * F η) =
      ((2 * k + n - 2 : ℝ))⁻¹ • sphereRestrict n (polynomialAngularShift n (k + n - 2) G) ω := by
  classical
  set a : ℝ := k + n - 2
  set c : ℝ := 2 * k + n - 2
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ (sphericalHarmonicLp n k))) ℝ
      (sphericalHarmonicLp n k)) := ⟨stdOrthonormalBasis ℝ _⟩
  choose q hq hqY using fun i => exists_sphericalHarmonicEval_eq k (b i)
  set Y := fun i η => sphericalHarmonicEval n k η (b i)
  set P := fun i => CliffordPolynomial.ofMvPolynomial (q i)
  have hYc : ∀ i, Continuous (Y i) := fun i => continuous_sphericalHarmonicEval k (b i)
  have hPY : ∀ i η, sphereRestrict n (P i) η = algebraMap ℝ _ (Y i η) := fun i η => by
    rw [sphereRestrict_ofMvPolynomial, ← hqY]
  have hK : ∀ η, sphericalMonogenicKernel n k ω η =
      c⁻¹ • ∑ i, Y i η • sphereRestrict n (polynomialAngularShift n a (P i)) ω := fun η => by
    have hA : sphereRestrict n (CliffordPolynomial.ofMvPolynomial (zonalPolynomial n k η)) =
        sphereRestrict n (∑ i, Y i η • P i) := by
      funext ω'
      rw [sphereRestrict_ofMvPolynomial, scalarSphereRestrict_zonalPolynomial, map_sum,
        Finset.sum_apply, zonalKernel_eq_sum b ω' η, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Pi.smul_apply, hPY, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_smul, mul_comm]
    have h := sphereRestrict_smul_sub_polynomialAngular_eq hA a
    rw [← polynomialAngularShift_apply, ← polynomialAngularShift_apply] at h
    rw [sphericalMonogenicKernel, ← polynomialAngularShift_apply, h, map_sum, map_sum,
      Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply]
  have hYF : ∀ i, Integrable (sphereCoordinates fun η => Y i η • F η) (sphereMeasure n) :=
    fun i => integrable_sphereCoordinates_smul (hYc i) hF
  set C := fun i => sphereIntegral (fun η => Y i η • F η)
  have hB : sphereIntegral (fun η => sphericalMonogenicKernel n k ω η * F η) =
      c⁻¹ • ∑ i, sphereRestrict n (polynomialAngularShift n a (P i)) ω * C i := by
    have hfun : (fun η => sphericalMonogenicKernel n k ω η * F η) = fun η =>
        c⁻¹ • ∑ i, sphereRestrict n (polynomialAngularShift n a (P i)) ω * (Y i η • F η) := by
      funext η
      rw [hK, smul_mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm]
    rw [hfun, sphereIntegral_smul,
      sphereIntegral_finset_sum_of_integrable _ fun i _ =>
        integrable_sphereCoordinates_mul_left _ (hYF i)]
    congr 1
    exact Finset.sum_congr rfl fun i _ => sphereIntegral_mul_left _ (hYF i)
  set H := ∑ i, polynomialRightMul (C i) (P i)
  have hD : sphereRestrict n H = sphereRestrict n G := by
    funext η'
    rw [← hG, map_sum, Finset.sum_apply]
    have hterm : ∀ i, sphereRestrict n (polynomialRightMul (C i) (P i)) η' =
        sphereIntegral (fun η => (Y i η' * Y i η) • F η) := fun i => by
      rw [sphereRestrict_polynomialRightMul, hPY, ← Algebra.smul_def, ← sphereIntegral_smul]
      congr 1
      funext η
      rw [smul_smul]
    simp_rw [hterm]
    rw [← sphereIntegral_finset_sum_of_integrable (F := fun i η => (Y i η' * Y i η) • F η) _
      fun i _ => integrable_sphereCoordinates_smul (continuous_const.mul (hYc i)) hF]
    have hZ : ∀ η, (∑ i, (Y i η' * Y i η) • F η) = zonalKernel n k η' η • F η := fun η => by
      rw [← Finset.sum_smul, zonalKernel_eq_sum b η' η]
    simp_rw [hZ]
  have hC : ∑ i, sphereRestrict n (polynomialAngularShift n a (P i)) ω * C i =
      sphereRestrict n (polynomialAngularShift n a H) ω := by
    rw [map_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polynomialAngularShift_polynomialRightMul, sphereRestrict_polynomialRightMul]
  have hE : sphereRestrict n (polynomialAngularShift n a H) =
      sphereRestrict n (polynomialAngularShift n a G) := by
    have h := sphereRestrict_smul_sub_polynomialAngular_eq hD a
    rwa [← polynomialAngularShift_apply, ← polynomialAngularShift_apply] at h
  rw [hB, hC, hE]

/-- **`K_k` annihilates `M_j`, `j ≠ k`** [DSS92, II.1.7, p. 194]. -/
theorem sphereIntegral_sphericalMonogenicKernel_mul_eq_zero_of_ne {j k : ℕ} (hjk : j ≠ k)
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n j) (ω : unitSphere n) :
    sphereIntegral (fun η => sphericalMonogenicKernel n k ω η * sphereRestrict n M η) = 0 := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have hH : M ∈ homogeneousHarmonicSubmodule n j :=
    (mem_homogeneousHarmonicSubmodule M).2 ⟨hMh, hMm.polynomialHarmonic⟩
  rw [sphereIntegral_sphericalMonogenicKernel_mul_eq (G := 0)
    (integrable_sphereCoordinates (continuous_sphereCoordinates_sphereRestrict M))
    (fun ω' => by rw [sphereIntegral_zonalKernel_smul_sphereRestrict_eq_zero hjk hH, map_zero]; rfl)]
  simp

/-- **`K_k` annihilates every `ω M_j`** [DSS92, II.1.7, p. 194]: for `j + 1 ≠ k` the degree differs;
for `j + 1 = k`, `ω M_{k−1} ⊆ H_k` and `Γ = k + n − 2` there. -/
theorem sphereIntegral_sphericalMonogenicKernel_mul_position_eq_zero {j k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n j) (ω : unitSphere n) :
    sphereIntegral (fun η => sphericalMonogenicKernel n k ω η *
      sphereRestrict n (polynomialPosition M) η) = 0 := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have hH : polynomialPosition M ∈ homogeneousHarmonicSubmodule n (j + 1) :=
    (mem_homogeneousHarmonicSubmodule _).2 ⟨polynomialPosition_mem_homogeneous hMh,
      polynomialPosition_of_homogeneous_monogenic_harmonic hM⟩
  by_cases hjk : j + 1 = k
  · subst hjk
    rw [sphereIntegral_sphericalMonogenicKernel_mul_eq (G := polynomialPosition M)
      (integrable_sphereCoordinates (continuous_sphereCoordinates_sphereRestrict _))
      (fun ω' => sphereIntegral_zonalKernel_smul_sphereRestrict hH ω')]
    have hΓ : polynomialAngularShift n (((j + 1 : ℕ) : ℝ) + n - 2) (polynomialPosition M) = 0 := by
      have h := polynomialAngular_polynomialPositionPower_odd hMh hMm 0
      simp only [Nat.mul_zero, zero_add] at h
      rw [polynomialAngularShift_apply, show polynomialPositionPower 1 M = polynomialPosition M by
        rw [polynomialPositionPower_succ, polynomialPositionPower_zero]] at *
      rw [h]
      push_cast
      module
    rw [hΓ, map_zero]
    simp
  · rw [sphereIntegral_sphericalMonogenicKernel_mul_eq (G := 0)
      (integrable_sphereCoordinates (continuous_sphereCoordinates_sphereRestrict _))
      (fun ω' => by rw [sphereIntegral_zonalKernel_smul_sphereRestrict_eq_zero hjk hH, map_zero]; rfl)]
    simp

/-! ## The kernel integral of a continuous function is a restricted polynomial -/

/-- A fixed orthonormal basis of `H_k ⊆ L²(σ)`. -/
def zonalBasis (n k : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (sphericalHarmonicLp n k))) ℝ (sphericalHarmonicLp n k) :=
  stdOrthonormalBasis ℝ _

/-- A harmonic polynomial restricting to the `i`-th basis element. -/
def zonalBasisPoly (n k : ℕ) (i : Fin (Module.finrank ℝ (sphericalHarmonicLp n k))) :
    MvPolynomial (Fin n) ℝ :=
  (exists_sphericalHarmonicEval_eq k (zonalBasis n k i)).choose

theorem zonalBasisPoly_spec (k : ℕ) (i : Fin (Module.finrank ℝ (sphericalHarmonicLp n k)))
    (ω : unitSphere n) :
    sphericalHarmonicEval n k ω (zonalBasis n k i) = scalarSphereRestrict n (zonalBasisPoly n k i) ω :=
  (exists_sphericalHarmonicEval_eq k (zonalBasis n k i)).choose_spec.2 ω

/-- **The `i`-th zonal coefficient** `F ↦ ∫ Yᵢ F dσ`, in coordinates, a continuous linear map on
`C(S^{n−1}, Cl_{0,n})`: `‖∫ Yᵢ F‖ ≤ (∫ |Yᵢ|) ‖F‖`. -/
def zonalCoeff (n k : ℕ) (i : Fin (Module.finrank ℝ (sphericalHarmonicLp n k))) :
    C(unitSphere n, EuclideanCliffordCoordinates n) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.mkContinuous
    { toFun := fun F => ∫ η, sphericalHarmonicEval n k η (zonalBasis n k i) • F η ∂sphereMeasure n
      map_add' := fun F G => by
        simp only [ContinuousMap.add_apply, smul_add]
        exact integral_add (integrable_sphereMeasure_of_continuous
            ((continuous_sphericalHarmonicEval k _).smul F.continuous))
          (integrable_sphereMeasure_of_continuous
            ((continuous_sphericalHarmonicEval k _).smul G.continuous))
      map_smul' := fun c F => by
        simp only [ContinuousMap.smul_apply, smul_comm _ c, RingHom.id_apply]
        exact integral_smul c _ }
    (∫ η, |sphericalHarmonicEval n k η (zonalBasis n k i)| ∂sphereMeasure n)
    fun F => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      refine (norm_integral_le_of_norm_le ((integrable_sphereMeasure_of_continuous
        (continuous_sphericalHarmonicEval k _).abs).mul_const ‖F‖)
        (Filter.Eventually.of_forall fun η => ?_)).trans_eq (integral_mul_const _ _)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (F.norm_coe_le_norm η) (abs_nonneg _)

/-- **The zonal projection as a polynomial**: `∑ᵢ Yᵢ ⊗ ∫ Yᵢ F`, restricting to
`∫ Z_k(·, η) F(η) dσ(η)`. -/
def zonalProjectionPoly (n k : ℕ) (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    CliffordPolynomial n :=
  ∑ i, CliffordPolynomial.tmul ((euclideanCliffordCoordinateEquiv n).symm (zonalCoeff n k i F))
    (zonalBasisPoly n k i)

theorem sphereRestrict_zonalProjectionPoly (k : ℕ)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n)) (ω' : unitSphere n) :
    sphereRestrict n (zonalProjectionPoly n k F) ω' =
      sphereIntegral (fun η => zonalKernel n k ω' η •
        (euclideanCliffordCoordinateEquiv n).symm (F η)) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral]
  simp only [zonalProjectionPoly, map_sum, Finset.sum_apply, sphereRestrict_apply,
    cliffordPolynomialRealize_tmul, map_smul, LinearEquiv.apply_symm_apply, sphereCoordinates_apply]
  simp only [zonalCoeff, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  simp_rw [← integral_smul]
  have hsum : ∫ a, ∑ i, (MvPolynomial.eval (euclideanSpaceEquiv n (ω' : EuclideanSpace ℝ (Fin n))))
        (zonalBasisPoly n k i) • (sphericalHarmonicEval n k a (zonalBasis n k i) • F a)
        ∂sphereMeasure n =
      ∑ i, ∫ a, (MvPolynomial.eval (euclideanSpaceEquiv n (ω' : EuclideanSpace ℝ (Fin n))))
        (zonalBasisPoly n k i) • (sphericalHarmonicEval n k a (zonalBasis n k i) • F a)
        ∂sphereMeasure n :=
    integral_finsetSum _ fun i _ => integrable_sphereMeasure_of_continuous (by
      have := continuous_sphericalHarmonicEval k (zonalBasis n k i)
      fun_prop)
  rw [← hsum]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only
  rw [zonalKernel_eq_sum (zonalBasis n k) ω' η, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := zonalBasisPoly_spec k i ω'
  rw [scalarSphereRestrict_apply] at h
  rw [smul_smul, ← h]

/-- **The kernel integral as a polynomial**: `((k + n − 2) − Γ) G / (2k + n − 2)`, `G` the zonal
projection polynomial. -/
def sphericalMonogenicKernelPoly (n k : ℕ) (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    CliffordPolynomial n :=
  ((2 * k + n - 2 : ℝ))⁻¹ • polynomialAngularShift n (k + n - 2) (zonalProjectionPoly n k F)

/-- **`∫ K_k(ω, η) F(η) dσ(η)` is the restriction of a polynomial**, for every continuous `F`. -/
theorem sphereRestrict_sphericalMonogenicKernelPoly (k : ℕ)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n)) (ω : unitSphere n) :
    sphereRestrict n (sphericalMonogenicKernelPoly n k F) ω =
      sphereIntegral (fun η => sphericalMonogenicKernel n k ω η *
        (euclideanCliffordCoordinateEquiv n).symm (F η)) := by
  have hF : Continuous (sphereCoordinates fun η => (euclideanCliffordCoordinateEquiv n).symm (F η)) := by
    have h : sphereCoordinates (fun η => (euclideanCliffordCoordinateEquiv n).symm (F η)) = F := by
      funext η; simp [sphereCoordinates_apply]
    rw [h]; exact F.continuous
  rw [sphereIntegral_sphericalMonogenicKernel_mul_eq (integrable_sphereCoordinates hF)
    (fun ω' => (sphereRestrict_zonalProjectionPoly k F ω').symm), sphericalMonogenicKernelPoly,
    map_smul, Pi.smul_apply]

/-- The map `F ↦ ((2k + n − 2)⁻¹ ((k + n − 2) − Γ) G_F)|_S` in `L²`, as a continuous linear map on
`C(S^{n−1}, Cl_{0,n})`: a finite sum over the zonal coefficients. -/
def sphericalMonogenicKernelL2 (n k : ℕ) :
    C(unitSphere n, EuclideanCliffordCoordinates n) →L[ℝ] CliffordSphereL2 n :=
  ∑ i, (LinearMap.toContinuousLinearMap
    ((sphereRestrictL2 n).comp ((((2 * k + n - 2 : ℝ))⁻¹ • polynomialAngularShift n (k + n - 2)).comp
      (((TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ)).flip
        (zonalBasisPoly n k i)).comp
        (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)))).comp (zonalCoeff n k i)

theorem sphericalMonogenicKernelL2_apply (k : ℕ)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    sphericalMonogenicKernelL2 n k F = sphereRestrictL2 n (sphericalMonogenicKernelPoly n k F) := by
  simp only [sphericalMonogenicKernelL2, sphericalMonogenicKernelPoly, zonalProjectionPoly,
    sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    LinearMap.smul_apply, map_sum, map_smul]
  rw [Finset.smul_sum]
  rfl

/-- `e⁻¹ ∘ (P|_S in coordinates) = P|_S`. -/
theorem symm_sphereRestrictCoord (P : CliffordPolynomial n) :
    (fun η => (euclideanCliffordCoordinateEquiv n).symm (sphereRestrictCoord n P η)) =
      sphereRestrict n P := by
  funext η; simp [sphereCoordinates_apply]

/-- **The integral representation of `P(k)`** [DSS92, II.1.7, Theorem 1.7.1, p. 192], for continuous
`F`, `n ≥ 1`, `2k + n − 2 ≠ 0`: the projection of `F` onto `M_k` in `L²(S^{n−1}; Cl_{0,n})` is the class of
`ω ↦ ∫ K_k(ω, η) F(η) dσ(η)` (`sphereRestrict_sphericalMonogenicKernelPoly`). Both sides are
continuous in `F` for the sup norm; on the restrictions of `M_j` and `x M_j`, which span the restricted
polynomials, dense in `C(S^{n−1})`, both are `M` for `M ∈ M_k` and `0` otherwise. -/
theorem sphericalMonogenicProjection_sphereContinuousL2 (hn : 0 < n) {k : ℕ}
    (hc : (2 * k + n - 2 : ℝ) ≠ 0) (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    sphericalMonogenicProjection n k (sphereContinuousL2 n F) =
      sphereRestrictL2 n (sphericalMonogenicKernelPoly n k F) := by
  rw [← sphericalMonogenicKernelL2_apply]
  set L := (sphericalMonogenicProjection n k).comp (sphereContinuousL2 n)
  -- the kernel side on a restriction
  have hR : ∀ P : CliffordPolynomial n, sphericalMonogenicKernelL2 n k (sphereRestrictCoord n P) =
      sphereRestrictL2 n (sphericalMonogenicKernelPoly n k (sphereRestrictCoord n P)) :=
    fun P => sphericalMonogenicKernelL2_apply k _
  have hRe : ∀ P Q : CliffordPolynomial n, (∀ ω, sphereIntegral (fun η =>
      sphericalMonogenicKernel n k ω η * sphereRestrict n P η) = sphereRestrict n Q ω) →
      sphericalMonogenicKernelL2 n k (sphereRestrictCoord n P) = sphereRestrictL2 n Q :=
    fun P Q h => by
      rw [hR]
      refine sphereRestrictL2_eq_of_sphereRestrict_eq (funext fun ω => ?_)
      rw [sphereRestrict_sphericalMonogenicKernelPoly, ← h]
      simp only [sphereRestrictCoord_apply, sphereCoordinates_apply, LinearEquiv.symm_apply_apply]
  have hL : ∀ P : CliffordPolynomial n, L (sphereRestrictCoord n P) =
      sphericalMonogenicProjection n k (sphereRestrictL2 n P) := fun P => rfl
  -- the two sides on the generators `x^r M`, `r ∈ {0, 1}`
  have hgen0 : ∀ j (M : CliffordPolynomial n), M ∈ homogeneousMonogenicSubmodule n j →
      L (sphereRestrictCoord n M) = sphericalMonogenicKernelL2 n k (sphereRestrictCoord n M) := by
    intro j M hM
    rw [hL]
    by_cases hjk : j = k
    · subst hjk
      rw [hRe M M (sphereIntegral_sphericalMonogenicKernel_mul hM hc)]
      exact Submodule.starProjection_eq_self_iff.2 ⟨M, hM, rfl⟩
    · have h0 : ∀ ω, sphereIntegral (fun η => sphericalMonogenicKernel n k ω η *
          sphereRestrict n M η) = sphereRestrict n 0 ω := fun ω => by
        rw [sphereIntegral_sphericalMonogenicKernel_mul_eq_zero_of_ne hjk hM, map_zero]; rfl
      rw [hRe M 0 h0, map_zero]
      exact (Submodule.starProjection_apply_eq_zero_iff _).2
        (Submodule.isOrtho_iff_le.1 (sphericalMonogenicL2_isOrtho hjk) ⟨M, hM, rfl⟩)
  have hgen1 : ∀ j (M : CliffordPolynomial n), M ∈ homogeneousMonogenicSubmodule n j →
      L (sphereRestrictCoord n (polynomialPosition M)) =
        sphericalMonogenicKernelL2 n k (sphereRestrictCoord n (polynomialPosition M)) := by
    intro j M hM
    have h0 : ∀ ω, sphereIntegral (fun η => sphericalMonogenicKernel n k ω η *
        sphereRestrict n (polynomialPosition M) η) = sphereRestrict n 0 ω := fun ω => by
      rw [sphereIntegral_sphericalMonogenicKernel_mul_position_eq_zero hM, map_zero]; rfl
    rw [hL, hRe _ 0 h0, map_zero]
    exact (Submodule.starProjection_apply_eq_zero_iff _).2
      (Submodule.isOrtho_iff_le.1 (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 k j).symm
        ⟨polynomialPosition M, ⟨M, hM, rfl⟩, rfl⟩)
  have hlin : L.toLinearMap ∘ₗ sphereRestrictCoord n =
      (sphericalMonogenicKernelL2 n k).toLinearMap ∘ₗ sphereRestrictCoord n := by
    refine LinearMap.ext_on (span_polynomialPositionPower_homogeneousMonogenic hn) ?_
    rintro _ ⟨j, s, M, hM, rfl⟩
    have hs : s = 2 * (s / 2) + s % 2 := (Nat.div_add_mod s 2).symm
    have hrestr : sphereRestrictCoord n (polynomialPositionPower s M) =
        ((-1 : ℝ) ^ (s / 2)) • sphereRestrictCoord n (polynomialPositionPower (s % 2) M) := by
      rw [← map_smul]
      refine sphereRestrictCoord_eq_of_sphereRestrict_eq ?_
      rw [map_smul]
      conv_lhs => rw [hs]
      exact sphereRestrict_polynomialPositionPower_two_mul_add _ _ M
    simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
    rw [hrestr, map_smul, map_smul]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · rw [h, polynomialPositionPower_zero]
      exact hgen0 j M hM
    · rw [h, show polynomialPositionPower 1 M = polynomialPosition M by
        rw [polynomialPositionPower_succ, polynomialPositionPower_zero]]
      exact hgen1 j M hM
  have hfun : (L : C(unitSphere n, EuclideanCliffordCoordinates n) → CliffordSphereL2 n) =
      sphericalMonogenicKernelL2 n k :=
    denseRange_sphereRestrictCoord.equalizer L.continuous
      (sphericalMonogenicKernelL2 n k).continuous (funext fun P => LinearMap.congr_fun hlin P)
  exact congrFun hfun F

/-! ## `Q(k)` -/

/-- `ω ↦ ω F(ω)` for continuous `F`, in coordinates. -/
def spherePositionCoord (n : ℕ) (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    C(unitSphere n, EuclideanCliffordCoordinates n) where
  toFun ω := euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n)
    (euclideanSpaceEquiv n (ω : EuclideanSpace ℝ (Fin n))) *
      (euclideanCliffordCoordinateEquiv n).symm (F ω))
  continuous_toFun := by
    have hx : Continuous (sphereCoordinates fun ω : unitSphere n =>
        CliffordAlgebra.ι (euclideanQuadraticForm n)
          (euclideanSpaceEquiv n (ω : EuclideanSpace ℝ (Fin n)))) := by
      have h : (fun ω : unitSphere n => CliffordAlgebra.ι (euclideanQuadraticForm n)
          (euclideanSpaceEquiv n (ω : EuclideanSpace ℝ (Fin n)))) =
          sphereRestrict n (polynomialPosition (CliffordPolynomial.ofClifford 1)) := by
        funext ω
        rw [sphereRestrict_polynomialPosition]
        simp [spherePosition, CliffordPolynomial.ofClifford, sphereRestrict_apply,
          cliffordPolynomialRealize_tmul]
      rw [h]
      exact continuous_sphereCoordinates_sphereRestrict _
    have hF : Continuous (sphereCoordinates fun ω =>
        (euclideanCliffordCoordinateEquiv n).symm (F ω)) := by
      have h : sphereCoordinates (fun ω => (euclideanCliffordCoordinateEquiv n).symm (F ω)) = F := by
        funext ω; simp [sphereCoordinates_apply]
      rw [h]; exact F.continuous
    exact continuous_sphereCoordinates_mul hx hF

theorem spherePositionCoord_apply (F : C(unitSphere n, EuclideanCliffordCoordinates n))
    (ω : unitSphere n) :
    spherePositionCoord n F ω = euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (euclideanSpaceEquiv n (ω : EuclideanSpace ℝ (Fin n))) *
          (euclideanCliffordCoordinateEquiv n).symm (F ω)) :=
  rfl

/-- `Ω` on a continuous class: `Ω [F] = [ω F(ω)]`. -/
theorem spherePositionL2_sphereContinuousL2 (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    spherePositionL2 n (sphereContinuousL2 n F) = sphereContinuousL2 n (spherePositionCoord n F) := by
  apply Lp.ext
  filter_upwards [spherePositionL2_ae_eq (sphereContinuousL2 n F), sphereContinuousL2_ae_eq F,
    sphereContinuousL2_ae_eq (spherePositionCoord n F)] with u h₁ h₂ h₃
  rw [h₁, h₂, h₃]
  conv_lhs => rw [← (euclideanCliffordCoordinateEquiv n).apply_symm_apply (F u)]
  rw [← cliffordEuclideanCoord_apply, cliffordMulLeftIsometry_cliffordEuclideanCoord]
  rfl

/-- **The integral representation of `Q(k)`** [DSS92, II.1.7, Theorem 1.7.1, p. 192], for continuous
`F`: `Q(k) F (ω) = −ω ∫ K_k(ω, η) η F(η) dσ(η)`, from `Q(k) = −Ω P(k) Ω`. -/
theorem sphericalMonogenicPositionProjection_sphereContinuousL2 (hn : 0 < n) {k : ℕ}
    (hc : (2 * k + n - 2 : ℝ) ≠ 0) (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    sphericalMonogenicPositionProjection n k (sphereContinuousL2 n F) =
      sphereRestrictL2 n (-polynomialPosition
        (sphericalMonogenicKernelPoly n k (spherePositionCoord n F))) := by
  rw [sphericalMonogenicPositionProjection_eq_neg, spherePositionL2_sphereContinuousL2,
    sphericalMonogenicProjection_sphereContinuousL2 hn hc, spherePositionL2_sphereRestrictL2,
    map_neg]

/-- The polynomial of `sphericalMonogenicPositionProjection_sphereContinuousL2` restricts to
`ω ↦ −ω ∫ K_k(ω, η) η F(η) dσ(η)`. -/
theorem sphereRestrict_neg_polynomialPosition_sphericalMonogenicKernelPoly (k : ℕ)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n)) (ω : unitSphere n) :
    sphereRestrict n (-polynomialPosition
        (sphericalMonogenicKernelPoly n k (spherePositionCoord n F))) ω =
      -(CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (ω : EuclideanSpace ℝ (Fin n))) *
        sphereIntegral (fun η => sphericalMonogenicKernel n k ω η *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n
            (η : EuclideanSpace ℝ (Fin n))) * (euclideanCliffordCoordinateEquiv n).symm (F η)))) := by
  rw [map_neg, Pi.neg_apply, sphereRestrict_polynomialPosition]
  simp only [spherePosition, LinearMap.coe_mk, AddHom.coe_mk]
  rw [sphereRestrict_sphericalMonogenicKernelPoly]
  simp only [spherePositionCoord_apply, LinearEquiv.symm_apply_apply]

/-! ## `P(k)` and `Q(k)` on all of `L²` -/

/-- A class of `L²(S^{n−1}; Cl_{0,n})` read as a Clifford-valued function. -/
def sphereL2Clifford (f : CliffordSphereL2 n) : unitSphere n → EuclideanCliffordAlgebra n :=
  fun η => (cliffordEuclideanCoord n).symm (f η)

theorem sphereCoordinates_sphereL2Clifford (f : CliffordSphereL2 n) :
    sphereCoordinates (sphereL2Clifford f) =
      fun η => (cliffordCoordinatesEuclideanEquiv n).symm (f η) := by
  funext η
  simp [sphereL2Clifford, sphereCoordinates_apply, cliffordEuclideanCoord]

/-- An `L²` class is integrable, the measure being finite. -/
theorem integrable_sphereCoordinates_sphereL2Clifford (f : CliffordSphereL2 n) :
    Integrable (sphereCoordinates (sphereL2Clifford f)) (sphereMeasure n) := by
  rw [sphereCoordinates_sphereL2Clifford]
  exact (cliffordCoordinatesEuclideanEquiv n).symm.toContinuousLinearMap.integrable_comp
    ((Lp.memLp f).integrable one_le_two)

/-- The integral does not see null sets. -/
theorem sphereIntegral_congr_ae {F G : unitSphere n → EuclideanCliffordAlgebra n}
    (h : F =ᵐ[sphereMeasure n] G) : sphereIntegral F = sphereIntegral G := by
  rw [sphereIntegral, sphereIntegral]
  congr 1
  exact integral_congr_ae (h.mono fun η hη => by simp only [sphereCoordinates_apply, hη])

/-- The test function `η ↦ Yᵢ(η) e_t`. -/
def zonalTest (n k : ℕ) (i : Fin (Module.finrank ℝ (sphericalHarmonicLp n k)))
    (t : Finset (Fin n)) : C(unitSphere n, EuclideanCliffordCoordinates n) :=
  ⟨fun η => sphericalHarmonicEval n k η (zonalBasis n k i) • Pi.single t 1,
    (continuous_sphericalHarmonicEval k _).smul continuous_const⟩

/-- **The `i`-th zonal coefficient on `L²`**, `f ↦ ∫ Yᵢ f dσ`: its `t`-th coordinate is the inner
product with `Yᵢ e_t`. -/
def zonalCoeffL2 (n k : ℕ) (i : Fin (Module.finrank ℝ (sphericalHarmonicLp n k))) :
    CliffordSphereL2 n →L[ℝ] EuclideanCliffordCoordinates n :=
  ∑ t, (innerSL ℝ (sphereContinuousL2 n (zonalTest n k i t))).smulRight (Pi.single t (1 : ℝ))

theorem zonalCoeffL2_apply (k : ℕ) (i : Fin (Module.finrank ℝ (sphericalHarmonicLp n k)))
    (f : CliffordSphereL2 n) :
    zonalCoeffL2 n k i f = ∫ η, sphericalHarmonicEval n k η (zonalBasis n k i) •
      sphereCoordinates (sphereL2Clifford f) η ∂sphereMeasure n := by
  have hint := integrable_sphereCoordinates_smul (continuous_sphericalHarmonicEval k
    (zonalBasis n k i)) (integrable_sphereCoordinates_sphereL2Clifford f)
  rw [sphereCoordinates_smul] at hint
  funext s
  have hs := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).integral_comp_comm
    hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [zonalCoeffL2, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Pi.smul_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [sphereContinuousL2_ae_eq (zonalTest n k i s)] with η h
  rw [h]
  simp [zonalTest, sphereL2Clifford, cliffordEuclideanCoord, cliffordCoordinatesEuclideanEquiv,
    PiLp.inner_apply, mul_comm]

/-- On a continuous class the `L²` zonal coefficient is `zonalCoeff`. -/
theorem zonalCoeffL2_sphereContinuousL2 (k : ℕ)
    (i : Fin (Module.finrank ℝ (sphericalHarmonicLp n k)))
    (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    zonalCoeffL2 n k i (sphereContinuousL2 n F) = zonalCoeff n k i F := by
  rw [zonalCoeffL2_apply, sphereCoordinates_sphereL2Clifford]
  simp only [zonalCoeff, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine integral_congr_ae ?_
  filter_upwards [sphereContinuousL2_ae_eq F] with η h
  rw [h, ContinuousLinearEquiv.symm_apply_apply]

/-- **The zonal projection of an `L²` class as a polynomial**: `∑ᵢ Yᵢ ⊗ ∫ Yᵢ f`. -/
def zonalProjectionPolyL2 (n k : ℕ) (f : CliffordSphereL2 n) : CliffordPolynomial n :=
  ∑ i, CliffordPolynomial.tmul ((euclideanCliffordCoordinateEquiv n).symm (zonalCoeffL2 n k i f))
    (zonalBasisPoly n k i)

theorem sphereRestrict_zonalProjectionPolyL2 (k : ℕ) (f : CliffordSphereL2 n) (ω' : unitSphere n) :
    sphereRestrict n (zonalProjectionPolyL2 n k f) ω' =
      sphereIntegral (fun η => zonalKernel n k ω' η • sphereL2Clifford f η) := by
  have hF := integrable_sphereCoordinates_sphereL2Clifford f
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral]
  simp only [zonalProjectionPolyL2, zonalCoeffL2_apply, map_sum, Finset.sum_apply,
    sphereRestrict_apply, cliffordPolynomialRealize_tmul, map_smul, LinearEquiv.apply_symm_apply]
  simp_rw [← integral_smul]
  rw [← integral_finsetSum _ fun i _ => by
    have h := integrable_sphereCoordinates_smul
      (continuous_sphericalHarmonicEval k (zonalBasis n k i)) hF
    rw [sphereCoordinates_smul] at h
    exact h.smul (𝕜 := ℝ) _]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [sphereCoordinates_apply, map_smul]
  rw [zonalKernel_eq_sum (zonalBasis n k) ω' η, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := zonalBasisPoly_spec k i ω'
  rw [scalarSphereRestrict_apply] at h
  rw [smul_smul, ← h]

/-- **The kernel integral of an `L²` class as a polynomial.** -/
def sphericalMonogenicKernelPolyL2 (n k : ℕ) (f : CliffordSphereL2 n) : CliffordPolynomial n :=
  ((2 * k + n - 2 : ℝ))⁻¹ • polynomialAngularShift n (k + n - 2) (zonalProjectionPolyL2 n k f)

/-- **`∫ K_k(ω, η) f(η) dσ(η)` is the restriction of a polynomial**, for every `f ∈ L²`. -/
theorem sphereRestrict_sphericalMonogenicKernelPolyL2 (k : ℕ) (f : CliffordSphereL2 n)
    (ω : unitSphere n) :
    sphereRestrict n (sphericalMonogenicKernelPolyL2 n k f) ω =
      sphereIntegral (fun η => sphericalMonogenicKernel n k ω η * sphereL2Clifford f η) := by
  rw [sphereIntegral_sphericalMonogenicKernel_mul_eq (integrable_sphereCoordinates_sphereL2Clifford f)
    (fun ω' => (sphereRestrict_zonalProjectionPolyL2 k f ω').symm), sphericalMonogenicKernelPolyL2,
    map_smul, Pi.smul_apply]

/-- The integral operator with kernel `K_k` on `L²`, a finite-rank continuous linear map. -/
def sphericalMonogenicKernelOp (n k : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  ∑ i, (LinearMap.toContinuousLinearMap
    ((sphereRestrictL2 n).comp ((((2 * k + n - 2 : ℝ))⁻¹ • polynomialAngularShift n (k + n - 2)).comp
      (((TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ)).flip
        (zonalBasisPoly n k i)).comp
        (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)))).comp (zonalCoeffL2 n k i)

theorem sphericalMonogenicKernelOp_apply (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicKernelOp n k f = sphereRestrictL2 n (sphericalMonogenicKernelPolyL2 n k f) := by
  simp only [sphericalMonogenicKernelOp, sphericalMonogenicKernelPolyL2, zonalProjectionPolyL2,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
    LinearMap.smul_apply, map_sum, map_smul]
  rw [Finset.smul_sum]
  rfl

/-- On continuous classes the operator is `sphericalMonogenicKernelL2`. -/
theorem sphericalMonogenicKernelOp_sphereContinuousL2 (k : ℕ)
    (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    sphericalMonogenicKernelOp n k (sphereContinuousL2 n F) = sphericalMonogenicKernelL2 n k F := by
  rw [sphericalMonogenicKernelOp_apply, sphericalMonogenicKernelL2_apply,
    sphericalMonogenicKernelPolyL2, sphericalMonogenicKernelPoly, zonalProjectionPolyL2,
    zonalProjectionPoly]
  simp_rw [zonalCoeffL2_sphereContinuousL2]

/-- **`P(k)` is the integral operator with kernel `K_k`** on all of `L²(S^{n−1}; Cl_{0,n})`, for
`n ≥ 1` and `2k + n − 2 ≠ 0`: both are continuous and agree on the dense continuous classes
(`sphericalMonogenicProjection_sphereContinuousL2`). -/
theorem sphericalMonogenicProjection_eq_sphericalMonogenicKernelOp (hn : 0 < n) {k : ℕ}
    (hc : (2 * k + n - 2 : ℝ) ≠ 0) :
    sphericalMonogenicProjection n k = sphericalMonogenicKernelOp n k := by
  have h : ((sphericalMonogenicProjection n k : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n) :
      CliffordSphereL2 n → CliffordSphereL2 n) = sphericalMonogenicKernelOp n k :=
    denseRange_sphereContinuousL2.equalizer (sphericalMonogenicProjection n k).continuous
      (sphericalMonogenicKernelOp n k).continuous (funext fun F => by
        simp only [Function.comp_apply]
        rw [sphericalMonogenicProjection_sphereContinuousL2 hn hc,
          sphericalMonogenicKernelOp_sphereContinuousL2, sphericalMonogenicKernelL2_apply])
  exact ContinuousLinearMap.ext fun f => congrFun h f

/-- **The integral representation of `P(k)` on `L²`** [DSS92, II.1.7, Theorem 1.7.1, p. 192]: for
every `f ∈ L²(S^{n−1}; Cl_{0,n})`, `n ≥ 1`, `2k + n − 2 ≠ 0`,
`P(k) f (ω) = ∫ K_k(ω, η) f(η) dσ(η)` for almost every `ω` — and the right side is the restriction
of a polynomial (`sphereRestrict_sphericalMonogenicKernelPolyL2`). -/
theorem sphericalMonogenicProjection_ae_eq (hn : 0 < n) {k : ℕ} (hc : (2 * k + n - 2 : ℝ) ≠ 0)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n k f =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (sphereIntegral fun η => sphericalMonogenicKernel n k ω η * sphereL2Clifford f η) := by
  rw [sphericalMonogenicProjection_eq_sphericalMonogenicKernelOp hn hc,
    sphericalMonogenicKernelOp_apply]
  filter_upwards [sphereRestrictL2_ae_eq (sphericalMonogenicKernelPolyL2 n k f)] with ω h
  rw [h, sphereRestrict_sphericalMonogenicKernelPolyL2]
  rfl

/-- The class `Ω f`, read as a Clifford-valued function, is `η ↦ η f(η)` almost everywhere. -/
theorem sphereL2Clifford_spherePositionL2_ae_eq (f : CliffordSphereL2 n) :
    sphereL2Clifford (spherePositionL2 n f) =ᵐ[sphereMeasure n] fun η =>
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n
        (η : EuclideanSpace ℝ (Fin n))) * sphereL2Clifford f η := by
  filter_upwards [spherePositionL2_ae_eq f] with η h
  rw [sphereL2Clifford, h, sphereL2Clifford, LinearEquiv.symm_apply_eq]
  conv_lhs => rw [← (cliffordEuclideanCoord n).apply_symm_apply (f η)]
  rw [cliffordMulLeftIsometry_cliffordEuclideanCoord]
  rfl

/-- **The integral representation of `Q(k)` on `L²`** [DSS92, II.1.7, Theorem 1.7.1, p. 192]:
`Q(k) f (ω) = −ω ∫ K_k(ω, η) η f(η) dσ(η)` for almost every `ω`, from `Q(k) = −Ω P(k) Ω`. -/
theorem sphericalMonogenicPositionProjection_ae_eq (hn : 0 < n) {k : ℕ}
    (hc : (2 * k + n - 2 : ℝ) ≠ 0) (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n k f =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (-(CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n
        (ω : EuclideanSpace ℝ (Fin n))) * sphereIntegral fun η => sphericalMonogenicKernel n k ω η *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n
            (η : EuclideanSpace ℝ (Fin n))) * sphereL2Clifford f η))) := by
  rw [sphericalMonogenicPositionProjection_eq_neg]
  set g := sphericalMonogenicProjection n k (spherePositionL2 n f)
  filter_upwards [Lp.coeFn_neg (spherePositionL2 n g), spherePositionL2_ae_eq g,
    sphericalMonogenicProjection_ae_eq hn hc (spherePositionL2 n f)] with ω h₁ h₂ h₃
  rw [h₁, Pi.neg_apply, h₂, h₃, cliffordMulLeftIsometry_cliffordEuclideanCoord, ← map_neg,
    coe_spherePointUnitary]
  have hI : (sphereIntegral fun η => sphericalMonogenicKernel n k ω η *
      sphereL2Clifford (spherePositionL2 n f) η) = sphereIntegral fun η =>
        sphericalMonogenicKernel n k ω η * (CliffordAlgebra.ι (euclideanQuadraticForm n)
          (euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n))) * sphereL2Clifford f η) :=
    sphereIntegral_congr_ae (by
      filter_upwards [sphereL2Clifford_spherePositionL2_ae_eq f] with η hη
      rw [hη])
  rw [hI]

end CliffordAnalysis
