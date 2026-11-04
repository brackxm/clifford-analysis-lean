/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.SphericalDirac
public import CliffordAnalysis.Spherical.FunkHecke

/-!
# The reproducing kernel of the spherical monogenics

The zonal kernel `Z_k` reproduces the degree-`k` spherical harmonics (`Spherical/Zonal.lean`).
On `H_k = M_k ⊕ x M_{k−1}` the spherical Dirac operator `Γ` is `−k` on `M_k` and `k + n − 2` on
`x M_{k−1}`, so `P(k) = ((k + n − 2) − Γ)/(2k + n − 2)` projects `H_k` onto `M_k`
[DSS92, II.1.3, Corollary 1.3.3, p. 164]. Applying it to `Z_k(·, η)` gives the Clifford-valued
reproducing kernel of the spherical monogenics:

  `K_k(ω, η) = ((k + n − 2) − Γ_ω) Z_k(ω, η) / (2k + n − 2)`

(`sphericalMonogenicKernel`), `Γ` acting on a harmonic polynomial extending `Z_k(·, η)`
(`zonalPolynomial`); by `Spherical/SphericalDirac.lean` the result depends only on its
restriction (`sphereRestrict_smul_sub_polynomialAngular_eq`).

## Main results

* `sphereIntegral_zonalKernel_smul_sphereRestrict` — `Z_k` reproduces Clifford-valued spherical
  harmonics: `∫ Z_k(ω, η) H(η) dσ(η) = H(ω)` for `H` homogeneous harmonic of degree `k`.
* `polynomialRightMul_polynomialAngular` — `Γ` is right Clifford-linear.
* `sphericalMonogenicKernel_eq_sum` — in an orthonormal basis `Yᵢ` of `H_k`,
  `K_k(ω, η) = ∑ᵢ Yᵢ(η) ((k + n − 2) − Γ) Yᵢ(ω) / (2k + n − 2)`.
* `sphereIntegral_sphericalMonogenicKernel_mul_eq` — the kernel integral through the zonal
  projection: for `F` integrable and `G` a polynomial restricting to `∫ Z_k(·, η) F(η) dσ(η)`,
  `∫ K_k(ω, η) F(η) dσ(η) = ((k + n − 2) − Γ) G (ω) / (2k + n − 2)`. Route: by the expansion of
  `K_k` (`sphericalMonogenicKernel_eq_sum`), the integral is `((k + n − 2) − Γ)` applied to
  `H = ∑ᵢ Yᵢ ∫ Yᵢ F`, and `H|_S = G|_S`.
* `sphereIntegral_sphericalMonogenicKernel_mul` — **the reproducing property**: for `M`
  homogeneous monogenic of degree `k` and `2k + n − 2 ≠ 0`,
  `∫ K_k(ω, η) M(η) dσ(η) = M(ω)`, the Clifford product with the kernel on the left: the zonal
  projection of `M` is `M`, and `((k + n − 2) − Γ) M = (2k + n − 2) M`.
* `polynomialAngularShift_mem_homogeneousMonogenic`, `exists_sphericalMonogenicKernel_eq` —
  `(k + n − 2) − Γ` maps `H_k` into `M_k`, so `K_k(·, η)` is a spherical monogenic of degree `k`.
* `cliffordPolynomialRealize_polynomialAngular_ofMvPolynomial_aeval` — `Γ Q(⟨x, v⟩) =
  −Q'(⟨x, v⟩) (x v + ⟨x, v⟩)`, with `x v + ⟨x, v⟩ = x ∧ v`.
* `sphericalMonogenicKernel_eq`, `sphericalMonogenicKernel_succ_eq`, `sphericalMonogenicKernel_zero_eq`
  — **the closed form**, `n ≥ 3`, `μ = (n − 2)/2`, `t = ⟨ω, η⟩`:
  `K_{k+1}(ω, η) = ((k + n − 1)/(n − 2) C_{k+1}^μ(t) + C_k^{μ+1}(t) (ω η + t)) / σ(S^{n−1})` and
  `K_0 = 1/σ(S^{n−1})`. By the choice-independence, `Γ` may act on the non-homogeneous extension
  `A C_k^μ(⟨x, η⟩)` of `Z_k(·, η)` (the addition theorem), where it is a one-variable computation.
* `sphericalMonogenicKernel_self` — **the diagonal**, `n ≥ 3`: `K_k(ω, ω) = dim_ℝ M_k / (2ⁿ σ(S^{n−1}))`,
  the closed form checked against the dimension formula `dim_ℝ M_k = 2ⁿ C(n + k − 2, k)`.

## Hypotheses

`2k + n − 2 ≠ 0` for the reproducing property, which excludes only `k = 0, n = 2` (where
`P(0) = (0 − Γ)/0` is undefined, though `M_0 = H_0`) and `k = 1, n = 0`; `0 < n` for the
membership in `M_k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- The coordinate polynomials of a homogeneous Clifford polynomial are homogeneous of the same
degree. -/
theorem isHomogeneous_cliffordPolynomialCoordinate {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (s : Finset (Fin n)) :
    (cliffordPolynomialCoordinate n P s).IsHomogeneous k := by
  obtain ⟨t, rfl⟩ : ∃ t, homogeneousCliffordInclusion n k t = P := hP
  induction t using TensorProduct.inductionOn with
  | tmul a p =>
    rw [homogeneousCliffordInclusion_tmul, cliffordPolynomialCoordinate_tmul]
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).1
      (Submodule.smul_mem _ _ ((MvPolynomial.mem_homogeneousSubmodule _ _).2 p.2))
  | add s t hs ht =>
    rw [map_add, map_add, Pi.add_apply]
    exact hs.add ht

/-- Restriction to the sphere, read in coordinates, restricts the coordinate polynomials. -/
theorem euclideanCliffordCoordinateEquiv_sphereRestrict (P : CliffordPolynomial n)
    (η : unitSphere n) (s : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (sphereRestrict n P η) s =
      scalarSphereRestrict n (cliffordPolynomialCoordinate n P s) η := by
  rw [sphereRestrict_apply, euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize]
  rfl

/-- **The zonal kernel reproduces Clifford-valued spherical harmonics**: for `H` homogeneous
harmonic of degree `k`, `∫ Z_k(ω, η) H(η) dσ(η) = H(ω)`, coordinatewise from the real case. -/
theorem sphereIntegral_zonalKernel_smul_sphereRestrict {k : ℕ} {H : CliffordPolynomial n}
    (hH : H ∈ homogeneousHarmonicSubmodule n k) (ω : unitSphere n) :
    sphereIntegral (fun η => zonalKernel n k ω η • sphereRestrict n H η) = sphereRestrict n H ω := by
  obtain ⟨hHh, hHΔ⟩ := (mem_homogeneousHarmonicSubmodule H).1 hH
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral]
  funext s
  have hmem : scalarSphereRestrict n (cliffordPolynomialCoordinate n H s) ∈
      sphericalHarmonicSubmodule n k :=
    ⟨_, (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate hHh s,
      PolynomialHarmonic.scalarHarmonic_cliffordPolynomialCoordinate hHΔ s⟩, rfl⟩
  have hint : Integrable (sphereCoordinates
      (fun η => zonalKernel n k ω η • sphereRestrict n H η)) (sphereMeasure n) := by
    refine integrable_sphereCoordinates ?_
    have h : sphereCoordinates (fun η => zonalKernel n k ω η • sphereRestrict n H η) =
        fun η => zonalKernel n k ω η • sphereCoordinates (sphereRestrict n H) η := by
      funext η; simp [sphereCoordinates_apply]
    rw [h]
    exact (continuous_sphericalHarmonicEval k (zonalHarmonic n k ω)).smul
      (continuous_sphereCoordinates_sphereRestrict H)
  have hs := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).integral_comp_comm
    hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [sphereCoordinates_apply, map_smul, Pi.smul_apply, smul_eq_mul,
    euclideanCliffordCoordinateEquiv_sphereRestrict]
  exact integral_zonalKernel_mul_of_mem hmem ω

/-- Right multiplication commutes with the coordinate multiplications. -/
theorem polynomialRightMul_polynomialCoordinateMultiplication (i : Fin n)
    (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialCoordinateMultiplication i f) =
      polynomialCoordinateMultiplication i (polynomialRightMul a f) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p => rfl
  | add f g hf hg => simp only [map_add, hf, hg]

/-- Right multiplication commutes with `X`. -/
theorem polynomialRightMul_polynomialPosition (a : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialPosition f) = polynomialPosition (polynomialRightMul a f) := by
  rw [polynomialPosition_eq_sum, polynomialPosition_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialRightMul_smul, polynomialRightMul_polynomialCoordinateMultiplication]

/-- Right multiplication commutes with the Euler operator. -/
theorem polynomialRightMul_polynomialEuler (a : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialEuler f) = polynomialEuler (polynomialRightMul a f) := by
  rw [polynomialEuler_eq_sum, polynomialEuler_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialRightMul_polynomialCoordinateMultiplication,
    polynomialRightMul_polynomialPartialDerivative]

/-- **`Γ` is right Clifford-linear**: it commutes with right multiplication by a constant. -/
theorem polynomialRightMul_polynomialAngular (a : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialAngular f) = polynomialAngular (polynomialRightMul a f) := by
  rw [polynomialAngular, polynomialAngular, map_sub, map_neg, polynomialRightMul_polynomialPosition,
    polynomialRightMul_polynomialDirac, polynomialRightMul_polynomialEuler]

/-! ### The Clifford-valued integral of a finite sum -/

/-- The integral of a finite sum of integrable Clifford-valued functions is the sum of the
integrals. -/
theorem sphereIntegral_finset_sum {ι : Type*} (t : Finset ι)
    {F : ι → unitSphere n → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ t, Integrable (sphereCoordinates (F i)) (sphereMeasure n)) :
    sphereIntegral (fun η => ∑ i ∈ t, F i η) = ∑ i ∈ t, sphereIntegral (F i) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, map_sum]
  have h : sphereCoordinates (fun η => ∑ i ∈ t, F i η) = fun η => ∑ i ∈ t, sphereCoordinates (F i) η := by
    funext η; simp [sphereCoordinates_apply]
  rw [h, integral_finsetSum _ hF]
  exact Finset.sum_congr rfl fun i _ => (euclideanCliffordCoordinateEquiv_sphereIntegral _).symm

/-- A continuous real function times a Clifford restriction has continuous coordinates. -/
theorem continuous_sphereCoordinates_smul_sphereRestrict {g : unitSphere n → ℝ} (hg : Continuous g)
    (P : CliffordPolynomial n) :
    Continuous (sphereCoordinates fun η => g η • sphereRestrict n P η) := by
  have h : sphereCoordinates (fun η => g η • sphereRestrict n P η) =
      fun η => g η • sphereCoordinates (sphereRestrict n P) η := by
    funext η; simp [sphereCoordinates_apply]
  rw [h]
  exact hg.smul (continuous_sphereCoordinates_sphereRestrict P)

/-! ### The kernel -/

/-- **A polynomial for the zonal harmonic**: a homogeneous harmonic polynomial of degree `k` whose
restriction to the sphere is `Z_k(·, η)`. -/
def zonalPolynomial (n k : ℕ) (η : unitSphere n) : MvPolynomial (Fin n) ℝ :=
  (exists_sphericalHarmonicEval_eq k (zonalHarmonic n k η)).choose

/-- The zonal polynomial is homogeneous harmonic of degree `k`. -/
theorem zonalPolynomial_mem (k : ℕ) (η : unitSphere n) :
    zonalPolynomial n k η ∈ scalarHarmonicSubmodule n k :=
  (exists_sphericalHarmonicEval_eq k (zonalHarmonic n k η)).choose_spec.1

/-- The zonal polynomial restricts to `Z_k(·, η)`. -/
theorem scalarSphereRestrict_zonalPolynomial (k : ℕ) (η ω : unitSphere n) :
    scalarSphereRestrict n (zonalPolynomial n k η) ω = zonalKernel n k ω η := by
  have h := (exists_sphericalHarmonicEval_eq k (zonalHarmonic n k η)).choose_spec.2 ω
  rw [zonalKernel_comm]
  exact h.symm

/-- `(c − Γ) P` restricted to the sphere depends only on `P|_S`. -/
theorem sphereRestrict_smul_sub_polynomialAngular_eq {P Q : CliffordPolynomial n}
    (h : sphereRestrict n P = sphereRestrict n Q) (c : ℝ) :
    sphereRestrict n (c • P - polynomialAngular P) = sphereRestrict n (c • Q - polynomialAngular Q) := by
  rw [map_sub, map_sub, map_smul, map_smul, h, sphereRestrict_polynomialAngular_eq_of_sphereRestrict_eq h]

/-- **The reproducing kernel of the spherical monogenics of degree `k`**:
`K_k(ω, η) = ((k + n − 2) − Γ_ω) Z_k(ω, η) / (2k + n − 2)`, `Γ` acting on the harmonic polynomial
`zonalPolynomial n k η` extending `Z_k(·, η)`; by
`sphereRestrict_smul_sub_polynomialAngular_eq`, any other extension gives the same kernel. -/
def sphericalMonogenicKernel (n k : ℕ) (ω η : unitSphere n) : EuclideanCliffordAlgebra n :=
  ((2 * k + n - 2 : ℝ))⁻¹ • sphereRestrict n
    (((k + n - 2 : ℝ)) • CliffordPolynomial.ofMvPolynomial (zonalPolynomial n k η) -
      polynomialAngular (CliffordPolynomial.ofMvPolynomial (zonalPolynomial n k η))) ω

/-- A constant on the left times a continuous function has continuous coordinates. -/
theorem continuous_sphereCoordinates_mul_left (a : EuclideanCliffordAlgebra n)
    {F : unitSphere n → EuclideanCliffordAlgebra n} (hF : Continuous (sphereCoordinates F)) :
    Continuous (sphereCoordinates fun η => a * F η) := by
  have h : sphereCoordinates (fun η => a * F η) =
      fun η => cliffordCoordinateMap (LinearMap.mulLeft ℝ a) (sphereCoordinates F η) := by
    funext η; simp [sphereCoordinates_apply, cliffordCoordinateMap_apply]
  rw [h]
  exact (cliffordCoordinateMap (LinearMap.mulLeft ℝ a)).continuous.comp hF

/-- `c − Γ` as a real-linear map on Clifford polynomials. -/
def polynomialAngularShift (n : ℕ) (c : ℝ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  c • LinearMap.id - polynomialAngularLinearMap

/-- Value of `c − Γ`. -/
theorem polynomialAngularShift_apply (c : ℝ) (P : CliffordPolynomial n) :
    polynomialAngularShift n c P = c • P - polynomialAngular P := by
  simp [polynomialAngularShift, polynomialAngularLinearMap_apply]

/-- `c − Γ` commutes with right multiplication. -/
theorem polynomialAngularShift_polynomialRightMul (c : ℝ) (a : EuclideanCliffordAlgebra n)
    (P : CliffordPolynomial n) :
    polynomialAngularShift n c (polynomialRightMul a P) =
      polynomialRightMul a (polynomialAngularShift n c P) := by
  rw [polynomialAngularShift_apply, polynomialAngularShift_apply, map_sub, map_smul,
    polynomialRightMul_polynomialAngular]

/-- The coordinates of a real multiple. -/
theorem sphereCoordinates_smul (g : unitSphere n → ℝ)
    (F : unitSphere n → EuclideanCliffordAlgebra n) :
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

/-- **The expansion of `K_k` in an orthonormal basis**: for an orthonormal basis `bᵢ` of `H_k`
whose restrictions `Yᵢ` are those of polynomials `Pᵢ`,
`K_k(ω, η) = (2k + n − 2)⁻¹ ∑ᵢ Yᵢ(η) ((k + n − 2) − Γ) Pᵢ (ω)`, by the choice-independence
(`sphereRestrict_smul_sub_polynomialAngular_eq`) applied to `Z_k(·, η) = ∑ᵢ Yᵢ(η) Yᵢ`. -/
theorem sphericalMonogenicKernel_eq_sum {k : ℕ} {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (sphericalHarmonicLp n k)) {P : ι → CliffordPolynomial n}
    (hPY : ∀ i η, sphereRestrict n (P i) η = algebraMap ℝ _ (sphericalHarmonicEval n k η (b i)))
    (ω η : unitSphere n) :
    sphericalMonogenicKernel n k ω η = ((2 * k + n - 2 : ℝ))⁻¹ •
      ∑ i, sphericalHarmonicEval n k η (b i) •
        sphereRestrict n (polynomialAngularShift n (k + n - 2) (P i)) ω := by
  have hA : sphereRestrict n (CliffordPolynomial.ofMvPolynomial (zonalPolynomial n k η)) =
      sphereRestrict n (∑ i, sphericalHarmonicEval n k η (b i) • P i) := by
    funext ω'
    rw [sphereRestrict_ofMvPolynomial, scalarSphereRestrict_zonalPolynomial, map_sum,
      Finset.sum_apply, zonalKernel_eq_sum b ω' η, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Pi.smul_apply, hPY, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
  have h := sphereRestrict_smul_sub_polynomialAngular_eq hA (k + n - 2 : ℝ)
  rw [← polynomialAngularShift_apply, ← polynomialAngularShift_apply] at h
  rw [sphericalMonogenicKernel, ← polynomialAngularShift_apply, h, map_sum, map_sum,
    Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply]

/-- **The kernel integral through the zonal projection**: for `F` with integrable coordinates and
`G` a polynomial restricting to `∫ Z_k(·, η) F(η) dσ(η)`,
`∫ K_k(ω, η) F(η) dσ(η) = ((k + n − 2) − Γ) G (ω) / (2k + n − 2)`. -/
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
      c⁻¹ • ∑ i, Y i η • sphereRestrict n (polynomialAngularShift n a (P i)) ω :=
    sphericalMonogenicKernel_eq_sum b hPY ω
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
      sphereIntegral_finset_sum _ fun i _ =>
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
    rw [← sphereIntegral_finset_sum (F := fun i η => (Y i η' * Y i η) • F η) _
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

/-- **The reproducing property of `K_k`** [DSS92, II.1.3, pp. 164–165], the kernel of `P(k)`: for
`M` homogeneous monogenic of degree `k` and `2k + n − 2 ≠ 0`, `∫ K_k(ω, η) M(η) dσ(η) = M(ω)`. -/
theorem sphereIntegral_sphericalMonogenicKernel_mul {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hc : (2 * k + n - 2 : ℝ) ≠ 0)
    (ω : unitSphere n) :
    sphereIntegral (fun η => sphericalMonogenicKernel n k ω η * sphereRestrict n M η) =
      sphereRestrict n M ω := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  rw [sphereIntegral_sphericalMonogenicKernel_mul_eq
    (integrable_sphereCoordinates (continuous_sphereCoordinates_sphereRestrict M))
    (sphereIntegral_zonalKernel_smul_sphereRestrict
      ((mem_homogeneousHarmonicSubmodule M).2 ⟨hMh, hMm.polynomialHarmonic⟩)),
    polynomialAngularShift_apply, polynomialAngular_of_homogeneous_monogenic hMh hMm,
    show ((k + n - 2 : ℝ)) • M - -(k : ℝ) • M = (2 * k + n - 2 : ℝ) • M by module, map_smul,
    Pi.smul_apply, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **`(k + n − 2) − Γ` maps `H_k` into `M_k`**: for `h = A + x B`, `A ∈ M_k`, `B ∈ M_{k−1}`, it is
`(2k + n − 2) A` — the projection formula `P(k) = ((k + n − 2) − Γ)/(2k + n − 2)` on `H_k`
[DSS92, II.1.3, Corollary 1.3.3, p. 164]. -/
theorem polynomialAngularShift_mem_homogeneousMonogenic (hn : 0 < n) {k : ℕ}
    {h : CliffordPolynomial n} (hh : h ∈ homogeneousHarmonicSubmodule n k) :
    polynomialAngularShift n ((k + n - 2 : ℝ)) h ∈ homogeneousMonogenicSubmodule n k := by
  rw [polynomialAngularShift_apply]
  cases k with
  | zero =>
    have hm := mem_homogeneousMonogenic_of_mem_homogeneousHarmonic_zero hh
    obtain ⟨hm₁, hm₂⟩ := (mem_homogeneousMonogenicSubmodule h).1 hm
    rw [polynomialAngular_of_homogeneous_monogenic hm₁ hm₂]
    have hlin : ((((0 : ℕ) : ℝ) + n - 2 : ℝ)) • h - -(((0 : ℕ) : ℝ)) • h = ((n : ℝ) - 2) • h := by
      module
    rw [hlin]
    exact Submodule.smul_mem _ _ hm
  | succ k =>
    obtain ⟨A, hA, B, hB, rfl⟩ := exists_homogeneousMonogenic_add_polynomialPosition hn hh
    obtain ⟨hA₁, hA₂⟩ := (mem_homogeneousMonogenicSubmodule A).1 hA
    obtain ⟨hB₁, hB₂⟩ := (mem_homogeneousMonogenicSubmodule B).1 hB
    have hΓB := polynomialAngular_polynomialPositionPower_odd hB₁ hB₂ 0
    change polynomialAngular (polynomialPosition B) = _ • polynomialPosition B at hΓB
    rw [← polynomialAngularLinearMap_apply, map_add, polynomialAngularLinearMap_apply,
      polynomialAngularLinearMap_apply, polynomialAngular_of_homogeneous_monogenic hA₁ hA₂, hΓB]
    have hlin : (((k + 1 : ℕ) : ℝ) + n - 2) • (A + polynomialPosition B) -
        (-(((k + 1 : ℕ) : ℝ)) • A + (((k : ℝ) + n) - 1) • polynomialPosition B) =
        ((2 * k + n : ℝ)) • A := by
      push_cast
      module
    rw [hlin]
    exact Submodule.smul_mem _ _ hA

/-- **The kernel is a spherical monogenic in its first variable**: for `0 < n`, `K_k(·, η)` is the
restriction of a homogeneous monogenic polynomial of degree `k`. -/
theorem exists_sphericalMonogenicKernel_eq (hn : 0 < n) (k : ℕ) (η : unitSphere n) :
    ∃ M ∈ homogeneousMonogenicSubmodule n k, ∀ ω, sphericalMonogenicKernel n k ω η = sphereRestrict n M ω := by
  have hP : CliffordPolynomial.ofMvPolynomial (zonalPolynomial n k η) ∈ homogeneousHarmonicSubmodule n k := by
    obtain ⟨h₁, h₂⟩ := (mem_scalarHarmonicSubmodule _).1 (zonalPolynomial_mem k η)
    exact (mem_homogeneousHarmonicSubmodule _).2 ⟨CliffordPolynomial.ofMvPolynomial_mem_homogeneous h₁,
      (polynomialHarmonic_ofMvPolynomial_iff _).2 h₂⟩
  refine ⟨((2 * k + n - 2 : ℝ))⁻¹ • polynomialAngularShift n ((k + n - 2 : ℝ))
      (CliffordPolynomial.ofMvPolynomial (zonalPolynomial n k η)),
    Submodule.smul_mem _ _ (polynomialAngularShift_mem_homogeneousMonogenic hn hP), fun ω => ?_⟩
  rw [map_smul, Pi.smul_apply, sphericalMonogenicKernel, polynomialAngularShift_apply]

/-! ### `Γ` on functions of `⟨x, v⟩` -/

/-- The linear form `⟨x, v⟩ = ∑ⱼ vⱼ xⱼ` as a polynomial. -/
def linearFormPolynomial (v : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ j, MvPolynomial.C (v j) * MvPolynomial.X j

/-- Value of the linear form. -/
theorem eval_linearFormPolynomial (v x : Fin n → ℝ) :
    MvPolynomial.eval x (linearFormPolynomial v) = ∑ j, v j * x j := by
  simp [linearFormPolynomial]

/-- `∂ᵢ ⟨x, v⟩ = vᵢ`. -/
theorem pderiv_linearFormPolynomial (v : Fin n → ℝ) (i : Fin n) :
    MvPolynomial.pderiv i (linearFormPolynomial v) = MvPolynomial.C (v i) := by
  classical
  simp [linearFormPolynomial, map_sum, MvPolynomial.pderiv_X, Pi.single_apply]

/-- The chain rule, `∂ᵢ Q(⟨x, v⟩) = vᵢ Q'(⟨x, v⟩)`. -/
theorem pderiv_aeval_linearFormPolynomial (v : Fin n → ℝ) (Q : Polynomial ℝ) (i : Fin n) :
    MvPolynomial.pderiv i (Polynomial.aeval (linearFormPolynomial v) Q) =
      MvPolynomial.C (v i) * Polynomial.aeval (linearFormPolynomial v) (Polynomial.derivative Q) := by
  rw [Derivation.map_aeval, pderiv_linearFormPolynomial, smul_eq_mul, mul_comm]

/-- `D Q(⟨x, v⟩) = v Q'(⟨x, v⟩)`. -/
theorem polynomialDirac_ofMvPolynomial_aeval (v : Fin n → ℝ) (Q : Polynomial ℝ) :
    polynomialDirac (CliffordPolynomial.ofMvPolynomial (Polynomial.aeval (linearFormPolynomial v) Q)) =
      CliffordPolynomial.tmul (CliffordAlgebra.ι (euclideanQuadraticForm n) v)
        (Polynomial.aeval (linearFormPolynomial v) (Polynomial.derivative Q)) := by
  rw [polynomialDirac_eq_sum, ι_eq_sum_smul_generator v, CliffordPolynomial.tmul, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CliffordPolynomial.ofMvPolynomial, polynomialPartialDerivative_tmul,
    pderiv_aeval_linearFormPolynomial, MvPolynomial.C_mul', CliffordPolynomial.tmul,
    TensorProduct.tmul_smul, smul_comm, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    TensorProduct.smul_tmul']

/-- Evaluating `Q(p)` at `x` is evaluating `Q` at `p(x)`. -/
theorem eval_aeval_mvPolynomial (x : Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ) (Q : Polynomial ℝ) :
    MvPolynomial.eval x (Polynomial.aeval p Q) = Q.eval (MvPolynomial.eval x p) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k a => simp

/-- **`Γ Q(⟨x, v⟩) = −Q'(⟨x, v⟩) (x v + ⟨x, v⟩)`**, pointwise: `Γ = −X D − E` with
`D Q(⟨x, v⟩) = v Q'` and `E Q(⟨x, v⟩) = ⟨x, v⟩ Q'`. -/
theorem cliffordPolynomialRealize_polynomialAngular_ofMvPolynomial_aeval (v : Fin n → ℝ)
    (Q : Polynomial ℝ) (x : Fin n → ℝ) :
    cliffordPolynomialRealize n
        (polynomialAngular (CliffordPolynomial.ofMvPolynomial
          (Polynomial.aeval (linearFormPolynomial v) Q))) x =
      -((Polynomial.derivative Q).eval (∑ j, v j * x j)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) v +
          algebraMap ℝ (EuclideanCliffordAlgebra n) (∑ j, v j * x j)) := by
  set q := Polynomial.aeval (linearFormPolynomial v) (Polynomial.derivative Q)
  have hq : MvPolynomial.eval x q = (Polynomial.derivative Q).eval (∑ j, v j * x j) := by
    rw [eval_aeval_mvPolynomial, eval_linearFormPolynomial]
  have hX : cliffordPolynomialRealize n (polynomialPosition (CliffordPolynomial.tmul
      (CliffordAlgebra.ι (euclideanQuadraticForm n) v) q)) x =
      MvPolynomial.eval x q • (CliffordAlgebra.ι (euclideanQuadraticForm n) x *
        CliffordAlgebra.ι (euclideanQuadraticForm n) v) := by
    rw [polynomialPosition_tmul, map_sum, Finset.sum_apply, ι_eq_sum_smul_generator x,
      Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cliffordPolynomialRealize_tmul, MvPolynomial.eval_mul, MvPolynomial.eval_X, mul_smul,
      smul_mul_assoc, euclideanCliffordGenerator, smul_comm]
  have hE : cliffordPolynomialRealize n (polynomialEuler (CliffordPolynomial.ofMvPolynomial
      (Polynomial.aeval (linearFormPolynomial v) Q))) x =
      ((∑ j, v j * x j) * MvPolynomial.eval x q) • 1 := by
    rw [polynomialEuler_eq_sum, map_sum, Finset.sum_apply, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [CliffordPolynomial.ofMvPolynomial, polynomialPartialDerivative_tmul,
      polynomialCoordinateMultiplication_tmul, cliffordPolynomialRealize_tmul,
      pderiv_aeval_linearFormPolynomial]
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    ring_nf
    rfl
  rw [polynomialAngular, map_sub, map_neg, Pi.sub_apply, Pi.neg_apply,
    polynomialDirac_ofMvPolynomial_aeval, hX, hE, hq, Algebra.algebraMap_eq_smul_one, smul_add,
    smul_smul]
  module

/-! ### The closed form -/

/-- `⟨ω, η⟩` in coordinates. -/
theorem inner_unitSphere_eq_sum (ω η : unitSphere n) :
    inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η =
      ∑ j, euclideanSpaceEquiv n η j * euclideanSpaceEquiv n ω j := by
  simp [PiLp.inner_apply, euclideanSpaceEquiv]

/-- **The kernel of the spherical monogenics in closed form**, `n ≥ 3`, `μ = (n − 2)/2`,
`t = ⟨ω, η⟩`: `K_k(ω, η) = ((k + n − 2) C_k^μ(t) + C_k^μ'(t) (ω η + t)) / ((n − 2) σ(S^{n−1}))`, the
vectors `ω`, `η` multiplied in `Cl_{0,n}`, so that `ω η + t = ω ∧ η`. -/
theorem sphericalMonogenicKernel_eq (hn : 3 ≤ n) (k : ℕ) (ω η : unitSphere n) :
    sphericalMonogenicKernel n k ω η =
      (((n : ℝ) - 2) * (sphereMeasure n).real Set.univ)⁻¹ •
        ((((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) • (1 : EuclideanCliffordAlgebra n) +
          (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
                CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) +
              algebraMap ℝ _ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))) := by
  set C := gegenbauerPolynomial (((n : ℝ) - 2) / 2) k
  set σ := (sphereMeasure n).real Set.univ
  set v := euclideanSpaceEquiv n η
  set A : ℝ := (2 * k + n - 2) / ((n - 2) * σ)
  set P' := A • CliffordPolynomial.ofMvPolynomial (Polynomial.aeval (linearFormPolynomial v) C)
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  have hc : (2 * k + n - 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hres : sphereRestrict n (CliffordPolynomial.ofMvPolynomial (zonalPolynomial n k η)) =
      sphereRestrict n P' := by
    funext ω'
    rw [sphereRestrict_ofMvPolynomial, scalarSphereRestrict_zonalPolynomial,
      zonalKernel_eq_gegenbauerPolynomial hn, map_smul, Pi.smul_apply, sphereRestrict_apply,
      CliffordPolynomial.ofMvPolynomial, cliffordPolynomialRealize_tmul, eval_aeval_mvPolynomial,
      eval_linearFormPolynomial, ← inner_unitSphere_eq_sum, Algebra.algebraMap_eq_smul_one, smul_smul]
  have h := sphereRestrict_smul_sub_polynomialAngular_eq hres ((k + n - 2 : ℝ))
  rw [sphericalMonogenicKernel, h]
  rw [show polynomialAngular P' = A • polynomialAngular (CliffordPolynomial.ofMvPolynomial
      (Polynomial.aeval (linearFormPolynomial v) C)) by
    rw [← polynomialAngularLinearMap_apply, map_smul, polynomialAngularLinearMap_apply]]
  rw [map_sub, map_smul, map_smul, map_smul, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
    Pi.smul_apply, sphereRestrict_apply, sphereRestrict_apply,
    cliffordPolynomialRealize_polynomialAngular_ofMvPolynomial_aeval, CliffordPolynomial.ofMvPolynomial,
    cliffordPolynomialRealize_tmul, eval_aeval_mvPolynomial, eval_linearFormPolynomial,
    ← inner_unitSphere_eq_sum]
  have hA : ((2 * k + n - 2 : ℝ))⁻¹ * A = (((n : ℝ) - 2) * σ)⁻¹ := by
    simp only [A]
    field_simp
  rw [← hA]
  module

/-- **The kernel through `C_{k+1}^μ` and `C_k^{μ+1}`**, `n ≥ 3`, `μ = (n − 2)/2`:
`K_{k+1}(ω, η) = ((k + n − 1)/(n − 2) C_{k+1}^μ(t) + C_k^{μ+1}(t) (ω η + t)) / σ(S^{n−1})`,
from `(C_{k+1}^μ)' = 2μ C_k^{μ+1}`. -/
theorem sphericalMonogenicKernel_succ_eq (hn : 3 ≤ n) (k : ℕ) (ω η : unitSphere n) :
    sphericalMonogenicKernel n (k + 1) ω η =
      ((sphereMeasure n).real Set.univ)⁻¹ •
        ((((k : ℝ) + n - 1) / (n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) • (1 : EuclideanCliffordAlgebra n) +
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
                CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) +
              algebraMap ℝ _ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η))) := by
  have hn2 : ((n : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hσ : (sphereMeasure n).real Set.univ ≠ 0 :=
    (sphereMeasure_real_univ_pos (by omega)).ne'
  rw [sphericalMonogenicKernel_eq hn, derivative_gegenbauerPolynomial, Polynomial.eval_mul,
    Polynomial.eval_C]
  generalize CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) +
    algebraMap ℝ _ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) = X
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1
    push_cast
    field_simp
    ring
  · congr 1
    field_simp

/-- **The kernel of `M_0`**, `n ≥ 3`: `K_0 = 1/σ(S^{n−1})`, the constants. -/
theorem sphericalMonogenicKernel_zero_eq (hn : 3 ≤ n) (ω η : unitSphere n) :
    sphericalMonogenicKernel n 0 ω η = ((sphereMeasure n).real Set.univ)⁻¹ • 1 := by
  have hn2 : ((n : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [sphericalMonogenicKernel_eq hn]
  simp only [gegenbauerPolynomial_zero, Polynomial.derivative_one, Polynomial.eval_zero,
    Polynomial.eval_one, zero_smul, add_zero, Nat.cast_zero, zero_add, mul_one, mul_inv, smul_smul]
  congr 1
  field_simp

/-- **The diagonal of the kernel is the dimension**, `n ≥ 3`:
`K_k(ω, ω) = dim_ℝ M_k / (2ⁿ σ(S^{n−1}))`, the monogenic analogue of
`Z_k(ω, ω) = dim H_k / σ(S^{n−1})` — a check of the closed form against the dimension formula
`dim_ℝ M_k = 2ⁿ C(n + k − 2, k)`. -/
theorem sphericalMonogenicKernel_self (hn : 3 ≤ n) (k : ℕ) (ω : unitSphere n) :
    sphericalMonogenicKernel n k ω ω =
      ((Module.finrank ℝ (homogeneousMonogenicSubmodule n k) : ℝ) /
        (2 ^ n * (sphereMeasure n).real Set.univ)) • 1 := by
  have hσ : (sphereMeasure n).real Set.univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [finrank_homogeneousMonogenic_closedForm (by omega)]
  cases k with
  | zero =>
    rw [sphericalMonogenicKernel_zero_eq hn]
    congr 1
    simp only [Nat.choose_zero_right, Nat.cast_pow, Nat.cast_ofNat,
      mul_one]
    field_simp
  | succ k =>
    have hinner : inner ℝ (ω : EuclideanSpace ℝ (Fin n)) ω = 1 := by
      rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 ω.2, one_pow]
    have hωω : CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) +
        algebraMap ℝ _ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) ω) = 0 := by
      have hs : ∑ i, euclideanSpaceEquiv n ω i ^ 2 = 1 := sum_sq_of_mem_unitSphere ω.2
      rw [ι_mul_ι_self_of_unit hs, hinner, map_one, neg_add_cancel]
    rw [sphericalMonogenicKernel_succ_eq hn, hωω, smul_zero, add_zero, smul_smul, hinner,
      gegenbauerPolynomial_eval_one]
    congr 1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : (m : ℝ) ≠ 0 := by
      have : 1 ≤ m := by omega
      exact_mod_cast (show m ≠ 0 by omega)
    have hpoch : (ascPochhammer ℝ (k + 1)).eval (2 * ((((m + 2 : ℕ) : ℝ) - 2) / 2)) =
        (m.ascFactorial (k + 1) : ℝ) := by
      rw [show 2 * ((((m + 2 : ℕ) : ℝ) - 2) / 2) = (m : ℝ) by push_cast; ring,
        ← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial]
    have hid : ((m : ℝ) + (k + 1)) * m.ascFactorial (k + 1) =
        m * ((k + 1).factorial * (m + (k + 1)).choose (k + 1)) := by
      have h1 := Nat.succ_ascFactorial m (k + 1)
      rw [Nat.ascFactorial_eq_factorial_mul_choose m (k + 1)] at h1
      exact_mod_cast h1.symm
    have hkey : ((k : ℝ) + ((m + 2 : ℕ) : ℝ) - 1) / (((m + 2 : ℕ) : ℝ) - 2) *
        ((m.ascFactorial (k + 1) : ℝ) / ((k + 1).factorial : ℝ)) =
        ((m + (k + 1)).choose (k + 1) : ℝ) := by
      have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
      rw [div_mul_div_comm, div_eq_iff (mul_ne_zero (by push_cast; ring_nf; exact hm) hf)]
      push_cast
      linear_combination hid
    rw [hpoch, hkey, show m + 2 + (k + 1) - 2 = m + (k + 1) by omega]
    push_cast
    field_simp

end CliffordAnalysis
