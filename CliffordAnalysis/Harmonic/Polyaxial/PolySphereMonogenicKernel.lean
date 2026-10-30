/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolyBlockSplit
public import CliffordAnalysis.Spherical.ProjectionKernel
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialSignProjection

/-!
# The integral representation of `P⁰_{(k)}` on a product of spheres

[DSS92, II.2.2, p. 232] represents the projection of `L₂(S; V)`, `S = S^{m_1−1} × ⋯ × S^{m_n−1}`,
onto `M⁰_{(k)}` by the product of the one-sphere kernels,
`P⁰_{(k)} f(ω) = (∏_j A_{m_j})⁻¹ ∫_S (∏_j C⁺_{m_j,k_j}(ω_j, ξ_j)) f(ξ) dΣ(ξ)`, and then
`P^σ_{(k)} f = ω^σ P⁰_{(k)}(ω̄^σ f)` ((2.2)) and `Π_{(k)} = ∑_σ P^σ_{(k)}` ((2.3)); the same
formulas at fixed radii are (2.4)–(2.5) of II.2.3.2 (p. 236). This file proves the
representation of `P⁰_{(k)}`: with `K_k` the reproducing kernel of the spherical monogenics of
degree `k` (`sphericalMonogenicKernel`, `Spherical/MonogenicKernel.lean`, the source's
`A_m⁻¹ C⁺_{m,k}`), embedded into `Cl_{0,m}` along each block (`polyBlockMap`), the kernel is

  `K_{(k)}(ω, η) = ι_1(K_{k_1}(ω_1, η_1)) ι_2(K_{k_2}(ω_2, η_2)) ⋯ ι_N(K_{k_N}(ω_N, η_N))`

(`polySphereMonogenicKernel`).

* `cliffordCoordIntegral` — the Clifford-valued integral against any measure, coordinatewise;
  `cliffordCoordIntegral_polySphere_succ` is Fubini on `S` through `Fin.cons`.
* `cliffordCoordIntegral_polySphere_ofFn_prod_mul` — **the product kernel acts block by block**:
  if `∫ K_j(ω_j, η) F(ω_1, …, η, …, ω_N) dσ(η) = c_j F(ω)` for every `j` and `ω`, then
  `∫_S K_1(ω_1, η_1) ⋯ K_N(ω_N, η_N) F(η) dΣ(η) = c_1 ⋯ c_N F(ω)`.
* `continuous_sphereCoordinates_sphericalMonogenicKernel` — `η ↦ K_k(ω, η)` is continuous, for
  every `n` and `k`.
* `cliffordCoordIntegral_polyBlockMap_mul_polySphereRestrict` — in one block,
  `∫ ι_j(K(η)) F(ω_1, …, η, …, ω_N) dσ(η) = ∑_T ι_j(∫ K(η) F_T(η) dσ(η)) e_T` along the splitting
  `Cl_{0,m} = ⨁_T Cl_{0,m_j} e_T` of `Harmonic/Polyaxial/PolyBlockSplit.lean`; hence `ι_j(K_k)`
  reproduces polynomials monogenic and homogeneous of degree `k` in `x_j`
  (`cliffordCoordIntegral_polyBlockMap_kernel_mul_of_monogenic`) and annihilates those of degree
  `l ≠ k` (`cliffordCoordIntegral_polyBlockMap_kernel_mul_eq_zero_of_ne`) and `x_j` times them
  (`cliffordCoordIntegral_polyBlockMap_kernel_mul_blockPosition_eq_zero`), by the one-sphere
  results of `Spherical/MonogenicKernel.lean` and `Spherical/ProjectionKernel.lean`.
* `cliffordCoordIntegral_polySphereMonogenicKernel_mul_blockPositionMonomial` — for
  `P ∈ M⁺_{(l)}`, `∫_S K_{(k)}(ω, η) η^σ P(η) dΣ(η)` is `P(ω)` if `σ = 0` and `(l) = (k)`, and `0`
  otherwise.
* `cliffordCoordIntegral_polySphereMonogenicKernel_mul` — **the reproducing property**: for
  `P ∈ M⁺_{(k)}` and `2k_j + m_j − 2 ≠ 0`, `∫_S K_{(k)}(ω, η) P(η) dΣ(η) = P(ω)`.
* `cliffordCoordIntegral_polySphereMonogenicKernel_mul_eq`,
  `exists_cliffordCoordIntegral_polySphereMonogenicKernel_mul_eq_starProjection` — **the kernel
  form of `P⁰_{(k)}` on polynomials**, `m_j ≥ 1`: `∫_S K_{(k)}(ω, η) f(η) dΣ(η) = (Π⁰_{(k)} f)(ω)`
  (`polyaxialSignProjection`), which is `P(ω)` for some `P ∈ M⁺_{(k)}` whose class is the
  orthogonal projection of the class of `f|_S` onto `M⁰_{(k)}`.

## Deviations from the source

The kernels are the reproducing kernels `K_k` of `Spherical/MonogenicKernel.lean`, which include
the factor `A_m⁻¹ = σ(S^{m−1})⁻¹`; the source's closed form `C⁺_{m,k}` is identified with `K_k`
there for `m ≥ 3` (`sphericalMonogenicKernel_eq`). The source writes `∏_j C⁺_{m_j,k_j}` without
an order; the factors here are ordered by block, and the proof uses no commutation: the
innermost integrals are taken first. The hypothesis `2k_j + m_j − 2 ≠ 0` excludes, for
`m_j ≥ 1`, only `k_j = 0`, `m_j = 2`, where the formula `((k + m − 2) − Γ) Z_k/(2k + m − 2)`
defining `K_k` divides by zero.
`V = Cl_{0,m}`, and the representation is proved on restrictions of polynomials, not on all of
`L₂(S; V)`. The pieces `P^σ_{(k)}`, `σ ≠ 0`, are `Harmonic/Polyaxial/PolySphereSignKernel.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

/-! ## Clifford-valued integrals against a measure, in coordinates -/

section Integral

variable {M : ℕ} {X : Type*} [MeasurableSpace X]

/-- The Clifford-valued integral `∫ F dμ`, coordinatewise in the monomial basis. -/
def cliffordCoordIntegral (μ : Measure X) (F : X → EuclideanCliffordAlgebra M) :
    EuclideanCliffordAlgebra M :=
  (euclideanCliffordCoordinateEquiv M).symm (∫ x, euclideanCliffordCoordinateEquiv M (F x) ∂μ)

theorem euclideanCliffordCoordinateEquiv_cliffordCoordIntegral (μ : Measure X)
    (F : X → EuclideanCliffordAlgebra M) :
    euclideanCliffordCoordinateEquiv M (cliffordCoordIntegral μ F) =
      ∫ x, euclideanCliffordCoordinateEquiv M (F x) ∂μ := by
  rw [cliffordCoordIntegral, LinearEquiv.apply_symm_apply]

/-- On the sphere, `cliffordCoordIntegral` is `sphereIntegral`. -/
theorem cliffordCoordIntegral_sphereMeasure {n : ℕ}
    (F : unitSphere n → EuclideanCliffordAlgebra n) :
    cliffordCoordIntegral (sphereMeasure n) F = sphereIntegral F :=
  rfl

/-- A real-linear map between Clifford algebras commutes with the integral. -/
theorem cliffordCoordIntegral_linearMap {M' : ℕ}
    (L : EuclideanCliffordAlgebra M →ₗ[ℝ] EuclideanCliffordAlgebra M') {μ : Measure X}
    {F : X → EuclideanCliffordAlgebra M}
    (hF : Integrable (fun x => euclideanCliffordCoordinateEquiv M (F x)) μ) :
    cliffordCoordIntegral μ (fun x => L (F x)) = L (cliffordCoordIntegral μ F) := by
  set L' : EuclideanCliffordCoordinates M →L[ℝ] EuclideanCliffordCoordinates M' :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv M').toLinearMap ∘ₗ L ∘ₗ
      (euclideanCliffordCoordinateEquiv M).symm.toLinearMap)
  have hL : ∀ c, L' (euclideanCliffordCoordinateEquiv M c) =
      euclideanCliffordCoordinateEquiv M' (L c) := fun c => by simp [L']
  apply (euclideanCliffordCoordinateEquiv M').injective
  rw [euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, ← hL,
    euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, ← L'.integral_comp_comm hF]
  simp only [hL]

/-- A constant Clifford factor on the left comes out. -/
theorem cliffordCoordIntegral_mul_left (a : EuclideanCliffordAlgebra M) {μ : Measure X}
    {F : X → EuclideanCliffordAlgebra M}
    (hF : Integrable (fun x => euclideanCliffordCoordinateEquiv M (F x)) μ) :
    cliffordCoordIntegral μ (fun x => a * F x) = a * cliffordCoordIntegral μ F :=
  cliffordCoordIntegral_linearMap (LinearMap.mulLeft ℝ a) hF

/-- Real factors come out, with no hypothesis. -/
theorem cliffordCoordIntegral_smul (c : ℝ) (μ : Measure X) (F : X → EuclideanCliffordAlgebra M) :
    cliffordCoordIntegral μ (fun x => c • F x) = c • cliffordCoordIntegral μ F := by
  simp only [cliffordCoordIntegral, map_smul, integral_smul]

/-- Integrability passes through a real-linear map between Clifford algebras. -/
theorem integrable_coord_linearMap {M' : ℕ}
    (L : EuclideanCliffordAlgebra M →ₗ[ℝ] EuclideanCliffordAlgebra M') {μ : Measure X}
    {F : X → EuclideanCliffordAlgebra M}
    (hF : Integrable (fun x => euclideanCliffordCoordinateEquiv M (F x)) μ) :
    Integrable (fun x => euclideanCliffordCoordinateEquiv M' (L (F x))) μ := by
  set L' : EuclideanCliffordCoordinates M →L[ℝ] EuclideanCliffordCoordinates M' :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv M').toLinearMap ∘ₗ L ∘ₗ
      (euclideanCliffordCoordinateEquiv M).symm.toLinearMap)
  have hL : ∀ c, L' (euclideanCliffordCoordinateEquiv M c) =
      euclideanCliffordCoordinateEquiv M' (L c) := fun c => by simp [L']
  simpa only [hL] using L'.integrable_comp hF

/-- The integral is additive, for integrable summands. -/
theorem cliffordCoordIntegral_add {μ : Measure X} {F G : X → EuclideanCliffordAlgebra M}
    (hF : Integrable (fun x => euclideanCliffordCoordinateEquiv M (F x)) μ)
    (hG : Integrable (fun x => euclideanCliffordCoordinateEquiv M (G x)) μ) :
    cliffordCoordIntegral μ (fun x => F x + G x) =
      cliffordCoordIntegral μ F + cliffordCoordIntegral μ G := by
  apply (euclideanCliffordCoordinateEquiv M).injective
  simp only [euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, map_add]
  exact integral_add hF hG

/-- The integral of a finite sum of integrable functions. -/
theorem cliffordCoordIntegral_finset_sum {ι : Type*} (t : Finset ι) {μ : Measure X}
    {F : ι → X → EuclideanCliffordAlgebra M}
    (hF : ∀ i ∈ t, Integrable (fun x => euclideanCliffordCoordinateEquiv M (F i x)) μ) :
    cliffordCoordIntegral μ (fun x => ∑ i ∈ t, F i x) = ∑ i ∈ t, cliffordCoordIntegral μ (F i) := by
  apply (euclideanCliffordCoordinateEquiv M).injective
  simp only [euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, map_sum]
  exact integral_finsetSum _ hF

end Integral

section Continuity

variable {M : ℕ} {X : Type*} [TopologicalSpace X]

/-- Products of functions with continuous coordinates have continuous coordinates. -/
theorem continuous_coord_mul {F G : X → EuclideanCliffordAlgebra M}
    (hF : Continuous fun x => euclideanCliffordCoordinateEquiv M (F x))
    (hG : Continuous fun x => euclideanCliffordCoordinateEquiv M (G x)) :
    Continuous fun x => euclideanCliffordCoordinateEquiv M (F x * G x) := by
  have hmul : Continuous (cliffordCoordinateMul (n := M)) :=
    LinearMap.continuous_of_finiteDimensional _
  simp only [← cliffordCoordinateMul_apply]
  exact (hmul.comp hF).clm_apply hG

/-- Ordered products `F_1(x) ⋯ F_N(x)` of functions with continuous coordinates. -/
theorem continuous_coord_ofFn_prod : ∀ {N : ℕ} (F : Fin N → X → EuclideanCliffordAlgebra M),
    (∀ j, Continuous fun x => euclideanCliffordCoordinateEquiv M (F j x)) →
    Continuous fun x => euclideanCliffordCoordinateEquiv M (List.ofFn fun j => F j x).prod
  | 0, _, _ => by simpa using continuous_const
  | _ + 1, F, hF => by
      simp only [List.ofFn_succ, List.prod_cons]
      exact continuous_coord_mul (hF 0)
        (continuous_coord_ofFn_prod (fun j => F j.succ) fun j => hF j.succ)

end Continuity

/-! ## Iterated integrals over `S = S^{m_1−1} × ⋯ × S^{m_N−1}` -/

section Fubini

variable {M : ℕ}

/-- **Fubini on `S`**: `∫_S F dΣ = ∫_{S^{m_1−1}} ∫_{S^{m_2−1} × ⋯} F(η_1, η') dΣ(η') dσ(η_1)`. -/
theorem cliffordCoordIntegral_polySphere_succ {N : ℕ} (m : Fin (N + 1) → ℕ)
    {F : PolySphere m → EuclideanCliffordAlgebra M}
    (hF : Continuous fun p => euclideanCliffordCoordinateEquiv M (F p)) :
    cliffordCoordIntegral (polySphereMeasure m) F =
      cliffordCoordIntegral (sphereMeasure (m 0)) fun η =>
        cliffordCoordIntegral (polySphereMeasure fun j => m j.succ) fun y => F (Fin.cons η y) := by
  set m' : Fin N → ℕ := fun j => m j.succ
  set eS := finConsMeasurableEquiv fun j => unitSphere (m j)
  have hmpS : MeasurePreserving eS ((sphereMeasure (m 0)).prod (polySphereMeasure m'))
      (polySphereMeasure m) :=
    measurePreserving_finConsMeasurableEquiv fun j => sphereMeasure (m j)
  have hint : Integrable (fun q => euclideanCliffordCoordinateEquiv M (F (eS q)))
      ((sphereMeasure (m 0)).prod (polySphereMeasure m')) :=
    (hF.comp (continuous_finCons_prod (α := fun j => unitSphere (m j)))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (euclideanCliffordCoordinateEquiv M).injective
  simp only [euclideanCliffordCoordinateEquiv_cliffordCoordIntegral]
  rw [← hmpS.integral_comp' (fun p => euclideanCliffordCoordinateEquiv M (F p)),
    integral_prod _ hint]
  rfl

/-- **The product kernel acts block by block.** Let `K_j` be kernels on `S^{m_j−1}` and `F` a
function on `S` with `∫ K_j(ω_j, η) F(ω_1, …, η, …, ω_N) dσ(η) = c_j F(ω)` in each block `j`, for
every `ω`. Then `∫_S K_1(ω_1, η_1) ⋯ K_N(ω_N, η_N) F(η) dΣ(η) = c_1 ⋯ c_N F(ω)`: Fubini, the
innermost integrals first. The factors keep their order; nothing is assumed to commute. -/
theorem cliffordCoordIntegral_polySphere_ofFn_prod_mul : ∀ {N : ℕ} (m : Fin N → ℕ)
    (K : (j : Fin N) → unitSphere (m j) → unitSphere (m j) → EuclideanCliffordAlgebra M)
    (F : PolySphere m → EuclideanCliffordAlgebra M) (c : Fin N → ℝ),
    (∀ j a, Continuous fun η => euclideanCliffordCoordinateEquiv M (K j a η)) →
    (Continuous fun p => euclideanCliffordCoordinateEquiv M (F p)) →
    (∀ j p, cliffordCoordIntegral (sphereMeasure (m j))
      (fun η => K j (p j) η * F (Function.update p j η)) = c j • F p) →
    ∀ ω, cliffordCoordIntegral (polySphereMeasure m)
      (fun η => (List.ofFn fun j => K j (ω j) (η j)).prod * F η) = (∏ j, c j) • F ω
  | 0, m, K, F, c, _, _, _, ω => by
      have hp : ∀ p' : PolySphere m, p' = ω := fun p' => Subsingleton.elim _ _
      apply (euclideanCliffordCoordinateEquiv M).injective
      rw [euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, polySphereMeasure,
        Measure.pi_of_empty _ ω, integral_dirac]
      simp
  | N + 1, m, K, F, c, hK, hF, h, ω => by
      have hKc : ∀ ω' : PolySphere m, Continuous fun η : PolySphere m =>
          euclideanCliffordCoordinateEquiv M (List.ofFn fun j => K j (ω' j) (η j)).prod :=
        fun ω' => continuous_coord_ofFn_prod _ fun j => (hK j (ω' j)).comp (continuous_apply j)
      rw [cliffordCoordIntegral_polySphere_succ m (continuous_coord_mul (hKc ω) hF)]
      have hinner : ∀ η0 : unitSphere (m 0),
          cliffordCoordIntegral (polySphereMeasure fun j => m j.succ) (fun y =>
            (List.ofFn fun j => K j (ω j) ((Fin.cons η0 y : PolySphere m) j)).prod *
              F (Fin.cons η0 y)) =
          (∏ j : Fin N, c j.succ) • (K 0 (ω 0) η0 * F (Function.update ω 0 η0)) := by
        intro η0
        have hF' : Continuous fun y : PolySphere (fun j => m j.succ) =>
            euclideanCliffordCoordinateEquiv M (F (Fin.cons η0 y)) :=
          hF.comp (continuous_finCons_right (α := fun j => unitSphere (m j)) η0)
        have hfun : (fun y : PolySphere (fun j => m j.succ) =>
            (List.ofFn fun j => K j (ω j) ((Fin.cons η0 y : PolySphere m) j)).prod *
              F (Fin.cons η0 y)) = fun y => K 0 (ω 0) η0 *
            ((List.ofFn fun j : Fin N => K j.succ (ω j.succ) (y j)).prod * F (Fin.cons η0 y)) := by
          funext y
          simp only [List.ofFn_succ, List.prod_cons, Fin.cons_zero, Fin.cons_succ, mul_assoc]
        have hih := cliffordCoordIntegral_polySphere_ofFn_prod_mul (fun j => m j.succ)
          (fun j => K j.succ) (fun y => F (Fin.cons η0 y)) (fun j => c j.succ)
          (fun j => hK j.succ) hF' (fun j p' => by
            have h' := h j.succ (Fin.cons η0 p')
            simp only [Fin.cons_succ, ← Fin.cons_update] at h'
            exact h') (Fin.tail ω)
        have hint : Integrable (fun y : PolySphere (fun j => m j.succ) =>
            euclideanCliffordCoordinateEquiv M
              ((List.ofFn fun j : Fin N => K j.succ (ω j.succ) (y j)).prod * F (Fin.cons η0 y)))
            (polySphereMeasure fun j => m j.succ) :=
          (continuous_coord_mul (continuous_coord_ofFn_prod _ fun j =>
            (hK j.succ (ω j.succ)).comp (continuous_apply j)) hF').integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [hfun, cliffordCoordIntegral_mul_left _ hint]
        have hω : (Fin.cons η0 (Fin.tail ω) : PolySphere m) = Function.update ω 0 η0 := by
          conv_rhs => rw [← Fin.cons_self_tail ω]
          rw [Fin.update_cons_zero]
        change K 0 (ω 0) η0 * cliffordCoordIntegral _
          (fun y => (List.ofFn fun j : Fin N => K j.succ (ω j.succ) (y j)).prod *
            F (Fin.cons η0 y)) = _
        rw [show (fun y : PolySphere (fun j => m j.succ) =>
            (List.ofFn fun j : Fin N => K j.succ (ω j.succ) (y j)).prod * F (Fin.cons η0 y)) =
            fun y => (List.ofFn fun j : Fin N => K j.succ (Fin.tail ω j) (y j)).prod *
              F (Fin.cons η0 y) from rfl, hih, hω, mul_smul_comm]
      simp_rw [hinner]
      rw [cliffordCoordIntegral_smul, h 0 ω, smul_smul, Fin.prod_univ_succ, mul_comm]

end Fubini

/-! ## The one-sphere kernel is continuous in its second variable -/

section Kernel

variable {n : ℕ}

/-- **`η ↦ K_k(ω, η)` is continuous**, for every `n` and `k`: in an orthonormal basis `Yᵢ` of
`H_k`, `K_k(ω, η) = (2k + n − 2)⁻¹ ∑ᵢ Yᵢ(η) ((k + n − 2) − Γ) Yᵢ(ω)`
(`sphericalMonogenicKernel_eq_sum`). -/
theorem continuous_sphereCoordinates_sphericalMonogenicKernel (k : ℕ) (ω : unitSphere n) :
    Continuous (sphereCoordinates (sphericalMonogenicKernel n k ω)) := by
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
  have h : sphereCoordinates (sphericalMonogenicKernel n k ω) = fun η =>
      c⁻¹ • ∑ i, Y i η • euclideanCliffordCoordinateEquiv n
        (sphereRestrict n (polynomialAngularShift n a (P i)) ω) := by
    funext η
    rw [sphereCoordinates_apply, hK, map_smul, map_sum]
    simp only [map_smul]
  rw [h]
  exact (continuous_const (y := c⁻¹)).smul
    (continuous_finsetSum _ fun i _ => (hYc i).smul continuous_const)

end Kernel

/-! ## One block at a time -/

section Block

variable {N : ℕ} {m : Fin N → ℕ} {j : Fin N}

/-- The coordinates of `polySphereRestrict F` are continuous on `S`. -/
theorem continuous_coord_polySphereRestrict (F : CliffordPolynomial (polyDim m)) :
    Continuous fun p => euclideanCliffordCoordinateEquiv (polyDim m) (polySphereRestrict F p) :=
  (polySphereRestrictCoord m F).continuous

/-- The coordinates of `η ↦ ι_j(G(η))` are continuous when those of `G` are. -/
theorem continuous_coord_polyBlockMap {X : Type*} [TopologicalSpace X]
    {G : X → EuclideanCliffordAlgebra (m j)}
    (hG : Continuous fun x => euclideanCliffordCoordinateEquiv (m j) (G x)) :
    Continuous fun x => euclideanCliffordCoordinateEquiv (polyDim m) (polyBlockMap m j (G x)) := by
  simp only [← cliffordMapCoord_apply]
  exact (cliffordMapCoord (polyIndexEmb m j)).continuous.comp hG

/-- **Splitting the slice**: with the block `j` of `ω ∈ S` replaced by `η`,
`F(ω_1, …, η, …, ω_N) = ∑_T ι_j(F_T(η)) e_T`, `F_T` the `T`-component of the slice of `F` at
`ω` (`polyBlockSlice`). -/
theorem polySphereRestrict_update_eq_sum (F : CliffordPolynomial (polyDim m)) (p : PolySphere m)
    (η : unitSphere (m j)) :
    polySphereRestrict F (Function.update p j η) =
      ∑ T, polyBlockMap m j
          (sphereRestrict (m j) (polyBlockSlice m j T (polySpherePoint m p) F) η) *
        euclideanCliffordMonomial _ T.1 := by
  have hx : polySpherePoint m p =
      polyFlattenEquiv m (fun j' => euclideanSpaceEquiv (m j') (p j')) := rfl
  simp_rw [sphereRestrict_apply, hx, cliffordPolynomialRealize_polyBlockSlice]
  rw [sum_polyBlockMap_polyBlockSplitEquiv_symm, polySphereRestrict, polySpherePoint_update]

/-- **The integral over one block of `ι_j(K(η)) F(ω_1, …, η, …, ω_N)`** is
`∑_T ι_j(∫ K(η) F_T(η) dσ(η)) e_T`: the kernel `K` with values in `Cl_{0,m_j}` meets only the
components `F_T` of the slice. -/
theorem cliffordCoordIntegral_polyBlockMap_mul_polySphereRestrict
    {K : unitSphere (m j) → EuclideanCliffordAlgebra (m j)} (hK : Continuous (sphereCoordinates K))
    (F : CliffordPolynomial (polyDim m)) (p : PolySphere m) :
    cliffordCoordIntegral (sphereMeasure (m j))
        (fun η => polyBlockMap m j (K η) * polySphereRestrict F (Function.update p j η)) =
      ∑ T, polyBlockMap m j (sphereIntegral fun η =>
          K η * sphereRestrict (m j) (polyBlockSlice m j T (polySpherePoint m p) F) η) *
        euclideanCliffordMonomial _ T.1 := by
  set G := fun T => polyBlockSlice m j T (polySpherePoint m p) F
  set L : PolyCoblock m j → EuclideanCliffordAlgebra (m j) →ₗ[ℝ]
      EuclideanCliffordAlgebra (polyDim m) := fun T =>
    LinearMap.mulRight ℝ (euclideanCliffordMonomial _ T.1) ∘ₗ (polyBlockMap m j).toLinearMap
  have hL : ∀ T y, L T y = polyBlockMap m j y * euclideanCliffordMonomial _ T.1 := fun T y => rfl
  have hint : ∀ T, Integrable (fun η => euclideanCliffordCoordinateEquiv (m j)
      (K η * sphereRestrict (m j) (G T) η)) (sphereMeasure (m j)) := fun T =>
    integrable_sphereCoordinates
      (continuous_sphereCoordinates_mul hK (continuous_sphereCoordinates_sphereRestrict _))
  have hfun : (fun η => polyBlockMap m j (K η) * polySphereRestrict F (Function.update p j η)) =
      fun η => ∑ T, L T (K η * sphereRestrict (m j) (G T) η) := by
    funext η
    rw [polySphereRestrict_update_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [hL, map_mul, mul_assoc]
  rw [hfun, cliffordCoordIntegral_finset_sum _ fun T _ => integrable_coord_linearMap (L T) (hint T)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [cliffordCoordIntegral_linearMap (L T) (hint T), hL, cliffordCoordIntegral_sphereMeasure]

/-- **`K_k` reproduces in the block `j`** [DSS92, II.2.2, p. 232]: for `F` with
`∂_{x_j} F = 0`, `E_j F = k F` and `2k + m_j − 2 ≠ 0`,
`∫ ι_j(K_k(ω_j, η)) F(ω_1, …, η, …, ω_N) dσ(η) = F(ω)`. -/
theorem cliffordCoordIntegral_polyBlockMap_kernel_mul_of_monogenic {k : ℕ}
    {F : CliffordPolynomial (polyDim m)} (hD : blockDirac (polyBlock m j) F = 0)
    (hE : blockEuler (polyBlock m j) F = (k : ℝ) • F) (hc : (2 * k + m j - 2 : ℝ) ≠ 0)
    (p : PolySphere m) :
    cliffordCoordIntegral (sphereMeasure (m j)) (fun η =>
        polyBlockMap m j (sphericalMonogenicKernel (m j) k (p j) η) *
          polySphereRestrict F (Function.update p j η)) = polySphereRestrict F p := by
  rw [cliffordCoordIntegral_polyBlockMap_mul_polySphereRestrict
      (continuous_sphereCoordinates_sphericalMonogenicKernel k (p j)),
    show polySphereRestrict F p = polySphereRestrict F (Function.update p j (p j)) by
      rw [Function.update_eq_self], polySphereRestrict_update_eq_sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [sphereIntegral_sphericalMonogenicKernel_mul
    (polyBlockSlice_mem_homogeneousMonogenicSubmodule hD hE T _) hc]

/-- **`K_k` annihilates other degrees in the block `j`**: for `F` with `∂_{x_j} F = 0` and
`E_j F = l F`, `l ≠ k`, `∫ ι_j(K_k(ω_j, η)) F(ω_1, …, η, …, ω_N) dσ(η) = 0`. -/
theorem cliffordCoordIntegral_polyBlockMap_kernel_mul_eq_zero_of_ne {k l : ℕ} (hlk : l ≠ k)
    {F : CliffordPolynomial (polyDim m)} (hD : blockDirac (polyBlock m j) F = 0)
    (hE : blockEuler (polyBlock m j) F = (l : ℝ) • F) (p : PolySphere m) :
    cliffordCoordIntegral (sphereMeasure (m j)) (fun η =>
        polyBlockMap m j (sphericalMonogenicKernel (m j) k (p j) η) *
          polySphereRestrict F (Function.update p j η)) = 0 := by
  rw [cliffordCoordIntegral_polyBlockMap_mul_polySphereRestrict
      (continuous_sphereCoordinates_sphericalMonogenicKernel k (p j))]
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [sphereIntegral_sphericalMonogenicKernel_mul_eq_zero_of_ne hlk
    (polyBlockSlice_mem_homogeneousMonogenicSubmodule hD hE T _), map_zero, zero_mul]

/-- **`K_k` annihilates `x_j M` in the block `j`**: for `G` with `∂_{x_j} G = 0` and
`E_j G = l G`, `∫ ι_j(K_k(ω_j, η)) (x_j G)(ω_1, …, η, …, ω_N) dσ(η) = 0`. -/
theorem cliffordCoordIntegral_polyBlockMap_kernel_mul_blockPosition_eq_zero {k l : ℕ}
    {G : CliffordPolynomial (polyDim m)} (hD : blockDirac (polyBlock m j) G = 0)
    (hE : blockEuler (polyBlock m j) G = (l : ℝ) • G) (p : PolySphere m) :
    cliffordCoordIntegral (sphereMeasure (m j)) (fun η =>
        polyBlockMap m j (sphericalMonogenicKernel (m j) k (p j) η) *
          polySphereRestrict (blockPosition (polyBlock m j) G) (Function.update p j η)) = 0 := by
  rw [cliffordCoordIntegral_polyBlockMap_mul_polySphereRestrict
      (continuous_sphereCoordinates_sphericalMonogenicKernel k (p j))]
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [← polynomialPosition_polyBlockSlice,
    sphereIntegral_sphericalMonogenicKernel_mul_position_eq_zero
      (polyBlockSlice_mem_homogeneousMonogenicSubmodule hD hE T _), map_zero, zero_mul]

end Block

/-! ## The product kernel on `S` -/

section Product

variable {N : ℕ} {m : Fin N → ℕ}

/-- `x^0 P = P`. -/
theorem blockPositionMonomial_false (P : CliffordPolynomial (polyDim m)) :
    blockPositionMonomial (polyBlock m) (fun _ => false) P = P := by
  have h0 : ∀ l : List (Fin N), blockPositionProd (polyBlock m) (fun _ => 0) l P = P := by
    intro l
    induction l with
    | nil => rfl
    | cons j l ih => rw [blockPositionProd, Function.iterate_zero, id, ih]
  simpa [blockPositionMonomial] using h0 (List.finRange N)

variable (m) in
/-- **The kernel of `P⁰_{(k)}`** ([DSS92, II.2.2, p. 232]) on `S = S^{m_1−1} × ⋯ × S^{m_N−1}`:
`K_{(k)}(ω, η) = ι_1(K_{k_1}(ω_1, η_1)) ⋯ ι_N(K_{k_N}(ω_N, η_N))`, the ordered product of the
one-sphere kernels `K_{k_j}` of the spherical monogenics (`sphericalMonogenicKernel`), each
embedded into `Cl_{0,m}` along its block. -/
def polySphereMonogenicKernel (k : Fin N → ℕ) (ω η : PolySphere m) :
    EuclideanCliffordAlgebra (polyDim m) :=
  (List.ofFn fun j => polyBlockMap m j (sphericalMonogenicKernel (m j) (k j) (ω j) (η j))).prod

/-- `η ↦ K_{(k)}(ω, η)` has continuous coordinates. -/
theorem continuous_coord_polySphereMonogenicKernel (k : Fin N → ℕ) (ω : PolySphere m) :
    Continuous fun η => euclideanCliffordCoordinateEquiv (polyDim m)
      (polySphereMonogenicKernel m k ω η) :=
  continuous_coord_ofFn_prod _ fun j => (continuous_coord_polyBlockMap
    (continuous_sphereCoordinates_sphericalMonogenicKernel (k j) (ω j))).comp (continuous_apply j)

/-- **`K_{(k)}` on a piece `x^σ P`**, `P ∈ M⁺_{(l)}`: `x^σ P` is reproduced if `σ = 0` and
`(l) = (k)`, and annihilated otherwise:
`∫_S K_{(k)}(ω, η) (η^σ P(η)) dΣ(η) = [σ = 0, (l) = (k)] ω^σ P(ω)`. In each block `j` the slice
of `x^σ P` lies in `M_{l_j}` (`σ_j = 0`) or in `x_j M_{l_j}` (`σ_j = 1`), where the one-sphere
kernel `K_{k_j}` reproduces (`l_j = k_j`) or annihilates [DSS92, II.1.7, p. 194]. -/
theorem cliffordCoordIntegral_polySphereMonogenicKernel_mul_blockPositionMonomial
    {k l : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ blockMonogenicSubmodule (polyBlock m) l) (σ : Fin N → Bool) (ω : PolySphere m) :
    cliffordCoordIntegral (polySphereMeasure m) (fun η => polySphereMonogenicKernel m k ω η *
        polySphereRestrict (blockPositionMonomial (polyBlock m) σ P) η) =
      (if σ = (fun _ => false) ∧ l = k then (1 : ℝ) else 0) •
        polySphereRestrict (blockPositionMonomial (polyBlock m) σ P) ω := by
  have hdisj := polyBlock_disjoint m
  have hD : ∀ j, blockDirac (polyBlock m j) P = 0 := fun j => (hP j).1
  have hE : ∀ j, blockEuler (polyBlock m j) P = (l j : ℝ) • P := fun j => (hP j).2
  set F := blockPositionMonomial (polyBlock m) σ P
  set c : Fin N → ℝ := fun j => if σ j = false ∧ l j = k j then 1 else 0
  have hblock : ∀ j (p : PolySphere m), cliffordCoordIntegral (sphereMeasure (m j)) (fun η =>
      polyBlockMap m j (sphericalMonogenicKernel (m j) (k j) (p j) η) *
        polySphereRestrict F (Function.update p j η)) = c j • polySphereRestrict F p := by
    intro j p
    have hDj := blockDirac_blockPositionMonomial (polyBlock m) hdisj l hD hE σ j
    have hEj := blockEuler_blockPositionMonomial (polyBlock m) hdisj l hE σ j
    cases hs : σ j
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hDj
      simp only [hs, Bool.toNat_false, add_zero] at hEj
      by_cases hlk : l j = k j
      · simp only [c, hs, hlk, and_self, ↓reduceIte, one_smul]
        rw [hlk] at hEj
        exact cliffordCoordIntegral_polyBlockMap_kernel_mul_of_monogenic hDj hEj (hc j) p
      · simp only [c, hs, hlk, and_false, ↓reduceIte, zero_smul]
        exact cliffordCoordIntegral_polyBlockMap_kernel_mul_eq_zero_of_ne hlk hDj hEj p
    · simp only [c, hs, Bool.true_eq_false, false_and, ↓reduceIte, zero_smul]
      set G := blockPositionMonomial (polyBlock m) (Function.update σ j false) P
      have hG : blockDirac (polyBlock m j) G = 0 := by
        simpa using blockDirac_blockPositionMonomial (polyBlock m) hdisj l hD hE
          (Function.update σ j false) j
      have hGE : blockEuler (polyBlock m j) G = (l j : ℝ) • G := by
        simpa using blockEuler_blockPositionMonomial (polyBlock m) hdisj l hE
          (Function.update σ j false) j
      have hF : F = ((-1 : ℝ) ^ blockSignExponent σ j) • blockPosition (polyBlock m j) G :=
        blockPositionMonomial_of_true (polyBlock m) hdisj hs P
      have hR : ∀ q, polySphereRestrict F q = ((-1 : ℝ) ^ blockSignExponent σ j) •
          polySphereRestrict (blockPosition (polyBlock m j) G) q := fun q => by
        rw [hF, polySphereRestrict, map_smul, Pi.smul_apply]
        rfl
      simp_rw [hR, mul_smul_comm]
      rw [cliffordCoordIntegral_smul,
        cliffordCoordIntegral_polyBlockMap_kernel_mul_blockPosition_eq_zero hG hGE p, smul_zero]
  have h := cliffordCoordIntegral_polySphere_ofFn_prod_mul m
    (fun j a η => polyBlockMap m j (sphericalMonogenicKernel (m j) (k j) a η))
    (polySphereRestrict F) c
    (fun j a => continuous_coord_polyBlockMap
      (continuous_sphereCoordinates_sphericalMonogenicKernel (k j) a))
    (continuous_coord_polySphereRestrict F) hblock ω
  refine h.trans ?_
  congr 1
  by_cases hσl : σ = (fun _ => false) ∧ l = k
  · simp only [hσl, and_self, ↓reduceIte]
    exact Finset.prod_eq_one fun j _ => by simp [c, hσl.1, hσl.2]
  · simp only [hσl, ↓reduceIte]
    obtain ⟨j, hj⟩ : ∃ j, ¬ (σ j = false ∧ l j = k j) := by
      by_contra! h'
      exact hσl ⟨funext fun j => (h' j).1, funext fun j => (h' j).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [c, hj, ↓reduceIte])

/-- **The reproducing property of `K_{(k)}`** ([DSS92, II.2.2, p. 232]): for `P ∈ M⁺_{(k)}`
(monogenic and homogeneous of degree `k_j` in each block `x_j`) and `2k_j + m_j − 2 ≠ 0`,
`∫_S K_{(k)}(ω, η) P(η) dΣ(η) = P(ω)`. -/
theorem cliffordCoordIntegral_polySphereMonogenicKernel_mul {k : Fin N → ℕ}
    (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k) (ω : PolySphere m) :
    cliffordCoordIntegral (polySphereMeasure m)
        (fun η => polySphereMonogenicKernel m k ω η * polySphereRestrict P η) =
      polySphereRestrict P ω := by
  simpa [blockPositionMonomial_false] using
    cliffordCoordIntegral_polySphereMonogenicKernel_mul_blockPositionMonomial hc hP
      (fun _ => false) ω

/-- **The integral form of `P⁰_{(k)}` on polynomials**, `m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`:
`∫_S K_{(k)}(ω, η) f(η) dΣ(η) = (Π⁰_{(k)} f)(ω)`, `Π⁰_{(k)}` the projection of the block Fischer
decomposition onto its pieces `r^{2i} P`, `P ∈ M⁺_{(k)}` (`polyaxialSignProjection`): by
linearity on the pieces `r^{2i} x^σ P`, which restrict to `ω^σ P(ω)` on `S`. -/
theorem cliffordCoordIntegral_polySphereMonogenicKernel_mul_eq (hm : ∀ j, 0 < m j)
    {k : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (f : CliffordPolynomial (polyDim m))
    (ω : PolySphere m) :
    cliffordCoordIntegral (polySphereMeasure m)
        (fun η => polySphereMonogenicKernel m k ω η * polySphereRestrict f η) =
      polySphereRestrict (polyaxialSignProjection (polyBlock m) (fun _ => false) k f) ω := by
  induction f using polyaxialFischer_induction (polyBlock_disjoint m) (polyBlock_nonempty hm) with
  | piece i s l P hP =>
      rw [polySphereRestrict_polyaxialFischerPiece,
        cliffordCoordIntegral_polySphereMonogenicKernel_mul_blockPositionMonomial hc hP s ω,
        polyaxialSignProjection_piece (polyBlock_disjoint m) (polyBlock_nonempty hm) _ k l i s hP]
      by_cases h : s = (fun _ => false) ∧ l = k
      · obtain ⟨rfl, rfl⟩ := h
        simp only [and_self, ↓reduceIte, one_smul, polySphereRestrict_polyaxialFischerPiece]
      · have h' : ¬ (s, l) = ((fun _ => false), k) := fun h'' => h (Prod.mk.inj h'')
        simp only [h, h', ↓reduceIte, zero_smul]
        simp [polySphereRestrict]
  | zero => simp [polySphereRestrict, cliffordCoordIntegral]
  | add f g hf hg =>
      have hint : ∀ F : CliffordPolynomial (polyDim m), Integrable (fun η =>
          euclideanCliffordCoordinateEquiv (polyDim m)
            (polySphereMonogenicKernel m k ω η * polySphereRestrict F η)) (polySphereMeasure m) :=
        fun F => (continuous_coord_mul (continuous_coord_polySphereMonogenicKernel k ω)
          (continuous_coord_polySphereRestrict F)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hfun : (fun η => polySphereMonogenicKernel m k ω η * polySphereRestrict (f + g) η) =
          fun η => polySphereMonogenicKernel m k ω η * polySphereRestrict f η +
            polySphereMonogenicKernel m k ω η * polySphereRestrict g η := by
        funext η
        simp only [polySphereRestrict, map_add, Pi.add_apply, mul_add]
      rw [hfun, cliffordCoordIntegral_add (hint f) (hint g), hf, hg, map_add]
      simp only [polySphereRestrict, map_add, Pi.add_apply]

/-- **`P⁰_{(k)} f(ω) = ∫_S K_{(k)}(ω, η) f(η) dΣ(η)` for restrictions of polynomials**
([DSS92, II.2.2, p. 232]), `m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`: for every Clifford polynomial `f`
there is `P ∈ M⁺_{(k)}` with `∫_S K_{(k)}(ω, η) f(η) dΣ(η) = P(ω)` for all `ω ∈ S`, and the class
of `P|_S` is the orthogonal projection of the class of `f|_S` onto `M⁰_{(k)}` in `L₂(S; V)`. -/
theorem exists_cliffordCoordIntegral_polySphereMonogenicKernel_mul_eq_starProjection
    (hm : ∀ j, 0 < m j) {k : Fin N → ℕ} (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0)
    (f : CliffordPolynomial (polyDim m)) :
    ∃ P ∈ blockMonogenicSubmodule (polyBlock m) k,
      (∀ ω, cliffordCoordIntegral (polySphereMeasure m)
        (fun η => polySphereMonogenicKernel m k ω η * polySphereRestrict f η) =
          polySphereRestrict P ω) ∧
      (polySpherePieceL2 m (fun _ => false) k).starProjection (polySphereRestrictL2 m f) =
        polySphereRestrictL2 m P := by
  obtain ⟨P, hP, h⟩ := exists_polySphereRadialRestrictCoord_polyaxialSignProjection hm
    (fun _ => 1) (fun _ => false) k f
  have hQ : ∀ ω, polySphereRestrict (polyaxialSignProjection (polyBlock m) (fun _ => false) k f)
      ω = polySphereRestrict P ω := fun ω => by
    have h' := congrArg (fun F => F ω) h
    simp only [polySphereRadialRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk,
      ContinuousMap.coe_mk, polySphereRadialPoint_one, polySphereRestrictCoord_apply,
      polySphereRestrict_polyaxialFischerPiece, blockPositionMonomial_false] at h'
    exact (euclideanCliffordCoordinateEquiv (polyDim m)).injective h'
  refine ⟨P, hP, fun ω => (cliffordCoordIntegral_polySphereMonogenicKernel_mul_eq hm hc f ω).trans
    (hQ ω), ?_⟩
  have h2 := starProjection_polySpherePieceL2_polySphereRadialRestrictL2 hm (fun _ => 1)
    (fun _ => false) k f
  rw [polySphereRadialRestrictL2_one] at h2
  rw [h2]
  exact polySphereRestrictL2_congr (funext hQ)

end Product

end CliffordAnalysis
