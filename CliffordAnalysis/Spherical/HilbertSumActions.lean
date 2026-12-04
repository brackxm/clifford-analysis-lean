/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.HilbertSum
public import CliffordAnalysis.Spherical.Spin.Rotation
public import CliffordAnalysis.Polynomial.AngularSpectrum
public import CliffordAnalysis.Polynomial.Projection

/-!
# Spin, `O(n)`, the Clifford-valued Parseval identity, and the projections on polynomials

`Spherical/HilbertSum.lean` builds `L²(S^{n−1}; Cl_{0,n})` as `CliffordSphereL2 n`, with the real
pairing `∫ [f̄ g]₀ dσ` as inner product, and its Hilbert sums into spherical monogenics, with the
projections `P(k)`, `Q(k)` onto `M_k`, `ω M_k`.  `Spherical/Spin/Rotation.lean` lets `O(n)` act on the
real `L²(σ)` and `Spin` on functions on the sphere, unitarily for the pairings.  This file puts
the two together, after [DSS92, II.1.3, pp. 163–166, and II.1.11.1, pp. 208–209], on
`S^m ⊂ ℝ^{m+1}` (`m + 1 = n` here).

## Main results

* `cliffordMulLeftIsometry`, `cliffordMulRightIsometry` — multiplication on either side by a
  unitary Clifford number (`ū u = u ū = 1`: an element of `Spin`, `spinUnitary`, or a monomial
  `e_T`, `monomialUnitary`) is an isometry of the Euclidean coordinates; on the right because the
  scalar part is a trace, `[a b]₀ = [b a]₀` (`cliffordScalarCoord_mul_comm`, in
  `Polynomial/FischerScalarPart.lean`).
* `sphereSpinL2` — **`Spin` acts unitarily on `L²(S^{n−1}; Cl_{0,n})`**,
  `L(s) f(ω) = s f(s̄ ω s)`, as linear isometry equivalences (`inner_sphereSpinL2`), a left
  action (`sphereSpinL2_mul`, `_one`), extending the polynomial action
  (`sphereSpinL2_sphereRestrictL2`), mapping `M_k` and `ω M_k` onto themselves
  (`map_sphereSpinL2_sphericalMonogenicL2`, `map_sphereSpinL2_sphericalMonogenicPositionL2`), and
  hence commuting with `P(k)` and `Q(k)` (`sphericalMonogenicProjection_sphereSpinL2`,
  `sphericalMonogenicPositionProjection_sphereSpinL2`).
* `sphereOrthogonalL2` — **`O(n)` acts unitarily on `L²(S^{n−1}; Cl_{0,n})`** by
  `f ↦ f ∘ A⁻¹` coordinatewise (`sphereOrthogonalL2_ae_eq`, `inner_sphereOrthogonalL2`), a left
  action, mapping the Clifford-valued `H_k` onto themselves
  (`map_sphereOrthogonalL2_cliffordSphericalHarmonicL2`) and commuting with their projections.
* `cliffordSphereInnerL2`, `hasSum_cliffordSphereInnerL2_sphericalMonogenicProjection` —
  **the Clifford-valued pairing on `L²` and its Parseval identity** ([DSS92, II, Theorem 1.3.4,
  p. 166]): `(f, g)` has `e_T`-coordinate `⟪f e_T, g⟫`, extends `∫ f̄ g dσ` from continuous
  functions (`cliffordSphereInnerL2_sphereContinuousL2`) and has scalar part `⟪f, g⟫`, and
  `(f, g) = ∑_k ((P(k) f, P(k) g) + (Q(k) f, Q(k) g))`, the series converging in the coordinates
  of `Cl_{0,n}`.  The projections are right `Cl_{0,n}`-linear
  (`sphericalMonogenicProjection_sphereMulRightL2`), which reduces each coordinate to the real
  identity.
* `cliffordSphericalHarmonicProjection_sphereRestrictL2` — **the `L²` projections on restricted
  polynomials**: with `S(k)` the projection onto the Clifford-valued `H_k`,
  `S(k) (P|_S) = (sphereHarmonicComponent n k P)|_S`, the degree-`k` harmonic Fischer part of `P`
  after folding `|x|² = 1`; `S(k + 1) = P(k + 1) + Q(k)`
  (`cliffordSphericalHarmonicProjection_succ_apply`, [DSS92, p. 165]); and for a harmonic `h` of
  degree `k + 1`, `P(k + 1) (h|_S)` and `Q(k) (h|_S)` are the restrictions of its polynomial
  Fischer pieces `M_{k+1}` and `x M_k`
  (`sphericalMonogenicProjection_sphereRestrictL2_homogeneousHarmonic`, `…Position…`).
* `smul_sphericalMonogenicProjection_sphereRestrictL2_of_mem`,
  `smul_sphericalMonogenicPositionProjection_sphereRestrictL2_of_mem` — **[DSS92, II.1.3,
  Corollary 1.3.3, pp. 163–164]**, `(2k + m − 1) P_k S_k = (k + m − 1 − Γ) S_k` and
  `(2k + m − 1) Q_{k−1} S_k = (k + Γ) S_k`, with the polynomial angular operator `Γ`
  (`polynomialAngular`) on a harmonic polynomial, restricted; so on the dense subspace of
  restricted polynomials `P(k) = (k + m − 1 − Γ)/(2k + m − 1) S(k)` and
  `Q(k) = (k + 1 + Γ)/(2k + m + 1) S(k + 1)` (`sphericalMonogenicProjection_sphereRestrictL2`,
  `sphericalMonogenicPositionProjection_sphereRestrictL2`, [DSS92, p. 165]).  Route: uniqueness
  of Hilbert-sum expansions, and the eigenvalues `−k`, `k + n − 1` of `Γ` on the Fischer pieces
  (`Polynomial/Angular.lean`).

## Hypotheses

None, except where a denominator is inverted.  The multiplied-out forms hold for every `n` and
`k`: for `n = 0` the space is a point.  `P(k) = (k + m − 1 − Γ)/(2k + m − 1) S(k)` needs
`2k + n − 2 ≠ 0`, which for `n ≥ 1` excludes only `k = 0`, `n = 2`, where the source's fraction
is `0/0` (and `P(0) = S(0)`, `cliffordSphericalHarmonicProjection_zero_apply`); the `Q(k)` form
needs `n ≥ 1`.  The identification of `ω M_{k−1}` with the source's `M⁻(k − 1)` needs `n ≥ 2`
(`mem_sphericalMonogenicPositionL2_iff`), but no statement here uses it.

## What is not here

`Γ` is applied to polynomials here; on `L²(σ; Cl_{0,n})`, self-adjoint with its spectral
decomposition [DSS92, II.1.3, pp. 166–167], it is `Spherical/SphericalDiracL2.lean`.  `Q(k) = −Ω P(k) Ω` (`Ω f = ω f`) is proved in
`Spherical/OmegaMultiplication.lean`.  The Clifford-valued Parseval identity
converges in coordinates because `Cl_{0,n}` carries no norm in this library.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## Unitary Clifford numbers act isometrically on the Euclidean coordinates -/

/-- The coordinates of `Cl_{0,n}` in the monomial basis, with the Euclidean norm: the codomain of
`CliffordSphereL2 n`. -/
def cliffordEuclideanCoord (n : ℕ) :
    EuclideanCliffordAlgebra n ≃ₗ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  (euclideanCliffordCoordinateEquiv n).trans (cliffordCoordinatesEuclideanEquiv n).toLinearEquiv

/-- Unfolding `cliffordEuclideanCoord`; true by `rfl`. -/
theorem cliffordEuclideanCoord_apply (a : EuclideanCliffordAlgebra n) :
    cliffordEuclideanCoord n a =
      cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n a) :=
  rfl

/-- The Euclidean inner product of coordinates is `[ā b]₀`. -/
theorem inner_cliffordEuclideanCoord (a b : EuclideanCliffordAlgebra n) :
    inner ℝ (cliffordEuclideanCoord n a) (cliffordEuclideanCoord n b) =
      cliffordScalarCoord n (cliffordConj a * b) :=
  inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv a b

/-- Left multiplication by a unitary Clifford number, `ū u = u ū = 1`, as a linear equivalence. -/
def cliffordMulLeftEquiv (u : unitary (EuclideanCliffordAlgebra n)) :
    EuclideanCliffordAlgebra n ≃ₗ[ℝ] EuclideanCliffordAlgebra n :=
  LinearEquiv.ofLinearMap (LinearMap.mulLeft ℝ (u : EuclideanCliffordAlgebra n))
    (LinearMap.mulLeft ℝ (star (u : EuclideanCliffordAlgebra n)))
    (LinearMap.ext fun a => by
      simp [← mul_assoc, Unitary.mul_star_self_of_mem u.2])
    (LinearMap.ext fun a => by
      simp [← mul_assoc, Unitary.star_mul_self_of_mem u.2])

/-- Right multiplication by a unitary Clifford number, as a linear equivalence. -/
def cliffordMulRightEquiv (u : unitary (EuclideanCliffordAlgebra n)) :
    EuclideanCliffordAlgebra n ≃ₗ[ℝ] EuclideanCliffordAlgebra n :=
  LinearEquiv.ofLinearMap (LinearMap.mulRight ℝ (u : EuclideanCliffordAlgebra n))
    (LinearMap.mulRight ℝ (star (u : EuclideanCliffordAlgebra n)))
    (LinearMap.ext fun a => by
      simp [mul_assoc, Unitary.star_mul_self_of_mem u.2])
    (LinearMap.ext fun a => by
      simp [mul_assoc, Unitary.mul_star_self_of_mem u.2])

/-- **Left multiplication by a unitary Clifford number is an isometry of the coordinates**:
`[(u a)‾ (u b)]₀ = [ā ū u b]₀ = [ā b]₀`. -/
def cliffordMulLeftIsometry (u : unitary (EuclideanCliffordAlgebra n)) :
    EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  LinearEquiv.isometryOfInner
    (((cliffordEuclideanCoord n).symm.trans (cliffordMulLeftEquiv u)).trans
      (cliffordEuclideanCoord n))
    fun v w => by
      obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord n).surjective v
      obtain ⟨b, rfl⟩ := (cliffordEuclideanCoord n).surjective w
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, cliffordMulLeftEquiv,
        LinearEquiv.coe_ofLinearMap, LinearMap.mulLeft_apply, inner_cliffordEuclideanCoord]
      rw [cliffordConj_mul, cliffordConj_eq_star (u : EuclideanCliffordAlgebra n), mul_assoc,
        ← mul_assoc (star _) (u : EuclideanCliffordAlgebra n) b,
        Unitary.star_mul_self_of_mem u.2, one_mul]

/-- **Right multiplication by a unitary Clifford number is an isometry of the coordinates**:
`[(a u)‾ (b u)]₀ = [ū ā b u]₀ = [ā b u ū]₀ = [ā b]₀`, the scalar part being a trace. -/
def cliffordMulRightIsometry (u : unitary (EuclideanCliffordAlgebra n)) :
    EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  LinearEquiv.isometryOfInner
    (((cliffordEuclideanCoord n).symm.trans (cliffordMulRightEquiv u)).trans
      (cliffordEuclideanCoord n))
    fun v w => by
      obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord n).surjective v
      obtain ⟨b, rfl⟩ := (cliffordEuclideanCoord n).surjective w
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, cliffordMulRightEquiv,
        LinearEquiv.coe_ofLinearMap, LinearMap.mulRight_apply, inner_cliffordEuclideanCoord]
      rw [cliffordConj_mul, cliffordConj_eq_star (u : EuclideanCliffordAlgebra n), mul_assoc,
        cliffordScalarCoord_mul_comm, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem u.2,
        mul_one]

/-- The value of `cliffordMulLeftIsometry` on coordinates: the coordinates of `u a`. -/
theorem cliffordMulLeftIsometry_cliffordEuclideanCoord (u : unitary (EuclideanCliffordAlgebra n))
    (a : EuclideanCliffordAlgebra n) :
    cliffordMulLeftIsometry u (cliffordEuclideanCoord n a) =
      cliffordEuclideanCoord n ((u : EuclideanCliffordAlgebra n) * a) := by
  simp [cliffordMulLeftIsometry, cliffordMulLeftEquiv]

/-- The value of `cliffordMulRightIsometry` on coordinates: the coordinates of `a u`. -/
theorem cliffordMulRightIsometry_cliffordEuclideanCoord (u : unitary (EuclideanCliffordAlgebra n))
    (a : EuclideanCliffordAlgebra n) :
    cliffordMulRightIsometry u (cliffordEuclideanCoord n a) =
      cliffordEuclideanCoord n (a * (u : EuclideanCliffordAlgebra n)) := by
  simp [cliffordMulRightIsometry, cliffordMulRightEquiv]

/-- An element of `Spin` is a unitary Clifford number: `s̄ s = s s̄ = 1`. -/
def spinUnitary (s : spinGroup (euclideanQuadraticForm n)) : unitary (EuclideanCliffordAlgebra n) :=
  ⟨s, Unitary.mem_iff.2
    ⟨pinGroup.star_mul_self_of_mem s.2.1, pinGroup.mul_star_self_of_mem s.2.1⟩⟩

/-- The Clifford number of `spinUnitary s` is `s`; true by `rfl`. -/
@[simp]
theorem coe_spinUnitary (s : spinGroup (euclideanQuadraticForm n)) :
    (spinUnitary s : EuclideanCliffordAlgebra n) = s :=
  rfl

/-- The monomial `e_T` as a unitary Clifford number. -/
def monomialUnitary (T : Finset (Fin n)) : unitary (EuclideanCliffordAlgebra n) :=
  ⟨euclideanCliffordMonomial n T, Unitary.mem_iff.2
    ⟨by rw [← cliffordConj_eq_star]; exact cliffordConj_euclideanCliffordMonomial_mul_self T,
      by rw [← cliffordConj_eq_star]; exact euclideanCliffordMonomial_mul_cliffordConj_self T⟩⟩

/-- The Clifford number of `monomialUnitary T` is `e_T`; true by `rfl`. -/
@[simp]
theorem coe_monomialUnitary (T : Finset (Fin n)) :
    (monomialUnitary T : EuclideanCliffordAlgebra n) = euclideanCliffordMonomial n T :=
  rfl

/-- **The `e_T`-coordinate of `c` is `[ē_T c]₀`**: `euclideanCliffordBasis_repr_eq_cliffordScalarCoord`
in the coordinates `euclideanCliffordCoordinateEquiv`. -/
theorem euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord
    (c : EuclideanCliffordAlgebra n) (T : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n c T =
      cliffordScalarCoord n (cliffordConj (euclideanCliffordMonomial n T) * c) :=
  euclideanCliffordBasis_repr_eq_cliffordScalarCoord c T

/-! ## Composition in `L²` with isometries of the codomain and of the sphere -/

section LpComp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Composition with a linear isometry of the codomain is a linear isometry of `L²`. -/
def lpCompLinearIsometry (L : E →ₗᵢ[ℝ] E) : Lp E 2 μ →ₗᵢ[ℝ] Lp E 2 μ where
  toLinearMap := (L.toContinuousLinearMap.compLpL 2 μ).toLinearMap
  norm_map' f := by
    change ‖L.toContinuousLinearMap.compLpL 2 μ f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _)
      (Lp.aestronglyMeasurable f)]
    filter_upwards [L.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) f] with x hx
    rw [hx]
    exact L.norm_map _

/-- The class `L ∘ f` is represented by `L ∘ f`. -/
theorem lpCompLinearIsometry_ae_eq (L : E →ₗᵢ[ℝ] E) (f : Lp E 2 μ) :
    lpCompLinearIsometry L f =ᵐ[μ] fun x => L (f x) :=
  L.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := μ) f

/-- Composition with a linear isometry equivalence of the codomain is a linear isometry
equivalence of `L²`. -/
def lpCompLinearIsometryEquiv (L : E ≃ₗᵢ[ℝ] E) : Lp E 2 μ ≃ₗᵢ[ℝ] Lp E 2 μ :=
  LinearIsometryEquiv.ofSurjective (lpCompLinearIsometry L.toLinearIsometry) fun g =>
    ⟨lpCompLinearIsometry L.symm.toLinearIsometry g, Lp.ext (by
      filter_upwards [lpCompLinearIsometry_ae_eq L.toLinearIsometry
        (lpCompLinearIsometry L.symm.toLinearIsometry g),
        lpCompLinearIsometry_ae_eq L.symm.toLinearIsometry g] with x h1 h2
      rw [h1, h2]
      simp)⟩

/-- The class `L ∘ f` is represented by `L ∘ f`. -/
theorem lpCompLinearIsometryEquiv_ae_eq (L : E ≃ₗᵢ[ℝ] E) (f : Lp E 2 μ) :
    lpCompLinearIsometryEquiv L f =ᵐ[μ] fun x => L (f x) :=
  lpCompLinearIsometry_ae_eq L.toLinearIsometry f

end LpComp

/-- **`f ↦ L ∘ f ∘ A` on `L²(σ; Cl_{0,n})`**, for a linear isometry `L` of the coordinates and
`A ∈ O(n)`: a linear isometry, `σ` being rotation invariant. -/
def sphereTransformL2
    (L : EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : CliffordSphereL2 n →ₗᵢ[ℝ] CliffordSphereL2 n :=
  (lpCompLinearIsometry (μ := sphereMeasure n) L.toLinearIsometry).comp
    (Lp.compMeasurePreservingₗᵢ ℝ (orthogonalSphereHomeomorph A)
      (measurePreserving_orthogonalSphereHomeomorph A))

/-- The class `sphereTransformL2 L A f` is represented by `ω ↦ L (f (A ω))`. -/
theorem sphereTransformL2_ae_eq
    (L : EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : CliffordSphereL2 n) :
    sphereTransformL2 L A f =ᵐ[sphereMeasure n]
      fun ω => L (f (orthogonalSphereHomeomorph A ω)) := by
  filter_upwards [lpCompLinearIsometry_ae_eq (μ := sphereMeasure n) L.toLinearIsometry
      (Lp.compMeasurePreserving (orthogonalSphereHomeomorph A)
        (measurePreserving_orthogonalSphereHomeomorph A) f),
    Lp.coeFn_compMeasurePreserving f (measurePreserving_orthogonalSphereHomeomorph A)]
    with ω h₁ h₂
  refine h₁.trans ?_
  rw [h₂]
  rfl

/-- Composition of transforms: `(L₁, A₁) ∘ (L₂, A₂) = (L₁ L₂, A₂ A₁)`. -/
theorem sphereTransformL2_sphereTransformL2
    (L₁ L₂ : EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)))
    (A₁ A₂ : Matrix.orthogonalGroup (Fin n) ℝ) (f : CliffordSphereL2 n) :
    sphereTransformL2 L₁ A₁ (sphereTransformL2 L₂ A₂ f) =
      sphereTransformL2 (L₂.trans L₁) (A₂ * A₁) f := by
  apply Lp.ext
  filter_upwards [sphereTransformL2_ae_eq L₁ A₁ (sphereTransformL2 L₂ A₂ f),
    (measurePreserving_orthogonalSphereHomeomorph A₁).quasiMeasurePreserving.ae_eq_comp
      (sphereTransformL2_ae_eq L₂ A₂ f),
    sphereTransformL2_ae_eq (L₂.trans L₁) (A₂ * A₁) f] with ω h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃, orthogonalSphereHomeomorph_mul]
  rfl

/-- The identity transform. -/
theorem sphereTransformL2_refl_one (f : CliffordSphereL2 n) :
    sphereTransformL2 (LinearIsometryEquiv.refl ℝ _) 1 f = f := by
  apply Lp.ext
  filter_upwards [sphereTransformL2_ae_eq (LinearIsometryEquiv.refl ℝ _) 1 f] with ω h
  rw [h, orthogonalSphereHomeomorph_one]
  rfl

/-- Transforms are onto: `(L, A)` is undone by `(L⁻¹, A⁻¹)`. -/
theorem sphereTransformL2_surjective
    (L : EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : Function.Surjective (sphereTransformL2 L A) :=
  fun f => ⟨sphereTransformL2 L.symm A⁻¹ f, by
    rw [sphereTransformL2_sphereTransformL2, LinearIsometryEquiv.symm_trans_self, inv_mul_cancel,
      sphereTransformL2_refl_one]⟩

/-- A transform of a continuous function is the continuous function transformed pointwise. -/
theorem sphereTransformL2_sphereContinuousL2
    (L : EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {F G : C(unitSphere n, EuclideanCliffordCoordinates n)}
    (h : ∀ ω, cliffordCoordinatesEuclideanEquiv n (G ω) =
      L (cliffordCoordinatesEuclideanEquiv n (F (orthogonalSphereHomeomorph A ω)))) :
    sphereTransformL2 L A (sphereContinuousL2 n F) = sphereContinuousL2 n G := by
  apply Lp.ext
  filter_upwards [sphereTransformL2_ae_eq L A (sphereContinuousL2 n F),
    (measurePreserving_orthogonalSphereHomeomorph A).quasiMeasurePreserving.ae_eq_comp
      (sphereContinuousL2_ae_eq F),
    sphereContinuousL2_ae_eq (n := n) G] with ω h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₂, h₃, h]

/-- A transform of a restricted polynomial is a restricted polynomial, when the restrictions are
related pointwise. -/
theorem sphereTransformL2_sphereRestrictL2
    (L : EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {P Q : CliffordPolynomial n}
    (h : ∀ ω, cliffordEuclideanCoord n (sphereRestrict n Q ω) =
      L (cliffordEuclideanCoord n (sphereRestrict n P (orthogonalSphereHomeomorph A ω)))) :
    sphereTransformL2 L A (sphereRestrictL2 n P) = sphereRestrictL2 n Q :=
  sphereTransformL2_sphereContinuousL2 L A h

/-- The transform as a linear isometry equivalence of `L²(σ; Cl_{0,n})`. -/
def sphereTransformL2Equiv
    (L : EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) : CliffordSphereL2 n ≃ₗᵢ[ℝ] CliffordSphereL2 n :=
  LinearIsometryEquiv.ofSurjective (sphereTransformL2 L A) (sphereTransformL2_surjective L A)

/-- The equivalence is the transform; true by `rfl`. -/
@[simp]
theorem sphereTransformL2Equiv_apply
    (L : EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : CliffordSphereL2 n) :
    sphereTransformL2Equiv L A f = sphereTransformL2 L A f :=
  rfl

/-! ## A unitary preserving a closed subspace commutes with its projection -/

/-- **A unitary operator mapping a closed subspace onto itself commutes with the orthogonal
projection onto it.** -/
theorem starProjection_linearIsometryEquiv_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : E ≃ₗᵢ[ℝ] E) {V : Submodule ℝ E} [V.HasOrthogonalProjection]
    (hV : V.map (U.toLinearEquiv : E →ₗ[ℝ] E) = V) (x : E) :
    V.starProjection (U x) = U (V.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · exact (SetLike.ext_iff.1 hV _).1 (Submodule.mem_map_of_mem (V.starProjection_apply_mem x))
  · obtain ⟨w', hw', rfl⟩ := (SetLike.ext_iff.1 hV w).2 hw
    change inner ℝ (U x - U (V.starProjection x)) (U w') = 0
    rw [← map_sub, U.inner_map_map]
    exact Submodule.inner_left_of_mem_orthogonal hw' (V.sub_starProjection_mem_orthogonal x)

/-- The orthogonal projection only depends on the subspace. -/
theorem starProjection_apply_of_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U W : Submodule ℝ E} [U.HasOrthogonalProjection] [W.HasOrthogonalProjection] (h : U = W)
    (x : E) : U.starProjection x = W.starProjection x := by
  subst h
  rfl

/-- A transform maps a subspace onto itself as soon as it and its inverse map it into itself. -/
theorem map_sphereTransformL2Equiv_eq
    (L : EuclideanSpace ℝ (Finset (Fin n)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin n)))
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {V : Submodule ℝ (CliffordSphereL2 n)}
    (h : ∀ f ∈ V, sphereTransformL2 L A f ∈ V) (h' : ∀ f ∈ V, sphereTransformL2 L.symm A⁻¹ f ∈ V) :
    V.map ((sphereTransformL2Equiv L A).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) = V := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf => h f hf) fun f hf => ?_
  refine ⟨sphereTransformL2 L.symm A⁻¹ f, h' f hf, ?_⟩
  change sphereTransformL2 L A (sphereTransformL2 L.symm A⁻¹ f) = f
  rw [sphereTransformL2_sphereTransformL2, LinearIsometryEquiv.symm_trans_self, inv_mul_cancel,
    sphereTransformL2_refl_one]

/-! ## `Spin` on `L²(S^{n−1}; Cl_{0,n})` -/

/-- `A_{st} = A_t A_s`: the conjugation matrix reverses products (`spinMatrix_mul`). -/
theorem spinOrthogonal_mul (s t : spinGroup (euclideanQuadraticForm n)) :
    spinOrthogonal (s * t) = spinOrthogonal t * spinOrthogonal s :=
  Subtype.ext (by
    change Matrix.of (spinMatrix (s * t)) = Matrix.of (spinMatrix t) * Matrix.of (spinMatrix s)
    rw [spinMatrix_mul, of_matrixMul])

/-- `A_1 = 1`. -/
theorem spinOrthogonal_one : spinOrthogonal (1 : spinGroup (euclideanQuadraticForm n)) = 1 :=
  Subtype.ext (by
    change Matrix.of (spinMatrix 1) = 1
    rw [spinMatrix_one, of_idMatrix])

/-- **The `Spin` action on `L²(S^{n−1}; Cl_{0,n})`**, `L(s) f(ω) = s f(s̄ ω s)`
([DSS92, II.1.11.1, p. 208]), as a linear isometry equivalence of `CliffordSphereL2 n`: a unitary
operator. -/
def sphereSpinL2 (s : spinGroup (euclideanQuadraticForm n)) :
    CliffordSphereL2 n ≃ₗᵢ[ℝ] CliffordSphereL2 n :=
  sphereTransformL2Equiv (cliffordMulLeftIsometry (spinUnitary s)) (spinOrthogonal s)

/-- The class `L(s) f` is represented by `ω ↦ s f(s̄ ω s)`, in coordinates. -/
theorem sphereSpinL2_ae_eq (s : spinGroup (euclideanQuadraticForm n)) (f : CliffordSphereL2 n) :
    sphereSpinL2 s f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n ((s : EuclideanCliffordAlgebra n) *
        (cliffordEuclideanCoord n).symm (f (orthogonalSphereHomeomorph (spinOrthogonal s) ω))) := by
  filter_upwards [sphereTransformL2_ae_eq (cliffordMulLeftIsometry (spinUnitary s))
    (spinOrthogonal s) f] with ω h
  rw [sphereSpinL2, sphereTransformL2Equiv_apply, h]
  conv_lhs => rw [← LinearEquiv.apply_symm_apply (cliffordEuclideanCoord n) (f _)]
  rw [cliffordMulLeftIsometry_cliffordEuclideanCoord]
  rfl

/-- **`L(s)` is unitary on `L²(S^{n−1}; Cl_{0,n})`**: `⟪L(s) f, L(s) g⟫ = ⟪f, g⟫` for all
`f`, `g` ([DSS92, II.1.11.1, p. 209]). -/
theorem inner_sphereSpinL2 (s : spinGroup (euclideanQuadraticForm n)) (f g : CliffordSphereL2 n) :
    inner ℝ (sphereSpinL2 s f) (sphereSpinL2 s g) = inner ℝ f g :=
  (sphereSpinL2 s).inner_map_map f g

/-- `‖L(s) f‖ = ‖f‖`. -/
theorem norm_sphereSpinL2 (s : spinGroup (euclideanQuadraticForm n)) (f : CliffordSphereL2 n) :
    ‖sphereSpinL2 s f‖ = ‖f‖ :=
  (sphereSpinL2 s).norm_map f

/-- **`L(s t) = L(s) L(t)`** on `L²(S^{n−1}; Cl_{0,n})`: a left action. -/
theorem sphereSpinL2_mul (s t : spinGroup (euclideanQuadraticForm n)) (f : CliffordSphereL2 n) :
    sphereSpinL2 (s * t) f = sphereSpinL2 s (sphereSpinL2 t f) := by
  simp only [sphereSpinL2, sphereTransformL2Equiv_apply]
  rw [sphereTransformL2_sphereTransformL2, spinOrthogonal_mul]
  congr 2
  refine LinearIsometryEquiv.ext fun v => ?_
  obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord n).surjective v
  rw [LinearIsometryEquiv.trans_apply, cliffordMulLeftIsometry_cliffordEuclideanCoord,
    cliffordMulLeftIsometry_cliffordEuclideanCoord, cliffordMulLeftIsometry_cliffordEuclideanCoord,
    ← mul_assoc]
  rfl

/-- `L(1) = 1` on `L²(S^{n−1}; Cl_{0,n})`. -/
theorem sphereSpinL2_one (f : CliffordSphereL2 n) :
    sphereSpinL2 (1 : spinGroup (euclideanQuadraticForm n)) f = f := by
  have hL : cliffordMulLeftIsometry (spinUnitary (1 : spinGroup (euclideanQuadraticForm n))) =
      LinearIsometryEquiv.refl ℝ _ := by
    refine LinearIsometryEquiv.ext fun v => ?_
    obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord n).surjective v
    rw [cliffordMulLeftIsometry_cliffordEuclideanCoord]
    exact congrArg _ (one_mul a)
  simp only [sphereSpinL2, sphereTransformL2Equiv_apply]
  rw [hL, spinOrthogonal_one, sphereTransformL2_refl_one]

/-- **On restricted polynomials the `L²` action is the polynomial one**: `L(s) (P|_S) =
(L(s) P)|_S`. -/
theorem sphereSpinL2_sphereRestrictL2 (s : spinGroup (euclideanQuadraticForm n))
    (P : CliffordPolynomial n) :
    sphereSpinL2 s (sphereRestrictL2 n P) = sphereRestrictL2 n (spinActionLinear s P) := by
  refine sphereTransformL2_sphereRestrictL2 _ _ fun ω => ?_
  rw [cliffordMulLeftIsometry_cliffordEuclideanCoord, sphereRestrict_spinActionLinear]
  rfl

/-- `L(s)` maps the degree-`k` spherical monogenics `M_k` of `L²(σ; Cl_{0,n})` into themselves. -/
theorem sphereSpinL2_mem_sphericalMonogenicL2 (s : spinGroup (euclideanQuadraticForm n)) {k : ℕ}
    {f : CliffordSphereL2 n} (hf : f ∈ sphericalMonogenicL2 n k) :
    sphereSpinL2 s f ∈ sphericalMonogenicL2 n k := by
  obtain ⟨P, hP, rfl⟩ := hf
  rw [sphereSpinL2_sphereRestrictL2]
  exact Submodule.mem_map_of_mem (spinActionLinear_mem_homogeneousMonogenicSubmodule s hP)

/-- `L(s)` maps the position images `ω M_k` of `L²(σ; Cl_{0,n})` into themselves. -/
theorem sphereSpinL2_mem_sphericalMonogenicPositionL2 (s : spinGroup (euclideanQuadraticForm n))
    {k : ℕ} {f : CliffordSphereL2 n} (hf : f ∈ sphericalMonogenicPositionL2 n k) :
    sphereSpinL2 s f ∈ sphericalMonogenicPositionL2 n k := by
  obtain ⟨P, hP, rfl⟩ := hf
  rw [sphereSpinL2_sphereRestrictL2]
  exact Submodule.mem_map_of_mem (spinActionLinear_mem_homogeneousMonogenicPositionSubmodule s hP)

/-- The inverse of `L(s)` is `L(s⁻¹)`. -/
theorem sphereSpinL2_symm_apply (s : spinGroup (euclideanQuadraticForm n))
    (f : CliffordSphereL2 n) : (sphereSpinL2 s).symm f = sphereSpinL2 s⁻¹ f := by
  rw [LinearIsometryEquiv.symm_apply_eq, ← sphereSpinL2_mul, mul_inv_cancel, sphereSpinL2_one]

/-- A subspace carried into itself by every `L(s)` is carried onto itself. -/
theorem map_sphereSpinL2_eq {V : Submodule ℝ (CliffordSphereL2 n)}
    (h : ∀ (s : spinGroup (euclideanQuadraticForm n)), ∀ f ∈ V, sphereSpinL2 s f ∈ V)
    (s : spinGroup (euclideanQuadraticForm n)) :
    V.map ((sphereSpinL2 s).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) = V := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf => h s f hf) fun f hf => ?_
  refine ⟨sphereSpinL2 s⁻¹ f, h s⁻¹ f hf, ?_⟩
  change sphereSpinL2 s (sphereSpinL2 s⁻¹ f) = f
  rw [← sphereSpinL2_mul, mul_inv_cancel, sphereSpinL2_one]

/-- **`Spin` maps the spherical monogenics `M_k` of `L²(σ; Cl_{0,n})` onto themselves.** -/
theorem map_sphereSpinL2_sphericalMonogenicL2 (s : spinGroup (euclideanQuadraticForm n)) (k : ℕ) :
    (sphericalMonogenicL2 n k).map ((sphereSpinL2 s).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) =
      sphericalMonogenicL2 n k :=
  map_sphereSpinL2_eq (fun t _ hf => sphereSpinL2_mem_sphericalMonogenicL2 t hf) s

/-- **`Spin` maps the position images `ω M_k` of `L²(σ; Cl_{0,n})` onto themselves.** -/
theorem map_sphereSpinL2_sphericalMonogenicPositionL2 (s : spinGroup (euclideanQuadraticForm n))
    (k : ℕ) :
    (sphericalMonogenicPositionL2 n k).map
        ((sphereSpinL2 s).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) =
      sphericalMonogenicPositionL2 n k :=
  map_sphereSpinL2_eq (fun t _ hf => sphereSpinL2_mem_sphericalMonogenicPositionL2 t hf) s

/-- **`L(s)` commutes with `P(k)`**: `P(k) L(s) = L(s) P(k)`, the projection onto `M_k` being
`Spin`-equivariant. -/
theorem sphericalMonogenicProjection_sphereSpinL2 (s : spinGroup (euclideanQuadraticForm n))
    (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n k (sphereSpinL2 s f) =
      sphereSpinL2 s (sphericalMonogenicProjection n k f) :=
  starProjection_linearIsometryEquiv_apply _ (map_sphereSpinL2_sphericalMonogenicL2 s k) f

/-- **`L(s)` commutes with `Q(k)`.** -/
theorem sphericalMonogenicPositionProjection_sphereSpinL2
    (s : spinGroup (euclideanQuadraticForm n)) (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n k (sphereSpinL2 s f) =
      sphereSpinL2 s (sphericalMonogenicPositionProjection n k f) :=
  starProjection_linearIsometryEquiv_apply _ (map_sphereSpinL2_sphericalMonogenicPositionL2 s k) f

/-! ## `O(n)` on `L²(S^{n−1}; Cl_{0,n})` -/

/-- **The action of `A ∈ O(n)` on `L²(S^{n−1}; Cl_{0,n})`**, `f ↦ f ∘ A⁻¹` coordinatewise, as a
linear isometry equivalence: a unitary operator. -/
def sphereOrthogonalL2 (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    CliffordSphereL2 n ≃ₗᵢ[ℝ] CliffordSphereL2 n :=
  sphereTransformL2Equiv (LinearIsometryEquiv.refl ℝ _) A⁻¹

/-- The class `A · f` is represented by `f ∘ A⁻¹`. -/
theorem sphereOrthogonalL2_ae_eq (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : CliffordSphereL2 n) :
    sphereOrthogonalL2 A f =ᵐ[sphereMeasure n] fun ω => f (orthogonalSphereHomeomorph A⁻¹ ω) :=
  sphereTransformL2_ae_eq _ _ f

/-- **The `O(n)` action is unitary**: `⟪A · f, A · g⟫ = ⟪f, g⟫`. -/
theorem inner_sphereOrthogonalL2 (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : CliffordSphereL2 n) :
    inner ℝ (sphereOrthogonalL2 A f) (sphereOrthogonalL2 A g) = inner ℝ f g :=
  (sphereOrthogonalL2 A).inner_map_map f g

/-- `(A B) · f = A · (B · f)`: a left action. -/
theorem sphereOrthogonalL2_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ) (f : CliffordSphereL2 n) :
    sphereOrthogonalL2 (A * B) f = sphereOrthogonalL2 A (sphereOrthogonalL2 B f) := by
  simp only [sphereOrthogonalL2, sphereTransformL2Equiv_apply]
  rw [sphereTransformL2_sphereTransformL2, mul_inv_rev]
  rfl

/-- `1 · f = f`. -/
theorem sphereOrthogonalL2_one (f : CliffordSphereL2 n) : sphereOrthogonalL2 1 f = f := by
  simp only [sphereOrthogonalL2, sphereTransformL2Equiv_apply, inv_one]
  exact sphereTransformL2_refl_one f

/-- On restricted polynomials the `L²` action is the polynomial one: `A · (P|_S) = (A · P)|_S`. -/
theorem sphereOrthogonalL2_sphereRestrictL2 (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (P : CliffordPolynomial n) :
    sphereOrthogonalL2 A (sphereRestrictL2 n P) = sphereRestrictL2 n (orthogonalAction A P) := by
  refine sphereTransformL2_sphereRestrictL2 _ _ fun ω => ?_
  rw [sphereRestrict_orthogonalAction]
  rfl

/-- `O(n)` maps the Clifford-valued spherical harmonics `H_k` of `L²(σ; Cl_{0,n})` into
themselves. -/
theorem sphereOrthogonalL2_mem_cliffordSphericalHarmonicL2 (A : Matrix.orthogonalGroup (Fin n) ℝ)
    {k : ℕ} {f : CliffordSphereL2 n} (hf : f ∈ cliffordSphericalHarmonicL2 n k) :
    sphereOrthogonalL2 A f ∈ cliffordSphericalHarmonicL2 n k := by
  obtain ⟨P, hP, rfl⟩ := hf
  rw [sphereOrthogonalL2_sphereRestrictL2]
  exact Submodule.mem_map_of_mem (orthogonalAction_mem_homogeneousHarmonicSubmodule A hP)

/-- **`O(n)` maps the Clifford-valued spherical harmonics `H_k` onto themselves.** -/
theorem map_sphereOrthogonalL2_cliffordSphericalHarmonicL2 (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (k : ℕ) :
    (cliffordSphericalHarmonicL2 n k).map
        ((sphereOrthogonalL2 A).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) =
      cliffordSphericalHarmonicL2 n k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf =>
    sphereOrthogonalL2_mem_cliffordSphericalHarmonicL2 A hf) fun f hf => ?_
  refine ⟨sphereOrthogonalL2 A⁻¹ f, sphereOrthogonalL2_mem_cliffordSphericalHarmonicL2 A⁻¹ hf, ?_⟩
  change sphereOrthogonalL2 A (sphereOrthogonalL2 A⁻¹ f) = f
  rw [← sphereOrthogonalL2_mul, mul_inv_cancel, sphereOrthogonalL2_one]

/-- **`O(n)` commutes with the Clifford-valued `S(k)`**, the projection onto `H_k`. -/
theorem starProjection_cliffordSphericalHarmonicL2_sphereOrthogonalL2
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (k : ℕ) (f : CliffordSphereL2 n) :
    (cliffordSphericalHarmonicL2 n k).starProjection (sphereOrthogonalL2 A f) =
      sphereOrthogonalL2 A ((cliffordSphericalHarmonicL2 n k).starProjection f) :=
  starProjection_linearIsometryEquiv_apply _
    (map_sphereOrthogonalL2_cliffordSphericalHarmonicL2 A k) f

/-! ## Right multiplication by a unitary constant -/

/-- Restriction intertwines right multiplication by a constant. -/
theorem sphereRestrict_polynomialRightMul (a : EuclideanCliffordAlgebra n)
    (P : CliffordPolynomial n) (u : unitSphere n) :
    sphereRestrict n (polynomialRightMul a P) u = sphereRestrict n P u * a := by
  rw [sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_polynomialRightMul]

/-- Right multiplication `f ↦ f u` by a unitary constant on `L²(S^{n−1}; Cl_{0,n})`: a unitary
operator. -/
def sphereMulRightL2 (u : unitary (EuclideanCliffordAlgebra n)) :
    CliffordSphereL2 n ≃ₗᵢ[ℝ] CliffordSphereL2 n :=
  sphereTransformL2Equiv (cliffordMulRightIsometry u) 1

/-- The inverse of right multiplication by `u` is right multiplication by `ū`. -/
theorem cliffordMulRightIsometry_symm (u : unitary (EuclideanCliffordAlgebra n)) :
    (cliffordMulRightIsometry u).symm = cliffordMulRightIsometry (star u) := by
  refine LinearIsometryEquiv.ext fun v => ?_
  rw [LinearIsometryEquiv.symm_apply_eq]
  obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord n).surjective v
  rw [cliffordMulRightIsometry_cliffordEuclideanCoord,
    cliffordMulRightIsometry_cliffordEuclideanCoord, Unitary.coe_star, mul_assoc,
    Unitary.star_mul_self_of_mem u.2, mul_one]

/-- On restricted polynomials, right multiplication is the polynomial one. -/
theorem sphereMulRightL2_sphereRestrictL2 (u : unitary (EuclideanCliffordAlgebra n))
    (P : CliffordPolynomial n) :
    sphereMulRightL2 u (sphereRestrictL2 n P) =
      sphereRestrictL2 n (polynomialRightMul (u : EuclideanCliffordAlgebra n) P) := by
  refine sphereTransformL2_sphereRestrictL2 _ _ fun ω => ?_
  rw [orthogonalSphereHomeomorph_one, cliffordMulRightIsometry_cliffordEuclideanCoord,
    sphereRestrict_polynomialRightMul]

/-- Right multiplication commutes with multiplication by `ω`: `(ω P) u = ω (P u)` on the sphere. -/
theorem sphereMulRightL2_sphereRestrictL2_polynomialPosition
    (u : unitary (EuclideanCliffordAlgebra n)) (P : CliffordPolynomial n) :
    sphereMulRightL2 u (sphereRestrictL2 n (polynomialPosition P)) =
      sphereRestrictL2 n
        (polynomialPosition (polynomialRightMul (u : EuclideanCliffordAlgebra n) P)) := by
  refine sphereTransformL2_sphereRestrictL2 _ _ fun ω => ?_
  rw [orthogonalSphereHomeomorph_one, cliffordMulRightIsometry_cliffordEuclideanCoord,
    sphereRestrict_polynomialPosition, sphereRestrict_polynomialPosition]
  simp only [spherePosition, LinearMap.coe_mk, AddHom.coe_mk, sphereRestrict_polynomialRightMul,
    mul_assoc]

/-- Right multiplication by a unitary constant maps `M_k` into itself: the spherical monogenics
form a right `Cl_{0,n}`-module. -/
theorem sphereMulRightL2_mem_sphericalMonogenicL2 (u : unitary (EuclideanCliffordAlgebra n))
    {k : ℕ} {f : CliffordSphereL2 n} (hf : f ∈ sphericalMonogenicL2 n k) :
    sphereMulRightL2 u f ∈ sphericalMonogenicL2 n k := by
  obtain ⟨P, hP, rfl⟩ := hf
  rw [sphereMulRightL2_sphereRestrictL2]
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  exact Submodule.mem_map_of_mem ((mem_homogeneousMonogenicSubmodule _).2
    ⟨polynomialRightMul_mem_homogeneous _ hPh, hPm.polynomialRightMul _⟩)

/-- Right multiplication by a unitary constant maps `ω M_k` into itself. -/
theorem sphereMulRightL2_mem_sphericalMonogenicPositionL2
    (u : unitary (EuclideanCliffordAlgebra n)) {k : ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalMonogenicPositionL2 n k) :
    sphereMulRightL2 u f ∈ sphericalMonogenicPositionL2 n k := by
  obtain ⟨_, ⟨P, hP, rfl⟩, rfl⟩ := hf
  change sphereMulRightL2 u (sphereRestrictL2 n (polynomialPosition P)) ∈ _
  rw [sphereMulRightL2_sphereRestrictL2_polynomialPosition]
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  exact Submodule.mem_map_of_mem (Submodule.mem_map_of_mem ((mem_homogeneousMonogenicSubmodule _).2
    ⟨polynomialRightMul_mem_homogeneous _ hPh, hPm.polynomialRightMul _⟩))

/-- Right multiplication by `u` maps `M_k` onto itself. -/
theorem map_sphereMulRightL2_sphericalMonogenicL2 (u : unitary (EuclideanCliffordAlgebra n))
    (k : ℕ) :
    (sphericalMonogenicL2 n k).map
        ((sphereMulRightL2 u).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) =
      sphericalMonogenicL2 n k :=
  map_sphereTransformL2Equiv_eq _ _ (fun _ hf => sphereMulRightL2_mem_sphericalMonogenicL2 u hf)
    fun f hf => by
      rw [cliffordMulRightIsometry_symm, inv_one]
      exact sphereMulRightL2_mem_sphericalMonogenicL2 (star u) hf

/-- Right multiplication by `u` maps `ω M_k` onto itself. -/
theorem map_sphereMulRightL2_sphericalMonogenicPositionL2
    (u : unitary (EuclideanCliffordAlgebra n)) (k : ℕ) :
    (sphericalMonogenicPositionL2 n k).map
        ((sphereMulRightL2 u).toLinearEquiv : CliffordSphereL2 n →ₗ[ℝ] _) =
      sphericalMonogenicPositionL2 n k :=
  map_sphereTransformL2Equiv_eq _ _
    (fun _ hf => sphereMulRightL2_mem_sphericalMonogenicPositionL2 u hf) fun f hf => by
      rw [cliffordMulRightIsometry_symm, inv_one]
      exact sphereMulRightL2_mem_sphericalMonogenicPositionL2 (star u) hf

/-- **`P(k)` is right `Cl_{0,n}`-linear** for unitary constants: `P(k) (f u) = (P(k) f) u`. -/
theorem sphericalMonogenicProjection_sphereMulRightL2 (u : unitary (EuclideanCliffordAlgebra n))
    (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n k (sphereMulRightL2 u f) =
      sphereMulRightL2 u (sphericalMonogenicProjection n k f) :=
  starProjection_linearIsometryEquiv_apply _ (map_sphereMulRightL2_sphericalMonogenicL2 u k) f

/-- **`Q(k)` is right `Cl_{0,n}`-linear** for unitary constants. -/
theorem sphericalMonogenicPositionProjection_sphereMulRightL2
    (u : unitary (EuclideanCliffordAlgebra n)) (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n k (sphereMulRightL2 u f) =
      sphereMulRightL2 u (sphericalMonogenicPositionProjection n k f) :=
  starProjection_linearIsometryEquiv_apply _ (map_sphereMulRightL2_sphericalMonogenicPositionL2 u k)
    f

/-! ## The Clifford-valued pairing on `L²(S^{n−1}; Cl_{0,n})` and Parseval -/

/-- **The Clifford-valued pairing `(f, g) = ∫ f̄ g dσ` on `L²(S^{n−1}; Cl_{0,n})`**: its
`e_T`-coordinate is the real inner product `⟪f e_T, g⟫`, because
`[ā b]_T = [ē_T ā b]₀ = [(a e_T)‾ b]₀`
(`euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord`).
On continuous functions it is `sphereInner` (`cliffordSphereInnerL2_sphereContinuousL2`). -/
def cliffordSphereInnerL2 (f g : CliffordSphereL2 n) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm fun T =>
    inner ℝ (sphereMulRightL2 (monomialUnitary T) f) g

/-- The `e_T`-coordinate of `(f, g)` is `⟪f e_T, g⟫`. -/
theorem euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2 (f g : CliffordSphereL2 n)
    (T : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (cliffordSphereInnerL2 f g) T =
      inner ℝ (sphereMulRightL2 (monomialUnitary T) f) g := by
  rw [cliffordSphereInnerL2, LinearEquiv.apply_symm_apply]

/-- **The Clifford-valued pairing extends `sphereInner`**: for continuous `f`, `g`,
`(f, g) = ∫_{S^{n−1}} f̄ g dσ`. -/
theorem cliffordSphereInnerL2_sphereContinuousL2 {f g : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) (hg : Continuous (sphereCoordinates g)) :
    cliffordSphereInnerL2 (sphereContinuousL2 n ⟨sphereCoordinates f, hf⟩)
        (sphereContinuousL2 n ⟨sphereCoordinates g, hg⟩) =
      sphereInner f g := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  funext T
  set c := euclideanCliffordMonomial n T
  have hfc : Continuous (sphereCoordinates fun u => f u * c) := by
    have h : sphereCoordinates (fun u => f u * c) =
        fun u => cliffordCoordinateMap (LinearMap.mulRight ℝ c) (sphereCoordinates f u) := by
      funext u
      rw [sphereCoordinates_apply, sphereCoordinates_apply, cliffordCoordinateMap_apply]
      rfl
    rw [h]
    exact (cliffordCoordinateMap _).continuous.comp hf
  have hR : sphereMulRightL2 (monomialUnitary T) (sphereContinuousL2 n ⟨sphereCoordinates f, hf⟩) =
      sphereContinuousL2 n ⟨sphereCoordinates fun u => f u * c, hfc⟩ := by
    refine sphereTransformL2_sphereContinuousL2 _ _ fun ω => ?_
    rw [orthogonalSphereHomeomorph_one]
    change cliffordEuclideanCoord n (f ω * c) =
      cliffordMulRightIsometry (monomialUnitary T) (cliffordEuclideanCoord n (f ω))
    rw [cliffordMulRightIsometry_cliffordEuclideanCoord]
    rfl
  rw [euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2, hR, inner_sphereContinuousL2,
    euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord]
  have hL := linearFunctional_sphereIntegral
    ((cliffordScalarCoord n).comp (LinearMap.mulLeft ℝ (cliffordConj c)))
    (integrable_sphereCoordinates (continuous_sphereCoordinates_cliffordConj_mul hf hg))
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at hL
  rw [sphereInner, hL, sphereScalarInner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [cliffordConj_mul, mul_assoc]

/-- The scalar part of the Clifford-valued pairing is the inner product of `CliffordSphereL2 n`:
`[(f, g)]₀ = ⟪f, g⟫`. -/
theorem cliffordScalarCoord_cliffordSphereInnerL2 (f g : CliffordSphereL2 n) :
    cliffordScalarCoord n (cliffordSphereInnerL2 f g) = inner ℝ f g := by
  have hL : cliffordMulRightIsometry (monomialUnitary (∅ : Finset (Fin n))) =
      LinearIsometryEquiv.refl ℝ _ := by
    refine LinearIsometryEquiv.ext fun v => ?_
    obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord n).surjective v
    rw [cliffordMulRightIsometry_cliffordEuclideanCoord, coe_monomialUnitary,
      euclideanCliffordMonomial_empty, mul_one]
    rfl
  change euclideanCliffordCoordinateEquiv n (cliffordSphereInnerL2 f g) ∅ = _
  rw [euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2, sphereMulRightL2,
    sphereTransformL2Equiv_apply, hL, sphereTransformL2_refl_one]

/-- **Parseval for the monogenic expansion, Clifford-valued** ([DSS92, II, Theorem 1.3.4,
p. 166]): `(f, g) = ∑_k (P(k) f, P(k) g) + ∑_k (Q(k) f, Q(k) g)` for the Clifford-valued pairing,
the series converging in the coordinates of `Cl_{0,n}` (which carries no norm here).  Each
coordinate is the real Parseval identity for `f e_T` and `g`, since `P(k)` and `Q(k)` commute with
right multiplication by `e_T`. -/
theorem hasSum_cliffordSphereInnerL2_sphericalMonogenicProjection (f g : CliffordSphereL2 n) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (cliffordSphereInnerL2 (sphericalMonogenicProjection n k f)
            (sphericalMonogenicProjection n k g) +
          cliffordSphereInnerL2 (sphericalMonogenicPositionProjection n k f)
            (sphericalMonogenicPositionProjection n k g)))
      (euclideanCliffordCoordinateEquiv n (cliffordSphereInnerL2 f g)) := by
  refine Pi.hasSum.2 fun T => ?_
  simp only [map_add, Pi.add_apply, euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2,
    ← sphericalMonogenicProjection_sphereMulRightL2,
    ← sphericalMonogenicPositionProjection_sphereMulRightL2]
  exact hasSum_inner_sphericalMonogenicProjection_add _ g

/-! ## The projections on restricted polynomials -/

/-- The orthogonal projection `S(k)` of `L²(σ; Cl_{0,n})` onto the Clifford-valued spherical
harmonics `H(k; Cl_{0,n})` ([DSS92, II.1.3, p. 164]). -/
def cliffordSphericalHarmonicProjection (n k : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  (cliffordSphericalHarmonicL2 n k).starProjection

/-- `S(0) = P(0)`. -/
theorem cliffordSphericalHarmonicProjection_zero_apply (f : CliffordSphereL2 n) :
    cliffordSphericalHarmonicProjection n 0 f = sphericalMonogenicProjection n 0 f :=
  starProjection_apply_of_eq cliffordSphericalHarmonicL2_zero f

/-- **`S(k + 1) = P(k + 1) + Q(k)`** ([DSS92, II.1.3, p. 165], `S(k) = P(k) + Q(k − 1)`). -/
theorem cliffordSphericalHarmonicProjection_succ_apply (k : ℕ) (f : CliffordSphereL2 n) :
    cliffordSphericalHarmonicProjection n (k + 1) f =
      sphericalMonogenicProjection n (k + 1) f + sphericalMonogenicPositionProjection n k f := by
  rw [cliffordSphericalHarmonicProjection,
    starProjection_apply_of_eq (cliffordSphericalHarmonicL2_succ k)]
  exact starProjection_sup_apply
    (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 (k + 1) k) f

/-- `M_k ⊆ H_k` in `L²(σ; Cl_{0,n})`. -/
theorem sphericalMonogenicL2_le_cliffordSphericalHarmonicL2 (k : ℕ) :
    sphericalMonogenicL2 n k ≤ cliffordSphericalHarmonicL2 n k := by
  cases k with
  | zero => rw [cliffordSphericalHarmonicL2_zero]
  | succ k => rw [cliffordSphericalHarmonicL2_succ]; exact le_sup_left

/-- `P(k) = P(k) S(k)`. -/
theorem sphericalMonogenicProjection_cliffordSphericalHarmonicProjection (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n k (cliffordSphericalHarmonicProjection n k f) =
      sphericalMonogenicProjection n k f :=
  ContinuousLinearMap.ext_iff.1
    (Submodule.starProjection_comp_starProjection_of_le
      (sphericalMonogenicL2_le_cliffordSphericalHarmonicL2 k)) f

/-- `Q(k) = Q(k) S(k + 1)`. -/
theorem sphericalMonogenicPositionProjection_cliffordSphericalHarmonicProjection (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n k (cliffordSphericalHarmonicProjection n (k + 1) f) =
      sphericalMonogenicPositionProjection n k f := by
  have hle : sphericalMonogenicPositionL2 n k ≤ cliffordSphericalHarmonicL2 n (k + 1) := by
    rw [cliffordSphericalHarmonicL2_succ]; exact le_sup_right
  exact ContinuousLinearMap.ext_iff.1 (Submodule.starProjection_comp_starProjection_of_le hle) f

/-- Two polynomials with the same restriction to the sphere have the same class in `L²`. -/
theorem sphereRestrictL2_eq_of_sphereRestrict_eq {P Q : CliffordPolynomial n}
    (h : sphereRestrict n P = sphereRestrict n Q) : sphereRestrictL2 n P = sphereRestrictL2 n Q :=
  congrArg (sphereContinuousL2 n) (sphereRestrictCoord_eq_of_sphereRestrict_eq h)

/-- **The degree-`k` harmonic part of `P` on the sphere**: the sum of the degree-`k` summands
`H_{d−2j}`, `d − 2j = k`, of the harmonic Fischer decompositions `P_d = ∑_j |x|^{2j} H_{d−2j}` of
the homogeneous components `P_d` of `P`.  Folding `|x|² = 1`, the harmonic polynomial agreeing with
`P` on the sphere (`exists_harmonic_sphereRestrict_eq`) is `∑_k sphereHarmonicComponent n k P`
(`hasSum_sphereRestrictL2_sphereHarmonicComponent`); the degrees `d` run up to a bound for `P`
from `exists_sum_cliffordHomogeneousComponent`. -/
def sphereHarmonicComponent (n k : ℕ) (P : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ d ∈ Finset.range (Classical.choose (exists_sum_cliffordHomogeneousComponent P) + 1),
    ∑ j ∈ Finset.range (d / 2 + 1),
      if d - 2 * j = k then
        homogeneousHarmonicFischerComponent n d j (cliffordHomogeneousComponent d P)
      else 0

/-- The harmonic part of degree `k` is a homogeneous harmonic polynomial of degree `k`. -/
theorem sphereHarmonicComponent_mem (hn : 0 < n) (k : ℕ) (P : CliffordPolynomial n) :
    sphereHarmonicComponent n k P ∈ homogeneousHarmonicSubmodule n k := by
  refine Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun j hj => ?_
  split_ifs with h
  · rw [← h]
    exact homogeneousHarmonicFischer_reconstruction_components hn
      (cliffordHomogeneousComponent_mem d P) j hj
  · exact zero_mem _

/-- **`P|_S = ∑_k (sphereHarmonicComponent n k P)|_S`** in `L²(σ; Cl_{0,n})`, a finite sum. -/
theorem hasSum_sphereRestrictL2_sphereHarmonicComponent (P : CliffordPolynomial n) :
    HasSum (fun k => sphereRestrictL2 n (sphereHarmonicComponent n k P))
      (sphereRestrictL2 n P) := by
  have hN := Classical.choose_spec (exists_sum_cliffordHomogeneousComponent P)
  set N := Classical.choose (exists_sum_cliffordHomogeneousComponent P)
  have hzero : ∀ k ∉ Finset.range (N + 1),
      sphereRestrictL2 n (sphereHarmonicComponent n k P) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    have h0 : sphereHarmonicComponent n k P = 0 := by
      refine Finset.sum_eq_zero fun d hd => Finset.sum_eq_zero fun j _ => ?_
      have := Finset.mem_range.1 hd
      split_ifs with hdk
      · omega
      · rfl
    rw [h0, map_zero]
  have hsum : HasSum (fun k => sphereRestrictL2 n (sphereHarmonicComponent n k P))
      (∑ k ∈ Finset.range (N + 1), sphereRestrictL2 n (sphereHarmonicComponent n k P)) :=
    hasSum_sum_of_ne_finset_zero hzero
  convert hsum using 1
  rw [← map_sum]
  apply sphereRestrictL2_eq_of_sphereRestrict_eq
  have hswap : ∑ k ∈ Finset.range (N + 1), sphereHarmonicComponent n k P =
      ∑ d ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (d / 2 + 1),
        homogeneousHarmonicFischerComponent n d j (cliffordHomogeneousComponent d P) := by
    simp only [sphereHarmonicComponent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_ite_eq]
    have := Finset.mem_range.1 hd
    split_ifs with hdk
    · rfl
    · exact absurd (Finset.mem_range.2 (by omega)) hdk
  rw [hswap]
  conv_lhs => rw [← hN N le_rfl]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_lhs => rw [homogeneousHarmonicFischer_reconstruction (d := d)
    (cliffordHomogeneousComponent d P)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => sphereRestrict_polynomialRadiusPower j _

/-- **`S(k)` on restricted polynomials**: `S(k) (P|_S) = (sphereHarmonicComponent n k P)|_S`, the
restriction of the degree-`k` harmonic Fischer part of `P` after folding `|x|² = 1`.  By uniqueness
of Hilbert-sum expansions (`starProjection_eq_of_hasSum`).  No hypothesis on `n`. -/
theorem cliffordSphericalHarmonicProjection_sphereRestrictL2 (P : CliffordPolynomial n) (k : ℕ) :
    cliffordSphericalHarmonicProjection n k (sphereRestrictL2 n P) =
      sphereRestrictL2 n (sphereHarmonicComponent n k P) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  exact starProjection_eq_of_hasSum cliffordSphericalHarmonicL2_orthogonalFamily
    (fun k => Submodule.mem_map_of_mem (sphereHarmonicComponent_mem hn k P))
    (hasSum_sphereRestrictL2_sphereHarmonicComponent P) k

/-- **`P(k + 1)` and `Q(k)` on `M + x N`**, `M ∈ M_{k+1}`, `N ∈ M_k`: the restrictions of the
two Fischer pieces. -/
theorem sphericalMonogenicProjection_sphereRestrictL2_add {k : ℕ} {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n (k + 1))
    (hN : N ∈ homogeneousMonogenicSubmodule n k) :
    sphericalMonogenicProjection n (k + 1) (sphereRestrictL2 n (M + polynomialPosition N)) =
        sphereRestrictL2 n M ∧
      sphericalMonogenicPositionProjection n k (sphereRestrictL2 n (M + polynomialPosition N)) =
        sphereRestrictL2 n (polynomialPosition N) := by
  have hM' : sphereRestrictL2 n M ∈ sphericalMonogenicL2 n (k + 1) := Submodule.mem_map_of_mem hM
  have hN' : sphereRestrictL2 n (polynomialPosition N) ∈ sphericalMonogenicPositionL2 n k :=
    Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hN)
  have hO := sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 (n := n) (k + 1) k
  rw [map_add]
  constructor
  · rw [map_add, sphericalMonogenicProjection, Submodule.starProjection_eq_self_iff.2 hM',
      (Submodule.starProjection_apply_eq_zero_iff _).2 (hO.symm hN'), add_zero]
  · rw [map_add, sphericalMonogenicPositionProjection, Submodule.starProjection_eq_self_iff.2 hN',
      (Submodule.starProjection_apply_eq_zero_iff _).2 (hO hM'), zero_add]

/-- **`P(k + 1)` of a restricted harmonic polynomial `h` of degree `k + 1` is the restriction of
its monogenic Fischer piece** `M_{k+1}` (`homogeneousHarmonicMonogenicProjectionLinearMap`). -/
theorem sphericalMonogenicProjection_sphereRestrictL2_homogeneousHarmonic (hn : 0 < n) {k : ℕ}
    (h : HomogeneousHarmonicPolynomial n (k + 1)) :
    sphericalMonogenicProjection n (k + 1) (sphereRestrictL2 n h.1) =
      sphereRestrictL2 n (homogeneousHarmonicMonogenicProjectionLinearMap hn h).1 := by
  rw [homogeneousHarmonic_eq_monogenicProjection_add_position hn h]
  exact (sphericalMonogenicProjection_sphereRestrictL2_add
    (homogeneousHarmonicMonogenicProjectionLinearMap hn h).2
    (homogeneousHarmonicPositionCoefficientLinearMap hn h).2).1

/-- **`Q(k)` of a restricted harmonic polynomial `h` of degree `k + 1` is the restriction of its
Fischer piece `x M_k`** (`homogeneousHarmonicPositionCoefficientLinearMap`). -/
theorem sphericalMonogenicPositionProjection_sphereRestrictL2_homogeneousHarmonic (hn : 0 < n)
    {k : ℕ} (h : HomogeneousHarmonicPolynomial n (k + 1)) :
    sphericalMonogenicPositionProjection n k (sphereRestrictL2 n h.1) =
      sphereRestrictL2 n
        (polynomialPosition (homogeneousHarmonicPositionCoefficientLinearMap hn h).1) := by
  rw [homogeneousHarmonic_eq_monogenicProjection_add_position hn h]
  exact (sphericalMonogenicProjection_sphereRestrictL2_add
    (homogeneousHarmonicMonogenicProjectionLinearMap hn h).2
    (homogeneousHarmonicPositionCoefficientLinearMap hn h).2).2

/-- `Γ` is additive. -/
theorem polynomialAngular_add (f g : CliffordPolynomial n) :
    polynomialAngular (f + g) = polynomialAngular f + polynomialAngular g := by
  rw [← polynomialAngularLinearMap_apply, map_add, polynomialAngularLinearMap_apply,
    polynomialAngularLinearMap_apply]

/-- **[DSS92, II.1.3, Corollary 1.3.3, p. 164], `P_k`**: for `h` homogeneous harmonic of degree
`k`, `(2k + m − 1) P(k) (h|_S) = ((k + m − 1 − Γ) h)|_S`, `m = n − 1`; multiplied out, so that no
case is excluded. -/
theorem smul_sphericalMonogenicProjection_sphereRestrictL2_of_mem {k : ℕ}
    {h : CliffordPolynomial n} (hh : h ∈ homogeneousHarmonicSubmodule n k) :
    ((2 * k + n - 2 : ℝ)) • sphericalMonogenicProjection n k (sphereRestrictL2 n h) =
      sphereRestrictL2 n (((k + n - 2 : ℝ)) • h - polynomialAngular h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  cases k with
  | zero =>
      rw [homogeneousHarmonicSubmodule_zero] at hh
      obtain ⟨hh₁, hh₂⟩ := (mem_homogeneousMonogenicSubmodule h).1 hh
      rw [sphericalMonogenicProjection,
        Submodule.starProjection_eq_self_iff.2
          (show sphereRestrictL2 n h ∈ sphericalMonogenicL2 n 0 from Submodule.mem_map_of_mem hh),
        polynomialAngular_of_homogeneous_monogenic hh₁ hh₂, map_sub, map_smul, map_smul]
      push_cast
      module
  | succ k =>
      rw [homogeneousHarmonicSubmodule_eq_sup_monogenic_position hn] at hh
      obtain ⟨M, hM, X, ⟨N, hN, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hh
      change _ • sphericalMonogenicProjection n (k + 1)
          (sphereRestrictL2 n (M + polynomialPosition N)) =
        sphereRestrictL2 n
          (_ • (M + polynomialPosition N) - polynomialAngular (M + polynomialPosition N))
      obtain ⟨hM₁, hM₂⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
      obtain ⟨hN₁, hN₂⟩ := (mem_homogeneousMonogenicSubmodule N).1 hN
      have hNΓ := polynomialAngular_polynomialPositionPower_odd hN₁ hN₂ 0
      change polynomialAngular (polynomialPosition N) =
        _ • polynomialPosition N at hNΓ
      rw [(sphericalMonogenicProjection_sphereRestrictL2_add hM hN).1, polynomialAngular_add,
        polynomialAngular_of_homogeneous_monogenic hM₁ hM₂, hNΓ, ← map_smul]
      congr 1
      push_cast
      module

/-- **[DSS92, II.1.3, Corollary 1.3.3, p. 164, and p. 165], as printed, fails**: the fraction
`P_k S_k = (k + m − 1 − Γ)/(2k + m − 1) S_k`, `m = n − 1`, for every `k` and `m ≥ 1`, read with
`0⁻¹ = 0`, gives `P_0 S_0 = 0` at `k = 0`, `m = 1`, where it is `0/0`; but `P_0 1 = 1 ≠ 0` on `S¹`.
Multiplied out it holds (`smul_sphericalMonogenicProjection_sphereRestrictL2_of_mem`). -/
theorem not_forall_sphericalMonogenicProjection_sphereRestrictL2_eq_printed :
    ¬ ∀ (m k : ℕ) (h : CliffordPolynomial (m + 1)), 1 ≤ m →
      h ∈ homogeneousHarmonicSubmodule (m + 1) k →
        sphericalMonogenicProjection (m + 1) k (sphereRestrictL2 (m + 1) h) =
          sphereRestrictL2 (m + 1) (((2 * k + m - 1 : ℝ))⁻¹ •
            (((k + m - 1 : ℝ)) • h - polynomialAngular h)) := by
  intro H
  have hmem : CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra (1 + 1)) ∈
      homogeneousMonogenicSubmodule (1 + 1) 0 :=
    (mem_homogeneousMonogenicSubmodule _).2
      ⟨CliffordPolynomial.ofClifford_mem_degree_zero 1, polynomialDirac_ofClifford 1⟩
  have h := H 1 0 _ le_rfl (by rwa [homogeneousHarmonicSubmodule_zero])
  rw [sphericalMonogenicProjection, Submodule.starProjection_eq_self_iff.2
    (show sphereRestrictL2 (1 + 1) _ ∈ sphericalMonogenicL2 (1 + 1) 0 from
      Submodule.mem_map_of_mem hmem)] at h
  norm_num at h
  have h' : sphereRestrict (1 + 1) (CliffordPolynomial.ofClifford 1) = 0 := by
    have hi := inner_sphereRestrictL2
      (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra 2))
      (CliffordPolynomial.ofClifford 1)
    rw [h, inner_zero_left] at hi
    exact (sphereScalarInner_self_eq_zero_iff (continuous_sphereCoordinates_sphereRestrict _)).1
      hi.symm
  have h0 := eq_zero_of_sphereRestrict_eq_zero (by omega)
    (CliffordPolynomial.ofClifford_mem_degree_zero 1) h'
  have h1 := congrArg (fun P => cliffordPolynomialRealize (1 + 1) P 0) h0
  simp only [cliffordPolynomialRealize_ofClifford_one] at h1
  exact one_ne_zero (h1.trans (by simp))

/-- **[DSS92, II.1.3, Corollary 1.3.3, p. 164], `Q_{k−1}`**: for `h` homogeneous harmonic of
degree `k + 1`, `(2k + m + 1) Q(k) (h|_S) = ((k + 1 + Γ) h)|_S`, `m = n − 1`. -/
theorem smul_sphericalMonogenicPositionProjection_sphereRestrictL2_of_mem {k : ℕ}
    {h : CliffordPolynomial n} (hh : h ∈ homogeneousHarmonicSubmodule n (k + 1)) :
    ((2 * k + n : ℝ)) • sphericalMonogenicPositionProjection n k (sphereRestrictL2 n h) =
      sphereRestrictL2 n (((k + 1 : ℝ)) • h + polynomialAngular h) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  rw [homogeneousHarmonicSubmodule_eq_sup_monogenic_position hn] at hh
  obtain ⟨M, hM, X, ⟨N, hN, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hh
  change _ • sphericalMonogenicPositionProjection n k
      (sphereRestrictL2 n (M + polynomialPosition N)) =
    sphereRestrictL2 n
      (_ • (M + polynomialPosition N) + polynomialAngular (M + polynomialPosition N))
  obtain ⟨hM₁, hM₂⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  obtain ⟨hN₁, hN₂⟩ := (mem_homogeneousMonogenicSubmodule N).1 hN
  have hNΓ := polynomialAngular_polynomialPositionPower_odd hN₁ hN₂ 0
  change polynomialAngular (polynomialPosition N) = _ • polynomialPosition N at hNΓ
  rw [(sphericalMonogenicProjection_sphereRestrictL2_add hM hN).2, polynomialAngular_add,
    polynomialAngular_of_homogeneous_monogenic hM₁ hM₂, hNΓ, ← map_smul]
  congr 1
  push_cast
  module

/-- **The source's projection formula on the dense subspace of restricted polynomials**
([DSS92, II.1.3, p. 165], `P(k) = (k + m − 1 − Γ)/(2k + m − 1) S(k)`, `m = n − 1`):
`(2k + n − 2) P(k) (P|_S) = ((k + n − 2 − Γ) H_k)|_S` with `H_k = sphereHarmonicComponent n k P`
the restriction of `S(k) (P|_S)`.  No hypothesis on `n` or `k`. -/
theorem smul_sphericalMonogenicProjection_sphereRestrictL2 (P : CliffordPolynomial n) (k : ℕ) :
    ((2 * k + n - 2 : ℝ)) • sphericalMonogenicProjection n k (sphereRestrictL2 n P) =
      sphereRestrictL2 n (((k + n - 2 : ℝ)) • sphereHarmonicComponent n k P -
        polynomialAngular (sphereHarmonicComponent n k P)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  rw [← sphericalMonogenicProjection_cliffordSphericalHarmonicProjection,
    cliffordSphericalHarmonicProjection_sphereRestrictL2]
  exact smul_sphericalMonogenicProjection_sphereRestrictL2_of_mem
    (sphereHarmonicComponent_mem hn k P)

/-- **The source's formula for `Q(k)` on restricted polynomials** ([DSS92, II.1.3, p. 165],
`Q(k) = (k + 1 + Γ)/(2k + m + 1) S(k + 1)`, `m = n − 1`):
`(2k + n) Q(k) (P|_S) = ((k + 1 + Γ) H_{k+1})|_S`, with
`H_{k+1} = sphereHarmonicComponent n (k + 1) P`. -/
theorem smul_sphericalMonogenicPositionProjection_sphereRestrictL2 (P : CliffordPolynomial n)
    (k : ℕ) :
    ((2 * k + n : ℝ)) • sphericalMonogenicPositionProjection n k (sphereRestrictL2 n P) =
      sphereRestrictL2 n (((k + 1 : ℝ)) • sphereHarmonicComponent n (k + 1) P +
        polynomialAngular (sphereHarmonicComponent n (k + 1) P)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  rw [← sphericalMonogenicPositionProjection_cliffordSphericalHarmonicProjection,
    cliffordSphericalHarmonicProjection_sphereRestrictL2]
  exact smul_sphericalMonogenicPositionProjection_sphereRestrictL2_of_mem
    (sphereHarmonicComponent_mem hn (k + 1) P)

/-- **`P(k) = (k + m − 1 − Γ)/(2k + m − 1) S(k)` on restricted polynomials**, `m = n − 1`, when
`2k + n − 2 ≠ 0`; the only excluded case with `n ≥ 1` is `k = 0`, `n = 2`, where the source's
fraction is `0/0` and `P(0) = S(0)` (`cliffordSphericalHarmonicProjection_zero_apply`). -/
theorem sphericalMonogenicProjection_sphereRestrictL2 (P : CliffordPolynomial n) {k : ℕ}
    (hk : (2 * k + n - 2 : ℝ) ≠ 0) :
    sphericalMonogenicProjection n k (sphereRestrictL2 n P) =
      (2 * k + n - 2 : ℝ)⁻¹ • sphereRestrictL2 n
        (((k + n - 2 : ℝ)) • sphereHarmonicComponent n k P -
          polynomialAngular (sphereHarmonicComponent n k P)) := by
  rw [← smul_sphericalMonogenicProjection_sphereRestrictL2, smul_smul, inv_mul_cancel₀ hk,
    one_smul]

/-- **`Q(k) = (k + 1 + Γ)/(2k + m + 1) S(k + 1)` on restricted polynomials**, `m = n − 1`,
`n ≥ 1`. -/
theorem sphericalMonogenicPositionProjection_sphereRestrictL2 (hn : 0 < n)
    (P : CliffordPolynomial n) (k : ℕ) :
    sphericalMonogenicPositionProjection n k (sphereRestrictL2 n P) =
      (2 * k + n : ℝ)⁻¹ • sphereRestrictL2 n (((k + 1 : ℝ)) • sphereHarmonicComponent n (k + 1) P +
        polynomialAngular (sphereHarmonicComponent n (k + 1) P)) := by
  have hk : (2 * k + n : ℝ) ≠ 0 := by
    have h₁ : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h₂ : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact ne_of_gt (by linarith)
  rw [← smul_sphericalMonogenicPositionProjection_sphereRestrictL2, smul_smul, inv_mul_cancel₀ hk,
    one_smul]

end CliffordAnalysis
