/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Orthogonality
public import CliffordAnalysis.Spherical.OuterMonogenic
public import ClassicalAnalysis.Operator.InternalHilbertSum

/-!
# Parseval and the monogenic Hilbert sum on `S^{n−1}`

`Spherical/Orthogonality.lean` proves `L²(S^{n−1}) = ⨁̂_k H_k` for the real spherical harmonics
(`sphericalHarmonicLp_isHilbertSum`), and the orthogonality of the Clifford-valued spherical
monogenics `M_k` and of their position images `ω M_k`; `Spherical/Completeness.lean` proves that
the `M_k` and `ω M_k` together are dense in `L²(σ; Cl_{0,n})`.  This file draws the consequences
of [DSS92, II.1.3, pp. 161–166], on `S^m ⊂ ℝ^{m+1}` (`m + 1 = n` here).

## The Hilbert space `L²(σ; Cl_{0,n})`

`Spherical/Completeness.lean` models `L²(σ; Cl_{0,n})` as `Lp (EuclideanCliffordCoordinates n) 2 σ`,
whose coordinates carry the sup norm: the right space for density, not for the pairing.  Since
`[ā b]₀ = ∑_S a_S b_S` (`cliffordScalarCoord_cliffordConj_mul`), the pairing
`sphereScalarInner f g = ∫ [f̄ g]₀ dσ` is the inner product of `Lp` with values in the *Euclidean*
coordinates `EuclideanSpace ℝ (Finset (Fin n))`.  That is `CliffordSphereL2 n`, reached from the
sup-norm model by composing with the identity of coordinates (`sphereCoordLpToL2`, onto; the two
norms on the finite-dimensional codomain are equivalent, so density carries over), and
`inner_sphereContinuousL2` proves `⟪f, g⟫ = sphereScalarInner f g` for continuous `f`, `g`.

## Main results

* `hasSum_sphericalHarmonicProjection`, `hasSum_norm_sq_sphericalHarmonicProjection`,
  `sphericalHarmonicProjection_eq_of_hasSum` — **Parseval on `S^{n−1}`**: with `S(k)` the orthogonal
  projection of `L²(σ)` onto `H_k` (`sphericalHarmonicProjection`, [DSS92, II.1.3, p. 164]),
  `f = ∑_k S(k) f` in `L²(σ)`, `‖f‖² = ∑_k ‖S(k) f‖²`, and the expansion is unique.  From five
  lemmas on internal Hilbert sums, in `ClassicalAnalysis/Operator/InternalHilbertSum.lean`: the summands of an `ℓ²`
  expansion are the orthogonal projections (`starProjection_eq_of_hasSum`).
* `sphericalMonogenicPairL2_isHilbertSum` — **`L²(S^{n−1}; Cl_{0,n}) = ⨁̂_k M(k)`**,
  `M(k) = M⁺(k) ⊕ M⁻(k)` ([DSS92, II, Theorem 1.3.4, p. 165]), with the projections
  `P(k)`, `Q(k)` onto `M_k`, `ω M_k` (`sphericalMonogenicProjection`,
  `sphericalMonogenicPositionProjection`) and `Π(k) = P(k) + Q(k)`:
  `f = ∑_k (P(k) f + Q(k) f)`, `‖f‖² = ∑_k (‖P(k) f‖² + ‖Q(k) f‖²)`, the polarized identity,
  and uniqueness (`hasSum_sphericalMonogenicProjection_add` and the three after it).
* `sphericalMonogenicFischerL2_isHilbertSum`, `cliffordSphericalHarmonicL2_isHilbertSum` —
  **`L²(S^{n−1}; Cl_{0,n}) = ⨁̂_k (M⁺(k) ⊕ M⁻(k − 1))`**, orthogonally: the Clifford-valued
  spherical harmonics form a Hilbert sum, and `H(k + 1) = M_{k+1} ⊕ ω M_k`, `H(0) = M_0`
  (`cliffordSphericalHarmonicL2_succ`, [DSS92, II, Theorem 1.3.2 (iv), p. 162]).  The orthogonality
  is `M_k ⊥ M_l`, `ω M_k ⊥ ω M_l` (`k ≠ l`) and `M_k ⊥ ω M_l` (all `k`, `l`) of
  `Spherical/Orthogonality.lean`, read in `CliffordSphereL2 n`.
* `smoothInversion_euclideanSpaceEquiv`,
  `map_outerSphericalMonogenicSubmodule_sphereRestrictFunction`,
  `mem_sphericalMonogenicPositionL2_iff` — **the inversion on the sphere**: `I* f(ω) = ω f(ω)`
  ([DSS92, II, (1.2), p. 161]), so for `n ≥ 2` the restrictions to the sphere of the outer
  spherical monogenics of order `k` (degree `−(k + n − 1)`) are exactly `ω M_k`, and the second
  summand `ω M_{k−1}` of `H(k)` is the source's `M⁻(k − 1)`.
* `iSup_sphericalHarmonic_toLp_topologicalClosure`,
  `iSup_sphericalMonogenic_toLp_topologicalClosure` — the density theorems of
  `Spherical/Completeness.lean` in `Lᵖ(σ)`, `1 ≤ p < ∞`.

## Hypotheses

No theorem has a hypothesis on `n` except the identification with outer monogenics, which needs
`n ≥ 2`: for `n = 1` the half-line indicator is outer of order `0` and its restriction to
`S⁰ = {±1}` is not `ω a` (`not_surjective_smoothInversionLinear_one`); the inclusion
`ω M_k ⊆ M⁻(k)|_S` holds for every `n`.  For `n = 0` the sphere is empty and `CliffordSphereL2 0`
is a point.

## What is not here

The Clifford-valued polarized identity, the `Spin` and `O(n)` actions on `L²(σ; Cl_{0,n})` and
`P(k) = (k + m − 1 − Γ) / (2k + m − 1) · S(k)` on restricted polynomials are in
`Spherical/HilbertSumActions.lean`, `Q(k) = −Ω P(k) Ω` in `Spherical/OmegaMultiplication.lean`.
`Γ` on `L²(σ; Cl_{0,n})` and its spectral decomposition are `Spherical/SphericalDiracL2.lean`;
[DSS92, III.2.2, Theorem 2.2.3 (ii)] is `Axial/CKFischerOrthogonality.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## Parseval for the spherical harmonics in `L²(S^{n−1})` -/

variable {n : ℕ}

/-- The **orthogonal projection `S(k)` of `L²(σ)` onto the spherical harmonics of degree `k`**
([DSS92, II.1.3, p. 164]); `H_k` is finite-dimensional, hence closed. -/
def sphericalHarmonicProjection (n k : ℕ) :
    Lp ℝ 2 (sphereMeasure n) →L[ℝ] Lp ℝ 2 (sphereMeasure n) :=
  (sphericalHarmonicLp n k).starProjection

/-- `S(k) f` is a spherical harmonic of degree `k`. -/
theorem sphericalHarmonicProjection_mem (k : ℕ) (f : Lp ℝ 2 (sphereMeasure n)) :
    sphericalHarmonicProjection n k f ∈ sphericalHarmonicLp n k :=
  Submodule.starProjection_apply_mem _ f

/-- **The expansion of `L²(S^{n−1})` in spherical harmonics**: `f = ∑_k S(k) f`, convergent in
`L²(σ)`. -/
theorem hasSum_sphericalHarmonicProjection (f : Lp ℝ 2 (sphereMeasure n)) :
    HasSum (fun k => sphericalHarmonicProjection n k f) f :=
  hasSum_starProjection_of_isHilbertSum sphericalHarmonicLp_isHilbertSum f

/-- **The expansion is unique**: if `f = ∑_k g_k` in `L²(σ)` with `g_k` a spherical harmonic of
degree `k`, then `g_k = S(k) f`. -/
theorem sphericalHarmonicProjection_eq_of_hasSum {g : ℕ → Lp ℝ 2 (sphereMeasure n)}
    (hg : ∀ k, g k ∈ sphericalHarmonicLp n k) {f : Lp ℝ 2 (sphereMeasure n)} (hf : HasSum g f)
    (k : ℕ) : sphericalHarmonicProjection n k f = g k :=
  starProjection_eq_of_hasSum sphericalHarmonicLp_orthogonalFamily hg hf k

/-- **Parseval's identity on `S^{n−1}`**: `‖f‖² = ∑_k ‖S(k) f‖²` in `L²(σ)`. -/
theorem hasSum_norm_sq_sphericalHarmonicProjection (f : Lp ℝ 2 (sphereMeasure n)) :
    HasSum (fun k => ‖sphericalHarmonicProjection n k f‖ ^ 2) (‖f‖ ^ 2) :=
  hasSum_norm_sq_starProjection_of_isHilbertSum sphericalHarmonicLp_isHilbertSum f

/-- Parseval's identity, polarized: `⟪f, g⟫ = ∑_k ⟪S(k) f, S(k) g⟫`. -/
theorem hasSum_inner_sphericalHarmonicProjection (f g : Lp ℝ 2 (sphereMeasure n)) :
    HasSum
      (fun k => inner ℝ (sphericalHarmonicProjection n k f) (sphericalHarmonicProjection n k g))
      (inner ℝ f g) :=
  hasSum_inner_starProjection_of_isHilbertSum sphericalHarmonicLp_isHilbertSum f g

/-- The `ℓ²` coordinates of `sphericalHarmonicLp_isHilbertSum` are the projections `S(k) f`. -/
theorem sphericalHarmonicLp_isHilbertSum_linearIsometryEquiv_apply
    (f : Lp ℝ 2 (sphereMeasure n)) (k : ℕ) :
    ((sphericalHarmonicLp_isHilbertSum (n := n)).linearIsometryEquiv f k :
      Lp ℝ 2 (sphereMeasure n)) = sphericalHarmonicProjection n k f :=
  isHilbertSum_linearIsometryEquiv_apply sphericalHarmonicLp_isHilbertSum f k

/-! ## `L²(S^{n−1}; Cl_{0,n})` in Euclidean coordinates -/

/-- The monomial coordinates of `Cl_{0,n}` with the Euclidean norm: `[ā b]₀ = ∑_S a_S b_S`
(`cliffordScalarCoord_cliffordConj_mul`) is the inner product of
`EuclideanSpace ℝ (Finset (Fin n))`, not of the sup-norm model `EuclideanCliffordCoordinates n`. -/
def cliffordCoordinatesEuclideanEquiv (n : ℕ) :
    EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Finset (Fin n) => ℝ).symm

/-- The Euclidean inner product of two coordinate vectors. -/
theorem inner_cliffordCoordinatesEuclideanEquiv (a b : EuclideanCliffordCoordinates n) :
    inner ℝ (cliffordCoordinatesEuclideanEquiv n a) (cliffordCoordinatesEuclideanEquiv n b) =
      ∑ S, a S * b S := by
  simp [cliffordCoordinatesEuclideanEquiv, PiLp.inner_apply, mul_comm]

/-- **`[ā b]₀` is the Euclidean inner product of the coordinates of `a` and `b`.** -/
theorem inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv
    (a b : EuclideanCliffordAlgebra n) :
    inner ℝ (cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n a))
        (cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n b)) =
      cliffordScalarCoord n (cliffordConj a * b) := by
  rw [inner_cliffordCoordinatesEuclideanEquiv, cliffordScalarCoord_cliffordConj_mul]
  rfl

/-- The sup norm of Clifford coordinates is at most their Euclidean norm. -/
theorem norm_le_norm_cliffordCoordinatesEuclideanEquiv (v : EuclideanCliffordCoordinates n) :
    ‖v‖ ≤ ‖cliffordCoordinatesEuclideanEquiv n v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun S =>
    PiLp.norm_apply_le (cliffordCoordinatesEuclideanEquiv n v) S

/-- The Euclidean norm of the coordinates is at most `√(2ⁿ)` times their sup norm. -/
theorem norm_cliffordCoordinatesEuclideanEquiv_le (c : EuclideanCliffordCoordinates n) :
    ‖cliffordCoordinatesEuclideanEquiv n c‖ ≤ Real.sqrt (2 ^ n) * ‖c‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (cliffordCoordinatesEuclideanEquiv n c)),
    ← Real.sqrt_sq (norm_nonneg c), ← Real.sqrt_mul (by positivity),
    ← real_inner_self_eq_norm_sq, inner_cliffordCoordinatesEuclideanEquiv]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ S, c S * c S ≤ ∑ _S : Finset (Fin n), ‖c‖ ^ 2 := Finset.sum_le_sum fun S _ => by
        rw [← sq, ← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm c S) 2
    _ = 2 ^ n * ‖c‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- Left multiplication by `a ∈ Cl_{0,n}`, on the Euclidean coordinates. -/
def cliffordEuclideanMulLeft (a : EuclideanCliffordAlgebra n) :
    EuclideanSpace ℝ (Finset (Fin n)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap ∘L cliffordCoordMulLeft a ∘L
    (cliffordCoordinatesEuclideanEquiv n).symm.toContinuousLinearMap

/-- Right multiplication by `a ∈ Cl_{0,n}`, on the Euclidean coordinates. -/
def cliffordEuclideanMulRight (a : EuclideanCliffordAlgebra n) :
    EuclideanSpace ℝ (Finset (Fin n)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap ∘L cliffordCoordMulRight a ∘L
    (cliffordCoordinatesEuclideanEquiv n).symm.toContinuousLinearMap

@[simp]
theorem cliffordEuclideanMulLeft_apply (a b : EuclideanCliffordAlgebra n) :
    cliffordEuclideanMulLeft a
        (cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n b)) =
      cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n (a * b)) := by
  simp [cliffordEuclideanMulLeft]

@[simp]
theorem cliffordEuclideanMulRight_apply (a b : EuclideanCliffordAlgebra n) :
    cliffordEuclideanMulRight a
        (cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n b)) =
      cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n (b * a)) := by
  simp [cliffordEuclideanMulRight]

/-- Left multiplication on the Euclidean coordinates, at any coordinate vector; true by `rfl`. -/
theorem cliffordEuclideanMulLeft_eq (a : EuclideanCliffordAlgebra n)
    (v : EuclideanSpace ℝ (Finset (Fin n))) :
    cliffordEuclideanMulLeft a v = cliffordCoordinatesEuclideanEquiv n
      (euclideanCliffordCoordinateEquiv n (a * (euclideanCliffordCoordinateEquiv n).symm
        ((cliffordCoordinatesEuclideanEquiv n).symm v))) :=
  rfl

/-- **`L²(S^{n−1}; Cl_{0,n})`**, the Hilbert space of the real pairing `∫ [f̄ g]₀ dσ`: square-
integrable functions on the sphere with values in the monomial coordinates of `Cl_{0,n}`, taken
with the Euclidean norm. -/
abbrev CliffordSphereL2 (n : ℕ) :=
  Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (sphereMeasure n)

/-- From the sup-norm coordinate model `Lp (EuclideanCliffordCoordinates n) 2 σ` of
`Spherical/Completeness.lean` to `CliffordSphereL2 n`: the same functions, the norms being
equivalent on the finite-dimensional codomain. -/
def sphereCoordLpToL2 (n : ℕ) :
    Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n) →L[ℝ] CliffordSphereL2 n :=
  (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap.compLpL 2 (sphereMeasure n)

/-- The change of model is onto (its inverse is the composition with the inverse equivalence). -/
theorem sphereCoordLpToL2_surjective : Function.Surjective (sphereCoordLpToL2 n) := by
  intro g
  set L := (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap
  set L' := (cliffordCoordinatesEuclideanEquiv n).symm.toContinuousLinearMap
  refine ⟨L'.compLpL 2 (sphereMeasure n) g, Lp.ext ?_⟩
  filter_upwards
    [L.coeFn_compLpL (μ := sphereMeasure n) (p := 2) (L'.compLpL 2 (sphereMeasure n) g),
    L'.coeFn_compLpL (μ := sphereMeasure n) (p := 2) g] with u h₁ h₂
  change (L.compLpL 2 (sphereMeasure n) _) u = _
  rw [h₁, h₂]
  simp [L, L']

/-- Continuous coordinate functions on the sphere, as classes in `CliffordSphereL2 n`. -/
def sphereContinuousL2 (n : ℕ) :
    C(unitSphere n, EuclideanCliffordCoordinates n) →L[ℝ] CliffordSphereL2 n :=
  (sphereCoordLpToL2 n).comp
    (ContinuousMap.toLp (E := EuclideanCliffordCoordinates n) 2 (sphereMeasure n) ℝ)

/-- The class of `sphereContinuousL2 F` is represented by `F`, read in Euclidean coordinates. -/
theorem sphereContinuousL2_ae_eq (F : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    sphereContinuousL2 n F =ᵐ[sphereMeasure n]
      fun u => cliffordCoordinatesEuclideanEquiv n (F u) := by
  set L := (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap
  filter_upwards [L.coeFn_compLpL (μ := sphereMeasure n) (p := 2)
      (ContinuousMap.toLp (E := EuclideanCliffordCoordinates n) 2 (sphereMeasure n) ℝ F),
    ContinuousMap.coeFn_toLp (E := EuclideanCliffordCoordinates n) (𝕜 := ℝ) (p := 2)
      (sphereMeasure n) F] with u h₁ h₂
  refine h₁.trans ?_
  rw [h₂]
  rfl

/-- Continuous functions have dense image in `CliffordSphereL2 n`. -/
theorem denseRange_sphereContinuousL2 : DenseRange (sphereContinuousL2 n) :=
  sphereCoordLpToL2_surjective.denseRange.comp
    (denseRange_toLp_sphereMeasure (EuclideanCliffordCoordinates n))
    (sphereCoordLpToL2 n).continuous

/-- A uniformly dense submodule of `C(S^{n−1}, Cl_{0,n})` is dense in `CliffordSphereL2 n`. -/
theorem topologicalClosure_map_sphereContinuousL2_eq_top
    {W : Submodule ℝ C(unitSphere n, EuclideanCliffordCoordinates n)}
    (hW : W.topologicalClosure = ⊤) :
    (W.map (sphereContinuousL2 n).toLinearMap).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at hW ⊢
  rw [Submodule.map_coe]
  exact denseRange_sphereContinuousL2.dense_image (sphereContinuousL2 n).continuous hW

/-- **The inner product of `CliffordSphereL2 n` is the real sphere pairing** on continuous
Clifford-valued functions: `⟪f, g⟫ = ∫_{S^{n−1}} [f̄ g]₀ dσ = sphereScalarInner f g`. -/
theorem inner_sphereContinuousL2 {f g : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) (hg : Continuous (sphereCoordinates g)) :
    inner ℝ (sphereContinuousL2 n ⟨sphereCoordinates f, hf⟩)
        (sphereContinuousL2 n ⟨sphereCoordinates g, hg⟩) =
      sphereScalarInner f g := by
  rw [L2.inner_def, sphereScalarInner]
  refine integral_congr_ae ?_
  filter_upwards [sphereContinuousL2_ae_eq (n := n) ⟨sphereCoordinates f, hf⟩,
    sphereContinuousL2_ae_eq (n := n) ⟨sphereCoordinates g, hg⟩] with u h₁ h₂
  rw [h₁, h₂]
  exact inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv (f u) (g u)

/-- The norm of `CliffordSphereL2 n` on continuous functions: `‖f‖² = ∫_{S^{n−1}} [f̄ f]₀ dσ`. -/
theorem norm_sq_sphereContinuousL2 {f : unitSphere n → EuclideanCliffordAlgebra n}
    (hf : Continuous (sphereCoordinates f)) :
    ‖sphereContinuousL2 n ⟨sphereCoordinates f, hf⟩‖ ^ 2 = sphereScalarInner f f := by
  rw [← real_inner_self_eq_norm_sq, inner_sphereContinuousL2]

/-- Restriction of Clifford polynomials to the sphere, as classes in `CliffordSphereL2 n`. -/
def sphereRestrictL2 (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordSphereL2 n :=
  (sphereContinuousL2 n).toLinearMap ∘ₗ sphereRestrictCoord n

/-- The same map, through the sup-norm model of `Spherical/Completeness.lean`. -/
theorem sphereRestrictL2_eq_comp :
    sphereRestrictL2 n = (sphereCoordLpToL2 n).toLinearMap ∘ₗ sphereRestrictCoordLp n :=
  rfl

/-- **The inner product of restricted polynomials is the real sphere pairing.** -/
theorem inner_sphereRestrictL2 (P Q : CliffordPolynomial n) :
    inner ℝ (sphereRestrictL2 n P) (sphereRestrictL2 n Q) =
      sphereScalarInner (sphereRestrict n P) (sphereRestrict n Q) :=
  inner_sphereContinuousL2 (continuous_sphereCoordinates_sphereRestrict P)
    (continuous_sphereCoordinates_sphereRestrict Q)

/-- The class of a restricted polynomial is represented by the restriction, in Euclidean
coordinates. -/
theorem sphereRestrictL2_ae_eq (P : CliffordPolynomial n) :
    sphereRestrictL2 n P =ᵐ[sphereMeasure n] fun u =>
      cliffordCoordinatesEuclideanEquiv n
        (euclideanCliffordCoordinateEquiv n (sphereRestrict n P u)) :=
  sphereContinuousL2_ae_eq (sphereRestrictCoord n P)

/-- For `n = 0` the sphere is empty and `CliffordSphereL2 0` is a point. -/
instance cliffordSphereL2_zero_subsingleton : Subsingleton (CliffordSphereL2 0) :=
  ⟨fun _ _ => Lp.ext (Filter.Eventually.of_forall fun u => isEmptyElim u)⟩

/-! ## Spherical monogenics and harmonics in `CliffordSphereL2 n` -/

/-- The inner spherical monogenics `M⁺(k)` of degree `k`, as a subspace of `L²(σ; Cl_{0,n})`. -/
def sphericalMonogenicL2 (n k : ℕ) : Submodule ℝ (CliffordSphereL2 n) :=
  (homogeneousMonogenicSubmodule n k).map (sphereRestrictL2 n)

/-- The position images `ω M_k(ω)` of the degree-`k` spherical monogenics, as a subspace of
`L²(σ; Cl_{0,n})`: the restrictions of the outer spherical monogenics `M⁻(k)` of order `k`
(`mem_sphericalMonogenicPositionL2_iff`, `n ≥ 2`). -/
def sphericalMonogenicPositionL2 (n k : ℕ) : Submodule ℝ (CliffordSphereL2 n) :=
  (homogeneousMonogenicPositionSubmodule n k).map (sphereRestrictL2 n)

/-- The Clifford-valued spherical harmonics `H(k; Cl_{0,n})` of degree `k`, as a subspace of
`L²(σ; Cl_{0,n})`. -/
def cliffordSphericalHarmonicL2 (n k : ℕ) : Submodule ℝ (CliffordSphereL2 n) :=
  (homogeneousHarmonicSubmodule n k).map (sphereRestrictL2 n)

/-- The spherical monogenics of order `k`, inner and outer: `M(k) = M⁺(k) ⊕ M⁻(k)` of
[DSS92, II, Theorem 1.3.1, p. 161], with `M⁻(k)` in its form `ω M_k` on the sphere. -/
def sphericalMonogenicPairL2 (n k : ℕ) : Submodule ℝ (CliffordSphereL2 n) :=
  sphericalMonogenicL2 n k ⊔ sphericalMonogenicPositionL2 n k

instance sphericalMonogenicL2.instFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (sphericalMonogenicL2 n k) :=
  Module.Finite.map _ _

instance sphericalMonogenicPositionL2.instFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (sphericalMonogenicPositionL2 n k) :=
  haveI : Module.Finite ℝ (homogeneousMonogenicPositionSubmodule n k) := Module.Finite.map _ _
  Module.Finite.map _ _

instance cliffordSphericalHarmonicL2.instFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (cliffordSphericalHarmonicL2 n k) :=
  Module.Finite.map _ _

instance sphericalMonogenicPairL2.instFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (sphericalMonogenicPairL2 n k) :=
  Submodule.finiteDimensional_sup _ _

/-- `sphericalMonogenicL2` is the image of `sphericalMonogenicLp` of `Spherical/Completeness.lean`
under the change of model. -/
theorem sphericalMonogenicL2_eq_map (k : ℕ) :
    sphericalMonogenicL2 n k =
      (sphericalMonogenicLp n k).map (sphereCoordLpToL2 n).toLinearMap := by
  rw [sphericalMonogenicL2, sphereRestrictL2_eq_comp, Submodule.map_comp]
  rfl

/-- `sphericalMonogenicPositionL2` is the image of `sphericalMonogenicPositionLp`. -/
theorem sphericalMonogenicPositionL2_eq_map (k : ℕ) :
    sphericalMonogenicPositionL2 n k =
      (sphericalMonogenicPositionLp n k).map (sphereCoordLpToL2 n).toLinearMap := by
  rw [sphericalMonogenicPositionL2, sphereRestrictL2_eq_comp, Submodule.map_comp]
  rfl

/-! ### Orthogonality -/

/-- **`M_k ⊥ M_l` in `L²(σ; Cl_{0,n})` for `k ≠ l`** ([DSS92, II, Theorem 1.3.2 (iii), p. 162]). -/
theorem sphericalMonogenicL2_isOrtho {k l : ℕ} (hkl : k ≠ l) :
    sphericalMonogenicL2 n k ⟂ sphericalMonogenicL2 n l := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩
  rw [inner_sphereRestrictL2]
  exact sphereScalarInner_homogeneousMonogenic_eq_zero_of_ne hM hN hkl

/-- **`M_k ⊥ ω M_l` in `L²(σ; Cl_{0,n})` for all `k`, `l`** ([DSS92, II, Theorem 1.3.1, p. 161]). -/
theorem sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 (k l : ℕ) :
    sphericalMonogenicL2 n k ⟂ sphericalMonogenicPositionL2 n l := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨M, hM, rfl⟩ _ ⟨_, ⟨N, hN, rfl⟩, rfl⟩
  rw [inner_sphereRestrictL2]
  exact sphereScalarInner_homogeneousMonogenic_polynomialPosition_eq_zero hM hN

/-- **`ω M_k ⊥ ω M_l` in `L²(σ; Cl_{0,n})` for `k ≠ l`** ([DSS92, II, Theorem 1.3.2 (iii),
p. 162], `(Q_k, Q_l) = 0`). -/
theorem sphericalMonogenicPositionL2_isOrtho {k l : ℕ} (hkl : k ≠ l) :
    sphericalMonogenicPositionL2 n k ⟂ sphericalMonogenicPositionL2 n l := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩ _ ⟨_, ⟨N, hN, rfl⟩, rfl⟩
  rw [inner_sphereRestrictL2]
  exact sphereScalarInner_sphereRestrict_eq_zero_of_sphereInner_eq_zero
    (sphereInner_polynomialPositionPower_eq_zero_of_ne hM hN hkl 1 1)

/-- `M(k) ⊥ M(l)` for `k ≠ l`. -/
theorem sphericalMonogenicPairL2_isOrtho {k l : ℕ} (hkl : k ≠ l) :
    sphericalMonogenicPairL2 n k ⟂ sphericalMonogenicPairL2 n l := by
  simp only [sphericalMonogenicPairL2, Submodule.isOrtho_sup_left, Submodule.isOrtho_sup_right]
  exact ⟨⟨sphericalMonogenicL2_isOrtho hkl,
      (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 l k).symm⟩,
    ⟨sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 k l,
      sphericalMonogenicPositionL2_isOrtho hkl⟩⟩

/-- **Clifford-valued spherical harmonics of different degrees are orthogonal in
`L²(σ; Cl_{0,n})`.** -/
theorem cliffordSphericalHarmonicL2_isOrtho {k l : ℕ} (hkl : k ≠ l) :
    cliffordSphericalHarmonicL2 n k ⟂ cliffordSphericalHarmonicL2 n l := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  rw [inner_sphereRestrictL2]
  exact sphereScalarInner_homogeneousHarmonic_eq_zero_of_ne hP hQ hkl

/-! ### Density and the Hilbert sums -/

/-- **Completeness of the spherical monogenics in `L²(σ; Cl_{0,n})`**, Euclidean model: the span
of the `M_k` and the `ω M_k`, over all `k`, is dense (the uniform density
`iSup_sphericalMonogenicContinuous_topologicalClosure`, carried to `L²`). -/
theorem iSup_sphericalMonogenicPairL2_topologicalClosure :
    (⨆ k, sphericalMonogenicPairL2 n k).topologicalClosure = ⊤ := by
  have h := topologicalClosure_map_sphereContinuousL2_eq_top
    (iSup_sphericalMonogenicContinuous_topologicalClosure (n := n))
  simp only [Submodule.map_iSup, Submodule.map_sup, sphericalMonogenicContinuous,
    sphericalMonogenicPositionContinuous, ← Submodule.map_comp] at h
  exact h

/-- **Completeness of the Clifford-valued spherical harmonics in `L²(σ; Cl_{0,n})`.** -/
theorem iSup_cliffordSphericalHarmonicL2_topologicalClosure :
    (⨆ k, cliffordSphericalHarmonicL2 n k).topologicalClosure = ⊤ := by
  have h := topologicalClosure_map_sphereContinuousL2_eq_top
    (iSup_cliffordSphericalHarmonicContinuous_topologicalClosure (n := n))
  simp only [Submodule.map_iSup, cliffordSphericalHarmonicContinuous,
    ← Submodule.map_comp] at h
  exact h

/-- The spaces `M(k)` form an orthogonal family in `L²(σ; Cl_{0,n})`. -/
theorem sphericalMonogenicPairL2_orthogonalFamily :
    OrthogonalFamily ℝ (fun k => sphericalMonogenicPairL2 n k)
      fun k => (sphericalMonogenicPairL2 n k).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.2 fun _ _ hkl => sphericalMonogenicPairL2_isOrtho hkl

/-- **`L²(S^{n−1}; Cl_{0,n}) = ⨁̂_k M(k)`, `M(k) = M⁺(k) ⊕ M⁻(k)`** ([DSS92, II, Theorem 1.3.4,
p. 165]): the spherical monogenics of order `k`, inner (`M_k`) and outer (`ω M_k`), form a Hilbert
sum of `L²(σ; Cl_{0,n})`.  No hypothesis on `n`. -/
theorem sphericalMonogenicPairL2_isHilbertSum :
    IsHilbertSum ℝ (fun k => sphericalMonogenicPairL2 n k)
      fun k => (sphericalMonogenicPairL2 n k).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _ sphericalMonogenicPairL2_orthogonalFamily
    iSup_sphericalMonogenicPairL2_topologicalClosure.ge

/-- The Clifford-valued spherical harmonics form an orthogonal family in `L²(σ; Cl_{0,n})`. -/
theorem cliffordSphericalHarmonicL2_orthogonalFamily :
    OrthogonalFamily ℝ (fun k => cliffordSphericalHarmonicL2 n k)
      fun k => (cliffordSphericalHarmonicL2 n k).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.2 fun _ _ hkl => cliffordSphericalHarmonicL2_isOrtho hkl

/-- **`L²(S^{n−1}; Cl_{0,n}) = ⨁̂_k H(k; Cl_{0,n})`**: the Clifford-valued spherical harmonics
form a Hilbert sum.  No hypothesis on `n`. -/
theorem cliffordSphericalHarmonicL2_isHilbertSum :
    IsHilbertSum ℝ (fun k => cliffordSphericalHarmonicL2 n k)
      fun k => (cliffordSphericalHarmonicL2 n k).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _ cliffordSphericalHarmonicL2_orthogonalFamily
    iSup_cliffordSphericalHarmonicL2_topologicalClosure.ge

/-! ### `H(k) = M⁺(k) ⊕ M⁻(k − 1)` in `L²(σ; Cl_{0,n})` -/

/-- A homogeneous polynomial of degree `0` is harmonic exactly when it is monogenic: both say
nothing. -/
theorem homogeneousHarmonicSubmodule_zero :
    homogeneousHarmonicSubmodule n 0 = homogeneousMonogenicSubmodule n 0 :=
  le_antisymm (fun _ hP => mem_homogeneousMonogenic_of_mem_homogeneousHarmonic_zero hP)
    fun P hP => by
      rw [mem_homogeneousMonogenicSubmodule] at hP
      exact (mem_homogeneousHarmonicSubmodule P).2
        ⟨hP.1, PolynomialMonogenic.polynomialHarmonic P hP.2⟩

/-- `H(0) = M⁺(0)` in `L²(σ; Cl_{0,n})`. -/
theorem cliffordSphericalHarmonicL2_zero :
    cliffordSphericalHarmonicL2 n 0 = sphericalMonogenicL2 n 0 := by
  rw [cliffordSphericalHarmonicL2, homogeneousHarmonicSubmodule_zero]
  rfl

/-- **`H(k + 1) = M⁺(k + 1) ⊕ M⁻(k)`** in `L²(σ; Cl_{0,n})` ([DSS92, II, Theorem 1.3.2 (iv),
p. 162]), the sum orthogonal by `sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2`.  No
hypothesis on `n`: for `n = 0` the space is a point. -/
theorem cliffordSphericalHarmonicL2_succ (k : ℕ) :
    cliffordSphericalHarmonicL2 n (k + 1) =
      sphericalMonogenicL2 n (k + 1) ⊔ sphericalMonogenicPositionL2 n k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim (h := (Submodule.subsingleton_iff ℝ).2 inferInstance) _ _
  · rw [cliffordSphericalHarmonicL2, homogeneousHarmonicSubmodule_eq_sup_monogenic_position hn,
      Submodule.map_sup]
    rfl

/-- The summands `M⁺(k) ⊕ M⁻(k − 1)` of [DSS92, II, Theorem 1.3.2 (iv), p. 162], with
`M⁻(−1) = {0}`: `M_0` in degree `0`, `M_{k+1} ⊕ ω M_k` in degree `k + 1`. -/
def sphericalMonogenicFischerL2 (n : ℕ) : ℕ → Submodule ℝ (CliffordSphereL2 n)
  | 0 => sphericalMonogenicL2 n 0
  | k + 1 => sphericalMonogenicL2 n (k + 1) ⊔ sphericalMonogenicPositionL2 n k

/-- The summands are the Clifford-valued spherical harmonics. -/
theorem sphericalMonogenicFischerL2_eq (k : ℕ) :
    sphericalMonogenicFischerL2 n k = cliffordSphericalHarmonicL2 n k := by
  cases k with
  | zero => exact cliffordSphericalHarmonicL2_zero.symm
  | succ k => exact (cliffordSphericalHarmonicL2_succ k).symm

/-- **`L²(S^{n−1}; Cl_{0,n}) = ⨁̂_k (M⁺(k) ⊕ M⁻(k − 1))`**, orthogonally
([DSS92, II, Theorems 1.3.2 (iv) and 1.3.4, pp. 162–165]): the Hilbert sum of the Clifford-valued
spherical harmonics, each split by the Fischer decomposition.  No hypothesis on `n`. -/
theorem sphericalMonogenicFischerL2_isHilbertSum :
    IsHilbertSum ℝ (fun k => sphericalMonogenicFischerL2 n k)
      fun k => (sphericalMonogenicFischerL2 n k).subtypeₗᵢ := by
  have h : sphericalMonogenicFischerL2 n = cliffordSphericalHarmonicL2 n :=
    funext sphericalMonogenicFischerL2_eq
  rw [h]
  exact cliffordSphericalHarmonicL2_isHilbertSum

/-! ### The projections `P(k)`, `Q(k)`, `Π(k)` and [DSS92, II, Theorem 1.3.4] -/

/-- The projection onto the sum of two orthogonal closed subspaces is the sum of the
projections. -/
theorem starProjection_sup_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U W : Submodule ℝ E} [U.HasOrthogonalProjection] [W.HasOrthogonalProjection]
    [(U ⊔ W).HasOrthogonalProjection] (h : U ⟂ W) (x : E) :
    (U ⊔ W).starProjection x = U.starProjection x + W.starProjection x := by
  refine Submodule.eq_starProjection_of_mem_orthogonal
    (Submodule.add_mem_sup (U.starProjection_apply_mem x) (W.starProjection_apply_mem x)) ?_
  rw [← Submodule.inf_orthogonal]
  refine ⟨?_, ?_⟩
  · rw [← sub_sub]
    exact Submodule.sub_mem _ (U.sub_starProjection_mem_orthogonal x)
      (h.symm (W.starProjection_apply_mem x))
  · rw [sub_add_eq_sub_sub_swap]
    exact Submodule.sub_mem _ (W.sub_starProjection_mem_orthogonal x)
      (h (U.starProjection_apply_mem x))

/-- The orthogonal projection `P(k)` of `L²(σ; Cl_{0,n})` onto the inner spherical monogenics
`M⁺(k)` ([DSS92, II.1.3, p. 164]). -/
def sphericalMonogenicProjection (n k : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  (sphericalMonogenicL2 n k).starProjection

/-- The orthogonal projection `Q(k)` of `L²(σ; Cl_{0,n})` onto `M⁻(k)`, in its form `ω M_k`
([DSS92, II.1.3, p. 164]). -/
def sphericalMonogenicPositionProjection (n k : ℕ) :
    CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  (sphericalMonogenicPositionL2 n k).starProjection

/-- The orthogonal projection `Π(k)` of `L²(σ; Cl_{0,n})` onto `M(k) = M⁺(k) ⊕ M⁻(k)`. -/
def sphericalMonogenicPairProjection (n k : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  (sphericalMonogenicPairL2 n k).starProjection

/-- **`Π(k) = P(k) + Q(k)`** ([DSS92, II.1.3, p. 165]). -/
theorem sphericalMonogenicPairProjection_apply (k : ℕ) (f : CliffordSphereL2 n) :
    sphericalMonogenicPairProjection n k f =
      sphericalMonogenicProjection n k f + sphericalMonogenicPositionProjection n k f :=
  starProjection_sup_apply (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 k k) f

/-- `P(k) f ⊥ Q(k) g`. -/
theorem inner_sphericalMonogenicProjection_sphericalMonogenicPositionProjection (k : ℕ)
    (f g : CliffordSphereL2 n) :
    inner ℝ (sphericalMonogenicProjection n k f) (sphericalMonogenicPositionProjection n k g) =
      0 :=
  (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 k k).inner_eq
    (Submodule.starProjection_apply_mem _ f) (Submodule.starProjection_apply_mem _ g)

/-- **The monogenic expansion** ([DSS92, II, Theorem 1.3.4, p. 165]): every
`f ∈ L²(S^{n−1}; Cl_{0,n})` is `f = ∑_k (P(k) f + Q(k) f)`, convergent in `L²(σ; Cl_{0,n})`. -/
theorem hasSum_sphericalMonogenicProjection_add (f : CliffordSphereL2 n) :
    HasSum
      (fun k => sphericalMonogenicProjection n k f + sphericalMonogenicPositionProjection n k f)
      f := by
  refine (hasSum_starProjection_of_isHilbertSum sphericalMonogenicPairL2_isHilbertSum f).congr_fun
    fun k => ?_
  exact (sphericalMonogenicPairProjection_apply k f).symm

/-- **Parseval for the monogenic expansion** ([DSS92, II, Theorem 1.3.4, p. 165]):
`‖f‖² = ∑_k (‖P(k) f‖² + ‖Q(k) f‖²)`. -/
theorem hasSum_norm_sq_sphericalMonogenicProjection_add (f : CliffordSphereL2 n) :
    HasSum (fun k => ‖sphericalMonogenicProjection n k f‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection n k f‖ ^ 2) (‖f‖ ^ 2) := by
  have h := hasSum_norm_sq_starProjection_of_isHilbertSum sphericalMonogenicPairL2_isHilbertSum f
  refine h.congr_fun fun k => ?_
  change _ = ‖sphericalMonogenicPairProjection n k f‖ ^ 2
  rw [sphericalMonogenicPairProjection_apply, norm_add_sq_real,
    inner_sphericalMonogenicProjection_sphericalMonogenicPositionProjection, mul_zero, add_zero]

/-- **Parseval, polarized** ([DSS92, II, Theorem 1.3.4, pp. 165–166]):
`⟪f, g⟫ = ∑_k ⟪P(k) f, P(k) g⟫ + ∑_k ⟪Q(k) f, Q(k) g⟫`, here as one sum. -/
theorem hasSum_inner_sphericalMonogenicProjection_add (f g : CliffordSphereL2 n) :
    HasSum (fun k =>
        inner ℝ (sphericalMonogenicProjection n k f) (sphericalMonogenicProjection n k g) +
          inner ℝ (sphericalMonogenicPositionProjection n k f)
            (sphericalMonogenicPositionProjection n k g)) (inner ℝ f g) := by
  have h :=
    hasSum_inner_starProjection_of_isHilbertSum sphericalMonogenicPairL2_isHilbertSum f g
  refine h.congr_fun fun k => ?_
  change _ =
    inner ℝ (sphericalMonogenicPairProjection n k f) (sphericalMonogenicPairProjection n k g)
  rw [sphericalMonogenicPairProjection_apply, sphericalMonogenicPairProjection_apply,
    inner_add_left, inner_add_right, inner_add_right,
    inner_sphericalMonogenicProjection_sphericalMonogenicPositionProjection,
    real_inner_comm (sphericalMonogenicProjection n k g)
      (sphericalMonogenicPositionProjection n k f),
    inner_sphericalMonogenicProjection_sphericalMonogenicPositionProjection]
  ring

/-- **The monogenic expansion is unique** ([DSS92, II, Theorem 1.3.4, p. 165]): if
`f = ∑_k (a_k + b_k)` in `L²(σ; Cl_{0,n})` with `a_k ∈ M⁺(k)` and `b_k ∈ M⁻(k)` (as `ω M_k`),
then `a_k = P(k) f` and `b_k = Q(k) f`. -/
theorem sphericalMonogenicProjection_eq_of_hasSum {a b : ℕ → CliffordSphereL2 n}
    (ha : ∀ k, a k ∈ sphericalMonogenicL2 n k) (hb : ∀ k, b k ∈ sphericalMonogenicPositionL2 n k)
    {f : CliffordSphereL2 n} (hf : HasSum (fun k => a k + b k) f) (k : ℕ) :
    sphericalMonogenicProjection n k f = a k ∧
      sphericalMonogenicPositionProjection n k f = b k := by
  have hpair := starProjection_eq_of_hasSum sphericalMonogenicPairL2_orthogonalFamily
    (fun j => Submodule.add_mem_sup (ha j) (hb j)) hf k
  change sphericalMonogenicPairProjection n k f = _ at hpair
  rw [sphericalMonogenicPairProjection_apply] at hpair
  -- `P(k) f − a_k = b_k − Q(k) f` lies in `M_k ⊓ ω M_k = 0`
  have hmem₁ : sphericalMonogenicProjection n k f - a k ∈ sphericalMonogenicL2 n k :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ f) (ha k)
  have hmem₂ : sphericalMonogenicProjection n k f - a k ∈ sphericalMonogenicPositionL2 n k := by
    rw [show sphericalMonogenicProjection n k f - a k =
        b k - sphericalMonogenicPositionProjection n k f by
      rw [sub_eq_sub_iff_add_eq_add, hpair, add_comm]]
    exact Submodule.sub_mem _ (hb k) (Submodule.starProjection_apply_mem _ f)
  have h0 := Submodule.disjoint_def.1
    (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 k k).disjoint _ hmem₁ hmem₂
  refine ⟨sub_eq_zero.1 h0, ?_⟩
  rw [sub_eq_zero] at h0
  rw [h0] at hpair
  exact add_left_cancel hpair

/-! ## The inversion on the sphere: `M⁻(k)` is `ω M_k` -/

/-- Restriction of a function on `ℝⁿ` to the sphere. -/
def sphereRestrictFunction (n : ℕ) :
    (EuclideanPoint n → EuclideanCliffordAlgebra n) →ₗ[ℝ]
      (unitSphere n → EuclideanCliffordAlgebra n) where
  toFun F := fun u => F (euclideanSpaceEquiv n u.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Value of the restriction; true by `rfl`. -/
@[simp]
theorem sphereRestrictFunction_apply (F : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (u : unitSphere n) :
    sphereRestrictFunction n F u = F (euclideanSpaceEquiv n u.1) :=
  rfl

/-- **On the sphere the inversion is multiplication by `ω`**: `I* f(ω) = ω f(ω)`, since the
Kelvin point `x/|x|²` and the Cauchy kernel `x/|x|ⁿ` both fix `ω` ([DSS92, II, (1.2), p. 161]). -/
theorem smoothInversion_euclideanSpaceEquiv (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (u : unitSphere n) :
    smoothInversion f (euclideanSpaceEquiv n u.1) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n u.1) *
        f (euclideanSpaceEquiv n u.1) := by
  have h1 := euclideanNormSq_euclideanSpaceEquiv u
  have hinv : inversionMap (euclideanSpaceEquiv n u.1) = euclideanSpaceEquiv n u.1 := by
    funext j
    rw [inversionMap, h1, inv_one, mul_one]
  change cauchyKernel n _ * f (inversionMap _) = _
  rw [hinv, cauchyKernel_eq_smul_ι, h1, Real.one_rpow, one_smul]

/-- The restriction of `I* f` is `ω` times the restriction of `f`. -/
theorem sphereRestrictFunction_smoothInversion (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    sphereRestrictFunction n (smoothInversion f) = spherePosition n (sphereRestrictFunction n f) :=
  funext fun u => smoothInversion_euclideanSpaceEquiv f u

/-- **For a polynomial, `(I* P)|_S = (x P)|_S`**: the restriction of the inversion of `P` is the
restriction of `x P`, i.e. `ω P(ω)`. -/
theorem sphereRestrictFunction_smoothInversion_realize (P : CliffordPolynomial n) :
    sphereRestrictFunction n (smoothInversion (cliffordPolynomialRealize n P)) =
      sphereRestrict n (polynomialPosition P) := by
  rw [sphereRestrictFunction_smoothInversion, sphereRestrict_polynomialPosition]
  rfl

/-- The position images `ω M_k` are restrictions of outer spherical monogenics of order `k`
(`isOuterSphericalMonogenic_smoothInversion`); no hypothesis on `n`. -/
theorem sphericalMonogenicPositionSubmodule_le_map_outerSphericalMonogenicSubmodule (k : ℕ) :
    sphericalMonogenicPositionSubmodule n k ≤
      (outerSphericalMonogenicSubmodule n k).map (sphereRestrictFunction n) := by
  rw [← homogeneousMonogenicPositionSubmodule_map_sphereRestrict]
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  exact ⟨_, isOuterSphericalMonogenic_smoothInversion hP,
    sphereRestrictFunction_smoothInversion_realize P⟩

/-- **The outer spherical monogenics of order `k`, restricted to the sphere, are exactly
`ω M_k`**, for `n ≥ 2` ([DSS92, II, (1.2), p. 161, and II.1.2, Remark (5), p. 159]):
`M⁻(k)|_S = ω M⁺(k)`.  This identifies the second summand of `H(k) = M⁺(k) ⊕ M⁻(k − 1)` with the
source's outer spherical monogenics.  For `n = 1` the inclusion `⊇` still holds
(`sphericalMonogenicPositionSubmodule_le_map_outerSphericalMonogenicSubmodule`); the half-line
indicator shows that `⊆` fails there. -/
theorem map_outerSphericalMonogenicSubmodule_sphereRestrictFunction (hn : 2 ≤ n) (k : ℕ) :
    (outerSphericalMonogenicSubmodule n k).map (sphereRestrictFunction n) =
      sphericalMonogenicPositionSubmodule n k := by
  refine le_antisymm ?_
    (sphericalMonogenicPositionSubmodule_le_map_outerSphericalMonogenicSubmodule k)
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨P, hP, rfl⟩ := exists_eq_smoothInversion_of_isOuterSphericalMonogenic hn hF
  rw [sphereRestrictFunction_smoothInversion_realize,
    ← homogeneousMonogenicPositionSubmodule_map_sphereRestrict]
  exact ⟨_, ⟨P, hP, rfl⟩, rfl⟩

/-- **The summand `M⁻(k)` of `L²(σ; Cl_{0,n})`, for `n ≥ 2`**: an element of `L²(σ; Cl_{0,n})`
lies in `sphericalMonogenicPositionL2 n k` exactly when it is (the class of) the restriction to
the sphere of an outer spherical monogenic of order `k`, i.e. of degree `−(k + n − 1)`. -/
theorem mem_sphericalMonogenicPositionL2_iff (hn : 2 ≤ n) {k : ℕ} {G : CliffordSphereL2 n} :
    G ∈ sphericalMonogenicPositionL2 n k ↔
      ∃ F ∈ outerSphericalMonogenicSubmodule n k, G =ᵐ[sphereMeasure n] fun u =>
        cliffordCoordinatesEuclideanEquiv n
          (euclideanCliffordCoordinateEquiv n (sphereRestrictFunction n F u)) := by
  constructor
  · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
    refine ⟨_, isOuterSphericalMonogenic_smoothInversion hP, ?_⟩
    rw [sphereRestrictFunction_smoothInversion_realize]
    exact sphereRestrictL2_ae_eq _
  · rintro ⟨F, hF, hG⟩
    obtain ⟨P, hP, rfl⟩ := exists_eq_smoothInversion_of_isOuterSphericalMonogenic hn hF
    rw [sphereRestrictFunction_smoothInversion_realize] at hG
    have hGP : G = sphereRestrictL2 n (polynomialPosition P) :=
      Lp.ext (hG.trans (sphereRestrictL2_ae_eq _).symm)
    rw [hGP]
    exact ⟨_, ⟨P, hP, rfl⟩, rfl⟩

/-! ## Density in `Lᵖ(S^{n−1})`, `1 ≤ p < ∞` -/

/-- **Completeness of the spherical harmonics in `Lᵖ(S^{n−1})`**, `1 ≤ p < ∞`: finite sums of
spherical harmonics are dense.  No hypothesis on `n`. -/
theorem iSup_sphericalHarmonic_toLp_topologicalClosure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (⨆ k, (sphericalHarmonicContinuous n k).map
      (ContinuousMap.toLp (E := ℝ) p (sphereMeasure n) ℝ).toLinearMap).topologicalClosure = ⊤ := by
  rw [← Submodule.map_iSup]
  exact topologicalClosure_map_toLp_eq_top hp
    iSup_sphericalHarmonicContinuous_topologicalClosure

/-- **Completeness of the spherical monogenics in `Lᵖ(S^{n−1}; Cl_{0,n})`**, `1 ≤ p < ∞`: finite
sums of spherical monogenics `M_k` and position images `ω M_k` are dense (in the monomial
coordinates; any norm on the finite-dimensional codomain gives the same topology).  No hypothesis
on `n`. -/
theorem iSup_sphericalMonogenic_toLp_topologicalClosure {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    (⨆ k, (sphericalMonogenicContinuous n k ⊔ sphericalMonogenicPositionContinuous n k).map
      (ContinuousMap.toLp (E := EuclideanCliffordCoordinates n) p (sphereMeasure n)
        ℝ).toLinearMap).topologicalClosure = ⊤ := by
  rw [← Submodule.map_iSup]
  exact topologicalClosure_map_toLp_eq_top hp
    iSup_sphericalMonogenicContinuous_topologicalClosure

end CliffordAnalysis
