/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Completeness
public import CliffordAnalysis.Smooth.LinearSubstitution
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Rotation invariance of `σ`, and the orthogonal group on the spherical spaces

The orthogonal group `O(n)` — mathlib's `Matrix.orthogonalGroup (Fin n) ℝ` — acts on the unit
sphere `S^{n−1}`, preserves the surface measure `σ = sphereMeasure n` of `Spherical/Polar.lean`,
and therefore acts unitarily on `L²(σ)`; on polynomials it acts by orthogonal changes of
variables, which commute with the Laplacian, so it preserves the spherical harmonics of each
degree.  The `Spin` action `L(s) f(x) = s f(s̄ x s)` of `Polynomial/SpinAction.lean` preserves
the spherical monogenics of each degree and is unitary for the sphere pairings of
`Spherical/SphereIntegral.lean`.

## Main results

* `orthogonalIsometry`, `orthogonalSphereHomeomorph` — `A ∈ O(n)` as a linear isometry of
  `EuclideanSpace ℝ (Fin n)` and as a homeomorphism of `unitSphere n`, a left action
  (`orthogonalSphereHomeomorph_mul`, `_one`); in coordinates it is the library's substitution
  map `linearSubstMap` (`euclideanSpaceEquiv_orthogonalSphereHomeomorph`).  The reflection
  matrices and the conjugation matrices of `Spin` are orthogonal
  (`of_reflectionMatrix_mem_orthogonalGroup`, `of_spinMatrix_mem_orthogonalGroup`).
* `measurePreserving_orthogonalSphereHomeomorph` — **`σ` is rotation invariant**: every
  `A ∈ O(n)` preserves it.  Hence `∫ f(A ω) dσ = ∫ f dσ` for every `f`
  (`integral_comp_orthogonalSphereHomeomorph`, no integrability hypothesis), and the pairings
  `⟨f, g⟩_σ` and `∫ [f̄ g]₀ dσ` are invariant under simultaneous rotation
  (`sphereInner_comp_orthogonalSphereHomeomorph`,
  `sphereScalarInner_comp_orthogonalSphereHomeomorph`).
* `scalarLaplacian_scalarLinearSubst`, `polynomialLaplacian_cliffordLinearSubst` — **the
  Laplacian commutes with orthogonal changes of variables**, `Δ (p ∘ A) = (Δ p) ∘ A`, real and
  Clifford-valued (coefficientwise); substitution preserves homogeneity.
* `scalarOrthogonalActionHom`, `orthogonalActionHom` — `O(n)` acts on real and on Clifford
  polynomials by `p ↦ p ∘ A⁻¹`, as monoid homomorphisms into the linear endomorphisms, and maps
  the homogeneous harmonic polynomials `H_k` of each degree onto themselves
  (`map_scalarOrthogonalAction_scalarHarmonicSubmodule`,
  `map_orthogonalAction_homogeneousHarmonicSubmodule`).
* `scalarSphereRestrict_scalarOrthogonalAction`, `sphereRestrict_orthogonalAction` — restriction
  to the sphere intertwines the actions, `(A · p)|_S = p|_S ∘ A⁻¹`; so the spherical harmonics of
  each degree are carried to themselves by `F ↦ F ∘ A`
  (`comp_orthogonalSphereHomeomorph_mem_sphericalHarmonicSubmodule`, and the Clifford-valued
  version).
* `sphereOrthogonalLp` — **the unitary action on `L²(σ)`**, `f ↦ f ∘ A⁻¹`: a linear isometry
  (mathlib's `Lp.compMeasurePreservingₗᵢ`), onto (`sphereOrthogonalLp_surjective`), preserving
  the inner product (`inner_sphereOrthogonalLp`), a left action (`sphereOrthogonalLp_mul`,
  `_one`), mapping the degree-`k` spherical harmonics `sphericalHarmonicLp n k` onto themselves
  (`map_sphereOrthogonalLp_sphericalHarmonicLp`) and preserving their closure.
* `sphereSpinAction`, `sphereRestrict_spinActionLinear` — the `Spin` action on functions on the
  sphere, `L(s) F(ω) = s F(s̄ ω s)`, intertwined with the polynomial one by restriction; it
  preserves `M_k` and `x M_k` (`spinActionLinear_mem_homogeneousMonogenicSubmodule`,
  `spinActionLinear_mem_homogeneousMonogenicPositionSubmodule`) and the spherical monogenics
  (`sphereSpinAction_mem_sphericalMonogenicSubmodule`).
* `sphereInner_sphereSpinAction`, `sphereScalarInner_sphereSpinAction` — **`L(s)` is unitary for
  the sphere pairings**, `⟨L(s) f, L(s) g⟩_σ = ⟨f, g⟩_σ`, with no hypothesis on `f`, `g`.
* `sphereSpinLp` — `L(s)` on `L²(σ; Cl_{0,n})` (the coordinate model of
  `Spherical/Completeness.lean`), a continuous linear map preserving the spherical monogenics
  of each degree and their position images; unitary on `CliffordSphereL2` (`HilbertSumActions`).

## Conventions

The library's matrices are functions `Fin n → Fin n → ℝ` acting by `(A x)ⱼ = ∑ₖ Aⱼₖ xₖ`
(`scalarLinearSubst`, `linearSubstMap`); `orthogonalMatrix A` reads an element of mathlib's
`O(n)` in that convention, and `Matrix.of` goes back.  `A` acts on points by `ω ↦ A ω` and on
functions by `f ↦ f ∘ A⁻¹`, so that both are left actions.  The `Spin` action is the library's
`spinActionLinear`: `L(s) f(x) = s f(A_s x)` with `A_s x = s̄ x s` (`ι_linearSubstMap_spinMatrix`);
there is no right factor `s̄`.  `Cl_{0,n}`-valued `L²` is read, as in
`Spherical/Completeness.lean`, in the monomial coordinates with the sup norm, which is not the
norm of the pairing `∫ [f̄ g]₀ dσ`; so `sphereSpinLp` is stated continuous and invariant here;
on the Euclidean model it is unitary (`sphereSpinL2`, `Spherical/HilbertSumActions.lean`).

## References

[DSS92, II.1.11.1, pp. 208–209] defines, for `s ∈ Spin(m + 1)` and an `SO(m + 1)`-invariant
domain, the representations `H(s) f(x) = f(s̄ x s)` and `L(s) f(x) = s f(s̄ x s)` on
`L²(·; V)`, and shows them unitary by the computation
`(L(s) f, L(s) g) = ∫ (s f(s̄ x s))‾ s g(s̄ x s) dx = ∫ f(s̄ x s)‾ s̄ s g(s̄ x s) dx = (f, g)`;
the step from the first to the last line uses the invariance of the measure under
`x ↦ s̄ x s`, which is `measurePreserving_orthogonalSphereHomeomorph` here.  The second line of
that display is printed with the domain of integration `𝒞` where the domain `ℛ` of the
other lines is meant (p. 209).  The source works on `S^m ⊂ ℝ^{m+1}` (`n = m + 1` here).

## What is not here

The Casimir operators [DSS92, II.1.11] are `Spherical/Casimir.lean`, built from their generators;
the irreducibility of `O(n)` on `H_k` is `Spherical/Irreducibility.lean`, and that of `Spin(n)` on
`M_k` is not proved; `p ↦ p ∘ A⁻¹`
is not stated to preserve `M_k` (the `Spin` action does, through `s`), and the reflections, which
the library lets act by `w f(w x w)` on polynomials, are not transported to the sphere.  That `σ`
is the Hausdorff measure is not proved (`Spherical/Polar.lean`); its rotation invariance comes
from `σ(E) = n · vol((0, 1) · E)` and the invariance of Lebesgue measure under linear isometries.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Pointwise Matrix
open MeasureTheory Set

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Orthogonal matrices in the library's convention -/

/-- `matrixMul` is mathlib's matrix product. -/
theorem of_matrixMul (A B : Fin n → Fin n → ℝ) :
    Matrix.of (matrixMul A B) = Matrix.of A * Matrix.of B := by
  ext j l
  simp [matrixMul, Matrix.mul_apply]

/-- `idMatrix` is mathlib's identity matrix. -/
theorem of_idMatrix : Matrix.of (idMatrix n) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext j l
  simp [idMatrix, Matrix.one_apply]

/-- **Orthogonality is orthonormality of the rows**, `∑ᵢ Aⱼᵢ Aₖᵢ = δⱼₖ`: the form in which the
library proves it for the conjugation matrix of `Spin` (`spinRow_orthonormal`). -/
theorem of_mem_orthogonalGroup_iff {A : Fin n → Fin n → ℝ} :
    Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔
      ∀ j k, ∑ i, A j i * A k i = if j = k then 1 else 0 := by
  rw [Matrix.mem_orthogonalGroup_iff]
  constructor
  · intro h j k
    have := congrFun (congrFun h j) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · intro h
    ext j k
    simp [Matrix.mul_apply, Matrix.one_apply, h]

/-- The columns of an orthogonal matrix are orthonormal too, `∑ᵢ Aᵢⱼ Aᵢₖ = δⱼₖ`. -/
theorem sum_mul_of_of_mem_orthogonalGroup {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (j k : Fin n) :
    ∑ i, A i j * A i k = if j = k then 1 else 0 := by
  have hT : (Matrix.of A)ᵀ * Matrix.of A = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hA
  have := congrFun (congrFun hT j) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- **The reflection matrices are orthogonal**: for a unit `w`, the matrix `reflectionMatrix w`
of `x ↦ x − 2⟨x, w⟩ w` (the sandwich `x ↦ w x w` of `Polynomial/LinearSubstitution.lean`) lies
in `O(n)`. -/
theorem of_reflectionMatrix_mem_orthogonalGroup {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    Matrix.of (reflectionMatrix w) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  classical
  refine of_mem_orthogonalGroup_iff.2 fun j k => ?_
  simp only [reflectionMatrix, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h4 : ∑ i, 2 * w j * w i * (2 * w k * w i) = 4 * w j * w k * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4, hw]
  split_ifs with h
  · subst h; ring
  · ring

/-- **The conjugation matrix of `Spin` is orthogonal**: `spinMatrix s ∈ O(n)`, from
`spinRow_orthonormal`. -/
theorem of_spinMatrix_mem_orthogonalGroup (s : spinGroup (euclideanQuadraticForm n)) :
    Matrix.of (spinMatrix s) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  of_mem_orthogonalGroup_iff.2 (spinRow_orthonormal (pinGroup.star_mul_self_of_mem s.2.1)
    (pinGroup.mul_star_self_of_mem s.2.1) (spinMatrix_spec s))

/-- The entries of `A ∈ O(n)`, as a matrix in the library's convention `Fin n → Fin n → ℝ`
(the argument of `scalarLinearSubst`, `cliffordLinearSubst` and `linearSubstMap`). -/
def orthogonalMatrix (A : Matrix.orthogonalGroup (Fin n) ℝ) : Fin n → Fin n → ℝ :=
  fun j k => (A : Matrix (Fin n) (Fin n) ℝ) j k

/-- `orthogonalMatrix` forgets nothing; true by `rfl`. -/
@[simp]
theorem of_orthogonalMatrix (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.of (orthogonalMatrix A) = A :=
  rfl

/-- `orthogonalMatrix` turns the group law into `matrixMul`. -/
theorem orthogonalMatrix_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalMatrix (A * B) = matrixMul (orthogonalMatrix A) (orthogonalMatrix B) :=
  Matrix.of.injective (by rw [of_matrixMul]; rfl)

/-- `orthogonalMatrix 1 = idMatrix n`. -/
theorem orthogonalMatrix_one : orthogonalMatrix (1 : Matrix.orthogonalGroup (Fin n) ℝ) =
    idMatrix n :=
  Matrix.of.injective (by rw [of_idMatrix]; rfl)

/-- The conjugation matrix of `s ∈ Spin`, as an element of `O(n)`. -/
def spinOrthogonal (s : spinGroup (euclideanQuadraticForm n)) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of (spinMatrix s), of_spinMatrix_mem_orthogonalGroup s⟩

/-- The entries of `spinOrthogonal s` are those of `spinMatrix s`; true by `rfl`. -/
@[simp]
theorem orthogonalMatrix_spinOrthogonal (s : spinGroup (euclideanQuadraticForm n)) :
    orthogonalMatrix (spinOrthogonal s) = spinMatrix s :=
  rfl

/-- The reflection in `w^⊥`, for a unit `w`, as an element of `O(n)`. -/
def reflectionOrthogonal {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of (reflectionMatrix w), of_reflectionMatrix_mem_orthogonalGroup hw⟩

/-- The entries of `reflectionOrthogonal hw` are those of `reflectionMatrix w`; true by `rfl`. -/
@[simp]
theorem orthogonalMatrix_reflectionOrthogonal {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    orthogonalMatrix (reflectionOrthogonal hw) = reflectionMatrix w :=
  rfl

/-! ## The orthogonal group acts isometrically on `ℝⁿ` and on the sphere -/

/-- An orthogonal matrix preserves `|x|² = ∑ᵢ xᵢ²`. -/
theorem euclideanNormSq_linearSubstMap (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanPoint n) :
    euclideanNormSq (linearSubstMap (orthogonalMatrix A) x) = euclideanNormSq x := by
  have hcol := sum_mul_of_of_mem_orthogonalGroup (A := orthogonalMatrix A) A.2
  simp only [euclideanNormSq, linearSubstMap_apply, sq, Finset.sum_mul_sum]
  calc ∑ j, ∑ k, ∑ l, orthogonalMatrix A j k * x k * (orthogonalMatrix A j l * x l)
      = ∑ k, ∑ l, (∑ j, orthogonalMatrix A j k * orthogonalMatrix A j l) * (x k * x l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k, x k * x k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]

/-- **An orthogonal matrix as a linear isometry of `ℝⁿ`**: `y ↦ A y` on mathlib's
`EuclideanSpace ℝ (Fin n)`, which in coordinates is the library's substitution map
`linearSubstMap`, `(A x)ⱼ = ∑ₖ Aⱼₖ xₖ` (`euclideanSpaceEquiv_orthogonalIsometry`). -/
def orthogonalIsometry (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv := ((euclideanSpaceEquiv n).toLinearEquiv.trans
    (Matrix.UnitaryGroup.toLinearEquiv A)).trans (euclideanSpaceEquiv n).symm.toLinearEquiv
  norm_map' y := by
    have h : (Matrix.UnitaryGroup.toLinearEquiv A) (euclideanSpaceEquiv n y) =
        linearSubstMap (orthogonalMatrix A) (euclideanSpaceEquiv n y) := by
      funext j
      rw [linearSubstMap_apply]
      simp [Matrix.UnitaryGroup.toLinearEquiv, Matrix.UnitaryGroup.toLin', Matrix.mulVec,
        dotProduct, orthogonalMatrix]
    change ‖(euclideanSpaceEquiv n).symm
      ((Matrix.UnitaryGroup.toLinearEquiv A) (euclideanSpaceEquiv n y))‖ = ‖y‖
    rw [h, norm_euclideanSpaceEquiv_symm, euclideanNorm, euclideanNormSq_linearSubstMap,
      ← euclideanNorm, euclideanNorm_euclideanSpaceEquiv]

/-- In coordinates, `orthogonalIsometry A` is the library's substitution map `linearSubstMap A`. -/
theorem euclideanSpaceEquiv_orthogonalIsometry (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    euclideanSpaceEquiv n (orthogonalIsometry A y) =
      linearSubstMap (orthogonalMatrix A) (euclideanSpaceEquiv n y) := by
  change (euclideanSpaceEquiv n) ((euclideanSpaceEquiv n).symm
    ((Matrix.UnitaryGroup.toLinearEquiv A) (euclideanSpaceEquiv n y))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext j
  rw [linearSubstMap_apply]
  simp [Matrix.UnitaryGroup.toLinearEquiv, Matrix.UnitaryGroup.toLin', Matrix.mulVec,
    dotProduct, orthogonalMatrix]

/-- `orthogonalIsometry` is multiplicative. -/
theorem orthogonalIsometry_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    orthogonalIsometry (A * B) y = orthogonalIsometry A (orthogonalIsometry B y) := by
  apply (euclideanSpaceEquiv n).injective
  rw [euclideanSpaceEquiv_orthogonalIsometry, euclideanSpaceEquiv_orthogonalIsometry,
    euclideanSpaceEquiv_orthogonalIsometry, orthogonalMatrix_mul, linearSubstMap_matrixMul]

/-- `orthogonalIsometry 1` is the identity. -/
theorem orthogonalIsometry_one (y : EuclideanSpace ℝ (Fin n)) :
    orthogonalIsometry 1 y = y := by
  apply (euclideanSpaceEquiv n).injective
  rw [euclideanSpaceEquiv_orthogonalIsometry, orthogonalMatrix_one, linearSubstMap_idMatrix]

/-- The action of a linear isometry `e` of `ℝⁿ` on the unit sphere, `ω ↦ e ω`, as a
homeomorphism. -/
def linearIsometrySphereHomeomorph (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    unitSphere n ≃ₜ unitSphere n where
  toFun ω := ⟨e ω, mem_unitSphere_iff.2
    ((LinearIsometryEquiv.norm_map _ _).trans (mem_unitSphere_iff.1 ω.2))⟩
  invFun ω := ⟨e.symm ω, mem_unitSphere_iff.2
    ((LinearIsometryEquiv.norm_map _ _).trans (mem_unitSphere_iff.1 ω.2))⟩
  left_inv ω := Subtype.ext (e.symm_apply_apply ω.1)
  right_inv ω := Subtype.ext (e.apply_symm_apply ω.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The point `e ω`; true by `rfl`. -/
@[simp]
theorem coe_linearIsometrySphereHomeomorph
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (ω : unitSphere n) :
    (linearIsometrySphereHomeomorph e ω : EuclideanSpace ℝ (Fin n)) = e ω :=
  rfl

/-- The antipodal map `ω ↦ −ω` of the sphere. -/
def sphereAntipode (n : ℕ) : unitSphere n ≃ₜ unitSphere n :=
  linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ)

@[simp]
theorem coe_sphereAntipode (ω : unitSphere n) :
    (sphereAntipode n ω : EuclideanSpace ℝ (Fin n)) = -(ω : EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- The action of `A ∈ O(n)` on the unit sphere `S^{n−1}`, `ω ↦ A ω`, as a homeomorphism. -/
def orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    unitSphere n ≃ₜ unitSphere n :=
  linearIsometrySphereHomeomorph (orthogonalIsometry A)

/-- The point `A ω`; true by `rfl`. -/
@[simp]
theorem coe_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω : unitSphere n) :
    (orthogonalSphereHomeomorph A ω : EuclideanSpace ℝ (Fin n)) = orthogonalIsometry A ω :=
  rfl

/-- In coordinates, the rotated point is `linearSubstMap A` of the point. -/
theorem euclideanSpaceEquiv_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω : unitSphere n) :
    euclideanSpaceEquiv n (orthogonalSphereHomeomorph A ω : EuclideanSpace ℝ (Fin n)) =
      linearSubstMap (orthogonalMatrix A) (euclideanSpaceEquiv n ω) :=
  euclideanSpaceEquiv_orthogonalIsometry A ω

/-- The action on the sphere is a left action: `(A B) ω = A (B ω)`. -/
theorem orthogonalSphereHomeomorph_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω : unitSphere n) :
    orthogonalSphereHomeomorph (A * B) ω =
      orthogonalSphereHomeomorph A (orthogonalSphereHomeomorph B ω) :=
  Subtype.ext (orthogonalIsometry_mul A B ω.1)

/-- `1 ω = ω`. -/
theorem orthogonalSphereHomeomorph_one (ω : unitSphere n) :
    orthogonalSphereHomeomorph 1 ω = ω :=
  Subtype.ext (orthogonalIsometry_one ω.1)

/-! ## Rotation invariance of the surface measure -/

/-- **The surface measure is invariant under linear isometries**.  From
`σ(E) = n · vol((0, 1) · E)` (`sphereMeasure_apply`): the cone over `e⁻¹ E` is the preimage under
`e` of the cone over `E`, and mathlib's `LinearIsometryEquiv.measurePreserving` says that Lebesgue
measure is invariant under linear isometries. -/
theorem measurePreserving_linearIsometrySphereHomeomorph
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (linearIsometrySphereHomeomorph e) (sphereMeasure n) (sphereMeasure n) := by
  set g := linearIsometrySphereHomeomorph e
  have hg : Measurable g := g.continuous.measurable
  refine ⟨hg, ?_⟩
  ext s hs
  rw [Measure.map_apply hg hs, sphereMeasure_apply hs, sphereMeasure_apply (hg hs)]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (g ⁻¹' s) : Set (EuclideanSpace ℝ (Fin n))) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨g ω, hω, rfl⟩, by rw [map_smul]; rfl⟩
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨g.symm ω, by
        rw [Homeomorph.apply_symm_apply]; exact hω, rfl⟩, ?_⟩
      apply e.injective
      rw [map_smul, ← hx]
      exact congrArg (r • ·) (congrArg Subtype.val (g.apply_symm_apply ω))
  rw [hset]
  have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
    e.measurePreserving
  exact hmp.measure_preimage_equiv _

/-- **Invariance of the sphere integral under linear isometries**:
`∫_{S^{n−1}} f(e ω) dσ = ∫_{S^{n−1}} f dσ`; no integrability is needed. -/
theorem integral_comp_linearIsometrySphereHomeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : unitSphere n → E) :
    ∫ ω, f (linearIsometrySphereHomeomorph e ω) ∂sphereMeasure n = ∫ ω, f ω ∂sphereMeasure n :=
  (measurePreserving_linearIsometrySphereHomeomorph e).integral_comp
    (linearIsometrySphereHomeomorph e).measurableEmbedding f

/-- **The surface measure is rotation invariant**: every `A ∈ O(n)` preserves `σ`. -/
theorem measurePreserving_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (orthogonalSphereHomeomorph A) (sphereMeasure n) (sphereMeasure n) :=
  measurePreserving_linearIsometrySphereHomeomorph (orthogonalIsometry A)

/-- The rotation `ω ↦ A ω` is a measurable embedding of the sphere. -/
theorem measurableEmbedding_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurableEmbedding (orthogonalSphereHomeomorph A) :=
  (orthogonalSphereHomeomorph A).measurableEmbedding

/-- **Rotation invariance of the sphere integral**: `∫_{S^{n−1}} f(A ω) dσ = ∫_{S^{n−1}} f dσ`,
for every `A ∈ O(n)` and every `f` with values in a real normed space; no integrability is
needed. -/
theorem integral_comp_orthogonalSphereHomeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : unitSphere n → E) :
    ∫ ω, f (orthogonalSphereHomeomorph A ω) ∂sphereMeasure n = ∫ ω, f ω ∂sphereMeasure n :=
  (measurePreserving_orthogonalSphereHomeomorph A).integral_comp
    (measurableEmbedding_orthogonalSphereHomeomorph A) f

/-- Integrability on the sphere is rotation invariant. -/
theorem integrable_comp_orthogonalSphereHomeomorph_iff {E : Type*} [NormedAddCommGroup E]
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {f : unitSphere n → E} :
    Integrable (fun ω => f (orthogonalSphereHomeomorph A ω)) (sphereMeasure n) ↔
      Integrable f (sphereMeasure n) :=
  (measurePreserving_orthogonalSphereHomeomorph A).integrable_comp_emb
    (measurableEmbedding_orthogonalSphereHomeomorph A)

/-- **The Clifford-valued sphere integral is rotation invariant**, with no hypothesis. -/
theorem sphereIntegral_comp_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (F : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereIntegral (fun ω => F (orthogonalSphereHomeomorph A ω)) = sphereIntegral F := by
  rw [sphereIntegral, sphereIntegral]
  exact congrArg _ (integral_comp_orthogonalSphereHomeomorph A (sphereCoordinates F))

/-- **The Clifford-valued pairing is invariant under simultaneous rotation**:
`⟨f ∘ A, g ∘ A⟩_σ = ⟨f, g⟩_σ`, with no hypothesis. -/
theorem sphereInner_comp_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereInner (fun ω => f (orthogonalSphereHomeomorph A ω))
        (fun ω => g (orthogonalSphereHomeomorph A ω)) = sphereInner f g :=
  sphereIntegral_comp_orthogonalSphereHomeomorph A fun ω => cliffordConj (f ω) * g ω

/-- **The real pairing is invariant under simultaneous rotation**, with no hypothesis. -/
theorem sphereScalarInner_comp_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereScalarInner (fun ω => f (orthogonalSphereHomeomorph A ω))
        (fun ω => g (orthogonalSphereHomeomorph A ω)) = sphereScalarInner f g :=
  integral_comp_orthogonalSphereHomeomorph A
    fun ω => cliffordScalarCoord n (cliffordConj (f ω) * g ω)


/-! ## Orthogonal changes of variables on polynomials -/

/-- A substitution evaluates as the substituted point: `(p ∘ A)(y) = p(A y)`. -/
theorem eval_scalarLinearSubst (A : Fin n → Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ)
    (y : EuclideanPoint n) :
    MvPolynomial.eval y (scalarLinearSubst A p) = MvPolynomial.eval (linearSubstMap A y) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp, linearSubstMap_apply]

/-- `p ∘ 1 = p`. -/
theorem scalarLinearSubst_idMatrix (p : MvPolynomial (Fin n) ℝ) :
    scalarLinearSubst (idMatrix n) p = p := by
  have h : scalarLinearSubst (idMatrix n) = AlgHom.id ℝ (MvPolynomial (Fin n) ℝ) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [scalarLinearSubst_X, AlgHom.id_apply, Finset.sum_eq_single j]
    · simp [idMatrix]
    · intro k _ hkj
      simp [idMatrix, Ne.symm hkj]
    · simp
  rw [h, AlgHom.id_apply]

/-- **A linear substitution preserves homogeneity**: every linear form `∑ₖ Aⱼₖ xₖ` is
homogeneous of degree one (mathlib's `MvPolynomial.IsHomogeneous.aeval`). -/
theorem isHomogeneous_scalarLinearSubst (A : Fin n → Fin n → ℝ) {p : MvPolynomial (Fin n) ℝ}
    {k : ℕ} (hp : p.IsHomogeneous k) : (scalarLinearSubst A p).IsHomogeneous k := by
  have h := hp.aeval (fun j => ∑ l, MvPolynomial.C (A j l) * MvPolynomial.X l) fun j =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => MvPolynomial.isHomogeneous_C_mul_X _ _
  rwa [one_mul] at h

/-- **The Laplacian commutes with an orthogonal change of variables**: for `A ∈ O(n)`,
`Δ (p ∘ A) = (Δ p) ∘ A`.  The chain rule gives `∑ᵢ ∑ⱼ ∑ₗ Aⱼᵢ Aₗᵢ (∂ₗ ∂ⱼ p) ∘ A`, and the rows of
`A` are orthonormal. -/
theorem scalarLaplacian_scalarLinearSubst {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (scalarLinearSubst A p) = scalarLinearSubst A (scalarLaplacian p) := by
  have hrow := of_mem_orthogonalGroup_iff.1 hA
  rw [scalarLaplacian_apply, scalarLaplacian_apply, map_sum (scalarLinearSubst A)]
  calc ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i (scalarLinearSubst A p))
      = ∑ i, ∑ j, ∑ l, MvPolynomial.C (A j i * A l i) *
          scalarLinearSubst A (MvPolynomial.pderiv l (MvPolynomial.pderiv j p)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pderiv_scalarLinearSubst, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MvPolynomial.pderiv_C_mul, pderiv_scalarLinearSubst, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul MvPolynomial.C]
        ring
    _ = ∑ j, ∑ l, MvPolynomial.C (∑ i, A j i * A l i) *
          scalarLinearSubst A (MvPolynomial.pderiv l (MvPolynomial.pderiv j p)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_sum, Finset.sum_mul]
    _ = ∑ j, scalarLinearSubst A (MvPolynomial.pderiv j (MvPolynomial.pderiv j p)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hrow, apply_ite MvPolynomial.C, map_one, map_zero, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **An orthogonal change of variables preserves the homogeneous harmonic polynomials** of
each degree. -/
theorem scalarLinearSubst_mem_scalarHarmonicSubmodule {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) :
    scalarLinearSubst A p ∈ scalarHarmonicSubmodule n k := by
  rw [mem_scalarHarmonicSubmodule] at hp ⊢
  refine ⟨isHomogeneous_scalarLinearSubst A hp.1, ?_⟩
  rw [ScalarHarmonic, scalarLaplacian_scalarLinearSubst hA, hp.2, map_zero]

/-- A linear substitution preserves the homogeneous Clifford polynomials of each degree. -/
theorem cliffordLinearSubst_mem_homogeneousCliffordSubmodule (A : Fin n → Fin n → ℝ) {k : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n k) :
    cliffordLinearSubst A f ∈ homogeneousCliffordSubmodule n k := by
  obtain ⟨t, rfl⟩ : ∃ t, homogeneousCliffordInclusion n k t = f := hf
  induction t using TensorProduct.inductionOn with
  | tmul a q =>
      rw [homogeneousCliffordInclusion_tmul, cliffordLinearSubst_tmul]
      exact ⟨a ⊗ₜ[ℝ] ⟨scalarLinearSubst A q.1, (MvPolynomial.mem_homogeneousSubmodule _ _).2
        (isHomogeneous_scalarLinearSubst A ((MvPolynomial.mem_homogeneousSubmodule _ _).1 q.2))⟩,
        rfl⟩
  | add t₁ t₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂

/-- **The Clifford Laplacian commutes with an orthogonal change of variables**:
`Δ (f ∘ A) = (Δ f) ∘ A` for `A ∈ O(n)`. -/
theorem polynomialLaplacian_cliffordLinearSubst {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : CliffordPolynomial n) :
    polynomialLaplacian (cliffordLinearSubst A f) =
      cliffordLinearSubst A (polynomialLaplacian f) := by
  have hrow := of_mem_orthogonalGroup_iff.1 hA
  rw [polynomialLaplacian_eq_sum, polynomialLaplacian_eq_sum, map_sum (cliffordLinearSubst A)]
  calc ∑ i, polynomialPartialDerivative i (polynomialPartialDerivative i
        (cliffordLinearSubst A f))
      = ∑ i, ∑ j, ∑ l, (A j i * A l i) • cliffordLinearSubst A
          (polynomialPartialDerivative l (polynomialPartialDerivative j f)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [polynomialPartialDerivative_cliffordLinearSubst, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.map_smul_of_tower, polynomialPartialDerivative_cliffordLinearSubst,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _
    _ = ∑ j, ∑ l, (∑ i, A j i * A l i) • cliffordLinearSubst A
          (polynomialPartialDerivative l (polynomialPartialDerivative j f)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_smul.symm
    _ = ∑ j, cliffordLinearSubst A
          (polynomialPartialDerivative j (polynomialPartialDerivative j f)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hrow, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]

/-- **An orthogonal change of variables preserves the Clifford-valued homogeneous harmonic
polynomials** of each degree. -/
theorem cliffordLinearSubst_mem_homogeneousHarmonicSubmodule {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousHarmonicSubmodule n k) :
    cliffordLinearSubst A f ∈ homogeneousHarmonicSubmodule n k := by
  rw [mem_homogeneousHarmonicSubmodule] at hf ⊢
  refine ⟨cliffordLinearSubst_mem_homogeneousCliffordSubmodule A hf.1, ?_⟩
  rw [PolynomialHarmonic, polynomialLaplacian_cliffordLinearSubst hA, hf.2, map_zero]

/-! ## The action of `O(n)` on polynomials -/

/-- The action of `A ∈ O(n)` on real polynomials, `(A · p)(x) = p(A⁻¹ x)`. -/
def scalarOrthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (scalarLinearSubst (orthogonalMatrix A⁻¹)).toLinearMap

/-- Unfolding the action; true by `rfl`. -/
theorem scalarOrthogonalAction_apply (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    scalarOrthogonalAction A p = scalarLinearSubst (orthogonalMatrix A⁻¹) p :=
  rfl

/-- **`O(n)` acts on real polynomials**, as a monoid homomorphism into the linear
endomorphisms: `1 · p = p` and `(A B) · p = A · (B · p)`. -/
def scalarOrthogonalActionHom (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →* Module.End ℝ (MvPolynomial (Fin n) ℝ) where
  toFun := scalarOrthogonalAction
  map_one' := LinearMap.ext fun p => by
    rw [scalarOrthogonalAction_apply, inv_one, orthogonalMatrix_one, scalarLinearSubst_idMatrix]
    rfl
  map_mul' A B := LinearMap.ext fun p => by
    rw [Module.End.mul_apply, scalarOrthogonalAction_apply, scalarOrthogonalAction_apply,
      scalarOrthogonalAction_apply, scalarLinearSubst_comp, mul_inv_rev, orthogonalMatrix_mul]

/-- **`O(n)` acts on each space of homogeneous harmonic polynomials.** -/
theorem scalarOrthogonalAction_mem_scalarHarmonicSubmodule
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) :
    scalarOrthogonalAction A p ∈ scalarHarmonicSubmodule n k :=
  scalarLinearSubst_mem_scalarHarmonicSubmodule (A⁻¹).2 hp

/-- The image of `H_k` under `A ∈ O(n)` is all of `H_k`. -/
theorem map_scalarOrthogonalAction_scalarHarmonicSubmodule
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (k : ℕ) :
    (scalarHarmonicSubmodule n k).map (scalarOrthogonalAction A) = scalarHarmonicSubmodule n k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun p hp =>
    scalarOrthogonalAction_mem_scalarHarmonicSubmodule A hp) fun p hp => ?_
  refine ⟨scalarOrthogonalAction A⁻¹ p,
    scalarOrthogonalAction_mem_scalarHarmonicSubmodule A⁻¹ hp, ?_⟩
  have h := LinearMap.congr_fun ((scalarOrthogonalActionHom n).map_mul A A⁻¹) p
  rw [mul_inv_cancel, map_one] at h
  exact h.symm

/-- The action of `A ∈ O(n)` on Clifford polynomials, coefficientwise:
`(A · f)(x) = f(A⁻¹ x)`. -/
def orthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  (cliffordLinearSubst (orthogonalMatrix A⁻¹)).restrictScalars ℝ

/-- Unfolding the action; true by `rfl`. -/
theorem orthogonalAction_apply (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : CliffordPolynomial n) :
    orthogonalAction A f = cliffordLinearSubst (orthogonalMatrix A⁻¹) f :=
  rfl

/-- **`O(n)` acts on Clifford polynomials**, as a monoid homomorphism into the real-linear
endomorphisms. -/
def orthogonalActionHom (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →* Module.End ℝ (CliffordPolynomial n) where
  toFun := orthogonalAction
  map_one' := LinearMap.ext fun f => by
    rw [orthogonalAction_apply, inv_one, orthogonalMatrix_one, cliffordLinearSubst_idMatrix]
    rfl
  map_mul' A B := LinearMap.ext fun f => by
    rw [Module.End.mul_apply, orthogonalAction_apply, orthogonalAction_apply,
      orthogonalAction_apply, cliffordLinearSubst_comp, mul_inv_rev, orthogonalMatrix_mul]

/-- **`O(n)` acts on each space of Clifford-valued homogeneous harmonic polynomials.** -/
theorem orthogonalAction_mem_homogeneousHarmonicSubmodule (A : Matrix.orthogonalGroup (Fin n) ℝ)
    {k : ℕ} {f : CliffordPolynomial n} (hf : f ∈ homogeneousHarmonicSubmodule n k) :
    orthogonalAction A f ∈ homogeneousHarmonicSubmodule n k :=
  cliffordLinearSubst_mem_homogeneousHarmonicSubmodule (A⁻¹).2 hf

/-- The image of the Clifford-valued `H_k` under `A ∈ O(n)` is all of it. -/
theorem map_orthogonalAction_homogeneousHarmonicSubmodule (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (k : ℕ) :
    (homogeneousHarmonicSubmodule n k).map (orthogonalAction A) =
      homogeneousHarmonicSubmodule n k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf =>
    orthogonalAction_mem_homogeneousHarmonicSubmodule A hf) fun f hf => ?_
  refine ⟨orthogonalAction A⁻¹ f, orthogonalAction_mem_homogeneousHarmonicSubmodule A⁻¹ hf, ?_⟩
  have h := LinearMap.congr_fun ((orthogonalActionHom n).map_mul A A⁻¹) f
  rw [mul_inv_cancel, map_one] at h
  exact h.symm

/-! ## Restriction to the sphere intertwines the actions -/

/-- **Restriction commutes with the change of variables**: `(p ∘ A)|_S = p|_S ∘ A`. -/
theorem scalarSphereRestrict_scalarLinearSubst (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n (scalarLinearSubst (orthogonalMatrix A) p) =
      fun ω => scalarSphereRestrict n p (orthogonalSphereHomeomorph A ω) := by
  funext ω
  rw [scalarSphereRestrict_apply, scalarSphereRestrict_apply, eval_scalarLinearSubst,
    euclideanSpaceEquiv_orthogonalSphereHomeomorph]

/-- `(A · p)|_S = p|_S ∘ A⁻¹`. -/
theorem scalarSphereRestrict_scalarOrthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n (scalarOrthogonalAction A p) =
      fun ω => scalarSphereRestrict n p (orthogonalSphereHomeomorph A⁻¹ ω) :=
  scalarSphereRestrict_scalarLinearSubst A⁻¹ p

/-- The Clifford-valued version: `(f ∘ A)|_S = f|_S ∘ A`. -/
theorem sphereRestrict_cliffordLinearSubst (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : CliffordPolynomial n) :
    sphereRestrict n (cliffordLinearSubst (orthogonalMatrix A) f) =
      fun ω => sphereRestrict n f (orthogonalSphereHomeomorph A ω) := by
  funext ω
  rw [sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_cliffordLinearSubst,
    euclideanSpaceEquiv_orthogonalSphereHomeomorph]

/-- `(A · f)|_S = f|_S ∘ A⁻¹`. -/
theorem sphereRestrict_orthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : CliffordPolynomial n) :
    sphereRestrict n (orthogonalAction A f) =
      fun ω => sphereRestrict n f (orthogonalSphereHomeomorph A⁻¹ ω) :=
  sphereRestrict_cliffordLinearSubst A⁻¹ f

/-- **`O(n)` acts on the spherical harmonics of each degree**: if `F ∈ H_k(S^{n−1})`, then
`F ∘ A ∈ H_k(S^{n−1})`. -/
theorem comp_orthogonalSphereHomeomorph_mem_sphericalHarmonicSubmodule
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {F : unitSphere n → ℝ}
    (hF : F ∈ sphericalHarmonicSubmodule n k) :
    (fun ω => F (orthogonalSphereHomeomorph A ω)) ∈ sphericalHarmonicSubmodule n k := by
  obtain ⟨p, hp, rfl⟩ := hF
  exact ⟨_, scalarLinearSubst_mem_scalarHarmonicSubmodule A.2 hp,
    scalarSphereRestrict_scalarLinearSubst A p⟩

/-- The Clifford-valued version: the restrictions of `Cl_{0,n}`-valued homogeneous harmonic
polynomials of degree `k` are carried to themselves by `F ↦ F ∘ A`. -/
theorem comp_orthogonalSphereHomeomorph_mem_map_homogeneousHarmonicSubmodule
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : F ∈ (homogeneousHarmonicSubmodule n k).map (sphereRestrict n)) :
    (fun ω => F (orthogonalSphereHomeomorph A ω)) ∈
      (homogeneousHarmonicSubmodule n k).map (sphereRestrict n) := by
  obtain ⟨f, hf, rfl⟩ := hF
  exact ⟨_, cliffordLinearSubst_mem_homogeneousHarmonicSubmodule A.2 hf,
    sphereRestrict_cliffordLinearSubst A f⟩

/-! ## The unitary action on `L²(S^{n−1})` -/

/-- **The action of `A ∈ O(n)` on `L²(σ)`**, `f ↦ f ∘ A⁻¹`: a linear isometry, because `σ` is
rotation invariant (mathlib's `Lp.compMeasurePreservingₗᵢ`). -/
def sphereOrthogonalLp (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Lp ℝ 2 (sphereMeasure n) →ₗᵢ[ℝ] Lp ℝ 2 (sphereMeasure n) :=
  Lp.compMeasurePreservingₗᵢ ℝ (orthogonalSphereHomeomorph A⁻¹)
    (measurePreserving_orthogonalSphereHomeomorph A⁻¹)

/-- The class `A · f` is represented by `f ∘ A⁻¹`. -/
theorem sphereOrthogonalLp_ae_eq (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : Lp ℝ 2 (sphereMeasure n)) :
    sphereOrthogonalLp A f =ᵐ[sphereMeasure n] fun ω => f (orthogonalSphereHomeomorph A⁻¹ ω) :=
  Lp.coeFn_compMeasurePreserving f _

/-- `1 · f = f` on `L²(σ)`. -/
theorem sphereOrthogonalLp_one (f : Lp ℝ 2 (sphereMeasure n)) : sphereOrthogonalLp 1 f = f := by
  apply Lp.ext
  filter_upwards [sphereOrthogonalLp_ae_eq 1 f] with ω h
  rw [h, inv_one, orthogonalSphereHomeomorph_one]

/-- `(A B) · f = A · (B · f)` on `L²(σ)`. -/
theorem sphereOrthogonalLp_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : Lp ℝ 2 (sphereMeasure n)) :
    sphereOrthogonalLp (A * B) f = sphereOrthogonalLp A (sphereOrthogonalLp B f) := by
  apply Lp.ext
  filter_upwards [sphereOrthogonalLp_ae_eq (A * B) f,
    sphereOrthogonalLp_ae_eq A (sphereOrthogonalLp B f),
    (measurePreserving_orthogonalSphereHomeomorph A⁻¹).quasiMeasurePreserving.ae_eq_comp
      (sphereOrthogonalLp_ae_eq B f)] with ω h₁ h₂ h₃
  simp only [Function.comp_apply] at h₃
  rw [h₁, h₂, h₃, mul_inv_rev,
    orthogonalSphereHomeomorph_mul]

/-- The action on `L²(σ)` is onto, hence **unitary**. -/
theorem sphereOrthogonalLp_surjective (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Function.Surjective (sphereOrthogonalLp A) := fun f =>
  ⟨sphereOrthogonalLp A⁻¹ f, by rw [← sphereOrthogonalLp_mul, mul_inv_cancel,
    sphereOrthogonalLp_one]⟩

/-- **The action preserves the inner product of `L²(σ)`**:
`⟨A · f, A · g⟩ = ⟨f, g⟩`. -/
theorem inner_sphereOrthogonalLp (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : Lp ℝ 2 (sphereMeasure n)) :
    inner ℝ (sphereOrthogonalLp A f) (sphereOrthogonalLp A g) = inner ℝ f g :=
  (sphereOrthogonalLp A).inner_map_map f g

/-- On restrictions of polynomials, the `L²` action is the polynomial one:
`A · (p|_S) = (A · p)|_S`. -/
theorem sphereOrthogonalLp_sphereRestrictLp (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    sphereOrthogonalLp A (sphereRestrictLp n p) = sphereRestrictLp n (scalarOrthogonalAction A p) := by
  apply Lp.ext
  filter_upwards [sphereOrthogonalLp_ae_eq A (sphereRestrictLp n p),
    (measurePreserving_orthogonalSphereHomeomorph A⁻¹).quasiMeasurePreserving.ae_eq_comp
      (sphereRestrictLp_ae_eq p),
    sphereRestrictLp_ae_eq (n := n) (scalarOrthogonalAction A p)] with ω h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₃, h₂,
    scalarSphereRestrict_scalarOrthogonalAction]

/-- **`O(n)` preserves the degree-`k` spherical harmonics in `L²(σ)`.** -/
theorem sphereOrthogonalLp_mem_sphericalHarmonicLp (A : Matrix.orthogonalGroup (Fin n) ℝ)
    {k : ℕ} {f : Lp ℝ 2 (sphereMeasure n)} (hf : f ∈ sphericalHarmonicLp n k) :
    sphereOrthogonalLp A f ∈ sphericalHarmonicLp n k := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨_, scalarOrthogonalAction_mem_scalarHarmonicSubmodule A hp,
    (sphereOrthogonalLp_sphereRestrictLp A p).symm⟩

/-- The image of the degree-`k` spherical harmonics in `L²(σ)` under `A ∈ O(n)` is all of
them. -/
theorem map_sphereOrthogonalLp_sphericalHarmonicLp (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (k : ℕ) :
    (sphericalHarmonicLp n k).map (sphereOrthogonalLp A).toLinearMap = sphericalHarmonicLp n k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf =>
    sphereOrthogonalLp_mem_sphericalHarmonicLp A hf) fun f hf => ?_
  refine ⟨sphereOrthogonalLp A⁻¹ f, sphereOrthogonalLp_mem_sphericalHarmonicLp A⁻¹ hf, ?_⟩
  change sphereOrthogonalLp A (sphereOrthogonalLp A⁻¹ f) = f
  rw [← sphereOrthogonalLp_mul, mul_inv_cancel, sphereOrthogonalLp_one]

/-- **`O(n)` preserves the closed subspace spanned by the degree-`k` spherical harmonics** in
`L²(σ)`: the action is continuous. -/
theorem sphereOrthogonalLp_mem_topologicalClosure_sphericalHarmonicLp
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {f : Lp ℝ 2 (sphereMeasure n)}
    (hf : f ∈ (sphericalHarmonicLp n k).topologicalClosure) :
    sphereOrthogonalLp A f ∈ (sphericalHarmonicLp n k).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf ⊢
  exact map_mem_closure (sphereOrthogonalLp A).continuous hf fun g hg =>
    sphereOrthogonalLp_mem_sphericalHarmonicLp A hg

/-! ## The `Spin` action on the sphere -/

/-- The `Spin` action on Clifford-valued functions on the sphere, `L(s) F (ω) = s F(s̄ ω s)`: the
sphere form of `spinActionLinear` (`sphereRestrict_spinActionLinear`), with the point
`s̄ ω s = A_s ω` (`ι_linearSubstMap_spinMatrix`). -/
def sphereSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (F : unitSphere n → EuclideanCliffordAlgebra n) : unitSphere n → EuclideanCliffordAlgebra n :=
  fun ω => (s : EuclideanCliffordAlgebra n) * F (orthogonalSphereHomeomorph (spinOrthogonal s) ω)

/-- **Restriction intertwines the polynomial and the spherical `Spin` actions.** -/
theorem sphereRestrict_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    (P : CliffordPolynomial n) :
    sphereRestrict n (spinActionLinear s P) = sphereSpinAction s (sphereRestrict n P) := by
  funext ω
  rw [sphereRestrict_apply, cliffordPolynomialRealize_spinActionLinear]
  simp only [smoothSpinAction, sphereSpinAction, sphereRestrict_apply,
    euclideanSpaceEquiv_orthogonalSphereHomeomorph, orthogonalMatrix_spinOrthogonal]

/-- **The `Spin` action preserves `M_k`**, the homogeneous monogenic polynomials of degree `k`:
it preserves homogeneity (a substitution, then a constant left factor) and monogenicity
(`polynomialMonogenic_spinActionLinear`). -/
theorem spinActionLinear_mem_homogeneousMonogenicSubmodule
    (s : spinGroup (euclideanQuadraticForm n)) {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    spinActionLinear s f ∈ homogeneousMonogenicSubmodule n k := by
  rw [mem_homogeneousMonogenicSubmodule] at hf ⊢
  refine ⟨?_, polynomialMonogenic_spinActionLinear s hf.2⟩
  rw [spinActionLinear_apply]
  exact (homogeneousCliffordSubmodule n k).smul_mem _
    (cliffordLinearSubst_mem_homogeneousCliffordSubmodule _ hf.1)

/-- The `Spin` action preserves the position images `x M_k`, since `[X, L(s)] = 0`
(`polynomialPosition_spinActionLinear`). -/
theorem spinActionLinear_mem_homogeneousMonogenicPositionSubmodule
    (s : spinGroup (euclideanQuadraticForm n)) {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicPositionSubmodule n k) :
    spinActionLinear s f ∈ homogeneousMonogenicPositionSubmodule n k := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨spinActionLinear s g, spinActionLinear_mem_homogeneousMonogenicSubmodule s hg,
    polynomialPosition_spinActionLinear s g⟩

/-- **The `Spin` action preserves the spherical monogenics of each degree.** -/
theorem sphereSpinAction_mem_sphericalMonogenicSubmodule (s : spinGroup (euclideanQuadraticForm n))
    {k : ℕ} {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : F ∈ sphericalMonogenicSubmodule n k) :
    sphereSpinAction s F ∈ sphericalMonogenicSubmodule n k := by
  obtain ⟨f, hf, rfl⟩ := hF
  exact ⟨_, spinActionLinear_mem_homogeneousMonogenicSubmodule s hf,
    sphereRestrict_spinActionLinear s f⟩

/-- The Clifford conjugation is mathlib's `star` on `Cl_{0,n}`. -/
theorem cliffordConj_eq_star (a : EuclideanCliffordAlgebra n) : cliffordConj a = star a := by
  rw [cliffordConj_apply, CliffordAlgebra.star_def]

/-- `(s a)‾ (s b) = ā b` for `s ∈ Spin`, since `s̄ s = 1`. -/
theorem cliffordConj_mul_mul_of_spin (s : spinGroup (euclideanQuadraticForm n))
    (a b : EuclideanCliffordAlgebra n) :
    cliffordConj ((s : EuclideanCliffordAlgebra n) * a) * ((s : EuclideanCliffordAlgebra n) * b) =
      cliffordConj a * b := by
  rw [cliffordConj_mul, cliffordConj_eq_star (s : EuclideanCliffordAlgebra n), mul_assoc,
    ← mul_assoc (star _), pinGroup.star_mul_self_of_mem s.2.1, one_mul]

/-- **The `Spin` action is unitary for the Clifford-valued pairing on the sphere**:
`⟨L(s) f, L(s) g⟩_σ = ⟨f, g⟩_σ` for all `f`, `g`, with no hypothesis
([DSS92, II.1.11.1, p. 209]).  The factor `s̄ s = 1` cancels, and `σ` is invariant under
`ω ↦ s̄ ω s`. -/
theorem sphereInner_sphereSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereInner (sphereSpinAction s f) (sphereSpinAction s g) = sphereInner f g := by
  simp only [sphereInner, sphereSpinAction, cliffordConj_mul_mul_of_spin]
  exact sphereIntegral_comp_orthogonalSphereHomeomorph (spinOrthogonal s)
    fun ω => cliffordConj (f ω) * g ω

/-- **The `Spin` action is unitary for the real pairing on the sphere**:
`∫ [(L(s) f)‾ L(s) g]₀ dσ = ∫ [f̄ g]₀ dσ`, with no hypothesis. -/
theorem sphereScalarInner_sphereSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereScalarInner (sphereSpinAction s f) (sphereSpinAction s g) = sphereScalarInner f g := by
  simp only [sphereScalarInner, sphereSpinAction, cliffordConj_mul_mul_of_spin]
  exact integral_comp_orthogonalSphereHomeomorph (spinOrthogonal s)
    fun ω => cliffordScalarCoord n (cliffordConj (f ω) * g ω)

/-! ## The `Spin` action on `L²(S^{n−1}; Cl_{0,n})` -/

/-- **The `Spin` action on `L²(σ; Cl_{0,n})`** (in the monomial coordinates of
`Spherical/Completeness.lean`), `f ↦ s f(s̄ ω s)`: a continuous linear map. -/
def sphereSpinLp (s : spinGroup (euclideanQuadraticForm n)) :
    Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n) →L[ℝ]
      Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n) :=
  (cliffordCoordinateMap (LinearMap.mulLeft ℝ (s : EuclideanCliffordAlgebra n))).compLpL 2
      (sphereMeasure n) ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ (orthogonalSphereHomeomorph (spinOrthogonal s))
      (measurePreserving_orthogonalSphereHomeomorph (spinOrthogonal s))).toContinuousLinearMap

/-- On restrictions of polynomials, the `L²` `Spin` action is the polynomial one. -/
theorem sphereSpinLp_sphereRestrictCoordLp (s : spinGroup (euclideanQuadraticForm n))
    (P : CliffordPolynomial n) :
    sphereSpinLp s (sphereRestrictCoordLp n P) = sphereRestrictCoordLp n (spinActionLinear s P) := by
  apply Lp.ext
  have h₀ := Lp.coeFn_compMeasurePreserving (sphereRestrictCoordLp n P)
    (measurePreserving_orthogonalSphereHomeomorph (spinOrthogonal s))
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := sphereMeasure n)
      (cliffordCoordinateMap (LinearMap.mulLeft ℝ (s : EuclideanCliffordAlgebra n)))
      (Lp.compMeasurePreserving _ (measurePreserving_orthogonalSphereHomeomorph
        (spinOrthogonal s)) (sphereRestrictCoordLp n P)),
    h₀,
    (measurePreserving_orthogonalSphereHomeomorph
      (spinOrthogonal s)).quasiMeasurePreserving.ae_eq_comp (sphereRestrictCoordLp_ae_eq P),
    sphereRestrictCoordLp_ae_eq (n := n) (spinActionLinear s P)] with ω h₁ h₂ h₃ h₄
  rw [show sphereSpinLp s (sphereRestrictCoordLp n P) ω = _ from h₁, h₂, h₄,
    h₃, sphereRestrict_spinActionLinear]
  simp only [Function.comp_apply, sphereCoordinates_apply, cliffordCoordinateMap_apply,
    LinearMap.mulLeft_apply, sphereSpinAction]

/-- **The `Spin` action preserves the degree-`k` spherical monogenics in `L²(σ; Cl_{0,n})`.** -/
theorem sphereSpinLp_mem_sphericalMonogenicLp (s : spinGroup (euclideanQuadraticForm n)) {k : ℕ}
    {f : Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n)}
    (hf : f ∈ sphericalMonogenicLp n k) : sphereSpinLp s f ∈ sphericalMonogenicLp n k := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨_, spinActionLinear_mem_homogeneousMonogenicSubmodule s hP,
    (sphereSpinLp_sphereRestrictCoordLp s P).symm⟩

/-- The `Spin` action preserves the position images `ω M_k(ω)` in `L²(σ; Cl_{0,n})`. -/
theorem sphereSpinLp_mem_sphericalMonogenicPositionLp (s : spinGroup (euclideanQuadraticForm n))
    {k : ℕ} {f : Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n)}
    (hf : f ∈ sphericalMonogenicPositionLp n k) :
    sphereSpinLp s f ∈ sphericalMonogenicPositionLp n k := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨_, spinActionLinear_mem_homogeneousMonogenicPositionSubmodule s hP,
    (sphereSpinLp_sphereRestrictCoordLp s P).symm⟩

/-! ## A reflection exchanging two points of equal norm -/

/-- **A reflection maps `x` to any `y` of the same norm**: for `∑ₖ xₖ² = ∑ₖ yₖ²` there is
`A ∈ O(n)` with `A x = y` that fixes every `z` with `∑ₖ zₖ (xₖ − yₖ) = 0` — the reflection in
`(x − y)^⊥`, or the identity if `x = y`.  Every `n`.  This is the one construction behind the
transitivity of `O(n)` on spheres (`Axial/Domain.lean`) and its two-point homogeneity on
`S^{n−1}` (`Spherical/Zonal.lean`). -/
theorem exists_reflection_linearSubstMap_eq {x y : EuclideanPoint n}
    (hxy : ∑ k, x k ^ 2 = ∑ k, y k ^ 2) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ, linearSubstMap (orthogonalMatrix A) x = y ∧
      ∀ z : EuclideanPoint n, ∑ k, z k * (x k - y k) = 0 →
        linearSubstMap (orthogonalMatrix A) z = z := by
  by_cases hxy' : x = y
  · exact ⟨1, by rw [orthogonalMatrix_one, linearSubstMap_idMatrix, hxy'],
      fun z _ => by rw [orthogonalMatrix_one, linearSubstMap_idMatrix]⟩
  set d : EuclideanPoint n := x - y with hd
  set N : ℝ := ∑ k, d k ^ 2 with hN
  have hNpos : 0 < N := by
    rcases (Finset.sum_nonneg fun k _ => sq_nonneg (d k)).lt_or_eq with h | h
    · exact h
    · exfalso
      refine hxy' (funext fun k => ?_)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (d k)).1 h.symm k
        (Finset.mem_univ k)
      have : x k - y k = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hk
      exact sub_eq_zero.1 this
  set w : Fin n → ℝ := fun k => d k / Real.sqrt N with hw
  have hww : ∀ j k, w j * w k = d j * d k / N := fun j k => by
    rw [hw, div_mul_div_comm, Real.mul_self_sqrt hNpos.le]
  have hunit : ∑ k, w k ^ 2 = 1 := by
    simp only [sq, hww, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hNpos.ne', hN]
    exact Finset.sum_congr rfl fun k _ => (sq (d k)).symm
  have key : 2 * ∑ k, d k * x k = N := by
    have : N - 2 * ∑ k, d k * x k = ∑ k, y k ^ 2 - ∑ k, x k ^ 2 := by
      simp only [hN, hd, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hxy, sub_self, sub_eq_zero] at this
    exact this.symm
  have hmul : ∀ (v : EuclideanPoint n) (j : Fin n),
      ∑ k, 2 * w j * w k * v k = d j * (2 * ∑ k, d k * v k) / N := fun v j => by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc 2, mul_comm 2, mul_assoc, hww]
    ring
  refine ⟨reflectionOrthogonal hunit, ?_, fun z hz => ?_⟩
  · funext j
    rw [linearSubstMap_apply, orthogonalMatrix_reflectionOrthogonal]
    simp only [reflectionMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hmul, key, mul_div_assoc, div_self hNpos.ne', mul_one, hd, Pi.sub_apply]
    ring
  · funext j
    rw [linearSubstMap_apply, orthogonalMatrix_reflectionOrthogonal]
    simp only [reflectionMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hz' : ∑ k, d k * z k = 0 := by
      rw [← hz]
      exact Finset.sum_congr rfl fun k _ => by rw [hd, Pi.sub_apply]; ring
    rw [hmul, hz', mul_zero, mul_zero, zero_div, sub_zero]

end CliffordAnalysis
