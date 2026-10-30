/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.BallDivergence
public import CliffordAnalysis.Spherical.SphericalDiracL2
public import CliffordAnalysis.Smooth.Euler
public import CliffordAnalysis.Smooth.Position
public import CliffordAnalysis.Spherical.CauchyKernel
public import CliffordAnalysis.Spherical.ProjectionKernel

/-!
# The spherical Dirac operator on smooth functions: symmetry and the `L²` domain

[DSS92, II.1.12], [BDS82, 28.9 (ii′), p. 221]: on smooth functions `Γ = −x D − E` is symmetric
for the pairing `(f, g) = ∫_{S^{n−1}} f̄ g dσ`, and the `L²` class of the trace of a smooth function
lies in the domain of the self-adjoint operator `Γ` of `Spherical/SphericalDiracL2.lean`, with
`Γ [g] = [Γ g]` — the step needed for the converse of 28.9 (ii′).

* `smoothAngularPart`, `smoothAngular_eq_sum_smoothAngularPart` — **`Γ` through angular
  derivatives**: `Γ f = −½ ∑_{i,j} eᵢ eⱼ L_{ij} f`, `L_{ij} = xᵢ ∂ⱼ − xⱼ ∂ᵢ`, from
  `eⱼ eᵢ = −eᵢ eⱼ − 2δᵢⱼ`.
* `cliffordCoordinates_smoothAngularPart`, `sphereIntegral_smoothAngularPart_eq_zero` — **angular
  derivatives integrate to zero over the sphere**, `∫_{S^{n−1}} L_{ij} H dσ = 0` for `H` smooth:
  `L_{ij} H` is the derivative along the rotation field of the plane `(i, j)`, and `σ` is invariant
  under those rotations (`integral_fderiv_angularField_eq_zero`).
* `cliffordConj_smoothAngular_mul_sub` — `(Γg)‾ h − ḡ Γh = ½ ∑_{i,j} L_{ij}(ḡ eᵢeⱼ h)`, by the
  product rule (`smoothAngularPart_cliffordConj_mul`) and `(eᵢeⱼ)‾ = eⱼeᵢ`, `L_{ji} = −L_{ij}`.
* `sphereInner_smoothAngular` — **`Γ` is symmetric on smooth functions**:
  `∫ (Γg)‾ h dσ = ∫ ḡ Γh dσ`.
* `cliffordPolynomialRealize_polynomialAngular` — realization intertwines the polynomial and the
  smooth `Γ`.
* `inner_sphereContinuousL2_smoothAngular`, `mem_graph_sphereAngularL2_of_cliffordSmooth` —
  **`[g|_S]` is in the domain of `Γ` with `Γ [g|_S] = [(Γg)|_S]`**, `n ≥ 1`: against the restricted
  polynomials of each piece `M_k`, `ω M_k` of the Hilbert sum, `[Γg]` pairs as `μ [g]`, so its
  projections are `μ` times those of `[g]`, and `Γ` is the diagonal operator with these
  eigenvalues (`mem_graph_diagonalOperator_iff`).
* `CliffordSmooth.smoothAngularPart`, `CliffordSmooth.smoothAngular` — smoothness is kept by
  `L_{ij}` and `Γ`.

## Deviations from the source

The source's `Γ` acts on functions on the sphere; here on smooth functions on `ℝⁿ`, of which only
the traces enter. The domain statement is through the projections onto the pieces of the Hilbert
sum rather than through the adjoint of `Γ` restricted to polynomials.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-- The angular derivative `L_{ij} f = xᵢ ∂ⱼ f − xⱼ ∂ᵢ f`. -/
def smoothAngularPart (i j : Fin n) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => x i • smoothPartial j f x - x j • smoothPartial i f x

/-- `eⱼ eᵢ = −eᵢ eⱼ − 2δᵢⱼ`. -/
theorem ι_mul_ι_swap_standardBasisVector (i j : Fin n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) +
        algebraMap ℝ (EuclideanCliffordAlgebra n) (-2 * standardBasisVector j i) := by
  rw [← ι_standardBasisVector_mul_ι_add (standardBasisVector j) i]
  abel

/-- **`Γ` through the angular derivatives**: `Γ f = −½ ∑_{i,j} eᵢ eⱼ L_{ij} f`. -/
theorem smoothAngular_eq_sum_smoothAngularPart
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    smoothAngular f x = -((1 / 2 : ℝ) • ∑ i, ∑ j,
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) *
          smoothAngularPart i j f x) := by
  set e : Fin n → EuclideanCliffordAlgebra n :=
    fun i => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) with he
  set d : Fin n → EuclideanCliffordAlgebra n := fun j => smoothPartial j f x with hd
  have hL : ∑ i, ∑ j, e i * e j * smoothAngularPart i j f x =
      2 • ∑ i, ∑ j, x i • (e i * e j * d j) + 2 • ∑ i, x i • d i := by
    have h1 : ∑ i, ∑ j, e i * e j * smoothAngularPart i j f x =
        ∑ i, ∑ j, x i • (e i * e j * d j) - ∑ i, ∑ j, x i • (e j * e i * d j) := by
      simp only [smoothAngularPart, mul_sub, mul_smul_comm, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
    rw [h1]
    have h2 : ∀ i j, x i • (e j * e i * d j) =
        -(x i • (e i * e j * d j)) + (-2 * standardBasisVector j i * x i) • d j := fun i j => by
      rw [he, ι_mul_ι_swap_standardBasisVector, add_mul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_add, smul_smul, neg_mul, smul_neg]
      ring_nf
    simp only [h2, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have h3 : ∀ i, ∑ j, (-2 * standardBasisVector j i * x i) • d j = (-2 * x i) • d i := fun i => by
      rw [Finset.sum_eq_single i (fun j _ hji => by simp [standardBasisVector, Ne.symm hji])
        (by simp)]
      simp [standardBasisVector]
    rw [Finset.sum_congr rfl fun i _ => h3 i]
    have h4 : ∑ i, (-2 * x i) • d i = (-2 : ℝ) • ∑ i, x i • d i := by
      rw [Finset.smul_sum]
      simp only [mul_smul]
    rw [h4]
    module
  have hA : CliffordAlgebra.ι (euclideanQuadraticForm n) x * ∑ j, e j • d j =
      ∑ i, ∑ j, x i • (e i * e j * d j) := by
    rw [ι_eq_sum_smul_generator x, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_assoc]
  have hS : smoothAngular f x = -(CliffordAlgebra.ι (euclideanQuadraticForm n) x *
      ∑ j, e j • d j) - ∑ i, x i • d i := rfl
  rw [hL, hS, hA]
  module


/-- The angular derivative in coordinates is the derivative along the rotation field:
`[L_{ij} H](y) = D h(y)(yᵢ eⱼ − yⱼ eᵢ)`, `h = H ∘ (ℝ^n ≅ EuclideanSpace)` in coordinates. -/
theorem cliffordCoordinates_smoothAngularPart {H : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hH : CliffordSmooth H) (i j : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    euclideanCliffordCoordinateEquiv n (smoothAngularPart i j H (euclideanSpaceEquiv n y)) =
      fderiv ℝ (cliffordCoordinatesL2 H) y (angularField i j y) := by
  have hd : ∀ x, DifferentiableAt ℝ (cliffordCoordinates H) x := fun x =>
    (hH.differentiable (by simp)) x
  have hc : cliffordCoordinatesL2 H = cliffordCoordinates H ∘ euclideanSpaceEquiv n := rfl
  have hf : fderiv ℝ (cliffordCoordinatesL2 H) y =
      (fderiv ℝ (cliffordCoordinates H) (euclideanSpaceEquiv n y)).comp
        (euclideanSpaceEquiv n : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanPoint n) := by
    rw [hc]
    exact ((hd _).hasFDerivAt.comp y (euclideanSpaceEquiv n).hasFDerivAt).fderiv
  have hv : (euclideanSpaceEquiv n : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanPoint n)
      (angularField i j y) = y i • standardBasisVector j - y j • standardBasisVector i := by
    funext k
    simp [angularField, standardBasisVector, euclideanSpaceEquiv, Pi.single_apply]
  rw [hf, ContinuousLinearMap.comp_apply, hv, map_sub, map_smul, map_smul,
    ← cliffordCoordinates_smoothPartial_apply _ _ _ (hd _),
    ← cliffordCoordinates_smoothPartial_apply _ _ _ (hd _), smoothAngularPart, map_sub, map_smul,
    map_smul]
  rfl

/-- **Angular derivatives integrate to zero over the sphere** [DSS92, II.1.11]: for `H` smooth,
`∫_{S^{n−1}} L_{ij} H dσ = 0`, from the rotation invariance of `σ`
(`integral_fderiv_angularField_eq_zero`). -/
theorem sphereIntegral_smoothAngularPart_eq_zero {H : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hH : CliffordSmooth H) (i j : Fin n) :
    sphereIntegral (fun v : unitSphere n => smoothAngularPart i j H (euclideanSpaceEquiv n v)) =
      0 := by
  rcases eq_or_ne i j with rfl | hij
  · simp [smoothAngularPart, sphereIntegral, sphereCoordinates]
  have hh : ContDiffOn ℝ 1 (cliffordCoordinatesL2 H) univ :=
    ((hH.of_le (by exact_mod_cast le_top)).comp
      (euclideanSpaceEquiv n).contDiff).contDiffOn
  have h0 := integral_fderiv_angularField_eq_zero isOpen_univ hh (r := 1)
    (fun _ => mem_univ _) hij
  simp only [one_smul] at h0
  rw [sphereIntegral]
  convert map_zero (euclideanCliffordCoordinateEquiv n).symm using 2
  rw [← h0]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  rw [sphereCoordinates_apply]
  exact cliffordCoordinates_smoothAngularPart hH i j v


theorem CliffordSmooth.smoothAngularPart {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (i j : Fin n) : CliffordSmooth (smoothAngularPart i j f) := by
  have h := ((hf.smoothPartial j).coord_smul i).add
    (((hf.smoothPartial i).coord_smul j).comp_linearMap (-LinearMap.id))
  convert h using 1
  funext x
  simp [CliffordAnalysis.smoothAngularPart, sub_eq_add_neg]

/-- `L_{ji} = −L_{ij}`. -/
theorem smoothAngularPart_swap (i j : Fin n) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : smoothAngularPart j i f x = -smoothAngularPart i j f x := by
  simp only [smoothAngularPart, neg_sub]

theorem CliffordSmooth.smoothAngular {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) : CliffordSmooth (smoothAngular f) := by
  have h := (CliffordSmooth.sum Finset.univ fun i _ => CliffordSmooth.sum Finset.univ fun j _ =>
    (hf.smoothAngularPart i j).clifford_smul
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))).comp_linearMap
    (-((1 / 2 : ℝ) • LinearMap.id))
  convert h using 1
  funext x
  rw [smoothAngular_eq_sum_smoothAngularPart]
  simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]

/-- The angular derivative of `ḡ a h`, by the product rule. -/
theorem smoothAngularPart_cliffordConj_mul {g h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordSmooth g) (hh : CliffordSmooth h) (a : EuclideanCliffordAlgebra n) (i j : Fin n)
    (x : EuclideanPoint n) :
    smoothAngularPart i j (fun y => cliffordConj (g y) * (a * h y)) x =
      cliffordConj (smoothAngularPart i j g x) * (a * h x) +
        cliffordConj (g x) * (a * smoothAngularPart i j h x) := by
  have hdg := (hg.comp_linearMap cliffordConj).differentiable_cliffordCoordinates x
  have hdh : DifferentiableAt ℝ (cliffordCoordinates fun y => a * h y) x :=
    (hh.clifford_smul a).differentiable_cliffordCoordinates x
  have hp : ∀ k, smoothPartial k (fun y => cliffordConj (g y) * (a * h y)) x =
      cliffordConj (smoothPartial k g x) * (a * h x) +
        cliffordConj (g x) * (a * smoothPartial k h x) := fun k => by
    rw [smoothPartial_mul_apply k hdg hdh,
      smoothPartial_comp_linearMap_apply k cliffordConj (hg.differentiable_cliffordCoordinates x)]
    congr 2
    exact smoothPartial_comp_linearMap_apply k (LinearMap.mulLeft ℝ a)
      (hh.differentiable_cliffordCoordinates x)
  simp only [smoothAngularPart, hp, map_sub, map_smul, sub_mul, mul_sub, smul_mul_assoc,
    mul_smul_comm, smul_add]
  abel

/-- **The pointwise identity behind the symmetry of `Γ`**:
`(Γg)‾ h − ḡ Γh = ½ ∑_{i,j} L_{ij}(ḡ eᵢeⱼ h)`. -/
theorem cliffordConj_smoothAngular_mul_sub {g h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordSmooth g) (hh : CliffordSmooth h) (x : EuclideanPoint n) :
    cliffordConj (smoothAngular g x) * h x - cliffordConj (g x) * smoothAngular h x =
      (1 / 2 : ℝ) • ∑ i, ∑ j, smoothAngularPart i j (fun y => cliffordConj (g y) *
        ((CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) * h y)) x := by
  set e : Fin n → EuclideanCliffordAlgebra n :=
    fun i => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) with he
  have hΓ : cliffordConj (smoothAngular g x) =
      (1 / 2 : ℝ) • ∑ i, ∑ j, cliffordConj (smoothAngularPart i j g x) * (e i * e j) := by
    have hsw : ∀ a b, cliffordConj (smoothAngularPart b a g x) *
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector a) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector b)) =
        -(cliffordConj (smoothAngularPart a b g x) *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector a) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector b))) := fun a b => by
      rw [smoothAngularPart_swap, map_neg, neg_mul]
    rw [smoothAngular_eq_sum_smoothAngularPart, map_neg, map_smul]
    simp only [he, map_sum, cliffordConj_mul, cliffordConj_ι, neg_mul_neg]
    rw [Finset.sum_comm]
    simp only [hsw, Finset.sum_neg_distrib, smul_neg, neg_neg]
  rw [hΓ, smoothAngular_eq_sum_smoothAngularPart h x, smul_mul_assoc, Finset.sum_mul, mul_neg,
    mul_smul_comm, Finset.mul_sum, sub_neg_eq_add, ← smul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smoothAngularPart_cliffordConj_mul hg hh]
  simp only [mul_assoc, he]

/-- The trace of a smooth function on the sphere has continuous coordinates. -/
theorem continuous_sphereCoordinates_of_cliffordSmooth
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    Continuous (sphereCoordinates fun v : unitSphere n => f (euclideanSpaceEquiv n v)) :=
  hf.continuous.comp ((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val)

/-- **`Γ` is symmetric on smooth functions** [DSS92, II.1.12]: for `g`, `h` smooth on `ℝⁿ`,
`∫_{S^{n−1}} (Γg)‾ h dσ = ∫_{S^{n−1}} ḡ Γh dσ`; the difference is a sum of integrals of angular
derivatives (`cliffordConj_smoothAngular_mul_sub`), which vanish
(`sphereIntegral_smoothAngularPart_eq_zero`). -/
theorem sphereInner_smoothAngular {g h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordSmooth g) (hh : CliffordSmooth h) :
    sphereInner (fun v : unitSphere n => smoothAngular g (euclideanSpaceEquiv n v))
        (fun v => h (euclideanSpaceEquiv n v)) =
      sphereInner (fun v : unitSphere n => g (euclideanSpaceEquiv n v))
        (fun v => smoothAngular h (euclideanSpaceEquiv n v)) := by
  have hH : ∀ i j, CliffordSmooth (fun y => cliffordConj (g y) *
      ((CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)) * h y)) :=
    fun i j => (hg.comp_linearMap cliffordConj).mul (hh.clifford_smul _)
  have h1 := (hg.smoothAngular.comp_linearMap cliffordConj).mul hh
  have h2 := (hg.comp_linearMap cliffordConj).mul hh.smoothAngular
  rw [← sub_eq_zero, sphereInner, sphereInner, ← sphereIntegral_sub
    (integrable_sphereCoordinates (continuous_sphereCoordinates_of_cliffordSmooth h1))
    (integrable_sphereCoordinates (continuous_sphereCoordinates_of_cliffordSmooth h2))]
  simp only [cliffordConj_smoothAngular_mul_sub hg hh]
  rw [sphereIntegral_smul, sphereIntegral_finset_sum _ fun i _ =>
    integrable_sphereCoordinates (continuous_sphereCoordinates_of_cliffordSmooth
      (CliffordSmooth.sum Finset.univ fun j _ => (hH i j).smoothAngularPart i j))]
  rw [Finset.sum_eq_zero fun i _ => ?_, smul_zero]
  rw [sphereIntegral_finset_sum _ fun j _ =>
    integrable_sphereCoordinates (continuous_sphereCoordinates_of_cliffordSmooth
      ((hH i j).smoothAngularPart i j))]
  exact Finset.sum_eq_zero fun j _ => sphereIntegral_smoothAngularPart_eq_zero (hH i j) i j


/-- **Realization intertwines `Γ`**: `(Γ P)` realized is `Γ` of the realization. -/
theorem cliffordPolynomialRealize_polynomialAngular (P : CliffordPolynomial n) :
    cliffordPolynomialRealize n (polynomialAngular P) =
      smoothAngular (cliffordPolynomialRealize n P) := by
  funext x
  rw [polynomialAngular, map_sub, map_neg, polynomialEuler_eq_sum, map_sum,
    cliffordPolynomialRealize_polynomialPosition, ← smoothDirac_cliffordPolynomialRealize]
  simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication,
    ← smoothPartial_cliffordPolynomialRealize]
  rfl

/-- **The `L²` pairing against restricted polynomials moves `Γ` across**: for `g` smooth,
`⟪[Γg|_S], [P|_S]⟫ = ⟪[g|_S], [(ΓP)|_S]⟫`. -/
theorem inner_sphereContinuousL2_smoothAngular {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordSmooth g) (P : CliffordPolynomial n) :
    inner ℝ (sphereContinuousL2 n ⟨_, continuous_sphereCoordinates_of_cliffordSmooth
        hg.smoothAngular⟩) (sphereRestrictL2 n P) =
      inner ℝ (sphereContinuousL2 n ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hg⟩)
        (sphereRestrictL2 n (polynomialAngular P)) := by
  have hP := cliffordPolynomialRealize_smooth P
  have e1 : sphereRestrictL2 n P = sphereContinuousL2 n
      ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hP⟩ := rfl
  have e2 : sphereRestrictL2 n (polynomialAngular P) = sphereContinuousL2 n
      ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hP.smoothAngular⟩ := by
    show sphereContinuousL2 n (sphereRestrictCoord n (polynomialAngular P)) = _
    congr 1
    ext1 v
    show euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (polynomialAngular P) (euclideanSpaceEquiv n v)) =
      euclideanCliffordCoordinateEquiv n
        (smoothAngular (cliffordPolynomialRealize n P) (euclideanSpaceEquiv n v))
    rw [cliffordPolynomialRealize_polynomialAngular]
  rw [e1, e2, inner_sphereContinuousL2, inner_sphereContinuousL2,
    sphereScalarInner_eq_cliffordScalarCoord_sphereInner
      (continuous_sphereCoordinates_of_cliffordSmooth hg.smoothAngular)
      (continuous_sphereCoordinates_of_cliffordSmooth hP),
    sphereScalarInner_eq_cliffordScalarCoord_sphereInner
      (continuous_sphereCoordinates_of_cliffordSmooth hg)
      (continuous_sphereCoordinates_of_cliffordSmooth hP.smoothAngular),
    sphereInner_smoothAngular hg hP]

/-- **`Γ` on the pieces of the Hilbert sum**, `n ≥ 1`: for `g` smooth, the projections of
`[(Γg)|_S]` onto `M_k` and `ω M_k` are `μ` times those of `[g|_S]`, `μ` the eigenvalue of `Γ` on the
piece, by the symmetry of `Γ` against the restricted polynomials of the piece. -/
theorem starProjection_sphereContinuousL2_smoothAngular (hn : 0 < n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmooth g) (i : ℕ ⊕ ℕ) :
    (sphericalDiracPiece n i).starProjection (sphereContinuousL2 n
        ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hg.smoothAngular⟩) =
      sphericalDiracEigenvalue n i • (sphericalDiracPiece n i).starProjection
        (sphereContinuousL2 n ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hg⟩) := by
  set F := sphereContinuousL2 n ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hg⟩ with hF
  set G := sphereContinuousL2 n
    ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hg.smoothAngular⟩ with hG
  have hperp : G - sphericalDiracEigenvalue n i • F ∈ (sphericalDiracPiece n i)ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    obtain ⟨P, rfl⟩ : ∃ P : CliffordPolynomial n, sphereRestrictL2 n P = v := by
      cases i <;> exact (Submodule.mem_map.1 hv).imp fun _ h => h.2
    have hΓ : sphereRestrictL2 n (polynomialAngular P) =
        sphericalDiracEigenvalue n i • sphereRestrictL2 n P := by
      obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1
        (sphereRestrictL2_mem_graph_sphereAngularL2 hn P)
      have hy : y = ⟨sphereRestrictL2 n P, mem_diagonalDomain_of_mem
          sphericalDiracPiece_orthogonalFamily _ hv⟩ := Subtype.ext hy1
      simp only at hy1 hy2
      rw [← hy2, hy]
      exact diagonalOperator_of_mem sphericalDiracPiece_orthogonalFamily _ hv
    rw [inner_sub_left, inner_smul_left, hG, inner_sphereContinuousL2_smoothAngular hg P, ← hF,
      hΓ, inner_smul_right]
    simp
  rw [← sub_eq_zero, ← map_smul, ← map_sub]
  exact (Submodule.starProjection_apply_eq_zero_iff _).2 hperp

/-- **The `L²` class of a smooth function is in the domain of `Γ`, with `Γ [g] = [Γ g]`**
[DSS92, II.1.12], `n ≥ 1`: `Γ` is the diagonal operator along the pieces `M_k`, `ω M_k`, and the
projections of `[Γg]` are the eigenvalues times those of `[g]`
(`starProjection_sphereContinuousL2_smoothAngular`). -/
theorem mem_graph_sphereAngularL2_of_cliffordSmooth (hn : 0 < n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmooth g) :
    (sphereContinuousL2 n ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hg⟩,
      sphereContinuousL2 n ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hg.smoothAngular⟩) ∈
      (sphereAngularL2 n).graph := by
  have hproj := starProjection_sphereContinuousL2_smoothAngular hn hg
  refine (mem_graph_diagonalOperator_iff (sphericalDiracEigenvalue n)
    sphericalDiracPiece_isHilbertSum).2 ⟨?_, hproj⟩
  rw [mem_diagonalDomain]
  simp_rw [← hproj]
  exact (sphericalDiracPiece_orthogonalFamily.summable_iff_norm_sq_summable
    (fun i => (⟨(sphericalDiracPiece n i).starProjection _,
      Submodule.starProjection_apply_mem _ _⟩ : sphericalDiracPiece n i))).1
    (hasSum_starProjection_of_isHilbertSum sphericalDiracPiece_isHilbertSum _).summable

end CliffordAnalysis
