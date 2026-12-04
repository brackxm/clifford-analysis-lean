/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.ScalarFischerBridge
public import CliffordAnalysis.Smooth.Laplacian

/-!
# The scalar harmonic polynomials are harmonic functions

`CliffordAnalysis/Scalar/Fischer.lean` defines `ScalarHarmonic p` formally, as the vanishing of
`scalarLaplacian = ∑ i, (pderiv i)²` on `MvPolynomial (Fin n) ℝ`.  Nothing there connects that
condition to analysis: read on its own, the scalar Fischer decomposition is a statement about a
formal operator on a polynomial ring, and a reader will take it analytically.

This file closes that gap.  `scalarLaplacian` is identified with mathlib's
`InnerProductSpace.laplacian` of the evaluation function, and `ScalarHarmonic p` is shown to
imply that the polynomial function of `p` is harmonic in mathlib's sense at every point:

* `smoothLaplacian_realize_ofMvPolynomial` — realization intertwines `scalarLaplacian` with the
  smooth Laplacian, through the embedding `p ↦ 1 ⊗ p`;
* `harmonicAt_of_smoothLaplacian_eq_zero` — the general step from a vanishing smooth Laplacian
  to `InnerProductSpace.HarmonicAt`, with no monogenicity in sight (the existing route,
  `SmoothMonogenic.harmonicAt`, goes through monogenicity and so is unavailable here);
* `laplacian_scalarRealizeL2` — mathlib's Laplacian of the real-valued evaluation function is
  the evaluation function of `scalarLaplacian p`;
* `ScalarHarmonic.harmonicAtL2` — the headline: a scalar harmonic polynomial realizes as a
  harmonic real-valued function on `EuclideanSpace ℝ (Fin n)`.

The real-valued statements are obtained from the Clifford-valued ones by post-composing with the
grade-zero coordinate functional, which is continuous because the Clifford algebra is
finite-dimensional.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

open Laplacian
open scoped ContDiff

variable {n : ℕ}

/-! ### Transporting the scalar Laplacian to the smooth layer -/

/-- Realization intertwines the scalar Laplacian with the smooth Laplacian. -/
theorem smoothLaplacian_realize_ofMvPolynomial (p : MvPolynomial (Fin n) ℝ) :
    smoothLaplacian
        (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p)) =
      cliffordPolynomialRealize n
        (CliffordPolynomial.ofMvPolynomial (scalarLaplacian p)) := by
  rw [smoothLaplacian_cliffordPolynomialRealize, polynomialLaplacian_ofMvPolynomial]

/-- A scalar harmonic polynomial realizes as a function with vanishing smooth Laplacian. -/
theorem ScalarHarmonic.smoothLaplacian_realize_eq_zero
    {p : MvPolynomial (Fin n) ℝ} (hp : ScalarHarmonic p) :
    smoothLaplacian
      (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p)) = 0 := by
  rw [smoothLaplacian_realize_ofMvPolynomial, hp, ← ofMvPolynomialLinearMap_apply, map_zero,
    map_zero]

/-! ### From a vanishing smooth Laplacian to mathlib's `HarmonicAt`

The library reaches `HarmonicAt` only through `SmoothMonogenic.harmonicAt`, which assumes
monogenicity.  Harmonicity is strictly weaker, and the scalar layer has no Dirac operator at
all, so the intermediate steps are redone here from the hypothesis that is actually available.
-/

/-- The coordinate representation of a smooth function with vanishing smooth Laplacian has
vanishing mathlib Laplacian. -/
theorem laplacian_cliffordCoordinatesL2_eq_zero_of_smoothLaplacian_eq_zero
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : smoothLaplacian f = 0) :
    Δ (cliffordCoordinatesL2 f) = 0 := by
  funext y
  have h := congrFun hf (euclideanSpaceEquiv n y)
  rw [smoothLaplacian, ContinuousLinearEquiv.symm_apply_apply] at h
  simpa using (euclideanCliffordCoordinateEquiv n).symm.injective (by simpa using h)

/-- **Vanishing Laplacian implies harmonic**, without passing through monogenicity: a smooth
Clifford-valued function annihilated by the smooth Laplacian is harmonic in mathlib's sense. -/
theorem harmonicAt_of_smoothLaplacian_eq_zero
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hsmooth : CliffordSmooth f) (hf : smoothLaplacian f = 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.HarmonicAt (cliffordCoordinatesL2 f) y :=
  ⟨(hsmooth.contDiff_cliffordCoordinatesL2.of_le (by simp)).contDiffAt,
    by rw [laplacian_cliffordCoordinatesL2_eq_zero_of_smoothLaplacian_eq_zero hf]⟩

/-! ### The real-valued statements

`cliffordCoordinatesL2` lands in the `2^n`-dimensional coordinate space.  Post-composing with
the grade-zero coordinate — a continuous linear functional, since the Clifford algebra is
finite-dimensional — brings the statements back to ordinary real-valued functions.
-/

/-- The evaluation function of a scalar polynomial, read on mathlib's Euclidean space. -/
def scalarRealizeL2 (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  fun y => MvPolynomial.eval (euclideanSpaceEquiv n y) p

/-- Value of `scalarRealizeL2`; true by `rfl`, since the map is defined pointwise by this
formula. -/
@[simp]
theorem scalarRealizeL2_apply (p : MvPolynomial (Fin n) ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    scalarRealizeL2 n p y = MvPolynomial.eval (euclideanSpaceEquiv n y) p :=
  rfl

/-- The grade-zero coordinate, as a continuous linear functional on the coordinate space. -/
def scalarCoordinateCLM (n : ℕ) : EuclideanCliffordCoordinates n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.proj (∅ : Finset (Fin n)))

/-- Value of `scalarCoordinateCLM`; true by `rfl`, since it is the projection onto the `∅`
coordinate with a continuity proof attached. -/
@[simp]
theorem scalarCoordinateCLM_apply (c : EuclideanCliffordCoordinates n) :
    scalarCoordinateCLM n c = c ∅ :=
  rfl

/-- The grade-zero coordinate of the realization of `1 ⊗ p` is the evaluation of `p`. -/
theorem scalarCoordinateCLM_cliffordCoordinatesL2_ofMvPolynomial
    (p : MvPolynomial (Fin n) ℝ) :
    scalarCoordinateCLM n ∘
        cliffordCoordinatesL2
          (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p)) =
      scalarRealizeL2 n p := by
  funext y
  have hone : (euclideanCliffordCoordinateEquiv n) 1 ∅ = 1 := by
    have : ((euclideanCliffordBasis n).repr 1) ∅ = 1 := by
      rw [← euclideanCliffordBasis_empty n, Module.Basis.repr_self, Finsupp.single_eq_same]
    simpa [euclideanCliffordCoordinateEquiv] using this
  simp only [Function.comp_apply, scalarCoordinateCLM_apply, cliffordCoordinatesL2,
    cliffordCoordinates, scalarRealizeL2_apply, CliffordPolynomial.ofMvPolynomial,
    cliffordPolynomialRealize_tmul, map_smul, hone, smul_eq_mul, mul_one]

/-- **The scalar Laplacian is mathlib's Laplacian** of the evaluation function. -/
theorem laplacian_scalarRealizeL2 (p : MvPolynomial (Fin n) ℝ) :
    Δ (scalarRealizeL2 n p) = scalarRealizeL2 n (scalarLaplacian p) := by
  funext y
  rw [← scalarCoordinateCLM_cliffordCoordinatesL2_ofMvPolynomial p,
    ← scalarCoordinateCLM_cliffordCoordinatesL2_ofMvPolynomial (scalarLaplacian p)]
  have hsmooth :
      CliffordSmooth (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p)) :=
    cliffordPolynomialRealize_smooth _
  have hcontDiff :
      ContDiffAt ℝ 2
        (cliffordCoordinatesL2
          (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p))) y :=
    (hsmooth.contDiff_cliffordCoordinatesL2.of_le (by simp)).contDiffAt
  rw [hcontDiff.laplacian_CLM_comp_left]
  have hlap :
      Δ (cliffordCoordinatesL2
          (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p))) y =
        cliffordCoordinatesL2
          (cliffordPolynomialRealize n
            (CliffordPolynomial.ofMvPolynomial (scalarLaplacian p))) y := by
    have hsm := smoothLaplacian_realize_ofMvPolynomial (n := n) p
    have h := congrFun hsm (euclideanSpaceEquiv n y)
    rw [smoothLaplacian, ContinuousLinearEquiv.symm_apply_apply] at h
    simpa [cliffordCoordinatesL2, cliffordCoordinates] using
      congrArg (euclideanCliffordCoordinateEquiv n) h
  simp only [Function.comp_apply, hlap]

/-- The evaluation function of a scalar harmonic polynomial has vanishing mathlib Laplacian. -/
theorem ScalarHarmonic.laplacian_scalarRealizeL2_eq_zero
    {p : MvPolynomial (Fin n) ℝ} (hp : ScalarHarmonic p) :
    Δ (scalarRealizeL2 n p) = 0 := by
  rw [laplacian_scalarRealizeL2, hp]
  funext z
  simp [scalarRealizeL2]

/-- **`ScalarHarmonic` is harmonicity of the evaluation function**: a polynomial is harmonic in
the formal sense exactly when its evaluation function on `EuclideanSpace ℝ (Fin n)` has vanishing
mathlib Laplacian.  The converse direction is free because `laplacian_scalarRealizeL2` is an
equation of functions and a real polynomial is determined by its values. -/
theorem scalarHarmonic_iff_laplacian_scalarRealizeL2_eq_zero (p : MvPolynomial (Fin n) ℝ) :
    ScalarHarmonic p ↔ Δ (scalarRealizeL2 n p) = 0 := by
  refine ⟨ScalarHarmonic.laplacian_scalarRealizeL2_eq_zero, fun h => ?_⟩
  rw [laplacian_scalarRealizeL2] at h
  change scalarLaplacian p = 0
  refine MvPolynomial.funext fun x => ?_
  have hx := congrFun h ((euclideanSpaceEquiv n).symm x)
  simpa [scalarRealizeL2] using hx

/-- **A scalar harmonic polynomial is a harmonic function** in mathlib's sense, at every point
of `EuclideanSpace ℝ (Fin n)`.

This is the statement that makes `ScalarHarmonic` more than a formal condition on a polynomial
ring, and it is what a reader of the scalar Fischer decomposition assumes. -/
theorem ScalarHarmonic.harmonicAtL2
    {p : MvPolynomial (Fin n) ℝ} (hp : ScalarHarmonic p)
    (y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.HarmonicAt (scalarRealizeL2 n p) y := by
  refine ⟨?_, ?_⟩
  · have hsmooth :
        CliffordSmooth (cliffordPolynomialRealize n (CliffordPolynomial.ofMvPolynomial p)) :=
      cliffordPolynomialRealize_smooth _
    rw [← scalarCoordinateCLM_cliffordCoordinatesL2_ofMvPolynomial p]
    exact (scalarCoordinateCLM n).contDiff.comp_contDiffAt y
      ((hsmooth.contDiff_cliffordCoordinatesL2.of_le (by simp)).contDiffAt)
  · rw [ScalarHarmonic.laplacian_scalarRealizeL2_eq_zero hp]

end CliffordAnalysis
