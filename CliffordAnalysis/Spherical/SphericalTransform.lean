/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.OuterMonogenic
public import CliffordAnalysis.Smooth.RightDirac
public import CliffordAnalysis.Polynomial.FischerInner
public import CliffordAnalysis.Smooth.Rodrigues

/-!
# The spherical transform

[BDS82, 13.1–13.6, pp. 102–105]: the spherical transform turns left monogenic functions in
`B(0, R)` into right monogenic ones in `|u| > 1/R`, vanishing at infinity, and conversely. Here, in
`ℝⁿ` with `Cl_{0,n}`, `sphericalTransform` is the conjugate of the inversion
`I* f(u) = u/|u|ⁿ f(u/|u|²)` (`Smooth/Inversion.lean`). The source's
`s f(u) = (f̄(1/ū) |u|^{1−m}) D̄_u/(1 − m)`, `D̄_u` acting on the whole product, is
`(I*(f + 2 E f/(m − 1)))‾`: on homogeneous `f` of degree `a` it is `1 + 2a/(m − 1)` times this one
(`Harmonic/SphericalTransformIntegral.lean`), and the examples below hold up to that factor.

## The argument

`I*` preserves left monogenicity (`SmoothMonogenicAt.smoothInversion`), and conjugation `ā = (a')^~`
turns it into right monogenicity: the main involution anticommutes with `D`
(`involute_smoothDirac_apply`) and reversion exchanges `D` and `D_r`
(`smoothRightMonogenicAt_smoothReverse_iff`).

## Main results

* `SmoothMonogenicAt.smoothRightMonogenicAt_smoothConj`, `smoothRightDirac_smoothConj_apply` — `f̄`
  is right monogenic for `f` left monogenic; `D_r f̄ = −(D f)‾`.
* `sphericalTransform`, `SmoothMonogenicOnNhd.sphericalTransform` — **the spherical transform** and
  its right monogenicity [BDS82, 13.3, 13.6].
* `sphericalTransform_one`, `sphericalTransform_of_mem_homogeneousMonogenic` — the examples of
  [BDS82, 13.4]: the conjugate Cauchy kernel, and right outer spherical monogenics.
* `sphericalTransform_cauchyKernel`, `exists_sphericalTransform_eq_of_isOuterSphericalMonogenic` — the
  examples of [BDS82, 13.7] outside a ball: a constant, and right inner spherical monogenics.
* `exists_homogeneousHarmonic_eq_of_isOuterSphericalMonogenic` — surface outer spherical monogenics
  are spherical harmonics of order `k + 1` [BDS82, 12.1.8].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}

/-- The main involution `a ↦ a'` (`eᵢ ↦ −eᵢ`), pointwise. -/
def smoothInvolute (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => CliffordAlgebra.involute (f y)

theorem CliffordSmoothAt.smoothInvolute (hf : CliffordSmoothAt f x) :
    CliffordSmoothAt (smoothInvolute f) x := by
  change ContDiffAt ℝ ∞ (cliffordCoordinates (fun y =>
    (CliffordAlgebra.involute (Q := euclideanQuadraticForm n)).toLinearMap (f y))) x
  rw [cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap _).contDiff.contDiffAt.comp x hf

/-- **The main involution anticommutes with `D`**: `(D f)' = −D f'`, `eᵢ' = −eᵢ`. -/
theorem involute_smoothDirac_apply (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    CliffordAlgebra.involute (smoothDirac f x) = -smoothDirac (smoothInvolute f) x := by
  simp only [smoothDirac, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show smoothInvolute f = fun y =>
      (CliffordAlgebra.involute (Q := euclideanQuadraticForm n)).toLinearMap (f y) from rfl,
    smoothPartial_comp_linearMap_apply i _ hf, smul_eq_mul, smul_eq_mul, map_mul,
    CliffordAlgebra.involute_ι, AlgHom.toLinearMap_apply, neg_mul]

/-- The main involution preserves left monogenicity. -/
theorem SmoothMonogenicAt.smoothInvolute (hf : SmoothMonogenicAt f x) :
    SmoothMonogenicAt (smoothInvolute f) x := by
  refine ⟨hf.1.smoothInvolute, ?_⟩
  have h := involute_smoothDirac_apply (hf.1.differentiableAt (by simp))
  rw [hf.2, map_zero] at h
  exact neg_eq_zero.1 h.symm

/-- The Clifford conjugation `a ↦ ā`, pointwise. -/
def smoothConj (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => cliffordConj (f y)

theorem smoothConj_eq_smoothReverse_smoothInvolute (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothConj f = smoothReverse (smoothInvolute f) := rfl

/-- **The conjugate of a left monogenic function is right monogenic** [BDS82, 13.3, p. 103]:
`f̄ = (f')^~`, reversion of the involute. -/
theorem SmoothMonogenicAt.smoothRightMonogenicAt_smoothConj (hf : SmoothMonogenicAt f x) :
    SmoothRightMonogenicAt (smoothConj f) x := by
  rw [smoothConj_eq_smoothReverse_smoothInvolute]
  exact smoothRightMonogenicAt_smoothReverse_iff.2 hf.smoothInvolute

/-- **`D_r f̄ = −(D f)‾`**, pointwise where `f` is differentiable: reversion exchanges `D` and `D_r`, the
main involution anticommutes with `D`. -/
theorem smoothRightDirac_smoothConj_apply {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    smoothRightDirac (smoothConj h) x = -cliffordConj (smoothDirac h x) := by
  have hi : DifferentiableAt ℝ (cliffordCoordinates (smoothInvolute h)) x := by
    have : cliffordCoordinates (smoothInvolute h) = fun y =>
        cliffordCoordinates (fun z => (CliffordAlgebra.involute
          (Q := euclideanQuadraticForm n)).toLinearMap (h z)) y := rfl
    rw [this, cliffordCoordinates_comp_linearMap]
    exact (cliffordCoordinateMap _).differentiableAt.comp x hh
  rw [smoothConj_eq_smoothReverse_smoothInvolute, ← reverse_smoothDirac_apply hi,
    ← neg_neg (smoothDirac (smoothInvolute h) x), ← involute_smoothDirac_apply hh, map_neg,
    cliffordConj_apply]

/-- **The spherical transform** [BDS82, 13.3, p. 103] `s f(u) = (u/|u|ⁿ f(u/|u|²))‾`, the conjugate of
the inversion `I*`. -/
def sphericalTransform (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  smoothConj (smoothInversion f)

/-- The spherical transform at `u` acting on a value, in coordinates: `a ↦ 𝔈(conj(E(u) 𝔈⁻¹ a))`, so that
`sphericalTransform g u` is this map applied to `g` at `u/|u|²` (as a continuous linear map). -/
def sphericalTransformCoordCLM (n : ℕ) (u : EuclideanPoint n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
    cliffordConj ∘ₗ LinearMap.mulLeft ℝ (cauchyKernel n u) ∘ₗ
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

@[simp]
theorem sphericalTransformCoordCLM_apply (u : EuclideanPoint n)
    (a : EuclideanCliffordCoordinates n) :
    sphericalTransformCoordCLM n u a = euclideanCliffordCoordinateEquiv n
      (cliffordConj (cauchyKernel n u * (euclideanCliffordCoordinateEquiv n).symm a)) := rfl

/-- **The spherical transform of a left monogenic function is right monogenic** [BDS82, 13.3, 13.6,
pp. 103, 105], off the origin, on the inverse image of the domain: monogenic in `B(0, R)` gives right
monogenic in `|u| > 1/R`, and conversely. -/
theorem SmoothMonogenicOnNhd.sphericalTransform {Ω : Set (EuclideanPoint n)}
    (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothRightMonogenicOnNhd (sphericalTransform f) ({0}ᶜ ∩ inversionMap ⁻¹' Ω) :=
  fun y hy => (hf.smoothInversion y hy).smoothRightMonogenicAt_smoothConj

/-- **The spherical transform of an inner spherical monogenic of order `k` is a right outer one**
[BDS82, 13.4.2, p. 104]: right monogenic off the origin and homogeneous of degree `−(k + n − 1)`. -/
theorem sphericalTransform_of_mem_homogeneousMonogenic {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    SmoothRightMonogenicOnNhd (sphericalTransform (cliffordPolynomialRealize n P)) {0}ᶜ ∧
      ∀ t : ℝ, 0 < t → ∀ y, sphericalTransform (cliffordPolynomialRealize n P) (t • y) =
        t ^ (-((k : ℝ) + n - 1)) • sphericalTransform (cliffordPolynomialRealize n P) y := by
  obtain ⟨hm, hh⟩ := isOuterSphericalMonogenic_smoothInversion hP
  refine ⟨fun y hy => (hm y hy).smoothRightMonogenicAt_smoothConj, fun t ht y => ?_⟩
  simp only [sphericalTransform, smoothConj, hh t ht y, map_smul]

/-- **The spherical transform of `1` is the conjugate Cauchy kernel** [BDS82, 13.4.1, p. 104]. -/
theorem sphericalTransform_one :
    sphericalTransform (fun _ => (1 : EuclideanCliffordAlgebra n)) = smoothConj (cauchyKernel n) := by
  rw [sphericalTransform, smoothInversion_one]

/-- **The spherical transform of the Cauchy kernel is constant** [BDS82, 13.7.1, p. 106]: `s K = −1`
off the origin, `K(x) = x/|x|ⁿ`, since `I* I* = −1`. -/
theorem sphericalTransform_cauchyKernel {u : EuclideanPoint n} (hu : u ≠ 0) :
    sphericalTransform (cauchyKernel n) u = -1 := by
  rw [sphericalTransform, smoothConj, ← smoothInversion_one, smoothInversion_smoothInversion hu]
  simp [cliffordConj_apply]

/-- **The spherical transform of an outer spherical monogenic of order `k` is the conjugate of an
inner one** [BDS82, 13.7.2, p. 106], `n ≥ 2`: `s Q = −P̄` off the origin with `P ∈ M⁺(k)`, a right inner
spherical monogenic of order `k`. -/
theorem exists_sphericalTransform_eq_of_isOuterSphericalMonogenic (hn : 2 ≤ n) {k : ℕ}
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : IsOuterSphericalMonogenic k Q) :
    ∃ P ∈ homogeneousMonogenicSubmodule n k, ∀ u, u ≠ 0 →
      sphericalTransform Q u = -cliffordConj (cliffordPolynomialRealize n P u) := by
  obtain ⟨P, hP⟩ := (smoothInversionLinearEquiv n k hn).surjective ⟨Q, hQ⟩
  refine ⟨P, P.2, fun u hu => ?_⟩
  have hQeq : Q = smoothInversion (cliffordPolynomialRealize n P) := by
    have := congrArg Subtype.val hP
    rw [smoothInversionLinearEquiv_apply] at this
    exact this.symm
  rw [sphericalTransform, smoothConj, hQeq, smoothInversion_smoothInversion hu, map_neg]

/-- **Surface outer spherical monogenics are spherical harmonics of order `k + 1`** [BDS82, 12.1.8,
p. 90], `n ≥ 2`: on the unit sphere an outer spherical monogenic `Q` of order `k` agrees with a
homogeneous harmonic polynomial of degree `k + 1`, namely `x P` for `Q = I* P`. -/
theorem exists_homogeneousHarmonic_eq_of_isOuterSphericalMonogenic (hn : 2 ≤ n) {k : ℕ}
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : IsOuterSphericalMonogenic k Q) :
    ∃ H ∈ homogeneousHarmonicSubmodule n (k + 1), ∀ y : EuclideanPoint n, euclideanNormSq y = 1 →
      Q y = cliffordPolynomialRealize n H y := by
  obtain ⟨P, hP⟩ := (smoothInversionLinearEquiv n k hn).surjective ⟨Q, hQ⟩
  have hQeq : Q = smoothInversion (cliffordPolynomialRealize n P) := by
    have := congrArg Subtype.val hP
    rw [smoothInversionLinearEquiv_apply] at this
    exact this.symm
  refine ⟨polynomialPosition P, (mem_homogeneousHarmonicSubmodule _).2
    ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 P.2).1,
      polynomialHarmonic_polynomialPosition P.2⟩, fun y hy1 => ?_⟩
  have hinv : inversionMap y = y := by funext j; simp [inversionMap, hy1]
  rw [hQeq, cliffordPolynomialRealize_polynomialPosition]
  simp only [smoothInversion, smoothPosition, hinv]
  rw [cauchyKernel_eq_smul_ι, hy1, Real.one_rpow, one_smul]

end CliffordAnalysis
