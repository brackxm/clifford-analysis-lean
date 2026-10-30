/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyBall
public import CliffordAnalysis.Harmonic.WeightedAlmansi
public import CliffordAnalysis.Spherical.Kelvin
public import CliffordAnalysis.Spherical.SphericalTransform
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The spherical transform as printed, and its integral form

[BDS82, 13.2–13.3, pp. 102–104]: the source defines the spherical transform with a Dirac
derivative,

`s f(u) = (f̄(1/ū) |u|^{1−m}) D̄_u / (1 − m)`,   `m > 1`,

`D̄_u` acting from the right on the whole product, as its examples show: 13.4.2 obtains the factor
`(m + 2k − 1)/(m − 1)` for an inner spherical monogenic of order `k`, 13.7.1 the constant
`(m + 1)/(1 − m)` for the Cauchy kernel. So the source's `s f` is the right Dirac derivative of the
Kelvin transform of `f̄`, not a constant multiple of the conjugated inversion `(I* f)‾` that
`Spherical/SphericalTransform.lean` calls `sphericalTransform`. This file formalizes the printed
definition (`sphericalTransformDirac`) and kernel (`sphericalKernel`) in `ℝⁿ` with `Cl_{0,n}`,
`n = m + 1`, where `1/ū` is `u/|u|²` and `D̄_u = ∑ ∂ᵢ (·) ēᵢ = −D_r`, so that
`s f = (n − 2)⁻¹ D_r K[f̄]`, `K` the Kelvin transform.

## Main results

* `smoothRightDirac_kelvinTransform_apply` — the right Dirac derivative of a Kelvin transform,
  `D_r K[g](u) = |u|^{−n}(((2 − n) g − 2 E g)(u/|u|²) u + (D_r g)(u/|u|²))`, `E` the Euler operator.
* `sphericalTransformDirac_eq` — **the printed transform through `(I* f)‾`** [BDS82, 13.3, p. 103]:
  `s f = (I* (f + 2 E f/(m − 1)))‾` pointwise, for `f` monogenic at `u/|u|²`; hence for `f`
  homogeneous of degree `a` the factor `1 + 2a/(m − 1)` (`sphericalTransformDirac_of_homogeneous`),
  the examples [BDS82, 13.4.1, 13.4.2, p. 104] and [BDS82, 13.7.1, 13.7.2, p. 106]
  (`sphericalTransformDirac_one`, `sphericalTransformDirac_of_mem_homogeneousMonogenic`,
  `sphericalTransformDirac_cauchyKernel`, `sphericalTransformDirac_of_isOuterSphericalMonogenic`).
* `sphericalKernel_eq` — **the kernel** `s(y, u) = E(y − 1/u) |u|^{1−m} D̄_u/(1 − m)`
  [BDS82, 13.2, p. 103] in closed form,
  `s(y, u) = −|u|^{−n}(E(y − x) + 2 (E_x E(y − x))/(m − 1)) u` at `x = u/|u|²`, `E` the fundamental
  solution and `E_x` the Euler operator in `x`.
* `ballFluxMul_sphericalKernel_of_flux` — the flux of `f̄` against `s(·, u)` from the fluxes of
  `E(y − x)` and `∂_x E(y − x)` against `f`, inside or outside the ball.
* `ballFluxMul_sphericalKernel`, `ballFluxMul_sphericalKernel_of_inv_lt` — **the integral form of
  the spherical transform** [BDS82, 13.3, p. 104]: for `f` monogenic near the closed ball `|y| ≤ R`
  and `|u| > 1/R`, `s f(u) = ∫_{|y|=R} f̄(y) dσ_y s(y, u)`. The flux of `f̄` against `E(y − x)` and
  against its derivatives is that of `E` and `f` conjugated, both kernels having vector values
  (`ballFluxMul_smoothConj_of_cliffordConj_eq_neg`), so Cauchy's formula and Cauchy's formula for
  the derivatives (`Harmonic/CauchyBall.lean`) give both terms of the closed form.
* `hasSum_sphericalKernel`, `hasSum_sphericalKernel_outer` — **the expansions (13.2) and (13.4)**
  [BDS82, 13.2, p. 103] in the Taylor and Laurent kernels `qₖ` (`Harmonic/LaurentKernel.lean`): for
  `|u| |y| > 1`, `s(y, u) = ∑ₖ ((m + 2k − 1)/(m − 1)) σ⁻¹ |u|^{−n} qₖ(u/|u|², y) u`, and for
  `|u| |y| < 1`, `s(y, u) = ∑ₖ ((m + 2k + 1)/(m − 1)) σ⁻¹ |u|^{−n} qₖ(y, u/|u|²) u`, `σ = σ(Sᵐ)` the
  source's `ω_{m+1}`. The factors are those of
  `smul_smoothRightDirac_kelvinTransform_of_homogeneous` for the degrees `k` and `1 − n − k`; the
  Euler derivative of `E(y − x)` is summed term by term along the ray through `x`
  (`hasDerivAt_tsum_pow_smul_one`, `hasSum_fundamentalSolution_sub_laurentKernel`,
  `hasSum_fundamentalSolution_sub_laurentKernel_outer`).

## Not covered
The forms (13.1) and (13.3) of the expansions through the kernels `K_{k,m+1,y}` are
`AnalyticFunctional/SphericalKernelGegenbauer.lean`; the normal convergence of the expansions and
the first formula of 13.2, `s(y, u)` from the harmonic function `||u| y − ū/|u||^{1−m}`, are
`Harmonic/SphericalKernelPotential.lean`; the monogenicity of `s(y, u)` in both variables, the right
monogenicity of the printed `s f` with its limit at infinity, and the integral form outside a ball
of 13.6 are `AnalyticFunctional/SphericalTransformDirac.lean`. The library's ε: the source
integrates over `|y| = R − ε` for `f` monogenic in `|y| < R`; here `f` is monogenic near `|y| ≤ R`.
The examples outside a ball come out with `m − 1` where 13.7.1 and 13.7.2 print `1 − m`; the printed
signs hold in the source's own paravector model (for 13.7.1, `(u/ω) D̄_u = (m + 1)/ω`), and the
difference is the translation to this vector model, `D̄_u` read as `−D_r` so that 13.4.1 holds as
printed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The right Dirac derivative of a Kelvin transform -/

/-- The contraction behind the Kelvin transform: with the Jacobian `Jᵢⱼ` of `x ↦ x/|x|²`,
`∑ᵢ (∑ⱼ Jᵢⱼ cⱼ) eᵢ = ρ⁻¹ ∑ᵢ cᵢ eᵢ − 2ρ⁻¹ (∑ⱼ (x/ρ)ⱼ cⱼ) x`, `ρ = |x|²`. -/
theorem sum_inversionJacobian_smul_mul_ι {u : EuclideanPoint n} (hu : u ≠ 0)
    (c : Fin n → EuclideanCliffordAlgebra n) :
    ∑ i, (∑ j, inversionJacobian u i j • c j) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
      (euclideanNormSq u)⁻¹ • ∑ i, c i *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) -
        (2 * (euclideanNormSq u)⁻¹) • ((∑ j, inversionMap u j • c j) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) u) := by
  classical
  have hρ : euclideanNormSq u ≠ 0 := euclideanNormSq_ne_zero hu
  have hU : CliffordAlgebra.ι (euclideanQuadraticForm n) u = ∑ i, u i •
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) :=
    ι_eq_sum_smul_generator u
  have hrow : ∀ i, ∑ j, inversionJacobian u i j • c j = (euclideanNormSq u)⁻¹ • c i +
      (-(2 * u i) / euclideanNormSq u) • ∑ j, inversionMap u j • c j := fun i => by
    simp only [inversionJacobian, add_smul, Finset.sum_add_distrib, inversionMap, Finset.smul_sum,
      smul_smul]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp [standardBasisVector]
      · intro j _ hji
        simp [standardBasisVector, Ne.symm hji]
      · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      field_simp
  simp only [hrow, add_mul, Finset.sum_add_distrib, smul_mul_assoc, ← Finset.smul_sum]
  rw [sub_eq_add_neg]
  congr 1
  rw [hU, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_smul, ← neg_smul]
  congr 1
  field_simp

/-- **The right Dirac derivative of a Kelvin transform**, at `u ≠ 0`, wherever `g` is
differentiable at `u/|u|²`: with `ρ = |u|²` and `E` the Euler operator,
`D_r K[g](u) = ρ^{−n/2} (((2 − n) g − 2 E g)(u/|u|²) u + (D_r g)(u/|u|²))`. -/
theorem smoothRightDirac_kelvinTransform_apply {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {u : EuclideanPoint n} (hu : u ≠ 0)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) (inversionMap u)) :
    smoothRightDirac (kelvinTransform g) u =
      euclideanNormSq u ^ (-(n : ℝ) / 2) •
        (((2 - (n : ℝ)) • g (inversionMap u) - (2 : ℝ) • smoothEuler g (inversionMap u)) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) u +
          smoothRightDirac g (inversionMap u)) := by
  classical
  set ρ := euclideanNormSq u with hρdef
  have hρ : ρ ≠ 0 := euclideanNormSq_ne_zero hu
  set e : Fin n → EuclideanCliffordAlgebra n := fun i =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) with he
  set b : ℝ := (2 - (n : ℝ)) / 2 with hb
  have hcomp : DifferentiableAt ℝ (cliffordCoordinates (fun y => g (inversionMap y))) u :=
    hg.comp u (differentiableAt_inversionMap hu)
  have hpart : ∀ i, smoothPartial i (kelvinTransform g) u =
      (2 * u i * b * ρ ^ (b - 1)) • g (inversionMap u) +
        ρ ^ b • ∑ j, inversionJacobian u i j • smoothPartial j g (inversionMap u) := fun i => by
    rw [show kelvinTransform g = fun y => euclideanNormSq y ^ b • g (inversionMap y) from rfl,
      smoothPartial_rpow_smul_apply hu hcomp, smoothPartial_comp_apply i
        (differentiableAt_inversionMap hu) hg (hasDerivAt_inversionMap_update hu i)]
  have hc := sum_inversionJacobian_smul_mul_ι hu (fun j => smoothPartial j g (inversionMap u))
  have hU : CliffordAlgebra.ι (euclideanQuadraticForm n) u = ∑ i, u i • e i :=
    ι_eq_sum_smul_generator u
  have hρb : ρ ^ b = ρ ^ (-(n : ℝ) / 2) * ρ := by
    rw [show -(n : ℝ) / 2 = b - 1 by rw [hb]; ring, Real.rpow_sub_one hρ, div_mul_cancel₀ _ hρ]
  have hfirst : ∑ i, ((2 * u i * b * ρ ^ (b - 1)) • g (inversionMap u)) * e i =
      (2 * b * ρ ^ (b - 1)) •
        (g (inversionMap u) * CliffordAlgebra.ι (euclideanQuadraticForm n) u) := by
    rw [hU, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    ring
  have hexp : b - 1 = -(n : ℝ) / 2 := by rw [hb]; ring
  calc smoothRightDirac (kelvinTransform g) u
      = ∑ i, ((2 * u i * b * ρ ^ (b - 1)) • g (inversionMap u) +
          ρ ^ b • ∑ j, inversionJacobian u i j • smoothPartial j g (inversionMap u)) * e i := by
        simp only [smoothRightDirac, hpart]
        rfl
    _ = (2 * b * ρ ^ (b - 1)) • (g (inversionMap u) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) u) + ρ ^ b • ∑ i,
          (∑ j, inversionJacobian u i j • smoothPartial j g (inversionMap u)) * e i := by
        simp only [add_mul, Finset.sum_add_distrib, smul_mul_assoc, ← Finset.smul_sum, ← hfirst]
    _ = _ := by
        rw [hc, hexp, hρb]
        change _ + _ • (_ • smoothRightDirac g (inversionMap u) -
          _ • (smoothEuler g (inversionMap u) * _)) = _
        set P := ρ ^ (-(n : ℝ) / 2)
        have h1 : (P * ρ) * ρ⁻¹ = P := by field_simp
        have h2 : (P * ρ) * (2 * ρ⁻¹) = 2 * P := by field_simp
        rw [smul_sub, smul_smul, smul_smul, h1, h2, hb]
        simp only [sub_mul, smul_mul_assoc]
        module

/-! ## The spherical transform as printed -/

/-- **The spherical transform as printed** [BDS82, 13.3, p. 103],
`s f(u) = (f̄(1/ū) |u|^{1−m}) D̄_u / (1 − m)` with `D̄_u` acting from the right on the product: in
`ℝⁿ`, `n = m + 1`, where `1/ū = u/|u|²` and `D̄_u = −D_r`, it is `(n − 2)⁻¹ D_r K[f̄](u)`, `K` the
Kelvin transform. Compare `sphericalTransform`, the conjugated inversion `(I* f)‾`. -/
def sphericalTransformDirac (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun u => ((n : ℝ) - 2)⁻¹ • smoothRightDirac (kelvinTransform (smoothConj f)) u

/-- **The kernel of the spherical transform** [BDS82, 13.2, p. 103],
`s(y, u) = E(y − 1/u) |u|^{1−m} D̄_u / (1 − m)`: the printed transform applied, in the variable
`x`, to `x ↦ E(y − x)`, `E` the fundamental solution (`fundamentalSolution`). -/
def sphericalKernel (n : ℕ) (y : EuclideanPoint n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun u => ((n : ℝ) - 2)⁻¹ •
    smoothRightDirac (kelvinTransform fun x => fundamentalSolution n (y - x)) u

/-- The coordinates of `f̄` are differentiable where those of `f` are. -/
theorem differentiableAt_cliffordCoordinates_smoothConj
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    DifferentiableAt ℝ (cliffordCoordinates (smoothConj f)) x := by
  have : cliffordCoordinates (smoothConj f) =
      cliffordCoordinates (fun y => (cliffordConj (n := n)) (f y)) := rfl
  rw [this, cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap _).differentiableAt.comp x hf

/-- The Euler operator commutes with conjugation: `E f̄ = (E f)‾`. -/
theorem smoothEuler_smoothConj_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler (smoothConj f) x = cliffordConj (smoothEuler f x) := by
  simp only [smoothEuler, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show smoothConj f = fun y => (cliffordConj (n := n)) (f y) from rfl,
    smoothPartial_comp_linearMap_apply i _ hf]

/-- The right Dirac transform of a Kelvin transform, for `g` right monogenic at `u/|u|²` and
`n ≠ 2`: `(n − 2)⁻¹ D_r K[g](u) = −|u|^{−n} (g + 2 E g/(n − 2))(u/|u|²) u`. -/
theorem smul_smoothRightDirac_kelvinTransform_apply (hn : (n : ℝ) ≠ 2)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {u : EuclideanPoint n} (hu : u ≠ 0)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) (inversionMap u))
    (hD : smoothRightDirac g (inversionMap u) = 0) :
    ((n : ℝ) - 2)⁻¹ • smoothRightDirac (kelvinTransform g) u =
      -(euclideanNormSq u ^ (-(n : ℝ) / 2) •
        ((g (inversionMap u) + (2 / ((n : ℝ) - 2)) • smoothEuler g (inversionMap u)) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) u)) := by
  have hn2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 hn
  rw [smoothRightDirac_kelvinTransform_apply hu hg, hD, add_zero, smul_comm]
  have h1 : ((n : ℝ) - 2)⁻¹ * (2 - n) = -1 := by field_simp; ring
  have h2 : ((n : ℝ) - 2)⁻¹ * 2 = 2 / ((n : ℝ) - 2) := by ring
  simp only [sub_mul, add_mul, smul_mul_assoc, smul_sub, smul_smul, h1, h2]
  module

/-- The right Dirac transform of the Kelvin transform of a function right monogenic at `u/|u|²` and
homogeneous of degree `a` along the ray through it, `n ≠ 2`:
`(n − 2)⁻¹ D_r K[g](u) = −(1 + 2a/(n − 2)) |u|^{−n} g(u/|u|²) u`. -/
theorem smul_smoothRightDirac_kelvinTransform_of_homogeneous (hn : (n : ℝ) ≠ 2)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {u : EuclideanPoint n} (hu : u ≠ 0)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) (inversionMap u))
    (hD : smoothRightDirac g (inversionMap u) = 0) {a : ℝ}
    (hhom : ∀ t : ℝ, 0 < t → g (t • inversionMap u) = t ^ a • g (inversionMap u)) :
    ((n : ℝ) - 2)⁻¹ • smoothRightDirac (kelvinTransform g) u =
      -((1 + 2 * a / ((n : ℝ) - 2)) * euclideanNormSq u ^ (-(n : ℝ) / 2)) •
        (g (inversionMap u) * CliffordAlgebra.ι (euclideanQuadraticForm n) u) := by
  rw [smul_smoothRightDirac_kelvinTransform_apply hn hu hg hD,
    smoothEuler_eq_smul_of_homogeneous hhom hg]
  simp only [add_mul, smul_mul_assoc]
  module

/-- The printed transform in closed form, for `f` monogenic at `u/|u|²`, `n ≠ 2`:
`s f(u) = −|u|^{−n} (f̄ + 2 (E f)‾/(n − 2))(u/|u|²) u`. -/
theorem sphericalTransformDirac_apply (hn : (n : ℝ) ≠ 2)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {u : EuclideanPoint n} (hu : u ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (inversionMap u))
    (hD : smoothDirac f (inversionMap u) = 0) :
    sphericalTransformDirac f u =
      -(euclideanNormSq u ^ (-(n : ℝ) / 2) •
        ((cliffordConj (f (inversionMap u)) +
            (2 / ((n : ℝ) - 2)) • cliffordConj (smoothEuler f (inversionMap u))) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) u)) := by
  have hD' : smoothRightDirac (smoothConj f) (inversionMap u) = 0 := by
    rw [smoothRightDirac_smoothConj_apply hf, hD, map_zero, neg_zero]
  rw [sphericalTransformDirac, smul_smoothRightDirac_kelvinTransform_apply hn hu
    (differentiableAt_cliffordCoordinates_smoothConj hf) hD', smoothEuler_smoothConj_apply hf]
  rfl

/-- The conjugated inversion in closed form: `(I* f)‾(u) = −|u|^{−n} f̄(u/|u|²) u`. -/
theorem sphericalTransform_apply_eq (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (u : EuclideanPoint n) :
    sphericalTransform f u = -(euclideanNormSq u ^ (-(n : ℝ) / 2) •
      (cliffordConj (f (inversionMap u)) * CliffordAlgebra.ι (euclideanQuadraticForm n) u)) := by
  simp only [sphericalTransform, smoothConj, smoothInversion, cliffordConj_mul,
    cauchyKernel_eq_smul_ι, map_smul, cliffordConj_ι, mul_smul_comm, mul_neg, smul_neg]

/-- **The printed spherical transform through the conjugated inversion** [BDS82, 13.3, p. 103],
`n ≠ 2`: for `f` monogenic at `u/|u|²`, `s f(u) = (I* (f + 2 E f/(m − 1)))‾(u)`, `m = n − 1`, `E`
the Euler operator. So the two transforms differ by the factor `1 + 2k/(m − 1)` on the homogeneous
terms of degree `k`. -/
theorem sphericalTransformDirac_eq (hn : (n : ℝ) ≠ 2)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {u : EuclideanPoint n} (hu : u ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (inversionMap u))
    (hD : smoothDirac f (inversionMap u) = 0) :
    sphericalTransformDirac f u =
      sphericalTransform (fun x => f x + (2 / ((n : ℝ) - 2)) • smoothEuler f x) u := by
  rw [sphericalTransformDirac_apply hn hu hf hD, sphericalTransform_apply_eq, map_add, map_smul]

/-- **The printed transform of a homogeneous function** [BDS82, 13.4.2, 13.7.2, pp. 104, 106],
`n ≠ 2`: for `f` monogenic at `u/|u|²` and homogeneous of degree `a` along the ray through it,
`s f(u) = (1 + 2a/(m − 1)) (I* f)‾(u)`, `m = n − 1`. -/
theorem sphericalTransformDirac_of_homogeneous (hn : (n : ℝ) ≠ 2)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {u : EuclideanPoint n} (hu : u ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (inversionMap u))
    (hD : smoothDirac f (inversionMap u) = 0) {a : ℝ}
    (hhom : ∀ t : ℝ, 0 < t → f (t • inversionMap u) = t ^ a • f (inversionMap u)) :
    sphericalTransformDirac f u = (1 + 2 * a / ((n : ℝ) - 2)) • sphericalTransform f u := by
  rw [sphericalTransformDirac_apply hn hu hf hD, sphericalTransform_apply_eq,
    smoothEuler_eq_smul_of_homogeneous hhom hf, map_smul]
  simp only [add_mul, smul_mul_assoc]
  module

/-- `sphericalTransformDirac_of_homogeneous` for `f` monogenic at `u/|u|²`. -/
theorem SmoothMonogenicAt.sphericalTransformDirac_of_homogeneous (hn : (n : ℝ) ≠ 2)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {u : EuclideanPoint n} (hu : u ≠ 0)
    (hf : SmoothMonogenicAt f (inversionMap u)) {a : ℝ}
    (hhom : ∀ t : ℝ, 0 < t → f (t • inversionMap u) = t ^ a • f (inversionMap u)) :
    sphericalTransformDirac f u = (1 + 2 * a / ((n : ℝ) - 2)) • sphericalTransform f u :=
  CliffordAnalysis.sphericalTransformDirac_of_homogeneous hn hu (hf.1.differentiableAt (by simp))
    hf.2 hhom

/-- **The printed transform of `1`** [BDS82, 13.4.1, p. 104], `n ≠ 2`: the conjugate Cauchy kernel,
`s 1 = K̄` off the origin, as for `sphericalTransform`; the source's `ω_{m+1} E(u)`. -/
theorem sphericalTransformDirac_one (hn : (n : ℝ) ≠ 2) {u : EuclideanPoint n} (hu : u ≠ 0) :
    sphericalTransformDirac (fun _ => (1 : EuclideanCliffordAlgebra n)) u =
      smoothConj (cauchyKernel n) u := by
  have hm : SmoothMonogenicAt (fun _ => (1 : EuclideanCliffordAlgebra n)) (inversionMap u) :=
    ⟨contDiffAt_const, by simp [smoothDirac, smoothPartial_const]⟩
  rw [hm.sphericalTransformDirac_of_homogeneous hn hu (a := 0) (fun t _ => by simp),
    sphericalTransform_one]
  simp

/-- **The printed transform of an inner spherical monogenic of order `k`** [BDS82, 13.4.2, p. 104],
`n ≠ 2`: `s Pₖ = ((m + 2k − 1)/(m − 1)) (I* Pₖ)‾` off the origin, `m = n − 1`, the factor of the
source's computation; a right outer spherical monogenic of order `k`
(`sphericalTransform_of_mem_homogeneousMonogenic`). -/
theorem sphericalTransformDirac_of_mem_homogeneousMonogenic (hn : (n : ℝ) ≠ 2) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k)
    {u : EuclideanPoint n} (hu : u ≠ 0) :
    sphericalTransformDirac (cliffordPolynomialRealize n P) u =
      (((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2)) •
        sphericalTransform (cliffordPolynomialRealize n P) u := by
  rw [mem_homogeneousMonogenicSubmodule] at hP
  have hm := polynomialMonogenic_realize_smoothMonogenic hP.2
  have hat : SmoothMonogenicAt (cliffordPolynomialRealize n P) (inversionMap u) :=
    ⟨hm.1.contDiffAt, congrFun hm.2 _⟩
  rw [hat.sphericalTransformDirac_of_homogeneous hn hu (a := k) fun t _ => by
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP.1, Real.rpow_natCast]]
  congr 1
  have hn2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 hn
  field_simp

/-- **The printed transform of the Cauchy kernel** [BDS82, 13.7.1, p. 106], `n ≠ 2`: the constant
`s K = n/(n − 2) = (m + 1)/(m − 1)` off the origin, `K(x) = x/|x|ⁿ`; the source's
`E = −K/ω_{m+1}` has
`s E = (m + 1)/((1 − m) ω_{m+1})`. -/
theorem sphericalTransformDirac_cauchyKernel (hn : (n : ℝ) ≠ 2) {u : EuclideanPoint n}
    (hu : u ≠ 0) :
    sphericalTransformDirac (cauchyKernel n) u =
      ((n : ℝ) / ((n : ℝ) - 2)) • (1 : EuclideanCliffordAlgebra n) := by
  rw [(smoothMonogenicOnNhd_cauchyKernel _
      (inversionMap_ne_zero hu)).sphericalTransformDirac_of_homogeneous hn hu (a := 1 - n)
      fun t ht => cauchyKernel_smul ht _, sphericalTransform_cauchyKernel hu,
    smul_neg, ← neg_smul]
  congr 1
  have hn2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 hn
  field_simp
  ring

/-- **The printed transform of an outer spherical monogenic of order `k`** [BDS82, 13.7.2, p. 106],
`n ≥ 3`: `s Qₖ = ((m + 2k + 1)/(m − 1)) P̄ₖ` off the origin, `m = n − 1`, for some `Pₖ ∈ M⁺(k)`;
that is
`((m + 2k + 1)/(1 − m)) (I* Qₖ)‾`, the factor of the source's computation. -/
theorem sphericalTransformDirac_of_isOuterSphericalMonogenic (hn : 3 ≤ n) {k : ℕ}
    {Q : EuclideanPoint n → EuclideanCliffordAlgebra n} (hQ : IsOuterSphericalMonogenic k Q) :
    ∃ P ∈ homogeneousMonogenicSubmodule n k, ∀ u, u ≠ 0 →
      sphericalTransformDirac Q u =
        (((n : ℝ) + 2 * k) / ((n : ℝ) - 2)) • cliffordConj (cliffordPolynomialRealize n P u) := by
  have hn' : (n : ℝ) ≠ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨P, hP, hsP⟩ := exists_sphericalTransform_eq_of_isOuterSphericalMonogenic (by omega) hQ
  refine ⟨P, hP, fun u hu => ?_⟩
  rw [(hQ.1 _ (inversionMap_ne_zero hu)).sphericalTransformDirac_of_homogeneous hn' hu
    (a := -((k : ℝ) + n - 1)) fun t ht => hQ.2 t ht _, hsP u hu, smul_neg, ← neg_smul]
  congr 1
  have hn2 : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 hn'
  field_simp
  ring

/-! ## The kernel -/

/-- `x ↦ E(y − x)` is smooth off `y`. -/
theorem cliffordSmoothAt_fundamentalSolution_sub {y x : EuclideanPoint n} (hx : x ≠ y) :
    CliffordSmoothAt (fun x => fundamentalSolution n (y - x)) x := by
  have hK := cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel (sub_ne_zero.2 hx.symm))
  have h : cliffordCoordinates (fun x => fundamentalSolution n (y - x)) =
      fun x => (-((sphereMeasure n).real univ)⁻¹) •
        cliffordCoordinates (cauchyKernel n) (y - x) := by
    funext x
    simp only [cliffordCoordinates_apply, fundamentalSolution, map_smul]
  change ContDiffAt ℝ ∞ (cliffordCoordinates _) x
  rw [h]
  exact (hK.comp x (contDiffAt_const.sub contDiffAt_id)).const_smul _

/-- `x ↦ E(y − x)` is right monogenic off `y`. -/
theorem smoothRightDirac_fundamentalSolution_sub {y x : EuclideanPoint n} (hx : x ≠ y) :
    smoothRightDirac (fun x => fundamentalSolution n (y - x)) x = 0 := by
  have hfun : (fun x => fundamentalSolution n (y - x)) =
      fun x => (((sphereMeasure n).real univ)⁻¹ • LinearMap.id :
        EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) (cauchyKernel n (x + -y)) := by
    funext x
    rw [fundamentalSolution, ← neg_sub, cauchyKernel_neg, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_add_neg, smul_neg, neg_smul, neg_neg]
  have hd : DifferentiableAt ℝ (cliffordCoordinates (fun x => cauchyKernel n (x + -y))) x :=
    (cliffordSmoothAt_cauchyKernel (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 hx)
      ).differentiableAt (by simp) |>.comp x (differentiableAt_id.add_const _)
  rw [hfun]
  simp only [smoothRightDirac]
  rw [Finset.sum_congr rfl fun i _ => by rw [smoothPartial_comp_linearMap_apply i _ hd]]
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_mul_assoc, ← Finset.smul_sum]
  have h0 := (smoothRightMonogenicOnNhd_cauchyKernel (n := n) (x + -y)
    (by rw [← sub_eq_add_neg]; exact sub_ne_zero.2 hx)).2
  rw [← smoothRightDirac_comp_add] at h0
  change smoothRightDirac (fun x => cauchyKernel n (x + -y)) x = 0 at h0
  simp only [smoothRightDirac] at h0
  rw [h0, smul_zero]

/-- **The kernel of the spherical transform in closed form** [BDS82, 13.2, p. 103], `n ≠ 2`, for
`u ≠ 0` and `y ≠ u/|u|²`:
`s(y, u) = −|u|^{−n} (E(y − u/|u|²) + 2 (E_x E(y − x))(u/|u|²)/(n − 2)) u`, `E_x` the Euler
operator in `x`. -/
theorem sphericalKernel_eq (hn : (n : ℝ) ≠ 2) {y u : EuclideanPoint n} (hu : u ≠ 0)
    (hy : y ≠ inversionMap u) :
    sphericalKernel n y u =
      -(euclideanNormSq u ^ (-(n : ℝ) / 2) •
        ((fundamentalSolution n (y - inversionMap u) + (2 / ((n : ℝ) - 2)) •
            smoothEuler (fun x => fundamentalSolution n (y - x)) (inversionMap u)) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) u)) :=
  smul_smoothRightDirac_kelvinTransform_apply hn hu
    ((cliffordSmoothAt_fundamentalSolution_sub hy.symm).differentiableAt (by simp))
    (smoothRightDirac_fundamentalSolution_sub hy.symm)

/-! ## The integral form -/

/-- Conjugating a flux against a kernel with vector values: `∫ f̄ dσ g = (∫ g dσ f)‾` when
`ḡ = −g`, since the normal `dσ` is a vector too. -/
theorem ballFluxMul_smoothConj_of_cliffordConj_eq_neg {c : EuclideanPoint (n + 1)} {R : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ∀ y, cliffordConj (g y) = -g y) :
    ballFluxMul c R (smoothConj f) g = cliffordConjCoordinates (n + 1) (ballFluxMul c R g f) := by
  rw [ballFluxMul, ballFluxMul, ← (cliffordConjCoordinates (n + 1)).integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [map_smul, cliffordCoordinates_apply, cliffordConjCoordinates_apply, smoothConj,
    cliffordConj_mul, cliffordConj_ι, hg, mul_neg, neg_mul, neg_neg, mul_assoc]

/-- The fundamental solution has vector values: `Ē = −E`. -/
theorem cliffordConj_fundamentalSolution (z : EuclideanPoint n) :
    cliffordConj (fundamentalSolution n z) = -fundamentalSolution n z := by
  rw [fundamentalSolution, map_smul, cauchyKernel_eq_smul_ι, map_smul, cliffordConj_ι, smul_neg,
    smul_neg]

/-- The derivatives of the Cauchy kernel have vector values. -/
theorem cliffordConj_symm_fderiv_cauchyKernel (z v : EuclideanPoint n) :
    cliffordConj ((euclideanCliffordCoordinateEquiv n).symm
        (fderiv ℝ (cliffordCoordinates (cauchyKernel n)) z v)) =
      -(euclideanCliffordCoordinateEquiv n).symm
        (fderiv ℝ (cliffordCoordinates (cauchyKernel n)) z v) := by
  have hfun : (cliffordConjCoordinates n) ∘ cliffordCoordinates (cauchyKernel n) =
      fun z => -cliffordCoordinates (cauchyKernel n) z := by
    funext z
    rw [Function.comp_apply, cliffordCoordinates_apply, cliffordConjCoordinates_apply,
      cauchyKernel_eq_smul_ι, map_smul, cliffordConj_ι, smul_neg, map_neg, ← map_smul]
  have h := congrArg (fun F => fderiv ℝ F z v) hfun
  simp only [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearEquiv.coe_coe] at h
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [← cliffordConjCoordinates_apply, LinearEquiv.apply_symm_apply, map_neg,
    LinearEquiv.apply_symm_apply, h]
  exact congrArg (fun L : EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n => L v)
    (fderiv_neg (f := cliffordCoordinates (cauchyKernel n)) (x := z))

/-- The Euler derivative of `x ↦ E(y − x)` through the derivative of the Cauchy kernel `K`:
`(E_x E(y − x))(x) = σ(S^{n−1})⁻¹ (∂ₓ K)(y − x)` for `x ≠ y`. -/
theorem smoothEuler_fundamentalSolution_sub {y x : EuclideanPoint n} (hx : x ≠ y) :
    smoothEuler (fun x => fundamentalSolution n (y - x)) x =
      ((sphereMeasure n).real univ)⁻¹ • (euclideanCliffordCoordinateEquiv n).symm
        (fderiv ℝ (cliffordCoordinates (cauchyKernel n)) (y - x) x) := by
  have hK : HasFDerivAt (cliffordCoordinates (cauchyKernel n))
      (fderiv ℝ (cliffordCoordinates (cauchyKernel n)) (y - x)) (y - x) :=
    ((cliffordSmoothAt_cauchyKernel (sub_ne_zero.2 hx.symm)).differentiableAt (by simp)).hasFDerivAt
  have h : cliffordCoordinates (fun x => fundamentalSolution n (y - x)) =
      fun x => (-((sphereMeasure n).real univ)⁻¹) •
        cliffordCoordinates (cauchyKernel n) (y - x) := by
    funext x
    simp only [cliffordCoordinates_apply, fundamentalSolution, map_smul]
  have hG : HasFDerivAt (cliffordCoordinates (fun x => fundamentalSolution n (y - x)))
      ((-((sphereMeasure n).real univ)⁻¹) •
        (fderiv ℝ (cliffordCoordinates (cauchyKernel n)) (y - x)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanPoint n))) x := by
    rw [h]
    exact (hK.comp x ((hasFDerivAt_id x).const_sub y)).const_smul
      (-((sphereMeasure n).real univ)⁻¹)
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [cliffordCoordinates_smoothEuler_apply hG.differentiableAt, hG.fderiv, map_smul,
    LinearEquiv.apply_symm_apply]
  simp

/-- The flux is linear in its right factor, multiplied on the right by a constant `V`. -/
theorem ballFluxMul_add_smul_mul_const {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 ≤ R)
    {g A B : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ContinuousOn (cliffordCoordinates g) {y | euclideanNorm (y - c) = R})
    (hA : ContinuousOn (cliffordCoordinates A) {y | euclideanNorm (y - c) = R})
    (hB : ContinuousOn (cliffordCoordinates B) {y | euclideanNorm (y - c) = R})
    (a : ℝ) (V : EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul c R g (fun y => (A y + a • B y) * V) =
      cliffordMulCoord (n + 1) (ballFluxMul c R g A + a • ballFluxMul c R g B)
        (euclideanCliffordCoordinateEquiv (n + 1) V) := by
  have hiA := integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR hg hA)
  have hiB := integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR hg hB)
  have key : ∀ w : unitSphere (n + 1), R ^ n • cliffordCoordinates
      (fun y => g y * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
        (euclideanSpaceEquiv (n + 1) w) * ((A y + a • B y) * V))
        (c + R • euclideanSpaceEquiv (n + 1) w) =
      ((cliffordMulCoord (n + 1)).flip (euclideanCliffordCoordinateEquiv (n + 1) V))
        (R ^ n • cliffordCoordinates (fun y => g y * CliffordAlgebra.ι
            (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) w) * A y)
            (c + R • euclideanSpaceEquiv (n + 1) w) +
          a • R ^ n • cliffordCoordinates (fun y => g y * CliffordAlgebra.ι
            (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) w) * B y)
            (c + R • euclideanSpaceEquiv (n + 1) w)) := fun w => by
    have hsum : ∀ X Y : EuclideanCliffordAlgebra (n + 1),
        R ^ n • euclideanCliffordCoordinateEquiv (n + 1) X +
            a • R ^ n • euclideanCliffordCoordinateEquiv (n + 1) Y =
          euclideanCliffordCoordinateEquiv (n + 1) (R ^ n • X + a • R ^ n • Y) := fun X Y => by
      simp only [map_add, map_smul]
    simp only [cliffordCoordinates_apply, ContinuousLinearMap.flip_apply, hsum,
      cliffordMulCoord_apply]
    rw [← map_smul]
    congr 1
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, smul_add]
    rw [smul_comm (R ^ n) a]
  unfold ballFluxMul
  refine (integral_congr_ae (Eventually.of_forall key)).trans ?_
  refine (((cliffordMulCoord (n + 1)).flip
    (euclideanCliffordCoordinateEquiv (n + 1) V)).integral_comp_comm
      (hiA.add (hiB.smul a))).trans ?_
  change ((cliffordMulCoord (n + 1)).flip (euclideanCliffordCoordinateEquiv (n + 1) V)) _ =
    ((cliffordMulCoord (n + 1)).flip (euclideanCliffordCoordinateEquiv (n + 1) V)) _
  congr 1
  rw [integral_add' hiA (hiB.smul a)]
  congr 1
  exact integral_smul a _

/-- **The spherical transform from the two Cauchy fluxes** [BDS82, 13.3, p. 104; 13.6, p. 105],
`m = n ≥ 2` in `ℝ^{n+1}`: with `x = u/|u|²` off the sphere `|y| = R`, `f` continuous on it and
differentiable and monogenic at `x`, if the fluxes of `E(· − x)` and `∂_x E(· − x)` against `f`
are `ε f(x)` and `ε σ Df(x) x`, then `∫_{|y|=R} f̄(y) dσ_y s(y, u) = ε s f(u)`: the closed form
of `s(y, u)` (`sphericalKernel_eq`) splits the flux into the two. -/
theorem ballFluxMul_sphericalKernel_of_flux (hn : 2 ≤ n) {R : ℝ} (hR : 0 ≤ R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {u : EuclideanPoint (n + 1)} (hu : u ≠ 0)
    (hSx : ∀ y ∈ {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = R}, y ≠ inversionMap u)
    (hfS : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - 0) = R})
    (hdx : DifferentiableAt ℝ (cliffordCoordinates f) (inversionMap u))
    (hDx : smoothDirac f (inversionMap u) = 0) (ε : ℝ)
    (hA : ballFluxMul 0 R (fun y => fundamentalSolution (n + 1) (y - inversionMap u)) f =
      ε • cliffordCoordinates f (inversionMap u))
    (hB : ballFluxMul 0 R (fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (y - inversionMap u)
          (inversionMap u))) f =
      (ε * (sphereMeasure (n + 1)).real univ) •
        fderiv ℝ (cliffordCoordinates f) (inversionMap u) (inversionMap u)) :
    ballFluxMul 0 R (smoothConj f) (fun y => sphericalKernel (n + 1) y u) =
      ε • cliffordCoordinates (sphericalTransformDirac f) u := by
  set x := inversionMap u with hxdef
  set area := (sphereMeasure (n + 1)).real univ with hareadef
  have harea : 0 < area := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  -- the constants
  set c₀ : ℝ := 2 / (((n + 1 : ℕ) : ℝ) - 2)
  set V : EuclideanCliffordAlgebra (n + 1) :=
    -(euclideanNormSq u ^ (-((n + 1 : ℕ) : ℝ) / 2) •
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) u)
  set A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun y => fundamentalSolution (n + 1) (y - x)
  set B : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y =>
    (euclideanCliffordCoordinateEquiv (n + 1)).symm
      (fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (y - x) x)
  -- the kernel on the sphere
  have hker : ∀ y ∈ {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = R},
      sphericalKernel (n + 1) y u = (A y + (c₀ * area⁻¹) • B y) * V := fun y hy => by
    rw [sphericalKernel_eq hn' hu (hSx y hy), smoothEuler_fundamentalSolution_sub (hSx y hy).symm]
    simp only [A, B, V, smul_smul, mul_neg, mul_smul_comm]
    rfl
  -- continuity on the sphere
  have hKon : ContDiffOn ℝ ∞ (cliffordCoordinates (cauchyKernel (n + 1))) {0}ᶜ := fun z hz =>
    (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  have hcK : ContinuousOn (fun z => fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) z)
      {0}ᶜ :=
    hKon.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hAc : ContinuousOn (cliffordCoordinates A) {y | euclideanNorm (y - 0) = R} := by
    have : cliffordCoordinates A =
        fun y => (-area⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) (y - x) := by
      funext y
      simp only [A, cliffordCoordinates_apply, fundamentalSolution, map_smul, area]
    rw [this]
    intro y hy
    have hc : ContinuousAt (fun y => cliffordCoordinates (cauchyKernel (n + 1)) (y - x)) y :=
      (cliffordSmoothAt_cauchyKernel (sub_ne_zero.2 (hSx y hy))).continuousAt.comp
        (f := fun y => y - x) (continuousAt_id.sub continuousAt_const)
    exact (hc.const_smul (-area⁻¹)).continuousWithinAt
  have hBc : ContinuousOn (cliffordCoordinates B) {y | euclideanNorm (y - 0) = R} := by
    have : cliffordCoordinates B =
        fun y => fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (y - x) x := by
      funext y
      simp only [B, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
    rw [this]
    refine ContinuousOn.clm_apply ?_ continuousOn_const
    refine hcK.comp (continuousOn_id.sub continuousOn_const) fun y hy => ?_
    exact sub_ne_zero.2 (hSx y hy)
  have hconj : cliffordCoordinates (smoothConj f) = cliffordConjCoordinates (n + 1) ∘
      cliffordCoordinates f := by
    funext y
    simp only [Function.comp_apply, cliffordCoordinates_apply, cliffordConjCoordinates_apply,
      smoothConj]
  have hg : ContinuousOn (cliffordCoordinates (smoothConj f))
      {y | euclideanNorm (y - 0) = R} := by
    rw [hconj]
    exact (cliffordConjCoordinates (n + 1)).continuous.comp_continuousOn hfS
  -- the two fluxes
  have hfluxA : ballFluxMul 0 R (smoothConj f) A =
      ε • euclideanCliffordCoordinateEquiv (n + 1) (smoothConj f x) := by
    rw [ballFluxMul_smoothConj_of_cliffordConj_eq_neg fun y => cliffordConj_fundamentalSolution _,
      hA, map_smul, ← Function.comp_apply (f := cliffordConjCoordinates (n + 1)), ← hconj]
    rfl
  have hfluxB : ballFluxMul 0 R (smoothConj f) B =
      (ε * area) • euclideanCliffordCoordinateEquiv (n + 1) (smoothEuler (smoothConj f) x) := by
    rw [ballFluxMul_smoothConj_of_cliffordConj_eq_neg fun y =>
      cliffordConj_symm_fderiv_cauchyKernel _ _, hB, map_smul,
      cliffordCoordinates_smoothEuler_apply (differentiableAt_cliffordCoordinates_smoothConj hdx),
      hconj, ContinuousLinearEquiv.comp_fderiv]
    rfl
  -- assemble
  have hcoef : c₀ * area⁻¹ * (ε * area) = ε * c₀ := by field_simp
  rw [ballFluxMul_congr (g₂ := smoothConj f) (f₂ := fun y => (A y + (c₀ * area⁻¹) • B y) * V)
      fun w => ⟨rfl, hker _ (euclideanNorm_sphere_point hR w)⟩,
    ballFluxMul_add_smul_mul_const hR hg hAc hBc, hfluxA, hfluxB, smul_smul, hcoef, mul_smul,
    ← smul_add, map_smul, smul_apply]
  congr 1
  have hD' : smoothRightDirac (smoothConj f) x = 0 := by
    rw [smoothRightDirac_smoothConj_apply hdx, hDx, map_zero, neg_zero]
  rw [cliffordCoordinates_apply (sphericalTransformDirac f), sphericalTransformDirac,
    smul_smoothRightDirac_kelvinTransform_apply hn' hu
      (differentiableAt_cliffordCoordinates_smoothConj hdx) hD',
    ← map_smul, ← map_add, cliffordMulCoord_apply]
  congr 1
  simp only [V, mul_neg, mul_smul_comm]
  rfl

/-- **The integral form of the spherical transform** [BDS82, 13.3, p. 104], `m = n ≥ 2` in
`ℝ^{n+1}`: for `f` monogenic of class `C¹` near the closed ball `|y| ≤ R` and `u` with
`u/|u|²` inside the ball, that is `|u| > 1/R`,
`s f(u) = ∫_{|y|=R} f̄(y) dσ_y s(y, u)`, in coordinates. The source integrates over `|y| = R − ε`
for `f` monogenic in `|y| < R`. -/
theorem ballFluxMul_sphericalKernel (hn : 2 ≤ n) {R : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall 0 R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {u : EuclideanPoint (n + 1)} (hu : u ≠ 0) (huR : inversionMap u ∈ euclideanBall 0 R) :
    ballFluxMul 0 R (smoothConj f) (fun y => sphericalKernel (n + 1) y u) =
      cliffordCoordinates (sphericalTransformDirac f) u := by
  have hR : 0 ≤ R := (euclideanNorm_nonneg _).trans (le_of_lt huR)
  have hfc : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  have hxU : inversionMap u ∈ U := hsub (euclideanBall_subset_euclideanClosedBall 0 R huR)
  have hball : euclideanBall (0 : EuclideanPoint (n + 1)) R ⊆ U :=
    (euclideanBall_subset_euclideanClosedBall 0 R).trans hsub
  have hd := fderiv_cliffordCoordinates_eq_ballFluxMul huR (hf.mono hball) (hD.mono hball)
    (hfc.continuousOn.mono hsub) (inversionMap u)
  have harea := (sphereMeasure_real_univ_pos (Nat.succ_pos n) (n := n + 1)).ne'
  rw [← one_smul ℝ (cliffordCoordinates (sphericalTransformDirac f) u)]
  refine ballFluxMul_sphericalKernel_of_flux hn hR hu (fun y hy hyx => ?_)
    (hfc.continuousOn.mono fun y hy => hsub (le_of_eq hy))
    ((hfc.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hxU)) (hD hxU) 1
    (by rw [one_smul]; exact ballFluxMul_fundamentalSolution_sub huR hU hsub hf hD)
    (by rw [hd, one_mul, smul_smul, mul_inv_cancel₀ harea, one_smul])
  have h1 : euclideanNorm (inversionMap u - 0) < R := huR
  rw [← hyx, hy] at h1
  exact lt_irrefl _ h1

/-- **The integral form of the spherical transform** [BDS82, 13.3, p. 104], `m = n ≥ 2` in
`ℝ^{n+1}`, for `|u| > 1/R`: `s f(u) = ∫_{|y|=R} f̄(y) dσ_y s(y, u)` for `f` monogenic of class `C¹`
near the closed ball `|y| ≤ R`, in coordinates. -/
theorem ballFluxMul_sphericalKernel_of_inv_lt (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall 0 R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {u : EuclideanPoint (n + 1)} (huR : R⁻¹ < euclideanNorm u) :
    ballFluxMul 0 R (smoothConj f) (fun y => sphericalKernel (n + 1) y u) =
      cliffordCoordinates (sphericalTransformDirac f) u := by
  have hu0 : 0 < euclideanNorm u := (inv_pos.2 hR).trans huR
  have hu : u ≠ 0 := by
    rintro rfl
    simp [euclideanNorm, euclideanNormSq] at hu0
  refine ballFluxMul_sphericalKernel hn hU hsub hf hD hu ?_
  show euclideanNorm (inversionMap u - 0) < R
  rw [sub_zero, euclideanNorm, euclideanNormSq_inversionMap, Real.sqrt_inv, ← euclideanNorm]
  exact (inv_lt_comm₀ hu0 hR).2 huR

/-! ## The expansions of the kernel -/

/-- A power series `∑ sᵏ aₖ` with `|aₖ| ≤ M rᵏ`, `r < 1`, is differentiable at `s = 1` term by term:
the derivative is `∑ k aₖ`, which converges. -/
theorem hasDerivAt_tsum_pow_smul_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {a : ℕ → F} {M r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1)
    (ha : ∀ k, ‖a k‖ ≤ M * r ^ k) :
    HasDerivAt (fun s : ℝ => ∑' k, s ^ k • a k) (∑' k : ℕ, (k : ℝ) • a k) 1 ∧
      Summable fun k : ℕ => (k : ℝ) • a k := by
  have hM : 0 ≤ M := by simpa using (norm_nonneg _).trans (ha 0)
  set C : ℝ := 2 / (1 + r) with hCdef
  have hC1 : 1 < C := by rw [hCdef, lt_div_iff₀ (by linarith)]; linarith
  have hCr : C * r < 1 := by
    rw [hCdef, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hCr0 : 0 ≤ C * r := mul_nonneg (by linarith) hr0
  set u : ℕ → ℝ := fun k => (M / C) * ((k : ℝ) ^ 1 * (C * r) ^ k) with hudef
  have hu : Summable u := by
    refine Summable.mul_left _ (summable_pow_mul_geometric_of_norm_lt_one 1 ?_)
    rw [Real.norm_of_nonneg hCr0]; exact hCr
  have hbound : ∀ (k : ℕ) (s : ℝ), s ∈ Metric.ball (1 : ℝ) (C - 1) →
      ‖((k : ℝ) * s ^ (k - 1)) • a k‖ ≤ u k := fun k s hs => by
    have hs' : |s| ≤ C := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      have := abs_sub_abs_le_abs_sub s 1
      rw [abs_one] at this
      linarith
    rcases k with _ | k
    · simp [hudef]
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Nat.add_sub_cancel]
      have h1 : |s| ^ k ≤ C ^ k := pow_le_pow_left₀ (abs_nonneg _) hs' k
      have hC0 : 0 < C := by linarith
      calc |((k + 1 : ℕ) : ℝ)| * |s| ^ k * ‖a (k + 1)‖
          ≤ ((k + 1 : ℕ) : ℝ) * C ^ k * (M * r ^ (k + 1)) := by
            rw [abs_of_nonneg (by positivity)]
            gcongr
            exact ha _
        _ = u (k + 1) := by
            simp only [hudef, mul_pow, pow_succ]
            field_simp
  have hderiv : ∀ (k : ℕ) (s : ℝ), s ∈ Metric.ball (1 : ℝ) (C - 1) →
      HasDerivAt (fun s : ℝ => s ^ k • a k) (((k : ℝ) * s ^ (k - 1)) • a k) s := fun k s _ => by
    simpa using (hasDerivAt_pow k s).smul_const (a k)
  have h1 : (1 : ℝ) ∈ Metric.ball (1 : ℝ) (C - 1) := Metric.mem_ball_self (by linarith)
  have hsum1 : Summable fun k => (1 : ℝ) ^ k • a k := by
    simp only [one_pow, one_smul]
    refine Summable.of_norm_bounded (g := fun k => M * r ^ k) ?_ ha
    exact (summable_geometric_of_lt_one hr0 hr).mul_left _
  have hD := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (1 : ℝ) (C - 1)).isPreconnected hderiv hbound h1 hsum1 h1
  simp only [one_pow, mul_one] at hD
  refine ⟨hD, ?_⟩
  refine Summable.of_norm_bounded hu fun k => ?_
  simpa using hbound k 1 h1

/-- The Taylor expansion of `x ↦ E(y − x)` along the ray through `x`, `|x| < |y|`, `n ≥ 2`: with
`aₖ = −σ(S^{n−1})⁻¹ qₖ(x, y)` (`laurentKernel`), `E(y − x) = ∑ₖ aₖ` and its Euler derivative in `x`
is
`∑ₖ k aₖ`, in coordinates. -/
theorem hasSum_fundamentalSolution_sub_laurentKernel (hn : 2 ≤ n) {y x : EuclideanPoint n}
    (hxy : euclideanNorm x < euclideanNorm y) :
    HasSum (fun k => (-((sphereMeasure n).real univ)⁻¹) • laurentKernel n k
        ((euclideanSpaceEquiv n).symm x) ((euclideanSpaceEquiv n).symm y))
        (euclideanCliffordCoordinateEquiv n (fundamentalSolution n (y - x))) ∧
      HasSum (fun k : ℕ => (k : ℝ) • (-((sphereMeasure n).real univ)⁻¹) • laurentKernel n k
        ((euclideanSpaceEquiv n).symm x) ((euclideanSpaceEquiv n).symm y))
        (euclideanCliffordCoordinateEquiv n
          (smoothEuler (fun x => fundamentalSolution n (y - x)) x)) := by
  set e := euclideanSpaceEquiv n
  set x' := e.symm x with hx'
  set y' := e.symm y with hy'
  set c : ℝ := -((sphereMeasure n).real univ)⁻¹ with hc
  have hnx : ‖x'‖ = euclideanNorm x := norm_euclideanSpaceEquiv_symm x
  have hny : ‖y'‖ = euclideanNorm y := norm_euclideanSpaceEquiv_symm y
  have hxy' : ‖x'‖ < ‖y'‖ := by rw [hnx, hny]; exact hxy
  have hy0 : y' ≠ 0 := by
    intro h; rw [h, norm_zero] at hxy'; exact absurd hxy' (not_lt.2 (norm_nonneg _))
  have hxy_ne : x ≠ y := by intro h; rw [h] at hxy; exact lt_irrefl _ hxy
  -- the series along the ray
  have hray : ∀ s : ℝ, ‖s • x'‖ < ‖y'‖ →
      HasSum (fun k => s ^ k • (c • laurentKernel n k x' y'))
        (euclideanCliffordCoordinateEquiv n (fundamentalSolution n (y - s • x))) := fun s hs => by
    have h := (hasSum_laurentKernel hn hs).const_smul c
    have hpt : e (y' - s • x') = y - s • x := by
      rw [map_sub, map_smul, hx', hy', ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    have hval : c • cliffordCoordinatesL2 (cauchyKernel n) (y' - s • x') =
        euclideanCliffordCoordinateEquiv n (fundamentalSolution n (y - s • x)) := by
      rw [cliffordCoordinatesL2, hpt, cliffordCoordinates_apply, fundamentalSolution, map_smul]
    rw [hval] at h
    convert h using 1
    funext k
    rw [laurentKernel_smul hn hy0, smul_comm]
  refine ⟨by simpa using hray 1 (by simpa using hxy'), ?_⟩
  -- the bound
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = (‖x'‖ + ‖y'‖) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ' := by rw [hρ']; linarith [norm_nonneg x']
  have hρy : ρ' < ‖y'‖ := by rw [hρ']; linarith
  have hxρ : ‖x'‖ < ρ' := by rw [hρ']; linarith
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le hn hy0 hρ0 hρy
  have ha : ∀ k, ‖c • laurentKernel n k x' y'‖ ≤ (‖c‖ * M) * (‖x'‖ / ρ') ^ k := fun k => by
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM k x') (norm_nonneg _)
  obtain ⟨hD, hS⟩ := hasDerivAt_tsum_pow_smul_one (div_nonneg (norm_nonneg _) hρ0.le)
    ((div_lt_one hρ0).2 hxρ) ha
  -- the derivative along the ray through the Euler operator
  have hG := (cliffordSmoothAt_fundamentalSolution_sub (y := y) hxy_ne).differentiableAt
    (by simp)
  have hchain := DifferentiableAt.hasDerivAt_comp_smul_one hG
  have hev : (fun s : ℝ => cliffordCoordinates (fun x => fundamentalSolution n (y - x)) (s • x)) =ᶠ[
      𝓝 1] fun s => ∑' k, s ^ k • (c • laurentKernel n k x' y') := by
    have hopen : IsOpen {s : ℝ | ‖s • x'‖ < ‖y'‖} :=
      isOpen_lt (continuous_id.smul continuous_const).norm continuous_const
    filter_upwards [hopen.mem_nhds (by simpa using hxy')] with s hs
    rw [cliffordCoordinates_apply, (hray s hs).tsum_eq]
  have heq := (hD.congr_of_eventuallyEq hev).unique hchain
  rw [cliffordCoordinates_smoothEuler_apply hG, ← heq]
  exact hS.hasSum

/-- The Laurent expansion of `x ↦ E(y − x)` along the ray through `x`, `|y| < |x|`, `n ≥ 2`: with
`bₖ = σ(S^{n−1})⁻¹ qₖ(y, x)` (`laurentKernel`), outer spherical monogenics of order `k` in `x`,
`E(y − x) = ∑ₖ bₖ` and its Euler derivative in `x` is `∑ₖ (1 − n − k) bₖ`, in coordinates. -/
theorem hasSum_fundamentalSolution_sub_laurentKernel_outer (hn : 2 ≤ n) {y x : EuclideanPoint n}
    (hyx : euclideanNorm y < euclideanNorm x) :
    HasSum (fun k => ((sphereMeasure n).real univ)⁻¹ • laurentKernel n k
        ((euclideanSpaceEquiv n).symm y) ((euclideanSpaceEquiv n).symm x))
        (euclideanCliffordCoordinateEquiv n (fundamentalSolution n (y - x))) ∧
      HasSum (fun k : ℕ => (-((n : ℝ) - 1) - k) • ((sphereMeasure n).real univ)⁻¹ •
        laurentKernel n k ((euclideanSpaceEquiv n).symm y) ((euclideanSpaceEquiv n).symm x))
        (euclideanCliffordCoordinateEquiv n
          (smoothEuler (fun x => fundamentalSolution n (y - x)) x)) := by
  set e := euclideanSpaceEquiv n
  set x' := e.symm x with hx'
  set y' := e.symm y with hy'
  set c : ℝ := ((sphereMeasure n).real univ)⁻¹ with hc
  set p : ℝ := -((n : ℝ) - 1) with hp
  have hnx : ‖x'‖ = euclideanNorm x := norm_euclideanSpaceEquiv_symm x
  have hny : ‖y'‖ = euclideanNorm y := norm_euclideanSpaceEquiv_symm y
  have hyx' : ‖y'‖ < ‖x'‖ := by rw [hnx, hny]; exact hyx
  have hx0 : x' ≠ 0 := by
    intro h; rw [h, norm_zero] at hyx'; exact absurd hyx' (not_lt.2 (norm_nonneg _))
  have hxy_ne : x ≠ y := by intro h; rw [h] at hyx; exact lt_irrefl _ hyx
  set b : ℕ → EuclideanCliffordCoordinates n := fun k => c • laurentKernel n k y' x' with hb
  -- the series along the ray
  have hray : ∀ s : ℝ, 0 < s → ‖y'‖ < ‖s • x'‖ →
      HasSum (fun k => s ^ p • ((s⁻¹) ^ k • b k))
        (euclideanCliffordCoordinateEquiv n (fundamentalSolution n (y - s • x))) :=
      fun s hs hsx => by
    have h := (hasSum_laurentKernel hn hsx).const_smul c
    have hpt : e (s • x' - y') = s • x - y := by
      rw [map_sub, map_smul, hx', hy', ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]
    have hval : c • cliffordCoordinatesL2 (cauchyKernel n) (s • x' - y') =
        euclideanCliffordCoordinateEquiv n (fundamentalSolution n (y - s • x)) := by
      rw [cliffordCoordinatesL2, hpt, cliffordCoordinates_apply, fundamentalSolution, map_smul,
        ← neg_sub, cauchyKernel_neg, map_neg, smul_neg, neg_smul]
    rw [hval] at h
    convert h using 1
    funext k
    have hpow : s ^ p * (s⁻¹) ^ k = s ^ (-((k : ℝ) + n - 1)) := by
      rw [hp, ← Real.rpow_natCast, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le,
        ← Real.rpow_add hs]
      congr 1
      ring
    rw [laurentKernel_smul_right hn hx0 hs, hb]
    simp only [smul_smul]
    congr 1
    rw [← mul_assoc, hpow, mul_comm]
  have hray1 := hray 1 one_pos (by simpa using hyx')
  simp only [Real.one_rpow, inv_one, one_pow, one_smul] at hray1
  refine ⟨hray1, ?_⟩
  -- the bound
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = (‖y'‖ + ‖x'‖) / 2 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ' := by rw [hρ']; linarith [norm_nonneg y']
  have hρx : ρ' < ‖x'‖ := by rw [hρ']; linarith
  have hyρ : ‖y'‖ < ρ' := by rw [hρ']; linarith
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le hn hx0 hρ0 hρx
  have ha : ∀ k, ‖b k‖ ≤ (‖c‖ * M) * (‖y'‖ / ρ') ^ k := fun k => by
    rw [hb, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hM k y') (norm_nonneg _)
  obtain ⟨hD, hS⟩ := hasDerivAt_tsum_pow_smul_one (div_nonneg (norm_nonneg _) hρ0.le)
    ((div_lt_one hρ0).2 hyρ) ha
  -- the derivative of `s ↦ s^p P(1/s)` at `1`
  have hQ : HasDerivAt ((fun t : ℝ => ∑' k, t ^ k • b k) ∘ fun s : ℝ => s⁻¹)
      ((-((1 : ℝ) ^ 2)⁻¹) • ∑' k : ℕ, (k : ℝ) • b k) 1 :=
    hD.scomp_of_eq 1 (hasDerivAt_inv one_ne_zero) (by rw [inv_one])
  have hpow : HasDerivAt (fun s : ℝ => s ^ p) (p * (1 : ℝ) ^ (p - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hΦ := hpow.smul hQ
  simp only [Real.one_rpow, one_pow, inv_one, mul_one, one_smul, Function.comp_apply] at hΦ
  have hG := (cliffordSmoothAt_fundamentalSolution_sub (y := y) hxy_ne).differentiableAt
    (by simp)
  have hchain := DifferentiableAt.hasDerivAt_comp_smul_one hG
  have hev : (fun s : ℝ => cliffordCoordinates (fun x => fundamentalSolution n (y - x)) (s • x)) =ᶠ[
      𝓝 1] fun s => s ^ p • ∑' k, (s⁻¹) ^ k • b k := by
    have hopen : IsOpen {s : ℝ | 0 < s ∧ ‖y'‖ < ‖s • x'‖} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_id.smul continuous_const).norm)
    filter_upwards [hopen.mem_nhds ⟨one_pos, by simpa using hyx'⟩] with s hs
    rw [cliffordCoordinates_apply, ← (hray s hs.1 hs.2).tsum_eq, tsum_const_smul'']
  have heq := (hΦ.congr_of_eventuallyEq hev).unique hchain
  rw [cliffordCoordinates_smoothEuler_apply hG, ← heq]
  have hsum := (hray1.const_smul p).add (hS.hasSum.neg)
  convert hsum using 1
  · funext k
    rw [hb, sub_smul, sub_eq_add_neg, neg_smul]
  · rw [hray1.tsum_eq]
    simp only [neg_smul, one_smul]
    abel

/-- The coordinates of the closed form of the kernel. -/
theorem euclideanCliffordCoordinateEquiv_neg_smul_mul (P : ℝ)
    (A B U : EuclideanCliffordAlgebra n) (c : ℝ) :
    euclideanCliffordCoordinateEquiv n (-(P • ((A + c • B) * U))) =
      (-P) • cliffordMulCoord n (euclideanCliffordCoordinateEquiv n A +
        c • euclideanCliffordCoordinateEquiv n B) (euclideanCliffordCoordinateEquiv n U) := by
  rw [map_neg, map_smul, ← cliffordMulCoord_apply, map_add, map_smul, neg_smul]

/-- **The expansion (13.2) of the kernel** [BDS82, 13.2, p. 103], `m = n − 1 > 1`: for `u ≠ 0` and
`|u| |y| > 1`, that is `|u/|u|²| < |y|`,
`s(y, u) = ∑ₖ ((m + 2k − 1)/(m − 1)) σ(Sᵐ)⁻¹ |u|^{−n} qₖ(u/|u|², y) u`, in coordinates. The `k`-th
term is the printed transform, in `x`, of the `k`-th Taylor term `−σ(Sᵐ)⁻¹ qₖ(x, y)` of `E(y − x)`
at `x = 0` (the source's `∑_{(l₁,…,l_k)} W_{l₁…l_k}(y) V_{l₁…l_k}(x)`), right monogenic and
homogeneous of degree `k` in `x` (`laurentKernel_smoothRightMonogenic`,
`smul_smoothRightDirac_kelvinTransform_of_homogeneous`). -/
theorem hasSum_sphericalKernel (hn : 3 ≤ n) {y u : EuclideanPoint n} (hu : u ≠ 0)
    (hyu : euclideanNorm (inversionMap u) < euclideanNorm y) :
    HasSum (fun k : ℕ => (((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) *
        ((sphereMeasure n).real univ)⁻¹ * euclideanNormSq u ^ (-(n : ℝ) / 2)) •
        cliffordMulCoord n (laurentKernel n k ((euclideanSpaceEquiv n).symm (inversionMap u))
          ((euclideanSpaceEquiv n).symm y))
          (euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u)))
      (euclideanCliffordCoordinateEquiv n (sphericalKernel n y u)) := by
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    intro h; linarith
  have hy : y ≠ inversionMap u := by intro h; rw [h] at hyu; exact lt_irrefl _ hyu
  obtain ⟨hE, hEu⟩ := hasSum_fundamentalSolution_sub_laurentKernel (by omega) hyu
  rw [sphericalKernel_eq (by intro h; exact hn2 (by rw [h]; ring)) hu hy,
    euclideanCliffordCoordinateEquiv_neg_smul_mul]
  have h := ((hE.add (hEu.const_smul (2 / ((n : ℝ) - 2)))).mapL ((cliffordMulCoord n).flip
    (euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) u)))).const_smul
    (-(euclideanNormSq u ^ (-(n : ℝ) / 2)))
  convert h using 1
  · funext k
    have hA : ((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) = 1 + 2 / ((n : ℝ) - 2) * k := by
      field_simp
    simp only [ContinuousLinearMap.flip_apply, map_add, map_smul, hA]
    module
  · rfl

/-- **The expansion (13.4) of the kernel** [BDS82, 13.2, p. 103], `m = n − 1 > 1`: for `u ≠ 0` and
`|u| |y| < 1`, that is `|y| < |u/|u|²|`,
`s(y, u) = ∑ₖ ((m + 2k + 1)/(m − 1)) σ(Sᵐ)⁻¹ |u|^{−n} qₖ(y, u/|u|²) u`, in coordinates. The
`k`-th factor is the one of `smul_smoothRightDirac_kelvinTransform_of_homogeneous` for the `k`-th
Laurent term `σ(Sᵐ)⁻¹ qₖ(y, x)` of `E(y − x)` at infinity, homogeneous of degree `1 − n − k` in `x`
(`isOuterSphericalMonogenic_laurentKernelFun`); the source writes the series for `−s(y, u)`. -/
theorem hasSum_sphericalKernel_outer (hn : 3 ≤ n) {y u : EuclideanPoint n} (hu : u ≠ 0)
    (hyu : euclideanNorm y < euclideanNorm (inversionMap u)) :
    HasSum (fun k : ℕ => (((n : ℝ) + 2 * k) / ((n : ℝ) - 2) *
        ((sphereMeasure n).real univ)⁻¹ * euclideanNormSq u ^ (-(n : ℝ) / 2)) •
        cliffordMulCoord n (laurentKernel n k ((euclideanSpaceEquiv n).symm y)
          ((euclideanSpaceEquiv n).symm (inversionMap u)))
          (euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) u)))
      (euclideanCliffordCoordinateEquiv n (sphericalKernel n y u)) := by
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    intro h; linarith
  have hy : y ≠ inversionMap u := by intro h; rw [h] at hyu; exact lt_irrefl _ hyu
  obtain ⟨hE, hEu⟩ := hasSum_fundamentalSolution_sub_laurentKernel_outer (by omega) hyu
  rw [sphericalKernel_eq (by intro h; exact hn2 (by rw [h]; ring)) hu hy,
    euclideanCliffordCoordinateEquiv_neg_smul_mul]
  have h := ((hE.add (hEu.const_smul (2 / ((n : ℝ) - 2)))).mapL ((cliffordMulCoord n).flip
    (euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) u)))).const_smul
    (-(euclideanNormSq u ^ (-(n : ℝ) / 2)))
  convert h using 1
  · funext k
    have hA : ((n : ℝ) + 2 * k) / ((n : ℝ) - 2) =
        -(1 + 2 / ((n : ℝ) - 2) * (-((n : ℝ) - 1) - k)) := by
      field_simp
      ring
    simp only [ContinuousLinearMap.flip_apply, map_add, map_smul, hA]
    module
  · rfl

end CliffordAnalysis
