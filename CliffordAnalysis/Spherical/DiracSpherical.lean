/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.Polar
public import CliffordAnalysis.Smooth.Euler
public import CliffordAnalysis.Spherical.Restriction

/-!
# The spherical form of the Dirac operator

[BDS82, 8.7, p. 49]: in spherical coordinates `x = rω`, `D = ω (∂_r + Γ/r)`, `Γ` the spherical Dirac
(Cauchy–Riemann) operator. Here `Γ f = −x D f − E f` (`smoothAngular`), so `x D f = −(E + Γ) f`, and
multiplying by `x`, `x² = −|x|²`, gives `D f = |x|^{−2} x (E + Γ) f`; with `E = r ∂_r` this is the
source's form.

## Main results

* `smoothDirac_eq_ι_mul_add` — `D f = |x|^{−2} x (E + Γ) f` off the origin.
* `smoothDirac_eq_ω_mul` — **`D = ω (∂_r + Γ/r)`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- `x² = −|x|²` in `Cl_{0,n}`. -/
theorem ι_mul_ι_self_eq_neg_sq_euclideanNorm (x : EuclideanPoint n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      -(euclideanNorm x ^ 2) • (1 : EuclideanCliffordAlgebra n) := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum, sq_euclideanNorm,
    euclideanNormSq, Algebra.algebraMap_eq_smul_one]

/-- `D f = |x|^{−2} x (E + Γ) f` off the origin: `Γ = −x D − E` by definition and `x² = −|x|²`. -/
theorem smoothDirac_eq_ι_mul_add (x : EuclideanPoint n) (hx : x ≠ 0)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothDirac f x = (euclideanNorm x ^ 2)⁻¹ •
      (CliffordAlgebra.ι (euclideanQuadraticForm n) x * (smoothEuler f x + smoothAngular f x)) := by
  have hr : euclideanNorm x ≠ 0 := by
    intro h
    apply hx
    have h2 := sq_euclideanNorm x
    rw [h, sq, mul_zero] at h2
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1 h2.symm i
      (Finset.mem_univ i)
    simpa using this
  have hΓ : smoothEuler f x + smoothAngular f x =
      -(CliffordAlgebra.ι (euclideanQuadraticForm n) x * smoothDirac f x) := by
    simp only [smoothAngular]; abel
  rw [hΓ, mul_neg, ← mul_assoc, ι_mul_ι_self_eq_neg_sq_euclideanNorm, smul_mul_assoc, one_mul, neg_smul, neg_neg, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 hr), one_smul]

/-- **[BDKDE05b, (2.1)], p. 3**: `∂ = (ω/r)(E + Γ)` off the origin, `x = rω`. -/
theorem smoothDirac_eq_div_mul_euler_add_angular (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac f x = (euclideanNorm x)⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n)
      ((euclideanNorm x)⁻¹ • x) * (smoothEuler f x + smoothAngular f x)) := by
  rw [smoothDirac_eq_ι_mul_add x hx f, map_smul, smul_mul_assoc, smul_smul, ← mul_inv, ← sq]

/-- **The spherical form of the Dirac operator** [BDS82, 8.7, p. 49]: `D = ω (∂_r + Γ/r)` off the origin,
`ω = x/|x|`, `∂_r f(x) = Df(x)(ω)` the radial derivative, and `Γ` the spherical Dirac operator,
`E = r ∂_r`. -/
theorem smoothDirac_eq_ω_mul (x : EuclideanPoint n) (hx : x ≠ 0)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac f x = CliffordAlgebra.ι (euclideanQuadraticForm n) ((euclideanNorm x)⁻¹ • x) *
      ((euclideanCliffordCoordinateEquiv n).symm (fderiv ℝ (cliffordCoordinates f) x
          ((euclideanNorm x)⁻¹ • x)) + (euclideanNorm x)⁻¹ • smoothAngular f x) := by
  have hE : (euclideanCliffordCoordinateEquiv n).symm (fderiv ℝ (cliffordCoordinates f) x
      ((euclideanNorm x)⁻¹ • x)) = (euclideanNorm x)⁻¹ • smoothEuler f x := by
    rw [map_smul, ← cliffordCoordinates_smoothEuler_apply hf, map_smul, LinearEquiv.symm_apply_apply]
  rw [hE, ← smul_add, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq,
    smoothDirac_eq_ι_mul_add x hx f]
  congr 1
  rw [inv_pow]

end CliffordAnalysis
