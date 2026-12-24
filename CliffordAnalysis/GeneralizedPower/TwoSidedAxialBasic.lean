/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedAxial
public import CliffordAnalysis.Smooth.MultivectorDirac
public import CliffordAnalysis.Polynomial.RightFischerDirectSum

/-!
# The basic axial two-sided monogenic polynomials

[PSS17b, pp. 4, 10]. With `μₗ = (−1)ˡ(2l − m)` (`twoSidedMu m l`, the eigenvalue of
`a ↦ ∑ⱼ eⱼ a eⱼ` on the `l`-vectors) and `Pₖ,ₗ` a homogeneous left monogenic polynomial of degree
`k` with values in the `l`-vectors, the polynomials of [PSS17b, (17)]

`αₙ,ₗ |x|²ⁿ Pₖ,ₗ + |x|²ⁿ⁻² x Pₖ,ₗ x`, `αₙ,ₗ = −(2k + 2n + m − μₗ)/(2n)`   (`twoSidedAxialEven`),
`|x|²ⁿ (x Pₖ,ₗ + Pₖ,ₗ x)`   (`twoSidedAxialOdd`),

whose CK extensions are the axial two-sided monogenic polynomials of [PSS17b, Corollary 1].

* `sum_gen_mul_mul_gen_eq_twoSidedMu` — (8), `∑ⱼ eⱼ a eⱼ = μₗ a` on the `l`-vectors;
* `IsHomogeneousTwoSided.of_smoothMonogenic` — **an `l`-vector valued homogeneous left monogenic
  function is two-sided monogenic** [PSS17b, p. 4]: for an `l`-vector function left and right
  monogenicity coincide (`smoothDirac_eq_zero_iff_smoothRightDirac_eq_zero`);
* `isHomogeneousTwoSided_realize` — the same for a homogeneous monogenic Clifford polynomial with
  `l`-vector values;
* `ckRightDirac` — the right CK operator `f ↦ ∂ₓ₀f + ∑ⱼ (∂ₓⱼf) eⱼ` on CK polynomials, so that a CK
  polynomial is two-sided monogenic when `ckDirac f = 0` and `ckRightDirac f = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- **`μₗ = (−1)ˡ(2l − m)`** [PSS17b, (8)]: `∑ⱼ eⱼ a eⱼ = μₗ a` on the `l`-vectors. -/
def twoSidedMu (m l : ℕ) : ℝ := (-1) ^ l * (2 * l - m)

/-- **[PSS17b, (8)], p. 5**: `∑ⱼ eⱼ a eⱼ = μₗ a` for an `l`-vector `a`. -/
theorem sum_gen_mul_mul_gen_eq_twoSidedMu {l : ℕ} {a : EuclideanCliffordAlgebra m}
    (ha : a ∈ euclideanGrade m l) :
    ∑ j, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j) * a *
        CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j) = twoSidedMu m l • a := by
  rw [sum_gen_mul_mul_gen_of_mem_euclideanGrade ha, twoSidedMu]
  congr 1
  ring

/-- **`αₙ,ₗ |x|²ⁿ Pₖ,ₗ + |x|²ⁿ⁻² x Pₖ,ₗ x`**, `αₙ,ₗ = −(2k + 2n + m − μₗ)/(2n)` [PSS17b, (17)]; the
first family of Corollary 1, for `n ≥ 1`. -/
def twoSidedAxialEven (m k l n : ℕ) (P : CliffordPolynomial m) : CliffordPolynomial m :=
  (-((2 * k + 2 * n + m : ℝ) - twoSidedMu m l) / (2 * n)) •
      (polynomialRadiusSq^[n] P) +
    polynomialRadiusSq^[n - 1] (polynomialPosition (polynomialRightPosition P))

/-- **`|x|²ⁿ (x Pₖ,ₗ + Pₖ,ₗ x)`** [PSS17b, (17)]; the second family of Corollary 1. -/
def twoSidedAxialOdd (m n : ℕ) (P : CliffordPolynomial m) : CliffordPolynomial m :=
  polynomialRadiusSq^[n] (polynomialPosition P + polynomialRightPosition P)

/-- **The right CK operator** `f ↦ ∂ₓ₀f + ∑ⱼ (∂ₓⱼf) eⱼ` on CK polynomials, the generators
multiplying on the right. -/
def ckRightDirac (f : CKPolynomial m) : CKPolynomial m :=
  ckTimeDerivative f +
    ∑ i : Fin m, ckRightMul (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i))
      (ckSpatialPartialDerivative i f)

namespace IsHomogeneousTwoSided

/-- **An `l`-vector valued homogeneous left monogenic function is two-sided monogenic**
[PSS17b, p. 4]: from `∂ₓPₖ,ₗ = 0`, `0 = (∂ₓPₖ,ₗ)‾ = ±Pₖ,ₗ∂ₓ`; here through
`smoothDirac_eq_zero_iff_smoothRightDirac_eq_zero`. -/
theorem of_smoothMonogenic {k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : SmoothMonogenic P) (hhom : ∀ (t : ℝ) (x : EuclideanPoint m), P (t • x) = t ^ k • P x)
    (hgrade : ∀ x, P x ∈ euclideanGrade m l) : IsHomogeneousTwoSided k l P where
  smooth := hP.1
  dirac := hP.2
  rightDirac := funext fun x =>
    ((smoothDirac_eq_zero_iff_smoothRightDirac_eq_zero hgrade x).1).1 (congrFun hP.2 x)
  homogeneous := hhom
  grade := hgrade

end IsHomogeneousTwoSided

/-- A homogeneous monogenic Clifford polynomial of degree `k` with `l`-vector values realizes to
a homogeneous two-sided monogenic `l`-vector function. -/
theorem isHomogeneousTwoSided_realize {k l : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hgrade : ∀ x, cliffordPolynomialRealize m P x ∈ euclideanGrade m l) :
    IsHomogeneousTwoSided k l (cliffordPolynomialRealize m P) :=
  IsHomogeneousTwoSided.of_smoothMonogenic
    ⟨cliffordPolynomialRealize_smooth P, by
      rw [smoothDirac_cliffordPolynomialRealize, (mem_homogeneousMonogenicSubmodule P).1 hP |>.2,
        map_zero]⟩
    (cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule P).1 hP).1) hgrade

end CliffordAnalysis
