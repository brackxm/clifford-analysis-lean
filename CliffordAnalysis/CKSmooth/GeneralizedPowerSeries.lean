/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.GeneralizedPower
public import CliffordAnalysis.Harmonic.WeightedAlmansi
public import CliffordAnalysis.Harmonic.DerivativeConvergence

/-!
# The generalized powers as series in `x₀`

[DSS92, III.2.3, Remarks 2.3.2 (6), (2.12), pp. 324–325]: with
`x^α Pₖ = |x|^α (cos(πα/2) + ω sin(πα/2)) Pₖ(x)` and
`(−x)^α Pₖ = |x|^α (cos(πα/2) − ω sin(πα/2)) Pₖ(x)` on `ℝⁿ ∖ {0}`, `ω = x/|x|`, `Pₖ` homogeneous monogenic of degree `k`, written together as
`(Ix)^α Pₖ` (`ixPower`), and `G_k(α) = αI + (k + (n − 1)/2)(I + J)`, `I = diag(1, −1)`,
`J = ((0, 1), (−1, 0))` (`generalizedPowerMatrixG`):

* `smoothDirac_ixPower_zero`, `smoothDirac_ixPower_one`, `smoothDirac_ixPower` — **`∂ₓ` on the
  powers**: `∂ₓ(x^α Pₖ) = −α x^{α−1} Pₖ − (2k + n − 1) cos(π(α − 1)/2) |x|^{α−1} Pₖ`, its
  `(−x)^α` companion, and in matrix form `∂ₓ[(Ix)^α Pₖ] = −G_k(α)(Ix)^{α−1} Pₖ` [p. 324];
* `smoothDirac_iterate_ixPower` — **by iteration**,
  `∂ₓʲ[(Ix)^α Pₖ] = (−1)ʲ G_k(α) G_k(α − 1) ⋯ G_k(α − j + 1)(Ix)^{α−j} Pₖ` [p. 325];
* `ixGeneralizedPower`, `ixGeneralizedPower_zero`, `eqOn_ixGeneralizedPower` — `CK((Ix)^α Pₖ)`: row
  `0` is the generalized power function `X_k^α Pₖ` (`CKSmooth/GeneralizedPower.lean`), row `1` the
  CK extension of `(−x)^α Pₖ`, both unique;
* `hasSum_ixGeneralizedPower`, `hasSum_generalizedPower` — **(2.12)**:
  `CK((Ix)^α Pₖ)(x₀, x) = ∑ⱼ G_k(α) ⋯ G_k(α − j + 1)/j! x₀ʲ (Ix)^{α−j} Pₖ(x)` for `|x₀| < |x|`;
  `hasSum_iterate_smoothDirac_ixGeneralizedPower` — the same as `exp(−x₀ ∂ₓ)[(Ix)^α Pₖ]`,
  `∑ⱼ (−x₀)ʲ/j! ∂ₓʲ[(Ix)^α Pₖ](x)`.

## The argument

Every function in sight is a pair `T_β(c, d) = c |x|^β Pₖ + d |x|^{β−1} x Pₖ` (`axialPairPower`).
From `∂ₓ |x|^β = β |x|^{β−2} x` (`smoothDirac_rpow_smul_apply`), `∂ₓ(x Pₖ) = −(n + 2k) Pₖ` and
`x² = −|x|²`, `−∂ₓ T_β(c, d) = T_{β−1}((n + 2k + β − 1) d, −β c)` (`smoothDirac_axialPairPower`);
the rows of `(Ix)^β` are `(cos(πβ/2), ± sin(πβ/2))` (`ixPowCoeff`), and on them this step is
`G_k(β)` (`axialPairStep_vecMul_ixPowCoeff`), by `cos(π(β − 1)/2) = sin(πβ/2)`,
`sin(π(β − 1)/2) = −cos(πβ/2)`. For (2.12) the existing hypergeometric series of the inner and
outer generalized powers in `t = x₀²/|x|²` are reread as power series in `x₀`
(`hasSum_innerGeneralizedPower`, `hasSum_outerGeneralizedPower`): their coefficients `(Aₗ, 0)`,
`(0, Bₗ)` and `(0, A'ₗ)`, `(C'ₗ, 0)` at even and odd `j` are exactly the iterated steps divided by
`j!` (`axialPairIter_inner`, `axialPairIter_outer`), the step being their recursion. So the source's
series `exp(−x₀ ∂ₓ)` is summed, and converges on the whole of `{|x₀| < |x|}`.

The series are stated through the coordinate isomorphism `euclideanCliffordCoordinateEquiv`, the
algebra carrying no topology of its own. The source's `Pₖ` is complex-valued; here it is
`Cl_{0,n}`-valued and `m = n`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Real
open scoped Matrix

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The matrices `I`, `J`, `G_k(α)` and the coefficient rows of `(Ix)^β` -/

section Matrices

/-- `I = diag(1, −1)` [DSS92, III.2.3, Remarks 2.3.2 (6), p. 324]. -/
def generalizedPowerMatrixI : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- `J = ((0, 1), (−1, 0))` [DSS92, III.2.3, Remarks 2.3.2 (6), p. 324]. -/
def generalizedPowerMatrixJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- `G_k(α) = αI + (k + (n − 1)/2)(I + J)` [DSS92, III.2.3, Remarks 2.3.2 (6), p. 324], the
source's `m` being the dimension `n` of `x`. -/
def generalizedPowerMatrixG (n k : ℕ) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  α • generalizedPowerMatrixI + ((k : ℝ) + ((n : ℝ) - 1) / 2) •
      (generalizedPowerMatrixI + generalizedPowerMatrixJ)

/-- The product `G_k(α) G_k(α − 1) ⋯ G_k(α − j + 1)` [DSS92, III.2.3, Remarks 2.3.2 (6), (2.12),
p. 325]; the empty product for `j = 0`. -/
def generalizedPowerMatrixProd (n k : ℕ) (α : ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 1
  | j + 1 => generalizedPowerMatrixProd n k α j * generalizedPowerMatrixG n k (α - j)

/-- The entries of `G_k(α)`: `((α + K, K), (−K, −(α + K)))`, `K = k + (n − 1)/2`. -/
theorem generalizedPowerMatrixG_eq (n k : ℕ) (α : ℝ) : generalizedPowerMatrixG n k α =
    !![α + ((k : ℝ) + ((n : ℝ) - 1) / 2), (k : ℝ) + ((n : ℝ) - 1) / 2;
      -((k : ℝ) + ((n : ℝ) - 1) / 2), -(α + ((k : ℝ) + ((n : ℝ) - 1) / 2))] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [generalizedPowerMatrixG, generalizedPowerMatrixI, generalizedPowerMatrixJ]; try ring)

/-- The coefficient rows of `(Ix)^β`: `x^β = |x|^β (cos(πβ/2) + ω sin(πβ/2))` and
`(−x)^β = |x|^β (cos(πβ/2) − ω sin(πβ/2))` [DSS92, III.2.3, (2.7), (2.8), pp. 322–323], read in
the pair `(|x|^β, |x|^{β−1} x)`. -/
def ixPowCoeff (β : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![cos (π * β / 2), sin (π * β / 2); cos (π * β / 2), -sin (π * β / 2)]

/-- The step `(c, d) ↦ ((ν + β − 1) d, −β c)`: `−D` of `c |x|^β Pₖ + d |x|^{β−1} x Pₖ` is
the pair at `β − 1` with these coefficients, `ν = n + 2k` (`smoothDirac_axialPairPower`). -/
def axialPairStep (ν β : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(ν + β - 1) * v 1, -(β * v 0)]

/-- The iterated step: `(−D)ʲ` on the pairs, from `β = α` down to `β = α − j + 1`. -/
def axialPairIter (ν α : ℝ) (v : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => v
  | j + 1 => axialPairStep ν (α - j) (axialPairIter ν α v j)

/-- The step is linear. -/
theorem axialPairStep_add_smul (ν β a b : ℝ) (v w : Fin 2 → ℝ) :
    axialPairStep ν β (a • v + b • w) = a • axialPairStep ν β v + b • axialPairStep ν β w := by
  ext m
  fin_cases m <;> simp [axialPairStep] <;> ring

/-- The iterated step is linear. -/
theorem axialPairIter_add_smul (ν α a b : ℝ) (v w : Fin 2 → ℝ) (j : ℕ) :
    axialPairIter ν α (a • v + b • w) j =
      a • axialPairIter ν α v j + b • axialPairIter ν α w j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [axialPairIter, ih, axialPairStep_add_smul]; rfl

/-- **`G_k(β)` is the step on the coefficient rows of `(Ix)^β`** [DSS92, III.2.3, Remarks 2.3.2 (6),
p. 324]: for every row vector `c`, the step applied to `c (Ix)^β` is `c G_k(β) (Ix)^{β−1}`;
the trigonometric content is `cos(π(β − 1)/2) = sin(πβ/2)`, `sin(π(β − 1)/2) = −cos(πβ/2)`. -/
theorem axialPairStep_vecMul_ixPowCoeff (n k : ℕ) (β : ℝ) (c : Fin 2 → ℝ) :
    axialPairStep ((n : ℝ) + 2 * k) β (c ᵥ* ixPowCoeff β) =
      (c ᵥ* generalizedPowerMatrixG n k β) ᵥ* ixPowCoeff (β - 1) := by
  have h1 : cos (π * (β - 1) / 2) = sin (π * β / 2) := by
    rw [show π * (β - 1) / 2 = π * β / 2 - π / 2 by ring, cos_sub_pi_div_two]
  have h2 : sin (π * (β - 1) / 2) = -cos (π * β / 2) := by
    rw [show π * (β - 1) / 2 = π * β / 2 - π / 2 by ring, sin_sub_pi_div_two]
  rw [generalizedPowerMatrixG_eq]
  ext m
  fin_cases m <;>
    simp [axialPairStep, ixPowCoeff, Matrix.vecMul, dotProduct, Fin.sum_univ_two, h1, h2] <;> ring

/-- **The iterated step on the rows of `(Ix)^α` is the product `G_k(α) ⋯ G_k(α − j + 1)`**. -/
theorem axialPairIter_vecMul_ixPowCoeff (n k : ℕ) (α : ℝ) (c : Fin 2 → ℝ) (j : ℕ) :
    axialPairIter ((n : ℝ) + 2 * k) α (c ᵥ* ixPowCoeff α) j =
      (c ᵥ* generalizedPowerMatrixProd n k α j) ᵥ* ixPowCoeff (α - j) := by
  induction j with
  | zero => simp [axialPairIter, generalizedPowerMatrixProd]
  | succ j ih =>
    rw [axialPairIter, ih, axialPairStep_vecMul_ixPowCoeff, generalizedPowerMatrixProd]
    push_cast
    simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc, sub_sub]

end Matrices

/-! ## `∂ₓ` on the pairs `c |x|^β Pₖ + d |x|^{β−1} x Pₖ` -/

section Dirac

/-- The pair `c |x|^β Pₖ(x) + d |x|^{β−1} x Pₖ(x)`, `(c, d) = v`, `|x|^β = (|x|²)^{β/2}`. -/
def axialPairPower (β : ℝ) (v : Fin 2 → ℝ) (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  v 0 • (euclideanNormSq x ^ (β / 2) • cliffordPolynomialRealize n P x) +
    v 1 • (euclideanNormSq x ^ ((β - 1) / 2) •
      (CliffordAlgebra.ι (euclideanQuadraticForm n) x * cliffordPolynomialRealize n P x))

/-- The pair is homogeneous in its coefficients. -/
theorem axialPairPower_smul (β c : ℝ) (v : Fin 2 → ℝ) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) : axialPairPower β (c • v) P x = c • axialPairPower β v P x := by
  simp only [axialPairPower, Pi.smul_apply, smul_eq_mul]
  module

/-- The pair is additive in its coefficients. -/
theorem axialPairPower_add (β : ℝ) (v w : Fin 2 → ℝ) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    axialPairPower β (v + w) P x = axialPairPower β v P x + axialPairPower β w P x := by
  simp only [axialPairPower, Pi.add_apply]
  module

/-- The pair of a row combination is the combination of the pairs. -/
theorem axialPairPower_vecMul (β : ℝ) (c : Fin 2 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ)
    (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    axialPairPower β (c ᵥ* M) P x = ∑ l, c l • axialPairPower β (M l) P x := by
  simp only [axialPairPower, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  module

/-- The pair is smooth off the origin. -/
theorem cliffordSmoothOn_axialPairPower (β : ℝ) (v : Fin 2 → ℝ) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    CliffordSmoothOn (axialPairPower β v P) {0}ᶜ := by
  obtain ⟨-, hmono⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hQ := polynomialMonogenic_realize_smoothMonogenic hmono
  have h1 := ((hQ.1.cliffordSmoothOn {0}ᶜ).rpow_smul (fun y hy => hy) (β / 2)).real_smul (v 0)
  have h2 := (((cliffordSmooth_smoothPosition hQ.1).cliffordSmoothOn {0}ᶜ).rpow_smul
    (fun y hy => hy) ((β - 1) / 2)).real_smul (v 1)
  exact h1.add h2

/-- **`∂ₓ` on the pairs** at `x ≠ 0`, `Pₖ` homogeneous monogenic of degree `k`:
`∂ₓ(c |x|^β Pₖ + d |x|^{β−1} x Pₖ) = −((n + 2k + β − 1) d |x|^{β−1} Pₖ − β c |x|^{β−2} x Pₖ)`,
from `∂ₓ |x|^β = β |x|^{β−2} x` and `∂ₓ(x Pₖ) = −(n + 2k) Pₖ`, `x² = −|x|²`. -/
theorem smoothDirac_axialPairPower {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) (β : ℝ)
    (v : Fin 2 → ℝ) :
    smoothDirac (axialPairPower β v P) x =
      -axialPairPower (β - 1) (axialPairStep ((n : ℝ) + 2 * k) β v) P x := by
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hQ := polynomialMonogenic_realize_smoothMonogenic hmono
  set Q := cliffordPolynomialRealize n P
  have hO : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  have hx' : x ∈ ({0}ᶜ : Set (EuclideanPoint n)) := hx
  have hX := cliffordSmooth_smoothPosition hQ.1
  have h1 := (hQ.1.cliffordSmoothOn {0}ᶜ).rpow_smul (fun y hy => hy) (β / 2)
  have h2 := (hX.cliffordSmoothOn {0}ᶜ).rpow_smul (fun y hy => hy) ((β - 1) / 2)
  have hs : 0 < euclideanNormSq x := by
    rcases (euclideanSqNorm_nonneg x).lt_or_eq with h | h
    · exact h
    · exact absurd (euclideanSqNorm_eq_zero_iff.1 h.symm) hx
  have hDX : smoothDirac (smoothPosition Q) x = (-((n : ℝ) + 2 * k)) • Q x := by
    have h := smoothDirac_smoothPosition_add (x := x) ((hQ.1.differentiable (by simp)) x)
    rw [hQ.2, Pi.zero_apply, mul_zero, add_zero,
      smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hhom] at h
    rw [h]
    module
  have hfun : axialPairPower β v P = fun y =>
      v 0 • (euclideanNormSq y ^ (β / 2) • Q y) +
        v 1 • (euclideanNormSq y ^ ((β - 1) / 2) • smoothPosition Q y) := rfl
  rw [hfun, smoothDirac_add_apply ((h1.real_smul _).differentiableAt hO hx')
      ((h2.real_smul _).differentiableAt hO hx'),
    smoothDirac_const_smul_apply (h1.differentiableAt hO hx'),
    smoothDirac_const_smul_apply (h2.differentiableAt hO hx'),
    smoothDirac_rpow_smul_apply hx ((hQ.1.differentiable (by simp)) x),
    smoothDirac_rpow_smul_apply hx ((hX.differentiable (by simp)) x), hQ.2, hDX]
  simp only [smoothPosition, axialPairPower, axialPairStep, Pi.zero_apply, smul_zero, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul,
    show (β - 1 - 1) / 2 = β / 2 - 1 by ring,
    Real.rpow_sub_one hs.ne' ((β - 1) / 2)]
  have hs' : euclideanNormSq x ≠ 0 := hs.ne'
  simp only [euclideanSqNorm, smul_smul]
  rw [show 2 * ((β - 1) / 2) * (euclideanNormSq x ^ ((β - 1) / 2) / euclideanNormSq x) *
      -euclideanNormSq x = -((β - 1) * euclideanNormSq x ^ ((β - 1) / 2)) by field_simp]
  module

/-- **`(Ix)^β Pₖ`** [DSS92, III.2.3, (2.7), Remarks 2.3.2 (4), (6), pp. 322–324]: row `0` is
`x^β Pₖ = |x|^β (cos(πβ/2) + ω sin(πβ/2)) Pₖ`, row `1` is
`(−x)^β Pₖ = |x|^β (cos(πβ/2) − ω sin(πβ/2)) Pₖ`, `ω = x/|x|`. -/
def ixPower (β : ℝ) (P : CliffordPolynomial n) (i : Fin 2) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  axialPairPower β (ixPowCoeff β i) P x

/-- Row `0` of `(Ix)^β Pₖ` is the generalized power on `x₀ = 0`: `x^β Pₖ`. -/
theorem ixPower_zero (β : ℝ) (k : ℕ) (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    ixPower β P 0 x = generalizedPower β k P (0, x) := by
  rw [generalizedPower_zero_fst, ixPower, axialPairPower]
  simp only [ixPowCoeff, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, mul_smul]

/-- `x^β Pₖ + (−x)^β Pₖ = 2 cos(πβ/2) |x|^β Pₖ`. -/
theorem ixPower_zero_add_one (β : ℝ) (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    ixPower β P 0 x + ixPower β P 1 x =
      (2 * cos (π * β / 2) * euclideanNormSq x ^ (β / 2)) • cliffordPolynomialRealize n P x := by
  simp only [ixPower, axialPairPower, ixPowCoeff, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  module

/-- **`∂ₓ[(Ix)^β Pₖ] = −G_k(β)(Ix)^{β−1} Pₖ`** [DSS92, III.2.3, Remarks 2.3.2 (6), p. 324], at
`x ≠ 0`, `Pₖ` homogeneous monogenic of degree `k`. -/
theorem smoothDirac_ixPower {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) (β : ℝ)
    (i : Fin 2) :
    smoothDirac (ixPower β P i) x = -∑ l, generalizedPowerMatrixG n k β i l •
        ixPower (β - 1) P l x := by
  have hrow : ixPowCoeff β i = Pi.single i 1 ᵥ* ixPowCoeff β := by
    rw [Matrix.single_one_vecMul]; rfl
  have hfun : ixPower β P i = axialPairPower β (Pi.single i 1 ᵥ* ixPowCoeff β) P := by
    funext y; rw [ixPower, ← hrow]
  rw [hfun, smoothDirac_axialPairPower hP hx, axialPairStep_vecMul_ixPowCoeff,
    axialPairPower_vecMul, Matrix.single_one_vecMul]
  rfl

/-- **`∂ₓ(x^α Pₖ) = −α x^{α−1} Pₖ − (2k + n − 1) cos(π(α − 1)/2) |x|^{α−1} Pₖ`**
[DSS92, III.2.3, Remarks 2.3.2 (6), p. 324], at `x ≠ 0`. -/
theorem smoothDirac_ixPower_zero {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) (α : ℝ) :
    smoothDirac (ixPower α P 0) x = (-α) • ixPower (α - 1) P 0 x -
      ((2 * k + n - 1) * cos (π * (α - 1) / 2) * euclideanNormSq x ^ ((α - 1) / 2)) •
        cliffordPolynomialRealize n P x := by
  rw [smoothDirac_ixPower hP hx, Fin.sum_univ_two, generalizedPowerMatrixG_eq]
  have h := ixPower_zero_add_one (α - 1) P x
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [show (2 * (k : ℝ) + n - 1) * cos (π * (α - 1) / 2) * euclideanNormSq x ^ ((α - 1) / 2) =
    ((k : ℝ) + ((n : ℝ) - 1) / 2) * (2 * cos (π * (α - 1) / 2) *
      euclideanNormSq x ^ ((α - 1) / 2)) by ring, mul_smul, ← h]
  module

/-- **`∂ₓ((−x)^α Pₖ) = α (−x)^{α−1} Pₖ + (k + (n − 1)/2)(x^{α−1} + (−x)^{α−1}) Pₖ`**
[DSS92, III.2.3, Remarks 2.3.2 (6), p. 324], at `x ≠ 0`. -/
theorem smoothDirac_ixPower_one {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) (α : ℝ) :
    smoothDirac (ixPower α P 1) x = α • ixPower (α - 1) P 1 x +
      ((k : ℝ) + ((n : ℝ) - 1) / 2) • (ixPower (α - 1) P 0 x + ixPower (α - 1) P 1 x) := by
  rw [smoothDirac_ixPower hP hx, Fin.sum_univ_two, generalizedPowerMatrixG_eq]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  module

/-- **`∂ₓʲ` on the pairs** at `x ≠ 0`: `(−1)ʲ` times the pair at `β − j` with the iterated step. -/
theorem smoothDirac_iterate_axialPairPower {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (β : ℝ) (v : Fin 2 → ℝ) (j : ℕ)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac^[j] (axialPairPower β v P) x =
      ((-1 : ℝ) ^ j) • axialPairPower (β - j) (axialPairIter ((n : ℝ) + 2 * k) β v j) P x := by
  induction j generalizing x with
  | zero => simp [axialPairIter]
  | succ j ih =>
    have heq : smoothDirac^[j] (axialPairPower β v P) =ᶠ[𝓝 x] fun y =>
        ((-1 : ℝ) ^ j) • axialPairPower (β - j) (axialPairIter ((n : ℝ) + 2 * k) β v j) P y :=
      Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hx) fun y hy => ih hy
    rw [Function.iterate_succ_apply', smoothDirac_congr_of_eventuallyEq heq,
      smoothDirac_const_smul_apply ((cliffordSmoothOn_axialPairPower _ _ hP).differentiableAt
        isOpen_compl_singleton hx), smoothDirac_axialPairPower hP hx, axialPairIter, pow_succ]
    push_cast
    rw [sub_sub, smul_neg, ← neg_smul, ← mul_neg_one]

/-- **`∂ₓʲ[(Ix)^α Pₖ] = (−1)ʲ G_k(α) G_k(α − 1) ⋯ G_k(α − j + 1) (Ix)^{α−j} Pₖ`**
[DSS92, III.2.3, Remarks 2.3.2 (6), p. 325], at `x ≠ 0`. -/
theorem smoothDirac_iterate_ixPower {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (α : ℝ) (i : Fin 2) (j : ℕ)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    smoothDirac^[j] (ixPower α P i) x =
      ((-1 : ℝ) ^ j) • ∑ l, generalizedPowerMatrixProd n k α j i l • ixPower (α - j) P l x := by
  have hrow : ixPowCoeff α i = Pi.single i 1 ᵥ* ixPowCoeff α := by
    rw [Matrix.single_one_vecMul]; rfl
  have hfun : ixPower α P i = axialPairPower α (Pi.single i 1 ᵥ* ixPowCoeff α) P := by
    funext y; rw [ixPower, ← hrow]
  rw [hfun, smoothDirac_iterate_axialPairPower hP α _ j hx, axialPairIter_vecMul_ixPowCoeff,
    axialPairPower_vecMul, Matrix.single_one_vecMul]
  rfl

end Dirac

/-! ## The Taylor coefficients in `x₀` -/

section Coefficients

/-- The step commutes with real multiples. -/
theorem axialPairStep_smul (ν β c : ℝ) (v : Fin 2 → ℝ) :
    axialPairStep ν β (c • v) = c • axialPairStep ν β v := by
  ext m
  fin_cases m <;> simp [axialPairStep] <;> ring

/-- The normalized iterates `w_j = (j!)⁻¹ (−∂ₓ)ʲ` satisfy `w_{j+1} = (j + 1)⁻¹ step(w_j)`. -/
theorem axialPairIter_succ_factorial (ν α : ℝ) (v : Fin 2 → ℝ) (j : ℕ) :
    (((j + 1).factorial : ℝ))⁻¹ • axialPairIter ν α v (j + 1) =
      ((j : ℝ) + 1)⁻¹ •
        axialPairStep ν (α - j) (((j.factorial : ℝ))⁻¹ • axialPairIter ν α v j) := by
  rw [axialPairIter, axialPairStep_smul, smul_smul, Nat.factorial_succ]
  push_cast
  rw [mul_inv]

/-- **The `x₀`-Taylor coefficients of `CK(|x|^α Pₖ)`**: the normalized iterates from `(1, 0)` are
`(Aₗ, 0)` at `j = 2l` and `(0, Bₗ)` at `j = 2l + 1`, the coefficients of the inner generalized
power (`generalizedPowerCoeff`, `generalizedPowerCoeffB`). -/
theorem axialPairIter_inner (α ν : ℝ) (l : ℕ) :
    (((2 * l).factorial : ℝ))⁻¹ • axialPairIter ν α ![1, 0] (2 * l) =
        ![generalizedPowerCoeff α ν l, 0] ∧
      (((2 * l + 1).factorial : ℝ))⁻¹ • axialPairIter ν α ![1, 0] (2 * l + 1) =
        ![0, generalizedPowerCoeffB α ν l] := by
  have hodd : ∀ l : ℕ,
      (((2 * l).factorial : ℝ))⁻¹ • axialPairIter ν α ![1, 0] (2 * l) =
          ![generalizedPowerCoeff α ν l, 0] →
      (((2 * l + 1).factorial : ℝ))⁻¹ • axialPairIter ν α ![1, 0] (2 * l + 1) =
        ![0, generalizedPowerCoeffB α ν l] := by
    intro l h
    rw [axialPairIter_succ_factorial, h]
    ext m
    fin_cases m
    · simp [axialPairStep, generalizedPowerCoeffB]
    · simp [axialPairStep, generalizedPowerCoeffB]; ring
  induction l with
  | zero =>
    have h0 : (((2 * 0).factorial : ℝ))⁻¹ • axialPairIter ν α ![1, 0] (2 * 0) =
        ![generalizedPowerCoeff α ν 0, 0] := by
      simp [axialPairIter, generalizedPowerCoeff_zero]
    exact ⟨h0, hodd 0 h0⟩
  | succ l ih =>
    have he : (((2 * (l + 1)).factorial : ℝ))⁻¹ • axialPairIter ν α ![1, 0] (2 * (l + 1)) =
        ![generalizedPowerCoeff α ν (l + 1), 0] := by
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, axialPairIter_succ_factorial, ih.2,
        generalizedPowerCoeff_succ]
      have h1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (l : ℝ) + 2) ≠ 0 := by positivity
      ext m
      fin_cases m
      · simp [axialPairStep, generalizedPowerCoeffB]
        rw [show 2 * (l : ℝ) + 1 + 1 = 2 * l + 2 by ring]
        field_simp
        ring
      · simp [axialPairStep, generalizedPowerCoeffB]
    exact ⟨he, hodd _ he⟩

/-- **The `x₀`-Taylor coefficients of `CK(|x|^{α−1} x Pₖ)`**: the normalized iterates from
`(0, 1)` are `(0, A'ₗ)` at `j = 2l` and `(C'ₗ, 0)` at `j = 2l + 1`, the coefficients of the outer
generalized power of exponent `α − 1` and weight `ν + 2` (`generalizedPowerCoeff`,
`generalizedPowerCoeffC`). -/
theorem axialPairIter_outer (α ν : ℝ) (l : ℕ) :
    (((2 * l).factorial : ℝ))⁻¹ • axialPairIter ν α ![0, 1] (2 * l) =
        ![0, generalizedPowerCoeff (α - 1) (ν + 2) l] ∧
      (((2 * l + 1).factorial : ℝ))⁻¹ • axialPairIter ν α ![0, 1] (2 * l + 1) =
        ![generalizedPowerCoeffC (α - 1) (ν + 2) l, 0] := by
  have hodd : ∀ l : ℕ,
      (((2 * l).factorial : ℝ))⁻¹ • axialPairIter ν α ![0, 1] (2 * l) =
        ![0, generalizedPowerCoeff (α - 1) (ν + 2) l] →
      (((2 * l + 1).factorial : ℝ))⁻¹ • axialPairIter ν α ![0, 1] (2 * l + 1) =
        ![generalizedPowerCoeffC (α - 1) (ν + 2) l, 0] := by
    intro l h
    rw [axialPairIter_succ_factorial, h]
    ext m
    fin_cases m
    · simp [axialPairStep, generalizedPowerCoeffC]; ring
    · simp [axialPairStep, generalizedPowerCoeffC]
  induction l with
  | zero =>
    have h0 : (((2 * 0).factorial : ℝ))⁻¹ • axialPairIter ν α ![0, 1] (2 * 0) =
        ![0, generalizedPowerCoeff (α - 1) (ν + 2) 0] := by
      simp [axialPairIter, generalizedPowerCoeff_zero]
    exact ⟨h0, hodd 0 h0⟩
  | succ l ih =>
    have he : (((2 * (l + 1)).factorial : ℝ))⁻¹ • axialPairIter ν α ![0, 1] (2 * (l + 1)) =
        ![0, generalizedPowerCoeff (α - 1) (ν + 2) (l + 1)] := by
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, axialPairIter_succ_factorial, ih.2,
        generalizedPowerCoeff_succ]
      have h1 : (2 * (l : ℝ) + 1) ≠ 0 := by positivity
      have h2 : (2 * (l : ℝ) + 2) ≠ 0 := by positivity
      ext m
      fin_cases m
      · simp [axialPairStep, generalizedPowerCoeffC]
      · simp [axialPairStep, generalizedPowerCoeffC]
        rw [show 2 * (l : ℝ) + 1 + 1 = 2 * l + 2 by ring]
        field_simp
        ring
    exact ⟨he, hodd _ he⟩

end Coefficients

/-! ## The CK extensions of the pairs and of `(Ix)^α Pₖ` -/

section Extensions

/-- `v₀ CK(|x|^α Pₖ) + v₁ CK(|x|^{α−1} x Pₖ)`, the inner and outer generalized powers: the CK
extension of the pair `v₀ |x|^α Pₖ + v₁ |x|^{α−1} x Pₖ` on `{|x₀| < |x|}`. -/
def axialPairGeneralizedPower (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) (v : Fin 2 → ℝ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  v 0 • innerGeneralizedPower α k P p + v 1 • outerGeneralizedPower (α - 1) k P p

/-- On `x₀ = 0` it is the pair. -/
theorem axialPairGeneralizedPower_zero_fst (α : ℝ) (k : ℕ) (P : CliffordPolynomial n)
    (v : Fin 2 → ℝ)
    (x : EuclideanPoint n) : axialPairGeneralizedPower α k P v (0, x) = axialPairPower α v P x := by
  rw [axialPairGeneralizedPower, innerGeneralizedPower_zero_fst, outerGeneralizedPower_zero_fst,
      axialPairPower]

/-- It is monogenic on `{(x₀, x) : |x₀| < |x|}`. -/
theorem smoothCKMonogenicOnNhd_axialPairGeneralizedPower (α : ℝ) (v : Fin 2 → ℝ) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    SmoothCKMonogenicOnNhd (axialPairGeneralizedPower α k P v)
        (axialDomain n generalizedPowerDomain) := by
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  have hQ := polynomialMonogenic_realize_smoothMonogenic hmono
  have hE := smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hhom
  have h₁ := smoothCKMonogenicOnNhd_smoothAxialMul (lam := (k : ℝ))
    ((axialCauchyRiemannOn_generalizedPower α ((n : ℝ) + 2 * (k : ℝ))).const_mul
        isOpen_generalizedPowerDomain
      (contDiffOn_generalizedPowerA _ _) (contDiffOn_generalizedPowerB _ _) (v 0))
    isOpen_generalizedPowerDomain (contDiffOn_const.mul (contDiffOn_generalizedPowerA _ _))
    (contDiffOn_const.mul (contDiffOn_generalizedPowerB _ _)) hQ hE
  have h := axialCauchyRiemannOn_generalizedPowerOuter (α - 1) ((n : ℝ) + 2 * (k : ℝ) + 2)
  rw [add_sub_cancel_right] at h
  have h₂ := smoothCKMonogenicOnNhd_smoothAxialMul (lam := (k : ℝ))
    (h.const_mul isOpen_generalizedPowerDomain (contDiffOn_generalizedPowerOuterA _ _)
        (contDiffOn_generalizedPowerA _ _)
      (v 1))
    isOpen_generalizedPowerDomain (contDiffOn_const.mul (contDiffOn_generalizedPowerOuterA _ _))
    (contDiffOn_const.mul (contDiffOn_generalizedPowerA _ _)) hQ hE
  have hsum := h₁.add (isOpen_axialDomain isOpen_generalizedPowerDomain) h₂
  convert hsum using 1
  funext p
  rw [axialPairGeneralizedPower, smoothAxialMul_const_mul, smoothAxialMul_const_mul,
      innerGeneralizedPower,
    outerGeneralizedPower]

/-- **`CK((Ix)^α Pₖ)`** [DSS92, III.2.3, Theorem 2.3.1, Remarks 2.3.2 (4), (6), pp. 322–325]:
row `0` is the generalized power `X_k^α Pₖ`, the CK extension of `x^α Pₖ`
(`ixGeneralizedPower_zero`); row `1` is the CK extension of `(−x)^α Pₖ`,
`cos(πα/2) CK(|x|^α Pₖ) − sin(πα/2) CK(|x|^{α−1} x Pₖ)`. -/
def ixGeneralizedPower (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) (i : Fin 2)
    (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  axialPairGeneralizedPower α k P (ixPowCoeff α i) p

/-- Row `0` of `CK((Ix)^α Pₖ)` is the generalized power function `X_k^α Pₖ`. -/
theorem ixGeneralizedPower_zero (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) :
    ixGeneralizedPower α k P 0 = generalizedPower α k P := by
  funext p
  simp [ixGeneralizedPower, axialPairGeneralizedPower, ixPowCoeff, generalizedPower]

/-- On `x₀ = 0`, `CK((Ix)^α Pₖ)` is `(Ix)^α Pₖ`. -/
theorem ixGeneralizedPower_zero_fst (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) (i : Fin 2)
    (x : EuclideanPoint n) : ixGeneralizedPower α k P i (0, x) = ixPower α P i x :=
  axialPairGeneralizedPower_zero_fst α k P _ x

/-- `CK((Ix)^α Pₖ)` is monogenic on `{(x₀, x) : |x₀| < |x|}`. -/
theorem smoothCKMonogenicOnNhd_ixGeneralizedPower (α : ℝ) (i : Fin 2) {k : ℕ}
    {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    SmoothCKMonogenicOnNhd (ixGeneralizedPower α k P i) (axialDomain n generalizedPowerDomain) :=
  smoothCKMonogenicOnNhd_axialPairGeneralizedPower α _ hP

/-- **`CK((Ix)^α Pₖ)` is the CK extension of `(Ix)^α Pₖ`**, `n ≥ 1` [DSS92, III.2.3, Theorem 2.3.1,
Remarks 2.3.2 (4), pp. 322–323]: a smooth solution of `(∂₀ + D) G = 0` on a connected open
`Ω ⊆ {|x₀| < |x|}` meeting `x₀ = 0` with `G(0, x) = (Ix)^α Pₖ(x)` there is `CK((Ix)^α Pₖ)`. -/
theorem eqOn_ixGeneralizedPower (hn : 1 ≤ n) (α : ℝ) (i : Fin 2) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hΩD : Ω ⊆ axialDomain n generalizedPowerDomain)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hG : SmoothCKMonogenicOnNhd G Ω)
    {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ Ω) (hp₀0 : p₀.1 = 0)
    (hbd : ∀ p ∈ Ω, p.1 = 0 → G p = ixPower α P i p.2) :
    EqOn G (ixGeneralizedPower α k P i) Ω :=
  eqOn_of_smoothCKMonogenicOnNhd hn hΩ hΩc hG ((smoothCKMonogenicOnNhd_ixGeneralizedPower α i
      hP).mono hΩD)
    hΩ subset_rfl hp₀ hp₀0 fun p hp hp0 => by
      rw [hbd p hp hp0]
      obtain ⟨t, x⟩ := p
      simp only at hp0
      subst hp0
      rw [ixGeneralizedPower_zero_fst]

end Extensions

/-! ## The series in `x₀` -/

section Series

/-- Coordinates of a real combination of two fixed elements. -/
theorem hasSum_coordinate_smul_add {a b : ℕ → ℝ} {A B : ℝ} (ha : HasSum a A) (hb : HasSum b B)
    (U V : EuclideanCliffordAlgebra n) :
    HasSum (fun j => euclideanCliffordCoordinateEquiv n (a j • U + b j • V))
      (euclideanCliffordCoordinateEquiv n (A • U + B • V)) := by
  simp only [map_add, map_smul]
  exact (ha.smul_const _).add (hb.smul_const _)

/-- A multiple of a pair, in the basis `Pₖ(x)`, `x Pₖ(x)`. -/
theorem smul_axialPairPower (c β : ℝ) (w : Fin 2 → ℝ) (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    c • axialPairPower β w P x =
      (c * w 0 * euclideanSqNorm x ^ (β / 2)) • cliffordPolynomialRealize n P x +
        (c * w 1 * euclideanSqNorm x ^ ((β - 1) / 2)) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) x * cliffordPolynomialRealize n P x) := by
  simp only [axialPairPower, euclideanSqNorm]
  module

/-- `x₀^{2l} s^{(γ − 2l)/2} = s^{γ/2} (x₀²/s)ˡ` for `s > 0`. -/
theorem pow_mul_rpow_eq {s : ℝ} (hs : 0 < s) (x₀ γ : ℝ) (l : ℕ) :
    x₀ ^ (2 * l) * s ^ ((γ - 2 * l) / 2) = s ^ (γ / 2) * (x₀ ^ 2 / s) ^ l := by
  rw [show (γ - 2 * l) / 2 = γ / 2 - l by ring, Real.rpow_sub hs, Real.rpow_natCast, div_pow,
    ← pow_mul]
  field_simp

/-- **The `x₀`-series of `CK(|x|^α Pₖ)`** on `{|x₀| < |x|}`: the coefficient of `x₀ʲ` is the pair
at `α − j` with the normalized iterate `(j!)⁻¹ (−∂ₓ)ʲ` of `(1, 0)`. -/
theorem hasSum_innerGeneralizedPower (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) {x₀ : ℝ}
    {x : EuclideanPoint n} (h : (x₀, x) ∈ axialDomain n generalizedPowerDomain) :
    HasSum (fun j : ℕ => euclideanCliffordCoordinateEquiv n (x₀ ^ j • axialPairPower (α - j)
        (((j.factorial : ℝ))⁻¹ • axialPairIter ((n : ℝ) + 2 * k) α ![1, 0] j) P x))
      (euclideanCliffordCoordinateEquiv n (innerGeneralizedPower α k P (x₀, x))) := by
  obtain ⟨hs, hx₀⟩ := mem_axialDomain_generalizedPowerDomain.1 h
  have ht : |x₀ ^ 2 / euclideanSqNorm x| < 1 :=
    abs_div_lt_one_of_mem_generalizedPowerDomain (q := (x₀, euclideanSqNorm x)) ⟨hs, hx₀⟩
  have hA := ((absSummableOnUnit_generalizedPowerCoeff α ((n : ℝ) + 2 * k)).summable ht).hasSum
  have hB := ((absSummableOnUnit_generalizedPowerCoeffB α ((n : ℝ) + 2 * k)).summable ht).hasSum
  simp only [smul_axialPairPower]
  rw [innerGeneralizedPower, smoothAxialMul_apply]
  refine hasSum_coordinate_smul_add ?_ ?_ _ _
  · rw [← add_zero (generalizedPowerA _ _ _)]
    refine HasSum.even_add_odd ?_ ?_
    · convert hA.mul_left (euclideanSqNorm x ^ (α / 2)) using 1
      funext l
      rw [(axialPairIter_inner α _ l).1]
      simp only [Matrix.cons_val_zero]
      push_cast
      rw [mul_comm _ (generalizedPowerCoeff _ _ _), mul_assoc, pow_mul_rpow_eq hs]
      ring
      rfl
    · convert hasSum_zero using 1
      funext l
      rw [(axialPairIter_inner α _ l).2]
      simp
  · rw [← zero_add (generalizedPowerB _ _ _)]
    refine HasSum.even_add_odd ?_ ?_
    · convert hasSum_zero using 1
      funext l
      rw [(axialPairIter_inner α _ l).1]
      simp
    · convert hB.mul_left (x₀ * euclideanSqNorm x ^ (α / 2 - 1)) using 1
      funext l
      rw [(axialPairIter_inner α _ l).2]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      have := pow_mul_rpow_eq hs x₀ (α - 2) l
      rw [show (α - 2) / 2 = α / 2 - 1 by ring] at this
      rw [show (α - (2 * l + 1) - 1) / 2 = (α - 2 - 2 * l) / 2 by ring, pow_succ]
      linear_combination (x₀ * generalizedPowerCoeffB α _ l) * this
      rfl

/-- **The `x₀`-series of `CK(|x|^{α−1} x Pₖ)`** on `{|x₀| < |x|}`: the coefficient of `x₀ʲ` is the
pair at `α − j` with the normalized iterate `(j!)⁻¹ (−∂ₓ)ʲ` of `(0, 1)`. -/
theorem hasSum_outerGeneralizedPower (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) {x₀ : ℝ}
    {x : EuclideanPoint n} (h : (x₀, x) ∈ axialDomain n generalizedPowerDomain) :
    HasSum (fun j : ℕ => euclideanCliffordCoordinateEquiv n (x₀ ^ j • axialPairPower (α - j)
        (((j.factorial : ℝ))⁻¹ • axialPairIter ((n : ℝ) + 2 * k) α ![0, 1] j) P x))
      (euclideanCliffordCoordinateEquiv n (outerGeneralizedPower (α - 1) k P (x₀, x))) := by
  obtain ⟨hs, hx₀⟩ := mem_axialDomain_generalizedPowerDomain.1 h
  have ht : |x₀ ^ 2 / euclideanSqNorm x| < 1 :=
    abs_div_lt_one_of_mem_generalizedPowerDomain (q := (x₀, euclideanSqNorm x)) ⟨hs, hx₀⟩
  have hA := ((absSummableOnUnit_generalizedPowerCoeff (α - 1) ((n : ℝ) + 2 * k + 2)).summable
      ht).hasSum
  have hC := ((absSummableOnUnit_generalizedPowerCoeffC (α - 1) ((n : ℝ) + 2 * k + 2)).summable
      ht).hasSum
  have hpow := pow_mul_rpow_eq hs x₀ (α - 1)
  simp only [smul_axialPairPower]
  rw [outerGeneralizedPower, smoothAxialMul_apply]
  refine hasSum_coordinate_smul_add ?_ ?_ _ _
  · rw [← zero_add (generalizedPowerOuterA _ _ _)]
    refine HasSum.even_add_odd ?_ ?_
    · convert hasSum_zero using 1
      funext l
      rw [(axialPairIter_outer α _ l).1]
      simp
    · convert hC.mul_left (x₀ * euclideanSqNorm x ^ ((α - 1) / 2)) using 1
      funext l
      rw [(axialPairIter_outer α _ l).2]
      simp only [Matrix.cons_val_zero]
      push_cast
      rw [show (α - (2 * l + 1)) / 2 = (α - 1 - 2 * l) / 2 by ring, pow_succ]
      linear_combination (x₀ * generalizedPowerCoeffC (α - 1) ((n : ℝ) + 2 * k + 2) l) * hpow l
      rfl
  · rw [← add_zero (generalizedPowerA _ _ _)]
    refine HasSum.even_add_odd ?_ ?_
    · convert hA.mul_left (euclideanSqNorm x ^ ((α - 1) / 2)) using 1
      funext l
      rw [(axialPairIter_outer α _ l).1]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      rw [show (α - 2 * l - 1) / 2 = (α - 1 - 2 * l) / 2 by ring]
      linear_combination (generalizedPowerCoeff (α - 1) ((n : ℝ) + 2 * k + 2) l) * hpow l
      rfl
    · convert hasSum_zero using 1
      funext l
      rw [(axialPairIter_outer α _ l).2]
      simp

/-- **The `x₀`-series of the CK extension of a pair** on `{|x₀| < |x|}`:
`CK(T_α(v))(x₀, x) = ∑ⱼ x₀ʲ/j! T_{α−j}((−∂ₓ)ʲ v)(x)`, the iterated step standing for `(−∂ₓ)ʲ`
(`smoothDirac_iterate_axialPairPower`); in Clifford coordinates. -/
theorem hasSum_axialPairGeneralizedPower (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) (v : Fin 2 → ℝ)
    {x₀ : ℝ} {x : EuclideanPoint n} (h : (x₀, x) ∈ axialDomain n generalizedPowerDomain) :
    HasSum (fun j : ℕ => euclideanCliffordCoordinateEquiv n ((x₀ ^ j / j.factorial) •
        axialPairPower (α - j) (axialPairIter ((n : ℝ) + 2 * k) α v j) P x))
      (euclideanCliffordCoordinateEquiv n (axialPairGeneralizedPower α k P v (x₀, x))) := by
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext m
    fin_cases m <;> simp
  have h₀ := (hasSum_innerGeneralizedPower α k P h).const_smul (v 0)
  have h₁ := (hasSum_outerGeneralizedPower α k P h).const_smul (v 1)
  convert h₀.add h₁ using 1
  · funext j
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [← axialPairPower_smul]
    rw [← axialPairPower_add]
    congr 1
    conv_lhs => rw [hv, axialPairIter_add_smul]
    ext m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [axialPairGeneralizedPower, map_add, map_smul, map_smul]

/-- **(2.12): `CK((Ix)^α Pₖ)(x₀, x) = ∑ⱼ G_k(α) ⋯ G_k(α − j + 1)/j! x₀ʲ (Ix)^{α−j} Pₖ(x)`**
[DSS92, III.2.3, Remarks 2.3.2 (6), (2.12), p. 325], on `{|x₀| < |x|}`, in Clifford coordinates;
row `i` of the vector identity. -/
theorem hasSum_ixGeneralizedPower (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) (i : Fin 2) {x₀ : ℝ}
    {x : EuclideanPoint n} (h : (x₀, x) ∈ axialDomain n generalizedPowerDomain) :
    HasSum (fun j : ℕ => euclideanCliffordCoordinateEquiv n ((x₀ ^ j / j.factorial) •
        ∑ l, generalizedPowerMatrixProd n k α j i l • ixPower (α - j) P l x))
      (euclideanCliffordCoordinateEquiv n (ixGeneralizedPower α k P i (x₀, x))) := by
  have hrow : ixPowCoeff α i = Pi.single i 1 ᵥ* ixPowCoeff α := by
    rw [Matrix.single_one_vecMul]; rfl
  convert hasSum_axialPairGeneralizedPower α k P (ixPowCoeff α i) h using 1
  · funext j
    rw [hrow, axialPairIter_vecMul_ixPowCoeff, axialPairPower_vecMul, Matrix.single_one_vecMul]
    rfl
  · rfl

/-- **(2.12) for the generalized power function**: `X_k^α Pₖ(x₀, x) =
∑ⱼ x₀ʲ/j! (G_k(α) ⋯ G_k(α − j + 1))₀ₗ (Ix)^{α−j}_l Pₖ(x)` [DSS92, III.2.3, Remarks 2.3.2 (6),
(2.12), p. 325], on `{|x₀| < |x|}`, in Clifford coordinates. -/
theorem hasSum_generalizedPower (α : ℝ) (k : ℕ) (P : CliffordPolynomial n) {x₀ : ℝ}
    {x : EuclideanPoint n} (h : (x₀, x) ∈ axialDomain n generalizedPowerDomain) :
    HasSum (fun j : ℕ => euclideanCliffordCoordinateEquiv n ((x₀ ^ j / j.factorial) •
        ∑ l, generalizedPowerMatrixProd n k α j 0 l • ixPower (α - j) P l x))
      (euclideanCliffordCoordinateEquiv n (generalizedPower α k P (x₀, x))) := by
  rw [← ixGeneralizedPower_zero]
  exact hasSum_ixGeneralizedPower α k P 0 h

/-- **`CK((Ix)^α Pₖ) = exp(−x₀ ∂ₓ)[(Ix)^α Pₖ]`** [DSS92, III.2.3, Remarks 2.3.2 (6), (2.12),
p. 325; I.0.2.13 as cited there]: on `{|x₀| < |x|}`,
`CK((Ix)^α Pₖ)(x₀, x) = ∑ⱼ (−x₀)ʲ/j! ∂ₓʲ[(Ix)^α Pₖ](x)`, in Clifford coordinates. -/
theorem hasSum_iterate_smoothDirac_ixGeneralizedPower {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (α : ℝ) (i : Fin 2) {x₀ : ℝ}
    {x : EuclideanPoint n} (h : (x₀, x) ∈ axialDomain n generalizedPowerDomain) :
    HasSum (fun j : ℕ => euclideanCliffordCoordinateEquiv n (((-x₀) ^ j / j.factorial) •
        smoothDirac^[j] (ixPower α P i) x))
      (euclideanCliffordCoordinateEquiv n (ixGeneralizedPower α k P i (x₀, x))) := by
  have hx : x ≠ 0 := fun h0 => by
    have := (mem_axialDomain_generalizedPowerDomain.1 h).1
    simp [h0, euclideanNormSq] at this
  convert hasSum_ixGeneralizedPower α k P i h using 1
  funext j
  rw [smoothDirac_iterate_ixPower hP α i j hx, smul_smul, div_mul_eq_mul_div, ← mul_pow,
    neg_mul_neg, mul_one]

end Series

end CliffordAnalysis
