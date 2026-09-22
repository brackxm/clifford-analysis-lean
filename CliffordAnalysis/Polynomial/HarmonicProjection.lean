/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.RadiusPower

/-!
# The homogeneous harmonic projection

The harmonic projection of a homogeneous Clifford polynomial is built from the
explicit coefficient recursion `2(j+1)(2(d - 2(j+1)) + n + 2j)`.  This file also
fixes the submodule of homogeneous harmonic polynomials.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Harmonic projection coefficients -/

/-- The radial-Laplacian coefficient attached to the `(j+1)`st correction
term for a degree-`d` homogeneous polynomial. -/
def harmonicProjectionDenominator (n d j : ℕ) : ℕ :=
  2 * (j + 1) * (2 * (d - 2 * (j + 1)) + n + 2 * j)

/-- The denominator in the harmonic-projection recurrence is positive in
positive dimension. -/
private theorem harmonicProjectionDenominator_pos
    {n : ℕ} (hn : 0 < n) (d j : ℕ) :
    0 < harmonicProjectionDenominator n d j := by
  unfold harmonicProjectionDenominator
  exact Nat.mul_pos
    (Nat.mul_pos (by norm_num) (Nat.succ_pos j))
    (by omega)

/-- Coefficients of the finite harmonic projector. They are normalized by
`c₀ = 1` and recursively chosen to cancel adjacent Laplacian terms. -/
def harmonicProjectionCoefficient (n d : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 =>
      -harmonicProjectionCoefficient n d j /
        (harmonicProjectionDenominator n d j : ℝ)

/-- Defining equation of `harmonicProjectionCoefficient` at `0`; true by `rfl`.  That the
coefficients do cancel adjacent Laplacian terms is proved downstream, not here. -/
@[simp]
theorem harmonicProjectionCoefficient_zero
    (n d : ℕ) :
    harmonicProjectionCoefficient n d 0 = 1 :=
  rfl

/-- Defining equation of `harmonicProjectionCoefficient` at a successor; true by `rfl`. -/
@[simp]
theorem harmonicProjectionCoefficient_succ
    (n d j : ℕ) :
    harmonicProjectionCoefficient n d (j + 1) =
      -harmonicProjectionCoefficient n d j /
        (harmonicProjectionDenominator n d j : ℝ) :=
  rfl

/-- The recursive projector coefficients cancel the radial correction
coefficient from the iterated Laplacian formula. -/
private theorem harmonicProjectionCoefficient_mul_denominator
    {n : ℕ} (hn : 0 < n) (d j : ℕ) :
    harmonicProjectionCoefficient n d (j + 1) *
        (harmonicProjectionDenominator n d j : ℝ) =
      -harmonicProjectionCoefficient n d j := by
  have hNat :
      harmonicProjectionDenominator n d j ≠ 0 :=
    ne_of_gt (harmonicProjectionDenominator_pos hn d j)
  have hReal :
      (harmonicProjectionDenominator n d j : ℝ) ≠ 0 := by
    exact_mod_cast hNat
  rw [harmonicProjectionCoefficient_succ]
  exact div_mul_cancel₀ _ hReal

/-- Adjacent coefficients in the harmonic-projector sum cancel. -/
private theorem harmonicProjectionCoefficient_add_next
    {n : ℕ} (hn : 0 < n) (d j : ℕ) :
    harmonicProjectionCoefficient n d j +
        harmonicProjectionCoefficient n d (j + 1) *
          (harmonicProjectionDenominator n d j : ℝ) =
      0 := by
  rw [harmonicProjectionCoefficient_mul_denominator hn d j]
  abel


/-- The `j`th radial-Laplacian summand in the degree-`d` harmonic
projector. -/
def harmonicProjectionTerm
    (n d j : ℕ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  harmonicProjectionCoefficient n d j •
    polynomialRadiusPower j (polynomialLaplacianPower j f)

@[simp]
theorem harmonicProjectionTerm_zero
    (n d : ℕ) (f : CliffordPolynomial n) :
    harmonicProjectionTerm n d 0 f = f := by
  simp [harmonicProjectionTerm]

/-- The boundary term left after telescoping the first projector summands. -/
def harmonicProjectionRemainder
    (n d j : ℕ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  harmonicProjectionCoefficient n d j •
    polynomialRadiusPower j (polynomialLaplacianPower (j + 1) f)

@[simp]
theorem harmonicProjectionRemainder_zero
    (n d : ℕ) (f : CliffordPolynomial n) :
    harmonicProjectionRemainder n d 0 f =
      polynomialLaplacian f := by
  simp [harmonicProjectionRemainder]

/-- Applying the Laplacian to the next projector summand is the difference
of two consecutive boundary remainders. -/
private theorem polynomialLaplacian_harmonicProjectionTerm_succ
    {n d : ℕ} (hn : 0 < n) (j : ℕ) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    polynomialLaplacian (harmonicProjectionTerm n d (j + 1) f) =
      harmonicProjectionRemainder n d (j + 1) f -
        harmonicProjectionRemainder n d j f := by
  have hDegree :
      polynomialLaplacianPower (j + 1) f ∈
        homogeneousCliffordSubmodule n (d - 2 * (j + 1)) :=
    polynomialLaplacianPower_mem_homogeneous (j + 1) hf
  have hCommute :=
    polynomialLaplacian_radiusPower_succ_of_homogeneous j hDegree
  rw [← polynomialLaplacianPower_succ (j + 1) f] at hCommute
  have hCommute' :
      polynomialLaplacian
          (polynomialRadiusPower (j + 1)
            (polynomialLaplacianPower (j + 1) f)) =
        polynomialRadiusPower (j + 1)
            (polynomialLaplacianPower (j + 2) f) +
          harmonicProjectionDenominator n d j •
            polynomialRadiusPower j
              (polynomialLaplacianPower (j + 1) f) := by
    simpa [harmonicProjectionDenominator, Nat.add_assoc] using hCommute
  unfold harmonicProjectionTerm
  rw [polynomialLaplacian_real_smul, hCommute', smul_add,
    ← Nat.cast_smul_eq_nsmul ℝ (harmonicProjectionDenominator n d j),
    smul_smul, harmonicProjectionCoefficient_mul_denominator hn d j]
  simp [harmonicProjectionRemainder, sub_eq_add_neg, Nat.add_assoc]

/-- Every term that occurs in the finite degree-`d` harmonic projector
remains homogeneous of degree `d`. -/
private theorem harmonicProjectionTerm_mem_homogeneous
    {n d j : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    (hj : 2 * j ≤ d) :
    harmonicProjectionTerm n d j f ∈
      homogeneousCliffordSubmodule n d := by
  have hLaplacian :=
    polynomialLaplacianPower_mem_homogeneous j hf
  have hRadial :=
    polynomialRadiusPower_mem_homogeneous j hLaplacian
  have hRadial' :
      polynomialRadiusPower j (polynomialLaplacianPower j f) ∈
        homogeneousCliffordSubmodule n d := by
    simpa only [Nat.sub_add_cancel hj] using hRadial
  change
    harmonicProjectionCoefficient n d j •
        polynomialRadiusPower j (polynomialLaplacianPower j f) ∈
      (homogeneousCliffordSubmodule n d).restrictScalars ℝ
  exact
    ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).smul_mem
      (harmonicProjectionCoefficient n d j) hRadial'

/-- The finite radial-Laplacian formula for the harmonic projection of a
degree-`d` homogeneous polynomial. -/
def homogeneousHarmonicProjection
    (n d : ℕ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  Finset.sum (Finset.range (d / 2 + 1))
    (fun j => harmonicProjectionTerm n d j f)

/-- The finite harmonic projector preserves homogeneous degree. -/
theorem homogeneousHarmonicProjection_mem_homogeneous
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    homogeneousHarmonicProjection n d f ∈
      homogeneousCliffordSubmodule n d := by
  unfold homogeneousHarmonicProjection
  apply Submodule.sum_mem
  intro j hj
  apply harmonicProjectionTerm_mem_homogeneous hf
  have hj' : j < d / 2 + 1 := Finset.mem_range.mp hj
  have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
  have hsplit := Nat.mod_add_div d 2
  omega

/-- The Laplacian of the first `m+1` projector summands telescopes to a
single boundary remainder. -/
private theorem polynomialLaplacian_harmonicProjection_partialSum
    {n d : ℕ} (hn : 0 < n) (m : ℕ) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    polynomialLaplacian
        (Finset.sum (Finset.range (m + 1))
          (fun j => harmonicProjectionTerm n d j f)) =
      harmonicProjectionRemainder n d m f := by
  induction m with
  | zero =>
      simp [harmonicProjectionRemainder]
  | succ m ih =>
      rw [Finset.sum_range_succ,
        polynomialLaplacian_add, ih,
        polynomialLaplacian_harmonicProjectionTerm_succ hn m hf]
      abel

/-- In positive dimension, the finite projection of a homogeneous polynomial
is harmonic. -/
theorem homogeneousHarmonicProjection_harmonic
    {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    PolynomialHarmonic (homogeneousHarmonicProjection n d f) := by
  unfold PolynomialHarmonic homogeneousHarmonicProjection
  rw [polynomialLaplacian_harmonicProjection_partialSum hn (d / 2) hf]
  unfold harmonicProjectionRemainder
  rw [polynomialLaplacianPower_half_add_one_eq_zero hf,
    polynomialRadiusPower_zero_value, smul_zero]

/-- Iterating the radial Laplacian identity on a degree-`d` homogeneous
harmonic polynomial gives the classical closed coefficient. -/
private theorem polynomialLaplacian_radiusPower_succ_of_harmonic
    {n d : ℕ} (j : ℕ) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    (hHarmonic : PolynomialHarmonic f) :
    polynomialLaplacian (polynomialRadiusPower (j + 1) f) =
      (2 * (j + 1) * (2 * d + n + 2 * j)) •
        polynomialRadiusPower j f := by
  induction j with
  | zero =>
      rw [polynomialRadiusPower_succ, polynomialRadiusPower_zero,
        polynomialLaplacian_radiusSquared_of_homogeneous hf, hHarmonic]
      have hzero : polynomialRadiusSquared (n := n) 0 = 0 := by
        change polynomialRadiusSquaredLinearMap 0 = 0
        rw [map_zero]
      rw [hzero, zero_add, ← mul_nsmul']
      congr 1
  | succ j ih =>
      rw [polynomialRadiusPower_succ]
      have hDegree :
          polynomialRadiusPower (j + 1) f ∈
            homogeneousCliffordSubmodule n (d + 2 * (j + 1)) :=
        polynomialRadiusPower_mem_homogeneous (j + 1) hf
      rw [polynomialLaplacian_radiusSquared_of_homogeneous hDegree, ih]
      have hMap :
          polynomialRadiusSquared
              ((2 * (j + 1) * (2 * d + n + 2 * j)) •
                polynomialRadiusPower j f) =
            (2 * (j + 1) * (2 * d + n + 2 * j)) •
              polynomialRadiusPower (j + 1) f := by
        change polynomialRadiusSquaredLinearMap
            ((2 * (j + 1) * (2 * d + n + 2 * j)) •
              polynomialRadiusPower j f) = _
        rw [map_nsmul]
        rfl
      rw [hMap]
      change
        (2 * (j + 1) * (2 * d + n + 2 * j)) •
            polynomialRadiusPower (j + 1) f +
          2 •
            ((2 * (d + 2 * (j + 1)) + n) •
              polynomialRadiusPower (j + 1) f) =
        (2 * (j + 1 + 1) * (2 * d + n + 2 * (j + 1))) •
          polynomialRadiusPower (j + 1) f
      rw [← mul_nsmul', ← add_nsmul]
      have hCoefficient :
          2 * (j + 1) * (2 * d + n + 2 * j) +
              2 * (2 * (d + 2 * (j + 1)) + n) =
            2 * (j + 1 + 1) * (2 * d + n + 2 * (j + 1)) := by
        ring
      rw [hCoefficient]

/-! ### Homogeneous harmonic polynomials -/

/-- The real submodule of degree-`k` homogeneous harmonic Clifford polynomials. -/
def homogeneousHarmonicSubmodule (n k : ℕ) :
    Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousCliffordSubmodule n k).restrictScalars ℝ ⊓
    LinearMap.ker ((polynomialLaplacianLinearMap (n := n)).restrictScalars ℝ)

/-- A degree-`k` homogeneous harmonic Clifford polynomial in `n` variables: an element of
`homogeneousHarmonicSubmodule n k`, bundled with its membership proof. -/
abbrev HomogeneousHarmonicPolynomial (n k : ℕ) :=
  ↥(homogeneousHarmonicSubmodule n k)

/-- Membership unfolding: `homogeneousHarmonicSubmodule n k` is *defined* as the
intersection of the degree-`k` homogeneous piece with `ker Δ`, and `PolynomialHarmonic`
as `Δ f = 0`, so the proof only unfolds both definitions. -/
@[simp]
theorem mem_homogeneousHarmonicSubmodule
    {n k : ℕ} (f : CliffordPolynomial n) :
    f ∈ homogeneousHarmonicSubmodule n k ↔
      f ∈ homogeneousCliffordSubmodule n k ∧ PolynomialHarmonic f := by
  simp [homogeneousHarmonicSubmodule, PolynomialHarmonic]

end CliffordAnalysis
