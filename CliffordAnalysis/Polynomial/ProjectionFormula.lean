/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Projection

/-!
# Operator formulas for the homogeneous monogenic projection

The harmonic Fischer projection can be written directly using the Dirac and
position operators.  This module records a division-free identity first and
then the normalized real-scalar formula.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- On a degree-`k+1` harmonic polynomial, the monogenic projection satisfies
the division-free operator identity
`(2k+n) π_M(h) = (2k+n) h + X (D h)`. -/
theorem homogeneousHarmonicMonogenicProjection_scaled_formula
    {n k : ℕ} (hn : 0 < n)
    (h : HomogeneousHarmonicPolynomial n (k + 1)) :
    (2 * k + n) •
        (homogeneousHarmonicMonogenicProjectionLinearMap hn h).1 =
      (2 * k + n) • h.1 +
        polynomialPosition (polynomialDirac h.1) := by
  let m : HomogeneousMonogenicPolynomial n (k + 1) :=
    homogeneousHarmonicMonogenicProjectionLinearMap hn h
  let p : HomogeneousMonogenicPolynomial n k :=
    homogeneousHarmonicPositionCoefficientLinearMap hn h
  have hrec : h.1 = m.1 + polynomialPosition p.1 := by
    simpa [m, p] using homogeneousHarmonic_eq_monogenicProjection_add_position hn h
  have hmMono : PolynomialMonogenic m.1 :=
    ((mem_homogeneousMonogenicSubmodule m.1).mp m.2).2
  have hmD : polynomialDirac m.1 = 0 := by
    simpa [PolynomialMonogenic] using hmMono
  have hpD := polynomialDirac_polynomialPosition_homogeneousMonogenic p
  have hD :
      polynomialDirac h.1 = -((2 * k + n) • p.1) := by
    calc
      polynomialDirac h.1 =
          polynomialDirac (m.1 + polynomialPosition p.1) := by rw [hrec]
      _ = polynomialDiracLinearMap
          (m.1 + polynomialPosition p.1) := by
            exact (polynomialDiracLinearMap_apply _).symm
      _ = polynomialDiracLinearMap m.1 +
          polynomialDiracLinearMap (polynomialPosition p.1) := by
            rw [map_add]
      _ = polynomialDirac m.1 +
          polynomialDirac (polynomialPosition p.1) := by
            rw [polynomialDiracLinearMap_apply,
              polynomialDiracLinearMap_apply]
      _ = -((2 * k + n) • p.1) := by
            rw [hmD, hpD, zero_add]
  have hXD :
      polynomialPosition (polynomialDirac h.1) =
        -((2 * k + n) • polynomialPosition p.1) := by
    rw [hD]
    change polynomialPositionLinearMap (-((2 * k + n) • p.1)) =
      -((2 * k + n) • polynomialPositionLinearMap p.1)
    rw [map_neg, map_nsmul]
  change
    (2 * k + n) • m.1 =
      (2 * k + n) • h.1 +
        polynomialPosition (polynomialDirac h.1)
  rw [hXD, hrec, nsmul_add]
  abel

/-- Normalized harmonic monogenic projection formula
`π_M(h) = h + (2k+n)⁻¹ X(Dh)` for degree `k+1`. -/
theorem homogeneousHarmonicMonogenicProjection_formula
    {n k : ℕ} (hn : 0 < n)
    (h : HomogeneousHarmonicPolynomial n (k + 1)) :
    (homogeneousHarmonicMonogenicProjectionLinearMap hn h).1 =
      h.1 + (((2 * k + n : ℕ) : ℝ)⁻¹) •
        polynomialPosition (polynomialDirac h.1) := by
  let a : ℕ := 2 * k + n
  have haNat : 0 < a := by
    dsimp [a]
    omega
  have ha : (a : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt haNat)
  have hscaled :=
    homogeneousHarmonicMonogenicProjection_scaled_formula hn h
  change
    a • (homogeneousHarmonicMonogenicProjectionLinearMap hn h).1 =
      a • h.1 + polynomialPosition (polynomialDirac h.1) at hscaled
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at hscaled
  have hinv := congrArg
    (fun z : CliffordPolynomial n => ((a : ℝ)⁻¹) • z) hscaled
  have hformula :
      (homogeneousHarmonicMonogenicProjectionLinearMap hn h).1 =
        h.1 + ((a : ℝ)⁻¹) •
          polynomialPosition (polynomialDirac h.1) := by
    simpa [smul_add, smul_smul, ha] using hinv
  simpa [a, Nat.cast_add, Nat.cast_mul] using hformula

/-- The degree-wise homogeneous monogenic projection has the same explicit
operator formula after the finite harmonic projection in positive degree. -/
theorem homogeneousMonogenicProjection_formula_succ
    {n k : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n (k + 1)) :
    (homogeneousMonogenicProjectionLinearMap hn (k + 1) f).1 =
      (homogeneousHarmonicProjectionLinearMap hn f).1 +
        (((2 * k + n : ℕ) : ℝ)⁻¹) •
          polynomialPosition
            (polynomialDirac (homogeneousHarmonicProjectionLinearMap hn f).1) := by
  change
    (homogeneousHarmonicMonogenicProjectionLinearMap hn
      (homogeneousHarmonicProjectionLinearMap hn f)).1 = _
  exact homogeneousHarmonicMonogenicProjection_formula hn
    (homogeneousHarmonicProjectionLinearMap hn f)

end CliffordAnalysis
