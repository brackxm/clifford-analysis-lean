/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.ProjectionStructure

/-!
# Fischer compatibility of the homogeneous monogenic projection

The degree-wise monogenic projector is exactly the leading (`s = 0`)
monogenic coefficient in the classical homogeneous Fischer expansion.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- The canonical monogenic projector is the zeroth coefficient of the
classical position-power Fischer expansion. -/
theorem homogeneousMonogenicProjection_eq_fischerCoefficient_zero
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    (homogeneousMonogenicProjectionLinearMap hn d f).1 =
      homogeneousCliffordFischerPositionCoefficient hn f 0 := by
  rw [show 0 = 2 * 0 by omega,
    homogeneousCliffordFischerPositionCoefficient_even]
  unfold homogeneousCliffordFischerPositionPair
  simp only [pow_zero, one_smul]
  let raw := homogeneousCliffordFischerMonogenicPair hn f 0
  have hj : 0 ∈ Finset.range (d / 2 + 1) := by simp
  have hspec := homogeneousCliffordFischerMonogenicPair_spec hn f hj
  cases d with
  | zero =>
      have hfMono : f.1 ∈ homogeneousMonogenicSubmodule n 0 :=
        mem_homogeneousMonogenicSubmodule_zero f.2
      let m : HomogeneousMonogenicPolynomial n 0 := ⟨f.1, hfMono⟩
      have hfHarm : PolynomialHarmonic f.1 := homogeneousMonogenic_harmonic m
      have hproj : homogeneousHarmonicProjection n 0 f.1 = f.1 :=
        homogeneousHarmonicProjection_eq_self_of_harmonic hfHarm
      have hp0 : raw.2 = 0 := hspec.2.1 (by simp)
      have hrec := hspec.2.2.2
      have hraw : raw.1 = f.1 := by
        change homogeneousHarmonicProjection n 0 f.1 =
          raw.1 + polynomialPosition raw.2 at hrec
        rw [hproj, hp0] at hrec
        simpa [polynomialPosition] using hrec.symm
      change f.1 = raw.1
      exact hraw.symm
  | succ k =>
      let h : HomogeneousHarmonicPolynomial n (k + 1) :=
        homogeneousHarmonicProjectionLinearMap hn f
      let m : HomogeneousMonogenicPolynomial n (k + 1) :=
        homogeneousHarmonicMonogenicProjectionLinearMap hn h
      let p : HomogeneousMonogenicPolynomial n k :=
        homogeneousHarmonicPositionCoefficientLinearMap hn h
      let rm : HomogeneousMonogenicPolynomial n (k + 1) :=
        ⟨raw.1, by simpa [raw] using hspec.1⟩
      let rp : HomogeneousMonogenicPolynomial n k :=
        ⟨raw.2, by
          have hp := hspec.2.2.1 (Nat.succ_pos k)
          simpa [raw] using hp⟩
      have hCanonical : h.1 = rm.1 + polynomialPosition rp.1 := by
        change homogeneousHarmonicProjection n (k + 1) f.1 =
          raw.1 + polynomialPosition raw.2
        simpa [homogeneousHarmonicFischerComponent,
          homogeneousHarmonicFischerRemainderChain, raw] using hspec.2.2.2
      have hProjected : h.1 = m.1 + polynomialPosition p.1 := by
        simpa [m, p] using homogeneousHarmonic_eq_monogenicProjection_add_position hn h
      have hEq :
          rm.1 + polynomialPosition rp.1 =
            m.1 + polynomialPosition p.1 := hCanonical.symm.trans hProjected
      obtain ⟨hm, hp⟩ :=
        homogeneousHarmonic_monogenic_add_polynomialPosition_unique hn hEq
      have hmVal : rm.1 = m.1 := congrArg Subtype.val hm
      change m.1 = raw.1
      simpa [rm] using hmVal.symm

/-- A homogeneous polynomial lies in the canonical projector kernel exactly
when its leading monogenic Fischer coefficient vanishes. -/
theorem homogeneousMonogenicProjection_mem_ker_iff_fischerCoefficient_zero
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    f ∈ LinearMap.ker (homogeneousMonogenicProjectionLinearMap hn d) ↔
      homogeneousCliffordFischerPositionCoefficient hn f 0 = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hf
    have hval := congrArg Subtype.val hf
    have hproj := homogeneousMonogenicProjection_eq_fischerCoefficient_zero hn f
    exact hproj.symm.trans hval
  · intro hf
    apply Subtype.ext
    change (homogeneousMonogenicProjectionLinearMap hn d f).1 = 0
    rw [homogeneousMonogenicProjection_eq_fischerCoefficient_zero hn f, hf]

end CliffordAnalysis
