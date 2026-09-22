/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.FischerHarmonic

/-!
# Uniqueness of the iterated harmonic Fischer decomposition

The harmonic Fischer expansion of a homogeneous Clifford polynomial is unique,
component by component.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Uniqueness of the iterated harmonic Fischer decomposition -/

/-- The one-step harmonic/radial splitting is unique. -/
private theorem homogeneousHarmonic_add_radiusSquared_unique
    {n d : ℕ} (hn : 0 < n)
    {h h' q q' : CliffordPolynomial n}
    (hh : h ∈ homogeneousHarmonicSubmodule n (d + 2))
    (hh' : h' ∈ homogeneousHarmonicSubmodule n (d + 2))
    (hq : q ∈ homogeneousCliffordSubmodule n d)
    (hq' : q' ∈ homogeneousCliffordSubmodule n d)
    (heq : h + polynomialRadiusSquared q =
      h' + polynomialRadiusSquared q') :
    h = h' ∧ q = q' := by
  have hqdiff : q' - q ∈ homogeneousCliffordSubmodule n d :=
    (homogeneousCliffordSubmodule n d).sub_mem hq' hq
  have hhdiff : PolynomialHarmonic (h - h') := by
    exact ((mem_homogeneousHarmonicSubmodule (h - h')).mp
      ((homogeneousHarmonicSubmodule n (d + 2)).sub_mem hh hh')).2
  have hradSub :
      polynomialRadiusSquared (q' - q) =
        polynomialRadiusSquared q' - polynomialRadiusSquared q := by
    change polynomialRadiusSquaredLinearMap (q' - q) =
      polynomialRadiusSquaredLinearMap q' - polynomialRadiusSquaredLinearMap q
    rw [map_sub]
  have hdiff :
      h - h' = polynomialRadiusSquared (q' - q) := by
    rw [hradSub]
    calc
      h - h' =
          (h + polynomialRadiusSquared q) -
            (h' + polynomialRadiusSquared q) := by abel
      _ =
          (h' + polynomialRadiusSquared q') -
            (h' + polynomialRadiusSquared q) := by rw [heq]
      _ = polynomialRadiusSquared q' - polynomialRadiusSquared q := by abel
  have hradHarm : PolynomialHarmonic (polynomialRadiusSquared (q' - q)) := by
    rw [← hdiff]
    exact hhdiff
  have hqdiffZero :=
    eq_zero_of_radiusSquared_harmonic hn hqdiff hradHarm
  have hqq' : q = q' := by
    exact (sub_eq_zero.mp hqdiffZero).symm
  have hhh' : h = h' := by
    rw [hqq'] at heq
    exact add_right_cancel heq
  exact ⟨hhh', hqq'⟩

/-- The tail of a candidate harmonic Fischer expansion after factoring out
one squared-radius multiplication from every positive-index term. -/
private def homogeneousHarmonicFischerExpansionTail
    {n : ℕ} (h : ℕ → CliffordPolynomial n) (m : ℕ) : CliffordPolynomial n :=
  Finset.sum (Finset.range m)
    (fun j => polynomialRadiusPower j (h (j + 1)))

/-- A finite harmonic Fischer sum separates into its degree-`d` head and one
squared-radius multiple of the shifted tail. -/
private theorem homogeneousHarmonicFischer_sum_eq_head_add_radiusSquared_tail
    {n : ℕ} (h : ℕ → CliffordPolynomial n) (m : ℕ) :
    Finset.sum (Finset.range (m + 1))
        (fun j => polynomialRadiusPower j (h j)) =
      h 0 + polynomialRadiusSquared
        (homogeneousHarmonicFischerExpansionTail h m) := by
  induction m with
  | zero =>
      unfold homogeneousHarmonicFischerExpansionTail
      simp [polynomialRadiusSquared]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      unfold homogeneousHarmonicFischerExpansionTail
      rw [Finset.sum_range_succ]
      change
        (h 0 + polynomialRadiusSquaredLinearMap
            (Finset.sum (Finset.range m)
              (fun j => polynomialRadiusPower j (h (j + 1))))) +
          polynomialRadiusSquaredLinearMap
            (polynomialRadiusPower m (h (m + 1))) =
        h 0 + polynomialRadiusSquaredLinearMap
          (Finset.sum (Finset.range m)
              (fun j => polynomialRadiusPower j (h (j + 1))) +
            polynomialRadiusPower m (h (m + 1))
          )
      rw [map_add]
      abel

/-- The shifted tail of a valid degree-`d` harmonic Fischer family is
homogeneous of degree `d-2`. -/
private theorem homogeneousHarmonicFischerExpansionTail_mem_homogeneous
    {n d : ℕ} (hd : 2 ≤ d) {h : ℕ → CliffordPolynomial n}
    (hh : ∀ j ∈ Finset.range (d / 2 + 1),
      h j ∈ homogeneousHarmonicSubmodule n (d - 2 * j)) :
    homogeneousHarmonicFischerExpansionTail h (d / 2) ∈
      homogeneousCliffordSubmodule n (d - 2) := by
  unfold homogeneousHarmonicFischerExpansionTail
  apply Submodule.sum_mem
  intro j hj
  have hjlt : j < d / 2 := Finset.mem_range.mp hj
  have hmem := hh (j + 1) (by
    apply Finset.mem_range.mpr
    omega)
  have hhom : h (j + 1) ∈
      homogeneousCliffordSubmodule n (d - 2 * (j + 1)) :=
    ((mem_homogeneousHarmonicSubmodule _).mp hmem).1
  have hrad := polynomialRadiusPower_mem_homogeneous j hhom
  have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
  have hsplit := Nat.mod_add_div d 2
  have hbound : 2 * (j + 1) ≤ d := by omega
  have hdegree :
      (d - 2 * (j + 1)) + 2 * j = d - 2 := by
    omega
  simpa only [hdegree] using hrad

/-- Any two harmonic Fischer expansions of the same degree are equal
term-by-term. -/
theorem homogeneousHarmonicFischer_expansion_unique
    {n d : ℕ} (hn : 0 < n)
    {h h' : ℕ → CliffordPolynomial n}
    (hh : ∀ j ∈ Finset.range (d / 2 + 1),
      h j ∈ homogeneousHarmonicSubmodule n (d - 2 * j))
    (hh' : ∀ j ∈ Finset.range (d / 2 + 1),
      h' j ∈ homogeneousHarmonicSubmodule n (d - 2 * j))
    (heq :
      Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j (h j)) =
        Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j (h' j))) :
    ∀ j ∈ Finset.range (d / 2 + 1), h j = h' j := by
  induction d using Nat.strong_induction_on generalizing h h' with
  | h d ih =>
      by_cases hd : d < 2
      · have hdiv : d / 2 = 0 := Nat.div_eq_of_lt hd
        intro j hj
        rw [hdiv] at hj heq
        have hj0 : j = 0 := by simpa using hj
        subst j
        simpa using heq
      · have hd2 : 2 ≤ d := by omega
        have hhead : h 0 ∈ homogeneousHarmonicSubmodule n d := by
          simpa using hh 0 (by simp)
        have hhead' : h' 0 ∈ homogeneousHarmonicSubmodule n d := by
          simpa using hh' 0 (by simp)
        have htail :
            homogeneousHarmonicFischerExpansionTail h (d / 2) ∈
              homogeneousCliffordSubmodule n (d - 2) :=
          homogeneousHarmonicFischerExpansionTail_mem_homogeneous hd2 hh
        have htail' :
            homogeneousHarmonicFischerExpansionTail h' (d / 2) ∈
              homogeneousCliffordSubmodule n (d - 2) :=
          homogeneousHarmonicFischerExpansionTail_mem_homogeneous hd2 hh'
        have hheadSum :=
          homogeneousHarmonicFischer_sum_eq_head_add_radiusSquared_tail
            h (d / 2)
        have hheadSum' :=
          homogeneousHarmonicFischer_sum_eq_head_add_radiusSquared_tail
            h' (d / 2)
        have hlenTop : d / 2 + 1 = d / 2 + 1 := rfl
        have heqHead :
            h 0 + polynomialRadiusSquared
                (homogeneousHarmonicFischerExpansionTail h (d / 2)) =
              h' 0 + polynomialRadiusSquared
                (homogeneousHarmonicFischerExpansionTail h' (d / 2)) := by
          calc
            h 0 + polynomialRadiusSquared
                (homogeneousHarmonicFischerExpansionTail h (d / 2)) =
              Finset.sum (Finset.range (d / 2 + 1))
                (fun j => polynomialRadiusPower j (h j)) := hheadSum.symm
            _ = Finset.sum (Finset.range (d / 2 + 1))
                (fun j => polynomialRadiusPower j (h' j)) := heq
            _ = h' 0 + polynomialRadiusSquared
                (homogeneousHarmonicFischerExpansionTail h' (d / 2)) := hheadSum'
        have hdegTop : (d - 2) + 2 = d := by omega
        have hheadD : h 0 ∈ homogeneousHarmonicSubmodule n ((d - 2) + 2) := by
          rw [hdegTop]
          exact hhead
        have hheadD' : h' 0 ∈ homogeneousHarmonicSubmodule n ((d - 2) + 2) := by
          rw [hdegTop]
          exact hhead'
        obtain ⟨hzeroEq, htailEq⟩ :=
          homogeneousHarmonic_add_radiusSquared_unique
            (d := d - 2) hn hheadD hheadD' htail htail' heqHead
        have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
        have hsplit := Nat.mod_add_div d 2
        have hlen : (d - 2) / 2 + 1 = d / 2 := by
          omega
        let hs : ℕ → CliffordPolynomial n := fun j => h (j + 1)
        let hs' : ℕ → CliffordPolynomial n := fun j => h' (j + 1)
        have hhs : ∀ j ∈ Finset.range ((d - 2) / 2 + 1),
            hs j ∈ homogeneousHarmonicSubmodule n ((d - 2) - 2 * j) := by
          intro j hj
          have hjlt : j < d / 2 := by
            rw [← hlen]
            exact Finset.mem_range.mp hj
          have hmem := hh (j + 1) (Finset.mem_range.mpr (by omega))
          have hdegree : d - 2 * (j + 1) = (d - 2) - 2 * j := by omega
          simpa [hs, hdegree] using hmem
        have hhs' : ∀ j ∈ Finset.range ((d - 2) / 2 + 1),
            hs' j ∈ homogeneousHarmonicSubmodule n ((d - 2) - 2 * j) := by
          intro j hj
          have hjlt : j < d / 2 := by
            rw [← hlen]
            exact Finset.mem_range.mp hj
          have hmem := hh' (j + 1) (Finset.mem_range.mpr (by omega))
          have hdegree : d - 2 * (j + 1) = (d - 2) - 2 * j := by omega
          simpa [hs', hdegree] using hmem
        have htailSum :
            Finset.sum (Finset.range ((d - 2) / 2 + 1))
                (fun j => polynomialRadiusPower j (hs j)) =
              Finset.sum (Finset.range ((d - 2) / 2 + 1))
                (fun j => polynomialRadiusPower j (hs' j)) := by
          unfold homogeneousHarmonicFischerExpansionTail at htailEq
          simpa [hs, hs', hlen] using htailEq
        have hrec :=
          ih (d - 2) (by omega) hhs hhs' htailSum
        intro j hj
        rcases j with _ | j
        · exact hzeroEq
        · have hjTail : j ∈ Finset.range ((d - 2) / 2 + 1) := by
            apply Finset.mem_range.mpr
            have hjTop := Finset.mem_range.mp hj
            rw [hlen]
            omega
          simpa [hs, hs'] using hrec j hjTail

/-- The recursively constructed Fischer components are the unique harmonic
coefficients of the finite expansion. -/
private theorem homogeneousHarmonicFischer_components_unique
    {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    {h : ℕ → CliffordPolynomial n}
    (hh : ∀ j ∈ Finset.range (d / 2 + 1),
      h j ∈ homogeneousHarmonicSubmodule n (d - 2 * j))
    (hexp :
      f = Finset.sum (Finset.range (d / 2 + 1))
        (fun j => polynomialRadiusPower j (h j))) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      h j = homogeneousHarmonicFischerComponent n d j f := by
  have hcanon := homogeneousHarmonicFischer_reconstruction_components hn hf
  have hrec := homogeneousHarmonicFischer_reconstruction (n := n) (d := d) f
  apply homogeneousHarmonicFischer_expansion_unique hn hh hcanon
  exact hexp.symm.trans hrec

/-- The Dirac image of a degree-`k + 1` harmonic polynomial is degree-`k`
monogenic. -/
theorem polynomialDirac_mem_homogeneousMonogenic_of_harmonic
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousHarmonicSubmodule n (k + 1)) :
    polynomialDirac f ∈ homogeneousMonogenicSubmodule n k := by
  have hf' := (mem_homogeneousHarmonicSubmodule f).mp hf
  rw [mem_homogeneousMonogenicSubmodule]
  constructor
  · simpa using polynomialDirac_mem_homogeneous (k := k + 1) hf'.1
  · unfold PolynomialMonogenic
    rw [polynomialDirac_sq, hf'.2]
    simp

end CliffordAnalysis
