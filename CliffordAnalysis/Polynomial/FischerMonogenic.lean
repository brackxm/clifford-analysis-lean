/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.FischerHarmonicUnique

/-!
# The first harmonic Fischer splitting into monogenic pieces

A homogeneous harmonic polynomial of degree `k + 1` splits uniquely as a
homogeneous monogenic polynomial of the same degree plus the position operator
applied to a homogeneous monogenic polynomial of degree `k`.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Existence of the first harmonic Fischer splitting -/

/-- Every positive-dimensional harmonic homogeneous piece has a monogenic
component and a position-vector monogenic component. -/
theorem homogeneousHarmonic_exists_monogenic_add_polynomialPosition
    {n k : ℕ} (hn : 0 < n)
    (h : HomogeneousHarmonicPolynomial n (k + 1)) :
    ∃ m : HomogeneousMonogenicPolynomial n (k + 1),
      ∃ p : HomogeneousMonogenicPolynomial n k,
        h.1 = m.1 + polynomialPosition p.1 := by
  have hh := (mem_homogeneousHarmonicSubmodule h.1).mp h.2
  have hdirac : polynomialDirac h.1 ∈ homogeneousMonogenicSubmodule n k :=
    polynomialDirac_mem_homogeneousMonogenic_of_harmonic h.2
  let a : ℕ := 2 * k + n
  have ha : a ≠ 0 := by
    dsimp [a]
    omega
  have haR : (a : ℝ) ≠ 0 := by
    exact_mod_cast ha
  let pValue : CliffordPolynomial n :=
    (-(a : ℝ)⁻¹) • polynomialDirac h.1
  have hpValue : pValue ∈ homogeneousMonogenicSubmodule n k := by
    dsimp [pValue]
    exact (homogeneousMonogenicSubmodule n k).smul_mem
      (-(a : ℝ)⁻¹) hdirac
  let p : HomogeneousMonogenicPolynomial n k := ⟨pValue, hpValue⟩
  have hpHom : p.1 ∈ homogeneousCliffordSubmodule n k :=
    ((mem_homogeneousMonogenicSubmodule p.1).mp p.2).1
  have hpos : polynomialPosition p.1 ∈
      homogeneousCliffordSubmodule n (k + 1) :=
    polynomialPosition_mem_homogeneous (k := k) hpHom
  let mValue : CliffordPolynomial n := h.1 - polynomialPosition p.1
  have hmHom : mValue ∈ homogeneousCliffordSubmodule n (k + 1) := by
    dsimp [mValue]
    exact (homogeneousCliffordSubmodule n (k + 1)).sub_mem hh.1 hpos
  have hscale : (a : ℕ) • p.1 = -polynomialDirac h.1 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ a]
    dsimp [p, pValue]
    rw [smul_smul]
    simp [haR]
  have hmMono : PolynomialMonogenic mValue := by
    unfold PolynomialMonogenic
    have hmap' :=
      (polynomialDiracLinearMap (n := n)).map_sub h.1 (polynomialPosition p.1)
    have hmap :
        polynomialDirac mValue =
          polynomialDirac h.1 - polynomialDirac (polynomialPosition p.1) := by
      simpa only [mValue, polynomialDiracLinearMap_apply] using hmap'
    rw [hmap, polynomialDirac_polynomialPosition_homogeneousMonogenic p, hscale]
    abel
  have hmMem : mValue ∈ homogeneousMonogenicSubmodule n (k + 1) := by
    rw [mem_homogeneousMonogenicSubmodule]
    exact ⟨hmHom, hmMono⟩
  refine ⟨⟨mValue, hmMem⟩, p, ?_⟩
  dsimp [mValue]
  abel


/-- The position-vector map is injective on degree-k monogenic polynomials
in positive dimension. -/
private theorem homogeneousMonogenic_polynomialPosition_injective
    {n k : ℕ} (hn : 0 < n) :
    Function.Injective
      (fun p : HomogeneousMonogenicPolynomial n k => polynomialPosition p.1) := by
  let a : ℕ := 2 * k + n
  have ha : a ≠ 0 := by
    dsimp [a]
    omega
  have haR : (a : ℝ) ≠ 0 := by
    exact_mod_cast ha
  intro p q hpq
  have hdirac := congrArg (polynomialDirac (n := n)) hpq
  rw [polynomialDirac_polynomialPosition_homogeneousMonogenic p,
      polynomialDirac_polynomialPosition_homogeneousMonogenic q] at hdirac
  have hmul : a • p.1 = a • q.1 := by
    simpa [a] using (neg_injective hdirac)
  have hmulR : (a : ℝ) • p.1 = (a : ℝ) • q.1 := by
    simpa [Nat.cast_smul_eq_nsmul] using hmul
  have hinv :=
    congrArg (fun z : CliffordPolynomial n => (a : ℝ)⁻¹ • z) hmulR
  apply Subtype.ext
  simpa [smul_smul, haR] using hinv

/-- A positive-dimensional harmonic splitting is unique. -/
theorem homogeneousHarmonic_monogenic_add_polynomialPosition_unique
    {n k : ℕ} (hn : 0 < n)
    {m m' : HomogeneousMonogenicPolynomial n (k + 1)}
    {p p' : HomogeneousMonogenicPolynomial n k}
    (h :
      m.1 + polynomialPosition p.1 =
        m'.1 + polynomialPosition p'.1) :
    m = m' ∧ p = p' := by
  let a : ℕ := 2 * k + n
  have ha : a ≠ 0 := by
    dsimp [a]
    omega
  have haR : (a : ℝ) ≠ 0 := by
    exact_mod_cast ha
  have hmapL :
      polynomialDirac (m.1 + polynomialPosition p.1) =
        polynomialDirac m.1 + polynomialDirac (polynomialPosition p.1) := by
    simpa only [polynomialDiracLinearMap_apply] using
      (polynomialDiracLinearMap (n := n)).map_add m.1 (polynomialPosition p.1)
  have hmapR :
      polynomialDirac (m'.1 + polynomialPosition p'.1) =
        polynomialDirac m'.1 + polynomialDirac (polynomialPosition p'.1) := by
    simpa only [polynomialDiracLinearMap_apply] using
      (polynomialDiracLinearMap (n := n)).map_add m'.1 (polynomialPosition p'.1)
  have hsum :
      polynomialDirac m.1 + polynomialDirac (polynomialPosition p.1) =
        polynomialDirac m'.1 + polynomialDirac (polynomialPosition p'.1) := by
    calc
      polynomialDirac m.1 + polynomialDirac (polynomialPosition p.1) =
          polynomialDirac (m.1 + polynomialPosition p.1) := hmapL.symm
      _ = polynomialDirac (m'.1 + polynomialPosition p'.1) :=
        congrArg (polynomialDirac (n := n)) h
      _ = polynomialDirac m'.1 + polynomialDirac (polynomialPosition p'.1) := hmapR
  have hm : polynomialDirac m.1 = 0 := by
    simpa [PolynomialMonogenic] using
      ((mem_homogeneousMonogenicSubmodule m.1).mp m.2).2
  have hm' : polynomialDirac m'.1 = 0 := by
    simpa [PolynomialMonogenic] using
      ((mem_homogeneousMonogenicSubmodule m'.1).mp m'.2).2
  rw [hm, hm',
      polynomialDirac_polynomialPosition_homogeneousMonogenic p,
      polynomialDirac_polynomialPosition_homogeneousMonogenic p'] at hsum
  have hneg :
      -((2 * k + n) • p.1) = -((2 * k + n) • p'.1) := by
    simpa only [zero_add] using hsum
  have hmul : a • p.1 = a • p'.1 := by
    simpa [a] using (neg_injective hneg)
  have hmulR : (a : ℝ) • p.1 = (a : ℝ) • p'.1 := by
    simpa [Nat.cast_smul_eq_nsmul] using hmul
  have hinv :=
    congrArg (fun z : CliffordPolynomial n => (a : ℝ)⁻¹ • z) hmulR
  have hpValue : p.1 = p'.1 := by
    simpa [smul_smul, haR] using hinv
  have hp : p = p' := by
    apply Subtype.ext
    exact hpValue
  have hmValue : m.1 = m'.1 := by
    apply add_right_cancel (b := polynomialPosition p'.1)
    simpa [hp] using h
  have hmEq : m = m' := by
    apply Subtype.ext
    exact hmValue
  exact ⟨hmEq, hp⟩


/-- Every harmonic homogeneous polynomial has a unique pair of monogenic
components in the first Fischer splitting. -/
theorem homogeneousHarmonic_exists_unique_monogenic_add_polynomialPosition
    {n k : ℕ} (hn : 0 < n)
    (h : HomogeneousHarmonicPolynomial n (k + 1)) :
    ∃! mp :
        HomogeneousMonogenicPolynomial n (k + 1) ×
          HomogeneousMonogenicPolynomial n k,
      h.1 = mp.1.1 + polynomialPosition mp.2.1 := by
  obtain ⟨m, p, hmp⟩ :=
    homogeneousHarmonic_exists_monogenic_add_polynomialPosition hn h
  refine ⟨(m, p), hmp, ?_⟩
  intro mp' hmp'
  rcases mp' with ⟨m', p'⟩
  have hEq :
      m.1 + polynomialPosition p.1 =
        m'.1 + polynomialPosition p'.1 :=
    hmp.symm.trans hmp'
  obtain ⟨hm, hp⟩ :=
    homogeneousHarmonic_monogenic_add_polynomialPosition_unique hn hEq
  exact Prod.ext hm.symm hp.symm


/-- The position-vector image of the degree-k monogenic piece. -/
def homogeneousMonogenicPositionSubmodule (n k : ℕ) :
    Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousMonogenicSubmodule n k).map
    (polynomialPositionLinearMap (n := n))


/-- The monogenic summand and the position-vector monogenic summand have
trivial intersection in positive dimension. -/
theorem homogeneousMonogenic_disjoint_position
    {n k : ℕ} (hn : 0 < n) :
    Disjoint
      (homogeneousMonogenicSubmodule n (k + 1))
      (homogeneousMonogenicPositionSubmodule n k) := by
  rw [Submodule.disjoint_def]
  intro f hfMono hfPosition
  change f ∈
    (homogeneousMonogenicSubmodule n k).map
      (polynomialPositionLinearMap (n := n)) at hfPosition
  rcases hfPosition with ⟨p, hp, rfl⟩
  let m : HomogeneousMonogenicPolynomial n (k + 1) :=
    ⟨polynomialPositionLinearMap p, hfMono⟩
  let q : HomogeneousMonogenicPolynomial n k := ⟨p, hp⟩
  have hsplit :
      m.1 + polynomialPosition
          (0 : HomogeneousMonogenicPolynomial n k).1 =
        (0 : HomogeneousMonogenicPolynomial n (k + 1)).1 +
          polynomialPosition q.1 := by
    simp [m, q, polynomialPosition]
  have hunique :=
    homogeneousHarmonic_monogenic_add_polynomialPosition_unique hn hsplit
  have hmzero : m = 0 := hunique.1
  simpa [m] using congrArg Subtype.val hmzero

/-- The position-vector image of a homogeneous monogenic polynomial is harmonic. -/
theorem polynomialPosition_of_homogeneous_monogenic_harmonic
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    PolynomialHarmonic (polynomialPosition f) := by
  have hf' := (mem_homogeneousMonogenicSubmodule f).mp hf
  have hdx :=
    polynomialDirac_polynomialPosition_of_homogeneous_monogenic hf'.1 hf'.2
  have hmono_zero : polynomialDirac f = 0 := by
    simpa [PolynomialMonogenic] using hf'.2
  have hD2zero :
      polynomialDirac (polynomialDirac (polynomialPosition f)) = 0 := by
    calc
      polynomialDirac (polynomialDirac (polynomialPosition f)) =
          polynomialDirac (-((2 * k + n) • f)) := by rw [hdx]
      _ = polynomialDiracLinearMap (-((2 * k + n) • f)) := by
        exact (polynomialDiracLinearMap_apply (-((2 * k + n) • f))).symm
      _ = 0 := by
        rw [map_neg, map_nsmul, polynomialDiracLinearMap_apply, hmono_zero]
        simp
  have hsq := polynomialDirac_sq (polynomialPosition f)
  rw [hD2zero] at hsq
  exact neg_eq_zero.mp hsq.symm

/-- The homogeneous harmonic piece is the sum of the monogenic piece and the
position-vector image of the preceding monogenic piece. -/
theorem homogeneousHarmonicSubmodule_eq_sup_monogenic_position
    {n k : ℕ} (hn : 0 < n) :
    homogeneousHarmonicSubmodule n (k + 1) =
      homogeneousMonogenicSubmodule n (k + 1) ⊔
        homogeneousMonogenicPositionSubmodule n k := by
  apply le_antisymm
  · intro f hf
    obtain ⟨m, p, hmp⟩ :=
      homogeneousHarmonic_exists_monogenic_add_polynomialPosition hn ⟨f, hf⟩
    have hmp' : f = m.1 + polynomialPosition p.1 := by
      simpa using hmp
    rw [hmp']
    apply (homogeneousMonogenicSubmodule n (k + 1) ⊔
      homogeneousMonogenicPositionSubmodule n k).add_mem
    · exact SetLike.le_def.mp
        (le_sup_left :
          homogeneousMonogenicSubmodule n (k + 1) ≤
            homogeneousMonogenicSubmodule n (k + 1) ⊔
              homogeneousMonogenicPositionSubmodule n k) m.2
    · refine SetLike.le_def.mp
        (le_sup_right :
          homogeneousMonogenicPositionSubmodule n k ≤
            homogeneousMonogenicSubmodule n (k + 1) ⊔
              homogeneousMonogenicPositionSubmodule n k) ?_
      change polynomialPosition p.1 ∈
        (homogeneousMonogenicSubmodule n k).map
          (polynomialPositionLinearMap (n := n))
      exact ⟨p.1, p.2, rfl⟩
  · apply sup_le
    · intro f hf
      have hf' := (mem_homogeneousMonogenicSubmodule f).mp hf
      exact (mem_homogeneousHarmonicSubmodule f).mpr
        ⟨hf'.1, PolynomialMonogenic.polynomialHarmonic f hf'.2⟩
    · intro f hf
      change f ∈
        (homogeneousMonogenicSubmodule n k).map
          (polynomialPositionLinearMap (n := n)) at hf
      rcases hf with ⟨p, hp, rfl⟩
      have hp' := (mem_homogeneousMonogenicSubmodule p).mp hp
      have hhom := polynomialPosition_mem_homogeneous (k := k) hp'.1
      exact (mem_homogeneousHarmonicSubmodule _).mpr
        ⟨hhom, polynomialPosition_of_homogeneous_monogenic_harmonic hp⟩


/-- The first harmonic Fischer splitting as a direct sum: the harmonic piece
is the sum of the two indicated submodules, and that sum is direct. -/
theorem homogeneousHarmonic_fischer_directSum
    {n k : ℕ} (hn : 0 < n) :
    homogeneousHarmonicSubmodule n (k + 1) =
        homogeneousMonogenicSubmodule n (k + 1) ⊔
          homogeneousMonogenicPositionSubmodule n k ∧
      Disjoint
        (homogeneousMonogenicSubmodule n (k + 1))
        (homogeneousMonogenicPositionSubmodule n k) :=
  ⟨homogeneousHarmonicSubmodule_eq_sup_monogenic_position hn,
    homogeneousMonogenic_disjoint_position hn⟩

end CliffordAnalysis
