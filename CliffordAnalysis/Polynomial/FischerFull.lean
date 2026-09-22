/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.FischerMonogenic

/-!
# The full homogeneous Clifford Fischer decomposition

Combining the harmonic Fischer expansion with the monogenic splitting of each
harmonic component gives the full Fischer decomposition of a homogeneous Clifford
polynomial, together with its uniqueness.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Full homogeneous Clifford Fischer decomposition -/

/-- A degree-zero homogeneous Clifford polynomial is monogenic. -/
theorem homogeneous_degree_zero_monogenic
    {n : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n 0) :
    f ∈ homogeneousMonogenicSubmodule n 0 := by
  rw [mem_homogeneousMonogenicSubmodule]
  constructor
  · exact hf
  · unfold PolynomialMonogenic
    classical
    rw [polynomialDirac_eq_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero i hf]
    simp

/-- Uniform form of the harmonic-to-monogenic Fischer splitting, including
its degree-zero endpoint. The second component is forced to vanish in degree
zero and otherwise has degree one less than the harmonic input. -/
private theorem homogeneousHarmonic_exists_unique_monogenic_pair
    {n r : ℕ} (hn : 0 < n)
    (h : HomogeneousHarmonicPolynomial n r) :
    ∃! mp : CliffordPolynomial n × CliffordPolynomial n,
      mp.1 ∈ homogeneousMonogenicSubmodule n r ∧
        (r = 0 → mp.2 = 0) ∧
        (0 < r → mp.2 ∈ homogeneousMonogenicSubmodule n (r - 1)) ∧
        h.1 = mp.1 + polynomialPosition mp.2 := by
  cases r with
  | zero =>
      have hhom : h.1 ∈ homogeneousCliffordSubmodule n 0 :=
        ((mem_homogeneousHarmonicSubmodule h.1).mp h.2).1
      have hmono : h.1 ∈ homogeneousMonogenicSubmodule n 0 :=
        homogeneous_degree_zero_monogenic hhom
      refine ⟨(h.1, 0), ?_, ?_⟩
      · refine ⟨hmono, ?_, ?_, ?_⟩
        · intro _
          rfl
        · intro hr
          omega
        · simp [polynomialPosition]
      · intro mp hmp
        rcases hmp with ⟨hm, hp0, hpPos, heq⟩
        have hp : mp.2 = 0 := hp0 rfl
        have hmEq : mp.1 = h.1 := by
          rw [hp] at heq
          simpa [polynomialPosition] using heq.symm
        exact Prod.ext hmEq hp
  | succ k =>
      obtain ⟨mp0, hmp0, huniq0⟩ :=
        homogeneousHarmonic_exists_unique_monogenic_add_polynomialPosition hn h
      refine ⟨(mp0.1.1, mp0.2.1), ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · exact mp0.1.2
        · intro hr
          omega
        · intro hr
          simp
        · exact hmp0
      · intro mp hmp
        rcases hmp with ⟨hm, hp0, hpPos, heq⟩
        let m' : HomogeneousMonogenicPolynomial n (k + 1) :=
          ⟨mp.1, by simpa using hm⟩
        let p' : HomogeneousMonogenicPolynomial n k :=
          ⟨mp.2, by simpa using hpPos (Nat.succ_pos k)⟩
        have hEq :
            mp0.1.1 + polynomialPosition mp0.2.1 =
              m'.1 + polynomialPosition p'.1 := by
          calc
            mp0.1.1 + polynomialPosition mp0.2.1 = h.1 := hmp0.symm
            _ = mp.1 + polynomialPosition mp.2 := heq
            _ = m'.1 + polynomialPosition p'.1 := rfl
        obtain ⟨hmEq, hpEq⟩ :=
          homogeneousHarmonic_monogenic_add_polynomialPosition_unique hn hEq
        have hmVal : mp.1 = mp0.1.1 := by
          exact (congrArg Subtype.val hmEq).symm
        have hpVal : mp.2 = mp0.2.1 := by
          exact (congrArg Subtype.val hpEq).symm
        exact Prod.ext hmVal hpVal

/-- The canonical monogenic pair attached to the `j`th harmonic coefficient
of a homogeneous polynomial. Outside the finite Fischer range it is defined
to be zero. -/
noncomputable def homogeneousCliffordFischerMonogenicPair
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) (j : ℕ) :
    CliffordPolynomial n × CliffordPolynomial n :=
  if hj : j < d / 2 + 1 then
    let hmem :=
      homogeneousHarmonicFischer_reconstruction_components hn f.2 j
        (Finset.mem_range.mpr hj)
    let h : HomogeneousHarmonicPolynomial n (d - 2 * j) :=
      ⟨homogeneousHarmonicFischerComponent n d j f.1, hmem⟩
    Classical.choose
      (homogeneousHarmonic_exists_unique_monogenic_pair hn h).exists
  else
    (0, 0)

/-- Specification of the canonical monogenic pair on the finite Fischer
range. -/
theorem homogeneousCliffordFischerMonogenicPair_spec
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d)
    {j : ℕ} (hj : j ∈ Finset.range (d / 2 + 1)) :
    let mp := homogeneousCliffordFischerMonogenicPair hn f j
    mp.1 ∈ homogeneousMonogenicSubmodule n (d - 2 * j) ∧
      (d - 2 * j = 0 → mp.2 = 0) ∧
      (0 < d - 2 * j →
        mp.2 ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1)) ∧
      homogeneousHarmonicFischerComponent n d j f.1 =
        mp.1 + polynomialPosition mp.2 := by
  have hjlt : j < d / 2 + 1 := Finset.mem_range.mp hj
  unfold homogeneousCliffordFischerMonogenicPair
  rw [dite_eq_left hjlt]
  exact Classical.choose_spec
    (homogeneousHarmonic_exists_unique_monogenic_pair hn
      ⟨homogeneousHarmonicFischerComponent n d j f.1,
        homogeneousHarmonicFischer_reconstruction_components hn f.2 j hj⟩).exists

/-- Full homogeneous Clifford Fischer reconstruction into radial powers of a
monogenic term plus a position-vector monogenic term. -/
theorem homogeneousCliffordFischer_reconstruction
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    f.1 =
      Finset.sum (Finset.range (d / 2 + 1))
        (fun j =>
          let mp := homogeneousCliffordFischerMonogenicPair hn f j
          polynomialRadiusPower j
            (mp.1 + polynomialPosition mp.2)) := by
  calc
    f.1 =
        Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j
            (homogeneousHarmonicFischerComponent n d j f.1)) :=
      homogeneousHarmonicFischer_reconstruction f.1
    _ =
        Finset.sum (Finset.range (d / 2 + 1))
          (fun j =>
            let mp := homogeneousCliffordFischerMonogenicPair hn f j
            polynomialRadiusPower j
              (mp.1 + polynomialPosition mp.2)) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hspec := homogeneousCliffordFischerMonogenicPair_spec hn f hj
      dsimp only at hspec ⊢
      rw [hspec.2.2.2]

/-- A monogenic-plus-position candidate is harmonic in the degree dictated by
the Fischer index. -/
private theorem monogenic_add_polynomialPosition_mem_harmonic
    {n r : ℕ} {m p : CliffordPolynomial n}
    (hm : m ∈ homogeneousMonogenicSubmodule n r)
    (hp0 : r = 0 → p = 0)
    (hp : 0 < r → p ∈ homogeneousMonogenicSubmodule n (r - 1)) :
    m + polynomialPosition p ∈ homogeneousHarmonicSubmodule n r := by
  by_cases hr : r = 0
  · subst r
    have hpz : p = 0 := hp0 rfl
    rw [hpz]
    simp [polynomialPosition]
    have hm' := (mem_homogeneousMonogenicSubmodule m).mp hm
    exact ⟨hm'.1, PolynomialMonogenic.polynomialHarmonic m hm'.2⟩
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hrdeg : (r - 1) + 1 = r := by omega
    have hm' := (mem_homogeneousMonogenicSubmodule m).mp hm
    have hpMem := hp hrpos
    have hp' := (mem_homogeneousMonogenicSubmodule p).mp hpMem
    have hposHom : polynomialPosition p ∈ homogeneousCliffordSubmodule n r := by
      have := polynomialPosition_mem_homogeneous (k := r - 1) hp'.1
      simpa [hrdeg] using this
    have hsumHom : m + polynomialPosition p ∈ homogeneousCliffordSubmodule n r :=
      (homogeneousCliffordSubmodule n r).add_mem hm'.1 hposHom
    have hsumHarm : PolynomialHarmonic (m + polynomialPosition p) := by
      unfold PolynomialHarmonic
      rw [polynomialLaplacian_add,
        PolynomialMonogenic.polynomialHarmonic m hm'.2,
        polynomialPosition_of_homogeneous_monogenic_harmonic hpMem]
      simp
    exact (mem_homogeneousHarmonicSubmodule _).mpr ⟨hsumHom, hsumHarm⟩

/-- Any two full homogeneous Clifford Fischer expansions are equal
term-by-term on their finite range. -/
theorem homogeneousCliffordFischer_expansion_unique
    {n d : ℕ} (hn : 0 < n)
    {m p m' p' : ℕ → CliffordPolynomial n}
    (hm : ∀ j ∈ Finset.range (d / 2 + 1),
      m j ∈ homogeneousMonogenicSubmodule n (d - 2 * j))
    (hp0 : ∀ j ∈ Finset.range (d / 2 + 1),
      d - 2 * j = 0 → p j = 0)
    (hp : ∀ j ∈ Finset.range (d / 2 + 1),
      0 < d - 2 * j →
        p j ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1))
    (hm' : ∀ j ∈ Finset.range (d / 2 + 1),
      m' j ∈ homogeneousMonogenicSubmodule n (d - 2 * j))
    (hp0' : ∀ j ∈ Finset.range (d / 2 + 1),
      d - 2 * j = 0 → p' j = 0)
    (hp' : ∀ j ∈ Finset.range (d / 2 + 1),
      0 < d - 2 * j →
        p' j ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1))
    (heq :
      Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j
            (m j + polynomialPosition (p j))) =
        Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j
            (m' j + polynomialPosition (p' j)))) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      m j = m' j ∧ p j = p' j := by
  let h : ℕ → CliffordPolynomial n :=
    fun j => m j + polynomialPosition (p j)
  let h' : ℕ → CliffordPolynomial n :=
    fun j => m' j + polynomialPosition (p' j)
  have hh : ∀ j ∈ Finset.range (d / 2 + 1),
      h j ∈ homogeneousHarmonicSubmodule n (d - 2 * j) := by
    intro j hj
    exact monogenic_add_polynomialPosition_mem_harmonic
      (hm j hj) (hp0 j hj) (hp j hj)
  have hh' : ∀ j ∈ Finset.range (d / 2 + 1),
      h' j ∈ homogeneousHarmonicSubmodule n (d - 2 * j) := by
    intro j hj
    exact monogenic_add_polynomialPosition_mem_harmonic
      (hm' j hj) (hp0' j hj) (hp' j hj)
  have hhEq : ∀ j ∈ Finset.range (d / 2 + 1), h j = h' j := by
    apply homogeneousHarmonicFischer_expansion_unique hn hh hh'
    simpa [h, h'] using heq
  intro j hj
  have hEq := hhEq j hj
  let r : ℕ := d - 2 * j
  by_cases hr : r = 0
  · have hpz : p j = 0 := hp0 j hj (by simpa [r] using hr)
    have hpz' : p' j = 0 := hp0' j hj (by simpa [r] using hr)
    have hmEq : m j = m' j := by
      simpa [h, h', hpz, hpz', polynomialPosition] using hEq
    exact ⟨hmEq, hpz.trans hpz'.symm⟩
  · have hrpos : 0 < r := Nat.pos_of_ne_zero hr
    have hrdeg : (r - 1) + 1 = r := by omega
    let mm : HomogeneousMonogenicPolynomial n ((r - 1) + 1) :=
      ⟨m j, by
        rw [hrdeg]
        simpa [r] using hm j hj⟩
    let mm' : HomogeneousMonogenicPolynomial n ((r - 1) + 1) :=
      ⟨m' j, by
        rw [hrdeg]
        simpa [r] using hm' j hj⟩
    let pp : HomogeneousMonogenicPolynomial n (r - 1) :=
      ⟨p j, by simpa [r] using hp j hj (by simpa [r] using hrpos)⟩
    let pp' : HomogeneousMonogenicPolynomial n (r - 1) :=
      ⟨p' j, by simpa [r] using hp' j hj (by simpa [r] using hrpos)⟩
    have hPairEq :
        mm.1 + polynomialPosition pp.1 =
          mm'.1 + polynomialPosition pp'.1 := by
      simpa [h, h', mm, mm', pp, pp'] using hEq
    obtain ⟨hmm, hpp⟩ :=
      homogeneousHarmonic_monogenic_add_polynomialPosition_unique
        (k := r - 1) hn hPairEq
    exact
      ⟨congrArg Subtype.val hmm,
        congrArg Subtype.val hpp⟩

/-- The canonical full Clifford Fischer expansion is termwise equal to every
valid competing monogenic expansion of the same homogeneous polynomial. -/
theorem homogeneousCliffordFischer_components_unique
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d)
    {m p : ℕ → CliffordPolynomial n}
    (hm : ∀ j ∈ Finset.range (d / 2 + 1),
      m j ∈ homogeneousMonogenicSubmodule n (d - 2 * j))
    (hp0 : ∀ j ∈ Finset.range (d / 2 + 1),
      d - 2 * j = 0 → p j = 0)
    (hp : ∀ j ∈ Finset.range (d / 2 + 1),
      0 < d - 2 * j →
        p j ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1))
    (hexp :
      f.1 = Finset.sum (Finset.range (d / 2 + 1))
        (fun j => polynomialRadiusPower j
          (m j + polynomialPosition (p j)))) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      m j = (homogeneousCliffordFischerMonogenicPair hn f j).1 ∧
        p j = (homogeneousCliffordFischerMonogenicPair hn f j).2 := by
  let mc : ℕ → CliffordPolynomial n :=
    fun j => (homogeneousCliffordFischerMonogenicPair hn f j).1
  let pc : ℕ → CliffordPolynomial n :=
    fun j => (homogeneousCliffordFischerMonogenicPair hn f j).2
  have hmc : ∀ j ∈ Finset.range (d / 2 + 1),
      mc j ∈ homogeneousMonogenicSubmodule n (d - 2 * j) := by
    intro j hj
    exact (homogeneousCliffordFischerMonogenicPair_spec hn f hj).1
  have hpc0 : ∀ j ∈ Finset.range (d / 2 + 1),
      d - 2 * j = 0 → pc j = 0 := by
    intro j hj
    exact (homogeneousCliffordFischerMonogenicPair_spec hn f hj).2.1
  have hpc : ∀ j ∈ Finset.range (d / 2 + 1),
      0 < d - 2 * j →
        pc j ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1) := by
    intro j hj
    exact (homogeneousCliffordFischerMonogenicPair_spec hn f hj).2.2.1
  have hcanon := homogeneousCliffordFischer_reconstruction hn f
  have huniq := homogeneousCliffordFischer_expansion_unique
    hn hm hp0 hp hmc hpc0 hpc
    (by simpa [mc, pc] using hexp.symm.trans hcanon)
  intro j hj
  simpa [mc, pc] using huniq j hj

end CliffordAnalysis
