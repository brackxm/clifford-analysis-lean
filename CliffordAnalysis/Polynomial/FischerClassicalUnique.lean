/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.FischerClassical

/-!
# Uniqueness of the single-index classical Fischer decomposition

The classical single-index Fischer expansion is unique, and so are its monogenic
components.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Uniqueness of the single-index classical Fischer decomposition -/

/-- Radial powers commute with real scalar multiplication. -/
theorem polynomialRadiusPower_real_smul
    {n : ℕ} (j : ℕ) (c : ℝ) (f : CliffordPolynomial n) :
    polynomialRadiusPower j (c • f) = c • polynomialRadiusPower j f := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ, ih]
      change polynomialRadiusSquaredLinearMap
          (c • polynomialRadiusPower j f) =
        c • polynomialRadiusSquaredLinearMap (polynomialRadiusPower j f)
      rw [map_smul]

/-- The even position-power formula inverted. -/
private theorem polynomialPositionPower_even_eq_sign_radiusPower
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialPositionPower (2 * j) f =
      ((-1 : ℝ) ^ j) • polynomialRadiusPower j f := by
  have h := polynomialRadiusPower_eq_sign_polynomialPositionPower j f
  let c : ℝ := (-1 : ℝ) ^ j
  have hc : c ≠ 0 := by
    dsimp [c]
    exact pow_ne_zero _ (by norm_num)
  have hcsq : c * c = 1 := by
    dsimp [c]
    rw [← pow_add]
    have hj : j + j = 2 * j := by omega
    rw [hj, pow_mul]
    norm_num
  calc
    polynomialPositionPower (2 * j) f =
        (1 : ℝ) • polynomialPositionPower (2 * j) f := by simp
    _ = (c * c) • polynomialPositionPower (2 * j) f := by
      rw [hcsq]
    _ = c • (c • polynomialPositionPower (2 * j) f) := by rw [smul_smul]
    _ = c • polynomialRadiusPower j f := by rw [← h]

/-- The odd position-power formula inverted. -/
private theorem polynomialPositionPower_odd_eq_polynomialRadiusPower
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialPositionPower (2 * j + 1) f =
      ((-1 : ℝ) ^ j) •
        polynomialRadiusPower j (polynomialPosition f) := by
  have h := polynomialRadiusPower_polynomialPosition j f
  let c : ℝ := (-1 : ℝ) ^ j
  have hc : c ≠ 0 := by
    dsimp [c]
    exact pow_ne_zero _ (by norm_num)
  have hcsq : c * c = 1 := by
    dsimp [c]
    rw [← pow_add]
    have hj : j + j = 2 * j := by omega
    rw [hj, pow_mul]
    norm_num
  calc
    polynomialPositionPower (2 * j + 1) f =
        (1 : ℝ) • polynomialPositionPower (2 * j + 1) f := by simp
    _ = (c * c) • polynomialPositionPower (2 * j + 1) f := by
      rw [hcsq]
    _ = c • (c • polynomialPositionPower (2 * j + 1) f) := by rw [smul_smul]
    _ = c • polynomialRadiusPower j (polynomialPosition f) := by rw [← h]

/-- Pair a single-index classical Fischer sum according to parity. -/
private theorem classicalPositionPower_sum_eq_pairs
    {n d : ℕ} (M : ℕ → CliffordPolynomial n) :
    Finset.sum (Finset.range (d + 1))
        (fun s => polynomialPositionPower s (M s)) =
      Finset.sum (Finset.range (d / 2 + 1))
        (fun j =>
          polynomialPositionPower (2 * j) (M (2 * j)) +
            if 2 * j + 1 ≤ d then
              polynomialPositionPower (2 * j + 1) (M (2 * j + 1))
            else 0) := by
  let g : ℕ → CliffordPolynomial n := fun s => polynomialPositionPower s (M s)
  by_cases heven : d % 2 = 0
  · have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
    have hsplit := Nat.mod_add_div d 2
    let q := d / 2
    have hd : d = 2 * q := by dsimp [q]; omega
    rw [show d + 1 = 2 * q + 1 by omega]
    rw [sum_range_two_mul_add_one q g]
    rw [show d / 2 + 1 = q + 1 by rfl, Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < q := Finset.mem_range.mp hj
      have hodd : 2 * j + 1 ≤ d := by rw [hd]; omega
      dsimp [g]
      rw [ite_eq_left hodd]
    · have hodd : ¬(2 * q + 1 ≤ d) := by rw [hd]; omega
      dsimp [g]
      rw [ite_eq_right hodd, add_zero]
  · have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
    have hoddD : d % 2 = 1 := by omega
    have hsplit := Nat.mod_add_div d 2
    let q := d / 2
    have hd : d = 2 * q + 1 := by dsimp [q]; omega
    rw [show d + 1 = 2 * (q + 1) by omega]
    rw [sum_range_two_mul (q + 1) g]
    rw [show d / 2 + 1 = q + 1 by rfl]
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < q + 1 := Finset.mem_range.mp hj
    have hodd : 2 * j + 1 ≤ d := by rw [hd]; omega
    dsimp [g]
    rw [ite_eq_left hodd]

/-- Convert one classical even/odd pair into the corresponding radial Fischer
term after the parity sign has been absorbed into the monogenic coefficients. -/
private theorem classicalPositionPower_pair_eq_radial
    {n d : ℕ} (M : ℕ → CliffordPolynomial n) (j : ℕ) :
    polynomialPositionPower (2 * j) (M (2 * j)) +
        (if 2 * j + 1 ≤ d then
          polynomialPositionPower (2 * j + 1) (M (2 * j + 1)) else 0) =
      polynomialRadiusPower j
        (((-1 : ℝ) ^ j) • M (2 * j) +
          polynomialPosition
            (if 2 * j + 1 ≤ d then
              ((-1 : ℝ) ^ j) • M (2 * j + 1) else 0)) := by
  by_cases hodd : 2 * j + 1 ≤ d
  · rw [ite_eq_left hodd, ite_eq_left hodd, polynomialRadiusPower_add,
      polynomialRadiusPower_real_smul]
    have hpos :
        polynomialPosition (((-1 : ℝ) ^ j) • M (2 * j + 1)) =
          ((-1 : ℝ) ^ j) • polynomialPosition (M (2 * j + 1)) := by
      change polynomialPositionLinearMap (((-1 : ℝ) ^ j) • M (2 * j + 1)) =
        ((-1 : ℝ) ^ j) • polynomialPositionLinearMap (M (2 * j + 1))
      rw [map_smul]
    rw [hpos, polynomialRadiusPower_real_smul]
    rw [← polynomialPositionPower_even_eq_sign_radiusPower,
      ← polynomialPositionPower_odd_eq_polynomialRadiusPower]
  · rw [ite_eq_right hodd, ite_eq_right hodd, add_zero]
    have hpos0 : polynomialPosition (0 : CliffordPolynomial n) = 0 := by
      change polynomialPositionLinearMap 0 = 0
      rw [map_zero]
    rw [hpos0, add_zero, polynomialRadiusPower_real_smul]
    exact polynomialPositionPower_even_eq_sign_radiusPower j (M (2 * j))

/-- Uniqueness in the literal textbook homogeneous Fischer expansion
`f = ∑_{s=0}^d X^s M_{d-s}`. -/
theorem homogeneousCliffordFischer_classical_unique
    {n d : ℕ} (hn : 0 < n)
    {M M' : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (d + 1),
      M s ∈ homogeneousMonogenicSubmodule n (d - s))
    (hM' : ∀ s ∈ Finset.range (d + 1),
      M' s ∈ homogeneousMonogenicSubmodule n (d - s))
    (heq :
      Finset.sum (Finset.range (d + 1))
          (fun s => polynomialPositionPower s (M s)) =
        Finset.sum (Finset.range (d + 1))
          (fun s => polynomialPositionPower s (M' s))) :
    ∀ s ∈ Finset.range (d + 1), M s = M' s := by
  let m : ℕ → CliffordPolynomial n := fun j => ((-1 : ℝ) ^ j) • M (2 * j)
  let p : ℕ → CliffordPolynomial n := fun j =>
    if 2 * j + 1 ≤ d then ((-1 : ℝ) ^ j) • M (2 * j + 1) else 0
  let m' : ℕ → CliffordPolynomial n := fun j => ((-1 : ℝ) ^ j) • M' (2 * j)
  let p' : ℕ → CliffordPolynomial n := fun j =>
    if 2 * j + 1 ≤ d then ((-1 : ℝ) ^ j) • M' (2 * j + 1) else 0
  have hm : ∀ j ∈ Finset.range (d / 2 + 1),
      m j ∈ homogeneousMonogenicSubmodule n (d - 2 * j) := by
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    have heven : 2 * j ≤ d := by omega
    have hidx : 2 * j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    exact (homogeneousMonogenicSubmodule n (d - 2 * j)).smul_mem _ (hM (2*j) hidx)
  have hm' : ∀ j ∈ Finset.range (d / 2 + 1),
      m' j ∈ homogeneousMonogenicSubmodule n (d - 2 * j) := by
    intro j hj
    have hjlt := Finset.mem_range.mp hj
    have hidx : 2 * j ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    exact (homogeneousMonogenicSubmodule n (d - 2 * j)).smul_mem _ (hM' (2*j) hidx)
  have hp0 : ∀ j ∈ Finset.range (d / 2 + 1),
      d - 2 * j = 0 → p j = 0 := by
    intro j hj hz
    unfold p
    rw [ite_eq_right]
    omega
  have hp0' : ∀ j ∈ Finset.range (d / 2 + 1),
      d - 2 * j = 0 → p' j = 0 := by
    intro j hj hz
    unfold p'
    rw [ite_eq_right]
    omega
  have hp : ∀ j ∈ Finset.range (d / 2 + 1),
      0 < d - 2 * j →
        p j ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1) := by
    intro j hj hpos
    have hodd : 2 * j + 1 ≤ d := by omega
    have hidx : 2 * j + 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    unfold p
    rw [ite_eq_left hodd]
    have hdeg : d - (2 * j + 1) = d - 2 * j - 1 := by omega
    rw [← hdeg]
    exact (homogeneousMonogenicSubmodule n (d - (2*j+1))).smul_mem _
      (hM (2*j+1) hidx)
  have hp' : ∀ j ∈ Finset.range (d / 2 + 1),
      0 < d - 2 * j →
        p' j ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1) := by
    intro j hj hpos
    have hodd : 2 * j + 1 ≤ d := by omega
    have hidx : 2 * j + 1 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
    unfold p'
    rw [ite_eq_left hodd]
    have hdeg : d - (2 * j + 1) = d - 2 * j - 1 := by omega
    rw [← hdeg]
    exact (homogeneousMonogenicSubmodule n (d - (2*j+1))).smul_mem _
      (hM' (2*j+1) hidx)
  have heqPairs :
      Finset.sum (Finset.range (d / 2 + 1))
          (fun j =>
            polynomialPositionPower (2 * j) (M (2 * j)) +
              (if 2 * j + 1 ≤ d then
                polynomialPositionPower (2 * j + 1) (M (2 * j + 1)) else 0)) =
        Finset.sum (Finset.range (d / 2 + 1))
          (fun j =>
            polynomialPositionPower (2 * j) (M' (2 * j)) +
              (if 2 * j + 1 ≤ d then
                polynomialPositionPower (2 * j + 1) (M' (2 * j + 1)) else 0)) := by
    calc
      _ = Finset.sum (Finset.range (d + 1))
          (fun s => polynomialPositionPower s (M s)) :=
        (classicalPositionPower_sum_eq_pairs M).symm
      _ = Finset.sum (Finset.range (d + 1))
          (fun s => polynomialPositionPower s (M' s)) := heq
      _ = _ := classicalPositionPower_sum_eq_pairs M'
  have heqRadial :
      Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j (m j + polynomialPosition (p j))) =
        Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j (m' j + polynomialPosition (p' j))) := by
    calc
      _ = Finset.sum (Finset.range (d / 2 + 1))
          (fun j =>
            polynomialPositionPower (2 * j) (M (2 * j)) +
              (if 2 * j + 1 ≤ d then
                polynomialPositionPower (2 * j + 1) (M (2 * j + 1)) else 0)) := by
        apply Finset.sum_congr rfl
        intro j hj
        simpa [m, p] using (classicalPositionPower_pair_eq_radial (d := d) M j).symm
      _ = Finset.sum (Finset.range (d / 2 + 1))
          (fun j =>
            polynomialPositionPower (2 * j) (M' (2 * j)) +
              (if 2 * j + 1 ≤ d then
                polynomialPositionPower (2 * j + 1) (M' (2 * j + 1)) else 0)) := heqPairs
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j hj
        simpa [m', p'] using classicalPositionPower_pair_eq_radial (d := d) M' j
  have huniq := homogeneousCliffordFischer_expansion_unique
    hn hm hp0 hp hm' hp0' hp' heqRadial
  intro s hs
  have hslt : s < d + 1 := Finset.mem_range.mp hs
  have hsle : s ≤ d := by omega
  have hmod : s % 2 < 2 := Nat.mod_lt s (by omega)
  have hsplit := Nat.mod_add_div s 2
  let j := s / 2
  have hj : j ∈ Finset.range (d / 2 + 1) := by
    apply Finset.mem_range.mpr
    dsimp [j]
    omega
  have hu := huniq j hj
  by_cases heven : s % 2 = 0
  · have hsEq : s = 2 * j := by dsimp [j]; omega
    have hum := hu.1
    dsimp [m, m'] at hum
    have heqM : ((-1 : ℝ) ^ j) • M s = ((-1 : ℝ) ^ j) • M' s := by
      rw [hsEq]
      exact hum
    have hc : ((-1 : ℝ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcancel := congrArg
      (fun z : CliffordPolynomial n => (((-1 : ℝ) ^ j)⁻¹) • z) heqM
    simpa [smul_smul, hc] using hcancel
  · have hoddmod : s % 2 = 1 := by omega
    have hsEq : s = 2 * j + 1 := by dsimp [j]; omega
    have hodd : 2 * j + 1 ≤ d := by omega
    have hup := hu.2
    dsimp [p, p'] at hup
    rw [ite_eq_left hodd, ite_eq_left hodd] at hup
    have heqM : ((-1 : ℝ) ^ j) • M s = ((-1 : ℝ) ^ j) • M' s := by
      rw [hsEq]
      exact hup
    have hc : ((-1 : ℝ) ^ j) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hcancel := congrArg
      (fun z : CliffordPolynomial n => (((-1 : ℝ) ^ j)⁻¹) • z) heqM
    simpa [smul_smul, hc] using hcancel

/-- Every valid single-index classical Fischer expansion equals the canonical
coefficient family term-by-term. -/
private theorem homogeneousCliffordFischer_classical_components_unique
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d)
    {M : ℕ → CliffordPolynomial n}
    (hM : ∀ s ∈ Finset.range (d + 1),
      M s ∈ homogeneousMonogenicSubmodule n (d - s))
    (hexp : f.1 = Finset.sum (Finset.range (d + 1))
      (fun s => polynomialPositionPower s (M s))) :
    ∀ s ∈ Finset.range (d + 1),
      M s = homogeneousCliffordFischerPositionCoefficient hn f s := by
  have hcanon : ∀ s ∈ Finset.range (d + 1),
      homogeneousCliffordFischerPositionCoefficient hn f s ∈
        homogeneousMonogenicSubmodule n (d - s) := by
    intro s hs
    exact homogeneousCliffordFischerPositionCoefficient_mem_monogenic hn f hs
  have hrec := homogeneousCliffordFischer_reconstruction_classical hn f
  exact homogeneousCliffordFischer_classical_unique hn hM hcanon
    (hexp.symm.trans hrec)

end CliffordAnalysis
