/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Polynomial.HarmonicSplitting

/-!
# Directness of the harmonic/radial splitting

The harmonic and radial summands intersect trivially, so the splitting of the
previous file is a direct sum decomposition of the homogeneous submodule.
-/

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Directness of the harmonic/radial splitting -/

/-- On a homogeneous piece, the operator `|x|² Δ + a` has trivial kernel
whenever the natural coefficient `a` is positive. -/
private theorem polynomialRadiusSquared_laplacian_add_nsmul_eq_zero_imp_eq_zero
    {n d a : ℕ} (ha : 0 < a) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    (hzero :
      polynomialRadiusSquared (polynomialLaplacian f) + a • f = 0) :
    f = 0 := by
  induction d using Nat.strong_induction_on generalizing a f with
  | h d ih =>
      by_cases hd : d < 2
      · have hLap : polynomialLaplacian f = 0 :=
          polynomialLaplacian_eq_zero_of_mem_degree_lt_two hd hf
        rw [hLap] at hzero
        have hRadiusZero :
            polynomialRadiusSquared (0 : CliffordPolynomial n) = 0 := by
          change polynomialRadiusSquaredLinearMap (0 : CliffordPolynomial n) = 0
          rw [map_zero]
        rw [hRadiusZero, zero_add] at hzero
        have haR : (a : ℝ) ≠ 0 := by
          exact_mod_cast (ne_of_gt ha)
        have hzeroR : (a : ℝ) • f = 0 := by
          simpa [Nat.cast_smul_eq_nsmul] using hzero
        have hinv := congrArg
          (fun z : CliffordPolynomial n => (a : ℝ)⁻¹ • z) hzeroR
        simpa [smul_smul, haR] using hinv
      · have hd2 : 2 ≤ d := by omega
        let g : CliffordPolynomial n := polynomialLaplacian f
        have hg : g ∈ homogeneousCliffordSubmodule n (d - 2) := by
          dsimp [g]
          exact polynomialLaplacian_mem_homogeneous hf
        have hMapped :=
          congrArg (polynomialLaplacianLinearMap (n := n)) hzero
        simp only [map_add, map_nsmul, map_zero,
          polynomialLaplacianLinearMap_apply] at hMapped
        change polynomialLaplacian (polynomialRadiusSquared g) + a • g = 0 at hMapped
        have hRadial := polynomialLaplacian_radiusSquared_of_homogeneous hg
        rw [hRadial] at hMapped
        rw [← mul_nsmul', add_assoc, ← add_nsmul] at hMapped
        let b : ℕ := 2 * (2 * (d - 2) + n) + a
        have hb : 0 < b := by
          dsimp [b]
          omega
        have hgzero :
            polynomialRadiusSquared (polynomialLaplacian g) + b • g = 0 := by
          simpa [b, add_comm, add_left_comm, add_assoc] using hMapped
        have hgEq : g = 0 := by
          exact ih (d - 2) (by omega) hb hg hgzero
        have hLap : polynomialLaplacian f = 0 := by
          simpa [g] using hgEq
        rw [hLap] at hzero
        have hRadiusZero :
            polynomialRadiusSquared (0 : CliffordPolynomial n) = 0 := by
          change polynomialRadiusSquaredLinearMap (0 : CliffordPolynomial n) = 0
          rw [map_zero]
        rw [hRadiusZero, zero_add] at hzero
        have haR : (a : ℝ) ≠ 0 := by
          exact_mod_cast (ne_of_gt ha)
        have hzeroR : (a : ℝ) • f = 0 := by
          simpa [Nat.cast_smul_eq_nsmul] using hzero
        have hinv := congrArg
          (fun z : CliffordPolynomial n => (a : ℝ)⁻¹ • z) hzeroR
        simpa [smul_smul, haR] using hinv

/-- A homogeneous polynomial whose squared-radius multiple is harmonic must
vanish in positive dimension. -/
theorem eq_zero_of_radiusSquared_harmonic
    {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    (hHarmonic : PolynomialHarmonic (polynomialRadiusSquared f)) :
    f = 0 := by
  have hRadial := polynomialLaplacian_radiusSquared_of_homogeneous hf
  rw [hHarmonic] at hRadial
  have hmul :
      (2 * (2 * d + n)) • f =
        2 • ((2 * d + n) • f) := by
    rw [mul_nsmul']
  have hzero :
      polynomialRadiusSquared (polynomialLaplacian f) +
        (2 * (2 * d + n)) • f = 0 := by
    calc
      polynomialRadiusSquared (polynomialLaplacian f) +
          (2 * (2 * d + n)) • f =
        polynomialRadiusSquared (polynomialLaplacian f) +
          2 • ((2 * d + n) • f) := by rw [hmul]
      _ = 0 := hRadial.symm
  have hpos : 0 < 2 * (2 * d + n) := by
    exact Nat.mul_pos (by norm_num) (by omega)
  exact polynomialRadiusSquared_laplacian_add_nsmul_eq_zero_imp_eq_zero
    hpos hf hzero

/-- The squared-radius image of the degree-`d` homogeneous piece. -/
private def homogeneousRadiusSquaredSubmodule (n d : ℕ) :
    Submodule ℝ (CliffordPolynomial n) :=
  ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).map
    (polynomialRadiusSquaredLinearMap (n := n))

/-- In positive dimension, the harmonic piece and the squared-radius image
of the preceding-by-two homogeneous piece have trivial intersection. -/
private theorem homogeneousHarmonic_disjoint_radiusSquared
    {n d : ℕ} (hn : 0 < n) :
    Disjoint
      (homogeneousHarmonicSubmodule n (d + 2))
      (homogeneousRadiusSquaredSubmodule n d) := by
  rw [Submodule.disjoint_def]
  intro f hfHarm hfRadius
  change f ∈
    ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).map
      (polynomialRadiusSquaredLinearMap (n := n)) at hfRadius
  rcases hfRadius with ⟨q, hq, rfl⟩
  have hqHom : q ∈ homogeneousCliffordSubmodule n d := hq
  have hHarm : PolynomialHarmonic (polynomialRadiusSquared q) :=
    ((mem_homogeneousHarmonicSubmodule _).mp hfHarm).2
  have hqZero := eq_zero_of_radiusSquared_harmonic hn hqHom hHarm
  rw [hqZero]
  change polynomialRadiusSquaredLinearMap 0 = 0
  rw [map_zero]

/-- The degree-`d+2` homogeneous piece is the sum of its harmonic part and
the squared-radius image of the degree-`d` homogeneous piece. -/
private theorem homogeneousCliffordSubmodule_eq_sup_harmonic_radiusSquared
    {n d : ℕ} (hn : 0 < n) :
    (homogeneousCliffordSubmodule n (d + 2)).restrictScalars ℝ =
      homogeneousHarmonicSubmodule n (d + 2) ⊔
        homogeneousRadiusSquaredSubmodule n d := by
  apply le_antisymm
  · intro f hf
    obtain ⟨h, q, hsplit⟩ :=
      homogeneous_exists_harmonic_add_radiusSquared hn ⟨f, hf⟩
    have hsplit' : f = h.1 + polynomialRadiusSquared q.1 := by
      simpa using hsplit
    rw [hsplit']
    apply (homogeneousHarmonicSubmodule n (d + 2) ⊔
      homogeneousRadiusSquaredSubmodule n d).add_mem
    · exact SetLike.le_def.mp
        (le_sup_left :
          homogeneousHarmonicSubmodule n (d + 2) ≤
            homogeneousHarmonicSubmodule n (d + 2) ⊔
              homogeneousRadiusSquaredSubmodule n d) h.2
    · refine SetLike.le_def.mp
        (le_sup_right :
          homogeneousRadiusSquaredSubmodule n d ≤
            homogeneousHarmonicSubmodule n (d + 2) ⊔
              homogeneousRadiusSquaredSubmodule n d) ?_
      change polynomialRadiusSquared q.1 ∈
        ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).map
          (polynomialRadiusSquaredLinearMap (n := n))
      exact ⟨q.1, q.2, rfl⟩
  · apply sup_le
    · intro f hf
      exact ((mem_homogeneousHarmonicSubmodule f).mp hf).1
    · intro f hf
      change f ∈
        ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).map
          (polynomialRadiusSquaredLinearMap (n := n)) at hf
      rcases hf with ⟨q, hq, rfl⟩
      exact polynomialRadiusSquared_mem_homogeneous hq

/-- The homogeneous harmonic/radial Fischer splitting as a direct sum. -/
private theorem homogeneousHarmonic_radial_fischer_directSum
    {n d : ℕ} (hn : 0 < n) :
    (homogeneousCliffordSubmodule n (d + 2)).restrictScalars ℝ =
        homogeneousHarmonicSubmodule n (d + 2) ⊔
          homogeneousRadiusSquaredSubmodule n d ∧
      Disjoint
        (homogeneousHarmonicSubmodule n (d + 2))
        (homogeneousRadiusSquaredSubmodule n d) :=
  ⟨homogeneousCliffordSubmodule_eq_sup_harmonic_radiusSquared hn,
    homogeneousHarmonic_disjoint_radiusSquared hn⟩

end CliffordAnalysis
