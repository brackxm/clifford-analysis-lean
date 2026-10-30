/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HarmonicSplitting

/-!
# Directness of the harmonic/radial splitting

The harmonic and radial summands intersect trivially, so the splitting of the
previous file is a direct sum decomposition of the homogeneous submodule.
-/

@[expose] public section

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
    have hLap : polynomialLaplacian f = 0 := by
      rcases lt_or_ge d 2 with hd | hd
      · exact polynomialLaplacian_eq_zero_of_mem_degree_lt_two hd hf
      have hg := polynomialLaplacian_mem_homogeneous hf
      have hMapped := congrArg (polynomialLaplacianLinearMap (n := n)) hzero
      simp only [map_add, map_nsmul, map_zero, polynomialLaplacianLinearMap_apply] at hMapped
      rw [polynomialLaplacian_radiusSquared_of_homogeneous hg, ← mul_nsmul', add_assoc,
        ← add_nsmul] at hMapped
      exact ih (d - 2) (by omega) (a := 2 * (2 * (d - 2) + n) + a) (by omega) hg
        (by simpa [add_comm, add_left_comm, add_assoc] using hMapped)
    rw [hLap, show polynomialRadiusSquared (0 : CliffordPolynomial n) = 0 from map_zero _,
      zero_add, ← Nat.cast_smul_eq_nsmul ℝ] at hzero
    exact (smul_eq_zero.mp hzero).resolve_left (by exact_mod_cast ha.ne')

/-- A homogeneous polynomial whose squared-radius multiple is harmonic must
vanish in positive dimension. -/
theorem eq_zero_of_radiusSquared_harmonic
    {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    (hHarmonic : PolynomialHarmonic (polynomialRadiusSquared f)) :
    f = 0 := by
  have hRadial := polynomialLaplacian_radiusSquared_of_homogeneous hf
  rw [hHarmonic, ← mul_nsmul'] at hRadial
  exact polynomialRadiusSquared_laplacian_add_nsmul_eq_zero_imp_eq_zero
    (by omega : 0 < 2 * (2 * d + n)) hf hRadial.symm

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
  rintro _ hfHarm ⟨q, hq, rfl⟩
  rw [eq_zero_of_radiusSquared_harmonic hn hq ((mem_homogeneousHarmonicSubmodule _).mp hfHarm).2,
    map_zero]

/-- The degree-`d+2` homogeneous piece is the sum of its harmonic part and
the squared-radius image of the degree-`d` homogeneous piece. -/
private theorem homogeneousCliffordSubmodule_eq_sup_harmonic_radiusSquared
    {n d : ℕ} (hn : 0 < n) :
    (homogeneousCliffordSubmodule n (d + 2)).restrictScalars ℝ =
      homogeneousHarmonicSubmodule n (d + 2) ⊔
        homogeneousRadiusSquaredSubmodule n d := by
  refine le_antisymm (fun f hf => ?_)
    (sup_le (fun f hf => ((mem_homogeneousHarmonicSubmodule f).mp hf).1) ?_)
  · obtain ⟨h, q, hsplit⟩ := homogeneous_exists_harmonic_add_radiusSquared hn ⟨f, hf⟩
    rw [show f = h.1 + polynomialRadiusSquared q.1 by simpa using hsplit]
    exact Submodule.add_mem_sup h.2 ⟨q.1, q.2, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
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
