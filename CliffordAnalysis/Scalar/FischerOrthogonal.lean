/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Scalar.FischerInner

/-!
# Pairwise orthogonality of the radial-harmonic pieces

`Scalar/FischerInner.lean` proves that the harmonic summand `H_d` of the scalar Fischer
decomposition `P_d = ⨁_j |x|^{2j} H_{d-2j}` is Fischer-orthogonal to every other piece.  Audit
finding `W13` records what it stops short of: two pieces `|x|^{2i} H_{d-2i}` and
`|x|^{2j} H_{d-2j}` with *distinct positive* indices were not shown orthogonal, so the direct
sum of `Scalar/FischerDirectSum.lean` was orthogonal only against its first summand.  This file
closes that gap.

## The argument

It is the classical one, by iterating adjointness.  For `i < j`,

`⟨|x|^{2i} H, |x|^{2j} K⟩ = ⟨H, Δ^i (|x|^{2j} K)⟩`   (`fischerInner_scalarRadiusSq_pow_mul`),

and the radial Laplacian identity `Δ(|x|^{2(m+1)} K) = 2(m+1)(2k+n+2m) · |x|^{2m} K` for `K`
harmonic of degree `k` (`scalarLaplacian_scalarRadiusSq_pow_succ_mul`, transported from the
Clifford-valued identity of `Polynomial/RadiusPower.lean` through the scalar embedding) collapses
`Δ^i (|x|^{2j} K)` to an integer multiple of `|x|^{2(j-i)} K`
(`exists_scalarLaplacian_iterate_scalarRadiusSq_pow_mul`).  Since `j - i ≥ 1` this is still
a multiple of `|x|²`, and `H` is orthogonal to every multiple of `|x|²`.

## Result

`fischerInner_radialHarmonicPiece_eq_zero_of_ne`: for `i ≠ j`, every element of
`radialHarmonicPiece n d i` is Fischer-orthogonal to every element of `radialHarmonicPiece n d j`.
With `radialHarmonicPiece_iSupIndep` and `iSup_radialHarmonicPiece` this makes the scalar
Fischer decomposition an orthogonal direct sum in full.  No `InnerProductSpace` instance is
involved, so mathlib's `OrthogonalFamily` is not the spelling used; the statement is the
elementwise one.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-- **Iterated adjointness**: `⟨|x|^{2i} p, q⟩ = ⟨p, Δ^i q⟩`. -/
theorem fischerInner_scalarRadiusSq_pow_mul
    {n : ℕ} (i : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner (scalarRadiusSq n ^ i * p) q =
      fischerInner p (scalarLaplacian^[i] q) := by
  induction i generalizing q with
  | zero => rw [pow_zero, one_mul, Function.iterate_zero_apply]
  | succ i ih =>
      rw [pow_succ', mul_assoc, fischerInner_scalarRadiusSq_mul, ih,
        Function.iterate_succ_apply]

@[deprecated (since := "2026-11-18")]
alias fischerInner_scalarRadiusSquared_pow_mul := fischerInner_scalarRadiusSq_pow_mul

/-- The form is `ℕ`-homogeneous in the right argument, a special case of real linearity. -/
theorem fischerInner_nsmul_right
    {n : ℕ} (c : ℕ) (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner p (c • q) = c • fischerInner p q :=
  map_nsmul (fischerInnerBilin n p) c q

/-- **The radial Laplacian identity on scalar harmonics**:
`Δ(|x|^{2(m+1)} H) = 2(m+1)(2k+n+2m) · |x|^{2m} H` for `H` harmonic of degree `k`, read off
`ClassicalAnalysis.polyLaplacian_polyRadiusSq_pow_mul`. -/
theorem scalarLaplacian_scalarRadiusSq_pow_succ_mul
    {n k : ℕ} (m : ℕ) {H : MvPolynomial (Fin n) ℝ} (hH : H ∈ scalarHarmonicSubmodule n k) :
    scalarLaplacian (scalarRadiusSq n ^ (m + 1) * H) =
      (2 * (m + 1) * (2 * k + n + 2 * m)) • (scalarRadiusSq n ^ m * H) := by
  rw [ClassicalAnalysis.polyLaplacian_polyRadiusSq_pow_mul hH m, Nat.cast_smul_eq_nsmul]
  congr 2
  ring

@[deprecated (since := "2026-11-18")]
alias scalarLaplacian_scalarRadiusSquared_pow_succ_mul :=
  scalarLaplacian_scalarRadiusSq_pow_succ_mul

/-- Iterating the radial Laplacian identity: for `i ≤ j`, `Δ^i (|x|^{2j} K)` is an integer
multiple of `|x|^{2(j-i)} K`.  Only the existence of the constant is recorded, which is all the
orthogonality needs. -/
theorem exists_scalarLaplacian_iterate_scalarRadiusSq_pow_mul
    {n k : ℕ} {K : MvPolynomial (Fin n) ℝ} (hK : K ∈ scalarHarmonicSubmodule n k) (i : ℕ) :
    ∀ j, i ≤ j → ∃ c : ℕ,
      scalarLaplacian^[i] (scalarRadiusSq n ^ j * K) =
        c • (scalarRadiusSq n ^ (j - i) * K) := by
  induction i with
  | zero =>
      intro j _
      exact ⟨1, by rw [Function.iterate_zero_apply, Nat.sub_zero, one_smul]⟩
  | succ i ih =>
      intro j hj
      obtain ⟨m, rfl⟩ : ∃ m, j = m + (i + 1) := ⟨j - (i + 1), by omega⟩
      obtain ⟨c, hc⟩ := ih (m + (i + 1)) (by omega)
      refine ⟨c * (2 * (m + 1) * (2 * k + n + 2 * m)), ?_⟩
      rw [Function.iterate_succ_apply', hc, map_nsmul,
        show m + (i + 1) - i = m + 1 by omega,
        scalarLaplacian_scalarRadiusSq_pow_succ_mul m hK, smul_smul,
        show m + (i + 1) - (i + 1) = m by omega]

@[deprecated (since := "2026-11-18")]
alias exists_scalarLaplacian_iterate_scalarRadiusSquared_pow_mul :=
  exists_scalarLaplacian_iterate_scalarRadiusSq_pow_mul

/-- **Two radial-harmonic pieces of distinct index are Fischer-orthogonal**, the case `i < j`. -/
theorem fischerInner_radialHarmonicPiece_eq_zero_of_lt
    {n d : ℕ} {i j : Fin (d / 2 + 1)} (hij : (i : ℕ) < j)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ radialHarmonicPiece n d i)
    {g : MvPolynomial (Fin n) ℝ} (hg : g ∈ radialHarmonicPiece n d j) :
    fischerInner f g = 0 := by
  obtain ⟨H, hH, rfl⟩ := mem_radialHarmonicPiece.mp hf
  obtain ⟨K, hK, rfl⟩ := mem_radialHarmonicPiece.mp hg
  rw [fischerInner_scalarRadiusSq_pow_mul]
  obtain ⟨c, hc⟩ :=
    exists_scalarLaplacian_iterate_scalarRadiusSq_pow_mul hK (i : ℕ) (j : ℕ) hij.le
  rw [hc, fischerInner_nsmul_right]
  obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) - i = m + 1 := ⟨(j : ℕ) - i - 1, by omega⟩
  rw [hm, pow_succ', mul_assoc,
    fischerInner_scalarHarmonic_eq_zero ((mem_scalarHarmonicSubmodule H).mp hH).2, smul_zero]

/-- **The radial-harmonic pieces are pairwise Fischer-orthogonal.**  Together with
`radialHarmonicPiece_iSupIndep` and `iSup_radialHarmonicPiece`, the scalar Fischer decomposition
`P_d = ⨁_j |x|^{2j} H_{d-2j}` is an orthogonal direct sum. -/
theorem fischerInner_radialHarmonicPiece_eq_zero_of_ne
    {n d : ℕ} {i j : Fin (d / 2 + 1)} (hij : i ≠ j)
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ radialHarmonicPiece n d i)
    {g : MvPolynomial (Fin n) ℝ} (hg : g ∈ radialHarmonicPiece n d j) :
    fischerInner f g = 0 := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact fischerInner_radialHarmonicPiece_eq_zero_of_lt h hf hg
  · rw [fischerInner_comm]
    exact fischerInner_radialHarmonicPiece_eq_zero_of_lt h hg hf

end CliffordAnalysis
