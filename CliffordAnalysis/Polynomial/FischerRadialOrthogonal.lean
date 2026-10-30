/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerInner
public import CliffordAnalysis.Polynomial.HarmonicDimension

/-!
# The Clifford-valued harmonic grading is orthogonal

`Polynomial/FischerInner.lean` proves that the *monogenic* Fischer decomposition
`P_d = ⨁_s xˢ M_{d-s}` is orthogonal for the Clifford-valued Fischer form, and leaves the
*harmonic* grading `P_d = ⨁_j |x|^{2j} H_{d-2j}` with only its first summand shown orthogonal to
the rest (audit finding `W16`).  That grading exists in the library as a linear equivalence
(`harmonicFischerAssemblyEquiv`, `Polynomial/HarmonicDimension.lean`) but its pieces were not
named as submodules.  This file names them and proves them pairwise orthogonal.

## The argument

It is the scalar argument of `Scalar/FischerOrthogonal.lean`, run directly on the Clifford
identity `Δ(|x|^{2(m+1)} K) = |x|^{2(m+1)} ΔK + 2(m+1)(2k+n+2m) |x|^{2m} K`
(`polynomialLaplacian_radiusPower_succ_of_homogeneous`): for `K` harmonic the first term dies,
so `Δ(|x|^{2(m+1)} K)` is a natural multiple of `|x|^{2m} K`.  With `⟨|x|² f, g⟩ = ⟨f, Δ g⟩`
(`cliffordFischerInner_polynomialRadiusSquared`), induction on the smaller exponent gives
`⟨|x|^{2i} H, |x|^{2j} K⟩ = 0` for `i ≠ j` and `H, K` homogeneous harmonic.

## Scope

Orthogonality only.  Independence and spanning of the pieces are the content of
`harmonicFischerAssemblyEquiv`; `Polynomial/FischerRadialDirectSum.lean` reads them off as an
`iSupIndep`/`iSup` pair and as `DirectSum.IsInternal`, so the harmonic grading is an orthogonal
direct sum in both spellings.  As everywhere for this form, "orthogonal" means `⟨f, g⟩ = 0` in
`Cl_{0,n}`; no real inner product is extracted (`W14`).
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-- The `j`-th **radial-harmonic piece** `|x|^{2j} · H_{d-2j}` of the degree-`d` homogeneous
Clifford polynomials: the image of the harmonic polynomials of degree `d - 2j` under the `j`-th
power of multiplication by the squared radius. -/
def radialHarmonicCliffordPiece (n d : ℕ) (j : Fin (d / 2 + 1)) :
    Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousHarmonicSubmodule n (d - 2 * (j : ℕ))).map
    (polynomialRadiusPowerLinearMap (j : ℕ))

/-- Membership in a radial-harmonic piece: the elements are exactly the radial powers of harmonic
polynomials of the complementary degree. -/
theorem mem_radialHarmonicCliffordPiece
    {n d : ℕ} {j : Fin (d / 2 + 1)} {f : CliffordPolynomial n} :
    f ∈ radialHarmonicCliffordPiece n d j ↔
      ∃ H ∈ homogeneousHarmonicSubmodule n (d - 2 * (j : ℕ)),
        polynomialRadiusPower (j : ℕ) H = f := by
  simp [radialHarmonicCliffordPiece, Submodule.mem_map]

/-- Each radial-harmonic piece consists of polynomials homogeneous of degree `d`. -/
theorem radialHarmonicCliffordPiece_le (n d : ℕ) (j : Fin (d / 2 + 1)) :
    radialHarmonicCliffordPiece n d j ≤
      (homogeneousCliffordSubmodule n d).restrictScalars ℝ := by
  intro f hf
  obtain ⟨H, hH, rfl⟩ := mem_radialHarmonicCliffordPiece.mp hf
  have hj : (j : ℕ) ≤ d / 2 := Nat.lt_succ_iff.mp j.2
  have hmem : H ∈ homogeneousCliffordSubmodule n (d - 2 * (j : ℕ)) :=
    ((mem_homogeneousHarmonicSubmodule H).mp hH).1
  have hpow := polynomialRadiusPower_mem_homogeneous (j : ℕ) hmem
  rwa [show d - 2 * (j : ℕ) + 2 * (j : ℕ) = d by omega] at hpow

/-- **The radial Laplacian identity on Clifford harmonics**: for `K` homogeneous harmonic,
`Δ(|x|^{2(m+1)} K)` is a natural multiple of `|x|^{2m} K`.  The constant is
`2(m+1)(2k+n+2m)`; only its existence is recorded. -/
theorem exists_polynomialLaplacian_polynomialRadiusPower_succ
    {n k : ℕ} {K : CliffordPolynomial n} (hK : K ∈ homogeneousCliffordSubmodule n k)
    (hharm : PolynomialHarmonic K) (m : ℕ) :
    ∃ c : ℕ, polynomialLaplacian (polynomialRadiusPower (m + 1) K) =
      c • polynomialRadiusPower m K :=
  ⟨_, by
    rw [polynomialLaplacian_radiusPower_succ_of_homogeneous m hK,
      show polynomialLaplacian K = 0 from hharm, polynomialRadiusPower_zero_value, zero_add]⟩

/-- The form is `ℕ`-homogeneous in the right argument, a special case of real linearity. -/
theorem cliffordFischerInner_nsmul_right
    {n : ℕ} (c : ℕ) (f g : CliffordPolynomial n) :
    cliffordFischerInner f (c • g) = c • cliffordFischerInner f g :=
  map_nsmul (cliffordFischerBilin n f) c g

/-- Radial powers of harmonic polynomials with distinct exponents are orthogonal, the case
`s < t`: by adjointness `⟨|x|^{2(s+1)} H, |x|^{2t} K⟩ = ⟨|x|^{2s} H, Δ(|x|^{2t} K)⟩`, and
`Δ(|x|^{2t} K)` is a multiple of `|x|^{2(t-1)} K`. -/
theorem cliffordFischerInner_polynomialRadiusPower_eq_zero_of_lt
    {n l : ℕ} {H K : CliffordPolynomial n} (hH : PolynomialHarmonic H)
    (hK : K ∈ homogeneousCliffordSubmodule n l) (hKh : PolynomialHarmonic K) (s : ℕ) :
    ∀ t, s < t →
      cliffordFischerInner (polynomialRadiusPower s H) (polynomialRadiusPower t K) = 0 := by
  induction s with
  | zero =>
      intro t ht
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      rw [polynomialRadiusPower_zero, polynomialRadiusPower_succ, ← cliffordFischerInner_conj,
        cliffordFischerInner_polynomialRadiusSquared_eq_zero_of_harmonic hH, map_zero]
  | succ s ih =>
      intro t ht
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      obtain ⟨c, hc⟩ := exists_polynomialLaplacian_polynomialRadiusPower_succ hK hKh m
      rw [polynomialRadiusPower_succ, cliffordFischerInner_polynomialRadiusSquared, hc,
        cliffordFischerInner_nsmul_right, ih m (by omega), smul_zero]

/-- **The radial-harmonic pieces are pairwise orthogonal** for the Clifford-valued Fischer
form: the Clifford-valued harmonic grading `P_d = ⨁_j |x|^{2j} H_{d-2j}` is an orthogonal
family. -/
theorem cliffordFischerInner_radialHarmonicCliffordPiece_eq_zero_of_ne
    {n d : ℕ} {i j : Fin (d / 2 + 1)} (hij : i ≠ j)
    {f : CliffordPolynomial n} (hf : f ∈ radialHarmonicCliffordPiece n d i)
    {g : CliffordPolynomial n} (hg : g ∈ radialHarmonicCliffordPiece n d j) :
    cliffordFischerInner f g = 0 := by
  obtain ⟨H, hH, rfl⟩ := mem_radialHarmonicCliffordPiece.mp hf
  obtain ⟨K, hK, rfl⟩ := mem_radialHarmonicCliffordPiece.mp hg
  obtain ⟨hHh, hHharm⟩ := (mem_homogeneousHarmonicSubmodule H).mp hH
  obtain ⟨hKh, hKharm⟩ := (mem_homogeneousHarmonicSubmodule K).mp hK
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact cliffordFischerInner_polynomialRadiusPower_eq_zero_of_lt hHharm hKh hKharm i j h
  · rw [← cliffordFischerInner_conj,
      cliffordFischerInner_polynomialRadiusPower_eq_zero_of_lt hKharm hHh hHharm j i h, map_zero]

end CliffordAnalysis
