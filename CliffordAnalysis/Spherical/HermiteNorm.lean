/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.SphereIntegral

/-!
# The closed-form norms of the Clifford–Hermite polynomials

[DSS92, III.1.2.3, Theorem 6, pp. 306–307] evaluates the normalizing constants
`γ_{s,n,k} = ⟨H_s(M_k), H_s(M_k)⟩` of the Clifford–Hermite polynomials for the Gaussian inner
product of `Smooth/HermiteOrthogonality.lean`.  There the norm recursion
`⟨H_{s+1} M, H_{s+1} M⟩ = C(s + 1) ⟨H_s M, H_s M⟩` is proved, with `C(t) = t` for even `t` and
`C(t) = t + 2k + n − 1` for odd `t` (`positionPowerDiracConstant`), and
`Spherical/SphereIntegral.lean` proves the bridge `⟨P, Q⟩ = 2^{(n+k+l)/2−1} Γ((n+k+l)/2) ⟨P|_S, Q|_S⟩_σ`
for homogeneous `P`, `Q`.  This file puts the two together.  For a homogeneous monogenic `M` of
degree `k`, `0 < n`, and `a = k + n/2`:

* `hermiteInner_self_eq_smul_sphereInner` — `⟨M, M⟩ = 2^{a−1} Γ(a) · ∫_{S^{n−1}} M̄ M dσ`;
* `hermiteInner_cliffordHermite_self_eq_gamma` — the recursion iterated,
  `⟨H_s M, H_s M⟩ = 2^s ⌊s/2⌋! Γ(⌈s/2⌉ + a) / Γ(a) · ⟨M, M⟩`, from the products
  `∏_{u<2p} C(u+1) = 2^p p! ∏_{j<p} (2j + 2k + n)` (`prod_positionPowerDiracConstant_two_mul`)
  and `Γ(a) ∏_{j<p} (2j + 2k + n) = 2^p Γ(p + a)` (`gamma_mul_prod_two_mul_add`);
* `hermiteInner_cliffordHermite_two_mul_self`, `hermiteInner_cliffordHermite_two_mul_add_one_self`,
  `hermiteInner_cliffordHermite_self_eq_smul_sphereInner` — **Theorem 6**:

  `⟨H_{2p} M, H_{2p} M⟩ = 2^{2p+a−1} p! Γ(p + a) · ∫ M̄ M dσ`,
  `⟨H_{2p+1} M, H_{2p+1} M⟩ = 2^{2p+a} p! Γ(p + 1 + a) · ∫ M̄ M dσ`,

  in one formula `2^{s+a−1} ⌊s/2⌋! Γ(⌈s/2⌉ + a) · ∫ M̄ M dσ`, together with the scalar parts
  (`cliffordScalarCoord_hermiteInner_cliffordHermite_self`) and their positivity for `M ≠ 0`
  (`cliffordScalarCoord_hermiteInner_cliffordHermite_self_pos`);
* `hermiteInner_cliffordHermite_one_self` — the case `k = 0`, `M = 1`:
  `⟨H_s(1), H_s(1)⟩ = 2^s ⌊s/2⌋! Γ(⌈s/2⌉ + n/2) / Γ(n/2) · (2π)^{n/2}`.

## Comparison with the source

The source's constants agree with these.  Its proof evaluates `γ_{0,m,k} = ∫₀^∞ r^{m−1+2k}
e^{−r²/2} A_m dr` with `A_m = 2π^{m/2}/Γ(m/2)` the area of `S^{m−1}`, which is `⟨P_k, P_k⟩` only
when `∫_{S^{m−1}} P̄_k P_k dσ = A_m`; that normalization of `P_k` is tacit.  This file keeps the
sphere integral: its constants times `A_n` are the source's, and at `k = 0`, `M = 1`, where the
sphere integral is `A_n`, `hermiteInner_cliffordHermite_one_self` is the source's formula with
nothing assumed.  The pairing is Clifford-valued, and so is `∫ M̄ M dσ`; the scalar statements
are the ones about norms.  The source's `n` is the Hermite index, the library's `s`, and its
`m` the dimension, the library's `n`; its recursion is stated "for `n > 1`" but holds from index
`1` (here `hermiteInner_cliffordHermite_succ_self`, every `s`).

## What is not here

Completeness ([DSS92, III.1.2.3, Theorem 5]) is `Spherical/HermiteCompleteness.lean`; the
normalized `H_s(M_k^{(i)})` are not assembled into an explicit orthonormal basis.  The sphere integral `∫ M̄ M dσ` is not
evaluated further: for a general `M` it is what the norm of `M` in `L²(σ)` is.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The Gaussian norm of a homogeneous polynomial -/

/-- **`⟨M, M⟩` as a sphere integral**: for `0 < n` and `M` homogeneous of degree `k`,
`⟨M, M⟩ = 2^{(n+2k)/2−1} Γ((n+2k)/2) · ∫_{S^{n−1}} M̄ M dσ`.  The bridge at `P = Q = M`. -/
theorem hermiteInner_self_eq_smul_sphereInner (hn : 0 < n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) :
    hermiteInner M M =
      gaussianRadialFactor (n + 2 * k) • sphereInner (sphereRestrict n M) (sphereRestrict n M) := by
  rw [hermiteInner_eq_smul_sphereInner hn hM hM, show n + k + k = n + 2 * k by ring]

/-- The scalar part: `[⟨M, M⟩]₀ = 2^{(n+2k)/2−1} Γ((n+2k)/2) · ∫_{S^{n−1}} [M̄ M]₀ dσ`. -/
theorem cliffordScalarCoord_hermiteInner_self (hn : 0 < n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) :
    cliffordScalarCoord n (hermiteInner M M) =
      gaussianRadialFactor (n + 2 * k) *
        sphereScalarInner (sphereRestrict n M) (sphereRestrict n M) := by
  rw [cliffordScalarCoord_hermiteInner_eq_mul_sphereScalarInner hn hM hM,
    show n + k + k = n + 2 * k by ring]

/-! ## The constants of the recursion, multiplied out -/

/-- `C(2p + 1) = 2p + 2k + n`. -/
theorem positionPowerDiracConstant_two_mul_add_one (k p : ℕ) :
    positionPowerDiracConstant n k (2 * p + 1) = 2 * p + 2 * k + n := by
  have h : ¬Even (2 * p + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one p)
  simp only [positionPowerDiracConstant, h, ↓reduceIte]
  push_cast
  ring

/-- `C(2p + 2) = 2p + 2`. -/
theorem positionPowerDiracConstant_two_mul_add_two (k p : ℕ) :
    positionPowerDiracConstant n k (2 * p + 2) = 2 * p + 2 := by
  have h : Even (2 * p + 2) := ⟨p + 1, by ring⟩
  simp only [positionPowerDiracConstant, h, ↓reduceIte]
  push_cast
  ring

/-- The even steps and the odd steps separate:
`∏_{u<2p} C(u+1) = 2^p p! · ∏_{j<p} (2j + 2k + n)`. -/
theorem prod_positionPowerDiracConstant_two_mul (k p : ℕ) :
    ∏ u ∈ Finset.range (2 * p), positionPowerDiracConstant n k (u + 1) =
      (2 ^ p * p.factorial) * ∏ j ∈ Finset.range p, (2 * j + 2 * k + n : ℝ) := by
  induction p with
  | zero => simp
  | succ p ih =>
      rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, Finset.prod_range_succ,
        Finset.prod_range_succ, ih, positionPowerDiracConstant_two_mul_add_one,
        show 2 * p + 1 + 1 = 2 * p + 2 by ring, positionPowerDiracConstant_two_mul_add_two,
        Finset.prod_range_succ, Nat.factorial_succ]
      push_cast
      ring

/-- `∏_{u<2p+1} C(u+1) = 2^p p! · ∏_{j≤p} (2j + 2k + n)`. -/
theorem prod_positionPowerDiracConstant_two_mul_add_one (k p : ℕ) :
    ∏ u ∈ Finset.range (2 * p + 1), positionPowerDiracConstant n k (u + 1) =
      (2 ^ p * p.factorial) * ∏ j ∈ Finset.range (p + 1), (2 * j + 2 * k + n : ℝ) := by
  rw [Finset.prod_range_succ, prod_positionPowerDiracConstant_two_mul,
    positionPowerDiracConstant_two_mul_add_one, Finset.prod_range_succ, mul_assoc]

/-- **The odd factors as a `Γ` ratio**: for `0 < n`, with `a = k + n/2`,
`Γ(a) · ∏_{j<p} (2j + 2k + n) = 2^p Γ(p + a)`. -/
theorem gamma_mul_prod_two_mul_add (hn : 0 < n) (k p : ℕ) :
    Real.Gamma ((k : ℝ) + n / 2) * ∏ j ∈ Finset.range p, (2 * j + 2 * k + n : ℝ) =
      2 ^ p * Real.Gamma (p + ((k : ℝ) + n / 2)) := by
  induction p with
  | zero => simp
  | succ p ih =>
      have hpos : (p : ℝ) + ((k : ℝ) + n / 2) ≠ 0 := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        positivity
      rw [Finset.prod_range_succ, ← mul_assoc, ih, Nat.cast_succ,
        show (p : ℝ) + 1 + ((k : ℝ) + n / 2) = (p + ((k : ℝ) + n / 2)) + 1 by ring,
        Real.Gamma_add_one hpos, pow_succ]
      ring

/-- **All the constants at once**: for `0 < n`, `a = k + n/2`,
`Γ(a) · ∏_{u<s} C(u+1) = 2^s ⌊s/2⌋! Γ(⌈s/2⌉ + a)`. -/
theorem gamma_mul_prod_positionPowerDiracConstant (hn : 0 < n) (k s : ℕ) :
    Real.Gamma ((k : ℝ) + n / 2) *
        ∏ u ∈ Finset.range s, positionPowerDiracConstant n k (u + 1) =
      2 ^ s * (s / 2).factorial * Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + n / 2)) := by
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [prod_positionPowerDiracConstant_two_mul, show 2 * p / 2 = p by omega,
      show (2 * p + 1) / 2 = p by omega, show (2 : ℝ) ^ (2 * p) = 2 ^ p * 2 ^ p by
        rw [two_mul, pow_add]]
    linear_combination (2 ^ p * (p.factorial : ℝ)) * gamma_mul_prod_two_mul_add hn k p
  · rw [prod_positionPowerDiracConstant_two_mul_add_one, show (2 * p + 1) / 2 = p by omega,
      show (2 * p + 1 + 1) / 2 = p + 1 by omega, show (2 : ℝ) ^ (2 * p + 1) = 2 ^ p * 2 ^ (p + 1) by
        rw [← pow_add]; ring_nf]
    linear_combination (2 ^ p * (p.factorial : ℝ)) * gamma_mul_prod_two_mul_add hn k (p + 1)

/-! ## The norms relative to `⟨M, M⟩` -/

/-- `2^s ⌊s/2⌋! Γ(⌈s/2⌉ + a) / Γ(a) · 2^{(n+2k)/2−1} Γ((n+2k)/2) = 2^{s+a−1} ⌊s/2⌋! Γ(⌈s/2⌉ + a)`,
`a = k + n/2`: the `Γ(a)` of the recursion cancels the one of the bridge. -/
theorem gamma_div_mul_gaussianRadialFactor (hn : 0 < n) {k : ℕ} (s : ℕ) :
    2 ^ s * (s / 2).factorial * Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + n / 2)) /
          Real.Gamma ((k : ℝ) + n / 2) * gaussianRadialFactor (n + 2 * k) =
      2 ^ ((s : ℝ) + k + n / 2 - 1) * (s / 2).factorial *
        Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + n / 2)) := by
  have hΓ : Real.Gamma ((k : ℝ) + n / 2) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  have ha : ((n + 2 * k : ℕ) : ℝ) / 2 = (k : ℝ) + n / 2 := by push_cast; ring
  rw [gaussianRadialFactor, ha,
    show (s : ℝ) + k + n / 2 - 1 = ((k : ℝ) + n / 2 - 1) + (s : ℕ) by ring,
    Real.rpow_add (by norm_num), Real.rpow_natCast]
  field_simp

/-- **Theorem 6 for pairs**: for `0 < n`, `M`, `N` homogeneous of degree `k`, `N` monogenic, and
`a = k + n/2`, `⟨H_s M, H_s N⟩ = 2^{s+a−1} ⌊s/2⌋! Γ(⌈s/2⌉ + a) · ∫_{S^{n−1}} M̄ N dσ`. -/
theorem hermiteInner_cliffordHermite_eq_smul_sphereInner (hn : 0 < n) {k : ℕ}
    {M N : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
    (hN : N ∈ homogeneousCliffordSubmodule n k) (hNm : PolynomialMonogenic N) (s : ℕ) :
    hermiteInner (cliffordHermite s M) (cliffordHermite s N) =
      (2 ^ ((s : ℝ) + k + n / 2 - 1) * (s / 2).factorial *
          Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + n / 2))) •
        sphereInner (sphereRestrict n M) (sphereRestrict n N) := by
  have hΓ : Real.Gamma ((k : ℝ) + n / 2) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hermiteInner_cliffordHermite_self hN hNm, hermiteInner_eq_smul_sphereInner hn hM hN,
    smul_smul, show n + k + k = n + 2 * k by ring]
  congr 1
  calc (∏ u ∈ Finset.range s, positionPowerDiracConstant n k (u + 1)) *
        gaussianRadialFactor (n + 2 * k)
      = Real.Gamma ((k : ℝ) + n / 2) *
          (∏ u ∈ Finset.range s, positionPowerDiracConstant n k (u + 1)) /
            Real.Gamma ((k : ℝ) + n / 2) * gaussianRadialFactor (n + 2 * k) := by
        rw [mul_div_cancel_left₀ _ hΓ]
    _ = _ := by
        rw [gamma_mul_prod_positionPowerDiracConstant hn]
        exact gamma_div_mul_gaussianRadialFactor hn s

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hMm : PolynomialMonogenic M)
include hM hMm

/-- **The norm recursion iterated, in `Γ` form**: for `0 < n` and `a = k + n/2`,
`⟨H_s M, H_s M⟩ = 2^s ⌊s/2⌋! Γ(⌈s/2⌉ + a) / Γ(a) · ⟨M, M⟩`. -/
theorem hermiteInner_cliffordHermite_self_eq_gamma (hn : 0 < n) (s : ℕ) :
    hermiteInner (cliffordHermite s M) (cliffordHermite s M) =
      (2 ^ s * (s / 2).factorial * Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + n / 2)) /
          Real.Gamma ((k : ℝ) + n / 2)) • hermiteInner M M := by
  have hΓ : Real.Gamma ((k : ℝ) + n / 2) ≠ 0 := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [hermiteInner_cliffordHermite_self hM hMm, ← gamma_mul_prod_positionPowerDiracConstant hn,
    mul_div_cancel_left₀ _ hΓ]

/-! ## Theorem 6 -/

/-- **The closed-form norms of the Clifford–Hermite polynomials**
([DSS92, III.1.2.3, Theorem 6, pp. 306–307]), both parities in one formula: for `0 < n`,
`M` homogeneous monogenic of degree `k` and `a = k + n/2`,

`⟨H_s M, H_s M⟩ = 2^{s+a−1} ⌊s/2⌋! Γ(⌈s/2⌉ + a) · ∫_{S^{n−1}} M̄ M dσ`. -/
theorem hermiteInner_cliffordHermite_self_eq_smul_sphereInner (hn : 0 < n) (s : ℕ) :
    hermiteInner (cliffordHermite s M) (cliffordHermite s M) =
      (2 ^ ((s : ℝ) + k + n / 2 - 1) * (s / 2).factorial *
          Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + n / 2))) •
        sphereInner (sphereRestrict n M) (sphereRestrict n M) :=
  hermiteInner_cliffordHermite_eq_smul_sphereInner hn hM hM hMm s

/-- **Theorem 6 (i)**, `s = 2p`: `⟨H_{2p} M, H_{2p} M⟩ = 2^{2p+a−1} p! Γ(p + a) · ∫ M̄ M dσ`,
`a = k + n/2`. -/
theorem hermiteInner_cliffordHermite_two_mul_self (hn : 0 < n) (p : ℕ) :
    hermiteInner (cliffordHermite (2 * p) M) (cliffordHermite (2 * p) M) =
      (2 ^ (2 * (p : ℝ) + k + n / 2 - 1) * p.factorial * Real.Gamma (p + ((k : ℝ) + n / 2))) •
        sphereInner (sphereRestrict n M) (sphereRestrict n M) := by
  rw [hermiteInner_cliffordHermite_self_eq_smul_sphereInner hM hMm hn,
    show 2 * p / 2 = p by omega, show (2 * p + 1) / 2 = p by omega]
  push_cast
  rfl

/-- **Theorem 6 (ii)**, `s = 2p + 1`:
`⟨H_{2p+1} M, H_{2p+1} M⟩ = 2^{2p+a} p! Γ(p + 1 + a) · ∫ M̄ M dσ`, `a = k + n/2`. -/
theorem hermiteInner_cliffordHermite_two_mul_add_one_self (hn : 0 < n) (p : ℕ) :
    hermiteInner (cliffordHermite (2 * p + 1) M) (cliffordHermite (2 * p + 1) M) =
      (2 ^ (2 * (p : ℝ) + k + n / 2) * p.factorial *
          Real.Gamma (p + 1 + ((k : ℝ) + n / 2))) •
        sphereInner (sphereRestrict n M) (sphereRestrict n M) := by
  rw [hermiteInner_cliffordHermite_self_eq_smul_sphereInner hM hMm hn,
    show (2 * p + 1) / 2 = p by omega, show (2 * p + 1 + 1) / 2 = p + 1 by omega]
  push_cast
  ring_nf

/-- **The scalar norms**: `[⟨H_s M, H_s M⟩]₀ = 2^{s+a−1} ⌊s/2⌋! Γ(⌈s/2⌉ + a) · ∫ [M̄ M]₀ dσ`,
`a = k + n/2`; the right-hand integral is `∫ |M|² dσ`, the sum of the squared coordinates. -/
theorem cliffordScalarCoord_hermiteInner_cliffordHermite_self (hn : 0 < n) (s : ℕ) :
    cliffordScalarCoord n (hermiteInner (cliffordHermite s M) (cliffordHermite s M)) =
      2 ^ ((s : ℝ) + k + n / 2 - 1) * (s / 2).factorial *
          Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + n / 2)) *
        sphereScalarInner (sphereRestrict n M) (sphereRestrict n M) := by
  rw [hermiteInner_cliffordHermite_self_eq_smul_sphereInner hM hMm hn, map_smul, smul_eq_mul,
    sphereScalarInner_eq_cliffordScalarCoord_sphereInner
      (continuous_sphereCoordinates_sphereRestrict M)
      (continuous_sphereCoordinates_sphereRestrict M)]

/-- **The norms are positive**: for `0 < n` and `M ≠ 0`, `[⟨H_s M, H_s M⟩]₀ > 0`, so every
`H_s M` can be normalized. -/
theorem cliffordScalarCoord_hermiteInner_cliffordHermite_self_pos (hn : 0 < n) (hM0 : M ≠ 0)
    (s : ℕ) :
    0 < cliffordScalarCoord n (hermiteInner (cliffordHermite s M) (cliffordHermite s M)) := by
  rw [cliffordScalarCoord_hermiteInner_cliffordHermite_self hM hMm hn]
  have hΓ : 0 < Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + n / 2)) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    exact Real.Gamma_pos_of_pos (by positivity)
  have hσ : 0 < sphereScalarInner (sphereRestrict n M) (sphereRestrict n M) :=
    sphereScalarInner_self_pos (continuous_sphereCoordinates_sphereRestrict M)
      fun h => hM0 (eq_zero_of_sphereRestrict_eq_zero hn hM h)
  have h2 : (0 : ℝ) < 2 ^ ((s : ℝ) + k + n / 2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hf : (0 : ℝ) < (s / 2).factorial := by exact_mod_cast Nat.factorial_pos _
  positivity

end Monogenic

/-! ## `M = 1` -/

/-- **The norms of `H_s(1)`** ([DSS92, III.1.2.3, Theorem 6] at `k = 0`): for `0 < n`,
`⟨H_s(1), H_s(1)⟩ = 2^s ⌊s/2⌋! Γ(⌈s/2⌉ + n/2) / Γ(n/2) · (2π)^{n/2}`.  This is the source's
formula with nothing tacit: `∫_{S^{n−1}} 1 dσ` is the area `A_n` its proof assumes. -/
theorem hermiteInner_cliffordHermite_one_self (hn : 0 < n) (s : ℕ) :
    hermiteInner (cliffordHermite s (CliffordPolynomial.ofClifford 1))
        (cliffordHermite s (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n))) =
      (2 ^ s * (s / 2).factorial * Real.Gamma (((s + 1) / 2 : ℕ) + (n : ℝ) / 2) /
          Real.Gamma ((n : ℝ) / 2) * Real.sqrt (2 * Real.pi) ^ n) •
        (1 : EuclideanCliffordAlgebra n) := by
  have h := hermiteInner_cliffordHermite_self_eq_gamma
    (CliffordPolynomial.ofClifford_mem_degree_zero (1 : EuclideanCliffordAlgebra n))
    (polynomialDirac_ofClifford 1) hn s
  rw [h, CliffordPolynomial.ofClifford, hermiteInner_one_one, smul_smul]
  norm_num

/-! ## The printed norm of the source -/

/-- **[DSS92, III.1.2.3, proof of Theorem 6, p. 307], as printed, fails**: the printed
`⟨P_k, P_k⟩ = ∫₀^∞ r^{n−1+2k} e^{−r²/2} A_n dr`, `A_n = σ(S^{n−1})`, takes `∫_{S^{n−1}} P̄_k P_k dσ`
to be `A_n`.  For `0 < n` with `A_n ≠ 1` it fails for every `P_k` normalized by
`∫ P̄_k P_k dσ = 1` (`hermiteInner_self_eq_smul_sphereInner`), here a constant `P_0`. -/
theorem not_forall_hermiteInner_self_eq_printed (hn : 0 < n)
    (hA : (sphereMeasure n).real Set.univ ≠ 1) :
    ¬ ∀ (k : ℕ) (P : CliffordPolynomial n), P ∈ homogeneousMonogenicSubmodule n k →
      sphereInner (sphereRestrict n P) (sphereRestrict n P) = 1 →
        hermiteInner P P = (∫ r in Set.Ioi (0 : ℝ),
          r ^ (n - 1 + 2 * k) * Real.exp (-r ^ 2 / 2) * (sphereMeasure n).real Set.univ) • 1 := by
  intro H
  obtain ⟨P, hP, h1⟩ := exists_mem_homogeneousMonogenicSubmodule_zero_sphereInner_self_eq_one hn
  have h := H 0 P hP h1
  rw [hermiteInner_self_eq_smul_sphereInner hn ((mem_homogeneousMonogenicSubmodule P).1 hP).1, h1,
    integral_mul_const, integral_Ioi_pow_mul_exp_neg_sq_div_two] at h
  have h' := smul_left_injective ℝ (one_ne_zero (α := EuclideanCliffordAlgebra n)) h
  have hcast : ((n - 1 + 2 * 0 : ℕ) : ℝ) + 1 = ((n + 2 * 0 : ℕ) : ℝ) := by
    rw [mul_zero, add_zero, add_zero, Nat.cast_sub hn]; push_cast; ring
  simp only [hcast] at h'
  have hpos := gaussianRadialFactor_pos (m := n + 2 * 0) (by omega)
  rw [gaussianRadialFactor] at h' hpos
  exact hA (mul_left_cancel₀ hpos.ne' (by rw [mul_one]; exact h'.symm))

end CliffordAnalysis
