/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Spherical.Completeness
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.L2Space

/-!
# `L²(S^{n−1})`-orthogonality of spherical monogenics and spherical harmonics

With the pairings `⟨f, g⟩_σ = ∫_{S^{n−1}} f̄ g dσ` and `∫ [f̄ g]₀ dσ` of
`Spherical/SphereIntegral.lean`, restrictions to the sphere of homogeneous polynomials of
different degrees are orthogonal when they are monogenic, or harmonic — Clifford-valued, and
classical real-valued spherical harmonics as well.  Inside one degree, the two pieces of the
Fischer splitting `H_k = M_k ⊕ x M_{k−1}` are orthogonal too.

The source is [DSS92, II.1.3, Theorems 1.3.1 and 1.3.2, pp. 161–163], on `S^m ⊂ ℝ^{m+1}`
(`m + 1 = n` here): `(P_k, P_l) = (Q_k, Q_l) = 0` for `k ≠ l` and `(P_k, Q_l) = 0` for all
`k`, `l`, with `P` inner and `Q` outer spherical monogenics, and `H(k) = M⁺(k) ⊕ M⁻(k − 1)`
orthogonal.  An outer spherical monogenic of order `l` is `I* P_l` for an inner `P_l`
(`Spherical/OuterMonogenic.lean`, `n ≥ 2`), and on the sphere `I* P_l (ω) = ω P_l(ω)`
(`smoothInversion`: the Cauchy kernel `x/|x|ⁿ` and `x/|x|²` fix `ω`), so it is stated here in
that form, `ω M_l`; that identity is `smoothInversion_euclideanSpaceEquiv` (`HilbertSum`).
The source proves the theorems by Cauchy's theorem and the spherical Dirac operator; here they
are read off the Gaussian pairing, and no divergence theorem is needed.

## Proof

Nothing is integrated here.  Every statement is first proved for the Gaussian inner product
`hermiteInner` on `ℝⁿ` and then carried to the sphere by the bridge
`hermiteInner_eq_zero_iff_sphereInner_eq_zero` (homogeneous arguments, `0 < n`); for `n = 0`
the sphere is empty and every pairing is `0` (`sphereInner_of_eq_zero`), so the sphere
statements carry no hypothesis on `n`.  On `ℝⁿ`:

* the adjointness `⟨(D − x) P, Q⟩ = ⟨P, D Q⟩` of [DSS92, III.1.2.2, Proposition 1, p. 304],
  solved for the position term, is `⟨x P, Q⟩ = ⟨D P, Q⟩ − ⟨P, D Q⟩`
  (`hermiteInner_polynomialPosition_left`), so `x M ⊥ N` for monogenic `M`, `N` of any degrees;
* monogenics of different degrees are orthogonal (`hermiteInner_eq_zero_of_ne`, the `s = t = 0`
  case of [DSS92, III.1.2.3, Theorem 3, p. 305]); with the previous rule and
  `D(x^a M) = −κ(a) x^{a−1} M`, induction on `a + b` gives `x^a M_k ⊥ x^b M_l` for `k ≠ l` and
  all `a`, `b` (`hermiteInner_polynomialPositionPower_eq_zero_of_ne`);
* a harmonic polynomial of degree `k ≥ 1` is `A + x B` with `A ∈ M_k`, `B ∈ M_{k−1}`
  (`homogeneousHarmonic_exists_monogenic_add_polynomialPosition`, for `0 < n`); pairing the
  pieces gives harmonic orthogonality (`hermiteInner_homogeneousHarmonic_eq_zero_of_ne`);
* a real harmonic `p` embeds as the Clifford harmonic `p · 1`, and `∫ [p̄ q]₀ dσ = ∫ p q dσ`.

## Main results

* `sphereInner_homogeneousMonogenic_eq_zero_of_ne`, `sphereInner_sphericalMonogenic_eq_zero_of_ne`
  and their real forms — **spherical monogenics of different degrees are orthogonal**.
* `sphereInner_homogeneousMonogenic_polynomialPosition_eq_zero` — `M_k ⊥ ω M_l` on the sphere for
  all `k`, `l`; at `l = k − 1`, the pieces of `H_k = M_k ⊕ x M_{k−1}` are orthogonal.
* `sphereInner_polynomialPositionPower_eq_zero_of_ne` — `x^a M_k ⊥ x^b M_l` for `k ≠ l`.
* `sphereInner_homogeneousHarmonic_eq_zero_of_ne` and its real form — **Clifford-valued spherical
  harmonics of different degrees are orthogonal**.
* `integral_scalarSphereRestrict_mul_eq_zero_of_ne`, `integral_sphericalHarmonic_mul_eq_zero_of_ne`
  — **classical spherical harmonics of different degrees are orthogonal**:
  `∫_{S^{n−1}} p q dσ = 0`.
* `sphericalHarmonicLp_orthogonalFamily`, `sphericalHarmonicLp_isHilbertSum` — with the
  completeness of `Spherical/Completeness.lean`, **`L²(S^{n−1}) = ⨁̂_k H_k`**: the spherical
  harmonics of the different degrees, as subspaces of `L²(σ)`, form a Hilbert sum (mathlib's
  `IsHilbertSum`), so every `f ∈ L²(σ)` is the `L²`-convergent sum of its projections.

## What is not here

Parseval and the Clifford-valued Hilbert sum (`Spherical/HilbertSum.lean`); the norms of
spherical harmonics or monogenics.  The orthogonality of the
CK-monogenic Fischer pieces `CK(x^s M_{k−s})` in `L²(Sⁿ)`
([DSS92, III.2.2, Theorem 2.2.3 (ii), p. 315]) is not proved: its proof reduces, on each slice
`S^{n−1}` of `Sⁿ`, to exactly `M_k ⊥ M_l` (`k ≠ l`) and `M_k ⊥ ω M_l` proved here; CK polynomials
are realized on `ℝ × ℝⁿ` (`ckRealize`, `Axial/Realization.lean`), but there is no pairing on
`Sⁿ` for the `Cl_{0,n}`-valued functions they give (`sphereInner` pairs `Cl_{0,m}`-valued
functions on `S^{m−1}` only), and no Fubini step for the Gaussian on `ℝ × ℝⁿ`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The Gaussian pairing: the missing left-hand rules -/

/-- The pairing vanishes when its first argument does. -/
theorem hermiteInner_zero_left (Q : CliffordPolynomial n) : hermiteInner 0 Q = 0 := by
  rw [← cliffordConj_hermiteInner, hermiteInner_zero_right, map_zero]

/-- The pairing is additive in its first argument. -/
theorem hermiteInner_add_left (P₁ P₂ Q : CliffordPolynomial n) :
    hermiteInner (P₁ + P₂) Q = hermiteInner P₁ Q + hermiteInner P₂ Q := by
  rw [← cliffordConj_hermiteInner Q, hermiteInner_add_right, map_add, cliffordConj_hermiteInner,
    cliffordConj_hermiteInner]

/-- The pairing is subtractive in its first argument. -/
theorem hermiteInner_sub_left (P₁ P₂ Q : CliffordPolynomial n) :
    hermiteInner (P₁ - P₂) Q = hermiteInner P₁ Q - hermiteInner P₂ Q := by
  rw [sub_eq_add_neg, hermiteInner_add_left, hermiteInner_neg_left, ← sub_eq_add_neg]

/-- **Multiplication by `x` across the Gaussian pairing**: `⟨x P, Q⟩ = ⟨D P, Q⟩ − ⟨P, D Q⟩`.
This is the adjointness `⟨(D − x) P, Q⟩ = ⟨P, D Q⟩` of [DSS92, III.1.2.2, Proposition 1,
p. 304] (`hermiteInner_dirac_sub_position`), solved for the position term. -/
theorem hermiteInner_polynomialPosition_left (P Q : CliffordPolynomial n) :
    hermiteInner (polynomialPosition P) Q =
      hermiteInner (polynomialDirac P) Q - hermiteInner P (polynomialDirac Q) := by
  rw [← hermiteInner_dirac_sub_position, hermiteInner_sub_left, sub_sub_cancel]

/-- **`x M ⊥ N` for monogenic `M`, `N`**, of any degrees, for the Gaussian pairing. -/
theorem hermiteInner_polynomialPosition_left_eq_zero {M N : CliffordPolynomial n}
    (hM : PolynomialMonogenic M) (hN : PolynomialMonogenic N) :
    hermiteInner (polynomialPosition M) N = 0 := by
  rw [hermiteInner_polynomialPosition_left, show polynomialDirac M = 0 from hM,
    show polynomialDirac N = 0 from hN, hermiteInner_zero_left, hermiteInner_zero_right,
    sub_zero]

/-- **`M ⊥ x N` for monogenic `M`, `N`**, of any degrees, for the Gaussian pairing. -/
theorem hermiteInner_polynomialPosition_right_eq_zero {M N : CliffordPolynomial n}
    (hM : PolynomialMonogenic M) (hN : PolynomialMonogenic N) :
    hermiteInner M (polynomialPosition N) = 0 := by
  rw [← cliffordConj_hermiteInner, hermiteInner_polynomialPosition_left_eq_zero hN hM, map_zero]

/-- `D (x^a M)` is a real multiple of `x^{a−1} M` for `M` homogeneous monogenic (`0` when
`a = 0`); the constant is `−κ(a)` of `polynomialDirac_polynomialPositionPower_succ`. -/
theorem exists_polynomialDirac_polynomialPositionPower {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hMm : PolynomialMonogenic M) (a : ℕ) :
    ∃ c : ℝ, polynomialDirac (polynomialPositionPower a M) =
      c • polynomialPositionPower (a - 1) M := by
  cases a with
  | zero => exact ⟨0, by rw [polynomialPositionPower_zero, zero_smul]; exact hMm⟩
  | succ a =>
      exact ⟨-positionPowerDiracConstant n k (a + 1), by
        rw [polynomialDirac_polynomialPositionPower_succ hM hMm, Nat.add_sub_cancel]
        exact (neg_smul _ _).symm⟩

/-- **The Fischer pieces `x^a M_k` and `x^b M_l` are Gaussian-orthogonal for `k ≠ l`**, for every
`a` and `b`.  Strong induction on `a + b`: `⟨x^{a+1} M, x^b N⟩ = ⟨D(x^a M), x^b N⟩ −
⟨x^a M, D(x^b N)⟩` (`hermiteInner_polynomialPosition_left`) lowers `a + b` by one on both
sides, and `a = b = 0` is `hermiteInner_eq_zero_of_ne`. -/
theorem hermiteInner_polynomialPositionPower_eq_zero_of_ne {k l : ℕ} {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hMm : PolynomialMonogenic M)
    (hN : N ∈ homogeneousCliffordSubmodule n l) (hNm : PolynomialMonogenic N) (hkl : k ≠ l)
    (a b : ℕ) :
    hermiteInner (polynomialPositionPower a M) (polynomialPositionPower b N) = 0 := by
  -- the statement for all pairs with `a + b = m`, by strong induction on `m`
  suffices h : ∀ m : ℕ, ∀ (k l : ℕ) (M N : CliffordPolynomial n),
      M ∈ homogeneousCliffordSubmodule n k → PolynomialMonogenic M →
      N ∈ homogeneousCliffordSubmodule n l → PolynomialMonogenic N → k ≠ l →
      ∀ a b : ℕ, a + b = m →
        hermiteInner (polynomialPositionPower a M) (polynomialPositionPower b N) = 0 from
    h (a + b) k l M N hM hMm hN hNm hkl a b rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    -- the step `a + 1`, for any pair of degrees
    have step : ∀ (k l : ℕ) (M N : CliffordPolynomial n),
        M ∈ homogeneousCliffordSubmodule n k → PolynomialMonogenic M →
        N ∈ homogeneousCliffordSubmodule n l → PolynomialMonogenic N → k ≠ l →
        ∀ a b : ℕ, a + 1 + b = m →
          hermiteInner (polynomialPositionPower (a + 1) M) (polynomialPositionPower b N) = 0 := by
      intro k l M N hM hMm hN hNm hkl a b hab
      obtain ⟨c, hc⟩ := exists_polynomialDirac_polynomialPositionPower hM hMm a
      obtain ⟨d, hd⟩ := exists_polynomialDirac_polynomialPositionPower hN hNm b
      rw [polynomialPositionPower_succ, hermiteInner_polynomialPosition_left, hc, hd,
        hermiteInner_smul_left, hermiteInner_smul_right,
        ih (a - 1 + b) (by omega) k l M N hM hMm hN hNm hkl _ _ rfl,
        ih (a + (b - 1)) (by omega) k l M N hM hMm hN hNm hkl _ _ rfl, smul_zero, smul_zero,
        sub_zero]
    intro k l M N hM hMm hN hNm hkl a b hab
    cases a with
    | succ a => exact step k l M N hM hMm hN hNm hkl a b hab
    | zero =>
      cases b with
      | zero => exact hermiteInner_eq_zero_of_ne hM hMm hN hNm hkl
      | succ b =>
          rw [← cliffordConj_hermiteInner,
            step l k N M hN hNm hM hMm (Ne.symm hkl) b 0 (by omega), map_zero]

/-! ## The sphere: `n = 0` -/

/-- For `n = 0` every sphere pairing vanishes: `S^{-1}` is empty (`unitSphere_zero_isEmpty`). -/
theorem sphereInner_of_eq_zero (hn : n = 0) (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereInner f g = 0 := by
  subst hn
  rw [sphereInner, sphereIntegral, Measure.eq_zero_of_isEmpty (sphereMeasure 0),
    integral_zero_measure, map_zero]

/-- **Gaussian orthogonality gives sphere orthogonality**, for homogeneous polynomials and every
`n`: for `0 < n` this is the bridge `hermiteInner_eq_zero_iff_sphereInner_eq_zero`, for `n = 0`
the sphere is empty. -/
theorem sphereInner_sphereRestrict_eq_zero_of_hermiteInner_eq_zero {k l : ℕ}
    {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hQ : Q ∈ homogeneousCliffordSubmodule n l)
    (h : hermiteInner P Q = 0) :
    sphereInner (sphereRestrict n P) (sphereRestrict n Q) = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact sphereInner_of_eq_zero hn _ _
  · exact (hermiteInner_eq_zero_iff_sphereInner_eq_zero hn hP hQ).1 h

/-- The real pairing of restricted polynomials vanishes with the Clifford-valued one. -/
theorem sphereScalarInner_sphereRestrict_eq_zero_of_sphereInner_eq_zero
    {P Q : CliffordPolynomial n}
    (h : sphereInner (sphereRestrict n P) (sphereRestrict n Q) = 0) :
    sphereScalarInner (sphereRestrict n P) (sphereRestrict n Q) = 0 := by
  rw [sphereScalarInner_eq_cliffordScalarCoord_sphereInner
    (continuous_sphereCoordinates_sphereRestrict P)
    (continuous_sphereCoordinates_sphereRestrict Q), h, map_zero]

/-! ## Spherical monogenics -/

/-- **Spherical monogenics of different degrees are orthogonal in `L²(S^{n−1})`**, Clifford-valued:
for `M`, `N` homogeneous monogenic of degrees `k ≠ l`, `∫_{S^{n−1}} M̄ N dσ = 0`
([DSS92, II.1.3, Theorem 1.3.2 (iii), p. 162], `(P_k, P_l) = 0`). -/
theorem sphereInner_homogeneousMonogenic_eq_zero_of_ne {k l : ℕ} {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hN : N ∈ homogeneousMonogenicSubmodule n l)
    (hkl : k ≠ l) :
    sphereInner (sphereRestrict n M) (sphereRestrict n N) = 0 := by
  rw [mem_homogeneousMonogenicSubmodule] at hM hN
  exact sphereInner_sphereRestrict_eq_zero_of_hermiteInner_eq_zero hM.1 hN.1
    (hermiteInner_eq_zero_of_ne hM.1 hM.2 hN.1 hN.2 hkl)

/-- The real form: `∫_{S^{n−1}} [M̄ N]₀ dσ = 0` for spherical monogenics of degrees `k ≠ l`. -/
theorem sphereScalarInner_homogeneousMonogenic_eq_zero_of_ne {k l : ℕ}
    {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hN : N ∈ homogeneousMonogenicSubmodule n l)
    (hkl : k ≠ l) :
    sphereScalarInner (sphereRestrict n M) (sphereRestrict n N) = 0 :=
  sphereScalarInner_sphereRestrict_eq_zero_of_sphereInner_eq_zero
    (sphereInner_homogeneousMonogenic_eq_zero_of_ne hM hN hkl)

/-- The same, stated on the sphere: the spaces `sphericalMonogenicSubmodule n k` and
`sphericalMonogenicSubmodule n l` are orthogonal for `⟨·, ·⟩_σ` when `k ≠ l`. -/
theorem sphereInner_sphericalMonogenic_eq_zero_of_ne {k l : ℕ}
    {F G : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : F ∈ sphericalMonogenicSubmodule n k) (hG : G ∈ sphericalMonogenicSubmodule n l)
    (hkl : k ≠ l) :
    sphereInner F G = 0 := by
  obtain ⟨M, hM, rfl⟩ := hF
  obtain ⟨N, hN, rfl⟩ := hG
  exact sphereInner_homogeneousMonogenic_eq_zero_of_ne hM hN hkl

/-- The real form on the sphere. -/
theorem sphereScalarInner_sphericalMonogenic_eq_zero_of_ne {k l : ℕ}
    {F G : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : F ∈ sphericalMonogenicSubmodule n k) (hG : G ∈ sphericalMonogenicSubmodule n l)
    (hkl : k ≠ l) :
    sphereScalarInner F G = 0 := by
  obtain ⟨M, hM, rfl⟩ := hF
  obtain ⟨N, hN, rfl⟩ := hG
  exact sphereScalarInner_homogeneousMonogenic_eq_zero_of_ne hM hN hkl

/-! ## The Fischer pieces on the sphere -/

/-- **`M ⊥ x N` on the sphere**, for `M`, `N` homogeneous monogenic of *any* degrees
`k`, `l`: `∫_{S^{n−1}} M̄ ω N dσ = 0`.  At `l = k − 1` this is the orthogonality of the two
pieces `M_k` and `x M_{k−1}` of the harmonic Fischer splitting `H_k = M_k ⊕ x M_{k−1}`.
[DSS92, II.1.3, Theorem 1.3.1, p. 161, and Theorem 1.3.2 (iv), p. 162], with the outer spherical
monogenic `Q_l` in its form `ω P_l` on the sphere (module docstring). -/
theorem sphereInner_homogeneousMonogenic_polynomialPosition_eq_zero {k l : ℕ}
    {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hN : N ∈ homogeneousMonogenicSubmodule n l) :
    sphereInner (sphereRestrict n M) (sphereRestrict n (polynomialPosition N)) = 0 := by
  rw [mem_homogeneousMonogenicSubmodule] at hM hN
  exact sphereInner_sphereRestrict_eq_zero_of_hermiteInner_eq_zero hM.1
    (polynomialPosition_mem_homogeneous hN.1)
    (hermiteInner_polynomialPosition_right_eq_zero hM.2 hN.2)

/-- The real form of `M ⊥ x N` on the sphere. -/
theorem sphereScalarInner_homogeneousMonogenic_polynomialPosition_eq_zero {k l : ℕ}
    {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hN : N ∈ homogeneousMonogenicSubmodule n l) :
    sphereScalarInner (sphereRestrict n M) (sphereRestrict n (polynomialPosition N)) = 0 :=
  sphereScalarInner_sphereRestrict_eq_zero_of_sphereInner_eq_zero
    (sphereInner_homogeneousMonogenic_polynomialPosition_eq_zero hM hN)

/-- **`x^a M_k ⊥ x^b M_l` on the sphere for `k ≠ l`**, for every `a` and `b`; `a = b = 1` is
`(Q_k, Q_l) = 0` of [DSS92, II.1.3, Theorem 1.3.2 (iii), p. 162] in the form `Q = ω P`. -/
theorem sphereInner_polynomialPositionPower_eq_zero_of_ne {k l : ℕ} {M N : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hN : N ∈ homogeneousMonogenicSubmodule n l)
    (hkl : k ≠ l) (a b : ℕ) :
    sphereInner (sphereRestrict n (polynomialPositionPower a M))
      (sphereRestrict n (polynomialPositionPower b N)) = 0 := by
  rw [mem_homogeneousMonogenicSubmodule] at hM hN
  exact sphereInner_sphereRestrict_eq_zero_of_hermiteInner_eq_zero
    (polynomialPositionPower_mem_homogeneous a hM.1) (polynomialPositionPower_mem_homogeneous b hN.1)
    (hermiteInner_polynomialPositionPower_eq_zero_of_ne hM.1 hM.2 hN.1 hN.2 hkl a b)

/-! ## Spherical harmonics -/

/-- A homogeneous harmonic polynomial of degree `k + 1` is `A + x B` with `A`, `B` homogeneous
monogenic of degrees `k + 1`, `k` (`homogeneousHarmonic_exists_monogenic_add_polynomialPosition`,
for `0 < n`), restated with submodule membership. -/
theorem exists_homogeneousMonogenic_add_polynomialPosition (hn : 0 < n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousHarmonicSubmodule n (k + 1)) :
    ∃ A ∈ homogeneousMonogenicSubmodule n (k + 1), ∃ B ∈ homogeneousMonogenicSubmodule n k,
      P = A + polynomialPosition B := by
  obtain ⟨A, B, h⟩ := homogeneousHarmonic_exists_monogenic_add_polynomialPosition hn ⟨P, hP⟩
  exact ⟨A.1, A.2, B.1, B.2, h⟩

/-- A homogeneous harmonic polynomial of degree `0` is monogenic. -/
theorem mem_homogeneousMonogenic_of_mem_homogeneousHarmonic_zero {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousHarmonicSubmodule n 0) : P ∈ homogeneousMonogenicSubmodule n 0 :=
  homogeneous_degree_zero_monogenic ((mem_homogeneousHarmonicSubmodule P).1 hP).1

/-- A harmonic `P` of degree `k` is Gaussian-orthogonal to a monogenic `N` of degree `l ≠ k`. -/
theorem hermiteInner_homogeneousHarmonic_homogeneousMonogenic_eq_zero (hn : 0 < n) {k l : ℕ}
    {P N : CliffordPolynomial n}
    (hP : P ∈ homogeneousHarmonicSubmodule n k) (hN : N ∈ homogeneousMonogenicSubmodule n l)
    (hkl : k ≠ l) :
    hermiteInner P N = 0 := by
  have hN' := (mem_homogeneousMonogenicSubmodule N).1 hN
  cases k with
  | zero =>
      have hP' := (mem_homogeneousMonogenicSubmodule P).1
        (mem_homogeneousMonogenic_of_mem_homogeneousHarmonic_zero hP)
      exact hermiteInner_eq_zero_of_ne hP'.1 hP'.2 hN'.1 hN'.2 hkl
  | succ k =>
      obtain ⟨A, hA, B, hB, rfl⟩ := exists_homogeneousMonogenic_add_polynomialPosition hn hP
      rw [mem_homogeneousMonogenicSubmodule] at hA hB
      rw [hermiteInner_add_left, hermiteInner_eq_zero_of_ne hA.1 hA.2 hN'.1 hN'.2 hkl,
        hermiteInner_polynomialPosition_left_eq_zero hB.2 hN'.2, add_zero]

/-- A harmonic `P` of degree `k` is Gaussian-orthogonal to `x N`, `N` monogenic of degree `l`,
when `k ≠ l + 1`. -/
theorem hermiteInner_homogeneousHarmonic_polynomialPosition_eq_zero (hn : 0 < n) {k l : ℕ}
    {P N : CliffordPolynomial n}
    (hP : P ∈ homogeneousHarmonicSubmodule n k) (hN : N ∈ homogeneousMonogenicSubmodule n l)
    (hkl : k ≠ l + 1) :
    hermiteInner P (polynomialPosition N) = 0 := by
  have hN' := (mem_homogeneousMonogenicSubmodule N).1 hN
  cases k with
  | zero =>
      have hP' := (mem_homogeneousMonogenicSubmodule P).1
        (mem_homogeneousMonogenic_of_mem_homogeneousHarmonic_zero hP)
      exact hermiteInner_polynomialPosition_right_eq_zero hP'.2 hN'.2
  | succ k =>
      obtain ⟨A, hA, B, hB, rfl⟩ := exists_homogeneousMonogenic_add_polynomialPosition hn hP
      rw [mem_homogeneousMonogenicSubmodule] at hA hB
      rw [hermiteInner_add_left, hermiteInner_polynomialPosition_right_eq_zero hA.2 hN'.2,
        zero_add]
      exact hermiteInner_polynomialPositionPower_eq_zero_of_ne hB.1 hB.2 hN'.1 hN'.2
        (by omega) 1 1

/-- **Harmonic polynomials of different degrees are Gaussian-orthogonal**, for `0 < n`: split both
by the Fischer decomposition `H_k = M_k ⊕ x M_{k−1}` and pair the pieces. -/
theorem hermiteInner_homogeneousHarmonic_eq_zero_of_ne (hn : 0 < n) {k l : ℕ}
    {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousHarmonicSubmodule n k) (hQ : Q ∈ homogeneousHarmonicSubmodule n l)
    (hkl : k ≠ l) :
    hermiteInner P Q = 0 := by
  cases l with
  | zero =>
      exact hermiteInner_homogeneousHarmonic_homogeneousMonogenic_eq_zero hn hP
        (mem_homogeneousMonogenic_of_mem_homogeneousHarmonic_zero hQ) hkl
  | succ l =>
      obtain ⟨C, hC, E, hE, rfl⟩ := exists_homogeneousMonogenic_add_polynomialPosition hn hQ
      rw [hermiteInner_add_right,
        hermiteInner_homogeneousHarmonic_homogeneousMonogenic_eq_zero hn hP hC hkl,
        hermiteInner_homogeneousHarmonic_polynomialPosition_eq_zero hn hP hE hkl, add_zero]

/-- **Clifford-valued spherical harmonics of different degrees are orthogonal in
`L²(S^{n−1})`**: for `P`, `Q` homogeneous harmonic of degrees `k ≠ l`,
`∫_{S^{n−1}} P̄ Q dσ = 0`.  No hypothesis on `n`: for `n = 0` the sphere is empty. -/
theorem sphereInner_homogeneousHarmonic_eq_zero_of_ne {k l : ℕ} {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousHarmonicSubmodule n k) (hQ : Q ∈ homogeneousHarmonicSubmodule n l)
    (hkl : k ≠ l) :
    sphereInner (sphereRestrict n P) (sphereRestrict n Q) = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact sphereInner_of_eq_zero hn _ _
  · exact sphereInner_sphereRestrict_eq_zero_of_hermiteInner_eq_zero
      ((mem_homogeneousHarmonicSubmodule P).1 hP).1 ((mem_homogeneousHarmonicSubmodule Q).1 hQ).1
      (hermiteInner_homogeneousHarmonic_eq_zero_of_ne hn hP hQ hkl)

/-- The real form: `∫_{S^{n−1}} [P̄ Q]₀ dσ = 0` for harmonic `P`, `Q` of degrees `k ≠ l`. -/
theorem sphereScalarInner_homogeneousHarmonic_eq_zero_of_ne {k l : ℕ}
    {P Q : CliffordPolynomial n}
    (hP : P ∈ homogeneousHarmonicSubmodule n k) (hQ : Q ∈ homogeneousHarmonicSubmodule n l)
    (hkl : k ≠ l) :
    sphereScalarInner (sphereRestrict n P) (sphereRestrict n Q) = 0 :=
  sphereScalarInner_sphereRestrict_eq_zero_of_sphereInner_eq_zero
    (sphereInner_homogeneousHarmonic_eq_zero_of_ne hP hQ hkl)

/-- The real pairing of two embedded scalar polynomials is the `L²(σ)` product of their
restrictions: `∫ [p̄ q]₀ dσ = ∫ p q dσ`. -/
theorem sphereScalarInner_ofMvPolynomial (p q : MvPolynomial (Fin n) ℝ) :
    sphereScalarInner (sphereRestrict n (CliffordPolynomial.ofMvPolynomial p))
        (sphereRestrict n (CliffordPolynomial.ofMvPolynomial q)) =
      ∫ ω, scalarSphereRestrict n p ω * scalarSphereRestrict n q ω ∂sphereMeasure n := by
  rw [sphereScalarInner]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [sphereRestrict_apply, CliffordPolynomial.ofMvPolynomial, cliffordPolynomialRealize_tmul,
    cliffordConj_one, cliffordScalarCoord_one]
  ring

/-- **Classical spherical harmonics of different degrees are orthogonal in `L²(S^{n−1})`**:
for real homogeneous harmonic `p`, `q` of degrees `k ≠ l`, `∫_{S^{n−1}} p q dσ = 0`. -/
theorem integral_scalarSphereRestrict_mul_eq_zero_of_ne {k l : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) (hq : q ∈ scalarHarmonicSubmodule n l)
    (hkl : k ≠ l) :
    ∫ ω, scalarSphereRestrict n p ω * scalarSphereRestrict n q ω ∂sphereMeasure n = 0 := by
  rw [mem_scalarHarmonicSubmodule] at hp hq
  have hP : CliffordPolynomial.ofMvPolynomial p ∈ homogeneousHarmonicSubmodule n k :=
    (mem_homogeneousHarmonicSubmodule _).2 ⟨CliffordPolynomial.ofMvPolynomial_mem_homogeneous hp.1,
      (polynomialHarmonic_ofMvPolynomial_iff p).2 hp.2⟩
  have hQ : CliffordPolynomial.ofMvPolynomial q ∈ homogeneousHarmonicSubmodule n l :=
    (mem_homogeneousHarmonicSubmodule _).2 ⟨CliffordPolynomial.ofMvPolynomial_mem_homogeneous hq.1,
      (polynomialHarmonic_ofMvPolynomial_iff q).2 hq.2⟩
  rw [← sphereScalarInner_ofMvPolynomial]
  exact sphereScalarInner_homogeneousHarmonic_eq_zero_of_ne hP hQ hkl

/-- The same, stated on the sphere: `sphericalHarmonicSubmodule n k` and
`sphericalHarmonicSubmodule n l` are orthogonal in `L²(S^{n−1})` when `k ≠ l`. -/
theorem integral_sphericalHarmonic_mul_eq_zero_of_ne {k l : ℕ} {F G : unitSphere n → ℝ}
    (hF : F ∈ sphericalHarmonicSubmodule n k) (hG : G ∈ sphericalHarmonicSubmodule n l)
    (hkl : k ≠ l) :
    ∫ ω, F ω * G ω ∂sphereMeasure n = 0 := by
  obtain ⟨p, hp, rfl⟩ := hF
  obtain ⟨q, hq, rfl⟩ := hG
  exact integral_scalarSphereRestrict_mul_eq_zero_of_ne hp hq hkl

/-! ## `L²(S^{n−1})` as the Hilbert sum of the spherical harmonics -/

/-- **Spherical harmonics of different degrees are orthogonal in `L²(σ)`**, as elements of
mathlib's `Lp` space with its inner product: `⟪f, g⟫ = ∫ f g dσ = 0`. -/
theorem inner_sphericalHarmonicLp_eq_zero_of_ne {k l : ℕ} {f g : Lp ℝ 2 (sphereMeasure n)}
    (hf : f ∈ sphericalHarmonicLp n k) (hg : g ∈ sphericalHarmonicLp n l) (hkl : k ≠ l) :
    inner ℝ f g = 0 := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  rw [L2.inner_def, ← integral_scalarSphereRestrict_mul_eq_zero_of_ne hp hq hkl]
  refine integral_congr_ae ?_
  filter_upwards [sphereRestrictLp_ae_eq p, sphereRestrictLp_ae_eq q] with u hpu hqu
  rw [hpu, hqu]
  simp [mul_comm]

/-- The degree-`k` spherical harmonics in `L²(σ)` are finite-dimensional. -/
instance sphericalHarmonicLp.instFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (sphericalHarmonicLp n k) :=
  Module.Finite.map _ _

/-- The spherical harmonics of the different degrees form an orthogonal family in `L²(σ)`. -/
theorem sphericalHarmonicLp_orthogonalFamily :
    OrthogonalFamily ℝ (fun k => sphericalHarmonicLp n k)
      fun k => (sphericalHarmonicLp n k).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.2 fun _ _ hkl =>
    Submodule.isOrtho_iff_inner_eq.2 fun _ hf _ hg =>
      inner_sphericalHarmonicLp_eq_zero_of_ne hf hg hkl

/-- **`L²(S^{n−1}) = ⨁̂_k H_k`**: the spherical harmonics of the different degrees form a Hilbert
sum of `L²(σ)` — orthogonality (`sphericalHarmonicLp_orthogonalFamily`) plus completeness
(`iSup_sphericalHarmonicLp_topologicalClosure`, `Spherical/Completeness.lean`), through mathlib's
`IsHilbertSum.mkInternal`.  No hypothesis on `n`. -/
theorem sphericalHarmonicLp_isHilbertSum :
    IsHilbertSum ℝ (fun k => sphericalHarmonicLp n k)
      fun k => (sphericalHarmonicLp n k).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _ sphericalHarmonicLp_orthogonalFamily
    iSup_sphericalHarmonicLp_topologicalClosure.ge

end CliffordAnalysis
