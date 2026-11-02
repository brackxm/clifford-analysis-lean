/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.FischerDirectSum
public import CliffordAnalysis.Polynomial.HomogeneousDimension
public import CliffordAnalysis.Scalar.FischerDirectSum
public import CliffordAnalysis.Spherical.HarmonicPolynomialIrreducibility
public import CliffordAnalysis.Spherical.HarmonicPolynomialInequivalence
public import CliffordAnalysis.Spherical.UnitaryInvariantPolynomial
public import CliffordAnalysis.Spherical.MonogenicEquivariant

/-!
# [BDS10]: Fischer decompositions in Euclidean and Hermitean Clifford analysis

F. Brackx, H. De Schepper and V. Souček, "Fischer decompositions in Euclidean and Hermitean
Clifford analysis," *Archivum Mathematicum* 46(5), 301–321, 2010.

The paper's numbered Euclidean results, each stated as the paper states it and proved by one
declaration of the library.  The paper works on `ℝ^m` with `X = ∑ eₐ Xₐ` and the Dirac operator
`∂ = ∑ eₐ ∂_{Xₐ}` in the complex Clifford algebra `ℂ_m`, with complex-valued polynomials
`P(ℝ^m; ℂ)` in §3 and spinor-valued ones `P(ℝ^m; S)` in §4; `P_k`, `H_k` and `M_k` are the
homogeneous, harmonic homogeneous and monogenic homogeneous polynomials of degree `k`, and
`r² = ‖X‖²`.  The library works with real polynomials on `ℝ^m` (`MvPolynomial (Fin m) ℝ`) and with
`Cl_{0,m}`-valued ones (`CliffordPolynomial m`), `X` being `polynomialPosition` and `∂` being
`polynomialDirac`; the library's `n` is the paper's `m`.  Pages are those of the author's version
read (`references.md`), not the journal's pp. 301–321.

Where the formal statement departs from the paper:

* the value spaces: real-valued polynomials for the complex-valued ones of (1) and (4), and
  `Cl_{0,m}`-valued ones for the spinor-valued ones of (2), (3), (6), (7) and §7, so that the
  counts carry `dim Cl_{0,m} = 2^m` where §7 has `dim S = 2^n` on `ℝ^{2n}`; dimensions are real;
* the decompositions are stated degree by degree, `P_k = ⨁_{p ≤ ⌊k/2⌋} r^{2p} H_{k−2p}` (the
  display after (4)) and `P_k = ⨁_{p ≤ k} X^p M_{k−p}`, as independent families spanning `P_k`;
  `P = ⨁_k P_k` is the grading of the polynomial ring; the introduction's (1) and (2) are (4) and
  (6), each stated once, as `equation_4` and `equation_6`; (3) is the sum of (7);
* (7) is stated in degree `k + 1`, `H_{k+1} = M_{k+1} ⊕ X M_k`, without `H_k(ℝ^m; ℂ) ⊗ S`;
* §7's counts are stated for `ℝ^m`, every `m ≥ 1`, not only `ℝ^{2n}`: `h_k = p_k − p_{k−2}` for
  `k ≥ 2`, `m_k = p_k − p_{k−1}` for `k ≥ 1`, and `dim M_k + dim M_{k−1} = dim H_k` for `k ≥ 1`;
* (4)'s irreducibility and inequivalence are stated for real-valued `H_k` under `O(m)`, every
  `m`, and §3's `U(n)`-invariants for real polynomials, `U(n)` as
  `O_J(2n) = {G ∈ O(2n) : GJ = JG}`;
* not restated: the irreducibility and inequivalence claims of (6) — for `Cl_{0,m}`-valued `M_k`
  and `Spin(m)` the library proves `M_k` reducible when `m ≡ 0, 3 (mod 4)`
  (`Spherical/MonogenicInvariantSubmodule.lean`); the invariant polynomials of §4 (for `Spin(m)`,
  not `Pin(m)`), proved in that other form; the identities of §2; and the
  Hermitean results, (5), (8)–(13), Lemmas 1–3, Propositions 1–2, Theorem 1 and the Hermitean
  counts of §7, which are not in the library.

This file is [BDS10]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis.BDS10

/-! ### §3–§4: the Fischer decompositions; §7: dimensional analysis -/

/-- **[BDS10, (4)], p. 7**, with (1), p. 1, degree by degree (the display after (4)): for `m ≥ 1`,
`P_k(ℝ^m) = ⨁_{p=0}^{⌊k/2⌋} r^{2p} H_{k−2p}(ℝ^m)`, the pieces independent and spanning. -/
theorem equation_4 {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (radialHarmonicPiece n d) ∧
      ⨆ j, radialHarmonicPiece n d j =
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ d :=
  scalarFischer_internal_directSum hn d

/-- **[BDS10, (4)], p. 7**, the irreducibility: every `O(m)`-invariant subspace of `H_k(ℝ^m)` is
`0` or `H_k(ℝ^m)`; read for real-valued polynomials. -/
theorem equation_4_irreducible {n k : ℕ} (V : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (hV : V ≤ scalarHarmonicSubmodule n k)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ V →
      scalarLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = scalarHarmonicSubmodule n k :=
  eq_bot_or_eq_scalarHarmonicSubmodule_of_orthogonal_invariant V hV hA

/-- **[BDS10, (4)], p. 7**, the inequivalence: for `k ≠ l`, a linear map `H_k(ℝ^m) → H_l(ℝ^m)`
commuting with `O(m)` is zero; read for real-valued polynomials. -/
theorem equation_4_inequivalent {n k l : ℕ} (hkl : k ≠ l)
    (T : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hT : ∀ p ∈ scalarHarmonicSubmodule n k, T p ∈ scalarHarmonicSubmodule n l)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ scalarHarmonicSubmodule n k →
      T (scalarLinearSubst (orthogonalMatrix A) p) = scalarLinearSubst (orthogonalMatrix A) (T p)) :
    ∀ p ∈ scalarHarmonicSubmodule n k, T p = 0 :=
  eq_zero_of_orthogonal_equivariant hkl T hT hA

/-- **[BDS10, §3], p. 7**: for `n ≥ 1`, the polynomials on `ℝ^{2n}` invariant under
`O_J(2n) = {G ∈ O(2n) : GJ = JG} ≅ U(n)`, `J = [[0, 1ₙ], [−1ₙ, 0]]`, have the basis
`1, r², r⁴, …`; read for real-valued polynomials. -/
theorem section_3_unitary_invariant {n : ℕ} (hn : 1 ≤ n) (p : MvPolynomial (Fin (2 * n)) ℝ) :
    (∀ A : Matrix.orthogonalGroup (Fin (2 * n)) ℝ,
        (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) *
            Matrix.of (fun i j : Fin (2 * n) =>
              if (j : ℕ) = i + n then (1 : ℝ) else if (i : ℕ) = j + n then -1 else 0) =
          Matrix.of (fun i j : Fin (2 * n) =>
              if (j : ℕ) = i + n then (1 : ℝ) else if (i : ℕ) = j + n then -1 else 0) *
            (A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) →
        scalarLinearSubst (orthogonalMatrix A) p = p) ↔
      ∃ (N : ℕ) (c : ℕ → ℝ),
        p = ∑ j ∈ Finset.range N, MvPolynomial.C (c j) * normSqPolynomial (2 * n) ^ j :=
  unitaryInvariant_iff hn p

/-- **[BDS10, (6)], p. 9**, with (2), p. 2, degree by degree: for `m ≥ 1`,
`P_k(ℝ^m; Cl_{0,m}) = ⨁_{p=0}^{k} X^p M_{k−p}(ℝ^m; Cl_{0,m})`, the pieces independent and
spanning. -/
theorem equation_6 {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (positionMonogenicPiece n d) ∧
      ⨆ s, positionMonogenicPiece n d s =
        (homogeneousCliffordSubmodule n d).restrictScalars ℝ :=
  cliffordFischer_internal_directSum hn d

/-- **[BDS10, (7)], p. 9**, with (3), p. 2: for `m ≥ 1`, `H_{k+1} = M_{k+1} ⊕ X M_k`, the sum
direct. -/
theorem equation_7 {n k : ℕ} (hn : 0 < n) :
    homogeneousHarmonicSubmodule n (k + 1) =
        homogeneousMonogenicSubmodule n (k + 1) ⊔
          homogeneousMonogenicPositionSubmodule n k ∧
      Disjoint
        (homogeneousMonogenicSubmodule n (k + 1))
        (homogeneousMonogenicPositionSubmodule n k) :=
  homogeneousHarmonic_fischer_directSum hn

/-- **[BDS10, p. 9]**, the display after (7): for `m ≥ 1`, `H_k ∈ H_k` and `m + 2k − 2 ≠ 0`, the
first term of `H_k = (1 + X∂/(m + 2k − 2)) H_k − X∂/(m + 2k − 2) H_k` is in `M_k`. -/
theorem equation_7_projection {n k : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousHarmonicSubmodule n k) (hc : (2 * k + n - 2 : ℝ) ≠ 0) :
    f + ((2 * k + n - 2 : ℝ))⁻¹ • polynomialPosition (polynomialDirac f) ∈
      homogeneousMonogenicSubmodule n k :=
  harmonicMonogenicProjection_eq_add ((mem_homogeneousHarmonicSubmodule f).1 hf).1 hc ▸
    harmonicMonogenicProjection_mem hn hf

/-- **[BDS10, §7], p. 17**: `dim P_k(ℝ^m; Cl_{0,m}) = 2^m D^k_m`, `D^k_m = C(m + k − 1, k)`. -/
theorem dim_P (n d : ℕ) :
    Module.finrank ℝ (HomogeneousCliffordPolynomial n d) =
      2 ^ n * (n + d - 1).choose d :=
  finrank_homogeneousCliffordPolynomial_closedForm n d

/-- **[BDS10, §7], p. 18**, from (1): for `m ≥ 1` and `k ≥ 2`,
`h_k = dim P_k − dim P_{k−2}`. -/
theorem dim_H {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d + 2)) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n (d + 2)) -
        Module.finrank ℝ (HomogeneousCliffordPolynomial n d) :=
  finrank_homogeneousHarmonic_eq_sub hn d

/-- **[BDS10, §7], p. 18**, the closed form: for `m ≥ 1` and `k ≥ 2`,
`h_k = 2^m (D^k_m − D^{k−2}_m)`. -/
theorem dim_H_closedForm {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n k) =
      2 ^ n * ((n + k - 1).choose k - (n + k - 3).choose (k - 2)) :=
  finrank_homogeneousHarmonic_closedForm_of_two_le hn hk

/-- **[BDS10, §7], p. 18**, the second closed form: for `m ≥ 1` and `k ≥ 2`,
`h_k = 2^m (m + 2k − 2)/(m + k − 2) C(m + k − 2, k)` (the paper's
`2ⁿ (2n + 2k − 2)/(2n + k − 2) C(2n + k − 2, k)` on `ℝ^{2n}`). -/
theorem dim_H_closedForm_quotient {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    (Module.finrank ℝ (HomogeneousHarmonicPolynomial n k) : ℝ) =
      2 ^ n * (((n + 2 * k - 2 : ℕ) : ℝ) / ((n + k - 2 : ℕ) : ℝ)) * ((n + k - 2).choose k : ℝ) :=
  finrank_homogeneousHarmonic_eq_two_pow_mul_div_mul_choose hn hk

/-- **[BDS10, §7], p. 18**: `h_0 = 2^m` for `m ≥ 1`. -/
theorem dim_H_zero {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n 0) = 2 ^ n :=
  finrank_homogeneousHarmonic_degree_zero hn

/-- **[BDS10, §7], p. 18**: `h_1 = 2^m m` for `m ≥ 1` (the paper's `2^{n+1} n` on `ℝ^{2n}`). -/
theorem dim_H_one {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n 1) = 2 ^ n * n :=
  finrank_homogeneousHarmonic_degree_one hn

/-- **[BDS10, §7], p. 18**, from (2): for `m ≥ 1` and `k ≥ 1`,
`m_k = dim P_k − dim P_{k−1}`. -/
theorem dim_M {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n (d + 1)) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n (d + 1)) -
        Module.finrank ℝ (HomogeneousCliffordPolynomial n d) :=
  finrank_homogeneousMonogenic_eq_sub hn d

/-- **[BDS10, §7], p. 18**, the closed form: for `m ≥ 1`, `m_k = 2^m D^k_{m−1}`,
`D^k_{m−1} = C(m + k − 2, k)`; `m_0 = 2^m` included. -/
theorem dim_M_closedForm {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n d) =
      2 ^ n * (n + d - 2).choose d :=
  finrank_homogeneousMonogenic_closedForm hn d

/-- **[BDS10, §7], p. 18**, in accordance with (7): for `m ≥ 1`,
`dim M_{k+1} + dim M_k = dim H_{k+1}`. -/
theorem dim_M_add_dim_M {n k : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n (k + 1)) +
        Module.finrank ℝ (HomogeneousMonogenicPolynomial n k) =
      Module.finrank ℝ (HomogeneousHarmonicPolynomial n (k + 1)) := by
  rw [← Module.finrank_prod, (homogeneousHarmonicFischerEquiv hn).finrank_eq]

end CliffordAnalysis.BDS10
