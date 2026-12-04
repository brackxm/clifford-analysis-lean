/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.UnitaryInvariantPolynomial
public import CliffordAnalysis.Spherical.HarmonicPolynomialComplexIrreducibility
public import CliffordAnalysis.Spherical.SpinorMonogenicInequivalence
public import CliffordAnalysis.Spherical.Spin.PinInvariantPolynomial

/-!
# [BDS10]: Fischer decompositions in Euclidean and Hermitean Clifford analysis

F. Brackx, H. De Schepper and V. Souček, "Fischer decompositions in Euclidean and Hermitean
Clifford analysis," *Archivum Mathematicum* 46(5), 301–321, 2010.

The paper's Euclidean results, each stated as the paper states it and proved by one declaration
of the library.  The paper works on `ℝ^m` with `X = ∑ eₐ Xₐ` and the Dirac operator
`∂ = ∑ eₐ ∂_{Xₐ}` in the complex Clifford algebra `ℂ_m`, with complex-valued polynomials
`P(ℝ^m; ℂ)` in §3 and spinor-valued ones `P(ℝ^m; S)` in §4; `P_k`, `H_k` and `M_k` are the
homogeneous, harmonic homogeneous and monogenic homogeneous polynomials of degree `k`, and
`r² = ‖X‖²`.  The library's `n` is the paper's `m` (and `2n` the paper's `2n` in §7).  Pages are
those of the author's version read (`references.md`), not the journal's pp. 301–321.

The setting: real-valued polynomials are `MvPolynomial (Fin m) ℝ`, complex-valued ones
`MvPolynomial (Fin m) ℂ`, with `H_k(ℝ^m; ℂ)` `harmonicSubmodule ℂ m k` and `r^{2p} H_k`
`harmonicLayer ℂ m (k, p)`, `O(m)` acting by `p ↦ p(Ax)`; the `Cl_{0,m}`-valued polynomials are
`CliffordPolynomial m`, the `ℂ_m`-valued ones `ComplexCliffordPolynomial m`, with `X`, `∂` the
operators `polynomialPosition`, `polynomialDirac` and their complexifications; the spinor space is
`S = ℂ_m I` (`spinorSpace I`), `I` a primitive idempotent, `I ℂ_m I = ℂ I`, and the spinor-valued
polynomials are the `ℂ_m`-valued `f` with `f I = f` (`spinorHomogeneousSubmodule`,
`spinorHarmonicSubmodule`, `spinorMonogenicSubmodule`); `Pin(m)` acts on them by the paper's
`L(s) P(X) = s P(ŝ⁻¹ X s)` (`pinHatActionLinear`, complexified), `ŝ⁻¹ = s̃`
(`involute_mul_reverse`), which is §2's `L(s) F(X) = s F(s⁻¹ X s)`, `s⁻¹ = s̄` (`pinActionLinear`),
up to the sign `(±1)^k` in degree `k`.

Where the formal statement departs from the paper:

* the decompositions are stated degree by degree, `P_k = ⨁_{p ≤ ⌊k/2⌋} r^{2p} H_{k−2p}` (the
  display after (4)) and `P_k = ⨁_{p ≤ k} X^p M_{k−p}`, as independent families spanning `P_k`, and
  (4) also as the internal direct sum over all `(k, p)`; `P = ⨁_k P_k` is the grading of the
  polynomial ring; the introduction's (1) and (2) are (4) and (6), each stated once; (3) is the sum
  of (7);
* (4), (6), (7) and §7 are stated for real- and `Cl_{0,m}`-valued polynomials (with
  `dim Cl_{0,m} = 2^m` for `dim S`) as well as for the paper's complex- and spinor-valued ones;
  (7) and its projection are stated in degree `k + 1`, `H_{k+1} = M_{k+1} ⊕ X M_k`, and
  `H_k(ℝ^m; S) = H_k(ℝ^m; ℂ) ⊗ S` as an equality of dimensions; dimensions of complex- and
  spinor-valued spaces are complex, of real- and `Cl_{0,m}`-valued ones real;
* irreducibility is "every invariant complex subspace is `0` or the term", inequivalence "for
  `k ≠ l` an equivariant linear map from the `k`-th to the `l`-th module is zero"; for `M_k(S)`
  the inequivalence holds already under `Spin(m)`, by the Casimir operator;
* §4's `End(S)`-valued polynomials are read as `Cl_{0,m}`-valued ones, the real form of
  `ℂ_m ≅ End(S)` (`m` even); the printed action `s f(ŝ⁻¹ X s) ŝ⁻¹` does not fix `1` and the
  printed claim is refuted (Errata); it holds, for `m ≥ 2`, for the action graded as the
  superalgebra is, `s f₀(ŝ⁻¹ X s) s⁻¹ + s f₁(ŝ⁻¹ X s) ŝ⁻¹` on the even and odd parts of the values
  (`gradedPinConj`);
* §7's counts on `ℝ^{2n}` use `dim S = 2ⁿ`, proved for every primitive idempotent; the closed form
  of `h_k` is stated in `ℝ`, the others in `ℕ`;
* §2: the relations, `Pin(m)` and `Spin(m)` as products of unit vectors (`m ≥ 1`), the covering
  `X' = s X s⁻¹` of `SO(m)`, `[∂, L(s)] = 0` for `Pin(m)` and `[∂, H(s)] = 0` for `Spin(m)`; the
  definitions of `O(E)`, `SO(E)` and monogenicity are the library's.

Not stated (`decisions.md` D1, Hermitean Clifford analysis): the complex structure `J`, `W^±`, the
Witt basis `𝔣_j`, `𝔣_j^†` and its relations, the Hermitean conjugation, the Hermitean variables
`z`, `z^†`, the Hermitean Dirac operators `∂_z`, `∂_{z^†}` and the twisted `∂_J` with their
relations, `O_J(2n) ≅ U(n)`, `SO_J(E)` and `Pin_J(2n)` (§§2–3, 5); the bidegree spaces
`H_{a,b}(ℝ^{2n}; ℂ)`, (5), `H_k = ⨁_a H_{a,k−a}` and `P_k(ℝ^{2n}; ℂ) = ⨁ r^{2p} H_{a,k−2p−a}`
(§3); everything of §5 (the homogeneous parts `S^{(v)}`, the `Pin_J(2n)`-invariants
`w_l^{(i)}`, the Hermitean Fischer decomposition, (8) and its special cases for `v = 0` and
`v = n`); §6, the decomposition of `M_k` into `U(n)`-irreducibles ((9)–(12), Lemmas 1–3,
Propositions 1–2, the Remark and Theorem 1); and §7's Hermitean counts (`dim P^{(v)}_{a,b}`,
`h^{(v)}_{a,b}` and its sums, (13) and the recursion for `m^{(v)}_{a,b}`, the Weyl dimension
formula with hook numbers and the closed form of `m^{(v)}_{a,b}`, `m^{(0)}_{a,0}` and
`m^{(n)}_{0,b}`).  §3's `U(n)`-invariant polynomials, proved before this reading, are stated
(`section_3_unitary_invariant`).  Also not stated: the introduction's account of Fischer's theorem,
which is [Fis18] and [Bra10].

The section *Errata* states the printed form the library refutes (`decisions.md` D25); the README's
errors found in the sources lists it with the corrected form.

This file is [BDS10]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis TensorProduct

namespace CliffordAnalysis.BDS10

/-! ### §2: Clifford algebra, the basics -/

/-- **[BDS10, §2], p. 3**: `e_α² = −1` and `e_α e_β + e_β e_α = 0` for `α ≠ β`, as
`e_α e_β + e_β e_α = −2δ_{αβ}`. -/
theorem section_2_relations {m : ℕ} (α β : Fin m) :
    euclideanCliffordGenerator α * euclideanCliffordGenerator β +
        euclideanCliffordGenerator β * euclideanCliffordGenerator α =
      if α = β then -2 else 0 :=
  euclideanCliffordGenerator_anticommutator α β

/-- **[BDS10, §2], p. 3**: for `m ≥ 1` every `s ∈ Pin(m)` is a product `ω₁ ⋯ ω_k` of unit
vectors. -/
theorem section_2_pin {m : ℕ} (hm : 0 < m) (s : pinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) =
        (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod :=
  exists_eq_prod_of_mem_pinGroup hm s

/-- **[BDS10, §2], p. 3**: for `m ≥ 1` every `s ∈ Spin(m)` is a product `ω₁ ⋯ ω_{2k}` of an even
number of unit vectors. -/
theorem section_2_spin {m : ℕ} (hm : 0 < m) (s : spinGroup (euclideanQuadraticForm m)) :
    ∃ w : List (Fin m → ℝ), Even w.length ∧ (∀ u ∈ w, ∑ k, u k ^ 2 = 1) ∧
      (s : EuclideanCliffordAlgebra m) =
        (w.map (CliffordAlgebra.ι (euclideanQuadraticForm m))).prod :=
  exists_eq_prod_of_mem_spinGroup hm s

/-- **[BDS10, §2], p. 3**: `Spin(m)` covers `SO(m)`: every `g ∈ SO(m)` is `X ↦ s_g X s_g⁻¹` for some
`s_g ∈ Spin(m)` (`spinOrthogonal s`, the matrix of `X ↦ s X s̄`, `s̄ = s⁻¹`). -/
theorem section_2_covering {m : ℕ} (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (hA : (A : Matrix (Fin m) (Fin m) ℝ).det = 1) :
    ∃ s : spinGroup (euclideanQuadraticForm m), spinOrthogonal s = A :=
  exists_spinOrthogonal_eq A hA

/-- **[BDS10, §2], p. 4**: `[∂, L(s)] = 0` for the `L`-representation `L(s) F(X) = s F(s⁻¹ X s)`,
`s ∈ Pin(m)` ("a similar observation applies to `Pin(E)`"), `s⁻¹ = s̄`. -/
theorem section_2_dirac_L {m : ℕ} (s : pinGroup (euclideanQuadraticForm m))
    (f : CliffordPolynomial m) :
    polynomialDirac (pinActionLinear s f) = pinActionLinear s (polynomialDirac f) :=
  pinActionLinear_polynomialDirac s f

/-- **[BDS10, §2], p. 4**: `[∂, H(s)] = 0` for the `H`-representation
`H(s) F(X) = s F(s⁻¹ X s) s⁻¹`, `s ∈ Spin(m)`. -/
theorem section_2_dirac_H {m : ℕ} (s : spinGroup (euclideanQuadraticForm m))
    (f : CliffordPolynomial m) :
    polynomialDirac (spinConj s f) = spinConj s (polynomialDirac f) :=
  polynomialDirac_spinConj s f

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
        p = ∑ j ∈ Finset.range N, MvPolynomial.C (c j) * scalarRadiusSq (2 * n) ^ j :=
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


/-! ### §3: complex-valued polynomials -/

/-- **[BDS10, (4)], p. 7**, with (1), p. 1: `P(ℝ^m; ℂ) = ⨁_k ⨁_p r^{2p} H_k(ℝ^m; ℂ)`, an internal
direct sum. -/
theorem equation_4_complex (m : ℕ) : DirectSum.IsInternal (harmonicLayer ℂ m) :=
  isInternal_harmonicLayer

/-- **[BDS10, §3], p. 7**, the display after (4):
`P_k(ℝ^m; ℂ) = ⨁_{p=0}^{⌊k/2⌋} r^{2p} H_{k−2p}(ℝ^m; ℂ)`, the pieces independent and spanning. -/
theorem section_3_P_k_complex (m k : ℕ) :
    iSupIndep (fun p : Fin (k / 2 + 1) => harmonicLayer ℂ m (k - 2 * (p : ℕ), (p : ℕ))) ∧
      ⨆ p : Fin (k / 2 + 1), harmonicLayer ℂ m (k - 2 * (p : ℕ), (p : ℕ)) =
        MvPolynomial.homogeneousSubmodule (Fin m) ℂ k :=
  harmonicLayer_degree k

/-- **[BDS10, (4)], p. 7**: each `O(m)`-module `H_k(ℝ^m; ℂ)` is irreducible: an `O(m)`-invariant
complex subspace is `0` or `H_k(ℝ^m; ℂ)`. -/
theorem equation_4_complex_irreducible {m k : ℕ} (V : Submodule ℂ (MvPolynomial (Fin m) ℂ))
    (hV : V ≤ harmonicSubmodule ℂ m k)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) p, p ∈ V →
      complexLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = harmonicSubmodule ℂ m k :=
  eq_bot_or_eq_harmonicSubmodule_of_orthogonal_invariant_complex V hV hA

/-- **[BDS10, (4)], p. 7**: the `H_k(ℝ^m; ℂ)` are mutually inequivalent: for `k ≠ l` a complex
linear map `H_k → H_l` commuting with `O(m)` is zero. -/
theorem equation_4_complex_inequivalent {m k l : ℕ} (hkl : k ≠ l)
    (T : MvPolynomial (Fin m) ℂ →ₗ[ℂ] MvPolynomial (Fin m) ℂ)
    (hT : ∀ p ∈ harmonicSubmodule ℂ m k, T p ∈ harmonicSubmodule ℂ m l)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) p, p ∈ harmonicSubmodule ℂ m k →
      T (complexLinearSubst (orthogonalMatrix A) p) =
        complexLinearSubst (orthogonalMatrix A) (T p)) :
    ∀ p ∈ harmonicSubmodule ℂ m k, T p = 0 :=
  eq_zero_of_orthogonal_equivariant_complex hkl T hT hA

/-! ### §4: spinor-valued polynomials -/

/-- **[BDS10, §4], p. 8**: `ŝ⁻¹ = s̃` for `s ∈ Pin(m)`, `ŝ` the main involution. -/
theorem section_4_hat_inv {m : ℕ} (s : pinGroup (euclideanQuadraticForm m)) :
    CliffordAlgebra.involute (s : EuclideanCliffordAlgebra m) *
      CliffordAlgebra.reverse (s : EuclideanCliffordAlgebra m) = 1 :=
  involute_mul_reverse s

/-- **[BDS10, §4], p. 8**: the `L`-action `L(s) P(X) = s P(ŝ⁻¹ X s)` of `Pin(m)`: since
`ŝ⁻¹ X s = ±s̄ X s`, on polynomials of degree `d` it is `(±1)^d` times `s P(s̄ X s)` (§2). -/
theorem section_4_L_action {m d : ℕ} (s : pinGroup (euclideanQuadraticForm m))
    {f : CliffordPolynomial m} (hf : f ∈ homogeneousCliffordSubmodule m d) :
    pinHatActionLinear s f = pinParity s ^ d • pinActionLinear s f :=
  pinHatActionLinear_of_mem_homogeneous s hf

/-- **[BDS10, §4], p. 9**, corrected: for `m ≥ 2`, the polynomials invariant under the graded
action `s f₀(ŝ⁻¹ X s) s⁻¹ + s f₁(ŝ⁻¹ X s) ŝ⁻¹` of `Pin(m)` have the basis `1, X, X², …`; read for
`Cl_{0,m}`-valued polynomials. -/
theorem section_4_invariants {m : ℕ} (hm : 2 ≤ m) (f : CliffordPolynomial m) :
    PinGradedInvariantFun (cliffordPolynomialRealize m f) ↔
      ∃ (N : ℕ) (a : ℕ → ℝ), f = ∑ p ∈ Finset.range N,
        polynomialPositionPower p (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p))) :=
  pinGradedInvariantFun_iff hm f

/-- **[BDS10, §4], p. 9**: the superalgebra `span(1, X², X⁴, …) ⊕ span(X, X³, X⁵, …)`: `Xᵖ` lies
in the even part for even `p` and in the odd part for odd `p`. -/
theorem section_4_superalgebra {m : ℕ} (x : EuclideanPoint m) (p : ℕ) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ p ∈
      CliffordAlgebra.evenOdd (euclideanQuadraticForm m) (p : ZMod 2) :=
  ι_pow_mem_evenOdd x p

/-- **[BDS10, (6)], p. 9**, with (2), p. 2, degree by degree, spinor-valued: for `m ≥ 1`,
`P_d(ℝ^m; S) = ⨁_{p=0}^{d} X^p M_{d−p}(ℝ^m; S)`, the pieces independent and spanning. -/
theorem equation_6_spinor {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (d : ℕ) :
    iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d :=
  spinorFischer_internal_directSum hm hI d

/-- **[BDS10, §4], p. 9**: for `m ≥ 1` and `I` primitive, each `X^p M_k(ℝ^m; S)` is an irreducible
invariant subspace under the action `L(s) P(X) = s P(ŝ⁻¹ X s)` of `Pin(m)`. -/
theorem equation_6_irreducible {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m, ∃ z : ℂ, I * c * I = z • I) {k p : ℕ}
    {V : Submodule ℂ (ComplexCliffordPolynomial m)}
    (hV : V ≤ (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower m p))
    (hL : ∀ s : pinGroup (euclideanQuadraticForm m), ∀ f ∈ V,
      (pinHatActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower m p) :=
  spinorPositionMonogenic_eq_bot_or_eq_of_pinHat_invariant hm hI hprim hV hL

/-- **[BDS10, (6)], p. 9**: the `Pin(m)`-modules `M_k(ℝ^m; S)` are mutually inequivalent, `m ≥ 1`:
for `k ≠ l`, a complex linear map `M_k(S) → M_l(S)` commuting with every `L(s)` is zero. -/
theorem equation_6_inequivalent {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    {k l : ℕ} (hkl : k ≠ l) (T : ComplexCliffordPolynomial m →ₗ[ℂ] ComplexCliffordPolynomial m)
    (hT : ∀ f ∈ spinorMonogenicSubmodule I k, T f ∈ spinorMonogenicSubmodule I l)
    (hA : ∀ s : pinGroup (euclideanQuadraticForm m), ∀ f ∈ spinorMonogenicSubmodule I k,
      T ((pinHatActionLinear s).baseChange ℂ f) = (pinHatActionLinear s).baseChange ℂ (T f)) :
    ∀ f ∈ spinorMonogenicSubmodule I k, T f = 0 :=
  eq_zero_of_pinHat_equivariant_spinorMonogenic hm hkl T hT hA

/-- **[BDS10, (7)], p. 9**, spinor-valued, with (3), p. 2: for `m ≥ 1`,
`H_{k+1}(S) = M_{k+1}(S) ⊕ X M_k(S)`, the sum direct. -/
theorem equation_7_spinor {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (k : ℕ) :
    spinorHarmonicSubmodule I (k + 1) =
        spinorMonogenicSubmodule I (k + 1) ⊔ spinorMonogenicPositionSubmodule I k ∧
      Disjoint (spinorMonogenicSubmodule I (k + 1)) (spinorMonogenicPositionSubmodule I k) :=
  spinorHarmonic_fischer_directSum hm hI k

/-- **[BDS10, (7)], p. 9**: `H_k(ℝ^m; S) = H_k(ℝ^m; ℂ) ⊗ S`, as dimensions, `m ≥ 1`. -/
theorem equation_7_tensor {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (k : ℕ) :
    Module.finrank ℂ (spinorHarmonicSubmodule I k) =
      Module.finrank ℂ (harmonicSubmodule ℂ m k) * Module.finrank ℂ (spinorSpace I) :=
  finrank_spinorHarmonic_eq_mul hm hI k

/-- **[BDS10, p. 9]**, the display after (7), spinor-valued: for `m ≥ 1` and `H_k ∈ H_k(ℝ^m; S)`,
`H_k = (1 + X∂/(m + 2k − 2)) H_k − X∂/(m + 2k − 2) H_k` with the first term in `M_k(S)` and the
second in `X M_{k−1}(S)`; stated in degree `k + 1`. -/
theorem equation_7_projection_spinor {m k : ℕ} (hm : 0 < m)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} {f : ComplexCliffordPolynomial m}
    (hf : f ∈ spinorHarmonicSubmodule I (k + 1)) (hc : (2 * ((k + 1 : ℕ) : ℝ) + m - 2) ≠ 0) :
    f + (2 * ((k + 1 : ℕ) : ℝ) + m - 2)⁻¹ •
        complexPolynomialPosition m (complexPolynomialDirac m f) ∈
      spinorMonogenicSubmodule I (k + 1) ∧
    (2 * ((k + 1 : ℕ) : ℝ) + m - 2)⁻¹ • complexPolynomialPosition m (complexPolynomialDirac m f) ∈
      spinorMonogenicPositionSubmodule I k :=
  spinorHarmonic_projection hm hf hc

/-! ### §7: dimensional analysis, spinor-valued -/

/-- **[BDS10, §7], p. 17**: `dim P_k(ℝ^m; ℂ) = D^k_m = C(m + k − 1, k)`. -/
theorem dim_P_complex (m k : ℕ) :
    Module.finrank ℂ (MvPolynomial.homogeneousSubmodule (Fin m) ℂ k) = (m + k - 1).choose k :=
  finrank_homogeneousSubmodule m k

/-- **[BDS10, §7], p. 17**: `dim S = 2ⁿ` on `ℝ^{2n}`, for the spinor space `S = ℂ_{2n} I` of a
primitive idempotent. -/
theorem dim_S {n : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)} (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) :
    Module.finrank ℂ (spinorSpace I) = 2 ^ n :=
  finrank_spinorSpace hI0 hprim

/-- **[BDS10, §7], p. 17**: `dim P_k(ℝ^{2n}; S) = 2ⁿ D^k_{2n}`. -/
theorem dim_P_spinor {n : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)} (hI : I * I = I)
    (hI0 : I ≠ 0) (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) (k : ℕ) :
    Module.finrank ℂ (spinorHomogeneousSubmodule I k) = 2 ^ n * (2 * n + k - 1).choose k :=
  finrank_spinorHomogeneous_two_mul hI hI0 hprim k

/-- **[BDS10, §7], p. 18**, from (1): `P_k(ℝ^m; S) = H_k(ℝ^m; S) ⊕ r² P_{k−2}(ℝ^m; S)`, `m ≥ 1`,
stated in degree `d + 2`. -/
theorem section_7_harmonic_fischer {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (d : ℕ) :
    spinorHomogeneousSubmodule I (d + 2) =
        spinorHarmonicSubmodule I (d + 2) ⊔
          (spinorHomogeneousSubmodule I d).map (complexPolynomialRadiusSq m) ∧
      Disjoint (spinorHarmonicSubmodule I (d + 2))
        ((spinorHomogeneousSubmodule I d).map (complexPolynomialRadiusSq m)) :=
  spinorHomogeneous_eq_harmonic_sup_radiusSq hm hI d

/-- **[BDS10, §7], p. 18**: for `n ≥ 1` and `k ≥ 2`, `h_k = dim P_k − dim P_{k−2}
= 2ⁿ (D^k_{2n} − D^{k−2}_{2n}) = 2ⁿ (2n + 2k − 2)/(2n + k − 2) C(2n + k − 2, k)`. -/
theorem dim_H_spinor {n : ℕ} (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)}
    (hI : I * I = I) (hI0 : I ≠ 0) (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) {k : ℕ}
    (hk : 2 ≤ k) :
    Module.finrank ℂ (spinorHarmonicSubmodule I k) =
        Module.finrank ℂ (spinorHomogeneousSubmodule I k) -
          Module.finrank ℂ (spinorHomogeneousSubmodule I (k - 2)) ∧
      Module.finrank ℂ (spinorHarmonicSubmodule I k) =
        2 ^ n * ((2 * n + k - 1).choose k - (2 * n + (k - 2) - 1).choose (k - 2)) ∧
      (Module.finrank ℂ (spinorHarmonicSubmodule I k) : ℝ) =
        2 ^ n * (((2 * n + 2 * k - 2 : ℕ) : ℝ) / ((2 * n + k - 2 : ℕ) : ℝ)) *
          ((2 * n + k - 2).choose k : ℝ) :=
  finrank_spinorHarmonic_two_mul hn hI hI0 hprim hk

/-- **[BDS10, §7], p. 18**: `h₀ = 2ⁿ`, `h₁ = 2^{n+1} n`. -/
theorem dim_H_spinor_zero_one {n : ℕ} {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)}
    (hI : I * I = I) (hI0 : I ≠ 0) (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) :
    Module.finrank ℂ (spinorHarmonicSubmodule I 0) = 2 ^ n ∧
      Module.finrank ℂ (spinorHarmonicSubmodule I 1) = 2 ^ (n + 1) * n :=
  finrank_spinorHarmonic_two_mul_zero_one hI hI0 hprim

/-- **[BDS10, §7], p. 18**, from (2): `P_k(ℝ^m; S) = M_k(ℝ^m; S) ⊕ X P_{k−1}(ℝ^m; S)`, `m ≥ 1`,
stated in degree `d + 1`. -/
theorem section_7_monogenic_fischer {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (d : ℕ) :
    spinorHomogeneousSubmodule I (d + 1) =
        spinorMonogenicSubmodule I (d + 1) ⊔
          (spinorHomogeneousSubmodule I d).map (complexPolynomialPosition m) ∧
      Disjoint (spinorMonogenicSubmodule I (d + 1))
        ((spinorHomogeneousSubmodule I d).map (complexPolynomialPosition m)) :=
  spinorHomogeneous_eq_monogenic_sup_position hm hI d

/-- **[BDS10, §7], p. 18**: for `n ≥ 1` and `k > 0`, `m_k = dim P_k − dim P_{k−1}
= 2ⁿ (D^k_{2n} − D^{k−1}_{2n}) = 2ⁿ D^k_{2n−1} = 2ⁿ C(2n + k − 2, k)`, while `m₀ = h₀ = 2ⁿ`. -/
theorem dim_M_spinor {n : ℕ} (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)}
    (hI : I * I = I) (hI0 : I ≠ 0) (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) :
    (∀ k, 0 < k →
      Module.finrank ℂ (spinorMonogenicSubmodule I k) =
          Module.finrank ℂ (spinorHomogeneousSubmodule I k) -
            Module.finrank ℂ (spinorHomogeneousSubmodule I (k - 1)) ∧
        Module.finrank ℂ (spinorMonogenicSubmodule I k) =
          2 ^ n * ((2 * n + k - 1).choose k - (2 * n + (k - 1) - 1).choose (k - 1)) ∧
        Module.finrank ℂ (spinorMonogenicSubmodule I k) =
          2 ^ n * ((2 * n - 1) + k - 1).choose k ∧
        Module.finrank ℂ (spinorMonogenicSubmodule I k) = 2 ^ n * (2 * n + k - 2).choose k) ∧
      Module.finrank ℂ (spinorMonogenicSubmodule I 0) = 2 ^ n ∧
      Module.finrank ℂ (spinorMonogenicSubmodule I 0) =
        Module.finrank ℂ (spinorHarmonicSubmodule I 0) :=
  finrank_spinorMonogenic_two_mul hn hI hI0 hprim

/-- **[BDS10, §7], p. 18**, in accordance with (7): for `n ≥ 1` and `k ≥ 2`,
`dim M_k + dim M_{k−1} = 2ⁿ (D^k_{2n} − D^{k−2}_{2n}) = dim H_k`. -/
theorem dim_M_add_dim_M_spinor {n : ℕ} (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * n)} (hI : I * I = I) (hI0 : I ≠ 0)
    (hprim : ∀ c, ∃ z : ℂ, I * c * I = z • I) {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank ℂ (spinorMonogenicSubmodule I k) +
        Module.finrank ℂ (spinorMonogenicSubmodule I (k - 1)) =
      2 ^ n * ((2 * n + k - 1).choose k - (2 * n + (k - 2) - 1).choose (k - 2)) ∧
    Module.finrank ℂ (spinorMonogenicSubmodule I k) +
        Module.finrank ℂ (spinorMonogenicSubmodule I (k - 1)) =
      Module.finrank ℂ (spinorHarmonicSubmodule I k) :=
  finrank_spinorMonogenic_add_two_mul hn hI hI0 hprim hk

/-- **[BDS10, §7], p. 18**, in accordance with (7), every degree: for `m ≥ 1`,
`dim H_{k+1}(S) = dim M_{k+1}(S) + dim M_k(S)`. -/
theorem dim_M_add_dim_M_spinor_succ {m : ℕ} (hm : 0 < m)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} (hI : I * I = I) (k : ℕ) :
    Module.finrank ℂ (spinorHarmonicSubmodule I (k + 1)) =
      Module.finrank ℂ (spinorMonogenicSubmodule I (k + 1)) +
        Module.finrank ℂ (spinorMonogenicSubmodule I k) :=
  finrank_spinorHarmonic_succ hm hI k

/-! ### Errata -/

/-- **[BDS10, §4], p. 9, as printed — false**: for `m ≥ 1`, the polynomials invariant under
`[s · f](X) = s f(ŝ⁻¹ X s) ŝ⁻¹` are not those with basis `1, X, X², …`: `1` is not invariant,
`e₁ · 1 · ê₁⁻¹ = −1`.  Corrected in `section_4_invariants`. -/
theorem section_4_invariants_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∀ f : CliffordPolynomial m, PinInvariantFunPrinted (cliffordPolynomialRealize m f) ↔
      ∃ (N : ℕ) (a : ℕ → ℝ), f = ∑ p ∈ Finset.range N,
        polynomialPositionPower p (CliffordPolynomial.ofClifford (algebraMap ℝ _ (a p))) :=
  not_pinInvariantFunPrinted_iff hm

end CliffordAnalysis.BDS10
