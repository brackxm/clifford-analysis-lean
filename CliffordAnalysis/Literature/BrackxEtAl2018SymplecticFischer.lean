/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracConformalSymmetry
public import ClassicalAnalysis.DiracWeyl.SymplecticSpinorIsotypic
public import CliffordAnalysis.Quaternionic.SymplecticFischerCounterexample
public import CliffordAnalysis.Quaternionic.SymplecticSpinorModelIrreducible

/-!
# [BDeSELS18]: Fischer decomposition for the symplectic group

F. Brackx, H. De Schepper, D. Eelbode, R. Lávička and V. Souček, "Fischer decomposition for the
symplectic group," *J. Math. Anal. Appl.* **458** (2018), 831–848, read in the preprint of
2017-06-14 (18 pp.), with the early draft of 2016-05-31 ("On symplectic irreducibility in Clifford
analysis", 24 pp.) beside it; the docstrings cite the preprint's pages. §1, pp. 1–2:
introduction. §2, pp. 2–8: generalised symmetries, Definition 1, Lemma 1, the conformal algebra
`𝔰𝔬(1, m + 1)`, Remarks 1–4, the Hermitean and quaternionic refinements, Proposition 1, the
symplectic cells, `osp(4|2)`, Definitions 2–3, Remark 5. §3, pp. 8–11: `Γ'`, Proposition 2, the
Howe harmonics, Definition 4, Theorems 1–2, Lemmas 2–3. §4, pp. 12–14: Notation 1, Remark 6,
Lemma 4, Proposition 3, Lemma 5, Corollary 1, Remark 7. §5, pp. 14–17: Theorem 3, Remarks 8–10,
Lemma 6, Proposition 4, the shifts `δ(w)`, (11), (12). §6, p. 17: Theorem 4.

The modules: `ClassicalAnalysis/DiracWeyl/DiracConformalSymmetry.lean` (§2: `𝔰𝔬(1, m + 1)` as
first-order generalised symmetries of `∂`, Remarks 1–4);
`ClassicalAnalysis/DiracWeyl/SymplecticSpinorFischer.lean` (generalised symmetries, the adjoints of
the raising operators of `osp(4|2)`, the components and their independence), on
`ClassicalAnalysis/DiracWeyl/QuaternionicOspLowestWeight.lean` (`osp(4|2)`-monogenics as lowest
weight vectors), `ClassicalAnalysis/Algebra/LowestWeightSpan.lean` (orthogonality of the modules
of lowest weight vectors) and `ClassicalAnalysis/DiracWeyl/QuaternionicOspWords.lean` (the matrix
of the components `5`, `6`); the spanning in
`ClassicalAnalysis/DiracWeyl/SymplecticSpinorSpanning.lean` (Lemma 6 and Proposition 4 as one
induction over the grade, Proposition 4's normal ordering `𝓔†ᵏQˡw`, the step from the words to
the components); (7) and Theorem 4 in
`ClassicalAnalysis/DiracWeyl/SymplecticSpinorDecomposition.lean`;
§3 in `ClassicalAnalysis/DiracWeyl/SymplecticSpinorHoweHarmonics.lean`; §4 in
`ClassicalAnalysis/DiracWeyl/SymplecticSpinorIrreducible.lean`,
`ClassicalAnalysis/DiracWeyl/SymplecticSpinorHighestWeight.lean` (highest weight theory of the
diagonal `𝔰𝔭_{2p}(ℂ)`), `ClassicalAnalysis/DiracWeyl/SymplecticSpinorIsotypic.lean` ((6), Lemma 5,
Remark 7's equalities, `p = 1`) and
`CliffordAnalysis/Quaternionic/SymplecticSpinorModelIrreducible.lean`; the counterexamples in
`CliffordAnalysis/Quaternionic/SymplecticFischerCounterexample.lean`.

Where the formal statement departs from the paper:

* the polynomial model `ℂ[z, z̄] ⊗ A` of [BDeSELS16]'s key file (`A` finite-dimensional with
  anticommuting square roots `𝔊` of `−1`), with a basis `b` of `A` for which the generators are
  skew (`hG`), which gives the Fischer inner product its adjoint pairs; spinor-valued polynomials
  are the case `A = ℂ_{4p}` (for §4, the left ideal of the vacuum `I`); the library's Witt basis is
  the negative of the paper's, so `v_r` is the paper's up to sign;
* §2 in a Dirac–Weyl system over an `ℝ`-algebra; the grading element of `𝔰𝔬(1, m + 1)` is `E`
  (the printed `2E + m − 1` gives `[2E + m − 1, Y_a] = 2aY_a`); Remark 2 by the brackets of the
  Laplace symmetries; Remark 3 by the matrix realisation of `ℝ_{1,1}` on its generators, the
  bivector picture and the Vahlen matrices not stated; Remark 4 by `a ↦ a₀ + a₁I` on `ℂ`;
* the words of Theorem 3 in [BDeSELS16]'s order and form `S^{r,α}_{a,b}`, `α = 0, …, 15`
  (`ospShift`; `z^Jz^{†J}` for `z^{†J}z^J`, `z^Jz†` for `z†z^J`, equal up to sign and `|z|²`
  terms, Remark 9), with the projections `π` as [BDeSELS16]'s explicit embedding factors;
  Remark 9 by the anticommutation relations, Remark 10 by (11) (`display_11_top`,
  `display_11_diag`);
* Theorem 3 with `S^{r,6}_{a,b}` dropped for `r = b = 1` as well (`OspDegenerate`); Lemma 3 and
  Theorem 2 with `z^{†J} K¹_{a,b−1}` dropped for `r = 0`, `a ≥ 1` (`lemma_3_corrected`,
  `theorem_2_corrected`);
* Lemma 6 and Proposition 4 as one statement: each polynomial of fixed bidegree and spin degree is
  a sum of `𝓔†ᵏQˡ w S^{r'}_{a',b'}`, `w` a word in `z, z†, z^J, z^{†J}` (`lemma_6_proposition_4`);
* §4: `Sp(p)` through its Lie algebra, the diagonal `𝔰𝔭_{2p}(ℂ)` on variables and values, and for
  `p ≥ 2` (`p = q + 2`); the vanishing of Corollary 1 proved directly (`corollary_1_zero`);
  a consequence of Howe's Theorem 9 [11, Theorem 9 (ii)–(iii)] as the hypothesis `HoweCellDuality`
  (each spinor cell is `0` or irreducible, which is Corollary 1's irreducibility itself, assumed
  rather than derived as on p. 14; Howe's theorem itself is not built), under which Corollary 1's
  irreducibility, Proposition 3 with (6) and the weights in `Λ` (`display_6`,
  `proposition_3_weights`), Lemma 5 (`lemma_5`, `H ∩ I_λ = Θ_λ`; the paper derives Lemma 5 from
  Theorem 9 (iii), here Lemma 5 is derived from the hypothesis with the highest weight theory of
  `ClassicalAnalysis/DiracWeyl/SymplecticSpinorHighestWeight.lean`) and Remark 7's equalities hold;
  the isotypic components are taken in `P(ℝ^{4p}; 𝕊)` (`ospIsotypic 𝔊 (spinorPoly I)`), the
  Cartan products `S̃^r_{a,b}` of Remark 7 as the isotypic components of weight `(a, b) + (1^r)`
  in `H^S_{a,b} ⊗ 𝕊^r_r` (`remark_7_eq`; that `S̃⁰_{a,b}` is all of `H^S_{a,b} ⊗ 𝕊⁰`, the
  irreducibility of `H^S_{a,b}` from [5], is not stated); Remark 7's "indeed" inclusions also
  without the hypothesis (`remark_7`); for `p = 1` the vanishing of all cells but `S⁰_{0,0}` and
  `S¹_{a,0}` (`section_4_p_one`), Notation 1's two-row `Λ` not applying.

Errata (checked on the page images): p. 17, the proof's "otherwise `S^r_{a−1,b−1} = 0`" fails at
`r = b = 1`, where `S¹_{a−1,0} ≠ 0` and the matrix of its two components is singular; the printed
sum (8) is not direct there for `p ≥ 2` (`theorem_3_printed_one_one`, on `z₁𝔣₁†I ∈ S¹_{1,0}`), and
so neither is [BDeSELS16]'s Theorem 4 as printed (`BDeSELS16.theorem_4_printed`). P. 11, Lemma 3's
directness fails at `r = 0`: the proof infers `a = 0` from `K⁰_{a,b} = 0` and drops
`z K¹_{a−1,b}`, but `z^{†J} K¹_{1,0}` meets `z K¹_{0,1}` (`lemma_3_printed`, for every `p ≥ 1`).

Not stated: for `p = 1`, the highest weight vectors `z₁ᵃ𝔣₁†I` and the irreducibility of
`S¹_{a,0}`.

This file is [BDeSELS18]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis.BDeSELS18

/-! ## §2: generalised symmetries -/

/-- **[BDeSELS18, Definition 1], p. 2**: `φ` is a generalised symmetry of `D` if
`[φ, D] = ψ D` for some `ψ`. -/
theorem definition_1 {R : Type*} [Ring R] (D φ : R) :
    IsGeneralisedSymmetry D φ ↔ ∃ ψ : R, φ * D - D * φ = ψ * D :=
  Iff.rfl

/-- **[BDeSELS18, Lemma 1], p. 2**: the commutator of two generalised symmetries is a generalised
symmetry. -/
theorem lemma_1 {R : Type*} [Ring R] {D φ₁ φ₂ : R} (h₁ : IsGeneralisedSymmetry D φ₁)
    (h₂ : IsGeneralisedSymmetry D φ₂) : IsGeneralisedSymmetry D (φ₁ * φ₂ - φ₂ * φ₁) :=
  h₁.commutator h₂

/-! ## §2: the conformal algebra `𝔰𝔬(1, m + 1)` -/

section Conformal

variable {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ} (S : DiracWeylSystem R m)

/-- **[BDeSELS18, §2, p. 3]: `𝔤₊₁`**: `I∂ⱼI = −|x|²∂ⱼ + xⱼ(2E + m − 1) + x ∧ eⱼ` is a generalised
symmetry of `∂`, `[I∂ⱼI, ∂] = −2xⱼ ∂`; `∂ⱼ` (`𝔤₋₁`) is a symmetry. -/
theorem section_2_generalised_symmetries (j : Fin m) :
    S.conformalK j * S.dirac - S.dirac * S.conformalK j = -(2 * S.X j) * S.dirac ∧
      IsGeneralisedSymmetry S.dirac (S.conformalK j) ∧ IsGeneralisedSymmetry S.dirac (S.D j) :=
  ⟨S.conformalK_mul_dirac_sub j, S.isGeneralisedSymmetry_conformalK j, S.isGeneralisedSymmetry_D j⟩

/-- **[BDeSELS18, §2, pp. 3–4]: `𝔰𝔬(m)`**: `dLⱼₖ = Lⱼₖ − ½eⱼₖ` commutes with `∂`, and `𝔤₋₁` is the
defining representation, `[dLⱼₖ, ∂ₗ] = δₗₖ∂ⱼ − δₗⱼ∂ₖ`. -/
theorem section_2_so_m (j k l : Fin m) :
    S.conformalL j k * S.dirac - S.dirac * S.conformalL j k = 0 ∧
      S.conformalL j k * S.D l - S.D l * S.conformalL j k =
        (if l = k then S.D j else 0) - if l = j then S.D k else 0 :=
  ⟨S.conformalL_mul_dirac_sub j k, S.conformalL_mul_D_sub j k l⟩

/-- **[BDeSELS18, §2, p. 3]: the brackets of `𝔤₋₁` and `𝔤₊₁`**: `[∂ⱼ, I∂ⱼI] = 2E + m − 1` and
`[∂ⱼ, I∂ₖI] = −2dLⱼₖ` for `j ≠ k`. -/
theorem section_2_brackets {j k : Fin m} (h : j ≠ k) :
    S.D j * S.conformalK j - S.conformalK j * S.D j = 2 * S.euler + (m : R) - 1 ∧
      S.D j * S.conformalK k - S.conformalK k * S.D j = -(2 * S.conformalL j k) :=
  ⟨S.D_mul_conformalK_self_sub j, S.D_mul_conformalK_sub_of_ne h⟩

/-- **[BDeSELS18, §2, p. 3]: the grading**: `[E, ∂ⱼ] = −∂ⱼ`, `[E, dLⱼₖ] = 0`, `[E, I∂ⱼI] = I∂ⱼI`
(the grading element is `E`; the printed `2E + m − 1` gives `[2E + m − 1, Y_a] = 2a Y_a`). -/
theorem section_2_grading (j k : Fin m) :
    S.euler * S.D j - S.D j * S.euler = -S.D j ∧
      S.euler * S.conformalL j k - S.conformalL j k * S.euler = 0 ∧
      S.euler * S.conformalK j - S.conformalK j * S.euler = S.conformalK j :=
  ⟨S.euler_mul_D_sub j, S.euler_mul_conformalL_sub j k, S.euler_mul_conformalK_sub j⟩

/-- **[BDeSELS18, Remark 1], p. 3**: `I∂ⱼI` and `∂ⱼ` act on the null solutions of `∂`, raising and
lowering the degree (`section_2_grading`). -/
theorem remark_1 {M : Type*} [AddCommGroup M] [Module R M] (j : Fin m) {f : M}
    (hf : S.dirac • f = 0) : S.dirac • (S.conformalK j • f) = 0 ∧ S.dirac • (S.D j • f) = 0 :=
  S.dirac_conformalK_apply_eq_zero j hf

omit [Algebra ℝ R] in
/-- **[BDeSELS18, Remark 2], p. 3**: for the Laplace operator, `−|x|²∂ⱼ + xⱼ(2E + m − 2)` is a
generalised symmetry, `[Δ, ·] = 4xⱼΔ`, with `[∂ⱼ, ·] = δⱼₖ(2E + m − 2) − 2Lⱼₖ`, the brackets of
`𝔰𝔬(1, m + 1)`. -/
theorem remark_2 (j k : Fin m) :
    S.laplacian * S.conformalKLap j - S.conformalKLap j * S.laplacian = 4 * S.X j * S.laplacian ∧
      S.D j * S.conformalKLap k - S.conformalKLap k * S.D j =
        (if j = k then 2 * S.euler + (m : R) - 2 else 0) - 2 * (S.X j * S.D k - S.X k * S.D j) :=
  ⟨S.laplacian_mul_conformalKLap_sub j, S.D_mul_conformalKLap_sub j k⟩

end Conformal

/-- **[BDeSELS18, Remark 3], p. 3, `ℝ_{1,1} ≅ ℝ^{2×2}`**: on the generators. -/
theorem remark_3 :
    vahlenE₁ * vahlenE₁ = 1 ∧ vahlenE₂ * vahlenE₂ = -1 ∧
      vahlenE₁ * vahlenE₂ = -(vahlenE₂ * vahlenE₁) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℝ, ∃ a b c d : ℝ,
        M = a • 1 + b • vahlenE₁ + c • vahlenE₂ + d • (vahlenE₁ * vahlenE₂) :=
  vahlen_relations

/-- **[BDeSELS18, Remark 4], p. 5**: for a complex structure `I`, `a ↦ a₀ + a₁ I` is an injective
multiplicative map from `ℂ` sending `i` to `I`, so
`S₁ = {I} ⊂ {a₀ + a₁ I : a₀² + a₁² = 1} ≅ U(1)`. -/
theorem remark_4 {R : Type*} [Ring R] [Algebra ℝ R] {J : R} (hJ : J * J = -1)
    (hli : LinearIndependent ℝ ![(1 : R), J]) :
    (∀ z w, circleRep J (z * w) = circleRep J z * circleRep J w) ∧ circleRep J Complex.I = J ∧
      Function.Injective (circleRep J) :=
  ⟨circleRep_mul J hJ, circleRep_I J, circleRep_injective J hli⟩

/-! ## §5: Remark 9 -/

/-- **[BDeSELS18, Remark 9], p. 15**: `z`, `z†` anticommute with `z^J`, `z^{†J}`, and
`z†z = −zz† + |z|²`, `z^{†J}z^J = −z^Jz^{†J} + |z|²`, so the order of the letters in a word only
changes `π(w S^{r'}_{a',b'})` by a sign and by `|z|²` terms, which `π` kills. -/
theorem remark_9 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) :
    (S.hz * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hz = 0 ∧
      S.hz * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hz = 0 ∧
      S.hzDagger * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hzDagger = 0 ∧
      S.hzDagger * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hzDagger = 0) ∧
    S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq ∧
      S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHz (twistJ p) = S.hNormSq :=
  ⟨⟨S.hz_mul_twistHz_add, S.hz_mul_twistHzDagger_add, S.hzDagger_mul_twistHz_add,
    S.hzDagger_mul_twistHzDagger_add⟩, S.hz_mul_hzDagger_add, S.twistHz_mul_twistHzDagger_add⟩

/-! ## §4: the `𝔰𝔭_{2p}` action and Remark 7 -/

/-- **[BDeSELS18, §§2, 4]: `Sp(p)` and `osp(4|2)` commute**: the diagonal `𝔰𝔭_{2p}(ℂ)` (on the
variables and on the values) commutes with the generators of `osp(4|2)`. -/
theorem section_4_sp_commutes {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) {g : R} (hg : g ∈ S.spDiagGens) :
    g * S.hDirac = S.hDirac * g ∧ g * S.hDiracDagger = S.hDiracDagger * g ∧
      g * S.twistHDirac (twistJ p) = S.twistHDirac (twistJ p) * g ∧
      g * S.twistHDiracDagger (twistJ p) = S.twistHDiracDagger (twistJ p) * g ∧
      g * S.sympE = S.sympE * g ∧ g * S.wittPair.sympP = S.wittPair.sympP * g ∧
      g * S.spinEuler = S.spinEuler * g ∧ g * S.hEuler = S.hEuler * g ∧
      g * S.hEulerDagger = S.hEulerDagger * g :=
  S.spDiagGens_commute hg

/-- **[BDeSELS18, Remark 7], p. 14**: the right-hand sides lie in `ker(Δ, 𝓔, P)` with the right
bidegree and spin degree: `z S¹_{a−1,0}`, `zz^{†J} S²_{a−1,b−1}` in `H^S_{a,b} ⊗ 𝕊⁰` and
`(z^{†J} − (a − b + 2)⁻¹𝓔†z) S²_{a,b−1}` in `H^S_{a,b} ⊗ 𝕊¹`. -/
theorem remark_7 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    {S : DiracWeylSystem R (p + p + (p + p))} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module R V] [IsScalarTower ℂ R V] {a b : ℂ} {F G H : V}
    (hF : S.IsOspCellVec 1 (a - 1) 0 F) (hG : S.IsOspCellVec 2 (a - 1) (b - 1) G)
    (hH : S.IsOspCellVec 2 a (b - 1) H) (hab : a - b + 2 ≠ 0) :
    S.IsHarmCellVec 0 a 0 (S.hz • F) ∧
      S.IsHarmCellVec 0 a b (S.hz • S.twistHzDagger (twistJ p) • G) ∧
      S.IsHarmCellVec 1 a b
        (S.twistHzDagger (twistJ p) • H - (a - b + 2)⁻¹ • S.sympEDagger • S.hz • H) :=
  ⟨isHarmCellVec_hz hF, isHarmCellVec_hz_twistHzDagger hG, isHarmCellVec_twistHzDagger_sub hH hab⟩

/-! ## §3: Proposition 2 -/

/-- **[BDeSELS18, Proposition 2], p. 8**: (i) the `ℤ₂`-graded brackets within `Γ'(2, 0)` and within
`Γ'(0, 2)` vanish; (ii) `[Γ'(1, 1), Γ'(2, 0)] ⊆ Γ'(2, 0)`, `[Γ'(1, 1), Γ'(0, 2)] ⊆ Γ'(0, 2)`. -/
theorem proposition_2 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R]
    (S : DiracWeylSystem R (p + p + (p + p))) :
    (SuperBracketsIn S.howeInvEven S.howeInvOdd S.howeInvEven S.howeInvOdd ⊥ ∧
      SuperBracketsIn S.howeHarmEven S.howeHarmOdd S.howeHarmEven S.howeHarmOdd ⊥) ∧
    SuperBracketsIn S.howeMidEven S.howeMidOdd S.howeInvEven S.howeInvOdd S.howeInv ∧
      SuperBracketsIn S.howeMidEven S.howeMidOdd S.howeHarmEven S.howeHarmOdd S.howeHarmOps :=
  S.proposition_2

/-! ## §4: Proposition 3 -/

/-- **[BDeSELS18, Proposition 3], p. 12, `I_λ ≠ 0`**, under Howe's Theorem 9 as the hypothesis
`HoweCellDuality`: for `(a, b, r) ∈ Λ` the isotypic component of weight `(a, b) + (1^r)` contains
`S^r_{a,b}` and is not zero. -/
theorem proposition_3 {A : Type*} [Ring A] [Algebra ℂ A] {q : ℕ}
    {𝔊 : CliffordGens A (q + 2 + (q + 2) + (q + 2 + (q + 2)))} {I : A} (hH : HoweCellDuality 𝔊 I)
    (hI : ∀ k, 𝔊.witt k * I = 0) (hI0 : I ≠ 0) {a b r : ℕ} (hΛ : IsLambdaIndex (q + 2) a b r) :
    ospCellSpinor 𝔊 I r a b ≤ ospIsotypic 𝔊 (spinorPoly I) (lambdaWeight (q + 2) a b r) ∧
      ospIsotypic 𝔊 (spinorPoly I) (lambdaWeight (q + 2) a b r) ≠ ⊥ :=
  ospIsotypic_ne_bot hH hI hI0 hΛ

/-- **[BDeSELS18, Proposition 3, (6)], p. 12**, under Howe's Theorem 9 as the hypothesis
`HoweCellDuality`, `p = q + 2`: `P(ℝ^{4p}; 𝕊) = ⨁_λ I_λ` and `I_λ ≠ 0` only for `λ ∈ Λ`. -/
theorem display_6 {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {q : ℕ}
    {𝔊 : CliffordGens A (q + 2 + (q + 2) + (q + 2 + (q + 2)))} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {I : A}
    (hH : HoweCellDuality 𝔊 I) (hI : ∀ k, 𝔊.witt k * I = 0) (hI0 : I ≠ 0) :
    ⨆ μ, ospIsotypic 𝔊 (spinorPoly I) μ = spinorPoly I ∧
      iSupIndep (ospIsotypic 𝔊 (spinorPoly I)) ∧
      ∀ μ, ospIsotypic 𝔊 (spinorPoly I) μ ≠ ⊥ → μ ∈ lambdaWeights (q + 2) :=
  iSup_ospIsotypic_spinorPoly hG hH hI hI0

/-- **[BDeSELS18, proof of Proposition 3], p. 12**, under `HoweCellDuality`, `p = q + 2`: the
highest weight of every irreducible submodule of `P(ℝ^{4p}; 𝕊)` (of `H^S_{a,b} ⊗ 𝕊^r_r` in
particular) lies in `Λ`. -/
theorem proposition_3_weights {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {q : ℕ}
    {𝔊 : CliffordGens A (q + 2 + (q + 2) + (q + 2 + (q + 2)))} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {I : A}
    (hH : HoweCellDuality 𝔊 I) (hI : ∀ k, 𝔊.witt k * I = 0) (hI0 : I ≠ 0)
    {U : Submodule ℂ (HPoly A (q + 2 + (q + 2)))} (hU : U ≤ spinorPoly I)
    (hirr : IsOspSpIrreducible 𝔊 U) {w : HPoly A (q + 2 + (q + 2))} (hw : w ∈ U)
    {ν : Fin (q + 2) → ℚ} (hν : IsOspSpHighestWeight 𝔊 w ν) : ν ∈ lambdaWeights (q + 2) :=
  mem_lambdaWeights_of_isOspSpIrreducible hG hH hI hI0 hU hirr hw hν

/-- **[BDeSELS18, Lemma 5], p. 14**, under `HoweCellDuality`, `p = q + 2`: `H(ℝ^{4p}; 𝕊) ∩ I_λ`
is `Θ_λ`, the sum of the shifted copies `w 𝓔†ᵏ S^{r'}_{a',b'}` of Theorem 2 whose cell has type
`λ` (`Θ_λ = Θ̃_λ` as `S̃_λ = S_λ`, `corollary_1`). -/
theorem lemma_5 {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {q : ℕ}
    {𝔊 : CliffordGens A (q + 2 + (q + 2) + (q + 2 + (q + 2)))} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {I : A}
    (hH : HoweCellDuality 𝔊 I) (hI : ∀ k, 𝔊.witt k * I = 0) (hI0 : I ≠ 0)
    (μ : Fin (q + 2) → ℚ) :
    howeHarmSpinor 𝔊 I ⊓ ospIsotypic 𝔊 (spinorPoly I) μ =
      ⨆ (y) (_ : howeSPieceType q y = μ), howeSPieceSpinor 𝔊 I y :=
  howeHarmSpinor_inf_ospIsotypic hG hH hI hI0 μ

/-- **[BDeSELS18, Remark 7], p. 14, the equalities**, under `HoweCellDuality`, `p = q + 2`, the
Cartan products `S̃^r_{a,b}` read as the isotypic components of weight `(a, b) + (1^r)` in
`H^S_{a,b} ⊗ 𝕊^r_r` with spinor values: `S̃⁰_{a,0} = z S¹_{a−1,0}` (`a > 0`),
`S̃⁰_{a,b} = zz^{†J} S²_{a−1,b−1}` and `S̃¹_{a,b} = (z^{†J} − (a−b+2)⁻¹𝓔†z) S²_{a,b−1}`
(`b > 0`). -/
theorem remark_7_eq {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {q : ℕ}
    {𝔊 : CliffordGens A (q + 2 + (q + 2) + (q + 2 + (q + 2)))} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {I : A}
    (hH : HoweCellDuality 𝔊 I) (hI : ∀ k, 𝔊.witt k * I = 0) (hI0 : I ≠ 0) {a c : ℕ} :
    (0 < a → ospIsotypic 𝔊 ((ospHarmCell 𝔊 0 a 0).map (valMulRight I))
        (lambdaWeight (q + 2) (a - 1) 0 1) =
      ((ospCellS 𝔊 1 ((a : ℤ) - 1) 0).map (hPolyDW 𝔊).hz).map (valMulRight I)) ∧
    (0 < c → c ≤ a → ospIsotypic 𝔊 ((ospHarmCell 𝔊 0 a c).map (valMulRight I))
        (lambdaWeight (q + 2) (a - 1) (c - 1) 2) =
      ((ospCellS 𝔊 2 ((a : ℤ) - 1) ((c : ℤ) - 1)).map
        ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).twistHzDagger (twistJ (q + 2)))).map (valMulRight I)) ∧
    (0 < c → c ≤ a → ospIsotypic 𝔊 ((ospHarmCell 𝔊 1 a c).map (valMulRight I))
        (lambdaWeight (q + 2) a (c - 1) 2) =
      ((ospCellS 𝔊 2 a ((c : ℤ) - 1)).map
        ((hPolyDW 𝔊).twistHzDagger (twistJ (q + 2)) -
          ((a : ℂ) - c + 2)⁻¹ • ((hPolyDW 𝔊).sympEDagger * (hPolyDW 𝔊).hz))).map
        (valMulRight I)) :=
  ⟨remark_7_zero hG hH hI hI0, remark_7_zero_pos hG hH hI hI0, remark_7_one hG hH hI hI0⟩

/-- **[BDeSELS18, §4] for `p = 1`**: the cells vanish except `S⁰_{0,0}` and the `S¹_{a,0}`
(Notation 1's two-row `Λ` does not apply). -/
theorem section_4_p_one {A : Type*} [Ring A] [Algebra ℂ A]
    {𝔊 : CliffordGens A (1 + 1 + (1 + 1))} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {r a c : ℕ}
    (h : ¬ (r = 0 ∧ a = 0 ∧ c = 0 ∨ r = 1 ∧ c = 0)) : ospCellS 𝔊 r a c = ⊥ :=
  ospCellS_eq_bot_of_p_one b hG h

/-! ## The polynomial model -/

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ}
  {𝔊 : CliffordGens A (p + p + (p + p))} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

/-! ## §5: Theorem 3, the components -/

/-- **[BDeSELS18, Theorem 3], p. 14, the components**: for `r ≤ p` and `b ≤ a`, each `S^{r,α}_{a,b}`
lies in `H^S_{a,b} ⊗ 𝕊^r_r`. -/
theorem theorem_3_le (hp : 0 < p) {r a c : ℕ} (hr : r ≤ p) (hac : c ≤ a) (α : Fin 16) :
    ospSummand 𝔊 r a c α ≤ ospHarmCell 𝔊 r a c := by
  unfold ospSummand; split_ifs with h0
  exacts [Submodule.map_le_iff_le_comap.2 fun F hF => ospWordOp_mem_ospHarmCell hp hr hac α h0 hF,
    bot_le]

/-! ## §3: Definition 4 -/

/-- **[BDeSELS18, Definition 4], p. 9**: the Howe harmonics `H^r_{a,b}`, the polynomials of the
grade killed by `Γ'(0, 2) = span(Δ, P, ∂_z†, ∂_z^J)`. -/
theorem definition_4 {a c r : ℤ} {x : HPoly A (p + p)} :
    x ∈ howeHarm 𝔊 a c r ↔ x ∈ hPolyGrade 𝔊 a c r ∧ (hPolyDW 𝔊).laplacian x = 0 ∧
      (hPolyDW 𝔊).wittPair.sympP x = 0 ∧ (hPolyDW 𝔊).hDiracDagger x = 0 ∧
      (hPolyDW 𝔊).twistHDirac (twistJ p) x = 0 :=
  mem_howeHarm_iff

section Skew

include hG

/-! ## §2: Proposition 1 -/

/-- **[BDeSELS18, Proposition 1, (1)], p. 6** ([BDeSES10, (10)] on `ℝ^{4p}`): the polynomials of
bidegree `(a, b)` are the direct sum of the `M^r_{a',b'}` and the `w_l^{(i)} M^r_{a',b'}`, `l ≥ 1`,
`i = 1, 2`, `M^r` the Hermitean monogenics with values in `𝕊^r` (`β = r`), indexed by `(l, i, r)`;
summed over `(a, b)` (`iSup_hPolyHom`) this is (1). -/
theorem proposition_1 [FiniteDimensional ℂ A] (a c : ℤ) :
    ⨆ x : ℕ × Bool × ℕ, hPolyWordPiece 𝔊 a c x.1 x.2.1 x.2.2 = hPolyHom A (p + p) a c ∧
      iSupIndep fun x : ℕ × Bool × ℕ => hPolyWordPiece 𝔊 a c x.1 x.2.1 x.2.2 :=
  ⟨iSup_hPolyWordPiece 𝔊 b hG a c, iSupIndep_hPolyWordPiece 𝔊 b hG a c⟩

/-! ## §3: Theorems 1–2, Lemmas 2–3 -/

/-- **[BDeSELS18, Theorem 1], p. 9**: `H^r_{a,b} = S^r_{a,b} ⊕ (z H^{r+1}_{a−1,b} +
z^{†J} H^{r+1}_{a,b−1} + 𝓔† H^r_{a+1,b−1})`. -/
theorem theorem_1 [FiniteDimensional ℂ A] (r a c : ℕ) :
    ospCellS 𝔊 r a c ⊔ ((howeHarm 𝔊 ((a : ℤ) - 1) c ((r : ℤ) + 1)).map (hPolyDW 𝔊).hz ⊔
      (howeHarm 𝔊 a ((c : ℤ) - 1) ((r : ℤ) + 1)).map ((hPolyDW 𝔊).twistHzDagger (twistJ p)) ⊔
      (howeHarm 𝔊 ((a : ℤ) + 1) ((c : ℤ) - 1) r).map (hPolyDW 𝔊).sympEDagger) =
        howeHarm 𝔊 a c r ∧
    Disjoint (ospCellS 𝔊 r a c) ((howeHarm 𝔊 ((a : ℤ) - 1) c ((r : ℤ) + 1)).map (hPolyDW 𝔊).hz ⊔
      (howeHarm 𝔊 a ((c : ℤ) - 1) ((r : ℤ) + 1)).map ((hPolyDW 𝔊).twistHzDagger (twistJ p)) ⊔
      (howeHarm 𝔊 ((a : ℤ) + 1) ((c : ℤ) - 1) r).map (hPolyDW 𝔊).sympEDagger) :=
  ⟨ospCellS_sup_eq_howeHarm b hG r a c, disjoint_ospCellS_howeHarm b hG r a c⟩

omit hG in
/-- **[BDeSELS18, Lemma 2, (3)], p. 10**: `K^r_{a,b} = ⨁_{j ≤ b} 𝓔†^j S^r_{a+j,b−j}`. -/
theorem lemma_2 [FiniteDimensional ℂ A] (a : ℤ) (c r : ℕ) :
    ⨆ j : Fin (c + 1), (ospCellS 𝔊 r (a + (j : ℕ)) ((c : ℤ) - (j : ℕ))).map
        ((hPolyDW 𝔊).sympEDagger ^ (j : ℕ)) = howeK 𝔊 a c r ∧
      iSupIndep fun j : Fin (c + 1) => (ospCellS 𝔊 r (a + (j : ℕ)) ((c : ℤ) - (j : ℕ))).map
        ((hPolyDW 𝔊).sympEDagger ^ (j : ℕ)) :=
  ⟨iSup_howeK a c r, iSupIndep_howeK a c r⟩

/-- **[BDeSELS18, Lemma 3, (4)], p. 10**: `H^r_{a,b} = K^r_{a,b} + z K^{r+1}_{a−1,b} +
z^{†J} K^{r+1}_{a,b−1} + z z^{†J} K^{r+2}_{a−1,b−1}`, direct for `r ≥ 1` (for `r = 0` see
`lemma_3_printed`). -/
theorem lemma_3 [FiniteDimensional ℂ A] {a c r : ℕ} (hr : r ≠ 0) :
    ⨆ i, howeKPiece 𝔊 a c r i = howeHarm 𝔊 a c r ∧ iSupIndep (howeKPiece 𝔊 a c r) :=
  ⟨iSup_howeKPiece b hG a c r, iSupIndep_howeKPiece hr⟩

/-- **[BDeSELS18, Lemma 3], corrected**: for every `r` (`z^{†J} K¹_{a,b−1}` dropped for `r = 0`,
`a ≥ 1`) the sum is `H^r_{a,b}` and direct. -/
theorem lemma_3_corrected [FiniteDimensional ℂ A] (a c r : ℕ) :
    ⨆ i, howeKPieceCorr 𝔊 a c r i = howeHarm 𝔊 a c r ∧ iSupIndep (howeKPieceCorr 𝔊 a c r) :=
  ⟨iSup_howeKPieceCorr b hG a c r, iSupIndep_howeKPieceCorr a c r⟩

/-- **[BDeSELS18, Theorem 2, (2)], p. 10**: `H^r_{a,b} = ⨁_{k ≤ b} (𝓔†^k S^r_{a+k,b−k} ⊕
z 𝓔†^k S^{r+1}_{a+k−1,b−k} ⊕ z^{†J} 𝓔†^k S^{r+1}_{a+k,b−k−1} ⊕
z z^{†J} 𝓔†^k S^{r+2}_{a+k−1,b−k−1})`,
direct for `r ≥ 1`. -/
theorem theorem_2 [FiniteDimensional ℂ A] {a c r : ℕ} (hr : r ≠ 0) :
    ⨆ x, howeSPiece 𝔊 a c r x = howeHarm 𝔊 a c r ∧ iSupIndep (howeSPiece 𝔊 a c r) :=
  ⟨iSup_howeSPiece b hG a c r, iSupIndep_howeSPiece hr⟩

/-- **[BDeSELS18, Theorem 2], corrected**: for every `r` (the summands `z^{†J} 𝓔†^k S¹_{a+k,b−k−1}`
dropped for `r = 0`, `a ≥ 1`) the sum is `H^r_{a,b}` and direct. -/
theorem theorem_2_corrected [FiniteDimensional ℂ A] (a c r : ℕ) :
    ⨆ x, howeSPieceCorr 𝔊 a c r x = howeHarm 𝔊 a c r ∧ iSupIndep (howeSPieceCorr 𝔊 a c r) :=
  ⟨iSup_howeSPieceCorr b hG a c r, iSupIndep_howeSPieceCorr a c r⟩

/-- **[BDeSELS18, Remark 6 and Corollary 1], pp. 12, 14**: `S⁰_{a,b} = 0` for `(a, b) ≠ (0, 0)`
and `S¹_{a,b} = 0` for `b ≠ 0`; for `b ≤ a`, `r ≤ p`, `S^r_{a,b} = 0` off Notation 1's `Λ`. -/
theorem corollary_1_zero {r a c : ℕ} (h : r = 0 ∧ (a ≠ 0 ∨ c ≠ 0) ∨ r = 1 ∧ c ≠ 0) :
    ospCellS 𝔊 r a c = ⊥ :=
  ospCellS_zero_one_eq_bot 𝔊 b hG h

/-- **[BDeSELS18, Notation 1, Corollary 1], pp. 12, 14**: for `b ≤ a`, `r ≤ p`, `S^r_{a,b} = 0`
unless `(a, b, r) ∈ Λ`. -/
theorem corollary_1_lambda {r a c : ℕ} (hca : c ≤ a) (hr : r ≤ p) (h : ¬ IsLambdaIndex p a c r) :
    ospCellS 𝔊 r a c = ⊥ :=
  ospCellS_eq_bot_of_not_isLambdaIndex 𝔊 b hG hca hr h

/-! ## §4: the cells of spin degree `0` -/

/-- **[BDeSELS18, Remark 6 and Corollary 1], pp. 12, 14**: `S⁰_{a,b} = 0` for
`(a, b) ≠ (0, 0)`. -/
theorem remark_6_zero {a c : ℕ} (h : a ≠ 0 ∨ c ≠ 0) : ospCellS 𝔊 0 a c = ⊥ :=
  ospCellS_zero_eq_bot b hG h

/-! ## §5: Theorem 3, the directness -/

/-- **[BDeSELS18, Theorem 3], p. 14, the directness, corrected**: the components `S^{r,α}_{a,b}`
are independent, `S^{r,6}_{a,b} = π(z^{†J}z^J S^r_{a−1,b−1})` dropped for `r = p`, `a = b` and
`r = b = 1`. -/
theorem theorem_3_iSupIndep (hp : 0 < p) {r a c : ℕ} (hr : r ≤ p) (hac : c ≤ a) :
    iSupIndep (ospSummandCorr 𝔊 r a c) :=
  iSupIndep_ospSummandCorr b hG hp hr hac

/-- **[BDeSELS18, Theorem 3], p. 14, the spanning, corrected**: for `r ≤ p` and `b ≤ a`,
`H^S_{a,b} ⊗ 𝕊^r_r` is the sum of the components, `S^{r,6}_{a,b}` dropped for `r = p`, `a = b`,
`r = b = 1` (the directness is `theorem_3_iSupIndep`). -/
theorem theorem_3 [FiniteDimensional ℂ A] (hp : 0 < p) {r a c : ℕ} (hr : r ≤ p) (hac : c ≤ a) :
    ⨆ α, ospSummandCorr 𝔊 r a c α = ospHarmCell 𝔊 r a c :=
  iSup_ospSummandCorr_eq b hG hp hr hac

/-- **[BDeSELS18, Lemma 6 and Proposition 4], pp. 14–15**: every polynomial of bidegree `(a, b)`
and spin degree `r` is a sum of `𝓔†ᵏQˡ w S^{r'}_{a',b'}`, `w` a word in `z, z†, z^J, z^{†J}`. -/
theorem lemma_6_proposition_4 [FiniteDimensional ℂ A] (a c r : ℕ) :
    hPolyGrade 𝔊 a c r ≤ ospSpan 𝔊 :=
  hPolyGrade_le_ospSpan b hG a c r

/-- **[BDeSELS18, Theorem 3 and (11)], pp. 14, 16, for `r = p`**:
`π(zz†S^p_{a−1,b−1}) = π(z^{†J}z^J S^p_{a−1,b−1})`, here `S^{p,5} = S^{p,6}` vector by vector. -/
theorem display_11_top {a c : ℂ} {s : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec p (a - 1) (c - 1) s) (hA : a - c + 2 ≠ 0)
    (hL : 2 * (p : ℂ) + a + c - 2 ≠ 0) :
    (hPolyDW 𝔊).ospWordExpr 5 a c p s = (hPolyDW 𝔊).ospWordExpr 6 a c p s :=
  ospWordExpr_five_eq_six_of_top b hG hs hA hL

/-- **[BDeSELS18, Theorem 3 and (11)], pp. 14, 16, for `a = b`**:
`π(zz†S^r_{a−1,a−1}) = π(z^{†J}z^J S^r_{a−1,a−1})`, here `S^{r,5} = −S^{r,6}` vector by vector. -/
theorem display_11_diag {c r : ℂ} {s : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec r (c - 1) (c - 1) s) (hP : (p : ℂ) - r + 2 ≠ 0)
    (hL : 2 * (p : ℂ) + c + c - 2 ≠ 0) :
    (hPolyDW 𝔊).ospWordExpr 5 c c r s = -(hPolyDW 𝔊).ospWordExpr 6 c c r s :=
  ospWordExpr_five_eq_neg_six_of_diag b hG hs hP hL

/-- **[BDeSELS18, Remark 8 and (12)], pp. 14, 16**: for `r = p` and `a = b`,
`π(zz†S^p_{a−1,a−1}) = π(z^{†J}z^J S^p_{a−1,a−1}) = 0`. -/
theorem remark_8 {c : ℂ} {s : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec p (c - 1) (c - 1) s) (hL : 2 * (p : ℂ) + c + c - 2 ≠ 0) :
    (hPolyDW 𝔊).ospWordExpr 5 c c p s = 0 ∧ (hPolyDW 𝔊).ospWordExpr 6 c c p s = 0 :=
  spin_top_diag_eq_zero b hG hs hL

/-- **The case `r = b = 1` of [BDeSELS18, Theorem 3], p. 17**: `S^{1,5}_{a,1} = −a S^{1,6}_{a,1}`
vector by vector, so the sum (8) over `A¹_{a,1} = A` is not direct (the matrix of the two
components of `S¹_{a−1,0}` is singular). -/
theorem theorem_3_one_one {a : ℂ} {s : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec 1 (a - 1) (1 - 1) s) (hA : a - 1 + 2 ≠ 0)
    (hP : (p : ℂ) - 1 + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + 1 - 2 ≠ 0) :
    (hPolyDW 𝔊).ospWordExpr 5 a 1 1 s = -(a • (hPolyDW 𝔊).ospWordExpr 6 a 1 1 s) :=
  ospWordExpr_five_eq_of_one_one b hG hs hA hP hL

/-! ## §4–§6: (7) and Theorem 4 -/

/-- **[BDeSELS18, (7)], p. 12**: the `A`-valued polynomials are the direct sum of the blocks
`|z|^{2ℓ}Qʲ𝓔†ᵗ(H^S_{a,b} ⊗ 𝕊^r_r)`, indexed by `(r, a, b, t, j, ℓ)` with `b ≤ a`, `t ≤ a − b`,
`r + j ≤ p` (the other members `0`). -/
theorem display_7 [FiniteDimensional ℂ A] :
    ⨆ x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
        howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
        howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 :=
  ⟨iSup_howeBlock b hG, iSupIndep_howeBlock b hG⟩

/-- **The value decomposition behind (7)**: `⨆ⱼ Qʲ(ker P ∩ 𝕊^r) = ⊤` in the model. -/
theorem display_7_values [FiniteDimensional ℂ A] :
    ⨆ x : ℕ × ℕ, cellPolyShift 𝔊 x.1 x.2 = ⊤ :=
  iSup_cellPolyShift_eq_top b hG

/-- **[BDeSELS18, Theorem 4], p. 17, corrected**: the polynomials are the direct sum of the
`|z|^{2ℓ} Qʲ 𝓔†^t π(S^{r,w}_{a,b})`, indexed by `(r, a, b, α, t, j, ℓ)` with `b ≤ a`,
`t ≤ a − b`, `r + j ≤ p` (the other members `0`), `S^{r,6}_{a,b}` dropped for `r = p`, `a = b`,
`r = b = 1` as in Theorem 3. -/
theorem theorem_4 [FiniteDimensional ℂ A] (hp : 0 < p)
    (piece : ℕ × ℕ × ℕ × Fin 16 × ℕ × ℕ × ℕ → Submodule ℂ (HPoly A (p + p)))
    (hpiece : ∀ r a c α t j ℓ, piece (r, a, c, α, t, j, ℓ) =
      if c ≤ a ∧ t ≤ a - c ∧ r + j ≤ p then
        (((ospSummandCorr 𝔊 r a c α).map (hzPolyOp A (sympEDagger p) ^ t)).map
          ((hPolyDW 𝔊).wittPair.sympQ ^ j)).map ((hPolyDW 𝔊).hNormSq ^ ℓ)
      else ⊥) :
    ⨆ x, piece x = ⊤ ∧ iSupIndep piece := by
  obtain rfl : piece = fun x => howePiece 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
    x.2.2.2.2.2.2 := funext fun x => (hpiece _ _ _ _ _ _ _).trans (howePiece_eq _ _ _ _ _ _ _).symm
  exact ⟨iSup_howePiece b hG hp, iSupIndep_howePiece b hG hp⟩

end Skew

/-- **[BDeSELS18, Lemma 3], p. 10, the directness, as printed, at `r = 0`**, refuted: in the spinor
model, for every `p ≥ 1`, the four summands of `H⁰_{1,1}` are not independent, `z^{†J} K¹_{1,0}`
meeting `z K¹_{0,1}` on `z^{†J}(z₁𝔣₁†I)` (the printed proof concludes `a = 0` from
`K⁰_{a,b} = 0` and drops `z K¹_{a−1,b}`, which need not vanish). -/
theorem lemma_3_printed {p : ℕ} (hp : 0 < p) :
    ¬ iSupIndep (howeKPiece (complexEucGens (p + p + (p + p))) 1 1 0) :=
  not_iSupIndep_howeKPiece_zero_one_one hp

/-- **[BDeSELS18, Theorem 3, (8)], p. 14, as printed, at `r = b = 1`**, refuted: for `p ≥ 2`
(so `r ≠ p`, `a ≠ b`, `A¹_{2,1} = A`) the sixteen components of `H^S_{2,1} ⊗ 𝕊¹_1` are not
independent in the spinor model: `S^{1,5}_{2,1}` and `S^{1,6}_{2,1}` meet in a nonzero vector,
the components of `z₁𝔣₁†I ∈ S¹_{1,0}`. -/
theorem theorem_3_printed_one_one {p : ℕ} (hp : 1 < p) :
    ¬ iSupIndep (ospSummand (complexEucGens (p + p + (p + p))) 1 2 1) :=
  not_iSupIndep_ospSummand_one_two_one hp

/-! ## §4: Lemma 4, Proposition 3, Corollary 1 -/

/-- **[BDeSELS18, Lemma 4], p. 12**, in the spinor model, `p = q + 2`: for `(a, b, r) ∈ Λ`,
`s^r_{a,b} = h_{a,b} v_r` is a highest weight vector of weight `(a, b) + (1^r)` in `S^r_{a,b}`,
and `0 ≠ S̃_λ ⊆ S_λ`. -/
theorem lemma_4 {q a b r : ℕ} (hΛ : IsLambdaIndex (q + 2) a b r) :
    IsOspSpHighestWeight (spinorGensQ q) (ospHwVec (spinorGensQ q) (spinorVacQ q) a b r)
        (lambdaWeight (q + 2) a b r) ∧
      ospHwVec (spinorGensQ q) (spinorVacQ q) a b r ∈
        ospCellSpinor (spinorGensQ q) (spinorVacQ q) r a b ∧
      ospSpSpan (spinorGensQ q) (ospHwVec (spinorGensQ q) (spinorVacQ q) a b r) ≠ ⊥ ∧
      ospSpSpan (spinorGensQ q) (ospHwVec (spinorGensQ q) (spinorVacQ q) a b r) ≤
        ospCellSpinor (spinorGensQ q) (spinorVacQ q) r a b :=
  ospHwVec_cartanProduct_spinor hΛ

/-- **[BDeSELS18, Corollary 1], p. 14**, in the spinor model, assuming every spinor cell is `0` or
irreducible (`HoweCellDuality`, a consequence of Howe's Theorem 9 that contains this corollary's
irreducibility): for `(a, b, r) ∈ Λ`, `S^r_{a,b}` is generated by `s^r_{a,b}`, of highest weight
`(a, b) + (1^r)`, and so is irreducible. -/
theorem corollary_1 {q a b r : ℕ} (hH : HoweCellDuality (spinorGensQ q) (spinorVacQ q))
    (hΛ : IsLambdaIndex (q + 2) a b r) :
    IsOspSpIrreducible (spinorGensQ q) (ospCellSpinor (spinorGensQ q) (spinorVacQ q) r a b) ∧
      ospCellSpinor (spinorGensQ q) (spinorVacQ q) r a b =
        ospSpSpan (spinorGensQ q) (ospHwVec (spinorGensQ q) (spinorVacQ q) a b r) ∧
      IsOspSpHighestWeight (spinorGensQ q) (ospHwVec (spinorGensQ q) (spinorVacQ q) a b r)
        (lambdaWeight (q + 2) a b r) :=
  ospCellSpinor_eq_ospSpSpan_spinor hH hΛ

end CliffordAnalysis.BDeSELS18
