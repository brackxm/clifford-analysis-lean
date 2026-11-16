/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Spinor.MasslessSpinOneFischer
public import ClassicalAnalysis.Spinor.MasslessSpinOneForms

/-!
# [BDeSKS18]: Fischer decomposition for massless fields of spin 1 in dimension 4

F. Brackx, H. De Schepper, L. Krump and V. Souček, "Fischer decomposition for massless fields of
spin 1 in dimension 4," *Complex Analysis and Operator Theory* 12(2), 2018, 439–456,
doi:10.1007/s11785-017-0697-x (Zbl 1468.30082; published online 22 June 2017); read in the
authors' preprint (15 pp., numbered 1–15), whose page numbers are the ones cited here.  The
journal's pagination of the individual results was not available.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `ℝ⁴` with coordinates `v₀, …, v₃`, complex polynomials
`MvPolynomial (Fin 4) ℂ`, `P_k` their homogeneous part of degree `k`
(`homogeneousSubmodule (Fin 4) ℂ k`) and `H_k` the harmonic one (`harmonicSubmodule ℂ 4 k`); the
half-spinor
spaces `S_A`, `S_{A'}` are `ℂ²` (`Fin 2 → ℂ`), with `ε_{AB} = ε^{AB} = [[0, 1], [−1, 0]]`
(`spinEps`), `s^A = ε^{AB}s_B` (`spinRaise`), `s_B = s^Aε_{AB}` (`spinLower`).  A point is the spinor
`x_{AA'} = (1/√2)[[v₀ + iv₃, v₁ + iv₂], [−v₁ + iv₂, v₀ − iv₃]]` (`spinX`), the gradient
`∇_{AA'}` (`spinNabla`), with `x^{AA'}` (`spinXUp`), `∇^{AA'}` (`spinNablaUp`) and
`|x|² = ∑ vₐ²` (`polyRadiusSq ℂ 4`), `Δ = ∑ ∂ₐ²` (`polyLaplacian ℂ 4`).  A spin-1 field is a
two-index array
of polynomials (`SpinField`): `φ_{AA'}` (`S_{AA'}`, the 1-forms), `φ_{AB}` (`S_{(AB)}`) or
`φ_{A'B'}` (`S_{(A'B')}`), the last two symmetric (`symField`); `P_k ⊗ S_{AA'}` is `fieldHom k`,
`P_k ⊗ S_{(AB)}` and `P_k ⊗ S_{(A'B')}` are `symHom k`, `H_k ⊗ S` is `fieldHarm k`, `symHarm k`.
The operators of §3.1 are `D^±` (`massDPlus`, `massDMinus`), `E^±` (`massEPlus`, `massEMinus`),
`F` (`massF`), `G` (`massG`), their duals of §3.4 `(D^±)*`, `(E^±)*`, `F*`, `G*` (`dualDPlus`,
`dualDMinus`, `dualEPlus`, `dualEMinus`, `dualF`, `dualG`), the multiplications of Lemma 3.3
`x^B{}_{A'}φ_{BA}` (`massEPlusMul`), `x_A{}^{B'}φ_{B'A'}` (`massEMinusMul`),
`2x^{A'}{}_{(B}φ_{A)A'}` (`massDPlusMulRaw`), `2x^A{}_{(B'}φ_{A')A}` (`massDMinusMulRaw`),
`x_{AA'}f` (`massFMul`), `x^{AA'}φ_{AA'}` (`massGMul`); `Ker D⁺_k` is `kerDPlus k`, `Ker D⁻_k` is
`kerDMinus k`, `Ker E⁺_k ∩ Ker E⁻_k ∩ Ker F_k` is `kerEEF k`, multiplication by `|x|²` on fields
`fieldRadiusSq`.  The Fischer product of §3.3 is `bilinFischer` (`(x^α, x^β) = α!δ_{αβ}`), on fields
`bilinField` (Definition 3.2).  A family `⨁_{j=0}^{⌊k/2⌋} |x|^{2j}X_{k−2j}` of §§4–6 is
`layerPieceFin fieldRadiusSq X k`, indexed by the summand `t` and `j ≤ ⌊k/2⌋`, its member
`(t, j)` being `|x|^{2j}X_{k−2j,t}`, `0` when `k − 2j` is too small for the summand
(`fischerBasePlus`, `fischerBaseMinus`, `fischerBaseVectorF` list the summands of Theorems
6.1–6.3); a direct sum is an independent family whose sum is the whole space.  Selfdual and
anti-selfdual 2-forms are `selfDualForm`, `antiSelfDualForm` (`hodgeStar`, `ε_{0123} = 1`), the
identifications of Lemma 3.1 `spinToOneForm`, `spinToTwoFormPlus`, `spinToTwoFormMinus`, on fields
`oneFormField`, `twoFormFieldPlus`, `twoFormFieldMinus`.

Where the formal statement departs from the paper:

* the spinor modules are realized on values only: `SL(2, ℂ)` acts on `S_A` by matrices
  (`section_2_1_invariant`, `section_2_1_selfdual`), and a Spin(4)-module "isomorphic to `(a, b)`"
  is read as a subspace of dimension `(a + 1)(b + 1)`, the dimension of
  `⊙^a(S_A) ⊗ ⊙^b(S_{A'})`; the irreducibility of the pieces under `so(4, ℂ)` is not stated (see
  below);
* (3) is stated as `ε_{AB}ε^{CB} = ε_A{}^C = δ_A^C` and `ε^C{}_A = ε^{CB}ε_{BA} = −δ_A^C`, the
  mixed `ε` read with the raising and lowering of (1);
* (7) is stated with `|x|² = ∑ vₐ²` for real `v` (the printed `|vₐ|²` agree there) and polynomial
  coefficients, the second identity on polynomials;
* Lemma 3.1 and the identification of §2.2 are stated on values (a smooth field is a field of
  values); the interpretation of the operators as `d` and `d*` after Lemma 3.1 on polynomial
  fields, with `d*α = −∑ₐ∂ₐαₐ` and `(d*ω)_b = −∑ₐ∂ₐω_{ab}`: `D^±` is `−d*` on `Λ²_±`, `F` is `−d*`
  on 1-forms, `G` is `d`, and `dα = −(E⁺ψ + E⁻ψ)` as 2-forms (the constants are those of the
  identifications chosen, which the paper leaves open);
* the Fischer product is defined by the paper's "alternative definition", the monomials `x^α`
  orthogonal with `(x^α, x^α) = α!`;
* Lemma 3.3 is stated with the symmetric argument where the identity needs it (`φ_{AB}` in the
  first two, `ψ_{AB}` in the third and fourth), and with the multiplication of the third and
  fourth written `½(2x^{A'}{}_{(B}φ_{A)A'})`;
* Lemmas 4.1–4.3 are stated with explicit summands: the paper's `(j + 2, j)`, `(j, j)`, `(j − 2, j)`
  of `H_j ⊗ S_{(AB)}` are `Ker D⁺_j`, `(D⁺)*(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_{j−1}` and
  `(D⁺)*(E⁻)*(Ker D⁻_{j−2})` (the summands of Theorem 6.1, identified by the paper's Scheme 4), and
  those of `H_j ⊗ S_{AB'}` are `(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_j`, `(E⁺)*(Ker D⁺_{j−1})`,
  `(E⁻)*(Ker D⁻_{j−1})` and the harmonic part of `F*(H_{j−1})` (`harmonicDualF`), each of the
  dimension of its `(a, b)`; the first parts of Lemmas 4.1 and 4.2 are one statement, `S_{(AB)}` and
  `S_{(A'B')}` being both the symmetric arrays;
* Lemmas 5.1–5.3 are stated by dimension, `(k + 3)(k + 1)`, `(k + 3)(k + 1)`, `(k + 2)²`, with the
  harmonicity used in their proofs and, for Lemma 5.3, the description
  `Ker E⁺ ∩ Ker E⁻ ∩ Ker F = ∇(H_{k+1})`;
* the remark of §3.1 that `Ker D⁺ = ⨁_j Ker D⁺_j` is stated for symmetric polynomial fields.

Not stated: the introduction and conclusion (§§1, 7), which place the paper in the literature;
the realization of `ℂ_4 ≅ Mat₄(ℂ)`, of `Spin(4, ℂ) ≅ SL(2, ℂ) × SL(2, ℂ)` inside `ℂ_4⁺` and the
classification of the irreducible `Spin(4, ℂ)`-modules by `(a, b)` (background recalled from
Penrose–Rindler, the paper's [10]; the library proves the real form `Spin(4) ≅ Sp(1) × Sp(1)`,
`spinFourEquiv`); the Clebsch–Gordan formula and the irreducibility of the summands of Lemmas
4.1–4.3 and 5.1–5.3 (representation theory the paper cites; the dimensions are stated); the
definitions of §3.1 and Definition 3.2 (the library's definitions above); the invariance of the
Fischer product under the orthogonal group and its relation to the `L²` product on the sphere
(cited from the paper's [5], and used nowhere); the Schemes 1–6 and their captions, which
picture the decompositions; the remark after Theorem 6.1 on reading its decomposition in
Scheme 4.

The section *Errata* states, for the paper's errors that the library refutes, the printed form
and its failure, each proved by one declaration (`decisions.md` D25):

* (1) prints `s_B = −s^Aε_{AB}` for `s_B = s^Aε_{AB}` (`equation_1_printed`), and (3) prints
  `ε_{AB}ε^{BC} = δ_A^C` for `−δ_A^C` (`equation_3_printed`): the two signs agree with each other
  but not with (2) and the example `s^A = (s₁, −s₀)`;
* (7) prints `x_{AA'}x^{BA'} = ε_A{}^B|x|²` and `∇_{AA'}∇^{BA'} = ε_A{}^BΔ`, twice the correct
  `½δ_A^B|x|²`, `½δ_A^BΔ` (`equation_7_printed`, `equation_7_nabla_printed`), the factors `1/√2`
  of §2.2 giving `x_{AA'}x^{AA'} = |x|²`;
* the proof of Lemma 5.3 prints `Ker Δ ≃ (k + 2, k) ⊕ (k, k + 2) ⊕ (k, k) ⊕ (k + 1, k + 1)` in
  `P_k ⊗ S_{AA'}`, for the `(k + 1, k + 1) ⊕ (k + 1, k − 1) ⊕ (k − 1, k + 1) ⊕ (k − 1, k − 1)` of
  Lemma 4.3 (`lemma_5_3_proof_printed`, by dimension), and goes on with "the component `(k, k)`
  … with multiplicity 2" for `(k − 1, k − 1)`;
* Theorem 6.3 prints the summands `(E⁺)*(Ker D⁺_{k−2j−1})`, `(E⁻)*(Ker D⁻_{k−2j−1})`,
  `(E⁻)*∘(D⁺)*(K_{k−2j−2})`, `(E⁺)*∘(D⁻)*(K_{k−2j−2})`, `K = Ker E⁺ ∩ Ker E⁻ ∩ Ker F`, which miss
  `K_k` itself and the constants `|x|^{k−1}x_{AA'}`; at `k = 0` all of them vanish
  (`theorem_6_3_printed`).  The composites `(E^∓)*∘(D^±)*` do not compose as spinor maps; read as
  `(E^±)*∘(D^±)*` they coincide, both being `½(F*G* − |x|²)`
  (`dualEPlus_dualDPlus_eq_dualEMinus_dualDMinus`).  The decomposition holds with
  `⨁_j |x|^{2j}K_{k−2j}` and `⨁_j |x|^{2j}F*(H_{k−2j−1})` in place of the last two lines
  (`theorem_6_3`); the library also proves it with the harmonic part of `F*(H_{k−2j−1})`, all
  summands orthogonal (`fischerVector_decomposition`).

The paper also prints, in the proof of Lemma 5.1 (iii), `(k, k − 2)` for the `(k − 2, k)` of
Lemma 4.1, a misprint with no false statement behind it, not refuted.

This file is [BDeSKS18]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open MvPolynomial Module ClassicalAnalysis

namespace CliffordAnalysis.BDeSKS18

/-! ### §2.1: Spin(4)-modules -/

/-- **[BDeSKS18, (1)], p. 3**, the example: for `s_A = (s₀, s₁)`, `s^A = ε^{AB}s_B = (s₁, −s₀)`. -/
theorem equation_1 (s : Fin 2 → ℂ) : spinRaise s = ![s 1, -s 0] :=
  spinRaise_eq s

/-- **[BDeSKS18, (1)], p. 3**, as it holds: lowering inverts raising, `s_B = s^Aε_{AB}`. -/
theorem equation_1_lower (s : Fin 2 → ℂ) : spinLower (spinRaise s) = s :=
  spinLower_spinRaise s

/-- **[BDeSKS18, (3)], p. 3**: `ε_{AB}ε^{CB} = ε_A{}^C = δ_A^C`. -/
theorem equation_3 (A C : Fin 2) :
    ∑ B, spinEps A B * spinEps C B = if A = C then 1 else 0 :=
  sum_spinEps_mul_spinEps_right A C

/-- **[BDeSKS18, (3)], p. 3**: `ε^C{}_A = ε^{CB}ε_{BA} = −δ_A^C = −ε_A{}^C`. -/
theorem equation_3_mixed (C A : Fin 2) :
    ∑ B, spinEps C B * spinEps B A = -(if C = A then 1 else 0) :=
  sum_spinEps_mul_spinEps C A

/-- **[BDeSKS18, (4)], p. 3**: an antisymmetric `φ_{AB}` is `½φ_C{}^Cε_{AB}`. -/
theorem equation_4 {φ : Fin 2 → Fin 2 → ℂ} (hφ : ∀ A B, φ B A = -φ A B) (A B : Fin 2) :
    φ A B = (1 / 2 : ℂ) * (∑ C, ∑ D, spinEps C D * φ C D) * spinEps A B :=
  antisymm_eq_half_trace_smul_spinEps hφ A B

/-- **[BDeSKS18, §2.1], p. 3**: `φ_Aψ^A = −φ^Aψ_A`. -/
theorem section_2_1_contraction (φ ψ : Fin 2 → ℂ) :
    ∑ A, φ A * spinRaise ψ A = -∑ A, spinRaise φ A * ψ A :=
  sum_mul_spinRaise_eq_neg φ ψ

/-- **[BDeSKS18, §2.1], p. 3**: `ε_{AB}` is invariant: `g_A{}^Cg_B{}^Dε_{CD} = ε_{AB}` for
`g ∈ SL(2, ℂ)`. -/
theorem section_2_1_invariant (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1) (A B : Fin 2) :
    ∑ C, ∑ D, g A C * g B D * spinEps C D = spinEps A B :=
  spinEps_invariant g hg A B

/-- **[BDeSKS18, §2.1], p. 3**: `S_A` and `S^A` are isomorphic `SL(2, ℂ)`-modules by the
contraction with `ε`: `(gs)^B g_B{}^A = s^A`, `S^A` as row vectors acted on by `g⁻¹`. -/
theorem section_2_1_selfdual (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1) (s : Fin 2 → ℂ) :
    Matrix.vecMul (spinRaise (g.mulVec s)) g = spinRaise s :=
  spinRaise_mulVec g hg s

/-- **[BDeSKS18, (5)], p. 3**: `S_A ⊗ S_B ≃ S_{(AB)} ⊕ S_{[AB]}`. -/
theorem equation_5 : IsCompl spinSym spinAntisym :=
  isCompl_spinSym_spinAntisym

/-- **[BDeSKS18, (5)], p. 3**: `S_{[AB]} ≃ ℂ`, spanned by `ε_{AB}`. -/
theorem equation_5_trivial : spinAntisym = Submodule.span ℂ {spinEps} :=
  spinAntisym_eq_span

/-- **[BDeSKS18, (6)], p. 3**: `S ⊗ S = S_{(AB)} ⊕ S_{[AB]} ⊕ S_A{}^{B'} ⊕ S^{A'}{}_B ⊕
S^{(A'B')} ⊕ S^{[A'B']}`, `S = S_A ⊕ S^{A'}`. -/
theorem equation_6 : iSupIndep spinorSquareBlock ∧ ⨆ i, spinorSquareBlock i = ⊤ :=
  spinorSquareBlock_decomposition

/-! ### §2.2: vectors and spinors -/

/-- **[BDeSKS18, (7)], p. 4**, as it holds: `x_{AA'}x^{BA'} = ½δ_A^B|x|²`. -/
theorem equation_7 (A B : Fin 2) :
    ∑ A', spinX A A' * spinXUp B A' = C (if A = B then 1 / 2 else 0) * polyRadiusSq ℂ 4 :=
  sum_spinX_mul_spinXUp_contract A B

/-- **[BDeSKS18, (7)], p. 4**, as it holds: `∇_{AA'}∇^{BA'} = ½δ_A^BΔ`. -/
theorem equation_7_nabla (A B : Fin 2) (p : MvPolynomial (Fin 4) ℂ) :
    ∑ A', spinNabla A A' (spinNablaUp B A' p) =
      (if A = B then (1 / 2 : ℂ) else 0) • polyLaplacian ℂ 4 p :=
  sum_spinNabla_spinNablaUp_contract A B p

/-- **[BDeSKS18, §2.2], p. 4**: `|x|² = |v₀|² + ⋯ + |v₃|²` is `x_{AA'}x^{AA'}`. -/
theorem section_2_2_norm : ∑ A, ∑ A', spinX A A' * spinXUp A A' = polyRadiusSq ℂ 4 :=
  sum_spinX_mul_spinXUp

/-- **[BDeSKS18, §2.2], p. 4**: `Δ` is `∇_{AA'}∇^{AA'}`. -/
theorem section_2_2_laplacian (p : MvPolynomial (Fin 4) ℂ) :
    polyLaplacian ℂ 4 p = ∑ A, ∑ A', spinNabla A A' (spinNablaUp A A' p) :=
  polyLaplacian_eq_sum_spinNabla p

/-- **[BDeSKS18, §2.2], p. 4**: `Λ²(E_c) ≃ Λ²₊(E_c) ⊕ Λ²₋(E_c)`. -/
theorem section_2_2_splitting :
    selfDualForm ⊔ antiSelfDualForm = twoForm ∧ selfDualForm ⊓ antiSelfDualForm = ⊥ :=
  selfDualForm_sup_antiSelfDualForm

/-- **[BDeSKS18, §2.2], p. 4**: for `s_{AB} = s_{(AB)}`, `s_{AB}ε_{A'B'}` belongs to `Λ²₊(E_c)`. -/
theorem section_2_2_selfdual {φ : Fin 2 → Fin 2 → ℂ} (hφ : φ ∈ spinSym) :
    spinToTwoFormPlus φ ∈ selfDualForm :=
  spinToTwoFormPlus_mem_selfDualForm hφ

/-! ### §3: spin-1 fields and first order invariant operators -/

/-- **[BDeSKS18, §3.1], p. 5**: the kernel of the massless field operator `D⁺` is
`⨁_j Ker D⁺_j`. -/
theorem section_3_1_kernel :
    iSupIndep kerDPlus ∧ ⨆ j, kerDPlus j = symField ⊓ LinearMap.ker massDPlus :=
  kerDPlus_decomposition

/-- **[BDeSKS18, Lemma 3.1], p. 5**: `C^∞(ℝ⁴, S_{AA'}) ≃ E¹`, on values. -/
theorem lemma_3_1_one_forms : Function.Bijective spinToOneForm :=
  bijective_spinToOneForm

/-- **[BDeSKS18, Lemma 3.1], p. 5**: `C^∞(ℝ⁴, S_{AB}) ≃ E²₊`, on values. -/
theorem lemma_3_1_selfdual :
    Set.BijOn spinToTwoFormPlus (spinSym : Set (Fin 2 → Fin 2 → ℂ)) selfDualForm :=
  spinToTwoFormPlus_bijOn

/-- **[BDeSKS18, Lemma 3.1], p. 5**: `C^∞(ℝ⁴, S_{A'B'}) ≃ E²₋`, on values. -/
theorem lemma_3_1_antiselfdual :
    Set.BijOn spinToTwoFormMinus (spinSym : Set (Fin 2 → Fin 2 → ℂ)) antiSelfDualForm :=
  spinToTwoFormMinus_bijOn

/-- **[BDeSKS18, §3.2], p. 5**: `G` is the de Rham differential on functions. -/
theorem section_3_2_G (f : MvPolynomial (Fin 4) ℂ) :
    oneFormField (massG f) = fun a => pderiv a f :=
  oneFormField_massG f

/-- **[BDeSKS18, §3.2], p. 5**: `F` is the codifferential on 1-forms, `Fψ = ∑ₐ∂ₐαₐ = −d*α`. -/
theorem section_3_2_F (ψ : SpinField) : massF ψ = ∑ a, pderiv a (oneFormField ψ a) :=
  massF_eq_div ψ

/-- **[BDeSKS18, §3.2], p. 5**: `D⁺` is the codifferential on selfdual 2-forms,
`(D⁺φ)_b = ∑ₐ∂ₐω_{ab} = −(d*ω)_b`. -/
theorem section_3_2_DPlus {φ : SpinField} (hφ : φ ∈ symField) (b : Fin 4) :
    oneFormField (massDPlus φ) b = ∑ a, pderiv a (twoFormFieldPlus φ a b) :=
  oneFormField_massDPlus hφ b

/-- **[BDeSKS18, §3.2], p. 5**: `D⁻` is the codifferential on anti-selfdual 2-forms. -/
theorem section_3_2_DMinus {φ : SpinField} (hφ : φ ∈ symField) (b : Fin 4) :
    oneFormField (massDMinus φ) b = ∑ a, pderiv a (twoFormFieldMinus φ a b) :=
  oneFormField_massDMinus hφ b

/-- **[BDeSKS18, §3.2], p. 5**: `E^±` are the projections of the differential `d` of 1-forms to
`E²_±`: `∂ₐα_b − ∂_bαₐ = −(ω⁺_{ab} + ω⁻_{ab})`, `ω^±` the 2-forms of `E^±ψ`. -/
theorem section_3_2_E (ψ : SpinField) (a b : Fin 4) :
    pderiv a (oneFormField ψ b) - pderiv b (oneFormField ψ a) =
      -(twoFormFieldPlus (massEPlus ψ) a b + twoFormFieldMinus (massEMinus ψ) a b) :=
  exteriorDerivative_oneFormField ψ a b

/-- **[BDeSKS18, §3.3], p. 5**: `(x_ap(x), q(x)) = (p(x), ∂_aq(x))`. -/
theorem section_3_3_adjoint (a : Fin 4) (p q : MvPolynomial (Fin 4) ℂ) :
    bilinFischer (X a * p) q = bilinFischer p (pderiv a q) :=
  bilinFischer_X_mul a p q

/-- **[BDeSKS18, Lemma 3.3], p. 6**, first identity:
`(x^B{}_{A'}φ_{BA}, ψ_{AA'}) = (φ_{AB}, −[E⁺(ψ)]_{AB})`. -/
theorem lemma_3_3_EPlus {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    bilinField (massEPlusMul φ) ψ = bilinField φ (-massEPlus ψ) :=
  bilinField_massEPlusMul hφ ψ

/-- **[BDeSKS18, Lemma 3.3], p. 6**, second identity:
`(x_A{}^{B'}φ_{B'A'}, ψ_{AA'}) = (φ_{A'B'}, −[E⁻(ψ)]_{A'B'})`. -/
theorem lemma_3_3_EMinus {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    bilinField (massEMinusMul φ) ψ = bilinField φ (-massEMinus ψ) :=
  bilinField_massEMinusMul hφ ψ

/-- **[BDeSKS18, Lemma 3.3], p. 6**, third identity:
`(x^{A'}{}_{(B}φ_{A)A'}, ψ_{AB}) = (φ_{AA'}, −[D⁺(ψ)]_{AA'})`. -/
theorem lemma_3_3_DPlus (φ : SpinField) {ψ : SpinField} (hψ : ψ ∈ symField) :
    bilinField ((1 / 2 : ℂ) • massDPlusMulRaw φ) ψ = bilinField φ (-massDPlus ψ) :=
  bilinField_massDPlusMul φ hψ

/-- **[BDeSKS18, Lemma 3.3], p. 6**, fourth identity:
`(x^A{}_{(B'}φ_{A')A}, ψ_{A'B'}) = (φ_{AA'}, −[D⁻(ψ)]_{AA'})`. -/
theorem lemma_3_3_DMinus (φ : SpinField) {ψ : SpinField} (hψ : ψ ∈ symField) :
    bilinField ((1 / 2 : ℂ) • massDMinusMulRaw φ) ψ = bilinField φ (-massDMinus ψ) :=
  bilinField_massDMinusMul φ hψ

/-- **[BDeSKS18, Lemma 3.3], p. 6**, fifth identity: `(x_{AA'}φ, ψ_{AA'}) = (φ, [F(ψ)])`. -/
theorem lemma_3_3_F (f : MvPolynomial (Fin 4) ℂ) (ψ : SpinField) :
    bilinField (massFMul f) ψ = bilinFischer f (massF ψ) :=
  bilinField_massFMul f ψ

/-- **[BDeSKS18, Lemma 3.3], p. 6**, sixth identity:
`(x^{AA'}φ_{AA'}, ψ) = (φ_{AA'}, [G(ψ)]_{AA'})`. -/
theorem lemma_3_3_G (φ : SpinField) (g : MvPolynomial (Fin 4) ℂ) :
    bilinFischer (massGMul φ) g = bilinField φ (massG g) :=
  bilinFischer_massGMul φ g

/-! ### §4: polynomial spin-1 fields -/

/-- **[BDeSKS18, §4], p. 6**: `P_k = ⨁_{j=0}^{⌊k/2⌋} |x|^{2j}H_{k−2j}`. -/
theorem section_4_fischer (k : ℕ) :
    iSupIndep (layerPieceFin (LinearMap.mulLeft ℂ (polyRadiusSq ℂ 4))
        (fun m (_ : Fin 1) => harmonicSubmodule ℂ 4 m) k) ∧
      ⨆ i, layerPieceFin (LinearMap.mulLeft ℂ (polyRadiusSq ℂ 4))
        (fun m (_ : Fin 1) => harmonicSubmodule ℂ 4 m)
        k i = homogeneousSubmodule (Fin 4) ℂ k :=
  homogeneous_harmonic_decomposition_fin k

/-- **[BDeSKS18, §4], p. 6**: `H_j` corresponds to `(j, j)`: `dim H_j = (j + 1)²`. -/
theorem section_4_harmonic (j : ℕ) : finrank ℂ (harmonicSubmodule ℂ 4 j) = (j + 1) ^ 2 :=
  finrank_harmonicSubmodule_four j

/-- **[BDeSKS18, Lemma 4.1], p. 6**: `P_k ⊗ S_{(AB)} = ⨁_{j=0}^{⌊k/2⌋} |x|^{2j}H_{k−2j} ⊗ S_{(AB)}`. -/
theorem lemma_4_1 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k i = symHom k :=
  symHom_harmonic_decomposition_fin k

/-- **[BDeSKS18, Lemma 4.1], p. 6**: `H_0 ⊗ S_{(AB)} = (2, 0)`, `H_1 ⊗ S_{(AB)} = (3, 1) ⊕ (1, 1)`
and `H_j ⊗ S_{(AB)} = (j + 2, j) ⊕ (j, j) ⊕ (j − 2, j)` for `j ≥ 2`. -/
theorem lemma_4_1_pieces (j : ℕ) :
    iSupIndep (fischerBasePlus j) ∧ ⨆ t, fischerBasePlus j t = symHarm j ∧
      finrank ℂ (fischerBasePlus j 0) = (j + 3) * (j + 1) ∧
      finrank ℂ (fischerBasePlus j 1) = (if 1 ≤ j then (j + 1) ^ 2 else 0) ∧
      finrank ℂ (fischerBasePlus j 2) = (if 2 ≤ j then (j - 1) * (j + 1) else 0) :=
  symHarm_decomposition_plus j

/-- **[BDeSKS18, §4], p. 7**, the example: `H_2 ⊗ S_{(AB)} = (4, 2) ⊕ (2, 2) ⊕ (0, 2)` and
`H_0 ⊗ S_{(AB)} = (2, 0)`. -/
theorem section_4_example :
    finrank ℂ (fischerBasePlus 2 0) = 15 ∧ finrank ℂ (fischerBasePlus 2 1) = 9 ∧
      finrank ℂ (fischerBasePlus 2 2) = 3 ∧ finrank ℂ (symHarm 0) = 3 :=
  fischerBasePlus_example

/-- **[BDeSKS18, Lemma 4.2], p. 7**: `P_k ⊗ S_{(A'B')} = ⨁_{j=0}^{⌊k/2⌋} |x|^{2j}H_{k−2j} ⊗
S_{(A'B')}`. -/
theorem lemma_4_2 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k i = symHom k :=
  symHom_harmonic_decomposition_fin k

/-- **[BDeSKS18, Lemma 4.2], p. 7**: `H_0 ⊗ S_{(A'B')} = (0, 2)`, `H_1 ⊗ S_{(A'B')} = (1, 3) ⊕ (1, 1)`
and `H_j ⊗ S_{(A'B')} = (j, j + 2) ⊕ (j, j) ⊕ (j, j − 2)` for `j ≥ 2`. -/
theorem lemma_4_2_pieces (j : ℕ) :
    iSupIndep (fischerBaseMinus j) ∧ ⨆ t, fischerBaseMinus j t = symHarm j ∧
      finrank ℂ (fischerBaseMinus j 0) = (j + 3) * (j + 1) ∧
      finrank ℂ (fischerBaseMinus j 1) = (if 1 ≤ j then (j + 1) ^ 2 else 0) ∧
      finrank ℂ (fischerBaseMinus j 2) = (if 2 ≤ j then (j - 1) * (j + 1) else 0) :=
  symHarm_decomposition_minus j

/-- **[BDeSKS18, Lemma 4.3], p. 8**: `P_k ⊗ S_{AB'} = ⨁_{j=0}^{⌊k/2⌋} |x|^{2j}H_{k−2j} ⊗ S_{AB'}`. -/
theorem lemma_4_3 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => fieldHarm n) k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => fieldHarm n) k i = fieldHom k :=
  fieldHom_harmonic_decomposition_fin k

/-- **[BDeSKS18, Lemma 4.3], p. 8**: `H_0 ⊗ S_{AB'} = (1, 1)` and `H_j ⊗ S_{AB'} = (j + 1, j + 1) ⊕
(j + 1, j − 1) ⊕ (j − 1, j + 1) ⊕ (j − 1, j − 1)` for `j ≥ 1`. -/
theorem lemma_4_3_pieces (j : ℕ) :
    iSupIndep (fischerBaseVector j) ∧ ⨆ t, fischerBaseVector j t = fieldHarm j ∧
      finrank ℂ (fischerBaseVector j 0) = (j + 2) ^ 2 ∧
      finrank ℂ (fischerBaseVector j 1) = j * (j + 2) ∧
      finrank ℂ (fischerBaseVector j 2) = j * (j + 2) ∧
      finrank ℂ (fischerBaseVector j 3) = j ^ 2 :=
  fieldHarm_decomposition j

/-! ### §5: the kernels of the massless field operators -/

/-- **[BDeSKS18, Lemma 5.1], p. 9**: `Ker D⁺_k` is `(k + 2, k)`, of dimension `(k + 3)(k + 1)`;
by step (ii) of the proof it lies in `H_k ⊗ S_{(AB)}`. -/
theorem lemma_5_1 (k : ℕ) :
    finrank ℂ (kerDPlus k) = (k + 3) * (k + 1) ∧ kerDPlus k ≤ symHarm k :=
  kerDPlus_finrank_harmonic k

/-- **[BDeSKS18, Lemma 5.1], p. 9**, step (iii) of the proof: the kernel of `D⁺` is orthogonal to
the image of `(D⁺)*`, `(x^{A'}{}_{(B}ψ_{A)A'}, φ_{AB}) = 0` for `D⁺φ = 0`. -/
theorem lemma_5_1_orthogonal {k : ℕ} {φ : SpinField} (hφ : φ ∈ kerDPlus k) (ψ : SpinField) :
    bilinField ((1 / 2 : ℂ) • massDPlusMulRaw ψ) φ = 0 :=
  bilinField_massDPlusMul_kerDPlus hφ ψ

/-- **[BDeSKS18, Lemma 5.2], p. 10**: `Ker D⁻_k = (k, k + 2)`, of dimension `(k + 3)(k + 1)`. -/
theorem lemma_5_2 (k : ℕ) :
    finrank ℂ (kerDMinus k) = (k + 3) * (k + 1) ∧ kerDMinus k ≤ symHarm k :=
  kerDMinus_finrank_harmonic k

/-- **[BDeSKS18, Lemma 5.3], p. 10**: `Ker E⁺_k ∩ Ker E⁻_k ∩ Ker F_k = (k + 1, k + 1)`, of
dimension `(k + 2)²`; by step (ii) of the proof it lies in the kernel of `Δ`. -/
theorem lemma_5_3 (k : ℕ) :
    finrank ℂ (kerEEF k) = (k + 2) ^ 2 ∧ kerEEF k ≤ fieldHarm k ∧
      kerEEF k = (harmonicSubmodule ℂ 4 (k + 1)).map massG :=
  kerEEF_finrank_harmonic k

/-- **[BDeSKS18, Lemma 5.3], p. 10**, the end of the proof: on `S_{AA'}`, `(E⁺)*∘(D⁺)*` and
`F*∘G*` differ: `(E⁺)*(D⁺)*φ = ½(F*G*φ − |x|²φ)`. -/
theorem lemma_5_3_composite (ψ : SpinField) :
    dualEPlus (dualDPlus ψ) = (1 / 2 : ℂ) • (dualF (dualG ψ) - fieldRadiusSq ψ) :=
  dualEPlus_dualDPlus ψ

/-! ### §6: the Fischer decomposition -/

/-- **[BDeSKS18, Theorem 6.1], p. 14**, Fischer decomposition for selfdual massless fields of
spin 1: `P_k ⊗ S_{(AB)} = ⨁_j |x|^{2j}Ker D⁺_{k−2j} ⊕ ⨁_j |x|^{2j}(D⁺)*(Ker E⁺_{k−2j−1} ∩
Ker E⁻_{k−2j−1} ∩ Ker F_{k−2j−1}) ⊕ ⨁_j |x|^{2j}(D⁺)*∘(E⁻)*(Ker D⁻_{k−2j−2})`. -/
theorem theorem_6_1 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq fischerBasePlus k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq fischerBasePlus k i = symHom k :=
  fischerPlus_decomposition_fin k

/-- **[BDeSKS18, Theorem 6.2], p. 14**, Fischer decomposition for anti-selfdual massless fields
of spin 1: `P_k ⊗ S_{(A'B')} = ⨁_j |x|^{2j}Ker D⁻_{k−2j} ⊕ ⨁_j |x|^{2j}(D⁻)*(Ker E⁺_{k−2j−1} ∩
Ker E⁻_{k−2j−1} ∩ Ker F_{k−2j−1}) ⊕ ⨁_j |x|^{2j}(D⁻)*∘(E⁺)*(Ker D⁺_{k−2j−2})`. -/
theorem theorem_6_2 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq fischerBaseMinus k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq fischerBaseMinus k i = symHom k :=
  fischerMinus_decomposition_fin k

/-- **[BDeSKS18, Theorem 6.3], p. 14**, corrected: `P_k ⊗ S_{AA'} =
⨁_j |x|^{2j}(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_{k−2j} ⊕ ⨁_j |x|^{2j}(E⁺)*(Ker D⁺_{k−2j−1}) ⊕
⨁_j |x|^{2j}(E⁻)*(Ker D⁻_{k−2j−1}) ⊕ ⨁_j |x|^{2j}F*(H_{k−2j−1})`. -/
theorem theorem_6_3 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq fischerBaseVectorF k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq fischerBaseVectorF k i = fieldHom k :=
  fischerVectorF_decomposition k

/-! ### Errata: the printed forms that fail -/

/-- **[BDeSKS18, (1)], p. 3**, as printed: `s_B = −s^Aε_{AB}`; it fails at `s = (1, 0)`, where
`−s^Aε_{AB} = −s` (`equation_1_lower`). -/
theorem equation_1_printed :
    ∃ s : Fin 2 → ℂ, s ≠ fun B => -∑ A, spinRaise s A * spinEps A B :=
  exists_spinLower_ne_printed

/-- **[BDeSKS18, (3)], p. 3**, as printed: `ε_{AB}ε^{BC} = δ_A^C`; it fails at `A = C = 0`, where
the left side is `−1` (`equation_3_mixed`). -/
theorem equation_3_printed :
    ¬ ∀ A C : Fin 2, ∑ B, spinEps A B * spinEps B C = if A = C then 1 else 0 :=
  not_sum_spinEps_mul_spinEps_printed

/-- **[BDeSKS18, (7)], p. 4**, as printed: `x_{AA'}x^{BA'} = ε_A{}^B|x|²`, `ε_A{}^B = δ_A^B`; it
fails at `A = B = 0`, where the left side is `½|x|²` (`equation_7`). -/
theorem equation_7_printed : ∑ A', spinX 0 A' * spinXUp 0 A' ≠ polyRadiusSq ℂ 4 :=
  sum_spinX_mul_spinXUp_ne_printed

/-- **[BDeSKS18, (7)], p. 4**, as printed: `∇_{AA'}∇^{BA'} = ε_A{}^BΔ`; it fails at `A = B = 0` on
`v₀²` (`equation_7_nabla`). -/
theorem equation_7_nabla_printed :
    ∃ p : MvPolynomial (Fin 4) ℂ, ∑ A', spinNabla 0 A' (spinNablaUp 0 A' p) ≠ polyLaplacian ℂ 4 p :=
  exists_sum_spinNabla_spinNablaUp_ne_printed

/-- **[BDeSKS18, Lemma 5.3], p. 10**, the proof as printed: `Ker Δ ≃ (k + 2, k) ⊕ (k, k + 2) ⊕
(k, k) ⊕ (k + 1, k + 1)` in `P_k ⊗ S_{AA'}`; it fails in dimension at `k = 1`, where
`H_1 ⊗ S_{AA'}` has dimension `16` (`lemma_4_3_pieces`). -/
theorem lemma_5_3_proof_printed :
    finrank ℂ (fieldHarm 1) ≠ (1 + 3) * (1 + 1) + (1 + 1) * (1 + 3) + (1 + 1) ^ 2 + (1 + 2) ^ 2 :=
  finrank_fieldHarm_ne_printed

/-- **[BDeSKS18, Theorem 6.3], p. 14**, as printed: `P_k ⊗ S_{AA'} =
⨁_j |x|^{2j}(E⁺)*(Ker D⁺_{k−2j−1}) ⊕ ⨁_j |x|^{2j}(E⁻)*(Ker D⁻_{k−2j−1}) ⊕
⨁_j |x|^{2j}(E⁻)*∘(D⁺)*(K_{k−2j−2}) ⊕ ⨁_j |x|^{2j}(E⁺)*∘(D⁻)*(K_{k−2j−2})`,
`K = Ker E⁺ ∩ Ker E⁻ ∩ Ker F`; it fails at `k = 0`, where every summand vanishes
(`theorem_6_3`). -/
theorem theorem_6_3_printed :
    ⨆ i, layerPieceFin fieldRadiusSq fischerBaseVectorPrinted 0 i ≠ fieldHom 0 :=
  fischerVectorPrinted_iSup_ne

end CliffordAnalysis.BDeSKS18
