/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Spinor.MasslessSpinOneFischer
public import ClassicalAnalysis.Spinor.MasslessSpinOneForms

/-!
# The comparator challenge: [BDeSKS18]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2018MasslessSpinOne.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MvPolynomial Module ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSKS18

/-! ### §2.1: Spin(4)-modules -/

/-- **[BDeSKS18, (1)], p. 3**, the example: for `s_A = (s₀, s₁)`, `s^A = ε^{AB}s_B = (s₁, −s₀)`. -/
theorem equation_1 (s : Fin 2 → ℂ) : spinRaise s = ![s 1, -s 0] := sorry

/-- **[BDeSKS18, (1)], p. 3**, as it holds: lowering inverts raising, `s_B = s^Aε_{AB}`. -/
theorem equation_1_lower (s : Fin 2 → ℂ) : spinLower (spinRaise s) = s := sorry

/-- **[BDeSKS18, (3)], p. 3**: `ε_{AB}ε^{CB} = ε_A{}^C = δ_A^C`. -/
theorem equation_3 (A C : Fin 2) :
    ∑ B, spinEps A B * spinEps C B = if A = C then 1 else 0 := sorry

/-- **[BDeSKS18, (3)], p. 3**: `ε^C{}_A = ε^{CB}ε_{BA} = −δ_A^C = −ε_A{}^C`. -/
theorem equation_3_mixed (C A : Fin 2) :
    ∑ B, spinEps C B * spinEps B A = -(if C = A then 1 else 0) := sorry

/-- **[BDeSKS18, (4)], p. 3**: an antisymmetric `φ_{AB}` is `½φ_C{}^Cε_{AB}`. -/
theorem equation_4 {φ : Fin 2 → Fin 2 → ℂ} (hφ : ∀ A B, φ B A = -φ A B) (A B : Fin 2) :
    φ A B = (1 / 2 : ℂ) * (∑ C, ∑ D, spinEps C D * φ C D) * spinEps A B := sorry

/-- **[BDeSKS18, §2.1], p. 3**: `φ_Aψ^A = −φ^Aψ_A`. -/
theorem section_2_1_contraction (φ ψ : Fin 2 → ℂ) :
    ∑ A, φ A * spinRaise ψ A = -∑ A, spinRaise φ A * ψ A := sorry

/-- **[BDeSKS18, §2.1], p. 3**: `ε_{AB}` is invariant: `g_A{}^Cg_B{}^Dε_{CD} = ε_{AB}` for
`g ∈ SL(2, ℂ)`. -/
theorem section_2_1_invariant (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1) (A B : Fin 2) :
    ∑ C, ∑ D, g A C * g B D * spinEps C D = spinEps A B := sorry

/-- **[BDeSKS18, §2.1], p. 3**: `S_A` and `S^A` are isomorphic `SL(2, ℂ)`-modules by the
contraction with `ε`: `(gs)^B g_B{}^A = s^A`, `S^A` as row vectors acted on by `g⁻¹`. -/
theorem section_2_1_selfdual (g : Matrix (Fin 2) (Fin 2) ℂ) (hg : g.det = 1) (s : Fin 2 → ℂ) :
    Matrix.vecMul (spinRaise (g.mulVec s)) g = spinRaise s := sorry

/-- **[BDeSKS18, (5)], p. 3**: `S_A ⊗ S_B ≃ S_{(AB)} ⊕ S_{[AB]}`. -/
theorem equation_5 : IsCompl spinSym spinAntisym := sorry

/-- **[BDeSKS18, (5)], p. 3**: `S_{[AB]} ≃ ℂ`, spanned by `ε_{AB}`. -/
theorem equation_5_trivial : spinAntisym = Submodule.span ℂ {spinEps} := sorry

/-- **[BDeSKS18, (6)], p. 3**: `S ⊗ S = S_{(AB)} ⊕ S_{[AB]} ⊕ S_A{}^{B'} ⊕ S^{A'}{}_B ⊕
S^{(A'B')} ⊕ S^{[A'B']}`, `S = S_A ⊕ S^{A'}`. -/
theorem equation_6 : iSupIndep spinorSquareBlock ∧ ⨆ i, spinorSquareBlock i = ⊤ := sorry

/-! ### §2.2: vectors and spinors -/

/-- **[BDeSKS18, (7)], p. 4**, as it holds: `x_{AA'}x^{BA'} = ½δ_A^B|x|²`. -/
theorem equation_7 (A B : Fin 2) :
    ∑ A', spinX A A' * spinXUp B A' = C (if A = B then 1 / 2 else 0) * polyRadiusSq ℂ 4 := sorry

/-- **[BDeSKS18, (7)], p. 4**, as it holds: `∇_{AA'}∇^{BA'} = ½δ_A^BΔ`. -/
theorem equation_7_nabla (A B : Fin 2) (p : MvPolynomial (Fin 4) ℂ) :
    ∑ A', spinNabla A A' (spinNablaUp B A' p) =
      (if A = B then (1 / 2 : ℂ) else 0) • polyLaplacian ℂ 4 p := sorry

/-- **[BDeSKS18, §2.2], p. 4**: `|x|² = |v₀|² + ⋯ + |v₃|²` is `x_{AA'}x^{AA'}`. -/
theorem section_2_2_norm : ∑ A, ∑ A', spinX A A' * spinXUp A A' = polyRadiusSq ℂ 4 := sorry

/-- **[BDeSKS18, §2.2], p. 4**: `Δ` is `∇_{AA'}∇^{AA'}`. -/
theorem section_2_2_laplacian (p : MvPolynomial (Fin 4) ℂ) :
    polyLaplacian ℂ 4 p = ∑ A, ∑ A', spinNabla A A' (spinNablaUp A A' p) := sorry

/-- **[BDeSKS18, §2.2], p. 4**: `Λ²(E_c) ≃ Λ²₊(E_c) ⊕ Λ²₋(E_c)`. -/
theorem section_2_2_splitting :
    selfDualForm ⊔ antiSelfDualForm = twoForm ∧ selfDualForm ⊓ antiSelfDualForm = ⊥ := sorry

/-- **[BDeSKS18, §2.2], p. 4**: for `s_{AB} = s_{(AB)}`, `s_{AB}ε_{A'B'}` belongs to `Λ²₊(E_c)`. -/
theorem section_2_2_selfdual {φ : Fin 2 → Fin 2 → ℂ} (hφ : φ ∈ spinSym) :
    spinToTwoFormPlus φ ∈ selfDualForm := sorry

/-! ### §3: spin-1 fields and first order invariant operators -/

/-- **[BDeSKS18, §3.1], p. 5**: the kernel of the massless field operator `D⁺` is
`⨁_j Ker D⁺_j`. -/
theorem section_3_1_kernel :
    iSupIndep kerDPlus ∧ ⨆ j, kerDPlus j = symField ⊓ LinearMap.ker massDPlus := sorry

/-- **[BDeSKS18, Lemma 3.1], p. 5**: `C^∞(ℝ⁴, S_{AA'}) ≃ E¹`, on values. -/
theorem lemma_3_1_one_forms : Function.Bijective spinToOneForm := sorry

/-- **[BDeSKS18, Lemma 3.1], p. 5**: `C^∞(ℝ⁴, S_{AB}) ≃ E²₊`, on values. -/
theorem lemma_3_1_selfdual :
    Set.BijOn spinToTwoFormPlus (spinSym : Set (Fin 2 → Fin 2 → ℂ)) selfDualForm := sorry

/-- **[BDeSKS18, Lemma 3.1], p. 5**: `C^∞(ℝ⁴, S_{A'B'}) ≃ E²₋`, on values. -/
theorem lemma_3_1_antiselfdual :
    Set.BijOn spinToTwoFormMinus (spinSym : Set (Fin 2 → Fin 2 → ℂ)) antiSelfDualForm := sorry

/-- **[BDeSKS18, §3.2], p. 5**: `G` is the de Rham differential on functions. -/
theorem section_3_2_G (f : MvPolynomial (Fin 4) ℂ) :
    oneFormField (massG f) = fun a => pderiv a f := sorry

/-- **[BDeSKS18, §3.2], p. 5**: `F` is the codifferential on 1-forms, `Fψ = ∑ₐ∂ₐαₐ = −d*α`. -/
theorem section_3_2_F (ψ : SpinField) : massF ψ = ∑ a, pderiv a (oneFormField ψ a) := sorry

/-- **[BDeSKS18, §3.2], p. 5**: `D⁺` is the codifferential on selfdual 2-forms,
`(D⁺φ)_b = ∑ₐ∂ₐω_{ab} = −(d*ω)_b`. -/
theorem section_3_2_DPlus {φ : SpinField} (hφ : φ ∈ symField) (b : Fin 4) :
    oneFormField (massDPlus φ) b = ∑ a, pderiv a (twoFormFieldPlus φ a b) := sorry

/-- **[BDeSKS18, §3.2], p. 5**: `D⁻` is the codifferential on anti-selfdual 2-forms. -/
theorem section_3_2_DMinus {φ : SpinField} (hφ : φ ∈ symField) (b : Fin 4) :
    oneFormField (massDMinus φ) b = ∑ a, pderiv a (twoFormFieldMinus φ a b) := sorry

/-- **[BDeSKS18, §3.2], p. 5**: `E^±` are the projections of the differential `d` of 1-forms to
`E²_±`: `∂ₐα_b − ∂_bαₐ = −(ω⁺_{ab} + ω⁻_{ab})`, `ω^±` the 2-forms of `E^±ψ`. -/
theorem section_3_2_E (ψ : SpinField) (a b : Fin 4) :
    pderiv a (oneFormField ψ b) - pderiv b (oneFormField ψ a) =
      -(twoFormFieldPlus (massEPlus ψ) a b + twoFormFieldMinus (massEMinus ψ) a b) := sorry

/-- **[BDeSKS18, §3.3], p. 5**: `(x_ap(x), q(x)) = (p(x), ∂_aq(x))`. -/
theorem section_3_3_adjoint (a : Fin 4) (p q : MvPolynomial (Fin 4) ℂ) :
    bilinFischer (X a * p) q = bilinFischer p (pderiv a q) := sorry

/-- **[BDeSKS18, Lemma 3.3], p. 6**, first identity:
`(x^B{}_{A'}φ_{BA}, ψ_{AA'}) = (φ_{AB}, −[E⁺(ψ)]_{AB})`. -/
theorem lemma_3_3_EPlus {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    bilinField (massEPlusMul φ) ψ = bilinField φ (-massEPlus ψ) := sorry

/-- **[BDeSKS18, Lemma 3.3], p. 6**, second identity:
`(x_A{}^{B'}φ_{B'A'}, ψ_{AA'}) = (φ_{A'B'}, −[E⁻(ψ)]_{A'B'})`. -/
theorem lemma_3_3_EMinus {φ : SpinField} (hφ : φ ∈ symField) (ψ : SpinField) :
    bilinField (massEMinusMul φ) ψ = bilinField φ (-massEMinus ψ) := sorry

/-- **[BDeSKS18, Lemma 3.3], p. 6**, third identity:
`(x^{A'}{}_{(B}φ_{A)A'}, ψ_{AB}) = (φ_{AA'}, −[D⁺(ψ)]_{AA'})`. -/
theorem lemma_3_3_DPlus (φ : SpinField) {ψ : SpinField} (hψ : ψ ∈ symField) :
    bilinField ((1 / 2 : ℂ) • massDPlusMulRaw φ) ψ = bilinField φ (-massDPlus ψ) := sorry

/-- **[BDeSKS18, Lemma 3.3], p. 6**, fourth identity:
`(x^A{}_{(B'}φ_{A')A}, ψ_{A'B'}) = (φ_{AA'}, −[D⁻(ψ)]_{AA'})`. -/
theorem lemma_3_3_DMinus (φ : SpinField) {ψ : SpinField} (hψ : ψ ∈ symField) :
    bilinField ((1 / 2 : ℂ) • massDMinusMulRaw φ) ψ = bilinField φ (-massDMinus ψ) := sorry

/-- **[BDeSKS18, Lemma 3.3], p. 6**, fifth identity: `(x_{AA'}φ, ψ_{AA'}) = (φ, [F(ψ)])`. -/
theorem lemma_3_3_F (f : MvPolynomial (Fin 4) ℂ) (ψ : SpinField) :
    bilinField (massFMul f) ψ = bilinFischer f (massF ψ) := sorry

/-- **[BDeSKS18, Lemma 3.3], p. 6**, sixth identity:
`(x^{AA'}φ_{AA'}, ψ) = (φ_{AA'}, [G(ψ)]_{AA'})`. -/
theorem lemma_3_3_G (φ : SpinField) (g : MvPolynomial (Fin 4) ℂ) :
    bilinFischer (massGMul φ) g = bilinField φ (massG g) := sorry

/-! ### §4: polynomial spin-1 fields -/

/-- **[BDeSKS18, §4], p. 6**: `P_k = ⨁_{j=0}^{⌊k/2⌋} |x|^{2j}H_{k−2j}`. -/
theorem section_4_fischer (k : ℕ) :
    iSupIndep (layerPieceFin (LinearMap.mulLeft ℂ (polyRadiusSq ℂ 4))
        (fun m (_ : Fin 1) => harmonicSubmodule ℂ 4 m) k) ∧
      ⨆ i, layerPieceFin (LinearMap.mulLeft ℂ (polyRadiusSq ℂ 4))
        (fun m (_ : Fin 1) => harmonicSubmodule ℂ 4 m)
        k i = homogeneousSubmodule (Fin 4) ℂ k := sorry

/-- **[BDeSKS18, §4], p. 6**: `H_j` corresponds to `(j, j)`: `dim H_j = (j + 1)²`. -/
theorem section_4_harmonic (j : ℕ) : finrank ℂ (harmonicSubmodule ℂ 4 j) = (j + 1) ^ 2 := sorry

/-- **[BDeSKS18, Lemma 4.1], p. 6**: `P_k ⊗ S_{(AB)} = ⨁_{j=0}^{⌊k/2⌋} |x|^{2j}H_{k−2j} ⊗ S_{(AB)}`. -/
theorem lemma_4_1 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k i = symHom k := sorry

/-- **[BDeSKS18, Lemma 4.1], p. 6**: `H_0 ⊗ S_{(AB)} = (2, 0)`, `H_1 ⊗ S_{(AB)} = (3, 1) ⊕ (1, 1)`
and `H_j ⊗ S_{(AB)} = (j + 2, j) ⊕ (j, j) ⊕ (j − 2, j)` for `j ≥ 2`. -/
theorem lemma_4_1_pieces (j : ℕ) :
    iSupIndep (fischerBasePlus j) ∧ ⨆ t, fischerBasePlus j t = symHarm j ∧
      finrank ℂ (fischerBasePlus j 0) = (j + 3) * (j + 1) ∧
      finrank ℂ (fischerBasePlus j 1) = (if 1 ≤ j then (j + 1) ^ 2 else 0) ∧
      finrank ℂ (fischerBasePlus j 2) = (if 2 ≤ j then (j - 1) * (j + 1) else 0) := sorry

/-- **[BDeSKS18, §4], p. 7**, the example: `H_2 ⊗ S_{(AB)} = (4, 2) ⊕ (2, 2) ⊕ (0, 2)` and
`H_0 ⊗ S_{(AB)} = (2, 0)`. -/
theorem section_4_example :
    finrank ℂ (fischerBasePlus 2 0) = 15 ∧ finrank ℂ (fischerBasePlus 2 1) = 9 ∧
      finrank ℂ (fischerBasePlus 2 2) = 3 ∧ finrank ℂ (symHarm 0) = 3 := sorry

/-- **[BDeSKS18, Lemma 4.2], p. 7**: `P_k ⊗ S_{(A'B')} = ⨁_{j=0}^{⌊k/2⌋} |x|^{2j}H_{k−2j} ⊗
S_{(A'B')}`. -/
theorem lemma_4_2 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => symHarm n) k i = symHom k := sorry

/-- **[BDeSKS18, Lemma 4.2], p. 7**: `H_0 ⊗ S_{(A'B')} = (0, 2)`, `H_1 ⊗ S_{(A'B')} = (1, 3) ⊕ (1, 1)`
and `H_j ⊗ S_{(A'B')} = (j, j + 2) ⊕ (j, j) ⊕ (j, j − 2)` for `j ≥ 2`. -/
theorem lemma_4_2_pieces (j : ℕ) :
    iSupIndep (fischerBaseMinus j) ∧ ⨆ t, fischerBaseMinus j t = symHarm j ∧
      finrank ℂ (fischerBaseMinus j 0) = (j + 3) * (j + 1) ∧
      finrank ℂ (fischerBaseMinus j 1) = (if 1 ≤ j then (j + 1) ^ 2 else 0) ∧
      finrank ℂ (fischerBaseMinus j 2) = (if 2 ≤ j then (j - 1) * (j + 1) else 0) := sorry

/-- **[BDeSKS18, Lemma 4.3], p. 8**: `P_k ⊗ S_{AB'} = ⨁_{j=0}^{⌊k/2⌋} |x|^{2j}H_{k−2j} ⊗ S_{AB'}`. -/
theorem lemma_4_3 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => fieldHarm n) k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq (fun n (_ : Fin 1) => fieldHarm n) k i = fieldHom k := sorry

/-- **[BDeSKS18, Lemma 4.3], p. 8**: `H_0 ⊗ S_{AB'} = (1, 1)` and `H_j ⊗ S_{AB'} = (j + 1, j + 1) ⊕
(j + 1, j − 1) ⊕ (j − 1, j + 1) ⊕ (j − 1, j − 1)` for `j ≥ 1`. -/
theorem lemma_4_3_pieces (j : ℕ) :
    iSupIndep (fischerBaseVector j) ∧ ⨆ t, fischerBaseVector j t = fieldHarm j ∧
      finrank ℂ (fischerBaseVector j 0) = (j + 2) ^ 2 ∧
      finrank ℂ (fischerBaseVector j 1) = j * (j + 2) ∧
      finrank ℂ (fischerBaseVector j 2) = j * (j + 2) ∧
      finrank ℂ (fischerBaseVector j 3) = j ^ 2 := sorry

/-! ### §5: the kernels of the massless field operators -/

/-- **[BDeSKS18, Lemma 5.1], p. 9**: `Ker D⁺_k` is `(k + 2, k)`, of dimension `(k + 3)(k + 1)`;
by step (ii) of the proof it lies in `H_k ⊗ S_{(AB)}`. -/
theorem lemma_5_1 (k : ℕ) :
    finrank ℂ (kerDPlus k) = (k + 3) * (k + 1) ∧ kerDPlus k ≤ symHarm k := sorry

/-- **[BDeSKS18, Lemma 5.1], p. 9**, step (iii) of the proof: the kernel of `D⁺` is orthogonal to
the image of `(D⁺)*`, `(x^{A'}{}_{(B}ψ_{A)A'}, φ_{AB}) = 0` for `D⁺φ = 0`. -/
theorem lemma_5_1_orthogonal {k : ℕ} {φ : SpinField} (hφ : φ ∈ kerDPlus k) (ψ : SpinField) :
    bilinField ((1 / 2 : ℂ) • massDPlusMulRaw ψ) φ = 0 := sorry

/-- **[BDeSKS18, Lemma 5.2], p. 10**: `Ker D⁻_k = (k, k + 2)`, of dimension `(k + 3)(k + 1)`. -/
theorem lemma_5_2 (k : ℕ) :
    finrank ℂ (kerDMinus k) = (k + 3) * (k + 1) ∧ kerDMinus k ≤ symHarm k := sorry

/-- **[BDeSKS18, Lemma 5.3], p. 10**: `Ker E⁺_k ∩ Ker E⁻_k ∩ Ker F_k = (k + 1, k + 1)`, of
dimension `(k + 2)²`; by step (ii) of the proof it lies in the kernel of `Δ`. -/
theorem lemma_5_3 (k : ℕ) :
    finrank ℂ (kerEEF k) = (k + 2) ^ 2 ∧ kerEEF k ≤ fieldHarm k ∧
      kerEEF k = (harmonicSubmodule ℂ 4 (k + 1)).map massG := sorry

/-- **[BDeSKS18, Lemma 5.3], p. 10**, the end of the proof: on `S_{AA'}`, `(E⁺)*∘(D⁺)*` and
`F*∘G*` differ: `(E⁺)*(D⁺)*φ = ½(F*G*φ − |x|²φ)`. -/
theorem lemma_5_3_composite (ψ : SpinField) :
    dualEPlus (dualDPlus ψ) = (1 / 2 : ℂ) • (dualF (dualG ψ) - fieldRadiusSq ψ) := sorry

/-! ### §6: the Fischer decomposition -/

/-- **[BDeSKS18, Theorem 6.1], p. 14**, Fischer decomposition for selfdual massless fields of
spin 1: `P_k ⊗ S_{(AB)} = ⨁_j |x|^{2j}Ker D⁺_{k−2j} ⊕ ⨁_j |x|^{2j}(D⁺)*(Ker E⁺_{k−2j−1} ∩
Ker E⁻_{k−2j−1} ∩ Ker F_{k−2j−1}) ⊕ ⨁_j |x|^{2j}(D⁺)*∘(E⁻)*(Ker D⁻_{k−2j−2})`. -/
theorem theorem_6_1 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq fischerBasePlus k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq fischerBasePlus k i = symHom k := sorry

/-- **[BDeSKS18, Theorem 6.2], p. 14**, Fischer decomposition for anti-selfdual massless fields
of spin 1: `P_k ⊗ S_{(A'B')} = ⨁_j |x|^{2j}Ker D⁻_{k−2j} ⊕ ⨁_j |x|^{2j}(D⁻)*(Ker E⁺_{k−2j−1} ∩
Ker E⁻_{k−2j−1} ∩ Ker F_{k−2j−1}) ⊕ ⨁_j |x|^{2j}(D⁻)*∘(E⁺)*(Ker D⁺_{k−2j−2})`. -/
theorem theorem_6_2 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq fischerBaseMinus k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq fischerBaseMinus k i = symHom k := sorry

/-- **[BDeSKS18, Theorem 6.3], p. 14**, corrected: `P_k ⊗ S_{AA'} =
⨁_j |x|^{2j}(Ker E⁺ ∩ Ker E⁻ ∩ Ker F)_{k−2j} ⊕ ⨁_j |x|^{2j}(E⁺)*(Ker D⁺_{k−2j−1}) ⊕
⨁_j |x|^{2j}(E⁻)*(Ker D⁻_{k−2j−1}) ⊕ ⨁_j |x|^{2j}F*(H_{k−2j−1})`. -/
theorem theorem_6_3 (k : ℕ) :
    iSupIndep (layerPieceFin fieldRadiusSq fischerBaseVectorF k) ∧
      ⨆ i, layerPieceFin fieldRadiusSq fischerBaseVectorF k i = fieldHom k := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[BDeSKS18, (1)], p. 3**, as printed: `s_B = −s^Aε_{AB}`; it fails at `s = (1, 0)`, where
`−s^Aε_{AB} = −s` (`equation_1_lower`). -/
theorem equation_1_printed :
    ∃ s : Fin 2 → ℂ, s ≠ fun B => -∑ A, spinRaise s A * spinEps A B := sorry

/-- **[BDeSKS18, (3)], p. 3**, as printed: `ε_{AB}ε^{BC} = δ_A^C`; it fails at `A = C = 0`, where
the left side is `−1` (`equation_3_mixed`). -/
theorem equation_3_printed :
    ¬ ∀ A C : Fin 2, ∑ B, spinEps A B * spinEps B C = if A = C then 1 else 0 := sorry

/-- **[BDeSKS18, (7)], p. 4**, as printed: `x_{AA'}x^{BA'} = ε_A{}^B|x|²`, `ε_A{}^B = δ_A^B`; it
fails at `A = B = 0`, where the left side is `½|x|²` (`equation_7`). -/
theorem equation_7_printed : ∑ A', spinX 0 A' * spinXUp 0 A' ≠ polyRadiusSq ℂ 4 := sorry

/-- **[BDeSKS18, (7)], p. 4**, as printed: `∇_{AA'}∇^{BA'} = ε_A{}^BΔ`; it fails at `A = B = 0` on
`v₀²` (`equation_7_nabla`). -/
theorem equation_7_nabla_printed :
    ∃ p : MvPolynomial (Fin 4) ℂ, ∑ A', spinNabla 0 A' (spinNablaUp 0 A' p) ≠ polyLaplacian ℂ 4 p := sorry

/-- **[BDeSKS18, Lemma 5.3], p. 10**, the proof as printed: `Ker Δ ≃ (k + 2, k) ⊕ (k, k + 2) ⊕
(k, k) ⊕ (k + 1, k + 1)` in `P_k ⊗ S_{AA'}`; it fails in dimension at `k = 1`, where
`H_1 ⊗ S_{AA'}` has dimension `16` (`lemma_4_3_pieces`). -/
theorem lemma_5_3_proof_printed :
    finrank ℂ (fieldHarm 1) ≠ (1 + 3) * (1 + 1) + (1 + 1) * (1 + 3) + (1 + 1) ^ 2 + (1 + 2) ^ 2 := sorry

/-- **[BDeSKS18, Theorem 6.3], p. 14**, as printed: `P_k ⊗ S_{AA'} =
⨁_j |x|^{2j}(E⁺)*(Ker D⁺_{k−2j−1}) ⊕ ⨁_j |x|^{2j}(E⁻)*(Ker D⁻_{k−2j−1}) ⊕
⨁_j |x|^{2j}(E⁻)*∘(D⁺)*(K_{k−2j−2}) ⊕ ⨁_j |x|^{2j}(E⁺)*∘(D⁻)*(K_{k−2j−2})`,
`K = Ker E⁺ ∩ Ker E⁻ ∩ Ker F`; it fails at `k = 0`, where every summand vanishes
(`theorem_6_3`). -/
theorem theorem_6_3_printed :
    ⨆ i, layerPieceFin fieldRadiusSq fischerBaseVectorPrinted 0 i ≠ fieldHom 0 := sorry

end CliffordAnalysis.Comparator.BDeSKS18
