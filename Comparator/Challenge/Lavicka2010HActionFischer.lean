/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.HodgeInframonogenic

/-!
# The comparator challenge: [Lav10]

Generated from `CliffordAnalysis/Literature/Lavicka2010HActionFischer.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Finset

open CliffordAnalysis ClassicalAnalysis TensorProduct

namespace CliffordAnalysis.Comparator.Lav10

open CliffordAnalysis ClassicalAnalysis TensorProduct

variable {m : ℕ}

/-! ### §2 -/

/-- **[Lav10, (2)], p. 3**, degree by degree: `P_k(S) = ⨁_{p ≤ k} x^p M_{k−p}(S)` for a spinor
space `S = ℂ_m I`, `m ≥ 1`. -/
theorem equation_2 (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} (hI : I * I = I) (d : ℕ) :
    iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d := sorry

/-- **[Lav10, (3)], p. 3**, degree by degree: `P_k = ⨁_{p ≤ k/2} |x|^{2p} Ker_{k−2p} Δ`, `m ≥ 1`. -/
theorem equation_3 (hm : 0 < m) (d : ℕ) :
    iSupIndep (radialHarmonicPiece m d) ∧
      ⨆ j, radialHarmonicPiece m d j = MvPolynomial.homogeneousSubmodule (Fin m) ℝ d := sorry

/-- **[Lav10, (4)], p. 3**: `(Ker_k Δ) ⊗ S = M_k(S) ⊕ x M_{k−1}(S)`, `k ≥ 1`, `m ≥ 1`. -/
theorem equation_4 (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} (hI : I * I = I) (k : ℕ) :
    spinorHarmonicSubmodule I (k + 1) =
        spinorMonogenicSubmodule I (k + 1) ⊔ spinorMonogenicPositionSubmodule I k ∧
      Disjoint (spinorMonogenicSubmodule I (k + 1)) (spinorMonogenicPositionSubmodule I k) := sorry

/-- **[Lav10, §2], p. 3**: for a vector `u` and an `s`-vector `v`, `uv = u • v + u ∧ v` with
`u • v = ½(uv − (−1)^s vu)` and `u ∧ v = ½(uv + (−1)^s vu)`. -/
theorem section_2_inner_outer (u : Fin m → ℝ) {s : ℕ} {v : EuclideanCliffordAlgebra m}
    (hv : v ∈ euclideanGrade m s) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) u * v = vectorInner u v + vectorOuter u v ∧
      vectorInner u v = (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) u * v) +
        (-(2⁻¹ : ℝ) * (-1) ^ s) • (v * CliffordAlgebra.ι (euclideanQuadraticForm m) u) ∧
      vectorOuter u v = (2⁻¹ : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm m) u * v) +
        ((2⁻¹ : ℝ) * (-1) ^ s) • (v * CliffordAlgebra.ι (euclideanQuadraticForm m) u) := sorry

/-- **[Lav10, §2], p. 4**: `x = x ∧ + x •` and `∂ = ∂^+ + ∂^−`. -/
theorem section_2_splitting (P : CliffordPolynomial m) :
    polynomialPosition P = positionOuterOn univ P + positionInnerOn univ P ∧
      polynomialDirac P = diracOuterOn univ P + diracInnerOn univ P := sorry

/-- **[Lav10, §2], p. 4**: under the `H`-action `∂` and `x` are invariant, and so are `∂^+`, `∂^−`,
`x ∧`, `x •`. -/
theorem section_2_invariant (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : CliffordPolynomial m) :
    polynomialDirac (formOrthogonalAction A P) = formOrthogonalAction A (polynomialDirac P) ∧
      polynomialPosition (formOrthogonalAction A P) =
        formOrthogonalAction A (polynomialPosition P) ∧
      diracOuterOn univ (formOrthogonalAction A P) =
        formOrthogonalAction A (diracOuterOn univ P) ∧
      diracInnerOn univ (formOrthogonalAction A P) =
        formOrthogonalAction A (diracInnerOn univ P) ∧
      positionOuterOn univ (formOrthogonalAction A P) =
        formOrthogonalAction A (positionOuterOn univ P) ∧
      positionInnerOn univ (formOrthogonalAction A P) =
        formOrthogonalAction A (positionInnerOn univ P) := sorry

/-- **[Lav10, (6)], p. 4**: `H^s_k` is the space of `k`-homogeneous `s`-vector valued solutions of
the Hodge–de Rham system `∂^+P = 0`, `∂^−P = 0`. -/
theorem equation_6 {s k : ℕ} {P : CliffordPolynomial m} :
    P ∈ hodgeDeRhamSubmodule m s k ↔
      P ∈ formPolynomials m s k ∧ diracOuterOn univ P = 0 ∧ diracInnerOn univ P = 0 := sorry

/-- **[Lav10, p. 4]**: `(∂^+)² = 0`, `(∂^−)² = 0`, `x ∧ x ∧ = 0`, `x • x • = 0`. -/
theorem section_2_nilpotent :
    diracOuterOn (univ : Finset (Fin m)) * diracOuterOn univ = 0 ∧
      diracInnerOn (univ : Finset (Fin m)) * diracInnerOn univ = 0 ∧
      positionOuterOn (univ : Finset (Fin m)) * positionOuterOn univ = 0 ∧
      positionInnerOn (univ : Finset (Fin m)) * positionInnerOn univ = 0 := sorry

/-- **[Lav10, (7)], p. 4**: since `x² = (x*)² = 0`, the products of the letters span the
alternating words `Ω = {1, x, x*, xx*, x*x, …}` (`x = −(x ∧)`, `x* = −(x •)`). -/
theorem equation_7 :
    Subalgebra.toSubmodule (Algebra.adjoin ℝ {hodgeX m, hodgeXStar m}) =
      Submodule.span ℝ (Set.range (hodgeOmega m)) := sorry

/-- **[Lav10, Theorem 1, (8)], p. 4**: `P* = ⨁_{s=0}^m ⨁_k ⨁_{w ∈ Ω} w H^s_k`, `m ≥ 1`. -/
theorem theorem_1 (hm : 0 < m) :
    iSupIndep (hodgeOmegaPieceFin m) ∧ ⨆ i, hodgeOmegaPieceFin m i = ⊤ := sorry

/-- **[Lav10, Remark 1 (i)], p. 5**: for `0 ≤ s ≤ m`, `H^s_k = 0` just for `s ∈ {0, m}` and
`k ≥ 1`; `H^0_0 = ℝ`, `H^m_0 = ℝ e₁ ⋯ e_m`, `m ≥ 1`. -/
theorem remark_1_i (hm : 1 ≤ m) {s k : ℕ} (hs : s ≤ m) {P : CliffordPolynomial m} :
    (hodgeDeRhamSubmodule m s k = ⊥ ↔ (s = 0 ∨ s = m) ∧ 1 ≤ k) ∧
      (P ∈ hodgeDeRhamSubmodule m 0 0 ↔ ∃ r : ℝ, P = r • CliffordPolynomial.ofClifford 1) ∧
      (P ∈ hodgeDeRhamSubmodule m m 0 ↔
        ∃ r : ℝ, P = r • CliffordPolynomial.ofClifford (euclideanPseudoscalar m)) := sorry

/-- **[Lav10, Remark 1 (i)], p. 5**: the nontrivial `H^s_k` are irreducible, `m ≥ 1`. -/
theorem remark_1_i_irreducible (hm : 1 ≤ m) {s k : ℕ} {V : Submodule ℝ (CliffordPolynomial m)}
    (hV : V ≤ hodgeDeRhamSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule m s k := sorry

/-- **[Lav10, Remark 1 (i)], p. 5**: the nontrivial `H^s_k` are mutually inequivalent, `m ≥ 1`. -/
theorem remark_1_i_inequivalent (hm : 1 ≤ m) {s k s' k' : ℕ}
    (hne : hodgeDeRhamSubmodule m s k ≠ ⊥) (hne' : hodgeDeRhamSubmodule m s' k' ≠ ⊥)
    (e : hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m s' k')
    (he : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (e P)) :
    s = s' ∧ k = k' := sorry

/-- **[Lav10, Remark 1 (ii)], p. 5**: `w H^s_k = 0` if `s = 0` and the first letter of `w` is
`x •`, or `s = m` and it is `x ∧`; otherwise `w H^s_k ≃ H^s_k`, `m ≥ 1`. -/
theorem remark_1_ii (hm : 0 < m) {s k : ℕ} (w : HodgeWord) :
    (w.StartsInner → hodgeOmegaPiece m ((0, k), w) = ⊥) ∧
      (w.StartsOuter → hodgeOmegaPiece m ((m, k), w) = ⊥) ∧
      ((s = 0 → ¬w.StartsInner) → (s = m → ¬w.StartsOuter) →
        IsHodgeDeRhamCopy m s k (hodgeOmegaPiece m ((s, k), w))) := sorry

/-- **[Lav10, (9)], p. 5**: `P* = ⨁_{s=0}^m ⨁_k ⨁_p |x|^{2p} Ker^s_k Δ`, `m ≥ 1`. -/
theorem equation_9 (hm : 0 < m) :
    iSupIndep (harmonicFormRadialPiece m) ∧ ⨆ c, harmonicFormRadialPiece m c = ⊤ := sorry

/-- **[Lav10, p. 5]**: `Δ = −(∂^+∂^− + ∂^−∂^+)` and `|x|² = −(x ∧ x • + x • x ∧)`. -/
theorem section_2_laplace (P : CliffordPolynomial m) :
    diracOuterOn univ (diracInnerOn univ P) + diracInnerOn univ (diracOuterOn univ P) =
        -polynomialLaplacian P ∧
      polynomialRadiusSq P = -(positionOuterOn univ (positionInnerOn univ P) +
        positionInnerOn univ (positionOuterOn univ P)) := sorry

/-- **[Lav10, Theorem 2], p. 5**, after Homma: `Ker^s_k Δ = H^s_k ⊕ x ∧ H^{s−1}_{k−1} ⊕
x • H^{s+1}_{k−1} ⊕ W^s_k`, `W^s_k = ((k − 2 + m − s) x ∧ x • − (k − 2 + s) x • x ∧) H^s_{k−2}`
(`hodgeWMap`) for `1 ≤ s ≤ m − 1`, `k ≥ 2`, and `0` otherwise. -/
theorem theorem_2 (s k : ℕ) :
    (iSupIndep (hodgePieces m s k) ∧ ⨆ i, hodgePieces m s k i = harmonicFormSubmodule m s k) ∧
      (2 ≤ k → hodgeWSubmodule m s k =
        (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeWMap m s (k - 2))) ∧
      (s = 0 ∨ s = m → hodgeWSubmodule m s k = ⊥) ∧ (k < 2 → hodgeWSubmodule m s k = ⊥) := sorry

/-- **[Lav10, Theorem 2], p. 5**: the pieces are irreducible and inequivalent, `m ≥ 1`. -/
theorem theorem_2_irreducible_inequivalent (hm : 1 ≤ m) (s k : ℕ) :
    (∀ i, IsFormIrreducible (hodgePieces m s k i)) ∧ FormPairwiseInequivalent (hodgePieces m s k) := sorry

/-! ### §3 -/

/-- **[Lav10, §3], p. 5**: an invariant subspace `V` of `Cl_{0,m}` is `Cl^S_{0,m} = ⨁_{s ∈ S} Cl^s`
for some `S ⊆ {0, …, m}`, `m ≥ 1`. -/
theorem section_3_invariant (hm : 1 ≤ m) {V : Submodule ℝ (EuclideanCliffordAlgebra m)}
    (hV : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ a ∈ V, cliffordOrthogonalAut A a ∈ V) :
    ∃ S ⊆ range (m + 1), V = ⨆ s ∈ S, euclideanGrade m s := sorry

/-- **[Lav10, p. 6]**: `H = M ∩ M̃`: `∂^+P = 0 = ∂^−P` exactly when `∂P = 0 = P∂`. -/
theorem section_3_two_sided (P : CliffordPolynomial m) :
    diracOuterOn univ P = 0 ∧ diracInnerOn univ P = 0 ↔
      polynomialDirac P = 0 ∧ polynomialRightDirac P = 0 := sorry

/-- **[Lav10, p. 6]**: `P∂ = (−1)^s ∂̃P` for `P ∈ P^s_k`, `M̃ = {P : ∂̃P = 0}` and
`H_k = ⨁_{s=0}^m H^s_k`. -/
theorem section_3_right {s k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ formPolynomials m s k) :
    polynomialRightDirac P = ((-1 : ℝ) ^ s) • modifiedDirac m P ∧
      (polynomialRightDirac P = 0 ↔ modifiedDirac m P = 0) ∧
      hodgeTwoSidedSubmodule m k = ⨆ s ∈ range (m + 1), hodgeDeRhamSubmodule m s k ∧
      iSupIndep fun s : ℕ => hodgeDeRhamSubmodule m s k := sorry

/-- **[Lav10, Example 1], p. 6**: `M^{{s}}_k = M̃^{{s}}_k = H^s_k`. -/
theorem example_1 (s k : ℕ) :
    monogenicGradeSet m {s} k = hodgeDeRhamSubmodule m s k ∧
      rightMonogenicGradeSet m {s} k = hodgeDeRhamSubmodule m s k := sorry

/-- **[Lav10, Example 2], p. 6**: `M^{{0,…,m}}_k = M_k`. -/
theorem example_2 (k : ℕ) :
    monogenicGradeSet m (range (m + 1)) k = homogeneousMonogenicSubmodule m k := sorry

/-- **[Lav10, Theorem 3], p. 6**: `M_k = (⨁_{s=0}^m H^s_k) ⊕
(⨁_{s=1}^{m−1} ((k − 1 + m − s) x • − (k − 1 + s) x ∧) H^s_{k−1})`, `k ≥ 1`, `m ≥ 1`. -/
theorem theorem_3 (hm : 0 < m) (k : ℕ) :
    homogeneousMonogenicSubmodule m (k + 1) =
        (⨆ s ∈ range (m + 1), hodgeDeRhamSubmodule m s (k + 1)) ⊔
          ⨆ s ∈ Icc 1 (m - 1), (hodgeDeRhamSubmodule m s k).map (lavMMap m s k) ∧
      iSupIndep (Sum.elim (fun s : range (m + 1) => hodgeDeRhamSubmodule m s (k + 1))
        fun s : Icc 1 (m - 1) => (hodgeDeRhamSubmodule m s k).map (lavMMap m s k)) := sorry

/-- **[Lav10, Theorem 3], p. 6**: the pieces `H^s_k` and `M_{s,k}` (`= ((k − 1 + m − s) x • −
(k − 1 + s) x ∧) H^s_{k−1}`, `map_lavMMap_hodgeDeRham`) are irreducible and inequivalent,
`m ≥ 1`. -/
theorem theorem_3_irreducible_inequivalent (hm : 1 ≤ m) (k : ℕ) :
    (∀ i, IsFormIrreducible (hodgeMonogenicPiece m k i)) ∧
      FormPairwiseInequivalent (hodgeMonogenicPiece m k) := sorry

/-- **[Lav10, (10)], p. 7**: `EP = kP`, `∂^+⌋P = sP`, `∂^−⌉P = (m − s)P` for `P ∈ P^s_k`. -/
theorem equation_10 {s k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ formPolynomials m s k) :
    eulerOn univ P = (k : ℝ) • P ∧ skewEuler m P = (s : ℝ) • P ∧
      skewEulerDual m P = ((m : ℝ) - s) • P := sorry

/-- **[Lav10, (11)], p. 7**: `M_k = H_k ⊕ X H_{k−1}`, `X = x ∧ A − x • B`, `k ≥ 1`, `m ≥ 1`;
`X H^0_{k−1} = 0 = X H^m_{k−1}`. -/
theorem equation_11 (hm : 0 < m) (k : ℕ) :
    (homogeneousMonogenicSubmodule m (k + 1) =
        hodgeTwoSidedSubmodule m (k + 1) ⊔ (hodgeTwoSidedSubmodule m k).map (hodgeLavX m) ∧
      Disjoint (hodgeTwoSidedSubmodule m (k + 1))
        ((hodgeTwoSidedSubmodule m k).map (hodgeLavX m))) ∧
    (hodgeDeRhamSubmodule m 0 k).map (hodgeLavX m) = ⊥ ∧
      (hodgeDeRhamSubmodule m m k).map (hodgeLavX m) = ⊥ := sorry

/-- **[Lav10, (12)], p. 7**: `M̃_k = H_k ⊕ X̃ H_{k−1}`, `X̃ = x ∧ A + x • B`, `k ≥ 1`, `m ≥ 1`. -/
theorem equation_12 (hm : 0 < m) (k : ℕ) :
    homogeneousRightMonogenicSubmodule m (k + 1) =
        hodgeTwoSidedSubmodule m (k + 1) ⊔ (hodgeTwoSidedSubmodule m k).map (hodgeLavXTilde m) ∧
      Disjoint (hodgeTwoSidedSubmodule m (k + 1))
        ((hodgeTwoSidedSubmodule m k).map (hodgeLavXTilde m)) := sorry

/-- **[Lav10, Example 3], p. 7**: the `k`-homogeneous solutions of the generalized
Moisil–Théodoresco system of type `(r, p, q)` are `M^S_k`, `S = {r + 2p, r + 2p + 2, …, r + 2q}`. -/
theorem example_3 (r p q k : ℕ) :
    gmtMonogenicSubmodule m r p q k = monogenicGradeSet m ((Icc p q).image fun j => r + 2 * j) k := sorry

/-- **[Lav10, Corollary 1], p. 7**: for `S ⊆ {0, …, m}` and `S' = {s : s ± 1 ∈ S}`,
`M^S_k = (⨁_{s ∈ S} H^s_k) ⊕ (⨁_{s ∈ S'} M_{s,k})`, `m ≥ 1`. -/
theorem corollary_1 (hm : 0 < m) {S : Finset ℕ} (hS : S ⊆ range (m + 1)) (k : ℕ) :
    monogenicGradeSet m S k = (⨆ s ∈ S, hodgeDeRhamSubmodule m s k) ⊔
        ⨆ s ∈ gradeSetInterior S, hodgeMSubmodule m s k ∧
      iSupIndep (Sum.elim (fun s : S => hodgeDeRhamSubmodule m s k)
        fun s : gradeSetInterior S => hodgeMSubmodule m s k) := sorry

/-- **[Lav10, Corollary 1], p. 7**: its pieces are irreducible and inequivalent, `m ≥ 1`. -/
theorem corollary_1_irreducible_inequivalent (hm : 1 ≤ m) (S : Finset ℕ) (k : ℕ) :
    (∀ i, IsFormIrreducible (Sum.elim (fun s : S => hodgeDeRhamSubmodule m s k)
      (fun s : gradeSetInterior S => hodgeMSubmodule m s k) i)) ∧
    FormPairwiseInequivalent (Sum.elim (fun s : S => hodgeDeRhamSubmodule m s k)
      fun s : gradeSetInterior S => hodgeMSubmodule m s k) := sorry

/-- **[Lav10, Corollary 1], p. 7**: `M^S_k = H^S_k ⊕ X H^{S'}_{k−1}`, `k ≥ 1`, `m ≥ 1`. -/
theorem corollary_1_X (hm : 0 < m) {S : Finset ℕ} (hS : S ⊆ range (m + 1)) (k : ℕ) :
    monogenicGradeSet m S (k + 1) = (⨆ s ∈ S, hodgeDeRhamSubmodule m s (k + 1)) ⊔
        (⨆ s ∈ gradeSetInterior S, hodgeDeRhamSubmodule m s k).map (hodgeLavX m) ∧
      Disjoint (⨆ s ∈ S, hodgeDeRhamSubmodule m s (k + 1))
        ((⨆ s ∈ gradeSetInterior S, hodgeDeRhamSubmodule m s k).map (hodgeLavX m)) := sorry

/-! ### §4 -/

/-- **[Lav10, pp. 7–8]**: `P` is inframonogenic, `∂P∂ = 0`, iff `Δ̃P = 0`; for `P ∈ P^s`,
`∂P∂ = (−1)^s Δ̃P`, `Δ̃` keeps the grade, and `xPx = (−1)^s (x • x ∧ − x ∧ x •)P`. -/
theorem section_4 {s : ℕ} {P : CliffordPolynomial m} (hP : P ∈ gradePolynomials m s) :
    (polynomialDirac (polynomialRightDirac P) = 0 ↔ modifiedLaplacian m P = 0) ∧
      polynomialDirac (polynomialRightDirac P) = ((-1 : ℝ) ^ s) • modifiedLaplacian m P ∧
      modifiedLaplacian m P ∈ gradePolynomials m s ∧
      positionSandwich m P = ((-1 : ℝ) ^ s) • hodgeSandwichOp m P := sorry

/-- **[Lav10, (13)], p. 8**: `P* = ⨁_{s=0}^m ⨁_k ⨁_p x^p (Ker^s_k Δ̃) x^p`, `m ≥ 1`. -/
theorem equation_13 (hm : 0 < m) :
    iSupIndep (inframonogenicFischerPiece m) ∧ ⨆ c, inframonogenicFischerPiece m c = ⊤ := sorry

/-- **[Lav10, Theorem 4 (i)], p. 8**: `Ker^s_k Δ̃ = H^s_k ⊕ x ∧ H^{s−1}_{k−1} ⊕ x • H^{s+1}_{k−1} ⊕
W̃^s_k`, `W̃^s_k = ((c₁ + 1)c₂ x ∧ x • + (c₂ + 1)c₁ x • x ∧) H^s_{k−2}`, `c₁ = k − 2 + s`,
`c₂ = k − 2 + m − s`, for `1 ≤ s ≤ m − 1`, `k ≥ 2`, and `0` otherwise; the pieces irreducible and
inequivalent, `m ≥ 1`. -/
theorem theorem_4_i (hm : 0 < m) (s k : ℕ) :
    (iSupIndep (inframonogenicPieces m s k) ∧
      ⨆ i, inframonogenicPieces m s k i = inframonogenicFormSubmodule m s k) ∧
    (∀ i, IsFormIrreducible (inframonogenicPieces m s k i)) ∧
      FormPairwiseInequivalent (inframonogenicPieces m s k) := sorry

/-- **[Lav10, Theorem 4 (ii)], p. 8**: `Ker^s_k Δ ∩ Ker^s_k Δ̃ = H^s_k ⊕ x ∧ H^{s−1}_{k−1} ⊕
x • H^{s+1}_{k−1}`. -/
theorem theorem_4_ii (s k : ℕ) :
    harmonicFormSubmodule m s k ⊓ inframonogenicFormSubmodule m s k =
        ⨆ i : Fin 3, ![hodgeDeRhamSubmodule m s k, hodgeUSubmodule m s k, hodgeVSubmodule m s k] i ∧
      iSupIndep ![hodgeDeRhamSubmodule m s k, hodgeUSubmodule m s k, hodgeVSubmodule m s k] := sorry

/-- **[Lav10, proof of Theorem 4 (b)], p. 8**: `W̃^s_k = Ker^s_k Δ̃ ∩ (x ∧ x • H^s_{k−2} ⊕
x • x ∧ H^s_{k−2})` for `1 ≤ s ≤ m − 1`, `k ≥ 2`. -/
theorem proof_theorem_4_b {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 2 ≤ k) :
    inframonogenicWSubmodule m s k = inframonogenicFormSubmodule m s k ⊓
      ((hodgeDeRhamSubmodule m s (k - 2)).map (positionOuterOn univ * positionInnerOn univ) ⊔
        (hodgeDeRhamSubmodule m s (k - 2)).map (positionInnerOn univ * positionOuterOn univ)) := sorry

/-- **[Lav10, Lemma 1], p. 9**: `{x ∧, x ∧} = 0`, `{x •, x •} = 0`, `{x ∧, x •} = −|x|²`,
`{∂^+, ∂^+} = 0`, `{∂^−, ∂^−} = 0`, `{∂^+, ∂^−} = −Δ`, `{x •, ∂^+} = −A`, `{x ∧, ∂^−} = −B`,
`{x •, ∂^−} = 0 = {x ∧, ∂^+}`, `A = E + ∂^+⌋`, `B = E + ∂^−⌉`. -/
theorem lemma_1 :
    positionOuterOn (univ : Finset (Fin m)) * positionOuterOn univ +
        positionOuterOn univ * positionOuterOn univ = 0 ∧
      positionInnerOn (univ : Finset (Fin m)) * positionInnerOn univ +
        positionInnerOn univ * positionInnerOn univ = 0 ∧
      positionOuterOn (univ : Finset (Fin m)) * positionInnerOn univ +
        positionInnerOn univ * positionOuterOn univ = -polynomialRadiusSqLinearMap ∧
      diracOuterOn (univ : Finset (Fin m)) * diracOuterOn univ +
        diracOuterOn univ * diracOuterOn univ = 0 ∧
      diracInnerOn (univ : Finset (Fin m)) * diracInnerOn univ +
        diracInnerOn univ * diracInnerOn univ = 0 ∧
      diracOuterOn (univ : Finset (Fin m)) * diracInnerOn univ +
        diracInnerOn univ * diracOuterOn univ =
          -((polynomialLaplacianLinearMap (n := m)).restrictScalars ℝ : Module.End ℝ _) ∧
      positionInnerOn (univ : Finset (Fin m)) * diracOuterOn univ +
        diracOuterOn univ * positionInnerOn univ = -(eulerOn univ + skewEuler m) ∧
      positionOuterOn (univ : Finset (Fin m)) * diracInnerOn univ +
        diracInnerOn univ * positionOuterOn univ = -(eulerOn univ + skewEulerDual m) ∧
      positionInnerOn (univ : Finset (Fin m)) * diracInnerOn univ +
        diracInnerOn univ * positionInnerOn univ = 0 ∧
      positionOuterOn (univ : Finset (Fin m)) * diracOuterOn univ +
        diracOuterOn univ * positionOuterOn univ = 0 := sorry

/-- **[Lav10, proof of Theorem 4 (b)], p. 9**: `Δ̃ x ∧ x • P₁ = −2c₁(c₂ + 1)P₁` and
`Δ̃ x • x ∧ P₂ = 2(c₁ + 1)c₂P₂` for `P₁, P₂ ∈ H^s_{k−2}`, `c₁ = k − 2 + s`, `c₂ = k − 2 + m − s`. -/
theorem proof_theorem_4_b_laplacian {s n : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ hodgeDeRhamSubmodule m s n) :
    modifiedLaplacian m (positionOuterOn univ (positionInnerOn univ P)) =
        (-2 * ((n : ℝ) + s) * ((n : ℝ) + m - s + 1)) • P ∧
      modifiedLaplacian m (positionInnerOn univ (positionOuterOn univ P)) =
        (2 * ((n : ℝ) + s + 1) * ((n : ℝ) + m - s)) • P := sorry

/-- **[Lav10, proof of Theorem 4 (c)], p. 9**: `x^p (x ∧ H^{s−1}_{k−2p−1}) x^p =
w₁^p x ∧ H^{s−1}_{k−2p−1}` and `x^p (x • H^{s+1}_{k−2p−1}) x^p = w₂^p x • H^{s+1}_{k−2p−1}`,
`w₁ = x ∧ x •`, `w₂ = x • x ∧` (the words `x(x*x)^p = −w₁^p x ∧`, `x*(xx*)^p = −w₂^p x •`). -/
theorem proof_theorem_4_c_words (t d p : ℕ) :
    ((hodgeDeRhamSubmodule m t d).map (positionOuterOn univ)).map (positionSandwich m ^ p) =
        (hodgeDeRhamSubmodule m t d).map (hodgeOmega m (.x p)) ∧
      ((hodgeDeRhamSubmodule m t d).map (positionInnerOn univ)).map (positionSandwich m ^ p) =
        (hodgeDeRhamSubmodule m t d).map (hodgeOmega m (.xStar p)) := sorry

/-- **[Lav10, proof of Theorem 4 (c)], p. 9**:
`x H^s_{k−2} x ⊕ W̃^s_k = w₁ H^s_{k−2} ⊕ w₂ H^s_{k−2}`
and, for `p ≥ 1`, `x^p H^s_{k−2p} x^p ⊕ x^{p−1} W̃^s_{k−2p+2} x^{p−1} = w₁^p H^s_{k−2p} ⊕
w₂^p H^s_{k−2p}` (`w₁^{p+1} = (xx*)^{p+1}`, `w₂^{p+1} = (x*x)^{p+1}`), `1 ≤ s ≤ m − 1`, `m ≥ 1`. -/
theorem proof_theorem_4_c_W (hm : 0 < m) {s : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (n p : ℕ) :
    (hodgeDeRhamSubmodule m s n).map (positionSandwich m ^ (p + 1)) ⊔
        (inframonogenicWSubmodule m s (n + 2)).map (positionSandwich m ^ p) =
      (hodgeDeRhamSubmodule m s n).map (hodgeOmega m (.xxStar p)) ⊔
        (hodgeDeRhamSubmodule m s n).map (hodgeOmega m (.xStarX p)) ∧
    Disjoint ((hodgeDeRhamSubmodule m s n).map (hodgeOmega m (.xxStar p)))
      ((hodgeDeRhamSubmodule m s n).map (hodgeOmega m (.xStarX p))) := sorry

/-- **[Lav10, proof of Theorem 4 (c)], p. 9**, the last display, from Theorem 1:
`P^s_k = H^s_k ⊕ ⨁_{p=1}^{[k/2]} (w₁^p H^s_{k−2p} ⊕ w₂^p H^s_{k−2p}) ⊕
⨁_{p=0}^{[(k−1)/2]} (w₁^p x ∧ H^{s−1}_{k−2p−1} ⊕ w₂^p x • H^{s+1}_{k−2p−1})`, `m ≥ 1`. -/
theorem proof_theorem_4_c_theorem_1 (hm : 0 < m) (s k : ℕ) :
    formPolynomials m s k = hodgeDeRhamSubmodule m s k ⊔
      (⨆ p : Fin (k / 2), ((hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map
          (hodgeOmega m (.xxStar p)) ⊔
        (hodgeDeRhamSubmodule m s (k - 2 * p - 2)).map (hodgeOmega m (.xStarX p)))) ⊔
      (⨆ p : Fin ((k + 1) / 2), ((if 1 ≤ s then (hodgeDeRhamSubmodule m (s - 1) (k - 2 * p - 1)).map
          (hodgeOmega m (.x p)) else ⊥) ⊔
        (hodgeDeRhamSubmodule m (s + 1) (k - 2 * p - 1)).map (hodgeOmega m (.xStar p)))) := sorry

/-- **[Lav10, (14)], p. 9**: `P^s_k = ⨁_{p=0}^{[k/2]} x^p N^s_{k−2p} x^p`,
`N^s_k = H^s_k ⊕ x ∧ H^{s−1}_{k−1} ⊕ x • H^{s+1}_{k−1} ⊕ W̃^s_k`, `m ≥ 1`. -/
theorem equation_14 (hm : 0 < m) (s k : ℕ) :
    iSupIndep (fun p : Fin (k / 2 + 1) =>
        (⨆ i, inframonogenicPieces m s (k - 2 * p) i).map (positionSandwich m ^ (p : ℕ))) ∧
      ⨆ p : Fin (k / 2 + 1),
        (⨆ i, inframonogenicPieces m s (k - 2 * p) i).map (positionSandwich m ^ (p : ℕ)) =
        formPolynomials m s k := sorry

end CliffordAnalysis.Comparator.Lav10
