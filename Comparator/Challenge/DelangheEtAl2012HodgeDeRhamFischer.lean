/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.HodgeMonogenicRefinement

/-!
# The comparator challenge: [DLS12]

Generated from `CliffordAnalysis/Literature/DelangheEtAl2012HodgeDeRhamFischer.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Finset

open CliffordAnalysis

namespace CliffordAnalysis.Comparator.DLS12

open CliffordAnalysis

variable {m : ℕ}

/-! ### §1 -/

/-- **[DLS12, §1], p. 3**: the Hodge–de Rham system (5), `H^s_k = {P ∈ P^s_k : dP = 0, d*P = 0}`. -/
theorem equation_5 {s k : ℕ} {P : CliffordPolynomial m} :
    P ∈ hodgeDeRhamSubmodule m s k ↔
      P ∈ formPolynomials m s k ∧ diracOuterOn univ P = 0 ∧ diracInnerOn univ P = 0 := sorry

/-- **[DLS12, §1], p. 3**: as an `O(m)`-module, `Λ*` decomposes into the `Λ^s = P^s_0 = H^s_0`,
nonzero and irreducible for `0 ≤ s ≤ m` (and mutually inequivalent, `theorem_1_inequivalent`). -/
theorem section_1_grassmann (hm : 1 ≤ m) {s : ℕ} (hs : s ≤ m)
    {V : Submodule ℝ (CliffordPolynomial m)}
    (hV : V ≤ formPolynomials m s 0)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    formPolynomials m s 0 = hodgeDeRhamSubmodule m s 0 ∧ hodgeDeRhamSubmodule m s 0 ≠ ⊥ ∧
      (V = ⊥ ∨ V = formPolynomials m s 0) := sorry

/-- **[DLS12, (6)], p. 4**: since `x² = (x*)² = 0`, the polynomials in `x` and `x*` are spanned by
`Ω = {1, x, x*, xx*, x*x, xx*x, x*xx*, …}`. -/
theorem equation_6 :
    Subalgebra.toSubmodule (Algebra.adjoin ℝ {hodgeX m, hodgeXStar m}) =
      Submodule.span ℝ (Set.range (hodgeOmega m)) := sorry

/-- **[DLS12, Theorem 1, (7)], p. 4**: for `m ≥ 1`,
`P* = P*_{(0,0)} ⊕ (⨁_{s=1}^{m−1} ⨁_k P*_{(s,k)}) ⊕ P*_{(m,0)}` with
`P*_{(s,k)} = ⨁_{w ∈ Ω} w H^s_k`. -/
theorem theorem_1 (hm : 0 < m) :
    (hodgeIsotypic m 0 0 ⊔ (⨆ s ∈ Icc 1 (m - 1), ⨆ k, hodgeIsotypic m s k) ⊔
        hodgeIsotypic m m 0 = ⊤ ∧
      iSupIndep fun c : hodgeIndexSet m => hodgeIsotypic m c.1.1 c.1.2) ∧
    ∀ s k, hodgeIsotypic m s k = ⨆ w : HodgeWord, (hodgeDeRhamSubmodule m s k).map (hodgeOmega m w) ∧
      iSupIndep fun w : HodgeWord => (hodgeDeRhamSubmodule m s k).map (hodgeOmega m w) := sorry

/-- **[DLS12, Theorem 1], p. 4**: the `H^s_k` in (7) are nonzero. -/
theorem theorem_1_nontrivial {s k : ℕ} (h : (s, k) ∈ hodgeIndexSet m) :
    hodgeDeRhamSubmodule m s k ≠ ⊥ := sorry

/-- **[DLS12, Theorem 1], p. 4**: the `H^s_k` are irreducible `O(m)`-modules, `m ≥ 1`. -/
theorem theorem_1_irreducible (hm : 1 ≤ m) {s k : ℕ} {V : Submodule ℝ (CliffordPolynomial m)}
    (hV : V ≤ hodgeDeRhamSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule m s k := sorry

/-- **[DLS12, Theorem 1], p. 4**: the nonzero `H^s_k` are mutually inequivalent `O(m)`-modules. -/
theorem theorem_1_inequivalent (hm : 1 ≤ m) {s k s' k' : ℕ}
    (hne : hodgeDeRhamSubmodule m s k ≠ ⊥) (hne' : hodgeDeRhamSubmodule m s' k' ≠ ⊥)
    (e : hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m s' k')
    (he : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (e P)) :
    s = s' ∧ k = k' := sorry

/-- **[DLS12, Theorem 1], p. 4**: `P*_{(s,k)}` is the `O(m)`-isotypic component of `P*` of type
`H^s_k`, `m ≥ 1`. -/
theorem theorem_1_isotypic (hm : 0 < m) (s k : ℕ) :
    hodgeIsotypic m s k =
      ⨆ (V : Submodule ℝ (CliffordPolynomial m)) (_ : IsHodgeDeRhamCopy m s k V), V := sorry

/-- **[DLS12, p. 4]**: `D = d + d*` and `−x̲ = x + x*`. -/
theorem section_1_dirac (P : CliffordPolynomial m) :
    polynomialDirac P = diracOuterOn univ P + diracInnerOn univ P ∧
      -polynomialPosition P = hodgeX m P + hodgeXStar m P := sorry

/-- **[DLS12, p. 4]**: `M_k = {P ∈ P*_k : (d + d*)P = 0}`. -/
theorem section_1_monogenic {k : ℕ} {P : CliffordPolynomial m} :
    P ∈ homogeneousMonogenicSubmodule m k ↔
      P ∈ homogeneousCliffordSubmodule m k ∧ diracOuterOn univ P + diracInnerOn univ P = 0 := sorry

/-- **[DLS12, p. 5]**: `Ker_k Δ = M_k ⊕ (x + x*)M_{k−1}`, `k ≥ 1`, `m ≥ 1`. -/
theorem section_1_kernel (hm : 0 < m) (k : ℕ) :
    homogeneousHarmonicSubmodule m (k + 1) = homogeneousMonogenicSubmodule m (k + 1) ⊔
        (homogeneousMonogenicSubmodule m k).map (hodgeX m + hodgeXStar m) ∧
      Disjoint (homogeneousMonogenicSubmodule m (k + 1))
        ((homogeneousMonogenicSubmodule m k).map (hodgeX m + hodgeXStar m)) := sorry

/-- **[DLS12, (8)], p. 5**: `P* = ⨁_k ⨁_p r^{2p}(M_k ⊕ (x + x*)M_{k−1})`, `m ≥ 1`
(`monogenicFischerPiece m ((k, p), b)` is `r^{2p}M_k` for `b`, `r^{2p}(x + x*)M_{k−1}` for `¬b`). -/
theorem equation_8 (hm : 0 < m) :
    iSupIndep (monogenicFischerPiece m) ∧ ⨆ c, monogenicFischerPiece m c = ⊤ := sorry

/-- **[DLS12, Theorem 2 (a)], p. 5**: for `k ≥ 1`, `m ≥ 1`,
`M_k = (⨁_{s=0}^m H^s_k) ⊕ (⨁_{s=1}^{m−1} M_{s,k})`,
`M_{s,k} = [(k − 1 + m − s)x* − (k − 1 + s)x]H^s_{k−1}`. -/
theorem theorem_2_a (hm : 0 < m) {k : ℕ} (_hk : 1 ≤ k) :
    homogeneousMonogenicSubmodule m k = (⨆ s ∈ range (m + 1), hodgeDeRhamSubmodule m s k) ⊔
        ⨆ s ∈ Icc 1 (m - 1), hodgeMSubmodule m s k ∧
      iSupIndep (Sum.elim (fun s : range (m + 1) => hodgeDeRhamSubmodule m s k)
        fun s : Icc 1 (m - 1) => hodgeMSubmodule m s k) := sorry

/-- **[DLS12, Theorem 2 (b)], p. 5**: for `k ≥ 1`, `m ≥ 1`,
`(x + x*)M_{k−1} = (⨁_{s=0}^m (x + x*)H^s_{k−1}) ⊕ (⨁_{s=1}^{m−1} W^s_k)`,
`W^s_k = [(k − 2 + m − s)xx* − (k − 2 + s)x*x]H^s_{k−2}`. -/
theorem theorem_2_b (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    (homogeneousMonogenicSubmodule m (k - 1)).map (hodgeX m + hodgeXStar m) =
        (⨆ s ∈ range (m + 1), (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m)) ⊔
          ⨆ s ∈ Icc 1 (m - 1), hodgeWSubmodule m s k ∧
      iSupIndep (Sum.elim (fun s : range (m + 1) =>
        (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m))
        fun s : Icc 1 (m - 1) => hodgeWSubmodule m s k) := sorry

/-- **[DLS12, p. 5]**, after Theorem 2: `M_{s,k} ≅ H^s_{k−1}` as `O(m)`-modules (`1 ≤ s ≤ m − 1`,
`k ≥ 1`), and `M_{s,k}` is irreducible: the pieces of `M_k` are irreducible and, by
`theorem_1_inequivalent`, mutually inequivalent. -/
theorem theorem_2_pieces (hm : 0 < m) {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 1 ≤ k)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s (k - 1))
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeMSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    (hodgeMEquiv hs hsm hk ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
      CliffordPolynomial m) = formOrthogonalAction A (hodgeMEquiv hs hsm hk P) ∧
    (V = ⊥ ∨ V = hodgeMSubmodule m s k) := sorry

/-- **[DLS12, p. 5]**, after Theorem 2: Theorem 2 and (8) give a decomposition of `P*` into
`O(m)`-irreducible pieces, `r^{2p}` times the pieces of Theorem 2, `m ≥ 1`. -/
theorem section_1_finer (hm : 0 < m) :
    iSupIndep (hodgeFinePiece m) ∧ ⨆ c, hodgeFinePiece m c = ⊤ ∧
      ∀ c, ∀ V ≤ hodgeFinePiece m c,
        (∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) →
          V = ⊥ ∨ V = hodgeFinePiece m c := sorry

/-! ### §2 -/

/-- **[DLS12, (9)], p. 5**: `P* = ⨁_{s=0}^m ⨁_k P^s_k`. -/
theorem equation_9 :
    iSupIndep (fun c : ℕ × ℕ => formPolynomials m c.1 c.2) ∧
      ⨆ c : ℕ × ℕ, formPolynomials m c.1 c.2 = ⊤ := sorry

/-- **[DLS12, §2], p. 6**: `d`, `d*`, `x`, `x*` are `O(m)`-invariant operators. -/
theorem section_2_invariant (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : CliffordPolynomial m) :
    diracOuterOn univ (formOrthogonalAction A P) = formOrthogonalAction A (diracOuterOn univ P) ∧
    diracInnerOn univ (formOrthogonalAction A P) = formOrthogonalAction A (diracInnerOn univ P) ∧
    hodgeX m (formOrthogonalAction A P) = formOrthogonalAction A (hodgeX m P) ∧
    hodgeXStar m (formOrthogonalAction A P) = formOrthogonalAction A (hodgeXStar m P) := sorry

/-- **[DLS12, Lemma 1], p. 6**: `Ker^s_k Δ = H^s_k ⊕ U^s_k ⊕ V^s_k ⊕ W^s_k`. -/
theorem lemma_1 (s k : ℕ) :
    iSupIndep (hodgePieces m s k) ∧ ⨆ i, hodgePieces m s k i = harmonicFormSubmodule m s k := sorry

/-- **[DLS12, Lemma 1 (a1)], p. 6**: `Ker^s_0 Δ = H^s_0 = P^s_0`. -/
theorem lemma_1_a1 (s : ℕ) :
    harmonicFormSubmodule m s 0 = hodgeDeRhamSubmodule m s 0 ∧
      hodgeDeRhamSubmodule m s 0 = formPolynomials m s 0 := sorry

/-- **[DLS12, Lemma 1 (a2)], p. 6**: `H^0_k = H^m_k = 0` for `k ≥ 1`; otherwise the `H^s_k`
(`0 ≤ s ≤ m`) are nonzero (irreducible and mutually inequivalent: `theorem_1_irreducible`,
`theorem_1_inequivalent`). -/
theorem lemma_1_a2 {s k : ℕ} :
    (1 ≤ k → hodgeDeRhamSubmodule m 0 k = ⊥ ∧ hodgeDeRhamSubmodule m m k = ⊥) ∧
      ((s, k) ∈ hodgeIndexSet m → hodgeDeRhamSubmodule m s k ≠ ⊥) := sorry

/-- **[DLS12, Lemma 1 (b)], p. 6**: `U^s_k = xH^{s−1}_{k−1} ≃ H^{s−1}_{k−1}` as `O(m)`-modules for
`1 ≤ s ≤ m`, `k ≥ 1`, and `U^0_k = U^s_0 = 0`. -/
theorem lemma_1_b {s k : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) (hk : 1 ≤ k)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m (s - 1) (k - 1)) :
    (hodgeUEquiv hs hsm hk ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
      CliffordPolynomial m) = formOrthogonalAction A (hodgeUEquiv hs hsm hk P) ∧
    hodgeUSubmodule m 0 k = ⊥ ∧ hodgeUSubmodule m s 0 = ⊥ := sorry

/-- **[DLS12, Lemma 1 (c)], p. 6**: `V^s_k = x*H^{s+1}_{k−1} ≃ H^{s+1}_{k−1}` as `O(m)`-modules
for `k ≥ 1`, and `V^m_k = V^s_0 = 0`. -/
theorem lemma_1_c {s k : ℕ} (hk : 1 ≤ k) (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : hodgeDeRhamSubmodule m (s + 1) (k - 1)) :
    (hodgeVEquiv hk ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
      CliffordPolynomial m) = formOrthogonalAction A (hodgeVEquiv hk P) ∧
    hodgeVSubmodule m m k = ⊥ ∧ hodgeVSubmodule m s 0 = ⊥ := sorry

/-- **[DLS12, Lemma 1 (d)], p. 6**: `W^s_k = [(k − 2 + m − s)xx* − (k − 2 + s)x*x]H^s_{k−2} ≃
H^s_{k−2}` as `O(m)`-modules for `1 ≤ s ≤ m − 1`, `k ≥ 2`, and `W^0_k = W^m_k = W^s_1 = 0`. -/
theorem lemma_1_d {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 2 ≤ k)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s (k - 2)) :
    (hodgeWEquiv hs hsm hk ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
      CliffordPolynomial m) = formOrthogonalAction A (hodgeWEquiv hs hsm hk P) ∧
    hodgeWSubmodule m 0 k = ⊥ ∧ hodgeWSubmodule m m k = ⊥ ∧ hodgeWSubmodule m s 1 = ⊥ := sorry

/-- **[DLS12, Lemma 1], p. 6**: `U^s_k`, `V^s_k`, `W^s_k` are irreducible `O(m)`-modules,
`m ≥ 1`. -/
theorem lemma_1_irreducible (hm : 1 ≤ m) {s k : ℕ} {V : Submodule ℝ (CliffordPolynomial m)}
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    (V ≤ hodgeUSubmodule m s k → V = ⊥ ∨ V = hodgeUSubmodule m s k) ∧
    (V ≤ hodgeVSubmodule m s k → V = ⊥ ∨ V = hodgeVSubmodule m s k) ∧
    (V ≤ hodgeWSubmodule m s k → V = ⊥ ∨ V = hodgeWSubmodule m s k) := sorry

/-- **[DLS12, proof of Theorem 1], p. 7**: `P^s_k = ⨁_{p ≤ [k/2]} r^{2p} Ker^s_{k−2p} Δ`, `m ≥ 1`.
-/
theorem proof_theorem_1_fischer (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) :
    ∃ g : ℕ → CliffordPolynomial m,
      (∀ j ∈ range (k / 2 + 1), g j ∈ harmonicFormSubmodule m s (k - 2 * j)) ∧
        P = ∑ j ∈ range (k / 2 + 1), polynomialRadiusPower j (g j) := sorry

/-- **[DLS12, (13)], p. 7, the directness**: the sum `H^s_k + ∑_p r^{2p}U^s_{k−2p} + ∑_p r^{2p}V^s_{k−2p} +
∑_p r^{2p}Z^s_{k−2p}` is direct, `m ≥ 1`; that it is `P^s_k` is [DLS11]'s `equation_7`. -/
theorem equation_13 (hm : 0 < m) (s k : ℕ) :
    iSupIndep fun l : Option (ℕ × Fin 3) => hodgeFischerPiece m ((s, k), l) := sorry

/-- **[DLS12, proof of Theorem 1], p. 7**: `Z^s_k = (xx*)H^s_{k−2} ⊕ (x*x)H^s_{k−2}` for `k ≥ 2`,
`m ≥ 1`. -/
theorem proof_theorem_1_Z (hm : 0 < m) {s k : ℕ} (hk : 2 ≤ k) :
    hodgeZSubmodule m s k = (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeX m * hodgeXStar m) ⊔
        (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeXStar m * hodgeX m) ∧
      Disjoint ((hodgeDeRhamSubmodule m s (k - 2)).map (hodgeX m * hodgeXStar m))
        ((hodgeDeRhamSubmodule m s (k - 2)).map (hodgeXStar m * hodgeX m)) := sorry

/-- **[DLS12, proof of Theorem 1], p. 7**: `r^{2p}U^s_k = (xx*)^p xH^{s−1}_{k−1}`,
`r^{2p}V^s_k = (x*x)^p x*H^{s+1}_{k−1}` and `r^{2p}Z^s_k = (xx*)^{p+1}H^s_{k−2} ⊕
(x*x)^{p+1}H^s_{k−2}` (`(xx*)^p x = x(x*x)^p`, `(x*x)^p x* = x*(xx*)^p`). -/
theorem proof_theorem_1_radial (hm : 0 < m) {s k : ℕ} (p : ℕ) :
    (1 ≤ s → 1 ≤ k → radialFormPiece (hodgeUSubmodule m s k) p =
      (hodgeDeRhamSubmodule m (s - 1) (k - 1)).map (hodgeOmega m (.x p))) ∧
    (1 ≤ k → radialFormPiece (hodgeVSubmodule m s k) p =
      (hodgeDeRhamSubmodule m (s + 1) (k - 1)).map (hodgeOmega m (.xStar p))) ∧
    (2 ≤ k → radialFormPiece (hodgeZSubmodule m s k) p =
      (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeOmega m (.xxStar p)) ⊔
        (hodgeDeRhamSubmodule m s (k - 2)).map (hodgeOmega m (.xStarX p))) := sorry

/-- **[DLS12, Lemma 2], p. 7**: `EP = kP` and `ÊP = sP` for `P ∈ P^s_k`. -/
theorem lemma_2_euler {s k : ℕ} {P : CliffordPolynomial m} (hP : P ∈ formPolynomials m s k) :
    eulerOn univ P = (k : ℝ) • P ∧ skewEuler m P = (s : ℝ) • P := sorry

/-- **[DLS12, Lemma 2], p. 7**: `{x, x} = 0`, `{x*, x*} = 0`, `{x, x*} = −r²`, `{d, d} = 0`,
`{d*, d*} = 0`, `{d, d*} = −Δ`, `{x*, d} = E + Ê`, `{x, d*} = E − Ê + m`, `{x*, d*} = 0 = {x, d}`.
-/
theorem lemma_2 :
    hodgeX m * hodgeX m + hodgeX m * hodgeX m = 0 ∧
    hodgeXStar m * hodgeXStar m + hodgeXStar m * hodgeXStar m = 0 ∧
    hodgeX m * hodgeXStar m + hodgeXStar m * hodgeX m = -polynomialRadiusSqLinearMap ∧
    diracOuterOn (univ : Finset (Fin m)) * diracOuterOn univ +
      diracOuterOn univ * diracOuterOn univ = 0 ∧
    diracInnerOn (univ : Finset (Fin m)) * diracInnerOn univ +
      diracInnerOn univ * diracInnerOn univ = 0 ∧
    diracOuterOn (univ : Finset (Fin m)) * diracInnerOn univ + diracInnerOn univ * diracOuterOn univ =
      -((polynomialLaplacianLinearMap (n := m)).restrictScalars ℝ : Module.End ℝ _) ∧
    hodgeXStar m * diracOuterOn univ + diracOuterOn univ * hodgeXStar m =
      eulerOn univ + skewEuler m ∧
    hodgeX m * diracInnerOn univ + diracInnerOn univ * hodgeX m =
      eulerOn univ - skewEuler m + (m : ℝ) • 1 ∧
    hodgeXStar m * diracInnerOn univ + diracInnerOn univ * hodgeXStar m = 0 ∧
    hodgeX m * diracOuterOn univ + diracOuterOn univ * hodgeX m = 0 := sorry

/-- **[DLS12, Proposition 1], pp. 7–8**: for `0 ≤ s ≤ m`, the operators `π₄`, `π₂`, `π₃`,
`π₁ = 1 − π₂ − π₃ − π₄` are the projections of `Ker^s_k Δ` onto `W^s_k`, `U^s_k`, `V^s_k`, `H^s_k`.
-/
theorem proposition_1 {s k : ℕ} (hs : s ≤ m) {h u v w : CliffordPolynomial m}
    (hh : h ∈ hodgeDeRhamSubmodule m s k) (hu : u ∈ hodgeUSubmodule m s k)
    (hv : v ∈ hodgeVSubmodule m s k) (hw : w ∈ hodgeWSubmodule m s k) :
    hodgeProjW m s k (h + u + v + w) = w ∧ hodgeProjU m s k (h + u + v + w) = u ∧
      hodgeProjV m s k (h + u + v + w) = v ∧ hodgeProjH m s k (h + u + v + w) = h := sorry

/-- **[DLS12, proof of Proposition 1], p. 8**: `dd*P = c₁c₂(c₁ + c₂ + 2)P₄ = −d*dP`,
`c₁ = k − 2 + s`, `c₂ = k − 2 + m − s`. -/
theorem proposition_1_proof {s k : ℕ} {h u v b : CliffordPolynomial m}
    (hh : h ∈ hodgeDeRhamSubmodule m s k) (hu : u ∈ hodgeUSubmodule m s k)
    (hv : v ∈ hodgeVSubmodule m s k) (hb : b ∈ hodgeDeRhamSubmodule m s (k - 2)) (hk : 2 ≤ k) :
    diracOuterOn univ (diracInnerOn univ (h + u + v + hodgeWMap m s (k - 2) b)) =
        (((k : ℝ) - 2 + s) * ((k : ℝ) - 2 + m - s) *
          (((k : ℝ) - 2 + s) + ((k : ℝ) - 2 + m - s) + 2)) • b ∧
      -diracInnerOn univ (diracOuterOn univ (h + u + v + hodgeWMap m s (k - 2) b)) =
        (((k : ℝ) - 2 + s) * ((k : ℝ) - 2 + m - s) *
          (((k : ℝ) - 2 + s) + ((k : ℝ) - 2 + m - s) + 2)) • b := sorry

/-! ### §3 -/

/-- **[DLS12, proof of Lemma 3], p. 8**: `(d + d*)(xP₁ + x*P₂) = (k − 1 + m − s)P₁ + (k − 1 + s)P₂`
for `P₁, P₂ ∈ H^s_{k−1}`. -/
theorem lemma_3_proof {s k : ℕ} {P₁ P₂ : CliffordPolynomial m}
    (h₁ : P₁ ∈ hodgeDeRhamSubmodule m s (k - 1)) (h₂ : P₂ ∈ hodgeDeRhamSubmodule m s (k - 1)) :
    polynomialDirac (hodgeX m P₁ + hodgeXStar m P₂) =
      (((k - 1 : ℕ) : ℝ) + m - s) • P₁ + (((k - 1 : ℕ) : ℝ) + s) • P₂ := sorry

/-- **[DLS12, Lemma 3], p. 8**: for `1 ≤ s ≤ m − 1` and `k ≥ 1`,
`(xH^s_{k−1} ⊕ x*H^s_{k−1}) ∩ M_k = M_{s,k}`. -/
theorem lemma_3 {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 1 ≤ k) :
    Disjoint ((hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m))
        ((hodgeDeRhamSubmodule m s (k - 1)).map (hodgeXStar m)) ∧
      ((hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m) ⊔
          (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeXStar m)) ⊓
        homogeneousMonogenicSubmodule m k = hodgeMSubmodule m s k := sorry

/-- **[DLS12, Lemma 4], p. 9**: for `1 ≤ s ≤ m − 1` and `k ≥ 1`,
`xH^s_{k−1} ⊕ x*H^s_{k−1} = (x + x*)H^s_{k−1} ⊕ M_{s,k}`, `m ≥ 1`. -/
theorem lemma_4 (hm : 0 < m) {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 1 ≤ k) :
    (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m) ⊔
        (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeXStar m) =
      (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m) ⊔ hodgeMSubmodule m s k ∧
    Disjoint ((hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m))
      (hodgeMSubmodule m s k) := sorry

/-- **[DLS12, proof of Theorem 2], p. 9**: `W^s_k = (x + x*)M_{s,k−1}`. -/
theorem proof_theorem_2_W (s k : ℕ) :
    hodgeWSubmodule m s k = (hodgeMSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m) := sorry

/-- **[DLS12, proof of Theorem 2], p. 9**: `M̃_k ⊂ M_k` and
`Ker_k Δ = M̃_k ⊕ (x + x*)M̃_{k−1}`, `k ≥ 1`, `m ≥ 1`. -/
theorem proof_theorem_2 (hm : 0 < m) (k : ℕ) :
    hodgeMonogenicTilde m (k + 1) ≤ homogeneousMonogenicSubmodule m (k + 1) ∧
      homogeneousHarmonicSubmodule m (k + 1) = hodgeMonogenicTilde m (k + 1) ⊔
        (hodgeMonogenicTilde m k).map (hodgeX m + hodgeXStar m) ∧
      Disjoint (hodgeMonogenicTilde m (k + 1)) ((hodgeMonogenicTilde m k).map (hodgeX m + hodgeXStar m)) := sorry

end CliffordAnalysis.Comparator.DLS12
