/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.MoisilTheodorescoHodgeDeRham
public import CliffordAnalysis.Spherical.HodgeFischerDecomposition
public import CliffordAnalysis.FunctionTheory.MoisilTheodorescoLowDimensions
public import CliffordAnalysis.Spherical.HodgeHarmonicFormsIrreducibility
public import CliffordAnalysis.Spherical.HodgeDeRhamInequivalenceLowDimension
public import CliffordAnalysis.Spherical.HodgeDeRhamHighestWeight

/-!
# [DLS11]: Polynomial solutions of generalized Moisil–Théodoresco and Hodge–de Rham systems

R. Delanghe, R. Lávička and V. Souček, "On polynomial solutions of generalized Moisil–Théodoresco
systems and Hodge–de Rham systems," *Adv. Appl. Clifford Algebras* 21(3) (2011), 521–530,
doi:10.1007/s00006-010-0262-4 (read in the arXiv version, arXiv:0908.0842v2; the page numbers are
the arXiv ones).

The paper's numbered results and claim-making displays, stated as the paper states them, each
proved by one declaration of the library.  The setting: forms on `ℝ^m` are `Cl_{0,m}`-valued
polynomials (`CliffordPolynomial m`), an `s`-form one with `s`-vector coefficients
(`gradePolynomials m s`); `d = ∂^+ = diracOuterOn univ`, `d* = ∂^− = diracInnerOn univ`
(`d + d* = ∂`, `dd* + d*d = −Δ`), `x ∧ = positionOuterOn univ`, `x · = positionInnerOn univ`,
`r^{2j} = polynomialRadiusPower j`.  `P^s_k` is `formPolynomials m s k`, `P^{(r,p,q)}` is
`gmtPolynomials m r p q` (grades `r + 2j`, `p ≤ j ≤ q`), `MT^{(r,p,q)}_k` is
`gmtMonogenicSubmodule m r p q k`, `H^s_k` is `hodgeDeRhamSubmodule m s k`, `Ker^s_k T` is
`formKernel m s k T` and `Ker^s_k Δ` is `harmonicFormSubmodule m s k`; `U^s_k`, `V^s_k`, `W^s_k`,
`Z^s_k` are `hodgeUSubmodule`, `hodgeVSubmodule`, `hodgeWSubmodule`, `hodgeZSubmodule`
(`x ∧ H^{s−1}_{k−1}`, `x · H^{s+1}_{k−1}`, `w(H^s_{k−2})` with `w` the harmonic combination of
`x ∧ (x · h)` and `|x|² h`, and `r²H^s_{k−2} ⊕ W^s_k`), `X^s_{k,j}`, `Y^s_{k,j}` are
`hodgeXSubmodule`, `hodgeYSubmodule`, and `d(k, m, s)` is `hodgeDeRhamDim k m s`.

Where the formal statement departs from the paper:

* everything is stated for polynomials, the paper's subject; the paper does not define `U`, `V`,
  `W` beyond their isomorphism types, the library takes the explicit pieces of [Hom01] above;
* direct sums `⨁` are stated as sums with independence (`iSupIndep`), or as existence and
  uniqueness of the decomposition when the index runs over `j ≤ k/2` ((7), Lemma 4 (b), (c); for
  Lemma 4 (b), (c) only that every kernel element decomposes, not `r^{2j}U, r^{2j}V ⊆ Ker`);
  "≃" between spaces is a linear isomorphism; Theorem 1's `MT ≃ Ker Φ ⊕ Im Φ` is a complement `C`
  of `Ker Φ` in `MT` with `Φ : C ≅ Im Φ`; Theorem 3's quotients `A/B ≃ C` are stated as
  complements, `A = B ⊕ C`, which is how the proof of Theorem 3 gets them;
* Lemma 1, Theorem 1 (the image) and (7) need `m ≥ 1`; Theorem 1 is for `k ≥ 1`, as `k ∈ ℕ` in the
  paper, the case `k = 0` being the remark before it; Lemma 2, Theorem 2 (a4) and Corollary 1 need
  `m ≥ 2` (the formulas involve `C(·, m − 2)`); Lemma 4 (a) is stated for `1 ≤ s ≤ m − 1` and
  `2j + 2 ≤ k` (for `2j + 2 > k`, `Z^s_{k−2j} = 0`), because **for `s = 0` the printed `X^s_{k,j} ≅
  H^s_{k−2−2j}` is false** (`X^0_{2,0} = 0`, `H^0_0 = ℝ`, `lemma_4_a_printed`; symmetrically
  `Y^m_{2,0} = 0`): the paper's proof says the case `s = 0` is obvious;
* the dimension formula (6) is proved from the recursion of Lemma 3 against the classical
  `dim ℋ_k`, not by the Weyl dimension formula;
* Theorem 2 (a2), (a3) and Lemma 3 (a1)–(a3) identify `H^s_k` with the irreducible `O(m)`-modules
  `V(λ, ε)` of [GW98, 5.2.2] by highest weights; neither mathlib nor the library has the
  Cartan–Weyl theorem (an irreducible module is determined by its highest weight). Proved in its
  place, for every `m ≥ 1`: every `H^s_k`, `U^s_k`, `V^s_k`, `W^s_k` is an irreducible
  `O(m)`-module; the nonzero `H^s_k` are mutually inequivalent (the claim before Theorem 2);
  `O(m)` acts on `H^0_0` trivially and on `H^m_0` by `det`, and the Hodge star gives
  `H^{m−s}_k ≅ H^s_k ⊗ det` (the sign `ε`); and, for `1 ≤ s ≤ m/2`, `H^s_k` contains the highest
  weight vector `w = (x₀ + i x₁)^k (e₀ + i e₁) ⋯ (e_{2s−2} + i e_{2s−1})` of weight
  `λ^s_k = (k + 1, 1, …, 1, 0, …, 0)`: the torus acts on it by these weights and the positive root
  vectors kill it. The complex `w` is a pair of real forms (`hodgeHighestWeight`), the root vectors
  pairs of real operators (`complexPairApply`);
* not restated: the introduction's account of [3] (`D = d + d*`, the library's `∂ = ∂^+ + ∂^−`),
  the bases of [5], [9], [10], [15], [17] recalled after Theorem 1, and §3's recollection of the
  classification of `O(m)`- and `SO(m)`-modules.

This file is [DLS11]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis.DLS11

open CliffordAnalysis

variable {m : ℕ}

/-! ### §1 -/

/-- **[DLS11, Definition 1 and (1)], p. 2**: the generalized Moisil–Théodoresco system of type
`(r, p, q)`: for `ω ∈ E^{(r,p,q)}`, `(d + d*)ω = 0` iff `d*ω^{r+2p} = 0`,
`dω^{r+2j} + d*ω^{r+2j+2} = 0` (`j = p, …, q − 1`) and `dω^{r+2q} = 0`. -/
theorem definition_1 {r p q : ℕ} {W : CliffordPolynomial m} (hW : W ∈ gmtPolynomials m r p q) :
    polynomialDirac W = 0 ↔ diracInnerOn univ (polyGradeProj m (r + 2 * p) W) = 0 ∧
      (∀ j ∈ Ico p q, diracOuterOn univ (polyGradeProj m (r + 2 * j) W) +
        diracInnerOn univ (polyGradeProj m (r + 2 * (j + 1)) W) = 0) ∧
      diracOuterOn univ (polyGradeProj m (r + 2 * q) W) = 0 :=
  polynomialDirac_eq_zero_iff_gmtSystem hW

/-- **[DLS11, §1], p. 2**: `E^{(r,p,q)}` can be the even forms `E⁺` (`(0, 0, q)`, `m ≤ 2q + 1`) or
the odd forms `E⁻` (`(1, 0, q)`, `m ≤ 2q + 2`). -/
theorem section_1_even_odd {q : ℕ} :
    (m ≤ 2 * q + 1 → gmtPolynomials m 0 0 q =
      coordFilterPolynomials fun A : Finset (Fin m) => Even A.card) ∧
    (m ≤ 2 * q + 2 → gmtPolynomials m 1 0 q =
      coordFilterPolynomials fun A : Finset (Fin m) => Odd A.card) :=
  ⟨gmtPolynomials_zero_eq_even, gmtPolynomials_one_eq_odd⟩

/-- **[DLS11, §1], p. 2**: the GMT system of type `(r, 0, 0)` is the Hodge–de Rham system. -/
theorem section_1_hodgeDeRham (r k : ℕ) :
    gmtMonogenicSubmodule m r 0 0 k = hodgeDeRhamSubmodule m r k :=
  gmtMonogenicSubmodule_eq_hodgeDeRham r k

/-- **[DLS11, (3)], p. 3**: `H^s_k = {P ∈ P^s_k : dP = 0, d*P = 0}`. -/
theorem equation_3 {s k : ℕ} {P : CliffordPolynomial m} :
    P ∈ hodgeDeRhamSubmodule m s k ↔
      P ∈ formPolynomials m s k ∧ diracOuterOn univ P = 0 ∧ diracInnerOn univ P = 0 :=
  mem_hodgeDeRham_iff_form

/-! ### §2 -/

/-- **[DLS11, Lemma 1 (i)], p. 4**: for `m ≥ 1`, `s > 0` and `P ∈ P^s_k`, `dP = 0` iff `P = dQ` for
some `Q ∈ P^{s−1}_{k+1}` with `d*Q = 0`. -/
theorem lemma_1_i (hm : 0 < m) {s k : ℕ} (hs : 0 < s) {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) :
    diracOuterOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials m (s - 1),
      Q ∈ homogeneousCliffordSubmodule m (k + 1) ∧ diracInnerOn univ Q = 0 ∧
        P = diracOuterOn univ Q :=
  diracOuterOn_eq_zero_iff_exists_diracInnerOn_eq_zero hm hs hP.1 hP.2

/-- **[DLS11, Lemma 1 (ii)], p. 4**: for `m ≥ 1`, `s < m` and `P ∈ P^s_k`, `d*P = 0` iff
`P = d*Q` for some `Q ∈ P^{s+1}_{k+1}` with `dQ = 0`. -/
theorem lemma_1_ii (hm : 0 < m) {s k : ℕ} (hs : s < m) {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) :
    diracInnerOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials m (s + 1),
      Q ∈ homogeneousCliffordSubmodule m (k + 1) ∧ diracOuterOn univ Q = 0 ∧
        P = diracInnerOn univ Q :=
  diracInnerOn_eq_zero_iff_exists_diracOuterOn_eq_zero hm hs hP.1 hP.2

/-- **[DLS11, §2], p. 4**: `H^s_0 = P^s_0` and `MT^{(r,p,q)}_0 = P^{(r,p,q)}_0`. -/
theorem section_2_degree_zero (s : ℕ) (r : ℤ) (p q : ℕ) :
    hodgeDeRhamSubmodule m s 0 = formPolynomials m s 0 ∧ gmtMonogenicSubmodule m r p q 0 =
      gmtPolynomials m r p q ⊓ (homogeneousCliffordSubmodule m 0).restrictScalars ℝ :=
  ⟨hodgeDeRhamSubmodule_zero s, gmtMonogenicSubmodule_zero_degree r p q⟩

/-- **[DLS11, Theorem 1], the kernel, p. 4**: `Ker Φ = ⨁_{j=p}^{q} H^{r+2j}_k`, `Φ = d|_{MT}`. -/
theorem theorem_1_ker {r p q k : ℕ} :
    gmtMonogenicSubmodule m r p q k ⊓ LinearMap.ker (diracOuterOn univ) =
      ⨆ j ∈ Icc p q, hodgeDeRhamSubmodule m (r + 2 * j) k :=
  gmtMonogenic_inf_ker_diracOuterOn

/-- **[DLS11, Theorem 1], the image, p. 4**: for `m ≥ 1`, `k ≥ 1`, `r + 2q ≤ m`,
`Im Φ = ⨁_{j=p}^{q−1} H^{r+2j+1}_{k−1}`. -/
theorem theorem_1_im (hm : 0 < m) {r p q k : ℕ} (hk : 1 ≤ k) (hrq : r + 2 * q ≤ m) :
    (gmtMonogenicSubmodule m r p q k).map (diracOuterOn univ) =
      ⨆ j ∈ Ico p q, hodgeDeRhamSubmodule m (r + 2 * j + 1) (k - 1) :=
  gmtMonogenic_map_diracOuterOn hm hk hrq

/-- **[DLS11, Theorem 1], p. 4**: the sums are direct. -/
theorem theorem_1_direct {r p q k : ℕ} :
    iSupIndep (fun j : Icc p q => hodgeDeRhamSubmodule m (r + 2 * j) k) ∧
      iSupIndep (fun j : Ico p q => hodgeDeRhamSubmodule m (r + 2 * j + 1) (k - 1)) :=
  ⟨iSupIndep_hodgeDeRham_even, iSupIndep_hodgeDeRham_odd⟩

/-- **[DLS11, Theorem 1], p. 4**: `MT^{(r,p,q)}_k ≃ Ker Φ ⊕ Im Φ`. -/
theorem theorem_1_iso {r p q k : ℕ} :
    ∃ C ≤ gmtMonogenicSubmodule m r p q k,
      (gmtMonogenicSubmodule m r p q k ⊓ LinearMap.ker (diracOuterOn univ)) ⊔ C =
        gmtMonogenicSubmodule m r p q k ∧
      Disjoint (gmtMonogenicSubmodule m r p q k ⊓ LinearMap.ker (diracOuterOn univ)) C ∧
      Set.InjOn (diracOuterOn (univ : Finset (Fin m))) C ∧
      C.map (diracOuterOn univ) = (gmtMonogenicSubmodule m r p q k).map (diracOuterOn univ) :=
  gmtMonogenic_eq_ker_sup_compl

/-- **[DLS11, Lemma 2, (5)], p. 5**: for `m ≥ 2` and `n = [m/2]`, `MT^{(0,0,n)}_k = M⁺_k` and
`dim MT^{(0,0,n)}_k = c(k, m) = 2^{m−1} C(k + m − 2, m − 2)`. -/
theorem lemma_2 (hm : 2 ≤ m) (k : ℕ) :
    gmtMonogenicSubmodule m 0 0 (m / 2) k = homogeneousMonogenicSubmodule m k ⊓
        coordFilterPolynomials (fun A : Finset (Fin m) => Even A.card) ∧
      Module.finrank ℝ (gmtMonogenicSubmodule m 0 0 (m / 2) k) =
        2 ^ (m - 1) * (k + m - 2).choose (m - 2) :=
  finrank_gmtMonogenic_even hm k

/-! ### §3 -/

/-- **[DLS11, Theorem 2 (a1)], p. 6**: `H^0_0` and `H^m_0` are the constants, and `H^0_k = 0`,
`H^m_k = 0` for `k ≥ 1`. -/
theorem theorem_2_a1 {k : ℕ} :
    (hodgeDeRhamSubmodule m 0 0 = formPolynomials m 0 0 ∧
      hodgeDeRhamSubmodule m m 0 = formPolynomials m m 0) ∧
    (1 ≤ k → hodgeDeRhamSubmodule m 0 k = ⊥ ∧ hodgeDeRhamSubmodule m m k = ⊥) :=
  ⟨⟨hodgeDeRhamSubmodule_zero 0, hodgeDeRhamSubmodule_zero m⟩,
    hodgeDeRhamSubmodule_zero_top_eq_bot⟩

/-- **[DLS11, Theorem 2 (a4), (6)], p. 7**: for `m ≥ 2`, `1 ≤ s ≤ m − 1` and `k ≥ 0`,
`dim H^s_k = d(k, m, s)`. -/
theorem theorem_2_a4 (hm : 2 ≤ m) {s : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m - 1) (k : ℕ) :
    (Module.finrank ℝ (hodgeDeRhamSubmodule m s k) : ℝ) =
      ((m - 2).choose (s - 1) : ℝ) * ((k + m - 2).choose (m - 2) : ℝ) *
        ((2 * (k : ℝ) + m) * ((k : ℝ) + m - 1) / (((k : ℝ) + s) * ((k : ℝ) + m - s))) := by
  rw [finrank_hodgeDeRhamSubmodule hm (by omega), hodgeDeRhamDim, ite_eq_right (by omega)]

/-- **[DLS11, Corollary 1], p. 7**: for `m ≥ 2`, `p ≤ q`, `r + 2q ≤ m`, `dim MT^{(r,p,q)}_k =
∑_{j=p}^{q} d(k, m, r + 2j) + ∑_{j=p}^{q−1} d(k − 1, m, r + 2j + 1)`, with `d(k, m, 0) =
d(k, m, m) = 1` for `k = 0`, `0` for `k ≥ 1`, and `d(−1, m, s) = 0`. -/
theorem corollary_1 (hm : 2 ≤ m) {r p q : ℕ} (hrq : r + 2 * q ≤ m) (k : ℕ) :
    (Module.finrank ℝ (gmtMonogenicSubmodule m r p q k) : ℝ) =
      ∑ j ∈ Icc p q, hodgeDeRhamDim k m (r + 2 * j) +
        ∑ j ∈ Ico p q, (if k = 0 then 0 else hodgeDeRhamDim (k - 1) m (r + 2 * j + 1)) :=
  finrank_gmtMonogenicSubmodule hm hrq k

/-- **[DLS11, Lemma 3], p. 7**: `Ker^s_k Δ = H^s_k ⊕ U^s_k ⊕ V^s_k ⊕ W^s_k`. -/
theorem lemma_3 (s k : ℕ) :
    iSupIndep (hodgePieces m s k) ∧ ⨆ i, hodgePieces m s k i = harmonicFormSubmodule m s k :=
  hodge_decomposition s k

/-- **[DLS11, Lemma 3 (a4)], p. 7**: for `m ≥ 2`, `0 ≤ s ≤ m`, `dim H^s_k = d(k, m, s)`. -/
theorem lemma_3_a4 (hm : 2 ≤ m) {s : ℕ} (hs : s ≤ m) (k : ℕ) :
    (Module.finrank ℝ (hodgeDeRhamSubmodule m s k) : ℝ) = hodgeDeRhamDim k m s :=
  finrank_hodgeDeRhamSubmodule hm hs k

/-- **[DLS11, Lemma 3 (b)], p. 7**: `U^s_k ≃ H^{s−1}_{k−1}` for `1 ≤ s ≤ m`, `k ≥ 1`, and
`U^0_k = 0`. -/
theorem lemma_3_b {s k : ℕ} :
    (1 ≤ s → s ≤ m → 1 ≤ k →
      Nonempty (hodgeUSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m (s - 1) (k - 1))) ∧
    hodgeUSubmodule m 0 k = ⊥ :=
  ⟨fun hs hsm hk => ⟨(hodgeUEquiv hs hsm hk).symm⟩, hodgeUSubmodule_zero_left k⟩

/-- **[DLS11, Lemma 3 (c)], p. 7**: `V^s_k ≃ H^{s+1}_{k−1}` for `k ≥ 1`, and `V^m_k = 0`. -/
theorem lemma_3_c {s k : ℕ} :
    (1 ≤ k → Nonempty (hodgeVSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m (s + 1) (k - 1))) ∧
    hodgeVSubmodule m m k = ⊥ :=
  ⟨fun hk => ⟨(hodgeVEquiv hk).symm⟩, hodgeVSubmodule_top_eq_bot⟩

/-- **[DLS11, Lemma 3 (d)], p. 7**: `W^s_k ≃ H^s_{k−2}` for `1 ≤ s ≤ m − 1`, `k ≥ 2`;
`W^s_1 = W^0_k = W^m_k = 0`. -/
theorem lemma_3_d {s k : ℕ} :
    (1 ≤ s → s + 1 ≤ m → 2 ≤ k →
      Nonempty (hodgeWSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m s (k - 2))) ∧
    hodgeWSubmodule m s 1 = ⊥ ∧ hodgeWSubmodule m 0 k = ⊥ ∧ hodgeWSubmodule m m k = ⊥ :=
  ⟨fun hs hsm hk => ⟨(hodgeWEquiv hs hsm hk).symm⟩, hodgeWSubmodule_of_lt (by norm_num),
    hodgeWSubmodule_eq_bot (Or.inl rfl), hodgeWSubmodule_eq_bot (Or.inr rfl)⟩

/-- **[DLS11, §3 and Theorem 2], p. 6**: for `m ≥ 1`, every `H^s_k` is an irreducible
`O(m)`-module under `(A·P)(x) = Λ(A) P(A⁻¹x)`. -/
theorem theorem_2_irreducible (hm : 1 ≤ m) {s k : ℕ} {V : Submodule ℝ (CliffordPolynomial m)}
    (hV : V ≤ hodgeDeRhamSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule m s k :=
  hodgeDeRham_eq_bot_or_eq_of_invariant' hm hV hinv

/-- **[DLS11, §3, before Theorem 2], p. 6**: the nonzero `O(m)`-modules `H^s_k` are mutually
inequivalent: an `O(m)`-equivariant linear isomorphism `H^s_k ≅ H^{s'}_{k'}` between nonzero ones
forces `(s, k) = (s', k')`. -/
theorem section_3_inequivalent (hm : 1 ≤ m) {s k s' k' : ℕ}
    (hne : hodgeDeRhamSubmodule m s k ≠ ⊥) (hne' : hodgeDeRhamSubmodule m s' k' ≠ ⊥)
    (e : hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m s' k')
    (he : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (e P)) :
    s = s' ∧ k = k' :=
  hodgeDeRham_inequivalent' hm hne hne' e he

/-- **[DLS11, Theorem 2 (a1)], p. 6**: `O(m)` acts trivially on `H^0_0` (`V(λ₀₀, 1)`) and by
`det` on `H^m_0` (`V(λ₀₀, −1)`). -/
theorem theorem_2_a1_action (A : Matrix.orthogonalGroup (Fin m) ℝ) {P Q : CliffordPolynomial m}
    (hP : P ∈ hodgeDeRhamSubmodule m 0 0) (hQ : Q ∈ hodgeDeRhamSubmodule m m 0) :
    formOrthogonalAction A P = P ∧
      formOrthogonalAction A Q = (A : Matrix (Fin m) (Fin m) ℝ).det • Q :=
  ⟨formOrthogonalAction_of_mem_hodgeDeRham_zero_zero A hP,
    formOrthogonalAction_of_mem_hodgeDeRham_self_zero A hQ⟩

/-- **[DLS11, Theorem 2 (a2), (a3)], p. 6**, the sign `ε`: the Hodge star is a linear isomorphism
`H^s_k ≅ H^{m−s}_k` with `⋆(A·P) = det A · A·(⋆P)`, so `H^{m−s}_k ≅ H^s_k ⊗ det`. -/
theorem theorem_2_hodge_star {s : ℕ} (hs : s ≤ m) (k : ℕ) (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : hodgeDeRhamSubmodule m s k) :
    (hodgeStarEquiv hs k ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) =
      (A : Matrix (Fin m) (Fin m) ℝ).det • formOrthogonalAction A (hodgeStarEquiv hs k P) :=
  hodgeStarEquiv_formOrthogonalAction hs k A P

/-- **[DLS11, Theorem 2 (a2), (a3)], p. 6**, the highest weight `λ^s_k = (k + 1, 1, …, 1, 0, …, 0)`
(`s` nonzero entries), `1 ≤ s ≤ m/2`: `H^s_k` contains `w = (x₀ + i x₁)^k (e₀ + i e₁) ⋯
(e_{2s−2} + i e_{2s−1})` (as `(Re w, Im w) = hodgeHighestWeight m s k`, `Re w ≠ 0`), and the rotor
of the plane `(e_{2l}, e_{2l+1})` multiplies `w` by `e^{−i λ_l t}`. -/
theorem theorem_2_highest_weight_vector {s : ℕ} (hs : 1 ≤ s) (hsm : 2 * s ≤ m) (k : ℕ) :
    ((hodgeHighestWeight m s k).1 ∈ hodgeDeRhamSubmodule m s k ∧
      (hodgeHighestWeight m s k).2 ∈ hodgeDeRhamSubmodule m s k) ∧
    (hodgeHighestWeight m s k).1 ≠ 0 ∧
    ∀ {i j : Fin m} {l : ℕ}, i.val = 2 * l → j.val = 2 * l + 1 → ∀ (hij : i ≠ j) (t : ℝ),
      spinConj (spinRotor hij t) (hodgeHighestWeight m s k).1 =
          Real.cos (hodgeWeight s k l * t) • (hodgeHighestWeight m s k).1 +
            Real.sin (hodgeWeight s k l * t) • (hodgeHighestWeight m s k).2 ∧
        spinConj (spinRotor hij t) (hodgeHighestWeight m s k).2 =
          Real.cos (hodgeWeight s k l * t) • (hodgeHighestWeight m s k).2 -
            Real.sin (hodgeWeight s k l * t) • (hodgeHighestWeight m s k).1 :=
  ⟨hodgeHighestWeight_mem_hodgeDeRham hs hsm, hodgeHighestWeight_fst_ne_zero hs hsm k,
    fun hi hj hij t => spinConj_spinRotor_hodgeHighestWeight hi hj hij s k t⟩

/-- **[DLS11, Theorem 2 (a2), (a3)], p. 6**, `w` is a highest weight vector: the positive root
vectors `E_{ε_a + ε_b} = Ω(ν_a, ν_b)`, `E_{ε_a − ε_b} = Ω(ν_a, ν̄_b)` (`a < b`) and, for `m` odd,
`E_{ε_a} = Ω(ν_a, e_{m−1})` of the infinitesimal rotations `Ω_{ij}` kill `w`. -/
theorem theorem_2_highest_weight_raising {s k a b : ℕ} {i₀ i₁ j₀ j₁ : Fin m}
    (hi₀ : i₀.val = 2 * a) (hi₁ : i₁.val = 2 * a + 1) (hj₀ : j₀.val = 2 * b)
    (hj₁ : j₁.val = 2 * b + 1) :
    complexPairApply (hodgeRaisingSum i₀ i₁ j₀ j₁) (hodgeHighestWeight m s k) = 0 ∧
    (a < b → complexPairApply (hodgeRaisingDiff i₀ i₁ j₀ j₁) (hodgeHighestWeight m s k) = 0) ∧
    ∀ e : Fin m, 2 * s ≤ e.val → 2 ≤ e.val →
      complexPairApply (hodgeRaisingShort i₀ i₁ e) (hodgeHighestWeight m s k) = 0 :=
  ⟨complexPairApply_hodgeRaisingSum hi₀ hi₁ hj₀ hj₁ s k, fun hab =>
    complexPairApply_hodgeRaisingDiff hab hi₀ hi₁ hj₀ hj₁ s k,
    fun _ he he' => complexPairApply_hodgeRaisingShort hi₀ hi₁ he he' k⟩

/-- **[DLS11, Lemma 3], p. 7**: for `m ≥ 1`, `U^s_k`, `V^s_k`, `W^s_k` are irreducible
`O(m)`-modules. -/
theorem lemma_3_irreducible (hm : 1 ≤ m) {s k : ℕ} {V : Submodule ℝ (CliffordPolynomial m)}
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    (V ≤ hodgeUSubmodule m s k → V = ⊥ ∨ V = hodgeUSubmodule m s k) ∧
    (V ≤ hodgeVSubmodule m s k → V = ⊥ ∨ V = hodgeVSubmodule m s k) ∧
    (V ≤ hodgeWSubmodule m s k → V = ⊥ ∨ V = hodgeWSubmodule m s k) :=
  ⟨fun h => hodgeUSubmodule_eq_bot_or_eq_of_invariant hm h hinv,
    fun h => hodgeVSubmodule_eq_bot_or_eq_of_invariant hm h hinv,
    fun h => hodgeWSubmodule_eq_bot_or_eq_of_invariant hm h hinv⟩

/-! ### §4 -/

/-- **[DLS11, Theorem 3 (a)], p. 8, with the proof's displays, p. 9**:
`U^s_k ≃ Ker^s_k dd*/Ker^s_k d*` and `V^s_k ≃ Ker^s_k d*d/Ker^s_k d`, as the complements
`Ker^s_k dd* = Ker^s_k d* ⊕ U^s_k` and `Ker^s_k d*d = Ker^s_k d ⊕ V^s_k`. -/
theorem theorem_3_a {s k : ℕ} :
    (formKernel m s k (diracInnerOn univ) ⊔ hodgeUSubmodule m s k =
        formKernel m s k (diracOuterOn (univ : Finset (Fin m)) * diracInnerOn univ) ∧
      Disjoint (formKernel m s k (diracInnerOn univ)) (hodgeUSubmodule m s k)) ∧
    (formKernel m s k (diracOuterOn univ) ⊔ hodgeVSubmodule m s k =
        formKernel m s k (diracInnerOn (univ : Finset (Fin m)) * diracOuterOn univ) ∧
      Disjoint (formKernel m s k (diracOuterOn univ)) (hodgeVSubmodule m s k)) :=
  ⟨formKernel_dd_eq, formKernel_dd'_eq⟩

/-- **[DLS11, Theorem 3 (b)], p. 8**: `W^s_k ≃ Ker^s_k Δ/(Ker^s_k dd* ∩ Ker^s_k d*d)`, as the
complement `Ker^s_k Δ = (Ker^s_k dd* ∩ Ker^s_k d*d) ⊕ W^s_k`. -/
theorem theorem_3_b {s k : ℕ} :
    formKernel m s k (diracOuterOn (univ : Finset (Fin m)) * diracInnerOn univ) ⊓
        formKernel m s k (diracInnerOn (univ : Finset (Fin m)) * diracOuterOn univ) ⊔
          hodgeWSubmodule m s k = harmonicFormSubmodule m s k ∧
      Disjoint (formKernel m s k (diracOuterOn (univ : Finset (Fin m)) * diracInnerOn univ) ⊓
        formKernel m s k (diracInnerOn (univ : Finset (Fin m)) * diracOuterOn univ))
          (hodgeWSubmodule m s k) :=
  harmonicForm_eq_sup_hodgeW

/-- **[DLS11, Theorem 3 (c)], p. 8**: `Ker dd* ∩ Ker d = H ⊕ U` and `Ker d*d ∩ Ker d* = H ⊕ V`. -/
theorem theorem_3_c {s k : ℕ} :
    (formKernel m s k (diracOuterOn univ * diracInnerOn univ) ⊓ formKernel m s k (diracOuterOn univ) =
        hodgeDeRhamSubmodule m s k ⊔ hodgeUSubmodule m s k ∧
      Disjoint (hodgeDeRhamSubmodule m s k) (hodgeUSubmodule m s k)) ∧
    (formKernel m s k (diracInnerOn univ * diracOuterOn univ) ⊓ formKernel m s k (diracInnerOn univ) =
        hodgeDeRhamSubmodule m s k ⊔ hodgeVSubmodule m s k ∧
      Disjoint (hodgeDeRhamSubmodule m s k) (hodgeVSubmodule m s k)) :=
  ⟨formKernel_dd_inf_d, formKernel_dd'_inf_d'⟩

/-- **[DLS11, Theorem 3 (d)], p. 8**: `Ker dd* ∩ Ker d*d = H ⊕ U ⊕ V`. -/
theorem theorem_3_d {s k : ℕ} :
    formKernel m s k (diracOuterOn univ * diracInnerOn univ) ⊓
        formKernel m s k (diracInnerOn univ * diracOuterOn univ) =
      hodgeDeRhamSubmodule m s k ⊔ hodgeUSubmodule m s k ⊔ hodgeVSubmodule m s k :=
  formKernel_dd_inf_dd'

/-- **[DLS11, §4], p. 8**, the Fischer decomposition of forms: for `m ≥ 1`,
`P^s_k = ⨁_{j ≤ k/2} r^{2j} Ker^s_{k−2j} Δ`. -/
theorem section_4_fischer (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) :
    ∃ g : ℕ → CliffordPolynomial m,
      (∀ j ∈ range (k / 2 + 1), g j ∈ harmonicFormSubmodule m s (k - 2 * j)) ∧
        P = ∑ j ∈ range (k / 2 + 1), polynomialRadiusPower j (g j) :=
  exists_formFischer hm hP

/-- **[DLS11, (7)], p. 8**: for `m ≥ 1`,
`P^s_k = H^s_k ⊕ ⨁_j r^{2j}U^s_{k−2j} ⊕ ⨁_j r^{2j}V^s_{k−2j} ⊕ ⨁_j r^{2j}Z^s_{k−2j}`,
`Z^s_k = r²H^s_{k−2} ⊕ W^s_k`: every `P` decomposes. -/
theorem equation_7 (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formPolynomials m s k) :
    ∃ h ∈ hodgeDeRhamSubmodule m s k, ∃ u v z : ℕ → CliffordPolynomial m,
      (∀ j, u j ∈ radialFormPiece (hodgeUSubmodule m s (k - 2 * j)) j) ∧
      (∀ j, v j ∈ radialFormPiece (hodgeVSubmodule m s (k - 2 * j)) j) ∧
      (∀ j, z j ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j) ∧
      P = h + ∑ j ∈ range (k / 2 + 1), (u j + v j + z j) :=
  exists_hodgeFischer hm hP

/-- **[DLS11, (7)], p. 8**: the sum is direct. -/
theorem equation_7_direct (hm : 0 < m) {s k : ℕ} {h : CliffordPolynomial m}
    {u v z : ℕ → CliffordPolynomial m} (hh : h ∈ hodgeDeRhamSubmodule m s k)
    (hu : ∀ j, u j ∈ radialFormPiece (hodgeUSubmodule m s (k - 2 * j)) j)
    (hv : ∀ j, v j ∈ radialFormPiece (hodgeVSubmodule m s (k - 2 * j)) j)
    (hz : ∀ j, z j ∈ radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j)
    (h0 : h + ∑ j ∈ range (k / 2 + 1), (u j + v j + z j) = 0) :
    h = 0 ∧ ∀ j ∈ range (k / 2 + 1), u j = 0 ∧ v j = 0 ∧ z j = 0 :=
  hodgeFischer_unique hm hh hu hv hz h0

/-- **[DLS11, Lemma 4 (a)], p. 8**: for `m ≥ 1`, `1 ≤ s ≤ m − 1`, `2j + 2 ≤ k`,
`r^{2j}Z^s_{k−2j} = X^s_{k,j} ⊕ Y^s_{k,j}` and `X^s_{k,j} ≃ Y^s_{k,j} ≃ H^s_{k−2−2j}`. -/
theorem lemma_4_a (hm : 0 < m) {s k j : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 2 * j + 2 ≤ k) :
    (hodgeXSubmodule m s k j ⊔ hodgeYSubmodule m s k j =
        radialFormPiece (hodgeZSubmodule m s (k - 2 * j)) j ∧
      Disjoint (hodgeXSubmodule m s k j) (hodgeYSubmodule m s k j)) ∧
    Nonempty (hodgeXSubmodule m s k j ≃ₗ[ℝ] hodgeDeRhamSubmodule m s (k - 2 - 2 * j)) ∧
    Nonempty (hodgeYSubmodule m s k j ≃ₗ[ℝ] hodgeDeRhamSubmodule m s (k - 2 - 2 * j)) := by
  rw [show k - 2 - 2 * j = k - 2 * j - 2 by omega]
  exact ⟨hodgeX_sup_hodgeY hm hs hsm hk, ⟨(hodgeXEquiv hm hs hsm hk).symm⟩,
    ⟨(hodgeYEquiv hm hs hsm hk).symm⟩⟩

/-- **[DLS11, Lemma 4 (a)] as printed fails for `s = 0`**: for `m ≥ 2`, `X^0_{2,0}` is not
isomorphic to `H^0_{2−2−0} = H^0_0`. -/
theorem lemma_4_a_printed (hm : 2 ≤ m) :
    ¬ Nonempty (hodgeDeRhamSubmodule m 0 (2 - 2 * 0 - 2) ≃ₗ[ℝ] hodgeXSubmodule m 0 2 0) :=
  not_nonempty_hodgeDeRham_equiv_hodgeX hm

/-- **[DLS11, Lemma 4 (b)], p. 8, one inclusion**: for `m ≥ 1`, every element of `Ker^s_k d` lies in
`H^s_k ⊕ ⨁_j r^{2j}U^s_{k−2j} ⊕ ⨁_j X^s_{k,j}` (direct by `equation_7_direct`). -/
theorem lemma_4_b (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formKernel m s k (diracOuterOn univ)) :
    ∃ h ∈ hodgeDeRhamSubmodule m s k, ∃ u x : ℕ → CliffordPolynomial m,
      (∀ j, u j ∈ radialFormPiece (hodgeUSubmodule m s (k - 2 * j)) j) ∧
      (∀ j, x j ∈ hodgeXSubmodule m s k j) ∧ P = h + ∑ j ∈ range (k / 2 + 1), (u j + x j) :=
  exists_kernel_diracOuterOn hm hP

/-- **[DLS11, Lemma 4 (c)], p. 8, one inclusion**: for `m ≥ 1`, every element of `Ker^s_k d*` lies in
`H^s_k ⊕ ⨁_j r^{2j}V^s_{k−2j} ⊕ ⨁_j Y^s_{k,j}` (direct by `equation_7_direct`). -/
theorem lemma_4_c (hm : 0 < m) {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ formKernel m s k (diracInnerOn univ)) :
    ∃ h ∈ hodgeDeRhamSubmodule m s k, ∃ v y : ℕ → CliffordPolynomial m,
      (∀ j, v j ∈ radialFormPiece (hodgeVSubmodule m s (k - 2 * j)) j) ∧
      (∀ j, y j ∈ hodgeYSubmodule m s k j) ∧ P = h + ∑ j ∈ range (k / 2 + 1), (v j + y j) :=
  exists_kernel_diracInnerOn hm hP

end CliffordAnalysis.DLS11
