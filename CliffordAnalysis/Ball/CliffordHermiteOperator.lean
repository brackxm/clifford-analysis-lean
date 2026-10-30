/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Ball.CliffordGegenbauerOperator
public import CliffordAnalysis.Spherical.HermiteCompleteness
public import CliffordAnalysis.Spherical.HermiteNorm

/-!
# `∂`, `D₊ ∂` and `∂ D₊` as operators on `L²(ℝⁿ; e^{−|x|²/2} dx)`

The operator-theoretic Remark after Theorem 6 of [DSS92, III.1.2.3, p. 307], on the Hilbert sum
`L² = L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n}) = ⨁̂_{(s,k)} H_s(M_k)` of
`Spherical/HermiteCompleteness.lean` (`0 < n`), with the coefficients of
[DSS92, III.1.2.3, Corollary to Theorem 3, p. 305]. Here `D₊ = ∂ − x` [DSS92, III.1.2.2, p. 304]
(`hermiteCreationLinearMap`), `H_s(M) = (−D₊)ˢ M` (`cliffordHermite`) and `C(s) = C(s, n, k)` is
`positionPowerDiracConstant n k s`: `s` for even `s`, `s + n + 2k − 1` for odd `s`
[DSS92, III.1.2.3, Remark (3), p. 306]. The module lies in `Ball/` because it reuses the
operator tools of `Ball/CliffordGegenbauerOperator.lean`.

## Main results

* **`∂` and its adjoint**: `diracHermiteL2` and `hermiteCreationL2`, `∂` and `D₊` on the
  polynomial classes, are densely defined (`dense_diracHermiteL2_domain`), formally adjoint,
  `(∂f, g) = (f, D₊g)` (`isFormalAdjoint_diracHermiteL2`, from [DSS92, III.1.2.2,
  Proposition 1, p. 304]), so `∂† ⊇ D₊` (`hermiteCreationL2_le_adjoint_diracHermiteL2`) and `∂` is
  closable (`isClosable_diracHermiteL2`); on the basis, `∂ H_{s+1}(M) = −C(s + 1) H_s(M)`
  (`cliffordHermite_succ_mem_graph_diracHermiteL2`) and `D₊ H_s(M) = −H_{s+1}(M)`
  (`cliffordHermite_mem_graph_hermiteCreationL2`).
* **`D₊ ∂`**: the diagonal operator `hermiteOperatorL2` of `Spherical/HermiteCompleteness.lean`,
  eigenvalue `C(s)` on `H_s(M_k)`, is the closure of `D₊ ∂` on the polynomial classes
  (`closure_polynomialOperator_hermitePolynomialOperator`); it is self-adjoint and nonnegative
  (`isSelfAdjoint_hermiteOperatorL2`, `inner_hermiteOperatorL2_self_nonneg`; on polynomials
  `⟪D₊ ∂ P, P⟫ = ‖∂P‖²`, `inner_cliffordGaussianL2Realize_hermitePolynomialOperator`); its
  eigenvalues are exactly the `C(s)` with `M_k ≠ 0`
  (`exists_mem_graph_hermiteOperatorL2_smul_iff`), and the eigenvectors are complete.
* **Multiplicities** (not stated in the source): for `n ≥ 2` an eigenvalue `c` of `D₊ ∂` has
  finite multiplicity iff `c` is not an even natural number
  (`exists_finiteDimensional_eigenvectors_hermiteOperatorL2_iff`): `C(2p) = 2p` for every `k`.
* **`∂ D₊`** (not stated in the source; the counterpart of [DSS92, III.1.1.5, Remark (2) after
  Theorem 3, p. 303]): `hermiteDualOperatorL2`, eigenvalue `C(s + 1)` on `H_s(M_k)`, is the
  closure of `∂ D₊` on the polynomial classes
  (`closure_polynomialOperator_hermiteDualPolynomialOperator`), self-adjoint and nonnegative
  (`⟪∂ D₊ P, P⟫ = ‖D₊P‖²`); the closure of `∂ D₊ − D₊ ∂` is self-adjoint
  (`isSelfAdjoint_closure_polynomialOperator_hermite_sub`) with eigenvalue `n + 2k` (`s` even)
  and `2 − n − 2k` (`s` odd) (`positionPowerDiracConstant_succ_sub`).
* **Corollary to Theorem 3**: `p(x) M = ∑ aⱼ H_j(M)` gives
  `aⱼ = ⟪H_j(M), p(x) M⟫ / ‖H_j(M)‖²` (`eq_inner_div_norm_sq_cliffordHermite`).

## Comparison with the source

The source's `m` is `n` here and its order `n` is `s`; its weight `e^{x²/2}` is `e^{−|x|²/2}`,
`x² = −|x|²`. It works in the right Hilbert `C_m`-module with the Clifford-valued inner product;
here, as in `Spherical/HermiteCompleteness.lean`, `L²` is the real Hilbert space of the scalar
part. The source obtains `∂` densely defined from the orthonormal basis `T_{s,k}^i`; here `∂` is
taken on the polynomials, which contain that basis. The source takes the closure of `∂`, puts
`D₊ := ∂†` and asserts that `D₊ ∂` is a nonnegative self-adjoint operator with pure point
spectrum `{C(s, n, k)}`; here `D₊ ∂` is taken on the polynomials, and its closure is shown to be
the diagonal operator, which is self-adjoint — `∂̄† ∂̄` itself (von Neumann's theorem) is not
formed. "Pure point spectrum" is rendered as: the eigenvalues are exactly the `C(s)` with
`M_k ≠ 0` and the eigenvectors span a dense subspace; the spectrum of an unbounded operator
(resolvent set) is not defined in mathlib and is not treated. The source's Corollary to Theorem 3
asserts unique coefficients; here they are given by the inner product, which proves uniqueness.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter

open scoped LinearPMap

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The creation operator `D₊ = ∂ − x` on polynomials -/

variable (n) in
/-- **`D₊ = ∂ − x`** on Clifford polynomials [DSS92, III.1.2.2, p. 304], the source's `D₊`; it is
`−(x − ∂)`, `cliffordHermiteStep` being `x − ∂`. -/
def hermiteCreationLinearMap : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  polynomialDiracLinearMap - polynomialPositionLinearMap

theorem hermiteCreationLinearMap_apply (P : CliffordPolynomial n) :
    hermiteCreationLinearMap n P = polynomialDirac P - polynomialPosition P := by
  simp [hermiteCreationLinearMap, polynomialDiracLinearMap_apply, polynomialPosition]

/-- **`D₊ H_s(P) = −H_{s+1}(P)`** [DSS92, III.1.2.3, Theorem 2 (i), p. 305], for every
polynomial `P`. -/
theorem hermiteCreationLinearMap_cliffordHermite (s : ℕ) (P : CliffordPolynomial n) :
    hermiteCreationLinearMap n (cliffordHermite s P) = -cliffordHermite (s + 1) P := by
  rw [hermiteCreationLinearMap_apply, cliffordHermite_succ, neg_sub]

/-! ## `∂` and `D₊` on `L²(ℝⁿ; e^{−|x|²/2} dx)` -/

/-- The Clifford polynomials have dense range in `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`
(`topologicalClosure_range_cliffordGaussianL2Realize`). -/
theorem denseRange_cliffordGaussianL2Realize : DenseRange (cliffordGaussianL2Realize n) := by
  have h := Submodule.dense_iff_topologicalClosure_eq_top.2
    (topologicalClosure_range_cliffordGaussianL2Realize (n := n))
  rwa [LinearMap.coe_range] at h

/-- **`⟪∂P, Q⟫ = ⟪P, D₊Q⟫`** in `L²`, from `⟨D₊Q, P⟩ = ⟨Q, ∂P⟩`
(`hermiteInner_dirac_sub_position`, [DSS92, III.1.2.2, Proposition 1, p. 304]). -/
theorem inner_cliffordGaussianL2Realize_polynomialDirac (P Q : CliffordPolynomial n) :
    inner ℝ (cliffordGaussianL2Realize n (polynomialDirac P)) (cliffordGaussianL2Realize n Q) =
      inner ℝ (cliffordGaussianL2Realize n P)
        (cliffordGaussianL2Realize n (hermiteCreationLinearMap n Q)) := by
  rw [real_inner_comm, inner_cliffordGaussianL2Realize, hermiteCreationLinearMap_apply,
    ← hermiteInner_dirac_sub_position, ← inner_cliffordGaussianL2Realize]
  exact real_inner_comm _ _

/-- `⟪D₊P, Q⟫ = ⟪P, ∂Q⟫` in `L²`. -/
theorem inner_cliffordGaussianL2Realize_hermiteCreationLinearMap (P Q : CliffordPolynomial n) :
    inner ℝ (cliffordGaussianL2Realize n (hermiteCreationLinearMap n P))
        (cliffordGaussianL2Realize n Q) =
      inner ℝ (cliffordGaussianL2Realize n P)
        (cliffordGaussianL2Realize n (polynomialDirac Q)) := by
  rw [real_inner_comm, ← inner_cliffordGaussianL2Realize_polynomialDirac]
  exact real_inner_comm _ _

variable (n) in
/-- **The Dirac operator `∂` on `L²(ℝⁿ; e^{−|x|²/2} dx)`** on the polynomial classes
[DSS92, III.1.2.3, Remark after Theorem 6, p. 307]. -/
def diracHermiteL2 : CliffordGaussianL2 n →ₗ.[ℝ] CliffordGaussianL2 n :=
  polynomialOperator (cliffordGaussianL2Realize n) (cliffordGaussianL2Realize n)
    polynomialDiracLinearMap

variable (n) in
/-- **The creation operator `D₊ = ∂ − x` on `L²(ℝⁿ; e^{−|x|²/2} dx)`** on the polynomial
classes. -/
def hermiteCreationL2 : CliffordGaussianL2 n →ₗ.[ℝ] CliffordGaussianL2 n :=
  polynomialOperator (cliffordGaussianL2Realize n) (cliffordGaussianL2Realize n)
    (hermiteCreationLinearMap n)

/-- `∂` is well defined on the classes: `P = 0` in `L²` gives `∂P = 0` in `L²`. -/
theorem diracHermiteL2_wellDefined (P : CliffordPolynomial n)
    (hP : cliffordGaussianL2Realize n P = 0) :
    cliffordGaussianL2Realize n (polynomialDiracLinearMap P) = 0 :=
  polynomialOperator_wellDefined denseRange_cliffordGaussianL2Realize
    (L' := hermiteCreationLinearMap n) (fun P Q => by
      rw [polynomialDiracLinearMap_apply]
      exact inner_cliffordGaussianL2Realize_polynomialDirac P Q) P hP

/-- `D₊` is well defined on the classes. -/
theorem hermiteCreationL2_wellDefined (P : CliffordPolynomial n)
    (hP : cliffordGaussianL2Realize n P = 0) :
    cliffordGaussianL2Realize n (hermiteCreationLinearMap n P) = 0 :=
  polynomialOperator_wellDefined denseRange_cliffordGaussianL2Realize
    (L' := polynomialDiracLinearMap) (fun P Q => by
      rw [polynomialDiracLinearMap_apply]
      exact inner_cliffordGaussianL2Realize_hermiteCreationLinearMap P Q) P hP

/-- `∂` sends the class of `P` to the class of `∂P`. -/
theorem mem_graph_diracHermiteL2 (P : CliffordPolynomial n) :
    (cliffordGaussianL2Realize n P, cliffordGaussianL2Realize n (polynomialDirac P)) ∈
      (diracHermiteL2 n).graph := by
  rw [← polynomialDiracLinearMap_apply]
  exact mem_graph_polynomialOperator diracHermiteL2_wellDefined P

/-- `D₊` sends the class of `P` to the class of `D₊P`. -/
theorem mem_graph_hermiteCreationL2 (P : CliffordPolynomial n) :
    (cliffordGaussianL2Realize n P, cliffordGaussianL2Realize n (hermiteCreationLinearMap n P)) ∈
      (hermiteCreationL2 n).graph :=
  mem_graph_polynomialOperator hermiteCreationL2_wellDefined P

/-- **`∂` is densely defined** (the polynomials are dense). -/
theorem dense_diracHermiteL2_domain :
    Dense ((diracHermiteL2 n).domain : Set (CliffordGaussianL2 n)) := by
  rw [diracHermiteL2, polynomialOperator_domain, LinearMap.coe_range]
  exact denseRange_cliffordGaussianL2Realize

/-- **`D₊` is densely defined.** -/
theorem dense_hermiteCreationL2_domain :
    Dense ((hermiteCreationL2 n).domain : Set (CliffordGaussianL2 n)) := by
  rw [hermiteCreationL2, polynomialOperator_domain, LinearMap.coe_range]
  exact denseRange_cliffordGaussianL2Realize

/-- **`(∂f, g) = (f, D₊g)`** [DSS92, III.1.2.3, Remark after Theorem 6, p. 307, from
III.1.2.2, Proposition 1, p. 304]: `D₊` is a formal adjoint of `∂`. -/
theorem isFormalAdjoint_diracHermiteL2 :
    (diracHermiteL2 n).IsFormalAdjoint (hermiteCreationL2 n) :=
  isFormalAdjoint_polynomialOperator diracHermiteL2_wellDefined hermiteCreationL2_wellDefined
    fun P Q => by
      rw [polynomialDiracLinearMap_apply]
      exact inner_cliffordGaussianL2Realize_polynomialDirac P Q

/-- **The adjoint of `∂` extends `D₊`** [DSS92, III.1.2.3, Remark after Theorem 6, p. 307]; in
particular `∂†` is densely defined. -/
theorem hermiteCreationL2_le_adjoint_diracHermiteL2 : hermiteCreationL2 n ≤ (diracHermiteL2 n)† :=
  isFormalAdjoint_diracHermiteL2.le_adjoint dense_diracHermiteL2_domain

/-- The adjoint of `D₊` extends `∂`. -/
theorem diracHermiteL2_le_adjoint_hermiteCreationL2 : diracHermiteL2 n ≤ (hermiteCreationL2 n)† :=
  isFormalAdjoint_diracHermiteL2.symm.le_adjoint dense_hermiteCreationL2_domain

/-- **`∂` extends to a closed, densely defined operator in `L²(ℝⁿ; e^{−|x|²/2} dx)`**
[DSS92, III.1.2.3, Remark after Theorem 6, p. 307]: it is closable, its closure lying in the
closed operator `D₊†`. -/
theorem isClosable_diracHermiteL2 : (diracHermiteL2 n).IsClosable :=
  isClosable_of_isFormalAdjoint isFormalAdjoint_diracHermiteL2 dense_hermiteCreationL2_domain

/-- `D₊` is closable as well. -/
theorem isClosable_hermiteCreationL2 : (hermiteCreationL2 n).IsClosable :=
  isClosable_of_isFormalAdjoint isFormalAdjoint_diracHermiteL2.symm dense_diracHermiteL2_domain

/-- **`∂ H_{s+1}(M) = −C(s + 1) H_s(M)`** in `L²`, for `M` homogeneous monogenic of degree `k`
([DSS92, III.1.2.3, Remark (2), p. 306, and the Remark after Theorem 6, p. 307]; the polynomial
identity is `polynomialDirac_cliffordHermite_succ`). -/
theorem cliffordHermite_succ_mem_graph_diracHermiteL2 (s : ℕ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    (cliffordGaussianL2Realize n (cliffordHermite (s + 1) M),
      -(positionPowerDiracConstant n k (s + 1) •
        cliffordGaussianL2Realize n (cliffordHermite s M))) ∈ (diracHermiteL2 n).graph := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have h := mem_graph_diracHermiteL2 (cliffordHermite (s + 1) M)
  rwa [polynomialDirac_cliffordHermite_succ hMh hMm, map_neg, map_smul] at h

/-- **`D₊ H_s(P) = −H_{s+1}(P)`** in `L²` [DSS92, III.1.2.3, Theorem 2 (i), p. 305]. -/
theorem cliffordHermite_mem_graph_hermiteCreationL2 (s : ℕ) (P : CliffordPolynomial n) :
    (cliffordGaussianL2Realize n (cliffordHermite s P),
      -cliffordGaussianL2Realize n (cliffordHermite (s + 1) P)) ∈ (hermiteCreationL2 n).graph := by
  have h := mem_graph_hermiteCreationL2 (cliffordHermite s P)
  rwa [hermiteCreationLinearMap_cliffordHermite, map_neg] at h

/-! ## Diagonal operators on `⨁̂ H_s(M_k)` -/

variable (n) in
/-- The diagonal operator on `L² = ⨁̂ H_s(M_k)` with eigenvalue `μ(s, k)` on `H_s(M_k)`. -/
def hermiteDiagonalL2 (μ : ℕ × ℕ → ℝ) : CliffordGaussianL2 n →ₗ.[ℝ] CliffordGaussianL2 n :=
  diagonalOperator (cliffordHermiteL2_orthogonalFamily (n := n)) μ

/-- `D₊ ∂ = hermiteDiagonalL2 C`. -/
theorem hermiteOperatorL2_eq_hermiteDiagonalL2 :
    hermiteOperatorL2 n = hermiteDiagonalL2 n fun i => positionPowerDiracConstant n i.2 i.1 :=
  rfl

/-- The diagonal operator is self-adjoint, `n ≥ 1` (`isSelfAdjoint_diagonalOperator`). -/
theorem isSelfAdjoint_hermiteDiagonalL2 (hn : 0 < n) (μ : ℕ × ℕ → ℝ) :
    IsSelfAdjoint (hermiteDiagonalL2 n μ) :=
  isSelfAdjoint_diagonalOperator μ (cliffordHermiteL2_isHilbertSum hn)

/-- The diagonal operator multiplies `H_s(M)`, `M ∈ M_k`, by `μ(s, k)`. -/
theorem mem_graph_hermiteDiagonalL2 (μ : ℕ × ℕ → ℝ) (s : ℕ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    (cliffordGaussianL2Realize n (cliffordHermite s M),
      μ (s, k) • cliffordGaussianL2Realize n (cliffordHermite s M)) ∈
        (hermiteDiagonalL2 n μ).graph := by
  have hv : cliffordGaussianL2Realize n (cliffordHermite s M) ∈ cliffordHermiteL2 n (s, k) :=
    ⟨M, hM, rfl⟩
  rw [LinearPMap.mem_graph_iff]
  exact ⟨⟨_, mem_diagonalDomain_of_mem cliffordHermiteL2_orthogonalFamily μ (j := (s, k)) hv⟩,
    rfl, diagonalOperator_of_mem cliffordHermiteL2_orthogonalFamily μ (j := (s, k)) hv⟩

/-- **The polynomial operators diagonal on the `H_s(M)`**, `n ≥ 1`: if
`L H_s(M) = μ(s, k) H_s(M)` for all homogeneous monogenic `M` of degree `k`, the graph
`{(P, L P)}` lies in the graph of the diagonal operator — the `H_s(M)` span the polynomials
(`span_cliffordHermiteSet`). -/
theorem polynomialGraph_le_graph_hermiteDiagonalL2 (hn : 0 < n)
    (L : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n) (μ : ℕ × ℕ → ℝ)
    (hL : ∀ s k M, M ∈ homogeneousMonogenicSubmodule n k →
      L (cliffordHermite s M) = μ (s, k) • cliffordHermite s M) :
    polynomialGraph (cliffordGaussianL2Realize n) (cliffordGaussianL2Realize n) L ≤
      (hermiteDiagonalL2 n μ).graph := by
  set G := (cliffordGaussianL2Realize n).prod (cliffordGaussianL2Realize n ∘ₗ L)
  have h : Submodule.span ℝ (cliffordHermiteSet n) ≤ (hermiteDiagonalL2 n μ).graph.comap G := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, k, M, hM, rfl⟩
    change (cliffordGaussianL2Realize n (cliffordHermite s M),
      cliffordGaussianL2Realize n (L (cliffordHermite s M))) ∈ (hermiteDiagonalL2 n μ).graph
    rw [hL _ _ _ hM, map_smul]
    exact mem_graph_hermiteDiagonalL2 μ s hM
  rw [span_cliffordHermiteSet hn] at h
  rintro _ ⟨p, rfl⟩
  exact h Submodule.mem_top

/-- The polynomial operator `P ↦ L P` is a restriction of the diagonal operator, under the
hypothesis of `polynomialGraph_le_graph_hermiteDiagonalL2`. -/
theorem polynomialOperator_le_hermiteDiagonalL2 (hn : 0 < n)
    (L : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n) (μ : ℕ × ℕ → ℝ)
    (hL : ∀ s k M, M ∈ homogeneousMonogenicSubmodule n k →
      L (cliffordHermite s M) = μ (s, k) • cliffordHermite s M) :
    polynomialOperator (cliffordGaussianL2Realize n) (cliffordGaussianL2Realize n) L ≤
      hermiteDiagonalL2 n μ := by
  have hle := polynomialGraph_le_graph_hermiteDiagonalL2 hn L μ hL
  have hwd : ∀ p, cliffordGaussianL2Realize n p = 0 →
      cliffordGaussianL2Realize n (L p) = 0 := fun p hp =>
    (hermiteDiagonalL2 n μ).graph_fst_eq_zero_snd (x := cliffordGaussianL2Realize n p)
      (x' := cliffordGaussianL2Realize n (L p)) (hle ⟨p, rfl⟩) hp
  rw [← LinearPMap.le_graph_iff, polynomialOperator_graph hwd]
  exact hle

/-- **Essential self-adjointness**: under the hypothesis of
`polynomialGraph_le_graph_hermiteDiagonalL2`, the closure of `P ↦ L P` on the polynomial classes
is the diagonal operator (`closure_eq_diagonalOperator`). -/
theorem closure_polynomialOperator_eq_hermiteDiagonalL2 (hn : 0 < n)
    (L : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n) (μ : ℕ × ℕ → ℝ)
    (hL : ∀ s k M, M ∈ homogeneousMonogenicSubmodule n k →
      L (cliffordHermite s M) = μ (s, k) • cliffordHermite s M) :
    (polynomialOperator (cliffordGaussianL2Realize n) (cliffordGaussianL2Realize n) L).closure =
      hermiteDiagonalL2 n μ :=
  closure_eq_diagonalOperator μ (cliffordHermiteL2_isHilbertSum hn)
    (polynomialOperator_le_hermiteDiagonalL2 hn L μ hL) fun i => by
      rw [polynomialOperator_domain]
      rintro _ ⟨M, _, rfl⟩
      exact ⟨_, rfl⟩

/-- **`H_s(M) ≠ 0` in `L²`** for `M ≠ 0` homogeneous monogenic, `n ≥ 1`: its norm is positive
(`cliffordScalarCoord_hermiteInner_cliffordHermite_self_pos`). -/
theorem cliffordGaussianL2Realize_cliffordHermite_ne_zero (hn : 0 < n) (s : ℕ) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (hM0 : M ≠ 0) :
    cliffordGaussianL2Realize n (cliffordHermite s M) ≠ 0 := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  intro h
  have hpos := cliffordScalarCoord_hermiteInner_cliffordHermite_self_pos hMh hMm hn hM0 s
  rw [← inner_cliffordGaussianL2Realize, h, inner_zero_left] at hpos
  exact lt_irrefl _ hpos

/-- **The eigenvalues of `hermiteDiagonalL2 μ`**, `n ≥ 1`, are exactly the `μ(s, k)` with
`M_k ≠ 0`, with eigenvector `H_s(M)`. -/
theorem exists_mem_graph_hermiteDiagonalL2_smul_iff (hn : 0 < n) (μ : ℕ × ℕ → ℝ) (c : ℝ) :
    (∃ f ≠ 0, (f, c • f) ∈ (hermiteDiagonalL2 n μ).graph) ↔
      ∃ s k, ∃ M ∈ homogeneousMonogenicSubmodule n k, M ≠ 0 ∧ μ (s, k) = c := by
  constructor
  · rintro ⟨f, hf0, hf⟩
    obtain ⟨⟨s, k⟩, hμ, hP⟩ :=
      exists_eq_of_mem_graph_diagonalOperator_smul μ (cliffordHermiteL2_isHilbertSum hn) hf hf0
    obtain ⟨M, hM, hMf⟩ := Submodule.starProjection_apply_mem (cliffordHermiteL2 n (s, k)) f
    refine ⟨s, k, M, hM, ?_, hμ⟩
    rintro rfl
    exact hP (by rw [← hMf, map_zero])
  · rintro ⟨s, k, M, hM, hM0, rfl⟩
    exact ⟨_, cliffordGaussianL2Realize_cliffordHermite_ne_zero hn s hM hM0,
      mem_graph_hermiteDiagonalL2 μ s hM⟩

/-! ## `D₊ ∂` on `L²(ℝⁿ; e^{−|x|²/2} dx)` -/

/-- `D₊ ∂ H_s(M) = C(s) H_s(M)` (`polynomialDirac_sub_polynomialPosition_cliffordHermite`,
[DSS92, III.1.2.3, Theorem 4, p. 305]). -/
theorem hermitePolynomialOperator_cliffordHermite (s : ℕ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    hermitePolynomialOperator n (cliffordHermite s M) =
      positionPowerDiracConstant n k s • cliffordHermite s M := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  rw [hermitePolynomialOperator_apply]
  exact polynomialDirac_sub_polynomialPosition_cliffordHermite hMh hMm s

/-- **`D₊ ∂` on the polynomials is essentially self-adjoint**, `n ≥ 1`: the closure of
`P ↦ D₊ ∂ P` on the classes of Clifford polynomials is `hermiteOperatorL2`, the diagonal operator
with eigenvalue `C(s)` on `H_s(M_k)` [DSS92, III.1.2.3, Remark after Theorem 6, p. 307]. -/
theorem closure_polynomialOperator_hermitePolynomialOperator (hn : 0 < n) :
    (polynomialOperator (cliffordGaussianL2Realize n) (cliffordGaussianL2Realize n)
      (hermitePolynomialOperator n)).closure = hermiteOperatorL2 n :=
  closure_polynomialOperator_eq_hermiteDiagonalL2 hn _ _ fun s _ _ hM =>
    hermitePolynomialOperator_cliffordHermite s hM

/-- On polynomials, `⟪D₊ ∂ P, P⟫ = ‖∂P‖²`: the reason for `D₊ ∂ ≥ 0`
([DSS92, III.1.2.3, proof of Theorem 6, p. 307]). -/
theorem inner_cliffordGaussianL2Realize_hermitePolynomialOperator (P : CliffordPolynomial n) :
    inner ℝ (cliffordGaussianL2Realize n (hermitePolynomialOperator n P))
        (cliffordGaussianL2Realize n P) =
      ‖cliffordGaussianL2Realize n (polynomialDirac P)‖ ^ 2 := by
  rw [hermitePolynomialOperator_apply, ← hermiteCreationLinearMap_apply,
    inner_cliffordGaussianL2Realize_hermiteCreationLinearMap, real_inner_self_eq_norm_sq]

/-- **The point spectrum of `D₊ ∂`** [DSS92, III.1.2.3, Remark after Theorem 6, p. 307],
`n ≥ 1`: `D₊ ∂ f = c f` for some `f ≠ 0` iff `c = C(s) = C(s, n, k)` for some `s` and some `k`
with `M_k ≠ 0`. -/
theorem exists_mem_graph_hermiteOperatorL2_smul_iff (hn : 0 < n) (c : ℝ) :
    (∃ f ≠ 0, (f, c • f) ∈ (hermiteOperatorL2 n).graph) ↔
      ∃ s k, ∃ M ∈ homogeneousMonogenicSubmodule n k, M ≠ 0 ∧
        positionPowerDiracConstant n k s = c :=
  exists_mem_graph_hermiteDiagonalL2_smul_iff hn _ c

/-- `D₊ ∂ H_s(M) = C(s) H_s(M)` in `L²`. -/
theorem mem_graph_hermiteOperatorL2 (s : ℕ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    (cliffordGaussianL2Realize n (cliffordHermite s M),
      positionPowerDiracConstant n k s • cliffordGaussianL2Realize n (cliffordHermite s M)) ∈
        (hermiteOperatorL2 n).graph :=
  mem_graph_hermiteDiagonalL2 _ s hM

/-! ## The multiplicities of `D₊ ∂` -/

/-- Only finitely many `(s, k)` have `C(s) = c` when `c` is not an even natural number: even `s`
give `C(s) = s`, odd `s` give `C(s) = s + 2k + n − 1`. -/
theorem finite_setOf_positionPowerDiracConstant_eq {c : ℝ} (hc : ∀ p : ℕ, c ≠ 2 * p) :
    {i : ℕ × ℕ | positionPowerDiracConstant n i.2 i.1 = c}.Finite := by
  set N := ⌊c + 1⌋₊
  refine ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) : Finset (ℕ × ℕ)).finite_toSet).subset ?_
  rintro ⟨s, k⟩ (h : positionPowerDiracConstant n k s = c)
  unfold positionPowerDiracConstant at h
  split_ifs at h with he
  · obtain ⟨p, rfl⟩ := he
    exact absurd (by rw [← h]; push_cast; ring) (hc p)
  · have hsk : s + k ≤ N := Nat.le_floor (by
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
    omega

/-- **An eigenvalue of `D₊ ∂` that is not an even natural number has finite multiplicity**,
`n ≥ 1`: the eigenvectors lie in a finite-dimensional subspace, spanned by finitely many
`H_s(M_k)`. -/
theorem exists_finiteDimensional_eigenvectors_hermiteOperatorL2 (hn : 0 < n) {c : ℝ}
    (hc : ∀ p : ℕ, c ≠ 2 * p) :
    ∃ W : Submodule ℝ (CliffordGaussianL2 n), FiniteDimensional ℝ W ∧
      ∀ f, (f, c • f) ∈ (hermiteOperatorL2 n).graph → f ∈ W :=
  exists_finiteDimensional_of_mem_graph_diagonalOperator_smul _
    (cliffordHermiteL2_isHilbertSum hn) (finite_setOf_positionPowerDiracConstant_eq hc)

/-- **Every even natural number `2p` is an eigenvalue of `D₊ ∂` of infinite multiplicity** for
`n ≥ 2`: `D₊ ∂ H_{2p}(M) = 2p H_{2p}(M)` for every `M ∈ M_k` and every `k`, `M_k ≠ 0` for all `k`
(`finrank_homogeneousMonogenic_closedForm`), so the eigenvectors lie in no finite-dimensional
subspace. -/
theorem not_exists_finiteDimensional_eigenvectors_hermiteOperatorL2 (hn2 : 2 ≤ n) (p : ℕ) :
    ¬ ∃ W : Submodule ℝ (CliffordGaussianL2 n), FiniteDimensional ℝ W ∧
      ∀ f, (f, (2 * p : ℝ) • f) ∈ (hermiteOperatorL2 n).graph → f ∈ W := by
  rintro ⟨W, hW, hker⟩
  have hn : 0 < n := by omega
  have hM : ∀ k, ∃ M ∈ homogeneousMonogenicSubmodule n k, M ≠ 0 := fun k => by
    have hpos : 0 < Module.finrank ℝ (homogeneousMonogenicSubmodule n k) := by
      rw [finrank_homogeneousMonogenic_closedForm hn]
      exact Nat.mul_pos (Nat.pow_pos two_pos) (Nat.choose_pos (by omega))
    obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
      (M := homogeneousMonogenicSubmodule n k)).1 (by exact hpos)
    exact ⟨x, x.2, fun h => hx (Subtype.ext h)⟩
  choose M hMk hM0 using hM
  set f : ℕ → CliffordGaussianL2 n := fun k =>
    cliffordGaussianL2Realize n (cliffordHermite (2 * p) (M k))
  have hf0 : ∀ k, f k ≠ 0 := fun k =>
    cliffordGaussianL2Realize_cliffordHermite_ne_zero hn _ (hMk k) (hM0 k)
  have hfW : ∀ k, f k ∈ W := fun k => hker _ (by
    have h := mem_graph_hermiteOperatorL2 (2 * p) (hMk k)
    have hC : positionPowerDiracConstant n k (2 * p) = 2 * p := by
      simp [positionPowerDiracConstant]
    rwa [hC] at h)
  have horth : Pairwise fun k l => inner ℝ (f k) (f l) = 0 := fun k l hkl => by
    obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule _).1 (hMk k)
    obtain ⟨hNh, hNm⟩ := (mem_homogeneousMonogenicSubmodule _).1 (hMk l)
    rw [inner_cliffordGaussianL2Realize,
      hermiteInner_cliffordHermite_eq_zero hMh hMm hNh hNm (Or.inr hkl), map_zero]
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hf0 horth
  set g : ℕ → W := fun k => ⟨f k, hfW k⟩
  have hg : LinearIndependent ℝ g := LinearIndependent.of_comp W.subtype hli
  exact Module.Finite.not_linearIndependent_of_infinite g hg

/-- **The multiplicities of `D₊ ∂`**, `n ≥ 2`: an eigenvalue `c` has finite multiplicity (its
eigenvectors lie in a finite-dimensional subspace) iff `c` is not an even natural number. -/
theorem exists_finiteDimensional_eigenvectors_hermiteOperatorL2_iff (hn2 : 2 ≤ n) (c : ℝ) :
    (∃ W : Submodule ℝ (CliffordGaussianL2 n), FiniteDimensional ℝ W ∧
      ∀ f, (f, c • f) ∈ (hermiteOperatorL2 n).graph → f ∈ W) ↔ ∀ p : ℕ, c ≠ 2 * p := by
  refine ⟨fun h p hp => not_exists_finiteDimensional_eigenvectors_hermiteOperatorL2 hn2 p ?_,
    exists_finiteDimensional_eigenvectors_hermiteOperatorL2 (by omega)⟩
  rwa [← hp]

/-! ## `∂ D₊` and the difference `∂ D₊ − D₊ ∂` -/

variable (n) in
/-- `∂ D₊` on Clifford polynomials. -/
def hermiteDualPolynomialOperator : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  polynomialDiracLinearMap ∘ₗ hermiteCreationLinearMap n

/-- `∂ D₊ H_s(M) = C(s + 1) H_s(M)`: `D₊ H_s(M) = −H_{s+1}(M)` and
`∂ H_{s+1}(M) = −C(s + 1) H_s(M)` ([DSS92, III.1.2.3, Theorem 2 (i), p. 305, and Remark (2),
p. 306]). -/
theorem hermiteDualPolynomialOperator_cliffordHermite (s : ℕ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    hermiteDualPolynomialOperator n (cliffordHermite s M) =
      positionPowerDiracConstant n k (s + 1) • cliffordHermite s M := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  rw [hermiteDualPolynomialOperator, LinearMap.comp_apply,
    hermiteCreationLinearMap_cliffordHermite, map_neg, polynomialDiracLinearMap_apply,
    polynomialDirac_cliffordHermite_succ hMh hMm, neg_neg]

variable (n) in
/-- **The operator `∂ D₊` on `L²(ℝⁿ; e^{−|x|²/2} dx)`**: the diagonal operator with eigenvalue
`C(s + 1)` on `H_s(M_k)`. -/
def hermiteDualOperatorL2 : CliffordGaussianL2 n →ₗ.[ℝ] CliffordGaussianL2 n :=
  hermiteDiagonalL2 n fun i => positionPowerDiracConstant n i.2 (i.1 + 1)

/-- **`∂ D₊` on the polynomials is essentially self-adjoint**, `n ≥ 1`, with closure
`hermiteDualOperatorL2`. -/
theorem closure_polynomialOperator_hermiteDualPolynomialOperator (hn : 0 < n) :
    (polynomialOperator (cliffordGaussianL2Realize n) (cliffordGaussianL2Realize n)
      (hermiteDualPolynomialOperator n)).closure = hermiteDualOperatorL2 n :=
  closure_polynomialOperator_eq_hermiteDiagonalL2 hn _ _ fun s _ _ hM =>
    hermiteDualPolynomialOperator_cliffordHermite s hM

/-- **`∂ D₊` is self-adjoint**, `n ≥ 1`. -/
theorem isSelfAdjoint_hermiteDualOperatorL2 (hn : 0 < n) :
    IsSelfAdjoint (hermiteDualOperatorL2 n) :=
  isSelfAdjoint_hermiteDiagonalL2 hn _

/-- On polynomials, `⟪∂ D₊ P, P⟫ = ‖D₊P‖²`. -/
theorem inner_cliffordGaussianL2Realize_hermiteDualPolynomialOperator
    (P : CliffordPolynomial n) :
    inner ℝ (cliffordGaussianL2Realize n (hermiteDualPolynomialOperator n P))
        (cliffordGaussianL2Realize n P) =
      ‖cliffordGaussianL2Realize n (hermiteCreationLinearMap n P)‖ ^ 2 := by
  rw [hermiteDualPolynomialOperator, LinearMap.comp_apply, polynomialDiracLinearMap_apply,
    inner_cliffordGaussianL2Realize_polynomialDirac, real_inner_self_eq_norm_sq]

/-- **`∂ D₊` is nonnegative**, `n ≥ 1`: its eigenvalues `C(s + 1)` are nonnegative. -/
theorem inner_hermiteDualOperatorL2_self_nonneg (hn : 0 < n)
    (f : (hermiteDualOperatorL2 n).domain) :
    0 ≤ inner ℝ (hermiteDualOperatorL2 n f) (f : CliffordGaussianL2 n) :=
  inner_diagonalOperator_self_nonneg _ (cliffordHermiteL2_isHilbertSum hn)
    (fun _ => positionPowerDiracConstant_nonneg _ _ _) f

/-- **The point spectrum of `∂ D₊`**, `n ≥ 1`: the eigenvalues are the `C(s + 1)` with
`M_k ≠ 0`. -/
theorem exists_mem_graph_hermiteDualOperatorL2_smul_iff (hn : 0 < n) (c : ℝ) :
    (∃ f ≠ 0, (f, c • f) ∈ (hermiteDualOperatorL2 n).graph) ↔
      ∃ s k, ∃ M ∈ homogeneousMonogenicSubmodule n k, M ≠ 0 ∧
        positionPowerDiracConstant n k (s + 1) = c :=
  exists_mem_graph_hermiteDiagonalL2_smul_iff hn _ c

/-- **The eigenvalues of `∂ D₊ − D₊ ∂`**: `C(s + 1) − C(s)` is `n + 2k` for even `s` and
`2 − n − 2k` for odd `s`. -/
theorem positionPowerDiracConstant_succ_sub (k s : ℕ) :
    positionPowerDiracConstant n k (s + 1) - positionPowerDiracConstant n k s =
      if Even s then (n : ℝ) + 2 * k else 2 - n - 2 * k := by
  unfold positionPowerDiracConstant
  by_cases hs : Even s <;> simp only [hs, Nat.even_add_one, not_true_eq_false,
    not_false_eq_true, ↓reduceIte] <;> push_cast <;> ring

/-- **`∂ D₊ − D₊ ∂` on the polynomials is essentially self-adjoint**, `n ≥ 1`: its closure is
the diagonal operator with eigenvalues `C(s + 1) − C(s)` on `H_s(M_k)`. -/
theorem isSelfAdjoint_closure_polynomialOperator_hermite_sub (hn : 0 < n) :
    IsSelfAdjoint (polynomialOperator (cliffordGaussianL2Realize n) (cliffordGaussianL2Realize n)
      (hermiteDualPolynomialOperator n - hermitePolynomialOperator n)).closure := by
  rw [closure_polynomialOperator_eq_hermiteDiagonalL2 hn _
    (fun i => positionPowerDiracConstant n i.2 (i.1 + 1) - positionPowerDiracConstant n i.2 i.1)
    fun s _ _ hM => by
      rw [LinearMap.sub_apply, hermiteDualPolynomialOperator_cliffordHermite s hM,
        hermitePolynomialOperator_cliffordHermite s hM]
      exact (sub_smul _ _ _).symm]
  exact isSelfAdjoint_hermiteDiagonalL2 hn _

/-! ## The coefficients of the Corollary to Theorem 3 -/

/-- **The coefficients of the Clifford–Hermite expansion** [DSS92, III.1.2.3, Corollary to
Theorem 3, p. 305]: if `p(x) M = ∑_{i ≤ d} aᵢ H_i(M)` (`exists_aeval_eq_sum_cliffordHermite`)
with `M ≠ 0` homogeneous monogenic, `n ≥ 1`, then `a_j = ⟪H_j(M), p(x) M⟫ / ‖H_j(M)‖²`, the `L²`
inner product being the scalar part of the source's `(·, ·)`; in particular the `aⱼ` are
unique. -/
theorem eq_inner_div_norm_sq_cliffordHermite (hn : 0 < n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hM0 : M ≠ 0) (d : ℕ) (a : ℕ → ℝ) {j : ℕ}
    (hj : j ≤ d) :
    a j = inner ℝ (cliffordGaussianL2Realize n (cliffordHermite j M))
        (cliffordGaussianL2Realize n (∑ i ∈ Finset.range (d + 1), a i • cliffordHermite i M)) /
      ‖cliffordGaussianL2Realize n (cliffordHermite j M)‖ ^ 2 := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have h0 : ‖cliffordGaussianL2Realize n (cliffordHermite j M)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2
      (norm_ne_zero_iff.2 (cliffordGaussianL2Realize_cliffordHermite_ne_zero hn j hM hM0))
  rw [eq_div_iff h0, map_sum, inner_sum, Finset.sum_eq_single j]
  · rw [map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
  · intro i _ hij
    rw [map_smul, real_inner_smul_right, inner_cliffordGaussianL2Realize,
      hermiteInner_cliffordHermite_eq_zero hMh hMm hMh hMm (Or.inl (Ne.symm hij)), map_zero,
      mul_zero]
  · intro hj'
    exact absurd (Finset.mem_range.2 (by omega)) hj'

end CliffordAnalysis
