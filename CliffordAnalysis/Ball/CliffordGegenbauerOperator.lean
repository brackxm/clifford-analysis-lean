/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.DiagonalOperator
public import CliffordAnalysis.Ball.CliffordGegenbauerCompleteness
public import CliffordAnalysis.Polynomial.GegenbauerHermiteExpansion
public import CliffordAnalysis.Polynomial.MonogenicDimension

/-!
# `∂`, `D_α ∂` and `∂ D_{α−1}` as operators on `L²(B(1); (1 − |x|²)^α)`

The operator-theoretic parts of [DSS92, III.1.1.5, Remarks (1)–(2) after Theorem 3,
pp. 302–303], on the Hilbert sum `L²_α = ⨁̂_{(s,k)} C^α_s(M_k)` of
`Ball/CliffordGegenbauerCompleteness.lean` (`0 < n`, `α > −1`), and the coefficients of
[DSS92, III.1.1.4, Corollary to Theorem 3, pp. 290–291]. Here `D_α = −2(α + 1) x + (1 + x²) ∂`
(`cliffordGegenbauerStep`), `K_α(s) = C(α, s, n, k)` is `gegenbauerDiracConstant n α k s`, and the
polynomial identities are those of `Polynomial/CliffordGegenbauer.lean` and
`Polynomial/GegenbauerHermiteExpansion.lean`.

## Main results

* `polynomialOperator` — an operator given on the classes of polynomials, `ι₁ p ↦ ι₂ (L p)`, as a
  `LinearPMap`; it is well defined as soon as `L` has a formal adjoint and `ι₂` dense range
  (`polynomialOperator_wellDefined`), and is then formally adjoint to that adjoint
  (`isFormalAdjoint_polynomialOperator`).
* **Remark (1), `∂`**: `diracL2 : L²_α → L²_{α+1}` and `gegenbauerStepL2 : L²_{α+1} → L²_α` on
  the polynomial classes are densely defined (`dense_diracL2_domain`), formally adjoint,
  `(∂f, g)_{α+1} = (f, D_α g)_α` (`isFormalAdjoint_diracL2`), so `∂† ⊇ D_α`
  (`gegenbauerStepL2_le_adjoint_diracL2`) and `∂` is closable (`isClosable_diracL2`); `∂` maps
  `C^α_{s+1}(M)` to `K_α(s + 1) C^{α+1}_s(M)` (`cliffordGegenbauer_succ_mem_graph_diracL2`).
* **Remark (1), `D_α ∂`**: the diagonal operator `gegenbauerOperatorL2` with eigenvalue `K_α(s)`
  on `C^α_s(M_k)` is the closure of `D_α ∂` on the polynomial classes
  (`closure_polynomialOperator_gegenbauerPolynomialOperator`), self-adjoint
  (`isSelfAdjoint_gegenbauerOperatorL2`) and nonnegative
  (`inner_gegenbauerOperatorL2_self_nonneg`; on polynomials `⟪D_α ∂ P, P⟫_α = ‖∂P‖²_{α+1}`,
  `inner_ballRestrictL2_gegenbauerPolynomialOperator`); its eigenvalues are exactly the `K_α(s)`
  with `M_k ≠ 0` (`exists_mem_graph_gegenbauerOperatorL2_smul_iff`), and the eigenvectors are
  complete (the Hilbert sum).
* **Remark (1), multiplicities**: `K_α(s) > λ` for `s > λ + 2` and every `k`
  (`lt_gegenbauerDiracConstant`); `K_α(s)` increases strictly to `∞` with `k` for `s ≥ 1`
  (`strictMono_gegenbauerDiracConstant`, `tendsto_gegenbauerDiracConstant`); hence every nonzero
  eigenvalue has finite multiplicity
  (`exists_finiteDimensional_eigenvectors_gegenbauerOperatorL2`), while `0` has infinite
  multiplicity for `n ≥ 2` (`not_exists_finiteDimensional_ker_gegenbauerOperatorL2`).
* **Remark (2)**: `gegenbauerDualOperatorL2`, eigenvalue `K_{α−1}(s + 1)` on `C^α_s(M_k)`, is the
  closure of `∂ D_{α−1}` on the polynomial classes
  (`closure_polynomialOperator_gegenbauerDualPolynomialOperator`), self-adjoint, with these
  eigenvalues (`exists_mem_graph_gegenbauerDualOperatorL2_smul_iff`), and nonnegative for `α > 0`
  (`inner_gegenbauerDualOperatorL2_self_nonneg`; on polynomials
  `⟪∂ D_{α−1} P, P⟫_α = ‖D_{α−1} P‖²_{α−1}`); the closure of the difference
  `∂ D_{α−1} − D_α ∂` is self-adjoint (`isSelfAdjoint_closure_polynomialOperator_sub`), with
  eigenvalues `2α(n + 2k)` (`s` even) and `2α(2 − n − 2k)` (`s` odd)
  (`gegenbauerDiracConstant_sub_one_succ_sub`).
* **Corollary to Theorem 3**: `p(x) M = ∑ aⱼ C^α_j(M)` gives
  `aⱼ = ⟪C^α_j(M), p(x) M⟫_α / ‖C^α_j(M)‖²_α` (`eq_inner_div_norm_sq_cliffordGegenbauer`).

The abstract facts on diagonal operators used here — eigenvectors
(`mem_graph_diagonalOperator_smul_iff`), eigenvalues
(`exists_eq_of_mem_graph_diagonalOperator_smul`), finite multiplicity and nonnegativity —
complement `Analysis/DiagonalOperator.lean`.

## Comparison with the source

The source's `m` is `n` here and its order `n` is `s`. It works in the right Hilbert
`C_m`-module `L²_α` with the Clifford-valued `(·, ·)_α`; here, as in
`Ball/CliffordGegenbauerCompleteness.lean`, `L²_α` is the real Hilbert space of the scalar part,
and the coefficient formula of the Corollary is stated with that scalar part. The source takes the
closure of `∂`, puts `D_α := ∂†` and asserts that `D_α ∂ = ∂† ∂̄` is self-adjoint; here
`D_α ∂` is taken on the polynomials, and its closure is shown to be the diagonal operator, which
is self-adjoint — `∂̄† ∂̄` itself (von Neumann's theorem) is not formed. "Pure point spectrum" is
rendered as: the eigenvalues are exactly the `K_α(s)` with `M_k ≠ 0` and the eigenvectors span a
dense subspace; the spectrum of an unbounded operator (resolvent set) is not defined in mathlib
and is not treated. For the eigenvalue `0` the source identifies the eigenspace with
`L²_α ∩ M(B(1))`; here only its infinite multiplicity is proved (for `n ≥ 2`; for `n = 1`,
`M_k = 0` for `k ≥ 1`, the source's "one dimensional case"). In Remark (2) the source assumes
`α > 0`; self-adjointness holds here for every `α > −1`, nonnegativity is proved for `α > 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped LinearPMap

namespace CliffordAnalysis

/-! ## Operators given on a dense space of polynomial classes -/

section PolynomialOperator

variable {P E F : Type*} [AddCommGroup P] [Module ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The graph `{(ι₁ p, ι₂ (L p)) : p ∈ P}` of an operator given on the classes `ι₁ p`. -/
def polynomialGraph (ι₁ : P →ₗ[ℝ] E) (ι₂ : P →ₗ[ℝ] F) (L : P →ₗ[ℝ] P) :
    Submodule ℝ (E × F) :=
  LinearMap.range (ι₁.prod (ι₂ ∘ₗ L))

/-- The operator `ι₁ p ↦ ι₂ (L p)` with domain `ι₁(P)`, as an unbounded operator; it is
well defined when `ι₁ p = 0` forces `ι₂ (L p) = 0` (`polynomialOperator_graph`). -/
def polynomialOperator (ι₁ : P →ₗ[ℝ] E) (ι₂ : P →ₗ[ℝ] F) (L : P →ₗ[ℝ] P) : E →ₗ.[ℝ] F :=
  (polynomialGraph ι₁ ι₂ L).toLinearPMap

variable {ι₁ : P →ₗ[ℝ] E} {ι₂ : P →ₗ[ℝ] F} {L : P →ₗ[ℝ] P}

/-- The domain of `ι₁ p ↦ ι₂ (L p)` is `ι₁(P)`. -/
theorem polynomialOperator_domain (ι₁ : P →ₗ[ℝ] E) (ι₂ : P →ₗ[ℝ] F) (L : P →ₗ[ℝ] P) :
    (polynomialOperator ι₁ ι₂ L).domain = LinearMap.range ι₁ := by
  rw [polynomialOperator, Submodule.toLinearPMap_domain, polynomialGraph, ← LinearMap.range_comp,
    LinearMap.fst_prod]

/-- The graph of `ι₁ p ↦ ι₂ (L p)` is `{(ι₁ p, ι₂ (L p))}` when the operator is well defined. -/
theorem polynomialOperator_graph (h : ∀ p, ι₁ p = 0 → ι₂ (L p) = 0) :
    (polynomialOperator ι₁ ι₂ L).graph = polynomialGraph ι₁ ι₂ L :=
  Submodule.toLinearPMap_graph_eq _ fun _ ⟨p, hp⟩ h0 => by subst hp; exact h p h0

/-- `(ι₁ p, ι₂ (L p))` lies in the graph. -/
theorem mem_graph_polynomialOperator (h : ∀ p, ι₁ p = 0 → ι₂ (L p) = 0) (p : P) :
    (ι₁ p, ι₂ (L p)) ∈ (polynomialOperator ι₁ ι₂ L).graph :=
  by rw [polynomialOperator_graph h]; exact ⟨p, rfl⟩

/-- `ι₁ p ↦ ι₂ (L p)`. -/
theorem polynomialOperator_apply (h : ∀ p, ι₁ p = 0 → ι₂ (L p) = 0)
    (x : (polynomialOperator ι₁ ι₂ L).domain) {p : P} (hx : (x : E) = ι₁ p) :
    polynomialOperator ι₁ ι₂ L x = ι₂ (L p) :=
  (polynomialOperator ι₁ ι₂ L).mem_graph_snd_inj ((polynomialOperator ι₁ ι₂ L).mem_graph x)
    (mem_graph_polynomialOperator h p) hx

/-- **Well-definedness from a formal adjoint**: if `ι₂` has dense range and
`⟪ι₂ (L p), ι₂ q⟫ = ⟪ι₁ p, ι₁ (L' q)⟫`, then `ι₁ p = 0` forces `ι₂ (L p) = 0`. -/
theorem polynomialOperator_wellDefined (hd : DenseRange ι₂) {L' : P →ₗ[ℝ] P}
    (hadj : ∀ p q, inner ℝ (ι₂ (L p)) (ι₂ q) = inner ℝ (ι₁ p) (ι₁ (L' q))) (p : P)
    (hp : ι₁ p = 0) : ι₂ (L p) = 0 := by
  have h : ∀ y, inner ℝ (ι₂ (L p)) y = 0 := fun y =>
    hd.induction_on (p := fun y => inner ℝ (ι₂ (L p)) y = 0) y
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
      fun q => by rw [hadj, hp, inner_zero_left]
  exact inner_self_eq_zero.1 (h _)

/-- **Formal adjoints on polynomials**: `⟪ι₂ (L p), ι₂ q⟫ = ⟪ι₁ p, ι₁ (L' q)⟫` makes
`ι₂ q ↦ ι₁ (L' q)` a formal adjoint of `ι₁ p ↦ ι₂ (L p)`. -/
theorem isFormalAdjoint_polynomialOperator {L' : P →ₗ[ℝ] P}
    (h₁ : ∀ p, ι₁ p = 0 → ι₂ (L p) = 0) (h₂ : ∀ q, ι₂ q = 0 → ι₁ (L' q) = 0)
    (hadj : ∀ p q, inner ℝ (ι₂ (L p)) (ι₂ q) = inner ℝ (ι₁ p) (ι₁ (L' q))) :
    (polynomialOperator ι₁ ι₂ L).IsFormalAdjoint (polynomialOperator ι₂ ι₁ L') := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [polynomialOperator_domain] at hx hy
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨q, rfl⟩ := hy
  rw [polynomialOperator_apply h₁ _ rfl, polynomialOperator_apply h₂ _ rfl]
  exact hadj p q

/-- An operator with a densely defined formal adjoint is closable: it lies in the (closed)
adjoint of its formal adjoint. -/
theorem isClosable_of_isFormalAdjoint [CompleteSpace F] {T : E →ₗ.[ℝ] F} {S : F →ₗ.[ℝ] E}
    (h : T.IsFormalAdjoint S) (hS : Dense (S.domain : Set F)) : T.IsClosable :=
  LinearPMap.isClosable_iff_exists_closed_extension.2
    ⟨S†, LinearPMap.adjoint_isClosed hS, h.symm.le_adjoint hS⟩

end PolynomialOperator

/-! ## Eigenvalues of diagonal operators -/

section Diagonal

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {V : ι → Submodule ℝ E} [∀ k, (V k).HasOrthogonalProjection]

/-- **Eigenvectors of a diagonal operator**: `T x = c x` iff `Pₖ x = 0` whenever `μₖ ≠ c`. -/
theorem mem_graph_diagonalOperator_smul_iff (μ : ι → ℝ)
    (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) (c : ℝ) (x : E) :
    (x, c • x) ∈ (diagonalOperator hH.OrthogonalFamily μ).graph ↔
      ∀ k, μ k ≠ c → (V k).starProjection x = 0 := by
  rw [mem_graph_diagonalOperator_iff μ hH]
  have hk : ∀ k, (V k).starProjection (c • x) = μ k • (V k).starProjection x ↔
      (μ k ≠ c → (V k).starProjection x = 0) := fun k => by
    rw [map_smul]
    refine ⟨fun h hne => ?_, fun h => ?_⟩
    · have h' : (c - μ k) • (V k).starProjection x = 0 := by rw [sub_smul, h, sub_self]
      exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 (Ne.symm hne))
    · by_cases hμ : μ k = c
      · rw [hμ]
      · rw [h hμ, smul_zero, smul_zero]
  simp_rw [hk]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hs := ((hasSum_norm_sq_starProjection_of_isHilbertSum hH x).summable.mul_left (c ^ 2))
  refine hs.congr fun k => ?_
  by_cases hμ : μ k = c
  · rw [hμ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  · rw [h k hμ, smul_zero, norm_zero]
    ring

/-- **Every eigenvalue of a diagonal operator is one of the `μₖ`**: `T x = c x` with `x ≠ 0` gives
a `k` with `μₖ = c` and `Pₖ x ≠ 0`. -/
theorem exists_eq_of_mem_graph_diagonalOperator_smul (μ : ι → ℝ)
    (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) {c : ℝ} {x : E}
    (hx : (x, c • x) ∈ (diagonalOperator hH.OrthogonalFamily μ).graph) (hx0 : x ≠ 0) :
    ∃ k, μ k = c ∧ (V k).starProjection x ≠ 0 := by
  rw [mem_graph_diagonalOperator_smul_iff μ hH] at hx
  by_contra hne
  push Not at hne
  have h0 : ∀ k, (V k).starProjection x = 0 := fun k =>
    if hμ : μ k = c then hne k hμ else hx k hμ
  have h := hasSum_starProjection_of_isHilbertSum hH x
  simp_rw [h0] at h
  exact hx0 (h.unique hasSum_zero)

/-- **Finite multiplicity**: if only finitely many `μₖ` equal `c` and each `Vₖ` is
finite-dimensional, the eigenvectors of `T` for `c` lie in a finite-dimensional subspace. -/
theorem exists_finiteDimensional_of_mem_graph_diagonalOperator_smul [∀ k, FiniteDimensional ℝ (V k)]
    (μ : ι → ℝ) (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) {c : ℝ}
    (hfin : {k | μ k = c}.Finite) :
    ∃ W : Submodule ℝ E, FiniteDimensional ℝ W ∧
      ∀ x, (x, c • x) ∈ (diagonalOperator hH.OrthogonalFamily μ).graph → x ∈ W := by
  classical
  refine ⟨⨆ k : hfin.toFinset, V k, inferInstance, fun x hx => ?_⟩
  rw [mem_graph_diagonalOperator_smul_iff μ hH] at hx
  rw [(hasSum_starProjection_of_isHilbertSum hH x).unique
    (hasSum_sum_of_ne_finset_zero (s := hfin.toFinset) fun k hk => hx k (by simpa using hk))]
  exact Submodule.sum_mem _ fun k hk =>
    Submodule.mem_iSup_of_mem (⟨k, hk⟩ : hfin.toFinset) (Submodule.starProjection_apply_mem _ _)

/-- **A diagonal operator with nonnegative eigenvalues is nonnegative**:
`⟪T x, x⟫ = ∑ₖ μₖ ‖Pₖ x‖² ≥ 0`. -/
theorem inner_diagonalOperator_self_nonneg (μ : ι → ℝ)
    (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) (hμ : ∀ k, 0 ≤ μ k)
    (x : (diagonalOperator hH.OrthogonalFamily μ).domain) :
    0 ≤ inner ℝ (diagonalOperator hH.OrthogonalFamily μ x) (x : E) := by
  have h := hasSum_inner_starProjection_of_isHilbertSum hH
    (diagonalOperator hH.OrthogonalFamily μ x) x
  simp_rw [starProjection_diagonalOperator, real_inner_smul_left] at h
  exact h.nonneg fun k => mul_nonneg (hμ k) real_inner_self_nonneg

end Diagonal


/-! ## The Clifford–Gegenbauer pieces of `L²_α` and the diagonal operators on them -/

variable {n : ℕ}

/-- `α > −1` gives `α + 1 > −1`. -/
theorem neg_one_lt_add_one_of_neg_one_lt {α : ℝ} (hα : -1 < α) : -1 < α + 1 := by linarith

/-- The piece `C^α_s(M_k)` of `L²_α`, indexed by `(s, k)`. -/
def gegenbauerPieceL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (i : ℕ × ℕ) :
    Submodule ℝ (CliffordBallL2 n α) :=
  cliffordGegenbauerL2 hn hα i.1 i.2

instance gegenbauerPieceL2.instFiniteDimensional (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (i : ℕ × ℕ) : FiniteDimensional ℝ (gegenbauerPieceL2 hn hα i) :=
  cliffordGegenbauerL2.instFiniteDimensional hn hα i.1 i.2

/-- `L²_α = ⨁̂_{(s,k)} C^α_s(M_k)` (`cliffordGegenbauerL2_isHilbertSum`). -/
theorem gegenbauerPieceL2_isHilbertSum (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    IsHilbertSum ℝ (fun i => gegenbauerPieceL2 hn hα i)
      fun i => (gegenbauerPieceL2 hn hα i).subtypeₗᵢ :=
  cliffordGegenbauerL2_isHilbertSum hn hα

/-- `C^α_s(M) ∈ C^α_s(M_k)` in `L²_α`. -/
theorem ballRestrictL2_cliffordGegenbauer_mem (hn : 0 < n) {α : ℝ} (hα : -1 < α) (s : ℕ)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    ballRestrictL2 hn hα (cliffordGegenbauer α s M) ∈ gegenbauerPieceL2 hn hα (s, k) :=
  ⟨_, ⟨M, hM, rfl⟩, rfl⟩

/-- **`C^α_s(M) ≠ 0` in `L²_α`** for `M ≠ 0` homogeneous monogenic: its norm is positive
(`cliffordScalarCoord_gegenbauerInner_cliffordGegenbauer_self_pos`). -/
theorem ballRestrictL2_cliffordGegenbauer_ne_zero (hn : 0 < n) {α : ℝ} (hα : -1 < α) (s : ℕ)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (hM0 : M ≠ 0) : ballRestrictL2 hn hα (cliffordGegenbauer α s M) ≠ 0 := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  intro h
  have hpos := cliffordScalarCoord_gegenbauerInner_cliffordGegenbauer_self_pos hMh hMm hn hα hM0 s
  rw [← norm_sq_ballRestrictL2 hn hα, h, norm_zero] at hpos
  norm_num at hpos

/-- The diagonal operator on `L²_α = ⨁̂ C^α_s(M_k)` with eigenvalue `μ(s, k)` on `C^α_s(M_k)`. -/
def gegenbauerDiagonalL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (μ : ℕ × ℕ → ℝ) :
    CliffordBallL2 n α →ₗ.[ℝ] CliffordBallL2 n α :=
  diagonalOperator (gegenbauerPieceL2_isHilbertSum hn hα).OrthogonalFamily μ

/-- The diagonal operator is self-adjoint (`isSelfAdjoint_diagonalOperator`). -/
theorem isSelfAdjoint_gegenbauerDiagonalL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (μ : ℕ × ℕ → ℝ) : IsSelfAdjoint (gegenbauerDiagonalL2 hn hα μ) :=
  isSelfAdjoint_diagonalOperator μ (gegenbauerPieceL2_isHilbertSum hn hα)

/-- The diagonal operator multiplies `C^α_s(M)`, `M ∈ M_k`, by `μ(s, k)`. -/
theorem mem_graph_gegenbauerDiagonalL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (μ : ℕ × ℕ → ℝ)
    (s : ℕ) {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    (ballRestrictL2 hn hα (cliffordGegenbauer α s M),
      μ (s, k) • ballRestrictL2 hn hα (cliffordGegenbauer α s M)) ∈
        (gegenbauerDiagonalL2 hn hα μ).graph := by
  have hv := ballRestrictL2_cliffordGegenbauer_mem hn hα s hM
  have hV := (gegenbauerPieceL2_isHilbertSum hn hα).OrthogonalFamily
  rw [LinearPMap.mem_graph_iff]
  exact ⟨⟨_, mem_diagonalDomain_of_mem hV μ hv⟩, rfl, diagonalOperator_of_mem hV μ hv⟩

/-- **The polynomial operators diagonal on the `C^α_s(M)`**: if `L C^α_s(M) = μ(s, k) C^α_s(M)`
for all homogeneous monogenic `M` of degree `k`, the graph `{(P, L P)}` lies in the graph of the
diagonal operator — the `C^α_s(M)` span the polynomials
(`iSup_cliffordGegenbauerSubmodule_eq_top`). -/
theorem polynomialGraph_le_graph_gegenbauerDiagonalL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (L : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n) (μ : ℕ × ℕ → ℝ)
    (hL : ∀ s k M, M ∈ homogeneousMonogenicSubmodule n k →
      L (cliffordGegenbauer α s M) = μ (s, k) • cliffordGegenbauer α s M) :
    polynomialGraph (ballRestrictL2 hn hα) (ballRestrictL2 hn hα) L ≤
      (gegenbauerDiagonalL2 hn hα μ).graph := by
  set G := (ballRestrictL2 hn hα).prod (ballRestrictL2 hn hα ∘ₗ L)
  have h : ⨆ i : ℕ × ℕ, cliffordGegenbauerSubmodule n α i.1 i.2 ≤
      (gegenbauerDiagonalL2 hn hα μ).graph.comap G := by
    refine iSup_le fun i => ?_
    rintro _ ⟨M, hM, rfl⟩
    change (ballRestrictL2 hn hα (cliffordGegenbauer α i.1 M),
      ballRestrictL2 hn hα (L (cliffordGegenbauer α i.1 M))) ∈
        (gegenbauerDiagonalL2 hn hα μ).graph
    rw [hL _ _ _ hM, map_smul]
    exact mem_graph_gegenbauerDiagonalL2 hn hα μ i.1 hM
  rw [iSup_cliffordGegenbauerSubmodule_eq_top hn hα] at h
  rintro _ ⟨p, rfl⟩
  exact h Submodule.mem_top

/-- The polynomial operator `P ↦ L P` (domain: the polynomial classes) is a restriction of the
diagonal operator, under the hypothesis of `polynomialGraph_le_graph_gegenbauerDiagonalL2`. -/
theorem polynomialOperator_le_gegenbauerDiagonalL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (L : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n) (μ : ℕ × ℕ → ℝ)
    (hL : ∀ s k M, M ∈ homogeneousMonogenicSubmodule n k →
      L (cliffordGegenbauer α s M) = μ (s, k) • cliffordGegenbauer α s M) :
    polynomialOperator (ballRestrictL2 hn hα) (ballRestrictL2 hn hα) L ≤
      gegenbauerDiagonalL2 hn hα μ := by
  have hle := polynomialGraph_le_graph_gegenbauerDiagonalL2 hn hα L μ hL
  have hwd : ∀ p, ballRestrictL2 hn hα p = 0 → ballRestrictL2 hn hα (L p) = 0 := fun p hp =>
    (gegenbauerDiagonalL2 hn hα μ).graph_fst_eq_zero_snd (x := ballRestrictL2 hn hα p)
      (x' := ballRestrictL2 hn hα (L p)) (hle ⟨p, rfl⟩) hp
  rwa [← LinearPMap.le_graph_iff, polynomialOperator_graph hwd]

/-- **Essential self-adjointness**: under the hypothesis of
`polynomialGraph_le_graph_gegenbauerDiagonalL2`, the closure of `P ↦ L P` on the polynomial
classes is the diagonal operator (`closure_eq_diagonalOperator`). -/
theorem closure_polynomialOperator_eq_gegenbauerDiagonalL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (L : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n) (μ : ℕ × ℕ → ℝ)
    (hL : ∀ s k M, M ∈ homogeneousMonogenicSubmodule n k →
      L (cliffordGegenbauer α s M) = μ (s, k) • cliffordGegenbauer α s M) :
    (polynomialOperator (ballRestrictL2 hn hα) (ballRestrictL2 hn hα) L).closure =
      gegenbauerDiagonalL2 hn hα μ :=
  closure_eq_diagonalOperator μ (gegenbauerPieceL2_isHilbertSum hn hα)
    (polynomialOperator_le_gegenbauerDiagonalL2 hn hα L μ hL) fun i => by
      rw [polynomialOperator_domain]
      rintro _ ⟨P, _, rfl⟩
      exact ⟨P, rfl⟩


/-! ## Remark (1): `∂` from `L²_α` to `L²_{α+1}` and its formal adjoint `D_α` -/

/-- **`⟪∂P, Q⟫_{α+1} = ⟪P, D_α Q⟫_α`** in `L²`, from `⟨D_α Q, P⟩_α = ⟨Q, ∂P⟩_{α+1}`
(`gegenbauerInner_cliffordGegenbauerStep`, [DSS92, III.1.1.3, Proposition 1, p. 286]). -/
theorem inner_ballRestrictL2_polynomialDirac (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (P Q : CliffordPolynomial n) :
    inner ℝ (ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) (polynomialDirac P))
        (ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) Q) =
      inner ℝ (ballRestrictL2 hn hα P) (ballRestrictL2 hn hα (cliffordGegenbauerStep α Q)) := by
  rw [real_inner_comm, inner_ballRestrictL2, ← gegenbauerInner_cliffordGegenbauerStep hn hα,
    ← inner_ballRestrictL2, real_inner_comm]

/-- `⟪D_α P, Q⟫_α = ⟪P, ∂Q⟫_{α+1}` in `L²`. -/
theorem inner_ballRestrictL2_cliffordGegenbauerStep (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (P Q : CliffordPolynomial n) :
    inner ℝ (ballRestrictL2 hn hα (cliffordGegenbauerStep α P)) (ballRestrictL2 hn hα Q) =
      inner ℝ (ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) P)
        (ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) (polynomialDirac Q)) := by
  rw [inner_ballRestrictL2, gegenbauerInner_cliffordGegenbauerStep hn hα, ← inner_ballRestrictL2]

/-- **The Dirac operator `∂ : L²_α → L²_{α+1}`** on the polynomial classes [DSS92, III.1.1.5,
Remark (1) after Theorem 3, p. 302]. -/
def diracL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    CliffordBallL2 n α →ₗ.[ℝ] CliffordBallL2 n (α + 1) :=
  polynomialOperator (ballRestrictL2 hn hα)
    (ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα)) polynomialDiracLinearMap

/-- **The operator `D_α : L²_{α+1} → L²_α`** on the polynomial classes,
`D_α f = −2(α + 1) x f + (1 + x²) ∂f`. -/
def gegenbauerStepL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    CliffordBallL2 n (α + 1) →ₗ.[ℝ] CliffordBallL2 n α :=
  polynomialOperator (ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα))
    (ballRestrictL2 hn hα) (cliffordGegenbauerStep α)

/-- `∂` is well defined on the classes: `P = 0` in `L²_α` gives `∂P = 0` in `L²_{α+1}`. -/
theorem diracL2_wellDefined (hn : 0 < n) {α : ℝ} (hα : -1 < α) (P : CliffordPolynomial n)
    (hP : ballRestrictL2 hn hα P = 0) :
    ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) (polynomialDiracLinearMap P) = 0 :=
  polynomialOperator_wellDefined (denseRange_ballRestrictL2 hn _)
    (L' := cliffordGegenbauerStep α) (fun P Q => by
      rw [polynomialDiracLinearMap_apply]
      exact inner_ballRestrictL2_polynomialDirac hn hα P Q) P hP

/-- `D_α` is well defined on the classes: `P = 0` in `L²_{α+1}` gives `D_α P = 0` in
`L²_α`. -/
theorem gegenbauerStepL2_wellDefined (hn : 0 < n) {α : ℝ} (hα : -1 < α) (P : CliffordPolynomial n)
    (hP : ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) P = 0) :
    ballRestrictL2 hn hα (cliffordGegenbauerStep α P) = 0 :=
  polynomialOperator_wellDefined (denseRange_ballRestrictL2 hn hα)
    (L' := polynomialDiracLinearMap) (fun P Q => by
      rw [polynomialDiracLinearMap_apply]
      exact inner_ballRestrictL2_cliffordGegenbauerStep hn hα P Q) P hP

/-- `∂` sends the class of `P` to the class of `∂P`. -/
theorem mem_graph_diracL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (P : CliffordPolynomial n) :
    (ballRestrictL2 hn hα P,
      ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) (polynomialDirac P)) ∈
        (diracL2 hn hα).graph := by
  rw [← polynomialDiracLinearMap_apply]
  exact mem_graph_polynomialOperator (diracL2_wellDefined hn hα) P

/-- `D_α` sends the class of `P` to the class of `D_α P`. -/
theorem mem_graph_gegenbauerStepL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (P : CliffordPolynomial n) :
    (ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) P,
      ballRestrictL2 hn hα (cliffordGegenbauerStep α P)) ∈ (gegenbauerStepL2 hn hα).graph :=
  mem_graph_polynomialOperator (gegenbauerStepL2_wellDefined hn hα) P

/-- **`∂` is densely defined** from `L²_α` (the polynomials are dense). -/
theorem dense_diracL2_domain (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    Dense ((diracL2 hn hα).domain : Set (CliffordBallL2 n α)) := by
  rw [diracL2, polynomialOperator_domain, LinearMap.coe_range]
  exact denseRange_ballRestrictL2 hn hα

/-- **`D_α` is densely defined** from `L²_{α+1}`. -/
theorem dense_gegenbauerStepL2_domain (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    Dense ((gegenbauerStepL2 hn hα).domain : Set (CliffordBallL2 n (α + 1))) := by
  rw [gegenbauerStepL2, polynomialOperator_domain, LinearMap.coe_range]
  exact denseRange_ballRestrictL2 hn _

/-- **`(∂f, g)_{α+1} = (f, D_α g)_α`** [DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302]:
`D_α` is a formal adjoint of `∂`. -/
theorem isFormalAdjoint_diracL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    (diracL2 hn hα).IsFormalAdjoint (gegenbauerStepL2 hn hα) :=
  isFormalAdjoint_polynomialOperator (diracL2_wellDefined hn hα)
    (gegenbauerStepL2_wellDefined hn hα) fun P Q => by
      rw [polynomialDiracLinearMap_apply]
      exact inner_ballRestrictL2_polynomialDirac hn hα P Q

/-- **The adjoint of `∂` extends `D_α`** [DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302];
in particular `∂†` is densely defined. -/
theorem gegenbauerStepL2_le_adjoint_diracL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    gegenbauerStepL2 hn hα ≤ (diracL2 hn hα)† :=
  (isFormalAdjoint_diracL2 hn hα).le_adjoint (dense_diracL2_domain hn hα)

/-- **`∂` extends to a closed, densely defined operator from `L²_α` into `L²_{α+1}`**
[DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302]: it is closable, its closure lying in the
closed operator `D_α†`. -/
theorem isClosable_diracL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) : (diracL2 hn hα).IsClosable :=
  isClosable_of_isFormalAdjoint (isFormalAdjoint_diracL2 hn hα)
    (dense_gegenbauerStepL2_domain hn hα)

/-- **(1.18) in `L²`**: `∂ C^α_{s+1}(M) = K_α(s + 1) C^{α+1}_s(M)`, for `M` homogeneous monogenic
of degree `k` ([DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302]; the polynomial identity is
`polynomialDirac_cliffordGegenbauer_succ`). -/
theorem cliffordGegenbauer_succ_mem_graph_diracL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (s : ℕ)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    (ballRestrictL2 hn hα (cliffordGegenbauer α (s + 1) M),
      gegenbauerDiracConstant n α k (s + 1) •
        ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) (cliffordGegenbauer (α + 1) s M)) ∈
        (diracL2 hn hα).graph := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have h := mem_graph_diracL2 hn hα (cliffordGegenbauer α (s + 1) M)
  rwa [polynomialDirac_cliffordGegenbauer_succ hMh hMm, map_smul] at h


/-! ## Point spectrum of the diagonal operators -/

/-- **The eigenvalues of `gegenbauerDiagonalL2 μ`** are exactly the `μ(s, k)` with `M_k ≠ 0`:
`T f = c f` for some `f ≠ 0` iff `c = μ(s, k)` for some `(s, k)` and a nonzero homogeneous
monogenic `M` of degree `k`, with eigenvector `C^α_s(M)`. -/
theorem exists_mem_graph_gegenbauerDiagonalL2_smul_iff (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (μ : ℕ × ℕ → ℝ) (c : ℝ) :
    (∃ f ≠ 0, (f, c • f) ∈ (gegenbauerDiagonalL2 hn hα μ).graph) ↔
      ∃ s k, ∃ M ∈ homogeneousMonogenicSubmodule n k, M ≠ 0 ∧ μ (s, k) = c := by
  constructor
  · rintro ⟨f, hf0, hf⟩
    obtain ⟨⟨s, k⟩, hμ, hP⟩ :=
      exists_eq_of_mem_graph_diagonalOperator_smul μ (gegenbauerPieceL2_isHilbertSum hn hα) hf hf0
    obtain ⟨_, ⟨M, hM, rfl⟩, hMf⟩ :=
      Submodule.starProjection_apply_mem (gegenbauerPieceL2 hn hα (s, k)) f
    refine ⟨s, k, M, hM, ?_, hμ⟩
    rintro rfl
    exact hP (by rw [← hMf, map_zero, map_zero])
  · rintro ⟨s, k, M, hM, hM0, rfl⟩
    exact ⟨_, ballRestrictL2_cliffordGegenbauer_ne_zero hn hα s hM hM0,
      mem_graph_gegenbauerDiagonalL2 hn hα μ s hM⟩

/-! ## Remark (1): `D_α ∂` on `L²_α` -/

variable (n) in
/-- `D_α ∂` on Clifford polynomials: `(1 + x²) ∂² − 2(α + 1) x ∂` ([DSS92, III.1.1.4,
Theorem 4, p. 291]). -/
def gegenbauerPolynomialOperator (α : ℝ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  cliffordGegenbauerStep α ∘ₗ polynomialDiracLinearMap

/-- `D_α ∂ C^α_s(M) = K_α(s) C^α_s(M)` (`cliffordGegenbauerStep_polynomialDirac_cliffordGegenbauer`,
[DSS92, III.1.1.4, Theorem 4, p. 291]). -/
theorem gegenbauerPolynomialOperator_cliffordGegenbauer (α : ℝ) (s : ℕ) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    gegenbauerPolynomialOperator n α (cliffordGegenbauer α s M) =
      gegenbauerDiracConstant n α k s • cliffordGegenbauer α s M := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  simp only [gegenbauerPolynomialOperator, LinearMap.comp_apply, polynomialDiracLinearMap_apply]
  exact cliffordGegenbauerStep_polynomialDirac_cliffordGegenbauer hMh hMm α s

/-- **The operator `D_α ∂` on `L²_α`** [DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302]:
the diagonal operator with eigenvalue `K_α(s) = C(α, s, n, k)` on `C^α_s(M_k)`. -/
def gegenbauerOperatorL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    CliffordBallL2 n α →ₗ.[ℝ] CliffordBallL2 n α :=
  gegenbauerDiagonalL2 hn hα fun i => gegenbauerDiracConstant n α i.2 i.1

/-- **`D_α ∂` on the polynomials is essentially self-adjoint**: the closure of `P ↦ D_α ∂ P`,
defined on the classes of Clifford polynomials in `L²_α`, is `gegenbauerOperatorL2`
[DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302]. -/
theorem closure_polynomialOperator_gegenbauerPolynomialOperator (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) :
    (polynomialOperator (ballRestrictL2 hn hα) (ballRestrictL2 hn hα)
      (gegenbauerPolynomialOperator n α)).closure = gegenbauerOperatorL2 hn hα :=
  closure_polynomialOperator_eq_gegenbauerDiagonalL2 hn hα _ _ fun s _ _ hM =>
    gegenbauerPolynomialOperator_cliffordGegenbauer α s hM

/-- **`D_α ∂` is self-adjoint** on `L²_α` [DSS92, III.1.1.5, Remark (1) after Theorem 3,
p. 302]. -/
theorem isSelfAdjoint_gegenbauerOperatorL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    IsSelfAdjoint (gegenbauerOperatorL2 hn hα) :=
  isSelfAdjoint_gegenbauerDiagonalL2 hn hα _

/-- `D_α ∂ C^α_s(M) = K_α(s) C^α_s(M)` in `L²_α`. -/
theorem mem_graph_gegenbauerOperatorL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (s : ℕ) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    (ballRestrictL2 hn hα (cliffordGegenbauer α s M),
      gegenbauerDiracConstant n α k s • ballRestrictL2 hn hα (cliffordGegenbauer α s M)) ∈
        (gegenbauerOperatorL2 hn hα).graph :=
  mem_graph_gegenbauerDiagonalL2 hn hα _ s hM

/-- On polynomials, `⟪D_α ∂ P, P⟫_α = ‖∂P‖²_{α+1}` (`gegenbauerInner_cliffordGegenbauerStep`):
the source's reason for `D_α ∂ ≥ 0`. -/
theorem inner_ballRestrictL2_gegenbauerPolynomialOperator (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (P : CliffordPolynomial n) :
    inner ℝ (ballRestrictL2 hn hα (gegenbauerPolynomialOperator n α P)) (ballRestrictL2 hn hα P) =
      ‖ballRestrictL2 hn (neg_one_lt_add_one_of_neg_one_lt hα) (polynomialDirac P)‖ ^ 2 := by
  simp only [gegenbauerPolynomialOperator, LinearMap.comp_apply, polynomialDiracLinearMap_apply]
  rw [inner_ballRestrictL2_cliffordGegenbauerStep, real_inner_self_eq_norm_sq]

/-- `K_α(s) ≥ 0` for `α > −1`, `0 < n`; `K_α(0) = 0`. -/
theorem gegenbauerDiracConstant_nonneg (hn : 0 < n) {α : ℝ} (hα : -1 < α) (k t : ℕ) :
    0 ≤ gegenbauerDiracConstant n α k t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [gegenbauerDiracConstant]
  · exact (gegenbauerDiracConstant_pos hn hα k t ht).le

/-- **`D_α ∂` is nonnegative** on `L²_α` [DSS92, III.1.1.5, Remark (1) after Theorem 3,
p. 302]. -/
theorem inner_gegenbauerOperatorL2_self_nonneg (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (f : (gegenbauerOperatorL2 hn hα).domain) :
    0 ≤ inner ℝ (gegenbauerOperatorL2 hn hα f) (f : CliffordBallL2 n α) :=
  inner_diagonalOperator_self_nonneg _ (gegenbauerPieceL2_isHilbertSum hn hα)
    (fun i => gegenbauerDiracConstant_nonneg hn hα i.2 i.1) f

/-- **The point spectrum of `D_α ∂`** [DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302]:
`D_α ∂ f = c f` for some `f ≠ 0` iff `c = K_α(s) = C(α, s, n, k)` for some `s` and some `k` with
`M_k ≠ 0`. -/
theorem exists_mem_graph_gegenbauerOperatorL2_smul_iff (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (c : ℝ) :
    (∃ f ≠ 0, (f, c • f) ∈ (gegenbauerOperatorL2 hn hα).graph) ↔
      ∃ s k, ∃ M ∈ homogeneousMonogenicSubmodule n k, M ≠ 0 ∧
        gegenbauerDiracConstant n α k s = c :=
  exists_mem_graph_gegenbauerDiagonalL2_smul_iff hn hα _ c


/-! ## Remark (1): the multiplicities -/

/-- **`K_α(s) > λ` once `s > λ + 2`** [DSS92, III.1.1.5, Remark (1) after Theorem 3, p. 302],
for every `k`: in fact `K_α(s) > (s − 1) s` for `s ≥ 1`. -/
theorem lt_gegenbauerDiracConstant (hn : 0 < n) {α : ℝ} (hα : -1 < α) {c : ℝ} (hc : 0 < c)
    (k : ℕ) {s : ℕ} (hs : c + 2 < s) : c < gegenbauerDiracConstant n α k s := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hs1 : (1 : ℝ) ≤ (s : ℝ) - 1 := by linarith
  have hlow : ((s : ℝ) - 1) * s < gegenbauerDiracConstant n α k s := by
    unfold gegenbauerDiracConstant
    split_ifs
    · exact mul_comm ((s : ℝ) - 1) s ▸
        mul_lt_mul_of_pos_left (by linarith) (by linarith)
    · calc ((s : ℝ) - 1) * s ≤ ((s : ℝ) - 1) * (s + 2 * k + n - 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        _ < (2 * α + s + 1) * (s + 2 * k + n - 1) :=
            mul_lt_mul_of_pos_right (by linarith) (by linarith)
  have : (s : ℝ) ≤ ((s : ℝ) - 1) * s := le_mul_of_one_le_left (by linarith) hs1
  linarith

/-- **`K_α(s)` increases strictly with `k`** for `s ≥ 1` [DSS92, III.1.1.5, Remark (1) after
Theorem 3, p. 302]. -/
theorem strictMono_gegenbauerDiracConstant {α : ℝ} (hα : -1 < α) {s : ℕ} (hs : 0 < s) :
    StrictMono fun k => gegenbauerDiracConstant n α k s := by
  intro a b hab
  have hab' : (a : ℝ) < b := by exact_mod_cast hab
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  simp only [gegenbauerDiracConstant]
  split_ifs <;> exact mul_lt_mul_of_pos_left (by linarith) (by linarith)

/-- A linear lower bound: `K_α(s) ≥ δ (s + k)`, `δ = min(1/2, 2α + 2)`, for `s ≥ 1`. -/
theorem min_mul_le_gegenbauerDiracConstant (hn : 0 < n) {α : ℝ} (hα : -1 < α) (k : ℕ) {s : ℕ}
    (hs : 0 < s) : min (1 / 2) (2 * α + 2) * (s + k) ≤ gegenbauerDiracConstant n α k s := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hsk : (0 : ℝ) ≤ s + k := by linarith
  unfold gegenbauerDiracConstant
  split_ifs with he
  · have hs2 : (2 : ℝ) ≤ s := by
      obtain ⟨j, rfl⟩ := he
      have : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
      push_cast
      linarith
    calc min (1 / 2) (2 * α + 2) * (s + k) ≤ 1 / 2 * (s + k) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hsk
      _ ≤ 2 * α + s + 2 * k + n := by linarith
      _ ≤ s * (2 * α + s + 2 * k + n) := le_mul_of_one_le_left (by linarith) hs'
  · calc min (1 / 2) (2 * α + 2) * (s + k) ≤ (2 * α + 2) * (s + k) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hsk
      _ ≤ (2 * α + s + 1) * (s + 2 * k + n - 1) :=
          mul_le_mul (by linarith) (by linarith) hsk (by linarith)

/-- **`K_α(s) → ∞` as `k → ∞`** for `s ≥ 1` [DSS92, III.1.1.5, Remark (1) after Theorem 3,
p. 302]. -/
theorem tendsto_gegenbauerDiracConstant (hn : 0 < n) {α : ℝ} (hα : -1 < α) {s : ℕ}
    (hs : 0 < s) : Tendsto (fun k => gegenbauerDiracConstant n α k s) atTop atTop := by
  have hδ : 0 < min (1 / 2 : ℝ) (2 * α + 2) := lt_min (by norm_num) (by linarith)
  refine tendsto_atTop_mono (fun k => min_mul_le_gegenbauerDiracConstant hn hα k hs) ?_
  exact (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hδ

/-- Only finitely many `(s, k)` have `K_α(s) = c` for `c ≠ 0`. -/
theorem finite_setOf_gegenbauerDiracConstant_eq (hn : 0 < n) {α : ℝ} (hα : -1 < α) {c : ℝ}
    (hc : c ≠ 0) : {i : ℕ × ℕ | gegenbauerDiracConstant n α i.2 i.1 = c}.Finite := by
  set δ := min (1 / 2 : ℝ) (2 * α + 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  set N := ⌊c / δ⌋₊
  refine ((Finset.range (N + 1) ×ˢ Finset.range (N + 1) : Finset (ℕ × ℕ)).finite_toSet).subset ?_
  rintro ⟨s, k⟩ (h : gegenbauerDiracConstant n α k s = c)
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact absurd (by simpa [gegenbauerDiracConstant] using h.symm) hc
  have hb := min_mul_le_gegenbauerDiracConstant hn hα k hs
  rw [h] at hb
  have hsk : (s : ℝ) + k ≤ c / δ := by rw [le_div_iff₀ hδ]; linarith
  have hsk' : s + k ≤ N := Nat.le_floor (by push_cast; exact hsk)
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

/-- **Every nonzero eigenvalue of `D_α ∂` has finite multiplicity** [DSS92, III.1.1.5,
Remark (1) after Theorem 3, p. 302]: for `c ≠ 0` the eigenvectors lie in a finite-dimensional
subspace, spanned by finitely many `C^α_s(M_k)`. -/
theorem exists_finiteDimensional_eigenvectors_gegenbauerOperatorL2 (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) {c : ℝ} (hc : c ≠ 0) :
    ∃ W : Submodule ℝ (CliffordBallL2 n α), FiniteDimensional ℝ W ∧
      ∀ f, (f, c • f) ∈ (gegenbauerOperatorL2 hn hα).graph → f ∈ W :=
  exists_finiteDimensional_of_mem_graph_diagonalOperator_smul _
    (gegenbauerPieceL2_isHilbertSum hn hα) (finite_setOf_gegenbauerDiracConstant_eq hn hα hc)

/-- **The eigenvalue `0` of `D_α ∂` has infinite multiplicity** for `n ≥ 2` [DSS92, III.1.1.5,
Remark (1) after Theorem 3, p. 303]: the kernel contains every `M_k`, `M_k ≠ 0` for all `k`
(`finrank_homogeneousMonogenic_closedForm`), so it lies in no finite-dimensional subspace. -/
theorem not_exists_finiteDimensional_ker_gegenbauerOperatorL2 (hn : 0 < n) (hn2 : 2 ≤ n)
    {α : ℝ} (hα : -1 < α) :
    ¬ ∃ W : Submodule ℝ (CliffordBallL2 n α), FiniteDimensional ℝ W ∧
      ∀ f, (f, 0) ∈ (gegenbauerOperatorL2 hn hα).graph → f ∈ W := by
  rintro ⟨W, hW, hker⟩
  have hM : ∀ k, ∃ M ∈ homogeneousMonogenicSubmodule n k, M ≠ 0 := fun k => by
    have hpos : 0 < Module.finrank ℝ (homogeneousMonogenicSubmodule n k) := by
      rw [finrank_homogeneousMonogenic_closedForm hn]
      exact Nat.mul_pos (Nat.pow_pos two_pos) (Nat.choose_pos (by omega))
    obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ)
      (M := homogeneousMonogenicSubmodule n k)).1 (by exact hpos)
    exact ⟨x, x.2, fun h => hx (Subtype.ext h)⟩
  choose M hMk hM0 using hM
  set f : ℕ → CliffordBallL2 n α := fun k => ballRestrictL2 hn hα (cliffordGegenbauer α 0 (M k))
  have hf0 : ∀ k, f k ≠ 0 := fun k => ballRestrictL2_cliffordGegenbauer_ne_zero hn hα 0 (hMk k)
    (hM0 k)
  have hfW : ∀ k, f k ∈ W := fun k => hker _ (by
    have h := mem_graph_gegenbauerOperatorL2 hn hα 0 (hMk k)
    rwa [show gegenbauerDiracConstant n α k 0 = 0 by simp [gegenbauerDiracConstant],
      zero_smul] at h)
  have horth : Pairwise fun k l => inner ℝ (f k) (f l) = 0 := fun k l hkl =>
    (Submodule.isOrtho_iff_inner_eq.1 (cliffordGegenbauerL2_isOrtho hn hα (Or.inr hkl)))
      _ (ballRestrictL2_cliffordGegenbauer_mem hn hα 0 (hMk k)) _
      (ballRestrictL2_cliffordGegenbauer_mem hn hα 0 (hMk l))
  have hli := linearIndependent_of_ne_zero_of_inner_eq_zero hf0 horth
  exact Module.Finite.not_linearIndependent_of_infinite (fun k => (⟨f k, hfW k⟩ : W))
    (LinearIndependent.of_comp W.subtype hli)


/-! ## Remark (2): `∂ D_{α−1}` on `L²_α` and the difference `∂ D_{α−1} − D_α ∂` -/

variable (n) in
/-- `∂ D_{α−1}` on Clifford polynomials. -/
def gegenbauerDualPolynomialOperator (α : ℝ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  polynomialDiracLinearMap ∘ₗ cliffordGegenbauerStep (α - 1)

/-- `∂ D_{α−1} C^α_s(M) = K_{α−1}(s + 1) C^α_s(M)`
(`polynomialDirac_cliffordGegenbauerStep_sub_one_cliffordGegenbauer`). -/
theorem gegenbauerDualPolynomialOperator_cliffordGegenbauer (α : ℝ) (s : ℕ) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    gegenbauerDualPolynomialOperator n α (cliffordGegenbauer α s M) =
      gegenbauerDiracConstant n (α - 1) k (s + 1) • cliffordGegenbauer α s M := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  simp only [gegenbauerDualPolynomialOperator, LinearMap.comp_apply,
    polynomialDiracLinearMap_apply]
  exact polynomialDirac_cliffordGegenbauerStep_sub_one_cliffordGegenbauer hMh hMm α s

/-- **The operator `∂ D_{α−1}` on `L²_α`** [DSS92, III.1.1.5, Remark (2) after Theorem 3,
p. 303]: the diagonal operator with eigenvalue `K_{α−1}(s + 1) = C(α − 1, s + 1, n, k)` on
`C^α_s(M_k)`. -/
def gegenbauerDualOperatorL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    CliffordBallL2 n α →ₗ.[ℝ] CliffordBallL2 n α :=
  gegenbauerDiagonalL2 hn hα fun i => gegenbauerDiracConstant n (α - 1) i.2 (i.1 + 1)

/-- **`∂ D_{α−1}` on the polynomials is essentially self-adjoint** in `L²_α`, with closure
`gegenbauerDualOperatorL2` [DSS92, III.1.1.5, Remark (2) after Theorem 3, p. 303]. -/
theorem closure_polynomialOperator_gegenbauerDualPolynomialOperator (hn : 0 < n) {α : ℝ}
    (hα : -1 < α) :
    (polynomialOperator (ballRestrictL2 hn hα) (ballRestrictL2 hn hα)
      (gegenbauerDualPolynomialOperator n α)).closure = gegenbauerDualOperatorL2 hn hα :=
  closure_polynomialOperator_eq_gegenbauerDiagonalL2 hn hα _ _ fun s _ _ hM =>
    gegenbauerDualPolynomialOperator_cliffordGegenbauer α s hM

/-- **`∂ D_{α−1}` is self-adjoint** in `L²_α` [DSS92, III.1.1.5, Remark (2) after Theorem 3,
p. 303]. -/
theorem isSelfAdjoint_gegenbauerDualOperatorL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    IsSelfAdjoint (gegenbauerDualOperatorL2 hn hα) :=
  isSelfAdjoint_gegenbauerDiagonalL2 hn hα _

/-- `∂ D_{α−1} C^α_s(M) = K_{α−1}(s + 1) C^α_s(M)` in `L²_α`. -/
theorem mem_graph_gegenbauerDualOperatorL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (s : ℕ) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    (ballRestrictL2 hn hα (cliffordGegenbauer α s M),
      gegenbauerDiracConstant n (α - 1) k (s + 1) •
        ballRestrictL2 hn hα (cliffordGegenbauer α s M)) ∈
        (gegenbauerDualOperatorL2 hn hα).graph :=
  mem_graph_gegenbauerDiagonalL2 hn hα _ s hM

/-- **The point spectrum of `∂ D_{α−1}`** [DSS92, III.1.1.5, Remark (2) after Theorem 3,
p. 303]: the eigenvalues are the `K_{α−1}(s + 1) = C(α − 1, s + 1, n, k)` with `M_k ≠ 0`. -/
theorem exists_mem_graph_gegenbauerDualOperatorL2_smul_iff (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (c : ℝ) :
    (∃ f ≠ 0, (f, c • f) ∈ (gegenbauerDualOperatorL2 hn hα).graph) ↔
      ∃ s k, ∃ M ∈ homogeneousMonogenicSubmodule n k, M ≠ 0 ∧
        gegenbauerDiracConstant n (α - 1) k (s + 1) = c :=
  exists_mem_graph_gegenbauerDiagonalL2_smul_iff hn hα _ c

/-- `α > 0` gives `α − 1 > −1`. -/
theorem neg_one_lt_sub_one_of_pos {α : ℝ} (hα : 0 < α) : -1 < α - 1 := by linarith

/-- On polynomials, for `α > 0`, `⟪∂ D_{α−1} P, P⟫_α = ‖D_{α−1} P‖²_{α−1}`
(`gegenbauerInner_cliffordGegenbauerStep` at `α − 1`): the source's reason for `∂ D_{α−1} ≥ 0`. -/
theorem inner_ballRestrictL2_gegenbauerDualPolynomialOperator (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (P : CliffordPolynomial n) :
    inner ℝ (ballRestrictL2 hn (neg_one_lt_zero.trans hα)
        (gegenbauerDualPolynomialOperator n α P)) (ballRestrictL2 hn (neg_one_lt_zero.trans hα) P) =
      ‖ballRestrictL2 hn (neg_one_lt_sub_one_of_pos hα)
        (cliffordGegenbauerStep (α - 1) P)‖ ^ 2 := by
  simp only [gegenbauerDualPolynomialOperator, LinearMap.comp_apply,
    polynomialDiracLinearMap_apply]
  rw [norm_sq_ballRestrictL2, gegenbauerInner_cliffordGegenbauerStep hn
    (neg_one_lt_sub_one_of_pos hα), sub_add_cancel, real_inner_comm, inner_ballRestrictL2]

/-- **`∂ D_{α−1}` is nonnegative** in `L²_α` for `α > 0` [DSS92, III.1.1.5, Remark (2) after
Theorem 3, p. 303]: its eigenvalues `K_{α−1}(s + 1)` are positive. -/
theorem inner_gegenbauerDualOperatorL2_self_nonneg (hn : 0 < n) {α : ℝ} (hα : 0 < α)
    (f : (gegenbauerDualOperatorL2 hn (neg_one_lt_zero.trans hα)).domain) :
    0 ≤ inner ℝ (gegenbauerDualOperatorL2 hn (neg_one_lt_zero.trans hα) f)
      (f : CliffordBallL2 n α) :=
  inner_diagonalOperator_self_nonneg _ (gegenbauerPieceL2_isHilbertSum hn _)
    (fun i => (gegenbauerDiracConstant_pos hn (neg_one_lt_sub_one_of_pos hα) i.2 (i.1 + 1)
      (Nat.succ_pos _)).le) f

/-- **The eigenvalues of `∂ D_{α−1} − D_α ∂`**: `K_{α−1}(s + 1) − K_α(s)` is `2α(n + 2k)` for
even `s` and `2α(2 − n − 2k)` for odd `s`. -/
theorem gegenbauerDiracConstant_sub_one_succ_sub (α : ℝ) (k s : ℕ) :
    gegenbauerDiracConstant n (α - 1) k (s + 1) - gegenbauerDiracConstant n α k s =
      if Even s then 2 * α * (n + 2 * k) else 2 * α * (2 - n - 2 * k) := by
  unfold gegenbauerDiracConstant
  by_cases hs : Even s <;> simp only [hs, Nat.even_add_one, not_true_eq_false, not_false_eq_true,
    ↓reduceIte] <;> push_cast <;> ring

/-- **`∂ D_{α−1} − D_α ∂` on the polynomials is essentially self-adjoint** in `L²_α`
[DSS92, III.1.1.5, Remark (2) after Theorem 3, p. 303]: "since the eigenspaces coincide", its
closure is the diagonal operator with eigenvalues `K_{α−1}(s + 1) − K_α(s)` on `C^α_s(M_k)`; on
polynomials the difference is `2α(n − 2Γ)`
(`polynomialDirac_cliffordGegenbauerStep_sub_eq_angular`).
-/
theorem isSelfAdjoint_closure_polynomialOperator_sub (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    IsSelfAdjoint (polynomialOperator (ballRestrictL2 hn hα) (ballRestrictL2 hn hα)
      (gegenbauerDualPolynomialOperator n α - gegenbauerPolynomialOperator n α)).closure := by
  rw [closure_polynomialOperator_eq_gegenbauerDiagonalL2 hn hα _
    (fun i => gegenbauerDiracConstant n (α - 1) i.2 (i.1 + 1) - gegenbauerDiracConstant n α i.2 i.1)
    fun s _ _ hM => by
      rw [LinearMap.sub_apply, gegenbauerDualPolynomialOperator_cliffordGegenbauer α s hM,
        gegenbauerPolynomialOperator_cliffordGegenbauer α s hM]
      exact (sub_smul _ _ _).symm]
  exact isSelfAdjoint_gegenbauerDiagonalL2 hn hα _


/-! ## The coefficients of the Corollary to Theorem 3 -/

/-- **The coefficients of the Clifford–Gegenbauer expansion** [DSS92, III.1.1.4, Corollary to
Theorem 3, p. 291]: if `p(x) M = ∑_{i ≤ d} aᵢ C^α_i(M)` (`exists_aeval_eq_sum_cliffordGegenbauer`)
with `M ≠ 0` homogeneous monogenic, then
`a_j = ⟪C^α_j(M), p(x) M⟫_α / ‖C^α_j(M)‖²_α`, the `L²_α` inner product being the scalar part of
the source's `(·, ·)_α`. -/
theorem eq_inner_div_norm_sq_cliffordGegenbauer (hn : 0 < n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (hM0 : M ≠ 0)
    (d : ℕ) (a : ℕ → ℝ) {j : ℕ} (hj : j ≤ d) :
    a j = inner ℝ (ballRestrictL2 hn hα (cliffordGegenbauer α j M))
        (ballRestrictL2 hn hα (∑ i ∈ Finset.range (d + 1), a i • cliffordGegenbauer α i M)) /
      ‖ballRestrictL2 hn hα (cliffordGegenbauer α j M)‖ ^ 2 := by
  have h0 : ‖ballRestrictL2 hn hα (cliffordGegenbauer α j M)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (ballRestrictL2_cliffordGegenbauer_ne_zero hn hα j hM hM0))
  rw [eq_div_iff h0, map_sum, inner_sum, Finset.sum_eq_single j]
  · rw [map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq]
  · intro i _ hij
    rw [map_smul, real_inner_smul_right,
      Submodule.isOrtho_iff_inner_eq.1 (cliffordGegenbauerL2_isOrtho hn hα (Or.inl (Ne.symm hij)))
        _ (ballRestrictL2_cliffordGegenbauer_mem hn hα j hM) _
        (ballRestrictL2_cliffordGegenbauer_mem hn hα i hM), mul_zero]
  · exact fun hj' => absurd (Finset.mem_range.2 (by omega)) hj'

end CliffordAnalysis
