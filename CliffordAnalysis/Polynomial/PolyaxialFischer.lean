/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerScalarPart
public import CliffordAnalysis.Polynomial.PolyaxialLaurent
public import Mathlib.RingTheory.Flat.Basic

/-!
# The block Fischer decomposition into separately monogenic pieces

[DSS92, II.2.2, pp. 231–235] splits `ℝᵐ = ℝ^{m₁} × ⋯ × ℝ^{m_n}`, `m_j ≥ 1` ([DSS92, II.2.1,
p. 229]), calls `M⁺_{(k)}` the polynomials `P` with `∂_{x_j} P = 0` and `P` homogeneous of degree
`k_j` in `x_j` for every block (p. 231), and proves in Theorem 2.2.1 (printed "Theorem 1.2.1",
pp. 232–234) that `L₂(S; V)` on the product of spheres is the orthogonal sum of the
`M_{(k)} = ∑_σ ⊕ ω^σ M⁰_{(k)}`, by applying the one-block decomposition block by block
(`f = ∑_{k₁} Π(k₁) f`, then `Π(k₂)` on each `Π(k₁) f`, p. 233). This file proves the
polynomial form of that decomposition, for blocks given as in `Polynomial/Polyaxial.lean`
(`blockDirac`, `blockPosition`, `blockEuler`, `blockPositionMonomial`): the Clifford
polynomials are the internal direct sum of the spaces `r^{2i} x^σ M⁺_{(k)}`.

## Main results

* `mem_span_oneBlockFischerGen` — **the one-block step**: a polynomial homogeneous in every
  block and killed by `∂_{x_l}` for the blocks `l` in a set `B ∌ j` is a sum of `x_j^a Q` with
  `∂_{x_j} Q = 0`, `∂_{x_l} Q = 0` for `l ∈ B`, `Q` homogeneous in every block. The proof
  inverts `∂_{x_j}` on such sums, `∂_{x_j}(x_j^{b+1} Q) = c(b + 1) x_j^b Q` with
  `c(b) = −b` for even `b`, `−(2k_j + m_j + b − 1)` for odd `b`
  (`blockDirac_blockPosition_iterate_succ`, `blockFischerConst`), by induction on the degree in
  `x_j`; that `E_j` has no eigenvalue `−1` (`eq_zero_of_blockEuler_eq_neg`) starts it.
* `mem_span_polyaxialFischerGen_finRange` — **block by block**, as in the proof of the theorem:
  every Clifford polynomial is a sum of `x_1^{e_1} ⋯ x_N^{e_N} P` with `P ∈ M⁺_{(k)}` for some
  `(k)`; `∂_{x_l}` anticommutes with `x_j` and `∂_{x_j}` for `l ≠ j`, so the pieces found for
  the block `j` stay in `ker ∂_{x_l}` for the blocks `l` already treated.
* `blockPositionProd_finRange_eq` — `x^e P = (−1)^{∑ ⌊e_j/2⌋} r^{2i} x^σ P` with `e = 2i + σ`,
  `σ ∈ {0, 1}ᴺ`, from `x_j² = −r_j²`: the pieces are the `r_1^{2i_1} ⋯ r_N^{2i_N} x^σ P`
  (`polyaxialFischerPiece`), the polynomial extensions `r^{2i + σ + (k)} ω^σ P(ω)` of the
  elements of `M^σ_{(k)}` ([DSS92, II.2.2, p. 231]).
* `cliffordFischerInner_polyaxialFischerPiece_eq_zero` — **the pieces are orthogonal** for the
  Clifford Fischer form unless `(i, σ, (k))` agree: `E_j` and `Γ_{ω_j}` are self-adjoint
  (`cliffordFischerInner_blockEuler`, `cliffordFischerInner_blockAngular`), with eigenvalues
  `2i_j + σ_j + k_j` and `(−1)^{σ_j + 1} k_j + σ_j (m_j − 1)` on `r^{2i} x^σ P`
  (`blockEuler_polyaxialFischerPiece`, `blockAngular_polyaxialFischerPiece`), and for
  `m_j ≥ 1` the two determine `(i_j, σ_j, k_j)` (`polyaxial_eigenvalues_inj`).
* `polyaxialFischer_isInternal` — **the decomposition**: for disjoint nonempty blocks, the
  Clifford polynomials are the internal direct sum of `r^{2i} x^σ M⁺_{(k)}` over
  `(i, σ, (k)) ∈ ℕᴺ × {0, 1}ᴺ × ℕᴺ`; with `polyaxialFischerPiece_injective`, the factors
  `P_{i,σ,(k)} ∈ M⁺_{(k)}` of `f = ∑ r^{2i} x^σ P_{i,σ,(k)}` are unique
  (`eq_zero_of_sum_polyaxialFischerPiece_eq_zero`).

## Conventions and deviations

`V` is `Cl_{0,m}` itself, as in `Spherical/Polyaxial/PolyaxialOrthogonality.lean`. The source states the
decomposition on `L₂(S; V)` with the projections `P^σ_{(k)}`, `Π_{(k)}` built from the reproducing
kernels `C⁺_{m_j,k_j}` ((2.2)–(2.3), p. 232); here it is the algebraic statement on polynomials,
whose restriction to `S` (where `r_j = 1`) is the polynomial part of `∑_{(k)} M_{(k)}`. The
separately monogenic factor is recovered without projections: the directness comes from the Clifford
Fischer form (`Polynomial/FischerInner.lean`, with its definite scalar part from
`Polynomial/FischerScalarPart.lean`), not from the Gaussian pairing of
`Spherical/Polyaxial/PolyaxialOrthogonality.lean`, which separates `σ` and `(k)` but not the radial powers
`r^{2i}`. The blocks need not cover all coordinates; uncovered coordinates are parameters. The `L₂`
completeness of Theorem 2.2.1 is `Spherical/Polyaxial/PolyaxialCompleteness.lean` (two blocks) and
`Spherical/Polyaxial/PolyaxialHilbertSum.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Block operators and the Fischer form -/

/-- `⟨f, xᵢ g⟩ = ⟨∂ᵢ f, g⟩`, the adjointness of `xᵢ` and `∂ᵢ` read from the right. -/
theorem cliffordFischerInner_polynomialCoordinateMultiplication_right (i : Fin n)
    (f g : CliffordPolynomial n) :
    cliffordFischerInner f (polynomialCoordinateMultiplication i g) =
      cliffordFischerInner (polynomialPartialDerivative i f) g := by
  rw [← cliffordFischerInner_conj (polynomialCoordinateMultiplication i g) f,
    cliffordFischerInner_polynomialCoordinateMultiplication, cliffordFischerInner_conj]

/-- **`E_S` is self-adjoint** for the Fischer form: `⟨E_S f, g⟩ = ⟨f, E_S g⟩`. -/
theorem cliffordFischerInner_blockEuler (S : Finset (Fin n)) (f g : CliffordPolynomial n) :
    cliffordFischerInner (blockEuler S f) g = cliffordFischerInner f (blockEuler S g) := by
  rw [blockEuler_apply, blockEuler_apply, cliffordFischerInner_sum_left,
    cliffordFischerInner_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordFischerInner_polynomialCoordinateMultiplication,
    cliffordFischerInner_polynomialCoordinateMultiplication_right]

/-- **`x_S` is adjoint to `−∂_{x_S}`** for the Fischer form: `⟨x_S f, g⟩ = −⟨f, ∂_{x_S} g⟩`,
the block form of `cliffordFischerInner_polynomialPosition`. -/
theorem cliffordFischerInner_blockPosition (S : Finset (Fin n)) (f g : CliffordPolynomial n) :
    cliffordFischerInner (blockPosition S f) g = -cliffordFischerInner f (blockDirac S g) := by
  rw [blockPosition_apply, cliffordFischerInner_sum_left, blockDirac_apply,
    cliffordFischerInner_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordFischerInner_generator_smul, cliffordFischerInner_polynomialCoordinateMultiplication,
    map_smul]

/-- `⟨f, x_S g⟩ = −⟨∂_{x_S} f, g⟩`. -/
theorem cliffordFischerInner_blockPosition_right (S : Finset (Fin n))
    (f g : CliffordPolynomial n) :
    cliffordFischerInner f (blockPosition S g) = -cliffordFischerInner (blockDirac S f) g := by
  rw [← cliffordFischerInner_conj (blockPosition S g) f, cliffordFischerInner_blockPosition,
    map_neg, cliffordFischerInner_conj]

/-- **`Γ_S` is self-adjoint** for the Fischer form: `⟨Γ_S f, g⟩ = ⟨f, Γ_S g⟩`. -/
theorem cliffordFischerInner_blockAngular (S : Finset (Fin n)) (f g : CliffordPolynomial n) :
    cliffordFischerInner (blockAngular S f) g = cliffordFischerInner f (blockAngular S g) := by
  simp only [blockAngular_apply, sub_eq_add_neg, cliffordFischerInner_add_left,
    cliffordFischerInner_add_right, cliffordFischerInner_neg_left, cliffordFischerInner_neg_right,
    cliffordFischerInner_blockPosition, cliffordFischerInner_blockPosition_right,
    cliffordFischerInner_blockEuler]

/-- Eigenvectors of a Fischer-self-adjoint operator with different real eigenvalues are
orthogonal. -/
theorem cliffordFischerInner_eq_zero_of_eigen {A : CliffordPolynomial n → CliffordPolynomial n}
    (hA : ∀ f g, cliffordFischerInner (A f) g = cliffordFischerInner f (A g))
    {a b : ℝ} (hab : a ≠ b) {f g : CliffordPolynomial n} (hf : A f = a • f) (hg : A g = b • g) :
    cliffordFischerInner f g = 0 := by
  have h := hA f g
  rw [hf, hg, cliffordFischerInner_real_smul_left, cliffordFischerInner_real_smul_right] at h
  have h' : (a - b) • cliffordFischerInner f g = 0 := by rw [sub_smul, h, sub_self]
  exact (smul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hab)

/-- **`E_S` has no eigenvalue `−1`**: `E_S h = −h` forces `h = 0`, since
`⟨E_S h, h⟩ = ∑_{i ∈ S} ⟨∂ᵢ h, ∂ᵢ h⟩` has nonnegative scalar part. -/
theorem eq_zero_of_blockEuler_eq_neg (S : Finset (Fin n)) {h : CliffordPolynomial n}
    (hE : blockEuler S h = -h) : h = 0 := by
  have h1 : cliffordFischerInner (blockEuler S h) h =
      ∑ i ∈ S, cliffordFischerInner (polynomialPartialDerivative i h)
        (polynomialPartialDerivative i h) := by
    rw [blockEuler_apply, cliffordFischerInner_sum_left]
    simp only [cliffordFischerInner_polynomialCoordinateMultiplication]
  rw [hE, cliffordFischerInner_neg_left] at h1
  have h2 := congrArg (cliffordScalarCoord n) h1
  rw [map_neg, map_sum] at h2
  have hnn : 0 ≤ ∑ i ∈ S, cliffordScalarCoord n (cliffordFischerInner
      (polynomialPartialDerivative i h) (polynomialPartialDerivative i h)) :=
    Finset.sum_nonneg fun i _ => cliffordScalarCoord_cliffordFischerInner_self_nonneg _
  have h3 := cliffordScalarCoord_cliffordFischerInner_self_nonneg h
  exact (cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff h).1 (by linarith)

/-! ### One block: `∂_{x_S}` on `x_S^b Q` -/

/-- `∂_{x_S} E_S = E_S ∂_{x_S} + ∂_{x_S}`. -/
theorem blockDirac_blockEuler_self (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    blockDirac S (blockEuler S f) = blockEuler S (blockDirac S f) + blockDirac S f := by
  classical
  simp only [blockDirac_apply, blockEuler_apply, map_sum, map_smul,
    polynomialPartialDerivative_coordinateMultiplication_apply, smul_add,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [polynomialPartialDerivative_comm_apply]
  · refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single_of_mem a ha fun b _ hba => by simp [hba]]
    simp

/-- `E_S ∂_{x_S} f = (c − 1) ∂_{x_S} f` when `E_S f = c f`. -/
theorem blockEuler_blockDirac_of_eq_smul (S : Finset (Fin n)) {c : ℝ}
    {f : CliffordPolynomial n} (hE : blockEuler S f = c • f) :
    blockEuler S (blockDirac S f) = (c - 1) • blockDirac S f := by
  have h := blockDirac_blockEuler_self S f
  rw [hE, map_smul] at h
  rw [eq_sub_of_add_eq h.symm]
  module

/-- `E_S x_S^b f = (c + b) x_S^b f` when `E_S f = c f`. -/
theorem blockEuler_blockPosition_iterate_self (S : Finset (Fin n)) {c : ℝ}
    {f : CliffordPolynomial n} (hE : blockEuler S f = c • f) (b : ℕ) :
    blockEuler S ((blockPosition S)^[b] f) = (c + b) • (blockPosition S)^[b] f := by
  induction b with
  | zero => simpa using hE
  | succ b ih =>
      rw [Function.iterate_succ_apply', blockEuler_blockPosition_self, ih, map_smul]
      push_cast
      module

/-- The constant `c(b)` in `∂_{x_S}(x_S^b Q) = c(b) x_S^{b−1} Q` for `Q` with `∂_{x_S} Q = 0`
and `E_S Q = k Q`, `m = #S`: `c(b) = −b` for even `b` and `c(b) = −(2k + m + b − 1)` for odd
`b`, the one-block form of `exists_polynomialDirac_polynomialPositionPower_succ`. -/
def blockFischerConst (m k b : ℕ) : ℝ :=
  if Even b then -(b : ℝ) else -(2 * (k : ℝ) + m + b - 1)

/-- The recursion `c(b + 1) = −c(b) − 2(k + b) − m`. -/
theorem blockFischerConst_succ (m k b : ℕ) :
    blockFischerConst m k (b + 1) = -blockFischerConst m k b - 2 * ((k : ℝ) + b) - m := by
  unfold blockFischerConst
  rcases Nat.even_or_odd b with hb | hb
  · simp only [hb, Nat.not_even_iff_odd.mpr hb.add_one, ↓reduceIte]; push_cast; ring
  · simp only [hb.add_one, Nat.not_even_iff_odd.mpr hb, ↓reduceIte]; push_cast; ring

/-- `c(b) ≠ 0` for `b ≥ 1` on a nonempty block. -/
theorem blockFischerConst_ne_zero {m k b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) :
    blockFischerConst m k b ≠ 0 := by
  unfold blockFischerConst
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  split_ifs <;> intro h <;> linarith

/-- **`∂_{x_S}` on `x_S^{b+1} Q`**: for `∂_{x_S} Q = 0` and `E_S Q = k Q`,
`∂_{x_S}(x_S^{b+1} Q) = c(b + 1) x_S^b Q`, by induction from the block anticommutator
`∂_{x_S} x_S + x_S ∂_{x_S} = −2E_S − #S`. -/
theorem blockDirac_blockPosition_iterate_succ (S : Finset (Fin n)) {k : ℕ}
    {Q : CliffordPolynomial n} (hD : blockDirac S Q = 0) (hE : blockEuler S Q = (k : ℝ) • Q)
    (b : ℕ) :
    blockDirac S ((blockPosition S)^[b + 1] Q) =
      blockFischerConst S.card k (b + 1) • (blockPosition S)^[b] Q := by
  induction b with
  | zero =>
      have h := blockDirac_blockPosition_anticomm S Q
      rw [hD, map_zero, add_zero, hE] at h
      rw [Function.iterate_one, h, Function.iterate_zero, id_eq, blockFischerConst]
      simp only [zero_add, Nat.not_even_one, ↓reduceIte, Nat.cast_one]
      module
  | succ b ih =>
      have h := blockDirac_blockPosition_anticomm S ((blockPosition S)^[b + 1] Q)
      rw [ih, map_smul, ← Function.iterate_succ_apply' (blockPosition S),
        ← Function.iterate_succ_apply' (blockPosition S),
        blockEuler_blockPosition_iterate_self S hE] at h
      rw [eq_sub_of_add_eq h, blockFischerConst_succ _ _ (b + 1)]
      push_cast
      module

/-! ### One block at a time -/

variable {N : ℕ}

/-- The pieces of the one-block Fischer step for the block `M_j`, of multidegree `d`: the
`x_j^a Q` with `∂_{x_j} Q = 0`, `∂_{x_l} Q = 0` for the blocks `l` in `B`, `Q` homogeneous in
every block, and `x_j^a Q` of degree `d_l` in `x_l` for every `l`. -/
def oneBlockFischerGen (M : Fin N → Finset (Fin n)) (j : Fin N) (B : Fin N → Prop)
    (d : Fin N → ℕ) : Set (CliffordPolynomial n) :=
  {F | ∃ (a : ℕ) (Q : CliffordPolynomial n) (k : Fin N → ℕ), F = (blockPosition (M j))^[a] Q ∧
    blockDirac (M j) Q = 0 ∧ (∀ l, B l → blockDirac (M l) Q = 0) ∧
    (∀ l, blockEuler (M l) Q = (k l : ℝ) • Q) ∧ (∀ l, blockEuler (M l) F = (d l : ℝ) • F)}

/-- The span of the pieces of multidegree `d` is homogeneous of multidegree `d`. -/
theorem blockEuler_of_mem_span_oneBlockFischerGen {M : Fin N → Finset (Fin n)} {j : Fin N}
    {B : Fin N → Prop} {d : Fin N → ℕ} {F : CliffordPolynomial n}
    (hF : F ∈ Submodule.span ℝ (oneBlockFischerGen M j B d)) (l : Fin N) :
    blockEuler (M l) F = (d l : ℝ) • F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨_, _, _, _, _, _, _, hE⟩ := hx
      exact hE l
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- The span of the pieces is killed by `∂_{x_l}` for the blocks `l ∈ B`. -/
theorem blockDirac_of_mem_span_oneBlockFischerGen {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {j : Fin N} {B : Fin N → Prop}
    (hjB : ¬B j) {d : Fin N → ℕ} {F : CliffordPolynomial n}
    (hF : F ∈ Submodule.span ℝ (oneBlockFischerGen M j B d)) {l : Fin N} (hl : B l) :
    blockDirac (M l) F = 0 := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, Q, _, rfl, _, hB, _, _⟩ := hx
      have hlj : l ≠ j := fun h => hjB (h ▸ hl)
      exact blockDirac_blockPosition_iterate_eq_zero (hdisj l j hlj) (hB l hl) a
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, hx, smul_zero]

/-- **The inverse of `∂_{x_j}` on the pieces**: every element of the span of the pieces of
multidegree `d` is `∂_{x_j} u` for some `u` in the span of the pieces of multidegree
`d + e_j`, namely `x_j^a Q = ∂_{x_j}(c(a + 1)⁻¹ x_j^{a+1} Q)`. -/
theorem exists_blockDirac_eq_of_mem_span_oneBlockFischerGen {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {j : Fin N} (hne : (M j).Nonempty)
    {B : Fin N → Prop} {d d' : Fin N → ℕ} (hdj : d' j = d j + 1)
    (hd : ∀ l, l ≠ j → d' l = d l) {g : CliffordPolynomial n}
    (hg : g ∈ Submodule.span ℝ (oneBlockFischerGen M j B d)) :
    ∃ u ∈ Submodule.span ℝ (oneBlockFischerGen M j B d'), blockDirac (M j) u = g := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨a, Q, k, rfl, hD, hB, hEQ, hE⟩ := hx
      have hc := blockFischerConst_ne_zero (k := k j) (Finset.card_pos.mpr hne)
        (Nat.le_add_left 1 a)
      refine ⟨(blockFischerConst (M j).card (k j) (a + 1))⁻¹ • (blockPosition (M j))^[a + 1] Q,
        Submodule.smul_mem _ _
          (Submodule.subset_span ⟨a + 1, Q, k, rfl, hD, hB, hEQ, fun l => ?_⟩), ?_⟩
      · rw [Function.iterate_succ_apply']
        rcases eq_or_ne l j with rfl | hlj
        · rw [blockEuler_blockPosition_self, hE, map_smul, hdj]
          push_cast
          module
        · rw [blockEuler_blockPosition_comm (hdisj l j hlj), hE, map_smul, hd l hlj]
      · rw [map_smul, blockDirac_blockPosition_iterate_succ (M j) hD (hEQ j), smul_smul,
          inv_mul_cancel₀ hc, one_smul]
  | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  | add x y _ _ hx hy =>
      obtain ⟨u, hu, rfl⟩ := hx
      obtain ⟨v, hv, rfl⟩ := hy
      exact ⟨u + v, Submodule.add_mem _ hu hv, map_add _ _ _⟩
  | smul c x _ hx =>
      obtain ⟨u, hu, rfl⟩ := hx
      exact ⟨c • u, Submodule.smul_mem _ c hu, map_smul _ _ _⟩

/-- **The one-block Fischer decomposition, relative to other blocks**: a polynomial `f`
homogeneous of degree `d_l` in `x_l` for every block and killed by `∂_{x_l}` for `l ∈ B`,
`j ∉ B`, is a sum of pieces `x_j^a Q` with `∂_{x_j} Q = 0`, `∂_{x_l} Q = 0` for `l ∈ B`, `Q`
homogeneous in every block; the polynomial form of the step `f = ∑_{k₁} Π(k₁) f` in the proof
of [DSS92, II.2.2, Theorem 2.2.1, p. 233]. -/
theorem mem_span_oneBlockFischerGen {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) {j : Fin N} (hne : (M j).Nonempty)
    {B : Fin N → Prop} (hjB : ¬B j) :
    ∀ (t : ℕ) (d : Fin N → ℕ) (f : CliffordPolynomial n), d j = t →
      (∀ l, blockEuler (M l) f = (d l : ℝ) • f) → (∀ l, B l → blockDirac (M l) f = 0) →
      f ∈ Submodule.span ℝ (oneBlockFischerGen M j B d) := by
  intro t
  induction t with
  | zero =>
      intro d f hdj hE hB
      have hg : blockDirac (M j) f = 0 := eq_zero_of_blockEuler_eq_neg (M j) (by
        rw [blockEuler_blockDirac_of_eq_smul (M j) (hE j), hdj, Nat.cast_zero, zero_sub]
        exact neg_one_smul ℝ (blockDirac (M j) f))
      exact Submodule.subset_span ⟨0, f, d, rfl, hg, hB, hE, hE⟩
  | succ t ih =>
      intro d f hdj hE hB
      have hgE : ∀ l, blockEuler (M l) (blockDirac (M j) f) =
          ((Function.update d j t l : ℕ) : ℝ) • blockDirac (M j) f := by
        intro l
        rcases eq_or_ne l j with rfl | hlj
        · rw [blockEuler_blockDirac_of_eq_smul _ (hE l), Function.update_self, hdj]
          push_cast
          ring_nf
        · rw [blockEuler_blockDirac_comm (hdisj l j hlj), hE l, map_smul,
            Function.update_of_ne hlj]
      have hgB : ∀ l, B l → blockDirac (M l) (blockDirac (M j) f) = 0 := by
        intro l hl
        have hlj : l ≠ j := fun h => hjB (h ▸ hl)
        rw [eq_neg_of_add_eq_zero_left (blockDirac_anticomm (hdisj l j hlj) f), hB l hl,
          map_zero, neg_zero]
      have hg := ih (Function.update d j t) _ (Function.update_self ..) hgE hgB
      obtain ⟨u, hu, hDu⟩ := exists_blockDirac_eq_of_mem_span_oneBlockFischerGen hdisj hne
        (d := Function.update d j t) (d' := d) (by rw [Function.update_self, hdj])
        (fun l hl => (Function.update_of_ne hl _ _).symm) hg
      have hrest : f - u ∈ oneBlockFischerGen M j B d := by
        have hEr : ∀ l, blockEuler (M l) (f - u) = (d l : ℝ) • (f - u) := fun l => by
          rw [map_sub, hE l, blockEuler_of_mem_span_oneBlockFischerGen hu l, smul_sub]
        refine ⟨0, f - u, d, rfl, ?_, fun l hl => ?_, hEr, hEr⟩
        · rw [map_sub, hDu, sub_self]
        · rw [map_sub, hB l hl, blockDirac_of_mem_span_oneBlockFischerGen hdisj hjB hu hl,
            sub_zero]
      simpa using Submodule.add_mem _ (Submodule.subset_span hrest) hu

/-! ### All blocks -/

/-- The products `x_{l₁}^{e(l₁)} ⋯ x_{l_r}^{e(l_r)} P` along a list of blocks, `P` separately
monogenic and homogeneous in every block. -/
def polyaxialFischerGen (M : Fin N → Finset (Fin n)) (l : List (Fin N)) :
    Set (CliffordPolynomial n) :=
  {F | ∃ (e : Fin N → ℕ) (P : CliffordPolynomial n) (k : Fin N → ℕ),
    F = blockPositionProd M e l P ∧ (∀ j, blockDirac (M j) P = 0) ∧
      (∀ j, blockEuler (M j) P = (k j : ℝ) • P)}

/-- `x_{l₁}^{e(l₁)} ⋯ f` only sees the exponents of the blocks in the list. -/
theorem blockPositionProd_congr_of_mem {M : Fin N → Finset (Fin n)} {e e' : Fin N → ℕ}
    (f : CliffordPolynomial n) :
    ∀ l : List (Fin N), (∀ i ∈ l, e i = e' i) →
      blockPositionProd M e l f = blockPositionProd M e' l f
  | [], _ => rfl
  | i :: l, he => by
      rw [blockPositionProd, blockPositionProd, he i (List.mem_cons_self ..),
        blockPositionProd_congr_of_mem f l fun i' hi' => he i' (List.mem_cons_of_mem _ hi')]

/-- **The block Fischer decomposition along a list of blocks**: a polynomial homogeneous in
every block and killed by `∂_{x_j}` for the blocks `j` not in the list is a sum of products
`x_{l₁}^{e(l₁)} ⋯ x_{l_r}^{e(l_r)} P` with `P` separately monogenic, by induction on the list,
one block at a time (the proof of [DSS92, II.2.2, Theorem 2.2.1, pp. 233–234]). -/
theorem mem_span_polyaxialFischerGen {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty) :
    ∀ l : List (Fin N), l.Nodup → ∀ (d : Fin N → ℕ) (f : CliffordPolynomial n),
      (∀ j, blockEuler (M j) f = (d j : ℝ) • f) → (∀ j, j ∉ l → blockDirac (M j) f = 0) →
      f ∈ Submodule.span ℝ (polyaxialFischerGen M l)
  | [], _, d, f, hE, hD => Submodule.subset_span ⟨0, f, d, rfl, fun j => hD j (by simp), hE⟩
  | j :: l, hl, d, f, hE, hD => by
      rw [List.nodup_cons] at hl
      have h1 := mem_span_oneBlockFischerGen hdisj (hne j) (B := fun i => i ∉ j :: l)
        (by simp) (d j) d f rfl hE hD
      refine Submodule.span_le.mpr ?_ h1
      rintro F ⟨a, Q, k, rfl, hDQ, hBQ, hEQ, -⟩
      have hQ : Q ∈ Submodule.span ℝ (polyaxialFischerGen M l) :=
        mem_span_polyaxialFischerGen hdisj hne l hl.2 k Q hEQ fun i hi => by
          rcases eq_or_ne i j with rfl | hij
          · exact hDQ
          · exact hBQ i (by simp [hij, hi])
      have h2 := Submodule.apply_mem_span_image_of_mem_span ((blockPosition (M j)) ^ a) hQ
      rw [Module.End.pow_apply] at h2
      refine Submodule.span_mono ?_ h2
      rintro _ ⟨G, ⟨e, P, k', rfl, hDP, hEP⟩, rfl⟩
      refine ⟨Function.update e j a, P, k', ?_, hDP, hEP⟩
      rw [Module.End.pow_apply, blockPositionProd, Function.update_self,
        blockPositionProd_congr_of_mem P l fun i hi =>
          (Function.update_of_ne (fun h : i = j => hl.1 (h ▸ hi)) _ _).symm]

/-- `xᵢ ∂ᵢ x^s = sᵢ x^s` on a monomial. -/
theorem X_mul_pderiv_monomial {ι : Type*} (i : ι) (s : ι →₀ ℕ) (c : ℝ) :
    MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial s c) =
      (s i : ℝ) • MvPolynomial.monomial s c := by
  classical
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.smul_monomial]
  by_cases hs : s i = 0
  · simp [hs]
  · have hle : Finsupp.single i 1 ≤ s := by
      rw [Finsupp.single_le_iff]
      omega
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, add_tsub_cancel_of_le hle, smul_eq_mul]
    ring_nf

/-- A monomial is homogeneous in every block: `E_S (a xᵘ) = (∑_{i ∈ S} uᵢ) a xᵘ`. -/
theorem blockEuler_tmul_monomial (S : Finset (Fin n)) (a : EuclideanCliffordAlgebra n)
    (u : Fin n →₀ ℕ) (c : ℝ) :
    blockEuler S (a ⊗ₜ[ℝ] MvPolynomial.monomial u c) =
      ((∑ i ∈ S, u i : ℕ) : ℝ) • (a ⊗ₜ[ℝ] MvPolynomial.monomial u c) := by
  rw [blockEuler_apply, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show a ⊗ₜ[ℝ] MvPolynomial.monomial u c = CliffordPolynomial.tmul a
      (MvPolynomial.monomial u c) from rfl, polynomialPartialDerivative_tmul,
    polynomialCoordinateMultiplication_tmul, X_mul_pderiv_monomial, CliffordPolynomial.tmul,
    TensorProduct.tmul_smul]

/-- **The block Fischer decomposition** ([DSS92, II.2.2, Theorem 2.2.1, pp. 232–234], at the
polynomial level): for disjoint nonempty blocks, every Clifford polynomial is a sum of products
`x_1^{e_1} ⋯ x_N^{e_N} P` with `P` separately monogenic and homogeneous in every block. -/
theorem mem_span_polyaxialFischerGen_finRange {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (f : CliffordPolynomial n) :
    f ∈ Submodule.span ℝ (polyaxialFischerGen M (List.finRange N)) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      refine MvPolynomial.induction_on' p (fun u c => ?_) (fun p q hp hq => ?_)
      · exact mem_span_polyaxialFischerGen hdisj hne _ (List.nodup_finRange N)
          (fun j => ∑ i ∈ M j, u i) _ (fun j => blockEuler_tmul_monomial _ a u c)
          (fun j hj => absurd (List.mem_finRange j) hj)
      · rw [TensorProduct.tmul_add]; exact add_mem hp hq
  | add x y hx hy => exact add_mem hx hy

/-! ### The form `r^{2i} x^σ P` -/

/-- `1 F = F`. -/
theorem polynomialScalarMul_one (F : CliffordPolynomial n) : polynomialScalarMul 1 F = F := by
  rw [← MvPolynomial.C_1, polynomialScalarMul_C, one_smul]

/-- `x_S^a (c F) = c x_S^a F` for real `c`. -/
theorem blockPosition_iterate_smul (S : Finset (Fin n)) (a : ℕ) (c : ℝ)
    (F : CliffordPolynomial n) :
    (blockPosition S)^[a] (c • F) = c • (blockPosition S)^[a] F := by
  rw [← Module.End.pow_apply, map_smul, Module.End.pow_apply]

/-- `x_S^a (g F) = g x_S^a F` for a scalar polynomial `g`. -/
theorem blockPosition_iterate_scalarMul (S : Finset (Fin n)) (a : ℕ)
    (g : MvPolynomial (Fin n) ℝ) (F : CliffordPolynomial n) :
    (blockPosition S)^[a] (polynomialScalarMul g F) =
      polynomialScalarMul g ((blockPosition S)^[a] F) := by
  induction a with
  | zero => rfl
  | succ a ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        polynomialScalarMul_blockPosition]

/-- **`x_S^{2q + r} = (−1)^q r_S^{2q} x_S^r`**, from `x_S² = −r_S²` ([DSS92, II.2.1, p. 229]). -/
theorem blockPosition_iterate_two_mul_add (S : Finset (Fin n)) (q r : ℕ)
    (F : CliffordPolynomial n) :
    (blockPosition S)^[2 * q + r] F =
      ((-1 : ℝ) ^ q) • polynomialScalarMul (blockRadiusSq S ^ q) ((blockPosition S)^[r] F) := by
  induction q with
  | zero => simp [polynomialScalarMul_one]
  | succ q ih =>
      rw [show 2 * (q + 1) + r = 2 + (2 * q + r) by ring, Function.iterate_add_apply, ih,
        show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one,
        map_smul, map_smul, blockPosition_blockPosition_self_eq_scalarMul,
        ← polynomialScalarMul_mul, pow_succ, pow_succ, mul_comm (blockRadiusSq S ^ q),
        polynomialScalarMul_mul]
      module

/-- `x_{l₁}^{e(l₁)} ⋯ P = (−1)^{∑ ⌊e/2⌋} (∏ r_l^{2⌊e(l)/2⌋}) x_{l₁}^{e(l₁) mod 2} ⋯ P` along a
list of blocks. -/
theorem blockPositionProd_eq_smul_scalarMul (M : Fin N → Finset (Fin n)) (e : Fin N → ℕ)
    (P : CliffordPolynomial n) :
    ∀ l : List (Fin N), blockPositionProd M e l P =
      ((-1 : ℝ) ^ (l.map fun j => e j / 2).sum) •
        polynomialScalarMul (l.map fun j => blockRadiusSq (M j) ^ (e j / 2)).prod
          (blockPositionProd M (fun j => e j % 2) l P)
  | [] => by simp [blockPositionProd, polynomialScalarMul_one]
  | j :: l => by
      rw [blockPositionProd, blockPositionProd_eq_smul_scalarMul M e P l, blockPositionProd,
        blockPosition_iterate_smul, blockPosition_iterate_scalarMul]
      conv_lhs => rw [← Nat.div_add_mod (e j) 2, blockPosition_iterate_two_mul_add]
      rw [LinearMap.map_smul_of_tower, ← polynomialScalarMul_mul, smul_smul, List.map_cons,
        List.map_cons, List.sum_cons, List.prod_cons, mul_comm _ (blockRadiusSq (M j) ^ _),
        pow_add, mul_comm ((-1 : ℝ) ^ _)]

/-- The radial factor `r^{2i} = r_1^{2i_1} ⋯ r_N^{2i_N}` as `blockRadial` of a monomial. -/
theorem blockRadial_monomial (M : Fin N → Finset (Fin n)) (i : Fin N →₀ ℕ) :
    blockRadial M (MvPolynomial.monomial i 1) = ∏ j, blockRadiusSq (M j) ^ i j := by
  rw [blockRadial, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ fun j => pow_zero _]

/-- **The pieces `r^{2i} x^σ P`** of the block Fischer decomposition, as a real-linear map of
`P`: `r^{2i} = r_1^{2i_1} ⋯ r_N^{2i_N}`, `x^σ = x_1^{σ_1} ⋯ x_N^{σ_N}` ([DSS92, II.2.2,
p. 231]; [DSS92, II.2.3.4, (2.6), p. 238]). -/
def polyaxialFischerPiece (M : Fin N → Finset (Fin n)) (i : Fin N →₀ ℕ) (s : Fin N → Bool) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n where
  toFun P := polynomialScalarMul (blockRadial M (MvPolynomial.monomial i 1))
    (blockPositionMonomial M s P)
  map_add' P Q := by
    rw [← map_add]
    congr 1
    simp only [blockPositionMonomial]
    generalize List.finRange N = l
    induction l with
    | nil => rfl
    | cons j l ih => rw [blockPositionProd, blockPositionProd, blockPositionProd, ih,
        ← Module.End.pow_apply, map_add, Module.End.pow_apply, Module.End.pow_apply]
  map_smul' c P := by
    rw [RingHom.id_apply, ← LinearMap.map_smul_of_tower]
    congr 1
    simp only [blockPositionMonomial]
    generalize List.finRange N = l
    induction l with
    | nil => rfl
    | cons j l ih => rw [blockPositionProd, blockPositionProd, ih, blockPosition_iterate_smul]

/-- `r^{2i} x^σ P`, unfolding the definition. -/
theorem polyaxialFischerPiece_apply (M : Fin N → Finset (Fin n)) (i : Fin N →₀ ℕ)
    (s : Fin N → Bool) (P : CliffordPolynomial n) :
    polyaxialFischerPiece M i s P = polynomialScalarMul (blockRadial M (MvPolynomial.monomial i 1))
      (blockPositionMonomial M s P) := rfl

/-- **`x^e P = ± r^{2i} x^σ P`** with `e = 2i + σ`: a product `x_1^{e_1} ⋯ x_N^{e_N} P` is a
signed piece. -/
theorem blockPositionProd_finRange_eq (M : Fin N → Finset (Fin n)) (e : Fin N → ℕ)
    (P : CliffordPolynomial n) :
    blockPositionProd M e (List.finRange N) P =
      ((-1 : ℝ) ^ ∑ j, e j / 2) • polyaxialFischerPiece M
        (Finsupp.equivFunOnFinite.symm fun j => e j / 2) (fun j => Nat.bodd (e j)) P := by
  rw [blockPositionProd_eq_smul_scalarMul, polyaxialFischerPiece_apply, blockRadial_monomial,
    Fin.sum_univ_def, blockPositionMonomial]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, ← Nat.mod_two_of_bodd]
  rw [Fin.prod_univ_def]

/-! ### Eigenvalues and orthogonality of the pieces -/

/-- `E_S (g F) = g E_S F + (∑_{i ∈ S} xᵢ ∂ᵢ g) F`, specialised to radial `g = G(r²)`:
`E_j (G(r²) F) = G(r²) E_j F + 2 (s_j ∂_j G)(r²) F`. -/
theorem blockEuler_blockRadial_mul (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (j : Fin N) (G : MvPolynomial (Fin N) ℝ)
    (F : CliffordPolynomial n) :
    blockEuler (M j) (polynomialScalarMul (blockRadial M G) F) =
      polynomialScalarMul (blockRadial M G) (blockEuler (M j) F) +
        (2 : ℝ) • polynomialScalarMul (blockRadial M (MvPolynomial.X j * MvPolynomial.pderiv j G))
          F := by
  have hX : blockRadial M (MvPolynomial.X j * MvPolynomial.pderiv j G) =
      ∑ i ∈ M j, MvPolynomial.X i ^ 2 * blockRadial M (MvPolynomial.pderiv j G) := by
    simp [blockRadial, blockRadiusSq, Finset.sum_mul]
  rw [hX, blockEuler_apply, blockEuler_apply, polynomialScalarMul_sum, Finset.smul_sum, map_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [polynomialPartialDerivative_scalarMul, map_add, pderiv_blockRadial M hdisj hi,
    polynomialCoordinateMultiplication_eq_scalarMul,
    polynomialCoordinateMultiplication_eq_scalarMul]
  simp only [polynomialCoordinateMultiplication_eq_scalarMul, ← polynomialScalarMul_mul]
  rw [mul_comm (MvPolynomial.X i) (blockRadial M G), add_comm,
    show MvPolynomial.X i * (2 * MvPolynomial.X i * blockRadial M (MvPolynomial.pderiv j G)) =
      MvPolynomial.X i ^ 2 * blockRadial M (MvPolynomial.pderiv j G) +
        MvPolynomial.X i ^ 2 * blockRadial M (MvPolynomial.pderiv j G) by ring,
    polynomialScalarMul_add, two_smul]

/-- **`Γ_{ω_j}` is angular**: it commutes with radial factors, `Γ_j (G(r²) F) = G(r²) Γ_j F`. -/
theorem blockAngular_blockRadial_mul (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (j : Fin N) (G : MvPolynomial (Fin N) ℝ)
    (F : CliffordPolynomial n) :
    blockAngular (M j) (polynomialScalarMul (blockRadial M G) F) =
      polynomialScalarMul (blockRadial M G) (blockAngular (M j) F) := by
  have hX : blockRadial M (MvPolynomial.X j * MvPolynomial.pderiv j G) =
      blockRadial M (MvPolynomial.pderiv j G) * blockRadiusSq (M j) := by
    simp [blockRadial, mul_comm]
  rw [blockAngular_apply, blockAngular_apply, blockDirac_blockRadial_mul M hdisj,
    blockEuler_blockRadial_mul M hdisj, hX, map_add, map_smul,
    ← polynomialScalarMul_blockPosition, ← polynomialScalarMul_blockPosition,
    blockPosition_blockPosition_self_eq_scalarMul, map_neg, ← polynomialScalarMul_mul, map_sub,
    map_neg]
  module

/-- `E_j (x_{l₁}^{e(l₁)} ⋯ P) = (c + e_j [j ∈ l]) x_{l₁}^{e(l₁)} ⋯ P` along a list without
repetitions, for `E_j P = c P`. -/
theorem blockEuler_blockPositionProd_nodup {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (e : Fin N → ℕ) {j : Fin N} {c : ℝ}
    {P : CliffordPolynomial n} (hE : blockEuler (M j) P = c • P) :
    ∀ l : List (Fin N), l.Nodup →
      blockEuler (M j) (blockPositionProd M e l P) =
        (c + if j ∈ l then (e j : ℝ) else 0) • blockPositionProd M e l P
  | [], _ => by simpa [blockPositionProd] using hE
  | i :: l, hl => by
      rw [List.nodup_cons] at hl
      rw [blockPositionProd]
      rcases eq_or_ne j i with rfl | hij
      · rw [blockEuler_blockPosition_iterate_self (M j)
          (blockEuler_blockPositionProd_nodup hdisj e hE l hl.2)]
        simp [hl.1]
      · rw [blockEuler_blockPosition_iterate_of_eq_smul (hdisj j i hij)
          (blockEuler_blockPositionProd_nodup hdisj e hE l hl.2)]
        simp [hij]

/-- **`r^{2i} x^σ P` has degree `2i_j + σ_j + k_j` in `x_j`** for `P ∈ M⁺_{(k)}`. -/
theorem blockEuler_polyaxialFischerPiece {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P)
    (i : Fin N →₀ ℕ) (s : Fin N → Bool) (j : Fin N) :
    blockEuler (M j) (polyaxialFischerPiece M i s P) =
      ((2 * i j + (s j).toNat + k j : ℕ) : ℝ) • polyaxialFischerPiece M i s P := by
  have hx : blockEuler (M j) (blockPositionMonomial M s P) =
      ((k j : ℝ) + (s j).toNat) • blockPositionMonomial M s P := by
    rw [blockPositionMonomial, blockEuler_blockPositionProd_nodup hdisj _ (hE j) _
      (List.nodup_finRange N)]
    simp
  rw [polyaxialFischerPiece_apply, blockEuler_blockRadial_mul M hdisj, hx,
    X_mul_pderiv_monomial]
  simp only [blockRadial, map_smul]
  rw [← blockRadial, polynomialScalarMul_smul, LinearMap.map_smul_of_tower, smul_smul]
  push_cast
  module

/-- **`r^{2i} x^σ P` is an eigenvector of `Γ_{ω_j}`** with the eigenvalue
`(−1)^{σ_j + 1} k_j + σ_j (m_j − 1)` of `x^σ P` ([DSS92, II.2.3.4, (2.7), p. 238]). -/
theorem blockAngular_polyaxialFischerPiece {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (k : Fin N → ℕ)
    {P : CliffordPolynomial n} (hD : ∀ j, blockDirac (M j) P = 0)
    (hE : ∀ j, blockEuler (M j) P = (k j : ℝ) • P) (i : Fin N →₀ ℕ) (s : Fin N → Bool)
    (j : Fin N) :
    blockAngular (M j) (polyaxialFischerPiece M i s P) =
      ((-1 : ℝ) ^ ((s j).toNat + 1) * k j + (s j).toNat * ((M j).card - 1)) •
        polyaxialFischerPiece M i s P := by
  rw [polyaxialFischerPiece_apply, blockAngular_blockRadial_mul M hdisj,
    blockAngular_blockPositionMonomial M hdisj k hD hE, LinearMap.map_smul_of_tower]

/-- The two eigenvalues separate the pieces of one block: for `m ≥ 1`, the degree
`2a + b + k` and the `Γ`-eigenvalue `(−1)^{b+1} k + b (m − 1)` determine `a`, `b ∈ {0, 1}`
and `k`. -/
theorem polyaxial_eigenvalues_inj {m a a' k k' : ℕ} {b b' : Bool} (hm : 1 ≤ m)
    (hE : ((2 * a + b.toNat + k : ℕ) : ℝ) = ((2 * a' + b'.toNat + k' : ℕ) : ℝ))
    (hG : (-1 : ℝ) ^ (b.toNat + 1) * k + b.toNat * ((m : ℝ) - 1) =
      (-1 : ℝ) ^ (b'.toNat + 1) * k' + b'.toNat * ((m : ℝ) - 1)) :
    a = a' ∧ b = b' ∧ k = k' := by
  have hE' : 2 * a + b.toNat + k = 2 * a' + b'.toNat + k' := by exact_mod_cast hE
  cases b <;> cases b' <;> simp at hG hE' <;> first
    | have h2 : k = k' := by exact_mod_cast hG
      exact ⟨by omega, rfl, h2⟩
    | have h1 : ((k + k' + m : ℕ) : ℝ) = 1 := by push_cast; linarith
      have h2 : k + k' + m = 1 := by exact_mod_cast h1
      omega

/-- **`M⁺_{(k)}`**, the inner separately spherical monogenic polynomials of degree `(k)`
([DSS92, II.2.2, p. 231]): `∂_{x_j} P = 0` and `E_j P = k_j P` for every block. -/
def blockMonogenicSubmodule (M : Fin N → Finset (Fin n)) (k : Fin N → ℕ) :
    Submodule ℝ (CliffordPolynomial n) where
  carrier := {P | ∀ j, blockDirac (M j) P = 0 ∧ blockEuler (M j) P = (k j : ℝ) • P}
  add_mem' {P Q} hP hQ j := ⟨by rw [map_add, (hP j).1, (hQ j).1, add_zero],
    by rw [map_add, (hP j).2, (hQ j).2, smul_add]⟩
  zero_mem' j := ⟨map_zero _, by rw [map_zero, smul_zero]⟩
  smul_mem' c P hP j := ⟨by rw [map_smul, (hP j).1, smul_zero],
    by rw [map_smul, (hP j).2, smul_comm]⟩

/-- Membership in `M⁺_{(k)}`. -/
theorem mem_blockMonogenicSubmodule {M : Fin N → Finset (Fin n)} {k : Fin N → ℕ}
    {P : CliffordPolynomial n} :
    P ∈ blockMonogenicSubmodule M k ↔
      ∀ j, blockDirac (M j) P = 0 ∧ blockEuler (M j) P = (k j : ℝ) • P :=
  Iff.rfl

/-- **The pieces are Fischer-orthogonal** ([DSS92, II.2.2, Remarks 2.2.2 (1)–(2),
pp. 234–235, at the polynomial level]): for disjoint nonempty blocks, `P ∈ M⁺_{(k)}`,
`Q ∈ M⁺_{(k')}` and `(i, σ, k) ≠ (i', σ', k')`, `⟨r^{2i} x^σ P, r^{2i'} x^{σ'} Q⟩ = 0`. -/
theorem cliffordFischerInner_polyaxialFischerPiece_eq_zero {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    {t t' : (Fin N →₀ ℕ) × (Fin N → Bool) × (Fin N → ℕ)} (htt : t ≠ t')
    {P Q : CliffordPolynomial n} (hP : P ∈ blockMonogenicSubmodule M t.2.2)
    (hQ : Q ∈ blockMonogenicSubmodule M t'.2.2) :
    cliffordFischerInner (polyaxialFischerPiece M t.1 t.2.1 P)
      (polyaxialFischerPiece M t'.1 t'.2.1 Q) = 0 := by
  obtain ⟨i, s, k⟩ := t
  obtain ⟨i', s', k'⟩ := t'
  by_cases h : ∃ j, ((2 * i j + (s j).toNat + k j : ℕ) : ℝ) ≠
      ((2 * i' j + (s' j).toNat + k' j : ℕ) : ℝ)
  · obtain ⟨j, hj⟩ := h
    exact cliffordFischerInner_eq_zero_of_eigen (cliffordFischerInner_blockEuler (M j)) hj
      (blockEuler_polyaxialFischerPiece hdisj k (fun j => (hP j).2) i s j)
      (blockEuler_polyaxialFischerPiece hdisj k' (fun j => (hQ j).2) i' s' j)
  by_cases h' : ∃ j, (-1 : ℝ) ^ ((s j).toNat + 1) * k j + (s j).toNat * ((M j).card - 1) ≠
      (-1 : ℝ) ^ ((s' j).toNat + 1) * k' j + (s' j).toNat * ((M j).card - 1)
  · obtain ⟨j, hj⟩ := h'
    exact cliffordFischerInner_eq_zero_of_eigen (cliffordFischerInner_blockAngular (M j)) hj
      (blockAngular_polyaxialFischerPiece hdisj k (fun j => (hP j).1) (fun j => (hP j).2) i s j)
      (blockAngular_polyaxialFischerPiece hdisj k' (fun j => (hQ j).1) (fun j => (hQ j).2) i'
        s' j)
  simp only [ne_eq, not_exists, not_not] at h h'
  have hsep := fun j => polyaxial_eigenvalues_inj (Finset.card_pos.mpr (hne j)) (h j) (h' j)
  exact absurd (Prod.ext (Finsupp.ext fun j => (hsep j).1)
    (Prod.ext (funext fun j => (hsep j).2.1) (funext fun j => (hsep j).2.2))) htt

/-! ### The decomposition -/

/-- **The block Fischer decomposition** ([DSS92, II.2.2, Theorem 2.2.1 (printed
"Theorem 1.2.1"), pp. 232–234, and Remarks 2.2.2, pp. 234–235, at the polynomial level]): for a
splitting into disjoint nonempty blocks `M_1, …, M_N`, the Clifford polynomials are the internal
direct sum, over `i ∈ ℕᴺ`, `σ ∈ {0, 1}ᴺ` and `(k) ∈ ℕᴺ`, of the spaces
`r_1^{2i_1} ⋯ r_N^{2i_N} x^σ M⁺_{(k)}`: every polynomial is a finite sum
`∑ r^{2i} x^σ P_{i,σ,(k)}` with `P_{i,σ,(k)}` separately monogenic of degree `(k)`, and the
summands are unique. -/
theorem polyaxialFischer_isInternal (M : Fin N → Finset (Fin n))
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty) :
    DirectSum.IsInternal fun t : (Fin N →₀ ℕ) × (Fin N → Bool) × (Fin N → ℕ) =>
      (blockMonogenicSubmodule M t.2.2).map (polyaxialFischerPiece M t.1 t.2.1) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro t
    rw [Submodule.disjoint_def]
    rintro _ ⟨P, hP, rfl⟩ hx
    have hle : (⨆ (t' : (Fin N →₀ ℕ) × (Fin N → Bool) × (Fin N → ℕ)) (_ : t' ≠ t),
        (blockMonogenicSubmodule M t'.2.2).map (polyaxialFischerPiece M t'.1 t'.2.1)) ≤
        LinearMap.ker (cliffordFischerBilin n (polyaxialFischerPiece M t.1 t.2.1 P)) := by
      refine iSup₂_le fun t' ht' => ?_
      rintro _ ⟨Q, hQ, rfl⟩
      exact cliffordFischerInner_polyaxialFischerPiece_eq_zero hdisj hne (Ne.symm ht') hP hQ
    have h0 := hle hx
    rw [LinearMap.mem_ker, cliffordFischerBilin_apply] at h0
    exact (cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff _).1 (by rw [h0, map_zero])
  · refine eq_top_iff.2 fun f _ =>
      Submodule.span_le.mpr ?_ (mem_span_polyaxialFischerGen_finRange hdisj hne f)
    rintro _ ⟨e, P, k, rfl, hD, hE⟩
    rw [blockPositionProd_finRange_eq]
    exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem
      (Finsupp.equivFunOnFinite.symm fun j => e j / 2, fun j => Nat.bodd (e j), k)
      ⟨P, fun j => ⟨hD j, hE j⟩, rfl⟩)

/-! ### Uniqueness of the separately monogenic factors -/

/-- Multiplication by a nonzero scalar polynomial is injective. -/
theorem polynomialScalarMul_injective {g : MvPolynomial (Fin n) ℝ} (hg : g ≠ 0) :
    Function.Injective (polynomialScalarMul g) :=
  Module.Flat.lTensor_preserves_injective_linearMap (M := EuclideanCliffordAlgebra n)
    (LinearMap.mulLeft ℝ g) (mul_right_injective₀ hg)

/-- `r_S² ≠ 0` on a nonempty block. -/
theorem blockRadiusSq_ne_zero {S : Finset (Fin n)} (hS : S.Nonempty) : blockRadiusSq S ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := hS
  intro h
  have h1 := congrArg (MvPolynomial.eval fun i => if i = i₀ then (1 : ℝ) else 0) h
  simp [blockRadiusSq, hi₀] at h1

/-- `x_S` is injective on a nonempty block, since `x_S² = −r_S²`. -/
theorem blockPosition_injective {S : Finset (Fin n)} (hS : S.Nonempty) :
    Function.Injective (blockPosition S) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro F hF
  have h := congrArg (blockPosition S) hF
  rw [blockPosition_blockPosition_self_eq_scalarMul, map_zero, neg_eq_zero] at h
  exact polynomialScalarMul_injective (blockRadiusSq_ne_zero hS) (h.trans (map_zero _).symm)

/-- `x_{l₁}^{e(l₁)} ⋯ P = 0` forces `P = 0` for nonempty blocks. -/
theorem eq_zero_of_blockPositionProd_eq_zero {M : Fin N → Finset (Fin n)}
    (hne : ∀ j, (M j).Nonempty) (e : Fin N → ℕ) {P : CliffordPolynomial n} :
    ∀ l : List (Fin N), blockPositionProd M e l P = 0 → P = 0
  | [], h => h
  | j :: l, h => by
      rw [blockPositionProd] at h
      exact eq_zero_of_blockPositionProd_eq_zero hne e l <|
        (blockPosition_injective (hne j)).iterate (e j)
          (h.trans (Function.iterate_fixed (map_zero _) (e j)).symm)

/-- **`P ↦ r^{2i} x^σ P` is injective** for nonempty blocks: the piece determines its
separately monogenic factor. -/
theorem polyaxialFischerPiece_injective {M : Fin N → Finset (Fin n)}
    (hne : ∀ j, (M j).Nonempty) (i : Fin N →₀ ℕ) (s : Fin N → Bool) :
    Function.Injective (polyaxialFischerPiece M i s) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro P hP
  rw [polyaxialFischerPiece_apply, blockRadial_monomial] at hP
  have hg : ∏ j, blockRadiusSq (M j) ^ i j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (blockRadiusSq_ne_zero (hne j))
  exact eq_zero_of_blockPositionProd_eq_zero hne _ _
    (polynomialScalarMul_injective hg (hP.trans (map_zero _).symm))

/-- **Uniqueness of the block Fischer decomposition**, in coordinates ([DSS92, II.2.2,
Theorem 2.2.1 and Remarks 2.2.2, pp. 232–235, at the polynomial level]): for disjoint nonempty
blocks, a finite family `P_t ∈ M⁺_{(k_t)}` indexed by distinct `t = (i, σ, (k))` with
`∑_t r^{2i} x^σ P_t = 0` vanishes. -/
theorem eq_zero_of_sum_polyaxialFischerPiece_eq_zero {M : Fin N → Finset (Fin n)}
    (hdisj : ∀ j j', j ≠ j' → Disjoint (M j) (M j')) (hne : ∀ j, (M j).Nonempty)
    (T : Finset ((Fin N →₀ ℕ) × (Fin N → Bool) × (Fin N → ℕ)))
    (P : (Fin N →₀ ℕ) × (Fin N → Bool) × (Fin N → ℕ) → CliffordPolynomial n)
    (hP : ∀ t ∈ T, P t ∈ blockMonogenicSubmodule M t.2.2)
    (hsum : ∑ t ∈ T, polyaxialFischerPiece M t.1 t.2.1 (P t) = 0) :
    ∀ t ∈ T, P t = 0 := by
  intro t ht
  have h := congrArg (cliffordFischerInner (polyaxialFischerPiece M t.1 t.2.1 (P t))) hsum
  rw [cliffordFischerInner_sum_right, cliffordFischerInner_zero_right,
    Finset.sum_eq_single_of_mem t ht fun t' ht' htt' =>
      cliffordFischerInner_polyaxialFischerPiece_eq_zero hdisj hne (Ne.symm htt') (hP t ht)
        (hP t' ht')] at h
  have h0 := (cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff _).1
    (by rw [h, map_zero])
  exact polyaxialFischerPiece_injective hne _ _ (h0.trans (map_zero _).symm)

end CliffordAnalysis
