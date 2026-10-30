/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import CliffordAnalysis.Polyaxial.Block.BlockFueterPolynomialIdentification
public import CliffordAnalysis.Polynomial.BasisConstruction
public import CliffordAnalysis.Polyaxial.Block.BlockExpansion

/-!
# Lemma 4.2 for `N` blocks

[DSS92, II.4, Lemmas 4.1–4.2, pp. 254–255]: for `ℝ^m = ℝ^{m₁} × ℝ^{m₂}`,
`dim M⁺(m; s) = ∑_{k+l≤s} dim M⁺_{(k,l)}`, the count behind the splitting
`P_s = ∑_{k+l≤s} M_{k,l}` of (4.1)–(4.2), `M_{k,l}` a radial factor times an element of
`M⁺_{(k,l)}`. The library has it for two blocks (`finrank_homogeneousMonogenic_add_eq_sum`,
`finrank_homogeneousMonogenic_eq_sum_separatelyMonogenic`). This file proves the `N`-block count
and the radial-factor-one member of the splitting.

* `sum_antidiagonalTuple_succ`, `sum_antidiagonalTuple_prod_multichoose` — Vandermonde for `N`
  multiset numbers, `∑_{|k|=s} ∏ⱼ (c_j multichoose k_j) = (∑ⱼ c_j) multichoose s`.
* `finrank_homogeneousMonogenic_polyDim` — **Lemma 4.2 for `N` blocks**: for `N ≥ 1`, `m_j ≥ 1`,
  `dim M⁺(m; s) = ∑_{t≤s} ((N − 1) multichoose (s − t)) ∑_{|k|=t} ∏ⱼ dim M⁺(m_j; k_j)`.
* `finrank_homogeneousMonogenic_eq_sum_polySepMonogenic` — the same through the spaces
  `M⁺_{(k)}` (`polySepMonogenicSubmodule`, with `finrank_polySepMonogenicSubmodule`):
  `dim M⁺(m; s) = ∑_{t≤s} ((N − 1) multichoose (s − t)) ∑_{|k|=t} dim M⁺_{(k)}`; for `N = 2`
  the weight is `1`, compare `finrank_separatelyMonogenicSubmodule_eq_mul`.
* `polySepMonogenicSubmodule_le_homogeneousMonogenic` — `M⁺_{(k)} ⊆ M⁺(m; |k|)`.

## Deviations from the source

The source treats two blocks; for `N` blocks the weight `(N − 1) multichoose (s − t)` (equal to
`1` for `N = 2`) is the number of radial factors of degree `s − t` in `N − 1` variables, read
off the generating function `(1 − x)^{−(m−1)} = (1 − x)^{−(N−1)} ∏ⱼ (1 − x)^{−(m_j−1)}`. The
proof counts dimensions through the closed forms
(`finrank_homogeneousMonogenic_closedForm`) rather than through the Cauchy–Kovalevskaya
extension of the source. The splitting of `M⁺(m; s)` itself into radial factors times
`M⁺_{(k)}` (the `N`-block form of (4.1)–(4.2) and Lemma 4.3) is not constructed; only its
member of codegree `0` is (`polySepMonogenicSubmodule_le_homogeneousMonogenic`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

/-- Splitting a sum over the tuples `x ∈ ℕ^{N+1}` with `∑ x = s` by the first entry. -/
theorem sum_antidiagonalTuple_succ {M : Type*} [AddCommMonoid M] (N s : ℕ)
    (f : (Fin (N + 1) → ℕ) → M) :
    ∑ x ∈ Nat.antidiagonalTuple (N + 1) s, f x =
      ∑ p ∈ antidiagonal s, ∑ y ∈ Nat.antidiagonalTuple N p.2, f (Fin.cons p.1 y) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun x _ => (⟨(x 0, s - x 0), Fin.tail x⟩ : Σ _ : ℕ × ℕ, Fin N → ℕ))
    (fun q _ => (Fin.cons q.1.1 q.2 : Fin (N + 1) → ℕ)) (fun x hx => ?_) (fun q hq => ?_)
    (fun x _ => ?_) (fun q hq => ?_) (fun x _ => ?_)
  · rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hx
    simp only [mem_sigma, mem_antidiagonal, Nat.mem_antidiagonalTuple]
    refine ⟨by omega, ?_⟩
    simp only [Fin.tail]
    omega
  · simp only [mem_sigma, mem_antidiagonal, Nat.mem_antidiagonalTuple] at hq
    rw [Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega
  · simp
  · simp only [mem_sigma, mem_antidiagonal] at hq
    obtain ⟨⟨a, b⟩, y⟩ := q
    simp only at hq
    simp only [Fin.cons_zero, Fin.tail_cons, Sigma.mk.injEq, Prod.mk.injEq, true_and,
      heq_eq_eq, and_true]
    omega
  · simp

/-- **Vandermonde for `N` multiset numbers**:
`∑_{k₀+⋯+k_{N−1}=s} ∏ⱼ (c_j multichoose k_j) = (∑ⱼ c_j) multichoose s`. -/
theorem sum_antidiagonalTuple_prod_multichoose : ∀ (N : ℕ) (c : Fin N → ℕ) (s : ℕ),
    ∑ k ∈ Nat.antidiagonalTuple N s, ∏ j, (c j).multichoose (k j) = (∑ j, c j).multichoose s
  | 0, c, s => by
    cases s with
    | zero => simp
    | succ s => simp [Nat.multichoose_zero_succ]
  | N + 1, c, s => by
    rw [sum_antidiagonalTuple_succ, Fin.sum_univ_succ, ← sum_antidiagonal_multichoose]
    refine sum_congr rfl fun p _ => ?_
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← mul_sum, sum_antidiagonalTuple_prod_multichoose N (fun j => c j.succ) p.2]


/-- **Lemma 4.2 for `N` blocks, numerically** [DSS92, II.4, Lemma 4.2, pp. 254–255, for `N`
blocks]: for `ℝ^m = ℝ^{m₀} × ⋯ × ℝ^{m_{N−1}}`, `N ≥ 1`, all `m_j ≥ 1`,
`dim M⁺(m; s) = ∑_{t ≤ s} ((N − 1) multichoose (s − t)) ∑_{|k| = t} ∏ⱼ dim M⁺(m_j; k_j)`.
The factor `(N − 1) multichoose (s − t)` counts the radial factors of degree `s − t` in the
splitting of `M⁺(m; s)` along the `M⁺_{(k)}`, `|k| = t`; for `N = 2` it is `1`, and the formula
is `finrank_homogeneousMonogenic_add_eq_sum`. -/
theorem finrank_homogeneousMonogenic_polyDim {N : ℕ} (hN : 0 < N) (m : Fin N → ℕ)
    (hm : ∀ j, 0 < m j) (s : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial (polyDim m) s) =
      ∑ t ∈ range (s + 1), (N - 1).multichoose (s - t) *
        ∑ k ∈ Nat.antidiagonalTuple N t,
          ∏ j, Module.finrank ℝ (HomogeneousMonogenicPolynomial (m j) (k j)) := by
  have hsum : ∑ j, (m j - 1) + N = ∑ j, m j := by
    have h1 : (∑ _j : Fin N, (1 : ℕ)) = N := by simp
    calc ∑ j, (m j - 1) + N = ∑ j, (m j - 1) + ∑ _j : Fin N, (1 : ℕ) := by rw [h1]
      _ = ∑ j, (m j - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ j, m j := Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hm j)
  have hpos : 0 < polyDim m := by
    rw [polyDim_eq_sum]
    exact lt_of_lt_of_le (hm ⟨0, hN⟩) (Finset.single_le_sum (fun j _ => Nat.zero_le _)
      (Finset.mem_univ _))
  simp only [finrank_homogeneousMonogenic_closedForm hpos,
    fun j k => finrank_homogeneousMonogenic_closedForm (hm j) k, choose_eq_multichoose hpos,
    fun j k => choose_eq_multichoose (hm j) k, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum, sum_antidiagonalTuple_prod_multichoose]
  rw [polyDim_eq_sum]
  have hv := sum_antidiagonal_multichoose (∑ j, (m j - 1)) (N - 1) s
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    show ∑ j, (m j - 1) + (N - 1) = ∑ j, m j - 1 by omega] at hv
  rw [← hv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- **Lemma 4.2 for `N` blocks, through the spaces `M⁺_{(k)}`** [DSS92, II.4, Lemma 4.2,
pp. 254–255]: for the blocks `ℝ^{a_j+1}`,
`dim M⁺(m; s) = ∑_{t ≤ s} ((N − 1) multichoose (s − t)) ∑_{|k| = t} dim M⁺_{(k)}`, with
`M⁺_{(k)} = polySepMonogenicSubmodule`; for `N = 2` compare
`finrank_homogeneousMonogenic_eq_sum_separatelyMonogenic` and
`finrank_separatelyMonogenicSubmodule_eq_mul`. -/
theorem finrank_homogeneousMonogenic_eq_sum_polySepMonogenic {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℕ) (s : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial (polyDim fun j => a j + 1) s) =
      ∑ t ∈ range (s + 1), (N - 1).multichoose (s - t) *
        ∑ k ∈ Nat.antidiagonalTuple N t,
          Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) := by
  rw [finrank_homogeneousMonogenic_polyDim hN _ (fun j => Nat.succ_pos (a j))]
  simp only [finrank_polySepMonogenicSubmodule]


/-- **`M⁺_{(k)} ⊆ M⁺(m; |k|)`** [DSS92, II.4, (4.1), p. 256, for `N` blocks]: a polynomial
monogenic and homogeneous of degree `k_j` in each block is monogenic and homogeneous of degree
`k₀ + ⋯ + k_{N−1}`, the members of the splitting with radial factor `1`; for two blocks,
`separatelyMonogenicSubmodule_le`. -/
theorem polySepMonogenicSubmodule_le_homogeneousMonogenic {N : ℕ} (m k : Fin N → ℕ) :
    polySepMonogenicSubmodule m k ≤ homogeneousMonogenicSubmodule (polyDim m) (∑ j, k j) := by
  intro P hP
  have h := mem_polySepMonogenicSubmodule.1 hP
  rw [mem_homogeneousMonogenicSubmodule]
  refine ⟨mem_homogeneous_of_polynomialEuler_eq ?_, ?_⟩
  · rw [polynomialEuler_eq_sum_blockEuler_polyBlock, Finset.sum_congr rfl fun j _ => (h j).2,
      ← Finset.sum_smul, Nat.cast_sum]
  · rw [PolynomialMonogenic, polynomialDirac_eq_sum_blockDirac (polyBlock m)
      (polyBlock_disjoint m) polyBlock_cover]
    exact Finset.sum_eq_zero fun j _ => (h j).1

end CliffordAnalysis
