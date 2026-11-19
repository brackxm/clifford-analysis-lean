/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicDimension
public import CliffordAnalysis.Polynomial.GeneralizedCK

/-!
# The generalized Taylor series for polynomials

[DSS92, II.5.2, Theorem 5.2.2, p. 269] writes a monogenic function on a domain of
`ℝ^m = ℝ^p × ℝ^q` uniquely as `∑_k f_k`, `f_k` a generalized Taylor function of order `k`: the
generalized CK extension (Theorem 5.1.1) of its leading coefficient. This file proves it for
homogeneous monogenic polynomials, with complementary blocks `S` (the variable `x`), nonempty, and
`T` (the axis `y`), by peeling off the parts of lowest `S`-degree.

* `blockComponent` — the part of `S`-degree `k`, from the monomial basis; it picks out the
  eigenvectors of `E_S` (`blockComponent_of_blockEuler`), commutes with every `E_{S'}`, and
  `(∂_{x_S} f)_k = ∂_{x_S} f_{k+1}`, `(∂_{x_T} f)_k = ∂_{x_T} f_k`.
* `blockComponent_generalizedCKExtension_of_lt`, `blockComponent_generalizedCKExtension_self` — the
  generalized CK extension of `g`, `E_S g = k g`, has no part below `S`-degree `k` and `g` as its
  part of degree `k`.
* `generalizedCKRemainder`, `generalizedCKRemainder_component` — the remainders
  `h_{k+1} = h_k − GCK((h_k)_k)`; the lowest part `(h_k)_k` is monogenic in `x_S`, as
  `(∂ₓ h_k)_{k−1} = ∂_{x_S}(h_k)_k`.
* `exists_eq_sum_generalizedCKExtension`, `exists_eq_sum_generalizedCKExtension_of_mem` — **Theorem
  5.2.2, existence**: `f ∈ M⁺(n; s)` is `∑_{k ≤ s} GCK(g_k)` with `∂_{x_S} g_k = 0`,
  `E_S g_k = k g_k`, `E_T g_k = (s − k) g_k`.
* `eq_zero_of_sum_generalizedCKExtension_eq_zero` — **Theorem 5.2.2, uniqueness** of the `g_k`.

## Deviations from the source

Polynomials: the series is finite, and the source's convergence on compact sets and its projections
onto `M⁺(p; k)` in the variable `ω ∈ S^{p−1}` do not arise; the `g_k` are found degree by degree
instead.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {n : ℕ} {S T : Finset (Fin n)}

/-! ### The components of a given block degree -/

/-- The part of `f` of degree `k` in the variables of the block `S`. -/
def blockComponent (S : Finset (Fin n)) (k : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n where
  toFun f := (cliffordMonomialBasis n).repr.symm
    (((cliffordMonomialBasis n).repr f).filter fun p => blockDegree S p.2 = k)
  map_add' f g := by rw [map_add, Finsupp.filter_add, map_add]
  map_smul' c f := by rw [map_smul, Finsupp.filter_smul, map_smul, RingHom.id_apply]

theorem repr_blockComponent (S : Finset (Fin n)) (k : ℕ) (f : CliffordPolynomial n)
    (p : Finset (Fin n) × (Fin n →₀ ℕ)) :
    (cliffordMonomialBasis n).repr (blockComponent S k f) p =
      if blockDegree S p.2 = k then (cliffordMonomialBasis n).repr f p else 0 := by
  change (cliffordMonomialBasis n).repr ((cliffordMonomialBasis n).repr.symm _) p = _
  rw [LinearEquiv.apply_symm_apply, Finsupp.filter_apply]

theorem repr_ne_zero_of_blockEuler {c : ℝ} {v : CliffordPolynomial n}
    (hv : blockEuler S v = c • v) {p : Finset (Fin n) × (Fin n →₀ ℕ)}
    (hp : (cliffordMonomialBasis n).repr v p ≠ 0) : (blockDegree S p.2 : ℝ) = c := by
  have h := repr_blockEuler S v p
  rw [hv, map_smul, Finsupp.smul_apply, smul_eq_mul] at h
  exact (mul_right_cancel₀ hp h).symm

/-- An eigenvector of `E_S` is its own component of its degree, and has no other. -/
theorem blockComponent_of_blockEuler {c : ℝ} {v : CliffordPolynomial n}
    (hv : blockEuler S v = c • v) (k : ℕ) :
    blockComponent S k v = if c = k then v else 0 := by
  apply (cliffordMonomialBasis n).repr.injective
  ext p
  rw [repr_blockComponent]
  by_cases hp : (cliffordMonomialBasis n).repr v p = 0
  · split_ifs <;> simp [hp]
  · have hd := repr_ne_zero_of_blockEuler hv hp
    split_ifs with hk hck hck
    · rfl
    · exact absurd (by rw [← hd, hk]) hck
    · exact absurd (by exact_mod_cast hd.trans hck) hk
    · simp

theorem blockEuler_blockComponent (S : Finset (Fin n)) (k : ℕ) (f : CliffordPolynomial n) :
    blockEuler S (blockComponent S k f) = (k : ℝ) • blockComponent S k f := by
  apply (cliffordMonomialBasis n).repr.injective
  ext p
  rw [repr_blockEuler, map_smul, Finsupp.smul_apply, repr_blockComponent, smul_eq_mul]
  split_ifs with h <;> simp [h]

/-- The components commute with every block Euler operator. -/
theorem blockComponent_blockEuler (S S' : Finset (Fin n)) (k : ℕ) (f : CliffordPolynomial n) :
    blockComponent S k (blockEuler S' f) = blockEuler S' (blockComponent S k f) := by
  apply (cliffordMonomialBasis n).repr.injective
  ext p
  rw [repr_blockComponent, repr_blockEuler, repr_blockEuler, repr_blockComponent]
  split_ifs <;> simp

theorem eq_zero_of_blockComponent_eq_zero {f : CliffordPolynomial n}
    (h : ∀ k, blockComponent S k f = 0) : f = 0 := by
  apply (cliffordMonomialBasis n).repr.injective
  ext p
  simpa [repr_blockComponent] using
    congrArg (fun F => (cliffordMonomialBasis n).repr F p) (h (blockDegree S p.2))

/-- An eigenvector of `E_S` for a negative eigenvalue vanishes. -/
theorem eq_zero_of_blockEuler_eq_smul_of_neg {c : ℝ} (hc : c < 0) {v : CliffordPolynomial n}
    (hv : blockEuler S v = c • v) : v = 0 := by
  apply (cliffordMonomialBasis n).repr.injective
  ext p
  by_contra hp
  have := repr_ne_zero_of_blockEuler hv (by simpa using hp)
  have h0 : (0 : ℝ) ≤ blockDegree S p.2 := Nat.cast_nonneg _
  linarith

/-- `f = ∑_{k ≤ D} f_k` once the components above `D` vanish. -/
theorem sum_blockComponent {f : CliffordPolynomial n} {D : ℕ}
    (hD : ∀ k, D < k → blockComponent S k f = 0) :
    ∑ k ∈ range (D + 1), blockComponent S k f = f := by
  apply (cliffordMonomialBasis n).repr.injective
  ext p
  rw [map_sum, Finsupp.finsetSum_apply]
  simp only [repr_blockComponent]
  rw [Finset.sum_ite_eq (range (D + 1)) (blockDegree S p.2)]
  split_ifs with h
  · rfl
  · simpa [repr_blockComponent] using (congrArg (fun F => (cliffordMonomialBasis n).repr F p)
      (hD (blockDegree S p.2) (by simpa using h))).symm

theorem exists_blockComponent_eq_zero (S : Finset (Fin n)) (f : CliffordPolynomial n) :
    ∃ D, ∀ k, D < k → blockComponent S k f = 0 := by
  refine ⟨((cliffordMonomialBasis n).repr f).support.sup fun p => blockDegree S p.2, fun k hk => ?_⟩
  apply (cliffordMonomialBasis n).repr.injective
  ext p
  rw [repr_blockComponent, map_zero, Finsupp.zero_apply]
  split_ifs with h
  · by_contra hp
    have := Finset.le_sup (f := fun p : Finset (Fin n) × (Fin n →₀ ℕ) => blockDegree S p.2)
      (Finsupp.mem_support_iff.2 hp)
    simp only [h] at this
    omega
  · rfl

/-! ### `∂_{x_S}` and `∂_{x_T}` on components -/

theorem blockComponent_blockDirac_self (S : Finset (Fin n)) (k : ℕ) (f : CliffordPolynomial n) :
    blockComponent S k (blockDirac S f) = blockDirac S (blockComponent S (k + 1) f) := by
  obtain ⟨D, hD⟩ := exists_blockComponent_eq_zero S f
  conv_lhs => rw [← sum_blockComponent hD]
  rw [map_sum, map_sum]
  simp only [blockComponent_of_blockEuler
    (blockEuler_blockDirac_of_eq_smul _ (blockEuler_blockComponent S _ f))]
  rw [Finset.sum_eq_single (k + 1)]
  · simp
  · intro j _ hj
    simp [show ¬((j : ℝ) - 1 = k) from fun h =>
      hj (by exact_mod_cast (by linarith : (j : ℝ) = k + 1))]
  · intro h
    rw [hD (k + 1) (by simpa using h), map_zero]
    simp

theorem blockComponent_blockDirac_of_disjoint (hST : Disjoint S T) (k : ℕ) (f : CliffordPolynomial n) :
    blockComponent S k (blockDirac T f) = blockDirac T (blockComponent S k f) := by
  obtain ⟨D, hD⟩ := exists_blockComponent_eq_zero S f
  conv_lhs => rw [← sum_blockComponent hD]
  rw [map_sum, map_sum]
  have hE : ∀ j, blockEuler S (blockDirac T (blockComponent S j f)) =
      (j : ℝ) • blockDirac T (blockComponent S j f) := fun j => by
    rw [blockEuler_blockDirac_comm hST, blockEuler_blockComponent, map_smul]
  simp only [blockComponent_of_blockEuler (hE _), Nat.cast_inj]
  rw [Finset.sum_ite_eq' (range (D + 1)) k]
  split_ifs with h
  · rfl
  · rw [hD k (by simpa using h), map_zero]

/-! ### The components of a generalized CK extension -/

theorem blockEuler_blockDirac_iterate_self {c : ℝ} {v : CliffordPolynomial n}
    (hv : blockEuler S v = c • v) (l : ℕ) :
    blockEuler S ((blockDirac S)^[l] v) = (c - l) • (blockDirac S)^[l] v := by
  induction l with
  | zero => simpa using hv
  | succ l ih =>
      rw [Function.iterate_succ_apply', blockEuler_blockDirac_of_eq_smul _ ih]
      push_cast
      congr 1
      ring

/-- `∂_{x_T}^{N+1} g = 0` when `E_T g = c g`, `c ≤ N`. -/
theorem blockDirac_iterate_eq_zero {c : ℝ} {v : CliffordPolynomial n} (hv : blockEuler T v = c • v)
    {N : ℕ} (hN : c ≤ N) : (blockDirac T)^[N + 1] v = 0 :=
  eq_zero_of_blockEuler_eq_smul_of_neg (by push_cast; linarith) (blockEuler_blockDirac_iterate_self hv _)

theorem blockEuler_left_generalizedCKTerm (hST : Disjoint S T) {k : ℕ} {g : CliffordPolynomial n}
    (hES : blockEuler S g = (k : ℝ) • g) (l : ℕ) :
    blockEuler S ((blockPosition S)^[l] ((blockDirac T)^[l] g)) =
      ((k + l : ℕ) : ℝ) • (blockPosition S)^[l] ((blockDirac T)^[l] g) := by
  rw [blockEuler_blockPosition_iterate_self S (blockEuler_blockDirac_iterate hST hES l)]
  push_cast
  rfl

theorem blockEuler_right_generalizedCKTerm (hST : Disjoint S T) {c : ℝ} {g : CliffordPolynomial n}
    (hET : blockEuler T g = c • g) (l : ℕ) :
    blockEuler T ((blockPosition S)^[l] ((blockDirac T)^[l] g)) =
      (c - l) • (blockPosition S)^[l] ((blockDirac T)^[l] g) := by
  rw [blockEuler_blockPosition_iterate_of_disjoint hST.symm, blockEuler_blockDirac_iterate_self hET,
    ← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate]

theorem blockComponent_generalizedCKExtension (hST : Disjoint S T) {k N : ℕ}
    {g : CliffordPolynomial n}
    (hES : blockEuler S g = (k : ℝ) • g) (j : ℕ) :
    blockComponent S j (generalizedCKExtension S T k N g) =
      ∑ l ∈ range (N + 1), if k + l = j then
        generalizedCKCoeff S.card k l • (blockPosition S)^[l] ((blockDirac T)^[l] g) else 0 := by
  rw [generalizedCKExtension, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, blockComponent_of_blockEuler (blockEuler_left_generalizedCKTerm hST hES l)]
  simp only [Nat.cast_inj]
  split_ifs <;> simp

theorem blockComponent_generalizedCKExtension_of_lt (hST : Disjoint S T) {k N : ℕ}
    {g : CliffordPolynomial n}
    (hES : blockEuler S g = (k : ℝ) • g) {j : ℕ} (hj : j < k) :
    blockComponent S j (generalizedCKExtension S T k N g) = 0 := by
  rw [blockComponent_generalizedCKExtension hST hES]
  exact Finset.sum_eq_zero fun l _ => by simp only [show k + l ≠ j by omega, ↓reduceIte]

theorem blockComponent_generalizedCKExtension_self (hST : Disjoint S T) {k N : ℕ}
    {g : CliffordPolynomial n}
    (hES : blockEuler S g = (k : ℝ) • g) :
    blockComponent S k (generalizedCKExtension S T k N g) = g := by
  rw [blockComponent_generalizedCKExtension hST hES, Finset.sum_eq_single 0]
  · simp [generalizedCKCoeff]
  · exact fun l _ hl => by simp only [show k + l ≠ k by omega, ↓reduceIte]
  · simp

theorem generalizedCKExtension_zero (S T : Finset (Fin n)) (k N : ℕ) :
    generalizedCKExtension S T k N 0 = 0 := by
  simp [generalizedCKExtension, iterate_map_zero]

theorem blockEuler_add_generalizedCKExtension (hST : Disjoint S T) {k N : ℕ} {s : ℝ} {g : CliffordPolynomial n}
    (hES : blockEuler S g = (k : ℝ) • g) (hET : blockEuler T g = (s - k) • g) :
    blockEuler S (generalizedCKExtension S T k N g) +
        blockEuler T (generalizedCKExtension S T k N g) =
      s • generalizedCKExtension S T k N g := by
  rw [generalizedCKExtension, map_sum, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, map_smul, blockEuler_left_generalizedCKTerm hST hES,
      blockEuler_right_generalizedCKTerm hST hET]
  push_cast
  module

/-! ### The generalized Taylor series -/

/-- The remainders `h₀ = f`, `h_{k+1} = h_k − GCK(h_k's part of `S`-degree `k`)`. -/
def generalizedCKRemainder (S T : Finset (Fin n)) (s : ℕ) (f : CliffordPolynomial n) : ℕ → CliffordPolynomial n
  | 0 => f
  | k + 1 => generalizedCKRemainder S T s f k -
      generalizedCKExtension S T k s (blockComponent S k (generalizedCKRemainder S T s f k))

/-- The leading coefficient taken off at step `k` is monogenic in `x_S`, of `S`-degree `k` and
`T`-degree `s − k`. -/
theorem generalizedCKRemainder_component (hST : Disjoint S T) (hcov : S ∪ T = univ) {s k : ℕ}
    {h : CliffordPolynomial n} (hD : polynomialDirac h = 0)
    (hE : blockEuler S h + blockEuler T h = (s : ℝ) • h)
    (hlow : ∀ j < k, blockComponent S j h = 0) :
    blockDirac S (blockComponent S k h) = 0 ∧
      blockEuler S (blockComponent S k h) = (k : ℝ) • blockComponent S k h ∧
      blockEuler T (blockComponent S k h) = ((s : ℝ) - k) • blockComponent S k h := by
  have hES := blockEuler_blockComponent S k h
  have hET : blockEuler T (blockComponent S k h) = ((s : ℝ) - k) • blockComponent S k h := by
    have h1 := congrArg (blockComponent S k) hE
    rw [map_add, blockComponent_blockEuler, blockComponent_blockEuler, hES, map_smul] at h1
    rw [eq_sub_of_add_eq' h1]
    module
  refine ⟨?_, hES, hET⟩
  rcases k with _ | k
  · exact eq_zero_of_blockEuler_eq_smul_of_neg (c := (0 : ℝ) - 1) (by norm_num)
      (blockEuler_blockDirac_of_eq_smul _ (by simpa using hES))
  · have h1 := congrArg (blockComponent S k) hD
    rw [polynomialDirac_eq_blockDirac_add hST hcov, map_add, blockComponent_blockDirac_self,
      blockComponent_blockDirac_of_disjoint hST, hlow k (Nat.lt_succ_self k), map_zero, add_zero,
      map_zero] at h1
    exact h1

theorem generalizedCKRemainder_invariant (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hS : S.Nonempty)
    {s : ℕ} {f : CliffordPolynomial n} (hD : polynomialDirac f = 0)
    (hE : blockEuler S f + blockEuler T f = (s : ℝ) • f) (k : ℕ) :
    polynomialDirac (generalizedCKRemainder S T s f k) = 0 ∧
      blockEuler S (generalizedCKRemainder S T s f k) +
          blockEuler T (generalizedCKRemainder S T s f k) =
        (s : ℝ) • generalizedCKRemainder S T s f k ∧
      ∀ j < k, blockComponent S j (generalizedCKRemainder S T s f k) = 0 := by
  induction k with
  | zero => exact ⟨hD, hE, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
      obtain ⟨hDk, hEk, hlow⟩ := ih
      obtain ⟨hgD, hgS, hgT⟩ := generalizedCKRemainder_component hST hcov hDk hEk hlow
      have hN : (blockDirac T)^[s + 1] (blockComponent S k
          (generalizedCKRemainder S T s f k)) = 0 :=
        blockDirac_iterate_eq_zero hgT (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
      have hG := polynomialDirac_generalizedCKExtension hST hcov hS hgD hgS hN
      have hGE := blockEuler_add_generalizedCKExtension hST (N := s) hgS hgT
      refine ⟨?_, ?_, fun j hj => ?_⟩
      · rw [polynomialDirac_eq_blockDirac_add hST hcov] at hDk hG ⊢
        rw [generalizedCKRemainder, map_sub, map_sub, sub_add_sub_comm, hDk, hG, sub_zero]
      · rw [generalizedCKRemainder, map_sub, map_sub, sub_add_sub_comm, hEk, hGE, smul_sub]
      · rw [generalizedCKRemainder, map_sub]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [hlow j hj, blockComponent_generalizedCKExtension_of_lt hST hgS hj, sub_zero]
        · rw [blockComponent_generalizedCKExtension_self hST hgS, sub_self]

/-- **Theorem 5.2.2 for polynomials, existence** ([DSS92, II.5.2, Theorem 5.2.2, p. 269]): for
complementary blocks `S`, `T`, `S` nonempty, every monogenic `f` homogeneous of degree `s` is
`∑_{k ≤ s} GCK(g_k)`, the generalized CK extensions of `g_k` with `∂_{x_S} g_k = 0`, `E_S g_k = k g_k`
and `E_T g_k = (s − k) g_k`: the generalized Taylor series, finite for polynomials. -/
theorem exists_eq_sum_generalizedCKExtension (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hS : S.Nonempty)
    {s : ℕ} {f : CliffordPolynomial n} (hD : polynomialDirac f = 0)
    (hE : blockEuler S f + blockEuler T f = (s : ℝ) • f) :
    ∃ g : ℕ → CliffordPolynomial n,
      (∀ k, blockDirac S (g k) = 0 ∧ blockEuler S (g k) = (k : ℝ) • g k ∧
        blockEuler T (g k) = ((s : ℝ) - k) • g k) ∧
      f = ∑ k ∈ range (s + 1), generalizedCKExtension S T k s (g k) := by
  refine ⟨fun k => blockComponent S k (generalizedCKRemainder S T s f k), fun k => ?_, ?_⟩
  · obtain ⟨hDk, hEk, hlow⟩ := generalizedCKRemainder_invariant hST hcov hS hD hE k
    exact generalizedCKRemainder_component hST hcov hDk hEk hlow
  · obtain ⟨-, hEk, hlow⟩ := generalizedCKRemainder_invariant hST hcov hS hD hE (s + 1)
    have hzero : generalizedCKRemainder S T s f (s + 1) = 0 := by
      refine eq_zero_of_blockComponent_eq_zero (S := S) fun j => ?_
      rcases Nat.lt_or_ge j (s + 1) with hj | hj
      · exact hlow j hj
      · have h1 := congrArg (blockComponent S j) hEk
        rw [map_add, blockComponent_blockEuler, blockComponent_blockEuler,
          blockEuler_blockComponent, map_smul] at h1
        refine eq_zero_of_blockEuler_eq_smul_of_neg (S := T) (c := (s : ℝ) - j)
          (by have : ((s + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
              push_cast at this; linarith) ?_
        rw [eq_sub_of_add_eq' h1]
        module
    have htel := Finset.sum_range_sub' (generalizedCKRemainder S T s f) (s + 1)
    rw [hzero, sub_zero, show generalizedCKRemainder S T s f 0 = f from rfl] at htel
    refine htel.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [generalizedCKRemainder, sub_sub_cancel]

/-- **Theorem 5.2.2 for polynomials, uniqueness** ([DSS92, II.5.2, Theorem 5.2.2, p. 269]): the
leading coefficients `g_k` of a generalized Taylor series are unique: `∑_{k<M} GCK(g_k) = 0` with
`E_S g_k = k g_k` forces every `g_k = 0`, the part of `S`-degree `k` of the sum being `g_k` plus the
contributions of the `g_j`, `j < k`. -/
theorem eq_zero_of_sum_generalizedCKExtension_eq_zero (hST : Disjoint S T) {N M : ℕ}
    {g : ℕ → CliffordPolynomial n} (hg : ∀ k, blockEuler S (g k) = (k : ℝ) • g k)
    (h : ∑ k ∈ range M, generalizedCKExtension S T k N (g k) = 0) : ∀ k < M, g k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro hk
      have h1 := congrArg (blockComponent S k) h
      rw [map_sum, map_zero, Finset.sum_eq_single k] at h1
      · rwa [blockComponent_generalizedCKExtension_self hST (hg k)] at h1
      · intro j hj hjk
        rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
        · rw [ih j hlt (Finset.mem_range.1 hj), generalizedCKExtension_zero, map_zero]
        · exact blockComponent_generalizedCKExtension_of_lt hST (hg j) hgt
      · exact fun hk' => absurd (Finset.mem_range.2 hk) hk'

/-- **Theorem 5.2.2 for `M⁺(n; s)`** ([DSS92, II.5.2, Theorem 5.2.2, p. 269]): every `f ∈ M⁺(n; s)`
is the finite generalized Taylor series `∑_{k ≤ s} GCK(g_k)` of `eq_zero_of_sum_generalizedCKExtension_eq_zero`'s
unique leading coefficients. -/
theorem exists_eq_sum_generalizedCKExtension_of_mem (hST : Disjoint S T) (hcov : S ∪ T = univ)
    (hS : S.Nonempty) {s : ℕ} {f : CliffordPolynomial n} (hf : f ∈ homogeneousMonogenicSubmodule n s) :
    ∃ g : ℕ → CliffordPolynomial n,
      (∀ k, blockDirac S (g k) = 0 ∧ blockEuler S (g k) = (k : ℝ) • g k ∧
        blockEuler T (g k) = ((s : ℝ) - k) • g k) ∧
      f = ∑ k ∈ range (s + 1), generalizedCKExtension S T k s (g k) := by
  obtain ⟨hh, hm⟩ := (mem_homogeneousMonogenicSubmodule f).1 hf
  have hE := polynomialEuler_eq_nsmul_of_mem_homogeneous hh
  rw [polynomialEuler_eq_blockEuler_add hST hcov, ← Nat.cast_smul_eq_nsmul ℝ] at hE
  exact exists_eq_sum_generalizedCKExtension hST hcov hS hm hE

end CliffordAnalysis
