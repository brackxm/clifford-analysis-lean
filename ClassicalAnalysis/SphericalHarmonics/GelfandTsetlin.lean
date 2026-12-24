/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.Branching
public import ClassicalAnalysis.PotentialTheory.HarmonicDirectSum
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# The Gel'fand–Tsetlin basis of the spherical harmonics `H_k(ℝ^m)`

[BDeSL12, (3), p. 305]: iterating the branching `H_k(ℝ^m) = ⨁_{j ≤ k} F^{(k−j)}_{m,j} H_j(ℝ^{m−1})`
down to `H_{k₂}(ℝ²)`, with basis `(x₁ ∓ i x₂)^{k₂}`, gives the basis

`h_{k,μ}(x) = (x₁ ∓ i x₂)^{k₂} ∏_{r=3}^m F^{(k_r − k_{r−1})}_{r,k_{r−1}}(x)`,
`μ = (k_{m−1}, …, k₃, ±k₂)`, `k = k_m ≥ k_{m−1} ≥ ⋯ ≥ k₂ ≥ 0`,

of `H_k(ℝ^m)`, each `F_r` a polynomial of the first `r` coordinates.

* `planeForm b` — `x₁ − i x₂` (`b = true`, the sign `+k₂`) and `x₁ + i x₂` (`b = false`, `−k₂`);
  `planeForm_pow_linearIndependent`, `span_planeForm_pow`: for `k ≥ 1`, `(x₁ ∓ i x₂)^k` form a basis
  of `H_k(ℝ²)`, and `finrank_harmonicSubmodule_plane`: `dim H_k(ℝ²) = 2` (`= 1` for `k = 0`);
* `GTPattern n k` — the patterns of `H_k(ℝ^m)`, `m = n + 2`, by the branching: a pattern with top
  `k` on `ℝ^{m}` is a `k_{m−1} ≤ k` with a pattern of top `k_{m−1}` on `ℝ^{m−1}`; on `ℝ²` a sign,
  only `+` when `k = 0`; `GTPattern.row`, `GTPattern.sign` read off `(k₂, …, k_m)` and `±`;
* `gtPoly` — the basis polynomial `h_{k,μ}`, recursively `h = F^{(k − k_{m−1})}_{m,k_{m−1}} h'`
  with `h'` the polynomial of the pattern below, lifted by `rename Fin.castSucc`;
  `gtPoly_eq_prod` — the printed product `(x₁ ∓ i x₂)^{k₂} ∏_{r=3}^m F^{(k_r − k_{r−1})}_{r,k_{r−1}}`,
  each `F_r` embedded from the first `r` coordinates by `Fin.castLE`;
* `sphericalGTBasis` — **[BDeSL12, (3)]: the `h_{k,μ}` form a basis of `H_k(ℝ^m)`**, `m ≥ 2`; by
  `card_GTPattern` (`#patterns = dim H_k(ℝ^m)`, from `dim H_k(ℝ^m) = ∑_{j ≤ k} dim H_j(ℝ^{m−1})`)
  and `span_gtPoly` (the branching).

The orthogonality of the `h_{k,μ}` in `L²(B_m)` is `CliffordAnalysis/Spherical/SphericalHarmonicBranchingL2.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ClassicalAnalysis

open Finset MvPolynomial Module

/-! ## The plane: `(x₁ ∓ i x₂)^k` -/

/-- `x₁ − i x₂` for `b = true` and `x₁ + i x₂` for `b = false`, on `ℝ²` (coordinates `0`, `1`). -/
def planeForm (b : Bool) : MvPolynomial (Fin 2) ℂ :=
  X 0 + C (if b then -Complex.I else Complex.I) * X 1

private theorem isHomogeneous_planeForm (b : Bool) : (planeForm b).IsHomogeneous 1 := by
  have h := (isHomogeneous_C (Fin 2) (if b then -Complex.I else Complex.I)).mul
    (isHomogeneous_X ℂ (1 : Fin 2))
  exact (isHomogeneous_X ℂ _).add (by simpa using h)

theorem eval_planeForm (b : Bool) (z : Fin 2 → ℂ) :
    eval z (planeForm b) = z 0 + (if b then -Complex.I else Complex.I) * z 1 := by
  simp [planeForm]

private theorem planeForm_isotropic (b : Bool) :
    ∑ a, pderiv a (planeForm b) * pderiv a (planeForm b) = 0 := by
  have h0 : pderiv 0 (planeForm b) = 1 := by simp [planeForm, pderiv_X]
  have h1 : pderiv 1 (planeForm b) = C (if b then -Complex.I else Complex.I) := by
    simp [planeForm, pderiv_X]
  rw [Fin.sum_univ_two, h0, h1, ← C_mul, one_mul, ← C_1, ← C_add, ← C_0]
  congr 1
  split_ifs <;> simp [Complex.I_mul_I]

/-- **`(x₁ ∓ i x₂)^k ∈ H_k(ℝ²)`.** -/
theorem planeForm_pow_mem (b : Bool) (k : ℕ) : planeForm b ^ k ∈ harmonicSubmodule ℂ 2 k :=
  mem_harmonicSubmodule.2 ⟨by simpa using (isHomogeneous_planeForm b).pow k,
    polyLaplacian_pow_eq_zero_of_isotropic (isHomogeneous_planeForm b) (planeForm_isotropic b) k⟩

/-- **`(x₁ − i x₂)^k`, `(x₁ + i x₂)^k` are linearly independent** for `k ≥ 1`: at `(1, i)` the
first is `2^k` and the second `0`, at `(1, −i)` the other way round. -/
theorem planeForm_pow_linearIndependent {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℂ ![planeForm true ^ k, planeForm false ^ k] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have e1 := congrArg (eval ![1, Complex.I]) hst
  have e2 := congrArg (eval ![1, -Complex.I]) hst
  simp only [map_add, smul_eval, map_pow, eval_planeForm, map_zero, ↓reduceIte,
    Bool.false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hk0 : (0 : ℂ) ^ k = 0 := zero_pow (by omega)
  have h2 : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [show (1 : ℂ) + -Complex.I * Complex.I = 2 by rw [neg_mul, hI]; ring,
    show (1 : ℂ) + Complex.I * Complex.I = 0 by rw [hI]; ring, hk0, mul_zero, add_zero] at e1
  rw [show (1 : ℂ) + -Complex.I * -Complex.I = 0 by rw [neg_mul_neg, hI]; ring,
    show (1 : ℂ) + Complex.I * -Complex.I = 2 by rw [mul_neg, hI]; ring, hk0, mul_zero,
    zero_add] at e2
  exact ⟨(mul_eq_zero.1 e1).resolve_right h2, (mul_eq_zero.1 e2).resolve_right h2⟩

/-- `dim H_k(ℝ²) = 2` for `k ≥ 1` and `1` for `k = 0`. -/
theorem finrank_harmonicSubmodule_plane (k : ℕ) :
    finrank ℂ (harmonicSubmodule ℂ 2 k) = if k = 0 then 1 else 2 := by
  split_ifs with hk
  · subst hk
    rw [harmonicSubmodule_eq_of_lt_two (by norm_num), finrank_homogeneousSubmodule]
    simp
  · refine le_antisymm (finrank_harmonicSubmodule_two_le k) ?_
    have hli := planeForm_pow_linearIndependent (Nat.one_le_iff_ne_zero.2 hk)
    have hle : Submodule.span ℂ (Set.range ![planeForm true ^ k, planeForm false ^ k]) ≤
        harmonicSubmodule ℂ 2 k := by
      rw [Submodule.span_le, Set.range_subset_iff]
      intro i
      fin_cases i
      · exact planeForm_pow_mem true k
      · exact planeForm_pow_mem false k
    have := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at this

/-- **`(x₁ ∓ i x₂)^k` span `H_k(ℝ²)`** for `k ≥ 1`. -/
theorem span_planeForm_pow {k : ℕ} (hk : 1 ≤ k) :
    Submodule.span ℂ {planeForm true ^ k, planeForm false ^ k} = harmonicSubmodule ℂ 2 k := by
  have hli := planeForm_pow_linearIndependent hk
  have hr : Set.range ![planeForm true ^ k, planeForm false ^ k] =
      {planeForm true ^ k, planeForm false ^ k} := by
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
      Set.singleton_union]
  rw [← hr]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact planeForm_pow_mem true k
    · exact planeForm_pow_mem false k
  · rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_harmonicSubmodule_plane,
      ite_eq_right (by omega)]

/-! ## The patterns and the basis polynomials -/

/-- **The Gel'fand–Tsetlin patterns** of `H_k(ℝ^m)`, `m = n + 2`, by the branching: on `ℝ²` a sign
`b` (`true` for `+k₂`, i.e. `(x₁ − i x₂)^{k₂}`), only `true` when `k = 0`; on `ℝ^{m}`, `m ≥ 3`, a
`k_{m−1} ≤ k` and a pattern with top `k_{m−1}` on `ℝ^{m−1}`. -/
def GTPattern : ℕ → ℕ → Type
  | 0, k => {b : Bool // k = 0 → b = true}
  | n + 1, k => Σ j : Fin (k + 1), GTPattern n j

/-- The patterns are finitely many. -/
@[instance_reducible]
def GTPattern.fintype : ∀ n k, Fintype (GTPattern n k)
  | 0, k => (inferInstance : Fintype {b : Bool // k = 0 → b = true})
  | n + 1, k => by
    letI := fun j : Fin (k + 1) => GTPattern.fintype n j
    exact (inferInstance : Fintype (Σ j : Fin (k + 1), GTPattern n j))

instance (n k : ℕ) : Fintype (GTPattern n k) := GTPattern.fintype n k

/-- The rows `(k₂, …, k_m)` of a pattern, `m = n + 2`. -/
def GTPattern.row : ∀ {n k : ℕ}, GTPattern n k → Fin (n + 1) → ℕ
  | 0, k, _ => fun _ => k
  | _ + 1, k, ⟨_, p⟩ => Fin.snoc (GTPattern.row p) k

/-- The sign of `±k₂` (`true` for `+`). -/
def GTPattern.sign : ∀ {n k : ℕ}, GTPattern n k → Bool
  | 0, _, b => b.1
  | _ + 1, _, ⟨_, p⟩ => GTPattern.sign p

private theorem GTPattern.row_last : ∀ {n k : ℕ} (p : GTPattern n k), p.row (Fin.last n) = k
  | 0, _, _ => rfl
  | _ + 1, _, ⟨_, _⟩ => Fin.snoc_last (α := fun _ => ℕ) _ _

/-- The rows decrease: `k₂ ≤ k₃ ≤ ⋯ ≤ k_m = k`. -/
private theorem GTPattern.row_monotone : ∀ {n k : ℕ} (p : GTPattern n k), Monotone p.row
  | 0, _, _ => fun _ _ _ => le_rfl
  | n + 1, k, ⟨j, p⟩ => by
    intro a b hab
    change Fin.snoc (α := fun _ => ℕ) p.row k a ≤ Fin.snoc (α := fun _ => ℕ) p.row k b
    have hj : p.row (Fin.last n) ≤ k := by rw [GTPattern.row_last]; exact Nat.lt_succ_iff.1 j.2
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a, rfl⟩ | rfl <;>
      rcases Fin.eq_castSucc_or_eq_last b with ⟨b, rfl⟩ | rfl
    · simp only [Fin.snoc_castSucc]
      exact GTPattern.row_monotone p (Fin.castSucc_le_castSucc_iff.1 hab)
    · simp only [Fin.snoc_castSucc, Fin.snoc_last]
      exact (GTPattern.row_monotone p (Fin.le_last a)).trans hj
    · exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
    · exact le_rfl

/-- **The Gel'fand–Tsetlin polynomial** `h_{k,μ}` of a pattern on `ℝ^m`, `m = n + 2`:
`(x₁ ∓ i x₂)^k` on `ℝ²`, and `F^{(k − j)}_{m,j} h_{j,μ'}` on `ℝ^m`, `m ≥ 3`, for the pattern
`(j, μ')`, `h_{j,μ'}` lifted to the first `m − 1` coordinates. -/
def gtPoly : ∀ {n k : ℕ}, GTPattern n k → MvPolynomial (Fin (n + 2)) ℂ
  | 0, k, b => planeForm b.1 ^ k
  | n + 1, k, ⟨j, p⟩ => harmonicEmbeddingFactor ℂ (n + 2) j (k - j) * rename Fin.castSucc (gtPoly p)

theorem gtPoly_succ {n k : ℕ} (j : Fin (k + 1)) (p : GTPattern n j) :
    gtPoly (n := n + 1) ⟨j, p⟩ =
      harmonicEmbeddingFactor ℂ (n + 2) j (k - j) * rename Fin.castSucc (gtPoly p) := rfl

/-- `h_{k,μ} ∈ H_k(ℝ^m)`. -/
theorem gtPoly_mem : ∀ {n k : ℕ} (p : GTPattern n k), gtPoly p ∈ harmonicSubmodule ℂ (n + 2) k
  | 0, k, b => planeForm_pow_mem b.1 k
  | n + 1, k, ⟨j, p⟩ => by
    have := harmonicEmbeddingFactor_mul_rename_mem (gtPoly_mem p) (k - j)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 j.2)] at this

private theorem rename_castLE_self {N : ℕ} (h : N ≤ N) (P : MvPolynomial (Fin N) ℂ) :
    rename (Fin.castLE h) P = P := by
  rw [show (Fin.castLE h : Fin N → Fin N) = id from funext fun i => Fin.ext rfl, rename_id_apply]

private theorem rename_castSucc_rename_castLE {N M : ℕ} (h : N ≤ M) (P : MvPolynomial (Fin N) ℂ) :
    rename Fin.castSucc (rename (Fin.castLE h) P) = rename (Fin.castLE (h.trans (Nat.le_succ M))) P := by
  rw [rename_rename]
  congr 1

/-- **[BDeSL12, (3), p. 305], the printed product form**: on `ℝ^m`, `m = n + 2`, with
`(k₂, …, k_m) = row p` and `± = sign p`,
`h_{k,μ} = (x₁ ∓ i x₂)^{k₂} ∏_{r=3}^m F^{(k_r − k_{r−1})}_{r,k_{r−1}}`, each factor a polynomial of
the first `r` coordinates, embedded by `Fin.castLE` (the factor of index `r : Fin n` is
`F_{r+3}`, of `k_{r+2} = row p r.castSucc`). -/
theorem gtPoly_eq_prod : ∀ {n k : ℕ} (p : GTPattern n k),
    gtPoly p = rename (Fin.castLE (by omega : 2 ≤ n + 2)) (planeForm p.sign ^ p.row 0) *
      ∏ r : Fin n, rename (Fin.castLE (by omega : (r : ℕ) + 3 ≤ n + 2))
        (harmonicEmbeddingFactor ℂ (r + 2) (p.row r.castSucc) (p.row r.succ - p.row r.castSucc))
  | 0, k, b => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, rename_castLE_self]
    rfl
  | n + 1, k, ⟨j, q⟩ => by
    rw [gtPoly_succ, gtPoly_eq_prod q, map_mul, map_prod, rename_castSucc_rename_castLE,
      Fin.prod_univ_castSucc]
    simp only [rename_castSucc_rename_castLE, GTPattern.row, GTPattern.sign, Fin.snoc_castSucc,
      Fin.snoc_last, Fin.succ_last, Fin.val_last, Fin.succ_castSucc, Fin.val_castSucc,
      GTPattern.row_last, rename_castLE_self]
    have h0 : Fin.snoc (α := fun _ => ℕ) q.row k 0 = q.row 0 :=
      Fin.snoc_castSucc (α := fun _ => ℕ) _ _ 0
    rw [h0]
    ring

private theorem card_GTPattern_zero (k : ℕ) :
    Fintype.card (GTPattern 0 k) = if k = 0 then 1 else 2 := by
  change Fintype.card {b : Bool // k = 0 → b = true} = _
  split_ifs with hk
  · subst hk; decide
  · simp [hk]

/-- **The number of patterns is `dim H_k(ℝ^m)`**, `m = n + 2`. -/
theorem card_GTPattern : ∀ (n k : ℕ),
    Fintype.card (GTPattern n k) = finrank ℂ (harmonicSubmodule ℂ (n + 2) k)
  | 0, k => by rw [card_GTPattern_zero, finrank_harmonicSubmodule_plane]
  | n + 1, k => by
    change Fintype.card (Σ j : Fin (k + 1), GTPattern n j) = _
    rw [Fintype.card_sigma, finrank_harmonicSubmodule_succ_eq_sum (by omega)]
    exact Finset.sum_congr rfl fun j _ => card_GTPattern n j

/-- **The `h_{k,μ}` span `H_k(ℝ^m)`**, `m = n + 2`. -/
theorem span_gtPoly : ∀ (n k : ℕ),
    Submodule.span ℂ (Set.range (gtPoly (n := n) (k := k))) = harmonicSubmodule ℂ (n + 2) k
  | 0, k => by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 gtPoly_mem)) ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · intro P hP
      rw [harmonicSubmodule_eq_of_lt_two (by norm_num), mem_homogeneousSubmodule,
        ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hP
      have e : (C (P.coeff 0) : MvPolynomial (Fin 2) ℂ) =
          P.coeff 0 • gtPoly (n := 0) (k := 0) ⟨true, fun _ => rfl⟩ := by
        show _ = P.coeff 0 • planeForm true ^ 0
        rw [pow_zero, smul_eq_C_mul, mul_one]
      rw [hP, e]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · rw [← span_planeForm_pow hk]
      refine Submodule.span_mono ?_
      rintro _ (rfl | rfl)
      · exact ⟨⟨true, fun _ => rfl⟩, rfl⟩
      · exact ⟨⟨false, fun h => absurd h hk.ne'⟩, rfl⟩
  | n + 1, k => by
    refine le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 gtPoly_mem)) fun P hP => ?_
    obtain ⟨h, hh, rfl⟩ := exists_branching (by omega) hP
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < k + 1 := Finset.mem_range.1 hj
    have hmem := hh j
    rw [← span_gtPoly n j] at hmem
    generalize h j = y at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p, rfl⟩ := hx
      exact Submodule.subset_span ⟨⟨⟨j, hj'⟩, p⟩, rfl⟩
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add, mul_add]; exact add_mem hx hy
    | smul r x _ hx => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ r hx

theorem span_gtPoly_top (n k : ℕ) :
    Submodule.span ℂ (Set.range fun p : GTPattern n k =>
      (⟨gtPoly p, gtPoly_mem p⟩ : harmonicSubmodule ℂ (n + 2) k)) = ⊤ := by
  have h : (Submodule.span ℂ (Set.range fun p : GTPattern n k =>
      (⟨gtPoly p, gtPoly_mem p⟩ : harmonicSubmodule ℂ (n + 2) k))).map
        (harmonicSubmodule ℂ (n + 2) k).subtype =
      (⊤ : Submodule ℂ (harmonicSubmodule ℂ (n + 2) k)).map (harmonicSubmodule ℂ (n + 2) k).subtype := by
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    exact span_gtPoly n k
  exact Submodule.map_injective_of_injective (harmonicSubmodule ℂ (n + 2) k).injective_subtype h

/-- **[BDeSL12, (3), p. 305]: the Gel'fand–Tsetlin basis** `{h_{k,μ}}` of `H_k(ℝ^m)`, `m = n + 2`,
indexed by the patterns. -/
def sphericalGTBasis (n k : ℕ) : Basis (GTPattern n k) ℂ (harmonicSubmodule ℂ (n + 2) k) :=
  Basis.mk (v := fun p => ⟨gtPoly p, gtPoly_mem p⟩)
    (linearIndependent_of_top_le_span_of_card_eq_finrank (span_gtPoly_top n k).ge (card_GTPattern n k))
    (span_gtPoly_top n k).ge

@[simp]
theorem sphericalGTBasis_apply (n k : ℕ) (p : GTPattern n k) :
    (sphericalGTBasis n k p : MvPolynomial (Fin (n + 2)) ℂ) = gtPoly p := by
  rw [sphericalGTBasis, Basis.mk_apply]

/-- The `h_{k,μ}` are linearly independent. -/
theorem gtPoly_linearIndependent (n k : ℕ) : LinearIndependent ℂ (gtPoly (n := n) (k := k)) := by
  have := (sphericalGTBasis n k).linearIndependent.map' (harmonicSubmodule ℂ (n + 2) k).subtype
    (Submodule.ker_subtype _)
  convert this using 1
  funext p
  simp

end ClassicalAnalysis
