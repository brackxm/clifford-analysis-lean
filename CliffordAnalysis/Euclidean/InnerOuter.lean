/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Grade
public import CliffordAnalysis.Euclidean.Centre
public import Mathlib.Tactic.NoncommRing

/-!
# Inner and outer products with a vector

[DSS92, I.1.7.1, p. 62], the fundamental formulas: for a vector `u` and an `r`-vector `v`,
`u · v = [u v]_{r−1} = ½(u v − (−1)^r v u)` and `u ∧ v = [u v]_{r+1} = ½(u v + (−1)^r v u)`. Here
with the main involution in place of `(−1)^r` (`involute_eq_neg_one_pow_smul`):
`u · a = ½(u a − â u)` (`vectorInner`) and `u ∧ a = ½(u a + â u)` (`vectorOuter`), defined for every
`a`, with `u a = u · a + u ∧ a` (`vectorInner_add_vectorOuter`); for `a ∈ C^r` they are an
`(r − 1)`- and an `(r + 1)`-vector (`vectorInner_mem_euclideanGrade`,
`vectorOuter_mem_euclideanGrade`), so they are the `(r − 1)`- and `(r + 1)`-vector parts of `u a`,
and the only such splitting (`eq_vectorInner_of_add_eq`). Both are nilpotent, `u · (u · a) = 0` and
`u ∧ (u ∧ a) = 0` (`vectorInner_vectorInner`, `vectorOuter_vectorOuter`), `u² = −|u|²` being scalar.
For an `r`-vector `a`, `∑ᵢ eᵢ a eᵢ = (−1)^{r+1}(n − 2r) a` (`sum_gen_mul_mul_gen_of_mem_euclideanGrade`,
[BDKD05, Lemma 3.4]): `eᵢ e_A eᵢ = (−1)^{r+1} e_A` for the `n − r` indices `i ∉ A` and `(−1)^r e_A`
for the `r` indices `i ∈ A`.

On monomials: `ê_A eᵢ = eᵢ e_A` for `i ∉ A` and `−eᵢ e_A` for `i ∈ A`, while
`eᵢ e_A = ± e_{A ∆ {i}}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open scoped symmDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- The inner product `u · a = ½(u a − â u)` of a vector and a multivector. -/
def vectorInner (u : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  (2⁻¹ : ℝ) • (ιₙ u * a - involute a * ιₙ u)

/-- The outer product `u ∧ a = ½(u a + â u)` of a vector and a multivector. -/
def vectorOuter (u : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) : EuclideanCliffordAlgebra n :=
  (2⁻¹ : ℝ) • (ιₙ u * a + involute a * ιₙ u)

/-- `u a = u · a + u ∧ a`. -/
theorem vectorInner_add_vectorOuter (u : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) :
    vectorInner u a + vectorOuter u a = ιₙ u * a := by
  rw [vectorInner, vectorOuter, ← smul_add]
  module

/-- The main involution on an `r`-vector is `(−1)^r`. -/
theorem involute_eq_neg_one_pow_smul {r : ℕ} {a : EuclideanCliffordAlgebra n}
    (ha : a ∈ euclideanGrade n r) : involute a = ((-1 : ℝ) ^ r) • a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [euclideanCliffordBasis_eq_monomial, involute_euclideanCliffordMonomial,
      show s.card = r from hs]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

theorem involute_monomial_mul_gen_of_notMem {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) :
    involute (euclideanCliffordMonomial n s) * ιₙ (standardBasisVector i) =
      ιₙ (standardBasisVector i) * euclideanCliffordMonomial n s := by
  rw [involute_euclideanCliffordMonomial, gen_mul_euclideanCliffordMonomial_eq,
    Finset.erase_eq_of_notMem hi, smul_mul_assoc]

theorem involute_monomial_mul_gen_of_mem {s : Finset (Fin n)} {i : Fin n} (hi : i ∈ s) :
    involute (euclideanCliffordMonomial n s) * ιₙ (standardBasisVector i) =
      -(ιₙ (standardBasisVector i) * euclideanCliffordMonomial n s) := by
  rw [involute_euclideanCliffordMonomial, gen_mul_euclideanCliffordMonomial_eq,
    Finset.card_erase_of_mem hi, smul_mul_assoc, ← neg_smul]
  congr 1
  have h1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
  obtain ⟨k, hk⟩ : ∃ k, s.card = k + 1 := ⟨s.card - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ]
  ring

theorem vectorInner_gen_monomial (i : Fin n) (s : Finset (Fin n)) :
    vectorInner (standardBasisVector i) (euclideanCliffordMonomial n s) =
      if i ∈ s then ιₙ (standardBasisVector i) * euclideanCliffordMonomial n s else 0 := by
  split_ifs with hi
  · rw [vectorInner, involute_monomial_mul_gen_of_mem hi, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  · rw [vectorInner, involute_monomial_mul_gen_of_notMem hi, sub_self, smul_zero]

theorem vectorOuter_gen_monomial (i : Fin n) (s : Finset (Fin n)) :
    vectorOuter (standardBasisVector i) (euclideanCliffordMonomial n s) =
      if i ∈ s then 0 else ιₙ (standardBasisVector i) * euclideanCliffordMonomial n s := by
  split_ifs with hi
  · rw [vectorOuter, involute_monomial_mul_gen_of_mem hi, add_neg_cancel, smul_zero]
  · rw [vectorOuter, involute_monomial_mul_gen_of_notMem hi, ← two_smul ℝ, smul_smul]
    norm_num

theorem vectorInner_eq_sum (u : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) :
    vectorInner u a = ∑ i, u i • vectorInner (standardBasisVector i) a := by
  have hv : u = ∑ i, u i • standardBasisVector i := by
    funext k
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [vectorInner, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem vectorOuter_eq_sum (u : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) :
    vectorOuter u a = ∑ i, u i • vectorOuter (standardBasisVector i) a := by
  have hv : u = ∑ i, u i • standardBasisVector i := by
    funext k
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [vectorOuter, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

/-- **`u · a` is an `(r − 1)`-vector** for `a ∈ C^r` [DSS92, I.1.7.1, p. 62]. -/
theorem vectorInner_mem_euclideanGrade (u : Fin n → ℝ) {r : ℕ} {a : EuclideanCliffordAlgebra n}
    (ha : a ∈ euclideanGrade n r) : vectorInner u a ∈ euclideanGrade n (r - 1) := by
  rw [vectorInner_eq_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [euclideanCliffordBasis_eq_monomial, vectorInner_gen_monomial]
    split_ifs with hi
    · rw [gen_mul_euclideanCliffordMonomial]
      refine Submodule.smul_mem _ _ ?_
      simp only [symmDiff_singleton_eq, hi, ↓reduceIte]
      have := euclideanCliffordMonomial_mem_euclideanGrade (n := n) (s.erase i)
      rwa [Finset.card_erase_of_mem hi, show s.card = r from hs] at this
    · exact Submodule.zero_mem _
  | zero => simp [vectorInner]
  | add x y _ _ hx hy =>
    rw [show vectorInner (standardBasisVector i) (x + y) =
      vectorInner (standardBasisVector i) x + vectorInner (standardBasisVector i) y by
        simp only [vectorInner, map_add, mul_add, add_mul]; module]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show vectorInner (standardBasisVector i) (c • x) =
      c • vectorInner (standardBasisVector i) x by
        simp only [vectorInner, map_smul, mul_smul_comm, smul_mul_assoc]; module]
    exact Submodule.smul_mem _ _ hx

/-- **`u ∧ a` is an `(r + 1)`-vector** for `a ∈ C^r` [DSS92, I.1.7.1, p. 62]. -/
theorem vectorOuter_mem_euclideanGrade (u : Fin n → ℝ) {r : ℕ} {a : EuclideanCliffordAlgebra n}
    (ha : a ∈ euclideanGrade n r) : vectorOuter u a ∈ euclideanGrade n (r + 1) := by
  rw [vectorOuter_eq_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [euclideanCliffordBasis_eq_monomial, vectorOuter_gen_monomial]
    split_ifs with hi
    · exact Submodule.zero_mem _
    · rw [gen_mul_euclideanCliffordMonomial]
      refine Submodule.smul_mem _ _ ?_
      simp only [symmDiff_singleton_eq, hi, ↓reduceIte]
      have := euclideanCliffordMonomial_mem_euclideanGrade (n := n) (insert i s)
      rwa [Finset.card_insert_of_notMem hi, show s.card = r from hs] at this
  | zero => simp [vectorOuter]
  | add x y _ _ hx hy =>
    rw [show vectorOuter (standardBasisVector i) (x + y) =
      vectorOuter (standardBasisVector i) x + vectorOuter (standardBasisVector i) y by
        simp only [vectorOuter, map_add, mul_add, add_mul]; module]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show vectorOuter (standardBasisVector i) (c • x) =
      c • vectorOuter (standardBasisVector i) x by
        simp only [vectorOuter, map_smul, mul_smul_comm, smul_mul_assoc]; module]
    exact Submodule.smul_mem _ _ hx

/-- `C^p ∩ C^q = 0` for `p ≠ q`. -/
theorem eq_zero_of_mem_euclideanGrade_of_mem {p q : ℕ} (hpq : p ≠ q)
    {x : EuclideanCliffordAlgebra n} (hp : x ∈ euclideanGrade n p) (hq : x ∈ euclideanGrade n q) : x = 0 := by
  refine (euclideanCliffordBasis n).ext_elem fun s => ?_
  rw [map_zero, Finsupp.zero_apply]
  by_contra hs
  exact hpq (((mem_euclideanGrade_iff x).mp hp s hs).symm.trans
    ((mem_euclideanGrade_iff x).mp hq s hs))

/-- **The splitting is unique**: `u a = b + c` with `b ∈ C^{r−1}`, `c ∈ C^{r+1}`, `a ∈ C^r`, forces
`b = u · a` and `c = u ∧ a`, the `(r − 1)`- and `(r + 1)`-vector parts of `u a`. -/
theorem eq_vectorInner_of_add_eq (u : Fin n → ℝ) {r : ℕ} {a b c : EuclideanCliffordAlgebra n}
    (ha : a ∈ euclideanGrade n r) (hb : b ∈ euclideanGrade n (r - 1))
    (hc : c ∈ euclideanGrade n (r + 1)) (h : ιₙ u * a = b + c) :
    b = vectorInner u a ∧ c = vectorOuter u a := by
  have hd : b - vectorInner u a = vectorOuter u a - c := by
    rw [sub_eq_sub_iff_add_eq_add, ← h, add_comm, vectorInner_add_vectorOuter]
  have h0 : b - vectorInner u a = 0 := by
    refine eq_zero_of_mem_euclideanGrade_of_mem (p := r - 1) (q := r + 1) (by omega)
      (Submodule.sub_mem _ hb (vectorInner_mem_euclideanGrade u ha)) ?_
    rw [hd]
    exact Submodule.sub_mem _ (vectorOuter_mem_euclideanGrade u ha) hc
  refine ⟨sub_eq_zero.mp h0, ?_⟩
  rw [h0, eq_comm, sub_eq_zero] at hd
  exact hd.symm

/-- **`u · (u · a) = 0`**. -/
theorem vectorInner_vectorInner (u : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) :
    vectorInner u (vectorInner u a) = 0 := by
  have hu := ι_sq_scalar (euclideanQuadraticForm n) u
  simp only [vectorInner, map_smul, map_sub, map_mul, involute_involute, involute_ι]
  have hc := Algebra.commutes (euclideanQuadraticForm n u) a
  have hc' := Algebra.commutes (euclideanQuadraticForm n u) (involute a)
  rw [← smul_zero (2⁻¹ : ℝ)]
  congr 1
  calc ιₙ u * ((2⁻¹ : ℝ) • (ιₙ u * a - involute a * ιₙ u)) -
        (2⁻¹ : ℝ) • (-ιₙ u * involute a - a * -ιₙ u) * ιₙ u
      = (2⁻¹ : ℝ) • (ιₙ u * ιₙ u * a - a * (ιₙ u * ιₙ u)) := by
        simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub]
        congr 1
        noncomm_ring
    _ = 0 := by rw [hu, hc, sub_self, smul_zero]

/-- **`u ∧ (u ∧ a) = 0`**. -/
theorem vectorOuter_vectorOuter (u : Fin n → ℝ) (a : EuclideanCliffordAlgebra n) :
    vectorOuter u (vectorOuter u a) = 0 := by
  have hu := ι_sq_scalar (euclideanQuadraticForm n) u
  simp only [vectorOuter, map_smul, map_add, map_mul, involute_involute, involute_ι]
  have hc := Algebra.commutes (euclideanQuadraticForm n u) a
  rw [← smul_zero (2⁻¹ : ℝ)]
  congr 1
  calc ιₙ u * ((2⁻¹ : ℝ) • (ιₙ u * a + involute a * ιₙ u)) +
        (2⁻¹ : ℝ) • (-ιₙ u * involute a + a * -ιₙ u) * ιₙ u
      = (2⁻¹ : ℝ) • (ιₙ u * ιₙ u * a - a * (ιₙ u * ιₙ u)) := by
        simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
        congr 1
        noncomm_ring
    _ = 0 := by rw [hu, hc, sub_self, smul_zero]

/-- `eᵢ e_A eᵢ = (−1)^{#A} e_A` for `i ∈ A` and `(−1)^{#A+1} e_A` for `i ∉ A`. -/
theorem gen_mul_monomial_mul_gen (s : Finset (Fin n)) (i : Fin n) :
    ιₙ (standardBasisVector i) * euclideanCliffordMonomial n s * ιₙ (standardBasisVector i) =
      (if i ∈ s then (-1 : ℝ) ^ s.card else (-1 : ℝ) ^ (s.card + 1)) •
        euclideanCliffordMonomial n s := by
  have hinv := involute_euclideanCliffordMonomial (n := n) s
  split_ifs with hi
  · have h := involute_monomial_mul_gen_of_mem hi
    rw [hinv, smul_mul_assoc] at h
    have h' : ιₙ (standardBasisVector i) * euclideanCliffordMonomial n s =
        -(((-1 : ℝ) ^ s.card) • (euclideanCliffordMonomial n s * ιₙ (standardBasisVector i))) := by
      rw [h, neg_neg]
    rw [h', neg_mul, smul_mul_assoc, mul_assoc, gen_mul_gen_self, mul_neg_one, smul_neg, neg_neg]
  · have h := involute_monomial_mul_gen_of_notMem hi
    rw [hinv, smul_mul_assoc] at h
    rw [← h, smul_mul_assoc, mul_assoc, gen_mul_gen_self, mul_neg_one, smul_neg, ← neg_smul,
      pow_succ]
    congr 1
    ring

/-- **`∑ᵢ eᵢ a eᵢ = (−1)^{r+1}(n − 2r) a`** for an `r`-vector `a`. -/
theorem sum_gen_mul_mul_gen_of_mem_euclideanGrade {r : ℕ} {a : EuclideanCliffordAlgebra n}
    (ha : a ∈ euclideanGrade n r) :
    ∑ i, ιₙ (standardBasisVector i) * a * ιₙ (standardBasisVector i) =
      ((-1 : ℝ) ^ (r + 1) * ((n : ℝ) - 2 * r)) • a := by
  classical
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [euclideanCliffordBasis_eq_monomial]
    simp only [gen_mul_monomial_mul_gen, ← Finset.sum_smul]
    congr 1
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      show s.card = r from hs, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff,
      Finset.inter_eq_left.mpr (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin,
      show s.card = r from hs]
    have hr : r ≤ n := by
      rw [← show s.card = r from hs]
      exact (Finset.card_le_univ s).trans (by simp)
    rw [Nat.cast_sub hr, pow_succ]
    ring
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [mul_add, add_mul, Finset.sum_add_distrib, hx, hy, smul_add]
  | smul c x _ hx =>
    simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum, hx, smul_comm c]

/-! ### Two vectors: the dot and wedge parts of their product -/

/-- **`u · v = ½(uv + vu)`** for vectors [BDeSLES12, §2]. -/
theorem vectorInner_ι_eq (u v : Fin n → ℝ) :
    vectorInner u (ιₙ v) = (2⁻¹ : ℝ) • (ιₙ u * ιₙ v + ιₙ v * ιₙ u) := by
  rw [vectorInner, involute_ι, neg_mul, sub_neg_eq_add]

/-- **`u ∧ v = ½(uv − vu)`** for vectors [BDeSLES12, §2]. -/
theorem vectorOuter_ι_eq (u v : Fin n → ℝ) :
    vectorOuter u (ιₙ v) = (2⁻¹ : ℝ) • (ιₙ u * ιₙ v - ιₙ v * ιₙ u) := by
  rw [vectorOuter, involute_ι, neg_mul, ← sub_eq_add_neg]

/-- `u · v = −⟪u, v⟫` for vectors: `vectorInner u (ι v) = −(∑ uᵢ vᵢ) · 1`. -/
theorem vectorInner_ι (u v : Fin n → ℝ) :
    vectorInner u (ιₙ v) = (-∑ i, u i * v i) • (1 : EuclideanCliffordAlgebra n) := by
  rw [vectorInner_ι_eq, ι_mul_ι_add_ι_mul_ι, Algebra.algebraMap_eq_smul_one, smul_smul,
    dotProduct]
  congr 1; ring

/-- The dot product `u · v` of two vectors is not `∑ uᵢ vᵢ` (`n ≥ 1`): it is `−∑ uᵢ vᵢ`; the printed
form of [BDeSLES12, §2, p. 3] fails. -/
theorem not_forall_vectorInner_ι_eq_sum (hn : 0 < n) :
    ¬ ∀ u v : Fin n → ℝ, vectorInner u (ιₙ v) = (∑ i, u i * v i) • (1 : EuclideanCliffordAlgebra n) := by
  intro h
  have h1 := h (standardBasisVector ⟨0, hn⟩) (standardBasisVector ⟨0, hn⟩)
  rw [vectorInner_ι, neg_smul, neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_smul] at h1
  have hs : ∑ i, standardBasisVector (⟨0, hn⟩ : Fin n) i * standardBasisVector ⟨0, hn⟩ i = 1 := by
    simp [standardBasisVector, Pi.single_apply]
  rw [hs, mul_one, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · exact one_ne_zero h1

/-- **`u ∧ v = ∑_{α<β} (u_α v_β − v_α u_β) e_α e_β`** for vectors [BDeSLES12, §2]. -/
theorem vectorOuter_ι_eq_sum (u v : Fin n → ℝ) :
    vectorOuter u (ιₙ v) = ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2),
      (u p.1 * v p.2 - v p.1 * u p.2) •
        (ιₙ (standardBasisVector p.1) * ιₙ (standardBasisVector p.2)) := by
  classical
  set S : Fin n × Fin n → EuclideanCliffordAlgebra n := fun p =>
    (u p.1 * v p.2 - v p.1 * u p.2) • (ιₙ (standardBasisVector p.1) * ιₙ (standardBasisVector p.2))
  have hexp : ιₙ u * ιₙ v - ιₙ v * ιₙ u = ∑ p : Fin n × Fin n, S p := by
    rw [ι_eq_sum_smul_generator u, ι_eq_sum_smul_generator v, Fintype.sum_prod_type]
    simp only [S, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, sub_smul,
      Finset.sum_sub_distrib]
    congr 1 <;> exact Finset.sum_comm
  have hswap : ∀ p : Fin n × Fin n, S p.swap = S p := fun p => by
    rcases eq_or_ne p.1 p.2 with h | h
    · simp only [S, Prod.fst_swap, Prod.snd_swap, h]
    · simp only [S, Prod.fst_swap, Prod.snd_swap, ι_standardBasisVector_mul_comm h.symm, smul_neg,
        ← neg_smul]
      congr 1; ring
  have hgt : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), S p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), S p :=
    Finset.sum_nbij' Prod.swap Prod.swap (by simp) (by simp) (by simp) (by simp)
      fun p _ => (hswap p).symm
  have hsplit : ∑ p : Fin n × Fin n, S p =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), S p +
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2 < p.1), S p := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 < p.2),
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun p : Fin n × Fin n => ¬p.1 < p.2)
        (fun p : Fin n × Fin n => p.2 < p.1), Finset.filter_filter, Finset.filter_filter]
    have hz : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 < p.2 ∧ ¬p.2 < p.1), S p =
        0 := Finset.sum_eq_zero fun p hp => by
      rw [Finset.mem_filter] at hp
      have h : p.1 = p.2 := le_antisymm (not_lt.1 hp.2.2) (not_lt.1 hp.2.1)
      simp only [S, h, mul_comm (v p.2), sub_self, zero_smul]
    rw [hz, add_zero]
    congr 2
    exact Finset.filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨not_lt.2 h.le, h⟩⟩
  rw [vectorOuter_ι_eq, hexp, hsplit, hgt, ← two_smul ℝ, smul_smul]
  norm_num

end CliffordAnalysis
