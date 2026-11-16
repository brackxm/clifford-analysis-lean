/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.InternalDirectSum
public import CliffordAnalysis.Euclidean.MonomialProduct

/-!
# The `p`-vectors of `Cl_{0,n}`

[BDS82, 1.4, p. 3]: the subspace `C^p` of `p`-vectors is spanned by the `(n choose p)` monomials
`e_A`, `#A = p` (`euclideanGrade`, `finrank_euclideanGrade`); `x` is a `p`-vector exactly when its
coefficients live on `#A = p` (`mem_euclideanGrade_iff`), and `Cl_{0,n} = ⨁_{p ≤ n} C^p`
(`isInternal_euclideanGrade`); the part of parity `i` is spanned by the `e_A` with `#A ≡ i (mod 2)`,
so `C⁺ = ⨁_{p even} C^p` [BDS82, 1.7, p. 5] (`mem_evenOdd_iff`). By [BDS82, 1.6, p. 5] the product
of a `1`-vector and a `p`-vector is the sum of a `(p − 1)`-vector and a `(p + 1)`-vector
(`ι_mul_mem_euclideanGrade_sup`): `eᵢ e_A = ± e_{A ∆ {i}}`, and `#(A ∆ {i}) = p ∓ 1`; more generally
a `p`-vector times a `q`-vector lies in `⨁_{k ≤ min(p, q)} C^{p+q−2k}`
(`mul_mem_iSup_euclideanGrade`). The outer product `v ∧ w = (vw − wv)/2` of [BDS82, 1.4, p. 4]
vanishes exactly for collinear vectors (`commute_ι_iff`); `ι` is injective, reading `v` off the
coefficients of the `eᵢ` (`repr_ι_singleton`; `ι_euclidean_injective` is in
`Euclidean/MonomialProduct.lean`). By dimension, `C⁰ = ℝ`, `C¹` is the space of vectors and
`Cⁿ = ℝ e_N` (`euclideanGrade_zero`, `range_ι_eq_euclideanGrade_one`, `euclideanGrade_self`).
-/

@[expose] public section

open Finset
open scoped symmDiff

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- The `p`-vectors `C^p`: the span of the monomials `e_A`, `#A = p` [BDS82, 1.4, p. 3]. -/
def euclideanGrade (n p : ℕ) : Submodule ℝ (EuclideanCliffordAlgebra n) :=
  Submodule.span ℝ (euclideanCliffordBasis n '' {s | s.card = p})

/-- `x` is a `p`-vector exactly when every monomial in it has `p` factors. -/
theorem mem_euclideanGrade_iff {p : ℕ} (x : EuclideanCliffordAlgebra n) :
    x ∈ euclideanGrade n p ↔ ∀ s, (euclideanCliffordBasis n).repr x s ≠ 0 → s.card = p := by
  rw [euclideanGrade, Module.Basis.mem_span_image]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs), fun h s hs =>
    h s (Finsupp.mem_support_iff.mp hs)⟩

/-- The coordinate `e_A` of a `p`-vector vanishes unless `|A| = p`. -/
theorem repr_eq_zero_of_mem_euclideanGrade {a : EuclideanCliffordAlgebra n} {p : ℕ}
    (ha : a ∈ euclideanGrade n p) {A : Finset (Fin n)} (hA : A.card ≠ p) :
    (euclideanCliffordBasis n).repr a A = 0 := by
  by_contra h
  exact hA ((mem_euclideanGrade_iff a).1 ha A h)

/-- The monomial `e_A` is a `#A`-vector. -/
theorem euclideanCliffordMonomial_mem_euclideanGrade (s : Finset (Fin n)) :
    euclideanCliffordMonomial n s ∈ euclideanGrade n s.card := by
  rw [← euclideanCliffordBasis_eq_monomial]
  exact Submodule.subset_span ⟨s, rfl, rfl⟩

/-- **`dim C^p = (n choose p)`** [BDS82, 1.4, p. 3]. -/
theorem finrank_euclideanGrade (p : ℕ) :
    Module.finrank ℝ (euclideanGrade n p) = n.choose p := by
  have hli : LinearIndependent ℝ
      (fun s : {s : Finset (Fin n) // s.card = p} => euclideanCliffordBasis n s) :=
    (euclideanCliffordBasis n).linearIndependent.comp _ Subtype.val_injective
  rw [euclideanGrade, show euclideanCliffordBasis n '' {s | s.card = p} =
      Set.range fun s : {s : Finset (Fin n) // s.card = p} => euclideanCliffordBasis n s by
    ext x
    simp, finrank_span_eq_card hli, Fintype.card_finset_len, Fintype.card_fin]

/-- **A `1`-vector times a `p`-vector is a `(p − 1)`-vector plus a `(p + 1)`-vector**
[BDS82, 1.6, p. 5]. -/
theorem ι_mul_mem_euclideanGrade_sup {p : ℕ} (v : Fin n → ℝ) {x : EuclideanCliffordAlgebra n}
    (hx : x ∈ euclideanGrade n p) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) v * x ∈
      euclideanGrade n (p - 1) ⊔ euclideanGrade n (p + 1) := by
  have hv : v = ∑ i, v i • standardBasisVector i := by
    funext j
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  have hgen : ∀ (i : Fin n) (s : Finset (Fin n)), s.card = p →
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        euclideanCliffordMonomial n s ∈ euclideanGrade n (p - 1) ⊔ euclideanGrade n (p + 1) := by
    intro i s hs
    rw [gen_mul_euclideanCliffordMonomial]
    refine Submodule.smul_mem _ _ ?_
    by_cases hi : i ∈ s
    · have hc : (s ∆ {i}).card = p - 1 := by
        have he : s ∆ {i} = s.erase i := by
          ext j
          by_cases hj : j = i <;> simp [mem_symmDiff, hj, hi]
        rw [he, card_erase_of_mem hi, hs]
      exact Submodule.mem_sup_left (hc ▸ euclideanCliffordMonomial_mem_euclideanGrade _)
    · have hc : (s ∆ {i}).card = p + 1 := by
        have he : s ∆ {i} = insert i s := by
          ext j
          by_cases hj : j = i <;> simp [mem_symmDiff, hj, hi]
        rw [he, card_insert_of_notMem hi, hs]
      exact Submodule.mem_sup_right (hc ▸ euclideanCliffordMonomial_mem_euclideanGrade _)
  rw [euclideanGrade] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨s, hs, rfl⟩ := hy
      rw [euclideanCliffordBasis_eq_monomial, hv, map_sum, Finset.sum_mul]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_smul, smul_mul_assoc]
        exact Submodule.smul_mem _ _ (hgen i s hs)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy

/-- The coefficient of `eᵢ` in a vector is its `i`-th coordinate. -/
theorem repr_ι_singleton (v : Fin n → ℝ) (i : Fin n) :
    (euclideanCliffordBasis n).repr (CliffordAlgebra.ι (euclideanQuadraticForm n) v) {i} = v i := by
  classical
  have hv : v = ∑ j, v j • standardBasisVector j := by
    funext j
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, ← euclideanCliffordMonomial_singleton,
    ← euclideanCliffordBasis_eq_monomial, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, singleton_inj, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Two vectors commute exactly when they are collinear** [BDS82, 1.4, p. 4]: the outer product
`v ∧ w = (vw − wv)/2` vanishes exactly for linearly dependent `v`, `w`. If `vw = wv` then
`vw = (v|w)` is a scalar, and `v (vw) = v² w` against `(vw) v` gives `|v|² w = −(v|w) v`. -/
theorem commute_ι_iff (v w : Fin n → ℝ) :
    Commute (CliffordAlgebra.ι (euclideanQuadraticForm n) v)
        (CliffordAlgebra.ι (euclideanQuadraticForm n) w) ↔
      v = 0 ∨ ∃ c : ℝ, w = c • v := by
  constructor
  · intro h
    by_cases hv : v = 0
    · exact Or.inl hv
    right
    obtain ⟨b, hb⟩ : ∃ b, b = QuadraticMap.polar (euclideanQuadraticForm n) v w := ⟨_, rfl⟩
    have hpol := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) v w
    rw [← h.eq, ← hb] at hpol
    have h2 : CliffordAlgebra.ι (euclideanQuadraticForm n) v *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w = (b / 2) • 1 := by
      rw [Algebra.algebraMap_eq_smul_one] at hpol
      rw [div_eq_inv_mul, mul_smul, ← hpol, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    have key : CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanQuadraticForm n v • w) =
        CliffordAlgebra.ι (euclideanQuadraticForm n) ((b / 2) • v) := by
      rw [map_smul, map_smul]
      calc euclideanQuadraticForm n v • CliffordAlgebra.ι (euclideanQuadraticForm n) w
          = CliffordAlgebra.ι (euclideanQuadraticForm n) v *
              CliffordAlgebra.ι (euclideanQuadraticForm n) v *
              CliffordAlgebra.ι (euclideanQuadraticForm n) w := by
            rw [CliffordAlgebra.ι_sq_scalar, Algebra.smul_def]
        _ = CliffordAlgebra.ι (euclideanQuadraticForm n) v *
              CliffordAlgebra.ι (euclideanQuadraticForm n) w *
              CliffordAlgebra.ι (euclideanQuadraticForm n) v := by
            rw [mul_assoc, h2, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
        _ = (b / 2) • CliffordAlgebra.ι (euclideanQuadraticForm n) v := by
            rw [h2, smul_mul_assoc, one_mul]
    have hQ : euclideanQuadraticForm n v ≠ 0 := by
      intro h0
      apply hv
      have hsum : ∑ i, v i * v i = 0 := by
        have := h0
        simp only [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
          neg_one_mul, Finset.sum_neg_distrib, neg_eq_zero] at this
        exact this
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp hsum i
        (Finset.mem_univ i)
      simpa using this
    refine ⟨(euclideanQuadraticForm n v)⁻¹ * (b / 2), ?_⟩
    rw [mul_smul, ← ι_euclidean_injective key, smul_smul, inv_mul_cancel₀ hQ, one_smul]
  · rintro (rfl | ⟨c, rfl⟩)
    · rw [map_zero]
      exact Commute.zero_left _
    · rw [map_smul]
      exact (Commute.refl _).smul_right c

/-- `C^p` is the supremum of the lines through the `e_A`, `#A = p`. -/
theorem euclideanGrade_eq_iSup (p : ℕ) :
    euclideanGrade n p = ⨆ (s : Finset (Fin n)) (_ : s.card = p),
      Submodule.span ℝ {euclideanCliffordBasis n s} := by
  rw [euclideanGrade, Set.image_eq_iUnion, Submodule.span_iUnion₂]
  rfl

/-- **`Cl_{0,n} = ⨁_{p ≤ n} C^p`** [BDS82, 1.4, p. 3]: the `p`-vectors form an internal direct
sum, the monomials being a basis grouped by length. -/
theorem isInternal_euclideanGrade :
    DirectSum.IsInternal fun p : Fin (n + 1) => euclideanGrade n p := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  obtain ⟨φ, hφ⟩ : ∃ φ : Finset (Fin n) → Fin (n + 1), φ = fun s =>
      ⟨s.card, Nat.lt_succ_of_le ((card_le_univ s).trans_eq (Fintype.card_fin n))⟩ := ⟨_, rfl⟩
  have hfib : ∀ p : Fin (n + 1), euclideanGrade n p =
      ⨆ (s : Finset (Fin n)) (_ : φ s = p), Submodule.span ℝ {euclideanCliffordBasis n s} := by
    intro p
    rw [euclideanGrade_eq_iSup]
    refine iSup_congr fun s => iSup_congr_Prop ?_ fun _ => rfl
    rw [hφ, Fin.ext_iff]
  constructor
  · have h := iSupIndep.iSup_fiber
      (euclideanCliffordBasis n).linearIndependent.iSupIndep_span_singleton φ
    convert h using 1
    funext p
    exact hfib p
  · simp only [hfib]
    rw [iSup_comm, iSup_congr fun s => iSup_iSup_eq_right, Submodule.iSup_span,
      Set.iUnion_singleton_eq_range, (euclideanCliffordBasis n).span_eq]

/-- A monomial `e_A` has the parity of `#A`. -/
theorem euclideanCliffordMonomial_mem_evenOdd (s : Finset (Fin n)) :
    euclideanCliffordMonomial n s ∈
      CliffordAlgebra.evenOdd (euclideanQuadraticForm n) (s.card : ZMod 2) := by
  have key : ∀ l : List (Fin n), (l.map fun i =>
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod ∈
        CliffordAlgebra.evenOdd (euclideanQuadraticForm n) (l.length : ZMod 2) := by
    intro l
    induction l with
    | nil => simpa using Submodule.one_le.mp (CliffordAlgebra.one_le_evenOdd_zero _)
    | cons i l ih =>
        rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_comm]
        exact SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ _) ih
  simpa [euclideanCliffordMonomial] using key (s.sort (· ≤ ·))

/-- **The even and the odd part, coefficientwise** [BDS82, 1.7, p. 5]: `x` lies in the part of
parity `i` exactly when every monomial in it has `#A ≡ i (mod 2)`; so `C⁺ = ⨁_{p even} C^p`. -/
theorem mem_evenOdd_iff (x : EuclideanCliffordAlgebra n) (i : ZMod 2) :
    x ∈ CliffordAlgebra.evenOdd (euclideanQuadraticForm n) i ↔
      ∀ s, (euclideanCliffordBasis n).repr x s ≠ 0 → (s.card : ZMod 2) = i := by
  classical
  have hmem : ∀ (j : ZMod 2) (t : Finset (Finset (Fin n))), (∀ s ∈ t, (s.card : ZMod 2) = j) →
      ∑ s ∈ t, (euclideanCliffordBasis n).repr x s • euclideanCliffordBasis n s ∈
        CliffordAlgebra.evenOdd (euclideanQuadraticForm n) j := fun j t ht =>
    Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (by
      rw [euclideanCliffordBasis_eq_monomial, ← ht s hs]
      exact euclideanCliffordMonomial_mem_evenOdd s)
  constructor
  · intro hx s hs
    by_contra hne
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Finset (Fin n) => (s.card : ZMod 2) = i)
      (fun s => (euclideanCliffordBasis n).repr x s • euclideanCliffordBasis n s)
    rw [(euclideanCliffordBasis n).sum_repr] at hsplit
    obtain ⟨y, hy⟩ : ∃ y, y = ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) =>
        ¬(s.card : ZMod 2) = i), (euclideanCliffordBasis n).repr x s • euclideanCliffordBasis n s :=
      ⟨_, rfl⟩
    have hflip : ∀ a b : ZMod 2, a ≠ b → a = b + 1 := by decide
    have hy1 : y ∈ CliffordAlgebra.evenOdd (euclideanQuadraticForm n) (i + 1) :=
      hy ▸ hmem _ _ fun t ht => hflip _ _ (Finset.mem_filter.mp ht).2
    have hy0 : y ∈ CliffordAlgebra.evenOdd (euclideanQuadraticForm n) i := by
      have : y = x - ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin n) => (s.card : ZMod 2) = i),
          (euclideanCliffordBasis n).repr x s • euclideanCliffordBasis n s := by
        rw [hy]
        exact eq_sub_of_add_eq' hsplit
      rw [this]
      exact Submodule.sub_mem _ hx (hmem _ _ fun t ht => (Finset.mem_filter.mp ht).2)
    have hdisj : Disjoint (CliffordAlgebra.evenOdd (euclideanQuadraticForm n) i)
        (CliffordAlgebra.evenOdd (euclideanQuadraticForm n) (i + 1)) := by
      fin_cases i
      · exact (CliffordAlgebra.evenOdd_isCompl _).disjoint
      · exact (CliffordAlgebra.evenOdd_isCompl _).disjoint.symm
    have hz : y = 0 := Submodule.disjoint_def.mp hdisj y hy0 hy1
    have hc := congrArg (fun z => (euclideanCliffordBasis n).repr z s) hz
    simp only [hy, map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and, hne, not_false_eq_true,
      ite_true, map_zero, Finsupp.zero_apply] at hc
    exact hs hc
  · intro h
    rw [← (euclideanCliffordBasis n).sum_repr x]
    refine Submodule.sum_mem _ fun s _ => ?_
    by_cases hs : (euclideanCliffordBasis n).repr x s = 0
    · rw [hs, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      rw [euclideanCliffordBasis_eq_monomial, ← h s hs]
      exact euclideanCliffordMonomial_mem_evenOdd s

/-- **`C¹` is the space of vectors** [BDS82, 1.4, p. 3]: `C¹ = ι(ℝⁿ)`. The vectors lie in `C¹`, and
both have dimension `n`. -/
theorem range_ι_eq_euclideanGrade_one :
    LinearMap.range (CliffordAlgebra.ι (euclideanQuadraticForm n)) = euclideanGrade n 1 := by
  have : FiniteDimensional ℝ (EuclideanCliffordAlgebra n) :=
    Module.Finite.of_basis (euclideanCliffordBasis n)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have hv : v = ∑ i, v i • standardBasisVector i := by
      funext j
      simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← euclideanCliffordMonomial_singleton]
    exact Submodule.smul_mem _ _
      (card_singleton i ▸ euclideanCliffordMonomial_mem_euclideanGrade {i})
  · rw [finrank_euclideanGrade, Nat.choose_one_right,
      LinearMap.finrank_range_of_inj ι_euclidean_injective, Module.finrank_fin_fun]

/-- **`C⁰ = ℝ`**, the scalars [BDS82, 1.4, p. 3]. -/
theorem euclideanGrade_zero : euclideanGrade n 0 = Submodule.span ℝ {1} := by
  have : FiniteDimensional ℝ (EuclideanCliffordAlgebra n) :=
    Module.Finite.of_basis (euclideanCliffordBasis n)
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le, Set.singleton_subset_iff, ← euclideanCliffordMonomial_empty]
    exact card_empty (α := Fin n) ▸ euclideanCliffordMonomial_mem_euclideanGrade ∅
  · rw [finrank_euclideanGrade, Nat.choose_zero_right, finrank_span_singleton one_ne_zero]

/-- **`Cⁿ = ℝ e_N`**, the pseudoscalars [BDS82, 1.4, p. 3]. -/
theorem euclideanGrade_self :
    euclideanGrade n n = Submodule.span ℝ {euclideanCliffordMonomial n univ} := by
  have : FiniteDimensional ℝ (EuclideanCliffordAlgebra n) :=
    Module.Finite.of_basis (euclideanCliffordBasis n)
  have hne : euclideanCliffordMonomial n univ ≠ 0 := by
    rw [← euclideanCliffordBasis_eq_monomial]
    exact (euclideanCliffordBasis n).ne_zero univ
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    have h := euclideanCliffordMonomial_mem_euclideanGrade (n := n) univ
    rwa [card_univ, Fintype.card_fin] at h
  · rw [finrank_euclideanGrade, Nat.choose_self, finrank_span_singleton hne]

/-- `|A ∆ B| + 2 |A ∩ B| = |A| + |B|`. -/
theorem card_symmDiff_add_two_mul_card_inter (s t : Finset (Fin n)) :
    (s ∆ t).card + 2 * (s ∩ t).card = s.card + t.card := by
  rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := card_sdiff_add_card_inter s t
  have h2 := card_sdiff_add_card_inter t s
  rw [inter_comm] at h2
  omega

/-- **A `p`-vector times a `q`-vector lies in `⨁_{k ≤ min(p, q)} C^{p+q−2k}`** [BDS82, 1.6, p. 5]:
`e_A e_B = ± e_{A ∆ B}`, `#(A ∆ B) = p + q − 2 #(A ∩ B)`. -/
theorem mul_mem_iSup_euclideanGrade {p q : ℕ} {x y : EuclideanCliffordAlgebra n}
    (hx : x ∈ euclideanGrade n p) (hy : y ∈ euclideanGrade n q) :
    x * y ∈ ⨆ (k : ℕ) (_ : k ≤ min p q), euclideanGrade n (p + q - 2 * k) := by
  refine (show euclideanGrade n p * euclideanGrade n q ≤
      ⨆ (k : ℕ) (_ : k ≤ min p q), euclideanGrade n (p + q - 2 * k) from ?_)
    (Submodule.mul_mem_mul hx hy)
  rw [euclideanGrade, euclideanGrade, Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  have hs' : s.card = p := hs
  have ht' : t.card = q := ht
  have hk : (s ∩ t).card ≤ min p q :=
    le_min ((card_le_card inter_subset_left).trans_eq hs')
      ((card_le_card inter_subset_right).trans_eq ht')
  have hc : (s ∆ t).card = p + q - 2 * (s ∩ t).card := by
    have := card_symmDiff_add_two_mul_card_inter s t
    omega
  rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordBasis_eq_monomial]
  show euclideanCliffordMonomial n s * euclideanCliffordMonomial n t ∈ _
  rw [euclideanCliffordMonomial_mul]
  refine Submodule.smul_mem _ _
    (Submodule.mem_iSup_of_mem (s ∩ t).card (Submodule.mem_iSup_of_mem hk ?_))
  exact hc ▸ euclideanCliffordMonomial_mem_euclideanGrade (s ∆ t)

end CliffordAnalysis
