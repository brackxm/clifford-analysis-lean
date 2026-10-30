/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Centre
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.TwoSidedIdeal.Lattice

/-!
# Simplicity and the two-sided ideals of `Cl_{0,n}` and `Cl⁺_{0,n}`

[DSS92, I.1.9.1–I.1.9.2, p. 68] for `p = 0`, `q = n`. For even `n`, `Cl_{0,n}` has no two-sided
ideals but `0` and itself (`isSimpleRing_of_even`): a nonzero element of an ideal, moved by a
monomial to have nonzero scalar part, is averaged over conjugation by the generators onto that
scalar part. For odd `n`, `Cl⁺_{0,n} ≅ Cl_{0,n−1}` is simple (`isSimpleRing_even_of_odd`). For
`n ≡ 1 (mod 4)`, `Cl_{0,n}` is simple too, `a + b e_N` being invertible when `e_N² = −1`
(`isSimpleRing_of_mod_four_eq_one`), and so is `Cl⁺_{0,n}` for `n ≡ 2 (mod 4)`
(`isSimpleRing_even_of_mod_four_eq_two`).

For `n ≡ 3 (mod 4)` the two-sided ideals of `Cl_{0,n}` are `0`, `Cl_{0,n}` and the two eigenspaces
`(1 ± e_N)/2 · Cl_{0,n}` of `e_N` (`twoSidedIdeal_cases_of_mod_four_eq_three`), and as an algebra
`Cl_{0,n} ≅ Cl⁺_{0,n} × Cl⁺_{0,n}`, `(a, b) ↦ (1 + e_N)/2 · a + (1 − e_N)/2 · b`
(`euclideanSplitEquiv`). The isomorphism `Cl_{0,m} ≅ Cl⁺_{0,m+1}` carries the pseudoscalar to
`± e_N` for odd `m` (`euclideanEvenEquiv_euclideanPseudoscalar`), so for `n ≡ 0 (mod 4)` the
two-sided ideals of `Cl⁺_{0,n}` are `0`, `Cl⁺_{0,n}` and `(1 ± e_N)/2 · Cl⁺_{0,n}`
(`twoSidedIdeal_even_cases_of_mod_four_eq_zero`).
-/

@[expose] public section

open Finset
open scoped symmDiff

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- The generator `eᵢ = ι(εᵢ)`. -/
local notation "𝔢" i:max => CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector i)

/-! ### Simplicity [DSS92, I.1.9.1 (1), I.1.9.2 (1)] -/

section Simple

/-- One averaging step inside a two-sided ideal: `(y − eᵢ y eᵢ)/2` keeps the coefficients `y_S`
with `|S ∖ {i}|` even and kills the others. -/
theorem exists_mem_twoSidedIdeal_repr_eq_ite (I : TwoSidedIdeal (EuclideanCliffordAlgebra n))
    {y : EuclideanCliffordAlgebra n} (hy : y ∈ I) (i : Fin n) :
    ∃ z ∈ I, ∀ s, (euclideanCliffordBasis n).repr z s =
      if Even (s.erase i).card then (euclideanCliffordBasis n).repr y s else 0 := by
  refine ⟨algebraMap ℝ _ (1 / 2) * (y - (𝔢 i) * y * (𝔢 i)),
    I.mul_mem_left _ _ (I.sub_mem hy (I.mul_mem_right _ _ (I.mul_mem_left _ _ hy))), fun s => ?_⟩
  rw [← Algebra.smul_def, map_smul, map_sub, Finsupp.smul_apply, Finsupp.sub_apply,
    repr_gen_mul_mul_gen, smul_eq_mul]
  split_ifs with h
  · rw [h.neg_one_pow]
    ring
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow]
    ring

/-- Averaging over the generators in `A`: a two-sided ideal containing `y` contains the element
keeping exactly the coefficients `y_S` with `|S ∖ {i}|` even for every `i ∈ A`. -/
theorem exists_mem_twoSidedIdeal_repr_eq_ite_forall (I : TwoSidedIdeal (EuclideanCliffordAlgebra n))
    {y : EuclideanCliffordAlgebra n} (hy : y ∈ I) (A : Finset (Fin n)) :
    ∃ z ∈ I, ∀ s, (euclideanCliffordBasis n).repr z s =
      if ∀ i ∈ A, Even (s.erase i).card then (euclideanCliffordBasis n).repr y s else 0 := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨y, hy, fun s => by simp⟩
  | insert i A _ ih =>
      obtain ⟨z, hz, hzr⟩ := ih
      obtain ⟨w, hw, hwr⟩ := exists_mem_twoSidedIdeal_repr_eq_ite I hz i
      refine ⟨w, hw, fun s => ?_⟩
      rw [hwr, hzr]
      simp only [Finset.forall_mem_insert]
      by_cases h1 : Even (s.erase i).card <;> by_cases h2 : ∀ j ∈ A, Even (s.erase j).card <;>
        simp [h1, h2]

/-- Right multiplication by `e_S` moves the coefficient `x_S` to the scalar slot, up to sign. -/
theorem repr_mul_euclideanCliffordMonomial_empty (x : EuclideanCliffordAlgebra n)
    (s : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr (x * euclideanCliffordMonomial n s) ∅ =
      (euclideanCliffordBasis n).repr x s * euclideanMonomialSign s s := by
  classical
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr x]
  rw [Finset.sum_mul, Finset.sum_congr rfl fun t _ => by
    rw [smul_mul_assoc, euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial_mul,
      smul_smul, ← euclideanCliffordBasis_eq_monomial]]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp only [← bot_eq_empty, symmDiff_eq_bot, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A nonzero two-sided ideal contains an element with nonzero scalar part: `x e_S`, `x_S ≠ 0`. -/
theorem exists_mem_twoSidedIdeal_repr_empty_ne_zero (I : TwoSidedIdeal (EuclideanCliffordAlgebra n))
    {x : EuclideanCliffordAlgebra n} (hx : x ∈ I) (hx0 : x ≠ 0) :
    ∃ y ∈ I, (euclideanCliffordBasis n).repr y ∅ ≠ 0 := by
  obtain ⟨s, hs⟩ : ∃ s, (euclideanCliffordBasis n).repr x s ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hx0 ((euclideanCliffordBasis n).ext_elem fun s => by rw [h s, map_zero,
      Finsupp.zero_apply])
  refine ⟨x * euclideanCliffordMonomial n s, I.mul_mem_right _ _ hx, ?_⟩
  rw [repr_mul_euclideanCliffordMonomial_empty, euclideanMonomialSign]
  exact mul_ne_zero hs (pow_ne_zero _ (by norm_num))

/-- **`Cl_{0,n}` is simple for even `n`** [DSS92, I.1.9.1 (1), p. 68]: its only two-sided ideals
are `0` and `Cl_{0,n}`. A nonzero `x ∈ I` has some `x_S ≠ 0`; `x e_S ∈ I` has a nonzero scalar
part, and averaging over all the generators leaves only that scalar part, so `1 ∈ I`. -/
theorem isSimpleRing_of_even (hn : Even n) : IsSimpleRing (EuclideanCliffordAlgebra n) := by
  classical
  have hne : (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
    rw [← euclideanCliffordBasis_empty]
    exact (euclideanCliffordBasis n).ne_zero ∅
  have : Nontrivial (EuclideanCliffordAlgebra n) := ⟨⟨1, 0, hne⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hI (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr (h x hx))
  obtain ⟨y, hy, hy0⟩ := exists_mem_twoSidedIdeal_repr_empty_ne_zero I hx hx0
  obtain ⟨z, hz, hzr⟩ := exists_mem_twoSidedIdeal_repr_eq_ite_forall I hy univ
  have hz1 : z = (euclideanCliffordBasis n).repr y ∅ • (1 : EuclideanCliffordAlgebra n) := by
    refine (euclideanCliffordBasis n).ext_elem fun t => ?_
    rw [hzr, ← euclideanCliffordBasis_empty, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply]
    simp only [mem_univ, forall_const, forall_even_card_erase_iff,
      Nat.not_odd_iff_even.mpr hn, and_false, or_false, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h1 h2 h2
    · rw [h1]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  refine (TwoSidedIdeal.one_mem_iff I).mp ?_
  have := I.mul_mem_left (algebraMap ℝ _ ((euclideanCliffordBasis n).repr y ∅)⁻¹) _ hz
  rwa [hz1, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hy0, one_smul] at this

/-- **`Cl⁺_{0,n}` is simple for odd `n`** [DSS92, I.1.9.2 (1), p. 68], through
`Cl⁺_{0,m+1} ≅ Cl_{0,m}`. -/
theorem isSimpleRing_even_of_odd (hn : Odd n) :
    IsSimpleRing (CliffordAlgebra.even (euclideanQuadraticForm n)) := by
  obtain ⟨m, rfl⟩ := hn
  exact IsSimpleRing.of_ringEquiv (euclideanEvenEquiv (2 * m)).toRingEquiv
    (isSimpleRing_of_even ⟨m, by ring⟩)

/-- The coefficients of `a + b e_N`. -/
theorem repr_algebraMap_add_smul_euclideanPseudoscalar (a b : ℝ) (t : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr
        (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) t =
      (if t = ∅ then a else 0) + (if t = univ then b else 0) := by
  classical
  rw [Algebra.algebraMap_eq_smul_one, ← euclideanCliffordBasis_empty, euclideanPseudoscalar,
    ← euclideanCliffordBasis_eq_monomial, map_add, map_smul, map_smul, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
  simp only [mul_ite, mul_one, mul_zero, @eq_comm _ ∅ t, @eq_comm _ univ t]

/-- For `n ≥ 1`, `1` and `e_N` are linearly independent. -/
theorem algebraMap_add_smul_euclideanPseudoscalar_inj (hn : n ≠ 0) {a b c d : ℝ}
    (h : algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n =
      algebraMap ℝ _ c + d • euclideanPseudoscalar n) : a = c ∧ b = d := by
  have hne : (∅ : Finset (Fin n)) ≠ univ := fun h =>
    (notMem_empty (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)) (h ▸ mem_univ _)
  have h1 := congrArg (fun y => (euclideanCliffordBasis n).repr y ∅) h
  have h2 := congrArg (fun y => (euclideanCliffordBasis n).repr y univ) h
  simp only [repr_algebraMap_add_smul_euclideanPseudoscalar, hne, hne.symm, ite_true, ite_false,
    add_zero, zero_add] at h1 h2
  exact ⟨h1, h2⟩

/-- For odd `n`, a nonzero two-sided ideal of `Cl_{0,n}` contains some `a + b e_N`, `a ≠ 0`:
averaging over the generators keeps only the coefficients of `1` and `e_N`. -/
theorem exists_algebraMap_add_smul_mem_twoSidedIdeal (hn : Odd n)
    (I : TwoSidedIdeal (EuclideanCliffordAlgebra n)) {x : EuclideanCliffordAlgebra n} (hx : x ∈ I)
    (hx0 : x ≠ 0) :
    ∃ a b : ℝ, a ≠ 0 ∧ algebraMap ℝ _ a + b • euclideanPseudoscalar n ∈ I := by
  classical
  have hne : (∅ : Finset (Fin n)) ≠ univ := fun h => by
    obtain ⟨m, rfl⟩ := hn
    exact (notMem_empty (0 : Fin (2 * m + 1))) (h ▸ mem_univ _)
  obtain ⟨y, hy, hy0⟩ := exists_mem_twoSidedIdeal_repr_empty_ne_zero I hx hx0
  obtain ⟨z, hz, hzr⟩ := exists_mem_twoSidedIdeal_repr_eq_ite_forall I hy univ
  refine ⟨(euclideanCliffordBasis n).repr y ∅, (euclideanCliffordBasis n).repr y univ, hy0, ?_⟩
  convert hz using 1
  refine (euclideanCliffordBasis n).ext_elem fun t => ?_
  rw [hzr, repr_algebraMap_add_smul_euclideanPseudoscalar]
  simp only [mem_univ, forall_const, forall_even_card_erase_iff, hn, and_true]
  by_cases h1 : t = ∅
  · simp [h1, hne]
  · by_cases h2 : t = univ
    · simp [h2, hne.symm]
    · simp [h1, h2]

/-- **The two-sided ideals of `Cl_{0,n}`, `n ≡ 3 (mod 4)`** [DSS92, I.1.9.2 (2)₂, p. 68]: they are
`0`, `Cl_{0,n}`, and the two eigenspaces `{x : e_N x = x} = (1 + e_N)/2 · Cl_{0,n}` and
`{x : e_N x = −x} = (1 − e_N)/2 · Cl_{0,n}` of the central `e_N`, `e_N² = 1`. A nonzero ideal inside
an eigenspace contains `a + b e_N`, `a ≠ 0`, in that eigenspace, hence `1 ± e_N`. -/
theorem twoSidedIdeal_cases_of_mod_four_eq_three (hn : n % 4 = 3)
    (I : TwoSidedIdeal (EuclideanCliffordAlgebra n)) :
    I = ⊥ ∨ I = ⊤ ∨ (∀ x, x ∈ I ↔ euclideanPseudoscalar n * x = x) ∨
      (∀ x, x ∈ I ↔ euclideanPseudoscalar n * x = -x) := by
  have hodd : Odd n := ⟨n / 4 * 2 + 1, by omega⟩
  have hn0 : n ≠ 0 := by omega
  obtain ⟨e, he⟩ : ∃ e, e = euclideanPseudoscalar n := ⟨_, rfl⟩
  have hsq : e * e = 1 := he ▸ euclideanPseudoscalar_mul_self_of_mod_four_eq_three hn
  have hc : ∀ y, e * y = y * e := fun y => by
    rw [he]
    exact (Subalgebra.mem_center_iff.mp (euclideanPseudoscalar_mem_center hodd) y).symm
  let J : ℝ → TwoSidedIdeal (EuclideanCliffordAlgebra n) := fun ε =>
    TwoSidedIdeal.mk' {y | e * y = ε • y} (by simp)
      (fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at *
        rw [mul_add, hx, hy, smul_add])
      (fun {x} hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [mul_neg, hx, smul_neg])
      (fun {x y} hy => by
        simp only [Set.mem_ofPred_eq] at *
        rw [← mul_assoc, hc x, mul_assoc, hy, mul_smul_comm])
      (fun {x y} hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [← mul_assoc, hx, smul_mul_assoc])
  have hJ : ∀ ε y, y ∈ J ε ↔ e * y = ε • y := fun ε y => TwoSidedIdeal.mem_mk' _ _ _ _ _ _ y
  have step : ∀ ε : ℝ, ∀ x ∈ I, e * x = ε • x → x ≠ 0 → algebraMap ℝ _ 1 + ε • e ∈ I := by
    intro ε x hx hex hx0
    obtain ⟨a, b, ha, hw⟩ := exists_algebraMap_add_smul_mem_twoSidedIdeal hodd (I ⊓ J ε)
      ((TwoSidedIdeal.mem_inf _).mpr ⟨hx, (hJ ε x).mpr hex⟩) hx0
    rw [← he] at hw
    obtain ⟨hwI, hwJ⟩ := (TwoSidedIdeal.mem_inf _).mp hw
    rw [hJ] at hwJ
    have h1 : e * (algebraMap ℝ _ a + b • e) = algebraMap ℝ _ b + a • e := by
      rw [mul_add, mul_smul_comm, hsq, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, add_comm]
    have h2 : algebraMap ℝ (EuclideanCliffordAlgebra n) b + a • euclideanPseudoscalar n =
        algebraMap ℝ _ (ε * a) + (ε * b) • euclideanPseudoscalar n := by
      rw [← he, ← h1, hwJ, smul_add, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul]
    obtain ⟨hba, -⟩ := algebraMap_add_smul_euclideanPseudoscalar_inj hn0 h2
    have hw' : algebraMap ℝ _ a + b • e = a • (algebraMap ℝ _ 1 + ε • e) := by
      rw [hba, smul_add, smul_smul, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, smul_smul, mul_one, mul_comm]
    have := I.mul_mem_left (algebraMap ℝ _ a⁻¹) _ hwI
    rwa [hw', ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  have hplus : ∀ x, e * (x + e * x) = (1 : ℝ) • (x + e * x) := fun x => by
    rw [mul_add, ← mul_assoc, hsq, one_mul, one_smul, add_comm]
  have hminus : ∀ x, e * (x - e * x) = (-1 : ℝ) • (x - e * x) := fun x => by
    rw [mul_sub, ← mul_assoc, hsq, one_mul, neg_one_smul, neg_sub]
  have hmemp : ∀ x ∈ I, x + e * x ∈ I := fun x hx => I.add_mem hx (I.mul_mem_left _ _ hx)
  have hmemm : ∀ x ∈ I, x - e * x ∈ I := fun x hx => I.sub_mem hx (I.mul_mem_left _ _ hx)
  have hhalf : ∀ y ∈ I, (1 / 2 : ℝ) • y ∈ I := fun y hy => by
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ _ hy
  rw [← he]
  by_cases hP : algebraMap ℝ _ 1 + (1 : ℝ) • e ∈ I <;>
    by_cases hM : algebraMap ℝ _ 1 + (-1 : ℝ) • e ∈ I
  · refine Or.inr (Or.inl ((TwoSidedIdeal.one_mem_iff I).mp ?_))
    have := hhalf _ (I.add_mem hP hM)
    rwa [show (1 / 2 : ℝ) • (algebraMap ℝ (EuclideanCliffordAlgebra n) 1 + (1 : ℝ) • e +
      (algebraMap ℝ _ 1 + (-1 : ℝ) • e)) = 1 by rw [map_one]; module] at this
  · refine Or.inr (Or.inr (Or.inl fun x => ⟨fun hx => ?_, fun hex => ?_⟩))
    · by_contra hne
      exact hM (step (-1) _ (hmemm x hx) (hminus x) fun h => hne (sub_eq_zero.mp h).symm)
    · have := hhalf _ (I.mul_mem_right _ x hP)
      rwa [show (1 / 2 : ℝ) • ((algebraMap ℝ (EuclideanCliffordAlgebra n) 1 + (1 : ℝ) • e) * x) =
        x by rw [add_mul, map_one, one_mul, one_smul, hex]; module] at this
  · refine Or.inr (Or.inr (Or.inr fun x => ⟨fun hx => ?_, fun hex => ?_⟩))
    · by_contra hne
      exact hP (step 1 _ (hmemp x hx) (hplus x) fun h =>
        hne (by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h))
    · have := hhalf _ (I.mul_mem_right _ x hM)
      rwa [show (1 / 2 : ℝ) • ((algebraMap ℝ (EuclideanCliffordAlgebra n) 1 + (-1 : ℝ) • e) * x) =
        x by rw [add_mul, map_one, one_mul, smul_mul_assoc, hex]; module] at this
  · refine Or.inl (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr ?_)
    have h1 : x + e * x = 0 := by
      by_contra h
      exact hP (step 1 _ (hmemp x hx) (hplus x) h)
    have h2 : x - e * x = 0 := by
      by_contra h
      exact hM (step (-1) _ (hmemm x hx) (hminus x) h)
    calc x = (1 / 2 : ℝ) • (x + e * x) + (1 / 2 : ℝ) • (x - e * x) := by module
      _ = 0 := by rw [h1, h2, smul_zero, add_zero]

/-- **`Cl_{0,n}` is simple for `n ≡ 1 (mod 4)`** [DSS92, I.1.9.2 (2)₁, p. 68], its centre being
`≅ ℂ`: a nonzero ideal contains `a + b e_N`, `a ≠ 0`, and `(a − b e_N)(a + b e_N) = a² + b²`. -/
theorem isSimpleRing_of_mod_four_eq_one (hn : n % 4 = 1) :
    IsSimpleRing (EuclideanCliffordAlgebra n) := by
  have hodd : Odd n := ⟨n / 4 * 2, by omega⟩
  have hne : (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
    rw [← euclideanCliffordBasis_empty]
    exact (euclideanCliffordBasis n).ne_zero ∅
  have : Nontrivial (EuclideanCliffordAlgebra n) := ⟨⟨1, 0, hne⟩⟩
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I => ?_
  by_cases hI : I = ⊥
  · exact Or.inl hI
  right
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hI (eq_bot_iff.mpr fun x hx => (TwoSidedIdeal.mem_bot _).mpr (h x hx))
  obtain ⟨a, b, ha, hw⟩ := exists_algebraMap_add_smul_mem_twoSidedIdeal hodd I hx hx0
  have hsq := euclideanPseudoscalar_mul_self_of_mod_four_eq_one hn
  have hprod : (algebraMap ℝ (EuclideanCliffordAlgebra n) a - b • euclideanPseudoscalar n) *
      (algebraMap ℝ _ a + b • euclideanPseudoscalar n) = algebraMap ℝ _ (a ^ 2 + b ^ 2) := by
    simp only [Algebra.algebraMap_eq_smul_one, sub_mul, mul_add, smul_mul_smul_comm, one_mul,
      mul_one, hsq]
    module
  have hpos : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  refine (TwoSidedIdeal.one_mem_iff I).mp ?_
  have := I.mul_mem_left (algebraMap ℝ _ (a ^ 2 + b ^ 2)⁻¹ *
    (algebraMap ℝ _ a - b • euclideanPseudoscalar n)) _ hw
  rwa [mul_assoc, hprod, ← map_mul, inv_mul_cancel₀ hpos, map_one] at this

/-- **`Cl⁺_{0,n}` is simple for `n ≡ 2 (mod 4)`** [DSS92, I.1.9.1 (2)₁, p. 68], through
`Cl⁺_{0,n} ≅ Cl_{0,n−1}`. -/
theorem isSimpleRing_even_of_mod_four_eq_two (hn : n % 4 = 2) :
    IsSimpleRing (CliffordAlgebra.even (euclideanQuadraticForm n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact IsSimpleRing.of_ringEquiv (euclideanEvenEquiv m).toRingEquiv
    (isSimpleRing_of_mod_four_eq_one (by omega))

end Simple

/-! ### The pseudoscalar under `Cl_{0,m} ≅ Cl⁺_{0,m+1}` -/

section EvenPseudoscalar

open CliffordAlgebra

/-- A product of the `u aⱼ`, each `aⱼ` anticommuting with `u`, is `± u^k a₁ ⋯ a_k`. -/
theorem list_prod_map_mul_eq_smul {A : Type*} [Ring A] [Algebra ℝ A] (u : A) (l : List A)
    (hl : ∀ a ∈ l, a * u = -(u * a)) :
    ∃ c : ℝ, c ^ 2 = 1 ∧ (l.map (u * ·)).prod = c • (u ^ l.length * l.prod) := by
  induction l with
  | nil => exact ⟨1, by norm_num, by simp⟩
  | cons a l ih =>
      obtain ⟨c, hc, h⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
      have ha : ∀ k : ℕ, a * u ^ k = (-1 : ℝ) ^ k • (u ^ k * a) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
            rw [pow_succ, ← mul_assoc, ihk, smul_mul_assoc, mul_assoc, hl a List.mem_cons_self,
              mul_neg, ← mul_assoc, smul_neg, ← neg_smul, pow_succ (-1 : ℝ), mul_neg_one]
      refine ⟨c * (-1) ^ l.length, ?_, ?_⟩
      · rw [mul_pow, hc, ← pow_mul, mul_comm l.length 2, pow_mul, neg_one_sq, one_pow, one_mul]
      · rw [List.map_cons, List.prod_cons, h, mul_smul_comm, List.length_cons, List.prod_cons,
          mul_assoc u a, ← mul_assoc a, ha, smul_mul_assoc, mul_smul_comm, smul_smul]
        simp only [pow_succ', mul_assoc]

/-- `e_N` as the ordered product over `List.finRange n`. -/
theorem euclideanPseudoscalar_eq_prod_finRange (n : ℕ) :
    euclideanPseudoscalar n =
      ((List.finRange n).map fun i =>
        ι (euclideanQuadraticForm n) (standardBasisVector i)).prod := by
  rw [euclideanPseudoscalar, euclideanCliffordMonomial, Fin.sort_univ]

/-- **`Cl_{0,m} ≅ Cl⁺_{0,m+1}` carries the pseudoscalar to `± e_N`** for odd `m`: `e'ᵢ ↦ e₀ eᵢ₊₁`,
and `(e₀ e₁)(e₀ e₂) ⋯ (e₀ e_m) = ± e₀^m e₁ ⋯ e_m = ± e₀ e₁ ⋯ e_m`. -/
theorem euclideanEvenEquiv_euclideanPseudoscalar {m : ℕ} (hm : Odd m) :
    ∃ c : ℝ, c ^ 2 = 1 ∧ (euclideanEvenEquiv m (euclideanPseudoscalar m) : CliffordAlgebra _) =
      c • euclideanPseudoscalar (m + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0) := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (List.finRange m).map fun i =>
      ι (euclideanQuadraticForm (m + 1)) (standardBasisVector i.succ) := ⟨_, rfl⟩
  have hcons : ∀ i : Fin m, (Fin.cons 0 (standardBasisVector i) : Fin (m + 1) → ℝ) =
      standardBasisVector i.succ := fun i => by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [standardBasisVector, Fin.succ_ne_zero]
    · simp [standardBasisVector, Pi.single_apply]
  have h0 : (Fin.cons 1 0 : Fin (m + 1) → ℝ) = standardBasisVector 0 := by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [standardBasisVector]
    · simp [standardBasisVector, Fin.succ_ne_zero]
  have himage : (euclideanEvenEquiv m (euclideanPseudoscalar m) : CliffordAlgebra _) =
      (l.map (u * ·)).prod := by
    rw [euclideanPseudoscalar_eq_prod_finRange,
      show ∀ x, (euclideanEvenEquiv m x : CliffordAlgebra _) =
        ((CliffordAlgebra.even _).val.comp (euclideanEvenEquiv m).toAlgHom) x from fun _ => rfl,
      map_list_prod, List.map_map, hl, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp_apply, AlgHom.coe_comp, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom]
    rw [euclideanEvenEquiv_ι, hcons, hu, h0]
  have hanti : ∀ a ∈ l, a * u = -(u * a) := by
    intro a ha
    rw [hl] at ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    rw [hu, ← euclideanCliffordMonomial_singleton (0 : Fin (m + 1)),
      gen_mul_euclideanCliffordMonomial_eq,
      erase_eq_of_notMem (by simp [Fin.succ_ne_zero]), card_singleton, pow_one, neg_one_smul]
  obtain ⟨c, hc, h⟩ := list_prod_map_mul_eq_smul u l hanti
  obtain ⟨k, rfl⟩ := hm
  have hlen : l.length = 2 * k + 1 := by rw [hl, List.length_map, List.length_finRange]
  have huu : u * u = -1 := by rw [hu]; exact gen_mul_gen_self 0
  refine ⟨c * (-1) ^ k, by rw [mul_pow, hc, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq,
    one_pow, one_mul], ?_⟩
  rw [himage, h, hlen, pow_succ, pow_mul, sq, huu, euclideanPseudoscalar_eq_prod_finRange,
    List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, ← hu,
    show ((-1 : CliffordAlgebra (euclideanQuadraticForm (2 * k + 1 + 1))) ^ k) =
      algebraMap ℝ _ ((-1) ^ k) by simp,
    ← Algebra.smul_def, smul_mul_assoc, smul_smul, hl]
  rfl

/-- **The two-sided ideals of `Cl⁺_{0,n}`, `n ≡ 0 (mod 4)`** [DSS92, I.1.9.1 (2)₂, p. 68]: `0`,
`Cl⁺_{0,n}`, and the two eigenspaces `(1 ± e_N)/2 · Cl⁺_{0,n}` of `e_N`. Transported from
`twoSidedIdeal_cases_of_mod_four_eq_three` through `Cl_{0,n−1} ≅ Cl⁺_{0,n}`, which carries the
pseudoscalar to `± e_N`. -/
theorem twoSidedIdeal_even_cases_of_mod_four_eq_zero (hn : n % 4 = 0) (hn0 : n ≠ 0)
    (I : TwoSidedIdeal (CliffordAlgebra.even (euclideanQuadraticForm n))) :
    I = ⊥ ∨ I = ⊤ ∨
      (∀ x, x ∈ I ↔ euclideanPseudoscalar n * (x : EuclideanCliffordAlgebra n) = x) ∨
      (∀ x, x ∈ I ↔ euclideanPseudoscalar n * (x : EuclideanCliffordAlgebra n) =
        -(x : EuclideanCliffordAlgebra n)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : m % 4 = 3 := by omega
  obtain ⟨c, hc, he⟩ := euclideanEvenEquiv_euclideanPseudoscalar (m := m) ⟨m / 4 * 2 + 1, by omega⟩
  obtain ⟨g, hg⟩ : ∃ g, g = euclideanEvenEquiv m := ⟨_, rfl⟩
  rw [← hg] at he
  have hJ : ∀ y, y ∈ I.comap g ↔ g y ∈ I := fun y => TwoSidedIdeal.mem_comap _
  have heig : ∀ (x : CliffordAlgebra.even (euclideanQuadraticForm (m + 1))) (ε : ℝ),
      euclideanPseudoscalar m * g.symm x = ε • g.symm x ↔
        (c • euclideanPseudoscalar (m + 1)) * (x : CliffordAlgebra _) =
          ε • (x : CliffordAlgebra _) := by
    intro x ε
    rw [← g.injective.eq_iff, map_mul, map_smul, g.apply_symm_apply, Subtype.ext_iff,
      Subalgebra.coe_mul, he, Subalgebra.coe_smul]
  have hmem : ∀ x, x ∈ I ↔ g.symm x ∈ I.comap g := fun x => by rw [hJ, g.apply_symm_apply]
  have hp : ∀ x, euclideanPseudoscalar m * g.symm x = g.symm x ↔
      (c • euclideanPseudoscalar (m + 1)) * (x : EuclideanCliffordAlgebra (m + 1)) = x :=
    fun x => by simpa only [one_smul] using heig x 1
  have hq : ∀ x, euclideanPseudoscalar m * g.symm x = -g.symm x ↔
      (c • euclideanPseudoscalar (m + 1)) * (x : EuclideanCliffordAlgebra (m + 1)) = -x :=
    fun x => by simpa only [neg_one_smul] using heig x (-1)
  have hbot : I.comap g = ⊥ → I = ⊥ := fun hb => eq_bot_iff.mpr fun x hx => by
    have := (hmem x).mp hx
    rw [hb, TwoSidedIdeal.mem_bot] at this
    rw [TwoSidedIdeal.mem_bot, ← g.apply_symm_apply x, this, map_zero]
  have htop : I.comap g = ⊤ → I = ⊤ := fun ht => (TwoSidedIdeal.one_mem_iff I).mp (by
    have := (hJ 1).mp (by rw [ht]; trivial)
    rwa [map_one] at this)
  rcases sq_eq_one_iff.mp hc with rfl | rfl
  · simp only [one_smul] at hp hq
    rcases twoSidedIdeal_cases_of_mod_four_eq_three hm (I.comap g) with hb | ht | hplus | hminus
    · exact Or.inl (hbot hb)
    · exact Or.inr (Or.inl (htop ht))
    · exact Or.inr (Or.inr (Or.inl fun x => by rw [hmem, hplus, hp]))
    · exact Or.inr (Or.inr (Or.inr fun x => by rw [hmem, hminus, hq]))
  · simp only [neg_one_smul, neg_mul, neg_eq_iff_eq_neg, neg_neg] at hp hq
    rcases twoSidedIdeal_cases_of_mod_four_eq_three hm (I.comap g) with hb | ht | hplus | hminus
    · exact Or.inl (hbot hb)
    · exact Or.inr (Or.inl (htop ht))
    · exact Or.inr (Or.inr (Or.inr fun x => by rw [hmem, hplus, hp]))
    · exact Or.inr (Or.inr (Or.inl fun x => by rw [hmem, hminus, hq]))

end EvenPseudoscalar

/-! ### `Cl_{0,n} ≅ Cl⁺_{0,n} × Cl⁺_{0,n}` for `n ≡ 3 (mod 4)` [DSS92, I.1.9.2 (2)₂] -/

section Split

open CliffordAlgebra

/-- `(a, b) ↦ (1 + e_N)/2 · a + (1 − e_N)/2 · b` on pairs of even elements. -/
noncomputable def euclideanSplitLinearMap (n : ℕ) :
    (CliffordAlgebra.even (euclideanQuadraticForm n) ×
      CliffordAlgebra.even (euclideanQuadraticForm n))
      →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  LinearMap.mulLeft ℝ ((1 / 2 : ℝ) • (1 + euclideanPseudoscalar n)) ∘ₗ
      (CliffordAlgebra.even (euclideanQuadraticForm n)).val.toLinearMap ∘ₗ LinearMap.fst ℝ _ _ +
    LinearMap.mulLeft ℝ ((1 / 2 : ℝ) • (1 - euclideanPseudoscalar n)) ∘ₗ
      (CliffordAlgebra.even (euclideanQuadraticForm n)).val.toLinearMap ∘ₗ LinearMap.snd ℝ _ _

theorem euclideanSplitLinearMap_apply
    (x : CliffordAlgebra.even (euclideanQuadraticForm n) ×
      CliffordAlgebra.even (euclideanQuadraticForm n)) :
    euclideanSplitLinearMap n x =
      (1 / 2 : ℝ) • (1 + euclideanPseudoscalar n) * x.1 +
        (1 / 2 : ℝ) • (1 - euclideanPseudoscalar n) * x.2 := rfl

/-- For `n ≡ 3 (mod 4)` the map `(a, b) ↦ p₊ a + p₋ b` is multiplicative, `p± = (1 ± e_N)/2`
being central orthogonal idempotents summing to `1`. -/
noncomputable def euclideanSplitHom (hn : n % 4 = 3) :
    (CliffordAlgebra.even (euclideanQuadraticForm n) ×
      CliffordAlgebra.even (euclideanQuadraticForm n))
      →ₐ[ℝ] EuclideanCliffordAlgebra n :=
  AlgHom.ofLinearMap (euclideanSplitLinearMap n)
    (by
      obtain ⟨-, -, -, -, -, -, h1⟩ := centralIdempotents_of_mod_four_eq_three hn
      rw [euclideanSplitLinearMap_apply]
      simpa using h1)
    (by
      obtain ⟨hu, hv, huu, hvv, huv, hvu, -⟩ := centralIdempotents_of_mod_four_eq_three hn
      intro x y
      have key : ∀ c d a b : EuclideanCliffordAlgebra n,
          d ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra n) →
            c * a * (d * b) = c * d * (a * b) :=
        fun c d a b hd => by
          rw [mul_assoc, ← mul_assoc a, Subalgebra.mem_center_iff.mp hd a]
          simp only [mul_assoc]
      simp only [euclideanSplitLinearMap_apply, Prod.fst_mul, Prod.snd_mul, Subalgebra.coe_mul,
        add_mul, mul_add, key _ _ _ _ hu, key _ _ _ _ hv, huu, hvv, huv, hvu, zero_mul, add_zero,
        zero_add])

/-- **`Cl_{0,n} ≅ Cl⁺_{0,n} × Cl⁺_{0,n}` for `n ≡ 3 (mod 4)`** [DSS92, I.1.9.2 (2)₂, p. 68]:
`Cl_{0,n}` is the direct sum of its two simple ideals `p± Cl_{0,n}`, each a copy of `Cl⁺_{0,n}`.
Injective: `p₊ (p₊ a + p₋ b) = (a + e_N a)/2`, and `a` even, `e_N a` odd, force `a = 0`;
bijective by dimension, `2 · 2^{n−1} = 2^n`. -/
noncomputable def euclideanSplitEquiv (hn : n % 4 = 3) :
    (CliffordAlgebra.even (euclideanQuadraticForm n) ×
      CliffordAlgebra.even (euclideanQuadraticForm n))
      ≃ₐ[ℝ] EuclideanCliffordAlgebra n :=
  AlgEquiv.ofBijective (euclideanSplitHom hn) (by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : FiniteDimensional ℝ (EuclideanCliffordAlgebra (m + 1)) :=
      Module.Finite.of_basis (euclideanCliffordBasis (m + 1))
    have hinj : Function.Injective (euclideanSplitLinearMap (m + 1)) := by
      obtain ⟨-, -, huu, hvv, huv, hvu, -⟩ := centralIdempotents_of_mod_four_eq_three hn
      have he1 : euclideanPseudoscalar (m + 1) ∈ evenOdd (euclideanQuadraticForm (m + 1)) 1 := by
        have h := euclideanPseudoscalar_mem_evenOdd (n := m + 1)
        rwa [(ZMod.natCast_eq_one_iff_odd).mpr ⟨m / 4 * 2 + 1, by omega⟩] at h
      have hzero : ∀ (a : CliffordAlgebra (euclideanQuadraticForm (m + 1))) (s : ℝ),
          a ∈ evenOdd (euclideanQuadraticForm (m + 1)) 0 →
            a + s • (euclideanPseudoscalar (m + 1) * a) = 0 → a = 0 := by
        intro a s ha h
        have h1 : a ∈ evenOdd (euclideanQuadraticForm (m + 1)) 1 := by
          rw [eq_neg_of_add_eq_zero_left h]
          exact Submodule.neg_mem _
            (Submodule.smul_mem _ _ (by simpa using SetLike.mul_mem_graded he1 ha))
        exact Submodule.disjoint_def.mp (evenOdd_isCompl _).disjoint _ ha h1
      have hev : ∀ a : CliffordAlgebra.even (euclideanQuadraticForm (m + 1)),
          (a : CliffordAlgebra _) ∈ evenOdd (euclideanQuadraticForm (m + 1)) 0 := fun a => by
        have := a.2
        rwa [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule,
          SetLike.mem_coe] at this
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hx
      rw [euclideanSplitLinearMap_apply] at hx
      have ha :
          (1 / 2 : ℝ) • (1 + euclideanPseudoscalar (m + 1)) * (a : CliffordAlgebra _) = 0 := by
        have := congrArg (fun z => (1 / 2 : ℝ) • (1 + euclideanPseudoscalar (m + 1)) * z) hx
        simpa only [mul_add, ← mul_assoc, huu, huv, zero_mul, add_zero, mul_zero] using this
      have hb :
          (1 / 2 : ℝ) • (1 - euclideanPseudoscalar (m + 1)) * (b : CliffordAlgebra _) = 0 := by
        have := congrArg (fun z => (1 / 2 : ℝ) • (1 - euclideanPseudoscalar (m + 1)) * z) hx
        simpa only [mul_add, ← mul_assoc, hvv, hvu, zero_mul, zero_add, mul_zero] using this
      rw [smul_mul_assoc, add_mul, one_mul] at ha
      rw [smul_mul_assoc, sub_mul, one_mul] at hb
      have ha0 := hzero a 1 (hev a) (by
        rw [one_smul]
        exact (smul_eq_zero.mp ha).resolve_left (by norm_num))
      have hb0 := hzero b (-1) (hev b) (by
        rw [neg_one_smul, ← sub_eq_add_neg]
        exact (smul_eq_zero.mp hb).resolve_left (by norm_num))
      exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)
    change Function.Injective (euclideanSplitLinearMap (m + 1)) ∧
      Function.Surjective (euclideanSplitLinearMap (m + 1))
    refine ⟨hinj, ?_⟩
    rw [← LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact hinj
    · rw [Module.finrank_prod, finrank_even_euclideanQuadraticForm,
        finrank_euclideanCliffordAlgebra, pow_succ]
      ring)

theorem euclideanSplitEquiv_apply (hn : n % 4 = 3)
    (x : CliffordAlgebra.even (euclideanQuadraticForm n) ×
      CliffordAlgebra.even (euclideanQuadraticForm n)) :
    euclideanSplitEquiv hn x =
      (1 / 2 : ℝ) • (1 + euclideanPseudoscalar n) * x.1 +
        (1 / 2 : ℝ) • (1 - euclideanPseudoscalar n) * x.2 := rfl

end Split

end CliffordAnalysis
