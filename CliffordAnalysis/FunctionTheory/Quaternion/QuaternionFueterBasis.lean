/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionFueterMonogenic
public import ClassicalAnalysis.Calculus.IteratedFDerivSymmetric

/-!
# The basic polynomials form a basis

[Bra76a, Lemmas 7.2–7.3 and Theorem 7.2, pp. 17–18]: the basic polynomials `(x₀ᵐ/m!) P_{l₁…l_{n−m}}`,
`m < k` and `(l₁, …, l_{n−m})` a combination with repetition of `{1, 2, 3}`, generate the homogeneous
left-`(k)`-monogenic polynomials of degree `n` as a right `ℍ`-module (`exists_eq_sum_basic`) and are
right-`ℍ`-free (`eq_zero_of_sum_basic_eq_zero`); so they are a basis
(`exists_eq_sum_basic_unique`). A combination is a monotone sequence `r : Fin (n − m) → Fin 3`, and
`(n−m)!P_r` is `fueterSym r`.

## The argument

Generation: Fueter's formula for `Dᵏ` ([Bra76a, Theorem 6.1]) has coefficients
`∂_s DᵐQ`, symmetric in `s` (`quaternionPartialWord_comp_perm`); a symmetric sum over sequences is a
sum of the symmetrized products, and grouping the sequences by their sorted form
(`Tuple.sort`) leaves one term per combination. Freedom: applying `Dʲ` keeps the terms with
`m ≥ j`, shifted, and on `x₀ = 0` only `m = j` survives, where `(n−j)!P_r = (n−j)! x_{r₁} ⋯ x_{r_{n−j}}`; the
monomials of distinct combinations are independent.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "ℍ" => Quaternion ℝ

/-! ## Symmetry of the iterated partials -/

/-- `∂_s Q(x) = DᵈQ(x)(e_{s₁}, …, e_{s_d})` for smooth `Q`. -/
theorem quaternionPartialWord_eq_iteratedFDeriv {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q) :
    ∀ {d : ℕ} (s : Fin d → Fin 4) (x : EuclideanPoint 4),
      quaternionPartialWord s Q x = iteratedFDeriv ℝ d Q x (fun i => standardBasisVector (s i))
  | 0, s, x => by simp [quaternionPartialWord]
  | d + 1, s, x => by
    change quaternionPartialWord (Fin.tail s) (quaternionPartial (s 0) Q) x = _
    rw [quaternionPartialWord_eq_iteratedFDeriv (contDiff_quaternionPartial hQ _) (Fin.tail s) x]
    change iteratedFDeriv ℝ d (fun y => fderiv ℝ Q y (standardBasisVector (s 0))) x _ = _
    rw [iteratedFDeriv_fderiv_apply_const hQ d x]
    congr 1
    rw [← Fin.cons_self_tail (fun i => standardBasisVector (s i) : Fin (d + 1) → EuclideanPoint 4)]
    rfl

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_eq_iteratedFDeriv := quaternionPartialWord_eq_iteratedFDeriv

/-- **The iterated partials are symmetric.** -/
theorem quaternionPartialWord_comp_perm {Q : EuclideanPoint 4 → ℍ} (hQ : ContDiff ℝ ∞ Q) {d : ℕ}
    (s : Fin d → Fin 4) (σ : Equiv.Perm (Fin d)) (x : EuclideanPoint 4) :
    quaternionPartialWord (s ∘ σ) Q x = quaternionPartialWord s Q x := by
  rw [quaternionPartialWord_eq_iteratedFDeriv hQ, quaternionPartialWord_eq_iteratedFDeriv hQ]
  exact iteratedFDeriv_comp_perm_of_contDiff hQ x σ (fun i => standardBasisVector (s i))

@[deprecated (since := "2026-11-18")]
alias quaternionIterPartial_comp_perm := quaternionPartialWord_comp_perm

/-- `n!P_s` does not depend on the order of `s`. -/
theorem fueterSym_comp_perm {d : ℕ} (s : Fin d → Fin 3) (σ : Equiv.Perm (Fin d))
    (x : EuclideanPoint 4) : fueterSym (s ∘ σ) x = fueterSym s x := by
  simp only [fueterSym]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => rfl

/-! ## Regrouping symmetric sums -/

/-- A sum over sequences of `z_s c(s)`, `c` symmetric, is `(1/d!)∑_s n!P_s c(s)`. -/
theorem sum_fueterProduct_mul_eq {d : ℕ} {c : (Fin d → Fin 3) → ℍ}
    (hc : ∀ s (σ : Equiv.Perm (Fin d)), c (s ∘ σ) = c s) (x : EuclideanPoint 4) :
    ∑ s, fueterProduct s x * c s = (d.factorial : ℝ)⁻¹ • ∑ s, fueterSym s x * c s := by
  have h : ∑ s, fueterSym s x * c s = (d.factorial : ℝ) • ∑ s, fueterProduct s x * c s := by
    simp only [fueterSym, Finset.sum_mul]
    rw [Finset.sum_comm]
    have : ∀ σ : Equiv.Perm (Fin d), ∑ s, fueterProduct (s ∘ σ) x * c s =
        ∑ s, fueterProduct s x * c s := fun σ => by
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl _)).symm _ _ fun s => ?_
      simp only [Equiv.arrowCongr_symm, Equiv.refl_symm]
      rw [show ((σ.symm.arrowCongr (Equiv.refl (Fin 3))) s) = s ∘ σ from
        funext fun i => by simp [Equiv.arrowCongr_apply], hc]
    rw [Finset.sum_congr rfl fun σ _ => this σ, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [h, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- **Grouping by the sorted form**: a symmetric function summed over sequences is a sum over the
monotone ones, weighted by the number of their rearrangements. -/
theorem sum_eq_sum_monotone {d : ℕ} {M : Type*} [AddCommMonoid M] {G : (Fin d → Fin 3) → M}
    (hG : ∀ s (σ : Equiv.Perm (Fin d)), G (s ∘ σ) = G s) :
    ∑ s, G s = ∑ r ∈ univ.filter (fun r : Fin d → Fin 3 => Monotone r),
      (univ.filter fun s : Fin d → Fin 3 => s ∘ Tuple.sort s = r).card • G r := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s : Fin d → Fin 3 => s ∘ Tuple.sort s)
    (t := univ.filter fun r : Fin d → Fin 3 => Monotone r)
    (fun s _ => Finset.mem_filter.2 ⟨mem_univ _, Tuple.monotone_sort s⟩)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_const]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [← (Finset.mem_filter.1 hs).2, hG]

/-! ## Generation -/

/-- **[Bra76a, Lemma 7.2, p. 17]**: a smooth `Q`, homogeneous of degree `n`, with `DᵏQ = 0`,
`k ≤ n + 1`, is `∑_{m<k} ∑_{r} (x₀ᵐ/m!) (n−m)!P_r(x) a_{m,r}` over the combinations `r`. -/
theorem exists_eq_sum_basic {n k : ℕ} (hk : k ≤ n + 1) {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q)
    (hD : ∀ x, (quaternionDirac^[k] Q) x = 0) :
    ∃ a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ, ∀ x, Q x =
      ∑ m ∈ Finset.range k, ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        axisPower m (x 0) • (fueterSym r x * a m r) := by
  classical
  set C : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ := fun m s =>
    quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] Q) 0
  have hconst : ∀ m (s : Fin (n - m) → Fin 3) x,
      quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] Q) x = C m s := fun m s x =>
    quaternionPartialWord_eq_const (contDiff_quaternionDirac_iterate hQ m)
      (quaternionHomogeneous_quaternionDirac_iterate hQ hh m) _ x
  have hsym : ∀ m (s : Fin (n - m) → Fin 3) (σ : Equiv.Perm (Fin (n - m))), C m (s ∘ σ) = C m s :=
    fun m s σ => quaternionPartialWord_comp_perm (contDiff_quaternionDirac_iterate hQ m)
      (Fin.succ ∘ s) σ 0
  set N : (m : ℕ) → (Fin (n - m) → Fin 3) → ℝ := fun m r =>
    ((univ.filter fun s : Fin (n - m) → Fin 3 => s ∘ Tuple.sort s = r).card : ℝ)
  refine ⟨fun m r => ((((n - m).factorial : ℝ)⁻¹ * ((n - m).factorial : ℝ)⁻¹) * N m r) • C m r,
    fun x => ?_⟩
  rw [eq_sum_fueterProduct_quaternionDirac_iterate hk hQ hh hD x]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h1 : ∑ s : Fin (n - m) → Fin 3, (axisPower m (x 0) * ((n - m).factorial : ℝ)⁻¹) •
      (fueterProduct s x * quaternionPartialWord (Fin.succ ∘ s) (quaternionDirac^[m] Q) x) =
      (axisPower m (x 0) * ((n - m).factorial : ℝ)⁻¹) • ∑ s, fueterProduct s x * C m s := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [hconst]
  rw [h1, sum_fueterProduct_mul_eq (hsym m) x,
    sum_eq_sum_monotone (G := fun s => fueterSym s x * C m s)
      (fun s σ => by simp only [fueterSym_comp_perm, hsym])]
  simp only [Finset.smul_sum, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  ring

/-! ## Freedom -/

/-- Monotone sequences with the same number of each letter are equal. -/
theorem eq_of_monotone_of_card_filter {d : ℕ} {r t : Fin d → Fin 3} (hr : Monotone r)
    (ht : Monotone t)
    (h : ∀ l, (univ.filter fun i => r i = l).card = (univ.filter fun i => t i = l).card) :
    r = t := by
  classical
  have hm : (List.ofFn r : Multiset (Fin 3)) = (List.ofFn t : Multiset (Fin 3)) := by
    rw [← Fin.univ_val_map, ← Fin.univ_val_map]
    ext l
    rw [Multiset.count_map, Multiset.count_map]
    have h1 := h l
    simp only [Finset.card_def, Finset.filter_val] at h1
    convert h1 using 2 <;> exact Multiset.filter_congr fun i _ => eq_comm
  have hp := Multiset.coe_eq_coe.1 hm
  exact List.ofFn_injective (hp.eq_of_sortedLE (List.sortedLE_ofFn_iff.2 hr)
    (List.sortedLE_ofFn_iff.2 ht))

/-- **The monomials of distinct combinations are independent**: if
`∑_{r monotone} y_{r₁} ⋯ y_{r_d} b_r = 0` for all `y ∈ ℝ³`, every `b_r = 0`. -/
theorem eq_zero_of_sum_prod_smul_eq_zero {d : ℕ} {b : (Fin d → Fin 3) → ℍ}
    (h : ∀ y : Fin 3 → ℝ, ∑ r ∈ univ.filter (fun r : Fin d → Fin 3 => Monotone r),
      (∏ i, y (r i)) • b r = 0)
    {r₀ : Fin d → Fin 3} (hr₀ : Monotone r₀) : b r₀ = 0 := by
  classical
  set M := univ.filter fun r : Fin d → Fin 3 => Monotone r
  set e : (Fin d → Fin 3) → Fin 3 →₀ ℕ := fun r => ∑ i, Finsupp.single (r i) 1
  have he : ∀ r l, e r l = (univ.filter fun i => r i = l).card := fun r l => by
    simp only [e, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [Finset.card_filter]
  have hX : ∀ r : Fin d → Fin 3, (∏ i, MvPolynomial.X (r i) : MvPolynomial (Fin 3) ℝ) =
      MvPolynomial.monomial (e r) 1 := fun r => by
    rw [MvPolynomial.monomial_sum_one]; rfl
  apply quaternionTuple.injective
  funext c
  set p : MvPolynomial (Fin 3) ℝ := ∑ r ∈ M, MvPolynomial.C (quaternionTuple (b r) c) *
    ∏ i, MvPolynomial.X (r i)
  have hp : p = 0 := MvPolynomial.funext fun y => by
    have := congrArg (fun q => quaternionTuple q c) (h y)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_zero,
      Pi.zero_apply] at this
    simp only [p, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_prod, map_zero]
    exact (Finset.sum_congr rfl fun r _ => mul_comm _ _).trans this
  have hc := congrArg (fun q : MvPolynomial (Fin 3) ℝ => q.coeff (e r₀)) hp
  simp only [p, MvPolynomial.coeff_sum, hX, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero, mul_ite, mul_one, mul_zero] at hc
  rw [Finset.sum_eq_single r₀ (fun r hr hne => ite_eq_right_iff.2 fun heq => absurd
    (eq_of_monotone_of_card_filter (Finset.mem_filter.1 hr).2 hr₀ fun l => by
      rw [← he, ← he, heq]) hne) (fun h => absurd (Finset.mem_filter.2 ⟨mem_univ _, hr₀⟩) h)] at hc
  simpa using hc

/-- On `x₀ = 0`, `n!P_r = n! x_{r₁} ⋯ x_{r_d}`. -/
theorem fueterSym_cons_zero {d : ℕ} (r : Fin d → Fin 3) (y : Fin 3 → ℝ) :
    fueterSym r (Fin.cons 0 y : EuclideanPoint 4) =
      (d.factorial : ℝ) • (((∏ i, y (r i) : ℝ)) : ℍ) := by
  have hz : ∀ l, quaternionZ l (Fin.cons 0 y : EuclideanPoint 4) = ((y l : ℝ) : ℍ) := fun l => by
    simp [quaternionZ]
  have hσ : ∀ σ : Equiv.Perm (Fin d), fueterProduct (r ∘ σ) (Fin.cons 0 y : EuclideanPoint 4) =
      (((∏ i, y (r i) : ℝ)) : ℍ) := fun σ => by
    simp only [fueterProduct, Function.comp_apply, hz]
    change (List.ofFn ((algebraMap ℝ ℍ) ∘ fun i => y (r (σ i)))).prod =
      algebraMap ℝ ℍ (∏ i, y (r i))
    rw [← List.map_ofFn, ← map_list_prod, List.prod_ofFn, Equiv.prod_comp σ (fun i => y (r i))]
  rw [fueterSym, Finset.sum_congr rfl fun σ _ => hσ σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]

/-- **[Bra76a, Lemma 7.3, p. 18]**: the basic polynomials are right-`ℍ`-free: if
`∑_{m<k} ∑_r (x₀ᵐ/m!) (n−m)!P_r(x) a_{m,r} = 0` for all `x`, every `a_{m,r}` with `r` a combination is
`0`. -/
theorem eq_zero_of_sum_basic_eq_zero {n k : ℕ} (a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ)
    (h : ∀ x, ∑ m ∈ Finset.range k, ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
      axisPower m (x 0) • (fueterSym r x * a m r) = 0) :
    ∀ m < k, ∀ r : Fin (n - m) → Fin 3, Monotone r → a m r = 0 := by
  classical
  intro j hj r₀ hr₀
  set F : EuclideanPoint 4 → ℍ := fun x => ∑ m ∈ Finset.range k,
    ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
      axisPower m (x 0) • (fueterSym r x * a m r)
  have hP : ∀ m (r : Fin (n - m) → Fin 3), ContDiff ℝ ∞ fun y => fueterSym r y * a m r :=
    fun m r => (contDiff_fueterSym r).mul contDiff_const
  have hPD : ∀ m (r : Fin (n - m) → Fin 3) y, quaternionDirac (fun y => fueterSym r y * a m r) y = 0 :=
    fun m r y => by
      rw [quaternionDirac_mul_const (((contDiff_fueterSym r).differentiable (by simp)) y),
        quaternionDirac_fueterSym, zero_mul]
  have hT : ∀ m (r : Fin (n - m) → Fin 3),
      ContDiff ℝ ∞ fun x => axisPower m (x 0) • (fueterSym r x * a m r) := fun m r =>
    contDiff_axisPower_smul m (hP m r)
  -- `Dʲ F` term by term
  have hterm : ∀ m (r : Fin (n - m) → Fin 3) x,
      (quaternionDirac^[j] fun x => axisPower m (x 0) • (fueterSym r x * a m r)) x =
        if j ≤ m then axisPower (m - j) (x 0) • (fueterSym r x * a m r) else 0 := by
    intro m r x
    split_ifs with hjm
    · rw [quaternionDirac_iterate_axisPower_smul (hP m r) (hPD m r) hjm]
    · have := quaternionDirac_iterate_basic_eq_zero (not_le.1 hjm) r (a m r) 0
      simp only [Pi.zero_apply, sub_zero] at this
      rw [this]; rfl
  have hDF : ∀ x, (quaternionDirac^[j] F) x = ∑ m ∈ Finset.range k,
      ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        if j ≤ m then axisPower (m - j) (x 0) • (fueterSym r x * a m r) else 0 := by
    intro x
    rw [quaternionDirac_iterate_finset_sum isOpen_univ (fun m _ => (ContDiff.sum fun r _ =>
      hT m r).contDiffOn) j (mem_univ x)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [quaternionDirac_iterate_finset_sum isOpen_univ (fun r _ => (hT m r).contDiffOn) j
      (mem_univ x)]
    exact Finset.sum_congr rfl fun r _ => hterm m r x
  have hF0 : F = fun _ => 0 := funext h
  -- on `x₀ = 0` only `m = j` survives
  have hy : ∀ y : Fin 3 → ℝ, ∑ r ∈ univ.filter (fun r : Fin (n - j) → Fin 3 => Monotone r),
      (∏ i, y (r i)) • a j r = 0 := by
    intro y
    have h1 := hDF (Fin.cons 0 y)
    rw [hF0, quaternionDirac_iterate_zero] at h1
    rw [Finset.sum_eq_single j] at h1
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, axisPower_zero,
        fueterSym_cons_zero, smul_mul_assoc, Quaternion.coe_mul_eq_smul, smul_smul] at h1
      have hfac : ((n - j).factorial : ℝ) ≠ 0 := by positivity
      have h2 := congrArg (fun q => ((n - j).factorial : ℝ)⁻¹ • q) h1.symm
      simp only [Finset.smul_sum, smul_smul, smul_zero] at h2
      rw [h2.symm]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      field_simp
    · intro m _ hmj
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hjm
      · have : m - j ≠ 0 := by omega
        simp [axisPower, this]
      · rfl
    · intro hj'; exact absurd (Finset.mem_range.2 hj) hj'
  exact eq_zero_of_sum_prod_smul_eq_zero hy hr₀

/-- **[Bra76a, Theorem 7.2, p. 18]**: the basic polynomials are a basis of the right `ℍ`-space of
homogeneous left-`(k)`-monogenic polynomials of degree `n`: every such `Q` is a combination of them,
with coefficients unique on the combinations. -/
theorem exists_eq_sum_basic_unique {n k : ℕ} (hk : k ≤ n + 1) {Q : EuclideanPoint 4 → ℍ}
    (hQ : ContDiff ℝ ∞ Q) (hh : QuaternionHomogeneous n Q)
    (hD : ∀ x, (quaternionDirac^[k] Q) x = 0) :
    (∃ a : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ, ∀ x, Q x =
      ∑ m ∈ Finset.range k, ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        axisPower m (x 0) • (fueterSym r x * a m r)) ∧
    ∀ a b : (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ,
      (∀ x, Q x = ∑ m ∈ Finset.range k, ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        axisPower m (x 0) • (fueterSym r x * a m r)) →
      (∀ x, Q x = ∑ m ∈ Finset.range k, ∑ r ∈ univ.filter (fun r : Fin (n - m) → Fin 3 => Monotone r),
        axisPower m (x 0) • (fueterSym r x * b m r)) →
      ∀ m < k, ∀ r : Fin (n - m) → Fin 3, Monotone r → a m r = b m r := by
  refine ⟨exists_eq_sum_basic hk hQ hh hD, fun a b ha hb m hm r hr => ?_⟩
  have h0 := eq_zero_of_sum_basic_eq_zero (fun m r => a m r - b m r) (fun x => by
    simp only [mul_sub, smul_sub, Finset.sum_sub_distrib]
    rw [← ha x, ← hb x, sub_self]) m hm r hr
  exact sub_eq_zero.1 h0

end CliffordAnalysis
