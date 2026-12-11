/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.Hartogs

/-!
# `(0, q)`-forms on `ℂⁿ` and the operator `∂̄`

Stage S2b of the `∂̄`-problem (plan item 82), its first part. Following the convention of the
design note (`dbar-design.md` §3), a `(0, q)`-form `f = ∑_K f_K dz̄_K` on `ℂⁿ = Fin n → ℂ` is the
family of its coefficients `f_K`, indexed by the subsets `K ⊆ {0, …, n − 1}`, all degrees at once
(the degree of `f_K dz̄_K` is `#K`); `dz̄_K = dz̄_{k₁} ∧ ⋯ ∧ dz̄_{k_q}` for `K = {k₁ < ⋯ < k_q}`.
Then `dz̄ₖ ∧ dz̄_{K ∖ k} = ε(k, K) dz̄_K` with the Koszul sign `ε(k, K) = (−1)^{#{i ∈ K, i < k}}`, and

`(∂̄f)_K = ∑_{k ∈ K} ε(k, K) ∂̄ₖ f_{K ∖ k}`.

The `(p, q)`-forms are these componentwise in `p`, which is passive for `∂̄`.

The abstract calculus of `ClassicalAnalysis/DiracWeyl/HermitianComplexForms.lean` (the forms of
`FormCalculus` on `ℝ^{2n}` with complex coefficients, `∂̄ = ∑ⱼ ∂_{z̄ⱼ} dz̄ⱼ ∧`, the Kähler identities)
is the algebra of these operators; the analysis below needs the coefficients themselves, with their
supports and the one-variable Cauchy transform acting on them, so the forms are concrete here.

* `koszulSign`, `dbarForm` — the sign and `∂̄`;
* `koszulSign_mul_koszulSign_erase` — `ε(k, K) ε(l, K ∖ k) = −ε(l, K) ε(k, K ∖ l)` for `k ≠ l`;
* `dbarForm_dbarForm` — **`∂̄² = 0`** on forms of class `C²`, from that sign and
  `∂̄ₖ∂̄ₗ = ∂̄ₗ∂̄ₖ` (`partialDbar_partialDbar_comm`);
* `dbarForm_sub` (linearity), `dbarForm_congr` (locality), `contDiff_dbarForm` (smoothness).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Finset
open scoped ContDiff

namespace ClassicalAnalysis.SeveralComplex

variable {n : ℕ}

/-- **`(0, q)`-forms on `ℂⁿ`**, all degrees together: the coefficient `f_K` of `dz̄_K`, `K ⊆ Fin n`. -/
abbrev DbarForm (n : ℕ) := Finset (Fin n) → (Fin n → ℂ) → ℂ

/-- **The Koszul sign** `ε(k, K) = (−1)^{#{i ∈ K, i < k}}`: `dz̄ₖ ∧ dz̄_{K ∖ k} = ε(k, K) dz̄_K`. -/
def koszulSign (k : Fin n) (K : Finset (Fin n)) : ℂ := (-1) ^ (K.filter (· < k)).card

/-- **The operator `∂̄`** on `(0, q)`-forms: `(∂̄f)_K = ∑_{k ∈ K} ε(k, K) ∂̄ₖ f_{K ∖ k}`. -/
def dbarForm (f : DbarForm n) : DbarForm n := fun K z =>
  ∑ k ∈ K, koszulSign k K * partialDbar (f (K.erase k)) k z

theorem koszulSign_ne_zero (k : Fin n) (K : Finset (Fin n)) : koszulSign k K ≠ 0 :=
  pow_ne_zero _ (by norm_num)

theorem card_filter_erase (K : Finset (Fin n)) (p : Fin n → Prop) [DecidablePred p] (k : Fin n) :
    (K.filter p).card = ((K.erase k).filter p).card + if k ∈ K ∧ p k then 1 else 0 := by
  rw [Finset.filter_erase]
  split_ifs with h
  · rw [Finset.card_erase_add_one (Finset.mem_filter.2 h)]
  · rw [Finset.erase_eq_of_notMem (fun h' => h (Finset.mem_filter.1 h')), add_zero]

/-- `ε(k, K) ε(l, K ∖ k) = −ε(l, K) ε(k, K ∖ l)` for `k ≠ l`. -/
theorem koszulSign_mul_koszulSign_erase {k l : Fin n} (hkl : k ≠ l) {K : Finset (Fin n)}
    (hk : k ∈ K) (hl : l ∈ K) :
    koszulSign k K * koszulSign l (K.erase k) = -(koszulSign l K * koszulSign k (K.erase l)) := by
  simp only [koszulSign]
  rw [card_filter_erase K (· < k) l, card_filter_erase K (· < l) k]
  rcases lt_or_gt_of_ne hkl with h | h
  · have h' : ¬ l < k := not_lt.2 h.le
    simp only [hl, hk, h, h', and_true, and_false, ite_true, ite_false, add_zero]
    rw [pow_succ]
    ring
  · have h' : ¬ k < l := not_lt.2 h.le
    simp only [hl, hk, h, h', and_true, and_false, ite_true, ite_false, add_zero]
    rw [pow_succ]
    ring

theorem partialDbar_const_mul {f : (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : DifferentiableAt ℝ f z) (c : ℂ) (j : Fin n) :
    partialDbar (fun y => c * f y) j z = c * partialDbar f j z := by
  rw [partialDbar_mul (differentiableAt_const c) hf,
    partialDbar_eq_zero_of_eventuallyEq_const (c := c) (Eventually.of_forall fun _ => rfl)]
  ring

theorem partialDbar_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin n → ℂ) → ℂ} {z : Fin n → ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) (j : Fin n) :
    partialDbar (fun y => ∑ i ∈ s, f i y) j z = ∑ i ∈ s, partialDbar (f i) j z := by
  simp only [partialDbar, fderiv_fun_sum hf, sum_apply, Finset.mul_sum,
    Finset.sum_add_distrib, mul_add]

theorem contDiff_partialDbar_infty {f : (Fin n → ℂ) → ℂ} (hf : ContDiff ℝ ∞ f) (j : Fin n) :
    ContDiff ℝ ∞ (partialDbar f j) :=
  contDiff_infty.2 fun m => ContDiff.partialDbar (k := m) (hf.of_le (by exact_mod_cast le_top)) j

/-- `∂̄` of a smooth form is smooth. -/
theorem contDiff_dbarForm {f : DbarForm n} (hf : ∀ K, ContDiff ℝ ∞ (f K)) (K : Finset (Fin n)) :
    ContDiff ℝ ∞ (dbarForm f K) :=
  ContDiff.sum fun k _ => contDiff_const.mul (contDiff_partialDbar_infty (hf _) k)

/-- **`∂̄` is local**: forms equal near `z` have equal `∂̄` at `z`. -/
theorem dbarForm_congr {f g : DbarForm n} {z : Fin n → ℂ} (h : ∀ K, f K =ᶠ[𝓝 z] g K)
    (K : Finset (Fin n)) : dbarForm f K z = dbarForm g K z := by
  simp only [dbarForm, partialDbar_congr (h _)]

/-- `∂̄(f − g) = ∂̄f − ∂̄g` for differentiable coefficients. -/
theorem dbarForm_sub {f g : DbarForm n} {z : Fin n → ℂ} (hf : ∀ K, DifferentiableAt ℝ (f K) z)
    (hg : ∀ K, DifferentiableAt ℝ (g K) z) (K : Finset (Fin n)) :
    dbarForm (fun L y => f L y - g L y) K z = dbarForm f K z - dbarForm g K z := by
  simp only [dbarForm, partialDbar_sub (hf _) (hg _), mul_sub, Finset.sum_sub_distrib]

/-- `∂̄(f + g) = ∂̄f + ∂̄g` for differentiable coefficients. -/
theorem dbarForm_add {f g : DbarForm n} {z : Fin n → ℂ} (hf : ∀ K, DifferentiableAt ℝ (f K) z)
    (hg : ∀ K, DifferentiableAt ℝ (g K) z) (K : Finset (Fin n)) :
    dbarForm (fun L y => f L y + g L y) K z = dbarForm f K z + dbarForm g K z := by
  simp only [dbarForm, partialDbar_add (hf _) (hg _), mul_add, Finset.sum_add_distrib]

/-- A finite double sum of an antisymmetric family vanishes. -/
theorem sum_sum_eq_zero_of_antisymm {ι : Type*} (s : Finset ι) (b : ι → ι → ℂ)
    (h : ∀ i ∈ s, ∀ j ∈ s, b i j = -b j i) : ∑ i ∈ s, ∑ j ∈ s, b i j = 0 := by
  have h2 : ∑ i ∈ s, ∑ j ∈ s, b i j = -∑ i ∈ s, ∑ j ∈ s, b i j := by
    calc ∑ i ∈ s, ∑ j ∈ s, b i j = ∑ i ∈ s, ∑ j ∈ s, -b j i :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h i hi j hj
      _ = -∑ i ∈ s, ∑ j ∈ s, b i j := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_neg_distrib]
  have : (2 : ℂ) * ∑ i ∈ s, ∑ j ∈ s, b i j = 0 := by linear_combination h2
  simpa using this

/-- **`∂̄² = 0`** on forms of class `C²`. -/
theorem dbarForm_dbarForm {f : DbarForm n} (hf : ∀ K, ContDiff ℝ 2 (f K)) (K : Finset (Fin n))
    (z : Fin n → ℂ) : dbarForm (dbarForm f) K z = 0 := by
  have hd1 : ∀ L l, ContDiff ℝ 1 (partialDbar (f L) l) := fun L l =>
    ContDiff.partialDbar (k := 1) ((hf L).of_le (by norm_num)) l
  have hinner : ∀ k ∈ K, partialDbar (dbarForm f (K.erase k)) k z =
      ∑ l ∈ K.erase k, koszulSign l (K.erase k) *
        partialDbar (partialDbar (f ((K.erase k).erase l)) l) k z := fun k _ => by
    rw [show dbarForm f (K.erase k) = fun y => ∑ l ∈ K.erase k, koszulSign l (K.erase k) *
      partialDbar (f ((K.erase k).erase l)) l y from rfl,
      partialDbar_sum (f := fun l y => koszulSign l (K.erase k) *
        partialDbar (f ((K.erase k).erase l)) l y) _ (fun l _ => (differentiableAt_const _).mul
        ((hd1 _ l).differentiable one_ne_zero z))]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact partialDbar_const_mul ((hd1 _ l).differentiable one_ne_zero z) _ k
  set b : Fin n → Fin n → ℂ := fun k l => if k = l then 0 else
    koszulSign k K * koszulSign l (K.erase k) *
      partialDbar (partialDbar (f ((K.erase k).erase l)) l) k z
  have hb : ∀ k l, k ∈ K → l ∈ K → b k l = -b l k := fun k l hk hl => by
    by_cases hkl : k = l
    · simp [b, hkl]
    · simp only [b, hkl, Ne.symm hkl, ite_false]
      rw [Finset.erase_right_comm, partialDbar_partialDbar_comm (hf _).contDiffAt,
        koszulSign_mul_koszulSign_erase hkl hk hl]
      ring
  have hsum : dbarForm (dbarForm f) K z = ∑ k ∈ K, ∑ l ∈ K, b k l := by
    simp only [dbarForm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hinner k hk, Finset.mul_sum]
    rw [← Finset.sum_erase_add K _ hk]
    simp only [b, ↓reduceIte, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [(Finset.ne_of_mem_erase hl).symm, ↓reduceIte]
    ring
  rw [hsum]
  exact sum_sum_eq_zero_of_antisymm K b fun k hk l hl => hb k l hk hl

end ClassicalAnalysis.SeveralComplex
