/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.MetricCliffordForms
public import ClassicalAnalysis.Forms.ContractiblePoincare

/-!
# Clifford forms as differential forms

[BDeSS06f, §3.1]: the Clifford forms `F = ∑_A F_A dx^A` of `MetricCliffordForms.lean`, coefficient
families `Finset (Fin m) → ℝᵐ → Cl_{0,m}`, read as mathlib differential forms, continuous
alternating maps with values in the Clifford co-ordinates `EuclideanCliffordCoordinates m`:

* `dxFinsetAlt A` — **the basic form `dx^A = dx^{a₀} ∧ ⋯ ∧ dx^{a_{k−1}}`**, `a₀ < ⋯ < a_{k−1}`, as a
  `k`-form (`0` when `#A ≠ k`), the minor `ClassicalAnalysis.dxAlt` of the sorted enumeration;
* `cliffordFormAlt k F x = ∑_{#A = k} F_A(x) dx^A` — **the degree-`k` part of `F`** as a mathlib
  `k`-form, smooth as its coefficients (`contDiffOn_cliffordFormAlt`);
* `sum_dxFinsetAlt_removeNth` — the Laplace expansion
  `∑ᵢ (−1)ⁱ vᵢ(j) dx^A(v₀, …, v̂ᵢ, …, vₖ) = (dxʲ ∧ dx^A)(v)`, which is `0` for `j ∈ A` and
  `ε(j, A) dx^{A ∪ {j}}(v)` otherwise, `ε(j, A) = (−1)^{#{a ∈ A : a < j}}` (`wedgeSign`);
* `cliffordFormAlt_formExtDeriv` — **the two exterior derivatives agree**: the degree-`(k+1)` part
  of `formExtDeriv F` is mathlib's `extDeriv` of the degree-`k` part of `F`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Matrix ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## The basic forms `dx^A` -/

/-- **The basic `k`-form `dx^A = dx^{a₀} ∧ ⋯ ∧ dx^{a_{k−1}}`**, `a₀ < ⋯ < a_{k−1}`, `0` if
`#A ≠ k`. -/
def dxFinsetAlt {k : ℕ} (A : Finset (Fin m)) : EuclideanPoint m [⋀^Fin k]→L[ℝ] ℝ :=
  if h : A.card = k then ClassicalAnalysis.dxAlt (A.orderEmbOfFin h) else 0

theorem dxFinsetAlt_apply_of_card {k : ℕ} {A : Finset (Fin m)} (h : A.card = k)
    (v : Fin k → EuclideanPoint m) :
    dxFinsetAlt A v = (Matrix.of fun i l => v i (A.orderEmbOfFin h l)).det := by
  unfold dxFinsetAlt; rw [dite_eq_left_of_eq_true (eq_true h)]; rfl

theorem dxFinsetAlt_of_card_ne {k : ℕ} {A : Finset (Fin m)} (h : A.card ≠ k) :
    dxFinsetAlt (k := k) A = 0 := by
  unfold dxFinsetAlt; rw [dite_eq_right_of_eq_false (eq_false h)]

/-! ## The Laplace expansion -/

/-- In the sorted enumeration of `A`, `aₗ < j` exactly for `l < #{a ∈ A : a < j}`. -/
theorem orderEmbOfFin_lt_iff {k : ℕ} {A : Finset (Fin m)} (h : A.card = k) (j : Fin m)
    (l : Fin k) : A.orderEmbOfFin h l < j ↔ (l : ℕ) < (A.filter (· < j)).card := by
  set e := A.orderEmbOfFin h
  set S := univ.filter (fun l : Fin k => e l < j)
  have hS : S.card = (A.filter (· < j)).card := by
    rw [← card_image_of_injective S e.injective]
    congr 1
    ext b
    simp only [mem_image, mem_filter, mem_univ, true_and, S]
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact ⟨A.orderEmbOfFin_mem h l, hl⟩
    · rintro ⟨hb, hbj⟩
      obtain ⟨l, rfl⟩ : b ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hb
      exact ⟨l, hbj, rfl⟩
  rw [← hS]
  constructor
  · intro hl
    have hsub : Iic l ⊆ S := fun l' hl' => by
      simp only [mem_filter, mem_univ, true_and, S]
      exact lt_of_le_of_lt (e.monotone (mem_Iic.1 hl')) hl
    have := card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hl
    by_contra hn
    have hsub : S ⊆ Iio l := fun l' hl' => by
      simp only [mem_filter, mem_univ, true_and, S] at hl'
      rw [mem_Iio]
      by_contra h'
      exact hn (lt_of_le_of_lt (e.monotone (not_lt.1 h')) hl')
    have := card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

/-- `Fin.cons j e` after the cycle `(0 1 ⋯ p)`, read off case by case. -/
theorem cons_cycleRange_apply {k : ℕ} (j : Fin m) (e : Fin k → Fin m) (p : Fin (k + 1))
    (x : Fin (k + 1)) :
    (Fin.cons j e : Fin (k + 1) → Fin m) (Fin.cycleRange p x) =
      if h : (x : ℕ) < p then e ⟨x, by have := p.isLt; omega⟩
      else if h' : (x : ℕ) = p then j else e ⟨x - 1, by have := x.isLt; omega⟩ := by
  split_ifs with h1 h2
  · have hv : (Fin.cycleRange p x : ℕ) = x + 1 := Fin.coe_cycleRange_of_lt (Fin.lt_def.2 h1)
    have : Fin.cycleRange p x = Fin.succ ⟨x, by omega⟩ := Fin.ext (by simp [hv])
    rw [this, Fin.cons_succ]
  · have : x = p := Fin.ext h2
    rw [this, Fin.cycleRange_self, Fin.cons_zero]
  · have hgt : p < x := Fin.lt_def.2 (by omega)
    have : x = Fin.succ ⟨x - 1, by have := x.isLt; omega⟩ := Fin.ext (by simp; omega)
    rw [Fin.cycleRange_of_gt hgt]
    conv_lhs => rw [this]
    rw [Fin.cons_succ]

/-- **The Laplace expansion of the basic forms**:
`∑ᵢ (−1)ⁱ vᵢ(j) dx^A(v₀, …, v̂ᵢ, …, vₖ) = (dxʲ ∧ dx^A)(v)`, which is `0` for `j ∈ A` and
`ε(j, A) dx^{A ∪ {j}}(v)` for `j ∉ A`. -/
theorem sum_dxFinsetAlt_removeNth {k : ℕ} (A : Finset (Fin m)) (j : Fin m)
    (v : Fin (k + 1) → EuclideanPoint m) :
    ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * v i j * dxFinsetAlt (k := k) A (i.removeNth v) =
      if j ∈ A then 0 else wedgeSign j A * dxFinsetAlt (k := k + 1) (insert j A) v := by
  by_cases hA : A.card = k
  swap
  · have h0 : ∀ i : Fin (k + 1), dxFinsetAlt (k := k) A (i.removeNth v) = 0 := fun i => by
      rw [dxFinsetAlt_of_card_ne hA]; rfl
    simp only [h0, mul_zero, sum_const_zero]
    split_ifs with hj
    · rfl
    · rw [dxFinsetAlt_of_card_ne (k := k + 1) (by rw [card_insert_of_notMem hj]; omega)]
      simp
  set e := A.orderEmbOfFin hA
  set N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun i l => v i ((Fin.cons j e : Fin (k + 1) → Fin m) l)
  have hN : ∑ i : Fin (k + 1), (-1 : ℝ) ^ (i : ℕ) * v i j * dxFinsetAlt (k := k) A (i.removeNth v) =
      N.det := by
    rw [det_succ_column_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [dxFinsetAlt_apply_of_card hA]
    simp [N, Fin.removeNth, Matrix.submatrix, e]
  rw [hN]
  split_ifs with hj
  · obtain ⟨l, hl⟩ : j ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact hj
    exact det_zero_of_column_eq (i := 0) (j := l.succ) (Fin.succ_ne_zero l).symm
      fun r => by simp [N, hl]
  · have hcard : (A.filter (· < j)).card < k + 1 := by
      have := card_le_card (filter_subset (· < j) A)
      omega
    set p : Fin (k + 1) := ⟨(A.filter (· < j)).card, hcard⟩
    set g : Fin (k + 1) → Fin m := fun x => (Fin.cons j e : Fin (k + 1) → Fin m)
      (Fin.cycleRange p x)
    have hg : ∀ x, g x = if h : (x : ℕ) < p then e ⟨x, by have := p.isLt; omega⟩
        else if h' : (x : ℕ) = p then j else e ⟨x - 1, by have := x.isLt; omega⟩ := fun x =>
      cons_cycleRange_apply j e p x
    have hlt : ∀ l : Fin k, e l < j ↔ (l : ℕ) < p := fun l => orderEmbOfFin_lt_iff hA j l
    have hne : ∀ l : Fin k, e l ≠ j := fun l hl => hj (hl ▸ A.orderEmbOfFin_mem hA l)
    have hB : (insert j A).card = k + 1 := by rw [card_insert_of_notMem hj, hA]
    have hmem : ∀ x, g x ∈ insert j A := fun x => by
      rw [hg]
      split_ifs
      · exact mem_insert_of_mem (A.orderEmbOfFin_mem hA _)
      · exact mem_insert_self j A
      · exact mem_insert_of_mem (A.orderEmbOfFin_mem hA _)
    have hmono : StrictMono g := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      rw [hg, hg]
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs
      all_goals try first
        | omega
        | exact e.strictMono (Fin.mk_lt_mk.2 (by omega))
        | exact (hlt _).2 (by simp; omega)
      · have h1' := (hlt ⟨i, by omega⟩).not.2 (by simp; omega)
        exact lt_of_le_of_ne (not_lt.1 h1') (Ne.symm (hne _))
    have hgB : g = (insert j A).orderEmbOfFin hB := orderEmbOfFin_unique hB hmem hmono
    rw [dxFinsetAlt_apply_of_card hB, ← hgB]
    have hsub : (Matrix.of fun i l => v i (g l)) = N.submatrix id (Fin.cycleRange p) := by
      ext i l; simp [N, g]
    rw [hsub, det_permute', Fin.sign_cycleRange, wedgeSign]
    push_cast
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ## Clifford forms as mathlib forms -/

/-- `z ↦ f.smulRight z` as a continuous linear map. -/
def alternatingSmulRightCLM {k : ℕ} (f : EuclideanPoint m [⋀^Fin k]→L[ℝ] ℝ) :
    EuclideanCliffordCoordinates m →L[ℝ]
      (EuclideanPoint m [⋀^Fin k]→L[ℝ] EuclideanCliffordCoordinates m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => f.smulRight z
      map_add' := fun z w => by ext v; simp [mul_add]
      map_smul' := fun c z => by ext v; simp; ring }

theorem alternatingSmulRightCLM_apply {k : ℕ} (f : EuclideanPoint m [⋀^Fin k]→L[ℝ] ℝ)
    (z : EuclideanCliffordCoordinates m) : alternatingSmulRightCLM f z = f.smulRight z :=
  rfl

/-- **The degree-`k` part of a Clifford form as a mathlib `k`-form**,
`∑_{#A = k} F_A(x) dx^A`, in Clifford co-ordinates. -/
def cliffordFormAlt (k : ℕ) (F : CliffordForm m) (x : EuclideanPoint m) :
    EuclideanPoint m [⋀^Fin k]→L[ℝ] EuclideanCliffordCoordinates m :=
  ∑ A ∈ univ.filter (fun A : Finset (Fin m) => A.card = k), (dxFinsetAlt A).smulRight (𝔈 (F A x))

theorem cliffordFormAlt_apply (k : ℕ) (F : CliffordForm m) (x : EuclideanPoint m)
    (v : Fin k → EuclideanPoint m) :
    cliffordFormAlt k F x v =
      ∑ A ∈ univ.filter (fun A : Finset (Fin m) => A.card = k), dxFinsetAlt A v • 𝔈 (F A x) := by
  simp [cliffordFormAlt, ContinuousAlternatingMap.sum_apply]

theorem cliffordFormAlt_eq (k : ℕ) (F : CliffordForm m) :
    cliffordFormAlt k F = fun x => ∑ A ∈ univ.filter (fun A : Finset (Fin m) => A.card = k),
      alternatingSmulRightCLM (dxFinsetAlt A) (cliffordCoordinates (F A) x) :=
  rfl

/-- The degree-`k` part is as smooth as the coefficients of degree `k`. -/
theorem contDiffOn_cliffordFormAlt {k : ℕ} {F : CliffordForm m} {r : WithTop ℕ∞}
    {U : Set (EuclideanPoint m)}
    (hF : ∀ A : Finset (Fin m), A.card = k → ContDiffOn ℝ r (cliffordCoordinates (F A)) U) :
    ContDiffOn ℝ r (cliffordFormAlt k F) U := by
  rw [cliffordFormAlt_eq]
  exact ContDiffOn.sum fun A hA =>
    (alternatingSmulRightCLM (dxFinsetAlt A)).contDiff.comp_contDiffOn (hF A (mem_filter.1 hA).2)

theorem differentiableAt_cliffordFormAlt {k : ℕ} {F : CliffordForm m} {x : EuclideanPoint m}
    (hF : ∀ A : Finset (Fin m), A.card = k → DifferentiableAt ℝ (cliffordCoordinates (F A)) x) :
    DifferentiableAt ℝ (cliffordFormAlt k F) x := by
  rw [cliffordFormAlt_eq]
  exact DifferentiableAt.fun_sum fun A hA =>
    (alternatingSmulRightCLM (dxFinsetAlt A)).differentiableAt.comp x (hF A (mem_filter.1 hA).2)

/-- The derivative of a coefficient along `w`, through the partial derivatives. -/
theorem fderiv_cliffordCoordinates_apply {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (w : EuclideanPoint m) :
    fderiv ℝ (cliffordCoordinates f) x w = ∑ j, w j • 𝔈 (smoothPartial j f x) := by
  conv_lhs => rw [show w = ∑ j, w j • standardBasisVector j by
    ext i; simp [standardBasisVector, Pi.single_apply]]
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, ← cliffordCoordinates_smoothPartial_apply j f x hf, cliffordCoordinates_apply]

/-- **The exterior derivatives agree**: the degree-`(k+1)` part of `dF` (`formExtDeriv`) is
mathlib's `extDeriv` of the degree-`k` part of `F`, where the coefficients of degree `k` are
differentiable. -/
theorem cliffordFormAlt_formExtDeriv {k : ℕ} {F : CliffordForm m} {x : EuclideanPoint m}
    (hF : ∀ A : Finset (Fin m), A.card = k → DifferentiableAt ℝ (cliffordCoordinates (F A)) x) :
    cliffordFormAlt (k + 1) (formExtDeriv F) x = extDeriv (cliffordFormAlt k F) x := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [extDeriv_apply (differentiableAt_cliffordFormAlt hF)]
  set S := univ.filter (fun A : Finset (Fin m) => A.card = k)
  -- the common form: `∑ⱼ ∑_{#A = k} [j ∉ A] ε(j, A) dx^{A ∪ {j}}(v) ∂ⱼF_A(x)`
  set T : Fin m → Finset (Fin m) → EuclideanCliffordCoordinates m := fun j A =>
    (if j ∈ A then 0 else wedgeSign j A * dxFinsetAlt (k := k + 1) (insert j A) v) •
      𝔈 (smoothPartial j (F A) x)
  have hR : ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
      fderiv ℝ (fun y => cliffordFormAlt k F y (i.removeNth v)) x (v i) =
      ∑ j, ∑ A ∈ S, T j A := by
    have hder : ∀ i : Fin (k + 1),
        fderiv ℝ (fun y => cliffordFormAlt k F y (i.removeNth v)) x (v i) =
          ∑ A ∈ S, dxFinsetAlt A (i.removeNth v) • ∑ j, v i j • 𝔈 (smoothPartial j (F A) x) := by
      intro i
      have hfun : (fun y => cliffordFormAlt k F y (i.removeNth v)) =
          fun y => ∑ A ∈ S, dxFinsetAlt A (i.removeNth v) • cliffordCoordinates (F A) y := by
        funext y; rw [cliffordFormAlt_apply]; rfl
      have hd : HasFDerivAt
          (fun y => ∑ A ∈ S, dxFinsetAlt A (i.removeNth v) • cliffordCoordinates (F A) y)
          (∑ A ∈ S, dxFinsetAlt A (i.removeNth v) • fderiv ℝ (cliffordCoordinates (F A)) x) x :=
        HasFDerivAt.fun_sum fun A hA => by
          have := ((hF A (mem_filter.1 hA).2).hasFDerivAt).const_smul
            (dxFinsetAlt A (i.removeNth v))
          exact this
      rw [hfun, hd.fderiv, FunLike.coe_sum, Finset.sum_apply]
      refine sum_congr rfl fun A hA => ?_
      rw [FunLike.coe_smul, Pi.smul_apply,
        fderiv_cliffordCoordinates_apply (hF A (mem_filter.1 hA).2)]
    have key : ∀ A ∈ S, ∀ j, ∑ i : Fin (k + 1),
        (-1 : ℝ) ^ (i : ℕ) * (dxFinsetAlt A (i.removeNth v) * v i j) =
          if j ∈ A then 0 else wedgeSign j A * dxFinsetAlt (k := k + 1) (insert j A) v := by
      intro A _ j
      rw [← sum_dxFinsetAlt_removeNth]
      exact sum_congr rfl fun i _ => by ring
    simp only [hder, ← Int.cast_smul_eq_zsmul ℝ, smul_sum, smul_smul]
    push_cast
    rw [Finset.sum_comm]
    refine ((sum_congr rfl fun A _ => Finset.sum_comm).trans Finset.sum_comm).trans ?_
    refine sum_congr rfl fun j _ => sum_congr rfl fun A hA => ?_
    rw [← sum_smul, key A hA j]
  rw [cliffordFormAlt_apply, hR]
  have hL : ∀ C : Finset (Fin m), 𝔈 (formExtDeriv F C x) = ∑ j, if j ∈ C then
      wedgeSign j (C.erase j) • 𝔈 (smoothPartial j (F (C.erase j)) x) else 0 := by
    intro C
    rw [formExtDeriv_apply, map_sum]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  simp only [hL, smul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter_add_sum_filter_not S (fun A => j ∈ A),
    sum_eq_zero (s := S.filter (fun A => j ∈ A)) fun A hA => by simp [T, (mem_filter.1 hA).2],
    zero_add, ← sum_filter_add_sum_filter_not _ (fun C => j ∈ C),
    sum_eq_zero (s := (univ.filter fun C : Finset (Fin m) => C.card = k + 1).filter
      (fun C => ¬ j ∈ C)) fun C hC => by simp [(mem_filter.1 hC).2], add_zero]
  refine sum_nbij' (fun C => C.erase j) (fun A => insert j A) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    simp only [S, mem_filter, mem_univ, true_and] at hC ⊢
    exact ⟨by rw [card_erase_of_mem hC.2, hC.1]; rfl, notMem_erase j C⟩
  · intro A hA
    simp only [S, mem_filter, mem_univ, true_and] at hA ⊢
    exact ⟨by rw [card_insert_of_notMem hA.2, hA.1], mem_insert_self j A⟩
  · intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC
    exact insert_erase hC.2
  · intro A hA
    simp only [S, mem_filter, mem_univ, true_and] at hA
    exact erase_insert hA.2
  · intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC
    simp only [T, hC.2, ite_true, notMem_erase, ite_false, insert_erase hC.2, smul_smul]
    ring_nf

end CliffordAnalysis
