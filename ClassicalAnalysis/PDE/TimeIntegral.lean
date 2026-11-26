/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.WeightedPowerSeries

/-!
# Integration in time, the operators of the contraction, and the Cauchy data

For power series in the time variable `t = X none` and the space variables `xⱼ = X (some j)`,
`psIntT` integrates in `t` from `0`: the coefficient of `x^μ t^b` of `∫_t c` is
`c_{μ, b−1}/b`. It is a right inverse of `∂_t` and commutes with `∂_{xⱼ}`.

The Cauchy–Kowalevski problem `∂_t^k u = F(…, ∂_t^i ∂_x^α u, …)` (`i < k`, `i + |α| ≤ k`) with
data `∂_t^j u|_{t=0} = b_j` (`j < k`) is solved by `u = D + ∫_t^k w`, `D` the series of the data
(`ckDataSeries`, `psTaylorT`), and the unknown `w = ∂_t^k u`. The derivative `∂_t^i ∂_x^α` of
`∫_t^k w` is `ckOp k i α w`. On the monomial `x^μ t^b` it is the factor
`b! ∏ⱼ (μⱼ + αⱼ)! / ((b + K)! ∏ⱼ μⱼ!)`, `K = k − i`, times the coefficient `w_{μ+α, b}`
(`coeff_ckOp_add_single`). Against the weights `W(μ, b) = sᵃ ρᵇ / C(a + b, b)` this factor is at
most `ρ^K / s^{|α|}`: by the multinomial inequality `∏ⱼ (μⱼ + αⱼ)! · a! ≤ ∏ⱼ μⱼ! · (a + |α|)!`
(`prod_factorial_add_mul_factorial_sum_le`) the binomial coefficients absorb the factorials
(`abs_coeff_ckOp_mul_ckWeight_le`). So `ckOp k i α` is bounded on the weighted algebra with norm at
most `ρ^K / s^{|α|}` (`norm_ckOp_le`): small for small `ρ`, the contraction of the proof.

* `psIntT`, `coeff_psIntT`, `coeff_psIntT_iterate`, `pderiv_none_psIntT`, `pderiv_some_psIntT`.
* `psPdListLinear`, `psPdList_add`, `psPdList_sub`, `psPdList_smul`, `psPdList_sum`,
  `psPdList_append`, `psPdList_replicate`, `coeff_pderiv_iterate`.
* `ckSpaceList`, `ckList`, `ckSpaceList'` — the lists of directions of `∂_x^α`, `∂_t^i ∂_x^α`.
* `ckOp`, `ckOp_apply`, `coeff_ckOp_add_single`, `coeff_ckOp_of_lt` — the operators.
* `ckOp_mem`, `norm_ckOp_le` — **the key bound**; `coeff_zero_ckOp`, `ckOp_self`.
* `psLiftSpace`, `psSliceT0`, `psEval_psLiftSpace`, `psEval_of_time_zero` — series in space only.
* `ckDataSeries`, `PSConv.ckDataSeries`, `psTaylorT`, `psSliceT0_data`, `pderivT_data`,
  `coeff_zero_data` — the data.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Nat

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## Integration in time -/

/-- Integration in time from `0`: the coefficient of `m` of `∫_t c` is
`c_{m − e_t} / m_t` (zero for `m_t = 0`). -/
def psIntT : MvPowerSeries (Option (Fin n)) ℝ →ₗ[ℝ] MvPowerSeries (Option (Fin n)) ℝ where
  toFun c := fun m =>
    if m none = 0 then 0 else MvPowerSeries.coeff (m - Finsupp.single none 1) c / m none
  map_add' c d := MvPowerSeries.ext fun m => by
    change (if m none = 0 then 0 else MvPowerSeries.coeff _ (c + d) / _) =
      (if m none = 0 then 0 else MvPowerSeries.coeff _ c / _) +
        (if m none = 0 then 0 else MvPowerSeries.coeff _ d / _)
    split_ifs <;> simp [add_div]
  map_smul' a c := MvPowerSeries.ext fun m => by
    change (if m none = 0 then 0 else MvPowerSeries.coeff _ (a • c) / _) =
      a * (if m none = 0 then 0 else MvPowerSeries.coeff _ c / _)
    split_ifs <;> simp [mul_div_assoc]

/-- The coefficients of `∫_t c`. -/
theorem coeff_psIntT (c : MvPowerSeries (Option (Fin n)) ℝ) (m : Option (Fin n) →₀ ℕ) :
    MvPowerSeries.coeff m (psIntT c) =
      if m none = 0 then 0 else MvPowerSeries.coeff (m - Finsupp.single none 1) c / m none :=
  rfl

/-- The coefficients of `∫_t^k c`: `c_{m − k e_t} (m_t − k)! / m_t!` for `k ≤ m_t`, else `0`. -/
theorem coeff_psIntT_iterate (k : ℕ) (c : MvPowerSeries (Option (Fin n)) ℝ)
    (m : Option (Fin n) →₀ ℕ) :
    MvPowerSeries.coeff m (psIntT^[k] c) = if k ≤ m none then
      ((m none - k)! / (m none)! : ℝ) * MvPowerSeries.coeff (m - Finsupp.single none k) c
    else 0 := by
  induction k generalizing m with
  | zero => simp [div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) : ((_ ! : ℕ) : ℝ) ≠ 0)]
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_psIntT, ih]
    by_cases h0 : m none = 0
    · rw [ite_eq_left h0, ite_eq_right (by omega)]
    · obtain ⟨M, hM⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hM' : (m - Finsupp.single none 1 : Option (Fin n) →₀ ℕ) none = M := by simp [hM]
      have hsub : m - Finsupp.single none 1 - Finsupp.single none k =
          m - Finsupp.single none (k + 1) := by
        rw [tsub_tsub, ← Finsupp.single_add, add_comm]
      rw [ite_eq_right (by omega), hM', hsub]
      by_cases hk : k ≤ M
      · rw [ite_eq_left hk, ite_eq_left (by omega), hM, Nat.factorial_succ,
          show M + 1 - (k + 1) = M - k by omega]
        push_cast
        field_simp
      · rw [ite_eq_right hk, ite_eq_right (by omega), zero_div]

/-- `∂_t ∫_t c = c`. -/
theorem pderiv_none_psIntT (c : MvPowerSeries (Option (Fin n)) ℝ) :
    MvPowerSeries.pderiv none (psIntT c) = c := by
  refine MvPowerSeries.ext fun m => ?_
  rw [MvPowerSeries.coeff_pderiv, coeff_psIntT]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, add_tsub_cancel_right]
  rw [ite_eq_right (by omega)]
  push_cast
  field_simp

/-- `∂_{xⱼ} ∫_t c = ∫_t ∂_{xⱼ} c`. -/
theorem pderiv_some_psIntT (j : Fin n) (c : MvPowerSeries (Option (Fin n)) ℝ) :
    MvPowerSeries.pderiv (some j) (psIntT c) = psIntT (MvPowerSeries.pderiv (some j) c) := by
  refine MvPowerSeries.ext fun m => ?_
  rw [MvPowerSeries.coeff_pderiv, coeff_psIntT, coeff_psIntT, MvPowerSeries.coeff_pderiv]
  have h1 : (m + Finsupp.single (some j) 1 : Option (Fin n) →₀ ℕ) none = m none := by simp
  have h2 : (m - Finsupp.single none 1 : Option (Fin n) →₀ ℕ) (some j) = m (some j) := by simp
  have h3 : m + Finsupp.single (some j) 1 - Finsupp.single none 1 =
      m - Finsupp.single none 1 + Finsupp.single (some j) 1 := by
    ext x
    rcases x with _ | x <;> simp [Finsupp.single_apply]
  rw [h1, h2, h3]
  split_ifs <;> ring

/-! ## Iterated derivatives -/

variable {σ : Type*}

/-- `psPdList l` is additive. -/
theorem psPdList_add (l : List σ) (c d : MvPowerSeries σ ℝ) :
    psPdList l (c + d) = psPdList l c + psPdList l d := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [psPdList_cons, psPdList_cons, psPdList_cons, ih, map_add]

/-- `psPdList l` is homogeneous. -/
theorem psPdList_smul (l : List σ) (a : ℝ) (c : MvPowerSeries σ ℝ) :
    psPdList l (a • c) = a • psPdList l c := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [psPdList_cons, psPdList_cons, ih, Derivation.map_smul]

/-- `psPdList l` as a linear map. -/
def psPdListLinear (l : List σ) : MvPowerSeries σ ℝ →ₗ[ℝ] MvPowerSeries σ ℝ where
  toFun := psPdList l
  map_add' := psPdList_add l
  map_smul' := psPdList_smul l

/-- `psPdListLinear l c = psPdList l c`. -/
theorem psPdListLinear_apply (l : List σ) (c : MvPowerSeries σ ℝ) :
    psPdListLinear l c = psPdList l c := rfl

/-- `psPdList l` commutes with differences. -/
theorem psPdList_sub (l : List σ) (c d : MvPowerSeries σ ℝ) :
    psPdList l (c - d) = psPdList l c - psPdList l d :=
  map_sub (psPdListLinear l) c d

/-- `psPdList l` commutes with finite sums. -/
theorem psPdList_sum {ι : Type*} (l : List σ) (s : Finset ι) (f : ι → MvPowerSeries σ ℝ) :
    psPdList l (∑ i ∈ s, f i) = ∑ i ∈ s, psPdList l (f i) :=
  map_sum (psPdListLinear l) f s

/-- `psPdList (l₁ ++ l₂) c = psPdList l₁ (psPdList l₂ c)`. -/
theorem psPdList_append (l₁ l₂ : List σ) (c : MvPowerSeries σ ℝ) :
    psPdList (l₁ ++ l₂) c = psPdList l₁ (psPdList l₂ c) := by
  simp [psPdList, List.foldr_append]

/-- `psPdList (replicate k i) c = ∂ᵢ^k c`. -/
theorem psPdList_replicate (k : ℕ) (i : σ) (c : MvPowerSeries σ ℝ) :
    psPdList (List.replicate k i) c = (MvPowerSeries.pderiv i)^[k] c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, psPdList_cons, ih, Function.iterate_succ_apply']

/-- The coefficients of `∂ᵢ^j c`: `coeff m (∂ᵢ^j c) = (mᵢ + j)!/mᵢ! · c_{m + j eᵢ}`. -/
theorem coeff_pderiv_iterate (i : σ) (j : ℕ) (c : MvPowerSeries σ ℝ)
    (m : σ →₀ ℕ) :
    MvPowerSeries.coeff m ((MvPowerSeries.pderiv i)^[j] c) =
      ((m i + j)! / (m i)! : ℝ) * MvPowerSeries.coeff (m + Finsupp.single i j) c := by
  induction j generalizing m with
  | zero => simp [div_self (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _) : ((_ ! : ℕ) : ℝ) ≠ 0)]
  | succ j ih =>
    rw [Function.iterate_succ_apply', MvPowerSeries.coeff_pderiv, ih, add_assoc,
      ← Finsupp.single_add, add_comm 1 j]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    rw [show m i + 1 + j = m i + (j + 1) by ring, Nat.factorial_succ (m i)]
    push_cast
    field_simp

/-! ## The lists of directions -/

/-- The exponent of a concatenation is the sum of the exponents. -/
theorem listExponent_append (l₁ l₂ : List σ) :
    listExponent (l₁ ++ l₂) = listExponent l₁ + listExponent l₂ := by
  simp [listExponent]

/-- The exponent of `replicate k i` is `k eᵢ`. -/
theorem listExponent_replicate (k : ℕ) (i : σ) :
    listExponent (List.replicate k i) = Finsupp.single i k := by
  simp [listExponent]

/-- The exponent of `⋃ⱼ replicate (αⱼ) (f j)` is `∑ⱼ αⱼ e_{f j}`. -/
theorem listExponent_flatMap_replicate (α : Fin n → ℕ) (f : Fin n → σ) :
    listExponent ((List.finRange n).flatMap fun j => List.replicate (α j) (f j)) =
      ∑ j, Finsupp.single (f j) (α j) := by
  rw [Fin.sum_univ_def]
  induction (List.finRange n) with
  | nil => simp [listExponent]
  | cons a L ih => rw [List.flatMap_cons, listExponent_append, ih, listExponent_replicate]; simp

/-- The space directions of `∂_x^α`, as directions in space and time. -/
def ckSpaceList (α : Fin n → ℕ) : List (Option (Fin n)) :=
  (List.finRange n).flatMap fun j => List.replicate (α j) (some j)

/-- The directions of `∂_t^i ∂_x^α`, the time derivatives outermost. -/
def ckList (i : ℕ) (α : Fin n → ℕ) : List (Option (Fin n)) :=
  List.replicate i none ++ ckSpaceList α

/-- The directions of `∂_x^α` in space only. -/
def ckSpaceList' (α : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun j => List.replicate (α j) j

/-- `∂_x^0` has no directions. -/
@[simp] theorem ckSpaceList_zero : ckSpaceList (0 : Fin n → ℕ) = [] := by
  simp [ckSpaceList]

/-- `∂_t^i ∂_x^0 = ∂_t^i`. -/
theorem ckList_zero_right (i : ℕ) : ckList i (0 : Fin n → ℕ) = List.replicate i none := by
  simp [ckList]

/-- The exponent of `ckSpaceList α`. -/
theorem listExponent_ckSpaceList (α : Fin n → ℕ) :
    listExponent (ckSpaceList α) = ∑ j, Finsupp.single (some j) (α j) :=
  listExponent_flatMap_replicate α some

/-- The exponent of `ckSpaceList α` vanishes in time. -/
@[simp] theorem listExponent_ckSpaceList_none (α : Fin n → ℕ) :
    listExponent (ckSpaceList α) none = 0 := by
  simp [listExponent_ckSpaceList, Finset.sum_apply']

/-- The exponent of `ckSpaceList α` is `α` in space. -/
@[simp] theorem listExponent_ckSpaceList_some (α : Fin n → ℕ) (j : Fin n) :
    listExponent (ckSpaceList α) (some j) = α j := by
  classical
  simp [listExponent_ckSpaceList, Finset.sum_apply', Finsupp.single_apply]

/-- The exponent of `ckSpaceList' α` is `α`. -/
@[simp] theorem listExponent_ckSpaceList' (α : Fin n → ℕ) (j : Fin n) :
    listExponent (ckSpaceList' α) j = α j := by
  classical
  rw [ckSpaceList', listExponent_flatMap_replicate]
  simp [Finset.sum_apply', Finsupp.single_apply]

/-- The exponent of `ckList i α` is `i e_t + α`. -/
theorem listExponent_ckList (i : ℕ) (α : Fin n → ℕ) :
    listExponent (ckList i α) = Finsupp.single none i + listExponent (ckSpaceList α) := by
  rw [ckList, listExponent_append, listExponent_replicate]

/-! ## The operators of the contraction -/

/-- The operator `w ↦ ∂_t^i ∂_x^α ∫_t^k w`. -/
def ckOp (k i : ℕ) (α : Fin n → ℕ) :
    MvPowerSeries (Option (Fin n)) ℝ →ₗ[ℝ] MvPowerSeries (Option (Fin n)) ℝ :=
  psPdListLinear (ckList i α) ∘ₗ psIntT ^ k

/-- `ckOp k i α c = ∂_t^i ∂_x^α ∫_t^k c`. -/
theorem ckOp_apply (k i : ℕ) (α : Fin n → ℕ) (c : MvPowerSeries (Option (Fin n)) ℝ) :
    ckOp k i α c = psPdList (ckList i α) (psIntT^[k] c) := by
  rw [ckOp, LinearMap.comp_apply, FunLike.coe_pow_eq_iterate, psPdListLinear_apply]

/-- The factorial product of an exponent splits into time and space. -/
theorem prod_factorial_option (m : Option (Fin n) →₀ ℕ) :
    (∏ x, ((m x)! : ℝ)) = (m none)! * ∏ j, ((m (some j))! : ℝ) :=
  Fintype.prod_option _

/-- Factorial products are positive. -/
theorem prod_factorial_pos {ι : Type*} [Fintype ι] (f : ι → ℕ) : 0 < ∏ x, ((f x)! : ℝ) :=
  Finset.prod_pos fun _ _ => Nat.cast_pos.2 (Nat.factorial_pos _)

/-- `∏_x m_x! · coeff m (ckOp k i α c) = ∏_x (m + L)_x! · coeff (m + L) (∫_t^k c)`,
`L = i e_t + α`. -/
theorem prod_factorial_mul_coeff_ckOp (k i : ℕ) (α : Fin n → ℕ)
    (c : MvPowerSeries (Option (Fin n)) ℝ) (m : Option (Fin n) →₀ ℕ) :
    (∏ x, ((m x)! : ℝ)) * MvPowerSeries.coeff m (ckOp k i α c) =
      (∏ x, ((m + listExponent (ckList i α)) x)! : ℝ) *
        MvPowerSeries.coeff (m + listExponent (ckList i α)) (psIntT^[k] c) := by
  rw [ckOp_apply, prod_factorial_mul_coeff_psPdList]

/-- The coefficients of `ckOp k i α c` vanish below time degree `k − i`. -/
theorem coeff_ckOp_of_lt {k i : ℕ} (α : Fin n → ℕ) (c : MvPowerSeries (Option (Fin n)) ℝ)
    {m : Option (Fin n) →₀ ℕ} (hm : m none + i < k) :
    MvPowerSeries.coeff m (ckOp k i α c) = 0 := by
  have h := prod_factorial_mul_coeff_ckOp k i α c m
  rw [coeff_psIntT_iterate, ite_eq_right (by simp [listExponent_ckList]; omega), mul_zero] at h
  exact (mul_eq_zero.1 h).resolve_left (prod_factorial_pos _).ne'

/-- **The coefficients of `ckOp`**: for `i ≤ k`, `K = k − i`, the coefficient of `x^μ t^{b+K}`
is `b! ∏ⱼ (μⱼ + αⱼ)! / ((b + K)! ∏ⱼ μⱼ!) · c_{μ + α}`. -/
theorem coeff_ckOp_add_single {k i : ℕ} (hik : i ≤ k) (α : Fin n → ℕ)
    (c : MvPowerSeries (Option (Fin n)) ℝ) (μ : Option (Fin n) →₀ ℕ) :
    MvPowerSeries.coeff (μ + Finsupp.single none (k - i)) (ckOp k i α c) =
      ((μ none)! * ∏ j, ((μ (some j) + α j)! : ℝ)) /
        ((μ none + (k - i))! * ∏ j, ((μ (some j))! : ℝ)) *
        MvPowerSeries.coeff (μ + listExponent (ckSpaceList α)) c := by
  have h := prod_factorial_mul_coeff_ckOp k i α c (μ + Finsupp.single none (k - i))
  have hnone : (μ + Finsupp.single none (k - i) + listExponent (ckList i α) :
      Option (Fin n) →₀ ℕ) none =
      μ none + k := by
    simp [listExponent_ckList]
    omega
  have hsub : μ + Finsupp.single none (k - i) + listExponent (ckList i α) -
      Finsupp.single none k = μ + listExponent (ckSpaceList α) := by
    ext x
    rcases x with _ | x
    · simp [listExponent_ckList]
      omega
    · simp [listExponent_ckList]
  rw [coeff_psIntT_iterate, hnone, ite_eq_left (by omega), hsub, prod_factorial_option,
    prod_factorial_option, hnone] at h
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_apply, reduceCtorEq,
    ite_false, add_zero, listExponent_ckList, listExponent_ckSpaceList_some] at h
  have hpos : (0 : ℝ) < ((μ none + (k - i))! : ℝ) * ∏ j, ((μ (some j))! : ℝ) :=
    mul_pos (Nat.cast_pos.2 (Nat.factorial_pos _)) (prod_factorial_pos _)
  have hk : ((μ none + k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hpos.ne'
  rw [h]
  simp only [zero_add, Nat.add_sub_cancel]
  field_simp

/-! ### The multinomial inequality -/

/-- `(x + y)! (X + Y)! (x + X)! ≤ x! X! (x + X + y + Y)!`. -/
theorem factorial_add_mul_le (x y X Y : ℕ) :
    (x + y)! * (X + Y)! * (x + X)! ≤ x ! * X ! * (x + X + (y + Y))! := by
  have h1 := choose_mul_choose_le_choose_add x y X Y
  rw [show x + y + (X + Y) = x + X + (y + Y) by ring] at h1
  have h2 : y ! * Y ! ≤ (y + Y)! :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add y Y)
  rw [← Nat.add_choose_mul_factorial_mul_factorial x y,
    ← Nat.add_choose_mul_factorial_mul_factorial X Y,
    ← Nat.add_choose_mul_factorial_mul_factorial (x + X) (y + Y)]
  calc (x + y).choose y * x ! * y ! * ((X + Y).choose Y * X ! * Y !) * (x + X)! =
        ((x + y).choose y * (X + Y).choose Y) * (y ! * Y !) * (x ! * X ! * (x + X)!) := by ring
    _ ≤ (x + X + (y + Y)).choose (y + Y) * (y + Y)! * (x ! * X ! * (x + X)!) := by gcongr
    _ = _ := by ring

/-- **The multinomial inequality** `∏ⱼ (xⱼ + yⱼ)! · (∑ x)! ≤ ∏ⱼ xⱼ! · (∑ x + ∑ y)!`. -/
theorem prod_factorial_add_mul_factorial_sum_le {ι : Type*} (S : Finset ι) (x y : ι → ℕ) :
    (∏ j ∈ S, (x j + y j)!) * (∑ j ∈ S, x j)! ≤
      (∏ j ∈ S, (x j)!) * (∑ j ∈ S, x j + ∑ j ∈ S, y j)! := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    set P := ∏ j ∈ S, (x j + y j)!
    set Q := ∏ j ∈ S, (x j)!
    set U := ∑ j ∈ S, x j
    set V := ∑ j ∈ S, y j
    have h2 := factorial_add_mul_le (x a) (y a) U V
    refine Nat.le_of_mul_le_mul_right (c := U !) ?_ (Nat.factorial_pos U)
    calc (x a + y a)! * P * (x a + U)! * U ! = (x a + y a)! * (x a + U)! * (P * U !) := by ring
      _ ≤ (x a + y a)! * (x a + U)! * (Q * (U + V)!) := by gcongr
      _ = Q * ((x a + y a)! * (U + V)! * (x a + U)!) := by ring
      _ ≤ Q * ((x a)! * U ! * (x a + U + (y a + V))!) := by gcongr
      _ = _ := by ring

/-- The factor of `ckOp` against the weights:
`b! P' C(a + A + b, b) ≤ (b + K)! Q C(a + b + K, b + K)` for `A ≤ K`, `P' Q` the factorial
products of `μ + α` and `μ`. -/
theorem ckOp_factor_nat_le {a b A K P' Q : ℕ} (hAK : A ≤ K) (hPQ : P' * a ! ≤ Q * (a + A)!) :
    b ! * P' * (a + A + b).choose b ≤ (b + K)! * Q * (a + (b + K)).choose (b + K) := by
  refine Nat.le_of_mul_le_mul_right (c := a ! * (a + A)!) ?_
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have e1 := Nat.add_choose_mul_factorial_mul_factorial (a + A) b
  have e2 := Nat.add_choose_mul_factorial_mul_factorial a (b + K)
  calc b ! * P' * (a + A + b).choose b * (a ! * (a + A)!) =
        (P' * a !) * ((a + A + b).choose b * (a + A)! * b !) := by ring
    _ ≤ (Q * (a + A)!) * (a + (b + K))! := by
        rw [e1]
        exact Nat.mul_le_mul hPQ (Nat.factorial_le (by omega))
    _ = (b + K)! * Q * (a + (b + K)).choose (b + K) * (a ! * (a + A)!) := by
        rw [← e2]
        ring

/-- **The key coefficient estimate**: for `i + |α| ≤ k`, `K = k − i`,
`|coeff (μ + K e_t) (ckOp k i α c)| W(μ + K e_t) ≤ ρ^K / s^{|α|} · |c_{μ+α}| W(μ + α)`. -/
theorem abs_coeff_ckOp_mul_ckWeight_le {k i : ℕ} {α : Fin n → ℕ} (hα : i + ∑ j, α j ≤ k)
    {s ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (c : MvPowerSeries (Option (Fin n)) ℝ)
    (μ : Option (Fin n) →₀ ℕ) :
    |MvPowerSeries.coeff (μ + Finsupp.single none (k - i)) (ckOp k i α c)| *
        ckWeight s ρ (μ + Finsupp.single none (k - i)) ≤
      ρ ^ (k - i) / s ^ (∑ j, α j) * (|MvPowerSeries.coeff (μ + listExponent (ckSpaceList α)) c| *
        ckWeight s ρ (μ + listExponent (ckSpaceList α))) := by
  rw [coeff_ckOp_add_single (by omega), abs_mul, abs_of_nonneg (by positivity)]
  set K := k - i
  set A := ∑ j, α j
  set a := spaceDeg μ
  set b := μ none
  set P' := ∏ j, (μ (some j) + α j)!
  set Q := ∏ j, (μ (some j))!
  have hsd1 : spaceDeg (μ + Finsupp.single none K) = a := by simp [a, spaceDeg]
  have htd1 : timeDeg (μ + Finsupp.single none K) = b + K := by simp [b, timeDeg]
  have hsd2 : spaceDeg (μ + listExponent (ckSpaceList α)) = a + A := by
    simp [a, A, spaceDeg, Finset.sum_add_distrib]
  have htd2 : timeDeg (μ + listExponent (ckSpaceList α)) = b := by simp [b, timeDeg]
  have hPQ : P' * a ! ≤ Q * (a + A)! := by
    have := prod_factorial_add_mul_factorial_sum_le Finset.univ (fun j => μ (some j)) α
    simpa [P', Q, a, A, spaceDeg, mul_comm] using this
  have hnat := ckOp_factor_nat_le (b := b) (show A ≤ K by omega) hPQ
  have hreal : ((b ! : ℝ) * P') * ((a + A + b).choose b : ℝ) ≤
      ((b + K)! : ℝ) * Q * ((a + (b + K)).choose (b + K) : ℝ) := by exact_mod_cast hnat
  have hP : ((P' : ℕ) : ℝ) = ∏ j, ((μ (some j) + α j)! : ℝ) := by simp [P']
  have hQ : ((Q : ℕ) : ℝ) = ∏ j, ((μ (some j))! : ℝ) := by simp [Q]
  rw [← hP, ← hQ]
  unfold ckWeight
  rw [hsd1, htd1, hsd2, htd2, abs_of_pos hs, abs_of_pos hρ]
  have hC1 := choose_pos_real a (b + K)
  have hC2 : (0 : ℝ) < ((a + A + b).choose b : ℝ) := choose_pos_real (a + A) b
  have hbK : (0 : ℝ) < ((b + K)! : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  have hQ0 : (0 : ℝ) < (Q : ℝ) := by rw [hQ]; exact prod_factorial_pos _
  set e := |MvPowerSeries.coeff (μ + listExponent (ckSpaceList α)) c|
  have he : 0 ≤ e := abs_nonneg _
  have hF : (b ! * P' : ℝ) / ((b + K)! * Q) / ((a + (b + K)).choose (b + K) : ℝ) ≤
      1 / ((a + A + b).choose b : ℝ) := by
    rw [div_div, div_le_div_iff₀ (by positivity) hC2, one_mul]
    exact hreal
  calc (b ! * P' : ℝ) / ((b + K)! * Q) * e *
        (s ^ a * ρ ^ (b + K) / ((a + (b + K)).choose (b + K) : ℝ)) =
        e * (s ^ a * ρ ^ (b + K)) *
          ((b ! * P' : ℝ) / ((b + K)! * Q) / ((a + (b + K)).choose (b + K) : ℝ)) := by ring
    _ ≤ e * (s ^ a * ρ ^ (b + K)) * (1 / ((a + A + b).choose b : ℝ)) :=
        mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by
        rw [pow_add, pow_add]
        field_simp

/-- The support of `ckOp k i α c` lies in time degree `≥ k − i`. -/
theorem coeff_ckOp_eq_zero_of_not_mem {k i : ℕ} (α : Fin n → ℕ)
    (c : MvPowerSeries (Option (Fin n)) ℝ) (m : Option (Fin n) →₀ ℕ)
    (hm : m ∉ Set.range fun μ : Option (Fin n) →₀ ℕ => μ + Finsupp.single none (k - i)) :
    MvPowerSeries.coeff m (ckOp k i α c) = 0 := by
  refine coeff_ckOp_of_lt α c ?_
  by_contra h
  refine hm ⟨m - Finsupp.single none (k - i), tsub_add_cancel_of_le ?_⟩
  rw [Finsupp.single_le_iff]
  omega

/-- **The key bound, summability**: for `i + |α| ≤ k`, `ckOp k i α` maps weighted series to
weighted series. -/
theorem ckOp_mem {k i : ℕ} {α : Fin n → ℕ} (hα : i + ∑ j, α j ≤ k) {s ρ : ℝ} (hs : 0 < s)
    (hρ : 0 < ρ) {c : MvPowerSeries (Option (Fin n)) ℝ} (hc : c ∈ ckWeighted n s ρ) :
    ckOp k i α c ∈ ckWeighted n s ρ := by
  rw [mem_ckWeighted]
  have hinj : Function.Injective fun μ : Option (Fin n) →₀ ℕ => μ + Finsupp.single none (k - i) :=
    add_left_injective _
  refine (hinj.summable_iff fun m hm => by
    rw [coeff_ckOp_eq_zero_of_not_mem α c m hm, abs_zero, zero_mul]).1 ?_
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (ckWeight_nonneg _ _ _))
    (fun μ => abs_coeff_ckOp_mul_ckWeight_le hα hs hρ c μ) ?_
  exact ((mem_ckWeighted.1 hc).comp_injective (add_left_injective _)).mul_left _

/-- **The key bound**: for `i + |α| ≤ k`, `‖ckOp k i α c‖ ≤ ρ^{k−i} / s^{|α|} ‖c‖`. -/
theorem norm_ckOp_le {k i : ℕ} {α : Fin n → ℕ} (hα : i + ∑ j, α j ≤ k) {s ρ : ℝ}
    [hs : Fact (0 < s)] [hρ : Fact (0 < ρ)] (c : ckWeighted n s ρ) :
    ‖(⟨ckOp k i α c, ckOp_mem hα hs.out hρ.out c.2⟩ : ckWeighted n s ρ)‖ ≤
      ρ ^ (k - i) / s ^ (∑ j, α j) * ‖c‖ := by
  have hinj : Function.Injective fun μ : Option (Fin n) →₀ ℕ => μ + Finsupp.single none (k - i) :=
    add_left_injective _
  have hcs := mem_ckWeighted.1 c.2
  rw [norm_ckWeighted, norm_ckWeighted, ← hinj.tsum_eq fun m hm => by
    rw [Function.mem_support] at hm
    by_contra h
    exact hm (by rw [coeff_ckOp_eq_zero_of_not_mem α _ m h, abs_zero, zero_mul])]
  have hsum2 := (hcs.comp_injective (add_left_injective (listExponent (ckSpaceList α)))).mul_left
    (ρ ^ (k - i) / s ^ (∑ j, α j))
  have hsum1 : Summable fun μ : Option (Fin n) →₀ ℕ =>
      |MvPowerSeries.coeff (μ + Finsupp.single none (k - i)) (ckOp k i α (c : _))| *
        ckWeight s ρ (μ + Finsupp.single none (k - i)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (ckWeight_nonneg _ _ _))
      (fun μ => abs_coeff_ckOp_mul_ckWeight_le hα hs.out hρ.out _ μ) hsum2
  refine (hsum1.tsum_le_tsum (fun μ => abs_coeff_ckOp_mul_ckWeight_le hα hs.out hρ.out _ μ)
    hsum2).trans ?_
  rw [tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (pow_nonneg hρ.out.le _)
    (pow_nonneg hs.out.le _))
  exact (hcs.comp_injective (add_left_injective _)).tsum_le_tsum_of_inj _
    (add_left_injective (listExponent (ckSpaceList α)))
    (fun _ _ => mul_nonneg (abs_nonneg _) (ckWeight_nonneg _ _ _)) (fun _ => le_rfl) hcs

/-- For `i < k` the constant term of `ckOp k i α c` vanishes. -/
theorem coeff_zero_ckOp {k i : ℕ} (hi : i < k) (α : Fin n → ℕ)
    (c : MvPowerSeries (Option (Fin n)) ℝ) : MvPowerSeries.coeff 0 (ckOp k i α c) = 0 :=
  coeff_ckOp_of_lt α c (by simpa using hi)

/-- `∂_t^k ∫_t^k c = c`. -/
theorem ckOp_self (k : ℕ) (c : MvPowerSeries (Option (Fin n)) ℝ) :
    psPdList (ckList k 0) (psIntT^[k] c) = c := by
  rw [ckList_zero_right]
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, psPdList_cons, Function.iterate_succ_apply, ih, pderiv_none_psIntT]

/-! ## Series in space only -/

/-- A series in space as a series in space and time, constant in time. -/
def psLiftSpace (b : MvPowerSeries (Fin n) ℝ) : MvPowerSeries (Option (Fin n)) ℝ :=
  fun m => if m none = 0 then MvPowerSeries.coeff m.some b else 0

/-- The coefficients of `psLiftSpace b`. -/
theorem coeff_psLiftSpace (b : MvPowerSeries (Fin n) ℝ) (m : Option (Fin n) →₀ ℕ) :
    MvPowerSeries.coeff m (psLiftSpace b) =
      if m none = 0 then MvPowerSeries.coeff m.some b else 0 := rfl

/-- The slice `t = 0` of a series in space and time. -/
def psSliceT0 (c : MvPowerSeries (Option (Fin n)) ℝ) : MvPowerSeries (Fin n) ℝ :=
  fun μ => MvPowerSeries.coeff (μ.optionElim 0) c

/-- The coefficients of `psSliceT0 c`. -/
theorem coeff_psSliceT0 (c : MvPowerSeries (Option (Fin n)) ℝ) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff μ (psSliceT0 c) = MvPowerSeries.coeff (μ.optionElim 0) c := rfl

/-- Extending an exponent by time degree `0` is injective. -/
theorem optionElim_zero_injective :
    Function.Injective fun μ : Fin n →₀ ℕ => μ.optionElim 0 := fun μ ν h => by
  simpa using congrArg Finsupp.some h

/-- The exponents of time degree `0` are the extended space exponents. -/
theorem eq_optionElim_of_none_eq_zero {m : Option (Fin n) →₀ ℕ} (h : m none = 0) :
    m.some.optionElim 0 = m := by
  conv_rhs => rw [← Finsupp.optionElim_some m]
  rw [h]

/-- The degree of an extended space exponent. -/
theorem degree_optionElim_zero (μ : Fin n →₀ ℕ) : (μ.optionElim 0).degree = μ.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_option]
  simp

/-- The extended exponents cover the support of `psLiftSpace b`. -/
theorem coeff_psLiftSpace_eq_zero (b : MvPowerSeries (Fin n) ℝ) (m : Option (Fin n) →₀ ℕ)
    (hm : m ∉ Set.range fun μ : Fin n →₀ ℕ => μ.optionElim 0) :
    MvPowerSeries.coeff m (psLiftSpace b) = 0 := by
  rw [coeff_psLiftSpace, ite_eq_right]
  exact fun h => hm ⟨_, eq_optionElim_of_none_eq_zero h⟩

/-- `psLiftSpace b` at an extended exponent. -/
@[simp] theorem coeff_optionElim_psLiftSpace (b : MvPowerSeries (Fin n) ℝ) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff (μ.optionElim 0) (psLiftSpace b) = MvPowerSeries.coeff μ b := by
  simp [coeff_psLiftSpace]

/-- Lifting preserves convergence. -/
theorem PSConv.psLiftSpace {b : MvPowerSeries (Fin n) ℝ} {r : ℝ} (hb : PSConv b r) :
    PSConv (ClassicalAnalysis.psLiftSpace b) r := fun r' h0 h1 => by
  refine (optionElim_zero_injective.summable_iff fun m hm => by
    rw [coeff_psLiftSpace_eq_zero b m hm, abs_zero, zero_mul]).1 ?_
  simpa [Function.comp_def, degree_optionElim_zero] using hb r' h0 h1

/-- Slicing preserves convergence. -/
theorem PSConv.psSliceT0 {c : MvPowerSeries (Option (Fin n)) ℝ} {r : ℝ} (hc : PSConv c r) :
    PSConv (ClassicalAnalysis.psSliceT0 c) r := fun r' h0 h1 => by
  simpa [Function.comp_def, coeff_psSliceT0, degree_optionElim_zero] using
    (hc r' h0 h1).comp_injective optionElim_zero_injective

/-- The monomial of an extended exponent. -/
theorem prod_pow_optionElim_zero (p : Option (Fin n) → ℝ) (μ : Fin n →₀ ℕ) :
    ∏ x, p x ^ (μ.optionElim 0) x = ∏ j, p (some j) ^ μ j := by
  rw [Fintype.prod_option]
  simp

/-- **Evaluation of a lifted series** ignores the time variable. -/
theorem psEval_psLiftSpace (b : MvPowerSeries (Fin n) ℝ) (p : Option (Fin n) → ℝ) :
    psEval (psLiftSpace b) p = psEval b fun j => p (some j) := by
  rw [psEval_def, psEval_def, ← optionElim_zero_injective.tsum_eq fun m hm => by
    rw [Function.mem_support] at hm
    by_contra h
    exact hm (by rw [coeff_psLiftSpace_eq_zero b m h, zero_mul])]
  simp only [coeff_optionElim_psLiftSpace, prod_pow_optionElim_zero]

/-- **Evaluation at time `0`** is evaluation of the slice. -/
theorem psEval_of_time_zero (c : MvPowerSeries (Option (Fin n)) ℝ) {p : Option (Fin n) → ℝ}
    (h0 : p none = 0) : psEval c p = psEval (psSliceT0 c) fun j => p (some j) := by
  rw [psEval_def, psEval_def, ← optionElim_zero_injective.tsum_eq fun m hm => by
    rw [Function.mem_support] at hm
    by_contra h
    refine hm ?_
    have hm0 : m none ≠ 0 := fun h' => h ⟨_, eq_optionElim_of_none_eq_zero h'⟩
    rw [Fintype.prod_option, h0, zero_pow hm0, zero_mul, mul_zero]]
  simp only [coeff_psSliceT0, prod_pow_optionElim_zero]

/-! ## The data -/

/-- The coefficients of `t^j · psLiftSpace b`. -/
theorem coeff_X_pow_mul_psLiftSpace (j : ℕ) (b : MvPowerSeries (Fin n) ℝ)
    (m : Option (Fin n) →₀ ℕ) :
    MvPowerSeries.coeff m (MvPowerSeries.X none ^ j * psLiftSpace b) =
      if m none = j then MvPowerSeries.coeff m.some b else 0 := by
  rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul, coeff_psLiftSpace]
  have hs : (m - Finsupp.single none j).some = m.some := by
    ext x
    simp
  have h0 : (m - Finsupp.single none j : Option (Fin n) →₀ ℕ) none = m none - j := by simp
  by_cases h : m none = j
  · rw [ite_eq_left (Finsupp.single_le_iff.2 h.ge), ite_eq_left h, h0,
      ite_eq_left (by omega), hs, one_mul]
  · rw [ite_eq_right h]
    by_cases h1 : Finsupp.single none j ≤ m
    · rw [ite_eq_left h1, h0, ite_eq_right (by rw [Finsupp.single_le_iff] at h1; omega),
        mul_zero]
    · rw [ite_eq_right h1]

/-- The series `∑_{j<k} t^j/j! · b_j` of the Cauchy data. -/
def ckDataSeries (k : ℕ) (b : ℕ → MvPowerSeries (Fin n) ℝ) : MvPowerSeries (Option (Fin n)) ℝ :=
  ∑ j ∈ Finset.range k,
    ((j ! : ℝ)⁻¹) • (MvPowerSeries.X none ^ j * psLiftSpace (b j))

/-- The coefficients of the data series. -/
theorem coeff_ckDataSeries (k : ℕ) (b : ℕ → MvPowerSeries (Fin n) ℝ)
    (m : Option (Fin n) →₀ ℕ) :
    MvPowerSeries.coeff m (ckDataSeries k b) = if m none < k then
      ((m none)! : ℝ)⁻¹ * MvPowerSeries.coeff m.some (b (m none)) else 0 := by
  rw [ckDataSeries, map_sum]
  simp only [map_smul, coeff_X_pow_mul_psLiftSpace, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

/-- The data series converges where the data do. -/
theorem PSConv.ckDataSeries {k : ℕ} {b : ℕ → MvPowerSeries (Fin n) ℝ} {r : ℝ}
    (hb : ∀ j < k, PSConv (b j) r) : PSConv (ClassicalAnalysis.ckDataSeries k b) r :=
  psConv_sum _ fun j hj =>
    ((((psConv_X none r).pow j).mul (hb j (Finset.mem_range.1 hj)).psLiftSpace).smul _)

/-- **Taylor's formula in time**: `c = ∑_{j<k} t^j/j! · ∂_t^j c|_{t=0} + ∫_t^k ∂_t^k c`. -/
theorem psTaylorT (c : MvPowerSeries (Option (Fin n)) ℝ) (k : ℕ) :
    c = ckDataSeries k (fun j => psSliceT0 ((MvPowerSeries.pderiv none)^[j] c)) +
      psIntT^[k] ((MvPowerSeries.pderiv none)^[k] c) := by
  refine MvPowerSeries.ext fun m => ?_
  rw [map_add, coeff_ckDataSeries, coeff_psIntT_iterate, coeff_psSliceT0, coeff_pderiv_iterate,
    coeff_pderiv_iterate]
  have hm0 : m.some.optionElim 0 + Finsupp.single none (m none) = m := by
    ext x
    rcases x with _ | x <;> simp
  by_cases hk : m none < k
  · rw [ite_eq_left hk, ite_eq_right (by omega), add_zero, hm0]
    simp
    field_simp
  · rw [ite_eq_right hk, ite_eq_left (by omega), zero_add, tsub_add_cancel_of_le (by
      rw [Finsupp.single_le_iff]; omega)]
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
    rw [Nat.sub_add_cancel (by omega), ← mul_assoc, div_mul_div_cancel₀
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), div_self
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]

/-- **The slices of a solution**: `∂_t^j (D + ∫_t^k w)|_{t=0} = b_j` for `j < k`. -/
theorem psSliceT0_data {j k : ℕ} (hj : j < k) (b : ℕ → MvPowerSeries (Fin n) ℝ)
    (w : MvPowerSeries (Option (Fin n)) ℝ) :
    psSliceT0 ((MvPowerSeries.pderiv none)^[j] (ckDataSeries k b + psIntT^[k] w)) = b j := by
  refine MvPowerSeries.ext fun μ => ?_
  rw [coeff_psSliceT0, coeff_pderiv_iterate, map_add, coeff_ckDataSeries, coeff_psIntT_iterate]
  have h1 : (μ.optionElim 0 + Finsupp.single none j : Option (Fin n) →₀ ℕ) none = j := by simp
  have h2 : (μ.optionElim 0 + Finsupp.single none j).some = μ := by
    ext x
    simp
  rw [h1, h2, ite_eq_left hj, ite_eq_right (by omega), add_zero]
  simp only [Finsupp.optionElim_apply_none, Nat.factorial_zero, Nat.cast_one, zero_add, div_one]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]

/-- **The `k`-th time derivative of a solution**: `∂_t^k (D + ∫_t^k w) = w`. -/
theorem pderivT_data (k : ℕ) (b : ℕ → MvPowerSeries (Fin n) ℝ)
    (w : MvPowerSeries (Option (Fin n)) ℝ) :
    (MvPowerSeries.pderiv none)^[k] (ckDataSeries k b + psIntT^[k] w) = w := by
  refine MvPowerSeries.ext fun m => ?_
  rw [coeff_pderiv_iterate, map_add, coeff_ckDataSeries, coeff_psIntT_iterate]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same]
  rw [ite_eq_right (by omega), ite_eq_left (by omega), zero_add]
  simp only [add_tsub_cancel_right]
  rw [← mul_assoc, div_mul_div_cancel₀
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), div_self
      (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_mul]

/-- **The constants of the data**: for `i < k`, the constant term of `∂_t^i ∂_x^α D` is that of
`∂_x^α b_i`. -/
theorem coeff_zero_data {i k : ℕ} (hi : i < k) (α : Fin n → ℕ)
    (b : ℕ → MvPowerSeries (Fin n) ℝ) :
    MvPowerSeries.coeff 0 (psPdList (ckList i α) (ckDataSeries k b)) =
      MvPowerSeries.coeff 0 (psPdList (ckSpaceList' α) (b i)) := by
  rw [coeff_zero_psPdList, coeff_zero_psPdList, coeff_ckDataSeries, prod_factorial_option]
  have h1 : listExponent (ckList i α) none = i := by simp [listExponent_ckList]
  have h2 : (listExponent (ckList i α)).some = listExponent (ckSpaceList' α) := by
    ext j
    simp [listExponent_ckList]
  have h3 : ∀ j, listExponent (ckList i α) (some j) = listExponent (ckSpaceList' α) j := by
    intro j
    simp [listExponent_ckList]
  simp only [h1, h2, h3, ite_eq_left hi]
  field_simp

end ClassicalAnalysis
