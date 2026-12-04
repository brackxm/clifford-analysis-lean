/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierGrowth

/-!
# The expansion of the exponential function and the estimates on `L_{s₁…sₙ}`

[BDS82, 15.4, pp. 120–123]: writing `H₀ = cos`, `H₁ = sin` and `e_S = e₁^{s₁}⋯eₙ^{sₙ}` for
`S = {j : sⱼ = 1}`, the exponential function `E(t, x)` of `CKSmooth/Exponential.lean` is

`E(t, x) = ∑_S H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ) L_{s₁…sₙ}(t, x₀)`   (`cliffordExp_eq_sum`),

`L_{s₁…sₙ}(t, x₀) = e_S cosh(|t| x₀) + ∑ⱼ (−1)^{1−sⱼ} tⱼ eⱼ e_{S △ {j}} sinh(|t| x₀)/|t|`,
`e_{S △ {j}} = e₁^{s₁}⋯eⱼ^{1−sⱼ}⋯eₙ^{sₙ}` (`cliffordExpL`,
`cliffordExpL_eq`), and `L_{s₁…sₙ}` satisfies the estimates

`‖∂_t^β L_{s₁…sₙ}(t, x₀)‖ ≤ C_{s₁…sₙ, t, β} e^{|t| |x₀|} (1 + x₀²)ᵏ`

with `k = |β| + 1` and `C` continuous in `t` (`norm_iteratedFDeriv_cliffordExpL_le`,
`exists_norm_iteratedFDeriv_cliffordExpL_le`). The lower and upper parts expand the same way,
`E₂ = e^{−|t| x₀} ∑_S H_S B_S(t)`, `E₁ = −e^{|t| x₀} ∑_S H_S A_S(t)`
(`cliffordExpUpper_eq_sum`, `cliffordExpLower_eq_sum`), and on `x₀ = 0`
`E = ∑_S H_S e_S` (`cliffordExp_zero_fst_eq_sum`).

## The argument

The ordered product `K = ∏ⱼ (cos(tⱼxⱼ) + sin(tⱼxⱼ) eⱼ)` multiplies out to `∑_S H_S e_S`
(`cliffordExpBoundary_eq_sum`, by induction along the list of factors). The source obtains `L`
as `∑_s (−t)^{−s} ∂ₓ^s` applied to `∑ⱼ eⱼ tⱼ cos(t₁x₁)⋯sin(tⱼxⱼ)⋯cos(tₙxₙ)` through
Theorem 14.7; the library's `L` is `−D K`, so here `∂ᵢ H_S = (−1)^{1−sᵢ} tᵢ H_{S △ {i}}` and the
reindexing `S ↦ S △ {i}` give `−D K = ∑_S H_S ∑ⱼ (−1)^{1−sⱼ} tⱼ eⱼ e_{S △ {j}}`
(`smoothDirac_cliffordExpBoundary_eq_sum`), which is the source's coefficient of
`sinh(|t| x₀)/|t|`.

For the estimates, which the source states without proof, `cosh(|t| x₀) = C(|t|² x₀²)` and
`sinh(|t| x₀)/|t| = x₀ S(|t|² x₀²)` with the entire functions `C(z) = ∑ₖ zᵏ/(2k)!`,
`S(z) = ∑ₖ zᵏ/(2k + 1)!` of `Transform/Fourier.lean`, which also make `L_{s₁…sₙ}` smooth at
`t = 0` (`contDiff_cliffordExpL`). The derivatives in `t` of `C(|t|² x₀²)` and `S(|t|² x₀²)` are
bounded by Faà di Bruno and Cauchy's estimate (`norm_iteratedFDeriv_ofScalarsSum_sqNorm_le`,
`Transform/FourierGrowth.lean`, where they serve [BDS82, 30.9]), those of the linear factor
`∑ⱼ ± tⱼ eⱼ e_{S △ {j}}` by its norm, and the Leibniz rule (`norm_iteratedFDeriv_smul_le_of_le`)
combines them; `e^{√(|t|² x₀² + 1)} ≤ e · e^{|t| |x₀|}` (`exp_sqrt_sqNorm_mul_add_one_le`).

## Conventions

`t` ranges over `EuclideanPoint n` with the sup norm `‖t‖`, `|t| = √(∑ᵢ tᵢ²)`; `L_{s₁…sₙ}` is
measured in the coordinates of the basis `e_S` with the sup norm. `∂_t^β` is the `|β|`-th Fréchet
derivative, which bounds every partial derivative of order `|β|`
(`norm_iteratedFDeriv_cliffordExpL_single_le`). At `t = 0` the library reads `sinh(|t| x₀)/|t|`
as `0`, and the factor `∑ⱼ ± tⱼ eⱼ e_{S △ {j}}` it multiplies vanishes there, so the expansion holds
for every `t`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Nat ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## A Leibniz bound -/

section Leibniz

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **A Leibniz bound**: if the derivatives of order `≤ N` of `f` and `g` at `x` are bounded by `A`
and `B`, then `‖D^N (f • g)(x)‖ ≤ 2^N A B`. -/
theorem norm_iteratedFDeriv_smul_le_of_le {f : E → ℝ} {g : E → F} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (x : E) (N : ℕ) {A B : ℝ}
    (hA : ∀ i ≤ N, ‖iteratedFDeriv ℝ i f x‖ ≤ A) (hB : ∀ i ≤ N, ‖iteratedFDeriv ℝ i g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ N (fun y => f y • g y) x‖ ≤ 2 ^ N * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  refine (norm_iteratedFDeriv_smul_le hf hg x (mod_cast le_top)).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (N - i) g x‖
      ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * A * B := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        gcongr
        · exact hA i hi'
        · exact hB (N - i) (Nat.sub_le N i)
    _ = 2 ^ N * A * B := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose N

end Leibniz

/-! ## The ordered product multiplied out -/

section Expansion

variable {n : ℕ}

/-- `H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ)` for `S = {j : sⱼ = 1}`, `H₀ = cos`, `H₁ = sin`
[BDS82, 15.4, pp. 120–121]. -/
def cliffordExpCoeff (t x : EuclideanPoint n) (S : Finset (Fin n)) : ℝ :=
  ∏ j, if j ∈ S then Real.sin (t j * x j) else Real.cos (t j * x j)

/-- **The ordered product, multiplied out**: for a list `L` without repetitions,
`∏_{j ∈ L} (cos(tⱼxⱼ) + sin(tⱼxⱼ) eⱼ) = ∑_{S ⊆ L} (∏_{j ∈ L} H_{[j ∈ S]}(tⱼxⱼ)) ∏_{j ∈ L ∩ S} eⱼ`,
the last product in the order of `L`. -/
theorem list_prod_cliffordExpFactor (t x : EuclideanPoint n) (L : List (Fin n))
    (hL : L.Nodup) :
    (L.map fun j => cliffordExpFactor t j x).prod =
      ∑ S ∈ L.toFinset.powerset,
        (∏ j ∈ L.toFinset, if j ∈ S then Real.sin (t j * x j) else Real.cos (t j * x j)) •
          ((L.filter (· ∈ S)).map fun j =>
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)).prod := by
  induction L with
  | nil => simp
  | cons j L ih =>
    rw [List.nodup_cons] at hL
    have hjT : j ∉ L.toFinset := fun h => hL.1 (List.mem_toFinset.1 h)
    rw [List.map_cons, List.prod_cons, ih hL.2, List.toFinset_cons,
      Finset.sum_powerset_insert hjT, cliffordExpFactor, add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hjS : j ∉ S := fun h => hjT (Finset.mem_powerset.1 hS h)
      rw [Finset.prod_insert hjT, ite_eq_right hjS, List.filter_cons,
        ite_eq_right (by simpa using hjS),
        smul_mul_assoc, one_mul, smul_smul]
    · refine Finset.sum_congr rfl fun S hS => ?_
      have hjS : j ∉ S := fun h => hjT (Finset.mem_powerset.1 hS h)
      have hprod : (∏ i ∈ L.toFinset, if i ∈ insert j S then Real.sin (t i * x i)
          else Real.cos (t i * x i)) =
          ∏ i ∈ L.toFinset, if i ∈ S then Real.sin (t i * x i) else Real.cos (t i * x i) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := fun h => hjT (h ▸ hi)
        simp [Finset.mem_insert, hij]
      have hfilt : L.filter (· ∈ insert j S) = L.filter (· ∈ S) := by
        refine List.filter_congr fun i hi => ?_
        have hij : i ≠ j := fun h => hL.1 (h ▸ hi)
        simp [Finset.mem_insert, hij]
      rw [Finset.prod_insert hjT, ite_eq_left (Finset.mem_insert_self j S), hprod, List.filter_cons,
        ite_eq_left (by simp), hfilt, List.map_cons, List.prod_cons, smul_mul_assoc, mul_smul_comm,
        smul_smul]

/-- The ordered products over `{j : j ∈ S}` along `0 < 1 < ⋯ < n − 1` are the monomials `e_S`. -/
theorem list_filter_finRange_eq_sort (S : Finset (Fin n)) :
    (List.finRange n).filter (· ∈ S) = S.sort := by
  refine List.SortedLT.eq_of_mem_iff ?_ (Finset.sortedLT_sort S) fun a => ?_
  · exact ((List.sortedLT_finRange n).pairwise.filter _).sortedLT
  · simp [Finset.mem_sort]

/-- **`K(t, x) = ∑_S H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ) e_S`** [BDS82, 15.4, p. 120]. -/
theorem cliffordExpBoundary_eq_sum (t x : EuclideanPoint n) :
    cliffordExpBoundary t x = ∑ S, cliffordExpCoeff t x S • euclideanCliffordMonomial n S := by
  rw [cliffordExpBoundary, cliffordExpProduct,
    list_prod_cliffordExpFactor t x _ (List.nodup_finRange n), List.toFinset_finRange,
    Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [list_filter_finRange_eq_sort, cliffordExpCoeff, euclideanCliffordMonomial]


/-- The coefficient of `sinh(|t| x₀)/|t|` in `L_{s₁…sₙ}`: `∑ⱼ (−1)^{1−sⱼ} tⱼ eⱼ e_{S △ {j}}`,
`e_{S △ {j}} = e₁^{s₁}⋯eⱼ^{1−sⱼ}⋯eₙ^{sₙ}`. -/
def cliffordExpOdd (t : EuclideanPoint n) (S : Finset (Fin n)) : EuclideanCliffordAlgebra n :=
  ∑ j, ((if j ∈ S then 1 else -1) * t j) •
    (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) *
      euclideanCliffordMonomial n (symmDiff S {j}))

/-- `∂ᵢ H_S(t, x) = (−1)^{1−sᵢ} tᵢ H_{S △ {i}}(t, x)`. -/
theorem hasDerivAt_cliffordExpCoeff_update (t x : EuclideanPoint n) (S : Finset (Fin n))
    (i : Fin n) :
    HasDerivAt (fun s => cliffordExpCoeff t (Function.update x i s) S)
      ((if i ∈ S then 1 else -1) * t i * cliffordExpCoeff t x (symmDiff S {i})) (x i) := by
  set F : Fin n → ℝ → ℝ := fun j s => if j ∈ S then Real.sin (t j * Function.update x i s j)
    else Real.cos (t j * Function.update x i s j) with hF
  set F' : Fin n → ℝ := fun j => if j = i then (if i ∈ S then t i * Real.cos (t i * x i)
    else -(t i) * Real.sin (t i * x i)) else 0 with hF'
  have hd : ∀ j ∈ (Finset.univ : Finset (Fin n)), HasDerivAt (F j) (F' j) (x i) := by
    intro j _
    by_cases hji : j = i
    · subst hji
      simp only [hF, hF', Function.update_self, ite_true]
      by_cases hjS : j ∈ S
      · simp only [hjS, ite_true]
        have := ((hasDerivAt_id (x j)).const_mul (t j)).sin
        simp only [id, mul_one] at this
        convert this using 1; ring
      · simp only [hjS, ite_false]
        have := ((hasDerivAt_id (x j)).const_mul (t j)).cos
        simp only [id, mul_one] at this
        convert this using 1; ring
    · have hc : F j = fun _ => F j (x i) := by
        funext s; simp only [hF, Function.update_of_ne hji]
      rw [hc]
      simp only [hF', hji, ite_false]
      exact hasDerivAt_const _ _
  have h := HasDerivAt.fun_finsetProd hd
  have he : (fun s => cliffordExpCoeff t (Function.update x i s) S) = fun s => ∏ j, F j s := by
    funext s; rfl
  rw [he]
  convert h using 1
  rw [Finset.sum_eq_single i (fun j _ hji => by simp [hF', hji]) (by simp)]
  have hFx : ∀ j, F j (x i) = if j ∈ S then Real.sin (t j * x j) else Real.cos (t j * x j) := by
    intro j; simp only [hF, Function.update_eq_self]
  have hrest : ∀ j ∈ Finset.univ.erase i,
      (if j ∈ symmDiff S {i} then Real.sin (t j * x j) else Real.cos (t j * x j)) = F j (x i) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    rw [hFx]
    simp [Finset.mem_symmDiff, hji]
  rw [cliffordExpCoeff, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    Finset.prod_congr rfl hrest, smul_eq_mul]
  simp only [hF', ite_true]
  by_cases hiS : i ∈ S
  · simp [Finset.mem_symmDiff, hiS]; ring
  · simp [Finset.mem_symmDiff, hiS]; ring

/-- `∂ᵢ K(t, x) = ∑_S (−1)^{1−sᵢ} tᵢ H_{S △ {i}}(t, x) e_S`. -/
theorem smoothPartial_cliffordExpBoundary (t : EuclideanPoint n) (i : Fin n)
    (x : EuclideanPoint n) :
    smoothPartial i (cliffordExpBoundary t) x =
      ∑ S, ((if i ∈ S then 1 else -1) * t i * cliffordExpCoeff t x (symmDiff S {i})) •
        euclideanCliffordMonomial n S := by
  have hK : cliffordExpBoundary t = fun y =>
      ∑ S, cliffordExpCoeff t y S • euclideanCliffordMonomial n S :=
    funext (cliffordExpBoundary_eq_sum t)
  rw [hK]
  exact smoothPartial_sum_smul_apply i x (fun S y => cliffordExpCoeff t y S) _ _
    fun S => hasDerivAt_cliffordExpCoeff_update t x S i

/-- **`L(t, x) = −D K(t, x) = ∑_S H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ) ∑ⱼ (−1)^{1−sⱼ} tⱼ eⱼ e_{S △ {j}}`**
[BDS82, 15.4, pp. 121–122], the reindexing `S ↦ S △ {i}` turning the derivative of `H_S` into
the coefficient of `H_{S △ {i}}`. -/
theorem smoothDirac_cliffordExpBoundary_eq_sum (t x : EuclideanPoint n) :
    smoothDirac (cliffordExpBoundary t) x =
      -∑ S, cliffordExpCoeff t x S • cliffordExpOdd t S := by
  simp only [smoothDirac, smoothPartial_cliffordExpBoundary, cliffordExpOdd, Finset.smul_sum,
    smul_smul, ← Finset.sum_neg_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    { toFun := fun S => symmDiff S {i}
      invFun := fun S => symmDiff S {i}
      left_inv := fun S => symmDiff_symmDiff_cancel_right {i} S
      right_inv := fun S => symmDiff_symmDiff_cancel_right {i} S }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hee : symmDiff (symmDiff S {i}) {i} = S := symmDiff_symmDiff_cancel_right {i} S
  change CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
      (((if i ∈ symmDiff S {i} then 1 else -1) * t i *
        cliffordExpCoeff t x (symmDiff (symmDiff S {i}) {i})) •
        euclideanCliffordMonomial n (symmDiff S {i})) = _
  rw [hee, smul_comm, smul_eq_mul, ← neg_smul]
  congr 1
  by_cases hiS : i ∈ S
  · simp [Finset.mem_symmDiff, hiS]; ring
  · simp [Finset.mem_symmDiff, hiS]; ring


/-! ## The functions `L_{s₁…sₙ}(t, x₀)` and the expansion of `E(t, x)` -/

/-- **The function `L_{s₁…sₙ}(t, x₀)`** [BDS82, 15.4, p. 122]:
`e_S cosh(|t| x₀) + ∑ⱼ (−1)^{1−sⱼ} tⱼ eⱼ e_{S △ {j}} sinh(|t| x₀)/|t|`, with `cosh(|t| x₀)` and
`sinh(|t| x₀)/|t|` written as `C(|t|² x₀²)` and `x₀ S(|t|² x₀²)`, `C(z) = ∑ₖ zᵏ/(2k)!`,
`S(z) = ∑ₖ zᵏ/(2k + 1)!` (`coshSqrtSeries`, `sinhSqrtSeries`), which are smooth in `t` also at
`t = 0` (`cliffordExpL_eq`). -/
def cliffordExpL (t : EuclideanPoint n) (S : Finset (Fin n)) (x₀ : ℝ) :
    EuclideanCliffordAlgebra n :=
  coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) • euclideanCliffordMonomial n S +
    (x₀ * sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2)) • cliffordExpOdd t S

theorem cliffordExpOdd_zero (S : Finset (Fin n)) : cliffordExpOdd 0 S = 0 := by
  simp [cliffordExpOdd]

/-- `L_{s₁…sₙ}(t, x₀) = cosh(|t| x₀) e_S + sinh(|t| x₀)/|t| ∑ⱼ (−1)^{1−sⱼ} tⱼ eⱼ e_{S △ {j}}`, the
source's form, `sinh(0)/0` read as `0` at `t = 0` (where the sum vanishes). -/
theorem cliffordExpL_eq (t : EuclideanPoint n) (S : Finset (Fin n)) (x₀ : ℝ) :
    cliffordExpL t S x₀ =
      Real.cosh (√(∑ i, t i ^ 2) * x₀) • euclideanCliffordMonomial n S +
        (Real.sinh (√(∑ i, t i ^ 2) * x₀) / √(∑ i, t i ^ 2)) • cliffordExpOdd t S := by
  have hs : 0 ≤ ∑ i, t i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [cliffordExpL, coshSqrtSeries_mul_sq hs]
  rcases hs.lt_or_eq with hpos | hzero
  · rw [mul_sinhSqrtSeries_mul_sq hpos]
  · have ht : t = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (t i)).1 hzero.symm i
        (Finset.mem_univ _)
      simpa using this
    rw [ht, cliffordExpOdd_zero, smul_zero, smul_zero]

/-- **The expansion of the exponential function**
`E(t, x) = ∑_S H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ) L_{s₁…sₙ}(t, x₀)` [BDS82, 15.4, pp. 121–122], `t = 0`
included: from `E = C(|t|² x₀²) K − x₀ S(|t|² x₀²) D K` (`cliffordExp_eq_series`) and the
expansions of `K` and `−D K`. -/
theorem cliffordExp_eq_sum (t : EuclideanPoint n) (x₀ : ℝ) (x : EuclideanPoint n) :
    cliffordExp t (x₀, x) = ∑ S, cliffordExpCoeff t x S • cliffordExpL t S x₀ := by
  rw [cliffordExp_eq_series, cliffordExpBoundary_eq_sum, smoothDirac_cliffordExpBoundary_eq_sum,
    smul_neg, sub_neg_eq_add, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [cliffordExpL]
  module

/-- **The restriction to `x₀ = 0`** [BDS82, 15.4, p. 123]:
`E(t, x) = ∏ⱼ exp(tⱼxⱼeⱼ) = ∑_S H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ) e_S`. -/
theorem cliffordExp_zero_fst_eq_sum (t x : EuclideanPoint n) :
    cliffordExp t (0, x) = ∑ S, cliffordExpCoeff t x S • euclideanCliffordMonomial n S := by
  rw [cliffordExp_zero_fst, cliffordExpBoundary_eq_sum]

/-- **The coefficients `B_{s₁…sₙ}(t)`** [BDS82, 15.4, p. 122]:
`½ [e_S − ∑ⱼ eⱼ (tⱼ/|t|) (−1)^{1−sⱼ} e_{S △ {j}}]`. -/
def cliffordExpUpperCoeff (t : EuclideanPoint n) (S : Finset (Fin n)) :
    EuclideanCliffordAlgebra n :=
  (1 / 2 : ℝ) • (euclideanCliffordMonomial n S - (√(∑ i, t i ^ 2))⁻¹ • cliffordExpOdd t S)

/-- **The coefficients `A_{s₁…sₙ}(t)`** [BDS82, 15.4, p. 123]:
`½ [e_S + ∑ⱼ eⱼ (tⱼ/|t|) (−1)^{1−sⱼ} e_{S △ {j}}]`. -/
def cliffordExpLowerCoeff (t : EuclideanPoint n) (S : Finset (Fin n)) :
    EuclideanCliffordAlgebra n :=
  (1 / 2 : ℝ) • (euclideanCliffordMonomial n S + (√(∑ i, t i ^ 2))⁻¹ • cliffordExpOdd t S)

/-- **The upper part** `E₂(t, x) = B(t, x) e^{−|t| x₀}` with
`B(t, x) = ∑_S H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ) B_{s₁…sₙ}(t)` [BDS82, 15.4, pp. 122–123]. -/
theorem cliffordExpUpper_eq_sum (t : EuclideanPoint n) (x₀ : ℝ) (x : EuclideanPoint n) :
    cliffordExpUpper t (x₀, x) = Real.exp (-(√(∑ i, t i ^ 2) * x₀)) •
      ∑ S, cliffordExpCoeff t x S • cliffordExpUpperCoeff t S := by
  rw [cliffordExpUpper, cliffordExpBoundary_eq_sum, smoothDirac_cliffordExpBoundary_eq_sum]
  congr 1
  rw [smul_neg, ← sub_eq_add_neg, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [cliffordExpUpperCoeff]
  module

/-- **The lower part** `E₁(t, x) = A(t, x) e^{|t| x₀}` with
`−A(t, x) = ∑_S H_{s₁}(t₁x₁)⋯H_{sₙ}(tₙxₙ) A_{s₁…sₙ}(t)` [BDS82, 15.4, pp. 122–123]. -/
theorem cliffordExpLower_eq_sum (t : EuclideanPoint n) (x₀ : ℝ) (x : EuclideanPoint n) :
    cliffordExpLower t (x₀, x) = -(Real.exp (√(∑ i, t i ^ 2) * x₀) •
      ∑ S, cliffordExpCoeff t x S • cliffordExpLowerCoeff t S) := by
  rw [cliffordExpLower, cliffordExpBoundary_eq_sum, smoothDirac_cliffordExpBoundary_eq_sum,
    ← smul_neg]
  congr 1
  rw [smul_neg, sub_neg_eq_add, Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [cliffordExpLowerCoeff]
  module

/-! ## The estimates on `L_{s₁…sₙ}` -/

/-- `t ↦ ∑ⱼ (−1)^{1−sⱼ} tⱼ eⱼ e_{S △ {j}}` in coordinates, a continuous linear map. -/
def cliffordExpOddCLM (S : Finset (Fin n)) :
    EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
  ∑ j, (if j ∈ S then 1 else -1 : ℝ) •
    (ContinuousLinearMap.proj j : EuclideanPoint n →L[ℝ] ℝ).smulRight
      (euclideanCliffordCoordinateEquiv n
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) *
          euclideanCliffordMonomial n (symmDiff S {j})))

theorem cliffordExpOddCLM_apply (S : Finset (Fin n)) (t : EuclideanPoint n) :
    cliffordExpOddCLM S t = euclideanCliffordCoordinateEquiv n (cliffordExpOdd t S) := by
  simp only [cliffordExpOddCLM, cliffordExpOdd, map_sum, map_smul, FunLike.coe_sum,
    Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_smul]

/-- `L_{s₁…sₙ}(t, x₀)` in coordinates. -/
theorem cliffordExpL_coord (S : Finset (Fin n)) (x₀ : ℝ) (t : EuclideanPoint n) :
    euclideanCliffordCoordinateEquiv n (cliffordExpL t S x₀) =
      coshSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2) •
          euclideanCliffordCoordinateEquiv n (euclideanCliffordMonomial n S) +
        (x₀ * sinhSqrtSeries ((∑ i, t i ^ 2) * x₀ ^ 2)) • cliffordExpOddCLM S t := by
  rw [cliffordExpL, map_add, map_smul, map_smul, cliffordExpOddCLM_apply]

/-- **`L_{s₁…sₙ}` is smooth in `(t, x₀) ∈ ℝⁿ × ℝ`** [BDS82, 15.4, p. 122] (the source: analytic). -/
theorem contDiff_cliffordExpL (S : Finset (Fin n)) :
    ContDiff ℝ ∞ fun p : EuclideanPoint n × ℝ =>
      euclideanCliffordCoordinateEquiv n (cliffordExpL p.1 S p.2) := by
  have hq : ContDiff ℝ ∞ fun p : EuclideanPoint n × ℝ => (∑ i, p.1 i ^ 2) * p.2 ^ 2 :=
    (ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_fst).pow 2).mul
      (contDiff_snd.pow 2)
  simp only [cliffordExpL_coord]
  exact ((contDiff_coshSqrtSeries.comp hq).smul contDiff_const).add
    ((contDiff_snd.mul (contDiff_sinhSqrtSeries.comp hq)).smul
      ((cliffordExpOddCLM S).contDiff.comp contDiff_fst))

/-- The constant `C_{s₁…sₙ, t, N}` of the estimate,
`4ᴺ N!² e (n + 1)ᴺ (1 + ‖t‖)^{2N} (|e_S| + ‖t ↦ ∑ⱼ ± tⱼ eⱼ e_{S △ {j}}‖ (1 + ‖t‖))`, `‖t‖` the
sup norm. -/
def cliffordExpLBound (S : Finset (Fin n)) (N : ℕ) (t : EuclideanPoint n) : ℝ :=
  4 ^ N * N ! ^ 2 * Real.exp 1 * (n + 1) ^ N * (1 + ‖t‖) ^ (2 * N) *
    (‖euclideanCliffordCoordinateEquiv n (euclideanCliffordMonomial n S)‖ +
      ‖cliffordExpOddCLM S‖ * (1 + ‖t‖))

theorem continuous_cliffordExpLBound (S : Finset (Fin n)) (N : ℕ) :
    Continuous (cliffordExpLBound S N) := by
  unfold cliffordExpLBound
  fun_prop

theorem cliffordExpLBound_nonneg (S : Finset (Fin n)) (N : ℕ) (t : EuclideanPoint n) :
    0 ≤ cliffordExpLBound S N t := by
  unfold cliffordExpLBound
  positivity

/-- `e^{√(|t|² x₀² + 1)} ≤ e · e^{|t| |x₀|}`. -/
theorem exp_sqrt_sqNorm_mul_add_one_le (t : EuclideanPoint n) (x₀ : ℝ) :
    Real.exp √((∑ i, t i ^ 2) * x₀ ^ 2 + 1) ≤
      Real.exp 1 * Real.exp (√(∑ i, t i ^ 2) * |x₀|) := by
  have hs : 0 ≤ ∑ i, t i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have he : √((∑ i, t i ^ 2) * x₀ ^ 2) = √(∑ i, t i ^ 2) * |x₀| := by
    rw [Real.sqrt_mul hs, Real.sqrt_sq_eq_abs]
  have hle : √((∑ i, t i ^ 2) * x₀ ^ 2 + 1) ≤ √((∑ i, t i ^ 2) * x₀ ^ 2) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt (mul_nonneg hs (sq_nonneg x₀))
    nlinarith [Real.sqrt_nonneg ((∑ i, t i ^ 2) * x₀ ^ 2)]
  rw [← Real.exp_add, ← he, add_comm (1 : ℝ)]
  exact Real.exp_le_exp.2 (by linarith)

/-- **The estimates on `L_{s₁…sₙ}`** [BDS82, 15.4, p. 122]: for every order `N` of
differentiation in `t`,
`‖D_t^N L_{s₁…sₙ}(t, x₀)‖ ≤ C_{s₁…sₙ, t, N} e^{|t| |x₀|} (1 + x₀²)^{N+1}`, the constant continuous
in `t` (`continuous_cliffordExpLBound`); `k = N + 1`. -/
theorem norm_iteratedFDeriv_cliffordExpL_le (S : Finset (Fin n)) (N : ℕ) (x₀ : ℝ)
    (t : EuclideanPoint n) :
    ‖iteratedFDeriv ℝ N (fun t => euclideanCliffordCoordinateEquiv n (cliffordExpL t S x₀)) t‖ ≤
      cliffordExpLBound S N t * Real.exp (√(∑ i, t i ^ 2) * |x₀|) * (1 + x₀ ^ 2) ^ (N + 1) := by
  set q : EuclideanPoint n → ℝ := fun y => (∑ i, y i ^ 2) * x₀ ^ 2 with hq_def
  have hq : ContDiff ℝ ∞ q :=
    (ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).pow 2).mul contDiff_const
  set v := euclideanCliffordCoordinateEquiv n (euclideanCliffordMonomial n S)
  set Λ := cliffordExpOddCLM S
  set X : ℝ := (n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2 with hX_def
  set M : ℝ := N ! * (N ! * Real.exp √((∑ i, t i ^ 2) * x₀ ^ 2 + 1)) * (2 * X) ^ N with hM_def
  have hX : 1 ≤ 2 * X := by
    have h1 : (1 : ℝ) ≤ n + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h2 : (1 : ℝ) ≤ x₀ ^ 2 + 1 := by nlinarith [sq_nonneg x₀]
    have h3 : (1 : ℝ) ≤ (‖t‖ + 1) ^ 2 := by nlinarith [norm_nonneg t]
    have h4 : (1 : ℝ) * 1 * 1 ≤ (n + 1) * (x₀ ^ 2 + 1) * (‖t‖ + 1) ^ 2 := by gcongr
    linarith
  -- the derivatives of `C(|t|² x₀²)` and `S(|t|² x₀²)`, by Faà di Bruno
  have hser : ∀ {c : ℕ → ℝ}, (∀ k, |c k| ≤ (((2 * k).factorial : ℝ))⁻¹) → ∀ i ≤ N,
      ‖iteratedFDeriv ℝ i (fun y : EuclideanPoint n =>
        FormalMultilinearSeries.ofScalarsSum (E := ℝ) c (q y)) t‖ ≤ M := by
    intro c hc i hi
    refine (norm_iteratedFDeriv_ofScalarsSum_sqNorm_le hc x₀ i t).trans ?_
    have hfi : (i ! : ℝ) ≤ N ! := by exact_mod_cast Nat.factorial_le hi
    have hpow : (2 * X) ^ i ≤ (2 * X) ^ N := pow_le_pow_right₀ hX hi
    rw [hM_def]
    gcongr
  have hcC : ∀ k, |(((2 * k).factorial : ℝ))⁻¹| ≤ (((2 * k).factorial : ℝ))⁻¹ := fun k => by
    rw [abs_of_nonneg (by positivity)]
  have hcS : ∀ k, |(((2 * k + 1).factorial : ℝ))⁻¹| ≤ (((2 * k).factorial : ℝ))⁻¹ := fun k => by
    rw [abs_of_nonneg (by positivity)]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (by omega))
  have hφ0 : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun y => coshSqrtSeries (q y)) t‖ ≤ M :=
    hser hcC
  have hφ1 : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun y => x₀ * sinhSqrtSeries (q y)) t‖ ≤
      |x₀| * M := by
    intro i hi
    have hs : ContDiff ℝ ∞ fun y => sinhSqrtSeries (q y) := contDiff_sinhSqrtSeries.comp hq
    change ‖iteratedFDeriv ℝ i (fun y => x₀ • sinhSqrtSeries (q y)) t‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hs.contDiffAt.of_le (mod_cast le_top)), norm_smul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hser hcS i hi) (abs_nonneg x₀)
  have hv : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun _ : EuclideanPoint n => v) t‖ ≤ ‖v‖ := by
    intro i _
    rcases i with _ | i
    · rw [norm_iteratedFDeriv_zero]
    · rw [iteratedFDeriv_const_of_ne (by omega)]
      simp
  have hΛ : ∀ i ≤ N, ‖iteratedFDeriv ℝ i (fun y => Λ y) t‖ ≤ ‖Λ‖ * (1 + ‖t‖) := fun i _ =>
    (norm_iteratedFDeriv_continuousLinearMap_le Λ i t).trans (by
      nlinarith [Λ.le_opNorm t, norm_nonneg Λ])
  have hP0 : ContDiff ℝ ∞ fun y => coshSqrtSeries (q y) • v :=
    (contDiff_coshSqrtSeries.comp hq).smul contDiff_const
  have hP1 : ContDiff ℝ ∞ fun y => (x₀ * sinhSqrtSeries (q y)) • Λ y :=
    (contDiff_const.mul (contDiff_sinhSqrtSeries.comp hq)).smul Λ.contDiff
  have hfun : (fun y => euclideanCliffordCoordinateEquiv n (cliffordExpL y S x₀)) =
      (fun y => coshSqrtSeries (q y) • v) + fun y => (x₀ * sinhSqrtSeries (q y)) • Λ y :=
    funext fun y => cliffordExpL_coord S x₀ y
  rw [hfun, iteratedFDeriv_add_apply (hP0.contDiffAt.of_le (mod_cast le_top))
    (hP1.contDiffAt.of_le (mod_cast le_top))]
  have h0 := norm_iteratedFDeriv_smul_le_of_le (contDiff_coshSqrtSeries.comp hq)
    contDiff_const t N hφ0 hv
  have h1 := norm_iteratedFDeriv_smul_le_of_le
    (contDiff_const.mul (contDiff_sinhSqrtSeries.comp hq)) Λ.contDiff t N hφ1 hΛ
  have hexp := exp_sqrt_sqNorm_mul_add_one_le t x₀
  have hx1 : (1 : ℝ) ≤ 1 + x₀ ^ 2 := by nlinarith [sq_nonneg x₀]
  have hM : M ≤ N ! ^ 2 * 2 ^ N * (n + 1) ^ N * (1 + ‖t‖) ^ (2 * N) * Real.exp 1 *
      Real.exp (√(∑ i, t i ^ 2) * |x₀|) * (1 + x₀ ^ 2) ^ N := by
    have hXN : (2 * X) ^ N =
        2 ^ N * (n + 1) ^ N * (1 + x₀ ^ 2) ^ N * (1 + ‖t‖) ^ (2 * N) := by
      rw [hX_def, mul_pow, mul_pow, mul_pow, ← pow_mul, add_comm (x₀ ^ 2), add_comm ‖t‖]
      ring
    rw [hM_def, hXN]
    calc (N ! : ℝ) * (N ! * Real.exp √((∑ i, t i ^ 2) * x₀ ^ 2 + 1)) *
          (2 ^ N * (n + 1) ^ N * (1 + x₀ ^ 2) ^ N * (1 + ‖t‖) ^ (2 * N))
        = N ! ^ 2 * 2 ^ N * (n + 1) ^ N * (1 + ‖t‖) ^ (2 * N) * (1 + x₀ ^ 2) ^ N *
            Real.exp √((∑ i, t i ^ 2) * x₀ ^ 2 + 1) := by ring
      _ ≤ N ! ^ 2 * 2 ^ N * (n + 1) ^ N * (1 + ‖t‖) ^ (2 * N) * (1 + x₀ ^ 2) ^ N *
            (Real.exp 1 * Real.exp (√(∑ i, t i ^ 2) * |x₀|)) := by gcongr
      _ = _ := by ring
  have hM0 : 0 ≤ M := by rw [hM_def]; positivity
  calc ‖iteratedFDeriv ℝ N (fun y => coshSqrtSeries (q y) • v) t +
        iteratedFDeriv ℝ N (fun y => (x₀ * sinhSqrtSeries (q y)) • Λ y) t‖
      ≤ 2 ^ N * M * ‖v‖ + 2 ^ N * (|x₀| * M) * (‖Λ‖ * (1 + ‖t‖)) :=
        (norm_add_le _ _).trans (add_le_add h0 h1)
    _ = 2 ^ N * M * (‖v‖ + |x₀| * (‖Λ‖ * (1 + ‖t‖))) := by ring
    _ ≤ 2 ^ N * (N ! ^ 2 * 2 ^ N * (n + 1) ^ N * (1 + ‖t‖) ^ (2 * N) * Real.exp 1 *
          Real.exp (√(∑ i, t i ^ 2) * |x₀|) * (1 + x₀ ^ 2) ^ N) *
          ((‖v‖ + ‖Λ‖ * (1 + ‖t‖)) * (1 + x₀ ^ 2)) := by
        gcongr
        calc ‖v‖ + |x₀| * (‖Λ‖ * (1 + ‖t‖))
            ≤ ‖v‖ * (1 + x₀ ^ 2) + (1 + x₀ ^ 2) * (‖Λ‖ * (1 + ‖t‖)) := by
              gcongr
              · nlinarith [norm_nonneg v]
              · nlinarith [abs_nonneg x₀, sq_abs x₀, sq_nonneg (|x₀| - 1)]
          _ = (‖v‖ + ‖Λ‖ * (1 + ‖t‖)) * (1 + x₀ ^ 2) := by ring
    _ = cliffordExpLBound S N t * Real.exp (√(∑ i, t i ^ 2) * |x₀|) * (1 + x₀ ^ 2) ^ (N + 1) := by
        rw [cliffordExpLBound, pow_succ, show (4 : ℝ) ^ N = 2 ^ N * 2 ^ N by
          rw [← mul_pow]; norm_num]
        ring

/-- **The estimates on `L_{s₁…sₙ}` in the source's form** [BDS82, 15.4, p. 122]: for every order
`N` there are `k ∈ ℕ` and `C > 0` depending continuously on `t` with
`‖D_t^N L_{s₁…sₙ}(t, x₀)‖ ≤ C(t) e^{|t| |x₀|} (1 + x₀²)ᵏ`. -/
theorem exists_norm_iteratedFDeriv_cliffordExpL_le (S : Finset (Fin n)) (N : ℕ) :
    ∃ k : ℕ, ∃ C : EuclideanPoint n → ℝ, Continuous C ∧ (∀ t, 0 < C t) ∧
      ∀ t x₀, ‖iteratedFDeriv ℝ N
          (fun t => euclideanCliffordCoordinateEquiv n (cliffordExpL t S x₀)) t‖ ≤
        C t * Real.exp (√(∑ i, t i ^ 2) * |x₀|) * (1 + x₀ ^ 2) ^ k := by
  refine ⟨N + 1, fun t => cliffordExpLBound S N t + 1,
    (continuous_cliffordExpLBound S N).add continuous_const,
    fun t => by have := cliffordExpLBound_nonneg S N t; linarith, fun t x₀ => ?_⟩
  refine (norm_iteratedFDeriv_cliffordExpL_le S N x₀ t).trans ?_
  gcongr
  linarith

/-- **The partial derivatives `∂_t^β L_{s₁…sₙ}`** [BDS82, 15.4, p. 122]: the `N`-th derivative
evaluated on standard basis vectors `e_{w₁}, …, e_{w_N}` obeys the same estimate. -/
theorem norm_iteratedFDeriv_cliffordExpL_single_le (S : Finset (Fin n)) {N : ℕ}
    (w : Fin N → Fin n) (x₀ : ℝ) (t : EuclideanPoint n) :
    ‖iteratedFDeriv ℝ N (fun t => euclideanCliffordCoordinateEquiv n (cliffordExpL t S x₀)) t
        (fun k => Pi.single (w k) 1)‖ ≤
      cliffordExpLBound S N t * Real.exp (√(∑ i, t i ^ 2) * |x₀|) * (1 + x₀ ^ 2) ^ (N + 1) := by
  refine ((iteratedFDeriv ℝ N
    (fun t => euclideanCliffordCoordinateEquiv n (cliffordExpL t S x₀)) t).le_opNorm _).trans ?_
  have hp : ∏ k, ‖(Pi.single (w k) (1 : ℝ) : EuclideanPoint n)‖ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun k _ => ?_
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Pi.single_apply]
    split_ifs <;> simp
  calc _ ≤ ‖iteratedFDeriv ℝ N
        (fun t => euclideanCliffordCoordinateEquiv n (cliffordExpL t S x₀)) t‖ * 1 :=
        mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact norm_iteratedFDeriv_cliffordExpL_le S N x₀ t

end Expansion

end CliffordAnalysis
