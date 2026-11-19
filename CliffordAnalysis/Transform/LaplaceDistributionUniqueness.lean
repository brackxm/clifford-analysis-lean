/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceDistributionBoundary
public import CliffordAnalysis.Transform.SmoothFunctionSeminorms

/-!
# The Laplace transform determines the tempered distribution

[BDS82, 31.12, pp. 259–260]: given `f` monogenic on `ℝ^{m+1}_≠` with the growth of 31.9, "there
exists a unique tempered `A`-distribution `T ∈ S*_(1)(ℝᵐ; A)` such that `T` is zero in
`B̊(0, R)` and `LT = f`". Here the uniqueness, in the finite-order reading: a `T` vanishing in
`B̊(0, R)` whose Laplace transform vanishes on `x₀ ≠ 0` is zero on `S`.

* `cliffordCoordinateMulι_eq_cliffordMulCoord`, `apply_cliffordMulCoord_list_prod`,
  `apply_cliffordMulCoord` — `T` commuting with the left multiplications by the generators
  commutes with those by all Clifford numbers, the basis elements being products of generators;
* `boundaryFourierRight_eq_sum`, `apply_boundaryFourierRight_eq_zero` — the right transform
  `vF = ∫ v(t) E(t, ·) dt` [BDS82, 30.5, p. 247] of a Clifford test function is `∑_S e_S (v_S F)`,
  so `T` vanishes on it when it vanishes on the transforms `φF` of real test functions;
* `IsRapidlyDecreasing.weight_mul_norm_coordPartialWord_le`,
  `IsRapidlyDecreasing.sq_weight_mul_norm_iteratedFDeriv_le`,
  `IsRapidlyDecreasing.weight_mul_norm_iteratedFDeriv_le` — the tempered estimate of order `k` is
  bounded by the seminorm `p_k` of `S` [BDS82, 5.2, p. 32];
* `norm_coordPartialWord_le_norm_iteratedFDeriv`, `rapidlyDecreasingSeminorm_smul_le` — **test
  functions are dense in `S`**: for `f` with bounded derivatives vanishing on `|t| < r`,
  `p_k(f v) ≤ C p_{k+1}(v) / (1 + r²)`, so `χ(·/m) v → v` in `S`;
* `eq_zero_of_cliffordLaplaceDist_eq_zero` — **the uniqueness of 31.12**: for `T` tempered of
  order `k`, vanishing in `B̊(0, R)` and commuting with the left multiplications by `e₁, …, eₙ`,
  `LT = 0` on `x₀ ≠ 0` gives `T w = 0` for every rapidly decreasing `w`. By 31.11
  (`tendsto_integral_smul_cliffordLaplaceDist_jump_of_vanish`) `⟨T, φF⟩ = 0`; every `w ∈ S` is
  `vF` with `v = wF⁻¹ ∈ S`; `v_m = χ(·/m) v → v` in `S` and the right transform is continuous on
  `S` (`tendsto_rapidlyDecreasingSeminorm_boundaryFourierRight_sub`), so
  `T w = lim T(v_m F) = 0`.

## Deviations from the source

* The source proves uniqueness and existence together through the boundary values in `S*`
  [BDS82, 26.8] and the bijectivity of `F` on `S*`; only the uniqueness is formalized here, on
  `S`, for `T` a tempered functional of finite order. The existence of `T` with `LT = f` is not
  formalized.
* The source's left `A`-linearity is used as commutation with the left multiplications by the
  generators. Through it `T` vanishes on the right transforms of Clifford test functions, the
  Clifford values of a test function multiplying the kernel `E` on the left.
* The density of test functions in `S` is proved only for the cut-offs `χ(·/m) v`, the form used
  here (`Transform/SmoothFunctionSeminorms.lean` records the inclusions it bears on).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n

/-! ## Left linearity from the generators -/

section LeftLinear

variable {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
  {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
  (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
    ContDiff ℝ ∞ w →
      T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
include hmul

omit hmul in
theorem cliffordCoordinateMulι_eq_cliffordMulCoord (j : Fin n)
    (a : EuclideanCliffordCoordinates n) :
    cliffordCoordinateMulι j a =
      𝕄 (𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))) a := by
  simp [cliffordCoordinateMulι, cliffordMulCoord_apply_coords]

/-- **`T` commutes with the left multiplication by a product of generators**. -/
theorem apply_cliffordMulCoord_list_prod (L : List (Fin n)) :
    ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w →
      T (fun t => 𝕄 (𝔈 (L.map fun i =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod) (w t)) =
        𝕄 (𝔈 (L.map fun i =>
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod) (T w) := by
  induction L with
  | nil =>
    intro w _
    simp [cliffordMulCoord_apply_coords]
  | cons i L ih =>
    intro w hw
    have hstep : ∀ a : EuclideanCliffordCoordinates n,
        𝕄 (𝔈 ((i :: L).map fun i =>
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod) a =
        cliffordCoordinateMulι i (𝕄 (𝔈 (L.map fun i =>
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod) a) :=
      fun a => by
        simp [cliffordCoordinateMulι, cliffordMulCoord_apply_coords, mul_assoc]
    simp_rw [hstep]
    rw [hmul i (fun t => 𝕄 (𝔈 (L.map fun i =>
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod) (w t))
      ((𝕄 _).contDiff.comp hw), ih w hw]

/-- **`T` commutes with the left multiplications by all Clifford numbers**: the basis elements are
products of generators (`euclideanCliffordBasis_eq_monomial`), and `T` is linear. -/
theorem apply_cliffordMulCoord (hT : IsTemperedFunctional T k C)
    (c : EuclideanCliffordCoordinates n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w) :
    T (fun t => 𝕄 c (w t)) = 𝕄 c (T w) := by
  have hc : c = ∑ S, c S • 𝔈 (euclideanCliffordMonomial n S) := by
    simp_rw [← euclideanCliffordBasis_eq_monomial]
    funext D
    simp [euclideanCliffordCoordinateEquiv, Pi.single_apply]
  have hS : ∀ S : Finset (Fin n), T (fun t => 𝕄 (𝔈 (euclideanCliffordMonomial n S)) (w t)) =
      𝕄 (𝔈 (euclideanCliffordMonomial n S)) (T w) := fun S => by
    have h := apply_cliffordMulCoord_list_prod hmul S.sort w hw
    rwa [← euclideanCliffordMonomial] at h
  have hfun : (fun t => 𝕄 c (w t)) =
      ∑ S, c S • fun t => 𝕄 (𝔈 (euclideanCliffordMonomial n S)) (w t) := funext fun t => by
    conv_lhs => rw [hc]
    simp [map_sum, map_smul, Finset.sum_apply]
  have hsm : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))), ContDiff ℝ ∞
      (c S • fun t => 𝕄 (𝔈 (euclideanCliffordMonomial n S)) (w t)) := fun S _ =>
    ((𝕄 (𝔈 (euclideanCliffordMonomial n S))).contDiff.comp hw).const_smul (c S)
  rw [hfun, IsTemperedFunctional.map_sum hT _ hsm]
  conv_rhs => rw [hc]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hT.map_smul (c S) (w := fun t => 𝕄 (𝔈 (euclideanCliffordMonomial n S)) (w t))
    ((𝕄 (𝔈 (euclideanCliffordMonomial n S))).contDiff.comp hw), hS]

end LeftLinear

/-! ## `T` vanishes on the right transforms of test functions -/

/-- **The right transform splits into scalar transforms**: `vF = ∑_S e_S (v_S F)`, the Clifford
values of `v` on the left of the kernel, `v = ∑_S v_S e_S`. -/
theorem boundaryFourierRight_eq_sum {v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hv : Continuous v) (hvc : HasCompactSupport v) :
    boundaryFourierRight v = ∑ S, fun x =>
      𝕄 (Pi.single S 1) (boundaryFourierScalar (fun t => v t S) x) := funext fun x => by
  rw [Finset.sum_apply]
  unfold boundaryFourierRight boundaryFourierScalar
  have hvS : ∀ S : Finset (Fin n), Continuous fun t => v t S := fun S =>
    (continuous_apply S).comp hv
  have hint : ∀ S : Finset (Fin n), Integrable fun t =>
      v t S • 𝔈 (cliffordExpBoundary t x) := fun S =>
    ((hvS S).smul (continuous_cliffordExpBoundary_left x)).integrable_of_hasCompactSupport
      (hvc.mono fun t ht h0 => ht (by simp [h0]))
  have hpt : ∀ t, 𝕄 (v t) (𝔈 (cliffordExpBoundary t x)) =
      ∑ S, 𝕄 (Pi.single S 1) (v t S • 𝔈 (cliffordExpBoundary t x)) := fun t => by
    conv_lhs => rw [← Finset.univ_sum_single (v t)]
    rw [map_sum, sum_apply]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, show Pi.single S (v t S) = v t S • (Pi.single S 1 :
      EuclideanCliffordCoordinates n) by rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul,
      smul_apply]
  simp_rw [hpt]
  rw [integral_finsetSum _ fun S _ => (𝕄 (Pi.single S 1)).integrable_comp (hint S)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [(𝕄 (Pi.single S 1)).integral_comp_comm (hint S)]
  simp_rw [cliffordExpBoundary_comm _ x]

/-- **`T` vanishes on the right transforms of Clifford test functions** when it vanishes on the
transforms of the real ones and commutes with the left multiplications by the generators. -/
theorem apply_boundaryFourierRight_eq_zero
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    (h0 : ∀ φ : EuclideanPoint n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      T (boundaryFourierScalar φ) = 0)
    {v : EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : ContDiff ℝ ∞ v)
    (hvc : HasCompactSupport v) : T (boundaryFourierRight v) = 0 := by
  have hvS : ∀ S : Finset (Fin n), ContDiff ℝ ∞ fun t => v t S := fun S =>
    (contDiff_apply ℝ (fun _ => ℝ) S).comp hv
  have hvSc : ∀ S : Finset (Fin n), HasCompactSupport fun t => v t S := fun S =>
    hvc.comp_left (g := fun a : EuclideanCliffordCoordinates n => a S) rfl
  have hΨ : ∀ S : Finset (Fin n), ContDiff ℝ ∞ (boundaryFourierScalar fun t => v t S) :=
    fun S => (isRapidlyDecreasing_boundaryFourierScalar (hvS S) (hvSc S)).1
  rw [boundaryFourierRight_eq_sum hv.continuous hvc,
    IsTemperedFunctional.map_sum hT (w := fun S x =>
      𝕄 (Pi.single S 1) (boundaryFourierScalar (fun t => v t S) x)) _
      fun S _ => (𝕄 (Pi.single S 1)).contDiff.comp (hΨ S)]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [apply_cliffordMulCoord hmul hT (Pi.single S 1) (hΨ S), h0 _ (hvS S) (hvSc S), map_zero]

/-! ## The seminorms of `S` and the tempered estimate -/

theorem IsRapidlyDecreasing.weight_mul_norm_coordPartialWord_le
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : IsRapidlyDecreasing u)
    {k : ℕ} {A : List (Fin n)} (hA : A.length ≤ k) (x : EuclideanPoint n) :
    (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A u x‖ ≤
      rapidlyDecreasingSeminorm k u := by
  have hbdd : BddAbove (Set.range fun x : EuclideanPoint n =>
      (listsUpTo n k).sup' ⟨[], nil_mem_listsUpTo k⟩
        fun A => (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A u x‖) :=
    ⟨_, by
      rintro _ ⟨y, rfl⟩
      exact Finset.sup'_le _ _ fun _ hA => hu.weight_mul_norm_le hA y⟩
  exact (Finset.le_sup' (fun A => (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A u x‖)
    (mem_listsUpTo.2 hA)).trans (le_ciSup hbdd x)

/-- **The weighted derivatives are bounded by the seminorm `p_k`** [BDS82, 5.2, p. 32]:
`(1 + ∑ xᵢ²)^k ‖D^j u(x)‖ ≤ nʲ p_k(u)` for `j ≤ k`. -/
theorem IsRapidlyDecreasing.sq_weight_mul_norm_iteratedFDeriv_le
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : IsRapidlyDecreasing u)
    {k j : ℕ} (hj : j ≤ k) (x : EuclideanPoint n) :
    (1 + ∑ i, x i ^ 2) ^ k * ‖iteratedFDeriv ℝ j u x‖ ≤
      (Fintype.card (Fin j → Fin n)) * rapidlyDecreasingSeminorm k u := by
  have hq : 0 ≤ (1 + ∑ i, x i ^ 2) ^ k := by positivity
  calc (1 + ∑ i, x i ^ 2) ^ k * ‖iteratedFDeriv ℝ j u x‖
      ≤ (1 + ∑ i, x i ^ 2) ^ k * ∑ ι : Fin j → Fin n,
          ‖iteratedFDeriv ℝ j u x (fun m => standardBasisVector (ι m))‖ :=
        mul_le_mul_of_nonneg_left (norm_le_sum_apply_standardBasisVector _) hq
    _ = ∑ ι : Fin j → Fin n, (1 + ∑ i, x i ^ 2) ^ k *
          ‖iteratedFDeriv ℝ j u x (fun m => standardBasisVector (ι m))‖ := Finset.mul_sum _ _ _
    _ ≤ ∑ _ι : Fin j → Fin n, rapidlyDecreasingSeminorm k u := Finset.sum_le_sum fun ι _ => by
        rw [iteratedFDeriv_apply_standardBasisVector hu.1 j ι x]
        exact hu.weight_mul_norm_coordPartialWord_le (A := List.ofFn ι) (by simpa using hj) x
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The tempered estimate by `p_k`**: `(1 + ‖x‖)^k ‖D^j u(x)‖ ≤ 2^k nʲ p_k(u)`. -/
theorem IsRapidlyDecreasing.weight_mul_norm_iteratedFDeriv_le
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : IsRapidlyDecreasing u)
    {k j : ℕ} (hj : j ≤ k) (x : EuclideanPoint n) :
    (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ j u x‖ ≤
      2 ^ k * ((Fintype.card (Fin j → Fin n)) * rapidlyDecreasingSeminorm k u) := by
  have hwt : (1 + ‖x‖) ^ k ≤ 2 ^ k * (1 + ∑ i, x i ^ 2) ^ k := by
    have hq : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    nlinarith [sq_nonneg (‖x‖ - 1), norm_le_euclideanNorm x, (sq_euclideanNorm x).trans (euclideanNormSq.eq_1 x), norm_nonneg x]
  calc _ ≤ 2 ^ k * (1 + ∑ i, x i ^ 2) ^ k * ‖iteratedFDeriv ℝ j u x‖ := by gcongr
    _ = 2 ^ k * ((1 + ∑ i, x i ^ 2) ^ k * ‖iteratedFDeriv ℝ j u x‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu.sq_weight_mul_norm_iteratedFDeriv_le hj x)
        (by positivity)

/-! ## Test functions are dense in `S` -/

/-- The coordinate derivatives are bounded by the iterated derivative. -/
theorem norm_coordPartialWord_le_norm_iteratedFDeriv
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : ContDiff ℝ ∞ u)
    (A : List (Fin n)) (x : EuclideanPoint n) :
    ‖coordPartialWord A u x‖ ≤ ‖iteratedFDeriv ℝ A.length u x‖ := by
  have h := iteratedFDeriv_apply_standardBasisVector hu A.length A.get x
  rw [List.ofFn_get] at h
  change ‖A.foldr (fun i h => fun x => lineDeriv ℝ h x (standardBasisVector i)) u x‖ ≤ _
  rw [← h]
  refine ((iteratedFDeriv ℝ A.length u x).le_opNorm _).trans ?_
  have hp : ∏ m : Fin A.length, ‖standardBasisVector (n := n) (A.get m)‖ ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun m _ =>
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
        simp only [standardBasisVector, Pi.single_apply]
        split_ifs <;> simp
  exact (mul_le_mul_of_nonneg_left hp (norm_nonneg _)).trans_eq (mul_one _)

@[deprecated (since := "2026-11-18")]
alias norm_iterLineDeriv_le_norm_iteratedFDeriv := norm_coordPartialWord_le_norm_iteratedFDeriv

/-- **The seminorms of `f v` for `f` vanishing on a ball**: if `f` is smooth with derivatives of
order `≤ k` bounded by `B` and `f = 0` on `|t| < r`, `r ≥ 0`, then
`p_k(f v) ≤ 2^k B (∑_{l ≤ k+1} n^l) p_{k+1}(v) / (1 + r²)`. -/
theorem rapidlyDecreasingSeminorm_smul_le {f : EuclideanPoint n → ℝ} (hf : ContDiff ℝ ∞ f)
    {k : ℕ} {B : ℝ} (hB : ∀ i ≤ k, ∀ t, ‖iteratedFDeriv ℝ i f t‖ ≤ B) {r : ℝ} (hr : 0 ≤ r)
    (hf0 : ∀ t, euclideanNorm t < r → f t = 0)
    {v : EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : IsRapidlyDecreasing v) :
    rapidlyDecreasingSeminorm k (fun t => f t • v t) ≤
      2 ^ k * B * ((∑ l ∈ Finset.range (k + 2), (Fintype.card (Fin l → Fin n) : ℝ)) *
        rapidlyDecreasingSeminorm (k + 1) v) / (1 + r ^ 2) := by
  set Cv : ℝ := (∑ l ∈ Finset.range (k + 2), (Fintype.card (Fin l → Fin n) : ℝ)) *
    rapidlyDecreasingSeminorm (k + 1) v
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 0)
  have hCv : 0 ≤ Cv := mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
    (rapidlyDecreasingSeminorm_nonneg _ _)
  have hRHS : 0 ≤ 2 ^ k * B * Cv / (1 + r ^ 2) := by positivity
  have hfv : ContDiff ℝ ∞ fun t => f t • v t := hf.smul hv.1
  have hmain : ∀ j ≤ k, ∀ x : EuclideanPoint n, (1 + ∑ i, x i ^ 2) ^ k *
      ‖iteratedFDeriv ℝ j (fun t => f t • v t) x‖ ≤ 2 ^ k * B * Cv / (1 + r ^ 2) := fun j hj x => by
    by_cases hx : r ≤ euclideanNorm x
    · have hq : 0 < 1 + ∑ i, x i ^ 2 := by positivity
      have hW : 0 < (1 + ∑ i, x i ^ 2) ^ (k + 1) := by positivity
      have hbv : ∀ l ≤ j, ‖iteratedFDeriv ℝ l v x‖ ≤ Cv / (1 + ∑ i, x i ^ 2) ^ (k + 1) :=
        fun l hl => by
          rw [le_div_iff₀ hW, mul_comm]
          refine (hv.sq_weight_mul_norm_iteratedFDeriv_le (k := k + 1) (by omega) x).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (rapidlyDecreasingSeminorm_nonneg _ _)
          exact Finset.single_le_sum (f := fun l => (Fintype.card (Fin l → Fin n) : ℝ))
            (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
      have hL := norm_iteratedFDerivWithin_smul_le_of_le uniqueDiffOn_univ hf.contDiffOn
        hv.1.contDiffOn (mem_univ x) j (A := B) (B := Cv / (1 + ∑ i, x i ^ 2) ^ (k + 1))
        (fun l hl => by rw [iteratedFDerivWithin_univ]; exact hB l (hl.trans hj) x)
        (fun l hl => by rw [iteratedFDerivWithin_univ]; exact hbv l hl)
      rw [iteratedFDerivWithin_univ] at hL
      have hr2 : r ^ 2 ≤ ∑ i, x i ^ 2 := by
        rw [← euclideanNormSq.eq_1, ← sq_euclideanNorm]; exact pow_le_pow_left₀ hr hx 2
      have h2 : (2 : ℝ) ^ j ≤ 2 ^ k := pow_le_pow_right₀ one_le_two hj
      calc _ ≤ (1 + ∑ i, x i ^ 2) ^ k * (2 ^ j * B * (Cv / (1 + ∑ i, x i ^ 2) ^ (k + 1))) := by
            gcongr
        _ = 2 ^ j * B * Cv / (1 + ∑ i, x i ^ 2) := by
            rw [pow_succ]; field_simp
        _ ≤ 2 ^ k * B * Cv / (1 + r ^ 2) := by
            apply div_le_div₀ (by positivity) (by gcongr) (by positivity) (by linarith)
    · replace hx := not_le.1 hx
      have hev : (fun t => f t • v t) =ᶠ[𝓝 x] fun _ => 0 := by
        have hopen : IsOpen {s : EuclideanPoint n | euclideanNorm s < r} :=
          isOpen_lt continuous_euclideanNorm continuous_const
        filter_upwards [hopen.mem_nhds hx] with s hs
        rw [hf0 s hs, zero_smul]
      rwa [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply,
        norm_zero, mul_zero]
  refine Real.iSup_le (fun x => Finset.sup'_le _ _ fun A hA => ?_) hRHS
  refine (mul_le_mul_of_nonneg_left (norm_coordPartialWord_le_norm_iteratedFDeriv hfv A x)
    (by positivity)).trans ?_
  exact hmain _ (mem_listsUpTo.1 hA) x

/-! ## The uniqueness half of 31.12 -/

/-- **The Laplace transform determines the tempered distribution** [BDS82, 31.12, p. 259, the
uniqueness]: for `T` linear on smooth functions, tempered of order `k`, vanishing in `B̊(0, R)` and
commuting with the left multiplications by `e₁, …, eₙ`, and `α` a cut-off as in 31.8 equal to `1`
on `|t| ≥ r`, `r < R`: if `LT = 0` on `x₀ ≠ 0`, then `T w = 0` for every rapidly decreasing `w`.
By 31.11, `⟨T, φF⟩ = 0` for real test functions `φ`; by left linearity `T` vanishes on the right
transforms of Clifford test functions; every `w ∈ S` is `vF`, `v = wF⁻¹ ∈ S`, and the cut-offs
`v_m = χ(·/m) v` converge to `v` in `S`, so `v_m F → w` in `S` and `T w = lim T(v_m F) = 0`. -/
theorem eq_zero_of_cliffordLaplaceDist_eq_zero
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    {R : ℝ} (hsupp : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w →
      ∀ r < R, (∀ t, r ≤ euclideanNorm t → w t = 0) → T w = 0)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) {r : ℝ} (hr : r < R)
    (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1)
    (hU : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → cliffordLaplaceUpperDist T α p = 0)
    (hL : ∀ p : ℝ × EuclideanPoint n, p.1 < 0 → cliffordLaplaceLowerDist T α p = 0)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w) :
    T w = 0 := by
  have hsub : ∀ w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w₁ →
      ContDiff ℝ ∞ w₂ → T (w₁ - w₂) = T w₁ - T w₂ := fun _ _ h₁ h₂ => hT.map_sub h₁ h₂
  -- `⟨T, φF⟩ = 0` for real test functions, by 31.11
  have h0 : ∀ φ : EuclideanPoint n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      T (boundaryFourierScalar φ) = 0 := fun φ hφ hφc => by
    have h := tendsto_integral_smul_cliffordLaplaceDist_jump_of_vanish hT hα hρ hα0 hαb hφ hφc
      hsub hsupp hr hα1
    have hz : (fun y => ∫ x, φ x • (𝔈 (cliffordLaplaceUpperDist T α (y, x)) -
        𝔈 (cliffordLaplaceLowerDist T α (-y, x)))) =ᶠ[𝓝[>] 0] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      have : ∀ x : EuclideanPoint n, φ x • (𝔈 (cliffordLaplaceUpperDist T α (y, x)) -
          𝔈 (cliffordLaplaceLowerDist T α (-y, x))) = 0 := fun x => by
        rw [hU (y, x) hy, hL (-y, x) (neg_lt_zero.2 hy), map_zero, sub_zero, smul_zero]
      simp only [this, integral_zero]
    exact tendsto_nhds_unique (h.congr' hz) tendsto_const_nhds
  -- the cut-offs
  obtain ⟨a, ha, ha0, ha1, -⟩ := exists_laplaceCutoff (n := n) (R := 2) (ε := 1) one_pos
    one_lt_two
  choose A hA using fun j => exists_norm_iteratedFDeriv_le_of_eq_one ha ha1 j
  set v := boundaryFourierRightInv w
  have hv : IsRapidlyDecreasing v := hw.boundaryFourierRightInv
  have hFv : boundaryFourierRight v = w := hw.boundaryFourierRight_boundaryFourierRightInv
  set c : ℕ → ℝ := fun m => ((m : ℝ) + 1)⁻¹
  have hc0 : ∀ m, 0 < c m := fun m => by positivity
  have hc1 : ∀ m, c m ≤ 1 := fun m =>
    inv_le_one_of_one_le₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  set Lm : ℕ → EuclideanPoint n →L[ℝ] EuclideanPoint n :=
    fun m => c m • ContinuousLinearMap.id ℝ _
  have hLm : ∀ m t, Lm m t = c m • t := fun m t => rfl
  have hLm1 : ∀ m, ‖Lm m‖ ≤ 1 := fun m => by
    refine (norm_smul_le (c m) (ContinuousLinearMap.id ℝ (EuclideanPoint n))).trans ?_
    rw [Real.norm_of_nonneg (hc0 m).le]
    exact (mul_le_mul (hc1 m) ContinuousLinearMap.norm_id_le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  set vm : ℕ → EuclideanPoint n → EuclideanCliffordCoordinates n :=
    fun m t => (1 - a (Lm m t)) • v t
  have hvm_sm : ∀ m, ContDiff ℝ ∞ (vm m) := fun m =>
    (contDiff_const.sub (ha.comp (Lm m).contDiff)).smul hv.1
  have hvm_cs : ∀ m, HasCompactSupport (vm m) := fun m => by
    refine HasCompactSupport.smul_right (f := fun t => 1 - a (Lm m t)) ?_
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanPoint n)
      (2 * ((m : ℝ) + 1))) fun t ht => ?_
    rw [mem_closedBall_zero_iff, not_le] at ht
    have hLt : 2 - 1 / 2 ≤ euclideanNorm (Lm m t) := by
      rw [hLm, euclideanNorm_smul, abs_of_pos (hc0 m)]
      have h1 := norm_le_euclideanNorm t
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      simp only [c]
      rw [inv_mul_eq_div, le_div_iff₀ hm]
      linarith
    simp [ha1 _ hLt]
  have hvm_r : ∀ m, IsRapidlyDecreasing (vm m) := fun m =>
    isRapidlyDecreasing_of_hasCompactSupport (hvm_sm m) (hvm_cs m)
  have hTvm : ∀ m, T (boundaryFourierRight (vm m)) = 0 := fun m =>
    apply_boundaryFourierRight_eq_zero hT hmul h0 (hvm_sm m) (hvm_cs m)
  -- `v_m → v` in `S`
  have hdens : ∀ k', Tendsto (fun m => rapidlyDecreasingSeminorm k' (vm m - v)) atTop (𝓝 0) := by
    intro k'
    set B : ℝ := ∑ i ∈ Finset.range (k' + 1), |A i|
    have hB : ∀ m, ∀ i ≤ k', ∀ t, ‖iteratedFDeriv ℝ i (fun t => -a (Lm m t)) t‖ ≤ B :=
      fun m i hi t => by
        rw [show (fun t => -a (Lm m t)) = -(a ∘ Lm m) from rfl, iteratedFDeriv_neg_apply, norm_neg,
          (Lm m).iteratedFDeriv_comp_right ha t (mod_cast le_top)]
        refine ((iteratedFDeriv ℝ i a (Lm m t)).norm_compContinuousLinearMap_le _).trans ?_
        have hp : ∏ _j : Fin i, ‖Lm m‖ ≤ 1 :=
          Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => hLm1 m
        calc _ ≤ A i * 1 := mul_le_mul (hA i _) hp (by positivity)
              ((norm_nonneg _).trans (hA i 0))
          _ = A i := mul_one _
          _ ≤ |A i| := le_abs_self _
          _ ≤ B := Finset.single_le_sum (f := fun i => |A i|) (fun _ _ => abs_nonneg _)
              (Finset.mem_range.2 (by omega))
    have hf0 : ∀ (m : ℕ) (t : EuclideanPoint n), euclideanNorm t < (m : ℝ) + 1 →
        -a (Lm m t) = 0 := fun m t ht => by
      have hLt : euclideanNorm (Lm m t) ≤ 2 - 1 := by
        rw [hLm, euclideanNorm_smul, abs_of_pos (hc0 m)]
        have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        simp only [c]
        rw [inv_mul_eq_div, div_le_iff₀ hm]
        linarith
      rw [ha0 _ hLt, neg_zero]
    set K : ℝ := 2 ^ k' * B * ((∑ l ∈ Finset.range (k' + 2),
      (Fintype.card (Fin l → Fin n) : ℝ)) * rapidlyDecreasingSeminorm (k' + 1) v)
    have hbound : ∀ m, rapidlyDecreasingSeminorm k' (vm m - v) ≤
        K / (1 + ((m : ℝ) + 1) ^ 2) := fun m => by
      have hsub' : vm m - v = fun t => (-a (Lm m t)) • v t := funext fun t => by
        simp only [vm, Pi.sub_apply, sub_smul, one_smul, neg_smul]
        abel
      rw [hsub']
      exact rapidlyDecreasingSeminorm_smul_le
        ((ha.comp (Lm m).contDiff).neg) (hB m) (by positivity) (hf0 m) hv
    have hlim : Tendsto (fun m : ℕ => K / (1 + ((m : ℝ) + 1) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1
        ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun m => rapidlyDecreasingSeminorm_nonneg _ _) hbound
  -- `v_m F → vF = w` in `S`
  have hcont := tendsto_rapidlyDecreasingSeminorm_boundaryFourierRight_sub (w := vm) hvm_r hv
    hdens k
  rw [hFv] at hcont
  set S : ℝ := ∑ j ∈ Finset.range (k + 1), (Fintype.card (Fin j → Fin n) : ℝ)
  have hbd : ∀ m, ‖T w‖ ≤ C * (2 ^ k * (S * rapidlyDecreasingSeminorm k
      (boundaryFourierRight (vm m) - w))) := fun m => by
    have hu : IsRapidlyDecreasing (boundaryFourierRight (vm m) - w) :=
      (hvm_r m).boundaryFourierRight.sub hw
    have hTu : T (boundaryFourierRight (vm m) - w) = -T w := by
      rw [hT.map_sub (hvm_r m).boundaryFourierRight.1 hw.1, hTvm m, zero_sub]
    rw [← norm_neg, ← hTu]
    refine hT.norm_le _ hu.1 _ fun j hj t => (hu.weight_mul_norm_iteratedFDeriv_le hj t).trans ?_
    gcongr
    · exact rapidlyDecreasingSeminorm_nonneg _ _
    · exact Finset.single_le_sum (f := fun j => (Fintype.card (Fin j → Fin n) : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))
  have hlim : Tendsto (fun m => C * (2 ^ k * (S * rapidlyDecreasingSeminorm k
      (boundaryFourierRight (vm m) - w)))) atTop (𝓝 0) := by
    simpa using ((hcont.const_mul S).const_mul (2 ^ k)).const_mul C
  exact norm_le_zero_iff.1 (ge_of_tendsto' hlim hbd)

end CliffordAnalysis
