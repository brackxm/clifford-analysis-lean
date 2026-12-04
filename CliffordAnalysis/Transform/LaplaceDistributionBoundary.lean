/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.TemperedFunctionalIntegral
public import CliffordAnalysis.Transform.LaplaceDistributionOrientation
public import CliffordAnalysis.Transform.LaplaceDistributionSplit

/-!
# The boundary value of the Laplace transform of a tempered distribution

[BDS82, 31.11, pp. 257–259]: "Let `T ∈ S*_(1)(ℝᵐ; A)` be zero in `B̊(0, R)`. Then for any
`φ ∈ S_(1)(ℝᵐ; A)`, `lim_{x₀ → 0+} ∫ φ(x) [LT(x + x₀) − LT(x − x₀)] dx = ⟨FT, φ⟩`", i.e.
`BV LT = FT`, with `⟨FT, φ⟩ = ⟨T, φF⟩`. Here, for `T` a tempered functional of finite order and
`φ` a real test function:

* `iteratedFDeriv_apply_standardBasisVector`, `norm_le_sum_apply_standardBasisVector`,
  `IsRapidlyDecreasing.exists_weighted_norm_iteratedFDeriv_le` — the rapid decay of the library
  (bounded `x^β ∂^α w`, `IsRapidlyDecreasing`) in the form of the tempered estimate:
  `(1 + ‖t‖)^N ‖D^j w(t)‖ ≤ M`, `j ≤ N`;
* `boundaryFourierScalar`, `boundaryFourierScalar_eq`,
  `boundaryFourierScalar_eq_integral_cliffordExp`, `isRapidlyDecreasing_boundaryFourierScalar` —
  `φF(t) = ∫ φ(x) E(t, (0, x)) dx`, the transform
  `boundaryFourier` of `φ`, rapidly decreasing [BDS82, 30.8, p. 248];
* `cliffordExpUpper_sub_cliffordExpLower_neg` —
  `E₂(t, (y, x)) − E₁(t, (−y, x)) = e^{−|t| y} K(t, x)`;
* `cutoffExpSmulKernel`, `contDiff_cutoffExpSmulKernel`,
  `exists_weighted_norm_iteratedFDeriv_cutoffExpSmulKernel_le` — the damped kernels
  `α(t) e^{−|t| s²} Φ(t)`, `Φ` smooth off the origin, smooth in `(s, t)` with weighted estimates
  uniform in `|s| ≤ 1`;
* `cliffordLaplaceJumpKernel`, `contDiff_cliffordLaplaceJumpKernel`,
  `exists_weighted_norm_iteratedFDeriv_cliffordLaplaceJumpKernel_le` — the damped transforms
  `α(t) e^{−|t| s²} φF(t)`, the case `Φ = φF`;
* `integral_smul_cliffordLaplaceDist_jump_eq` — `∫ φ(x) [LT(y, x) − LT(−y, x)] dx =
  ⟨T, α e^{−|t| y} φF⟩` for `y > 0`, by Fubini under `T`
  (`integral_smul_cliffordLaplaceUpperDist`);
* `tendsto_integral_smul_cliffordLaplaceDist_jump` — **the tested jump converges to `⟨T, α φF⟩`**;
* `apply_cutoff_smul_boundaryFourierScalar`,
  `tendsto_integral_smul_cliffordLaplaceDist_jump_of_vanish` — **Theorem 31.11 tested against
  `φ`**: for `T` vanishing in `B̊(0, R)` and `α = 1` off a smaller
  ball, the limit is `⟨T, φF⟩ = ⟨FT, φ⟩`.

## Deviations from the source

* `T` is a tempered functional of finite order (`IsTemperedFunctional`), and `φ` a real smooth
  function with compact support rather than in `S_(1)(ℝᵐ; A)`. The limit is the convergence of
  the tested integrals, the source's convergence in `S*`; `FT` is read through `⟨FT, φ⟩ =
  ⟨T, φF⟩`, `φF = ∫ φ(x) E(·, (0, x)) dx`.
* The source approximates by Riemann sums converging in `S` and lets `x₀ → 0+` in `S`; here the
  interchange is Fubini under `T` and the limit the continuity of `s ↦ ⟨T, α e^{−|t| s²} φF⟩`
  at `s = 0` (`IsTemperedFunctional.continuousAt_apply_slice`), `s = √x₀`, the square keeping the
  damping factor smooth in `s` and bounded for `s` of both signs.
* The kernels are `α E₂`, `α E₁` with the cut-off of 31.8 rather than the source's `B_ε`, `A_ε`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Rapid decay in terms of `iteratedFDeriv` -/

/-- **The coordinate derivatives are the iterated derivative on basis vectors**:
`D^j w(t)(e_{ι 0}, …, e_{ι (j−1)}) = ∂_{ι 0} ⋯ ∂_{ι (j−1)} w(t)`. -/
theorem iteratedFDeriv_apply_standardBasisVector {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : EuclideanPoint n → E} (hw : ContDiff ℝ ∞ w) :
    ∀ (j : ℕ) (ι : Fin j → Fin n) (t : EuclideanPoint n),
      iteratedFDeriv ℝ j w t (fun m => standardBasisVector (ι m)) =
        (List.ofFn ι).foldr (fun i h => fun x => lineDeriv ℝ h x (standardBasisVector i)) w t
  | 0, ι, t => by simp
  | j + 1, ι, t => by
    have ih : (List.ofFn fun m : Fin j => ι m.succ).foldr
        (fun i h => fun x => lineDeriv ℝ h x (standardBasisVector i)) w =
        fun x => iteratedFDeriv ℝ j w x (fun m => standardBasisVector (ι m.succ)) :=
      funext fun x => (iteratedFDeriv_apply_standardBasisVector hw j _ x).symm
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ j w) t :=
      (hw.differentiable_iteratedFDeriv (mod_cast WithTop.coe_lt_top _)) t
    rw [iteratedFDeriv_succ_apply_left, List.ofFn_succ, List.foldr_cons, ih,
      (hd.continuousMultilinear_apply_const _).lineDeriv_eq_fderiv,
      fderiv_continuousMultilinear_apply_const_apply hd]
    rfl

/-- **A multilinear map on `ℝⁿ` is bounded by its values on the basis vectors**:
`‖f‖ ≤ ∑_ι ‖f(e_{ι 0}, …, e_{ι (j−1)})‖`, the sup norm on `ℝⁿ`. -/
theorem norm_le_sum_apply_standardBasisVector {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {j : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanPoint n) E) :
    ‖f‖ ≤ ∑ ι : Fin j → Fin n, ‖f fun m => standardBasisVector (ι m)‖ := by
  refine f.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  have hv : v = fun m => ∑ i, v m i • standardBasisVector i := by
    funext m k
    simp [standardBasisVector, Pi.single_apply]
  conv_lhs => rw [hv, f.map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [f.map_smul_univ, norm_smul, mul_comm, Real.norm_eq_abs, Finset.abs_prod]
  gcongr
  exact norm_le_pi_norm (v _) _ |>.trans_eq' (Real.norm_eq_abs _).symm

/-- **Rapid decay with `iteratedFDeriv`**: a rapidly decreasing `w` (bounded `x^β ∂^α w`) has
`(1 + ‖t‖)^N ‖D^j w(t)‖ ≤ M` for `j ≤ N`, the form of the tempered estimate. -/
theorem IsRapidlyDecreasing.exists_weighted_norm_iteratedFDeriv_le
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w)
    (N : ℕ) :
    ∃ M, ∀ j ≤ N, ∀ t : EuclideanPoint n, (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ j w t‖ ≤ M := by
  set S := monomialSeminormSum (weightPairs n N) w
  have hS : 0 ≤ S := monomialSeminormSum_nonneg _ _
  refine ⟨2 ^ N * ∑ j ∈ Finset.range (N + 1), (Fintype.card (Fin j → Fin n) : ℝ) * S,
    fun j hj t => ?_⟩
  have hq : 0 ≤ ∑ i, t i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hwt : (1 + ‖t‖) ^ N ≤ 2 ^ N * (1 + ∑ i, t i ^ 2) ^ N := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    nlinarith [sq_nonneg (‖t‖ - 1), norm_le_euclideanNorm t, (sq_euclideanNorm t).trans (euclideanNormSq.eq_1 t), norm_nonneg t]
  have hterm : ∀ ι : Fin j → Fin n, (1 + ∑ i, t i ^ 2) ^ N *
      ‖iteratedFDeriv ℝ j w t (fun m => standardBasisVector (ι m))‖ ≤ S := fun ι => by
    rw [iteratedFDeriv_apply_standardBasisVector hw.1 j ι t]
    exact hw.weight_mul_norm_le (A := List.ofFn ι) (mem_listsUpTo.2 (by simpa using hj)) t
  calc (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ j w t‖
      ≤ 2 ^ N * (1 + ∑ i, t i ^ 2) ^ N * ∑ ι : Fin j → Fin n,
          ‖iteratedFDeriv ℝ j w t (fun m => standardBasisVector (ι m))‖ :=
        mul_le_mul hwt (norm_le_sum_apply_standardBasisVector _) (norm_nonneg _)
          (by positivity)
    _ = 2 ^ N * ∑ ι : Fin j → Fin n, (1 + ∑ i, t i ^ 2) ^ N *
          ‖iteratedFDeriv ℝ j w t (fun m => standardBasisVector (ι m))‖ := by
        rw [mul_assoc, Finset.mul_sum]
    _ ≤ 2 ^ N * ∑ _ι : Fin j → Fin n, S := by gcongr with ι; exact hterm ι
    _ = 2 ^ N * ((Fintype.card (Fin j → Fin n) : ℝ) * S) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        gcongr
        exact Finset.single_le_sum (f := fun j => (Fintype.card (Fin j → Fin n) : ℝ) * S)
          (fun _ _ => by positivity) (Finset.mem_range.2 (by omega))

/-! ## The transform of a real test function -/

/-- The transform `Ψ(t) = ∫ φ(x) K(t, x) dx` of a real `φ`, `K(t, x) = ∏ⱼ exp(tⱼ xⱼ eⱼ)` the
exponential product, in coordinates: `φF` of [BDS82, 31.11, p. 259] on `x₀ = 0`. -/
def boundaryFourierScalar (φ : EuclideanPoint n → ℝ) (t : EuclideanPoint n) :
    EuclideanCliffordCoordinates n :=
  ∫ x, φ x • 𝔈 (cliffordExpBoundary t x)

theorem boundaryFourierScalar_eq (φ : EuclideanPoint n → ℝ) :
    boundaryFourierScalar φ = boundaryFourier (fun x => φ x • 𝔈 1) := funext fun t => by
  unfold boundaryFourierScalar boundaryFourier
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [map_smul, cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, mul_one,
    cliffordExpBoundary_comm t x]

/-- **`Ψ` is rapidly decreasing** for `φ` a test function [BDS82, 30.8, p. 248]. -/
theorem isRapidlyDecreasing_boundaryFourierScalar {φ : EuclideanPoint n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    IsRapidlyDecreasing (boundaryFourierScalar φ) := by
  rw [boundaryFourierScalar_eq]
  exact isRapidlyDecreasing_boundaryFourier_of_hasCompactSupport (hφ.smul contDiff_const)
    hφc.smul_right

/-- **`E₂(t, (y, x)) − E₁(t, (−y, x)) = e^{−|t| y} K(t, x)`**: `E₂ = e^{−|t|x₀} P₊K`,
`E₁ = −e^{|t|x₀} P₋K` and `P₊ + P₋ = 1`. -/
theorem cliffordExpUpper_sub_cliffordExpLower_neg (t x : EuclideanPoint n) (y : ℝ) :
    cliffordExpUpper t (y, x) - cliffordExpLower t (-y, x) =
      Real.exp (-(euclideanNorm t * y)) • cliffordExpBoundary t x := by
  rw [cliffordExpUpper_eq, cliffordExpLower_eq]
  have he : Real.exp (euclideanNorm t * (-y, x).1) = Real.exp (-(euclideanNorm t * y)) := by
    congr 1; simp only; ring
  rw [he, sub_neg_eq_add, ← smul_add]
  congr 1
  exact congrFun (orientationUpper_add_orientationLower (fun s => cliffordExpBoundary s x)) t

/-! ## Damped kernels `α(t) e^{−|t| s²} Φ(t)` -/

/-- The kernel `(s, t) ↦ α(t) e^{−|t| s²} Φ(t)` for `Φ` smooth off the origin. -/
def cutoffExpSmulKernel (α : EuclideanPoint n → ℝ)
    (Φ : EuclideanPoint n → EuclideanCliffordCoordinates n) (z : ℝ × EuclideanPoint n) :
    EuclideanCliffordCoordinates n :=
  α z.2 • (Real.exp (-(euclideanNorm z.2 * z.1 ^ 2)) • Φ z.2)

theorem contDiff_cutoffExpSmulKernel {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α)
    {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    {Φ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ContDiffOn ℝ ∞ Φ {t | t ≠ 0}) : ContDiff ℝ ∞ (cutoffExpSmulKernel α Φ) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases ht : z.2 = 0
  · refine (contDiffAt_const (c := (0 : EuclideanCliffordCoordinates n))).congr_of_eventuallyEq ?_
    have hopen : IsOpen {w : ℝ × EuclideanPoint n | euclideanNorm w.2 < ρ} :=
      isOpen_lt (continuous_euclideanNorm.comp continuous_snd) continuous_const
    have hz : z ∈ {w : ℝ × EuclideanPoint n | euclideanNorm w.2 < ρ} := by
      change euclideanNorm z.2 < ρ
      rw [ht]
      simpa [euclideanNorm, euclideanNormSq] using hρ
    filter_upwards [hopen.mem_nhds hz] with w hw
    simp only [cutoffExpSmulKernel]
    rw [hα0 w.2 (le_of_lt hw), zero_smul]
  · have he : ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanPoint n =>
        Real.exp (-(euclideanNorm z.2 * z.1 ^ 2))) z :=
      Real.contDiff_exp.contDiffAt.comp z
        (((contDiffAt_euclideanNorm ht).comp z contDiff_snd.contDiffAt).mul
          (contDiff_fst.pow 2).contDiffAt).neg
    have hΦz : ContDiffAt ℝ ∞ (fun z : ℝ × EuclideanPoint n => Φ z.2) z :=
      (hΦ.contDiffAt (isOpen_ne.mem_nhds ht)).comp z contDiff_snd.contDiffAt
    exact (hα.comp contDiff_snd).contDiffAt.smul (he.smul hΦz)

/-- **The weighted estimates of a damped kernel, uniformly in `|s| ≤ 1`**: for `α` as in 31.7 and
`Φ` smooth off the origin with `(1 + ‖t‖)^N ‖D^l Φ(t)‖ ≤ M_Φ` on `|t| ≥ ρ`, `l ≤ N`,
`(1 + ‖t‖)^N ‖D_t^j (α e^{−|t| s²} Φ)(t)‖ ≤ M` for `j ≤ N`. -/
theorem exists_weighted_norm_iteratedFDeriv_cutoffExpSmulKernel_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
    {Φ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ContDiffOn ℝ ∞ Φ {t | t ≠ 0}) (N : ℕ) {MΦ : ℝ}
    (hMΦ : ∀ l ≤ N, ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      (1 + ‖t‖) ^ N * ‖iteratedFDerivWithin ℝ l Φ {t | t ≠ 0} t‖ ≤ MΦ) :
    ∃ M, ∀ s : ℝ, |s| ≤ 1 → ∀ j ≤ N, ∀ t : EuclideanPoint n, (1 + ‖t‖) ^ N *
      ‖iteratedFDeriv ℝ j (fun t => cutoffExpSmulKernel α Φ (s, t)) t‖ ≤ M := by
  obtain ⟨D, hD1, hD⟩ := exists_norm_iteratedFDerivWithin_exp_euclideanNorm_le (n := n) N hρ
  choose Aα hAα using hαb
  set Aa : ℝ := ∑ j ∈ Finset.range (N + 1), |Aα j|
  have hAa : 0 ≤ Aa := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set MΦ' := max MΦ 0
  have hMΦ' : 0 ≤ MΦ' := le_max_right _ _
  refine ⟨2 ^ N * Aa * (2 ^ N * (N.factorial * 2 ^ N * D ^ N) * MΦ'),
    fun s hs j hj t => ?_⟩
  have hM0 : 0 ≤ 2 ^ N * Aa * (2 ^ N * (N.factorial * 2 ^ N * D ^ N) * MΦ') := by
    have : 0 ≤ D := by linarith
    positivity
  by_cases ht : ρ ≤ euclideanNorm t
  · set U : Set (EuclideanPoint n) := {t | t ≠ 0}
    have hUo : IsOpen U := isOpen_ne
    have hU : UniqueDiffOn ℝ U := hUo.uniqueDiffOn
    have htU : t ∈ U := fun h0 => by
      have : euclideanNorm t = 0 := by rw [h0]; simp [euclideanNorm, euclideanNormSq]
      linarith
    have hy0 : 0 ≤ s ^ 2 := sq_nonneg s
    have hy1 : s ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one]; exact hs
    set e : EuclideanPoint n → ℝ := fun t => Real.exp (-(euclideanNorm t * s ^ 2))
    have he : ContDiffOn ℝ ∞ e U := fun t ht =>
      (Real.contDiff_exp.contDiffAt.comp t
        ((contDiffAt_euclideanNorm ht).mul contDiffAt_const).neg).contDiffWithinAt
    have hEs : ContDiffOn ℝ ∞ (fun t => e t • Φ t) U := he.smul hΦ
    have hW : 0 < (1 + ‖t‖) ^ N := by positivity
    have hbe : ∀ l ≤ N, ‖iteratedFDerivWithin ℝ l e U t‖ ≤ N.factorial * 2 ^ N * D ^ N :=
      fun l hl => by
        refine (hD (s ^ 2) hy0 t ht l hl).trans ?_
        have h1 : (1 + s ^ 2) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        have h2 : e t ≤ 1 := Real.exp_le_one_iff.2
          (neg_nonpos.2 (mul_nonneg (by positivity) hy0))
        have h3 : (1 + s ^ 2) ^ N * e t ≤ 2 ^ N := by
          calc _ ≤ 2 ^ N * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = _ := mul_one _
        have : 0 ≤ D := by linarith
        calc (N.factorial : ℝ) * ((1 + s ^ 2) ^ N * e t) * D ^ N ≤
            N.factorial * 2 ^ N * D ^ N := by gcongr
          _ = _ := rfl
    have hbΦ : ∀ l ≤ N, ‖iteratedFDerivWithin ℝ l Φ U t‖ ≤ MΦ' / (1 + ‖t‖) ^ N :=
      fun l hl => by
        rw [le_div_iff₀ hW, mul_comm]
        exact (hMΦ l hl t ht).trans (le_max_left _ _)
    have hbE : ∀ l ≤ N, ‖iteratedFDerivWithin ℝ l (fun t => e t • Φ t) U t‖ ≤
        2 ^ N * (N.factorial * 2 ^ N * D ^ N) * (MΦ' / (1 + ‖t‖) ^ N) := fun l hl => by
      refine (norm_iteratedFDerivWithin_smul_le_of_le hU he hΦ htU l
        (fun m hm => hbe m (hm.trans hl)) (fun m hm => hbΦ m (hm.trans hl))).trans ?_
      gcongr
      · exact one_le_two
    have hbα : ∀ l ≤ N, ‖iteratedFDerivWithin ℝ l α U t‖ ≤ Aa := fun l hl => by
      rw [iteratedFDerivWithin_of_isOpen l hUo htU]
      refine (hAα l t).trans ((le_abs_self _).trans ?_)
      exact Finset.single_le_sum (f := fun j => |Aα j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    have hmain := norm_iteratedFDerivWithin_smul_le_of_le hU hα.contDiffOn hEs htU j
      (fun l hl => hbα l (hl.trans hj)) (fun l hl => hbE l (hl.trans hj))
    rw [← iteratedFDerivWithin_of_isOpen j hUo htU]
    change (1 + ‖t‖) ^ N * ‖iteratedFDerivWithin ℝ j (fun t => α t • (e t • Φ t)) U t‖ ≤ _
    have h2 : (2 : ℝ) ^ j ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hj
    calc (1 + ‖t‖) ^ N * ‖iteratedFDerivWithin ℝ j (fun t => α t • (e t • Φ t)) U t‖
        ≤ (1 + ‖t‖) ^ N * (2 ^ j * Aa *
          (2 ^ N * (N.factorial * 2 ^ N * D ^ N) * (MΦ' / (1 + ‖t‖) ^ N))) := by gcongr
      _ ≤ (1 + ‖t‖) ^ N * (2 ^ N * Aa *
          (2 ^ N * (N.factorial * 2 ^ N * D ^ N) * (MΦ' / (1 + ‖t‖) ^ N))) := by
          have : 0 ≤ D := by linarith
          gcongr
      _ = _ := by field_simp
  · replace ht := not_le.1 ht
    have hev : (fun t => cutoffExpSmulKernel α Φ (s, t)) =ᶠ[𝓝 t] fun _ => 0 := by
      have hopen : IsOpen {s : EuclideanPoint n | euclideanNorm s < ρ} :=
        isOpen_lt continuous_euclideanNorm continuous_const
      filter_upwards [hopen.mem_nhds ht] with w hw
      simp only [cutoffExpSmulKernel]
      rw [hα0 w (le_of_lt hw), zero_smul]
    rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero,
      mul_zero]
    exact hM0

/-! ## The damped transform `α(t) e^{−|t| s²} Ψ(t)` -/

/-- The kernel `(s, t) ↦ α(t) e^{−|t| s²} Ψ(t)`: at `s = √x₀` it is the `t`-kernel of
`∫ φ(x) [LT(x₀, x) − LT(−x₀, x)] dx`, at `s = 0` that of `⟨FT, φ⟩`. -/
def cliffordLaplaceJumpKernel (α φ : EuclideanPoint n → ℝ) (z : ℝ × EuclideanPoint n) :
    EuclideanCliffordCoordinates n :=
  α z.2 • (Real.exp (-(euclideanNorm z.2 * z.1 ^ 2)) • boundaryFourierScalar φ z.2)

theorem contDiff_cliffordLaplaceJumpKernel {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α)
    {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0) {φ : EuclideanPoint n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ContDiff ℝ ∞ (cliffordLaplaceJumpKernel α φ) :=
  contDiff_cutoffExpSmulKernel hα hρ hα0
    (isRapidlyDecreasing_boundaryFourierScalar hφ hφc).1.contDiffOn

/-- **The weighted estimates of the damped transform, uniformly in `|s| ≤ 1`**: for `α` as in
31.7 and `φ` a test function, `(1 + ‖t‖)^N ‖D_t^j (α e^{−|t| s²} Ψ)(t)‖ ≤ M` for `j ≤ N`; by
the rapid decay of `Ψ` and `‖D^j e^{−|t| y}‖ ≤ N! (1 + y)^N D^N` on `|t| ≥ ρ`. -/
theorem exists_weighted_norm_iteratedFDeriv_cliffordLaplaceJumpKernel_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) {φ : EuclideanPoint n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (N : ℕ) :
    ∃ M, ∀ s : ℝ, |s| ≤ 1 → ∀ j ≤ N, ∀ t : EuclideanPoint n, (1 + ‖t‖) ^ N *
      ‖iteratedFDeriv ℝ j (fun t => cliffordLaplaceJumpKernel α φ (s, t)) t‖ ≤ M := by
  have hΨr := isRapidlyDecreasing_boundaryFourierScalar hφ hφc
  obtain ⟨MΨ, hMΨ⟩ := hΨr.exists_weighted_norm_iteratedFDeriv_le N
  exact exists_weighted_norm_iteratedFDeriv_cutoffExpSmulKernel_le hα hρ hα0 hαb
    hΨr.1.contDiffOn N fun l hl t ht => by
      have htU : t ∈ {t : EuclideanPoint n | t ≠ 0} := fun h0 => by
        have : euclideanNorm t = 0 := by rw [h0]; simp [euclideanNorm, euclideanNormSq]
        linarith
      rw [iteratedFDerivWithin_of_isOpen l isOpen_ne htU]
      exact hMΨ l hl t

/-! ## The jump of `LT` tested against `φ` -/

section Jump

variable {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
  {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
  {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
  (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
  (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
  {φ : EuclideanPoint n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
include hT hα hρ hα0 hαb hφ hφc

/-- **The tested jump of `LT` at height `y`** [BDS82, 31.11, p. 258]: for `y > 0`,
`∫ φ(x) [LT(y, x) − LT(−y, x)] dx = ⟨T_t, α(t) e^{−|t| y} Ψ(t)⟩`, `Ψ(t) = ∫ φ(x) K(t, x) dx`;
Fubini under `T` on each half-space and `E₂(t, (y, x)) − E₁(t, (−y, x)) = e^{−|t| y} K(t, x)`. -/
theorem integral_smul_cliffordLaplaceDist_jump_eq {y : ℝ} (hy : 0 < y) :
    ∫ x, φ x • (𝔈 (cliffordLaplaceUpperDist T α (y, x)) -
      𝔈 (cliffordLaplaceLowerDist T α (-y, x))) =
      T fun t => cliffordLaplaceJumpKernel α φ (√y, t) := by
  have hφ0 := hφ.continuous
  have hcU : Continuous fun x : EuclideanPoint n => 𝔈 (cliffordLaplaceUpperDist T α (y, x)) :=
    (contDiffOn_ckCoordinates_cliffordLaplaceUpperDist hT hα hρ hα0 hαb).continuousOn
      |>.comp_continuous (continuous_const.prodMk continuous_id) fun _ => hy
  have hcL : Continuous fun x : EuclideanPoint n => 𝔈 (cliffordLaplaceLowerDist T α (-y, x)) :=
    (contDiffOn_ckCoordinates_cliffordLaplaceLowerDist hT hα hρ hα0 hαb).continuousOn
      |>.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
        show -y < 0 from neg_lt_zero.2 hy
  have hiU : Integrable fun x => φ x • 𝔈 (cliffordLaplaceUpperDist T α (y, x)) :=
    (hφ0.smul hcU).integrable_of_hasCompactSupport hφc.smul_right
  have hiL : Integrable fun x => φ x • 𝔈 (cliffordLaplaceLowerDist T α (-y, x)) :=
    (hφ0.smul hcL).integrable_of_hasCompactSupport hφc.smul_right
  have hGU : ContDiff ℝ ∞ fun z : EuclideanPoint n × EuclideanPoint n =>
      cliffordLaplaceUpperKernel α ((y, z.1), z.2) :=
    (contDiff_cliffordLaplaceUpperKernel hα hρ hα0).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have hGL : ContDiff ℝ ∞ fun z : EuclideanPoint n × EuclideanPoint n =>
      cliffordLaplaceLowerKernel α ((-y, z.1), z.2) :=
    (contDiff_cliffordLaplaceLowerKernel hα hρ hα0).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  simp_rw [smul_sub]
  rw [integral_sub hiU hiL,
    integral_smul_cliffordLaplaceUpperDist hT hα hρ hα0 hαb hφ0 hφc hy,
    integral_smul_cliffordLaplaceLowerDist hT hα hρ hα0 hαb hφ0 hφc (neg_lt_zero.2 hy),
    ← hT.map_sub (w₁ := fun t => ∫ x, φ x • (α t • 𝔈 (cliffordExpUpper t (y, x))))
      (w₂ := fun t => ∫ x, φ x • (α t • 𝔈 (cliffordExpLower t (-y, x))))
      (by exact contDiff_integral_smul_slice volume hφ0 hφc hGU)
      (by exact contDiff_integral_smul_slice volume hφ0 hφc hGL)]
  congr 1
  funext t
  have hiU' : Integrable (fun x => φ x • (α t • 𝔈 (cliffordExpUpper t (y, x)))) :=
    (hφ0.smul (hGU.continuous.comp (continuous_id.prodMk continuous_const))
      ).integrable_of_hasCompactSupport hφc.smul_right
  have hiL' : Integrable (fun x => φ x • (α t • 𝔈 (cliffordExpLower t (-y, x)))) :=
    (hφ0.smul (hGL.continuous.comp (continuous_id.prodMk continuous_const))
      ).integrable_of_hasCompactSupport hφc.smul_right
  rw [Pi.sub_apply, ← integral_sub hiU' hiL']
  have hpt : ∀ x, φ x • (α t • 𝔈 (cliffordExpUpper t (y, x))) -
      φ x • (α t • 𝔈 (cliffordExpLower t (-y, x))) =
      α t • (Real.exp (-(euclideanNorm t * y)) • (φ x • 𝔈 (cliffordExpBoundary t x))) :=
    fun x => by
      rw [← smul_sub, ← smul_sub, ← map_sub, cliffordExpUpper_sub_cliffordExpLower_neg, map_smul,
        smul_comm (φ x), smul_comm (φ x)]
  simp_rw [hpt]
  rw [integral_smul, integral_smul, cliffordLaplaceJumpKernel, Real.sq_sqrt hy.le]
  rfl

/-- **31.11 tested against `φ`, before the support condition** [BDS82, 31.11, p. 258]:
`∫ φ(x) [LT(y, x) − LT(−y, x)] dx → ⟨T_t, α(t) Ψ(t)⟩` as `y → 0+`, `Ψ = φF` the transform of
the test function `φ`; the damped transforms `α e^{−|t| s²} Ψ` converge in the weighted norm as
`s → 0` (`IsTemperedFunctional.continuousAt_apply_slice`), by their rapid decay uniform in `s`. -/
theorem tendsto_integral_smul_cliffordLaplaceDist_jump :
    Tendsto (fun y => ∫ x, φ x • (𝔈 (cliffordLaplaceUpperDist T α (y, x)) -
      𝔈 (cliffordLaplaceLowerDist T α (-y, x)))) (𝓝[>] 0)
      (𝓝 (T fun t => α t • boundaryFourierScalar φ t)) := by
  obtain ⟨M, hM⟩ := exists_weighted_norm_iteratedFDeriv_cliffordLaplaceJumpKernel_le hα hρ hα0
    hαb hφ hφc (k + 1)
  have hc : ContinuousAt (fun s => T fun t => cliffordLaplaceJumpKernel α φ (s, t)) 0 :=
    hT.continuousAt_apply_slice (contDiff_cliffordLaplaceJumpKernel hα hρ hα0 hφ hφc) 0
      one_pos fun s hs j hj t => hM s (by rw [Real.dist_eq, sub_zero] at hs; exact hs.le) j
        (by omega) t
  have h0 : (fun t => cliffordLaplaceJumpKernel α φ (0, t)) =
      fun t => α t • boundaryFourierScalar φ t := funext fun t => by
    simp [cliffordLaplaceJumpKernel]
  have hsqrt : Tendsto (fun y : ℝ => √y) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.sqrt_zero] at this
  have hlim := hc.tendsto.comp hsqrt
  rw [h0] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  exact (integral_smul_cliffordLaplaceDist_jump_eq hT hα hρ hα0 hαb hφ hφc hy).symm

omit hT hρ hα0 hαb in
/-- `⟨T, α Ψ⟩ = ⟨T, Ψ⟩ = ⟨FT, φ⟩` for `T` vanishing in `B(0, R)` and `α = 1` on `|t| ≥ r`,
`r < R`. -/
theorem apply_cutoff_smul_boundaryFourierScalar
    (hsub : ∀ w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w₁ →
      ContDiff ℝ ∞ w₂ → T (w₁ - w₂) = T w₁ - T w₂)
    {R : ℝ} (hsupp : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w →
      ∀ r < R, (∀ t, r ≤ euclideanNorm t → w t = 0) → T w = 0)
    {r : ℝ} (hr : r < R) (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1) :
    (T fun t => α t • boundaryFourierScalar φ t) = T (boundaryFourierScalar φ) := by
  have hΨ := (isRapidlyDecreasing_boundaryFourierScalar hφ hφc).1
  exact eq_of_eqOn_euclideanNorm_ge hsub hsupp (hα.smul hΨ) hΨ hr fun t ht => by
    rw [hα1 t ht, one_smul]

/-- **Theorem 31.11 tested against a real test function** [BDS82, 31.11, pp. 258–259]: for `T`
tempered of order `k` vanishing in `B̊(0, R)` and a cut-off `α` equal to `1` on `|t| ≥ r`,
`r < R`, `lim_{y → 0+} ∫ φ(x) [LT(y, x) − LT(−y, x)] dx = ⟨T, φF⟩ = ⟨FT, φ⟩`, where
`φF(t) = ∫ φ(x) E(t, (0, x)) dx` (`boundaryFourierScalar_eq_integral_cliffordExp`): the boundary
value of `LT` is `FT`, `BV LT = FT`, weakly. -/
theorem tendsto_integral_smul_cliffordLaplaceDist_jump_of_vanish
    (hsub : ∀ w₁ w₂ : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w₁ →
      ContDiff ℝ ∞ w₂ → T (w₁ - w₂) = T w₁ - T w₂)
    {R : ℝ} (hsupp : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ w →
      ∀ r < R, (∀ t, r ≤ euclideanNorm t → w t = 0) → T w = 0)
    {r : ℝ} (hr : r < R) (hα1 : ∀ t, r ≤ euclideanNorm t → α t = 1) :
    Tendsto (fun y => ∫ x, φ x • (𝔈 (cliffordLaplaceUpperDist T α (y, x)) -
      𝔈 (cliffordLaplaceLowerDist T α (-y, x)))) (𝓝[>] 0)
      (𝓝 (T (boundaryFourierScalar φ))) := by
  rw [← apply_cutoff_smul_boundaryFourierScalar hα hφ hφc hsub hsupp hr hα1]
  exact tendsto_integral_smul_cliffordLaplaceDist_jump hT hα hρ hα0 hαb hφ hφc

end Jump

/-- `φF(t) = ∫ φ(x) E(t, (0, x)) dx`: on `x₀ = 0` the exponential is the product `K`. -/
theorem boundaryFourierScalar_eq_integral_cliffordExp (φ : EuclideanPoint n → ℝ)
    (t : EuclideanPoint n) :
    boundaryFourierScalar φ t = ∫ x, φ x • 𝔈 (cliffordExp t (0, x)) := by
  simp only [boundaryFourierScalar, cliffordExp_zero_fst]

end CliffordAnalysis
