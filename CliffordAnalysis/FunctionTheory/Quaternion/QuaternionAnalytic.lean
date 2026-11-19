/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.AnalyticDerivativeEstimate
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicQuaternionCauchyIntegral

/-!
# Analytic functions of a quaternion variable and their first Taylor expansion

[Bra76a, §8, pp. 19–20]: `f : ℝ⁴ → ℍ` is analytic in an open `Ω` iff its four components are
real-analytic there (`analyticOnNhd_iff_components`), iff `f` is smooth in `Ω` and on each
compact `K ⊆ Ω` the partials obey `|∂ⁿf/∂x_{l₁}⋯∂x_{lₙ}| ≤ n! C₁(K) C₂(K)ⁿ`
(`analyticOnNhd_iff_norm_partial_le`, Definition 8.1); and near each point `a` of `Ω`

`f(x) = ∑ₙ (1/n!) ∑_{l₁,…,lₙ=0}^{3} (x_{l₁} − a_{l₁}) ⋯ (x_{lₙ} − a_{lₙ}) ∂ⁿf(a)/∂x_{l₁}⋯∂x_{lₙ}`,

the multiple series converging absolutely and the series in `n` locally uniformly
(`exists_first_taylor_expansion`, the first Taylor expansion).

## The argument

A multilinear map on `ℝ⁴` is determined by its values on the basis,
`M(v₁, …, vₙ) = ∑_l v_{1,l₁} ⋯ v_{n,lₙ} M(e_{l₁}, …, e_{lₙ})` (`multilinear_eq_sum_basis`), so
`‖Dⁿf(x)‖ ≤ 4ⁿ max_l |∂_l f(x)|` and `|∂_l f(x)| ≤ ‖Dⁿf(x)‖`; the Cauchy estimates for `Dⁿf`
(`analyticOnNhd_iff_norm_iteratedFDeriv_le`) are then those for the partials. The expansion is
the power series `∑ₙ Dⁿf(a)/n!` of `hasFPowerSeriesOnBall_of_norm_iteratedFDeriv_le`, written in
coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff Nat

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "ℍ" => Quaternion ℝ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eq_sum_smul_standardBasisVector_four (v : EuclideanPoint 4) :
    v = ∑ j : Fin 4, v j • standardBasisVector j := by
  ext i
  simp [standardBasisVector, Pi.single_apply]

/-- **A multilinear map on `ℝ⁴` through its values on the basis**:
`M(v₁, …, vₙ) = ∑_l v_{1,l₁} ⋯ v_{n,lₙ} M(e_{l₁}, …, e_{lₙ})`. -/
theorem multilinear_eq_sum_basis {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint 4) F)
    (v : Fin n → EuclideanPoint 4) :
    M v = ∑ l : Fin n → Fin 4, (∏ i, v i (l i)) • M fun i => standardBasisVector (l i) := by
  classical
  conv_lhs => rw [show v = fun i => ∑ j : Fin 4, v i j • standardBasisVector j from
    funext fun i => eq_sum_smul_standardBasisVector_four (v i)]
  rw [M.map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [M.map_smul_univ]

theorem norm_standardBasisVector_four (j : Fin 4) : ‖(standardBasisVector j : EuclideanPoint 4)‖ = 1 := by
  simp [standardBasisVector, Pi.norm_single]

/-- A partial is bounded by the derivative, `‖M(e_{l₁}, …, e_{lₙ})‖ ≤ ‖M‖`. -/
theorem norm_apply_basis_le {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint 4) F) (l : Fin n → Fin 4) :
    ‖M fun i => standardBasisVector (l i)‖ ≤ ‖M‖ := by
  simpa [norm_standardBasisVector_four] using M.le_opNorm fun i => standardBasisVector (l i)

/-- The derivative is bounded by the partials, `‖M‖ ≤ 4ⁿ B` when every `‖M(e_{l₁}, …)‖ ≤ B`. -/
theorem norm_le_of_apply_basis_le {n : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint 4) F) {B : ℝ}
    (hB : ∀ l : Fin n → Fin 4, ‖M fun i => standardBasisVector (l i)‖ ≤ B) :
    ‖M‖ ≤ 4 ^ n * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB fun _ => 0)
  refine M.opNorm_le_bound (by positivity) fun v => ?_
  rw [multilinear_eq_sum_basis M v]
  calc ‖∑ l : Fin n → Fin 4, (∏ i, v i (l i)) • M fun i => standardBasisVector (l i)‖
      ≤ ∑ l : Fin n → Fin 4, (∏ i, ‖v i (l i)‖) * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_smul, norm_prod]
        exact mul_le_mul_of_nonneg_left (hB l) (by positivity)
    _ = B * ∏ i, ∑ j : Fin 4, ‖v i j‖ := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    _ ≤ B * ∏ i, (4 * ‖v i‖) := by
        gcongr with i
        calc ∑ j : Fin 4, ‖v i j‖ ≤ ∑ _j : Fin 4, ‖v i‖ :=
              Finset.sum_le_sum fun j _ => norm_le_pi_norm (v i) j
          _ = 4 * ‖v i‖ := by simp
    _ = 4 ^ n * B * ∏ i, ‖v i‖ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- **The components**: `f : ℝ⁴ → ℍ` is analytic iff its four components are real-analytic. -/
theorem analyticOnNhd_iff_components {f : EuclideanPoint 4 → ℍ} {Ω : Set (EuclideanPoint 4)} :
    AnalyticOnNhd ℝ f Ω ↔ ∀ α : Fin 4, AnalyticOnNhd ℝ (fun x => quaternionTuple (f x) α) Ω := by
  constructor
  · intro hf α x hx
    exact (analyticAt_pi_iff.1
      ((quaternionTuple : ℍ →L[ℝ] Fin 4 → ℝ).analyticAt _ |>.comp (hf x hx))) α
  · intro hf x hx
    have h : AnalyticAt ℝ (fun x => quaternionTuple (f x)) x := analyticAt_pi_iff.2 fun α => hf α x hx
    have := ((quaternionTuple.symm : (Fin 4 → ℝ) →L[ℝ] ℍ).analyticAt _).comp h
    simpa [Function.comp_def] using this

/-- **[Bra76a, Definition 8.1]**, in partials: `f` is analytic in an open `Ω` iff it is smooth
there and on each compact `K ⊆ Ω`, `‖∂ⁿf(x)/∂x_{l₁}⋯∂x_{lₙ}‖ ≤ n! C₁ C₂ⁿ`. -/
theorem analyticOnNhd_iff_norm_partial_le {f : EuclideanPoint 4 → ℍ} {Ω : Set (EuclideanPoint 4)}
    (hΩ : IsOpen Ω) :
    AnalyticOnNhd ℝ f Ω ↔ ContDiffOn ℝ ∞ f Ω ∧ ∀ K ⊆ Ω, IsCompact K → ∃ C₁ C₂ : ℝ,
      ∀ (n : ℕ) (l : Fin n → Fin 4), ∀ x ∈ K,
        ‖iteratedFDeriv ℝ n f x fun i => standardBasisVector (l i)‖ ≤ n ! * C₁ * C₂ ^ n := by
  rw [analyticOnNhd_iff_norm_iteratedFDeriv_le hΩ]
  refine and_congr_right fun _ => forall₂_congr fun K _ => imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨C, A, h⟩
    exact ⟨C, A, fun n l x hx => (norm_apply_basis_le _ l).trans (h x hx n)⟩
  · rintro ⟨C, A, h⟩
    refine ⟨C, 4 * A, fun x hx n => ?_⟩
    refine (norm_le_of_apply_basis_le _ fun l => h n l x hx).trans_eq ?_
    ring

/-- The `n`-th Taylor term in coordinates:
`Dⁿf(a)(h, …, h)/n! = (1/n!) ∑_l h_{l₁} ⋯ h_{lₙ} ∂ⁿf(a)/∂x_{l₁}⋯∂x_{lₙ}`. -/
theorem taylorTerm_eq_sum_basis (f : EuclideanPoint 4 → ℍ) (n : ℕ) (a h : EuclideanPoint 4) :
    (((n ! : ℝ)⁻¹ • iteratedFDeriv ℝ n f a) fun _ => h) =
      ∑ l : Fin n → Fin 4, ((n ! : ℝ)⁻¹ * ∏ i, h (l i)) •
        iteratedFDeriv ℝ n f a fun i => standardBasisVector (l i) := by
  rw [smul_apply, multilinear_eq_sum_basis, Finset.smul_sum]
  simp only [smul_smul]

/-- **The first Taylor expansion** [Bra76a, §8]: an analytic `f` in an open `Ω` is, in a ball
around each `a ∈ Ω`, the sum of the multiple series
`∑ₙ (1/n!) ∑_l (x − a)_{l₁} ⋯ (x − a)_{lₙ} ∂ⁿf(a)/∂x_{l₁}⋯∂x_{lₙ}`, absolutely convergent, its sums
over `n` converging locally uniformly. -/
theorem exists_first_taylor_expansion {f : EuclideanPoint 4 → ℍ} {Ω : Set (EuclideanPoint 4)}
    (hΩ : IsOpen Ω) (hf : AnalyticOnNhd ℝ f Ω) {a : EuclideanPoint 4} (ha : a ∈ Ω) :
    ∃ r > 0, ball a r ⊆ Ω ∧
      (∀ x ∈ ball a r, HasSum (fun n => ∑ l : Fin n → Fin 4, ((n ! : ℝ)⁻¹ * ∏ i, (x - a) (l i)) •
        iteratedFDeriv ℝ n f a fun i => standardBasisVector (l i)) (f x)) ∧
      (∀ x ∈ ball a r, Summable fun s : Σ n : ℕ, Fin n → Fin 4 =>
        ‖((s.1 ! : ℝ)⁻¹ * ∏ i, (x - a) (s.2 i)) •
          iteratedFDeriv ℝ s.1 f a fun i => standardBasisVector (s.2 i)‖) ∧
      TendstoLocallyUniformlyOn (fun N x => ∑ n ∈ Finset.range N, ∑ l : Fin n → Fin 4,
        ((n ! : ℝ)⁻¹ * ∏ i, (x - a) (l i)) • iteratedFDeriv ℝ n f a fun i =>
          standardBasisVector (l i)) f atTop (ball a r) := by
  obtain ⟨δ, hδ, C, hC, A, hA, hb⟩ := exists_norm_iteratedFDeriv_le_of_analyticAt (hf a ha)
  obtain ⟨R₀, hR₀, hR₀Ω⟩ := Metric.isOpen_iff.1 hΩ a ha
  set R := min R₀ δ / 2
  have hR : 0 < R := by positivity
  have hBΩ : closedBall a R ⊆ Ω := (closedBall_subset_ball (by
    simp only [R]; linarith [min_le_left R₀ δ, lt_min hR₀ hδ])).trans hR₀Ω
  have hBδ : closedBall a R ⊆ ball a δ := closedBall_subset_ball (by
    simp only [R]; linarith [min_le_right R₀ δ, lt_min hR₀ hδ])
  have hb' : ∀ y ∈ closedBall a R, ∀ n, ‖iteratedFDeriv ℝ n f y‖ ≤ n ! * C * (A + 1) ^ n :=
    fun y hy n => (hb y (hBδ hy) n).trans (by gcongr; linarith)
  have hp := hasFPowerSeriesOnBall_of_norm_iteratedFDeriv_le hΩ
    (hf.contDiffOn_of_completeSpace.of_le le_top) hR hBΩ (by positivity) hb'
  set r := min R (8 * (A + 1))⁻¹
  have hr : 0 < r := by positivity
  have hrR : r ≤ min R (2 * (A + 1))⁻¹ := min_le_min le_rfl
    (inv_anti₀ (by positivity) (by linarith))
  have hball : ball a r ⊆ Metric.eball a (ENNReal.ofReal (min R (2 * (A + 1))⁻¹)) := by
    rw [Metric.eball_ofReal]; exact ball_subset_ball hrR
  refine ⟨r, hr, (ball_subset_ball (min_le_left _ _)).trans
    (ball_subset_closedBall.trans hBΩ), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · have := hp.hasSum (y := x - a) (by
      have := hball hx
      rwa [Metric.mem_eball, eDist_eq_eNorm_sub, ← edist_zero_right, ← Metric.mem_eball] at this)
    rw [add_sub_cancel] at this
    exact this.congr_fun fun n => (taylorTerm_eq_sum_basis f n a (x - a)).symm
  · have hxa : ‖x - a‖ < r := by simpa [dist_eq_norm] using hx
    set q : ℝ := 4 * (A + 1) * ‖x - a‖
    have hq : q ≤ 1 / 2 := by
      have : ‖x - a‖ ≤ (8 * (A + 1))⁻¹ := hxa.le.trans (min_le_right _ _)
      have h8 : (8 * (A + 1))⁻¹ * (4 * (A + 1)) = 1 / 2 := by field_simp; norm_num
      nlinarith [norm_nonneg (x - a)]
    have hterm : ∀ n (l : Fin n → Fin 4), ‖((n ! : ℝ)⁻¹ * ∏ i, (x - a) (l i)) •
        iteratedFDeriv ℝ n f a fun i => standardBasisVector (l i)‖ ≤
          C * ((A + 1) * ‖x - a‖) ^ n := fun n l => by
      have hfac : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
      rw [norm_smul, norm_mul, norm_inv, Real.norm_natCast, norm_prod]
      calc (n ! : ℝ)⁻¹ * (∏ i, ‖(x - a) (l i)‖) * ‖iteratedFDeriv ℝ n f a fun i =>
            standardBasisVector (l i)‖ ≤ (n ! : ℝ)⁻¹ * ‖x - a‖ ^ n * (n ! * C * (A + 1) ^ n) := by
            gcongr
            · calc ∏ i, ‖(x - a) (l i)‖ ≤ ∏ _i : Fin n, ‖x - a‖ := by
                    gcongr with i; exact norm_le_pi_norm (x - a) (l i)
                _ = ‖x - a‖ ^ n := by simp
            · exact (norm_apply_basis_le _ l).trans (hb' a (mem_closedBall_self hR.le) n)
        _ = C * ((A + 1) * ‖x - a‖) ^ n := by
            rw [mul_pow]
            field_simp
    refine (summable_sigma_of_nonneg fun s => norm_nonneg _).2 ⟨fun n => Summable.of_finite, ?_⟩
    refine Summable.of_nonneg_of_le (fun n => tsum_nonneg fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_two).mul_left C)
    rw [tsum_fintype]
    calc ∑ l : Fin n → Fin 4, ‖((n ! : ℝ)⁻¹ * ∏ i, (x - a) (l i)) •
          iteratedFDeriv ℝ n f a fun i => standardBasisVector (l i)‖
        ≤ ∑ _l : Fin n → Fin 4, C * ((A + 1) * ‖x - a‖) ^ n :=
          Finset.sum_le_sum fun l _ => hterm n l
      _ = C * q ^ n := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          simp only [q]
          rw [mul_pow, mul_pow, mul_pow]
          push_cast
          ring
      _ ≤ C * (1 / 2) ^ n := by
          gcongr
  · have h1 := hp.tendstoLocallyUniformlyOn'
    refine (h1.mono (hball.trans le_rfl)).congr fun N x _ => ?_
    simp only [FormalMultilinearSeries.partialSum]
    exact Finset.sum_congr rfl fun n _ => taylorTerm_eq_sum_basis f n a (x - a)

end CliffordAnalysis
