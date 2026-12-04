/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionKernelExpansion

/-!
# The Cauchy-type integral outside the ball

[Bra76b, Theorem 2.2 (ii), p. 141]: outside the sphere `|u| = R` the Cauchy-type integral
`f'(x) = ∑_{j<k} (−1)ʲ ∫ g_{j+1}(u − x) dσ_u G_j(u)` is the series
`∑ₙ ∑_{m<k} ∑_s (x₀ᵐ/m!) Q_s(x) b^{(m)}_s`, the outer functions `Q_s` of
`FunctionTheory/Quaternion/QuaternionKernelExpansion.lean` and the coefficients
`b^{(m)}_s = (1/(n−m)!) ∫ z_s(u) dσ_u ∑_{j=m}^{k−1} ((−u₀)^{j−m}/(j−m)!) G_j(u)`
(`hasSum_quaternionCauchyTypeIntegral_outer`).

## The argument

`g_{j+1}(y) = (y₀ʲ/j!) g₁(y)` and `(−1)ʲ(u₀ − x₀)ʲ/j! = ∑_{m≤j} (x₀ᵐ/m!)((−u₀)^{j−m}/(j−m)!)`, so
`f' = ∑_{m<k} (x₀ᵐ/m!) ∫ g₁(u − x) dσ_u G^{(m)}(u)` (`quaternionCauchyTypeIntegral_eq_sum`); on the sphere
`g₁(u − x)` is its series in Fueter's polynomials, normally convergent
(`exists_hasSum_quaternionKernel_one_sub`), which may then be integrated term by term
(`hasSum_quaternionBallFlux_quaternionKernel_one`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-- The data `G^{(m)}(u) = ∑_{j=m}^{k−1} ((−u₀)^{j−m}/(j−m)!) G_j(u)` of the `m`-th outer integral. -/
def quaternionOuterData (k : ℕ) (G : ℕ → EuclideanPoint 4 → ℍ) (m : ℕ) (u : EuclideanPoint 4) : ℍ :=
  ∑ j ∈ Finset.Ico m k, ((-u 0) ^ (j - m) / (j - m).factorial) • G j u

theorem quaternionKernel_succ_eq_smul (j : ℕ) (y : EuclideanPoint 4) :
    quaternionKernel (j + 1) y = (y 0 ^ j / j.factorial) • quaternionKernel 1 y := by
  simp only [quaternionKernel, smul_smul, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one]
  congr 1
  ring

/-- `(−1)ʲ(a − b)ʲ/j! = ∑_{m≤j} (bᵐ/m!)((−a)^{j−m}/(j−m)!)`. -/
theorem neg_one_pow_mul_sub_pow_div (a b : ℝ) (j : ℕ) :
    (-1 : ℝ) ^ j * ((a - b) ^ j / j.factorial) =
      ∑ m ∈ Finset.range (j + 1), b ^ m / m.factorial * ((-a) ^ (j - m) / (j - m).factorial) := by
  have h1 : (-1 : ℝ) ^ j * (a - b) ^ j = (b + -a) ^ j := by rw [← mul_pow]; ring_nf
  rw [← mul_div_assoc, h1, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hc := Nat.choose_mul_factorial_mul_factorial hmj
  have hj : (j.factorial : ℝ) ≠ 0 := by positivity
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hjm : ((j - m).factorial : ℝ) ≠ 0 := by positivity
  have hch : (j.choose m : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmj).ne'
  rw [← hc]
  push_cast
  field_simp

theorem continuous_sphere_point (R : ℝ) :
    Continuous fun u : unitSphere 4 => (0 : EuclideanPoint 4) + R • 𝔢 u :=
  continuous_const.add (((𝔢).continuous.comp continuous_subtype_val).const_smul R)

theorem euclideanNorm_zero_add_smul_sphere {R : ℝ} (hR : 0 ≤ R) (u : unitSphere 4) :
    euclideanNorm ((0 : EuclideanPoint 4) + R • 𝔢 u) = R := by
  rw [zero_add, euclideanNorm_smul_euclideanSpaceEquiv hR]

theorem continuous_quaternionKernel_one_sphere {R : ℝ} (hR : 0 ≤ R) {x : EuclideanPoint 4}
    (hx : euclideanNorm x ≠ R) :
    Continuous fun u : unitSphere 4 => quaternionKernel 1 ((0 : EuclideanPoint 4) + R • 𝔢 u - x) :=
  (contDiffOn_quaternionKernel 1).continuousOn.comp_continuous
    ((continuous_sphere_point R).sub continuous_const) fun u h => by
      have h' : (0 : EuclideanPoint 4) + R • 𝔢 u = x := sub_eq_zero.1 h
      apply hx; rw [← h']; exact euclideanNorm_zero_add_smul_sphere hR u

theorem continuous_quaternionPoint_sphere :
    Continuous fun u : unitSphere 4 => quaternionPoint (𝔢 u) :=
  continuous_quaternionPoint.comp ((𝔢).continuous.comp continuous_subtype_val)

/-- **The Cauchy-type integral as `∑_m (x₀ᵐ/m!) ∫ g₁(u − x) dσ_u G^{(m)}(u)`**. -/
theorem quaternionCauchyTypeIntegral_eq_sum {k : ℕ} {R : ℝ} (hR : 0 < R)
    {G : ℕ → EuclideanPoint 4 → ℍ}
    (hG : ∀ i < k, Continuous fun u : unitSphere 4 => G i ((0 : EuclideanPoint 4) + R • 𝔢 u))
    {x : EuclideanPoint 4} (hx : euclideanNorm x ≠ R) :
    quaternionCauchyTypeIntegral k 0 R G x = ∑ m ∈ Finset.range k, (x 0 ^ m / m.factorial) •
      quaternionBallFlux 0 R (fun y => quaternionKernel 1 (y - x)) (quaternionOuterData k G m) := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set p : unitSphere 4 → EuclideanPoint 4 := fun u => 0 + R • 𝔢 u
  have hK := continuous_quaternionKernel_one_sphere hR.le hx
  have hω := continuous_quaternionPoint_sphere
  -- the terms of both sides, integrable
  set X : ℕ → unitSphere 4 → ℍ := fun j u =>
    R ^ 3 • (quaternionKernel 1 (p u - x) * quaternionPoint (𝔢 u) * G j (p u))
  have hX : ∀ j < k, Continuous (X j) := fun j hj =>
    ((hK.mul hω).mul (hG j hj)).const_smul (R ^ 3)
  have hp0 : ∀ u, p u 0 = R * 𝔢 u 0 := fun u => by simp [p]
  have hint1 : ∀ j ∈ Finset.range k, Integrable (fun u => (-1 : ℝ) ^ j • (R ^ 3 •
      (quaternionKernel (j + 1) (p u - x) * quaternionPoint (𝔢 u) * G j (p u))))
      (sphereMeasure 4) := fun j hj => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have : (fun u => (-1 : ℝ) ^ j • (R ^ 3 •
        (quaternionKernel (j + 1) (p u - x) * quaternionPoint (𝔢 u) * G j (p u)))) =
        fun u => ((-1 : ℝ) ^ j * ((p u - x) 0 ^ j / j.factorial)) • X j u := by
      funext u
      simp only [X]
      rw [quaternionKernel_succ_eq_smul j]
      simp only [smul_mul_assoc, smul_smul]
      ring_nf
    rw [this]
    exact (continuous_const.mul ((((continuous_apply 0).comp
      ((continuous_sphere_point R).sub continuous_const)).pow j).div_const _)).smul
      (hX j (Finset.mem_range.1 hj))
  have hint2 : ∀ m ∈ Finset.range k, Integrable (fun u => (x 0 ^ m / m.factorial) • (R ^ 3 •
      (quaternionKernel 1 (p u - x) * quaternionPoint (𝔢 u) * quaternionOuterData k G m (p u))))
      (sphereMeasure 4) := fun m hm => by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    have hO : Continuous fun u => quaternionOuterData k G m (p u) := by
      simp only [quaternionOuterData]
      refine continuous_finsetSum _ fun j hj => ?_
      exact (((((continuous_apply 0).comp (continuous_sphere_point R)).neg).pow _).div_const
        _).smul (hG j (Finset.mem_Ico.1 hj).2)
    exact (((hK.mul hω).mul hO).const_smul (R ^ 3)).const_smul (x 0 ^ m / m.factorial)
  simp only [quaternionCauchyTypeIntegral, quaternionBallFlux]
  simp_rw [← integral_smul]
  rw [← integral_finsetSum _ hint1, ← integral_finsetSum _ hint2]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  -- both sides as `∑_j c_j X_j`
  have hL : ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j • (R ^ 3 •
      (quaternionKernel (j + 1) (p u - x) * quaternionPoint (𝔢 u) * G j (p u))) =
      ∑ j ∈ Finset.range k, ((-1 : ℝ) ^ j * ((p u 0 - x 0) ^ j / j.factorial)) • X j u := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [X]
    rw [quaternionKernel_succ_eq_smul j]
    simp only [smul_mul_assoc, smul_smul, Pi.sub_apply]
    ring_nf
  have hR' : ∑ m ∈ Finset.range k, (x 0 ^ m / m.factorial) • (R ^ 3 •
      (quaternionKernel 1 (p u - x) * quaternionPoint (𝔢 u) * quaternionOuterData k G m (p u))) =
      ∑ m ∈ Finset.range k, ∑ j ∈ Finset.Ico m k, (x 0 ^ m / m.factorial *
        ((-p u 0) ^ (j - m) / (j - m).factorial)) • X j u := by
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [quaternionOuterData, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, X, smul_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring_nf
  rw [hL, hR', Finset.sum_comm' (t' := Finset.range k) (s' := fun j => Finset.range (j + 1))
    (fun m j => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, neg_one_pow_mul_sub_pow_div]

/-- **The outer integral term by term**: for `R < |x|`,
`∫_{|u|=R} g₁(u − x) dσ_u G(u) = ∑ₙ (1/n!) ∑_s Q_s(x) ∫_{|u|=R} z_s(u) dσ_u G(u)`. -/
theorem hasSum_quaternionBallFlux_quaternionKernel_one {R : ℝ} (hR : 0 < R) {x : EuclideanPoint 4}
    (hx : R < euclideanNorm x) {G : EuclideanPoint 4 → ℍ}
    (hG : Continuous fun u : unitSphere 4 => G ((0 : EuclideanPoint 4) + R • 𝔢 u)) :
    HasSum (fun n => (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3,
        quaternionOuterFunction s x * quaternionBallFlux 0 R (fueterProduct s) G)
      (quaternionBallFlux 0 R (fun y => quaternionKernel 1 (y - x)) G) := by
  have : CompactSpace (unitSphere 4) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  obtain ⟨C, hC, hexp⟩ := exists_hasSum_quaternionKernel_one_sub hR hx
  set p : unitSphere 4 → EuclideanPoint 4 := fun u => 0 + R • 𝔢 u
  have hpR : ∀ u, euclideanNorm (p u) ≤ R := fun u => (euclideanNorm_zero_add_smul_sphere hR.le u).le
  set H : unitSphere 4 → ℍ := fun u => quaternionPoint (𝔢 u) * G (p u)
  have hH : Continuous H := continuous_quaternionPoint_sphere.mul hG
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  set T : ℕ → EuclideanPoint 4 → ℍ := fun n u => (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3,
    quaternionOuterFunction s x * fueterProduct s u
  have hT : ∀ n, Continuous (T n) := fun n => by
    have h : ∀ s : Fin n → Fin 3, Continuous fun u => quaternionOuterFunction s x * fueterProduct s u :=
      fun s => continuous_const.mul (contDiff_fueterProduct s).continuous
    exact (continuous_finsetSum _ fun s _ => h s).const_smul ((n.factorial : ℝ)⁻¹)
  set F : ℕ → unitSphere 4 → ℍ := fun n u => R ^ 3 • (T n (p u) * H u)
  have hF : ∀ n, Integrable (F n) (sphereMeasure 4) := fun n =>
    Continuous.integrable_of_hasCompactSupport
      (by
        have h1 : Continuous fun u => T n (p u) := (hT n).comp (continuous_sphere_point R)
        fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hFb : ∀ n u, ‖F n u‖ ≤ R ^ 3 * (C n * M) := fun n u => by
    simp only [F, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hR]
    gcongr
    exact (norm_mul_le _ _).trans (mul_le_mul ((hexp (p u) (hpR u)).2 n) (hM u (mem_univ _))
      (norm_nonneg _) ((norm_nonneg _).trans ((hexp (p u) (hpR u)).2 n)))
  have hsum : Summable fun n => ∫ u, ‖F n u‖ ∂sphereMeasure 4 := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun u => norm_nonneg _)
      (fun n => ?_) ((hC.mul_right M).mul_left (R ^ 3 * (sphereMeasure 4).real univ))
    calc ∫ u, ‖F n u‖ ∂sphereMeasure 4 ≤ ∫ _u, R ^ 3 * (C n * M) ∂sphereMeasure 4 :=
          integral_mono (hF n).norm (integrable_const _) fun u => hFb n u
      _ = R ^ 3 * (sphereMeasure 4).real univ * (C n * M) := by
          rw [integral_const, smul_eq_mul]; ring
  have h1 := hasSum_integral_of_summable_integral_norm hF hsum
  have h2 : (∫ u, ∑' n, F n u ∂sphereMeasure 4) =
      quaternionBallFlux 0 R (fun y => quaternionKernel 1 (y - x)) G := by
    simp only [quaternionBallFlux]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have := (((hexp (p u) (hpR u)).1.mul_right (H u)).const_smul (R ^ 3)).tsum_eq
    simp only [F, H, T] at this ⊢
    rw [this, mul_assoc]
  rw [h2] at h1
  refine h1.congr_fun fun n => ?_
  -- the `n`-th integral
  have hint : ∀ s : Fin n → Fin 3, Integrable (fun u : unitSphere 4 =>
      R ^ 3 • (fueterProduct s (p u) * H u)) (sphereMeasure 4) := fun s =>
    Continuous.integrable_of_hasCompactSupport
      (by
        have h1 : Continuous fun u => fueterProduct s (p u) :=
          (contDiff_fueterProduct s).continuous.comp (continuous_sphere_point R)
        fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hF' : F n = fun u => (n.factorial : ℝ)⁻¹ • ∑ s : Fin n → Fin 3,
      quaternionOuterFunction s x * (R ^ 3 • (fueterProduct s (p u) * H u)) := by
    funext u
    simp only [F, T, Finset.sum_mul, Finset.smul_sum, mul_assoc, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_comm]
  rw [hF', integral_smul, integral_finsetSum _ fun s _ => (hint s).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have h3 := (ContinuousLinearMap.mul ℝ ℍ (quaternionOuterFunction s x)).integral_comp_comm (hint s)
  simp only [ContinuousLinearMap.mul_apply'] at h3
  rw [h3]
  simp only [quaternionBallFlux, H, mul_assoc]
  rfl

/-- **[Bra76b, Theorem 2.2 (ii)]**, for `|x| > R`: the Cauchy-type integral is
`∑ₙ ∑_{m < min(k, n+1)} ∑_s ((x₀ᵐ/m!)/(n−m)!) Q_s(x) ∫ z_s(u) dσ_u G^{(m)}(u)`. -/
theorem hasSum_quaternionCauchyTypeIntegral_outer {k : ℕ} {R : ℝ} (hR : 0 < R)
    {G : ℕ → EuclideanPoint 4 → ℍ}
    (hG : ∀ i < k, Continuous fun u : unitSphere 4 => G i ((0 : EuclideanPoint 4) + R • 𝔢 u))
    {x : EuclideanPoint 4} (hx : R < euclideanNorm x) :
    HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)), ∑ s : Fin (n - m) → Fin 3,
      (x 0 ^ m / m.factorial * ((n - m).factorial : ℝ)⁻¹) •
        (quaternionOuterFunction s x * quaternionBallFlux 0 R (fueterProduct s)
          (quaternionOuterData k G m)))
      (quaternionCauchyTypeIntegral k 0 R G x) := by
  rw [quaternionCauchyTypeIntegral_eq_sum hR hG (ne_of_gt hx)]
  have hGm : ∀ m, Continuous fun u : unitSphere 4 =>
      quaternionOuterData k G m ((0 : EuclideanPoint 4) + R • 𝔢 u) := fun m => by
    simp only [quaternionOuterData]
    exact continuous_finsetSum _ fun j hj =>
      (((((continuous_apply 0).comp (continuous_sphere_point R)).neg).pow _).div_const _).smul
        (hG j (Finset.mem_Ico.1 hj).2)
  have hm : ∀ m ∈ Finset.range k, HasSum (fun n => if m ≤ n then (x 0 ^ m / m.factorial) •
      (((n - m).factorial : ℝ)⁻¹ • ∑ s : Fin (n - m) → Fin 3, quaternionOuterFunction s x *
        quaternionBallFlux 0 R (fueterProduct s) (quaternionOuterData k G m)) else 0)
      ((x 0 ^ m / m.factorial) •
        quaternionBallFlux 0 R (fun y => quaternionKernel 1 (y - x)) (quaternionOuterData k G m)) :=
    fun m _ => hasSum_shift (((hasSum_quaternionBallFlux_quaternionKernel_one hR hx (hGm m))).const_smul
      (x 0 ^ m / m.factorial)) m
  refine (hasSum_sum hm).congr_fun fun n => ?_
  rw [← Finset.sum_filter]
  have hfil : (Finset.range k).filter (fun m => m ≤ n) = Finset.range (min k (n + 1)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hfil]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul]

/-- The data `Dʲg` of [Bra76b, Theorem 2.2] are continuous on the sphere, `j < k`. -/
theorem continuous_quaternionDirac_iterate_sphere {k : ℕ} {R : ℝ} (hR : 0 < R)
    {g : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : ∀ u, euclideanNorm u = R → u ∈ U) (hg : ContDiffOn ℝ (k - 1 : ℕ) g U) :
    ∀ i < k, Continuous fun u : unitSphere 4 =>
      (quaternionDirac^[i] g) ((0 : EuclideanPoint 4) + R • 𝔢 u) := fun i hi => by
  have h := contDiffOn_quaternionDirac_iterate (m := 0) i hU
    (hg.of_le (by exact_mod_cast (show 0 + i ≤ k - 1 by omega)))
  exact h.continuousOn.comp_continuous (continuous_sphere_point R) fun u =>
    hsub _ (euclideanNorm_zero_add_smul_sphere hR.le u)

/-- `|x| > (√2 + 1)R` gives `|x| > R`, the region of [Bra76b, Theorem 2.2 (ii)]. -/
theorem lt_of_sqrt_two_add_one_mul_lt {R t : ℝ} (hR : 0 < R) (h : (Real.sqrt 2 + 1) * R < t) :
    R < t :=
  lt_of_le_of_lt (le_mul_of_one_le_left hR.le (by linarith [Real.sqrt_nonneg 2])) h

end CliffordAnalysis
