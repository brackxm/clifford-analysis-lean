/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceDistributionBoundary

/-!
# The one-sided boundary values of the Laplace transform of a tempered distribution

[BDS82, 31.10, p. 257]: "In view of the above estimate and Theorem 26.8 the boundary values
`lim_{x₀ → 0+} LT(x ± x₀)` and `BV LT = lim [LT(x + x₀) − LT(x − x₀)]` exist in `S*_(1)s(ℝᵐ; A)`."
Here the one-sided boundary values are identified, tested against a real test function `φ`:
`∫ φ(x) LT(y, x) dx → ⟨T, α P₊φF⟩` and `∫ φ(x) LT(−y, x) dx → −⟨T, α P₋φF⟩` as `y → 0+`,
`P± = ½(1 ∓ Ω)` the orientation projections [BDS82, 31.16, p. 263]:

* `exists_weighted_norm_iteratedFDerivWithin_sum_smul_le` — weighted estimates off a ball for
  `∑ₒ dₒ wₒ`, `dₒ` homogeneous of degree `0` and `wₒ` rapidly decreasing;
* `orientationCoeff`, `orientationTerm`, `orientationOp_eq_sum`, `orientationUpper_eq_sum`,
  `orientationLower_eq_sum`, `contDiffOn_orientationCoeff`, `orientationCoeff_smul`,
  `isRapidlyDecreasing_orientationTerm`, `exists_weighted_norm_iteratedFDerivWithin_orientation_le`,
  `contDiffOn_orientationSum` — `P±w = ½ w ∓ ½ ∑ⱼ |t|⁻¹ tⱼ w(S₁ ⋯ Sⱼ₋₁ t)` and its weighted
  estimates off a ball;
* `IsTemperedFunctional.tendsto_apply_cutoffExpSmulKernel` — for the damped kernels
  `α(t) e^{−|t| s²} Φ(t)` of `Transform/LaplaceDistributionBoundary.lean`, the convergence
  `⟨T, α e^{−|t| y} Φ⟩ → ⟨T, α Φ⟩`;
* `continuous_euclideanCliffordCoordinateEquiv_cliffordExpBoundary`, `integral_smul_orientationSum`,
  `integral_smul_cutoff_cliffordExpUpper_eq`, `integral_smul_cutoff_cliffordExpLower_eq` —
  `∫ φ(x) α(t) E₂(t, (y, x)) dx = α(t) e^{−|t| y} P₊φF(t)` and the same with `−P₋` for `E₁`;
* `integral_smul_cliffordLaplaceUpperDist_eq_orientationUpper`,
  `integral_smul_cliffordLaplaceLowerDist_eq_orientationLower` — the tested transforms at `±y`;
* `tendsto_integral_smul_cliffordLaplaceUpperDist`, `tendsto_integral_smul_cliffordLaplaceLowerDist`
  — **Theorem 31.10, the one-sided boundary values tested against `φ`**.

## Deviations from the source

* As in `Transform/LaplaceDistributionBoundary.lean`: `T` of finite order, `φ` real with compact
  support, convergence of the tested integrals for convergence in `S*`. The source deduces the
  existence of the limits from the growth 31.9 and Theorem 26.8; here the limits are computed,
  `P₊φF` and `P₋φF` being the parts of `φF` that the two kernels see. Their difference is 31.11
  (`tendsto_integral_smul_cliffordLaplaceDist_jump`), `P₊ + P₋ = 1`.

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

/-! ## Weighted estimates of `∑ dₒ wₒ` off a ball -/

/-- **Rapidly decreasing functions with coefficients homogeneous of degree `0`**: for `dₒ` smooth
off the origin with `dₒ(c t) = dₒ(t)`, `c > 0`, and `wₒ` rapidly decreasing,
`(1 + ‖t‖)^N ‖D^l (∑ dₒ wₒ)(t)‖ ≤ M` on `|t| ≥ ρ`, `l ≤ N`, derivatives within `t ≠ 0`. -/
theorem exists_weighted_norm_iteratedFDerivWithin_sum_smul_le {ι : Type} [Fintype ι]
    {d : ι → EuclideanPoint n → ℝ} (hd : ∀ o, ContDiffOn ℝ ∞ (d o) {t | t ≠ 0})
    (hdh : ∀ o, ∀ c : ℝ, 0 < c → ∀ t, d o (c • t) = d o t)
    {w : ι → EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ∀ o, IsRapidlyDecreasing (w o)) {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∃ M, ∀ l ≤ N, ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t → (1 + ‖t‖) ^ N *
      ‖iteratedFDerivWithin ℝ l (fun t => ∑ o, d o t • w o t) {t | t ≠ 0} t‖ ≤ M := by
  set U : Set (EuclideanPoint n) := {t | t ≠ 0}
  have hUo : IsOpen U := isOpen_ne
  have hU : UniqueDiffOn ℝ U := hUo.uniqueDiffOn
  have hB : ∀ (o : ι) (l : ℕ), ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      ‖iteratedFDerivWithin ℝ l (d o) U t‖ ≤ B := fun o l =>
    exists_norm_iteratedFDerivWithin_le_of_homogeneous (hd o) (a := 0)
      (fun c hc t => by rw [zpow_zero, one_smul]; exact hdh o c hc t) (by simp) hρ
  choose B hB0 hB using hB
  set Bs : ι → ℝ := fun o => ∑ l ∈ Finset.range (N + 1), B o l
  have hBs : ∀ o, 0 ≤ Bs o := fun o => Finset.sum_nonneg fun l _ => hB0 o l
  have hMw : ∀ o, ∃ M, 0 ≤ M ∧ ∀ l ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ l (w o) t‖ ≤ M := fun o => by
    obtain ⟨M, hM⟩ := (hw o).exists_weighted_norm_iteratedFDeriv_le N
    exact ⟨M, (mul_nonneg (by positivity) (norm_nonneg _)).trans (hM 0 (Nat.zero_le _) 0), hM⟩
  choose Mw hMw0 hMw using hMw
  refine ⟨∑ o, 2 ^ N * Bs o * Mw o, fun l hl t ht => ?_⟩
  have htU : t ∈ U := fun h0 => by
    have : euclideanNorm t = 0 := by rw [h0]; simp [euclideanNorm, euclideanNormSq]
    linarith
  have hW : 0 < (1 + ‖t‖) ^ N := by positivity
  have hterm : ∀ o, (1 + ‖t‖) ^ N *
      ‖iteratedFDerivWithin ℝ l (fun t => d o t • w o t) U t‖ ≤ 2 ^ N * Bs o * Mw o := fun o => by
    have hL := norm_iteratedFDerivWithin_smul_le_of_le hU (hd o) (hw o).1.contDiffOn htU l
      (A := Bs o) (B := Mw o / (1 + ‖t‖) ^ N)
      (fun m hm => (hB o m t ht).trans (Finset.single_le_sum (f := B o) (fun l _ => hB0 o l)
        (Finset.mem_range.2 (by omega))))
      (fun m hm => by
        rw [iteratedFDerivWithin_of_isOpen m hUo htU, le_div_iff₀ hW, mul_comm]
        exact hMw o m (hm.trans hl) t)
    have h2 : (2 : ℝ) ^ l ≤ 2 ^ N := pow_le_pow_right₀ one_le_two hl
    calc _ ≤ (1 + ‖t‖) ^ N * (2 ^ l * Bs o * (Mw o / (1 + ‖t‖) ^ N)) := by gcongr
      _ ≤ (1 + ‖t‖) ^ N * (2 ^ N * Bs o * (Mw o / (1 + ‖t‖) ^ N)) := by
          have := hBs o; have := hMw0 o; gcongr
      _ = _ := by field_simp
  rw [iteratedFDerivWithin_fun_sum_apply (f := fun o t => d o t • w o t) (u := Finset.univ)
    hU htU fun o _ =>
    (((hd o).smul (hw o).1.contDiffOn) t htU).of_le (mod_cast le_top)]
  calc _ ≤ (1 + ‖t‖) ^ N * ∑ o, ‖iteratedFDerivWithin ℝ l (fun t => d o t • w o t) U t‖ := by
        gcongr; exact norm_sum_le _ _
    _ = ∑ o, (1 + ‖t‖) ^ N * ‖iteratedFDerivWithin ℝ l (fun t => d o t • w o t) U t‖ :=
        Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum fun o _ => hterm o

/-! ## `P±` as sums with homogeneous coefficients -/

/-- The coefficients of `P±w = ½ w ∓ ½ ∑ⱼ |t|⁻¹ tⱼ w(S₁ ⋯ Sⱼ₋₁ t)`, `σ = ∓1`, indexed by
`Option (Fin n)`. -/
def orientationCoeff (σ : ℝ) (o : Option (Fin n)) (t : EuclideanPoint n) : ℝ :=
  o.elim (1 / 2) fun j => σ * (1 / 2) * ((euclideanNorm t)⁻¹ * t j)

/-- The terms `w` and `w ∘ S₁ ⋯ Sⱼ₋₁` of `P±w`. -/
def orientationTerm (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (o : Option (Fin n)) (t : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  o.elim (w t) fun j => w (reflectBefore j t)

theorem orientationOp_eq_sum (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) :
    orientationOp w t = ∑ j, ((euclideanNorm t)⁻¹ * t j) • w (reflectBefore j t) := by
  simp only [orientationOp, Finset.smul_sum, smul_smul]

theorem orientationUpper_eq_sum (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    orientationUpper w = fun t => ∑ o, orientationCoeff (-1) o t • orientationTerm w o t := by
  funext t
  rw [orientationUpper, Pi.smul_apply, Pi.sub_apply, orientationOp_eq_sum, Fintype.sum_option]
  simp only [orientationCoeff, orientationTerm, Option.elim]
  rw [smul_sub, Finset.smul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← neg_smul]
  congr 1
  ring

theorem orientationLower_eq_sum (w : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    orientationLower w = fun t => ∑ o, orientationCoeff 1 o t • orientationTerm w o t := by
  funext t
  rw [orientationLower, Pi.smul_apply, Pi.add_apply, orientationOp_eq_sum, Fintype.sum_option]
  simp only [orientationCoeff, orientationTerm, Option.elim]
  rw [smul_add, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  ring

theorem contDiffOn_orientationCoeff (σ : ℝ) (o : Option (Fin n)) :
    ContDiffOn ℝ ∞ (orientationCoeff (n := n) σ o) {t | t ≠ 0} := by
  cases o with
  | none => exact contDiffOn_const
  | some j =>
    have hinv : ContDiffOn ℝ ∞ (fun t : EuclideanPoint n => (euclideanNorm t)⁻¹) {t | t ≠ 0} :=
      fun t ht => ((contDiffAt_euclideanNorm ht).inv (euclideanNorm_ne_zero ht)).contDiffWithinAt
    exact contDiffOn_const.mul (hinv.mul (contDiff_apply ℝ (fun _ => ℝ) j).contDiffOn)

theorem orientationCoeff_smul (σ : ℝ) (o : Option (Fin n)) {c : ℝ} (hc : 0 < c)
    (t : EuclideanPoint n) : orientationCoeff σ o (c • t) = orientationCoeff σ o t := by
  cases o with
  | none => rfl
  | some j =>
    simp only [orientationCoeff, Option.elim, euclideanNorm_smul, abs_of_pos hc, Pi.smul_apply,
      smul_eq_mul, mul_inv]
    congr 1
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hc.ne', one_mul]

theorem isRapidlyDecreasing_orientationTerm
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w)
    (o : Option (Fin n)) : IsRapidlyDecreasing (orientationTerm w o) := by
  cases o with
  | none => exact hw
  | some j => exact hw.clm_comp_coordReflect (ContinuousLinearMap.id ℝ _) _

/-- **The weighted estimates of `P±w` off a ball** for `w` rapidly decreasing:
`(1 + ‖t‖)^N ‖D^l P±w(t)‖ ≤ M` on `|t| ≥ ρ`, `l ≤ N`. -/
theorem exists_weighted_norm_iteratedFDerivWithin_orientation_le (σ : ℝ)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w)
    {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) :
    ∃ M, ∀ l ≤ N, ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t → (1 + ‖t‖) ^ N *
      ‖iteratedFDerivWithin ℝ l (fun t => ∑ o, orientationCoeff σ o t • orientationTerm w o t)
        {t | t ≠ 0} t‖ ≤ M :=
  exists_weighted_norm_iteratedFDerivWithin_sum_smul_le (contDiffOn_orientationCoeff σ)
    (fun o _ hc t => orientationCoeff_smul σ o hc t) (isRapidlyDecreasing_orientationTerm hw) hρ N

/-! ## `∫ φ(x) LT(±y, x) dx` -/

theorem continuous_euclideanCliffordCoordinateEquiv_cliffordExpBoundary (s : EuclideanPoint n) :
    Continuous fun x : EuclideanPoint n => 𝔈 (cliffordExpBoundary s x) := by
  simp_rw [cliffordExpBoundary_comm s]
  exact continuous_cliffordExpBoundary_left s

/-- `∫ φ(x) a ∑ₒ cₒ(t) Kₒ(t, x) dx = a ∑ₒ cₒ(t) Ψₒ(t)`: the integral passes the orientation
sums, `Ψ = φF`. -/
theorem integral_smul_orientationSum (σ : ℝ) {φ : EuclideanPoint n → ℝ} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) (t : EuclideanPoint n) (a : ℝ) :
    ∫ x, φ x • (a • ∑ o, orientationCoeff σ o t •
      orientationTerm (fun s => 𝔈 (cliffordExpBoundary s x)) o t) =
      a • ∑ o, orientationCoeff σ o t • orientationTerm (boundaryFourierScalar φ) o t := by
  have hint : ∀ o, Integrable fun x =>
      φ x • orientationTerm (fun s => 𝔈 (cliffordExpBoundary s x)) o t := fun o => by
    refine (hφ.smul ?_).integrable_of_hasCompactSupport hφc.smul_right
    cases o with
    | none => exact continuous_euclideanCliffordCoordinateEquiv_cliffordExpBoundary t
    | some j =>
      exact continuous_euclideanCliffordCoordinateEquiv_cliffordExpBoundary (reflectBefore j t)
  have hpt : ∀ x, φ x • (a • ∑ o, orientationCoeff σ o t •
      orientationTerm (fun s => 𝔈 (cliffordExpBoundary s x)) o t) =
      ∑ o, (a * orientationCoeff σ o t) •
        (φ x • orientationTerm (fun s => 𝔈 (cliffordExpBoundary s x)) o t) := fun x => by
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    module
  simp_rw [hpt]
  rw [integral_finsetSum _ fun o _ => by exact (hint o).smul (a * orientationCoeff σ o t),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [integral_smul, smul_smul]
  congr 1
  cases o <;> rfl

/-- **`∫ φ(x) α(t) E₂(t, (y, x)) dx = α(t) e^{−|t| y} P₊Ψ(t)`**, `Ψ = φF`. -/
theorem integral_smul_cutoff_cliffordExpUpper_eq (α : EuclideanPoint n → ℝ)
    {φ : EuclideanPoint n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (y : ℝ)
    (t : EuclideanPoint n) :
    ∫ x, φ x • (α t • 𝔈 (cliffordExpUpper t (y, x))) =
      α t • (Real.exp (-(euclideanNorm t * y)) • orientationUpper (boundaryFourierScalar φ) t) := by
  have hK : ∀ x, α t • 𝔈 (cliffordExpUpper t (y, x)) =
      (α t * Real.exp (-(euclideanNorm t * y))) • ∑ o, orientationCoeff (-1) o t •
        orientationTerm (fun s => 𝔈 (cliffordExpBoundary s x)) o t := fun x => by
    rw [cliffordExpUpper_eq, map_smul, smul_smul]
    congr 1
    change (𝔈).toLinearMap (orientationUpper (fun s => cliffordExpBoundary s x) t) = _
    rw [← orientationUpper_comp_linearMap, orientationUpper_eq_sum]
    rfl
  simp_rw [hK]
  rw [integral_smul_orientationSum (-1) hφ hφc t, orientationUpper_eq_sum, mul_smul]

/-- **`∫ φ(x) α(t) E₁(t, (−y, x)) dx = −α(t) e^{−|t| y} P₋Ψ(t)`**. -/
theorem integral_smul_cutoff_cliffordExpLower_eq (α : EuclideanPoint n → ℝ)
    {φ : EuclideanPoint n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (y : ℝ)
    (t : EuclideanPoint n) :
    ∫ x, φ x • (α t • 𝔈 (cliffordExpLower t (-y, x))) =
      -(α t • (Real.exp (-(euclideanNorm t * y)) •
        orientationLower (boundaryFourierScalar φ) t)) := by
  have hK : ∀ x, α t • 𝔈 (cliffordExpLower t (-y, x)) =
      (-(α t * Real.exp (-(euclideanNorm t * y)))) • ∑ o, orientationCoeff 1 o t •
        orientationTerm (fun s => 𝔈 (cliffordExpBoundary s x)) o t := fun x => by
    have he : Real.exp (euclideanNorm t * (-y, x).1) = Real.exp (-(euclideanNorm t * y)) := by
      congr 1; simp only; ring
    rw [cliffordExpLower_eq, map_neg, map_smul, he, smul_neg, smul_smul, neg_smul]
    congr 2
    change (𝔈).toLinearMap (orientationLower (fun s => cliffordExpBoundary s x) t) = _
    rw [← orientationLower_comp_linearMap, orientationLower_eq_sum]
    rfl
  simp_rw [hK]
  rw [integral_smul_orientationSum 1 hφ hφc t, orientationLower_eq_sum, neg_smul, mul_smul]

/-! ## The one-sided limits -/

theorem contDiffOn_orientationSum (σ : ℝ) {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : IsRapidlyDecreasing w) :
    ContDiffOn ℝ ∞ (fun t => ∑ o, orientationCoeff σ o t • orientationTerm w o t)
      {t | t ≠ 0} :=
  ContDiffOn.sum fun o _ =>
    (contDiffOn_orientationCoeff σ o).smul (isRapidlyDecreasing_orientationTerm hw o).1.contDiffOn

/-- **The damped transforms converge under `T`**: for `Φ` smooth off the origin with the weighted
estimates of order `k + 1` on `|t| ≥ ρ`, `⟨T, α e^{−|t| y} Φ⟩ → ⟨T, α Φ⟩` as `y → 0+`. -/
theorem IsTemperedFunctional.tendsto_apply_cutoffExpSmulKernel
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
    {Φ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hΦ : ContDiffOn ℝ ∞ Φ {t | t ≠ 0}) {MΦ : ℝ}
    (hMΦ : ∀ l ≤ k + 1, ∀ t : EuclideanPoint n, ρ ≤ euclideanNorm t →
      (1 + ‖t‖) ^ (k + 1) * ‖iteratedFDerivWithin ℝ l Φ {t | t ≠ 0} t‖ ≤ MΦ) :
    Tendsto (fun y => T fun t => cutoffExpSmulKernel α Φ (√y, t)) (𝓝[>] 0)
      (𝓝 (T fun t => α t • Φ t)) := by
  obtain ⟨M, hM⟩ := exists_weighted_norm_iteratedFDeriv_cutoffExpSmulKernel_le hα hρ hα0 hαb
    hΦ (k + 1) hMΦ
  have hc : ContinuousAt (fun s => T fun t => cutoffExpSmulKernel α Φ (s, t)) 0 :=
    hT.continuousAt_apply_slice (contDiff_cutoffExpSmulKernel hα hρ hα0 hΦ) 0
      one_pos fun s hs j hj t => hM s (by rw [Real.dist_eq, sub_zero] at hs; exact hs.le) j
        (by omega) t
  have h0 : (fun t => cutoffExpSmulKernel α Φ (0, t)) = fun t => α t • Φ t := by
    funext t
    simp [cutoffExpSmulKernel]
  have hsqrt : Tendsto (fun y : ℝ => √y) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.sqrt_zero] at this
  have hlim := hc.tendsto.comp hsqrt
  rw [h0] at hlim
  exact hlim

section OneSided

variable {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
  {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
  {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
  (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
  (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
  {φ : EuclideanPoint n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
include hT hα hρ hα0 hαb hφ hφc

/-- **`∫ φ(x) LT(y, x) dx = ⟨T, α e^{−|t| y} P₊φF⟩`** for `y > 0` [BDS82, 31.10–31.11, p. 258]. -/
theorem integral_smul_cliffordLaplaceUpperDist_eq_orientationUpper {y : ℝ} (hy : 0 < y) :
    ∫ x, φ x • 𝔈 (cliffordLaplaceUpperDist T α (y, x)) =
      T fun t => cutoffExpSmulKernel α (orientationUpper (boundaryFourierScalar φ)) (√y, t) := by
  rw [integral_smul_cliffordLaplaceUpperDist hT hα hρ hα0 hαb hφ.continuous hφc hy]
  congr 1
  funext t
  rw [integral_smul_cutoff_cliffordExpUpper_eq α hφ.continuous hφc y t, cutoffExpSmulKernel,
    Real.sq_sqrt hy.le]

/-- **`∫ φ(x) LT(−y, x) dx = −⟨T, α e^{−|t| y} P₋φF⟩`** for `y > 0`. -/
theorem integral_smul_cliffordLaplaceLowerDist_eq_orientationLower {y : ℝ} (hy : 0 < y) :
    ∫ x, φ x • 𝔈 (cliffordLaplaceLowerDist T α (-y, x)) =
      -T fun t => cutoffExpSmulKernel α (orientationLower (boundaryFourierScalar φ)) (√y, t) := by
  have hΨ := isRapidlyDecreasing_boundaryFourierScalar hφ hφc
  have hK : ContDiff ℝ ∞ fun t =>
      cutoffExpSmulKernel α (orientationLower (boundaryFourierScalar φ)) (√y, t) := by
    have := (contDiff_cutoffExpSmulKernel hα hρ hα0
      (Φ := orientationLower (boundaryFourierScalar φ))
      (by rw [orientationLower_eq_sum]; exact contDiffOn_orientationSum 1 hΨ)).comp
      (contDiff_prodMk_right (√y))
    exact this
  rw [integral_smul_cliffordLaplaceLowerDist hT hα hρ hα0 hαb hφ.continuous hφc
    (neg_lt_zero.2 hy), ← neg_one_smul ℝ (T _), ← hT.map_smul (-1) hK]
  congr 1
  funext t
  rw [integral_smul_cutoff_cliffordExpLower_eq α hφ.continuous hφc y t, Pi.smul_apply,
    cutoffExpSmulKernel, Real.sq_sqrt hy.le, neg_one_smul]

/-- **Theorem 31.10, the upper boundary value tested against `φ`** [BDS82, 31.10, p. 257]:
`∫ φ(x) LT(y, x) dx → ⟨T, α P₊φF⟩` as `y → 0+`, `φF(t) = ∫ φ(x) E(t, (0, x)) dx`, `P₊` the
orientation projection `½(1 − Ω)` [BDS82, 31.16, p. 263]. -/
theorem tendsto_integral_smul_cliffordLaplaceUpperDist :
    Tendsto (fun y => ∫ x, φ x • 𝔈 (cliffordLaplaceUpperDist T α (y, x))) (𝓝[>] 0)
      (𝓝 (T fun t => α t • orientationUpper (boundaryFourierScalar φ) t)) := by
  have hΨ := isRapidlyDecreasing_boundaryFourierScalar hφ hφc
  obtain ⟨MΦ, hMΦ⟩ := exists_weighted_norm_iteratedFDerivWithin_orientation_le (-1) hΨ hρ (k + 1)
  have h := hT.tendsto_apply_cutoffExpSmulKernel hα hρ hα0 hαb
    (Φ := orientationUpper (boundaryFourierScalar φ))
    (by rw [orientationUpper_eq_sum]; exact contDiffOn_orientationSum (-1) hΨ)
    (MΦ := MΦ) (by rw [orientationUpper_eq_sum]; exact hMΦ)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  exact (integral_smul_cliffordLaplaceUpperDist_eq_orientationUpper hT hα hρ hα0 hαb hφ hφc
    hy).symm

/-- **Theorem 31.10, the lower boundary value tested against `φ`** [BDS82, 31.10, p. 257]:
`∫ φ(x) LT(−y, x) dx → −⟨T, α P₋φF⟩` as `y → 0+`. -/
theorem tendsto_integral_smul_cliffordLaplaceLowerDist :
    Tendsto (fun y => ∫ x, φ x • 𝔈 (cliffordLaplaceLowerDist T α (-y, x))) (𝓝[>] 0)
      (𝓝 (-T fun t => α t • orientationLower (boundaryFourierScalar φ) t)) := by
  have hΨ := isRapidlyDecreasing_boundaryFourierScalar hφ hφc
  obtain ⟨MΦ, hMΦ⟩ := exists_weighted_norm_iteratedFDerivWithin_orientation_le 1 hΨ hρ (k + 1)
  have h := hT.tendsto_apply_cutoffExpSmulKernel hα hρ hα0 hαb
    (Φ := orientationLower (boundaryFourierScalar φ))
    (by rw [orientationLower_eq_sum]; exact contDiffOn_orientationSum 1 hΨ)
    (MΦ := MΦ) (by rw [orientationLower_eq_sum]; exact hMΦ)
  refine h.neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  exact (integral_smul_cliffordLaplaceLowerDist_eq_orientationLower hT hα hρ hα0 hαb hφ hφc
    hy).symm

end OneSided

end CliffordAnalysis
