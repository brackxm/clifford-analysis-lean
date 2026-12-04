/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PolyharmonicConvergence
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Liouville's theorem for polyharmonic functions, by finite differences

A polyharmonic function on `ℝᴺ`, `N ≥ 2`, whose coordinates grow at most like `C(1 + |y|)ᵖ` has
vanishing `(p + 1)`-th finite differences in every direction
(`fwdDiff_iter_cliffordCoordinatesL2_eq_zero`): it is a polynomial of degree at most `p` on every
line. This is the form in which [Bra78, Theorems 2.1–2.2] use Liouville's theorem.

## The argument

* **Dilated kernels.** From one reproducing kernel `Φ` for `Δᵐ` supported in `|z| ≤ 1`
  (`exists_polyharmonicKernel`), `Φ_R(s) = R^{−N} Φ(s/R)` is one supported in `|z| ≤ R`: its
  moments are `R^{2i}` times those of `Φ` (`integral_radialDilate`), and it is Lipschitz with
  constant `L R^{−N−1}` (`exists_lipschitz_radial`).
* **One difference.** If `u(x) = ∫ Φ_R(|y − x|) u(y) dy` for all `x`, then
  `u(x + h) − u(x) = ∫ (Φ_R(|y − x − h|) − Φ_R(|y − x|)) u(y) dy`, so
  `|u(x + h) − u(x)| ≤ A |h| M / R` for `R ≥ |h|`, `M` a bound of `u` on `B̄(x, 2R)`
  (`norm_fwdDiff_le_of_reproduced`).
* **Iteration.** Differences of reproduced functions are reproduced, so with `R = 1 + |x| + |h|`
  each difference lowers the growth exponent by one; after `p` of them the function is bounded,
  and one more difference is `O(1/R)` for every `R`, hence `0`
  (`fwdDiff_iter_eq_zero_of_reproduced`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped fwdDiff ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "𝔼" => EuclideanSpace ℝ (Fin N)

/-! ## Dilated kernels -/

/-- The dilated profile `Φ_R(s) = R^{−N} Φ(s/R)`. -/
def radialDilate (N : ℕ) (Φ : ℝ → ℝ) (R s : ℝ) : ℝ := (R ^ N)⁻¹ * Φ (R⁻¹ * s)

/-- **The moments of a dilated profile**: `∫ Φ_R(|z|)|z|^{2i} dz = R^{2i} ∫ Φ(|z|)|z|^{2i} dz`. -/
theorem integral_radialDilate (Φ : ℝ → ℝ) {R : ℝ} (hR : 0 < R) (i : ℕ) :
    ∫ z : 𝔼, radialDilate N Φ R ‖z‖ * (‖z‖ ^ 2) ^ i =
      (R ^ 2) ^ i * ∫ z : 𝔼, Φ ‖z‖ * (‖z‖ ^ 2) ^ i := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure 𝔼)
    (fun z : 𝔼 => (R ^ 2) ^ i * (Φ ‖z‖ * (‖z‖ ^ 2) ^ i)) hR.le
  rw [finrank_euclideanSpace_fin, integral_const_mul] at h
  have hRN : (R ^ N : ℝ) ≠ 0 := pow_ne_zero _ hR.ne'
  have hpt : ∀ z : 𝔼, radialDilate N Φ R ‖z‖ * (‖z‖ ^ 2) ^ i =
      (R ^ N)⁻¹ * ((R ^ 2) ^ i * (Φ ‖R⁻¹ • z‖ * (‖R⁻¹ • z‖ ^ 2) ^ i)) := fun z => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hR), radialDilate]
    have : (R ^ 2) ^ i * ((R⁻¹ * ‖z‖) ^ 2) ^ i = (‖z‖ ^ 2) ^ i := by
      rw [← mul_pow]; congr 1; field_simp
    rw [← this]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_const_mul] at *
  rw [h, smul_eq_mul]
  field_simp

/-- **A smooth radial profile with compact support is Lipschitz on `[0, ∞)`**. -/
theorem exists_lipschitz_radial (hN : 1 ≤ N) {Φ : ℝ → ℝ} {R : ℝ} (hΦR : ∀ s, R ≤ s → Φ s = 0)
    (hK : ContDiff ℝ 1 (fun z : 𝔼 => Φ ‖z‖)) :
    ∃ L, 0 ≤ L ∧ ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Φ a - Φ b| ≤ L * |a - b| := by
  have hcs : HasCompactSupport (fun z : 𝔼 => Φ ‖z‖) := by
    simpa using hasCompactSupport_radial_mul (N := N) hΦR (fun _ => 1)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs hK one_ne_zero
  set e : 𝔼 := EuclideanSpace.single ⟨0, hN⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  refine ⟨C, C.2, fun a b ha hb => ?_⟩
  have h := hC.dist_le_mul (a • e) (b • e)
  have ha' : ‖a • e‖ = a := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg ha]
  have hb' : ‖b • e‖ = b := by rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hb]
  have hd : dist (a • e) (b • e) = |a - b| := by
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  simp only [ha', hb', hd, Real.dist_eq] at h
  exact h

/-! ## One difference -/

/-- `y ↦ Φ(|y − x|) v(y)` is integrable for `v` continuous and `Φ` continuous vanishing on
`[R, ∞)`. -/
theorem integrable_radial_smul {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {R : ℝ} (hΦR : ∀ s, R ≤ s → Φ s = 0)
    {v : 𝔼 → E} (hv : Continuous v) (x : 𝔼) :
    Integrable (fun y => Φ ‖y - x‖ • v y) := by
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.intro (isCompact_closedBall x R) fun y hy => ?_)
  rw [mem_closedBall, dist_eq_norm, not_le] at hy
  rw [hΦR _ hy.le, zero_smul]

/-- **One difference of a reproduced function**: if `u(x) = ∫ Φ(|y − x|) u(y) dy` for all `x`,
`Φ` vanishing on `[R, ∞)` and `L`-Lipschitz on `[0, ∞)`, and `|u| ≤ M` on `B̄(x, R + |h|)`, then
`|u(x + h) − u(x)| ≤ L |h| M |B̄(x, R + |h|)|`. -/
theorem norm_fwdDiff_le_of_reproduced {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {R L : ℝ}
    (hΦR : ∀ s, R ≤ s → Φ s = 0) (hL0 : 0 ≤ L)
    (hL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Φ a - Φ b| ≤ L * |a - b|) {u : 𝔼 → E} (hu : Continuous u)
    (hrep : ∀ x, ∫ y, Φ ‖y - x‖ • u y = u x) (x h : 𝔼) {M : ℝ}
    (hM : ∀ y ∈ closedBall x (R + ‖h‖), ‖u y‖ ≤ M) :
    ‖(Δ_[h] u) x‖ ≤ L * ‖h‖ * M * volume.real (closedBall x (R + ‖h‖)) := by
  rw [fwdDiff, ← hrep (x + h), ← hrep x, ← integral_sub (integrable_radial_smul hΦ hΦR hu _)
    (integrable_radial_smul hΦ hΦR hu _)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall x (R + ‖h‖)) ?_]
  · refine norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top fun y hy => ?_
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul ?_ (hM y hy) (norm_nonneg _) (by positivity)
    refine (hL _ _ (norm_nonneg _) (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
    rw [show y - (x + h) - (y - x) = -h by abel, norm_neg]
  · intro y hy
    rw [mem_closedBall, dist_eq_norm, not_le] at hy
    have h1 : R ≤ ‖y - (x + h)‖ := by
      have := norm_sub_norm_le (y - x) h
      rw [show y - x - h = y - (x + h) by abel] at this
      linarith
    simp [hΦR _ h1, hΦR _ (show R ≤ ‖y - x‖ by linarith [norm_nonneg h])]

/-- A function reproduced by all the dilates of `Φ`. -/
def IsRadialReproduced (Φ : ℝ → ℝ) (u : 𝔼 → E) : Prop :=
  Continuous u ∧ ∀ R > 0, ∀ x, ∫ y, radialDilate N Φ R ‖y - x‖ • u y = u x

theorem continuous_radialDilate {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (R : ℝ) :
    Continuous (radialDilate N Φ R) := by
  unfold radialDilate; fun_prop

theorem radialDilate_eq_zero {Φ : ℝ → ℝ} (hΦ1 : ∀ s, 1 ≤ s → Φ s = 0) {R : ℝ} (hR : 0 < R) :
    ∀ s, R ≤ s → radialDilate N Φ R s = 0 := fun s hs => by
  rw [radialDilate, hΦ1 _ (by rw [inv_mul_eq_div, le_div_iff₀ hR]; linarith), mul_zero]

/-- **The difference of a reproduced function is reproduced**. -/
theorem IsRadialReproduced.fwdDiff {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (hΦ1 : ∀ s, 1 ≤ s → Φ s = 0)
    {u : 𝔼 → E} (hu : IsRadialReproduced Φ u) (h : 𝔼) :
    IsRadialReproduced Φ (Δ_[h] u) := by
  refine ⟨by have := hu.1; unfold _root_.fwdDiff; fun_prop, fun R hR x => ?_⟩
  have hc := continuous_radialDilate (N := N) hΦ R
  have hz := radialDilate_eq_zero (N := N) hΦ1 hR
  simp only [_root_.fwdDiff, smul_sub]
  have hc' : Continuous fun y => u (y + h) := by have := hu.1; fun_prop
  rw [integral_sub (integrable_radial_smul (v := fun y => u (y + h)) hc hz hc' x)
    (integrable_radial_smul hc hz hu.1 x), hu.2 R hR x]
  congr 1
  have := integral_add_right_eq_self (μ := (volume : Measure 𝔼))
    (fun y => radialDilate N Φ R ‖y - (x + h)‖ • u y) h
  simp only [show ∀ y : 𝔼, y + h - (x + h) = y - x from fun y => by abel] at this
  rw [this, hu.2 R hR]

theorem IsRadialReproduced.fwdDiff_iter {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (hΦ1 : ∀ s, 1 ≤ s → Φ s = 0) {u : 𝔼 → E} (hu : IsRadialReproduced Φ u) (h : 𝔼) :
    ∀ q, IsRadialReproduced Φ ((Δ_[h])^[q] u)
  | 0 => hu
  | q + 1 => by
    rw [Function.iterate_succ_apply']
    exact (hu.fwdDiff_iter hΦ hΦ1 h q).fwdDiff hΦ hΦ1 h

/-- **One difference, with dilates**: for `u` reproduced by every `Φ_R`, `R ≥ |h|`, and `|u| ≤ M`
on `B̄(x, 2R)`, `|u(x + h) − u(x)| ≤ A |h| M / R`, `A` depending on `Φ` only. -/
theorem exists_norm_fwdDiff_le {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (hΦ1 : ∀ s, 1 ≤ s → Φ s = 0) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Φ a - Φ b| ≤ L * |a - b|) :
    ∃ A, 0 ≤ A ∧ ∀ u : 𝔼 → E, IsRadialReproduced Φ u → ∀ (x h : 𝔼) {R M : ℝ}, 0 < R → ‖h‖ ≤ R →
      (∀ y ∈ closedBall x (2 * R), ‖u y‖ ≤ M) → ‖(Δ_[h] u) x‖ ≤ A * ‖h‖ * M / R := by
  refine ⟨L * 2 ^ N * volume.real (ball (0 : 𝔼) 1), by positivity, fun u hu x h R M hR hhR hM => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_closedBall_self (by linarith)))
  have hRN : (0 : ℝ) < R ^ N := pow_pos hR N
  have hLR : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |radialDilate N Φ R a - radialDilate N Φ R b| ≤ ((R ^ N)⁻¹ * L * R⁻¹) * |a - b| :=
    fun a b ha hb => by
      rw [radialDilate, radialDilate, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hRN)]
      have := hL _ _ (mul_nonneg (inv_nonneg.2 hR.le) ha) (mul_nonneg (inv_nonneg.2 hR.le) hb)
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hR)] at this
      calc (R ^ N)⁻¹ * |Φ (R⁻¹ * a) - Φ (R⁻¹ * b)| ≤ (R ^ N)⁻¹ * (L * (R⁻¹ * |a - b|)) :=
            mul_le_mul_of_nonneg_left this (inv_nonneg.2 hRN.le)
        _ = _ := by ring
  have hb := norm_fwdDiff_le_of_reproduced (continuous_radialDilate hΦ R)
    (radialDilate_eq_zero hΦ1 hR) (by positivity) hLR hu.1 (hu.2 R hR) x h
    (M := M) fun y hy => hM y (closedBall_subset_closedBall (by linarith) hy)
  have hvol : volume.real (closedBall x (R + ‖h‖)) ≤ (2 * R) ^ N * volume.real (ball (0 : 𝔼) 1) := by
    rw [Measure.addHaar_real_closedBall _ _ (by positivity), finrank_euclideanSpace_fin]
    gcongr; linarith
  calc ‖(Δ_[h] u) x‖ ≤ (R ^ N)⁻¹ * L * R⁻¹ * ‖h‖ * M * volume.real (closedBall x (R + ‖h‖)) := hb
    _ ≤ (R ^ N)⁻¹ * L * R⁻¹ * ‖h‖ * M * ((2 * R) ^ N * volume.real (ball (0 : 𝔼) 1)) := by
      gcongr
    _ = L * 2 ^ N * volume.real (ball (0 : 𝔼) 1) * ‖h‖ * M / R := by
      rw [mul_pow]; field_simp

/-! ## Iteration -/

/-- **Liouville's theorem by finite differences**: a function reproduced by every dilate of a
Lipschitz profile `Φ` and of growth `C(1 + |y|)ᵖ` has vanishing `(p + 1)`-th differences. -/
theorem fwdDiff_iter_eq_zero_of_reproduced {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (hΦ1 : ∀ s, 1 ≤ s → Φ s = 0) {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |Φ a - Φ b| ≤ L * |a - b|) {u : 𝔼 → E}
    (hu : IsRadialReproduced Φ u) {C : ℝ} {p : ℕ} (hg : ∀ y, ‖u y‖ ≤ C * (1 + ‖y‖) ^ p)
    (h x : 𝔼) : ((Δ_[h])^[p + 1] u) x = 0 := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_fwdDiff_le (N := N) (E := E) hΦ hΦ1 hL0 hL
  have hrep := hu.fwdDiff_iter hΦ hΦ1 h
  -- the growth drops by one with each difference
  have hgrow : ∀ q ≤ p, ∃ B, ∀ y, ‖((Δ_[h])^[q] u) y‖ ≤ B * (1 + ‖y‖) ^ (p - q) := by
    intro q
    induction q with
    | zero => exact fun _ => ⟨C, by simpa using hg⟩
    | succ q ih =>
      intro hq
      obtain ⟨B, hB⟩ := ih (by omega)
      refine ⟨A * ‖h‖ * (B * (3 * (1 + ‖h‖)) ^ (p - q)), fun y => ?_⟩
      have hB0 : 0 ≤ B := by
        have := (norm_nonneg _).trans (hB 0)
        simpa using this
      set R := 1 + ‖y‖ + ‖h‖
      have hR : 0 < R := by positivity
      have hM : ∀ z ∈ closedBall y (2 * R), ‖((Δ_[h])^[q] u) z‖ ≤
          B * (3 * (1 + ‖h‖)) ^ (p - q) * (1 + ‖y‖) ^ (p - q) := fun z hz => by
        refine (hB z).trans ?_
        rw [mul_assoc, ← mul_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hB0
        rw [mem_closedBall, dist_eq_norm] at hz
        have := norm_le_norm_add_norm_sub' z y
        nlinarith [norm_nonneg h, norm_nonneg y]
      have h1 := hA _ (hrep q) y h hR (by linarith [norm_nonneg y]) hM
      rw [Function.iterate_succ_apply']
      refine h1.trans ?_
      have hpq : p - q = (p - (q + 1)) + 1 := by omega
      rw [div_le_iff₀ hR, hpq, pow_succ]
      have hyR : 1 + ‖y‖ ≤ R := by linarith [norm_nonneg h]
      have : 0 ≤ A * ‖h‖ * (B * (3 * (1 + ‖h‖)) ^ (p - (q + 1) + 1)) * (1 + ‖y‖) ^ (p - (q + 1)) := by
        positivity
      calc A * ‖h‖ * (B * (3 * (1 + ‖h‖)) ^ (p - (q + 1) + 1) * ((1 + ‖y‖) ^ (p - (q + 1)) *
            (1 + ‖y‖))) = A * ‖h‖ * (B * (3 * (1 + ‖h‖)) ^ (p - (q + 1) + 1)) *
            (1 + ‖y‖) ^ (p - (q + 1)) * (1 + ‖y‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hyR this
  obtain ⟨B, hB⟩ := hgrow p le_rfl
  simp only [Nat.sub_self, pow_zero, mul_one] at hB
  -- one more difference is `O(1/R)` for every `R`
  rw [Function.iterate_succ_apply', ← norm_le_zero_iff]
  refine ge_of_tendsto (tendsto_const_nhds.div_atTop tendsto_id :
    Tendsto (fun R : ℝ => A * ‖h‖ * B / R) atTop (𝓝 0)) ?_
  filter_upwards [eventually_ge_atTop (‖h‖ + 1)] with R hR
  exact hA _ (hrep p) x h (by linarith [norm_nonneg h]) (by linarith) fun z _ => hB z

/-- **Liouville's theorem for polyharmonic functions of polynomial growth**, by finite
differences, `N ≥ 2`: if `f` is smooth on `ℝᴺ` with `Δᵐ f = 0` and its coordinates are bounded by
`C(1 + |y|)ᵖ`, their `(p + 1)`-th differences vanish in every direction. -/
theorem fwdDiff_iter_cliffordCoordinatesL2_eq_zero (hN : 2 ≤ N) {m : ℕ}
    {f : EuclideanPoint N → EuclideanCliffordAlgebra N} (hf : CliffordSmoothOn f univ)
    (hΔ : ∀ y, (smoothLaplacian^[m] f) y = 0) {C : ℝ} {p : ℕ}
    (hg : ∀ y, ‖cliffordCoordinatesL2 f y‖ ≤ C * (1 + ‖y‖) ^ p) (h x : 𝔼) :
    ((Δ_[h])^[p + 1] (cliffordCoordinatesL2 f)) x = 0 := by
  obtain ⟨Φ, hΦ, hΦ1, hK, hmom⟩ := exists_polyharmonicKernel (N := N) m one_pos
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_radial (N := N) (by omega) hΦ1
    (hK.of_le (by exact_mod_cast le_top))
  have hc : Continuous (cliffordCoordinatesL2 f) := by
    have := hf.contDiffOn_cliffordCoordinatesL2
    rw [preimage_univ] at this
    exact (contDiffOn_univ.1 this).continuous
  refine fwdDiff_iter_eq_zero_of_reproduced hΦ.continuous hΦ1 hL0 hL
    ⟨hc, fun R hR x => ?_⟩ hg h x
  refine integral_radial_smul_eq_of_polyharmonic hN (Φ := radialDilate N Φ R) ?_ hR
    (radialDilate_eq_zero hΦ1 hR) (fun i hi => ?_) isOpen_univ hf (fun y _ => hΔ y)
    (ρ := 2 * R) (by linarith) fun _ _ => mem_univ _
  · unfold radialDilate
    exact (contDiff_const.mul (hΦ.comp (contDiff_const.mul contDiff_id))).of_le
      (by exact_mod_cast le_top)
  · rw [integral_radialDilate Φ hR, hmom i hi]
    split_ifs with h0
    · subst h0; simp
    · simp

end CliffordAnalysis
