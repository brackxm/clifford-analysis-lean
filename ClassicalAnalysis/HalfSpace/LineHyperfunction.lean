/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.UpperHalfPlaneLog
public import ClassicalAnalysis.DistributionTheory.TemperedReflection

/-!
# Hyperfunctions on the line: boundary values from both half-planes

[BDeBDeS15, §1, Remark 5.2]: the one-dimensional hyperfunctions `Y(x)`, `δ(x)`, `−(1/π)Pv 1/x`,
`xY(−x)`, `x(ln|x| − 1)` are the jumps across `ℝ` of `−(1/2πi)ln(−z)`, `−(1/2πi)/z`, `∓(1/2π)/z`,
`(1/2πi)z(ln z − 1)`, `±½z(ln z − 1)`, the limits taken against Schwartz functions, from the upper
and the lower half-plane (the branch of `ln` cut along the negative real axis).

* `norm_log_le_of_re` — `|ln z| ≤ 2|x|^{−1/2} + 2|x| + π` for `|x| ≤ |z| ≤ |x| + 1`, `x = Re z`;
* `tendsto_integral_of_dominated_line` — dominated convergence against Schwartz functions with
  such bounds;
* `tendsto_integral_inv_lowerHalfPlane` — `1/(x − iy) → Pv 1/x + iπδ`;
* `tendsto_integral_log_lowerHalfPlane`, `tendsto_integral_log_line` —
  `ln(x + iys) → ln|x| + iπsY(−x)`, `s = ±1`;
* `tendsto_integral_mul_log_sub_one_line` — `z(ln z − 1) → x(ln|x| ± iπY(−x) − 1)`.

Clifford-free.  See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real Set Complex
open scoped SchwartzMap

namespace ClassicalAnalysis

local notation "𝔼₁" => EuclideanSpace ℝ (Fin 1)

/-- **`1/(x − iy) → Pv 1/x + iπδ`** as `y → 0+`, against Schwartz functions. -/
theorem tendsto_integral_inv_lowerHalfPlane (φ : 𝓢(𝔼₁, ℂ)) :
    Tendsto (fun y : ℝ => ∫ x : 𝔼₁, (((x 0 : ℂ) - y * I)⁻¹) * φ x) (𝓝[>] 0)
      (𝓝 (pvInvLine φ + π * I * φ 0)) := by
  have hPA := isPowerSymbol_chainA (m := 1) (k := -1) (by norm_num) le_rfl
  have hPB := isPowerSymbol_chainB (m := 1) (k := -1) (by norm_num) le_rfl 0
  have hA := tendsto_integral_halfSpaceExt_mul hPA φ
  have hB := tendsto_integral_halfSpaceExt_mul hPB φ
  rw [← chainDistA, chainDistA_neg_one_zero_eq_delta one_pos, TemperedDistribution.delta_apply]
    at hA
  rw [← chainDistB, chainDistB_neg_one_line] at hB
  have hlim := (hB.const_mul (-(π : ℂ))).add (hA.const_mul ((π : ℂ) * I))
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [show pvInvLine φ + π * I * φ 0 = -(π : ℂ) * (((-(1 / π : ℂ)) • pvInvLine) φ) +
    (π * I) * φ 0 by simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; field_simp]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have iA := (isFunctionDist_symbolDist_halfSpaceExt hPA hy).integrable φ
  have iB := (isFunctionDist_symbolDist_halfSpaceExt hPB hy).integrable φ
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (iB.const_mul _) (iA.const_mul _)]
  have hy' : (0 : ℝ) < y := hy
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have eA : halfSpaceExt (fun ξ : 𝔼₁ => expC 0 ξ * chainSymbol (-1) ξ) (x, y) =
      chainKernelA (-1) (x, y) := by
    simp only [chainKernelA, expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  have eB : halfSpaceExt (fun ξ : 𝔼₁ => expC 0 ξ * (chainSymbol (-1) ξ * -rieszCoordSymbol 0 ξ))
      (x, y) = chainKernelB (-1) 0 (x, y) := by
    simp only [chainKernelB, expC, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hx2 := norm_sq_line x
  have hu : 0 < y ^ 2 + x 0 ^ 2 := by positivity
  have hz : (x 0 : ℂ) - y * I ≠ 0 := fun h => hy.ne' (by simpa using congrArg Complex.im h)
  rw [eA, eB, chainKernelA_neg_one hy, chainKernelB_neg_one hy, halfSpacePoisson_eq_rpow,
    halfSpaceConjPoisson, hx2]
  simp only [Nat.cast_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one,
    Real.rpow_neg_one, Real.Gamma_one]
  have hr0 : (y : ℂ) ^ 2 + (x 0 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hu.ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **`|ln z| ≤ 2|x|^{−1/2} + 2|x| + π`** for `|x| ≤ |z| ≤ |x| + 1`, `x ≠ 0`. -/
theorem norm_log_le_of_re {z : ℂ} {x : ℝ} (hx : x ≠ 0) (h1 : |x| ≤ ‖z‖) (h2 : ‖z‖ ≤ |x| + 1) :
    ‖Complex.log z‖ ≤ 2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π := by
  have hax : 0 < |x| := abs_pos.2 hx
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le hax h1
  have hl1 : Real.log |x| ≤ Real.log ‖z‖ := Real.log_le_log hax h1
  have hl2 : Real.log ‖z‖ ≤ |x| := by
    have := Real.log_le_sub_one_of_pos hzpos; linarith
  have hla := abs_log_le_two_mul_rpow_add _ hax.le
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  have := Complex.abs_arg_le_pi z
  have hr : 0 ≤ |x| ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg x) _
  have hab := abs_le.1 hla
  have : |Real.log ‖z‖| ≤ 2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| := by
    rw [abs_le]; constructor <;> linarith [hab.1, abs_nonneg x]
  linarith

theorem norm_le_of_re_add_im {x y : ℝ} (hy : |y| < 1) :
    |x| ≤ ‖(x : ℂ) + y * I‖ ∧ ‖(x : ℂ) + y * I‖ ≤ |x| + 1 := by
  refine ⟨?_, ?_⟩
  · have := Complex.abs_re_le_norm ((x : ℂ) + y * I); simpa using this
  · calc ‖(x : ℂ) + y * I‖ ≤ ‖(x : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ ≤ |x| + 1 := by simp [hy.le]

theorem integrable_bound_line_aux (φ : 𝓢(ℝ, ℂ)) :
    Integrable fun x : ℝ => (2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π) * (|x| + 1) * ‖φ x‖ := by
  have i1 := integrable_norm_rpow_mul_schwartz φ (σ := (1 / 2 : ℝ)) (by norm_num)
  have i2 := integrable_norm_rpow_mul_schwartz φ (σ := -(1 / 2 : ℝ)) (by norm_num)
  have i3 := integrable_norm_rpow_mul_schwartz φ (σ := 2) (by norm_num)
  have i4 := integrable_norm_rpow_mul_schwartz φ (σ := 1) (by simp)
  refine ((((((i1.const_mul 2).add (i2.const_mul 2)).add (i3.const_mul 2)).add
    (i4.const_mul 2)).add (i4.const_mul π)).add (φ.integrable.norm.const_mul π)).congr
    (?_ : _ =ᵐ[volume] _)
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
  have hax : 0 < |x| := abs_pos.2 hx
  simp only [Pi.add_apply, Real.norm_eq_abs, Real.rpow_one]
  have e1 : |x| ^ (-(1 / 2 : ℝ)) * |x| = |x| ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hax.ne']; norm_num
  have e2 : |x| ^ (2 : ℝ) = |x| * |x| := by rw [Real.rpow_two]; ring
  rw [e2]
  linear_combination (-2 * ‖φ x‖) * e1

/-- **Dominated convergence against Schwartz functions on the line** with the bound
`(2|x|^{−1/2} + 2|x| + π)(|x| + 1)`. -/
theorem tendsto_integral_of_dominated_line {F : ℝ → ℝ → ℂ} {g : ℝ → ℂ} (φ : 𝓢(ℝ, ℂ)) (C : ℝ)
    (hmeas : ∀ᶠ y in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F y))
    (hbound : ∀ᶠ y in 𝓝[>] (0 : ℝ), ∀ x : ℝ, x ≠ 0 →
      ‖F y x‖ ≤ C * ((2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π) * (|x| + 1)))
    (hlim : ∀ x : ℝ, x ≠ 0 → Tendsto (fun y => F y x) (𝓝[>] 0) (𝓝 (g x))) :
    Tendsto (fun y => ∫ x, F y x * φ x) (𝓝[>] 0) (𝓝 (∫ x, g x * φ x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * ((2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π) * (|x| + 1) * ‖φ x‖)) ?_ ?_ ?_ ?_
  · filter_upwards [hmeas] with y hy
    exact hy.mul φ.continuous.aestronglyMeasurable
  · filter_upwards [hbound] with y hy
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    rw [norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hy x hx) (norm_nonneg _)
  · exact (integrable_bound_line_aux φ).const_mul C
  · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    exact (hlim x hx).mul_const _

/-- **`ln(x − iy) → ln|x| − iπY(−x)`** as `y → 0+`. -/
theorem tendsto_integral_log_lowerHalfPlane (φ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun y : ℝ => ∫ x : ℝ, Complex.log (x - y * I) * φ x) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (((Real.log |x| : ℝ) : ℂ) - if x < 0 then (π : ℂ) * I else 0) * φ x)) := by
  refine tendsto_integral_of_dominated_line φ 1 ?_ ?_ fun x hx => ?_
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) - y * I).clog fun x =>
      Or.inr (by simp [hy.ne'])).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy x hx
    have h := norm_le_of_re_add_im (x := x) (y := -y) (by rw [abs_neg, abs_of_pos hy.1]; exact hy.2)
    have hz : (x : ℂ) + ((-y : ℝ) : ℂ) * I = (x : ℂ) - y * I := by push_cast; ring
    rw [hz] at h
    rw [one_mul]
    refine (norm_log_le_of_re hx h.1 h.2).trans (le_mul_of_one_le_right (by positivity)
      (by linarith [abs_nonneg x]))
  · have hcont : Tendsto (fun y : ℝ => (x : ℂ) - y * I) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
      have : Continuous fun y : ℝ => (x : ℂ) - y * I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hlim := tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
        (z := (x : ℂ)) (by simpa using hneg) (by simp)
      have h2 : Tendsto (fun y : ℝ => (x : ℂ) - y * I) (𝓝[>] 0)
          (𝓝[{z : ℂ | z.im < 0}] (x : ℂ)) :=
        tendsto_nhdsWithin_iff.2 ⟨hcont, by
          filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
          simp [hy]⟩
      have hv : (((Real.log |x| : ℝ) : ℂ) - if x < 0 then (π : ℂ) * I else 0) =
          ((Real.log ‖(x : ℂ)‖ : ℝ) : ℂ) - π * I := by
        simp only [hneg, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs]
      rw [hv]; exact hlim.comp h2
    · have hlim := (continuousAt_clog (x := (x : ℂ)) (Or.inl (by simpa using hpos))).tendsto
      have hv : (((Real.log |x| : ℝ) : ℂ) - if x < 0 then (π : ℂ) * I else 0) =
          Complex.log (x : ℂ) := by
        simp only [not_lt.2 hpos.le, ↓reduceIte, sub_zero, abs_of_pos hpos]
        rw [Complex.ofReal_log hpos.le]
      rw [hv]; exact hlim.comp hcont

theorem tendsto_add_mul_I_nhdsGT (x : ℝ) (c : ℂ) :
    Tendsto (fun y : ℝ => (x : ℂ) + y * c) (𝓝[>] 0) (𝓝 (x : ℂ)) := by
  have : Continuous fun y : ℝ => (x : ℂ) + y * c := by fun_prop
  simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The limits of `ln w` at `x ≠ 0` from `Im w > 0` and `Im w < 0`. -/
theorem tendsto_log_of_im (x : ℝ) (hx : x ≠ 0) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun y : ℝ => Complex.log ((x : ℂ) + y * (s * I))) (𝓝[>] 0)
      (𝓝 (((Real.log |x| : ℝ) : ℂ) + if x < 0 then (s * π : ℂ) * I else 0)) := by
  have hcont := tendsto_add_mul_I_nhdsGT x (s * I)
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rcases hs with rfl | rfl
    · have hlim := tendsto_log_nhdsWithin_im_nonneg_of_re_neg_of_im_zero
        (z := (x : ℂ)) (by simpa using hneg) (by simp)
      refine (show (((Real.log |x| : ℝ) : ℂ) + if x < 0 then ((1 : ℝ) * π : ℂ) * I else 0) =
        ((Real.log ‖(x : ℂ)‖ : ℝ) : ℂ) + π * I by simp [hneg]) ▸ hlim.comp ?_
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simp [hy.le]
    · have hlim := tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
        (z := (x : ℂ)) (by simpa using hneg) (by simp)
      refine (show (((Real.log |x| : ℝ) : ℂ) + if x < 0 then ((-1 : ℝ) * π : ℂ) * I else 0) =
        ((Real.log ‖(x : ℂ)‖ : ℝ) : ℂ) - π * I by simp [hneg]; ring) ▸ hlim.comp ?_
      refine tendsto_nhdsWithin_iff.2 ⟨hcont, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
      simp [hy]
  · have hlim := (continuousAt_clog (x := (x : ℂ)) (Or.inl (by simpa using hpos))).tendsto
    have hv : (((Real.log |x| : ℝ) : ℂ) + if x < 0 then (s * π : ℂ) * I else 0) =
        Complex.log (x : ℂ) := by
      simp only [not_lt.2 hpos.le, ↓reduceIte, add_zero, abs_of_pos hpos]
      rw [Complex.ofReal_log hpos.le]
    rw [hv]; exact hlim.comp hcont

theorem im_add_mul_ne (x : ℝ) {y : ℝ} (hy : 0 < y) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    ((x : ℂ) + y * (s * I)).im ≠ 0 := by
  rcases hs with rfl | rfl <;> simp [hy.ne']

theorem norm_bound_of (x : ℝ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    |x| ≤ ‖(x : ℂ) + y * (s * I)‖ ∧ ‖(x : ℂ) + y * (s * I)‖ ≤ |x| + 1 := by
  have h := norm_le_of_re_add_im (x := x) (y := y * s)
    (by rcases hs with rfl | rfl <;> simp [abs_of_pos hy.1, hy.2])
  rwa [show (x : ℂ) + ((y * s : ℝ) : ℂ) * I = (x : ℂ) + y * (s * I) by push_cast; ring] at h

/-- **`ln(x + iys) → ln|x| + iπsY(−x)`**, `s = ±1`, against Schwartz functions. -/
theorem tendsto_integral_log_line (φ : 𝓢(ℝ, ℂ)) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun y : ℝ => ∫ x : ℝ, Complex.log ((x : ℂ) + y * (s * I)) * φ x) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (((Real.log |x| : ℝ) : ℂ) + if x < 0 then (s * π : ℂ) * I else 0) * φ x)) := by
  refine tendsto_integral_of_dominated_line φ 1 ?_ ?_ fun x hx => tendsto_log_of_im x hx s hs
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * (s * I)).clog fun x =>
      Or.inr (im_add_mul_ne x hy s hs)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy x hx
    obtain ⟨h1, h2⟩ := norm_bound_of x hy s hs
    rw [one_mul]
    exact (norm_log_le_of_re hx h1 h2).trans (le_mul_of_one_le_right (by positivity)
      (by linarith [abs_nonneg x]))

/-- **`z(ln z − 1) → x(ln|x| + iπsY(−x) − 1)`**, `z = x + iys`, `s = ±1`. -/
theorem tendsto_integral_mul_log_sub_one_line (φ : 𝓢(ℝ, ℂ)) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Tendsto (fun y : ℝ => ∫ x : ℝ, ((x : ℂ) + y * (s * I)) *
        (Complex.log ((x : ℂ) + y * (s * I)) - 1) * φ x) (𝓝[>] 0)
      (𝓝 (∫ x : ℝ, (x : ℂ) * ((((Real.log |x| : ℝ) : ℂ) + if x < 0 then (s * π : ℂ) * I else 0) -
        1) * φ x)) := by
  refine tendsto_integral_of_dominated_line φ 2 ?_ ?_ fun x hx =>
    (tendsto_add_mul_I_nhdsGT x (s * I)).mul ((tendsto_log_of_im x hx s hs).sub_const 1)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact ((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * (s * I)).mul
      (((by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * (s * I)).clog fun x =>
        Or.inr (im_add_mul_ne x hy s hs)).sub continuous_const)).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy x hx
    obtain ⟨h1, h2⟩ := norm_bound_of x hy s hs
    have hl := norm_log_le_of_re hx h1 h2
    have hB : (1 : ℝ) ≤ 2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π := by
      have := Real.rpow_nonneg (abs_nonneg x) (-(1 / 2 : ℝ)); have := Real.pi_gt_three
      linarith [abs_nonneg x]
    rw [norm_mul]
    calc ‖(x : ℂ) + y * (s * I)‖ * ‖Complex.log ((x : ℂ) + y * (s * I)) - 1‖
        ≤ (|x| + 1) * (2 * (2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π)) := by
          refine mul_le_mul h2 ?_ (norm_nonneg _) (by positivity)
          calc _ ≤ ‖Complex.log ((x : ℂ) + y * (s * I))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ ≤ _ := by rw [norm_one]; linarith
      _ = 2 * ((2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π) * (|x| + 1)) := by ring

/-! ## The hyperfunctions on the line -/

theorem integral_comp_neg_mul (f : ℝ → ℂ) (φ : 𝓢(ℝ, ℂ)) :
    ∫ x, f (-x) * φ x = ∫ u, f u * schwartzFlip ℝ φ u := by
  rw [← integral_neg_eq_self (fun u => f u * schwartzFlip ℝ φ u)]
  simp [schwartzFlip_apply]

theorem integrable_bound_line (φ : 𝓢(ℝ, ℂ)) (C : ℝ) {g : ℝ → ℂ} (hg : AEStronglyMeasurable g)
    (hb : ∀ x : ℝ, x ≠ 0 → ‖g x‖ ≤ C * ((2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π) * (|x| + 1))) :
    Integrable fun x => g x * φ x := by
  refine Integrable.mono' ((integrable_bound_line_aux φ).const_mul C)
    (hg.mul φ.continuous.aestronglyMeasurable) ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
  rw [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)

theorem integrable_log_ite_line (ψ : 𝓢(ℝ, ℂ)) {a : ℂ} (ha : ‖a‖ ≤ π) :
    Integrable fun u : ℝ => (((Real.log |u| : ℝ) : ℂ) + if u < 0 then a else 0) * ψ u := by
  refine integrable_bound_line ψ 1 ?_ fun u hu => ?_
  · exact ((Complex.measurable_ofReal.comp (Real.measurable_log.comp continuous_abs.measurable)).add
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)).aestronglyMeasurable
  · have hla := abs_log_le_two_mul_rpow_add |u| (abs_nonneg u)
    have hite : ‖(if u < 0 then a else 0)‖ ≤ π := by
      split_ifs
      · exact ha
      · simp [Real.pi_pos.le]
    have h1 : ‖(((Real.log |u| : ℝ) : ℂ) + if u < 0 then a else 0)‖ ≤
        2 * |u| ^ (-(1 / 2 : ℝ)) + |u| + π := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have := Real.rpow_nonneg (abs_nonneg u) (-(1 / 2 : ℝ))
    rw [one_mul]
    refine h1.trans ?_
    nlinarith [abs_nonneg u, Real.pi_pos]

/-- **[BDeBDeS15, (1.1)]**: `Y(x) ↔ (−(1/2πi)ln(−z), −(1/2πi)ln(−z))`: for every Schwartz `φ`
the limits `y → 0±` of `∫ −(1/2πi)ln(−(x + iy))φ(x) dx` exist and differ by `∫₀^∞ φ`. -/
theorem hyperfunction_heaviside (φ : 𝓢(ℝ, ℂ)) :
    ∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : ℝ, (-(1 / (2 * π * I)) * Complex.log (-((x : ℂ) + y * I))) * φ x)
        (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : ℝ, (-(1 / (2 * π * I)) * Complex.log (-((x : ℂ) - y * I))) * φ x)
        (𝓝[>] 0) (𝓝 L₂) ∧
      ∫ x : ℝ, (if 0 < x then (1 : ℂ) else 0) * φ x = L₁ - L₂ := by
  set ψ := schwartzFlip ℝ φ
  have hU := (tendsto_integral_log_line ψ (-1) (Or.inr rfl)).const_mul (-(1 / (2 * π * I)))
  have hL := (tendsto_integral_log_line ψ 1 (Or.inl rfl)).const_mul (-(1 / (2 * π * I)))
  have key : ∀ (y : ℝ) (sg : ℝ) (c : ℂ), c * ∫ u : ℝ, Complex.log ((u : ℂ) + y * ((sg : ℂ) * I)) * ψ u =
      ∫ x : ℝ, (c * Complex.log (((-x : ℝ) : ℂ) + y * ((sg : ℂ) * I))) * φ x := fun y sg c => by
    rw [← integral_const_mul]
    refine (integral_congr_ae (Eventually.of_forall fun u => ?_)).trans
      (integral_comp_neg_mul (fun u : ℝ => c * Complex.log ((u : ℂ) + y * ((sg : ℂ) * I))) φ).symm
    simp only [ψ]; ring
  refine ⟨_, _, hU.congr fun y => ?_, hL.congr fun y => ?_, ?_⟩
  · rw [key]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    push_cast; ring_nf
  · rw [key]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    push_cast; ring_nf
  · have iA := integrable_log_ite_line ψ (a := ((-1 : ℝ) * π : ℂ) * I) (by simp)
    have iB := integrable_log_ite_line ψ (a := ((1 : ℝ) * π : ℂ) * I) (by simp)
    rw [← mul_sub, ← integral_sub iA iB, ← integral_const_mul]
    have h := integral_comp_neg_mul (fun u : ℝ => if u < 0 then (1 : ℂ) else 0) φ
    simp only [neg_lt_zero] at h
    rw [h]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    dsimp only
    split_ifs
    · push_cast; field_simp; simp only [ψ]; ring
    · simp

/-- **[BDeBDeS15, (1.2)]**: `δ(x) ↔ (−(1/2πi)(1/z), −(1/2πi)(1/z))` on the line. -/
theorem hyperfunction_delta (φ : 𝓢(𝔼₁, ℂ)) :
    ∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : 𝔼₁, (-(1 / (2 * π * I)) * ((x 0 : ℂ) + y * I)⁻¹) * φ x)
        (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : 𝔼₁, (-(1 / (2 * π * I)) * ((x 0 : ℂ) - y * I)⁻¹) * φ x)
        (𝓝[>] 0) (𝓝 L₂) ∧
      φ 0 = L₁ - L₂ := by
  refine ⟨_, _, ((tendsto_integral_inv_upperHalfPlane φ).const_mul (-(1 / (2 * π * I)))).congr
    fun y => ?_, ((tendsto_integral_inv_lowerHalfPlane φ).const_mul (-(1 / (2 * π * I)))).congr
    fun y => ?_, ?_⟩
  · rw [← integral_const_mul]; simp only [mul_assoc]
  · rw [← integral_const_mul]; simp only [mul_assoc]
  · have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf

/-- **[BDeBDeS15, (1.3)]**: `−(1/π)Pv(1/x) ↔ (−(1/2π)(1/z), (1/2π)(1/z))` on the line. -/
theorem hyperfunction_pv (φ : 𝓢(𝔼₁, ℂ)) :
    ∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : 𝔼₁, (-(1 / (2 * π)) * ((x 0 : ℂ) + y * I)⁻¹) * φ x)
        (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : 𝔼₁, ((1 / (2 * π)) * ((x 0 : ℂ) - y * I)⁻¹) * φ x)
        (𝓝[>] 0) (𝓝 L₂) ∧
      -(1 / π) * pvInvLine φ = L₁ - L₂ := by
  refine ⟨_, _, ((tendsto_integral_inv_upperHalfPlane φ).const_mul (-(1 / (2 * (π : ℂ))))).congr
    fun y => ?_, ((tendsto_integral_inv_lowerHalfPlane φ).const_mul (1 / (2 * (π : ℂ)))).congr
    fun y => ?_, ?_⟩
  · rw [← integral_const_mul]; simp only [mul_assoc]
  · rw [← integral_const_mul]; simp only [mul_assoc]
  · have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring

theorem integrable_mul_log_ite_line (φ : 𝓢(ℝ, ℂ)) {a : ℂ} (ha : ‖a‖ ≤ π) :
    Integrable fun x : ℝ =>
      (x : ℂ) * ((((Real.log |x| : ℝ) : ℂ) + if x < 0 then a else 0) - 1) * φ x := by
  refine integrable_bound_line φ 2 ?_ fun x hx => ?_
  · exact (Complex.continuous_ofReal.measurable.mul (((Complex.measurable_ofReal.comp
      (Real.measurable_log.comp continuous_abs.measurable)).add (Measurable.ite measurableSet_Iio
        measurable_const measurable_const)).sub measurable_const)).aestronglyMeasurable
  · have hla := abs_log_le_two_mul_rpow_add |x| (abs_nonneg x)
    have hite : ‖(if x < 0 then a else 0)‖ ≤ π := by
      split_ifs
      · exact ha
      · simp [Real.pi_pos.le]
    have h1 : ‖(((Real.log |x| : ℝ) : ℂ) + if x < 0 then a else 0) - 1‖ ≤
        2 * (2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π) := by
      have h2 := norm_add_le (((Real.log |x| : ℝ) : ℂ)) (if x < 0 then a else 0)
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs] at h2
      rw [norm_one]
      have := Real.rpow_nonneg (abs_nonneg x) (-(1 / 2 : ℝ))
      nlinarith [abs_nonneg x, Real.pi_gt_three]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |x| * _ ≤ (|x| + 1) * (2 * (2 * |x| ^ (-(1 / 2 : ℝ)) + 2 * |x| + π)) :=
          mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- **[BDeBDeS15, Remark 5.2]**: `xY(−x) ↔ ((1/2πi)z(ln z − 1), (1/2πi)z(ln z − 1))` and
`x(ln|x| − 1) ↔ (½z(ln z − 1), −½z(ln z − 1))` on the line. -/
theorem hyperfunction_mul_log_sub_one (φ : 𝓢(ℝ, ℂ)) :
    (∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : ℝ, (1 / (2 * π * I) * (((x : ℂ) + y * I) *
        (Complex.log ((x : ℂ) + y * I) - 1))) * φ x) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : ℝ, (1 / (2 * π * I) * (((x : ℂ) - y * I) *
        (Complex.log ((x : ℂ) - y * I) - 1))) * φ x) (𝓝[>] 0) (𝓝 L₂) ∧
      ∫ x : ℝ, (if x < 0 then (x : ℂ) else 0) * φ x = L₁ - L₂) ∧
    (∃ L₁ L₂ : ℂ,
      Tendsto (fun y : ℝ => ∫ x : ℝ, (1 / 2 * (((x : ℂ) + y * I) *
        (Complex.log ((x : ℂ) + y * I) - 1))) * φ x) (𝓝[>] 0) (𝓝 L₁) ∧
      Tendsto (fun y : ℝ => ∫ x : ℝ, (-(1 / 2) * (((x : ℂ) - y * I) *
        (Complex.log ((x : ℂ) - y * I) - 1))) * φ x) (𝓝[>] 0) (𝓝 L₂) ∧
      ∫ x : ℝ, ((x : ℂ) * (((Real.log |x| : ℝ) : ℂ) - 1)) * φ x = L₁ - L₂) := by
  have hU := tendsto_integral_mul_log_sub_one_line φ 1 (Or.inl rfl)
  have hL := tendsto_integral_mul_log_sub_one_line φ (-1) (Or.inr rfl)
  have eU : ∀ y : ℝ, (x : ℝ) → (x : ℂ) + y * (((1 : ℝ) : ℂ) * I) = (x : ℂ) + y * I :=
    fun y x => by push_cast; ring
  have eL : ∀ y : ℝ, (x : ℝ) → (x : ℂ) + y * (((-1 : ℝ) : ℂ) * I) = (x : ℂ) - y * I :=
    fun y x => by push_cast; ring
  simp only [eU, eL] at hU hL
  have iU := integrable_mul_log_ite_line φ (a := ((1 : ℝ) * π : ℂ) * I) (by simp)
  have iL := integrable_mul_log_ite_line φ (a := ((-1 : ℝ) * π : ℂ) * I) (by simp)
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨⟨_, _, (hU.const_mul (1 / (2 * π * I))).congr fun y => ?_,
    (hL.const_mul (1 / (2 * π * I))).congr fun y => ?_, ?_⟩,
    ⟨_, _, (hU.const_mul (1 / 2)).congr fun y => ?_, (hL.const_mul (-(1 / 2))).congr fun y => ?_,
      ?_⟩⟩
  · rw [← integral_const_mul]; simp only [mul_assoc]
  · rw [← integral_const_mul]; simp only [mul_assoc]
  · rw [← mul_sub, ← integral_sub iU iL, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    split_ifs
    · push_cast; field_simp; ring_nf
    · simp
  · rw [← integral_const_mul]; simp only [mul_assoc]
  · rw [← integral_const_mul]; simp only [mul_assoc]
  · rw [neg_mul, sub_neg_eq_add, ← mul_add, ← integral_add iU iL, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    split_ifs <;> push_cast <;> ring

end ClassicalAnalysis
