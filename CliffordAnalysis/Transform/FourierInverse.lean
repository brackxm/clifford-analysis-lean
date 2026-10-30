/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierIterated

/-!
# Inversion of the hypercomplex Fourier transform

[BDS82, 30.4, p. 247]. For `φ` smooth with compact support,

`φ(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) Fφ(x) dx`   (`boundaryFourier_inversion`),

the inverse kernel being the product of the one-variable inverse kernels in the reverse order.

## The argument

The source composes the one-variable inversions of 30.3. With `Fφ = F₁ ⋯ Fₙ φ`
(`Transform/FourierIterated.lean`) and the inverse transform in the first `k` slots
(`headInverse`), Fubini splits off the slot `k + 1` (`headInverse_succ`), and by induction

`headInverse k (Fφ) = Fₖ₊₁ ⋯ Fₙ φ`   (`headInverse_boundaryFourier`),

each step being `Fₖ₊₁⁻¹ Fₖ₊₁ = id` on the line through the point in the slot `k + 1`
(`slotInverse_slotFourier`). Its hypotheses are what the module supplies:

* the lines of `Fₖ₊₂ ⋯ Fₙ φ` in the slot `k + 1` are integrable, the function vanishing when that
  coordinate is large;
* their cosine and sine transforms are integrable (`integrable_cos_sin_of_integrable_lineFourier`),
  since the lines of `Fₖ₊₁ ⋯ Fₙ φ` are: two integrations by parts in the slot
  (`slotFourier_of_hasDerivAt`), with `∂ₖ₊₁` passing under the transforms in the other slots
  (`hasLineDerivAt_tailFourier`), bound `(1 + xₖ₊₁²)` times them (`integrable_tailFourier_update`);
* the slices of `Fφ` are integrable, `∏ (1 + xᵢ²) |Fφ(x)|` being bounded by the rapid decay of
  `Transform/FourierDecay.lean` (`exists_prod_one_add_sq_mul_norm_boundaryFourier_le`,
  `integrable_boundaryFourier_headMerge`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)

/-! ## Integration by parts in a slot -/

/-- `d/dr exp(r a eⱼ) = a eⱼ exp(r a eⱼ)`. -/
theorem hasDerivAt_expFactor (a : ℝ) (j : Fin n) (r : ℝ) :
    HasDerivAt (fun r => 𝔈 (expFactor (r * a) j)) (a • 𝔈 (𝔢 j * expFactor (r * a) j)) r := by
  have h : (fun r : ℝ => 𝔈 (expFactor (r * a) j)) =
      fun r => Real.cos (r * a) • 𝔈 1 + Real.sin (r * a) • 𝔈 (𝔢 j) := by
    funext r; simp [expFactor, map_add, map_smul]
  rw [h]
  have hc := ((hasDerivAt_id r).mul_const a).cos.smul_const (𝔈 1)
  have hs := ((hasDerivAt_id r).mul_const a).sin.smul_const (𝔈 (𝔢 j))
  have key : 𝔢 j * expFactor (r * a) j =
      Real.cos (r * a) • 𝔢 j - Real.sin (r * a) • (1 : EuclideanCliffordAlgebra n) := by
    simp only [expFactor, mul_add, mul_smul_comm, mul_one, gen_mul_gen_self, smul_neg]
    abel
  have h2 := hc.add hs
  simp only [id] at h2
  refine h2.congr_deriv ?_
  rw [key, map_sub, map_smul, map_smul]
  module

/-- Bounded continuous factors times integrable functions on `ℝ`, in coordinates. -/
theorem integrable_cliffordCoordMul_real {f u : ℝ → EuclideanCliffordCoordinates n}
    (hf : Continuous f) {C : ℝ} (hC : ∀ t, ‖f t‖ ≤ C) (hu : Integrable u) :
    Integrable fun t => 𝕄 (f t) (u t) := by
  refine Integrable.mono' (hu.norm.const_mul (‖𝕄‖ * C))
    ((𝕄).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hu.1)
    (Eventually.of_forall fun t => ?_)
  refine ((𝕄).le_opNorm₂ _ _).trans ?_
  have hM := norm_nonneg (𝕄)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC t) hM) (norm_nonneg _)

/-- **Integration by parts in the slot `j`**: `Fⱼ(∂ⱼ v)(x) = −xⱼ eⱼ Fⱼ v(x)`. -/
theorem slotFourier_of_hasDerivAt (j : Fin n)
    {v v' : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (x : EuclideanPoint n)
    (hd : ∀ r, HasDerivAt (fun r => v (Function.update x j r)) (v' (Function.update x j r)) r)
    (hv : Integrable fun r => v (Function.update x j r))
    (hv' : Integrable fun r => v' (Function.update x j r)) :
    slotFourier j v' x = -(x j • 𝕄 (𝔈 (𝔢 j)) (slotFourier j v x)) := by
  have hk : Continuous fun r : ℝ => 𝔈 (expFactor (r * x j) j) :=
    (continuous_expFactor j).comp (continuous_id.mul continuous_const)
  have hk' : Continuous fun r : ℝ => x j • 𝔈 (𝔢 j * expFactor (r * x j) j) := by
    have h : (fun r : ℝ => x j • 𝔈 (𝔢 j * expFactor (r * x j) j)) =
        fun r => x j • 𝕄 (𝔈 (𝔢 j)) (𝔈 (expFactor (r * x j) j)) := by
      funext r; rw [euclideanCliffordCoordinateEquiv_mul]
    rw [h]; exact (continuous_const (y := x j)).smul ((𝕄 (𝔈 (𝔢 j))).continuous.comp hk)
  have hb : ∀ r, ‖𝔈 (expFactor (r * x j) j)‖ ≤ cliffordExpFactorBound n := fun r =>
    norm_expFactor_le _ _
  have hb' : ∀ r, ‖x j • 𝔈 (𝔢 j * expFactor (r * x j) j)‖ ≤
      |x j| * (‖𝕄‖ * ‖𝔈 (𝔢 j)‖ * cliffordExpFactorBound n) := fun r => by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_)
      (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (hb r) (by positivity)
  have h := integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable (L := 𝕄)
    (u := fun r => 𝔈 (expFactor (r * x j) j)) (v := fun r => v (Function.update x j r))
    (u' := fun r => x j • 𝔈 (𝔢 j * expFactor (r * x j) j))
    (v' := fun r => v' (Function.update x j r))
    (fun r _ => hasDerivAt_expFactor (x j) j r) (fun r _ => hd r)
    (integrable_cliffordCoordMul_real hk hb hv') (integrable_cliffordCoordMul_real hk' hb' hv)
    (integrable_cliffordCoordMul_real hk hb hv)
  unfold slotFourier
  rw [h]
  congr 1
  have hint := integrable_cliffordCoordMul_real hk hb hv
  calc ∫ r, 𝕄 (x j • 𝔈 (𝔢 j * expFactor (r * x j) j)) (v (Function.update x j r))
      = ∫ r, 𝕄 (𝔈 (𝔢 j)) (x j • 𝕄 (𝔈 (expFactor (r * x j) j)) (v (Function.update x j r))) :=
        integral_congr_ae (Eventually.of_forall fun r => by
          simp only [map_smul, smul_apply, cliffordMulCoord_apply_coords,
            LinearEquiv.symm_apply_apply, mul_assoc])
    _ = 𝕄 (𝔈 (𝔢 j)) (∫ r, x j • 𝕄 (𝔈 (expFactor (r * x j) j)) (v (Function.update x j r))) :=
        (𝕄 (𝔈 (𝔢 j))).integral_comp_comm (hint.smul (x j))
    _ = _ := by rw [integral_smul, map_smul]

/-! ## Derivatives across the slots -/

/-- A line derivative at `q + s₀ e` along `e` is the derivative of `s ↦ f(q + s e)` at `s₀`. -/
theorem HasLineDerivAt.hasDerivAt_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : F} {q e : E} {s₀ : ℝ}
    (h : HasLineDerivAt ℝ f f' (q + s₀ • e) e) : HasDerivAt (fun s : ℝ => f (q + s • e)) f' s₀ := by
  unfold HasLineDerivAt at h
  have h' : HasDerivAt (fun t => f (q + s₀ • e + t • e)) f' (s₀ - s₀) := by rwa [sub_self]
  have h2 := h'.comp_sub_const s₀ s₀
  have hfun : (fun s : ℝ => f (q + s • e)) = fun s => f (q + s₀ • e + (s - s₀) • e) := by
    funext s; congr 1; rw [add_assoc, ← add_smul]; congr 2; ring
  rw [hfun]
  exact h2

/-- `update y j (r₀ + s) = update y j r₀ + s eⱼ`. -/
theorem update_add_smul_standardBasisVector (y : EuclideanPoint n) (j : Fin n) (r : ℝ) (s : ℝ) :
    Function.update y j r + s • standardBasisVector j = Function.update y j (r + s) := by
  funext k
  by_cases hk : k = j
  · subst hk; simp [standardBasisVector]
  · simp [standardBasisVector, hk]

/-- **`∂ⱼ` passes under the transform in another slot `i`**, for `v` continuous, bounded and
vanishing when `|yᵢ|` is large, with `∂ⱼ v` likewise. -/
theorem hasLineDerivAt_slotFourier_of_ne {i j : Fin n} (hij : i ≠ j)
    {v v' : EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : Continuous v)
    (hv' : Continuous v') {M R : ℝ} (hMv : ∀ y, ‖v y‖ ≤ M) (hM : ∀ y, ‖v' y‖ ≤ M)
    (hvR : ∀ y, R < |y i| → v y = 0) (hv'R : ∀ y, R < |y i| → v' y = 0)
    (hd : ∀ y, HasLineDerivAt ℝ v (v' y) y (standardBasisVector j)) (y : EuclideanPoint n) :
    HasLineDerivAt ℝ (slotFourier i v) (slotFourier i v' y) y (standardBasisVector j) := by
  set e : EuclideanPoint n := standardBasisVector j
  have hei : e i = 0 := by simp [e, standardBasisVector, hij]
  set K : ℝ → EuclideanCliffordCoordinates n := fun r => 𝔈 (expFactor (r * y i) i)
  have hK : Continuous K := (continuous_expFactor i).comp (continuous_id.mul continuous_const)
  have hupd : ∀ (h r : ℝ), Function.update (y + h • e) i r = Function.update y i r + h • e :=
    fun h r => by
      funext k
      by_cases hk : k = i
      · subst hk; simp [hei]
      · simp [Function.update_of_ne hk]
  set F : ℝ → ℝ → EuclideanCliffordCoordinates n := fun h r =>
    𝕄 (K r) (v (Function.update y i r + h • e))
  set F' : ℝ → ℝ → EuclideanCliffordCoordinates n := fun h r =>
    𝕄 (K r) (v' (Function.update y i r + h • e))
  set g : ℝ → ℝ := Set.indicator (Set.Icc (-R) R) fun _ => ‖𝕄‖ * cliffordExpFactorBound n * M
  have hg : Integrable g :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hgb : ∀ (w : EuclideanPoint n → EuclideanCliffordCoordinates n), (∀ y, ‖w y‖ ≤ M) →
      (∀ y, R < |y i| → w y = 0) → ∀ h r : ℝ,
        ‖𝕄 (K r) (w (Function.update y i r + h • e))‖ ≤ g r :=
    fun w hw hwR h r => by
      by_cases hr : r ∈ Set.Icc (-R) R
      · rw [show g r = _ from Set.indicator_of_mem hr _]
        refine ((𝕄).le_opNorm₂ _ _).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (norm_expFactor_le _ _) (𝕄).opNorm_nonneg)
          (hw _) (norm_nonneg _) (mul_nonneg (𝕄).opNorm_nonneg cliffordExpFactorBound_nonneg)
      · rw [show g r = 0 from Set.indicator_of_notMem hr _]
        have hri : (Function.update y i r + h • e) i = r := by simp [hei]
        rw [hwR _ (by
          rw [hri]
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
          rcases hr with hr | hr
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs r)
          · exact hr.trans_le (le_abs_self r)), map_zero, norm_zero]
  have hcont : ∀ (w : EuclideanPoint n → EuclideanCliffordCoordinates n), Continuous w → ∀ h : ℝ,
      Continuous fun r => 𝕄 (K r) (w (Function.update y i r + h • e)) := fun w hw h =>
    ((𝕄).continuous.comp hK).clm_apply
      (hw.comp (((continuous_const (y := y)).update i continuous_id).add continuous_const))
  have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := 0)
    (bound := g) Filter.univ_mem
    (Eventually.of_forall fun h => (hcont v hv h).aestronglyMeasurable)
    (hg.mono' (hcont v hv 0).aestronglyMeasurable
      (Eventually.of_forall fun r => hgb v hMv hvR 0 r))
    (hcont v' hv' 0).aestronglyMeasurable
    (Eventually.of_forall fun r h _ => hgb v' hM hv'R h r) hg
    (Eventually.of_forall fun r h _ => by
      have h1 := HasLineDerivAt.hasDerivAt_add_smul (q := Function.update y i r) (s₀ := h)
        (hd (Function.update y i r + h • e))
      exact ((𝕄 (K r)).hasFDerivAt).comp_hasDerivAt h h1)
  unfold HasLineDerivAt
  have hfun : (fun h : ℝ => slotFourier i v (y + h • e)) = fun h => ∫ r, F h r := by
    funext h
    unfold slotFourier
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    simp only [F, K, hupd, Pi.add_apply, Pi.smul_apply, hei, add_zero, smul_eq_mul,
      mul_zero]
  rw [hfun]
  convert hint.2 using 1
  unfold slotFourier
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  simp [F', K]

/-- The derivative `∂ⱼ φ` of a test function, a test function. -/
def slotDeriv (j : Fin n) (φ : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun y => fderiv ℝ φ y (standardBasisVector j)

theorem contDiff_slotDeriv (j : Fin n) {φ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (slotDeriv j φ) :=
  (hφ.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

theorem hasCompactSupport_slotDeriv (j : Fin n)
    {φ : EuclideanPoint n → EuclideanCliffordCoordinates n} (hs : HasCompactSupport φ) :
    HasCompactSupport (slotDeriv j φ) :=
  hs.fderiv_apply (𝕜 := ℝ) _

theorem tsupport_slotDeriv_subset (j : Fin n)
    (φ : EuclideanPoint n → EuclideanCliffordCoordinates n) :
    tsupport (slotDeriv j φ) ⊆ tsupport φ :=
  tsupport_fderiv_apply_subset ℝ _

theorem hasLineDerivAt_slotDeriv (j : Fin n) {φ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hφ : ContDiff ℝ ∞ φ) (y : EuclideanPoint n) :
    HasLineDerivAt ℝ φ (slotDeriv j φ y) y (standardBasisVector j) :=
  ((hφ.differentiable (by simp)) y).hasFDerivAt.hasLineDerivAt _

/-- A function supported in a ball vanishes outside it. -/
theorem eq_zero_of_tsupport_subset_closedBall
    {ψ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    {R : ℝ} (h : tsupport ψ ⊆ Metric.closedBall 0 R) {y : EuclideanPoint n} (hy : R < ‖y‖) :
    ψ y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hy' =>
    absurd (mem_closedBall_zero_iff.1 (h hy')) (not_le.2 hy)

/-- **The tail transforms commute with `∂ⱼ`** for an untransformed slot `j`. -/
theorem hasLineDerivAt_tailFourier {φ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (j : Fin n) :
    ∀ (d : ℕ) (hd : d ≤ n), (j : ℕ) < n - d → ∀ y, HasLineDerivAt ℝ (tailFourier d hd φ)
      (tailFourier d hd (slotDeriv j φ) y) y (standardBasisVector j)
  | 0, _, _, y => hasLineDerivAt_slotDeriv j hφ y
  | d + 1, hd, hj, y => by
    obtain ⟨R, hRb⟩ := hs.isCompact.isBounded.subset_closedBall (0 : EuclideanPoint n)
    have hR : ∀ y, R < ‖y‖ → φ y = 0 := fun y hy => eq_zero_of_tsupport_subset_closedBall hRb hy
    have hR' : ∀ y, R < ‖y‖ → slotDeriv j φ y = 0 := fun y hy =>
      eq_zero_of_tsupport_subset_closedBall ((tsupport_slotDeriv_subset j φ).trans hRb) hy
    obtain ⟨hc, ⟨M1, hM1⟩, hv⟩ := tailFourier_props hφ.continuous hR d (by omega)
    obtain ⟨hc', ⟨M2, hM2⟩, hv'⟩ :=
      tailFourier_props (contDiff_slotDeriv j hφ).continuous hR' d (by omega)
    have hij : (⟨n - (d + 1), by omega⟩ : Fin n) ≠ j := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    exact hasLineDerivAt_slotFourier_of_ne hij hc hc' (M := max M1 M2)
      (fun y => (hM1 y).trans (le_max_left _ _)) (fun y => (hM2 y).trans (le_max_right _ _))
      (fun y hy => hv y _ (by simp; omega) hy) (fun y hy => hv' y _ (by simp; omega) hy)
      (fun y => hasLineDerivAt_tailFourier hφ hs j d (by omega) (by omega) y) y

/-! ## Decay along the next slot -/

/-- A line derivative along `eⱼ` everywhere is the derivative along every line in the slot `j`. -/
theorem hasDerivAt_update_of_hasLineDerivAt (j : Fin n)
    {v v' : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hd : ∀ y, HasLineDerivAt ℝ v (v' y) y (standardBasisVector j)) (x : EuclideanPoint n) (r : ℝ) :
    HasDerivAt (fun r => v (Function.update x j r)) (v' (Function.update x j r)) r := by
  have h := HasLineDerivAt.hasDerivAt_add_smul (q := Function.update x j 0) (s₀ := r)
    (hd (Function.update x j 0 + r • standardBasisVector j))
  have hfun : ∀ s : ℝ, Function.update x j 0 + s • standardBasisVector j = Function.update x j s :=
    fun s => by rw [update_add_smul_standardBasisVector, zero_add]
  simp only [hfun] at h
  exact h

/-- A continuous function vanishing for `|yⱼ| > R` and bounded is integrable along each line in the
slot `j`. -/
theorem integrable_update_of_bound (j : Fin n)
    {v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hc : Continuous v) {R : ℝ} (hR : ∀ y, R < |y j| → v y = 0)
    (x : EuclideanPoint n) : Integrable fun r => v (Function.update x j r) := by
  have hcont : Continuous fun r => v (Function.update x j r) :=
    hc.comp ((continuous_const (y := x)).update j continuous_id)
  refine (hcont.integrableOn_Icc (a := -R) (b := R)).integrable_of_forall_notMem_eq_zero
    fun r hr => hR _ ?_
  rw [Function.update_self]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hr
  rcases hr with hr | hr
  · exact lt_of_lt_of_le (by linarith) (neg_le_abs r)
  · exact hr.trans_le (le_abs_self r)

/-- **The tail transforms decrease along the next slot**: `(1 + xⱼ²) |Fⱼ ⋯ Fₙ φ(x)|` is bounded,
by two integrations by parts in the slot `j`, so the lines in that slot are integrable. -/
theorem integrable_tailFourier_update {φ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) {d : ℕ} (hd : d + 1 ≤ n)
    (t : EuclideanPoint n) :
    Integrable fun x : ℝ =>
      tailFourier (d + 1) hd φ (Function.update t ⟨n - (d + 1), by omega⟩ x) := by
  set j : Fin n := ⟨n - (d + 1), by omega⟩
  obtain ⟨R, hRb⟩ := hs.isCompact.isBounded.subset_closedBall (0 : EuclideanPoint n)
  have hsub : ∀ ψ : EuclideanPoint n → EuclideanCliffordCoordinates n, tsupport ψ ⊆ tsupport φ →
      ∀ y, R < ‖y‖ → ψ y = 0 := fun ψ hψ y hy =>
    eq_zero_of_tsupport_subset_closedBall (hψ.trans hRb) hy
  set φ1 := slotDeriv j φ
  set φ2 := slotDeriv j φ1
  have hφ1 := contDiff_slotDeriv j hφ
  have hφ2 := contDiff_slotDeriv j hφ1
  have hs1 := hasCompactSupport_slotDeriv j hs
  have ht1 : tsupport φ1 ⊆ tsupport φ := tsupport_slotDeriv_subset j φ
  have ht2 : tsupport φ2 ⊆ tsupport φ := (tsupport_slotDeriv_subset j φ1).trans ht1
  obtain ⟨hc0, ⟨M0, hM0⟩, hv0⟩ := tailFourier_props hφ.continuous (hsub φ subset_rfl) d (by omega)
  obtain ⟨hc1, ⟨M1, hM1⟩, hv1⟩ := tailFourier_props hφ1.continuous (hsub φ1 ht1) d (by omega)
  obtain ⟨hc2, ⟨M2, hM2⟩, hv2⟩ := tailFourier_props hφ2.continuous (hsub φ2 ht2) d (by omega)
  obtain ⟨hcA, ⟨A, hA⟩, -⟩ := tailFourier_props hφ.continuous (hsub φ subset_rfl) (d + 1) hd
  obtain ⟨-, ⟨B, hB⟩, -⟩ := tailFourier_props hφ2.continuous (hsub φ2 ht2) (d + 1) hd
  have hjd : (j : ℕ) < n - d := by simp [j]; omega
  have hR0 : ∀ v : EuclideanPoint n → EuclideanCliffordCoordinates n,
      (∀ y : EuclideanPoint n, ∀ i : Fin n, (i : ℕ) < n - d → R < |y i| → v y = 0) →
      ∀ y, R < |y j| → v y = 0 := fun v hv y hy => hv y j hjd hy
  have hd0 := hasLineDerivAt_tailFourier hφ hs j d (by omega) hjd
  have hd1 := hasLineDerivAt_tailFourier hφ1 hs1 j d (by omega) hjd
  -- `F(φ₂) = −xⱼ² F(φ)` along the slot `j`
  have hkey : ∀ x : EuclideanPoint n, tailFourier (d + 1) hd φ2 x =
      -(x j ^ 2 • tailFourier (d + 1) hd φ x) := fun x => by
    show slotFourier j (tailFourier d _ φ2) x = -(x j ^ 2 • slotFourier j (tailFourier d _ φ) x)
    rw [slotFourier_of_hasDerivAt j x (hasDerivAt_update_of_hasLineDerivAt j hd1 x)
      (integrable_update_of_bound j hc1 (hR0 _ hv1) x)
      (integrable_update_of_bound j hc2 (hR0 _ hv2) x),
      slotFourier_of_hasDerivAt j x (hasDerivAt_update_of_hasLineDerivAt j hd0 x)
      (integrable_update_of_bound j hc0 (hR0 _ hv0) x)
      (integrable_update_of_bound j hc1 (hR0 _ hv1) x)]
    rw [map_neg, map_smul, cliffordCoordMul_ι_ι]
    module
  have hb : ∀ x : ℝ, ‖tailFourier (d + 1) hd φ (Function.update t j x)‖ ≤ (A + B) * (1 + x ^ 2)⁻¹ :=
    fun x => by
      have h1 := hA (Function.update t j x)
      have h2 := hB (Function.update t j x)
      rw [hkey, norm_neg, norm_smul, Function.update_self, Real.norm_eq_abs, abs_pow,
        sq_abs] at h2
      have hpos : 0 < 1 + x ^ 2 := by positivity
      rw [le_mul_inv_iff₀ hpos]
      nlinarith [norm_nonneg (tailFourier (d + 1) hd φ (Function.update t j x)), sq_nonneg x]
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (A + B))
    (hcA.comp ((continuous_const (y := t)).update j continuous_id)).aestronglyMeasurable
    (Eventually.of_forall hb)

/-! ## The inverse transform, slot by slot -/

/-- The inverse kernel `exp(−xₖtₖeₖ) ⋯ exp(−x₁t₁e₁)` of the first `k` slots, in reverse order. -/
def invKernel (k : ℕ) (hk : k ≤ n) (x : Fin k → ℝ) (t : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (List.ofFn fun i : Fin k => expFactor (-(x i * t ⟨i, by omega⟩)) ⟨i, by omega⟩).reverse.prod

/-- **The inverse transform in the first `k` slots**:
`(2π)^{−k} ∫ exp(−xₖtₖeₖ) ⋯ exp(−x₁t₁e₁) ψ(x₁, …, xₖ, tₖ₊₁, …, tₙ) dx`. -/
def headInverse (k : ℕ) (hk : k ≤ n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ((2 * Real.pi) ^ k)⁻¹ • ∫ x : Fin k → ℝ, 𝕄 (𝔈 (invKernel k hk x t)) (w (headMerge k x t))

theorem headInverse_zero (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) : headInverse 0 (Nat.zero_le n) w t = w t := by
  have hm : ∀ x : Fin 0 → ℝ, headMerge 0 x t = t := fun x => by funext j; simp [headMerge]
  simp only [headInverse, invKernel, List.ofFn_zero, List.reverse_nil, List.prod_nil, hm,
    cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, one_mul,
    LinearEquiv.apply_symm_apply, pow_zero, inv_one, one_smul]
  have hv : (volume : Measure (Fin 0 → ℝ)).real univ = 1 := by
    rw [volume_pi, Measure.pi_of_empty]; simp
  simp [hv]

theorem invKernel_succ {k : ℕ} (hk : k + 1 ≤ n) (x : Fin (k + 1) → ℝ) (t : EuclideanPoint n) :
    invKernel (k + 1) hk x t = expFactor (-(x (Fin.last k) * t ⟨k, by omega⟩)) ⟨k, by omega⟩ *
      invKernel k (by omega) (Fin.init x) t := by
  simp only [invKernel, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.prod_cons, Fin.init]
  rfl

theorem continuous_invKernel (t : EuclideanPoint n) :
    ∀ (k : ℕ) (hk : k ≤ n), Continuous fun x : Fin k → ℝ => 𝔈 (invKernel k hk x t)
  | 0, hk => by
    simp only [invKernel, List.ofFn_zero, List.reverse_nil, List.prod_nil]; exact continuous_const
  | k + 1, hk => by
    have h1 := continuous_invKernel t k (by omega)
    have h2 : Continuous fun x : Fin (k + 1) → ℝ =>
        𝔈 (expFactor (-(x (Fin.last k) * t ⟨k, by omega⟩)) ⟨k, by omega⟩) :=
      (continuous_expFactor _).comp ((continuous_apply _).mul continuous_const).neg
    have h3 : Continuous fun x : Fin (k + 1) → ℝ => 𝔈 (invKernel k (by omega) (Fin.init x) t) :=
      h1.comp (continuous_pi fun i => continuous_apply _)
    have h := ((𝕄).continuous.comp h2).clm_apply h3
    refine h.congr fun x => ?_
    simp only [Function.comp_apply, invKernel_succ, euclideanCliffordCoordinateEquiv_mul]

theorem norm_invKernel_le (t : EuclideanPoint n) :
    ∀ (k : ℕ) (hk : k ≤ n) (x : Fin k → ℝ),
      ‖𝔈 (invKernel k hk x t)‖ ≤ ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ k
  | 0, hk, x => by simp [invKernel]
  | k + 1, hk, x => by
    rw [invKernel_succ]
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    have h1 := norm_expFactor_le (-(x (Fin.last k) * t ⟨k, by omega⟩)) (⟨k, by omega⟩ : Fin n)
    have h2 := norm_invKernel_le t k (by omega) (Fin.init x)
    have hM := (𝕄).opNorm_nonneg
    have hc := cliffordExpFactorBound_nonneg (n := n)
    calc ‖𝕄‖ * ‖𝔈 (expFactor (-(x (Fin.last k) * t ⟨k, by omega⟩)) ⟨k, by omega⟩)‖ *
          ‖𝔈 (invKernel k (by omega) (Fin.init x) t)‖
        ≤ ‖𝕄‖ * cliffordExpFactorBound n * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ k) := by
          gcongr
      _ = _ := by rw [pow_succ]; ring

/-- `invKernel` ignores the coordinates from `k` on. -/
theorem invKernel_update {k : ℕ} (hk : k < n) (x : Fin k → ℝ) (t : EuclideanPoint n) (y : ℝ) :
    invKernel k hk.le x (Function.update t ⟨k, hk⟩ y) = invKernel k hk.le x t := by
  simp only [invKernel]
  congr 3
  funext i
  rw [Function.update_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)]

/-- `exp(a eⱼ) exp(−a eⱼ) = 1`. -/
theorem expFactor_mul_expFactor_neg (a : ℝ) (j : Fin n) :
    expFactor a j * expFactor (-a) j = 1 := by
  simp only [expFactor, Real.cos_neg, Real.sin_neg, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, neg_smul, smul_neg, mul_neg,
    gen_mul_gen_self]
  have h := Real.cos_sq_add_sin_sq a
  match_scalars <;> first | linear_combination h | ring

/-- Left multiplication by `exp(a eⱼ)` in coordinates, invertible. -/
def expFactorEquiv (a : ℝ) (j : Fin n) :
    EuclideanCliffordCoordinates n ≃L[ℝ] EuclideanCliffordCoordinates n :=
  ContinuousLinearEquiv.equivOfInverse (𝕄 (𝔈 (expFactor a j))) (𝕄 (𝔈 (expFactor (-a) j)))
    (fun b => by
      simp only [cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, ← mul_assoc]
      have h := expFactor_mul_expFactor_neg (-a) j
      rw [neg_neg] at h
      rw [h, one_mul, LinearEquiv.apply_symm_apply])
    (fun b => by
      simp only [cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply, ← mul_assoc,
        expFactor_mul_expFactor_neg, one_mul, LinearEquiv.apply_symm_apply])

/-- Merging the first `k` coordinates commutes with replacing the coordinate `k`. -/
theorem headMerge_update {k : ℕ} (hk : k < n) (s : Fin k → ℝ) (t : EuclideanPoint n) (y : ℝ) :
    headMerge k s (Function.update t ⟨k, hk⟩ y) = Function.update (headMerge k s t) ⟨k, hk⟩ y := by
  funext i
  by_cases hi : i = ⟨k, hk⟩
  · subst hi; simp [headMerge]
  · simp only [headMerge, Function.update_of_ne hi]

theorem expFactorEquiv_apply (a : ℝ) (j : Fin n) (b : EuclideanCliffordCoordinates n) :
    expFactorEquiv a j b = 𝕄 (𝔈 (expFactor a j)) b := rfl

/-- **The inverse transform in `k + 1` slots is `Fₖ₊₁⁻¹` of the one in `k` slots**, for `ψ`
continuous with integrable `(k + 1)`-dimensional slices: Fubini. -/
theorem headInverse_succ {k : ℕ} (hk : k < n)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : Continuous w)
    (hint : ∀ t, Integrable fun x : Fin (k + 1) → ℝ => w (headMerge (k + 1) x t))
    (t : EuclideanPoint n) :
    headInverse (k + 1) hk w t = slotInverse ⟨k, hk⟩ (headInverse k hk.le w) t := by
  set j : Fin n := ⟨k, hk⟩
  set B := ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ (k + 1)
  set F : (Fin (k + 1) → ℝ) → EuclideanCliffordCoordinates n := fun x =>
    𝕄 (𝔈 (invKernel (k + 1) hk x t)) (w (headMerge (k + 1) x t))
  have hF : Integrable F := by
    refine Integrable.mono' ((hint t).norm.const_mul (‖𝕄‖ * B))
      (((𝕄).continuous.comp (continuous_invKernel t (k + 1) hk)).clm_apply
        (hw.comp (continuous_headMerge (k + 1) t))).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_invKernel_le t _ hk x)
      (𝕄).opNorm_nonneg) (norm_nonneg _)
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
  have hFe : Integrable (F ∘ e.symm) (volume.prod volume) :=
    (hmp.symm e).integrable_comp_emb e.symm.measurableEmbedding |>.2 hF
  have hesymm : ∀ (r : ℝ) (s : Fin k → ℝ), e.symm (r, s) = Fin.snoc s r := fun r s => by
    simp [e, MeasurableEquiv.piFinSuccAbove]
    rfl
  have h1 : ∫ x, F x = ∫ y : ℝ, ∫ s : Fin k → ℝ, F (Fin.snoc s y) := by
    have h2 := integral_prod (F ∘ e.symm) hFe
    have h3 := (hmp.symm e).integral_comp e.symm.measurableEmbedding F
    calc ∫ x, F x = ∫ z, (F ∘ e.symm) z ∂(volume.prod volume) := h3.symm
      _ = _ := h2
      _ = _ := by simp only [Function.comp_apply, hesymm]
  have hinner : ∀ y : ℝ, 𝕄 (𝔈 (expFactor (-(y * t j)) j)) (headInverse k hk.le w
      (Function.update t j y)) = ((2 * Real.pi) ^ k)⁻¹ • ∫ s : Fin k → ℝ, F (Fin.snoc s y) := by
    intro y
    unfold headInverse
    rw [map_smul, ← expFactorEquiv_apply, ← (expFactorEquiv _ j).integral_comp_comm]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [expFactorEquiv_apply, F, invKernel_succ, Fin.init_snoc, Fin.snoc_last,
      invKernel_update hk, headMerge_update hk, update_headMerge hk, cliffordMulCoord_apply_coords,
      LinearEquiv.symm_apply_apply, mul_assoc, j]
  unfold slotInverse
  rw [show (fun y : ℝ => 𝕄 (𝔈 (expFactor (-(y * t j)) j))
      (headInverse k hk.le w (Function.update t j y))) =
      fun y => ((2 * Real.pi) ^ k)⁻¹ • ∫ s : Fin k → ℝ, F (Fin.snoc s y) from funext hinner,
    integral_smul, smul_smul, ← h1]
  unfold headInverse
  congr 1
  rw [pow_succ, mul_inv, mul_comm]

theorem headInverse_full (w : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) :
    headInverse n le_rfl w t = ((2 * Real.pi) ^ n)⁻¹ •
      ∫ x, 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x)) (w x) := by
  have hm : ∀ x : Fin n → ℝ, headMerge n x t = x := fun x => by
    funext j; simp [headMerge, j.isLt]
  have hk : ∀ x : Fin n → ℝ,
      invKernel n le_rfl x t = cliffordExpProduct (-t) (List.finRange n).reverse x := fun x => by
    simp only [invKernel, cliffordExpProduct, List.ofFn_eq_map, List.map_reverse]
    congr 2
    refine List.map_congr_left fun i _ => ?_
    simp only [cliffordExpFactor_eq_expFactor, Pi.neg_apply]
    congr 1; ring
  simp only [headInverse, hm, hk]

/-! ## The cosine and sine transforms -/

/-- **The cosine and sine transforms are integrable when the one-variable transform is**: by parity,
`C u(x) = ½(F_e u(x) + F_e u(−x))` and `e S u(x) = ½(F_e u(x) − F_e u(−x))`. -/
theorem integrable_cos_sin_of_integrable_lineFourier (j : Fin n)
    {u : ℝ → EuclideanCliffordCoordinates n} (hu : Integrable u)
    (hF : Integrable (lineFourier (𝔢 j) u)) :
    Integrable (cosTransform u) ∧ Integrable (sinTransform u) := by
  have hcos : ∀ x, cosTransform u (-x) = cosTransform u x := fun x => by
    simp [cosTransform, mul_neg, Real.cos_neg]
  have hsin : ∀ x, sinTransform u (-x) = -sinTransform u x := fun x => by
    simp [sinTransform, mul_neg, Real.sin_neg, integral_neg]
  have hFx : ∀ x, lineFourier (𝔢 j) u x = cosTransform u x + 𝕄 (𝔈 (𝔢 j)) (sinTransform u x) :=
    lineFourier_eq (𝔢 j) hu
  have hc : cosTransform u = fun x => (1 / 2 : ℝ) •
      (lineFourier (𝔢 j) u x + lineFourier (𝔢 j) u (-x)) := by
    funext x; rw [hFx, hFx, hcos, hsin, map_neg]; module
  have hs : sinTransform u = fun x => (-(1 / 2) : ℝ) • 𝕄 (𝔈 (𝔢 j))
      (lineFourier (𝔢 j) u x - lineFourier (𝔢 j) u (-x)) := by
    funext x
    rw [hFx, hFx, hcos, hsin, map_neg, add_sub_add_left_eq_sub, sub_neg_eq_add, ← two_smul ℝ,
      map_smul, cliffordCoordMul_ι_ι, smul_smul]
    module
  have hF' : Integrable fun x => lineFourier (𝔢 j) u (-x) := hF.comp_neg
  refine ⟨?_, ?_⟩
  · rw [hc]; exact (hF.add hF').smul (1 / 2 : ℝ)
  · rw [hs]; exact ((𝕄 (𝔈 (𝔢 j))).integrable_comp (hF.sub hF')).smul (-(1 / 2) : ℝ)

/-! ## Decay of the transform -/

/-- `∏_{i ∈ T} (1 + yᵢ²) ‖Fφ(y)‖` is bounded for a test function `φ`: expand the product over the
subsets of `T` and bound each monomial by the rapid decay. -/
theorem exists_prod_one_add_sq_mul_norm_boundaryFourier_le
    {φ : EuclideanPoint n → EuclideanCliffordCoordinates n} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (T : Finset (Fin n)) :
    ∃ C, ∀ y, (∏ i ∈ T, (1 + y i ^ 2)) * ‖boundaryFourier φ y‖ ≤ C := by
  choose C hC using fun S : Finset (Fin n) =>
    exists_prod_abs_mul_norm_boundaryFourier_le (S.toList ++ S.toList) hφ hs
  refine ⟨∑ S ∈ T.powerset, C S, fun y => ?_⟩
  have hexp : ∏ i ∈ T, (1 + y i ^ 2) = ∑ S ∈ T.powerset, ∏ i ∈ S, y i ^ 2 := by
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add]
    simp
  rw [hexp, Finset.sum_mul]
  refine Finset.sum_le_sum fun S _ => ?_
  have h := hC S y
  have hsq : ∏ i ∈ S, y i ^ 2 = ((S.toList ++ S.toList).map fun j => |y j|).prod := by
    rw [List.map_append, List.prod_append, Finset.prod_map_toList, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← sq, sq_abs]
  rwa [hsq]

/-- `Fφ` is continuous for a test function `φ`. -/
theorem continuous_boundaryFourier_of_hasCompactSupport
    {φ : EuclideanPoint n → EuclideanCliffordCoordinates n} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) : Continuous (boundaryFourier φ) := by
  obtain ⟨R, hRb⟩ := hs.isCompact.isBounded.subset_closedBall (0 : EuclideanPoint n)
  rw [boundaryFourier_eq_tailFourier hφ hs]
  exact (tailFourier_props hφ (fun y hy => eq_zero_of_tsupport_subset_closedBall hRb hy)
    n le_rfl).1

/-- The slices `x ↦ Fφ(x₁, …, xₖ, tₖ₊₁, …, tₙ)` of the transform of a test function are
integrable, dominated by `C ∏ (1 + xᵢ²)⁻¹`. -/
theorem integrable_boundaryFourier_headMerge
    {φ : EuclideanPoint n → EuclideanCliffordCoordinates n} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) {k : ℕ} (hk : k ≤ n) (t : EuclideanPoint n) :
    Integrable fun x : Fin k → ℝ => boundaryFourier φ (headMerge k x t) := by
  obtain ⟨C, hC⟩ := exists_prod_one_add_sq_mul_norm_boundaryFourier_le hφ hs
    (Finset.univ.map (Fin.castLEEmb hk))
  have hcont := continuous_boundaryFourier_of_hasCompactSupport hφ.continuous hs
  have hP : Integrable (fun x : Fin k → ℝ => ∏ i, (1 + x i ^ 2)⁻¹) :=
    Integrable.fintype_prod (f := fun _ (r : ℝ) => (1 + r ^ 2)⁻¹) fun _ =>
      integrable_inv_one_add_sq
  refine (hP.const_mul C).mono' (hcont.comp (continuous_headMerge k t)).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h := hC (headMerge k x t)
  have hm : ∀ i : Fin k, headMerge k x t (Fin.castLE hk i) = x i := fun i => by
    simp [headMerge]
  simp only [Finset.prod_map, Fin.castLEEmb_apply, hm] at h
  have hpos : 0 < ∏ i, (1 + x i ^ 2) := Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact h

/-! ## Inversion -/

/-- **The telescope**: inverting the first `k` slots of `Fφ = F₁ ⋯ Fₙ φ` leaves the transform
`F_{k+1} ⋯ Fₙ φ` in the last `n − k` slots. -/
theorem headInverse_boundaryFourier {φ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) :
    ∀ (k : ℕ) (hk : k ≤ n) (d : ℕ) (hd : d ≤ n), d + k = n → ∀ t,
      headInverse k hk (boundaryFourier φ) t = tailFourier d hd φ t
  | 0, hk, d, hd, hdk, t => by
    obtain rfl : d = n := by omega
    rw [headInverse_zero, boundaryFourier_eq_tailFourier hφ.continuous hs]
  | k + 1, hk, d, hd, hdk, t => by
    have ih := headInverse_boundaryFourier hφ hs k (by omega) (d + 1) (by omega) (by omega)
    obtain ⟨R, hRb⟩ := hs.isCompact.isBounded.subset_closedBall (0 : EuclideanPoint n)
    have hR : ∀ y, R < ‖y‖ → φ y = 0 := fun y hy => eq_zero_of_tsupport_subset_closedBall hRb hy
    set j : Fin n := ⟨k, by omega⟩ with hj_def
    have hj : (⟨n - (d + 1), by omega⟩ : Fin n) = j := Fin.ext (by simp [j]; omega)
    have he : headInverse k (by omega) (boundaryFourier φ) =
        slotFourier j (tailFourier d hd φ) := by
      funext y
      rw [ih y]
      simp only [tailFourier]
      rw [hj]
    rw [headInverse_succ (by omega) (continuous_boundaryFourier_of_hasCompactSupport
      hφ.continuous hs) (fun t => integrable_boundaryFourier_headMerge hφ hs hk t), he]
    obtain ⟨hcu, -, hvan⟩ := tailFourier_props hφ.continuous hR d hd
    have hc : Continuous fun r => tailFourier d hd φ (Function.update t j r) :=
      hcu.comp ((continuous_const (y := t)).update j continuous_id)
    have hu := integrable_update_of_bound j hcu (R := R)
      (fun y hy => hvan y j (by simp [j]; omega) hy) t
    have hF := integrable_tailFourier_update hφ hs (d := d) (by omega) t
    simp only [tailFourier] at hF
    rw [hj] at hF
    simp only [slotFourier_update] at hF
    obtain ⟨hC, hS⟩ := integrable_cos_sin_of_integrable_lineFourier j hu hF
    exact slotInverse_slotFourier j hc hu hC hS

/-- **Fourier inversion** [BDS82, 30.4, p. 247]: for a test function `φ`,
`φ(t) = (2π)⁻ⁿ ∫ exp(−tₙxₙeₙ) ⋯ exp(−t₁x₁e₁) Fφ(x) dx`. -/
theorem boundaryFourier_inversion {φ : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hφ : ContDiff ℝ ∞ φ) (hs : HasCompactSupport φ) (t : EuclideanPoint n) :
    ((2 * Real.pi) ^ n)⁻¹ • ∫ x, 𝕄 (𝔈 (cliffordExpProduct (-t) (List.finRange n).reverse x))
      (boundaryFourier φ x) = φ t := by
  rw [← headInverse_full, headInverse_boundaryFourier hφ hs n le_rfl 0 (Nat.zero_le n) (by omega)]
  rfl

end CliffordAnalysis
