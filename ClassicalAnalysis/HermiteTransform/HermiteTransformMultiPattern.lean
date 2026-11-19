/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HermiteTransform.HermiteTransformMulti

/-!
# The higher dimensional Hermite transform: weight, pattern functions and reconstruction

The reconstruction of a signal on `ℝᵐ` from its Hermite coefficients on a square sampling grid
[BDeSS03, §3], for a scale `σ > 0` and a sampling period `T > 0`. The source's "square sampling
grid `P`" is read as `P = Tℤᵐ`, the points `p_k = (k₁T, …, kₘT)`, `k ∈ ℤᵐ` (`hermiteGridPoint`),
the one-dimensional grid `kT` of [BDeSS03, §2] in each coordinate. The expansion is read in the
real `L²(ℝᵐ)` for `L ∈ L²(ℝᵐ)`, as in `ClassicalAnalysis/HermiteTransform/HermiteTransform.lean`.

## Main results

* `hasSum_pi_prod` — a finite product of absolutely summable series is summable over the product
  index set, with sum the product of the sums;
* `hermiteWeightMulti_eq_prod`, `hermiteWeightMulti_pos`, `le_hermiteWeightMulti`,
  `hermiteWeightMulti_sub_hermiteGridPoint`, `continuous_hermiteWeightMulti` — the weight
  `W̃^σ(x) = ∑_{p ∈ P} Ṽ^σ(x − p) = ∏ⱼ W̃^σ(xⱼ)` is positive with a uniform lower bound,
  `P`-periodic and continuous;
* `hermitePatternMulti_eq_prod` — the pattern functions
  `Q_α^σ = Ṽ^σ G_α^σ / W̃^σ = ∏ⱼ Q_{αⱼ}^σ(xⱼ)`;
* `hasSum_hermiteCoefficientMulti_smul_hermitePatternMulti`,
  `hasSum_hermiteWindowMulti_mul_div_hermiteWeightMulti` — the decomposition
  `L = ∑_{p ∈ P} ∑_α L_α^σ(p) Q_α^σ(· − p)` in `L²(ℝᵐ)` for `L ∈ L²(ℝᵐ)`, the grid outside;
  `hasSum_tsum_hermiteCoefficientMulti_smul_hermitePatternMulti` — the source's order, `α` outside,
  for signals with `∑_{p ∈ P} ‖Ṽ^σ(· − p) L‖_{L²} < ∞`, which every `L ∈ L²(ℝᵐ)` of bounded support
  meets (`summable_sqrt_integral_of_bounded_support_multi`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Topology

namespace ClassicalAnalysis

/-! ### Products of series -/

/-- **A finite product of absolutely summable series**: if `∑ₖ fᵢ(k) = aᵢ` absolutely for each `i`
of a finite `ι`, then `∑_{k : ι → κ} ∏ᵢ fᵢ(kᵢ) = ∏ᵢ aᵢ`. -/
theorem hasSum_pi_prod {ι κ : Type*} [Fintype ι] {f : ι → κ → ℝ} {a : ι → ℝ}
    (hf : ∀ i, HasSum (f i) (a i)) (hn : ∀ i, Summable fun k => ‖f i k‖) :
    HasSum (fun k : ι → κ => ∏ i, f i (k i)) (∏ i, a i) := by
  classical
  have hs : Summable fun k : ι → κ => ‖∏ i, f i (k i)‖ := by
    refine summable_of_sum_le (c := ∏ i, ∑' c, ‖f i c‖) (fun _ => norm_nonneg _) fun F => ?_
    have hF : F ⊆ Fintype.piFinset fun i => F.image fun k => k i := fun k hk =>
      Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hk
    calc ∑ k ∈ F, ‖∏ i, f i (k i)‖
        ≤ ∑ k ∈ Fintype.piFinset (fun i => F.image fun k => k i), ∏ i, ‖f i (k i)‖ := by
          simp_rw [norm_prod]
          exact Finset.sum_le_sum_of_subset_of_nonneg hF fun _ _ _ =>
            Finset.prod_nonneg fun _ _ => norm_nonneg _
      _ = ∏ i, ∑ c ∈ F.image (fun k => k i), ‖f i c‖ := by rw [Finset.prod_univ_sum]
      _ ≤ ∏ i, ∑' c, ‖f i c‖ := Finset.prod_le_prod₀
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          fun i _ => (hn i).sum_le_tsum _ fun _ _ => norm_nonneg _
  have h1 := (hs.of_norm.hasSum).comp (f := fun s : ι → Finset κ => Fintype.piFinset s)
    (tendsto_atTop_atTop.2 fun F => ⟨fun i => F.image fun k => k i, fun s hs k hk =>
      Fintype.mem_piFinset.2 fun i => hs i (Finset.mem_image_of_mem _ hk)⟩)
  have h2 : Tendsto (fun s : ι → Finset κ => ∏ i, ∑ c ∈ s i, f i c) atTop (𝓝 (∏ i, a i)) :=
    tendsto_finsetProd _ fun i _ => (hf i).comp
      (tendsto_atTop_atTop.2 fun F => ⟨fun _ => F, fun s hs => hs i⟩)
  simp_rw [Finset.prod_univ_sum] at h2
  rw [← tendsto_nhds_unique h1 h2]
  exact hs.of_norm.hasSum

/-! ### The weight function -/

variable {m : ℕ}

/-- The point `p_k = (k₁T, …, kₘT)` of the square sampling grid `P = Tℤᵐ`. -/
def hermiteGridPoint (T : ℝ) (k : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j => (k j : ℝ) * T

/-- The coordinates of `x − p_k`. -/
theorem sub_hermiteGridPoint_apply (T : ℝ) (x : EuclideanSpace ℝ (Fin m)) (k : Fin m → ℤ)
    (j : Fin m) : (x - hermiteGridPoint T k) j = x j - k j * T := by
  simp [hermiteGridPoint]

/-- The weight function `W̃^σ(x) = ∑_{p ∈ P} Ṽ^σ(x − p)` on `ℝᵐ` [BDeSS03, §3], `P = Tℤᵐ`. -/
def hermiteWeightMulti (σ T : ℝ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑' k : Fin m → ℤ, hermiteWindowMulti σ (x - hermiteGridPoint T k)

/-- The pattern functions `Q_α^σ(x) = Ṽ^σ(x) G_α^σ(x) / W̃^σ(x)` on `ℝᵐ` [BDeSS03, §3]. -/
def hermitePatternMulti (σ T : ℝ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ :=
  hermiteWindowMulti σ x * hermiteTransformPolyMulti σ α x / hermiteWeightMulti σ T x

/-- `Ṽ^σ(x − p_k) = ∏ⱼ Ṽ^σ(xⱼ − kⱼT)`. -/
theorem hermiteWindowMulti_sub_hermiteGridPoint (σ T : ℝ) (x : EuclideanSpace ℝ (Fin m))
    (k : Fin m → ℤ) :
    hermiteWindowMulti σ (x - hermiteGridPoint T k) = ∏ j, hermiteWindow σ (x j - k j * T) := by
  simp only [hermiteWindowMulti_eq_prod, sub_hermiteGridPoint_apply]

/-- **The window translates are summable** over the grid:
`∑_{k ∈ ℤᵐ} Ṽ^σ(x − p_k) = ∏ⱼ W̃^σ(xⱼ)`. -/
theorem hasSum_hermiteWindowMulti_sub {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun k : Fin m → ℤ => hermiteWindowMulti σ (x - hermiteGridPoint T k))
      (∏ j, hermiteWeight σ T (x j)) := by
  simp_rw [hermiteWindowMulti_sub_hermiteGridPoint]
  refine hasSum_pi_prod (f := fun j (k : ℤ) => hermiteWindow σ (x j - k * T))
    (fun j => hasSum_hermiteWeight hσ hT (x j)) fun j => ?_
  simp_rw [Real.norm_of_nonneg (hermiteWindow_nonneg σ _)]
  exact summable_hermiteWindow_sub hσ hT (x j)

/-- **The weight is separable** [BDeSS03, §3]: `W̃^σ(x) = ∏ⱼ W̃^σ(xⱼ)`. -/
theorem hermiteWeightMulti_eq_prod {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin m)) : hermiteWeightMulti σ T x = ∏ j, hermiteWeight σ T (x j) :=
  (hasSum_hermiteWindowMulti_sub hσ hT x).tsum_eq

/-- `∑_{k ∈ ℤᵐ} Ṽ^σ(x − p_k) = W̃^σ(x)`. -/
theorem hasSum_hermiteWeightMulti {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun k : Fin m → ℤ => hermiteWindowMulti σ (x - hermiteGridPoint T k))
      (hermiteWeightMulti σ T x) := by
  rw [hermiteWeightMulti_eq_prod hσ hT]
  exact hasSum_hermiteWindowMulti_sub hσ hT x

/-- **A uniform positive lower bound** `W̃^σ(x) ≥ ((√π σ)^{−1/2} e^{−T²/(8σ²)})ᵐ`. -/
theorem le_hermiteWeightMulti {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin m)) :
    ((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2))) ^ m ≤ hermiteWeightMulti σ T x := by
  rw [hermiteWeightMulti_eq_prod hσ hT,
    show ((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2))) ^ m =
      ∏ _j : Fin m, (√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2)) by simp]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun j _ => le_hermiteWeight hσ hT _

/-- **The weight function is positive** [BDeSS03, §3]. -/
theorem hermiteWeightMulti_pos {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin m)) : 0 < hermiteWeightMulti σ T x :=
  lt_of_lt_of_le (by positivity) (le_hermiteWeightMulti hσ hT x)

/-- **The weight function is `P`-periodic**: `W̃^σ(x − p_k) = W̃^σ(x)`. -/
theorem hermiteWeightMulti_sub_hermiteGridPoint {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin m)) (k : Fin m → ℤ) :
    hermiteWeightMulti σ T (x - hermiteGridPoint T k) = hermiteWeightMulti σ T x := by
  simp only [hermiteWeightMulti_eq_prod hσ hT, sub_hermiteGridPoint_apply,
    hermiteWeight_sub_int_mul]

/-- **The weight function is continuous**. -/
theorem continuous_hermiteWeightMulti {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Continuous (hermiteWeightMulti (m := m) σ T) := by
  have : hermiteWeightMulti (m := m) σ T = fun x => ∏ j, hermiteWeight σ T (x j) :=
    funext (hermiteWeightMulti_eq_prod hσ hT)
  rw [this]
  exact continuous_finsetProd _ fun j _ =>
    (continuous_hermiteWeight hσ hT).comp ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _))

/-- **The pattern functions are separable** [BDeSS03, §3]: `Q_α^σ(x) = ∏ⱼ Q_{αⱼ}^σ(xⱼ)`. -/
theorem hermitePatternMulti_eq_prod {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (α : Fin m → ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    hermitePatternMulti σ T α x = ∏ j, hermitePattern σ T (α j) (x j) := by
  rw [hermitePatternMulti, ← hermiteTransformFunctionMulti,
    hermiteTransformFunctionMulti_eq_prod, hermiteWeightMulti_eq_prod hσ hT,
    ← Finset.prod_div_distrib]
  rfl

/-- `Q_α^σ = K_α^σ / W̃^σ`. -/
theorem hermitePatternMulti_eq_div (σ T : ℝ) (α : Fin m → ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    hermitePatternMulti σ T α x =
      hermiteTransformFunctionMulti σ α x / hermiteWeightMulti σ T x := rfl

/-- **The expansion (1) on `ℝᵐ`**: `∑_{p ∈ P} (W̃^σ(x))⁻¹ L(x) Ṽ^σ(x − p) = L(x)`. -/
theorem hasSum_hermiteWeightMulti_inv_mul {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    HasSum (fun k : Fin m → ℤ => (hermiteWeightMulti σ T x)⁻¹ *
      (L x * hermiteWindowMulti σ (x - hermiteGridPoint T k))) (L x) := by
  have h := ((hasSum_hermiteWeightMulti hσ hT x).mul_left (L x)).mul_left
    (hermiteWeightMulti σ T x)⁻¹
  rwa [mul_left_comm, inv_mul_cancel₀ (hermiteWeightMulti_pos hσ hT x).ne', mul_one] at h

/-! ### Square integrability -/

/-- The window is bounded by `(√π σ)^{−m/2}`. -/
theorem hermiteWindowMulti_le (σ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    hermiteWindowMulti σ x ≤ (1 / √(√π * σ)) ^ m := by
  rw [hermiteWindowMulti]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  exact div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.2 (Finset.sum_nonneg fun j _ => sq_nonneg _)) (by positivity)

/-- The window is nonnegative. -/
theorem hermiteWindowMulti_nonneg (σ : ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    0 ≤ hermiteWindowMulti σ x := by
  rw [hermiteWindowMulti]; positivity

/-- The window is continuous. -/
theorem continuous_hermiteWindowMulti (σ : ℝ) :
    Continuous (hermiteWindowMulti (m := m) σ) := by
  have : hermiteWindowMulti (m := m) σ =
      fun x => (1 / √(√π * σ)) ^ m * rexp (-‖x‖ ^ 2 / (2 * σ ^ 2)) :=
    funext (hermiteWindowMulti_eq_norm σ)
  rw [this]
  fun_prop

/-- `Ṽ^σ(· − a) L ∈ L²(ℝᵐ)` for `L ∈ L²(ℝᵐ)`. -/
theorem memLp_hermiteWindowMulti_sub_mul (σ : ℝ) {L : EuclideanSpace ℝ (Fin m) → ℝ}
    (hL : MemLp L 2 volume) (a : EuclideanSpace ℝ (Fin m)) :
    MemLp (fun x => hermiteWindowMulti σ (x - a) * L x) 2 volume :=
  hL.of_le_mul (c := (1 / √(√π * σ)) ^ m)
    (((continuous_hermiteWindowMulti σ).comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      hL.aestronglyMeasurable) (ae_of_all _ fun x => by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg (hermiteWindowMulti_nonneg σ _)]
        exact hermiteWindowMulti_le σ _)

/-- `(W̃^σ)⁻¹ ≤ ((√π σ)^{−1/2} e^{−T²/(8σ²)})^{−m}`. -/
theorem hermiteWeightMulti_inv_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (x : EuclideanSpace ℝ (Fin m)) :
    (hermiteWeightMulti σ T x)⁻¹ ≤ (((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2))) ^ m)⁻¹ :=
  inv_anti₀ (by positivity) (le_hermiteWeightMulti hσ hT x)

/-- `g / W̃^σ ∈ L²(ℝᵐ)` for `g ∈ L²(ℝᵐ)`. -/
theorem memLp_div_hermiteWeightMulti {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : MemLp g 2 volume) :
    MemLp (fun x => g x / hermiteWeightMulti σ T x) 2 volume :=
  hg.of_le_mul (c := (((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2))) ^ m)⁻¹)
    (hg.aestronglyMeasurable.div₀ (continuous_hermiteWeightMulti hσ hT).aestronglyMeasurable)
    (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
        abs_of_pos (hermiteWeightMulti_pos hσ hT x), div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (hermiteWeightMulti_inv_le hσ hT x) (abs_nonneg _))

/-- `x ↦ Q_α^σ(x − a)` is square integrable on `ℝᵐ`. -/
theorem memLp_hermitePatternMulti_sub {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) (α : Fin m → ℕ)
    (a : EuclideanSpace ℝ (Fin m)) :
    MemLp (fun x => hermitePatternMulti σ T α (x - a)) 2 volume := by
  have h := memLp_hermiteTransformFunctionMulti_sub σ α a
  refine h.of_le_mul (c := (((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2))) ^ m)⁻¹)
    (h.aestronglyMeasurable.div₀
      ((continuous_hermiteWeightMulti hσ hT).comp
        (continuous_id.sub continuous_const)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [hermitePatternMulti_eq_div]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (hermiteWeightMulti_pos hσ hT (x - a)), div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right (hermiteWeightMulti_inv_le hσ hT _) (abs_nonneg _)

/-- `(W̃^σ)⁻¹ ∈ L^∞(ℝᵐ)`. -/
theorem memLp_top_hermiteWeightMulti_inv {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    MemLp (fun x : EuclideanSpace ℝ (Fin m) => (hermiteWeightMulti σ T x)⁻¹) ⊤ volume :=
  memLp_top_of_bound
    ((continuous_hermiteWeightMulti hσ hT).inv₀
      fun x => (hermiteWeightMulti_pos hσ hT x).ne').aestronglyMeasurable
    ((((√(√π * σ))⁻¹ * rexp (-T ^ 2 / (8 * σ ^ 2))) ^ m)⁻¹) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (inv_nonneg.2 (hermiteWeightMulti_pos hσ hT x).le)]
      exact hermiteWeightMulti_inv_le hσ hT x)

/-! ### The reconstruction of the complete signal -/

/-- Multiplication by `(W̃^σ)⁻¹`, a bounded operator on `L²(ℝᵐ)`. -/
def hermiteWeightMultiInvL2 {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL volume ⊤ 2 2
    ((memLp_top_hermiteWeightMulti_inv hσ hT).toLp _)

/-- `(W̃^σ)⁻¹ [g] = [g / W̃^σ]`. -/
theorem hermiteWeightMultiInvL2_toLp {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {g : EuclideanSpace ℝ (Fin m) → ℝ} (hg : MemLp g 2 volume) :
    hermiteWeightMultiInvL2 hσ hT (hg.toLp g) = (memLp_div_hermiteWeightMulti hσ hT hg).toLp _ := by
  refine Lp.ext ?_
  rw [hermiteWeightMultiInvL2, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.mul ℝ ℝ)
    ((memLp_top_hermiteWeightMulti_inv hσ hT).toLp _) (hg.toLp g),
    (memLp_top_hermiteWeightMulti_inv hσ hT).coeFn_toLp, hg.coeFn_toLp,
    (memLp_div_hermiteWeightMulti hσ hT hg).coeFn_toLp] with x h1 h2 h3 h4
  rw [h1, h4, ContinuousLinearMap.mul_apply', h2, h3, div_eq_mul_inv, mul_comm]

/-- `(W̃^σ)⁻¹ K_α^σ(· − p) = Q_α^σ(· − p)` for `p ∈ P`, by the periodicity of `W̃^σ`. -/
theorem hermiteWeightMultiInvL2_hermiteTransformLpMulti {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    (α : Fin m → ℕ) (k : Fin m → ℤ) :
    hermiteWeightMultiInvL2 hσ hT (hermiteTransformLpMulti σ α (hermiteGridPoint T k)) =
      (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _ := by
  rw [hermiteTransformLpMulti, hermiteWeightMultiInvL2_toLp]
  refine MemLp.toLp_congr _ _ (ae_of_all _ fun x => ?_)
  simp only [hermitePatternMulti_eq_div, hermiteWeightMulti_sub_hermiteGridPoint hσ hT]

/-- **The pattern-function expansion in the window `p_k`** [BDeSS03, §3]:
`Ṽ^σ(x − p_k) L(x) / W̃^σ(x) = ∑_α L_α^σ(p_k) Q_α^σ(x − p_k)` in `L²(ℝᵐ)`, for `L ∈ L²(ℝᵐ)`. -/
theorem hasSum_hermiteCoefficientMulti_smul_hermitePatternMulti {σ T : ℝ} (hσ : 0 < σ)
    (hT : 0 < T) {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) (k : Fin m → ℤ) :
    HasSum (fun α => hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
        (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _)
      ((memLp_div_hermiteWeightMulti hσ hT
        (memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k))).toLp _) := by
  have h := (hasSum_hermiteCoefficientMulti_smul_hermiteTransformLpMulti hσ
    (memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k))).mapL
      (hermiteWeightMultiInvL2 hσ hT)
  simpa only [map_smul, hermiteWeightMultiInvL2_hermiteTransformLpMulti,
    hermiteWeightMultiInvL2_toLp] using h

/-- **The windowed pieces reassemble the signal** on `ℝᵐ`, in `L²(ℝᵐ)`:
`∑_{p ∈ P} Ṽ^σ(x − p) L(x) / W̃^σ(x) = L(x)` for `L ∈ L²(ℝᵐ)`, by dominated convergence. With
`hasSum_hermiteCoefficientMulti_smul_hermitePatternMulti` this is the decomposition
`L = ∑_{p ∈ P} ∑_α L_α^σ(p) Q_α^σ(· − p)` of [BDeSS03, §3]. -/
theorem hasSum_hermiteWindowMulti_mul_div_hermiteWeightMulti {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) :
    HasSum (fun k : Fin m → ℤ => (memLp_div_hermiteWeightMulti hσ hT
        (memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k))).toLp _) (hL.toLp L) := by
  set g : (Fin m → ℤ) → EuclideanSpace ℝ (Fin m) → ℝ := fun k x =>
    hermiteWindowMulti σ (x - hermiteGridPoint T k) * L x / hermiteWeightMulti σ T x
  set F : (Fin m → ℤ) → Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) := fun k =>
    (memLp_div_hermiteWeightMulti hσ hT
      (memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k))).toLp _
  have hF : ∀ k, (F k : EuclideanSpace ℝ (Fin m) → ℝ) =ᵐ[volume] g k := fun k =>
    MemLp.coeFn_toLp _
  have hS : ∀ᵐ x ∂volume, ∀ s : Finset (Fin m → ℤ),
      (⇑(∑ k ∈ s, F k) : EuclideanSpace ℝ (Fin m) → ℝ) x = ∑ k ∈ s, g k x := by
    rw [ae_all_iff]
    intro s
    filter_upwards [Lp.coeFn_fun_finsetSum s F, ae_all_iff.2 hF] with x h1 h2
    rw [h1]
    exact Finset.sum_congr rfl fun k _ => h2 k
  have hpt : ∀ x, HasSum (fun k => g k x) (L x) := fun x =>
    (hasSum_hermiteWeightMulti_inv_mul hσ hT L x).congr_fun fun k => by simp only [g]; ring
  refine tendsto_Lp_of_dominated (B := fun x => |L x|) hL.abs (fun s => ?_) ?_
  · filter_upwards [hS, hL.coeFn_toLp] with x h1 h2
    rw [h1 s, h2]
    have hW := hermiteWeightMulti_pos hσ hT x
    set S := ∑ k ∈ s, hermiteWindowMulti σ (x - hermiteGridPoint T k)
    have hsum : ∑ k ∈ s, g k x = L x * (S / hermiteWeightMulti σ T x) := by
      simp only [g, S, Finset.sum_div, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h0 : 0 ≤ S / hermiteWeightMulti σ T x :=
      div_nonneg (Finset.sum_nonneg fun k _ => hermiteWindowMulti_nonneg σ _) hW.le
    have hle := (hasSum_hermiteWeightMulti hσ hT x).summable.sum_le_tsum s
      fun k _ => hermiteWindowMulti_nonneg σ _
    rw [(hasSum_hermiteWeightMulti hσ hT x).tsum_eq] at hle
    have h1 : S / hermiteWeightMulti σ T x ≤ 1 := (div_le_one hW).2 hle
    rw [hsum, show L x * (S / hermiteWeightMulti σ T x) - L x =
      L x * (S / hermiteWeightMulti σ T x - 1) by ring, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_le]; constructor <;> linarith
  · filter_upwards [hS, hL.coeFn_toLp] with x h1 h2
    simp only [h1, h2]
    exact hpt x

/-- **Bessel's inequality for a partial window expansion** on `ℝᵐ`:
`‖∑_{α ∈ s} L_α^σ(a) K_α^σ(· − a)‖ ≤ ‖Ṽ^σ(· − a) L‖`. -/
theorem norm_sum_hermiteCoefficientMulti_smul_le {σ : ℝ} (hσ : 0 < σ)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} {a : EuclideanSpace ℝ (Fin m)}
    (hL : MemLp (fun x => hermiteWindowMulti σ (x - a) * L x) 2 volume) (s : Finset (Fin m → ℕ)) :
    ‖∑ α ∈ s, hermiteCoefficientMulti σ L α a • hermiteTransformLpMulti σ α a‖ ≤ ‖hL.toLp _‖ := by
  simp_rw [hermiteCoefficientMulti_eq_inner σ _ hL]
  exact norm_sum_inner_smul_le_of_orthonormal (orthonormal_hermiteTransformLpMulti hσ a) _ s

/-- For a signal in the amalgam space `ℓ¹(L²)` of the windows,
`∑_{p ∈ P} ‖Ṽ^σ(· − p) L‖ < ∞`, the sums `∑_{p ∈ P} L_α^σ(p) Q_α^σ(x − p)` converge in `L²(ℝᵐ)`
for each order `α`. -/
theorem summable_hermiteCoefficientMulti_smul_hermitePatternMulti {σ T : ℝ} (hσ : 0 < σ)
    (hT : 0 < T) {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume)
    (hs : Summable fun k : Fin m → ℤ =>
      √(∫ x, (hermiteWindowMulti σ (x - hermiteGridPoint T k) * L x) ^ 2)) (α : Fin m → ℕ) :
    Summable fun k : Fin m → ℤ => hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
      (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _ := by
  refine Summable.of_norm_bounded (hs.mul_left ‖hermiteWeightMultiInvL2 (m := m) hσ hT‖)
    fun k => ?_
  rw [← hermiteWeightMultiInvL2_hermiteTransformLpMulti hσ hT α k, ← map_smul,
    ← Finset.sum_singleton (fun α => hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
      hermiteTransformLpMulti σ α (hermiteGridPoint T k)) α]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← norm_toLp_eq_sqrt_integral
    (memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k))]
  exact norm_sum_hermiteCoefficientMulti_smul_le hσ _ _

/-- **The pattern-function expansion in the source's order** [BDeSS03, §3]:
`L(x) = ∑_α ∑_{p ∈ P} L_α^σ(p) Q_α^σ(x − p)` in `L²(ℝᵐ)`, for a signal `L ∈ L²(ℝᵐ)` with
`∑_{p ∈ P} ‖Ṽ^σ(· − p) L‖_{L²} < ∞`, by Tannery's theorem from the window-wise expansions and
`hasSum_hermiteWindowMulti_mul_div_hermiteWeightMulti`. -/
theorem hasSum_tsum_hermiteCoefficientMulti_smul_hermitePatternMulti {σ T : ℝ} (hσ : 0 < σ)
    (hT : 0 < T) {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume)
    (hs : Summable fun k : Fin m → ℤ =>
      √(∫ x, (hermiteWindowMulti σ (x - hermiteGridPoint T k) * L x) ^ 2)) :
    HasSum (fun α => ∑' k : Fin m → ℤ, hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
        (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _) (hL.toLp L) := by
  have hs' : Summable fun k : Fin m → ℤ => ‖hermiteWeightMultiInvL2 (m := m) hσ hT‖ *
      ‖(memLp_hermiteWindowMulti_sub_mul σ hL (hermiteGridPoint T k)).toLp _‖ := by
    simp_rw [norm_toLp_eq_sqrt_integral]; exact hs.mul_left _
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter (Finset (Fin m → ℕ))))
    (f := fun (s : Finset (Fin m → ℕ)) (k : Fin m → ℤ) => ∑ α ∈ s,
      hermiteCoefficientMulti σ L α (hermiteGridPoint T k) •
        (memLp_hermitePatternMulti_sub hσ hT α (hermiteGridPoint T k)).toLp _)
    hs' (fun k => hasSum_hermiteCoefficientMulti_smul_hermitePatternMulti hσ hT hL k)
    (Eventually.of_forall fun s k => by
      simp_rw [← hermiteWeightMultiInvL2_hermiteTransformLpMulti hσ hT _ k, ← map_smul,
        ← map_sum]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left
        (norm_sum_hermiteCoefficientMulti_smul_le hσ _ _) (norm_nonneg _)))
  rw [(hasSum_hermiteWindowMulti_mul_div_hermiteWeightMulti hσ hT hL).tsum_eq] at h
  refine h.congr fun s => ?_
  exact Summable.tsum_finsetSum fun α _ =>
    summable_hermiteCoefficientMulti_smul_hermitePatternMulti hσ hT hL hs α

/-- **Signals of bounded support satisfy the amalgam condition** of
`hasSum_tsum_hermiteCoefficientMulti_smul_hermitePatternMulti`: for `L ∈ L²(ℝᵐ)` vanishing outside
the cube `max_j |xⱼ| ≤ R`, `∑_{p ∈ P} ‖Ṽ^σ(· − p) L‖_{L²} < ∞`. -/
theorem summable_sqrt_integral_of_bounded_support_multi {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T)
    {L : EuclideanSpace ℝ (Fin m) → ℝ} (hL : MemLp L 2 volume) {R : ℝ}
    (hR : ∀ x, (∃ j, R < |x j|) → L x = 0) :
    Summable fun k : Fin m → ℤ =>
      √(∫ x, (hermiteWindowMulti σ (x - hermiteGridPoint T k) * L x) ^ 2) := by
  classical
  set C := (√(√π * σ))⁻¹ * rexp (σ ^ 2 / 2) * rexp R
  set e : ℤ → ℝ := fun k => C * rexp (-(T * |(k : ℝ)|))
  have he : Summable e := (summable_exp_neg_mul_abs_int hT).mul_left C
  have hepos : ∀ k, 0 ≤ e k := fun k => by simp only [e, C]; positivity
  have hprod : Summable fun k : Fin m → ℤ => ∏ j, e (k j) :=
    (hasSum_pi_prod (f := fun _ => e) (fun _ => he.hasSum) fun _ =>
      he.congr fun k => (Real.norm_of_nonneg (hepos k)).symm).summable
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun k => ?_)
    (hprod.mul_left (√(∫ x, L x ^ 2)))
  have hle : ∀ x, (hermiteWindowMulti σ (x - hermiteGridPoint T k) * L x) ^ 2 ≤
      (∏ j, e (k j)) ^ 2 * L x ^ 2 := fun x => by
    by_cases hx : ∃ j, R < |x j|
    · rw [hR x hx]; simp
    · simp only [not_exists, not_lt] at hx
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hermiteWindowMulti_nonneg σ _) ?_ 2)
        (sq_nonneg _)
      rw [hermiteWindowMulti_sub_hermiteGridPoint]
      refine Finset.prod_le_prod₀ (fun j _ => hermiteWindow_nonneg σ _) fun j _ => ?_
      refine (hermiteWindow_sub_le hσ hT (x j) (k j)).trans ?_
      simp only [e, C]
      gcongr
      exact hx j
  have hint : Integrable fun x : EuclideanSpace ℝ (Fin m) => L x ^ 2 := hL.integrable_sq
  calc √(∫ x, (hermiteWindowMulti σ (x - hermiteGridPoint T k) * L x) ^ 2)
      ≤ √(∫ x, (∏ j, e (k j)) ^ 2 * L x ^ 2) := by
        refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
          (hint.const_mul _) (ae_of_all _ hle))
    _ = √(∫ x, L x ^ 2) * ∏ j, e (k j) := by
        rw [integral_const_mul, Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (Finset.prod_nonneg fun j _ => by positivity), mul_comm]

end ClassicalAnalysis
