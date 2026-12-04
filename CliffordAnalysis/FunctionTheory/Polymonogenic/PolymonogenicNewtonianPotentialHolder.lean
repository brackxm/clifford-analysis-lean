/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotentialStrong

/-!
# The Newtonian potential of a Hölder density

[BP82, Property 4]: for `ρ` Hölder continuous on a compact `S` and vanishing off `S`, `n ≥ 1`, the
Newtonian potential `Φ_S` is of class `C^{k+1}` in `S̊` and `D^{k+1}Φ_S = ρ` there
(`contDiffOn_and_ckPointDirac_iterate_ckNewtonianPotential_of_holder`).

## The argument

**A kernel of degree `−n` against a Hölder density** (`contDiff_one_kernelConvolution_of_holder`):
for `K` smooth off `0` with `|K(z)| ≤ C|z|^{−n}`, `|DK(z)| ≤ C|z|^{−n−1}` and `ρ` α-Hölder with
compact support, `Φ = ∫ B(K(x − y), ρ(y)) dy` is of class `C¹`. The kernels `K_δ = (1 − η(·/δ))K`,
cut off near `0`, are smooth, so `Φ_δ` is differentiable with `DΦ_δ = ∫ B(DK_δ(x − y)·, ρ(y)) dy`,
and `Φ_δ → Φ`. Two cut-off kernels agree off `|z| < 2δ`, so `K_δ − K_δ'` is smooth with compact
support and `∫ D(K_δ − K_δ') = 0` (`integral_fderiv_eq_zero`); hence
`DΦ_δ(x) − DΦ_δ'(x) = ∫ B(D(K_δ − K_δ')(x − y)·, ρ(y) − ρ(x)) dy`, at most a constant times
`∫_{|z|<2δ} |z|^{−n−1+α} dz → 0`. The derivatives are uniformly Cauchy, so `Φ ∈ C¹`.

**Property 4.** The `k`-th derivative of `Φ` is the convolution with `DᵏE`, of degree `−n`
(`contDiff_succ_kernelConvolution_of_holder`); near a point of `S̊` the density is a bump times
`ρ`, Hölder on the whole space (`exists_holder_smul`), plus a density vanishing near the point.
So `Φ ∈ C^{k+1}(S̊)`, and the weak solution of Property 3 is a strong one
(`eqOn_ckPointDirac_iterate_of_isCKWeakSolution`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## Cutoffs and small balls -/

/-- A smooth cutoff, `1` for `|z| ≤ 1` and `0` for `|z| ≥ 2`. -/
def unitCutoff (z : EuclideanPoint (n + 1)) : ℝ :=
  (⟨1, 4, one_pos, by norm_num⟩ : ContDiffBump (0 : ℝ)) (euclideanNormSq z)

theorem contDiff_unitCutoff : ContDiff ℝ ∞ (unitCutoff (n := n)) :=
  ContDiffBump.contDiff _ |>.comp contDiff_euclideanNormSq

theorem unitCutoff_eq_one {z : EuclideanPoint (n + 1)} (hz : euclideanNorm z ≤ 1) :
    unitCutoff z = 1 := by
  refine ContDiffBump.one_of_mem_closedBall _ ?_
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (euclideanNormSq_nonneg z),
    ← sq_euclideanNorm]
  nlinarith [euclideanNorm_nonneg z]

theorem unitCutoff_eq_zero {z : EuclideanPoint (n + 1)} (hz : 2 ≤ euclideanNorm z) :
    unitCutoff z = 0 := by
  refine ContDiffBump.zero_of_le_dist _ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (euclideanNormSq_nonneg z), ← sq_euclideanNorm]
  show (4 : ℝ) ≤ _
  nlinarith

theorem unitCutoff_nonneg (z : EuclideanPoint (n + 1)) : 0 ≤ unitCutoff z :=
  ContDiffBump.nonneg _

theorem unitCutoff_le_one (z : EuclideanPoint (n + 1)) : unitCutoff z ≤ 1 :=
  ContDiffBump.le_one _

theorem hasCompactSupport_unitCutoff : HasCompactSupport (unitCutoff (n := n)) :=
  HasCompactSupport.intro (isCompact_euclideanClosedBall 0 2) fun z hz => by
    refine unitCutoff_eq_zero ?_
    have : ¬ euclideanNorm (z - 0) ≤ 2 := hz
    rw [sub_zero] at this
    linarith

/-- `∫_{|z| < r} |z|^s dz → 0` along `r = 2/(j + 1)`, for `s > −(n + 1)`. -/
theorem tendsto_setIntegral_euclideanNorm_rpow_ball {s : ℝ} (hs : -((n : ℝ) + 1) < s) :
    Tendsto (fun j : ℕ => ∫ z in {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 / (j + 1)},
      euclideanNorm z ^ s) atTop (𝓝 0) := by
  have hmeas : ∀ j : ℕ, MeasurableSet {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 / (j + 1)} :=
    fun j => measurableSet_lt continuous_euclideanNorm.measurable measurable_const
  have hanti : Antitone fun j : ℕ => {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 / (j + 1)} :=
    fun i j hij z hz => by
      have : (2 : ℝ) / (j + 1) ≤ 2 / (i + 1) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
      exact lt_of_lt_of_le hz this
  have hint : IntegrableOn (fun z : EuclideanPoint (n + 1) => euclideanNorm z ^ s)
      {z | euclideanNorm z < 2 / ((0 : ℕ) + 1)} :=
    integrableOn_euclideanNorm_rpow_ball (Nat.succ_pos n) (by push_cast; linarith) _
  have h := tendsto_setIntegral_of_antitone hmeas hanti ⟨0, hint⟩
  have h0 : volume (⋂ j : ℕ, {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 / (j + 1)}) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (measure_singleton (0 : EuclideanPoint (n + 1)))
    have hle : euclideanNorm z ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε => ?_
      obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
      have hz' := mem_iInter.1 hz j
      have : (2 : ℝ) / (j + 1) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hj
        nlinarith
      simp only [mem_ofPred_eq] at hz'
      linarith
    have := euclideanNorm_nonneg z
    have hz0 : euclideanNorm z = 0 := le_antisymm hle this
    by_contra hne
    exact (euclideanNorm_pos_of_ne_zero hne).ne' hz0
  rwa [setIntegral_measure_zero _ h0] at h

section CutKernel

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem unitCutoff_smul_eq_one {δ : ℝ} (hδ : 0 < δ) {z : EuclideanPoint (n + 1)}
    (hz : euclideanNorm z ≤ δ) : unitCutoff (δ⁻¹ • z) = 1 := by
  refine unitCutoff_eq_one ?_
  rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hδ), inv_mul_le_iff₀ hδ, mul_one]
  exact hz

theorem unitCutoff_smul_eq_zero {δ : ℝ} (hδ : 0 < δ) {z : EuclideanPoint (n + 1)}
    (hz : 2 * δ ≤ euclideanNorm z) : unitCutoff (δ⁻¹ • z) = 0 := by
  refine unitCutoff_eq_zero ?_
  rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hδ), le_inv_mul_iff₀ hδ]
  linarith

theorem hasFDerivAt_unitCutoff_smul (δ : ℝ) (z : EuclideanPoint (n + 1)) :
    HasFDerivAt (fun y => unitCutoff (δ⁻¹ • y))
      ((fderiv ℝ unitCutoff (δ⁻¹ • z)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ _)) z := by
  have h1 : HasFDerivAt (fun y : EuclideanPoint (n + 1) => δ⁻¹ • y)
      (δ⁻¹ • ContinuousLinearMap.id ℝ _) z := (hasFDerivAt_id z).const_smul δ⁻¹
  exact (contDiff_unitCutoff.differentiable (by simp) _).hasFDerivAt.comp z h1

/-- A bound for the derivative of the cutoff. -/
theorem exists_norm_fderiv_unitCutoff_le :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ z : EuclideanPoint (n + 1), ‖fderiv ℝ unitCutoff z‖ ≤ Cη := by
  obtain ⟨C, hC⟩ := (contDiff_unitCutoff (n := n).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hasCompactSupport_unitCutoff.fderiv (𝕜 := ℝ))
  exact ⟨max C 0, le_max_right _ _, fun z => (hC z).trans (le_max_left _ _)⟩

theorem norm_fderiv_unitCutoff_smul_le {Cη : ℝ} (hCη : ∀ z : EuclideanPoint (n + 1),
    ‖fderiv ℝ unitCutoff z‖ ≤ Cη) {δ : ℝ} (hδ : 0 < δ) (z : EuclideanPoint (n + 1)) :
    ‖fderiv ℝ (fun y => unitCutoff (δ⁻¹ • y)) z‖ ≤ Cη / δ := by
  rw [(hasFDerivAt_unitCutoff_smul δ z).fderiv]
  calc ‖(fderiv ℝ unitCutoff (δ⁻¹ • z)).comp (δ⁻¹ • ContinuousLinearMap.id ℝ _)‖
      ≤ ‖fderiv ℝ unitCutoff (δ⁻¹ • z)‖ * ‖δ⁻¹ • ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ Cη * δ⁻¹ := by
        refine mul_le_mul (hCη _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hCη 0))
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hδ).le]
        exact mul_le_of_le_one_right (inv_pos.2 hδ).le ContinuousLinearMap.norm_id_le
    _ = Cη / δ := by rw [div_eq_mul_inv]

/-- The kernel cut off near `0`, `K_δ = (1 − η(·/δ)) K`. -/
def cutKernel (δ : ℝ) (K : EuclideanPoint (n + 1) → F) (z : EuclideanPoint (n + 1)) : F :=
  (1 - unitCutoff (δ⁻¹ • z)) • K z

theorem contDiff_cutKernel {δ : ℝ} (hδ : 0 < δ) {K : EuclideanPoint (n + 1) → F}
    (hK : ContDiffOn ℝ ∞ K {0}ᶜ) : ContDiff ℝ ∞ (cutKernel δ K) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : euclideanNorm y < δ
  · have : cutKernel δ K =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_euclideanNorm continuous_const).mem_nhds hy] with w hw
      simp [cutKernel, unitCutoff_smul_eq_one hδ (le_of_lt hw)]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · have hy0 : y ≠ 0 := fun h => hy (by rw [h]; simpa [euclideanNorm, euclideanNormSq] using hδ)
    exact (contDiffAt_const.sub (contDiff_unitCutoff.comp
      (contDiff_const_smul δ⁻¹)).contDiffAt).smul
      (hK.contDiffAt (isOpen_compl_singleton.mem_nhds hy0))

theorem fderiv_cutKernel {δ : ℝ} {K : EuclideanPoint (n + 1) → F} (hK : ContDiffOn ℝ ∞ K {0}ᶜ)
    {z : EuclideanPoint (n + 1)} (hz : z ≠ 0) :
    fderiv ℝ (cutKernel δ K) z = (1 - unitCutoff (δ⁻¹ • z)) • fderiv ℝ K z -
      (fderiv ℝ (fun y => unitCutoff (δ⁻¹ • y)) z).smulRight (K z) := by
  have hKd : HasFDerivAt K (fderiv ℝ K z) z :=
    ((hK.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hη := (hasFDerivAt_unitCutoff_smul (n := n) δ z)
  have h := (hη.const_sub 1).smul hKd
  have h' : HasFDerivAt (fun y => (1 - unitCutoff (δ⁻¹ • y)) • K y) _ z := h
  rw [(hasFDerivAt_unitCutoff_smul δ z).fderiv]
  unfold cutKernel
  rw [h'.fderiv]
  ext v
  simp [sub_eq_add_neg]

theorem fderiv_unitCutoff_smul_eq_zero {δ : ℝ} (hδ : 0 < δ) {z : EuclideanPoint (n + 1)}
    (hz : 2 * δ ≤ euclideanNorm z) : fderiv ℝ (fun y => unitCutoff (δ⁻¹ • y)) z = 0 := by
  have hmin : IsLocalMin (fun y : EuclideanPoint (n + 1) => unitCutoff (δ⁻¹ • y)) z :=
    Eventually.of_forall fun y => by
      show unitCutoff (δ⁻¹ • z) ≤ unitCutoff (δ⁻¹ • y)
      rw [unitCutoff_smul_eq_zero hδ hz]; exact unitCutoff_nonneg _
  exact hmin.fderiv_eq_zero

theorem norm_cutKernel_sub_le {δ : ℝ} (hδ : 0 < δ) {K : EuclideanPoint (n + 1) → F} {C : ℝ}
    (hK0 : ∀ z, z ≠ 0 → ‖K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ))) {z : EuclideanPoint (n + 1)}
    (hz : z ≠ 0) :
    ‖cutKernel δ K z - K z‖ ≤ {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ}.indicator
      (fun z => C * euclideanNorm z ^ (-(n : ℝ))) z := by
  have he : cutKernel δ K z - K z = -(unitCutoff (δ⁻¹ • z) • K z) := by
    simp only [cutKernel, sub_smul, one_smul]; abel
  rw [he, norm_neg, norm_smul, Real.norm_of_nonneg (unitCutoff_nonneg _)]
  by_cases h : euclideanNorm z < 2 * δ
  · rw [indicator_of_mem (show z ∈ {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ} from h)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (unitCutoff_le_one _)).trans (hK0 z hz)
  · rw [indicator_of_notMem (show z ∉ {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ} from h),
      unitCutoff_smul_eq_zero hδ (not_lt.1 h), zero_mul]

theorem norm_fderiv_cutKernel_sub_le {δ : ℝ} (hδ : 0 < δ) {K : EuclideanPoint (n + 1) → F}
    (hK : ContDiffOn ℝ ∞ K {0}ᶜ) {C : ℝ}
    (hK0 : ∀ z, z ≠ 0 → ‖K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ)))
    (hK1 : ∀ z, z ≠ 0 → ‖fderiv ℝ K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ) - 1))
    {Cη : ℝ} (hCη0 : 0 ≤ Cη) (hCη : ∀ z : EuclideanPoint (n + 1), ‖fderiv ℝ unitCutoff z‖ ≤ Cη)
    {z : EuclideanPoint (n + 1)} (hz : z ≠ 0) :
    ‖fderiv ℝ (cutKernel δ K) z - fderiv ℝ K z‖ ≤
      {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ}.indicator
        (fun z => (1 + 2 * Cη) * C * euclideanNorm z ^ (-(n : ℝ) - 1)) z := by
  have hN := euclideanNorm_pos_of_ne_zero hz
  have hC : 0 ≤ C := by
    have h1 := (norm_nonneg _).trans (hK0 z hz)
    exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos hN _)
  rw [fderiv_cutKernel hK hz]
  have he : (1 - unitCutoff (δ⁻¹ • z)) • fderiv ℝ K z -
      (fderiv ℝ (fun y => unitCutoff (δ⁻¹ • y)) z).smulRight (K z) - fderiv ℝ K z =
      -(unitCutoff (δ⁻¹ • z) • fderiv ℝ K z +
        (fderiv ℝ (fun y => unitCutoff (δ⁻¹ • y)) z).smulRight (K z)) := by
    ext v; simp only [sub_apply, smul_apply,
      neg_apply, add_apply, sub_smul, one_smul]; abel
  rw [he, norm_neg]
  by_cases h : euclideanNorm z < 2 * δ
  · rw [indicator_of_mem (show z ∈ {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ} from h)]
    have h1 : ‖unitCutoff (δ⁻¹ • z) • fderiv ℝ K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ) - 1) := by
      rw [norm_smul, Real.norm_of_nonneg (unitCutoff_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (unitCutoff_le_one _)).trans (hK1 z hz)
    have h2 : ‖(fderiv ℝ (fun y => unitCutoff (δ⁻¹ • y)) z).smulRight (K z)‖ ≤
        2 * Cη * C * euclideanNorm z ^ (-(n : ℝ) - 1) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have hpow : euclideanNorm z ^ (-(n : ℝ)) = euclideanNorm z * euclideanNorm z ^ (-(n : ℝ) - 1) := by
        conv_lhs => rw [show (-(n : ℝ)) = 1 + (-(n : ℝ) - 1) by ring, Real.rpow_add hN,
          Real.rpow_one]
      have hzδ : euclideanNorm z / δ ≤ 2 := by rw [div_le_iff₀ hδ]; linarith
      calc ‖fderiv ℝ (fun y => unitCutoff (δ⁻¹ • y)) z‖ * ‖K z‖
          ≤ (Cη / δ) * (C * euclideanNorm z ^ (-(n : ℝ))) :=
            mul_le_mul (norm_fderiv_unitCutoff_smul_le hCη hδ z) (hK0 z hz) (norm_nonneg _)
              (div_nonneg hCη0 hδ.le)
        _ = Cη * C * (euclideanNorm z / δ) * euclideanNorm z ^ (-(n : ℝ) - 1) := by
            rw [hpow]; field_simp
        _ ≤ Cη * C * 2 * euclideanNorm z ^ (-(n : ℝ) - 1) := by
            gcongr
        _ = 2 * Cη * C * euclideanNorm z ^ (-(n : ℝ) - 1) := by ring
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ C * euclideanNorm z ^ (-(n : ℝ) - 1) + 2 * Cη * C * euclideanNorm z ^ (-(n : ℝ) - 1) :=
        add_le_add h1 h2
      _ = (1 + 2 * Cη) * C * euclideanNorm z ^ (-(n : ℝ) - 1) := by ring
  · rw [indicator_of_notMem (show z ∉ {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ} from h),
      unitCutoff_smul_eq_zero hδ (not_lt.1 h), fderiv_unitCutoff_smul_eq_zero hδ (not_lt.1 h)]
    simp

/-- Two cut-off kernels differ only on `|z| < 2δ`, by `O(|z|^{−n−1})` in the derivative. -/
theorem norm_fderiv_cutKernel_sub_cutKernel_mul_le {δ δ' : ℝ} (hδ' : 0 < δ') (hδδ' : δ' ≤ δ)
    {K : EuclideanPoint (n + 1) → F} (hK : ContDiffOn ℝ ∞ K {0}ᶜ) {C : ℝ}
    (hK0 : ∀ z, z ≠ 0 → ‖K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ)))
    (hK1 : ∀ z, z ≠ 0 → ‖fderiv ℝ K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ) - 1))
    {Cη : ℝ} (hCη0 : 0 ≤ Cη) (hCη : ∀ z : EuclideanPoint (n + 1), ‖fderiv ℝ unitCutoff z‖ ≤ Cη)
    {α : ℝ} {z : EuclideanPoint (n + 1)} (hz : z ≠ 0) :
    ‖fderiv ℝ (cutKernel δ' K) z - fderiv ℝ (cutKernel δ K) z‖ * euclideanNorm z ^ α ≤
      {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ}.indicator
        (fun z => 2 * ((1 + 2 * Cη) * C) * euclideanNorm z ^ (-(n : ℝ) - 1 + α)) z := by
  have hδ := hδ'.trans_le hδδ'
  have hN := euclideanNorm_pos_of_ne_zero hz
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK0 z hz))
    (Real.rpow_pos_of_pos hN _)
  have h1 := norm_fderiv_cutKernel_sub_le hδ' hK hK0 hK1 hCη0 hCη hz
  have h2 := norm_fderiv_cutKernel_sub_le hδ hK hK0 hK1 hCη0 hCη hz
  have htri : ‖fderiv ℝ (cutKernel δ' K) z - fderiv ℝ (cutKernel δ K) z‖ ≤
      ‖fderiv ℝ (cutKernel δ' K) z - fderiv ℝ K z‖ + ‖fderiv ℝ (cutKernel δ K) z - fderiv ℝ K z‖ := by
    rw [norm_sub_rev (fderiv ℝ (cutKernel δ K) z)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hM : 0 ≤ (1 + 2 * Cη) * C * euclideanNorm z ^ (-(n : ℝ) - 1) :=
    mul_nonneg (mul_nonneg (by linarith) hC) (Real.rpow_nonneg hN.le _)
  by_cases h : euclideanNorm z < 2 * δ
  · rw [indicator_of_mem (show z ∈ {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ} from h)]
    have h1' := h1.trans (indicator_apply_le' (fun _ => le_rfl) (fun _ => hM))
    have h2' := h2.trans (indicator_apply_le' (fun _ => le_rfl) (fun _ => hM))
    calc _ ≤ (2 * ((1 + 2 * Cη) * C * euclideanNorm z ^ (-(n : ℝ) - 1))) * euclideanNorm z ^ α :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN.le _)
      _ = _ := by rw [Real.rpow_add hN]; ring
  · rw [indicator_of_notMem (show z ∉ {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ} from h)]
      at h2 ⊢
    have h' : ¬ euclideanNorm z < 2 * δ' := fun h' => h (h'.trans_le (by linarith))
    rw [indicator_of_notMem (show z ∉ {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ'} from h')]
      at h1
    have h0 : ‖fderiv ℝ (cutKernel δ' K) z - fderiv ℝ (cutKernel δ K) z‖ = 0 :=
      le_antisymm (by linarith) (norm_nonneg _)
    rw [h0, zero_mul]

end CutKernel

section Holder

variable {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]

omit [NormedSpace ℝ G] in
/-- A Hölder function is continuous. -/
theorem continuous_of_holder {ρ : EuclideanPoint (n + 1) → G} {α L : ℝ} (hα : 0 < α)
    (hρ : ∀ x y, ‖ρ x - ρ y‖ ≤ L * euclideanNorm (x - y) ^ α) : Continuous ρ := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous fun y => L * euclideanNorm (y - x) ^ α :=
    continuous_const.mul ((continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).rpow_const
      fun _ => Or.inr hα.le)
  have h0 : (fun y => L * euclideanNorm (y - x) ^ α) x = 0 := by
    simp [euclideanNorm, euclideanNormSq, Real.zero_rpow hα.ne']
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y => hρ y x) (h0 ▸ hc.tendsto x)

omit [FiniteDimensional ℝ F] in
theorem norm_precompL_apply_apply_le (B : F →L[ℝ] G →L[ℝ] H) (d : EuclideanPoint (n + 1) →L[ℝ] F)
    (r : G) : ‖B.precompL (EuclideanPoint (n + 1)) d r‖ ≤ ‖B‖ * ‖d‖ * ‖r‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  calc ‖B (d v) r‖ ≤ ‖B‖ * ‖d v‖ * ‖r‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (‖d‖ * ‖v‖) * ‖r‖ := by gcongr; exact d.le_opNorm v
    _ = _ := by ring

omit [FiniteDimensional ℝ F] in
/-- `∫ dφ = 0` for `φ` of class `C¹` with compact support. -/
theorem integral_fderiv_eq_zero {φ : EuclideanPoint (n + 1) → F} (hφ : ContDiff ℝ 1 φ)
    (hc : HasCompactSupport φ) : ∫ z, fderiv ℝ φ z = 0 := by
  have hdi : Integrable (fderiv ℝ φ) :=
    (hφ.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  ext v
  rw [ContinuousLinearMap.integral_apply hdi]
  change _ = (0 : F)
  have h := integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (μ := volume) (f := φ)
    (f' := fderiv ℝ φ) (g := fun _ : EuclideanPoint (n + 1) => (1 : ℝ)) (g' := fun _ => 0) (v := v)
    (B := (ContinuousLinearMap.lsmul ℝ ℝ).flip)
    (by simpa using hdi.apply_continuousLinearMap v) (by simp)
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hc)
    (fun x _ => ((hφ.differentiable (by simp)) x).hasFDerivAt) (fun x _ => hasFDerivAt_const _ x)
  simp at h
  exact h

/-- **A kernel of degree `−n` against a Hölder density with compact support** gives a `C¹` function,
`n ≥ 1`. -/
theorem contDiff_one_kernelConvolution_of_holder [CompleteSpace H] (hn : 1 ≤ n) {B : F →L[ℝ] G →L[ℝ] H}
    {K : EuclideanPoint (n + 1) → F} (hK : ContDiffOn ℝ ∞ K {0}ᶜ) {C : ℝ}
    (hK0 : ∀ z, z ≠ 0 → ‖K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ)))
    (hK1 : ∀ z, z ≠ 0 → ‖fderiv ℝ K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ) - 1))
    {ρ : EuclideanPoint (n + 1) → G} (hρc : HasCompactSupport ρ) {α L : ℝ} (hα : 0 < α)
    (hρ : ∀ x y, ‖ρ x - ρ y‖ ≤ L * euclideanNorm (x - y) ^ α) :
    ContDiff ℝ 1 (ClassicalAnalysis.kernelConvolution volume B K ρ) := by
  have hρcont : Continuous ρ := continuous_of_holder hα hρ
  obtain ⟨Mρ₀, hMρ₀⟩ := hρcont.bounded_above_of_compact_support hρc
  set Mρ := max Mρ₀ 0
  have hMρ : ∀ y, ‖ρ y‖ ≤ Mρ := fun y => (hMρ₀ y).trans (le_max_left _ _)
  have hMρ0 : 0 ≤ Mρ := le_max_right _ _
  have hdim : 1 < Module.finrank ℝ (EuclideanPoint (n + 1)) := by simp; omega
  have hne : ∀ x : EuclideanPoint (n + 1), ∀ᵐ y ∂(volume : Measure (EuclideanPoint (n + 1))),
      x - y ≠ 0 := fun x => by
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) (measure_singleton x)
    simp only [mem_ofPred_eq, ne_eq, not_not, sub_eq_zero] at hy
    exact hy.symm
  -- `K` is locally integrable
  have hKn0 : LocallyIntegrable (fun z : EuclideanPoint (n + 1) => euclideanNorm z ^ (-(n : ℝ))) :=
    locallyIntegrable_euclideanNorm_rpow (Nat.succ_pos n) (by push_cast; linarith)
  have hC0 : 0 ≤ C := by
    have hz : (Pi.single 0 1 : EuclideanPoint (n + 1)) ≠ 0 := by
      intro h; have := congrFun h 0; simp at this
    have h1 := (norm_nonneg _).trans (hK0 _ hz)
    exact nonneg_of_mul_nonneg_left h1 (Real.rpow_pos_of_pos (euclideanNorm_pos_of_ne_zero hz) _)
  have hKi : LocallyIntegrable K := by
    have hmeas : AEStronglyMeasurable K volume := by
      have := hK.continuousOn.aestronglyMeasurable (μ := volume) isOpen_compl_singleton.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem (by
        rw [ae_iff]; simp : ∀ᵐ z ∂(volume : Measure (EuclideanPoint (n + 1))), z ∈ ({0}ᶜ : Set _))]
        at this
    refine locallyIntegrable_iff.2 fun Q hQ =>
      Integrable.mono' ((hKn0.integrableOn_isCompact hQ).const_mul C) hmeas.restrict ?_
    filter_upwards [ae_restrict_of_ae (hne 0)] with z hz
    rw [zero_sub, neg_ne_zero] at hz
    exact hK0 z hz
  obtain ⟨Cη, hCη0, hCη⟩ := exists_norm_fderiv_unitCutoff_le (n := n)
  set δ : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hδ : ∀ j, 0 < δ j := fun j => by positivity
  have h2δ : ∀ j, 2 * δ j = 2 / ((j : ℝ) + 1) := fun j => by simp only [δ]; ring
  set Kj : ℕ → EuclideanPoint (n + 1) → F := fun j => cutKernel (δ j) K
  have hKjs : ∀ j, ContDiff ℝ ∞ (Kj j) := fun j => contDiff_cutKernel (hδ j) hK
  set w := ClassicalAnalysis.kernelConvolution volume B K ρ
  set wj : ℕ → EuclideanPoint (n + 1) → H := fun j =>
    ClassicalAnalysis.kernelConvolution volume B (Kj j) ρ
  -- the potentials of the cut-off kernels converge
  have hI0 := tendsto_setIntegral_euclideanNorm_rpow_ball (n := n) (s := -(n : ℝ)) (by linarith)
  have hconv : ∀ x, Tendsto (fun j => wj j x) atTop (𝓝 (w x)) := fun x => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (by simpa only [mul_zero] using hI0.const_mul (‖B‖ * Mρ * C))
    set S := {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ j}
    have hS : MeasurableSet S := measurableSet_lt continuous_euclideanNorm.measurable measurable_const
    have hgi : Integrable (fun y => ‖B‖ * Mρ * S.indicator
        (fun z => C * euclideanNorm z ^ (-(n : ℝ))) (x - y)) :=
      ((IntegrableOn.mono_set ((hKn0.integrableOn_isCompact
          (isCompact_euclideanClosedBall 0 (2 * δ j))).const_mul C)
        fun z hz => by
          show euclideanNorm (z - 0) ≤ 2 * δ j
          rw [sub_zero]; exact le_of_lt hz).integrable_indicator hS).comp_sub_left x
        |>.const_mul _
    show ‖(∫ y, B (Kj j (x - y)) (ρ y)) - ∫ y, B (K (x - y)) (ρ y)‖ ≤ _
    rw [← integral_sub (ClassicalAnalysis.integrable_kernelConvolution (hKjs j).continuous.locallyIntegrable
        hρcont.aestronglyMeasurable (Eventually.of_forall hMρ) hρc x)
      (ClassicalAnalysis.integrable_kernelConvolution hKi hρcont.aestronglyMeasurable
        (Eventually.of_forall hMρ) hρc x)]
    refine (norm_integral_le_of_norm_le hgi ?_).trans (le_of_eq ?_)
    · filter_upwards [hne x] with y hy
      rw [← sub_apply, ← map_sub]
      calc ‖B (Kj j (x - y) - K (x - y)) (ρ y)‖ ≤ ‖B‖ * ‖Kj j (x - y) - K (x - y)‖ * ‖ρ y‖ :=
            B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * S.indicator (fun z => C * euclideanNorm z ^ (-(n : ℝ))) (x - y) * Mρ :=
            mul_le_mul (mul_le_mul_of_nonneg_left (norm_cutKernel_sub_le (hδ j) hK0 hy) (norm_nonneg B))
              (hMρ y) (norm_nonneg _) (mul_nonneg (norm_nonneg B) (indicator_nonneg (fun z _ =>
                mul_nonneg hC0 (Real.rpow_nonneg (euclideanNorm_nonneg z) _)) _))
        _ = _ := by ring
    · rw [integral_const_mul, integral_sub_left_eq_self
        (S.indicator fun z => C * euclideanNorm z ^ (-(n : ℝ))) volume x, integral_indicator hS,
        integral_const_mul]
      simp only [S, h2δ]
      ring
  -- the derivatives of the cut-off potentials
  set B' := B.precompL (EuclideanPoint (n + 1))
  set fj : ℕ → EuclideanPoint (n + 1) → (EuclideanPoint (n + 1) →L[ℝ] H) := fun j =>
    ClassicalAnalysis.kernelConvolution volume B' (fderiv ℝ (Kj j)) ρ
  have hKj1 : ∀ j, ContDiff ℝ 1 (Kj j) := fun j => (hKjs j).of_le (by simp)
  have hdKc : ∀ j, Continuous (fderiv ℝ (Kj j)) := fun j => (hKjs j).continuous_fderiv (by simp)
  have hd : ∀ j x, HasFDerivAt (wj j) (fj j x) x := fun j x =>
    ClassicalAnalysis.hasFDerivAt_kernelConvolution hdim (hKj1 j).contDiffOn
      (hKjs j).continuous.locallyIntegrable (hdKc j).locallyIntegrable hρcont.aestronglyMeasurable
      (Eventually.of_forall hMρ) hρc x
  have hfjc : ∀ j, Continuous (fj j) := fun j =>
    ClassicalAnalysis.continuous_kernelConvolution (hdKc j).locallyIntegrable
      hρcont.aestronglyMeasurable (Eventually.of_forall hMρ) hρc
  -- they are uniformly Cauchy, by `∫ d(K_j − K_i) = 0` and the Hölder bound
  set L' := max L 0
  have hρ' : ∀ x y, ‖ρ x - ρ y‖ ≤ L' * euclideanNorm (x - y) ^ α := fun x y =>
    (hρ x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (euclideanNorm_nonneg _) _))
  set s : ℝ := -(n : ℝ) - 1 + α
  have hs : -((n : ℝ) + 1) < s := by simp only [s]; linarith
  set A := 2 * ((1 + 2 * Cη) * C)
  set bnd : ℕ → ℝ := fun i => ‖B‖ * L' *
    (A * ∫ z in {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ i}, euclideanNorm z ^ s)
  have hbnd : Tendsto bnd atTop (𝓝 0) := by
    have := ((tendsto_setIntegral_euclideanNorm_rpow_ball (n := n) hs).const_mul A).const_mul
      (‖B‖ * L')
    simp only [mul_zero] at this
    simpa only [bnd, h2δ] using this
  have hδle : ∀ i j : ℕ, i ≤ j → δ j ≤ δ i := fun i j hij =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  have key : ∀ i j : ℕ, i ≤ j → ∀ x, ‖fj j x - fj i x‖ ≤ bnd i := by
    intro i j hij x
    set φ : EuclideanPoint (n + 1) → F := fun z => Kj j z - Kj i z
    have hφ : ContDiff ℝ 1 φ := (hKj1 j).sub (hKj1 i)
    have hφc : HasCompactSupport φ :=
      HasCompactSupport.intro (isCompact_euclideanClosedBall 0 (2 * δ i)) fun z hz => by
        have hz' : 2 * δ i ≤ euclideanNorm z := by
          have : ¬ euclideanNorm (z - 0) ≤ 2 * δ i := hz
          rw [sub_zero] at this; linarith
        simp only [φ, Kj, cutKernel, unitCutoff_smul_eq_zero (hδ i) hz',
          unitCutoff_smul_eq_zero (hδ j) (by linarith [hδle i j hij] : 2 * δ j ≤ euclideanNorm z),
          sub_zero, one_smul, sub_self]
    have hdφ : ∀ z, fderiv ℝ φ z = fderiv ℝ (Kj j) z - fderiv ℝ (Kj i) z := fun z =>
      fderiv_sub ((hKj1 j).differentiable (by simp) z) ((hKj1 i).differentiable (by simp) z)
    have hdφi : Integrable (fderiv ℝ φ) :=
      (hφ.continuous_fderiv (by simp)).integrable_of_hasCompactSupport (μ := volume)
        (hφc.fderiv (𝕜 := ℝ))
    have hIj := ClassicalAnalysis.integrable_kernelConvolution (B := B')
      ((hdKc j).locallyIntegrable (μ := volume))
      hρcont.aestronglyMeasurable (Eventually.of_forall hMρ) hρc x
    have hIi := ClassicalAnalysis.integrable_kernelConvolution (B := B')
      ((hdKc i).locallyIntegrable (μ := volume))
      hρcont.aestronglyMeasurable (Eventually.of_forall hMρ) hρc x
    have hI0 : Integrable (fun y => B' (fderiv ℝ φ (x - y)) (ρ x)) :=
      (B'.flip (ρ x)).integrable_comp (hdφi.comp_sub_left x)
    have hzero : ∫ y, B' (fderiv ℝ φ (x - y)) (ρ x) = 0 := by
      have h := (B'.flip (ρ x)).integral_comp_comm (hdφi.comp_sub_left x)
      rw [integral_sub_left_eq_self (fderiv ℝ φ) volume x, integral_fderiv_eq_zero hφ hφc,
        map_zero] at h
      exact h
    have heq : fj j x - fj i x = ∫ y, B' (fderiv ℝ φ (x - y)) (ρ y - ρ x) := by
      rw [show (fun y => B' (fderiv ℝ φ (x - y)) (ρ y - ρ x)) = fun y =>
          B' (fderiv ℝ φ (x - y)) (ρ y) - B' (fderiv ℝ φ (x - y)) (ρ x) from
          funext fun y => map_sub _ _ _]
      rw [integral_sub ((hIj.sub hIi).congr (Eventually.of_forall fun y => by
        simp only [hdφ, map_sub, sub_apply, Pi.sub_apply])) hI0, hzero, sub_zero]
      show (∫ y, B' (fderiv ℝ (Kj j) (x - y)) (ρ y)) - ∫ y, B' (fderiv ℝ (Kj i) (x - y)) (ρ y) = _
      rw [← integral_sub hIj hIi]
      congr 1; funext y; rw [hdφ, map_sub, sub_apply]
    rw [heq]
    set S := {z : EuclideanPoint (n + 1) | euclideanNorm z < 2 * δ i}
    have hS : MeasurableSet S := measurableSet_lt continuous_euclideanNorm.measurable measurable_const
    have hgi : Integrable (fun y => ‖B‖ * L' * S.indicator (fun z => A * euclideanNorm z ^ s) (x - y)) :=
      ((IntegrableOn.integrable_indicator (Integrable.const_mul
        (integrableOn_euclideanNorm_rpow_ball (Nat.succ_pos n) (by push_cast; exact hs) (2 * δ i)) A) hS).comp_sub_left
        x).const_mul _
    refine (norm_integral_le_of_norm_le hgi ?_).trans (le_of_eq ?_)
    · filter_upwards [hne x] with y hy
      have hc := norm_fderiv_cutKernel_sub_cutKernel_mul_le (hδ j) (hδle i j hij) hK hK0 hK1 hCη0 hCη
        (α := α) hy
      calc ‖B' (fderiv ℝ φ (x - y)) (ρ y - ρ x)‖
          ≤ ‖B‖ * ‖fderiv ℝ φ (x - y)‖ * ‖ρ y - ρ x‖ := norm_precompL_apply_apply_le B _ _
        _ ≤ ‖B‖ * ‖fderiv ℝ φ (x - y)‖ * (L' * euclideanNorm (x - y) ^ α) :=
            mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hρ' x y) (by positivity)
        _ = ‖B‖ * L' * (‖fderiv ℝ φ (x - y)‖ * euclideanNorm (x - y) ^ α) := by ring
        _ ≤ ‖B‖ * L' * S.indicator (fun z => A * euclideanNorm z ^ s) (x - y) :=
            mul_le_mul_of_nonneg_left (by rw [hdφ]; exact hc)
              (mul_nonneg (norm_nonneg B) (le_max_right _ _))
    · rw [integral_const_mul, integral_sub_left_eq_self
        (S.indicator fun z => A * euclideanNorm z ^ s) volume x, integral_indicator hS,
        integral_const_mul]
  have hcs : ∀ x, CauchySeq fun j => fj j x := fun x =>
    cauchySeq_of_le_tendsto_0 (fun N => 2 * bnd N) (fun m k N hm hk => by
      rw [dist_eq_norm]
      calc ‖fj m x - fj k x‖ ≤ ‖fj m x - fj N x‖ + ‖fj k x - fj N x‖ := by
            rw [norm_sub_rev (fj k x)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ bnd N + bnd N := add_le_add (key N m hm x) (key N k hk x)
        _ = 2 * bnd N := by ring) (by simpa using hbnd.const_mul 2)
  set g' := fun x => limUnder atTop fun j => fj j x
  have hg' : ∀ x, Tendsto (fun j => fj j x) atTop (𝓝 (g' x)) := fun x => (hcs x).tendsto_limUnder
  have hU : TendstoUniformly fj g' atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hbnd.eventually (gt_mem_nhds hε)] with j hj x
    refine lt_of_le_of_lt (le_of_tendsto ((hg' x).dist tendsto_const_nhds) ?_) hj
    filter_upwards [eventually_ge_atTop j] with i hi
    rw [dist_eq_norm]
    exact key j i hi x
  have hw : ∀ x, HasFDerivAt w (g' x) x := hasFDerivAt_of_tendstoUniformly hU hd hconv
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hw x).differentiableAt, ?_⟩
  rw [show fderiv ℝ w = g' from funext fun x => (hw x).fderiv]
  exact hU.continuous (Frequently.of_forall hfjc)

/-- **A kernel whose `j`-th derivative has degree `−n`, against a Hölder density with compact
support**, gives a `C^{j+1}` function, `n ≥ 1`: the first `j` derivatives fall on the kernel
(`contDiff_kernelConvolution`), the last one by `contDiff_one_kernelConvolution_of_holder`. -/
theorem contDiff_succ_kernelConvolution_of_holder [CompleteSpace H] (hn : 1 ≤ n) (j : ℕ)
    {B : F →L[ℝ] G →L[ℝ] H} {K : EuclideanPoint (n + 1) → F} (hK : ContDiffOn ℝ ∞ K {0}ᶜ)
    (hKi : ∀ i ≤ j, LocallyIntegrable (fun z => ‖iteratedFDeriv ℝ i K z‖)) {C : ℝ}
    (hK0 : ∀ z, z ≠ 0 → ‖iteratedFDeriv ℝ j K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ)))
    (hK1 : ∀ z, z ≠ 0 → ‖iteratedFDeriv ℝ (j + 1) K z‖ ≤ C * euclideanNorm z ^ (-(n : ℝ) - 1))
    {ρ : EuclideanPoint (n + 1) → G} (hρc : HasCompactSupport ρ) {α L : ℝ} (hα : 0 < α)
    (hρ : ∀ x y, ‖ρ x - ρ y‖ ≤ L * euclideanNorm (x - y) ^ α) :
    ContDiff ℝ (j + 1 : ℕ) (ClassicalAnalysis.kernelConvolution volume B K ρ) := by
  have hρcont : Continuous ρ := continuous_of_holder hα hρ
  obtain ⟨Mρ, hMρ⟩ := hρcont.bounded_above_of_compact_support hρc
  have hdim : 1 < Module.finrank ℝ (EuclideanPoint (n + 1)) := by simp; omega
  induction j generalizing F H with
  | zero =>
    refine contDiff_one_kernelConvolution_of_holder hn hK (C := C) (fun z hz => ?_) (fun z hz => ?_)
      hρc hα hρ
    · simpa using hK0 z hz
    · have h := hK1 z hz
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h
      exact h
  | succ j ih =>
    have hK0' : LocallyIntegrable K :=
      ClassicalAnalysis.locallyIntegrable_of_continuousOn_compl_zero hK.continuousOn
        (by simpa using hKi 0 (Nat.zero_le _))
    have hDc : ContinuousOn (fderiv ℝ K) {0}ᶜ :=
      hK.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
    have hDK : LocallyIntegrable (fderiv ℝ K) :=
      ClassicalAnalysis.locallyIntegrable_of_continuousOn_compl_zero hDc
        (by simpa [norm_iteratedFDeriv_fderiv] using hKi 1 (by omega))
    have hd : ∀ x, HasFDerivAt (ClassicalAnalysis.kernelConvolution volume B K ρ)
        (ClassicalAnalysis.kernelConvolution volume (B.precompL (EuclideanPoint (n + 1)))
          (fderiv ℝ K) ρ x) x := fun x =>
      ClassicalAnalysis.hasFDerivAt_kernelConvolution hdim (hK.of_le (by simp)) hK0' hDK
        hρcont.aestronglyMeasurable (Eventually.of_forall hMρ) hρc x
    rw [show ((j + 1 + 1 : ℕ) : WithTop ℕ∞) = ((j + 1 : ℕ) : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (ClassicalAnalysis.kernelConvolution volume B K ρ) =
      ClassicalAnalysis.kernelConvolution volume (B.precompL (EuclideanPoint (n + 1)))
        (fderiv ℝ K) ρ from funext fun x => (hd x).fderiv]
    refine ih (B := B.precompL (EuclideanPoint (n + 1))) (K := fderiv ℝ K)
      (hK.fderiv_of_isOpen isOpen_compl_singleton (by simp)) (fun i hi => ?_)
      (fun z hz => ?_) (fun z hz => ?_)
    · simpa [norm_iteratedFDeriv_fderiv] using hKi (i + 1) (by omega)
    · rw [norm_iteratedFDeriv_fderiv]; exact hK0 z hz
    · rw [norm_iteratedFDeriv_fderiv]; exact hK1 z hz

end Holder

/-- **[BP82, Property 4]** for a globally Hölder density: for `ρ` with compact support and
`|ρ(x) − ρ(y)| ≤ L |x − y|^α`, `α > 0`, `n ≥ 1`, the Newtonian potential `Φ` of `D^{k+1}` is of
class `C^{k+1}`: `Dᵏg_{k+1}` has degree `−n`. -/
theorem contDiff_ckNewtonianPotential_of_holder (hn : 1 ≤ n) (k : ℕ)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hρc : HasCompactSupport ρ)
    {α L : ℝ} (hα : 0 < α)
    (hρ : ∀ x y, ‖𝔈 n (ρ x) - 𝔈 n (ρ y)‖ ≤ L * euclideanNorm (x - y) ^ α) :
    ContDiff ℝ (k + 1 : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) := by
  obtain ⟨B₀, hB₀, hB₀'⟩ := exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le (n := n) k k
  obtain ⟨B₁, hB₁, hB₁'⟩ := exists_norm_iteratedFDeriv_ckPolyFundamentalSolution_le (n := n) k (k + 1)
  rw [coords_ckNewtonianPotential_eq_kernelConvolution]
  refine contDiff_succ_kernelConvolution_of_holder hn k (contDiffOn_ckPolyFundamentalSolution k)
    (fun i hi => locallyIntegrable_norm_iteratedFDeriv_ckPolyFundamentalSolution hi) (C := max B₀ B₁)
    (fun z hz => ?_) (fun z hz => ?_) (hρc.comp_left (map_zero _)) hα hρ
  · have h := hB₀' z hz
    rw [show (k : ℝ) - n - k = -(n : ℝ) by ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (euclideanNorm_nonneg _) _))
  · have h := hB₁' z hz
    rw [show (k : ℝ) - n - ((k + 1 : ℕ) : ℝ) = -(n : ℝ) - 1 by push_cast; ring] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (euclideanNorm_nonneg _) _))

/-- **A Lipschitz cutoff times a function Hölder on `S` and vanishing off `S`** is Hölder on the
whole space, for `α ≤ 1`. -/
theorem exists_holder_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set (EuclideanPoint (n + 1))} {N : EuclideanPoint (n + 1) → E} (hN0 : ∀ y ∉ S, N y = 0)
    {M : ℝ} (hM : ∀ y, ‖N y‖ ≤ M) {α C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hN : ∀ x ∈ S, ∀ y ∈ S, ‖N x - N y‖ ≤ C * euclideanNorm (x - y) ^ α)
    {χ : EuclideanPoint (n + 1) → ℝ} (hχS : ∀ y ∉ S, χ y = 0) (hχ1 : ∀ y, |χ y| ≤ 1) {Lχ : ℝ}
    (hχL : ∀ x y, |χ x - χ y| ≤ Lχ * euclideanNorm (x - y)) :
    ∃ L, ∀ x y, ‖χ x • N x - χ y • N y‖ ≤ L * euclideanNorm (x - y) ^ α := by
  set M' := max M 0
  set Lχ' := max Lχ 0
  set C' := max C 0
  have hM' : ∀ y, ‖N y‖ ≤ M' := fun y => (hM y).trans (le_max_left _ _)
  have hM'0 : 0 ≤ M' := le_max_right _ _
  have hχL' : ∀ x y, |χ x - χ y| ≤ Lχ' * euclideanNorm (x - y) := fun x y =>
    (hχL x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (euclideanNorm_nonneg _))
  refine ⟨C' + Lχ' * M' + 2 * M', fun x y => ?_⟩
  set e := euclideanNorm (x - y)
  have he0 : 0 ≤ e := euclideanNorm_nonneg _
  have heα : 0 ≤ e ^ α := Real.rpow_nonneg he0 _
  have hs : ∀ z, ‖χ z • N z‖ ≤ M' := fun z => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hχ1 z) (hM' z) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hC' : 0 ≤ C' := le_max_right _ _
  have hLχ' : 0 ≤ Lχ' := le_max_right _ _
  by_cases h1 : 1 ≤ e
  · have h1α : 1 ≤ e ^ α := Real.one_le_rpow h1 hα.le
    calc ‖χ x • N x - χ y • N y‖ ≤ M' + M' := (norm_sub_le _ _).trans (add_le_add (hs x) (hs y))
      _ ≤ 2 * M' * e ^ α := by nlinarith
      _ ≤ (C' + Lχ' * M' + 2 * M') * e ^ α :=
          mul_le_mul_of_nonneg_right (by nlinarith) heα
  · have hee : e ≤ e ^ α := Real.self_le_rpow_of_le_one he0 (not_le.1 h1).le hα1
    have key : ‖χ x • N x - χ y • N y‖ ≤ C' * e ^ α + Lχ' * M' * e := by
      have hd : ∀ u v, χ v = 0 → N v = 0 → ‖χ u • N u - χ v • N v‖ ≤ Lχ' * M' * euclideanNorm (u - v) :=
        fun u v hχv hNv => by
          rw [hNv, smul_zero, sub_zero, norm_smul, Real.norm_eq_abs,
            show χ u = χ u - χ v by rw [hχv, sub_zero]]
          calc |χ u - χ v| * ‖N u‖ ≤ (Lχ' * euclideanNorm (u - v)) * M' :=
                mul_le_mul (hχL' u v) (hM' u) (norm_nonneg _)
                  (mul_nonneg hLχ' (euclideanNorm_nonneg _))
            _ = _ := by ring
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · have he : χ x • N x - χ y • N y = χ x • (N x - N y) + (χ x - χ y) • N y := by
          rw [smul_sub, sub_smul]; abel
        rw [he]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)).trans ((hN x hx y hy).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) heα))
        · rw [norm_smul, Real.norm_eq_abs]
          calc |χ x - χ y| * ‖N y‖ ≤ (Lχ' * e) * M' :=
                mul_le_mul (hχL' x y) (hM' y) (norm_nonneg _) (mul_nonneg hLχ' he0)
            _ = _ := by ring
      · exact (hd x y (hχS y hy) (hN0 y hy)).trans (le_add_of_nonneg_left (mul_nonneg hC' heα))
      · rw [norm_sub_rev]
        refine (hd y x (hχS x hx) (hN0 x hx)).trans ?_
        rw [show euclideanNorm (y - x) = e from euclideanNorm_sub_comm y x]
        exact le_add_of_nonneg_left (mul_nonneg hC' heα)
      · simp only [hN0 x hx, hN0 y hy, smul_zero, sub_zero, norm_zero]
        exact add_nonneg (mul_nonneg hC' heα) (mul_nonneg (mul_nonneg hLχ' hM'0) he0)
    calc _ ≤ C' * e ^ α + Lχ' * M' * e := key
      _ ≤ C' * e ^ α + Lχ' * M' * e ^ α :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hee (mul_nonneg hLχ' hM'0))
      _ ≤ (C' + Lχ' * M' + 2 * M') * e ^ α := by nlinarith

/-- **[BP82, Property 4], p. 236**: for `ρ` α-Hölder on a compact `S`, `0 < α ≤ 1`, and vanishing
off `S`, `n ≥ 1`, the Newtonian potential `Φ_S` of `D^{k+1}` is of class `C^{k+1}` in `S̊` and
`D^{k+1}Φ_S = ρ` there. -/
theorem contDiffOn_and_ckPointDirac_iterate_ckNewtonianPotential_of_holder (hn : 1 ≤ n) (k : ℕ)
    {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hρS : ∀ y ∉ S, ρ y = 0)
    {α C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hρ : ∀ x ∈ S, ∀ y ∈ S, ‖𝔈 n (ρ x) - 𝔈 n (ρ y)‖ ≤ C * euclideanNorm (x - y) ^ α) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) (interior S) ∧
      EqOn (ckPointDirac^[k + 1] (ckNewtonianPotential k ρ)) ρ (interior S) := by
  have hρcS : ContinuousOn (fun y => 𝔈 n (ρ y)) S := fun x hx => by
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    have hc : Continuous fun y => C * euclideanNorm (y - x) ^ α :=
      continuous_const.mul ((continuous_euclideanNorm.comp
        (continuous_id.sub continuous_const)).rpow_const fun _ => Or.inr hα.le)
    have h0 : C * euclideanNorm (x - x) ^ α = 0 := by
      simp [euclideanNorm, euclideanNormSq, Real.zero_rpow hα.ne']
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun y hy => hρ y hy x hx)
      ((h0 ▸ hc.tendsto x).mono_left nhdsWithin_le_nhds)
  have hρc : HasCompactSupport ρ := HasCompactSupport.intro hS hρS
  have hρi : Integrable (fun y => 𝔈 n (ρ y)) := by
    refine ((integrable_indicator_iff hS.measurableSet).2 (hρcS.integrableOn_compact hS)).congr
      (.of_forall fun y => ?_)
    by_cases hy : y ∈ S <;> simp [hy, hρS]
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hρcS
  have hM' : ∀ y, ‖𝔈 n (ρ y)‖ ≤ max M 0 := fun y => by
    by_cases hy : y ∈ S
    · exact (hM y hy).trans (le_max_left _ _)
    · simp [hρS y hy]
  have hsmooth : ContDiffOn ℝ (k + 1 : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k ρ x))
      (interior S) := by
    refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ => ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x₀ hx₀
    let χ : ContDiffBump x₀ := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
    have hχS : tsupport χ ⊆ interior S := by
      rw [χ.tsupport_eq]
      exact (closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hball
    set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun y => (χ y : ℝ) • ρ y
      with hgdef
    set h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun y => ρ y - g y
      with hhdef
    obtain ⟨Lχ, hLχ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport
      (χ.contDiff (n := 1)) one_ne_zero
    obtain ⟨Lg, hLg⟩ := exists_holder_smul (N := fun y => 𝔈 n (ρ y)) (fun y hy => by simp [hρS y hy])
      hM' hα hα1 hρ (χ := fun y => χ y)
      (fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (interior_subset (hχS h)))
      (fun y => by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one) (Lχ := Lχ) fun x y => by
        rw [← Real.dist_eq]
        exact (hLχ.dist_le_mul x y).trans (mul_le_mul_of_nonneg_left
          (by rw [dist_eq_norm]; exact norm_le_euclideanNorm _) Lχ.coe_nonneg)
    have hgH : ∀ x y, ‖𝔈 n (g x) - 𝔈 n (g y)‖ ≤ Lg * euclideanNorm (x - y) ^ α := fun x y => by
      simpa only [g, map_smul] using hLg x y
    have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
    have hgcont : Continuous (fun y => 𝔈 n (g y)) := continuous_of_holder hα hgH
    have hgi : Integrable (fun y => 𝔈 n (g y)) :=
      hgcont.integrable_of_hasCompactSupport (hgc.comp_left (map_zero _))
    have hhi : Integrable (fun y => 𝔈 n (h y)) :=
      (hρi.sub hgi).congr (.of_forall fun y => by simp [h])
    have hhc : HasCompactSupport h := HasCompactSupport.intro hS fun y hy => by
      simp [h, g, hρS y hy]
    have hzero : ∀ z ∈ ball x₀ (ε / 3), h z = 0 := fun z hz => by
      simp [h, g, χ.one_of_mem_closedBall (ball_subset_closedBall hz)]
    have hhU : ball x₀ (ε / 3) ⊆ (tsupport h)ᶜ := fun y hy hyt => by
      obtain ⟨z, hzb, hzs⟩ := mem_closure_iff.1 hyt (ball x₀ (ε / 3)) isOpen_ball hy
      exact hzs (hzero z hzb)
    refine ⟨ball x₀ (ε / 3), isOpen_ball, mem_ball_self (by positivity), ?_⟩
    have hdecomp : ∀ y ∈ interior S ∩ ball x₀ (ε / 3),
        𝔈 n (ckNewtonianPotential k ρ y) =
          𝔈 n (ckNewtonianPotential k g y) + 𝔈 n (ckNewtonianPotential k h y) := fun y hy => by
      have e : ρ = fun z => g z + h z := funext fun z => by simp [h]
      rw [e]
      exact coords_ckNewtonianPotential_add k
        (integrable_ckNewtonianPotential_integrand_of_continuous k hgcont hgc y)
        (integrable_ckKernelPotential_integrand (contDiffOn_ckPolyFundamentalSolution k).continuousOn
          hhi hhc (hhU hy.2))
    have hΦg : ContDiffOn ℝ (k + 1 : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k g x))
        (interior S ∩ ball x₀ (ε / 3)) :=
      (contDiff_ckNewtonianPotential_of_holder hn k hgc hα hgH).contDiffOn
    have hΦh : ContDiffOn ℝ (k + 1 : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k h x))
        (interior S ∩ ball x₀ (ε / 3)) :=
      ((contDiffOn_ckNewtonianPotential k hhi hhc).mono
        fun y hy => hhU (Set.mem_of_mem_inter_right hy)).of_le
        (by exact_mod_cast le_top)
    exact (hΦg.add hΦh).congr hdecomp
  exact ⟨hsmooth, eqOn_ckPointDirac_iterate_of_isCKWeakSolution k isOpen_interior hsmooth
    (hρcS.mono interior_subset) fun ψ h1 h2 _ =>
      isCKWeakSolution_ckNewtonianPotential k hρi hρc ψ h1 h2 (subset_univ _)⟩

end CliffordAnalysis
