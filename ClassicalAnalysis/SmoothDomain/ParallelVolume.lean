/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SmoothDomain.ParallelDomain

/-!
# Volume integrals over a collar band by traces on parallel surfaces

For a `SmoothDomain m` with surface measure `σ` and the parallel maps `Φ_s = id − s N`
(`ClassicalAnalysis/SmoothDomain/ParallelDomain.lean`):

* **the inverse parallel maps** `Φ_s⁻¹` (`parallelInv`), jointly Lipschitz in `(s, x)` for
  `|s| Lip(N) ≤ ½` (`norm_parallelInv_sub_le`, `continuousOn_parallelInv`), with
  `ρ_s = ρ ∘ Φ_s⁻¹` (`parallelDomain_ρ_eq`);
* **a band estimate** (`exists_setIntegral_le_parallel`): for `0 ≤ a < b ≤ s₁` and a measurable
  `R` inside the band `Ω_a ∖ closure Ω_b = {ρ_a < 0 < ρ_b}`, a continuous `g ≥ 0` satisfies
  `∫_R g ≤ C (b − a) B` as soon as `∫ g(ζ − s ν(ζ)) dσ(ζ) ≤ B` for every `s ∈ [a, b]`, with `C`
  independent of `a, b, R, g`. This is the inequality half of the coarea formula for the
  parallel surfaces, proved without charts: by Fubini and the change of variables `x = Φ_s y`,
  `∫ g K_ε = ∫ G w_ε` with the slab weight `w_ε` of `σ` and `G(y) = ∫_a^b g(Φ_s y) ds`, so the
  right side tends to `∫ G dσ ≤ (b − a) B`; on the left `K_ε(x) = ∫_a^b w_ε(Φ_s⁻¹ x)/|det DΦ_s| ds`
  is bounded below on the band, since `s ↦ ρ(Φ_s⁻¹ x)` is Lipschitz and crosses `0`
  (`exists_Icc_subset_of_lipschitz_cross`), and Fatou's lemma concludes;
* **the parallel surfaces separate the band** (`exists_parallelDomain_sign`): for `ζ ∈ ∂Ω` and
  `|s − c|` small, `Φ_c ζ ∈ Ω_s` for `s < c` and `Φ_c ζ ∉ closure Ω_s` for `s > c`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology InnerProductSpace MeasureTheory
open scoped ContDiff NNReal ENNReal

namespace ClassicalAnalysis

/-! ## A crossing lemma on the line -/

/-- **A Lipschitz function crossing `0` spends time in every window**: if `r` is `M`-Lipschitz on
`[a, b]` with `r(a) < −ε(|θ| + w)` and `r(b) > ε(|θ| + w)`, an interval of length `2wε/M` inside
`[a, b]` is mapped by `r/ε` into `[θ − w, θ + w]`. -/
theorem exists_Icc_subset_of_lipschitz_cross {r : ℝ → ℝ} {a b M θ w ε : ℝ} (hab : a ≤ b)
    (hM : 0 < M) (hr : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, |r s - r s'| ≤ M * |s - s'|)
    (hε : 0 < ε) (hw : 0 < w) (ha : ε * (|θ| + w) < -r a) (hb : ε * (|θ| + w) < r b) :
    ∃ c, Icc (c - w * ε / M) (c + w * ε / M) ⊆ Icc a b ∧
      ∀ s ∈ Icc (c - w * ε / M) (c + w * ε / M), |r s / ε - θ| ≤ w := by
  have hcont : ContinuousOn r (Icc a b) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := M.toNNReal) fun s hs s' hs' => ?_).continuousOn
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hM.le]
    exact hr s hs s' hs'
  have hθ : |θ| * ε ≤ |θ| * ε := le_rfl
  have hθ1 : -(|θ| * ε) ≤ θ * ε := by nlinarith [neg_abs_le θ]
  have hθ2 : θ * ε ≤ |θ| * ε := by nlinarith [le_abs_self θ]
  have hmem : θ * ε ∈ Icc (r a) (r b) := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨c, hc, hrc⟩ := intermediate_value_Icc hab hcont hmem
  have hca := hr c hc a (left_mem_Icc.2 hab)
  have hcb := hr b (right_mem_Icc.2 hab) c hc
  rw [abs_of_nonneg (sub_nonneg.2 hc.1)] at hca
  rw [abs_of_nonneg (sub_nonneg.2 hc.2)] at hcb
  have hh : w * ε / M * M = w * ε := by field_simp
  have hsub : Icc (c - w * ε / M) (c + w * ε / M) ⊆ Icc a b := by
    intro s hs
    have h1 : w * ε < M * (c - a) := by
      have := le_abs_self (r c - r a)
      rw [hrc] at this hca
      nlinarith
    have h2 : w * ε < M * (b - c) := by
      have := le_abs_self (r b - r c)
      rw [hrc] at this hcb
      nlinarith
    constructor
    · have : w * ε / M < c - a := by rw [div_lt_iff₀ hM]; linarith
      linarith [hs.1]
    · have : w * ε / M < b - c := by rw [div_lt_iff₀ hM]; linarith
      linarith [hs.2]
  refine ⟨c, hsub, fun s hs => ?_⟩
  have h1 := hr s (hsub hs) c hc
  rw [hrc] at h1
  have h2 : |s - c| ≤ w * ε / M := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h3 : |r s - θ * ε| ≤ w * ε := by
    calc |r s - θ * ε| ≤ M * |s - c| := h1
      _ ≤ M * (w * ε / M) := by gcongr
      _ = w * ε := by field_simp
  rw [show r s / ε - θ = (r s - θ * ε) / ε by field_simp, abs_div, abs_of_pos hε,
    div_le_iff₀ hε]
  exact h3

namespace SmoothDomain

variable {m : ℕ} (D : SmoothDomain m)

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The inverse parallel maps -/

open Classical in
/-- **The inverse parallel map** `Φ_s⁻¹` for `|s| Lip(N) < 1` (the identity otherwise). -/
def parallelInv (s : ℝ) (x : E) : E :=
  if hs : |s| * D.collarLip < 1 then (D.parallelDiffeo hs).toHomeomorph.symm x else x

/-- `Φ_s(Φ_s⁻¹ x) = x`. -/
theorem parallelMap_parallelInv {s : ℝ} (hs : |s| * D.collarLip < 1) (x : E) :
    D.parallelMap s (D.parallelInv s x) = x := by
  simp only [parallelInv, hs, ↓reduceDIte]
  rw [← D.parallelDiffeo_apply hs, Homeomorph.apply_symm_apply]

/-- `Φ_s⁻¹(Φ_s y) = y`. -/
theorem parallelInv_parallelMap {s : ℝ} (hs : |s| * D.collarLip < 1) (y : E) :
    D.parallelInv s (D.parallelMap s y) = y := by
  simp only [parallelInv, hs, ↓reduceDIte]
  rw [← D.parallelDiffeo_apply hs, Homeomorph.symm_apply_apply]

/-- `ρ_s = ρ ∘ Φ_s⁻¹`. -/
theorem parallelDomain_ρ_eq {s : ℝ} (hs : |s| * D.collarLip < 1) (x : E) :
    (D.parallelDomain s).ρ x = D.ρ (D.parallelInv s x) := by
  simp only [D.parallelDomain_ρ hs, parallelInv, hs, ↓reduceDIte]

/-- **The inverse parallel maps are jointly Lipschitz**: for `|s|, |s'| ≤ 1/(2 Lip(N))`,
`‖Φ_s⁻¹ x − Φ_{s'}⁻¹ x'‖ ≤ 2 (‖x − x'‖ + |s − s'|)`. -/
theorem norm_parallelInv_sub_le {s s' : ℝ} (hs : |s| * D.collarLip ≤ 1 / 2)
    (hs' : |s'| * D.collarLip ≤ 1 / 2) (x x' : E) :
    ‖D.parallelInv s x - D.parallelInv s' x'‖ ≤ 2 * (‖x - x'‖ + |s - s'|) := by
  set z := D.parallelInv s x
  set z' := D.parallelInv s' x'
  have hz : z - s • D.collarField z = x := D.parallelMap_parallelInv (by linarith) x
  have hz' : z' - s' • D.collarField z' = x' := D.parallelMap_parallelInv (by linarith) x'
  have heq : z - z' = (x - x') + (s - s') • D.collarField z +
      s' • (D.collarField z - D.collarField z') := by
    rw [← hz, ← hz']; simp only [sub_smul, smul_sub]; abel
  have hN : ‖D.collarField z - D.collarField z'‖ ≤ D.collarLip * ‖z - z'‖ := by
    have := D.lipschitzWith_collarField.dist_le_mul z z'
    simpa [dist_eq_norm] using this
  have h1 : ‖z - z'‖ ≤ ‖x - x'‖ + |s - s'| + |s'| * D.collarLip * ‖z - z'‖ := by
    conv_lhs => rw [heq]
    refine (norm_add_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (D.norm_collarField_le z)
    · rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left hN (abs_nonneg _)
  nlinarith [norm_nonneg (z - z'), norm_nonneg (x - x'), abs_nonneg (s - s')]

/-- The inverse parallel maps are jointly continuous for `|s| Lip(N) ≤ ½`. -/
theorem continuousOn_parallelInv :
    ContinuousOn (fun p : ℝ × E => D.parallelInv p.1 p.2) {p | |p.1| * D.collarLip ≤ 1 / 2} := by
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  refine ⟨ε / 4, by positivity, fun p' hp' hd => ?_⟩
  rw [dist_eq_norm]
  have h := D.norm_parallelInv_sub_le hp' hp p'.2 p.2
  have h1 : ‖p'.2 - p.2‖ ≤ dist p' p := by
    rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
  have h2 : |p'.1 - p.1| ≤ dist p' p := by
    rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_left _ _
  linarith

/-- The derivative `1 − s DN(z)` of the parallel map has non-zero determinant for
`|s| Lip(N) < 1`. -/
theorem det_parallel_ne_zero {s : ℝ} (hs : |s| * D.collarLip < 1) (z : E) :
    (ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField z).det ≠ 0 := by
  rw [← D.coe_parallelDeriv hs z]
  exact (LinearEquiv.isUnit_det' (D.parallelDeriv hs z).toLinearEquiv).ne_zero

/-- The determinants `det(1 − s DN(z))` are bounded uniformly for `|s| Lip(N) ≤ 1`. -/
theorem exists_abs_det_parallel_le : ∃ M, 0 < M ∧ ∀ s : ℝ, |s| * D.collarLip ≤ 1 → ∀ z : E,
    |(ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField z).det| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (ContinuousLinearMap.id ℝ E)
    1).exists_bound_of_continuousOn
    (ContinuousLinearMap.continuous_det.continuousOn :
      ContinuousOn (fun f : E →L[ℝ] E => f.det) _)
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun s hs z => ?_⟩
  refine (Real.norm_eq_abs _ ▸ hM _ ?_).trans (le_max_left _ _)
  rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact (D.norm_smul_fderiv_collarField_le s z).trans hs

/-! ## The parallel surfaces separate the band -/

/-- **The parallel surfaces separate the band**: there are `s₂ > 0` (with `s₂ Lip(N) ≤ ¼`) and
`d₀ > 0` such that for `ζ ∈ ∂Ω`, `0 ≤ c, s ≤ s₂` and `0 < |s − c| ≤ d₀`, the point `Φ_c ζ` lies in
`Ω_s` if `s < c` and outside `closure Ω_s` if `s > c`: `ρ_s(Φ_c ζ)` has the sign of `s − c`. -/
theorem exists_parallelDomain_sign : ∃ s₂ : ℝ, 0 < s₂ ∧ s₂ * D.collarLip ≤ 1 / 4 ∧
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ ζ ∈ D.boundary, ∀ c s : ℝ, 0 ≤ c → c ≤ s₂ → 0 ≤ s → s ≤ s₂ →
      |s - c| ≤ d₀ → (s < c → (D.parallelDomain s).ρ (D.parallelMap c ζ) < 0) ∧
        (c < s → 0 < (D.parallelDomain s).ρ (D.parallelMap c ζ)) := by
  obtain ⟨R, hR, hRsub, L, hL, -, hTay⟩ := D.exists_taylor_bound
  obtain ⟨c₀, hc₀, hcol⟩ := D.exists_le_norm_gradient_of_collar
  have hL0 : (0 : ℝ) ≤ D.collarLip := D.collarLip.2
  set s₂ : ℝ := 1 / (4 * ((D.collarLip : ℝ) + 1))
  have hs₂ : 0 < s₂ := by positivity
  have hs₂L : s₂ * D.collarLip ≤ 1 / 4 := by
    calc s₂ * D.collarLip ≤ s₂ * (D.collarLip + 1) := by gcongr; linarith
      _ = 1 / 4 := by simp only [s₂]; field_simp
  refine ⟨s₂, hs₂, hs₂L, min (1 / 2) (c₀ / (16 * L)), by positivity,
    fun ζ hζ c s hc hcs hs hss hd => ?_⟩
  have hsL4 : s * D.collarLip ≤ 1 / 4 := le_trans (by gcongr) hs₂L
  have hsL : |s| * D.collarLip < 1 := by rw [abs_of_nonneg hs]; linarith
  set z := D.parallelInv s (D.parallelMap c ζ)
  have hz : z - s • D.collarField z = ζ - c • D.collarField ζ := D.parallelMap_parallelInv hsL _
  have hNζ : D.collarField ζ = D.normal ζ := by
    have := D.parallelMap_of_mem_boundary hζ 1
    simpa [parallelMap] using this
  set d := s - c
  have heq : z - ζ = d • D.collarField ζ + s • (D.collarField z - D.collarField ζ) := by
    simp only [d]
    linear_combination (norm := module) hz
  have hN : ‖D.collarField z - D.collarField ζ‖ ≤ D.collarLip * ‖z - ζ‖ := by
    simpa [dist_eq_norm] using D.lipschitzWith_collarField.dist_le_mul z ζ
  have hzζ : ‖z - ζ‖ ≤ 2 * |d| := by
    have h1 : ‖z - ζ‖ ≤ |d| + s * D.collarLip * ‖z - ζ‖ := by
      conv_lhs => rw [heq]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (D.norm_collarField_le ζ)
      · rw [norm_smul, Real.norm_of_nonneg hs, mul_assoc]
        exact mul_le_mul_of_nonneg_left hN hs
    nlinarith [norm_nonneg (z - ζ), abs_nonneg d]
  set G := gradient D.ρ ζ
  have hρζ : D.ρ ζ = 0 := hζ
  have hG : c₀ ≤ ‖G‖ := hcol ζ (by rw [hρζ, abs_zero]; exact D.collarRadius_pos.le)
  have hνG : ⟪G, D.normal ζ⟫_ℝ = ‖G‖ := by rw [real_inner_comm]; exact D.inner_normal_gradient ζ
  have hinner : ⟪G, z - ζ⟫_ℝ = d * ‖G‖ + s * ⟪G, D.collarField z - D.collarField ζ⟫_ℝ := by
    rw [heq, inner_add_right, real_inner_smul_right, real_inner_smul_right, hNζ, hνG]
  have hsec : |s * ⟪G, D.collarField z - D.collarField ζ⟫_ℝ| ≤ ‖G‖ * |d| / 2 := by
    rw [abs_mul, abs_of_nonneg hs]
    calc s * |⟪G, D.collarField z - D.collarField ζ⟫_ℝ|
        ≤ s * (‖G‖ * (D.collarLip * ‖z - ζ‖)) := by
          gcongr; exact (abs_real_inner_le_norm _ _).trans (by gcongr)
      _ = (s * D.collarLip) * ‖G‖ * ‖z - ζ‖ := by ring
      _ ≤ (1 / 4) * ‖G‖ * (2 * |d|) := by gcongr
      _ = ‖G‖ * |d| / 2 := by ring
  have hζR : ζ ∈ closedBall (0 : E) (R + 1) := by
    have := hRsub (show D.ρ ζ ≤ 1 by rw [hρζ]; norm_num)
    rw [mem_ball, dist_zero_right] at this
    rw [mem_closedBall, dist_zero_right]; linarith
  have hd1 : |d| ≤ 1 / 2 := hd.trans (min_le_left _ _)
  have hd2 : |d| ≤ c₀ / (16 * L) := hd.trans (min_le_right _ _)
  have hzR : z ∈ closedBall (0 : E) (R + 1) := by
    have := hRsub (show D.ρ ζ ≤ 1 by rw [hρζ]; norm_num)
    rw [mem_ball, dist_zero_right] at this
    rw [mem_closedBall, dist_zero_right]
    calc ‖z‖ = ‖ζ + (z - ζ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖ζ‖ + ‖z - ζ‖ := norm_add_le _ _
      _ ≤ R + 1 := by linarith
  have hT := abs_le.1 (hTay ζ hζR z hzR)
  rw [hρζ, sub_zero] at hT
  have hsq : L * ‖z - ζ‖ ^ 2 ≤ c₀ * |d| / 4 := by
    have h1 : ‖z - ζ‖ ^ 2 ≤ 4 * |d| ^ 2 := by nlinarith [norm_nonneg (z - ζ)]
    have h2 : L * |d| ≤ c₀ / 16 := by
      rw [le_div_iff₀ (by positivity)] at hd2; linarith
    nlinarith [abs_nonneg d]
  have hρz : (D.parallelDomain s).ρ (D.parallelMap c ζ) = D.ρ z := D.parallelDomain_ρ_eq hsL _
  rw [hρz]
  obtain ⟨hs1, hs2⟩ := abs_le.1 hsec
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · have hdn : d < 0 := by simp only [d]; linarith
    rw [abs_of_neg hdn] at hs1 hs2 hsq
    nlinarith
  · have hdp : 0 < d := by simp only [d]; linarith
    rw [abs_of_pos hdp] at hs1 hs2 hsq
    nlinarith

/-! ## The band estimate -/

/-- A window `[θ − w, θ + w]` on which the derivative of the slab profile `−χ` is `≥ ½`. -/
theorem exists_window_deriv_neg_chi : ∃ θ w : ℝ, 0 < w ∧
    ∀ u, |u - θ| ≤ w → 1 / 2 ≤ deriv (fun t => -chi t) u := by
  obtain ⟨s₀, r, -, hr, hrs⟩ := exists_deriv_chi_lt
  refine ⟨s₀, r / 2, half_pos hr, fun u hu => ?_⟩
  have h1 : deriv chi u < -1 / 2 := hrs u (by linarith)
  rw [show (fun t => -chi t) = -chi from rfl, deriv.neg]; linarith

/-- **The transported slab kernel** `w_ε(Φ_s⁻¹ x) / |det DΦ_s(Φ_s⁻¹ x)|`, `w_ε` the slab weight
of the profile `−χ`. -/
def parallelSlabKernel (ε s : ℝ) (x : E) : ℝ :=
  D.slabWeight (fun t => -chi t) ε (D.parallelInv s x) /
    |(ContinuousLinearMap.id ℝ E - s • fderiv ℝ D.collarField (D.parallelInv s x)).det|

/-- The transported slab kernel is jointly continuous for `|s| Lip(N) ≤ ½`. -/
theorem continuousOn_parallelSlabKernel (ε : ℝ) :
    ContinuousOn (fun p : E × ℝ => D.parallelSlabKernel ε p.2 p.1)
      {p | |p.2| * D.collarLip ≤ 1 / 2} := by
  have hZ : ContinuousOn (fun p : E × ℝ => D.parallelInv p.2 p.1)
      {p | |p.2| * D.collarLip ≤ 1 / 2} :=
    D.continuousOn_parallelInv.comp continuous_swap.continuousOn fun p hp => hp
  have hdet : Continuous (fun q : ℝ × E =>
      (ContinuousLinearMap.id ℝ E - q.1 • fderiv ℝ D.collarField q.2).det) :=
    ContinuousLinearMap.continuous_det.comp (continuous_const.sub (continuous_fst.smul
      ((D.contDiff_collarField.continuous_fderiv (by simp)).comp continuous_snd)))
  refine ((D.continuous_slabWeight isSlabProfile_neg_chi ε).comp_continuousOn hZ).div
    ((hdet.comp_continuousOn (continuous_snd.continuousOn.prodMk hZ)).abs) fun p hp => ?_
  have hp' : |p.2| * D.collarLip ≤ 1 / 2 := hp
  exact abs_ne_zero.2 (D.det_parallel_ne_zero (by linarith) _)

/-- **Change of variables `x = Φ_s y`** against the transported slab kernel:
`∫ g(x) k_ε(s, x) dx = ∫ g(Φ_s y) w_ε(y) dy`. -/
theorem lintegral_mul_parallelSlabKernel {s : ℝ} (hs : |s| * D.collarLip < 1) (ε : ℝ)
    (g : E → ℝ) :
    ∫⁻ x, ENNReal.ofReal (g x * D.parallelSlabKernel ε s x) =
      ∫⁻ y, ENNReal.ofReal (g (D.parallelMap s y) * D.slabWeight (fun t => -chi t) ε y) := by
  have hinj : InjOn (D.parallelMap s) univ :=
    (D.parallelDiffeo hs).toHomeomorph.injective.injOn
  have hrange : D.parallelMap s '' univ = univ := by
    rw [image_univ]; exact (D.parallelDiffeo hs).toHomeomorph.surjective.range_eq
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure E)
    MeasurableSet.univ (fun y _ => (D.hasFDerivAt_parallelMap s y).hasFDerivWithinAt) hinj
    (fun x => ENNReal.ofReal (g x * D.parallelSlabKernel ε s x))
  rw [hrange] at h
  simp only [Measure.restrict_univ] at h
  rw [h]
  refine lintegral_congr fun y => ?_
  have hd := abs_pos.2 (D.det_parallel_ne_zero hs y)
  rw [parallelSlabKernel, D.parallelInv_parallelMap hs, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  field_simp

/-- **The band estimate**: there are `s₁ > 0` and `C ≥ 0` such that for `0 ≤ a < b ≤ s₁`, every
measurable `R` inside the band `{ρ_a < 0 < ρ_b}` between the parallel surfaces `∂Ω_a` and
`∂Ω_b`, and every continuous `g ≥ 0` whose traces satisfy `∫ g(ζ − s ν(ζ)) dσ(ζ) ≤ B` for
`s ∈ [a, b]`, `∫_R g ≤ C (b − a) B`. -/
theorem exists_setIntegral_le_parallel : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ 1 ∧
    s₁ * D.collarLip ≤ 1 / 2 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ s₁ →
      ∀ R : Set E, MeasurableSet R →
      (∀ x ∈ R, (D.parallelDomain a).ρ x < 0 ∧ 0 < (D.parallelDomain b).ρ x) →
      ∀ g : E → ℝ, Continuous g → (∀ x, 0 ≤ g x) → ∀ B : ℝ,
      (∀ s ∈ Icc a b, ∫ ζ, g (ζ - s • D.normal ζ) ∂D.surfaceMeasure ≤ B) →
      ∫ x in R, g x ≤ C * (b - a) * B := by
  obtain ⟨R₀, hR₀, hR₀sub, -⟩ := D.exists_taylor_bound
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) (R₀ + 3)).exists_bound_of_continuousOn
    (D.contDiff.continuous_fderiv (by simp)).continuousOn
  set K' := max K 1
  have hK' : 0 < K' := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨c₀, hc₀, hcol⟩ := D.exists_le_norm_gradient_of_collar
  obtain ⟨Md, hMd, hdet⟩ := D.exists_abs_det_parallel_le
  obtain ⟨θ, w, hw, hwin⟩ := exists_window_deriv_neg_chi
  have hL0 : (0 : ℝ) ≤ D.collarLip := D.collarLip.2
  set s₁ : ℝ := min 1 (1 / (2 * ((D.collarLip : ℝ) + 1)))
  have hs₁ : 0 < s₁ := by positivity
  have hs₁1 : s₁ ≤ 1 := min_le_left _ _
  have hs₁L : s₁ * D.collarLip ≤ 1 / 2 := by
    calc s₁ * D.collarLip ≤ 1 / (2 * ((D.collarLip : ℝ) + 1)) * (D.collarLip + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = 1 / 2 := by field_simp
  set Mr := 2 * K'
  have hMr : 0 < Mr := by positivity
  set cl := w * c₀ / (Mr * Md)
  have hcl : 0 < cl := by positivity
  refine ⟨s₁, hs₁, hs₁1, hs₁L, cl⁻¹, (inv_pos.2 hcl).le,
    fun a b ha hab hbs R hR hRband g hg hg0 B hB => ?_⟩
  set I := Icc a b
  set q : ℝ → ℝ := fun t => -chi t
  have hq : IsSlabProfile q (-1) 0 := isSlabProfile_neg_chi
  have hsI : ∀ s ∈ I, |s| * D.collarLip ≤ 1 / 2 := fun s hs => by
    rw [abs_of_nonneg (ha.trans hs.1)]
    exact le_trans (by gcongr; exact hs.2.trans hbs) hs₁L
  have hgΦ : Continuous (fun p : E × ℝ => g (D.parallelMap p.2 p.1)) :=
    hg.comp (continuous_fst.sub (continuous_snd.smul
      (D.contDiff_collarField.continuous.comp continuous_fst)))
  set G : E → ℝ := fun y => ∫ s in I, g (D.parallelMap s y)
  have hG : Continuous G := continuous_parametric_integral_of_continuous hgΦ isCompact_Icc
  have hG0 : ∀ y, 0 ≤ G y := fun y => setIntegral_nonneg measurableSet_Icc fun s _ => hg0 _
  have hB0 : 0 ≤ B := (integral_nonneg fun ζ => hg0 _).trans (hB a (left_mem_Icc.2 hab.le))
  -- the traces: `∫ G dσ ≤ (b − a) B`
  have hstep3 : ENNReal.ofReal (∫ ζ, G ζ ∂D.surfaceMeasure) ≤ ENNReal.ofReal ((b - a) * B) := by
    rw [ofReal_integral_eq_lintegral_ofReal (D.integrable_of_continuousOn hG.continuousOn)
      (Eventually.of_forall hG0)]
    have h1 : ∀ ζ, ENNReal.ofReal (G ζ) = ∫⁻ s in I, ENNReal.ofReal (g (D.parallelMap s ζ)) :=
      fun ζ => ofReal_integral_eq_lintegral_ofReal
        ((hgΦ.comp (Continuous.prodMk_right ζ)).integrableOn_Icc)
        (Eventually.of_forall fun _ => hg0 _)
    simp_rw [h1]
    rw [lintegral_lintegral_swap (f := fun ζ s => ENNReal.ofReal (g (D.parallelMap s ζ)))
      (ENNReal.measurable_ofReal.comp hgΦ.measurable).aemeasurable]
    refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal B) measurableSet_Icc
      fun s hs => ?_).trans ?_
    · have hi : Integrable (fun ζ => g (D.parallelMap s ζ)) D.surfaceMeasure :=
        D.integrable_of_continuousOn (hgΦ.comp (Continuous.prodMk_left s)).continuousOn
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => hg0 _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ∫ ζ, g (D.parallelMap s ζ) ∂D.surfaceMeasure
          = ∫ ζ, g (ζ - s • D.normal ζ) ∂D.surfaceMeasure :=
            integral_congr_ae (D.ae_mem_boundary.mono fun ζ hζ => by
              simp only [D.parallelMap_of_mem_boundary hζ])
        _ ≤ B := hB s hs
    · rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hB0, mul_comm]
  -- the slab functionals of `G` converge to `∫ G dσ`
  have hstep2 : Tendsto (fun ε => D.slab q ε G) (𝓝[>] 0)
      (𝓝 (∫ ζ, G ζ ∂D.surfaceMeasure)) := by
    have := D.tendsto_slab_integral hq hG
    simpa [q, chi_of_nonneg le_rfl, chi_of_le le_rfl] using this
  -- Fubini and the change of variables
  have hkm : ∀ ε, AEMeasurable (fun p : E × ℝ => ENNReal.ofReal (D.parallelSlabKernel ε p.2 p.1))
      ((volume : Measure E).prod (volume.restrict I)) := fun ε => by
    have : (volume : Measure E).prod (volume.restrict I) =
        ((volume : Measure E).prod volume).restrict (univ ×ˢ I) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [this]
    exact (ENNReal.continuous_ofReal.comp_continuousOn ((D.continuousOn_parallelSlabKernel ε).mono
      fun p (hp : p ∈ univ ×ˢ I) => hsI p.2 hp.2)).aemeasurable
      (MeasurableSet.univ.prod measurableSet_Icc)
  have hstep1 : ∀ ε, 0 < ε → ε ≤ 1 → ∫⁻ x, ENNReal.ofReal (g x) *
      ∫⁻ s in I, ENNReal.ofReal (D.parallelSlabKernel ε s x) =
        ENNReal.ofReal (D.slab q ε G) := by
    intro ε hε hε1
    have hkm' : AEMeasurable (fun p : E × ℝ =>
        ENNReal.ofReal (g p.1 * D.parallelSlabKernel ε p.2 p.1))
        ((volume : Measure E).prod (volume.restrict I)) := by
      have h1 := (hkm ε).mul (ENNReal.measurable_ofReal.comp
        (hg.measurable.comp measurable_fst)).aemeasurable
      refine h1.congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.mul_apply, Function.comp_apply]
      rw [mul_comm, ← ENNReal.ofReal_mul (hg0 _)]
    calc ∫⁻ x, ENNReal.ofReal (g x) * ∫⁻ s in I, ENNReal.ofReal (D.parallelSlabKernel ε s x)
        = ∫⁻ x, ∫⁻ s in I, ENNReal.ofReal (g x * D.parallelSlabKernel ε s x) := by
          refine lintegral_congr fun x => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun s => (ENNReal.ofReal_mul (hg0 x)).symm
      _ = ∫⁻ s in I, ∫⁻ x, ENNReal.ofReal (g x * D.parallelSlabKernel ε s x) :=
          lintegral_lintegral_swap hkm'
      _ = ∫⁻ s in I, ∫⁻ y, ENNReal.ofReal (g (D.parallelMap s y) * D.slabWeight q ε y) :=
          setLIntegral_congr_fun measurableSet_Icc fun s hs =>
            D.lintegral_mul_parallelSlabKernel (by linarith [hsI s hs]) ε g
      _ = ∫⁻ y, ∫⁻ s in I, ENNReal.ofReal (g (D.parallelMap s y) * D.slabWeight q ε y) :=
          lintegral_lintegral_swap (ENNReal.measurable_ofReal.comp
            ((hgΦ.comp continuous_swap).mul ((D.continuous_slabWeight hq ε).comp
              continuous_snd)).measurable).aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (G y * D.slabWeight q ε y) := by
          refine lintegral_congr fun y => ?_
          simp_rw [ENNReal.ofReal_mul (hg0 _)]
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (hG0 y)]
          congr 1
          exact (ofReal_integral_eq_lintegral_ofReal
            (hgΦ.comp (Continuous.prodMk_right y)).integrableOn_Icc
            (Eventually.of_forall fun _ => hg0 _)).symm
      _ = ENNReal.ofReal (D.slab q ε G) := by
          rw [slab, ofReal_integral_eq_lintegral_ofReal
            (D.integrable_mul_slabWeight hq hε (by norm_num; exact hε1) hG)
            (Eventually.of_forall fun y => mul_nonneg (hG0 y) (D.slabWeight_nonneg hq hε y))]
  -- the kernel is bounded below on the band
  have hstep4 : ∀ x ∈ R, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal cl ≤ ∫⁻ s in I, ENNReal.ofReal (D.parallelSlabKernel ε s x) := by
    intro x hx
    obtain ⟨hxa, hxb⟩ := hRband x hx
    have haI : a ∈ I := left_mem_Icc.2 hab.le
    have hbI : b ∈ I := right_mem_Icc.2 hab.le
    set r : ℝ → ℝ := fun s => D.ρ (D.parallelInv s x)
    have hra : r a < 0 := by
      show D.ρ (D.parallelInv a x) < 0
      rw [← D.parallelDomain_ρ_eq (by linarith [hsI a haI])]; exact hxa
    have hrb : 0 < r b := by
      show 0 < D.ρ (D.parallelInv b x)
      rw [← D.parallelDomain_ρ_eq (by linarith [hsI b hbI])]; exact hxb
    have hZa : D.parallelInv a x ∈ ball (0 : E) R₀ := hR₀sub (show D.ρ _ ≤ 1 by linarith)
    have hZball : ∀ s ∈ I, D.parallelInv s x ∈ closedBall (0 : E) (R₀ + 3) := fun s hs => by
      have h := D.norm_parallelInv_sub_le (hsI s hs) (hsI a haI) x x
      rw [sub_self, norm_zero, zero_add] at h
      rw [mem_ball, dist_zero_right] at hZa
      rw [mem_closedBall, dist_zero_right]
      have hsa : |s - a| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
      calc ‖D.parallelInv s x‖
          = ‖D.parallelInv a x + (D.parallelInv s x - D.parallelInv a x)‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖D.parallelInv a x‖ + ‖D.parallelInv s x - D.parallelInv a x‖ := norm_add_le _ _
        _ ≤ R₀ + 3 := by linarith
    have hrlip : ∀ s ∈ I, ∀ s' ∈ I, |r s - r s'| ≤ Mr * |s - s'| := by
      intro s hs s' hs'
      have hbd : ∀ z ∈ closedBall (0 : E) (R₀ + 3), ‖fderiv ℝ D.ρ z‖ ≤ K' :=
        fun z hz => (hK z hz).trans (le_max_left _ _)
      have h1 : ‖D.ρ (D.parallelInv s x) - D.ρ (D.parallelInv s' x)‖ ≤
          K' * ‖D.parallelInv s x - D.parallelInv s' x‖ :=
        (convex_closedBall (0 : E) (R₀ + 3)).norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => D.differentiable z) hbd (hZball s' hs') (hZball s hs)
      have h2 := D.norm_parallelInv_sub_le (hsI s hs) (hsI s' hs') x x
      rw [sub_self, norm_zero, zero_add] at h2
      rw [Real.norm_eq_abs] at h1
      calc |r s - r s'| ≤ K' * ‖D.parallelInv s x - D.parallelInv s' x‖ := h1
        _ ≤ K' * (2 * |s - s'|) := by gcongr
        _ = Mr * |s - s'| := by ring
    set ε₁ := min (min 1 D.collarRadius) (min (-r a) (r b) / (|θ| + w + 1))
    have hε₁ : 0 < ε₁ := by
      have := D.collarRadius_pos
      have : 0 < min (-r a) (r b) := lt_min (by linarith) hrb
      positivity
    filter_upwards [Ioc_mem_nhdsGT hε₁] with ε hε
    obtain ⟨hε0, hεε₁⟩ := hε
    have hεm : ε * (|θ| + w + 1) ≤ min (-r a) (r b) := by
      have := hεε₁.trans (min_le_right _ _)
      rwa [le_div_iff₀ (by positivity)] at this
    have hεa : ε * (|θ| + w) < -r a := by nlinarith [min_le_left (-r a) (r b)]
    have hεb : ε * (|θ| + w) < r b := by nlinarith [min_le_right (-r a) (r b)]
    have hεδ : ε ≤ D.collarRadius := hεε₁.trans ((min_le_left _ _).trans (min_le_right _ _))
    obtain ⟨c, hJ, hJw⟩ := exists_Icc_subset_of_lipschitz_cross hab.le hMr hrlip hε0 hw hεa hεb
    set h := w * ε / Mr
    have hk : ∀ s ∈ Icc (c - h) (c + h), c₀ / (2 * ε * Md) ≤ D.parallelSlabKernel ε s x := by
      intro s hs
      have hsI' := hJ hs
      have hd := hwin (r s / ε) (hJw s hs)
      have hmem : r s / ε ∈ Icc (-1 : ℝ) 0 := by
        by_contra hn
        rw [hq.deriv_eq_zero _ hn] at hd
        norm_num at hd
      have hρ : |D.ρ (D.parallelInv s x)| ≤ D.collarRadius := by
        have h1 : |r s / ε| ≤ 1 := abs_le.2 ⟨hmem.1, by linarith [hmem.2]⟩
        rw [abs_div, abs_of_pos hε0, div_le_one hε0] at h1
        exact h1.trans hεδ
      have hgrad := hcol _ hρ
      have hdet1 := hdet s (by linarith [hsI s hsI']) (D.parallelInv s x)
      have hdet0 := abs_pos.2 (D.det_parallel_ne_zero (s := s) (by linarith [hsI s hsI'])
        (D.parallelInv s x))
      rw [parallelSlabKernel, slabWeight, le_div_iff₀ hdet0]
      have hq' : 1 / 2 ≤ deriv q (D.ρ (D.parallelInv s x) / ε) := hd
      calc c₀ / (2 * ε * Md) * |(ContinuousLinearMap.id ℝ E -
            s • fderiv ℝ D.collarField (D.parallelInv s x)).det|
          ≤ c₀ / (2 * ε * Md) * Md := by gcongr
        _ = c₀ * (1 / 2 / ε) := by field_simp
        _ ≤ ‖gradient D.ρ (D.parallelInv s x)‖ *
            (deriv q (D.ρ (D.parallelInv s x) / ε) / ε) := by gcongr
    calc ENNReal.ofReal cl
        = ∫⁻ _ in Icc (c - h) (c + h), ENNReal.ofReal (c₀ / (2 * ε * Md)) := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [cl, h]
          field_simp
          ring
      _ ≤ ∫⁻ s in Icc (c - h) (c + h), ENNReal.ofReal (D.parallelSlabKernel ε s x) :=
          setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal (hk s hs)
      _ ≤ ∫⁻ s in I, ENNReal.ofReal (D.parallelSlabKernel ε s x) := lintegral_mono_set hJ
  -- Fatou
  have hstep5 : ∫⁻ x in R, ENNReal.ofReal (g x) * ENNReal.ofReal cl ≤
      ENNReal.ofReal (∫ ζ, G ζ ∂D.surfaceMeasure) := by
    set F : ℝ → E → ℝ≥0∞ := fun ε x =>
      ENNReal.ofReal (g x) * ∫⁻ s in I, ENNReal.ofReal (D.parallelSlabKernel ε s x)
    have hFm : ∀ ε, AEMeasurable (F ε) volume := fun ε =>
      (ENNReal.measurable_ofReal.comp hg.measurable).aemeasurable.mul
        (hkm ε).lintegral_prod_right'
    calc ∫⁻ x in R, ENNReal.ofReal (g x) * ENNReal.ofReal cl
        ≤ ∫⁻ x in R, liminf (fun ε => F ε x) (𝓝[>] 0) := by
          refine setLIntegral_mono' hR fun x hx => ?_
          exact le_liminf_of_le (by isBoundedDefault)
            ((hstep4 x hx).mono fun ε hε => mul_le_mul' le_rfl hε)
      _ ≤ ∫⁻ x, liminf (fun ε => F ε x) (𝓝[>] 0) := setLIntegral_le_lintegral _ _
      _ ≤ liminf (fun ε => ∫⁻ x, F ε x) (𝓝[>] 0) := lintegral_liminf_le' hFm
      _ = ENNReal.ofReal (∫ ζ, G ζ ∂D.surfaceMeasure) := by
          have h1 : Tendsto (fun ε => ∫⁻ x, F ε x) (𝓝[>] 0)
              (𝓝 (ENNReal.ofReal (∫ ζ, G ζ ∂D.surfaceMeasure))) := by
            refine ((ENNReal.continuous_ofReal.tendsto _).comp hstep2).congr' ?_
            filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
            exact (hstep1 ε hε.1 hε.2).symm
          exact h1.liminf_eq
  -- conclusion
  have hRsub : R ⊆ closedBall (0 : E) (R₀ + 1) := fun x hx => by
    have haL : |a| * D.collarLip < 1 := by linarith [hsI a (left_mem_Icc.2 hab.le)]
    have hZa : D.parallelInv a x ∈ ball (0 : E) R₀ := hR₀sub (show D.ρ _ ≤ 1 by
      have := (hRband x hx).1
      rw [D.parallelDomain_ρ_eq haL] at this; linarith)
    rw [mem_ball, dist_zero_right] at hZa
    rw [mem_closedBall, dist_zero_right]
    have h1 := D.norm_parallelMap_sub_le a (D.parallelInv a x)
    rw [D.parallelMap_parallelInv haL, abs_of_nonneg ha] at h1
    have ha1 : a ≤ 1 := by linarith
    calc ‖x‖ = ‖D.parallelInv a x + (x - D.parallelInv a x)‖ := by rw [add_sub_cancel]
      _ ≤ ‖D.parallelInv a x‖ + ‖x - D.parallelInv a x‖ := norm_add_le _ _
      _ ≤ R₀ + 1 := by linarith
  have hint : IntegrableOn g R :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : E) (R₀ + 1))).mono_set hRsub
  have h6 := hstep5.trans hstep3
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => hg0 x),
    ← ENNReal.ofReal_mul (setIntegral_nonneg hR fun x _ => hg0 x),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) hB0)] at h6
  calc ∫ x in R, g x = cl⁻¹ * ((∫ x in R, g x) * cl) := by field_simp
    _ ≤ cl⁻¹ * ((b - a) * B) := by gcongr
    _ = cl⁻¹ * (b - a) * B := by ring

end SmoothDomain

end ClassicalAnalysis
