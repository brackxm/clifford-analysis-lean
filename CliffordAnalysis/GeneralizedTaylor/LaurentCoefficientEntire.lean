/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.CKOrderEntire
public import CliffordAnalysis.GeneralizedTaylor.LaurentCoefficientContinuous

/-!
# Theorem 5.4.2: the Taylor polynomials and the continuity of the flux

[DSS92, II.5.4, Theorem 5.4.2 and its proof, p. 276], `q = 1`, `p = n + 1`, in the `(x₀, x)` model:
the two steps of the passage from polynomial to analytic and entire test functions `φ`, whose
`ψ = T_k⁻¹(φ)` are `generalizedCKOrderAnalyticRight` and `generalizedCKOrderEntireRight`; the
theorem itself is `generalizedLaurentCoefficient_analytic` and
`generalizedLaurentCoefficient_entire` (`GeneralizedTaylor/LaurentCoefficientAnalytic.lean`).

* `tendsto_ckTubeFlux_of_tendstoLocallyUniformlyOn` — **the tube flux is continuous in `g`**:
  if `gₘ → g` locally uniformly on an open `U` containing the closed tube, all continuous on `U`,
  and `f` is continuous near the
  boundary of the tube, then `∫_{∂V} gₘ dσ f → ∫_{∂V} g dσ f`, by dominated convergence on the
  sphere bundle and on the caps (`norm_mulFieldBilin_le`).
* `iteratedDeriv_sum_mul_pow`, `generalizedCKOrderPoly_sum_mul_pow` — the generalized CK extension
  of the Taylor polynomial `∑_{m<M} aₘ x₀ᵐ` is `∑_{m<M} aₘ GCK_k[x₀ᵐ Pₖ]`, the partial sum of the
  series `generalizedCKOrderEntire`; `generalizedCKOrderPoly_eq_of_le` — the truncation does not
  matter beyond the degree.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory Polynomial
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)

/-! ## The Taylor polynomials -/

theorem iteratedDeriv_sum_mul_pow (a : ℕ → ℝ) (M j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun t => ∑ m ∈ Finset.range M, a m * t ^ m) t =
      ∑ m ∈ Finset.range M, a m * ((m.descFactorial j : ℝ) * t ^ (m - j)) := by
  have e : (fun t : ℝ => ∑ m ∈ Finset.range M, a m * t ^ m) =
      fun t => (∑ m ∈ Finset.range M, C (a m) * X ^ m).eval t := by
    funext t; simp [eval_finsetSum]
  rw [e, iteratedDeriv_polynomial_eval]
  simp [iterate_derivative_sum, iterate_derivative_C_mul, iterate_derivative_X_pow_eq_C_mul,
    eval_finsetSum]

/-- **The extension of a Taylor polynomial is the partial sum**:
`GCK_k[(∑_{m<M} aₘ x₀ᵐ) Pₖ] = ∑_{m<M} aₘ GCK_k[x₀ᵐ Pₖ]`. -/
theorem generalizedCKOrderPoly_sum_mul_pow (k : ℕ) (P : CliffordPolynomial n) (a : ℕ → ℝ) (M : ℕ)
    (p : ℝ × EuclideanPoint n) :
    generalizedCKOrderPoly n k M P (fun t => ∑ m ∈ Finset.range M, a m * t ^ m) p =
      ∑ m ∈ Finset.range M, a m • generalizedCKOrderPoly n k m P (fun t => t ^ m) p := by
  simp only [generalizedCKOrderPoly, iteratedDeriv_sum_mul_pow, iteratedDeriv_pow, Finset.sum_div,
    Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmM : m < M := Finset.mem_range.1 hm
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (by omega : m + 1 ≤ M + 1))]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul]
    congr 1
    ring
  · intro j hj hjm
    have hmj : m < j := by
      simp only [Finset.mem_range, not_lt] at hj hjm
      omega
    simp [Nat.descFactorial_of_lt hmj]

/-! ## The tube flux is continuous in the test function -/

theorem norm_mulFieldBilin_le (a b : EuclideanCliffordCoordinates (n + 1)) (v : 𝔼) :
    ‖mulFieldBilin n a b v‖ ≤ ‖𝕄‖ * ‖𝕄‖ *
      ‖(cliffordVectorCoord (n + 1)).comp (𝔢 : 𝔼 →L[ℝ] EuclideanPoint (n + 1))‖ *
        ‖a‖ * ‖b‖ * ‖v‖ := by
  rw [mulFieldBilin_apply]
  have hv : ‖cliffordVectorCoord (n + 1) (𝔢 v)‖ ≤
      ‖(cliffordVectorCoord (n + 1)).comp (𝔢 : 𝔼 →L[ℝ] EuclideanPoint (n + 1))‖ * ‖v‖ :=
    ((cliffordVectorCoord (n + 1)).comp (𝔢 : 𝔼 →L[ℝ] EuclideanPoint (n + 1))).le_opNorm v
  calc ‖𝕄 (𝕄 a (cliffordVectorCoord (n + 1) (𝔢 v))) b‖
      ≤ ‖𝕄‖ * ‖𝕄 a (cliffordVectorCoord (n + 1) (𝔢 v))‖ * ‖b‖ := (𝕄).le_opNorm₂ _ _
    _ ≤ ‖𝕄‖ * (‖𝕄‖ * ‖a‖ * ‖cliffordVectorCoord (n + 1) (𝔢 v)‖) * ‖b‖ := by
        gcongr; exact (𝕄).le_opNorm₂ _ _
    _ ≤ ‖𝕄‖ * (‖𝕄‖ * ‖a‖ * (‖(cliffordVectorCoord (n + 1)).comp
          (𝔢 : 𝔼 →L[ℝ] EuclideanPoint (n + 1))‖ * ‖v‖)) * ‖b‖ := by gcongr
    _ = _ := by ring

/-- **The tube flux is continuous in `g`**: if `gₘ → g` locally uniformly on an open `U`
containing the closed tube `[c, d] × B̄_ρ`, all continuous on `U`, and `f` is continuous on an
open set containing the boundary of the tube, then `∫_{∂V} gₘ dσ f → ∫_{∂V} g dσ f`. -/
theorem tendsto_ckTubeFlux_of_tendstoLocallyUniformlyOn
    {gs : ℕ → ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {g f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (ℝ × EuclideanPoint (n + 1))} (hUo : IsOpen U)
    (hgs : ∀ M, ContinuousOn (ckCoordinates (gs M)) U) (hg : ContinuousOn (ckCoordinates g) U)
    (hconv : TendstoLocallyUniformlyOn (fun M => ckCoordinates (gs M)) (ckCoordinates g) atTop U)
    {W : Set (ℝ × EuclideanPoint (n + 1))} (hW : IsOpen W) (hf : ContinuousOn (ckCoordinates f) W)
    {c d ρ : ℝ} (hcd : c ≤ d) (hρ : 0 < ρ)
    (hKU : Icc c d ×ˢ closedBall (0 : 𝔼) ρ ⊆ ckTubeChart n ⁻¹' U)
    (hlat : ∀ t ∈ Icc c d, ∀ x : 𝔼, ‖x‖ = ρ → ckTubeChart n (t, x) ∈ W)
    (hcap : ∀ x ∈ closedBall (0 : 𝔼) ρ, ckTubeChart n (c, x) ∈ W ∧ ckTubeChart n (d, x) ∈ W) :
    Tendsto (fun M => ckTubeFlux (gs M) f c d ρ) atTop (𝓝 (ckTubeFlux g f c d ρ)) := by
  set Cm : ℝ := ‖𝕄‖ * ‖𝕄‖ *
    ‖(cliffordVectorCoord (n + 1)).comp (𝔢 : 𝔼 →L[ℝ] EuclideanPoint (n + 1))‖ with hCm
  have hCm0 : 0 ≤ Cm := by positivity
  set G : ℕ → ℝ × 𝔼 → EuclideanCliffordCoordinates (n + 1) := fun M q =>
    ckCoordinates (gs M) (ckTubeChart n q) with hGdef
  set G₀ : ℝ × 𝔼 → EuclideanCliffordCoordinates (n + 1) := fun q =>
    ckCoordinates g (ckTubeChart n q) with hG₀def
  set F : ℝ × 𝔼 → EuclideanCliffordCoordinates (n + 1) := fun q =>
    ckCoordinates f (ckTubeChart n q) with hFdef
  have hWo : IsOpen (ckTubeChart n ⁻¹' W) := hW.preimage continuous_ckTubeChart
  have hFc : ContinuousOn F (ckTubeChart n ⁻¹' W) :=
    hf.comp continuous_ckTubeChart.continuousOn fun q hq => hq
  have hGc : ∀ M, ContinuousOn (G M) (ckTubeChart n ⁻¹' U) := fun M =>
    (hgs M).comp continuous_ckTubeChart.continuousOn fun q hq => hq
  have hG₀c : ContinuousOn G₀ (ckTubeChart n ⁻¹' U) :=
    hg.comp continuous_ckTubeChart.continuousOn fun q hq => hq
  set K : Set (ℝ × 𝔼) := Icc c d ×ˢ closedBall 0 ρ with hKdef
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hU : TendstoUniformlyOn G G₀ atTop K := by
    have h := hconv.comp (t := ckTubeChart n ⁻¹' U) (ckTubeChart n) (fun q hq => hq)
      continuous_ckTubeChart.continuousOn
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact
      (hUo.preimage continuous_ckTubeChart)).1 h K hKU hK
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hG₀c.mono hKU)
  have hB : ∀ᶠ M in atTop, ∀ q ∈ K, ‖G M q‖ ≤ B₀ + 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU 1 one_pos] with M hM q hq
    have h1 := hM q hq
    rw [dist_eq_norm] at h1
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (hB₀ q hq) h1.le)
  -- bounds for `f`
  have hLat : IsCompact (Icc c d ×ˢ sphere (0 : 𝔼) ρ) := isCompact_Icc.prod (isCompact_sphere _ _)
  obtain ⟨Fl, hFl⟩ := hLat.exists_bound_of_continuousOn (hFc.mono fun q hq =>
    hlat q.1 hq.1 q.2 (mem_sphere_zero_iff_norm.1 hq.2))
  have hcapc : ∀ s, s = c ∨ s = d → ContinuousOn (fun x : 𝔼 => F (s, x)) (closedBall 0 ρ) :=
    fun s hs => hFc.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx => by
      rcases hs with rfl | rfl
      exacts [(hcap x hx).1, (hcap x hx).2]
  obtain ⟨Fc, hFc'⟩ := (isCompact_closedBall (0 : 𝔼) ρ).exists_bound_of_continuousOn
    (hcapc c (Or.inl rfl))
  obtain ⟨Fd, hFd'⟩ := (isCompact_closedBall (0 : 𝔼) ρ).exists_bound_of_continuousOn
    (hcapc d (Or.inr rfl))
  have hmem : ∀ t ∈ Icc c d, ∀ u : unitSphere (n + 1), (t, ρ • (u : 𝔼)) ∈ K := fun t ht u =>
    ⟨ht, by rw [mem_closedBall_zero_iff, norm_smul, norm_coe_unitSphere, mul_one,
      Real.norm_eq_abs, abs_of_pos hρ]⟩
  have hsph : ∀ u : unitSphere (n + 1), ‖ρ • (u : 𝔼)‖ = ρ := fun u => by
    rw [norm_smul, norm_coe_unitSphere, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have hlatb : ∀ M, (∀ q ∈ K, ‖G M q‖ ≤ B₀ + 1) → ∀ t ∈ Icc c d, ∀ u : unitSphere (n + 1),
      ‖ρ ^ (n + 1 - 1) • ckTubeField (gs M) f (t, ρ • (u : 𝔼)) u‖ ≤
        ρ ^ (n + 1 - 1) * (Cm * (B₀ + 1) * Fl * 1) := fun M hM t ht u => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_mulFieldBilin_le _ _ _).trans ?_) (by positivity)
    rw [norm_coe_unitSphere, mul_one, mul_one]
    have h1 := hM _ (hmem t ht u)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hCm0)
      (hFl (t, ρ • (u : 𝔼)) ⟨ht, mem_sphere_zero_iff_norm.2 (hsph u)⟩) (norm_nonneg _)
      (mul_nonneg hCm0 ((norm_nonneg _).trans h1))
  -- the sphere bundle
  have hSlim : ∀ t ∈ Icc c d, Tendsto (fun M => sphereFlux (fun x => ckTubeField (gs M) f (t, x)) ρ)
      atTop (𝓝 (sphereFlux (fun x => ckTubeField g f (t, x)) ρ)) := fun t ht => by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ρ ^ (n + 1 - 1) * (Cm * (B₀ + 1) * Fl * 1)) ?_ ?_
      (integrable_const _) (Eventually.of_forall fun u => ?_)
    · refine Eventually.of_forall fun M => Continuous.aestronglyMeasurable ?_
      have hc : Continuous fun u : unitSphere (n + 1) => F (t, ρ • (u : 𝔼)) :=
        hFc.comp_continuous (continuous_const.prodMk (continuous_subtype_val.const_smul ρ))
          fun u => hlat t ht _ (hsph u)
      have hc2 : Continuous fun u : unitSphere (n + 1) => G M (t, ρ • (u : 𝔼)) :=
        (hGc M).comp_continuous (continuous_const.prodMk (continuous_subtype_val.const_smul ρ))
          fun u => hKU (hmem t ht u)
      exact ((((mulFieldBilin n).continuous.comp hc2).clm_apply hc).clm_apply
        continuous_subtype_val).fun_const_smul (ρ ^ (n + 1 - 1))
    · filter_upwards [hB] with M hM
      exact Eventually.of_forall (hlatb M hM t ht)
    · have h := hU.tendsto_at (hmem t ht u)
      have hcont : Continuous fun a : EuclideanCliffordCoordinates (n + 1) =>
          ρ ^ (n + 1 - 1) • (mulFieldBilin n a (F (t, ρ • (u : 𝔼)))) (u : 𝔼) :=
        ((((mulFieldBilin n).flip (F (t, ρ • (u : 𝔼)))).continuous.clm_apply
          continuous_const).fun_const_smul (ρ ^ (n + 1 - 1)))
      exact (hcont.tendsto _).comp h
  -- the flux through the sphere bundle, integrated in `t`
  have hΨc : ∀ M, ContinuousOn (ckTubeField (gs M) f)
      (ckTubeChart n ⁻¹' W ∩ ckTubeChart n ⁻¹' U) := fun M =>
    ((mulFieldBilin n).continuous.comp_continuousOn ((hGc M).mono inter_subset_right)).clm_apply
      (hFc.mono inter_subset_left)
  have hlat' : ∀ t ∈ Icc c d, ∀ u : unitSphere (n + 1),
      (t, ρ • (u : 𝔼)) ∈ ckTubeChart n ⁻¹' W ∩ ckTubeChart n ⁻¹' U :=
    fun t ht u => ⟨hlat t ht _ (hsph u), hKU (hmem t ht u)⟩
  set C₁ : ℝ := ρ ^ (n + 1 - 1) * (Cm * (B₀ + 1) * Fl * 1) *
    (sphereMeasure (n + 1)).real univ
  have hlatT : Tendsto (fun M => ∫ t in c..d, sphereFlux (fun x => ckTubeField (gs M) f (t, x)) ρ)
      atTop (𝓝 (∫ t in c..d, sphereFlux (fun x => ckTubeField g f (t, x)) ρ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C₁) ?_ ?_
      intervalIntegrable_const ?_
    · refine Eventually.of_forall fun M => ?_
      rw [uIoc_of_le hcd]
      exact ((continuousOn_sphereFlux_slice (hΨc M) hlat').mono Ioc_subset_Icc_self)
        |>.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [hB] with M hM
      refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hcd] at ht
      exact norm_integral_le_of_norm_le_const
        (Eventually.of_forall (hlatb M hM t (Ioc_subset_Icc_self ht)))
    · refine Eventually.of_forall fun t ht => ?_
      rw [uIoc_of_le hcd] at ht
      exact hSlim t (Ioc_subset_Icc_self ht)
  -- the caps
  have hballK : ∀ x ∈ ball (0 : 𝔼) ρ, (c, x) ∈ K ∧ (d, x) ∈ K := fun x hx =>
    ⟨⟨left_mem_Icc.2 hcd, ball_subset_closedBall hx⟩,
      ⟨right_mem_Icc.2 hcd, ball_subset_closedBall hx⟩⟩
  have : IsFiniteMeasure (volume.restrict (ball (0 : 𝔼) ρ)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hcapT : Tendsto (fun M => ∫ x in ball (0 : 𝔼) ρ,
      (ckTubeTime (gs M) f (d, x) - ckTubeTime (gs M) f (c, x))) atTop
      (𝓝 (∫ x in ball (0 : 𝔼) ρ, (ckTubeTime g f (d, x) - ckTubeTime g f (c, x)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ => ‖cliffordMulCoord (n + 1)‖ * (B₀ + 1) * |Fd| + ‖cliffordMulCoord (n + 1)‖ *
        (B₀ + 1) * |Fc|) ?_ ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun M => ?_
      have hc : ∀ s, s = c ∨ s = d → ContinuousOn (fun x : 𝔼 => ckTubeTime (gs M) f (s, x))
          (closedBall 0 ρ) := fun s hs =>
        ((cliffordMulCoord (n + 1)).continuous.comp_continuousOn
          ((hGc M).comp (continuous_const.prodMk continuous_id).continuousOn fun x hx =>
            hKU ⟨by rcases hs with rfl | rfl
                    exacts [left_mem_Icc.2 hcd, right_mem_Icc.2 hcd], hx⟩)).clm_apply (hcapc s hs)
      exact (((hc d (Or.inr rfl)).sub (hc c (Or.inl rfl))).mono ball_subset_closedBall)
        |>.aestronglyMeasurable measurableSet_ball
    · filter_upwards [hB] with M hM
      refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
      have hcapb : ∀ s B, (s, x) ∈ K → ‖F (s, x)‖ ≤ B →
          ‖ckTubeTime (gs M) f (s, x)‖ ≤ ‖cliffordMulCoord (n + 1)‖ * (B₀ + 1) * |B| :=
        fun s B hK hF => ((cliffordMulCoord (n + 1)).le_opNorm₂ _ _).trans
          (mul_le_mul (mul_le_mul_of_nonneg_left (hM _ hK) (ContinuousLinearMap.opNorm_nonneg _))
            (hF.trans (le_abs_self _)) (norm_nonneg _)
            (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _) ((norm_nonneg _).trans (hM _ hK))))
      exact (norm_sub_le _ _).trans (add_le_add
        (hcapb d _ (hballK x hx).2 (hFd' x (ball_subset_closedBall hx)))
        (hcapb c _ (hballK x hx).1 (hFc' x (ball_subset_closedBall hx))))
    · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun x hx => ?_)
      have hd := hU.tendsto_at (hballK x hx).2
      have hc := hU.tendsto_at (hballK x hx).1
      exact ((((cliffordMulCoord (n + 1)).flip (F (d, x))).continuous.tendsto _).comp hd).sub
        ((((cliffordMulCoord (n + 1)).flip (F (c, x))).continuous.tendsto _).comp hc)
  exact hlatT.add hcapT

/-! ## Theorem 5.4.2 for entire test functions -/

/-- `GCK_k[φ Pₖ]` does not depend on the truncation `N` once `φ⁽ʲ⁾ = 0` beyond `N₀ ≤ N`. -/
theorem generalizedCKOrderPoly_eq_of_le {k N₀ N : ℕ} (P : CliffordPolynomial n) {φ : ℝ → ℝ}
    (hN : N₀ ≤ N) (hφ : ∀ j, N₀ < j → ∀ t, iteratedDeriv j φ t = 0) (p : ℝ × EuclideanPoint n) :
    generalizedCKOrderPoly n k N P φ p = generalizedCKOrderPoly n k N₀ P φ p := by
  rw [generalizedCKOrderPoly, generalizedCKOrderPoly]
  refine (Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j hj hjN => ?_).symm
  simp only [Finset.mem_range, not_lt] at hj hjN
  simp [hφ j (by omega)]

end CliffordAnalysis
