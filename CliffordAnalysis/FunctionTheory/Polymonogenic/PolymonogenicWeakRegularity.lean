/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotentialStrong
public import ClassicalAnalysis.Lp.MollifierConvergence

/-!
# The regularity of weak solutions of `D^{k+1}u = f`

[BP82, Theorem 3.8], `n ≥ 1`: a locally integrable weak solution `u` of `D^{k+1}u = f` in an open
`Ω`, `f` locally integrable, has `|u|^q ∈ L¹_loc(Ω)` for `q(n − k) < n + 1`
(`locallyIntegrableOn_norm_rpow_of_isCKWeakSolution`), and agrees a.e. with a function of class
`C^k` if `f` is locally essentially bounded, of class `C^{r+k}` if `f ∈ C^r(Ω)`, and `C^∞` if
`f ∈ C^∞(Ω)` (`exists_contDiffOn_ae_eq_of_isCKWeakSolution_bounded`, `…_of_contDiffOn`,
`…_of_contDiffOn_infty`).

## The argument

**Weyl's lemma for `D^{k+1}`** (`exists_ball_ae_eq_of_isCKWeakSolution_zero`): a locally integrable
weak solution of `D^{k+1}w = 0` agrees a.e., near each point, with a smooth `(k+1)`-monogenic
function. The mollifications `wⱼ = φⱼ ⋆ w` are weak solutions near the point, by Fubini and the
translation invariance of `D` (`isCKWeakSolution_convolution`), hence strong ones
(`eqOn_ckPointDirac_iterate_of_isCKWeakSolution`); a `(k+1)`-monogenic function is polyharmonic,
so it is reproduced by a bounded radial kernel (`coords_eq_integral_radial_of_ckPointDirac_iterate`),
and the `L¹` convergence of `wⱼ` (`ClassicalAnalysis/Lp/MollifierConvergence.lean`) makes it uniform;
the limit is `(k+1)`-monogenic (Weierstrass) and equals `w` at the Lebesgue points of `w`.

**Theorem 3.8.** Near `x₀`, with a bump `χ = 1` near `x₀` supported in `Ω`, `u − E ∗ (χf)` is a
weak solution of `D^{k+1}w = 0` near `x₀`, by Property 3, so `u = E ∗ (χf) + v` a.e. near `x₀`
with `v` smooth; `E ∗ (χf)` is in `L^q_loc` (Property 2 (i)), of class `C^k` for `f` bounded
(Property 2 (iii)) and of class `C^{k+r}` for `f ∈ C^r` (5.2). The local representatives agree on
overlaps, being continuous and a.e. equal, and glue (`exists_contDiffOn_ae_eq_of_forall_ball`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Convolution

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## Reproduction of `(k)`-monogenic functions by a radial kernel -/

/-- **A `(m)`-monogenic function is reproduced by a polyharmonic kernel**: for `Φ` radial,
supported in `|z| < R` with the moments of `exists_polyharmonicKernel`, and `D^m f = 0` smooth on `U`
containing `B(x, ρ)`, `R < ρ`, `∫ Φ(|y − x|) f(y) dy = f(x)`. -/
theorem coords_eq_integral_radial_of_ckPointDirac_iterate (hn : 1 ≤ n) {m : ℕ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) {R : ℝ} (hR : 0 < R) (hΦR : ∀ s, R ≤ s → Φ s = 0)
    (hmom : ∀ i < m, ∫ z : EuclideanSpace ℝ (Fin (n + 1)), Φ ‖z‖ * (‖z‖ ^ 2) ^ i =
      if i = 0 then 1 else 0)
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U) (hD : EqOn (ckPointDirac^[m] f) 0 U)
    {x : EuclideanPoint (n + 1)} {ρ : ℝ} (hRρ : R < ρ) (hball : euclideanBall x ρ ⊆ U) :
    ∫ y, Φ (euclideanNorm (y - x)) • 𝔈 n (f y) = 𝔈 n (f x) := by
  obtain ⟨hsm, hΔ⟩ := ckVectorForm_polyharmonic hU hf hD
  set x' := (𝔢).symm x with hx'
  have hsx : ∀ y, 𝔢 y - x = 𝔢 (y - x') := fun y => by simp [x']
  have hid := integral_radial_smul_eq_of_polyharmonic (N := n + 1) (by omega) hΦ hR hΦR hmom hU
    hsm hΔ (x := x') hRρ fun y hy => hball (by
      show euclideanNorm (𝔢 y - x) < ρ
      rw [hsx, euclideanNorm_euclideanSpaceEquiv]; exact hy)
  set L := ckToVectorCoordInv n
  have hcoord : ∀ y, 𝔈 n (f y) = L (cliffordCoordinatesL2 (ckVectorForm f) ((𝔢).symm y)) :=
    fun y => congrFun (eq_ckToVectorCoordInv_comp f) y
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
      Φ ‖y - x'‖ • cliffordCoordinatesL2 (ckVectorForm f) y) := by
    have hsub : closedBall x' R ⊆ 𝔢 ⁻¹' U := fun y hy => hball (by
      show euclideanNorm (𝔢 y - x) < ρ
      rw [hsx, euclideanNorm_euclideanSpaceEquiv, ← dist_eq_norm]
      exact (mem_closedBall.1 hy).trans_lt hRρ)
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall x' R) ?_ fun y hy => ?_
    · exact ((hΦ.continuous.comp (continuous_id.sub continuous_const).norm).continuousOn.smul
        (hsm.contDiffOn_cliffordCoordinatesL2.continuousOn.mono hsub)).integrableOn_compact
        (isCompact_closedBall _ _)
    · rw [hΦR _ (by rw [mem_closedBall, dist_eq_norm, not_le] at hy; exact hy.le), zero_smul]
  rw [← integral_euclideanSpaceEquiv]
  calc ∫ y, Φ (euclideanNorm (𝔢 y - x)) • 𝔈 n (f (𝔢 y))
      = ∫ y, L (Φ ‖y - x'‖ • cliffordCoordinatesL2 (ckVectorForm f) y) := by
        congr 1; funext y
        rw [map_smul, hcoord, ContinuousLinearEquiv.symm_apply_apply, hsx,
          euclideanNorm_euclideanSpaceEquiv]
    _ = L (∫ y, Φ ‖y - x'‖ • cliffordCoordinatesL2 (ckVectorForm f) y) := L.integral_comp_comm hint
    _ = 𝔈 n (f x) := by rw [hid, hcoord x]

/-! ## Mollifying a weak solution of `D^{k+1}w = 0` -/

/-- `D` commutes with translations. -/
theorem ckPointRightDirac_iterate_comp_add (j : ℕ)
    (ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (t : EuclideanPoint (n + 1)) :
    ckPointRightDirac^[j] (fun y => ψ (y + t)) = fun y => (ckPointRightDirac^[j] ψ) (y + t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext y
    have h := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z => 𝔈 n ((ckPointRightDirac^[j] ψ) z))
      (a := t) (x := y)
    simp only [ckPointRightDirac, ckPartial, h]

/-- **A mollification of a weak solution of `D^{k+1}w = 0` is one**, on `B(x₀, r)`, for a bump of
radius at most `r`: Fubini and the translation invariance of `D`. -/
theorem isCKWeakSolution_convolution (k : ℕ) {U : Set (EuclideanPoint (n + 1))}
    {w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {W : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n} {x₀ : EuclideanPoint (n + 1)}
    {r : ℝ} (hr : 0 < r) (hU : closedBall x₀ (4 * r) ⊆ U) (hW : Integrable W)
    (hWw : ∀ y ∈ closedBall x₀ (3 * r), W y = 𝔈 n (w y)) (hw : IsCKWeakSolution k U w 0)
    (φ : ContDiffBump (0 : EuclideanPoint (n + 1))) (hφ : φ.rOut ≤ r) :
    IsCKWeakSolution k (ball x₀ r)
      (fun y => (𝔈 n).symm ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) y)) 0 := by
  intro ψ hψ hψc hψB
  simp only [Pi.zero_apply, mul_zero, map_zero, integral_zero, smul_zero]
  set M := cliffordMulCoord n
  set φn := φ.normed volume
  set a : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun x => 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x) with hadef
  have ha : Continuous a := by
    have := contDiffOn_ckPointRightDirac_iterate (m := 0) (k + 1) isOpen_univ
      (by simpa using hψ.contDiffOn)
    exact continuousOn_univ.1 this.continuousOn
  have hasupp : ∀ x, x ∉ tsupport ψ → a x = 0 := fun x hx => by
    simp only [a]
    rw [image_eq_zero_of_notMem_tsupport
      fun h => hx (tsupport_ckPointRightDirac_iterate_subset (k + 1) ψ h), map_zero]
  have hac : HasCompactSupport a := hψc.mono' fun x hx => by
    by_contra h; exact hx (hasupp x h)
  obtain ⟨Ca, hCa⟩ := ha.bounded_above_of_compact_support hac
  have hφi : Integrable φn := φ.integrable_normed
  have hconv : ∀ x, Integrable (fun t => φn t • W (x - t)) := fun x =>
    φ.hasCompactSupport_normed.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.continuous_normed hW.locallyIntegrable x
  -- the integrand on the product
  set G : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun p => M (a p.1) (φn p.2 • W (p.1 - p.2)) with hGdef
  have hI := hφi.convolution_integrand (ContinuousLinearMap.lsmul ℝ ℝ) hW
  have hG : Integrable G (volume.prod volume) := by
    refine Integrable.mono' (hI.norm.const_mul (‖M‖ * Ca)) ?_ (.of_forall fun p => ?_)
    · exact M.aestronglyMeasurable_comp₂ (ha.comp continuous_fst).aestronglyMeasurable
        hI.aestronglyMeasurable
    · calc ‖G p‖ ≤ ‖M‖ * ‖a p.1‖ * ‖φn p.2 • W (p.1 - p.2)‖ := M.le_opNorm₂ _ _
        _ ≤ ‖M‖ * Ca * ‖φn p.2 • W (p.1 - p.2)‖ := by
          gcongr; exact hCa _
        _ = ‖M‖ * Ca * ‖(ContinuousLinearMap.lsmul ℝ ℝ) (φn p.2) (W (p.1 - p.2))‖ := rfl
  have hstep : ∀ x, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
      (𝔈 n).symm ((φn ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W) x)) = ∫ t, G (x, t) := fun x => by
    rw [← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply, convolution_lsmul]
    exact ((M (a x)).integral_comp_comm (hconv x)).symm
  simp_rw [hstep]
  rw [integral_integral_swap (f := fun x t => G (x, t)) hG]
  refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
  show ∫ x, M (a x) (φn t • W (x - t)) = 0
  simp_rw [map_smul]
  rw [integral_smul]
  by_cases ht : φn t = 0
  · simp [ht]
  have htb : ‖t‖ < r := by
    have : t ∈ ball (0 : EuclideanPoint (n + 1)) φ.rOut := by
      rw [← φ.support_normed_eq (μ := volume)]; exact ht
    exact (mem_ball_zero_iff.1 this).trans_le hφ
  -- the translate `ψ(· + t)` is a test function in `U`
  set ψt : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun y => ψ (y + t)
  have hψt : ContDiff ℝ (k + 1 : ℕ) (fun y => 𝔈 n (ψt y)) :=
    hψ.comp (contDiff_id.add contDiff_const)
  have hψtc : HasCompactSupport ψt := hψc.comp_homeomorph (Homeomorph.addRight t)
  have hnear : ∀ y, y + t ∈ ball x₀ r → y ∈ ball x₀ (2 * r) := fun y hy => by
    rw [mem_ball, dist_eq_norm] at hy ⊢
    calc ‖y - x₀‖ = ‖(y + t - x₀) - t‖ := by congr 1; abel
      _ ≤ ‖y + t - x₀‖ + ‖t‖ := norm_sub_le _ _
      _ < 2 * r := by linarith
  have hψtU : tsupport ψt ⊆ U := by
    intro y hy
    have hy' : y + t ∈ tsupport ψ := by
      have := tsupport_comp_subset_preimage ψ (continuous_id.add continuous_const) hy
      exact this
    exact hU (closedBall_subset_closedBall (by linarith : 2 * r ≤ 4 * r)
      (ball_subset_closedBall (hnear y (hψB hy'))))
  have hweak := hw ψt hψt hψtc hψtU
  simp only [Pi.zero_apply, mul_zero, map_zero, integral_zero, smul_zero] at hweak
  rw [← integral_add_right_eq_self (fun x => M (a x) (W (x - t))) t]
  simp only [add_sub_cancel_right]
  rw [show (fun y => M (a (y + t)) (W y)) =
      fun y => 𝔈 n ((ckPointRightDirac^[k + 1] ψt) y * w y) from funext fun y => ?_, hweak,
    smul_zero]
  rw [ckPointRightDirac_iterate_comp_add, ← cliffordMulCoord_apply]
  beta_reduce
  by_cases hy : y + t ∈ tsupport ψ
  · rw [hWw y (closedBall_subset_closedBall (by linarith : 2 * r ≤ 3 * r)
      (ball_subset_closedBall (hnear y (hψB hy))))]
  · rw [show a (y + t) = 0 from hasupp _ hy, image_eq_zero_of_notMem_tsupport
      (fun h => hy (tsupport_ckPointRightDirac_iterate_subset (k + 1) ψ h)), map_zero]
    simp

/-! ## Weyl's lemma for `D^{k+1}` -/

/-- **Weyl's lemma for `D^{k+1}`**, locally: a locally integrable weak solution of `D^{k+1}w = 0` in
`U` agrees a.e., on a ball about each point of `U`, with a smooth `(k+1)`-monogenic function. -/
theorem exists_ball_ae_eq_of_isCKWeakSolution_zero (hn : 1 ≤ n) (k : ℕ)
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hwi : LocallyIntegrableOn (fun y => 𝔈 n (w y)) U) (hw : IsCKWeakSolution k U w 0)
    {x₀ : EuclideanPoint (n + 1)} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (v y)) (ball x₀ r) ∧ EqOn (ckPointDirac^[k + 1] v) 0 (ball x₀ r) ∧
      (fun y => 𝔈 n (w y)) =ᵐ[volume.restrict (ball x₀ r)] fun y => 𝔈 n (v y) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set r := ε / 5 with hrdef
  have hr : 0 < r := by positivity
  have h4 : closedBall x₀ (4 * r) ⊆ U := (closedBall_subset_ball (by linarith)).trans hball
  set K := closedBall x₀ (3 * r)
  set W := K.indicator (fun y => 𝔈 n (w y)) with hWdef
  have hKU : K ⊆ U := (closedBall_subset_closedBall (by linarith)).trans h4
  have hWi : Integrable W :=
    (hwi.integrableOn_compact_subset hKU (isCompact_closedBall _ _)).integrable_indicator
      measurableSet_closedBall
  have hWw : ∀ y ∈ K, W y = 𝔈 n (w y) := fun y hy => indicator_of_mem hy _
  -- the mollifiers
  let φ : ℕ → ContDiffBump (0 : EuclideanPoint (n + 1)) := fun j =>
    ⟨r / (j + 2) / 2, r / (j + 2), by positivity, half_lt_self (by positivity)⟩
  have hφr : ∀ j, (φ j).rOut ≤ r := fun j =>
    div_le_self hr.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
  have hφ0 : Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) := by
    show Tendsto (fun j : ℕ => r / ((j : ℝ) + 2)) atTop (𝓝 0)
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  set c : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n := fun j =>
    (φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] W with hcdef
  set F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun j y => (𝔈 n).symm (c j y)
  have hFc : ∀ j, (fun y => 𝔈 n (F j y)) = c j := fun j =>
    funext fun y => LinearEquiv.apply_symm_apply _ _
  have hcs : ∀ j, ContDiff ℝ ∞ (c j) := fun j =>
    (φ j).hasCompactSupport_normed.contDiff_convolution_left _ (φ j).contDiff_normed
      hWi.locallyIntegrable
  have hci : ∀ j, Integrable (c j) := fun j =>
    (φ j).integrable_normed.integrable_convolution _ hWi
  set B := ball x₀ r
  have hFD : ∀ j, EqOn (ckPointDirac^[k + 1] (F j)) 0 B := fun j =>
    eqOn_ckPointDirac_iterate_of_isCKWeakSolution k isOpen_ball
      (by rw [hFc]; exact (hcs j).contDiffOn.of_le (by exact_mod_cast le_top))
      (by simpa using continuousOn_const)
      (isCKWeakSolution_convolution k hr h4 hWi hWw hw (φ j) (hφr j))
  -- the reproducing kernel
  obtain ⟨Φ, hΦ, hΦR, -, hmom⟩ :=
    exists_polyharmonicKernel (N := n + 1) (k + 1) (show 0 < r / 4 by positivity)
  obtain ⟨CΦ, hCΦ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r / 4)).exists_bound_of_continuousOn
    hΦ.continuous.continuousOn
  have hΦb : ∀ s, 0 ≤ s → ‖Φ s‖ ≤ max CΦ 0 := fun s hs => by
    by_cases h : s ≤ r / 4
    · exact (hCΦ s ⟨hs, h⟩).trans (le_max_left _ _)
    · rw [hΦR s (le_of_lt (not_le.1 h)), norm_zero]; exact le_max_right _ _
  set B' := ball x₀ (r / 2)
  have hB'B : B' ⊆ B := ball_subset_ball (by linarith)
  have heB : ∀ x ∈ B', euclideanBall x (r / 2) ⊆ B := fun x hx y hy => by
    have hy' : euclideanNorm (y - x) < r / 2 := hy
    rw [mem_ball, dist_eq_norm] at hx ⊢
    calc ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < r / 2 + r / 2 := add_lt_add_of_le_of_lt ((norm_le_euclideanNorm _).trans hy'.le) hx
      _ = r := by ring
  have hrep : ∀ j, ∀ x ∈ B', ∫ y, Φ (euclideanNorm (y - x)) • c j y = c j x := fun j x hx => by
    have := coords_eq_integral_radial_of_ckPointDirac_iterate hn (hΦ.of_le (by norm_cast))
      (by positivity) hΦR hmom isOpen_ball (f := F j) (by rw [hFc]; exact (hcs j).contDiffOn)
      (hFD j) (x := x) (ρ := r / 2) (by linarith) (heB x hx)
    simpa only [F, LinearEquiv.apply_symm_apply] using this
  have hkerI : ∀ j x, Integrable (fun y => Φ (euclideanNorm (y - x)) • c j y) := fun j x => by
    refine Continuous.integrable_of_hasCompactSupport ((hΦ.continuous.comp
      (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))).smul (hcs j).continuous)
      (HasCompactSupport.intro (isCompact_euclideanClosedBall x (r / 4)) fun y hy => ?_)
    have : r / 4 ≤ euclideanNorm (y - x) := by
      by_contra h; exact hy (le_of_lt (not_le.1 h))
    rw [hΦR _ this, zero_smul]
  -- uniform Cauchy on `B'`
  have hL1 := ClassicalAnalysis.tendsto_integral_norm_convolution_sub (μ := volume) hWi hφ0
  have hdiff : ∀ j l, ∀ x ∈ B', ‖c j x - c l x‖ ≤
      max CΦ 0 * ((∫ y, ‖c j y - W y‖) + ∫ y, ‖c l y - W y‖) := fun j l x hx => by
    rw [← hrep j x hx, ← hrep l x hx, ← integral_sub (hkerI j x) (hkerI l x)]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hI1 : Integrable (fun y => ‖c j y - W y‖) := ((hci j).sub hWi).norm
    have hI2 : Integrable (fun y => ‖c l y - W y‖) := ((hci l).sub hWi).norm
    rw [← integral_add hI1 hI2, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
      ((hI1.add hI2).const_mul _) (.of_forall fun y => ?_)
    simp only
    rw [← smul_sub, norm_smul]
    refine mul_le_mul (hΦb _ (euclideanNorm_nonneg _)) ?_ (norm_nonneg _) (le_max_right _ _)
    calc ‖c j y - c l y‖ = ‖(c j y - W y) - (c l y - W y)‖ := by congr 1; abel
      _ ≤ ‖c j y - W y‖ + ‖c l y - W y‖ := norm_sub_le _ _
  have hUC : UniformCauchySeqOn c atTop B' := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro δ hδ
    set D := max CΦ 0 + 1
    have hD : 0 < D := by positivity
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hL1) (δ / (2 * D)) (by positivity)
    refine ⟨N, fun j hj l hl x hx => ?_⟩
    have h1 := hN j hj
    have h2 := hN l hl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at h1 h2
    rw [dist_eq_norm]
    have hsum : 0 ≤ (∫ y, ‖c j y - W y‖) + ∫ y, ‖c l y - W y‖ :=
      add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
    calc ‖c j x - c l x‖ ≤ max CΦ 0 * ((∫ y, ‖c j y - W y‖) + ∫ y, ‖c l y - W y‖) :=
          hdiff j l x hx
      _ ≤ D * ((∫ y, ‖c j y - W y‖) + ∫ y, ‖c l y - W y‖) :=
          mul_le_mul_of_nonneg_right (by linarith) hsum
      _ < D * (δ / (2 * D) + δ / (2 * D)) := by gcongr
      _ = δ := by field_simp; ring
  -- the limit
  have hFeq : (fun i y => 𝔈 n (F i y)) = c := funext hFc
  obtain ⟨v, ⟨hv1, hvD⟩, hlim⟩ := exists_limit_of_uniformCauchySeqOn_ck hn (k := k + 1)
    (isOpen_ball : IsOpen B') (F := F)
    (fun i => ⟨by rw [hFc]; exact (hcs i).contDiffOn.of_le (by exact_mod_cast le_top),
      (hFD i).mono hB'B⟩)
    (fun K' hK' _ => by rw [hFeq]; exact hUC.mono hK')
  have hv : ContDiffOn ℝ ∞ (fun y => 𝔈 n (v y)) B' :=
    contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn isOpen_ball hv1 hvD
  have hB'U : B' ⊆ U := hB'B.trans (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans h4))
  refine ⟨r / 2, by positivity, hB'U, v, hv, hvD, ?_⟩
  -- the limit is `w` at the Lebesgue points of `W`
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
    (φ := φ) hφ0 (K := 2) (Eventually.of_forall fun j => by
      show r / (j + 2) ≤ 2 * (r / (j + 2) / 2); linarith) hWi.locallyIntegrable
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with x hx hxB
  have h1 : Tendsto (fun j => c j x) atTop (𝓝 (𝔈 n (v x))) := by
    have := (hlim 0).tendsto_at hxB
    simpa only [F, LinearEquiv.apply_symm_apply, Function.iterate_zero, id] using this
  have hxK : x ∈ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    (hB'B hxB)
  rw [← hWw x hxK]
  exact tendsto_nhds_unique hx h1

/-! ## Gluing local representatives -/

/-- **Local representatives glue**: if near each point of `U` the function `u` agrees a.e. with a
function of class `C^m` on a ball, it agrees a.e. on `U` with one function of class `C^m` on `U`. -/
theorem exists_contDiffOn_ae_eq_of_forall_ball {m : WithTop ℕ∞} {U : Set (EuclideanPoint (n + 1))}
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hloc : ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧ ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ m (fun y => 𝔈 n (v y)) (ball x r) ∧
        (fun y => 𝔈 n (u y)) =ᵐ[volume.restrict (ball x r)] fun y => 𝔈 n (v y)) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ m (fun y => 𝔈 n (v y)) U ∧ u =ᵐ[volume.restrict U] v := by
  choose! r hr hrU v hv hae using hloc
  have hagree : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ ball x (r x) ∩ ball y (r y), v x z = v y z := by
    intro x hx y hy z hz
    have h1 : (fun y' => 𝔈 n (v x y')) =ᵐ[volume.restrict (ball x (r x) ∩ ball y (r y))]
        fun y' => 𝔈 n (v y y') :=
      ((hae x hx).filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).symm.trans
        ((hae y hy).filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl)))
    exact (𝔈 n).injective (Measure.eqOn_open_of_ae_eq h1 (isOpen_ball.inter isOpen_ball)
      ((hv x hx).continuousOn.mono inter_subset_left)
      ((hv y hy).continuousOn.mono inter_subset_right) hz)
  set V : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun y => v y y
  have hloc' : ∀ x ∈ U, EqOn V (v x) (ball x (r x)) := fun x hx z hz => by
    have hzU : z ∈ U := hrU x hx hz
    exact hagree z hzU x hx z ⟨mem_ball_self (hr z hzU), hz⟩
  refine ⟨V, contDiffOn_of_locally_contDiffOn fun x hx => ⟨ball x (r x), isOpen_ball,
    mem_ball_self (hr x hx), ((hv x hx).mono inter_subset_right).congr fun z hz => by
      rw [hloc' x hx hz.2]⟩, ?_⟩
  obtain ⟨T, hTU, hTc, hTeq⟩ := TopologicalSpace.isOpen_biUnion_countable U
    (fun x => ball x (r x)) fun x _ => isOpen_ball
  have hcover : U = ⋃ x ∈ T, ball x (r x) := by
    rw [hTeq]
    exact Subset.antisymm (fun y hy => mem_iUnion₂.2 ⟨y, hy, mem_ball_self (hr y hy)⟩)
      (iUnion₂_subset fun x hx => hrU x hx)
  rw [hcover, Filter.EventuallyEq, ae_restrict_biUnion_iff _ hTc]
  intro x hxT
  have hx := hTU hxT
  filter_upwards [hae x hx, ae_restrict_mem measurableSet_ball] with z hz hzB
  refine (𝔈 n).injective ?_
  rw [hloc' x hx hzB]
  exact hz

/-! ## [BP82, Theorem 3.8] -/

/-- The Newtonian potential of an integrable density with compact support is locally integrable. -/
theorem locallyIntegrable_coords_ckNewtonianPotential (k : ℕ)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hg : Integrable (fun y => 𝔈 n (g y)))
    (hgc : HasCompactSupport g) :
    LocallyIntegrable (fun x => 𝔈 n (ckNewtonianPotential k g x)) := by
  have hmeas : AEStronglyMeasurable (fun x => 𝔈 n (ckNewtonianPotential k g x)) volume := by
    rw [coords_ckNewtonianPotential_eq_kernelConvolution,
      ClassicalAnalysis.kernelConvolution_eq_convolution]
    exact ((locallyIntegrable_ckPolyFundamentalSolution k).aestronglyMeasurable.convolution_integrand
      (cliffordMulCoord n) hg.aestronglyMeasurable).integral_prod_right'
  have hn := locallyIntegrable_norm_ckNewtonianPotential_rpow k (p := 1) le_rfl
    (by simpa using memLp_one_iff_integrable.2 hg) hgc (r := 1) le_rfl
    (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)
  simp only [Real.rpow_one] at hn
  exact locallyIntegrable_iff.2 fun K hK =>
    (integrable_norm_iff hmeas.restrict).1 (hn.integrableOn_isCompact hK)

/-- `a u` is integrable for `a` continuous with compact support in `Ω` and `u ∈ L¹_loc(Ω)`. -/
theorem integrable_coords_mul_of_locallyIntegrableOn {Ω : Set (EuclideanPoint (n + 1))}
    {a u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (ha : Continuous (fun y => 𝔈 n (a y)))
    (hac : HasCompactSupport a) (haΩ : tsupport a ⊆ Ω)
    (hu : LocallyIntegrableOn (fun y => 𝔈 n (u y)) Ω) :
    Integrable (fun x => 𝔈 n (a x * u x)) := by
  set M := cliffordMulCoord n
  have hK : IntegrableOn (fun y => 𝔈 n (u y)) (tsupport a) :=
    hu.integrableOn_compact_subset haΩ hac
  obtain ⟨Ca, hCa⟩ := ha.bounded_above_of_compact_support (hac.comp_left (map_zero _))
  have he : (fun x => 𝔈 n (a x * u x)) = fun x => M (𝔈 n (a x)) (𝔈 n (u x)) :=
    funext fun x => (cliffordMulCoord_apply _ _).symm
  rw [he]
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport a) ?_ fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport hx, map_zero, map_zero, zero_apply]
  refine Integrable.mono' (hK.norm.const_mul (‖M‖ * Ca))
    (M.aestronglyMeasurable_comp₂ ha.aestronglyMeasurable hK.aestronglyMeasurable)
    (.of_forall fun x => ?_)
  calc ‖M (𝔈 n (a x)) (𝔈 n (u x))‖ ≤ ‖M‖ * ‖𝔈 n (a x)‖ * ‖𝔈 n (u x)‖ := M.le_opNorm₂ _ _
    _ ≤ ‖M‖ * Ca * ‖𝔈 n (u x)‖ := by gcongr; exact hCa x

/-- `χf` is integrable for `f ∈ L¹_loc(Ω)` and a bump `χ` supported in `Ω`. -/
theorem integrable_coords_smul_of_locallyIntegrableOn {x₀ : EuclideanPoint (n + 1)}
    (χ : ContDiffBump x₀) {Ω : Set (EuclideanPoint (n + 1))} (hχΩ : tsupport χ ⊆ Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) :
    Integrable (fun z => 𝔈 n ((χ z : ℝ) • f z)) := by
  have hK := hf.integrableOn_compact_subset hχΩ χ.hasCompactSupport
  have he : (fun z => 𝔈 n ((χ z : ℝ) • f z)) = fun z => (χ z : ℝ) • 𝔈 n (f z) :=
    funext fun z => map_smul _ _ _
  rw [he]
  refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport χ) ?_ fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  refine hK.norm.mono' (χ.continuous.aestronglyMeasurable.smul hK.aestronglyMeasurable)
    (.of_forall fun z => ?_)
  rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one

/-- **Near each point a weak solution is a Newtonian potential plus a smooth function**: with a
bump `χ` supported in `Ω`, `u = E ∗ (χf) + v` a.e. on a ball, `v` smooth. -/
theorem exists_ball_ae_eq_ckNewtonianPotential_add (hn : 1 ≤ n) (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f)
    {x₀ : EuclideanPoint (n + 1)} (hx₀ : x₀ ∈ Ω) :
    ∃ χ : ContDiffBump x₀, tsupport χ ⊆ Ω ∧ ∃ r > 0, ball x₀ r ⊆ Ω ∧
      ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        ContDiffOn ℝ ∞ (fun y => 𝔈 n (v y)) (ball x₀ r) ∧
        (fun y => 𝔈 n (u y)) =ᵐ[volume.restrict (ball x₀ r)] fun y =>
          𝔈 n (ckNewtonianPotential k (fun z => (χ z : ℝ) • f z) y) + 𝔈 n (v y) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hχΩ : tsupport χ ⊆ Ω := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_ball (by show ε / 2 < ε; linarith)).trans hball
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun z => (χ z : ℝ) • f z with hgdef
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
  have hgi : Integrable (fun z => 𝔈 n (g z)) := integrable_coords_smul_of_locallyIntegrableOn χ hχΩ hf
  set P := ckNewtonianPotential k g
  have hPi := locallyIntegrable_coords_ckNewtonianPotential k hgi hgc
  have hPw := isCKWeakSolution_ckNewtonianPotential k hgi hgc
  set B₀ := ball x₀ (ε / 4)
  have hB₀Ω : B₀ ⊆ Ω := (ball_subset_ball (by linarith)).trans hball
  have hχ1 : ∀ z ∈ B₀, χ z = 1 := fun z hz => χ.one_of_mem_closedBall (ball_subset_closedBall hz)
  set w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun y => u y - P y with hwdef
  have hww : IsCKWeakSolution k B₀ w 0 := by
    intro ψ hψ hψc hψB
    simp only [Pi.zero_apply, mul_zero, map_zero, integral_zero, smul_zero]
    have hDc : Continuous (fun y => 𝔈 n ((ckPointRightDirac^[k + 1] ψ) y)) := by
      have := contDiffOn_ckPointRightDirac_iterate (m := 0) (k + 1) isOpen_univ
        (by simpa using hψ.contDiffOn)
      exact continuousOn_univ.1 this.continuousOn
    have hDsupp := tsupport_ckPointRightDirac_iterate_subset (k + 1) ψ
    have hDcs : HasCompactSupport (ckPointRightDirac^[k + 1] ψ) :=
      hψc.mono' ((subset_tsupport _).trans hDsupp)
    have hI1 := integrable_coords_mul_of_locallyIntegrableOn hDc hDcs
      (hDsupp.trans (hψB.trans hB₀Ω)) hu
    have hI2 := integrable_coords_mul_of_locallyIntegrableOn hDc hDcs (subset_univ _)
      (hPi.locallyIntegrableOn univ)
    simp only [w, mul_sub, map_sub]
    rw [integral_sub hI1 hI2, hw ψ hψ hψc (hψB.trans hB₀Ω), hPw ψ hψ hψc (subset_univ _),
      ← smul_sub]
    convert smul_zero ((-1 : ℝ) ^ (k + 1)) using 2
    rw [sub_eq_zero]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ tsupport ψ
    · simp [g, hχ1 x (hψB hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hwc : (fun y => 𝔈 n (w y)) = fun y => 𝔈 n (u y) - 𝔈 n (P y) :=
    funext fun y => map_sub _ _ _
  have hwi : LocallyIntegrableOn (fun y => 𝔈 n (w y)) B₀ := by
    rw [hwc]; exact (hu.mono_set hB₀Ω).sub (hPi.locallyIntegrableOn _)
  obtain ⟨r, hr, hrB, v, hv, -, hae⟩ := exists_ball_ae_eq_of_isCKWeakSolution_zero hn k isOpen_ball
    hwi hww (mem_ball_self (by positivity))
  refine ⟨χ, hχΩ, r, hr, hrB.trans hB₀Ω, v, hv, ?_⟩
  filter_upwards [hae] with y hy
  rw [← hy, hwdef, map_sub]
  abel

/-- **[BP82, Theorem 3.8]**, `n ≥ 1`: a locally integrable weak solution `u` of `D^{k+1}u = f` in
`Ω`, `f` locally integrable, has `|u|^q ∈ L¹_loc(Ω)` for `1 ≤ q`, `q(n − k) < n + 1`. -/
theorem locallyIntegrableOn_norm_rpow_of_isCKWeakSolution (hn : 1 ≤ n) (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f)
    {q : ℝ} (hq : 1 ≤ q) (hqk : q * (n - k) < n + 1) :
    LocallyIntegrableOn (fun x => ‖𝔈 n (u x)‖ ^ q) Ω := by
  intro x₀ hx₀
  obtain ⟨χ, hχΩ, r, hr, hrΩ, v, hv, hae⟩ :=
    exists_ball_ae_eq_ckNewtonianPotential_add hn k hΩ hu hf hw hx₀
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun z => (χ z : ℝ) • f z
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
  have hgi : Integrable (fun z => 𝔈 n (g z)) := integrable_coords_smul_of_locallyIntegrableOn χ hχΩ hf
  have hPq := locallyIntegrable_norm_ckNewtonianPotential_rpow k (p := 1) le_rfl
    (by simpa using memLp_one_iff_integrable.2 hgi) hgc (r := q) hq (by linarith)
  set S := closedBall x₀ (r / 2)
  have hSB : S ⊆ ball x₀ r := closedBall_subset_ball (by linarith)
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hq0 : 0 ≤ q := by linarith
  refine ⟨S, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ (by positivity)), ?_⟩
  have hvS : IntegrableOn (fun x => ‖𝔈 n (v x)‖ ^ q) S :=
    ((hv.continuousOn.mono hSB).norm.rpow_const fun _ _ => Or.inr hq0).integrableOn_compact hSc
  have hPS := hPq.integrableOn_isCompact hSc
  have huS := hu.integrableOn_compact_subset (hSB.trans hrΩ) hSc
  refine Integrable.mono' ((hPS.add hvS).const_mul (2 ^ q))
    ((Real.continuous_rpow_const hq0).comp_aestronglyMeasurable huS.aestronglyMeasurable.norm)
    ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSB hae] with x hx
  rw [Real.norm_of_nonneg (by positivity), hx]
  calc ‖𝔈 n (ckNewtonianPotential k g x) + 𝔈 n (v x)‖ ^ q
      ≤ (‖𝔈 n (ckNewtonianPotential k g x)‖ + ‖𝔈 n (v x)‖) ^ q :=
        Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hq0
    _ ≤ 2 ^ q * (‖𝔈 n (ckNewtonianPotential k g x)‖ ^ q + ‖𝔈 n (v x)‖ ^ q) :=
        add_rpow_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hq0

/-- `χf` is of class `C^r` for `f ∈ C^r(Ω)` and a bump `χ` supported in `Ω`. -/
theorem contDiff_coords_bump_smul {x₀ : EuclideanPoint (n + 1)} (χ : ContDiffBump x₀)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hχΩ : tsupport χ ⊆ Ω) {m : ℕ∞}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ m (fun x => 𝔈 n (f x)) Ω) :
    ContDiff ℝ m (fun y => 𝔈 n ((χ y : ℝ) • f y)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · simp only [map_smul]
    exact χ.contDiff.contDiffAt.smul (hf.contDiffAt (hΩ.mem_nhds hy))
  · have hy' : y ∉ tsupport χ := fun h => hy (hχΩ h)
    have : (fun y => 𝔈 n ((χ y : ℝ) • f y)) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy'] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

/-- **[BP82, Theorem 3.8 (i)]**, `n ≥ 1`: if moreover `f` is locally essentially bounded, `u` agrees a.e.
with a function of class `C^k` in `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_isCKWeakSolution_bounded (hn : 1 ≤ n) (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω)
    (hfb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᵐ x ∂volume.restrict K, ‖𝔈 n (f x)‖ ≤ C)
    (hw : IsCKWeakSolution k Ω u f) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ k (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  refine exists_contDiffOn_ae_eq_of_forall_ball fun x₀ hx₀ => ?_
  obtain ⟨χ, hχΩ, r, hr, hrΩ, v, hv, hae⟩ :=
    exists_ball_ae_eq_ckNewtonianPotential_add hn k hΩ hu hf hw hx₀
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun z => (χ z : ℝ) • f z
  have hgc : HasCompactSupport g := χ.hasCompactSupport.smul_right
  have hgi : Integrable (fun z => 𝔈 n (g z)) := integrable_coords_smul_of_locallyIntegrableOn χ hχΩ hf
  obtain ⟨C, hC⟩ := hfb (tsupport χ) hχΩ χ.hasCompactSupport
  have hgb : MemLp (fun z => 𝔈 n (g z)) ⊤ := by
    refine memLp_top_of_bound hgi.aestronglyMeasurable (max C 0) ?_
    filter_upwards [(ae_restrict_iff' (isClosed_tsupport _).measurableSet).1 hC] with z hz
    by_cases hzK : z ∈ tsupport χ
    · simp only [g, map_smul, norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans ((hz hzK).trans (le_max_left _ _))
    · simp [g, image_eq_zero_of_notMem_tsupport hzK]
  have hP := contDiff_ckNewtonianPotential_of_memLp_top hn k hgb hgc
  refine ⟨r, hr, hrΩ, fun y => ckNewtonianPotential k g y + v y, ?_, ?_⟩
  · simp only [map_add]
    exact hP.contDiffOn.add (hv.of_le (by exact_mod_cast le_top))
  · filter_upwards [hae] with y hy
    rw [hy, map_add]

/-- **[BP82, Theorem 3.8 (ii)]**, `n ≥ 1`: if `f ∈ C^r(Ω)`, `u` agrees a.e. with a function of class
`C^{r+k}` in `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_isCKWeakSolution_of_contDiffOn (hn : 1 ≤ n) (k r : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : ContDiffOn ℝ r (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ (r + k : ℕ) (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  refine exists_contDiffOn_ae_eq_of_forall_ball fun x₀ hx₀ => ?_
  have hfi : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω :=
    hf.continuousOn.locallyIntegrableOn hΩ.measurableSet
  obtain ⟨χ, hχΩ, ρ, hρ, hρΩ, v, hv, hae⟩ :=
    exists_ball_ae_eq_ckNewtonianPotential_add hn k hΩ hu hfi hw hx₀
  have hg := contDiff_coords_bump_smul χ hΩ hχΩ hf
  have hP := contDiff_ckNewtonianPotential_of_contDiff hn k r hg χ.hasCompactSupport.smul_right
  refine ⟨ρ, hρ, hρΩ, fun y => ckNewtonianPotential k (fun z => (χ z : ℝ) • f z) y + v y, ?_, ?_⟩
  · simp only [map_add]
    rw [Nat.add_comm r k]
    exact hP.contDiffOn.add (hv.of_le (by exact_mod_cast le_top))
  · filter_upwards [hae] with y hy
    rw [hy, map_add]

/-- **[BP82, Theorem 3.8 (iii)]**, `n ≥ 1`: if `f ∈ C^∞(Ω)`, `u` agrees a.e. with a function of class
`C^∞` in `Ω`. -/
theorem exists_contDiffOn_ae_eq_of_isCKWeakSolution_of_contDiffOn_infty (hn : 1 ≤ n) (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : ContDiffOn ℝ ∞ (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v := by
  refine exists_contDiffOn_ae_eq_of_forall_ball fun x₀ hx₀ => ?_
  have hfi : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω :=
    hf.continuousOn.locallyIntegrableOn hΩ.measurableSet
  obtain ⟨χ, hχΩ, ρ, hρ, hρΩ, v, hv, hae⟩ :=
    exists_ball_ae_eq_ckNewtonianPotential_add hn k hΩ hu hfi hw hx₀
  have hP : ContDiff ℝ ∞ (fun x => 𝔈 n (ckNewtonianPotential k (fun z => (χ z : ℝ) • f z) x)) :=
    contDiff_infty.2 fun m => (contDiff_ckNewtonianPotential_of_contDiff hn k m
      (contDiff_coords_bump_smul χ hΩ hχΩ (hf.of_le (by exact_mod_cast le_top)))
      χ.hasCompactSupport.smul_right).of_le (by exact_mod_cast Nat.le_add_left m k)
  refine ⟨ρ, hρ, hρΩ, fun y => ckNewtonianPotential k (fun z => (χ z : ℝ) • f z) y + v y, ?_, ?_⟩
  · simp only [map_add]
    exact hP.contDiffOn.add hv
  · filter_upwards [hae] with y hy
    rw [hy, map_add]

end CliffordAnalysis
