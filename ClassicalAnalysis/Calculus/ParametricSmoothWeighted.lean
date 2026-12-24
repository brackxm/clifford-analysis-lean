/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.ParametricSmooth

/-!
# Smoothness of parametric integrals against an integrable weight

For a kernel `K` that is `C^∞` on an open `W ⊆ H × P`, `H` finite dimensional, a weight `w`
integrable for `μ` and vanishing off a compact `S`, and a continuous bilinear `B`, the integral
`x ↦ ∫ B(K(x, y), w(y)) dμ(y)` is `C^∞` on every open `U` with `U × S ⊆ W`
(`contDiffOn_integral_clm_apply`), and it is differentiated under the integral,
`∂ᵥ ∫ B(K(x, y), w(y)) dμ(y) = ∫ B(∂ᵥK(x, y), w(y)) dμ(y)`
(`hasFDerivAt_integral_clm_apply`, `fderiv_integral_clm_apply_apply`).  The kernel and its
derivative are bounded on `B̄(x₀, ε) × S`, compact, so `‖B‖ C ‖w‖` dominates; the induction is that
of `ParametricSmooth.lean`, each directional derivative being an integral of the same kind.
Used for the Newtonian potential [BP82, Property 1].
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace ClassicalAnalysis

variable {H P E F G : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [OpensMeasurableSpace P]
  [SecondCountableTopology P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure P}
  {K : H × P → E} {W : Set (H × P)} {S : Set P} {w : P → F} {U : Set H}

omit [NormedSpace ℝ P] [MeasurableSpace P] [OpensMeasurableSpace P] [SecondCountableTopology P] in
/-- A function continuous on `W` is bounded on `B̄(x₀, ε) × S ⊆ W`, `S` compact. -/
theorem exists_bound_closedBall_prod {L : Type*} [NormedAddCommGroup L] {k : H × P → L}
    (hk : ContinuousOn k W) (hS : IsCompact S) {x₀ : H} {ε : ℝ}
    (hsub : ∀ x ∈ closedBall x₀ ε, ∀ y ∈ S, (x, y) ∈ W) :
    ∃ C, ∀ x ∈ closedBall x₀ ε, ∀ y ∈ S, ‖k (x, y)‖ ≤ C := by
  have : ProperSpace H := FiniteDimensional.proper ℝ H
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x₀ ε).prod hS).exists_bound_of_continuousOn
    (hk.mono fun q hq => hsub q.1 hq.1 q.2 hq.2)
  exact ⟨C, fun x hx y hy => hC (x, y) ⟨hx, hy⟩⟩

omit [NormedSpace ℝ H] [FiniteDimensional ℝ H] [NormedSpace ℝ P] [NormedSpace ℝ F] in
/-- `y ↦ g(k(x, y), w(y))` is a.e.-strongly measurable for `k` continuous on `W ⊇ {x} × S`, `g`
continuous with `g(a, 0) = 0`, and `w` vanishing off the compact `S`. -/
theorem aestronglyMeasurable_comp_weight {L M : Type*} [NormedAddCommGroup L]
    [NormedAddCommGroup M] {k : H × P → L} (hk : ContinuousOn k W) (hS : IsCompact S)
    (hw : AEStronglyMeasurable w μ) (hwS : ∀ y ∉ S, w y = 0) {g : L → F → M}
    (hg : Continuous (Function.uncurry g)) (hg0 : ∀ a, g a 0 = 0) {x : H}
    (hx : ∀ y ∈ S, (x, y) ∈ W) : AEStronglyMeasurable (fun y => g (k (x, y)) (w y)) μ := by
  have hSm : MeasurableSet S := hS.isClosed.measurableSet
  have heq : (fun y => g (k (x, y)) (w y)) = S.indicator (fun y => g (k (x, y)) (w y)) := by
    funext y
    by_cases hy : y ∈ S
    · simp [hy]
    · simp [hy, hwS y hy, hg0]
  rw [heq, aestronglyMeasurable_indicator_iff hSm]
  have hc : ContinuousOn (fun y => k (x, y)) S := hk.comp (by fun_prop) fun y hy => hx y hy
  exact hg.comp_aestronglyMeasurable₂ (hc.aestronglyMeasurable hSm) hw.restrict

/-- **Differentiation under the integral against an integrable weight**, for a kernel of class
`C¹` on `W`. -/
theorem hasFDerivAt_integral_clm_apply_of_contDiffOn_one (hW : IsOpen W)
    (hK : ContDiffOn ℝ 1 K W)
    (hS : IsCompact S) (hw : Integrable w μ) (hwS : ∀ y ∉ S, w y = 0) (B : E →L[ℝ] F →L[ℝ] G)
    (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ y ∈ S, (x, y) ∈ W) {x₀ : H} (hx₀ : x₀ ∈ U) :
    Integrable (fun y => (B.flip (w y)).comp ((fderiv ℝ K (x₀, y)).comp
      (ContinuousLinearMap.inl ℝ H P))) μ ∧
    HasFDerivAt (fun x => ∫ y, B (K (x, y)) (w y) ∂μ)
      (∫ y, (B.flip (w y)).comp ((fderiv ℝ K (x₀, y)).comp (ContinuousLinearMap.inl ℝ H P)) ∂μ)
      x₀ := by
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  have hsub : closedBall x₀ (ε / 2) ⊆ U := (closedBall_subset_ball (half_lt_self hε)).trans hεU
  have hK1 : ContinuousOn (fderiv ℝ K) W := hK.continuousOn_fderiv_of_isOpen hW (by simp)
  have hsubW : ∀ x ∈ closedBall x₀ (ε / 2), ∀ y ∈ S, (x, y) ∈ W := fun x hx y hy =>
    hUW x (hsub hx) y hy
  obtain ⟨C, hC⟩ := exists_bound_closedBall_prod hK1 hS hsubW
  obtain ⟨C₀, hC₀⟩ := exists_bound_closedBall_prod hK.continuousOn hS hsubW
  set F' : H → P → H →L[ℝ] G := fun x y =>
    (B.flip (w y)).comp ((fderiv ℝ K (x, y)).comp (ContinuousLinearMap.inl ℝ H P))
  have hg' : Continuous (Function.uncurry fun (L : H × P →L[ℝ] E) (v : F) =>
      (B.flip v).comp (L.comp (ContinuousLinearMap.inl ℝ H P))) := by
    refine (B.flip.continuous.comp continuous_snd).clm_comp ?_
    exact ((ContinuousLinearMap.compL ℝ H (H × P) E).flip (ContinuousLinearMap.inl ℝ H P)).continuous.comp
      continuous_fst
  have hmeasF : ∀ x ∈ U, AEStronglyMeasurable (fun y => B (K (x, y)) (w y)) μ := fun x hx =>
    aestronglyMeasurable_comp_weight hK.continuousOn hS hw.1 hwS (g := fun a v => B a v)
      B.continuous₂ (fun a => map_zero _) (hUW x hx)
  have hmeasF' : AEStronglyMeasurable (F' x₀) μ :=
    aestronglyMeasurable_comp_weight hK1 hS hw.1 hwS hg' (fun L => by simp) (hUW x₀ hx₀)
  have hbound : ∀ y, ∀ x ∈ closedBall x₀ (ε / 2), ‖F' x y‖ ≤ ‖B‖ * (C * ‖w y‖) := by
    intro y x hx
    by_cases hy : y ∈ S
    · calc ‖F' x y‖ ≤ ‖B.flip (w y)‖ * ‖(fderiv ℝ K (x, y)).comp (ContinuousLinearMap.inl ℝ H P)‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖B‖ * ‖w y‖) * C := by
            gcongr
            · calc ‖B.flip (w y)‖ ≤ ‖B.flip‖ * ‖w y‖ := B.flip.le_opNorm _
                _ = ‖B‖ * ‖w y‖ := by rw [ContinuousLinearMap.opNorm_flip]
            · calc ‖(fderiv ℝ K (x, y)).comp (ContinuousLinearMap.inl ℝ H P)‖
                  ≤ ‖fderiv ℝ K (x, y)‖ * ‖ContinuousLinearMap.inl ℝ H P‖ :=
                    ContinuousLinearMap.opNorm_comp_le _ _
                _ ≤ C * 1 := by
                    gcongr
                    · exact (norm_nonneg _).trans (hC x hx y hy)
                    · exact hC x hx y hy
                    · exact ContinuousLinearMap.norm_inl_le_one ℝ H P
                _ = C := mul_one C
        _ = ‖B‖ * (C * ‖w y‖) := by ring
    · simp only [F', hwS y hy, map_zero, ContinuousLinearMap.zero_comp, norm_zero, mul_zero]
      exact le_rfl
  have hbi : Integrable (fun y => ‖B‖ * (C * ‖w y‖)) μ := (hw.norm.const_mul C).const_mul ‖B‖
  refine ⟨hbi.mono' hmeasF' (ae_of_all _ fun y => hbound y x₀ (mem_closedBall_self (by positivity))),
    ?_⟩
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F') (s := ball x₀ (ε / 2))
    (bound := fun y => ‖B‖ * (C * ‖w y‖)) (ball_mem_nhds x₀ (half_pos hε)) ?_ ?_ hmeasF' ?_ hbi ?_
  · filter_upwards [hU.mem_nhds hx₀] with x hx using hmeasF x hx
  · refine Integrable.mono' ((hw.norm.const_mul C₀).const_mul ‖B‖) (hmeasF x₀ hx₀)
      (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ S
    · calc ‖B (K (x₀, y)) (w y)‖ ≤ ‖B (K (x₀, y))‖ * ‖w y‖ := (B (K (x₀, y))).le_opNorm _
        _ ≤ (‖B‖ * ‖K (x₀, y)‖) * ‖w y‖ := by gcongr; exact B.le_opNorm _
        _ ≤ (‖B‖ * C₀) * ‖w y‖ := by
            gcongr; exact hC₀ x₀ (mem_closedBall_self (by positivity)) y hy
        _ = ‖B‖ * (C₀ * ‖w y‖) := by ring
    · simp only [hwS y hy, map_zero, norm_zero, mul_zero]
      exact le_rfl
  · exact ae_of_all _ fun y x hx => hbound y x (ball_subset_closedBall hx)
  · refine ae_of_all _ fun y x hx => ?_
    by_cases hy : y ∈ S
    · have hxy := hsubW x (ball_subset_closedBall hx) y hy
      have hd : HasFDerivAt K (fderiv ℝ K (x, y)) (x, y) :=
        ((hK.contDiffAt (hW.mem_nhds hxy)).differentiableAt (by simp)).hasFDerivAt
      have hl : HasFDerivAt (fun x' : H => (x', y)) (ContinuousLinearMap.inl ℝ H P) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const y x)
      exact (B.flip (w y)).hasFDerivAt.comp x (hd.comp x hl)
    · simp only [F', hwS y hy, map_zero, ContinuousLinearMap.zero_comp]
      exact hasFDerivAt_const 0 x

/-- **Differentiation under the integral against an integrable weight.** -/
theorem hasFDerivAt_integral_clm_apply (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W)
    (hS : IsCompact S) (hw : Integrable w μ) (hwS : ∀ y ∉ S, w y = 0) (B : E →L[ℝ] F →L[ℝ] G)
    (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ y ∈ S, (x, y) ∈ W) {x₀ : H} (hx₀ : x₀ ∈ U) :
    Integrable (fun y => (B.flip (w y)).comp ((fderiv ℝ K (x₀, y)).comp
      (ContinuousLinearMap.inl ℝ H P))) μ ∧
    HasFDerivAt (fun x => ∫ y, B (K (x, y)) (w y) ∂μ)
      (∫ y, (B.flip (w y)).comp ((fderiv ℝ K (x₀, y)).comp (ContinuousLinearMap.inl ℝ H P)) ∂μ)
      x₀ :=
  hasFDerivAt_integral_clm_apply_of_contDiffOn_one hW (hK.of_le (by simp)) hS hw hwS B hU hUW hx₀

/-- **The directional derivative under the integral**:
`∂ᵥ ∫ B(K(x, y), w(y)) dμ(y) = ∫ B(DK(x, y)(v, 0), w(y)) dμ(y)`. -/
theorem fderiv_integral_clm_apply_apply (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W)
    (hS : IsCompact S) (hw : Integrable w μ) (hwS : ∀ y ∉ S, w y = 0) (B : E →L[ℝ] F →L[ℝ] G)
    (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ y ∈ S, (x, y) ∈ W) {x : H} (hx : x ∈ U) (v : H) :
    fderiv ℝ (fun x => ∫ y, B (K (x, y)) (w y) ∂μ) x v =
      ∫ y, B (fderiv ℝ K (x, y) (v, 0)) (w y) ∂μ := by
  obtain ⟨hint, hD⟩ := hasFDerivAt_integral_clm_apply hW hK hS hw hwS B hU hUW hx
  rw [hD.fderiv, ContinuousLinearMap.integral_apply hint]
  simp

/-- **Smoothness under the integral against an integrable weight**: `x ↦ ∫ B(K(x, y), w(y)) dμ(y)`
is `C^∞` on `U`. -/
theorem contDiffOn_integral_clm_apply (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W)
    (hS : IsCompact S) (hw : Integrable w μ) (hwS : ∀ y ∉ S, w y = 0) (B : E →L[ℝ] F →L[ℝ] G)
    (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ y ∈ S, (x, y) ∈ W) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, B (K (x, y)) (w y) ∂μ) U := by
  rw [contDiffOn_infty]
  intro N
  induction N generalizing K with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx =>
      (hasFDerivAt_integral_clm_apply hW hK hS hw hwS B hU hUW hx).2.continuousAt.continuousWithinAt
  | succ N ih =>
    have hD := fun x (hx : x ∈ U) => (hasFDerivAt_integral_clm_apply hW hK hS hw hwS B hU hUW hx).2
    refine contDiffOn_succ_of_fderiv_apply
      (fun x hx => (hD x hx).differentiableAt.differentiableWithinAt)
      (fun h => absurd h (by exact_mod_cast (WithTop.natCast_ne_top N))) fun v => ?_
    have hKv : ContDiffOn ℝ ∞ (fun q => fderiv ℝ K q (v, 0)) W :=
      (hK.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
    refine (ih hKv).congr fun x hx => ?_
    rw [fderivWithin_of_isOpen hU hx]
    exact fderiv_integral_clm_apply_apply hW hK hS hw hwS B hU hUW hx v

end ClassicalAnalysis
