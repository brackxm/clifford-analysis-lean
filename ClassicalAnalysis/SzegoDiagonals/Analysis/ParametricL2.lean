/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Variation.ReproducingDifferentiation
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

@[expose] public section

/-!
# Jointly smooth kernels give norm-smooth L² families

On a compact sampling space, continuity of the joint derivative is uniform.
The mean-value estimate therefore proves differentiability in the sup norm
of continuous functions. Finite-dimensional parameter differentiation then
gives all finite orders, followed by smoothness. The continuous embedding
`ContinuousMap.toLp` transfers the result to the genuine L² norm.
-/

noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis.SzegoDiagonals.ExistingParametricL2

open ReproducingDifferentiation

variable {α H Q E : Type*} [TopologicalSpace α] [CompactSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Exchange continuous boundary dependence and linear parameter dependence. -/
def flipCM (D : C(α, H →L[ℝ] E)) : H →L[ℝ] C(α, E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun a => D a v, D.continuous.clm_apply continuous_const⟩
      map_add' := fun v w => by ext a; simp
      map_smul' := fun c v => by ext a; simp }
    ‖D‖ (by
      intro v
      apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg D) (norm_nonneg v))).2
      intro a
      exact ((D a).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm a) (norm_nonneg v)))

theorem flipCM_apply (D : C(α, H →L[ℝ] E)) (v : H) (a : α) :
    flipCM D v a = D a v := rfl

/-- Pointwise derivatives with a sup-norm continuous derivative family are
actual Fréchet derivatives of the continuous-function-valued map. -/
theorem hasFDerivAt_cm {F : H → C(α, E)} {D : H → C(α, H →L[ℝ] E)}
    {U : Set H} (hU : IsOpen U) {x : H} (hx : x ∈ U)
    (hpoint : ∀ y ∈ U, ∀ a, HasFDerivAt (fun z => F z a) (D y a) y)
    (hD : ContinuousAt D x) : HasFDerivAt F (flipCM (D x)) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hev : {y | y ∈ U ∧ ‖D y - D x‖ < ε} ∈ 𝓝 x := by
    have hnorm : Continuous (fun z : C(α, H →L[ℝ] E) => ‖z‖) :=
      @continuous_norm C(α, H →L[ℝ] E) inferInstance
    have hc : ContinuousAt (fun y => ‖D y - D x‖) x :=
      hnorm.continuousAt.comp (hD.sub continuousAt_const)
    have hzero : ‖(0 : C(α, H →L[ℝ] E))‖ = 0 :=
      @norm_zero C(α, H →L[ℝ] E) inferInstance
    have h := hc.eventually (Iio_mem_nhds (show ‖D x - D x‖ < ε by
      rw [sub_self, hzero]
      exact hε))
    filter_upwards [hU.mem_nhds hx, h] with y hy hDy
    exact ⟨hy, hDy⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hev
  filter_upwards [ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg _))).2
  intro a
  simp only [ContinuousMap.sub_apply, flipCM_apply]
  have hd : ∀ z ∈ ball x δ,
      HasFDerivWithinAt (fun z => F z a - D x a (z - x))
        (D z a - D x a) (ball x δ) z := by
    intro z hz
    have hlin := (D x a).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x)
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq, Pi.sub_def] using
      ((hpoint z (hball hz).1 a).sub hlin).hasFDerivWithinAt
  have hb : ∀ z ∈ ball x δ, ‖D z a - D x a‖ ≤ ε := by
    intro z hz
    exact ((D z - D x).norm_coe_le_norm a).trans (hball hz).2.le
  have hm := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hb
    (convex_ball x δ) (mem_ball_self hδ) hy
  simpa only [sub_self, map_zero, sub_zero, sub_right_comm] using hm

/-- Globally defined continuous-function family; outside the region of
continuity its value is zero. Every theorem uses its actual values on `U`. -/
def kernelCM (K : H × Q → E) (j : α → Q) (x : H) : C(α, E) :=
  ContinuousMap.mkD (fun a => K (x, j a)) 0

omit [CompactSpace α] [NormedSpace ℝ H] [NormedSpace ℝ Q] [NormedSpace ℝ E] in
theorem kernelCM_apply {K : H × Q → E} {j : α → Q} {W : Set (H × Q)}
    (hK : ContinuousOn K W) (hj : Continuous j) {x : H}
    (hx : ∀ a, (x, j a) ∈ W) (a : α) : kernelCM K j x a = K (x, j a) := by
  apply ContinuousMap.mkD_apply_of_continuous
  exact hK.comp_continuous (continuous_const.prodMk hj) hx

omit [CompactSpace α] [NormedSpace ℝ H] [NormedSpace ℝ Q] [NormedSpace ℝ E] in
theorem continuousOn_kernelCM {K : H × Q → E} {j : α → Q} {W : Set (H × Q)}
    (hK : ContinuousOn K W) (hj : Continuous j) {U : Set H}
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) :
    ContinuousOn (kernelCM K j) U := by
  apply ContinuousMap.continuousOn_mkD_of_uncurry
  exact hK.comp (continuous_fst.prodMk (hj.comp continuous_snd)).continuousOn
    (fun z hz => hUW z.1 hz.1 z.2)

/-- The partial derivative of `K` in the parameter variable at `z`. -/
def parameterDerivative (K : H × Q → E) (z : H × Q) : H →L[ℝ] E :=
  (fderiv ℝ K z).comp (ContinuousLinearMap.inl ℝ H Q)

theorem continuousOn_parameterDerivative {K : H × Q → E} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ 1 K W) :
    ContinuousOn (parameterDerivative K) W :=
  (hK.continuousOn_fderiv_of_isOpen hW le_rfl).clm_comp continuousOn_const

theorem hasFDerivAt_kernelCM {K : H × Q → E} {j : α → Q} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ 1 K W) (hj : Continuous j)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W)
    {x : H} (hx : x ∈ U) :
    HasFDerivAt (kernelCM K j)
      (flipCM (kernelCM (parameterDerivative K) j x)) x := by
  apply hasFDerivAt_cm hU hx
  · intro y hy a
    have hd := ((hK.contDiffAt (hW.mem_nhds (hUW y hy a))).differentiableAt (by simp)).hasFDerivAt
    have hp := hd.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y (j a))
    have heq : (fun z => kernelCM K j z a) =ᶠ[𝓝 y] (fun z => K (z, j a)) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact kernelCM_apply hK.continuousOn hj (hUW z hz) a
    rw [kernelCM_apply (continuousOn_parameterDerivative hW hK) hj (hUW y hy)]
    exact hp.congr_of_eventuallyEq heq
  · exact (continuousOn_kernelCM (continuousOn_parameterDerivative hW hK) hj hUW).continuousAt
      (hU.mem_nhds hx)

theorem fderiv_kernelCM_apply {K : H × Q → E} {j : α → Q} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ 1 K W) (hj : Continuous j)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W)
    {x : H} (hx : x ∈ U) (v : H) (a : α) :
    fderiv ℝ (kernelCM K j) x v a = fderiv ℝ K (x, j a) (v, 0) := by
  rw [(hasFDerivAt_kernelCM hW hK hj hU hUW hx).fderiv, flipCM_apply,
    kernelCM_apply (continuousOn_parameterDerivative hW hK) hj (hUW x hx)]
  rfl

section HigherRegularity

variable [FiniteDimensional ℝ H]

/-- Joint finite smoothness implies smoothness in the sup norm. The only
regularity required of the map sampling the compact space is continuity. -/
theorem contDiffOn_kernelCM (k : ℕ) {K : H × Q → E} {j : α → Q}
    {W : Set (H × Q)} (hW : IsOpen W) (hK : ContDiffOn ℝ k K W)
    (hj : Continuous j) {U : Set H} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) :
    ContDiffOn ℝ k (kernelCM K j) U := by
  induction k generalizing K with
  | zero =>
    exact contDiffOn_zero.2 (continuousOn_kernelCM hK.continuousOn hj hUW)
  | succ k ih =>
    have hK1 : ContDiffOn ℝ 1 K W := hK.of_le (by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le k))
    have hd : ∀ x ∈ U, HasFDerivAt (kernelCM K j)
        (flipCM (kernelCM (parameterDerivative K) j x)) x :=
      fun x hx => hasFDerivAt_kernelCM hW hK1 hj hU hUW hx
    rw [show ((k + 1 : ℕ) : ℕ∞ω) = (k : ℕ∞ω) + 1 by simp]
    apply contDiffOn_succ_of_fderiv_apply
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt) (by simp)
    intro v
    have hKv : ContDiffOn ℝ k (fun z => fderiv ℝ K z (v, (0 : Q))) W :=
      (hK.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const
    apply (ih hKv).congr
    intro x hx
    ext a
    rw [fderivWithin_of_isOpen hU hx, fderiv_kernelCM_apply hW hK1 hj hU hUW hx,
      kernelCM_apply hKv.continuousOn hj (hUW x hx)]

/-- Joint smoothness implies smoothness of the compactly sampled family in
the continuous-function sup norm. -/
theorem smoothOn_kernelCM {K : H × Q → E} {j : α → Q} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W) (hj : Continuous j)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) :
    ContDiffOn ℝ ∞ (kernelCM K j) U := by
  apply contDiffOn_infty.2
  intro k
  exact contDiffOn_kernelCM k hW (hK.of_le (by simp)) hj hU hUW

end HigherRegularity

section L2

variable [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α]
  (μ : Measure α) [IsFiniteMeasure μ]

/-- The actual L² class of the compactly sampled continuous kernel. -/
def kernelL2 (K : H × Q → E) (j : α → Q) (x : H) : Lp E 2 μ :=
  ContinuousMap.toLp (E := E) 2 μ ℝ (kernelCM K j x)

omit [NormedSpace ℝ H] [NormedSpace ℝ Q] in
theorem kernelL2_ae_eq {K : H × Q → E} {j : α → Q} {W : Set (H × Q)}
    (hK : ContinuousOn K W) (hj : Continuous j) {x : H}
    (hx : ∀ a, (x, j a) ∈ W) :
    kernelL2 μ K j x =ᵐ[μ] fun a => K (x, j a) := by
  filter_upwards [ContinuousMap.coeFn_toLp (E := E) (𝕜 := ℝ) (p := 2) μ
    (kernelCM K j x)] with a ha
  exact ha.trans (kernelCM_apply hK hj hx a)

/-- Differentiation commutes with passing the compactly sampled kernel to L². -/
theorem hasFDerivAt_kernelL2 {K : H × Q → E} {j : α → Q} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ 1 K W) (hj : Continuous j)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W)
    {x : H} (hx : x ∈ U) :
    HasFDerivAt (kernelL2 μ K j)
      ((ContinuousMap.toLp (E := E) 2 μ ℝ).comp
        (flipCM (kernelCM (parameterDerivative K) j x))) x :=
  (ContinuousMap.toLp (E := E) 2 μ ℝ).hasFDerivAt.comp x
    (hasFDerivAt_kernelCM hW hK hj hU hUW hx)

/-- The L² derivative has the expected almost-everywhere pointwise formula. -/
theorem fderiv_kernelL2_ae_eq {K : H × Q → E} {j : α → Q} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ 1 K W) (hj : Continuous j)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W)
    {x : H} (hx : x ∈ U) (v : H) :
    fderiv ℝ (kernelL2 μ K j) x v =ᵐ[μ]
      fun a => fderiv ℝ K (x, j a) (v, 0) := by
  rw [(hasFDerivAt_kernelL2 μ hW hK hj hU hUW hx).fderiv]
  filter_upwards [ContinuousMap.coeFn_toLp (E := E) (𝕜 := ℝ) (p := 2) μ
    (flipCM (kernelCM (parameterDerivative K) j x) v)] with a ha
  rw [ContinuousLinearMap.comp_apply, ha, flipCM_apply,
    kernelCM_apply (continuousOn_parameterDerivative hW hK) hj (hUW x hx)]
  rfl

variable [FiniteDimensional ℝ H]

/-- Actual finite-order L² jets of a compactly sampled kernel agree almost
everywhere with the corresponding pointwise parameter jets. The
identification on the open parameter set suffices; no differentiation of
arbitrary representatives of L² classes is used. -/
theorem iterDirection_kernelL2_ae_eq {ι : Type*} {K : H × Q → E}
    {j : α → Q} {W : Set (H × Q)} {U : Set H} {F : H → Lp E 2 μ}
    (hW : IsOpen W) (hj : Continuous j) (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W)
    (hbase : EqOn F (kernelL2 μ K j) U)
    (v : ι → H) (w : List ι)
    (hK : ContDiffOn ℝ (w.length : ℕ∞ω) K W) {x : H} (hx : x ∈ U) :
    iterDirection v w F x =ᵐ[μ]
      fun a => iterDirection v w (fun y => K (y, j a)) x := by
  have hCM := contDiffOn_kernelCM w.length hW hK hj hU hUW
  have hcongr := iterDirection_congr_on hU hbase v w hx
  have hcomm := (iterDirection_comp_clm_of_contDiffOn hU v w hCM
    (ContinuousMap.toLp (E := E) 2 μ ℝ)) hx
  change iterDirection v w (kernelL2 μ K j) x =
    (ContinuousMap.toLp (E := E) 2 μ ℝ)
      (iterDirection v w (kernelCM K j) x) at hcomm
  rw [hcongr.trans hcomm]
  filter_upwards [ContinuousMap.coeFn_toLp (E := E) (𝕜 := ℝ) (p := 2) μ
    (iterDirection v w (kernelCM K j) x)] with a ha
  rw [ha]
  have heval := (iterDirection_comp_clm_of_contDiffOn hU v w hCM
    (ContinuousMap.evalCLM ℝ a)) hx
  have hpoint : EqOn (fun y => kernelCM K j y a) (fun y => K (y, j a)) U :=
    fun y hy => kernelCM_apply hK.continuousOn hj (hUW y hy) a
  exact heval.symm.trans (iterDirection_congr_on hU hpoint v w hx)

/-- Finite norm regularity in the actual L² space. -/
theorem contDiffOn_kernelL2 (k : ℕ) {K : H × Q → E} {j : α → Q}
    {W : Set (H × Q)} (hW : IsOpen W) (hK : ContDiffOn ℝ k K W)
    (hj : Continuous j) {U : Set H} (hU : IsOpen U)
    (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) :
    ContDiffOn ℝ k (kernelL2 μ K j) U :=
  (ContinuousMap.toLp (E := E) 2 μ ℝ).contDiff.comp_contDiffOn
    (contDiffOn_kernelCM k hW hK hj hU hUW)

/-- Joint C∞ regularity gives genuine C∞ dependence in the L² norm. -/
theorem smoothOn_kernelL2 {K : H × Q → E} {j : α → Q} {W : Set (H × Q)}
    (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W) (hj : Continuous j)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) :
    ContDiffOn ℝ ∞ (kernelL2 μ K j) U :=
  (ContinuousMap.toLp (E := E) 2 μ ℝ).contDiff.comp_contDiffOn
    (smoothOn_kernelCM hW hK hj hU hUW)

end L2

end ClassicalAnalysis.SzegoDiagonals.ExistingParametricL2
