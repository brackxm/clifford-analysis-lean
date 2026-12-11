/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.TeodorescuComplexKernel
public import ClassicalAnalysis.Calculus.ParametricSmoothWeighted
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Smoothness of kernel transforms, the Pompeiu transform and its conjugate

For a kernel `K` on `ℝᵐ` locally integrable and `C^∞` off the origin, a continuous bilinear `B`, a
bounded open `Ω` and `u` of class `C^∞` on `Ω` and integrable there, `x ↦ ∫_Ω B(K(x − y), u(y)) dV(y)`
is `C^∞` on `Ω` (`contDiffOn_setIntegral_kernel`): near `x₀ ∈ Ω` a bump `χ` splits `u` into `χu`,
smooth with compact support, whose transform is the convolution `K ⋆ χu`, smooth
(`HasCompactSupport.contDiff_convolution_right`), and `(1 − χ)ũ`, vanishing near `x₀` and off the
compact `Ω̄ ∖ B(x₀, r)`, whose transform is smooth under the integral
(`contDiffOn_integral_clm_apply`).

In the plane, with the planar operator `T[u](z) = −(1/π) ∫_Ω u(ζ)/(ζ − z) dV` (`planarTeodorescu`):

* `contDiffOn_planarTeodorescu`, `pompeiu_spec` — [BDeSLS13, Lemma 3, p. 7] ([HL, 1.1.3]): for
  `G` bounded open and `f` bounded and `C^∞` on `G`, the Pompeiu transform `T_G f` is `C^∞` on `G`
  with `∂_{z̄} T_G f = f`;
* `conjugatePompeiu_spec` — [BDeSLS13, Lemma 1, p. 2], corrected: for `f` holomorphic on `Ω` and
  `Ω₀` with compact closure in `Ω`, `F̃(z) = (1/2πi) ∫_{Ω₀} f(w)/(w̄ − z̄) dw ∧ dw̄`, the conjugate
  of `T[f̄]`, is `C^∞` and harmonic in `Ω₀` with `∂_z F̃ = f`;
* `not_forall_conjugatePompeiu_printed` — the printed kernel `1/(w − z̄)` gives `F̃(z) = T[f](z̄)`
  and `∂_z F̃(z) = f(z̄)`: for `f(w) = w` on the unit square, `∂_z F̃(i/2) = −i/2`.

`dw̄ ∧ dw = 2i dV` and `dw ∧ dw̄ = −2i dV`, so `−(1/2πi) dw̄ ∧ dw` and `(1/2πi) dw ∧ dw̄` are both
`−(1/π) dV`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace ClassicalAnalysis

section Kernel

variable {m : ℕ} {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Smoothness of a kernel transform**: `x ↦ ∫_Ω B(K(x − y), u(y)) dV(y)` is `C^∞` on a bounded
open `Ω` for `K` locally integrable and `C^∞` off `0`, `u` of class `C^∞` on `Ω` and integrable there. -/
theorem contDiffOn_setIntegral_kernel (B : E →L[ℝ] F →L[ℝ] G) {K : EuclideanPoint m → E}
    (hK : LocallyIntegrable K) (hKs : ContDiffOn ℝ ∞ K {0}ᶜ) {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : EuclideanPoint m → F}
    (hu : ContDiffOn ℝ ∞ u Ω) (hui : IntegrableOn u Ω) :
    ContDiffOn ℝ ∞ (fun x => ∫ y in Ω, B (K (x - y)) (u y)) Ω := by
  intro x0 hx0
  refine ContDiffAt.contDiffWithinAt ?_
  obtain ⟨r0, hr0, hball⟩ := Metric.isOpen_iff.1 hΩ x0 hx0
  set r := r0 / 3 with hrdef
  have hr : 0 < r := by positivity
  let χ : ContDiffBump x0 := ⟨r, 2 * r, hr, by linarith⟩
  have hχsupp : tsupport χ ⊆ Ω := by
    rw [χ.tsupport_eq]; exact (closedBall_subset_ball (by simp only [χ]; linarith)).trans hball
  set ũ := Ω.indicator u with hũ
  have hũi : Integrable ũ := (integrable_indicator_iff hΩ.measurableSet).2 hui
  set v : EuclideanPoint m → F := fun y => χ y • u y with hv
  have hvcd : ContDiff ℝ ∞ v := by
    rw [contDiff_iff_contDiffAt]; intro y
    by_cases hy : y ∈ Ω
    · exact (χ.contDiff.contDiffAt).smul (hu.contDiffAt (hΩ.mem_nhds hy))
    · have : y ∉ tsupport χ := fun h => hy (hχsupp h)
      refine contDiffAt_const (c := (0 : F)).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with z hz
      simp [hv, hz]
  have hvs : HasCompactSupport v := χ.hasCompactSupport.smul_right
  have hvũ : ∀ y, v y = χ y • ũ y := fun y => by
    by_cases hy : y ∈ Ω
    · simp [hv, hũ, hy]
    · have : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχsupp h))
      simp [hv, this]
  set w : EuclideanPoint m → F := fun y => ũ y - v y with hw
  have hw0 : ∀ y ∈ closedBall x0 r, w y = 0 := fun y hy => by
    have h1 : χ y = 1 := χ.one_of_mem_closedBall hy
    simp [hw, hvũ, h1]
  have hwΩ : ∀ y ∉ Ω, w y = 0 := fun y hy => by simp [hw, hvũ, hũ, hy]
  set S := closure Ω ∩ {y | r ≤ dist y x0} with hSdef
  have hS : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (isClosed_closure.inter (isClosed_le continuous_const (continuous_id.dist continuous_const)))
    (hb.closure.subset inter_subset_left)
  have hwS : ∀ y ∉ S, w y = 0 := fun y hy => by
    by_cases hyΩ : y ∈ Ω
    · have h1 : dist y x0 < r := by
        by_contra h
        exact hy ⟨subset_closure hyΩ, not_lt.1 h⟩
      exact hw0 y (mem_closedBall.2 h1.le)
    · exact hwΩ y hyΩ
  have hvi : Integrable v := hvcd.continuous.integrable_of_hasCompactSupport hvs
  have hwi : Integrable w := hũi.sub hvi
  -- the kernel on pairs
  set W : Set (EuclideanPoint m × EuclideanPoint m) := {p | p.1 - p.2 ≠ 0} with hWdef
  have hWo : IsOpen W := isOpen_ne_fun (continuous_fst.sub continuous_snd) continuous_const
  have hK2 : ContDiffOn ℝ ∞ (fun p : EuclideanPoint m × EuclideanPoint m => K (p.1 - p.2)) W :=
    hKs.comp (contDiff_fst.sub contDiff_snd).contDiffOn fun p hp => hp
  have hUW : ∀ x ∈ ball x0 (r / 2), ∀ y ∈ S, (x, y) ∈ W := fun x hx y hy => by
    show x - y ≠ 0
    intro h
    rw [sub_eq_zero] at h
    subst h
    have h1 := hy.2
    rw [mem_ball] at hx
    simp only [Set.mem_ofPred_eq] at h1
    linarith
  have hGw := contDiffOn_integral_clm_apply (μ := volume) hWo hK2 hS hwi hwS B isOpen_ball hUW
  have hGv : ContDiff ℝ ∞ (convolution K v B volume) :=
    hvs.contDiff_convolution_right B hK hvcd
  have hconv : ∀ x, convolution K v B volume x = ∫ y, B (K (x - y)) (v y) := fun x => by
    rw [convolution_def, ← integral_sub_left_eq_self _ volume x]
    simp [sub_sub_cancel]
  have hvint : ∀ x, Integrable (fun y => B (K (x - y)) (v y)) := fun x => by
    have h := (hvs.convolutionExists_right B hK hvcd.continuous x).comp_sub_left x
    simpa [sub_sub_cancel] using h
  have hwint : ∀ x ∈ ball x0 (r / 2), Integrable (fun y => B (K (x - y)) (w y)) := fun x hx => by
    obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn (f := fun y => K (x - y))
      (hK2.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy => hUW x hx y hy)
    refine Integrable.mono' (hwi.norm.const_mul (‖B‖ * C))
      (aestronglyMeasurable_comp_weight hK2.continuousOn hS hwi.1 hwS (g := fun a b => B a b)
        B.continuous₂ (fun a => map_zero _) (fun y hy => hUW x hx y hy))
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · calc ‖B (K (x - y)) (w y)‖ ≤ ‖B‖ * ‖K (x - y)‖ * ‖w y‖ := B.le_opNorm₂ _ _
        _ ≤ ‖B‖ * C * ‖w y‖ := by gcongr; exact hC y hy
    · simp [hwS y hy]
  have heq : (fun x => ∫ y in Ω, B (K (x - y)) (u y)) =ᶠ[𝓝 x0]
      fun x => convolution K v B volume x + ∫ y, B (K (x - y)) (w y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (by positivity : 0 < r / 2))] with x hx
    rw [hconv, ← integral_add (hvint x) (hwint x hx), ← integral_indicator hΩ.measurableSet]
    congr 1
    funext y
    rw [← map_add, hw, add_sub_cancel]
    by_cases hy : y ∈ Ω
    · simp [hũ, hy]
    · simp [hũ, hy]
  exact (hGv.contDiffAt.add (hGw.contDiffAt (isOpen_ball.mem_nhds
    (mem_ball_self (by positivity))))).congr_of_eventuallyEq heq

end Kernel

/-! ## The planar operator -/

section Planar

open Complex

/-- The kernel of the planar operator, `(1/π)/(z₀ + i z₁)`. -/
def planarKernel (z : EuclideanPoint 2) : ℂ := ((1 / Real.pi : ℝ) : ℂ) / ((z 0 : ℂ) + z 1 * I)

theorem planarKernel_eq (z : EuclideanPoint 2) :
    planarKernel z = (fundamentalSolutionComp 2 0 z : ℂ) * (-2) +
      (fundamentalSolutionComp 2 1 z : ℂ) * (2 * I) := by
  have ha : sphereArea 2 = 2 * Real.pi := by simpa using sphereArea_add_self (k := 1) one_pos
  have hN : euclideanNorm z ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [sq_euclideanNorm, euclideanNormSq, Fin.sum_univ_two]
  simp only [planarKernel, fundamentalSolutionComp_eq, ha, hN]
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  by_cases h0 : (z 0 : ℂ) + z 1 * I = 0
  · have h1 : z 0 = 0 := by simpa using congrArg re h0
    have h2 : z 1 = 0 := by simpa using congrArg im h0
    simp [h1, h2]
  · have hab : (((z 0 ^ 2 + z 1 ^ 2 : ℝ)) : ℂ) = ((z 0 : ℂ) + z 1 * I) * ((z 0 : ℂ) - z 1 * I) := by
      push_cast; ring_nf; rw [I_sq]; ring
    have hab0 : (((z 0 ^ 2 + z 1 ^ 2 : ℝ)) : ℂ) ≠ 0 := by
      rw [hab]
      refine mul_ne_zero h0 fun h => h0 ?_
      have h1 : z 0 = 0 := by simpa using congrArg re h
      have h2 : z 1 = 0 := by simpa using congrArg im h
      simp [h1, h2]
    push_cast at hab0 ⊢
    rw [show ((z 0 : ℂ) ^ 2 + (z 1 : ℂ) ^ 2) = ((z 0 : ℂ) + z 1 * I) * ((z 0 : ℂ) - z 1 * I) by
      ring_nf; rw [I_sq]; ring] at hab0 ⊢
    have h2 := right_ne_zero_of_mul hab0
    field_simp
    ring_nf

private theorem locallyIntegrable_ofReal_mul_const {f : EuclideanPoint 2 → ℝ} (hf : LocallyIntegrable f)
    (c : ℂ) : LocallyIntegrable (fun z => (f z : ℂ) * c) := fun x => by
  obtain ⟨s, hs, hi⟩ := hf x
  exact ⟨s, hs, hi.ofReal.mul_const c⟩

theorem locallyIntegrable_planarKernel : LocallyIntegrable planarKernel := by
  have h := (locallyIntegrable_ofReal_mul_const (locallyIntegrable_fundamentalSolutionComp
    (m := 2) two_pos 0) (-2)).add (locallyIntegrable_ofReal_mul_const
      (locallyIntegrable_fundamentalSolutionComp (m := 2) two_pos 1) (2 * I))
  convert h using 1
  funext z
  exact planarKernel_eq z

private theorem contDiffOn_planarKernel : ContDiffOn ℝ ∞ planarKernel {0}ᶜ := by
  have h : ∀ α : Fin 2, ∀ c : ℂ, ContDiffOn ℝ ∞ (fun z => (fundamentalSolutionComp 2 α z : ℂ) * c)
      {0}ᶜ := fun α c =>
    (ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_fundamentalSolutionComp α)).mul contDiffOn_const
  rw [show planarKernel = _ from funext planarKernel_eq]
  exact (h 0 _).add (h 1 _)

private theorem planarTeodorescu_eq_setIntegral (Ω : Set (EuclideanPoint 2)) (u : EuclideanPoint 2 → ℂ)
    (p : EuclideanPoint 2) :
    planarTeodorescu Ω u p = ∫ q in Ω, ContinuousLinearMap.mul ℝ ℂ (planarKernel (p - q)) (u q) := by
  rw [planarTeodorescu]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [ContinuousLinearMap.mul_apply', planarKernel, Pi.sub_apply]
  rw [show ((p 0 - q 0 : ℝ) : ℂ) + ((p 1 - q 1 : ℝ) : ℂ) * I =
      -(((q 0 : ℂ) + q 1 * I) - (p 0 + p 1 * I)) by push_cast; ring, div_neg]
  ring

/-- **The planar operator is smooth** on a bounded open `Ω` for `u` of class `C^∞` on `Ω` and
integrable there. -/
theorem contDiffOn_planarTeodorescu {Ω : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : EuclideanPoint 2 → ℂ} (hu : ContDiffOn ℝ ∞ u Ω)
    (hui : IntegrableOn u Ω) : ContDiffOn ℝ ∞ (planarTeodorescu Ω u) Ω := by
  rw [show planarTeodorescu Ω u = _ from funext (planarTeodorescu_eq_setIntegral Ω u)]
  exact contDiffOn_setIntegral_kernel _ locallyIntegrable_planarKernel contDiffOn_planarKernel hΩ hb
    hu hui

end Planar

/-! ## The Pompeiu transform and its conjugate -/

section Pompeiu

open Complex

/-- A bounded function continuous on a bounded open set is integrable there. -/
private theorem integrableOn_of_continuousOn_of_bounded {G : Set (EuclideanPoint 2)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) {f : EuclideanPoint 2 → ℂ} (hf : ContinuousOn f G) {C : ℝ}
    (hC : ∀ p ∈ G, ‖f p‖ ≤ C) : IntegrableOn f G :=
  ⟨hf.aestronglyMeasurable hG.measurableSet,
    .restrict_of_bounded (C := C) hb.measure_lt_top (ae_restrict_of_forall_mem hG.measurableSet hC)⟩

/-- **[BDeSLS13, Lemma 3, p. 7]** ([HL, 1.1.3]): for `G` bounded open and `f` bounded and `C^∞` on
`G`, the Pompeiu transform `T_G f(z) = −(1/2πi) ∫_G f(w)/(w − z) dw̄ ∧ dw` is `C^∞` on `G` and
`∂_{z̄} T_G f = f` there. -/
theorem pompeiu_spec {G : Set (EuclideanPoint 2)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    {f : EuclideanPoint 2 → ℂ} (hf : ContDiffOn ℝ ∞ f G) (hfb : ∃ C, ∀ p ∈ G, ‖f p‖ ≤ C) :
    ContDiffOn ℝ ∞ (planarTeodorescu G f) G ∧ ∀ p ∈ G,
      (2 : ℂ)⁻¹ * (fderiv ℝ (planarTeodorescu G f) p (Pi.single 0 1) +
        I * fderiv ℝ (planarTeodorescu G f) p (Pi.single 1 1)) = f p := by
  obtain ⟨C, hC⟩ := hfb
  have hfi := integrableOn_of_continuousOn_of_bounded hG hb hf.continuousOn hC
  exact ⟨contDiffOn_planarTeodorescu hG hb hf hfi,
    fun p hp => dbar_planarTeodorescu hG (hf.of_le (by norm_cast)) hfi hp⟩

/-- The identification `ℝ² ≅ ℂ`, `p ↦ p₀ + i p₁`. -/
def planarEquiv : EuclideanPoint 2 ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans equivRealProdCLM.symm

private theorem planarEquiv_apply (p : EuclideanPoint 2) : planarEquiv p = p 0 + p 1 * I := by
  apply Complex.ext <;> simp [planarEquiv]

/-- For `f` holomorphic at `p₀ + i p₁`, the derivative of `u(q) = f(q₀ + i q₁)` at `p`
is `v ↦ (v₀ + i v₁) f'`. -/
private theorem hasFDerivAt_comp_planarEquiv {f : ℂ → ℂ} {p : EuclideanPoint 2}
    (hf : DifferentiableAt ℂ f (p 0 + p 1 * I)) (v : EuclideanPoint 2) :
    HasFDerivAt (fun q : EuclideanPoint 2 => f (q 0 + q 1 * I))
      (((fderiv ℂ f (p 0 + p 1 * I)).restrictScalars ℝ).comp
        (planarEquiv : EuclideanPoint 2 →L[ℝ] ℂ)) p ∧
      fderiv ℝ (fun q : EuclideanPoint 2 => f (q 0 + q 1 * I)) p v =
        (v 0 + v 1 * I) * deriv f (p 0 + p 1 * I) := by
  have hf' : DifferentiableAt ℂ f (planarEquiv p) := by rwa [planarEquiv_apply]
  have h := (hf'.hasFDerivAt.restrictScalars ℝ).comp p planarEquiv.hasFDerivAt
  have he : (fun q : EuclideanPoint 2 => f (q 0 + q 1 * I)) = f ∘ planarEquiv := by
    funext q; simp [planarEquiv_apply]
  rw [he, planarEquiv_apply] at *
  refine ⟨h, ?_⟩
  rw [h.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe, planarEquiv_apply]
  conv_lhs => rw [show ((v 0 : ℂ) + v 1 * I) = ((v 0 : ℂ) + v 1 * I) • (1 : ℂ) by simp]
  rw [map_smul, smul_eq_mul]
  rfl

theorem contDiffOn_comp_planarEquiv {Ω : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω) {f : ℂ → ℂ}
    (hf : ∀ p ∈ Ω, DifferentiableAt ℂ f (p 0 + p 1 * I)) :
    ContDiffOn ℝ ∞ (fun q : EuclideanPoint 2 => f (q 0 + q 1 * I)) Ω := by
  have hU : IsOpen (planarEquiv '' Ω) := planarEquiv.toHomeomorph.isOpenMap Ω hΩ
  have hd : DifferentiableOn ℂ f (planarEquiv '' Ω) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [planarEquiv_apply]
    exact (hf p hp).differentiableWithinAt
  have hc := ((hd.contDiffOn (n := ∞) hU).restrict_scalars ℝ).comp planarEquiv.contDiff.contDiffOn
    (mapsTo_image _ _)
  refine hc.congr fun q _ => ?_
  simp [planarEquiv_apply]

/-- `∂_{z̄} f = 0` for `f` holomorphic. -/
theorem dbar_comp_planarEquiv {f : ℂ → ℂ} {p : EuclideanPoint 2}
    (hf : DifferentiableAt ℂ f (p 0 + p 1 * I)) :
    fderiv ℝ (fun q : EuclideanPoint 2 => f (q 0 + q 1 * I)) p (Pi.single 0 1) +
      I * fderiv ℝ (fun q : EuclideanPoint 2 => f (q 0 + q 1 * I)) p (Pi.single 1 1) = 0 := by
  rw [(hasFDerivAt_comp_planarEquiv hf _).2, (hasFDerivAt_comp_planarEquiv hf _).2]
  simp only [Pi.single_apply, Fin.isValue, one_ne_zero, zero_ne_one, ite_true, ite_false]
  push_cast
  ring_nf
  rw [I_sq]
  ring

/-- **[BDeSLS13, Lemma 1, p. 2], corrected**: for `f` holomorphic on an open `Ω` and an open `Ω₀`
with compact closure in `Ω`, `F̃(z) = (1/2πi) ∫_{Ω₀} f(w)/(w̄ − z̄) dw ∧ dw̄ = −(1/π) ∫_{Ω₀}
f(w)/(w̄ − z̄) dV` is `C^∞` and harmonic in `Ω₀`, with `∂_z F̃ = f`: `F̃` is the conjugate of the
planar operator applied to `f̄`. -/
theorem conjugatePompeiu_spec {Ω Ω₀ : Set (EuclideanPoint 2)} (hΩ : IsOpen Ω) (hΩ₀ : IsOpen Ω₀)
    (hc : IsCompact (closure Ω₀)) (hsub : closure Ω₀ ⊆ Ω) {f : ℂ → ℂ}
    (hf : ∀ p ∈ Ω, DifferentiableAt ℂ f (p 0 + p 1 * I)) :
    ContDiffOn ℝ ∞ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
        (f (q 0 + q 1 * I) / (starRingEnd ℂ (q 0 + q 1 * I) - starRingEnd ℂ (p 0 + p 1 * I)))) Ω₀ ∧
      ∀ p ∈ Ω₀,
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * I) / (starRingEnd ℂ (q 0 + q 1 * I) - starRingEnd ℂ (p 0 + p 1 * I))))
            p (Pi.single 0 1) -
          I * fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * I) / (starRingEnd ℂ (q 0 + q 1 * I) - starRingEnd ℂ (p 0 + p 1 * I))))
            p (Pi.single 1 1)) = f (p 0 + p 1 * I) ∧
        fderiv ℝ (fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * I) / (starRingEnd ℂ (q 0 + q 1 * I) - starRingEnd ℂ (p 0 + p 1 * I)))))
            p (Pi.single 0 1) (Pi.single 0 1) +
          fderiv ℝ (fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * I) / (starRingEnd ℂ (q 0 + q 1 * I) - starRingEnd ℂ (p 0 + p 1 * I)))))
            p (Pi.single 1 1) (Pi.single 1 1) = 0 := by
  set u : EuclideanPoint 2 → ℂ := fun q => f (q 0 + q 1 * I) with hu
  set F := fun p : EuclideanPoint 2 => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
    (f (q 0 + q 1 * I) / (starRingEnd ℂ (q 0 + q 1 * I) - starRingEnd ℂ (p 0 + p 1 * I))) with hF
  have hΩ₀Ω : Ω₀ ⊆ Ω := subset_closure.trans hsub
  have hus : ContDiffOn ℝ ∞ u Ω := contDiffOn_comp_planarEquiv hΩ hf
  set ub : EuclideanPoint 2 → ℂ := fun q => starRingEnd ℂ (u q) with hub
  have hubs : ContDiffOn ℝ ∞ ub Ω₀ :=
    (conjCLE.contDiff.comp_contDiffOn hus).mono hΩ₀Ω
  have hubi : IntegrableOn ub Ω₀ :=
    ((((conjCLE.contDiff.comp_contDiffOn hus).continuousOn.mono hsub).integrableOn_compact hc)).mono_set
      subset_closure
  have hb : Bornology.IsBounded Ω₀ := hc.isBounded.subset subset_closure
  set T := planarTeodorescu Ω₀ ub with hT
  have hTs : ContDiffOn ℝ ∞ T Ω₀ := contDiffOn_planarTeodorescu hΩ₀ hb hubs hubi
  have hFT : F = fun p => starRingEnd ℂ (T p) := by
    funext p
    rw [hF, hT, planarTeodorescu, ← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [hub, hu, map_mul, map_neg, map_div₀, Complex.conj_conj, Complex.conj_ofReal, map_sub]
  have hFs : ContDiffOn ℝ ∞ F Ω₀ := by
    rw [hFT]; exact conjCLE.contDiff.comp_contDiffOn hTs
  have hFd : ∀ p ∈ Ω₀, ∀ v, fderiv ℝ F p v = starRingEnd ℂ (fderiv ℝ T p v) := fun p hp v => by
    have hd := ((hTs.contDiffAt (hΩ₀.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun p => starRingEnd ℂ (T p)) ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ T p)) p :=
      (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp p hd
    rw [hFT, h3.fderiv]
    rfl
  have hdz : ∀ p ∈ Ω₀, (2 : ℂ)⁻¹ * (fderiv ℝ F p (Pi.single 0 1) - I * fderiv ℝ F p (Pi.single 1 1)) =
      u p := fun p hp => by
    have h := dbar_planarTeodorescu hΩ₀ (hubs.of_le (by norm_cast)) hubi hp
    rw [← hT] at h
    rw [hFd p hp, hFd p hp]
    have h2 := congrArg (starRingEnd ℂ) h
    simp only [map_mul, map_add, map_inv₀, Complex.conj_I, hub, Complex.conj_conj, map_ofNat] at h2
    rw [← h2]
    ring
  refine ⟨hFs, fun p hp => ⟨hdz p hp, ?_⟩⟩
  -- harmonicity
  set D := fderiv ℝ F with hD
  have hC2 : ContDiffAt ℝ ∞ F p := hFs.contDiffAt (hΩ₀.mem_nhds hp)
  have hDd : DifferentiableAt ℝ D p := (hC2.fderiv_right (m := 1) (by norm_cast)).differentiableAt
    (by simp)
  have hDev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ D q := by
    filter_upwards [hΩ₀.mem_nhds hp] with q hq
    exact ((hFs.contDiffAt (hΩ₀.mem_nhds hq)).fderiv_right (m := 1) (by norm_cast)).differentiableAt
      (by simp)
  have hsym := (hC2.isSymmSndFDerivAt (by simp)) (Pi.single 0 1) (Pi.single 1 1)
  have hdir : ∀ e v : EuclideanPoint 2, fderiv ℝ (fun q => D q e) p v = fderiv ℝ D p v e :=
    fun e v => by
      rw [fderiv_clm_apply hDd (differentiableAt_const e)]
      simp
  have hdiff : ∀ e : EuclideanPoint 2, DifferentiableAt ℝ (fun q => D q e) p := fun e =>
    hDd.clm_apply (differentiableAt_const e)
  have heq : (fun q => D q (Pi.single 0 1) - I * D q (Pi.single 1 1)) =ᶠ[𝓝 p]
      fun q => 2 * u q := by
    filter_upwards [hΩ₀.mem_nhds hp] with q hq
    have h := hdz q hq
    rw [← h]
    ring
  have hud : DifferentiableAt ℝ u p :=
    ((hus.contDiffAt (hΩ.mem_nhds (hΩ₀Ω hp))).differentiableAt (by simp))
  have hcomp : ∀ v : EuclideanPoint 2, fderiv ℝ D p v (Pi.single 0 1) -
      I * fderiv ℝ D p v (Pi.single 1 1) = 2 * fderiv ℝ u p v := fun v => by
    have h := congrArg (fun L : EuclideanPoint 2 →L[ℝ] ℂ => L v) heq.fderiv_eq
    have hd0 := hdiff (Pi.single 0 1)
    have hd1 := hdiff (Pi.single 1 1)
    rw [fderiv_fun_sub hd0 (hd1.const_mul I), fderiv_const_mul hd1, fderiv_const_mul hud] at h
    simp only [sub_apply, smul_apply, smul_eq_mul, hdir] at h
    exact h
  have e1 := hcomp (Pi.single 0 1)
  have e2 := hcomp (Pi.single 1 1)
  have hdb := dbar_comp_planarEquiv (hf p (hΩ₀Ω hp))
  have hI : I * I = -1 := I_mul_I
  linear_combination e1 + I * e2 + I * hsym + 2 * hdb +
    fderiv ℝ D p (Pi.single 1 1) (Pi.single 1 1) * hI

/-- The printed Lemma 1, with the kernel `1/(w − z̄)`, fails: its `F̃` is `T[f](z̄)`, so
`∂_z F̃(z) = f(z̄)`; for `f(w) = w`, `Ω = ℝ²`, `Ω₀` the unit square and `z = i/2`, `∂_z F̃ = −i/2`. -/
theorem not_forall_conjugatePompeiu_printed :
    ¬ ∀ (Ω Ω₀ : Set (EuclideanPoint 2)) (f : ℂ → ℂ), IsOpen Ω → IsOpen Ω₀ →
      IsCompact (closure Ω₀) → closure Ω₀ ⊆ Ω → (∀ p ∈ Ω, DifferentiableAt ℂ f (p 0 + p 1 * I)) →
      ∀ p ∈ Ω₀,
        (2 : ℂ)⁻¹ * (fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * I) / ((q 0 + q 1 * I) - starRingEnd ℂ (p 0 + p 1 * I)))) p (Pi.single 0 1) -
          I * fderiv ℝ (fun p => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
            (f (q 0 + q 1 * I) / ((q 0 + q 1 * I) - starRingEnd ℂ (p 0 + p 1 * I)))) p
            (Pi.single 1 1)) = f (p 0 + p 1 * I) := by
  intro h
  set Ω₀ : Set (EuclideanPoint 2) := ball 0 1 with hΩ₀
  have hc : IsCompact (closure Ω₀) :=
    (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  set u : EuclideanPoint 2 → ℂ := fun q => q 0 + q 1 * I with hu
  -- the reflection `σ(p) = (p₀, −p₁)`
  set σ : EuclideanPoint 2 →L[ℝ] EuclideanPoint 2 :=
    ContinuousLinearMap.pi fun i => if i = 0 then ContinuousLinearMap.proj 0
      else -ContinuousLinearMap.proj 1 with hσ
  have hσ0 : ∀ p : EuclideanPoint 2, σ p 0 = p 0 := fun p => by simp [hσ]
  have hσ1 : ∀ p : EuclideanPoint 2, σ p 1 = -p 1 := fun p => by simp [hσ]
  have hue : u = planarEquiv := funext fun q => (planarEquiv_apply q).symm
  have hus : ContDiffOn ℝ ∞ u Ω₀ := by
    rw [hue]; exact planarEquiv.contDiff.contDiffOn
  have hui : IntegrableOn u Ω₀ :=
    ((show Continuous u by rw [hue]; exact planarEquiv.continuous).continuousOn.integrableOn_compact
      hc).mono_set subset_closure
  have hb : Bornology.IsBounded Ω₀ := isBounded_ball
  set T := planarTeodorescu Ω₀ u with hT
  have hF : (fun p : EuclideanPoint 2 => ∫ q in Ω₀, -((1 / Real.pi : ℝ) : ℂ) *
      ((q 0 + q 1 * I) / ((q 0 + q 1 * I) - starRingEnd ℂ (p 0 + p 1 * I)))) = T ∘ σ := by
    funext p
    rw [Function.comp_apply, hT, planarTeodorescu, hσ0, hσ1]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, hu]
    push_cast
    ring
  set p : EuclideanPoint 2 := fun i => if i = 0 then 0 else 1 / 2 with hp
  have hp0 : p 0 = 0 := by simp [hp]
  have hp1 : p 1 = 1 / 2 := by simp [hp]
  have hnorm : ∀ q : EuclideanPoint 2, q 0 = 0 → |q 1| = 1 / 2 → q ∈ Ω₀ := fun q h0 h1 => by
    rw [hΩ₀, mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    intro i
    fin_cases i
    · simp [h0]
    · simp only [Fin.mk_one, Real.norm_eq_abs, h1]; norm_num
  have hpΩ : p ∈ Ω₀ := hnorm p hp0 (by rw [hp1]; norm_num)
  have hσp : σ p ∈ Ω₀ := hnorm (σ p) (by rw [hσ0, hp0]) (by rw [hσ1, hp1]; norm_num)
  have h1 := h univ Ω₀ id isOpen_univ isOpen_ball hc (subset_univ _)
    (fun _ _ => differentiableAt_id) p hpΩ
  simp only [id] at h1
  rw [hF] at h1
  have hTd : DifferentiableAt ℝ T (σ p) :=
    ((contDiffOn_planarTeodorescu isOpen_ball hb hus hui).contDiffAt
      (isOpen_ball.mem_nhds hσp)).differentiableAt (by simp)
  have hch : ∀ v, fderiv ℝ (T ∘ σ) p v = fderiv ℝ T (σ p) (σ v) := fun v => by
    rw [(hTd.hasFDerivAt.comp p σ.hasFDerivAt).fderiv]
    rfl
  have hs0 : σ (Pi.single 0 1) = Pi.single 0 1 := by
    funext i; fin_cases i <;> simp [hσ]
  have hs1 : σ (Pi.single 1 1) = -Pi.single 1 1 := by
    funext i; fin_cases i <;> simp [hσ]
  have hdb := dbar_planarTeodorescu isOpen_ball (hus.of_le (by norm_cast)) hui hσp
  rw [← hT] at hdb
  rw [hch, hch, hs0, hs1, map_neg] at h1
  have h2 : u (σ p) = p 0 + p 1 * I := by
    rw [← hdb, ← h1]
    ring
  rw [hu] at h2
  simp only [hσ0, hσ1, hp0, hp1] at h2
  have h3 := congrArg im h2
  simp at h3
  norm_num at h3

end Pompeiu

end ClassicalAnalysis
