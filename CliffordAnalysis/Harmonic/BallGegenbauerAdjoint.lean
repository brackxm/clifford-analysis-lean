/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyBall
public import CliffordAnalysis.Ball.CliffordGegenbauerRodrigues
public import CliffordAnalysis.Ball.CliffordGegenbauerOrthogonality
public import CliffordAnalysis.Spherical.SphericalTransform

/-!
# `D_α` is adjoint to `∂` on smooth functions

[DSS92, III.1.1.3, Proposition 1, p. 286], by the source's argument, Stokes' theorem on the ball.
For `α > −1` and `f`, `g` of class `C¹` on an open set containing the closed unit ball of
`ℝ^{n+1}`,

`⟨D_α f, g⟩_α = ⟨f, ∂g⟩_{α+1}`,   `D_α f = −2(α + 1) x f + (1 − |x|²) ∂f`

(`ballInner_smoothGegenbauerStep`, `smoothGegenbauerStep`); the polynomial case is
`gegenbauerInner_cliffordGegenbauerStep`, proved there through the Gaussian pairing. With
`w_β = (1 − |x|²)^β`, the integrand of Stokes' theorem for `f̄ dσ (w_{α+1} g)` is
`w_{α+1} f̄ ∂g − w_α (D_α f)‾ g` on the open ball (`stokes_integrand_gegenbauer`), so on the ball
of radius `r < 1` the difference of the two sides is the flux
`(1 − r²)^{α+1} ∫_{|y|=r} f̄ dσ g` (`ballFluxMul_smoothConj_eq_integral_gegenbauer`), which tends
to `0` as `r → 1⁻`, the flux staying bounded (`exists_norm_ballFluxMul_le`); the weighted
integrands are integrable (`integrable_ballWeight_smul`) and the unit sphere is null
(`volume_euclideanNorm_eq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The smooth operator `D_α`** [DSS92, III.1.1.3, p. 286]:
`D_α f = −2(α + 1) x f + ∂f + x² ∂f = −2(α + 1) x f + (1 − |x|²) ∂f`. -/
def smoothGegenbauerStep (α : ℝ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (-(2 * (α + 1))) • (CliffordAlgebra.ι (euclideanQuadraticForm n) x * f x) +
    (1 - euclideanNormSq x) • smoothDirac f x

/-- **The Stokes integrand**: on the open unit ball, for `w_β = (1 − |x|²)^β`,
`(f̄ D_r) (w_{α+1} g) + f̄ D(w_{α+1} g) = w_{α+1} f̄ ∂g − w_α (D_α f)‾ g`. -/
theorem stokes_integrand_gegenbauer {x : EuclideanPoint n} (hx : x ∈ openUnitBall n) (α : ℝ)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothRightDirac (smoothConj f) x * (rodriguesBallWeight (α + 1) x • g x) +
        smoothConj f x * smoothDirac (fun y => rodriguesBallWeight (α + 1) y • g y) x =
      rodriguesBallWeight (α + 1) x • (cliffordConj (f x) * smoothDirac g x) -
        rodriguesBallWeight α x • (cliffordConj (smoothGegenbauerStep α f x) * g x) := by
  have hpos : 0 < 1 - euclideanNormSq x := by
    have : euclideanNormSq x < 1 := hx
    linarith
  have hw : rodriguesBallWeight (α + 1) x = rodriguesBallWeight α x * (1 - euclideanNormSq x) := by
    simp only [rodriguesBallWeight]
    rw [Real.rpow_add hpos, Real.rpow_one]
  rw [smoothRightDirac_smoothConj_apply hf, smoothDirac_rodriguesBallWeight_smul hx α hg,
    smoothGegenbauerStep, map_add, map_smul, map_smul, cliffordConj_mul, cliffordConj_ι, hw]
  simp only [smoothConj, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_add, smul_smul,
    neg_mul, mul_neg, smul_neg, mul_assoc]
  module

theorem cliffordContDiffOn_smoothConj {k : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint n)} (hf : CliffordContDiffOn k f U) :
    CliffordContDiffOn k (smoothConj f) U := by
  have h : cliffordCoordinates (smoothConj f) =
      cliffordConjCoordinates n ∘ cliffordCoordinates f := by
    funext x
    simp only [Function.comp_apply, cliffordCoordinates_apply, smoothConj,
      cliffordConjCoordinates_apply]
  show ContDiffOn ℝ k (cliffordCoordinates (smoothConj f)) U
  rw [h]
  exact (cliffordConjCoordinates n).contDiff.comp_contDiffOn hf

theorem contDiffOn_rodriguesBallWeight (β : ℝ) :
    ContDiffOn ℝ ⊤ (rodriguesBallWeight (n := n) β) (openUnitBall n) := by
  have hs : ContDiff ℝ ⊤ fun x : EuclideanPoint n => 1 - euclideanNormSq x := by
    unfold euclideanNormSq; fun_prop
  exact hs.contDiffOn.rpow_const_of_ne fun x hx => by
    have : euclideanNormSq x < 1 := hx
    linarith

theorem cliffordContDiffOn_rodriguesBallWeight_smul {k : ℕ} (β : ℝ)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint n)}
    (hg : CliffordContDiffOn k g U) :
    CliffordContDiffOn k (fun y => rodriguesBallWeight β y • g y) (U ∩ openUnitBall n) := by
  have h : cliffordCoordinates (fun y => rodriguesBallWeight β y • g y) =
      fun y => rodriguesBallWeight β y • cliffordCoordinates g y := by
    funext y
    simp only [cliffordCoordinates_apply, map_smul]
  show ContDiffOn ℝ k (cliffordCoordinates _) _
  rw [h]
  exact ((contDiffOn_rodriguesBallWeight β).of_le le_top |>.mono inter_subset_right).smul
    (hg.mono inter_subset_left)

/-- Integrability against the ball weight of a function continuous on the closed unit ball,
`α > −1`. -/
theorem integrable_ballWeight_smul (hn : 0 < n) {α : ℝ} (hα : -1 < α) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : EuclideanPoint n → V}
    (hG : ContinuousOn G {x | euclideanNorm x ≤ 1}) :
    Integrable fun x => ballWeight α (euclideanNorm x) • G x := by
  set B : Set (EuclideanPoint n) := {x | euclideanNorm x ≤ 1}
  have hsupp : Function.support (fun x => ballWeight α (euclideanNorm x) • G x) ⊆ B := by
    intro x hx
    by_contra hxB
    apply hx
    have : 1 < euclideanNorm x := lt_of_not_ge hxB
    simp [ballWeight_of_lt this]
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have hw2 : IntegrableOn (fun x : EuclideanPoint n => ballWeight α (euclideanNorm x))
      {x | euclideanNorm x < 2} :=
    (integrableOn_radial_ball_iff hn).2 (integrableOn_pow_smul_ballWeight hα (n - 1))
  have hw : IntegrableOn (fun x : EuclideanPoint n => ballWeight α (euclideanNorm x)) B :=
    hw2.mono_set fun x (hx : euclideanNorm x ≤ 1) => (show euclideanNorm x < 2 by linarith)
  exact hw.smul_continuousOn_of_subset hG
    (isClosed_le continuous_euclideanNorm continuous_const).measurableSet
    (isCompact_euclideanNorm_le 1) subset_rfl

/-- The Euclidean spheres of `ℝⁿ`, `n ≥ 1`, are Lebesgue-null. -/
theorem volume_euclideanNorm_eq (hn : 0 < n) (r : ℝ) :
    volume {x : EuclideanPoint n | euclideanNorm x = r} = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hmp := measurePreserving_euclideanSpaceEquiv (n := n)
  have hpre : euclideanSpaceEquiv n ⁻¹' {x : EuclideanPoint n | euclideanNorm x = r} =
      Metric.sphere 0 r := by
    ext y
    simp [euclideanNorm_euclideanSpaceEquiv]
  have hm : MeasurableSet {x : EuclideanPoint n | euclideanNorm x = r} :=
    measurableSet_eq_fun continuous_euclideanNorm.measurable measurable_const
  rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre]
  exact Measure.addHaar_sphere _ _ _

/-- On the sphere `|y| = r`, the weight `w_β = (1 − |y|²)^β` is the constant `(1 − r²)^β`. -/
theorem ballFluxMul_rodriguesBallWeight_smul {r : ℝ} (hr : 0 ≤ r) (β : ℝ)
    (G g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul 0 r G (fun y => rodriguesBallWeight β y • g y) =
      (1 - r ^ 2) ^ β • ballFluxMul 0 r G g := by
  simp only [ballFluxMul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hw : rodriguesBallWeight β (0 + r • euclideanSpaceEquiv (n + 1) u) = (1 - r ^ 2) ^ β := by
    rw [rodriguesBallWeight, zero_add, ← sq_euclideanNorm,
      euclideanNorm_smul_euclideanSpaceEquiv hr]
  simp only [cliffordCoordinates_apply, hw, mul_smul_comm, map_smul, smul_comm (r ^ n)]

/-- The flux through the spheres `|y| = r ≤ 1` of a pair continuous on the closed unit ball is
bounded. -/
theorem exists_norm_ballFluxMul_le {G g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : ContinuousOn (cliffordCoordinates G) {x | euclideanNorm x ≤ 1})
    (hg : ContinuousOn (cliffordCoordinates g) {x | euclideanNorm x ≤ 1}) :
    ∃ C, ∀ r, 0 ≤ r → r ≤ 1 → ‖ballFluxMul 0 r G g‖ ≤ C := by
  set M := cliffordMulCoord (n + 1)
  set K : Set (EuclideanPoint (n + 1)) := {x | euclideanNorm x ≤ 1}
  have hK : IsCompact (K ×ˢ K) := (isCompact_euclideanNorm_le 1).prod (isCompact_euclideanNorm_le 1)
  have hΦ : ContinuousOn (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      M (M (cliffordCoordinates G p.1) (cliffordVectorCoord (n + 1) p.2))
        (cliffordCoordinates g p.1)) (K ×ˢ K) := by
    have h1 : ContinuousOn (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
        cliffordCoordinates G p.1) (K ×ˢ K) := hG.comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
        cliffordCoordinates g p.1) (K ×ˢ K) := hg.comp continuousOn_fst fun p hp => hp.1
    have h3 : Continuous fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
        cliffordVectorCoord (n + 1) p.2 :=
      (cliffordVectorCoord (n + 1)).continuous.comp continuous_snd
    exact ((M.continuous.comp_continuousOn h1).clm_apply h3.continuousOn |>
      fun h => (M.continuous.comp_continuousOn h).clm_apply h2)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ
  refine ⟨C * (sphereMeasure (n + 1)).real univ, fun r hr0 hr1 => ?_⟩
  refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun u => ?_)
  set y := (0 : EuclideanPoint (n + 1)) + r • euclideanSpaceEquiv (n + 1) u
  have hy : y ∈ K := by
    show euclideanNorm (0 + r • euclideanSpaceEquiv (n + 1) u) ≤ 1
    rw [zero_add, euclideanNorm_smul_euclideanSpaceEquiv hr0]; exact hr1
  have hu : euclideanSpaceEquiv (n + 1) u ∈ K := by
    show euclideanNorm _ ≤ 1
    have h := euclideanNorm_smul_euclideanSpaceEquiv (zero_le_one' ℝ) u
    rw [one_smul] at h; rw [h]
  have h := hC (y, euclideanSpaceEquiv (n + 1) u) ⟨hy, hu⟩
  have he : cliffordCoordinates (fun y => G y * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
      (euclideanSpaceEquiv (n + 1) u) * g y) y = M (M (cliffordCoordinates G y)
        (cliffordVectorCoord (n + 1) (euclideanSpaceEquiv (n + 1) u)))
        (cliffordCoordinates g y) := by
    simp only [cliffordCoordinates_apply, cliffordVectorCoord_apply, M, cliffordMulCoord_apply]
  rw [norm_smul, he, norm_pow, Real.norm_of_nonneg hr0]
  calc r ^ n * ‖_‖ ≤ 1 * C := by
        gcongr
        exact pow_le_one₀ hr0 hr1
    _ = C := one_mul C

/-- **Stokes' theorem for `⟨D_α f, g⟩`** on the ball `|x| < r`, `r < 1`:
`(1 − r²)^{α+1} ∫_{|y| = r} f̄ dσ g = ∫_{|x| < r} (w_{α+1} f̄ ∂g − w_α (D_α f)‾ g)`. -/
theorem ballFluxMul_smoothConj_eq_integral_gegenbauer (α : ℝ)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : {x : EuclideanPoint (n + 1) | euclideanNorm x ≤ 1} ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hg : CliffordContDiffOn 1 g U) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (1 - r ^ 2) ^ (α + 1) • ballFluxMul 0 r (smoothConj f) g = ∫ x in euclideanBall 0 r,
      (cliffordCoordinates (fun y => rodriguesBallWeight (α + 1) y •
          (cliffordConj (f y) * smoothDirac g y)) x -
        cliffordCoordinates (fun y => rodriguesBallWeight α y •
          (cliffordConj (smoothGegenbauerStep α f y) * g y)) x) := by
  set V := U ∩ openUnitBall (n + 1)
  have hV : IsOpen V := hU.inter isOpen_openUnitBall
  have hsubV : euclideanClosedBall 0 r ⊆ V := by
    intro x hx
    have hx' : euclideanNorm x ≤ r := by simpa [euclideanClosedBall] using hx
    refine ⟨hsub (hx'.trans hr1.le), ?_⟩
    show euclideanNormSq x < 1
    rw [← sq_euclideanNorm]
    nlinarith [euclideanNorm_nonneg x]
  have hcf := (cliffordContDiffOn_smoothConj hf).mono (inter_subset_left : V ⊆ U)
  have hwg : CliffordContDiffOn 1 (fun y => rodriguesBallWeight (α + 1) y • g y) V :=
    cliffordContDiffOn_rodriguesBallWeight_smul (α + 1) hg
  rw [← ballFluxMul_rodriguesBallWeight_smul hr0.le, ballFluxMul_eq_integral hr0 hV hsubV hcf hwg]
  refine setIntegral_congr_fun (measurableSet_euclideanBall 0 r) fun x hx => ?_
  have hxV : x ∈ V := hsubV (euclideanBall_subset_euclideanClosedBall 0 r hx)
  have hdf : DifferentiableAt ℝ (cliffordCoordinates f) x :=
    ((hf : ContDiffOn ℝ 1 _ U).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hxV.1)
  have hdg : DifferentiableAt ℝ (cliffordCoordinates g) x :=
    ((hg : ContDiffOn ℝ 1 _ U).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds hxV.1)
  have h := stokes_integrand_gegenbauer hxV.2 α hdf hdg
  simp only [cliffordCoordinates_apply, ← map_sub]
  exact congrArg _ h

/-- **`D_α` is adjoint to `∂` on smooth functions** [DSS92, III.1.1.3, Proposition 1, p. 286]:
for `α > −1` and `f`, `g` of class `C¹` on an open set containing the closed unit ball of
`ℝ^{n+1}`, `⟨D_α f, g⟩_α = ⟨f, ∂g⟩_{α+1}`. -/
theorem ballInner_smoothGegenbauerStep {α : ℝ} (hα : -1 < α)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall 0 1 ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hg : CliffordContDiffOn 1 g U) :
    ballInner α (smoothGegenbauerStep α f) g = ballInner (α + 1) f (smoothDirac g) := by
  set E := euclideanCliffordCoordinateEquiv (n + 1)
  set A : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun x =>
    E (ballWeight (α + 1) (euclideanNorm x) • (cliffordConj (f x) * smoothDirac g x))
  set B : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun x =>
    E (ballWeight α (euclideanNorm x) • (cliffordConj (smoothGegenbauerStep α f x) * g x))
  set K : Set (EuclideanPoint (n + 1)) := {x | euclideanNorm x ≤ 1}
  have hK : K ⊆ U := fun x hx => hsub (by
    show euclideanNorm (x - 0) ≤ 1
    rw [sub_zero]; exact hx)
  set M := cliffordMulCoord (n + 1)
  have hcf : ContinuousOn (cliffordCoordinates (smoothConj f)) U :=
    (cliffordContDiffOn_smoothConj hf).continuousOn
  have hDg := continuousOn_cliffordCoordinates_smoothDirac hU hg
  have hDf := continuousOn_cliffordCoordinates_smoothDirac hU hf
  have hgc : ContinuousOn (cliffordCoordinates g) U := hg.continuousOn
  have hfc : ContinuousOn (cliffordCoordinates f) U := hf.continuousOn
  have hA0 : ContinuousOn (fun x => E (cliffordConj (f x) * smoothDirac g x)) U := by
    have h := (M.continuous.comp_continuousOn hcf).clm_apply hDg
    refine h.congr fun x _ => ?_
    simp only [Function.comp_apply, cliffordCoordinates_apply, smoothConj, M, E,
      cliffordMulCoord_apply]
  have hDα : ContinuousOn (cliffordCoordinates (smoothGegenbauerStep α f)) U := by
    have hι : Continuous fun x : EuclideanPoint (n + 1) => cliffordVectorCoord (n + 1) x :=
      (cliffordVectorCoord (n + 1)).continuous
    have h1 := (M.continuous.comp hι).continuousOn.clm_apply hfc
    have h2 : ContinuousOn (fun x : EuclideanPoint (n + 1) => 1 - euclideanNormSq x) U := by
      unfold euclideanNormSq; fun_prop
    have h := (h1.const_smul (-(2 * (α + 1)))).add (h2.smul hDf)
    refine h.congr fun x _ => ?_
    simp only [Function.comp_apply, cliffordCoordinates_apply, smoothGegenbauerStep, map_add,
      map_smul, M, cliffordVectorCoord_apply, cliffordMulCoord_apply, Pi.add_apply,
      Pi.smul_apply, Pi.smul_apply']
  have hB0 : ContinuousOn (fun x => E (cliffordConj (smoothGegenbauerStep α f x) * g x)) U := by
    have hc := (cliffordConjCoordinates (n + 1)).continuous.comp_continuousOn hDα
    have h := (M.continuous.comp_continuousOn hc).clm_apply hgc
    refine h.congr fun x _ => ?_
    simp only [Function.comp_apply, cliffordCoordinates_apply, cliffordConjCoordinates_apply,
      M, E, cliffordMulCoord_apply]
  have hAi : Integrable A := by
    have h := integrable_ballWeight_smul (Nat.succ_pos n) (α := α + 1) (by linarith)
      (hA0.mono hK)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [A, E, map_smul]
  have hBi : Integrable B := by
    have h := integrable_ballWeight_smul (Nat.succ_pos n) hα (hB0.mono hK)
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [B, E, map_smul]
  have hAB : ∫ x, B x = ∫ x, A x := by
    set r : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
    have hq : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 2) ∧ 1 / ((k : ℝ) + 2) < 1 := fun k => by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one (by positivity)]; linarith
    have hr0 : ∀ k, 0 < r k := fun k => by simp only [r]; linarith [(hq k).2]
    have hr1 : ∀ k, r k < 1 := fun k => by simp only [r]; linarith [(hq k).1]
    have hrt : Tendsto r atTop (𝓝 1) := by
      have h : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub h
    have hmono : Monotone fun k => euclideanBall (0 : EuclideanPoint (n + 1)) (r k) := by
      intro j k hjk x hx
      have h : r j ≤ r k := by
        simp only [r]
        gcongr
      exact lt_of_lt_of_le hx h
    have hU1 : ⋃ k, euclideanBall (0 : EuclideanPoint (n + 1)) (r k) = euclideanBall 0 1 := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        exact lt_trans hk (hr1 k)
      · intro hx
        have hx' : euclideanNorm (x - 0) < 1 := hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hx')
        refine ⟨k, ?_⟩
        show euclideanNorm (x - 0) < 1 - 1 / ((k : ℝ) + 2)
        have : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := by
          gcongr; linarith
        linarith
    have hint : ∀ k, ∫ x in euclideanBall 0 (r k), (A x - B x) =
        (1 - r k ^ 2) ^ (α + 1) • ballFluxMul 0 (r k) (smoothConj f) g := fun k => by
      rw [ballFluxMul_smoothConj_eq_integral_gegenbauer α hU hK hf hg (hr0 k) (hr1 k)]
      refine setIntegral_congr_fun (measurableSet_euclideanBall _ _) fun x hx => ?_
      have hx1 : euclideanNorm x ≤ 1 := by
        have h : euclideanNorm (x - 0) < r k := hx
        rw [sub_zero] at h
        exact (h.trans (hr1 k)).le
      simp only [A, B, E, cliffordCoordinates_apply, ballWeight_of_le hx1, sq_euclideanNorm,
        rodriguesBallWeight]
    have hlim1 : Tendsto (fun k => ∫ x in euclideanBall 0 (r k), (A x - B x)) atTop
        (𝓝 (∫ x in euclideanBall 0 1, (A x - B x))) := by
      rw [← hU1]
      exact tendsto_setIntegral_of_monotone (fun k => measurableSet_euclideanBall _ _) hmono
        (hAi.sub hBi).integrableOn
    obtain ⟨C, hC⟩ := exists_norm_ballFluxMul_le (hcf.mono hK) (hgc.mono hK)
    have hw : Tendsto (fun k => (1 - r k ^ 2) ^ (α + 1)) atTop (𝓝 0) := by
      have h : Tendsto (fun k => 1 - r k ^ 2) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hrt.pow 2)
      have h2 := (Real.continuousAt_rpow_const 0 (α + 1) (Or.inr (by linarith))).tendsto.comp h
      rwa [Real.zero_rpow (by linarith)] at h2
    have hlim0 : Tendsto (fun k => ∫ x in euclideanBall 0 (r k), (A x - B x)) atTop (𝓝 0) := by
      simp only [hint]
      refine squeeze_zero_norm (a := fun k => (1 - r k ^ 2) ^ (α + 1) * C) (fun k => ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg]
        · exact mul_le_mul_of_nonneg_left (hC _ (hr0 k).le (hr1 k).le)
            (Real.rpow_nonneg (by nlinarith [hr0 k, hr1 k]) _)
        · exact Real.rpow_nonneg (by nlinarith [hr0 k, hr1 k]) _
      · simpa using hw.mul_const C
    have hball := tendsto_nhds_unique hlim1 hlim0
    have hfull : ∫ x in euclideanBall 0 1, (A x - B x) = ∫ x, (A x - B x) := by
      refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
      have hnull := volume_euclideanNorm_eq (Nat.succ_pos n) 1
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with x hx hxb
      have h1 : ¬ euclideanNorm (x - 0) < 1 := hxb
      have h2 : euclideanNorm x ≠ 1 := hx
      rw [sub_zero] at h1
      have h3 : 1 < euclideanNorm x := lt_of_le_of_ne (not_lt.1 h1) h2.symm
      simp [A, B, ballWeight_of_lt h3]
    rw [hball, integral_sub hAi hBi] at hfull
    exact (sub_eq_zero.1 hfull.symm).symm
  simp only [ballInner, cliffordIntegral]
  exact congrArg E.symm hAB

end CliffordAnalysis
