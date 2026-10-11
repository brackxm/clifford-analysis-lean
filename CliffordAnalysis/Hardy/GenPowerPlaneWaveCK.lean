/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.GenPowerPlaneWave
import CliffordAnalysis.CKSmooth.Painleve
import CliffordAnalysis.CKSmooth.GeneralizedPower

/-!
# The generalized power plane-wave integrals are generalized powers

[DSS92, III.4.3, (4.11), p. 341]. For `α > 0` and `Pₖ ∈ M_k` the plane-wave integral

`C_α(Pₖ)(x) = ∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω)`

is monogenic on `x₀ > 0` (`Hardy/PlaneWaveGlobal.lean`) and on `x₀ = 0` equals
`|x|^α (λ_k(Re t^α) Pₖ(ξ) − λ_{k+1}(Im t^α) ξ Pₖ(ξ))` (`Hardy/GenPowerPlaneWave.lean`), which is the
value on `x₀ = 0` of the combination of generalized powers

`G = λ_k(Re t^α) CK(|x|^{α−k} Pₖ) − λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`.

The source concludes from the boundary values that the two agree on the upper half space. Here,
for `n ≥ 2`, they agree on `{0 < x₀ < |x|}` (`eqOn_planeWaveIntegral_cpow_genPower`): for `α > 0`
the principal power `z ↦ z^α` is continuous on the closed upper half plane
(`continuousWithinAt_cpow_upper`), so `C_α(Pₖ)` extends continuously to `x₀ = 0`; the difference
`C_α(Pₖ) − G` on `{0 < x₀ < |x|}`, continued by `0` to `{x₀ ≤ 0}`, is continuous on the cone
`{|x₀| < |x|}` and monogenic off `x₀ = 0`, hence monogenic by Painlevé's theorem
(`CKSmooth/Painleve.lean`), and it vanishes on `x₀ = 0`, hence everywhere by the identity theorem.
Plane-wave integrals of continuous functions are continuous (`continuous_planeWaveIntegral`). The
same argument (`eqOn_planeWaveIntegral_cpow_of_zero_fst`) gives the integrals against `ω Pₖ(ω)`,
the source's `S_α(Pₖ)`: on `x₀ = 0`, by `ω² = −1`, they are
`|x|^α (λ_{k+1}(Re t^α) ξ Pₖ(ξ) + λ_k(Im t^α) Pₖ(ξ))`
(`sphereIntegral_planeWave_cpow_mul_position`), and on `{0 < x₀ < |x|}`

`S_α(Pₖ) = λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) + λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`
  (`eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower`).

See the reference key in `references.md`.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The principal power on the closed upper half plane -/

/-- **`z ↦ z^α` is continuous on the closed upper half plane** for `Re α > 0`: off the negative real
axis it is continuous, at `0` by `Re α > 0`, and on the negative real axis from above, where the
principal logarithm is. -/
theorem continuousWithinAt_cpow_upper {α : ℂ} (hα : 0 < α.re) (z : ℂ) :
    ContinuousWithinAt (fun w : ℂ => w ^ α) {w | 0 ≤ w.im} z := by
  by_cases hz : 0 ≤ z.re ∨ z.im ≠ 0
  · exact (continuousAt_cpow_const_of_re_pos hz hα).continuousWithinAt
  simp only [not_or, not_le, not_not] at hz
  obtain ⟨hre, him⟩ := hz
  have hz0 : z ≠ 0 := fun h => by simp [h] at hre
  have hlog := continuousWithinAt_log_of_re_neg_of_im_zero hre him
  have hexp : ContinuousWithinAt (fun w => exp (log w * α)) {w | 0 ≤ w.im} z :=
    continuous_exp.continuousAt.comp_continuousWithinAt (hlog.mul continuousWithinAt_const)
  refine hexp.congr_of_eventuallyEq ?_ (cpow_def_of_ne_zero hz0 α)
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz0)] with w hw
  exact cpow_def_of_ne_zero hw α

/-- The projection `a + ib ↦ a + i max(b, 0)` onto the closed upper half plane. -/
def upperClamp (z : ℂ) : ℂ := (z.re : ℂ) + (max z.im 0 : ℝ) * I

theorem continuous_upperClamp : Continuous upperClamp := by
  unfold upperClamp
  fun_prop

theorem upperClamp_im_nonneg (z : ℂ) : 0 ≤ (upperClamp z).im := by
  simp [upperClamp]

/-- `z ↦ (a + i max(b, 0))^α`, continuous for `Re α > 0`. -/
theorem continuous_cpow_upperClamp {α : ℂ} (hα : 0 < α.re) :
    Continuous fun z => upperClamp z ^ α := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  have h := (continuousWithinAt_cpow_upper hα (upperClamp z)).comp
    continuous_upperClamp.continuousAt.continuousWithinAt (s := univ)
    (fun w _ => upperClamp_im_nonneg w)
  exact (continuousWithinAt_univ _ _).1 h

/-! ## Continuity of plane-wave integrals -/

/-- **Plane-wave integrals of continuous functions are continuous**: for `f` continuous and `h`
continuous on the sphere, `x ↦ ∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) h(ω) dσ(ω)` is continuous. -/
theorem continuous_planeWaveIntegral {f : ℂ → ℂ} (hf : Continuous f)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    Continuous (ckCoordinates (planeWaveIntegral n f h)) := by
  have harg : ∀ (p : ℝ × EuclideanPoint n) (η : unitSphere n),
      I * cauchyPlaneWaveArg (p, spherePoint η) = planeWaveCoord η p := fun p η => by
    rw [planeWaveCoord_apply]
    simp only [cauchyPlaneWaveArg, dotProduct, spherePoint]
    ring_nf
    rw [I_sq]
    ring
  set g : ℂ → ℂ := fun z => f (I * z)
  have hg : Continuous g := hf.comp (continuous_const.mul continuous_id)
  have hι : Continuous
      (fun v : EuclideanPoint n => 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) v)) :=
    (LinearMap.toContinuousLinearMap
      ((𝔈).toLinearMap ∘ₗ CliffordAlgebra.ι (euclideanQuadraticForm n))).continuous
  have hK : Continuous (planeWaveKernel (n := n) g) := by
    have hz : Continuous fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
        g (cauchyPlaneWaveArg q) := hg.comp contDiff_cauchyPlaneWaveArg.continuous
    exact ((continuous_re.comp hz).smul continuous_const).sub
      ((continuous_im.comp hz).smul (hι.comp continuous_snd))
  have heq : ckCoordinates (planeWaveIntegral n f h) = fun p => ∫ η,
      cliffordCoordMulCLM n (planeWaveKernel g (p, spherePoint η)) (h η) ∂sphereMeasure n := by
    funext p
    simp only [ckCoordinates, planeWaveIntegral, sphereIntegral, sphereCoordinates,
      LinearEquiv.apply_symm_apply]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    simp only [cliffordCoordMulCLM_apply, planeWaveKernel_spherePoint,
      LinearEquiv.symm_apply_apply, g]
    congr 4
    exact (harg p η).symm
  rw [heq]
  have hc : Continuous (Function.uncurry fun (p : ℝ × EuclideanPoint n) (η : unitSphere n) =>
      cliffordCoordMulCLM n (planeWaveKernel g (p, spherePoint η)) (h η)) :=
    ((cliffordCoordMulCLM n).continuous.comp
      (hK.comp (continuous_fst.prodMk (continuous_spherePoint.comp continuous_snd)))).clm_apply
      (h.continuous.comp continuous_snd)
  have h' := continuous_parametric_integral_of_continuous (μ := sphereMeasure n) hc isCompact_univ
  simpa [Measure.restrict_univ] using h'

/-! ## The values on `x₀ = 0` -/

/-- `(r²)^{(c − m)/2} rᵐ = r^c` for `r > 0`. -/
theorem sq_rpow_sub_div_two_mul_pow {r : ℝ} (hr : 0 < r) (c : ℝ) (m : ℕ) :
    (r ^ 2) ^ ((c - m) / 2) * r ^ m = r ^ c := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r m,
    ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

/-- **The generalized powers on `x₀ = 0`**: at `x = r ξ`,
`λ CK(|x|^{α−k} Pₖ) − μ CK(x |x|^{α−k−1} Pₖ) = r^α (λ Pₖ(ξ) − μ ξ Pₖ(ξ))`. -/
theorem genPower_combination_zero_fst {α : ℝ} {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (a b : ℝ) {r : ℝ} (hr : 0 < r)
    (η : unitSphere n) :
    a • innerGenPower (α - k) k M (0, r • euclideanSpaceEquiv n η) -
        b • outerGenPower (α - k - 1) k M (0, r • euclideanSpaceEquiv n η) =
      r ^ α • (a • sphereRestrict n M η -
        b • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
          sphereRestrict n M η)) := by
  obtain ⟨hhom, -⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have hsq : euclideanSqNorm (r • euclideanSpaceEquiv n η) = r ^ 2 := by
    have h1 := sum_sq_euclideanSpaceEquiv η
    simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum, h1, mul_one]
  have hM' : cliffordPolynomialRealize n M (r • euclideanSpaceEquiv n η) =
      r ^ k • sphereRestrict n M η := by
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hhom]
    rfl
  have e1 := sq_rpow_sub_div_two_mul_pow hr α k
  have e2 : (r ^ 2) ^ ((α - k - 1) / 2) * (r * r ^ k) = r ^ α := by
    have h := sq_rpow_sub_div_two_mul_pow hr α (k + 1)
    rw [show (((k + 1 : ℕ) : ℝ)) = k + 1 by push_cast; ring, show α - (k + 1) = α - k - 1 by ring,
      pow_succ' r k] at h
    exact h
  rw [innerGenPower_zero_fst, outerGenPower_zero_fst, hsq, hM', map_smul, smul_mul_smul_comm]
  simp only [smul_smul, smul_sub]
  congr 2
  · linear_combination a * e1
  · linear_combination b * e2

/-- **The plane-wave integral on `x₀ = 0` is the combination of generalized powers**: for `α > 0`
and `x ≠ 0`, `C_α(Pₖ)(0, x) = λ_k(Re t^α) CK(|x|^{α−k} Pₖ)(0, x) − λ_{k+1}(Im t^α)
CK(x |x|^{α−k−1} Pₖ)(0, x)`. -/
theorem planeWaveIntegral_cpow_zero_fst {α : ℝ} (hα : 0 < α) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M) (0, x) =
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGenPower (α - k) k M (0, x) -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGenPower (α - k - 1) k M (0, x) := by
  set t : EuclideanSpace ℝ (Fin n) := (euclideanSpaceEquiv n).symm x
  have ht : t ≠ 0 := fun h => hx (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  have hr : 0 < ‖t‖ := norm_pos_iff.2 ht
  set η : unitSphere n := unitSphereNormalize ht
  have hxη : x = ‖t‖ • euclideanSpaceEquiv n η := by
    simp only [η, unitSphereNormalize, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, t,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hxη, genPower_combination_zero_fst hM _ _ hr η,
    ← sphereIntegral_planeWave_cpow_mul_sphereRestrict hα hM hr η]
  simp only [planeWaveIntegral, sphereRestrictCoord_apply, sphereCoordinates_apply,
    LinearEquiv.symm_apply_apply]

/-! ## The upper half space -/

/-- The clamp `(x₀, x) ↦ (max(x₀, 0), x)`. -/
def ckUpperClamp (p : ℝ × EuclideanPoint n) : ℝ × EuclideanPoint n := (max p.1 0, p.2)

theorem continuous_ckUpperClamp : Continuous (ckUpperClamp (n := n)) := by
  unfold ckUpperClamp
  fun_prop

theorem ckUpperClamp_mem_genPowDomain {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n genPowDomain) : ckUpperClamp p ∈ axialDomain n genPowDomain := by
  rw [mem_axialDomain_genPowDomain] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt ?_ hp.2⟩
  simp only [ckUpperClamp]
  rcases le_total p.1 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg p.1]
  · rw [max_eq_left h]

theorem planeWaveIntegral_cpow_upperClamp (α : ℂ)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) (p : ℝ × EuclideanPoint n) :
    planeWaveIntegral n (fun z => upperClamp z ^ α) h p =
      planeWaveIntegral n (fun z => z ^ α) h (ckUpperClamp p) := by
  simp only [planeWaveIntegral]
  congr 1
  funext η
  congr 3
  rw [planeWaveCoord_apply, planeWaveCoord_apply]
  apply Complex.ext <;> simp [upperClamp, ckUpperClamp]

/-- **A plane-wave integral of `z^α` agreeing with a monogenic `G` on `x₀ = 0` agrees with it on
`{0 < x₀ < |x|}`**, `n ≥ 2`, `α > 0`: the difference, continued by `0` below `x₀ = 0`, is continuous
on `{|x₀| < |x|}` and monogenic off `x₀ = 0`, hence monogenic by Painlevé's theorem, and it vanishes
on `x₀ = 0`. -/
theorem eqOn_planeWaveIntegral_cpow_of_zero_fst (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G (axialDomain n genPowDomain))
    (hbd0 : ∀ x : EuclideanPoint n, x ≠ 0 →
      planeWaveIntegral n (fun z => z ^ (α : ℂ)) h (0, x) = G (0, x)) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) h) G
      (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
  set C := planeWaveIntegral n (fun z => z ^ (α : ℂ)) h
  set O := axialDomain n genPowDomain
  have hO : IsOpen O := isOpen_axialDomain isOpen_genPowDomain
  have hα' : 0 < (α : ℂ).re := by simpa using hα
  set H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p =>
    planeWaveIntegral n (fun z => upperClamp z ^ (α : ℂ)) h p - G (ckUpperClamp p) with hHdef
  have hHC : ∀ p, H p = C (ckUpperClamp p) - G (ckUpperClamp p) := fun p => by
    simp only [hHdef, planeWaveIntegral_cpow_upperClamp, C]
  have hx0 : ∀ {p : ℝ × EuclideanPoint n}, p ∈ O → p.2 ≠ 0 := fun {p} hp h0 => by
    have := (mem_axialDomain_genPowDomain.1 hp).1
    rw [h0] at this
    simp [euclideanSqNorm, euclideanNormSq] at this
  have hbd : ∀ {p : ℝ × EuclideanPoint n}, p ∈ O → p.1 ≤ 0 → H p = 0 := fun {p} hp hp0 => by
    have hc : ckUpperClamp p = (0, p.2) := by simp [ckUpperClamp, max_eq_right hp0]
    rw [hHC, hc, sub_eq_zero]
    exact hbd0 _ (hx0 hp)
  have hpos : ∀ {p : ℝ × EuclideanPoint n}, 0 ≤ p.1 → H p = C p - G p := fun {p} hp0 => by
    have hc : ckUpperClamp p = p := by simp [ckUpperClamp, max_eq_left hp0]
    rw [hHC, hc]
  -- continuity on the cone
  have hGc : ContinuousOn (ckCoordinates G) O := fun p hp =>
    (hG p hp).1.continuousAt.continuousWithinAt
  have hcont : ContinuousOn (ckCoordinates H) O := by
    have h1 :
        Continuous (ckCoordinates (planeWaveIntegral n (fun z => upperClamp z ^ (α : ℂ)) h)) :=
      continuous_planeWaveIntegral (continuous_cpow_upperClamp hα') h
    have h2 : ContinuousOn (ckCoordinates G ∘ ckUpperClamp) O :=
      hGc.comp continuous_ckUpperClamp.continuousOn fun p hp => ckUpperClamp_mem_genPowDomain hp
    have he : ckCoordinates H =
        ckCoordinates (planeWaveIntegral n (fun z => upperClamp z ^ (α : ℂ)) h) -
          ckCoordinates G ∘ ckUpperClamp := by
      funext p
      simp [ckCoordinates, hHdef]
    rw [he]
    exact h1.continuousOn.sub h2
  -- monogenic off `x₀ = 0`
  have hCm : SmoothCKMonogenicOnNhd C {p : ℝ × EuclideanPoint n | p.1 ≠ 0} :=
    smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) h
  have hW : IsOpen (O ∩ {p : ℝ × EuclideanPoint n | p.1 ≠ 0}) :=
    hO.inter (isOpen_ne_fun continuous_fst continuous_const)
  have hCG : SmoothCKMonogenicOnNhd (fun p => C p - G p)
      (O ∩ {p : ℝ × EuclideanPoint n | p.1 ≠ 0}) :=
    (hCm.mono inter_subset_right).sub hW (hG.mono inter_subset_left)
  have h0 : SmoothCKMonogenicOnNhd (fun p => (0 : ℝ) • G p) O := hG.const_smul hO 0
  have hm : SmoothCKMonogenicOnNhd H (O \ {p | p.1 = 0}) := by
    rintro p ⟨hp, hp0⟩
    rcases lt_or_gt_of_ne (show p.1 ≠ 0 from hp0) with hneg | hpos'
    · refine (h0 p hp).congr_of_eventuallyEq ?_
      have hU : O ∩ {q : ℝ × EuclideanPoint n | q.1 < 0} ∈ 𝓝 p :=
        (hO.inter (isOpen_lt continuous_fst continuous_const)).mem_nhds ⟨hp, hneg⟩
      filter_upwards [hU] with q hq
      rw [zero_smul, hbd hq.1 hq.2.le]
    · refine (hCG p ⟨hp, hpos'.ne'⟩).congr_of_eventuallyEq ?_
      have hU : {q : ℝ × EuclideanPoint n | 0 < q.1} ∈ 𝓝 p :=
        (isOpen_lt continuous_const continuous_fst).mem_nhds hpos'
      filter_upwards [hU] with q hq
      exact (hpos hq.le).symm
  have hHm : SmoothCKMonogenicOnNhd H O :=
    smoothCKMonogenicOnNhd_of_continuousOn_diff_hyperplane (by omega) hO hcont hm
  -- the identity theorem
  set e : EuclideanPoint n := standardBasisVector ⟨0, by omega⟩
  have he : 0 < euclideanSqNorm e := by
    simp only [e, euclideanSqNorm, euclideanNormSq, standardBasisVector]
    rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hzero := eqOn_of_smoothCKMonogenicOnNhd (by omega) hO
    (isPreconnected_axialDomain_genPowDomain hn) hHm h0 hO subset_rfl (p₀ := (0, e))
    (mem_axialDomain_genPowDomain.2 ⟨he, by simpa using he⟩) rfl
    fun q hq hq0 => by rw [zero_smul, hbd hq hq0.le]
  rintro p ⟨hp, hp0⟩
  have := hzero hp
  simp only [zero_smul] at this
  rw [ hpos (le_of_lt hp0), sub_eq_zero] at this
  exact this


/-- **The generalized power plane-wave integrals are generalized powers** [DSS92, III.4.3, (4.11),
p. 341, upper signs], `n ≥ 2`, `α > 0`: on `{0 < x₀ < |x|}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) =
λ_k(Re t^α) CK(|x|^{α−k} Pₖ) − λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`, the source's
`A_{m−1}(C_k(α) p_α − S_k(α) q_α) Pₖ(ξ)`: both sides continue to `x₀ = 0` and agree there. -/
theorem eqOn_planeWaveIntegral_cpow_genPower (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGenPower (α - k) k M p -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGenPower (α - k - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  exact eqOn_planeWaveIntegral_cpow_of_zero_fst hn hα _
    (((smoothCKMonogenicOnNhd_innerGenPower (α - k) hM).const_smul hO _).sub hO
      ((smoothCKMonogenicOnNhd_outerGenPower (α - k - 1) hM).const_smul hO _))
    fun x hx => planeWaveIntegral_cpow_zero_fst hα hM hx

/-! ## The integrals against `ω Pₖ(ω)` -/

/-- **The generalized power plane-wave integrals against `ω Pₖ` on `x₀ = 0`** [DSS92, III.4.3,
(4.9), p. 341], `α > 0`: at `x = r ξ`, `∫ ψ_ω(⟨x, ω⟩^α) ω Pₖ(ω) dσ(ω) =
r^α (λ_{k+1}(Re t^α) ξ Pₖ(ξ) + λ_k(Im t^α) Pₖ(ξ))`, by `ω² = −1` and the two monogenic Funk–Hecke
formulas. -/
theorem sphereIntegral_planeWave_cpow_mul_position {α : ℝ} (hα : 0 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {r : ℝ} (hr : 0 < r)
    (η : unitSphere n) :
    sphereIntegral (fun ω =>
        planeWaveHom ω (planeWaveCoord ω (0, r • euclideanSpaceEquiv n η) ^ (α : ℂ)) *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            sphereRestrict n M ω)) =
      r ^ α • (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
            sphereRestrict n M η) +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) • sphereRestrict n M η) := by
  set F₁ : ℝ → ℝ := fun t => ((t : ℂ) ^ (α : ℂ)).re
  set F₂ : ℝ → ℝ := fun t => ((t : ℂ) ^ (α : ℂ)).im
  have hcp : Continuous fun t : ℝ => (t : ℂ) ^ (α : ℂ) :=
    continuous_ofReal_cpow_const (by simpa using hα)
  have hF₁c : Continuous F₁ := continuous_re.comp hcp
  have hF₂c : Continuous F₂ := continuous_im.comp hcp
  have hinner : Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_subtype_val.inner continuous_const
  have hsplit : ∀ ω : unitSphere n,
      planeWaveHom ω (planeWaveCoord ω (0, r • euclideanSpaceEquiv n η) ^ (α : ℂ)) *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            sphereRestrict n M ω) =
        r ^ α • (F₁ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              sphereRestrict n M ω) +
          F₂ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n M ω) := fun ω => by
    have hpow : planeWaveCoord ω (0, r • euclideanSpaceEquiv n η) ^ (α : ℂ) =
        ((r ^ α : ℝ) : ℂ) * ((inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η : ℝ) : ℂ) ^ (α : ℂ) := by
      rw [planeWaveCoord_smul, ofReal_zero, zero_mul, add_zero, ofReal_mul, ofReal_mul_cpow hr,
        ofReal_cpow hr.le]
    have hιι := ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv ω)
    rw [hpow, planeWaveHom_apply, re_ofReal_mul, im_ofReal_mul, sub_mul,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mul_assoc, ← mul_assoc, hιι,
      neg_one_mul, smul_neg, sub_neg_eq_add, smul_add, smul_smul, smul_smul]
  have hpos : ∀ ω : unitSphere n,
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        sphereRestrict n M ω = sphereRestrict n (polynomialPosition M) ω := fun ω => by
    simp only [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  simp_rw [hsplit]
  rw [sphereIntegral_smul, sphereIntegral_add,
    sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic hF₁c.continuousOn hM η,
    sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic hF₂c.continuousOn hM η]
  · simp_rw [hpos]
    exact integrable_sphereCoordinates
      (continuous_sphereCoordinates_smul_sphereRestrict (hF₁c.comp hinner) _)
  · exact integrable_sphereCoordinates
      (continuous_sphereCoordinates_smul_sphereRestrict (hF₂c.comp hinner) M)

/-- On `x₀ = 0`, the plane-wave integral against `ω Pₖ` is the combination of generalized powers. -/
theorem planeWaveIntegral_cpow_sphereMulWeight_zero_fst {α : ℝ} (hα : 0 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)) (0, x) =
      funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGenPower (α - k - 1) k M (0, x) +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGenPower (α - k) k M (0, x) := by
  set t : EuclideanSpace ℝ (Fin n) := (euclideanSpaceEquiv n).symm x
  have ht : t ≠ 0 := fun h => hx (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  have hr : 0 < ‖t‖ := norm_pos_iff.2 ht
  set η : unitSphere n := unitSphereNormalize ht
  have hxη : x = ‖t‖ • euclideanSpaceEquiv n η := by
    simp only [η, unitSphereNormalize, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, t,
      ContinuousLinearEquiv.apply_symm_apply]
  have hc := genPower_combination_zero_fst (α := α) hM
    (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im))
    (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re)) hr η
  simp only [neg_smul, sub_neg_eq_add] at hc
  rw [hxη, add_comm, hc, add_comm, ← sphereIntegral_planeWave_cpow_mul_position hα hM hr η]
  simp only [planeWaveIntegral, sphereMulWeight, ContinuousMap.coe_mk, cliffordCoordMulCLM_apply,
    LinearEquiv.symm_apply_apply, sphereRestrictCoord_apply, sphereCoordinates_apply, spherePoint]

/-- **The plane-wave integrals against `ω Pₖ` are generalized powers** [DSS92, III.4.3, (4.11),
p. 341, upper signs], `n ≥ 2`, `α > 0`: on `{0 < x₀ < |x|}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ(ω) dσ(ω) =
λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) + λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`, the source's
`S_α^+(Pₖ) = A_{m−1}(C_{k+1}(α) q_α + S_{k−1}(α) p_α) Pₖ(ξ)`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGenPower (α - k - 1) k M p +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGenPower (α - k) k M p)
      (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  exact eqOn_planeWaveIntegral_cpow_of_zero_fst hn hα _
    (((smoothCKMonogenicOnNhd_outerGenPower (α - k - 1) hM).const_smul hO _).add hO
      ((smoothCKMonogenicOnNhd_innerGenPower (α - k) hM).const_smul hO _))
    fun x hx => planeWaveIntegral_cpow_sphereMulWeight_zero_fst hα hM hx

end CliffordAnalysis
