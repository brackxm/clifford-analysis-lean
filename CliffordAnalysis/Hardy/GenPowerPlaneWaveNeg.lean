/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.FunkHeckeIntegrable

/-!
# (4.11) for `−1 < α ≤ 0`

[DSS92, III.4.3, (4.8)–(4.11), p. 341] states (4.11) for `Re α > −1`: on `{0 < x₀ < |x|}`

`C_α(Pₖ) = λ_k(Re t^α) CK(|x|^{α−k} Pₖ) − λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`,
`S_α(Pₖ) = λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) + λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`

(`eqOn_planeWaveIntegral_cpow_genPower_of_neg_one_lt`,
`eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_of_neg_one_lt`), the library's
`Hardy/GenPowerPlaneWaveCK.lean` having `α > 0`. The argument there needs the plane-wave integral
continuous up to `x₀ = 0`, which for `α ≤ 0` does not follow from `z^α` being continuous. Here:

* by the Funk–Hecke reduction for integrable profiles (`Hardy/FunkHeckeIntegrable.lean`), at
  `(s, x)`, `x ≠ 0`, `r = |x|`, `∫ ψ_ω(c (⟨x, ω⟩ + i s)^α) Pₖ dσ = λ_k(f₁) Pₖ(x/r) − λ_{k+1}(f₂)
  (x/r) Pₖ(x/r)`, `f₁ + i f₂ = c (r · + i s)^α` (`planeWaveIntegral_cmul_cpow_eq`);
* the constants `λ_j(g((r t + i s)^α))` are continuous in `(s, r)` on `s ≥ 0`, `r > 0`
  (`continuousWithinAt_funkHeckeCoefficient_cpow`): `λ_j(F)` is one integral against the zonal
  kernel at a fixed point (`funkHeckeCoefficient_eq`), the integrand is dominated by
  `C |⟨ω, η₀⟩|^α` off the null great sphere (`ae_inner_ne_zero`, `norm_cpow_le_abs_rpow`), and
  `z^α` is continuous within the closed upper half plane off `0`
  (`continuousWithinAt_cpow_upper_of_ne_zero`);
* so `x ↦ C(max(x₀, 0), x)` is continuous off the axis
  (`continuousOn_planeWaveIntegral_cmul_cpow_upperClamp`), and Painlevé's theorem with the
  identity theorem (`eqOn_of_zero_fst_of_continuousOn_upperClamp`) carries (4.9)
  (`sphereIntegral_planeWave_cpow_mul_sphereRestrict_of_neg_one_lt`) into the cone.

The integrals against `ω Pₖ` are those of `−i z^α` against `Pₖ` (`planeWaveIntegral_neg_I_mul`).

See the reference key in `references.md`.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology

namespace CliffordAnalysis

variable {n : ℕ}

/-- The great sphere `⟨ω, η⟩ = 0` is `σ`-null, `n ≥ 2`. -/
theorem ae_inner_ne_zero (hn : 2 ≤ n) (η : unitSphere n) :
    ∀ᵐ ω : unitSphere n ∂sphereMeasure n, inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ≠ 0 := by
  have hφ : Measurable fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    (continuous_subtype_val.inner continuous_const).measurable
  rw [ae_iff]
  have hset : {ω : unitSphere n | ¬inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ≠ 0} =
      (fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ⁻¹' {0} := by
    ext ω; simp
  rw [hset, ← Measure.map_apply hφ (measurableSet_singleton 0), map_inner_eq_withDensity hn η,
    withDensity_apply _ (measurableSet_singleton 0)]
  refine setLIntegral_measure_zero _ _ ?_
  rw [Measure.restrict_apply (measurableSet_singleton 0)]
  exact measure_mono_null inter_subset_left (Real.volume_singleton)

/-- `‖(a + i s)^α‖ ≤ |a|^α` for `a ≠ 0` and `α ≤ 0`. -/
theorem norm_cpow_le_abs_rpow {α : ℝ} (hα : α ≤ 0) {a : ℝ} (ha : a ≠ 0) (s : ℝ) :
    ‖((a : ℂ) + s * I) ^ (α : ℂ)‖ ≤ |a| ^ α := by
  rw [norm_cpow_real]
  refine Real.rpow_le_rpow_of_nonpos (abs_pos.2 ha) ?_ hα
  have : ‖((a : ℂ) + s * I)‖ = Real.sqrt (a ^ 2 + s ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp [sq]
  rw [this, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])

/-- **`z ↦ z^α` is continuous within the closed upper half plane off `0`**, every `α`. -/
theorem continuousWithinAt_cpow_upper_of_ne_zero (α : ℂ) {z : ℂ} (hz : z ≠ 0) :
    ContinuousWithinAt (fun w : ℂ => w ^ α) {w | 0 ≤ w.im} z := by
  by_cases hs : z ∈ slitPlane
  · exact (continuousAt_cpow_const hs).continuousWithinAt
  rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
  obtain ⟨hre, him⟩ := hs
  have hre' : z.re < 0 := lt_of_le_of_ne hre fun h => hz (Complex.ext (by simpa using h)
    (by simpa using him))
  have hlog := continuousWithinAt_log_of_re_neg_of_im_zero hre' him
  have hexp : ContinuousWithinAt (fun w => exp (log w * α)) {w | 0 ≤ w.im} z :=
    continuous_exp.continuousAt.comp_continuousWithinAt (hlog.mul continuousWithinAt_const)
  refine hexp.congr_of_eventuallyEq ?_ (cpow_def_of_ne_zero hz α)
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz)] with w hw
  exact cpow_def_of_ne_zero hw α

/-- A point of the sphere, `n ≥ 1`. -/
theorem exists_mem_unitSphere (hn : 1 ≤ n) : Nonempty (unitSphere n) :=
  ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩

/-- **The Funk–Hecke constants of `g((r t + i s)^α)` are continuous in `(s, r)`** on `s ≥ 0`,
`r > 0`, for `−1 < α ≤ 0`, `n ≥ 2` and `g` continuous with `|g w| ≤ K ‖w‖`: one integral against the
zonal kernel at a fixed point, dominated by `K M (r₀/2)^α |⟨ω, η₀⟩|^α`. -/
theorem continuousWithinAt_funkHeckeCoefficient_cpow (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    (hα0 : α ≤ 0) (j : ℕ) {g : ℂ → ℝ} (hg : Continuous g) {K : ℝ} (hK : ∀ w, |g w| ≤ K * ‖w‖)
    {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2}) :
    ContinuousWithinAt (fun q : ℝ × ℝ => funkHeckeCoefficient n j
        (fun t => g ((((q.2 * t : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ))))
      {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2} q₀ := by
  obtain ⟨η₀⟩ := exists_mem_unitSphere (n := n) (by omega)
  set Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2}
  set φ : unitSphere n → ℝ := fun ω => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η₀
  have hφc : Continuous φ := continuous_subtype_val.inner continuous_const
  simp_rw [funkHeckeCoefficient_eq j _ η₀]
  refine ContinuousWithinAt.div_const ?_ _
  obtain ⟨MZ, hMZ⟩ := exists_abs_le_of_continuous_unitSphere (continuous_zonalKernel_left j η₀)
  set r₁ : ℝ := q₀.2 / 2
  have hr₁ : 0 < r₁ := by simp only [r₁]; linarith [hq₀.2]
  set bound : unitSphere n → ℝ := fun ω => |K| * |MZ| * (r₁ ^ α * |φ ω| ^ α)
  have hbi : Integrable bound (sphereMeasure n) :=
    ((integrable_abs_inner_rpow hn hα η₀).const_mul (r₁ ^ α)).const_mul (|K| * |MZ|)
  have hmeas : ∀ q : ℝ × ℝ, Measurable fun ω : unitSphere n =>
      g ((((q.2 * φ ω : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ)) * zonalKernel n j ω η₀ := fun q =>
    (hg.measurable.comp ((Complex.measurable_ofReal.comp
      (measurable_const.mul hφc.measurable)).add measurable_const |>.pow_const _)).mul
      (continuous_zonalKernel_left j η₀).measurable
  have hnear : ∀ᶠ q in 𝓝[Q] q₀, r₁ ≤ q.2 := by
    have : ∀ᶠ q in 𝓝 q₀, r₁ < q.2 :=
      (continuous_snd.tendsto q₀).eventually (lt_mem_nhds (by simp only [r₁]; linarith [hq₀.2]))
    filter_upwards [nhdsWithin_le_nhds this] with q hq using hq.le
  refine continuousWithinAt_of_dominated (bound := bound)
    (Eventually.of_forall fun q => (hmeas q).aestronglyMeasurable) ?_ hbi ?_
  · filter_upwards [hnear, self_mem_nhdsWithin] with q hq hqQ
    filter_upwards [ae_inner_ne_zero hn η₀] with ω hω
    have hq2 : 0 < q.2 := hqQ.2
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |g ((((q.2 * φ ω : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ))| ≤
        |K| * (r₁ ^ α * |φ ω| ^ α) := by
      refine (hK _).trans ?_
      have hn1 := norm_cpow_le_abs_rpow hα0 (mul_ne_zero hq2.ne' hω) q.1
      have hn2 : |q.2 * φ ω| ^ α ≤ r₁ ^ α * |φ ω| ^ α := by
        rw [abs_mul, abs_of_pos hq2, Real.mul_rpow hq2.le (abs_nonneg _)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hr₁ hq hα0)
          (Real.rpow_nonneg (abs_nonneg _) _)
      calc K * ‖(((q.2 * φ ω : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ)‖
          ≤ |K| * ‖(((q.2 * φ ω : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (le_abs_self K) (norm_nonneg _)
        _ ≤ |K| * (r₁ ^ α * |φ ω| ^ α) :=
            mul_le_mul_of_nonneg_left (hn1.trans hn2) (abs_nonneg K)
    calc |g ((((q.2 * φ ω : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ))| * |zonalKernel n j ω η₀|
        ≤ (|K| * (r₁ ^ α * |φ ω| ^ α)) * |MZ| :=
          mul_le_mul h1 ((hMZ ω).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
      _ = bound ω := by simp only [bound]; ring
  · filter_upwards [ae_inner_ne_zero hn η₀] with ω hω
    refine ContinuousWithinAt.mul ?_ continuousWithinAt_const
    have hb : ContinuousWithinAt (fun q : ℝ × ℝ => (((q.2 * φ ω : ℝ) : ℂ) + q.1 * I)) Q q₀ :=
      (((Complex.continuous_ofReal.comp (continuous_snd.mul continuous_const)).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).continuousWithinAt
    have hb0 : (((q₀.2 * φ ω : ℝ) : ℂ) + q₀.1 * I) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      rcases this with h | h
      · exact hq₀.2.ne' h
      · exact hω h
    have hmaps : MapsTo (fun q : ℝ × ℝ => (((q.2 * φ ω : ℝ) : ℂ) + q.1 * I)) Q {w | 0 ≤ w.im} :=
      fun q hq => by simpa using hq.1
    exact hg.continuousAt.comp_continuousWithinAt
      ((continuousWithinAt_cpow_upper_of_ne_zero (α : ℂ) hb0).comp
        (f := fun q : ℝ × ℝ => (((q.2 * φ ω : ℝ) : ℂ) + q.1 * I)) hb hmaps)

/-- **The plane-wave integrals of `c z^α` off the axis through Funk–Hecke**, `n ≥ 2`,
`−1 < α ≤ 0`: at `(s, x)`, `x ≠ 0`, `r = |x|`,
`∫ ψ_ω(c (⟨x, ω⟩ + i s)^α) Pₖ(ω) dσ(ω) = λ_k(f₁) Pₖ(x/r) − λ_{k+1}(f₂) (x/r) Pₖ(x/r)`,
`f₁ + i f₂ = c (r · + i s)^α`. -/
theorem planeWaveIntegral_cmul_cpow_eq (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (hα0 : α ≤ 0) (c : ℂ)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℝ)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    planeWaveIntegral n (fun z => c * z ^ (α : ℂ)) (sphereRestrictCoord n M) (s, x) =
      funkHeckeCoefficient n k (fun t => (c * ((((‖(euclideanSpaceEquiv n).symm x‖ * t : ℝ) : ℂ) +
          s * I) ^ (α : ℂ))).re) •
          cliffordPolynomialRealize n M (‖(euclideanSpaceEquiv n).symm x‖⁻¹ • x) -
        funkHeckeCoefficient n (k + 1)
          (fun t => (c * ((((‖(euclideanSpaceEquiv n).symm x‖ * t : ℝ) : ℂ) +
            s * I) ^ (α : ℂ))).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (‖(euclideanSpaceEquiv n).symm x‖⁻¹ • x) *
            cliffordPolynomialRealize n M (‖(euclideanSpaceEquiv n).symm x‖⁻¹ • x)) := by
  set t : EuclideanSpace ℝ (Fin n) := (euclideanSpaceEquiv n).symm x
  have ht : t ≠ 0 := fun h => hx (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  set r := ‖t‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 ht
  set η : unitSphere n := unitSphereNormalize ht
  have hη : euclideanSpaceEquiv n η = r⁻¹ • x := by
    simp only [η, unitSphereNormalize, map_smul, t, ContinuousLinearEquiv.apply_symm_apply, r]
  have hxη : x = r • euclideanSpaceEquiv n η := by
    rw [hη, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hφc : Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_subtype_val.inner continuous_const
  have hmeas : Measurable fun t : ℝ => c * ((((r * t : ℝ) : ℂ) + s * I) ^ (α : ℂ)) :=
    measurable_const.mul ((Complex.measurable_ofReal.comp (measurable_const.mul measurable_id)).add
      measurable_const |>.pow_const _)
  have hint : ∀ g : ℂ → ℝ, Measurable g → (∀ z, |g z| ≤ ‖z‖) →
      Integrable (fun ω : unitSphere n => g (c * ((((r * inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :
        ℝ) : ℂ) + s * I) ^ (α : ℂ)))) (sphereMeasure n) := fun g hg hgz => by
    refine (((integrable_abs_inner_rpow hn hα η).const_mul (r ^ α)).const_mul ‖c‖).mono'
      ((hg.comp (hmeas.comp hφc.measurable)).aestronglyMeasurable) ?_
    filter_upwards [ae_inner_ne_zero hn η] with ω hω
    rw [Real.norm_eq_abs]
    refine (hgz _).trans ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    refine (norm_cpow_le_abs_rpow hα0 (mul_ne_zero hr.ne' hω) s).trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
  have hrepr := sphereIntegral_planeWave_mul_sphereRestrict_of_integrable
    (f := fun z => c * z ^ (α : ℂ)) (x₀ := s) (r := r) (η := η)
    (Complex.measurable_re.comp hmeas) (Complex.measurable_im.comp hmeas)
    (hint _ Complex.measurable_re fun z => Complex.abs_re_le_norm z)
    (hint _ Complex.measurable_im fun z => Complex.abs_im_le_norm z) hM
  rw [hxη]
  simp only [planeWaveIntegral, sphereRestrictCoord_apply, sphereCoordinates_apply,
    LinearEquiv.symm_apply_apply]
  rw [hrepr, sphereRestrict_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The plane-wave integrals of `c z^α` are continuous up to `x₀ = 0` from above**, off the axis,
`n ≥ 2`, `−1 < α ≤ 0`: `p ↦ C(max(x₀, 0), x)` is continuous on `{x ≠ 0}`. -/
theorem continuousOn_planeWaveIntegral_cmul_cpow_upperClamp (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    (hα0 : α ≤ 0) (c : ℂ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    ContinuousOn (fun p => ckCoordinates
      (planeWaveIntegral n (fun z => c * z ^ (α : ℂ)) (sphereRestrictCoord n M)) (ckUpperClamp p))
      {p : ℝ × EuclideanPoint n | p.2 ≠ 0} := by
  set S : Set (ℝ × EuclideanPoint n) := {p | p.2 ≠ 0}
  have hS : IsOpen S := isOpen_ne_fun continuous_snd continuous_const
  set nr : ℝ × EuclideanPoint n → ℝ := fun p => ‖(euclideanSpaceEquiv n).symm p.2‖
  have hnr : Continuous nr :=
    continuous_norm.comp ((euclideanSpaceEquiv n).symm.continuous.comp continuous_snd)
  have hnr0 : ∀ p ∈ S, 0 < nr p := fun p hp => norm_pos_iff.2 fun h => hp (by
    simpa using congrArg (euclideanSpaceEquiv n) h)
  set q : ℝ × EuclideanPoint n → ℝ × ℝ := fun p => (max p.1 0, nr p)
  have hq : Continuous q := (continuous_fst.max continuous_const).prodMk hnr
  have hqQ : MapsTo q S {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2} := fun p hp =>
    ⟨le_max_right _ _, hnr0 p hp⟩
  set w : ℝ × EuclideanPoint n → EuclideanPoint n := fun p => (nr p)⁻¹ • p.2
  have hw : ContinuousOn w S :=
    ((hnr.continuousOn.inv₀ fun p hp => (hnr0 p hp).ne').smul continuous_snd.continuousOn)
  set A : ℝ × ℝ → ℝ := fun q => funkHeckeCoefficient n k
    (fun t => (c * ((((q.2 * t : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ))).re)
  set B : ℝ × ℝ → ℝ := fun q => funkHeckeCoefficient n (k + 1)
    (fun t => (c * ((((q.2 * t : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ))).im)
  have hA : ContinuousOn (A ∘ q) S := fun p hp =>
    (continuousWithinAt_funkHeckeCoefficient_cpow hn hα hα0 k
      (g := fun w => (c * w).re) (continuous_re.comp (continuous_const.mul continuous_id))
      (K := ‖c‖) (fun w => (Complex.abs_re_le_norm _).trans (by rw [norm_mul]))
      (hqQ hp)).comp hq.continuousWithinAt hqQ
  have hB : ContinuousOn (B ∘ q) S := fun p hp =>
    (continuousWithinAt_funkHeckeCoefficient_cpow hn hα hα0 (k + 1)
      (g := fun w => (c * w).im) (continuous_im.comp (continuous_const.mul continuous_id))
      (K := ‖c‖) (fun w => (Complex.abs_im_le_norm _).trans (by rw [norm_mul]))
      (hqQ hp)).comp hq.continuousWithinAt hqQ
  have hR : ContinuousOn (fun p => 𝔈 (cliffordPolynomialRealize n M (w p))) S :=
    (cliffordPolynomialRealize_smooth M).continuous.comp_continuousOn hw
  have hR' : ContinuousOn
      (fun p => 𝔈 (cliffordPolynomialRealize n (polynomialPosition M) (w p))) S :=
    (cliffordPolynomialRealize_smooth (polynomialPosition M)).continuous.comp_continuousOn hw
  refine ((hA.smul hR).sub (hB.smul hR')).congr fun p hp => ?_
  simp only [ckCoordinates, ckUpperClamp]
  rw [planeWaveIntegral_cmul_cpow_eq hn hα hα0 c hM _ hp, map_sub, map_smul, map_smul,
    cliffordPolynomialRealize_polynomialPosition]
  rfl

/-! ## (4.11) for `−1 < α ≤ 0` -/

/-- **A solution off `x₀ = 0`, continuous up to it from above, agreeing on `x₀ = 0` with a monogenic
`G` agrees with it on `{0 < x₀ < |x|}`**, `n ≥ 2`: Painlevé's theorem and the identity theorem, as
in `eqOn_planeWaveIntegral_cpow_of_zero_fst`, with the continuity as a hypothesis. -/
theorem eqOn_of_zero_fst_of_continuousOn_upperClamp (hn : 2 ≤ n)
    {C G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hCm : SmoothCKMonogenicOnNhd C {p : ℝ × EuclideanPoint n | p.1 ≠ 0})
    (hcont : ContinuousOn (fun p => ckCoordinates C (ckUpperClamp p))
      {p : ℝ × EuclideanPoint n | p.2 ≠ 0})
    (hG : SmoothCKMonogenicOnNhd G (axialDomain n genPowDomain))
    (hbd0 : ∀ x : EuclideanPoint n, x ≠ 0 → C (0, x) = G (0, x)) :
    EqOn C G (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
  set O := axialDomain n genPowDomain
  have hO : IsOpen O := isOpen_axialDomain isOpen_genPowDomain
  set H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p =>
    C (ckUpperClamp p) - G (ckUpperClamp p) with hHdef
  have hx0 : ∀ {p : ℝ × EuclideanPoint n}, p ∈ O → p.2 ≠ 0 := fun {p} hp h0 => by
    have := (mem_axialDomain_genPowDomain.1 hp).1
    rw [h0] at this
    simp [euclideanSqNorm, euclideanNormSq] at this
  have hbd : ∀ {p : ℝ × EuclideanPoint n}, p ∈ O → p.1 ≤ 0 → H p = 0 := fun {p} hp hp0 => by
    have hc : ckUpperClamp p = (0, p.2) := by simp [ckUpperClamp, max_eq_right hp0]
    simp only [hHdef, hc, sub_eq_zero]
    exact hbd0 _ (hx0 hp)
  have hpos : ∀ {p : ℝ × EuclideanPoint n}, 0 ≤ p.1 → H p = C p - G p := fun {p} hp0 => by
    have hc : ckUpperClamp p = p := by simp [ckUpperClamp, max_eq_left hp0]
    simp only [hHdef, hc]
  have hGc : ContinuousOn (ckCoordinates G) O := fun p hp =>
    (hG p hp).1.continuousAt.continuousWithinAt
  have hcontH : ContinuousOn (ckCoordinates H) O := by
    have h2 : ContinuousOn (ckCoordinates G ∘ ckUpperClamp) O :=
      hGc.comp continuous_ckUpperClamp.continuousOn fun p hp => ckUpperClamp_mem_genPowDomain hp
    have he : ckCoordinates H = (fun p => ckCoordinates C (ckUpperClamp p)) -
        ckCoordinates G ∘ ckUpperClamp := by
      funext p
      simp [ckCoordinates, hHdef]
    rw [he]
    exact (hcont.mono fun p hp => hx0 hp).sub h2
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
    smoothCKMonogenicOnNhd_of_continuousOn_diff_hyperplane (by omega) hO hcontH hm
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
  rw [hpos (le_of_lt hp0), sub_eq_zero] at this
  exact this

/-- On `x₀ = 0`, for `α > −1`, the plane-wave integral is the combination of generalized powers. -/
theorem planeWaveIntegral_cpow_zero_fst_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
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
    ← sphereIntegral_planeWave_cpow_mul_sphereRestrict_of_neg_one_lt hn hα hM hr η]
  simp only [planeWaveIntegral, sphereRestrictCoord_apply, sphereCoordinates_apply,
    LinearEquiv.symm_apply_apply]

/-- **(4.11) for `−1 < α ≤ 0`** [DSS92, III.4.3, (4.11), p. 341, upper signs], `n ≥ 2`: on
`{0 < x₀ < |x|}`, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) =
λ_k(Re t^α) CK(|x|^{α−k} Pₖ) − λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`; `t^α` is not continuous at
`0`, and the continuity up to `x₀ = 0` comes from the Funk–Hecke reduction with dominated
convergence (`continuousOn_planeWaveIntegral_cmul_cpow_upperClamp`). -/
theorem eqOn_planeWaveIntegral_cpow_genPower_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGenPower (α - k) k M p -
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGenPower (α - k - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have h1 : (fun z : ℂ => (1 : ℂ) * z ^ (α : ℂ)) = fun z => z ^ (α : ℂ) :=
    funext fun z => one_mul _
  have hcont := continuousOn_planeWaveIntegral_cmul_cpow_upperClamp hn hα hα0 1 hM
  rw [h1] at hcont
  exact eqOn_of_zero_fst_of_continuousOn_upperClamp hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) _) hcont
    (((smoothCKMonogenicOnNhd_innerGenPower (α - k) hM).const_smul hO _).sub hO
      ((smoothCKMonogenicOnNhd_outerGenPower (α - k - 1) hM).const_smul hO _))
    fun x hx => planeWaveIntegral_cpow_zero_fst_of_neg_one_lt hn hα hM hx

/-- On `x₀ = 0`, for `−1 < α ≤ 0`, the plane-wave integral against `ω Pₖ` is the combination of
generalized powers. -/
theorem planeWaveIntegral_cpow_sphereMulWeight_zero_fst_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)) (0, x) =
      funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGenPower (α - k - 1) k M (0, x) +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGenPower (α - k) k M (0, x) := by
  rw [← planeWaveIntegral_neg_I_mul, planeWaveIntegral_cmul_cpow_eq hn hα hα0 (-I) hM 0 hx]
  set t : EuclideanSpace ℝ (Fin n) := (euclideanSpaceEquiv n).symm x
  have ht : t ≠ 0 := fun h => hx (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  set r := ‖t‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 ht
  set η : unitSphere n := unitSphereNormalize ht
  have hη : euclideanSpaceEquiv n η = r⁻¹ • x := by
    simp only [η, unitSphereNormalize, map_smul, t, ContinuousLinearEquiv.apply_symm_apply, r]
  have hxη : x = r • euclideanSpaceEquiv n η := by
    rw [hη, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hpow : ∀ u : ℝ, ((r * u : ℝ) + ((0 : ℝ) : ℂ) * I : ℂ) ^ (α : ℂ) =
      ((r ^ α : ℝ) : ℂ) * (u : ℂ) ^ (α : ℂ) := fun u => by
    rw [ofReal_zero, zero_mul, add_zero, ofReal_mul, ofReal_mul_cpow hr, ofReal_cpow hr.le]
  have hre : (fun u : ℝ => (-I * (((r * u : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) ^ (α : ℂ)).re) =
      fun u : ℝ => r ^ α * ((u : ℂ) ^ (α : ℂ)).im := funext fun u => by
    rw [hpow]; simp [Complex.mul_re, Complex.mul_im]
  have him : (fun u : ℝ => (-I * (((r * u : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) ^ (α : ℂ)).im) =
      fun u : ℝ => (-r ^ α) * ((u : ℂ) ^ (α : ℂ)).re := funext fun u => by
    rw [hpow]; simp [Complex.mul_re, Complex.mul_im]
  rw [hre, him, funkHeckeCoefficient_const_mul, funkHeckeCoefficient_const_mul, ← hη]
  have hc := genPower_combination_zero_fst (α := α) hM
    (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im))
    (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re)) hr η
  rw [sphereRestrict_apply] at hc
  rw [hxη]
  linear_combination (norm := module) -hc

/-- **(4.11) against `ω Pₖ` for `−1 < α ≤ 0`** [DSS92, III.4.3, (4.11), p. 341, upper signs],
`n ≥ 2`: on `{0 < x₀ < |x|}`, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ(ω) dσ(ω) =
λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) + λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGenPower (α - k - 1) k M p +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGenPower (α - k) k M p)
      (axialDomain n genPowDomain ∩ {p | 0 < p.1}) := by
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have hcont := continuousOn_planeWaveIntegral_cmul_cpow_upperClamp hn hα hα0 (-I) hM
  rw [planeWaveIntegral_neg_I_mul] at hcont
  exact eqOn_of_zero_fst_of_continuousOn_upperClamp hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) _) hcont
    (((smoothCKMonogenicOnNhd_outerGenPower (α - k - 1) hM).const_smul hO _).add hO
      ((smoothCKMonogenicOnNhd_innerGenPower (α - k) hM).const_smul hO _))
    fun x hx => planeWaveIntegral_cpow_sphereMulWeight_zero_fst_of_neg_one_lt hn hα hα0 hM hx

end CliffordAnalysis
