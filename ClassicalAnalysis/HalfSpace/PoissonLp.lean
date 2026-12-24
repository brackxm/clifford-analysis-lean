/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PoissonKernel
public import ClassicalAnalysis.Lp.TranslationContinuity
public import ClassicalAnalysis.Lp.YoungConvolution

/-!
# The half-space Poisson integral on `Lᵖ`, `1 ≤ p < ∞`: contraction and approximate identity

For `g : ℝⁿ → F` measurable, `F` a real normed space, and `z > 0`, the Poisson integral
`P_z ∗ g (x) = ∫ P_z(x − y) g(y) dy` satisfies `‖P_z ∗ g‖_p ≤ ‖g‖_p` for `1 ≤ p < ∞`
(`eLpNorm_poisson_le`), in `lintegral` form `∫ |P_z ∗ g|ᵖ ≤ ∫ |g|ᵖ` for real `p ≥ 1`
(`lintegral_eNorm_poisson_rpow_le`). For `g ∈ Lᵖ`,
`F` complete:

* `tendsto_eLpNorm_poisson_sub` — **`P_z ∗ g → g` in `Lᵖ`** as `z → 0⁺`;
* `iSup_eLpNorm_poisson_eq` — `sup_{z>0} ‖P_z ∗ g‖_p = ‖g‖_p`;
* `ae_eq_of_poisson_eq` — the Poisson integrals of `g ∈ Lᵖ` determine `g` almost everywhere;
* `halfSpaceExt_add_eq_integral_poisson` — **the semigroup property** of the Poisson–Fourier
  extension of `G ∈ L²`: `𝓕⁻(e^{−2π|ξ|(z+s)}G) = P_s ∗ 𝓕⁻(e^{−2π|ξ|z}G)`.

## The argument

`|P_z ∗ g(x)| ≤ ∫ |g(y)| P_z(x − y) dy` (`P_z > 0`), and Young's inequality
(`lintegral_convolution_rpow_le`) with the exponents `(p, 1; p)` bounds the `p`-th power integral by
`∫ |g|ᵖ (∫ P_z)ᵖ = ∫ |g|ᵖ`, the Poisson kernel having integral one (`integral_halfSpacePoisson`).
For the limit, `P_z ∗ g(x) − g(x) = ∫ P_z(y)(g(x − y) − g(x)) dy` almost everywhere; Jensen's
inequality for the probability density `P_z` and Tonelli bound `‖P_z ∗ g − g‖_pᵖ` by
`∫ P_z(y) ω(y) dy = ∫ P_1(u) ω(zu) du`, `ω(y) = ‖g(· − y) − g‖_pᵖ`, which tends to `0` by dominated
convergence: `ω ≤ (2‖g‖_p)ᵖ`, and `ω(y) → 0` as `y → 0`, translation being continuous in `Lᵖ`
(`ClassicalAnalysis/Lp/TranslationContinuity.lean`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `∫ P_z = 1` as a `lintegral`. -/
private theorem lintegral_ofReal_halfSpacePoisson {z : ℝ} (hz : 0 < z) :
    ∫⁻ x, ENNReal.ofReal (halfSpacePoisson n z x) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_halfSpacePoisson hz)
    (Filter.Eventually.of_forall fun x => (halfSpacePoisson_pos hz x).le),
    integral_halfSpacePoisson hz, ENNReal.ofReal_one]

/-- **The Poisson kernel is measurable.** -/
theorem measurable_halfSpacePoisson (z : ℝ) : Measurable (halfSpacePoisson n z) := by
  unfold halfSpacePoisson
  fun_prop

omit [NormedSpace ℝ F] in
/-- Young's bound behind the contraction: `∫ (∫ |g(y)| P_z(x − y) dy)ᵖ dx ≤ ∫ |g|ᵖ`. -/
private theorem lintegral_lintegral_poisson_rpow_le {g : 𝔼 → F} (hg : AEStronglyMeasurable g)
    {p : ℝ} (hp : 1 ≤ p) {z : ℝ} (hz : 0 < z) :
    ∫⁻ x, (∫⁻ y, ‖g y‖ₑ * ENNReal.ofReal (halfSpacePoisson n z (x - y))) ^ p ≤
      ∫⁻ y, ‖g y‖ₑ ^ p := by
  have hK : AEMeasurable (fun x => ENNReal.ofReal (halfSpacePoisson n z x)) :=
    (ENNReal.measurable_ofReal.comp (measurable_halfSpacePoisson z)).aemeasurable
  have hY := lintegral_convolution_rpow_le (μ := volume) hg.eNorm hK hp le_rfl le_rfl hp
    (by ring)
  rw [div_self (by linarith : p ≠ 0), ENNReal.rpow_one, div_one] at hY
  simpa only [ENNReal.rpow_one, lintegral_ofReal_halfSpacePoisson hz, ENNReal.one_rpow,
    mul_one] using hY

/-- **The Poisson integral contracts `∫ |·|ᵖ`**: `∫ |P_z ∗ g|ᵖ ≤ ∫ |g|ᵖ` for `p ≥ 1`, `z > 0`. -/
theorem lintegral_eNorm_poisson_rpow_le {g : 𝔼 → F}
    (hg : AEStronglyMeasurable g) {p : ℝ} (hp : 1 ≤ p) {z : ℝ} (hz : 0 < z) :
    ∫⁻ x, ‖∫ y, halfSpacePoisson n z (x - y) • g y‖ₑ ^ p ≤ ∫⁻ y, ‖g y‖ₑ ^ p := by
  have hin : ∀ x, ‖∫ y, halfSpacePoisson n z (x - y) • g y‖ₑ ^ p ≤
      (∫⁻ y, ‖g y‖ₑ * ENNReal.ofReal (halfSpacePoisson n z (x - y))) ^ p := fun x => by
    refine ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans_eq ?_) (by linarith)
    refine lintegral_congr fun y => ?_
    rw [eNorm_smul, Real.eNorm_of_nonneg (halfSpacePoisson_pos hz _).le, mul_comm]
  exact (lintegral_mono hin).trans (lintegral_lintegral_poisson_rpow_le hg hp hz)

/-- **The Poisson integral is a contraction of `Lᵖ`**: `‖P_z ∗ g‖_p ≤ ‖g‖_p` for
`1 ≤ p < ∞`, `z > 0`. -/
theorem eLpNorm_poisson_le {g : 𝔼 → F} (hg : AEStronglyMeasurable g)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) {z : ℝ} (hz : 0 < z) :
    eLpNorm (fun x => ∫ y, halfSpacePoisson n z (x - y) • g y) p volume ≤ eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hpr : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono hpt hp
  have hm : AEStronglyMeasurable (fun x => ∫ y, halfSpacePoisson n z (x - y) • g y) volume :=
    AEStronglyMeasurable.integral_prod_right' (μ := volume) (ν := volume)
      (f := fun q : 𝔼 × 𝔼 => halfSpacePoisson n z (q.1 - q.2) • g q.2)
      (((measurable_halfSpacePoisson z).comp measurable_sub).aestronglyMeasurable.smul
        (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg]
  exact ENNReal.rpow_le_rpow (lintegral_eNorm_poisson_rpow_le hg hpr hz) (by positivity)

/-! ## The approximate identity -/

/-- Jensen's inequality for the probability density `P_z`: `(∫ P_z a)^p ≤ ∫ P_z aᵖ`, `p ≥ 1`. -/
private theorem lintegral_poisson_mul_rpow_le {z : ℝ} (hz : 0 < z) {p : ℝ} (hp : 1 ≤ p)
    {a : 𝔼 → ℝ≥0∞} (ha : AEMeasurable a) :
    (∫⁻ y, ENNReal.ofReal (halfSpacePoisson n z y) * a y) ^ p ≤
      ∫⁻ y, ENNReal.ofReal (halfSpacePoisson n z y) * a y ^ p := by
  set w : 𝔼 → ℝ≥0∞ := fun y => ENNReal.ofReal (halfSpacePoisson n z y)
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_halfSpacePoisson z)
  set ν := (volume : Measure 𝔼).withDensity w
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_ofReal_halfSpacePoisson hz⟩
  have h1 : ∫⁻ y, w y * a y = ∫⁻ y, a y ∂ν :=
    (lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable ha).symm
  have h2 : ∫⁻ y, w y * a y ^ p = ∫⁻ y, a y ^ p ∂ν :=
    (lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable (ha.pow_const p)).symm
  rw [h1, h2]
  have hp0 : 0 < p := by linarith
  have hle := eLpNorm_le_eLpNorm_of_exponent_le (μ := ν) (f := a)
    (show (1 : ℝ≥0∞) ≤ ENNReal.ofReal p by simpa using ENNReal.ofReal_le_ofReal hp)
  have haν : AEStronglyMeasurable a ν :=
    (ha.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm haν, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by simpa using hp0) ENNReal.ofReal_ne_top haν] at hle
  simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp0.le] at hle
  calc (∫⁻ y, a y ∂ν) ^ p ≤ ((∫⁻ y, a y ^ p ∂ν) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hle hp0.le
    _ = ∫⁻ y, a y ^ p ∂ν := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

/-- Scaling of the Poisson integral of a nonnegative function:
`∫ P_z(y) ω(y) dy = ∫ P_1(u) ω(zu) du`. -/
private theorem lintegral_poisson_mul_eq_smul {z : ℝ} (hz : 0 < z) (ω : 𝔼 → ℝ≥0∞) :
    ∫⁻ y, ENNReal.ofReal (halfSpacePoisson n z y) * ω y =
      ∫⁻ u, ENNReal.ofReal (halfSpacePoisson n 1 u) * ω (z • u) := by
  set φ : 𝔼 → ℝ≥0∞ := fun u => ENNReal.ofReal (halfSpacePoisson n 1 u) * ω (z • u)
  have hz' : z⁻¹ ≠ 0 := inv_ne_zero hz.ne'
  have hmap := lintegral_map_equiv φ (MeasurableEquiv.smul₀ (α := 𝔼) z⁻¹ hz')
    (μ := (volume : Measure 𝔼))
  rw [MeasurableEquiv.coe_smul₀, Measure.map_addHaar_smul _ hz', lintegral_smul_measure,
    finrank_euclideanSpace_fin] at hmap
  have hpt : ∀ y : 𝔼, ENNReal.ofReal (halfSpacePoisson n z y) * ω y =
      ENNReal.ofReal (z⁻¹ ^ n) * φ (z⁻¹ • y) := fun y => by
    simp only [φ, smul_smul, mul_inv_cancel₀ hz.ne', one_smul]
    rw [halfSpacePoisson_eq_inv_pow_mul hz, ENNReal.ofReal_mul (by positivity), mul_assoc]
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hmap, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity), inv_pow, inv_inv,
    inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

variable [CompleteSpace F]

/-- The Poisson integral minus the function, pointwise: for `g ∈ Lᵖ`, `p ≥ 1`, almost every `x`
has `|P_z ∗ g(x) − g(x)| ≤ ∫ P_z(y) |g(x − y) − g(x)| dy`. -/
private theorem ae_eNorm_poisson_sub_le {g : 𝔼 → F} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hg : MemLp g p) {z : ℝ} (hz : 0 < z) :
    ∀ᵐ x, ‖(∫ y, halfSpacePoisson n z (x - y) • g y) - g x‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (halfSpacePoisson n z y) * ‖g (x - y) - g x‖ₑ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hgm := hg.aestronglyMeasurable
  have hfin : ∫⁻ y, ‖g y‖ₑ ^ p.toReal ≠ ∞ :=
    (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hpt hg).ne
  have hae := ae_lt_top' (by
      refine AEMeasurable.pow_const ?_ _
      exact (hgm.eNorm.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd).mul
        ((ENNReal.measurable_ofReal.comp ((measurable_halfSpacePoisson z).comp
          measurable_sub)).aemeasurable) |>.lintegral_prod_right')
    ((lintegral_lintegral_poisson_rpow_le hgm hpr hz).trans_lt hfin.lt_top).ne
  filter_upwards [hae] with x hx
  have hx' : ∫⁻ y, ‖g y‖ₑ * ENNReal.ofReal (halfSpacePoisson n z (x - y)) < ∞ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.top_rpow_of_pos (by linarith)] at hx
    exact lt_irrefl _ hx
  have hPm : Measurable (halfSpacePoisson n z) := measurable_halfSpacePoisson z
  have hint : Integrable (fun y => halfSpacePoisson n z (x - y) • g y) := by
    refine ⟨((hPm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable).smul hgm, ?_⟩
    refine (lintegral_congr fun y => ?_).trans_lt hx'
    rw [eNorm_smul, Real.eNorm_of_nonneg (halfSpacePoisson_pos hz _).le, mul_comm]
  have hint' : Integrable (fun y => halfSpacePoisson n z y • g (x - y)) := by
    have := hint.comp_sub_left x
    simpa only [sub_sub_cancel] using this
  have hc : Integrable (fun y => halfSpacePoisson n z y • g x) :=
    (integrable_halfSpacePoisson hz).smul_const _
  have heq : (∫ y, halfSpacePoisson n z (x - y) • g y) - g x =
      ∫ y, halfSpacePoisson n z y • (g (x - y) - g x) := by
    have h1 : ∫ y, halfSpacePoisson n z (x - y) • g y =
        ∫ y, halfSpacePoisson n z y • g (x - y) := by
      rw [← integral_sub_left_eq_self (fun y => halfSpacePoisson n z (x - y) • g y) volume x]
      simp only [sub_sub_cancel]
    have h2 : ∫ y, halfSpacePoisson n z y • g x = g x := by
      rw [integral_smul_const, integral_halfSpacePoisson hz, one_smul]
    simp_rw [smul_sub]
    rw [integral_sub hint' hc, h1, h2]
  rw [heq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans_eq (lintegral_congr fun y => ?_)
  rw [eNorm_smul, Real.eNorm_of_nonneg (halfSpacePoisson_pos hz _).le]

/-- **The Poisson integral is an approximate identity in `Lᵖ`**: `‖P_z ∗ g − g‖_p → 0` as `z → 0⁺`
for `g ∈ Lᵖ(ℝⁿ)`, `1 ≤ p < ∞`. -/
theorem tendsto_eLpNorm_poisson_sub {g : 𝔼 → F} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hg : MemLp g p) :
    Tendsto (fun z => eLpNorm (fun x => (∫ y, halfSpacePoisson n z (x - y) • g y) - g x) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  set r := p.toReal with hr_def
  have hr : 1 ≤ r := by simpa using ENNReal.toReal_mono hpt hp
  have hr0 : 0 < r := by linarith
  -- a strongly measurable representative
  set g' := hg.aestronglyMeasurable.mk g
  have hg'm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hgg' : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg' : MemLp g' p := hg.ae_eq hgg'
  have hconv : ∀ z x, ∫ y, halfSpacePoisson n z (x - y) • g y =
      ∫ y, halfSpacePoisson n z (x - y) • g' y := fun z x =>
    integral_congr_ae (by filter_upwards [hgg'] with y hy; rw [hy])
  have hcongr : ∀ z, eLpNorm (fun x => (∫ y, halfSpacePoisson n z (x - y) • g y) - g x) p volume =
      eLpNorm (fun x => (∫ y, halfSpacePoisson n z (x - y) • g' y) - g' x) p volume := fun z =>
    eLpNorm_congr_ae (by filter_upwards [hgg'] with x hx; rw [hconv, hx])
  simp_rw [hcongr]
  -- the translation modulus
  have hjm : Measurable fun q : 𝔼 × 𝔼 => ‖g' (q.1 - q.2) - g' q.1‖ₑ ^ r :=
    ((hg'm.comp_measurable measurable_sub).sub (hg'm.comp_measurable measurable_fst)).eNorm.pow_const r
  set ω : 𝔼 → ℝ≥0∞ := fun y => ∫⁻ x, ‖g' (x - y) - g' x‖ₑ ^ r
  have hωm : Measurable ω := hjm.lintegral_prod_left'
  have hτm : ∀ y : 𝔼, AEStronglyMeasurable (fun x => g' (x + -y) - g' x) :=
    fun y => ((hg'm.comp_measurable (measurable_add_const (-y))).sub
      hg'm).aestronglyMeasurable
  have hωΩ : ∀ y, ω y = eLpNorm (fun x => g' (x + -y) - g' x) p volume ^ r := fun y => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt (hτm y), ← hr_def, ← ENNReal.rpow_mul,
      one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    simp only [ω, sub_eq_add_neg]
  have hω0 : Tendsto ω (𝓝 0) (𝓝 0) := by
    have h1 := (tendsto_eLpNorm_comp_add_sub (μ := volume) hp hpt hg').comp
      (continuous_neg.tendsto' (0 : 𝔼) 0 neg_zero)
    have h2 := h1.ennrpow_const r
    rw [ENNReal.zero_rpow_of_pos hr0] at h2
    exact h2.congr fun y => (hωΩ y).symm
  set C : ℝ≥0∞ := (2 * eLpNorm g' p volume) ^ r
  have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr0.le
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hg'.eLpNorm_ne_top)
  have hωC : ∀ y, ω y ≤ C := fun y => by
    rw [hωΩ]
    refine ENNReal.rpow_le_rpow ((eLpNorm_sub_le hp).trans_eq ?_) hr0.le
    rw [show (fun x => g' (x + -y)) = g' ∘ fun x => x + -y from rfl,
      eLpNorm_comp_measurePreserving hg'.aestronglyMeasurable
        (measurePreserving_add_right volume (-y)), two_mul]
  -- the bound for each `z`
  have hbound : ∀ z, 0 < z →
      eLpNorm (fun x => (∫ y, halfSpacePoisson n z (x - y) • g' y) - g' x) p volume ≤
        (∫⁻ u, ENNReal.ofReal (halfSpacePoisson n 1 u) * ω (z • u)) ^ (1 / r) := by
    intro z hz
    have hPm : Measurable (halfSpacePoisson n z) := measurable_halfSpacePoisson z
    have hm : AEStronglyMeasurable
        (fun x => (∫ y, halfSpacePoisson n z (x - y) • g' y) - g' x) volume :=
      (AEStronglyMeasurable.integral_prod_right' (μ := volume) (ν := volume)
        (f := fun q : 𝔼 × 𝔼 => halfSpacePoisson n z (q.1 - q.2) • g' q.2)
        ((hPm.comp measurable_sub).aestronglyMeasurable.smul
          (hg'm.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))).sub hg'm.aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hm, ← hr_def,
      ← lintegral_poisson_mul_eq_smul hz]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    calc ∫⁻ x, ‖(∫ y, halfSpacePoisson n z (x - y) • g' y) - g' x‖ₑ ^ r
        ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (halfSpacePoisson n z y) * ‖g' (x - y) - g' x‖ₑ ^ r := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_eNorm_poisson_sub_le hp hpt hg' hz] with x hx
          refine (ENNReal.rpow_le_rpow hx hr0.le).trans ?_
          refine lintegral_poisson_mul_rpow_le hz hr ?_
          exact ((hg'm.comp_measurable (measurable_const.sub measurable_id)).sub
            stronglyMeasurable_const).eNorm.aemeasurable
      _ = ∫⁻ y, ENNReal.ofReal (halfSpacePoisson n z y) * ω y := by
          have hmeas2 : AEMeasurable (Function.uncurry fun x y =>
              ENNReal.ofReal (halfSpacePoisson n z y) * ‖g' (x - y) - g' x‖ₑ ^ r)
              (volume.prod volume) := by
            refine Measurable.aemeasurable ?_
            show Measurable fun q : 𝔼 × 𝔼 =>
              ENNReal.ofReal (halfSpacePoisson n z q.2) * ‖g' (q.1 - q.2) - g' q.1‖ₑ ^ r
            exact (ENNReal.measurable_ofReal.comp (hPm.comp measurable_snd)).mul hjm
          rw [lintegral_lintegral_swap hmeas2]
          refine lintegral_congr fun y => ?_
          exact lintegral_const_mul _ (((hg'm.comp_measurable
            (measurable_id.sub measurable_const)).sub hg'm).eNorm.pow_const r)
  -- dominated convergence
  have hlim : Tendsto (fun z : ℝ => ∫⁻ u, ENNReal.ofReal (halfSpacePoisson n 1 u) * ω (z • u))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ≥0∞) = ∫⁻ u : 𝔼, (fun _ : 𝔼 => (0 : ℝ≥0∞)) u := by simp
    rw [h0]
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun u => ENNReal.ofReal (halfSpacePoisson n 1 u) * C) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun z =>
        (ENNReal.measurable_ofReal.comp (measurable_halfSpacePoisson 1)).mul
          (hωm.comp (measurable_const_smul z))
    · exact Eventually.of_forall fun z => Eventually.of_forall fun u => by
        gcongr; exact hωC _
    · rw [lintegral_mul_const' _ _ hC, lintegral_ofReal_halfSpacePoisson one_pos, one_mul]
      exact hC
    · refine Eventually.of_forall fun u => ?_
      have hzu : Tendsto (fun z : ℝ => z • u) (𝓝[>] 0) (𝓝 0) := by
        exact ((continuous_id.smul continuous_const : Continuous fun z : ℝ => z • u).tendsto' 0 0
          (zero_smul ℝ u)).mono_left nhdsWithin_le_nhds
      have := ENNReal.Tendsto.const_mul (hω0.comp hzu)
        (Or.inr (ENNReal.ofReal_ne_top (r := halfSpacePoisson n 1 u)))
      rwa [mul_zero] at this
  have hlim' := hlim.ennrpow_const (1 / r)
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at hlim'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim'
    (Eventually.of_forall fun _ => zero_le)
    (eventually_nhdsWithin_of_forall fun z hz => hbound z hz)
/-- **The Poisson integrals of an `Lᵖ` function determine it**: if `P_z ∗ f = P_z ∗ g` for every
`z > 0`, `f, g ∈ Lᵖ`, `1 ≤ p < ∞`, then `f = g` almost everywhere. -/
theorem ae_eq_of_poisson_eq {f g : 𝔼 → F} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hf : MemLp f p) (hg : MemLp g p)
    (h : ∀ z, 0 < z → ∀ x, ∫ y, halfSpacePoisson n z (x - y) • f y =
      ∫ y, halfSpacePoisson n z (x - y) • g y) :
    f =ᵐ[volume] g := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hlim := (tendsto_eLpNorm_poisson_sub hp hpt hg).add (tendsto_eLpNorm_poisson_sub hp hpt hf)
  rw [add_zero] at hlim
  have hle : ∀ z, 0 < z → eLpNorm (f - g) p volume ≤
      eLpNorm (fun x => (∫ y, halfSpacePoisson n z (x - y) • g y) - g x) p volume +
        eLpNorm (fun x => (∫ y, halfSpacePoisson n z (x - y) • f y) - f x) p volume := by
    intro z hz
    calc eLpNorm (f - g) p volume
        = eLpNorm ((fun x => (∫ y, halfSpacePoisson n z (x - y) • g y) - g x) -
            fun x => (∫ y, halfSpacePoisson n z (x - y) • f y) - f x) p volume := by
          refine congrArg (eLpNorm · p volume) (funext fun x => ?_)
          simp only [Pi.sub_apply, h z hz x]
          abel
      _ ≤ _ := eLpNorm_sub_le hp
  have h0 : eLpNorm (f - g) p volume = 0 :=
    le_antisymm (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hle)) zero_le
  filter_upwards [(eLpNorm_eq_zero_iff hp0).1 h0] with x hx
  exact sub_eq_zero.1 hx
/-- **The Poisson integrals of `f ∈ Lᵖ` have norms increasing to `‖f‖_p`**:
`sup_{z>0} ‖P_z ∗ f‖_p = ‖f‖_p`, `1 ≤ p < ∞`. -/
theorem iSup_eLpNorm_poisson_eq {f : 𝔼 → F} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hf : MemLp f p) :
    ⨆ z > (0 : ℝ), eLpNorm (fun x => ∫ y, halfSpacePoisson n z (x - y) • f y) p volume =
      eLpNorm f p volume := by
  set S := ⨆ z > (0 : ℝ), eLpNorm (fun x => ∫ y, halfSpacePoisson n z (x - y) • f y) p volume
  refine le_antisymm (iSup₂_le fun z hz => eLpNorm_poisson_le hf.aestronglyMeasurable hp hpt hz)
    ?_
  have hle : ∀ z, 0 < z → eLpNorm f p volume ≤
      S + eLpNorm (fun x => (∫ y, halfSpacePoisson n z (x - y) • f y) - f x) p volume := by
    intro z hz
    calc eLpNorm f p volume
        = eLpNorm ((fun x => ∫ y, halfSpacePoisson n z (x - y) • f y) -
            fun x => (∫ y, halfSpacePoisson n z (x - y) • f y) - f x) p volume := by
          refine congrArg (eLpNorm · p volume) (funext fun x => ?_)
          simp only [Pi.sub_apply, sub_sub_cancel]
      _ ≤ _ := (eLpNorm_sub_le hp).trans (add_le_add (le_iSup₂ (f := fun z (_ : 0 < z) =>
            eLpNorm (fun x => ∫ y, halfSpacePoisson n z (x - y) • f y) p volume) z hz) le_rfl)
  have := ge_of_tendsto ((tendsto_eLpNorm_poisson_sub hp hpt hf).const_add S)
    (eventually_nhdsWithin_of_forall hle)
  rwa [add_zero] at this
section Semigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The semigroup property of the Poisson–Fourier extension**: for `G ∈ L²` and `z, s > 0`,
`𝓕⁻(e^{−2π|ξ|(z+s)}G)(x) = ∫ P_s(x − y) 𝓕⁻(e^{−2π|ξ|z}G)(y) dy`, i.e. `U(·, z + s) = P_s ∗ U(·, z)`. -/
theorem halfSpaceExt_add_eq_integral_poisson {G : 𝔼 → E} (hG : MemLp G 2) {z s : ℝ}
    (hz : 0 < z) (hs : 0 < s) (x : 𝔼) :
    halfSpaceExt G (x, z + s) = ∫ y, halfSpacePoisson n s (x - y) • halfSpaceExt G (y, z) := by
  have hG' := memLp_exp_smul hG hz.le
  have h1 : halfSpaceExt G (x, z + s) =
      halfSpaceExt (fun ξ => Real.exp (-(2 * Real.pi * ‖ξ‖ * z)) • G ξ) (x, s) := by
    unfold halfSpaceExt
    refine congrFun (congrArg _ (funext fun ξ => ?_)) x
    dsimp only
    rw [smul_smul, ← Real.exp_add]
    congr 2
    ring
  rw [h1, halfSpaceExt_eq_integral_poisson hG' hs x]
  refine integral_congr_ae ?_
  have h2 := (memLp_halfSpaceExt hG hz).coeFn_toLp
  rw [toLp_halfSpaceExt hG hz] at h2
  filter_upwards [h2] with y hy
  rw [hy]

end Semigroup

end ClassicalAnalysis
