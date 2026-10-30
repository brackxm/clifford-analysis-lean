/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKInversion
public import CliffordAnalysis.GeneralizedPower.FueterSceNegativePower

/-!
# The Kelvin inversion of a generalized CK extension

[DDG23, Lemma 4.5, p. 11]. The Kelvin inversion `I f(x) = x̄/|x|^{n+1} f(x̄/|x|²)`
(`FunctionTheory/CKInversion.lean`) keeps the axial form: for `f = a(x₀, |x|²) + x b(x₀, |x|²)`,

`I f = a'(x₀, |x|²) + x b'(x₀, |x|²)`, `a' = ρ^{−(n+1)/2}(t a∘ψ − s b∘ψ/ρ)`,
`b' = −ρ^{−(n+1)/2}(a∘ψ + t b∘ψ/ρ)`, `ψ(t, s) = (t/ρ, s/ρ²)`, `ρ = t² + s`
(`ckCauchyKernel_mul_smoothAxial_ckInversionMap`),

with smooth coefficients where `a`, `b` are smooth (`contDiffOn_kelvinA_kelvinB`). So the
inversion of a generalized CK extension is the generalized CK extension of its axis values:

`I GCK[f₀] = GCK[sgn(x₀)^{n+1} x₀^{−n} f₀(1/x₀)]`   (`eqOn_ckInversion_generalizedCKAnalytic`)

near every axis point `t₀ ≠ 0` with `f₀` analytic at `1/t₀`, the source's Lemma 4.5 ii). Applied to
the monogenic monomials of negative order (`GeneralizedPower/GeneralizedCKCauchyKernel.lean`) it
gives the source's (4.4), that their inversions are generalized CK extensions of powers:

`I[∂₀ʲ (x̄/|x|^{n+1})] = ∏_{i<j} (−n − i) GCK[x₀ʲ]`   (`eqOn_ckInversion_iterate_ckCauchyKernel`).

The source's normalizations `λ_m`, `σ_{m+1}` are left out.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The axial form is kept -/

/-- The map `ψ(t, s) = (t/ρ, s/ρ²)`, `ρ = t² + s`: the inversion read on `(x₀, |x|²)`. -/
def kelvinPsi (q : ℝ × ℝ) : ℝ × ℝ :=
  ((q.1 ^ 2 + q.2)⁻¹ * q.1, ((q.1 ^ 2 + q.2)⁻¹) ^ 2 * q.2)

/-- The scalar coefficient of the inversion of an axial function. -/
def kelvinA (n : ℕ) (a b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  (q.1 ^ 2 + q.2) ^ (-((n : ℝ) + 1) / 2) *
    (q.1 * a (kelvinPsi q) - q.2 * (q.1 ^ 2 + q.2)⁻¹ * b (kelvinPsi q))

/-- The vector coefficient of the inversion of an axial function. -/
def kelvinB (n : ℕ) (a b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -((q.1 ^ 2 + q.2) ^ (-((n : ℝ) + 1) / 2) *
    (a (kelvinPsi q) + q.1 * (q.1 ^ 2 + q.2)⁻¹ * b (kelvinPsi q)))

theorem ckInversionMap_fst_sqNorm (p : ℝ × EuclideanPoint n) :
    ((ckInversionMap p).1, euclideanSqNorm (ckInversionMap p).2) =
      kelvinPsi (p.1, euclideanSqNorm p.2) := by
  simp only [ckInversionMap, ckConjMap, kelvinPsi, ckSqNorm, Prod.smul_fst, Prod.smul_snd,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    neg_apply, smul_eq_mul]
  congr 1
  simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_pow,
    neg_sq, ← Finset.mul_sum]

/-- **The inversion keeps the axial form**: `E(x) (a + x b)(x̄/|x|²) = a' + x b'`. -/
theorem ckCauchyKernel_mul_smoothAxial_ckInversionMap (a b : ℝ × ℝ → ℝ)
    (p : ℝ × EuclideanPoint n) :
    ckCauchyKernel n p * smoothAxial n a b (ckInversionMap p) =
      smoothAxial n (kelvinA n a b) (kelvinB n a b) p := by
  have hpsi := ckInversionMap_fst_sqNorm p
  have h2 : (ckInversionMap p).2 = -((ckSqNorm p)⁻¹ • p.2) := by
    simp [ckInversionMap, ckConjMap]
  rw [ckCauchyKernel_eq_smul_conj, smoothAxial, hpsi, h2, map_neg, map_smul]
  simp only [smoothAxial, kelvinA, kelvinB, ckParavectorConj, ckSqNorm,
    Algebra.algebraMap_eq_smul_one]
  set ρ := p.1 ^ 2 + euclideanSqNorm p.2
  set X := ιₙ p.2
  set A := a (kelvinPsi (p.1, euclideanSqNorm p.2))
  set B := b (kelvinPsi (p.1, euclideanSqNorm p.2))
  have hX : X * X = (-euclideanSqNorm p.2) • (1 : EuclideanCliffordAlgebra n) := ι_mul_ι_self p.2
  simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, mul_neg, one_mul, mul_one, hX,
    smul_neg, smul_sub, smul_smul]
  module

/-- The coefficients of the inversion are smooth where those of `f` are. -/
theorem contDiffOn_kelvinA_kelvinB {a b : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (ha : ContDiffOn ℝ ∞ a V) (hb : ContDiffOn ℝ ∞ b V) :
    ContDiffOn ℝ ∞ (kelvinA n a b) ({q | 0 < q.1 ^ 2 + q.2} ∩ kelvinPsi ⁻¹' V) ∧
      ContDiffOn ℝ ∞ (kelvinB n a b) ({q | 0 < q.1 ^ 2 + q.2} ∩ kelvinPsi ⁻¹' V) := by
  set W := {q : ℝ × ℝ | 0 < q.1 ^ 2 + q.2} ∩ kelvinPsi ⁻¹' V
  have hρ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => q.1 ^ 2 + q.2) W :=
    ((contDiff_fst.pow 2).add contDiff_snd).contDiffOn
  have hρne : ∀ q ∈ W, q.1 ^ 2 + q.2 ≠ 0 := fun q hq => ne_of_gt hq.1
  have hinv : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2)⁻¹) W := hρ.inv hρne
  have hpsi : ContDiffOn ℝ ∞ kelvinPsi W :=
    (hinv.mul contDiffOn_fst).prodMk ((hinv.pow 2).mul contDiffOn_snd)
  have hmaps : MapsTo kelvinPsi W V := fun q hq => hq.2
  have ha' : ContDiffOn ℝ ∞ (fun q => a (kelvinPsi q)) W := ha.comp hpsi hmaps
  have hb' : ContDiffOn ℝ ∞ (fun q => b (kelvinPsi q)) W := hb.comp hpsi hmaps
  have hr : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2) ^ (-((n : ℝ) + 1) / 2)) W :=
    hρ.rpow_const_of_ne hρne
  exact ⟨hr.mul ((contDiffOn_fst.mul ha').sub ((contDiffOn_snd.mul hinv).mul hb')),
    (hr.mul (ha'.add ((contDiffOn_fst.mul hinv).mul hb'))).neg⟩

/-! ## The inversion of a generalized CK extension -/

/-- The Cauchy kernel on the axis, in the algebra. -/
theorem ckCauchyKernel_axis_eq (t : ℝ) :
    ckCauchyKernel n (t, 0) =
      (t * (t ^ 2) ^ (-((n : ℝ) + 1) / 2)) • (1 : EuclideanCliffordAlgebra n) := by
  simp [ckCauchyKernel, smoothAxial, ckKernelA, euclideanSqNorm, euclideanNormSq]

theorem ckInversionMap_axis {t : ℝ} (ht : t ≠ 0) :
    ckInversionMap ((t, 0) : ℝ × EuclideanPoint n) = (t⁻¹, 0) := by
  simp only [ckInversionMap, ckConjMap, ckSqNorm, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', neg_apply, neg_zero, Prod.smul_mk,
    smul_zero, smul_eq_mul]
  simp [euclideanSqNorm, euclideanNormSq]
  field_simp

/-- The points `q`, `q₁² + q₂ > 0`, that `ψ` sends into the ball of radius `r > 0` about
`(1/t₀, 0)` form an open set containing `(t₀, 0)`, `t₀ ≠ 0`: the neighbourhood of an axis point
on which the inversion only sees the function near the inverted axis point. -/
theorem isOpen_kelvinPsi_preimage_ball {t₀ r : ℝ} (ht₀ : t₀ ≠ 0) (hr : 0 < r) :
    IsOpen ({q : ℝ × ℝ | 0 < q.1 ^ 2 + q.2} ∩ kelvinPsi ⁻¹' Metric.ball (t₀⁻¹, 0) r) ∧
      (t₀, (0 : ℝ)) ∈ {q : ℝ × ℝ | 0 < q.1 ^ 2 + q.2} ∩ kelvinPsi ⁻¹' Metric.ball (t₀⁻¹, 0) r := by
  have hρo : IsOpen {q : ℝ × ℝ | 0 < q.1 ^ 2 + q.2} :=
    isOpen_lt continuous_const ((continuous_fst.pow 2).add continuous_snd)
  have hpsic : ContinuousOn kelvinPsi {q : ℝ × ℝ | 0 < q.1 ^ 2 + q.2} := by
    have hinv : ContinuousOn (fun q : ℝ × ℝ => (q.1 ^ 2 + q.2)⁻¹) {q | 0 < q.1 ^ 2 + q.2} :=
      ((continuous_fst.pow 2).add continuous_snd).continuousOn.inv₀ fun q hq => ne_of_gt hq
    exact (hinv.mul continuous_fst.continuousOn).prodMk
      ((hinv.pow 2).mul continuous_snd.continuousOn)
  refine ⟨hpsic.isOpen_inter_preimage hρo Metric.isOpen_ball,
    by simpa using pow_pos (abs_pos.2 ht₀) 2 |>.trans_eq (sq_abs t₀), ?_⟩
  show kelvinPsi (t₀, 0) ∈ Metric.ball (t₀⁻¹, (0 : ℝ)) r
  have : kelvinPsi (t₀, 0) = (t₀⁻¹, 0) := by
    simp only [kelvinPsi, add_zero, mul_zero]
    congr 1
    field_simp
  rw [this]
  exact Metric.mem_ball_self hr

/-- **The inversion of a generalized CK extension** [DDG23, Lemma 4.5 ii), p. 11], `n ≥ 1`: near
every axis point `t₀ ≠ 0`, for `f₀` analytic at `1/t₀`,
`I GCK[f₀] = GCK[sgn(x₀)^{n+1} x₀^{−n} f₀(1/x₀)]`. -/
theorem eqOn_ckInversion_generalizedCKAnalytic (hn : n ≠ 0)
    {f₀ : ℝ → EuclideanCliffordCoordinates n} {t₀ : ℝ}
    (ht₀ : t₀ ≠ 0) (hf : AnalyticAt ℝ f₀ t₀⁻¹) :
    ∃ ε > 0, EqOn (ckInversion (generalizedCKAnalytic f₀))
      (generalizedCKAnalytic fun t => ((SignType.sign t₀ : ℝ) ^ (n + 1) * t ^ (-(n : ℤ))) • f₀ t⁻¹)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  obtain ⟨R, hR, c, hc, hfc⟩ := exists_powSeries_of_analyticAt hf
  set t₁ := t₀⁻¹
  set W : Set (ℝ × ℝ) := Metric.ball (t₁, 0) (generalizedCKRadius R)
  -- `GCK[f₀]` near `(t₁, 0)`: monogenic, and axial with smooth coefficients
  have hGm : ∀ q ∈ axialDomain n W, SmoothCKMonogenicAt (generalizedCKAnalytic f₀) q := by
    intro q hq
    have hqR := abs_add_euclideanNorm_lt_of_mem hR le_rfl hq
    have hDo : IsOpen {p : ℝ × EuclideanPoint n | |p.1 - t₁| + euclideanNorm p.2 < R} :=
      isOpen_lt ((continuous_fst.sub continuous_const).abs.add
        (continuous_euclideanNorm.comp continuous_snd)) continuous_const
    have hmono := smoothCKMonogenicOnNhd_generalizedCKSeries hn t₁ (R := ENNReal.ofReal R) (c := c)
      (fun r hr => hc r r.2 ((ENNReal.ofReal_lt_ofReal_iff hR).1 (by simpa using hr))) q (by
        simp only [Set.mem_ofPred_eq]
        exact (ENNReal.ofReal_lt_ofReal_iff hR).2 hqR)
    refine hmono.congr_of_eventuallyEq ?_
    filter_upwards [hDo.mem_nhds hqR] with q' hq'
    exact generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc hq'
  have hGsum : ∀ q ∈ axialDomain n W, generalizedCKAnalytic f₀ q =
      ∑ S, smoothAxial n (generalizedCKCoordA t₁ c S) (generalizedCKCoordB t₁ c S) q *
          euclideanCliffordBasis n S :=
    fun q hq => (generalizedCKSeries_eq_generalizedCKAnalytic hn hc hfc
      (abs_add_euclideanNorm_lt_of_mem hR le_rfl hq)).symm.trans
        (generalizedCKSeries_eq_sum_smoothAxial hn t₁ hR hc hq)
  -- the region `U` where the inversion lands in `W`
  set U : Set (ℝ × ℝ) := {q | 0 < q.1 ^ 2 + q.2} ∩ kelvinPsi ⁻¹' W
  obtain ⟨hU, ht₀U⟩ : IsOpen U ∧ (t₀, (0 : ℝ)) ∈ U :=
    isOpen_kelvinPsi_preimage_ball ht₀ (generalizedCKRadius_pos hR)
  have hAB := fun S => contDiffOn_generalizedCKCoordA_generalizedCKCoordB hn t₁ hR hc S
  set aS : Finset (Fin n) → ℝ × ℝ → ℝ := fun S => kelvinA n (generalizedCKCoordA t₁ c S)
      (generalizedCKCoordB t₁ c S)
  set bS : Finset (Fin n) → ℝ × ℝ → ℝ := fun S => kelvinB n (generalizedCKCoordA t₁ c S)
      (generalizedCKCoordB t₁ c S)
  have haS : ∀ S, ContDiffOn ℝ ∞ (aS S) U := fun S =>
    (contDiffOn_kelvinA_kelvinB (hAB S).1 (hAB S).2).1
  have hbS : ∀ S, ContDiffOn ℝ ∞ (bS S) U := fun S =>
    (contDiffOn_kelvinA_kelvinB (hAB S).1 (hAB S).2).2
  set F := fun p => ∑ S, smoothAxial n (aS S) (bS S) p * euclideanCliffordBasis n S
  -- on `axialDomain n U` the inversion is `F`, and monogenic
  have hmem : ∀ p ∈ axialDomain n U, p ≠ 0 ∧ ckInversionMap p ∈ axialDomain n W := by
    intro p hp
    refine ⟨fun h => ?_, ?_⟩
    · have h1 : (0 : ℝ) < p.1 ^ 2 + euclideanSqNorm p.2 := hp.1
      rw [h] at h1
      simp [euclideanSqNorm, euclideanNormSq] at h1
    · show ((ckInversionMap p).1, euclideanSqNorm (ckInversionMap p).2) ∈ W
      rw [ckInversionMap_fst_sqNorm]
      exact hp.2
  have hIF : EqOn (ckInversion (generalizedCKAnalytic f₀)) F (axialDomain n U) := by
    intro p hp
    obtain ⟨-, hφ⟩ := hmem p hp
    simp only [ckInversion, F, hGsum _ hφ, Finset.mul_sum, ← mul_assoc,
      ckCauchyKernel_mul_smoothAxial_ckInversionMap, aS, bS]
  have hUo : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  have hFm : SmoothCKMonogenicOnNhd F (axialDomain n U) := by
    intro p hp
    obtain ⟨hp0, hφ⟩ := hmem p hp
    refine ((hGm _ hφ).ckInversion hp0).congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds hp] with q hq
    exact hIF hq
  obtain ⟨-, ε₁, hε₁, h₁⟩ := eqOn_generalizedCKAnalytic_of_axial hn hU haS hbS hFm ht₀U
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU _ ht₀U
  refine ⟨min ε₁ (min δ |t₀|), lt_min hε₁ (lt_min hδ (abs_pos.2 ht₀)), fun p hp => ?_⟩
  have hq : dist ((p.1, euclideanSqNorm p.2) : ℝ × ℝ) (t₀, 0) < min ε₁ (min δ |t₀|) := hp
  have hp₁ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₁) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hpU : p ∈ axialDomain n U :=
    hδU (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp)
  rw [hIF hpU]
  refine (h₁ hp₁).trans (generalizedCKAnalytic_congr ?_)
  -- the values on the axis
  have hp1 : |p.1 - t₀| < min δ |t₀| := by
    rw [Prod.dist_eq, Real.dist_eq] at hq
    exact ((le_max_left _ _).trans_lt hq).trans_le (min_le_right _ _)
  have hopen : IsOpen {t : ℝ | |t - t₀| < min δ |t₀|} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [hopen.mem_nhds hp1] with t ht
  have htδ : |t - t₀| < δ := ht.trans_le (min_le_left _ _)
  have ht0 : |t - t₀| < |t₀| := ht.trans_le (min_le_right _ _)
  have htne : t ≠ 0 := by
    rintro rfl
    rw [zero_sub, abs_neg] at ht0
    exact lt_irrefl _ ht0
  have htU : ((t, 0) : ℝ × EuclideanPoint n) ∈ axialDomain n U := by
    apply hδU
    show dist ((t, euclideanSqNorm (0 : EuclideanPoint n)) : ℝ × ℝ) (t₀, 0) < δ
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simpa [euclideanSqNorm, euclideanNormSq] using htδ
  show 𝔈 (F (t, 0)) = _
  rw [← hIF htU, ckInversion, ckInversionMap_axis htne, ckCauchyKernel_axis_eq, smul_mul_assoc,
    one_mul, map_smul, generalizedCKAnalytic_axis, mul_sq_rpow_eq_sign_pow_mul_zpow ht0]

/-! ## The monogenic monomials of positive order -/

/-- The derivatives of the Cauchy kernel on the axis:
`(sgn(s) |s|^{−n})⁽ʲ⁾ = sgn(s)^{n+1} ∏_{i<j}(−n − i) s^{−n−j}`. -/
theorem iterate_deriv_ckCauchyKernel_axis {s : ℝ} (hs : s ≠ 0) (j : ℕ) :
    deriv^[j] (fun t => 𝔈 (ckCauchyKernel n (t, 0))) s =
      ((SignType.sign s : ℝ) ^ (n + 1) *
        ((∏ i ∈ Finset.range j, (-(n : ℝ) - i)) * s ^ (-(n : ℤ) - j))) • 𝔈 1 := by
  set ε : ℝ := (SignType.sign s : ℝ) ^ (n + 1)
  have hax : (fun t => 𝔈 (ckCauchyKernel n (t, 0))) =ᶠ[𝓝 s]
      fun t => ε • (t ^ (-(n : ℤ)) • 𝔈 1) := by
    have hopen : IsOpen {t : ℝ | |t - s| < |s|} :=
      isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds (by simpa using abs_pos.2 hs)] with t ht
    rw [ckCauchyKernel_axis, mul_sq_rpow_eq_sign_pow_mul_zpow ht, smul_smul]
  have hiter : ∀ i, deriv^[i] (fun t => 𝔈 (ckCauchyKernel n (t, 0))) =ᶠ[𝓝 s]
      deriv^[i] fun t => ε • (t ^ (-(n : ℤ)) • 𝔈 1) := by
    intro i
    induction i with
    | zero => exact hax
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact ih.deriv
  rw [(hiter j).eq_of_nhds, ← iteratedDeriv_eq_iterate, iteratedDeriv_fun_const_smul_field,
    iteratedDeriv_zpow_neg_smul j hs, smul_smul]

/-- **The inversions of the monogenic monomials of negative order are generalized CK extensions of
powers** [DDG23, Proposition 4.6 (4.4), p. 12, with Definition 4.3, p. 10], `n ≥ 1`: near every axis
point `t₀ ≠ 0`, `I[∂₀ʲ (x̄/|x|^{n+1})] = ∏_{i<j} (−n − i) GCK[x₀ʲ]`. -/
theorem eqOn_ckInversion_iterate_ckCauchyKernel (hn : n ≠ 0) {t₀ : ℝ} (ht₀ : t₀ ≠ 0) (j : ℕ) :
    ∃ ε > 0, EqOn (ckInversion (smoothCKTimeDerivative^[j] (ckCauchyKernel n)))
      (fun p => (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) •
          generalizedCKAnalytic (fun t => t ^ j • 𝔈 1) p)
      (axialDomain n (Metric.ball (t₀, 0) ε)) := by
  set t₁ := t₀⁻¹
  have ht₁ : t₁ ≠ 0 := inv_ne_zero ht₀
  set h := deriv^[j] fun t => 𝔈 (ckCauchyKernel n (t, 0))
  obtain ⟨hA, -⟩ := eqOn_generalizedCKAnalytic_ckCauchyKernel (n := n) hn ht₁
  have hh : AnalyticAt ℝ h t₁ := by
    simp only [h]
    clear h
    induction j with
    | zero => exact hA
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ih.deriv
  obtain ⟨ε₂, hε₂, h₂⟩ := eqOn_iterate_smoothCKTimeDerivative_ckCauchyKernel (n := n) hn ht₁ j
  obtain ⟨ε₃, hε₃, h₃⟩ := eqOn_ckInversion_generalizedCKAnalytic hn ht₀ hh
  -- near `(t₀, 0)` the inversion only sees `∂₀ʲ E` near `(t₁, 0)`, where it is `GCK[h]`
  set W : Set (ℝ × ℝ) := Metric.ball (t₁, 0) ε₂
  set U : Set (ℝ × ℝ) := {q | 0 < q.1 ^ 2 + q.2} ∩ kelvinPsi ⁻¹' W
  obtain ⟨hU, ht₀U⟩ : IsOpen U ∧ (t₀, (0 : ℝ)) ∈ U := isOpen_kelvinPsi_preimage_ball ht₀ hε₂
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.1 hU _ ht₀U
  refine ⟨min ε₃ (min δ |t₀|), lt_min hε₃ (lt_min hδ (abs_pos.2 ht₀)), fun p hp => ?_⟩
  have hq : dist ((p.1, euclideanSqNorm p.2) : ℝ × ℝ) (t₀, 0) < min ε₃ (min δ |t₀|) := hp
  have hp₃ : p ∈ axialDomain n (Metric.ball (t₀, 0) ε₃) :=
    Metric.ball_subset_ball (min_le_left _ _) hp
  have hpU : p ∈ axialDomain n U :=
    hδU (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hp)
  have hφ : ckInversionMap p ∈ axialDomain n W := by
    show ((ckInversionMap p).1, euclideanSqNorm (ckInversionMap p).2) ∈ W
    rw [ckInversionMap_fst_sqNorm]
    exact hpU.2
  have hI : ckInversion (smoothCKTimeDerivative^[j] (ckCauchyKernel n)) p =
      ckInversion (generalizedCKAnalytic h) p := by
    simp only [ckInversion, h₂ hφ, h]
  rw [hI, h₃ hp₃]
  show _ = (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) • generalizedCKAnalytic (fun t => t ^ j • 𝔈 1) p
  rw [← generalizedCKAnalytic_const_smul]
  refine generalizedCKAnalytic_congr ?_
  have hp1 : |p.1 - t₀| < |t₀| := by
    rw [Prod.dist_eq, Real.dist_eq] at hq
    exact ((le_max_left _ _).trans_lt hq).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hopen : IsOpen {t : ℝ | |t - t₀| < |t₀|} :=
    isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
  filter_upwards [hopen.mem_nhds hp1] with t ht
  have htne : t ≠ 0 := by
    rintro rfl
    rw [zero_sub, abs_neg] at ht
    exact lt_irrefl _ ht
  have hsign : SignType.sign t⁻¹ = SignType.sign t₀ := by
    rcases lt_or_gt_of_ne ht₀ with h0 | h0
    · have : t < 0 := by
        rw [abs_of_neg h0] at ht
        linarith [le_abs_self (t - t₀)]
      rw [sign_neg h0, sign_neg (inv_lt_zero.2 this)]
    · have : 0 < t := by
        rw [abs_of_pos h0] at ht
        linarith [neg_abs_le (t - t₀)]
      rw [sign_pos h0, sign_pos (inv_pos.2 this)]
  have hsq : (SignType.sign t₀ : ℝ) ^ (n + 1) * (SignType.sign t₀ : ℝ) ^ (n + 1) = 1 := by
    rw [← mul_pow]
    rcases lt_or_gt_of_ne ht₀ with h0 | h0
    · simp [sign_neg h0]
    · simp [sign_pos h0]
  simp only [h]
  rw [iterate_deriv_ckCauchyKernel_axis (inv_ne_zero htne), hsign, smul_smul, smul_smul]
  congr 1
  have hpow : t ^ (-(n : ℤ)) * t⁻¹ ^ (-(n : ℤ) - j) = t ^ j := by
    rw [inv_zpow', neg_sub, sub_neg_eq_add, ← zpow_add₀ htne]
    rw [show -(n : ℤ) + ((j : ℤ) + n) = j by ring, zpow_natCast]
  calc (SignType.sign t₀ : ℝ) ^ (n + 1) * t ^ (-(n : ℤ)) * ((SignType.sign t₀ : ℝ) ^ (n + 1) *
        ((∏ i ∈ Finset.range j, (-(n : ℝ) - i)) * t⁻¹ ^ (-(n : ℤ) - j)))
      = ((SignType.sign t₀ : ℝ) ^ (n + 1) * (SignType.sign t₀ : ℝ) ^ (n + 1)) *
          (∏ i ∈ Finset.range j, (-(n : ℝ) - i)) * (t ^ (-(n : ℤ)) * t⁻¹ ^ (-(n : ℤ) - j)) := by
        ring
    _ = _ := by rw [hsq, hpow, one_mul]

/-! ## Axial monogenicity is kept -/

/-- **The inversion keeps axial monogenicity** [DDG23, Lemma 4.5 i), p. 11]: if `a + x b` is
monogenic on `axialDomain n V`, then so is `a' + x b'` on the points `x ≠ 0` with `x̄/|x|²`
there. -/
theorem smoothCKMonogenicOnNhd_smoothAxial_kelvin {a b : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hF : SmoothCKMonogenicOnNhd (smoothAxial n a b) (axialDomain n V)) :
    SmoothCKMonogenicOnNhd (smoothAxial n (kelvinA n a b) (kelvinB n a b))
      ({0}ᶜ ∩ ckInversionMap ⁻¹' axialDomain n V) := by
  have hfun : smoothAxial n (kelvinA n a b) (kelvinB n a b) = ckInversion (smoothAxial n a b) := by
    funext p
    rw [ckInversion, ckCauchyKernel_mul_smoothAxial_ckInversionMap]
  rw [hfun]
  exact hF.ckInversion

/-- **The inversion keeps the axial form of degree `k`**: for `Q` homogeneous of degree `k`,
`E(x) ((a + x b) Q)(x̄/|x|²) = ((−1)ᵏ |x|^{−2k}) (a' + x b') Q(x)`. -/
theorem ckInversion_smoothAxialMul {k : ℕ} {Q : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hhom : ∀ (r : ℝ) x, Q (r • x) = r ^ k • Q x) (a b : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    ckInversion (smoothAxialMul n a b Q) p =
      ((-1) ^ k * ((ckSqNorm p)⁻¹) ^ k) • smoothAxialMul n (kelvinA n a b) (kelvinB n a b) Q p := by
  have h2 : (ckInversionMap p).2 = ((-1 : ℝ) * (ckSqNorm p)⁻¹) • p.2 := by
    simp [ckInversionMap, ckConjMap, mul_comm]
  simp only [ckInversion, smoothAxialMul]
  rw [h2, hhom, mul_pow, ← mul_assoc, ← ckCauchyKernel_mul_smoothAxial_ckInversionMap,
    mul_smul_comm]

end CliffordAnalysis
