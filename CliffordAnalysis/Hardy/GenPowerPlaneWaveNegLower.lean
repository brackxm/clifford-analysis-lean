/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.GenPowerPlaneWaveNeg
import CliffordAnalysis.Hardy.GenPowerPlaneWaveLower

/-!
# (4.11) below the hyperplane for `−1 < α ≤ 0`

[DSS92, III.4.3, (4.11), p. 341, lower signs]. On `x₀ < 0` the plane-wave integrals of `z^α` are
those of `lowerPow α`, the principal power continued from the lower half plane
(`Hardy/GenPowerPlaneWaveLower.lean`), and `lowerPow α (a + i s) = \overline{(a + i max(−s, 0))^α}`
(`lowerPow_ofReal_add`). So the argument of `Hardy/GenPowerPlaneWaveNeg.lean` applies mirrored:
the Funk–Hecke reduction off the axis (`planeWaveIntegral_cmul_lowerPow_eq`) and the continuity of
its constants make `p ↦ C(min(x₀, 0), x)` continuous off the axis
(`continuousOn_planeWaveIntegral_cmul_lowerPow_lowerClamp`), and Painlevé's theorem with the
identity theorem (`eqOn_of_zero_fst_of_continuousOn_lowerClamp`) gives, for `n ≥ 2` and
`−1 < α ≤ 0`, on `{−|x| < x₀ < 0}`,

`C_α(Pₖ) = λ_k(Re t^α) CK(|x|^{α−k} Pₖ) + λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`,
`S_α(Pₖ) = λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) − λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`

(`eqOn_planeWaveIntegral_cpow_genPower_neg_of_neg_one_lt`,
`eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_neg_of_neg_one_lt`). With
`Hardy/GenPowerPlaneWaveLower.lean`, (4.11) holds with both signs for every real `α > −1`.

See the reference key in `references.md`.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology ComplexConjugate

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- `lowerPow α (a + i s) = \overline{(a + i max(−s, 0))^α}`. -/
theorem lowerPow_ofReal_add (α : ℂ) (a s : ℝ) :
    lowerPow α ((a : ℂ) + s * I) = conj ((((a : ℝ) : ℂ) + ((max (-s) 0 : ℝ) : ℂ) * I) ^ α) := by
  rw [lowerPow]
  congr 2
  apply Complex.ext <;> simp [upperClamp]

/-- **The plane-wave integrals of `c lowerPow α` off the axis through Funk–Hecke**, `n ≥ 2`,
`−1 < α ≤ 0`, at `(s, x)`, `x ≠ 0`, `r = |x|`. -/
theorem planeWaveIntegral_cmul_lowerPow_eq (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α) (hα0 : α ≤ 0)
    (c : ℂ) {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℝ)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    planeWaveIntegral n (fun z => c * lowerPow α z) (sphereRestrictCoord n M) (s, x) =
      funkHeckeCoefficient n k (fun t => (c * conj ((((‖(euclideanSpaceEquiv n).symm x‖ * t : ℝ) :
          ℂ) + ((max (-s) 0 : ℝ) : ℂ) * I) ^ (α : ℂ))).re) •
          cliffordPolynomialRealize n M (‖(euclideanSpaceEquiv n).symm x‖⁻¹ • x) -
        funkHeckeCoefficient n (k + 1)
          (fun t => (c * conj ((((‖(euclideanSpaceEquiv n).symm x‖ * t : ℝ) : ℂ) +
            ((max (-s) 0 : ℝ) : ℂ) * I) ^ (α : ℂ))).im) •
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
  set s' : ℝ := max (-s) 0
  have hf : ∀ u : ℝ, c * lowerPow α (((r * u : ℝ) : ℂ) + s * I) =
      c * conj ((((r * u : ℝ) : ℂ) + (s' : ℂ) * I) ^ (α : ℂ)) := fun u => by
    rw [lowerPow_ofReal_add]
  have hmeas : Measurable fun u : ℝ => c * conj ((((r * u : ℝ) : ℂ) + (s' : ℂ) * I) ^ (α : ℂ)) :=
    measurable_const.mul (continuous_conj.measurable.comp
      ((Complex.measurable_ofReal.comp (measurable_const.mul measurable_id)).add
        measurable_const |>.pow_const _))
  have hint : ∀ g : ℂ → ℝ, Measurable g → (∀ z, |g z| ≤ ‖z‖) →
      Integrable (fun ω : unitSphere n => g (c * conj ((((r * inner ℝ
        (ω : EuclideanSpace ℝ (Fin n)) η : ℝ) : ℂ) + (s' : ℂ) * I) ^ (α : ℂ))))
        (sphereMeasure n) := fun g hg hgz => by
    refine (((integrable_abs_inner_rpow hn hα η).const_mul (r ^ α)).const_mul ‖c‖).mono'
      ((hg.comp (hmeas.comp hφc.measurable)).aestronglyMeasurable) ?_
    filter_upwards [ae_inner_ne_zero hn η] with ω hω
    rw [Real.norm_eq_abs]
    refine (hgz _).trans ?_
    rw [norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
    refine (norm_cpow_le_abs_rpow hα0 (mul_ne_zero hr.ne' hω) s').trans (le_of_eq ?_)
    rw [abs_mul, abs_of_pos hr, Real.mul_rpow hr.le (abs_nonneg _)]
  have hm₁ : Measurable fun u : ℝ => (c * lowerPow α (((r * u : ℝ) : ℂ) + s * I)).re := by
    simp only [hf]; exact Complex.measurable_re.comp hmeas
  have hm₂ : Measurable fun u : ℝ => (c * lowerPow α (((r * u : ℝ) : ℂ) + s * I)).im := by
    simp only [hf]; exact Complex.measurable_im.comp hmeas
  have hi₁ : Integrable (fun ω : unitSphere n => (c * lowerPow α (((r * inner ℝ
      (ω : EuclideanSpace ℝ (Fin n)) η : ℝ) : ℂ) + s * I)).re) (sphereMeasure n) := by
    simp only [hf]; exact hint _ Complex.measurable_re fun z => Complex.abs_re_le_norm z
  have hi₂ : Integrable (fun ω : unitSphere n => (c * lowerPow α (((r * inner ℝ
      (ω : EuclideanSpace ℝ (Fin n)) η : ℝ) : ℂ) + s * I)).im) (sphereMeasure n) := by
    simp only [hf]; exact hint _ Complex.measurable_im fun z => Complex.abs_im_le_norm z
  have hrepr := sphereIntegral_planeWave_mul_sphereRestrict_of_integrable
    (f := fun z => c * lowerPow α z) (x₀ := s) (r := r) (η := η) hm₁ hm₂ hi₁ hi₂ hM
  rw [hxη]
  simp only [planeWaveIntegral, sphereRestrictCoord_apply, sphereCoordinates_apply,
    LinearEquiv.symm_apply_apply]
  rw [hrepr, sphereRestrict_apply, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  simp only [hf]

/-- **The plane-wave integrals of `c lowerPow α` are continuous up to `x₀ = 0` from below**, off
the axis, `n ≥ 2`, `−1 < α ≤ 0`. -/
theorem continuousOn_planeWaveIntegral_cmul_lowerPow_lowerClamp (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    (hα0 : α ≤ 0) (c : ℂ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    ContinuousOn (fun p => ckCoordinates
      (planeWaveIntegral n (fun z => c * lowerPow α z) (sphereRestrictCoord n M)) (ckLowerClamp p))
      {p : ℝ × EuclideanPoint n | p.2 ≠ 0} := by
  set S : Set (ℝ × EuclideanPoint n) := {p | p.2 ≠ 0}
  set nr : ℝ × EuclideanPoint n → ℝ := fun p => ‖(euclideanSpaceEquiv n).symm p.2‖
  have hnr : Continuous nr :=
    continuous_norm.comp ((euclideanSpaceEquiv n).symm.continuous.comp continuous_snd)
  have hnr0 : ∀ p ∈ S, 0 < nr p := fun p hp => norm_pos_iff.2 fun h => hp (by
    simpa using congrArg (euclideanSpaceEquiv n) h)
  set q : ℝ × EuclideanPoint n → ℝ × ℝ := fun p => (max (-min p.1 0) 0, nr p)
  have hq : Continuous q :=
    ((continuous_fst.min continuous_const).neg.max continuous_const).prodMk hnr
  have hqQ : MapsTo q S {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 < q.2} := fun p hp =>
    ⟨le_max_right _ _, hnr0 p hp⟩
  set w : ℝ × EuclideanPoint n → EuclideanPoint n := fun p => (nr p)⁻¹ • p.2
  have hw : ContinuousOn w S :=
    ((hnr.continuousOn.inv₀ fun p hp => (hnr0 p hp).ne').smul continuous_snd.continuousOn)
  set A : ℝ × ℝ → ℝ := fun q => funkHeckeCoefficient n k
    (fun t => (c * conj ((((q.2 * t : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ))).re)
  set B : ℝ × ℝ → ℝ := fun q => funkHeckeCoefficient n (k + 1)
    (fun t => (c * conj ((((q.2 * t : ℝ) : ℂ) + q.1 * I) ^ (α : ℂ))).im)
  have hA : ContinuousOn (A ∘ q) S := fun p hp =>
    (continuousWithinAt_funkHeckeCoefficient_cpow hn hα hα0 k
      (g := fun w => (c * conj w).re)
      (continuous_re.comp (continuous_const.mul continuous_conj))
      (K := ‖c‖) (fun w => (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]))
      (hqQ hp)).comp hq.continuousWithinAt hqQ
  have hB : ContinuousOn (B ∘ q) S := fun p hp =>
    (continuousWithinAt_funkHeckeCoefficient_cpow hn hα hα0 (k + 1)
      (g := fun w => (c * conj w).im)
      (continuous_im.comp (continuous_const.mul continuous_conj))
      (K := ‖c‖) (fun w => (Complex.abs_im_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]))
      (hqQ hp)).comp hq.continuousWithinAt hqQ
  have hR : ContinuousOn (fun p => 𝔈 (cliffordPolynomialRealize n M (w p))) S :=
    (cliffordPolynomialRealize_smooth M).continuous.comp_continuousOn hw
  have hR' : ContinuousOn
      (fun p => 𝔈 (cliffordPolynomialRealize n (polynomialPosition M) (w p))) S :=
    (cliffordPolynomialRealize_smooth (polynomialPosition M)).continuous.comp_continuousOn hw
  refine ((hA.smul hR).sub (hB.smul hR')).congr fun p hp => ?_
  simp only [ckCoordinates, ckLowerClamp]
  rw [planeWaveIntegral_cmul_lowerPow_eq hn hα hα0 c hM _ hp, map_sub, map_smul, map_smul,
    cliffordPolynomialRealize_polynomialPosition]
  rfl

/-- **The mirror of `eqOn_of_zero_fst_of_continuousOn_upperClamp`**, `n ≥ 2`: if `D = C` below
`x₀ = 0`, `C` is a solution off `x₀ = 0`, `D` is continuous up to `x₀ = 0` from below and agrees
there with a monogenic `G`, then `C = G` on `{−|x| < x₀ < 0}`. -/
theorem eqOn_of_zero_fst_of_continuousOn_lowerClamp (hn : 2 ≤ n)
    {C D G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hCm : SmoothCKMonogenicOnNhd C {p : ℝ × EuclideanPoint n | p.1 ≠ 0})
    (hDC : ∀ p : ℝ × EuclideanPoint n, p.1 < 0 → D p = C p)
    (hcont : ContinuousOn (fun p => ckCoordinates D (ckLowerClamp p))
      {p : ℝ × EuclideanPoint n | p.2 ≠ 0})
    (hG : SmoothCKMonogenicOnNhd G (axialDomain n genPowDomain))
    (hbd0 : ∀ x : EuclideanPoint n, x ≠ 0 → D (0, x) = G (0, x)) :
    EqOn C G (axialDomain n genPowDomain ∩ {p | p.1 < 0}) := by
  set O := axialDomain n genPowDomain
  have hO : IsOpen O := isOpen_axialDomain isOpen_genPowDomain
  set H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p =>
    D (ckLowerClamp p) - G (ckLowerClamp p) with hHdef
  have hx0 : ∀ {p : ℝ × EuclideanPoint n}, p ∈ O → p.2 ≠ 0 := fun {p} hp h0 => by
    have := (mem_axialDomain_genPowDomain.1 hp).1
    rw [h0] at this
    simp [euclideanSqNorm, euclideanNormSq] at this
  have hbd : ∀ {p : ℝ × EuclideanPoint n}, p ∈ O → 0 ≤ p.1 → H p = 0 := fun {p} hp hp0 => by
    have hc : ckLowerClamp p = (0, p.2) := by simp [ckLowerClamp, min_eq_right hp0]
    simp only [hHdef, hc, sub_eq_zero]
    exact hbd0 _ (hx0 hp)
  have hneg : ∀ {p : ℝ × EuclideanPoint n}, p.1 < 0 → H p = C p - G p := fun {p} hp0 => by
    have hc : ckLowerClamp p = p := by simp [ckLowerClamp, min_eq_left hp0.le]
    simp only [hHdef, hc, hDC p hp0]
  have hGc : ContinuousOn (ckCoordinates G) O := fun p hp =>
    (hG p hp).1.continuousAt.continuousWithinAt
  have hcontH : ContinuousOn (ckCoordinates H) O := by
    have h2 : ContinuousOn (ckCoordinates G ∘ ckLowerClamp) O :=
      hGc.comp continuous_ckLowerClamp.continuousOn fun p hp => ckLowerClamp_mem_genPowDomain hp
    have he : ckCoordinates H = (fun p => ckCoordinates D (ckLowerClamp p)) -
        ckCoordinates G ∘ ckLowerClamp := by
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
    rcases lt_or_gt_of_ne (show p.1 ≠ 0 from hp0) with hneg' | hpos'
    · refine (hCG p ⟨hp, hneg'.ne⟩).congr_of_eventuallyEq ?_
      have hU : {q : ℝ × EuclideanPoint n | q.1 < 0} ∈ 𝓝 p :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds hneg'
      filter_upwards [hU] with q hq
      exact (hneg hq).symm
    · refine (h0 p hp).congr_of_eventuallyEq ?_
      have hU : O ∩ {q : ℝ × EuclideanPoint n | 0 < q.1} ∈ 𝓝 p :=
        (hO.inter (isOpen_lt continuous_const continuous_fst)).mem_nhds ⟨hp, hpos'⟩
      filter_upwards [hU] with q hq
      rw [zero_smul, hbd hq.1 hq.2.le]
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
    fun q hq hq0 => by rw [zero_smul, hbd hq hq0.ge]
  rintro p ⟨hp, hp0⟩
  have := hzero hp
  simp only [zero_smul] at this
  rw [hneg hp0, sub_eq_zero] at this
  exact this

/-- On `x₀ = 0`, for `−1 < α ≤ 0`, the plane-wave integral of `c lowerPow α` in terms of
`λ_j(Re t^α)`, `λ_j(Im t^α)`. -/
theorem planeWaveIntegral_cmul_lowerPow_zero_fst (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    (hα0 : α ≤ 0) (c : ℂ) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    planeWaveIntegral n (fun z => c * lowerPow α z) (sphereRestrictCoord n M) (0, x) =
      ‖(euclideanSpaceEquiv n).symm x‖ ^ α • (
        funkHeckeCoefficient n k (fun u => (c * conj ((u : ℂ) ^ (α : ℂ))).re) •
          cliffordPolynomialRealize n M (‖(euclideanSpaceEquiv n).symm x‖⁻¹ • x) -
        funkHeckeCoefficient n (k + 1) (fun u => (c * conj ((u : ℂ) ^ (α : ℂ))).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (‖(euclideanSpaceEquiv n).symm x‖⁻¹ • x) *
            cliffordPolynomialRealize n M (‖(euclideanSpaceEquiv n).symm x‖⁻¹ • x))) := by
  rw [planeWaveIntegral_cmul_lowerPow_eq hn hα hα0 c hM 0 hx]
  set r := ‖(euclideanSpaceEquiv n).symm x‖
  have hr : 0 < r := norm_pos_iff.2 fun h => hx (by
    simpa using congrArg (euclideanSpaceEquiv n) h)
  have hpow : ∀ u : ℝ, c * conj ((((r * u : ℝ) : ℂ) + ((max (-0 : ℝ) 0 : ℝ) : ℂ) * I) ^ (α : ℂ)) =
      ((r ^ α : ℝ) : ℂ) * (c * conj ((u : ℂ) ^ (α : ℂ))) := fun u => by
    rw [neg_zero, max_self, ofReal_zero, zero_mul, add_zero, ofReal_mul, ofReal_mul_cpow hr,
      map_mul, ← ofReal_cpow hr.le, Complex.conj_ofReal]
    ring
  simp only [hpow, re_ofReal_mul, im_ofReal_mul]
  rw [funkHeckeCoefficient_const_mul, funkHeckeCoefficient_const_mul, smul_sub, smul_smul,
    smul_smul]

/-- On `x₀ = 0`, for `−1 < α ≤ 0`, the plane-wave integral of `lowerPow α` against `Pₖ` is the
combination of generalized powers with the sign of the imaginary constant flipped. -/
theorem planeWaveIntegral_lowerPow_zero_fst_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    planeWaveIntegral n (lowerPow α) (sphereRestrictCoord n M) (0, x) =
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGenPower (α - k) k M (0, x) +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGenPower (α - k - 1) k M (0, x) := by
  have h1 : (fun z : ℂ => (1 : ℂ) * lowerPow α z) = lowerPow α := funext fun z => one_mul _
  have h := planeWaveIntegral_cmul_lowerPow_zero_fst hn hα hα0 1 hM hx
  rw [h1] at h
  rw [h]
  set t : EuclideanSpace ℝ (Fin n) := (euclideanSpaceEquiv n).symm x
  have ht : t ≠ 0 := fun h => hx (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  set r := ‖t‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 ht
  set η : unitSphere n := unitSphereNormalize ht
  have hη : euclideanSpaceEquiv n η = r⁻¹ • x := by
    simp only [η, unitSphereNormalize, map_smul, t, ContinuousLinearEquiv.apply_symm_apply, r]
  have hxη : x = r • euclideanSpaceEquiv n η := by
    rw [hη, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hre : (fun u : ℝ => ((1 : ℂ) * conj ((u : ℂ) ^ (α : ℂ))).re) =
      fun u : ℝ => ((u : ℂ) ^ (α : ℂ)).re := funext fun u => by simp
  have him : (fun u : ℝ => ((1 : ℂ) * conj ((u : ℂ) ^ (α : ℂ))).im) =
      fun u : ℝ => (-1) * ((u : ℂ) ^ (α : ℂ)).im := funext fun u => by simp
  rw [hre, him, funkHeckeCoefficient_const_mul, ← hη]
  have hc := genPower_combination_zero_fst (α := α) hM
    (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re))
    (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im)) hr η
  rw [sphereRestrict_apply] at hc
  rw [hxη]
  linear_combination (norm := module) -hc

/-- On `x₀ = 0`, for `−1 < α ≤ 0`, the plane-wave integral of `lowerPow α` against `ω Pₖ`. -/
theorem planeWaveIntegral_lowerPow_sphereMulWeight_zero_fst_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    planeWaveIntegral n (lowerPow α) (sphereMulWeight (sphereRestrictCoord n M)) (0, x) =
      funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGenPower (α - k - 1) k M (0, x) -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGenPower (α - k) k M (0, x) := by
  rw [← planeWaveIntegral_neg_I_mul, planeWaveIntegral_cmul_lowerPow_zero_fst hn hα hα0 (-I) hM hx]
  set t : EuclideanSpace ℝ (Fin n) := (euclideanSpaceEquiv n).symm x
  have ht : t ≠ 0 := fun h => hx (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  set r := ‖t‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 ht
  set η : unitSphere n := unitSphereNormalize ht
  have hη : euclideanSpaceEquiv n η = r⁻¹ • x := by
    simp only [η, unitSphereNormalize, map_smul, t, ContinuousLinearEquiv.apply_symm_apply, r]
  have hxη : x = r • euclideanSpaceEquiv n η := by
    rw [hη, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hre : (fun u : ℝ => (-I * conj ((u : ℂ) ^ (α : ℂ))).re) =
      fun u : ℝ => (-1) * ((u : ℂ) ^ (α : ℂ)).im := funext fun u => by
    simp [Complex.mul_re]
  have him : (fun u : ℝ => (-I * conj ((u : ℂ) ^ (α : ℂ))).im) =
      fun u : ℝ => (-1) * ((u : ℂ) ^ (α : ℂ)).re := funext fun u => by
    simp [Complex.mul_im]
  rw [hre, him, funkHeckeCoefficient_const_mul, funkHeckeCoefficient_const_mul, ← hη]
  have hc := genPower_combination_zero_fst (α := α) hM
    (-funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im))
    (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re)) hr η
  rw [sphereRestrict_apply] at hc
  rw [hxη]
  linear_combination (norm := module) -hc

/-- **(4.11) below the hyperplane for `−1 < α ≤ 0`** [DSS92, III.4.3, (4.11), p. 341, lower signs],
`n ≥ 2`: on `{−|x| < x₀ < 0}`, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) =
λ_k(Re t^α) CK(|x|^{α−k} Pₖ) + λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`. -/
theorem eqOn_planeWaveIntegral_cpow_genPower_neg_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGenPower (α - k) k M p +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGenPower (α - k - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | p.1 < 0}) := by
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have h1 : (fun z : ℂ => (1 : ℂ) * lowerPow α z) = lowerPow α := funext fun z => one_mul _
  have hcont := continuousOn_planeWaveIntegral_cmul_lowerPow_lowerClamp hn hα hα0 1 hM
  rw [h1] at hcont
  exact eqOn_of_zero_fst_of_continuousOn_lowerClamp hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) _)
    (fun p hp => planeWaveIntegral_lowerPow_of_neg α _ hp) hcont
    (((smoothCKMonogenicOnNhd_innerGenPower (α - k) hM).const_smul hO _).add hO
      ((smoothCKMonogenicOnNhd_outerGenPower (α - k - 1) hM).const_smul hO _))
    fun x hx => planeWaveIntegral_lowerPow_zero_fst_of_neg_one_lt hn hα hα0 hM hx

/-- **(4.11) against `ω Pₖ` below the hyperplane for `−1 < α ≤ 0`** [DSS92, III.4.3, (4.11), p. 341,
lower signs], `n ≥ 2`: on `{−|x| < x₀ < 0}`, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ(ω) dσ(ω) =
λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) − λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_neg_of_neg_one_lt (hn : 2 ≤ n)
    {α : ℝ} (hα : -1 < α) (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGenPower (α - k - 1) k M p -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGenPower (α - k) k M p)
      (axialDomain n genPowDomain ∩ {p | p.1 < 0}) := by
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have hcont := continuousOn_planeWaveIntegral_cmul_lowerPow_lowerClamp hn hα hα0 (-I) hM
  rw [planeWaveIntegral_neg_I_mul] at hcont
  exact eqOn_of_zero_fst_of_continuousOn_lowerClamp hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) _)
    (fun p hp => planeWaveIntegral_lowerPow_of_neg α _ hp) hcont
    (((smoothCKMonogenicOnNhd_outerGenPower (α - k - 1) hM).const_smul hO _).sub hO
      ((smoothCKMonogenicOnNhd_innerGenPower (α - k) hM).const_smul hO _))
    fun x hx => planeWaveIntegral_lowerPow_sphereMulWeight_zero_fst_of_neg_one_lt hn hα hα0 hM hx

end CliffordAnalysis
