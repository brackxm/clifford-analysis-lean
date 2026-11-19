/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveNegative
public import CliffordAnalysis.GeneralizedPower.PlaneWaveLower

/-!
# (4.11) below the hyperplane for `−1 < α ≤ 0`

[DSS92, III.4.3, (4.11), p. 341, lower signs]. On `x₀ < 0` the plane-wave integrals of `z^α` are
those of `lowerPow α`, the principal power continued from the lower half plane
(`GeneralizedPower/PlaneWaveLower.lean`), and `lowerPow α (a + i s) = \overline{(a + i max(−s,
0))^α}` (`lowerPow_ofReal_add`). So the argument of `GeneralizedPower/PlaneWaveNegative.lean`
applies mirrored: the Funk–Hecke reduction off the axis (`planeWaveIntegral_cmul_lowerPow_eq`) and
the continuity of its constants make `p ↦ C(min(x₀, 0), x)` continuous off the axis
(`continuousOn_planeWaveIntegral_cmul_lowerPow_lowerClamp`), and Painlevé's theorem with the
identity theorem (`eqOn_of_zero_fst_of_continuousOn_lowerClamp`) gives, for `n ≥ 2` and `−1 < α ≤
0`, on `{−|x| < x₀ < 0}`,

`C_α(Pₖ) = λ_k(Re t^α) CK(|x|^{α−k} Pₖ) + λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`,
`S_α(Pₖ) = λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) − λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`

(`eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_mem_Ioc`,
`eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg_of_mem_Ioc`). With
`GeneralizedPower/PlaneWaveLower.lean`, (4.11) holds with both signs for every real `α > −1`.

On `x₀ = 0` itself, at `x = ρξ`, the profiles `t^α`, `\overline{t^α}` and their products with `−i`
(the weight `ω Pₖ`, `ψ_ω(z) ω = ψ_ω(−iz)`) reduce by the Funk–Hecke formula for integrable profiles
(`planeWaveIntegral_smul_sphere_of_rpow_profile`), for every `α > −1`, to the remaining three
cases of [Som88, Proposition 2, p. 106]:
`𝒮^+_α(Pₖ) = ρ^α (λ_{k+1}(Re t^α) ξ + λ_k(Im t^α)) Pₖ(ξ)`,
`𝒞^−_α(Pₖ) = ρ^α (λ_k(Re t^α) + λ_{k+1}(Im t^α) ξ) Pₖ(ξ)` and
`𝒮^−_α(Pₖ) = ρ^α (λ_{k+1}(Re t^α) ξ − λ_k(Im t^α)) Pₖ(ξ)`
(`planeWaveIntegral_cpow_sphereMulWeight_smul_sphere_of_neg_one_lt`,
`planeWaveIntegral_lowerPow_smul_sphere_of_neg_one_lt`,
`planeWaveIntegral_lowerPow_sphereMulWeight_smul_sphere_of_neg_one_lt`).

See the reference key in `references.md`.
-/

@[expose] public section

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
theorem planeWaveIntegral_lowerPow_zero_fst_of_mem_Ioc (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    planeWaveIntegral n (lowerPow α) (sphereRestrictCoord n M) (0, x) =
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGeneralizedPower (α - k) k M (0, x) +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGeneralizedPower (α - k - 1) k M (0, x) := by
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
  have hc := generalizedPower_combination_zero_fst (α := α) hM
    (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re))
    (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im)) hr η
  rw [sphereRestrict_apply] at hc
  rw [hxη]
  linear_combination (norm := module) -hc

@[deprecated (since := "2026-11-18")] alias planeWaveIntegral_lowerPow_zero_fst_of_neg_one_lt :=
  planeWaveIntegral_lowerPow_zero_fst_of_mem_Ioc

/-- On `x₀ = 0`, for `−1 < α ≤ 0`, the plane-wave integral of `lowerPow α` against `ω Pₖ`. -/
theorem planeWaveIntegral_lowerPow_sphereMulWeight_zero_fst_of_mem_Ioc (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n} (hx : x ≠ 0) :
    planeWaveIntegral n (lowerPow α) (sphereMulWeight (sphereRestrictCoord n M)) (0, x) =
      funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGeneralizedPower (α - k - 1) k M (0, x) -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGeneralizedPower (α - k) k M (0, x) := by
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
  have hc := generalizedPower_combination_zero_fst (α := α) hM
    (-funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im))
    (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re)) hr η
  rw [sphereRestrict_apply] at hc
  rw [hxη]
  linear_combination (norm := module) -hc

@[deprecated (since := "2026-11-18")]
alias planeWaveIntegral_lowerPow_sphereMulWeight_zero_fst_of_neg_one_lt :=
  planeWaveIntegral_lowerPow_sphereMulWeight_zero_fst_of_mem_Ioc

/-- **(4.11) below the hyperplane for `−1 < α ≤ 0`** [DSS92, III.4.3, (4.11), p. 341, lower signs],
`n ≥ 2`: on `{−|x| < x₀ < 0}`, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) =
λ_k(Re t^α) CK(|x|^{α−k} Pₖ) + λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`. -/
theorem eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_mem_Ioc (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGeneralizedPower (α - k) k M p +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGeneralizedPower (α - k - 1) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | p.1 < 0}) := by
  have hO : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  have h1 : (fun z : ℂ => (1 : ℂ) * lowerPow α z) = lowerPow α := funext fun z => one_mul _
  have hcont := continuousOn_planeWaveIntegral_cmul_lowerPow_lowerClamp hn hα hα0 1 hM
  rw [h1] at hcont
  exact eqOn_of_zero_fst_of_continuousOn_lowerClamp hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) _)
    (fun p hp => planeWaveIntegral_lowerPow_of_neg α _ hp) hcont
    (((smoothCKMonogenicOnNhd_innerGeneralizedPower (α - k) hM).const_smul hO _).add hO
      ((smoothCKMonogenicOnNhd_outerGeneralizedPower (α - k - 1) hM).const_smul hO _))
    fun x hx => planeWaveIntegral_lowerPow_zero_fst_of_mem_Ioc hn hα hα0 hM hx

@[deprecated (since := "2026-11-18")]
alias eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_neg_one_lt :=
  eqOn_planeWaveIntegral_cpow_generalizedPower_neg_of_mem_Ioc

/-- **(4.11) against `ω Pₖ` below the hyperplane for `−1 < α ≤ 0`** [DSS92, III.4.3, (4.11), p. 341,
lower signs], `n ≥ 2`: on `{−|x| < x₀ < 0}`, `∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ(ω) dσ(ω) =
λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) − λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg_of_mem_Ioc (hn : 2 ≤ n)
    {α : ℝ} (hα : -1 < α) (hα0 : α ≤ 0) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGeneralizedPower (α - k - 1) k M p -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGeneralizedPower (α - k) k M p)
      (axialDomain n generalizedPowerDomain ∩ {p | p.1 < 0}) := by
  have hO : IsOpen (axialDomain n generalizedPowerDomain) :=
      isOpen_axialDomain isOpen_generalizedPowerDomain
  have hcont := continuousOn_planeWaveIntegral_cmul_lowerPow_lowerClamp hn hα hα0 (-I) hM
  rw [planeWaveIntegral_neg_I_mul] at hcont
  exact eqOn_of_zero_fst_of_continuousOn_lowerClamp hn
    (smoothCKMonogenicOnNhd_planeWaveIntegral_cpow (α : ℂ) _)
    (fun p hp => planeWaveIntegral_lowerPow_of_neg α _ hp) hcont
    (((smoothCKMonogenicOnNhd_outerGeneralizedPower (α - k - 1) hM).const_smul hO _).sub hO
      ((smoothCKMonogenicOnNhd_innerGeneralizedPower (α - k) hM).const_smul hO _))
    fun x hx => planeWaveIntegral_lowerPow_sphereMulWeight_zero_fst_of_mem_Ioc hn hα hα0 hM hx

@[deprecated (since := "2026-11-18")]
alias eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg_of_neg_one_lt :=
  eqOn_planeWaveIntegral_cpow_sphereMulWeight_generalizedPower_neg_of_mem_Ioc

/-! ## On `R^m`, for every `α > −1` -/

/-- The plane-wave integral against `Pₖ` on `x₀ = 0`, at `x = ρξ`, for a profile with
`f(ρ t) = ρ^α G(t)`, `|G(t)| ≤ |t|^α`, `α > −1`, `n ≥ 2`:
`ρ^α (λ_k(Re G) Pₖ(ξ) − λ_{k+1}(Im G) ξ Pₖ(ξ))`. -/
theorem planeWaveIntegral_smul_sphere_of_rpow_profile (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) {f : ℂ → ℂ} {G : ℝ → ℂ} (hGm : Measurable G) (hG : ∀ t, ‖G t‖ ≤ |t| ^ α)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ t : ℝ, f ((ρ * t : ℝ) + (0 : ℝ) * Complex.I) = ((ρ ^ α : ℝ) : ℂ) * G t)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (ξ : unitSphere n) :
    planeWaveIntegral n f (sphereRestrictCoord n M) (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n k (fun t => (G t).re) • sphereRestrict n M ξ -
        funkHeckeCoefficient n (k + 1) (fun t => (G t).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ)) := by
  simp only [planeWaveIntegral, sphereRestrictCoord_apply, sphereCoordinates_apply,
    LinearEquiv.symm_apply_apply]
  exact sphereIntegral_planeWave_mul_sphereRestrict_of_rpow_profile hn hα hGm hG hρ hf hM ξ

/-- `|t^α| ≤ |t|^α` for the principal power of a real `t`. -/
theorem norm_ofReal_cpow_ofReal_le (α t : ℝ) : ‖(t : ℂ) ^ (α : ℂ)‖ ≤ |t| ^ α := by
  rw [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs]

/-- `(ρ t + 0 i)^α = ρ^α t^α`, `ρ > 0`. -/
theorem ofReal_mul_add_zero_mul_I_cpow {α ρ : ℝ} (hρ : 0 < ρ) (t : ℝ) :
    ((ρ * t : ℝ) + (0 : ℝ) * Complex.I : ℂ) ^ (α : ℂ) =
      ((ρ ^ α : ℝ) : ℂ) * (t : ℂ) ^ (α : ℂ) := by
  rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_mul, ofReal_mul_cpow hρ,
    Complex.ofReal_cpow hρ.le]

/-- **`𝒮^+_α(Pₖ)` on `R^m`** [Som88, Proposition 2, p. 106; DSS92, III.4.3, (4.9), p. 341],
`n ≥ 2`, `α > −1`: at `x = ρξ`, `ρ > 0`,
`∫ ψ_ω(⟨x, ω⟩^α) ω Pₖ(ω) dσ(ω) = ρ^α (λ_{k+1}(Re t^α) ξ Pₖ(ξ) + λ_k(Im t^α) Pₖ(ξ))`, the source's
`ω_{m−1}(C_{k+1}(α) ξ ρ^α + S_{k−1}(α) ρ^α) Pₖ(ξ)`; `ψ_ω(z) ω = ψ_ω(−iz)`. -/
theorem planeWaveIntegral_cpow_sphereMulWeight_smul_sphere_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M))
        (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ) +
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) • sphereRestrict n M ξ) := by
  rw [← planeWaveIntegral_neg_I_mul, planeWaveIntegral_smul_sphere_of_rpow_profile hn hα
    (G := fun t => -I * (t : ℂ) ^ (α : ℂ)) (by fun_prop)
    (fun t => by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]; exact norm_ofReal_cpow_ofReal_le α t) hρ
    (fun t => by rw [ofReal_mul_add_zero_mul_I_cpow hρ]; ring) hM ξ]
  have hre : (fun t : ℝ => (-I * (t : ℂ) ^ (α : ℂ)).re) = fun t : ℝ => ((t : ℂ) ^ (α : ℂ)).im :=
    funext fun t => by simp [Complex.mul_re]
  have him : (fun t : ℝ => (-I * (t : ℂ) ^ (α : ℂ)).im) =
      fun t : ℝ => (-1) * ((t : ℂ) ^ (α : ℂ)).re :=
    funext fun t => by simp [Complex.mul_im]
  rw [hre, him, funkHeckeCoefficient_const_mul]
  module

/-- **`𝒞^−_α(Pₖ)` on `R^m`** [Som88, Proposition 2, p. 106; DSS92, III.4.3, (4.9), p. 341,
lower sign], `n ≥ 2`, `α > −1`: at `x = ρξ`, `ρ > 0`, the lower boundary value
`\overline{⟨x, ω⟩^α}` gives
`∫ ψ_ω(\overline{⟨x, ω⟩^α}) Pₖ(ω) dσ(ω) = ρ^α (λ_k(Re t^α) Pₖ(ξ) + λ_{k+1}(Im t^α) ξ Pₖ(ξ))`. -/
theorem planeWaveIntegral_lowerPow_smul_sphere_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ} (hα : -1 < α)
    {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (lowerPow α) (sphereRestrictCoord n M) (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) • sphereRestrict n M ξ +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ)) := by
  rw [planeWaveIntegral_smul_sphere_of_rpow_profile hn hα
    (G := fun t => conj ((t : ℂ) ^ (α : ℂ))) (by fun_prop)
    (fun t => by rw [Complex.norm_conj]; exact norm_ofReal_cpow_ofReal_le α t) hρ
    (fun t => by rw [lowerPow_mul_add_zero_mul_I hρ, map_mul, Complex.conj_ofReal]) hM ξ]
  have him : (fun t : ℝ => (conj ((t : ℂ) ^ (α : ℂ))).im) =
      fun t : ℝ => (-1) * ((t : ℂ) ^ (α : ℂ)).im :=
    funext fun t => by simp
  simp only [Complex.conj_re]
  rw [him, funkHeckeCoefficient_const_mul]
  module

/-- **`𝒮^−_α(Pₖ)` on `R^m`** [Som88, Proposition 2, p. 106], `n ≥ 2`, `α > −1`: at `x = ρξ`,
`ρ > 0`, `∫ ψ_ω(\overline{⟨x, ω⟩^α}) ω Pₖ(ω) dσ(ω) =
ρ^α (λ_{k+1}(Re t^α) ξ Pₖ(ξ) − λ_k(Im t^α) Pₖ(ξ))`. -/
theorem planeWaveIntegral_lowerPow_sphereMulWeight_smul_sphere_of_neg_one_lt (hn : 2 ≤ n) {α : ℝ}
    (hα : -1 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {ρ : ℝ} (hρ : 0 < ρ)
    (ξ : unitSphere n) :
    planeWaveIntegral n (lowerPow α) (sphereMulWeight (sphereRestrictCoord n M))
        (0, ρ • euclideanSpaceEquiv n ξ) =
      ρ ^ α • (funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ξ) *
            sphereRestrict n M ξ) -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) • sphereRestrict n M ξ) := by
  rw [← planeWaveIntegral_neg_I_mul, planeWaveIntegral_smul_sphere_of_rpow_profile hn hα
    (G := fun t => -I * conj ((t : ℂ) ^ (α : ℂ))) (by fun_prop)
    (fun t => by
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_conj]; exact norm_ofReal_cpow_ofReal_le α t)
    hρ (fun t => by rw [lowerPow_mul_add_zero_mul_I hρ, map_mul, Complex.conj_ofReal]; ring) hM ξ]
  have hre : (fun t : ℝ => (-I * conj ((t : ℂ) ^ (α : ℂ))).re) =
      fun t : ℝ => (-1) * ((t : ℂ) ^ (α : ℂ)).im :=
    funext fun t => by simp [Complex.mul_re]
  have him : (fun t : ℝ => (-I * conj ((t : ℂ) ^ (α : ℂ))).im) =
      fun t : ℝ => (-1) * ((t : ℂ) ^ (α : ℂ)).re :=
    funext fun t => by simp [Complex.mul_im]
  rw [hre, him, funkHeckeCoefficient_const_mul, funkHeckeCoefficient_const_mul]
  module

end CliffordAnalysis
