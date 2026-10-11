/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.GenPowerPlaneWaveCK

/-!
# The generalized power plane-wave integrals below the hyperplane

[DSS92, III.4.3, (4.11), p. 341, lower signs]. On `x₀ < 0` the plane-wave points
`⟨x, ω⟩ + i x₀` lie in the lower half plane, where the principal power `z^α` continues to the real
line by its lower boundary values `\overline{t^α}`: `z^α = \overline{(\bar z)^α}` off the negative
real axis (`lowerPow`, `lowerPow_of_im_neg`). So for `α > 0`, `n ≥ 2` and `Pₖ ∈ M_k`, on
`{−|x| < x₀ < 0}`,

`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) =
λ_k(Re t^α) CK(|x|^{α−k} Pₖ) + λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`
  (`eqOn_planeWaveIntegral_cpow_genPower_neg`),

the source's `C_α^−(Pₖ) = A_{m−1}(C_k(α) p_α + S_k(α) q_α) Pₖ(ξ)`: the sign of the imaginary
constant flips. Against `ω Pₖ(ω)`, by the Funk–Hecke formulas for `ω Pₖ`
(`sphereIntegral_planeWave_mul_position_of_continuous`),

`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ(ω) dσ(ω) =
λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) − λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`
  (`eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_neg`),

the source's `S_α^−(Pₖ)`. The argument is that of `Hardy/GenPowerPlaneWaveCK.lean` mirrored: the
difference, continued by `0` above `x₀ = 0` through the clamp `x₀ ↦ min(x₀, 0)`, is continuous on
`{|x₀| < |x|}`, monogenic off `x₀ = 0`, hence monogenic by Painlevé's theorem, and zero
(`eqOn_planeWaveIntegral_cpow_neg_of_zero_fst`).

See the reference key in `references.md`.
-/

noncomputable section

open Complex MeasureTheory Set Filter Topology ComplexConjugate

namespace CliffordAnalysis

variable {n : ℕ}

/-- The principal power continued from the lower half plane: `z ↦ \overline{(a − i min(b, 0))^α}`
for `z = a + ib`, that is `\overline{(\bar z)^α}` with `\bar z` clamped to the closed upper half
plane. -/
def lowerPow (α : ℂ) (z : ℂ) : ℂ := conj (upperClamp (conj z) ^ α)

theorem continuous_lowerPow {α : ℂ} (hα : 0 < α.re) : Continuous (lowerPow α) :=
  continuous_conj.comp ((continuous_cpow_upperClamp hα).comp continuous_conj)

theorem upperClamp_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) : upperClamp w = w := by
  apply Complex.ext <;> simp [upperClamp, max_eq_left hw]

/-- In the open lower half plane `lowerPow α` is the principal power. -/
theorem lowerPow_of_im_neg (α : ℝ) {z : ℂ} (hz : z.im < 0) : lowerPow α z = z ^ (α : ℂ) := by
  have hz' : z.arg ≠ Real.pi := fun h => by
    have := (arg_eq_pi_iff.1 h).2
    linarith
  rw [lowerPow, upperClamp_of_im_nonneg (by simp; linarith), ← cpow_conj z α hz', conj_ofReal]

/-- On the real line `lowerPow α t = \overline{t^α}`. -/
theorem lowerPow_ofReal (α : ℝ) (t : ℝ) : lowerPow α t = conj ((t : ℂ) ^ (α : ℂ)) := by
  rw [lowerPow, conj_ofReal, upperClamp_of_im_nonneg (by simp)]

/-! ## The lower half space -/

/-- The clamp `(x₀, x) ↦ (min(x₀, 0), x)`. -/
def ckLowerClamp (p : ℝ × EuclideanPoint n) : ℝ × EuclideanPoint n := (min p.1 0, p.2)

theorem continuous_ckLowerClamp : Continuous (ckLowerClamp (n := n)) := by
  unfold ckLowerClamp
  fun_prop

theorem ckLowerClamp_mem_genPowDomain {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n genPowDomain) : ckLowerClamp p ∈ axialDomain n genPowDomain := by
  rw [mem_axialDomain_genPowDomain] at hp ⊢
  refine ⟨hp.1, lt_of_le_of_lt ?_ hp.2⟩
  simp only [ckLowerClamp]
  rcases le_total p.1 0 with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]; nlinarith [sq_nonneg p.1]

/-- Below `x₀ = 0` the plane-wave integral of `lowerPow α` is that of `z^α`. -/
theorem planeWaveIntegral_lowerPow_of_neg (α : ℝ)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n)) {p : ℝ × EuclideanPoint n}
    (hp : p.1 < 0) :
    planeWaveIntegral n (lowerPow α) h p = planeWaveIntegral n (fun z => z ^ (α : ℂ)) h p := by
  simp only [planeWaveIntegral]
  congr 1
  funext η
  rw [lowerPow_of_im_neg α (by rw [planeWaveCoord_apply]; simpa using hp)]

/-- **A plane-wave integral of `z^α` agreeing from below with a monogenic `G` on `x₀ = 0` agrees
with it on `{−|x| < x₀ < 0}`**, `n ≥ 2`, `α > 0`: the boundary values are those of `lowerPow α`. -/
theorem eqOn_planeWaveIntegral_cpow_neg_of_zero_fst (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    (h : C(unitSphere n, EuclideanCliffordCoordinates n))
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G (axialDomain n genPowDomain))
    (hbd0 : ∀ x : EuclideanPoint n, x ≠ 0 → planeWaveIntegral n (lowerPow α) h (0, x) = G (0, x)) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) h) G
      (axialDomain n genPowDomain ∩ {p | p.1 < 0}) := by
  set C := planeWaveIntegral n (fun z => z ^ (α : ℂ)) h
  set F := planeWaveIntegral n (lowerPow α) h
  set O := axialDomain n genPowDomain
  have hO : IsOpen O := isOpen_axialDomain isOpen_genPowDomain
  have hα' : 0 < (α : ℂ).re := by simpa using hα
  set H : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n := fun p =>
    F (ckLowerClamp p) - G (ckLowerClamp p) with hHdef
  have hx0 : ∀ {p : ℝ × EuclideanPoint n}, p ∈ O → p.2 ≠ 0 := fun {p} hp h0 => by
    have := (mem_axialDomain_genPowDomain.1 hp).1
    rw [h0] at this
    simp [euclideanSqNorm, euclideanNormSq] at this
  have hbd : ∀ {p : ℝ × EuclideanPoint n}, p ∈ O → 0 ≤ p.1 → H p = 0 := fun {p} hp hp0 => by
    have hc : ckLowerClamp p = (0, p.2) := by simp [ckLowerClamp, min_eq_right hp0]
    rw [hHdef]
    dsimp only
    rw [hc, sub_eq_zero]
    exact hbd0 _ (hx0 hp)
  have hneg : ∀ {p : ℝ × EuclideanPoint n}, p.1 < 0 → H p = C p - G p := fun {p} hp0 => by
    have hc : ckLowerClamp p = p := by simp [ckLowerClamp, min_eq_left hp0.le]
    rw [hHdef]
    dsimp only
    rw [hc]
    exact congrArg (· - G p) (planeWaveIntegral_lowerPow_of_neg α h hp0)
  -- continuity on the cone
  have hGc : ContinuousOn (ckCoordinates G) O := fun p hp =>
    (hG p hp).1.continuousAt.continuousWithinAt
  have hcont : ContinuousOn (ckCoordinates H) O := by
    have h1 : Continuous (ckCoordinates F ∘ ckLowerClamp) :=
      (continuous_planeWaveIntegral (continuous_lowerPow hα') h).comp continuous_ckLowerClamp
    have h2 : ContinuousOn (ckCoordinates G ∘ ckLowerClamp) O :=
      hGc.comp continuous_ckLowerClamp.continuousOn fun p hp => ckLowerClamp_mem_genPowDomain hp
    have he :
        ckCoordinates H = ckCoordinates F ∘ ckLowerClamp - ckCoordinates G ∘ ckLowerClamp := by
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
    fun q hq hq0 => by rw [zero_smul, hbd hq hq0.ge]
  rintro p ⟨hp, hp0⟩
  have := hzero hp
  simp only [zero_smul] at this
  rw [hneg hp0, sub_eq_zero] at this
  exact this

/-- On `x₀ = 0`, the plane-wave integral of `lowerPow α` against `Pₖ` is the combination of
generalized powers with the sign of the imaginary constant flipped. -/
theorem planeWaveIntegral_lowerPow_zero_fst {α : ℝ} (hα : 0 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    planeWaveIntegral n (lowerPow α) (sphereRestrictCoord n M) (0, x) =
      funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGenPower (α - k) k M (0, x) -
        (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im)) •
          outerGenPower (α - k - 1) k M (0, x) := by
  set t : EuclideanSpace ℝ (Fin n) := (euclideanSpaceEquiv n).symm x
  have ht : t ≠ 0 := fun h => hx (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  have hr : 0 < ‖t‖ := norm_pos_iff.2 ht
  set η : unitSphere n := unitSphereNormalize ht
  have hxη : x = ‖t‖ • euclideanSpaceEquiv n η := by
    simp only [η, unitSphereNormalize, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, t,
      ContinuousLinearEquiv.apply_symm_apply]
  have hα' : 0 < (α : ℂ).re := by simpa using hα
  have hc : Continuous fun s : ℝ => lowerPow α ((‖t‖ * s : ℝ) + (0 : ℝ) * I) :=
    (continuous_lowerPow hα').comp (by fun_prop)
  have hpt : ∀ s : ℝ, lowerPow α ((‖t‖ * s : ℝ) + (0 : ℝ) * I) =
      conj (((‖t‖ ^ α : ℝ) : ℂ) * (s : ℂ) ^ (α : ℂ)) := fun s => by
    rw [ofReal_zero, zero_mul, add_zero, lowerPow_ofReal, ofReal_mul, ofReal_mul_cpow hr,
      ofReal_cpow hr.le]
  rw [hxη, genPower_combination_zero_fst hM _ _ hr η]
  simp only [planeWaveIntegral, sphereRestrictCoord_apply, sphereCoordinates_apply,
    LinearEquiv.symm_apply_apply]
  rw [sphereIntegral_planeWave_mul_sphereRestrict_of_continuous hc hM η]
  simp only [hpt, conj_re, conj_im, re_ofReal_mul, im_ofReal_mul, neg_mul_eq_mul_neg]
  rw [funkHeckeCoefficient_const_mul, show (fun s : ℝ => ‖t‖ ^ α * -((s : ℂ) ^ (α : ℂ)).im) =
      fun s : ℝ => (-‖t‖ ^ α) * ((s : ℂ) ^ (α : ℂ)).im by funext s; ring,
    funkHeckeCoefficient_const_mul]
  rw [smul_sub, smul_smul, smul_smul, neg_mul, neg_smul, mul_neg, neg_smul, mul_comm (‖t‖ ^ α)]

/-- **The generalized power plane-wave integrals below the hyperplane** [DSS92, III.4.3, (4.11),
p. 341, lower signs], `n ≥ 2`, `α > 0`: on `{−|x| < x₀ < 0}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) Pₖ(ω) dσ(ω) =
λ_k(Re t^α) CK(|x|^{α−k} Pₖ) + λ_{k+1}(Im t^α) CK(x |x|^{α−k−1} Pₖ)`, the source's
`A_{m−1}(C_k(α) p_α + S_k(α) q_α) Pₖ(ξ)`. -/
theorem eqOn_planeWaveIntegral_cpow_genPower_neg (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereRestrictCoord n M))
      (fun p => funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          innerGenPower (α - k) k M p +
        funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          outerGenPower (α - k - 1) k M p)
      (axialDomain n genPowDomain ∩ {p | p.1 < 0}) := by
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have h := eqOn_planeWaveIntegral_cpow_neg_of_zero_fst hn hα _
    (((smoothCKMonogenicOnNhd_innerGenPower (α - k) hM).const_smul hO _).sub hO
      ((smoothCKMonogenicOnNhd_outerGenPower (α - k - 1) hM).const_smul hO
        (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).im))))
    fun x hx => planeWaveIntegral_lowerPow_zero_fst hα hM hx
  intro p hp
  rw [h hp]
  simp only [neg_smul, sub_neg_eq_add]

/-! ## The integrals against `ω Pₖ(ω)` -/

/-- **Plane-wave integrals against `ω Pₖ` are axial**: for `f` continuous along `r t + i x₀` and
`P_k ∈ M_k`, at `x = r ξ`, `∫ ψ_ω(f(r ⟨ξ, ω⟩ + i x₀)) ω P_k(ω) dσ(ω) =
λ_{k+1}(f₁) ξ P_k(ξ) + λ_k(f₂) P_k(ξ)`, `f₁ + i f₂ = f(r · + i x₀)`, by `ω² = −1`. -/
theorem sphereIntegral_planeWave_mul_position_of_continuous {f : ℂ → ℂ} {x₀ r : ℝ}
    (hc : Continuous fun t : ℝ => f ((r * t : ℝ) + x₀ * I)) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (η : unitSphere n) :
    sphereIntegral (fun ω =>
        planeWaveHom ω (f (planeWaveCoord ω (x₀, r • euclideanSpaceEquiv n η))) *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            sphereRestrict n M ω)) =
      funkHeckeCoefficient n (k + 1) (fun t => (f ((r * t : ℝ) + x₀ * I)).re) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) *
            sphereRestrict n M η) +
        funkHeckeCoefficient n k (fun t => (f ((r * t : ℝ) + x₀ * I)).im) •
          sphereRestrict n M η := by
  set F₁ : ℝ → ℝ := fun t => (f ((r * t : ℝ) + x₀ * I)).re
  set F₂ : ℝ → ℝ := fun t => (f ((r * t : ℝ) + x₀ * I)).im
  have hF₁c : Continuous F₁ := continuous_re.comp hc
  have hF₂c : Continuous F₂ := continuous_im.comp hc
  have hinner : Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_subtype_val.inner continuous_const
  have hsplit : ∀ ω : unitSphere n,
      planeWaveHom ω (f (planeWaveCoord ω (x₀, r • euclideanSpaceEquiv n η))) *
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            sphereRestrict n M ω) =
        F₁ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              sphereRestrict n M ω) +
          F₂ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • sphereRestrict n M ω := fun ω => by
    have hιι := ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv ω)
    rw [planeWaveCoord_smul, planeWaveHom_apply, sub_mul, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, ← mul_assoc, hιι, neg_one_mul, smul_neg,
      sub_neg_eq_add]
  have hpos : ∀ ω : unitSphere n,
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        sphereRestrict n M ω = sphereRestrict n (polynomialPosition M) ω := fun ω => by
    simp only [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  simp_rw [hsplit]
  rw [sphereIntegral_add,
    sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic hF₁c.continuousOn hM η,
    sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic hF₂c.continuousOn hM η]
  · simp_rw [hpos]
    exact integrable_sphereCoordinates
      (continuous_sphereCoordinates_smul_sphereRestrict (hF₁c.comp hinner) _)
  · exact integrable_sphereCoordinates
      (continuous_sphereCoordinates_smul_sphereRestrict (hF₂c.comp hinner) M)

/-- On `x₀ = 0`, the plane-wave integral of `lowerPow α` against `ω Pₖ` is
`λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) − λ_k(Im t^α) CK(|x|^{α−k} Pₖ)` there. -/
theorem planeWaveIntegral_lowerPow_sphereMulWeight_zero_fst {α : ℝ} (hα : 0 < α) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    planeWaveIntegral n (lowerPow α) (sphereMulWeight (sphereRestrictCoord n M)) (0, x) =
      (-funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im)) •
          innerGenPower (α - k) k M (0, x) -
        (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re)) •
          outerGenPower (α - k - 1) k M (0, x) := by
  set t : EuclideanSpace ℝ (Fin n) := (euclideanSpaceEquiv n).symm x
  have ht : t ≠ 0 := fun h => hx (by simpa [t] using congrArg (euclideanSpaceEquiv n) h)
  have hr : 0 < ‖t‖ := norm_pos_iff.2 ht
  set η : unitSphere n := unitSphereNormalize ht
  have hxη : x = ‖t‖ • euclideanSpaceEquiv n η := by
    simp only [η, unitSphereNormalize, map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, t,
      ContinuousLinearEquiv.apply_symm_apply]
  have hα' : 0 < (α : ℂ).re := by simpa using hα
  have hc : Continuous fun s : ℝ => lowerPow α ((‖t‖ * s : ℝ) + (0 : ℝ) * I) :=
    (continuous_lowerPow hα').comp (by fun_prop)
  have hpt : ∀ s : ℝ, lowerPow α ((‖t‖ * s : ℝ) + (0 : ℝ) * I) =
      conj (((‖t‖ ^ α : ℝ) : ℂ) * (s : ℂ) ^ (α : ℂ)) := fun s => by
    rw [ofReal_zero, zero_mul, add_zero, lowerPow_ofReal, ofReal_mul, ofReal_mul_cpow hr,
      ofReal_cpow hr.le]
  rw [hxη, genPower_combination_zero_fst hM _ _ hr η]
  simp only [planeWaveIntegral, sphereMulWeight, ContinuousMap.coe_mk, cliffordCoordMulCLM_apply,
    LinearEquiv.symm_apply_apply, sphereRestrictCoord_apply, sphereCoordinates_apply, spherePoint]
  rw [sphereIntegral_planeWave_mul_position_of_continuous hc hM η]
  simp only [hpt, conj_re, conj_im, re_ofReal_mul, im_ofReal_mul, neg_mul_eq_mul_neg]
  rw [funkHeckeCoefficient_const_mul, show (fun s : ℝ => ‖t‖ ^ α * -((s : ℂ) ^ (α : ℂ)).im) =
      fun s : ℝ => (-‖t‖ ^ α) * ((s : ℂ) ^ (α : ℂ)).im by funext s; ring,
    funkHeckeCoefficient_const_mul]
  module

/-- **The plane-wave integrals against `ω Pₖ` below the hyperplane** [DSS92, III.4.3, (4.11),
p. 341, lower signs], `n ≥ 2`, `α > 0`: on `{−|x| < x₀ < 0}`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^α) ω Pₖ(ω) dσ(ω) =
λ_{k+1}(Re t^α) CK(x |x|^{α−k−1} Pₖ) − λ_k(Im t^α) CK(|x|^{α−k} Pₖ)`, the source's
`S_α^−(Pₖ) = A_{m−1}(C_{k+1}(α) q_α − S_{k−1}(α) p_α) Pₖ(ξ)`. -/
theorem eqOn_planeWaveIntegral_cpow_sphereMulWeight_genPower_neg (hn : 2 ≤ n) {α : ℝ}
    (hα : 0 < α) {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    EqOn (planeWaveIntegral n (fun z => z ^ (α : ℂ)) (sphereMulWeight (sphereRestrictCoord n M)))
      (fun p => funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re) •
          outerGenPower (α - k - 1) k M p -
        funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im) •
          innerGenPower (α - k) k M p)
      (axialDomain n genPowDomain ∩ {p | p.1 < 0}) := by
  have hO : IsOpen (axialDomain n genPowDomain) := isOpen_axialDomain isOpen_genPowDomain
  have h := eqOn_planeWaveIntegral_cpow_neg_of_zero_fst hn hα _
    (((smoothCKMonogenicOnNhd_innerGenPower (α - k) hM).const_smul hO
        (-funkHeckeCoefficient n k (fun t => ((t : ℂ) ^ (α : ℂ)).im))).sub hO
      ((smoothCKMonogenicOnNhd_outerGenPower (α - k - 1) hM).const_smul hO
        (-funkHeckeCoefficient n (k + 1) (fun t => ((t : ℂ) ^ (α : ℂ)).re))))
    fun x hx => planeWaveIntegral_lowerPow_sphereMulWeight_zero_fst hα hM hx
  intro p hp
  rw [h hp]
  simp only [neg_smul, sub_neg_eq_add]
  abel

end CliffordAnalysis
