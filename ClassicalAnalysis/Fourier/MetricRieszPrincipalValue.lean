/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.MetricRieszL2
public import ClassicalAnalysis.NormalizedRadial.Distributions
public import ClassicalAnalysis.PotentialTheory.MetricPoisson

/-!
# The metric Riesz transforms are principal value convolutions

[BDKD07b, §4], the content of (P3): on test functions the Fourier multiplier `Rₖ = T_{τₖ}` of
`ClassicalAnalysis/Fourier/MetricRieszL2.lean` is the principal value convolution with
`(2/a_{m+1}) yₖ/|y|_G^{m+1}` over the ellipsoids of `G`,

`Rₖψ(x̲) = (2/a_{m+1}) Lₖ(ψ(x̲ − ·))`  (`metricRieszL2_testSchwartz`),

`Lₖ` the principal value of `ClassicalAnalysis/PotentialTheory/MetricPoisson.lean`. With `G = BᵀB`
(`metricFactor`) the symbol is `τₖ(η) = (det G)^{−1/2} ∑ⱼ (B⁻¹)ₖⱼ rⱼ(B⁻ᵀη)`, `rⱼ` the Euclidean
Riesz symbols, and the substitutions `η = Bᵀζ` in the Fourier integrals and `w = Bu` in the
principal values carry the Euclidean statement of the library (`temperedConvolve_riesz`,
`tendsto_principalValue_uStar`) to the metric one.

The sign of the Euclidean symbol, `−iξⱼ/|ξ|` for the kernel `+(2/a_{m+1}) wⱼ/|w|^{m+1}`, is pinned down by
`not_forall_tendsto_rieszPrincipalValue_I_symbol`: the symbol `+iξⱼ/|ξ|` printed in [BDeSDeSS08b, p. 93]
fails on a positive bump.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Filter Topology
open scoped FourierTransform SchwartzMap InnerProductSpace ContDiff

namespace ClassicalAnalysis

variable {m : ℕ}

local notation "𝔢" => euclideanSpaceEquiv m

/-- The Fourier transform of a function on `ℝᵐ = Fin m → ℝ`, `ψ̂(ξ) = ∫ 𝐞(−y·ξ) ψ(y) dy`. -/
def coordFourier (ψ : EuclideanPoint m → ℝ) (ξ : EuclideanPoint m) : ℂ :=
  ∫ y, (𝐞 (-(y ⬝ᵥ ξ)) : ℂ) * (ψ y : ℂ)

theorem inner_euclideanSpace_eq (x y : EuclideanSpace ℝ (Fin m)) : ⟪x, y⟫_ℝ = 𝔢 x ⬝ᵥ 𝔢 y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- **The change of variables on `EuclideanSpace`**: `∫ F(Ax) dx = |det A|⁻¹ ∫ F`. -/
theorem integral_euclideanSpace_comp_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.det ≠ 0) (F : EuclideanSpace ℝ (Fin m) → E) :
    ∫ x, F ((𝔢).symm (A *ᵥ 𝔢 x)) = |A.det|⁻¹ • ∫ x, F x := by
  have h1 := measurePreserving_euclideanSpaceEquiv.integral_comp
    (euclideanSpaceEquiv m).toHomeomorph.measurableEmbedding (fun y => F ((𝔢).symm (A *ᵥ y)))
  have h2 := measurePreserving_euclideanSpaceEquiv_symm.integral_comp
    (euclideanSpaceEquiv m).symm.toHomeomorph.measurableEmbedding F
  rw [h1, integral_comp_mulVec hA (fun y => F ((𝔢).symm y)), h2]

/-- `𝓕 (testSchwartz ψ) = ψ̂ ∘ 𝔢`. -/
theorem fourier_testSchwartz {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (ξ : EuclideanSpace ℝ (Fin m)) :
    𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ) ξ = coordFourier ψ (𝔢 ξ) := by
  rw [Real.fourier_eq]
  have h := measurePreserving_euclideanSpaceEquiv_symm.integral_comp
    (euclideanSpaceEquiv m).symm.toHomeomorph.measurableEmbedding
    (fun v => 𝐞 (-⟪v, ξ⟫_ℝ) • (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ) v)
  rw [← h, coordFourier]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [testSchwartz_apply, ContinuousLinearEquiv.apply_symm_apply, inner_euclideanSpace_eq,
    Circle.smul_def, smul_eq_mul]

/-- **The Fourier transform under a linear change of variables**:
`ψ̂(ξ) = |det B|⁻¹ (ψ ∘ B⁻¹)^(B⁻ᵀξ)`. -/
theorem coordFourier_comp {B : Matrix (Fin m) (Fin m) ℝ} (hB : B.det ≠ 0)
    (ψ : EuclideanPoint m → ℝ) (ξ : EuclideanPoint m) :
    coordFourier ψ ξ =
      |B.det|⁻¹ • coordFourier (fun z => ψ (B⁻¹ *ᵥ z)) ((B⁻¹)ᵀ *ᵥ ξ) := by
  have hU : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have h := integral_comp_mulVec hB
    (fun z => (𝐞 (-(z ⬝ᵥ ((B⁻¹)ᵀ *ᵥ ξ))) : ℂ) * (ψ (B⁻¹ *ᵥ z) : ℂ))
  rw [coordFourier, coordFourier, ← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec, dotProduct_mulVec, vecMul_transpose,
    mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]

/-- `G⁻¹ = B⁻¹ B⁻ᵀ`. -/
theorem inv_eq_metricFactor_inv_mul {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    G⁻¹ = (metricFactor G)⁻¹ * ((metricFactor G)⁻¹)ᵀ := by
  rw [show G⁻¹ = ((metricFactor G)ᵀ * metricFactor G)⁻¹ by
    rw [metricFactor_transpose_mul_self hG], Matrix.mul_inv_rev, transpose_nonsing_inv]

/-- **The metric Riesz symbol through the factor**:
`τₖ(Bᵀζ) = (det G)^{−1/2} ∑ⱼ (B⁻¹)ₖⱼ rⱼ(ζ)`. -/
theorem metricRieszSymbol_transpose_mulVec {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (k : Fin m) (ζ : EuclideanPoint m) :
    metricRieszSymbol G k ((𝔢).symm ((metricFactor G)ᵀ *ᵥ ζ)) =
      ((√G.det)⁻¹ : ℂ) * ∑ j, ((metricFactor G)⁻¹ k j : ℂ) *
        rieszL2Symbol (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) ((𝔢).symm ζ) := by
  set B := metricFactor G
  have hB := det_metricFactor_ne_zero hG
  have hU : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have hUT : IsUnit Bᵀ.det := by rwa [det_transpose]
  have h1 : G⁻¹ *ᵥ (Bᵀ *ᵥ ζ) = B⁻¹ *ᵥ ζ := by
    rw [inv_eq_metricFactor_inv_mul hG, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.transpose_mul,
      mul_nonsing_inv _ hU, transpose_one, Matrix.mul_one]
  have h2 : metricSq G⁻¹ (Bᵀ *ᵥ ζ) = ζ ⬝ᵥ ζ := by
    rw [metricSq, h1, show Bᵀ *ᵥ ζ = ζ ᵥ* B by rw [← vecMul_transpose, transpose_transpose],
      ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hU, one_mulVec]
  simp only [metricRieszSymbol, rieszL2Symbol]
  rw [show ((𝔢).symm (Bᵀ *ᵥ ζ)).ofLp = Bᵀ *ᵥ ζ from rfl, h1, h2,
    norm_euclideanSpaceEquiv_symm]
  have hinner : ∀ j, ⟪(𝔢).symm ζ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = ζ j := fun j => by
    rw [inner_euclideanSpace_eq]
    simp [euclideanSpaceEquiv, dotProduct]
  simp only [hinner]
  rw [euclideanNorm, show euclideanNormSq ζ = ζ ⬝ᵥ ζ by simp [euclideanNormSq, dotProduct, sq]]
  simp only [mulVec, dotProduct, Finset.sum_div, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem contDiff_comp_mulVec {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (A : Matrix (Fin m) (Fin m) ℝ) : ContDiff ℝ ∞ fun z => ψ (A *ᵥ z) :=
  hψ.comp (Matrix.mulVecLin A).toContinuousLinearMap.contDiff

theorem integrable_fourier_testSchwartz {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) :
    Integrable (𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 (testSchwartz hψ hc)).integrable

/-- **The metric Riesz multiplier through the factor**: for `ψ` a test function and
`ψ_B = ψ ∘ B⁻¹`, `𝓕⁻(τₖ 𝓕ψ)(y) = (det G)^{−1/2} ∑ⱼ (B⁻¹)ₖⱼ 𝓕⁻(rⱼ 𝓕ψ_B)(By)`. -/
theorem fourierInv_metricRieszSymbol_mul {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (k : Fin m) {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (y : EuclideanSpace ℝ (Fin m)) :
    𝓕⁻ (fun ξ => metricRieszSymbol G k ξ * 𝓕 (testSchwartz hψ hc :
        EuclideanSpace ℝ (Fin m) → ℂ) ξ) y =
      ((√G.det)⁻¹ : ℂ) * ∑ j, ((metricFactor G)⁻¹ k j : ℂ) *
        𝓕⁻ (fun ξ => rieszL2Symbol (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) ξ *
          𝓕 (testSchwartz (contDiff_comp_mulVec hψ (metricFactor G)⁻¹)
            (hasCompactSupport_comp_mulVec hc (by
              rw [det_nonsing_inv, Ring.inverse_eq_inv']
              exact inv_ne_zero (det_metricFactor_ne_zero hG))) :
              EuclideanSpace ℝ (Fin m) → ℂ) ξ) ((𝔢).symm (metricFactor G *ᵥ 𝔢 y)) := by
  set B := metricFactor G with hBdef
  have hB := det_metricFactor_ne_zero hG
  have hBT : Bᵀ.det ≠ 0 := by rwa [det_transpose]
  have hU : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  set f := (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ)
  set f' := (testSchwartz (contDiff_comp_mulVec hψ B⁻¹) (hasCompactSupport_comp_mulVec hc (by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hB)) :
      EuclideanSpace ℝ (Fin m) → ℂ)
  have hf : ∀ x, 𝓕 f ((𝔢).symm (Bᵀ *ᵥ 𝔢 x)) = ((|B.det|⁻¹ : ℝ) : ℂ) * 𝓕 f' x := fun x => by
    rw [fourier_testSchwartz, ContinuousLinearEquiv.apply_symm_apply, coordFourier_comp hB,
      mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ hU, transpose_one, one_mulVec,
      fourier_testSchwartz, Complex.real_smul]
  have hinner : ∀ x, ⟪(𝔢).symm (Bᵀ *ᵥ 𝔢 x), y⟫_ℝ = ⟪x, (𝔢).symm (B *ᵥ 𝔢 y)⟫_ℝ := fun x => by
    rw [inner_euclideanSpace_eq, inner_euclideanSpace_eq, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply, dotProduct_mulVec, ← vecMul_transpose,
      transpose_transpose]
  have hτ : ∀ x, metricRieszSymbol G k ((𝔢).symm (Bᵀ *ᵥ 𝔢 x)) = ((√G.det)⁻¹ : ℂ) *
      ∑ j, (B⁻¹ k j : ℂ) * rieszL2Symbol (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) x :=
    fun x => by
      rw [metricRieszSymbol_transpose_mulVec hG, ContinuousLinearEquiv.symm_apply_apply]
  have hint : ∀ j, Integrable fun x => 𝐞 ⟪x, (𝔢).symm (B *ᵥ 𝔢 y)⟫_ℝ •
      (rieszL2Symbol (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) x * 𝓕 f' x) := by
    intro j
    have h1 := (integrable_fourier_testSchwartz (contDiff_comp_mulVec hψ B⁻¹)
      (hasCompactSupport_comp_mulVec hc (by
        rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hB))).bdd_mul
      (measurable_rieszL2Symbol _).aestronglyMeasurable (c := ‖EuclideanSpace.single j (1 : ℝ)‖)
      (Eventually.of_forall (norm_rieszL2Symbol_le _))
    refine h1.mono ?_ (Eventually.of_forall fun x => ?_)
    · exact ((Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)
        ).aestronglyMeasurable).smul h1.aestronglyMeasurable
    · rw [Circle.norm_smul]
  rw [Real.fourierInv_eq]
  have hsub := integral_euclideanSpace_comp_mulVec hBT
    (fun ξ => 𝐞 ⟪ξ, y⟫_ℝ • (metricRieszSymbol G k ξ * 𝓕 f ξ))
  rw [det_transpose] at hsub
  have hcv : (∫ ξ, 𝐞 ⟪ξ, y⟫_ℝ • (metricRieszSymbol G k ξ * 𝓕 f ξ)) =
      |B.det| • ∫ x, 𝐞 ⟪(𝔢).symm (Bᵀ *ᵥ 𝔢 x), y⟫_ℝ •
        (metricRieszSymbol G k ((𝔢).symm (Bᵀ *ᵥ 𝔢 x)) * 𝓕 f ((𝔢).symm (Bᵀ *ᵥ 𝔢 x))) := by
    rw [hsub, smul_smul, mul_inv_cancel₀ (abs_pos.2 hB).ne', one_smul]
  rw [hcv]
  simp only [hinner, hτ, hf]
  have hpt : ∀ x, 𝐞 ⟪x, (𝔢).symm (B *ᵥ 𝔢 y)⟫_ℝ • (((√G.det)⁻¹ : ℂ) * (∑ j, (B⁻¹ k j : ℂ) *
      rieszL2Symbol (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) x) *
        (((|B.det|⁻¹ : ℝ) : ℂ) * 𝓕 f' x)) = ∑ j, (((√G.det)⁻¹ : ℂ) * ((|B.det|⁻¹ : ℝ) : ℂ) *
          (B⁻¹ k j : ℂ)) • (𝐞 ⟪x, (𝔢).symm (B *ᵥ 𝔢 y)⟫_ℝ •
            (rieszL2Symbol (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) x * 𝓕 f' x)) :=
    fun x => by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
      ring
  simp only [hpt]
  rw [integral_finsetSum (f := fun j x => (((√G.det)⁻¹ : ℂ) * ((|B.det|⁻¹ : ℝ) : ℂ) *
      (B⁻¹ k j : ℂ)) • (𝐞 ⟪x, (𝔢).symm (B *ᵥ 𝔢 y)⟫_ℝ •
        (rieszL2Symbol (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) x * 𝓕 f' x)))
    Finset.univ fun j _ => (hint j).smul (((√G.det)⁻¹ : ℂ) * ((|B.det|⁻¹ : ℝ) : ℂ) * (B⁻¹ k j : ℂ))]
  simp only [integral_smul, Real.fourierInv_eq, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.real_smul, smul_eq_mul]
  have hb : ((|B.det| : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (abs_pos.2 hB).ne'
  push_cast
  field_simp
  rfl

/-! ## The Euclidean Riesz transforms as principal values -/

theorem contDiff_reflect {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (a : EuclideanPoint m) :
    ContDiff ℝ ∞ fun w => ψ (a - w) :=
  hψ.comp (contDiff_const.sub contDiff_id)

theorem hasCompactSupport_reflect {ψ : EuclideanPoint m → ℝ} (hc : HasCompactSupport ψ)
    (a : EuclideanPoint m) : HasCompactSupport fun w => ψ (a - w) :=
  hc.comp_homeomorph (Homeomorph.subLeft a)

/-- The reflected translate `w ↦ ψ(z − w)` of a test function, as a Schwartz function. -/
theorem schwartzReflectTranslate_testSchwartz {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (z : EuclideanSpace ℝ (Fin m)) :
    schwartzReflectTranslate _ z (testSchwartz hψ hc) =
      testSchwartz (contDiff_reflect hψ (𝔢 z)) (hasCompactSupport_reflect hc (𝔢 z)) := by
  ext x
  rw [schwartzReflectTranslate_apply, testSchwartz_apply, testSchwartz_apply, map_sub]

/-- **The Euclidean Riesz transforms are principal values**, `m ≥ 1`:
`𝓕⁻(rⱼ 𝓕ψ)(z) = lim_{ε→0+} (2/a_{m+1}) ∫_{|w|>ε} wⱼ|w|^{−m−1} ψ(z − w) dw`. -/
theorem tendsto_fourierInv_rieszL2Symbol_mul (hm : 0 < m) {ψ : EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (j : Fin m) (z : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun ε : ℝ => (((2 / sphereArea (m + 1)) *
        ∫ w in {w : EuclideanPoint m | ε < euclideanNorm w},
          w j / euclideanNorm w * (euclideanNorm w ^ (-(m : ℝ)) * ψ (𝔢 z - w)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (𝓕⁻ (fun ξ => rieszL2Symbol (EuclideanSpace ℝ (Fin m))
        (EuclideanSpace.single j 1) ξ *
          𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ) ξ) z)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    infer_instance
  have h := temperedConvolve_riesz (EuclideanSpace.single j (1 : ℝ)) (testSchwartz hψ hc) z
  rw [finrank_euclideanSpace_fin] at h
  rw [show (fun ξ => rieszL2Symbol (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) ξ *
      𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ) ξ) =
      fun ξ => -Complex.I * ((⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) *
        𝓕 (testSchwartz hψ hc) ξ by
    funext ξ; rw [SchwartzMap.fourier_coe]; rfl, ← h, temperedConvolve_smul, temperedConvolve,
    schwartzReflectTranslate_testSchwartz, ← two_div_sphereMeasure_succ]
  simp only [Complex.ofReal_mul]
  exact (tendsto_principalValue_uStar hm (contDiff_reflect hψ (𝔢 z))
    (hasCompactSupport_reflect hc (𝔢 z)) j).const_mul _

/-! ## The metric Riesz transforms as principal values -/

theorem euclideanNorm_metricFactor_mulVec {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (u : EuclideanPoint m) : euclideanNorm (metricFactor G *ᵥ u) = √(metricSq G u) := by
  rw [euclideanNorm, metricSq_eq_dotProduct hG]
  congr 1
  simp [euclideanNormSq, dotProduct, sq]

/-- **The substitution `w = Bu` in a principal value integral**:
`∫_{|w|>ε} F(w) dw = |det B| ∫_{|u|_G>ε} F(Bu) du`. -/
theorem setIntegral_euclideanNorm_gt_eq {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (ε : ℝ)
    (F : EuclideanPoint m → ℝ) :
    ∫ w in {w : EuclideanPoint m | ε < euclideanNorm w}, F w =
      √G.det * ∫ u in {u : EuclideanPoint m | ε < √(metricSq G u)}, F (metricFactor G *ᵥ u) := by
  have hB := det_metricFactor_ne_zero hG
  have hS : MeasurableSet {w : EuclideanPoint m | ε < euclideanNorm w} :=
    measurableSet_lt measurable_const (by
      unfold euclideanNorm euclideanNormSq; fun_prop)
  have hS' : MeasurableSet {u : EuclideanPoint m | ε < √(metricSq G u)} :=
    measurableSet_lt measurable_const (continuous_metricSq G).measurable.sqrt
  rw [← integral_indicator hS, ← integral_indicator hS']
  have h := integral_comp_mulVec hB ({w : EuclideanPoint m | ε < euclideanNorm w}.indicator F)
  have hind : (fun u => {w : EuclideanPoint m | ε < euclideanNorm w}.indicator F
      (metricFactor G *ᵥ u)) = {u : EuclideanPoint m | ε < √(metricSq G u)}.indicator
        fun u => F (metricFactor G *ᵥ u) := by
    funext u
    simp only [Set.indicator, Set.mem_ofPred_eq, euclideanNorm_metricFactor_mulVec hG]
  rw [hind] at h
  rw [h, smul_eq_mul, ← mul_assoc, abs_det_metricFactor hG,
    mul_inv_cancel₀ (Real.sqrt_pos.2 hG.det_pos).ne', one_mul]

theorem integrableOn_mulVec_metricConj {G : Matrix (Fin m) (Fin m) ℝ} (B : Matrix (Fin m) (Fin m) ℝ)
    (j : Fin m) {φ : (Fin m → ℝ) → ℝ} (hφ : Continuous φ) (hcs : HasCompactSupport φ) {ε : ℝ}
    (hε : 0 < ε) :
    IntegrableOn (fun v => (B *ᵥ v) j * metricSq G v ^ (-((m : ℝ) + 1) / 2) * φ v)
      {v | ε < √(metricSq G v)} := by
  have h : (fun v => (B *ᵥ v) j * metricSq G v ^ (-((m : ℝ) + 1) / 2) * φ v) =
      fun v => ∑ i, B j i * (v i * metricSq G v ^ (-((m : ℝ) + 1) / 2) * φ v) := by
    funext v
    simp only [mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact integrable_finsetSum _ fun i _ =>
    (integrableOn_metricConj_of_pos G i hφ hcs hε).const_mul _

/-- **The metric Riesz transforms are principal values** [BDKD07b, §4], `m ≥ 1`: for a test
function `ψ`, `𝓕⁻(τₖ 𝓕ψ)(y) = (2/a_{m+1}) Lₖ(ψ(y − ·))`, `Lₖ` the principal value
`lim_{ε→0+} ∫_{|u|_G>ε} uₖ|u|_G^{−m−1} φ(u) du`. -/
theorem fourierInv_metricRieszSymbol_mul_eq (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (k : Fin m) {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (y : EuclideanSpace ℝ (Fin m)) :
    𝓕⁻ (fun ξ => metricRieszSymbol G k ξ * 𝓕 (testSchwartz hψ hc :
        EuclideanSpace ℝ (Fin m) → ℂ) ξ) y =
      ((2 / sphereArea (m + 1) * metricConjPoissonLimit G k (fun u => ψ (𝔢 y - u)) : ℝ) : ℂ) := by
  set B := metricFactor G with hBdef
  have hB := det_metricFactor_ne_zero hG
  have hU : IsUnit B.det := isUnit_iff_ne_zero.2 hB
  have hd : 0 < √G.det := Real.sqrt_pos.2 hG.det_pos
  set c : ℝ := 2 / sphereArea (m + 1)
  set a := 𝔢 y
  set φ : EuclideanPoint m → ℝ := fun u => ψ (a - u)
  have hφ : ContDiff ℝ ∞ φ := contDiff_reflect hψ a
  have hφc : HasCompactSupport φ := hasCompactSupport_reflect hc a
  rw [fourierInv_metricRieszSymbol_mul hG k hψ hc y]
  have hψB := contDiff_comp_mulVec hψ B⁻¹
  have hcB := hasCompactSupport_comp_mulVec hc (A := B⁻¹) (by
    rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hB)
  have hlim := tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_fourierInv_rieszL2Symbol_mul hm hψB hcB j ((𝔢).symm (B *ᵥ a))).const_mul
      ((B⁻¹ k j : ℝ) : ℂ)
  have hlim' := hlim.const_mul ((√G.det)⁻¹ : ℂ)
  refine tendsto_nhds_unique hlim' ?_
  have hL := (Complex.continuous_ofReal.tendsto _).comp
    ((tendsto_setIntegral_metricConjPoissonScalar_zero hG k (hφ.of_le (by simp)) hφc).const_mul c)
  refine hL.congr' (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε (hε : 0 < ε) => ?_)
  simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  have hsub : ∀ j, (∫ w in {w : EuclideanPoint m | ε < euclideanNorm w},
      w j / euclideanNorm w * (euclideanNorm w ^ (-(m : ℝ)) * ψ (B⁻¹ *ᵥ (B *ᵥ a - w)))) =
      √G.det * ∫ u in {u : EuclideanPoint m | ε < √(metricSq G u)},
        (B *ᵥ u) j * metricSq G u ^ (-((m : ℝ) + 1) / 2) * φ u := fun j => by
    rw [setIntegral_euclideanNorm_gt_eq hG]
    congr 1
    refine setIntegral_congr_fun (measurableSet_lt measurable_const
      (continuous_metricSq G).measurable.sqrt) fun u hu => ?_
    have hu' : 0 < √(metricSq G u) := hε.trans hu
    have hq : 0 ≤ metricSq G u := (Real.sqrt_pos.1 hu').le
    simp only [euclideanNorm_metricFactor_mulVec hG, φ]
    rw [← mulVec_sub, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec,
      show metricSq G u ^ (-((m : ℝ) + 1) / 2) = √(metricSq G u) ^ (-((m : ℝ) + 1)) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq]; ring_nf,
      show -((m : ℝ) + 1) = -1 + -(m : ℝ) by ring, Real.rpow_add hu', Real.rpow_neg_one]
    ring
  simp only [hsub]
  have hI : (∫ u in {u : EuclideanPoint m | ε < √(metricSq G u)},
      u k * metricSq G u ^ (-((m : ℝ) + 1) / 2) * φ u) = ∑ j, B⁻¹ k j *
        ∫ u in {u : EuclideanPoint m | ε < √(metricSq G u)},
          (B *ᵥ u) j * metricSq G u ^ (-((m : ℝ) + 1) / 2) * φ u := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ =>
      (integrableOn_mulVec_metricConj B j hφ.continuous hφc hε).const_mul _]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hk : ∑ j, B⁻¹ k j * (B *ᵥ u) j = u k := by
      rw [show ∑ j, B⁻¹ k j * (B *ᵥ u) j = (B⁻¹ *ᵥ (B *ᵥ u)) k from rfl, mulVec_mulVec,
        nonsing_inv_mul _ hU, one_mulVec]
    simp only
    rw [← hk, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ j, ((B⁻¹ k j : ℝ) : ℂ) * ((c * (√G.det * ∫ u in {u : EuclideanPoint m |
      ε < √(metricSq G u)}, (B *ᵥ u) j * metricSq G u ^ (-((m : ℝ) + 1) / 2) * φ u) : ℝ) : ℂ) =
      ((c * (√G.det * ∫ u in {u : EuclideanPoint m | ε < √(metricSq G u)},
        u k * metricSq G u ^ (-((m : ℝ) + 1) / 2) * φ u) : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    rw [hI, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsum]
  have hd' : ((√G.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp

/-- **The metric Riesz transforms on test functions** [BDKD07b, §4], `m ≥ 1`: `Rₖψ` is almost
everywhere the principal value convolution `(2/a_{m+1}) Lₖ(ψ(y − ·))` with
`(2/a_{m+1}) uₖ/|u|_G^{m+1}`. -/
theorem metricRieszL2_testSchwartz (hm : 0 < m) {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (k : Fin m) {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (metricRieszL2 G k ((testSchwartz hψ hc).toLp 2) : EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume]
      fun y => ((2 / sphereArea (m + 1) * metricConjPoissonLimit G k (fun u => ψ (𝔢 y - u)) : ℝ) :
        ℂ) := by
  set f := testSchwartz hψ hc
  set σ := metricRieszSymbol G k
  have hσ := measurable_metricRieszSymbol G k
  have hC := norm_metricRieszSymbol_le hG k
  have hFi : Integrable (𝓕 (f : EuclideanSpace ℝ (Fin m) → ℂ)) :=
    integrable_fourier_testSchwartz hψ hc
  have hF : Integrable (fun ξ => σ ξ * 𝓕 (f : EuclideanSpace ℝ (Fin m) → ℂ) ξ) :=
    hFi.bdd_mul hσ.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hF2 : MemLp (fun ξ => σ ξ * 𝓕 (f : EuclideanSpace ℝ (Fin m) → ℂ) ξ) 2 volume := by
    have h2 : MemLp (𝓕 (f : EuclideanSpace ℝ (Fin m) → ℂ)) 2 volume := by
      rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).memLp 2
    exact h2.of_le_mul (hσ.aestronglyMeasurable.mul h2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by rw [norm_mul]; gcongr; exact hC ξ)
  have hM : symbolMulL2 σ (𝓕 (f.toLp 2)) = hF2.toLp _ := by
    rw [SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    filter_upwards [coeFn_symbolMulL2 hσ hC ((𝓕 f).toLp 2), SchwartzMap.coeFn_toLp (𝓕 f) 2,
      hF2.coeFn_toLp] with ξ h1 h2 h3
    rw [h1, h2, h3, SchwartzMap.fourier_coe]
  rw [metricRieszL2, fourierMultiplierL2_apply, hM]
  filter_upwards [coeFn_fourierInv_toLp_ae_eq hF hF2] with y hy
  rw [hy]
  exact fourierInv_metricRieszSymbol_mul_eq hm hG k hψ hc y

/-! ## The sign of the Riesz symbol -/

/-- **A positive Riesz principal value**: for a bump `ψ ≥ 0` around `−2eⱼ` the integrals
`∫_{|w|>ε} wⱼ|w|^{−m−1} ψ(−w) dw` are, for `0 < ε < 1`, one positive number. -/
theorem exists_rieszPrincipalValue_pos (hm : 0 < m) :
    ∃ (ψ : EuclideanPoint m → ℝ) (_ : ContDiff ℝ ∞ ψ) (_ : HasCompactSupport ψ) (j : Fin m) (L : ℝ),
      0 < L ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
        (∫ w in {w : EuclideanPoint m | ε < euclideanNorm w},
          w j / euclideanNorm w * (euclideanNorm w ^ (-(m : ℝ)) * ψ (𝔢 0 - w))) = L := by
  set j : Fin m := ⟨0, hm⟩
  set c : EuclideanPoint m := Pi.single j (-2)
  let φ : ContDiffBump c := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set f : EuclideanPoint m → ℝ := fun w =>
    w j / euclideanNorm w * (euclideanNorm w ^ (-(m : ℝ)) * φ (𝔢 0 - w))
  have h0 : ∀ w : EuclideanPoint m, 𝔢 0 - w = -w := fun w => by simp
  -- where the bump of `-w` is nonzero, `w_j > 1`
  have hsupp : ∀ w : EuclideanPoint m, φ (-w) ≠ 0 → 1 < w j := fun w hw => by
    have hmem : -w ∈ Metric.ball c 1 := by
      rw [← φ.support_eq]; exact hw
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    have h := (norm_le_pi_norm (-w - c) j).trans_lt hmem
    simp only [Pi.sub_apply, Pi.neg_apply, c, Pi.single_eq_same, Real.norm_eq_abs] at h
    rw [abs_lt] at h
    linarith [h.1, h.2]
  have hnn : 0 ≤ f := fun w => by
    simp only [f, h0]
    by_cases hw : φ (-w) = 0
    · rw [hw, mul_zero, mul_zero]; rfl
    · have := hsupp w hw
      exact mul_nonneg (div_nonneg (by linarith) (euclideanNorm_nonneg w))
        (mul_nonneg (Real.rpow_nonneg (euclideanNorm_nonneg w) _) φ.nonneg)
  have hzero : ∀ w : EuclideanPoint m, euclideanNorm w < 1 → f w = 0 := fun w hw => by
    simp only [f, h0]
    by_contra hne
    have hφ : φ (-w) ≠ 0 := fun h => hne (by rw [h, mul_zero, mul_zero])
    have := hsupp w hφ
    have := (le_abs_self (w j)).trans (abs_apply_le_euclideanNorm w j)
    linarith
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    by_cases hw : w = 0
    · subst hw
      refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(continuous_euclideanNorm.tendsto (0 : EuclideanPoint m)).eventually
        (gt_mem_nhds (show euclideanNorm (0 : EuclideanPoint m) < 1 by
          simp [euclideanNorm, euclideanNormSq]))] with v hv
      exact (hzero v hv).symm
    · have hn := euclideanNorm_ne_zero hw
      refine ((continuous_apply j).continuousAt.div continuous_euclideanNorm.continuousAt hn).mul
        ((continuous_euclideanNorm.continuousAt.rpow_const (Or.inl hn)).mul ?_)
      exact (φ.continuous.comp (continuous_const.sub continuous_id)).continuousAt
  have hcs : HasCompactSupport f := by
    have : HasCompactSupport fun w : EuclideanPoint m => φ (𝔢 0 - w) := by
      simp only [h0]; exact φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg _)
    exact (this.mul_left).mul_left
  have hint : Integrable f := hcont.integrable_of_hasCompactSupport hcs
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, j, ∫ w, f w, ?_, fun ε hε hε1 => ?_⟩
  · rw [integral_pos_iff_support_of_nonneg hnn hint]
    refine (hcont.isOpen_support).measure_pos _ ⟨Pi.single j 2, ?_⟩
    have hφ : φ (-(Pi.single j 2 : EuclideanPoint m)) = 1 :=
      φ.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, show -(Pi.single j 2 : EuclideanPoint m) = c by
          ext i; by_cases hi : i = j
          · subst hi; simp [c]
          · simp [c, Pi.single_eq_of_ne hi]]
        simp [φ])
    have hpos : 0 < euclideanNorm (Pi.single j 2 : EuclideanPoint m) :=
      euclideanNorm_pos_of_ne_zero (by simp)
    simp only [Function.mem_support, f, h0, hφ, mul_one, Pi.single_eq_same]
    exact (mul_pos (div_pos two_pos hpos) (Real.rpow_pos_of_pos hpos _)).ne'
  · refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw => hzero w ?_
    simp only [Set.mem_ofPred_eq, not_lt] at hw
    linarith

/-- **The Euclidean Riesz principal value does not have the symbol `+iξⱼ/|ξ|`**, `m ≥ 1`: the limit
`lim_{ε→0+} (2/a_{m+1}) ∫_{|w|>ε} wⱼ|w|^{−m−1} ψ(z − w) dw` is `𝓕⁻(−iξⱼ/|ξ| 𝓕ψ)(z)`
(`tendsto_fourierInv_rieszL2Symbol_mul`), and for a bump `ψ ≥ 0` around `−2eⱼ` it is positive at `z = 0`,
so it is not also `𝓕⁻(iξⱼ/|ξ| 𝓕ψ)(0) = −𝓕⁻(−iξⱼ/|ξ| 𝓕ψ)(0)`. -/
theorem not_forall_tendsto_rieszPrincipalValue_I_symbol (hm : 0 < m) :
    ¬ ∀ (ψ : EuclideanPoint m → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (j : Fin m)
      (z : EuclideanSpace ℝ (Fin m)),
      Tendsto (fun ε : ℝ => (((2 / sphereArea (m + 1)) *
          ∫ w in {w : EuclideanPoint m | ε < euclideanNorm w},
            w j / euclideanNorm w * (euclideanNorm w ^ (-(m : ℝ)) * ψ (𝔢 z - w)) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (𝓕⁻ (fun ξ => Complex.I * ((⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) *
          𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ) ξ) z)) := by
  intro h
  obtain ⟨ψ, hψ, hc, j, L, hL, hεL⟩ := exists_rieszPrincipalValue_pos hm
  have hT := tendsto_fourierInv_rieszL2Symbol_mul hm hψ hc j 0
  have hP := h ψ hψ hc j 0
  have hconst : Tendsto (fun ε : ℝ => (((2 / sphereArea (m + 1)) *
      ∫ w in {w : EuclideanPoint m | ε < euclideanNorm w},
        w j / euclideanNorm w * (euclideanNorm w ^ (-(m : ℝ)) * ψ (𝔢 0 - w)) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (((2 / sphereArea (m + 1)) * L : ℝ) : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    rw [hεL ε hε.1 hε.2]
  have e1 := tendsto_nhds_unique hT hconst
  have e2 := tendsto_nhds_unique hP hconst
  have hneg : (fun ξ => Complex.I * ((⟪ξ, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / ‖ξ‖ : ℝ) : ℂ) *
      𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ) ξ) = fun ξ =>
      -(rieszL2Symbol (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) ξ *
        𝓕 (testSchwartz hψ hc : EuclideanSpace ℝ (Fin m) → ℂ) ξ) := by
    funext ξ; simp only [rieszL2Symbol]; ring
  rw [hneg, Real.fourierInv_eq, integral_congr_ae (Filter.Eventually.of_forall fun ξ => smul_neg _ _),
    integral_neg, ← Real.fourierInv_eq, e1] at e2
  have hA : 0 < sphereArea (m + 1) := sphereArea_pos (Nat.succ_pos m)
  have : (0 : ℝ) < 2 / sphereArea (m + 1) * L := mul_pos (div_pos two_pos hA) hL
  have h2 : ((2 / sphereArea (m + 1) * L : ℝ) : ℂ) = 0 := by
    linear_combination (-1 / 2 : ℂ) * e2
  exact this.ne' (by exact_mod_cast h2)

end ClassicalAnalysis
