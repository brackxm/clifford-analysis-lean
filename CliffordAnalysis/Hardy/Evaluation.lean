/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.Cauchy
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Point evaluation on the Hardy space

[BDS82, 24.14–24.15, pp. 189–190]: a monogenic function in the unit ball with `L²` boundary value
`f` is bounded at each point of the ball by a multiple of `‖f‖_{L²(S^{n−1})}`. By the Cauchy integral
formula (`cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel`), `g(t) = ∫ K(t, η) f(η) dσ(η)` with
the Cauchy kernel continuous in `η` on the compact sphere, and `∫ ‖f‖ dσ ≤ σ(S^{n−1})^{1/2} ‖f‖`; the
kernel is bounded uniformly for `|t| ≤ ρ < 1`, whence the bound uniform on compact subsets.

## Main results

* `integral_norm_le_norm_mul_sqrt_sphere` — `∫ ‖f‖ dσ ≤ ‖f‖ σ(S^{n−1})^{1/2}` for `f ∈ L²(S^{n−1})`.
* `exists_norm_cliffordCoordinatesL2_le_of_tendsto` — **the pointwise bound**, `n ≥ 3`.
* `exists_norm_cliffordCoordinatesL2_le_of_tendsto_of_isCompact` — **the uniform bound on a compact
  subset** [BDS82, 24.15], through `exists_norm_cauchyKernel_le`.
* `exists_norm_sphericalMonogenicKernel_le_uniform`, `exists_norm_cliffordTaylorTerm_le` — **the
  Cauchy estimate** `|Pₖ g(x)| ≤ (|x|/r)ᵏ A bₖ sup_{|y|=r} |g|`, `bₖ` polynomial in `k` [BDS82, 11.5.2].
* `cliffordCoordinatesL2_eq_cliffordSphereInnerL2`, `exists_mem_hardyL2_cliffordCoordinatesL2_eq_cliffordSphereInnerL2`
  — **the reproducing kernel of the Hardy space**, `g(rω) = (S_{rω}, f)` [BDS82, 24.17].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **`L²` controls `L¹` on the sphere**: `∫ ‖f‖ dσ ≤ ‖f‖ σ(S^{n−1})^{1/2}`. -/
theorem integral_norm_le_norm_mul_sqrt_sphere (f : CliffordSphereL2 n) :
    ∫ η, ‖f η‖ ∂sphereMeasure n ≤ ‖f‖ * ((sphereMeasure n).real Set.univ) ^ (1 / 2 : ℝ) := by
  have hμ : sphereMeasure n Set.univ < ⊤ := measure_lt_top _ _
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := sphereMeasure n) (p := 1) (q := 2)
    one_le_two (Lp.aestronglyMeasurable f)
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), ← eLpNorm_one_eq_lintegral_eNorm,
    Lp.norm_def]
  have hne : eLpNorm (f : unitSphere n → EuclideanSpace ℝ (Finset (Fin n))) 2 (sphereMeasure n) *
      sphereMeasure n Set.univ ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_lt_top f).ne (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hμ.ne)
  refine (ENNReal.toReal_mono hne h).trans_eq ?_
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, measureReal_def]
  norm_num
  exact Lp.aestronglyMeasurable f

/-- **The pointwise bound on the Hardy space** [BDS82, 24.14, p. 189], `n ≥ 3`: for `ω ∈ S^{n−1}` and
`|r| < 1` there is `C` such that every `g`, `C²` and monogenic on an open `Ω ⊇ B(0, 1)` with traces
converging in `L²` to `f`, satisfies `‖g(rω)‖ ≤ C ‖f‖`, in coordinates: the Cauchy formula with the
kernel bounded on the sphere. -/
theorem exists_norm_cliffordCoordinatesL2_le_of_tendsto (hn : 3 ≤ n) (ω : unitSphere n) {r : ℝ}
    (hr : |r| < 1) :
    ∃ C, ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)},
      IsOpen Ω → CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω →
      ∀ (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n)),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) →
      ∀ {f : CliffordSphereL2 n}, Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f) →
      ‖cliffordCoordinatesL2 g (r • (ω : 𝔼))‖ ≤ C * ‖f‖ := by
  set E := euclideanCliffordCoordinateEquiv n
  set E₂ := cliffordCoordinatesEuclideanEquiv n
  set K : unitSphere n → EuclideanCliffordAlgebra n := fun η =>
    ((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
      (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))
  have hKc : Continuous fun η => E (K η) :=
    continuous_euclideanCliffordCoordinateEquiv_cauchyKernel hn ω hr
  obtain ⟨Kmax, hKmax⟩ := isCompact_univ.exists_bound_of_continuousOn hKc.continuousOn
  have hK0 : 0 ≤ Kmax := (norm_nonneg _).trans (hKmax ω (Set.mem_univ _))
  refine ⟨‖cliffordMulCoord n‖ * Kmax * ((sphereMeasure n).real Set.univ) ^ (1 / 2 : ℝ),
    fun {g Ω} hΩ hg hD hB F hF {f} hlim => ?_⟩
  have hsup : ∀ v : EuclideanSpace ℝ (Finset (Fin n)), ‖E₂.symm v‖ ≤ ‖v‖ := fun v =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun S => by
      simpa [E₂, cliffordCoordinatesEuclideanEquiv] using PiLp.norm_apply_le v S
  have hfi : Integrable (fun η => ‖f η‖) (sphereMeasure n) :=
    ((Lp.memLp f).integrable one_le_two).norm
  rw [cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel hn hΩ hg hD hB F hF hlim ω hr,
    euclideanCliffordCoordinateEquiv_sphereIntegral]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ η, ‖sphereCoordinates (fun η => K η * sphereL2Clifford f η) η‖ ∂sphereMeasure n
      ≤ ∫ η, ‖cliffordMulCoord n‖ * Kmax * ‖f η‖ ∂sphereMeasure n := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          (hfi.const_mul _) (Eventually.of_forall fun η => ?_)
        dsimp only
        rw [sphereCoordinates_apply, ← cliffordMulCoord_apply]
        have hf : E (sphereL2Clifford f η) = E₂.symm (f η) := by
          rw [← sphereCoordinates_apply, sphereCoordinates_sphereL2Clifford]
        rw [hf]
        refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hKmax η (Set.mem_univ _))
          (cliffordMulCoord n).opNorm_nonneg) (hsup _) (norm_nonneg _)
          (mul_nonneg (cliffordMulCoord n).opNorm_nonneg hK0)
    _ = ‖cliffordMulCoord n‖ * Kmax * ∫ η, ‖f η‖ ∂sphereMeasure n := integral_const_mul _ _
    _ ≤ ‖cliffordMulCoord n‖ * Kmax * (‖f‖ * ((sphereMeasure n).real Set.univ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (integral_norm_le_norm_mul_sqrt_sphere f)
          (mul_nonneg (cliffordMulCoord n).opNorm_nonneg hK0)
    _ = ‖cliffordMulCoord n‖ * Kmax * ((sphereMeasure n).real Set.univ) ^ (1 / 2 : ℝ) * ‖f‖ := by
        ring

/-- **The Cauchy kernel is bounded uniformly for `|r| ≤ ρ < 1`**, `n ≥ 3`: `|rω − η| ≥ 1 − ρ`, and
`ω η` is bounded on the sphere. -/
theorem exists_norm_cauchyKernel_le (hn : 3 ≤ n) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ Kmax, ∀ (ω η : unitSphere n) (r : ℝ), |r| ≤ ρ →
      ‖euclideanCliffordCoordinateEquiv n
        (((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
          (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))))‖ ≤ Kmax := by
  set E := euclideanCliffordCoordinateEquiv n
  set σ := (sphereMeasure n).real Set.univ
  set L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    (E.toLinearMap ∘ₗ (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ (euclideanSpaceEquiv n).toLinearMap)
  set M := ‖cliffordMulCoord n‖ * ‖L‖ * ‖L‖
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  have hρ' : 0 < 1 - ρ := by linarith
  refine ⟨(σ * (1 - ρ) ^ n)⁻¹ * (‖E 1‖ + ρ * M), fun ω η r hr => ?_⟩
  have hω : ‖(ω : 𝔼)‖ = 1 := by simp
  have hη : ‖(η : 𝔼)‖ = 1 := by simp
  have hρ0 : 0 ≤ ρ := (abs_nonneg r).trans hr
  -- the product `ω η`
  have hX : ‖E (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))‖ ≤ M := by
    rw [← cliffordMulCoord_apply]
    change ‖cliffordMulCoord n (L ω) (L η)‖ ≤ M
    refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
    have h1 := L.le_opNorm ω
    have h2 := L.le_opNorm η
    rw [hω, mul_one] at h1
    rw [hη, mul_one] at h2
    simp only [M]
    gcongr
  -- the denominator
  have hd : 1 - ρ ≤ ‖r • (ω : 𝔼) - η‖ := by
    have h := norm_sub_norm_le (η : 𝔼) (r • (ω : 𝔼))
    rw [hη, norm_smul, hω, mul_one, Real.norm_eq_abs, norm_sub_rev] at h
    linarith
  have hc : ((σ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹) ≤ (σ * (1 - ρ) ^ n)⁻¹ :=
    inv_anti₀ (by positivity) (by gcongr)
  rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), map_add, map_smul]
  refine mul_le_mul hc ?_ (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hr hX (norm_nonneg _) hρ0

/-- **The pointwise bound on the Hardy space, uniformly for `|r| ≤ ρ < 1`**, `n ≥ 3`: the proof of
`exists_norm_cliffordCoordinatesL2_le_of_tendsto` with the uniform kernel bound. -/
theorem exists_norm_cliffordCoordinatesL2_le_of_tendsto_uniform (hn : 3 ≤ n) {ρ : ℝ} (hρ : ρ < 1) :
    ∃ C, ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)},
      IsOpen Ω → CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω →
      ∀ (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n)),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) →
      ∀ {f : CliffordSphereL2 n}, Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f) →
      ∀ (ω : unitSphere n) {r : ℝ}, |r| ≤ ρ → ‖cliffordCoordinatesL2 g (r • (ω : 𝔼))‖ ≤ C * ‖f‖ := by
  set E₂ := cliffordCoordinatesEuclideanEquiv n
  obtain ⟨Kmax, hKmax⟩ := exists_norm_cauchyKernel_le hn hρ
  refine ⟨‖cliffordMulCoord n‖ * Kmax * ((sphereMeasure n).real Set.univ) ^ (1 / 2 : ℝ),
    fun {g Ω} hΩ hg hD hB F hF {f} hlim ω {r} hr => ?_⟩
  have hK0 : 0 ≤ Kmax := (norm_nonneg _).trans (hKmax ω ω r hr)
  have hsup : ∀ v : EuclideanSpace ℝ (Finset (Fin n)), ‖E₂.symm v‖ ≤ ‖v‖ := fun v =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun S => by
      simpa [E₂, cliffordCoordinatesEuclideanEquiv] using PiLp.norm_apply_le v S
  have hfi : Integrable (fun η => ‖f η‖) (sphereMeasure n) :=
    ((Lp.memLp f).integrable one_le_two).norm
  rw [cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel hn hΩ hg hD hB F hF hlim ω
      (hr.trans_lt hρ), euclideanCliffordCoordinateEquiv_sphereIntegral]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hfi.const_mul (‖cliffordMulCoord n‖ * Kmax)) (Eventually.of_forall fun η => ?_)).trans ?_
  · dsimp only
    rw [sphereCoordinates_apply, ← cliffordMulCoord_apply]
    have hf : euclideanCliffordCoordinateEquiv n (sphereL2Clifford f η) = E₂.symm (f η) := by
      rw [← sphereCoordinates_apply, sphereCoordinates_sphereL2Clifford]
    rw [hf]
    refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hKmax ω η r hr)
      (cliffordMulCoord n).opNorm_nonneg) (hsup _) (norm_nonneg _)
      (mul_nonneg (cliffordMulCoord n).opNorm_nonneg hK0)
  · rw [integral_const_mul]
    calc ‖cliffordMulCoord n‖ * Kmax * ∫ η, ‖f η‖ ∂sphereMeasure n
        ≤ ‖cliffordMulCoord n‖ * Kmax * (‖f‖ * ((sphereMeasure n).real Set.univ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_norm_le_norm_mul_sqrt_sphere f)
            (mul_nonneg (cliffordMulCoord n).opNorm_nonneg hK0)
      _ = _ := by ring

/-- **The uniform bound on a compact subset of the ball, on the Hardy space** [BDS82, 24.15, p. 190],
`n ≥ 3`: for `H` compact in `B(0, 1)` there is `C` with `sup_H ‖g‖ ≤ C ‖f‖` for every `g` monogenic in
the ball with `L²` boundary value `f`: `H` lies in a ball `B(0, ρ)`, `ρ < 1`, and each `t ∈ H` is
`|t| ω`. -/
theorem exists_norm_cliffordCoordinatesL2_le_of_tendsto_of_isCompact (hn : 3 ≤ n) {H : Set 𝔼}
    (hH : IsCompact H) (hHB : H ⊆ ball (0 : 𝔼) 1) :
    ∃ C, ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)},
      IsOpen Ω → CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω →
      ∀ (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n)),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) →
      ∀ {f : CliffordSphereL2 n}, Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f) →
      ∀ t ∈ H, ‖cliffordCoordinatesL2 g t‖ ≤ C * ‖f‖ := by
  obtain ⟨ρ, hρ1, hHρ⟩ := exists_lt_subset_ball hH.isClosed hHB
  obtain ⟨C, hC⟩ := exists_norm_cliffordCoordinatesL2_le_of_tendsto_uniform hn hρ1
  refine ⟨C, fun {g Ω} hΩ hg hD hB F hF {f} hlim t ht => ?_⟩
  have htρ : ‖t‖ < ρ := mem_ball_zero_iff.1 (hHρ ht)
  -- `t = ‖t‖ ω` with `ω ∈ S^{n−1}`
  obtain ⟨ω, hω⟩ : ∃ ω : unitSphere n, t = ‖t‖ • (ω : 𝔼) := by
    by_cases h0 : t = 0
    · have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      obtain ⟨v, hv⟩ := exists_norm_eq 𝔼 zero_le_one
      exact ⟨⟨v, by simpa using hv⟩, by simp [h0]⟩
    · refine ⟨⟨‖t‖⁻¹ • t, ?_⟩, ?_⟩
      · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
      · simp [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0)]
  rw [hω]
  exact hC hΩ hg hD hB F hF hlim ω (by rw [abs_norm]; exact htρ.le)

/-! ## The Cauchy estimate for the Taylor terms -/

/-- **A bound for the monogenic kernels, uniform on the sphere**, `n ≥ 3`:
`|K_k(ω, η)| ≤ A ((k + n − 2) C_k^{(n−2)/2}(1) + C_k^{(n−2)/2}′(1))`, from the Gegenbauer form of `K_k`,
`|C_k^μ(t)| ≤ C_k^μ(1)` [BDS82, 11.1.2] and `|ω η| ≤ M` on the sphere. -/
theorem exists_norm_sphericalMonogenicKernel_le_uniform (hn : 3 ≤ n) :
    ∃ A, 0 ≤ A ∧ ∀ (k : ℕ) (ω η : unitSphere n),
      ‖euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω η)‖ ≤
        A * (((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
          (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1) := by
  set e := euclideanCliffordCoordinateEquiv n
  set σ := (sphereMeasure n).real Set.univ
  set L : 𝔼 →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    (e.toLinearMap ∘ₗ (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ (euclideanSpaceEquiv n).toLinearMap)
  set M := ‖cliffordMulCoord n‖ * ‖L‖ * ‖L‖
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  set c := (((n : ℝ) - 2) * σ)⁻¹
  have hc : 0 ≤ c := inv_nonneg.2 (mul_nonneg (by linarith) hσ.le)
  have hM : 0 ≤ M := by positivity
  refine ⟨c * (M + ‖e 1‖), by positivity, fun k ω η => ?_⟩
  have hω : ‖(ω : 𝔼)‖ = 1 := by simp
  have hη : ‖(η : 𝔼)‖ = 1 := by simp
  have ht : inner ℝ (ω : 𝔼) η ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.1 (abs_inner_le_one_of_mem_unitSphere ω η)
  have hX : ‖e (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))‖ ≤ M := by
    rw [← cliffordMulCoord_apply]
    change ‖cliffordMulCoord n (L ω) (L η)‖ ≤ M
    refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
    have h1 := L.le_opNorm ω
    have h2 := L.le_opNorm η
    rw [hω, mul_one] at h1
    rw [hη, mul_one] at h2
    simp only [M]
    gcongr
  have hXY : ‖e (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) +
        algebraMap ℝ _ (inner ℝ (ω : 𝔼) η))‖ ≤ M + ‖e 1‖ := by
    rw [map_add, Algebra.algebraMap_eq_smul_one, map_smul]
    refine (norm_add_le _ _).trans (add_le_add hX ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ht))
  have hk : (0 : ℝ) ≤ (k : ℝ) + n - 2 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hG := abs_gegenbauerPolynomial_le hn k ht
  have hG' := abs_derivative_gegenbauerPolynomial_le hn k ht
  have hG0 : 0 ≤ (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 := (abs_nonneg _).trans hG
  have hG0' : 0 ≤ (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1 :=
    (abs_nonneg _).trans hG'
  rw [sphericalMonogenicKernel_eq hn, map_smul, map_add, map_smul, map_smul, norm_smul,
    Real.norm_of_nonneg hc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hc
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
  have he1 : ‖e 1‖ ≤ M + ‖e 1‖ := le_add_of_nonneg_left hM
  calc ((k : ℝ) + n - 2) * |(gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval _| * ‖e 1‖ +
        |(Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval _| * ‖e _‖
      ≤ ((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 * (M + ‖e 1‖) +
        (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1 * (M + ‖e 1‖) := by
          gcongr
    _ = (M + ‖e 1‖) * (((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
          (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1) := by ring

/-- **The Cauchy estimate for the Taylor terms** [BDS82, 11.5.2, (11.17), p. 82], `n ≥ 3`: for `g`
monogenic on a neighbourhood of the unit ball, `|g| ≤ G` on the sphere of radius `r < 1`, the `k`-th
Taylor term at `tω` is at most `(|t|/r)ᵏ A bₖ G`, `bₖ = (k + n − 2) C_k(1) + C_k′(1)` with
`C_k = C_k^{(n−2)/2}`, polynomial in `k`: the kernel integral
(`cliffordPolynomialRealize_eq_pow_smul_sphereIntegral`) with the uniform kernel bound. -/
theorem exists_norm_cliffordTaylorTerm_le (hn : 3 ≤ n) :
    ∃ A, 0 ≤ A ∧ ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)},
      IsOpen Ω → CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      Metric.ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω →
      ∀ {Q : ℕ → CliffordPolynomial n}, (∀ k, Q k ∈ homogeneousMonogenicSubmodule n k) →
      (∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k) →
      ∀ {r : ℝ}, 0 < r → r < 1 → ∀ {G : ℝ},
      (∀ η : unitSphere n, ‖euclideanCliffordCoordinateEquiv n (g (euclideanSpaceEquiv n (r • (η : 𝔼))))‖ ≤ G) →
      ∀ (k : ℕ) (ω : unitSphere n) (t : ℝ),
      ‖euclideanCliffordCoordinateEquiv n (((k.factorial : ℝ))⁻¹ •
          cliffordPolynomialRealize n (Q k) (euclideanSpaceEquiv n (t • (ω : 𝔼))))‖ ≤
        (|t| / r) ^ k * (A * (((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
          (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1) * G) := by
  obtain ⟨A, hA, hK⟩ := exists_norm_sphericalMonogenicKernel_le_uniform hn
  set σ := (sphereMeasure n).real Set.univ
  refine ⟨‖cliffordMulCoord n‖ * A * σ, by positivity, fun {g Ω} hΩ hg hD hB {Q} hQ hQT {r} hr0 hr1
    {G} hG k ω t => ?_⟩
  set b := ((k : ℝ) + n - 2) * (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 +
    (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1
  have hmem : ∀ η : unitSphere n, euclideanSpaceEquiv n (r • (η : 𝔼)) ∈ Ω := fun η => hB (by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le]
    simpa using hr1)
  have hFc : Continuous fun η : unitSphere n => cliffordCoordinatesL2 g (r • (η : 𝔼)) :=
    hg.continuousOn.comp_continuous ((euclideanSpaceEquiv n).continuous.comp
      (continuous_subtype_val.const_smul r)) hmem
  have hformula := cliffordPolynomialRealize_eq_pow_smul_sphereIntegral hn hΩ hg hD hB hQ hQT hr0 hr1
    ⟨fun η => cliffordCoordinatesL2 g (r • (η : 𝔼)), hFc⟩ (fun _ => rfl) k ω t
  rw [hformula, map_smul, norm_smul, norm_pow, Real.norm_eq_abs, abs_div, abs_of_pos hr0,
    euclideanCliffordCoordinateEquiv_sphereIntegral]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hpt : ∀ η, ‖sphereCoordinates (fun η => sphericalMonogenicKernel n k ω η *
      g (euclideanSpaceEquiv n (r • (η : 𝔼)))) η‖ ≤ ‖cliffordMulCoord n‖ * (A * b) * G := fun η => by
    rw [sphereCoordinates_apply, ← cliffordMulCoord_apply]
    refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
    have hAb : 0 ≤ A * b := (norm_nonneg _).trans (hK k ω η)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hK k ω η) (cliffordMulCoord n).opNorm_nonneg) (hG η) (norm_nonneg _)
      (mul_nonneg (cliffordMulCoord n).opNorm_nonneg hAb)
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans_eq ?_
  simp only [σ, measureReal_def]
  ring

/-! ## The reproducing kernel of the Hardy space -/

/-- `S e_T` is represented by `η ↦ S(η) e_T` for continuous `S`. -/
theorem sphereMulRightL2_sphereContinuousL2_ae_eq (T : Finset (Fin n))
    (S : C(unitSphere n, EuclideanCliffordCoordinates n)) :
    sphereMulRightL2 (monomialUnitary T) (sphereContinuousL2 n S) =ᵐ[sphereMeasure n]
      fun η => cliffordEuclideanCoord n
        ((euclideanCliffordCoordinateEquiv n).symm (S η) * euclideanCliffordMonomial n T) := by
  rw [sphereMulRightL2, sphereTransformL2Equiv_apply]
  filter_upwards [sphereTransformL2_ae_eq (cliffordMulRightIsometry (monomialUnitary T)) 1
    (sphereContinuousL2 n S), (measurePreserving_orthogonalSphereHomeomorph 1).quasiMeasurePreserving.ae_eq_comp
      (sphereContinuousL2_ae_eq S)] with η h₁ h₂
  rw [h₁]
  simp only [Function.comp_apply] at h₂
  rw [h₂, orthogonalSphereHomeomorph_one]
  have : cliffordCoordinatesEuclideanEquiv n (S η) =
      cliffordEuclideanCoord n ((euclideanCliffordCoordinateEquiv n).symm (S η)) := by
    rw [cliffordEuclideanCoord_apply, LinearEquiv.apply_symm_apply]
  rw [this, cliffordMulRightIsometry_cliffordEuclideanCoord]
  rfl

/-- **The reproducing formula of the Hardy space** [BDS82, 24.17, 29.6.4], `n ≥ 3`: `g(rω) = (S_{rω}, f)`,
the Clifford-valued inner product with the Szegő kernel `S_{rω} = K(rω, ·)‾`, for `g` monogenic in the
ball with boundary value `f`: the Cauchy formula, read coordinatewise, `[(S e_T)‾ f]₀ = (K f)_T`. -/
theorem cliffordCoordinatesL2_eq_cliffordSphereInnerL2 (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {f : CliffordSphereL2 n} (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f))
    (ω : unitSphere n) {r : ℝ} (hr : |r| < 1) (S : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hS : ∀ η, S η = euclideanCliffordCoordinateEquiv n (cliffordConj
      ((((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))))))) :
    cliffordCoordinatesL2 g (r • (ω : 𝔼)) =
      euclideanCliffordCoordinateEquiv n (cliffordSphereInnerL2 (sphereContinuousL2 n S) f) := by
  set K : unitSphere n → EuclideanCliffordAlgebra n := fun η =>
    ((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
      (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))
  rw [cliffordCoordinatesL2_eq_sphereIntegral_cauchyKernel hn hΩ hg hD hB F hF hlim ω hr,
    euclideanCliffordCoordinateEquiv_sphereIntegral]
  -- coordinatewise
  have hae : ∀ T, (fun η => sphereCoordinates (fun η => K η * sphereL2Clifford f η) η T)
      =ᵐ[sphereMeasure n] fun η =>
        inner ℝ ((sphereMulRightL2 (monomialUnitary T) (sphereContinuousL2 n S) :
          unitSphere n → EuclideanSpace ℝ (Finset (Fin n))) η) (f η) := fun T => by
    filter_upwards [sphereMulRightL2_sphereContinuousL2_ae_eq T S] with η hη
    rw [hη, sphereCoordinates_apply]
    have hf : f η = cliffordEuclideanCoord n (sphereL2Clifford f η) := by
      simp [sphereL2Clifford]
    rw [hf, cliffordEuclideanCoord_apply, cliffordEuclideanCoord_apply,
      inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv, hS η,
      LinearEquiv.symm_apply_apply, cliffordConj_mul, cliffordConj_cliffordConj, mul_assoc,
      euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord]
  have hint : ∀ T, Integrable (fun η => sphereCoordinates (fun η => K η * sphereL2Clifford f η) η T)
      (sphereMeasure n) := fun T =>
    (L2.integrable_inner (sphereMulRightL2 (monomialUnitary T) (sphereContinuousL2 n S)) f).congr
      (hae T).symm
  funext T
  rw [eval_integral hint, euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2, L2.inner_def]
  exact integral_congr_ae (hae T)

/-- **The Hardy space has a reproducing kernel** [BDS82, 24.17, p. 192], `n ≥ 3`: for each `rω` in the
ball there is `S ∈ M²` with `g(rω) = (S, f)` for every `g` monogenic in the ball with boundary value `f`. -/
theorem exists_mem_hardyL2_cliffordCoordinatesL2_eq_cliffordSphereInnerL2 (hn : 3 ≤ n)
    (ω : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    ∃ S ∈ hardyL2 n, ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)},
      IsOpen Ω → CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω →
      ∀ (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n)),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) →
      ∀ {f : CliffordSphereL2 n}, Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f) →
      cliffordCoordinatesL2 g (r • (ω : 𝔼)) = euclideanCliffordCoordinateEquiv n (cliffordSphereInnerL2 S f) := by
  set S : C(unitSphere n, EuclideanCliffordCoordinates n) :=
    ⟨fun η => cliffordConjCoord n (euclideanCliffordCoordinateEquiv n
      ((((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))))),
      (cliffordConjCoord n).continuous.comp (continuous_euclideanCliffordCoordinateEquiv_cauchyKernel hn ω hr)⟩
  have hS : ∀ η, S η = euclideanCliffordCoordinateEquiv n (cliffordConj
      ((((sphereMeasure n).real Set.univ * ‖r • (ω : 𝔼) - η‖ ^ n)⁻¹ •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))))) := fun η =>
    cliffordConjCoord_apply _
  exact ⟨sphereContinuousL2 n S, sphereContinuousL2_szegoKernel_mem_hardyL2 hn ω hr S hS,
    fun hΩ hg hD hB F hF _ hlim =>
      cliffordCoordinatesL2_eq_cliffordSphereInnerL2 hn hΩ hg hD hB F hF hlim ω hr S hS⟩

end CliffordAnalysis
