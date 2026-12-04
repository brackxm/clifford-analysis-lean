/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereHilbertExtension
public import CliffordAnalysis.Spherical.SphereAngularSymmetry
public import Mathlib.Analysis.PSeries

/-!
# The Cauchy integral of a smooth function is continuous up to the sphere

For `U` smooth on `ℝⁿ` and `u = U|_{S^{n−1}}`, the components of `u` along
`L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k` decay faster than any power of `k`: `Γ` is diagonal with eigenvalues `−k`
and `k + n − 1`, and `Γ^N u` is again the trace of a smooth function
(`starProjection_sphereContinuousL2_smoothAngular`), so `|λᵢ|^N ‖Pᵢ u‖ ≤ ‖Γ^N u‖`
(`exists_pow_mul_norm_starProjection_le`). With the sup bound `|Q(ω)| ≤ √(dim H_k/σ) ‖Q|_S‖` for
spherical harmonics, the Taylor series `C[u](x) = ∑ₖ M_k(x)`, `M_k|_S = P(k)u`, converges uniformly
on the closed ball, so `C[u]` extends continuously to `|x| ≤ 1`, with boundary values the class
`P u` (`exists_continuousOn_cauchyTransform`), `n ≥ 3`.

Outside the ball `C[f](x) = |x|^{−n} x C[ζf](x/|x|²)` (`cauchyTransform_eq_inversion`): the Cauchy
kernel satisfies `1 + xζ = x(1 + x*ζ)ζ` and `|x − ζ| = |x||x* − ζ|` on the sphere.

The paper's own statements: `Literature/BrackxDeSchepper2009HilbertTransformSphere.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- The `L²` class of the trace of a smooth function. -/
def sphereSmoothL2 {U : EuclideanPoint n → EuclideanCliffordAlgebra n} (hU : CliffordSmooth U) :
    CliffordSphereL2 n :=
  sphereContinuousL2 n ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hU⟩

/-- **Rapid decay**: `|λᵢ|^N ‖Pᵢ u‖ ≤ B` for the trace `u` of a smooth function. -/
theorem exists_pow_mul_norm_starProjection_le (hn : 0 < n) (N : ℕ) :
    ∀ {U : EuclideanPoint n → EuclideanCliffordAlgebra n} (hU : CliffordSmooth U),
      ∃ B, ∀ i, |sphericalDiracEigenvalue n i| ^ N *
        ‖(sphericalDiracPiece n i).starProjection (sphereSmoothL2 hU)‖ ≤ B := by
  induction N with
  | zero =>
    intro U hU
    exact ⟨‖sphereSmoothL2 hU‖, fun i => by
      rw [pow_zero, one_mul]; exact Submodule.norm_starProjection_apply_le _ _⟩
  | succ N ih =>
    intro U hU
    obtain ⟨B, hB⟩ := ih hU.smoothAngular
    refine ⟨B, fun i => ?_⟩
    have h := hB i
    rw [sphereSmoothL2, starProjection_sphereContinuousL2_smoothAngular hn hU, norm_smul,
      Real.norm_eq_abs] at h
    calc |sphericalDiracEigenvalue n i| ^ (N + 1) *
          ‖(sphericalDiracPiece n i).starProjection (sphereSmoothL2 hU)‖ =
        |sphericalDiracEigenvalue n i| ^ N * (|sphericalDiracEigenvalue n i| *
          ‖(sphericalDiracPiece n i).starProjection (sphereSmoothL2 hU)‖) := by ring
      _ ≤ B := h

/-- `‖P(k) u‖ ≤ D/(k + 1)^N`. -/
theorem exists_norm_sphericalMonogenicProjection_le (hn : 0 < n) (N : ℕ)
    {U : EuclideanPoint n → EuclideanCliffordAlgebra n} (hU : CliffordSmooth U) :
    ∃ D, 0 ≤ D ∧ ∀ k : ℕ,
      ‖sphericalMonogenicProjection n k (sphereSmoothL2 hU)‖ ≤ D / ((k : ℝ) + 1) ^ N := by
  obtain ⟨B, hB⟩ := exists_pow_mul_norm_starProjection_le hn N hU
  set f := sphereSmoothL2 hU
  have hB0 : 0 ≤ B := (mul_nonneg (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)).trans (hB (.inl 0))
  refine ⟨2 ^ N * B + ‖f‖, by positivity, fun k => ?_⟩
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (pow_pos hk1 N)]
  have hP : ‖sphericalMonogenicProjection n k f‖ ≤ ‖f‖ :=
    Submodule.norm_starProjection_apply_le _ _
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
    linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N) hB0]
  · have h := hB (.inl k)
    simp only [sphericalDiracEigenvalue, abs_neg, Nat.abs_cast] at h
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : ((k : ℝ) + 1) ^ N ≤ 2 ^ N * (k : ℝ) ^ N := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hk1.le (by linarith) N
    calc ‖sphericalMonogenicProjection n k f‖ * ((k : ℝ) + 1) ^ N
        ≤ ‖sphericalMonogenicProjection n k f‖ * (2 ^ N * (k : ℝ) ^ N) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ = 2 ^ N * ((k : ℝ) ^ N * ‖sphericalMonogenicProjection n k f‖) := by ring
      _ ≤ 2 ^ N * B := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ 2 ^ N * B + ‖f‖ := le_add_of_nonneg_right (norm_nonneg _)

/-- `√(dim H_k/σ) ≤ σ⁻¹(k + 1)ⁿ + 1`. -/
theorem sphericalHarmonicSupConst_le_succ_pow (hn : 0 < n) (k : ℕ) :
    sphericalHarmonicSupConst n k ≤
      ((sphereMeasure n).real Set.univ)⁻¹ * ((k : ℝ) + 1) ^ n + 1 := by
  set σ := (sphereMeasure n).real Set.univ
  have hσ : 0 ≤ σ := ENNReal.toReal_nonneg
  have hd : (Module.finrank ℝ (sphericalHarmonicLp n k) : ℝ) ≤ ((k : ℝ) + 1) ^ n := by
    exact_mod_cast finrank_sphericalHarmonicLp_le hn k
  set x := (Module.finrank ℝ (sphericalHarmonicLp n k) : ℝ) / σ
  have hx0 : 0 ≤ x := by positivity
  have hx : x ≤ σ⁻¹ * ((k : ℝ) + 1) ^ n := by
    simp only [x, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hσ)
  calc sphericalHarmonicSupConst n k = Real.sqrt x := rfl
    _ ≤ Real.sqrt ((x + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = x + 1 := Real.sqrt_sq (by linarith)
    _ ≤ _ := by linarith

/-- **The Cauchy integral of a smooth function extends continuously to the closed ball**, with
boundary values `P u`, `n ≥ 3`. -/
theorem exists_continuousOn_cauchyTransform (hn : 3 ≤ n)
    {U : EuclideanPoint n → EuclideanCliffordAlgebra n} (hU : CliffordSmooth U) :
    ∃ F : EuclideanPoint n → EuclideanCliffordCoordinates n,
      ContinuousOn F {x | euclideanNorm x ≤ 1} ∧
      (∀ x, euclideanNorm x < 1 → 𝔈 (cauchyTransform n (sphereSmoothL2 hU) x) = F x) ∧
      ∃ G : C(unitSphere n, EuclideanCliffordCoordinates n), (∀ ω, G ω = F (𝔢 ω)) ∧
        sphereContinuousL2 n G = hardyProjection n (sphereSmoothL2 hU) := by
  set f := sphereSmoothL2 hU
  set σ := (sphereMeasure n).real Set.univ
  obtain ⟨M, hM, hsum⟩ := exists_hasSum_sphereIntegral_cauchyKernel_mul hn f
  obtain ⟨D, hD0, hD⟩ := exists_norm_sphericalMonogenicProjection_le (by omega) (n + 2) hU
  have hhar : ∀ k, M k ∈ homogeneousHarmonicSubmodule n k := fun k =>
    (mem_homogeneousHarmonicSubmodule _).2 ⟨((mem_homogeneousMonogenicSubmodule _).1 (hM k).1).1,
      homogeneousMonogenic_harmonic ⟨M k, (hM k).1⟩⟩
  set c : ℕ → ℝ := fun k => sphericalHarmonicSupConst n k * (D / ((k : ℝ) + 1) ^ (n + 2))
  have hc0 : ∀ k, 0 ≤ c k := fun k => mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have hcs : Summable c := by
    have hs : Summable fun k : ℕ => (σ⁻¹ + 1) * D * (1 / ((k : ℝ) + 1) ^ 2) := by
      refine Summable.mul_left _ ?_
      have h := (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
      exact (summable_nat_add_iff 1).2 h |>.congr fun k => by push_cast; ring
    refine Summable.of_nonneg_of_le hc0 (fun k => ?_) hs
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hσ : 0 ≤ σ⁻¹ := inv_nonneg.2 ENNReal.toReal_nonneg
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ n := one_le_pow₀ (by linarith)
    calc c k ≤ (σ⁻¹ * ((k : ℝ) + 1) ^ n + 1) * (D / ((k : ℝ) + 1) ^ (n + 2)) :=
          mul_le_mul_of_nonneg_right (sphericalHarmonicSupConst_le_succ_pow (by omega) k) (by positivity)
      _ ≤ ((σ⁻¹ + 1) * ((k : ℝ) + 1) ^ n) * (D / ((k : ℝ) + 1) ^ (n + 2)) := by
          gcongr; nlinarith
      _ = (σ⁻¹ + 1) * D * (1 / ((k : ℝ) + 1) ^ 2) := by
          field_simp; ring
  -- the sup bound on the sphere and in the ball
  have hbdS : ∀ k (ω : unitSphere n), ‖𝔈 (cliffordPolynomialRealize n (M k) (𝔢 ω))‖ ≤ c k :=
    fun k ω => by
      refine (pi_norm_le_iff_of_nonneg (hc0 k)).2 fun s => ?_
      rw [Real.norm_eq_abs]
      have h := abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le (hhar k) ω s
      rw [(hM k).2] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hD k) (Real.sqrt_nonneg _))
  have hbd : ∀ k (x : EuclideanPoint n), euclideanNorm x ≤ 1 →
      ‖𝔈 (cliffordPolynomialRealize n (M k) x)‖ ≤ c k := fun k x hx => by
    obtain ⟨η, hη⟩ := exists_eq_norm_smul_unitSphere (by omega) ((𝔢).symm x)
    have hx' : x = ‖(𝔢).symm x‖ • 𝔢 η := by
      rw [← map_smul, ← hη, ContinuousLinearEquiv.apply_symm_apply]
    rw [hx', cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 (hM k).1).1, map_smul, norm_smul, norm_pow,
      norm_norm]
    have hle : ‖(𝔢).symm x‖ ≤ 1 := by rwa [norm_euclideanSpaceEquiv_symm]
    calc ‖(𝔢).symm x‖ ^ k * ‖𝔈 (cliffordPolynomialRealize n (M k) (𝔢 η))‖
        ≤ 1 * c k := mul_le_mul (pow_le_one₀ (norm_nonneg _) hle) (hbdS k η) (norm_nonneg _)
          zero_le_one
      _ = c k := one_mul _
  set F : EuclideanPoint n → EuclideanCliffordCoordinates n :=
    fun x => ∑' k, 𝔈 (cliffordPolynomialRealize n (M k) x)
  have hunif : TendstoUniformlyOn
      (fun N x => ∑ k ∈ Finset.range N, 𝔈 (cliffordPolynomialRealize n (M k) x)) F atTop
      {x | euclideanNorm x ≤ 1} :=
    tendstoUniformlyOn_tsum_nat hcs fun k x hx => hbd k x hx
  have hcont : ContinuousOn F {x | euclideanNorm x ≤ 1} :=
    hunif.continuousOn (Eventually.of_forall fun N =>
      (continuous_finsetSum (Finset.range N) fun k _ =>
        (cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth (M k))).continuous).continuousOn).frequently
  have hin : ∀ x, euclideanNorm x < 1 → 𝔈 (cauchyTransform n f x) = F x := fun x hx => by
    obtain ⟨ω, r, hr0, hrx, rfl⟩ := exists_eq_euclideanSpaceEquiv_smul (by omega) x
    have hr : |r| < 1 := by rw [abs_of_nonneg hr0, hrx]; exact hx
    rw [cauchyTransform_smul, ← (hsum ω hr).tsum_eq]
  refine ⟨F, hcont, hin, ?_⟩
  -- the boundary class: the traces converge uniformly to `F` on the sphere
  have hmem : ∀ p : ℝ × unitSphere n,
      euclideanNorm (𝔢 (max 0 (min p.1 1) • (p.2 : 𝔼))) ≤ 1 := fun p => by
    rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, Real.norm_eq_abs,
      norm_eq_of_mem_sphere p.2, mul_one, abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_right _ _)
  have hc2 : Continuous fun p : ℝ × unitSphere n => F (𝔢 (max 0 (min p.1 1) • (p.2 : 𝔼))) :=
    (continuousOn_iff_continuous_domRestrict.1 hcont).comp
      (f := fun p => (⟨_, hmem p⟩ : {x : EuclideanPoint n | euclideanNorm x ≤ 1}))
      (Continuous.subtype_mk (by fun_prop) _)
  set Hc := ContinuousMap.curry (⟨_, hc2⟩ : C(ℝ × unitSphere n, EuclideanCliffordCoordinates n))
  set G : C(unitSphere n, EuclideanCliffordCoordinates n) := Hc 1
  refine ⟨G, fun ω => by simp [G, Hc], ?_⟩
  obtain ⟨⟨T, hT, hTlim⟩, -, -⟩ := exists_tendsto_cauchyTransform hn f
  refine tendsto_nhds_unique ?_ hTlim
  have hT' : ∀ᶠ r in 𝓝[<] (1 : ℝ), Hc r = T r := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    ext1 ω
    have hlt : euclideanNorm (𝔢 (r • (ω : 𝔼))) < 1 := by
      rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, Real.norm_eq_abs,
        norm_eq_of_mem_sphere ω, mul_one, abs_of_pos hr.1]
      exact hr.2
    rw [hT r hr.1 hr.2 ω, ← cauchyTransform_smul, hin _ hlt]
    simp [Hc, min_eq_left hr.2.le, max_eq_right hr.1.le]
  exact ((sphereContinuousL2 n).continuous.tendsto G).comp
    (((Hc.continuous.tendsto 1).mono_left nhdsWithin_le_nhds).congr' hT')

/-- `1 + xζ = x(1 + x*ζ)ζ`, `x* = x/|x|²`, for `|ζ| = 1` and `x ≠ 0`. -/
theorem one_add_ι_mul_eq_inversion {x ζ : EuclideanPoint n} (hx : euclideanNormSq x ≠ 0)
    (hζ : euclideanNormSq ζ = 1) :
    ιₙ (x - ζ) * ιₙ ζ = ιₙ x * (ιₙ ((euclideanNormSq x)⁻¹ • x - ζ) * ιₙ ζ * ιₙ ζ) := by
  have hu := ι_mul_ι_self_of_euclideanNormSq_eq_one hζ
  have hxx := CliffordAnalysis.ι_mul_ι_self x
  rw [mul_assoc _ (ιₙ ζ) (ιₙ ζ), hu, mul_neg_one, map_sub, sub_mul, hu, map_sub, map_smul,
    neg_sub, mul_sub, mul_smul_comm, hxx, smul_smul, mul_neg, inv_mul_cancel₀ hx, neg_smul,
    one_smul]

/-- **Outside the ball, `C[f](x) = |x|^{−n} x C[ζf](x*)`**, `x* = x/|x|²`, `n ≥ 1`. -/
theorem cauchyTransform_eq_inversion (hn : 1 ≤ n) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx0 : x ≠ 0) (hx : euclideanNormSq x ≠ 1) :
    cauchyTransform n f x = (euclideanNorm x ^ n)⁻¹ •
      (ιₙ x * cauchyTransform n (spherePositionL2 n f) ((euclideanNormSq x)⁻¹ • x)) := by
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  have hs0 : euclideanNormSq x ≠ 0 := by
    intro h; apply hx0; funext i
    have h' : ∑ j, x j ^ 2 = 0 := h
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).1 h' i
      (Finset.mem_univ _)
    simpa using this
  have hr0 : 0 < euclideanNorm x := by
    rw [euclideanNorm]; exact Real.sqrt_pos.2 (lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm hs0))
  have hy : euclideanNormSq ((euclideanNormSq x)⁻¹ • x) ≠ 1 := by
    rw [euclideanNormSq_normSq_inv_smul]; exact fun h => hx (inv_eq_one.1 h)
  set L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ LinearMap.mulLeft ℝ (ιₙ x) ∘ₗ
      (𝔈).symm.toLinearMap) with hL
  have hLa : ∀ a, L (𝔈 a) = 𝔈 (ιₙ x * a) := fun a => by simp [hL]
  apply (𝔈).injective
  apply smul_right_injective _ hσ
  beta_reduce
  rw [map_smul, smul_comm, ← hLa, ← map_smul L, ← ballCauchyIntegral_sphereL2Clifford hn,
    ← ballCauchyIntegral_sphereL2Clifford hn, ballCauchyIntegral, ballCauchyIntegral,
    ← L.integral_comp_comm (integrable_ballCauchyIntegrand
      (integrable_coord_sphereL2Clifford _) hy), ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [CliffordAnalysis.sphereL2Clifford_spherePositionL2_ae_eq f] with u hu
  have hun := euclideanNormSq_euclideanSpaceEquiv u
  rw [hu, map_smul, hLa, smul_smul, euclideanNorm_sub_inv_smul hx0 hun, ← mul_assoc, ← mul_assoc,
    one_add_ι_mul_eq_inversion hs0 hun, euclideanNorm_sub_comm x]
  congr 1
  · have := pow_ne_zero n hr0.ne'
    field_simp
    rw [div_pow, one_div, inv_div]
  · simp only [mul_assoc]

end CliffordAnalysis
