/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceHilbertL2
public import ClassicalAnalysis.SmoothDomain.ParallelDomain

/-!
# Boundary values of Cauchy integrals of `L²` densities on a smooth hypersurface

[BDeS08, §5, Theorem 5.1 (i), pp. 7–8, 11, 16]. For a smooth domain `Ω⁺ = {ρ < 0}` of
`ℝ^{n+1}`, `n + 1 ≥ 2` (`ClassicalAnalysis.SmoothDomain`), with surface measure `σ`, normal `ν`,
`L²(∂Ω)` and the Hilbert transform `H`, the Cauchy transforms `C^± = ½(±1 + H)` and the Hardy
spaces `H₂^±(∂Ω)` of `CliffordAnalysis/Hardy/HypersurfaceHilbertL2.lean`:

* **the Cauchy integral of an `L²` density** `C[f](x) = ∫ E(ζ − x) ν(ζ) f(ζ) dσ(ζ)`
  (`hypersurfaceCauchyL2`), the Cauchy integral of the representative, equal to `C[u]` for
  `f = [u]` (`hypersurfaceCauchyL2_boundaryL2`); for `x ∉ ∂Ω` a continuous linear functional of
  `f` (`hypersurfaceCauchyEvalL2`, `exists_norm_coord_hypersurfaceCauchyL2_le`), monogenic off
  `∂Ω` (`smoothMonogenicOnNhd_hypersurfaceCauchyL2`) and vanishing at infinity
  (`tendsto_hypersurfaceCauchyL2_cocompact`); `C[g] = 0` in `Ω⁻` for `g ∈ H₂⁺(∂Ω)` and in `Ω⁺`
  for `g ∈ H₂⁻(∂Ω)` (`hypersurfaceCauchyL2_eq_zero_of_mem_hardyPlusBoundary`, `…Minus…`), hence
  `C[f] = C[C⁺f]` in `Ω⁺` and `C[f] = −C[C⁻f]` in `Ω⁻` (`hypersurfaceCauchyL2_eq_cauchyPlus`,
  `hypersurfaceCauchyL2_eq_neg_cauchyMinus`);
* **the jump across parallel surfaces** `C[g](ξ − tν(ξ)) − C[g](ξ + tν(ξ))` (`cauchyJump`) is a
  Schur integral (`cliffordEuclideanCoord_cauchyJump`) whose kernel has the Poisson-type majorant
  `C t max(t, |ξ − ζ|)^{−m}` (`exists_norm_hypersurfaceCauchyKernel_jump_le`, from the
  non-tangential separation `exists_normal_offset_separation` and the Calderón estimates of the
  Cauchy kernel), Schur-integrable uniformly in `t` (`exists_lintegral_mul_max_rpow_le`); so the
  jumps are bounded on `L²(∂Ω)` uniformly in `0 < t ≤ t₀` (`exists_cauchyJump_bound`), and they
  tend to the identity on `H₂^±(∂Ω)`: on the boundary values of `M∞(Ω^±)` the jump is a trace of a
  continuous function (`tendsto_cauchyJump_of_mem_hardyPlusBoundary`, `…Minus…`);
* **Theorem 5.1 (i), the normal boundary values**: for every `f ∈ L²(∂Ω)` the traces
  `ξ ↦ C[f](ξ ∓ tν(ξ))` (`innerTrace`, `outerTrace`) are bounded on `L²(∂Ω)` uniformly in
  `0 < t ≤ t₀` (`exists_norm_boundaryL2_trace_le`) and converge in `L²(∂Ω)` to `C^±[f]`
  (`tendsto_boundaryL2_innerTrace_hypersurfaceCauchyL2`, `…outerTrace…`): the inner trace of
  `C[f]` is the jump of `C[C⁺f]`, the outer one the jump of `C[C⁻f]`;
* **the truncated Hilbert transforms** `H_t f(ξ) = 2 ∫_{|ζ − ξ| > t} E(ζ − ξ) ν(ζ) f(ζ) dσ(ζ)`
  (`hypersurfaceHilbertTruncL2`) are bounded on `L²(∂Ω)` uniformly in `0 < t ≤ t₀`
  (`exists_norm_hypersurfaceHilbertTruncL2_le`): `H_t = 2T_t − 2R_t`, `T_t` the inner trace and
  `R_t` a residual of Poisson type (`exists_norm_hypersurfaceCauchyKernel_trunc_le`); and
  `H_t f → H f` in `L²(∂Ω)` for every `f` (`tendsto_hypersurfaceHilbertTruncL2`), the Hilbert
  transform being the `L²` principal value;
* **the Hardy spaces `H₂(Ω^±)`** (`hardyDomainInner`, `hardyDomainOuter`): monogenic functions
  in `Ω^±` (in `Ω⁻` vanishing at infinity) with an `L²` normal boundary value
  (`HasInnerBoundaryValue`, `HasOuterBoundaryValue`); `C` maps `L²(∂Ω)` into both
  (`hypersurfaceCauchyL2_mem_hardyDomainInner`, `hypersurfaceCauchyL2_mem_hardyDomainOuter`);
* **Cauchy's formula in `H₂(Ω^±)`**: for `F ∈ H₂(Ω⁺)` with boundary value `h`, `F = C[h]` in `Ω⁺`,
  `C[h] = 0` in `Ω⁻` and `h ∈ H₂⁺(∂Ω)` (`HasInnerBoundaryValue.eq_hypersurfaceCauchyL2`,
  `…hypersurfaceCauchyL2_eq_zero`, `…mem_hardyPlusBoundary`), and in `Ω⁻` `F = −C[h]`,
  `h ∈ H₂⁻(∂Ω)` (`HasOuterBoundaryValue.eq_neg_hypersurfaceCauchyL2`, …): Cauchy's formula on the
  parallel domains `Ω_t = Φ_t(Ω^±)`, `Φ_t = id − tN`
  (`ClassicalAnalysis.SmoothDomain.parallelDomain`), transported to `∂Ω`
  (`coord_hypersurfaceCauchy_parallelDomain`), and `t → 0`
  (`tendsto_hypersurfaceCauchy_parallelDomain`);
* **the identification** `H₂⁺(∂Ω) ≅ H₂(Ω⁺)`, `g ↦ C[g]` [BDeS08, p. 8]: every `F ∈ H₂(Ω⁺)` is
  `C[g]` in `Ω⁺` for exactly one `g ∈ H₂⁺(∂Ω)`, its boundary value
  (`existsUnique_mem_hardyPlusBoundary_eqOn`, `hasInnerBoundaryValue_of_mem_hardyPlusBoundary`),
  and likewise `H₂⁻(∂Ω) ≅ H₂(Ω⁻)`, `g ↦ C[−g]` (`existsUnique_mem_hardyMinusBoundary_eqOn`);
  consequently a non-zero `h ∈ H₂⁺(∂Ω)ᗮ` is not the boundary value of any function monogenic in
  `Ω⁺` [BDeS08, p. 11], and a non-zero `h ∈ H₂⁻(∂Ω)ᗮ` not that of any function monogenic in `Ω⁻`
  vanishing at infinity [BDeS08, p. 16] (`not_exists_hasInnerBoundaryValue_of_mem_orthogonal`,
  `not_exists_hasOuterBoundaryValue_of_mem_orthogonal`).

Departures: the non-tangential boundary values of the paper are read as `L²` limits of the traces
on the normal parallel surfaces `ξ ∓ tν(ξ)`; the uniform `L²` bound of these traces is obtained
from the jump `C[g](ξ − tν) − C[g](ξ + tν)` for `g ∈ H₂^±(∂Ω)` (one side vanishes by the
Cauchy theorem), whose kernel is of Poisson type, rather than from a comparison with averages
of `H f`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff NNReal ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## Integrals against bounded operator kernels -/

section Pairing

variable {α V W : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `∫ ‖f‖ dμ ≤ μ(α)^{1/2} ‖f‖₂` on a finite measure space. -/
theorem integral_norm_le_of_lp_two (f : Lp V 2 μ) :
    ∫ a, ‖f a‖ ∂μ ≤ (μ univ).toReal ^ (1 / 2 : ℝ) * ‖f‖ := by
  have hm := Lp.aestronglyMeasurable f
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := μ)
    (by norm_num) hm
  have h2 : eLpNorm f 2 μ ≠ ⊤ := (Lp.eLpNorm_lt_top f).ne
  have hu : μ univ ≠ ⊤ := measure_ne_top μ univ
  rw [MeasureTheory.integral_norm_eq_lintegral_eNorm hm,
      ← MeasureTheory.eLpNorm_one_eq_lintegral_eNorm hm, Lp.norm_def]
  have h3 : (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [h3] at h
  calc (eLpNorm f 1 μ).toReal ≤ (eLpNorm f 2 μ * μ univ ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top h2
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hu)) h
    _ = (μ univ).toReal ^ (1 / 2 : ℝ) * (eLpNorm f 2 μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_rpow, mul_comm]

variable [NormedSpace ℝ V]

/-- A bounded operator kernel applied to a square-integrable function is integrable. -/
theorem integrable_clm_apply_of_memLp {k : α → V →L[ℝ] W} (hk : AEStronglyMeasurable k μ)
    {M : ℝ} (hM : ∀ᵐ a ∂μ, ‖k a‖ ≤ M) {f : α → V} (hf : MemLp f 2 μ) :
    Integrable (fun a => k a (f a)) μ := by
  have hf1 : Integrable f μ := hf.integrable one_le_two
  refine (hf1.norm.const_mul M).mono'
    ((ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hk) ?_
  filter_upwards [hM] with a ha
  exact (k a).le_opNorm (f a) |>.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))

/-- `‖∫ k(a) f(a) dμ‖ ≤ M μ(α)^{1/2} ‖f‖₂` for a kernel bounded by `M`. -/
theorem norm_integral_clm_apply_le {k : α → V →L[ℝ] W} {M : ℝ} (hM : ∀ᵐ a ∂μ, ‖k a‖ ≤ M)
    (f : Lp V 2 μ) :
    ‖∫ a, k a (f a) ∂μ‖ ≤ max M 0 * (μ univ).toReal ^ (1 / 2 : ℝ) * ‖f‖ := by
  calc ‖∫ a, k a (f a) ∂μ‖ ≤ ∫ a, max M 0 * ‖f a‖ ∂μ := by
        refine norm_integral_le_of_norm_le
          (((Lp.memLp f).integrable one_le_two).norm.const_mul _) ?_
        filter_upwards [hM] with a ha
        exact (k a).le_opNorm _ |>.trans (by gcongr; exact ha.trans (le_max_left _ _))
    _ = max M 0 * ∫ a, ‖f a‖ ∂μ := integral_const_mul _ _
    _ ≤ max M 0 * ((μ univ).toReal ^ (1 / 2 : ℝ) * ‖f‖) := by
        gcongr; exact integral_norm_le_of_lp_two f
    _ = _ := by ring

variable [CompleteSpace W]

/-- **Integration against a bounded operator kernel** as a continuous linear map on `L²`:
`f ↦ ∫ k(a) f(a) dμ(a)`. -/
def integralCLM (k : α → V →L[ℝ] W) (hk : AEStronglyMeasurable k μ) (M : ℝ)
    (hM : ∀ᵐ a ∂μ, ‖k a‖ ≤ M) : Lp V 2 μ →L[ℝ] W :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ a, k a (f a) ∂μ
      map_add' := fun f g => by
        rw [← integral_add (integrable_clm_apply_of_memLp hk hM (Lp.memLp f))
          (integrable_clm_apply_of_memLp hk hM (Lp.memLp g))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with a ha
        rw [ha, Pi.add_apply, map_add]
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with a ha
        rw [ha, Pi.smul_apply, map_smul] }
    (max M 0 * (μ univ).toReal ^ (1 / 2 : ℝ)) (norm_integral_clm_apply_le hM)

omit [CompleteSpace W] in
/-- `integralCLM k f = ∫ k(a) f(a) dμ`; true by `rfl`. -/
theorem integralCLM_apply (k : α → V →L[ℝ] W) (hk : AEStronglyMeasurable k μ) (M : ℝ)
    (hM : ∀ᵐ a ∂μ, ‖k a‖ ≤ M) (f : Lp V 2 μ) :
    integralCLM k hk M hM f = ∫ a, k a (f a) ∂μ := rfl

omit [CompleteSpace W] in
/-- **Dominated convergence for kernels**: kernels bounded by `M` and converging a.e. give
converging integrals against a fixed square-integrable function. -/
theorem tendsto_integral_clm_apply {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {k : ι → α → V →L[ℝ] W} {k₀ : α → V →L[ℝ] W} {M : ℝ}
    (hk : ∀ᶠ i in l, AEStronglyMeasurable (k i) μ) (hM : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖k i a‖ ≤ M)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i => k i a) l (𝓝 (k₀ a))) {f : α → V} (hf : MemLp f 2 μ) :
    Tendsto (fun i => ∫ a, k i a (f a) ∂μ) l (𝓝 (∫ a, k₀ a (f a) ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun a => M * ‖f a‖) ?_ ?_ ?_ ?_
  · filter_upwards [hk] with i hi using
      (ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂ hf.aestronglyMeasurable hi
  · filter_upwards [hM] with i hi
    filter_upwards [hi] with a ha
    exact (k i a).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  · exact (hf.integrable one_le_two).norm.const_mul M
  · filter_upwards [hlim] with a ha
    exact ((ContinuousLinearMap.apply ℝ W (f a)).continuous.tendsto _).comp ha

omit [CompleteSpace W] in
/-- **Convergence of kernel pairings**: kernels bounded by `M` converging a.e., against functions
converging in `L²`. -/
theorem tendsto_integral_clm_apply_of_tendsto {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {k : ι → α → V →L[ℝ] W} {k₀ : α → V →L[ℝ] W} {M : ℝ}
    (hk : ∀ᶠ i in l, AEStronglyMeasurable (k i) μ) (hM : ∀ᶠ i in l, ∀ᵐ a ∂μ, ‖k i a‖ ≤ M)
    (hlim : ∀ᵐ a ∂μ, Tendsto (fun i => k i a) l (𝓝 (k₀ a))) {f : ι → Lp V 2 μ}
    {f₀ : Lp V 2 μ} (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun i => ∫ a, k i a (f i a) ∂μ) l (𝓝 (∫ a, k₀ a (f₀ a) ∂μ)) := by
  have h1 := tendsto_integral_clm_apply hk hM hlim (Lp.memLp f₀)
  have h2 : Tendsto (fun i => ∫ a, k i a (f i a) ∂μ - ∫ a, k i a (f₀ a) ∂μ) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (g := fun i => max M 0 * (μ univ).toReal ^ (1 / 2 : ℝ) * ‖f i - f₀‖) ?_
    · filter_upwards [hk, hM] with i hki hMi
      have : ∫ a, k i a (f i a) ∂μ - ∫ a, k i a (f₀ a) ∂μ = ∫ a, k i a ((f i - f₀) a) ∂μ := by
        rw [← integral_sub (integrable_clm_apply_of_memLp hki hMi (Lp.memLp _))
          (integrable_clm_apply_of_memLp hki hMi (Lp.memLp _))]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (f i) f₀] with a ha
        rw [ha, Pi.sub_apply, map_sub]
      rw [this]
      exact norm_integral_clm_apply_le hMi _
    · have := (tendsto_iff_norm_sub_tendsto_zero.1 hf).const_mul
        (max M 0 * (μ univ).toReal ^ (1 / 2 : ℝ))
      simpa using this
  simpa using h2.add h1

end Pairing

/-! ## The Cauchy integral of an `L²` density -/

section CauchyL2

variable {m : ℕ} (D : SmoothDomain m)

/-- **The Cauchy integral of an `L²` density** `C[f](x) = ∫_{∂Ω} E(ζ − x) ν(ζ) f(ζ) dσ(ζ)`, the
Cauchy integral of the representative of `f` (read back in the Clifford algebra). -/
def hypersurfaceCauchyL2 (f : HypersurfaceL2 D) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  hypersurfaceCauchy D (fun ζ => (cliffordEuclideanCoord m).symm (f ζ)) x

variable {D}

/-- **The `L²` Cauchy integral extends the Cauchy integral**: `C[[u]] = C[u]` for a square
integrable `u` (in particular for Lipschitz densities). -/
theorem hypersurfaceCauchyL2_boundaryL2 {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => cliffordEuclideanCoord m (u ζ)) 2 D.surfaceMeasure)
    (x : EuclideanPoint m) :
    hypersurfaceCauchyL2 D (boundaryL2 D u) x = hypersurfaceCauchy D u x := by
  show hypersurfaceCauchy D _ x = _
  unfold hypersurfaceCauchy
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [boundaryL2_ae_eq hu] with ζ hζ
  rw [hζ, LinearEquiv.symm_apply_apply]

end CauchyL2

section CauchyL2Eval

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔠" => cliffordCoordinatesEuclideanEquiv (n + 1)
local notation "𝔽" => EuclideanSpace ℝ (Finset (Fin (n + 1)))
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)

/-- The two coordinate systems: `𝔈(κ⁻¹ v) = 𝔠⁻¹ v`. -/
theorem coord_cliffordEuclideanCoord_symm (v : 𝔽) : 𝔈 ((κ).symm v) = (𝔠).symm v := by
  apply (𝔠).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, ← cliffordEuclideanCoord_apply,
    LinearEquiv.apply_symm_apply]

/-- The operator `W ↦ (a ↦ W · 𝔠⁻¹ a)` turning a Clifford coordinate vector into the operator of
left multiplication from the Euclidean coordinates. -/
def leftMulL2 : ℭ →L[ℝ] 𝔽 →L[ℝ] ℭ :=
  (ContinuousLinearMap.compL ℝ 𝔽 ℭ ℭ).flip ((𝔠).symm : 𝔽 →L[ℝ] ℭ) ∘L 𝕄

/-- `leftMulL2 W v = W · 𝔠⁻¹ v`; true by `rfl`. -/
theorem leftMulL2_apply (W : ℭ) (v : 𝔽) : leftMulL2 (n := n) W v = 𝕄 W ((𝔠).symm v) := rfl

/-- The Cauchy kernel as an operator from the Euclidean coordinates:
`v ↦ E(ζ − x) ν(ζ) v`. -/
def cauchyKernelOp (x : EuclideanPoint (n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    𝔽 →L[ℝ] ℭ :=
  leftMulL2 (hypersurfaceCauchyKernel D x ζ)

/-- The `L²` Cauchy integral in coordinates, through its operator kernel. -/
theorem coord_hypersurfaceCauchyL2 (f : HypersurfaceL2 D) (x : EuclideanPoint (n + 1)) :
    cliffordCoordinates (hypersurfaceCauchyL2 D f) x =
      ∫ ζ, cauchyKernelOp D x ζ (f ζ) ∂D.surfaceMeasure := by
  show cliffordCoordinates (hypersurfaceCauchy D (fun ζ => (κ).symm (f ζ))) x = _
  rw [cliffordCoordinates_hypersurfaceCauchy_eq]
  simp only [cauchyKernelOp, leftMulL2_apply, coord_cliffordEuclideanCoord_symm]

/-- The operator kernel is measurable. -/
theorem aestronglyMeasurable_cauchyKernelOp (x : EuclideanPoint (n + 1)) :
    AEStronglyMeasurable (cauchyKernelOp D x) D.surfaceMeasure :=
  (leftMulL2 (n := n)).continuous.comp_aestronglyMeasurable
    (aestronglyMeasurable_hypersurfaceCauchyKernel D x _)

/-- The kernel `ζ ↦ E(ζ − x) ν(ζ)` is continuous on `∂Ω` for `x ∉ ∂Ω`. -/
theorem continuousOn_hypersurfaceCauchyKernel_right {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) :
    ContinuousOn (hypersurfaceCauchyKernel D x) D.boundary :=
  (continuousOn_hypersurfaceCauchyKernel D).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hζ => ⟨hx, hζ⟩)
    (f := fun ζ : EuclideanSpace ℝ (Fin (n + 1)) => (x, ζ))

/-- The operator kernel is bounded on `∂Ω` for `x ∉ ∂Ω`. -/
theorem exists_norm_cauchyKernelOp_le {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    ∃ M, ∀ᵐ ζ ∂D.surfaceMeasure, ‖cauchyKernelOp D x ζ‖ ≤ M := by
  obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn
    ((leftMulL2 (n := n)).continuous.comp_continuousOn
      (continuousOn_hypersurfaceCauchyKernel_right D hx))
  exact ⟨M, D.ae_mem_boundary.mono fun ζ hζ => hM ζ hζ⟩

/-- **Evaluation of the `L²` Cauchy integral at a point off `∂Ω`**, in coordinates, as a
continuous linear functional of the density: `‖C[f](x)‖ ≤ C_x ‖f‖`. -/
def hypersurfaceCauchyEvalL2 {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    HypersurfaceL2 D →L[ℝ] ℭ :=
  integralCLM (cauchyKernelOp D x) (aestronglyMeasurable_cauchyKernelOp D x)
    (exists_norm_cauchyKernelOp_le D hx).choose (exists_norm_cauchyKernelOp_le D hx).choose_spec

/-- The evaluation functional is the Cauchy integral in coordinates. -/
theorem hypersurfaceCauchyEvalL2_apply {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D)
    (f : HypersurfaceL2 D) :
    hypersurfaceCauchyEvalL2 D hx f = cliffordCoordinates (hypersurfaceCauchyL2 D f) x :=
  (coord_hypersurfaceCauchyL2 D f x).symm

/-- **`‖C[f](x)‖ ≤ C_x ‖f‖`** for `x ∉ ∂Ω`, in coordinates. -/
theorem exists_norm_coord_hypersurfaceCauchyL2_le {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) : ∃ C, ∀ f : HypersurfaceL2 D,
      ‖cliffordCoordinates (hypersurfaceCauchyL2 D f) x‖ ≤ C * ‖f‖ :=
  ⟨‖hypersurfaceCauchyEvalL2 D hx‖, fun f => by
    rw [← hypersurfaceCauchyEvalL2_apply]; exact ContinuousLinearMap.le_opNorm _ _⟩

/-- `C[f − g] = C[f] − C[g]` off the boundary. -/
theorem hypersurfaceCauchyL2_sub {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D)
    (f g : HypersurfaceL2 D) :
    hypersurfaceCauchyL2 D (f - g) x = hypersurfaceCauchyL2 D f x - hypersurfaceCauchyL2 D g x := by
  apply (𝔈).injective
  have h := map_sub (hypersurfaceCauchyEvalL2 D hx) f g
  simp only [hypersurfaceCauchyEvalL2_apply, cliffordCoordinates_apply] at h
  rw [map_sub]
  exact h

/-- `C[f + g] = C[f] + C[g]` off the boundary. -/
theorem hypersurfaceCauchyL2_add {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D)
    (f g : HypersurfaceL2 D) :
    hypersurfaceCauchyL2 D (f + g) x = hypersurfaceCauchyL2 D f x + hypersurfaceCauchyL2 D g x := by
  apply (𝔈).injective
  have h := map_add (hypersurfaceCauchyEvalL2 D hx) f g
  simp only [hypersurfaceCauchyEvalL2_apply, cliffordCoordinates_apply] at h
  rw [map_add]
  exact h

/-- `C[c f] = c C[f]` off the boundary. -/
theorem hypersurfaceCauchyL2_smul {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D)
    (c : ℝ) (f : HypersurfaceL2 D) :
    hypersurfaceCauchyL2 D (c • f) x = c • hypersurfaceCauchyL2 D f x := by
  apply (𝔈).injective
  have h := map_smul (hypersurfaceCauchyEvalL2 D hx) c f
  simp only [hypersurfaceCauchyEvalL2_apply, cliffordCoordinates_apply] at h
  rw [map_smul]
  exact h

/-- `C[−f] = −C[f]` off the boundary. -/
theorem hypersurfaceCauchyL2_neg {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D)
    (f : HypersurfaceL2 D) : hypersurfaceCauchyL2 D (-f) x = -hypersurfaceCauchyL2 D f x := by
  rw [← neg_one_smul ℝ f, hypersurfaceCauchyL2_smul D hx, neg_one_smul]

/-- The coordinates of an `L²` density are integrable. -/
theorem integrable_coord_symm (f : HypersurfaceL2 D) :
    Integrable (fun ζ => 𝔈 ((κ).symm (f ζ))) D.surfaceMeasure := by
  simp only [coord_cliffordEuclideanCoord_symm]
  exact ((𝔠).symm : 𝔽 →L[ℝ] ℭ).integrable_comp ((Lp.memLp f).integrable one_le_two)

/-- **The Cauchy integral of an `L²` density is monogenic off the boundary.** -/
theorem smoothMonogenicOnNhd_hypersurfaceCauchyL2 (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    SmoothMonogenicOnNhd (hypersurfaceCauchyL2 D f) (domainBoundary D)ᶜ :=
  smoothMonogenicOnNhd_hypersurfaceCauchy D hn (integrable_coord_symm D f)

/-- **The Cauchy integral of an `L²` density vanishes at infinity.** -/
theorem tendsto_hypersurfaceCauchyL2_cocompact (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchyL2 D f)) (cocompact _) (𝓝 0) :=
  tendsto_hypersurfaceCauchy_cocompact D hn (integrable_coord_symm D f)

variable {D}

/-- `C[g](x) = 0` for `x ∉ ∂Ω` and `g` in the closure of the boundary values of a subspace `W` of
smooth functions whose Cauchy integrals vanish at `x` (`g ↦ C[g](x)` is continuous). -/
theorem hypersurfaceCauchyL2_eq_zero_of_mem_topologicalClosure
    {W : Submodule ℝ (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))}
    {hW : ∀ g ∈ W, CliffordSmooth g} {x : EuclideanPoint (n + 1)} (hxb : x ∉ domainBoundary D)
    (h0 : ∀ G : W, hypersurfaceCauchy D (fun ζ => G.1 (𝔢 ζ)) x = 0) {g : HypersurfaceL2 D}
    (hg : g ∈ (LinearMap.range (boundaryTraceL2 D W hW)).topologicalClosure) :
    hypersurfaceCauchyL2 D g x = 0 := by
  have hle : (LinearMap.range (boundaryTraceL2 D W hW)).topologicalClosure ≤
      LinearMap.ker (hypersurfaceCauchyEvalL2 D hxb : HypersurfaceL2 D →ₗ[ℝ] ℭ) := by
    refine Submodule.topologicalClosure_minimal _ ?_ (ContinuousLinearMap.isClosed_ker _)
    rintro _ ⟨G, rfl⟩
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hypersurfaceCauchyEvalL2_apply]
    show cliffordCoordinates (hypersurfaceCauchyL2 D (boundaryL2 D fun ζ => G.1 (𝔢 ζ))) x = 0
    rw [cliffordCoordinates_apply, hypersurfaceCauchyL2_boundaryL2
      (memLp_boundary_of_cliffordSmooth (hW _ G.2)), h0 G, map_zero]
  have h := hle hg
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hypersurfaceCauchyEvalL2_apply,
    cliffordCoordinates_apply] at h
  exact (𝔈).injective (h.trans (map_zero _).symm)

/-- **Cauchy's theorem in `H₂⁺(∂Ω)`**: `C[g] = 0` in `Ω⁻` for `g ∈ H₂⁺(∂Ω)` (true on the boundary
values of `M∞(Ω⁺)`, and `g ↦ C[g](x)` is continuous). -/
theorem hypersurfaceCauchyL2_eq_zero_of_mem_hardyPlusBoundary {g : HypersurfaceL2 D}
    (hg : g ∈ hardyPlusBoundary D) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    hypersurfaceCauchyL2 D g x = 0 :=
  hypersurfaceCauchyL2_eq_zero_of_mem_topologicalClosure (W := monogenicInner D)
    (notMem_domainBoundary_of_mem_domainOuter D hx) (fun G =>
      hypersurfaceCauchy_of_mem_domainOuter D hx isOpen_univ (subset_univ _)
        (ContDiff.of_le G.2.1 (by exact_mod_cast le_top)).contDiffOn G.2.2) hg

/-- **Cauchy's theorem in `H₂⁻(∂Ω)`**: `C[g] = 0` in `Ω⁺` for `g ∈ H₂⁻(∂Ω)`. -/
theorem hypersurfaceCauchyL2_eq_zero_of_mem_hardyMinusBoundary {g : HypersurfaceL2 D}
    (hg : g ∈ hardyMinusBoundary D) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    hypersurfaceCauchyL2 D g x = 0 :=
  hypersurfaceCauchyL2_eq_zero_of_mem_topologicalClosure (W := monogenicOuter D)
    (notMem_domainBoundary_of_mem_domainInner D hx) (fun G =>
      hypersurfaceCauchy_of_mem_domainInner_of_tendsto D hx isOpen_univ (subset_univ _)
        (ContDiff.of_le G.2.1 (by exact_mod_cast le_top)).contDiffOn G.2.2.1 G.2.2.2) hg

/-- **In `Ω⁺` only the `H₂⁺` part counts**: `C[f] = C[C⁺ f]` in `Ω⁺`, since
`f = C⁺ f − C⁻ f` and `C[C⁻ f] = 0` there. -/
theorem hypersurfaceCauchyL2_eq_cauchyPlus (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    hypersurfaceCauchyL2 D f x =
      hypersurfaceCauchyL2 D ((hypersurfaceHilbertData D hn).cauchyPlus f) x := by
  have hxb := notMem_domainBoundary_of_mem_domainInner D hx
  have h0 := hypersurfaceCauchyL2_eq_zero_of_mem_hardyMinusBoundary
    (cauchyMinus_mem_hardyMinusBoundary hn f) hx
  conv_lhs => rw [← (hypersurfaceHilbertData D hn).cauchyPlus_sub_cauchyMinus f]
  rw [hypersurfaceCauchyL2_sub D hxb, h0, sub_zero]

/-- **In `Ω⁻` only the `H₂⁻` part counts**: `C[f] = −C[C⁻ f]` in `Ω⁻`. -/
theorem hypersurfaceCauchyL2_eq_neg_cauchyMinus (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    hypersurfaceCauchyL2 D f x =
      -hypersurfaceCauchyL2 D ((hypersurfaceHilbertData D hn).cauchyMinus f) x := by
  have hxb := notMem_domainBoundary_of_mem_domainOuter D hx
  have h0 := hypersurfaceCauchyL2_eq_zero_of_mem_hardyPlusBoundary
    (cauchyPlus_mem_hardyPlusBoundary hn f) hx
  conv_lhs => rw [← (hypersurfaceHilbertData D hn).cauchyPlus_sub_cauchyMinus f]
  rw [hypersurfaceCauchyL2_sub D hxb, h0, zero_sub]

end CauchyL2Eval

/-! ## Convergence tools in `L²(∂Ω)` -/

section Tools

/-- **Strong convergence on a closure, with a limit operator**: maps `T_i` with
`T_i(a − b) = T_i a − T_i b` and `‖T_i a‖ ≤ A ‖a‖` (eventually), converging to `S a` for `a ∈ s`
with `S` continuous linear, converge to `S a` on `closure s`. -/
theorem tendsto_clm_of_mem_closure {X Y ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {T : ι → X → Y} {A : ℝ}
    {S : X →L[ℝ] Y} {s : Set X} (hsub : ∀ᶠ i in l, ∀ a b, T i (a - b) = T i a - T i b)
    (hb : ∀ᶠ i in l, ∀ a, ‖T i a‖ ≤ A * ‖a‖) (hs : ∀ a ∈ s, Tendsto (fun i => T i a) l (𝓝 (S a)))
    {a : X} (ha : a ∈ closure s) : Tendsto (fun i => T i a) l (𝓝 (S a)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : 0 < ε / (2 * (|A| + ‖S‖ + 1)) := by positivity
  obtain ⟨b, hbs, hab⟩ := Metric.mem_closure_iff.1 ha _ hc
  filter_upwards [hsub, hb, Metric.tendsto_nhds.1 (hs b hbs) (ε / 2) (half_pos hε)] with
    i h1 h2 h3
  rw [dist_eq_norm] at hab h3 ⊢
  have hT : ‖T i a - T i b‖ ≤ |A| * ‖a - b‖ := by
    rw [← h1]; exact (h2 _).trans (by gcongr; exact le_abs_self A)
  have hS : ‖S b - S a‖ ≤ ‖S‖ * ‖a - b‖ := by
    rw [← map_sub, ← norm_neg, ← map_neg, neg_sub]; exact S.le_opNorm _
  have hab' : (|A| + ‖S‖ + 1) * ‖a - b‖ < ε / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hab
    nlinarith [abs_nonneg A, norm_nonneg S]
  calc ‖T i a - S a‖ = ‖(T i a - T i b) + (T i b - S b) + (S b - S a)‖ := by congr 1; abel
    _ ≤ ‖T i a - T i b‖ + ‖T i b - S b‖ + ‖S b - S a‖ := norm_add₃_le
    _ ≤ |A| * ‖a - b‖ + ‖T i b - S b‖ + ‖S‖ * ‖a - b‖ := by gcongr
    _ < ε := by nlinarith [norm_nonneg (a - b), norm_nonneg S]

variable {m : ℕ} {D : SmoothDomain m}

local notation "κ'" => cliffordEuclideanCoord m

/-- `‖[u]‖² = ∫ ‖u‖² dσ` for square-integrable `u`. -/
theorem norm_boundaryL2_sq {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => κ' (u ζ)) 2 D.surfaceMeasure) :
    ‖boundaryL2 D u‖ ^ 2 = ∫ ζ, ‖κ' (u ζ)‖ ^ 2 ∂D.surfaceMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [boundaryL2_ae_eq hu] with ζ hζ
  rw [hζ, real_inner_self_eq_norm_sq]

/-- **Dominated convergence in `L²(∂Ω)`**: square-integrable densities, uniformly bounded on
`∂Ω` and converging pointwise on `∂Ω`, converge in `L²(∂Ω)`. -/
theorem tendsto_boundaryL2_of_tendsto {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    {u₀ : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m} {M : ℝ}
    (hu : ∀ᶠ i in l, MemLp (fun ζ => κ' (u i ζ)) 2 D.surfaceMeasure)
    (hu₀ : MemLp (fun ζ => κ' (u₀ ζ)) 2 D.surfaceMeasure)
    (hb : ∀ᶠ i in l, ∀ ζ ∈ D.boundary, ‖κ' (u i ζ)‖ ≤ M)
    (hb₀ : ∀ ζ ∈ D.boundary, ‖κ' (u₀ ζ)‖ ≤ M)
    (hlim : ∀ ζ ∈ D.boundary, Tendsto (fun i => κ' (u i ζ)) l (𝓝 (κ' (u₀ ζ)))) :
    Tendsto (fun i => boundaryL2 D (u i)) l (𝓝 (boundaryL2 D u₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hint : Tendsto (fun i => ∫ ζ, ‖κ' (u i ζ - u₀ ζ)‖ ^ 2 ∂D.surfaceMeasure) l (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ζ, (0 : ℝ) ∂D.surfaceMeasure := by simp
    rw [h0]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (2 * M) ^ 2) ?_ ?_ ?_ ?_
    · filter_upwards [hu] with i hi
      exact ((hi.sub hu₀).aestronglyMeasurable.norm.pow 2).congr
        (Eventually.of_forall fun ζ => by simp [map_sub])
    · filter_upwards [hb] with i hi
      filter_upwards [D.ae_mem_boundary] with ζ hζ
      rw [norm_pow, norm_norm, map_sub]
      have h1 := hi ζ hζ
      have h2 := hb₀ ζ hζ
      have h3 : ‖κ' (u i ζ) - κ' (u₀ ζ)‖ ≤ 2 * M :=
        (norm_sub_le _ _).trans (by linarith)
      exact pow_le_pow_left₀ (norm_nonneg _) h3 2
    · exact integrable_const _
    · filter_upwards [D.ae_mem_boundary] with ζ hζ
      have h := (((hlim ζ hζ).sub
        (tendsto_const_nhds : Tendsto (fun _ : ι => κ' (u₀ ζ)) l _)).norm).pow 2
      simpa [map_sub] using h
  have heq : ∀ᶠ i in l, ‖boundaryL2 D (u i) - boundaryL2 D u₀‖ =
      Real.sqrt (∫ ζ, ‖κ' (u i ζ - u₀ ζ)‖ ^ 2 ∂D.surfaceMeasure) := by
    filter_upwards [hu] with i hi
    have hd : MemLp (fun ζ => κ' (u i ζ - u₀ ζ)) 2 D.surfaceMeasure :=
      (hi.sub hu₀).ae_eq (Eventually.of_forall fun ζ => by simp [map_sub])
    rw [← boundaryL2_sub hi hu₀, ← norm_boundaryL2_sq hd,
      Real.sqrt_sq (norm_nonneg _)]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have := (Real.continuous_sqrt.tendsto 0).comp hint
  rw [Real.sqrt_zero] at this
  exact this

end Tools

/-! ## The jump of the Cauchy integral across parallel surfaces -/

section Jump

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔠" => cliffordCoordinatesEuclideanEquiv (n + 1)
local notation "𝔽" => EuclideanSpace ℝ (Finset (Fin (n + 1)))
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The Poisson-type majorant is Schur-integrable uniformly**:
`∫_{∂Ω} t max(t, ‖ξ − ζ‖)^{−m} dσ(ζ) ≤ A` for all `t > 0` and `ξ`, by upper Ahlfors regularity
on `ball ξ t` and the dyadic bound off it. -/
theorem exists_lintegral_mul_max_rpow_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → ∀ ξ : 𝔼,
    ∫⁻ ζ, ENNReal.ofReal (t * (max t ‖ξ - ζ‖) ^ (-((n + 1 : ℕ) : ℝ))) ∂D.surfaceMeasure ≤
      ENNReal.ofReal A := by
  obtain ⟨C, hC, hball⟩ := D.exists_surfaceMeasure_ball_le_rpow (Nat.succ_pos n)
  set p : ℝ := ((n + 1 : ℕ) : ℝ)
  set d : ℝ := p - 1
  have hd : 0 ≤ d := by
    simp only [d, p]; push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hdp : d < p := by simp only [d]; linarith
  have hdp' : d - p = -1 := by ring
  set K := C * 2 ^ d / (1 - 2 ^ (d - p))
  have hK : 0 ≤ K := by
    have : (2 : ℝ) ^ (d - p) < 1 := by
      rw [hdp']; exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have : 0 < 1 - (2 : ℝ) ^ (d - p) := by linarith
    positivity
  refine ⟨C + K, by positivity, fun t ht ξ => ?_⟩
  have hball' : ∀ s, 0 < s → D.surfaceMeasure (ball ξ s) ≤ ENNReal.ofReal (C * s ^ d) :=
    fun s hs => hball ξ s hs
  rw [← lintegral_add_compl _ (measurableSet_ball (x := ξ) (ε := t))]
  have h1 : ∫⁻ ζ in ball ξ t, ENNReal.ofReal (t * (max t ‖ξ - ζ‖) ^ (-p)) ∂D.surfaceMeasure ≤
      ENNReal.ofReal C := by
    calc ∫⁻ ζ in ball ξ t, ENNReal.ofReal (t * (max t ‖ξ - ζ‖) ^ (-p)) ∂D.surfaceMeasure
        ≤ ∫⁻ ζ in ball ξ t, ENNReal.ofReal (t * t ^ (-p)) ∂D.surfaceMeasure := by
          refine setLIntegral_mono' measurableSet_ball fun ζ _ => ENNReal.ofReal_le_ofReal ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos ht (le_max_left _ _) (by linarith)) ht.le
      _ = ENNReal.ofReal (t * t ^ (-p)) * D.surfaceMeasure (ball ξ t) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (t * t ^ (-p)) * ENNReal.ofReal (C * t ^ d) := by
          gcongr; exact hball' t ht
      _ = ENNReal.ofReal C := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have : t * t ^ (-p) * (C * t ^ d) = C * (t ^ (1 : ℝ) * t ^ (-p) * t ^ d) := by
            rw [Real.rpow_one]; ring
          rw [this, ← Real.rpow_add ht, ← Real.rpow_add ht]
          have : (1 : ℝ) + -p + d = 0 := by simp only [d]; ring
          rw [this, Real.rpow_zero, mul_one]
  have h2 : ∫⁻ ζ in (ball ξ t)ᶜ, ENNReal.ofReal (t * (max t ‖ξ - ζ‖) ^ (-p))
      ∂D.surfaceMeasure ≤ ENNReal.ofReal K := by
    calc ∫⁻ ζ in (ball ξ t)ᶜ, ENNReal.ofReal (t * (max t ‖ξ - ζ‖) ^ (-p)) ∂D.surfaceMeasure
        ≤ ∫⁻ ζ in (ball ξ t)ᶜ, ENNReal.ofReal t * ENNReal.ofReal (dist ζ ξ ^ (-p))
          ∂D.surfaceMeasure := by
          refine setLIntegral_mono' measurableSet_ball.compl fun ζ hζ => ?_
          have hζ' : t ≤ ‖ξ - ζ‖ := by
            rw [mem_compl_iff, mem_ball, not_lt, dist_eq_norm, norm_sub_rev] at hζ; exact hζ
          rw [← ENNReal.ofReal_mul ht.le, max_eq_right hζ', dist_eq_norm, norm_sub_rev]
      _ = ENNReal.ofReal t * ∫⁻ ζ in (ball ξ t)ᶜ, ENNReal.ofReal (dist ζ ξ ^ (-p))
          ∂D.surfaceMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal t * ENNReal.ofReal (K * t ^ (d - p)) := by
          gcongr; exact lintegral_compl_ball_rpow_neg_le hC.le hd hball' hdp ht
      _ = ENNReal.ofReal K := by
          rw [← ENNReal.ofReal_mul ht.le, hdp', Real.rpow_neg_one]
          congr 1
          field_simp
  calc _ ≤ ENNReal.ofReal C + ENNReal.ofReal K := add_le_add h1 h2
    _ = ENNReal.ofReal (C + K) := (ENNReal.ofReal_add hC.le hK).symm

/-- **Schur bounds for kernels with the Poisson-type majorant**: a kernel with
`‖k(ξ, ζ)‖ ≤ C t max(t, ‖ξ − ζ‖)^{−m}` satisfies the Schur bounds with `C A`, `A` independent
of `t`. -/
theorem schur_bounds_of_le_mul_max_rpow {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {A : ℝ}
    (hA : ∀ t : ℝ, 0 < t → ∀ ξ : 𝔼,
      ∫⁻ ζ, ENNReal.ofReal (t * (max t ‖ξ - ζ‖) ^ (-((n + 1 : ℕ) : ℝ))) ∂D.surfaceMeasure ≤
        ENNReal.ofReal A) {C t : ℝ} (hC : 0 ≤ C) (ht : 0 < t) {k : 𝔼 → 𝔼 → V →L[ℝ] W}
    (hk : ∀ ξ ζ, ‖k ξ ζ‖ ≤ C * (t * (max t ‖ξ - ζ‖) ^ (-((n + 1 : ℕ) : ℝ)))) :
    (∀ ξ, ∫⁻ ζ, ‖k ξ ζ‖ₑ ∂D.surfaceMeasure ≤ ((C * A).toNNReal : ℝ≥0∞)) ∧
      ∀ ζ, ∫⁻ ξ, ‖k ξ ζ‖ₑ ∂D.surfaceMeasure ≤ ((C * A).toNNReal : ℝ≥0∞) := by
  have key : ∀ ξ : 𝔼, ∀ g : 𝔼 → ℝ≥0∞, (∀ ζ, g ζ ≤ ENNReal.ofReal C *
      ENNReal.ofReal (t * (max t ‖ξ - ζ‖) ^ (-((n + 1 : ℕ) : ℝ)))) →
      ∫⁻ ζ, g ζ ∂D.surfaceMeasure ≤ ((C * A).toNNReal : ℝ≥0∞) := by
    intro ξ g hg
    calc ∫⁻ ζ, g ζ ∂D.surfaceMeasure ≤ ∫⁻ ζ, ENNReal.ofReal C *
          ENNReal.ofReal (t * (max t ‖ξ - ζ‖) ^ (-((n + 1 : ℕ) : ℝ))) ∂D.surfaceMeasure :=
          lintegral_mono hg
      _ = ENNReal.ofReal C * ∫⁻ ζ, ENNReal.ofReal (t * (max t ‖ξ - ζ‖) ^
          (-((n + 1 : ℕ) : ℝ))) ∂D.surfaceMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal A := by gcongr; exact hA t ht ξ
      _ = ((C * A).toNNReal : ℝ≥0∞) := by rw [← ENNReal.ofReal_mul hC]; rfl
  refine ⟨fun ξ => key ξ _ fun ζ => ?_, fun ζ => key ζ _ fun ξ => ?_⟩
  · rw [← ofReal_norm, ← ENNReal.ofReal_mul hC]
    exact ENNReal.ofReal_le_ofReal (hk ξ ζ)
  · rw [← ofReal_norm, ← ENNReal.ofReal_mul hC, norm_sub_rev ζ ξ]
    exact ENNReal.ofReal_le_ofReal (hk ξ ζ)

/-- `a^{1−p} = a · a^{−p}` for `a > 0`. -/
theorem rpow_one_sub_eq_mul {a : ℝ} (ha : 0 < a) (p : ℝ) : a ^ (1 - p) = a * a ^ (-p) := by
  rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]

/-- **The jump kernel is of Poisson type**: for `0 < t ≤ t₀` and `ξ, ζ ∈ ∂Ω`,
`‖E(ζ − ξ + tν)ν(ζ) − E(ζ − ξ − tν)ν(ζ)‖ ≤ C t max(t, ‖ξ − ζ‖)^{−m}`, from the non-tangential
separation of `ξ ∓ tν(ξ)` from `∂Ω` and the Calderón estimates of the Cauchy kernel. -/
theorem exists_norm_hypersurfaceCauchyKernel_jump_le : ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 ≤ C ∧
    ∀ t, 0 < t → t ≤ t₀ → ∀ ξ ∈ D.boundary, ∀ ζ ∈ D.boundary,
      ‖hypersurfaceCauchyKernel D (𝔢 (ξ - t • D.normal ξ)) ζ -
        hypersurfaceCauchyKernel D (𝔢 (ξ + t • D.normal ξ)) ζ‖ ≤
        C * (t * (max t ‖ξ - ζ‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
  have hK := isBoundaryKernel_hypersurfaceCauchyKernel D
  obtain ⟨t₀, ht₀, c, hc, hsep⟩ := D.exists_normal_offset_separation
  set p : ℝ := ((n + 1 : ℕ) : ℝ)
  have hp : 1 ≤ p := by simp [p]
  set c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  set A := cauchyKernelConst n
  have hA : 0 ≤ A := cauchyKernelConst_nonneg n
  have hcp : 0 < c' ^ (-p) := Real.rpow_pos_of_pos hc' _
  refine ⟨t₀, 8 * A * c' ^ (-p), ht₀, by positivity, fun t ht htt ξ hξ ζ hζ => ?_⟩
  set r := max t ‖ξ - ζ‖
  have hr : 0 < r := lt_of_lt_of_le ht (le_max_left _ _)
  set x := ξ - t • D.normal ξ
  set y := ξ + t • D.normal ξ
  have hν := D.norm_normal_of_mem_boundary hξ
  have hx : c' * r ≤ ‖ζ - x‖ := by
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans (hsep ξ hξ ζ hζ t ht htt).1
  have hy : c' * r ≤ ‖ζ - y‖ := by
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans (hsep ξ hξ ζ hζ t ht htt).2
  have hcr : 0 < c' * r := mul_pos hc' hr
  have hxy : ‖x - y‖ = 2 * t := by
    have : x - y = -((2 * t) • D.normal ξ) := by simp only [x, y]; module
    rw [this, norm_neg, norm_smul, hν, mul_one, Real.norm_of_nonneg (by positivity)]
  have hpow : (c' * r) ^ (-p) = c' ^ (-p) * r ^ (-p) := Real.mul_rpow hc'.le hr.le
  have hrp : 0 < r ^ (-p) := Real.rpow_pos_of_pos hr _
  by_cases hcase : 4 * t ≤ c' * r
  · have h2 : 2 * ‖x - y‖ ≤ ‖ζ - y‖ := by rw [hxy]; linarith
    refine (hK.norm_sub_le x y ζ h2).trans ?_
    rw [hxy]
    have h3 : ‖ζ - y‖ ^ (-p) ≤ (c' * r) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hcr hy (by linarith)
    calc A * (2 * t) * ‖ζ - y‖ ^ (-p) ≤ A * (2 * t) * (c' * r) ^ (-p) := by gcongr
      _ = 2 * A * c' ^ (-p) * (t * r ^ (-p)) := by rw [hpow]; ring
      _ ≤ 8 * A * c' ^ (-p) * (t * r ^ (-p)) := by gcongr; norm_num
  · push Not at hcase
    have hζx : ζ ≠ x := fun h => by rw [h, sub_self, norm_zero] at hx; linarith
    have hζy : ζ ≠ y := fun h => by rw [h, sub_self, norm_zero] at hy; linarith
    have e1 : ‖ζ - x‖ ^ (1 - p) ≤ (c' * r) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hcr hx (by linarith)
    have e2 : ‖ζ - y‖ ^ (1 - p) ≤ (c' * r) ^ (1 - p) :=
      Real.rpow_le_rpow_of_nonpos hcr hy (by linarith)
    have e3 : (c' * r) ^ (1 - p) ≤ 4 * t * (c' ^ (-p) * r ^ (-p)) := by
      rw [rpow_one_sub_eq_mul hcr, hpow]
      gcongr
    calc ‖hypersurfaceCauchyKernel D (𝔢 x) ζ - hypersurfaceCauchyKernel D (𝔢 y) ζ‖
        ≤ ‖hypersurfaceCauchyKernel D (𝔢 x) ζ‖ + ‖hypersurfaceCauchyKernel D (𝔢 y) ζ‖ :=
          norm_sub_le _ _
      _ ≤ A * ‖ζ - x‖ ^ (1 - p) + A * ‖ζ - y‖ ^ (1 - p) :=
          add_le_add (hK.norm_le x ζ hζx) (hK.norm_le y ζ hζy)
      _ ≤ A * (4 * t * (c' ^ (-p) * r ^ (-p))) + A * (4 * t * (c' ^ (-p) * r ^ (-p))) := by
          gcongr
          · exact e1.trans e3
          · exact e2.trans e3
      _ = 8 * A * c' ^ (-p) * (t * r ^ (-p)) := by ring

/-- The operator `W ↦ 𝔠 ∘ (W · 𝔠⁻¹)` on the Euclidean coordinates. -/
def leftMulE2 : ℭ →L[ℝ] 𝔽 →L[ℝ] 𝔽 :=
  ContinuousLinearMap.compL ℝ 𝔽 ℭ 𝔽 ((𝔠 : ℭ ≃L[ℝ] 𝔽) : ℭ →L[ℝ] 𝔽) ∘L leftMulL2 (n := n)

/-- `leftMulE2 W v = 𝔠(W · 𝔠⁻¹ v)`; true by `rfl`. -/
theorem leftMulE2_apply (W : ℭ) (v : 𝔽) : leftMulE2 (n := n) W v = 𝔠 (𝕄 W ((𝔠).symm v)) := rfl

/-- **The jump kernel** `(ξ, ζ) ↦ E(ζ − ξ + tν(ξ)) ν(ζ) − E(ζ − ξ − tν(ξ)) ν(ζ)` on `∂Ω × ∂Ω`
(`0` elsewhere), as an operator on the Euclidean coordinates. -/
def cauchyJumpKernel (t : ℝ) (ξ ζ : 𝔼) : 𝔽 →L[ℝ] 𝔽 :=
  (D.boundary ×ˢ D.boundary).indicator (fun q => leftMulE2 (n := n)
    (hypersurfaceCauchyKernel D (𝔢 (q.1 - t • D.normal q.1)) q.2 -
      hypersurfaceCauchyKernel D (𝔢 (q.1 + t • D.normal q.1)) q.2)) (ξ, ζ)

/-- The jump kernel is measurable. -/
theorem measurable_cauchyJumpKernel (t : ℝ) :
    Measurable (Function.uncurry (cauchyJumpKernel D t)) := by
  have hν : Measurable D.normal :=
    (D.continuous_gradient.measurable.norm.inv).smul D.continuous_gradient.measurable
  have hK := measurable_hypersurfaceCauchyKernel D
  have hm1 : Measurable fun q : 𝔼 × 𝔼 => (q.1 - t • D.normal q.1, q.2) :=
    (measurable_fst.sub ((hν.comp measurable_fst).const_smul t)).prodMk measurable_snd
  have hm2 : Measurable fun q : 𝔼 × 𝔼 => (q.1 + t • D.normal q.1, q.2) :=
    (measurable_fst.add ((hν.comp measurable_fst).const_smul t)).prodMk measurable_snd
  have h1 : Measurable fun q : 𝔼 × 𝔼 =>
      hypersurfaceCauchyKernel D (𝔢 (q.1 - t • D.normal q.1)) q.2 := by
    have h := hK.comp hm1
    exact h
  have h2 : Measurable fun q : 𝔼 × 𝔼 =>
      hypersurfaceCauchyKernel D (𝔢 (q.1 + t • D.normal q.1)) q.2 := by
    have h := hK.comp hm2
    exact h
  have hS : MeasurableSet (D.boundary ×ˢ D.boundary) :=
    D.isClosed_boundary.measurableSet.prod D.isClosed_boundary.measurableSet
  have h3 : Measurable fun q : 𝔼 × 𝔼 => leftMulE2 (n := n)
      (hypersurfaceCauchyKernel D (𝔢 (q.1 - t • D.normal q.1)) q.2 -
        hypersurfaceCauchyKernel D (𝔢 (q.1 + t • D.normal q.1)) q.2) :=
    (leftMulE2 (n := n)).continuous.measurable.comp (h1.sub h2)
  have heq : Function.uncurry (cauchyJumpKernel D t) = (D.boundary ×ˢ D.boundary).indicator
      (fun q : 𝔼 × 𝔼 => leftMulE2 (n := n)
        (hypersurfaceCauchyKernel D (𝔢 (q.1 - t • D.normal q.1)) q.2 -
          hypersurfaceCauchyKernel D (𝔢 (q.1 + t • D.normal q.1)) q.2)) := by
    funext ⟨ξ, ζ⟩
    rfl
  rw [heq]
  exact h3.indicator hS

/-- **The Schur bounds of the jump kernels**, uniformly in `0 < t ≤ t₀`. -/
theorem exists_schur_bounds_cauchyJumpKernel : ∃ (t₀ : ℝ) (A : ℝ≥0), 0 < t₀ ∧
    ∀ t, 0 < t → t ≤ t₀ →
      (∀ ξ, ∫⁻ ζ, ‖cauchyJumpKernel D t ξ ζ‖ₑ ∂D.surfaceMeasure ≤ A) ∧
        ∀ ζ, ∫⁻ ξ, ‖cauchyJumpKernel D t ξ ζ‖ₑ ∂D.surfaceMeasure ≤ A := by
  obtain ⟨t₀, C, ht₀, hC, hjump⟩ := exists_norm_hypersurfaceCauchyKernel_jump_le D
  obtain ⟨A, hA0, hA⟩ := exists_lintegral_mul_max_rpow_le D
  refine ⟨t₀, (‖leftMulE2 (n := n)‖ * C * A).toNNReal, ht₀, fun t ht htt => ?_⟩
  refine schur_bounds_of_le_mul_max_rpow D hA (by positivity) ht fun ξ ζ => ?_
  by_cases hq : (ξ, ζ) ∈ D.boundary ×ˢ D.boundary
  · rw [cauchyJumpKernel, indicator_of_mem hq, mul_assoc]
    exact ((leftMulE2 (n := n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hjump t ht htt ξ hq.1 ζ hq.2) (norm_nonneg _))
  · rw [cauchyJumpKernel, indicator_of_notMem hq, norm_zero]
    have : 0 ≤ t * (max t ‖ξ - ζ‖) ^ (-((n + 1 : ℕ) : ℝ)) := by positivity
    positivity

/-- **The jump of the Cauchy integral across the parallel surfaces**:
`ξ ↦ C[g](ξ − tν(ξ)) − C[g](ξ + tν(ξ))`. -/
def cauchyJump (g : HypersurfaceL2 D) (t : ℝ) (ξ : 𝔼) : EuclideanCliffordAlgebra (n + 1) :=
  hypersurfaceCauchyL2 D g (𝔢 (ξ - t • D.normal ξ)) -
    hypersurfaceCauchyL2 D g (𝔢 (ξ + t • D.normal ξ))

variable {D}

/-- For `0 < t ≤ t₀`, the points `ξ ∓ tν(ξ)` lie in `Ω^±`, in the Clifford coordinates. -/
theorem exists_offset_mem_domain : ∃ t₀, 0 < t₀ ∧ ∀ ξ ∈ D.boundary, ∀ t : ℝ, 0 < t → t ≤ t₀ →
    𝔢 (ξ - t • D.normal ξ) ∈ domainInner D ∧ 𝔢 (ξ + t • D.normal ξ) ∈ domainOuter D := by
  obtain ⟨t₀, ht₀, h⟩ := D.exists_normal_offset
  refine ⟨t₀, ht₀, fun ξ hξ t ht htt => ⟨?_, ?_⟩⟩
  · show (𝔢).symm (𝔢 _) ∈ D.inner
    rw [ContinuousLinearEquiv.symm_apply_apply]; exact (h ξ hξ t ht htt).1
  · show (𝔢).symm (𝔢 _) ∈ D.outer
    rw [ContinuousLinearEquiv.symm_apply_apply]; exact (h ξ hξ t ht htt).2

/-- **The jump as a Schur integral**: on `∂Ω`, `κ(C[g](ξ − tν) − C[g](ξ + tν)) =
∫ k_t(ξ, ζ) g(ζ) dσ(ζ)`. -/
theorem cliffordEuclideanCoord_cauchyJump {t : ℝ} {ξ : 𝔼}
    (h₁ : 𝔢 (ξ - t • D.normal ξ) ∉ domainBoundary D)
    (h₂ : 𝔢 (ξ + t • D.normal ξ) ∉ domainBoundary D) (hξ : ξ ∈ D.boundary)
    (g : HypersurfaceL2 D) :
    κ (cauchyJump D g t ξ) = schurIntegral D.surfaceMeasure (cauchyJumpKernel D t) g ξ := by
  obtain ⟨M₁, hM₁⟩ := exists_norm_cauchyKernelOp_le D h₁
  obtain ⟨M₂, hM₂⟩ := exists_norm_cauchyKernelOp_le D h₂
  have i₁ := integrable_clm_apply_of_memLp (aestronglyMeasurable_cauchyKernelOp D _) hM₁
    (Lp.memLp g)
  have i₂ := integrable_clm_apply_of_memLp (aestronglyMeasurable_cauchyKernelOp D _) hM₂
    (Lp.memLp g)
  rw [cauchyJump, cliffordEuclideanCoord_apply, map_sub, map_sub,
    ← cliffordCoordinates_apply, ← cliffordCoordinates_apply, coord_hypersurfaceCauchyL2,
    coord_hypersurfaceCauchyL2, ← (𝔠).map_sub, ← integral_sub i₁ i₂,
    ← ContinuousLinearEquiv.integral_comp_comm, schurIntegral]
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [cauchyJumpKernel, indicator_of_mem (mk_mem_prod hξ hζ)]
  simp only [leftMulE2_apply, cauchyKernelOp, leftMulL2_apply, map_sub, sub_apply]

/-- **The jumps are bounded on `L²(∂Ω)` uniformly in `0 < t ≤ t₀`**. -/
theorem exists_cauchyJump_bound : ∃ (t₀ : ℝ) (A : ℝ≥0), 0 < t₀ ∧ ∀ t, 0 < t → t ≤ t₀ →
    ∀ g : HypersurfaceL2 D,
      MemLp (fun ξ => κ (cauchyJump D g t ξ)) 2 D.surfaceMeasure ∧
      ‖boundaryL2 D (cauchyJump D g t)‖ ≤ A * ‖g‖ := by
  obtain ⟨t₁, A, ht₁, hA⟩ := exists_schur_bounds_cauchyJumpKernel D
  obtain ⟨t₂, ht₂, hoff⟩ := exists_offset_mem_domain (D := D)
  refine ⟨min t₁ t₂, A, lt_min ht₁ ht₂, fun t ht htt g => ?_⟩
  obtain ⟨h1, h2⟩ := hA t ht (htt.trans (min_le_left _ _))
  have hk := (measurable_cauchyJumpKernel D t).aestronglyMeasurable
    (μ := D.surfaceMeasure.prod D.surfaceMeasure)
  have hae : (fun ξ => κ (cauchyJump D g t ξ)) =ᵐ[D.surfaceMeasure]
      schurIntegral D.surfaceMeasure (cauchyJumpKernel D t) g := by
    filter_upwards [D.ae_mem_boundary] with ξ hξ
    have ho := hoff ξ hξ t ht (htt.trans (min_le_right _ _))
    exact cliffordEuclideanCoord_cauchyJump (notMem_domainBoundary_of_mem_domainInner D ho.1)
      (notMem_domainBoundary_of_mem_domainOuter D ho.2) hξ g
  have hm : MemLp (fun ξ => κ (cauchyJump D g t ξ)) 2 D.surfaceMeasure :=
    (memLp_schurIntegral hk h1 h2 (Lp.memLp g)).ae_eq hae.symm
  refine ⟨hm, ?_⟩
  have he := eLpNorm_schurIntegral_le hk h1 h2 (Lp.aestronglyMeasurable g)
  rw [← eLpNorm_congr_ae hae] at he
  have hb : boundaryL2 D (cauchyJump D g t) = hm.toLp _ := by
    simp only [boundaryL2, hm, ↓reduceDIte]
  rw [hb, Lp.norm_toLp, Lp.norm_def]
  have hfin : (A : ℝ≥0∞) * eLpNorm g 2 D.surfaceMeasure ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top g).ne
  calc (eLpNorm (fun ξ => κ (cauchyJump D g t ξ)) 2 D.surfaceMeasure).toReal
      ≤ ((A : ℝ≥0∞) * eLpNorm g 2 D.surfaceMeasure).toReal := ENNReal.toReal_mono hfin he
    _ = A * (eLpNorm g 2 D.surfaceMeasure).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.coe_toReal]

/-- The jump is linear in the density. -/
theorem cauchyJump_sub {t : ℝ} {ξ : 𝔼} (h₁ : 𝔢 (ξ - t • D.normal ξ) ∉ domainBoundary D)
    (h₂ : 𝔢 (ξ + t • D.normal ξ) ∉ domainBoundary D) (g₁ g₂ : HypersurfaceL2 D) :
    cauchyJump D (g₁ - g₂) t ξ = cauchyJump D g₁ t ξ - cauchyJump D g₂ t ξ := by
  rw [cauchyJump, cauchyJump, cauchyJump, hypersurfaceCauchyL2_sub D h₁,
    hypersurfaceCauchyL2_sub D h₂]
  abel

end Jump

/-! ## Normal boundary values of the Cauchy integral (Theorem 5.1 (i)) -/

section Traces

variable {m : ℕ} (D : SmoothDomain m)

/-- **The trace of `F` on the inner parallel surface** `ξ ↦ F(ξ − tν(ξ))`. -/
def innerTrace (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m :=
  F (euclideanSpaceEquiv m (ξ - t • D.normal ξ))

/-- **The trace of `F` on the outer parallel surface** `ξ ↦ F(ξ + tν(ξ))`. -/
def outerTrace (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m :=
  F (euclideanSpaceEquiv m (ξ + t • D.normal ξ))

variable {D}

/-- **Traces of a continuous function converge in `L²(∂Ω)`**: for `G` continuous and displacements
`w_t(ξ) → ξ` (continuous on `∂Ω`, `‖w_t ξ − ξ‖ ≤ 1` eventually),
`[G ∘ w_t] → [G|∂Ω]` in `L²(∂Ω)`. -/
theorem tendsto_boundaryL2_comp_of_continuous {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : Continuous (cliffordCoordinates G)) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    (hwc : ∀ᶠ i in l, ContinuousOn (w i) D.boundary)
    (hw1 : ∀ᶠ i in l, ∀ ξ ∈ D.boundary, ‖w i ξ - ξ‖ ≤ 1)
    (hw : ∀ ξ ∈ D.boundary, Tendsto (fun i => w i ξ) l (𝓝 ξ)) :
    Tendsto (fun i => boundaryL2 D (fun ξ => G (euclideanSpaceEquiv m (w i ξ)))) l
      (𝓝 (boundaryL2 D (fun ξ => G (euclideanSpaceEquiv m ξ)))) := by
  set e := euclideanSpaceEquiv m
  have hGe : Continuous fun y => cliffordEuclideanCoord m (G (e y)) := by
    have : (fun y => cliffordEuclideanCoord m (G (e y))) =
        fun y => cliffordCoordinatesEuclideanEquiv m (cliffordCoordinates G (e y)) := rfl
    rw [this]
    exact (cliffordCoordinatesEuclideanEquiv m).continuous.comp (hG.comp e.continuous)
  have hK : IsCompact (cthickening 1 D.boundary) := D.isCompact_boundary.cthickening
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hGe.continuousOn
  have hmem : ∀ᶠ i in l, ∀ ξ ∈ D.boundary, w i ξ ∈ cthickening 1 D.boundary := by
    filter_upwards [hw1] with i hi ξ hξ
    exact mem_cthickening_of_dist_le _ ξ _ _ hξ (by rw [dist_eq_norm]; exact hi ξ hξ)
  refine tendsto_boundaryL2_of_tendsto (M := M) ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hwc] with i hi
    exact memLp_of_continuousOn (((cliffordCoordinatesEuclideanEquiv m).symm.continuous.comp
      hGe).comp_continuousOn hi |>.congr fun ξ _ => by simp [cliffordEuclideanCoord_apply])
  · exact memLp_of_continuousOn (((cliffordCoordinatesEuclideanEquiv m).symm.continuous.comp
      hGe).continuousOn.congr fun ξ _ => by simp [cliffordEuclideanCoord_apply])
  · filter_upwards [hmem] with i hi ξ hξ
    exact hM _ (hi ξ hξ)
  · exact fun ξ hξ => hM _ (self_subset_cthickening _ hξ)
  · exact fun ξ hξ => (hGe.tendsto ξ).comp (hw ξ hξ)

/-- The inner and outer displacements `ξ ∓ tν(ξ)` tend to `ξ` and are continuous on `∂Ω`. -/
theorem tendsto_offset (c : ℝ) {ξ : EuclideanSpace ℝ (Fin m)} :
    Tendsto (fun t : ℝ => ξ + (c * t) • D.normal ξ) (𝓝[>] 0) (𝓝 ξ) := by
  have h : Continuous fun t : ℝ => ξ + (c * t) • D.normal ξ := by fun_prop
  have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa using this

/-- The offset maps are continuous on the boundary. -/
theorem continuousOn_offset (s : ℝ) :
    ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin m) => ξ + s • D.normal ξ) D.boundary :=
  continuousOn_id.add ((D.continuousOn_normal.mono fun ζ hζ =>
    D.gradient_ne_zero ζ hζ).const_smul s)

/-- `‖s ν(ξ)‖ ≤ |s|`. -/
theorem norm_offset_le (s : ℝ) (ξ : EuclideanSpace ℝ (Fin m)) :
    ‖(ξ + s • D.normal ξ) - ξ‖ ≤ |s| := by
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg s) (D.norm_normal_le ξ)

/-- **Inner traces of a continuous function converge** to its boundary values in `L²(∂Ω)`. -/
theorem tendsto_boundaryL2_innerTrace_of_continuous
    {G : EuclideanPoint m → EuclideanCliffordAlgebra m} (hG : Continuous (cliffordCoordinates G)) :
    Tendsto (fun t => boundaryL2 D (innerTrace D G t)) (𝓝[>] 0)
      (𝓝 (boundaryL2 D (fun ξ => G (euclideanSpaceEquiv m ξ)))) := by
  have h := tendsto_boundaryL2_comp_of_continuous (D := D) hG (l := 𝓝[>] (0 : ℝ))
    (w := fun t ξ => ξ + (-1 * t) • D.normal ξ)
    (Eventually.of_forall fun t => continuousOn_offset _)
    (by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht ξ _
      refine (norm_offset_le _ ξ).trans ?_
      rw [abs_mul, abs_neg, abs_one, one_mul, abs_of_pos ht.1]; exact ht.2)
    (fun ξ _ => tendsto_offset (-1))
  refine h.congr fun t => ?_
  congr 1
  funext ξ
  simp only [innerTrace, neg_one_mul, neg_smul, sub_eq_add_neg]

/-- **Outer traces of a continuous function converge** to its boundary values in `L²(∂Ω)`. -/
theorem tendsto_boundaryL2_outerTrace_of_continuous
    {G : EuclideanPoint m → EuclideanCliffordAlgebra m} (hG : Continuous (cliffordCoordinates G)) :
    Tendsto (fun t => boundaryL2 D (outerTrace D G t)) (𝓝[>] 0)
      (𝓝 (boundaryL2 D (fun ξ => G (euclideanSpaceEquiv m ξ)))) := by
  have h := tendsto_boundaryL2_comp_of_continuous (D := D) hG (l := 𝓝[>] (0 : ℝ))
    (w := fun t ξ => ξ + (1 * t) • D.normal ξ)
    (Eventually.of_forall fun t => continuousOn_offset _)
    (by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht ξ _
      refine (norm_offset_le _ ξ).trans ?_
      rw [one_mul, abs_of_pos ht.1]; exact ht.2)
    (fun ξ _ => tendsto_offset 1)
  refine h.congr fun t => ?_
  congr 1
  funext ξ
  simp only [outerTrace, one_mul]

end Traces

section NormalLimits

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)

/-- The jump operators `g ↦ [C[g](ξ − tν) − C[g](ξ + tν)]` are eventually additive and uniformly
bounded. -/
theorem eventually_cauchyJump_sub_and_bound : ∃ A : ℝ≥0,
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b : HypersurfaceL2 D, boundaryL2 D (cauchyJump D (a - b) t) =
      boundaryL2 D (cauchyJump D a t) - boundaryL2 D (cauchyJump D b t)) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : HypersurfaceL2 D,
      ‖boundaryL2 D (cauchyJump D a t)‖ ≤ A * ‖a‖) := by
  obtain ⟨t₀, A, ht₀, hA⟩ := exists_cauchyJump_bound (D := D)
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  refine ⟨A, ?_, ?_⟩
  · filter_upwards [Ioc_mem_nhdsGT (lt_min ht₀ ht₁)] with t ht a b
    rw [← boundaryL2_sub (hA t ht.1 (ht.2.trans (min_le_left _ _)) a).1
      (hA t ht.1 (ht.2.trans (min_le_left _ _)) b).1]
    refine boundaryL2_congr fun ξ hξ => ?_
    have ho := hoff ξ hξ t ht.1 (ht.2.trans (min_le_right _ _))
    exact cauchyJump_sub (notMem_domainBoundary_of_mem_domainInner D ho.1)
      (notMem_domainBoundary_of_mem_domainOuter D ho.2) a b
  · filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht a
    exact (hA t ht.1 ht.2 a).2

/-- The jumps converge to the identity on the closure of the boundary values of a subspace `W`
of smooth functions, once they do on those boundary values (the jumps are uniformly bounded). -/
theorem tendsto_cauchyJump_of_mem_topologicalClosure
    {W : Submodule ℝ (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))}
    {hW : ∀ g ∈ W, CliffordSmooth g}
    (h : ∀ G : W, Tendsto (fun t => boundaryL2 D (cauchyJump D (boundaryL2 D fun ζ => G.1 (𝔢 ζ)) t))
      (𝓝[>] 0) (𝓝 (boundaryL2 D fun ζ => G.1 (𝔢 ζ))))
    {g : HypersurfaceL2 D}
    (hg : g ∈ (LinearMap.range (boundaryTraceL2 D W hW)).topologicalClosure) :
    Tendsto (fun t => boundaryL2 D (cauchyJump D g t)) (𝓝[>] 0) (𝓝 g) := by
  obtain ⟨A, hsub, hb⟩ := eventually_cauchyJump_sub_and_bound (D := D)
  have hcl : g ∈ closure (LinearMap.range (boundaryTraceL2 D W hW) : Set (HypersurfaceL2 D)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hg
  refine tendsto_clm_of_mem_closure (T := fun t a => boundaryL2 D (cauchyJump D a t))
    (S := ContinuousLinearMap.id ℝ _) hsub hb ?_ hcl
  rintro _ ⟨G, rfl⟩
  exact h G

/-- **The jumps converge to the identity on `H₂⁺(∂Ω)`**: for `g ∈ H₂⁺(∂Ω)`,
`[C[g](ξ − tν) − C[g](ξ + tν)] → g`; on the boundary values of `G ∈ M∞(Ω⁺)` the jump is the
inner trace of `G` (Cauchy's formula and Cauchy's theorem). -/
theorem tendsto_cauchyJump_of_mem_hardyPlusBoundary {g : HypersurfaceL2 D}
    (hg : g ∈ hardyPlusBoundary D) :
    Tendsto (fun t => boundaryL2 D (cauchyJump D g t)) (𝓝[>] 0) (𝓝 g) := by
  refine tendsto_cauchyJump_of_mem_topologicalClosure (W := monogenicInner D) (fun G => ?_) hg
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  have hC1 : CliffordContDiffOn 1 G.1 univ :=
    (ContDiff.of_le G.2.1 (by exact_mod_cast le_top)).contDiffOn
  have hGm := memLp_boundary_of_cliffordSmooth (D := D) G.2.1
  refine (tendsto_boundaryL2_innerTrace_of_continuous (D := D) G.2.1.continuous).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
  refine boundaryL2_congr fun ξ hξ => ?_
  have ho := hoff ξ hξ t ht.1 ht.2
  show innerTrace D G.1 t ξ = cauchyJump D (boundaryL2 D fun ζ => G.1 (𝔢 ζ)) t ξ
  rw [cauchyJump, hypersurfaceCauchyL2_boundaryL2 hGm, hypersurfaceCauchyL2_boundaryL2 hGm,
    hypersurfaceCauchy_of_mem_domainInner D ho.1 isOpen_univ (subset_univ _) hC1 G.2.2,
    hypersurfaceCauchy_of_mem_domainOuter D ho.2 isOpen_univ (subset_univ _) hC1 G.2.2,
    sub_zero]
  rfl

/-- **The jumps converge to the identity on `H₂⁻(∂Ω)`**; on the boundary values of
`G ∈ M∞(Ω⁻)` the jump is the outer trace of `G`. -/
theorem tendsto_cauchyJump_of_mem_hardyMinusBoundary {g : HypersurfaceL2 D}
    (hg : g ∈ hardyMinusBoundary D) :
    Tendsto (fun t => boundaryL2 D (cauchyJump D g t)) (𝓝[>] 0) (𝓝 g) := by
  refine tendsto_cauchyJump_of_mem_topologicalClosure (W := monogenicOuter D) (fun G => ?_) hg
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  have hC1 : CliffordContDiffOn 1 G.1 univ :=
    (ContDiff.of_le G.2.1 (by exact_mod_cast le_top)).contDiffOn
  have hGm := memLp_boundary_of_cliffordSmooth (D := D) G.2.1
  refine (tendsto_boundaryL2_outerTrace_of_continuous (D := D) G.2.1.continuous).congr' ?_
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
  refine boundaryL2_congr fun ξ hξ => ?_
  have ho := hoff ξ hξ t ht.1 ht.2
  show outerTrace D G.1 t ξ = cauchyJump D (boundaryL2 D fun ζ => G.1 (𝔢 ζ)) t ξ
  rw [cauchyJump, hypersurfaceCauchyL2_boundaryL2 hGm, hypersurfaceCauchyL2_boundaryL2 hGm,
    hypersurfaceCauchy_of_mem_domainInner_of_tendsto D ho.1 isOpen_univ (subset_univ _) hC1
      G.2.2.1 G.2.2.2,
    hypersurfaceCauchy_of_mem_domainOuter_of_tendsto D ho.2 isOpen_univ (subset_univ _) hC1
      G.2.2.1 G.2.2.2, zero_sub, neg_neg]
  rfl

/-- On `∂Ω`, for small `t`, the inner trace of `C[f]` is the jump of `C[C⁺ f]`. -/
theorem eventually_innerTrace_eq_cauchyJump (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), boundaryL2 D (innerTrace D (hypersurfaceCauchyL2 D f) t) =
      boundaryL2 D (cauchyJump D ((hypersurfaceHilbertData D hn).cauchyPlus f) t) := by
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
  refine boundaryL2_congr fun ξ hξ => ?_
  have ho := hoff ξ hξ t ht.1 ht.2
  rw [innerTrace, cauchyJump, hypersurfaceCauchyL2_eq_cauchyPlus hn f ho.1,
    hypersurfaceCauchyL2_eq_zero_of_mem_hardyPlusBoundary
      (cauchyPlus_mem_hardyPlusBoundary hn f) ho.2, sub_zero]

/-- On `∂Ω`, for small `t`, the outer trace of `C[f]` is the jump of `C[C⁻ f]`. -/
theorem eventually_outerTrace_eq_cauchyJump (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), boundaryL2 D (outerTrace D (hypersurfaceCauchyL2 D f) t) =
      boundaryL2 D (cauchyJump D ((hypersurfaceHilbertData D hn).cauchyMinus f) t) := by
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
  refine boundaryL2_congr fun ξ hξ => ?_
  have ho := hoff ξ hξ t ht.1 ht.2
  rw [outerTrace, cauchyJump, hypersurfaceCauchyL2_eq_neg_cauchyMinus hn f ho.2,
    hypersurfaceCauchyL2_eq_zero_of_mem_hardyMinusBoundary
      (cauchyMinus_mem_hardyMinusBoundary hn f) ho.1, zero_sub]

/-- **Theorem 5.1 (i), interior normal boundary values**: for `f ∈ L²(∂Ω)` the traces
`ξ ↦ C[f](ξ − tν(ξ))` converge in `L²(∂Ω)` to `C⁺[f] = ½ f + ½ H[f]` as `t → 0+`. -/
theorem tendsto_boundaryL2_innerTrace_hypersurfaceCauchyL2 (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    Tendsto (fun t => boundaryL2 D (innerTrace D (hypersurfaceCauchyL2 D f) t)) (𝓝[>] 0)
      (𝓝 ((hypersurfaceHilbertData D hn).cauchyPlus f)) :=
  (tendsto_cauchyJump_of_mem_hardyPlusBoundary (cauchyPlus_mem_hardyPlusBoundary hn f)).congr'
    (by filter_upwards [eventually_innerTrace_eq_cauchyJump hn f] with t ht using ht.symm)

/-- **Theorem 5.1 (i), exterior normal boundary values**: for `f ∈ L²(∂Ω)` the traces
`ξ ↦ C[f](ξ + tν(ξ))` converge in `L²(∂Ω)` to `C⁻[f] = −½ f + ½ H[f]` as `t → 0+`. -/
theorem tendsto_boundaryL2_outerTrace_hypersurfaceCauchyL2 (hn : 2 ≤ n + 1)
    (f : HypersurfaceL2 D) :
    Tendsto (fun t => boundaryL2 D (outerTrace D (hypersurfaceCauchyL2 D f) t)) (𝓝[>] 0)
      (𝓝 ((hypersurfaceHilbertData D hn).cauchyMinus f)) :=
  (tendsto_cauchyJump_of_mem_hardyMinusBoundary
    (cauchyMinus_mem_hardyMinusBoundary hn f)).congr'
    (by filter_upwards [eventually_outerTrace_eq_cauchyJump hn f] with t ht using ht.symm)

/-- **The traces on parallel surfaces are bounded on `L²(∂Ω)` uniformly in `t`**:
`‖C[f](· ∓ tν)‖ ≤ C ‖f‖` for `0 < t ≤ t₀`. -/
theorem exists_norm_boundaryL2_trace_le (hn : 2 ≤ n + 1) : ∃ t₀ C : ℝ, 0 < t₀ ∧
    ∀ t, 0 < t → t ≤ t₀ → ∀ f : HypersurfaceL2 D,
      ‖boundaryL2 D (innerTrace D (hypersurfaceCauchyL2 D f) t)‖ ≤ C * ‖f‖ ∧
      ‖boundaryL2 D (outerTrace D (hypersurfaceCauchyL2 D f) t)‖ ≤ C * ‖f‖ := by
  obtain ⟨t₀, A, ht₀, hA⟩ := exists_cauchyJump_bound (D := D)
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  set P := (hypersurfaceHilbertData D hn).cauchyPlus
  set Q := (hypersurfaceHilbertData D hn).cauchyMinus
  refine ⟨min t₀ t₁, A * max ‖P‖ ‖Q‖, lt_min ht₀ ht₁, fun t ht htt f => ⟨?_, ?_⟩⟩
  · have he : boundaryL2 D (innerTrace D (hypersurfaceCauchyL2 D f) t) =
        boundaryL2 D (cauchyJump D (P f) t) := by
      refine boundaryL2_congr fun ξ hξ => ?_
      have ho := hoff ξ hξ t ht (htt.trans (min_le_right _ _))
      rw [innerTrace, cauchyJump, hypersurfaceCauchyL2_eq_cauchyPlus hn f ho.1,
        hypersurfaceCauchyL2_eq_zero_of_mem_hardyPlusBoundary
          (cauchyPlus_mem_hardyPlusBoundary hn f) ho.2, sub_zero]
    rw [he]
    refine (hA t ht (htt.trans (min_le_left _ _)) _).2.trans ?_
    rw [mul_assoc]
    gcongr
    exact (P.le_opNorm f).trans (by gcongr; exact le_max_left _ _)
  · have he : boundaryL2 D (outerTrace D (hypersurfaceCauchyL2 D f) t) =
        boundaryL2 D (cauchyJump D (Q f) t) := by
      refine boundaryL2_congr fun ξ hξ => ?_
      have ho := hoff ξ hξ t ht (htt.trans (min_le_right _ _))
      rw [outerTrace, cauchyJump, hypersurfaceCauchyL2_eq_neg_cauchyMinus hn f ho.2,
        hypersurfaceCauchyL2_eq_zero_of_mem_hardyMinusBoundary
          (cauchyMinus_mem_hardyMinusBoundary hn f) ho.1, zero_sub]
    rw [he]
    refine (hA t ht (htt.trans (min_le_left _ _)) _).2.trans ?_
    rw [mul_assoc]
    gcongr
    exact (Q.le_opNorm f).trans (by gcongr; exact le_max_right _ _)

end NormalLimits

/-! ## Cauchy integrals over parallel surfaces -/

section ParallelCauchy

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔠" => cliffordCoordinatesEuclideanEquiv (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)

/-- **The transported Cauchy kernel of the parallel surface** `Φ_s(∂Ω)`:
`J_s(ζ) E(Φ_s ζ − x) ν_s(Φ_s ζ)`, in coordinates. -/
def parallelCauchyKernel (x : EuclideanPoint (n + 1)) (s : ℝ) (ζ : 𝔼) : ℭ :=
  D.parallelJacobian s ζ • 𝕄 (𝔈 (fundamentalSolution (n + 1) (𝔢 (D.parallelMap s ζ) - x)))
    (normalCoordMap (n + 1) ((D.parallelDomain s).normal (D.parallelMap s ζ)))

variable {D}

/-- `y ↦ 𝔢 y − x` is continuous. -/
theorem continuous_euclideanSpaceEquiv_sub (x : EuclideanPoint (n + 1)) :
    Continuous fun y : 𝔼 => 𝔢 y - x := by
  fun_prop

/-- `𝔈(a b c) = 𝕄(𝕄(𝔈 a, 𝔈 b), 𝔈 c)`. -/
theorem coord_mul_mul (a b c : 𝔸) : 𝔈 (a * b * c) = 𝕄 (𝕄 (𝔈 a) (𝔈 b)) (𝔈 c) := by
  rw [cliffordMulCoord_apply, cliffordMulCoord_apply]

/-- **The Cauchy integral over a parallel surface, transported to `∂Ω`**: for `F` continuous on
an open `U` containing `Φ_s(∂Ω)` and `x` off `Φ_s(∂Ω)`,
`C_s[F](x) = ∫_{∂Ω} J_s(ζ) E(Φ_s ζ − x) ν_s(Φ_s ζ) F(Φ_s ζ) dσ(ζ)`. -/
theorem coord_hypersurfaceCauchy_parallelDomain {s : ℝ} (hs : |s| * D.collarLip < 1)
    {F : EuclideanPoint (n + 1) → 𝔸} {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hF : ContinuousOn (cliffordCoordinates F) U)
    (hsU : ∀ ζ ∈ D.boundary, 𝔢 (D.parallelMap s ζ) ∈ U) {x : EuclideanPoint (n + 1)}
    (hx : ∀ ζ ∈ D.boundary, 𝔢 (D.parallelMap s ζ) ≠ x) :
    cliffordCoordinates (hypersurfaceCauchy (D.parallelDomain s) (fun ζ => F (𝔢 ζ))) x =
      ∫ ζ, 𝕄 (parallelCauchyKernel D x s ζ) (𝔈 (F (𝔢 (D.parallelMap s ζ)))) ∂D.surfaceMeasure := by
  set D' := D.parallelDomain s
  set U' : Set 𝔼 := (𝔢) ⁻¹' U ∩ {y | 𝔢 y - x ≠ 0} ∩ {y | gradient D'.ρ y ≠ 0}
  have hU' : IsOpen U' :=
    ((hU.preimage (𝔢).continuous).inter (isOpen_ne_fun (continuous_euclideanSpaceEquiv_sub x)
      continuous_const)).inter D'.isOpen_gradient_ne_zero
  have hbU' : D'.boundary ⊆ U' := by
    rw [D.parallelDomain_boundary hs]
    rintro _ ⟨ζ, hζ, rfl⟩
    refine ⟨⟨hsU ζ hζ, sub_ne_zero.2 (hx ζ hζ)⟩, D'.gradient_ne_zero _ ?_⟩
    show (D.parallelDomain s).ρ (D.parallelMap s ζ) = 0
    rw [D.parallelDomain_ρ_parallelMap hs]; exact hζ
  have hg : ContinuousOn (fun y => 𝕄 (𝕄 (𝔈 (fundamentalSolution (n + 1) (𝔢 y - x)))
      (normalCoordMap (n + 1) (D'.normal y))) (cliffordCoordinates F (𝔢 y))) U' := by
    have h1 : ContinuousOn (fun y => 𝔈 (fundamentalSolution (n + 1) (𝔢 y - x))) U' :=
      continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution.comp
        (continuous_euclideanSpaceEquiv_sub x).continuousOn fun y hy => hy.1.2
    have h2 : ContinuousOn (fun y => normalCoordMap (n + 1) (D'.normal y)) U' :=
      (normalCoordMap (n + 1)).continuous.comp_continuousOn
        (D'.continuousOn_normal.mono fun y hy => hy.2)
    have h3 : ContinuousOn (fun y => cliffordCoordinates F (𝔢 y)) U' :=
      hF.comp (𝔢).continuous.continuousOn fun y hy => hy.1.1
    exact (((𝕄).continuous.comp_continuousOn h1).clm_apply h2 |> fun h =>
      ((𝕄).continuous.comp_continuousOn h).clm_apply h3)
  rw [cliffordCoordinates_hypersurfaceCauchy]
  have he : (fun ζ => 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - x) * cliffordNormal D' ζ *
      F (𝔢 ζ))) = fun y => 𝕄 (𝕄 (𝔈 (fundamentalSolution (n + 1) (𝔢 y - x)))
        (normalCoordMap (n + 1) (D'.normal y))) (cliffordCoordinates F (𝔢 y)) := by
    funext y
    rw [coord_mul_mul, coord_cliffordNormal, cliffordCoordinates_apply]
  rw [he, D.integral_parallelDomain_surfaceMeasure hs hU' hbU' hg]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [parallelCauchyKernel, map_smul, smul_apply, cliffordCoordinates_apply]

/-- **Passage to the limit in the Cauchy integrals over parallel surfaces**: if `F` is continuous
on an open `U` containing the parallel surfaces `Φ_{s_i}(∂Ω)` and its traces
`[F ∘ Φ_{s_i}]` converge in `L²(∂Ω)` to `h` as `s_i → 0`, then for `x ∉ ∂Ω` the Cauchy integrals
`C_{s_i}[F](x)` over the parallel surfaces converge to `C[h](x)`. -/
theorem tendsto_hypersurfaceCauchy_parallelDomain {F : EuclideanPoint (n + 1) → 𝔸}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hF : ContinuousOn (cliffordCoordinates F) U) {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {σ : ι → ℝ} (hσ : Tendsto σ l (𝓝 0))
    (hσU : ∀ᶠ i in l, ∀ ζ ∈ D.boundary, 𝔢 (D.parallelMap (σ i) ζ) ∈ U)
    {h : HypersurfaceL2 D}
    (hh : Tendsto (fun i => boundaryL2 D (fun ζ => F (𝔢 (D.parallelMap (σ i) ζ)))) l (𝓝 h))
    {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    Tendsto (fun i => cliffordCoordinates
      (hypersurfaceCauchy (D.parallelDomain (σ i)) (fun ζ => F (𝔢 ζ))) x) l
      (𝓝 (cliffordCoordinates (hypersurfaceCauchyL2 D h) x)) := by
  set x' := (𝔢).symm x
  have hx' : x' ∉ D.boundary := hx
  have hne := D.boundary_nonempty n.succ_pos
  set d := infDist x' D.boundary
  have hd : 0 < d := (D.isClosed_boundary.notMem_iff_infDist_pos hne).1 hx'
  have hdist : ∀ ζ ∈ D.boundary, d ≤ ‖ζ - x'‖ := fun ζ hζ => by
    rw [norm_sub_rev, ← dist_eq_norm]; exact infDist_le_dist_of_mem hζ
  obtain ⟨CJ, hCJ0, hCJ⟩ := D.exists_abs_parallelJacobian_le
  set ε₀ := min (d / 2) (min 1 (1 / (2 * ((D.collarLip : ℝ) + 1))))
  have hε₀ : 0 < ε₀ := by positivity
  have hev : ∀ᶠ i in l, |σ i| < ε₀ :=
    (hσ.abs.eventually (gt_mem_nhds (by rw [abs_zero]; exact hε₀)))
  have hsmall : ∀ s : ℝ, |s| < ε₀ → |s| ≤ 1 ∧ |s| * D.collarLip ≤ 1 / 2 ∧ |s| < d / 2 := by
    intro s hs
    have h1 : |s| < 1 := hs.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : |s| < 1 / (2 * ((D.collarLip : ℝ) + 1)) :=
      hs.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have h3 : |s| < d / 2 := hs.trans_le (min_le_left _ _)
    refine ⟨h1.le, ?_, h3⟩
    rw [lt_div_iff₀ (by positivity)] at h2
    nlinarith [abs_nonneg s, D.collarLip.2]
  -- the parallel surfaces stay away from `x`
  have hfar : ∀ s : ℝ, |s| < ε₀ → ∀ ζ ∈ D.boundary, d / 2 ≤ ‖D.parallelMap s ζ - x'‖ := by
    intro s hs ζ hζ
    have h1 := D.norm_parallelMap_sub_le s ζ
    have h2 := hdist ζ hζ
    have h3 := (hsmall s hs).2.2
    have : ‖ζ - x'‖ ≤ ‖D.parallelMap s ζ - x'‖ + ‖D.parallelMap s ζ - ζ‖ := by
      calc ‖ζ - x'‖ = ‖(D.parallelMap s ζ - x') - (D.parallelMap s ζ - ζ)‖ := by
            congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    linarith
  have hne' : ∀ s : ℝ, |s| < ε₀ → ∀ ζ ∈ D.boundary, 𝔢 (D.parallelMap s ζ) ≠ x := by
    intro s hs ζ hζ heq
    have := hfar s hs ζ hζ
    have hx'' : D.parallelMap s ζ = x' := by
      show D.parallelMap s ζ = (𝔢).symm x
      rw [← heq, ContinuousLinearEquiv.symm_apply_apply]
    rw [hx'', sub_self, norm_zero] at this
    linarith
  -- the integral representation
  have hrep : ∀ᶠ i in l, cliffordCoordinates
      (hypersurfaceCauchy (D.parallelDomain (σ i)) (fun ζ => F (𝔢 ζ))) x =
      ∫ ζ, leftMulL2 (parallelCauchyKernel D x (σ i) ζ)
        (boundaryL2 D (fun ζ => F (𝔢 (D.parallelMap (σ i) ζ))) ζ) ∂D.surfaceMeasure := by
    filter_upwards [hev, hσU] with i hi hiU
    have hs := hsmall _ hi
    have hs' : |σ i| * D.collarLip < 1 := by linarith [hs.2.1]
    rw [coord_hypersurfaceCauchy_parallelDomain hs' hU hF hiU (hne' _ hi)]
    have hc : ContinuousOn (fun ζ => 𝔈 (F (𝔢 (D.parallelMap (σ i) ζ)))) D.boundary := by
      have hcont : Continuous (D.parallelMap (σ i)) := (D.contDiff_parallelMap _).continuous
      exact hF.comp ((𝔢).continuous.comp hcont).continuousOn fun ζ hζ => hiU ζ hζ
    refine integral_congr_ae ?_
    filter_upwards [boundaryL2_ae_eq (memLp_of_continuousOn hc)] with ζ hζ
    rw [hζ, leftMulL2_apply, ← coord_cliffordEuclideanCoord_symm, LinearEquiv.symm_apply_apply]
  refine Tendsto.congr' (EventuallyEq.symm hrep) ?_
  rw [coord_hypersurfaceCauchyL2]
  -- the bound of the transported kernels
  refine tendsto_integral_clm_apply_of_tendsto (M := ‖leftMulL2 (n := n)‖ *
    (CJ * (‖𝕄‖ * (fundamentalSolutionConst n * (1 / (d / 2) ^ n)) *
      ‖normalCoordMap (n + 1)‖))) ?_ ?_ ?_ hh
  · -- measurability
    filter_upwards [hev] with i hi
    have hs := hsmall _ hi
    have hs' : |σ i| * D.collarLip < 1 := by linarith [hs.2.1]
    refine SmoothDomain.aestronglyMeasurable_of_continuousOn
      ((leftMulL2 (n := n)).continuous.comp_continuousOn ?_)
    have hcont : Continuous (D.parallelMap (σ i)) := (D.contDiff_parallelMap _).continuous
    have h0 : ContinuousOn (D.parallelJacobian (σ i)) D.boundary :=
      (D.continuousOn_parallelJacobian hs').mono fun ζ hζ => D.gradient_ne_zero ζ hζ
    have h1 : ContinuousOn (fun ζ => 𝔈 (fundamentalSolution (n + 1)
        (𝔢 (D.parallelMap (σ i) ζ) - x))) D.boundary :=
      continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution.comp
        (((𝔢).continuous.comp hcont).sub continuous_const).continuousOn
        fun ζ hζ => sub_ne_zero.2 (hne' _ hi ζ hζ)
    have h2 : ContinuousOn (fun ζ => normalCoordMap (n + 1)
        ((D.parallelDomain (σ i)).normal (D.parallelMap (σ i) ζ))) D.boundary := by
      refine (normalCoordMap (n + 1)).continuous.comp_continuousOn
        ((D.parallelDomain (σ i)).continuousOn_normal.comp hcont.continuousOn fun ζ hζ => ?_)
      refine (D.parallelDomain (σ i)).gradient_ne_zero _ ?_
      rw [D.parallelDomain_ρ_parallelMap hs']; exact hζ
    exact h0.smul (((𝕄).continuous.comp_continuousOn h1).clm_apply h2)
  · -- the uniform bound
    filter_upwards [hev] with i hi
    have hs := hsmall _ hi
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hz := hfar _ hi ζ hζ
    have hz0 : 0 < ‖D.parallelMap (σ i) ζ - x'‖ := by linarith
    have heq : 𝔢 (D.parallelMap (σ i) ζ) - x = 𝔢 (D.parallelMap (σ i) ζ - x') := by
      rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
    have hE : ‖𝔈 (fundamentalSolution (n + 1) (𝔢 (D.parallelMap (σ i) ζ) - x))‖ ≤
        fundamentalSolutionConst n * (1 / (d / 2) ^ n) := by
      rw [heq]
      refine (norm_coord_fundamentalSolution_le _).trans ?_
      have hfc := fundamentalSolutionConst_nonneg n
      refine mul_le_mul_of_nonneg_left ?_ hfc
      rw [pow_succ', ← div_div, div_self hz0.ne']
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hz n)
    have hN : ‖normalCoordMap (n + 1) ((D.parallelDomain (σ i)).normal
        (D.parallelMap (σ i) ζ))‖ ≤ ‖normalCoordMap (n + 1)‖ :=
      ((normalCoordMap (n + 1)).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) ((D.parallelDomain _).norm_normal_le _))
    have hk : ‖parallelCauchyKernel D x (σ i) ζ‖ ≤ CJ * (‖𝕄‖ * (fundamentalSolutionConst n *
        (1 / (d / 2) ^ n)) * ‖normalCoordMap (n + 1)‖) := by
      have hfc := fundamentalSolutionConst_nonneg n
      rw [parallelCauchyKernel, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hCJ _ hs.1 hs.2.1 ζ) (((𝕄).le_opNorm₂ _ _).trans ?_) (norm_nonneg _)
        hCJ0
      gcongr
    exact ((leftMulL2 (n := n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
  · -- the pointwise limit
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hgζ : gradient D.ρ ζ ≠ 0 := D.gradient_ne_zero ζ hζ
    have hΦ : Tendsto (fun i => D.parallelMap (σ i) ζ) l (𝓝 ζ) := by
      have hc : Continuous fun s : ℝ => ζ - s • D.collarField ζ := by fun_prop
      have := (hc.tendsto 0).comp hσ
      simp only [zero_smul, sub_zero] at this
      exact this
    have hJ := (D.tendsto_parallelJacobian hgζ).comp hσ
    have hE : Tendsto (fun i => 𝔈 (fundamentalSolution (n + 1) (𝔢 (D.parallelMap (σ i) ζ) - x)))
        l (𝓝 (𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - x)))) := by
      have hne0 : 𝔢 ζ - x ≠ 0 := by
        intro h0
        apply hx
        rw [← sub_eq_zero.1 h0]
        exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ
      have hca := (continuousOn_compl_zero_cliffordCoordinates_fundamentalSolution
        (n := n)).continuousAt (isOpen_compl_singleton.mem_nhds hne0)
      exact hca.tendsto.comp ((((𝔢).continuous.tendsto ζ).comp hΦ).sub_const x)
    have hw := (D.tendsto_gradient_parallelDomain ζ).comp hσ
    have hν : Tendsto (fun i => normalCoordMap (n + 1)
        ((D.parallelDomain (σ i)).normal (D.parallelMap (σ i) ζ))) l
        (𝓝 (normalCoordMap (n + 1) (D.normal ζ))) := by
      refine ((normalCoordMap (n + 1)).continuous.tendsto _).comp ?_
      exact (hw.norm.inv₀ (norm_ne_zero_iff.2 hgζ)).smul hw
    have hlim := hJ.smul (((𝕄).continuous₂.tendsto _).comp (hE.prodMk_nhds hν))
    rw [one_smul] at hlim
    exact ((leftMulL2 (n := n)).continuous.tendsto _).comp hlim

end ParallelCauchy

/-! ## The Hardy spaces `H₂(Ω^±)` and the identification with `H₂^±(∂Ω)` -/

section HardyDomain

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)

/-- **`F` has the interior normal boundary value `h ∈ L²(∂Ω)`**: the traces
`ξ ↦ F(ξ − tν(ξ))` on the inner parallel surfaces converge to `h` in `L²(∂Ω)` as `t → 0+`. -/
def HasInnerBoundaryValue (F : EuclideanPoint (n + 1) → 𝔸) (h : HypersurfaceL2 D) : Prop :=
  Tendsto (fun t => boundaryL2 D (innerTrace D F t)) (𝓝[>] 0) (𝓝 h)

/-- **`F` has the exterior normal boundary value `h ∈ L²(∂Ω)`**: the traces
`ξ ↦ F(ξ + tν(ξ))` on the outer parallel surfaces converge to `h` in `L²(∂Ω)` as `t → 0+`. -/
def HasOuterBoundaryValue (F : EuclideanPoint (n + 1) → 𝔸) (h : HypersurfaceL2 D) : Prop :=
  Tendsto (fun t => boundaryL2 D (outerTrace D F t)) (𝓝[>] 0) (𝓝 h)

variable {D}

/-- Normal boundary values are unique. -/
theorem HasInnerBoundaryValue.unique {F : EuclideanPoint (n + 1) → 𝔸} {h h' : HypersurfaceL2 D}
    (hh : HasInnerBoundaryValue D F h) (hh' : HasInnerBoundaryValue D F h') : h = h' :=
  tendsto_nhds_unique hh hh'

/-- Normal boundary values are unique. -/
theorem HasOuterBoundaryValue.unique {F : EuclideanPoint (n + 1) → 𝔸} {h h' : HypersurfaceL2 D}
    (hh : HasOuterBoundaryValue D F h) (hh' : HasOuterBoundaryValue D F h') : h = h' :=
  tendsto_nhds_unique hh hh'

/-- The inner traces only see `Ω⁺`. -/
theorem eventually_boundaryL2_innerTrace_congr {F G : EuclideanPoint (n + 1) → 𝔸}
    (hFG : EqOn F G (domainInner D)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), boundaryL2 D (innerTrace D F t) = boundaryL2 D (innerTrace D G t) := by
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
  exact boundaryL2_congr fun ξ hξ => hFG (hoff ξ hξ t ht.1 ht.2).1

/-- The outer traces only see `Ω⁻`. -/
theorem eventually_boundaryL2_outerTrace_congr {F G : EuclideanPoint (n + 1) → 𝔸}
    (hFG : EqOn F G (domainOuter D)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), boundaryL2 D (outerTrace D F t) = boundaryL2 D (outerTrace D G t) := by
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
  exact boundaryL2_congr fun ξ hξ => hFG (hoff ξ hξ t ht.1 ht.2).2

/-- Interior boundary values only depend on `Ω⁺`. -/
theorem HasInnerBoundaryValue.congr {F G : EuclideanPoint (n + 1) → 𝔸} {h : HypersurfaceL2 D}
    (hh : HasInnerBoundaryValue D F h) (hFG : EqOn F G (domainInner D)) :
    HasInnerBoundaryValue D G h :=
  hh.congr' (eventually_boundaryL2_innerTrace_congr hFG)

/-- Exterior boundary values only depend on `Ω⁻`. -/
theorem HasOuterBoundaryValue.congr {F G : EuclideanPoint (n + 1) → 𝔸} {h : HypersurfaceL2 D}
    (hh : HasOuterBoundaryValue D F h) (hFG : EqOn F G (domainOuter D)) :
    HasOuterBoundaryValue D G h :=
  hh.congr' (eventually_boundaryL2_outerTrace_congr hFG)

/-- The inner traces of a function continuous on `Ω⁺` are eventually square integrable. -/
theorem eventually_memLp_innerTrace {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : ContinuousOn (cliffordCoordinates F) (domainInner D)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (fun ξ => κ (innerTrace D F t ξ)) 2 D.surfaceMeasure := by
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
  refine memLp_of_continuousOn (hF.comp ((𝔢).continuous.comp_continuousOn
    (continuousOn_offset (-t) |>.congr fun ξ _ => ?_)) fun ξ hξ => ?_)
  · simp only [neg_smul, sub_eq_add_neg]
  · exact (hoff ξ hξ t ht.1 ht.2).1

/-- The outer traces of a function continuous on `Ω⁻` are eventually square integrable. -/
theorem eventually_memLp_outerTrace {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : ContinuousOn (cliffordCoordinates F) (domainOuter D)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (fun ξ => κ (outerTrace D F t ξ)) 2 D.surfaceMeasure := by
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
  exact memLp_of_continuousOn (hF.comp ((𝔢).continuous.comp_continuousOn
    (continuousOn_offset t)) fun ξ hξ => (hoff ξ hξ t ht.1 ht.2).2)

/-- Sums of monogenic functions are monogenic. -/
theorem SmoothMonogenicOnNhd.add {F G : EuclideanPoint (n + 1) → 𝔸}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (hF : SmoothMonogenicOnNhd F Ω)
    (hG : SmoothMonogenicOnNhd G Ω) : SmoothMonogenicOnNhd (F + G) Ω := by
  rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ] at hF hG ⊢
  have hc : cliffordCoordinates (F + G) = cliffordCoordinates F + cliffordCoordinates G :=
    funext fun y => by simp [cliffordCoordinates, map_add]
  refine ⟨?_, fun y hy => ?_⟩
  · exact hF.1.add hG.1
  · have hdF := (hF.1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
    have hdG := (hG.1.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
    rw [show F + G = fun y => F y + G y from rfl, smoothDirac_add_apply hdF hdG, hF.2 hy, hG.2 hy,
      Pi.zero_apply, add_zero]

/-- The zero function is monogenic. -/
theorem smoothMonogenicOnNhd_zero {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) :
    SmoothMonogenicOnNhd (0 : EuclideanPoint (n + 1) → 𝔸) Ω := by
  rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ]
  refine ⟨?_, fun y _ => congrFun (smoothDirac_const (n := n) 0) y⟩
  show ContDiffOn ℝ ∞ (fun x => 𝔈 ((0 : EuclideanPoint (n + 1) → 𝔸) x)) Ω
  simp only [Pi.zero_apply, map_zero]
  exact contDiffOn_const

variable (D)

/-- **The Hardy space `H₂(Ω⁺)`** [BDeS08, §5]: the functions left monogenic in `Ω⁺` with an
interior normal boundary value in `L²(∂Ω)` (read as the `L²` limit of the traces on the inner
parallel surfaces). -/
def hardyDomainInner : Submodule ℝ (EuclideanPoint (n + 1) → 𝔸) where
  carrier := {F | SmoothMonogenicOnNhd F (domainInner D) ∧ ∃ h, HasInnerBoundaryValue D F h}
  zero_mem' := ⟨smoothMonogenicOnNhd_zero (isOpen_domainInner D), 0,
    tendsto_const_nhds.congr fun t => by
      rw [show innerTrace D (0 : EuclideanPoint (n + 1) → 𝔸) t = 0 from rfl,
        boundaryL2_zero_fun]⟩
  add_mem' := by
    rintro F G ⟨hF, h₁, hh₁⟩ ⟨hG, h₂, hh₂⟩
    refine ⟨hF.add (isOpen_domainInner D) hG, h₁ + h₂, (hh₁.add hh₂).congr' ?_⟩
    have hcF := ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1 hF).1.continuousOn
    have hcG := ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1 hG).1.continuousOn
    filter_upwards [eventually_memLp_innerTrace hcF, eventually_memLp_innerTrace hcG] with t h1 h2
    rw [← boundaryL2_add h1 h2]
    rfl
  smul_mem' := by
    rintro c F ⟨hF, h, hh⟩
    refine ⟨hF.const_smul (isOpen_domainInner D) c, c • h, (hh.const_smul c).congr' ?_⟩
    have hcF := ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1 hF).1.continuousOn
    filter_upwards [eventually_memLp_innerTrace hcF] with t h1
    rw [← boundaryL2_smul c h1]
    rfl

/-- **The Hardy space `H₂(Ω⁻)`** [BDeS08, §5]: the functions left monogenic in `Ω⁻`, vanishing at
infinity, with an exterior normal boundary value in `L²(∂Ω)`. -/
def hardyDomainOuter : Submodule ℝ (EuclideanPoint (n + 1) → 𝔸) where
  carrier := {F | SmoothMonogenicOnNhd F (domainOuter D) ∧
    Tendsto (cliffordCoordinates F) (cocompact _) (𝓝 0) ∧ ∃ h, HasOuterBoundaryValue D F h}
  zero_mem' := ⟨smoothMonogenicOnNhd_zero (isOpen_domainOuter D),
    tendsto_const_nhds.congr fun y => by simp [cliffordCoordinates], 0,
    tendsto_const_nhds.congr fun t => by
      rw [show outerTrace D (0 : EuclideanPoint (n + 1) → 𝔸) t = 0 from rfl,
        boundaryL2_zero_fun]⟩
  add_mem' := by
    rintro F G ⟨hF, hFl, h₁, hh₁⟩ ⟨hG, hGl, h₂, hh₂⟩
    refine ⟨hF.add (isOpen_domainOuter D) hG, ?_, h₁ + h₂, (hh₁.add hh₂).congr' ?_⟩
    · simpa using (hFl.add hGl).congr fun y => by simp [cliffordCoordinates]
    have hcF := ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainOuter D)).1 hF).1.continuousOn
    have hcG := ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainOuter D)).1 hG).1.continuousOn
    filter_upwards [eventually_memLp_outerTrace hcF, eventually_memLp_outerTrace hcG] with t h1 h2
    rw [← boundaryL2_add h1 h2]
    rfl
  smul_mem' := by
    rintro c F ⟨hF, hFl, h, hh⟩
    refine ⟨hF.const_smul (isOpen_domainOuter D) c, ?_, c • h, (hh.const_smul c).congr' ?_⟩
    · simpa using (hFl.const_smul c).congr fun y => by simp [cliffordCoordinates]
    have hcF := ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainOuter D)).1 hF).1.continuousOn
    filter_upwards [eventually_memLp_outerTrace hcF] with t h1
    rw [← boundaryL2_smul c h1]
    rfl

variable {D}

/-- **Theorem 5.1 (i)**: the Cauchy integral of `f ∈ L²(∂Ω)` has the interior normal boundary
value `C⁺[f]`. -/
theorem hasInnerBoundaryValue_hypersurfaceCauchyL2 (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasInnerBoundaryValue D (hypersurfaceCauchyL2 D f)
      ((hypersurfaceHilbertData D hn).cauchyPlus f) :=
  tendsto_boundaryL2_innerTrace_hypersurfaceCauchyL2 hn f

/-- **Theorem 5.1 (i)**: the Cauchy integral of `f ∈ L²(∂Ω)` has the exterior normal boundary
value `C⁻[f]`. -/
theorem hasOuterBoundaryValue_hypersurfaceCauchyL2 (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    HasOuterBoundaryValue D (hypersurfaceCauchyL2 D f)
      ((hypersurfaceHilbertData D hn).cauchyMinus f) :=
  tendsto_boundaryL2_outerTrace_hypersurfaceCauchyL2 hn f

/-- **Theorem 5.1 (i)**: `C` maps `L²(∂Ω)` into `H₂(Ω⁺)`. -/
theorem hypersurfaceCauchyL2_mem_hardyDomainInner (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    hypersurfaceCauchyL2 D f ∈ hardyDomainInner D :=
  ⟨fun x hx => smoothMonogenicOnNhd_hypersurfaceCauchyL2 D hn f x
    (notMem_domainBoundary_of_mem_domainInner D hx), _,
    hasInnerBoundaryValue_hypersurfaceCauchyL2 hn f⟩

/-- **Theorem 5.1 (i)**: `C` maps `L²(∂Ω)` into `H₂(Ω⁻)`. -/
theorem hypersurfaceCauchyL2_mem_hardyDomainOuter (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    hypersurfaceCauchyL2 D f ∈ hardyDomainOuter D :=
  ⟨fun x hx => smoothMonogenicOnNhd_hypersurfaceCauchyL2 D hn f x
    (notMem_domainBoundary_of_mem_domainOuter D hx),
    tendsto_hypersurfaceCauchyL2_cocompact D hn f, _,
    hasOuterBoundaryValue_hypersurfaceCauchyL2 hn f⟩

/-- `t ↦ −t` tends to `0` from `t → 0+`. -/
theorem tendsto_neg_nhdsGT_zero : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝 0) := by
  have := ((continuous_neg.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  simpa using this

/-- **The Cauchy formula for `H₂(Ω⁺)`, the limit form**: for `F` monogenic in `Ω⁺` with interior
normal boundary value `h` and `x ∉ ∂Ω`, the Cauchy integrals of `F` over the parallel surfaces
`∂Ω_t` tend to `C[h](x)`. -/
theorem HasInnerBoundaryValue.tendsto_hypersurfaceCauchy_parallelDomain
    {F : EuclideanPoint (n + 1) → 𝔸} (hF : SmoothMonogenicOnNhd F (domainInner D))
    {h : HypersurfaceL2 D} (hh : HasInnerBoundaryValue D F h) {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) :
    Tendsto (fun t => cliffordCoordinates
      (hypersurfaceCauchy (D.parallelDomain t) (fun ζ => F (𝔢 ζ))) x) (𝓝[>] 0)
      (𝓝 (cliffordCoordinates (hypersurfaceCauchyL2 D h) x)) := by
  have hFc := ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1 hF).1.continuousOn
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  refine CliffordAnalysis.tendsto_hypersurfaceCauchy_parallelDomain (isOpen_domainInner D) hFc
    (σ := id)
    (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_ hx
  · filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht ζ hζ
    rw [id, D.parallelMap_of_mem_boundary hζ]
    exact (hoff ζ hζ t ht.1 ht.2).1
  · refine Tendsto.congr (fun t => boundaryL2_congr fun ζ hζ => ?_) hh
    rw [innerTrace, id, D.parallelMap_of_mem_boundary hζ]

/-- **The Cauchy formula for `H₂(Ω⁻)`, the limit form**: for `F` monogenic in `Ω⁻` with exterior
normal boundary value `h` and `x ∉ ∂Ω`, the Cauchy integrals of `F` over the parallel surfaces
`∂Ω_{−t}` tend to `C[h](x)`. -/
theorem HasOuterBoundaryValue.tendsto_hypersurfaceCauchy_parallelDomain
    {F : EuclideanPoint (n + 1) → 𝔸} (hF : SmoothMonogenicOnNhd F (domainOuter D))
    {h : HypersurfaceL2 D} (hh : HasOuterBoundaryValue D F h) {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) :
    Tendsto (fun t => cliffordCoordinates
      (hypersurfaceCauchy (D.parallelDomain (-t)) (fun ζ => F (𝔢 ζ))) x) (𝓝[>] 0)
      (𝓝 (cliffordCoordinates (hypersurfaceCauchyL2 D h) x)) := by
  have hFc := ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainOuter D)).1 hF).1.continuousOn
  obtain ⟨t₁, ht₁, hoff⟩ := exists_offset_mem_domain (D := D)
  refine CliffordAnalysis.tendsto_hypersurfaceCauchy_parallelDomain (isOpen_domainOuter D) hFc
    (σ := fun t => -t) tendsto_neg_nhdsGT_zero ?_ ?_ hx
  · filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht ζ hζ
    rw [D.parallelMap_of_mem_boundary hζ, neg_smul, sub_neg_eq_add]
    exact (hoff ζ hζ t ht.1 ht.2).2
  · refine Tendsto.congr (fun t => boundaryL2_congr fun ζ hζ => ?_) hh
    rw [outerTrace, D.parallelMap_of_mem_boundary hζ, neg_smul, sub_neg_eq_add]

/-- **Cauchy's formula in `H₂(Ω⁺)`**: a function `F` monogenic in `Ω⁺` with interior normal
boundary value `h ∈ L²(∂Ω)` is the Cauchy integral of `h` in `Ω⁺`: Cauchy's formula on the
parallel domains `Ω_t = Φ_t(Ω⁺)`, transported to `∂Ω`, and `t → 0+`. -/
theorem HasInnerBoundaryValue.eq_hypersurfaceCauchyL2 {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : SmoothMonogenicOnNhd F (domainInner D)) {h : HypersurfaceL2 D}
    (hh : HasInnerBoundaryValue D F h) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    F x = hypersurfaceCauchyL2 D h x := by
  obtain ⟨hFs, hFD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1 hF
  have hF1 : CliffordContDiffOn 1 F (domainInner D) := hFs.of_le (by exact_mod_cast le_top)
  obtain ⟨s₁, hs₁, -, -, hsub⟩ := D.exists_parallelDomain_subset
  have hlim := hh.tendsto_hypersurfaceCauchy_parallelDomain hF
    (notMem_domainBoundary_of_mem_domainInner D hx)
  have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), (D.parallelDomain t).ρ ((𝔢).symm x) < 0 :=
    ((D.tendsto_parallelDomain_ρ _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hx)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), cliffordCoordinates
      (hypersurfaceCauchy (D.parallelDomain t) (fun ζ => F (𝔢 ζ))) x = 𝔈 (F x) := by
    filter_upwards [hin, Ioc_mem_nhdsGT hs₁] with t ht hts
    have hcl : closure (domainInner (D.parallelDomain t)) ⊆ domainInner D := by
      rw [closure_domainInner]
      intro y hy
      exact (hsub t hts.1 hts.2).1 hy
    rw [cliffordCoordinates_apply, hypersurfaceCauchy_of_mem_domainInner (D.parallelDomain t) ht
      (isOpen_domainInner D) hcl hF1 (hFD.mono (subset_closure.trans hcl))]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hev)) hlim
  exact (𝔈).injective (this.trans (cliffordCoordinates_apply _ _))

/-- **Cauchy's theorem in `H₂(Ω⁺)`**: for `F` monogenic in `Ω⁺` with interior normal boundary
value `h`, `C[h] = 0` in `Ω⁻`. -/
theorem HasInnerBoundaryValue.hypersurfaceCauchyL2_eq_zero {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : SmoothMonogenicOnNhd F (domainInner D)) {h : HypersurfaceL2 D}
    (hh : HasInnerBoundaryValue D F h) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    hypersurfaceCauchyL2 D h x = 0 := by
  obtain ⟨hFs, hFD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1 hF
  have hF1 : CliffordContDiffOn 1 F (domainInner D) := hFs.of_le (by exact_mod_cast le_top)
  obtain ⟨s₁, hs₁, -, -, hsub⟩ := D.exists_parallelDomain_subset
  have hlim := hh.tendsto_hypersurfaceCauchy_parallelDomain hF
    (notMem_domainBoundary_of_mem_domainOuter D hx)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), cliffordCoordinates
      (hypersurfaceCauchy (D.parallelDomain t) (fun ζ => F (𝔢 ζ))) x = 0 := by
    filter_upwards [Ioc_mem_nhdsGT hs₁] with t hts
    have hcl : closure (domainInner (D.parallelDomain t)) ⊆ domainInner D := by
      rw [closure_domainInner]
      intro y hy
      exact (hsub t hts.1 hts.2).1 hy
    have hxt : x ∈ domainOuter (D.parallelDomain t) := by
      show 0 < (D.parallelDomain t).ρ ((𝔢).symm x)
      by_contra hle
      have h1 : D.ρ ((𝔢).symm x) < 0 := (hsub t hts.1 hts.2).1 (not_lt.1 hle)
      have h2 : 0 < D.ρ ((𝔢).symm x) := hx
      linarith
    rw [cliffordCoordinates_apply, hypersurfaceCauchy_of_mem_domainOuter (D.parallelDomain t) hxt
      (isOpen_domainInner D) hcl hF1 (hFD.mono (subset_closure.trans hcl)), map_zero]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hev)) hlim
  exact (𝔈).injective ((cliffordCoordinates_apply _ _).symm.trans (this.symm.trans
    (map_zero _).symm))

/-- **The boundary value of a function of `H₂(Ω⁺)` lies in `H₂⁺(∂Ω)`**: `C[h] = 0` in `Ω⁻`, so the
exterior normal boundary value `C⁻[h]` of `C[h]` vanishes, i.e. `H[h] = h`. -/
theorem HasInnerBoundaryValue.mem_hardyPlusBoundary (hn : 2 ≤ n + 1)
    {F : EuclideanPoint (n + 1) → 𝔸} (hF : SmoothMonogenicOnNhd F (domainInner D))
    {h : HypersurfaceL2 D} (hh : HasInnerBoundaryValue D F h) : h ∈ hardyPlusBoundary D := by
  have hzero : EqOn (hypersurfaceCauchyL2 D h) 0 (domainOuter D) :=
    fun x hx => hh.hypersurfaceCauchyL2_eq_zero hF hx
  have hout := (hasOuterBoundaryValue_hypersurfaceCauchyL2 hn h).congr hzero
  have h0 : HasOuterBoundaryValue D (0 : EuclideanPoint (n + 1) → 𝔸) 0 :=
    tendsto_const_nhds.congr fun t => by
      rw [show outerTrace D (0 : EuclideanPoint (n + 1) → 𝔸) t = 0 from rfl, boundaryL2_zero_fun]
  have hC := hout.unique h0
  rw [mem_hardyPlusBoundary_iff hn]
  exact ((hypersurfaceHilbertData D hn).cauchyMinus_eq_zero_iff).1 hC

/-- **Cauchy's formula in `H₂(Ω⁻)`**: a function `F` monogenic in `Ω⁻`, vanishing at infinity,
with exterior normal boundary value `h ∈ L²(∂Ω)` is `−C[h]` in `Ω⁻`. -/
theorem HasOuterBoundaryValue.eq_neg_hypersurfaceCauchyL2 {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : SmoothMonogenicOnNhd F (domainOuter D))
    (hFl : Tendsto (cliffordCoordinates F) (cocompact _) (𝓝 0)) {h : HypersurfaceL2 D}
    (hh : HasOuterBoundaryValue D F h) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    F x = -hypersurfaceCauchyL2 D h x := by
  obtain ⟨hFs, hFD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainOuter D)).1 hF
  have hF1 : CliffordContDiffOn 1 F (domainOuter D) := hFs.of_le (by exact_mod_cast le_top)
  obtain ⟨s₁, hs₁, -, -, hsub⟩ := D.exists_parallelDomain_subset
  have hlim := hh.tendsto_hypersurfaceCauchy_parallelDomain hF
    (notMem_domainBoundary_of_mem_domainOuter D hx)
  have hρ : Tendsto (fun t : ℝ => (D.parallelDomain (-t)).ρ ((𝔢).symm x)) (𝓝[>] 0)
      (𝓝 (D.ρ ((𝔢).symm x))) := (D.tendsto_parallelDomain_ρ _).comp tendsto_neg_nhdsGT_zero
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), cliffordCoordinates
      (hypersurfaceCauchy (D.parallelDomain (-t)) (fun ζ => F (𝔢 ζ))) x = 𝔈 (-F x) := by
    filter_upwards [hρ.eventually (lt_mem_nhds hx), Ioc_mem_nhdsGT hs₁] with t ht hts
    have hcl : closure (domainOuter (D.parallelDomain (-t))) ⊆ domainOuter D := by
      rw [closure_domainOuter]
      intro y hy
      exact (hsub t hts.1 hts.2).2 hy
    rw [cliffordCoordinates_apply, hypersurfaceCauchy_of_mem_domainOuter_of_tendsto
      (D.parallelDomain (-t)) ht (isOpen_domainOuter D) hcl hF1
      (hFD.mono (subset_closure.trans hcl)) hFl]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hev)) hlim
  rw [← neg_neg (F x)]
  congr 1
  exact (𝔈).injective (this.trans (cliffordCoordinates_apply _ _))

/-- **Cauchy's theorem in `H₂(Ω⁻)`**: for `F` monogenic in `Ω⁻`, vanishing at infinity, with
exterior normal boundary value `h`, `C[h] = 0` in `Ω⁺`. -/
theorem HasOuterBoundaryValue.hypersurfaceCauchyL2_eq_zero {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : SmoothMonogenicOnNhd F (domainOuter D))
    (hFl : Tendsto (cliffordCoordinates F) (cocompact _) (𝓝 0)) {h : HypersurfaceL2 D}
    (hh : HasOuterBoundaryValue D F h) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    hypersurfaceCauchyL2 D h x = 0 := by
  obtain ⟨hFs, hFD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainOuter D)).1 hF
  have hF1 : CliffordContDiffOn 1 F (domainOuter D) := hFs.of_le (by exact_mod_cast le_top)
  obtain ⟨s₁, hs₁, -, -, hsub⟩ := D.exists_parallelDomain_subset
  have hlim := hh.tendsto_hypersurfaceCauchy_parallelDomain hF
    (notMem_domainBoundary_of_mem_domainInner D hx)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), cliffordCoordinates
      (hypersurfaceCauchy (D.parallelDomain (-t)) (fun ζ => F (𝔢 ζ))) x = 0 := by
    filter_upwards [Ioc_mem_nhdsGT hs₁] with t hts
    have hcl : closure (domainOuter (D.parallelDomain (-t))) ⊆ domainOuter D := by
      rw [closure_domainOuter]
      intro y hy
      exact (hsub t hts.1 hts.2).2 hy
    have hxt : x ∈ domainInner (D.parallelDomain (-t)) := by
      show (D.parallelDomain (-t)).ρ ((𝔢).symm x) < 0
      by_contra hle
      have h1 : 0 < D.ρ ((𝔢).symm x) := (hsub t hts.1 hts.2).2 (not_lt.1 hle)
      have h2 : D.ρ ((𝔢).symm x) < 0 := hx
      linarith
    rw [cliffordCoordinates_apply, hypersurfaceCauchy_of_mem_domainInner_of_tendsto
      (D.parallelDomain (-t)) hxt (isOpen_domainOuter D) hcl hF1
      (hFD.mono (subset_closure.trans hcl)) hFl, map_zero]
  have := tendsto_nhds_unique (tendsto_const_nhds.congr' (EventuallyEq.symm hev)) hlim
  exact (𝔈).injective ((cliffordCoordinates_apply _ _).symm.trans (this.symm.trans
    (map_zero _).symm))

/-- **The boundary value of a function of `H₂(Ω⁻)` lies in `H₂⁻(∂Ω)`**: `C[h] = 0` in `Ω⁺`, so the
interior normal boundary value `C⁺[h]` of `C[h]` vanishes, i.e. `H[h] = −h`. -/
theorem HasOuterBoundaryValue.mem_hardyMinusBoundary (hn : 2 ≤ n + 1)
    {F : EuclideanPoint (n + 1) → 𝔸} (hF : SmoothMonogenicOnNhd F (domainOuter D))
    (hFl : Tendsto (cliffordCoordinates F) (cocompact _) (𝓝 0)) {h : HypersurfaceL2 D}
    (hh : HasOuterBoundaryValue D F h) : h ∈ hardyMinusBoundary D := by
  have hzero : EqOn (hypersurfaceCauchyL2 D h) 0 (domainInner D) :=
    fun x hx => hh.hypersurfaceCauchyL2_eq_zero hF hFl hx
  have hin := (hasInnerBoundaryValue_hypersurfaceCauchyL2 hn h).congr hzero
  have h0 : HasInnerBoundaryValue D (0 : EuclideanPoint (n + 1) → 𝔸) 0 :=
    tendsto_const_nhds.congr fun t => by
      rw [show innerTrace D (0 : EuclideanPoint (n + 1) → 𝔸) t = 0 from rfl, boundaryL2_zero_fun]
  have hC := hin.unique h0
  rw [mem_hardyMinusBoundary_iff hn]
  exact ((hypersurfaceHilbertData D hn).cauchyPlus_eq_zero_iff).1 hC

/-- For `g ∈ H₂⁺(∂Ω)` the Cauchy integral `C[g]` has interior normal boundary value `g`. -/
theorem hasInnerBoundaryValue_of_mem_hardyPlusBoundary (hn : 2 ≤ n + 1) {g : HypersurfaceL2 D}
    (hg : g ∈ hardyPlusBoundary D) : HasInnerBoundaryValue D (hypersurfaceCauchyL2 D g) g := by
  have h := hasInnerBoundaryValue_hypersurfaceCauchyL2 hn g
  rwa [((hypersurfaceHilbertData D hn).mem_hardyPlus_iff_cauchyPlus).1
    ((hardyPlusBoundary_eq hn) ▸ hg)] at h

/-- For `g ∈ H₂⁻(∂Ω)` the function `−C[g]` has exterior normal boundary value `g`. -/
theorem hasOuterBoundaryValue_of_mem_hardyMinusBoundary (hn : 2 ≤ n + 1) {g : HypersurfaceL2 D}
    (hg : g ∈ hardyMinusBoundary D) :
    HasOuterBoundaryValue D (-hypersurfaceCauchyL2 D g) g := by
  have hc : ContinuousOn (cliffordCoordinates (hypersurfaceCauchyL2 D g)) (domainOuter D) :=
    ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainOuter D)).1 fun x hx =>
      smoothMonogenicOnNhd_hypersurfaceCauchyL2 D hn g x
        (notMem_domainBoundary_of_mem_domainOuter D hx)).1.continuousOn
  have h := (hasOuterBoundaryValue_hypersurfaceCauchyL2 hn g).neg
  rw [((hypersurfaceHilbertData D hn).mem_hardyMinus_iff_cauchyMinus).1
    ((hardyMinusBoundary_eq hn) ▸ hg), neg_neg] at h
  refine h.congr' ?_
  filter_upwards [eventually_memLp_outerTrace hc] with t ht
  rw [← neg_one_smul ℝ (boundaryL2 D _), ← boundaryL2_smul _ ht]
  congr 1

/-- **The identification of `H₂(Ω⁺)` with `H₂⁺(∂Ω)`** [BDeS08, §5, p. 8]: every `F ∈ H₂(Ω⁺)` is,
in `Ω⁺`, the Cauchy integral `C[g]` of exactly one `g ∈ H₂⁺(∂Ω)`, its interior normal boundary
value; conversely `C[g] ∈ H₂(Ω⁺)` for every `g` (`hypersurfaceCauchyL2_mem_hardyDomainInner`) with
boundary value `g` (`hasInnerBoundaryValue_of_mem_hardyPlusBoundary`). -/
theorem existsUnique_mem_hardyPlusBoundary_eqOn (hn : 2 ≤ n + 1)
    {F : EuclideanPoint (n + 1) → 𝔸} (hF : F ∈ hardyDomainInner D) :
    ∃! g, g ∈ hardyPlusBoundary D ∧ EqOn F (hypersurfaceCauchyL2 D g) (domainInner D) := by
  obtain ⟨hFm, h, hh⟩ := hF
  refine ⟨h, ⟨hh.mem_hardyPlusBoundary hn hFm, fun x hx => hh.eq_hypersurfaceCauchyL2 hFm hx⟩,
    fun g ⟨hg, hFg⟩ => ?_⟩
  have h1 := (hasInnerBoundaryValue_of_mem_hardyPlusBoundary hn hg).congr
    (fun x hx => (hFg hx).symm)
  exact h1.unique hh

/-- **The identification of `H₂(Ω⁻)` with `H₂⁻(∂Ω)`** [BDeS08, §5, p. 8]: every `F ∈ H₂(Ω⁻)` is,
in `Ω⁻`, the Cauchy integral `C[−g]` of exactly one `g ∈ H₂⁻(∂Ω)`, its exterior normal boundary
value. -/
theorem existsUnique_mem_hardyMinusBoundary_eqOn (hn : 2 ≤ n + 1)
    {F : EuclideanPoint (n + 1) → 𝔸} (hF : F ∈ hardyDomainOuter D) :
    ∃! g, g ∈ hardyMinusBoundary D ∧
      EqOn F (fun x => -hypersurfaceCauchyL2 D g x) (domainOuter D) := by
  obtain ⟨hFm, hFl, h, hh⟩ := hF
  refine ⟨h, ⟨hh.mem_hardyMinusBoundary hn hFm hFl,
    fun x hx => hh.eq_neg_hypersurfaceCauchyL2 hFm hFl hx⟩, fun g ⟨hg, hFg⟩ => ?_⟩
  have h1 := (hasOuterBoundaryValue_of_mem_hardyMinusBoundary hn hg).congr
    (fun x hx => (hFg hx).symm)
  exact h1.unique hh

/-- **No non-zero `h ∈ H₂⁺(∂Ω)ᗮ` is the interior boundary value of a monogenic function**
[BDeS08, p. 11]: such a boundary value lies in `H₂⁺(∂Ω)`. -/
theorem not_exists_hasInnerBoundaryValue_of_mem_orthogonal (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hardyPlusBoundary D)ᗮ) (h0 : h ≠ 0) :
    ¬∃ F, SmoothMonogenicOnNhd F (domainInner D) ∧ HasInnerBoundaryValue D F h := by
  rintro ⟨F, hF, hFh⟩
  exact h0 ((Submodule.mem_orthogonal' _ _).1 hh h (hFh.mem_hardyPlusBoundary hn hF) |>
    inner_self_eq_zero.1)

/-- **No non-zero `h ∈ H₂⁻(∂Ω)ᗮ` is the exterior boundary value of a monogenic function
vanishing at infinity** [BDeS08, p. 16]. -/
theorem not_exists_hasOuterBoundaryValue_of_mem_orthogonal (hn : 2 ≤ n + 1)
    {h : HypersurfaceL2 D} (hh : h ∈ (hardyMinusBoundary D)ᗮ) (h0 : h ≠ 0) :
    ¬∃ F, SmoothMonogenicOnNhd F (domainOuter D) ∧
      Tendsto (cliffordCoordinates F) (cocompact _) (𝓝 0) ∧ HasOuterBoundaryValue D F h := by
  rintro ⟨F, hF, hFl, hFh⟩
  exact h0 ((Submodule.mem_orthogonal' _ _).1 hh h (hFh.mem_hardyMinusBoundary hn hF hFl) |>
    inner_self_eq_zero.1)

end HardyDomain

/-! ## Uniform boundedness of the truncated Hilbert transforms -/

section Truncation

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔠" => cliffordCoordinatesEuclideanEquiv (n + 1)
local notation "𝔽" => EuclideanSpace ℝ (Finset (Fin (n + 1)))
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + 1))

/-- **The residual kernel of the truncation is of Poisson type**: for `0 < t ≤ t₀` and
`ξ, ζ ∈ ∂Ω`, `‖E(ζ − ξ + tν)ν(ζ) − 1_{‖ζ − ξ‖ > t} E(ζ − ξ)ν(ζ)‖ ≤ C t max(t, ‖ξ − ζ‖)^{−m}`. -/
theorem exists_norm_hypersurfaceCauchyKernel_trunc_le : ∃ t₀ C : ℝ, 0 < t₀ ∧ 0 ≤ C ∧
    ∀ t, 0 < t → t ≤ t₀ → ∀ ξ ∈ D.boundary, ∀ ζ ∈ D.boundary,
      ‖hypersurfaceCauchyKernel D (𝔢 (ξ - t • D.normal ξ)) ζ -
        {ζ | t < ‖ζ - ξ‖}.indicator (hypersurfaceCauchyKernel D (𝔢 ξ)) ζ‖ ≤
        C * (t * (max t ‖ξ - ζ‖) ^ (-((n + 1 : ℕ) : ℝ))) := by
  have hK := isBoundaryKernel_hypersurfaceCauchyKernel D
  obtain ⟨t₀, ht₀, c, hc, hsep⟩ := D.exists_normal_offset_separation
  set p : ℝ := ((n + 1 : ℕ) : ℝ)
  have hp : 1 ≤ p := by simp [p]
  set c' := min c 1
  have hc' : 0 < c' := lt_min hc one_pos
  have hc'1 : c' ≤ 1 := min_le_right _ _
  set A := cauchyKernelConst n
  have hA : 0 ≤ A := cauchyKernelConst_nonneg n
  have hcp1 : 1 ≤ c' ^ (-p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc' hc'1 (by linarith)
  refine ⟨t₀, 4 * A * c' ^ (-p), ht₀, by positivity, fun t ht htt ξ hξ ζ hζ => ?_⟩
  set r := max t ‖ξ - ζ‖
  have hr : 0 < r := lt_of_lt_of_le ht (le_max_left _ _)
  set x := ξ - t • D.normal ξ
  have hν := D.norm_normal_of_mem_boundary hξ
  have hx : c' * r ≤ ‖ζ - x‖ := by
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hr.le).trans (hsep ξ hξ ζ hζ t ht htt).1
  have hcr : 0 < c' * r := mul_pos hc' hr
  have hxξ : ‖x - ξ‖ = t := by
    have : x - ξ = -(t • D.normal ξ) := by simp only [x]; abel
    rw [this, norm_neg, norm_smul, hν, mul_one, Real.norm_of_nonneg ht.le]
  have hpow : (c' * r) ^ (-p) = c' ^ (-p) * r ^ (-p) := Real.mul_rpow hc'.le hr.le
  have hrp : 0 < r ^ (-p) := Real.rpow_pos_of_pos hr _
  have hcp : 0 < c' ^ (-p) := Real.rpow_pos_of_pos hc' _
  by_cases hcase : 2 * t ≤ ‖ζ - ξ‖
  · have hlt : t < ‖ζ - ξ‖ := by linarith
    rw [indicator_of_mem (show ζ ∈ {ζ | t < ‖ζ - ξ‖} from hlt)]
    have h2 : 2 * ‖x - ξ‖ ≤ ‖ζ - ξ‖ := by rw [hxξ]; exact hcase
    refine (hK.norm_sub_le x ξ ζ h2).trans ?_
    have hrr : r = ‖ζ - ξ‖ := by
      rw [norm_sub_rev ζ ξ]; exact max_eq_right (by rw [norm_sub_rev]; linarith)
    rw [hxξ, ← hrr]
    calc A * t * r ^ (-p) = A * 1 * (t * r ^ (-p)) := by ring
      _ ≤ 4 * A * c' ^ (-p) * (t * r ^ (-p)) := by gcongr; nlinarith
  · push Not at hcase
    have hr2 : r ≤ 2 * t := max_le (by linarith) (by rw [norm_sub_rev]; exact hcase.le)
    have hζx : ζ ≠ x := fun h => by rw [h, sub_self, norm_zero] at hx; linarith
    have e1 : ‖hypersurfaceCauchyKernel D (𝔢 x) ζ‖ ≤ A * (c' ^ (-p) * (2 * t * r ^ (-p))) := by
      refine (hK.norm_le x ζ hζx).trans ?_
      have h1 : ‖ζ - x‖ ^ (1 - p) ≤ (c' * r) ^ (1 - p) :=
        Real.rpow_le_rpow_of_nonpos hcr hx (by linarith)
      rw [rpow_one_sub_eq_mul hcr, hpow] at h1
      have h3 : c' * r * (c' ^ (-p) * r ^ (-p)) ≤ c' ^ (-p) * (2 * t * r ^ (-p)) := by
        have : c' * r ≤ 2 * t := by nlinarith
        calc c' * r * (c' ^ (-p) * r ^ (-p)) = c' ^ (-p) * (c' * r * r ^ (-p)) := by ring
          _ ≤ c' ^ (-p) * (2 * t * r ^ (-p)) := by gcongr
      exact mul_le_mul_of_nonneg_left (h1.trans h3) hA
    have e2 : ‖{ζ | t < ‖ζ - ξ‖}.indicator (hypersurfaceCauchyKernel D (𝔢 ξ)) ζ‖ ≤
        A * (c' ^ (-p) * (2 * t * r ^ (-p))) := by
      by_cases hin : t < ‖ζ - ξ‖
      · rw [indicator_of_mem (show ζ ∈ {ζ | t < ‖ζ - ξ‖} from hin)]
        have hζξ : ζ ≠ ξ := fun h => by rw [h, sub_self, norm_zero] at hin; linarith
        refine (hK.norm_le ξ ζ hζξ).trans ?_
        have hrr : r = ‖ζ - ξ‖ := by
          rw [norm_sub_rev ζ ξ]; exact max_eq_right (by rw [norm_sub_rev]; exact hin.le)
        rw [← hrr, rpow_one_sub_eq_mul hr]
        refine mul_le_mul_of_nonneg_left ?_ hA
        calc r * r ^ (-p) ≤ 2 * t * r ^ (-p) := by gcongr
          _ = 1 * (2 * t * r ^ (-p)) := by ring
          _ ≤ c' ^ (-p) * (2 * t * r ^ (-p)) := by gcongr
      · rw [indicator_of_notMem (show ζ ∉ {ζ | t < ‖ζ - ξ‖} from hin), norm_zero]
        positivity
    calc _ ≤ ‖hypersurfaceCauchyKernel D (𝔢 x) ζ‖ +
          ‖{ζ | t < ‖ζ - ξ‖}.indicator (hypersurfaceCauchyKernel D (𝔢 ξ)) ζ‖ := norm_sub_le _ _
      _ ≤ A * (c' ^ (-p) * (2 * t * r ^ (-p))) + A * (c' ^ (-p) * (2 * t * r ^ (-p))) :=
          add_le_add e1 e2
      _ = 4 * A * c' ^ (-p) * (t * r ^ (-p)) := by ring

/-- **The residual kernel** `E(ζ − ξ + tν(ξ)) ν(ζ) − 1_{‖ζ − ξ‖ > t} E(ζ − ξ) ν(ζ)` of the
truncation on `∂Ω × ∂Ω` (`0` elsewhere), as an operator on the Euclidean coordinates. -/
def cauchyTruncKernel (t : ℝ) (ξ ζ : 𝔼) : 𝔽 →L[ℝ] 𝔽 :=
  (D.boundary ×ˢ D.boundary).indicator (fun q => leftMulE2 (n := n)
    (hypersurfaceCauchyKernel D (𝔢 (q.1 - t • D.normal q.1)) q.2 -
      {q : 𝔼 × 𝔼 | t < ‖q.2 - q.1‖}.indicator
        (fun q => hypersurfaceCauchyKernel D (𝔢 q.1) q.2) q)) (ξ, ζ)

/-- The residual kernel is measurable. -/
theorem measurable_cauchyTruncKernel (t : ℝ) :
    Measurable (Function.uncurry (cauchyTruncKernel D t)) := by
  have hν : Measurable D.normal :=
    (D.continuous_gradient.measurable.norm.inv).smul D.continuous_gradient.measurable
  have hK := measurable_hypersurfaceCauchyKernel D
  have hm1 : Measurable fun q : 𝔼 × 𝔼 => (q.1 - t • D.normal q.1, q.2) :=
    (measurable_fst.sub ((hν.comp measurable_fst).const_smul t)).prodMk measurable_snd
  have h1 : Measurable fun q : 𝔼 × 𝔼 =>
      hypersurfaceCauchyKernel D (𝔢 (q.1 - t • D.normal q.1)) q.2 := by
    have h := hK.comp hm1
    exact h
  have hS' : MeasurableSet {q : 𝔼 × 𝔼 | t < ‖q.2 - q.1‖} :=
    measurableSet_lt measurable_const (measurable_snd.sub measurable_fst).norm
  have h2 := hK.indicator hS'
  have hS : MeasurableSet (D.boundary ×ˢ D.boundary) :=
    D.isClosed_boundary.measurableSet.prod D.isClosed_boundary.measurableSet
  have h3 : Measurable fun q : 𝔼 × 𝔼 => leftMulE2 (n := n)
      (hypersurfaceCauchyKernel D (𝔢 (q.1 - t • D.normal q.1)) q.2 -
        {q : 𝔼 × 𝔼 | t < ‖q.2 - q.1‖}.indicator
          (fun q => hypersurfaceCauchyKernel D (𝔢 q.1) q.2) q) :=
    (leftMulE2 (n := n)).continuous.measurable.comp (h1.sub h2)
  have heq : Function.uncurry (cauchyTruncKernel D t) = (D.boundary ×ˢ D.boundary).indicator
      (fun q : 𝔼 × 𝔼 => leftMulE2 (n := n)
        (hypersurfaceCauchyKernel D (𝔢 (q.1 - t • D.normal q.1)) q.2 -
          {q : 𝔼 × 𝔼 | t < ‖q.2 - q.1‖}.indicator
            (fun q => hypersurfaceCauchyKernel D (𝔢 q.1) q.2) q)) := by
    funext ⟨ξ, ζ⟩
    rfl
  rw [heq]
  exact h3.indicator hS

/-- The pointwise form of the indicator inside the residual kernel. -/
theorem indicator_prod_eq (t : ℝ) (ξ ζ : 𝔼) :
    {q : 𝔼 × 𝔼 | t < ‖q.2 - q.1‖}.indicator (fun q => hypersurfaceCauchyKernel D (𝔢 q.1) q.2)
      (ξ, ζ) = {ζ | t < ‖ζ - ξ‖}.indicator (hypersurfaceCauchyKernel D (𝔢 ξ)) ζ := by
  by_cases h : t < ‖ζ - ξ‖
  · rw [indicator_of_mem (show (ξ, ζ) ∈ {q : 𝔼 × 𝔼 | t < ‖q.2 - q.1‖} from h),
      indicator_of_mem (show ζ ∈ {ζ | t < ‖ζ - ξ‖} from h)]
  · rw [indicator_of_notMem (show (ξ, ζ) ∉ {q : 𝔼 × 𝔼 | t < ‖q.2 - q.1‖} from h),
      indicator_of_notMem (show ζ ∉ {ζ | t < ‖ζ - ξ‖} from h)]

/-- **The Schur bounds of the residual kernels**, uniformly in `0 < t ≤ t₀`. -/
theorem exists_schur_bounds_cauchyTruncKernel : ∃ (t₀ : ℝ) (A : ℝ≥0), 0 < t₀ ∧
    ∀ t, 0 < t → t ≤ t₀ →
      (∀ ξ, ∫⁻ ζ, ‖cauchyTruncKernel D t ξ ζ‖ₑ ∂D.surfaceMeasure ≤ A) ∧
        ∀ ζ, ∫⁻ ξ, ‖cauchyTruncKernel D t ξ ζ‖ₑ ∂D.surfaceMeasure ≤ A := by
  obtain ⟨t₀, C, ht₀, hC, htr⟩ := exists_norm_hypersurfaceCauchyKernel_trunc_le D
  obtain ⟨A, hA0, hA⟩ := exists_lintegral_mul_max_rpow_le D
  refine ⟨t₀, (‖leftMulE2 (n := n)‖ * C * A).toNNReal, ht₀, fun t ht htt => ?_⟩
  refine schur_bounds_of_le_mul_max_rpow D hA (by positivity) ht fun ξ ζ => ?_
  by_cases hq : (ξ, ζ) ∈ D.boundary ×ˢ D.boundary
  · rw [cauchyTruncKernel, indicator_of_mem hq, mul_assoc]
    refine ((leftMulE2 (n := n)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [indicator_prod_eq]
    exact htr t ht htt ξ hq.1 ζ hq.2
  · rw [cauchyTruncKernel, indicator_of_notMem hq, norm_zero]
    have : 0 ≤ t * (max t ‖ξ - ζ‖) ^ (-((n + 1 : ℕ) : ℝ)) := by positivity
    positivity

/-- **The truncated Hilbert transform of an `L²` density**
`H_t f(ξ) = 2 ∫_{‖ζ − ξ‖ > t} E(ζ − ξ) ν(ζ) f(ζ) dσ(ζ)`, as a class in `L²(∂Ω)`. -/
def hypersurfaceHilbertTruncL2 (f : HypersurfaceL2 D) (t : ℝ) : HypersurfaceL2 D :=
  boundaryL2 D fun ξ => (2 : ℝ) • hypersurfaceCauchyTrunc D (fun ζ => (κ).symm (f ζ)) ξ t

variable {D}

/-- The truncated Cauchy integral of an `L²` density through the operator kernel. -/
theorem cliffordEuclideanCoord_hypersurfaceCauchyTrunc_eq (f : HypersurfaceL2 D) (ξ : 𝔼)
    {t : ℝ} (ht : 0 < t) :
    κ (hypersurfaceCauchyTrunc D (fun ζ => (κ).symm (f ζ)) ξ t) =
      𝔠 (∫ ζ, {ζ | t < ‖ζ - ξ‖}.indicator (cauchyKernelOp D (𝔢 ξ)) ζ (f ζ)
        ∂D.surfaceMeasure) ∧
    Integrable (fun ζ => {ζ | t < ‖ζ - ξ‖}.indicator (cauchyKernelOp D (𝔢 ξ)) ζ (f ζ))
      D.surfaceMeasure := by
  have hK := isBoundaryKernel_hypersurfaceCauchyKernel D
  set p : ℝ := ((n + 1 : ℕ) : ℝ)
  have hS : MeasurableSet {ζ : 𝔼 | t < ‖ζ - ξ‖} := measurableSet_lt_norm_sub ξ t
  have hm : AEStronglyMeasurable ({ζ | t < ‖ζ - ξ‖}.indicator (cauchyKernelOp D (𝔢 ξ)))
      D.surfaceMeasure := (aestronglyMeasurable_cauchyKernelOp D _).indicator hS
  have hb : ∀ᵐ ζ ∂D.surfaceMeasure, ‖{ζ | t < ‖ζ - ξ‖}.indicator (cauchyKernelOp D (𝔢 ξ)) ζ‖ ≤
      ‖leftMulL2 (n := n)‖ * (cauchyKernelConst n * t ^ (1 - p)) := by
    refine Eventually.of_forall fun ζ => ?_
    by_cases h : t < ‖ζ - ξ‖
    · rw [indicator_of_mem (show ζ ∈ {ζ | t < ‖ζ - ξ‖} from h), cauchyKernelOp]
      refine ((leftMulL2 (n := n)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      have hζξ : ζ ≠ ξ := fun h' => by rw [h', sub_self, norm_zero] at h; linarith
      refine (hK.norm_le ξ ζ hζξ).trans (mul_le_mul_of_nonneg_left ?_ hK.nonneg)
      exact Real.rpow_le_rpow_of_nonpos ht h.le (by simp)
    · rw [indicator_of_notMem (show ζ ∉ {ζ | t < ‖ζ - ξ‖} from h), norm_zero]
      have := cauchyKernelConst_nonneg n
      positivity
  have hi := integrable_clm_apply_of_memLp hm hb (Lp.memLp f)
  refine ⟨?_, hi⟩
  rw [cliffordEuclideanCoord_apply, coord_hypersurfaceCauchyTrunc_eq,
    ← integral_indicator hS]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  by_cases h : t < ‖ζ - ξ‖
  · simp only [indicator_of_mem (show ζ ∈ {ζ | t < ‖ζ - ξ‖} from h), cauchyKernelOp,
      leftMulL2_apply, coord_cliffordEuclideanCoord_symm]
  · simp only [indicator_of_notMem (show ζ ∉ {ζ | t < ‖ζ - ξ‖} from h), zero_apply]

/-- **The inner trace minus the truncation is a Schur integral**: on `∂Ω`,
`κ(C[f](ξ − tν)) − κ(C_t f(ξ)) = ∫ R_t(ξ, ζ) f(ζ) dσ(ζ)`. -/
theorem cliffordEuclideanCoord_innerTrace_sub_trunc {t : ℝ} (ht : 0 < t) {ξ : 𝔼}
    (h₁ : 𝔢 (ξ - t • D.normal ξ) ∉ domainBoundary D) (hξ : ξ ∈ D.boundary)
    (f : HypersurfaceL2 D) :
    κ (innerTrace D (hypersurfaceCauchyL2 D f) t ξ) -
        κ (hypersurfaceCauchyTrunc D (fun ζ => (κ).symm (f ζ)) ξ t) =
      schurIntegral D.surfaceMeasure (cauchyTruncKernel D t) f ξ := by
  obtain ⟨M₁, hM₁⟩ := exists_norm_cauchyKernelOp_le D h₁
  have i₁ := integrable_clm_apply_of_memLp (aestronglyMeasurable_cauchyKernelOp D _) hM₁
    (Lp.memLp f)
  obtain ⟨e₂, i₂⟩ := cliffordEuclideanCoord_hypersurfaceCauchyTrunc_eq f ξ ht
  rw [e₂, innerTrace, cliffordEuclideanCoord_apply, ← cliffordCoordinates_apply,
    coord_hypersurfaceCauchyL2, ← (𝔠).map_sub, ← integral_sub i₁ i₂,
    ← ContinuousLinearEquiv.integral_comp_comm, schurIntegral]
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [cauchyTruncKernel, indicator_of_mem (mk_mem_prod hξ hζ), indicator_prod_eq]
  by_cases h : t < ‖ζ - ξ‖
  · simp only [indicator_of_mem (show ζ ∈ {ζ | t < ‖ζ - ξ‖} from h), leftMulE2_apply,
      cauchyKernelOp, leftMulL2_apply, map_sub, sub_apply]
  · simp only [indicator_of_notMem (show ζ ∉ {ζ | t < ‖ζ - ξ‖} from h), leftMulE2_apply,
      cauchyKernelOp, leftMulL2_apply, sub_zero, zero_apply]

/-- **The truncated Hilbert transforms are uniformly bounded on `L²(∂Ω)`** [BDeS08, §5]: there
are `t₀ > 0` and `C` with `‖H_t f‖ ≤ C ‖f‖` for all `0 < t ≤ t₀` and `f ∈ L²(∂Ω)`;
`H_t = 2 T_t − 2 R_t` with `T_t f(ξ) = C[f](ξ − tν(ξ))` uniformly bounded
(`exists_norm_boundaryL2_trace_le`) and `R_t` a uniformly Schur-bounded residual. -/
theorem exists_norm_hypersurfaceHilbertTruncL2_le (hn : 2 ≤ n + 1) : ∃ t₀ C : ℝ, 0 < t₀ ∧
    ∀ t, 0 < t → t ≤ t₀ → ∀ f : HypersurfaceL2 D,
      MemLp (fun ξ => κ ((2 : ℝ) • hypersurfaceCauchyTrunc D (fun ζ => (κ).symm (f ζ)) ξ t)) 2
        D.surfaceMeasure ∧
      ‖hypersurfaceHilbertTruncL2 D f t‖ ≤ C * ‖f‖ := by
  obtain ⟨t₁, C₁, ht₁, hC₁⟩ := exists_norm_boundaryL2_trace_le (D := D) hn
  obtain ⟨t₂, A, ht₂, hA⟩ := exists_schur_bounds_cauchyTruncKernel D
  obtain ⟨t₃, ht₃, hoff⟩ := exists_offset_mem_domain (D := D)
  refine ⟨min t₁ (min t₂ t₃), 2 * (C₁ + A), lt_min ht₁ (lt_min ht₂ ht₃),
    fun t ht htt f => ?_⟩
  have ht1 : t ≤ t₁ := htt.trans (min_le_left _ _)
  have ht2 : t ≤ t₂ := htt.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht3 : t ≤ t₃ := htt.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨h1, h2⟩ := hA t ht ht2
  have hk := (measurable_cauchyTruncKernel D t).aestronglyMeasurable
    (μ := D.surfaceMeasure.prod D.surfaceMeasure)
  have hS := memLp_schurIntegral hk h1 h2 (Lp.memLp f)
  have hTc : ContinuousOn (cliffordCoordinates (hypersurfaceCauchyL2 D f)) (domainInner D) :=
    ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1 fun x hx =>
      smoothMonogenicOnNhd_hypersurfaceCauchyL2 D hn f x
        (notMem_domainBoundary_of_mem_domainInner D hx)).1.continuousOn
  have hT : MemLp (fun ξ => κ (innerTrace D (hypersurfaceCauchyL2 D f) t ξ)) 2
      D.surfaceMeasure := by
    refine memLp_of_continuousOn (hTc.comp ((𝔢).continuous.comp_continuousOn
      (continuousOn_offset (-t) |>.congr fun ξ _ => ?_)) fun ξ hξ => ?_)
    · simp only [neg_smul, sub_eq_add_neg]
    · exact (hoff ξ hξ t ht ht3).1
  have hae : (fun ξ => κ ((2 : ℝ) • hypersurfaceCauchyTrunc D (fun ζ => (κ).symm (f ζ)) ξ t))
      =ᵐ[D.surfaceMeasure] fun ξ => (2 : ℝ) • (κ (innerTrace D (hypersurfaceCauchyL2 D f) t ξ) -
        schurIntegral D.surfaceMeasure (cauchyTruncKernel D t) f ξ) := by
    filter_upwards [D.ae_mem_boundary] with ξ hξ
    rw [← cliffordEuclideanCoord_innerTrace_sub_trunc ht
      (notMem_domainBoundary_of_mem_domainInner D (hoff ξ hξ t ht ht3).1) hξ f, sub_sub_cancel,
      map_smul]
  have hm : MemLp (fun ξ => κ ((2 : ℝ) • hypersurfaceCauchyTrunc D (fun ζ => (κ).symm (f ζ))
      ξ t)) 2 D.surfaceMeasure := ((hT.sub hS).const_smul (2 : ℝ)).ae_eq hae.symm
  refine ⟨hm, ?_⟩
  have heq : hypersurfaceHilbertTruncL2 D f t =
      (2 : ℝ) • (boundaryL2 D (innerTrace D (hypersurfaceCauchyL2 D f) t) - hS.toLp _) := by
    refine Lp.ext ?_
    filter_upwards [boundaryL2_ae_eq hm, Lp.coeFn_smul (2 : ℝ)
      (boundaryL2 D (innerTrace D (hypersurfaceCauchyL2 D f) t) - hS.toLp _),
      Lp.coeFn_sub (boundaryL2 D (innerTrace D (hypersurfaceCauchyL2 D f) t)) (hS.toLp _),
      boundaryL2_ae_eq hT, hS.coeFn_toLp, hae] with ξ e1 e2 e3 e4 e5 e6
    rw [hypersurfaceHilbertTruncL2, e1, e2, Pi.smul_apply, e3, Pi.sub_apply, e4, e5, e6]
  have hSn : ‖hS.toLp _‖ ≤ A * ‖f‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    have he := eLpNorm_schurIntegral_le hk h1 h2 (Lp.aestronglyMeasurable f)
    have hfin : (A : ℝ≥0∞) * eLpNorm f 2 D.surfaceMeasure ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_lt_top f).ne
    calc _ ≤ ((A : ℝ≥0∞) * eLpNorm f 2 D.surfaceMeasure).toReal := ENNReal.toReal_mono hfin he
      _ = A * (eLpNorm f 2 D.surfaceMeasure).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.coe_toReal]
  rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (by norm_num)
  have := (hC₁ t ht ht1 f).1
  calc _ ≤ C₁ * ‖f‖ + A * ‖f‖ := add_le_add this hSn
    _ = (C₁ + A) * ‖f‖ := by ring

end Truncation

/-! ## The Hilbert transform as the `L²` principal value -/

section PrincipalValue

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔠" => cliffordCoordinatesEuclideanEquiv (n + 1)

/-- The truncated Cauchy integral depends only on the `σ`-class of the density. -/
theorem hypersurfaceCauchyTrunc_congr_ae
    {u v : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (h : ∀ᵐ ζ ∂D.surfaceMeasure, u ζ = v ζ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    hypersurfaceCauchyTrunc D u ξ t = hypersurfaceCauchyTrunc D v ξ t := by
  unfold hypersurfaceCauchyTrunc
  congr 1
  refine setIntegral_congr_ae (measurableSet_lt_norm_sub ξ t) ?_
  filter_upwards [h] with ζ hζ _
  rw [hζ]

/-- The truncations are linear on `L²(∂Ω)`. -/
theorem hypersurfaceHilbertTruncL2_sub (hn : 2 ≤ n + 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a b : HypersurfaceL2 D, hypersurfaceHilbertTruncL2 D (a - b) t =
      hypersurfaceHilbertTruncL2 D a t - hypersurfaceHilbertTruncL2 D b t := by
  obtain ⟨t₀, C, ht₀, hC⟩ := exists_norm_hypersurfaceHilbertTruncL2_le (D := D) hn
  filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht a b
  unfold hypersurfaceHilbertTruncL2
  rw [← boundaryL2_sub (hC t ht.1 ht.2 a).1 (hC t ht.1 ht.2 b).1]
  refine boundaryL2_congr fun ξ _ => ?_
  apply (κ).injective
  obtain ⟨ea, ia⟩ := cliffordEuclideanCoord_hypersurfaceCauchyTrunc_eq a ξ ht.1
  obtain ⟨eb, ib⟩ := cliffordEuclideanCoord_hypersurfaceCauchyTrunc_eq b ξ ht.1
  obtain ⟨eab, -⟩ := cliffordEuclideanCoord_hypersurfaceCauchyTrunc_eq (a - b) ξ ht.1
  rw [map_smul, map_sub, map_smul, map_smul, eab, ea, eb, ← smul_sub, ← (𝔠).map_sub,
    ← integral_sub ia ib]
  congr 2
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub a b] with ζ hζ
  rw [hζ, Pi.sub_apply, map_sub]

/-- **The truncations converge to the Hilbert transform on Lipschitz densities** in `L²(∂Ω)`:
pointwise convergence (`tendsto_two_smul_hypersurfaceCauchyTrunc`) with the uniform bound of the
truncations (`exists_norm_hypersurfaceCauchyTrunc_le`). -/
theorem tendsto_hypersurfaceHilbertTruncL2_boundaryL2 (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) :
    Tendsto (fun t => hypersurfaceHilbertTruncL2 D (boundaryL2 D u) t) (𝓝[>] 0)
      (𝓝 (boundaryL2 D (hypersurfaceHilbert D u))) := by
  have hum := memLp_of_mem_lipschitzSubmodule hu
  obtain ⟨L, hL⟩ := hu
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_mem_lipschitzSubmodule ⟨L, hL⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_hypersurfaceCauchyTrunc_le D hn
  obtain ⟨MH, hMH⟩ := D.isCompact_boundary.exists_bound_of_continuousOn
    (continuousOn_coord_hypersurfaceHilbert D hn hL)
  obtain ⟨t₀, C', ht₀, hC'⟩ := exists_norm_hypersurfaceHilbertTruncL2_le (D := D) hn
  have hrep : ∀ ξ t, hypersurfaceCauchyTrunc D (fun ζ => (κ).symm (boundaryL2 D u ζ)) ξ t =
      hypersurfaceCauchyTrunc D u ξ t := fun ξ t => hypersurfaceCauchyTrunc_congr_ae
    ((boundaryL2_ae_eq hum).mono fun ζ hζ => by rw [hζ, LinearEquiv.symm_apply_apply]) ξ t
  have hK : ∀ a : EuclideanCliffordAlgebra (n + 1), ‖κ a‖ ≤ Real.sqrt (2 ^ (n + 1)) * ‖𝔈 a‖ :=
    fun a => norm_cliffordCoordinatesEuclideanEquiv_le _
  set B := Real.sqrt (2 ^ (n + 1)) * max (2 * (C * (M + L))) MH
  unfold hypersurfaceHilbertTruncL2
  simp only [hrep]
  refine tendsto_boundaryL2_of_tendsto (M := B) ?_ (memLp_hypersurfaceHilbert hn ⟨L, hL⟩) ?_ ?_ ?_
  · filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht
    have := (hC' t ht.1 ht.2 (boundaryL2 D u)).1
    simpa only [hrep] using this
  · filter_upwards [self_mem_nhdsWithin] with t ht ξ hξ
    refine (hK _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [map_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (hC u L M hL hM ξ hξ t ht) (by norm_num)).trans
      (le_max_left _ _)
  · exact fun ξ hξ => (hK _).trans (mul_le_mul_of_nonneg_left
      ((hMH ξ hξ).trans (le_max_right _ _)) (Real.sqrt_nonneg _))
  · intro ξ hξ
    have h := tendsto_two_smul_hypersurfaceCauchyTrunc D hn hL hξ
    have h' := ((𝔠).continuous.tendsto _).comp h
    refine h'.congr fun t => ?_
    simp only [Function.comp_apply, cliffordEuclideanCoord_apply, map_smul]

/-- **The Hilbert transform on `L²(∂Ω)` is the `L²` principal value**: for every
`f ∈ L²(∂Ω)`, `2 ∫_{‖ζ − ξ‖ > t} E(ζ − ξ) ν(ζ) f(ζ) dσ(ζ) → H[f]` in `L²(∂Ω)` as `t → 0+`; from the
Lipschitz case on the dense class with the uniform bound of the truncations. -/
theorem tendsto_hypersurfaceHilbertTruncL2 (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    Tendsto (fun t => hypersurfaceHilbertTruncL2 D f t) (𝓝[>] 0)
      (𝓝 (hypersurfaceHilbertL2 D hn f)) := by
  obtain ⟨t₀, C, ht₀, hC⟩ := exists_norm_hypersurfaceHilbertTruncL2_le (D := D) hn
  refine tendsto_clm_of_mem_closure (T := fun t a => hypersurfaceHilbertTruncL2 D a t) (A := C)
    (hypersurfaceHilbertTruncL2_sub hn) ?_ ?_ (denseRange_cauchyClassL2 D f)
  · filter_upwards [Ioc_mem_nhdsGT ht₀] with t ht a
    exact (hC t ht.1 ht.2 a).2
  · rintro _ ⟨u, rfl⟩
    have hu := cauchyClass_le_lipschitzSubmodule u.2
    rw [cauchyClassL2_apply, hypersurfaceHilbertL2_boundaryL2 hn hu]
    exact tendsto_hypersurfaceHilbertTruncL2_boundaryL2 hn hu

end PrincipalValue

end CliffordAnalysis
