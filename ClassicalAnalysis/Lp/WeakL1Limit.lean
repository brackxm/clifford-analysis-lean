/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Lp.WeakLpLimit
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Weak limits in `L¹` of families dominated by weakly convergent ones

On a compact metric space with a finite Borel measure `μ`, a family `(g_{i,k})` of real functions,
`k` in any index type, dominated by integrable `K_i ≥ 0` (`|g_{i,k}| ≤ K_i`) whose integrals against
bounded continuous functions converge along a filter to those of an integrable `k₀`, has along an
ultrafilter finer than that filter a limit `h_k ∈ L¹(μ)` against bounded continuous functions:
`∫ ψ g_{i,k} dμ → ∫ ψ h_k dμ` (`exists_ultrafilter_tendsto_integral_mul_of_abs_le`). Bounded sets
of `L¹` are not weakly compact; the domination keeps the limit absolutely continuous.

## The argument

The finite measures `g_{i,k}^± μ` have masses at most `∫ K_i`, eventually bounded, so have a
cluster point `ν_{k,±}` along an ultrafilter, as in `ClassicalAnalysis/Lp/WeakLpLimit.lean`. Testing
with `ψ ≥ 0` gives `∫ ψ dν_{k,±} ≤ ∫ ψ |k₀| dμ`, so on closed sets `ν_{k,±} ≤ |k₀| μ`
(`measure_le_of_lintegral_le`, through thickened indicators), and by inner regularity
`ν_{k,±} ≪ |k₀| μ ≪ μ` (`absolutelyContinuous_of_lintegral_le`); a finite measure has an integrable
density, and `h_k` is the difference of the two densities.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ClassicalAnalysis

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]

section Compare

variable {ν ρ : Measure X} [IsFiniteMeasure ν] [IsFiniteMeasure ρ]

/-- **Comparison on closed sets**: `∫ ψ dν ≤ ∫ ψ dρ` for bounded continuous `ψ ≥ 0` gives
`ν(F) ≤ ρ(F)` for closed `F`. -/
theorem measure_le_of_lintegral_le (h : ∀ ψ : X →ᵇ ℝ≥0, ∫⁻ x, ψ x ∂ν ≤ ∫⁻ x, ψ x ∂ρ)
    {F : Set X} (hF : IsClosed F) : ν F ≤ ρ F := by
  set δs : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have δs_pos : ∀ n, 0 < δs n := fun n => by positivity
  have δs_lim : Tendsto δs atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto_of_tendsto' (tendsto_lintegral_thickenedIndicator_of_isClosed ν hF δs_pos
    δs_lim) (tendsto_lintegral_thickenedIndicator_of_isClosed ρ hF δs_pos δs_lim) fun n => h _

/-- **Absolute continuity**: under the same comparison, `ν ≪ ρ`, by inner regularity for closed
sets. -/
theorem absolutelyContinuous_of_lintegral_le
    (h : ∀ ψ : X →ᵇ ℝ≥0, ∫⁻ x, ψ x ∂ν ≤ ∫⁻ x, ψ x ∂ρ) : ν ≪ ρ := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hρs => ?_
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  have hε' : (ε : ℝ≥0∞) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨F, hFs, hFc, hF⟩ := hs.exists_isClosed_lt_add (μ := ν) (measure_ne_top ν s) hε'
  have h0 : ν F = 0 :=
    le_antisymm ((measure_le_of_lintegral_le h hFc).trans (measure_mono_null hFs hρs).le) zero_le
  rw [h0, zero_add] at hF
  rw [zero_add]; exact hF.le

end Compare

omit [MeasurableSpace X] [BorelSpace X] in
/-- A bounded continuous `ψ ≥ 0` is bounded as a real function. -/
theorem exists_norm_coe_le (ψ : X →ᵇ ℝ≥0) : ∃ c : ℝ, ∀ x, ‖(ψ x : ℝ)‖ ≤ c := by
  obtain ⟨r, hr⟩ := ψ.isBounded_range.subset_closedBall 0
  refine ⟨r, fun x => ?_⟩
  have h := hr ⟨x, rfl⟩
  rw [Metric.mem_closedBall, NNReal.dist_eq] at h
  simpa using h

/-- `ψ g` is integrable for `g` integrable and `ψ ≥ 0` bounded continuous. -/
theorem integrable_coe_bcf_mul {μ : Measure X} {g : X → ℝ} (hg : Integrable g μ)
    (ψ : X →ᵇ ℝ≥0) : Integrable (fun x => (ψ x : ℝ) * g x) μ := by
  obtain ⟨c, hc⟩ := exists_norm_coe_le ψ
  exact hg.bdd_mul (c := c) (NNReal.continuous_coe.comp ψ.continuous).aestronglyMeasurable
    (Eventually.of_forall hc)

variable {μ : Measure X} [IsFiniteMeasure μ]

/-- The finite measure `g⁺ μ` of an integrable `g`. -/
def integrablePosPartMeasure {g : X → ℝ} (hg : Integrable g μ) : FiniteMeasure X :=
  ⟨μ.withDensity fun x => ENNReal.ofReal (g x), isFiniteMeasure_withDensity_ofReal hg.2⟩

omit [PseudoMetricSpace X] [BorelSpace X] [IsFiniteMeasure μ] in
theorem integrablePosPartMeasure_apply {g : X → ℝ} (hg : Integrable g μ) :
    (integrablePosPartMeasure hg : Measure X) = μ.withDensity fun x => ENNReal.ofReal (g x) :=
  rfl

omit [BorelSpace X] [IsFiniteMeasure μ] in
theorem integral_integrablePosPartMeasure {g : X → ℝ} (hg : Integrable g μ) (ψ : X →ᵇ ℝ) :
    ∫ x, ψ x ∂(integrablePosPartMeasure hg : Measure X) = ∫ x, max (g x) 0 * ψ x ∂μ := by
  rw [integrablePosPartMeasure_apply, integral_withDensity_eq_integral_toReal_smul₀
    (f := fun x => ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp_aemeasurable
      hg.aemeasurable) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

omit [IsFiniteMeasure μ] in
/-- `∫ ψ g⁺ ≤ ∫ ψ K` for `|g| ≤ K`, `ψ ≥ 0`. -/
theorem lintegral_integrablePosPartMeasure_le {g K : X → ℝ} (hg : Integrable g μ)
    (hK : Integrable K μ) (hgK : ∀ x, |g x| ≤ K x) (ψ : X →ᵇ ℝ≥0) :
    ∫⁻ x, ψ x ∂(integrablePosPartMeasure hg : Measure X) ≤
      ENNReal.ofReal (∫ x, (ψ x : ℝ) * K x ∂μ) := by
  have hK0 : ∀ x, 0 ≤ K x := fun x => (abs_nonneg _).trans (hgK x)
  rw [integrablePosPartMeasure_apply, lintegral_withDensity_eq_lintegral_mul₀
    (f := fun x => ENNReal.ofReal (g x)) hg.aemeasurable.ennreal_ofReal (by fun_prop),
    ofReal_integral_eq_lintegral_ofReal]
  · refine lintegral_mono fun x => ?_
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, mul_comm]
    gcongr
    exact (le_abs_self _).trans (hgK x)
  · exact integrable_coe_bcf_mul hK ψ
  · exact Eventually.of_forall fun x => mul_nonneg (NNReal.coe_nonneg _) (hK0 x)

/-- **Weak limits in `L¹` under domination**: on a compact metric space with a finite Borel
measure, a family `g_{i,k}` dominated by integrable `K_i`, `|g_{i,k}| ≤ K_i`, with
`∫ ψ K_i → ∫ ψ k₀` along `l` for every bounded continuous `ψ`, `k₀` integrable, has along an
ultrafilter finer than `l` a limit `h_k ∈ L¹`: `∫ ψ g_{i,k} → ∫ ψ h_k` for every bounded continuous
`ψ`. -/
theorem exists_ultrafilter_tendsto_integral_mul_of_abs_le [CompactSpace X] [T2Space X]
    {ι : Type*} (l : Filter ι) [l.NeBot] {κ : Type*}
    (g : ι → κ → X → ℝ) (hg : ∀ i k, Measurable (g i k)) (K : ι → X → ℝ)
    (hKi : ∀ i, Integrable (K i) μ) (hgK : ∀ i k x, |g i k x| ≤ K i x) {k₀ : X → ℝ}
    (hk₀ : Integrable k₀ μ)
    (hK : ∀ ψ : X →ᵇ ℝ, Tendsto (fun i => ∫ x, ψ x * K i x ∂μ) l (𝓝 (∫ x, ψ x * k₀ x ∂μ))) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧ ∃ h : κ → X → ℝ,
      (∀ k, Integrable (h k) μ) ∧
      ∀ k (ψ : X →ᵇ ℝ), Tendsto (fun i => ∫ x, ψ x * g i k x ∂μ) U (𝓝 (∫ x, ψ x * h k x ∂μ)) := by
  classical
  -- the signed parts
  set G : ι → κ × Bool → X → ℝ := fun i kb x => if kb.2 then g i kb.1 x else -g i kb.1 x
  have hGK : ∀ i kb x, |G i kb x| ≤ K i x := fun i kb x => by
    simp only [G]; split_ifs
    · exact hgK i kb.1 x
    · rw [abs_neg]; exact hgK i kb.1 x
  have hGi : ∀ i kb, Integrable (G i kb) μ := fun i kb => by
    refine (hKi i).mono' ?_ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hGK i kb x)
    simp only [G]; split_ifs
    · exact (hg i kb.1).aestronglyMeasurable
    · exact (hg i kb.1).neg.aestronglyMeasurable
  -- the masses are eventually bounded
  set one : X →ᵇ ℝ := BoundedContinuousFunction.const X 1
  set C : ℝ := ∫ x, k₀ x ∂μ + 1
  have hev : ∀ᶠ i in l, ∫ x, K i x ∂μ ≤ C := by
    have h := hK one
    simp only [one, BoundedContinuousFunction.const_apply, one_mul] at h
    exact h.eventually (ge_mem_nhds (by simp only [C]; linarith))
  set νs : ι → κ × Bool → FiniteMeasure X := fun i kb =>
    if ∫ x, K i x ∂μ ≤ C then integrablePosPartMeasure (hGi i kb) else 0
  set S : Set (κ × Bool → FiniteMeasure X) :=
    Set.pi univ fun _ => {ν : FiniteMeasure X | ν.mass ≤ C.toNNReal}
  have hS : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_setOfPred_finiteMeasure_le_of_compactSpace X _
  set oneN : X →ᵇ ℝ≥0 := BoundedContinuousFunction.const X 1
  have hmem : ∀ i, νs i ∈ S := fun i kb _ => by
    show (νs i kb).mass ≤ C.toNNReal
    simp only [νs]
    split_ifs with hC
    · rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
      have h1 := lintegral_integrablePosPartMeasure_le (hGi i kb) (hKi i) (hGK i kb) oneN
      simp only [oneN, BoundedContinuousFunction.const_apply, ENNReal.coe_one, lintegral_one,
        NNReal.coe_one, one_mul] at h1
      exact h1.trans (by rw [ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top]; simpa using Or.inl hC)
    · simp
  obtain ⟨ν, -, hν⟩ := hS.exists_clusterPt (f := map νs l)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hmem)))
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hν
  have hUk : ∀ kb, Tendsto (fun i => νs i kb) U (𝓝 (ν kb)) := fun kb =>
    ((continuous_apply kb).tendsto _).comp hU
  -- the limits are absolutely continuous
  set ρ : Measure X := μ.withDensity fun x => ENNReal.ofReal |k₀ x|
  have : IsFiniteMeasure ρ := isFiniteMeasure_withDensity_ofReal hk₀.abs.2
  have hlimb : ∀ kb (ψ : X →ᵇ ℝ≥0), ∫⁻ x, ψ x ∂(ν kb : Measure X) ≤ ∫⁻ x, ψ x ∂ρ := by
    intro kb ψ
    set ψr : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
      ⟨fun x => (ψ x : ℝ), NNReal.continuous_coe.comp ψ.continuous⟩
    have h1 := (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 (hUk kb)) ψ
    have h2 : Tendsto (fun i => ENNReal.ofReal (∫ x, (ψ x : ℝ) * K i x ∂μ)) U
        (𝓝 (ENNReal.ofReal (∫ x, (ψ x : ℝ) * k₀ x ∂μ))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp ((hK ψr).mono_left hUl)
    have h3 : ∀ᶠ i in (U : Filter ι), ∫⁻ x, ψ x ∂(νs i kb : Measure X) ≤
        ENNReal.ofReal (∫ x, (ψ x : ℝ) * K i x ∂μ) := by
      filter_upwards [hUl hev] with i hi
      simp only [νs, ite_eq_left_of_eq_true _ _ (eq_true hi)]
      exact lintegral_integrablePosPartMeasure_le (hGi i kb) (hKi i) (hGK i kb) ψ
    refine (le_of_tendsto_of_tendsto h1 h2 h3).trans ?_
    have hψk : Integrable (fun x => (ψ x : ℝ) * |k₀ x|) μ := integrable_coe_bcf_mul hk₀.abs ψ
    calc ENNReal.ofReal (∫ x, (ψ x : ℝ) * k₀ x ∂μ)
        ≤ ENNReal.ofReal (∫ x, (ψ x : ℝ) * |k₀ x| ∂μ) := by
          have hψk0 : Integrable (fun x => (ψ x : ℝ) * k₀ x) μ := integrable_coe_bcf_mul hk₀ ψ
          exact ENNReal.ofReal_le_ofReal (integral_mono hψk0 hψk fun x =>
            mul_le_mul_of_nonneg_left (le_abs_self _) (NNReal.coe_nonneg _))
      _ = ∫⁻ x, ψ x ∂ρ := by
          show _ = ∫⁻ x, ψ x ∂(μ.withDensity fun x => ENNReal.ofReal |k₀ x|)
          rw [ofReal_integral_eq_lintegral_ofReal hψk (Eventually.of_forall fun x =>
            mul_nonneg (NNReal.coe_nonneg _) (abs_nonneg _)), lintegral_withDensity_eq_lintegral_mul₀
            (f := fun x => ENNReal.ofReal |k₀ x|) hk₀.abs.aemeasurable.ennreal_ofReal (by fun_prop)]
          refine lintegral_congr fun x => ?_
          simp only [Pi.mul_apply]
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, mul_comm]
  have hac : ∀ kb, (ν kb : Measure X) ≪ μ := fun kb =>
    (absolutelyContinuous_of_lintegral_le (hlimb kb)).trans (withDensity_absolutelyContinuous _ _)
  set H : κ × Bool → X → ℝ := fun kb x => ((ν kb : Measure X).rnDeriv μ x).toReal
  have hHi : ∀ kb, Integrable (H kb) μ := fun kb => Measure.integrable_toReal_rnDeriv
  have hint : ∀ kb (ψ : X →ᵇ ℝ), ∫ x, ψ x ∂(ν kb : Measure X) = ∫ x, H kb x * ψ x ∂μ :=
    fun kb ψ => by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ μ (hac kb)]
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (Measure.measurable_rnDeriv _ μ).aemeasurable (Measure.rnDeriv_lt_top _ μ)]
      rfl
  refine ⟨U, hUl, fun k x => H (k, true) x - H (k, false) x, fun k =>
    (hHi _).sub (hHi _), fun k ψ => ?_⟩
  have hψm : AEStronglyMeasurable (fun x => ψ x) μ := ψ.continuous.aestronglyMeasurable
  have hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ ‖ψ‖ := Eventually.of_forall fun x => ψ.norm_coe_le_norm x
  have hsplit : ∀ᶠ i in (U : Filter ι), ∫ x, ψ x ∂(νs i (k, true) : Measure X) -
      ∫ x, ψ x ∂(νs i (k, false) : Measure X) = ∫ x, ψ x * g i k x ∂μ := by
    filter_upwards [hUl hev] with i hi
    simp only [νs, ite_eq_left_of_eq_true _ _ (eq_true hi)]
    rw [integral_integrablePosPartMeasure, integral_integrablePosPartMeasure,
      ← integral_sub (((hGi i _).pos_part).mul_bdd hψm hψb)
        (((hGi i _).pos_part).mul_bdd hψm hψb)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G, ite_true, Bool.false_eq_true, ite_false]
    rcases le_total 0 (g i k x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have hlim := ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (hUk (k, true))) ψ).sub
    ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (hUk (k, false))) ψ)
  have hHψ : ∀ kb, Integrable (fun x => H kb x * ψ x) μ := fun kb =>
    (hHi kb).mul_bdd hψm hψb
  rw [hint, hint, ← integral_sub (hHψ _) (hHψ _)] at hlim
  refine (hlim.congr' hsplit).trans ?_
  exact le_of_eq (congrArg 𝓝 (integral_congr_ae (Eventually.of_forall fun x => by ring)))

end ClassicalAnalysis
