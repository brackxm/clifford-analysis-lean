/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Lp.WeakLpDensity
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Weak limits of bounded families in `Lᵖ`, `1 < p < ∞`

On a compact metric space with a finite Borel measure `μ`, a family `(g_{i,k})` of real functions,
`k` in any index type, bounded in `Lᵖ(μ)`, `1 < p < ∞`, has along an ultrafilter finer than a given
filter a limit `h_k ∈ Lᵖ(μ)` against bounded continuous functions:
`∫ ψ g_{i,k} dμ → ∫ ψ h_k dμ` (`exists_ultrafilter_tendsto_integral_mul`), the weak compactness of
balls of `Lᵖ` tested on continuous functions, which [BVA89, proof of Theorem 3.4] uses.

## The argument

The finite measures `g_{i,k}^± μ` (`posPartMeasure`) have masses bounded by Hölder's inequality, so
lie in a compact set of finite measures (Riesz–Markov–Kakutani, in
`isCompact_setOfPred_finiteMeasure_le_of_compactSpace`, and Tychonoff); a cluster point `ν_{k,±}` is
reached along an ultrafilter. Each `ν_{k,±}` keeps the bound `∫ ψ dν ≤ M ‖ψ‖_q` for `ψ ≥ 0`
(`lintegral_posPartMeasure_le`), so has an `Lᵖ` density (`ClassicalAnalysis/Lp/WeakLpDensity.lean`), and
`h_k` is the difference of the two densities.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ClassicalAnalysis

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {p q : ℝ}

omit [IsFiniteMeasure μ] in
/-- `‖(ψ : ℝ)‖_{L^q} = (∫ ψ^q)^{1/q}` for `ψ` bounded continuous, `ψ ≥ 0`. -/
theorem eLpNorm_coe_boundedContinuous_eq (hq : 0 < q) (ψ : X →ᵇ ℝ≥0) :
    eLpNorm (fun x => (ψ x : ℝ)) (ENNReal.ofReal q) μ =
      (∫⁻ x, (ψ x : ℝ≥0∞) ^ q ∂μ) ^ (1 / q) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top
    (f := fun x => (ψ x : ℝ)) (NNReal.continuous_coe.comp ψ.continuous).aestronglyMeasurable,
    ENNReal.toReal_ofReal hq.le]
  simp only [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

omit [IsFiniteMeasure μ] in
/-- **Hölder's inequality for a positive part**: `∫ ψ g⁺ ≤ ‖g‖_p ‖ψ‖_q`. -/
theorem lintegral_mul_ofReal_le (hpq : p.HolderConjugate q) {g : X → ℝ} (hg : Measurable g)
    (ψ : X →ᵇ ℝ≥0) :
    ∫⁻ x, ψ x * ENNReal.ofReal (g x) ∂μ ≤
      eLpNorm g (ENNReal.ofReal p) μ * eLpNorm (fun x => (ψ x : ℝ)) (ENNReal.ofReal q) μ := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (f := fun x => ENNReal.ofReal (g x))
    (g := fun x => (ψ x : ℝ≥0∞)) (ENNReal.measurable_ofReal.comp hg).aemeasurable
    (by fun_prop)
  rw [eLpNorm_coe_boundedContinuous_eq hq0, eLpNorm_eq_lintegral_rpow_eNorm_toReal
    (by simpa using hp0) ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le]
  refine (lintegral_mono fun x => ?_).trans (h.trans ?_)
  · simp only [Pi.mul_apply, mul_comm]
    exact le_rfl
  · gcongr with x
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- The finite measure `g⁺ μ`. -/
def posPartMeasure (hpq : p.HolderConjugate q) {g : X → ℝ} (hg : Measurable g)
    (hgp : eLpNorm g (ENNReal.ofReal p) μ ≠ ∞) : FiniteMeasure X :=
  ⟨μ.withDensity fun x => ENNReal.ofReal (g x), isFiniteMeasure_withDensity (by
    have h := lintegral_mul_ofReal_le (μ := μ) hpq hg (BoundedContinuousFunction.const X 1)
    simp only [BoundedContinuousFunction.const_apply, ENNReal.coe_one, one_mul] at h
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hgp (memLp_const _).eLpNorm_ne_top) h)⟩

theorem posPartMeasure_apply (hpq : p.HolderConjugate q) {g : X → ℝ} (hg : Measurable g)
    (hgp : eLpNorm g (ENNReal.ofReal p) μ ≠ ∞) :
    (posPartMeasure hpq hg hgp : Measure X) = μ.withDensity fun x => ENNReal.ofReal (g x) := rfl

omit [IsFiniteMeasure μ] in
theorem integral_posPartMeasure (hpq : p.HolderConjugate q) {g : X → ℝ} (hg : Measurable g)
    (hgp : eLpNorm g (ENNReal.ofReal p) μ ≠ ∞) [IsFiniteMeasure μ] (ψ : X →ᵇ ℝ) :
    ∫ x, ψ x ∂(posPartMeasure hpq hg hgp : Measure X) = ∫ x, max (g x) 0 * ψ x ∂μ := by
  rw [posPartMeasure_apply, integral_withDensity_eq_integral_toReal_smul₀
    (f := fun x => ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hg).aemeasurable
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal', smul_eq_mul]

theorem lintegral_posPartMeasure_le (hpq : p.HolderConjugate q) {g : X → ℝ} (hg : Measurable g)
    (hgp : eLpNorm g (ENNReal.ofReal p) μ ≠ ∞) (ψ : X →ᵇ ℝ≥0) :
    ∫⁻ x, ψ x ∂(posPartMeasure hpq hg hgp : Measure X) ≤
      eLpNorm g (ENNReal.ofReal p) μ * eLpNorm (fun x => (ψ x : ℝ)) (ENNReal.ofReal q) μ := by
  rw [posPartMeasure_apply, lintegral_withDensity_eq_lintegral_mul₀
    (f := fun x => ENNReal.ofReal (g x)) (ENNReal.measurable_ofReal.comp hg).aemeasurable
    (g := fun x => (ψ x : ℝ≥0∞)) (by fun_prop)]
  refine (le_of_eq (lintegral_congr fun x => ?_)).trans (lintegral_mul_ofReal_le hpq hg ψ)
  simp [mul_comm]

/-- **Weak limits in `Lᵖ`, `1 < p < ∞`, against continuous functions, with the bound**: on a compact
metric space with a finite Borel measure, a family `g_i` of `κ`-indexed real functions with
`‖g_{i,k}‖_p ≤ M` has, along an ultrafilter finer than any given filter, a limit `h` with
`‖h_k‖_p ≤ 2M`: `∫ ψ g_{i,k} → ∫ ψ h_k` for every bounded continuous `ψ`. The measures `g_{i,k}^± μ`
have a cluster point by compactness; its components satisfy `∫ ψ dν ≤ M ‖ψ‖_q` for `ψ ≥ 0` (Hölder),
so have densities of `Lᵖ` norm at most `M`
(`absolutelyContinuous_and_lintegral_rnDeriv_rpow_le`). -/
theorem exists_ultrafilter_tendsto_integral_mul_eLpNorm_le [CompactSpace X] [T2Space X]
    (hpq : p.HolderConjugate q) {ι : Type*} (l : Filter ι) [l.NeBot] {κ : Type*}
    (g : ι → κ → X → ℝ) (hg : ∀ i k, Measurable (g i k)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hb : ∀ i k, eLpNorm (g i k) (ENNReal.ofReal p) μ ≤ M) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧ ∃ h : κ → X → ℝ,
      (∀ k, Measurable (h k) ∧ eLpNorm (h k) (ENNReal.ofReal p) μ ≤ 2 * M) ∧
      ∀ k (ψ : X →ᵇ ℝ), Tendsto (fun i => ∫ x, ψ x * g i k x ∂μ) U (𝓝 (∫ x, ψ x * h k x ∂μ)) := by
  classical
  have hp0 : 0 < p := hpq.pos
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hpq.lt.le
  -- the signed parts
  set G : ι → κ × Bool → X → ℝ := fun i kb x => if kb.2 then g i kb.1 x else -g i kb.1 x
  have hGm : ∀ i kb, Measurable (G i kb) := fun i kb => by
    simp only [G]; split_ifs
    · exact hg i kb.1
    · exact (hg i kb.1).neg
  have hGb : ∀ i kb, eLpNorm (G i kb) (ENNReal.ofReal p) μ ≤ M := fun i kb => by
    simp only [G]; split_ifs
    · exact hb i kb.1
    · rw [show (fun x => -g i kb.1 x) = -(g i kb.1) from rfl, eLpNorm_neg]; exact hb i kb.1
  have hGb' : ∀ i kb, eLpNorm (G i kb) (ENNReal.ofReal p) μ ≠ ∞ :=
    fun i kb => ne_top_of_le_ne_top hM (hGb i kb)
  set νs : ι → κ × Bool → FiniteMeasure X := fun i kb =>
    posPartMeasure (μ := μ) hpq (hGm i kb) (hGb' i kb)
  have hbound : ∀ i kb (ψ : X →ᵇ ℝ≥0), ∫⁻ x, ψ x ∂(νs i kb : Measure X) ≤
      M * eLpNorm (fun x => (ψ x : ℝ)) (ENNReal.ofReal q) μ := fun i kb ψ =>
    (lintegral_posPartMeasure_le hpq (hGm i kb) (hGb' i kb) ψ).trans (by gcongr; exact hGb i kb)
  -- the masses are bounded
  set one : X →ᵇ ℝ≥0 := BoundedContinuousFunction.const X 1
  set C : ℝ≥0∞ := M * eLpNorm (fun x => (one x : ℝ)) (ENNReal.ofReal q) μ
  have hC : C ≠ ∞ :=
    ENNReal.mul_ne_top hM (by simpa [one] using (memLp_const (1 : ℝ)).eLpNorm_ne_top)
  set S : Set (κ × Bool → FiniteMeasure X) :=
    Set.pi univ fun _ => {ν : FiniteMeasure X | ν.mass ≤ C.toNNReal}
  have hS : IsCompact S :=
    isCompact_univ_pi fun _ => isCompact_setOfPred_finiteMeasure_le_of_compactSpace X _
  have hmem : ∀ i, νs i ∈ S := fun i kb _ => by
    have h1 := hbound i kb one
    simp only [one, BoundedContinuousFunction.const_apply, ENNReal.coe_one, lintegral_one] at h1
    show (νs i kb).mass ≤ C.toNNReal
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_toNNReal hC]
    exact h1
  obtain ⟨ν, -, hν⟩ := hS.exists_clusterPt (f := map νs l)
    (le_principal_iff.2 (mem_map.2 (univ_mem' hmem)))
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.1 hν
  have hUk : ∀ kb, Tendsto (fun i => νs i kb) U (𝓝 (ν kb)) := fun kb =>
    ((continuous_apply kb).tendsto _).comp hU
  -- the limits have `Lᵖ` densities
  have hlimb : ∀ kb (ψ : X →ᵇ ℝ≥0), ∫⁻ x, ψ x ∂(ν kb : Measure X) ≤
      M * eLpNorm (fun x => (ψ x : ℝ)) (ENNReal.ofReal q) μ := fun kb ψ =>
    le_of_tendsto' ((FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.1 (hUk kb)) ψ)
      fun i => hbound i kb ψ
  have hdens := fun kb => absolutelyContinuous_and_lintegral_rnDeriv_rpow_le
    (μ := μ) (ν := (ν kb : Measure X)) hpq hM (hlimb kb)
  set H : κ × Bool → X → ℝ := fun kb x => ((ν kb : Measure X).rnDeriv μ x).toReal
  have hHm : ∀ kb, Measurable (H kb) := fun kb =>
    (Measure.measurable_rnDeriv _ μ).ennreal_toReal
  have hHb : ∀ kb, eLpNorm (H kb) (ENNReal.ofReal p) μ ≤ M := fun kb => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top
      (hHm kb).aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le]
    calc (∫⁻ x, ‖H kb x‖ₑ ^ p ∂μ) ^ (1 / p) ≤ (M ^ p) ^ (1 / p) := by
          refine ENNReal.rpow_le_rpow ((lintegral_mono fun x => ?_).trans (hdens kb).2)
            (by positivity)
          rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
          exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp0.le
      _ = M := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  have hHp : ∀ kb, MemLp (H kb) (ENNReal.ofReal p) μ := fun kb => (hHb kb).trans_lt hM.lt_top
  have hint : ∀ kb (ψ : X →ᵇ ℝ), ∫ x, ψ x ∂(ν kb : Measure X) = ∫ x, H kb x * ψ x ∂μ :=
    fun kb ψ => by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ μ (hdens kb).1]
      rw [integral_withDensity_eq_integral_toReal_smul₀
        (Measure.measurable_rnDeriv _ μ).aemeasurable (Measure.rnDeriv_lt_top _ μ)]
      rfl
  refine ⟨U, hUl, fun k x => H (k, true) x - H (k, false) x, fun k =>
    ⟨(hHm _).sub (hHm _), (eLpNorm_sub_le hp1).trans (by rw [two_mul]; gcongr <;> exact hHb _)⟩,
    fun k ψ => ?_⟩
  have hψm : AEStronglyMeasurable (fun x => ψ x) μ := ψ.continuous.aestronglyMeasurable
  have hψb : ∀ᵐ x ∂μ, ‖ψ x‖ ≤ ‖ψ‖ := Eventually.of_forall fun x => ψ.norm_coe_le_norm x
  have hGi : ∀ i kb, Integrable (fun x => max (G i kb x) 0) μ := fun i kb =>
    (MemLp.integrable hp1 (show MemLp (G i kb) (ENNReal.ofReal p) μ from
      lt_top_iff_ne_top.2 (hGb' i kb))).pos_part
  have hsplit : ∀ i, ∫ x, ψ x ∂(νs i (k, true) : Measure X) -
      ∫ x, ψ x ∂(νs i (k, false) : Measure X) = ∫ x, ψ x * g i k x ∂μ := by
    intro i
    simp only [νs]
    rw [integral_posPartMeasure, integral_posPartMeasure,
      ← integral_sub ((hGi i _).mul_bdd hψm hψb) ((hGi i _).mul_bdd hψm hψb)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [G, ite_true, Bool.false_eq_true, ite_false]
    rcases le_total 0 (g i k x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  have hlim := ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (hUk (k, true))) ψ).sub
    ((FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 (hUk (k, false))) ψ)
  have hHi : ∀ kb, Integrable (fun x => H kb x * ψ x) μ := fun kb =>
    ((hHp kb).integrable hp1).mul_bdd hψm hψb
  rw [hint, hint, ← integral_sub (hHi _) (hHi _)] at hlim
  refine (hlim.congr hsplit).congr' (Eventually.of_forall fun _ => rfl) |>.trans ?_
  exact le_of_eq (congrArg 𝓝 (integral_congr_ae (Eventually.of_forall fun x => by ring)))

/-- **Weak limits in `Lᵖ`, `1 < p < ∞`, against continuous functions**: on a compact metric space
with a finite Borel measure, a family `g_i` of `κ`-indexed real functions bounded in `Lᵖ` has, along
an ultrafilter finer than any given filter, a limit `h` in `Lᵖ`:
`∫ ψ g_{i,k} → ∫ ψ h_k` for every bounded continuous `ψ`
(`exists_ultrafilter_tendsto_integral_mul_eLpNorm_le`, without the bound `‖h_k‖_p ≤ 2M`). -/
theorem exists_ultrafilter_tendsto_integral_mul [CompactSpace X] [T2Space X]
    (hpq : p.HolderConjugate q) {ι : Type*} (l : Filter ι) [l.NeBot] {κ : Type*}
    (g : ι → κ → X → ℝ) (hg : ∀ i k, Measurable (g i k)) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hb : ∀ i k, eLpNorm (g i k) (ENNReal.ofReal p) μ ≤ M) :
    ∃ U : Ultrafilter ι, (U : Filter ι) ≤ l ∧ ∃ h : κ → X → ℝ,
      (∀ k, Measurable (h k) ∧ MemLp (h k) (ENNReal.ofReal p) μ) ∧
      ∀ k (ψ : X →ᵇ ℝ), Tendsto (fun i => ∫ x, ψ x * g i k x ∂μ) U (𝓝 (∫ x, ψ x * h k x ∂μ)) := by
  obtain ⟨U, hUl, h, hh, hlim⟩ :=
    exists_ultrafilter_tendsto_integral_mul_eLpNorm_le hpq l g hg hM hb
  exact ⟨U, hUl, h, fun k => ⟨(hh k).1, (hh k).2.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hM.lt_top)⟩, hlim⟩

end ClassicalAnalysis
