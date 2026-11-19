/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Operator.DiagonalFunctionalCalculus
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compactness in the functional calculus of a diagonal operator

For an internal Hilbert sum `E = ⨁̂ₖ Vₖ` of finite-dimensional pieces and real numbers `μₖ`, the
bounded functional calculus `φ(T) x = ∑ₖ φ(μₖ) Pₖ x` of `ClassicalAnalysis/Operator/DiagonalFunctionalCalculus.lean`
is a compact operator as soon as `φ(μₖ) → 0`: it is the operator-norm limit of its finite-rank
truncations `∑_{k ∈ S} φ(μₖ) Pₖ`, and compact operators are closed in norm.

* `diagonalCalcCLM` — `φ(T)` as a continuous linear map, of norm at most `C` for `|φ| ≤ C`.
* `norm_diagonalCalc_sub_sum_le` — **`‖φ(T) x − ∑_{k ∈ S} φ(μₖ) Pₖ x‖ ≤ δ ‖x‖`** when `S` holds every
  `k` with `|φ(μₖ)| > δ`.
* `isCompactOperator_diagonalCalc` — **`φ(T)` is compact** when the pieces are finite-dimensional
  and `φ(μₖ) → 0` along the cofinite filter.

Free of Clifford analysis; the harmonic oscillator is the case of
`ClassicalAnalysis/Gaussian/OscillatorCompact.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace ClassicalAnalysis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {V : ι → Submodule ℝ E} [∀ k, (V k).HasOrthogonalProjection]
  (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) (μ : ι → ℝ)
include hH

/-- **`φ(T)` as a continuous linear map**, for `|φ| ≤ C`. -/
def diagonalCalcCLM {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, |φ t| ≤ C) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := diagonalCalc V μ φ
      map_add' := fun x y => eq_of_starProjection_eq hH fun j => by
        rw [map_add, starProjection_diagonalCalc hH μ hφ, starProjection_diagonalCalc hH μ hφ,
          starProjection_diagonalCalc hH μ hφ, map_add, smul_add]
      map_smul' := fun c x => eq_of_starProjection_eq hH fun j => by
        rw [RingHom.id_apply, map_smul, starProjection_diagonalCalc hH μ hφ,
          starProjection_diagonalCalc hH μ hφ, map_smul, smul_comm] }
    C (norm_diagonalCalc_le hH μ hφ)

@[simp] theorem diagonalCalcCLM_apply {φ : ℝ → ℝ} {C : ℝ} (hφ : ∀ t, |φ t| ≤ C) (x : E) :
    diagonalCalcCLM hH μ hφ x = diagonalCalc V μ φ x := rfl

/-- **The truncation error**: if `S` holds exactly the `k` with `|φ(μₖ)| > δ`, then
`‖φ(T) x − ∑_{k ∈ S} φ(μₖ) Pₖ x‖ ≤ δ ‖x‖`. -/
theorem norm_diagonalCalc_sub_sum_le {φ : ℝ → ℝ} {C δ : ℝ} (hφ : ∀ t, |φ t| ≤ C) (hδ : 0 ≤ δ)
    {S : Finset ι} (hS : ∀ k, k ∈ S ↔ δ < |φ (μ k)|) (x : E) :
    ‖diagonalCalc V μ φ x - ∑ k ∈ S, φ (μ k) • (V k).starProjection x‖ ≤ δ * ‖x‖ := by
  classical
  set ψ : ℝ → ℝ := fun t => if |φ t| ≤ δ then φ t else 0
  have hψ : ∀ t, |ψ t| ≤ δ := fun t => by
    simp only [ψ]; split_ifs with h
    · exact h
    · simpa using hδ
  set w : ι → E := fun k => if k ∈ S then φ (μ k) • (V k).starProjection x else 0
  have hw : ∀ k, w k ∈ V k := fun k => by
    simp only [w]; split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)
    · exact Submodule.zero_mem _
  have hsum : HasSum w (∑ k ∈ S, φ (μ k) • (V k).starProjection x) := by
    rw [show ∑ k ∈ S, φ (μ k) • (V k).starProjection x = ∑ k ∈ S, w k from
      Finset.sum_congr rfl fun k hk => by simp [w, hk]]
    exact hasSum_sum_of_ne_finset_zero fun k hk => by simp [w, hk]
  have heq : diagonalCalc V μ φ x - ∑ k ∈ S, φ (μ k) • (V k).starProjection x =
      diagonalCalc V μ ψ x := eq_of_starProjection_eq hH fun j => by
    rw [map_sub, starProjection_diagonalCalc hH μ hφ, starProjection_eq_of_hasSum hH.OrthogonalFamily hw hsum,
      starProjection_diagonalCalc hH μ hψ]
    simp only [w, ψ]
    by_cases hj : j ∈ S
    · simp [hj, not_le.2 ((hS j).1 hj)]
    · simp [hj, le_of_not_gt (mt (hS j).2 hj)]
  rw [heq]
  exact norm_diagonalCalc_le hH μ hψ x

omit [CompleteSpace E] hH in
/-- `x ↦ c Pₖ x` is a compact operator when `Vₖ` is finite-dimensional. -/
theorem isCompactOperator_smul_starProjection (k : ι) [FiniteDimensional ℝ (V k)] (c : ℝ) :
    IsCompactOperator (c • ((V k).subtypeL ∘L (V k).orthogonalProjectionOnto)) :=
  ((isCompactOperator_of_locallyCompactSpace_dom (V k).orthogonalProjectionOnto).clm_comp
    (V k).subtypeL).smul c

omit hH in
theorem finite_setOf_not_abs_le_of_tendsto {f : ι → ℝ} (hf : Tendsto f cofinite (𝓝 0)) {δ : ℝ}
    (hδ : 0 < δ) : {k | ¬ |f k| ≤ δ}.Finite := by
  have h := hf.eventually (Metric.closedBall_mem_nhds 0 hδ)
  rw [eventually_cofinite] at h
  simpa [Metric.mem_closedBall, Real.dist_eq] using h

/-- **`φ(T)` is a compact operator** when every `Vₖ` is finite-dimensional and `φ(μₖ) → 0` along
the cofinite filter: it is the norm limit of the finite-rank operators `∑_{k ∈ S} φ(μₖ) Pₖ`. -/
theorem isCompactOperator_diagonalCalc [∀ k, FiniteDimensional ℝ (V k)] {φ : ℝ → ℝ} {C : ℝ}
    (hφ : ∀ t, |φ t| ≤ C) (h0 : Tendsto (fun k => φ (μ k)) cofinite (𝓝 0)) :
    IsCompactOperator (diagonalCalc V μ φ) := by
  classical
  change IsCompactOperator (diagonalCalcCLM hH μ hφ)
  refine (isClosed_setOfPred_isCompactOperator (𝕜₁ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (M₁ := E) (M₂ := E)).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, ∀ k, k ∈ S ↔ ε / 2 < |φ (μ k)| :=
    ⟨(finite_setOf_not_abs_le_of_tendsto h0 (half_pos hε)).toFinset, fun k => by simp⟩
  refine ⟨∑ k ∈ S, φ (μ k) • ((V k).subtypeL ∘L (V k).orthogonalProjectionOnto), ?_, ?_⟩
  · have hc : ∀ T : Finset ι, IsCompactOperator
        (⇑(∑ k ∈ T, φ (μ k) • ((V k).subtypeL ∘L (V k).orthogonalProjectionOnto))) := fun T => by
      rw [FunLike.coe_sum]
      induction T using Finset.induction_on with
      | empty => simpa using isCompactOperator_zero
      | insert a T ha ih =>
        rw [Finset.sum_insert ha]
        exact (isCompactOperator_smul_starProjection a _).add ih
    exact hc S
  · rw [dist_eq_norm]
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x => ?_)
      (half_lt_self hε)
    rw [_root_.sub_apply, diagonalCalcCLM_apply, _root_.sum_apply]
    exact norm_diagonalCalc_sub_sum_le hH μ hφ (half_pos hε).le hS x

end ClassicalAnalysis
