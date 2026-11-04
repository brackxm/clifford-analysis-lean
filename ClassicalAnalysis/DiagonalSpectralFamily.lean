/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiagonalOperator
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# The spectral family of a diagonal operator

For an internal Hilbert sum `E = ⨁̂ₖ Vₖ` and real numbers `μₖ`, the diagonal operator
`T x = ∑ₖ μₖ Pₖ x` (`ClassicalAnalysis/DiagonalOperator.lean`) has the spectral family
`U_λ x = ∑_{μₖ ≤ λ} Pₖ x` (`spectralFamily`). Free of Clifford analysis; the spherical Dirac
operator is the case of [DSS92, II.1.3, pp. 166–167] (`Spherical/SphericalDiracSpectralFamily.lean`).

* `starProjection_spectralFamily` — `Pⱼ U_λ x = Pⱼ x` for `μⱼ ≤ λ`, and `0` otherwise.
* `spectralFamily_spectralFamily`, `spectralFamily_idem`, `inner_spectralFamily_left` —
  `U_λ U_ν = U_{min(λ, ν)}`, so `U_λ² = U_λ`, and `⟪U_λ x, y⟫ = ⟪x, U_λ y⟫`.
* `tendsto_spectralFamily` — `U_λ x → y` along any filter on which each term `1_{μₖ ≤ λ} Pₖ x`
  eventually equals `Pₖ y`, by Parseval and dominated convergence
  (`tendsto_tsum_of_dominated_convergence`); hence `tendsto_spectralFamily_atBot`,
  `tendsto_spectralFamily_atTop` (`U_λ → 0`, `1` strongly as `λ → ∓∞`) and
  `continuousWithinAt_spectralFamily` (continuity from the right).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace ClassicalAnalysis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (V : ι → Submodule ℝ E) [∀ k, (V k).HasOrthogonalProjection]

/-- The terms `Pₖ x` with `μₖ ≤ λ`. -/
def spectralTerm (μ : ι → ℝ) (lam : ℝ) (x : E) (k : ι) : E :=
  if μ k ≤ lam then (V k).starProjection x else 0

theorem spectralTerm_mem (μ : ι → ℝ) (lam : ℝ) (x : E) (k : ι) : spectralTerm V μ lam x k ∈ V k := by
  unfold spectralTerm
  split_ifs
  · exact Submodule.starProjection_apply_mem _ _
  · exact zero_mem _

/-- **The spectral family** `U_λ x = ∑_{μₖ ≤ λ} Pₖ x` of the diagonal operator with eigenvalues
`μ`. -/
def spectralFamily (μ : ι → ℝ) (lam : ℝ) (x : E) : E :=
  ∑' k, spectralTerm V μ lam x k

variable [CompleteSpace E] {V} (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) (μ : ι → ℝ)
include hH

theorem summable_spectralTerm (lam : ℝ) (x : E) : Summable (spectralTerm V μ lam x) := by
  have hP := (hasSum_norm_sq_starProjection_of_isHilbertSum hH x).summable
  have h := (hH.OrthogonalFamily.summable_iff_norm_sq_summable fun k =>
    (⟨spectralTerm V μ lam x k, spectralTerm_mem V μ lam x k⟩ : V k)).2
    (hP.of_nonneg_of_le (fun _ => by positivity) fun k => by
      simp only [spectralTerm]
      split_ifs <;> simp)
  simpa using h

theorem hasSum_spectralFamily (lam : ℝ) (x : E) :
    HasSum (spectralTerm V μ lam x) (spectralFamily V μ lam x) :=
  (summable_spectralTerm hH μ lam x).hasSum

/-- `Pⱼ U_λ x = Pⱼ x` for `μⱼ ≤ λ`, and `0` otherwise. -/
theorem starProjection_spectralFamily (lam : ℝ) (x : E) (j : ι) :
    (V j).starProjection (spectralFamily V μ lam x) = spectralTerm V μ lam x j :=
  starProjection_eq_of_hasSum hH.OrthogonalFamily (spectralTerm_mem V μ lam x)
    (hasSum_spectralFamily hH μ lam x) j

/-- An element of the Hilbert sum is determined by its projections. -/
theorem eq_of_starProjection_eq {x y : E} (h : ∀ j, (V j).starProjection x = (V j).starProjection y) :
    x = y := by
  have hy := hasSum_starProjection_of_isHilbertSum hH y
  simp_rw [← h] at hy
  exact (hasSum_starProjection_of_isHilbertSum hH x).unique hy

/-- **`U_λ U_ν = U_{min(λ, ν)}`**. -/
theorem spectralFamily_spectralFamily (lam nu : ℝ) (x : E) :
    spectralFamily V μ lam (spectralFamily V μ nu x) = spectralFamily V μ (min lam nu) x := by
  refine eq_of_starProjection_eq hH fun j => ?_
  rw [starProjection_spectralFamily hH, starProjection_spectralFamily hH]
  simp only [spectralTerm]
  rw [starProjection_spectralFamily hH]
  simp only [spectralTerm, le_min_iff]
  split_ifs <;> simp_all

/-- **`U_λ` is idempotent**. -/
theorem spectralFamily_idem (lam : ℝ) (x : E) :
    spectralFamily V μ lam (spectralFamily V μ lam x) = spectralFamily V μ lam x := by
  rw [spectralFamily_spectralFamily hH, min_self]

/-- **`U_λ` is symmetric**: `⟪U_λ x, y⟫ = ⟪x, U_λ y⟫`. -/
theorem inner_spectralFamily_left (lam : ℝ) (x y : E) :
    inner ℝ (spectralFamily V μ lam x) y = inner ℝ x (spectralFamily V μ lam y) := by
  have h1 := hasSum_inner_starProjection_of_isHilbertSum hH (spectralFamily V μ lam x) y
  have h2 := hasSum_inner_starProjection_of_isHilbertSum hH x (spectralFamily V μ lam y)
  simp only [starProjection_spectralFamily hH] at h1 h2
  refine h1.unique (h2.congr_fun fun k => ?_)
  simp only [spectralTerm]
  split_ifs <;> simp

/-- Parseval for `U_λ x − y`. -/
theorem hasSum_norm_sq_spectralFamily_sub (lam : ℝ) (x y : E) :
    HasSum (fun k => ‖spectralTerm V μ lam x k - (V k).starProjection y‖ ^ 2)
      (‖spectralFamily V μ lam x - y‖ ^ 2) := by
  have h := hasSum_norm_sq_starProjection_of_isHilbertSum hH (spectralFamily V μ lam x - y)
  simpa only [map_sub, starProjection_spectralFamily hH] using h

/-- **Strong convergence of `U_λ`**: along any filter on which every term `1_{μₖ ≤ λ} Pₖ x`
eventually equals `Pₖ y`, `U_λ x → y` (dominated convergence for `∑ₖ ‖Pₖ(U_λ x − y)‖²`). -/
theorem tendsto_spectralFamily {l : Filter ℝ} {x y : E}
    (h : ∀ k, ∀ᶠ lam in l, spectralTerm V μ lam x k = (V k).starProjection y) :
    Tendsto (fun lam => spectralFamily V μ lam x) l (𝓝 y) := by
  have hx := (hasSum_norm_sq_starProjection_of_isHilbertSum hH x).summable
  have hy := (hasSum_norm_sq_starProjection_of_isHilbertSum hH y).summable
  have hsq : Tendsto (fun lam => ‖spectralFamily V μ lam x - y‖ ^ 2) l (𝓝 0) := by
    have ht := tendsto_tsum_of_dominated_convergence (𝓕 := l)
      (f := fun lam k => ‖spectralTerm V μ lam x k - (V k).starProjection y‖ ^ 2)
      (g := fun _ => (0 : ℝ)) ((hx.add hy).mul_left 2)
      (fun k => tendsto_const_nhds.congr' (by
        filter_upwards [h k] with lam hl
        rw [hl, sub_self, norm_zero]; norm_num))
      (Eventually.of_forall fun lam k => by
        rw [Real.norm_of_nonneg (by positivity)]
        have hP : ‖spectralTerm V μ lam x k‖ ≤ ‖(V k).starProjection x‖ := by
          simp only [spectralTerm]; split_ifs <;> simp
        calc ‖spectralTerm V μ lam x k - (V k).starProjection y‖ ^ 2
            ≤ (‖(V k).starProjection x‖ + ‖(V k).starProjection y‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith)) 2
          _ ≤ 2 * (‖(V k).starProjection x‖ ^ 2 + ‖(V k).starProjection y‖ ^ 2) := by
              nlinarith [sq_nonneg (‖(V k).starProjection x‖ - ‖(V k).starProjection y‖)])
    simp only [tsum_zero] at ht
    refine ht.congr fun lam => ?_
    exact (hasSum_norm_sq_spectralFamily_sub hH μ lam x y).tsum_eq
  have hn : Tendsto (fun lam => ‖spectralFamily V μ lam x - y‖) l (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using this
  exact tendsto_iff_norm_sub_tendsto_zero.2 hn

/-- **`U_λ → 0` as `λ → −∞`**, strongly. -/
theorem tendsto_spectralFamily_atBot (x : E) :
    Tendsto (fun lam => spectralFamily V μ lam x) atBot (𝓝 0) :=
  tendsto_spectralFamily hH μ fun k => by
    filter_upwards [eventually_lt_atBot (μ k)] with lam hl
    simp [spectralTerm, not_le.2 hl]

/-- **`U_λ → 1` as `λ → +∞`**, strongly. -/
theorem tendsto_spectralFamily_atTop (x : E) :
    Tendsto (fun lam => spectralFamily V μ lam x) atTop (𝓝 x) :=
  tendsto_spectralFamily hH μ fun k => by
    filter_upwards [eventually_ge_atTop (μ k)] with lam hl
    simp [spectralTerm, hl]

/-- **`λ ↦ U_λ` is continuous from the right**, strongly. -/
theorem continuousWithinAt_spectralFamily (lam₀ : ℝ) (x : E) :
    ContinuousWithinAt (fun lam => spectralFamily V μ lam x) (Set.Ici lam₀) lam₀ := by
  refine tendsto_spectralFamily hH μ fun k => ?_
  rw [starProjection_spectralFamily hH]
  by_cases hk : μ k ≤ lam₀
  · filter_upwards [self_mem_nhdsWithin] with lam hl
    simp [spectralTerm, hk, hk.trans hl]
  · rw [not_le] at hk
    filter_upwards [Ico_mem_nhdsGE hk] with lam hl
    simp [spectralTerm, not_le.2 hl.2, not_le.2 hk]

end ClassicalAnalysis
