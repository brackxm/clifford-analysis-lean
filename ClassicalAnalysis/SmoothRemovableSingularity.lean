/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A removable singularity for smoothness

Clifford-free: a function on a real normed space `E`, `C^∞` off the origin and continuous at it,
whose iterated derivatives of orders `1, …, k` tend to `0` at the origin, is `C^k`
(`contDiff_of_tendsto_iteratedFDeriv`); if this holds for every `k`, it is `C^∞`
(`contDiff_infty_of_tendsto_iteratedFDeriv`).

## The argument

The one-step case is mathlib's `hasFDerivWithinAt_closure_of_tendsto_fderiv`, applied on the two
open half-spaces `{ℓ > 0}`, `{ℓ < 0}` of a nonzero functional `ℓ`: their closures cover `E`, so `f`
has derivative `0` at the origin (`hasFDerivAt_zero_of_tendsto_fderiv`). Then `fderiv f` satisfies
the same hypotheses with `k − 1`, since `‖Dʲ(Df)‖ = ‖Dʲ⁺¹f‖` (`norm_iteratedFDeriv_fderiv`), and
`C^{k+1}` is `C^k` of the derivative.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed half-space `{ℓ ≥ 0}` lies in the closure of the open one, `ℓ v > 0`. -/
theorem subset_closure_halfSpace (ℓ : E →L[ℝ] ℝ) {v : E} (hv : 0 < ℓ v) :
    {y : E | 0 ≤ ℓ y} ⊆ closure {y : E | 0 < ℓ y} := fun y hy => by
  have ht : Tendsto (fun ε : ℝ => y + ε • v) (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous fun ε : ℝ => y + ε • v := by fun_prop
    have h := hc.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp only [map_add, map_smul, smul_eq_mul]
  have : (0 : ℝ) < ε := hε
  have : (0 : ℝ) ≤ ℓ y := hy
  positivity

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **One derivative at the origin**: `f` differentiable off `0`, continuous at `0`, with `Df → 0` at
`0`, has derivative `0` there. -/
theorem hasFDerivAt_zero_of_tendsto_fderiv {f : E → F} (hf : DifferentiableOn ℝ f {0}ᶜ)
    (h0 : ContinuousAt f 0) (h : Tendsto (fderiv ℝ f) (𝓝[≠] 0) (𝓝 0)) :
    HasFDerivAt f (0 : E →L[ℝ] F) 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact hasFDerivAt_of_subsingleton f 0
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ v (norm_ne_zero_iff.mpr hv)
  have hℓv : 0 < ℓ v := by rw [hℓ]; exact norm_pos_iff.mpr hv
  have hcont : ∀ y, ContinuousAt f y := fun y => by
    rcases eq_or_ne y 0 with rfl | hy
    · exact h0
    · exact (hf.differentiableAt (isOpen_compl_singleton.mem_nhds hy)).continuousAt
  have hhalf : ∀ s : Set E, IsOpen s → Convex ℝ s → (0 : E) ∉ s →
      HasFDerivWithinAt f (0 : E →L[ℝ] F) (closure s) 0 := fun s hs hcs h0s =>
    hasFDerivWithinAt_closure_of_tendsto_fderiv (hf.mono fun y hy => fun h' => h0s (h' ▸ hy)) hcs hs
      (fun y _ => (hcont y).continuousWithinAt)
      (h.mono_left (nhdsWithin_mono _ fun y hy h' => h0s (h' ▸ hy)))
  have h1 := hhalf {y | 0 < ℓ y} (isOpen_lt continuous_const ℓ.continuous)
    (convex_halfSpace_gt ℓ.isLinear 0) (by simp)
  have h2 := hhalf {y | ℓ y < 0} (isOpen_lt ℓ.continuous continuous_const)
    (convex_halfSpace_lt ℓ.isLinear 0) (by simp)
  have hsub2 : {y : E | ℓ y ≤ 0} ⊆ closure {y : E | ℓ y < 0} := by
    intro y hy
    have := subset_closure_halfSpace (-ℓ) (v := -v) (by simpa using hℓv)
      (show 0 ≤ (-ℓ) y by simpa using hy)
    simpa using this
  refine hasFDerivWithinAt_univ.mp ((h1.union h2).mono fun y _ => ?_)
  rcases le_total 0 (ℓ y) with hy | hy
  · exact Or.inl (subset_closure_halfSpace ℓ hℓv hy)
  · exact Or.inr (hsub2 hy)

variable [FiniteDimensional ℝ E]

/-- **A removable singularity for `C^k`**, `E` finite dimensional: `f` `C^∞` off `0`, continuous
at `0`, with `‖Dʲf(x)‖ → 0` as `x → 0`, `1 ≤ j ≤ k`, is `C^k`. The induction passes to the
directional derivatives `x ↦ Df(x)v`, which satisfy the same hypotheses with `k − 1`. -/
theorem contDiff_of_tendsto_iteratedFDeriv (k : ℕ) :
    ∀ {f : E → F}, ContDiffOn ℝ ∞ f {0}ᶜ → ContinuousAt f 0 →
      (∀ j, 1 ≤ j → j ≤ k →
        Tendsto (fun x => ‖iteratedFDeriv ℝ j f x‖) (𝓝[≠] 0) (𝓝 0)) →
      ContDiff ℝ k f := by
  induction k with
  | zero =>
    intro f hf h0 _
    rw [Nat.cast_zero, contDiff_zero]
    refine continuous_iff_continuousAt.2 fun y => ?_
    rcases eq_or_ne y 0 with rfl | hy
    · exact h0
    · exact (hf.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).continuousAt
  | succ k ih =>
    intro f hf h0 hlim
    have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
    have hdiff : DifferentiableOn ℝ f {0}ᶜ := hf.differentiableOn (by simp)
    have hD : Tendsto (fderiv ℝ f) (𝓝[≠] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have := hlim 1 le_rfl (by omega)
      simpa only [norm_iteratedFDeriv_one] using this
    have hf0 := hasFDerivAt_zero_of_tendsto_fderiv hdiff h0 hD
    have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) {0}ᶜ := hf.fderiv_of_isOpen hopen (by simp)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun y => ?_, by simp, fun v => ?_⟩
    · rcases eq_or_ne y 0 with rfl | hy
      · exact hf0.differentiableAt
      · exact hdiff.differentiableAt (hopen.mem_nhds hy)
    set L : (E →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F v with hL
    have hLv : ‖L‖ ≤ ‖v‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun A => by
      rw [hL, ContinuousLinearMap.apply_apply, mul_comm]
      exact A.le_opNorm v
    refine ih (L.contDiff.comp_contDiffOn hDf) ?_ fun j hj1 hjk => ?_
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have := (L.continuous.tendsto 0).comp hD
      simpa [hf0.fderiv, Function.comp_def, hL] using this
    · have hbound : ∀ᶠ x in 𝓝[≠] (0 : E), ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ f x v) x‖ ≤
          ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) f x‖ := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : ContDiffAt ℝ ∞ (fderiv ℝ f) x := hDf.contDiffAt (hopen.mem_nhds hx)
        have hcomp : (fun x => fderiv ℝ f x v) = L ∘ fderiv ℝ f := rfl
        rw [hcomp, L.iteratedFDeriv_comp_left hx' (by exact_mod_cast le_top),
          ← norm_iteratedFDeriv_fderiv]
        exact (L.norm_compContinuousMultilinearMap_le _).trans
          (mul_le_mul_of_nonneg_right hLv (norm_nonneg _))
      have hlim' := (hlim (j + 1) (by omega) (by omega)).const_mul ‖v‖
      rw [mul_zero] at hlim'
      exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim'

/-- **A removable singularity for `C^∞`**: `f` `C^∞` off `0`, continuous at `0`, with every
`‖Dʲf(x)‖ → 0` as `x → 0`, `j ≥ 1`, is `C^∞`. -/
theorem contDiff_infty_of_tendsto_iteratedFDeriv {f : E → F} (hf : ContDiffOn ℝ ∞ f {0}ᶜ)
    (h0 : ContinuousAt f 0)
    (hlim : ∀ j, 1 ≤ j → Tendsto (fun x => ‖iteratedFDeriv ℝ j f x‖) (𝓝[≠] 0) (𝓝 0)) :
    ContDiff ℝ ∞ f :=
  contDiff_infty.2 fun k =>
    contDiff_of_tendsto_iteratedFDeriv k hf h0 fun j hj _ => hlim j hj

end ClassicalAnalysis
