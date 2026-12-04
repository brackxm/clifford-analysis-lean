/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The integral of a coordinate derivative of a function vanishing at infinity

Clifford-free.  For `F : ℝⁿ → G` with a derivative `F'` along the `j`-th coordinate lines,
`F'` integrable and `F → 0` at infinity,

`∫ F' = 0`

(`integral_eq_zero_of_hasDerivAt_update`), by Fubini and `∫_ℝ f′ = f(∞) − f(−∞)` on almost every line.
No integrability of `F` itself is needed: this is the Stokes argument of [BDeSS04b, Propositions 1–2]
with the boundary term at infinity vanishing by the decay of `F` alone.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Bornology

namespace ClassicalAnalysis

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- `t ↦ (t inserted at j) y` tends to infinity as `|t| → ∞`. -/
theorem tendsto_insertNth_cobounded {n : ℕ} (j : Fin (n + 1)) (y : Fin n → ℝ) :
    Tendsto (fun t : ℝ => (Fin.insertNth j t y : Fin (n + 1) → ℝ)) atTop (cobounded _) ∧
      Tendsto (fun t : ℝ => (Fin.insertNth j t y : Fin (n + 1) → ℝ)) atBot (cobounded _) := by
  have hle : ∀ t : ℝ, |t| ≤ ‖(Fin.insertNth j t y : Fin (n + 1) → ℝ)‖ := fun t => by
    have := norm_le_pi_norm (Fin.insertNth j t y : Fin (n + 1) → ℝ) j
    simpa [Real.norm_eq_abs] using this
  constructor
  · rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun t => (le_abs_self t).trans (hle t)) tendsto_id
  · rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (fun t => (neg_le_abs t).trans (hle t)) tendsto_neg_atBot_atTop

/-- **The integral of a coordinate derivative vanishes**: if `t ↦ F(x with xⱼ = t)` has the derivative
`F'(x)` at `xⱼ` for every `x`, `F'` is integrable and `F → 0` at infinity, then `∫ F' = 0`. -/
theorem integral_eq_zero_of_hasDerivAt_update {n : ℕ} {F F' : (Fin n → ℝ) → G} (j : Fin n)
    (hd : ∀ x, HasDerivAt (fun t => F (Function.update x j t)) (F' x) (x j)) (hF' : Integrable F')
    (hlim : Tendsto F (cobounded _) (𝓝 0)) : ∫ x, F' x = 0 := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := j.pos; omega⟩
  have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
  rw [← hmp.symm.integral_comp (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm.measurableEmbedding]
  have hint : Integrable (fun p : ℝ × (Fin n → ℝ) => F' ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm p))
      ((volume : Measure ℝ).prod (Measure.pi fun _ => volume)) :=
    (hmp.symm.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j).symm.measurableEmbedding).2
      hF'
  rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = (volume : Measure ℝ).prod (Measure.pi fun _ => volume) from rfl,
    integral_prod_symm _ hint]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hint.prod_left_ae] with y hy
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply] at hy ⊢
  have hder : ∀ t : ℝ, HasDerivAt (fun s => F (Fin.insertNth j s y)) (F' (Fin.insertNth j t y)) t := by
    intro t
    have := hd (Fin.insertNth j t y)
    simp only [Fin.insertNth_apply_same, Fin.update_insertNth] at this
    exact this
  have h1 := (tendsto_insertNth_cobounded j y)
  rw [integral_of_hasDerivAt_of_tendsto hder hy (hlim.comp h1.2) (hlim.comp h1.1), sub_zero]
  rfl

end ClassicalAnalysis
