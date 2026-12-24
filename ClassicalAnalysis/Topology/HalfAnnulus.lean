/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Annuli about a real point

The annulus `A = {r₁ < |z − x₀| < r₂}`, `x₀ ∈ ℝ`, `0 ≤ r₁ < r₂`, is connected
(`isPreconnected_annulus`) and its upper half `A ∩ {Im z > 0}` is simply connected
(`isSimplyConnected_annulus_inter_upper`), although `A` is not: polar coordinates `z = x₀ + e^w`
map a convex strip, resp. rectangle, onto them. This is the example of an axially symmetric slice
domain that is not vertically convex towards the real axis on which the inverse Fueter–Sce theorem
of `CliffordAnalysis/GeneralizedPower/FueterSceInverseGlobal.lean` applies.
-/

@[expose] public section

noncomputable section

open Complex Set

open scoped Pointwise

namespace ClassicalAnalysis

/-- The strip `{w : r₁ < e^{Re w} < r₂}`, the logarithm of the annulus `r₁ < |z| < r₂`, is convex. -/
theorem convex_exp_re_mem (r₁ r₂ : ℝ) :
    Convex ℝ {w : ℂ | r₁ < Real.exp w.re ∧ Real.exp w.re < r₂} := by
  have hI : Convex ℝ {t : ℝ | r₁ < Real.exp t ∧ Real.exp t < r₂} :=
    convex_iff_ordConnected.2 ⟨fun x hx y hy t ht =>
      ⟨lt_of_lt_of_le hx.1 (Real.exp_le_exp.2 ht.1), lt_of_le_of_lt (Real.exp_le_exp.2 ht.2) hy.2⟩⟩
  exact hI.linear_preimage Complex.reLm

/-- The annulus `r₁ < |z − x₀| < r₂` is `x₀ + exp` of the strip `r₁ < e^{Re w} < r₂`. -/
theorem annulus_eq_image {x₀ r₁ : ℝ} (hr₁ : 0 ≤ r₁) (r₂ : ℝ) :
    {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂} =
      (x₀ : ℂ) +ᵥ (exp '' {w : ℂ | r₁ < Real.exp w.re ∧ Real.exp w.re < r₂}) := by
  ext z
  rw [mem_vadd_set]
  constructor
  · rintro ⟨h1, h2⟩
    have hu : z - x₀ ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
    refine ⟨z - x₀, ⟨log (z - x₀), ?_, exp_log hu⟩, by simp⟩
    rw [mem_ofPred_eq, log_re, Real.exp_log (norm_pos_iff.2 hu)]
    exact ⟨h1, h2⟩
  · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
    simpa [norm_exp] using hw

/-- **An annulus is connected.** -/
theorem isPreconnected_annulus (x₀ r₁ r₂ : ℝ) (hr₁ : 0 ≤ r₁) :
    IsPreconnected {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂} := by
  rw [annulus_eq_image hr₁]
  have h := ((convex_exp_re_mem r₁ r₂).isPreconnected.image _ continuous_exp.continuousOn)
  have h2 := h.image _ (continuous_const_vadd (x₀ : ℂ)).continuousOn
  rwa [image_vadd] at h2

/-- **The upper half of an annulus about a real point is simply connected**: it is
`x₀ + exp` of the rectangle `r₁ < e^{Re w} < r₂`, `0 < Im w < π`, on which `exp` is a homeomorphism
onto its image (`Complex.expOpenPartialHomeomorph`). -/
theorem isSimplyConnected_annulus_inter_upper {x₀ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) :
    IsSimplyConnected ({z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂} ∩ {z : ℂ | 0 < z.im}) := by
  set R := {w : ℂ | r₁ < Real.exp w.re ∧ Real.exp w.re < r₂} ∩ {w : ℂ | 0 < w.im ∧ w.im < Real.pi}
  have hI : Convex ℝ {w : ℂ | 0 < w.im ∧ w.im < Real.pi} :=
    (convex_iff_ordConnected.2 (ordConnected_Ioo (a := (0 : ℝ)) (b := Real.pi))).linear_preimage
      Complex.imLm
  have hRc : Convex ℝ R := (convex_exp_re_mem r₁ r₂).inter hI
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between h12
  have hρ : 0 < ρ := lt_of_le_of_lt hr₁ hρ1
  have hRne : R.Nonempty := ⟨(Real.log ρ : ℂ) + (Real.pi / 2 : ℝ) * I, by
    refine ⟨?_, ?_⟩ <;> simp [Real.exp_log hρ, hρ1, hρ2, Real.pi_pos]⟩
  have hR : IsSimplyConnected R := by
    have := hRc.contractibleSpace hRne
    exact (inferInstance : SimplyConnectedSpace R)
  have hsrc : R ⊆ expOpenPartialHomeomorph.source := fun w hw =>
    ⟨by linarith [hw.2.1, Real.pi_pos], hw.2.2⟩
  have hexp : IsSimplyConnected (exp '' R) := by
    have e := expOpenPartialHomeomorph.homeomorphOfImageSubsetSource hsrc rfl
    exact e.toHomotopyEquiv.simplyConnectedSpace_iff.1 hR
  have heq : {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂} ∩ {z : ℂ | 0 < z.im} =
      (x₀ : ℂ) +ᵥ (exp '' R) := by
    ext z
    rw [mem_vadd_set]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have hu : z - x₀ ≠ 0 := fun h => by rw [h, norm_zero] at h1; linarith
      have him : 0 < (z - x₀).im := by simpa using h3
      refine ⟨z - x₀, ⟨log (z - x₀), ⟨?_, ?_⟩, exp_log hu⟩, by simp⟩
      · rw [mem_ofPred_eq, log_re, Real.exp_log (norm_pos_iff.2 hu)]
        exact ⟨h1, h2⟩
      · rw [mem_ofPred_eq, log_im]
        refine ⟨lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun h => ?_,
          lt_of_le_of_ne (arg_le_pi _) fun h => ?_⟩
        · have := arg_eq_zero_iff.1 h.symm; linarith [this.2]
        · have := arg_eq_pi_iff.1 h; linarith [this.2]
    · rintro ⟨u, ⟨w, ⟨hw1, hw2⟩, rfl⟩, rfl⟩
      refine ⟨by simpa [norm_exp] using hw1, ?_⟩
      have : 0 < (exp w).im := by
        rw [exp_im]; exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi hw2.1 hw2.2)
      simpa using this
  rw [heq]
  exact isSimplyConnected_vadd_set_iff.2 hexp

end ClassicalAnalysis
