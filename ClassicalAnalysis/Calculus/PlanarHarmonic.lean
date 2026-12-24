/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PlanarVekua
public import Mathlib.Analysis.Complex.Harmonic.Analytic

/-!
# Harmonic functions of the plane are smooth

A function `h` of `(t₁, t₂)` of class `C²` on an open set `Ξ` with `Δ_z h = ∂²ₜ₁h + ∂²ₜ₂h = 0`
(`planarLaplacian`) is `C^∞` on `Ξ` (`contDiffOn_of_planarLaplacian_eq_zero`): read on `ℂ` through
`t ↦ t₁ + it₂`, `Δ_z` is mathlib's Laplacian (`laplacian_eq_iteratedFDeriv_complexPlane`), and a
harmonic function on an open set of `ℂ` is real analytic (`HarmonicAt.analyticAt`).

A `C¹` solution `(U, V)` of the anti-Cauchy–Riemann system `∂ₜ₁U + ∂ₜ₂V = 0`, `∂ₜ₁V − ∂ₜ₂U = 0` is
`C^∞` (`contDiffOn_of_antiCauchyRiemann`): `U − iV` is holomorphic. With it,
`planarLaplacian_eq_sum_iteratedFDeriv` and the loss of class under `Δ_zᵏ`
(`contDiffOn_planarLaplacian_iterate`) serve the regularity of the
solutions of `∂_z Δ_zᵘ w = 0` (`FunctionTheory/RealPolyharmonic.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex InnerProductSpace
open scoped ContDiff Laplacian

namespace ClassicalAnalysis

/-- `z ↦ (Re z, Im z)`, the inverse of `t ↦ t₁ + it₂`. -/
private def complexToPlane : ℂ ≃L[ℝ] (Fin 2 → ℝ) :=
  equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

private theorem complexToPlane_apply (z : ℂ) : complexToPlane z = ![z.re, z.im] := by
  ext i; fin_cases i <;> rfl

private theorem complexToPlane_symm_apply (t : Fin 2 → ℝ) :
    complexToPlane.symm t = planeToC t := by
  apply complexToPlane.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, complexToPlane_apply]
  ext i; fin_cases i <;> simp [planeToC]

/-- `∂ᵢ∂ᵢ h = D²h(eᵢ, eᵢ)` where `h` is `C²`. -/
private theorem coordDeriv_coordDeriv_eq {h : (Fin 2 → ℝ) → ℝ} {s : Fin 2 → ℝ}
    (hh : ContDiffAt ℝ 2 h s) (i : Fin 2) :
    coordDeriv i (coordDeriv i h) s = fderiv ℝ (fderiv ℝ h) s (Pi.single i 1) (Pi.single i 1) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ h) s :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hc := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).hasFDerivAt.comp s hD.hasFDerivAt
  show fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)) ∘ fderiv ℝ h) s (Pi.single i 1) = _
  rw [hc.fderiv]
  rfl

/-- **A harmonic function of the plane is smooth**: `C²` on an open `Ξ` with `Δ_z h = 0` gives
`C^∞` on `Ξ`. -/
theorem contDiffOn_of_planarLaplacian_eq_zero {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ 2 h Ξ) (hΔ : ∀ s ∈ Ξ, planarLaplacian h s = 0) :
    ContDiffOn ℝ ∞ h Ξ := by
  set H : ℂ → ℝ := h ∘ complexToPlane
  have hHarm : ∀ s ∈ Ξ, HarmonicAt H (complexToPlane.symm s) := fun s hs => by
    have hpre : IsOpen (complexToPlane ⁻¹' Ξ) := hΞ.preimage complexToPlane.continuous
    have hz : complexToPlane.symm s ∈ complexToPlane ⁻¹' Ξ := by simpa using hs
    refine ⟨?_, ?_⟩
    · have := hh.contDiffAt (hΞ.mem_nhds hs)
      rw [← complexToPlane.apply_symm_apply s] at this
      exact this.comp _ complexToPlane.contDiff.contDiffAt
    · filter_upwards [hpre.mem_nhds hz] with z hz'
      have h2 : ContDiffAt ℝ 2 h (complexToPlane z) := hh.contDiffAt (hΞ.mem_nhds hz')
      rw [laplacian_eq_iteratedFDeriv_complexPlane]
      have key := complexToPlane.iteratedFDerivWithin_comp_right h uniqueDiffOn_univ
        (mem_univ (complexToPlane z)) 2
      rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at key
      simp only [H, key, ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_two_apply]
      have p1 : complexToPlane 1 = Pi.single 0 1 := by
        rw [complexToPlane_apply]; ext j; fin_cases j <;> simp
      have pI : complexToPlane I = Pi.single 1 1 := by
        rw [complexToPlane_apply]; ext j; fin_cases j <;> simp
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousLinearEquiv.coe_coe, p1, pI]
      have := hΔ _ hz'
      simp only [planarLaplacian, coordDeriv_coordDeriv_eq h2] at this
      simpa using this
  intro s hs
  have hA := (HarmonicAt.analyticAt (hHarm s hs)).contDiffAt (n := ∞)
  have : h = H ∘ complexToPlane.symm := by
    funext r; simp [H]
  rw [this]
  exact (hA.comp s complexToPlane.symm.contDiff.contDiffAt).contDiffWithinAt

/-! ## Regularity of the anti-Cauchy–Riemann system -/

/-- **`Δ_z h` in second derivatives**: `Δ_z h(s) = ∑ᵢ D²h(s)(eᵢ, eᵢ)` where `h` is `C²` at `s`. -/
theorem planarLaplacian_eq_sum_iteratedFDeriv {h : (Fin 2 → ℝ) → ℝ} {s : Fin 2 → ℝ}
    (hh : ContDiffAt ℝ 2 h s) :
    planarLaplacian h s = ∑ i, iteratedFDeriv ℝ 2 h s ![Pi.single i 1, Pi.single i 1] := by
  simp only [planarLaplacian, coordDeriv_coordDeriv_eq hh, iteratedFDeriv_two_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- **`∂ᵢ` lowers the class by one**: `h` of class `C^{n+1}` on an open `Ξ` has `∂ᵢh` of class
`Cⁿ` there. -/
private theorem contDiffOn_coordDeriv {d : ℕ} {Ξ : Set (Fin d → ℝ)} (hΞ : IsOpen Ξ) {n : ℕ}
    {h : (Fin d → ℝ) → ℝ} (hh : ContDiffOn ℝ (n + 1 : ℕ) h Ξ) (i : Fin d) :
    ContDiffOn ℝ n (coordDeriv i h) Ξ :=
  (hh.fderiv_of_isOpen hΞ (by norm_cast)).clm_apply contDiffOn_const

/-- **`Δ_zᵏ` lowers the class by `2k`**: `h` of class `C^{2k+n}` on an open `Ξ` has `Δ_zᵏh` of
class `Cⁿ` there. -/
theorem contDiffOn_planarLaplacian_iterate {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) (k n : ℕ)
    {h : (Fin 2 → ℝ) → ℝ} (hh : ContDiffOn ℝ (2 * k + n : ℕ) h Ξ) :
    ContDiffOn ℝ n (planarLaplacian^[k] h) Ξ := by
  induction k generalizing n with
  | zero => simpa using hh
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h2 := ih (n + 2) (by rwa [show 2 * k + (n + 2) = 2 * (k + 1) + n by ring])
    exact (contDiffOn_coordDeriv hΞ (contDiffOn_coordDeriv hΞ h2 0) 0).add
      (contDiffOn_coordDeriv hΞ (contDiffOn_coordDeriv hΞ h2 1) 1)

/-- **A `C¹` solution of the anti-Cauchy–Riemann system is smooth**: `U`, `V` of class `C¹` on an
open `Ξ` with `∂ₜ₁U + ∂ₜ₂V = 0`, `∂ₜ₁V − ∂ₜ₂U = 0` there are `C^∞` there; read on `ℂ`, `U − iV` is
holomorphic. -/
theorem contDiffOn_of_antiCauchyRiemann {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ)
    {U V : (Fin 2 → ℝ) → ℝ} (hU : ContDiffOn ℝ 1 U Ξ) (hV : ContDiffOn ℝ 1 V Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 U t + coordDeriv 1 V t = 0)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 V t - coordDeriv 1 U t = 0) :
    ContDiffOn ℝ ∞ U Ξ ∧ ContDiffOn ℝ ∞ V Ξ := by
  set g : (Fin 2 → ℝ) → ℂ := fun t => (U t : ℂ) - (V t : ℂ) * I
  set S := complexToPlane ⁻¹' Ξ
  have hS : IsOpen S := hΞ.preimage complexToPlane.continuous
  have hd : ∀ t ∈ Ξ, HasFDerivAt g ((ofRealCLM.comp (fderiv ℝ U t)) -
      I • ofRealCLM.comp (fderiv ℝ V t)) t := by
    intro t ht
    have dU := ((hU.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero).hasFDerivAt
    have dV := ((hV.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero).hasFDerivAt
    exact (ofRealCLM.hasFDerivAt.comp t dU).sub ((ofRealCLM.hasFDerivAt.comp t dV).mul_const I)
  have hG : DifferentiableOn ℂ (fun z => g (complexToPlane z)) S := by
    intro z hz
    have ht : complexToPlane z ∈ Ξ := hz
    set t := complexToPlane z
    set a : ℂ := (coordDeriv 0 U t : ℂ) - (coordDeriv 0 V t : ℂ) * I
    refine (hasFDerivAt_of_restrictScalars ℝ (f' := ContinuousLinearMap.smulRight
      (1 : ℂ →L[ℂ] ℂ) a) ((hd t ht).comp z complexToPlane.hasFDerivAt) ?_)
      |>.differentiableAt.differentiableWithinAt
    refine ContinuousLinearMap.ext fun w => ?_
    have e1 := h₁ t ht
    have e2 := h₂ t ht
    simp only [coordDeriv] at e1 e2
    have hV0 : fderiv ℝ V t (Pi.single 0 1) = fderiv ℝ U t (Pi.single 1 1) := by linarith
    have hV1 : fderiv ℝ V t (Pi.single 1 1) = -fderiv ℝ U t (Pi.single 0 1) := by linarith
    have hw : complexToPlane w = w.re • Pi.single 0 1 + w.im • Pi.single 1 1 := by
      rw [complexToPlane_apply]; funext k; fin_cases k <;> simp
    simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearEquiv.coe_coe, hw, map_add, map_smul,
      sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, a, coordDeriv,
      smul_eq_mul, hV0, hV1]
    apply Complex.ext <;> simp
  have hGs : ContDiffOn ℝ ∞ (fun z => g (complexToPlane z)) S :=
    (hG.contDiffOn (n := ∞) hS).restrict_scalars ℝ
  have hg : ContDiffOn ℝ ∞ g Ξ :=
    (hGs.comp complexToPlane.symm.contDiff.contDiffOn fun t ht => by simpa [S] using ht).congr
      fun t _ => by simp
  exact ⟨(reCLM.contDiff.comp_contDiffOn hg).congr fun t _ => by simp [g],
    ((imCLM.contDiff.comp_contDiffOn hg).neg).congr fun t _ => by simp [g]⟩

end ClassicalAnalysis
