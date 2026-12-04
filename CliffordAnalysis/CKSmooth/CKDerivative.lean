/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.AnalyticCKExtension

/-!
# Derivatives of monogenic functions, and of CK extensions

The directional derivatives of a monogenic function of `(x₀, x)` are monogenic
(`SmoothCKMonogenicOnNhd.ckDirDeriv`): in coordinates `(∂₀ + D) ∂ᵥ F = ∂ᵥ (∂₀ + D) F = 0` by the
symmetry of second derivatives. Hence [BDS82, 14.10, p. 112] **the CK extension commutes with the
spatial derivatives**: if `F` is monogenic on an open `Ω` with `F(0, x) = f(x)`, then `∂ⱼ F` is
monogenic on `Ω` with `(∂ⱼ F)(0, x) = ∂ⱼ f(x)` (`ckDirDeriv_zero_fst`), so `∂ⱼ f* = (∂ⱼ f)*`, the CK
extension of `∂ⱼ f` being unique on connected open sets meeting `x₀ = 0`; iterating gives `∂ˢ`.
For real-analytic `f` on an open `Ω ⊆ ℝⁿ` this applies to the extension of
`CKSmooth/AnalyticCKExtension.lean` (`exists_ckExtension_dirDeriv`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The directional derivative `∂ᵥ F` of a Clifford-valued function of `(x₀, x)`, in coordinates. -/
def ckDirDeriv (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) (v : ℝ × EuclideanPoint n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (fderiv ℝ (ckCoordinates F) p v)

/-- **Directional derivatives of monogenic functions are monogenic**. -/
theorem SmoothCKMonogenicOnNhd.ckDirDeriv {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω)
    (v : ℝ × EuclideanPoint n) : SmoothCKMonogenicOnNhd (CliffordAnalysis.ckDirDeriv F v) Ω := by
  set G := ckCoordinates F
  obtain ⟨hsm, hD0⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hF
  set d₀ : ℝ × EuclideanPoint n := ((1 : ℝ), (0 : EuclideanPoint n))
  set d : Fin n → ℝ × EuclideanPoint n := fun j => ((0 : ℝ), standardBasisVector j)
  have hcoord : ckCoordinates (CliffordAnalysis.ckDirDeriv F v) = fun q => fderiv ℝ G q v := by
    funext q; simp [CliffordAnalysis.ckDirDeriv, ckCoordinates, G]
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := hsm.fderiv_of_isOpen hΩ (by simp)
  refine (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨?_, fun p hp => ?_⟩
  · rw [hcoord]
    exact (ContinuousLinearMap.apply ℝ _ v).contDiff.comp_contDiffOn hfd
  have hG : ContDiffAt ℝ ∞ G p := hsm.contDiffAt (hΩ.mem_nhds hp)
  have hS : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p :=
    ((hG.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have hap : ∀ w, HasFDerivAt (fun q => fderiv ℝ G q w)
      ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) w).comp
        (fderiv ℝ (fderiv ℝ G) p)) p := fun w =>
    (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) w).hasFDerivAt.comp p hS
  -- `(∂₀ + D) F` in coordinates vanishes near `p`, and so does its derivative
  set H : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n := fun q =>
    fderiv ℝ G q d₀ + ∑ j, cliffordCoordinateMulι j (fderiv ℝ G q (d j))
  have hH : HasFDerivAt H (((ContinuousLinearMap.apply ℝ _ d₀).comp (fderiv ℝ (fderiv ℝ G) p)) +
      ∑ j, (cliffordCoordinateMulι j).comp
        ((ContinuousLinearMap.apply ℝ _ (d j)).comp (fderiv ℝ (fderiv ℝ G) p))) p :=
    (hap d₀).add (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (cliffordCoordinateMulι j).hasFDerivAt.comp p (hap (d j)))
  have hH0 : H =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hΩ.mem_nhds hp] with q hq
    have h := euclideanCliffordCoordinateEquiv_smoothCKDirac
      ((hsm.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp) : DifferentiableAt ℝ G q)
    rw [hD0 hq, Pi.zero_apply, map_zero] at h
    exact h.symm
  have hHv : fderiv ℝ H p v = 0 := by
    rw [hH0.fderiv_eq]
    simp
  rw [hH.fderiv] at hHv
  -- the derivative of `∂ᵥ F`
  have hdv : DifferentiableAt ℝ (ckCoordinates (CliffordAnalysis.ckDirDeriv F v)) p := by
    rw [hcoord]; exact (hap v).differentiableAt
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hdv, Pi.zero_apply, map_zero, hcoord,
    (hap v).fderiv]
  have hsymm := hG.isSymmSndFDerivAt (by simp)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hHv ⊢
  rw [hsymm d₀ v]
  simp only [add_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] at hHv
  rw [← hHv]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsymm]

/-- **On `x₀ = 0` the spatial derivative of an extension is the derivative of the data**: if
`F(0, y) = f(y)` near `x`, then `(∂ⱼ F)(0, x) = ∂ⱼ f(x)`, in coordinates. -/
theorem ckDirDeriv_zero_fst {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (0, x))
    (hf : ∀ᶠ y in 𝓝 x, F (0, y) = f y) (w : EuclideanPoint n) :
    𝔈 (CliffordAnalysis.ckDirDeriv F ((0 : ℝ), w) (0, x)) =
      fderiv ℝ (cliffordCoordinates f) x w := by
  rw [CliffordAnalysis.ckDirDeriv, LinearEquiv.apply_symm_apply]
  have hcomp : cliffordCoordinates f =ᶠ[𝓝 x] (ckCoordinates F) ∘ fun y => ((0 : ℝ), y) := by
    filter_upwards [hf] with y hy
    simp [cliffordCoordinates, ckCoordinates, hy]
  have hin : HasFDerivAt (fun y : EuclideanPoint n => ((0 : ℝ), y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)) x :=
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint n)).hasFDerivAt.congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp)
  rw [hcomp.fderiv_eq, (hF.hasFDerivAt.comp x hin).fderiv]
  simp

/-- **The CK extension commutes with the spatial derivatives** [BDS82, 14.10, p. 112], `n ≥ 1`: for
`f` given near every point of an open `Ω ⊆ ℝⁿ` by a convergent multiple power series, its CK
extension `F` on an open `U ⊇ {0} × Ω` has `∂ⱼ F` monogenic on `U` with `(∂ⱼ F)(0, x) = ∂ⱼ f(x)`. -/
theorem exists_ckExtension_dirDeriv (hn : n ≠ 0) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : ∀ y ∈ Ω, HasMultiPowerSeriesAt f y) :
    ∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
      ∃ F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        SmoothCKMonogenicOnNhd F U ∧ (∀ x ∈ Ω, F (0, x) = f x) ∧
          ∀ w : EuclideanPoint n, SmoothCKMonogenicOnNhd (CliffordAnalysis.ckDirDeriv F (0, w)) U ∧
            ∀ x ∈ Ω, 𝔈 (CliffordAnalysis.ckDirDeriv F (0, w) (0, x)) =
              fderiv ℝ (cliffordCoordinates f) x w := by
  obtain ⟨U, hUo, hU, F, hFm, hF0⟩ :=
    exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hn hf
  refine ⟨U, hUo, hU, F, hFm, hF0, fun w => ⟨hFm.ckDirDeriv hUo (0, w), fun x hx => ?_⟩⟩
  refine ckDirDeriv_zero_fst ((hFm _ (hU x hx)).1.differentiableAt (by simp)) ?_ w
  filter_upwards [hΩ.mem_nhds hx] with y hy
  exact hF0 y hy

end CliffordAnalysis
