/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.CKPrimitive

/-!
# Smooth conjugate harmonic functions

[BDS02, Theorem 1, p. 1559]: for `U` harmonic on an open `Ω ⊂ ℝ^{m+1}` normal with respect to the
`e₀`-direction, there is a harmonic `V` conjugate to `U`: `U + e₀V` is monogenic, that is
[BDS02, (7), p. 1558]

`∂₀ V + D U = 0`,   `D V + ∂₀ U = 0`.

In the CK model (`CK/ConjugatePotential.lean`, where the polynomial case is proved, explains the
reading of `e₀`) this is `exists_conjugateHarmonic_smooth`, `n + 1 ≥ 2`, on every open `Ω` containing
with each `(t, x)` the segment from `(0, x)` — the source's normal domains with `x₀* = 0` — for `U`
with harmonic coordinates; `V` is harmonic and `U + V` monogenic. Two conjugates differ by a `W`
with `∂₀ W = 0` and `D W = 0` (`smoothCKTimeDerivative_sub_eq_zero_of_conjugate`), the source's
remark on p. 1558.

The proof is not the source's. It splits `U = F₁ + F₂` with `(∂₀ + D) F₁ = 0` and `(∂₀ − D) F₂ = 0`
[BDS82, 28.2] (`exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero`) and takes
`V = F₁ − F₂`: then `∂₀ V + D U = (∂₀ + D) F₁ − (∂₀ − D) F₂` and `D V + ∂₀ U = (∂₀ + D) F₁ + (∂₀ − D) F₂`.
The source's potential `H = ∫_{x₀*}^{x₀} U − h` with `Δ_x h = ∂₀ U(x₀*, ·)` is not constructed; the
solvability on open sets it needs enters through the splitting, which rests on `D f = g` on open
sets (`Hardy/DiracSolvabilityOpen.lean`). [BDS02, Corollary 1], the vector-valued conjugate of a
real `U`, is not formalized.
-/

noncomputable section

open Filter Topology Set InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

/-- `D` of the slices in coordinates. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    euclideanCliffordCoordinateEquiv n (smoothCKSpatialDirac F p) =
      ∑ j, cliffordCoordinateMulι j
        (fderiv ℝ (ckCoordinates F) p ((0 : ℝ), standardBasisVector j)) := by
  have h := euclideanCliffordCoordinateEquiv_smoothCKDirac hF
  rw [smoothCKDirac, map_add, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF] at h
  exact add_left_cancel h

/-- Coordinates of a difference. -/
theorem ckCoordinates_sub (F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ckCoordinates (fun q => F q - G q) = ckCoordinates F - ckCoordinates G := by
  funext q; simp [ckCoordinates]

/-- `∂₀` is additive at points of differentiability. -/
theorem smoothCKTimeDerivative_sub_apply {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKTimeDerivative (fun q => F q - G q) p =
      smoothCKTimeDerivative F p - smoothCKTimeDerivative G p := by
  have hFG : DifferentiableAt ℝ (ckCoordinates (fun q => F q - G q)) p := by
    rw [ckCoordinates_sub]; exact hF.sub hG
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_sub, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hFG,
    euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hF,
    euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hG, ckCoordinates_sub,
    fderiv_sub hF hG]
  rfl

/-- `D` of the slices is additive at points of differentiability. -/
theorem smoothCKSpatialDirac_sub_apply {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (hG : DifferentiableAt ℝ (ckCoordinates G) p) :
    smoothCKSpatialDirac (fun q => F q - G q) p =
      smoothCKSpatialDirac F p - smoothCKSpatialDirac G p := by
  have hFG : DifferentiableAt ℝ (ckCoordinates (fun q => F q - G q)) p := by
    rw [ckCoordinates_sub]; exact hF.sub hG
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_sub, euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hFG,
    euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hF,
    euclideanCliffordCoordinateEquiv_smoothCKSpatialDirac hG, ← Finset.sum_sub_distrib,
    ckCoordinates_sub, fderiv_sub hF hG]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_apply, map_sub]

/-- **Smooth conjugate harmonic functions** [BDS02, Theorem 1, p. 1559], in the CK model,
`n + 1 ≥ 2`: for `U` with harmonic coordinates on an open `Ω ⊆ ℝ × ℝ^{n+1}` containing with each
`(t, x)` the segment from `(0, x)` — the source's normal domains with `x₀* = 0` — there is `V`, harmonic
on `Ω`, with the system [BDS02, (7), p. 1558]
`∂₀ V + D U = 0`, `D V + ∂₀ U = 0`, and `U + V` monogenic. With `U = F₁ + F₂`, `F₁` monogenic and `F₂`
conjugate-monogenic (`exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero`),
`V = F₁ − F₂`. -/
theorem exists_conjugateHarmonic_smooth (hn : 2 ≤ n + 1) {Ω : Set (ℝ × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {U : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ V : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      HarmonicOnNhd (ckCoordinates V ∘ ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω) ∧
      SmoothCKMonogenicOnNhd (fun p => U p + V p) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0 := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hUF⟩ :=
    exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero hn hΩ hseg hU
  have hUfun : U = fun p => F₁ p + F₂ p := funext hUF
  have hF₂fun : F₂ = fun p => U p - F₁ p := funext fun p => by rw [hUF p, add_sub_cancel_left]
  obtain ⟨hs₁, hD₁⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hF₁
  have hdU : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates U) p := fun p hp => by
    have hy : (ckSpaceEquiv (n + 1)).symm p ∈ ckSpaceEquiv (n + 1) ⁻¹' Ω := by simpa using hp
    have h := (contDiffAt_of_harmonicAt_pi (by omega) (hU _ hy)).comp p
      (ckSpaceEquiv (n + 1)).symm.contDiff.contDiffAt
    rw [show (ckCoordinates U ∘ ckSpaceEquiv (n + 1)) ∘ (ckSpaceEquiv (n + 1)).symm =
      ckCoordinates U from funext fun x => by simp] at h
    exact h.differentiableAt (by simp)
  have hd₁ : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates F₁) p := fun p hp =>
    (hs₁.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hd₂ : ∀ p ∈ Ω, DifferentiableAt ℝ (ckCoordinates F₂) p := fun p hp => by
    rw [hF₂fun, ckCoordinates_sub]; exact (hdU p hp).sub (hd₁ p hp)
  refine ⟨fun p => F₁ p - F₂ p, ?_, ?_, fun p hp => ?_⟩
  · -- `V = 2 F₁ − U`
    have hV : ckCoordinates (fun p => F₁ p - F₂ p) ∘ ckSpaceEquiv (n + 1) =
        (2 : ℝ) • (ckCoordinates F₁ ∘ ckSpaceEquiv (n + 1)) - ckCoordinates U ∘ ckSpaceEquiv (n + 1) := by
      funext y
      simp only [Function.comp_apply, ckCoordinates, Pi.sub_apply, Pi.smul_apply, hF₂fun, map_sub]
      rw [two_smul]; abel
    rw [hV]
    exact ((harmonicOnNhd_ckCoordinates_comp hΩ hF₁).const_smul).sub hU
  · have h2 : (fun p => U p + (F₁ p - F₂ p)) = fun p => (2 : ℝ) • F₁ p := by
      funext p; rw [hUF p, two_smul]; abel
    rw [h2]
    exact hF₁.const_smul hΩ 2
  · have e₁ : smoothCKTimeDerivative F₁ p + smoothCKSpatialDirac F₁ p = 0 := hD₁ hp
    have e₂ : smoothCKTimeDerivative F₂ p - smoothCKSpatialDirac F₂ p = 0 := hF₂ p hp
    have hT : smoothCKTimeDerivative F₂ p = smoothCKTimeDerivative U p - smoothCKTimeDerivative F₁ p := by
      rw [hF₂fun]; exact smoothCKTimeDerivative_sub_apply (hdU p hp) (hd₁ p hp)
    have hS : smoothCKSpatialDirac F₂ p = smoothCKSpatialDirac U p - smoothCKSpatialDirac F₁ p := by
      rw [hF₂fun]; exact smoothCKSpatialDirac_sub_apply (hdU p hp) (hd₁ p hp)
    rw [smoothCKTimeDerivative_sub_apply (hd₁ p hp) (hd₂ p hp),
      smoothCKSpatialDirac_sub_apply (hd₁ p hp) (hd₂ p hp)]
    constructor
    · calc smoothCKTimeDerivative F₁ p - smoothCKTimeDerivative F₂ p + smoothCKSpatialDirac U p
          = (smoothCKTimeDerivative F₁ p + smoothCKSpatialDirac F₁ p) -
              (smoothCKTimeDerivative F₂ p - smoothCKSpatialDirac F₂ p) := by rw [hS]; abel
        _ = 0 := by rw [e₁, e₂, sub_zero]
    · calc smoothCKSpatialDirac F₁ p - smoothCKSpatialDirac F₂ p + smoothCKTimeDerivative U p
          = (smoothCKTimeDerivative F₁ p + smoothCKSpatialDirac F₁ p) +
              (smoothCKTimeDerivative F₂ p - smoothCKSpatialDirac F₂ p) := by rw [hT]; abel
        _ = 0 := by rw [e₁, e₂, add_zero]

/-- **The conjugate is unique up to a function monogenic in `x` and constant in `x₀`**
[BDS02, p. 1558]: two solutions `V`, `V'` of [BDS02, (7)] for the same `U` differ by `W = V − V'` with
`∂₀ W = 0` and `D W = 0`. -/
theorem smoothCKTimeDerivative_sub_eq_zero_of_conjugate
    {U V V' : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hV : DifferentiableAt ℝ (ckCoordinates V) p) (hV' : DifferentiableAt ℝ (ckCoordinates V') p)
    (h₁ : smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0)
    (h₁' : smoothCKTimeDerivative V' p + smoothCKSpatialDirac U p = 0)
    (h₂ : smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0)
    (h₂' : smoothCKSpatialDirac V' p + smoothCKTimeDerivative U p = 0) :
    smoothCKTimeDerivative (fun q => V q - V' q) p = 0 ∧
      smoothCKSpatialDirac (fun q => V q - V' q) p = 0 := by
  rw [smoothCKTimeDerivative_sub_apply hV hV', smoothCKSpatialDirac_sub_apply hV hV']
  constructor
  · rw [eq_neg_of_add_eq_zero_left h₁, eq_neg_of_add_eq_zero_left h₁', sub_self]
  · rw [eq_neg_of_add_eq_zero_left h₂, eq_neg_of_add_eq_zero_left h₂', sub_self]

end CliffordAnalysis
