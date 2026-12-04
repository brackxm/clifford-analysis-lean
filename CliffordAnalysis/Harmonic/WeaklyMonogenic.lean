/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Morera

/-!
# Continuous distributional solutions of `D f = 0` are monogenic

[BDS82, 17.4.2, p. 144]: since `D D̄ = Δ`, every distributional solution of `D T = 0` in an open
`Ω` is a left monogenic function in `Ω`. Here for `T` a continuous function:

* `sum_cliffordCoordinateMulι_fderiv_convolution_eq_zero` — for `f` solving `D f = 0` weakly in
  `U`, `h` locally integrable and equal to the coordinates of `f` on `B̄(x₀, 3r) ⊆ U`, and `ψ₀`
  smooth with support in `B̄(0, r)`, the mollification `ψ₀ ⋆ h` satisfies `D(ψ₀ ⋆ h) = 0` on
  `B(x₀, r)`: `D(ψ₀ ⋆ h)(y) = ∫ ∑ᵢ ∂ᵢψ₀(y − s) eᵢ h(s) ds` is, with a sign, the weak identity for
  the test function `s ↦ ψ₀(y − s)`;
* `smoothMonogenicOnNhd_of_integral_sum_fderiv_smul_eq_zero` — for `n + 1 ≥ 2`, `f` with
  coordinates continuous on an open `U ⊆ ℝ^{n+1}` and `∫ ∑ᵢ ∂ᵢψ(x) eᵢ f(x) dx = 0` for every
  smooth real `ψ` with compact support in `U` (that is `⟨D f, ψ⟩ = −⟨f, ψ D⟩ = 0`, [BDS82, 17.4.1])
  is monogenic on `U`.

The mollifications being monogenic, the mollification criterion of Morera's theorem
(`smoothMonogenicOnNhd_of_convolution`, Weierstrass' theorem in the limit) concludes.

## Deviations from the source

The source invokes the general theory of elliptic operators for distributions; here `T` is a
continuous function, the identity `D T = 0` is read against real smooth test functions with
compact support, and the proof is the mollification argument of `Harmonic/Morera.lean`. The space
is `ℝ^{n+1}` with `D = ∑ eᵢ ∂ᵢ` and `Cl_{0,n+1}`, the library's model, and `n + 1 ≥ 2`. Balls are
those of the sup norm of `EuclideanPoint (n + 1)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Mollifications of weak solutions are monogenic**: for `f` solving `D f = 0` weakly in `U`,
`h` locally integrable and equal to the coordinates of `f` on `B̄(x₀, 3r) ⊆ U`, and `ψ₀` smooth
with compact support in `B̄(0, r)`, `∑ᵢ eᵢ ∂ᵢ(ψ₀ ⋆ h) = 0` on `B(x₀, r)`. -/
theorem sum_cliffordCoordinateMulι_fderiv_convolution_eq_zero
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))}
    (hweak : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates f x)
        = 0)
    {x₀ : EuclideanPoint (n + 1)} {r : ℝ} (hKU : closedBall x₀ (3 * r) ⊆ U)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hh : LocallyIntegrable h volume) (hhK : EqOn h (cliffordCoordinates f) (closedBall x₀ (3 * r)))
    {ψ₀ : EuclideanPoint (n + 1) → ℝ} (hψ₀ : ContDiff ℝ ∞ ψ₀) (hψ₀c : HasCompactSupport ψ₀)
    (hψ₀s : tsupport ψ₀ ⊆ closedBall 0 r) {y : EuclideanPoint (n + 1)} (hy : y ∈ ball x₀ r) :
    ∑ i, cliffordCoordinateMulι i
      (fderiv ℝ (ψ₀ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y (Pi.single i 1)) = 0 := by
  have hψ₀1 : ContDiff ℝ 1 ψ₀ := hψ₀.of_le (by simp)
  have hd := hψ₀c.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hψ₀1 hh y
  rw [hd.fderiv]
  set A := fderiv ℝ ψ₀ with hAdef
  have hAc : HasCompactSupport A := hψ₀c.fderiv ℝ
  have hAcont : Continuous A := hψ₀1.continuous_fderiv one_ne_zero
  -- the test function `s ↦ ψ₀(y − s)`
  set ψ : EuclideanPoint (n + 1) → ℝ := fun s => ψ₀ (y - s) with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hψ₀.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hψ₀c.comp_homeomorph (Homeomorph.subLeft y)
  have hψsupp : tsupport ψ ⊆ closedBall y r := by
    refine closure_minimal (fun s hs => ?_) isClosed_closedBall
    have h1 : y - s ∈ tsupport ψ₀ := subset_tsupport _ hs
    have h2 := hψ₀s h1
    rw [mem_closedBall, dist_zero_right] at h2
    rw [mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
    exact h2
  have hsubK : closedBall y r ⊆ closedBall x₀ (3 * r) := by
    intro s hs
    rw [mem_closedBall] at hs ⊢
    have := dist_triangle s y x₀
    have hy' : dist y x₀ < r := hy
    have hr : 0 ≤ r := le_trans dist_nonneg hs
    linarith
  have hfdψ : ∀ s, fderiv ℝ ψ s = -A (y - s) := by
    intro s
    have h1 := ((hψ₀1.differentiable one_ne_zero) (y - s)).hasFDerivAt.comp s
      ((hasFDerivAt_const y s).sub (hasFDerivAt_id s))
    have h2 : (fderiv ℝ ψ₀ (y - s)).comp (0 - ContinuousLinearMap.id ℝ _) = -A (y - s) := by
      ext v; simp [A]
    rw [h2] at h1
    exact h1.fderiv
  -- the derivative of the convolution, in each direction
  have hint : ∀ i, Integrable fun s => A (y - s) (Pi.single i 1) • h s := by
    intro i
    have hci : HasCompactSupport fun t => A t (Pi.single i 1) :=
      hAc.comp_left (g := fun T : EuclideanPoint (n + 1) →L[ℝ] ℝ => T (Pi.single i 1)) (by simp)
    have hex := hci.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hAcont.clm_apply continuous_const) hh y
    have := hex.integrable.comp_sub_left y
    simpa [sub_sub_cancel] using this
  have hconv : ∀ i, ((A ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).precompL _, volume] h) y)
      (Pi.single i 1) = ∫ s, A (y - s) (Pi.single i 1) • h s := by
    intro i
    have hex := hAc.convolutionExists_left
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (EuclideanPoint (n + 1))) hAcont hh y
    rw [convolution_def, ContinuousLinearMap.integral_apply hex.integrable,
      ← integral_sub_left_eq_self (fun s => A (y - s) (Pi.single i 1) • h s) volume y]
    simp [sub_sub_cancel]
  simp only [hconv]
  have hsum : ∑ i, cliffordCoordinateMulι i (∫ s, A (y - s) (Pi.single i 1) • h s) =
      ∫ s, ∑ i, cliffordCoordinateMulι i (A (y - s) (Pi.single i 1) • h s) := by
    rw [integral_finsetSum _ fun i _ => (cliffordCoordinateMulι i).integrable_comp (hint i)]
    exact Finset.sum_congr rfl fun i _ => ((cliffordCoordinateMulι i).integral_comp_comm
      (hint i)).symm
  rw [hsum]
  have hpt : ∀ s, ∑ i, cliffordCoordinateMulι i (A (y - s) (Pi.single i 1) • h s) =
      -∑ i, fderiv ℝ ψ s (Pi.single i 1) •
        cliffordCoordinateMulι i (cliffordCoordinates f s) := by
    intro s
    by_cases hs : s ∈ tsupport ψ
    · have hhs : h s = cliffordCoordinates f s := hhK (hsubK (hψsupp hs))
      simp only [hfdψ, hhs, map_smul, neg_apply, neg_smul, Finset.sum_neg_distrib, neg_neg]
    · have h0 : fderiv ℝ ψ s = 0 := fderiv_of_notMem_tsupport ℝ hs
      have h0' : A (y - s) = 0 := by
        rw [hfdψ] at h0; exact neg_eq_zero.1 h0
      simp [h0, h0']
  simp_rw [hpt]
  rw [integral_neg, hweak ψ hψ hψc (hψsupp.trans (hsubK.trans hKU)), neg_zero]

/-- **[BDS82, 17.4.2, p. 144], for continuous functions**: for `n + 1 ≥ 2`, a function `f` whose
coordinates are continuous on an open `U` and which solves `D f = 0` in the sense of
distributions, `∫ ∑ᵢ ∂ᵢψ(x) eᵢ f(x) dx = 0` for every smooth real `ψ` with compact support in `U`,
is monogenic on `U`. -/
theorem smoothMonogenicOnNhd_of_integral_sum_fderiv_smul_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hweak : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ U →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates f x)
        = 0) :
    SmoothMonogenicOnNhd f U := by
  refine smoothMonogenicOnNhd_of_convolution hn hU hf fun x₀ r hr0 hKU φ hφ h hh hhK => ?_
  set g := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h with hgdef
  have hgs : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hh.locallyIntegrable
  set F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y =>
    (euclideanCliffordCoordinateEquiv (n + 1)).symm (g y)
  have hFc : cliffordCoordinates F = g := by
    funext y; simp [cliffordCoordinates_apply, F]
  intro y hy
  have hDF : DifferentiableAt ℝ (cliffordCoordinates F) y := by
    rw [hFc]; exact (hgs.differentiable (by simp)) y
  have key := sum_cliffordCoordinateMulι_fderiv_convolution_eq_zero hweak hKU
    hh.locallyIntegrable hhK φ.contDiff_normed φ.hasCompactSupport_normed
    (by rw [φ.tsupport_normed_eq (μ := volume)]; exact closedBall_subset_closedBall hφ) hy
  have h2 := cliffordCoordinates_smoothDirac_apply hDF
  rw [hFc] at h2
  simp only [ContinuousLinearMap.comp_apply] at h2
  rw [key, cliffordCoordinates_apply] at h2
  simpa using h2

end CliffordAnalysis
