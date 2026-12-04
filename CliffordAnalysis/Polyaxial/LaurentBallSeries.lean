/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentBallSeriesC1

/-!
# Polyaxially monogenic functions on a ball as Laurent series

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}` with any block sizes `m_j ≥ 1`, this file characterizes the
monogenic functions on `B(0, R)` through the Laurent equations (2.9) of [DSS92, II.2.3.4, p. 239],
in the source's variables: a radial sum `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` with radially regular
coefficients, differentiable where all `s_j > 0`, is monogenic on the whole ball iff its building
blocks `r^{σ+k} G_{σ,i}(r²)` satisfy (2.9) at positive radii; a locally uniform limit of finite sums
of such radial sums over the orders is monogenic; and every monogenic function on the ball is such a
series, through the radial coefficients `G̃` of its pieces. Blocks of size 2 and (2.14) are
`Polyaxial/Toroidal/ToroidalLaurentBallCharacterization.lean` and
`Polyaxial/Toroidal/ToroidalLaurentBallSeriesC1.lean`.

* `smoothDirac_polyRadialSum_eq_zero_on_ball_iff_laurentRadial` — **monogenic on the ball iff
  (2.9)**, for radially regular coefficients differentiable at positive radii.
* `polyaxial_series_smoothMonogenicOnNhd` — **the series converse**: a locally uniform limit of
  finite sums over the orders of such radial sums satisfying (2.9) is monogenic on the ball.
* `polyaxial_series_of_monogenic` — **the forward direction**: for `f` monogenic near `B(0, R)` and
  an enumeration of the orders, the radial coefficients `G̃` of `f` are radially regular,
  differentiable at positive radii, satisfy (2.9) at positive radii, and their radial sums sum to
  `f` locally uniformly on the ball.

## Deviations from the source

The source states (2.9) for the pieces of a monogenic function and does not state a converse or
discuss the block axes. The coefficients are read through bases `P_i` of the `M⁺_{(k)}`, and their
regularity is `RadialRegular` together with differentiability where all `s_j > 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- **Monogenic on the ball iff (2.9)** ([DSS92, II.2.3.4, (2.9), p. 239]), `m_j ≥ 1`: for
coefficients `G_{σ,i}` radially regular on `{s ≥ 0, √(∑_j s_j) < R}` with partial derivatives
`D_j G_{σ,i}`, differentiable with derivative `(D_j G_{σ,i})_j` where all `s_j > 0`, the radial sum
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` is monogenic on `B(0, R)`, block axes included, iff (2.9) holds for
the building blocks `r^{σ+k} G_{σ,i}(r²)` at every `τ`, every `i` and all positive radii with
`√(∑_j ρ_j²) < R`. -/
theorem smoothDirac_polyRadialSum_eq_zero_on_ball_iff_laurentRadial (hm : ∀ j, 0 < m j)
    (k : Fin N → ℕ) (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    (DG : (Fin N → Bool) → Fin (polySignDim m k) → Fin N → (Fin N → ℝ) → ℝ) {R : ℝ}
    (hreg : ∀ σ i, RadialRegular (G σ i) (DG σ i) {s | Real.sqrt (∑ j, s j) < R})
    (hdiff : ∀ σ i, ∀ s ∈ polyRadialDomain N R,
      HasFDerivAt (G σ i) (radialDerivCLM (DG σ i) s) s) :
    Set.EqOn (smoothDirac (polyRadialSum m k G)) 0
        ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) ↔
      ∀ τ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R →
        polyaxialLaurentRadial m k
          (fun σ r => (∏ l, r l ^ ((σ l).toNat + k l)) * G σ i (fun l => r l ^ 2)) τ ρ = 0 := by
  have hpos : ∀ s ∈ polyRadialDomain N R, ∀ j, 0 < s j := fun s hs => hs.1
  have hV : IsOpen (polyRadialDomain N R) := isOpen_polyRadialDomain R
  have hdiffOn : ∀ σ i, DifferentiableOn ℝ (G σ i) (polyRadialDomain N R) := fun σ i s hs =>
    (hdiff σ i s hs).differentiableAt.differentiableWithinAt
  have key := smoothDirac_polyRadialSum_eq_zero_iff_laurentRadial hm k G hpos hdiffOn hV
  have hsub : polyBlockRadiusSq m ⁻¹' polyRadialDomain N R ⊆
      (euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R := fun x hx =>
    mem_ball_of_polyBlockRadiusSq hx.2
  constructor
  · intro h τ i ρ hρ hρR
    exact key.1 (h.mono hsub) τ i ρ hρ ((sq_mem_polyRadialDomain_iff hρ).2 hρR)
  · intro h
    have hmono := key.2 fun τ i ρ hρ hρV => h τ i ρ hρ ((sq_mem_polyRadialDomain_iff hρ).1 hρV)
    have hL := (smoothDirac_polyRadialSum_eq_zero_iff hm k _ hpos hdiffOn hV).1 hmono
    have hU : IsOpen {s : Fin N → ℝ | Real.sqrt (∑ j, s j) < R} :=
      isOpen_lt (by fun_prop) continuous_const
    refine (smoothDirac_polyRadialSum_eq_zero_of_radialRegular k G DG hU hreg
      fun τ i s hs hs0 => ?_).mono fun x hx => ?_
    · rw [← hL τ i s ⟨hs0, hs⟩]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [polyaxialLaurentCoeffOfDeriv, polyaxialLaurentCoeffSmooth,
        (hdiff _ i s ⟨hs0, hs⟩).fderiv]
    · rw [Set.mem_preimage, mem_ball_zero_iff, norm_symm_eq_sqrt_sum_polyBlockRadiusSq] at hx
      exact hx

/-- **Polyaxial Laurent series on a ball** ([DSS92, II.2.3.4, (2.9), p. 239; II.0.2.2,
Theorem 2 (i), p. 148]), `m_j ≥ 1`, `m ≥ 2`: for orders `e(0), e(1), …` and coefficients
`G_{n,σ,i}` with partial derivatives `D_j G_{n,σ,i}` radially regular on
`{s ≥ 0, √(∑_j s_j) < R}`, differentiable with derivative `(D_j G_{n,σ,i})_j` where all `s_j > 0`,
and satisfying (2.9) at positive radii: a locally uniform limit `f` on `B(0, R)` of the partial
sums `∑_{n < M} ∑_σ x^σ ∑_i G_{n,σ,i}(r²) P_i` is monogenic on `B(0, R)`. -/
theorem polyaxial_series_smoothMonogenicOnNhd (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
    (e : ℕ → Fin N → ℕ)
    (G : (n : ℕ) → (Fin N → Bool) → Fin (polySignDim m (e n)) → (Fin N → ℝ) → ℝ)
    (DG : (n : ℕ) → (Fin N → Bool) → Fin (polySignDim m (e n)) → Fin N → (Fin N → ℝ) → ℝ)
    {R : ℝ}
    (hreg : ∀ n σ i, RadialRegular (G n σ i) (DG n σ i) {s | Real.sqrt (∑ j, s j) < R})
    (hdiff : ∀ n σ i, ∀ s ∈ polyRadialDomain N R,
      HasFDerivAt (G n σ i) (radialDerivCLM (DG n σ i) s) s)
    (h29 : ∀ n τ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R →
      polyaxialLaurentRadial m (e n)
        (fun σ r => (∏ l, r l ^ ((σ l).toNat + e n l)) * G n σ i (fun l => r l ^ 2)) τ ρ = 0)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hlim : TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinatesL2 (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (G n) x))
      (cliffordCoordinatesL2 f) atTop (ball 0 R)) :
    SmoothMonogenicOnNhd f ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) :=
  polyRadialSum_series_smoothMonogenicOnNhd hn e G DG hreg (fun n =>
    (smoothDirac_polyRadialSum_eq_zero_on_ball_iff_laurentRadial hm (e n) (G n) (DG n)
      (hreg n) (hdiff n)).2 (h29 n)) hlim

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **Monogenic functions on the ball are polyaxial Laurent series** ([DSS92, II.2.3.4, (2.9),
p. 239]), `m_j ≥ 1`, `m ≥ 2`: for `f` monogenic near `B(0, R)` and an enumeration `e` of the
orders, the radial coefficients `G̃_{σ,i}` of order `e(n)` of `f` satisfy every hypothesis of
`polyaxial_series_smoothMonogenicOnNhd`: radially regular, differentiable at positive radii, (2.9)
at positive radii, and partial sums tending to `f` locally uniformly on the ball. -/
theorem polyaxial_series_of_monogenic (e : ℕ ≃ (Fin N → ℕ)) :
    (∀ n σ i, RadialRegular (polySignRadialSeries m f σ (e n) i)
      (polySignRadialSeriesDeriv m f σ (e n) i) {s | Real.sqrt (∑ j, s j) < R}) ∧
    (∀ n σ i, ∀ s ∈ polyRadialDomain N R,
      HasFDerivAt (polySignRadialSeries m f σ (e n) i)
        (radialDerivCLM (polySignRadialSeriesDeriv m f σ (e n) i) s) s) ∧
    (∀ n τ i, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → Real.sqrt (∑ l, ρ l ^ 2) < R →
      polyaxialLaurentRadial m (e n) (fun σ r => (∏ l, r l ^ ((σ l).toNat + e n l)) *
        polySignRadialSeries m f σ (e n) i (fun l => r l ^ 2)) τ ρ = 0) ∧
    TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinatesL2 (fun x => ∑ n ∈ Finset.range M,
        polyRadialSum m (e n) (fun σ i => polySignRadialSeries m f σ (e n) i) x))
      (cliffordCoordinatesL2 f) atTop (ball 0 R) := by
  have hreg : ∀ n σ i, RadialRegular (polySignRadialSeries m f σ (e n) i)
      (polySignRadialSeriesDeriv m f σ (e n) i) {s | Real.sqrt (∑ j, s j) < R} := fun n σ i =>
    radialRegular_polySignRadialSeries hm hn hΩ hf hD hB σ (e n) i
  have hdiff : ∀ n σ i, ∀ s ∈ polyRadialDomain N R,
      HasFDerivAt (polySignRadialSeries m f σ (e n) i)
        (radialDerivCLM (polySignRadialSeriesDeriv m f σ (e n) i) s) s := fun n σ i s hs =>
    hasFDerivAt_polySignRadialSeries hm hn hΩ hf hD hB σ (e n) i hs
  refine ⟨hreg, hdiff, fun n => ?_,
    tendstoLocallyUniformlyOn_sum_polyRadialSum_polySignRadialSeries hm hn hΩ hf hD hB e⟩
  exact (smoothDirac_polyRadialSum_eq_zero_on_ball_iff_laurentRadial hm (e n) _ _ (hreg n)
    (hdiff n)).1 (smoothDirac_polyRadialSum_polySignRadialSeries hm hn hΩ hf hD hB (e n))

end Expansion

end CliffordAnalysis
