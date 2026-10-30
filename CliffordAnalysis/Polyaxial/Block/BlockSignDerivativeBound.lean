/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialSeries
public import CliffordAnalysis.Harmonic.InteriorEstimates

/-!
# Derivative bounds for the Taylor pieces `Π^σ_{(k)} f_d`

For `f` monogenic near `B(0, R)` in `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, the
pieces `Π^σ_{(k)} f_d` of the Taylor polynomials `f_d` ([DSS92, II.2.3.4, p. 238]) are bounded on
`B̄(0, r)`, `r < R`, by `C (d + 2)^m q^d`, `q < 1`
(`exists_norm_taylorPolynomial_le_of_polySphereRadial`). This file shows that they are harmonic
and that their derivatives of any fixed order `L` obey a bound of the same form: the interior
estimates for harmonic functions (`Harmonic/InteriorEstimates.lean`) on the balls
`B̄(v, (R − r)/2)` cost a factor depending on `L` only, not on `d`.

* `polynomialLaplacian_polyaxialSignProjection_taylorPolynomial`,
  `harmonicOnNhd_polyaxialSignProjection_taylorPolynomial` — `Π^σ_{(k)} f_d` is harmonic: `Δ`
  commutes with `Π^σ_{(k)}` and `f_d` is monogenic.
* `exists_abs_iteratedDirDeriv_polyaxialSignProjection_le` — **derivative bounds with polynomial
  loss in `d`**: for `r < R` and `L ∈ ℕ` there are `C ≥ 0`, `0 ≤ q < 1` with
  `|∂_{v_1} ⋯ ∂_{v_L} (Π^σ_{(k)} f_d)_s(v)| ≤ C (d + 2)^m q^d |v_1| ⋯ |v_L|` for `|v| ≤ r`, every
  coordinate `s` and every `d`.

## Deviations from the source

The source does not estimate the pieces degree by degree. This is the first step of a proof that
the radial coefficients `G_{σ,i} = ∑_d G_{d,i}` (`Polyaxial/Block/BlockRadialSeries.lean`) are `C¹`
up to the block axes: the remaining steps (bounding `G_{d,i}(s)` near `s_j = 0` from the
vanishing of `Π^σ_{(k)} f_d` to order `k_j + σ_j` on the axis of block `j`, and the derivatives
of `G_{d,i}`) are not done here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **`Π^σ_{(k)} f_d` is harmonic** ([DSS92, II.2.3.4, p. 238]): `Δ Π^σ_{(k)} = Π^σ_{(k)} Δ` and
`Δ f_d = 0`, `f_d` being monogenic. -/
theorem polynomialLaplacian_polyaxialSignProjection_taylorPolynomial (hR : 0 < R)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (d : ℕ) :
    polynomialLaplacian (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d)) =
      0 := by
  have h0 : euclideanSpaceEquiv (polyDim m) 0 ∈ Ω := hB (mem_ball_self hR)
  rw [← polyaxialSignProjection_polynomialLaplacian (polyBlock_disjoint m)
    (polyBlock_nonempty hm) polyBlock_cover,
    polynomialLaplacian_eq_zero_of_polynomialMonogenic
      ((mem_homogeneousMonogenicSubmodule _).1 (taylorPolynomial_spec hn hΩ hf hD h0 d).1).2,
    map_zero]

/-- The coordinates of `Π^σ_{(k)} f_d` are harmonic on all of `ℝ^m`. -/
theorem harmonicOnNhd_polyaxialSignProjection_taylorPolynomial (hR : 0 < R)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (d : ℕ) (s : Finset (Fin (polyDim m))) :
    InnerProductSpace.HarmonicOnNhd (fun v => cliffordCoordinatesL2 (cliffordPolynomialRealize
      (polyDim m) (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) v s)
      Set.univ :=
  (harmonicOnNhd_cliffordCoordinatesL2_realize
    (polynomialLaplacian_polyaxialSignProjection_taylorPolynomial hm hn hΩ hf hD hB hR σ k
      d)).comp_CLM
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (polyDim m)) => ℝ) s)

/-- **Derivative bounds for `Π^σ_{(k)} f_d` with polynomial loss in `d`**: for `r < R` and every
order `L` there are `C ≥ 0`, `0 ≤ q < 1` with
`|∂_{v_1} ⋯ ∂_{v_L} (Π^σ_{(k)} f_d)_s(v)| ≤ C (d + 2)^m q^d |v_1| ⋯ |v_L|` for `|v| ≤ r`, every
coordinate `s` and every `d`: the interior estimate on `B̄(v, (R − r)/2)` against the bound of
`Π^σ_{(k)} f_d` on `B̄(0, (r + R)/2)`. -/
theorem exists_abs_iteratedDirDeriv_polyaxialSignProjection_le (σ : Fin N → Bool)
    (k : Fin N → ℕ) {r : ℝ} (hr : r < R) (L : ℕ) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (d : ℕ) (vs : List (EuclideanSpace ℝ (Fin (polyDim m)))),
      vs.length = L → ∀ (s : Finset (Fin (polyDim m))) (v : EuclideanSpace ℝ (Fin (polyDim m))),
      ‖v‖ ≤ r → |iteratedDirDeriv vs (fun y => cliffordCoordinatesL2 (cliffordPolynomialRealize
        (polyDim m) (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) y s) v| ≤
        C * ((d : ℝ) + 2) ^ polyDim m * q ^ d * (vs.map fun w => ‖w‖).prod := by
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (R - r) / 2 := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hr' : r + δ < R := by rw [hδ]; linarith
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_norm_taylorPolynomial_le_of_polySphereRadial hm hn
    (fun k => polyaxialSignProjection (polyBlock m) σ k) (polyaxialSignProjection_bound hm σ)
    (polyaxialSignProjection_polyBlock_eq_zero_of_lt hm σ) hΩ hf hD hB hr'
  refine ⟨((polyDim m : ℝ) * L / δ) ^ L * C, q, by positivity, hq0, hq1,
    fun d vs hvs s v hv => ?_⟩
  have hR : 0 < R := by linarith [norm_nonneg v]
  have hM : ∀ y ∈ closedBall v δ, |cliffordCoordinatesL2 (cliffordPolynomialRealize
      (polyDim m) (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) y s| ≤
        C * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by
    intro y hy
    have hy' : ‖y‖ ≤ r + δ := by
      have := norm_le_of_mem_closedBall hy
      have h2 : ‖y‖ ≤ ‖v‖ + δ := by
        calc ‖y‖ = ‖v + (y - v)‖ := by rw [add_sub_cancel]
          _ ≤ ‖v‖ + ‖y - v‖ := norm_add_le _ _
          _ ≤ ‖v‖ + δ := by gcongr; rw [← dist_eq_norm]; exact mem_closedBall.1 hy
      linarith
    have h1 := hbd k d y hy'
    have h2 : (if ∑ j, k j ≤ d then C * ((d : ℝ) + 2) ^ polyDim m * q ^ d else 0) ≤
        C * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by
      split_ifs
      · exact le_rfl
      · positivity
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ s).trans (h1.trans h2)
  have h := abs_iteratedDirDeriv_le hn
    (harmonicOnNhd_polyaxialSignProjection_taylorPolynomial hm hn hΩ hf hD hB hR σ k d s) vs hδ0
    (Set.subset_univ _) hM
  rw [hvs] at h
  calc _ ≤ _ := h
    _ = _ := by ring

end Expansion

end CliffordAnalysis
