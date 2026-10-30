/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.DomainBasis
public import CliffordAnalysis.GeneralizedTaylor.BasisExtension

/-!
# The closing expansion of Theorem 5.2.4 near the axis points of the invariant domain

For `ℝ^{a+b} = ℝ^a × ℝ^b` and `f` monogenic on an open `Ω`, with the generalized Taylor function
`f_k` on `Ω` and its basis coefficients `T_{k,α}(f)` (`GeneralizedTaylor/DomainBasis.lean`):
near every axis point `(0, y₀)` of `Ω`, `f_k = ∑_α GCK(Q_α T_{k,α}(f))`, the generalized CK
extensions of the basis polynomials times the analytic coefficients ([DSS92, II.5.2,
Theorem 5.2.4, p. 270]).

* `generalizedTaylorBasisCoeff_comp_add` — the basis coefficients of the translate of `f` by
  `(0, y₀)` are those of `f` at `y + y₀`.
* `exists_generalizedTaylorFunctionDomain_eq_sum_generalizedCKPowerSeries` — **the closing expansion
  near `(0, y₀)`**: `f_k(w) = ∑_α GCK(Q_α T_{k,α}(f)(· + y₀))(w − (0, y₀))` on a ball about
  `(0, y₀)`, with `Q_α ∈ M⁺(k)` free of `y` and `p_α` the power series of `T_{k,α}(f)(· + y₀)` at
  `0`.

## Deviations from the source

The expansion is local, on a ball about each axis point of `Ω`, whose radius is set by the radii
of the power series of the `T_{k,α}(f)`; the series `∑_α GCK(·)` is not shown to converge on all
of `Ω`, so the identity theorem does not glue it to one expansion on `Ω`. A real basis of `W_k`
and real coefficients, as on balls (`GeneralizedTaylor/BasisExtension.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal

namespace CliffordAnalysis

variable {a b : ℕ}

section Expansion

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
include ha hb hΩ hf hD

/-- The basis coefficients of the translate of `f` by an axis point `(0, y₀)` are those of `f` at
`y + y₀`, for `(0, y)` in an axis ball about `0` of the translated domain. -/
theorem generalizedTaylorBasisCoeff_comp_add {ι : Type*} (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) {y₀ : EuclideanPoint b} {R : ℝ}
    (hcR : IsAxisBallIn Ω (Fin.append 0 y₀) R) {y : EuclideanPoint b}
    (hy : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R) (i : ι) :
    generalizedTaylorBasisCoeff β (fun x => f (x + Fin.append 0 y₀)) y i =
      generalizedTaylorBasisCoeffDomain ha hb Ω β f (y + y₀) i := by
  set e := euclideanSpaceEquiv (a + b) with he
  set c : EuclideanPoint (a + b) := Fin.append 0 y₀ with hcdef
  have hsum : ∀ x : EuclideanPoint a,
      (Fin.append x (y + y₀) : EuclideanPoint (a + b)) - c = Fin.append x y := fun x => by
    rw [hcdef, append_sub_append_zero, add_sub_cancel_right]
  have hfun : (fun x => generalizedTaylorCoefficient (fun z => f (z + c)) k (Fin.append x y)) =
      fun x => generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x (y + y₀)) := by
    funext x
    have hy' : e.symm (blockScale (firstBlock a b) 0 (Fin.append x (y + y₀))) ∈
        ball (e.symm c) R := by
      rw [blockScale_zero_append, mem_ball, dist_eq_norm, ← map_sub, hcdef,
        append_sub_append_zero, add_sub_cancel_right, ← dist_zero_right, ← mem_ball]
      simpa using hy
    have hyΩ : blockScale (firstBlock a b) 0 (Fin.append x (y + y₀)) ∈ Ω := by
      have := hcR.2 hy'
      rwa [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at this
    rw [generalizedTaylorCoefficientDomain_eq ha hb hΩ k hyΩ,
      generalizedTaylorCoefficientOn_eq ha hb hΩ hf hD hcR k hy', generalizedTaylorCoefficientAt,
      hsum]
  by_cases hm : (fun x => generalizedTaylorCoefficientDomain ha hb Ω f k (Fin.append x (y + y₀))) ∈
      generalizedTaylorSpace a b k
  · have hm' : (fun x => generalizedTaylorCoefficient (fun z => f (z + c)) k (Fin.append x y)) ∈
        generalizedTaylorSpace a b k := hfun ▸ hm
    rw [generalizedTaylorBasisCoeff_of_mem β _ hm',
      generalizedTaylorBasisCoeffDomain_of_mem ha hb Ω β f hm]
    exact congrArg (fun v => β.repr v i) (Subtype.ext hfun)
  · have hm' : (fun x => generalizedTaylorCoefficient (fun z => f (z + c)) k (Fin.append x y)) ∉
        generalizedTaylorSpace a b k := fun h => hm (hfun ▸ h)
    unfold generalizedTaylorBasisCoeff generalizedTaylorBasisCoeffDomain
    simp only [hm, hm', ↓reduceDIte]

/-- **The closing expansion of Theorem 5.2.4 near every axis point of `Ω`** ([DSS92, II.5.2,
Theorem 5.2.4, p. 270; II.5.1, Theorem 5.1.3 (ii), p. 268]): for a basis `(P_{k,α})` of `W_k` and
`(0, y₀) ∈ Ω`, there are `Q_α ∈ M⁺(k)` free of `y` with slices `P_{k,α}`, power series `p_α` of
`y ↦ T_{k,α}(f)(y + y₀)` at `0`, and a ball about `(0, y₀)` on which
`f_k(w) = ∑_α GCK(Q_α T_{k,α}(f)(· + y₀))(w − (0, y₀))`, `f_k` the generalized Taylor function on
`Ω`; the ball-level expansion (`exists_generalizedTaylorFunction_eq_sum_generalizedCKPowerSeries`)
for the translate of `f`. -/
theorem exists_generalizedTaylorFunctionDomain_eq_sum_generalizedCKPowerSeries {ι : Type*}
    [Fintype ι]
    (k : ℕ) (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) {y₀ : EuclideanPoint b}
    (hy₀ : (Fin.append 0 y₀ : EuclideanPoint (a + b)) ∈ Ω) :
    ∃ (Q : ι → CliffordPolynomial (a + b))
      (p : ι → FormalMultilinearSeries ℝ (EuclideanPoint b) (EuclideanCliffordCoordinates (a + b)))
      (R'' : ℝ), 0 < R'' ∧
      (∀ i, Q i ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
        (∀ y, blockSlice y (Q i) = (β i : EuclideanPoint a → _)) ∧
        ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q i) = 0) ∧
      (∀ i, HasFPowerSeriesAt (fun y => generalizedTaylorBasisCoeffDomain ha hb Ω β f
        (y + y₀) i • euclideanCliffordCoordinateEquiv (a + b) 1) (p i) 0) ∧
      ∀ w : EuclideanPoint (a + b), (euclideanSpaceEquiv (a + b)).symm w ∈
          ball ((euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y₀)) R'' →
        cliffordCoordinates (generalizedTaylorFunctionDomain ha hb Ω f k) w = ∑ i,
          cliffordCoordinates (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k (Q i)
            (analyticAxisCoeff a (p i))) (w - Fin.append 0 y₀) := by
  set e := euclideanSpaceEquiv (a + b) with he
  set c : EuclideanPoint (a + b) := Fin.append 0 y₀ with hcdef
  have hc : ∀ i ∈ firstBlock a b, c i = 0 := fun i hi => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hi
    simp [hcdef]
  have hU : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hU (e.symm c) (by
    rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact hy₀)
  have hcR : IsAxisBallIn Ω c R := ⟨hc, hball⟩
  obtain ⟨hf', hDf'⟩ := monogenic_comp_add hf hD c
  have hB := ball_zero_subset_preimage_add (Ω := Ω) (c := c) hcR.2
  obtain ⟨Q, p, r, R'', hR'', hR''R, hQ, hp, hsum⟩ :=
    exists_generalizedTaylorFunction_eq_sum_generalizedCKPowerSeries ha hb
        (isOpen_preimage_add hΩ c) hf'
      hDf' hB hR k β
  refine ⟨Q, p, R'', hR'', hQ, fun i => ?_, fun w hw => ?_⟩
  · -- the power series of the coefficients of `f` at `y + y₀`
    refine (hp i).hasFPowerSeriesAt.congr ?_
    have hcont : Continuous fun y : EuclideanPoint b => e.symm (Fin.append 0 y) :=
      e.symm.continuous.comp continuous_append_zero
    have h0 : e.symm (Fin.append (0 : EuclideanPoint a) (0 : EuclideanPoint b)) ∈
        ball (0 : EuclideanSpace ℝ (Fin (a + b))) R := by
      have h00 : (Fin.append (0 : EuclideanPoint a) (0 : EuclideanPoint b) :
          EuclideanPoint (a + b)) = 0 := by
        funext i
        refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp
      simp [h00, hR]
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds h0)] with y hy
    simp only [basisCoeffCoord]
    rw [generalizedTaylorBasisCoeff_comp_add ha hb hΩ hf hD k β hcR hy i]
  · -- the expansion of `f_k`
    have hw' : e.symm (w - c) ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R'' := by
      rw [map_sub, mem_ball_zero_iff, ← dist_eq_norm]; exact hw
    have hwR : w ∈ e.symm ⁻¹' ball (e.symm c) R := ball_subset_ball hR''R hw
    have h1 := hsum _ hw'
    simp only [cliffordCoordinatesL2, he, ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [← h1, cliffordCoordinates_apply, cliffordCoordinates_apply]
    have hreg : e.symm w ∈ axisBallRegion Ω := ⟨c, R, hcR, hwR⟩
    rw [generalizedTaylorFunctionDomain_eq_on ha hb Ω f k hreg,
      generalizedTaylorFunctionOn_eqOn ha hb hΩ hf hD hcR k hwR, generalizedTaylorFunctionAt]

end Expansion

end CliffordAnalysis
