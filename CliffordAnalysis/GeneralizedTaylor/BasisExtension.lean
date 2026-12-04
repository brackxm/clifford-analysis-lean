/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.AnalyticCoefficient
public import CliffordAnalysis.GeneralizedTaylor.BasisExpansion

/-!
# The generalized Taylor functions as generalized CK extensions

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, `f` monogenic on an open set containing `B(0, R)`,
`R > 0`, and a basis `(P_{k,α})` of `W_k`: near the origin the generalized Taylor function is
`f_k = ∑_α GCK(P_{k,α} T_{k,α}(f))`, the generalized CK extensions of the products of the basis
with the real analytic coefficients `T_{k,α}(f)` of Theorem 5.2.4 — the form of [DSS92, II.5.2,
Theorem 5.2.4, p. 270] in the source, through the existence and uniqueness of [DSS92, II.5.1,
Theorem 5.1.3 (ii), p. 268] for analytic coefficients
(`GeneralizedTaylor/AnalyticCoefficient.lean`). The functions `f_{k,α}` of
`exists_generalizedTaylorFunction_eq_sum_basis_series`, built from the Taylor polynomials, are
identified with `GCK(P_{k,α} T_{k,α}(f))` near `0` by uniqueness: both are monogenic, lie in `T_k`
and have generalized Taylor coefficient `T_{k,α}(f)(y) P_{k,α}(x)`.

* `basisCoeffCoord`, `analyticAt_basisCoeffCoord` — `y ↦ T_{k,α}(f)(y) · 1`, analytic at `0`.
* `generalizedTaylorFunction_eq_zero_of_taylorPolynomial_mem` — a function whose Taylor
  polynomials lie in `T_k` has `g_j = 0` for `j ≠ k`.
* `exists_eq_generalizedCKPowerSeries_basisCoeff` — **a monogenic function of `T_k` with coefficient
  `T_{k,α}(f)(y) P_{k,α}(x)` is `GCK(Q_α T_{k,α}(f))` near `0`**, `Q_α` a polynomial free of `y`
  with slices `P_{k,α}`.
* `exists_generalizedTaylorFunction_eq_sum_generalizedCKPowerSeries` —
  **`f_k = ∑_α GCK(Q_α T_{k,α}(f))` on a ball `B(0, R'')`**, `0 < R'' ≤ R`.

## Deviations from the source

On a ball `B(0, R'')` about the origin, `R''` set by the radii of convergence of the power series
of the `T_{k,α}(f)` at `0` and by the region of the generalized CK extension, not on a
neighbourhood of the axis region `Ω`; a real basis of the real span `W_k`, its elements realised
by polynomials `Q_α` free of `y` (`exists_generalizedTaylorBasisPolynomial_free`); values in
coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric
open scoped ENNReal NNReal

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- The coefficient `T_{k,α}(f)` as a Clifford-valued function on the axis, in coordinates:
`y ↦ T_{k,α}(f)(y) · 1`. -/
def basisCoeffCoord {ι : Type*} {k : ℕ} (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (i : ι) :
    EuclideanPoint b → EuclideanCliffordCoordinates (a + b) :=
  fun y => generalizedTaylorBasisCoeff β f y i • euclideanCliffordCoordinateEquiv (a + b) 1

/-- `P(z) · (t · 1) = t P(z)`, in coordinates. -/
theorem coord_mul_symm_smul_one (u : EuclideanCliffordAlgebra (a + b)) (t : ℝ) :
    𝔈 (u * (𝔈).symm (t • 𝔈 1)) = t • 𝔈 u := by
  rw [map_smul, LinearEquiv.symm_apply_apply, mul_smul_comm, mul_one, map_smul]

/-- A function whose Taylor polynomials at `0` lie in `T_k` has no generalized Taylor function of
order `j ≠ k`. -/
theorem generalizedTaylorFunction_eq_zero_of_taylorPolynomial_mem (ha : 0 < a) (hb : 0 < b)
    {k j : ℕ} (hj : j ≠ k) {g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hg : ∀ d, taylorPolynomial g 0 d ∈ generalizedTaylorPolynomialSpace a b k d) :
    generalizedTaylorFunction g j = 0 := by
  have hP : ∀ d, blockProjection (twoBlocks a b) 0 j (taylorPolynomial g 0 d) = 0 := fun d => by
    have h := blockProjection_twoBlocks_blockProjection ha hb j k (taylorPolynomial g 0 d)
    rw [(mem_generalizedTaylorPolynomialSpace.1 (hg d)).2.2] at h
    simpa [hj] using h
  funext x
  simp [generalizedTaylorFunction, hP, cliffordCoordinatesL2, cliffordCoordinates]

section Coefficient

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {Ω : Set (EuclideanPoint (a + b))}
  (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
  (hR : 0 < R)
include ha hb hΩ hf hD hB hR

/-- The coefficients `T_{k,α}(f)` are analytic at `0` ([DSS92, II.5.2, Theorem 5.2.4, p. 270]). -/
theorem analyticAt_basisCoeffCoord {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) (i : ι) :
    AnalyticAt ℝ (basisCoeffCoord β f i) 0 := by
  have h := analyticOnNhd_generalizedTaylorBasisCoeff ha hb hΩ hf hD hB k β i 0 (by
    have : (Fin.append (0 : EuclideanPoint a) (0 : EuclideanPoint b) : EuclideanPoint (a + b)) =
        0 := by
      funext l
      refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;> simp [Fin.append_left, Fin.append_right]
    simp [this, hR])
  exact h.smul analyticAt_const

/-- **A function of `T_k` with coefficient `T_{k,α}(f) P_{k,α}` is `GCK(P_{k,α} T_{k,α}(f))` near
`0`** ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268; II.5.2, Theorem 5.2.4, p. 270]): if `g` is
monogenic on `B(0, R')`, its Taylor polynomials lie in `T_k`, and
`T_k(g)(x, y) = T_{k,α}(f)(y) P_{k,α}(x)` for `(0, y) ∈ B(0, R')`, then for `Q` monogenic of
degree `k` in `x`, free of `y`, with slices `P_{k,α}`, and the power series `p` of `T_{k,α}(f)`
at `0`, `g = GCK(Q T_{k,α}(f))` on a ball `B(0, R'')`, `0 < R'' ≤ R'`. -/
theorem exists_eq_generalizedCKPowerSeries_basisCoeff {ι : Type*} [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) (i : ι)
    {Q : CliffordPolynomial (a + b)}
    (hQ : Q ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k))
    (hQs : ∀ y, blockSlice y Q = (β i : EuclideanPoint a → _))
    (hQT : ∀ t ∈ secondBlock a b, polynomialPartialDerivative t Q = 0)
    {g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {R' : ℝ}
    (hg : CliffordContDiffOn 2 g ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R'))
    (hDg : Set.EqOn (smoothDirac g) 0 ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R'))
    (hgT : ∀ d, taylorPolynomial g 0 d ∈ generalizedTaylorPolynomialSpace a b k d)
    (hgk : ∀ (x : EuclideanPoint a) (y : EuclideanPoint b),
      (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R' →
      generalizedTaylorCoefficient g k (Fin.append x y) =
        generalizedTaylorBasisCoeff β f y i • (β i : EuclideanPoint a → _) x)
    (hR' : 0 < R') :
    ∃ (p : FormalMultilinearSeries ℝ (EuclideanPoint b) (EuclideanCliffordCoordinates (a + b)))
      (r : ℝ≥0∞) (R'' : ℝ), HasFPowerSeriesOnBall (basisCoeffCoord β f i) p 0 r ∧ 0 < R'' ∧
      R'' ≤ R' ∧ ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R'',
        cliffordCoordinatesL2 g v = cliffordCoordinatesL2
          (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k Q
              (analyticAxisCoeff a p)) v := by
  obtain ⟨p, r, R1, hp, hR1, hR1r⟩ := exists_hasFPowerSeriesOnBall_ofReal_mul_le
    (analyticAt_basisCoeffCoord ha hb hΩ hf hD hB hR k β i) hb
  set C := generalizedCKRadiusConst (a + b) (secondBlock a b)
  have hC : 1 ≤ C := one_le_generalizedCKRadiusConst _
  have hCpos : (0 : ℝ) < C := by linarith
  set R2 := min R1 (C * R')
  have hR2 : 0 < R2 := lt_min hR1 (mul_pos hCpos hR')
  have hR2r : ENNReal.ofReal (b * R2) ≤ r :=
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))).trans
      hR1r
  have hR2R' : R2 / C ≤ R' := by
    rw [div_le_iff₀ hCpos, mul_comm]; exact min_le_right _ _
  have hPD : blockDirac (firstBlock a b) Q = 0 := (hQ 0).1
  have hPE : blockEuler (firstBlock a b) Q = (k : ℝ) • Q := (hQ 0).2
  refine ⟨p, r, R2 / C, hp, div_pos hR2 hCpos, hR2R', fun v hv => ?_⟩
  refine eq_generalizedCKPowerSeries_analyticAxisCoeff_of_generalizedTaylorCoefficient ha hb hPD
      hPE hQT hp
    hR2 hR2r (isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous) hg hDg
    (fun w hw => by simpa using ball_subset_ball hR2R' hw) (fun x y hy => ?_)
    (fun j hj x y _ => ?_) hv
  · rw [hgk x y (ball_subset_ball hR2R' hy), basisCoeffCoord, coord_mul_symm_smul_one]
    congr 1
    rw [← hQs y, blockSlice_apply]
    rfl
  · exact generalizedTaylorCoefficient_eq_zero_of_generalizedTaylorFunction_eq_zero
      (generalizedTaylorFunction_eq_zero_of_taylorPolynomial_mem ha hb hj hgT) _

/-- **Theorem 5.2.4 in the source's form** ([DSS92, II.5.2, Theorem 5.2.4, p. 270]): for `f`
monogenic near `B(0, R)`, `R > 0`, and a basis `(P_{k,α})` of `W_k`, there are polynomials
`Q_α` monogenic of degree `k` in `x`, free of `y`, with slices `P_{k,α}`, the power series `p_α`
of the coefficients `T_{k,α}(f)` at `0`, and a ball `B(0, R'')` on which
`f_k = ∑_α GCK(Q_α T_{k,α}(f))`, in coordinates. -/
theorem exists_generalizedTaylorFunction_eq_sum_generalizedCKPowerSeries {ι : Type*}
    [Fintype ι] (k : ℕ)
    (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k)) :
    ∃ (Q : ι → CliffordPolynomial (a + b))
      (p : ι → FormalMultilinearSeries ℝ (EuclideanPoint b) (EuclideanCliffordCoordinates (a + b)))
      (r : ι → ℝ≥0∞) (R'' : ℝ), 0 < R'' ∧ R'' ≤ R ∧
      (∀ i, Q i ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
        (∀ y, blockSlice y (Q i) = (β i : EuclideanPoint a → _)) ∧
        ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q i) = 0) ∧
      (∀ i, HasFPowerSeriesOnBall (basisCoeffCoord β f i) (p i) 0 (r i)) ∧
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R'',
        cliffordCoordinatesL2 (generalizedTaylorFunction f k) v = ∑ i, cliffordCoordinatesL2
          (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k (Q i)
              (analyticAxisCoeff a (p i)))
            v := by
  obtain ⟨R', hR', hR'R, G, fα, hG, -, -, hfα, hT, hsum, hcoef⟩ :=
    exists_generalizedTaylorFunction_eq_sum_basis_series ha hb hΩ hf hD hB hR k β
  obtain ⟨Q, hQ⟩ := exists_generalizedTaylorBasisPolynomial_free β
  have h := fun i => exists_eq_generalizedCKPowerSeries_basisCoeff ha hb hΩ hf hD hB hR k β i
      (hQ i).1
    (hQ i).2.1 (hQ i).2.2 (hfα i).1 (hfα i).2 (fun d => by rw [hT i d]; exact hG d i)
    (hcoef i) hR'
  choose p r R2 hp hR2 hR2R' heq using h
  obtain ⟨ε, hε, hεR', hεR2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ R' ∧ ∀ i, ε ≤ R2 i := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨R', hR', le_rfl, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min R2
      exact ⟨min R' (R2 i₀), lt_min hR' (hR2 i₀), min_le_left _ _,
        fun i => (min_le_right _ _).trans (hi₀ i)⟩
  refine ⟨Q, p, r, ε, hε, hεR'.trans hR'R, hQ, hp, fun v hv => ?_⟩
  rw [hsum v (ball_subset_ball hεR' hv)]
  exact Finset.sum_congr rfl fun i _ => heq i v (ball_subset_ball (hεR2 i) hv)

end Coefficient

end CliffordAnalysis
