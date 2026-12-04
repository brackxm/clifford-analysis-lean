/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.FinsetSum

/-!
# `T_k` and the `W_k`-valued analytic coefficients

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and a basis `(P_{k,α})` of `W_k`: near the origin,
the functions of `T_k` correspond one to one to the `W_k`-valued analytic coefficients
`A(x, y) = ∑_α t_α(y) P_{k,α}(x)` through `f ↦ T_k(f)`, with inverse
`A ↦ ∑_α GCK(Q_α t_α)` — [DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268], the isomorphism behind
Definition 5.1.2 (p. 267), locally, with the coordinates `T_{k,α}` of [DSS92, II.5.2, Theorem 5.2.4,
p. 270]. A function of `T_k` is here a function monogenic near a ball `B(0, R)` whose Taylor
polynomials at `0` lie in `T_k`.

* `exists_generalizedTaylorClass_of_analytic` — **existence**: for real `t_α` analytic at `0`,
  `F = ∑_α GCK(Q_α t_α)` is monogenic on a ball `B(0, R)`, lies in `T_k`, `F_j = δ_{jk} F` there,
  and `T_k(F)(x, y) = ∑_α t_α(y) P_{k,α}(x)`, i.e. `T_{k,α}(F) = t_α`, for `(0, y)` in the ball.
* `eq_of_generalizedTaylorBasisCoeff_eq` — **injectivity**: two functions of `T_k` on `B(0, R)` with
  the same `T_{k,α}` near the axis coincide on `B(0, R)`.
* `exists_eq_sum_generalizedCKPowerSeries_of_taylorPolynomial_mem` — **every function of `T_k`
  arises so**: its `T_{k,α}` are analytic at `0` and it is `∑_α GCK(Q_α T_{k,α}(f))` on a ball about
  `0`.
* `exists_pos_le_forall`, `append_castAdd_natAdd_eq`, `mem_ball_append_of_blockScale` — helpers.

## Deviations from the source

Local: balls about the origin rather than the source's domain `Ω` of the axis and its
neighbourhood, the radius of the existence statement set by the power series of the `t_α` at `0`
and by the region of the generalized CK extension. The `M⁺(p, k; C)`-valued coefficient is read as
`∑_α t_α(y) P_{k,α}(x)` with real `t_α` in a real basis of the real span `W_k`
(`GeneralizedTaylor/Basis.lean`), the source's own reduction; the class `T_k` through the
Taylor polynomials at `0`. Values in coordinates.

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

/-- A positive lower bound for finitely many positive numbers, below a given positive bound. -/
theorem exists_pos_le_forall {ι : Type*} [Finite ι] {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) {M : ℝ}
    (hM : 0 < M) : ∃ ε : ℝ, 0 < ε ∧ ε ≤ M ∧ ∀ i, ε ≤ ρ i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨M, hM, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ρ
    exact ⟨min M (ρ i₀), lt_min hM (hρ i₀), min_le_left _ _,
      fun i => (min_le_right _ _).trans (hi₀ i)⟩

/-- `(x, y)` with the `x`- and `y`-parts of `z` is `z`. -/
theorem append_castAdd_natAdd_eq (z : EuclideanPoint (a + b)) :
    (Fin.append (fun i => z (Fin.castAdd b i)) fun j => z (Fin.natAdd a j) :
      EuclideanPoint (a + b)) = z :=
  Fin.append_castAdd_natAdd

/-- A point `z` with `(0, y) ∈ B(0, R)` has the `y`-part of `z` on the axis ball. -/
theorem mem_ball_append_of_blockScale {R : ℝ} {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈ ball 0 R) :
    (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 fun j => z (Fin.natAdd a j)) ∈ ball 0 R := by
  rwa [← append_castAdd_natAdd_eq z, blockScale_firstBlock_append, zero_smul] at hz

variable (ha : 0 < a) (hb : 0 < b) {k : ℕ} {ι : Type*} [Fintype ι]
  (β : Module.Basis ι ℝ (generalizedTaylorSpace a b k))
include ha hb

/-- **Theorem 5.1.3 (ii), existence, for a `W_k`-valued analytic coefficient** ([DSS92, II.5.1,
Theorem 5.1.3 (ii), p. 268; Definition 5.1.2, p. 267]): for a basis `(P_{k,α})` of `W_k` and real
functions `t_α` analytic at `0` on the axis, the coefficient `A(x, y) = ∑_α t_α(y) P_{k,α}(x)` is
the generalized Taylor coefficient of a function of `T_k`: `F = ∑_α GCK(Q_α t_α)`, `Q_α` free of
`y` with slices `P_{k,α}` and `p_α` the power series of `t_α` at `0`, is monogenic on a ball
`B(0, R)`, its Taylor polynomials at `0` lie in `T_k`, `F_j = 0` for `j ≠ k`, `F_k = F` on the
ball, `T_k(F)(x, y) = ∑_α t_α(y) P_{k,α}(x)` and `T_{k,α}(F)(y) = t_α(y)` for `(0, y)` in the
ball, in coordinates. -/
theorem exists_generalizedTaylorClass_of_analytic {t : ι → EuclideanPoint b → ℝ}
    (ht : ∀ i, AnalyticAt ℝ (t i) 0) :
    ∃ (Q : ι → CliffordPolynomial (a + b))
      (p : ι → FormalMultilinearSeries ℝ (EuclideanPoint b) (EuclideanCliffordCoordinates (a + b)))
      (r : ι → ℝ≥0∞) (R : ℝ),
      (∀ i, HasFPowerSeriesOnBall (fun y => t i y • 𝔈 1) (p i) 0 (r i)) ∧ 0 < R ∧
      (CliffordContDiffOn 2 (fun z => ∑ i, generalizedCKPowerSeries (firstBlock a b)
          (secondBlock a b) k
          (Q i) (analyticAxisCoeff a (p i)) z) ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R) ∧
        Set.EqOn (smoothDirac fun z => ∑ i, generalizedCKPowerSeries (firstBlock a b)
            (secondBlock a b) k
          (Q i) (analyticAxisCoeff a (p i)) z) 0
          ((euclideanSpaceEquiv (a + b)).symm ⁻¹' ball 0 R)) ∧
      (∀ d, taylorPolynomial (fun z => ∑ i, generalizedCKPowerSeries (firstBlock a b)
          (secondBlock a b) k
          (Q i) (analyticAxisCoeff a (p i)) z) 0 d ∈ generalizedTaylorPolynomialSpace a b k d) ∧
      (∀ j ≠ k, generalizedTaylorFunction (fun z => ∑ i, generalizedCKPowerSeries (firstBlock a b)
          (secondBlock a b) k (Q i) (analyticAxisCoeff a (p i)) z) j = 0) ∧
      (∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R,
        cliffordCoordinatesL2 (generalizedTaylorFunction (fun z => ∑ i, generalizedCKPowerSeries
          (firstBlock a b) (secondBlock a b) k (Q i) (analyticAxisCoeff a (p i)) z) k) v =
        cliffordCoordinatesL2 (fun z => ∑ i, generalizedCKPowerSeries (firstBlock a b)
            (secondBlock a b) k
          (Q i) (analyticAxisCoeff a (p i)) z) v) ∧
      (∀ (x : EuclideanPoint a) (y : EuclideanPoint b),
        (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R →
        generalizedTaylorCoefficient (fun z => ∑ i, generalizedCKPowerSeries (firstBlock a b)
          (secondBlock a b) k (Q i) (analyticAxisCoeff a (p i)) z) k (Fin.append x y) =
          ∑ i, t i y • (β i : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x) ∧
      ∀ y : EuclideanPoint b, (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R →
        ∀ i, generalizedTaylorBasisCoeff β (fun z => ∑ i, generalizedCKPowerSeries (firstBlock a b)
          (secondBlock a b) k (Q i) (analyticAxisCoeff a (p i)) z) y i = t i y := by
  obtain ⟨Q, hQ⟩ := exists_generalizedTaylorBasisPolynomial_free β
  have hA := fun i => exists_hasFPowerSeriesOnBall_ofReal_mul_le
    (A := fun y => t i y • 𝔈 1) ((ht i).smul analyticAt_const) hb
  choose p r R0 hp hR0 hR0r using hA
  obtain ⟨R1, hR1, -, hR1R0⟩ := exists_pos_le_forall hR0 one_pos
  have hb' : (0 : ℝ) ≤ b := by positivity
  have hR1r : ∀ i, ENNReal.ofReal (b * R1) ≤ r i := fun i =>
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hR1R0 i) hb')).trans (hR0r i)
  set C := generalizedCKRadiusConst (a + b) (secondBlock a b)
  have hC : 1 ≤ C := one_le_generalizedCKRadiusConst _
  have hR : 0 < R1 / C := div_pos hR1 (by linarith)
  set U := (euclideanSpaceEquiv (a + b)).symm ⁻¹'
    ball (0 : EuclideanSpace ℝ (Fin (a + b))) (R1 / C)
  have hU : IsOpen U := isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous
  have hBU : ball (0 : EuclideanSpace ℝ (Fin (a + b))) (R1 / C) ⊆
      euclideanSpaceEquiv (a + b) ⁻¹' U := fun w hw => by simpa [U] using hw
  have h0 : euclideanSpaceEquiv (a + b) 0 ∈ U := hBU (mem_ball_self hR)
  have hPD : ∀ i, blockDirac (firstBlock a b) (Q i) = 0 := fun i => ((hQ i).1 0).1
  have hPE : ∀ i, blockEuler (firstBlock a b) (Q i) = (k : ℝ) • Q i := fun i => ((hQ i).1 0).2
  have hm := fun i =>
      generalizedCKPowerSeries_analyticAxisCoeff_monogenic_and_taylorPolynomial ha hb
    (hPD i) (hPE i) (hQ i).2.2 (hp i) hR1 (hR1r i)
  have hmono : ∀ i ∈ (Finset.univ : Finset ι), CliffordContDiffOn 2 (generalizedCKPowerSeries
      (firstBlock a b) (secondBlock a b) k (Q i) (analyticAxisCoeff a (p i))) U ∧
      Set.EqOn (smoothDirac (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k (Q i)
        (analyticAxisCoeff a (p i)))) 0 U := fun i _ => (hm i).1
  have hT : ∀ i ∈ (Finset.univ : Finset ι), ∀ d, taylorPolynomial (generalizedCKPowerSeries
      (firstBlock a b) (secondBlock a b) k (Q i) (analyticAxisCoeff a (p i))) 0 d ∈
        generalizedTaylorPolynomialSpace a b k d := fun i _ d => by
    rw [(hm i).2 d]
    exact generalizedCKPowerSeriesPart_mem_generalizedTaylorPolynomialSpace ha hb (hPD i) (hPE i)
      (hQ i).2.2 (fun _ => axisCoeff_support _) d
  have hF := monogenic_finsetSum hU Finset.univ hmono
  have hFT := taylorPolynomial_finsetSum_mem ha hb hU h0 Finset.univ hmono hT
  have hTk : ∀ (x : EuclideanPoint a) (y : EuclideanPoint b),
      (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 (R1 / C) →
      generalizedTaylorCoefficient (fun z => ∑ i, generalizedCKPowerSeries (firstBlock a b)
        (secondBlock a b) k (Q i) (analyticAxisCoeff a (p i)) z) k (Fin.append x y) =
        ∑ i, t i y • (β i : EuclideanPoint a → EuclideanCliffordCoordinates (a + b)) x := by
    intro x y hy
    have hz : (euclideanSpaceEquiv (a + b)).symm
        (blockScale (firstBlock a b) 0 (Fin.append x y)) ∈ ball 0 (R1 / C) := by
      rwa [blockScale_firstBlock_append, zero_smul]
    rw [generalizedTaylorCoefficient_finsetSum ha hb hU hBU Finset.univ hmono k hz]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [generalizedTaylorCoefficient_generalizedCKPowerSeries_analyticAxisCoeff ha hb
        (hPD i) (hPE i)
      (hQ i).2.2 (hp i) hR1 (hR1r i) x hy, coord_mul_symm_smul_one, ← (hQ i).2.1 y,
      blockSlice_apply]
    rfl
  refine ⟨Q, p, r, R1 / C, hp, hR, hF, hFT, fun j hj =>
    generalizedTaylorFunction_eq_zero_of_taylorPolynomial_mem ha hb hj hFT, fun v hv =>
    cliffordCoordinatesL2_generalizedTaylorFunction_of_taylorPolynomial_mem ha hb hU hF.1 hF.2
      hBU hFT hv, hTk, fun y hy i => ?_⟩
  have h := generalizedTaylorBasisCoeff_unique ha hb hU hF.1 hF.2 hBU k β hy
    (c := fun i => t i y) (hTk · y hy)
  exact (congrFun h i).symm

/-- **Uniqueness: a function of `T_k` is determined by its coefficients `T_{k,α}`**
([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268; II.5.2, Theorem 5.2.4, p. 270]): two functions
monogenic near `B(0, R)` with Taylor polynomials at `0` in `T_k` and the same `T_{k,α}(·)(y)` for
`(0, y) ∈ B(0, R)` coincide on `B(0, R)`, in coordinates. -/
theorem eq_of_generalizedTaylorBasisCoeff_eq
    {f g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hDf : Set.EqOn (smoothDirac f) 0 Ω) (hg : CliffordContDiffOn 2 g Ω)
    (hDg : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (hfT : ∀ d, taylorPolynomial f 0 d ∈ generalizedTaylorPolynomialSpace a b k d)
    (hgT : ∀ d, taylorPolynomial g 0 d ∈ generalizedTaylorPolynomialSpace a b k d)
    (hc : ∀ y : EuclideanPoint b, (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈ ball 0 R →
      generalizedTaylorBasisCoeff β f y = generalizedTaylorBasisCoeff β g y)
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : v ∈ ball 0 R) :
    cliffordCoordinatesL2 f v = cliffordCoordinatesL2 g v := by
  refine eq_of_generalizedTaylorCoefficient_eq ha hb hΩ hf hDf hg hDg hB (fun j z hz => ?_) hv
  by_cases hj : j = k
  · subst hj
    have hy := mem_ball_append_of_blockScale hz
    rw [← append_castAdd_natAdd_eq z, generalizedTaylorCoefficient_eq_sum_basis ha hb hΩ hf hDf hB
      j β hy, generalizedTaylorCoefficient_eq_sum_basis ha hb hΩ hg hDg hB j β hy, hc _ hy]
  · rw [generalizedTaylorCoefficient_eq_zero_of_generalizedTaylorFunction_eq_zero
      (generalizedTaylorFunction_eq_zero_of_taylorPolynomial_mem ha hb hj hfT),
      generalizedTaylorCoefficient_eq_zero_of_generalizedTaylorFunction_eq_zero
      (generalizedTaylorFunction_eq_zero_of_taylorPolynomial_mem ha hb hj hgT)]

/-- **Every function of `T_k` is the generalized CK extension of its coefficients**
([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268; II.5.2, Theorem 5.2.4, p. 270]): for `f` monogenic
near `B(0, R)`, `R > 0`, with Taylor polynomials at `0` in `T_k`, the coefficients
`T_{k,α}(f)` are analytic at `0`, and `f = ∑_α GCK(Q_α T_{k,α}(f))` on a ball `B(0, R'')`,
`0 < R'' ≤ R`, `p_α` the power series of `T_{k,α}(f)` at `0`, in coordinates. -/
theorem exists_eq_sum_generalizedCKPowerSeries_of_taylorPolynomial_mem
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b))) R ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (hR : 0 < R) (hfT : ∀ d, taylorPolynomial f 0 d ∈ generalizedTaylorPolynomialSpace a b k d) :
    (∀ i, AnalyticAt ℝ (fun y => generalizedTaylorBasisCoeff β f y i) 0) ∧
    ∃ (Q : ι → CliffordPolynomial (a + b))
      (p : ι → FormalMultilinearSeries ℝ (EuclideanPoint b) (EuclideanCliffordCoordinates (a + b)))
      (r : ι → ℝ≥0∞) (R'' : ℝ), 0 < R'' ∧ R'' ≤ R ∧
      (∀ i, Q i ∈ (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) fun _ => k) ∧
        (∀ y, blockSlice y (Q i) = (β i : EuclideanPoint a → _)) ∧
        ∀ t ∈ secondBlock a b, polynomialPartialDerivative t (Q i) = 0) ∧
      (∀ i, HasFPowerSeriesOnBall (basisCoeffCoord β f i) (p i) 0 (r i)) ∧
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin (a + b))) R'',
        cliffordCoordinatesL2 f v = ∑ i, cliffordCoordinatesL2
          (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k (Q i)
              (analyticAxisCoeff a (p i)))
            v := by
  refine ⟨fun i => analyticOnNhd_generalizedTaylorBasisCoeff ha hb hΩ hf hD hB k β i 0 ?_, ?_⟩
  · have : (Fin.append (0 : EuclideanPoint a) (0 : EuclideanPoint b) : EuclideanPoint (a + b)) =
        0 := by
      funext l
      refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;> simp [Fin.append_left, Fin.append_right]
    simp [this, hR]
  obtain ⟨Q, p, r, R'', hR'', hR''R, hQ, hp, heq⟩ :=
    exists_generalizedTaylorFunction_eq_sum_generalizedCKPowerSeries ha hb hΩ hf hD hB hR k β
  refine ⟨Q, p, r, R'', hR'', hR''R, hQ, hp, fun v hv => ?_⟩
  rw [← heq v hv, cliffordCoordinatesL2_generalizedTaylorFunction_of_taylorPolynomial_mem ha hb hΩ
    hf hD hB hfT (ball_subset_ball hR''R hv)]

end CliffordAnalysis
