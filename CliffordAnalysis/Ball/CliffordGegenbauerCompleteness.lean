/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Ball.CliffordGegenbauerOrthogonality
import CliffordAnalysis.Spherical.HilbertSum
import CliffordAnalysis.Polynomial.FischerDirectSum

/-!
# Completeness of the Clifford–Gegenbauer polynomials in `L²(B(1); (1 − |x|²)^α)`

[DSS92, III.1.1.5, Theorem 1, p. 299] states that the Clifford–Gegenbauer polynomials
`C^α_s(P_k^{(i)})`, `s, k ∈ ℕ`, `P_k^{(i)}` running through a basis of the inner spherical
monogenics of degree `k`, form an orthogonal basis of the weighted `L²` of the unit ball
`L²_α = L²(B(1); (1 − |x|²)^α dx)`, `α > −1`.  `Ball/CliffordGegenbauerOrthogonality.lean`
proves the orthogonality; this file proves the completeness and assembles the Hilbert sum.

## The Hilbert space

`L²_α` is modelled on the closed unit ball as a type (`closedUnitBall n`, compact), with the
Lebesgue measure weighted by `(1 − |x|²)^α` (`ballMeasure n α`, the density `ballWeight` of the
orthogonality file); it is finite for `0 < n`, `α > −1` (`isFiniteMeasure_ballMeasure`), and its
integrals are the weighted integrals over `ℝⁿ` of that file (`integral_ballMeasure`).  As for the
sphere in `Spherical/HilbertSum.lean`, Clifford-valued functions are read in the monomial
coordinates of `Cl_{0,n}` with the Euclidean norm, where `[ā b]₀ = ∑_S a_S b_S`:
`CliffordBallL2 n α = Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (ballMeasure n α)`.

## Main results

* `inner_ballRestrictL2` — **the inner product of `L²_α` on polynomials is the scalar part of
  `gegenbauerInner`**: `⟪P, Q⟫ = [∫_{B(1)} P̄ Q (1 − |x|²)^α dx]₀`.
* `denseRange_ballRestrictL2` — **Clifford polynomials are dense in `L²_α`**: Stone–Weierstrass
  on the compact ball (`denseRange_ballRestrictAlgHom`, coordinatewise
  `denseRange_ballRestrictCoord`) and density of continuous functions in `L²` of a finite
  measure (`ContinuousMap.toLp_denseRange`).
* `iSup_cliffordGegenbauerSubmodule_eq_top` — **the `C^α_s(M_k)` span the Clifford
  polynomials**, for `0 < n`, `α > −1`: by the Fischer decomposition
  (`iSup_positionMonogenicPiece`) the polynomials are spanned by the `x^s M_k`, and the closed
  form `C^α_s(M) = ∑_i c_i x^{s−2i} M` is triangular with leading coefficient
  `2^{2p} (α + p + 1)_p (α + p + N/2)_p` (`s = 2p`) or `−2^{2p+1} (α + p + 1)_{p+1}
  (α + p + 1 + N/2)_p` (`s = 2p + 1`), `N = n + 2k`, positive in absolute value for `α > −1`
  (`gegenbauerEvenCoeff_self_pos`, `gegenbauerOddCoeff_self_neg`), so it inverts
  (`polynomialPositionPower_mem_iSup_cliffordGegenbauerSubmodule`).
* `iSup_cliffordGegenbauerL2_topologicalClosure` — **completeness**: the span of the
  `C^α_s(M)`, `M` homogeneous monogenic of degree `k`, over all `s`, `k`, is dense in `L²_α`.
* `cliffordGegenbauerL2_isHilbertSum` — **[DSS92, III.1.1.5, Theorem 1]**: with the
  orthogonality, `L²_α` is the Hilbert sum `⨁̂_{(s,k)} C^α_s(M_k)` of the finite-dimensional
  spaces `C^α_s(M_k) = {C^α_s(M) : M ∈ M_k}`; every `f ∈ L²_α` is the `L²`-convergent sum of its
  projections, with Parseval's identity (`hasSum_starProjection_cliffordGegenbauerL2`,
  `hasSum_norm_sq_starProjection_cliffordGegenbauerL2`).

## Comparison with the source

The source works with Clifford-module coefficients: `{C^α_s(P_k^{(i)})}` is a basis of the right
module `L²_α`, the `P_k^{(i)}` an orthonormal basis of `M⁺(k)`.  Here the summands are the real
spaces `C^α_s(M_k)`; since `M_k` is closed under right multiplication by Clifford constants and
`C^α_s` is right-linear, `C^α_s(M_k)` is the source's right span of the `C^α_s(P_k^{(i)})`,
`i ≤ K(m − 1; k)`.  The source's proof splits `L²_α` into the radial spaces
`L^{α(i)}_{2,k}` of `P_k^{(i)}(ξ) A(r) + ξ P_k^{(i)}(ξ) B(r)` (p. 298) and reduces completeness in
each to that of the Jacobi polynomials `P^{(m/2−1+k, α)}_p` in
`L²([−1, 1]; (1 − s)^{m/2−1+k} (1 + s)^α ds)` (p. 299).  Here no Jacobi polynomial is used:
completeness comes from the density of all polynomials and the triangularity of the closed form
(`cliffordGegenbauer_eq_gegenbauerSum`).  The hypothesis `α > −1` is the source's; it makes the
measure finite and every leading coefficient nonzero (all factors `2α + 2 + 2j` and
`2α + N + 2j` with `j ≥ 1` are positive).  Both fail at `α = −1`: the weight is not integrable,
and `C^{−1}_1(M) = −(2α + 2) x M = 0`.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set Finset

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The closed unit ball and the weighted measure -/

/-- The closed unit ball `{x : |x| ≤ 1}` of `ℝⁿ`, in the coordinate model. -/
def closedUnitBall (n : ℕ) : Set (EuclideanPoint n) :=
  {x | euclideanNorm x ≤ 1}

theorem isCompact_closedUnitBall : IsCompact (closedUnitBall n) :=
  isCompact_euclideanNorm_le 1

theorem measurableSet_closedUnitBall : MeasurableSet (closedUnitBall n) :=
  (isClosed_le continuous_euclideanNorm continuous_const).measurableSet

instance closedUnitBall.instCompactSpace : CompactSpace (closedUnitBall n) :=
  isCompact_iff_compactSpace.mp isCompact_closedUnitBall

/-- The radial profile `ballWeight α` is measurable. -/
theorem measurable_ballWeight (α : ℝ) : Measurable (ballWeight α) := by
  have h : ballWeight α = fun r => if r ≤ 1 then (1 - r ^ 2) ^ α else 0 := rfl
  rw [h]
  exact Measurable.ite measurableSet_Iic (by fun_prop) measurable_const

/-- The ball weight is nonnegative at nonnegative radii. -/
theorem ballWeight_nonneg {α r : ℝ} (hr : 0 ≤ r) : 0 ≤ ballWeight α r := by
  rcases le_or_gt r 1 with h | h
  · rw [ballWeight_of_le h]
    exact Real.rpow_nonneg (by nlinarith) _
  · rw [ballWeight_of_lt h]

/-- The density `(1 − |x|²)^α` on the closed unit ball. -/
def ballDensity (α : ℝ) (x : closedUnitBall n) : ℝ≥0 :=
  Real.toNNReal (ballWeight α (euclideanNorm (x : EuclideanPoint n)))

theorem coe_ballDensity (α : ℝ) (x : closedUnitBall n) :
    (ballDensity α x : ℝ) = ballWeight α (euclideanNorm (x : EuclideanPoint n)) :=
  Real.coe_toNNReal _ (ballWeight_nonneg (Real.sqrt_nonneg _))

theorem measurable_ballDensity (α : ℝ) : Measurable (ballDensity (n := n) α) :=
  measurable_real_toNNReal.comp ((measurable_ballWeight α).comp
    (continuous_euclideanNorm.measurable.comp measurable_subtype_coe))

/-- **The weighted measure** `(1 − |x|²)^α dx` on the closed unit ball: the measure of the inner
product `⟨f, g⟩_α` of [DSS92, III.1.1.2, p. 285] (the source's `(1 + x²)^α`). -/
def ballMeasure (n : ℕ) (α : ℝ) : Measure (closedUnitBall n) :=
  ((volume : Measure (EuclideanPoint n)).comap Subtype.val).withDensity
    fun x => (ballDensity α x : ℝ≥0∞)

/-- **Integrals for `ballMeasure n α` are the weighted integrals over `ℝⁿ`** of
`Ball/CliffordGegenbauerOrthogonality.lean`: `∫_{B(1)} g dμ_α = ∫ (1 − |x|²)^α_{+} g(x) dx`. -/
theorem integral_ballMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : ℝ)
    (g : EuclideanPoint n → E) :
    ∫ x, g x ∂ballMeasure n α = ∫ x, ballWeight α (euclideanNorm x) • g x := by
  rw [ballMeasure, integral_withDensity_eq_integral_smul (measurable_ballDensity α)]
  simp only [NNReal.smul_def, coe_ballDensity]
  rw [integral_subtype_comap measurableSet_closedUnitBall
    (fun x => ballWeight α (euclideanNorm x) • g x)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have h : 1 < euclideanNorm x := not_le.1 hx
  simp [ballWeight_of_lt h]

/-- The weight is integrable on the closed unit ball, for `0 < n` and `α > −1`. -/
theorem integrableOn_ballWeight_closedUnitBall (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    IntegrableOn (fun x : EuclideanPoint n => ballWeight α (euclideanNorm x)) (closedUnitBall n) :=
  ((integrableOn_radial_ball_iff hn).2 (integrableOn_pow_smul_ballWeight hα (n - 1))).mono_set
    fun x (hx : euclideanNorm x ≤ 1) => (show euclideanNorm x < 2 by linarith)

/-- **`ballMeasure n α` is finite** for `0 < n` and `α > −1`. -/
theorem isFiniteMeasure_ballMeasure (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    IsFiniteMeasure (ballMeasure n α) := by
  have hsub := (integrableOn_iff_comap_subtypeVal measurableSet_closedUnitBall).mp
    (integrableOn_ballWeight_closedUnitBall hn hα)
  have hfi : HasFiniteIntegral (fun x : closedUnitBall n => (ballDensity α x : ℝ))
      ((volume : Measure (EuclideanPoint n)).comap Subtype.val) := by
    have := hsub.2
    simp only [Function.comp_def] at this
    simpa only [coe_ballDensity] using this
  have := isFiniteMeasure_withDensity_ofReal hfi
  simpa only [ballMeasure, ENNReal.ofReal_coe_nnreal] using this

/-! ## `L²(B(1); (1 − |x|²)^α; Cl_{0,n})` in Euclidean coordinates -/

/-- **`L²_α = L²(B(1); (1 − |x|²)^α; Cl_{0,n})`**, the Hilbert space of the real pairing
`[⟨f, g⟩_α]₀ = ∫_{B(1)} [f̄ g]₀ (1 − |x|²)^α dx`: square-integrable functions on the closed unit
ball with values in the monomial coordinates of `Cl_{0,n}`, taken with the Euclidean norm. -/
abbrev CliffordBallL2 (n : ℕ) (α : ℝ) :=
  Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (ballMeasure n α)

/-- From the sup-norm coordinate model to `CliffordBallL2 n α`: the same functions. -/
def ballCoordLpToL2 (n : ℕ) (α : ℝ) :
    Lp (EuclideanCliffordCoordinates n) 2 (ballMeasure n α) →L[ℝ] CliffordBallL2 n α :=
  (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap.compLpL 2 (ballMeasure n α)

/-- The change of model is onto. -/
theorem ballCoordLpToL2_surjective (α : ℝ) : Function.Surjective (ballCoordLpToL2 n α) := by
  intro g
  set L := (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap
  set L' := (cliffordCoordinatesEuclideanEquiv n).symm.toContinuousLinearMap
  refine ⟨L'.compLpL 2 (ballMeasure n α) g, Lp.ext ?_⟩
  filter_upwards
    [L.coeFn_compLpL (μ := ballMeasure n α) (p := 2) (L'.compLpL 2 (ballMeasure n α) g),
    L'.coeFn_compLpL (μ := ballMeasure n α) (p := 2) g] with u h₁ h₂
  change (L.compLpL 2 (ballMeasure n α) _) u = _
  rw [h₁, h₂]
  simp [L, L']

/-! ## Stone–Weierstrass on the ball -/

/-- The `i`-th coordinate function on the closed unit ball. -/
def ballCoordinate (i : Fin n) : C(closedUnitBall n, ℝ) :=
  ⟨fun x => (x : EuclideanPoint n) i, (continuous_apply i).comp continuous_subtype_val⟩

/-- Restriction of real polynomials to the closed unit ball, as an algebra homomorphism into
`C(B(1), ℝ)`. -/
def ballRestrictAlgHom (n : ℕ) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(closedUnitBall n, ℝ) :=
  MvPolynomial.aeval ballCoordinate

@[simp]
theorem ballRestrictAlgHom_apply (p : MvPolynomial (Fin n) ℝ) (x : closedUnitBall n) :
    ballRestrictAlgHom n p x = MvPolynomial.eval (x : EuclideanPoint n) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [ballRestrictAlgHom]
  | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, ContinuousMap.mul_apply, hp]
      simp [ballRestrictAlgHom, ballCoordinate]

theorem ballRestrictAlgHom_range_separatesPoints :
    (ballRestrictAlgHom n).range.SeparatesPoints :=
  aeval_range_separatesPoints _ fun _ _ h => Subtype.ext (funext fun i => congrFun h i)

/-- **Stone–Weierstrass on the closed unit ball**: restrictions of real polynomials are dense in
`C(B(1), ℝ)`. -/
theorem denseRange_ballRestrictAlgHom : DenseRange (ballRestrictAlgHom n) :=
  denseRange_aeval_of_injective _ fun _ _ h => Subtype.ext (funext fun i => congrFun h i)

/-- Clifford polynomials on the closed unit ball, as continuous coordinate functions. -/
def ballRestrictCoord (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] C(closedUnitBall n, EuclideanCliffordCoordinates n) where
  toFun P := ⟨fun x => euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x),
    (cliffordPolynomialRealize_smooth P).continuous.comp continuous_subtype_val⟩
  map_add' P Q := ContinuousMap.ext fun x => by simp
  map_smul' c P := ContinuousMap.ext fun x => by simp

@[simp]
theorem ballRestrictCoord_apply (P : CliffordPolynomial n) (x : closedUnitBall n) :
    ballRestrictCoord n P x =
      euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x) :=
  rfl

/-- The Clifford polynomial `∑_S e_S p_S` has coordinate functions `p_S`. -/
theorem ballRestrictCoord_sum_tmul (p : Finset (Fin n) → MvPolynomial (Fin n) ℝ)
    (x : closedUnitBall n) (T : Finset (Fin n)) :
    ballRestrictCoord n (∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis n S) (p S)) x T =
      MvPolynomial.eval (x : EuclideanPoint n) (p T) := by
  classical
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [ballRestrictCoord_apply, euclideanCliffordCoordinateEquiv_realize_tmul,
    euclideanCliffordCoordinateEquiv_euclideanCliffordBasis, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **Stone–Weierstrass for Clifford-valued functions on the ball**: Clifford polynomials are
dense in `C(B(1), Cl_{0,n})`, coordinatewise. -/
theorem denseRange_ballRestrictCoord : DenseRange (ballRestrictCoord n) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hcoord : ∀ S : Finset (Fin n), ∃ p : MvPolynomial (Fin n) ℝ,
      dist (⟨fun u => f u S, (continuous_apply S).comp f.continuous⟩ : C(closedUnitBall n, ℝ))
        (ballRestrictAlgHom n p) < ε / 2 := fun S =>
    Metric.denseRange_iff.mp denseRange_ballRestrictAlgHom _ _ (half_pos hε)
  choose p hp using hcoord
  refine ⟨∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis n S) (p S), ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [ContinuousMap.dist_le (half_pos hε).le]
  intro u
  rw [dist_pi_le_iff (half_pos hε).le]
  intro T
  have h := (ContinuousMap.dist_apply_le_dist u).trans (hp T).le
  rwa [ballRestrictCoord_sum_tmul, ← ballRestrictAlgHom_apply]

/-! ## Polynomials in `L²_α` -/

/-- Clifford polynomials as classes in `L²_α` (for `0 < n`, `α > −1`, where the measure is
finite). -/
def ballRestrictL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    CliffordPolynomial n →ₗ[ℝ] CliffordBallL2 n α :=
  haveI := isFiniteMeasure_ballMeasure hn hα
  (ballCoordLpToL2 n α).toLinearMap ∘ₗ
    (ContinuousMap.toLp (E := EuclideanCliffordCoordinates n) 2 (ballMeasure n α) ℝ).toLinearMap
      ∘ₗ ballRestrictCoord n

/-- The class of a polynomial is represented by its realization, in Euclidean coordinates. -/
theorem ballRestrictL2_ae_eq (hn : 0 < n) {α : ℝ} (hα : -1 < α) (P : CliffordPolynomial n) :
    ballRestrictL2 hn hα P =ᵐ[ballMeasure n α] fun x =>
      cliffordCoordinatesEuclideanEquiv n
        (euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x)) := by
  have := isFiniteMeasure_ballMeasure hn hα
  set L := (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap
  filter_upwards [L.coeFn_compLpL (μ := ballMeasure n α) (p := 2)
      (ContinuousMap.toLp (E := EuclideanCliffordCoordinates n) 2 (ballMeasure n α) ℝ
        (ballRestrictCoord n P)),
    ContinuousMap.coeFn_toLp (E := EuclideanCliffordCoordinates n) (𝕜 := ℝ) (p := 2)
      (ballMeasure n α) (ballRestrictCoord n P)] with u h₁ h₂
  refine h₁.trans ?_
  rw [h₂]
  rfl

/-- **Polynomials are dense in `L²_α`**, for `0 < n`, `α > −1` (used in [DSS92, III.1.1.5, p. 298]):
Stone–Weierstrass on the compact ball and density of continuous functions in `L²` of the finite
measure `(1 − |x|²)^α dx`. -/
theorem denseRange_ballRestrictL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    DenseRange (ballRestrictL2 hn hα) := by
  have := isFiniteMeasure_ballMeasure hn hα
  have h1 : DenseRange
      (ContinuousMap.toLp (E := EuclideanCliffordCoordinates n) 2 (ballMeasure n α) ℝ) :=
    ContinuousMap.toLp_denseRange _ _ ℝ ENNReal.ofNat_ne_top
  have h2 := h1.comp denseRange_ballRestrictCoord
    (ContinuousMap.toLp (E := EuclideanCliffordCoordinates n) 2 (ballMeasure n α) ℝ).continuous
  exact (ballCoordLpToL2_surjective α).denseRange.comp h2 (ballCoordLpToL2 n α).continuous

/-- The scalar part of `gegenbauerInner` is the weighted integral of `[P̄ Q]₀`. -/
theorem cliffordScalarCoord_gegenbauerInner (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (P Q : CliffordPolynomial n) :
    cliffordScalarCoord n (gegenbauerInner α P Q) =
      ∫ x, ballWeight α (euclideanNorm x) •
        cliffordScalarCoord n
          (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x) := by
  set L' : EuclideanCliffordCoordinates n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (cliffordScalarCoord n ∘ₗ (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)
  have h := L'.integral_comp_comm (integrable_ballTerm hn hα P Q)
  rw [gegenbauerInner_eq]
  change L' (∫ x, ballTerm α P Q x) = _
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [L', ballTerm]

/-- **The inner product of `L²_α` on polynomials is the scalar part of the ball pairing**:
`⟪P, Q⟫ = [⟨P, Q⟩_α]₀ = ∫_{B(1)} [P̄ Q]₀ (1 − |x|²)^α dx`. -/
theorem inner_ballRestrictL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (P Q : CliffordPolynomial n) :
    inner ℝ (ballRestrictL2 hn hα P) (ballRestrictL2 hn hα Q) =
      cliffordScalarCoord n (gegenbauerInner α P Q) := by
  rw [L2.inner_def, cliffordScalarCoord_gegenbauerInner hn hα]
  have h : (fun x : closedUnitBall n =>
      inner ℝ ((ballRestrictL2 hn hα P : CliffordBallL2 n α) x)
        ((ballRestrictL2 hn hα Q : CliffordBallL2 n α) x)) =ᵐ[ballMeasure n α]
      fun x => cliffordScalarCoord n (cliffordConj (cliffordPolynomialRealize n P x) *
        cliffordPolynomialRealize n Q x) := by
    filter_upwards [ballRestrictL2_ae_eq hn hα P, ballRestrictL2_ae_eq hn hα Q] with x h₁ h₂
    rw [h₁, h₂]
    exact inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv _ _
  rw [integral_congr_ae h]
  exact integral_ballMeasure α (fun x => cliffordScalarCoord n
    (cliffordConj (cliffordPolynomialRealize n P x) * cliffordPolynomialRealize n Q x))

/-- The norm of `L²_α` on polynomials: `‖P‖² = [⟨P, P⟩_α]₀`. -/
theorem norm_sq_ballRestrictL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (P : CliffordPolynomial n) :
    ‖ballRestrictL2 hn hα P‖ ^ 2 = cliffordScalarCoord n (gegenbauerInner α P P) := by
  rw [← real_inner_self_eq_norm_sq, inner_ballRestrictL2]

/-! ## The `C^α_s(M_k)` span the Clifford polynomials -/

/-- The leading even coefficient `e_{α,N}(p, p) = 2^{2p} (α + p + 1)_p (α + p + N/2)_p` is
positive for `α > −1`. -/
theorem gegenbauerEvenCoeff_self_pos {α : ℝ} (hα : -1 < α) (N p : ℕ) :
    0 < gegenbauerEvenCoeff α N p p := by
  rw [gegenbauerEvenCoeff_self]
  simp only [gegenbauerRise]
  have hp : (0 : ℝ) ≤ p := p.cast_nonneg
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  refine mul_pos (Finset.prod_pos fun l _ => ?_) (Finset.prod_pos fun l hl => ?_)
  · have : (0 : ℝ) ≤ l := l.cast_nonneg
    linarith
  · have : (1 : ℝ) ≤ p := by
      have := Finset.mem_range.1 hl
      exact_mod_cast (show 1 ≤ p by omega)
    have : (0 : ℝ) ≤ l := l.cast_nonneg
    linarith

/-- The leading odd coefficient `o_{α,N}(p, p) = −2^{2p+1} (α + p + 1)_{p+1} (α + p + 1 + N/2)_p`
is negative for `α > −1`. -/
theorem gegenbauerOddCoeff_self_neg {α : ℝ} (hα : -1 < α) (N p : ℕ) :
    gegenbauerOddCoeff α N p p < 0 := by
  rw [gegenbauerOddCoeff_self, neg_lt_zero]
  simp only [gegenbauerRise]
  have hp : (0 : ℝ) ≤ p := p.cast_nonneg
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  refine mul_pos (Finset.prod_pos fun l _ => ?_) (Finset.prod_pos fun l _ => ?_)
  · have : (0 : ℝ) ≤ l := l.cast_nonneg
    linarith
  · have : (0 : ℝ) ≤ l := l.cast_nonneg
    linarith

/-- `C^α_s` as a real-linear map. -/
def cliffordGegenbauerLinearMap (α : ℝ) (s : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n where
  toFun := cliffordGegenbauer α s
  map_add' := cliffordGegenbauer_add α s
  map_smul' := cliffordGegenbauer_smul α s

/-- The space `C^α_s(M_k) = {C^α_s(M) : M ∈ M_k}` of Clifford–Gegenbauer polynomials of order `s`
on the homogeneous monogenics of degree `k`. -/
def cliffordGegenbauerSubmodule (n : ℕ) (α : ℝ) (s k : ℕ) : Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousMonogenicSubmodule n k).map (cliffordGegenbauerLinearMap α s)

theorem cliffordGegenbauer_mem_cliffordGegenbauerSubmodule (α : ℝ) (s : ℕ) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    cliffordGegenbauer α s M ∈ cliffordGegenbauerSubmodule n α s k :=
  ⟨M, hM, rfl⟩

/-- **The closed form inverts**: for `α > −1` and `M` homogeneous monogenic of degree `k`,
`x^s M` is a combination of `C^α_0(M), …, C^α_s(M)`, since `C^α_s(M)` is `x^s M` times a nonzero
constant plus lower powers `x^{s−2i} M`. -/
theorem polynomialPositionPower_mem_iSup_cliffordGegenbauerSubmodule {α : ℝ} (hα : -1 < α)
    {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) :
    polynomialPositionPower s M ∈ ⨆ t, cliffordGegenbauerSubmodule n α t k := by
  set W := ⨆ t, cliffordGegenbauerSubmodule n α t k
  have hC : ∀ t, cliffordGegenbauer α t M ∈ W := fun t =>
    Submodule.mem_iSup_of_mem t (cliffordGegenbauer_mem_cliffordGegenbauerSubmodule α t hM)
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · have hsum := (cliffordGegenbauer_eq_gegenbauerSum hMh hMm p α).1
    rw [gegenbauerEvenSum, Finset.sum_range_succ] at hsum
    have hlow : ∑ i ∈ range p, gegenbauerEvenCoeff α (n + 2 * k) p i •
        polynomialPositionPower (2 * i) M ∈ W :=
      Submodule.sum_mem _ fun i hi => W.smul_mem _ (ih (2 * i) (by
        have := Finset.mem_range.1 hi
        omega))
    have he := (gegenbauerEvenCoeff_self_pos hα (n + 2 * k) p).ne'
    have hx : polynomialPositionPower (2 * p) M =
        (gegenbauerEvenCoeff α (n + 2 * k) p p)⁻¹ •
          (cliffordGegenbauer α (2 * p) M - ∑ i ∈ range p, gegenbauerEvenCoeff α (n + 2 * k) p i •
            polynomialPositionPower (2 * i) M) := by
      rw [hsum, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ he, one_smul]
    rw [hx]
    exact W.smul_mem _ (W.sub_mem (hC _) hlow)
  · have hsum := (cliffordGegenbauer_eq_gegenbauerSum hMh hMm p α).2
    rw [gegenbauerOddSum, Finset.sum_range_succ] at hsum
    have hlow : ∑ i ∈ range p, gegenbauerOddCoeff α (n + 2 * k) p i •
        polynomialPositionPower (2 * i + 1) M ∈ W :=
      Submodule.sum_mem _ fun i hi => W.smul_mem _ (ih (2 * i + 1) (by
        have := Finset.mem_range.1 hi
        omega))
    have ho := (gegenbauerOddCoeff_self_neg hα (n + 2 * k) p).ne
    have hx : polynomialPositionPower (2 * p + 1) M =
        (gegenbauerOddCoeff α (n + 2 * k) p p)⁻¹ •
          (cliffordGegenbauer α (2 * p + 1) M - ∑ i ∈ range p,
            gegenbauerOddCoeff α (n + 2 * k) p i • polynomialPositionPower (2 * i + 1) M) := by
      rw [hsum, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ho, one_smul]
    rw [hx]
    exact W.smul_mem _ (W.sub_mem (hC _) hlow)

/-- **The Clifford–Gegenbauer polynomials span the Clifford polynomials**: for `0 < n` and
`α > −1`, every Clifford polynomial is a finite sum of `C^α_s(M)`, `M` homogeneous monogenic.
The Fischer decomposition (`iSup_positionMonogenicPiece`) writes it as a sum of `x^s M_k`, and
`polynomialPositionPower_mem_iSup_cliffordGegenbauerSubmodule` inverts the closed form. -/
theorem iSup_cliffordGegenbauerSubmodule_eq_top (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    ⨆ i : ℕ × ℕ, cliffordGegenbauerSubmodule n α i.1 i.2 = ⊤ := by
  set W := ⨆ i : ℕ × ℕ, cliffordGegenbauerSubmodule n α i.1 i.2
  have hpow : ∀ k (M : CliffordPolynomial n), M ∈ homogeneousMonogenicSubmodule n k →
      ∀ s, polynomialPositionPower s M ∈ W := fun k M hM s =>
    (iSup_le fun t => le_iSup (fun i : ℕ × ℕ => cliffordGegenbauerSubmodule n α i.1 i.2) (t, k))
      (polynomialPositionPower_mem_iSup_cliffordGegenbauerSubmodule hα hM s)
  have hhom : ∀ d, (homogeneousCliffordSubmodule n d).restrictScalars ℝ ≤ W := by
    intro d
    rw [← iSup_positionMonogenicPiece hn d]
    refine iSup_le fun s => ?_
    rintro _ ⟨M, hM, rfl⟩
    rw [polynomialPositionPowerLinearMap_apply]
    exact hpow _ M hM s
  refine eq_top_iff.2 fun P _ => ?_
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent P
  rw [← hN N le_rfl]
  exact Submodule.sum_mem _ fun d _ => hhom d (cliffordHomogeneousComponent_mem d P)

/-! ## Completeness and the Hilbert sum -/

/-- The space `C^α_s(M_k)` in `L²_α`. -/
def cliffordGegenbauerL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α) (s k : ℕ) :
    Submodule ℝ (CliffordBallL2 n α) :=
  (cliffordGegenbauerSubmodule n α s k).map (ballRestrictL2 hn hα)

instance cliffordGegenbauerL2.instFiniteDimensional (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (s k : ℕ) : FiniteDimensional ℝ (cliffordGegenbauerL2 hn hα s k) :=
  haveI : Module.Finite ℝ (cliffordGegenbauerSubmodule n α s k) := Module.Finite.map _ _
  Module.Finite.map _ _

/-- **Orthogonality in `L²_α`** ([DSS92, III.1.1.4, Theorem 3, p. 290]): `C^α_s(M_k) ⊥ C^α_t(M_l)`
whenever `s ≠ t` or `k ≠ l`. -/
theorem cliffordGegenbauerL2_isOrtho (hn : 0 < n) {α : ℝ} (hα : -1 < α) {s t k l : ℕ}
    (h : s ≠ t ∨ k ≠ l) :
    cliffordGegenbauerL2 hn hα s k ⟂ cliffordGegenbauerL2 hn hα t l := by
  rw [Submodule.isOrtho_iff_inner_eq]
  rintro _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩ _ ⟨_, ⟨N, hN, rfl⟩, rfl⟩
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  obtain ⟨hNh, hNm⟩ := (mem_homogeneousMonogenicSubmodule N).1 hN
  rw [inner_ballRestrictL2]
  change cliffordScalarCoord n
    (gegenbauerInner α (cliffordGegenbauer α s M) (cliffordGegenbauer α t N)) = 0
  rw [gegenbauerInner_cliffordGegenbauer_eq_zero hn hα hMh hMm hNh hNm h, map_zero]

/-- The spaces `C^α_s(M_k)` form an orthogonal family in `L²_α`. -/
theorem cliffordGegenbauerL2_orthogonalFamily (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    OrthogonalFamily ℝ (fun i : ℕ × ℕ => cliffordGegenbauerL2 hn hα i.1 i.2)
      fun i => (cliffordGegenbauerL2 hn hα i.1 i.2).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.2 fun i j hij => cliffordGegenbauerL2_isOrtho hn hα (by
    by_contra h
    push Not at h
    exact hij (Prod.ext h.1 h.2))

/-- **Completeness of the Clifford–Gegenbauer polynomials** ([DSS92, III.1.1.5, Theorem 1,
p. 299]): for `0 < n` and `α > −1`, the span of the `C^α_s(M)`, `M` homogeneous monogenic of
degree `k`, over all `s` and `k`, is dense in `L²(B(1); (1 − |x|²)^α; Cl_{0,n})`. -/
theorem iSup_cliffordGegenbauerL2_topologicalClosure (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    (⨆ i : ℕ × ℕ, cliffordGegenbauerL2 hn hα i.1 i.2).topologicalClosure = ⊤ := by
  have h : ⨆ i : ℕ × ℕ, cliffordGegenbauerL2 hn hα i.1 i.2 =
      LinearMap.range (ballRestrictL2 hn hα) := by
    rw [LinearMap.range_eq_map, ← iSup_cliffordGegenbauerSubmodule_eq_top hn hα,
      Submodule.map_iSup]
    rfl
  rw [h, ← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range]
  exact denseRange_ballRestrictL2 hn hα

/-- **`L²_α = ⨁̂_{(s,k)} C^α_s(M_k)`** ([DSS92, III.1.1.5, Theorem 1, p. 299]): for `0 < n` and
`α > −1`, the Clifford–Gegenbauer spaces `C^α_s(M_k)` form a Hilbert sum of
`L²(B(1); (1 − |x|²)^α; Cl_{0,n})`. -/
theorem cliffordGegenbauerL2_isHilbertSum (hn : 0 < n) {α : ℝ} (hα : -1 < α) :
    IsHilbertSum ℝ (fun i : ℕ × ℕ => cliffordGegenbauerL2 hn hα i.1 i.2)
      fun i => (cliffordGegenbauerL2 hn hα i.1 i.2).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _ (cliffordGegenbauerL2_orthogonalFamily hn hα)
    (iSup_cliffordGegenbauerL2_topologicalClosure hn hα).ge

/-- **The Clifford–Gegenbauer expansion**: every `f ∈ L²_α` is the `L²`-convergent sum of its
orthogonal projections onto the spaces `C^α_s(M_k)`. -/
theorem hasSum_starProjection_cliffordGegenbauerL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (f : CliffordBallL2 n α) :
    HasSum (fun i : ℕ × ℕ => (cliffordGegenbauerL2 hn hα i.1 i.2).starProjection f) f :=
  hasSum_starProjection_of_isHilbertSum (cliffordGegenbauerL2_isHilbertSum hn hα) f

/-- **Parseval's identity for the Clifford–Gegenbauer expansion**:
`‖f‖² = ∑_{(s,k)} ‖Π_{s,k} f‖²` in `L²_α`. -/
theorem hasSum_norm_sq_starProjection_cliffordGegenbauerL2 (hn : 0 < n) {α : ℝ} (hα : -1 < α)
    (f : CliffordBallL2 n α) :
    HasSum (fun i : ℕ × ℕ => ‖(cliffordGegenbauerL2 hn hα i.1 i.2).starProjection f‖ ^ 2)
      (‖f‖ ^ 2) :=
  hasSum_norm_sq_starProjection_of_isHilbertSum (cliffordGegenbauerL2_isHilbertSum hn hα) f

end CliffordAnalysis
