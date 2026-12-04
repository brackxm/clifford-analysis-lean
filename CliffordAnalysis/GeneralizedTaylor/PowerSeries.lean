/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.PolynomialFunction
public import CliffordAnalysis.Harmonic.GeneralizedCKPowerSeries

/-!
# The generalized CK extension of an analytic coefficient lies in `T_k`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, `P ∈ M⁺ₓ(k)` free of `y` (`∂ₓ P = 0`, `Eₓ P = k P`)
and `A(y) = ∑_α y^α a_α` a Clifford-valued power series on the axis with
`∑_α ‖a_α‖ r^{|α|} < ∞` for `r < R`: the generalized CK extension
`F = GCK(P A) = ∑_α GCK(P y^α a_α)` (`Harmonic/GeneralizedCKPowerSeries.lean`) is monogenic on
`B(0, R/C)`, lies in `T_k` — its Taylor polynomials at `0` are kept by `Π(k)`, `F_j = δ_{jk} F` —
and has generalized Taylor coefficient
`T_k(F)(x, y) = P(x) A(y)` for `(0, y) ∈ B(0, R/C)`: the existence half of [DSS92, II.5.1,
Theorem 5.1.3 (ii), p. 268] for an analytic coefficient (with Definition 5.1.2 and Theorem 5.1.3
(i)); with `eq_of_generalizedTaylorCoefficient_eq` it is unique. `C = generalizedCKRadiusConst` is
the constant of the convergence region of `generalizedCKPowerSeries`.

* `blockEuler_polyScalarMul_monomial` — `E_U (y^α F) = |α| y^α F` for `α` supported in `U`, `F` free
  of the variables of `U`.
* `degreeFiber`, `sum_range_sum_degreeFiber`, `tendsto_biUnion_degreeFiber` — the multi-indices with
  `|α| + k = d`; summing by degree.
* `generalizedCKPowerSeriesPart` — the part `F_d = ∑_{|α| + k = d} GCK(P y^α a_α)` of degree `d`;
  `generalizedCKPowerSeriesPart_mem_generalizedTaylorPolynomialSpace` — it is monogenic, homogeneous
  of degree `d` and kept by `Π(k)` (`generalizedCKPowerTerm_mem_generalizedTaylorPolynomialSpace`).
* `tendstoLocallyUniformlyOn_generalizedCKPowerSeriesPart` — `∑_{d<N} F_d → F` locally uniformly on
  `B(0, R/C)`.
* `generalizedCKPowerSeries_monogenic_and_taylorPolynomial` — **`F` is monogenic on `B(0, R/C)` and
  its Taylor polynomials at `0` are the `F_d`**.
* `blockProjection_taylorPolynomial_generalizedCKPowerSeries` — **`F ∈ T_k`**:
  `Π(j) F_d = δ_{jk} F_d`.
* `generalizedTaylorFunction_generalizedCKPowerSeries_of_ne`,
  `cliffordCoordinatesL2_generalizedTaylorFunction_generalizedCKPowerSeries` — **`F_j = 0` for
  `j ≠ k`, and `F_k = F` on `B(0, R/C)`**.
* `cliffordPowerSeries` — the value `A(z) = ∑_α z^α a_α`;
  `generalizedTaylorCoefficient_generalizedCKPowerSeries` — **`T_k(F)(x, y) = P(x) A(y)`** for
  `(0, y) ∈ B(0, R/C)`; `generalizedTaylorCoefficient_generalizedCKPowerSeries_of_ne` —
  `T_j(F) = 0`, `j ≠ k`.
* `eq_generalizedCKPowerSeries_of_generalizedTaylorCoefficient` — **uniqueness**: a function
  monogenic near `B(0, R/C)` with `T_k(f) = P A` and `T_j(f) = 0`, `j ≠ k`, near the axis is `F` on
  `B(0, R/C)`.

## Deviations from the source

The coefficient is one product `P(x) A(y)`, `P` a polynomial free of `y`, rather than an
`M⁺(p, k; C)`-valued analytic function on a domain `Ω` of the axis; the source reduces the latter
to finitely many such products along a basis of `M⁺(p, k; C)`. `A` is one power series about `0`,
given by its multi-index coefficients, indexed by the multi-indices of `ℝ^{a+b}` vanishing on the
block `x` (the analytic form is `GeneralizedTaylor/AnalyticCoefficient.lean`); everything holds
on the ball `B(0, R/C)` about the origin, not on a neighbourhood of `Ω`. `T_k` is read through the
Taylor polynomials (`Π(k) F_d = F_d`) and the generalized Taylor functions (`F_j = δ_{jk} F`), and
the values of `T_k(F)` are compared in coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Finset
open scoped ENNReal NNReal

open ClassicalAnalysis

namespace CliffordAnalysis

section Algebra

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- Multiplying `q F` by the coordinate `xᵢ` multiplies `q`. -/
theorem polynomialCoordinateMultiplication_polyScalarMul_eq (i : Fin n)
    (q : MvPolynomial (Fin n) ℝ) (F : CliffordPolynomial n) :
    polynomialCoordinateMultiplication i (polyScalarMul q F) =
      polyScalarMul (MvPolynomial.X i * q) F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl]
      simp only [polyScalarMul_tmul, polynomialCoordinateMultiplication_tmul, mul_assoc]
  | add F G hF hG => rw [map_add, map_add, hF, hG, map_add]

/-- `(r q) F = r (q F)` for real `r`. -/
theorem polyScalarMul_smul_left (r : ℝ) (q : MvPolynomial (Fin n) ℝ) (F : CliffordPolynomial n) :
    polyScalarMul (r • q) F = r • polyScalarMul q F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl]
      simp only [polyScalarMul_tmul, CliffordPolynomial.tmul, smul_mul_assoc,
        TensorProduct.tmul_smul]
  | add F G hF hG => rw [map_add, map_add, hF, hG, smul_add]

/-- **The Euler operator of a block on `y^α F`**: `E_U (y^α F) = |α| y^α F` when `α` is supported in
`U` and `F` does not depend on the variables of `U`. -/
theorem blockEuler_polyScalarMul_monomial {U : Finset (Fin n)} {α : Fin n →₀ ℕ}
    (hα : ∀ i, α i ≠ 0 → i ∈ U) {F : CliffordPolynomial n}
    (hF : ∀ i ∈ U, polynomialPartialDerivative i F = 0) :
    blockEuler U (polyScalarMul (MvPolynomial.monomial α 1) F) =
      (α.degree : ℝ) • polyScalarMul (MvPolynomial.monomial α 1) F := by
  rw [blockEuler_apply]
  have h : ∀ i ∈ U, polynomialCoordinateMultiplication i (polynomialPartialDerivative i
      (polyScalarMul (MvPolynomial.monomial α 1) F)) =
        (α i : ℝ) • polyScalarMul (MvPolynomial.monomial α 1) F := fun i hi => by
    rw [polynomialPartialDerivative_polyScalarMul, hF i hi, map_zero, add_zero,
      polynomialCoordinateMultiplication_polyScalarMul_eq, MvPolynomial.X_mul_pderiv_monomial,
      ← Nat.cast_smul_eq_nsmul ℝ, polyScalarMul_smul_left]
  rw [Finset.sum_congr rfl h, ← Finset.sum_smul]
  congr 1
  rw [Finsupp.degree_eq_sum, Nat.cast_sum]
  exact Finset.sum_subset (Finset.subset_univ U) fun i _ hi => by
    by_contra h
    exact hi (hα i fun h' => h (by simp [h']))

/-- The multi-indices `α` with `|α| + k = d`. -/
def degreeFiber (n k d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.univ.finsuppAntidiag (d - k)).filter fun _ => k ≤ d

/-- `α` lies in the fibre of `d` iff `|α| + k = d`. -/
theorem mem_degreeFiber {k d : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ degreeFiber n k d ↔ α.degree + k = d := by
  have e : Finset.univ.sum α = α.degree := (Finsupp.degree_eq_sum α).symm
  rw [degreeFiber, Finset.mem_filter, Finset.mem_finsuppAntidiag, e]
  simp only [Finset.subset_univ, and_true]
  constructor
  · rintro ⟨h1, h2⟩; omega
  · intro h; omega

/-- The fibres `|α| + k = d`, `d < N`, cover the `α` with `|α| + k < N`. -/
theorem mem_biUnion_degreeFiber {k N : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ (Finset.range N).biUnion (degreeFiber n k) ↔ α.degree + k < N := by
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_degreeFiber]
  exact ⟨fun ⟨d, hd, h⟩ => h ▸ hd, fun h => ⟨_, h, rfl⟩⟩

/-- The finite sets `{α : |α| + k < N}` exhaust the multi-indices. -/
theorem tendsto_biUnion_degreeFiber (k : ℕ) :
    Tendsto (fun N => (Finset.range N).biUnion (degreeFiber n k)) atTop atTop :=
  tendsto_atTop_finset_of_monotone
    (fun _ _ h => Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono h))
    fun α => ⟨α.degree + k + 1, mem_biUnion_degreeFiber.2 (Nat.lt_succ_self _)⟩

/-- A sum over the fibres `|α| + k = d`, `d < N`, is a sum over the `α` with `|α| + k < N`. -/
theorem sum_range_sum_degreeFiber {M : Type*} [AddCommMonoid M] (k N : ℕ)
    (g : (Fin n →₀ ℕ) → M) :
    ∑ d ∈ Finset.range N, ∑ α ∈ degreeFiber n k d, g α =
      ∑ α ∈ (Finset.range N).biUnion (degreeFiber n k), g α := by
  refine (Finset.sum_biUnion fun d _ d' _ hdd' => ?_).symm
  refine Finset.disjoint_left.2 fun α h h' => hdd' ?_
  rw [mem_degreeFiber] at h h'
  exact h.symm.trans h'

/-- **The part of degree `d` of the generalized CK extension of `P(x) A(y)`**: the sum of the
`GCK(P y^α a_α)` with `|α| + k = d`. -/
def generalizedCKPowerSeriesPart (S T : Finset (Fin n)) (k : ℕ) (P : CliffordPolynomial n)
    (c : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) (d : ℕ) : CliffordPolynomial n :=
  ∑ α ∈ degreeFiber n k d, generalizedCKPowerTerm S T k P c α

/-- The partial sums over the finite sets of multi-indices converge uniformly on
`{z : C ‖z‖ ≤ r}` when `∑_α ‖a_α‖ r^{|α|} < ∞`. -/
theorem tendstoUniformlyOn_generalizedCKPowerSeries {S T : Finset (Fin n)} (hS : 1 ≤ S.card) (k : ℕ)
    {P : CliffordPolynomial n} (hPT : ∀ t ∈ T, polynomialPartialDerivative t P = 0)
    (c : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) {r : ℝ}
    (hsum : Summable fun α => ‖𝔈 (c α)‖ * r ^ α.degree) :
    TendstoUniformlyOn (fun s : Finset (Fin n →₀ ℕ) => fun z => ∑ α ∈ s,
        𝔈 (cliffordPolynomialRealize n (generalizedCKPowerTerm S T k P c α) z))
      (fun z => 𝔈 (generalizedCKPowerSeries S T k P c z)) atTop
      {z | generalizedCKRadiusConst n T * ‖z‖ ≤ r} := by
  set C := generalizedCKRadiusConst n T
  have hC : 1 ≤ C := one_le_generalizedCKRadiusConst T
  have hCpos : (0 : ℝ) < C := by linarith
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanPoint n) (r / C)).exists_bound_of_continuousOn
    ((cliffordPolynomialRealize_smooth P).continuous.continuousOn)
  have hT := tendstoUniformlyOn_tsum (hsum.mul_left (‖cliffordMulCoord n‖ * max M 0))
    (f := fun α z => 𝔈 (cliffordPolynomialRealize n (generalizedCKPowerTerm S T k P c α) z))
    (s := {z | C * ‖z‖ ≤ r}) fun α z hz => by
      refine (norm_realize_generalizedCKPowerTerm_le hS k hPT c α z).trans ?_
      have hzr : C * ‖z‖ ≤ r := hz
      have hzb : z ∈ Metric.closedBall (0 : EuclideanPoint n) (r / C) := by
        rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀ hCpos, mul_comm]; exact hzr
      have hPz : ‖𝔈 (cliffordPolynomialRealize n P z)‖ ≤ max M 0 :=
        (hM z hzb).trans (le_max_left _ _)
      have hr : 0 ≤ r := (by positivity : (0 : ℝ) ≤ C * ‖z‖).trans hzr
      calc (C * ‖z‖) ^ α.degree * (‖cliffordMulCoord n‖ * ‖𝔈 (cliffordPolynomialRealize n P z)‖ *
            ‖𝔈 (c α)‖)
          ≤ r ^ α.degree * (‖cliffordMulCoord n‖ * max M 0 * ‖𝔈 (c α)‖) := by
            gcongr
        _ = _ := by ring
  refine hT.congr_right fun z _ => ?_
  simp [generalizedCKPowerSeries]

/-- **The series of the homogeneous parts converges locally uniformly on `B(0, R/C)`**, in
coordinates, `C = generalizedCKRadiusConst n T`, when `∑_α ‖a_α‖ r^{|α|} < ∞` for `0 ≤ r < R`. -/
theorem tendstoLocallyUniformlyOn_generalizedCKPowerSeriesPart {S T : Finset (Fin n)}
    (hS : 1 ≤ S.card)
    (k : ℕ) {P : CliffordPolynomial n} (hPT : ∀ t ∈ T, polynomialPartialDerivative t P = 0)
    (c : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) {R : ℝ} (hR : 0 < R)
    (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun α => ‖𝔈 (c α)‖ * r ^ α.degree) :
    TendstoLocallyUniformlyOn (fun N v => ∑ d ∈ Finset.range N, cliffordCoordinatesL2
        (cliffordPolynomialRealize n (generalizedCKPowerSeriesPart S T k P c d)) v)
      (cliffordCoordinatesL2 (generalizedCKPowerSeries S T k P c)) atTop
      (ball 0 (R / generalizedCKRadiusConst n T)) := by
  set C := generalizedCKRadiusConst n T
  have hC : 1 ≤ C := one_le_generalizedCKRadiusConst T
  have hCpos : (0 : ℝ) < C := by linarith
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun K hK hKc => ?_
  obtain ⟨r', hr', hKr⟩ := exists_lt_subset_ball hKc.isClosed hK
  have hr0 : 0 ≤ C * max r' 0 := by positivity
  have hrR : C * max r' 0 < R := by
    have h : max r' 0 < R / C := max_lt hr' (div_pos hR hCpos)
    calc C * max r' 0 < C * (R / C) := mul_lt_mul_of_pos_left h hCpos
      _ = R := by field_simp
  have hA := tendstoUniformlyOn_generalizedCKPowerSeries hS k hPT c (hsum _ hr0 hrR)
  have hB : TendstoUniformlyOn (fun N => fun z => ∑ α ∈ (Finset.range N).biUnion (degreeFiber n k),
      𝔈 (cliffordPolynomialRealize n (generalizedCKPowerTerm S T k P c α) z))
      (fun z => 𝔈 (generalizedCKPowerSeries S T k P c z)) atTop {z | C * ‖z‖ ≤ C * max r' 0} :=
    fun u hu => (tendsto_biUnion_degreeFiber k).eventually (hA u hu)
  refine ((hB.comp (euclideanSpaceEquiv n)).mono fun v hv => ?_).congr
    (Eventually.of_forall fun N v _ => ?_) |>.congr_right fun v _ => rfl
  · have hv' : ‖v‖ < r' := mem_ball_zero_iff.1 (hKr hv)
    have he : ‖euclideanSpaceEquiv n v‖ ≤ ‖v‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => PiLp.norm_apply_le v i
    change C * ‖euclideanSpaceEquiv n v‖ ≤ C * max r' 0
    exact mul_le_mul_of_nonneg_left (he.trans (hv'.le.trans (le_max_left _ _))) hCpos.le
  · simp only [Function.comp_apply, cliffordCoordinatesL2, cliffordCoordinates_apply,
      generalizedCKPowerSeriesPart, map_sum, Finset.sum_apply]
    rw [sum_range_sum_degreeFiber]

/-- The value `A(z) = ∑_α z^α a_α` of a Clifford-valued power series, summed in coordinates. -/
def cliffordPowerSeries (c : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n) (z : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' α, MvPolynomial.eval z (MvPolynomial.monomial α 1) • 𝔈 (c α))

/-- The sup norm of a point is at most its Euclidean norm. -/
theorem norm_euclideanSpaceEquiv_le (v : EuclideanSpace ℝ (Fin n)) :
    ‖euclideanSpaceEquiv n v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i => PiLp.norm_apply_le v i

end Algebra

section TwoBlocks

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- The term `GCK(P y^α a_α)` is a polynomial of `T_k` homogeneous of degree `|α| + k`. -/
theorem generalizedCKPowerTerm_mem_generalizedTaylorPolynomialSpace (ha : 0 < a)
    (hb : 0 < b) {k : ℕ}
    {P : CliffordPolynomial (a + b)} (hPD : blockDirac (firstBlock a b) P = 0)
    (hPE : blockEuler (firstBlock a b) P = (k : ℝ) • P)
    (hPT : ∀ t ∈ secondBlock a b, polynomialPartialDerivative t P = 0)
    {c : (Fin (a + b) →₀ ℕ) → EuclideanCliffordAlgebra (a + b)}
    (hc : ∀ α, c α ≠ 0 → ∀ s ∈ firstBlock a b, α s = 0) (α : Fin (a + b) →₀ ℕ) :
    generalizedCKPowerTerm (firstBlock a b) (secondBlock a b) k P c α ∈
      generalizedTaylorPolynomialSpace a b k (α.degree + k) := by
  by_cases h0 : c α = 0
  · have : polynomialRightMul (c α) P = 0 := by rw [h0]; exact polynomialRightMul_zero_left P
    have hz : generalizedCKPowerTerm (firstBlock a b) (secondBlock a b) k P c α = 0 := by
      rw [generalizedCKPowerTerm, this, map_zero, generalizedCKExtension]
      exact Finset.sum_eq_zero fun l _ => by rw [iterate_map_zero, iterate_map_zero, smul_zero]
    rw [hz]
    exact zero_mem _
  · have hα := hc α h0
    have hq : ∀ s ∈ firstBlock a b, MvPolynomial.pderiv s (MvPolynomial.monomial α (1 : ℝ)) = 0 :=
      fun s hs => pderiv_monomial_eq_zero (hα s hs) 1
    have hPaT : ∀ t ∈ secondBlock a b,
        polynomialPartialDerivative t (polynomialRightMul (c α) P) = 0 := fun t ht => by
      rw [← polynomialRightMul_polynomialPartialDerivative, hPT t ht, map_zero]
    have hsupp : ∀ i, α i ≠ 0 → i ∈ secondBlock a b := fun i hi => by
      have : i ∈ firstBlock a b ∪ secondBlock a b := by
        rw [firstBlock_union_secondBlock]; exact Finset.mem_univ i
      rcases Finset.mem_union.1 this with h | h
      · exact absurd (hα i h) hi
      · exact h
    have h := generalizedCKExtension_mem_generalizedTaylorPolynomialSpace ha hb
        (Nat.le_add_left k α.degree)
      (P := polyScalarMul (MvPolynomial.monomial α 1) (polynomialRightMul (c α) P))
      (mem_generalizedTaylorLeadingSpace.2 ⟨?_, ?_, ?_⟩)
    · rw [Nat.add_sub_cancel] at h
      exact h
    · rw [blockDirac_polyScalarMul_of_pderiv_eq_zero hq, ← polynomialRightMul_blockDirac, hPD, map_zero,
        map_zero]
    · rw [blockEuler_polyScalarMul_of_pderiv_eq_zero hq, ← polynomialRightMul_blockEuler, hPE, map_smul,
        LinearMap.map_smul_of_tower]
    · rw [Nat.add_sub_cancel]
      exact blockEuler_polyScalarMul_monomial hsupp hPaT

/-- The part of `x`-degree `k` of `GCK(P y^α a_α)` is `P y^α a_α`. -/
theorem blockComponent_generalizedCKPowerTerm {k : ℕ} {P : CliffordPolynomial (a + b)}
    (hPE : blockEuler (firstBlock a b) P = (k : ℝ) • P)
    {c : (Fin (a + b) →₀ ℕ) → EuclideanCliffordAlgebra (a + b)}
    (hc : ∀ α, c α ≠ 0 → ∀ s ∈ firstBlock a b, α s = 0) (α : Fin (a + b) →₀ ℕ) :
    blockComponent (firstBlock a b) k (generalizedCKPowerTerm (firstBlock a b) (secondBlock a b) k
        P c α) =
      polyScalarMul (MvPolynomial.monomial α 1) (polynomialRightMul (c α) P) := by
  by_cases h0 : c α = 0
  · have : polynomialRightMul (c α) P = 0 := by rw [h0]; exact polynomialRightMul_zero_left P
    have hz : generalizedCKPowerTerm (firstBlock a b) (secondBlock a b) k P c α = 0 := by
      rw [generalizedCKPowerTerm, this, map_zero, generalizedCKExtension]
      exact Finset.sum_eq_zero fun l _ => by rw [iterate_map_zero, iterate_map_zero, smul_zero]
    rw [hz, this, map_zero, map_zero]
  · have hq : ∀ s ∈ firstBlock a b, MvPolynomial.pderiv s (MvPolynomial.monomial α (1 : ℝ)) = 0 :=
      fun s hs => pderiv_monomial_eq_zero (hc α h0 s hs) 1
    exact blockComponent_generalizedCKExtension_self firstBlock_disjoint_secondBlock (by
      rw [blockEuler_polyScalarMul_of_pderiv_eq_zero hq, ← polynomialRightMul_blockEuler, hPE, map_smul,
        LinearMap.map_smul_of_tower])

/-- The part of degree `d` is a polynomial of `T_k` homogeneous of degree `d`. -/
theorem generalizedCKPowerSeriesPart_mem_generalizedTaylorPolynomialSpace (ha : 0 < a) (hb : 0 < b)
    {k : ℕ} {P : CliffordPolynomial (a + b)} (hPD : blockDirac (firstBlock a b) P = 0)
    (hPE : blockEuler (firstBlock a b) P = (k : ℝ) • P)
    (hPT : ∀ t ∈ secondBlock a b, polynomialPartialDerivative t P = 0)
    {c : (Fin (a + b) →₀ ℕ) → EuclideanCliffordAlgebra (a + b)}
    (hc : ∀ α, c α ≠ 0 → ∀ s ∈ firstBlock a b, α s = 0) (d : ℕ) :
    generalizedCKPowerSeriesPart (firstBlock a b) (secondBlock a b) k P c d ∈
      generalizedTaylorPolynomialSpace a b k d :=
  Submodule.sum_mem _ fun α hα => by
    have h := generalizedCKPowerTerm_mem_generalizedTaylorPolynomialSpace ha hb hPD hPE hPT hc α
    rwa [mem_degreeFiber.1 hα] at h

section Analytic

variable (ha : 0 < a) (hb : 0 < b) {k : ℕ} {P : CliffordPolynomial (a + b)}
  (hPD : blockDirac (firstBlock a b) P = 0) (hPE : blockEuler (firstBlock a b) P = (k : ℝ) • P)
  (hPT : ∀ t ∈ secondBlock a b, polynomialPartialDerivative t P = 0)
  {c : (Fin (a + b) →₀ ℕ) → EuclideanCliffordAlgebra (a + b)}
  (hc : ∀ α, c α ≠ 0 → ∀ s ∈ firstBlock a b, α s = 0) {R : ℝ} (hR : 0 < R)
  (hsum : ∀ r : ℝ, 0 ≤ r → r < R → Summable fun α =>
    ‖euclideanCliffordCoordinateEquiv (a + b) (c α)‖ * r ^ α.degree)
include ha hb hPD hPE hPT hc hR hsum

/-- **`GCK(P A)` is monogenic on `B(0, R/C)` and its Taylor polynomials at `0` are the parts
`∑_{|α| + k = d} GCK(P y^α a_α)`** ([DSS92, II.5.1, Theorem 5.1.1, pp. 265–267]):
the parts are monogenic and homogeneous, and their series converges locally uniformly. -/
theorem generalizedCKPowerSeries_monogenic_and_taylorPolynomial :
    (CliffordContDiffOn 2 (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P c)
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹'
          ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b))) ∧
      Set.EqOn (smoothDirac (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P c)) 0
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹'
          ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b)))) ∧
      ∀ d, taylorPolynomial (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
          c) 0 d =
        generalizedCKPowerSeriesPart (firstBlock a b) (secondBlock a b) k P c d := by
  have hn : 2 ≤ a + b := by omega
  have hS1 : 1 ≤ (firstBlock a b).card := Finset.card_pos.2 (twoBlocks_nonempty ha hb 0)
  have hC := one_le_generalizedCKRadiusConst (n := a + b) (secondBlock a b)
  have hR' : 0 < R / generalizedCKRadiusConst (a + b) (secondBlock a b) := div_pos hR (by linarith)
  have hP : ∀ d, generalizedCKPowerSeriesPart (firstBlock a b) (secondBlock a b) k P c d ∈
      homogeneousMonogenicSubmodule (a + b) d := fun d => by
    obtain ⟨h1, h2, -⟩ := mem_generalizedTaylorPolynomialSpace.1
      (generalizedCKPowerSeriesPart_mem_generalizedTaylorPolynomialSpace ha hb hPD hPE hPT hc d)
    exact (mem_homogeneousMonogenicSubmodule _).2 ⟨h1, h2⟩
  have h := monogenic_and_taylor_of_tendstoLocallyUniformlyOn hn hP hR'
    (tendstoLocallyUniformlyOn_generalizedCKPowerSeriesPart hS1 k hPT c hR hsum)
  refine ⟨h.1, fun d => cliffordPolynomialRealize_injective (a + b) ?_⟩
  rw [cliffordPolynomialRealize_taylorPolynomial, h.2 d]

/-- **`GCK(P A)` lies in `T_k`**: its Taylor polynomials at `0` are kept by `Π(k)` and killed by
`Π(j)`, `j ≠ k`. -/
theorem blockProjection_taylorPolynomial_generalizedCKPowerSeries (j d : ℕ) :
    blockProjection (twoBlocks a b) 0 j
        (taylorPolynomial (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P c) 0 d) =
      if j = k then
        taylorPolynomial (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P c) 0 d
      else 0 := by
  rw [(generalizedCKPowerSeries_monogenic_and_taylorPolynomial ha hb hPD hPE hPT hc hR hsum).2 d]
  have h := blockProjection_twoBlocks_blockProjection ha hb j k
    (generalizedCKPowerSeriesPart (firstBlock a b) (secondBlock a b) k P c d)
  rwa [(mem_generalizedTaylorPolynomialSpace.1
    (generalizedCKPowerSeriesPart_mem_generalizedTaylorPolynomialSpace ha hb hPD hPE hPT hc
        d)).2.2] at h

/-- The generalized Taylor functions of `GCK(P A)` of order `j ≠ k` vanish. -/
theorem generalizedTaylorFunction_generalizedCKPowerSeries_of_ne {j : ℕ} (hj : j ≠ k) :
    generalizedTaylorFunction (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P c)
        j = 0 := by
  funext x
  simp [generalizedTaylorFunction,
    blockProjection_taylorPolynomial_generalizedCKPowerSeries ha hb hPD hPE hPT hc hR hsum j, hj,
    cliffordCoordinatesL2, cliffordCoordinates]

/-- **`F_k = F` on `B(0, R/C)`** for `F = GCK(P A)`, in coordinates: the generalized Taylor series
`F = ∑_j F_j` has the single term `F_k`. -/
theorem cliffordCoordinatesL2_generalizedTaylorFunction_generalizedCKPowerSeries
    {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b))) :
    cliffordCoordinatesL2
        (generalizedTaylorFunction (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
            c) k) v =
      cliffordCoordinatesL2 (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
          c) v := by
  obtain ⟨⟨hf, hD⟩, -⟩ := generalizedCKPowerSeries_monogenic_and_taylorPolynomial ha hb hPD hPE hPT
      hc hR hsum
  have hΩ : IsOpen ((euclideanSpaceEquiv (a + b)).symm ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin (a + b))) (R /
          generalizedCKRadiusConst (a + b) (secondBlock a b))) :=
    isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous
  have h := hasSum_generalizedTaylorFunction ha hb hΩ hf hD (fun w hw => by simpa using hw) hv
  refine (hasSum_single k fun j hj => ?_).unique h
  rw [generalizedTaylorFunction_generalizedCKPowerSeries_of_ne ha hb hPD hPE hPT hc hR hsum hj]
  simp [cliffordCoordinatesL2, cliffordCoordinates]

/-- **The generalized Taylor coefficient of `GCK(P A)` is `P A`** ([DSS92, II.5.1, Theorem 5.1.3
(ii), p. 268]): `T_k(F)(x, y) = P(x) A(y)` at the points `(x, y)` with `(0, y) ∈ B(0, R/C)`, in
coordinates. The part of `x`-degree `k` of `GCK(P y^α a_α)` is `P y^α a_α`, and the series
`∑_α y^α a_α` converges absolutely at `y`, summed here by degree. -/
theorem generalizedTaylorCoefficient_generalizedCKPowerSeries {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈
      ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b))) :
    generalizedTaylorCoefficient (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
        c) k z =
      𝔈 (cliffordPolynomialRealize (a + b) P z * cliffordPowerSeries c z) := by
  obtain ⟨⟨hf, hD⟩, htay⟩ :=
    generalizedCKPowerSeries_monogenic_and_taylorPolynomial ha hb hPD hPE hPT hc hR hsum
  have hΩ : IsOpen ((euclideanSpaceEquiv (a + b)).symm ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin (a + b))) (R /
          generalizedCKRadiusConst (a + b) (secondBlock a b))) :=
    isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous
  have hC := one_le_generalizedCKRadiusConst (n := a + b) (secondBlock a b)
  set w := blockScale (firstBlock a b) 0 z
  have hw : ‖w‖ < R :=
    calc ‖w‖ = ‖euclideanSpaceEquiv (a + b) ((euclideanSpaceEquiv (a + b)).symm w)‖ := by simp
      _ ≤ ‖(euclideanSpaceEquiv (a + b)).symm w‖ := norm_euclideanSpaceEquiv_le _
      _ < R / generalizedCKRadiusConst (a + b) (secondBlock a b) := mem_ball_zero_iff.1 hz
      _ ≤ R := div_le_self hR.le hC
  have heval : ∀ α, c α ≠ 0 → MvPolynomial.eval z (MvPolynomial.monomial α 1) =
      MvPolynomial.eval w (MvPolynomial.monomial α 1) := fun α hα => by
    simp only [MvPolynomial.eval_monomial, one_mul]
    refine Finsupp.prod_congr fun i hi => ?_
    have : i ∉ firstBlock a b := fun h => (Finsupp.mem_support_iff.1 hi) (hc α hα i h)
    simp [w, blockScale, this]
  have hbound : ∀ α, ‖MvPolynomial.eval z (MvPolynomial.monomial α 1) • 𝔈 (c α)‖ ≤
      ‖𝔈 (c α)‖ * ‖w‖ ^ α.degree := fun α => by
    by_cases h0 : c α = 0
    · simp [h0]
    rw [norm_smul, heval α h0, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using abs_eval_monomial_le
      (fun i => (Real.norm_eq_abs (w i)).symm.le.trans (norm_le_pi_norm w i)) α 1
  have hsA : Summable fun α => MvPolynomial.eval z (MvPolynomial.monomial α 1) • 𝔈 (c α) :=
    Summable.of_norm_bounded (hsum _ (norm_nonneg _) hw) hbound
  have h3 : HasSum (fun α => MvPolynomial.eval z (MvPolynomial.monomial α 1) •
      𝔈 (cliffordPolynomialRealize (a + b) P z * c α))
      (𝔈 (cliffordPolynomialRealize (a + b) P z * cliffordPowerSeries c z)) := by
    have h := hsA.hasSum.mapL (cliffordMulCoord (a + b) (𝔈 (cliffordPolynomialRealize (a + b) P z)))
    convert h using 1
    · funext α
      simp only [map_smul, cliffordMulCoord_apply]
    · rw [cliffordPowerSeries, ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply]
  have h4 : Tendsto (fun N => ∑ α ∈ (Finset.range N).biUnion (degreeFiber (a + b) k),
      MvPolynomial.eval z (MvPolynomial.monomial α 1) •
        𝔈 (cliffordPolynomialRealize (a + b) P z * c α)) atTop
      (𝓝 (𝔈 (cliffordPolynomialRealize (a + b) P z * cliffordPowerSeries c z))) :=
    h3.comp (tendsto_biUnion_degreeFiber k)
  have hterm : ∀ d, cliffordCoordinates (cliffordPolynomialRealize (a + b)
      (blockComponent (firstBlock a b) k (blockProjection (twoBlocks a b) 0 k (taylorPolynomial
        (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P c) 0 d)))) z =
      ∑ α ∈ degreeFiber (a + b) k d, MvPolynomial.eval z (MvPolynomial.monomial α 1) •
        𝔈 (cliffordPolynomialRealize (a + b) P z * c α) := fun d => by
    rw [blockProjection_taylorPolynomial_generalizedCKPowerSeries ha hb hPD hPE hPT hc hR hsum k d]
    simp only [↓reduceIte]
    rw [htay d, generalizedCKPowerSeriesPart, map_sum, map_sum]
    simp only [blockComponent_generalizedCKPowerTerm hPE hc, cliffordCoordinates_apply,
        Finset.sum_apply,
      map_sum, cliffordPolynomialRealize_polyScalarMul, cliffordPolynomialRealize_polynomialRightMul,
      map_smul]
  funext s
  refine tendsto_nhds_unique (tendsto_sum_blockComponent_generalizedTaylorCoefficient ha hb hΩ hf
    hD (fun w hw => by simpa using hw) k hz s) ?_
  refine ((continuous_apply s).continuousAt.tendsto.comp h4).congr fun N => ?_
  simp only [Function.comp_apply, hterm, ← sum_range_sum_degreeFiber, Finset.sum_apply]

/-- The generalized Taylor coefficients of `GCK(P A)` of order `j ≠ k` vanish. -/
theorem generalizedTaylorCoefficient_generalizedCKPowerSeries_of_ne {j : ℕ} (hj : j ≠ k)
    (z : EuclideanPoint (a + b)) :
    generalizedTaylorCoefficient (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
        c) j z =
      0 :=
  generalizedTaylorCoefficient_eq_zero_of_generalizedTaylorFunction_eq_zero
    (generalizedTaylorFunction_generalizedCKPowerSeries_of_ne ha hb hPD hPE hPT hc hR hsum hj) z

/-- **Uniqueness** ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268; II.5.2, Theorem 5.2.2 (ii),
p. 269]): a function `f` monogenic near `B(0, R/C)` with `T_k(f) = P A` and `T_j(f) = 0`, `j ≠ k`,
at the points `(x, y)` with `(0, y) ∈ B(0, R/C)`, is `GCK(P A)` on `B(0, R/C)`, in coordinates. -/
theorem eq_generalizedCKPowerSeries_of_generalizedTaylorCoefficient
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω)
    (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b)))
        (R / generalizedCKRadiusConst (a + b) (secondBlock a b))
      ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (hTk : ∀ z : EuclideanPoint (a + b),
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈
        ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b)) →
      generalizedTaylorCoefficient f k z =
        𝔈 (cliffordPolynomialRealize (a + b) P z * cliffordPowerSeries c z))
    (hTj : ∀ j ≠ k, ∀ z : EuclideanPoint (a + b),
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈
        ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b)) →
      generalizedTaylorCoefficient f j z = 0)
    {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b))) :
    cliffordCoordinatesL2 f v =
      cliffordCoordinatesL2 (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
          c) v := by
  obtain ⟨⟨hF, hDF⟩, -⟩ :=
    generalizedCKPowerSeries_monogenic_and_taylorPolynomial ha hb hPD hPE hPT hc hR hsum
  set U := (euclideanSpaceEquiv (a + b)).symm ⁻¹'
    ball (0 : EuclideanSpace ℝ (Fin (a + b))) (R /
        generalizedCKRadiusConst (a + b) (secondBlock a b))
  have hU : IsOpen U := isOpen_ball.preimage (euclideanSpaceEquiv (a + b)).symm.continuous
  have hfU : CliffordContDiffOn 2 f (Ω ∩ U) :=
    (show ContDiffOn ℝ 2 (cliffordCoordinates f) Ω from hf).mono Set.inter_subset_left
  have hFU : CliffordContDiffOn 2 (generalizedCKPowerSeries (firstBlock a b)
      (secondBlock a b) k P c)
      (Ω ∩ U) :=
    (show ContDiffOn ℝ 2 (cliffordCoordinates _) U from hF).mono Set.inter_subset_right
  refine eq_of_generalizedTaylorCoefficient_eq ha hb (hΩ.inter hU) hfU
    (hD.mono Set.inter_subset_left) hFU (hDF.mono Set.inter_subset_right)
    (fun w hw => ⟨hB hw, by simpa [U] using hw⟩) (fun j z hz => ?_) hv
  by_cases hj : j = k
  · subst hj
    rw [hTk z hz, generalizedTaylorCoefficient_generalizedCKPowerSeries ha hb hPD hPE hPT hc hR
        hsum hz]
  · rw [hTj j hj z hz, generalizedTaylorCoefficient_generalizedCKPowerSeries_of_ne ha hb hPD hPE
      hPT hc hR
      hsum hj]

end Analytic

end TwoBlocks

end CliffordAnalysis
