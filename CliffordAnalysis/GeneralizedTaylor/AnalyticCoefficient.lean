/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.PowerSeries
public import CliffordAnalysis.GeneralizedTaylor.BasisSplit

/-!
# The generalized CK extension of an analytic coefficient

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, `P ∈ M⁺ₓ(k)` free of `y` and `A` real analytic at
`0` on the axis `ℝ^b`, with power series `p` on `B(0, r)` and `b R ≤ r`: the generalized CK
extension `F = GCK(P A)` is monogenic on `B(0, R/C)`, lies in `T_k`, `F_j = δ_{jk} F`, and
`T_k(F)(x, y) = P(x) A(y)` for `(0, y) ∈ B(0, R/C)`; and it is the only such function — the
existence and uniqueness of [DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268] for an analytic
coefficient `P A`, on a ball about the origin. The power series of `A` is put in multi-index form,
`A(y) = ∑_γ y^γ a_γ` with `∑_γ ‖a_γ‖ ρ^{|γ|} < ∞` for `ρ < R`, and fed to
`GeneralizedTaylor/PowerSeries.lean`.

* `wordCoeff`, `multiIndexCoeff` — `a_γ = ∑_{x^w = y^γ} p_{|γ|}(e_{w 1}, …, e_{w |γ|})`, the sum
  over the words `w` with monomial `y^γ`.
* `apply_eq_sum_word`, `sum_degreeFiber_wordCoeff` — `p_d(y, …, y) = ∑_w y_{w 1} ⋯ y_{w d} p_d(e_w)
  = ∑_{|γ| = d} y^γ a_γ`.
* `sum_degreeFiber_norm_wordCoeff_le`, `summable_norm_multiIndexCoeff_mul_pow` —
  `∑_{|γ| = d} ‖a_γ‖ ≤ m^d ‖p_d‖`, so `∑_γ ‖a_γ‖ ρ^{|γ|} < ∞` for `m ρ` below the radius of `p`.
* `hasSum_multiIndexCoeff` — **`g(y) = ∑_γ y^γ a_γ`**, absolutely, for `m ‖y‖ < r`.
* `axisIndex`, `axisCoeff`, `axisCoeff_support`, `summable_axisCoeff_iff`,
  `cliffordPowerSeries_axisCoeff` — the multi-indices of the axis as multi-indices of `ℝ^{a+b}`.
* `analyticAxisCoeff`, `exists_hasFPowerSeriesOnBall_ofReal_mul_le`, `summable_analyticAxisCoeff` —
  the coefficients of an analytic `A`, absolutely summable on `B(0, R)`.
* `generalizedCKPowerSeries_analyticAxisCoeff_monogenic_and_taylorPolynomial`,
  `generalizedTaylorFunction_generalizedCKPowerSeries_analyticAxisCoeff_of_ne`,
  `cliffordCoordinatesL2_generalizedTaylorFunction_generalizedCKPowerSeries_analyticAxisCoeff` —
  **`GCK(P A)` is monogenic on `B(0, R/C)` and lies in `T_k`**, `F_j = δ_{jk} F`.
* `generalizedTaylorCoefficient_generalizedCKPowerSeries_analyticAxisCoeff` —
  **`T_k(GCK(P A))(x, y) = P(x) A(y)`** for `(0, y) ∈ B(0, R/C)`.
* `eq_generalizedCKPowerSeries_analyticAxisCoeff_of_generalizedTaylorCoefficient` — **uniqueness**:
  a function monogenic near `B(0, R/C)` with `T_k(f) = P A` and `T_j(f) = 0`, `j ≠ k`, is `GCK(P A)`
  there.

## Deviations from the source

The coefficient is one product `P(x) A(y)` with `A` analytic at `0`, rather than an
`M⁺(p, k; C)`-valued analytic function on a domain `Ω`; the source's general `A` is a finite sum
of such products along a basis (for the generalized Taylor coefficients of a monogenic function
this sum is `GeneralizedTaylor/BasisExtension.lean`). The ball `B(0, R/C)` is about the origin,
`b R ≤ r` and `C = generalizedCKRadiusConst`: the multi-index series of `A` is only shown to
converge absolutely for `b ‖y‖ < r` (sup norm), not on the whole ball of convergence of `p`. The
coefficient `A` is given in coordinates, with values `𝔈⁻¹(A(y))` in `Cl_{0,a+b}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Finset
open scoped ENNReal NNReal

open ClassicalAnalysis

namespace CliffordAnalysis

section MultiIndex

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coefficient of `y^γ` among the words of length `d`:
`∑_{w : Fin d → Fin m, x^w = y^γ} p_d(e_{w 1}, …, e_{w d})`. -/
def wordCoeff (p : FormalMultilinearSeries ℝ (Fin m → ℝ) E) (d : ℕ) (γ : Fin m →₀ ℕ) : E :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin d → Fin m => wordExponent w Finset.univ = γ),
    p d fun j => Pi.single (w j) 1

/-- **The multi-index coefficients of a power series**: `a_γ = ∑_{x^w = y^γ} p_{|γ|}(e_w)`. -/
def multiIndexCoeff (p : FormalMultilinearSeries ℝ (Fin m → ℝ) E) (γ : Fin m →₀ ℕ) : E :=
  wordCoeff p γ.degree γ

/-- `p_d(y, …, y) = ∑_w y_{w 1} ⋯ y_{w d} p_d(e_{w 1}, …, e_{w d})`. -/
theorem apply_eq_sum_word (p : FormalMultilinearSeries ℝ (Fin m → ℝ) E) (d : ℕ)
    (y : Fin m → ℝ) :
    p d (fun _ => y) = ∑ w : Fin d → Fin m, (∏ j, y (w j)) • p d fun j => Pi.single (w j) 1 := by
  have hy : y = ∑ l, y l • (Pi.single l 1 : Fin m → ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [hy]
  rw [ContinuousMultilinearMap.map_sum]
  exact Finset.sum_congr rfl fun w _ => ContinuousMultilinearMap.map_smul_univ _ _ _

/-- A word of length `d` has a monomial of degree `d`. -/
theorem wordExponent_mem_degreeFiber {d : ℕ} (w : Fin d → Fin m) :
    wordExponent w Finset.univ ∈ degreeFiber m 0 d := by
  rw [mem_degreeFiber, degree_wordExponent, Finset.card_univ, Fintype.card_fin, add_zero]

/-- **The terms of degree `d`**: `∑_{|γ| = d} y^γ a_γ = p_d(y, …, y)`. -/
theorem sum_degreeFiber_wordCoeff (p : FormalMultilinearSeries ℝ (Fin m → ℝ) E) (d : ℕ)
    (y : Fin m → ℝ) :
    ∑ γ ∈ degreeFiber m 0 d, MvPolynomial.eval y (MvPolynomial.monomial γ 1) • wordCoeff p d γ =
      p d (fun _ => y) := by
  rw [apply_eq_sum_word]
  simp only [wordCoeff, Finset.smul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := degreeFiber m 0 d)
    (g := fun w : Fin d → Fin m => wordExponent w Finset.univ)
    fun w _ => wordExponent_mem_degreeFiber w]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun w hw => ?_
  rw [(Finset.mem_filter.1 hw).2.symm, eval_monomial_wordExponent]

/-- `∑_{|γ| = d} ‖a_γ‖ ≤ m^d ‖p_d‖`. -/
theorem sum_degreeFiber_norm_wordCoeff_le (p : FormalMultilinearSeries ℝ (Fin m → ℝ) E)
    (d : ℕ) : ∑ γ ∈ degreeFiber m 0 d, ‖wordCoeff p d γ‖ ≤ (m : ℝ) ^ d * ‖p d‖ := by
  calc ∑ γ ∈ degreeFiber m 0 d, ‖wordCoeff p d γ‖
      ≤ ∑ γ ∈ degreeFiber m 0 d, ∑ w ∈ Finset.univ.filter
          (fun w : Fin d → Fin m => wordExponent w Finset.univ = γ),
          ‖p d fun j => Pi.single (w j) (1 : ℝ)‖ :=
        Finset.sum_le_sum fun γ _ => norm_sum_le _ _
    _ = ∑ w : Fin d → Fin m, ‖p d fun j => Pi.single (w j) (1 : ℝ)‖ :=
        Finset.sum_fiberwise_of_maps_to (fun w _ => wordExponent_mem_degreeFiber w) _
    _ ≤ ∑ _w : Fin d → Fin m, ‖p d‖ := Finset.sum_le_sum fun w _ => by
        refine ((p d).le_opNorm _).trans (le_of_eq ?_)
        simp [Pi.norm_single]
    _ = (m : ℝ) ^ d * ‖p d‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
        simp only [Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The multi-index coefficients converge absolutely**: `∑_γ ‖a_γ‖ ρ^{|γ|} < ∞` when
`m ρ` is below the radius of `p`. -/
theorem summable_norm_multiIndexCoeff_mul_pow (p : FormalMultilinearSeries ℝ (Fin m → ℝ) E)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hr : ENNReal.ofReal (m * ρ) < p.radius) :
    Summable fun γ => ‖multiIndexCoeff p γ‖ * ρ ^ γ.degree := by
  have hs := p.summable_norm_mul_pow (r := (m * ρ).toNNReal) (by rwa [← ENNReal.ofReal])
  refine summable_of_sum_le (c := ∑' d, ‖p d‖ * ((m * ρ).toNNReal : ℝ) ^ d)
    (fun γ => by positivity) fun s => ?_
  set N := s.sup Finsupp.degree + 1
  have hsub : s ⊆ (Finset.range N).biUnion (degreeFiber m 0) := fun γ hγ =>
    mem_biUnion_degreeFiber.2 (Nat.lt_succ_of_le (Finset.le_sup (f := Finsupp.degree) hγ))
  calc ∑ γ ∈ s, ‖multiIndexCoeff p γ‖ * ρ ^ γ.degree
      ≤ ∑ γ ∈ (Finset.range N).biUnion (degreeFiber m 0),
          ‖multiIndexCoeff p γ‖ * ρ ^ γ.degree :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun γ _ _ => by positivity
    _ = ∑ d ∈ Finset.range N, ∑ γ ∈ degreeFiber m 0 d, ‖wordCoeff p d γ‖ * ρ ^ d := by
        rw [← sum_range_sum_degreeFiber]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun γ hγ => ?_
        have h := mem_degreeFiber.1 hγ
        rw [add_zero] at h
        rw [multiIndexCoeff, h]
    _ ≤ ∑ d ∈ Finset.range N, ‖p d‖ * ((m * ρ).toNNReal : ℝ) ^ d := by
        refine Finset.sum_le_sum fun d _ => ?_
        rw [← Finset.sum_mul, Real.coe_toNNReal _ (by positivity), mul_pow]
        calc (∑ γ ∈ degreeFiber m 0 d, ‖wordCoeff p d γ‖) * ρ ^ d
            ≤ ((m : ℝ) ^ d * ‖p d‖) * ρ ^ d :=
              mul_le_mul_of_nonneg_right (sum_degreeFiber_norm_wordCoeff_le p d) (by positivity)
          _ = _ := by ring
    _ ≤ _ := hs.sum_le_tsum _ fun d _ => by positivity

/-- **A power series in multi-index form** ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268], the
analytic coefficient): if `g` has the power series `p` on `B(0, r)`, then
`g(y) = ∑_γ y^γ a_γ`, absolutely, for `m ‖y‖ < r`, `m ≥ 1`. -/
theorem hasSum_multiIndexCoeff [CompleteSpace E] {g : (Fin m → ℝ) → E}
    {p : FormalMultilinearSeries ℝ (Fin m → ℝ) E}
    {r : ℝ≥0∞} (hg : HasFPowerSeriesOnBall g p 0 r) (hm : 0 < m) {y : Fin m → ℝ}
    (hy : ENNReal.ofReal (m * ‖y‖) < r) :
    HasSum (fun γ => MvPolynomial.eval y (MvPolynomial.monomial γ 1) • multiIndexCoeff p γ)
      (g y) := by
  have hs := summable_norm_multiIndexCoeff_mul_pow p (norm_nonneg y) (hy.trans_le hg.r_le)
  have hbound : ∀ γ, ‖MvPolynomial.eval y (MvPolynomial.monomial γ 1) • multiIndexCoeff p γ‖ ≤
      ‖multiIndexCoeff p γ‖ * ‖y‖ ^ γ.degree := fun γ => by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa using abs_eval_monomial_le
      (fun i => (Real.norm_eq_abs (y i)).symm.le.trans (norm_le_pi_norm y i)) γ 1
  have h1 := (Summable.of_norm_bounded hs hbound).hasSum
  have h2 := h1.comp (tendsto_biUnion_degreeFiber (n := m) 0)
  have hyr : y ∈ Metric.eball (0 : Fin m → ℝ) r := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hy
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith [norm_nonneg y]
  have h3 := (hg.hasSum hyr).tendsto_sum_nat
  rw [zero_add] at h3
  convert h1 using 1
  refine tendsto_nhds_unique h3 (h2.congr fun N => ?_)
  rw [Function.comp_apply, ← sum_range_sum_degreeFiber]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← sum_degreeFiber_wordCoeff]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have h := mem_degreeFiber.1 hγ
  rw [add_zero] at h
  rw [multiIndexCoeff, h]

end MultiIndex

section Axis

variable {a b : ℕ}

/-- A multi-index `γ` of `y ∈ ℝ^b` as a multi-index of `ℝ^{a+b}`. -/
def axisIndex (a : ℕ) {b : ℕ} (γ : Fin b →₀ ℕ) : Fin (a + b) →₀ ℕ :=
  γ.mapDomain (Fin.natAdd a)

/-- Distinct multi-indices of the axis stay distinct. -/
theorem axisIndex_injective : Function.Injective (axisIndex a (b := b)) :=
  Finsupp.mapDomain_injective (Fin.natAdd_injective b a)

/-- `|(0, γ)| = |γ|`. -/
@[simp]
theorem degree_axisIndex (γ : Fin b →₀ ℕ) : (axisIndex a γ).degree = γ.degree :=
  Finsupp.degree_mapDomain _ _

/-- `z^{γ}` for the multi-index of the axis is `y^γ`, `y = (z_{a+1}, …, z_{a+b})`. -/
theorem eval_monomial_axisIndex (γ : Fin b →₀ ℕ) (z : EuclideanPoint (a + b)) :
    MvPolynomial.eval z (MvPolynomial.monomial (axisIndex a γ) (1 : ℝ)) =
      MvPolynomial.eval (fun j => z (Fin.natAdd a j)) (MvPolynomial.monomial γ 1) := by
  rw [axisIndex, ← MvPolynomial.rename_monomial, MvPolynomial.eval_rename]
  rfl

/-- The coefficients `c_α`, `α` a multi-index of `ℝ^{a+b}`, of a family `A_γ` indexed by the
multi-indices of the axis: `c_{(0, γ)} = A_γ`, and `0` off the axis. -/
def axisCoeff {X : Type*} [Zero X] (a : ℕ) {b : ℕ} (A : (Fin b →₀ ℕ) → X) :
    (Fin (a + b) →₀ ℕ) → X := fun α => by
  classical
  exact if h : ∃ γ, axisIndex a γ = α then A h.choose else 0

/-- `c_{(0, γ)} = A_γ`. -/
theorem axisCoeff_axisIndex {X : Type*} [Zero X] (A : (Fin b →₀ ℕ) → X) (γ : Fin b →₀ ℕ) :
    axisCoeff a A (axisIndex a γ) = A γ := by
  have h : ∃ γ', axisIndex a γ' = axisIndex a γ := ⟨γ, rfl⟩
  simp only [axisCoeff, h, ↓reduceDIte]
  rw [axisIndex_injective h.choose_spec]

/-- `c_α = 0` off the axis. -/
theorem axisCoeff_of_notMem_range {X : Type*} [Zero X] (A : (Fin b →₀ ℕ) → X)
    {α : Fin (a + b) →₀ ℕ} (hα : α ∉ Set.range (axisIndex a)) : axisCoeff a A α = 0 := by
  have h : ¬∃ γ, axisIndex a γ = α := fun ⟨γ, hγ⟩ => hα ⟨γ, hγ⟩
  simp only [axisCoeff, h, ↓reduceDIte]

/-- The coefficients off the axis vanish: `c_α ≠ 0` forces `α` to vanish on the block `x`. -/
theorem axisCoeff_support {X : Type*} [Zero X] (A : (Fin b →₀ ℕ) → X)
    {α : Fin (a + b) →₀ ℕ} (hα : axisCoeff a A α ≠ 0) : ∀ s ∈ firstBlock a b, α s = 0 := by
  intro s hs
  by_cases hr : α ∈ Set.range (axisIndex a)
  · obtain ⟨γ, rfl⟩ := hr
    refine Finsupp.mapDomain_of_notMem_range _ _ fun ⟨j, hj⟩ => ?_
    have h2 := natAdd_mem_secondBlock (a := a) j
    rw [hj] at h2
    exact (mem_secondBlock_iff_not_mem_firstBlock.1 h2) hs
  · exact absurd (axisCoeff_of_notMem_range A hr) hα

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- `∑_α ‖c_α‖ ρ^{|α|} < ∞` iff `∑_γ ‖A_γ‖ ρ^{|γ|} < ∞`. -/
theorem summable_axisCoeff_iff (A : (Fin b →₀ ℕ) → EuclideanCliffordAlgebra (a + b)) (ρ : ℝ) :
    Summable (fun α => ‖𝔈 (axisCoeff a A α)‖ * ρ ^ α.degree) ↔
      Summable fun γ => ‖𝔈 (A γ)‖ * ρ ^ γ.degree := by
  rw [← axisIndex_injective.summable_iff fun α hα => by
    rw [axisCoeff_of_notMem_range A hα, map_zero, norm_zero, zero_mul]]
  simp only [Function.comp_def, axisCoeff_axisIndex, degree_axisIndex]

/-- The power series of the axis coefficients is the power series of the `A_γ` in `y`. -/
theorem cliffordPowerSeries_axisCoeff (A : (Fin b →₀ ℕ) → EuclideanCliffordAlgebra (a + b))
    (z : EuclideanPoint (a + b)) :
    cliffordPowerSeries (axisCoeff a A) z = (𝔈).symm (∑' γ,
      MvPolynomial.eval (fun j => z (Fin.natAdd a j)) (MvPolynomial.monomial γ 1) • 𝔈 (A γ)) := by
  rw [cliffordPowerSeries, ← axisIndex_injective.tsum_eq fun α hα => by
    by_contra hr
    exact hα (by simp only [axisCoeff_of_notMem_range A hr, map_zero, smul_zero])]
  simp only [axisCoeff_axisIndex, eval_monomial_axisIndex]

/-- `‖y‖ ≤ ‖(x, y)‖`, sup norms. -/
theorem norm_le_norm_append (x : EuclideanPoint a) (y : EuclideanPoint b) :
    ‖y‖ ≤ ‖(Fin.append x y : EuclideanPoint (a + b))‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => by
    simpa [Fin.append_right] using norm_le_pi_norm (Fin.append x y : EuclideanPoint (a + b))
      (Fin.natAdd a j)

end Axis

section Analytic

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- **The axis coefficients of an analytic coefficient**: the multi-index coefficients of the power
series `p` of `A` on the axis `ℝ^b`, as Clifford numbers indexed by the multi-indices of
`ℝ^{a+b}`. -/
def analyticAxisCoeff (a : ℕ) {b : ℕ}
    (p : FormalMultilinearSeries ℝ (EuclideanPoint b) (EuclideanCliffordCoordinates (a + b))) :
    (Fin (a + b) →₀ ℕ) → EuclideanCliffordAlgebra (a + b) :=
  axisCoeff a fun γ => (euclideanCliffordCoordinateEquiv (a + b)).symm (multiIndexCoeff p γ)

/-- A function analytic at `0` on `ℝ^b` has a power series on a ball `B(0, r)` with
`b R ≤ r` for some `R > 0`. -/
theorem exists_hasFPowerSeriesOnBall_ofReal_mul_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : EuclideanPoint b → E} (hA : AnalyticAt ℝ A 0) (hb : 0 < b) :
    ∃ (p : FormalMultilinearSeries ℝ (EuclideanPoint b) E) (r : ℝ≥0∞) (R : ℝ),
      HasFPowerSeriesOnBall A p 0 r ∧ 0 < R ∧ ENNReal.ofReal (b * R) ≤ r := by
  obtain ⟨p, r, hr⟩ := hA
  obtain ⟨r', hr'0, hr'r⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hr.r_pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hr' : (0 : ℝ) < r' := by exact_mod_cast ENNReal.coe_pos.1 hr'0
  refine ⟨p, r, r' / b, hr, div_pos hr' hb', ?_⟩
  rw [mul_div_cancel₀ _ hb'.ne', ENNReal.ofReal_coe_nnreal]
  exact hr'r.le

variable (ha : 0 < a) (hb : 0 < b) {k : ℕ} {P : CliffordPolynomial (a + b)}
  (hPD : blockDirac (firstBlock a b) P = 0) (hPE : blockEuler (firstBlock a b) P = (k : ℝ) • P)
  (hPT : ∀ t ∈ secondBlock a b, polynomialPartialDerivative t P = 0)
  {A : EuclideanPoint b → EuclideanCliffordCoordinates (a + b)}
  {p : FormalMultilinearSeries ℝ (EuclideanPoint b) (EuclideanCliffordCoordinates (a + b))}
  {r : ℝ≥0∞} (hA : HasFPowerSeriesOnBall A p 0 r) {R : ℝ} (hR : 0 < R)
  (hRr : ENNReal.ofReal (b * R) ≤ r)

include hb hA hR hRr in
/-- The axis coefficients satisfy `∑_α ‖c_α‖ ρ^{|α|} < ∞` for `0 ≤ ρ < R`, `b R ≤ r`. -/
theorem summable_analyticAxisCoeff {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    Summable fun α => ‖euclideanCliffordCoordinateEquiv (a + b) (analyticAxisCoeff a p α)‖ *
      ρ ^ α.degree := by
  rw [analyticAxisCoeff, summable_axisCoeff_iff]
  simp only [LinearEquiv.apply_symm_apply]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine summable_norm_multiIndexCoeff_mul_pow p hρ (lt_of_lt_of_le ?_ (hRr.trans hA.r_le))
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (mul_lt_mul_of_pos_left hρR hb')

include ha hb hPD hPE hPT hA hR hRr

/-- **The generalized CK extension of `P A`, `A` analytic, is monogenic on `B(0, R/C)`, with
Taylor polynomials the parts `∑_{|α| + k = d} GCK(P y^α a_α)`** ([DSS92, II.5.1, Theorem 5.1.1,
pp. 265–267]). -/
theorem generalizedCKPowerSeries_analyticAxisCoeff_monogenic_and_taylorPolynomial :
    (CliffordContDiffOn 2
        (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P (analyticAxisCoeff a p))
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹'
          ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b))) ∧
      Set.EqOn (smoothDirac
          (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
              (analyticAxisCoeff a p))) 0
        ((euclideanSpaceEquiv (a + b)).symm ⁻¹'
          ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b)))) ∧
      ∀ d, taylorPolynomial
          (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
              (analyticAxisCoeff a p)) 0 d =
        generalizedCKPowerSeriesPart (firstBlock a b) (secondBlock a b) k P
            (analyticAxisCoeff a p) d :=
  generalizedCKPowerSeries_monogenic_and_taylorPolynomial ha hb hPD hPE hPT
      (fun _ => axisCoeff_support _)
    hR fun _ hρ hρR => summable_analyticAxisCoeff hb hA hR hRr hρ hρR

/-- **`GCK(P A)` lies in `T_k`**: its generalized Taylor functions of order `j ≠ k` vanish. -/
theorem generalizedTaylorFunction_generalizedCKPowerSeries_analyticAxisCoeff_of_ne {j : ℕ}
    (hj : j ≠ k) :
    generalizedTaylorFunction
      (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P (analyticAxisCoeff a p))
          j = 0 :=
  generalizedTaylorFunction_generalizedCKPowerSeries_of_ne ha hb hPD hPE hPT
      (fun _ => axisCoeff_support _)
    hR (fun _ hρ hρR => summable_analyticAxisCoeff hb hA hR hRr hρ hρR) hj

/-- **`F_k = F` on `B(0, R/C)`** for `F = GCK(P A)`, in coordinates. -/
theorem cliffordCoordinatesL2_generalizedTaylorFunction_generalizedCKPowerSeries_analyticAxisCoeff
    {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b))) :
    cliffordCoordinatesL2 (generalizedTaylorFunction
        (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
            (analyticAxisCoeff a p)) k) v =
      cliffordCoordinatesL2
        (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
            (analyticAxisCoeff a p)) v :=
  cliffordCoordinatesL2_generalizedTaylorFunction_generalizedCKPowerSeries ha hb hPD hPE hPT
    (fun _ => axisCoeff_support _) hR
    (fun _ hρ hρR => summable_analyticAxisCoeff hb hA hR hRr hρ hρR)
    hv

/-- **Theorem 5.1.3 (ii), existence, for an analytic coefficient** ([DSS92, II.5.1, Theorem 5.1.3
(ii), p. 268]): `T_k(GCK(P A))(x, y) = P(x) A(y)` for `(0, y) ∈ B(0, R/C)`, in coordinates. -/
theorem generalizedTaylorCoefficient_generalizedCKPowerSeries_analyticAxisCoeff
    (x : EuclideanPoint a)
    {y : EuclideanPoint b} (hy : (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈
      ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b))) :
    generalizedTaylorCoefficient
        (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P (analyticAxisCoeff a p)) k
        (Fin.append x y) =
      𝔈 (cliffordPolynomialRealize (a + b) P (Fin.append x y) * (𝔈).symm (A y)) := by
  have hz : (euclideanSpaceEquiv (a + b)).symm
      (blockScale (firstBlock a b) 0 (Fin.append x y)) ∈
        ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b)) := by
    rwa [blockScale_firstBlock_append, zero_smul]
  rw [generalizedTaylorCoefficient_generalizedCKPowerSeries (c := analyticAxisCoeff a p) ha hb
      hPD hPE hPT
    (fun _ => axisCoeff_support _) hR
    (fun _ hρ hρR => summable_analyticAxisCoeff hb hA hR hRr hρ hρR) hz, analyticAxisCoeff,
    cliffordPowerSeries_axisCoeff]
  have hyx : (fun j => (Fin.append x y : EuclideanPoint (a + b)) (Fin.natAdd a j)) = y := by
    funext j; simp [Fin.append_right]
  simp only [hyx, LinearEquiv.apply_symm_apply]
  have hC := one_le_generalizedCKRadiusConst (n := a + b) (secondBlock a b)
  have hyR : ‖y‖ < R :=
    calc ‖y‖ ≤ ‖(Fin.append 0 y : EuclideanPoint (a + b))‖ := norm_le_norm_append 0 y
      _ = ‖euclideanSpaceEquiv (a + b) ((euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y))‖ := by
          simp
      _ ≤ ‖(euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y)‖ := norm_euclideanSpaceEquiv_le _
      _ < R / generalizedCKRadiusConst (a + b) (secondBlock a b) := mem_ball_zero_iff.1 hy
      _ ≤ R := div_le_self hR.le hC
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hyr : ENNReal.ofReal (b * ‖y‖) < r := lt_of_lt_of_le
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (mul_lt_mul_of_pos_left hyR hb')) hRr
  rw [(hasSum_multiIndexCoeff hA hb hyr).tsum_eq]

/-- **Uniqueness** ([DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268]): a function `f` monogenic near
`B(0, R/C)` with `T_k(f)(x, y) = P(x) A(y)` and `T_j(f) = 0`, `j ≠ k`, for `(0, y) ∈ B(0, R/C)`,
is `GCK(P A)` on `B(0, R/C)`, in coordinates. -/
theorem eq_generalizedCKPowerSeries_analyticAxisCoeff_of_generalizedTaylorCoefficient
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω)
    (hB : ball (0 : EuclideanSpace ℝ (Fin (a + b)))
        (R / generalizedCKRadiusConst (a + b) (secondBlock a b))
      ⊆ euclideanSpaceEquiv (a + b) ⁻¹' Ω)
    (hTk : ∀ (x : EuclideanPoint a) (y : EuclideanPoint b),
      (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈
        ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b)) →
      generalizedTaylorCoefficient f k (Fin.append x y) =
        𝔈 (cliffordPolynomialRealize (a + b) P (Fin.append x y) * (𝔈).symm (A y)))
    (hTj : ∀ j ≠ k, ∀ (x : EuclideanPoint a) (y : EuclideanPoint b),
      (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y) ∈
        ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b)) →
      generalizedTaylorCoefficient f j (Fin.append x y) = 0)
    {v : EuclideanSpace ℝ (Fin (a + b))}
    (hv : v ∈ ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b))) :
    cliffordCoordinatesL2 f v = cliffordCoordinatesL2
      (generalizedCKPowerSeries (firstBlock a b) (secondBlock a b) k P
          (analyticAxisCoeff a p)) v := by
  have hsplit : ∀ z : EuclideanPoint (a + b), Fin.append (fun i => z (Fin.castAdd b i))
      (fun j => z (Fin.natAdd a j)) = z := fun z => Fin.append_castAdd_natAdd
  have hax : ∀ z : EuclideanPoint (a + b),
      (euclideanSpaceEquiv (a + b)).symm (blockScale (firstBlock a b) 0 z) ∈
        ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b)) →
      (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 fun j => z (Fin.natAdd a j)) ∈
        ball 0 (R / generalizedCKRadiusConst (a + b) (secondBlock a b)) := fun z hz => by
    rwa [← hsplit z, blockScale_firstBlock_append, zero_smul] at hz
  refine eq_generalizedCKPowerSeries_of_generalizedTaylorCoefficient (c := analyticAxisCoeff a p)
      ha hb hPD
    hPE hPT
    (fun _ => axisCoeff_support _) hR
    (fun _ hρ hρR => summable_analyticAxisCoeff hb hA hR hRr hρ hρR)
    hΩ hf hD hB (fun z hz => ?_) (fun j hj z hz => ?_) hv
  · have h1 := hTk (fun i => z (Fin.castAdd b i)) _ (hax z hz)
    have h2 := generalizedTaylorCoefficient_generalizedCKPowerSeries_analyticAxisCoeff ha hb hPD
        hPE hPT hA
      hR hRr (fun i => z (Fin.castAdd b i)) (hax z hz)
    rw [hsplit z] at h1 h2
    rw [h1, ← h2]
    exact generalizedTaylorCoefficient_generalizedCKPowerSeries (c := analyticAxisCoeff a p) ha
        hb hPD hPE
      hPT (fun _ => axisCoeff_support _) hR
      (fun _ hρ hρR => summable_analyticAxisCoeff hb hA hR hRr hρ hρR) hz
  · have h1 := hTj j hj (fun i => z (Fin.castAdd b i)) _ (hax z hz)
    rwa [hsplit z] at h1

end Analytic

end CliffordAnalysis
