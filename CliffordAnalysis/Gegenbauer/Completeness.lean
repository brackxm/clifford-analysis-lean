/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Gegenbauer.Orthogonality
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.RingTheory.Polynomial.ShiftedLegendre

/-!
# Completeness of the Gegenbauer polynomials, and the Legendre polynomials

`Gegenbauer/Orthogonality.lean` proves that the Gegenbauer polynomials `C_k^μ` are
orthogonal on `[−1, 1]` for the weight `(1 − t²)^{μ − 1/2}`, `μ > −1/2`, with norms `h_k`.
This file proves that they are complete, and identifies `C_k^{1/2}` with the Legendre
polynomials of mathlib.

## Main results

* `span_gegenbauerPolynomial_eq_top` — for `(μ)_k ≠ 0` for all `k` (e.g. `μ > −1/2`, `μ ≠ 0`),
  the `C_k^μ` span `ℝ[X]`: `C_k^μ` has degree exactly `k`.
* `span_gegenbauerLp_closure_eq_top` — **completeness** [DLMF, §18.2(viii)]: for `μ > −1/2`,
  `μ ≠ 0`, the `C_k^μ` span a dense subspace of `L²([−1, 1], (1 − t²)^{μ − 1/2} dt)`
  (`gegenbauerMeasure`).  Weierstrass on `[−1, 1]` (`polynomialFunctions_closure_eq_top`) and
  density of the continuous functions in `L²` of a finite measure on a compact space
  (`ContinuousMap.toLp_denseRange`).
* `gegenbauerHilbertBasis` — **the normalized `C_k^μ / √h_k` form a Hilbert basis** of that
  space (`coe_gegenbauerHilbertBasis`); orthonormality is `orthonormal_gegenbauerLpNormalized`,
  from the orthogonality of `Gegenbauer/Orthogonality.lean` and `h_k > 0`
  (`gegenbauerIntegral_sq_pos`, from `h_0 > 0` and the norm recurrence).
* `eq_gegenbauerPolynomial_of_differentialEquation` — **uniqueness**: a polynomial of degree at
  most `k` solving the Gegenbauer equation `(1 − t²) y'' − (2μ + 1) t y' + k(k + 2μ) y = 0`, with
  the coefficient of `t^k` of `C_k^μ`, is `C_k^μ`, provided `k + i + 2μ ≠ 0` for `i < k`.
* `gegenbauerPolynomial_half_eq_shiftedLegendre` — **Legendre** [DLMF, (18.7.9), (18.7.10)]:
  `C_k^{1/2}(t) = P̃_k((1 − t)/2)` for mathlib's `Polynomial.shiftedLegendre k`
  `= ∑ᵢ (−1)ⁱ (k choose i) (k+i choose k) xⁱ`; equivalently
  `C_k^{1/2}(t) = (−1)^k P̃_k((1 + t)/2)` (`gegenbauerPolynomial_half_eval_one_add`).  Mathlib's
  `P̃_k` is `(−1)^k` times the `P*_k` of [DLMF, (18.7.10)], a sign convention.

## Conventions

`L²` is taken on the compact interval `[−1, 1]` as a type (the subtype `Set.Icc (-1) 1`, with
its Lebesgue measure), with density `(1 − t²)^{μ − 1/2}`; the endpoints are Lebesgue-null, so
this is `L²((−1, 1), (1 − t²)^{μ − 1/2} dt)` of [DLMF, §18.2(viii)].  The measure is finite for
`μ > −1/2` (`intervalIntegrable_gegenbauerWeight`).  At `μ = 0` the `C_k^0`, `k ≥ 1`, vanish
in this normalization, so the hypothesis `μ ≠ 0` is necessary for the span statement.

Mathlib's `shiftedLegendre k` is `(−1)^k` times DLMF's shifted Legendre polynomial
`P*_k(x) = P_k(2x − 1)` [DLMF, (18.7.10)]: its constant term is `1`, and it is `P_k(1 − 2x)`.
Hence the affine change `x = (1 − t)/2`, and the sign `(−1)^k` for `x = (1 + t)/2`.  The proof
identifies the two polynomials by the uniqueness statement: `x ↦ (1 − t)/2` carries the shifted
Legendre equation `x(1 − x) y'' + (1 − 2x) y' + k(k + 1) y = 0`, checked on mathlib's
coefficients, to the Gegenbauer equation at `μ = 1/2`, and the leading coefficients agree,
`(−1)^k (2k choose k) (−1/2)^k = 2^k (1/2)_k / k!`.

See the reference key in `references.md`.
-/

noncomputable section

open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace CliffordAnalysis

open Polynomial MeasureTheory Set

/-! ### The span of the `C_k^μ` -/

/-- For `μ > −1/2`, `μ ≠ 0`, the Pochhammer symbols `(μ)_k` do not vanish. -/
theorem eval_ascPochhammer_ne_zero {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) :
    ∀ k : ℕ, (ascPochhammer ℝ k).eval μ ≠ 0
  | 0 => by simp
  | k + 1 => by
      rw [ascPochhammer_succ_eval]
      refine mul_ne_zero (eval_ascPochhammer_ne_zero hμ hμ0 k) ?_
      rcases k with _ | k
      · simpa using hμ0
      · have : (0 : ℝ) ≤ k := k.cast_nonneg
        push_cast
        linarith

/-- **The `C_k^μ` span `ℝ[X]`** when no `(μ)_k` vanishes: `C_k^μ` has degree exactly `k`. -/
theorem span_gegenbauerPolynomial_eq_top {μ : ℝ} (hμ : ∀ k, (ascPochhammer ℝ k).eval μ ≠ 0) :
    Submodule.span ℝ (Set.range (gegenbauerPolynomial μ)) = ⊤ := by
  set V := Submodule.span ℝ (Set.range (gegenbauerPolynomial μ))
  have hmem : ∀ k, gegenbauerPolynomial μ k ∈ V := fun k => Submodule.subset_span ⟨k, rfl⟩
  have key : ∀ k (p : ℝ[X]), p.natDegree ≤ k → p ∈ V := by
    intro k
    induction k with
    | zero =>
        intro p hp
        rw [eq_C_of_natDegree_le_zero hp, ← mul_one (C _), ← smul_eq_C_mul,
          ← gegenbauerPolynomial_zero μ]
        exact V.smul_mem _ (hmem 0)
    | succ k ih =>
        intro p hp
        have hlc : (gegenbauerPolynomial μ (k + 1)).coeff (k + 1) ≠ 0 := by
          rw [coeff_gegenbauerPolynomial_self]
          exact div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (hμ _))
            (by positivity)
        set c := p.coeff (k + 1) / (gegenbauerPolynomial μ (k + 1)).coeff (k + 1)
        have hq : (p - c • gegenbauerPolynomial μ (k + 1)).natDegree ≤ k := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro N hN
          rw [coeff_sub, coeff_smul, smul_eq_mul]
          rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
          · subst h
            show p.coeff (k + 1) - c * (gegenbauerPolynomial μ (k + 1)).coeff (k + 1) = 0
            rw [div_mul_cancel₀ _ hlc, sub_self]
          · rw [coeff_gegenbauerPolynomial_of_lt μ h,
              (natDegree_le_iff_coeff_eq_zero.mp hp) N h]
            ring
        have := V.add_mem (ih _ hq) (V.smul_mem c (hmem (k + 1)))
        rwa [sub_add_cancel] at this
  exact eq_top_iff.mpr fun p _ => key _ p le_rfl

/-! ### The weighted `L²` space on `[−1, 1]` -/

/-- The Gegenbauer weight `(1 − t²)^{μ − 1/2}` as a density on `[−1, 1]`. -/
def gegenbauerDensity (μ : ℝ) (t : Icc (-1 : ℝ) 1) : ℝ≥0 :=
  Real.toNNReal ((1 - (t : ℝ) ^ 2) ^ (μ - 1 / 2))

theorem coe_gegenbauerDensity (μ : ℝ) (t : Icc (-1 : ℝ) 1) :
    (gegenbauerDensity μ t : ℝ) = (1 - (t : ℝ) ^ 2) ^ (μ - 1 / 2) := by
  refine Real.coe_toNNReal _ (Real.rpow_nonneg ?_ _)
  have h1 := t.2.1
  have h2 := t.2.2
  nlinarith

theorem measurable_gegenbauerDensity (μ : ℝ) : Measurable (gegenbauerDensity μ) := by
  unfold gegenbauerDensity
  fun_prop

/-- **The Gegenbauer measure** `(1 − t²)^{μ − 1/2} dt` on `[−1, 1]`. -/
def gegenbauerMeasure (μ : ℝ) : Measure (Icc (-1 : ℝ) 1) :=
  ((volume : Measure ℝ).comap Subtype.val).withDensity fun t => (gegenbauerDensity μ t : ℝ≥0∞)

/-- Integrals for `gegenbauerMeasure μ` are weighted interval integrals on `[−1, 1]`. -/
theorem integral_gegenbauerMeasure (μ : ℝ) (g : ℝ → ℝ) :
    ∫ t, g t ∂gegenbauerMeasure μ = ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (μ - 1 / 2) * g t := by
  rw [gegenbauerMeasure, integral_withDensity_eq_integral_smul (measurable_gegenbauerDensity μ)]
  simp only [NNReal.smul_def, smul_eq_mul, coe_gegenbauerDensity]
  rw [integral_subtype_comap measurableSet_Icc (fun t : ℝ => (1 - t ^ 2) ^ (μ - 1 / 2) * g t),
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num)]

/-- `gegenbauerMeasure μ` is finite for `μ > −1/2`. -/
theorem isFiniteMeasure_gegenbauerMeasure {μ : ℝ} (hμ : -1 / 2 < μ) :
    IsFiniteMeasure (gegenbauerMeasure μ) := by
  have hint : IntegrableOn (fun t : ℝ => (1 - t ^ 2) ^ (μ - 1 / 2)) (Icc (-1) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact intervalIntegrable_gegenbauerWeight (by linarith)
  have hsub := (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp hint
  have hfi : HasFiniteIntegral (fun t : Icc (-1 : ℝ) 1 => (gegenbauerDensity μ t : ℝ))
      ((volume : Measure ℝ).comap Subtype.val) := by
    have := hsub.2
    simp only [Function.comp_def] at this
    simpa only [coe_gegenbauerDensity] using this
  have := isFiniteMeasure_withDensity_ofReal hfi
  simpa only [gegenbauerMeasure, ENNReal.ofReal_coe_nnreal] using this

/-- `C_k^μ` as an element of `L²([−1, 1], (1 − t²)^{μ − 1/2} dt)`. -/
def gegenbauerLp {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) : Lp ℝ 2 (gegenbauerMeasure μ) :=
  have := isFiniteMeasure_gegenbauerMeasure hμ
  ContinuousMap.toLp 2 (gegenbauerMeasure μ) ℝ
    ((gegenbauerPolynomial μ k).toContinuousMapOn (Icc (-1 : ℝ) 1))

/-- The `L²` pairing of `C_k^μ` and `C_l^μ` is the weighted integral of
`Gegenbauer/Orthogonality.lean`. -/
theorem inner_gegenbauerLp {μ : ℝ} (hμ : -1 / 2 < μ) (k l : ℕ) :
    ⟪gegenbauerLp hμ k, gegenbauerLp hμ l⟫_ℝ =
      gegenbauerIntegral μ (gegenbauerPolynomial μ k * gegenbauerPolynomial μ l) := by
  have := isFiniteMeasure_gegenbauerMeasure hμ
  rw [gegenbauerLp, gegenbauerLp, ContinuousMap.inner_toLp]
  simp only [toContinuousMapOn_apply, toContinuousMap_apply, conj_trivial]
  rw [integral_gegenbauerMeasure μ (fun t => (gegenbauerPolynomial μ l).eval t *
    (gegenbauerPolynomial μ k).eval t), gegenbauerIntegral]
  congr 1
  funext t
  rw [eval_mul]
  ring

/-- **Completeness of the Gegenbauer polynomials** [DLMF, §18.2(viii)]: for `μ > −1/2`,
`μ ≠ 0`, the span of the `C_k^μ` is dense in `L²([−1, 1], (1 − t²)^{μ − 1/2} dt)`. -/
theorem span_gegenbauerLp_closure_eq_top {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) :
    (Submodule.span ℝ (Set.range (gegenbauerLp hμ))).topologicalClosure = ⊤ := by
  have := isFiniteMeasure_gegenbauerMeasure hμ
  set L := ContinuousMap.toLp (E := ℝ) 2 (gegenbauerMeasure μ) ℝ
  set T := (toContinuousMapOnAlgHom (Icc (-1 : ℝ) 1)).toLinearMap
  set S := Submodule.span ℝ (Set.range fun k =>
    (gegenbauerPolynomial μ k).toContinuousMapOn (Icc (-1 : ℝ) 1))
  have hS : S.topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top]
    have hpoly : Dense ((polynomialFunctions (Icc (-1 : ℝ) 1) : Set C(Icc (-1 : ℝ) 1, ℝ))) := by
      rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe,
        polynomialFunctions_closure_eq_top]
      rfl
    refine hpoly.mono ?_
    rw [polynomialFunctions_coe]
    rintro _ ⟨p, rfl⟩
    have hp : p ∈ Submodule.span ℝ (Set.range (gegenbauerPolynomial μ)) := by
      rw [span_gegenbauerPolynomial_eq_top (eval_ascPochhammer_ne_zero hμ hμ0)]
      trivial
    have := Submodule.mem_map_of_mem (f := T) hp
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  have h := (ContinuousMap.toLp_denseRange ℝ (gegenbauerMeasure μ) ℝ
    (p := 2) ENNReal.ofNat_ne_top).topologicalClosure_map_submodule hS
  rw [Submodule.map_span, ← Set.range_comp] at h
  exact h

/-! ### The Hilbert basis -/

/-- **The norms are positive**: `h_k = ∫_{−1}^{1} (1 − t²)^{μ − 1/2} (C_k^μ)² > 0` for
`μ > −1/2`, `μ ≠ 0`, from `h_0 > 0` and the norm recurrence. -/
theorem gegenbauerIntegral_sq_pos {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) :
    ∀ k : ℕ, 0 < gegenbauerIntegral μ (gegenbauerPolynomial μ k * gegenbauerPolynomial μ k)
  | 0 => by
      have h := integral_gegenbauerWeight hμ
      simp only [gegenbauerIntegral, gegenbauerPolynomial_zero, mul_one, eval_one]
      rw [h]
      have h1 : 0 < Real.Gamma (μ + 1 / 2) := Real.Gamma_pos_of_pos (by linarith)
      have h2 : 0 < Real.Gamma (μ + 1) := Real.Gamma_pos_of_pos (by linarith)
      positivity
  | k + 1 => by
      have hrec := gegenbauerIntegral_sq_succ hμ k
      have hk := gegenbauerIntegral_sq_pos hμ hμ0 k
      have hkr : (0 : ℝ) ≤ k := k.cast_nonneg
      have hA : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 1 + μ) := by
        have : 0 < (k : ℝ) + 1 + μ := by linarith
        positivity
      have hB : 0 < ((k : ℝ) + μ) * ((k : ℝ) + 2 * μ) := by
        rcases k with _ | k
        · simp only [CharP.cast_eq_zero, zero_add]
          have : 0 < μ * μ := mul_self_pos.mpr hμ0
          nlinarith
        · push_cast
          have : (0 : ℝ) ≤ k := k.cast_nonneg
          have h1 : 0 < (k : ℝ) + 1 + μ := by linarith
          have h2 : 0 < (k : ℝ) + 1 + 2 * μ := by linarith
          positivity
      have : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 1 + μ) *
          gegenbauerIntegral μ (gegenbauerPolynomial μ (k + 1) *
            gegenbauerPolynomial μ (k + 1)) := by
        rw [hrec]
        positivity
      exact pos_of_mul_pos_right this hA.le

/-- The normalized Gegenbauer polynomial `C_k^μ / √h_k` in `L²`. -/
def gegenbauerLpNormalized {μ : ℝ} (hμ : -1 / 2 < μ) (k : ℕ) : Lp ℝ 2 (gegenbauerMeasure μ) :=
  (Real.sqrt (gegenbauerIntegral μ (gegenbauerPolynomial μ k * gegenbauerPolynomial μ k)))⁻¹ •
    gegenbauerLp hμ k

/-- **The normalized `C_k^μ / √h_k` are orthonormal** in `L²`, `μ > −1/2`, `μ ≠ 0`. -/
theorem orthonormal_gegenbauerLpNormalized {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) :
    Orthonormal ℝ (gegenbauerLpNormalized hμ) := by
  rw [orthonormal_iff_ite]
  intro k l
  simp only [gegenbauerLpNormalized, real_inner_smul_left, real_inner_smul_right,
    inner_gegenbauerLp]
  split_ifs with h
  · subst h
    have hpos := gegenbauerIntegral_sq_pos hμ hμ0 k
    set h := gegenbauerIntegral μ (gegenbauerPolynomial μ k * gegenbauerPolynomial μ k)
    have hs : Real.sqrt h ^ 2 = h := Real.sq_sqrt hpos.le
    have hs0 : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp
    exact hs.symm
  · rw [gegenbauerIntegral_gegenbauerPolynomial_mul hμ h]
    ring

/-- **The Gegenbauer Hilbert basis**: for `μ > −1/2`, `μ ≠ 0`, the normalized `C_k^μ / √h_k`
form a Hilbert basis of `L²([−1, 1], (1 − t²)^{μ − 1/2} dt)`. -/
def gegenbauerHilbertBasis {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (gegenbauerMeasure μ)) :=
  HilbertBasis.mk (orthonormal_gegenbauerLpNormalized hμ hμ0) (by
    rw [← span_gegenbauerLp_closure_eq_top hμ hμ0]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    have hpos := gegenbauerIntegral_sq_pos hμ hμ0 k
    have hs0 := (Real.sqrt_pos.mpr hpos).ne'
    have : gegenbauerLp hμ k = Real.sqrt (gegenbauerIntegral μ
        (gegenbauerPolynomial μ k * gegenbauerPolynomial μ k)) • gegenbauerLpNormalized hμ k := by
      rw [gegenbauerLpNormalized, smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

@[simp]
theorem coe_gegenbauerHilbertBasis {μ : ℝ} (hμ : -1 / 2 < μ) (hμ0 : μ ≠ 0) :
    ⇑(gegenbauerHilbertBasis hμ hμ0) = gegenbauerLpNormalized hμ :=
  HilbertBasis.coe_mk _ _

/-! ### Uniqueness from the differential equation -/

/-- **Uniqueness for the Gegenbauer equation**: a polynomial `p` of degree at most `k` with
`(1 − t²) p'' − (2μ + 1) t p' + k(k + 2μ) p = 0` and the coefficient of `t^k` of `C_k^μ` is
`C_k^μ`, provided `k + i + 2μ ≠ 0` for every `i < k` (e.g. `μ > −1/2`). -/
theorem eq_gegenbauerPolynomial_of_differentialEquation {μ : ℝ} {k : ℕ} {p : ℝ[X]}
    (hp : (1 - X ^ 2) * derivative (derivative p) - C (2 * μ + 1) * X * derivative p +
      C ((k : ℝ) * (k + 2 * μ)) * p = 0)
    (hdeg : p.natDegree ≤ k) (hk : p.coeff k = (gegenbauerPolynomial μ k).coeff k)
    (hμ : ∀ i < k, (k : ℝ) + i + 2 * μ ≠ 0) : p = gegenbauerPolynomial μ k := by
  set d := p - gegenbauerPolynomial μ k
  have hd : (1 - X ^ 2) * derivative (derivative d) - C (2 * μ + 1) * X * derivative d +
      C ((k : ℝ) * (k + 2 * μ)) * d = 0 := by
    simp only [d, derivative_sub]
    linear_combination hp - gegenbauerPolynomial_differentialEquation μ k
  have hdk : ∀ j, k < j → d.coeff j = 0 := fun j hj => by
    simp only [d, coeff_sub, (natDegree_le_iff_coeff_eq_zero.mp hdeg) j hj,
      coeff_gegenbauerPolynomial_of_lt μ hj, sub_zero]
  have hrel : ∀ i : ℕ, ((i : ℝ) + 2) * ((i : ℝ) + 1) * d.coeff (i + 2) +
      ((k : ℝ) - i) * ((k : ℝ) + i + 2 * μ) * d.coeff i = 0 := fun i => by
    have := congrArg (fun q => q.coeff i) hd
    simp only [coeff_gegenbauerOperator, coeff_zero] at this
    linear_combination this
  have key : ∀ m i, k - i ≤ m → d.coeff i = 0 := by
    intro m
    induction m with
    | zero =>
        intro i hi
        rcases (Nat.sub_eq_zero_iff_le.mp (Nat.le_zero.mp hi)).eq_or_lt with h | h
        · rw [← h]
          simp only [d, coeff_sub, hk, sub_self]
        · exact hdk i h
    | succ m ih =>
        intro i hi
        by_cases him : k - i ≤ m
        · exact ih i him
        have hik : i < k := by omega
        have h2 := ih (i + 2) (by omega)
        have h := hrel i
        rw [h2, mul_zero, zero_add] at h
        have hne : ((k : ℝ) - i) * ((k : ℝ) + i + 2 * μ) ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hik.ne')) (hμ i hik)
        exact (mul_eq_zero.mp h).resolve_left hne
  exact sub_eq_zero.mp (Polynomial.ext fun i => by rw [coeff_zero]; exact key _ i le_rfl)

/-! ### The Legendre polynomials -/

/-- Mathlib's shifted Legendre polynomial `P̃_k`, with real coefficients. -/
private abbrev shiftedLegendreReal (k : ℕ) : ℝ[X] :=
  (shiftedLegendre k).map (Int.castRingHom ℝ)

private theorem coeff_shiftedLegendreReal (k i : ℕ) :
    (shiftedLegendreReal k).coeff i =
      (-1) ^ i * (k.choose i : ℝ) * ((k + i).choose k : ℝ) := by
  simp only [coeff_map, coeff_shiftedLegendre, eq_intCast]
  push_cast
  ring

/-- The coefficient of `t^i` in `t(1 − t) p'' + (1 − 2t) p' + c p` is
`(i + 1)² p_{i+1} + (c − i(i + 1)) p_i`. -/
private theorem coeff_shiftedLegendreOperator (p : ℝ[X]) (c : ℝ) (i : ℕ) :
    (X * (1 - X) * derivative (derivative p) + (1 - C 2 * X) * derivative p + C c * p).coeff i =
      ((i : ℝ) + 1) ^ 2 * p.coeff (i + 1) + (c - (i : ℝ) * ((i : ℝ) + 1)) * p.coeff i := by
  have e : X * (1 - X) * derivative (derivative p) + (1 - C 2 * X) * derivative p + C c * p =
      X * derivative (derivative p) - X ^ 2 * derivative (derivative p) + derivative p -
        C 2 * (X * derivative p) + C c * p := by ring
  rw [e]
  simp only [coeff_add, coeff_sub, coeff_C_mul]
  rcases i with _ | _ | i
  · simp [coeff_derivative]
  · simp [coeff_derivative, coeff_X_pow_mul']
    ring
  · rw [coeff_X_mul, coeff_X_pow_mul', ite_eq_left (by omega), coeff_X_mul, coeff_derivative,
      coeff_derivative, coeff_derivative, coeff_derivative, coeff_derivative,
      show i + 2 - 2 = i by omega]
    push_cast
    ring

/-- **The shifted Legendre equation**, `x(1 − x) y'' + (1 − 2x) y' + k(k + 1) y = 0`, for
mathlib's `shiftedLegendre k`, checked on its coefficients. -/
private theorem shiftedLegendreReal_differentialEquation (k : ℕ) :
    X * (1 - X) * derivative (derivative (shiftedLegendreReal k)) +
        (1 - C 2 * X) * derivative (shiftedLegendreReal k) +
        C ((k : ℝ) * (k + 1)) * shiftedLegendreReal k = 0 := by
  ext i
  rw [coeff_shiftedLegendreOperator, coeff_zero, coeff_shiftedLegendreReal,
    coeff_shiftedLegendreReal]
  have hA : (k.choose (i + 1) : ℝ) * ((i : ℝ) + 1) = (k.choose i : ℝ) * ((k : ℝ) - i) := by
    rcases le_or_gt i k with h | h
    · have := Nat.choose_succ_right_eq k i
      rw [← Nat.cast_sub h]
      exact_mod_cast this
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : k < i + 1)]
      simp
  have hB : ((k + (i + 1)).choose k : ℝ) * ((i : ℝ) + 1) =
      ((k + i).choose k : ℝ) * ((k : ℝ) + i + 1) := by
    have h : (k + (i + 1)).choose k * (i + 1) = (k + i).choose k * (k + i + 1) := by
      rw [Nat.choose_symm_add (a := k) (b := i + 1), Nat.choose_symm_add (a := k) (b := i),
        show k + (i + 1) = k + i + 1 by omega, ← Nat.add_one_mul_choose_eq (k + i) i]
      ring
    exact_mod_cast h
  linear_combination (-(-1 : ℝ) ^ i * ((k + (i + 1)).choose k : ℝ) * ((i : ℝ) + 1)) * hA +
    (-(-1 : ℝ) ^ i * (k.choose i : ℝ) * ((k : ℝ) - i)) * hB

/-- The affine change `x = (1 − t)/2`. -/
private abbrev legendreSubst : ℝ[X] := C (-1 / 2) * X + C (1 / 2)

private theorem eval_legendreSubst (t : ℝ) : legendreSubst.eval t = (1 - t) / 2 := by
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- `P̃_k((1 − t)/2)` solves the Gegenbauer equation at `μ = 1/2`, the Legendre equation
`(1 − t²) y'' − 2t y' + k(k + 1) y = 0`. -/
private theorem shiftedLegendreReal_comp_differentialEquation (k : ℕ) :
    (1 - X ^ 2) * derivative (derivative ((shiftedLegendreReal k).comp legendreSubst)) -
        C (2 * (1 / 2 : ℝ) + 1) * X * derivative ((shiftedLegendreReal k).comp legendreSubst) +
        C ((k : ℝ) * (k + 2 * (1 / 2 : ℝ))) * (shiftedLegendreReal k).comp legendreSubst = 0 := by
  have hq : derivative legendreSubst = C (-1 / 2) := by
    simp [legendreSubst]
  have h1 : derivative ((shiftedLegendreReal k).comp legendreSubst) =
      C (-1 / 2) * (derivative (shiftedLegendreReal k)).comp legendreSubst := by
    rw [derivative_comp, hq]
  have h2 : derivative (derivative ((shiftedLegendreReal k).comp legendreSubst)) =
      C (1 / 4) * (derivative (derivative (shiftedLegendreReal k))).comp legendreSubst := by
    rw [h1, derivative_C_mul, derivative_comp, hq, ← mul_assoc, ← C_mul]
    norm_num
  rw [h2, h1]
  refine Polynomial.funext fun t => ?_
  have hE := congrArg (fun q => q.eval ((1 - t) / 2)) (shiftedLegendreReal_differentialEquation k)
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C, eval_zero] at hE
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C, eval_zero,
    eval_comp]
  rw [show (-1 / 2 * t + 1 / 2 : ℝ) = (1 - t) / 2 by ring]
  linear_combination hE

/-- `(1/2)_k 4^k k! = (2k)!`. -/
private theorem eval_ascPochhammer_half (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 / 2) * (4 ^ k * (k.factorial : ℝ)) = ((2 * k).factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [ascPochhammer_succ_eval, show 2 * (k + 1) = (2 * k + 1) + 1 by ring,
        Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      linear_combination (4 * ((k : ℝ) + 1) * (1 / 2 + k)) * ih

/-- **The Legendre polynomials** [DLMF, (18.7.9), (18.7.10)]: `C_k^{1/2}(t) = P̃_k((1 − t)/2)`
for mathlib's shifted Legendre polynomial `P̃_k = shiftedLegendre k`, which is `(−1)^k` times
DLMF's `P*_k`, i.e. `P̃_k(x) = P_k(1 − 2x)`. -/
theorem gegenbauerPolynomial_half_eq_shiftedLegendre (k : ℕ) :
    gegenbauerPolynomial (1 / 2) k =
      ((shiftedLegendre k).map (Int.castRingHom ℝ)).comp (C (-1 / 2) * X + C (1 / 2)) := by
  have hq1 : legendreSubst.natDegree = 1 := natDegree_linear (by norm_num)
  have hS : (shiftedLegendreReal k).natDegree = k := by
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _), natDegree_shiftedLegendre]
  refine (eq_gegenbauerPolynomial_of_differentialEquation
    (shiftedLegendreReal_comp_differentialEquation k) ?_ ?_ ?_).symm
  · calc _ ≤ (shiftedLegendreReal k).natDegree * legendreSubst.natDegree := natDegree_comp_le
      _ = k := by rw [hS, hq1, mul_one]
  · have h := coeff_comp_degree_mul_degree (p := shiftedLegendreReal k) (q := legendreSubst)
      (by rw [hq1]; exact one_ne_zero)
    rw [hS, hq1, mul_one, leadingCoeff_linear (by norm_num), leadingCoeff, hS,
      coeff_shiftedLegendreReal] at h
    rw [h, coeff_gegenbauerPolynomial_self]
    have hP := eval_ascPochhammer_half k
    have hC : ((k + k).choose k : ℝ) = ((2 * k).factorial : ℝ) /
        ((k.factorial : ℝ) * (k.factorial : ℝ)) := by
      rw [Nat.cast_choose ℝ (by omega : k ≤ k + k), show k + k - k = k by omega,
        show k + k = 2 * k by ring]
    rw [Nat.choose_self, Nat.cast_one, mul_one, hC, ← hP]
    have hk : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num,
      show (-1 / 2 : ℝ) ^ k = (-1) ^ k * (2 ^ k)⁻¹ by rw [← inv_pow, ← mul_pow]; norm_num]
    field_simp
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  · intro i _
    have : (0 : ℝ) ≤ i := i.cast_nonneg
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith

/-- `C_k^{1/2}(t) = P̃_k((1 − t)/2)` at a point. -/
theorem gegenbauerPolynomial_half_eval (k : ℕ) (t : ℝ) :
    (gegenbauerPolynomial (1 / 2) k).eval t = aeval ((1 - t) / 2) (shiftedLegendre k) := by
  rw [gegenbauerPolynomial_half_eq_shiftedLegendre, eval_comp, aeval_def, eval_map,
    algebraMap_int_eq]
  congr 1
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

/-- `C_k^{1/2}(t) = (−1)^k P̃_k((1 + t)/2)`, i.e. `P_k(t) = P*_k((1 + t)/2)` with DLMF's `P*_k`
[DLMF, (18.7.10)]. -/
theorem gegenbauerPolynomial_half_eval_one_add (k : ℕ) (t : ℝ) :
    (gegenbauerPolynomial (1 / 2) k).eval t =
      (-1) ^ k * aeval ((1 + t) / 2) (shiftedLegendre k) := by
  rw [gegenbauerPolynomial_half_eval, shiftedLegendre_eval_symm,
    show 1 - (1 - t) / 2 = (1 + t) / 2 by ring]

end CliffordAnalysis
