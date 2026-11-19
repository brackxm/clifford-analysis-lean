/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Monomial bounds on the plane

Elementary estimates behind the seminorms of `𝓢(ℝ²)`, for any target:

* `multiIndexSet` — the multi-indices `α ∈ ℕ²` with `|α| ≤ k`;
* `abs_monomial_le_one_add_norm_sq_pow` — `|x^β| ≤ (1 + |x|²)^{|β|}`, and
  `norm_pow_le_two_pow_mul_abs_monomial` — `|x|ᵏ ≤ 2ᵏ (|x₁ᵏ| + |x₂ᵏ|)`;
* `integrable_inv_one_add_norm_sq_sq_plane` — `(1 + |x|²)^{−2}` is integrable on `ℝ²`;
* `norm_le_sum_euclideanSpace_single` — a continuous multilinear map on `ℝ²` is bounded by its
  values on the standard basis;
* `pow_mul_eq_smul_pow_mul_mul_pow`, `pow_mul_smul_eq_smul_pow_add_mul_mul` — powers of an
  intertwining relation `A F = c E F B` in an algebra.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace ClassicalAnalysis

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ## Multi-indices and monomials -/

/-- The multi-indices `α ∈ ℕ²` with `|α| ≤ k`. -/
def multiIndexSet (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun α => α.1 + α.2 ≤ k

theorem mem_multiIndexSet {k : ℕ} {α : ℕ × ℕ} : α ∈ multiIndexSet k ↔ α.1 + α.2 ≤ k := by
  simp only [multiIndexSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

instance (k : ℕ) : Nonempty (multiIndexSet k) := ⟨⟨(0, 0), mem_multiIndexSet.2 (by simp)⟩⟩

/-- `|x₁^{β₁}x₂^{β₂}| ≤ (1 + |x|²)^{|β|}`. -/
theorem abs_monomial_le_one_add_norm_sq_pow (x : E2) (β : ℕ × ℕ) :
    |x 0 ^ β.1 * x 1 ^ β.2| ≤ (1 + ‖x‖ ^ 2) ^ (β.1 + β.2) := by
  have h : ∀ i : Fin 2, |x i| ≤ 1 + ‖x‖ ^ 2 := fun i => by
    have h1 : ‖x i‖ ≤ ‖x‖ := PiLp.norm_apply_le (p := 2) x i
    rw [Real.norm_eq_abs] at h1
    nlinarith [norm_nonneg x]
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h 0) _)
    (pow_le_pow_left₀ (abs_nonneg _) (h 1) _) (by positivity) (by positivity)

/-- `|x|ᵏ ≤ 2ᵏ (|x₁ᵏ| + |x₂ᵏ|)`. -/
theorem norm_pow_le_two_pow_mul_abs_monomial (x : E2) (k : ℕ) :
    ‖x‖ ^ k ≤ 2 ^ k * (|x 0 ^ k * x 1 ^ 0| + |x 0 ^ 0 * x 1 ^ k|) := by
  have hx : ‖x‖ ≤ |x 0| + |x 1| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_le_left (by positivity)]
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1)]
  simp only [pow_zero, mul_one, one_mul, abs_pow]
  calc ‖x‖ ^ k ≤ (|x 0| + |x 1|) ^ k := pow_le_pow_left₀ (norm_nonneg _) hx k
    _ ≤ (2 * max |x 0| |x 1|) ^ k := by
        gcongr
        linarith [le_max_left |x 0| |x 1|, le_max_right |x 0| |x 1|]
    _ = 2 ^ k * max |x 0| |x 1| ^ k := by rw [mul_pow]
    _ ≤ 2 ^ k * (|x 0| ^ k + |x 1| ^ k) := by
        gcongr
        rcases le_total |x 0| |x 1| with h | h
        · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg (x 0)) k]
        · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg (x 1)) k]

/-! ## Integrability and multilinear bounds -/

/-- `(1 + |x|²)^{−2}` is integrable on `ℝ²`. -/
theorem integrable_inv_one_add_norm_sq_sq_plane :
    Integrable fun x : E2 => ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
  have h := integrable_one_add_norm (E := E2) (μ := volume) (r := 4)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine (h.const_mul 4).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  have hr := norm_nonneg x
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg (by positivity), Real.rpow_natCast]
  have h1 : (1 + ‖x‖) ^ 4 ≤ 4 * (1 + ‖x‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (1 - ‖x‖), sq_nonneg (1 + ‖x‖), mul_nonneg hr hr]
  have h2 : 0 < (1 + ‖x‖) ^ 4 := by positivity
  rw [show (4 : ℝ) * ((1 + ‖x‖) ^ 4)⁻¹ = (((1 + ‖x‖) ^ 4) / 4)⁻¹ by field_simp]
  exact inv_anti₀ (by positivity) (by linarith)

/-- A multilinear map on `ℝ²` is bounded by its values on the standard basis. -/
theorem norm_le_sum_euclideanSpace_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E2) F) :
    ‖f‖ ≤ ∑ i : Fin n → Fin 2, ‖f (fun j => EuclideanSpace.single (i j) (1 : ℝ))‖ := by
  refine f.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
  have hm : m = fun j => ∑ c : Fin 2, m j c • EuclideanSpace.single c (1 : ℝ) := by
    funext j; ext c; fin_cases c <;> simp [Fin.sum_univ_two]
  conv_lhs => rw [hm, f.map_sum]
  simp only [ContinuousMultilinearMap.map_smul_univ]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (h0 := fun _ _ => norm_nonneg _)
    (h1 := fun j _ => PiLp.norm_apply_le (p := 2) (m j) (i j))

/-! ## Powers of an intertwining relation -/

/-- `Aᵖ F = cᵖ Eᵖ F Bᵖ` from `A F = c E F B`, `E` commuting with `A`. -/
theorem pow_mul_eq_smul_pow_mul_mul_pow {𝕜 R : Type*} [CommSemiring 𝕜] [Ring R] [Algebra 𝕜 R]
    {A E F B : R} {c : 𝕜}
    (h : A * F = c • (E * F * B)) (hEA : Commute E A) (p : ℕ) :
    A ^ p * F = c ^ p • (E ^ p * F * B ^ p) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hA : A * E ^ p = E ^ p * A := ((hEA.pow_left p).eq).symm
    calc A ^ (p + 1) * F = A * (A ^ p * F) := by rw [pow_succ', mul_assoc]
      _ = c ^ p • (E ^ p * (A * F) * B ^ p) := by
        rw [ih, mul_smul_comm, ← mul_assoc, ← mul_assoc, hA, mul_assoc (E ^ p) A F]
      _ = c ^ (p + 1) • (E ^ (p + 1) * F * B ^ (p + 1)) := by
        rw [h, mul_smul_comm, smul_mul_assoc, smul_smul, pow_succ c]
        congr 1
        simp only [pow_succ, mul_assoc, ← (Commute.self_pow B p).eq]

/-- `Aᵖ (d Eⁿ F C) = cd Eⁿ⁺ᵖ F (B C)` from `Aᵖ F = c Eᵖ F B`, `E` commuting with `A`. -/
theorem pow_mul_smul_eq_smul_pow_add_mul_mul {𝕜 R : Type*} [CommSemiring 𝕜] [Ring R]
    [Algebra 𝕜 R] {A E F B C : R} {c d : 𝕜} {n p : ℕ}
    (hA : A ^ p * F = c • (E ^ p * F * B)) (hEA : Commute E A) :
    A ^ p * (d • (E ^ n * F * C)) = (c * d) • (E ^ (n + p) * F * (B * C)) := by
  have h1 : A ^ p * E ^ n = E ^ n * A ^ p := ((hEA.pow_pow n p).eq).symm
  rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, h1, mul_assoc (E ^ n), hA, mul_smul_comm,
    smul_mul_assoc, smul_smul, mul_comm d c, pow_add]
  simp only [mul_assoc]

end ClassicalAnalysis
