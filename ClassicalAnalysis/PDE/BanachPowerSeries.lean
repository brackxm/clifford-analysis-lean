/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finsupp.Weight

/-!
# Power series of several variables evaluated in a commutative Banach algebra

For real coefficients `a : (κ →₀ ℕ) → ℝ` and a point `v : κ → 𝔸` of a commutative normed
`ℝ`-algebra, `psAeval a v = ∑_γ a_γ ∏ᵢ vᵢ^{γᵢ}`. If `‖vᵢ‖ ≤ r` for every `i` and
`∑_γ |a_γ| r^{|γ|}` converges, the series converges absolutely; it depends Lipschitz-continuously on
`v`, with the constant `∑_γ |a_γ| |γ| r^{|γ| − 1}`, and it commutes with continuous algebra
homomorphisms. These are the estimates of the majorant argument of Cauchy–Kowalevski, run in a
Banach algebra of weighted power series.

* `norm_prod_pow_le` — `‖∏ᵢ vᵢ^{γᵢ}‖ ≤ r^{|γ|}`.
* `summable_norm_psAeval`, `hasSum_psAeval`, `norm_psAeval_le` — absolute convergence and
  `‖a⟦v⟧‖ ≤ ∑_γ |a_γ| r^{|γ|}`.
* `norm_prod_sub_prod_le` — the telescoping estimate for products over a finite set.
* `norm_pow_sub_pow_le` — `‖xⁿ − yⁿ‖ ≤ n r^{n−1} ‖x − y‖`.
* `norm_prod_pow_sub_prod_pow_le` — `‖v^γ − v'^γ‖ ≤ |γ| r^{|γ|−1} d`.
* `summable_degree_mul_pow` — convergence for every `r' < R` gives that of the derived series
  `∑_γ |a_γ| |γ| r^{|γ|−1}` for `r < R`.
* `norm_psAeval_sub_le` — the Lipschitz estimate.
* `map_psAeval` — `φ(a⟦v⟧) = a⟦φ ∘ v⟧` for a continuous algebra homomorphism `φ`.
* `psAeval_real` — the series in `ℝ`.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {κ : Type*} [Fintype κ] {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸]
  [NormOneClass 𝔸]

/-- The power series with real coefficients `a` evaluated at a point of a commutative normed
algebra: `a⟦v⟧ = ∑_γ a_γ ∏ᵢ vᵢ^{γᵢ}`. -/
def psAeval (a : (κ →₀ ℕ) → ℝ) (v : κ → 𝔸) : 𝔸 := ∑' γ, a γ • ∏ i, v i ^ γ i

omit [NormedAlgebra ℝ 𝔸] in
/-- `‖∏ᵢ vᵢ^{γᵢ}‖ ≤ r^{|γ|}` when every `‖vᵢ‖ ≤ r`. -/
theorem norm_prod_pow_le {v : κ → 𝔸} {r : ℝ} (hv : ∀ i, ‖v i‖ ≤ r) (γ : κ →₀ ℕ) :
    ‖∏ i, v i ^ γ i‖ ≤ r ^ γ.degree := by
  rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
    fun i _ => ?_)
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hv i) _)

/-- The terms of `a⟦v⟧` are absolutely summable when `∑_γ |a_γ| r^{|γ|}` converges and every
`‖vᵢ‖ ≤ r`. -/
theorem summable_norm_psAeval {a : (κ →₀ ℕ) → ℝ} {v : κ → 𝔸} {r : ℝ}
    (ha : Summable fun γ => |a γ| * r ^ γ.degree) (hv : ∀ i, ‖v i‖ ≤ r) :
    Summable fun γ => ‖a γ • ∏ i, v i ^ γ i‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun γ => ?_) ha
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_prod_pow_le hv γ) (abs_nonneg _)

/-- The series `a⟦v⟧` converges to `psAeval a v`. -/
theorem hasSum_psAeval [CompleteSpace 𝔸] {a : (κ →₀ ℕ) → ℝ} {v : κ → 𝔸} {r : ℝ}
    (ha : Summable fun γ => |a γ| * r ^ γ.degree) (hv : ∀ i, ‖v i‖ ≤ r) :
    HasSum (fun γ => a γ • ∏ i, v i ^ γ i) (psAeval a v) :=
  (summable_norm_psAeval ha hv).of_norm.hasSum

/-- `‖a⟦v⟧‖ ≤ ∑_γ |a_γ| r^{|γ|}` when every `‖vᵢ‖ ≤ r`. -/
theorem norm_psAeval_le {a : (κ →₀ ℕ) → ℝ} {v : κ → 𝔸} {r : ℝ}
    (ha : Summable fun γ => |a γ| * r ^ γ.degree) (hv : ∀ i, ‖v i‖ ≤ r) :
    ‖psAeval a v‖ ≤ ∑' γ, |a γ| * r ^ γ.degree := by
  refine (norm_tsum_le_tsum_norm (summable_norm_psAeval ha hv)).trans
    (Summable.tsum_le_tsum (fun γ => ?_) (summable_norm_psAeval ha hv) ha)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_prod_pow_le hv γ) (abs_nonneg _)

/-- `n r^{n−1} r^k = n r^{n+k−1}` in natural-number exponents. -/
theorem natCast_mul_pow_sub_one_mul_pow (n k : ℕ) (r : ℝ) :
    (n : ℝ) * r ^ (n - 1) * r ^ k = n * r ^ (n + k - 1) := by
  rcases n with _ | n
  · simp
  · rw [mul_assoc, ← pow_add]
    congr 3
    omega

omit [NormedAlgebra ℝ 𝔸] in
/-- **Telescoping products**: if `‖Aᵢ‖, ‖Bᵢ‖ ≤ r^{eᵢ}` and `‖Aᵢ − Bᵢ‖ ≤ eᵢ r^{eᵢ−1} d` on a finite
set `s`, then `‖∏_s A − ∏_s B‖ ≤ (∑_s e) r^{∑_s e − 1} d`. -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) {A B : ι → 𝔸} {e : ι → ℕ} {r d : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hA : ∀ i ∈ s, ‖A i‖ ≤ r ^ e i) (hB : ∀ i ∈ s, ‖B i‖ ≤ r ^ e i)
    (hAB : ∀ i ∈ s, ‖A i - B i‖ ≤ e i * r ^ (e i - 1) * d) :
    ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ (∑ i ∈ s, e i : ℕ) * r ^ (∑ i ∈ s, e i - 1) * d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have ih' := ih (fun i hi => hA i (Finset.mem_insert_of_mem hi))
      (fun i hi => hB i (Finset.mem_insert_of_mem hi))
      (fun i hi => hAB i (Finset.mem_insert_of_mem hi))
    have hP : ‖∏ i ∈ s, A i‖ ≤ r ^ (∑ i ∈ s, e i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact (Finset.norm_prod_le _ _).trans (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        fun i hi => hA i (Finset.mem_insert_of_mem hi))
    have hsplit : A j * ∏ i ∈ s, A i - B j * ∏ i ∈ s, B i =
        (A j - B j) * ∏ i ∈ s, A i + B j * (∏ i ∈ s, A i - ∏ i ∈ s, B i) := by ring
    rw [hsplit]
    set S := ∑ i ∈ s, e i
    have h1 : ‖(A j - B j) * ∏ i ∈ s, A i‖ ≤ e j * r ^ (e j + S - 1) * d := by
      refine (norm_mul_le _ _).trans ?_
      calc ‖A j - B j‖ * ‖∏ i ∈ s, A i‖ ≤ (e j * r ^ (e j - 1) * d) * r ^ S :=
            mul_le_mul (hAB j (Finset.mem_insert_self _ _)) hP (norm_nonneg _) (by positivity)
        _ = e j * r ^ (e j + S - 1) * d := by
            rw [← natCast_mul_pow_sub_one_mul_pow]; ring
    have h2 : ‖B j * (∏ i ∈ s, A i - ∏ i ∈ s, B i)‖ ≤ S * r ^ (e j + S - 1) * d := by
      refine (norm_mul_le _ _).trans ?_
      calc ‖B j‖ * ‖∏ i ∈ s, A i - ∏ i ∈ s, B i‖ ≤ r ^ e j * (S * r ^ (S - 1) * d) :=
            mul_le_mul (hB j (Finset.mem_insert_self _ _)) ih' (norm_nonneg _) (by positivity)
        _ = S * r ^ (e j + S - 1) * d := by
            rw [add_comm (e j), ← natCast_mul_pow_sub_one_mul_pow]; ring
    refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    push_cast
    ring

omit [NormedAlgebra ℝ 𝔸] in
/-- `‖xⁿ − yⁿ‖ ≤ n r^{n−1} ‖x − y‖` when `‖x‖, ‖y‖ ≤ r`. -/
theorem norm_pow_sub_pow_le {x y : 𝔸} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ n * r ^ (n - 1) * ‖x - y‖ := by
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have h := norm_prod_sub_prod_le (Finset.range n) (A := fun _ => x) (B := fun _ => y)
    (e := fun _ => 1) hr (norm_nonneg (x - y)) (fun _ _ => by simpa using hx)
    (fun _ _ => by simpa using hy) (fun _ _ => by simp)
  simpa using h

omit [NormedAlgebra ℝ 𝔸] in
/-- **The Lipschitz estimate of a monomial**: `‖v^γ − v'^γ‖ ≤ |γ| r^{|γ|−1} d` when
`‖vᵢ‖, ‖v'ᵢ‖ ≤ r` and `‖vᵢ − v'ᵢ‖ ≤ d`. -/
theorem norm_prod_pow_sub_prod_pow_le {v v' : κ → 𝔸} {r d : ℝ} (hv : ∀ i, ‖v i‖ ≤ r)
    (hv' : ∀ i, ‖v' i‖ ≤ r) (hd : ∀ i, ‖v i - v' i‖ ≤ d) (γ : κ →₀ ℕ) :
    ‖∏ i, v i ^ γ i - ∏ i, v' i ^ γ i‖ ≤ γ.degree * r ^ (γ.degree - 1) * d := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨i₀⟩⟩
  · simp [Finsupp.degree_eq_sum]
  have hr : 0 ≤ r := (norm_nonneg _).trans (hv i₀)
  have hd0 : 0 ≤ d := (norm_nonneg _).trans (hd i₀)
  rw [Finsupp.degree_eq_sum]
  refine norm_prod_sub_prod_le Finset.univ hr hd0
    (fun i _ => (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hv i) _))
    (fun i _ => (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hv' i) _))
    (fun i _ => (norm_pow_sub_pow_le (hv i) (hv' i) _).trans ?_)
  exact mul_le_mul_of_nonneg_left (hd i) (by positivity)

/-- For `0 ≤ r < r'`, `n r^{n−1} ≤ C r'^n` for some `C` and every `n`. -/
theorem exists_natCast_mul_pow_sub_one_le {r r' : ℝ} (hr : 0 ≤ r) (hrr' : r < r') :
    ∃ C, ∀ n : ℕ, (n : ℝ) * r ^ (n - 1) ≤ C * r' ^ n := by
  have hr' : 0 < r' := hr.trans_lt hrr'
  set q := r / r'
  have hq0 : 0 ≤ q := div_nonneg hr hr'.le
  have hq1 : q < 1 := (div_lt_one hr').2 hrr'
  have hs : Summable fun k : ℕ => ((k : ℝ) ^ 1 * q ^ k + q ^ k) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hq0])).add
      (summable_geometric_of_lt_one hq0 hq1)
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) ^ 1 * q ^ k + q ^ k := fun k =>
    add_nonneg (mul_nonneg (by positivity) (pow_nonneg hq0 _)) (pow_nonneg hq0 _)
  refine ⟨(∑' k : ℕ, ((k : ℝ) ^ 1 * q ^ k + q ^ k)) / r', fun n => ?_⟩
  rcases n with _ | k
  · simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one]
    exact div_nonneg (tsum_nonneg hnn) hr'.le
  · have hle := hs.le_tsum k fun j _ => hnn j
    have hrq : r = q * r' := by rw [div_mul_cancel₀ _ hr'.ne']
    rw [Nat.add_sub_cancel, hrq, mul_pow, div_mul_eq_mul_div, le_div_iff₀ hr', pow_succ]
    push_cast
    have : ((k : ℝ) + 1) * q ^ k ≤ ∑' k : ℕ, ((k : ℝ) ^ 1 * q ^ k + q ^ k) := by
      simpa [add_mul] using hle
    calc ((k : ℝ) + 1) * (q ^ k * r' ^ k) * r' = (((k : ℝ) + 1) * q ^ k) * (r' ^ k * r') := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)

omit [Fintype κ] in

/-- **The derived series converges inside the radius**: if `∑_γ |a_γ| r'^{|γ|}` converges for every
`0 ≤ r' < R`, then so does `∑_γ |a_γ| |γ| r^{|γ|−1}` for `0 ≤ r < R`. -/
theorem summable_degree_mul_pow {a : (κ →₀ ℕ) → ℝ} {R r : ℝ}
    (ha : ∀ r', 0 ≤ r' → r' < R → Summable fun γ => |a γ| * r' ^ γ.degree) (hr : 0 ≤ r)
    (hrR : r < R) : Summable fun γ : κ →₀ ℕ => |a γ| * γ.degree * r ^ (γ.degree - 1) := by
  obtain ⟨C, hC⟩ := exists_natCast_mul_pow_sub_one_le hr (by linarith : r < (r + R) / 2)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun γ => ?_)
    ((ha ((r + R) / 2) (by linarith) (by linarith)).mul_left C)
  rw [mul_assoc]
  calc |a γ| * ((γ.degree : ℝ) * r ^ (γ.degree - 1)) ≤ |a γ| * (C * ((r + R) / 2) ^ γ.degree) :=
        mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
    _ = C * (|a γ| * ((r + R) / 2) ^ γ.degree) := by ring

/-- **The Lipschitz estimate**: `‖a⟦v⟧ − a⟦v'⟧‖ ≤ (∑_γ |a_γ| |γ| r^{|γ|−1}) d` when
`‖vᵢ‖, ‖v'ᵢ‖ ≤ r` and `‖vᵢ − v'ᵢ‖ ≤ d`. -/
theorem norm_psAeval_sub_le [CompleteSpace 𝔸] {a : (κ →₀ ℕ) → ℝ} {v v' : κ → 𝔸} {r d : ℝ}
    (ha : Summable fun γ => |a γ| * r ^ γ.degree)
    (ha' : Summable fun γ : κ →₀ ℕ => |a γ| * γ.degree * r ^ (γ.degree - 1))
    (hv : ∀ i, ‖v i‖ ≤ r) (hv' : ∀ i, ‖v' i‖ ≤ r) (hd : ∀ i, ‖v i - v' i‖ ≤ d) :
    ‖psAeval a v - psAeval a v'‖ ≤ (∑' γ : κ →₀ ℕ, |a γ| * γ.degree * r ^ (γ.degree - 1)) * d := by
  have h1 := (summable_norm_psAeval ha hv).of_norm
  have h2 := (summable_norm_psAeval ha hv').of_norm
  have hb : ∀ γ : κ →₀ ℕ, ‖a γ • ∏ i, v i ^ γ i - a γ • ∏ i, v' i ^ γ i‖ ≤
      |a γ| * γ.degree * r ^ (γ.degree - 1) * d := fun γ => by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← mul_assoc]
    exact norm_prod_pow_sub_prod_pow_le hv hv' hd γ
  have hsn : Summable fun γ => ‖a γ • ∏ i, v i ^ γ i - a γ • ∏ i, v' i ^ γ i‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb (ha'.mul_right d)
  rw [psAeval, psAeval, ← h1.tsum_sub h2, ← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum hb (ha'.mul_right d))

/-- **Evaluation commutes with continuous algebra homomorphisms**: `φ(a⟦v⟧) = a⟦φ ∘ v⟧`. -/
theorem map_psAeval {𝔹 : Type*} [NormedCommRing 𝔹] [NormedAlgebra ℝ 𝔹]
    [CompleteSpace 𝔸] {a : (κ →₀ ℕ) → ℝ} {v : κ → 𝔸} {r : ℝ} (φ : 𝔸 →A[ℝ] 𝔹)
    (ha : Summable fun γ => |a γ| * r ^ γ.degree) (hv : ∀ i, ‖v i‖ ≤ r) :
    φ (psAeval a v) = psAeval a fun i => φ (v i) := by
  rw [psAeval, (summable_norm_psAeval ha hv).of_norm.map_tsum φ φ.continuous, psAeval]
  congr 1
  funext γ
  rw [map_smul, map_prod]
  simp only [map_pow]

/-- In `ℝ`, `a⟦y⟧ = ∑_γ a_γ ∏ᵢ yᵢ^{γᵢ}`. -/
theorem psAeval_real (a : (κ →₀ ℕ) → ℝ) (y : κ → ℝ) :
    psAeval a y = ∑' γ, a γ * ∏ i, y i ^ γ i := rfl

end ClassicalAnalysis
