/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.RingTheory.Binomial
public import Mathlib.Data.Nat.Choose.Cast

/-!
# The generalized Laguerre polynomials: recurrence and orthogonality

For real `α` the generalized Laguerre polynomial `L_n^α` (`generalizedLaguerre`) is
`∑_{k ≤ n} (−1)ᵏ C(n + α, n − k) xᵏ/k!` with the binomial coefficient `C(N, k) = N(N − 1)⋯(N − k + 1)/k!`
of a real `N` (`Ring.choose`; `generalizedLaguerre_eq_sum_choose`), [BDeSS05, (expr_Lag)] after
Magnus, Oberhettinger and Soni. The classical facts the paper uses ([BDeSS05, §§4–5]):

* the contiguous relations `L_{n+1}^{α+1} − L_n^{α+1} = L_{n+1}^α` (Pascal's rule) and
  `x L_n^{α+1} = (n + α + 1) L_n^α − (n + 1) L_{n+1}^α` (the absorption identity)
  (`generalizedLaguerre_succ_sub`, `X_mul_generalizedLaguerre_add_one`);
* the three-term recurrence `n L_n^α = (2n + α − 1 − x) L_{n−1}^α − (n + α − 1) L_{n−2}^α`
  (`generalizedLaguerre_recurrence`);
* for `α > −1`, **the orthogonality relation**
  `∫₀^∞ e^{−x} x^α L_n^α(x) L_k^α(x) dx = Γ(α + 1) C(n + α, n) δ_{nk}` (`integral_laguerre_mul_laguerre`).

The orthogonality is computed: with `∫₀^∞ e^{−x} x^{α+j} dx = Γ(α + j + 1)`,
`∫₀^∞ e^{−x} x^α xʲ L_n^α(x) dx = Γ(n + α + 1)/n! · ∑ᵢ (−1)ⁱ C(n, i) Qⱼ(i)` with
`Qⱼ(i) = (α + i + 1)⋯(α + i + j)` a monic polynomial of degree `j` in `i`, and the alternating sum is
`(−1)ⁿ Δⁿ Qⱼ(0)`, `0` for `j < n` and `(−1)ⁿ n!` for `j = n` (mathlib's forward differences,
`Polynomial.fwdDiff_iter_eq_zero_of_degree_lt`, `Polynomial.fwdDiff_iter_degree_eq_factorial`).

The Laguerre form of the Clifford–Hermite polynomials (`CKSmooth/HermiteGenerating.lean`) uses
`generalizedLaguerre` from here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset MeasureTheory Set

namespace ClassicalAnalysis

/-- **The generalized Laguerre polynomial** `L_p^α(t) = ∑_{i ≤ p} (−1)ⁱ C(p + α, p − i) tⁱ/i!`, with
`C(p + α, p − i) = ∏_{i ≤ l < p}(α + l + 1)/(p − i)!` for real `α`. -/
def generalizedLaguerre (α : ℝ) (p : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (p + 1), Polynomial.C ((-1) ^ i * (∏ l ∈ Finset.Ico i p, (α + l + 1)) /
    ((p - i).factorial * i.factorial)) * Polynomial.X ^ i

/-! ### The coefficients -/

/-- `C(N, k) = N(N − 1)⋯(N − k + 1)/k!` for real `N`. -/
theorem ringChoose_eq_prod (N : ℝ) (k : ℕ) :
    Ring.choose N k = (∏ j ∈ range k, (N - j)) / k.factorial := by
  rw [Ring.choose_eq_smul, ← aeval_eq_smeval, aeval_def, ← eval_map, descPochhammer_map,
    descPochhammer_eval_eq_prod_range, smul_eq_mul]
  field_simp

/-- Absorption: `(k + 1) C(N + 1, k + 1) = (N + 1) C(N, k)`. -/
theorem ringChoose_succ_succ_mul (N : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose (N + 1) (k + 1) = (N + 1) * Ring.choose N k := by
  rw [ringChoose_eq_prod, ringChoose_eq_prod, prod_range_succ', Nat.factorial_succ]
  have h : ∏ j ∈ range k, (N + 1 - ((j + 1 : ℕ) : ℝ)) = ∏ j ∈ range k, (N - j) :=
    prod_congr rfl fun j _ => by push_cast; ring
  rw [h]
  push_cast
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The ascending product of the definition is the descending one of `C(p + α, p − i)`. -/
theorem prod_Ico_add_one_eq_prod_range (α : ℝ) {i p : ℕ} (h : i ≤ p) :
    ∏ l ∈ Ico i p, (α + l + 1) = ∏ j ∈ range (p - i), ((p : ℝ) + α - j) := by
  rw [prod_Ico_eq_prod_range, ← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [show i + (p - i - 1 - j) = p - (j + 1) by omega, Nat.cast_sub (by omega)]
  push_cast
  ring

theorem coeff_generalizedLaguerre (α : ℝ) (p i : ℕ) :
    (generalizedLaguerre α p).coeff i =
      if i ≤ p then (-1) ^ i * Ring.choose ((p : ℝ) + α) (p - i) / i.factorial else 0 := by
  rw [generalizedLaguerre, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  by_cases hi : i ≤ p
  · rw [ite_eq_left hi, ite_eq_left hi, prod_Ico_add_one_eq_prod_range α hi, ringChoose_eq_prod]
    field_simp
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- **[BDeSS05, (expr_Lag)]**: `L_n^α(x) = ∑_{k ≤ n} (−1)ᵏ C(n + α, n − k) xᵏ/k!`. -/
theorem generalizedLaguerre_eq_sum_choose (α : ℝ) (p : ℕ) :
    generalizedLaguerre α p = ∑ k ∈ range (p + 1),
      C ((-1) ^ k * Ring.choose ((p : ℝ) + α) (p - k) / k.factorial) * X ^ k := by
  ext i
  rw [coeff_generalizedLaguerre, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]

@[simp]
theorem generalizedLaguerre_zero (α : ℝ) : generalizedLaguerre α 0 = 1 := by
  simp [generalizedLaguerre]

/-! ### The contiguous relations and the recurrence -/

/-- **`L_{p+1}^{α+1} − L_p^{α+1} = L_{p+1}^α`**: Pascal's rule `C(N + 1, k + 1) = C(N, k) + C(N, k + 1)`. -/
theorem generalizedLaguerre_succ_sub (α : ℝ) (p : ℕ) :
    generalizedLaguerre (α + 1) (p + 1) - generalizedLaguerre (α + 1) p =
      generalizedLaguerre α (p + 1) := by
  ext i
  rw [coeff_sub, coeff_generalizedLaguerre, coeff_generalizedLaguerre, coeff_generalizedLaguerre]
  rcases lt_trichotomy i (p + 1) with hi | rfl | hi
  · rw [ite_eq_left hi.le, ite_eq_left (by omega), ite_eq_left hi.le]
    obtain ⟨k, hk⟩ : ∃ k, p - i = k := ⟨_, rfl⟩
    have h1 : p + 1 - i = k + 1 := by omega
    have e1 : ((p + 1 : ℕ) : ℝ) + (α + 1) = ((p : ℝ) + α + 1) + 1 := by push_cast; ring
    have e2 : ((p : ℕ) : ℝ) + (α + 1) = (p : ℝ) + α + 1 := by ring
    have e3 : ((p + 1 : ℕ) : ℝ) + α = (p : ℝ) + α + 1 := by push_cast; ring
    rw [h1, hk, e1, e2, e3, Ring.choose_succ_succ]
    ring
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]

/-- **`x L_p^{α+1} = (p + α + 1) L_p^α − (p + 1) L_{p+1}^α`**: the absorption identity. -/
theorem X_mul_generalizedLaguerre_add_one (α : ℝ) (p : ℕ) :
    X * generalizedLaguerre (α + 1) p =
      C ((p : ℝ) + α + 1) * generalizedLaguerre α p -
        C ((p : ℝ) + 1) * generalizedLaguerre α (p + 1) := by
  ext i
  rw [coeff_sub, coeff_C_mul, coeff_C_mul]
  rcases i with _ | j
  · rw [coeff_X_mul_zero, coeff_generalizedLaguerre, coeff_generalizedLaguerre, ite_eq_left (by omega),
      ite_eq_left (by omega)]
    have h := ringChoose_succ_succ_mul ((p : ℝ) + α) p
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [show ((p + 1 : ℕ) : ℝ) + α = (p : ℝ) + α + 1 by push_cast; ring]
    linear_combination h
  · rw [coeff_X_mul, coeff_generalizedLaguerre, coeff_generalizedLaguerre,
      coeff_generalizedLaguerre]
    rcases lt_trichotomy j p with hj | rfl | hj
    · rw [ite_eq_left hj.le, ite_eq_left (by omega), ite_eq_left (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, p - (j + 1) = k := ⟨_, rfl⟩
      have h1 : p - j = k + 1 := by omega
      have h2 : p + 1 - (j + 1) = k + 1 := by omega
      have hkj : (k : ℝ) + 1 = (p : ℝ) - j := by
        have : k + 1 + j = p := by omega
        rw [← this]; push_cast; ring
      rw [h1, hk, h2, show ((p : ℕ) : ℝ) + (α + 1) = ((p : ℝ) + α) + 1 by ring,
        show ((p + 1 : ℕ) : ℝ) + α = ((p : ℝ) + α) + 1 by push_cast; ring]
      have h := ringChoose_succ_succ_mul ((p : ℝ) + α) k
      rw [Nat.factorial_succ]
      push_cast
      have hf : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      rw [hkj] at h
      linear_combination (-(-1 : ℝ) ^ j) * h
    · rw [ite_eq_left le_rfl, ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self,
        Nat.sub_self, Ring.choose_zero_right, Ring.choose_zero_right, Nat.factorial_succ]
      push_cast
      have hf : (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      ring

/-- **The three-term recurrence** [BDeSS05, §5]:
`(p + 2) L_{p+2}^α = (2p + 3 + α − x) L_{p+1}^α − (p + 1 + α) L_p^α`, that is
`n L_n^α = (2n + α − 1 − x) L_{n−1}^α − (n + α − 1) L_{n−2}^α` for `n = p + 2`. -/
theorem generalizedLaguerre_recurrence (α : ℝ) (p : ℕ) :
    C ((p : ℝ) + 2) * generalizedLaguerre α (p + 2) =
      (C (2 * (p : ℝ) + 3 + α) - X) * generalizedLaguerre α (p + 1) -
        C ((p : ℝ) + 1 + α) * generalizedLaguerre α p := by
  have hA := congrArg (X * ·) (generalizedLaguerre_succ_sub α p)
  have hB1 := X_mul_generalizedLaguerre_add_one α (p + 1)
  have hB0 := X_mul_generalizedLaguerre_add_one α p
  simp only [mul_sub] at hA
  have e1 : C (((p + 1 : ℕ) : ℝ) + α + 1) = C ((p : ℝ) + 1 + α) + 1 := by
    rw [← C_1, ← C_add]; congr 1; push_cast; ring
  have e2 : C (((p + 1 : ℕ) : ℝ) + 1) = C ((p : ℝ) + 2) := by congr 1; push_cast; ring
  have e3 : C (2 * (p : ℝ) + 3 + α) = C ((p : ℝ) + 1 + α) + 1 + C ((p : ℝ) + 1) := by
    rw [← C_1, ← C_add, ← C_add]; congr 1; ring
  have e4 : C ((p : ℝ) + α + 1) = C ((p : ℝ) + 1 + α) := by congr 1; ring
  rw [e1, e2] at hB1
  rw [e4] at hB0
  rw [e3]
  linear_combination hB1 - hA - hB0

/-! ### Orthogonality -/

/-- `Γ(s + j) = Γ(s) s (s + 1) ⋯ (s + j − 1)` for `s > 0`. -/
theorem gamma_add_nat_eq_mul_prod {s : ℝ} (hs : 0 < s) (j : ℕ) :
    Real.Gamma (s + j) = Real.Gamma s * ∏ l ∈ range j, (s + l) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ, ← add_assoc,
      Real.Gamma_add_one (by positivity : s + j ≠ 0)]
    ring

/-- The Laguerre weight times a power: `∫₀^∞ x^α e^{−x} xʲ dx = Γ(α + j + 1)`, `α > −1`. -/
theorem integral_rpow_mul_exp_neg_mul_pow {α : ℝ} (hα : -1 < α) (j : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-t) * t ^ j = Real.Gamma (α + j + 1) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [Real.Gamma_eq_integral (by linarith)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht : 0 < t := ht
  rw [show α + j + 1 - 1 = α + j by ring, Real.rpow_add ht, Real.rpow_natCast]
  ring

theorem integrableOn_rpow_mul_exp_neg_mul_pow {α : ℝ} (hα : -1 < α) (j : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-t) * t ^ j) (Ioi 0) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine (Real.GammaIntegral_convergent (s := α + j + 1) (by linarith)).congr_fun
    (fun t ht => ?_) measurableSet_Ioi
  have ht : 0 < t := ht
  dsimp only
  rw [show α + j + 1 - 1 = α + j by ring, Real.rpow_add ht, Real.rpow_natCast]
  ring

/-- The Laguerre weight times any polynomial is integrable on `(0, ∞)`, `α > −1`. -/
theorem integrableOn_rpow_mul_exp_neg_mul_eval {α : ℝ} (hα : -1 < α) (P : ℝ[X]) :
    IntegrableOn (fun t : ℝ => t ^ α * Real.exp (-t) * P.eval t) (Ioi 0) := by
  have h : (fun t : ℝ => t ^ α * Real.exp (-t) * P.eval t) = fun t =>
      ∑ i ∈ range (P.natDegree + 1), P.coeff i * (t ^ α * Real.exp (-t) * t ^ i) := by
    funext t
    rw [eval_eq_sum_range, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h]
  exact integrable_finsetSum _ fun i _ => (integrableOn_rpow_mul_exp_neg_mul_pow hα i).const_mul _

/-- `∫₀^∞ x^α e^{−x} P(x) dx = ∑ⱼ pⱼ Γ(α + j + 1)` for a polynomial `P = ∑ pⱼ xʲ`, `α > −1`. -/
theorem integral_rpow_mul_exp_neg_mul_eval {α : ℝ} (hα : -1 < α) (P : ℝ[X]) :
    ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-t) * P.eval t =
      ∑ i ∈ range (P.natDegree + 1), P.coeff i * Real.Gamma (α + i + 1) := by
  have h : (fun t : ℝ => t ^ α * Real.exp (-t) * P.eval t) = fun t =>
      ∑ i ∈ range (P.natDegree + 1), P.coeff i * (t ^ α * Real.exp (-t) * t ^ i) := by
    funext t
    rw [eval_eq_sum_range, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h, integral_finsetSum _ fun i _ =>
    (integrableOn_rpow_mul_exp_neg_mul_pow hα i).const_mul _]
  exact sum_congr rfl fun i _ => by
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_pow hα]

/-- `Qⱼ = (X + α + 1)(X + α + 2)⋯(X + α + j)`. -/
def laguerreMomentPoly (α : ℝ) (j : ℕ) : ℝ[X] :=
  ∏ l ∈ range j, (X + C (α + 1 + l))

theorem laguerreMomentPoly_monic (α : ℝ) (j : ℕ) : (laguerreMomentPoly α j).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _

theorem natDegree_laguerreMomentPoly (α : ℝ) (j : ℕ) : (laguerreMomentPoly α j).natDegree = j := by
  rw [laguerreMomentPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, sum_const, card_range, smul_eq_mul, mul_one]

/-- `∑_{i ≤ n} (−1)ⁱ C(n, i) Qⱼ(i) = 0` for `j < n`, and `(−1)ⁿ n!` for `j = n`. -/
theorem sum_neg_one_pow_choose_mul_laguerreMomentPoly (α : ℝ) (n j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * n.choose i * (laguerreMomentPoly α j).eval (i : ℝ) =
      if j = n then (-1 : ℝ) ^ n * n.factorial else 0 := by
  have hΔ := fwdDiff_iter_eq_sum_shift (h := (1 : ℝ)) (laguerreMomentPoly α j).eval n 0
  simp only [zero_add, nsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, zsmul_eq_mul] at hΔ
  have hs : ∑ i ∈ range (n + 1), (-1 : ℝ) ^ i * n.choose i * (laguerreMomentPoly α j).eval (i : ℝ) =
      (-1) ^ n * (fwdDiff 1)^[n] (laguerreMomentPoly α j).eval 0 := by
    rw [hΔ, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have : (-1 : ℝ) ^ n * (-1) ^ (n - i) = (-1) ^ i := by
      rw [← pow_add, show n + (n - i) = i + 2 * (n - i) by omega, pow_add, pow_mul]
      norm_num
    rw [← this]
    ring
  rw [hs]
  split_ifs with h
  · subst h
    have hd := (laguerreMomentPoly α j).fwdDiff_iter_degree_eq_factorial
    rw [natDegree_laguerreMomentPoly, (laguerreMomentPoly_monic α j).leadingCoeff, one_smul] at hd
    rw [hd]
    simp
  · rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by
      rw [natDegree_laguerreMomentPoly]; omega)]
    simp

/-- `∏_{i ≤ l < p} (α + l + 1) Γ(α + i + 1) = Γ(α + p + 1)`. -/
theorem prod_Ico_mul_gamma {α : ℝ} (hα : -1 < α) {i p : ℕ} (h : i ≤ p) :
    (∏ l ∈ Ico i p, (α + l + 1)) * Real.Gamma (α + i + 1) = Real.Gamma (α + p + 1) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  rw [prod_Ico_eq_prod_range, mul_comm,
    show α + p + 1 = (α + i + 1) + ((p - i : ℕ) : ℝ) by rw [Nat.cast_sub h]; ring,
    gamma_add_nat_eq_mul_prod (by linarith)]
  congr 1
  exact prod_congr rfl fun l _ => by push_cast; ring

/-- **The moments of `L_n^α`**: `∫₀^∞ x^α e^{−x} xʲ L_n^α(x) dx = 0` for `j < n`, and
`(−1)ⁿ Γ(n + α + 1)` for `j = n`, `α > −1`. -/
theorem integral_pow_mul_generalizedLaguerre {α : ℝ} (hα : -1 < α) (n j : ℕ) (hj : j ≤ n) :
    ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-t) * (X ^ j * generalizedLaguerre α n).eval t =
      if j = n then (-1) ^ n * Real.Gamma (α + n + 1) else 0 := by
  have hP : X ^ j * generalizedLaguerre α n = ∑ i ∈ range (n + 1),
      C ((-1) ^ i * (∏ l ∈ Ico i n, (α + l + 1)) / ((n - i).factorial * i.factorial)) *
        X ^ (i + j) := by
    rw [generalizedLaguerre, mul_sum]
    exact sum_congr rfl fun i _ => by rw [pow_add]; ring
  have hev : ∀ t : ℝ, (X ^ j * generalizedLaguerre α n).eval t = ∑ i ∈ range (n + 1),
      ((-1) ^ i * (∏ l ∈ Ico i n, (α + l + 1)) / ((n - i).factorial * i.factorial)) * t ^ (i + j) := by
    intro t
    rw [hP, eval_finsetSum]
    simp
  simp_rw [hev, mul_sum]
  rw [integral_finsetSum _ fun i _ => by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      (integrableOn_rpow_mul_exp_neg_mul_pow hα (i + j)).const_mul
        ((-1) ^ i * (∏ l ∈ Ico i n, (α + l + 1)) / ((n - i).factorial * i.factorial))]
  have hterm : ∀ i ∈ range (n + 1),
      ∫ t in Ioi (0 : ℝ), t ^ α * Real.exp (-t) *
          (((-1) ^ i * (∏ l ∈ Ico i n, (α + l + 1)) / ((n - i).factorial * i.factorial)) *
            t ^ (i + j)) =
        Real.Gamma (α + n + 1) / n.factorial *
          ((-1 : ℝ) ^ i * n.choose i * (laguerreMomentPoly α j).eval (i : ℝ)) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have e : ∀ t : ℝ, t ^ α * Real.exp (-t) *
        (((-1) ^ i * (∏ l ∈ Ico i n, (α + l + 1)) / ((n - i).factorial * i.factorial)) *
          t ^ (i + j)) =
        ((-1) ^ i * (∏ l ∈ Ico i n, (α + l + 1)) / ((n - i).factorial * i.factorial)) *
          (t ^ α * Real.exp (-t) * t ^ (i + j)) := fun t => by ring
    simp_rw [e]
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_pow hα,
      show α + ((i + j : ℕ) : ℝ) + 1 = (α + i + 1) + j by push_cast; ring,
      gamma_add_nat_eq_mul_prod (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]),
      ← prod_Ico_mul_gamma hα hi', Nat.cast_choose ℝ hi', laguerreMomentPoly, eval_prod]
    simp only [eval_add, eval_X, eval_C]
    have hf1 : ((n - i).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : (i.factorial : ℝ) ≠ 0 := by positivity
    have hf3 : (n.factorial : ℝ) ≠ 0 := by positivity
    have hq : ∏ l ∈ range j, (α + i + 1 + l) = ∏ l ∈ range j, ((i : ℝ) + (α + 1 + l)) :=
      prod_congr rfl fun l _ => by ring
    rw [hq]
    field_simp
  rw [sum_congr rfl hterm, ← mul_sum, sum_neg_one_pow_choose_mul_laguerreMomentPoly α n j hj]
  split_ifs with h
  · have hf3 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  · simp

/-- **The orthogonality of the generalized Laguerre polynomials**, `α > −1`:
`∫₀^∞ e^{−x} x^α L_n^α(x) L_k^α(x) dx = Γ(α + 1) C(n + α, n) δ_{nk}`. -/
theorem integral_laguerre_mul_laguerre {α : ℝ} (hα : -1 < α) (n k : ℕ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t *
        (generalizedLaguerre α k).eval t =
      if n = k then Real.Gamma (α + 1) * Ring.choose ((n : ℝ) + α) n else 0 := by
  -- reduce to `k ≤ n` by symmetry
  have key : ∀ n k : ℕ, k ≤ n →
      ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t *
          (generalizedLaguerre α k).eval t =
        if n = k then Real.Gamma (α + 1) * Ring.choose ((n : ℝ) + α) n else 0 := by
    intro n k hkn
    have hL : generalizedLaguerre α k = ∑ j ∈ range (k + 1),
        C ((generalizedLaguerre α k).coeff j) * X ^ j := by
      conv_lhs => rw [(generalizedLaguerre α k).as_sum_range_C_mul_X_pow]
      have hd : (generalizedLaguerre α k).natDegree ≤ k := by
        rw [generalizedLaguerre]
        refine (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
        exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hi))
      refine sum_subset (fun i hi => mem_range.2 ((mem_range.1 hi).trans_le (by omega)))
        fun i _ hi => ?_
      rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega), C_0, zero_mul]
    have hev : ∀ t : ℝ, Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t *
        (generalizedLaguerre α k).eval t = ∑ j ∈ range (k + 1),
          (generalizedLaguerre α k).coeff j *
            (t ^ α * Real.exp (-t) * (X ^ j * generalizedLaguerre α n).eval t) := by
      intro t
      conv_lhs => rw [hL]
      rw [eval_finsetSum, mul_sum]
      exact sum_congr rfl fun j _ => by simp only [eval_mul, eval_C, eval_pow, eval_X]; ring
    simp_rw [hev]
    rw [integral_finsetSum _ fun j _ =>
      (integrableOn_rpow_mul_exp_neg_mul_eval hα _).const_mul _]
    simp_rw [integral_const_mul]
    rw [sum_congr rfl fun j hj => by
      rw [integral_pow_mul_generalizedLaguerre hα n j
        ((Nat.lt_succ_iff.1 (mem_range.1 hj)).trans hkn)]]
    by_cases hnk : n = k
    · subst hnk
      rw [sum_eq_single_of_mem n (self_mem_range_succ n) fun j hj hjn => by simp [hjn],
        ite_eq_left rfl, ite_eq_left rfl, coeff_generalizedLaguerre, ite_eq_left le_rfl, Nat.sub_self,
        Ring.choose_zero_right]
      rw [ringChoose_eq_prod, ← prod_Ico_mul_gamma hα (Nat.zero_le n), Nat.cast_zero, add_zero,
        prod_Ico_eq_prod_range, Nat.sub_zero, ← prod_range_reflect]
      have hq : ∏ j ∈ range n, ((n : ℝ) + α - j) = ∏ j ∈ range n, (α + ((0 + (n - 1 - j) : ℕ) : ℝ) + 1) :=
        prod_congr rfl fun j hj => by
          have := mem_range.1 hj
          rw [zero_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          push_cast; ring
      rw [hq]
      have hf : (n.factorial : ℝ) ≠ 0 := by positivity
      have h1 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linear_combination (Real.Gamma (α + 1) *
        ∏ x ∈ range n, (α + ((0 + (n - 1 - x) : ℕ) : ℝ) + 1)) * h1
    · rw [ite_eq_right hnk]
      exact sum_eq_zero fun j hj => by
        rw [ite_eq_right (by have := mem_range.1 hj; omega), mul_zero]
  rcases le_total k n with h | h
  · exact key n k h
  · have e := key k n h
    rw [show (fun t : ℝ => Real.exp (-t) * t ^ α * (generalizedLaguerre α n).eval t *
        (generalizedLaguerre α k).eval t) = fun t => Real.exp (-t) * t ^ α *
          (generalizedLaguerre α k).eval t * (generalizedLaguerre α n).eval t from
        funext fun t => by ring, e]
    by_cases hnk : n = k
    · subst hnk; rfl
    · rw [ite_eq_right (Ne.symm hnk), ite_eq_right hnk]

end ClassicalAnalysis
