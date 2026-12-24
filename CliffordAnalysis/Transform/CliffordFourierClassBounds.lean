/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordFourierClassKernel
public import ClassicalAnalysis.SpecialFunctions.BesselRatioCalculus

/-!
# Bounds and temperate growth of the kernels of the class

[DBDS11, Lemma 6.1, p. 26].  With `s = ⟨x, y⟩`, `q = |x ∧ y|²`, the profiles `H^n_μ(s, q)` with all
Bessel orders `μ − ℓ ≥ −1/2` are bounded by `C (1 + |x|)ⁿ (1 + |y|)ⁿ`
(`exists_abs_besselRatioProfile_le`), and `√q H^n_μ` by the same when the orders are `≥ 1/2`
(`exists_sqrt_mul_abs_besselRatioProfile_le`); with `|xⱼyₖ − xₖyⱼ| ≤ |x ∧ y|`
(`abs_coord_wedge_le_sqrt_wedgeNormSq`, Lagrange's identity `two_mul_wedgeNormSq_eq_sum`) this is
Lemma 6.1 for the kernels `K^i_{+,m}` of (4.6) and (5.3) (`lemma_6_1_even`, `lemma_6_1_odd`).
The kernels are smooth with polynomially bounded derivatives (`hasTemperateGrowth_cfClassKernelOf`,
`hasTemperateGrowth_cfClassKernelEven`, `hasTemperateGrowth_cfClassKernelOdd`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Finset
open scoped RealInnerProductSpace ComplexConjugate Nat

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## Temperate growth -/

/-- `(x, y) ↦ H^n_μ(⟨x, y⟩, |x ∧ y|²)` has temperate growth when `μ − n/2 ≥ −1/2`. -/
theorem hasTemperateGrowth_besselRatioProfile_comp {n : ℕ} {μ : ℝ}
    (hμ : -1 / 2 ≤ μ - ((n / 2 : ℕ) : ℝ)) :
    (fun p : E × E => besselRatioProfile n μ ⟪p.1, p.2⟫ (wedgeNormSq p.1
        p.2)).HasTemperateGrowth := by
  unfold besselRatioProfile
  refine Function.HasTemperateGrowth.sum fun l hl => ?_
  have hl' : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
  have hB := hasTemperateGrowth_normalizedBessel_comp (ν := μ - l) (by linarith)
    (hasTemperateGrowth_wedgeNormSq (m := m)) (fun p : E × E => wedgeNormSq_nonneg p.1 p.2)
  have hs := (hasTemperateGrowth_inner_prod : (fun p : E × E => ⟪p.1, p.2⟫).HasTemperateGrowth).pow
    (n - 2 * l)
  have h := ((Function.HasTemperateGrowth.const
    ((n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ)))).mul hs).mul
      ((Function.HasTemperateGrowth.const ((2 : ℝ) ^ (-(μ - l)))).mul hB)
  convert h using 1
  funext p
  simp [besselRatio, mul_assoc]

/-- **The kernels are smooth with polynomially bounded derivatives**, when every order `ν − ℓ`,
`ℓ ≤ i/2`, is `≥ −1/2`. -/
theorem hasTemperateGrowth_cfClassKernelOf (a b : ℂ) {i : ℕ} {ν : ℝ}
    (hi : -1 / 2 ≤ ν - ((i / 2 : ℕ) : ℝ)) :
    (cfClassKernelOf (m := m) a b i ν).HasTemperateGrowth := by
  have hi1 : -1 / 2 ≤ ν - (((i - 1) / 2 : ℕ) : ℝ) := by
    have : (((i - 1) / 2 : ℕ) : ℝ) ≤ ((i / 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_le_div_right (Nat.sub_le i 1)
    linarith
  have hT := hasTemperateGrowth_besselRatioProfile_comp (m := m) hi1
  have hH := hasTemperateGrowth_besselRatioProfile_comp (m := m) hi
  have hG := hasTemperateGrowth_besselRatioProfile_comp (m := m) (μ := ν + 1) (n := i) (by linarith)
  have hc := Complex.hasTemperateGrowth_ofReal
  have h1 := ((((Function.HasTemperateGrowth.const a).mul (hc.comp
      ((Function.HasTemperateGrowth.const (-(i : ℝ))).mul hT))).add
    ((Function.HasTemperateGrowth.const b).mul (hc.comp hH))).smul
      (Function.HasTemperateGrowth.const (cliffordC m 1))).add
    (((Function.HasTemperateGrowth.const a).mul (hc.comp hG)).smul
      (hasTemperateGrowth_bilinear_prod (euclideanWedgeCL m)))
  convert h1 using 1
  funext p
  simp [cfClassKernelOf, euclideanWedgeCL_apply]

theorem neg_half_le_of_le_sub_two {m i : ℕ} (hm : 2 ≤ m) (hi : i ≤ m - 2) :
    -1 / 2 ≤ ((m : ℝ) - 3) / 2 - ((i / 2 : ℕ) : ℝ) := by
  have h : 2 * (i / 2) ≤ m - 2 := (Nat.mul_div_le i 2).trans hi
  have h' : (2 : ℝ) * ((i / 2 : ℕ) : ℝ) ≤ (m : ℝ) - 2 := by
    have := (Nat.cast_le (α := ℝ)).2 h; push_cast [Nat.cast_sub hm] at this; linarith
  linarith

variable (m) in
/-- **`K^i_{+,m}` of (4.6) has temperate growth**, `m ≥ 2`, `i ≤ m − 2`. -/
theorem hasTemperateGrowth_cfClassKernelEven (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) :
    (cfClassKernelEven m i).HasTemperateGrowth :=
  hasTemperateGrowth_cfClassKernelOf _ _ (neg_half_le_of_le_sub_two hm hi)

variable (m) in
/-- **`K^i_{+,m}` of (5.3) has temperate growth**, `m ≥ 2`, `i ≤ m − 2`, every `e_i ∈ ℂ`. -/
theorem hasTemperateGrowth_cfClassKernelOdd (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) :
    (cfClassKernelOdd m i e).HasTemperateGrowth :=
  hasTemperateGrowth_cfClassKernelOf _ _ (neg_half_le_of_le_sub_two hm hi)

/-! ## Lemma 6.1 -/

/-- `|H^n_μ(s, q)| ≤ C (1 + |s|)ⁿ` on `q ≥ 0` when `μ − n/2 ≥ −1/2`. -/
theorem exists_abs_besselRatioProfile_le {n : ℕ} {μ : ℝ} (hμ : -1 / 2 ≤ μ - ((n / 2 : ℕ) : ℝ)) :
    ∃ C, ∀ s q, 0 ≤ q → |besselRatioProfile n μ s q| ≤ C * (1 + |s|) ^ n := by
  refine ⟨∑ l ∈ range (n / 2 + 1), |(n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ))| *
      ((2 : ℝ) ^ (-(μ - l)) * (Gamma (μ - l + 1))⁻¹), fun s q hq => ?_⟩
  unfold besselRatioProfile
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ?_)
  have hl' : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
  have hR := abs_besselRatio_le (μ := μ - l) (by linarith) hq
  have hs : |s| ^ (n - 2 * l) ≤ (1 + |s|) ^ n :=
    (pow_le_pow_left₀ (abs_nonneg s) (by linarith [abs_nonneg s]) _).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg s]) (Nat.sub_le n _))
  rw [abs_mul, abs_mul, abs_pow]
  have h0 : 0 ≤ (2 : ℝ) ^ (-(μ - l)) * (Gamma (μ - l + 1))⁻¹ :=
    (abs_nonneg _).trans hR
  calc |(n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ))| * |s| ^ (n - 2 * l) *
        |besselRatio (μ - l) q|
      ≤ |(n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ))| * (1 + |s|) ^ n *
        ((2 : ℝ) ^ (-(μ - l)) * (Gamma (μ - l + 1))⁻¹) := by gcongr
    _ = _ := by ring

/-- `√q |H^n_μ(s, q)| ≤ C (1 + |s|)ⁿ` on `q ≥ 0` when `μ − n/2 ≥ 1/2`. -/
theorem exists_sqrt_mul_abs_besselRatioProfile_le {n : ℕ} {μ : ℝ}
    (hμ : 1 / 2 ≤ μ - ((n / 2 : ℕ) : ℝ)) :
    ∃ C, ∀ s q, 0 ≤ q → √q * |besselRatioProfile n μ s q| ≤ C * (1 + |s|) ^ n := by
  refine ⟨∑ l ∈ range (n / 2 + 1), |(n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ))| *
      ((2 : ℝ) ^ (2 - (μ - l)) * (Gamma (μ - l))⁻¹), fun s q hq => ?_⟩
  unfold besselRatioProfile
  rw [sum_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg q)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hl' : (l : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hl)
  have hR := sqrt_mul_abs_besselRatio_le (μ := μ - l) (by linarith) hq
  have hs : |s| ^ (n - 2 * l) ≤ (1 + |s|) ^ n :=
    (pow_le_pow_left₀ (abs_nonneg s) (by linarith [abs_nonneg s]) _).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg s]) (Nat.sub_le n _))
  rw [abs_mul, abs_mul, abs_pow]
  calc √q * (|(n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ))| * |s| ^ (n - 2 * l) *
        |besselRatio (μ - l) q|)
      = |(n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ))| * |s| ^ (n - 2 * l) *
        (√q * |besselRatio (μ - l) q|) := by ring
    _ ≤ |(n ! : ℝ) / (2 ^ l * (l ! : ℝ) * ((n - 2 * l) ! : ℝ))| * (1 + |s|) ^ n *
        ((2 : ℝ) ^ (2 - (μ - l)) * (Gamma (μ - l))⁻¹) := by
      gcongr
    _ = _ := by ring

/-- `1 + |⟨x, y⟩| ≤ (1 + |x|)(1 + |y|)`. -/
theorem one_add_abs_inner_le (x y : E) : 1 + |⟪x, y⟫| ≤ (1 + ‖x‖) * (1 + ‖y‖) := by
  have := abs_real_inner_le_norm x y
  nlinarith [norm_nonneg x, norm_nonneg y]

/-- **Lagrange's identity** `2|x ∧ y|² = ∑_{j,k} (xⱼyₖ − xₖyⱼ)²`. -/
theorem two_mul_wedgeNormSq_eq_sum (x y : E) :
    2 * wedgeNormSq x y = ∑ j, ∑ k, (x j * y k - x k * y j) ^ 2 := by
  have hx : ‖x‖ ^ 2 = ∑ j, x j ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hy : ‖y‖ ^ 2 = ∑ j, y j ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hs : ⟪x, y⟫ = ∑ j, x j * y j := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have h : ∀ j k, (x j * y k - x k * y j) ^ 2 =
      x j ^ 2 * y k ^ 2 + x k ^ 2 * y j ^ 2 - 2 * ((x j * y j) * (x k * y k)) := fun j k => by ring
  simp_rw [h, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  rw [← mul_sum, wedgeNormSq, hx, hy, hs]
  ring

/-- **`|xⱼyₖ − xₖyⱼ| ≤ |x ∧ y|`**. -/
theorem abs_coord_wedge_le_sqrt_wedgeNormSq (x y : E) (j k : Fin m) :
    |x j * y k - x k * y j| ≤ √(wedgeNormSq x y) := by
  rw [← Real.sqrt_sq_eq_abs]
  refine Real.sqrt_le_sqrt ?_
  rcases eq_or_ne j k with rfl | hjk
  · simp [wedgeNormSq_nonneg]
  have h := two_mul_wedgeNormSq_eq_sum x y
  have hnn : ∀ a b, 0 ≤ (x a * y b - x b * y a) ^ 2 := fun _ _ => sq_nonneg _
  have h1 : (x j * y k - x k * y j) ^ 2 ≤ ∑ k', (x j * y k' - x k' * y j) ^ 2 :=
    single_le_sum (fun b _ => hnn j b) (mem_univ k)
  have h2 : (x k * y j - x j * y k) ^ 2 ≤ ∑ k', (x k * y k' - x k' * y k) ^ 2 :=
    single_le_sum (fun b _ => hnn k b) (mem_univ j)
  have h3 : ∑ k', (x j * y k' - x k' * y j) ^ 2 + ∑ k', (x k * y k' - x k' * y k) ^ 2 ≤
      ∑ a, ∑ b, (x a * y b - x b * y a) ^ 2 := by
    rw [← sum_pair (f := fun a => ∑ b, (x a * y b - x b * y a) ^ 2) hjk]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun a _ _ => sum_nonneg fun b _ => hnn a b)
  have : (x k * y j - x j * y k) ^ 2 = (x j * y k - x k * y j) ^ 2 := by ring
  linarith

/-- **Lemma 6.1 for `A f̃ + B f̂ + (x ∧ y) A g`**: `f̃ = −i H^{i−1}_ν`, `f̂ = H^i_ν`, `g =
H^i_{ν+1}`,
every order `ν − ℓ ≥ −1/2`: there is `c` with `|A f̃ + B f̂| ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ` and
`|(xⱼyₖ − xₖyⱼ) A g| ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ`. -/
theorem exists_cfClassKernel_bound (A B : ℂ) {i : ℕ} {ν : ℝ}
    (hi : -1 / 2 ≤ ν - ((i / 2 : ℕ) : ℝ)) :
    ∃ c, ∀ x y : E,
      ‖A * ((-(i : ℝ) * besselRatioProfile (i - 1) ν ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ) +
          B * ((besselRatioProfile i ν ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ)‖ ≤
          c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i ∧
      ∀ j k, ‖((x j * y k - x k * y j : ℝ) : ℂ) *
          (A * ((besselRatioProfile i (ν + 1) ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ))‖ ≤
          c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i := by
  have hi1 : -1 / 2 ≤ ν - (((i - 1) / 2 : ℕ) : ℝ) := by
    have : (((i - 1) / 2 : ℕ) : ℝ) ≤ ((i / 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_le_div_right (Nat.sub_le i 1)
    linarith
  obtain ⟨C1, h1⟩ := exists_abs_besselRatioProfile_le hi1
  obtain ⟨C2, h2⟩ := exists_abs_besselRatioProfile_le hi
  obtain ⟨C3, h3⟩ := exists_sqrt_mul_abs_besselRatioProfile_le (μ := ν + 1) (n := i) (by linarith)
  have hC1 : 0 ≤ C1 := by simpa using (abs_nonneg _).trans (h1 0 0 le_rfl)
  have hC2 : 0 ≤ C2 := by simpa using (abs_nonneg _).trans (h2 0 0 le_rfl)
  have hC3 : 0 ≤ C3 := by
    simpa using (mul_nonneg (Real.sqrt_nonneg 0) (abs_nonneg _)).trans (h3 0 0 le_rfl)
  have hc0 : 0 ≤ ‖A‖ * i * C1 + ‖B‖ * C2 + ‖A‖ * C3 :=
    add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) hC1)
      (mul_nonneg (norm_nonneg _) hC2)) (mul_nonneg (norm_nonneg _) hC3)
  refine ⟨‖A‖ * i * C1 + ‖B‖ * C2 + ‖A‖ * C3, fun x y => ?_⟩
  set s := ⟪x, y⟫
  set q := wedgeNormSq x y
  have hq : 0 ≤ q := wedgeNormSq_nonneg x y
  have hS : (1 + |s|) ^ i ≤ (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (one_add_abs_inner_le x y) i
  have hS1 : (1 + |s|) ^ (i - 1) ≤ (1 + |s|) ^ i :=
    pow_le_pow_right₀ (by linarith [abs_nonneg s]) (Nat.sub_le i 1)
  have hP : 0 ≤ (1 + |s|) ^ i := by positivity
  constructor
  · calc _ ≤ ‖A‖ * (i * |besselRatioProfile (i - 1) ν s q|) + ‖B‖ * |besselRatioProfile i ν s q| :=
      by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_mul, abs_neg, Nat.abs_cast]
      _ ≤ ‖A‖ * (i * (C1 * (1 + |s|) ^ i)) + ‖B‖ * (C2 * (1 + |s|) ^ i) := by
          gcongr
          · exact (h1 s q hq).trans (by gcongr)
          · exact h2 s q hq
      _ ≤ (‖A‖ * i * C1 + ‖B‖ * C2 + ‖A‖ * C3) * (1 + |s|) ^ i := by
          nlinarith [mul_nonneg (norm_nonneg A) (mul_nonneg hC3 hP)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hS hc0).trans_eq (by ring)
  · intro j k
    have hm := abs_coord_wedge_le_sqrt_wedgeNormSq x y j k
    calc _ = |x j * y k - x k * y j| * (‖A‖ * |besselRatioProfile i (ν + 1) s q|) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ ≤ ‖A‖ * (√q * |besselRatioProfile i (ν + 1) s q|) := by
          rw [show ‖A‖ * (√q * |besselRatioProfile i (ν + 1) s q|) =
            √q * (‖A‖ * |besselRatioProfile i (ν + 1) s q|) by ring]
          exact mul_le_mul_of_nonneg_right hm (by positivity)
      _ ≤ ‖A‖ * (C3 * (1 + |s|) ^ i) := mul_le_mul_of_nonneg_left (h3 s q hq) (norm_nonneg A)
      _ ≤ (‖A‖ * i * C1 + ‖B‖ * C2 + ‖A‖ * C3) * (1 + |s|) ^ i := by
          have : 0 ≤ (‖A‖ * i * C1 + ‖B‖ * C2) * (1 + |s|) ^ i := by positivity
          nlinarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left hS hc0).trans_eq (by ring)

variable (m) in
/-- **[DBDS11, Lemma 6.1], `m` even**: for `i = 0, …, m − 2` there is `c` with
`|f̃^i_m(s, t) + f̂^i_m(s, t)| ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ` and
`|(xⱼyₖ − xₖyⱼ) g^i_m(s, t)| ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ`, where `f̃^i_m = −√(π/2) i H^{i−1}_ν`,
`f̂^i_m = (−1)^{m/2+i} √(π/2) H^i_ν`, `g^i_m = √(π/2) H^i_{ν+1}`, `ν = (m − 3)/2`. -/
theorem lemma_6_1_even (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) :
    ∃ c, ∀ x y : E,
      |√(π / 2) * (-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) ⟪x, y⟫
          (wedgeNormSq x y)) + (-1) ^ (m / 2 + i) * √(π / 2) *
            besselRatioProfile i (((m : ℝ) - 3) / 2) ⟪x, y⟫ (wedgeNormSq x y)| ≤
          c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i ∧
      ∀ j k, |(x j * y k - x k * y j) *
          (√(π / 2) * besselRatioProfile i (((m : ℝ) - 3) / 2 + 1) ⟪x, y⟫ (wedgeNormSq x y))| ≤
          c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i := by
  obtain ⟨c, hc⟩ := exists_cfClassKernel_bound (m := m) ((√(π / 2) : ℝ) : ℂ)
    (((-1) ^ (m / 2 + i) * √(π / 2) : ℝ) : ℂ) (neg_half_le_of_le_sub_two hm hi)
  refine ⟨c, fun x y => ⟨?_, fun j k => ?_⟩⟩
  · have := (hc x y).1
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs] at this
    exact this
  · have := (hc x y).2 j k
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs] at this
    exact this

variable (m) in
/-- **[DBDS11, Lemma 6.1], `m` odd**: for `i = 0, …, m − 2` and `e_i ∈ ℂ` there is `c` with
`|e_i f̃^i_m(s, t) + I ē_i f̂^i_m(s, t)| ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ` and
`|(xⱼyₖ − xₖyⱼ) e_i g^i_m(s, t)| ≤ c (1 + |x|)ⁱ (1 + |y|)ⁱ`, where `f̃^i_m = −i H^{i−1}_ν`,
`f̂^i_m = (−1)^{(m+1)/2+i} H^i_ν`, `g^i_m = H^i_{ν+1}`, `ν = (m − 3)/2`. -/
theorem lemma_6_1_odd (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) :
    ∃ c, ∀ x y : E,
      ‖e * ((-(i : ℝ) * besselRatioProfile (i - 1) (((m : ℝ) - 3) / 2) ⟪x, y⟫
          (wedgeNormSq x y) : ℝ) : ℂ) + Complex.I * conj e *
            (((-1) ^ ((m + 1) / 2 + i) * besselRatioProfile i (((m : ℝ) - 3) / 2) ⟪x, y⟫
              (wedgeNormSq x y) : ℝ) : ℂ)‖ ≤ c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i ∧
      ∀ j k, ‖((x j * y k - x k * y j : ℝ) : ℂ) *
          (e * ((besselRatioProfile i (((m : ℝ) - 3) / 2 + 1) ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ))‖ ≤
          c * (1 + ‖x‖) ^ i * (1 + ‖y‖) ^ i := by
  obtain ⟨c, hc⟩ := exists_cfClassKernel_bound (m := m) e
    (Complex.I * conj e * (((-1) ^ ((m + 1) / 2 + i) : ℝ) : ℂ)) (neg_half_le_of_le_sub_two hm hi)
  refine ⟨c, fun x y => ⟨?_, (hc x y).2⟩⟩
  have := (hc x y).1
  convert this using 3
  push_cast; ring

end CliffordAnalysis
