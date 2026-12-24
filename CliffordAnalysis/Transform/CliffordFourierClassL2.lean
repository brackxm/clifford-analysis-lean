/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordFourierClassInverse

/-!
# The class of Clifford–Fourier transforms on `L²` (Theorem 6.4, Remark 5.5)

[DBDS11, Theorem 6.4, p. 27].  The transform `F^i_{+,m}` acts on the Clifford–Hermite functions by
the eigenvalues of Theorems 4.3 and 5.4, ratios of double factorials.  For `2i ≤ m − 2` these
are at most `1` (times `|e_i|` for odd `m`), and `F^i_{+,m}` extends from `𝓢` to a bounded
operator of `L²(ℝᵐ) ⊗ ℂ_m` (the multiplier of `Transform/CliffordKernelSchwartz.lean`); for
`2i > m − 2` they grow without bound and no `L²` bound holds — for odd `m` when `e_i ≠ 0`: for
`e_i = 0` the kernel vanishes, so the printed "but not for `i > (m − 2)/2`" fails
(`exists_L2_bound_cfClassKernelOdd_zero`).  For even `m` and `i = (m − 2)/2` the eigenvalues have modulus one and
the extension is isometric.

## Main results

* `cliffordHermiteFunction_zero_ne_zero` — `φ_{0,P} ≠ 0` for `P ≠ 0`.
* `exists_L2_cfClassKernelEven`, `exists_L2_cfClassKernelOdd` — bounded for `2i ≤ m − 2`.
* `not_exists_L2_cfClassKernelEven`, `not_exists_L2_cfClassKernelOdd` — unbounded otherwise.
* `exists_L2_isometry_cfClassKernelEven_half` — unitary for even `m`, `i = (m − 2)/2`.
* `exists_L2_bound_cfClassKernelOdd_zero` — the counterexample `e_i = 0`.
* `not_isometry_cfClassKernelEven`, `not_isometry_cfClassKernelOdd` — unitary only for even `m`
  and `i = (m − 2)/2`.
* `not_isCliffordHermiteEigen_cfClassKernelOdd` — Remark 5.5: for odd `m` no `F^i_{+,m}` has the
  Clifford–Fourier eigenvalues.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace Nat ComplexConjugate

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-- **`φ_{0,P} ≠ 0` for `P ≠ 0`**: `φ_{0,P}(x) = e^{−|x|²/2} P(√2 x)`. -/
theorem cliffordHermiteFunction_zero_ne_zero {P : CliffordPolynomial m} (hP : P ≠ 0) :
    cliffordHermiteFunction m 0 P ≠ 0 := by
  intro h0
  apply hP
  apply cliffordPolynomialRealize_injective m
  rw [map_zero]
  funext v
  have hx := congrArg (fun f : CliffordSchwartz m => f (WithLp.toLp 2 (fun j => v j / √2))) h0
  simp only [cliffordHermiteFunction_zero_apply, sqrtTwoRealizeC, zero_apply] at hx
  have hv : (fun j => √2 * (WithLp.toLp 2 (fun j => v j / √2) : E) j) = v := by
    funext j
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    simp [mul_div_cancel₀ _ h2]
  rw [hv, smul_eq_zero] at hx
  rcases hx with hx | hx
  · exact absurd hx (Real.exp_pos _).ne'
  · exact cliffordC_injective (by rw [hx]; simp)

private theorem exists_nonzero_basis (hm : 2 ≤ m) (k : ℕ) :
    ∃ P ∈ homogeneousMonogenicSubmodule m k, cliffordHermiteFunction m 0 P ≠ 0 := by
  obtain ⟨P, hP, hP0⟩ := exists_ne_zero_mem_homogeneousMonogenicSubmodule hm k
  exact ⟨P, hP, cliffordHermiteFunction_zero_ne_zero hP0⟩

private theorem df_pos' (n : ℕ) : (0 : ℝ) < ((n‼ : ℕ) : ℝ) := by
  exact_mod_cast doubleFactorial_pos n

private theorem df_ratio_le_one {a b : ℕ} (h : a ≤ b) :
    |((a‼ : ℕ) : ℝ) / ((b‼ : ℕ) : ℝ)| ≤ 1 := by
  rw [abs_of_nonneg (div_nonneg (df_pos' a).le (df_pos' b).le)]
  exact doubleFactorial_div_le_one h

/-- `(a + 2)‼/a‼ = a + 2 ≤ (a + d)‼/a‼` for `d ≥ 2`. -/
private theorem le_df_ratio {a d : ℕ} (hd : 2 ≤ d) :
    (a : ℝ) + 2 ≤ (((a + d)‼ : ℕ) : ℝ) / ((a‼ : ℕ) : ℝ) := by
  rw [le_div_iff₀ (df_pos' a)]
  have h := doubleFactorial_mono (show a + 2 ≤ a + d by omega)
  rw [Nat.doubleFactorial_add_two] at h
  have : (((a + 2) * a‼ : ℕ) : ℝ) ≤ (((a + d)‼ : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

/-- `((2n + 1)‼)² ≥ (n + 1) ((2n)‼)²`, from `(2j + 1)² ≥ (2j + 2)(2j)`. -/
private theorem sq_doubleFactorial_odd_ge (n : ℕ) :
    (n + 1) * ((2 * n)‼) ^ 2 ≤ ((2 * n + 1)‼) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, show 2 * n + 2 + 1 = 2 * n + 1 + 2 by ring,
      Nat.doubleFactorial_add_two, Nat.doubleFactorial_add_two]
    have key : (n + 1 + 1) * (2 * n + 2) ^ 2 ≤ (2 * n + 1 + 2) ^ 2 * (n + 1) := by
      ring_nf; omega
    calc (n + 1 + 1) * ((2 * n + 2) * (2 * n)‼) ^ 2
        = (n + 1 + 1) * (2 * n + 2) ^ 2 * ((2 * n)‼) ^ 2 := by ring
      _ ≤ (2 * n + 1 + 2) ^ 2 * (n + 1) * ((2 * n)‼) ^ 2 := Nat.mul_le_mul_right _ key
      _ = (2 * n + 1 + 2) ^ 2 * ((n + 1) * ((2 * n)‼) ^ 2) := by ring
      _ ≤ (2 * n + 1 + 2) ^ 2 * ((2 * n + 1)‼) ^ 2 := Nat.mul_le_mul_left _ ih
      _ = ((2 * n + 1 + 2) * (2 * n + 1)‼) ^ 2 := by ring

/-- `2i ≤ m − 2` gives `i ≤ m − 2`. -/
theorem le_sub_two_of_two_mul_le {i : ℕ} (hi : 2 * i ≤ m - 2) : i ≤ m - 2 := by omega

/-- `m/2 − 1 ≤ m − 2`. -/
theorem div_two_sub_one_le_sub_two (m : ℕ) : m / 2 - 1 ≤ m - 2 := by omega

/-! ## Even `m` -/

theorem norm_cfEvenEigenReal_le {L i : ℕ} (hi : i ≤ L) (s k : ℕ) :
    ‖(cfEvenEigenReal L i s k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, cfEvenEigenReal, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul]
  split_ifs
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact df_ratio_le_one (by omega)
  · rw [abs_neg]; exact df_ratio_le_one (by omega)
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact df_ratio_le_one (by omega)
  · exact df_ratio_le_one (by omega)

/-- **[DBDS11, Theorem 6.4], even `m`, `i ≤ (m − 2)/2`**: `F^i_{+,m}` extends from `𝓢` to a
continuous operator of `L²(ℝᵐ) ⊗ ℂ_m`, of norm at most `1`. -/
theorem exists_L2_cfClassKernelEven (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : 2 * i ≤ m - 2) :
    ∃ U : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m,
      (∀ f : CliffordSchwartz m, U (f.toLp 2) =
        (cfClassSchwartzEven m hm (le_sub_two_of_two_mul_le hi) f).toLp 2) ∧
        ∀ u, ‖U u‖ ≤ ‖u‖ := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 2 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hme; omega⟩
  have hi' : i ≤ 2 * L + 2 - 2 := by omega
  have hK := hasTemperateGrowth_cfClassKernelEven (2 * L + 2) hm hi'
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain rfl : i = 0 := by omega
    obtain ⟨U, hU, hn⟩ := exists_L2_extension (by omega) hK hK (isKernelAdjoint_cfClassKernelEven 2
        0)
      isCliffordHermiteEigen_cfClassKernelEven_two (C := 1) (fun s k => by
        rw [norm_neg]
        rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
        · rw [evenCliffordFourierEigen_one_two_mul]; simp
        · rw [evenCliffordFourierEigen_one_two_mul_add_one]; simp) _
      (cfClassSchwartzEven_apply hm hi')
    exact ⟨U, hU, fun u => by simpa using hn u⟩
  · obtain ⟨U, hU, hn⟩ := exists_L2_extension (by omega) hK hK
      (isKernelAdjoint_cfClassKernelEven (2 * L + 2) i)
      (isCliffordHermiteEigen_cfClassKernelEven hL (by omega)) (C := 1)
      (fun s k => norm_cfEvenEigenReal_le (by omega) s k) _ (cfClassSchwartzEven_apply hm hi')
    exact ⟨U, hU, fun u => by simpa using hn u⟩

/-- **[DBDS11, Theorem 6.4], even `m`, `i > (m − 2)/2`**: no `L²` bound holds on `𝓢`. -/
theorem not_exists_L2_cfClassKernelEven (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (hi' : m - 2 < 2 * i) :
    ¬ ∃ C : ℝ, ∀ f : CliffordSchwartz m,
      ‖(cfClassSchwartzEven m hm hi f).toLp 2‖ ≤ C * ‖f.toLp 2‖ := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 2 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hme; omega⟩
  have hL : 1 ≤ L := by omega
  refine not_exists_L2_bound (isCliffordHermiteEigen_cfClassKernelEven hL (by omega)) _
    (cfClassSchwartzEven_apply hm hi) fun C => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt C
  obtain ⟨P, hP, hφ⟩ := exists_nonzero_basis hm (i + 2 * r)
  refine ⟨0, i + 2 * r, P, hP, hφ, ?_⟩
  have hpar : (i + 2 * r) % 2 = i % 2 := by omega
  have hidx : i + 2 * r + i - 1 = (i + 2 * r + 2 * L - 1 - i) + 2 * (i - L) := by omega
  have hrat := le_df_ratio (a := i + 2 * r + 2 * L - 1 - i) (d := 2 * (i - L)) (by omega)
  rw [← hidx] at hrat
  simp only [cfEvenEigenReal, show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, hpar, Nat.zero_div,
    pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (div_nonneg (df_pos' _).le (df_pos' _).le)]
  have : (r : ℝ) ≤ ((i + 2 * r + 2 * L - 1 - i : ℕ) : ℝ) + 2 := by
    have : r ≤ i + 2 * r + 2 * L - 1 - i := by omega
    have : (r : ℝ) ≤ ((i + 2 * r + 2 * L - 1 - i : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  linarith

/-- **[DBDS11, Theorem 6.4], `m` even, `i = (m − 2)/2`**: `F^{(m−2)/2}_{+,m}` is unitary:
it extends to an isometry of `L²(ℝᵐ) ⊗ ℂ_m`. -/
theorem exists_L2_isometry_cfClassKernelEven_half (hme : Even m) (hm : 2 ≤ m) :
    ∃ U : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m,
      (∀ f : CliffordSchwartz m, U (f.toLp 2) =
        (cfClassSchwartzEven m hm (div_two_sub_one_le_sub_two m) f).toLp 2) ∧
        ∀ u, ‖U u‖ = ‖u‖ := by
  have hi : m / 2 - 1 ≤ m - 2 := by omega
  have hK := hasTemperateGrowth_cfClassKernelEven m hm hi
  have he : IsCliffordHermiteEigen (cfClassKernelEven m (m / 2 - 1))
      (fun s k => -evenCliffordFourierEigen m 1 s k) := by
    rw [cfClassKernelEven_half_eq hme hm]
    exact (isCliffordHermiteEigen_evenCliffordFourierKernel hme hm (Or.inl rfl)).neg
  exact exists_L2_isometry (by omega) hK hK (isKernelAdjoint_cfClassKernelEven m _) he
    (fun s k => by
      rw [norm_neg, evenCliffordFourierEigen, Complex.norm_exp]
      simp) _ (cfClassSchwartzEven_apply hm hi)

/-! ## Odd `m` -/

private theorem norm_odd_coeff (e : ℂ) (j : ℕ) :
    ‖((((-1) ^ j : ℝ) : ℂ) * (Complex.I * conj e))‖ = ‖e‖ := by
  rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_conj, Complex.norm_real]; simp

/-- The eigenvalues of `F^i_{+,2L+3}` are bounded by `‖e‖` for `i ≤ L`. -/
theorem norm_cfClassEigen_odd_le {L i : ℕ} (hi : i ≤ L) (e : ℂ) (s k : ℕ) :
    ‖cfClassEigen (2 * L + 3) e ((((-1) ^ ((2 * L + 3 + 1) / 2 + i) : ℝ) : ℂ) *
      (Complex.I * conj e)) i s k‖ ≤ ‖e‖ := by
  have hb := norm_odd_coeff e ((2 * L + 3 + 1) / 2 + i)
  have hsg : ‖((-1 : ℂ)) ^ (s / 2)‖ = 1 := by simp
  rw [cfClassEigen]
  split_ifs
  · by_cases h : k % 2 = i % 2
    · rw [cfEigen_odd_same _ _ (by omega) h, norm_mul, hsg, mul_one, norm_mul, hb,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (df_ratio_le_one (by omega))
    · rw [cfEigen_odd_diff _ _ (by omega) h, norm_mul, hsg, mul_one, norm_mul, norm_neg,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (df_ratio_le_one (by omega))
  · by_cases h : (k + 1) % 2 = i % 2
    · rw [cfEigen_odd_odd_same _ _ (by omega) h, norm_mul, hsg, mul_one, norm_mul, hb,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (df_ratio_le_one (by omega))
    · rw [cfEigen_odd_odd_diff _ _ (by omega) h, norm_mul, hsg, mul_one, norm_mul,
        Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (norm_nonneg _) (df_ratio_le_one (by omega))

/-- **[DBDS11, Theorem 6.4], odd `m`, `i ≤ (m − 2)/2`**: `F^i_{+,m}` extends from `𝓢` to a
continuous operator of `L²(ℝᵐ) ⊗ ℂ_m`, of norm at most `|e_i|`. -/
theorem exists_L2_cfClassKernelOdd (hmo : Odd m) (hm : 3 ≤ m) {i : ℕ} (hi : 2 * i ≤ m - 2)
    (e : ℂ) :
    ∃ U : ComplexCliffordL2 m →L[ℂ] ComplexCliffordL2 m,
      (∀ f : CliffordSchwartz m, U (f.toLp 2) =
        (cfClassSchwartzOdd m (Nat.le_of_succ_le hm) (le_sub_two_of_two_mul_le hi) e f).toLp 2) ∧
        ∀ u, ‖U u‖ ≤ ‖e‖ * ‖u‖ := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hmo; omega⟩
  have hi' : i ≤ 2 * L + 3 - 2 := by omega
  have hK := hasTemperateGrowth_cfClassKernelOdd (2 * L + 3) (by omega) hi' e
  have hK' := hasTemperateGrowth_cfClassKernelOf (m := 2 * L + 3) (conj e)
    (-(((-1) ^ ((2 * L + 3 + 1) / 2 + i) : ℝ) * (Complex.I * e))) (ν := ((2 * L + 3 : ℕ) - 3 : ℝ) /
        2)
    (i := i) (by
      have h1 : ((i / 2 : ℕ) : ℝ) * 2 ≤ i := by exact_mod_cast Nat.div_mul_le_self i 2
      have h2 : (i : ℝ) ≤ L := by exact_mod_cast (by omega : i ≤ L)
      push_cast; linarith)
  obtain ⟨U, hU, hn⟩ := exists_L2_extension (by omega) hK hK'
    (isKernelAdjoint_cfClassKernelOdd (2 * L + 3) i e)
    (isCliffordHermiteEigen_cfClassKernelOf (by omega) _ _ hi') (C := ‖e‖)
    (fun s k => norm_cfClassEigen_odd_le (by omega) e s k) _
    (cfClassSchwartzOdd_apply (by omega) hi' e)
  exact ⟨U, hU, fun u => by simpa [max_eq_left (norm_nonneg e)] using hn u⟩

/-- **[DBDS11, Theorem 6.4], odd `m`, `i > (m − 2)/2`, `e_i ≠ 0`**: no `L²` bound holds. -/
theorem not_exists_L2_cfClassKernelOdd (hmo : Odd m) (hm : 3 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (hi' : m - 2 < 2 * i) {e : ℂ} (he : e ≠ 0) :
    ¬ ∃ C : ℝ, ∀ f : CliffordSchwartz m,
      ‖(cfClassSchwartzOdd m (Nat.le_of_succ_le hm) hi e f).toLp 2‖ ≤ C * ‖f.toLp 2‖ := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hmo; omega⟩
  have he' : 0 < ‖e‖ := norm_pos_iff.2 he
  refine not_exists_L2_bound (isCliffordHermiteEigen_cfClassKernelOf (by omega) _ _ hi) _
    (cfClassSchwartzOdd_apply (by omega) hi e) fun C => ?_
  obtain ⟨r, hr⟩ := exists_nat_gt ((C / ‖e‖) ^ 2)
  obtain ⟨P, hP, hφ⟩ := exists_nonzero_basis (m := 2 * L + 3) (by omega) (i + 2 * r)
  refine ⟨0, i + 2 * r, P, hP, hφ, ?_⟩
  have hpar : (i + 2 * r) % 2 = i % 2 := by omega
  have hb := norm_odd_coeff e ((2 * L + 3 + 1) / 2 + i)
  simp only [cfClassEigen, show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, Nat.zero_div, pow_zero,
    mul_one]
  rw [cfEigen_odd_same _ _ (by omega) hpar, norm_mul, hb, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (df_pos' _).le (df_pos' _).le),
    show i + 2 * r + 2 * L - i = 2 * (r + L) by omega,
    show i + 2 * r + i - 1 = 2 * (r + L) + (2 * i - 2 * L - 1) by omega]
  have h1 : (((2 * (r + L) + 1)‼ : ℕ) : ℝ) ≤
      (((2 * (r + L) + (2 * i - 2 * L - 1))‼ : ℕ) : ℝ) := by
    exact_mod_cast doubleFactorial_mono (by omega)
  have h2 := sq_doubleFactorial_odd_ge (r + L)
  have ha : (0 : ℝ) < (((2 * (r + L))‼ : ℕ) : ℝ) := df_pos' _
  set x := (((2 * (r + L) + 1)‼ : ℕ) : ℝ) / (((2 * (r + L))‼ : ℕ) : ℝ)
  have hx0 : 0 ≤ x := div_nonneg (df_pos' _).le ha.le
  have hx2 : ((r + L : ℕ) : ℝ) + 1 ≤ x ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]; exact_mod_cast h2
  have hxR : x ≤ (((2 * (r + L) + (2 * i - 2 * L - 1))‼ : ℕ) : ℝ) /
      (((2 * (r + L))‼ : ℕ) : ℝ) := div_le_div_of_nonneg_right h1 ha.le
  have hr' : (C / ‖e‖) ^ 2 < x ^ 2 := by
    have : (r : ℝ) ≤ ((r + L : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right r L
    linarith
  have hCx : C / ‖e‖ < x := by
    by_contra hcon
    push Not at hcon
    rcases le_or_gt (C / ‖e‖) 0 with h | h
    · nlinarith
    · nlinarith
  calc C = ‖e‖ * (C / ‖e‖) := by field_simp
    _ < ‖e‖ * x := by gcongr
    _ ≤ _ := by gcongr

/-- **[DBDS11, Theorem 6.4]: the printed "but not for `i > (m − 2)/2`" fails for odd `m` and
`e_i = 0`**: then `K^i_{+,m} = 0` and `F^i_{+,m}` is bounded on `L²`, e.g. for `m = 3`, `i = 1`. -/
theorem exists_L2_bound_cfClassKernelOdd_zero (hm : 3 ≤ m) {i : ℕ} (hi : i ≤ m - 2) :
    ∃ C : ℝ, ∀ f : CliffordSchwartz m,
      ‖(cfClassSchwartzOdd m (Nat.le_of_succ_le hm) hi 0 f).toLp 2‖ ≤ C * ‖f.toLp 2‖ := by
  refine ⟨0, fun f => ?_⟩
  have h0 : cfClassSchwartzOdd m (Nat.le_of_succ_le hm) hi 0 f = 0 := by
    ext y
    rw [cfClassSchwartzOdd_apply, cfClassTransform, cfClassKernelOdd]
    simp [cfClassKernelOf, cliffordCoordMul]
  rw [h0, ← SchwartzMap.toLpCLM_apply (𝕜 := ℝ), map_zero, norm_zero, zero_mul]

/-! ## Unitarity only for even `m` and `i = (m − 2)/2` -/

/-- An `L²`-isometric `T_K` has eigenvalues of modulus one at nonzero Clifford–Hermite functions. -/
theorem norm_eigen_eq_one_of_isometry {K : E × E → CliffordCoordVec m} {ev : ℕ → ℕ → ℂ}
    (heig : IsCliffordHermiteEigen K ev) (T : CliffordSchwartz m →L[ℂ] CliffordSchwartz m)
    (hT : ∀ f y, T f y = cfClassTransform m K f y)
    (hiso : ∀ f : CliffordSchwartz m, ‖(T f).toLp 2‖ = ‖f.toLp 2‖) {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hφ : cliffordHermiteFunction m s P ≠ 0) : ‖ev s k‖ = 1 := by
  set g := cliffordHermiteFunction m s P
  have hTg : T g = ev s k • g := SchwartzMap.ext fun y => by
    rw [hT, heig s k P hP y, smul_apply]
  have hpos : 0 < ‖g.toLp 2‖ := by
    refine norm_pos_iff.2 fun h0 => hφ ?_
    have h1 := SchwartzMap.coeFn_toLp g 2 volume
    rw [h0] at h1
    have hae : (g : E → CliffordCoordVec m) =ᵐ[volume] 0 :=
      h1.symm.trans (Lp.coeFn_zero _ _ _)
    refine SchwartzMap.ext fun y => ?_
    have := congrFun ((g.continuous.ae_eq_iff_eq volume continuous_const).1 hae) y
    simpa using this
  have h := hiso g
  rw [hTg, show (ev s k • g).toLp 2 volume = ev s k • g.toLp 2 volume from rfl, norm_smul] at h
  exact mul_right_cancel₀ hpos.ne' (h.trans (one_mul _).symm)

/-- **[DBDS11, Theorem 6.4], "only when `m` is even and `i = (m − 2)/2`", even `m`**: for
`i ≠ (m − 2)/2` the transform `F^i_{+,m}` is not isometric on `𝓢 ⊂ L²`. -/
theorem not_isometry_cfClassKernelEven (hme : Even m) (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (hne : 2 * i ≠ m - 2) :
    ¬ ∀ f : CliffordSchwartz m, ‖(cfClassSchwartzEven m hm hi f).toLp 2‖ = ‖f.toLp 2‖ := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 2 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hme; omega⟩
  have hL : 1 ≤ L := by omega
  intro hiso
  have heig := isCliffordHermiteEigen_cfClassKernelEven hL (i := i) (by omega)
  have key : ∀ k, k % 2 = i % 2 →
      (((k + i - 1)‼ : ℕ) : ℝ) = (((k + 2 * L - 1 - i)‼ : ℕ) : ℝ) := by
    intro k hk
    obtain ⟨P, hP, hφ⟩ := exists_nonzero_basis hm k
    have h := norm_eigen_eq_one_of_isometry heig _ (cfClassSchwartzEven_apply hm hi) hiso hP hφ
    simp only [cfEvenEigenReal, show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, hk, Nat.zero_div,
      pow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs] at h
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (div_nonneg (df_pos' _).le (df_pos' _).le)] at h
    exact (div_eq_one_iff_eq (df_pos' _).ne').1 h
  have h1 := key (i + 2) (by omega)
  have h2 := key (i + 4) (by omega)
  rw [show i + 2 + i - 1 = 2 * i + 1 by omega, show i + 2 + 2 * L - 1 - i = 2 * L + 1 by omega]
    at h1
  rw [show i + 4 + i - 1 = 2 * i + 1 + 2 by omega,
    show i + 4 + 2 * L - 1 - i = 2 * L + 1 + 2 by omega, Nat.doubleFactorial_add_two,
    Nat.doubleFactorial_add_two] at h2
  push_cast at h2
  rw [h1] at h2
  have h3 : (2 * (i : ℝ) + 1 + 2) = 2 * L + 1 + 2 := mul_right_cancel₀ (df_pos' _).ne' h2
  have h4 : i = L := by exact_mod_cast (by linarith : (i : ℝ) = L)
  omega

/-- For odd `m` the eigenvalues of `F^i_{+,m}` at `s = 0` are not all of modulus one, whatever
`e_i`: two consecutive ones of the parity of `i` have the ratio `(2i + 3)/(2L + 4)`, `m = 2L + 3`,
of an odd and an even number. -/
theorem exists_norm_cfClassEigen_odd_ne_one {L i : ℕ} (hi : i ≤ 2 * L + 1) (e : ℂ) :
    ∃ k, ‖cfClassEigen (2 * L + 3) e ((((-1) ^ ((2 * L + 3 + 1) / 2 + i) : ℝ) : ℂ) *
      (Complex.I * conj e)) i 0 k‖ ≠ 1 := by
  by_contra hcon
  push Not at hcon
  have hb := norm_odd_coeff e ((2 * L + 3 + 1) / 2 + i)
  have key : ∀ k, k % 2 = i % 2 →
      ‖e‖ * ((((k + i - 1)‼ : ℕ) : ℝ) / (((k + 2 * L - i)‼ : ℕ) : ℝ)) = 1 := by
    intro k hk
    have h := hcon k
    simp only [cfClassEigen, show Even (0 : ℕ) from ⟨0, rfl⟩, ↓reduceIte, Nat.zero_div, pow_zero,
      mul_one] at h
    rwa [cfEigen_odd_same _ _ (by omega) hk, norm_mul, hb, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (df_pos' _).le (df_pos' _).le)] at h
  have h1 := key (i + 2) (by omega)
  have h2 := key (i + 4) (by omega)
  rw [show i + 2 + i - 1 = 2 * i + 1 by omega, show i + 2 + 2 * L - i = 2 * L + 2 by omega] at h1
  rw [show i + 4 + i - 1 = 2 * i + 1 + 2 by omega,
    show i + 4 + 2 * L - i = 2 * L + 2 + 2 by omega, Nat.doubleFactorial_add_two,
    Nat.doubleFactorial_add_two] at h2
  push_cast at h2
  have hA := df_pos' (2 * i + 1)
  have hB := df_pos' (2 * L + 2)
  have h5 : ‖e‖ * ((2 * (i : ℝ) + 1 + 2) * (((2 * i + 1)‼ : ℕ) : ℝ) /
      ((2 * (L : ℝ) + 2 + 2) * (((2 * L + 2)‼ : ℕ) : ℝ))) =
      ‖e‖ * ((((2 * i + 1)‼ : ℕ) : ℝ) / (((2 * L + 2)‼ : ℕ) : ℝ)) *
        ((2 * (i : ℝ) + 1 + 2) / (2 * (L : ℝ) + 2 + 2)) := by
    field_simp
  rw [h5, h1, one_mul, div_eq_one_iff_eq (by positivity)] at h2
  have h4 : 2 * i + 1 + 2 = 2 * L + 2 + 2 := by exact_mod_cast h2
  omega

/-- **[DBDS11, Theorem 6.4], "only when `m` is even and `i = (m − 2)/2`", odd `m`**: for odd `m`
no `F^i_{+,m}` is isometric on `𝓢 ⊂ L²`, whatever `e_i`. -/
theorem not_isometry_cfClassKernelOdd (hmo : Odd m) (hm : 3 ≤ m) {i : ℕ} (hi : i ≤ m - 2)
    (e : ℂ) :
    ¬ ∀ f : CliffordSchwartz m, ‖(cfClassSchwartzOdd m (Nat.le_of_succ_le hm) hi e f).toLp 2‖ = ‖f.toLp 2‖ := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hmo; omega⟩
  intro hiso
  obtain ⟨k, hk⟩ := exists_norm_cfClassEigen_odd_ne_one (by omega : i ≤ 2 * L + 1) e
  obtain ⟨P, hP, hφ⟩ := exists_nonzero_basis (m := 2 * L + 3) (by omega) k
  exact hk (norm_eigen_eq_one_of_isometry (isCliffordHermiteEigen_cfClassKernelOf (by omega) _ _ hi)
    _ (cfClassSchwartzOdd_apply (by omega) hi e) hiso hP hφ)

/-- Eigenvalues are determined at a nonzero Clifford–Hermite function. -/
theorem IsCliffordHermiteEigen.eq {K : E × E → CliffordCoordVec m} {ev ev' : ℕ → ℕ → ℂ}
    (h : IsCliffordHermiteEigen K ev) (h' : IsCliffordHermiteEigen K ev') {s k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k)
    (hφ : cliffordHermiteFunction m s P ≠ 0) : ev s k = ev' s k := by
  obtain ⟨y, hy⟩ : ∃ y, cliffordHermiteFunction m s P y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hφ (SchwartzMap.ext hc)
  have := (h s k P hP y).symm.trans (h' s k P hP y)
  exact smul_left_injective ℂ hy this

/-- **[DBDS11, Remark 5.5]**: for odd `m` and `i = 0, …, m − 2` the eigenvalue equations of
`F^i_{+,m}` never reduce to those (2.10) of the Clifford–Fourier transform `F_+`. -/
theorem not_isCliffordHermiteEigen_cfClassKernelOdd (hmo : Odd m) (hm : 3 ≤ m) {i : ℕ}
    (hi : i ≤ m - 2) (e : ℂ) :
    ¬ IsCliffordHermiteEigen (cfClassKernelOdd m i e) (evenCliffordFourierEigen m 1) := by
  obtain ⟨L, rfl⟩ : ∃ L, m = 2 * L + 3 := ⟨m / 2 - 1, by obtain ⟨r, hr⟩ := hmo; omega⟩
  intro hCF
  obtain ⟨k, hk⟩ := exists_norm_cfClassEigen_odd_ne_one (by omega : i ≤ 2 * L + 1) e
  obtain ⟨P, hP, hφ⟩ := exists_nonzero_basis (m := 2 * L + 3) (by omega) k
  apply hk
  rw [(isCliffordHermiteEigen_cfClassKernelOf (by omega) _ _ hi).eq hCF hP hφ,
    evenCliffordFourierEigen, Complex.norm_exp]
  simp

end CliffordAnalysis
