/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.CKFischerOrthogonality
public import CliffordAnalysis.Axial.AxialExponential
public import CliffordAnalysis.CKSmooth.Harmonic
public import CliffordAnalysis.Spherical.InvariantPolynomial
public import ClassicalAnalysis.SpecialFunctions.LaguerreOrthogonality

/-!
# The Hermite generating function

[DSS92, III.2.5, pp. 327–332]: for `M ∈ M_k` the generalized Gaussian `e^{−|x|²/2} M(x)` has a
monogenic extension to `ℝ^{n+1}`, `n ≥ 1`, and it is the generating function of the
Clifford–Hermite polynomials,

`CK(e^{−|x|²/2} M)(x₀, x) = e^{−|x|²/2} ∑_s x₀ˢ/s! H_s(M)(x)`,

the series converging for every `(x₀, x)` (`existsUnique_ckExtension_gaussian`,
`hasSum_hermiteGenerating`). In Laguerre form, `H_{2p}(M) = 2ᵖ p! L_p^{a−1}(|x|²/2) M` and
`H_{2p+1}(M) = 2ᵖ p! x L_p^a(|x|²/2) M`, `a = k + n/2`
(`cliffordPolynomialRealize_cliffordHermite_two_mul`, `…_two_mul_add_one`; for `M = 1`, the radial
[BDeSDeSS07, (2.1)], `cliffordHermite_one_laguerre`), so that
`CK(e^{−|x|²/2} M) = e^{−|x|²/2} ∑_ℓ (2x₀²)^ℓ ℓ!/(2ℓ)! (L_ℓ^{a−1} + x₀ x/(2ℓ + 1) L_ℓ^a) M`
(`hasSum_hermiteGenerating_laguerre`). The source prints `(−2)^ℓ` and `(−2x₀²)^ℓ` (pp. 331–332),
as at III.1.2.4; at `ℓ = 1` the printed form gives `|x|² − n` for `H_2(1) = n − |x|²`
(`cliffordHermite_two_ne_printedLaguerre`).

## The argument

The source defines `H_s` as the coefficients of the CK extension and reads the recurrence off
`(∂₀ + D) G = 0`; the convergence of the series is not discussed. Here the extension is built
first: `e^{−|x|²/2} M = ∑ᵢ x^{2i} M/(2ⁱ i!)` (`x² = −|x|²`), and its CK extension is
`F_0 = ∑ᵢ CK(x^{2i} M)/(2ⁱ i!)`, a series of monogenic polynomials. More generally
`F_m = ∑ᵢ a(i, m) CK(x^{2i−m} M)`, `a(i, m) = ∏_{l<m} κ(2i − l)/(2ⁱ i!)`, `κ` the constants of
`D(xᵗ M) = −κ(t) x^{t−1} M`.

* With `CK(xˢ M) = ∑_j ∏_{l<j} κ(s − l)/j! x₀ʲ x^{s−j} M`, `F_m` is a double series with terms
  `a(i, m + j)/j! x₀ʲ x^{2i−m−j} M(x)`, dominated by
  `C R^{2i} (2i + 2k + n)^{m+j} Tʲ/(2ⁱ i! j!)` on compact sets
  (`summable_hermiteGeneratingMajorant`). So `F_m` converges locally uniformly and is monogenic
  (Weierstrass, `smoothCKMonogenicOnNhd_hermiteGeneratingSeries`), and summing by columns,
  `F_m(x₀, x) = ∑_j x₀ʲ/j! c_{m+j}(x)` with `c_m = F_m(0, ·)`
  (`hasSum_hermiteGeneratingSeries_pow`).
* So `∂₀ F_m = c_{m+1}` on `x₀ = 0`, an entire power series being differentiated termwise, and
  `(∂₀ + D) F_m = 0` gives `D c_m = −c_{m+1}` (`smoothDirac_hermiteGeneratingSlice`): termwise
  differentiation in `x` without estimating a derivative.
* `c_0 = e^{−|x|²/2} M` by the exponential series, and `−D(e^{−|x|²/2} f) = e^{−|x|²/2}(x − D) f`
  (`smoothDirac_gaussian_smul`), so `c_m = e^{−|x|²/2} H_m(M)` (`hermiteGeneratingSlice_eq`).
* Uniqueness is that of monogenic functions agreeing on `x₀ = 0`
  (`eqOn_of_smoothCKMonogenicOnNhd`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped Matrix

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### The coefficients -/

/-- `a(i, m) = ∏_{l<m} κ(2i − l)/(2ⁱ i!)`: the coefficient of `x₀^j/j! · x^{2i−m−j} M` in
`(−D)^m` of the `i`-th term of `e^{−|x|²/2} M = ∑ᵢ x^{2i} M/(2ⁱ i!)`, `m + j` in place of `m`. -/
def hermiteGeneratingCoeff (n k i m : ℕ) : ℝ :=
  (∏ l ∈ Finset.range m, positionPowerDiracConstant n k (2 * i - l)) / (2 ^ i * i.factorial)

theorem positionPowerDiracConstant_zero (n k : ℕ) : positionPowerDiracConstant n k 0 = 0 := by
  simp [positionPowerDiracConstant]

theorem abs_positionPowerDiracConstant_le (n k s : ℕ) :
    |positionPowerDiracConstant n k s| ≤ s + 2 * k + n := by
  have h1 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold positionPowerDiracConstant
  split_ifs with h
  · rw [abs_of_nonneg (Nat.cast_nonneg s)]
    linarith
  · have hs : (1 : ℝ) ≤ s := by
      have : s ≠ 0 := fun h0 => h (h0 ▸ ⟨0, rfl⟩)
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- `a(i, m) = 0` for `m > 2i`: the factor `κ(0) = 0`. -/
theorem hermiteGeneratingCoeff_eq_zero {k i m : ℕ} (h : 2 * i < m) :
    hermiteGeneratingCoeff n k i m = 0 := by
  rw [hermiteGeneratingCoeff, Finset.prod_eq_zero (i := 2 * i) (Finset.mem_range.2 h)
    (by rw [Nat.sub_self, positionPowerDiracConstant_zero]), zero_div]

theorem abs_hermiteGeneratingCoeff_le (n k i m : ℕ) :
    |hermiteGeneratingCoeff n k i m| ≤ (2 * i + 2 * k + n : ℝ) ^ m / (2 ^ i * i.factorial) := by
  rw [hermiteGeneratingCoeff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ i * i.factorial),
    Finset.abs_prod]
  gcongr
  calc ∏ l ∈ Finset.range m, |positionPowerDiracConstant n k (2 * i - l)|
      ≤ ∏ _l ∈ Finset.range m, (2 * i + 2 * k + n : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ =>
          (abs_positionPowerDiracConstant_le n k _).trans (by
            have : ((2 * i - l : ℕ) : ℝ) ≤ 2 * i := by exact_mod_cast Nat.sub_le _ _
            linarith)
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

/-- `a(i, m) ∏_{l<j} κ(2i − m − l) = a(i, m + j)`. -/
theorem hermiteGeneratingCoeff_mul_prod (n k i m j : ℕ) :
    hermiteGeneratingCoeff n k i m * ∏ l ∈ Finset.range j,
        positionPowerDiracConstant n k (2 * i - m - l) =
      hermiteGeneratingCoeff n k i (m + j) := by
  simp only [hermiteGeneratingCoeff, Finset.prod_range_add, Nat.sub_sub]
  ring

/-! ### The terms -/

/-- `‖xᵃ M(x)‖ ≤ Rᵃ C` in coordinates, for `|x|² ≤ R²`, `R ≥ 1`, and `C` bounding `M(x)` and
`x M(x)`. -/
theorem norm_positionPower_le {M : CliffordPolynomial n} {x : EuclideanPoint n} {R C : ℝ}
    (hR : 1 ≤ R) (hx : x ⬝ᵥ x ≤ R ^ 2)
    (hC₁ : ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n M x)‖ ≤ C)
    (hC₂ : ‖euclideanCliffordCoordinateEquiv n (ιₙ x * cliffordPolynomialRealize n M x)‖ ≤ C)
    (a : ℕ) :
    ‖euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (polynomialPositionPower a M) x)‖ ≤ R ^ a * C := by
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [cliffordPolynomialRealize_polynomialPositionPower, ι_pow_eq_parity]
  have hpow : (x ⬝ᵥ x) ^ (a / 2) ≤ R ^ a :=
    calc (x ⬝ᵥ x) ^ (a / 2) ≤ (R ^ 2) ^ (a / 2) := pow_le_pow_left₀ hxx hx _
      _ = R ^ (2 * (a / 2)) := by rw [pow_mul]
      _ ≤ R ^ a := pow_le_pow_right₀ hR (by omega)
  split_ifs
  · rw [smul_mul_assoc, one_mul, map_smul, norm_smul, norm_pow, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg hxx]
    exact mul_le_mul hpow hC₁ (norm_nonneg _) (by positivity)
  · rw [smul_mul_assoc, map_smul, norm_smul, norm_pow, norm_neg, Real.norm_eq_abs,
      abs_of_nonneg hxx]
    exact mul_le_mul hpow hC₂ (norm_nonneg _) (by positivity)

/-- The `i`-th piece of `(−D)^m` of the CK extension of `e^{−|x|²/2} M`:
`a(i, m) CK(x^{2i−m} M)`, a monogenic polynomial. -/
def hermiteGeneratingTerm (n k m i : ℕ) (M : CliffordPolynomial n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  ckRealize n (hermiteGeneratingCoeff n k i m • ckExtension (polynomialPositionPower (2 * i - m) M))

/-- The terms of the double series: `a(i, m + j)/j! · x₀ʲ · x^{2i−m−j} M(x)`. -/
def hermiteGeneratingDouble (n k m : ℕ) (M : CliffordPolynomial n) (p : ℝ × EuclideanPoint n)
    (q : ℕ × ℕ) : EuclideanCliffordAlgebra n :=
  (hermiteGeneratingCoeff n k q.1 (m + q.2) / q.2.factorial * p.1 ^ q.2) •
    cliffordPolynomialRealize n (polynomialPositionPower (2 * q.1 - m - q.2) M) p.2

theorem smoothCKMonogenicOnNhd_hermiteGeneratingTerm {k : ℕ} (m i : ℕ) (M : CliffordPolynomial n) :
    SmoothCKMonogenicOnNhd (hermiteGeneratingTerm n k m i M) univ :=
  (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2 (Submodule.smul_mem _ _
    (mem_ckMonogenicSubmodule.2 (ckDirac_ckExtension _)))

/-- **The pieces as polynomials in `x₀`**: `a(i, m) CK(x^{2i−m} M) = ∑_j a(i, m + j)/j! x₀ʲ x^{2i−m−j} M`. -/
theorem hasSum_hermiteGeneratingDouble {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (m i : ℕ) (p : ℝ × EuclideanPoint n) :
    HasSum (fun j => euclideanCliffordCoordinateEquiv n (hermiteGeneratingDouble n k m M p (i, j)))
      (euclideanCliffordCoordinateEquiv n (hermiteGeneratingTerm n k m i M p)) := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have heq : hermiteGeneratingTerm n k m i M p =
      ∑ j ∈ Finset.range (2 * i - m + 1), hermiteGeneratingDouble n k m M p (i, j) := by
    rw [hermiteGeneratingTerm, map_smul, Pi.smul_apply, ckRealize_ckExtension_polynomialPositionPower hMh hMm,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hermiteGeneratingDouble, smul_smul, ← hermiteGeneratingCoeff_mul_prod]
    congr 1
    ring
  rw [heq, map_sum]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [hermiteGeneratingDouble, hermiteGeneratingCoeff_eq_zero (by omega), zero_div, zero_mul,
      zero_smul,
    map_zero]

/-- The majorant of the double series: `C R^{2i} (2i + 2k + n)^{m+j} Tʲ/(2ⁱ i! j!)`. -/
def hermiteGeneratingMajorant (n k m : ℕ) (C R T : ℝ) (q : ℕ × ℕ) : ℝ :=
  C * R ^ (2 * q.1) * ((2 * q.1 + 2 * k + n : ℝ) ^ (m + q.2) / (2 ^ q.1 * q.1.factorial)) *
    (T ^ q.2 / q.2.factorial)

theorem norm_hermiteGeneratingDouble_le {k m : ℕ} {M : CliffordPolynomial n}
    {p : ℝ × EuclideanPoint n}
    {C R T : ℝ} (hR : 1 ≤ R) (hx : p.2 ⬝ᵥ p.2 ≤ R ^ 2) (ht : |p.1| ≤ T)
    (hC₁ : ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n M p.2)‖ ≤ C)
    (hC₂ : ‖euclideanCliffordCoordinateEquiv n (ιₙ p.2 * cliffordPolynomialRealize n M p.2)‖ ≤ C)
    (q : ℕ × ℕ) :
    ‖euclideanCliffordCoordinateEquiv n (hermiteGeneratingDouble n k m M p q)‖ ≤
      hermiteGeneratingMajorant n k m C R T q := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hC₁
  have hT : 0 ≤ T := (abs_nonneg _).trans ht
  rw [hermiteGeneratingDouble, map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_div,
      Nat.abs_cast,
    abs_pow]
  have h1 := abs_hermiteGeneratingCoeff_le n k q.1 (m + q.2)
  have h2 := norm_positionPower_le (M := M) hR hx hC₁ hC₂ (2 * q.1 - m - q.2)
  have h3 : R ^ (2 * q.1 - m - q.2) ≤ R ^ (2 * q.1) := pow_le_pow_right₀ hR (by omega)
  have h4 : |p.1| ^ q.2 ≤ T ^ q.2 := pow_le_pow_left₀ (abs_nonneg _) ht _
  calc |hermiteGeneratingCoeff n k q.1 (m + q.2)| / q.2.factorial * |p.1| ^ q.2 *
        ‖euclideanCliffordCoordinateEquiv n
          (cliffordPolynomialRealize n (polynomialPositionPower (2 * q.1 - m - q.2) M) p.2)‖
      ≤ (2 * q.1 + 2 * k + n : ℝ) ^ (m + q.2) / (2 ^ q.1 * q.1.factorial) / q.2.factorial *
          T ^ q.2 * (R ^ (2 * q.1) * C) := by
        gcongr
        exact h2.trans (mul_le_mul_of_nonneg_right h3 hC)
    _ = hermiteGeneratingMajorant n k m C R T q := by
        rw [hermiteGeneratingMajorant]
        ring

theorem summable_hermiteGeneratingMajorant (n k m : ℕ) {C R T : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hT : 0 ≤ T) : Summable (hermiteGeneratingMajorant n k m C R T) := by
  set B : ℝ := 2 * k + n
  have hB : 0 ≤ B := by positivity
  have hnn : 0 ≤ hermiteGeneratingMajorant n k m C R T := fun q => by
    simp only [hermiteGeneratingMajorant, Pi.zero_apply]; positivity
  refine (summable_prod_of_nonneg hnn).2 ⟨fun i => ?_, ?_⟩
  · have := (Real.summable_pow_div_factorial ((2 * i + B) * T)).mul_left
      (C * R ^ (2 * i) * ((2 * i + B) ^ m / (2 ^ i * i.factorial)))
    refine this.congr fun j => ?_
    simp only [hermiteGeneratingMajorant, B]
    rw [pow_add, mul_pow]
    ring
  · have hrow : ∀ i, ∑' j, hermiteGeneratingMajorant n k m C R T (i, j) =
        C * R ^ (2 * i) * ((2 * i + B) ^ m / (2 ^ i * i.factorial)) * Real.exp ((2 * i + B) * T) :=
      fun i => by
      rw [← ((hasSum_pow_div_factorial_exp ((2 * i + B) * T)).mul_left
        (C * R ^ (2 * i) * ((2 * i + B) ^ m / (2 ^ i * i.factorial)))).tsum_eq]
      refine tsum_congr fun j => ?_
      simp only [hermiteGeneratingMajorant, B]
      rw [pow_add, mul_pow]
      ring
    simp_rw [hrow]
    have hs := (Real.summable_pow_div_factorial (R ^ 2 * Real.exp (2 * T) * Real.exp 2 / 2)).mul_left
      (C * m.factorial * Real.exp B * Real.exp (B * T))
    refine hs.of_nonneg_of_le (fun i => by positivity) fun i => ?_
    have hpow : (2 * i + B) ^ m ≤ m.factorial * Real.exp (2 * i + B) := by
      have := Real.pow_div_factorial_le_exp (2 * i + B) (by positivity) m
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    have hexp : Real.exp ((2 * i + B) * T) = Real.exp (B * T) * Real.exp (2 * T) ^ i := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf
    have hexp' : Real.exp (2 * i + B) = Real.exp B * Real.exp 2 ^ i := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      ring_nf
    calc C * R ^ (2 * i) * ((2 * i + B) ^ m / (2 ^ i * i.factorial)) * Real.exp ((2 * i + B) * T)
        ≤ C * R ^ (2 * i) * (m.factorial * Real.exp (2 * i + B) / (2 ^ i * i.factorial)) *
            Real.exp ((2 * i + B) * T) := by gcongr
      _ = C * m.factorial * Real.exp B * Real.exp (B * T) *
            ((R ^ 2 * Real.exp (2 * T) * Real.exp 2 / 2) ^ i / i.factorial) := by
          rw [hexp, hexp', div_pow, mul_pow, mul_pow, ← pow_mul]
          field_simp

/-! ### The series -/

/-- `F_m = ∑ᵢ a(i, m) CK(x^{2i−m} M)`; `F_0` is the CK extension of `e^{−|x|²/2} M`. -/
def hermiteGeneratingSeries (n k m : ℕ) (M : CliffordPolynomial n) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (∑' i, euclideanCliffordCoordinateEquiv n (hermiteGeneratingTerm n k m i M p))

/-- `c_m(x) = ∑ᵢ a(i, m) x^{2i−m} M(x)`, the restriction of `F_m` to `x₀ = 0`. -/
def hermiteGeneratingSlice (n k m : ℕ) (M : CliffordPolynomial n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm (∑' i, euclideanCliffordCoordinateEquiv n
    (hermiteGeneratingCoeff n k i m • cliffordPolynomialRealize n (polynomialPositionPower (2 * i - m) M) x))

theorem continuous_coord_realize (P : CliffordPolynomial n) :
    Continuous fun x => euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x) :=
  (cliffordPolynomialRealize_smooth P).continuous

theorem coord_ι_mul_realize (M : CliffordPolynomial n) (x : EuclideanPoint n) :
    ιₙ x * cliffordPolynomialRealize n M x =
      cliffordPolynomialRealize n (polynomialPosition M) x := by
  rw [cliffordPolynomialRealize_polynomialPosition]
  rfl

/-- Bounds for the majorant on a compact set. -/
theorem exists_hermiteGenerating_bound (M : CliffordPolynomial n) {K : Set (ℝ × EuclideanPoint n)}
    (hK : IsCompact K) :
    ∃ C R T : ℝ, 1 ≤ R ∧ ∀ p ∈ K, p.2 ⬝ᵥ p.2 ≤ R ^ 2 ∧ |p.1| ≤ T ∧
      ‖euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n M p.2)‖ ≤ C ∧
      ‖euclideanCliffordCoordinateEquiv n (ιₙ p.2 * cliffordPolynomialRealize n M p.2)‖ ≤ C := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn
    (f := fun p : ℝ × EuclideanPoint n => p.2 ⬝ᵥ p.2)
    ((continuous_snd.dotProduct continuous_snd).continuousOn)
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn (f := fun p : ℝ × EuclideanPoint n => p.1)
    continuous_fst.continuousOn
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn
    ((continuous_coord_realize M).comp continuous_snd).continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn
    ((continuous_coord_realize (polynomialPosition M)).comp continuous_snd).continuousOn
  refine ⟨max C₁ C₂, 1 + |A|, T, by linarith [abs_nonneg A], fun p hp => ⟨?_, ?_, ?_, ?_⟩⟩
  · have h := hA p hp
    rw [Real.norm_eq_abs] at h
    have hA' := le_abs_self A
    have hx := le_abs_self (p.2 ⬝ᵥ p.2)
    nlinarith [abs_nonneg A]
  · simpa using hT p hp
  · exact (hC₁ p hp).trans (le_max_left _ _)
  · rw [coord_ι_mul_realize]
    exact (hC₂ p hp).trans (le_max_right _ _)

theorem summable_norm_hermiteGeneratingDouble {k : ℕ} (m : ℕ) (M : CliffordPolynomial n)
    (p : ℝ × EuclideanPoint n) :
    Summable fun q => ‖euclideanCliffordCoordinateEquiv n
        (hermiteGeneratingDouble n k m M p q)‖ := by
  obtain ⟨C, R, T, hR, h⟩ := exists_hermiteGenerating_bound M (isCompact_singleton (x := p))
  obtain ⟨h1, h2, h3, h4⟩ := h p rfl
  exact (summable_hermiteGeneratingMajorant n k m (R := R) (T := T) ((norm_nonneg _).trans h3) (by linarith)
    ((abs_nonneg _).trans h2)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (norm_hermiteGeneratingDouble_le hR h1 h2 h3 h4)

/-- **The double series**, summed by rows: `F_m = ∑_{i,j} a(i, m + j)/j! x₀ʲ x^{2i−m−j} M`. -/
theorem hasSum_hermiteGeneratingSeries {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (m : ℕ) (p : ℝ × EuclideanPoint n) :
    HasSum (fun q => euclideanCliffordCoordinateEquiv n (hermiteGeneratingDouble n k m M p q))
      (euclideanCliffordCoordinateEquiv n (hermiteGeneratingSeries n k m M p)) := by
  have hf := (summable_norm_hermiteGeneratingDouble (k := k) m M p).of_norm.hasSum
  have hrow := hf.prod_fiberwise fun i => hasSum_hermiteGeneratingDouble hM m i p
  rw [hermiteGeneratingSeries, LinearEquiv.apply_symm_apply, hrow.tsum_eq]
  exact hf

/-- The column sums: `c_m(x) = ∑ᵢ a(i, m) x^{2i−m} M(x)`. -/
theorem hasSum_hermiteGeneratingSlice {k : ℕ} (m : ℕ) (M : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    HasSum (fun i => euclideanCliffordCoordinateEquiv n (hermiteGeneratingCoeff n k i m •
        cliffordPolynomialRealize n (polynomialPositionPower (2 * i - m) M) x))
      (euclideanCliffordCoordinateEquiv n (hermiteGeneratingSlice n k m M x)) := by
  have hs := ((summable_norm_hermiteGeneratingDouble (k := k) m M (0, x)).of_norm.comp_injective
    (i := fun i => (i, 0)) fun a b h => (Prod.mk.inj h).1)
  rw [hermiteGeneratingSlice, LinearEquiv.apply_symm_apply]
  refine Summable.hasSum ?_
  refine hs.congr fun i => ?_
  simp [hermiteGeneratingDouble]

/-- The columns: `∑ᵢ a(i, m + j)/j! x₀ʲ x^{2i−m−j} M(x) = x₀ʲ/j! c_{m+j}(x)`. -/
theorem hasSum_hermiteGeneratingDouble_column {k : ℕ} (m : ℕ) (M : CliffordPolynomial n)
    (p : ℝ × EuclideanPoint n) (j : ℕ) :
    HasSum (fun i => euclideanCliffordCoordinateEquiv n (hermiteGeneratingDouble n k m M p (i, j)))
      ((p.1 ^ j / j.factorial) •
        euclideanCliffordCoordinateEquiv n (hermiteGeneratingSlice n k (m + j) M p.2)) := by
  refine ((hasSum_hermiteGeneratingSlice (k := k) (m + j) M p.2).const_smul (p.1 ^ j / j.factorial)).congr_fun
    fun i => ?_
  simp only [hermiteGeneratingDouble, ← map_smul, smul_smul, Nat.sub_sub]
  congr 2
  ring

/-- **The expansion in `x₀`**: `F_m(x₀, x) = ∑_j x₀ʲ/j! c_{m+j}(x)`, the double series summed by
columns. -/
theorem hasSum_hermiteGeneratingSeries_pow {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (m : ℕ) (p : ℝ × EuclideanPoint n) :
    HasSum (fun j => (p.1 ^ j / j.factorial) •
        euclideanCliffordCoordinateEquiv n (hermiteGeneratingSlice n k (m + j) M p.2))
      (euclideanCliffordCoordinateEquiv n (hermiteGeneratingSeries n k m M p)) := by
  have hswap := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 (hasSum_hermiteGeneratingSeries hM m p)
  exact hswap.prod_fiberwise fun j => hasSum_hermiteGeneratingDouble_column m M p j

/-- `F_m(0, x) = c_m(x)`. -/
theorem hermiteGeneratingSeries_zero_fst {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (m : ℕ) (x : EuclideanPoint n) :
    hermiteGeneratingSeries n k m M (0, x) = hermiteGeneratingSlice n k m M x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  refine (hasSum_hermiteGeneratingSeries_pow hM m (0, x)).unique ?_
  have h := hasSum_single (f := fun j => ((0 : ℝ) ^ j / j.factorial) •
    euclideanCliffordCoordinateEquiv n (hermiteGeneratingSlice n k (m + j) M x)) 0
    fun j hj => by simp [zero_pow hj]
  simpa using h

/-- **`F_m` is monogenic** on `ℝ^{n+1}`, `n ≥ 1`: a locally uniformly convergent series of the
monogenic polynomials `a(i, m) CK(x^{2i−m} M)` (Weierstrass). -/
theorem smoothCKMonogenicOnNhd_hermiteGeneratingSeries (hn : 1 ≤ n) {k : ℕ}
    {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (m : ℕ) :
    SmoothCKMonogenicOnNhd (hermiteGeneratingSeries n k m M) univ := by
  refine (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum hn isOpen_univ
    (fun i => smoothCKMonogenicOnNhd_hermiteGeneratingTerm (k := k) m i M) ?_).1
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]
  intro K _ hK
  obtain ⟨C, R, T, hR, h⟩ := exists_hermiteGenerating_bound M hK
  by_cases hKe : K.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hKe
    subst hKe
    exact tendstoUniformlyOn_empty
  obtain ⟨p₀, hp₀⟩ := hKe
  have hC : 0 ≤ C := (norm_nonneg _).trans (h p₀ hp₀).2.2.1
  have hT : 0 ≤ T := (abs_nonneg _).trans (h p₀ hp₀).2.1
  have hsum := summable_hermiteGeneratingMajorant n k m (R := R) (T := T) hC (by linarith) hT
  have hrows := (summable_prod_of_nonneg (fun q => by
    simp only [hermiteGeneratingMajorant, Pi.zero_apply]; positivity)).1 hsum
  have hu := tendstoUniformlyOn_tsum_nat (f := fun i p =>
      euclideanCliffordCoordinateEquiv n (hermiteGeneratingTerm n k m i M p)) hrows.2 (s := K)
    fun i p hp => by
      obtain ⟨h1, h2, h3, h4⟩ := h p hp
      exact (hasSum_hermiteGeneratingDouble hM m i p).norm_le_of_bounded (hrows.1 i).hasSum
        fun j => norm_hermiteGeneratingDouble_le hR h1 h2 h3 h4 (i, j)
  refine hu.congr_right (fun p _ => ?_) |>.congr (Eventually.of_forall fun N p _ => ?_)
  · simp [ckCoordinates, hermiteGeneratingSeries]
  · simp [ckCoordinates, map_sum]

/-! ### The Taylor coefficients in `x₀` -/

/-- **`∂₀ F_m = c_{m+1}` on `x₀ = 0`**: `x₀ ↦ F_m(x₀, x)` is the entire power series
`∑_j c_{m+j}(x) x₀ʲ/j!`, coordinatewise. -/
theorem smoothCKTimeDerivative_hermiteGeneratingSeries_zero {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (m : ℕ) (x : EuclideanPoint n) :
    smoothCKTimeDerivative (hermiteGeneratingSeries n k m M) (0, x) =
        hermiteGeneratingSlice n k (m + 1) M x := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  funext s
  set c : ℕ → ℝ := fun j =>
    euclideanCliffordCoordinateEquiv n (hermiteGeneratingSlice n k (m + j) M x) s /
        j.factorial with hc
  have hfun : (fun t : ℝ => euclideanCliffordCoordinateEquiv n (hermiteGeneratingSeries n k m M (t, x)) s) =
      entirePowerSeries c := by
    funext t
    have h := Pi.hasSum.1 (hasSum_hermiteGeneratingSeries_pow hM m (t, x)) s
    rw [entirePowerSeries, ← h.tsum_eq]
    refine tsum_congr fun j => ?_
    simp only [Pi.smul_apply, smul_eq_mul, hc]
    ring
  have hentire : EntireCoeffs c := by
    intro R hR
    obtain ⟨C, R', T, hR', h⟩ := exists_hermiteGenerating_bound M
        (isCompact_singleton (x := ((R, x) :
      ℝ × EuclideanPoint n)))
    obtain ⟨h1, h2, h3, h4⟩ := h _ rfl
    have hC : 0 ≤ C := (norm_nonneg _).trans h3
    have hmaj := summable_hermiteGeneratingMajorant n k m (R := R') (T := R) hC (by linarith) hR
    have hcols := (summable_prod_of_nonneg (f := hermiteGeneratingMajorant n k m C R' R ∘ Prod.swap)
      (fun q => by simp only [hermiteGeneratingMajorant, Function.comp_apply, Pi.zero_apply]; positivity)).1
      ((Equiv.prodComm ℕ ℕ).summable_iff.2 hmaj)
    refine hcols.2.of_nonneg_of_le (fun j => by positivity) fun j => ?_
    have hcol := (hasSum_hermiteGeneratingDouble_column (k := k) m M
        ((R, x) : ℝ × EuclideanPoint n) j)
    have hle := hcol.norm_le_of_bounded (hcols.1 j).hasSum fun i => by
      simpa using norm_hermiteGeneratingDouble_le (k := k) (m := m) hR' h1 (abs_of_nonneg hR).le h3 h4 (i, j)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
    have hs : |euclideanCliffordCoordinateEquiv n (hermiteGeneratingSlice n k (m + j) M x) s| ≤
        ‖euclideanCliffordCoordinateEquiv n (hermiteGeneratingSlice n k (m + j) M x)‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ s
    simp only [Function.comp_apply, Prod.swap_prod_mk] at hle
    calc |c j| * R ^ j
        = R ^ j / j.factorial *
            |euclideanCliffordCoordinateEquiv n (hermiteGeneratingSlice n k (m + j) M x) s| := by
          rw [hc, abs_div, Nat.abs_cast]; ring
      _ ≤ R ^ j / j.factorial *
            ‖euclideanCliffordCoordinateEquiv n (hermiteGeneratingSlice n k (m + j) M x)‖ :=
                by gcongr
      _ ≤ _ := hle
  rw [hfun, (hasDerivAt_entirePowerSeries hentire 0).deriv, entirePowerSeries,
    tsum_eq_single 0 fun j hj => by simp [zero_pow hj]]
  simp [derivCoeffs, hc]

/-- **`D c_m = −c_{m+1}`**, from `(∂₀ + D) F_m = 0` on `x₀ = 0`. -/
theorem smoothDirac_hermiteGeneratingSlice (hn : 1 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (m : ℕ) (x : EuclideanPoint n) :
    smoothDirac (hermiteGeneratingSlice n k m M) x = -hermiteGeneratingSlice n k (m + 1) M x := by
  have h := ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_univ).1
    (smoothCKMonogenicOnNhd_hermiteGeneratingSeries hn hM m)).2 (mem_univ ((0 : ℝ), x))
  rw [smoothCKDirac, smoothCKTimeDerivative_hermiteGeneratingSeries_zero hM, smoothCKSpatialDirac,
    Pi.zero_apply] at h
  simp only at h
  rw [show (fun y => hermiteGeneratingSeries n k m M (0, y)) = hermiteGeneratingSlice n k m M from
    funext fun y => hermiteGeneratingSeries_zero_fst hM m y] at h
  exact eq_neg_of_add_eq_zero_right h

/-- **The slices are the Hermite functions**: `c_m = e^{−|x|²/2} H_m(M)` [DSS92, III.2.5], by
`c_0 = e^{−|x|²/2} M`, `c_{m+1} = −D c_m` and `−D(e^{−|x|²/2} f) = e^{−|x|²/2}(x − D) f`. -/
theorem hermiteGeneratingSlice_eq (hn : 1 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (m : ℕ) :
    hermiteGeneratingSlice n k m M = fun x => gaussian x • cliffordPolynomialRealize n (cliffordHermite m M) x := by
  induction m with
  | zero =>
    funext x
    apply (euclideanCliffordCoordinateEquiv n).injective
    refine (hasSum_hermiteGeneratingSlice (k := k) 0 M x).unique ?_
    have hsq : euclideanNormSq x = x ⬝ᵥ x := by simp [euclideanNormSq, dotProduct, sq]
    have h := ((hasSum_pow_div_factorial_exp (-(x ⬝ᵥ x) / 2)).smul_const
      (euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n M x)))
    rw [cliffordHermite_zero, map_smul, gaussian, hsq, neg_div]
    rw [neg_div] at h
    refine h.congr_fun fun i => ?_
    rw [hermiteGeneratingCoeff, Finset.prod_range_zero, Nat.sub_zero,
      cliffordPolynomialRealize_polynomialPositionPower, ι_pow_eq_parity, ite_eq_left (even_two_mul i),
      show 2 * i / 2 = i by omega, smul_mul_assoc, one_mul, smul_smul, map_smul]
    congr 1
    rw [show -(x ⬝ᵥ x / 2) = -(x ⬝ᵥ x) / 2 by ring, div_pow]
    field_simp
  | succ m ih =>
    funext x
    have h := smoothDirac_hermiteGeneratingSlice hn hM m x
    rw [ih] at h
    have hd : DifferentiableAt ℝ (cliffordCoordinates (cliffordPolynomialRealize n (cliffordHermite m M))) x :=
      ((cliffordPolynomialRealize_smooth _).differentiable (by simp)).differentiableAt
    rw [smoothDirac_gaussian_smul hd] at h
    rw [eq_neg_iff_add_eq_zero.1 h |> fun h' => (neg_eq_of_add_eq_zero_right h').symm,
      cliffordHermite_succ, map_sub, cliffordPolynomialRealize_polynomialPosition,
      ← smoothDirac_cliffordPolynomialRealize]
    rw [← smul_neg, neg_sub]
    rfl

/-! ### The generating function -/

/-- **The CK extension of the generalized Gaussian restricts to it**: `F_0(0, x) = e^{−|x|²/2} M(x)`. -/
theorem hermiteGeneratingSeries_zero_zero_fst (hn : 1 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (x : EuclideanPoint n) :
    hermiteGeneratingSeries n k 0 M (0, x) = gaussian x • cliffordPolynomialRealize n M x := by
  rw [hermiteGeneratingSeries_zero_fst hM, hermiteGeneratingSlice_eq hn hM, cliffordHermite_zero]

/-- **The Hermite generating function** [DSS92, III.2.5, pp. 327–332]: for `M ∈ M_k`, `n ≥ 1`,
the CK extension of `e^{−|x|²/2} M(x)` is `e^{−|x|²/2} ∑_s x₀ˢ/s! H_s(M)(x)`, the series
converging for every `(x₀, x)`. -/
theorem hasSum_hermiteGenerating (hn : 1 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (p : ℝ × EuclideanPoint n) :
    HasSum (fun s => (p.1 ^ s / s.factorial) • euclideanCliffordCoordinateEquiv n
        (gaussian p.2 • cliffordPolynomialRealize n (cliffordHermite s M) p.2))
      (euclideanCliffordCoordinateEquiv n (hermiteGeneratingSeries n k 0 M p)) := by
  have h := hasSum_hermiteGeneratingSeries_pow hM 0 p
  simp only [zero_add, hermiteGeneratingSlice_eq hn hM] at h
  exact h

/-- **The CK extension of `e^{−|x|²/2} M` is unique** among the smooth monogenic functions on
`ℝ^{n+1}` with that restriction to `x₀ = 0`. -/
theorem eq_hermiteGeneratingSeries (hn : 1 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hG : SmoothCKMonogenicOnNhd G univ)
    (h0 : ∀ x, G (0, x) = gaussian x • cliffordPolynomialRealize n M x) :
    G = hermiteGeneratingSeries n k 0 M := by
  funext p
  exact eqOn_of_smoothCKMonogenicOnNhd hn isOpen_univ isPreconnected_univ hG
    (smoothCKMonogenicOnNhd_hermiteGeneratingSeries hn hM 0) isOpen_univ subset_rfl
    (p₀ := ((0 : ℝ), 0)) (mem_univ _) rfl
    (fun q _ hq => by
      rw [show q = ((0 : ℝ), q.2) from Prod.ext hq rfl, h0,
          hermiteGeneratingSeries_zero_zero_fst hn hM])
    (mem_univ p)

/-- **The Hermite generating function, packaged** [DSS92, III.2.5]: the generalized Gaussian
`e^{−|x|²/2} M(x)`, `M ∈ M_k`, has a monogenic extension to `ℝ^{n+1}`, `n ≥ 1`, unique, and it is
`e^{−|x|²/2} ∑_s x₀ˢ/s! H_s(M)(x)`. -/
theorem existsUnique_ckExtension_gaussian (hn : 1 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) :
    ∃! F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n, SmoothCKMonogenicOnNhd F univ ∧
      (∀ x, F (0, x) = gaussian x • cliffordPolynomialRealize n M x) ∧
      ∀ p : ℝ × EuclideanPoint n, HasSum (fun s => (p.1 ^ s / s.factorial) •
        euclideanCliffordCoordinateEquiv n
          (gaussian p.2 • cliffordPolynomialRealize n (cliffordHermite s M) p.2))
        (euclideanCliffordCoordinateEquiv n (F p)) :=
  ⟨hermiteGeneratingSeries n k 0 M, ⟨smoothCKMonogenicOnNhd_hermiteGeneratingSeries hn hM 0,
    hermiteGeneratingSeries_zero_zero_fst hn hM, hasSum_hermiteGenerating hn hM⟩,
    fun _ hG => eq_hermiteGeneratingSeries hn hM hG.1 hG.2.1⟩

/-! ### The Laguerre form -/

/-- `∑ᵢ c_K(p, i) (−s)ⁱ = 2ᵖ p! L_p^{K + n/2 − 1}(s/2)`. -/
theorem sum_hermiteCoeff_mul_neg_pow (n K p : ℕ) (s : ℝ) :
    ∑ i ∈ Finset.range (p + 1), hermiteCoeff n K p i * (-s) ^ i =
      2 ^ p * p.factorial * (generalizedLaguerre (K + n / 2 - 1) p).eval (s / 2) := by
  rw [generalizedLaguerre, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hip : i ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hprod : ∏ l ∈ Finset.Ico i p, ((K : ℝ) + n / 2 - 1 + l + 1) =
      (∏ l ∈ Finset.Ico i p, hermiteFactor n K l) / 2 ^ (p - i) := by
    rw [eq_div_iff (by positivity), ← Nat.card_Ico i p, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [hermiteFactor]
    push_cast
    ring
  rw [hermiteCoeff, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    hprod, Nat.cast_choose ℝ hip]
  have h2 : (2 : ℝ) ^ p = 2 ^ i * 2 ^ (p - i) := by rw [← pow_add, Nat.add_sub_cancel' hip]
  rw [h2, neg_pow, div_pow]
  field_simp

/-- **The even Clifford–Hermite polynomials in Laguerre form** [DSS92, III.2.5, p. 332], with the sign
corrected: `H_{2p}(M) = 2ᵖ p! L_p^{k + n/2 − 1}(|x|²/2) M`. The source prints `(−2)ᵖ`. -/
theorem cliffordPolynomialRealize_cliffordHermite_two_mul {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (p : ℕ) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (cliffordHermite (2 * p) M) x =
      (2 ^ p * p.factorial * (generalizedLaguerre (k + n / 2 - 1) p).eval (euclideanNormSq x / 2)) •
        cliffordPolynomialRealize n M x := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have hsq : x ⬝ᵥ x = euclideanNormSq x := by simp [euclideanNormSq, dotProduct, sq]
  rw [(cliffordHermite_eq_hermiteSum hMh hMm p).1, hermiteEvenSum, map_sum, ←
    sum_hermiteCoeff_mul_neg_pow, Finset.sum_smul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, cliffordPolynomialRealize_polynomialPositionPower, ι_pow_eq_parity,
    ite_eq_left (even_two_mul i), show 2 * i / 2 = i by omega, smul_mul_assoc, one_mul, smul_smul,
    hsq]

/-- **The odd Clifford–Hermite polynomials in Laguerre form** [DSS92, III.2.5, p. 332], with the sign
corrected: `H_{2p+1}(M) = 2ᵖ p! x L_p^{k + n/2}(|x|²/2) M`. -/
theorem cliffordPolynomialRealize_cliffordHermite_two_mul_add_one {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (p : ℕ)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (cliffordHermite (2 * p + 1) M) x =
      (2 ^ p * p.factorial * (generalizedLaguerre (k + n / 2) p).eval (euclideanNormSq x / 2)) •
        (ιₙ x * cliffordPolynomialRealize n M x) := by
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have hsq : x ⬝ᵥ x = euclideanNormSq x := by simp [euclideanNormSq, dotProduct, sq]
  have hα : ((k + 1 : ℕ) : ℝ) + n / 2 - 1 = k + n / 2 := by push_cast; ring
  rw [(cliffordHermite_eq_hermiteSum hMh hMm p).2, hermiteOddSum, map_sum, ← hα, ←
    sum_hermiteCoeff_mul_neg_pow, Finset.sum_smul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Pi.smul_apply, cliffordPolynomialRealize_polynomialPositionPower, ι_pow_eq_parity,
    ite_eq_right (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one i)),
    show (2 * i + 1) / 2 = i by omega, smul_mul_assoc, smul_smul, hsq]

/-- **The radial Clifford–Hermite polynomials in Laguerre form** ([BDeSS05, §4],
[BDeSDeSS07, (2.1)]): `H_{2p}(x) = 2ᵖ p! L_p^{n/2−1}(|x|²/2)` and
`H_{2p+1}(x) = 2ᵖ p! L_p^{n/2}(|x|²/2) x`, for [DSS92]'s `H_s(1) = (x − ∂)ˢ 1`. -/
theorem cliffordHermite_one_laguerre (p : ℕ) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (cliffordHermite (2 * p)
        (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n))) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((n : ℝ) / 2 - 1) p).eval (euclideanNormSq x / 2)) •
        (1 : EuclideanCliffordAlgebra n) ∧
    cliffordPolynomialRealize n (cliffordHermite (2 * p + 1)
        (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n))) x =
      (2 ^ p * p.factorial * (generalizedLaguerre ((n : ℝ) / 2) p).eval (euclideanNormSq x / 2)) •
        ιₙ x := by
  have h1 : CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n) ∈
      homogeneousMonogenicSubmodule n 0 :=
    (mem_homogeneousMonogenicSubmodule _).2
      ⟨CliffordPolynomial.ofClifford_mem_degree_zero 1, polynomialDirac_ofClifford 1⟩
  have e1 := cliffordPolynomialRealize_cliffordHermite_two_mul h1 p x
  have e2 := cliffordPolynomialRealize_cliffordHermite_two_mul_add_one h1 p x
  have hr : cliffordPolynomialRealize n (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n))
      x = 1 := by
    rw [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
    simp
  simp only [hr, mul_one, Nat.cast_zero, zero_add] at e1 e2
  exact ⟨e1, e2⟩

/-- **The printed sign fails** at `p = 1`, `k = 0`: `(−2)¹ 1! L_1^{n/2−1}(|x|²/2) = |x|² − n`, while
`H_2(1) = x² + n = n − |x|²`; at `x = 0`, `−n` against `n`. -/
theorem cliffordHermite_two_ne_printedLaguerre (hn : 1 ≤ n) :
    cliffordPolynomialRealize n (cliffordHermite (2 * 1) (CliffordPolynomial.ofClifford 1)) 0 ≠
      ((-2) ^ 1 * (1 : ℕ).factorial *
          (generalizedLaguerre ((0 : ℕ) + n / 2 - 1) 1).eval
              (euclideanNormSq (0 : EuclideanPoint n) / 2)) •
        cliffordPolynomialRealize n (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)) 0 := by
  have h1 : CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n) ∈
      homogeneousMonogenicSubmodule n 0 :=
    (mem_homogeneousMonogenicSubmodule _).2
      ⟨CliffordPolynomial.ofClifford_mem_degree_zero 1, polynomialDirac_ofClifford 1⟩
  have hr : cliffordPolynomialRealize n (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n))
      0 = 1 := by
    rw [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
    simp
  have hl : (generalizedLaguerre ((0 : ℕ) + n / 2 - 1) 1).eval (euclideanNormSq (0 : EuclideanPoint n) / 2) =
      n / 2 := by
    simp [generalizedLaguerre, Finset.sum_range_succ, euclideanNormSq]
  rw [cliffordPolynomialRealize_cliffordHermite_two_mul h1, hr, hl]
  intro h
  have := smul_left_injective ℝ (one_ne_zero : (1 : EuclideanCliffordAlgebra n) ≠ 0) h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  simp at this
  linarith

/-- **The printed sign fails** in the hypergeometric form [DSS92, III.1.2.4, Theorem 2 (i), p. 309]:
`H_{2p}(P_k)(x) = (−2)ᵖ (n/2 + k)_p ₁F₁(−p, n/2 + k; −x²/2) P_k` at `p = 1`, `k = 0`, `x = 0`, where
`₁F₁(−1, n/2; 0) = 1`, gives `(−2)¹ (n/2)₁ = −n` for `H_2(1)(0) = n`. -/
theorem cliffordHermite_two_ne_printedHypergeometric (hn : 1 ≤ n) :
    cliffordPolynomialRealize n (cliffordHermite (2 * 1) (CliffordPolynomial.ofClifford 1)) 0 ≠
      ((-2) ^ 1 * (ascPochhammer ℝ 1).eval ((n : ℝ) / 2 + (0 : ℕ))) •
        cliffordPolynomialRealize n (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)) 0 := by
  have h := cliffordHermite_two_ne_printedLaguerre hn
  have hl : (generalizedLaguerre ((0 : ℕ) + n / 2 - 1) 1).eval
      (euclideanNormSq (0 : EuclideanPoint n) / 2) = n / 2 := by
    simp [generalizedLaguerre, Finset.sum_range_succ, euclideanNormSq]
  rwa [hl, show ((-2) ^ 1 * ((1 : ℕ).factorial : ℝ) * ((n : ℝ) / 2)) =
    (-2) ^ 1 * (ascPochhammer ℝ 1).eval ((n : ℝ) / 2 + (0 : ℕ)) by simp] at h

/-- **The generating function in Laguerre form** [DSS92, III.2.5, p. 332], with the sign corrected:
`CK(e^{−|x|²/2} M) = e^{−|x|²/2} ∑_ℓ (2x₀²)^ℓ ℓ!/(2ℓ)! (L_ℓ^{a−1}(|x|²/2) + x₀ x/(2ℓ + 1) L_ℓ^a(|x|²/2)) M`,
`a = k + n/2`; the source prints `(−2x₀²)^ℓ`. -/
theorem hasSum_hermiteGenerating_laguerre (hn : 1 ≤ n) {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (p : ℝ × EuclideanPoint n) :
    HasSum (fun l => euclideanCliffordCoordinateEquiv n (gaussian p.2 •
        ((2 * p.1 ^ 2) ^ l * l.factorial / (2 * l).factorial) •
          ((generalizedLaguerre (k + n / 2 - 1) l).eval (euclideanNormSq p.2 / 2) •
              cliffordPolynomialRealize n M p.2 +
            (p.1 / (2 * l + 1) * (generalizedLaguerre (k + n / 2) l).eval
                (euclideanNormSq p.2 / 2)) •
              (ιₙ p.2 * cliffordPolynomialRealize n M p.2))))
      (euclideanCliffordCoordinateEquiv n (hermiteGeneratingSeries n k 0 M p)) := by
  have hf := hasSum_hermiteGenerating hn hM p
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → EuclideanCliffordCoordinates n, f = fun s =>
      (p.1 ^ s / s.factorial) • euclideanCliffordCoordinateEquiv n
        (gaussian p.2 • cliffordPolynomialRealize n (cliffordHermite s M) p.2) := ⟨_, rfl⟩
  rw [← hfdef] at hf
  have he : HasSum (fun l => f (2 * l)) (∑' l, f (2 * l)) :=
    (hf.summable.comp_injective (i := fun l : ℕ => 2 * l) fun a b h => by simpa using h).hasSum
  have ho : HasSum (fun l => f (2 * l + 1)) (∑' l, f (2 * l + 1)) :=
    (hf.summable.comp_injective (i := fun l : ℕ => 2 * l + 1) fun a b h => by simpa using h).hasSum
  have htot := HasSum.even_add_odd (f := f) he ho
  rw [← htot.unique hf]
  refine (he.add ho).congr_fun fun l => ?_
  rw [hfdef]
  dsimp only
  rw [cliffordPolynomialRealize_cliffordHermite_two_mul hM,
    cliffordPolynomialRealize_cliffordHermite_two_mul_add_one hM, ← map_smul, ← map_smul, ← map_add]
  congr 1
  have hf2 : ((2 * l + 1).factorial : ℝ) = (2 * l + 1) * (2 * l).factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hf2]
  match_scalars <;> field_simp <;> ring

end CliffordAnalysis
