/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentAnnulus
public import CliffordAnalysis.CKSmooth.HermiteGenerating
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Laurent coefficients of monogenic functions of exponential type on the punctured space

[BDS82, 32.11.3, pp. 273–274; 32.12.2–32.12.3, p. 274], `n + 1 ≥ 3`. For `f` monogenic
on `ℝ^{n+1} ∖ {0}` with Laurent series `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}`, the growth

`|f(x)| ≤ C_ε exp((1 + ε)(|x|/R₁ + R₂/|x|))`   for every `ε > 0`,

the source's `Exp_(r)(R₁, R₂)`, gives for every `η > 0` the coefficient bounds

`‖Aₖ|_S‖ ≤ K (1 + η)ᵏ/(k! R₁ᵏ)`,   `‖(x Bₖ)|_S‖ ≤ K ((1 + η) R₂)ᵏ/k!`
(`exists_laurent_coeff_le_of_exp_type`), and conversely these bounds for every `η` give the growth
for every `ε` (`exp_type_of_laurent_coeff_le`): the source's characterization of `Exp_(r)(R₁, R₂)`
by its sequence space. The strict version of 32.12, growth with `(1 − δ)` for some `δ > 0` against
coefficients with `(1 − δ')` (`exists_laurent_coeff_le_of_exp_type_lt`,
`exp_type_lt_of_laurent_coeff_le`), follows by rescaling `R₁ ↦ R₁/(1 − δ)`, `R₂ ↦ (1 − δ) R₂`.

## The argument

The coefficient bounds of `FunctionTheory/LaurentAnnulus.lean` on annuli inside the punctured space
(`laurent_coeff_le_of_punctured`), `‖Aₖ|_S‖ ≤ ρ⁻ᵏ c sup_{|x|=ρ} |f|` and
`‖(x Bₖ)|_S‖ ≤ ρ^{n+k} c sup_{|x|=ρ} |f|`, are used at `ρ = k R₁/(1+ε)` and `ρ = (1+ε) R₂/k`, where
the exponential weight is `eᵏ` times a bounded factor (`inner_weight_le`, `outer_weight_le`);
Stirling's bound `(e/k)ᵏ ≤ e √k/k!` (`exp_one_div_pow_le`, from the monotonicity of mathlib's
`stirlingSeq`) turns `ρ^{∓k} eᵏ` into `1/k!`, and `√k (1+ε)ᵏ ≤ C (1+η)ᵏ` for `ε = η/2`
(`exists_sqrt_mul_pow_le`). Conversely the terms are bounded by homogeneity and the sup constant
`√(dim H_k/σ) = O((1+δ)ᵏ)` (`exists_sphericalHarmonicSupConst_le`), summed against
`∑ cᵏ/k! = eᶜ` (`hasSum_pow_div_factorial_exp`, `CKSmooth/HermiteGenerating.lean`), and
`|x|^{−n} ≤ n! (εR₂/2)^{−n} e^{εR₂/(2|x|)}` absorbs the factor of the outer part.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Real
open scoped Nat

namespace CliffordAnalysis

open ClassicalAnalysis

/-- **Stirling's upper bound** `k! ≤ e √k (k/e)ᵏ`, `k ≥ 1`, as `(e/k)ᵏ ≤ e √k / k!`. -/
theorem exp_one_div_pow_le {k : ℕ} (hk : 1 ≤ k) :
    (exp 1 / k) ^ k ≤ exp 1 * √k / k ! := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (k - 1))
  simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add, Nat.sub_add_cancel hk] at hanti
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at hanti
  have hpos : 0 < √(2 * k) * (k / exp 1) ^ k := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)] at hanti
  have hs : √(2 * (k : ℝ)) = √2 * √k := by rw [Real.sqrt_mul (by norm_num)]
  rw [hs] at hanti
  have h2 : 0 < √(2 : ℝ) := by positivity
  have hfac : (k ! : ℝ) ≤ exp 1 * √k * (k / exp 1) ^ k := by
    have : (k ! : ℝ) * √2 ≤ exp 1 * (√2 * √k * (k / exp 1) ^ k) := by linarith
    nlinarith
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hke : (k : ℝ) ^ k = (k / exp 1) ^ k * exp 1 ^ k := by
    rw [← mul_pow, div_mul_cancel₀ _ (exp_pos 1).ne']
  rw [hke]
  have hek : 0 < exp 1 ^ k := by positivity
  nlinarith [hfac]

/-- `√k qᵏ` is bounded for `0 ≤ q < 1`. -/
theorem exists_sqrt_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C, ∀ k : ℕ, √k * q ^ k ≤ C := by
  have hs : Summable fun k : ℕ => (k : ℝ) ^ 1 * q ^ k :=
    summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_eq_abs, abs_of_nonneg hq0])
  obtain ⟨C, hC⟩ := (Nat.cofinite_eq_atTop ▸ hs.tendsto_atTop_zero).bddAbove_range_of_cofinite
  refine ⟨C + 1, fun k => ?_⟩
  have h1 : √(k : ℝ) ≤ k + 1 := by
    have := Real.sqrt_le_sqrt (show (k : ℝ) ≤ (k + 1) ^ 2 by nlinarith)
    rwa [Real.sqrt_sq (by positivity)] at this
  have h2 : (k : ℝ) ^ 1 * q ^ k ≤ C := hC ⟨k, rfl⟩
  have h3 : q ^ k ≤ 1 := pow_le_one₀ hq0 hq1.le
  have h4 : 0 ≤ q ^ k := pow_nonneg hq0 k
  calc √(k : ℝ) * q ^ k ≤ (k + 1) * q ^ k := mul_le_mul_of_nonneg_right h1 h4
    _ = (k : ℝ) ^ 1 * q ^ k + q ^ k := by ring
    _ ≤ C + 1 := by linarith

/-- The weight for the inner coefficients at `ρ = k R₁/(1+ε)`:
`ρ⁻ᵏ e^{(1+ε)(ρ/R₁ + R₂/ρ)} ≤ E e √k (1+ε)ᵏ/(k! R₁ᵏ)`, `E = e^{(1+ε)² R₂/R₁}`. -/
theorem inner_weight_le {ε R₁ R₂ : ℝ} (hε : 0 < ε) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) {k : ℕ}
    (hk : 1 ≤ k) :
    ((k * R₁ / (1 + ε))⁻¹) ^ k *
        exp ((1 + ε) * ((k * R₁ / (1 + ε)) / R₁ + R₂ / (k * R₁ / (1 + ε)))) ≤
      exp ((1 + ε) ^ 2 * R₂ / R₁) * (exp 1 * √k) * (1 + ε) ^ k / (k ! * R₁ ^ k) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 < 1 + ε := by linarith
  have hsplit : (1 + ε) * ((k * R₁ / (1 + ε)) / R₁ + R₂ / (k * R₁ / (1 + ε))) =
      k + (1 + ε) ^ 2 * R₂ / (k * R₁) := by
    field_simp
  have hcross : (1 + ε) ^ 2 * R₂ / (k * R₁) ≤ (1 + ε) ^ 2 * R₂ / R₁ := by
    rw [div_le_div_iff₀ (by positivity) hR₁]
    have : 0 ≤ (1 + ε) ^ 2 * R₂ * R₁ := by positivity
    nlinarith
  rw [hsplit, exp_add, ← exp_one_pow]
  have hst := exp_one_div_pow_le hk
  have hpow : ((k * R₁ / (1 + ε))⁻¹) ^ k * exp 1 ^ k = ((1 + ε) / R₁) ^ k * (exp 1 / k) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  calc ((k * R₁ / (1 + ε))⁻¹) ^ k * (exp 1 ^ k * exp ((1 + ε) ^ 2 * R₂ / (k * R₁)))
      = (((1 + ε) / R₁) ^ k * (exp 1 / k) ^ k) * exp ((1 + ε) ^ 2 * R₂ / (k * R₁)) := by
        rw [← hpow]; ring
    _ ≤ (((1 + ε) / R₁) ^ k * (exp 1 * √k / k !)) * exp ((1 + ε) ^ 2 * R₂ / R₁) := by
        gcongr
    _ = _ := by rw [div_pow]; field_simp

/-- The weight for the outer coefficients at `ρ = (1+ε) R₂/k`:
`ρ^{n+k} e^{(1+ε)(ρ/R₁ + R₂/ρ)} ≤ ((1+ε)R₂)ⁿ E e √k ((1+ε)R₂)ᵏ/k!`. -/
theorem outer_weight_le {ε R₁ R₂ : ℝ} (hε : 0 < ε) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (m : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    ((1 + ε) * R₂ / k) ^ (m + k) *
        exp ((1 + ε) * (((1 + ε) * R₂ / k) / R₁ + R₂ / ((1 + ε) * R₂ / k))) ≤
      ((1 + ε) * R₂) ^ m * exp ((1 + ε) ^ 2 * R₂ / R₁) * (exp 1 * √k) *
        ((1 + ε) * R₂) ^ k / k ! := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : 0 < 1 + ε := by linarith
  have hsplit : (1 + ε) * (((1 + ε) * R₂ / k) / R₁ + R₂ / ((1 + ε) * R₂ / k)) =
      (1 + ε) ^ 2 * R₂ / (k * R₁) + k := by
    field_simp
  have hcross : (1 + ε) ^ 2 * R₂ / (k * R₁) ≤ (1 + ε) ^ 2 * R₂ / R₁ := by
    rw [div_le_div_iff₀ (by positivity) hR₁]
    have : 0 ≤ (1 + ε) ^ 2 * R₂ * R₁ := by positivity
    nlinarith
  have hρ : (1 + ε) * R₂ / k ≤ (1 + ε) * R₂ := div_le_self (by positivity) hk1
  rw [hsplit, exp_add, ← exp_one_pow, pow_add]
  have hst := exp_one_div_pow_le hk
  have hpow : ((1 + ε) * R₂ / k) ^ k * exp 1 ^ k = ((1 + ε) * R₂) ^ k * (exp 1 / k) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 1
    field_simp
  calc ((1 + ε) * R₂ / k) ^ m * ((1 + ε) * R₂ / k) ^ k *
        (exp ((1 + ε) ^ 2 * R₂ / (k * R₁)) * exp 1 ^ k)
      = ((1 + ε) * R₂ / k) ^ m * exp ((1 + ε) ^ 2 * R₂ / (k * R₁)) *
          (((1 + ε) * R₂) ^ k * (exp 1 / k) ^ k) := by rw [← hpow]; ring
    _ ≤ ((1 + ε) * R₂) ^ m * exp ((1 + ε) ^ 2 * R₂ / R₁) *
          (((1 + ε) * R₂) ^ k * (exp 1 * √k / k !)) := by
        gcongr
    _ = _ := by field_simp

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

section Punctured

variable (hn : 2 ≤ n) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
  (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
  (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x})
  {A B : ℕ → CliffordPolynomial (n + 1)}
  (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
    B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
  (hbd : ∀ ρ : ℝ, 0 < ρ → ∃ C : ℕ → ℝ, Summable C ∧ ∀ k (ω : unitSphere (n + 1)),
    ‖euclideanCliffordCoordinateEquiv (n + 1)
      (cliffordPolynomialRealize (n + 1) (A k) (ρ • euclideanSpaceEquiv (n + 1) ω))‖ ≤ C k ∧
    ‖euclideanCliffordCoordinateEquiv (n + 1)
      ((euclideanNorm (ρ • euclideanSpaceEquiv (n + 1) ω) ^ (n + 1 + 2 * k))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (ρ • euclideanSpaceEquiv (n + 1) ω) *
          cliffordPolynomialRealize (n + 1) (B k) (ρ • euclideanSpaceEquiv (n + 1) ω)))‖ ≤ C k)
  (hsum : ∀ x, 0 < euclideanNorm x → ∃ a b,
    HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
      (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
    HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
      ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) x *
          cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
    a + b = cliffordCoordinates f x)
include hn hf hD hAB hbd hsum

/-- The coefficient bounds of `FunctionTheory/LaurentAnnulus.lean` on an annulus `ρ₁ ≤ |x| ≤ ρ₂`
inside the punctured space. -/
theorem laurent_coeff_le_of_punctured {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂) {M₁ M₂ : ℝ}
    (hM₁0 : 0 ≤ M₁) (hM₂0 : 0 ≤ M₂)
    (hM₁ : ∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (ρ₁ • 𝔢 ω)‖ ≤ M₁)
    (hM₂ : ∀ ω : unitSphere (n + 1), ‖cliffordCoordinates f (ρ₂ • 𝔢 ω)‖ ≤ M₂) (k : ℕ) :
    ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ ρ₂⁻¹ ^ k * (‖sphereContinuousL2 (n + 1)‖ * M₂) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤
        ρ₁ ^ (n + k) * (‖sphereContinuousL2 (n + 1)‖ * M₁) := by
  set ρ := (ρ₁ + ρ₂) / 2
  have hρ : 0 < ρ := by simp only [ρ]; linarith
  obtain ⟨C, hC, hCb⟩ := hbd ρ hρ
  refine laurent_coeff_norm_le hn (isOpen_lt continuous_const continuous_euclideanNorm) hf hD hAB
    h1 h12 (fun x hx => ?_) hC hCb (fun ω => ?_) hM₁0 hM₂0 hM₁ hM₂ k
  · have := hx.1
    rw [sub_zero] at this
    exact lt_of_lt_of_le h1 this
  · have hn0 : 0 < euclideanNorm (ρ • 𝔢 ω) := by
      rw [euclideanNorm_smul_euclideanSpaceEquiv hρ.le]; exact hρ
    obtain ⟨a, b, ha, hb, hab⟩ := hsum _ hn0
    have h := ha.add hb
    rw [hab] at h
    exact h

/-- **The Laurent coefficients of a monogenic function of exponential type on the punctured space**
[BDS82, 32.11.3, pp. 273–274, one direction]: if for every `ε > 0`,
`|f(x)| ≤ C_ε exp((1 + ε)(|x|/R₁ + R₂/|x|))`, then for every `η > 0`
`‖Aₖ|_S‖ ≤ K (1 + η)ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K ((1 + η) R₂)ᵏ/k!`: Cauchy's estimates on the
spheres of radius `k R₁/(1+ε)` and `(1+ε) R₂/k`, and Stirling's formula. -/
theorem exists_laurent_coeff_le_of_exp_type {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hg : ∀ ε > 0, ∃ C, ∀ x, 0 < euclideanNorm x →
      ‖cliffordCoordinates f x‖ ≤ C * exp ((1 + ε) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x)))
    {η : ℝ} (hη : 0 < η) :
    ∃ K, ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 + η) ^ k / (k ! * R₁ ^ k) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 + η) * R₂) ^ k / k ! := by
  set ε := η / 2
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := hg ε hε
  obtain ⟨ω₀⟩ : Nonempty (unitSphere (n + 1)) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hC0 : 0 ≤ C := by
    have h := hC (𝔢 ω₀) (by
      rw [← one_smul ℝ (𝔢 ω₀), euclideanNorm_smul_euclideanSpaceEquiv zero_le_one]; exact one_pos)
    by_contra hneg
    have : C * exp ((1 + ε) * (euclideanNorm (𝔢 ω₀) / R₁ + R₂ / euclideanNorm (𝔢 ω₀))) < 0 :=
      mul_neg_of_neg_of_pos (not_le.1 hneg) (exp_pos _)
    linarith [norm_nonneg (cliffordCoordinates f (𝔢 ω₀))]
  set c := ‖sphereContinuousL2 (n + 1)‖
  have hc0 : 0 ≤ c := norm_nonneg (sphereContinuousL2 (n + 1))
  -- the bound on the sphere of radius `ρ`
  have hsph : ∀ ρ : ℝ, 0 < ρ → ∀ ω : unitSphere (n + 1),
      ‖cliffordCoordinates f (ρ • 𝔢 ω)‖ ≤ C * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)) := by
    intro ρ hρ ω
    have hn' := euclideanNorm_smul_euclideanSpaceEquiv hρ.le ω
    have h := hC (ρ • 𝔢 ω) (by rw [hn']; exact hρ)
    rwa [hn'] at h
  have hMpos : ∀ ρ : ℝ, 0 ≤ C * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)) := fun ρ => by positivity
  set q := (1 + ε) / (1 + η)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [div_lt_one (by linarith)]; simp only [ε]; linarith
  obtain ⟨Cq, hCq⟩ := exists_sqrt_mul_pow_le hq0 hq1
  have hCq0 : 0 ≤ Cq := (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hq0 0)).trans (hCq 0)
  set E := exp ((1 + ε) ^ 2 * R₂ / R₁)
  -- `√k (1+ε)ᵏ ≤ Cq (1+η)ᵏ`
  have habs : ∀ k : ℕ, √k * (1 + ε) ^ k ≤ Cq * (1 + η) ^ k := fun k => by
    have h := hCq k
    have hη1 : 0 < (1 + η) ^ k := by positivity
    have : (1 + ε) ^ k = q ^ k * (1 + η) ^ k := by
      rw [← mul_pow]; congr 1; simp only [q]; field_simp
    rw [this, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h hη1.le
  -- constants for `k = 0`
  set K₀ := c * (C * exp ((1 + ε) * (R₁ / R₁ + R₂ / R₁)))
  set K₀' := R₂ ^ n * (c * (C * exp ((1 + ε) * (R₂ / R₁ + R₂ / R₂))))
  set KA := c * C * E * exp 1 * Cq
  set KB := ((1 + ε) * R₂) ^ n * c * C * E * exp 1 * Cq
  refine ⟨max (max K₀ K₀') (max KA KB), fun k => ⟨?_, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h := (laurent_coeff_le_of_punctured hn hf hD hAB hbd hsum (ρ₁ := R₁ / 2) (ρ₂ := R₁)
        (by positivity) (by linarith) (hMpos _) (hMpos _) (hsph _ (by positivity))
        (hsph _ hR₁) 0).1
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h ⊢
      exact h.trans ((le_max_left _ _).trans (le_max_left _ _))
    · set ρ := k * R₁ / (1 + ε)
      have hρ : 0 < ρ := by positivity
      have h := (laurent_coeff_le_of_punctured hn hf hD hAB hbd hsum (ρ₁ := ρ / 2) (ρ₂ := ρ)
        (by positivity) (by linarith) (hMpos _) (hMpos _) (hsph _ (by positivity))
        (hsph _ hρ) k).1
      have hw := inner_weight_le hε hR₁ hR₂ hk
      have hfk : (0 : ℝ) < k ! * R₁ ^ k := by positivity
      calc ‖sphereRestrictL2 (n + 1) (A k)‖
          ≤ ρ⁻¹ ^ k * (c * (C * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)))) := h
        _ = c * C * (ρ⁻¹ ^ k * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ))) := by ring
        _ ≤ c * C * (E * (exp 1 * √k) * (1 + ε) ^ k / (k ! * R₁ ^ k)) := by gcongr
        _ = c * C * E * exp 1 * (√k * (1 + ε) ^ k) / (k ! * R₁ ^ k) := by ring
        _ ≤ c * C * E * exp 1 * (Cq * (1 + η) ^ k) / (k ! * R₁ ^ k) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (habs k) (by positivity)) hfk.le
        _ = KA * (1 + η) ^ k / (k ! * R₁ ^ k) := by ring
        _ ≤ max (max K₀ K₀') (max KA KB) * (1 + η) ^ k / (k ! * R₁ ^ k) := by
            gcongr; exact (le_max_left _ _).trans (le_max_right _ _)
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h := (laurent_coeff_le_of_punctured hn hf hD hAB hbd hsum (ρ₁ := R₂) (ρ₂ := 2 * R₂)
        hR₂ (by linarith) (hMpos _) (hMpos _) (hsph _ hR₂) (hsph _ (by positivity)) 0).2
      simp only [pow_zero, add_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at h ⊢
      exact h.trans ((le_max_right _ _).trans (le_max_left _ _))
    · set ρ := (1 + ε) * R₂ / k
      have hρ : 0 < ρ := by positivity
      have h := (laurent_coeff_le_of_punctured hn hf hD hAB hbd hsum (ρ₁ := ρ) (ρ₂ := 2 * ρ)
        hρ (by linarith) (hMpos _) (hMpos _) (hsph _ hρ) (hsph _ (by positivity)) k).2
      have hw := outer_weight_le hε hR₁ hR₂ n hk
      have hfk : (0 : ℝ) < k ! := by positivity
      calc ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖
          ≤ ρ ^ (n + k) * (c * (C * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)))) := h
        _ = c * C * (ρ ^ (n + k) * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ))) := by ring
        _ ≤ c * C * (((1 + ε) * R₂) ^ n * E * (exp 1 * √k) * ((1 + ε) * R₂) ^ k / k !) := by
            gcongr
        _ = ((1 + ε) * R₂) ^ n * c * C * E * exp 1 * (√k * (1 + ε) ^ k) * R₂ ^ k / k ! := by
            rw [mul_pow (1 + ε) R₂ k]; ring
        _ ≤ ((1 + ε) * R₂) ^ n * c * C * E * exp 1 * (Cq * (1 + η) ^ k) * R₂ ^ k / k ! := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (habs k) (by positivity)) (by positivity)) hfk.le
        _ = KB * ((1 + η) * R₂) ^ k / k ! := by rw [mul_pow (1 + η) R₂ k]; ring
        _ ≤ max (max K₀ K₀') (max KA KB) * ((1 + η) * R₂) ^ k / k ! := by
            gcongr; exact (le_max_right _ _).trans (le_max_right _ _)

/-- **The strict version** [BDS82, 32.12.2–32.12.3, p. 274, one direction]: if
`|f(x)| ≤ C exp((1 − δ)(|x|/R₁ + R₂/|x|))` for some `0 < δ < 1`, then for some `δ' > 0`
`‖Aₖ|_S‖ ≤ K (1 − δ')ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K ((1 − δ') R₂)ᵏ/k!`: the case `ε = 0` of
the radii `R₁/(1 − δ)`, `(1 − δ) R₂`. -/
theorem exists_laurent_coeff_le_of_exp_type_lt {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {C : ℝ}
    (hg : ∀ x, 0 < euclideanNorm x →
      ‖cliffordCoordinates f x‖ ≤
        C * exp ((1 - δ) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x))) :
    ∃ δ', 0 < δ' ∧ δ' < 1 ∧ ∃ K, ∀ k,
      ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 - δ') ^ k / (k ! * R₁ ^ k) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 - δ') * R₂) ^ k / k ! := by
  set l := 1 - δ
  have hl : 0 < l := by simp only [l]; linarith
  have hg' : ∀ ε > 0, ∃ C', ∀ x, 0 < euclideanNorm x → ‖cliffordCoordinates f x‖ ≤
      C' * exp ((1 + ε) * (euclideanNorm x / (R₁ / l) + (l * R₂) / euclideanNorm x)) := by
    intro ε hε
    refine ⟨C, fun x hx => (hg x hx).trans ?_⟩
    have hC0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (hg x hx)
      by_contra hneg
      have : C * exp ((1 - δ) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x)) < 0 :=
        mul_neg_of_neg_of_pos (not_le.1 hneg) (exp_pos _)
      linarith
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC0
    have hu : 0 ≤ euclideanNorm x / (R₁ / l) + (l * R₂) / euclideanNorm x := by positivity
    have heq : (1 - δ) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x) =
        euclideanNorm x / (R₁ / l) + (l * R₂) / euclideanNorm x := by
      simp only [l]; field_simp
    rw [heq]
    nlinarith
  set η := δ / (2 * l)
  have hη : 0 < η := by positivity
  obtain ⟨K, hK⟩ := exists_laurent_coeff_le_of_exp_type hn hf hD hAB hbd hsum
    (R₁ := R₁ / l) (R₂ := l * R₂) (by positivity) (by positivity) hg' hη
  have hlη : l * (1 + η) = 1 - δ / 2 := by
    have h1d : (1 : ℝ) - δ ≠ 0 := by linarith
    simp only [η, l]; field_simp; ring
  refine ⟨δ / 2, by positivity, by linarith, K, fun k => ⟨?_, ?_⟩⟩
  · have h := (hK k).1
    convert h using 1
    rw [← hlη, mul_pow, div_pow]
    field_simp
  · have h := (hK k).2
    convert h using 1
    rw [← hlη]
    ring_nf

end Punctured

/-! ## The converse: from the coefficients to the growth -/

/-- A polynomial in `k` is `O((1 + δ)ᵏ)`. -/
theorem exists_succ_pow_le_mul_pow (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, ((k : ℝ) + 1) ^ m ≤ C * (1 + δ) ^ k := by
  set r := (1 + δ)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨C, hC⟩ := (Nat.cofinite_eq_atTop ▸
    (summable_succ_pow_mul_pow m hr0 hr1).tendsto_atTop_zero).bddAbove_range_of_cofinite
  have hC0 : 0 ≤ C := (by positivity : (0 : ℝ) ≤ ((0 : ℕ) + 1) ^ m * r ^ 0).trans (hC ⟨0, rfl⟩)
  refine ⟨C, hC0, fun k => ?_⟩
  have h := hC ⟨k, rfl⟩
  have hpos : 0 < (1 + δ) ^ k := by positivity
  have hrk : r ^ k * (1 + δ) ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by positivity), one_pow]
  calc ((k : ℝ) + 1) ^ m = (((k : ℝ) + 1) ^ m * r ^ k) * (1 + δ) ^ k := by
        rw [mul_assoc, hrk, mul_one]
    _ ≤ C * (1 + δ) ^ k := mul_le_mul_of_nonneg_right h hpos.le

/-- The sup constant `√(dim H_k/σ)` is `O((1 + δ)ᵏ)`, also at `k + 1`. -/
theorem exists_sphericalHarmonicSupConst_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, sphericalHarmonicSupConst (n + 1) k ≤ C * (1 + δ) ^ k ∧
      sphericalHarmonicSupConst (n + 1) (k + 1) ≤ C * (1 + δ) ^ k := by
  set σ := (sphereMeasure (n + 1)).real Set.univ
  have hσ : 0 ≤ σ := ENNReal.toReal_nonneg
  have hb : ∀ k, sphericalHarmonicSupConst (n + 1) k ≤ σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1) + 1 :=
    fun k => by
      have hd : (Module.finrank ℝ (sphericalHarmonicLp (n + 1) k) : ℝ) ≤
          ((k : ℝ) + 1) ^ (n + 1) := by
        exact_mod_cast finrank_sphericalHarmonicLp_le (Nat.succ_pos n) k
      set x := (Module.finrank ℝ (sphericalHarmonicLp (n + 1) k) : ℝ) / σ
      have hx0 : 0 ≤ x := by positivity
      have hx : x ≤ σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1) := by
        simp only [x, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hd (inv_nonneg.2 hσ)
      calc sphericalHarmonicSupConst (n + 1) k = Real.sqrt x := rfl
        _ ≤ Real.sqrt ((x + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x + 1 := Real.sqrt_sq (by linarith)
        _ ≤ _ := by linarith
  obtain ⟨C, hC0, hC⟩ := exists_succ_pow_le_mul_pow (n + 1) hδ
  refine ⟨(σ⁻¹ + 1) * 2 ^ (n + 1) * C, by positivity, fun k => ⟨?_, ?_⟩⟩
  · have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (n + 1) :=
      one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])
    have h2 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    calc sphericalHarmonicSupConst (n + 1) k ≤ σ⁻¹ * ((k : ℝ) + 1) ^ (n + 1) + 1 := hb k
      _ ≤ (σ⁻¹ + 1) * ((k : ℝ) + 1) ^ (n + 1) := by nlinarith [inv_nonneg.2 hσ]
      _ ≤ (σ⁻¹ + 1) * (2 ^ (n + 1) * ((k : ℝ) + 1) ^ (n + 1)) := by
          gcongr; nlinarith
      _ ≤ (σ⁻¹ + 1) * (2 ^ (n + 1) * (C * (1 + δ) ^ k)) := by gcongr; exact hC k
      _ = _ := by ring
  · have h1 : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ (n + 1) :=
      one_le_pow₀ (by linarith [k.cast_nonneg (α := ℝ)])
    have hk2 : ((k : ℝ) + 2) ^ (n + 1) ≤ 2 ^ (n + 1) * ((k : ℝ) + 1) ^ (n + 1) := by
      rw [← mul_pow]; gcongr; linarith [k.cast_nonneg (α := ℝ)]
    calc sphericalHarmonicSupConst (n + 1) (k + 1) ≤ σ⁻¹ * (((k + 1 : ℕ) : ℝ) + 1) ^ (n + 1) + 1 :=
          hb (k + 1)
      _ = σ⁻¹ * ((k : ℝ) + 2) ^ (n + 1) + 1 := by push_cast; ring_nf
      _ ≤ (σ⁻¹ + 1) * ((k : ℝ) + 2) ^ (n + 1) := by nlinarith [inv_nonneg.2 hσ]
      _ ≤ (σ⁻¹ + 1) * (2 ^ (n + 1) * ((k : ℝ) + 1) ^ (n + 1)) := by gcongr
      _ ≤ (σ⁻¹ + 1) * (2 ^ (n + 1) * (C * (1 + δ) ^ k)) := by gcongr; exact hC k
      _ = _ := by ring

/-- **Laurent coefficients of exponential type give exponential type** [BDS82, 32.11.3, p. 274,
the converse]: for `f` with Laurent series `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on the punctured space,
if for every `η > 0` `‖Aₖ|_S‖ ≤ K (1+η)ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K ((1+η) R₂)ᵏ/k!`, then for
every `ε > 0` `|f(x)| ≤ C exp((1 + ε)(|x|/R₁ + R₂/|x|))`: the terms are bounded by homogeneity and
the sup constant, summed against `∑ cᵏ/k! = eᶜ`, and `|x|^{−n} ≤ n! (εR₂/2)^{−n} e^{εR₂/(2|x|)}`. -/
theorem exp_type_of_laurent_coeff_le {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hsum : ∀ x, 0 < euclideanNorm x → ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
      a + b = cliffordCoordinates f x)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (hc : ∀ η > 0, ∃ K, ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 + η) ^ k / (k ! * R₁ ^ k) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 + η) * R₂) ^ k / k !) :
    ∀ ε > 0, ∃ C, ∀ x, 0 < euclideanNorm x →
      ‖cliffordCoordinates f x‖ ≤
        C * exp ((1 + ε) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x)) := by
  intro ε hε
  set a := 1 + ε / 2
  have ha1 : 1 < a := by simp only [a]; linarith
  set η := √a - 1
  have hη : 0 < η := by
    simp only [η]; rw [sub_pos, Real.lt_sqrt zero_le_one, one_pow]; exact ha1
  have hηη : (1 + η) * (1 + η) = a := by
    simp only [η, add_sub_cancel]; exact Real.mul_self_sqrt (by linarith)
  obtain ⟨K, hK⟩ := hc η hη
  have hK0 : 0 ≤ K := by
    have h := (hK 0).1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨S, hS0, hS⟩ := exists_sphericalHarmonicSupConst_le (n := n) hη
  set C₁ := K * S
  set C₂ := K * S * (n ! / (ε / 2 * R₂) ^ n)
  refine ⟨C₁ + C₂, fun x hx => ?_⟩
  set ρ := euclideanNorm x with hρdef
  obtain ⟨ω, hω⟩ := exists_eq_euclideanNorm_smul x (fun h => by
    have h0 : ρ = 0 := by rw [hρdef, h]; simp [euclideanNorm, euclideanNormSq]
    linarith)
  rw [← hρdef] at hω
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hsum x hx
  -- the inner part
  have hA : ∀ k, ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)‖ ≤
      C₁ * ((a * ρ / R₁) ^ k / k !) := fun k => by
    rw [hω]
    refine (norm_realize_smul_le (hAB k).1 hx.le ω).trans ?_
    have h1 := (hS k).1
    have h2 := (hK k).1
    have hs0 : 0 ≤ sphericalHarmonicSupConst (n + 1) k := Real.sqrt_nonneg _
    calc ρ ^ k * (sphericalHarmonicSupConst (n + 1) k * ‖sphereRestrictL2 (n + 1) (A k)‖)
        ≤ ρ ^ k * ((S * (1 + η) ^ k) * (K * (1 + η) ^ k / (k ! * R₁ ^ k))) := by gcongr
      _ = C₁ * ((a * ρ / R₁) ^ k / k !) := by
          rw [← hηη, div_pow, mul_pow, mul_pow]
          field_simp
          ring
  have hαb : ‖α‖ ≤ C₁ * exp (a * ρ / R₁) :=
    hα.norm_le_of_bounded ((hasSum_pow_div_factorial_exp (a * ρ / R₁)).mul_left C₁) hA
  -- the outer part
  have hB : ∀ k, ‖𝔈 ((ρ ^ (n + 1 + 2 * k))⁻¹ •
      (ι x * cliffordPolynomialRealize (n + 1) (B k) x))‖ ≤
      (K * S * (ρ ^ n)⁻¹) * ((a * R₂ / ρ) ^ k / k !) := fun k => by
    rw [hω]
    have hn := norm_outerTerm_le (hAB k).2 hx ω
    rw [euclideanNorm_smul_euclideanSpaceEquiv hx.le] at hn
    refine hn.trans ?_
    have h1 := (hS k).2
    have h2 := (hK k).2
    have hs0 : 0 ≤ sphericalHarmonicSupConst (n + 1) (k + 1) := Real.sqrt_nonneg _
    calc (ρ ^ (n + k))⁻¹ * (sphericalHarmonicSupConst (n + 1) (k + 1) *
          ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖)
        ≤ (ρ ^ (n + k))⁻¹ * ((S * (1 + η) ^ k) * (K * ((1 + η) * R₂) ^ k / k !)) := by gcongr
      _ = (K * S * (ρ ^ n)⁻¹) * ((a * R₂ / ρ) ^ k / k !) := by
          simp only [← hηη, div_pow, mul_pow, pow_add]
          field_simp
  have hβb : ‖β‖ ≤ (K * S * (ρ ^ n)⁻¹) * exp (a * R₂ / ρ) := by
    refine hβ.norm_le_of_bounded ((hasSum_pow_div_factorial_exp (a * R₂ / ρ)).mul_left _) ?_
    intro k
    exact hB k
  -- `ρ^{−n} ≤ n! (εR₂/2)^{−n} e^{εR₂/(2ρ)}`
  have hρn : (ρ ^ n)⁻¹ ≤ n ! / (ε / 2 * R₂) ^ n * exp (ε / 2 * R₂ / ρ) := by
    set t := ε / 2 * R₂ / ρ
    have ht : 0 ≤ t := by positivity
    have hte := Real.pow_div_factorial_le_exp t ht n
    have hρt : (ρ ^ n)⁻¹ = t ^ n / (ε / 2 * R₂) ^ n := by
      simp only [t, div_pow]; field_simp
    rw [hρt]
    have hc0 : 0 < (ε / 2 * R₂) ^ n := by positivity
    rw [div_le_iff₀ hc0]
    have hf : (0 : ℝ) < n ! := by positivity
    calc t ^ n = (t ^ n / n !) * n ! := by field_simp
      _ ≤ exp t * n ! := by gcongr
      _ = _ := by field_simp
  have hexp1 : exp (a * ρ / R₁) ≤ exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)) := by
    gcongr
    have : a * ρ / R₁ = a * (ρ / R₁) := by ring
    rw [this]
    have h0 : 0 ≤ ρ / R₁ := by positivity
    have h0' : 0 ≤ R₂ / ρ := by positivity
    simp only [a]; nlinarith
  have hexp2 : exp (ε / 2 * R₂ / ρ) * exp (a * R₂ / ρ) ≤ exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)) := by
    rw [← exp_add]
    gcongr
    have h0 : 0 ≤ ρ / R₁ := by positivity
    have : ε / 2 * R₂ / ρ + a * R₂ / ρ = (1 + ε) * (R₂ / ρ) := by simp only [a]; ring
    rw [this]; nlinarith
  calc ‖cliffordCoordinates f x‖ = ‖α + β‖ := by rw [hαβ]
    _ ≤ ‖α‖ + ‖β‖ := norm_add_le _ _
    _ ≤ C₁ * exp (a * ρ / R₁) + (K * S * (ρ ^ n)⁻¹) * exp (a * R₂ / ρ) := add_le_add hαb hβb
    _ ≤ C₁ * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)) +
          K * S * (n ! / (ε / 2 * R₂) ^ n * exp (ε / 2 * R₂ / ρ)) * exp (a * R₂ / ρ) := by
        gcongr
    _ = C₁ * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)) +
          C₂ * (exp (ε / 2 * R₂ / ρ) * exp (a * R₂ / ρ)) := by simp only [C₂]; ring
    _ ≤ C₁ * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)) + C₂ * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)) := by
        gcongr
    _ = (C₁ + C₂) * exp ((1 + ε) * (ρ / R₁ + R₂ / ρ)) := by ring

/-- **The strict version, conversely** [BDS82, 32.12.2–32.12.3, p. 274]: coefficient bounds with
`(1 − δ)`, `0 < δ < 1`, give `|f(x)| ≤ C exp((1 − δ')(|x|/R₁ + R₂/|x|))` for some `δ' > 0`. -/
theorem exp_type_lt_of_laurent_coeff_le
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hsum : ∀ x, 0 < euclideanNorm x → ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
      a + b = cliffordCoordinates f x)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {K : ℝ}
    (hK : ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 - δ) ^ k / (k ! * R₁ ^ k) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 - δ) * R₂) ^ k / k !) :
    ∃ δ', 0 < δ' ∧ δ' < 1 ∧ ∃ C, ∀ x, 0 < euclideanNorm x →
      ‖cliffordCoordinates f x‖ ≤
        C * exp ((1 - δ') * (euclideanNorm x / R₁ + R₂ / euclideanNorm x)) := by
  set l := 1 - δ
  have hl : 0 < l := by simp only [l]; linarith
  have hK0 : 0 ≤ K := by
    have h := (hK 0).1
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
    exact (norm_nonneg _).trans h
  have hc : ∀ η > 0, ∃ K', ∀ k,
      ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K' * (1 + η) ^ k / (k ! * (R₁ / l) ^ k) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤
        K' * ((1 + η) * (l * R₂)) ^ k / k ! := by
    intro η hη
    refine ⟨K, fun k => ⟨(hK k).1.trans ?_, (hK k).2.trans ?_⟩⟩
    · have h1 : (1 : ℝ) ≤ (1 + η) ^ k := one_le_pow₀ (by linarith)
      have hfk : (0 : ℝ) < k ! * R₁ ^ k := by positivity
      rw [div_pow, show (k ! : ℝ) * (R₁ ^ k / l ^ k) = (k ! * R₁ ^ k) / l ^ k by ring,
        div_div_eq_mul_div]
      rw [div_le_div_iff_of_pos_right hfk]
      have : 0 ≤ K * l ^ k := by positivity
      nlinarith
    · have h1 : (1 : ℝ) ≤ (1 + η) ^ k := one_le_pow₀ (by linarith)
      have hfk : (0 : ℝ) < k ! := by positivity
      rw [div_le_div_iff_of_pos_right hfk, mul_pow, mul_pow, mul_pow]
      have : 0 ≤ K * (l ^ k * R₂ ^ k) := by positivity
      nlinarith
  set ε := δ / (2 * l)
  have hε : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := exp_type_of_laurent_coeff_le hAB hsum (R₁ := R₁ / l) (R₂ := l * R₂)
    (by positivity) (by positivity) hc ε hε
  have hlε : (1 + ε) * l = 1 - δ / 2 := by
    have h1d : (1 : ℝ) - δ ≠ 0 := by linarith
    simp only [ε, l]; field_simp; ring
  refine ⟨δ / 2, by positivity, by linarith, C, fun x hx => (hC x hx).trans (le_of_eq ?_)⟩
  congr 2
  rw [← hlε]
  field_simp

end CliffordAnalysis
