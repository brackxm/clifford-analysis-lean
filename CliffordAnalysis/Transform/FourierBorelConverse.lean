/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBorelCoefficients
public import CliffordAnalysis.FunctionTheory.PuncturedLaurent

/-!
# Every function of exponential type is a Fourier–Borel transform

[BDS82, 32.18 (i), pp. 279–280, "if"; 32.19 (i), pp. 280–282], `n + 1 ≥ 3`, at the level of
functions, in the case `R₁ ≤ R₂`. With `σ(T) = σ₊(T) − σ₋(T)` of `Transform/FourierBorelGrowth.lean`
(`fourierBorel`):

* **Theorem 32.18 (i), "if"** (`exists_fourierBorel_eq_of_laurent_coeff_le`): if `f` has the
  Laurent expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}` and for every `η > 0`
  `‖Aₖ|_S‖ ≤ K (1+η)ᵏ/(k! R₁ᵏ)`, `‖(x Bₖ)|_S‖ ≤ K ((1+η) R₂)ᵏ/k!`, then `f = σ(T)` with `T` left
  monogenic in `|u| < R₁` and in `|u| > R₂`, `T → 0` at infinity, whose Taylor and Laurent
  coefficients are `k!/σ(Sⁿ)` and `−k!/σ(Sⁿ)` times those of `f`;
* **Theorem 32.19 (i)** (`exists_fourierBorel_eq_of_exp_type`,
  `exp_type_iff_exists_fourierBorel_eq`):
  a left monogenic `f` on `ℝ^{n+1} ∖ {0}` satisfies `|f(x)| ≤ C_ε exp((1 + ε)(|x|/R₁ + R₂/|x|))`
  for every `ε > 0` (`f ∈ Exp_(r)(R₁, R₂)`) if and only if `f = σ(T)` for such a `T`
  (`T ∈ M_(r)(R₁, R₂)`): 32.17 (i) (`fourierBorel_exp_type`) for "if", and for "only if" the
  coefficient bounds of 32.11.3 (`exists_laurent_coeff_le_of_exp_type`) with 32.18 (i).

## The argument

The source: "the statement (i) then follows from the sequence representation" [BDS82, p. 280],
i.e. `T` is assembled from its coefficients. Here `T = ∑ (k!/σ(Sⁿ)) Aₖ` in `|u| < R₁` and
`T = I*g` in `|u| ≥ R₁`, `g = −∑ (k!/σ(Sⁿ)) Bₖ`, `I*g(x) = x g(x/|x|²)/|x|^{n+1}` the inversion of
`Smooth/Inversion.lean` (`smoothInversion`). On the ball of radius `s` the terms are bounded by
`C ((1+η)² s/R₁)ᵏ`, resp. `C ((1+η)² s R₂)ᵏ` (`exists_summable_bound_inner`,
`exists_summable_bound_outer`), through the sup constant `√(dim H_k/σ)` and `|Bₖ| ≤ K |x Bₖ|` on the
unit sphere; so the series are monogenic in `|u| < R₁`, resp. `|u| < 1/R₂`, by Weierstrass' theorem
and the converse Taylor theorem (`smoothMonogenicOnNhd_tsum_of_bound`), and `I*g` is monogenic in
`|u| > R₂` and tends to `0` at infinity (`tendsto_smoothInversion_cocompact`). By homogeneity
`I*g = −∑ (k!/σ(Sⁿ)) x Bₖ(x)/|x|^{n+1+2k}`, and `hasSum_laurent_fourierBorel` of
`Transform/FourierBorelCoefficients.lean` gives `σ(T) = f` term by term.

## Deviations

The library's kernel `x/|x|^{n+1}` is the negative of the source's `x̄/|x|^{m+1}`
[BDS82, 15.8.1, p. 132], so the coefficients of `T` are `k!/σ(Sⁿ)`, `−k!/σ(Sⁿ)` times those of
`f` for the source's `−k!/ω_{m+1}`, `k!/ω_{m+1}`. The modules `M_(r)(R₁, R₂)`, `Exp_(r)(R₁, R₂)`,
their sequence spaces and topologies are not formed: membership is spelled out, the equality of
32.19 (i) is one of sets of functions, and "topological isomorphism" is not formalized. Only the
case `R₁ ≤ R₂` (`T` monogenic in the complement of the closed annulus `R₁ ≤ |u| ≤ R₂`) is treated;
the case `R₁ > R₂` (an annulus) and the strict versions 32.18 (ii), 32.19 (ii) (inductive limits)
are `Transform/FourierBorelAnnulus.lean`. `T` is one function, equal to the inner series in
`|u| < R₁` and to `I*g` elsewhere; the
`L²` norms on the unit sphere stand for the source's sup norms, as in
`FunctionTheory/PuncturedLaurentGrowth.lean`. Values are in coordinates, as for `ballFluxMul`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Real
open scoped Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## Series of homogeneous monogenic polynomials on a ball -/

/-- For `q < 1` there is `η > 0` with `(1 + η)² q < 1`. -/
theorem exists_one_add_mul_self_mul_lt {q : ℝ} (hq : q < 1) :
    ∃ η, 0 < η ∧ (1 + η) * (1 + η) * q < 1 := by
  refine ⟨(1 - q) / 4, by linarith, ?_⟩
  have hd : 0 < 1 - q := by linarith
  nlinarith [mul_pos hd hd, mul_pos (mul_pos hd hd) hd]

/-- **A series of homogeneous monogenic polynomials bounded uniformly on the balls of radius
`s < R` is monogenic on the ball of radius `R`**: the M-test, Weierstrass' theorem and the converse
Taylor theorem (`monogenic_and_taylor_of_tendstoLocallyUniformlyOn`), as in
`monogenic_tsum_of_bound` for `R = ∞`. -/
theorem smoothMonogenicOnNhd_tsum_of_bound (hn : 2 ≤ n) {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k) {R : ℝ}
    (hb : ∀ s, 0 < s → s < R → ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ s →
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (P k) x)‖ ≤ u k) :
    SmoothMonogenicOnNhd
      (fun x => (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (P k) x)))
      {x | euclideanNorm x < R} := by
  intro x hx
  have hxR : euclideanNorm x < R := hx
  have hx0 := euclideanNorm_nonneg x
  obtain ⟨s, hsdef⟩ : ∃ s, s = (euclideanNorm x + R) / 2 := ⟨_, rfl⟩
  have hs : 0 < s := by rw [hsdef]; linarith
  have hsR : s < R := by rw [hsdef]; linarith
  obtain ⟨u, hu, hub⟩ := hb s hs hsR
  have hconv : TendstoLocallyUniformlyOn
      (fun N v => ∑ k ∈ Finset.range N,
        cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (P k)) v)
      (cliffordCoordinatesL2 fun x =>
        (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (P k) x)))
      atTop (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) s) := by
    have h := tendstoUniformlyOn_tsum_nat hu (s := ball (0 : EuclideanSpace ℝ (Fin (n + 1))) s)
      (f := fun k v => cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (P k)) v)
      fun k v hv => by
        refine hub k _ ?_
        rw [euclideanNorm_euclideanSpaceEquiv]
        exact (mem_ball_zero_iff.1 hv).le
    refine (h.congr_right fun v _ => ?_).tendstoLocallyUniformlyOn
    simp [cliffordCoordinatesL2, cliffordCoordinates]
  obtain ⟨⟨h2, hD⟩, -⟩ := monogenic_and_taylor_of_tendstoLocallyUniformlyOn (by omega) hP hs hconv
  have hO : IsOpen ((𝔢).symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) s) :=
    isOpen_ball.preimage (𝔢).symm.continuous
  have hsm := cliffordSmoothOn_of_monogenic hn hO h2 hD
  have hxm : x ∈ (𝔢).symm ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (n + 1))) s := by
    simp only [mem_preimage, mem_ball_zero_iff, norm_euclideanSpaceEquiv_symm]
    rw [hsdef]; linarith
  exact (smoothMonogenicOnNhd_iff_of_isOpen hO).2 ⟨hsm, hD⟩ x hxm

/-- **The inner coefficients bound the inner series**: if for every `η > 0`
`‖Aₖ|_S‖ ≤ K (1+η)ᵏ/(k! R₁ᵏ)`, then on the ball of radius `s < R₁` the terms `k! c Aₖ(x)` are
bounded by a summable sequence (geometric of ratio `(1+η)² s/R₁ < 1`). -/
theorem exists_summable_bound_inner {A : ℕ → CliffordPolynomial (n + 1)}
    (hA : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k) {R₁ : ℝ} (hR₁ : 0 < R₁)
    (hc : ∀ η > 0, ∃ K, ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 + η) ^ k / (k ! * R₁ ^ k))
    (c : ℝ) {s : ℝ} (hs : 0 < s) (hsR : s < R₁) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ s →
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (((k ! : ℝ) * c) • A k) x)‖ ≤ u k := by
  obtain ⟨η, hη, hηq⟩ := exists_one_add_mul_self_mul_lt (q := s / R₁)
    ((div_lt_one hR₁).2 hsR)
  obtain ⟨K, hK⟩ := hc η hη
  have hK0 : 0 ≤ K := by
    have h := hK 0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨S, hS0, hS⟩ := exists_sphericalHarmonicSupConst_le (n := n) hη
  obtain ⟨r, hrdef⟩ : ∃ r, r = (1 + η) * (1 + η) * (s / R₁) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrdef]; positivity
  refine ⟨fun k => |c| * K * S * r ^ k,
    (summable_geometric_of_lt_one hr0 (hrdef ▸ hηq)).mul_left _, fun k x hx => ?_⟩
  have hhom := ((mem_homogeneousMonogenicSubmodule _).1 (hA k)).1
  have hM : ∀ ω : unitSphere (n + 1),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) ((1 : ℝ) • 𝔢 ω))‖ ≤
        sphericalHarmonicSupConst (n + 1) k * ‖sphereRestrictL2 (n + 1) (A k)‖ := fun ω => by
    have h := norm_realize_smul_le (hA k) zero_le_one ω
    rwa [one_pow, one_mul] at h
  have h := norm_realize_le_of_sphere hhom one_pos hM hx
  rw [div_one] at h
  have hs0 : 0 ≤ sphericalHarmonicSupConst (n + 1) k := Real.sqrt_nonneg _
  have h' : ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)‖ ≤
      s ^ k * ((S * (1 + η) ^ k) * (K * (1 + η) ^ k / (k ! * R₁ ^ k))) :=
    h.trans (by gcongr; exacts [(hS k).1, hK k])
  rw [map_smul, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  calc (k ! : ℝ) * |c| * ‖𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)‖
      ≤ (k ! : ℝ) * |c| * (s ^ k * ((S * (1 + η) ^ k) * (K * (1 + η) ^ k / (k ! * R₁ ^ k)))) := by
        gcongr
    _ = |c| * K * S * r ^ k := by
        rw [hrdef, mul_pow, mul_pow, div_pow]
        field_simp

/-- **The outer coefficients bound the series of the Kelvin inversion**: if for every `η > 0`
`‖(x Bₖ)|_S‖ ≤ K ((1+η) R₂)ᵏ/k!`, then on the ball of radius `s` with `s R₂ < 1` the terms
`k! c Bₖ(x)` are bounded by a summable sequence: `|Bₖ| ≤ K' |x Bₖ|` on the unit sphere
(`exists_norm_realize_le_outerTerm`). -/
theorem exists_summable_bound_outer {B : ℕ → CliffordPolynomial (n + 1)}
    (hB : ∀ k, B k ∈ homogeneousMonogenicSubmodule (n + 1) k) {R₂ : ℝ} (hR₂ : 0 < R₂)
    (hc : ∀ η > 0, ∃ K, ∀ k,
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 + η) * R₂) ^ k / k !)
    (c : ℝ) {s : ℝ} (hs : 0 < s) (hsR : s * R₂ < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ s →
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (((k ! : ℝ) * c) • B k) x)‖ ≤ u k := by
  obtain ⟨η, hη, hηq⟩ := exists_one_add_mul_self_mul_lt (q := s * R₂) hsR
  obtain ⟨K, hK⟩ := hc η hη
  have hK0 : 0 ≤ K := by
    have h := hK 0
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨S, hS0, hS⟩ := exists_sphericalHarmonicSupConst_le (n := n) hη
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_norm_realize_le_outerTerm (n := n)
  obtain ⟨r, hrdef⟩ : ∃ r, r = (1 + η) * (1 + η) * (s * R₂) := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hrdef]; positivity
  refine ⟨fun k => |c| * K₀ * K * S * r ^ k,
    (summable_geometric_of_lt_one hr0 (hrdef ▸ hηq)).mul_left _, fun k x hx => ?_⟩
  have hhom := ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1
  have hs1 : 0 ≤ sphericalHarmonicSupConst (n + 1) (k + 1) := Real.sqrt_nonneg _
  have hM : ∀ ω : unitSphere (n + 1),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (B k) ((1 : ℝ) • 𝔢 ω))‖ ≤
        K₀ * (sphericalHarmonicSupConst (n + 1) (k + 1) *
          ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖) := fun ω => by
    have h1 := hK₀ k (B k) one_pos ω
    have h2 := norm_outerTerm_le (hB k) one_pos ω
    rw [one_pow, mul_one] at h1
    rw [one_pow, inv_one, one_mul] at h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hK₀0)
  have h := norm_realize_le_of_sphere hhom one_pos hM hx
  rw [div_one] at h
  have h' : ‖𝔈 (cliffordPolynomialRealize (n + 1) (B k) x)‖ ≤
      s ^ k * (K₀ * ((S * (1 + η) ^ k) * (K * ((1 + η) * R₂) ^ k / k !))) :=
    h.trans (by gcongr; exacts [(hS k).2, hK k])
  rw [map_smul, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  calc (k ! : ℝ) * |c| * ‖𝔈 (cliffordPolynomialRealize (n + 1) (B k) x)‖
      ≤ (k ! : ℝ) * |c| *
          (s ^ k * (K₀ * ((S * (1 + η) ^ k) * (K * ((1 + η) * R₂) ^ k / k !)))) := by
        gcongr
    _ = |c| * K₀ * K * S * r ^ k := by
        rw [hrdef, mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp

/-! ## The inversion in coordinates -/

/-- `E(x) = x/|x|^{n+1}` with `|x|^{n+1}` a natural power. -/
theorem cauchyKernel_eq_inv_pow_smul_ι (x : EuclideanPoint (n + 1)) :
    cauchyKernel (n + 1) x = (euclideanNorm x ^ (n + 1))⁻¹ • ι x := by
  have hx0 := euclideanNorm_nonneg x
  rw [cauchyKernel_eq_smul_ι, ← sq_euclideanNorm, ← Real.rpow_natCast (euclideanNorm x) 2,
    ← Real.rpow_mul hx0, ← Real.rpow_natCast (euclideanNorm x) (n + 1), ← Real.rpow_neg hx0]
  congr 2
  push_cast
  ring

/-! ## Theorem 32.18 (i), "if" -/

/-- **Theorem 32.18 (i), "if"** [BDS82, 32.18, pp. 279–280], `n + 1 ≥ 3`, case `R₁ ≤ R₂`: let
`f` have the Laurent expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}` with, for every
`η > 0`, `‖Aₖ|_S‖ ≤ K (1+η)ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K ((1+η) R₂)ᵏ/k!`. Then `f = σ(T)` for a
`T ∈ M_(r)(R₁, R₂)`: `T` is left monogenic in `|u| < R₁` with Taylor series
`T = ∑ (k!/σ(Sⁿ)) Aₖ`, left monogenic in `|u| > R₂` with Laurent series
`T = −∑ (k!/σ(Sⁿ)) x Bₖ(x)/|x|^{n+1+2k}`, `T → 0` at infinity, and `σ(T)(y) = f(y)` for all
`0 < ρ₁ < R₁`, `ρ₂ > R₂`, `y ≠ 0`. The source's `Pₖ T = −(k!/ω_{m+1}) Pₖ f`,
`Qₖ T = (k!/ω_{m+1}) Qₖ f`, with the opposite signs of the library's kernel. -/
theorem exists_fourierBorel_eq_of_laurent_coeff_le (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hsum : ∀ x, 0 < euclideanNorm x → ∃ a b,
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
      a + b = cliffordCoordinates f x)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂)
    (hc : ∀ η > 0, ∃ K, ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 + η) ^ k / (k ! * R₁ ^ k) ∧
      ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 + η) * R₂) ^ k / k !) :
    ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd T {u | euclideanNorm u < R₁} ∧
      SmoothMonogenicOnNhd T {u | R₂ < euclideanNorm u} ∧
      Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0) ∧
      (∀ y, euclideanNorm y < R₁ →
        HasSum (fun k => ((k ! : ℝ) / (sphereMeasure (n + 1)).real univ) •
          𝔈 (cliffordPolynomialRealize (n + 1) (A k) y)) (cliffordCoordinates T y)) ∧
      (∀ x, R₂ < euclideanNorm x →
        HasSum (fun k => (-((k ! : ℝ) / (sphereMeasure (n + 1)).real univ)) •
          𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
            (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) (cliffordCoordinates T x)) ∧
      ∀ ρ₁ ρ₂, 0 < ρ₁ → ρ₁ < R₁ → R₂ < ρ₂ → ∀ y, 0 < euclideanNorm y →
        fourierBorel ρ₁ ρ₂ T y = cliffordCoordinates f y := by
  have hR₂ : 0 < R₂ := hR₁.trans_le hR₁₂
  obtain ⟨σA, hσAdef⟩ : ∃ s, s = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hσA : 0 < σA := hσAdef ▸ sphereMeasure_real_univ_pos (Nat.succ_pos n)
  rw [← hσAdef]
  -- the coefficients of `T`
  set A' : ℕ → CliffordPolynomial (n + 1) := fun k => ((k ! : ℝ) * σA⁻¹) • A k with hA'def
  set B' : ℕ → CliffordPolynomial (n + 1) := fun k => ((k ! : ℝ) * (-σA⁻¹)) • B k with hB'def
  have hA' : ∀ k, A' k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k =>
    Submodule.smul_mem _ _ (hAB k).1
  have hB' : ∀ k, B' k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k =>
    Submodule.smul_mem _ _ (hAB k).2
  have hbA : ∀ s, 0 < s → s < R₁ → ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ s →
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (A' k) x)‖ ≤ u k := fun s hs hsR =>
    exists_summable_bound_inner (fun k => (hAB k).1) hR₁
      (fun η hη => (hc η hη).imp fun _ h k => (h k).1) σA⁻¹ hs hsR
  have hbB : ∀ s, 0 < s → s < R₂⁻¹ → ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ s →
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (B' k) x)‖ ≤ u k := fun s hs hsR =>
    exists_summable_bound_outer (fun k => (hAB k).2) hR₂
      (fun η hη => (hc η hη).imp fun _ h k => (h k).2) (-σA⁻¹) hs (by
        have h := mul_lt_mul_of_pos_right hsR hR₂
        rwa [inv_mul_cancel₀ hR₂.ne'] at h)
  have hsummable : ∀ (P : ℕ → CliffordPolynomial (n + 1)) (R : ℝ),
      (∀ s, 0 < s → s < R → ∃ u : ℕ → ℝ, Summable u ∧ ∀ k x, euclideanNorm x ≤ s →
        ‖𝔈 (cliffordPolynomialRealize (n + 1) (P k) x)‖ ≤ u k) →
      ∀ x, euclideanNorm x < R →
        Summable fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (P k) x) := by
    intro P R hP x hx
    have hx0 := euclideanNorm_nonneg x
    obtain ⟨u, hu, hub⟩ := hP ((euclideanNorm x + R) / 2) (by linarith) (by linarith)
    exact Summable.of_norm_bounded hu fun k => hub k x (by linarith)
  -- the two parts of `T`
  set g₁ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun x => (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (A' k) x)) with hg₁def
  set g₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun x => (𝔈).symm (∑' k, 𝔈 (cliffordPolynomialRealize (n + 1) (B' k) x)) with hg₂def
  have hm₁ : SmoothMonogenicOnNhd g₁ {x | euclideanNorm x < R₁} :=
    smoothMonogenicOnNhd_tsum_of_bound hn hA' hbA
  have hm₂ : SmoothMonogenicOnNhd g₂ {x | euclideanNorm x < R₂⁻¹} :=
    smoothMonogenicOnNhd_tsum_of_bound hn hB' hbB
  have hmo : SmoothMonogenicOnNhd (smoothInversion g₂) {x | R₂ < euclideanNorm x} := by
    refine hm₂.smoothInversion.mono fun x (hx : R₂ < euclideanNorm x) => ⟨?_, ?_⟩
    · exact ne_zero_of_euclideanNorm_pos (hR₂.trans hx)
    · show euclideanNorm (inversionMap x) < R₂⁻¹
      rw [euclideanNorm_inversionMap]
      exact inv_strictAnti₀ hR₂ hx
  set T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun u => if euclideanNorm u < R₁ then g₁ u else smoothInversion g₂ u with hTdef
  have hT₁ : EqOn T g₁ {u | euclideanNorm u < R₁} := fun u (hu : euclideanNorm u < R₁) => by
    simp [hTdef, hu]
  have hT₂ : EqOn T (smoothInversion g₂) {u | R₂ < euclideanNorm u} :=
    fun u (hu : R₂ < euclideanNorm u) => by
      simp [hTdef, not_lt.2 (hR₁₂.trans hu.le)]
  have hU₁ : IsOpen {u : EuclideanPoint (n + 1) | euclideanNorm u < R₁} :=
    isOpen_lt continuous_euclideanNorm continuous_const
  have hU₂ : IsOpen {u : EuclideanPoint (n + 1) | R₂ < euclideanNorm u} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hmT₁ : SmoothMonogenicOnNhd T {u | euclideanNorm u < R₁} :=
    (smoothMonogenicOnNhd_congr hU₁ hT₁).2 hm₁
  have hmT₂ : SmoothMonogenicOnNhd T {u | R₂ < euclideanNorm u} :=
    (smoothMonogenicOnNhd_congr hU₂ hT₂).2 hmo
  -- `T → 0` at infinity
  have hlim : Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0) := by
    have h0 : euclideanNorm (0 : EuclideanPoint (n + 1)) < R₂⁻¹ := by
      rw [← norm_euclideanSpaceEquiv_symm, map_zero, norm_zero]; positivity
    have hg := tendsto_smoothInversion_cocompact (n := n + 1) (by omega)
      (hm₂ 0 h0).1.continuousAt
    have hc : Tendsto (fun y : EuclideanPoint (n + 1) => ‖(𝔢).symm y‖) (cocompact _) atTop :=
      tendsto_norm_cocompact_atTop.comp (𝔢).symm.toHomeomorph.map_cocompact.le
    refine hg.congr' ((hc.eventually_gt_atTop R₂).mono fun y hy => ?_)
    rw [norm_euclideanSpaceEquiv_symm] at hy
    simp only [cliffordCoordinates_apply, hT₂ hy]
  -- the Taylor series of `T`
  have hTA : ∀ y, euclideanNorm y < R₁ →
      HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A' k) y))
        (cliffordCoordinates T y) := fun y hy => by
    rw [cliffordCoordinates_apply, hT₁ hy, hg₁def]
    simp only [LinearEquiv.apply_symm_apply]
    exact (hsummable A' R₁ hbA y hy).hasSum
  -- the Laurent series of `T`
  have hTB : ∀ x, R₂ < euclideanNorm x →
      HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B' k) x))) (cliffordCoordinates T x) := by
    intro x hx
    set ρx := euclideanNorm x
    have hρx : 0 < ρx := hR₂.trans hx
    set y := (ρx ^ 2)⁻¹ • x
    have hinv : inversionMap x = y := by
      rw [inversionMap_eq_smul, ← sq_euclideanNorm]
    have hy : euclideanNorm y < R₂⁻¹ := by
      rw [← hinv, euclideanNorm_inversionMap]; exact inv_strictAnti₀ hR₂ hx
    have hterm : ∀ k, (ρx ^ (n + 1 + 2 * k))⁻¹ •
        (ι x * cliffordPolynomialRealize (n + 1) (B' k) x) =
        (ρx ^ (n + 1))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B' k) y) := fun k => by
      rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
        ((mem_homogeneousMonogenicSubmodule _).1 (hB' k)).1, mul_smul_comm, smul_smul]
      congr 1
      rw [inv_pow, ← pow_mul, ← mul_inv, ← pow_add]
    set L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
      (ρx ^ (n + 1))⁻¹ • cliffordMulCoord (n + 1) (𝔈 (ι x))
    have hL : ∀ c : EuclideanCliffordAlgebra (n + 1),
        L (𝔈 c) = 𝔈 ((ρx ^ (n + 1))⁻¹ • (ι x * c)) := fun c => by
      simp [L, cliffordMulCoord_apply_coords, map_smul]
    have hb : HasSum
        (fun k => 𝔈 ((ρx ^ (n + 1))⁻¹ • (ι x * cliffordPolynomialRealize (n + 1) (B' k) y)))
        (L (𝔈 (g₂ y))) := by
      have h := ((hsummable B' R₂⁻¹ hbB y hy).hasSum).mapL L
      simp only [hL] at h
      simpa [g₂] using h
    simp only [hterm]
    convert hb using 1
    rw [cliffordCoordinates_apply, hT₂ hx, hL, smoothInversion, cauchyKernel_eq_inv_pow_smul_ι,
      hinv, smul_mul_assoc]
  refine ⟨T, hmT₁, hmT₂, hlim, fun y hy => ?_, fun x hx => ?_, ?_⟩
  · convert hTA y hy using 2 with k
    simp only [A', map_smul, Pi.smul_apply, div_eq_mul_inv]
  · convert hTB x hx using 2 with k
    simp only [B', map_smul, Pi.smul_apply, mul_smul_comm, smul_smul, div_eq_mul_inv, neg_mul,
      mul_neg]
    congr 2
    ring
  -- `σ(T) = f`
  intro ρ₁ ρ₂ hρ₁ h1 h2 y hy
  have hρ₂ : 0 < ρ₂ := hR₂.trans h2
  have hT₁c := (smoothMonogenicOnNhd_iff_of_isOpen hU₁).1 hmT₁
  have hT₂c := (smoothMonogenicOnNhd_iff_of_isOpen hU₂).1 hmT₂
  obtain ⟨a, b, ha, hb, hab⟩ := hasSum_laurent_fourierBorel hn hρ₁ hρ₂ hU₁ hU₂
    (fun u (hu : euclideanNorm (u - 0) ≤ ρ₁) => show euclideanNorm u < R₁ by
      rw [sub_zero] at hu; exact hu.trans_lt h1)
    (fun u (hu : ρ₂ ≤ euclideanNorm (u - 0)) => show R₂ < euclideanNorm u by
      rw [sub_zero] at hu; exact h2.trans_le hu)
    (hT₁c.1.cliffordContDiffOn 1) hT₁c.2 (hT₂c.1.cliffordContDiffOn 1) hT₂c.2 hlim hA' hB'
    (fun y hy => hTA y (hy.trans h1)) (fun x hx => hTB x (h2.trans hx))
    (ne_zero_of_euclideanNorm_pos hy)
  rw [← hσAdef] at ha hb
  obtain ⟨α, β, hα, hβ, hαβ⟩ := hsum y hy
  have hcoef : ∀ k : ℕ, σA / (k ! : ℝ) * ((k ! : ℝ) * σA⁻¹) = 1 := fun k => by
    have : (0 : ℝ) < k ! := by positivity
    field_simp
  have ha' : a = α := by
    refine ha.unique ?_
    convert hα using 2 with k
    simp only [A', map_smul, Pi.smul_apply, smul_smul]
    rw [hcoef, one_smul]
  have hb' : b = β := by
    refine hb.unique ?_
    convert hβ using 2 with k
    simp only [B', map_smul, Pi.smul_apply, mul_smul_comm, smul_smul]
    congr 1
    linear_combination (euclideanNorm y ^ (n + 1 + 2 * k))⁻¹ * hcoef k
  rw [← hab, ha', hb', hαβ]

/-! ## Theorem 32.19 (i) -/

/-- **`Exp_(r)(R₁, R₂) ⊂ σ(M_(r)(R₁, R₂))`** [BDS82, 32.19, proof, pp. 281–282], `n + 1 ≥ 3`, case
`R₁ ≤ R₂`: for `f` left monogenic of class `C¹` on `ℝ^{n+1} ∖ {0}` with, for every `ε > 0`,
`|f(x)| ≤ C_ε exp((1 + ε)(|x|/R₁ + R₂/|x|))`, there is `T` left monogenic in `|u| < R₁` and in
`|u| > R₂`, `T → 0` at infinity, with `σ(T) = f` for all `0 < ρ₁ < R₁`, `ρ₂ > R₂`: the coefficient
bounds of 32.11.3 (`exists_laurent_coeff_le_of_exp_type`) and the "if" half of 32.18 (i)
(`exists_fourierBorel_eq_of_laurent_coeff_le`). -/
theorem exists_fourierBorel_eq_of_exp_type (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x})
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂)
    (hg : ∀ ε > 0, ∃ C, ∀ x, 0 < euclideanNorm x →
      ‖cliffordCoordinates f x‖ ≤
        C * exp ((1 + ε) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x))) :
    ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd T {u | euclideanNorm u < R₁} ∧
      SmoothMonogenicOnNhd T {u | R₂ < euclideanNorm u} ∧
      Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0) ∧
      ∀ ρ₁ ρ₂, 0 < ρ₁ → ρ₁ < R₁ → R₂ < ρ₂ → ∀ y, 0 < euclideanNorm y →
        fourierBorel ρ₁ ρ₂ T y = cliffordCoordinates f y := by
  obtain ⟨A, B, hAB, hbd, hsum⟩ := exists_hasSum_laurent_punctured hn hf hD
  obtain ⟨T, h1, h2, h3, -, -, h6⟩ := exists_fourierBorel_eq_of_laurent_coeff_le hn hAB hsum hR₁
    hR₁₂ fun η hη => exists_laurent_coeff_le_of_exp_type hn hf hD hAB hbd hsum hR₁
      (hR₁.trans_le hR₁₂) hg hη
  exact ⟨T, h1, h2, h3, h6⟩

/-- **Theorem 32.19 (i)**: `σ(M_(r)(R₁, R₂)) = Exp_(r)(R₁, R₂)` [BDS82, 32.19, pp. 280–282],
`n + 1 ≥ 3`, case `R₁ ≤ R₂`, as sets of functions: a left monogenic `f` of class `C¹` on
`ℝ^{n+1} ∖ {0}` satisfies `|f(x)| ≤ C_ε exp((1 + ε)(|x|/R₁ + R₂/|x|))` for every `ε > 0` if and only
if `f = σ(T)` for some `T` left monogenic in `|u| < R₁` and in `|u| > R₂` with `T → 0` at infinity:
Theorem 32.17 (i) (`fourierBorel_exp_type`) and `exists_fourierBorel_eq_of_exp_type`. -/
theorem exp_type_iff_exists_fourierBorel_eq (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | 0 < euclideanNorm x})
    (hD : EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x})
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ ≤ R₂) :
    (∀ ε > 0, ∃ C, ∀ x, 0 < euclideanNorm x →
      ‖cliffordCoordinates f x‖ ≤ C * exp ((1 + ε) * (euclideanNorm x / R₁ + R₂ / euclideanNorm x)))
      ↔ ∃ T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd T {u | euclideanNorm u < R₁} ∧
        SmoothMonogenicOnNhd T {u | R₂ < euclideanNorm u} ∧
        Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0) ∧
        ∃ ρ₁ ρ₂, 0 < ρ₁ ∧ ρ₁ < R₁ ∧ R₂ < ρ₂ ∧ ∀ y, 0 < euclideanNorm y →
          fourierBorel ρ₁ ρ₂ T y = cliffordCoordinates f y := by
  have hR₂ : 0 < R₂ := hR₁.trans_le hR₁₂
  constructor
  · intro hg
    obtain ⟨T, h1, h2, h3, h4⟩ := exists_fourierBorel_eq_of_exp_type hn hf hD hR₁ hR₁₂ hg
    exact ⟨T, h1, h2, h3, R₁ / 2, R₂ + 1, by positivity, by linarith, by linarith,
      h4 _ _ (by positivity) (by linarith) (by linarith)⟩
  · rintro ⟨T, h1, h2, -, ρ₁, ρ₂, hρ₁, hρ₁R, hρ₂R, hσ⟩ ε hε
    have hU₁ : IsOpen {u : EuclideanPoint (n + 1) | euclideanNorm u < R₁} :=
      isOpen_lt continuous_euclideanNorm continuous_const
    have hU₂ : IsOpen {u : EuclideanPoint (n + 1) | R₂ < euclideanNorm u} :=
      isOpen_lt continuous_const continuous_euclideanNorm
    have hT₁ := (smoothMonogenicOnNhd_iff_of_isOpen hU₁).1 h1
    have hT₂ := (smoothMonogenicOnNhd_iff_of_isOpen hU₂).1 h2
    obtain ⟨C, hC⟩ := fourierBorel_exp_type hn hR₂ hρ₁ hρ₁R hρ₂R hU₁ hU₂
      (fun u hu => hu.2) (fun u hu => hu.1) (hT₁.1.cliffordContDiffOn 1) hT₁.2
      (hT₂.1.cliffordContDiffOn 1) hT₂.2 ε hε
    exact ⟨C, fun x hx => hσ x hx ▸ hC x hx⟩

end CliffordAnalysis
