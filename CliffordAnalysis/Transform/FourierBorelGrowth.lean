/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierBorelTransform
public import CliffordAnalysis.FunctionTheory.PuncturedLaurentGrowth

/-!
# The generalized Fourier–Borel transform `σ = σ₊ + σ₋` and its growth

[BDS82, 32.16–32.17, pp. 278–279], `n + 1 ≥ 3`, at the level of functions. With `σ₊`, `σ₋` the
sphere integrals of `Transform/FourierBorelTransform.lean`, the source defines (32.16)
`σ(T) = σ₊(T) + σ₋(T)`, which in the case `R₁ ≤ R₂` of 32.14 reads, as written out in the proof of
32.18 [BDS82, p. 280],

`σ(T)(y) = ∫_{|u|=ρ₂} H(u, y) dσ_u T(u) − ∫_{|u|=ρ₁} H(y, u) dσ_u T(u)`   (`fourierBorel ρ₁ ρ₂`),

`ρ₁ = R₁ − η`, `ρ₂ = R₂ + η`. We prove:

* **the estimate of [BDS82, 15.8.6, p. 136] in `ε`-form**:
  `|H(u, y)| ≤ C_δ |y|^{−n} e^{(1+δ)|u|/|y|}` for every `δ > 0` and all `u`, `y ≠ 0`
  (`exists_norm_laurentExpKernel_le_exp`);
* **the two growth bounds of the proof of 32.17**: `|σ₊(T)(y)| ≤ C e^{(1+δ)ρ/|y|}` on
  `ℝ^{n+1} ∖ {0}` and `|σ₋(T)(y)| ≤ C e^{(1+δ)|y|/ρ}` on `ℝ^{n+1}`, for `T` continuous on the
  sphere `|u| = ρ` (`exists_norm_fourierBorelPlus_le`, `exists_norm_fourierBorelMinus_le`), the
  source's `|σ₊(T)(y)| ≤ C′_η e^{(R₂+2η)/|y|}` and `|σ₋(T)(y)| ≤ C_η′ e^{|y|/(R₁−2η′)}`;
* **`σ(T)` is left monogenic on `ℝ^{n+1} ∖ {0}`** (`smoothMonogenicOnNhd_fourierBorel`), the
  source's `σ : M_(r)(R₁, R₂) → M_(r)(ℝ₀^{m+1}; A)` (32.16);
* **Theorem 32.17 (i)**: for radii `0 < ρ₁ < R₁`, `0 < R₂ < ρ₂` and `T` left monogenic of class
  `C¹` near `ρ₁ ≤ |u| < R₁` and near `R₂ < |u| ≤ ρ₂` (in particular for `T` monogenic in `0 < |u| <
  R₁` and in `|u| > R₂`, the case `R₁ ≤ R₂` of [BDS82, 32.3, p. 266], and for `T` monogenic in the
  annulus `R₂ < |u| < R₁`, the case `R₁ > R₂`), for every `ε > 0` `|σ(T)(y)| ≤ C_ε exp((1 +
  ε)(|y|/R₁ + R₂/|y|))` on `ℝ^{n+1} ∖ {0}` (`fourierBorel_exp_type`), that is `σ(T) ∈ Exp_(r)(R₁,
  R₂)`, in exactly the form of the hypothesis of `exists_laurent_coeff_le_of_exp_type`
  (`FunctionTheory/PuncturedLaurentGrowth.lean`, [BDS82, 32.11.3]);
* **Theorem 32.17 (ii)**: for `T` as in (i) with `R₁ + κ`, `R₂ − κ` in place of `R₁`, `R₂`, some
  `0 < κ < R₂` (a germ of `M̄_(r)(R₁, R₂)`), the strict bound
  `|σ(T)(y)| ≤ C exp((1 − δ)(|y|/R₁ + R₂/|y|))` for some `0 < δ < 1`
  (`fourierBorel_exp_type_lt`), that is `σ(T) ∈ \overline{Exp}_(r)(R₁, R₂)`, the form of the
  hypothesis of `exists_laurent_coeff_le_of_exp_type_lt` [BDS82, 32.12.2–32.12.3];
* `exists_cliffordCoordinates_eq_fourierBorel` — `σ(T)` is the coordinate vector of a function
  monogenic on `ℝ^{n+1} ∖ {0}`;
* **the Laurent coefficients of `σ(T)`** (`exists_laurent_coeff_le_fourierBorel`): `σ(T)` has a
  Laurent expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on `ℝ^{n+1} ∖ {0}` with
  `‖Aₖ|_S‖ ≤ K_η (1 + η)ᵏ/(k! R₁ᵏ)` and `‖(x Bₖ)|_S‖ ≤ K_η ((1 + η) R₂)ᵏ/k!` for every `η > 0`, the
  "only if" half of [BDS82, 32.18 (i), pp. 279–280] for the coefficients of `σ(T)`, obtained here
  through 32.17 and 32.11.3; the source's term-by-term computation is
`Transform/FourierBorelCoefficients.lean`.

## The argument

The estimate of `H` is that of `FunctionTheory/LaurentKernelEstimate.lean`,
`|qₖ(u, y)| ≤ C bₖ |u|ᵏ/|y|^{k+n}` with `bₖ` the Gegenbauer bound, together with `bₖ ≤ M_δ (1+δ)ᵏ`
(`exists_gegenbauerBound_le_one_add_pow`, `∑ bₖ (1+δ)^{−k}` converging), summed against
`∑ tᵏ/k! = eᵗ`. In the bound for `σ₊` the factor `|y|^{−n}` is absorbed by
`|y|^{−n} ≤ n! a^{−n} e^{a/|y|}` (`inv_pow_le_factorial_mul_exp`). For 32.17 the radii are moved,
by the independence of the sphere (`fourierBorelPlus_eq_of_le`, `fourierBorelMinus_eq_of_le`), to
`min ρ₂ ((1 + δ) R₂)` and `max ρ₁ (R₁/(1 + δ))` with `(1 + δ)² ≤ 1 + ε`; (ii) is (i) for `R₁ + κ`,
`R₂ − κ`.

## Deviations

As in `Transform/FourierBorelTransform.lean`, `T` is a function and `σ(T)` the difference of two
single sphere integrals; the modules `M_(r)(R₁, R₂)`, `Exp_(r)(R₁, R₂)` and their inductive limits
are not formed, and the condition `T → 0` at infinity in `M_(r)(R₁, R₂)` [BDS82, 32.3] is not needed
for the growth. The source's `σ` in the cases `R₁ > R₂` of 32.14 and `R₁ ≥ R₂` of 32.15 is
`−fourierBorel ρ ρ`, `ρ = (R₁ + R₂)/2`, and in the case `R₁ < R₂` of 32.15 it is `fourierBorel (R₁ +
η) (R₂ − η)`; the growth theorems do not need `R₁ ≤ R₂` and cover all of these (the source proves
only `R₁ ≤ R₂`: "the case `R₁ > R₂` is treated similarly"). The source's sharper 15.8.6, `|H(u, y)|
≤ C (1 + |u|/|y|)ⁿ |y|^{−n} e^{|u|/|y|}`, is used only in the `ε`-form above, which is all 32.17
needs. The converse inclusions of 32.18–32.19, at the level of functions, are
`Transform/FourierBorelConverse.lean` and `Transform/FourierBorelAnnulus.lean`. Values are in
coordinates, as for `ballFluxMul`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set Real
open scoped Nat

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## The estimate of `H(u, y)` -/

/-- `bₖ ≤ M (1 + δ)ᵏ` for every `δ > 0`: `∑ bₖ (1 + δ)^{−k}` converges. -/
theorem exists_gegenbauerBound_le_one_add_pow (N : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, ∀ k : ℕ, ((k : ℝ) + N - 2) * (gegenbauerPolynomial (((N : ℝ) - 2) / 2) k).eval 1 +
      (Polynomial.derivative (gegenbauerPolynomial (((N : ℝ) - 2) / 2) k)).eval 1 ≤
        M * (1 + δ) ^ k := by
  have h1 : |(1 : ℝ)| ≤ 1 := by simp
  have hr : |(1 + δ)⁻¹| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hA := (hasSum_add_sub_two_mul_gegenbauerPolynomial_eval_mul_pow N h1 hr).summable
  have hB :=
    (hasSum_derivative_gegenbauerPolynomial_eval_mul_pow (((N : ℝ) - 2) / 2) h1 hr).summable
  obtain ⟨M, hM⟩ := (hA.add hB).tendsto_atTop_zero.bddAbove_range
  refine ⟨M, fun k => ?_⟩
  have hk := hM ⟨k, rfl⟩
  simp only at hk
  have h2 : (0 : ℝ) < (1 + δ) ^ k := by positivity
  have : ((k : ℝ) + N - 2) * (gegenbauerPolynomial (((N : ℝ) - 2) / 2) k).eval 1 +
      (Polynomial.derivative (gegenbauerPolynomial (((N : ℝ) - 2) / 2) k)).eval 1 =
      (((k : ℝ) + N - 2) * (gegenbauerPolynomial (((N : ℝ) - 2) / 2) k).eval 1 *
          (1 + δ)⁻¹ ^ k +
        (Polynomial.derivative (gegenbauerPolynomial (((N : ℝ) - 2) / 2) k)).eval 1 *
          (1 + δ)⁻¹ ^ k) * (1 + δ) ^ k := by
    rw [← add_mul, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by positivity), one_pow, mul_one]
  rw [this]
  exact mul_le_mul_of_nonneg_right hk h2.le

/-- **The estimate of `H(u, y)`** [BDS82, 15.8.6, Proposition, p. 136, in `ε`-form], `N ≥ 3`:
for every `δ > 0`, `|H(u, y)| ≤ C |y|^{1−N} e^{(1+δ)|u|/|y|}` for all `u` and `y ≠ 0`; the source
has `C (1 + |u|/|y|)^{N−1} |y|^{1−N} e^{|u|/|y|}`. -/
theorem exists_norm_laurentExpKernel_le_exp {N : ℕ} (hN : 3 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ u y : EuclideanSpace ℝ (Fin N), y ≠ 0 →
      ‖laurentExpKernel N u y‖ ≤ C * ‖y‖ ^ (1 - (N : ℝ)) * exp ((1 + δ) * ‖u‖ / ‖y‖) := by
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_le_uniform hN
  obtain ⟨M, hM⟩ := exists_gegenbauerBound_le_one_add_pow N hδ
  refine ⟨C * max M 0, by positivity, fun u y hy => ?_⟩
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨t, htdef⟩ : ∃ t, t = (1 + δ) * ‖u‖ / ‖y‖ := ⟨_, rfl⟩
  have hterm : ∀ k : ℕ, ‖((k.factorial : ℝ))⁻¹ • laurentKernel N k u y‖ ≤
      C * max M 0 * ‖y‖ ^ (1 - (N : ℝ)) * (t ^ k / k.factorial) := fun k => by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    set b := ((k : ℝ) + N - 2) * (gegenbauerPolynomial (((N : ℝ) - 2) / 2) k).eval 1 +
      (Polynomial.derivative (gegenbauerPolynomial (((N : ℝ) - 2) / 2) k)).eval 1
    have hb : b ≤ max M 0 * (1 + δ) ^ k :=
      (hM k).trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity))
    have hyk : ‖y‖ ^ (-((k : ℝ) + N - 1)) = ‖y‖ ^ (1 - (N : ℝ)) * (‖y‖ ^ k)⁻¹ := by
      rw [show -((k : ℝ) + N - 1) = (1 - (N : ℝ)) + -(k : ℝ) by ring, Real.rpow_add hy0,
        Real.rpow_neg hy0.le, Real.rpow_natCast]
    have hX : 0 ≤ ‖u‖ ^ k * ‖y‖ ^ (-((k : ℝ) + N - 1)) := by positivity
    calc ((k.factorial : ℝ))⁻¹ * ‖laurentKernel N k u y‖
        ≤ ((k.factorial : ℝ))⁻¹ * (C * b * (‖u‖ ^ k * ‖y‖ ^ (-((k : ℝ) + N - 1)))) :=
          mul_le_mul_of_nonneg_left (hq k u y hy) (by positivity)
      _ ≤ ((k.factorial : ℝ))⁻¹ * (C * (max M 0 * (1 + δ) ^ k) *
            (‖u‖ ^ k * ‖y‖ ^ (-((k : ℝ) + N - 1)))) := by gcongr
      _ = C * max M 0 * ‖y‖ ^ (1 - (N : ℝ)) * (t ^ k / k.factorial) := by
          rw [hyk, htdef, div_pow, mul_pow]
          field_simp
  have hsum : HasSum (fun k : ℕ => C * max M 0 * ‖y‖ ^ (1 - (N : ℝ)) * (t ^ k / k.factorial))
      (C * max M 0 * ‖y‖ ^ (1 - (N : ℝ)) * exp t) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) t
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left _
  rw [← htdef]
  unfold laurentExpKernel
  exact tsum_of_norm_bounded hsum hterm

/-- `t^{−m} ≤ m! a^{−m} e^{a/t}` for `t, a > 0`: `(a/t)^m/m! ≤ e^{a/t}`. -/
theorem inv_pow_le_factorial_mul_exp {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (m : ℕ) :
    (t ^ m)⁻¹ ≤ m ! * (a ^ m)⁻¹ * exp (a / t) := by
  have h := Real.pow_div_factorial_le_exp (a / t) (div_pos ha ht).le m
  calc (t ^ m)⁻¹ = m ! * (a ^ m)⁻¹ * ((a / t) ^ m / m !) := by
        rw [div_pow]
        field_simp
    _ ≤ m ! * (a ^ m)⁻¹ * exp (a / t) := by gcongr

/-! ## The growth of `σ₊` and `σ₋` -/

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

theorem ne_zero_of_euclideanNorm_pos {y : EuclideanPoint (n + 1)} (hy : 0 < euclideanNorm y) :
    y ≠ 0 := by
  rintro rfl
  simp [euclideanNorm, euclideanNormSq] at hy

/-- **The growth of `σ₊(T)`** [BDS82, 32.17, proof, p. 279], `n + 1 ≥ 3`: for `T` continuous on the
sphere `|u| = ρ` and every `δ > 0`, `|σ₊(T)(y)| ≤ C e^{(1+δ)ρ/|y|}` on `ℝ^{n+1} ∖ {0}`; the source's
`|σ₊(T)(y)| ≤ C′_η e^{(R₂+2η)/|y|}` for `ρ = R₂ + η`. -/
theorem exists_norm_fourierBorelPlus_le (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ y : EuclideanPoint (n + 1), 0 < euclideanNorm y →
      ‖fourierBorelPlus ρ T y‖ ≤ C * exp ((1 + δ) * ρ / euclideanNorm y) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_ballFluxMul_zero_le (n := n)
  obtain ⟨C, hC, hH⟩ := exists_norm_laurentExpKernel_le_exp (N := n + 1) (by omega)
    (δ := δ / 2) (by positivity)
  obtain ⟨MT, hMT⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sphere_comp hρ.le hT).continuousOn
  obtain ⟨a, hadef⟩ : ∃ a, a = δ / 2 * ρ := ⟨_, rfl⟩
  have ha : 0 < a := by rw [hadef]; positivity
  refine ⟨ρ ^ n * B * (C * (n ! * (a ^ n)⁻¹)) * max MT 0, by positivity, fun y hy => ?_⟩
  have hy0 := ne_zero_of_euclideanNorm_pos hy
  have hyt : ‖(𝔢).symm y‖ = euclideanNorm y := norm_euclideanSpaceEquiv_symm y
  have hpow : euclideanNorm y ^ (1 - ((n + 1 : ℕ) : ℝ)) = (euclideanNorm y ^ n)⁻¹ := by
    rw [show (1 - ((n + 1 : ℕ) : ℝ)) = -(n : ℝ) by push_cast; ring, Real.rpow_neg hy.le,
      Real.rpow_natCast]
  have hk : ∀ w : unitSphere (n + 1),
      ‖cliffordCoordinates (fun u => laurentExpKernelFun (n + 1) ((𝔢).symm u) y)
        ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ ≤
          C * (n ! * (a ^ n)⁻¹ * exp (a / euclideanNorm y)) *
            exp ((1 + δ / 2) * ρ / euclideanNorm y) := fun w => by
    have h := hH ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)) ((𝔢).symm y)
      (fun h0 => hy0 ((𝔢).symm.map_eq_zero_iff.1 h0))
    rw [norm_euclideanSpaceEquiv_symm_sphere_point hρ.le, hyt, hpow] at h
    have he : cliffordCoordinates (fun u => laurentExpKernelFun (n + 1) ((𝔢).symm u) y)
        ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) =
          laurentExpKernel (n + 1) ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
            ((𝔢).symm y) := by
      simp only [cliffordCoordinates_apply, laurentExpKernelFun, hy0, ite_false,
        LinearEquiv.apply_symm_apply]
    rw [he]
    refine h.trans ?_
    have := inv_pow_le_factorial_mul_exp hy ha n
    gcongr
  have hb := hB hρ.le (by positivity) (le_max_right _ _) hk
    (fun w => (hMT w (mem_univ _)).trans (le_max_left _ _))
  refine hb.trans (le_of_eq ?_)
  have hexp : exp (a / euclideanNorm y) * exp ((1 + δ / 2) * ρ / euclideanNorm y) =
      exp ((1 + δ) * ρ / euclideanNorm y) := by
    rw [← Real.exp_add, hadef]
    congr 1
    field_simp
    ring
  rw [← hexp]
  ring

/-- **The growth of `σ₋(T)`** [BDS82, 32.17, proof, p. 279], `n + 1 ≥ 3`: for `T` continuous on the
sphere `|u| = ρ`, `ρ > 0`, and every `δ > 0`, `|σ₋(T)(y)| ≤ C e^{(1+δ)|y|/ρ}` on `ℝ^{n+1}`; the
source's `|σ₋(T)(y)| ≤ C_η′ e^{|y|/(R₁−2η′)}` for `ρ = R₁ − η′`. -/
theorem exists_norm_fourierBorelMinus_le (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C, 0 ≤ C ∧ ∀ y : EuclideanPoint (n + 1),
      ‖fourierBorelMinus ρ T y‖ ≤ C * exp ((1 + δ) * euclideanNorm y / ρ) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_ballFluxMul_zero_le (n := n)
  obtain ⟨C, hC, hH⟩ := exists_norm_laurentExpKernel_le_exp (N := n + 1) (by omega) hδ
  obtain ⟨MT, hMT⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sphere_comp hρ.le hT).continuousOn
  refine ⟨ρ ^ n * B * (C * ρ ^ (1 - ((n + 1 : ℕ) : ℝ))) * max MT 0, by positivity, fun y => ?_⟩
  have hyt : ‖(𝔢).symm y‖ = euclideanNorm y := norm_euclideanSpaceEquiv_symm y
  have hk : ∀ w : unitSphere (n + 1),
      ‖cliffordCoordinates (laurentExpKernelFun (n + 1) ((𝔢).symm y))
        ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ ≤
          C * ρ ^ (1 - ((n + 1 : ℕ) : ℝ)) * exp ((1 + δ) * euclideanNorm y / ρ) := fun w => by
    have hne : (0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w ≠ 0 := by
      rw [zero_add]; exact smul_euclideanSpaceEquiv_ne_zero hρ w
    have h := hH ((𝔢).symm y) ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
      (fun h0 => hne ((𝔢).symm.map_eq_zero_iff.1 h0))
    rw [norm_euclideanSpaceEquiv_symm_sphere_point hρ.le, hyt] at h
    simp only [cliffordCoordinates_apply, laurentExpKernelFun, hne, ite_false,
      LinearEquiv.apply_symm_apply]
    exact h
  have hb := hB hρ.le (by positivity) (le_max_right _ _) hk
    (fun w => (hMT w (mem_univ _)).trans (le_max_left _ _))
  refine hb.trans (le_of_eq ?_)
  ring

/-! ## The transform `σ` -/

/-- **The generalized Fourier–Borel transform** `σ(T) = σ₊(T) + σ₋(T)` [BDS82, 32.16, p. 278], in
the case `R₁ ≤ R₂` of 32.14 as written out in the proof of 32.18 [BDS82, p. 280]:
`σ(T)(y) = ∫_{|u|=ρ₂} H(u, y) dσ_u T(u) − ∫_{|u|=ρ₁} H(y, u) dσ_u T(u)`, in coordinates. -/
def fourierBorel (ρ₁ ρ₂ : ℝ) (T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (y : EuclideanPoint (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  fourierBorelPlus ρ₂ T y - fourierBorelMinus ρ₁ T y

/-- **`σ(T)` is left monogenic in `ℝ^{n+1} ∖ {0}`** [BDS82, 32.16, p. 278], `n + 1 ≥ 3`, for `T`
continuous on the spheres `|u| = ρ₁` and `|u| = ρ₂`. -/
theorem smoothMonogenicOnNhd_fourierBorel (hn : 2 ≤ n) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT₁ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ₁})
    (hT₂ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ₂}) :
    SmoothMonogenicOnNhd (fun y => (𝔈).symm (fourierBorel ρ₁ ρ₂ T y)) {0}ᶜ := by
  intro x hx
  have h1 := smoothMonogenicOnNhd_fourierBorelPlus hn hρ₂ hT₂ x hx
  have h2 := ((smoothMonogenic_fourierBorelMinus hn hρ₁ hT₁).smoothMonogenicAt x).real_smul (-1)
  have h := h1.add h2
  have he : (fun y => (𝔈).symm (fourierBorel ρ₁ ρ₂ T y)) = fun y =>
      (𝔈).symm (fourierBorelPlus ρ₂ T y) + (-1 : ℝ) • (𝔈).symm (fourierBorelMinus ρ₁ T y) := by
    funext y
    simp only [fourierBorel, neg_one_smul, sub_eq_add_neg, map_add, map_neg]
  rw [he]
  exact h

/-- `σ₊(T)` on the spheres `|u| = ρ` and `|u| = r`, `R < r ≤ ρ` [BDS82, 32.14–32.15, pp. 275–277],
for `T` left monogenic of class `C¹` near `R < |u| ≤ ρ`, `y ≠ 0`. -/
theorem fourierBorelPlus_eq_of_le (hn : 2 ≤ n) {R r ρ : ℝ} (hR : 0 ≤ R) (hr : R < r)
    (hrρ : r ≤ ρ) {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : {u | R < euclideanNorm u ∧ euclideanNorm u ≤ ρ} ⊆ U) (hT : CliffordContDiffOn 1 T U)
    (hDT : EqOn (smoothDirac T) 0 U) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    fourierBorelPlus ρ T y = fourierBorelPlus r T y := by
  rcases hrρ.eq_or_lt with h | h
  · rw [h]
  · refine fourierBorelPlus_eq_of_annulus hn (hR.trans_lt hr) h hU (fun x hx => hsub ?_) hT hDT hy
    have h1 : r ≤ euclideanNorm (x - 0) := hx.1
    have h2 : euclideanNorm (x - 0) ≤ ρ := hx.2
    rw [sub_zero] at h1 h2
    exact ⟨hr.trans_le h1, h2⟩

/-- `σ₋(T)` on the spheres `|u| = ρ` and `|u| = r`, `0 < ρ ≤ r < R` [BDS82, 32.14–32.15,
pp. 275–278], for `T` left monogenic of class `C¹` near `ρ ≤ |u| < R`. -/
theorem fourierBorelMinus_eq_of_le (hn : 2 ≤ n) {R r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r)
    (hr : r < R) {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : {u | ρ ≤ euclideanNorm u ∧ euclideanNorm u < R} ⊆ U) (hT : CliffordContDiffOn 1 T U)
    (hDT : EqOn (smoothDirac T) 0 U) (y : EuclideanPoint (n + 1)) :
    fourierBorelMinus ρ T y = fourierBorelMinus r T y := by
  rcases hρr.eq_or_lt with h | h
  · rw [h]
  · refine (fourierBorelMinus_eq_of_annulus hn hρ h hU (fun x hx => hsub ?_) hT hDT y).symm
    have h1 : ρ ≤ euclideanNorm (x - 0) := hx.1
    have h2 : euclideanNorm (x - 0) ≤ r := hx.2
    rw [sub_zero] at h1 h2
    exact ⟨h1, h2.trans_lt hr⟩

/-! ## Theorem 32.17 -/

/-- **Theorem 32.17 (i)**: `σ(M_(r)(R₁, R₂)) ⊂ Exp_(r)(R₁, R₂)` [BDS82, 32.17, pp. 278–279],
`n + 1 ≥ 3`: for radii `0 < ρ₁ < R₁`, `0 < R₂ < ρ₂` and `T` left monogenic of class `C¹` on open
sets `U₁ ⊇ {ρ₁ ≤ |u| < R₁}` and `U₂ ⊇ {R₂ < |u| ≤ ρ₂}`, for every `ε > 0`
`|σ(T)(y)| ≤ C_ε exp((1 + ε)(|y|/R₁ + R₂/|y|))` on `ℝ^{n+1} ∖ {0}`. For `R₁ ≤ R₂` and `T` monogenic
in `0 < |u| < R₁` and in `|u| > R₂` take `U₁ = {0 < |u| < R₁}`, `U₂ = {|u| > R₂}`; for `R₁ > R₂`
and `T` monogenic in the annulus `R₂ < |u| < R₁` take `U₁ = U₂` that annulus and `ρ₁ = ρ₂`. -/
theorem fourierBorel_exp_type (hn : 2 ≤ n) {R₁ R₂ ρ₁ ρ₂ : ℝ} (hR₂ : 0 < R₂) (hρ₁ : 0 < ρ₁)
    (h1 : ρ₁ < R₁) (h2 : R₂ < ρ₂) {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U₁ U₂ : Set (EuclideanPoint (n + 1))} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : {u | ρ₁ ≤ euclideanNorm u ∧ euclideanNorm u < R₁} ⊆ U₁)
    (hsub₂ : {u | R₂ < euclideanNorm u ∧ euclideanNorm u ≤ ρ₂} ⊆ U₂)
    (hT₁ : CliffordContDiffOn 1 T U₁) (hD₁ : EqOn (smoothDirac T) 0 U₁)
    (hT₂ : CliffordContDiffOn 1 T U₂) (hD₂ : EqOn (smoothDirac T) 0 U₂) :
    ∀ ε > 0, ∃ C, ∀ y : EuclideanPoint (n + 1), 0 < euclideanNorm y →
      ‖fourierBorel ρ₁ ρ₂ T y‖ ≤
        C * exp ((1 + ε) * (euclideanNorm y / R₁ + R₂ / euclideanNorm y)) := by
  intro ε hε
  have hR₁ : 0 < R₁ := hρ₁.trans h1
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = min 1 (ε / 3) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact min_le_left _ _
  have hδε : δ ≤ ε / 3 := by rw [hδdef]; exact min_le_right _ _
  have hsq : (1 + δ) * (1 + δ) ≤ 1 + ε := by nlinarith
  obtain ⟨r₂, hr₂def⟩ : ∃ r, r = min ρ₂ ((1 + δ) * R₂) := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁def⟩ : ∃ r, r = max ρ₁ (R₁ / (1 + δ)) := ⟨_, rfl⟩
  have hr₂ : R₂ < r₂ := by rw [hr₂def, lt_min_iff]; exact ⟨h2, by nlinarith⟩
  have hr₂ρ : r₂ ≤ ρ₂ := by rw [hr₂def]; exact min_le_left _ _
  have hr₂R : r₂ ≤ (1 + δ) * R₂ := by rw [hr₂def]; exact min_le_right _ _
  have hρr₁ : ρ₁ ≤ r₁ := by rw [hr₁def]; exact le_max_left _ _
  have hr₁R : R₁ / (1 + δ) ≤ r₁ := by rw [hr₁def]; exact le_max_right _ _
  have hr₁0 : 0 < r₁ := hρ₁.trans_le hρr₁
  have hr₁ : r₁ < R₁ := by
    rw [hr₁def, max_lt_iff, div_lt_iff₀ (by positivity)]; exact ⟨h1, by nlinarith⟩
  have hc₂ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = r₂} :=
    hT₂.continuousOn.mono fun u (hu : euclideanNorm u = r₂) => hsub₂ (by
      show R₂ < euclideanNorm u ∧ euclideanNorm u ≤ ρ₂
      rw [hu]; exact ⟨hr₂, hr₂ρ⟩)
  have hc₁ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = r₁} :=
    hT₁.continuousOn.mono fun u (hu : euclideanNorm u = r₁) => hsub₁ (by
      show ρ₁ ≤ euclideanNorm u ∧ euclideanNorm u < R₁
      rw [hu]; exact ⟨hρr₁, hr₁⟩)
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_fourierBorelPlus_le hn (hR₂.trans hr₂) hc₂ hδ
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_fourierBorelMinus_le hn hr₁0 hc₁ hδ
  refine ⟨C₂ + C₁, fun y hy => ?_⟩
  have hy0 := ne_zero_of_euclideanNorm_pos hy
  have ep : fourierBorelPlus ρ₂ T y = fourierBorelPlus r₂ T y :=
    fourierBorelPlus_eq_of_le hn hR₂.le hr₂ hr₂ρ hU₂ hsub₂ hT₂ hD₂ hy0
  have em : fourierBorelMinus ρ₁ T y = fourierBorelMinus r₁ T y :=
    fourierBorelMinus_eq_of_le hn hρ₁ hρr₁ hr₁ hU₁ hsub₁ hT₁ hD₁ y
  set t := euclideanNorm y
  set E := (1 + ε) * (t / R₁ + R₂ / t)
  have hp : (1 + δ) * r₂ / t ≤ E := by
    have h0 : 0 ≤ (1 + ε) * (t / R₁) := by positivity
    have h3 : (1 + δ) * r₂ ≤ (1 + ε) * R₂ :=
      ((mul_le_mul_of_nonneg_left hr₂R (by positivity)).trans (le_of_eq (by ring))).trans
        (mul_le_mul_of_nonneg_right hsq hR₂.le)
    calc (1 + δ) * r₂ / t ≤ (1 + ε) * R₂ / t := div_le_div_of_nonneg_right h3 hy.le
      _ ≤ E := by simp only [E]; rw [mul_add, mul_div_assoc]; linarith
  have hm : (1 + δ) * t / r₁ ≤ E := by
    have h0 : 0 ≤ (1 + ε) * (R₂ / t) := by positivity
    calc (1 + δ) * t / r₁ ≤ (1 + δ) * t / (R₁ / (1 + δ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hr₁R
      _ = (1 + δ) * (1 + δ) * t / R₁ := by field_simp
      _ ≤ (1 + ε) * t / R₁ := div_le_div_of_nonneg_right (by nlinarith) hR₁.le
      _ ≤ E := by simp only [E]; rw [mul_add, mul_div_assoc]; linarith
  calc ‖fourierBorel ρ₁ ρ₂ T y‖
      ≤ ‖fourierBorelPlus ρ₂ T y‖ + ‖fourierBorelMinus ρ₁ T y‖ := norm_sub_le _ _
    _ ≤ C₂ * exp ((1 + δ) * r₂ / t) + C₁ * exp ((1 + δ) * t / r₁) := by
        rw [ep, em]; exact add_le_add (hC₂ y hy) (hC₁ y)
    _ ≤ C₂ * exp E + C₁ * exp E := by gcongr
    _ = (C₂ + C₁) * exp E := by ring

/-- **Theorem 32.17 (ii)**: `σ(M̄_(r)(R₁, R₂)) ⊂ \overline{Exp}_(r)(R₁, R₂)`
[BDS82, 32.17, p. 278], `n + 1 ≥ 3`: for some `0 < κ < R₂`, radii `0 < ρ₁ < R₁ + κ`,
`R₂ − κ < ρ₂` and `T` left monogenic of class `C¹` on open sets `U₁ ⊇ {ρ₁ ≤ |u| < R₁ + κ}` and
`U₂ ⊇ {R₂ − κ < |u| ≤ ρ₂}` (a germ of `M̄_(r)(R₁, R₂) = lim ind M_(r)(R₁ + κ, R₂ − κ)`,
[BDS82, 32.15, p. 277]), there are `0 < δ < 1` and `C` with
`|σ(T)(y)| ≤ C exp((1 − δ)(|y|/R₁ + R₂/|y|))` on `ℝ^{n+1} ∖ {0}`: the source's "(ii) follows from
(i) by taking inductive limits". -/
theorem fourierBorel_exp_type_lt (hn : 2 ≤ n) {R₁ R₂ κ ρ₁ ρ₂ : ℝ} (hR₁ : 0 < R₁) (hκ : 0 < κ)
    (hκR : κ < R₂) (hρ₁ : 0 < ρ₁) (h1 : ρ₁ < R₁ + κ) (h2 : R₂ - κ < ρ₂)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U₁ U₂ : Set (EuclideanPoint (n + 1))} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : {u | ρ₁ ≤ euclideanNorm u ∧ euclideanNorm u < R₁ + κ} ⊆ U₁)
    (hsub₂ : {u | R₂ - κ < euclideanNorm u ∧ euclideanNorm u ≤ ρ₂} ⊆ U₂)
    (hT₁ : CliffordContDiffOn 1 T U₁) (hD₁ : EqOn (smoothDirac T) 0 U₁)
    (hT₂ : CliffordContDiffOn 1 T U₂) (hD₂ : EqOn (smoothDirac T) 0 U₂) :
    ∃ δ, 0 < δ ∧ δ < 1 ∧ ∃ C, ∀ y : EuclideanPoint (n + 1), 0 < euclideanNorm y →
      ‖fourierBorel ρ₁ ρ₂ T y‖ ≤
        C * exp ((1 - δ) * (euclideanNorm y / R₁ + R₂ / euclideanNorm y)) := by
  have hR₂ : 0 < R₂ := hκ.trans hκR
  obtain ⟨q, hqdef⟩ : ∃ q, q = max (R₁ / (R₁ + κ)) ((R₂ - κ) / R₂) := ⟨_, rfl⟩
  have hq1 : R₁ / (R₁ + κ) ≤ q := by rw [hqdef]; exact le_max_left _ _
  have hq2 : (R₂ - κ) / R₂ ≤ q := by rw [hqdef]; exact le_max_right _ _
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq1
  have hqlt : q < 1 := by
    rw [hqdef, max_lt_iff, div_lt_one (by linarith), div_lt_one hR₂]
    constructor <;> linarith
  have hq' : 0 < (1 - q) / (2 * q) := div_pos (by linarith) (by positivity)
  obtain ⟨C, hC⟩ := fourierBorel_exp_type hn (sub_pos.2 hκR) hρ₁ h1 h2 hU₁ hU₂ hsub₁ hsub₂
    hT₁ hD₁ hT₂ hD₂ ((1 - q) / (2 * q)) hq'
  refine ⟨(1 - q) / 2, by linarith, by linarith, C, fun y hy => (hC y hy).trans ?_⟩
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC y hy)
    by_contra hneg
    have : C * exp ((1 + (1 - q) / (2 * q)) * (euclideanNorm y / (R₁ + κ) +
        (R₂ - κ) / euclideanNorm y)) < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) (exp_pos _)
    linarith
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hC0
  set t := euclideanNorm y
  have hc : 1 + (1 - q) / (2 * q) = (1 + q) / (2 * q) := by field_simp; ring
  have hd : 1 - (1 - q) / 2 = (1 + q) / 2 := by ring
  rw [hc, hd]
  -- `(1+q)/(2q) · R₁/(R₁+κ) ≤ (1+q)/2` and `(1+q)/(2q) · (R₂−κ)/R₂ ≤ (1+q)/2`
  have hA : (1 + q) / (2 * q) * (t / (R₁ + κ)) ≤ (1 + q) / 2 * (t / R₁) := by
    have h : (1 + q) / (2 * q) * (t / (R₁ + κ)) =
        (1 + q) / (2 * q) * (R₁ / (R₁ + κ)) * (t / R₁) := by
      field_simp
    rw [h]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (1 + q) / (2 * q) * (R₁ / (R₁ + κ)) ≤ (1 + q) / (2 * q) * q := by gcongr
      _ = (1 + q) / 2 := by field_simp
  have hB : (1 + q) / (2 * q) * ((R₂ - κ) / t) ≤ (1 + q) / 2 * (R₂ / t) := by
    have h : (1 + q) / (2 * q) * ((R₂ - κ) / t) =
        (1 + q) / (2 * q) * ((R₂ - κ) / R₂) * (R₂ / t) := by
      field_simp
    rw [h]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (1 + q) / (2 * q) * ((R₂ - κ) / R₂) ≤ (1 + q) / (2 * q) * q := by gcongr
      _ = (1 + q) / 2 := by field_simp
  rw [mul_add, mul_add]
  exact add_le_add hA hB

/-- **`σ(T)` as a monogenic function off the origin**, `n + 1 ≥ 3`, `ρ₁, ρ₂ > 0`, `T` continuous
on `|u| = ρ₁` and `|u| = ρ₂`: the Clifford-valued `f` with coordinates `σ(T)` is `C¹` with
`∂ f = 0` on `ℝ^{n+1} ∖ {0}` (`smoothMonogenicOnNhd_fourierBorel`), the form in which the Laurent
expansion of `exists_hasSum_laurent_punctured` applies. -/
theorem exists_cliffordCoordinates_eq_fourierBorel (hn : 2 ≤ n) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hρ₂ : 0 < ρ₂) {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hc₁ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ₁})
    (hc₂ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ₂}) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ x, cliffordCoordinates f x = fourierBorel ρ₁ ρ₂ T x) ∧
      CliffordContDiffOn 1 f {x | 0 < euclideanNorm x} ∧
      EqOn (smoothDirac f) 0 {x | 0 < euclideanNorm x} := by
  set f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun y => (𝔈).symm (fourierBorel ρ₁ ρ₂ T y) with hfdef
  have hcf : ∀ x, cliffordCoordinates f x = fourierBorel ρ₁ ρ₂ T x := fun x => by
    rw [cliffordCoordinates_apply, hfdef]
    simp only [LinearEquiv.apply_symm_apply]
  have hΩ : IsOpen {x : EuclideanPoint (n + 1) | 0 < euclideanNorm x} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hm : SmoothMonogenicOnNhd f {x | 0 < euclideanNorm x} :=
    (smoothMonogenicOnNhd_fourierBorel hn hρ₁ hρ₂ hc₁ hc₂).mono fun x hx =>
      ne_zero_of_euclideanNorm_pos hx
  have hm' := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hm
  exact ⟨f, hcf, hm'.1.cliffordContDiffOn 1, hm'.2⟩

/-- **The Laurent coefficients of `σ(T)`** [BDS82, 32.18 (i), pp. 279–280, "only if"], `n + 1 ≥ 3`:
for `T` as in Theorem 32.17 (i), `σ(T)` has a Laurent expansion `∑ Aₖ + ∑ x Bₖ(x)/|x|^{n+1+2k}` on
`ℝ^{n+1} ∖ {0}` [BDS82, 32.10.3] with, for every `η > 0`, `‖Aₖ|_S‖ ≤ K (1 + η)ᵏ/(k! R₁ᵏ)` and
`‖(x Bₖ)|_S‖ ≤ K ((1 + η) R₂)ᵏ/k!`: Theorem 32.17 (i) (`fourierBorel_exp_type`) and the coefficient
bounds of 32.11.3 (`exists_laurent_coeff_le_of_exp_type`). -/
theorem exists_laurent_coeff_le_fourierBorel (hn : 2 ≤ n) {R₁ R₂ ρ₁ ρ₂ : ℝ} (hR₂ : 0 < R₂)
    (hρ₁ : 0 < ρ₁) (h1 : ρ₁ < R₁) (h2 : R₂ < ρ₂)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U₁ U₂ : Set (EuclideanPoint (n + 1))} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : {u | ρ₁ ≤ euclideanNorm u ∧ euclideanNorm u < R₁} ⊆ U₁)
    (hsub₂ : {u | R₂ < euclideanNorm u ∧ euclideanNorm u ≤ ρ₂} ⊆ U₂)
    (hT₁ : CliffordContDiffOn 1 T U₁) (hD₁ : EqOn (smoothDirac T) 0 U₁)
    (hT₂ : CliffordContDiffOn 1 T U₂) (hD₂ : EqOn (smoothDirac T) 0 U₂) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1), (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ x, 0 < euclideanNorm x → ∃ a b,
        HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (A k) x)) a ∧
        HasSum (fun k => 𝔈 ((euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
          (ι x * cliffordPolynomialRealize (n + 1) (B k) x))) b ∧
        a + b = fourierBorel ρ₁ ρ₂ T x) ∧
      ∀ η > 0, ∃ K, ∀ k, ‖sphereRestrictL2 (n + 1) (A k)‖ ≤ K * (1 + η) ^ k / (k ! * R₁ ^ k) ∧
        ‖sphereRestrictL2 (n + 1) (polynomialPosition (B k))‖ ≤ K * ((1 + η) * R₂) ^ k / k ! := by
  have hR₁ : 0 < R₁ := hρ₁.trans h1
  have hρ₂ : 0 < ρ₂ := hR₂.trans h2
  have hc₁ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ₁} :=
    hT₁.continuousOn.mono fun u (hu : euclideanNorm u = ρ₁) => hsub₁ (by
      show ρ₁ ≤ euclideanNorm u ∧ euclideanNorm u < R₁
      rw [hu]; exact ⟨le_rfl, h1⟩)
  have hc₂ : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ₂} :=
    hT₂.continuousOn.mono fun u (hu : euclideanNorm u = ρ₂) => hsub₂ (by
      show R₂ < euclideanNorm u ∧ euclideanNorm u ≤ ρ₂
      rw [hu]; exact ⟨h2, le_rfl⟩)
  obtain ⟨f, hcf, hf, hD⟩ := exists_cliffordCoordinates_eq_fourierBorel hn hρ₁ hρ₂ hc₁ hc₂
  obtain ⟨A, B, hAB, hbd, hsum⟩ := exists_hasSum_laurent_punctured hn hf hD
  refine ⟨A, B, hAB, fun x hx => ?_, fun η hη => ?_⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := hsum x hx
    exact ⟨a, b, ha, hb, hab.trans (hcf x)⟩
  · refine exists_laurent_coeff_le_of_exp_type hn hf hD hAB hbd hsum hR₁ hR₂ (fun ε hε => ?_) hη
    obtain ⟨C, hC⟩ := fourierBorel_exp_type hn hR₂ hρ₁ h1 h2 hU₁ hU₂ hsub₁ hsub₂ hT₁ hD₁ hT₂ hD₂ ε
      hε
    exact ⟨C, fun x hx => (hcf x).symm ▸ hC x hx⟩

end CliffordAnalysis
