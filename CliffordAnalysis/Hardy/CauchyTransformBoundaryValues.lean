/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.CauchyTransformCharacterization
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.MetricSpace.Holder

/-!
# One-sided boundary values of the Cauchy transform of a Hölder density

[BDS82, 27.4, p. 211], [BDS82, 27.7–27.9, pp. 212–215], for functions. The source's
representation theorem 27.4 has an existence half — every `T` is `BV f` for some `f` monogenic off
`x₀ = 0` — and 27.9 turns 27.4, 27.7 and 27.8 into isomorphisms: (i)–(ii) the boundary value map
`BV` is onto with kernel `M_{(r)}(Ω)`, (iii) `BV : M_{(r)E*} → E*_{(1)}(ℝⁿ; A)` is bijective. In
the library the boundary values are one-sided limits within `x₀ > 0` and `x₀ < 0`
(`Hardy/CauchyTransformCharacterization.lean`), and the jump of the Cauchy transform
`T̂φ` (`Hardy/CauchyTransform.lean`) was known only as a vertical limit. Here, for `φ` Hölder
continuous with compact support and `n ≥ 1`, the one-sided limits of `T̂φ` exist at every point of
`x₀ = 0` and differ by `ω_{n+1} φ`:

* `tendsto_cliffordCauchyTransform_pos`, `tendsto_cliffordCauchyTransform_neg` — `T̂φ(x)` tends to
  `(ω_{n+1}/2) φ(t) − S(0, t)` within `x₀ > 0` and to `−(ω_{n+1}/2) φ(t) − S(0, t)` within
  `x₀ < 0` as `x → (0, t)`, `S` the singular part below.
* `exists_jump_inv_smul_cliffordCauchyTransform` — **the existence half of the representation
  theorem** [BDS82, 27.4, p. 211] for such densities: `f = ω_{n+1}⁻¹ T̂φ` has one-sided limits
  `f^±` with `BV f = f⁺ − f⁻ = φ`; with `smoothCKMonogenicOnNhd_cliffordCauchyTransform`,
  `tendsto_cliffordCauchyTransform_cocompact` and the growth estimates, `f ∈ M_{(r)E*}`, so `BV` is
  onto these densities [BDS82, 27.9 (iii), p. 215].
* `eqOn_inv_smul_cliffordCauchyTransform_of_jump_eq` — **a function of `M_{(r)E*}` with
  `BV f = φ` is `ω_{n+1}⁻¹ T̂φ`**, the statement `f = B̂V f` of [BDS82, 27.8, p. 213], without the
  hypothesis of `eqOn_inv_smul_cliffordCauchyTransform` on `f − ω_{n+1}⁻¹ T̂φ`.
* `jump_eq_iff_exists_smoothCKMonogenicOnNhd` — **the kernel of `BV` is `M_{(r)}(Ω)`**
  [BDS82, 27.9 (i)–(ii), p. 215]: for `f`, `g` monogenic on `Ω ∖ {x₀ = 0}` with one-sided limits,
  `BV f = BV g` exactly when `f − g` extends to a function monogenic on `Ω`; one direction is
  `exists_smoothCKMonogenicOnNhd_eq_sub_of_jump_eq`, the other the continuity of monogenic
  functions.
* `exists_abs_pow_mul_norm_cliffordCauchyTransform_le`,
  `exists_norm_cliffordCauchyTransform_le_one_add` — the growth of `T̂φ` in the forms defining
  `M_{(r)D*}` and `M_{(r)S*}` [BDS82, 27.9, p. 214], with `k = n`: `|x₀|ⁿ ‖T̂φ(x)‖ ≤ C`, and
  `‖T̂φ(x)‖ ≤ C (1 + |x|)ⁿ (1 + 1/d(x, ∂U))ⁿ` for `U = ℝ^{n+1} ∖ ℝⁿ`, `d(x, ∂U) = |x₀|`. So the
  restriction of `ω_{n+1}⁻¹ T̂φ` to `Ω ∖ {x₀ = 0}` lies in both spaces and has `BV = φ` on
  `Ω ∩ {x₀ = 0}`: the surjectivity in (i)–(ii) for these densities.

The proof splits `T̂φ(x₀, x)` into the halves of `T̂φ(x₀, x) ∓ T̂φ(−x₀, x)`. The difference is
`J(x₀, x) = ∫ 2 (1 + |z|²)^{−(n+1)/2} φ(x − x₀ z) dz` (`cliffordCauchyTransform_sub_neg`), and `J`
is continuous on all of `ℝ^{n+1}` with `J(0, t) = ω_{n+1} φ(t)` (`continuous_cauchyJumpIntegral`).
The sum is `−2 S(x₀, x)` (`cliffordCauchyTransform_add_neg`), where, with
`E(x₀, y) + E(−x₀, y) = −2 (x₀² + |y|²)^{−(n+1)/2} y` (`ckCauchyKernel_add_neg`),

`S(x₀, x) = ∫ (x₀² + |y|²)^{−(n+1)/2} y (φ(x − y) − 1_{|y|<1} φ(x)) dy`
(`cliffordCauchySingular`);

the subtracted term integrates to `0` because `y ↦ (x₀² + |y|²)^{−(n+1)/2} y` is odd, and the
Hölder condition `|φ(x − y) − φ(x)| ≤ C |y|^r` bounds the integrand by `C' |y|^{r−n}` near `0`, so
dominated convergence makes `S` continuous on all of `ℝ^{n+1}`
(`continuous_cliffordCauchySingular`), including `x₀ = 0`. Hence
`T̂φ = J/2 − S` for `x₀ > 0` and `T̂φ = −S − J(−x₀, ·)/2` for `x₀ < 0` have the stated limits;
`−S(0, t)` is the principal value `p.v. ∫ E(0, t − s) φ(s) ds`. The splitting and the Hölder
condition are not in the source, which works with distributional boundary values.

[BDS82, 27.3, p. 210] (`F` with `DF = δ(x₀) ⊗ T` is the canonical extension of `f = F|Ω ∖ Ω̃` and
`BV f = T`) is not formalized: it concerns distributional solutions on `ℝ^{n+1}` of an equation in
the operator `D = ∂₀ + ∂ₓ`, and the distribution layer of the library is on `ℝⁿ`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped NNReal

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ### The kernel -/

/-- The vector `y ∈ ℝⁿ` as an element of the Clifford algebra, in coordinates, as a continuous
linear map. -/
def ckVectorCoordCLM (n : ℕ) : EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      CliffordAlgebra.ι (euclideanQuadraticForm n))

theorem ckVectorCoordCLM_apply (y : EuclideanPoint n) :
    ckVectorCoordCLM n y = 𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) y) := rfl

/-- `E(x₀, y) + E(−x₀, y) = −2 (x₀² + |y|²)^{−(n+1)/2} y`. -/
theorem ckCauchyKernel_add_neg (x₀ : ℝ) (y : EuclideanPoint n) :
    ckCauchyKernel n (x₀, y) + ckCauchyKernel n (-x₀, y) =
      (-2 * ckSqNorm ((x₀, y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2)) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) y := by
  have hs : ckSqNorm ((-x₀, y) : ℝ × EuclideanPoint n) = ckSqNorm (x₀, y) := by
    simp [ckSqNorm]
  rw [ckCauchyKernel_eq_smul_conj, ckCauchyKernel_eq_smul_conj, hs, ← smul_add, mul_comm,
    mul_smul]
  congr 1
  simp only [ckParavectorConj, Algebra.algebraMap_eq_smul_one]
  module

/-- `(x₀² + |y|²)^{−(n+1)/2} ≤ ‖y‖^{−(n+1)}` for `y ≠ 0`. -/
theorem ckSqNorm_rpow_le {x₀ : ℝ} {y : EuclideanPoint n} (hy : y ≠ 0) :
    ckSqNorm ((x₀, y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) ≤
      ‖y‖ ^ (-((n : ℝ) + 1)) := by
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : ‖y‖ ^ 2 ≤ ckSqNorm ((x₀, y) : ℝ × EuclideanPoint n) := by
    have := sq_norm_le_euclideanNormSq y
    show ‖y‖ ^ 2 ≤ x₀ ^ 2 + euclideanNormSq y
    nlinarith [sq_nonneg x₀]
  calc ckSqNorm ((x₀, y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2)
      ≤ (‖y‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1
          (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith)
    _ = ‖y‖ ^ (-((n : ℝ) + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy'.le]
        congr 1
        push_cast
        ring

/-! ### The singular part -/

/-- The integrand of the singular part `S` of the Cauchy transform:
`(x₀² + |y|²)^{−(n+1)/2} y (φ(x − y) − 1_{‖y‖<1} φ(x))`, `p = (x₀, x)`. -/
def cauchySingularIntegrand (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) (y : EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ckSqNorm ((p.1, y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) •
    cliffordCoordMulCLM n (ckVectorCoordCLM n y)
      (u (p.2 - y) - (ball (0 : EuclideanPoint n) 1).indicator (fun _ => u p.2) y)

/-- **The singular part of the Cauchy transform**
`S(x₀, x) = ∫ (x₀² + |y|²)^{−(n+1)/2} y (φ(x − y) − 1_{‖y‖<1} φ(x)) dy`; for `x₀ ≠ 0`,
`T̂φ(x₀, x) + T̂φ(−x₀, x) = −2 S(x₀, x)` (`cliffordCauchyTransform_add_neg`), and `−S(0, t)` is the
principal value of `∫ E(0, t − s) φ(s) ds`. -/
def cliffordCauchySingular (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ∫ y, cauchySingularIntegrand u p y

/-- `‖integrand‖ ≤ K ‖y‖^{−n} ‖φ(x − y) − 1_{‖y‖<1} φ(x)‖` for `y ≠ 0`. -/
theorem norm_cauchySingularIntegrand_le (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) {y : EuclideanPoint n} (hy : y ≠ 0) :
    ‖cauchySingularIntegrand u p y‖ ≤
      ‖cliffordCoordMulCLM n‖ * ‖ckVectorCoordCLM n‖ * ‖y‖ ^ (-(n : ℝ)) *
        ‖u (p.2 - y) - (ball (0 : EuclideanPoint n) 1).indicator (fun _ => u p.2) y‖ := by
  set v := u (p.2 - y) - (ball (0 : EuclideanPoint n) 1).indicator (fun _ => u p.2) y
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hr0 : 0 ≤ ckSqNorm ((p.1, y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) :=
    Real.rpow_nonneg (ckSqNorm_nonneg _) _
  rw [cauchySingularIntegrand, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
  have hM : ‖cliffordCoordMulCLM n (ckVectorCoordCLM n y) v‖ ≤
      ‖cliffordCoordMulCLM n‖ * (‖ckVectorCoordCLM n‖ * ‖y‖) * ‖v‖ :=
    ((cliffordCoordMulCLM n) _).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right
      (((cliffordCoordMulCLM n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((ckVectorCoordCLM n).le_opNorm _) (norm_nonneg _)))
      (norm_nonneg _))
  have hpow : ‖y‖ ^ (-((n : ℝ) + 1)) * ‖y‖ = ‖y‖ ^ (-(n : ℝ)) := by
    rw [← Real.rpow_add_one hy'.ne']
    congr 1
    ring
  calc ckSqNorm ((p.1, y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) *
        ‖cliffordCoordMulCLM n (ckVectorCoordCLM n y) v‖
      ≤ ‖y‖ ^ (-((n : ℝ) + 1)) * (‖cliffordCoordMulCLM n‖ * (‖ckVectorCoordCLM n‖ * ‖y‖) * ‖v‖) :=
        mul_le_mul (ckSqNorm_rpow_le hy) hM (norm_nonneg _) (by positivity)
    _ = ‖cliffordCoordMulCLM n‖ * ‖ckVectorCoordCLM n‖ * (‖y‖ ^ (-((n : ℝ) + 1)) * ‖y‖) *
          ‖v‖ := by ring
    _ = _ := by rw [hpow]

/-- **The dominating function**: for `φ` Hölder of exponent `r` with constant `C`, `|φ| ≤ B`,
`φ = 0` off `‖s‖ ≤ R`, and `‖x − x₁‖ ≤ 1`, the integrand of `S(x₀, x)` is at most
`K (C ‖y‖^{r−n} + B)` on the ball `‖y‖ ≤ max R 0 + ‖x₁‖ + 2` and `0` off it. -/
theorem norm_cauchySingularIntegrand_le_indicator {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u) {R B : ℝ}
    (hR : ∀ s, R < ‖s‖ → u s = 0) (hB : ∀ s, ‖u s‖ ≤ B) (x₁ : EuclideanPoint n)
    {p : ℝ × EuclideanPoint n} (hp : ‖p.2 - x₁‖ ≤ 1) (y : EuclideanPoint n) :
    ‖cauchySingularIntegrand u p y‖ ≤
      (closedBall (0 : EuclideanPoint n) (max R 0 + ‖x₁‖ + 2)).indicator
        (fun y => ‖cliffordCoordMulCLM n‖ * ‖ckVectorCoordCLM n‖ *
          (C * ‖y‖ ^ ((r : ℝ) - n) + B)) y := by
  set K := ‖cliffordCoordMulCLM n‖ * ‖ckVectorCoordCLM n‖
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hbd0 : 0 ≤ (closedBall (0 : EuclideanPoint n) (max R 0 + ‖x₁‖ + 2)).indicator
      (fun y => K * (C * ‖y‖ ^ ((r : ℝ) - n) + B)) y :=
    indicator_nonneg (fun y _ => by positivity) y
  by_cases hy0 : y = 0
  · subst hy0
    simp only [cauchySingularIntegrand, map_zero, zero_apply, smul_zero,
      norm_zero]
    exact hbd0
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hp2 : ‖p.2‖ ≤ ‖x₁‖ + 1 := by
    have := norm_le_norm_add_norm_sub' p.2 x₁
    linarith
  by_cases hyR : ‖y‖ ≤ max R 0 + ‖x₁‖ + 2
  · rw [indicator_of_mem (mem_closedBall_zero_iff.2 hyR)]
    refine (norm_cauchySingularIntegrand_le u p hy0).trans ?_
    by_cases hb : y ∈ ball (0 : EuclideanPoint n) 1
    · rw [indicator_of_mem hb]
      have hb' : ‖y‖ < 1 := mem_ball_zero_iff.1 hb
      have hH : ‖u (p.2 - y) - u p.2‖ ≤ C * ‖y‖ ^ (r : ℝ) := by
        have := hu.dist_le (p.2 - y) p.2
        rwa [dist_eq_norm, dist_eq_norm, sub_sub_cancel_left, norm_neg] at this
      have hpow : ‖y‖ ^ (-(n : ℝ)) * ‖y‖ ^ (r : ℝ) = ‖y‖ ^ ((r : ℝ) - n) := by
        rw [← Real.rpow_add hy']
        congr 1
        ring
      calc K * ‖y‖ ^ (-(n : ℝ)) * ‖u (p.2 - y) - u p.2‖
          ≤ K * ‖y‖ ^ (-(n : ℝ)) * (C * ‖y‖ ^ (r : ℝ)) := by gcongr
        _ = K * (C * (‖y‖ ^ (-(n : ℝ)) * ‖y‖ ^ (r : ℝ))) := by ring
        _ = K * (C * ‖y‖ ^ ((r : ℝ) - n)) := by rw [hpow]
        _ ≤ K * (C * ‖y‖ ^ ((r : ℝ) - n) + B) := by
            have : 0 ≤ K := by positivity
            nlinarith
    · rw [indicator_of_notMem hb, sub_zero]
      have hb' : 1 ≤ ‖y‖ := by
        rw [mem_ball_zero_iff, not_lt] at hb
        exact hb
      have hpow : ‖y‖ ^ (-(n : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hb' (by simp)
      have hK : 0 ≤ K := by positivity
      have hC : 0 ≤ (C : ℝ) * ‖y‖ ^ ((r : ℝ) - n) := by positivity
      calc K * ‖y‖ ^ (-(n : ℝ)) * ‖u (p.2 - y)‖ ≤ K * 1 * B := by
            gcongr
            exact hB _
        _ ≤ K * (C * ‖y‖ ^ ((r : ℝ) - n) + B) := by nlinarith
  · rw [indicator_of_notMem (by rwa [mem_closedBall_zero_iff])]
    have hb : y ∉ ball (0 : EuclideanPoint n) 1 := by
      rw [mem_ball_zero_iff]
      have : (0 : ℝ) ≤ max R 0 + ‖x₁‖ := by positivity
      linarith
    have hu0 : u (p.2 - y) = 0 := by
      refine hR _ ?_
      have h1 := norm_sub_norm_le y p.2
      rw [← norm_neg (y - p.2), neg_sub] at h1
      have h2 := le_max_left R 0
      linarith
    simp [cauchySingularIntegrand, indicator_of_notMem hb, hu0]

/-- The dominating function is integrable, `n ≥ 1`, `r > 0`: `‖y‖^{r−n}` is locally integrable on
`ℝⁿ`. -/
theorem integrable_cauchySingularBound (hn : 1 ≤ n) {r : ℝ≥0} (hr : 0 < r) (K C B R' : ℝ) :
    Integrable ((closedBall (0 : EuclideanPoint n) R').indicator
      (fun y => K * (C * ‖y‖ ^ ((r : ℝ) - n) + B))) := by
  have hr' : (0 : ℝ) < r := hr
  have hloc : LocallyIntegrable (fun y : EuclideanPoint n => ‖y‖ ^ ((r : ℝ) - n)) volume := by
    refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := n - r)
      (by rw [Module.finrank_fin_fun]; exact hn)
      (by rw [Module.finrank_fin_fun]; linarith) (Eventually.of_forall fun y => ?_)
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), one_mul, neg_sub]
  have hon : IntegrableOn (fun y : EuclideanPoint n => K * (C * ‖y‖ ^ ((r : ℝ) - n) + B))
      (closedBall 0 R') :=
    (((hloc.integrableOn_isCompact (isCompact_closedBall 0 R')).const_mul C).add
      (continuous_const.locallyIntegrable.integrableOn_isCompact
        (isCompact_closedBall 0 R'))).const_mul K
  exact (integrable_indicator_iff measurableSet_closedBall).2 hon

theorem aestronglyMeasurable_cauchySingularIntegrand
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (p : ℝ × EuclideanPoint n) : AEStronglyMeasurable (cauchySingularIntegrand u p) := by
  have h1 : Measurable fun y : EuclideanPoint n =>
      ckSqNorm ((p.1, y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) := by
    have : Continuous fun y : EuclideanPoint n => ckSqNorm ((p.1, y) : ℝ × EuclideanPoint n) := by
      unfold ckSqNorm euclideanSqNorm euclideanNormSq
      fun_prop
    exact this.measurable.pow_const _
  have h2 : Measurable fun y : EuclideanPoint n =>
      u (p.2 - y) - (ball (0 : EuclideanPoint n) 1).indicator (fun _ => u p.2) y :=
    (hu.comp (by fun_prop)).measurable.sub (measurable_const.indicator measurableSet_ball)
  have h3 : Continuous fun q : EuclideanPoint n × EuclideanCliffordCoordinates n =>
      cliffordCoordMulCLM n (ckVectorCoordCLM n q.1) q.2 :=
    ((cliffordCoordMulCLM n).continuous.comp
      ((ckVectorCoordCLM n).continuous.comp continuous_fst)).clm_apply continuous_snd
  exact (h1.smul (h3.measurable.comp (measurable_id.prodMk h2))).aestronglyMeasurable

/-- For `y` fixed the integrand of `S` is continuous in `(x₀, x)`. -/
theorem continuous_cauchySingularIntegrand_left
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (y : EuclideanPoint n) :
    Continuous fun p : ℝ × EuclideanPoint n => cauchySingularIntegrand u p y := by
  by_cases hy : y = 0
  · subst hy
    simp only [cauchySingularIntegrand, map_zero, zero_apply, smul_zero]
    exact continuous_const
  have hpos : ∀ p : ℝ × EuclideanPoint n, 0 < ckSqNorm ((p.1, y) : ℝ × EuclideanPoint n) :=
    fun p => ckSqNorm_pos fun h => hy (congrArg Prod.snd h)
  have hr : Continuous fun p : ℝ × EuclideanPoint n =>
      ckSqNorm ((p.1, y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) := by
    have : Continuous fun p : ℝ × EuclideanPoint n =>
        ckSqNorm ((p.1, y) : ℝ × EuclideanPoint n) := by
      unfold ckSqNorm euclideanSqNorm euclideanNormSq
      fun_prop
    exact this.rpow_const fun p => Or.inl (hpos p).ne'
  have hind : Continuous fun p : ℝ × EuclideanPoint n =>
      (ball (0 : EuclideanPoint n) 1).indicator (fun _ => u p.2) y := by
    by_cases hb : y ∈ ball (0 : EuclideanPoint n) 1
    · simp only [indicator_of_mem hb]
      exact hu.comp continuous_snd
    · simp only [indicator_of_notMem hb]
      exact continuous_const
  exact hr.smul (continuous_const.clm_apply ((hu.comp (by fun_prop)).sub hind))

/-- Bounds for a Hölder density with compact support: a radius outside which it vanishes, and
a bound. -/
theorem exists_radius_bound_of_holderWith {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u)
    (hr : 0 < r) (huc : HasCompactSupport u) :
    ∃ R B : ℝ, (∀ s, R < ‖s‖ → u s = 0) ∧ ∀ s, ‖u s‖ ≤ B := by
  obtain ⟨R, hR⟩ := huc.isCompact.isBounded.subset_closedBall (0 : EuclideanPoint n)
  obtain ⟨B, hB⟩ := (hu.continuous hr).norm.bddAbove_range_of_hasCompactSupport huc.norm
  refine ⟨R, B, fun s hs => image_eq_zero_of_notMem_tsupport fun h => ?_,
    fun s => hB ⟨s, rfl⟩⟩
  have := hR h
  rw [mem_closedBall_zero_iff] at this
  linarith

/-- **The singular part is continuous on `ℝ^{n+1}`**, `n ≥ 1`, for `φ` Hölder of exponent
`r > 0` with compact support — across `x₀ = 0`, by dominated convergence. -/
theorem continuous_cliffordCauchySingular (hn : 1 ≤ n) {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u)
    (hr : 0 < r) (huc : HasCompactSupport u) : Continuous (cliffordCauchySingular u) := by
  obtain ⟨R, B, hR, hB⟩ := exists_radius_bound_of_holderWith hu hr huc
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  have hev : ∀ᶠ p in 𝓝 p₀, ‖p.2 - p₀.2‖ ≤ 1 := by
    have hc : Continuous fun p : ℝ × EuclideanPoint n => ‖p.2 - p₀.2‖ := by fun_prop
    have h := hc.continuousAt (x := p₀) |>.eventually (Iio_mem_nhds (by simp : ‖p₀.2 - p₀.2‖ < 1))
    exact h.mono fun p hp => le_of_lt hp
  refine continuousAt_of_dominated
    (Eventually.of_forall fun p =>
      aestronglyMeasurable_cauchySingularIntegrand (hu.continuous hr) p)
    ?_ (integrable_cauchySingularBound hn hr (‖cliffordCoordMulCLM n‖ * ‖ckVectorCoordCLM n‖) C B
      (max R 0 + ‖p₀.2‖ + 2))
    (Eventually.of_forall fun y =>
      (continuous_cauchySingularIntegrand_left (hu.continuous hr) y).continuousAt)
  filter_upwards [hev] with p hp
  exact Eventually.of_forall (norm_cauchySingularIntegrand_le_indicator hu hR hB p₀.2 hp)

theorem integrable_cauchySingularIntegrand (hn : 1 ≤ n) {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u)
    (hr : 0 < r) (huc : HasCompactSupport u) (p : ℝ × EuclideanPoint n) :
    Integrable (cauchySingularIntegrand u p) := by
  obtain ⟨R, B, hR, hB⟩ := exists_radius_bound_of_holderWith hu hr huc
  exact (integrable_cauchySingularBound hn hr (‖cliffordCoordMulCLM n‖ * ‖ckVectorCoordCLM n‖) C B
    (max R 0 + ‖p.2‖ + 2)).mono'
    (aestronglyMeasurable_cauchySingularIntegrand (hu.continuous hr) p)
    (Eventually.of_forall (norm_cauchySingularIntegrand_le_indicator hu hR hB p.2
      (by simp)))

/-- **The sum of the Cauchy transform on both sides is the singular part**, `n ≥ 1`: for `φ`
Hölder with compact support and `x₀ ≠ 0`, `T̂φ(x₀, x) + T̂φ(−x₀, x) = −2 S(x₀, x)`. -/
theorem cliffordCauchyTransform_add_neg (hn : 1 ≤ n) {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u)
    (hr : 0 < r) (huc : HasCompactSupport u) {x₀ : ℝ} (hx₀ : x₀ ≠ 0) (x : EuclideanPoint n) :
    𝔈 (cliffordCauchyTransform u (x₀, x)) + 𝔈 (cliffordCauchyTransform u (-x₀, x)) =
      (-2 : ℝ) • cliffordCauchySingular u (x₀, x) := by
  have huc' := hu.continuous hr
  have hint : ∀ c : ℝ, c ≠ 0 → Integrable fun t =>
      cliffordCoordMulCLM n (𝔈 (ckCauchyKernel n ((c, x) - (0, t)))) (u t) := fun c hc => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have hk : Continuous fun t : EuclideanPoint n => 𝔈 (ckCauchyKernel n ((c, x) - (0, t))) := by
        refine continuousOn_ckCauchyKernel.comp_continuous (by fun_prop) fun t h => hc ?_
        have := congrArg Prod.fst h
        simpa using this
      exact ((cliffordCoordMulCLM n).continuous.comp hk).clm_apply huc'
    · exact huc.mono fun t ht h => ht (by simp only [h, map_zero])
  simp only [cliffordCauchyTransform, LinearEquiv.apply_symm_apply]
  rw [← integral_add (hint x₀ hx₀) (hint (-x₀) (neg_ne_zero.2 hx₀))]
  set rr : EuclideanPoint n → ℝ := fun y =>
    ckSqNorm ((x₀, y) : ℝ × EuclideanPoint n) ^ (-((n : ℝ) + 1) / 2) with hrr
  set g : EuclideanPoint n → EuclideanCliffordCoordinates n := fun y =>
    rr y • cliffordCoordMulCLM n (ckVectorCoordCLM n y) (u (x - y)) with hg
  have hpt : ∀ t, cliffordCoordMulCLM n (𝔈 (ckCauchyKernel n ((x₀, x) - (0, t)))) (u t) +
      cliffordCoordMulCLM n (𝔈 (ckCauchyKernel n ((-x₀, x) - (0, t)))) (u t) =
      (-2 : ℝ) • g (x - t) := fun t => by
    rw [← add_apply, ← map_add, ← map_add, Prod.mk_sub_mk, Prod.mk_sub_mk,
      sub_zero, sub_zero, ckCauchyKernel_add_neg, map_smul, map_smul,
      smul_apply]
    simp only [g, rr, sub_sub_cancel, smul_smul, ckVectorCoordCLM_apply]
  simp only [hpt]
  rw [integral_smul, integral_sub_left_eq_self (fun y => g y) volume x]
  congr 1
  have hrc : Continuous rr := by
    have : Continuous fun y : EuclideanPoint n => ckSqNorm ((x₀, y) : ℝ × EuclideanPoint n) := by
      unfold ckSqNorm euclideanSqNorm euclideanNormSq
      fun_prop
    exact this.rpow_const fun y => Or.inl (ckSqNorm_pos fun h => hx₀ (congrArg Prod.fst h)).ne'
  set h : EuclideanPoint n → EuclideanCliffordCoordinates n := fun y =>
    rr y • cliffordCoordMulCLM n (ckVectorCoordCLM n y) (u x) with hh
  have hsplit : g = fun y => cauchySingularIntegrand u (x₀, x) y +
      (ball (0 : EuclideanPoint n) 1).indicator h y := by
    funext y
    by_cases hb : y ∈ ball (0 : EuclideanPoint n) 1
    · simp only [g, h, cauchySingularIntegrand, indicator_of_mem hb, map_sub, smul_sub, rr]
      abel
    · simp only [g, h, cauchySingularIntegrand, indicator_of_notMem hb, sub_zero, add_zero, rr]
  have hhc : Continuous h :=
    hrc.smul (((cliffordCoordMulCLM n).continuous.comp (ckVectorCoordCLM n).continuous).clm_apply
      continuous_const)
  have hI2 : Integrable ((ball (0 : EuclideanPoint n) 1).indicator h) :=
    (integrable_indicator_iff measurableSet_ball).2
      ((hhc.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 1)).mono_set
        ball_subset_closedBall)
  have hodd : ∫ y, (ball (0 : EuclideanPoint n) 1).indicator h y = 0 := by
    have hneg : ∀ y, (ball (0 : EuclideanPoint n) 1).indicator h (-y) =
        -(ball (0 : EuclideanPoint n) 1).indicator h y := fun y => by
      have hs : rr (-y) = rr y := by
        simp only [rr, ckSqNorm, euclideanSqNorm, euclideanNormSq, Pi.neg_apply, neg_sq]
      by_cases hb : y ∈ ball (0 : EuclideanPoint n) 1
      · have hb' : -y ∈ ball (0 : EuclideanPoint n) 1 := by simpa using hb
        rw [indicator_of_mem hb, indicator_of_mem hb']
        simp only [h, hs, map_neg, neg_apply, smul_neg]
      · have hb' : -y ∉ ball (0 : EuclideanPoint n) 1 := by simpa using hb
        rw [indicator_of_notMem hb, indicator_of_notMem hb', neg_zero]
    have h1 := integral_neg_eq_self (fun y => (ball (0 : EuclideanPoint n) 1).indicator h y)
      volume
    simp only [hneg, integral_neg] at h1
    have h2 : (2 : ℝ) • ∫ y, (ball (0 : EuclideanPoint n) 1).indicator h y = 0 := by
      rw [two_smul]
      nth_rw 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hsplit, integral_add (integrable_cauchySingularIntegrand hn hu hr huc _) hI2, hodd,
    add_zero]
  rfl

/-! ### The jump part -/

/-- The jump part `J(x₀, x) = ∫ 2 (1 + |z|²)^{−(n+1)/2} φ(x − x₀ z) dz`: for `x₀ > 0`,
`T̂φ(x₀, x) − T̂φ(−x₀, x) = J(x₀, x)` (`cliffordCauchyTransform_sub_neg`). -/
def cauchyJumpIntegral (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordCoordinates n :=
  ∫ z, (2 * (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2)) • u (p.2 - p.1 • z)

/-- `J` is continuous on `ℝ^{n+1}` for `φ` continuous with compact support. -/
theorem continuous_cauchyJumpIntegral
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) : Continuous (cauchyJumpIntegral u) := by
  obtain ⟨B, hB⟩ := hu.norm.bddAbove_range_of_hasCompactSupport huc.norm
  set w : EuclideanPoint n → ℝ := fun z => 2 * (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2)
  have hw0 : ∀ z, 0 ≤ w z := fun z => by
    have := euclideanSqNorm_nonneg z
    positivity
  have hwi : Integrable w := integrable_one_add_euclideanSqNorm_rpow.const_mul 2
  have hwc : Continuous w := by
    have hc : Continuous fun z : EuclideanPoint n => 1 + euclideanSqNorm z := by
      unfold euclideanSqNorm euclideanNormSq; fun_prop
    exact continuous_const.mul
      (hc.rpow_const fun z => Or.inl (by linarith [euclideanSqNorm_nonneg z]))
  refine continuous_of_dominated (bound := fun z => w z * B) (fun p => ?_)
    (fun p => Eventually.of_forall fun z => ?_) (hwi.mul_const B)
    (Eventually.of_forall fun z => ?_)
  · exact (hwc.smul (hu.comp (by fun_prop))).aestronglyMeasurable
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 z)]
    exact mul_le_mul_of_nonneg_left (hB ⟨_, rfl⟩) (hw0 z)
  · have hc : Continuous fun p : ℝ × EuclideanPoint n => p.2 - p.1 • z := by fun_prop
    exact (continuous_const (y := w z)).smul (hu.comp hc)

/-- `J(0, t) = ω_{n+1} φ(t)`. -/
theorem cauchyJumpIntegral_zero (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (t : EuclideanPoint n) :
    cauchyJumpIntegral u ((0 : ℝ), t) = (sphereMeasure (n + 1)).real univ • u t := by
  simp only [cauchyJumpIntegral, zero_smul, sub_zero]
  rw [integral_smul_const, integral_two_mul_one_add_euclideanSqNorm_rpow]

/-! ### The one-sided limits -/

/-- **The boundary value from above**, a one-sided form of the jump of
[BDS82, 27.7, p. 212], `n ≥ 1`: for `φ` Hölder of exponent `r > 0` with compact support,
`T̂φ(x) → (ω_{n+1}/2) φ(t) − S(0, t)` as `x → (0, t)` within `x₀ > 0`. -/
theorem tendsto_cliffordCauchyTransform_pos (hn : 1 ≤ n) {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u)
    (hr : 0 < r) (huc : HasCompactSupport u) (t : EuclideanPoint n) :
    Tendsto (ckCoordinates (cliffordCauchyTransform u)) (𝓝[{q | 0 < q.1}] ((0 : ℝ), t))
      (𝓝 ((2⁻¹ * (sphereMeasure (n + 1)).real univ) • u t -
        cliffordCauchySingular u ((0 : ℝ), t))) := by
  have huc' := hu.continuous hr
  have hJ := (continuous_cauchyJumpIntegral huc' huc).continuousAt (x := ((0 : ℝ), t))
  have hS := (continuous_cliffordCauchySingular hn hu hr huc).continuousAt (x := ((0 : ℝ), t))
  have hlim := ((hJ.const_smul (2⁻¹ : ℝ)).sub hS).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {q : ℝ × EuclideanPoint n | 0 < q.1}))
  have hval : ((2⁻¹ : ℝ) • cauchyJumpIntegral u - cliffordCauchySingular u) ((0 : ℝ), t) =
      (2⁻¹ * (sphereMeasure (n + 1)).real univ) • u t - cliffordCauchySingular u ((0 : ℝ), t) := by
    simp only [Pi.sub_apply, Pi.smul_apply, cauchyJumpIntegral_zero, smul_smul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨x₀, x⟩ := p
  have hx₀ : 0 < x₀ := hp
  have h1 := cliffordCauchyTransform_sub_neg huc' huc hx₀ x
  have h2 := cliffordCauchyTransform_add_neg hn hu hr huc hx₀.ne' x
  have hS2 : cliffordCauchySingular u (x₀, x) = (-2⁻¹ : ℝ) •
      (𝔈 (cliffordCauchyTransform u (x₀, x)) + 𝔈 (cliffordCauchyTransform u (-x₀, x))) := by
    rw [h2, smul_smul]
    norm_num
  show (2⁻¹ : ℝ) • cauchyJumpIntegral u (x₀, x) - cliffordCauchySingular u (x₀, x) =
    𝔈 (cliffordCauchyTransform u (x₀, x))
  rw [hS2, cauchyJumpIntegral, ← h1]
  module

/-- **The boundary value from below**, a one-sided form of the jump of
[BDS82, 27.7, p. 212], `n ≥ 1`: for `φ` Hölder of exponent `r > 0` with compact support,
`T̂φ(x) → −S(0, t) − (ω_{n+1}/2) φ(t)` as `x → (0, t)` within `x₀ < 0`. -/
theorem tendsto_cliffordCauchyTransform_neg (hn : 1 ≤ n) {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u)
    (hr : 0 < r) (huc : HasCompactSupport u) (t : EuclideanPoint n) :
    Tendsto (ckCoordinates (cliffordCauchyTransform u)) (𝓝[{q | q.1 < 0}] ((0 : ℝ), t))
      (𝓝 (-cliffordCauchySingular u ((0 : ℝ), t) -
        (2⁻¹ * (sphereMeasure (n + 1)).real univ) • u t)) := by
  have huc' := hu.continuous hr
  have hJc : Continuous fun p : ℝ × EuclideanPoint n => cauchyJumpIntegral u (-p.1, p.2) :=
    (continuous_cauchyJumpIntegral huc' huc).comp (by fun_prop)
  have hJ := hJc.continuousAt (x := ((0 : ℝ), t))
  have hS := (continuous_cliffordCauchySingular hn hu hr huc).continuousAt (x := ((0 : ℝ), t))
  have hlim := (hS.neg.sub (hJ.const_smul (2⁻¹ : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {q : ℝ × EuclideanPoint n | q.1 < 0}))
  have hval : (-cliffordCauchySingular u - (2⁻¹ : ℝ) • fun p : ℝ × EuclideanPoint n =>
      cauchyJumpIntegral u (-p.1, p.2)) ((0 : ℝ), t) =
      -cliffordCauchySingular u ((0 : ℝ), t) - (2⁻¹ * (sphereMeasure (n + 1)).real univ) • u t := by
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, neg_zero, cauchyJumpIntegral_zero,
      smul_smul]
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨x₀, x⟩ := p
  have hx₀ : x₀ < 0 := hp
  have h1 := cliffordCauchyTransform_sub_neg huc' huc (neg_pos.2 hx₀) x
  rw [neg_neg] at h1
  have h2 := cliffordCauchyTransform_add_neg hn hu hr huc hx₀.ne x
  have hS2 : cliffordCauchySingular u (x₀, x) = (-2⁻¹ : ℝ) •
      (𝔈 (cliffordCauchyTransform u (x₀, x)) + 𝔈 (cliffordCauchyTransform u (-x₀, x))) := by
    rw [h2, smul_smul]
    norm_num
  show -cliffordCauchySingular u (x₀, x) - (2⁻¹ : ℝ) • cauchyJumpIntegral u (-x₀, x) =
    𝔈 (cliffordCauchyTransform u (x₀, x))
  rw [hS2, cauchyJumpIntegral, ← h1]
  module

/-- **The existence half of the representation theorem** [BDS82, 27.4, p. 211], for Hölder
densities, `n ≥ 1`: for `φ` Hölder of exponent `r > 0` with compact support,
`f = ω_{n+1}⁻¹ T̂φ` has at every `t ∈ ℝⁿ` limits `f^±(t)` within `x₀ > 0` and `x₀ < 0`, with
`BV f = f⁺ − f⁻ = φ`; `f` is monogenic off `{0} × supp φ`
(`smoothCKMonogenicOnNhd_cliffordCauchyTransform`) and tends to `0` at infinity
(`tendsto_cliffordCauchyTransform_cocompact`), so `BV : M_{(r)E*} → E*_{(1)}(ℝⁿ; A)` is onto these
densities [BDS82, 27.9 (iii), p. 215]. -/
theorem exists_jump_inv_smul_cliffordCauchyTransform (hn : 1 ≤ n) {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u)
    (hr : 0 < r) (huc : HasCompactSupport u) :
    ∃ fp fm : EuclideanPoint n → EuclideanCliffordCoordinates n,
      (∀ t, Tendsto (ckCoordinates fun q =>
          ((sphereMeasure (n + 1)).real univ)⁻¹ • cliffordCauchyTransform u q)
        (𝓝[{q | 0 < q.1}] ((0 : ℝ), t)) (𝓝 (fp t))) ∧
      (∀ t, Tendsto (ckCoordinates fun q =>
          ((sphereMeasure (n + 1)).real univ)⁻¹ • cliffordCauchyTransform u q)
        (𝓝[{q | q.1 < 0}] ((0 : ℝ), t)) (𝓝 (fm t))) ∧
      ∀ t, fp t - fm t = u t := by
  set c := (sphereMeasure (n + 1)).real univ
  have hc : c ≠ 0 := (sphereMeasure_real_univ_pos n.succ_pos).ne'
  have hco : ckCoordinates (fun q => c⁻¹ • cliffordCauchyTransform u q) =
      fun q => c⁻¹ • ckCoordinates (cliffordCauchyTransform u) q := by
    funext q; simp [ckCoordinates]
  refine ⟨fun t => c⁻¹ • ((2⁻¹ * c) • u t - cliffordCauchySingular u ((0 : ℝ), t)),
    fun t => c⁻¹ • (-cliffordCauchySingular u ((0 : ℝ), t) - (2⁻¹ * c) • u t),
    fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [hco]
    exact (tendsto_cliffordCauchyTransform_pos hn hu hr huc t).const_smul c⁻¹
  · rw [hco]
    exact (tendsto_cliffordCauchyTransform_neg hn hu hr huc t).const_smul c⁻¹
  · rw [← smul_sub, show (2⁻¹ * c) • u t - cliffordCauchySingular u ((0 : ℝ), t) -
        (-cliffordCauchySingular u ((0 : ℝ), t) - (2⁻¹ * c) • u t) = c • u t by module,
      smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **A function of `M_{(r)E*}` is the Cauchy transform of its boundary value**
[BDS82, 27.8, p. 213], [BDS82, 27.9 (iii), p. 215], `n ≥ 1`, for Hölder boundary values: for
`K ⊂ ℝⁿ` compact, `φ` Hölder of exponent `r > 0` with `supp φ ⊆ K`, and `f` monogenic on
`ℝ^{n+1} ∖ ({0} × K)`, tending to `0` at infinity, with limits `f^±(t)` within `x₀ > 0` and
`x₀ < 0` at each `t ∈ K` and `BV f = f⁺ − f⁻ = φ` on `K`, `f = ω_{n+1}⁻¹ T̂φ` off `{0} × K`. -/
theorem eqOn_inv_smul_cliffordCauchyTransform_of_jump_eq (hn : 1 ≤ n)
    {K : Set (EuclideanPoint n)} (hK : IsCompact K) {C r : ℝ≥0}
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : HolderWith C r u)
    (hr : 0 < r) (huK : tsupport u ⊆ K)
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f ((fun t => ((0 : ℝ), t)) '' K)ᶜ)
    (hflim : Tendsto (ckCoordinates f) (cocompact _) (𝓝 0))
    {fp fm : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hfp : ∀ t ∈ K, Tendsto (ckCoordinates f) (𝓝[{q | 0 < q.1}] ((0 : ℝ), t)) (𝓝 (fp t)))
    (hfm : ∀ t ∈ K, Tendsto (ckCoordinates f) (𝓝[{q | q.1 < 0}] ((0 : ℝ), t)) (𝓝 (fm t)))
    (hjump : ∀ t ∈ K, fp t - fm t = u t) :
    EqOn f (fun q => ((sphereMeasure (n + 1)).real univ)⁻¹ • cliffordCauchyTransform u q)
      ((fun t => ((0 : ℝ), t)) '' K)ᶜ := by
  set s := ((sphereMeasure (n + 1)).real univ)⁻¹
  have huc : HasCompactSupport u := hK.of_isClosed_subset (isClosed_tsupport u) huK
  have huc' := hu.continuous hr
  have hZc : IsCompact ((fun t => ((0 : ℝ), t)) '' K) := hK.image (by fun_prop)
  have hg : SmoothCKMonogenicOnNhd (fun q => s • cliffordCauchyTransform u q)
      ((fun t => ((0 : ℝ), t)) '' K)ᶜ :=
    ((smoothCKMonogenicOnNhd_cliffordCauchyTransform huc' huc).mono
      (compl_subset_compl.2 (image_mono huK))).const_smul hZc.isClosed.isOpen_compl s
  have hco : ckCoordinates (fun q => s • cliffordCauchyTransform u q) =
      fun q => s • ckCoordinates (cliffordCauchyTransform u) q := by
    funext q; simp [ckCoordinates]
  have hglim : Tendsto (ckCoordinates fun q => s • cliffordCauchyTransform u q)
      (cocompact _) (𝓝 0) := by
    have h := (tendsto_cliffordCauchyTransform_cocompact hn huc' huc).const_smul s
    rw [smul_zero] at h
    rw [hco]
    exact h
  obtain ⟨gp, gm, hgp, hgm, hgj⟩ := exists_jump_inv_smul_cliffordCauchyTransform hn hu hr huc
  exact eqOn_of_jump_eq hn hK hf hg hflim hglim hfp hfm (fun t _ => hgp t) (fun t _ => hgm t)
    fun t ht => by rw [hjump t ht, hgj t]

/-! ### The kernel of `BV` -/

/-- The one-sided limits of a function equal, off `x₀ = 0` near `p`, to a function continuous at
`p = (0, t)` are its value. -/
theorem eq_of_tendsto_of_eqOn_of_continuousAt {f h : ℝ × EuclideanPoint n →
    EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω)
    {t : EuclideanPoint n} (ht : ((0 : ℝ), t) ∈ Ω)
    (hh : ContinuousAt (ckCoordinates h) ((0 : ℝ), t))
    (hfh : ∀ q ∈ Ω, q.1 ≠ 0 → h q = f q) {s : Set (ℝ × EuclideanPoint n)}
    (hs : ∀ q ∈ s, q.1 ≠ 0) [(𝓝[s] ((0 : ℝ), t)).NeBot] {L : EuclideanCliffordCoordinates n}
    (hL : Tendsto (ckCoordinates f) (𝓝[s] ((0 : ℝ), t)) (𝓝 L)) :
    L = ckCoordinates h ((0 : ℝ), t) := by
  refine tendsto_nhds_unique hL ((hh.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hΩ.mem_nhds ht)] with q hq hqΩ
  simp [ckCoordinates, hfh q hqΩ (hs q hq)]

/-- **The kernel of the boundary value map is `M_{(r)}(Ω)`** [BDS82, 27.9 (i)–(ii), p. 215],
`n ≥ 1`: for `Ω` open and `f`, `g` monogenic on `Ω ∖ {x₀ = 0}` whose coordinates have, at each
`(0, t) ∈ Ω`, limits `f^±(t)`, `g^±(t)` within `x₀ > 0` and `x₀ < 0`, `BV f = BV g` on
`Ω ∩ {x₀ = 0}` exactly when `f − g` extends to a function monogenic on `Ω` — the injectivity of
`M_{(r)D*}(Ω ∖ Ω̃)/M_{(r)}(Ω) → D*_{(1)}(Ω̃)` and of its `S*` analogue, at the level of
functions; `exists_smoothCKMonogenicOnNhd_eq_sub_of_jump_eq` is one direction
[BDS82, 27.4, p. 211]. -/
theorem jump_eq_iff_exists_smoothCKMonogenicOnNhd (hn : 1 ≤ n)
    {f g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothCKMonogenicOnNhd f (Ω \ {q | q.1 = 0}))
    (hg : SmoothCKMonogenicOnNhd g (Ω \ {q | q.1 = 0}))
    {fp fm gp gm : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hfp : ∀ t, ((0 : ℝ), t) ∈ Ω →
      Tendsto (ckCoordinates f) (𝓝[{q | 0 < q.1}] ((0 : ℝ), t)) (𝓝 (fp t)))
    (hfm : ∀ t, ((0 : ℝ), t) ∈ Ω →
      Tendsto (ckCoordinates f) (𝓝[{q | q.1 < 0}] ((0 : ℝ), t)) (𝓝 (fm t)))
    (hgp : ∀ t, ((0 : ℝ), t) ∈ Ω →
      Tendsto (ckCoordinates g) (𝓝[{q | 0 < q.1}] ((0 : ℝ), t)) (𝓝 (gp t)))
    (hgm : ∀ t, ((0 : ℝ), t) ∈ Ω →
      Tendsto (ckCoordinates g) (𝓝[{q | q.1 < 0}] ((0 : ℝ), t)) (𝓝 (gm t))) :
    (∀ t, ((0 : ℝ), t) ∈ Ω → fp t - fm t = gp t - gm t) ↔
      ∃ h : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n, SmoothCKMonogenicOnNhd h Ω ∧
        ∀ q ∈ Ω, q.1 ≠ 0 → h q = f q - g q := by
  refine ⟨exists_smoothCKMonogenicOnNhd_eq_sub_of_jump_eq hn hΩ hf hg hfp hfm hgp hgm, ?_⟩
  rintro ⟨h, hh, hfgh⟩ t ht
  have hc : ContinuousAt (ckCoordinates h) ((0 : ℝ), t) := (hh _ ht).1.continuousAt
  have : (𝓝[{q : ℝ × EuclideanPoint n | 0 < q.1}] ((0 : ℝ), t)).NeBot := nhdsWithin_fst_pos_neBot t
  have : (𝓝[{q : ℝ × EuclideanPoint n | q.1 < 0}] ((0 : ℝ), t)).NeBot := nhdsWithin_fst_neg_neBot t
  have hp := eq_of_tendsto_of_eqOn_of_continuousAt hΩ ht hc hfgh
    (s := {q : ℝ × EuclideanPoint n | 0 < q.1}) (fun q hq => ne_of_gt hq)
    (by rw [ckCoordinates_sub]; exact (hfp t ht).sub (hgp t ht))
  have hm := eq_of_tendsto_of_eqOn_of_continuousAt hΩ ht hc hfgh
    (s := {q : ℝ × EuclideanPoint n | q.1 < 0}) (fun q hq => ne_of_lt hq)
    (by rw [ckCoordinates_sub]; exact (hfm t ht).sub (hgm t ht))
  rw [sub_eq_sub_iff_sub_eq_sub]
  exact hp.trans hm.symm

/-! ### Growth -/

/-- The distance from `x` to the hyperplane `x₀ = 0` is `|x₀|`. -/
theorem infDist_hyperplane (p : ℝ × EuclideanPoint n) :
    infDist p {q : ℝ × EuclideanPoint n | q.1 = 0} = |p.1| := by
  have hmem : ((0 : ℝ), p.2) ∈ {q : ℝ × EuclideanPoint n | q.1 = 0} := rfl
  refine le_antisymm ((infDist_le_dist_of_mem hmem).trans (le_of_eq ?_))
    ((le_infDist ⟨_, hmem⟩).2 fun q hq => ?_)
  · rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, max_eq_left (abs_nonneg _)]
  · have hq0 : q.1 = 0 := hq
    rw [Prod.dist_eq]
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    rw [Real.dist_eq, hq0, sub_zero]

/-- **The growth of the Cauchy transform in the form of `M_{(r)D*}`** [BDS82, 27.9, p. 214],
with `k = n`: for `φ` continuous with compact support, `|x₀|ⁿ ‖T̂φ(x₀, x)‖ ≤ C` for `x₀ ≠ 0`, so
`sup_{0<|x₀|≤ε} sup_{x∈K} |x₀ⁿ T̂φ(x₀, x)| < ∞` for every `K` and `ε`. -/
theorem exists_abs_pow_mul_norm_cliffordCauchyTransform_le
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) :
    ∃ C, 0 ≤ C ∧ ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 →
      |p.1| ^ n * ‖𝔈 (cliffordCauchyTransform u p)‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_infDist_rpow_mul_norm_cliffordCauchyTransform_le hu huc
  refine ⟨C, hC0, fun p hp => ?_⟩
  have h := hC {q | q.1 = 0} (by rintro _ ⟨t, -, rfl⟩; rfl) p hp
  rwa [infDist_hyperplane, Real.rpow_natCast] at h

/-- **The growth of the Cauchy transform in the form of `M_{(r)S*}`** [BDS82, 27.9, p. 214], with
`k = n`, `U = ℝ^{n+1} ∖ ℝⁿ` and `d(x, ∂U) = |x₀|`: for `φ` continuous with compact support,
`‖T̂φ(x)‖ ≤ C (1 + |x|)ⁿ (1 + 1/|x₀|)ⁿ` for `x₀ ≠ 0`. -/
theorem exists_norm_cliffordCauchyTransform_le_one_add
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) :
    ∃ C, 0 ≤ C ∧ ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 →
      ‖𝔈 (cliffordCauchyTransform u p)‖ ≤ C * (1 + ‖p‖) ^ n * (1 + |p.1|⁻¹) ^ n := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_pow_mul_norm_cliffordCauchyTransform_le hu huc
  refine ⟨C, hC0, fun p hp => ?_⟩
  have ha : 0 < |p.1| := abs_pos.2 hp
  have h1 : ‖𝔈 (cliffordCauchyTransform u p)‖ ≤ C * (|p.1|⁻¹) ^ n := by
    have := hC p hp
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos ha n), mul_comm]
    exact this
  have h2 : (|p.1|⁻¹) ^ n ≤ (1 + ‖p‖) ^ n * (1 + |p.1|⁻¹) ^ n := by
    have h3 : (|p.1|⁻¹) ^ n ≤ (1 + |p.1|⁻¹) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith) n
    have h4 : 1 ≤ (1 + ‖p‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg p])
    calc (|p.1|⁻¹) ^ n ≤ 1 * (1 + |p.1|⁻¹) ^ n := by rw [one_mul]; exact h3
      _ ≤ (1 + ‖p‖) ^ n * (1 + |p.1|⁻¹) ^ n := by gcongr
  calc ‖𝔈 (cliffordCauchyTransform u p)‖ ≤ C * (|p.1|⁻¹) ^ n := h1
    _ ≤ C * ((1 + ‖p‖) ^ n * (1 + |p.1|⁻¹) ^ n) := mul_le_mul_of_nonneg_left h2 hC0
    _ = C * (1 + ‖p‖) ^ n * (1 + |p.1|⁻¹) ^ n := by ring

end CliffordAnalysis
