/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.Sommen
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Axially exponential functions

[DSS92, III.2.4, pp. 326–327]: the axially monogenic functions `e^{x₀} (α(|x|²) + x β(|x|²)) Pₖ(x)` of degree `k`,
`Pₖ` an inner spherical monogenic. The Vekua system reduces to Bessel's equation, and with `α(0) = 1` its entire
solution is `α(s) = ∑ᵢ (−s)ⁱ / (4ⁱ i! (ν/2)ᵢ)`, `ν = n + 2k`, with `β = −2α'` — the source's
`Eₖ(x) = e^{x₀} Γ(ν/2) ∑ᵢ (x/2)^{2i}/(i! Γ(ν/2 + i)) (1 + x/(2(ν/2 + i)))`, `x² = −|x|²`, its `m` and `ν` being
this `n` and `ν/2`.

* `entirePowerSeries`, `hasDerivAt_entirePowerSeries`, `contDiff_entirePowerSeries` — a power series whose
  coefficients are summable against every `Rⁱ` (`EntireCoeffs`) is smooth on `ℝ`, differentiated termwise.
* `axialExpCoeff` — the coefficients, `c₀ = 1`, `cᵢ₊₁ = −cᵢ/(2(i + 1)(ν + 2i))`; `axialExpCoeff_ode`:
  `α + 2ν α' + 4s α'' = 0`, Bessel's equation in `s = ρ²`.
* `axialExponential` — `e^{x₀} (α(|x|²) − 2x α'(|x|²)) Q(x)`.
* `smoothCKDirac_axialExponential` — **the axially exponential functions are monogenic** on `ℝ^{n+1}`, `n + 2k ≥ 1`;
  `smoothCKSpatialDirac_axialExponential` — **eigenfunctions of `D`**: `D (Eₖ Pₖ) = −Eₖ Pₖ`, since `∂₀ (Eₖ Pₖ) = Eₖ Pₖ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Entire power series -/

/-- Coefficients summable against every power: `∑ |cᵢ| Rⁱ < ∞` for every `R ≥ 0`. -/
def EntireCoeffs (c : ℕ → ℝ) : Prop := ∀ R : ℝ, 0 ≤ R → Summable fun i => |c i| * R ^ i

/-- The power series `s ↦ ∑ᵢ cᵢ sⁱ`. -/
def entirePowerSeries (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' i, c i * s ^ i

/-- The coefficients of the derivative, `(i + 1) cᵢ₊₁`. -/
def derivCoeffs (c : ℕ → ℝ) (i : ℕ) : ℝ := ((i : ℝ) + 1) * c (i + 1)

theorem EntireCoeffs.summable {c : ℕ → ℝ} (hc : EntireCoeffs c) (s : ℝ) : Summable fun i => c i * s ^ i :=
  .of_norm_bounded (hc |s| (abs_nonneg s)) fun i => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

theorem EntireCoeffs.derivCoeffs {c : ℕ → ℝ} (hc : EntireCoeffs c) : EntireCoeffs (derivCoeffs c) := by
  intro R hR
  obtain ⟨T, hTdef⟩ : ∃ T : ℝ, T = 2 * R + 2 := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hTdef]; positivity
  have h := ((summable_nat_add_iff 1).2 (hc T hT.le)).div_const T
  refine .of_nonneg_of_le (fun i => by positivity) (fun i => ?_) h
  have hi : ((i : ℝ) + 1) ≤ 2 ^ i := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h1 : ((i : ℝ) + 1) * R ^ i ≤ T ^ i := by
    calc ((i : ℝ) + 1) * R ^ i ≤ 2 ^ i * (R + 1) ^ i :=
          mul_le_mul hi (pow_le_pow_left₀ hR (by linarith) i) (by positivity) (by positivity)
      _ = T ^ i := by rw [← mul_pow, hTdef]; ring_nf
  rw [CliffordAnalysis.derivCoeffs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1),
    show |c (i + 1)| * T ^ (i + 1) / T = |c (i + 1)| * T ^ i by rw [pow_succ]; field_simp]
  calc ((i : ℝ) + 1) * |c (i + 1)| * R ^ i = |c (i + 1)| * (((i : ℝ) + 1) * R ^ i) := by ring
    _ ≤ |c (i + 1)| * T ^ i := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- **Termwise differentiation**: `(∑ cᵢ sⁱ)' = ∑ (i + 1) cᵢ₊₁ sⁱ`, on the balls `|y| < |s| + 1`
(`hasDerivAt_tsum_of_isPreconnected`). -/
theorem hasDerivAt_entirePowerSeries {c : ℕ → ℝ} (hc : EntireCoeffs c) (s : ℝ) :
    HasDerivAt (entirePowerSeries c) (entirePowerSeries (derivCoeffs c) s) s := by
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = |s| + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hRdef]; positivity
  have hs : s ∈ Set.Ioo (-R) R := ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hu : Summable fun i => |c i| * ((i : ℝ) * R ^ (i - 1)) := by
    refine (summable_nat_add_iff 1).1 ((hc.derivCoeffs R hR).congr fun i => ?_)
    simp only [CliffordAnalysis.derivCoeffs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (i : ℝ) + 1),
      Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    ring
  have hderiv := hasDerivAt_tsum_of_isPreconnected (g := fun i (y : ℝ) => c i * y ^ i)
    (g' := fun i y => c i * ((i : ℝ) * y ^ (i - 1))) hu isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => (hasDerivAt_pow i y).const_mul (c i))
    (fun i y hy => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact (abs_lt.2 ⟨by linarith [hy.1], hy.2⟩).le)
    hs (hc.summable s) hs
  have hsum : Summable fun i => c i * ((i : ℝ) * s ^ (i - 1)) :=
    .of_norm_bounded hu fun i => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact (abs_lt.2 ⟨by linarith [hs.1], hs.2⟩).le
  refine hderiv.congr_deriv ?_
  rw [hsum.tsum_eq_zero_add]
  simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add, entirePowerSeries, CliffordAnalysis.derivCoeffs,
    Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  exact tsum_congr fun i => by ring

theorem deriv_entirePowerSeries {c : ℕ → ℝ} (hc : EntireCoeffs c) :
    deriv (entirePowerSeries c) = entirePowerSeries (derivCoeffs c) :=
  funext fun s => (hasDerivAt_entirePowerSeries hc s).deriv

/-- **An entire power series is smooth.** -/
theorem contDiff_entirePowerSeries {c : ℕ → ℝ} (hc : EntireCoeffs c) : ContDiff ℝ ∞ (entirePowerSeries c) := by
  have key : ∀ k : ℕ, ∀ c : ℕ → ℝ, EntireCoeffs c → ContDiff ℝ k (entirePowerSeries c) := by
    intro k
    induction k with
    | zero =>
      intro c hc
      exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun s =>
        (hasDerivAt_entirePowerSeries hc s).continuousAt)
    | succ k ih =>
      intro c hc
      rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
      refine ⟨fun s => (hasDerivAt_entirePowerSeries hc s).differentiableAt, fun h => by simp at h, ?_⟩
      rw [deriv_entirePowerSeries hc]
      exact ih _ hc.derivCoeffs
  exact contDiff_infty.2 fun k => key k c hc

/-! ### The coefficients and Bessel's equation -/

/-- The coefficients of `α`: `c₀ = 1`, `cᵢ₊₁ = −cᵢ/(2(i + 1)(ν + 2i))`, that is `cᵢ = (−1)ⁱ/(4ⁱ i! (ν/2)ᵢ)`. -/
def axialExpCoeff (ν : ℝ) : ℕ → ℝ
  | 0 => 1
  | i + 1 => -axialExpCoeff ν i / (2 * ((i : ℝ) + 1) * (ν + 2 * (i : ℝ)))

theorem abs_axialExpCoeff_le {ν : ℝ} (hν : 1 ≤ ν) (i : ℕ) : |axialExpCoeff ν i| ≤ 1 / i.factorial := by
  induction i with
  | zero => simp [axialExpCoeff]
  | succ i ih =>
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hpos : 0 < 2 * ((i : ℝ) + 1) * (ν + 2 * (i : ℝ)) := by
      have : 0 < ν + 2 * (i : ℝ) := by linarith
      positivity
    rw [axialExpCoeff, abs_div, abs_neg, abs_of_pos hpos]
    calc |axialExpCoeff ν i| / (2 * ((i : ℝ) + 1) * (ν + 2 * (i : ℝ)))
        ≤ |axialExpCoeff ν i| / ((i : ℝ) + 1) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)
      _ ≤ (1 / i.factorial) / ((i : ℝ) + 1) := by gcongr
      _ = 1 / (Nat.factorial (i + 1) : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; field_simp

theorem entireCoeffs_axialExpCoeff {ν : ℝ} (hν : 1 ≤ ν) : EntireCoeffs (axialExpCoeff ν) := fun R hR =>
  .of_nonneg_of_le (fun i => by positivity) (fun i => by
    calc |axialExpCoeff ν i| * R ^ i ≤ (1 / i.factorial) * R ^ i :=
          mul_le_mul_of_nonneg_right (abs_axialExpCoeff_le hν i) (by positivity)
      _ = R ^ i / i.factorial := by ring) (Real.summable_pow_div_factorial R)

/-- **Bessel's equation in `s = ρ²`**: `α + 2ν α' + 4s α'' = 0` for `α = ∑ cᵢ sⁱ`, coefficientwise
`cᵢ + 2(i + 1)(ν + 2i) cᵢ₊₁ = 0`. -/
theorem axialExpCoeff_ode {ν : ℝ} (hν : 1 ≤ ν) (s : ℝ) :
    entirePowerSeries (axialExpCoeff ν) s + 2 * ν * entirePowerSeries (derivCoeffs (axialExpCoeff ν)) s +
      4 * (s * entirePowerSeries (derivCoeffs (derivCoeffs (axialExpCoeff ν))) s) = 0 := by
  have hc := entireCoeffs_axialExpCoeff hν
  have h0 := (hc.summable s).hasSum
  have h1 := (hc.derivCoeffs.summable s).hasSum
  have h2 := (hc.derivCoeffs.derivCoeffs.summable s).hasSum
  have h2' : HasSum (fun i : ℕ => (i : ℝ) * ((i : ℝ) + 1) * axialExpCoeff ν (i + 1) * s ^ i)
      (s * entirePowerSeries (derivCoeffs (derivCoeffs (axialExpCoeff ν))) s) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul, sub_zero]
    convert h2.mul_left s using 1
    · funext i
      simp only [derivCoeffs, Nat.cast_add, Nat.cast_one]
      ring
    · rfl
  have hsum := (h0.add (h1.mul_left (2 * ν))).add (h2'.mul_left 4)
  have hz : ∀ i : ℕ, axialExpCoeff ν i * s ^ i + 2 * ν * (derivCoeffs (axialExpCoeff ν) i * s ^ i) +
      4 * ((i : ℝ) * ((i : ℝ) + 1) * axialExpCoeff ν (i + 1) * s ^ i) = 0 := by
    intro i
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hpos : ν + 2 * (i : ℝ) ≠ 0 := by linarith
    simp only [derivCoeffs, axialExpCoeff]
    field_simp
    ring
  exact hsum.unique (by simpa only [hz] using hasSum_zero)

/-! ### The axially exponential functions -/

/-- `∂ₜ` and `∂ₛ` of `eᵗ f(s)`. -/
theorem axialDeriv_exp_mul {f f' : ℝ → ℝ} (hf : ∀ s, HasDerivAt f (f' s) s) (q : ℝ × ℝ) :
    axialTimeDeriv (fun q : ℝ × ℝ => Real.exp q.1 * f q.2) q = Real.exp q.1 * f q.2 ∧
      axialRadialDeriv (fun q : ℝ × ℝ => Real.exp q.1 * f q.2) q = Real.exp q.1 * f' q.2 := by
  have h := ((Real.hasDerivAt_exp q.1).hasFDerivAt.comp q (hasFDerivAt_fst (p := q))).mul
    ((hf q.2).hasFDerivAt.comp q (hasFDerivAt_snd (p := q)))
  have hfun : (fun q : ℝ × ℝ => Real.exp q.1 * f q.2) =
      (Real.exp ∘ Prod.fst) * (f ∘ Prod.snd) := rfl
  refine ⟨?_, ?_⟩
  · simp only [axialTimeDeriv]
    rw [hfun, h.fderiv]
    simp [mul_comm]
  · simp only [axialRadialDeriv]
    rw [hfun, h.fderiv]
    simp

/-- **The axially exponential function** of degree `k` with right factor `Q`:
`e^{x₀} (α(|x|²) − 2x α'(|x|²)) Q(x)`, `α = ∑ cᵢ sⁱ` with `cᵢ = axialExpCoeff (n + 2k) i` [DSS92, III.2.4]. -/
def axialExponential (n k : ℕ) (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  smoothAxialMul n (fun q => Real.exp q.1 * entirePowerSeries (axialExpCoeff ((n : ℝ) + 2 * k)) q.2)
    (fun q => Real.exp q.1 * (-2 * entirePowerSeries (derivCoeffs (axialExpCoeff ((n : ℝ) + 2 * k))) q.2)) Q

/-- `α(0) = 1`: on the axis the scalar factor is `e^{x₀}` [DSS92, III.2.4, p. 327]. -/
theorem entirePowerSeries_axialExpCoeff_zero (ν : ℝ) : entirePowerSeries (axialExpCoeff ν) 0 = 1 := by
  rw [entirePowerSeries, tsum_eq_single 0 fun i hi => by simp [zero_pow hi]]
  simp [axialExpCoeff]

/-- **The axially exponential functions are monogenic** [DSS92, III.2.4, pp. 326–327], `n + 2k ≥ 1`: for `P`
homogeneous of degree `k` and monogenic, `e^{x₀} (α(|x|²) − 2x α'(|x|²)) P(x)` is smooth with `(∂₀ + D) F = 0` on
`ℝ^{n+1}` — its coefficients `eᵗ α(s)`, `−2eᵗ α'(s)` solve the Vekua system of weight `n + 2k`
(`smoothCKDirac_smoothAxialMul_eq_zero_of_axialCauchyRiemann`) by Bessel's equation (`axialExpCoeff_ode`). -/
theorem smoothCKDirac_axialExponential {k : ℕ} (hnk : 1 ≤ n + 2 * k) {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P) :
    CKSmooth (axialExponential n k (cliffordPolynomialRealize n P)) ∧
      smoothCKDirac (axialExponential n k (cliffordPolynomialRealize n P)) = 0 := by
  set ν : ℝ := (n : ℝ) + 2 * k
  have hν : 1 ≤ ν := by simp only [ν]; exact_mod_cast hnk
  have hc := entireCoeffs_axialExpCoeff hν
  have hα := contDiff_entirePowerSeries hc
  have hα' := contDiff_entirePowerSeries hc.derivCoeffs
  have ha : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.exp q.1 * entirePowerSeries (axialExpCoeff ν) q.2 :=
    (Real.contDiff_exp.comp contDiff_fst).mul (hα.comp contDiff_snd)
  have hb : ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      Real.exp q.1 * (-2 * entirePowerSeries (derivCoeffs (axialExpCoeff ν)) q.2) :=
    (Real.contDiff_exp.comp contDiff_fst).mul (contDiff_const.mul (hα'.comp contDiff_snd))
  have hda := axialDeriv_exp_mul (hasDerivAt_entirePowerSeries hc)
  have hdb := axialDeriv_exp_mul (f := fun s => -2 * entirePowerSeries (derivCoeffs (axialExpCoeff ν)) s)
    (fun s => (hasDerivAt_entirePowerSeries hc.derivCoeffs s).const_mul (-2))
  have hCR : AxialCauchyRiemann ((n : ℝ) + 2 * (k : ℝ))
      (fun q : ℝ × ℝ => Real.exp q.1 * entirePowerSeries (axialExpCoeff ν) q.2)
      (fun q : ℝ × ℝ => Real.exp q.1 * (-2 * entirePowerSeries (derivCoeffs (axialExpCoeff ν)) q.2)) := by
    refine ⟨fun q => ?_, fun q => ?_⟩
    · rw [(hda q).1, (hdb q).2]
      have h := axialExpCoeff_ode hν q.2
      change Real.exp q.1 * _ = ν * _ + _
      linear_combination (Real.exp q.1) * h
    · rw [(hdb q).1, (hda q).2]
      ring
  exact ⟨CKSmooth.smoothAxialMul ha hb (cliffordPolynomialRealize_smooth P),
    smoothCKDirac_smoothAxialMul_eq_zero_of_axialCauchyRiemann hCR (ha.of_le (by simp)) (hb.of_le (by simp))
      (polynomialMonogenic_realize_smoothMonogenic hmono) (smoothEuler_cliffordPolynomialRealize_of_mem_homogeneous hP)⟩

/-- `∂₀ (Eₖ Q) = Eₖ Q`: the `x₀`-dependence is `e^{x₀}`. -/
theorem smoothCKTimeDerivative_axialExponential {k : ℕ} (hnk : 1 ≤ n + 2 * k)
    (Q : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothCKTimeDerivative (axialExponential n k Q) = axialExponential n k Q := by
  set ν : ℝ := (n : ℝ) + 2 * k
  have hν : 1 ≤ ν := by simp only [ν]; exact_mod_cast hnk
  have hc := entireCoeffs_axialExpCoeff hν
  have hda := axialDeriv_exp_mul (hasDerivAt_entirePowerSeries hc)
  have hdb := axialDeriv_exp_mul (f := fun s => -2 * entirePowerSeries (derivCoeffs (axialExpCoeff ν)) s)
    (fun s => (hasDerivAt_entirePowerSeries hc.derivCoeffs s).const_mul (-2))
  have hα := contDiff_entirePowerSeries hc
  have hα' := contDiff_entirePowerSeries hc.derivCoeffs
  have ha : Differentiable ℝ fun q : ℝ × ℝ => Real.exp q.1 * entirePowerSeries (axialExpCoeff ν) q.2 :=
    ((Real.contDiff_exp.comp contDiff_fst).mul (hα.comp contDiff_snd)).differentiable (by simp)
  have hb : Differentiable ℝ fun q : ℝ × ℝ =>
      Real.exp q.1 * (-2 * entirePowerSeries (derivCoeffs (axialExpCoeff ν)) q.2) :=
    ((Real.contDiff_exp.comp contDiff_fst).mul (contDiff_const.mul (hα'.comp contDiff_snd))).differentiable
      (by simp)
  have h := smoothCKTimeDerivative_smoothAxialMul ha hb Q
  refine h.trans ?_
  unfold axialExponential
  congr 1
  · exact funext fun q => (hda q).1
  · exact funext fun q => (hdb q).1

/-- **The axially exponential functions are eigenfunctions of `D`** [DSS92, III.2.4, p. 327]:
`D (Eₖ Pₖ) = −Eₖ Pₖ`, since `(∂₀ + D)(Eₖ Pₖ) = 0` and `∂₀ (Eₖ Pₖ) = Eₖ Pₖ`. -/
theorem smoothCKSpatialDirac_axialExponential {k : ℕ} (hnk : 1 ≤ n + 2 * k) {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P) (p : ℝ × EuclideanPoint n) :
    smoothCKSpatialDirac (axialExponential n k (cliffordPolynomialRealize n P)) p =
      -axialExponential n k (cliffordPolynomialRealize n P) p := by
  have h := congrFun (smoothCKDirac_axialExponential hnk hP hmono).2 p
  rw [smoothCKDirac, smoothCKTimeDerivative_axialExponential hnk] at h
  simp only [Pi.zero_apply] at h
  exact eq_neg_of_add_eq_zero_right h

end CliffordAnalysis
