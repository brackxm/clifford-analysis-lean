/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterSceQianLaurent
public import CliffordAnalysis.GeneralizedPower.GeneralizedCKMonomialPlaneWave
public import CliffordAnalysis.CKSmooth.GeneralizedCKBessel

/-!
# Theorem 4.7 for intrinsic holomorphic functions: the translation step

[DDG23, Theorem 4.7 and its proof, p. 12]: "We can assume without loosing generality that `f` is
holomorphic around the origin. If that is not the case, we can always obtain such a function by
applying a translation argument." Here:

* `generalizedCKAnalytic_comp_sub_const` — `GCK` commutes with translations along the axis;
* `hasSum_fueterSceQianPow_laurent_translate` — Theorem 4.7 for Laurent series about any real
  point `c`, `τₙ[f](x₀ + x) = ∑_ℓ a_ℓ τₙ[xˡ](x₀ − c + x)`;
* `exists_hasSum_fueterSceQianPow_holomorphic` — **Theorem 4.7 for every intrinsic holomorphic
  `f` on an open `D`**, `n ≥ 1`: near every point `t₀` of `D ∩ ℝ` the series of `τₙ` over the
  Taylor expansion of `f` about a real point `c ≠ t₀` close to `t₀` converges to
  `λₙ/(n−1)! GCK[∂^{n−1} f]`;
* `exists_smoothCKMonogenicOnNhd_fueterSceQian_holomorphic` — **the Fueter–Sce–Qian theorem in every
  dimension** (Theorems 3.2–3.3): that series is axial monogenic near `(t₀, 0)`,
  `A(x₀, |x|) + x B(x₀, |x|)` with `A`, `B` the Bessel operators of (2.8) applied to `∂^{n−1} f`;
* `exists_hasSum_fueterSceQianPow_planeWave` — **Theorem 5.3 in every dimension**, the plane wave form
  `τₙ[f] = λₙ/((n−1)! σ) ∫ f⁽ⁿ⁻¹⁾(x₀ + ⟨x, ω⟩ ω) dσ(ω)`, through Theorem 5.2.

The centre `c` is moved off `t₀` because Theorem 4.7 on Laurent series is proved near the points
of the annulus, which excludes its centre.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set
open scoped Nat

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **`GCK` commutes with translations along the axis**. -/
theorem generalizedCKAnalytic_comp_sub_const (g : ℝ → EuclideanCliffordCoordinates n) (c : ℝ)
    (p : ℝ × EuclideanPoint n) :
    generalizedCKAnalytic (fun s => g (s - c)) p = generalizedCKAnalytic g (p.1 - c, p.2) := by
  simp only [generalizedCKAnalytic, iteratedDeriv_comp_sub_const]

/-- **Theorem 4.7 for Laurent series about a real point `c`**: for `∑_ℓ a_ℓ (t − c)ˡ`, real `a_ℓ`,
absolutely convergent on `r₁ < |t − c| < r₂`, and `t₀ ≠ c` in that annulus, near `(t₀, 0)`
`∑_ℓ a_ℓ τₙ[xˡ](x₀ − c + x) = λₙ/(n−1)! GCK[∂^{n−1} f]`. -/
theorem hasSum_fueterSceQianPow_laurent_translate (hn : n ≠ 0) {a : ℤ → ℝ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (ha : ∀ s, r₁ < s → s < r₂ → Summable fun ℓ => |a ℓ| * s ^ ℓ) (c : ℝ)
    {t₀ : ℝ} (ht₀ : t₀ ≠ c) (h₁ : r₁ < |t₀ - c|) (h₂ : |t₀ - c| < r₂) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => 𝔈 (a ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        (𝔈 ((qianLambda n / (n - 1)!) • generalizedCKAnalytic
          (deriv^[n - 1] fun s => ∑' ℓ, a ℓ • ((s - c) ^ ℓ • 𝔈 (1 : EuclideanCliffordAlgebra n)))
            p)) := by
  obtain ⟨ε, hε, h⟩ := hasSum_fueterSceQianPow_laurent_iterate_deriv hn hr₁ ha (sub_ne_zero.2 ht₀)
    h₁ h₂
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hp' : ((p.1 - c, p.2) : ℝ × EuclideanPoint n) ∈ laurentDomain n (t₀ - c) ε := by
    simpa [laurentDomain, sub_sub_sub_cancel_right] using hp
  have hfun : (deriv^[n - 1] fun s => ∑' ℓ, a ℓ • ((s - c) ^ ℓ • 𝔈 (1 : EuclideanCliffordAlgebra n))) =
      fun s => (deriv^[n - 1] fun s => ∑' ℓ, a ℓ • (s ^ ℓ • 𝔈 (1 : EuclideanCliffordAlgebra n)))
        (s - c) := by
    rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
    exact iteratedDeriv_comp_sub_const (n - 1)
      (fun s => ∑' ℓ, a ℓ • (s ^ ℓ • 𝔈 (1 : EuclideanCliffordAlgebra n))) c
  rw [hfun, generalizedCKAnalytic_comp_sub_const]
  exact h _ hp'

/-- The Taylor coefficients `Re f⁽ˡ⁾(c)/ℓ!` of `f : ℂ → ℂ` at a real `c`, indexed by `ℤ`, zero for
`ℓ < 0`. -/
def intTaylorCoeff (f : ℂ → ℂ) (c : ℝ) (ℓ : ℤ) : ℝ :=
  if 0 ≤ ℓ then ((ℓ.toNat)! : ℝ)⁻¹ * (iteratedDeriv ℓ.toNat f c).re else 0

theorem intTaylorCoeff_natCast (f : ℂ → ℂ) (c : ℝ) (k : ℕ) :
    intTaylorCoeff f c k = ((k ! : ℝ))⁻¹ * (iteratedDeriv k f c).re := by
  simp [intTaylorCoeff]

/-- The Taylor series of `f`, holomorphic on the disc of radius `R` about `c`, converges absolutely
for `s < R`. -/
theorem summable_abs_intTaylorCoeff {f : ℂ → ℂ} {c R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) R)) {s : ℝ} (hs : 0 < s) (hsR : s < R) :
    Summable fun ℓ : ℤ => |intTaylorCoeff f c ℓ| * s ^ ℓ := by
  have h1 : (euclideanCliffordCoordinateEquiv 1 1) ≠ 0 := by
    intro h
    exact one_ne_zero ((euclideanCliffordCoordinateEquiv 1).injective (h.trans (map_zero _).symm))
  have hn1 : 0 < ‖euclideanCliffordCoordinateEquiv 1 1‖ := norm_pos_iff.2 h1
  have hsum := summable_holTaylorCoeff (n := 1) hf hs.le hsR
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (hsum.div_const ‖euclideanCliffordCoordinateEquiv 1 1‖).congr fun k => ?_
    rw [intTaylorCoeff_natCast, holTaylorCoeff, euclideanCliffordCoordinateEquiv_algebraMap,
      norm_smul, Real.norm_eq_abs, zpow_natCast]
    field_simp
  · refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
    have hk0 : k ≠ 0 := by simpa using hk
    simp only [intTaylorCoeff]
    rw [ite_eq_right_iff.2 (fun h => absurd h (by omega))]
    simp

/-- On the real diameter of the disc: `∑_ℓ a_ℓ (s − c)ˡ = Re f(s)`, in coordinates of `1`. -/
theorem tsum_intTaylorCoeff_zpow {f : ℂ → ℂ} {c R : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball (c : ℂ) R)) (hre : ∀ k, (iteratedDeriv k f c).im = 0)
    {s : ℝ} (hs : |s - c| < R) :
    ∑' ℓ : ℤ, intTaylorCoeff f c ℓ • ((s - c) ^ ℓ • 𝔈 (1 : EuclideanCliffordAlgebra n)) =
      (f s).re • 𝔈 1 := by
  have hsupp : Function.support (fun ℓ : ℤ =>
      intTaylorCoeff f c ℓ • ((s - c) ^ ℓ • 𝔈 (1 : EuclideanCliffordAlgebra n))) ⊆
      Set.range (Nat.cast : ℕ → ℤ) := by
    intro ℓ hℓ
    by_contra h
    apply hℓ
    have : ¬ 0 ≤ ℓ := fun h0 => h ⟨ℓ.toNat, Int.toNat_of_nonneg h0⟩
    simp [intTaylorCoeff, this]
  rw [← Nat.cast_injective.tsum_eq hsupp, re_smul_eq_tsum_holTaylorCoeff (n := n) hf hre hs]
  refine tsum_congr fun k => ?_
  rw [intTaylorCoeff_natCast, holTaylorCoeff, euclideanCliffordCoordinateEquiv_algebraMap,
    zpow_natCast, smul_smul, smul_smul]
  congr 1
  ring

/-- **Theorem 4.7 for a Taylor expansion about `c`**, `n ≥ 1`: for `f` holomorphic on the disc of
radius `R` about a real `c`, with real derivatives at `c`, and `t₀ ≠ c` with `|t₀ − c| < R`, near
`(t₀, 0)` the series `∑_ℓ a_ℓ τₙ[xˡ](x₀ − c + x)` over the Taylor coefficients `a_ℓ` of `f` at `c`
converges to `λₙ/(n−1)! GCK[∂^{n−1} Re f|_ℝ]`. -/
theorem hasSum_fueterSceQianPow_holomorphic_of_ball (hn : n ≠ 0) {f : ℂ → ℂ} {c R : ℝ}
    (hfc : DifferentiableOn ℂ f (Metric.ball (c : ℂ) R)) (hre : ∀ k, (iteratedDeriv k f c).im = 0)
    {t₀ : ℝ} (htc' : t₀ ≠ c) (htcR : |t₀ - c| < R) :
    ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => 𝔈 (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        (𝔈 ((qianLambda n / (n - 1)!) • generalizedCKAnalytic
          (deriv^[n - 1] fun s => (f s).re • 𝔈 (1 : EuclideanCliffordAlgebra n)) p)) := by
  have htc0 : 0 < |t₀ - c| := abs_pos.2 (sub_ne_zero.2 htc')
  obtain ⟨ε, hε, h⟩ := hasSum_fueterSceQianPow_laurent_translate (n := n) (t₀ := t₀) hn (le_refl 0)
    (fun s hs hsR => summable_abs_intTaylorCoeff hfc hs hsR) c (a := intTaylorCoeff f c)
    htc' htc0 htcR
  refine ⟨min ε (R - |t₀ - c|), lt_min hε (by linarith), fun p hp => ?_⟩
  have hpl : |p.1 - t₀| + euclideanNorm p.2 < min ε (R - |t₀ - c|) := hp
  have hp' : p ∈ laurentDomain n t₀ ε := lt_of_lt_of_le hpl (min_le_left _ _)
  have hp1 : |p.1 - t₀| < R - |t₀ - c| :=
    lt_of_le_of_lt (le_add_of_nonneg_right (euclideanNorm_nonneg _))
      (lt_of_lt_of_le hpl (min_le_right _ _))
  convert h p hp' using 3
  -- the germ of the sum at `p.1` is that of `Re f`
  apply generalizedCKAnalytic_congr
  have hO : IsOpen {s : ℝ | |s - c| < R} := isOpen_lt (continuous_abs.comp (continuous_sub_right c))
    continuous_const
  have hpO : |p.1 - c| < R := by
    have := abs_sub_le p.1 t₀ c
    linarith
  have heq : EqOn (fun s => ∑' ℓ, intTaylorCoeff f c ℓ • ((s - c) ^ ℓ • 𝔈 (1 : EuclideanCliffordAlgebra n)))
      (fun s => (f s).re • 𝔈 (1 : EuclideanCliffordAlgebra n)) {s : ℝ | |s - c| < R} :=
    fun s hs => tsum_intTaylorCoeff_zpow hfc hre hs
  filter_upwards [hO.mem_nhds hpO] with s hs
  rw [← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  exact ((heq.eventuallyEq_of_mem (hO.mem_nhds hs)).iteratedDeriv_eq (n - 1)).symm

/-- Near every point `t₀` of an open `D ∩ ℝ` there is a real `c ≠ t₀` and a disc about `c` in `D`
containing `t₀`. -/
theorem exists_ball_sub_of_mem {D : Set ℂ} (hD : IsOpen D) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c R : ℝ, Metric.ball (c : ℂ) R ⊆ D ∧ t₀ ≠ c ∧ |t₀ - c| < R := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hD _ ht₀
  refine ⟨t₀ + δ / 4, δ / 2, fun z hz => hball ?_, fun h => by linarith, ?_⟩
  · rw [Metric.mem_ball, Complex.dist_eq] at hz ⊢
    have : ‖((t₀ + δ / 4 : ℝ) : ℂ) - t₀‖ = δ / 4 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, add_sub_cancel_left]
      exact abs_of_pos (by positivity)
    calc ‖z - t₀‖ ≤ ‖z - ((t₀ + δ / 4 : ℝ) : ℂ)‖ + ‖((t₀ + δ / 4 : ℝ) : ℂ) - t₀‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ / 2 + δ / 4 := by rw [this]; linarith
      _ < δ := by linarith
  · rw [sub_add_cancel_left, abs_neg, abs_of_pos (by positivity)]
    linarith

/-- **Theorem 4.7 for intrinsic holomorphic functions** [DDG23, Theorem 4.7 and its proof, p. 12],
`n ≥ 1`: for `f` holomorphic on an open `D` with `f(z̄) = conj f(z)` and `t₀ ∈ D ∩ ℝ`, there is a
real `c` near `t₀` such that near `(t₀, 0)` the series `∑_ℓ a_ℓ τₙ[xˡ](x₀ − c + x)` over the Taylor
coefficients `a_ℓ` of `f` at `c` converges to `λₙ/(n−1)! GCK[∂^{n−1} Re f|_ℝ]`. -/
theorem exists_hasSum_fueterSceQianPow_holomorphic (hn : n ≠ 0) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => 𝔈 (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        (𝔈 ((qianLambda n / (n - 1)!) • generalizedCKAnalytic
          (deriv^[n - 1] fun s => (f s).re • 𝔈 (1 : EuclideanCliffordAlgebra n)) p)) := by
  obtain ⟨c, R, hcR, htc', htcR⟩ := exists_ball_sub_of_mem hD ht₀
  have hcD : (c : ℂ) ∈ D := hcR (Metric.mem_ball_self (lt_of_le_of_lt (abs_nonneg _) htcR))
  exact ⟨c, hasSum_fueterSceQianPow_holomorphic_of_ball hn (hf.mono hcR)
    (fun k => im_iteratedDeriv_eq_zero_of_intrinsic hD hf hint k hcD) htc' htcR⟩

/-! ## Theorem 3.3 in every dimension -/

/-- Monogenicity on an open set passes to a function equal there. -/
theorem SmoothCKMonogenicOnNhd.congr_of_eqOn {F G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {V : Set (ℝ × EuclideanPoint n)} (hV : IsOpen V) (hF : SmoothCKMonogenicOnNhd F V)
    (h : EqOn F G V) : SmoothCKMonogenicOnNhd G V := fun p hp => by
  have hev : F =ᶠ[𝓝 p] G := h.eventuallyEq_of_mem (hV.mem_nhds hp)
  have hck : ckCoordinates F =ᶠ[𝓝 p] ckCoordinates G := by
    filter_upwards [hev] with q hq
    simp only [ckCoordinates, hq]
  exact ⟨(hF p hp).1.congr_of_eventuallyEq hck.symm,
    (smoothCKDirac_congr_of_eventuallyEq hev.symm).trans (hF p hp).2⟩

/-- **The Fueter–Sce–Qian theorem in every dimension** [DDG23, Theorems 3.2–3.3, pp. 8–9, through
Theorem 4.7], `n ≥ 1`: for `f` intrinsic holomorphic on an open `D` and `t₀ ∈ D ∩ ℝ`,
`τₙ[f](x) = ∑_ℓ a_ℓ τₙ[xˡ](x − c)`, the series of `τₙ` over a Taylor expansion of `f` about a real
`c` near `t₀`, is monogenic on a neighbourhood of `(t₀, 0)`, and axial there,
`λₙ/(n−1)! (A(x₀, |x|) + x B(x₀, |x|))` with the Bessel operators of [DDG23, (2.8)], `τₙ[xˡ]` read as
the right-hand sides of Theorem 4.4. -/
theorem exists_smoothCKMonogenicOnNhd_fueterSceQian_holomorphic (hn : n ≠ 0) {f : ℂ → ℂ}
    {D : Set ℂ} (hD : IsOpen D) (hf : DifferentiableOn ℂ f D)
    (hint : ∀ z ∈ D, f (conj z) = conj (f z)) {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ U : Set (ℝ × EuclideanPoint n), IsOpen U ∧ ((t₀, 0) : ℝ × EuclideanPoint n) ∈ U ∧
      SmoothCKMonogenicOnNhd (fun p => (𝔈).symm
        (∑' ℓ, 𝔈 (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))) U ∧
      ∀ p ∈ U, ∑' ℓ, 𝔈 (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)) =
        (qianLambda n / (n - 1)!) • (generalizedCKBesselEvenOp n (euclideanNorm p.2)
          (deriv^[n - 1] fun s => (f s).re • 𝔈 (1 : EuclideanCliffordAlgebra n)) p.1 +
          𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 * (𝔈).symm
            (generalizedCKBesselOddOp n (euclideanNorm p.2)
              (deriv (deriv^[n - 1] fun s => (f s).re • 𝔈 (1 : EuclideanCliffordAlgebra n))) p.1))) := by
  obtain ⟨c, ε, hε, h⟩ := exists_hasSum_fueterSceQianPow_holomorphic hn hD hf hint ht₀
  set g : ℝ → EuclideanCliffordCoordinates n :=
    deriv^[n - 1] fun s => (f s).re • 𝔈 (1 : EuclideanCliffordAlgebra n)
  have hO : IsOpen {s : ℝ | (s : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  have hg : AnalyticOnNhd ℝ g {s : ℝ | (s : ℂ) ∈ D} := by
    have h1 : AnalyticOnNhd ℝ (fun s : ℝ => (f s).re • 𝔈 (1 : EuclideanCliffordAlgebra n))
        {s : ℝ | (s : ℂ) ∈ D} := fun s hs => by
      have h1 : AnalyticAt ℂ f (s : ℂ) := hf.analyticOnNhd hD _ hs
      exact (Complex.reCLM.analyticAt _ |>.comp
        (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt s))).smul analyticAt_const
    exact h1.iterated_deriv (n - 1)
  obtain ⟨U, hU, hUt, hUm, hUb⟩ := generalizedCKAnalytic_eq_bessel hn hg
  have hL := isOpen_laurentDomain (n := n) t₀ ε
  refine ⟨c, U ∩ laurentDomain n t₀ ε, hU.inter hL, ⟨hUt t₀ ht₀, ?_⟩, ?_, fun p hp => ?_⟩
  · show |t₀ - t₀| + euclideanNorm (0 : EuclideanPoint n) < ε
    simp [euclideanNorm, euclideanNormSq, hε]
  · refine SmoothCKMonogenicOnNhd.congr_of_eqOn (hU.inter hL)
      (((hUm.mono inter_subset_left).const_smul (hU.inter hL) (qianLambda n / (n - 1)!)))
      fun p hp => ?_
    show _ = (𝔈).symm _
    rw [(h p hp.2).tsum_eq, LinearEquiv.symm_apply_apply]
  · rw [(h p hp.2).tsum_eq, map_smul, hUb p hp.1]

/-! ## Theorem 5.3 in every dimension -/

/-- **The plane wave form of the Fueter–Sce–Qian map in every dimension** [DDG23, Theorem 5.3,
p. 15, through Theorems 4.7 and 5.2], `n ≥ 1`: for `f` intrinsic holomorphic on an open `D` and
`t₀ ∈ D ∩ ℝ`, near `(t₀, 0)` the series `τₙ[f] = ∑_ℓ a_ℓ τₙ[xˡ](x − c)` converges to
`λₙ/((n−1)! σ(S^{n−1})) ∫ ψ_ω(f⁽ⁿ⁻¹⁾(x₀ − i⟨x, ω⟩)) dσ(ω)`, `ψ_ω(f⁽ⁿ⁻¹⁾(x₀ − i⟨x, ω⟩)) =
f⁽ⁿ⁻¹⁾(x₀ + ⟨x, ω⟩ ω)`. -/
theorem exists_hasSum_fueterSceQianPow_planeWave (hn : n ≠ 0) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {t₀ : ℝ} (ht₀ : (t₀ : ℂ) ∈ D) :
    ∃ c : ℝ, ∃ ε > 0, ∀ p ∈ laurentDomain n t₀ ε,
      HasSum (fun ℓ => 𝔈 (intTaylorCoeff f c ℓ • fueterSceQianPow n ℓ (p.1 - c, p.2)))
        ((qianLambda n / (n - 1)! / (sphereMeasure n).real Set.univ) •
          ∫ η, 𝔈 (planeWaveHom η (iteratedDeriv (n - 1) f
            ((p.1 : ℂ) - (p.2 ⬝ᵥ spherePoint η : ℝ) * I))) ∂sphereMeasure n) := by
  obtain ⟨c, ε₁, hε₁, h₁⟩ := exists_hasSum_fueterSceQianPow_holomorphic hn hD hf hint ht₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hD _ ht₀
  set g := iteratedDeriv (n - 1) f
  have han : AnalyticOnNhd ℂ f D := hf.analyticOnNhd hD
  have hg : DifferentiableOn ℂ g (Metric.ball (t₀ : ℂ) R) := by
    have := han.iterated_deriv (n - 1)
    rw [← iteratedDeriv_eq_iterate] at this
    exact fun z hz => (this z (hball hz)).differentiableAt.differentiableWithinAt
  have hre : ∀ k, (iteratedDeriv k g t₀).im = 0 := by
    intro k
    show (iteratedDeriv k (iteratedDeriv (n - 1) f) t₀).im = 0
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, ← Function.iterate_add_apply,
      ← iteratedDeriv_eq_iterate]
    exact im_iteratedDeriv_eq_zero_of_intrinsic hD hf hint _ ht₀
  have hσ : (sphereMeasure n).real Set.univ ≠ 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact (sphereMeasure_real_univ_pos (Nat.succ_pos k)).ne'
  refine ⟨c, min ε₁ R, lt_min hε₁ hR, fun p hp => ?_⟩
  have hpl : |p.1 - t₀| + euclideanNorm p.2 < min ε₁ R := hp
  have hp₁ : p ∈ laurentDomain n t₀ ε₁ := lt_of_lt_of_le hpl (min_le_left _ _)
  have hpR : |p.1 - t₀| + euclideanNorm p.2 < R := lt_of_lt_of_le hpl (min_le_right _ _)
  have hint' := integral_planeWave_holomorphic_eq_generalizedCKAnalytic hn hg hre hpR
  convert h₁ p hp₁ using 1
  rw [hint', smul_smul, div_mul_cancel₀ _ hσ, map_smul]
  refine congrArg (fun v => (qianLambda n / (n - 1)!) • 𝔈 v) ?_
  -- `∂^{n−1}` of `Re f|_ℝ` is `Re f⁽ⁿ⁻¹⁾` near `p.1`
  apply generalizedCKAnalytic_congr
  have hO : IsOpen {s : ℝ | (s : ℂ) ∈ D} := hD.preimage Complex.continuous_ofReal
  have hp1 : (p.1 : ℂ) ∈ D := by
    apply hball
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith [euclideanNorm_nonneg p.2]
  filter_upwards [hO.mem_nhds hp1] with s hs
  have hcd : ContDiffAt ℝ (n - 1 : ℕ) (fun t : ℝ => (f t).re) s := by
    have h1 : AnalyticAt ℂ f (s : ℂ) := han _ hs
    exact (Complex.reCLM.analyticAt _ |>.comp
      (h1.restrictScalars.comp (Complex.ofRealCLM.analyticAt s))).contDiffAt
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_smul_const hcd,
    iteratedDeriv_re_ofReal hD hf (n - 1) hs]

end CliffordAnalysis
