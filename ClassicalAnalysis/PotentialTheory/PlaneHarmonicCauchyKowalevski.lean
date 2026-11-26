/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PlaneCauchyKowalevski
public import ClassicalAnalysis.PotentialTheory.HarmonicConstructions
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# Harmonic Cauchy–Kowalevski extension in the plane

Clifford-free. [Bra10, Proposition 2, p. 3] extends a pair `f₀, f₁` of real-analytic functions
on `(−a, a)` to the plane by
`G(z) = ∑_j ((−1)^j / (2j)!) y^{2j} f₀^{(2j)}(x) + ∑_j ((−1)^j / (2j+1)!) y^{2j+1} f₁^{(2j)}(x)`,
`z = x + iy` (`harmonicCKSeries`), and states that `G` is harmonic in `|z| < a` with `G|_ℝ = f₀`,
`∂G/∂y|_ℝ = f₁`.

## Main results

* `hasSum_harmonicCKEvenTerm_of_differentiableOn`, `hasSum_harmonicCKOddTerm_of_differentiableOn`
  — the even and odd parts of the Taylor series at `x` of a holomorphic `h`, evaluated at
  `z = x + iy`, are `(h(z) + h(z̄))/2` and `(h(z) − h(z̄))/(2i)`;
* `exists_isOpen_harmonicCKSeries` — **the corrected statement**: there is an open `Ω ⊇ (−a, a)`
  on which both series converge, `G` is harmonic, `G = f₀` and `∂G/∂y = f₁` on `(−a, a)`; locally
  `G(z) = (g₀(z) + g₀(z̄))/2 + (Ψ(z) − Ψ(z̄))/(2i)`, `g₀` the holomorphic extension of `f₀` and `Ψ`
  a primitive of that of `f₁` on a disc centred on the real axis;
* `not_exists_harmonicOnNhd_ball_two_eq_inv_one_add_sq` — no function harmonic on `|z| < 2` has
  `G(x) = 1/(1 + x²)` and `∂G/∂y(x) = 0` on `(−2, 2)`;
* `not_harmonicCKSeries_printed` — **the printed statement is false**.

## Deviations from the source

The printed claim (harmonicity on the whole disc `|z| < a`) fails for `f₀(x) = 1/(1 + x²)`,
`f₁ = 0`, `a = 2`: for a harmonic `G` on the disc, `h = ∂ₓ Re G − i ∂_y Re G` is holomorphic there
(Cauchy–Riemann), equal to `f₀′(x) = −2x/(1 + x²)²` on `(−2, 2)`, so `(1 + z²)² h(z) = −2z` on the
disc by the identity theorem, false at `z = i`. The library proves the local statement.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace
open scoped Nat ComplexConjugate

namespace ClassicalAnalysis

/-- The `j`-th term `((−1)^j / (2j)!) y^{2j} f₀^{(2j)}(x)` of the first series of [Bra10, p. 3],
`z = x + iy`. -/
def harmonicCKEvenTerm (f₀ : ℝ → ℂ) (z : ℂ) (j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ j / ((2 * j)! : ℂ)) * (z.im : ℂ) ^ (2 * j) * iteratedDeriv (2 * j) f₀ z.re

/-- The `j`-th term `((−1)^j / (2j+1)!) y^{2j+1} f₁^{(2j)}(x)` of the second series of
[Bra10, p. 3], `z = x + iy`. -/
def harmonicCKOddTerm (f₁ : ℝ → ℂ) (z : ℂ) (j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ j / ((2 * j + 1)! : ℂ)) * (z.im : ℂ) ^ (2 * j + 1) * iteratedDeriv (2 * j) f₁ z.re

/-- The harmonic plane Cauchy–Kowalevski series of [Bra10, p. 3]:
`G(z) = ∑_j ((−1)^j/(2j)!) y^{2j} f₀^{(2j)}(x) + ∑_j ((−1)^j/(2j+1)!) y^{2j+1} f₁^{(2j)}(x)`. -/
def harmonicCKSeries (f₀ f₁ : ℝ → ℂ) (z : ℂ) : ℂ :=
  (∑' j : ℕ, harmonicCKEvenTerm f₀ z j) + ∑' j : ℕ, harmonicCKOddTerm f₁ z j

/-- `Re z + i(−Im z) = z̄`. -/
theorem ofReal_re_add_I_mul_neg_im (z : ℂ) : (z.re : ℂ) + I * ((-z.im : ℝ) : ℂ) = conj z := by
  apply Complex.ext <;> simp

/-- The Taylor series at `Re z` of `h`, holomorphic on a disc about `Re z` of radius `> |Im z|`,
converges at `z` and at `z̄`. -/
theorem hasSum_taylor_conj {h : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (ball (z.re : ℂ) r)) (hz : |z.im| < r) :
    HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k h z.re) (h z) ∧
      HasSum (fun k : ℕ ↦ (-1) ^ k * (((I * z.im) ^ k / k !) * iteratedDeriv k h z.re))
        (h (conj z)) := by
  have h1 := hasSum_taylor_ofReal_add_I_mul hh hz
  rw [show (z.re : ℂ) + I * z.im = z by rw [mul_comm]; exact re_add_im z] at h1
  refine ⟨h1, ?_⟩
  have := hasSum_taylor_ofReal_add_I_mul hh (y := -z.im) (by rwa [abs_neg])
  rw [ofReal_re_add_I_mul_neg_im] at this
  have he : ∀ k : ℕ, (I * ((-z.im : ℝ) : ℂ)) ^ k / (k ! : ℂ) * iteratedDeriv k h z.re =
      (-1) ^ k * ((I * z.im) ^ k / k ! * iteratedDeriv k h z.re) := fun k ↦ by
    rw [ofReal_neg, mul_neg, neg_pow]
    ring
  simp only [he] at this
  exact this

/-- **Even part of a Taylor series.** For `h` holomorphic on a disc about `x = Re z` of radius
`> |Im z|`, `∑_j ((−1)^j/(2j)!) y^{2j} h^{(2j)}(x) = (h(z) + h(z̄))/2`. -/
theorem hasSum_harmonicCKEvenTerm_of_differentiableOn {h : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (ball (z.re : ℂ) r)) (hz : |z.im| < r) :
    HasSum (fun j : ℕ ↦ ((-1 : ℂ) ^ j / ((2 * j)! : ℂ)) * (z.im : ℂ) ^ (2 * j) *
      iteratedDeriv (2 * j) h z.re) ((h z + h (conj z)) / 2) := by
  obtain ⟨h1, h2⟩ := hasSum_taylor_conj hh hz
  set T : ℕ → ℂ := fun k ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k h z.re
  have hs := (h1.add h2).div_const 2
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := fun a b hab ↦ by simpa using hab
  rw [← hinj.hasSum_iff] at hs
  · convert hs using 1
    ext j
    simp only [Function.comp_apply, T, pow_mul, mul_pow, I_sq, neg_one_sq]
    ring
  · intro k hk
    have hodd : Odd k := by
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ho
      · exact absurd ⟨m, by simp [hm, two_mul]⟩ hk
      · exact ho
    simp [T, hodd.neg_one_pow]

/-- **Odd part of a Taylor series.** For `h` holomorphic on a disc about `x = Re z` of radius
`> |Im z|`, `∑_j ((−1)^j/(2j+1)!) y^{2j+1} h^{(2j+1)}(x) = (h(z) − h(z̄))/(2i)`. -/
theorem hasSum_harmonicCKOddTerm_of_differentiableOn {h : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h (ball (z.re : ℂ) r)) (hz : |z.im| < r) :
    HasSum (fun j : ℕ ↦ ((-1 : ℂ) ^ j / ((2 * j + 1)! : ℂ)) * (z.im : ℂ) ^ (2 * j + 1) *
      iteratedDeriv (2 * j + 1) h z.re) ((h z - h (conj z)) / (2 * I)) := by
  obtain ⟨h1, h2⟩ := hasSum_taylor_conj hh hz
  have hs := (h1.sub h2).div_const (2 * I)
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := fun a b hab ↦ by simpa using hab
  rw [← hinj.hasSum_iff] at hs
  · convert hs using 1
    ext j
    have h1' : (-1 : ℂ) ^ (2 * j + 1) = -1 := Odd.neg_one_pow ⟨j, rfl⟩
    have h2' : (I * (z.im : ℂ)) ^ (2 * j + 1) = I * (-1) ^ j * (z.im : ℂ) ^ (2 * j + 1) := by
      rw [mul_pow, pow_succ I, pow_mul, I_sq]
      ring
    simp only [Function.comp_apply]
    rw [h1', h2']
    field_simp
    ring
  · intro k hk
    have heven : Even k := by
      rcases Nat.even_or_odd k with he | ⟨m, hm⟩
      · exact he
      · exact absurd ⟨m, hm.symm⟩ hk
    simp [heven.neg_one_pow]

/-- Conjugation maps the disc about a real point onto itself. -/
theorem conj_mem_ball_ofReal {c : ℝ} {ρ : ℝ} {w : ℂ} (hw : w ∈ ball (c : ℂ) ρ) :
    conj w ∈ ball (c : ℂ) ρ := by
  rw [mem_ball, ← conj_ofReal, dist_conj_conj]
  exact hw

/-- A function `A(w) + B(w̄)`, `A` holomorphic near `z` and `B` holomorphic near `z̄`, is harmonic
at `z`. -/
theorem harmonicAt_add_comp_conj {A B : ℂ → ℂ} {z : ℂ} (hA : AnalyticAt ℂ A z)
    (hB : AnalyticAt ℂ B (conj z)) : HarmonicAt (fun w ↦ A w + B (conj w)) z := by
  have hB' : HarmonicAt (B ∘ conjLIE) z :=
    harmonicAt_comp_linearIsometryEquiv conjLIE (by simpa using hB.harmonicAt)
  exact hA.harmonicAt.add hB'

/-- **The corrected harmonic statement of [Bra10, Proposition 2].** For `f₀, f₁` real-analytic
on `(−a, a)` there is an open `Ω ⊆ ℂ` containing `(−a, a)` on which both series converge, their
sum `G` is harmonic, and `G = f₀`, `∂G/∂y = f₁` on `(−a, a)`. -/
theorem exists_isOpen_harmonicCKSeries {a : ℝ} {f₀ f₁ : ℝ → ℂ}
    (hf₀ : AnalyticOnNhd ℝ f₀ (Ioo (-a) a)) (hf₁ : AnalyticOnNhd ℝ f₁ (Ioo (-a) a)) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ Ω) ∧
      (∀ z ∈ Ω, Summable (harmonicCKEvenTerm f₀ z) ∧ Summable (harmonicCKOddTerm f₁ z)) ∧
      HarmonicOnNhd (harmonicCKSeries f₀ f₁) Ω ∧
      ∀ x ∈ Ioo (-a) a, harmonicCKSeries f₀ f₁ x = f₀ x ∧
        fderiv ℝ (harmonicCKSeries f₀ f₁) x I = f₁ x := by
  obtain ⟨U₀, hU₀, hsU₀, g₀, hg₀, hgf₀⟩ := exists_differentiableOn_ofReal_eq_of_analyticOnNhd hf₀
  obtain ⟨U₁, hU₁, hsU₁, g₁, hg₁, hgf₁⟩ := exists_differentiableOn_ofReal_eq_of_analyticOnNhd hf₁
  set V := U₀ ∩ U₁ ∩ ball 0 (|a| + 1)
  have hV : IsOpen V := (hU₀.inter hU₁).inter isOpen_ball
  have hVc : Vᶜ.Nonempty := ⟨((|a| + 1 : ℝ) : ℂ), fun h ↦ by
    have := h.2
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at this
    exact lt_irrefl _ this⟩
  have hsV : ∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ V := by
    intro x hx
    refine ⟨⟨hsU₀ x hx, hsU₁ x hx⟩, ?_⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have := abs_lt.mpr hx
    linarith [le_abs_self a]
  set D : ℝ → Set ℂ := fun c ↦ ball (c : ℂ) (infDist (c : ℂ) Vᶜ)
  have hDV : ∀ c, D c ⊆ V := fun c ↦ Metric.ball_infDist_compl_subset (s := V)
  have hD₀ : ∀ c, DifferentiableOn ℂ g₀ (D c) := fun c ↦
    hg₀.mono ((hDV c).trans (inter_subset_left.trans inter_subset_left))
  have hD₁ : ∀ c, DifferentiableOn ℂ g₁ (D c) := fun c ↦
    hg₁.mono ((hDV c).trans (inter_subset_left.trans inter_subset_right))
  choose Ψ hΨ using fun c ↦ (hD₁ c).isExactOn_ball
  have hΨd : ∀ c, DifferentiableOn ℂ (Ψ c) (D c) := fun c w hw ↦
    (hΨ c w hw).differentiableAt.differentiableWithinAt
  set Ω := ckStrip (Ioo (-a) a) V
  have hzD : ∀ z ∈ Ω, z ∈ D z.re := fun z hz ↦ by
    rw [mem_ball, dist_ofReal_re]; exact hz.2
  -- the two series at `z ∈ Ω`
  have hEven : ∀ z ∈ Ω, HasSum (harmonicCKEvenTerm f₀ z) ((g₀ z + g₀ (conj z)) / 2) := by
    intro z hz
    have := hasSum_harmonicCKEvenTerm_of_differentiableOn (hD₀ z.re) hz.2
    convert this using 2 with j
    simp only [harmonicCKEvenTerm]
    rw [iteratedDeriv_eq_of_ofReal_eq hU₀ isOpen_Ioo hg₀ hsU₀ hgf₀ _ z.re hz.1]
  have hOdd : ∀ z ∈ Ω, HasSum (harmonicCKOddTerm f₁ z)
      ((Ψ z.re z - Ψ z.re (conj z)) / (2 * I)) := by
    intro z hz
    have := hasSum_harmonicCKOddTerm_of_differentiableOn (hΨd z.re) hz.2
    convert this using 2 with j
    simp only [harmonicCKOddTerm]
    rw [iteratedDeriv_eq_of_ofReal_eq hU₁ isOpen_Ioo hg₁ hsU₁ hgf₁ _ z.re hz.1,
      iteratedDeriv_succ']
    congr 1
    refine (Filter.EventuallyEq.iteratedDeriv_eq _ ?_).symm
    filter_upwards [isOpen_ball.mem_nhds (show ((z.re : ℝ) : ℂ) ∈ D z.re from
      mem_ball_self (lt_of_le_of_lt (abs_nonneg _) hz.2))] with w hw
    exact (hΨ z.re w hw).deriv
  have hG : ∀ z ∈ Ω, harmonicCKSeries f₀ f₁ z =
      (g₀ z + g₀ (conj z)) / 2 + (Ψ z.re z - Ψ z.re (conj z)) / (2 * I) := fun z hz ↦ by
    rw [harmonicCKSeries, (hEven z hz).tsum_eq, (hOdd z hz).tsum_eq]
  -- the local formula near `z ∈ Ω`, with the primitive about `Re z`
  have hloc : ∀ z ∈ Ω, harmonicCKSeries f₀ f₁ =ᶠ[𝓝 z] fun w ↦
      (g₀ w / 2 + Ψ z.re w / (2 * I)) + (g₀ (conj w) / 2 - Ψ z.re (conj w) / (2 * I)) := by
    intro z hz
    filter_upwards [(isOpen_ckStrip isOpen_Ioo V).mem_nhds hz,
      isOpen_ball.mem_nhds (hzD z hz)] with w hwΩ hwD
    rw [hG w hwΩ]
    set W := D w.re ∩ D z.re
    have hWo : IsOpen W := isOpen_ball.inter isOpen_ball
    have hWc : IsPreconnected W := ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
    have hw : w ∈ W := ⟨hzD w hwΩ, hwD⟩
    have hcw : conj w ∈ W := ⟨conj_mem_ball_ofReal (hzD w hwΩ), conj_mem_ball_ofReal hwD⟩
    have hconst := hWo.is_const_of_deriv_eq_zero (f := fun u ↦ Ψ w.re u - Ψ z.re u) hWc
      (((hΨd w.re).mono inter_subset_left).sub ((hΨd z.re).mono inter_subset_right))
      (fun u hu ↦ by
        simp only [Pi.zero_apply]
        rw [deriv_fun_sub (hΨ w.re u hu.1).differentiableAt (hΨ z.re u hu.2).differentiableAt,
          (hΨ w.re u hu.1).deriv, (hΨ z.re u hu.2).deriv, sub_self]) hw hcw
    have : Ψ w.re w - Ψ w.re (conj w) = Ψ z.re w - Ψ z.re (conj w) := by
      linear_combination hconst
    rw [this]
    ring
  refine ⟨Ω, isOpen_ckStrip isOpen_Ioo V, fun x hx ↦ ofReal_mem_ckStrip hV hVc hx (hsV x hx),
    fun z hz ↦ ⟨(hEven z hz).summable, (hOdd z hz).summable⟩, ?_, ?_⟩
  · intro z hz
    rw [harmonicAt_congr_nhds (hloc z hz)]
    have hzo : D z.re ∈ 𝓝 z := isOpen_ball.mem_nhds (hzD z hz)
    have hczo : D z.re ∈ 𝓝 (conj z) := isOpen_ball.mem_nhds (conj_mem_ball_ofReal (hzD z hz))
    exact harmonicAt_add_comp_conj (A := fun w ↦ g₀ w / 2 + Ψ z.re w / (2 * I))
      (B := fun w ↦ g₀ w / 2 - Ψ z.re w / (2 * I))
      (((hD₀ z.re).div_const 2).add ((hΨd z.re).div_const _) |>.analyticAt hzo)
      (((hD₀ z.re).div_const 2).sub ((hΨd z.re).div_const _) |>.analyticAt hczo)
  · intro x hx
    have hxΩ : (x : ℂ) ∈ Ω := ofReal_mem_ckStrip hV hVc hx (hsV x hx)
    refine ⟨?_, ?_⟩
    · rw [hG _ hxΩ, conj_ofReal, sub_self, zero_div, add_zero, ← two_mul,
        mul_div_cancel_left₀ _ two_ne_zero, hgf₀ x hx]
    · rw [(hloc _ hxΩ).fderiv_eq]
      have hxD : (x : ℂ) ∈ D x := by simpa using hzD _ hxΩ
      have hA : HasDerivAt (fun w ↦ g₀ w / 2 + Ψ x w / (2 * I))
          (deriv g₀ x / 2 + g₁ x / (2 * I)) x :=
        (((hD₀ x).differentiableAt (isOpen_ball.mem_nhds hxD)).hasDerivAt.div_const 2).add
          ((hΨ x x hxD).div_const _)
      have hB : HasDerivAt (fun w ↦ g₀ w / 2 - Ψ x w / (2 * I))
          (deriv g₀ x / 2 - g₁ x / (2 * I)) (conjCLE (x : ℂ)) := by
        rw [conjCLE_apply, conj_ofReal]
        exact (((hD₀ x).differentiableAt (isOpen_ball.mem_nhds hxD)).hasDerivAt.div_const 2).sub
          ((hΨ x x hxD).div_const _)
      have hF := (hA.hasFDerivAt.restrictScalars ℝ).add
        ((hB.hasFDerivAt.restrictScalars ℝ).comp (x : ℂ) conjCLE.hasFDerivAt)
      simp only [ofReal_re] at hF ⊢
      rw [show (fun w ↦ (g₀ w / 2 + Ψ x w / (2 * I)) + (g₀ (conj w) / 2 - Ψ x (conj w) / (2 * I)))
        = (fun w ↦ g₀ w / 2 + Ψ x w / (2 * I)) +
          ((fun w ↦ g₀ w / 2 - Ψ x w / (2 * I)) ∘ conjCLE) from rfl, hF.fderiv]
      simp only [add_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearEquiv.coe_coe, conjCLE_apply, conj_I, smul_eq_mul]
      rw [hgf₁ x hx]
      field_simp
      ring

/-- **The harmonic obstruction.** No function harmonic on `|z| < 2` has `G(x) = 1/(1 + x²)` and
`∂G/∂y(x) = 0` on `(−2, 2)`: `h = ∂ₓ Re G − i ∂_y Re G` is holomorphic on the disc and equals
`−2x/(1 + x²)²` on `(−2, 2)`, so `(1 + z²)² h(z) + 2z = 0` there by the identity theorem, false at
`z = i`. -/
theorem not_exists_harmonicOnNhd_ball_two_eq_inv_one_add_sq :
    ¬ ∃ G : ℂ → ℂ, HarmonicOnNhd G (ball 0 2) ∧
      ∀ x ∈ Ioo (-2 : ℝ) 2, G x = (1 + (x : ℂ) ^ 2)⁻¹ ∧ fderiv ℝ G x I = 0 := by
  rintro ⟨G, hG, hGx⟩
  set u : ℂ → ℝ := fun z ↦ (G z).re
  have hu : HarmonicOnNhd u (ball 0 2) := fun z hz ↦ (hG z hz).comp_CLM reCLM
  set h : ℂ → ℂ := fun z ↦ fderiv ℝ u z 1 - I * fderiv ℝ u z I
  have hh : AnalyticOnNhd ℂ h (ball 0 2) := fun z hz ↦ HarmonicAt.analyticAt_complex_partial (hu z hz)
  set d : ℝ → ℝ := fun x ↦ -(2 * x) / (1 + x ^ 2) ^ 2
  have hpos : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x ↦ by positivity
  have hreal : ∀ x ∈ Ioo (-2 : ℝ) 2, h x = (d x : ℂ) := by
    intro x hx
    have hball : (x : ℂ) ∈ ball (0 : ℂ) 2 := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr hx
    have hGd : HasFDerivAt G (fderiv ℝ G x) x :=
      ((hG _ hball).1.differentiableAt (by norm_num)).hasFDerivAt
    have hud : ∀ v, fderiv ℝ u x v = (fderiv ℝ G x v).re := fun v ↦ by
      have := (reCLM.hasFDerivAt.comp (x : ℂ) hGd).fderiv
      change fderiv ℝ (⇑reCLM ∘ G) x v = _
      rw [this]
      rfl
    have h1 : HasDerivAt (fun t : ℝ ↦ G t) (fderiv ℝ G x 1) x :=
      hGd.comp_hasDerivAt_of_eq x ((hasDerivAt_id x).ofReal_comp) rfl
    have h2 : HasDerivAt (fun t : ℝ ↦ G t) (d x : ℂ) x := by
      have hr : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2)⁻¹) (d x) x := by
        have := ((hasDerivAt_pow 2 x).const_add 1).inv (hpos x)
        convert this using 1
        simp [d]
      refine hr.ofReal_comp.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      rw [(hGx t ht).1]
      push_cast
      rfl
    rw [show h x = fderiv ℝ u x 1 - I * fderiv ℝ u x I from rfl, hud, hud, h1.unique h2,
      (hGx x hx).2]
    simp
  have hm : AnalyticOnNhd ℂ (fun z ↦ (1 + z ^ 2) ^ 2 * h z + 2 * z) (ball 0 2) :=
    (((analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).pow 2).mul hh).add
      (analyticOnNhd_const.mul analyticOnNhd_id)
  have h0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) 2 := by simp
  have hz := hm.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected h0 (frequently_ofReal_nhdsNE (x := 0) ?_)
  · have hI : I ∈ ball (0 : ℂ) 2 := by rw [mem_ball, dist_zero_right, norm_I]; norm_num
    have := hz hI
    simp at this
  · filter_upwards [(isOpen_Ioo (a := (-2 : ℝ)) (b := 2)).mem_nhds (by norm_num)] with t ht
    rw [hreal t ht]
    simp only [d]
    push_cast
    have : (1 + (t : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hpos t
    field_simp
    ring

/-- **[Bra10, Proposition 2], harmonic part, as printed, is false**: for `a = 2`,
`f₀(x) = 1/(1 + x²)` and `f₁ = 0` the series is not a harmonic function on `|z| < 2` with
`G|_ℝ = f₀` and `∂G/∂y|_ℝ = f₁`. -/
theorem not_harmonicCKSeries_printed :
    ¬ ∀ a > 0, ∀ f₀ f₁ : ℝ → ℂ, AnalyticOnNhd ℝ f₀ (Ioo (-a) a) →
      AnalyticOnNhd ℝ f₁ (Ioo (-a) a) →
      HarmonicOnNhd (harmonicCKSeries f₀ f₁) (ball 0 a) ∧
        ∀ x ∈ Ioo (-a) a, harmonicCKSeries f₀ f₁ x = f₀ x ∧
          fderiv ℝ (harmonicCKSeries f₀ f₁) x I = f₁ x := by
  intro h
  obtain ⟨h1, h2⟩ := h 2 two_pos _ 0 (analyticOnNhd_inv_one_add_sq.mono (subset_univ _))
    analyticOnNhd_const
  exact not_exists_harmonicOnNhd_ball_two_eq_inv_one_add_sq ⟨_, h1, fun x hx ↦ h2 x hx⟩

end ClassicalAnalysis
