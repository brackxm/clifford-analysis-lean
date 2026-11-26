/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Holomorphic Cauchy–Kowalevski extension in the plane

Clifford-free. [Bra10, Proposition 2, p. 3] extends a real-analytic `f₀` on `(−a, a)` to the
plane by `F(z) = exp(iy d/dx)[f₀(x)] = ∑_{k ≥ 0} (1/k!) (iy)^k f₀^{(k)}(x)`, `z = x + iy`
(`holomorphicCKSeries`), and states that `F` is holomorphic in `|z| < a` with `F|_ℝ = f₀`.

## Main results

* `exists_differentiableOn_ofReal_eq_of_analyticOnNhd` — **holomorphic extension**: a function
  `ℝ → ℂ` real-analytic on a set `s ⊆ ℝ` is the restriction of a function holomorphic on an open
  `U ⊆ ℂ` containing `s` (the complexified Taylor discs, glued by the identity theorem);
* `iteratedDeriv_eq_of_ofReal_eq` — the real derivatives of `f₀` are the complex derivatives of
  such an extension at real points;
* `hasSum_holomorphicCKSeries_of_differentiableOn` — the series at `z` is the Taylor series at
  `Re z` of any holomorphic `g` on the disc about `Re z` of radius `> |Im z|` whose derivatives
  at `Re z` are those of `f₀`;
* `hasSum_holomorphicCKSeries_of_ball` — if `g` is holomorphic on `|z| < a` and `g = f₀` on
  `(−a, a)`, the series converges to `g` on the rhombus `|Re z| + |Im z| < a`;
* `exists_isOpen_holomorphicCKSeries` — **the corrected statement**: there is an open `Ω ⊇ (−a, a)`
  on which the series converges, `F` is holomorphic, and `F = f₀` on `(−a, a)`;
* `not_exists_differentiableOn_ball_two_eq_inv_one_add_sq` — no function holomorphic on `|z| < 2`
  agrees with `1/(1 + x²)` on `(−2, 2)`;
* `not_holomorphicCKSeries_printed` — **the printed statement is false**.

## Deviations from the source

The printed claim (holomorphy on the whole disc `|z| < a`) fails for `f₀(x) = 1/(1 + x²)`,
`a = 2`, real-analytic on `ℝ`: a holomorphic `F` on `|z| < 2` with `F = f₀` on `(−2, 2)` satisfies
`(1 + z²) F(z) = 1` there by the identity theorem, false at `z = i`. The library proves the local
statement (an open neighbourhood `Ω` of the interval), and the disc statement under the extra
hypothesis that `f₀` has a holomorphic extension to the disc, where the series is shown to converge
on the rhombus `|Re z| + |Im z| < a` (the Taylor radius at `x` is only `≥ a − |x|`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Complex
open scoped Nat

namespace ClassicalAnalysis

/-- The plane Cauchy–Kowalevski series of [Bra10, p. 3]:
`F(z) = exp(iy d/dx)[f₀(x)] = ∑_{k ≥ 0} ((iy)^k / k!) f₀^{(k)}(x)`, `z = x + iy`. -/
def holomorphicCKSeries (f₀ : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re

/-- An eventual property of the real points near `x` holds frequently near `x` in `ℂ`, off `x`. -/
theorem frequently_ofReal_nhdsNE {p : ℂ → Prop} {x : ℝ} (h : ∀ᶠ t : ℝ in 𝓝 x, p t) :
    ∃ᶠ z in 𝓝[≠] (x : ℂ), p z := by
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun t ht ↦ by simpa [Complex.ofReal_inj] using ht)
  have h' : ∃ᶠ t : ℝ in 𝓝[≠] x, p t := (h.filter_mono nhdsWithin_le_nhds).frequently
  exact ht.frequently h'

/-- `z` lies at distance `|Im z|` from the real point `Re z`. -/
theorem dist_ofReal_re (z : ℂ) : dist z (z.re : ℂ) = |z.im| := by
  rw [dist_eq_norm]
  have : z - (z.re : ℂ) = (z.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [this, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- A real-analytic function `ℝ → ℂ` near `x` is, on the real points of a disc about `x`, the
restriction of a function holomorphic on that disc (its complexified Taylor series). -/
theorem AnalyticAt.exists_ball_differentiableOn_ofReal_eq {f₀ : ℝ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℝ f₀ x) :
    ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (x : ℂ) r) ∧
      ∀ t : ℝ, dist t x < r → g t = f₀ t := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨r, hr0, hrR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hp.r_pos
  set q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ p.coeff
  have hn : ∀ n, ‖q n‖ = ‖p n‖ := fun n ↦ by
    rw [FormalMultilinearSeries.ofScalars_norm, FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hrad : q.radius = p.radius := by simp only [FormalMultilinearSeries.radius, hn]
  have hRq : R ≤ q.radius := hrad ▸ hp.r_le
  have hq := (q.hasFPowerSeriesOnBall (lt_of_lt_of_le hp.r_pos hRq)).comp_sub (x : ℂ)
  refine ⟨r, ENNReal.ofReal_pos.mp hrR.1, fun z ↦ q.sum (z - x), ?_, ?_⟩
  · intro z hz
    refine (hq.analyticAt_of_mem ?_).differentiableAt.differentiableWithinAt
    rw [zero_add, Metric.mem_eball]
    exact lt_of_lt_of_le (lt_trans (edist_lt_ofReal.mpr hz) hrR.2) hRq
  · intro t ht
    have h1 := hp.sum (y := t - x) (by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_trans ?_ hrR.2
      rw [← edist_zero_right, edist_lt_ofReal, dist_zero_right, ← dist_eq_norm]
      exact ht)
    simp only [add_sub_cancel] at h1
    rw [h1]
    simp only [FormalMultilinearSeries.sum]
    congr 1
    ext n
    rw [FormalMultilinearSeries.ofScalars_apply_eq, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    simp [Complex.real_smul, mul_comm]

/-- **Holomorphic extension of a real-analytic function.** A function `ℝ → ℂ` real-analytic on
`s ⊆ ℝ` is the restriction to `s` of a function holomorphic on an open `U ⊆ ℂ` containing `s`.
The complexified Taylor discs about the points of `s` are glued: two of them meet in a convex set
whose real points carry `f₀`, so the extensions agree there by the identity theorem. -/
theorem exists_differentiableOn_ofReal_eq_of_analyticOnNhd {f₀ : ℝ → ℂ} {s : Set ℝ}
    (hf : AnalyticOnNhd ℝ f₀ s) :
    ∃ U : Set ℂ, IsOpen U ∧ (∀ x ∈ s, (x : ℂ) ∈ U) ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ x ∈ s, g x = f₀ x := by
  choose r hr g hg hgf using fun x : s ↦ AnalyticAt.exists_ball_differentiableOn_ofReal_eq (hf x x.2)
  have key : ∀ x y : s, EqOn (g x) (g y) (ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y)) := by
    intro x y z hz
    have hopen : IsOpen (ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y)) := isOpen_ball.inter isOpen_ball
    have hre : ∀ (c : ℝ) (ρ : ℝ), z ∈ ball (c : ℂ) ρ → ((z.re : ℝ) : ℂ) ∈ ball (c : ℂ) ρ := by
      intro c ρ hzc
      rw [mem_ball] at hzc ⊢
      rw [isometry_ofReal.dist_eq, Real.dist_eq]
      rw [dist_eq_norm] at hzc
      calc |z.re - c| = |(z - (c : ℂ)).re| := by simp
        _ ≤ ‖z - (c : ℂ)‖ := Complex.abs_re_le_norm _
        _ < ρ := hzc
    have hw : ((z.re : ℝ) : ℂ) ∈ ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y) :=
      ⟨hre _ _ hz.1, hre _ _ hz.2⟩
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
      (((hg x).mono inter_subset_left).analyticOnNhd hopen)
      (((hg y).mono inter_subset_right).analyticOnNhd hopen)
      ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected hw
      (frequently_ofReal_nhdsNE ?_) hz
    have hev : ∀ᶠ t : ℝ in 𝓝 z.re, (t : ℂ) ∈ ball (x : ℂ) (r x) ∩ ball (y : ℂ) (r y) :=
      (continuous_ofReal.tendsto _).eventually (hopen.mem_nhds hw)
    filter_upwards [hev] with t ht
    rw [mem_inter_iff, mem_ball, mem_ball, isometry_ofReal.dist_eq, isometry_ofReal.dist_eq] at ht
    rw [hgf x t ht.1, hgf y t ht.2]
  classical
  let G : ℂ → ℂ := fun z ↦ if h : ∃ x : s, z ∈ ball (x : ℂ) (r x) then g h.choose z else 0
  have hG : ∀ x : s, EqOn G (g x) (ball (x : ℂ) (r x)) := by
    intro x z hz
    have h : ∃ x : s, z ∈ ball (x : ℂ) (r x) := ⟨x, hz⟩
    simp only [G, h, ↓reduceDIte]
    exact key _ _ ⟨h.choose_spec, hz⟩
  refine ⟨⋃ x : s, ball (x : ℂ) (r x), isOpen_iUnion fun _ ↦ isOpen_ball,
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩, G, ?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp hz
    have hn : ball (x : ℂ) (r x) ∈ 𝓝 z := isOpen_ball.mem_nhds hx
    refine (((hg x).differentiableAt hn).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [hn] with w hw using hG x hw
  · intro x hx
    rw [hG ⟨x, hx⟩ (mem_ball_self (hr _))]
    exact hgf ⟨x, hx⟩ x (by simpa using hr _)

/-- The real derivatives of `f₀` on an open `s ⊆ ℝ` are the complex derivatives, at real points,
of a function holomorphic on an open `U ⊇ s` that agrees with `f₀` on `s`. -/
theorem iteratedDeriv_eq_of_ofReal_eq {f₀ : ℝ → ℂ} {g : ℂ → ℂ} {U : Set ℂ} {s : Set ℝ}
    (hU : IsOpen U) (hs : IsOpen s) (hg : DifferentiableOn ℂ g U) (hsU : ∀ x ∈ s, (x : ℂ) ∈ U)
    (hgf : ∀ x ∈ s, g x = f₀ x) (k : ℕ) :
    ∀ x ∈ s, iteratedDeriv k f₀ x = iteratedDeriv k g x := by
  induction k with
  | zero => intro x hx; simp [hgf x hx]
  | succ k ih =>
    intro x hx
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have h1 : iteratedDeriv k f₀ =ᶠ[𝓝 x] fun t : ℝ ↦ iteratedDeriv k g t := by
      filter_upwards [hs.mem_nhds hx] with t ht using ih t ht
    rw [h1.deriv_eq]
    have ha : AnalyticAt ℂ (iteratedDeriv k g) x := by
      simpa [iteratedDeriv_eq_iterate] using ((hg.analyticOnNhd hU).iterated_deriv k) x (hsU x hx)
    have hd : DifferentiableAt ℂ (iteratedDeriv k g) x := ha.differentiableAt
    exact hd.hasDerivAt.comp_ofReal.deriv

/-- Taylor's series of a function holomorphic on a disc about a real point `x`, evaluated at
`x + iy`, in the form `∑ ((iy)^k / k!) h^{(k)}(x)`. -/
theorem hasSum_taylor_ofReal_add_I_mul {h : ℂ → ℂ} {x y r : ℝ}
    (hh : DifferentiableOn ℂ h (ball (x : ℂ) r)) (hy : |y| < r) :
    HasSum (fun k : ℕ ↦ ((I * y) ^ k / k !) * iteratedDeriv k h x) (h (x + I * y)) := by
  have hz : (x : ℂ) + I * y ∈ ball (x : ℂ) r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    exact hy
  convert Complex.hasSum_taylorSeries_on_ball hh hz using 2 with k
  simp only [smul_eq_mul, add_sub_cancel_left]
  ring

/-- The plane Cauchy–Kowalevski series at `z` is the Taylor series at `Re z` of any `g`
holomorphic on a disc about `Re z` of radius `> |Im z|` whose derivatives at `Re z` are those of
`f₀`; it converges to `g z`. -/
theorem hasSum_holomorphicCKSeries_of_differentiableOn {f₀ : ℝ → ℂ} {g : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (ball (z.re : ℂ) r)) (hz : |z.im| < r)
    (hfg : ∀ k, iteratedDeriv k f₀ z.re = iteratedDeriv k g z.re) :
    HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re) (g z) := by
  have := hasSum_taylor_ofReal_add_I_mul hg hz
  have hz' : (z.re : ℂ) + I * z.im = z := by rw [mul_comm]; exact re_add_im z
  rw [hz'] at this
  simpa only [hfg] using this

/-- **The disc statement on the rhombus.** If `g` is holomorphic on `|z| < a` and agrees with
`f₀` on `(−a, a)`, the plane Cauchy–Kowalevski series of `f₀` converges to `g` on the rhombus
`|Re z| + |Im z| < a`. -/
theorem hasSum_holomorphicCKSeries_of_ball {a : ℝ} {f₀ : ℝ → ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 a)) (hgf : ∀ x ∈ Ioo (-a) a, g x = f₀ x) {z : ℂ}
    (hz : |z.re| + |z.im| < a) :
    HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re) (g z) ∧
      holomorphicCKSeries f₀ z = g z := by
  have hsU : ∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ ball (0 : ℂ) a := by
    intro x hx
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr hx
  have hre : z.re ∈ Ioo (-a) a := abs_lt.mp (by linarith [abs_nonneg z.im])
  have hball : ball (z.re : ℂ) (a - |z.re|) ⊆ ball 0 a := by
    intro w hw
    rw [mem_ball] at hw ⊢
    have := dist_triangle w (z.re : ℂ) 0
    rw [dist_zero_right (z.re : ℂ), Complex.norm_real, Real.norm_eq_abs] at this
    linarith
  have hS := hasSum_holomorphicCKSeries_of_differentiableOn (f₀ := f₀) (hg.mono hball)
    (by linarith)
    (fun k ↦ iteratedDeriv_eq_of_ofReal_eq isOpen_ball isOpen_Ioo hg hsU hgf k z.re hre)
  exact ⟨hS, hS.tsum_eq⟩

/-- The open set `{z : Re z ∈ s, |Im z| < dist(Re z, ℂ ∖ V)}`. -/
def ckStrip (s : Set ℝ) (V : Set ℂ) : Set ℂ :=
  {z | z.re ∈ s ∧ |z.im| < infDist (z.re : ℂ) Vᶜ}

/-- The strip `ckStrip s V` is open for `s` open. -/
theorem isOpen_ckStrip {s : Set ℝ} (hs : IsOpen s) (V : Set ℂ) : IsOpen (ckStrip s V) :=
  (hs.preimage continuous_re).inter (isOpen_lt (continuous_abs.comp continuous_im)
    ((continuous_infDist_pt _).comp (continuous_ofReal.comp continuous_re)))

/-- The strip `ckStrip s V` lies in `V`. -/
theorem ckStrip_subset (s : Set ℝ) (V : Set ℂ) : ckStrip s V ⊆ V := fun z hz ↦
  Metric.ball_infDist_compl_subset (s := V) (by rw [mem_ball, dist_ofReal_re]; exact hz.2)

/-- A real point of `s` lying in the open set `V` lies in the strip `ckStrip s V`. -/
theorem ofReal_mem_ckStrip {s : Set ℝ} {V : Set ℂ} (hV : IsOpen V) (hVc : Vᶜ.Nonempty) {x : ℝ}
    (hx : x ∈ s) (hxV : (x : ℂ) ∈ V) : (x : ℂ) ∈ ckStrip s V := by
  refine ⟨by simpa using hx, ?_⟩
  simp only [ofReal_re, ofReal_im, abs_zero]
  exact (hV.isClosed_compl.notMem_iff_infDist_pos hVc).mp (by simpa using hxV)

/-- **The corrected holomorphic statement of [Bra10, Proposition 2].** For `f₀` real-analytic on
`(−a, a)` there is an open `Ω ⊆ ℂ` containing `(−a, a)` on which the plane Cauchy–Kowalevski
series converges, its sum `F` is holomorphic, and `F = f₀` on `(−a, a)`. -/
theorem exists_isOpen_holomorphicCKSeries {a : ℝ} {f₀ : ℝ → ℂ}
    (hf : AnalyticOnNhd ℝ f₀ (Ioo (-a) a)) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ Ω) ∧
      (∀ z ∈ Ω, HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re)
        (holomorphicCKSeries f₀ z)) ∧
      DifferentiableOn ℂ (holomorphicCKSeries f₀) Ω ∧
      ∀ x ∈ Ioo (-a) a, holomorphicCKSeries f₀ x = f₀ x := by
  obtain ⟨U, hU, hsU, g, hg, hgf⟩ := exists_differentiableOn_ofReal_eq_of_analyticOnNhd hf
  set V := U ∩ ball 0 (|a| + 1)
  have hV : IsOpen V := hU.inter isOpen_ball
  have hVc : Vᶜ.Nonempty := ⟨((|a| + 1 : ℝ) : ℂ), fun h ↦ by
    have := h.2
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at this
    exact lt_irrefl _ this⟩
  have hsV : ∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ V := by
    intro x hx
    refine ⟨hsU x hx, ?_⟩
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    have := abs_lt.mpr hx
    linarith [le_abs_self a]
  have hsum : ∀ z ∈ ckStrip (Ioo (-a) a) V,
      HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re) (g z) := by
    intro z hz
    exact hasSum_holomorphicCKSeries_of_differentiableOn
      (hg.mono ((Metric.ball_infDist_compl_subset (s := V)).trans inter_subset_left)) hz.2
      (fun k ↦ iteratedDeriv_eq_of_ofReal_eq hU isOpen_Ioo hg hsU hgf k z.re hz.1)
  have heq : EqOn (holomorphicCKSeries f₀) g (ckStrip (Ioo (-a) a) V) :=
    fun z hz ↦ (hsum z hz).tsum_eq
  refine ⟨ckStrip (Ioo (-a) a) V, isOpen_ckStrip isOpen_Ioo V,
    fun x hx ↦ ofReal_mem_ckStrip hV hVc hx (hsV x hx), fun z hz ↦ heq hz ▸ hsum z hz,
    (hg.mono ((ckStrip_subset _ V).trans inter_subset_left)).congr heq, fun x hx ↦ ?_⟩
  rw [heq (ofReal_mem_ckStrip hV hVc hx (hsV x hx)), hgf x hx]

/-- `x ↦ 1/(1 + x²)`, as a function `ℝ → ℂ`, is real-analytic on `ℝ`. -/
theorem analyticOnNhd_inv_one_add_sq :
    AnalyticOnNhd ℝ (fun x : ℝ ↦ (1 + (x : ℂ) ^ 2)⁻¹) univ := by
  intro x _
  have h : AnalyticAt ℝ (fun t : ℝ ↦ 1 + (t : ℂ) ^ 2) x :=
    analyticAt_const.add ((Complex.ofRealCLM.analyticAt x).pow 2)
  refine h.inv ?_
  norm_cast
  positivity

/-- **The obstruction.** No function holomorphic on `|z| < 2` agrees with `1/(1 + x²)` on
`(−2, 2)`: by the identity theorem `(1 + z²) F(z) = 1` on the disc, false at `z = i`. -/
theorem not_exists_differentiableOn_ball_two_eq_inv_one_add_sq :
    ¬ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 2) ∧
      ∀ x ∈ Ioo (-2 : ℝ) 2, F x = (1 + (x : ℂ) ^ 2)⁻¹ := by
  rintro ⟨F, hF, hFx⟩
  have hA : AnalyticOnNhd ℂ (fun z ↦ (1 + z ^ 2) * F z - 1) (ball 0 2) :=
    ((analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).mul
      (hF.analyticOnNhd isOpen_ball)).sub analyticOnNhd_const
  have h0 : ((0 : ℝ) : ℂ) ∈ ball (0 : ℂ) 2 := by simp
  have hz := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball _ _).isPreconnected h0 (frequently_ofReal_nhdsNE (x := 0) ?_)
  · have hI : I ∈ ball (0 : ℂ) 2 := by rw [mem_ball, dist_zero_right, norm_I]; norm_num
    have := hz hI
    simp at this
  · filter_upwards [(isOpen_Ioo (a := (-2 : ℝ)) (b := 2)).mem_nhds (by norm_num)] with t ht
    rw [hFx t ht]
    have : (1 + (t : ℂ) ^ 2) ≠ 0 := by norm_cast; positivity
    simp [this]

/-- **[Bra10, Proposition 2], holomorphic part, as printed, is false**: for `a = 2` and
`f₀(x) = 1/(1 + x²)` the series is not a holomorphic extension of `f₀` to `|z| < 2`. -/
theorem not_holomorphicCKSeries_printed :
    ¬ ∀ a > 0, ∀ f₀ : ℝ → ℂ, AnalyticOnNhd ℝ f₀ (Ioo (-a) a) →
      DifferentiableOn ℂ (holomorphicCKSeries f₀) (ball 0 a) ∧
        ∀ x ∈ Ioo (-a) a, holomorphicCKSeries f₀ x = f₀ x := by
  intro h
  obtain ⟨h1, h2⟩ := h 2 two_pos _ (analyticOnNhd_inv_one_add_sq.mono (subset_univ _))
  exact not_exists_differentiableOn_ball_two_eq_inv_one_add_sq ⟨_, h1, h2⟩

end ClassicalAnalysis
