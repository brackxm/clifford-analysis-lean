/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.MixedPartial
public import ClassicalAnalysis.Calculus.AnalyticDerivativeEstimate

/-!
# Directional derivatives on open sets, and the Taylor series in one variable

Clifford-free. For `h` smooth on an open set `O` the directional derivatives
`D_v h = fderiv ℝ h · v` (`directionalDeriv`) are smooth on `O`, local, linear, and commute
(`directionalDeriv_comm`); along a fixed direction the iterates are the diagonal values of the
iterated derivative (`eqOn_iterate_directionalDeriv`).

On `ℝ × X`, a function `Φ` analytic at `(0, y)` is, uniformly for `x` near `y`, the sum of its
Taylor series in the first variable,

`Φ(t, x) = ∑ₖ tᵏ/k! (D_{(1,0)})ᵏ Φ(0, x)`,

absolutely convergent, on a box `|t| < r`, `‖x − y‖ < r` (`exists_hasSum_iterate_directionalDeriv`):
the Cauchy estimates of `Φ` near `(0, y)` (`exists_norm_iteratedFDeriv_le_of_analyticAt`) bound the
derivatives of `t ↦ Φ(t, x)` uniformly in `x`. Used for the Cauchy–Kowalevski extension of
inframonogenic functions [MPS09] (`CliffordAnalysis/FunctionTheory/CK/CKInframonogenic.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff Nat

namespace ClassicalAnalysis

section Open

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {O : Set X}

/-- A directional derivative of a function smooth on an open set is smooth there. -/
theorem contDiffOn_directionalDeriv (hO : IsOpen O) {h : X → V} (hh : ContDiffOn ℝ ∞ h O)
    (v : X) : ContDiffOn ℝ ∞ (directionalDeriv v h) O :=
  (hh.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

/-- The iterated directional derivatives of a function smooth on an open set are smooth there. -/
theorem contDiffOn_iterate_directionalDeriv (hO : IsOpen O) {h : X → V}
    (hh : ContDiffOn ℝ ∞ h O) (v : X) (k : ℕ) : ContDiffOn ℝ ∞ ((directionalDeriv v)^[k] h) O := by
  induction k with
  | zero => exact hh
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiffOn_directionalDeriv hO ih v

/-- **Directional derivatives are local on open sets.** -/
theorem directionalDeriv_eqOn {h₁ h₂ : X → V} (hO : IsOpen O) (h : EqOn h₁ h₂ O) (v : X) :
    EqOn (directionalDeriv v h₁) (directionalDeriv v h₂) O := fun p hp => by
  simp only [directionalDeriv, (eventuallyEq_of_mem (hO.mem_nhds hp) h).fderiv_eq]

theorem directionalDeriv_add_apply {f g : X → V} {p : X} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (v : X) :
    directionalDeriv v (fun q => f q + g q) p = directionalDeriv v f p + directionalDeriv v g p := by
  simp only [directionalDeriv, fderiv_fun_add hf hg]; rfl

theorem directionalDeriv_sub_apply {f g : X → V} {p : X} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (v : X) :
    directionalDeriv v (fun q => f q - g q) p = directionalDeriv v f p - directionalDeriv v g p := by
  simp only [directionalDeriv, fderiv_fun_sub hf hg]; rfl

theorem directionalDeriv_neg_apply {f : X → V} {p : X} (v : X) :
    directionalDeriv v (fun q => -f q) p = -directionalDeriv v f p := by
  simp only [directionalDeriv, fderiv_fun_neg]; rfl

theorem directionalDeriv_clm_apply {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : V →L[ℝ] W) {f : X → V} {p : X} (hf : DifferentiableAt ℝ f p) (v : X) :
    directionalDeriv v (fun q => L (f q)) p = L (directionalDeriv v f p) := by
  simp only [directionalDeriv]
  rw [show (fun q => L (f q)) = L ∘ f from rfl, (L.hasFDerivAt.comp p hf.hasFDerivAt).fderiv]
  rfl

theorem directionalDeriv_sum_apply {ι : Type*} (s : Finset ι) {f : ι → X → V} {p : X}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) (v : X) :
    directionalDeriv v (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, directionalDeriv v (f i) p := by
  simp only [directionalDeriv]
  rw [fderiv_fun_sum hf]; simp

/-- **Directional derivatives commute on `C²` functions.** -/
theorem directionalDeriv_comm {f : X → V} {p : X} (hf : ContDiffAt ℝ 2 f p) (v w : X) :
    directionalDeriv w (directionalDeriv v f) p = directionalDeriv v (directionalDeriv w f) p := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have key : ∀ a b : X, directionalDeriv b (directionalDeriv a f) p = fderiv ℝ (fderiv ℝ f) p b a :=
    fun a b => by
      show fderiv ℝ (fun q => fderiv ℝ f q a) p b = _
      rw [show (fun q => fderiv ℝ f q a) = (ContinuousLinearMap.apply ℝ V a) ∘ fderiv ℝ f from rfl,
        ((ContinuousLinearMap.apply ℝ V a).hasFDerivAt.comp p hd.hasFDerivAt).fderiv]
      rfl
  rw [key, key]
  exact hf.isSymmSndFDerivAt (by simp) w v

/-- **The iterates of `D_v` are the diagonal values of the iterated derivative** on an open set
where `h` is smooth: `D_vᵏ h(q) = Dᵏh(q)(v, …, v)`. -/
theorem eqOn_iterate_directionalDeriv (hO : IsOpen O) {h : X → V} (hh : ContDiffOn ℝ ∞ h O)
    (v : X) (k : ℕ) :
    EqOn ((directionalDeriv v)^[k] h) (fun q => iteratedFDeriv ℝ k h q fun _ => v) O := by
  induction k with
  | zero => intro q _; simp
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply', directionalDeriv_eqOn hO ih v hq]
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k h) q :=
      (hh.contDiffAt (hO.mem_nhds hq)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)
    simp only [directionalDeriv]
    rw [show (fun q => iteratedFDeriv ℝ k h q fun _ => v) =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => X) V fun _ => v) ∘
          iteratedFDeriv ℝ k h from rfl,
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => X) V fun _ => v).hasFDerivAt.comp q
        hd.hasFDerivAt).fderiv, iteratedFDeriv_succ_apply_left]
    rfl

end Open

/-! ## The Taylor series in the first variable -/

section Taylor

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V]

/-- **The Taylor series in the first variable converges on a box**: if `Φ` is analytic at
`(0, y) ∈ ℝ × X`, then for some `r > 0`, whenever `‖x − y‖ < r` and `|t| < r`,
`Φ(t, x) = ∑ₖ tᵏ/k! (D_{(1,0)})ᵏ Φ(0, x)`, the series converging absolutely. -/
theorem exists_hasSum_iterate_directionalDeriv {Φ : ℝ × X → V} {y : X}
    (hΦ : AnalyticAt ℝ Φ (0, y)) :
    ∃ r > 0, ∀ x : X, ‖x - y‖ < r → ∀ t : ℝ, |t| < r →
      HasSum (fun k => (t ^ k / k ! : ℝ) •
          (directionalDeriv ((1 : ℝ), (0 : X)))^[k] Φ (0, x)) (Φ (t, x)) ∧
        Summable fun k => ‖(t ^ k / k ! : ℝ) •
          (directionalDeriv ((1 : ℝ), (0 : X)))^[k] Φ (0, x)‖ := by
  obtain ⟨δ, hδ, C, hC, A, hA, hb⟩ := exists_norm_iteratedFDeriv_le_of_analyticAt hΦ
  obtain ⟨ρ, hρ, hρa⟩ := hΦ.exists_ball_analyticOnNhd
  set ε := min δ ρ
  have hε : 0 < ε := lt_min hδ hρ
  set A' := max A 1
  have hA' : 0 < A' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set B : Set (ℝ × X) := ball ((0 : ℝ), y) ε
  have hBo : IsOpen B := isOpen_ball
  have hΦs : ContDiffOn ℝ ∞ Φ B :=
    (hρa.mono (ball_subset_ball (min_le_right _ _))).contDiffOn isOpen_ball.uniqueDiffOn
  have hbB : ∀ q ∈ B, ∀ n, ‖iteratedFDeriv ℝ n Φ q‖ ≤ n ! * C * A' ^ n := fun q hq n =>
    (hb q (ball_subset_ball (min_le_left _ _) hq) n).trans (by
      have : A ^ n ≤ A' ^ n := pow_le_pow_left₀ hA (le_max_left _ _) n
      have h0 : (0 : ℝ) ≤ n ! * C := by positivity
      exact mul_le_mul_of_nonneg_left this h0)
  set r := min (ε / 2) (2 * A')⁻¹
  have hr : 0 < r := lt_min (half_pos hε) (by positivity)
  refine ⟨r, hr, fun x hx t ht => ?_⟩
  set d₀ : ℝ × X := ((1 : ℝ), (0 : X))
  have hd₀ : ‖d₀‖ ≤ 1 := by simp [d₀]
  have hline : ∀ s : ℝ, ((0 : ℝ), x) + s • d₀ = (s, x) := fun s => by
    simp [d₀]
  -- the points `(s, x)` with `|s| < ε` lie in `B`
  have hmem : ∀ s : ℝ, |s| < ε → (s, x) ∈ B := fun s hs => by
    rw [mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, dist_eq_norm]
    exact max_lt hs (hx.trans_le ((min_le_left _ _).trans (half_le_self hε.le)))
  set g : ℝ → V := fun s => Φ (s, x)
  have hg : g = fun s => Φ (((0 : ℝ), x) + s • d₀) := funext fun s => by rw [hline]
  set U : Set ℝ := ball 0 ε
  have hUo : IsOpen U := isOpen_ball
  have hgU : ContDiffOn ℝ ∞ g U := by
    refine hΦs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs => hmem s ?_
    simpa [U] using hs
  -- the iterated derivatives of `g`
  have hder : ∀ k, ∀ s : ℝ, |s| < ε →
      iteratedDeriv k g s = iteratedFDeriv ℝ k Φ (s, x) fun _ => d₀ := fun k s hs => by
    rw [hg, iteratedDeriv_line hBo hΦs ((0 : ℝ), x) d₀ k (by rw [hline]; exact hmem s hs),
      hline]
  have hbound : ∀ k, ∀ s : ℝ, |s| < ε → ‖iteratedDeriv k g s‖ ≤ k ! * C * A' ^ k :=
    fun k s hs => by
      rw [hder k s hs]
      refine (norm_iteratedFDeriv_apply_diag_le Φ k _ d₀).trans ?_
      calc ‖iteratedFDeriv ℝ k Φ (s, x)‖ * ‖d₀‖ ^ k ≤ ‖iteratedFDeriv ℝ k Φ (s, x)‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hd₀) (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact hbB _ (hmem s hs) k
  -- the power series of `g` at `0`
  have hps := hasFPowerSeriesOnBall_of_norm_iteratedFDeriv_le hUo hgU (half_pos hε)
    (closedBall_subset_ball (half_lt_self hε)) hA' fun s hs k => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      refine hbound k s ?_
      have : |s| ≤ ε / 2 := by simpa using hs
      linarith [half_lt_self hε]
  have hcoef : ∀ k, iteratedDeriv k g 0 =
      (directionalDeriv d₀)^[k] Φ (0, x) := fun k => by
    rw [hder k 0 (by simpa using hε), eqOn_iterate_directionalDeriv hBo hΦs d₀ k
      (hmem 0 (by simpa using hε))]
  have hteb : t ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal (min (ε / 2) (2 * A')⁻¹)) := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hr).2 ht
  refine ⟨?_, ?_⟩
  · have hs := hps.hasSum hteb
    rw [zero_add] at hs
    convert hs using 1
    funext k
    rw [smul_apply, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul, hcoef k, div_eq_inv_mul]
  · have htA : |t| * A' < 1 := by
      have h1 : |t| < (2 * A')⁻¹ := ht.trans_le (min_le_right _ _)
      have h2 : |t| * A' < (2 * A')⁻¹ * A' := mul_lt_mul_of_pos_right h1 hA'
      have h3 : (2 * A')⁻¹ * A' = 1 / 2 := by field_simp
      linarith
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) htA).mul_left C)
    rw [← hcoef k, norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
    have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
    have hb' := hbound k 0 (by simpa using hε)
    calc |t| ^ k / k ! * ‖iteratedDeriv k g 0‖ ≤ |t| ^ k / k ! * (k ! * C * A' ^ k) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = C * (|t| * A') ^ k := by field_simp; ring

end Taylor

end ClassicalAnalysis
