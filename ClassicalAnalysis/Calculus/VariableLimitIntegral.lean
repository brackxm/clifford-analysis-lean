/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.ContinuousPartials
public import ClassicalAnalysis.Calculus.InverseCoordinateDerivative
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integrals with a variable upper limit on the plane

For a kernel `K(t, s)`, `t = (t₀, t₁)` a point of the plane `Fin 2 → ℝ`, continuous with continuous
partial derivatives `∂₀K`, `∂₁K` (along the coordinate lines of `t`) on an open set `W` containing
`{(t, s) : t ∈ U, s ∈ [c, t₁]}`, the integral `F(t) = ∫_c^{t₁} K(t, s) ds` is `C¹` on the open `U`,
with the partial derivatives

* `∂₀F(t) = ∫_c^{t₁} ∂₀K(t, s) ds` (differentiation under the integral), and
* `∂₁F(t) = K(t, t₁) + ∫_c^{t₁} ∂₁K(t, s) ds` (the Leibniz rule)

(`contDiffOn_intervalIntegral_upper`).  `coordDeriv_eq_of_hasDerivAt` reads `coordDeriv` off a
derivative along a coordinate line.  This is the calculus of [CPSS14, Theorem 3, proof, p. 8].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology intervalIntegral

namespace ClassicalAnalysis

/-- `∂ᵢF(t)` is the derivative of `F` along the `i`-th coordinate line, when `F` is differentiable
at `t`. -/
theorem coordDeriv_eq_of_hasDerivAt {d : ℕ} {F : (Fin d → ℝ) → ℝ} {t : Fin d → ℝ} (i : Fin d)
    (hF : DifferentiableAt ℝ F t) {D : ℝ}
    (h : HasDerivAt (fun τ => F (Function.update t i τ)) D (t i)) : coordDeriv i F t = D := by
  have hc := (Function.update_eq_self i t ▸ hF).hasFDerivAt.comp_hasDerivAt (t i)
    (hasDerivAt_update t i (t i))
  rw [Function.update_eq_self] at hc
  exact hc.unique h

/-- A point moved along the `i`-th coordinate line by less than `δ` stays in the `δ`-ball. -/
private theorem update_mem_ball {d : ℕ} {t : Fin d → ℝ} {δ u : ℝ} (i : Fin d)
    (hu : |u - t i| < δ) : Function.update t i u ∈ Metric.ball t δ := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hu
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  intro j
  by_cases hj : j = i
  · subst hj; simpa [Real.dist_eq] using hu
  · simpa [Function.update_of_ne hj] using hδ

/-- A box around `{t} × [c, t₁]` inside the open `W`. -/
private theorem exists_box {W : Set ((Fin 2 → ℝ) × ℝ)} (hW : IsOpen W) {c : ℝ}
    {t : Fin 2 → ℝ} (ht : ∀ s ∈ uIcc c (t 1), (t, s) ∈ W) :
    ∃ δ > 0, ∀ t' ∈ Metric.ball t δ, ∀ s ∈ Icc (min c (t 1) - δ) (max c (t 1) + δ),
      (t', s) ∈ W := by
  obtain ⟨δ, hδ, hδW⟩ := ((isCompact_singleton (x := t)).prod
    (isCompact_uIcc (a := c) (b := t 1))).exists_thickening_subset_open hW
    (by rintro ⟨t', s⟩ ⟨h1, h2⟩; simp only [mem_singleton_iff] at h1; subst h1; exact ht s h2)
  refine ⟨δ / 2, by positivity, fun t' ht' s hs => hδW ?_⟩
  rw [Metric.mem_thickening_iff]
  have hm : min c (t 1) ≤ max c (t 1) := min_le_max
  refine ⟨(t, max (min c (t 1)) (min s (max c (t 1)))), ⟨rfl, ?_⟩, ?_⟩
  · rw [uIcc, mem_Icc]
    exact ⟨le_max_left _ _, max_le hm (min_le_right _ _)⟩
  · rw [Prod.dist_eq, max_lt_iff, Real.dist_eq]
    refine ⟨(Metric.mem_ball.1 ht').trans (by linarith), ?_⟩
    dsimp only
    have h1 : s - δ / 2 ≤ min s (max c (t 1)) := le_min (by linarith) (by linarith [hs.2])
    have h2 : max (min c (t 1)) (min s (max c (t 1))) ≤ s + δ / 2 :=
      max_le (by linarith [hs.1]) ((min_le_left _ _).trans (by linarith))
    have h3 : min s (max c (t 1)) ≤ max (min c (t 1)) (min s (max c (t 1))) := le_max_right _ _
    rw [abs_lt]
    constructor <;> linarith

/-- Differentiation under the integral with fixed limits, for a kernel continuous with its
derivative on a compact box. -/
private theorem hasDerivAt_integral_param {k k' : ℝ → ℝ → ℝ} {u₀ ε α β : ℝ} (hε : 0 < ε)
    (hk : ContinuousOn (Function.uncurry k) (Metric.closedBall u₀ ε ×ˢ Icc α β))
    (hk' : ContinuousOn (Function.uncurry k') (Metric.closedBall u₀ ε ×ˢ Icc α β))
    (hd : ∀ u ∈ Metric.ball u₀ ε, ∀ s ∈ Icc α β, HasDerivAt (fun u => k u s) (k' u s) u)
    {c v : ℝ} (hc : c ∈ Icc α β) (hv : v ∈ Icc α β) :
    HasDerivAt (fun u => ∫ s in c..v, k u s) (∫ s in c..v, k' u₀ s) u₀ := by
  have hsub : uIcc c v ⊆ Icc α β := uIcc_subset_Icc hc hv
  have hsub' : uIoc c v ⊆ Icc α β := uIoc_subset_uIcc.trans hsub
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall u₀ ε).prod isCompact_Icc).exists_bound_of_continuousOn hk'
  have hslice : ∀ {h : ℝ → ℝ → ℝ},
      ContinuousOn (Function.uncurry h) (Metric.closedBall u₀ ε ×ˢ Icc α β) →
        ∀ u ∈ Metric.closedBall u₀ ε, ContinuousOn (h u) (Icc α β) := fun hh u hu =>
    hh.comp (continuous_const.prodMk continuous_id : Continuous fun s : ℝ => (u, s)).continuousOn
      (fun s hs => ⟨hu, hs⟩)
  have hu₀ : u₀ ∈ Metric.closedBall u₀ ε := Metric.mem_closedBall_self hε.le
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ => M) (Metric.ball_mem_nhds u₀ hε) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [Metric.ball_mem_nhds u₀ hε] with u hu
    exact ((hslice hk u (Metric.ball_subset_closedBall hu)).mono hsub').aestronglyMeasurable
      measurableSet_uIoc
  · exact ((hslice hk u₀ hu₀).mono hsub).intervalIntegrable
  · exact ((hslice hk' u₀ hu₀).mono hsub').aestronglyMeasurable measurableSet_uIoc
  · exact MeasureTheory.ae_of_all _ fun s hs u hu =>
      hM (u, s) ⟨Metric.ball_subset_closedBall hu, hsub' hs⟩
  · exact MeasureTheory.ae_of_all _ fun s hs u hu => hd u hu s (hsub' hs)

/-- Continuity of a parametric integral with a variable upper limit, for a kernel continuous on
`S × [α, β]`, by clamping the integration variable into `[α, β]`. -/
private theorem continuousOn_integral_param {X : Type*} [TopologicalSpace X] {h : X → ℝ → ℝ}
    {S : Set X} {α β c : ℝ} {b : X → ℝ} (hh : ContinuousOn (Function.uncurry h) (S ×ˢ Icc α β))
    (hb : ContinuousOn b S) (hbS : ∀ x ∈ S, b x ∈ Icc α β) (hc : c ∈ Icc α β) :
    ContinuousOn (fun x => ∫ s in c..b x, h x s) S := by
  have hαβ : α ≤ β := hc.1.trans hc.2
  rw [continuousOn_iff_continuous_domRestrict] at hb ⊢
  have hc' : Continuous (Function.uncurry fun (x : S) s => h x (projIcc α β hαβ s)) :=
    hh.comp_continuous (f := fun p : S × ℝ => ((p.1 : X), (projIcc α β hαβ p.2 : ℝ)))
      (by fun_prop) (fun p => ⟨p.1.2, (projIcc α β hαβ p.2).2⟩)
  have := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (a₀ := c)
    (μ := MeasureTheory.volume) hc' hb
  refine this.congr fun x => integral_congr fun s hs => ?_
  simp [projIcc_of_mem _ (uIcc_subset_Icc hc (hbS x x.2) hs)]

/-- The fundamental theorem of calculus at an interior point of `[α, β]`. -/
private theorem hasDerivAt_integral_upper {k : ℝ → ℝ} {α β c v : ℝ}
    (hk : ContinuousOn k (Icc α β)) (hc : c ∈ Icc α β) (hv : v ∈ Ioo α β) :
    HasDerivAt (fun w => ∫ s in c..w, k s) (k v) v :=
  integral_hasDerivAt_right
    ((hk.mono (uIcc_subset_Icc hc (Ioo_subset_Icc_self hv))).intervalIntegrable)
    ((hk.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v hv)
    (hk.continuousAt (Icc_mem_nhds hv.1 hv.2))

/-- **The variable-limit integral on the plane**: for `K` continuous on an open
`W ⊆ (Fin 2 → ℝ) × ℝ`, with partial derivatives `K₀`, `K₁` along the coordinate lines of `t`
continuous on `W`, and `W ⊇ {(t, s) : t ∈ U, s ∈ [c, t₁]}`, `U` open, the function
`F(t) = ∫_c^{t₁} K(t, s) ds` is `C¹` on `U`, `∂₀F = ∫_c^{t₁} K₀` and
`∂₁F(t) = K(t, t₁) + ∫_c^{t₁} K₁(t, s) ds`. -/
theorem contDiffOn_intervalIntegral_upper {K K₀ K₁ : (Fin 2 → ℝ) → ℝ → ℝ}
    {W : Set ((Fin 2 → ℝ) × ℝ)} (hW : IsOpen W) (hK : ContinuousOn (Function.uncurry K) W)
    (hK₀ : ContinuousOn (Function.uncurry K₀) W) (hK₁ : ContinuousOn (Function.uncurry K₁) W)
    (hd₀ : ∀ p ∈ W, HasDerivAt (fun τ => K (Function.update p.1 0 τ) p.2) (K₀ p.1 p.2) (p.1 0))
    (hd₁ : ∀ p ∈ W, HasDerivAt (fun τ => K (Function.update p.1 1 τ) p.2) (K₁ p.1 p.2) (p.1 1))
    {c : ℝ} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hUW : ∀ t ∈ U, ∀ s ∈ uIcc c (t 1), (t, s) ∈ W) :
    ContDiffOn ℝ 1 (fun t => ∫ s in c..t 1, K t s) U ∧
      (∀ t ∈ U, coordDeriv 0 (fun t => ∫ s in c..t 1, K t s) t = ∫ s in c..t 1, K₀ t s) ∧
      (∀ t ∈ U, coordDeriv 1 (fun t => ∫ s in c..t 1, K t s) t =
        K t (t 1) + ∫ s in c..t 1, K₁ t s) := by
  set F : (Fin 2 → ℝ) → ℝ := fun t => ∫ s in c..t 1, K t s with hF
  have hbox := fun t (ht : t ∈ U) => exists_box hW (hUW t ht)
  have hcomp : ∀ {H : (Fin 2 → ℝ) → ℝ → ℝ}, ContinuousOn (Function.uncurry H) W →
      ∀ {g : ℝ → (Fin 2 → ℝ)}, Continuous g → ∀ {A B : Set ℝ},
      (∀ u ∈ A, ∀ s ∈ B, (g u, s) ∈ W) →
        ContinuousOn (Function.uncurry fun u s => H (g u) s) (A ×ˢ B) :=
    fun hH g hg A B hAB => hH.comp (f := fun p : ℝ × ℝ => (g p.1, p.2))
      (by fun_prop : Continuous fun p : ℝ × ℝ => (g p.1, p.2)).continuousOn
      (fun p hp => hAB _ hp.1 _ hp.2)
  -- the parametric integrals are continuous on `U`
  have hcontU : ∀ {H : (Fin 2 → ℝ) → ℝ → ℝ}, ContinuousOn (Function.uncurry H) W →
      ContinuousOn (fun t => ∫ s in c..t 1, H t s) U := by
    intro H hH t ht
    obtain ⟨δ, hδ, hδW⟩ := hbox t ht
    refine ((continuousOn_integral_param (S := Metric.ball t δ) (α := min c (t 1) - δ)
      (β := max c (t 1) + δ) (b := fun t' => t' 1) (hH.mono ?_)
      (continuous_apply 1).continuousOn ?_ ?_).continuousAt
      (Metric.ball_mem_nhds t hδ)).continuousWithinAt
    · rintro ⟨t', s⟩ ⟨h1, h2⟩; exact hδW t' h1 s h2
    · intro t' ht'
      have := (dist_le_pi_dist t' t 1).trans_lt (Metric.mem_ball.1 ht')
      rw [Real.dist_eq, abs_lt] at this
      constructor <;> linarith [min_le_right c (t 1), le_max_right c (t 1)]
    · constructor <;> linarith [min_le_left c (t 1), le_max_left c (t 1)]
  -- the partial derivative along the first coordinate line
  have hp0 : ∀ t ∈ U, HasDerivAt (fun τ => F (Function.update t 0 τ))
      (∫ s in c..t 1, K₀ t s) (t 0) := by
    intro t ht
    obtain ⟨δ, hδ, hδW⟩ := hbox t ht
    have hmem : ∀ u ∈ Metric.closedBall (t 0) (δ / 2), ∀ s ∈ Icc (min c (t 1)) (max c (t 1)),
        (Function.update t 0 u, s) ∈ W := fun u hu s hs =>
      hδW _ (update_mem_ball 0 (by rw [Metric.mem_closedBall, Real.dist_eq] at hu; linarith))
        s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 : ∀ τ, Function.update t 0 τ 1 = t 1 := fun τ =>
      Function.update_of_ne (by decide) _ _
    have := hasDerivAt_integral_param (k := fun u s => K (Function.update t 0 u) s)
      (k' := fun u s => K₀ (Function.update t 0 u) s) (half_pos hδ)
      (hcomp hK (by fun_prop) hmem) (hcomp hK₀ (by fun_prop) hmem)
      (fun u hu s hs => by
        simpa [Function.update_idem] using
          hd₀ _ (hmem u (Metric.ball_subset_closedBall hu) s hs))
      (c := c) (v := t 1) ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
    simpa only [hF, h1, Function.update_eq_self] using this
  -- the partial derivative along the second coordinate line: the Leibniz rule
  have hp1 : ∀ t ∈ U, HasDerivAt (fun τ => F (Function.update t 1 τ))
      (K t (t 1) + ∫ s in c..t 1, K₁ t s) (t 1) := by
    intro t ht
    obtain ⟨δ, hδ, hδW⟩ := hbox t ht
    set α := min c (t 1) - δ / 2 with hα
    set β := max c (t 1) + δ / 2 with hβ
    have hmem : ∀ u ∈ Metric.closedBall (t 1) (δ / 2), ∀ s ∈ Icc α β,
        (Function.update t 1 u, s) ∈ W := fun u hu s hs =>
      hδW _ (update_mem_ball 1 (by rw [Metric.mem_closedBall, Real.dist_eq] at hu; linarith))
        s ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcαβ : c ∈ Icc α β :=
      ⟨by linarith [min_le_left c (t 1)], by linarith [le_max_left c (t 1)]⟩
    set y₀ : Fin 2 → ℝ := fun _ => t 1 with hy₀
    have hδ4 : (0 : ℝ) < δ / 4 := by positivity
    have hN : ∀ y ∈ Metric.ball y₀ (δ / 4), |y 0 - t 1| < δ / 4 ∧ |y 1 - t 1| < δ / 4 :=
      fun y hy => ⟨by simpa [Real.dist_eq, y₀] using (dist_le_pi_dist y y₀ 0).trans_lt hy,
        by simpa [Real.dist_eq, y₀] using (dist_le_pi_dist y y₀ 1).trans_lt hy⟩
    have hy1 : ∀ y ∈ Metric.ball y₀ (δ / 4), y 1 ∈ Ioo α β := fun y hy => by
      have := abs_lt.1 (hN y hy).2
      constructor <;> linarith [min_le_right c (t 1), le_max_right c (t 1)]
    have hball : ∀ y ∈ Metric.ball y₀ (δ / 4),
        Metric.closedBall (y 0) (δ / 4) ⊆ Metric.closedBall (t 1) (δ / 2) := fun y hy u hu => by
      rw [Metric.mem_closedBall, Real.dist_eq] at hu ⊢
      have := (hN y hy).1
      calc |u - t 1| = |(u - y 0) + (y 0 - t 1)| := by ring_nf
        _ ≤ |u - y 0| + |y 0 - t 1| := abs_add_le _ _
        _ ≤ δ / 2 := by linarith
    have hmemN : ∀ y ∈ Metric.ball y₀ (δ / 4), ∀ s ∈ Icc α β,
        (Function.update t 1 (y 0), s) ∈ W := fun y hy s hs =>
      hmem _ (hball y hy (Metric.mem_closedBall_self hδ4.le)) s hs
    let Φ : (Fin 2 → ℝ) → ℝ := fun y => ∫ s in c..y 1, K (Function.update t 1 (y 0)) s
    let p : Fin 2 → (Fin 2 → ℝ) → ℝ := ![fun y => ∫ s in c..y 1, K₁ (Function.update t 1 (y 0)) s,
      fun y => K (Function.update t 1 (y 0)) (y 1)]
    have hpd : ∀ i, ∀ y ∈ Metric.ball y₀ (δ / 4),
        HasDerivAt (fun τ => Φ (Function.update y i τ)) (p i y) (y i) := by
      intro i y hy
      have hsub := hball y hy
      fin_cases i
      · have := hasDerivAt_integral_param (k := fun u s => K (Function.update t 1 u) s)
          (k' := fun u s => K₁ (Function.update t 1 u) s) (u₀ := y 0) (ε := δ / 4) hδ4
          (hcomp hK (by fun_prop) fun u hu s hs => hmem u (hsub hu) s hs)
          (hcomp hK₁ (by fun_prop) fun u hu s hs => hmem u (hsub hu) s hs)
          (fun u hu s hs => by
            simpa [Function.update_idem] using
              hd₁ _ (hmem u (hsub (Metric.ball_subset_closedBall hu)) s hs))
          hcαβ (Ioo_subset_Icc_self (hy1 y hy))
        simpa [Φ, p] using this
      · have := hasDerivAt_integral_upper (k := K (Function.update t 1 (y 0)))
          (hK.comp (f := fun s => (Function.update t 1 (y 0), s))
            (Continuous.continuousOn (by fun_prop))
            (fun s hs => hmemN y hy s hs)) hcαβ (hy1 y hy)
        simpa [Φ, p] using this
    have hpc : ∀ i, ContinuousAt (p i) y₀ := by
      intro i
      fin_cases i
      · exact (continuousOn_integral_param (S := Metric.ball y₀ (δ / 4))
          (h := fun y s => K₁ (Function.update t 1 (y 0)) s) (b := fun y => y 1)
          (hK₁.comp (f := fun q : (Fin 2 → ℝ) × ℝ => (Function.update t 1 (q.1 0), q.2))
            (Continuous.continuousOn (by fun_prop)) fun q hq => hmemN q.1 hq.1 q.2 hq.2)
          (continuous_apply 1).continuousOn (fun y hy => Ioo_subset_Icc_self (hy1 y hy))
          hcαβ).continuousAt (Metric.ball_mem_nhds _ hδ4)
      · exact (hK.comp (f := fun y : Fin 2 → ℝ => (Function.update t 1 (y 0), y 1))
          (Continuous.continuousOn (by fun_prop))
          (fun y hy => hmemN y hy _ (Ioo_subset_Icc_self (hy1 y hy)))).continuousAt
          (Metric.ball_mem_nhds _ hδ4)
    have hΦ := hasFDerivAt_of_continuousAt_partials (Metric.ball_mem_nhds y₀ hδ4) p hpd hpc
    have hdiag : HasDerivAt (fun τ : ℝ => (fun _ : Fin 2 => τ)) (fun _ => (1 : ℝ)) (t 1) :=
      hasDerivAt_pi.2 fun _ => hasDerivAt_id _
    have := hΦ.comp_hasDerivAt (t 1) hdiag
    convert this using 1
    · funext τ; simp [Φ, hF]
    · simp [p, Fin.sum_univ_two, y₀, Function.update_eq_self]; ring
  have hC : ContDiffOn ℝ 1 F U := contDiffOn_one_of_continuousOn_partials hU
    ![fun t => ∫ s in c..t 1, K₀ t s, fun t => K t (t 1) + ∫ s in c..t 1, K₁ t s]
    (by intro i; fin_cases i; exacts [hp0, hp1])
    (by
      intro i; fin_cases i
      · exact hcontU hK₀
      · exact (hK.comp (f := fun t : Fin 2 → ℝ => (t, t 1)) (Continuous.continuousOn (by fun_prop))
          fun t ht => hUW t ht _ right_mem_uIcc).add (hcontU hK₁))
  have hdiff : ∀ t ∈ U, DifferentiableAt ℝ F t := fun t ht =>
    (hC.contDiffAt (hU.mem_nhds ht)).differentiableAt one_ne_zero
  exact ⟨hC, fun t ht => coordDeriv_eq_of_hasDerivAt 0 (hdiff t ht) (hp0 t ht),
    fun t ht => coordDeriv_eq_of_hasDerivAt 1 (hdiff t ht) (hp1 t ht)⟩

end ClassicalAnalysis
