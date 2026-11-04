/-
Copyright (c) 2023 Geoffrey Irving. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Geoffrey Irving, Michael Brackx
-/
module

public import ClassicalAnalysis.Subharmonic.Basic

/-!
# Hartogs' lemma for subharmonic functions of one complex variable

Vendored from Geoffrey Irving's `ray` (<https://github.com/girving/ray>, commit `53f1708`,
Apache 2.0): the second part of `Ray/Hartogs/Subharmonic.lean`, from `SubharmonicOn.max` on,
with `convexOn_max` from `Ray/Misc/Max.lean`.  The proofs are `ray`'s, moved into the namespace
`ClassicalAnalysis`.  `ray`'s Osgood lemma and its Hartogs theorem in `ℂ²` are not ported.

* `SubharmonicOn.max`, `SubharmonicOn.partialSups`, `SubharmonicOn.monotone_lim`: maxima, and
  continuous increasing limits, of subharmonic functions are subharmonic.
* `AnalyticOnNhd.maxLog_norm_subharmonicOn`: `maxLog b ‖f‖` is subharmonic for `f` analytic with
  values in a separable complex normed space, as the increasing limit of the maxima of
  `maxLog b ‖duals k ∘ f‖`.
* `SuperharmonicOn.hartogs`, `SubharmonicOn.hartogs`: **Hartogs' lemma**.  Subharmonic functions
  bounded above by `b`, with `limsup ≤ c` pointwise on `s`, are eventually `≤ d`, for every
  `d > c`, uniformly on each compact subset of `interior s`.  The proof passes to the
  `ℝ≥0∞`-valued superharmonic functions `b − f_n`, and compares disc averages through Fatou's
  lemma.
-/

@[expose] public section

noncomputable section

open Complex (exp I log)
open Filter (Tendsto liminf limsup atTop)
open MeasureTheory
open Metric (ball closedBall sphere)
open Set (Ioc Icc univ)
open scoped Real NNReal ENNReal Topology

namespace ClassicalAnalysis

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- `max` is convex (`ray`'s `convexOn_max`, `Ray/Misc/Max.lean`). -/
theorem convexOn_max : ConvexOn ℝ univ (fun p : ℝ × ℝ ↦ max p.1 p.2) := by
  apply ConvexOn.sup
  · use convex_univ; intros; simp
  · use convex_univ; intros; simp

/-- The max of two subharmonic functions is subharmonic -/
theorem SubharmonicOn.max {f g : ℂ → ℝ} {s : Set ℂ} (fs : SubharmonicOn f s)
    (gs : SubharmonicOn g s) : SubharmonicOn (fun z ↦ max (f z) (g z)) s := by
  have pc : ContinuousOn (fun z ↦ (f z, g z)) s := fs.cont.prodMk gs.cont
  have mc : ContinuousOn (fun z ↦ Max.max (f z) (g z)) s := continuous_max.comp_continuousOn pc
  rw [subharmonicOn_iff_submean mc]
  intro c r rp cs
  have pi : IntegrableOn (fun t ↦ (f (circleMap c r t), g (circleMap c r t))) itau := by
    refine ContinuousOn.integrableOn_sphere (f := fun z ↦ (f z, g z)) ?_ rp
    exact pc.mono cs
  refine _root_.trans ?_ (ConvexOn.map_set_average_le convexOn_max continuous_max.continuousOn
      isClosed_univ ?_ ?_ ?_ pi ?_)
  · apply max_le_max
    · have e : ∀ p : ℝ × ℝ, p.fst = ContinuousLinearMap.fst ℝ ℝ ℝ p := fun p ↦ by
        simp only [ContinuousLinearMap.fst, ContinuousLinearMap.coe_mk', LinearMap.fst_apply]
      rw [e]; rw [← average_linear_comm pi]
      simp only [ContinuousLinearMap.fst, ContinuousLinearMap.coe_mk', LinearMap.fst_apply]
      exact (fs.mono cs).submean rp
    · have e : ∀ p : ℝ × ℝ, p.snd = ContinuousLinearMap.snd ℝ ℝ ℝ p := fun p ↦ by
        simp only [ContinuousLinearMap.snd, ContinuousLinearMap.coe_mk', LinearMap.snd_apply]
      rw [e]; rw [← average_linear_comm pi]
      simp only [ContinuousLinearMap.snd, ContinuousLinearMap.coe_mk', LinearMap.snd_apply]
      exact (gs.mono cs).submean rp
  · simp only [Ne]; exact NiceVolume.itau.ne_zero
  · exact NiceVolume.itau.ne_top
  · simp only [Set.mem_univ, Filter.eventually_true]
  · exact ContinuousOn.integrableOn_sphere (mc.mono cs) rp

/-- The max of a finite set of subharmonic functions is subharmonic -/
theorem SubharmonicOn.partialSups {f : ℕ → ℂ → ℝ} {s : Set ℂ} (fs : ∀ n, SubharmonicOn (f n) s)
    (n : ℕ) : SubharmonicOn (fun z ↦ partialSups (fun k ↦ f k z) n) s := by
  induction n with
  | zero => simp only [fs 0, partialSups_zero]
  | succ n h =>
    simp only [← Order.succ_eq_add_one, partialSups_succ]
    exact h.max (fs (n + 1))

/-- Continuous, monotonic limits of subharmonic functions are subharmonic -/
theorem SubharmonicOn.monotone_lim {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} {s : Set ℂ}
    (fs : ∀ n, SubharmonicOn (f n) s) (fm : Monotone f)
    (ft : ∀ z, z ∈ s → Tendsto (fun n ↦ f n z) atTop (𝓝 (g z))) (gc : ContinuousOn g s) :
    SubharmonicOn g s := by
  rw [subharmonicOn_iff_submean gc]; intro c r rp cs
  have sm := fun n ↦ ((fs n).mono cs).submean rp
  have r0 : 0 ≤ r := rp.le
  have cts : ∀ t, circleMap c r t ∈ s := fun _ ↦ cs (circleMap_mem_closedBall _ r0 _)
  have mt : Tendsto (fun n ↦ ⨍ t in itau, f n (circleMap c r t)) atTop
      (𝓝 (⨍ t in itau, g (circleMap c r t))) := by
    simp_rw [average_eq]; apply Filter.Tendsto.const_smul
    set b' := fun z ↦ |f 0 z| + |g z|
    set b := fun t ↦ b' (circleMap c r t)
    have bc' : ContinuousOn b' (closedBall c r) :=
      ContinuousOn.add ((fs 0).mono cs).cont.abs (gc.mono cs).abs
    have fcc : ∀ n, Continuous fun t ↦ f n (circleMap c r t) := fun n ↦
      ((fs n).cont.mono cs).comp_continuous (continuous_circleMap _ _) fun t ↦
        circleMap_mem_closedBall _ r0 _
    apply tendsto_integral_of_dominated_convergence b; · intro n; exact (fcc n).aestronglyMeasurable
    · exact ContinuousOn.integrableOn_sphere bc' rp
    · intro n; rw [ae_restrict_iff' measurableSet_itau]; apply ae_of_all; intro t _
      generalize hz : circleMap c r t = z
      have zs : z ∈ s := by rw [← hz]; apply cts
      rw [Real.norm_eq_abs]; rw [abs_le]; constructor
      · calc -b t
          _ ≤ -(|f 0 z| + 0) := by rw [←hz]; bound
          _ = -|f 0 z| := by simp only [add_zero]
          _ ≤ f 0 z := (neg_abs_le _)
          _ ≤ f n z := fm (by simp only [zero_le]) _
      · have mn : Monotone fun n ↦ f n z := fun _ _ ab ↦ fm ab z
        calc f n z
          _ ≤ g z := Monotone.ge_of_tendsto (f := fun n ↦ f n z) mn (ft z zs) n
          _ ≤ |g z| := le_abs_self _
          _ = 0 + |g z| := by ring
          _ ≤ b t := by rw [← hz]; apply add_le_add; apply abs_nonneg; apply le_refl
    · rw [ae_restrict_iff' measurableSet_itau]; apply ae_of_all; intro t _; exact ft _ (cts _)
  exact le_of_tendsto_of_tendsto' (ft c (cs (Metric.mem_closedBall_self r0))) mt sm

/-- `max b (log ‖f z‖)` is subharmonic for analytic `f : ℂ → H`, for a separable Banach space `H`.

    Some machinery is required to handle general Banach spaces: we rewrite `‖f z‖` as the limit
    of norms along larger and larger finite subspaces, and use the fact that `linear ∘ analytic`
    is analytic to reduce to the case of `H = ℂ`. -/
theorem AnalyticOnNhd.maxLog_norm_subharmonicOn [SecondCountableTopology H] {f : ℂ → H}
    {s : Set ℂ} (fa : AnalyticOnNhd ℂ f s) (b : ℝ) : SubharmonicOn (fun z ↦ maxLog b ‖f z‖) s := by
  have gc := ContinuousOn.maxLog_norm fa.continuousOn b
  have ft := fun z (_ : z ∈ s) ↦ duals_lim_tendsto_maxLog_norm b (f z)
  have fs : ∀ n, SubharmonicOn (fun z ↦ partialSups (fun k ↦ maxLog b ‖duals k (f z)‖) n) s := by
    intro m; apply SubharmonicOn.partialSups; intro n
    exact AnalyticOnNhd.maxLogAbsSubharmonicOn ((duals n).comp_analyticOnNhd fa) b
  refine SubharmonicOn.monotone_lim fs ?_ ft gc
  · intro a b ab z
    apply (partialSups _).monotone ab

theorem le_of_lt_imp_le {L : Type} [LinearOrder L] [DenselyOrdered L] {a b : L}
    (h : ∀ c, c < a → c ≤ b) : a ≤ b := by
  contrapose h
  simp only [not_forall, not_le, exists_prop] at h ⊢; rcases exists_between h with ⟨x, bx, xa⟩
  exact ⟨x, xa, bx⟩

/-- A simple characterization of `c ≤ liminf` -/
theorem le_liminf.simple {L : Type} [CompleteLinearOrder L] [DenselyOrdered L] {f : ℕ → L} {c : L} :
    c ≤ atTop.liminf f ↔ ∀ d, d < c → ∀ᶠ n in atTop, d ≤ f n := by
  constructor
  · intro h d dc; rw [Filter.liminf_eq, le_sSup_iff, upperBounds] at h
    simp only [Filter.eventually_atTop, Set.mem_ofPred_eq, forall_exists_index] at h
    specialize h d; contrapose h
    simp only [dc, not_forall, not_le, exists_prop, and_true, Filter.eventually_atTop,
      not_exists] at h ⊢
    intro a n an; rcases h n with ⟨m, nm, fmd⟩
    exact _root_.trans (an m nm) fmd.le
  · intro h; rw [Filter.liminf_eq, le_sSup_iff, upperBounds]
    simp only [Filter.eventually_atTop, Set.mem_ofPred_eq, forall_exists_index]
    intro a ah; apply le_of_lt_imp_le; intro d dc
    rcases Filter.eventually_atTop.mp (h d dc) with ⟨n, hn⟩; exact ah n hn

/-- Superharmonic `ENNReal` functions, which are allowed to take the value `∞` and required
    only to be measurable (which is not good: the right definition would require lower
    semicontinuity). -/
structure SuperharmonicOn (f : ℂ → ENNReal) (s : Set ℂ) : Prop where
  AEMeasurable : AEMeasurable f (volume.restrict s)
  supmean :
    ∀ (c : ℂ) (r : ℝ),
      r > 0 → closedBall c r ⊆ s → f c ≥ ENNReal.ofReal (π * r ^ 2)⁻¹ * ∫⁻ z in closedBall c r, f z

/-- `ENNReal.ofReal (-f)` is superharmonic if `f` is negative superharmonic -/
theorem SubharmonicOn.neg {f : ℂ → ℝ} {s : Set ℂ} (fs : SubharmonicOn f s)
    (fn : ∀ z, z ∈ s → f z ≤ 0) (sm : MeasurableSet s) :
    SuperharmonicOn (fun z ↦ ENNReal.ofReal (-f z)) s :=
  { AEMeasurable := by
      apply ENNReal.measurable_ofReal.aemeasurable.comp_aemeasurable
      apply fs.cont.neg.aemeasurable sm
    supmean := by
      intro c r rp cs
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · rw [← ENNReal.ofReal_mul]; apply ENNReal.ofReal_le_ofReal
        rw [integral_neg, mul_neg]; apply neg_le_neg
        rw [←Complex.volume_closedBall' rp.le, ←smul_eq_mul, ←setAverage_eq]
        exact (fs.mono cs).submean_disk rp; bound
      · exact ContinuousOn.integrableOn_closedBall (fs.mono cs).cont.neg
      · rw [Filter.EventuallyLE]; rw [ae_restrict_iff' measurableSet_closedBall]
        apply Filter.Eventually.of_forall
        intro z zs; simp only [Pi.zero_apply, Right.nonneg_neg_iff]; exact fn z (cs zs) }

lemma NNReal.pi_eq_ofReal_pi : (NNReal.pi : ENNReal) = .ofReal π := by
  rw [←NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]

/-- Hartogs's lemma, superharmonic `ℝ≥0∞` case: superharmonic functions that are bounded below
    and liminf bounded pointwise are liminf bounded uniformly.

    See https://www-users.cse.umn.edu/~garrett/m/complex/hartogs.pdf -/
theorem SuperharmonicOn.hartogs {f : ℕ → ℂ → ENNReal} {s k : Set ℂ} {c : ENNReal}
    (fs : ∀ n, SuperharmonicOn (f n) s) (fc : ∀ z, z ∈ s → (atTop.liminf fun n ↦ f n z) ≥ c)
    (ck : IsCompact k) (ks : k ⊆ interior s) :
    ∀ d, d < c → ∀ᶠ n in atTop, ∀ z, z ∈ k → f n z ≥ d := by
  -- Prepare d and c
  intro d dc
  by_cases dz : d = 0
  · simp only [dz, ge_iff_le, zero_le, imp_true_iff, Filter.eventually_atTop, exists_const]
  have dp : d > 0 := pos_iff_ne_zero.mpr dz
  have df : d ≠ ⊤ := ne_top_of_lt dc
  have drp : d.toReal > 0 := ENNReal.toReal_pos dz df
  -- Choose e ∈ (c,d) so that c → e is due to Fatou, and e → d is due to area bounding
  rcases exists_between dc with ⟨e, de, ec⟩
  have ep : e > 0 := _root_.trans de dp
  have ez : e ≠ 0 := pos_iff_ne_zero.mp ep
  have ef : e ≠ ⊤ := ne_top_of_lt ec
  have erp : e.toReal > 0 := ENNReal.toReal_pos ez ef
  -- Handle induction up from small balls
  apply ck.induction_on (p := fun s ↦ ∀ᶠ (n : ℕ) in atTop, ∀ (z : ℂ), z ∈ s → f n z ≥ d)
  · simp only [Set.mem_empty_iff_false, IsEmpty.forall_iff, Filter.eventually_atTop, imp_true_iff,
      exists_const]
  · intro k0 k1 k01 h1
    refine h1.mp (.of_forall ?_)
    exact fun n a1 z z0 ↦ a1 z (k01 z0)
  · intro k0 k1 h0 h1
    refine (h0.and h1).mp (.of_forall ?_)
    intro n h z zs
    rcases zs with zs | zs
    · exact h.1 z zs
    · exact h.2 z zs
  -- Base case: Hartogs's lemma near a point.  We choose radii r1 < r2 within s, apply
  -- Fatou's lemma at r1, use monotonicity to bound by r2 integrals, and apply the submean
  -- property with radius r2 to get Hartogs's within radius r2-r1.
  intro z zs
  rcases Metric.isOpen_iff.mp isOpen_interior z (ks zs) with ⟨r, rp, rs⟩
  generalize hr2 : r / 2 = r2
  -- We'll use the submean property on disks of radius r2 < r
  generalize hr1 : r2 * Real.sqrt (d.toReal / e.toReal) = r1
  -- We'll apply Fatou's lemma to a disk of radius r1 < r2 < r
  have dep : d.toReal / e.toReal > 0 := div_pos drp erp
  have r2p : r2 > 0 := by rw [← hr2]; exact half_pos rp
  have r1p : r1 > 0 := by rw [← hr1]; exact mul_pos r2p (Real.sqrt_pos_of_pos (div_pos drp erp))
  have r12 : r1 < r2 := by
    rw [← hr1]; apply mul_lt_of_lt_one_right r2p; rw [Real.sqrt_lt dep.le zero_le_one]
    simp only [one_pow]
    apply (div_lt_one erp).mpr; exact (ENNReal.toReal_lt_toReal df ef).mpr de
  have r1r : r1 < r := by apply _root_.trans r12; rw [← hr2]; exact half_lt_self rp
  have r1s : closedBall z r1 ⊆ s :=
    _root_.trans (Metric.closedBall_subset_ball r1r) (_root_.trans rs interior_subset)
  have rde : d = e * (ENNReal.ofReal (π * r1 ^ 2) * ENNReal.ofReal (π * r2 ^ 2)⁻¹) := by
    rw [← ENNReal.ofReal_mul (by bound : π * r1 ^ 2 ≥ 0), ← hr1, mul_pow, Real.sq_sqrt dep.le]
    have smash : π * (r2 ^ 2 * (d.toReal / e.toReal)) * (π * r2 ^ 2)⁻¹ = d.toReal / e.toReal := by
      calc π * (r2 ^ 2 * (d.toReal / e.toReal)) * (π * r2 ^ 2)⁻¹
        _ = π * (r2 ^ 2 * (d.toReal / e.toReal)) * (π⁻¹ * (r2 ^ 2)⁻¹) := by simp_rw [mul_inv]
        _ = d.toReal / e.toReal * (π * π⁻¹) * (r2 ^ 2 * (r2 ^ 2)⁻¹) := by ring_nf
        _ = d.toReal / e.toReal := by simp only [mul_inv_cancel₀ Real.pi_pos.ne',
            mul_inv_cancel₀ (pow_ne_zero _ r2p.ne'), mul_one]
    rw [smash, ENNReal.ofReal_div_of_pos erp, ENNReal.ofReal_toReal df, ENNReal.ofReal_toReal ef]
    rw [ENNReal.mul_div_cancel ez ef]
  have s12 : ∀ w, w ∈ closedBall z (r2 - r1) → closedBall z r1 ⊆ closedBall w r2 := by
    intro w wr; apply Metric.closedBall_subset_closedBall'
    simp only [dist_comm, Metric.mem_closedBall, le_sub_iff_add_le] at wr; rwa [add_comm]
  have r2s : ∀ w, w ∈ closedBall z (r2 - r1) → closedBall w r2 ⊆ s := by
    intro w ws; refine _root_.trans ?_ (_root_.trans rs interior_subset)
    simp only [Complex.dist_eq, ← hr2, Metric.mem_closedBall] at ws ⊢
    apply Metric.closedBall_subset_ball'; simp only [Complex.dist_eq]
    calc r / 2 + ‖w - z‖
      _ ≤ r / 2 + (r / 2 - r1) := by bound
      _ = r - r1 := by ring_nf
      _ < r := sub_lt_self _ r1p
  -- Apply Fatou's lemma to closedBall z (r/2)
  set fi := fun z ↦ atTop.liminf fun n ↦ f n z
  have fm : ∀ n, _root_.AEMeasurable (f n) (volume.restrict (closedBall z r1)) := fun n ↦
    AEMeasurable.mono_set r1s (fs n).AEMeasurable
  have fatou' := lintegral_liminf_le' (u := Filter.atTop) fm
  have im := @set_lintegral_mono_aEMeasurable _ _ (closedBall z r1) (fun _ ↦ c) _
    measurableSet_closedBall fun _ zs ↦ fc _ (r1s zs)
  simp only [lintegral_const, Measure.restrict_apply, MeasurableSet.univ, Set.univ_inter] at im
  have vec : e * volume (closedBall z r1) < c * volume (closedBall z r1) :=
    haveI n := NiceVolume.closedBall z r1p
    (ENNReal.mul_lt_mul_iff_left n.ne_zero n.ne_top).mpr ec
  have fatou := le_liminf.simple.mp (_root_.trans im fatou') (e * volume (closedBall z r1)) vec
  rw [Complex.volume_closedBall, NNReal.pi_eq_ofReal_pi, ←ENNReal.ofReal_pow r1p.le,
    ←ENNReal.ofReal_mul' Real.pi_nonneg, mul_comm _ π] at fatou
  clear fatou' im fc vec
  -- Within radius r2-r1, Fatou's lemma implies local Hartogs's
  use closedBall z (r2 - r1),
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds _ (by bound))
  refine fatou.mp (.of_forall ?_)
  intro n fn w ws
  calc d
    _ = e * (ENNReal.ofReal (π * r1 ^ 2) * ENNReal.ofReal (π * r2 ^ 2)⁻¹) := by rw [rde]
    _ = e * ENNReal.ofReal (π * r1 ^ 2) * ENNReal.ofReal (π * r2 ^ 2)⁻¹ := by rw [mul_assoc]
    _ ≤ (∫⁻ v in closedBall z r1, f n v) * ENNReal.ofReal (π * r2 ^ 2)⁻¹ := (mul_left_mono fn)
    _ ≤ (∫⁻ v in closedBall w r2, f n v) * ENNReal.ofReal (π * r2 ^ 2)⁻¹ :=
      (mul_left_mono (lintegral_mono_set (s12 w ws)))
    _ = ENNReal.ofReal (π * r2 ^ 2)⁻¹ * ∫⁻ v in closedBall w r2, f n v := by rw [mul_comm]
    _ ≤ f n w := (fs n).supmean w r2 r2p (r2s w ws)

/-- Hartogs's lemma, subharmonic case: subharmonic functions that are bounded above and linsup
    bounded pointwise are linsup bounded uniformly.  We write out the definition of `limsup ≤ c`
    since `ℝ` not being complete makes it complicated otherwise.

    See https://www-users.cse.umn.edu/~garrett/m/complex/hartogs.pdf -/
theorem SubharmonicOn.hartogs {f : ℕ → ℂ → ℝ} {s k : Set ℂ} {c b : ℝ}
    (fs : ∀ n, SubharmonicOn (f n) s) (fb : ∀ n z, z ∈ s → f n z ≤ b)
    (fc : ∀ z, z ∈ s → ∀ d, d > c → ∀ᶠ n in atTop, f n z ≤ d) (ck : IsCompact k)
    (ks : k ⊆ interior s) : ∀ d, d > c → ∀ᶠ n in atTop, ∀ z, z ∈ k → f n z ≤ d := by
  -- Deal with degenerate b ≤ c case
  by_cases bc : b ≤ c
  · exact fun d dc ↦ .of_forall fun n z zk ↦
      le_trans (fb n z (_root_.trans ks interior_subset zk)) (_root_.trans bc dc.le)
  simp only [not_le] at bc
  -- Port subharmonic problem to superharmonic ennreal problem
  generalize hf' : (fun n z ↦ f n z - b) = f'
  generalize hg : (fun n z ↦ ENNReal.ofReal (-f' n z)) = g
  have fs' : ∀ n, SubharmonicOn (f' n) s := by
    rw [← hf']; exact fun n ↦ (fs n).add (HarmonicOn.const _).subharmonicOn
  have fn' : ∀ n z, z ∈ interior s → f' n z ≤ 0 := fun n z zs ↦ by
    simp only [← hf', fb n z (interior_subset zs), sub_nonpos]
  have gs : ∀ n, SuperharmonicOn (g n) (interior s) := by
    rw [← hg]; exact fun n ↦ ((fs' n).mono interior_subset).neg (fn' n) measurableSet_interior
  have gc : ∀ z, z ∈ interior s → (atTop.liminf fun n ↦ g n z) ≥ ENNReal.ofReal (b - c) := by
    intro z zs; specialize fc z (interior_subset zs); refine le_liminf.simple.mpr ?_
    intro d dc
    have df : d ≠ ⊤ := ne_top_of_lt dc
    have dc' : b - d.toReal > c := by
      calc b - d.toReal
        _ > b - (ENNReal.ofReal (b - c)).toReal :=
          sub_lt_sub_left ((ENNReal.toReal_lt_toReal df ENNReal.ofReal_ne_top).mpr dc) b
        _ = b - (b - c) := by rw [ENNReal.toReal_ofReal (sub_pos.mpr bc).le]
        _ = c := by ring_nf
    refine (fc _ dc').mp (.of_forall ?_); intro n fb
    calc
      g n z = ENNReal.ofReal (b - f n z) := by simp only [← hg, ← hf', neg_sub]
      _ ≥ ENNReal.ofReal (b - (b - d.toReal)) := by bound
      _ = ENNReal.ofReal d.toReal := by ring_nf
      _ = d := by rw [ENNReal.ofReal_toReal df]
  -- Apply Hartogs's lemma to g
  have ks' := ks
  rw [← interior_interior] at ks'
  have h := SuperharmonicOn.hartogs gs gc ck ks'
  -- Finish up
  intro d dc
  have dc' : ENNReal.ofReal (b - d) < ENNReal.ofReal (b - c) := by
    rw [ENNReal.ofReal_lt_ofReal_iff (sub_pos.mpr bc)]; simpa only [sub_lt_sub_iff_left]
  refine (h _ dc').mp (.of_forall ?_)
  intro n hn z zk; specialize hn z zk
  simp only [← hg, ← hf', neg_sub, ge_iff_le] at hn
  rw [ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (fb n z (interior_subset (ks zk))))] at hn
  rwa [← sub_le_sub_iff_left]

end ClassicalAnalysis
