/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.CauchyTransform
import CliffordAnalysis.Harmonic.MaximumModulus

/-!
# Monogenic functions regular at infinity: closedness and the entire case

The space `M̃(Ω)` of monogenic functions on the complement `Ω` of a compact set `K` which are
regular at infinity with respect to `E` [BDS82, 17.7, p. 146], in the model `ℝ^{n+1}` with
`Cl_{0,n+1}`. As in `Harmonic/CauchyTransform.lean`, regularity at infinity is read as vanishing
at infinity, `f → 0` along the cocompact filter: for monogenic functions the two agree, by
[BDS82, 17.16–17.17, p. 149], `Harmonic/AsymptoticExtension.lean` (the converse direction is
`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_tendsto`).

## Main results

* `sum_sq_le_of_forall_norm_eq_sum_sq_le_of_tendsto` — the maximum modulus theorem outside a
  ball: a `C²` monogenic `f` on `{‖x‖ > ρ}` vanishing at infinity with `|f|₀ ≤ M` on `‖x‖ = ρ`
  has `|f|₀ ≤ M` on `‖x‖ ≥ ρ`, from [BDS82, 9.10, p. 57] on the shells `ρ < ‖x‖ < R`, `R → ∞`.
* `tendsto_cocompact_of_tendstoLocallyUniformlyOn` — **`M̃(Ω)` is closed in `M(Ω)`**
  [BDS82, 17.8, p. 146], `n + 1 ≥ 2`: a limit, uniform on the compact subsets of `Ω = ℝ^{n+1} ∖ K`,
  of `C²` monogenic functions on `Ω` vanishing at infinity vanishes at infinity.
* `eq_zero_of_smoothDirac_eq_zero_of_tendsto` — **the only entire monogenic function regular at
  infinity is zero** [BDS82, 17.9, p. 147], `M̃(ℝ^{n+1}) = {0}`, from Liouville's theorem
  [BDS82, 12.3.12, p. 99].

## Deviations from the source

The source proves 17.8 with distributions: the `g_j = f_j ψ` form a Cauchy sequence in
`C⁰(ℝ^{n+1})` and their limit is regular at infinity by 17.6. Here the uniform Cauchy property of
the `f_j` on one sphere `‖x‖ = ρ` around `K` (the norm `‖·‖` the sup norm of `ℝ^{n+1}`) is carried
to all of `‖x‖ ≥ ρ` by the maximum modulus theorem outside the ball, so the convergence is uniform
there and the limit vanishes at infinity. Convergence in `M(Ω)` is stated as
`TendstoLocallyUniformlyOn` of the coordinates on `Ω`, for sequences; the limit need not be
assumed monogenic. The left monogenic case only; the right one is the mirror image.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

/-- The sup norm of a real vector is at most the square root of its sum of squares. -/
theorem norm_le_sqrt_sum_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ‖v‖ ≤ √(∑ s, v s ^ 2) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun s => v s ^ 2)
      (fun i _ => sq_nonneg (v i)) (Finset.mem_univ s))

/-- The sum of squares of a real vector is at most the cardinality times its sup norm squared. -/
theorem sum_sq_le_card_mul_norm_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    ∑ s, v s ^ 2 ≤ Fintype.card ι * ‖v‖ ^ 2 := by
  calc ∑ s, v s ^ 2 ≤ ∑ _s : ι, ‖v‖ ^ 2 := Finset.sum_le_sum fun s _ => by
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v s) 2
    _ = Fintype.card ι * ‖v‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- **The maximum modulus theorem outside a ball**, `n + 1 ≥ 2`: for `f` of class `C²` with
`D f = 0` on `{‖x‖ > ρ}`, its coordinates continuous on `{‖x‖ ≥ ρ}` and vanishing at infinity,
`|f|₀² ≤ M²` on `‖x‖ = ρ` gives `|f|₀² ≤ M²` on `‖x‖ ≥ ρ` — [BDS82, 9.10, p. 57] on the shells
`ρ < ‖x‖ < R` (`sum_sq_le_of_forall_frontier_sum_sq_le_of_smoothDirac`), whose outer sphere carries
`|f|₀² ≤ ε` for `R` large. A step of the proof of [BDS82, 17.8, p. 146]. -/
theorem sum_sq_le_of_forall_norm_eq_sum_sq_le_of_tendsto (hn : 2 ≤ n + 1) {ρ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 2 f {y | ρ < ‖y‖}) (hD : EqOn (smoothDirac f) 0 {y | ρ < ‖y‖})
    (hc : ContinuousOn (cliffordCoordinates f) {y | ρ ≤ ‖y‖})
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) {M : ℝ}
    (hM : ∀ y : EuclideanPoint (n + 1), ‖y‖ = ρ → ∑ s, cliffordCoordinates f y s ^ 2 ≤ M ^ 2)
    {x : EuclideanPoint (n + 1)} (hx : ρ ≤ ‖x‖) :
    ∑ s, cliffordCoordinates f x s ^ 2 ≤ M ^ 2 := by
  rcases hx.eq_or_lt with h | h
  · exact hM x h.symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hS : Tendsto (fun y => ∑ s, cliffordCoordinates f y s ^ 2) (cocompact _) (𝓝 0) := by
    have hcont : Continuous fun v : EuclideanCliffordCoordinates (n + 1) => ∑ s, v s ^ 2 := by
      fun_prop
    rw [show (0 : ℝ) = ∑ s, (0 : EuclideanCliffordCoordinates (n + 1)) s ^ 2 by simp]
    exact (hcont.tendsto 0).comp hlim
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 (hS (Iio_mem_nhds hε))
  obtain ⟨R₀, hR₀⟩ := ht.isBounded.subset_closedBall 0
  obtain ⟨R, hRdef⟩ : ∃ R, R = max R₀ ‖x‖ + 1 := ⟨_, rfl⟩
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : Set (EuclideanPoint (n + 1)),
      Ω = {y | ρ < ‖y‖} ∩ {y | ‖y‖ < R} := ⟨_, rfl⟩
  have hΩo : IsOpen Ω := hΩdef ▸
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hΩb : Bornology.IsBounded Ω :=
    (isBounded_ball (x := (0 : EuclideanPoint (n + 1))) (r := R)).subset fun y hy => by
      rw [hΩdef] at hy; exact mem_ball_zero_iff.2 hy.2
  have hcl : closure Ω ⊆ {y | ρ ≤ ‖y‖} ∩ {y | ‖y‖ ≤ R} :=
    closure_minimal (fun y hy => by
        rw [hΩdef] at hy
        exact ⟨le_of_lt (show ρ < ‖y‖ from hy.1), le_of_lt (show ‖y‖ < R from hy.2)⟩)
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
  have hΩsub : Ω ⊆ {y | ρ < ‖y‖} := hΩdef ▸ inter_subset_left
  have hxΩ : x ∈ Ω := by
    rw [hΩdef]; refine ⟨h, ?_⟩
    show ‖x‖ < R
    rw [hRdef]; linarith [le_max_right R₀ ‖x‖]
  have hε' : 0 ≤ M ^ 2 + ε := by positivity
  have key := sum_sq_le_of_forall_frontier_sum_sq_le_of_smoothDirac hn hΩo hΩb
    (hc.mono (hcl.trans inter_subset_left)) (ContDiffOn.mono hf hΩsub) (hD.mono hΩsub)
    (M := √(M ^ 2 + ε)) (fun y hy => ?_) (subset_closure hxΩ)
  · rwa [Real.sq_sqrt hε'] at key
  · rw [Real.sq_sqrt hε']
    rw [hΩo.frontier_eq] at hy
    obtain ⟨hy1, hy2⟩ := hcl hy.1
    have hy3 : ¬ (ρ < ‖y‖ ∧ ‖y‖ < R) := by rw [hΩdef] at hy; exact hy.2
    rcases (show ρ ≤ ‖y‖ from hy1).eq_or_lt with h1 | h1
    · linarith [hM y h1.symm]
    · have h2 : ‖y‖ = R := le_antisymm hy2 (not_lt.1 fun h' => hy3 ⟨h1, h'⟩)
      have hyt : y ∉ t := fun hyt => by
        have := hR₀ hyt
        rw [mem_closedBall_zero_iff] at this
        rw [hRdef] at h2
        linarith [le_max_left R₀ ‖x‖]
      have := hts hyt
      simp only [mem_preimage, mem_Iio] at this
      linarith [sq_nonneg M]

/-- **`M̃(Ω)` is closed in `M(Ω)`** [BDS82, 17.8, p. 146], `n + 1 ≥ 2`: for `K` compact and
`f_j` of class `C²` with `D f_j = 0` on `Ω = ℝ^{n+1} ∖ K`, each vanishing at infinity, if
`f_j → f` uniformly on the compact subsets of `Ω`, then `f` vanishes at infinity. On a sphere
`‖x‖ = ρ` around `K` the `f_j` are uniformly Cauchy; by the maximum modulus theorem outside the
ball (`sum_sq_le_of_forall_norm_eq_sum_sq_le_of_tendsto`) they are so on all of `‖x‖ ≥ ρ`, and
`f` is a uniform limit there of functions vanishing at infinity. -/
theorem tendsto_cocompact_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n + 1)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : ∀ j, CliffordContDiffOn 2 (F j) Kᶜ) (hD : ∀ j, EqOn (smoothDirac (F j)) 0 Kᶜ)
    (hlim : ∀ j, Tendsto (cliffordCoordinates (F j)) (cocompact _) (𝓝 0))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hconv : TendstoLocallyUniformlyOn (fun j => cliffordCoordinates (F j))
      (cliffordCoordinates f) atTop Kᶜ) :
    Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = max r 0 + 1 := ⟨_, rfl⟩
  have hρK : ∀ y : EuclideanPoint (n + 1), ρ ≤ ‖y‖ → y ∈ Kᶜ := fun y hy hyK => by
    have := hr hyK
    rw [mem_closedBall_zero_iff] at this
    rw [hρdef] at hy
    linarith [le_max_left r 0]
  have hSK : sphere (0 : EuclideanPoint (n + 1)) ρ ⊆ Kᶜ := fun y hy =>
    hρK y (mem_sphere_zero_iff_norm.1 hy).ge
  have hU := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hKo).1 hconv _ hSK
    (isCompact_sphere 0 ρ)).uniformCauchySeqOn
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Fintype.card (Finset (Fin (n + 1))) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcdef ▸ Nat.cast_nonneg _
  have hsub : {y : EuclideanPoint (n + 1) | ρ < ‖y‖} ⊆ Kᶜ := fun y hy => hρK y (le_of_lt hy)
  have hFd : ∀ j, ∀ y ∈ Kᶜ, DifferentiableAt ℝ (cliffordCoordinates (F j)) y := fun j y hy =>
    ((show ContDiffOn ℝ 2 (cliffordCoordinates (F j)) Kᶜ from hF j).differentiableOn
      (by norm_num)).differentiableAt (hKo.mem_nhds hy)
  -- the differences are uniformly small on `‖x‖ ≥ ρ`
  have hdiff : ∀ δ > 0, ∃ N, ∀ j ≥ N, ∀ k ≥ N, ∀ x : EuclideanPoint (n + 1), ρ ≤ ‖x‖ →
      ‖cliffordCoordinates (F j) x - cliffordCoordinates (F k) x‖ ≤ √c * δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hU δ hδ
    refine ⟨N, fun j hj k hk x hx => ?_⟩
    obtain ⟨G, hGdef⟩ : ∃ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        G = fun y => F j y + -F k y := ⟨_, rfl⟩
    have hGc : cliffordCoordinates G =
        fun y => cliffordCoordinates (F j) y - cliffordCoordinates (F k) y := by
      funext y; simp [hGdef, cliffordCoordinates_apply, sub_eq_add_neg]
    have hGs : CliffordContDiffOn 2 G {y | ρ < ‖y‖} := by
      unfold CliffordContDiffOn; rw [hGc]
      exact (ContDiffOn.sub (hF j) (hF k)).mono hsub
    have hGD : EqOn (smoothDirac G) 0 {y | ρ < ‖y‖} := fun y hy => by
      have hyK := hsub hy
      have hneg : DifferentiableAt ℝ (cliffordCoordinates fun y => -F k y) y := by
        rw [show cliffordCoordinates (fun y => -F k y) = -cliffordCoordinates (F k) by
          funext z; simp [cliffordCoordinates_apply]]
        exact (hFd k y hyK).neg
      rw [hGdef, smoothDirac_add_apply (hFd j y hyK) hneg, smoothDirac_neg_apply (hFd k y hyK),
        hD j hyK, hD k hyK]
      simp
    have hGco : ContinuousOn (cliffordCoordinates G) {y | ρ ≤ ‖y‖} := by
      rw [hGc]
      exact (ContinuousOn.sub (hF j).continuousOn (hF k).continuousOn).mono fun y hy => hρK y hy
    have hGl : Tendsto (cliffordCoordinates G) (cocompact _) (𝓝 0) := by
      rw [hGc]; simpa using (hlim j).sub (hlim k)
    have hb := sum_sq_le_of_forall_norm_eq_sum_sq_le_of_tendsto hn hGs hGD hGco hGl
      (M := √c * δ) (fun y hy => ?_) hx
    · have h1 := (norm_le_sqrt_sum_sq (cliffordCoordinates G x)).trans (Real.sqrt_le_sqrt hb)
      rw [Real.sqrt_sq (by positivity), hGc] at h1
      exact h1
    · have hyS : y ∈ sphere (0 : EuclideanPoint (n + 1)) ρ := mem_sphere_zero_iff_norm.2 hy
      have hd := (hN j hj k hk y hyS).le
      rw [dist_eq_norm] at hd
      calc ∑ s, cliffordCoordinates G y s ^ 2
          ≤ Fintype.card (Finset (Fin (n + 1))) * ‖cliffordCoordinates G y‖ ^ 2 :=
            sum_sq_le_card_mul_norm_sq _
        _ ≤ c * δ ^ 2 := by
            rw [← hcdef, hGc]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hc0
        _ = (√c * δ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hc0]
  -- pass to the limit
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = ε / (2 * (√c + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  obtain ⟨N, hN⟩ := hdiff δ hδ
  have hfN : ∀ x : EuclideanPoint (n + 1), ρ ≤ ‖x‖ →
      ‖cliffordCoordinates (F N) x - cliffordCoordinates f x‖ ≤ √c * δ := fun x hx => by
    have ht : Tendsto (fun k => cliffordCoordinates (F N) x - cliffordCoordinates (F k) x) atTop
        (𝓝 (cliffordCoordinates (F N) x - cliffordCoordinates f x)) :=
      tendsto_const_nhds.sub (hconv.tendsto_at (hρK x hx))
    exact le_of_tendsto ht.norm (eventually_atTop.2 ⟨N, fun k hk => hN N le_rfl k hk x hx⟩)
  filter_upwards [(isCompact_closedBall (0 : EuclideanPoint (n + 1)) ρ).compl_mem_cocompact,
    Metric.tendsto_nhds.1 (hlim N) δ hδ] with x hx hxN
  rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
  rw [dist_zero_right] at hxN ⊢
  have h1 := norm_sub_le (cliffordCoordinates (F N) x)
    (cliffordCoordinates (F N) x - cliffordCoordinates f x)
  rw [sub_sub_cancel] at h1
  have h2 := hfN x hx.le
  have h3 : (√c + 1) * δ = ε / 2 := by
    rw [hδdef]; field_simp
  nlinarith [Real.sqrt_nonneg c]

/-- **The only entire monogenic function regular at infinity is zero** [BDS82, 17.9, p. 147],
`M̃(ℝ^{n+1}) = {0}`, `n + 1 ≥ 2`: a `C²` function on `ℝ^{n+1}` with `D f = 0` and `f → 0` at
infinity vanishes, by Liouville's theorem [BDS82, 12.3.12, p. 99]
(`eq_const_of_smoothDirac_eq_zero_of_tendsto`). -/
theorem eq_zero_of_smoothDirac_eq_zero_of_tendsto (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    f = 0 := by
  funext x
  have hc : cliffordCoordinates f = fun _ => cliffordCoordinates f x := funext fun y => by
    simp only [cliffordCoordinates_apply,
      eq_const_of_smoothDirac_eq_zero_of_tendsto hn hf hD hlim y x]
  have h0 : cliffordCoordinates f x = 0 := by
    rw [hc] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  rw [cliffordCoordinates_apply] at h0
  exact (euclideanCliffordCoordinateEquiv (n + 1)).injective (by simpa using h0)

end CliffordAnalysis
