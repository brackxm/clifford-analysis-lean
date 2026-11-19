/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.RadialMeanValue

/-!
# Harmonic functions of slow growth are of weak slow growth

[BDS82, 25.3, p. 199]: a harmonic `f` on an open `U ⊆ ℝ^{m+1}` that is a left `A`-distribution of
slow growth in `U`, that is `f = ∂^α g` in `U` with `g` continuous and of slow growth
[BDS82, 5.6 (i), p. 33], is of weak slow growth in `U`:
`|f(x)| ≤ C (1 + |x|²)^k (1 + 1/d(x, ∂U))^{k'}` [BDS82, 5.5, p. 32].

* `exists_norm_le_of_harmonicOnNhd_of_iteratedFDeriv` — **Theorem 25.3**: for `N ≥ 2`, `u`
  harmonic on an open `U ⊆ ℝᴺ` with values in a real Banach space, and `u = ∂_{v₁} ⋯ ∂_{v_k} g`
  weakly in `U`, `|g(y)| ≤ C (1 + |y|²)^m` on `U`, one has
  `|u(x)| ≤ C' (1 + |x|²)^m (1 + d(x, ∁U)⁻¹)^k` on `U`.
* `exists_pow_mul_norm_le_of_harmonicOnNhd_of_iteratedFDeriv` — **the growth consequence of
  Theorem 25.8** [BDS82, 25.8, p. 203]: for `u` harmonic on `W ∩ {x_i > 0}`, `W` an open
  neighbourhood of a compact `K ⊆ {x_i = 0}`, and weakly `∂_{v₁} ⋯ ∂_{v_k} g` there with `g`
  bounded, `tᵏ |u(y + t eᵢ)| ≤ C'` for `y ∈ K`, `0 < t ≤ ε`.
* `exists_iteratedFDeriv_iff_exists_norm_le_of_harmonicOnNhd_univ` — **Corollary 25.4 on the
  whole space** [BDS82, 25.4, p. 200]: a harmonic `u` on `ℝᴺ` has such a representation if and
  only if it is of slow growth.

The proof is the source's: at each `x ∈ U` the harmonic testfield
`φₓ(y) = ψ(ρ(x)⁻¹ (y − x))`, `ρ(x) = min(1, d(x, ∁U)/2)`, reproduces `u(x)` up to the factor
`∫ φₓ = ρ(x)ᴺ ∫ ψ` (`integral_radial_smul_eq_of_harmonicOnNhd`, [BDS82, 25.2, p. 199]); moving
the derivatives onto `φₓ` costs `ρ(x)^{−k}`, and `g` is integrated over `B̄(x, ρ(x))`.

## Deviations from the source

The source's hypothesis `f ∈ S'_{(l)}(U; A)` is replaced by its consequence of [BDS82, 5.6 (i)],
the representation `f = ∂^α g` with `g` continuous of slow growth, read weakly against the
smooth compactly supported real test functions in `U` (the topology on `S(U; A)` is not built);
`∂^α` is generalized to `∂_{v₁} ⋯ ∂_{v_k}` along arbitrary directions. "Of slow growth in `U`"
(extendable to a continuous function of slow growth on the whole space) is weakened to the bound
`|g(y)| ≤ C (1 + |y|²)^m` on `U`, and the continuity of `g` is not used: the proof only
integrates this bound over balls. The exponents are explicit: `k = m` of the bound of `g` and
`k' = |α|`. Values lie in any real Banach space rather than in `A`, and harmonicity is mathlib's
`InnerProductSpace.HarmonicOnNhd`. The distance is mathlib's `Metric.infDist x Uᶜ`, which is `0`
when `U` is the whole space, so the factor `(1 + 0⁻¹)^k = 1` matches `d = ∞`. The source's
testfield has a general radius function `r(x)`; the one used here is its example
`r(x) ≈ 1 + 1/d(x, ∂U)`. The source states the theorem for `ℝ^{m+1}`; here `N ≥ 2` is used
for the mean value.

Corollary 25.4 is stated for `U = ℝᴺ`, where weak slow growth is slow growth and (ii) ⇒ (i) is the
representation with `k = 0`, `g = u`; for a convex `U ≠ ℝᴺ` it rests on [BDS82, 5.6 (ii)], whose
proof goes through the topology of `S(U; A)`, and is not formalized.

For 25.8 the source's hypothesis, an extension of `f` to `𝒟'_{(l)}(Ω; A)`, is replaced by what its
proof extracts from it through [BDS82, 5.5]: near the compact set, `f = ∂^α g` on the side
`x_i > 0` with `g` bounded. The compact interval `K` of the hyperplane becomes any compact `K` of
it, `x₀` any coordinate `x_i`, and the exponent of `t` is `|α|`. The source passes through
Corollary 25.4 on a box; here Theorem 25.3 is applied on `W ∩ {x_i > 0}` directly, whose boundary
is at distance at least `t` from `y + t eᵢ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ContDiff

namespace CliffordAnalysis

variable {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The radius of the testfield at `x`: `1` if `U` is everything, otherwise
`min(1, d(x, ∁U)/2)`. -/
private def testRadius (U : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  if infDist x Uᶜ = 0 then 1 else min 1 (infDist x Uᶜ / 2)

private theorem testRadius_pos (U : Set (EuclideanSpace ℝ (Fin N))) (x : EuclideanSpace ℝ (Fin N)) :
    0 < testRadius U x := by
  unfold testRadius
  split_ifs with h
  · exact one_pos
  · exact lt_min one_pos (by have := infDist_nonneg (x := x) (s := Uᶜ); positivity)

private theorem testRadius_le_one (U : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) : testRadius U x ≤ 1 := by
  unfold testRadius
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem closedBall_testRadius_subset {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ U) : closedBall x (testRadius U x) ⊆ U := by
  intro y hy
  by_contra hyU
  have hpos : 0 < infDist x Uᶜ :=
    (hU.isClosed_compl.notMem_iff_infDist_pos ⟨y, hyU⟩).1 (fun h => h hx)
  have hle : infDist x Uᶜ ≤ dist x y := infDist_le_dist_of_mem hyU
  have hρ : testRadius U x ≤ infDist x Uᶜ / 2 := by
    unfold testRadius; simp only [hpos.ne', ↓reduceIte]; exact min_le_right _ _
  rw [mem_closedBall, dist_comm] at hy
  linarith

private theorem inv_testRadius_le (U : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin N)) : (testRadius U x)⁻¹ ≤ 2 * (1 + (infDist x Uᶜ)⁻¹) := by
  have hd := infDist_nonneg (x := x) (s := Uᶜ)
  have hdi : 0 ≤ (infDist x Uᶜ)⁻¹ := inv_nonneg.2 hd
  unfold testRadius
  split_ifs with h
  · rw [inv_one]; linarith
  · rcases le_total 1 (infDist x Uᶜ / 2) with h1 | h1
    · rw [min_eq_left h1, inv_one]; linarith
    · rw [min_eq_right h1]
      have hpos : 0 < infDist x Uᶜ := lt_of_le_of_ne hd (Ne.symm h)
      rw [inv_div, div_eq_mul_inv]
      linarith

/-- The profile of the testfield: `ψ(z) = S(1 − 2|z|²)`, `S` the smooth transition. -/
private def testBump (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.smoothTransition (1 - 2 * ‖z‖ ^ 2)

private theorem contDiff_testBump : ContDiff ℝ ∞ (testBump (N := N)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

private theorem testBump_eq_zero {z : EuclideanSpace ℝ (Fin N)} (hz : 1 < ‖z‖) :
    testBump z = 0 := by
  unfold testBump
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [norm_nonneg z]

private theorem hasCompactSupport_testBump : HasCompactSupport (testBump (N := N)) := by
  refine HasCompactSupport.intro (isCompact_closedBall 0 1) fun z hz => testBump_eq_zero ?_
  simpa [mem_closedBall, dist_zero_right, not_le] using hz

private theorem integral_testBump_pos : 0 < ∫ z, testBump (N := N) z := by
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    contDiff_testBump.continuous hasCompactSupport_testBump
    (fun z => Real.smoothTransition.nonneg _) ?_
  simp [testBump, Real.smoothTransition.one]

/-- **Theorem 25.3 of [BDS82, p. 199]**: a harmonic function on an open `U ⊆ ℝᴺ`, `N ≥ 2`, which
is weakly `∂_{v₁} ⋯ ∂_{v_k} g` in `U` for a `g` with `|g(y)| ≤ C (1 + |y|²)^m` on `U`,
is of weak slow growth in `U`: `|u(x)| ≤ C' (1 + |x|²)^m (1 + d(x, ∁U)⁻¹)^k`. -/
theorem exists_norm_le_of_harmonicOnNhd_of_iteratedFDeriv (hN : 2 ≤ N)
    {U : Set (EuclideanSpace ℝ (Fin N))} (hU : IsOpen U) {u g : EuclideanSpace ℝ (Fin N) → F}
    (hu : InnerProductSpace.HarmonicOnNhd u U) {C : ℝ} {m : ℕ}
    (hgC : ∀ y ∈ U, ‖g y‖ ≤ C * (1 + ‖y‖ ^ 2) ^ m) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin N))
    (hrep : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U →
      ∫ y, φ y • u y = (-1 : ℝ) ^ k • ∫ y, iteratedFDeriv ℝ k φ y v • g y) :
    ∃ C', ∀ x ∈ U, ‖u x‖ ≤ C' * (1 + ‖x‖ ^ 2) ^ m * (1 + (infDist x Uᶜ)⁻¹) ^ k := by
  set ψ : EuclideanSpace ℝ (Fin N) → ℝ := testBump with hψdef
  have hψ : ContDiff ℝ ∞ ψ := contDiff_testBump
  obtain ⟨M, hM⟩ := (hψ.continuous_iteratedFDeriv (m := k)
    (by simp)).bounded_above_of_compact_support (hasCompactSupport_testBump.iteratedFDeriv k)
  set M₀ := max M 0
  set C₀ := max C 0
  set P := ∏ i, ‖v i‖
  set I := ∫ z, ψ z with hIdef
  have hI : 0 < I := integral_testBump_pos
  set V := volume.real (ball (0 : EuclideanSpace ℝ (Fin N)) 1)
  have hP : 0 ≤ P := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨V * M₀ * P * C₀ * 3 ^ m * 2 ^ k / I, fun x hx => ?_⟩
  set ρ := testRadius U x
  have hρ : 0 < ρ := testRadius_pos U x
  have hρ1 : ρ ≤ 1 := testRadius_le_one U x
  have hball : closedBall x ρ ⊆ U := closedBall_testRadius_subset hU hx
  -- the testfield at `x`
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := fun y => ψ (ρ⁻¹ • (y - x)) with hφdef
  have hφ : ContDiff ℝ ∞ φ := hψ.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)
  have hφsupp : tsupport φ ⊆ closedBall x ρ := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra hy'
    rw [mem_closedBall, dist_eq_norm, not_le] at hy'
    apply hy
    refine testBump_eq_zero ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), ← div_eq_inv_mul,
      one_lt_div hρ]
    exact hy'
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall x ρ).of_isClosed_subset (isClosed_tsupport _) hφsupp
  -- the mean value against the testfield
  set Φ : ℝ → ℝ := fun s => Real.smoothTransition (1 - 2 * (ρ⁻¹ * s) ^ 2) with hΦdef
  have hφΦ : ∀ y, φ y = Φ ‖y - x‖ := by
    intro y
    simp only [hφdef, hψdef, hΦdef, testBump, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hρ)]
  have hΦ : ContDiff ℝ 1 Φ :=
    Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul ((contDiff_const.mul contDiff_id).pow 2)))
  have hΦR : ∀ s, ρ ≤ s → Φ s = 0 := by
    intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    have : 1 ≤ ρ⁻¹ * s := by rw [← div_eq_inv_mul, one_le_div hρ]; exact hs
    nlinarith
  have hmean : ∫ y, φ y • u y = (∫ y, φ y) • u x := by
    simp_rw [hφΦ]
    exact integral_radial_smul_eq_of_harmonicOnNhd hN hΦ hΦR
      (fun y hy => (hu y (hball hy)).1.continuousAt.continuousWithinAt)
      (fun y hy => hu y (hball (ball_subset_closedBall hy)))
  have hφint : ∫ y, φ y = ρ ^ N * I := by
    simp only [hφdef]
    rw [integral_sub_right_eq_self (fun y => ψ (ρ⁻¹ • y)) x,
      Measure.integral_comp_inv_smul_of_nonneg volume ψ hρ.le, finrank_euclideanSpace_fin,
      smul_eq_mul]
  -- the derivatives of the testfield
  have hder : ∀ y, ‖iteratedFDeriv ℝ k φ y v‖ ≤ M₀ * ρ⁻¹ ^ k * P := by
    intro y
    set L : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
      ρ⁻¹ • ContinuousLinearMap.id ℝ _
    have hφL : φ = fun y => (ψ ∘ L) (y - x) := by
      funext y; simp [hφdef, L]
    rw [hφL, iteratedFDeriv_comp_sub, L.iteratedFDeriv_comp_right hψ _ (by simp),
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    refine ((ContinuousMultilinearMap.le_opNorm _ _)).trans ?_
    have hprod : ∏ i, ‖L (v i)‖ = ρ⁻¹ ^ k * P := by
      simp only [L, smul_apply, ContinuousLinearMap.id_apply, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ), Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, P]
    rw [hprod, mul_assoc]
    gcongr
    exact (hM _).trans (le_max_left _ _)
  -- the bound for `g` on the ball
  have hgx : ∀ y ∈ closedBall x ρ, ‖g y‖ ≤ C₀ * (3 * (1 + ‖x‖ ^ 2)) ^ m := by
    intro y hy
    refine (hgC y (hball hy)).trans ?_
    have hy' : ‖y‖ ≤ ‖x‖ + 1 := by
      have := norm_sub_norm_le y x
      rw [mem_closedBall, dist_eq_norm] at hy
      linarith
    have h3 : 1 + ‖y‖ ^ 2 ≤ 3 * (1 + ‖x‖ ^ 2) := by
      have := mul_le_mul hy' hy' (norm_nonneg _) (by positivity)
      nlinarith [norm_nonneg y, norm_nonneg x, sq_nonneg (‖x‖ - 1)]
    calc C * (1 + ‖y‖ ^ 2) ^ m ≤ C₀ * (1 + ‖y‖ ^ 2) ^ m :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ C₀ * (3 * (1 + ‖x‖ ^ 2)) ^ m := by
          gcongr
  -- the estimate of the integral
  set B := M₀ * ρ⁻¹ ^ k * P * (C₀ * (3 * (1 + ‖x‖ ^ 2)) ^ m)
  have hint : ‖∫ y, iteratedFDeriv ℝ k φ y v • g y‖ ≤ ρ ^ N * V * B := by
    have hbd : ∀ y, ‖iteratedFDeriv ℝ k φ y v • g y‖ ≤
        (closedBall x ρ).indicator (fun _ => B) y := by
      intro y
      by_cases hy : y ∈ closedBall x ρ
      · rw [indicator_of_mem hy, norm_smul]
        exact mul_le_mul (hder y) (hgx y hy) (norm_nonneg _)
          (by have := hder y; exact (norm_nonneg _).trans this)
      · have h0 : iteratedFDeriv ℝ k φ y = 0 := by
          by_contra h
          exact hy (hφsupp (support_iteratedFDeriv_subset k (Function.mem_support.2 h)))
        rw [indicator_of_notMem hy, h0]
        simp
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)) (Filter.Eventually.of_forall hbd)).trans
      (le_of_eq ?_)
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, measureReal_def,
      Measure.addHaar_closedBall volume x hρ.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    rfl
  -- assemble
  have hmain : ρ ^ N * I * ‖u x‖ ≤ ρ ^ N * V * B := by
    have h := hrep φ hφ hφc (hφsupp.trans hball)
    rw [hmean, hφint] at h
    have : ‖(ρ ^ N * I) • u x‖ = ‖∫ y, iteratedFDeriv ℝ k φ y v • g y‖ := by
      rw [h, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    rw [this]; exact hint
  have hρN : 0 < ρ ^ N := pow_pos hρ N
  have h1 : ‖u x‖ ≤ V * B / I := by
    rw [le_div_iff₀ hI]
    have := hmain
    rw [mul_assoc, mul_assoc] at this
    have := le_of_mul_le_mul_left this hρN
    linarith
  have hB : B ≤ M₀ * (2 * (1 + (infDist x Uᶜ)⁻¹)) ^ k * P *
      (C₀ * (3 * (1 + ‖x‖ ^ 2)) ^ m) := by
    have hM₀ : 0 ≤ M₀ := le_max_right _ _
    have hC₀ : 0 ≤ C₀ := le_max_right _ _
    show M₀ * ρ⁻¹ ^ k * P * (C₀ * (3 * (1 + ‖x‖ ^ 2)) ^ m) ≤ _
    gcongr
    exact inv_testRadius_le U x
  calc ‖u x‖ ≤ V * B / I := h1
    _ ≤ V * (M₀ * (2 * (1 + (infDist x Uᶜ)⁻¹)) ^ k * P * (C₀ * (3 * (1 + ‖x‖ ^ 2)) ^ m)) / I :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hV) hI.le
    _ = V * M₀ * P * C₀ * 3 ^ m * 2 ^ k / I * (1 + ‖x‖ ^ 2) ^ m *
        (1 + (infDist x Uᶜ)⁻¹) ^ k := by
        rw [mul_pow, mul_pow]; field_simp

/-- **The growth consequence of [BDS82, 25.8, p. 203]**, `x_i`-normal case: let `W ⊆ ℝᴺ`, `N ≥ 2`,
be open, containing a compact `K` of the hyperplane `x_i = 0`, and let `u` be harmonic on
`W₊ = W ∩ {x_i > 0}` and weakly `∂_{v₁} ⋯ ∂_{v_k} g` there, `g` bounded on `W₊` (the local form of
a distributional extension of `u` across `x_i = 0`). Then there are `ε > 0` and `C'` with
`y + t eᵢ ∈ W₊` and `tᵏ |u(y + t eᵢ)| ≤ C'` for `y ∈ K`, `0 < t ≤ ε`. -/
theorem exists_pow_mul_norm_le_of_harmonicOnNhd_of_iteratedFDeriv (hN : 2 ≤ N) (i : Fin N)
    {K W : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hK0 : ∀ y ∈ K, y i = 0)
    (hW : IsOpen W) (hKW : K ⊆ W) {u g : EuclideanSpace ℝ (Fin N) → F}
    (hu : InnerProductSpace.HarmonicOnNhd u (W ∩ {x | 0 < x i})) {C : ℝ}
    (hgC : ∀ y ∈ W ∩ {x | 0 < x i}, ‖g y‖ ≤ C) {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin N))
    (hrep : ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ W ∩ {x | 0 < x i} →
      ∫ y, φ y • u y = (-1 : ℝ) ^ k • ∫ y, iteratedFDeriv ℝ k φ y v • g y) :
    ∃ ε > 0, ∃ C', ∀ y ∈ K, ∀ t ∈ Ioc 0 ε,
      y + t • EuclideanSpace.single i 1 ∈ W ∩ {x | 0 < x i} ∧
        t ^ k * ‖u (y + t • EuclideanSpace.single i 1)‖ ≤ C' := by
  set Wp := W ∩ {x : EuclideanSpace ℝ (Fin N) | 0 < x i} with hWp
  have hWpo : IsOpen Wp := hW.inter (isOpen_lt continuous_const (by fun_prop))
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hW hKW
  obtain ⟨C', hC'⟩ := exists_norm_le_of_harmonicOnNhd_of_iteratedFDeriv hN hWpo hu (m := 0)
    (fun y hy => by simpa using hgC y hy) v hrep
  refine ⟨min 1 (δ / 2), lt_min one_pos (half_pos hδ), max C' 0 * 2 ^ k,
    fun y hy t ht => ?_⟩
  set x := y + t • EuclideanSpace.single i (1 : ℝ)
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2.trans (min_le_left _ _)
  have htδ : t ≤ δ / 2 := ht.2.trans (min_le_right _ _)
  have hxi : x i = t := by simp [x, hK0 y hy]
  have hxy : dist x y = t := by
    simp [x, dist_eq_norm, norm_smul, abs_of_pos ht0]
  have hxW : x ∈ W := hsub (mem_cthickening_of_dist_le x y δ K hy (by linarith))
  have hx : x ∈ Wp := ⟨hxW, by simp only [mem_ofPred_eq, hxi]; exact ht0⟩
  refine ⟨hx, ?_⟩
  -- the distance to the complement of `Wp` is at least `t`
  have hd : t ≤ infDist x Wpᶜ := by
    have hyc : y ∈ Wpᶜ := fun h => by
      have := h.2; simp only [mem_ofPred_eq, hK0 y hy] at this; exact lt_irrefl _ this
    refine (le_infDist ⟨y, hyc⟩).2 fun z hz => ?_
    by_cases hzW : z ∈ W
    · have hzi : z i ≤ 0 := by
        by_contra h; exact hz ⟨hzW, by simp only [mem_ofPred_eq]; linarith⟩
      have h1 : ‖(x - z) i‖ ≤ ‖x - z‖ := PiLp.norm_apply_le _ _
      rw [PiLp.sub_apply, Real.norm_eq_abs, hxi] at h1
      rw [dist_eq_norm]
      linarith [le_abs_self (t - z i)]
    · have hzy : δ < dist z y := by
        by_contra h
        exact hzW (hsub (mem_cthickening_of_dist_le z y δ K hy (not_lt.1 h)))
      have := dist_triangle z x y
      rw [hxy, dist_comm z x] at this
      linarith
  have hbound := hC' x hx
  rw [pow_zero, mul_one] at hbound
  have hinv : (infDist x Wpᶜ)⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 hd
  calc t ^ k * ‖u x‖ ≤ t ^ k * (max C' 0 * (1 + t⁻¹) ^ k) := by
        gcongr
        have hdn : 0 ≤ (infDist x Wpᶜ)⁻¹ := inv_nonneg.2 infDist_nonneg
        refine hbound.trans (mul_le_mul (le_max_left _ _)
          (pow_le_pow_left₀ (by linarith) (by linarith) k) (pow_nonneg (by linarith) k)
          (le_max_right _ _))
    _ = max C' 0 * (t + 1) ^ k := by
        rw [← mul_assoc, mul_comm (t ^ k), mul_assoc, ← mul_pow, mul_add, mul_one,
          mul_inv_cancel₀ ht0.ne', add_comm]
    _ ≤ max C' 0 * 2 ^ k := by
        gcongr
        linarith

/-- **Corollary 25.4 of [BDS82, p. 200] on the whole space**: for `N ≥ 2` and `u` harmonic on
`ℝᴺ`, `u` is weakly `∂_{v₁} ⋯ ∂_{v_k} g` for some `g` of slow growth if and only if `u` itself is
of slow growth, `|u(x)| ≤ C (1 + |x|²)^m`. -/
theorem exists_iteratedFDeriv_iff_exists_norm_le_of_harmonicOnNhd_univ (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) → F} (hu : InnerProductSpace.HarmonicOnNhd u univ) :
    (∃ (g : EuclideanSpace ℝ (Fin N) → F) (C : ℝ) (m k : ℕ)
        (v : Fin k → EuclideanSpace ℝ (Fin N)), (∀ y, ‖g y‖ ≤ C * (1 + ‖y‖ ^ 2) ^ m) ∧
        ∀ φ : EuclideanSpace ℝ (Fin N) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          ∫ y, φ y • u y = (-1 : ℝ) ^ k • ∫ y, iteratedFDeriv ℝ k φ y v • g y) ↔
      ∃ (C : ℝ) (m : ℕ), ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖ ^ 2) ^ m := by
  constructor
  · rintro ⟨g, C, m, k, v, hgC, hrep⟩
    obtain ⟨C', hC'⟩ := exists_norm_le_of_harmonicOnNhd_of_iteratedFDeriv hN isOpen_univ hu
      (fun y _ => hgC y) v fun φ hφ hφc _ => hrep φ hφ hφc
    refine ⟨C', m, fun x => ?_⟩
    have h := hC' x (mem_univ x)
    rwa [compl_univ, infDist_empty, inv_zero, add_zero, one_pow, mul_one] at h
  · rintro ⟨C, m, hC⟩
    exact ⟨u, C, m, 0, fun i => i.elim0, hC, fun φ _ _ => by simp [iteratedFDeriv_zero_apply]⟩

end CliffordAnalysis
