/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.OscillatorCompact


/-!
# The real spectrum of the harmonic oscillator

`ClassicalAnalysis/Gaussian/HarmonicOscillator.lean` inverts `H − λ` for `λ < 1`; here every real `λ` off the
eigenvalues `2k + 1`:

* `exists_pos_le_abs_sub` — for `λ ∉ {2k + 1}` the distance `δ = infₖ |2k + 1 − λ|` is positive and
  attained;
* `oscillatorResolventAt`, `norm_oscillatorResolventAt_le` — the functional calculus at
  `t ↦ 1/(t − λ)` (cut off where `|t − λ| < δ`), of norm at most `1/δ`;
* `mem_graph_oscillatorResolventAt`, `oscillatorResolventAt_harmonicOscillatorL2` — a two-sided
  inverse of `H − λ`;
* `existsUnique_harmonicOscillatorL2_sub_eq` — **the real spectrum of `H` is `{2k + 1}`**: for real
  `λ ∉ {2k + 1}`, `H − λ` maps its domain bijectively onto `L²(ℝ)`, while at `λ = 2k + 1` it kills `hₖ`.

* `mem_graph_harmonicOscillatorL2_of_tendsto` — **the generator of `e^{−tH}` is exactly `−H`**: if
  `(e^{−tH} x − x)/t` converges as `t → 0⁺`, then `x` lies in the domain of `H`; with
  `tendsto_oscillatorSemigroup_sub_div` of `ClassicalAnalysis/Gaussian/HarmonicOscillator.lean`, the domain of the
  generator is the domain of `H`.

Classical. The complex spectrum, for the complexified operator, is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Topology

namespace ClassicalAnalysis

/-- **The distance from `λ` to the spectrum is attained**: for `λ` not of the form `2k + 1` there is
`δ > 0` with `δ ≤ |2k + 1 − λ|` for every `k`. -/
theorem exists_pos_le_abs_sub {lam : ℝ} (hl : ∀ k : ℕ, lam ≠ 2 * k + 1) :
    ∃ δ > 0, ∀ k : ℕ, δ ≤ |(2 * k + 1 : ℝ) - lam| := by
  have h : Tendsto (fun k : ℕ => |(2 * k + 1 : ℝ) - lam|) cofinite atTop :=
    tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ (-lam)
      tendsto_two_mul_add_one_atTop |>.congr fun k => by ring)
  obtain ⟨a, ha⟩ := h.exists_forall_le
  exact ⟨_, abs_pos.2 (sub_ne_zero.2 (hl a).symm), ha⟩

/-- The resolvent multiplier `t ↦ 1/(t − λ)` where `|t − λ| ≥ δ`, `0` elsewhere. -/
def resolventMultiplier (lam δ t : ℝ) : ℝ := if δ ≤ |t - lam| then (t - lam)⁻¹ else 0

theorem abs_resolventMultiplier_le {lam δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |resolventMultiplier lam δ t| ≤ δ⁻¹ := by
  rw [resolventMultiplier]
  split_ifs with h
  · rw [abs_inv]
    exact inv_anti₀ hδ h
  · simpa using (inv_pos.2 hδ).le

variable {lam δ : ℝ}

/-- **The resolvent** `(H − λ)⁻¹` for real `λ` at distance at least `δ > 0` from the spectrum. -/
def oscillatorResolventAt (lam δ : ℝ) (x : Lp ℝ 2 (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  diagonalCalc hermiteLine (fun k : ℕ => (2 * k + 1 : ℝ)) (resolventMultiplier lam δ) x

theorem norm_oscillatorResolventAt_le (hδ : 0 < δ) (x : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖oscillatorResolventAt lam δ x‖ ≤ δ⁻¹ * ‖x‖ :=
  norm_diagonalCalc_le hermiteLine_isHilbertSum _ (abs_resolventMultiplier_le hδ) x

theorem starProjection_oscillatorResolventAt (hδ : 0 < δ)
    (hk : ∀ k : ℕ, δ ≤ |(2 * k + 1 : ℝ) - lam|) (x : Lp ℝ 2 (volume : Measure ℝ)) (k : ℕ) :
    (hermiteLine k).starProjection (oscillatorResolventAt lam δ x) =
      ((2 * k + 1 : ℝ) - lam)⁻¹ • (hermiteLine k).starProjection x := by
  rw [oscillatorResolventAt, starProjection_diagonalCalc hermiteLine_isHilbertSum _
    (abs_resolventMultiplier_le hδ), resolventMultiplier, ite_eq_left (hk k)]

/-- **`(H − λ)⁻¹` is a right inverse**: it maps into the domain with
`H (H − λ)⁻¹ x = x + λ (H − λ)⁻¹ x`. -/
theorem mem_graph_oscillatorResolventAt (hδ : 0 < δ) (hk : ∀ k : ℕ, δ ≤ |(2 * k + 1 : ℝ) - lam|)
    (x : Lp ℝ 2 (volume : Measure ℝ)) :
    (oscillatorResolventAt lam δ x, x + lam • oscillatorResolventAt lam δ x) ∈
      harmonicOscillatorL2.graph := by
  have hne : ∀ k : ℕ, (2 * k + 1 : ℝ) - lam ≠ 0 := fun k h => by
    have := hk k; rw [h, abs_zero] at this; linarith
  have hproj : ∀ k : ℕ, (hermiteLine k).starProjection (x + lam • oscillatorResolventAt lam δ x) =
      (2 * k + 1 : ℝ) • (hermiteLine k).starProjection (oscillatorResolventAt lam δ x) := fun k => by
    rw [map_add, map_smul, starProjection_oscillatorResolventAt hδ hk, smul_smul, smul_smul]
    have h : (2 * k + 1 : ℝ) * ((2 * k + 1 : ℝ) - lam)⁻¹ = 1 + lam * ((2 * k + 1 : ℝ) - lam)⁻¹ := by
      field_simp [hne k]; ring
    rw [h, add_smul, one_smul]
  refine (mem_graph_diagonalOperator_iff _ hermiteLine_isHilbertSum).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
    (x + lam • oscillatorResolventAt lam δ x)).summable.congr fun k => by rw [hproj]

/-- **`(H − λ)⁻¹` is a left inverse** on the domain. -/
theorem oscillatorResolventAt_harmonicOscillatorL2 (hδ : 0 < δ)
    (hk : ∀ k : ℕ, δ ≤ |(2 * k + 1 : ℝ) - lam|) (y : harmonicOscillatorL2.domain) :
    oscillatorResolventAt lam δ (harmonicOscillatorL2 y - lam • (y : Lp ℝ 2 (volume : Measure ℝ))) =
      y := by
  have hne : ∀ k : ℕ, (2 * k + 1 : ℝ) - lam ≠ 0 := fun k h => by
    have := hk k; rw [h, abs_zero] at this; linarith
  refine eq_of_starProjection_eq hermiteLine_isHilbertSum fun k => ?_
  have hP : (hermiteLine k).starProjection (harmonicOscillatorL2 y) =
      (2 * k + 1 : ℝ) • (hermiteLine k).starProjection (y : Lp ℝ 2 (volume : Measure ℝ)) :=
    starProjection_diagonalOperator hermiteLine_isHilbertSum.OrthogonalFamily
      (fun k : ℕ => (2 * k + 1 : ℝ)) y k
  rw [starProjection_oscillatorResolventAt hδ hk, map_sub, map_smul, hP, ← sub_smul, smul_smul,
    inv_mul_cancel₀ (hne k), one_smul]

/-- **The real spectrum of the harmonic oscillator is `{2k + 1}`**: for real `λ` not of the form
`2k + 1`, `H − λ` is a bijection of its domain onto `L²(ℝ)`, with inverse of norm at most
`1/dist(λ, {2k + 1})`; at `λ = 2k + 1` it is not injective (`harmonicOscillatorL2_hermiteLpR`). -/
theorem existsUnique_harmonicOscillatorL2_sub_eq {lam : ℝ} (hl : ∀ k : ℕ, lam ≠ 2 * k + 1)
    (x : Lp ℝ 2 (volume : Measure ℝ)) :
    ∃! y : harmonicOscillatorL2.domain,
      harmonicOscillatorL2 y - lam • (y : Lp ℝ 2 (volume : Measure ℝ)) = x := by
  obtain ⟨δ, hδ, hk⟩ := exists_pos_le_abs_sub hl
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 (mem_graph_oscillatorResolventAt hδ hk x)
  simp only at hy1 hy2
  have hx : harmonicOscillatorL2 y - lam • (y : Lp ℝ 2 (volume : Measure ℝ)) = x := by
    rw [hy2, hy1]; abel
  refine ⟨y, hx, fun z hz => ?_⟩
  have h1 := oscillatorResolventAt_harmonicOscillatorL2 hδ hk z
  have h2 := oscillatorResolventAt_harmonicOscillatorL2 hδ hk y
  rw [hz] at h1
  rw [hx] at h2
  exact Subtype.ext (h1.symm.trans h2)

/-! ## The generator -/

/-- **The generator of `e^{−tH}` is exactly `−H`**: if `(e^{−tH} x − x)/t → y` as `t → 0⁺`, then `x`
lies in the domain of `H` and `H x = −y`; with `tendsto_oscillatorSemigroup_sub_div` the domain of
the generator is that of `H`. -/
theorem mem_graph_harmonicOscillatorL2_of_tendsto {x y : Lp ℝ 2 (volume : Measure ℝ)}
    (h : Tendsto (fun t => t⁻¹ • (oscillatorSemigroup t x - x)) (𝓝[>] 0) (𝓝 y)) :
    (x, -y) ∈ harmonicOscillatorL2.graph := by
  have hproj : ∀ k : ℕ, (hermiteLine k).starProjection (-y) =
      (2 * k + 1 : ℝ) • (hermiteLine k).starProjection x := fun k => by
    have h1 := ((hermiteLine k).starProjection.continuous.tendsto y).comp h
    have h2 : Tendsto (fun t : ℝ => (t⁻¹ * (Real.exp (-(t * (2 * k + 1))) - 1)) •
        (hermiteLine k).starProjection x) (𝓝[>] 0)
        (𝓝 ((-(2 * k + 1 : ℝ)) • (hermiteLine k).starProjection x)) :=
      (tendsto_exp_neg_mul_sub_one_div _).smul_const _
    have heq : (fun t : ℝ => (hermiteLine k).starProjection (t⁻¹ • (oscillatorSemigroup t x - x))) =ᶠ[𝓝[>] 0]
        fun t : ℝ => (t⁻¹ * (Real.exp (-(t * (2 * k + 1))) - 1)) • (hermiteLine k).starProjection x := by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hk : (1 : ℝ) ≤ 2 * k + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
      rw [map_smul, map_sub, oscillatorSemigroup, starProjection_diagonalCalc hermiteLine_isHilbertSum _
        (abs_oscillatorHeatMultiplier_le ht.le), oscillatorHeatMultiplier, max_eq_left hk]
      module
    have hlim := tendsto_nhds_unique (h1.congr' heq) h2
    rw [map_neg, hlim, neg_smul, neg_neg]
  refine (mem_graph_diagonalOperator_iff _ hermiteLine_isHilbertSum).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum (-y)).summable.congr
    fun k => by rw [hproj]

end ClassicalAnalysis
