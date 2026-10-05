/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Bergman.Evaluation
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# The Bergman space of an open set

[BDS82, 24.5–24.9, pp. 186–188]: for any open `Ω`, `ML²(Ω)`, the monogenic functions in `Ω` that are square
integrable there, as a subspace of `L²(Ω; Cl_{0,n})` — the setting of the source, which takes `Ω` relatively
compact, and of which the unit ball (`Bergman/Space.lean`, `Bergman/Evaluation.lean`) is the case worked out
further.

## Main results

* `bergmanSpaceOn` — the classes of monogenic functions in `L²(Ω; Cl_{0,n})` (`CliffordL2On`).
* `isClosed_bergmanSpaceOn` — **it is closed**, `n ≥ 2`, so a Hilbert space (`completeSpace_bergmanSpaceOn`), by
  `exists_ae_eq_ballCoordinates_of_tendsto`, as for the ball.
* `norm_ballCoordinates_le_of_mem_bergmanSpaceOn`, `exists_norm_ballCoordinates_le_of_isCompact_of_bergmanSpaceOn` —
  **point evaluation is bounded**, uniformly on compact subsets [BDS82, 24.6–24.7], so that convergence in `ML²(Ω)` is
  uniform on compact subsets (`tendstoUniformlyOn_ballCoordinates_of_bergmanSpaceOn`).
* `exists_inner_eq_ballCoordinates_of_bergmanSpaceOn` — **a reproducing kernel** [BDS82, 24.3, 24.8], by Riesz, the
  continuous representative being unique (`ballCoordinates_eqOn_of_ae_eq`), of norm at most `vol B(t, r)^{−1/2}`
  (`exists_inner_eq_ballCoordinates_of_bergmanSpaceOn_norm_le`), and unique [BDS82, 24.4]
  (`eq_of_inner_eq_ballCoordinates_of_bergmanSpaceOn`).
* `separableSpace_bergmanSpaceOn`, `exists_mem_bergmanSpaceOn_of_tendsto` — `ML²(Ω)` is separable [BDS82, 24.11], and
  contains the bounded pointwise limits of its elements that are monogenic [BDS82, 24.9], and for `Ω` bounded every
  bounded monogenic function (`exists_mem_bergmanSpaceOn_of_norm_le`).
* `exists_inner_eq_ballCoordinates_starProjection_bergmanSpaceOn` — the orthogonal projection onto `ML²(Ω)` evaluates
  through the kernel, `(P F)(t)_s = ⟪K, F⟫` [BDS82, 24.10].
* `eq_zero_of_memLp_of_smoothDirac_eq_zero` — `ML²(ℝⁿ) = {0}`: a square-integrable entire monogenic function vanishes.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The Bergman space of an open set** [BDS82, 24.5, p. 186]: the classes in `L²(Ω; Cl_{0,n})` equal almost
everywhere to a `C²` function with `D g = 0` in `Ω`. -/
def bergmanSpaceOn (Ω : Set (EuclideanPoint n)) (hΩ : IsOpen Ω) :
    Submodule ℝ (CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) where
  carrier := {f | ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
    (CliffordContDiffOn 2 g Ω ∧ Set.EqOn (smoothDirac g) 0 Ω) ∧
      (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict
        (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates g}
  zero_mem' := by
    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · have : cliffordCoordinates (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = fun _ => 0 := by
        funext x; simp [cliffordCoordinates]
      rw [CliffordContDiffOn, this]
      exact contDiffOn_const
    · rw [smoothDirac_zero]
      exact fun _ _ => rfl
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Finset (Fin n))) 2
        (volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω))] with y hy
      rw [hy]
      simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply]
  add_mem' := by
    rintro f₁ f₂ ⟨g₁, ⟨hg₁, hD₁⟩, h₁⟩ ⟨g₂, ⟨hg₂, hD₂⟩, h₂⟩
    refine ⟨fun x => g₁ x + g₂ x, ⟨?_, fun x hx => ?_⟩, ?_⟩
    · rw [CliffordContDiffOn, cliffordCoordinates_add]
      exact hg₁.add hg₂
    · have d₁ := (hg₁.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
      have d₂ := (hg₂.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
      rw [smoothDirac_add_apply d₁ d₂, hD₁ hx, hD₂ hx]
      simp
    · filter_upwards [Lp.coeFn_add f₁ f₂, h₁, h₂] with y hy hy₁ hy₂
      rw [hy, Pi.add_apply, hy₁, hy₂]
      simp only [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_add, Pi.add_apply,
        map_add]
  smul_mem' := by
    rintro c f ⟨g, ⟨hg, hD⟩, h⟩
    refine ⟨fun x => c • g x, ⟨?_, fun x hx => ?_⟩, ?_⟩
    · have hc : cliffordCoordinates (fun x => c • g x) = c • cliffordCoordinates g := by
        funext x; simp [cliffordCoordinates]
      rw [CliffordContDiffOn, hc]
      exact hg.const_smul c
    · have d := (hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
      rw [smoothDirac_const_smul_apply d, hD hx]
      simp
    · filter_upwards [Lp.coeFn_smul c f, h] with y hy hy'
      rw [hy, Pi.smul_apply, hy']
      simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply]

/-- **The Bergman space of an open set is closed** in `L²(Ω; Cl_{0,n})` [BDS82, 24.9, p. 188], `n ≥ 2`: as for the
ball (`isClosed_bergmanSpace`), `L²` convergence of monogenic functions is locally uniform, with a monogenic limit
equal to the `L²` limit almost everywhere on each compact subset, hence on `Ω`, a countable union of them. -/
theorem isClosed_bergmanSpaceOn (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) :
    IsClosed (bergmanSpaceOn Ω hΩ : Set (CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω))) := by
  refine isSeqClosed_iff_isClosed.1 fun f f₀ hf hlim => ?_
  choose g hg hfg using hf
  exact exists_ae_eq_ballCoordinates_of_tendsto hn hΩ rfl hg hfg hlim

/-- **The Bergman space of an open set is a Hilbert space** [BDS82, 24.8, p. 188], `n ≥ 2`. -/
theorem completeSpace_bergmanSpaceOn (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) :
    CompleteSpace (bergmanSpaceOn Ω hΩ) :=
  (isClosed_bergmanSpaceOn hn hΩ).completeSpace_coe

/-- **Point evaluation on the Bergman space of an open set** [BDS82, 24.6, pp. 186–187], `n ≥ 2`: for `F ∈ L²(Ω)`
represented by `g`, monogenic in `Ω`, and `B̄(t, r) ⊆ Ω`, `r > 0`, `‖g(t)‖ ≤ vol B(t, r)^{−1/2} ‖F‖`: the mean value
and Cauchy–Schwarz (`norm_le_of_harmonicOnNhd_of_ae_eq`), as for the ball. -/
theorem norm_ballCoordinates_le_of_mem_bergmanSpaceOn (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)} {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hFg : (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)]
      ballCoordinates g)
    {t : 𝔼} {r : ℝ} (hr : 0 < r) (htr : closedBall t r ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    ‖ballCoordinates g t‖ ≤ (volume.real (ball t r)) ^ (-(1 / 2 : ℝ)) * ‖F‖ := by
  exact norm_le_of_harmonicOnNhd_of_ae_eq hn
    ((hg.harmonicOnNhd hΩ hD).comp_CLM (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap)
    hFg hr htr

/-- **The uniform bound on a compact subset** [BDS82, 24.7, p. 187], `n ≥ 2`: for `K` compact in `Ω` there is `C`
with `sup_K ‖g‖ ≤ C ‖F‖` for every `F ∈ L²(Ω)` represented by a monogenic `g`: the balls `B(t, r)`, `t ∈ K`, of one
radius all lie in `Ω` and have the same volume. -/
theorem exists_norm_ballCoordinates_le_of_isCompact_of_bergmanSpaceOn (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) {K : Set 𝔼} (hK : IsCompact K) (hKΩ : K ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    ∃ C, ∀ (F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) (g : EuclideanPoint n → EuclideanCliffordAlgebra n),
      CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)]
        ballCoordinates g →
      ∀ t ∈ K, ‖ballCoordinates g t‖ ≤ C * ‖F‖ := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open (hΩ.preimage (euclideanSpaceEquiv n).continuous) hKΩ
  refine ⟨(volume.real (ball (0 : 𝔼) r)) ^ (-(1 / 2 : ℝ)), fun F g hg hD hFg t ht => ?_⟩
  have htr : closedBall t r ⊆ euclideanSpaceEquiv n ⁻¹' Ω :=
    (closedBall_subset_cthickening ht r).trans hrΩ
  have h := norm_ballCoordinates_le_of_mem_bergmanSpaceOn hn hΩ hg hD hFg hr htr
  rwa [measureReal_def, Measure.addHaar_ball_center, ← measureReal_def] at h

/-- A class in `ML²(Ω)` has one continuous representative on `Ω`: two monogenic representatives agree there. -/
theorem ballCoordinates_eqOn_of_ae_eq {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {g₁ g₂ : EuclideanPoint n → EuclideanCliffordAlgebra n} (h₁ : CliffordContDiffOn 2 g₁ Ω)
    (h₂ : CliffordContDiffOn 2 g₂ Ω)
    (hae : ballCoordinates g₁ =ᵐ[volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates g₂) :
    Set.EqOn (ballCoordinates g₁) (ballCoordinates g₂) (euclideanSpaceEquiv n ⁻¹' Ω) := by
  have hc : ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n}, CliffordContDiffOn 2 g Ω →
      ContinuousOn (ballCoordinates g) (euclideanSpaceEquiv n ⁻¹' Ω) := fun {g} hg =>
    (cliffordCoordinatesEuclideanEquiv n).continuous.comp_continuousOn
      ((show ContDiffOn ℝ 2 _ _ from hg).continuousOn.comp (euclideanSpaceEquiv n).continuous.continuousOn
        fun _ hy => hy)
  exact Measure.eqOn_open_of_ae_eq hae (hΩ.preimage (euclideanSpaceEquiv n).continuous) (hc h₁) (hc h₂)

/-- **`ML²(Ω)` has a reproducing kernel** [BDS82, 24.3 and 24.8, pp. 185 and 188], `n ≥ 2`: for `t ∈ Ω` and each
coordinate `s`, some `K ∈ ML²(Ω)` has `⟪K, F⟫ = g(t)_s` for every `F ∈ ML²(Ω)` with monogenic representative `g` —
the Riesz representative of the bounded evaluation (`exists_norm_ballCoordinates_le_of_isCompact_of_bergmanSpaceOn`),
well defined by `ballCoordinates_eqOn_of_ae_eq`. -/
theorem exists_inner_eq_ballCoordinates_of_bergmanSpaceOn (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) {t : 𝔼} (ht : t ∈ euclideanSpaceEquiv n ⁻¹' Ω) (s : Finset (Fin n)) :
    ∃ K : bergmanSpaceOn Ω hΩ, ∀ (F : bergmanSpaceOn Ω hΩ) (g : EuclideanPoint n → EuclideanCliffordAlgebra n),
      CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      ((F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict
        (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates g →
      inner ℝ K F = ballCoordinates g t s := by
  classical
  have hrep : ∀ F : bergmanSpaceOn Ω hΩ, ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      (CliffordContDiffOn 2 g Ω ∧ Set.EqOn (smoothDirac g) 0 Ω) ∧
      ((F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict
        (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates g := fun F => F.2
  choose G hG hGe using hrep
  -- evaluation does not depend on the representative
  have huniq : ∀ (F : bergmanSpaceOn Ω hΩ) (g : EuclideanPoint n → EuclideanCliffordAlgebra n),
      CliffordContDiffOn 2 g Ω →
      ((F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict
        (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates g →
      ballCoordinates (G F) t = ballCoordinates g t := fun F g hg hFg =>
    ballCoordinates_eqOn_of_ae_eq hΩ (hG F).1 hg ((hGe F).symm.trans hFg) ht
  obtain ⟨C, hC⟩ := exists_norm_ballCoordinates_le_of_isCompact_of_bergmanSpaceOn hn hΩ isCompact_singleton
    (Set.singleton_subset_iff.2 ht)
  -- the evaluation functional
  let ev : bergmanSpaceOn Ω hΩ →ₗ[ℝ] ℝ :=
    { toFun := fun F => ballCoordinates (G F) t s
      map_add' := fun F₁ F₂ => by
        have hsum : ballCoordinates (G (F₁ + F₂)) t = ballCoordinates (fun x => G F₁ x + G F₂ x) t := by
          refine huniq _ _ ?_ ?_
          · rw [CliffordContDiffOn, cliffordCoordinates_add]
            exact (hG F₁).1.add (hG F₂).1
          · filter_upwards [Lp.coeFn_add (F₁ : CliffordL2On n _) F₂, hGe F₁, hGe F₂] with y hy hy₁ hy₂
            rw [Submodule.coe_add, hy, Pi.add_apply, hy₁, hy₂]
            simp only [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_add, Pi.add_apply, map_add]
        show ballCoordinates (G (F₁ + F₂)) t s = ballCoordinates (G F₁) t s + ballCoordinates (G F₂) t s
        rw [hsum]
        simp [ballCoordinates, cliffordCoordinatesL2]
      map_smul' := fun c F => by
        have hsm : ballCoordinates (G (c • F)) t = ballCoordinates (fun x => c • G F x) t := by
          refine huniq _ _ ?_ ?_
          · have hc : cliffordCoordinates (fun x => c • G F x) = c • cliffordCoordinates (G F) := by
              funext x; simp [cliffordCoordinates]
            rw [CliffordContDiffOn, hc]
            exact (hG F).1.const_smul c
          · filter_upwards [Lp.coeFn_smul c (F : CliffordL2On n _), hGe F] with y hy hy'
            rw [Submodule.coe_smul, hy, Pi.smul_apply, hy']
            simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply]
        simp only [hsm, RingHom.id_apply, smul_eq_mul]
        simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply] }
  have hbd : ∀ F, ‖ev F‖ ≤ C * ‖F‖ := fun F =>
    (PiLp.norm_apply_le _ s).trans (hC F (G F) (hG F).1 (hG F).2 (hGe F) t rfl)
  have : CompleteSpace (bergmanSpaceOn Ω hΩ) := completeSpace_bergmanSpaceOn hn hΩ
  refine ⟨(InnerProductSpace.toDual ℝ (bergmanSpaceOn Ω hΩ)).symm (ev.mkContinuous C hbd),
    fun F g hg _ hFg => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, LinearMap.mkContinuous_apply]
  show ballCoordinates (G F) t s = ballCoordinates g t s
  rw [huniq F g hg hFg]

/-- **`ML²(Ω)` is separable** [BDS82, 24.11, p. 188]: a subspace of `L²(Ω)`, which is second countable (mathlib's
`Lp.SecondCountableTopology`, the Lebesgue measure on `ℝⁿ` being separable). -/
theorem separableSpace_bergmanSpaceOn {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) :
    TopologicalSpace.SeparableSpace (bergmanSpaceOn Ω hΩ) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  infer_instance

/-- **A bounded pointwise limit of monogenic functions is in `ML²(Ω)`** [BDS82, 24.9, p. 188]: if the coordinates
of `Gⱼ`, representing `Fⱼ ∈ L²(Ω)`, converge pointwise in `Ω` to those of `g`, monogenic in `Ω`, and the norms `‖Fⱼ‖`
are bounded along a subsequence, then `g` is square integrable on `Ω` and its class is in `ML²(Ω)`: Fatou's lemma, as
for the ball (`memLp_ballCoordinates_of_tendsto`). -/
theorem exists_mem_bergmanSpaceOn_of_tendsto {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {F : ℕ → CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)} {G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hFG : ∀ j, (F j : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)]
      ballCoordinates (G j))
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordContDiffOn 2 g Ω)
    (hD : Set.EqOn (smoothDirac g) 0 Ω)
    (hlim : ∀ y ∈ euclideanSpaceEquiv n ⁻¹' Ω, Tendsto (fun j => ballCoordinates (G j) y) atTop
      (𝓝 (ballCoordinates g y)))
    {C : ℝ} (hC : ∃ᶠ j in atTop, ‖F j‖ ≤ C) :
    ∃ hmem : MemLp (ballCoordinates g) 2 (volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)),
      hmem.toLp _ ∈ bergmanSpaceOn Ω hΩ := by
  have hmem : MemLp (ballCoordinates g) 2 (volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)) := by
    obtain ⟨φ, hφ, hφC⟩ := extraction_of_frequently_atTop hC
    have hae : ∀ᵐ y ∂volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω),
        Tendsto (fun k => (F (φ k) : 𝔼 → _) y) atTop (𝓝 (ballCoordinates g y)) := by
      have hall : ∀ᵐ y ∂volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω),
          ∀ k, (F (φ k) : 𝔼 → _) y = ballCoordinates (G (φ k)) y :=
        ae_all_iff.2 fun k => hFG (φ k)
      filter_upwards [hall, ae_restrict_mem (hΩ.preimage (euclideanSpaceEquiv n).continuous).measurableSet]
        with y hy hyB
      simp only [hy]
      exact (hlim y hyB).comp hφ.tendsto_atTop
    have hmeas : AEStronglyMeasurable (ballCoordinates g) (volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)) :=
      aestronglyMeasurable_of_tendsto_ae atTop (fun k => Lp.aestronglyMeasurable (F (φ k))) hae
    have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun k => Lp.aestronglyMeasurable (F (φ k)))
      _ hmeas hae
    have hk : ∀ k, eLpNorm (F (φ k) : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) 2
        (volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)) ≤ ENNReal.ofReal C := fun k => by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (F (φ k))).ne, ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (hφC k)
    exact memLp_iff.2 (hle.trans_lt ((liminf_le_of_frequently_le' (Frequently.of_forall hk)).trans_lt
      ENNReal.ofReal_lt_top))
  exact ⟨hmem, g, ⟨hg, hD⟩, MemLp.coeFn_toLp _⟩

/-- **The Bergman projection of an open set evaluates through the kernel** [BDS82, 24.10, p. 188], `n ≥ 2`: for
`t ∈ Ω` and each coordinate `s` there is `K ∈ ML²(Ω)` with `(P F)(t)_s = ⟪K, F⟫` for every `F ∈ L²(Ω)`, `P` the
orthogonal projection onto `ML²(Ω)`: the reproducing kernel (`exists_inner_eq_ballCoordinates_of_bergmanSpaceOn`),
and `⟪K, F⟫ = ⟪P K, F⟫ = ⟪K, P F⟫`. -/
theorem exists_inner_eq_ballCoordinates_starProjection_bergmanSpaceOn (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) {t : 𝔼} (ht : t ∈ euclideanSpaceEquiv n ⁻¹' Ω) (s : Finset (Fin n)) :
    have : CompleteSpace (bergmanSpaceOn Ω hΩ) := completeSpace_bergmanSpaceOn hn hΩ
    ∃ K ∈ bergmanSpaceOn Ω hΩ, ∀ (F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω))
      (g : EuclideanPoint n → EuclideanCliffordAlgebra n), CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      (((bergmanSpaceOn Ω hΩ).starProjection F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) :
        𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates g →
      inner ℝ K F = ballCoordinates g t s := by
  intro this
  obtain ⟨K, hK⟩ := exists_inner_eq_ballCoordinates_of_bergmanSpaceOn hn hΩ ht s
  refine ⟨K, K.2, fun F g hg hD hPg => ?_⟩
  rw [← Submodule.starProjection_eq_self_iff.2 K.2, Submodule.inner_starProjection_left_eq_right]
  exact hK ⟨_, Submodule.starProjection_apply_mem _ F⟩ g hg hD hPg

/-- **A square-integrable entire monogenic function vanishes**, `n ≥ 2`: `ML²(ℝⁿ) = {0}`. With `Ω = ℝⁿ` the
evaluation bound (`norm_ballCoordinates_le_of_mem_bergmanSpaceOn`) gives `|g(t)|² vol B(t, r) ≤ ‖g‖²` for every
`r`, and `vol B(t, r) = C rⁿ` is unbounded. -/
theorem eq_zero_of_memLp_of_smoothDirac_eq_zero (hn : 2 ≤ n) {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordContDiffOn 2 g Set.univ) (hD : Set.EqOn (smoothDirac g) 0 Set.univ)
    (hL : MemLp (ballCoordinates g) 2 volume) (x : EuclideanPoint n) : g x = 0 := by
  have hL' : MemLp (ballCoordinates g) 2 (volume.restrict (euclideanSpaceEquiv n ⁻¹' Set.univ)) := by
    rw [Set.preimage_univ, Measure.restrict_univ]; exact hL
  obtain ⟨t, rfl⟩ : ∃ t : 𝔼, euclideanSpaceEquiv n t = x := ⟨(euclideanSpaceEquiv n).symm x, by simp⟩
  -- the evaluation bound at every radius
  obtain ⟨N, hNdef⟩ : ∃ N, N = ‖hL'.toLp (ballCoordinates g)‖ := ⟨_, rfl⟩
  have hb : ∀ r : ℝ, 0 < r → ‖ballCoordinates g t‖ ≤ (volume.real (ball t r)) ^ (-(1 / 2 : ℝ)) * N :=
    fun r hr => hNdef ▸ norm_ballCoordinates_le_of_mem_bergmanSpaceOn hn isOpen_univ hg hD (MemLp.coeFn_toLp _) hr
      (fun _ _ => Set.mem_univ _)
  -- the volume of balls
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = √Real.pi ^ Fintype.card (Fin n) / Real.Gamma (↑(Fintype.card (Fin n)) / 2 + 1) :=
    ⟨_, rfl⟩
  have hC : 0 < C := by
    rw [hCdef]
    exact div_pos (pow_pos (Real.sqrt_pos.2 Real.pi_pos) _) (Real.Gamma_pos_of_pos (by positivity))
  have hvol : ∀ r : ℝ, 0 ≤ r → volume.real (ball t r) = r ^ n * C := fun r hr => by
    rw [measureReal_def, EuclideanSpace.volume_ball, ← hCdef, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hC.le]
  have hzero : ballCoordinates g t = 0 := by
    by_contra hne
    have ha : 0 < ‖ballCoordinates g t‖ := norm_pos_iff.2 hne
    obtain ⟨a, hadef⟩ : ∃ a, a = ‖ballCoordinates g t‖ := ⟨_, rfl⟩
    rw [← hadef] at ha hb
    obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = max 1 (N ^ 2 / (a ^ 2 * C) + 1) := ⟨_, rfl⟩
    have hr1 : 1 ≤ r := hrdef ▸ le_max_left _ _
    have hr2 : N ^ 2 / (a ^ 2 * C) + 1 ≤ r := hrdef ▸ le_max_right _ _
    have hV := hvol r (by linarith)
    have hVpos : 0 < r ^ n * C := by positivity
    have h1 := hb r (by linarith)
    rw [hV, Real.rpow_neg hVpos.le, ← Real.sqrt_eq_rpow] at h1
    have hs : 0 < √(r ^ n * C) := Real.sqrt_pos.2 hVpos
    have h2 : a * √(r ^ n * C) ≤ N := by
      have := mul_le_mul_of_nonneg_right h1 hs.le
      rwa [mul_assoc, mul_comm N, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at this
    have h3 : a ^ 2 * (r ^ n * C) ≤ N ^ 2 := by
      have h0 : 0 ≤ a * √(r ^ n * C) := by positivity
      have := pow_le_pow_left₀ h0 h2 2
      rwa [mul_pow, Real.sq_sqrt hVpos.le] at this
    have h4 : r ≤ r ^ n := le_self_pow₀ hr1 (by omega)
    have h5 : N ^ 2 / (a ^ 2 * C) * (a ^ 2 * C) = N ^ 2 := div_mul_cancel₀ _ (by positivity)
    have hac : 0 < a ^ 2 * C := by positivity
    have h6 := mul_le_mul_of_nonneg_right hr2 hac.le
    have h7 := mul_le_mul_of_nonneg_right h4 hac.le
    rw [add_mul, h5, one_mul] at h6
    have h8 : a ^ 2 * (r ^ n * C) = r ^ n * (a ^ 2 * C) := by ring
    linarith
  have : cliffordCoordinates g (euclideanSpaceEquiv n t) = 0 :=
    (cliffordCoordinatesEuclideanEquiv n).map_eq_zero_iff.1 hzero
  rw [cliffordCoordinates_apply] at this
  exact (euclideanCliffordCoordinateEquiv n).map_eq_zero_iff.1 this

/-- **The size of the Bergman kernel of an open set**, `n ≥ 2`: the kernel `K` at `t` for the coordinate `s`
(`exists_inner_eq_ballCoordinates_of_bergmanSpaceOn`) has `‖K‖ ≤ vol B(t, r)^{−1/2}` for `B̄(t, r) ⊆ Ω`:
`‖K‖² = ⟪K, K⟫ = K(t)_s ≤ vol B(t, r)^{−1/2} ‖K‖` (`norm_ballCoordinates_le_of_mem_bergmanSpaceOn`). -/
theorem exists_inner_eq_ballCoordinates_of_bergmanSpaceOn_norm_le (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) {t : 𝔼} {r : ℝ} (hr : 0 < r) (htr : closedBall t r ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    (s : Finset (Fin n)) :
    ∃ K : bergmanSpaceOn Ω hΩ, (∀ (F : bergmanSpaceOn Ω hΩ) (g : EuclideanPoint n → EuclideanCliffordAlgebra n),
      CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      ((F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict
        (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates g →
      inner ℝ K F = ballCoordinates g t s) ∧ ‖K‖ ≤ (volume.real (ball t r)) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨K, hK⟩ := exists_inner_eq_ballCoordinates_of_bergmanSpaceOn hn hΩ (htr (mem_closedBall_self hr.le)) s
  refine ⟨K, hK, ?_⟩
  obtain ⟨gK, ⟨hgK, hDK⟩, hKg⟩ := K.2
  have hsq : ‖K‖ ^ 2 ≤ (volume.real (ball t r)) ^ (-(1 / 2 : ℝ)) * ‖K‖ := by
    rw [← real_inner_self_eq_norm_sq, hK K gK hgK hDK hKg]
    calc ballCoordinates gK t s ≤ ‖ballCoordinates gK t s‖ := Real.le_norm_self _
      _ ≤ ‖ballCoordinates gK t‖ := PiLp.norm_apply_le _ s
      _ ≤ (volume.real (ball t r)) ^ (-(1 / 2 : ℝ)) * ‖(K : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω))‖ :=
          norm_ballCoordinates_le_of_mem_bergmanSpaceOn hn hΩ hgK hDK hKg hr htr
      _ = (volume.real (ball t r)) ^ (-(1 / 2 : ℝ)) * ‖K‖ := rfl
  rcases (norm_nonneg K).eq_or_lt with h0 | hpos
  · rw [← h0]; exact Real.rpow_nonneg measureReal_nonneg _
  · rw [sq] at hsq
    exact le_of_mul_le_mul_right hsq hpos

/-- **The reproducing kernel of `ML²(Ω)` is unique** [BDS82, 24.4, p. 186]: two elements reproducing the coordinate
`s` at `t` coincide, their inner products with every element of `ML²(Ω)` agreeing. -/
theorem eq_of_inner_eq_ballCoordinates_of_bergmanSpaceOn {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) {t : 𝔼}
    {s : Finset (Fin n)} {K K' : bergmanSpaceOn Ω hΩ}
    (hK : ∀ (F : bergmanSpaceOn Ω hΩ) (g : EuclideanPoint n → EuclideanCliffordAlgebra n),
      CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      ((F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict
        (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates g →
      inner ℝ K F = ballCoordinates g t s)
    (hK' : ∀ (F : bergmanSpaceOn Ω hΩ) (g : EuclideanPoint n → EuclideanCliffordAlgebra n),
      CliffordContDiffOn 2 g Ω → Set.EqOn (smoothDirac g) 0 Ω →
      ((F : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict
        (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates g →
      inner ℝ K' F = ballCoordinates g t s) :
    K = K' :=
  ext_inner_right ℝ fun F => by
    obtain ⟨g, ⟨hg, hD⟩, hFg⟩ := F.2
    rw [hK F g hg hD hFg, hK' F g hg hD hFg]

/-- **Convergence in `ML²(Ω)` is uniform on compact subsets** [BDS82, 24.8, p. 188], `n ≥ 2`: if `Fₖ → F₀` in
`L²(Ω)`, with monogenic representatives `Gₖ` and `g₀`, then `Gₖ → g₀` uniformly on every compact `K ⊆ Ω`: the
uniform evaluation bound (`exists_norm_ballCoordinates_le_of_isCompact_of_bergmanSpaceOn`) for `Fₖ − F₀`, represented
by `Gₖ − g₀`. -/
theorem tendstoUniformlyOn_ballCoordinates_of_bergmanSpaceOn (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) {K : Set 𝔼} (hK : IsCompact K) (hKΩ : K ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {F : ℕ → CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)} {F₀ : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)}
    {G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n} {g₀ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : ∀ k, CliffordContDiffOn 2 (G k) Ω ∧ Set.EqOn (smoothDirac (G k)) 0 Ω)
    (hFG : ∀ k, (F k : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)]
      ballCoordinates (G k))
    (hg₀ : CliffordContDiffOn 2 g₀ Ω) (hD₀ : Set.EqOn (smoothDirac g₀) 0 Ω)
    (hF₀ : (F₀ : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)]
      ballCoordinates g₀)
    (hlim : Tendsto F atTop (𝓝 F₀)) :
    TendstoUniformlyOn (fun k => ballCoordinates (G k)) (ballCoordinates g₀) atTop K := by
  obtain ⟨C, hC⟩ := exists_norm_ballCoordinates_le_of_isCompact_of_bergmanSpaceOn hn hΩ hK hKΩ
  have hcoord : ∀ (a b : EuclideanPoint n → EuclideanCliffordAlgebra n) y,
      ballCoordinates (fun x => a x + -b x) y = ballCoordinates a y - ballCoordinates b y := fun a b y => by
    simp only [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply, map_add, map_neg, sub_eq_add_neg]
  have hdiffrep : ∀ k, CliffordContDiffOn 2 (fun x => G k x + -g₀ x) Ω ∧
      Set.EqOn (smoothDirac fun x => G k x + -g₀ x) 0 Ω := fun k => by
    refine ⟨?_, fun x hx => ?_⟩
    · have : cliffordCoordinates (fun x => G k x + -g₀ x) = cliffordCoordinates (G k) - cliffordCoordinates g₀ := by
        funext y; simp [cliffordCoordinates_apply, sub_eq_add_neg]
      rw [CliffordContDiffOn, this]
      exact (hG k).1.sub hg₀
    · have d₁ := ((hG k).1.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
      have d₂ := (hg₀.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
      have d₂' : DifferentiableAt ℝ (cliffordCoordinates fun y => -g₀ y) x := by
        rw [show cliffordCoordinates (fun y => -g₀ y) = -cliffordCoordinates g₀ by
          funext y; simp [cliffordCoordinates_apply]]
        exact d₂.neg
      rw [smoothDirac_add_apply d₁ d₂', show (fun y => -g₀ y) = fun y => (-1 : ℝ) • g₀ y from
        funext fun y => by simp, smoothDirac_const_smul_apply d₂, (hG k).2 hx, hD₀ hx]
      simp
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim' := tendsto_iff_norm_sub_tendsto_zero.1 hlim
  filter_upwards [(hlim'.eventually (gt_mem_nhds (show (0 : ℝ) < ε / (|C| + 1) by positivity)))] with k hk t ht
  have hrep : ((F k - F₀ : CliffordL2On n (euclideanSpaceEquiv n ⁻¹' Ω)) : 𝔼 → EuclideanSpace ℝ (Finset (Fin n)))
      =ᵐ[volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)] ballCoordinates (fun x => G k x + -g₀ x) := by
    filter_upwards [Lp.coeFn_sub (F k) F₀, hFG k, hF₀] with y hy hy₁ hy₂
    rw [hy, Pi.sub_apply, hy₁, hy₂, hcoord]
  have hb := hC _ _ (hdiffrep k).1 (hdiffrep k).2 hrep t ht
  rw [hcoord] at hb
  rw [dist_eq_norm, norm_sub_rev]
  calc ‖ballCoordinates (G k) t - ballCoordinates g₀ t‖ ≤ C * ‖F k - F₀‖ := hb
    _ ≤ |C| * ‖F k - F₀‖ := mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
    _ ≤ (|C| + 1) * ‖F k - F₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (|C| + 1) * (ε / (|C| + 1)) := mul_lt_mul_of_pos_left hk (by positivity)
    _ = ε := by field_simp

/-- **Bounded monogenic functions on a bounded open set are in its Bergman space**: for `Ω` bounded and `g` monogenic
of class `C²` on `Ω` with `|g| ≤ M` there, `ballCoordinates g` is square integrable on `Ω` and its class is in
`ML²(Ω)` — a bounded measurable function on a set of finite measure. -/
theorem exists_mem_bergmanSpaceOn_of_norm_le {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω) {M : ℝ}
    (hM : ∀ y ∈ euclideanSpaceEquiv n ⁻¹' Ω, ‖ballCoordinates g y‖ ≤ M) :
    ∃ hmem : MemLp (ballCoordinates g) 2 (volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)),
      hmem.toLp _ ∈ bergmanSpaceOn Ω hΩ := by
  have hVo : IsOpen (euclideanSpaceEquiv n ⁻¹' Ω) := hΩ.preimage (euclideanSpaceEquiv n).continuous
  have hVb : Bornology.IsBounded (euclideanSpaceEquiv n ⁻¹' Ω) := by
    rw [← ContinuousLinearEquiv.image_symm_eq_preimage]
    exact ((euclideanSpaceEquiv n).symm : EuclideanPoint n →L[ℝ] 𝔼).lipschitzWith.isBounded_image hb
  have hfin : IsFiniteMeasure (volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hVb.measure_lt_top⟩
  have hc : ContinuousOn (ballCoordinates g) (euclideanSpaceEquiv n ⁻¹' Ω) :=
    (cliffordCoordinatesEuclideanEquiv n).continuous.comp_continuousOn
      ((show ContDiffOn ℝ 2 _ _ from hg).continuousOn.comp (euclideanSpaceEquiv n).continuous.continuousOn
        fun _ hy => hy)
  have hmem : MemLp (ballCoordinates g) 2 (volume.restrict (euclideanSpaceEquiv n ⁻¹' Ω)) :=
    MemLp.of_bound (hc.aestronglyMeasurable hVo.measurableSet) M
      ((ae_restrict_iff' hVo.measurableSet).2 (Filter.Eventually.of_forall hM))
  exact ⟨hmem, g, ⟨hg, hD⟩, MemLp.coeFn_toLp _⟩

end CliffordAnalysis
