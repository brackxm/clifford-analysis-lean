/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.LocalL1Convergence
public import CliffordAnalysis.Spherical.HilbertSum
public import CliffordAnalysis.Harmonic.MonogenicSpace

/-!
# The Bergman space of the unit ball

[BDS82, 29.7.1, p. 231]: `ML²(B(0,1))`, the monogenic functions in the open unit ball that are square
integrable there, as a subspace of `L²(B(0,1); Cl_{0,n})`. The source takes it as a Hilbert module;
what makes it one is that it is **closed**: an `L²` limit of monogenic functions is, almost
everywhere, monogenic. The square mean on the ball controls the square mean on every compact subset,
and locally `L²`-convergent monogenic functions converge locally uniformly to a monogenic function
[DSS92, II.0.2.2, Theorem 4] (`exists_smoothDirac_tendstoLocallyUniformlyOn_of_sq`).

## Main results

* `CliffordUnitBallL2` — `L²(B(0,1); Cl_{0,n})`, the coordinates taken with the Euclidean norm.
* `CliffordL2On`, `monogenicL2Submodule` — `L²(V; Cl_{0,n})` and its classes of functions
  monogenic in an open `Ω`, a subspace.
* `bergmanSpace` — the classes of monogenic functions in the ball.
* `exists_ae_eq_ballCoordinates_of_tendsto` — **`L²` limits of monogenic functions are monogenic**, on
  any open set (`CliffordL2On`), exhausted by compact sets (`exists_iUnion_isCompact_eq_of_isOpen`).
* `isClosed_bergmanSpace` — **it is closed**, `n ≥ 2`; so it is a Hilbert space
  (`completeSpace_bergmanSpace`).
* `memLp_ballCoordinates_of_tendsto`, `toLp_ballCoordinates_mem_bergmanSpace_of_tendsto` — a pointwise
  limit with a norm-bounded subsequence is square integrable, and in the Bergman space when
  monogenic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **`L²(B(0,1); Cl_{0,n})`**: square-integrable functions on the open unit ball with values in the
monomial coordinates of `Cl_{0,n}`, taken with the Euclidean norm, so that the inner product is
`∫ [f̄ g]₀ dx`. -/
abbrev CliffordUnitBallL2 (n : ℕ) :=
  Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- The open unit ball, as a set of points of `EuclideanPoint n`. -/
def unitBallPoint (n : ℕ) : Set (EuclideanPoint n) := {y | euclideanNorm y < 1}

theorem isOpen_unitBallPoint : IsOpen (unitBallPoint n) :=
  isOpen_lt continuous_euclideanNorm continuous_const

theorem preimage_unitBallPoint : euclideanSpaceEquiv n ⁻¹' unitBallPoint n = ball (0 : 𝔼) 1 := by
  ext y
  simp [unitBallPoint, euclideanNorm_euclideanSpaceEquiv]

/-- The coordinates of `g` on `ℝⁿ`, in the Euclidean model. -/
def ballCoordinates (g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    𝔼 → EuclideanSpace ℝ (Finset (Fin n)) :=
  fun y => cliffordCoordinatesEuclideanEquiv n (cliffordCoordinatesL2 g y)

/-- **`L²(Ω; Cl_{0,n})`**, for `Ω` given in `ℝⁿ`: square-integrable functions with values in the monomial
coordinates of `Cl_{0,n}`, taken with the Euclidean norm. -/
abbrev CliffordL2On (n : ℕ) (V : Set (EuclideanSpace ℝ (Fin n))) :=
  Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (volume.restrict V)

/-- **Monogenic classes in `L²`**: the classes in `L²(V; Cl_{0,n})` equal almost everywhere on
`V` to a `C²` function with `D g = 0` in the open set `Ω`; the Bergman spaces `bergmanSpace` and
`bergmanSpaceOn` are the cases `V = B(0, 1)` and `V = Ω`. -/
def monogenicL2Submodule (Ω : Set (EuclideanPoint n)) (hΩ : IsOpen Ω) (V : Set 𝔼) :
    Submodule ℝ (CliffordL2On n V) where
  carrier := {f | ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
    (CliffordContDiffOn 2 g Ω ∧ Set.EqOn (smoothDirac g) 0 Ω) ∧
      (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict V]
        ballCoordinates g}
  zero_mem' := by
    refine ⟨0, ⟨?_, ?_⟩, ?_⟩
    · have : cliffordCoordinates (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = fun _ => 0 := by
        funext x; simp [cliffordCoordinates]
      rw [CliffordContDiffOn, this]
      exact contDiffOn_const
    · rw [smoothDirac_zero]
      exact fun _ _ => rfl
    · filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Finset (Fin n))) 2 (volume.restrict V)]
        with y hy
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

/-- **The Bergman space of the unit ball** [BDS82, 29.7.1, p. 231]: the classes in
`L²(B(0,1); Cl_{0,n})` equal almost everywhere to a `C²` function with `D g = 0` in the ball. -/
def bergmanSpace (n : ℕ) : Submodule ℝ (CliffordUnitBallL2 n) :=
  monogenicL2Submodule (unitBallPoint n) isOpen_unitBallPoint _

/-- An open subset of `ℝⁿ` is a countable union of compact subsets: `|y| ≤ m` minus the `1/(m + 1)`-thickening
of the complement. -/
theorem exists_iUnion_isCompact_eq_of_isOpen {V : Set 𝔼} (hV : IsOpen V) :
    ∃ K : ℕ → Set 𝔼, (∀ m, IsCompact (K m)) ∧ (∀ m, K m ⊆ V) ∧ ⋃ m, K m = V := by
  refine ⟨fun m => closedBall (0 : 𝔼) m ∩ (thickening (1 / ((m : ℝ) + 1)) Vᶜ)ᶜ, fun m => ?_, fun m y hy => ?_, ?_⟩
  · exact (isCompact_closedBall _ _).inter_right isOpen_thickening.isClosed_compl
  · by_contra h
    exact hy.2 (self_subset_thickening (by positivity) _ h)
  · ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_closedBall_zero_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨m, -, hm⟩
      by_contra h
      exact hm (self_subset_thickening (by positivity) _ h)
    · intro hy
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV y hy
      obtain ⟨m₁, hm₁⟩ := exists_nat_one_div_lt hε
      obtain ⟨m₂, hm₂⟩ := exists_nat_ge ‖y‖
      refine ⟨max m₁ m₂, ?_, fun h => ?_⟩
      · exact hm₂.trans (by exact_mod_cast le_max_right m₁ m₂)
      · obtain ⟨z, hz, hyz⟩ := Metric.mem_thickening_iff.1 h
        have h1 : 1 / ((max m₁ m₂ : ℕ) + 1 : ℝ) ≤ 1 / ((m₁ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1)
        exact hz (hball (show dist z y < ε by rw [dist_comm]; linarith))

/-- **`L²` limits of monogenic functions are monogenic** [BDS82, 24.9, p. 188], `n ≥ 2`: if classes `fₖ` in
`L²(V; Cl_{0,n})`, `V` the open set `Ω` read in `EuclideanSpace`, are represented by monogenic `gₖ` and converge
to `f₀`, then on every compact subset of `V` the coordinates of `gₖ` converge in the square mean to those of `f₀`,
so the `gₖ` converge locally uniformly to a monogenic `g₀` equal to `f₀` almost everywhere on each compact set
(`exists_smoothDirac_tendstoLocallyUniformlyOn_of_sq`), hence on `V`, a countable union of compact sets. -/
theorem exists_ae_eq_ballCoordinates_of_tendsto (hn : 2 ≤ n) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {V : Set 𝔼} (hV : euclideanSpaceEquiv n ⁻¹' Ω = V)
    {f : ℕ → CliffordL2On n V} {f₀ : CliffordL2On n V}
    {g : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ k, CliffordContDiffOn 2 (g k) Ω ∧ Set.EqOn (smoothDirac (g k)) 0 Ω)
    (hfg : ∀ k, (f k : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict V] ballCoordinates (g k))
    (hlim : Tendsto f atTop (𝓝 f₀)) :
    ∃ g₀ : EuclideanPoint n → EuclideanCliffordAlgebra n,
      (CliffordContDiffOn 2 g₀ Ω ∧ Set.EqOn (smoothDirac g₀) 0 Ω) ∧
        (f₀ : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict V] ballCoordinates g₀ := by
  set μ := volume.restrict V
  set E := cliffordCoordinatesEuclideanEquiv n
  set φ : 𝔼 → EuclideanCliffordCoordinates n := fun y => E.symm (f₀ y)
  set h : ℕ → CliffordL2On n V := fun k => f k - f₀
  -- the differences, coordinatewise
  have hdiff : ∀ k, ∀ᵐ y ∂μ, ∀ s, cliffordCoordinatesL2 (g k) y s - φ y s = h k y s := fun k => by
    filter_upwards [Lp.coeFn_sub (f k) f₀, hfg k] with y hy hy' s
    simp only [h, hy, Pi.sub_apply, hy', ballCoordinates, φ, E]
    simp [cliffordCoordinatesEuclideanEquiv]
  have hmeas : ∀ k s, AEStronglyMeasurable (fun y => h k y s) μ := fun k s =>
    (PiLp.continuous_apply 2 _ s).comp_aestronglyMeasurable (Lp.aestronglyMeasurable (h k))
  have hsqint : ∀ k, Integrable (fun y => ‖h k y‖ ^ 2) μ := fun k =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  have hnorm : ∀ k, ‖h k‖ ^ 2 = ∫ y, ‖h k y‖ ^ 2 ∂μ := fun k => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rfl
  have hcomp : ∀ k s y, (h k y s) ^ 2 ≤ ‖h k y‖ ^ 2 := fun k s y => by
    calc (h k y s) ^ 2 = ‖h k y s‖ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ ‖h k y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ s) 2
  have hsq : ∀ k s, Integrable (fun y => (h k y s) ^ 2) μ := fun k s =>
    (hsqint k).mono' ((hmeas k s).pow 2) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hcomp k s y)
  have hto : Tendsto (fun k => ‖h k‖ ^ 2) atTop (𝓝 0) := by
    have h0 := (tendsto_iff_norm_sub_tendsto_zero.1 hlim).pow 2
    simpa [h] using h0
  -- on compact subsets of `V`
  have hKμ : ∀ K : Set 𝔼, IsCompact K → K ⊆ V → volume.restrict K = μ.restrict K :=
    fun K _ hK => (Measure.restrict_restrict_of_subset hK).symm
  have hdiffK : ∀ k K, IsCompact K → K ⊆ V → ∀ᵐ y ∂(volume.restrict K),
      ∀ s, cliffordCoordinatesL2 (g k) y s - φ y s = h k y s := fun k K hK hKb => by
    rw [hKμ K hK hKb]
    exact ae_restrict_of_ae (hdiff k)
  obtain ⟨g₀, hg₀, -, hae⟩ := exists_smoothDirac_tendstoLocallyUniformlyOn_of_sq (φ := φ) hn hΩ hg
    (fun k s K hK hKΩ => by
      rw [hV] at hKΩ
      refine AEStronglyMeasurable.congr ?_ ((hdiffK k K hK hKΩ).mono fun y hy => (hy s).symm)
      rw [hKμ K hK hKΩ]
      exact (hmeas k s).restrict)
    (fun k s K hK hKΩ => by
      rw [hV] at hKΩ
      have hI : IntegrableOn (fun y => (h k y s) ^ 2) K := by
        rw [IntegrableOn, hKμ K hK hKΩ]
        exact (hsq k s).restrict
      exact hI.congr_fun_ae ((hdiffK k K hK hKΩ).mono fun y hy => by simp only [hy s]))
    (fun s K hK hKΩ => by
      rw [hV] at hKΩ
      have heq : ∀ k, ∫ y in K, (cliffordCoordinatesL2 (g k) y s - φ y s) ^ 2 =
          ∫ y in K, (h k y s) ^ 2 := fun k =>
        integral_congr_ae ((hdiffK k K hK hKΩ).mono fun y hy => by simp only [hy s])
      simp only [heq]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hto
        (fun k => integral_nonneg fun y => sq_nonneg _) fun k => ?_
      calc ∫ y in K, (h k y s) ^ 2 = ∫ y in K, (h k y s) ^ 2 ∂μ := by rw [hKμ K hK hKΩ]
        _ ≤ ∫ y, (h k y s) ^ 2 ∂μ :=
          setIntegral_le_integral (hsq k s) (Eventually.of_forall fun y => sq_nonneg _)
        _ ≤ ∫ y, ‖h k y‖ ^ 2 ∂μ := integral_mono (hsq k s) (hsqint k) fun y => hcomp k s y
        _ = ‖h k‖ ^ 2 := (hnorm k).symm)
  -- the limit, almost everywhere on `V`
  refine ⟨g₀, hg₀, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n)), F = f₀ := ⟨_, rfl⟩
  have hφF : φ = fun y => E.symm (F y) := by rw [hF]
  change ∀ᵐ y ∂volume.restrict V, f₀ y = ballCoordinates g₀ y
  obtain ⟨K, hKc, hKV, hKU⟩ := exists_iUnion_isCompact_eq_of_isOpen
    (hV ▸ hΩ.preimage (euclideanSpaceEquiv n).continuous)
  rw [← hF, ← hKU, ae_restrict_iUnion_iff]
  intro m
  have hs := fun s => hae s _ (hKc m) (hV ▸ hKV m)
  filter_upwards [ae_all_iff.2 hs] with y hy
  have hc : cliffordCoordinatesL2 g₀ y = φ y := funext hy
  simp only [ballCoordinates, hc, hφF, E, ContinuousLinearEquiv.apply_symm_apply]

/-- **The Bergman space is closed** in `L²(B(0,1); Cl_{0,n})`, `n ≥ 2`: if classes of monogenic
functions `gₖ` converge in `L²` to `f₀`, then on every compact subset of the ball the coordinates of
`gₖ` converge in the square mean to those of `f₀`, so the `gₖ` converge locally uniformly to a
monogenic `g₀` equal to `f₀` almost everywhere on each compact set, hence on the ball
(`exists_ae_eq_ballCoordinates_of_tendsto`). -/
theorem isClosed_bergmanSpace (hn : 2 ≤ n) : IsClosed (bergmanSpace n : Set (CliffordUnitBallL2 n)) := by
  refine isSeqClosed_iff_isClosed.1 fun f f₀ hf hlim => ?_
  choose g hg hfg using hf
  exact exists_ae_eq_ballCoordinates_of_tendsto hn isOpen_unitBallPoint preimage_unitBallPoint hg hfg hlim

/-- **The Bergman space is a Hilbert space**, `n ≥ 2`: a closed subspace of `L²`. -/
theorem completeSpace_bergmanSpace (hn : 2 ≤ n) : CompleteSpace (bergmanSpace n) :=
  (isClosed_bergmanSpace hn).completeSpace_coe

/-- **A bounded pointwise limit is square integrable** [BDS82, 24.9, p. 188]: if the coordinates of
`Gⱼ`, representing `Fⱼ ∈ L²(B(0,1))`, converge pointwise in the ball to those of `g`, and the norms
`‖Fⱼ‖` are bounded by `C` along a subsequence, then those of `g` are square integrable. The source
passes to a weakly convergent subsequence; here Fatou's lemma
(`Lp.eLpNorm_lim_le_liminf_eLpNorm`) along that subsequence. -/
theorem memLp_ballCoordinates_of_tendsto {F : ℕ → CliffordUnitBallL2 n}
    {G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hFG : ∀ j, (F j : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates (G j))
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hlim : ∀ y ∈ ball (0 : 𝔼) 1, Tendsto (fun j => ballCoordinates (G j) y) atTop
      (𝓝 (ballCoordinates g y)))
    {C : ℝ} (hC : ∃ᶠ j in atTop, ‖F j‖ ≤ C) :
    MemLp (ballCoordinates g) 2 (volume.restrict (ball (0 : 𝔼) 1)) := by
  set μ := volume.restrict (ball (0 : 𝔼) 1)
  obtain ⟨φ, hφ, hφC⟩ := extraction_of_frequently_atTop hC
  have hae : ∀ᵐ y ∂μ, Tendsto (fun k => (F (φ k) : 𝔼 → _) y) atTop (𝓝 (ballCoordinates g y)) := by
    have hall : ∀ᵐ y ∂μ, ∀ k, (F (φ k) : 𝔼 → _) y = ballCoordinates (G (φ k)) y :=
      ae_all_iff.2 fun k => hFG (φ k)
    filter_upwards [hall, ae_restrict_mem measurableSet_ball] with y hy hyB
    simp only [hy]
    exact (hlim y hyB).comp hφ.tendsto_atTop
  have hmeas : AEStronglyMeasurable (ballCoordinates g) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => Lp.aestronglyMeasurable (F (φ k))) hae
  have hle := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 2) (fun k => Lp.aestronglyMeasurable (F (φ k)))
    _ hmeas hae
  have hk : ∀ k, eLpNorm (F (φ k) : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) 2 μ ≤ ENNReal.ofReal C :=
    fun k => by
      rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top (F (φ k))).ne, ← Lp.norm_def]
      exact ENNReal.ofReal_le_ofReal (hφC k)
  exact memLp_iff.2 (hle.trans_lt ((liminf_le_of_frequently_le' (Frequently.of_forall hk)).trans_lt
    ENNReal.ofReal_lt_top))

/-- **A bounded pointwise limit of monogenic functions is in the Bergman space** [BDS82, 24.9, p. 188]:
if moreover `g` is monogenic in the ball, as the locally uniform limit of monogenic `Gⱼ` is, its
class is in `ML²`. -/
theorem toLp_ballCoordinates_mem_bergmanSpace_of_tendsto {F : ℕ → CliffordUnitBallL2 n}
    {G : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hFG : ∀ j, (F j : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates (G j))
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordContDiffOn 2 g (unitBallPoint n)) (hD : Set.EqOn (smoothDirac g) 0 (unitBallPoint n))
    (hlim : ∀ y ∈ ball (0 : 𝔼) 1, Tendsto (fun j => ballCoordinates (G j) y) atTop
      (𝓝 (ballCoordinates g y)))
    {C : ℝ} (hC : ∃ᶠ j in atTop, ‖F j‖ ≤ C) :
    (memLp_ballCoordinates_of_tendsto hFG hlim hC).toLp _ ∈ bergmanSpace n :=
  ⟨g, ⟨hg, hD⟩, MemLp.coeFn_toLp _⟩

end CliffordAnalysis
