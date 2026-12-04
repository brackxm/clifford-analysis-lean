/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Bergman.Space
public import CliffordAnalysis.Bergman.Taylor

/-!
# The monogenic polynomials are dense in the Bergman space

[BDS82, 29.7.2, p. 232] in the Hilbert space `ML²(B(0,1))`: the class of every element is the limit
of the classes of its Taylor partial sums (`tendsto_setIntegral_euclideanBall_sub_taylor`), so the
classes of the inner spherical monogenics `M_k` span a dense subspace (`bergmanPolynomials`,
`topologicalClosure_bergmanPolynomials`).

## Main results

* `norm_sq_eq_setIntegral_of_ae_eq` — `‖F‖² = ∫_{B(0,1)} [ḡ g]₀` for a class `F` represented by `g`.
* `ballPolynomialL2` — the class of a polynomial in `L²(B(0,1); Cl_{0,n})`.
* `tendsto_ballPolynomialL2_taylor`, `exists_tendsto_ballPolynomialL2_of_mem_bergmanSpace` — **the
  Taylor partial sums converge in `ML²(B(0,1))`**, `n ≥ 2`.
* `topologicalClosure_bergmanPolynomials` — **the span of the classes of the `M_k` is dense**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The open unit ball of `EuclideanPoint n` is the image of that of `ℝⁿ`. -/
theorem preimage_euclideanBall_zero_one :
    euclideanSpaceEquiv n ⁻¹' euclideanBall (0 : EuclideanPoint n) 1 = ball (0 : 𝔼) 1 := by
  ext y
  simp [euclideanBall, euclideanNorm_euclideanSpaceEquiv]

/-- The squared Euclidean norm of the coordinates of `a` is `[ā a]₀`. -/
theorem norm_sq_cliffordCoordinatesEuclideanEquiv (a : EuclideanCliffordAlgebra n) :
    ‖cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n a)‖ ^ 2 =
      cliffordScalarCoord n (cliffordConj a * a) := by
  rw [← real_inner_self_eq_norm_sq, inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv]

/-- The pointwise square norm of the ball coordinates. -/
theorem norm_sq_ballCoordinates (g : EuclideanPoint n → EuclideanCliffordAlgebra n) (y : 𝔼) :
    ‖ballCoordinates g y‖ ^ 2 =
      cliffordScalarCoord n (cliffordConj (g (euclideanSpaceEquiv n y)) * g (euclideanSpaceEquiv n y)) := by
  rw [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply,
    norm_sq_cliffordCoordinatesEuclideanEquiv]

/-- **The norm of a class through a representative**: if `F` agrees almost everywhere on the ball
with the coordinates of `g`, then `‖F‖² = ∫_{B(0,1)} [ḡ g]₀ dx`, and `[ḡ g]₀` is integrable on the
ball. -/
theorem norm_sq_eq_setIntegral_of_ae_eq (F : CliffordUnitBallL2 n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates g) :
    ‖F‖ ^ 2 = ∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (g x) * g x) ∧
      IntegrableOn (fun x => cliffordScalarCoord n (cliffordConj (g x) * g x))
        (euclideanBall 0 1) := by
  set e := euclideanSpaceEquiv n
  have hmp := measurePreserving_euclideanSpaceEquiv (n := n)
  have hme := e.toHomeomorph.measurableEmbedding
  have hsq : ∀ᵐ y ∂(volume.restrict (ball (0 : 𝔼) 1)), ‖F y‖ ^ 2 =
      cliffordScalarCoord n (cliffordConj (g (e y)) * g (e y)) := by
    filter_upwards [hF] with y hy
    rw [hy, norm_sq_ballCoordinates]
  have hint : Integrable (fun y => ‖F y‖ ^ 2) (volume.restrict (ball (0 : 𝔼) 1)) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  constructor
  · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rw [integral_congr_ae hsq, ← preimage_euclideanBall_zero_one,
      ← hmp.setIntegral_preimage_emb hme]
  · have h := hint.congr hsq
    rw [← preimage_euclideanBall_zero_one] at h
    exact (hmp.integrableOn_comp_preimage hme).1 h

/-- The ball coordinates of a polynomial are continuous. -/
theorem continuous_ballCoordinates_realize (P : CliffordPolynomial n) :
    Continuous (ballCoordinates (cliffordPolynomialRealize n P)) :=
  (cliffordCoordinatesEuclideanEquiv n).continuous.comp
    ((cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth P)).continuous.comp
      (euclideanSpaceEquiv n).continuous)

/-- A polynomial is square integrable on the ball. -/
theorem memLp_ballCoordinates_realize (P : CliffordPolynomial n) :
    MemLp (ballCoordinates (cliffordPolynomialRealize n P)) 2
      (volume.restrict (ball (0 : 𝔼) 1)) := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : 𝔼) 1)) :=
    isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hc := continuous_ballCoordinates_realize P
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : 𝔼) 1).exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  exact (ae_restrict_iff' measurableSet_ball).2
    (Eventually.of_forall fun y hy => hC y (ball_subset_closedBall hy))

/-- **The class of a polynomial in `L²(B(0,1); Cl_{0,n})`**, a linear map. -/
def ballPolynomialL2 (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordUnitBallL2 n where
  toFun P := (memLp_ballCoordinates_realize P).toLp _
  map_add' P Q := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_ballCoordinates_realize (P + Q)),
      MemLp.coeFn_toLp (memLp_ballCoordinates_realize P),
      MemLp.coeFn_toLp (memLp_ballCoordinates_realize Q),
      Lp.coeFn_add ((memLp_ballCoordinates_realize P).toLp _)
        ((memLp_ballCoordinates_realize Q).toLp _)] with y h₁ h₂ h₃ h₄
    rw [h₁, h₄, Pi.add_apply, h₂, h₃]
    simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply]
  map_smul' c P := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_ballCoordinates_realize (c • P)),
      MemLp.coeFn_toLp (memLp_ballCoordinates_realize P),
      Lp.coeFn_smul c ((memLp_ballCoordinates_realize P).toLp _)] with y h₁ h₂ h₃
    rw [h₁, RingHom.id_apply, h₃, Pi.smul_apply, h₂]
    simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply]

theorem ballPolynomialL2_ae_eq (P : CliffordPolynomial n) :
    (ballPolynomialL2 n P : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict
      (ball (0 : 𝔼) 1)] ballCoordinates (cliffordPolynomialRealize n P) :=
  MemLp.coeFn_toLp (memLp_ballCoordinates_realize P)

/-- The class of a monogenic polynomial lies in the Bergman space. -/
theorem ballPolynomialL2_mem_bergmanSpace {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) : ballPolynomialL2 n P ∈ bergmanSpace n :=
  ⟨_, ⟨(cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth P)).contDiffOn.of_le (by simp),
    fun x _ => by
      rw [smoothDirac_cliffordPolynomialRealize, ((mem_homogeneousMonogenicSubmodule _).1 hP).2,
        map_zero]⟩, ballPolynomialL2_ae_eq P⟩

/-- **The Taylor partial sums converge in the Bergman space** [BDS82, 29.7.2, p. 232], `n ≥ 2`: for
`f ∈ ML²(B(0,1))` represented by `g`, monogenic in the ball, and `Qₖ ∈ M_k` realizing the Taylor terms
of `g` at `0`, the classes of `∑_{k<N} Qₖ/k!` converge to `f`
(`tendsto_setIntegral_euclideanBall_sub_taylor`). -/
theorem tendsto_ballPolynomialL2_taylor (hn : 2 ≤ n) {f : CliffordUnitBallL2 n}
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordContDiffOn 2 g (unitBallPoint n)) (hD : Set.EqOn (smoothDirac g) 0 (unitBallPoint n))
    (hfg : (f : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates g)
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k) :
    Tendsto (fun N => ballPolynomialL2 n (∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k))
      atTop (𝓝 f) := by
  have hB : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' unitBallPoint n := by
    rw [preimage_unitBallPoint]
  have hint := (norm_sq_eq_setIntegral_of_ae_eq f hfg).2
  have hT := tendsto_setIntegral_euclideanBall_sub_taylor hn isOpen_unitBallPoint hg hD hB hQ hQT hint
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ N : ℕ, ‖ballPolynomialL2 n (∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k) - f‖ ^ 2 =
      ∫ x in euclideanBall 0 1, cliffordScalarCoord n
        (cliffordConj (g x - cliffordPolynomialRealize n
          (∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k) x) *
          (g x - cliffordPolynomialRealize n
            (∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k) x)) := fun N => by
    set S := ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k
    have hrep : ((ballPolynomialL2 n S - f : CliffordUnitBallL2 n) :
        𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
        ballCoordinates fun x => cliffordPolynomialRealize n S x - g x := by
      filter_upwards [Lp.coeFn_sub (ballPolynomialL2 n S) f, ballPolynomialL2_ae_eq S, hfg]
        with y h₁ h₂ h₃
      rw [h₁, Pi.sub_apply, h₂, h₃]
      simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply]
    rw [(norm_sq_eq_setIntegral_of_ae_eq _ hrep).1]
    refine setIntegral_congr_fun (measurableSet_euclideanBall _ _) fun x _ => ?_
    rw [← neg_sub, map_neg, neg_mul_neg]
  have h := hT.sqrt
  simp only [← hsq, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h
  exact h

/-- **Every element of the Bergman space is the limit of the classes of its Taylor partial sums**,
`n ≥ 2` (`tendsto_ballPolynomialL2_taylor`). -/
theorem exists_tendsto_ballPolynomialL2_of_mem_bergmanSpace (hn : 2 ≤ n) {f : CliffordUnitBallL2 n}
    (hf : f ∈ bergmanSpace n) :
    ∃ Q : ℕ → CliffordPolynomial n, (∀ k, Q k ∈ homogeneousMonogenicSubmodule n k) ∧
      Tendsto (fun N => ballPolynomialL2 n (∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ • Q k))
        atTop (𝓝 f) := by
  obtain ⟨g, ⟨hg, hD⟩, hfg⟩ := hf
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ unitBallPoint n := by
    rw [← Set.mem_preimage, preimage_unitBallPoint]
    exact mem_ball_self one_pos
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn isOpen_unitBallPoint hg hD h0 k
  exact ⟨Q, hQ, tendsto_ballPolynomialL2_taylor hn hg hD hfg hQ hQT⟩

/-- **The polynomial part of the Bergman space**: the span of the classes of the inner spherical
monogenics `M_k`, `k ∈ ℕ`. -/
def bergmanPolynomials (n : ℕ) : Submodule ℝ (CliffordUnitBallL2 n) :=
  ⨆ k, (homogeneousMonogenicSubmodule n k).map (ballPolynomialL2 n)

theorem bergmanPolynomials_le_bergmanSpace : bergmanPolynomials n ≤ bergmanSpace n :=
  iSup_le fun _ => Submodule.map_le_iff_le_comap.2 fun _ hP => ballPolynomialL2_mem_bergmanSpace hP

/-- **The monogenic polynomials are dense in the Bergman space** [BDS82, 29.7.2, p. 232], `n ≥ 2`:
the closure of the span of the classes of the `M_k` is `ML²(B(0,1))`. -/
theorem topologicalClosure_bergmanPolynomials (hn : 2 ≤ n) :
    (bergmanPolynomials n).topologicalClosure = bergmanSpace n := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ bergmanPolynomials_le_bergmanSpace
    (isClosed_bergmanSpace hn)) fun f hf => ?_
  obtain ⟨Q, hQ, hlim⟩ := exists_tendsto_ballPolynomialL2_of_mem_bergmanSpace hn hf
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun N => ?_)
  rw [map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  exact (le_iSup (fun k => (homogeneousMonogenicSubmodule n k).map (ballPolynomialL2 n)) k)
    ⟨_, Submodule.smul_mem _ _ (hQ k), rfl⟩

end CliffordAnalysis
