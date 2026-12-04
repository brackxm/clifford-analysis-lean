/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Bergman.Reproducing
public import CliffordAnalysis.CKSmooth.Identification

/-!
# The Bergman projection

The orthogonal projection of `L²(B(0,1); Cl_{0,n})` onto the Bergman space is the integral operator
with the Bergman kernel: `(P f)(t) = ∫_{B(0,1)} 𝔅_t(x) f(x) dx` for every `f ∈ L²`. The kernel is
`𝔅_t = K_t‾` with `K_t = ∑ₖ (2k + n) sᵏ Mₖ` monogenic and bounded in the ball, so for each Clifford
monomial `e_T` the `T`-th coordinate of `∫ 𝔅_t h` is the real inner product `⟨K_t e_T, h⟩` in `L²`, which
vanishes for `h ⊥ ML²(B(0,1))`; on `P f` the kernel reproduces
(`cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_mem_bergmanSpace`). This is the classical
Bergman projection formula; [BDS82, §24, §29.7] state the reproducing property only.

## Main results

* `bergmanKernelMonogenic` — `K_t = ∑ₖ (2k + n) sᵏ Mₖ`, monogenic in the ball
  (`bergmanKernelMonogenic_monogenic`), with `𝔅_t = K_t‾` (`bergmanKernel_eq_cliffordConj`).
* `euclideanCliffordCoordinateEquiv_cliffordConj_mul_apply` — a coordinate of `K̄ h` is `⟨K e_T, h⟩`.
* `exists_mem_bergmanSpace_setIntegral_bergmanKernel_apply` — the coordinates of `∫ 𝔅_t h` are inner
  products `⟨Φ_T, h⟩`, `Φ_T = [K_t e_T]` in the Bergman space.
* `setIntegral_bergmanKernel_eq_zero_of_mem_orthogonal` — `∫ 𝔅_t h = 0` for `h ⊥ ML²(B(0,1))`.
* `cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_orthogonal` — **the Bergman projection
  formula** `(P F)(t) = ∫ 𝔅_t F`, `n ≥ 3`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `K_t = ∑ₖ (2k + n) sᵏ Mₖ`, whose conjugate is the Bergman kernel `bergmanKernel n M s`. -/
def bergmanKernelMonogenic (n : ℕ) (M : ℕ → CliffordPolynomial n) (s : ℝ) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm (∑' k : ℕ, ((2 * k + n : ℝ) * s ^ k) •
    euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (M k) x))

/-- The terms of `K_t` are bounded on the closed ball by a summable sequence, `n ≥ 3`. -/
theorem exists_bound_bergmanKernelMonogenic_terms (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ (k : ℕ) (x : EuclideanPoint n), ‖(euclideanSpaceEquiv n).symm x‖ ≤ 1 →
      ‖((2 * k + n : ℝ) * s ^ k) • euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (M k) x)‖ ≤ u k := by
  obtain ⟨Bk, hB0, hcB, hBk⟩ := exists_bergmanKernel_bound hn ω₀ hs0 hs
  refine ⟨fun k => ‖cliffordConjCoord n‖ * ((2 * k + n : ℝ) * s ^ k * Bk k),
    hcB.mul_left _, fun k x hx => ?_⟩
  have h := norm_cliffordConj_realize_le hn ω₀ hM hMK hBk k _ hx
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  have hc : euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n (M k) x) =
      cliffordConjCoord n (euclideanCliffordCoordinateEquiv n
        (cliffordConj (cliffordPolynomialRealize n (M k) x))) := by
    rw [cliffordConjCoord_apply, cliffordConj_cliffordConj]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hc]
  calc (2 * k + n : ℝ) * s ^ k * ‖cliffordConjCoord n _‖
      ≤ (2 * k + n : ℝ) * s ^ k * (‖cliffordConjCoord n‖ * Bk k) :=
        mul_le_mul_of_nonneg_left (((cliffordConjCoord n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left h (norm_nonneg _))) (by positivity)
    _ = _ := by ring

/-- **The Bergman kernel is the conjugate of `K_t`** on the closed ball. -/
theorem bergmanKernel_eq_cliffordConj (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) (x : EuclideanPoint n) (hx : ‖(euclideanSpaceEquiv n).symm x‖ ≤ 1) :
    bergmanKernel n M s x = cliffordConj (bergmanKernelMonogenic n M s x) := by
  obtain ⟨u, hu, hbd⟩ := exists_bound_bergmanKernelMonogenic_terms hn ω₀ hM hMK hs0 hs
  have hS := Summable.of_norm_bounded hu fun k => hbd k x hx
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [← cliffordConjCoord_apply, bergmanKernelMonogenic, bergmanKernel,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, (cliffordConjCoord n).map_tsum hS]
  refine tsum_congr fun k => ?_
  rw [map_smul, cliffordConjCoord_apply]

/-- **`K_t` is monogenic in the ball**, `n ≥ 3`: a uniform limit of monogenic polynomials on the closed
ball (`smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`). -/
theorem bergmanKernelMonogenic_monogenic (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) :
    CliffordContDiffOn 2 (bergmanKernelMonogenic n M s) (unitBallPoint n) ∧
      Set.EqOn (smoothDirac (bergmanKernelMonogenic n M s)) 0 (unitBallPoint n) := by
  obtain ⟨u, hu, hbd⟩ := exists_bound_bergmanKernelMonogenic_terms hn ω₀ hM hMK hs0 hs
  set c : ℕ → ℝ := fun k => (2 * k + n : ℝ) * s ^ k
  have hF : ∀ k, CliffordContDiffOn 2 (fun x => cliffordPolynomialRealize n (c k • M k) x)
      (unitBallPoint n) ∧
      Set.EqOn (smoothDirac fun x => cliffordPolynomialRealize n (c k • M k) x) 0 (unitBallPoint n) :=
    fun k => ⟨(cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth _)).contDiffOn.of_le (by simp),
      fun x _ => by
        rw [smoothDirac_cliffordPolynomialRealize, ← polynomialDiracLinearMap_apply, map_smul,
          polynomialDiracLinearMap_apply, ((mem_homogeneousMonogenicSubmodule _).1 (hM k)).2,
          smul_zero, map_zero]⟩
  refine smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum (n := n) (by omega)
    isOpen_unitBallPoint hF ?_ |>.1
  rw [preimage_unitBallPoint]
  have hU := tendstoUniformlyOn_tsum_nat hu (s := {y : 𝔼 | ‖y‖ ≤ 1})
    (f := fun k (y : 𝔼) => c k • euclideanCliffordCoordinateEquiv n
      (cliffordPolynomialRealize n (M k) (euclideanSpaceEquiv n y)))
    fun k y hy => hbd k _ (by simpa using hy)
  refine ((hU.tendstoLocallyUniformlyOn).mono fun y hy => le_of_lt (mem_ball_zero_iff.1 hy)).congr
    (fun N y _ => ?_) |>.congr_right fun y _ => ?_
  · simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
  · simp [cliffordCoordinatesL2, cliffordCoordinates_apply, bergmanKernelMonogenic, c]

/-- `K_t` is bounded on the closed ball, `n ≥ 3`. -/
theorem exists_bound_bergmanKernelMonogenic (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) :
    ∃ K, ∀ x : EuclideanPoint n, ‖(euclideanSpaceEquiv n).symm x‖ ≤ 1 →
      ‖euclideanCliffordCoordinateEquiv n (bergmanKernelMonogenic n M s x)‖ ≤ K := by
  obtain ⟨u, hu, hbd⟩ := exists_bound_bergmanKernelMonogenic_terms hn ω₀ hM hMK hs0 hs
  refine ⟨∑' k, u k, fun x hx => ?_⟩
  rw [bergmanKernelMonogenic, LinearEquiv.apply_symm_apply]
  exact tsum_of_norm_bounded hu.hasSum fun k => hbd k x hx

/-- **A coordinate of the kernel pairing is a real inner product**: the `T`-th coordinate of `K̄ h` is
`⟨K e_T, h⟩ = [(K e_T)‾ h]₀`, coordinates with the Euclidean norm. -/
theorem euclideanCliffordCoordinateEquiv_cliffordConj_mul_apply (K h : EuclideanCliffordAlgebra n)
    (T : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (cliffordConj K * h) T =
      inner ℝ (cliffordCoordinatesEuclideanEquiv n
          (euclideanCliffordCoordinateEquiv n (K * euclideanCliffordMonomial n T)))
        (cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n h)) := by
  rw [euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord,
    inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv, cliffordConj_mul,
    mul_assoc]

/-- The right multiples `K_t e_T` are monogenic in the ball and bounded there, `n ≥ 3`. -/
theorem bergmanKernelMonogenic_mul_monomial (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) (T : Finset (Fin n)) :
    CliffordContDiffOn 2 (fun x => bergmanKernelMonogenic n M s x * euclideanCliffordMonomial n T)
        (unitBallPoint n) ∧
      Set.EqOn (smoothDirac fun x => bergmanKernelMonogenic n M s x * euclideanCliffordMonomial n T) 0
        (unitBallPoint n) := by
  obtain ⟨hK, hD⟩ := bergmanKernelMonogenic_monogenic hn ω₀ hM hMK hs0 hs
  set b := euclideanCliffordMonomial n T
  have hcoord : cliffordCoordinates (fun x => bergmanKernelMonogenic n M s x * b) =
      cliffordCoordinateMap (LinearMap.mulRight ℝ b) ∘ cliffordCoordinates
        (bergmanKernelMonogenic n M s) := by
    funext y
    simp [cliffordCoordinates_apply, cliffordCoordinateMap_apply]
  refine ⟨?_, fun y hy => ?_⟩
  · unfold CliffordContDiffOn
    rw [hcoord]
    exact (cliffordCoordinateMap (LinearMap.mulRight ℝ b)).contDiff.comp_contDiffOn hK
  · have hd : DifferentiableAt ℝ (cliffordCoordinates (bergmanKernelMonogenic n M s)) y :=
      (hK.differentiableOn (by norm_num)).differentiableAt (isOpen_unitBallPoint.mem_nhds hy)
    rw [smoothDirac_mul_const_apply hd, hD hy, Pi.zero_apply, zero_mul]

/-- The kernel pairing with any `h ∈ L²(B(0,1))` is integrable on the ball, `n ≥ 3`: `𝔅_t` is bounded
there and `h ∈ L¹`. -/
theorem integrable_bergmanKernel_mul (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) (h : CliffordUnitBallL2 n) :
    Integrable (fun y => euclideanCliffordCoordinateEquiv n
      (bergmanKernel n M s (euclideanSpaceEquiv n y) *
        (euclideanCliffordCoordinateEquiv n).symm ((cliffordCoordinatesEuclideanEquiv n).symm (h y))))
      (volume.restrict (ball (0 : 𝔼) 1)) := by
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  set E₂ := cliffordCoordinatesEuclideanEquiv n
  set μ := volume.restrict (ball (0 : 𝔼) 1)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨Kb, hKb⟩ := exists_bound_bergmanKernelMonogenic hn ω₀ hM hMK hs0 hs
  have hK0 : 0 ≤ Kb := (norm_nonneg _).trans (hKb 0 (by simp))
  obtain ⟨hKc, -⟩ := bergmanKernelMonogenic_monogenic hn ω₀ hM hMK hs0 hs
  have hin : ∀ y ∈ ball (0 : 𝔼) 1, ‖e.symm (e y)‖ ≤ 1 := fun y hy => by
    simpa using le_of_lt (mem_ball_zero_iff.1 hy)
  have hsup : ∀ v : EuclideanSpace ℝ (Finset (Fin n)), ‖E₂.symm v‖ ≤ ‖v‖ := fun v =>
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun S => by
      simpa [E₂, cliffordCoordinatesEuclideanEquiv] using PiLp.norm_apply_le v S
  set Ψ : 𝔼 → EuclideanCliffordCoordinates n := fun y =>
    E (bergmanKernel n M s (e y) * E.symm (E₂.symm (h y)))
  have hΨ : ∀ y ∈ ball (0 : 𝔼) 1, Ψ y =
      E (cliffordConj (bergmanKernelMonogenic n M s (e y)) * E.symm (E₂.symm (h y))) := fun y hy => by
    simp only [Ψ, bergmanKernel_eq_cliffordConj hn ω₀ hM hMK hs0 hs _ (hin y hy)]
  have hKcont : ContinuousOn (fun y => E (bergmanKernelMonogenic n M s (e y))) (ball (0 : 𝔼) 1) := by
    have h1 := hKc.continuousOn.comp e.continuous.continuousOn (fun y hy => by
      rw [← Set.mem_preimage, preimage_unitBallPoint]; exact hy)
    exact h1.congr fun y _ => by simp [cliffordCoordinates_apply, E]
  change Integrable Ψ μ
  have hc1 : ContinuousOn (fun y => cliffordConjCoord n (E (bergmanKernelMonogenic n M s (e y))))
      (ball (0 : 𝔼) 1) :=
    (cliffordConjCoord n).continuous.comp_continuousOn hKcont
  have ha : AEStronglyMeasurable (fun y => cliffordConjCoord n
      (E (bergmanKernelMonogenic n M s (e y)))) μ :=
    hc1.aestronglyMeasurable measurableSet_ball
  have hb : AEStronglyMeasurable (fun y => E₂.symm (h y)) μ :=
    E₂.symm.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable h)
  have hmeas : AEStronglyMeasurable (fun y => cliffordMulCoord n
      (cliffordConjCoord n (E (bergmanKernelMonogenic n M s (e y)))) (E₂.symm (h y))) μ :=
    (cliffordMulCoord n).aestronglyMeasurable_comp₂ ha hb
  have hhi : Integrable (fun y => ‖h y‖) μ := ((Lp.memLp h).integrable one_le_two).norm
  refine (hhi.const_mul (‖cliffordMulCoord n‖ * (‖cliffordConjCoord n‖ * Kb))).mono'
    (hmeas.congr ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => by
      rw [hΨ y hy, ← cliffordMulCoord_apply, ← cliffordConjCoord_apply]
      simp [E, E₂])))
    ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => ?_))
  rw [hΨ y hy, ← cliffordMulCoord_apply, ← cliffordConjCoord_apply, LinearEquiv.apply_symm_apply]
  refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_left (((cliffordConjCoord n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hKb _ (hin y hy)) (norm_nonneg _)))
    (cliffordMulCoord n).opNorm_nonneg) (hsup _) (norm_nonneg _) ?_
  exact mul_nonneg (cliffordMulCoord n).opNorm_nonneg (mul_nonneg (norm_nonneg _) hK0)

/-- **The coordinates of the kernel pairing are inner products with the right multiples of `K_t`**,
`n ≥ 3`: for each Clifford monomial `e_T` the class `Φ_T` of `K_t e_T` lies in the Bergman space and
the `T`-th coordinate of `∫_{B(0,1)} 𝔅_t h` is `⟨Φ_T, h⟩` for every `h ∈ L²(B(0,1))`
(`euclideanCliffordCoordinateEquiv_cliffordConj_mul_apply`). -/
theorem exists_mem_bergmanSpace_setIntegral_bergmanKernel_apply (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) (T : Finset (Fin n)) :
    ∃ Φ ∈ bergmanSpace n,
      (Φ : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
        ballCoordinates (fun x => bergmanKernelMonogenic n M s x * euclideanCliffordMonomial n T) ∧
      ∀ h : CliffordUnitBallL2 n, (∫ y in ball (0 : 𝔼) 1, euclideanCliffordCoordinateEquiv n
        (bergmanKernel n M s (euclideanSpaceEquiv n y) *
          (euclideanCliffordCoordinateEquiv n).symm ((cliffordCoordinatesEuclideanEquiv n).symm (h y))))
        T = inner ℝ Φ h := by
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  set E₂ := cliffordCoordinatesEuclideanEquiv n
  set μ := volume.restrict (ball (0 : 𝔼) 1)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  obtain ⟨Kb, hKb⟩ := exists_bound_bergmanKernelMonogenic hn ω₀ hM hMK hs0 hs
  have hin : ∀ y ∈ ball (0 : 𝔼) 1, ‖e.symm (e y)‖ ≤ 1 := fun y hy => by
    simpa using le_of_lt (mem_ball_zero_iff.1 hy)
  -- the class of `K e_T`
  set G : EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun x => bergmanKernelMonogenic n M s x * euclideanCliffordMonomial n T
  obtain ⟨hGc, hGD⟩ := bergmanKernelMonogenic_mul_monomial hn ω₀ hM hMK hs0 hs T
  have hGcont : ContinuousOn (ballCoordinates G) (ball (0 : 𝔼) 1) := by
    have h1 := hGc.continuousOn.comp e.continuous.continuousOn (fun y hy => by
      rw [← Set.mem_preimage, preimage_unitBallPoint]; exact hy)
    exact (E₂.continuous.comp_continuousOn h1).congr fun y _ => by
      simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply, E₂]
      rfl
  have hGmem : MemLp (ballCoordinates G) 2 μ := by
    refine MemLp.of_bound (hGcont.aestronglyMeasurable measurableSet_ball)
      (‖(E₂ : EuclideanCliffordCoordinates n →L[ℝ] EuclideanSpace ℝ (Finset (Fin n)))‖ *
        (‖cliffordMulCoord n‖ * Kb * ‖E (euclideanCliffordMonomial n T)‖))
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun y hy => ?_))
    simp only [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply, G]
    refine (E₂.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [← cliffordMulCoord_apply]
    refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKb _ (hin y hy))
      (cliffordMulCoord n).opNorm_nonneg) (norm_nonneg _)
  refine ⟨hGmem.toLp _, ⟨G, ⟨hGc, hGD⟩, MemLp.coeFn_toLp hGmem⟩, MemLp.coeFn_toLp hGmem,
    fun h => ?_⟩
  -- the integrand, through the conjugate of `K`
  set Ψ : 𝔼 → EuclideanCliffordCoordinates n := fun y =>
    E (bergmanKernel n M s (e y) * E.symm (E₂.symm (h y)))
  have hΨ : ∀ y ∈ ball (0 : 𝔼) 1, Ψ y =
      E (cliffordConj (bergmanKernelMonogenic n M s (e y)) * E.symm (E₂.symm (h y))) := fun y hy => by
    simp only [Ψ, bergmanKernel_eq_cliffordConj hn ω₀ hM hMK hs0 hs _ (hin y hy)]
  have hΨi : Integrable Ψ μ := integrable_bergmanKernel_mul hn ω₀ hM hMK hs0 hs h
  change (∫ y, Ψ y ∂μ) T = _
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) T).integral_comp_comm hΨi
  rw [← show (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) T)
    (∫ y, Ψ y ∂μ) = (∫ y, Ψ y ∂μ) T from rfl, ← hproj, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp hGmem, ae_restrict_mem measurableSet_ball] with y hy hyB
  rw [hy, hΨ y hyB]
  simp only [ContinuousLinearMap.proj_apply]
  rw [euclideanCliffordCoordinateEquiv_cliffordConj_mul_apply]
  simp [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply, G, E, E₂]
  rfl

/-- **The kernel pairing vanishes on the orthogonal complement of the Bergman space**, `n ≥ 3`: for
`h ⊥ ML²(B(0,1))`, `∫_{B(0,1)} 𝔅_t(x) h(x) dx = 0`; each coordinate is `⟨Φ_T, h⟩`, `Φ_T` in the Bergman
space (`exists_mem_bergmanSpace_setIntegral_bergmanKernel_apply`). -/
theorem setIntegral_bergmanKernel_eq_zero_of_mem_orthogonal (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) {h : CliffordUnitBallL2 n} (hh : h ∈ (bergmanSpace n)ᗮ) :
    ∫ y in ball (0 : 𝔼) 1, euclideanCliffordCoordinateEquiv n
      (bergmanKernel n M s (euclideanSpaceEquiv n y) *
        (euclideanCliffordCoordinateEquiv n).symm ((cliffordCoordinatesEuclideanEquiv n).symm (h y))) =
      0 := by
  funext T
  obtain ⟨Φ, hΦ, -, hint⟩ :=
    exists_mem_bergmanSpace_setIntegral_bergmanKernel_apply hn ω₀ hM hMK hs0 hs T
  rw [hint, Pi.zero_apply]
  exact Submodule.inner_right_of_mem_orthogonal hΦ hh

/-- **The Bergman projection is the integral operator with the Bergman kernel**, `n ≥ 3`: for
`F ∈ L²(B(0,1))` and `P ∈ ML²(B(0,1))` with `F − P ⊥ ML²(B(0,1))` — the orthogonal projection of `F` —
represented by `g`, monogenic in the ball, `g(sω₀) = ∫_{B(0,1)} 𝔅(x) F(x) dx`, in coordinates. The
integral splits into `∫ 𝔅 P = g(sω₀)` (`cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_mem_bergmanSpace`)
and `∫ 𝔅 (F − P) = 0` (`setIntegral_bergmanKernel_eq_zero_of_mem_orthogonal`). -/
theorem cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_orthogonal (hn : 3 ≤ n)
    {F P : CliffordUnitBallL2 n} (hFP : F - P ∈ (bergmanSpace n)ᗮ)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordContDiffOn 2 g (unitBallPoint n)) (hD : Set.EqOn (smoothDirac g) 0 (unitBallPoint n))
    (hPg : (P : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates g)
    (ω₀ : unitSphere n) {M : ℕ → CliffordPolynomial n}
    (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) :
    cliffordCoordinatesL2 g (s • (ω₀ : 𝔼)) = ∫ y in ball (0 : 𝔼) 1, euclideanCliffordCoordinateEquiv n
      (bergmanKernel n M s (euclideanSpaceEquiv n y) *
        (euclideanCliffordCoordinateEquiv n).symm ((cliffordCoordinatesEuclideanEquiv n).symm (F y))) := by
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  set E₂ := cliffordCoordinatesEuclideanEquiv n
  have hmp := measurePreserving_euclideanSpaceEquiv (n := n)
  have hme := e.toHomeomorph.measurableEmbedding
  set Ψ : CliffordUnitBallL2 n → 𝔼 → EuclideanCliffordCoordinates n := fun h y =>
    E (bergmanKernel n M s (e y) * E.symm (E₂.symm (h y)))
  -- `F = P + (F − P)`, pointwise almost everywhere
  have hsplit : Ψ F =ᵐ[volume.restrict (ball (0 : 𝔼) 1)] fun y => Ψ P y + Ψ (F - P) y := by
    filter_upwards [Lp.coeFn_sub F P] with y hy
    simp only [Ψ, hy, Pi.sub_apply, map_sub, mul_sub, map_sub, add_sub_cancel]
  rw [show (fun y => E (bergmanKernel n M s (e y) * E.symm (E₂.symm (F y)))) = Ψ F from rfl,
    integral_congr_ae hsplit,
    integral_add (integrable_bergmanKernel_mul hn ω₀ hM hMK hs0 hs P)
      (integrable_bergmanKernel_mul hn ω₀ hM hMK hs0 hs (F - P)),
    show ∫ y in ball (0 : 𝔼) 1, Ψ (F - P) y = 0 from
      setIntegral_bergmanKernel_eq_zero_of_mem_orthogonal hn ω₀ hM hMK hs0 hs hFP, add_zero]
  -- the reproducing part
  have htr : ∫ x in euclideanBall 0 1, E (bergmanKernel n M s x * g x) =
      ∫ y in ball (0 : 𝔼) 1, E (bergmanKernel n M s (e y) * g (e y)) := by
    rw [← preimage_euclideanBall_zero_one, ← hmp.setIntegral_preimage_emb hme]
  rw [cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_mem_bergmanSpace hn hg hD hPg ω₀ hM hMK
    hs0 hs, htr]
  refine integral_congr_ae ?_
  filter_upwards [hPg] with y hy
  simp only [hy, ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply,
    ContinuousLinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, E, e]

end CliffordAnalysis
