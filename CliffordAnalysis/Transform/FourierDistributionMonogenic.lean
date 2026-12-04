/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierCompactDistribution

/-!
# The generalized Fourier transform of a distribution is left entire

[BDS82, 30.17, p. 252]: "As `T` is left `A`-linear and bounded on `E_(l)(ℝᵐ; A)` and as `E(t, x)`
is analytic in `ℝᵐ × ℝ^{m+1}` it is easy to show that `FT` is left entire; it is in fact the
unique left monogenic extension of `T̃(x)`." Here, for `FT(x) = ⟨T_t, E(t, x)⟩`
(`cliffordFourierDist`, `Transform/FourierCompactDistribution.lean`):

* `hasFDerivAt_slice_right`, `hasFDerivAt_intervalIntegral_slice`,
  `iteratedFDeriv_intervalIntegral_slice` — for `g` smooth on `ℝ × Q`,
  `D_t^j ∫_a^b g(s, t) ds = ∫_a^b D_t^j g(s, t) ds`, by differentiation under the integral sign
  and induction on `j`;
* `IsFiniteOrderFunctional` — `T` linear on smooth functions with
  `‖T w‖ ≤ C max_{i ≤ k} sup_K ‖D^i w‖`, the estimate of 30.18; `map_zero`, `map_add`,
  `map_smul`, `map_sub`, `map_sum` on smooth functions;
* `hasFDerivAt_apply_slice_of_remainder_le` — for `T` linear on smooth functions, `p ↦ T(G(p, ·))`
  has the derivative `h ↦ T(D G(p, ·)(h, 0))` when `T` of the remainder is `o(‖h‖)`;
* `IsFiniteOrderFunctional.hasFDerivAt_apply_slice` — **differentiation under `T`**: for `K` bounded
  and `G` smooth on `P × Q`, `p ↦ T(G(p, ·))` has the derivative `h ↦ T(D G(p, ·)(h, 0))`;
* `IsFiniteOrderFunctional.contDiff_apply_slice` — `p ↦ T(G(p, ·))` is smooth;
* `smoothCKMonogenicOnNhd_cliffordFourierDist` — **`FT` is left entire**: for `T` of order `k`
  on `|t| ≤ R` commuting with the left multiplications by `e₁, …, eₙ`, `FT` is monogenic on
  `ℝ^{n+1}`, `(∂₀ + D) FT = T((∂₀ + D)ₓ E(t, x)) = 0`;
* `eq_cliffordFourierDist` — **`FT` is the unique left monogenic extension of `T̃`**, `n ≥ 1`:
  a monogenic function on `ℝ^{n+1}` equal to `FT` on `x₀ = 0` is `FT`;
* `cliffordMulCoord_cliffordCoordinateMulι`, `isFiniteOrderFunctional_integral` — for
  `u` continuous with compact support in `|t| ≤ R`, `T_u w = ∫ w(t) u(t) dt` [BDS82, 30.16,
  p. 251] satisfies these hypotheses with `k = 0`.

## The argument

The remainder `G(p + h, t) − G(p, t) − D G(p, t)(h, 0)` is
`∫₀¹ (D G(p + s h, t) − D G(p, t))(h, 0) ds`; its derivatives in `t` of order `≤ k` are the
integrals of those of the integrand (`iteratedFDeriv_intervalIntegral_slice`), and these are
`o(1)·‖h‖` uniformly on `K`, the `t`-derivatives of `D G(q, ·)` being jointly continuous in
`(q, t)` (`continuous_iteratedFDeriv_prodMk_right`) and so uniformly continuous on compact sets.
The estimate of `T` makes the remainder of `p ↦ T(G(p, ·))` `o(‖h‖)`. No symmetry of
iterated derivatives is needed: the derivative in `p` is moved inside `T` before any
`t`-derivative is taken, and the `t`-derivatives are moved inside the `s`-integral instead.
Smoothness follows by induction, the partial derivatives being again of the form `T(G'(p, ·))`.
For `G(p, t) = E(t, p)` in coordinates, `(∂₀ + D)` of `FT` is
`T(∂₀E + ∑ⱼ eⱼ ∂ⱼE) = T(0)`, by the monogenicity of `E(t, ·)` (`smoothCKMonogenicAt_cliffordExp`)
and the commutation of `T` with the left multiplications `eⱼ ·`.

## Deviations from the source

* The source's `T ∈ E*_(l)(ℝᵐ; A)`, bounded and left `A`-linear on `E_(l)(ℝᵐ; A)`, is replaced by
  what the proof uses: linearity over `ℝ` on smooth functions, the order-`k` estimate on the
  closed ball `|t| ≤ R` (`IsFiniteOrderFunctional`; every `T ∈ E*` with support in the open ball
  `B̊(0, R)` has it, a step through the topology of `E` that is not formalized), and the
  commutation with left multiplication by the generators `eⱼ` for the source's left
  `A`-linearity. `T` acts on functions `ℝⁿ → ℝ^{2ⁿ}` in Clifford coordinates.
* The source's "unique left monogenic extension of `T̃`" is read with `T̃(x) = FT(0, x)`, the
  source's `T̃(x⃗) = ⟨T_t, E(t, x⃗)⟩` on `x₀ = 0`; uniqueness needs `n ≥ 1`.
* The source's argument is analyticity of `E(t, x)` in `(t, x)`; the proof here uses only its
  smoothness (`contDiff_cliffordExp`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Derivatives in `t` under an integral in `s` -/

section Parametric

variable {P Q W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
/-- The derivative of `t ↦ G(p, t)` is that of `G` at `(p, t)` along `0 × Q`. -/
theorem hasFDerivAt_slice_right {G : P × Q → W} (hG : ContDiff ℝ ∞ G) (p : P) (t : Q) :
    HasFDerivAt (fun t => G (p, t)) ((fderiv ℝ G (p, t)).comp (ContinuousLinearMap.inr ℝ P Q))
      t := by
  have h := ((hG.differentiable (by simp)) (p, t)).hasFDerivAt
  exact h.comp t (hasFDerivAt_prodMk_right p t)

omit [CompleteSpace W] in
/-- **Differentiation under the integral sign in `t`**: for `g` smooth on `ℝ × Q`,
`D_t ∫_a^b g(s, t) ds = ∫_a^b D_t g(s, t) ds`. -/
theorem hasFDerivAt_intervalIntegral_slice {g : ℝ × Q → W} (hg : ContDiff ℝ ∞ g) (a b : ℝ)
    (t₀ : Q) :
    HasFDerivAt (fun t => ∫ s in a..b, g (s, t))
      (∫ s in a..b, (fderiv ℝ g (s, t₀)).comp (ContinuousLinearMap.inr ℝ ℝ Q)) t₀ := by
  have hc : Continuous fun q : ℝ × Q => (fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ Q) :=
    (hg.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨B, hB⟩ := (isCompact_uIcc (a := a) (b := b)).prod
    (isCompact_closedBall t₀ 1) |>.exists_bound_of_continuousOn hc.continuousOn
  have hgs : ∀ t : Q, Continuous fun s : ℝ => g (s, t) := fun t =>
    hg.continuous.comp (continuous_id.prodMk continuous_const)
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun t s => (fderiv ℝ g (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ Q))
    (bound := fun _ => B) (Metric.closedBall_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t => (hgs t).aestronglyMeasurable)
    ((hgs t₀).intervalIntegrable a b)
    (hc.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
    (Eventually.of_forall fun s hs t ht => hB (s, t) ⟨uIoc_subset_uIcc hs, ht⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ t _ => hasFDerivAt_slice_right hg s t)

/-- **Iterated derivatives in `t` under the integral sign**: for `g` smooth on `ℝ × Q`,
`D_t^j ∫_a^b g(s, t) ds = ∫_a^b D_t^j g(s, t) ds`. -/
theorem iteratedFDeriv_intervalIntegral_slice (j : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {g : ℝ × Q → W},
      ContDiff ℝ ∞ g → ∀ (a b : ℝ) (t : Q),
        iteratedFDeriv ℝ j (fun t => ∫ s in a..b, g (s, t)) t =
          ∫ s in a..b, iteratedFDeriv ℝ j (fun t => g (s, t)) t := by
  induction j with
  | zero =>
    intro W _ _ _ g hg a b t
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact ((continuousMultilinearCurryFin0 ℝ Q W).symm.toLinearIsometry.intervalIntegral_comp_comm
      _).symm
  | succ j ih =>
    intro W _ _ _ g hg a b t
    have hfd : (fun t => fderiv ℝ (fun t => ∫ s in a..b, g (s, t)) t) =
        fun t => ∫ s in a..b, (fderiv ℝ g (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ Q) :=
      funext fun t => (hasFDerivAt_intervalIntegral_slice hg a b t).fderiv
    have hg' : ContDiff ℝ ∞ fun q : ℝ × Q => (fderiv ℝ g q).comp (ContinuousLinearMap.inr ℝ ℝ Q) :=
      (hg.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd, ih hg' a b t]
    have hcomm := LinearIsometry.intervalIntegral_comp_comm (𝕜 := ℝ) (μ := volume) (a := a)
      (b := b) ((continuousMultilinearCurryRightEquiv' ℝ j Q W).symm.toLinearIsometry :
        (Q [×j]→L[ℝ] Q →L[ℝ] W) →ₗᵢ[ℝ] (Q [×j.succ]→L[ℝ] W))
      (fun s => iteratedFDeriv ℝ j
        (fun t => (fderiv ℝ g (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ Q)) t)
    refine (Eq.trans (by exact hcomm.symm) ?_)
    refine intervalIntegral.integral_congr fun s _ => ?_
    have hs : (fun y => fderiv ℝ (fun t => g (s, t)) y) =
        fun t => (fderiv ℝ g (s, t)).comp (ContinuousLinearMap.inr ℝ ℝ Q) :=
      funext fun y => (hasFDerivAt_slice_right hg s y).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hs]
    rfl

end Parametric

/-! ## Functionals of finite order on a compact set -/

section Functional

variable {P Q W V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `T` is **linear on smooth functions and of order `k` on `K`**: `T(c w₁ + w₂) = c T w₁ + T w₂`
for smooth `wᵢ`, and `‖T w‖ ≤ C M` whenever the derivatives of order `≤ k` of the smooth `w` are
bounded by `M` on `K` — the estimate of a distribution of order `k` supported in the interior of
`K` [BDS82, 30.18, p. 252]. -/
structure IsFiniteOrderFunctional (T : (Q → W) → V) (k : ℕ) (K : Set Q) (C : ℝ) : Prop where
  map_smul_add : ∀ (c : ℝ) (w₁ w₂ : Q → W), ContDiff ℝ ∞ w₁ → ContDiff ℝ ∞ w₂ →
    T (c • w₁ + w₂) = c • T w₁ + T w₂
  norm_le : ∀ w : Q → W, ContDiff ℝ ∞ w → ∀ M : ℝ,
    (∀ i ≤ k, ∀ t ∈ K, ‖iteratedFDeriv ℝ i w t‖ ≤ M) → ‖T w‖ ≤ C * M

namespace IsFiniteOrderFunctional

variable {T : (Q → W) → V} {k : ℕ} {K : Set Q} {C : ℝ}

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_zero (hT : IsFiniteOrderFunctional T k K C) : T 0 = 0 := by
  have h := hT.map_smul_add 1 0 0 contDiff_const contDiff_const
  simp only [smul_zero, add_zero, one_smul] at h
  simpa using h

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_add (hT : IsFiniteOrderFunctional T k K C) {w₁ w₂ : Q → W}
    (h₁ : ContDiff ℝ ∞ w₁) (h₂ : ContDiff ℝ ∞ w₂) : T (w₁ + w₂) = T w₁ + T w₂ := by
  simpa using hT.map_smul_add 1 w₁ w₂ h₁ h₂

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_smul (hT : IsFiniteOrderFunctional T k K C) (c : ℝ) {w : Q → W}
    (hw : ContDiff ℝ ∞ w) : T (c • w) = c • T w := by
  simpa [hT.map_zero] using hT.map_smul_add c w 0 hw contDiff_const

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_sub (hT : IsFiniteOrderFunctional T k K C) {w₁ w₂ : Q → W}
    (h₁ : ContDiff ℝ ∞ w₁) (h₂ : ContDiff ℝ ∞ w₂) : T (w₁ - w₂) = T w₁ - T w₂ := by
  have h := hT.map_smul_add (-1) w₂ w₁ h₂ h₁
  rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at h
  exact h

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_sum (hT : IsFiniteOrderFunctional T k K C) {ι : Type*} (s : Finset ι)
    {w : ι → Q → W} (hw : ∀ i ∈ s, ContDiff ℝ ∞ (w i)) :
    T (∑ i ∈ s, w i) = ∑ i ∈ s, T (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hT.map_zero
  | insert a s ha ih =>
    have hs : ContDiff ℝ ∞ (∑ i ∈ s, w i) := by
      rw [Finset.sum_fn]
      exact ContDiff.sum fun i hi => hw i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hT.map_add (hw a (Finset.mem_insert_self a s)) hs,
      ih fun i hi => hw i (Finset.mem_insert_of_mem hi)]

end IsFiniteOrderFunctional

omit [FiniteDimensional ℝ Q] in
/-- **Differentiation under a functional linear on smooth functions, from the remainder**: for
`T` linear on smooth functions and `G` smooth on `P × Q`, `p ↦ T(G(p, ·))` has the derivative
`h ↦ T(D G(p, ·)(h, 0))` at `p` if `T` of the remainder
`∫₀¹ (D G(p + s h, ·) − D G(p, ·))(h, 0) ds` is `o(‖h‖)`; the common step of
`IsFiniteOrderFunctional.hasFDerivAt_apply_slice` and
`IsTemperedFunctional.hasFDerivAt_apply_slice` (`Transform/LaplaceDistributionMonogenic.lean`).
The integrand `g` and the remainder are smooth, which the bound may use. -/
theorem hasFDerivAt_apply_slice_of_remainder_le {T : (Q → W) → V}
    (hT : ∀ (c : ℝ) (w₁ w₂ : Q → W), ContDiff ℝ ∞ w₁ → ContDiff ℝ ∞ w₂ →
      T (c • w₁ + w₂) = c • T w₁ + T w₂)
    {G : P × Q → W} (hG : ContDiff ℝ ∞ G) (p : P)
    (hrem : ∀ c : ℝ, 0 < c → ∃ δ > 0, ∀ h : P, ‖h‖ < δ → ∀ g : ℝ × Q → W,
      g = (fun q => fderiv ℝ G (p + q.1 • h, q.2) (h, 0) - fderiv ℝ G (p, q.2) (h, 0)) →
      ContDiff ℝ ∞ g → ContDiff ℝ ∞ (fun t => ∫ s in (0 : ℝ)..1, g (s, t)) →
      ‖T fun t => ∫ s in (0 : ℝ)..1, g (s, t)‖ ≤ c * ‖h‖) :
    ∃ L : P →L[ℝ] V, HasFDerivAt (fun p => T fun t => G (p, t)) L p ∧
      ∀ h, L h = T fun t => fderiv ℝ G (p, t) (h, 0) := by
  have h0 : T 0 = 0 := by
    have h := hT 1 0 0 contDiff_const contDiff_const
    simp only [smul_zero, add_zero, one_smul] at h
    simpa using h
  have hadd : ∀ w₁ w₂ : Q → W, ContDiff ℝ ∞ w₁ → ContDiff ℝ ∞ w₂ → T (w₁ + w₂) = T w₁ + T w₂ :=
    fun w₁ w₂ h₁ h₂ => by simpa using hT 1 w₁ w₂ h₁ h₂
  have hsmul : ∀ (c : ℝ) (w : Q → W), ContDiff ℝ ∞ w → T (c • w) = c • T w :=
    fun c w hw => by simpa [h0] using hT c w 0 hw contDiff_const
  have hsub : ∀ w₁ w₂ : Q → W, ContDiff ℝ ∞ w₁ → ContDiff ℝ ∞ w₂ → T (w₁ - w₂) = T w₁ - T w₂ :=
    fun w₁ w₂ h₁ h₂ => by
      have h := hT (-1) w₂ w₁ h₂ h₁
      rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at h
      exact h
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (m := ∞) (by simp)
  have hsm : ∀ (q : P) (h : P), ContDiff ℝ ∞ fun t => fderiv ℝ G (q, t) (h, 0) := fun q h =>
    (hdG.comp (contDiff_prodMk_right q)).clm_apply contDiff_const
  have hGs : ∀ q : P, ContDiff ℝ ∞ fun t => G (q, t) := fun q => hG.comp (contDiff_prodMk_right q)
  let ℓ : P →ₗ[ℝ] V :=
    { toFun := fun h => T fun t => fderiv ℝ G (p, t) (h, 0)
      map_add' := fun h₁ h₂ => by
        have : (fun t => fderiv ℝ G (p, t) (h₁ + h₂, 0)) =
            (fun t => fderiv ℝ G (p, t) (h₁, 0)) + fun t => fderiv ℝ G (p, t) (h₂, 0) := by
          funext t
          rw [Pi.add_apply, show ((h₁ + h₂, 0) : P × Q) = (h₁, 0) + (h₂, 0) by simp, _root_.map_add]
        change T _ = T _ + T _
        rw [this, hadd _ _ (hsm p h₁) (hsm p h₂)]
      map_smul' := fun c h => by
        have : (fun t => fderiv ℝ G (p, t) (c • h, 0)) =
            c • fun t => fderiv ℝ G (p, t) (h, 0) := by
          funext t
          rw [Pi.smul_apply, show ((c • h, 0) : P × Q) = c • (h, 0) by simp, _root_.map_smul]
        change T _ = c • T _
        rw [this, hsmul c _ (hsm p h)] }
  refine ⟨LinearMap.toContinuousLinearMap ℓ, ?_, fun h => rfl⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  obtain ⟨δ, hδ, hb⟩ := hrem c hc
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun {h} hh => ?_⟩
  rw [dist_zero_right] at hh
  obtain ⟨g, hg⟩ : ∃ g : ℝ × Q → W, g = fun q =>
      fderiv ℝ G (p + q.1 • h, q.2) (h, 0) - fderiv ℝ G (p, q.2) (h, 0) := ⟨_, rfl⟩
  have hgs : ContDiff ℝ ∞ g := by
    rw [hg]
    refine ((hdG.comp ?_).clm_apply contDiff_const).sub
      ((hdG.comp ?_).clm_apply contDiff_const)
    · exact (contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd
    · exact contDiff_const.prodMk contDiff_snd
  have herr : ((fun t => G (p + h, t)) - (fun t => G (p, t))) -
      (fun t => fderiv ℝ G (p, t) (h, 0)) = fun t => ∫ s in (0 : ℝ)..1, g (s, t) := by
    funext t
    have hcont : Continuous fun s : ℝ => fderiv ℝ G (p + s • h, t) (h, 0) :=
      (hdG.continuous.comp ((continuous_const.add (continuous_id.smul continuous_const)).prodMk
        continuous_const)).clm_apply continuous_const
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => G (p + s • h, t))
        (fderiv ℝ G (p + s • h, t) (h, 0)) s := fun s _ => by
      have hin : HasDerivAt (fun s : ℝ => (p + s • h, t)) (h, (0 : Q)) s := by
        simpa using ((hasDerivAt_id s).smul_const h |>.const_add p).prodMk (hasDerivAt_const s t)
      exact (((hG.differentiable (by simp)) (p + s • h, t)).hasFDerivAt).comp_hasDerivAt s hin
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
    rw [hg]
    simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable _ _) intervalIntegrable_const,
      hftc, intervalIntegral.integral_const]
    simp
  have hrem : (fun p => T fun t => G (p, t)) (p + h) - (fun p => T fun t => G (p, t)) p -
      LinearMap.toContinuousLinearMap ℓ h = T fun t => ∫ s in (0 : ℝ)..1, g (s, t) := by
    rw [← herr, hsub ((fun t => G (p + h, t)) - fun t => G (p, t)) _
      ((hGs _).sub (hGs _)) (hsm p h), hsub _ _ (hGs _) (hGs _)]
    rfl
  rw [hrem]
  have hsmooth : ContDiff ℝ ∞ fun t => ∫ s in (0 : ℝ)..1, g (s, t) := by
    rw [← herr]
    exact ((hGs _).sub (hGs _)).sub (hsm p h)
  exact hb h hh g hg hgs hsmooth

/-- **Differentiation under a functional of finite order** [BDS82, 30.17, p. 252]: for `T` linear
on smooth functions and of order `k` on a bounded `K`, and `G` smooth on `P × Q`,
`p ↦ T(G(p, ·))` is differentiable with derivative `h ↦ T(D G(p, ·)(h, 0))`. The difference
`G(p + h, t) − G(p, t) − D G(p, t)(h, 0)` is `∫₀¹ (D G(p + s h, t) − D G(p, t))(h, 0) ds`, whose
`t`-derivatives are the integrals of those of the integrand, small uniformly on `K` with `h`. -/
theorem IsFiniteOrderFunctional.hasFDerivAt_apply_slice {T : (Q → W) → V} {k : ℕ} {K : Set Q}
    {C : ℝ} (hT : IsFiniteOrderFunctional T k K C) {r : ℝ} (hK : K ⊆ Metric.closedBall 0 r)
    {G : P × Q → W} (hG : ContDiff ℝ ∞ G) (p : P) :
    ∃ L : P →L[ℝ] V, HasFDerivAt (fun p => T fun t => G (p, t)) L p ∧
      ∀ h, L h = T fun t => fderiv ℝ G (p, t) (h, 0) := by
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (m := ∞) (by simp)
  refine hasFDerivAt_apply_slice_of_remainder_le hT.map_smul_add hG p fun c hc => ?_
  -- the `t`-derivatives of `D G(q, ·)`, jointly continuous
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (i : ℕ) → P × Q → (Q [×i]→L[ℝ] (P × Q →L[ℝ] W)), Ψ = fun i q =>
      iteratedFDeriv ℝ i (fun t => fderiv ℝ G (q.1, t)) q.2 := ⟨_, rfl⟩
  have hΨc : ∀ i, Continuous (Ψ i) := fun i => hΨ ▸ continuous_iteratedFDeriv_prodMk_right hdG i
  set K' := Metric.closedBall (0 : Q) r
  have : CompactSpace K' := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hunif : ∀ i, TendstoUniformly (fun (p' : P) (t : K') => Ψ i (p', t.1))
      (fun t : K' => Ψ i (p, t.1)) (𝓝 p) := fun i =>
    Continuous.tendstoUniformly (fun (p' : P) (t : K') => Ψ i (p', t.1))
      ((hΨc i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) p
  set η := c / (|C| + 1)
  have hη : 0 < η := div_pos hc (by positivity)
  have hall : ∀ᶠ p' in 𝓝 p, ∀ i ∈ Finset.range (k + 1), ∀ t : K',
      dist (Ψ i (p, t.1)) (Ψ i (p', t.1)) < η :=
    (Filter.eventually_all_finset _).2 fun i _ => Metric.tendstoUniformly_iff.1 (hunif i) η hη
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨δ, hδ, fun h hh g hg hgs hsmooth => ?_⟩
  -- the bound on the `t`-derivatives of the remainder
  have hbd : ∀ i ≤ k, ∀ t ∈ K,
      ‖iteratedFDeriv ℝ i (fun t => ∫ s in (0 : ℝ)..1, g (s, t)) t‖ ≤ η * ‖h‖ := by
    intro i hi t ht
    rw [iteratedFDeriv_intervalIntegral_slice i hgs 0 1 t]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η * ‖h‖)
      fun s hs => ?_).trans
      (by simp)
    have hs1 : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hs
      exact ⟨hs.1.le, hs.2⟩
    set A : (P × Q →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W ((h, 0) : P × Q)
    have hA : ‖A‖ ≤ ‖h‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
      calc ‖f (h, 0)‖ ≤ ‖f‖ * ‖((h, 0) : P × Q)‖ := f.le_opNorm _
        _ = ‖h‖ * ‖f‖ := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), mul_comm]
    have hgsl : (fun t => g (s, t)) = A ∘ ((fun t => fderiv ℝ G (p + s • h, t)) -
        fun t => fderiv ℝ G (p, t)) := by
      funext t
      rw [hg]
      simp [A]
    have hsm1 : ContDiff ℝ ∞ fun t => fderiv ℝ G (p + s • h, t) :=
      hdG.comp (contDiff_prodMk_right _)
    have hsm2 : ContDiff ℝ ∞ fun t => fderiv ℝ G (p, t) := hdG.comp (contDiff_prodMk_right _)
    have hsub : ContDiff ℝ ∞ ((fun t => fderiv ℝ G (p + s • h, t)) -
        fun t => fderiv ℝ G (p, t)) := hsm1.sub hsm2
    rw [hgsl, A.iteratedFDeriv_comp_left hsub.contDiffAt (mod_cast le_top),
      iteratedFDeriv_sub_apply (hsm1.contDiffAt.of_le (mod_cast le_top))
        (hsm2.contDiffAt.of_le (mod_cast le_top))]
    have hclose : dist (Ψ i (p, t)) (Ψ i (p + s • h, t)) < η := by
      refine hδp ?_ i (Finset.mem_range.2 (by omega)) ⟨t, hK ht⟩
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hs1.1]
      calc s * ‖h‖ ≤ 1 * ‖h‖ := by gcongr; exact hs1.2
        _ < δ := by rw [one_mul]; exact hh
    simp only [hΨ] at hclose
    rw [dist_comm] at hclose
    calc ‖A.compContinuousMultilinearMap
          (iteratedFDeriv ℝ i (fun t => fderiv ℝ G (p + s • h, t)) t -
            iteratedFDeriv ℝ i (fun t => fderiv ℝ G (p, t)) t)‖
        ≤ ‖A‖ * ‖iteratedFDeriv ℝ i (fun t => fderiv ℝ G (p + s • h, t)) t -
          iteratedFDeriv ℝ i (fun t => fderiv ℝ G (p, t)) t‖ :=
          A.norm_compContinuousMultilinearMap_le _
      _ ≤ ‖h‖ * η := by gcongr; rw [← dist_eq_norm]; exact hclose.le
      _ = η * ‖h‖ := mul_comm _ _
  have hTb := hT.norm_le _ hsmooth (η * ‖h‖) hbd
  calc ‖T fun t => ∫ s in (0 : ℝ)..1, g (s, t)‖ ≤ C * (η * ‖h‖) := hTb
    _ ≤ |C| * (η * ‖h‖) := by gcongr; exact le_abs_self C
    _ ≤ c * ‖h‖ := by
      rw [← mul_assoc]
      gcongr
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]

/-- **Smoothness under a functional of finite order**: for `T` linear on smooth functions and of
order `k` on a bounded `K`, and `G` smooth on `P × Q`, `p ↦ T(G(p, ·))` is smooth; its derivative
in the direction `bᵢ` of a basis is `p ↦ T(D G(p, ·)(bᵢ, 0))`, again of this form. -/
theorem IsFiniteOrderFunctional.contDiff_apply_slice {T : (Q → W) → V} {k : ℕ} {K : Set Q} {C : ℝ}
    (hT : IsFiniteOrderFunctional T k K C) {r : ℝ} (hK : K ⊆ Metric.closedBall 0 r)
    {G : P × Q → W} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun p => T fun t => G (p, t) := by
  refine contDiff_infty.2 fun m => ?_
  induction m generalizing G with
  | zero =>
    refine contDiff_zero.2 (continuous_iff_continuousAt.2 fun p => ?_)
    obtain ⟨L, hL, -⟩ := hT.hasFDerivAt_apply_slice hK hG p
    exact hL.continuousAt
  | succ m ih =>
    set b := Module.finBasis ℝ P
    have hGi : ∀ i, ContDiff ℝ ∞ fun q : P × Q => fderiv ℝ G q (b i, 0) := fun i =>
      (hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    refine contDiff_succ_iff_hasFDerivAt.2 ⟨fun p => ∑ i,
      (LinearMap.toContinuousLinearMap (b.coord i)).smulRight
        (T fun t => fderiv ℝ G (p, t) (b i, 0)), ?_, fun p => ?_⟩
    · exact ContDiff.sum fun i _ => contDiff_const.smulRight (ih (hGi i))
    · obtain ⟨L, hL, hLe⟩ := hT.hasFDerivAt_apply_slice hK hG p
      convert hL using 1
      refine ContinuousLinearMap.ext fun h => ?_
      simp only [FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply]
      simp_rw [← hLe]
      conv_rhs => rw [← b.sum_repr h]
      rw [_root_.map_sum]
      simp_rw [_root_.map_smul]

end Functional

/-! ## `FT` is left entire -/

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **The generalized Fourier transform of a distribution with compact support is left entire**
[BDS82, 30.17, p. 252]: for `T` linear on smooth functions, of order `k` on `|t| ≤ R` (the
estimate of 30.18) and commuting with the left multiplications by `e₁, …, eₙ` (left
`A`-linearity on the generators), `FT(x) = ⟨T_t, E(t, x)⟩` is monogenic on `ℝ^{n+1}`:
`D FT = T(D_x E(t, x)) = 0`. -/
theorem smoothCKMonogenicOnNhd_cliffordFourierDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {R C : ℝ}
    (hT : IsFiniteOrderFunctional T k {t | √(∑ j, t j ^ 2) ≤ R} C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w)) :
    SmoothCKMonogenicOnNhd (cliffordFourierDist T) univ := by
  have hK : {t : EuclideanPoint n | √(∑ j, t j ^ 2) ≤ R} ⊆ Metric.closedBall 0 |R| := by
    intro t ht
    have hsup : ‖t‖ ≤ √(∑ j, t j ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s => by
        rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun s => t s ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ s))
    rw [mem_closedBall_zero_iff]
    exact (hsup.trans ht).trans (le_abs_self R)
  obtain ⟨G, hG⟩ : ∃ G : (ℝ × EuclideanPoint n) × EuclideanPoint n →
      EuclideanCliffordCoordinates n, G = fun q => 𝔈 (cliffordExp q.2 q.1) := ⟨_, rfl⟩
  have hGs : ContDiff ℝ ∞ G := hG ▸ contDiff_cliffordExp
  have hck : ckCoordinates (cliffordFourierDist T) = fun p => T fun t => G (p, t) := by
    funext p
    rw [hG]
    simp only [ckCoordinates, cliffordFourierDist, LinearEquiv.apply_symm_apply]
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := hGs.fderiv_right (m := ∞) (by simp)
  intro p _
  have hsm : ∀ (q : ℝ × EuclideanPoint n), ContDiff ℝ ∞ fun t => fderiv ℝ G (p, t) (q, 0) :=
    fun q => (hdG.comp (contDiff_prodMk_right p)).clm_apply contDiff_const
  refine ⟨?_, ?_⟩
  · rw [hck]
    exact (hT.contDiff_apply_slice hK hGs).contDiffAt
  · apply (𝔈).injective
    rw [map_zero]
    obtain ⟨L, hL, hLe⟩ := hT.hasFDerivAt_apply_slice hK hGs p
    rw [euclideanCliffordCoordinateEquiv_smoothCKDirac (by rw [hck]; exact hL.differentiableAt),
      hck, hL.fderiv]
    simp_rw [hLe]
    -- the Dirac operator in `x` of `E(t, x)`, in coordinates, vanishes for every `t`
    have hpt : ∀ t : EuclideanPoint n, fderiv ℝ G (p, t) (((1 : ℝ), (0 : EuclideanPoint n)), 0) +
        ∑ j, cliffordCoordinateMulι j
          (fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0)) = 0 := fun t => by
      have hckt : ckCoordinates (cliffordExp t) = fun q => G (q, t) := by
        funext q
        rw [hG]
        rfl
      have hDt : HasFDerivAt (fun q => G (q, t))
          ((fderiv ℝ G (p, t)).comp (ContinuousLinearMap.inl ℝ _ (EuclideanPoint n))) p :=
        (((hGs.differentiable (by simp)) (p, t)).hasFDerivAt).comp p
          (hasFDerivAt_prodMk_left p t)
      have h := euclideanCliffordCoordinateEquiv_smoothCKDirac (n := n) (F := cliffordExp t)
        (p := p) (by rw [hckt]; exact hDt.differentiableAt)
      rw [(smoothCKMonogenicAt_cliffordExp t p).2, map_zero, hckt, hDt.fderiv] at h
      simpa using h.symm
    have hsmj : ∀ j : Fin n, ContDiff ℝ ∞ fun t =>
        fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0) := fun j => hsm _
    rw [Finset.sum_congr rfl fun j _ => (hmul j _ (hsmj j)).symm]
    have hsum := hT.map_sum Finset.univ (w := fun j t => cliffordCoordinateMulι j
      (fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0)))
      fun j _ => (cliffordCoordinateMulι j).contDiff.comp (hsmj j)
    have hsmS : ContDiff ℝ ∞ (∑ j, fun t => cliffordCoordinateMulι j
        (fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0))) := by
      rw [Finset.sum_fn]
      exact ContDiff.sum fun j _ => (cliffordCoordinateMulι j).contDiff.comp (hsmj j)
    rw [← hsum, ← hT.map_add (hsm _) hsmS]
    have hzero : ((fun t => fderiv ℝ G (p, t) (((1 : ℝ), (0 : EuclideanPoint n)), 0)) +
        ∑ j, fun t => cliffordCoordinateMulι j
          (fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0))) = 0 := by
      funext t
      rw [Pi.add_apply, Finset.sum_apply]
      exact hpt t
    rw [hzero, hT.map_zero]

/-- **`FT` is the unique left monogenic extension of `T̃`** [BDS82, 30.17, p. 252], `n ≥ 1`: under
the hypotheses of `smoothCKMonogenicOnNhd_cliffordFourierDist`, a function monogenic on
`ℝ^{n+1}` with the values `T̃(x) = ⟨T_t, E(t, x)⟩` on `x₀ = 0` is `FT`. -/
theorem eq_cliffordFourierDist (hn : 1 ≤ n)
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {R C : ℝ}
    (hT : IsFiniteOrderFunctional T k {t | √(∑ j, t j ^ 2) ≤ R} C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (hG : SmoothCKMonogenicOnNhd G univ)
    (h0 : ∀ x, G (0, x) = cliffordFourierDist T (0, x)) :
    G = cliffordFourierDist T := by
  funext p
  exact eqOn_of_smoothCKMonogenicOnNhd hn isOpen_univ isPreconnected_univ hG
    (smoothCKMonogenicOnNhd_cliffordFourierDist hT hmul) isOpen_univ subset_rfl
    (p₀ := (0, 0)) (mem_univ _) rfl
    (fun q _ hq => by
      obtain ⟨t, x⟩ := q
      simp only at hq
      subst hq
      exact h0 x) (mem_univ p)

/-! ## Functions as distributions -/

/-- Left multiplication by `eⱼ` passes through the product in coordinates. -/
theorem cliffordMulCoord_cliffordCoordinateMulι (j : Fin n)
    (a b : EuclideanCliffordCoordinates n) :
    cliffordMulCoord n (cliffordCoordinateMulι j a) b =
      cliffordCoordinateMulι j (cliffordMulCoord n a b) := by
  simp [cliffordMulCoord_apply_coords, cliffordCoordinateMulι, mul_assoc]

/-- **The distribution of a function satisfies the hypotheses of 30.17–30.18** [BDS82, 30.16,
p. 251]: for `u` continuous with compact support in `|t| ≤ R`, `T_u w = ∫ w(t) u(t) dt` is linear
on smooth functions, of order `0` on `|t| ≤ R`, and commutes with the left multiplications by the
`eⱼ`. -/
theorem isFiniteOrderFunctional_integral
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {R : ℝ} (hR : ∀ t, u t ≠ 0 → √(∑ i, t i ^ 2) ≤ R) :
    IsFiniteOrderFunctional (fun w => ∫ t, cliffordMulCoord n (w t) (u t)) 0
        {t | √(∑ j, t j ^ 2) ≤ R} (‖cliffordMulCoord n‖ * ∫ t, ‖u t‖) ∧
      ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n), ContDiff ℝ ∞ w →
        ∫ t, cliffordMulCoord n (cliffordCoordinateMulι j (w t)) (u t) =
          cliffordCoordinateMulι j (∫ t, cliffordMulCoord n (w t) (u t)) := by
  have hint : ∀ w : EuclideanPoint n → EuclideanCliffordCoordinates n, Continuous w →
      Integrable fun t => cliffordMulCoord n (w t) (u t) := fun w hw =>
    (((cliffordMulCoord n).continuous.comp hw).clm_apply hu).integrable_of_hasCompactSupport
      (huc.mono fun t ht hu0 => ht (by simp [hu0]))
  refine ⟨⟨fun c w₁ w₂ h₁ h₂ => ?_, fun w _ M hM =>
    norm_integral_cliffordCoordMul_le hu huc hR w M fun i hi t ht => hM i hi t ht⟩,
    fun j w hw => ?_⟩
  · have h1 : Integrable fun t => c • cliffordMulCoord n (w₁ t) (u t) :=
      (hint _ h₁.continuous).smul c
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    simp only [add_apply, smul_apply]
    rw [integral_add h1 (hint _ h₂.continuous), integral_smul]
  · simp_rw [cliffordMulCoord_cliffordCoordinateMulι]
    exact (cliffordCoordinateMulι j).integral_comp_comm (hint w hw.continuous)

end CliffordAnalysis
