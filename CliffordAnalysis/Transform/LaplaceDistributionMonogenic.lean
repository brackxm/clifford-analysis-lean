/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceDistribution
public import CliffordAnalysis.CKSmooth.MonogenicC1

/-!
# The Laplace transform of a tempered distribution is left monogenic

[BDS82, 31.8, p. 257]: "Notice that this definition is independent of `ε ∈ ]0, R[` and that
`LT` is left monogenic in `ℝ^{m+1}_≠`." For `LT(x) = ⟨T_t, α(t) E₂(t, x)⟩` on `x₀ > 0`
(`cliffordLaplaceUpperDist`) and `⟨T_t, α(t) E₁(t, x)⟩` on `x₀ < 0` (`cliffordLaplaceLowerDist`,
both in `Transform/LaplaceDistribution.lean`):

* `IsTemperedFunctional` — `T` linear on smooth functions with `‖T w‖ ≤ C M` whenever
  `(1 + ‖t‖)^k ‖D^i w(t)‖ ≤ M` on `ℝⁿ` for `i ≤ k`, the estimate of a tempered distribution of
  order `k` [BDS82, 31.6, p. 256]; `map_zero`, `map_add`, `map_smul`, `map_sub`, `map_sum`;
* `IsTemperedFunctional.hasFDerivAt_apply_slice` — **differentiation under a tempered `T`**: for
  `G` smooth on `P × Q` with `(1 + ‖t‖)^{k+1} ‖D_t^j D_p G(q, t)‖ ≤ M` for `q` near `p`, `j ≤ k`,
  `p ↦ T(G(p, ·))` has the derivative `h ↦ T(D G(p, ·)(h, 0))`;
  `IsTemperedFunctional.continuousAt_apply_slice` — continuity under the same bound on `G`;
* `norm_iteratedFDeriv_le_sum_of_eq_sum_smul`, `ckAxisDirection`, `ckAxisDirectionCoord`,
  `sum_ckAxisDirectionCoord_smul` — the derivatives of `D_p G` from the partial derivatives along
  `(1, 0)` and `(0, eᵢ)`;
* `contDiff_cutoff_smul_kernel`, `fderiv_cutoff_smul_kernel_fst`,
  `fderiv_cutoff_smul_kernel_update` — a cut-off kernel `α(t) E(t, x)`, `E` smooth off `t = 0`, is
  jointly smooth, with partial derivatives `α ∂₀ E` and `α ∂ᵢ E`;
* `cliffordLaplaceUpperKernel`, `contDiff_cliffordLaplaceUpperKernel` — `(x, t) ↦ α(t) E₂(t, x)`
  is jointly smooth; `fderiv_cliffordLaplaceUpperKernel_fst`,
  `fderiv_cliffordLaplaceUpperKernel_update` — its partial derivatives are `−|t| α E₂` and
  `α ∂ᵢ E₂`;
* `exists_weight_factor_le`,
  `exists_weighted_norm_iteratedFDeriv_fderiv_cliffordLaplaceUpperKernel_le` — the weighted
  estimates of `∂₀ (α E₂)` and `α ∂ᵢ E₂` [BDS82, 31.7, pp. 256–257] hold uniformly for `y` within
  `x₀/2` of `x`;
* `ckCoordinates_cliffordLaplaceUpperDist`, `hasFDerivAt_ckCoordinates_cliffordLaplaceUpperDist`,
  `contDiffOn_ckCoordinates_cliffordLaplaceUpperDist` — **`LT` is `C¹` on `x₀ > 0`**, with
  derivative `h ↦ T(D_x(α E₂)(·, x) h)`;
* `fderiv_cliffordLaplaceUpperKernel_dirac`, `smoothCKDirac_cliffordLaplaceUpperDist` —
  `(∂₀ + D) LT = T((∂₀ + D)ₓ (α E₂)) = 0`, `E₂(t, ·)` being monogenic for `t ≠ 0`;
* `smoothCKMonogenicOnNhd_cliffordLaplaceUpperDist` — **`LT` is left monogenic on `x₀ > 0`**
  [BDS82, 31.8, p. 257];
* `hasDerivAt_cliffordExpLower_fst`,
  `exists_weighted_norm_iteratedFDeriv_cutoff_fst_cliffordExpLower_le`,
  `hasDerivAt_cliffordExpLower_update`,
  `exists_weighted_norm_iteratedFDeriv_cutoff_update_cliffordExpLower_le` — `∂₀ E₁ = |t| E₁`,
  `∂ᵢ E₁` in coordinates, and the weighted estimates of `∂₀ (α E₁)` and `α ∂ᵢ E₁` on `x₀ < 0`;
* `cliffordLaplaceLowerKernel`, `contDiff_cliffordLaplaceLowerKernel`,
  `fderiv_cliffordLaplaceLowerKernel_fst`, `fderiv_cliffordLaplaceLowerKernel_update`,
  `exists_weight_factor_le_of_neg`,
  `exists_weighted_norm_iteratedFDeriv_fderiv_cliffordLaplaceLowerKernel_le`,
  `ckCoordinates_cliffordLaplaceLowerDist`, `hasFDerivAt_ckCoordinates_cliffordLaplaceLowerDist`,
  `contDiffOn_ckCoordinates_cliffordLaplaceLowerDist`, `fderiv_cliffordLaplaceLowerKernel_dirac`,
  `smoothCKDirac_cliffordLaplaceLowerDist`, `smoothCKMonogenicOnNhd_cliffordLaplaceLowerDist` —
  **the lower half-space**: `LT` is `C¹` and left monogenic on `x₀ < 0`.

## The argument

The remainder `G(p + h, t) − G(p, t) − D G(p, t)(h, 0)` is
`∫₀¹ (D G(p + s h, t) − D G(p, t))(h, 0) ds`, and its `t`-derivatives of order `≤ k` are the
integrals of those of the integrand. On `‖t‖ ≤ L` they are `o(1) ‖h‖` by uniform continuity of
the `t`-derivatives of `D_p G` in `(q, t)` on compact sets; on `‖t‖ > L` the bound with the
weight `(1 + ‖t‖)^{k+1}` makes them `≤ 2M ‖h‖ / (1 + ‖t‖)^{k+1} ≤ η ‖h‖ / (1 + ‖t‖)^k` once
`L ≥ 2M/η`. The estimate of `T` then makes the remainder of `p ↦ T(G(p, ·))` `o(‖h‖)`. For
`G(x, t) = α(t) E₂(t, x)` the partial derivatives are kernels of the form
`α e^{−|t| x₀} ∑_S H_S b_S` with coefficients of linear growth, whose weighted estimates
(`Transform/LaplaceDistribution.lean`) are bounded for `y` near `x`, `y₀ ≥ x₀/2`. The
partial derivatives `T(∂_v (α E₂)(·, x))` of `LT` are continuous by the same argument, so `LT` is
`C¹`, and `C¹` solutions of `(∂₀ + D) F = 0` are monogenic (`CKSmooth/MonogenicC1.lean`).

## Deviations from the source

* As in `Transform/LaplaceDistribution.lean`, `T ∈ S*_(l)(ℝᵐ; A)` is replaced by the estimate
  of a tempered distribution of finite order `k` (`IsTemperedFunctional`; the step from the
  topology of `S` is not formalized), and `T` acts on functions in Clifford coordinates. The
  source's left `A`-linearity of `T` enters only as the commutation with the left multiplications
  by the generators `e₁, …, eₙ`, as in `Transform/FourierDistributionMonogenic.lean` [BDS82, 30.17,
  p. 252].
* The source states the monogenicity without proof. Here `LT` is differentiated under `T` once
  (which needs the weighted bounds of the `x`-derivatives of `α E₂`, `α E₁` with one more power
  of `1 + ‖t‖`, uniformly for `y` near `x`), so `LT` is shown `C¹` with `(∂₀ + D) LT = 0`; its
  smoothness then comes from Morera's theorem rather than from differentiating under `T` to
  every order.
* The two halves are separate statements for the separate functions `cliffordLaplaceUpperDist`
  and `cliffordLaplaceLowerDist`, with any cut-off `α` vanishing near the origin with bounded
  derivatives (the source's `α_ε`, `Transform/LaplaceModules.lean`). For `n = 0` such an `α`
  vanishes identically and `LT` is constant.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Differentiation under a tempered functional -/

section Tempered

variable {P Q W V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `T` is **linear on smooth functions and tempered of order `k`**: `‖T w‖ ≤ C M` whenever
`(1 + ‖t‖)^k ‖D^i w(t)‖ ≤ M` on all of `Q` for `i ≤ k` — the estimate of a tempered
distribution [BDS82, 31.6, p. 256]. -/
structure IsTemperedFunctional (T : (Q → W) → V) (k : ℕ) (C : ℝ) : Prop where
  map_smul_add : ∀ (c : ℝ) (w₁ w₂ : Q → W), ContDiff ℝ ∞ w₁ → ContDiff ℝ ∞ w₂ →
    T (c • w₁ + w₂) = c • T w₁ + T w₂
  norm_le : ∀ w : Q → W, ContDiff ℝ ∞ w → ∀ M : ℝ,
    (∀ i ≤ k, ∀ t, (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ ≤ M) → ‖T w‖ ≤ C * M

namespace IsTemperedFunctional

variable {T : (Q → W) → V} {k : ℕ} {C : ℝ}

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_zero (hT : IsTemperedFunctional T k C) : T 0 = 0 := by
  have h := hT.map_smul_add 1 0 0 contDiff_const contDiff_const
  simp only [smul_zero, add_zero, one_smul] at h
  simpa using h

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_add (hT : IsTemperedFunctional T k C) {w₁ w₂ : Q → W}
    (h₁ : ContDiff ℝ ∞ w₁) (h₂ : ContDiff ℝ ∞ w₂) : T (w₁ + w₂) = T w₁ + T w₂ := by
  simpa using hT.map_smul_add 1 w₁ w₂ h₁ h₂

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_smul (hT : IsTemperedFunctional T k C) (c : ℝ) {w : Q → W}
    (hw : ContDiff ℝ ∞ w) : T (c • w) = c • T w := by
  simpa [hT.map_zero] using hT.map_smul_add c w 0 hw contDiff_const

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_sub (hT : IsTemperedFunctional T k C) {w₁ w₂ : Q → W}
    (h₁ : ContDiff ℝ ∞ w₁) (h₂ : ContDiff ℝ ∞ w₂) : T (w₁ - w₂) = T w₁ - T w₂ := by
  have h := hT.map_smul_add (-1) w₂ w₁ h₂ h₁
  rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at h
  exact h

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
theorem map_sum (hT : IsTemperedFunctional T k C) {ι : Type*} (s : Finset ι)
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

end IsTemperedFunctional

omit [CompleteSpace W] in
/-- The common estimate of the two slice lemmas: for `F` smooth on `P × Q` with
`(1 + ‖t‖)^{k+1} ‖D_t^j F(q, t)‖ ≤ M` for `q` near `p`, the `t`-derivatives of order `≤ k` of
`F(q, ·) − F(p, ·)` are `≤ η (1 + ‖t‖)^{−k}` for `q` near `p`: uniform continuity on `‖t‖ ≤ L`,
the extra power of `1 + ‖t‖` on the tail. -/
private theorem exists_weighted_norm_iteratedFDeriv_slice_sub_le {X : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {F : P × Q → X} (hF : ContDiff ℝ ∞ F) (p : P)
    {k : ℕ} {r M : ℝ} (hr : 0 < r)
    (hdecay : ∀ q : P, dist q p < r → ∀ j ≤ k, ∀ t : Q,
      (1 + ‖t‖) ^ (k + 1) * ‖iteratedFDeriv ℝ j (fun t => F (q, t)) t‖ ≤ M) {η : ℝ}
    (hη : 0 < η) :
    ∃ δ > 0, ∀ q : P, dist q p < δ → ∀ i ≤ k, ∀ t : Q, (1 + ‖t‖) ^ k *
      ‖iteratedFDeriv ℝ i (fun t => F (q, t)) t - iteratedFDeriv ℝ i (fun t => F (p, t)) t‖ ≤
        η := by
  have hM : 0 ≤ M :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (hdecay p (by simpa using hr) 0 k.zero_le 0)
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (i : ℕ) → P × Q → (Q [×i]→L[ℝ] X), Ψ = fun i q =>
      iteratedFDeriv ℝ i (fun t => F (q.1, t)) q.2 := ⟨_, rfl⟩
  have hΨc : ∀ i, Continuous (Ψ i) := fun i =>
    hΨ ▸ continuous_iteratedFDeriv_prodMk_right hF i
  set L : ℝ := 2 * M / η
  have hL : 0 ≤ L := by positivity
  set K' := Metric.closedBall (0 : Q) L
  have : CompactSpace K' := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hunif : ∀ i, TendstoUniformly (fun (p' : P) (t : K') => Ψ i (p', t.1))
      (fun t : K' => Ψ i (p, t.1)) (𝓝 p) := fun i =>
    Continuous.tendstoUniformly (fun (p' : P) (t : K') => Ψ i (p', t.1))
      ((hΨc i).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) p
  set η' := η / (1 + L) ^ k
  have hη' : 0 < η' := div_pos hη (by positivity)
  have hall : ∀ᶠ p' in 𝓝 p, ∀ i ∈ Finset.range (k + 1), ∀ t : K',
      dist (Ψ i (p, t.1)) (Ψ i (p', t.1)) < η' :=
    (Filter.eventually_all_finset _).2 fun i _ => Metric.tendstoUniformly_iff.1 (hunif i) η' hη'
  obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨min δ r, lt_min hδ hr, fun q hq i hi t => ?_⟩
  have hpos : 0 < (1 + ‖t‖) ^ k := by positivity
  rw [← le_div_iff₀' hpos]
  by_cases htL : ‖t‖ ≤ L
  · have hclose : dist (Ψ i (p, t)) (Ψ i (q, t)) < η' :=
      hδp (hq.trans_le (min_le_left _ _)) i (Finset.mem_range.2 (by omega))
        ⟨t, by rwa [mem_closedBall_zero_iff]⟩
    simp only [hΨ] at hclose
    rw [dist_comm, dist_eq_norm] at hclose
    calc _ ≤ η / (1 + L) ^ k := hclose.le
      _ ≤ η / (1 + ‖t‖) ^ k := by gcongr
  · push Not at htL
    have hpos1 : 0 < (1 + ‖t‖) ^ (k + 1) := by positivity
    have hb : ∀ q, dist q p < r →
        ‖iteratedFDeriv ℝ i (fun t => F (q, t)) t‖ ≤ M / (1 + ‖t‖) ^ (k + 1) := fun q hq => by
      rw [le_div_iff₀ hpos1, mul_comm]; exact hdecay q hq i hi t
    have hLt : 2 * M ≤ η * (1 + ‖t‖) := by
      rw [show 2 * M = η * L by simp only [L]; field_simp]
      gcongr
      linarith
    calc _ ≤ M / (1 + ‖t‖) ^ (k + 1) + M / (1 + ‖t‖) ^ (k + 1) :=
          (norm_sub_le _ _).trans (add_le_add (hb q (hq.trans_le (min_le_right _ _)))
            (hb p (by simpa using hr)))
      _ = 2 * M / (1 + ‖t‖) ^ (k + 1) := by ring
      _ ≤ η * (1 + ‖t‖) / (1 + ‖t‖) ^ (k + 1) := by gcongr
      _ = η / (1 + ‖t‖) ^ k := by
          rw [pow_succ]
          field_simp

/-- **Differentiation under a tempered functional** [BDS82, 31.8, p. 257]: for `T` linear on
smooth functions and tempered of order `k`, and `G` smooth on `P × Q` whose `p`-derivative has
`t`-derivatives of order `≤ k` with `(1 + ‖t‖)^{k+1} ‖D_t^j D_p G(q, t)‖ ≤ M` for `q` near `p`,
`p ↦ T(G(p, ·))` is differentiable at `p` with derivative `h ↦ T(D G(p, ·)(h, 0))`. On
`‖t‖ ≤ L` the remainder is small by uniform continuity, on `‖t‖ > L` by the extra power of
`1 + ‖t‖`. -/
theorem IsTemperedFunctional.hasFDerivAt_apply_slice {T : (Q → W) → V} {k : ℕ} {C : ℝ}
    (hT : IsTemperedFunctional T k C) {G : P × Q → W} (hG : ContDiff ℝ ∞ G) (p : P) {r M : ℝ}
    (hr : 0 < r)
    (hdecay : ∀ q : P, dist q p < r → ∀ j ≤ k, ∀ t : Q, (1 + ‖t‖) ^ (k + 1) *
      ‖iteratedFDeriv ℝ j (fun t => (fderiv ℝ G (q, t)).comp (ContinuousLinearMap.inl ℝ P Q))
        t‖ ≤ M) :
    ∃ L : P →L[ℝ] V, HasFDerivAt (fun p => T fun t => G (p, t)) L p ∧
      ∀ h, L h = T fun t => fderiv ℝ G (p, t) (h, 0) := by
  have hdG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (m := ∞) (by simp)
  have hdG' : ContDiff ℝ ∞ fun q => (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ P Q) :=
    hdG.clm_comp contDiff_const
  refine hasFDerivAt_apply_slice_of_remainder_le hT.map_smul_add hG p fun c hc => ?_
  set η := c / (|C| + 1)
  obtain ⟨δ, hδ, hδp⟩ := exists_weighted_norm_iteratedFDeriv_slice_sub_le hdG' p hr hdecay
    (div_pos hc (by positivity) : 0 < η)
  refine ⟨δ, hδ, fun h hh g hg hgs hsmooth => ?_⟩
  have hbd : ∀ i ≤ k, ∀ t : Q, (1 + ‖t‖) ^ k *
      ‖iteratedFDeriv ℝ i (fun t => ∫ s in (0 : ℝ)..1, g (s, t)) t‖ ≤ η * ‖h‖ := by
    intro i hi t
    have hpos : 0 < (1 + ‖t‖) ^ k := by positivity
    rw [iteratedFDeriv_intervalIntegral_slice i hgs 0 1 t, ← le_div_iff₀' hpos]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := η * ‖h‖ / (1 + ‖t‖) ^ k) fun s hs => ?_).trans (by simp)
    have hs1 : s ∈ Icc (0 : ℝ) 1 := by
      rw [uIoc_of_le zero_le_one] at hs
      exact ⟨hs.1.le, hs.2⟩
    set A : (P →L[ℝ] W) →L[ℝ] W := ContinuousLinearMap.apply ℝ W h
    have hA : ‖A‖ ≤ ‖h‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
      rw [mul_comm]
      exact f.le_opNorm h
    set F₁ := fun t => (fderiv ℝ G (p + s • h, t)).comp (ContinuousLinearMap.inl ℝ P Q)
    set F₂ := fun t => (fderiv ℝ G (p, t)).comp (ContinuousLinearMap.inl ℝ P Q)
    have hgsl : (fun t => g (s, t)) = A ∘ (F₁ - F₂) := by
      funext t
      rw [hg]
      simp [A, F₁, F₂]
    have hsm1 : ContDiff ℝ ∞ F₁ := hdG'.comp (contDiff_prodMk_right _)
    have hsm2 : ContDiff ℝ ∞ F₂ := hdG'.comp (contDiff_prodMk_right _)
    have hsub : ContDiff ℝ ∞ (F₁ - F₂) := hsm1.sub hsm2
    rw [hgsl, A.iteratedFDeriv_comp_left hsub.contDiffAt (mod_cast le_top),
      iteratedFDeriv_sub_apply (hsm1.contDiffAt.of_le (mod_cast le_top))
        (hsm2.contDiffAt.of_le (mod_cast le_top))]
    have hnear : dist (p + s • h) p < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs1.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs1.2).trans_lt hh
    refine (A.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [le_div_iff₀ hpos]
    calc ‖A‖ * ‖iteratedFDeriv ℝ i F₁ t - iteratedFDeriv ℝ i F₂ t‖ * (1 + ‖t‖) ^ k
        = ‖A‖ * ((1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i F₁ t - iteratedFDeriv ℝ i F₂ t‖) := by ring
      _ ≤ ‖h‖ * η := mul_le_mul hA (hδp _ hnear i hi t) (by positivity) (norm_nonneg _)
      _ = η * ‖h‖ := mul_comm _ _
  calc ‖T fun t => ∫ s in (0 : ℝ)..1, g (s, t)‖ ≤ C * (η * ‖h‖) :=
        hT.norm_le _ hsmooth (η * ‖h‖) hbd
    _ ≤ |C| * (η * ‖h‖) := by gcongr; exact le_abs_self C
    _ ≤ c * ‖h‖ := by
      rw [← mul_assoc]
      gcongr
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]

omit [CompleteSpace W] in
/-- **Continuity under a tempered functional**: for `T` linear on smooth functions and tempered
of order `k`, and `G` smooth on `P × Q` with `(1 + ‖t‖)^{k+1} ‖D_t^j G(q, t)‖ ≤ M` for `q` near
`p`, `j ≤ k`, `q ↦ T(G(q, ·))` is continuous at `p`: uniform continuity on `‖t‖ ≤ L`, the extra
power of `1 + ‖t‖` on the tail. -/
theorem IsTemperedFunctional.continuousAt_apply_slice {T : (Q → W) → V} {k : ℕ} {C : ℝ}
    (hT : IsTemperedFunctional T k C) {G : P × Q → W} (hG : ContDiff ℝ ∞ G) (p : P) {r M : ℝ}
    (hr : 0 < r)
    (hdecay : ∀ q : P, dist q p < r → ∀ j ≤ k, ∀ t : Q,
      (1 + ‖t‖) ^ (k + 1) * ‖iteratedFDeriv ℝ j (fun t => G (q, t)) t‖ ≤ M) :
    ContinuousAt (fun q => T fun t => G (q, t)) p := by
  have hGs : ∀ q : P, ContDiff ℝ ∞ fun t => G (q, t) := fun q => hG.comp (contDiff_prodMk_right q)
  rw [Metric.continuousAt_iff]
  intro c hc
  set η := c / (2 * (|C| + 1))
  obtain ⟨δ, hδ, hδp⟩ := exists_weighted_norm_iteratedFDeriv_slice_sub_le hG p hr hdecay
    (div_pos hc (by positivity) : 0 < η)
  refine ⟨δ, hδ, fun {q} hq => ?_⟩
  rw [dist_eq_norm, ← hT.map_sub (hGs q) (hGs p)]
  have hbd : ∀ i ≤ k, ∀ t : Q, (1 + ‖t‖) ^ k *
      ‖iteratedFDeriv ℝ i ((fun t => G (q, t)) - fun t => G (p, t)) t‖ ≤ η := fun i hi t => by
    rw [iteratedFDeriv_sub_apply ((hGs q).contDiffAt.of_le (mod_cast le_top))
      ((hGs p).contDiffAt.of_le (mod_cast le_top))]
    exact hδp q hq i hi t
  calc _ ≤ C * η := hT.norm_le _ ((hGs q).sub (hGs p)) η hbd
    _ ≤ |C| * η := by gcongr; exact le_abs_self C
    _ < c := by
      simp only [η]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg C]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] [CompleteSpace W] in
/-- **The derivatives of a `P →L W`-valued function from its values on finitely many vectors**:
if `h = ∑ₖ φₖ(h) vₖ` for all `h`, then `‖D^j F(t)‖ ≤ ∑ₖ ‖φₖ‖ ‖D^j (F(·) vₖ)(t)‖`. -/
theorem norm_iteratedFDeriv_le_sum_of_eq_sum_smul {ι : Type*} (s : Finset ι)
    (φ : ι → P →L[ℝ] ℝ) (v : ι → P) (hφv : ∀ h, ∑ k ∈ s, φ k h • v k = h)
    {F : Q → P →L[ℝ] W} (hF : ContDiff ℝ ∞ F) (j : ℕ) (t : Q) :
    ‖iteratedFDeriv ℝ j F t‖ ≤ ∑ k ∈ s, ‖φ k‖ * ‖iteratedFDeriv ℝ j (fun t => F t (v k)) t‖ := by
  have hFv : ∀ k, ContDiff ℝ ∞ fun t => F t (v k) := fun k => hF.clm_apply contDiff_const
  have hsplit : F = fun t => ∑ k ∈ s, ContinuousLinearMap.smulRightL ℝ P W (φ k) (F t (v k)) := by
    funext t
    refine ContinuousLinearMap.ext fun h => ?_
    simp only [FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply]
    conv_lhs => rw [← hφv h]
    rw [map_sum]
    simp_rw [map_smul]
  have hterm : ∀ k ∈ s, ContDiff ℝ ∞ fun t =>
      ContinuousLinearMap.smulRightL ℝ P W (φ k) (F t (v k)) := fun k _ =>
    (ContinuousLinearMap.smulRightL ℝ P W (φ k)).contDiff.comp (hFv k)
  conv_lhs => rw [hsplit, iteratedFDeriv_sum (fun k hk => (hterm k hk).of_le (mod_cast le_top)),
    Finset.sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  change ‖iteratedFDeriv ℝ j ((ContinuousLinearMap.smulRightL ℝ P W (φ k)) ∘
    fun t => F t (v k)) t‖ ≤ _
  rw [(ContinuousLinearMap.smulRightL ℝ P W (φ k)).iteratedFDeriv_comp_left
    (hFv k).contDiffAt (mod_cast le_top)]
  refine ((ContinuousLinearMap.smulRightL ℝ P W (φ k)).norm_compContinuousMultilinearMap_le
    _).trans ?_
  gcongr
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  have hw : ContinuousLinearMap.smulRightL ℝ P W (φ k) w = (φ k).smulRight w := by
    ext h
    simp
  rw [hw, ContinuousLinearMap.norm_smulRight_apply]

end Tempered

/-! ## Directions in `ℝ × ℝⁿ` -/

section Directions

variable {n : ℕ}

/-- The directions `(1, 0)` and `(0, eᵢ)` of `ℝ × ℝⁿ`, indexed by `Option (Fin n)`. -/
def ckAxisDirection (o : Option (Fin n)) : ℝ × EuclideanPoint n :=
  o.elim ((1 : ℝ), (0 : EuclideanPoint n)) fun i => ((0 : ℝ), standardBasisVector i)

/-- The coordinates `h ↦ h₀` and `h ↦ hᵢ` of `ℝ × ℝⁿ`, dual to `ckAxisDirection`. -/
def ckAxisDirectionCoord (o : Option (Fin n)) : (ℝ × EuclideanPoint n) →L[ℝ] ℝ :=
  o.elim (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint n))
    fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint n))

/-- `h = h₀ (1, 0) + ∑ᵢ hᵢ (0, eᵢ)` in `ℝ × ℝⁿ`. -/
theorem sum_ckAxisDirectionCoord_smul (h : ℝ × EuclideanPoint n) :
    ∑ o, ckAxisDirectionCoord o h • ckAxisDirection o = h := by
  rw [Fintype.sum_option]
  simp only [ckAxisDirectionCoord, ckAxisDirection, Option.elim_none, Option.elim_some,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_snd',
    Function.comp_apply, ContinuousLinearMap.proj_apply, Prod.smul_mk, smul_eq_mul, mul_one,
    smul_zero]
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum]
  · funext j
    simp [Prod.snd_sum, standardBasisVector, Finset.sum_apply, Pi.single_apply]

end Directions

/-! ## The kernel `α E₂` and its derivatives in `x` -/

variable {n : ℕ}

/-! ## Generic cut-off kernels

The upper and lower half-spaces share the following steps, for a kernel `G` on
`(ℝ × ℝⁿ) × ℝⁿ` smooth in both variables. -/

section Generic

variable {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
  {k : ℕ} {C : ℝ} {G : (ℝ × EuclideanPoint n) × EuclideanPoint n → EuclideanCliffordCoordinates n}

/-- Differentiation under `T` from the weighted estimates of the partial derivatives of `G` along
the axis directions. -/
private theorem hasFDerivAt_apply_slice_of_axis_le (hT : IsTemperedFunctional T k C)
    (hG : ContDiff ℝ ∞ G) {p : ℝ × EuclideanPoint n} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ q : ℝ × EuclideanPoint n, dist q p < r → ∀ o : Option (Fin n), ∀ j ≤ k + 1,
      ∀ t : EuclideanPoint n, (1 + ‖t‖) ^ (k + 1) * ‖iteratedFDeriv ℝ j
        (fun t => fderiv ℝ G (q, t) (ckAxisDirection o, 0)) t‖ ≤ M) :
    ∃ L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n,
      HasFDerivAt (fun q => T fun t => G (q, t)) L p ∧
        ∀ h, L h = T fun t => fderiv ℝ G (p, t) (h, 0) := by
  have hdG' : ContDiff ℝ ∞ fun z => (fderiv ℝ G z).comp
      (ContinuousLinearMap.inl ℝ (ℝ × EuclideanPoint n) (EuclideanPoint n)) :=
    (hG.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
  refine hT.hasFDerivAt_apply_slice hG p hr
    (M := ∑ o, ‖ckAxisDirectionCoord (n := n) o‖ * M) fun q hq j hj t => ?_
  have hb := norm_iteratedFDeriv_le_sum_of_eq_sum_smul Finset.univ ckAxisDirectionCoord
    ckAxisDirection sum_ckAxisDirectionCoord_smul (hdG'.comp (contDiff_prodMk_right q)) j t
  calc _ ≤ (1 + ‖t‖) ^ (k + 1) * ∑ o, ‖ckAxisDirectionCoord (n := n) o‖ *
        ‖iteratedFDeriv ℝ j (fun t => fderiv ℝ G (q, t) (ckAxisDirection o, 0)) t‖ := by
        gcongr
        exact hb
    _ = ∑ o, ‖ckAxisDirectionCoord (n := n) o‖ * ((1 + ‖t‖) ^ (k + 1) *
        ‖iteratedFDeriv ℝ j (fun t => fderiv ℝ G (q, t) (ckAxisDirection o, 0)) t‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun o _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun o _ => by
        gcongr
        exact hM q hq o j (by omega) t

/-- `F` is `C¹` on `U` when its derivative is `h ↦ T(D_x G(·, x) h)` there and the axis
derivatives of `G` satisfy the weighted estimates one power higher near each point. -/
private theorem contDiffOn_one_of_axis_le (hT : IsTemperedFunctional T k C)
    (hG : ContDiff ℝ ∞ G) {F : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    (hF : ∀ q ∈ U, ∃ L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n,
      HasFDerivAt F L q ∧ ∀ h, L h = T fun t => fderiv ℝ G (q, t) (h, 0))
    (hM : ∀ q ∈ U, ∃ r > 0, ∃ M, ∀ q' : ℝ × EuclideanPoint n, dist q' q < r →
      ∀ o : Option (Fin n), ∀ j ≤ k + 1, ∀ t : EuclideanPoint n, (1 + ‖t‖) ^ (k + 1) *
        ‖iteratedFDeriv ℝ j (fun t => fderiv ℝ G (q', t) (ckAxisDirection o, 0)) t‖ ≤ M) :
    ContDiffOn ℝ 1 F U := by
  have hderiv : ∀ q ∈ U, HasFDerivAt F (∑ o,
      ContinuousLinearMap.smulRightL ℝ _ _ (ckAxisDirectionCoord o)
        (T fun t => fderiv ℝ G (q, t) (ckAxisDirection o, 0))) q := by
    intro q hq
    obtain ⟨L, hL, hLe⟩ := hF q hq
    convert hL using 1
    refine ContinuousLinearMap.ext fun h => ?_
    conv_rhs => rw [← sum_ckAxisDirectionCoord_smul h]
    rw [map_sum]
    simp_rw [map_smul]
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRightL_apply_apply,
      ContinuousLinearMap.smulRight_apply, hLe]
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun q hq => (hderiv q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  intro q hq
  refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_
    (Filter.mem_of_superset (hU.mem_nhds hq) fun q' hq' => (hderiv q' hq').fderiv.symm))
  obtain ⟨r, hr, M, hM⟩ := hM q hq
  have hc : ∀ o : Option (Fin n), ContinuousAt (fun q' => T fun t =>
      fderiv ℝ G (q', t) (ckAxisDirection o, 0)) q := fun o =>
    hT.continuousAt_apply_slice ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const)
      q hr (M := M) fun q' hq' j hj t => hM q' hq' o j (by omega) t
  exact tendsto_finsetSum _ fun o _ =>
    (ContinuousLinearMap.smulRightL ℝ _ _ (ckAxisDirectionCoord o)).continuous.continuousAt.comp
      (hc o)

/-- `(∂₀ + D)ₓ (α E) = 0` for a cut-off `α` vanishing at the origin and `E(t, ·)` monogenic for
`t ≠ 0`. -/
private theorem fderiv_cutoff_kernel_dirac {α : EuclideanPoint n → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    {E : EuclideanPoint n → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hGE : G = fun z => α z.2 • euclideanCliffordCoordinateEquiv n (E z.2 z.1))
    (hG : ContDiff ℝ ∞ G) (p : ℝ × EuclideanPoint n)
    (hE : ∀ t, t ≠ 0 → SmoothCKMonogenicAt (E t) p) (t : EuclideanPoint n) :
    fderiv ℝ G (p, t) (((1 : ℝ), (0 : EuclideanPoint n)), 0) +
      ∑ j, cliffordCoordinateMulι j (fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0)) =
      0 := by
  have hDt : HasFDerivAt (fun q => G (q, t))
      ((fderiv ℝ G (p, t)).comp (ContinuousLinearMap.inl ℝ _ (EuclideanPoint n))) p :=
    ((hG.differentiable (by simp)) (p, t)).hasFDerivAt.comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p t)
  by_cases ht : t = 0
  · have hαt : α t = 0 := hα0 t (by subst ht; simp [euclideanNorm, euclideanNormSq, hρ.le])
    have hv : ∀ v, fderiv ℝ G (p, t) (v, 0) = 0 := fun v => by
      have h0 := hDt.fderiv
      rw [show (fun q => G (q, t)) = fun _ => 0 by subst hGE; simp [hαt],
        fderiv_const_apply] at h0
      simpa using (DFunLike.congr_fun h0 v).symm
    simp [hv]
  · have hck := hE t ht
    have hdiff : DifferentiableAt ℝ (ckCoordinates (E t)) p := hck.1.differentiableAt (by simp)
    have hD := euclideanCliffordCoordinateEquiv_smoothCKDirac hdiff
    rw [hck.2, map_zero] at hD
    have hfd : (fderiv ℝ G (p, t)).comp (ContinuousLinearMap.inl ℝ _ (EuclideanPoint n)) =
        α t • fderiv ℝ (ckCoordinates (E t)) p := by
      rw [← hDt.fderiv, show (fun q => G (q, t)) = fun q => α t • ckCoordinates (E t) q by
        subst hGE; rfl]
      exact fderiv_const_smul hdiff (α t)
    have hv : ∀ v, fderiv ℝ G (p, t) (v, 0) =
        α t • fderiv ℝ (ckCoordinates (E t)) p v := fun v => by
      simpa using DFunLike.congr_fun hfd v
    simp only [hv, map_smul, ← Finset.smul_sum, ← smul_add, ← hD, smul_zero]

/-- `(∂₀ + D) F = T((∂₀ + D)ₓ G) = 0` at `p` when `F` has the derivative `h ↦ T(D_x G(·, p) h)`
and `T` commutes with the left multiplications by `e₁, …, eₙ`. -/
private theorem smoothCKDirac_eq_zero_of_kernel (hT : IsTemperedFunctional T k C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    (hG : ContDiff ℝ ∞ G) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n}
    (hF : ∃ L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n,
      HasFDerivAt (ckCoordinates F) L p ∧ ∀ h, L h = T fun t => fderiv ℝ G (p, t) (h, 0))
    (hdirac : ∀ t, fderiv ℝ G (p, t) (((1 : ℝ), (0 : EuclideanPoint n)), 0) +
      ∑ j, cliffordCoordinateMulι j (fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0)) =
        0) :
    smoothCKDirac F p = 0 := by
  have hsm : ∀ v : ℝ × EuclideanPoint n, ContDiff ℝ ∞ fun t => fderiv ℝ G (p, t) (v, 0) :=
    fun v => ((hG.fderiv_right (m := ∞) (by simp)).comp (contDiff_prodMk_right p)).clm_apply
      contDiff_const
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [map_zero]
  obtain ⟨L, hL, hLe⟩ := hF
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hL.differentiableAt, hL.fderiv]
  simp_rw [hLe]
  rw [Finset.sum_congr rfl fun j _ => (hmul j _ (hsm _)).symm]
  have hsmj : ∀ j : Fin n, ContDiff ℝ ∞ fun t => cliffordCoordinateMulι j
      (fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0)) := fun j =>
    (cliffordCoordinateMulι j).contDiff.comp (hsm _)
  have hsmS : ContDiff ℝ ∞ (∑ j, fun t => cliffordCoordinateMulι j
      (fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0))) := by
    rw [Finset.sum_fn]
    exact ContDiff.sum fun j _ => hsmj j
  rw [← hT.map_sum Finset.univ fun j _ => hsmj j, ← hT.map_add (hsm _) hsmS]
  have hzero : ((fun t => fderiv ℝ G (p, t) (((1 : ℝ), (0 : EuclideanPoint n)), 0)) +
      ∑ j, fun t => cliffordCoordinateMulι j
        (fderiv ℝ G (p, t) (((0 : ℝ), standardBasisVector j), 0))) = 0 := by
    funext t
    rw [Pi.add_apply, Finset.sum_apply]
    exact hdirac t
  rw [hzero, hT.map_zero]

end Generic

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **A cut-off kernel `α(t) E(t, x)` is jointly smooth** when `E` is smooth off `t = 0` and `α`
vanishes near `t = 0`. -/
theorem contDiff_cutoff_smul_kernel
    {E : EuclideanPoint n → ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hE : ContDiffOn ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => E q.2 q.1)
      (univ ×ˢ {t | t ≠ 0}))
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0) :
    ContDiff ℝ ∞ fun z : (ℝ × EuclideanPoint n) × EuclideanPoint n => α z.2 • E z.2 z.1 := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases ht : z.2 = 0
  · refine (contDiffAt_const (c := (0 : EuclideanCliffordCoordinates n))).congr_of_eventuallyEq ?_
    have hopen : IsOpen {w : (ℝ × EuclideanPoint n) × EuclideanPoint n | euclideanNorm w.2 < ρ} :=
      isOpen_lt (continuous_euclideanNorm.comp continuous_snd) continuous_const
    have hz : z ∈ {w : (ℝ × EuclideanPoint n) × EuclideanPoint n | euclideanNorm w.2 < ρ} := by
      change euclideanNorm z.2 < ρ
      rw [ht]
      simpa [euclideanNorm, euclideanNormSq] using hρ
    filter_upwards [hopen.mem_nhds hz] with w hw
    rw [hα0 w.2 (le_of_lt hw), zero_smul]
  · exact (hα.comp contDiff_snd).contDiffAt.smul
      (hE.contDiffAt (isOpen_univ_prod_ne_zero.mem_nhds ⟨mem_univ _, ht⟩))

/-- **`∂₀` of a smooth cut-off kernel**: if `x₀ ↦ E(t, (x₀, x))` has derivative `v`, the kernel
`α(t) E(t, x)` has derivative `α(t) v` along `((1, 0), 0)`. -/
theorem fderiv_cutoff_smul_kernel_fst
    {E : EuclideanPoint n → ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    {α : EuclideanPoint n → ℝ}
    (hK : ContDiff ℝ ∞ fun z : (ℝ × EuclideanPoint n) × EuclideanPoint n => α z.2 • E z.2 z.1)
    (q : ℝ × EuclideanPoint n) (t : EuclideanPoint n) {v : EuclideanCliffordCoordinates n}
    (hd : HasDerivAt (fun y => E t (y, q.2)) v q.1) :
    fderiv ℝ (fun z : (ℝ × EuclideanPoint n) × EuclideanPoint n => α z.2 • E z.2 z.1) (q, t)
      (((1 : ℝ), (0 : EuclideanPoint n)), 0) = α t • v := by
  have hl : HasDerivAt (fun s : ℝ => ((q.1 + s, q.2), t))
      (((1 : ℝ), (0 : EuclideanPoint n)), (0 : EuclideanPoint n)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_add q.1).prodMk (hasDerivAt_const _ q.2)).prodMk
      (hasDerivAt_const _ t)
  have h1 := ((hK.differentiable (by simp)) (q, t)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by simp)
  have hd' : HasDerivAt (fun y => E t (y, q.2)) v (q.1 + 0) := by
    rw [add_zero]; exact hd
  exact h1.unique ((hd'.comp_const_add q.1 0).const_smul (α t))

/-- **`∂ᵢ` of a smooth cut-off kernel**: if `s ↦ E(t, (x₀, x + (s − xᵢ) eᵢ))` is differentiable at
`xᵢ`, the kernel `α(t) E(t, x)` has derivative `α(t) ∂ᵢ E(t, x)` along `((0, eᵢ), 0)`. -/
theorem fderiv_cutoff_smul_kernel_update
    {E : EuclideanPoint n → ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    {α : EuclideanPoint n → ℝ}
    (hK : ContDiff ℝ ∞ fun z : (ℝ × EuclideanPoint n) × EuclideanPoint n => α z.2 • E z.2 z.1)
    (q : ℝ × EuclideanPoint n) (t : EuclideanPoint n) (i : Fin n)
    (hd : DifferentiableAt ℝ (fun s => E t (q.1, Function.update q.2 i s)) (q.2 i)) :
    fderiv ℝ (fun z : (ℝ × EuclideanPoint n) × EuclideanPoint n => α z.2 • E z.2 z.1) (q, t)
      (((0 : ℝ), standardBasisVector i), 0) =
      α t • deriv (fun s => E t (q.1, Function.update q.2 i s)) (q.2 i) := by
  have hl : HasDerivAt (fun s : ℝ => ((q.1, q.2 + s • standardBasisVector i), t))
      (((0 : ℝ), standardBasisVector i), (0 : EuclideanPoint n)) 0 := by
    have h := ((hasDerivAt_const (0 : ℝ) q.1).prodMk
      (((hasDerivAt_id (0 : ℝ)).smul_const (standardBasisVector i)).const_add q.2)).prodMk
      (hasDerivAt_const (0 : ℝ) t)
    simpa using h
  have h1 := ((hK.differentiable (by simp)) (q, t)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl
    (by simp)
  have hupd : ∀ s : ℝ, q.2 + s • standardBasisVector i = Function.update q.2 i (q.2 i + s) :=
    fun s => by
      funext j
      by_cases hj : j = i
      · subst hj
        simp [standardBasisVector]
      · simp [standardBasisVector, hj]
  have hd' : HasDerivAt (fun s => E t (q.1, Function.update q.2 i s))
      (deriv (fun s => E t (q.1, Function.update q.2 i s)) (q.2 i)) (q.2 i + 0) := by
    rw [add_zero]; exact hd.hasDerivAt
  have h2 := (hd'.comp_const_add (q.2 i) 0).const_smul (α t)
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp only [Function.comp_apply, hupd, Pi.smul_apply]

/-- The cut-off kernel `(x, t) ↦ α(t) E₂(t, x)` in coordinates, on `ℝ^{n+1} × ℝⁿ`. -/
def cliffordLaplaceUpperKernel (α : EuclideanPoint n → ℝ) :
    (ℝ × EuclideanPoint n) × EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun z => α z.2 • 𝔈 (cliffordExpUpper z.2 z.1)

/-- **`α E₂` is jointly smooth** in `(x, t)`: `E₂` is smooth off `t = 0` and `α` vanishes near
`t = 0`. -/
theorem contDiff_cliffordLaplaceUpperKernel {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α)
    {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0) :
    ContDiff ℝ ∞ (cliffordLaplaceUpperKernel α) :=
  contDiff_cutoff_smul_kernel (E := fun t p => 𝔈 (cliffordExpUpper t p)) contDiffOn_cliffordExpUpper hα hρ hα0

/-- **`∂₀ (α E₂) = −|t| α E₂`** as the derivative of the kernel along `((1, 0), 0)`. -/
theorem fderiv_cliffordLaplaceUpperKernel_fst {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α)
    {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0) (q : ℝ × EuclideanPoint n)
    (t : EuclideanPoint n) :
    fderiv ℝ (cliffordLaplaceUpperKernel α) (q, t) (((1 : ℝ), (0 : EuclideanPoint n)), 0) =
      α t • (-(euclideanNorm t) • 𝔈 (cliffordExpUpper t q)) :=
  fderiv_cutoff_smul_kernel_fst (E := fun t p => 𝔈 (cliffordExpUpper t p))
    (contDiff_cliffordLaplaceUpperKernel hα hρ hα0) q t
    (hasDerivAt_cliffordExpUpper_fst t q.1 q.2)

/-- **`∂ᵢ (α E₂) = α ∂ᵢ E₂`** as the derivative of the kernel along `((0, eᵢ), 0)`. -/
theorem fderiv_cliffordLaplaceUpperKernel_update {α : EuclideanPoint n → ℝ}
    (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (q : ℝ × EuclideanPoint n) (t : EuclideanPoint n) (i : Fin n) :
    fderiv ℝ (cliffordLaplaceUpperKernel α) (q, t) (((0 : ℝ), standardBasisVector i), 0) =
      α t • deriv (fun s => 𝔈 (cliffordExpUpper t (q.1, Function.update q.2 i s))) (q.2 i) :=
  fderiv_cutoff_smul_kernel_update (E := fun t p => 𝔈 (cliffordExpUpper t p))
    (contDiff_cliffordLaplaceUpperKernel hα hρ hα0) q t i
    (hasDerivAt_cliffordExpUpper_update t q.1 q.2 i).differentiableAt

/-- The factor `(1 + y₀)^N (1 + y₀⁻¹)^{N+1} (1 + ‖y‖)^{N n} e^{−ρ y₀}` of the weighted estimates is
bounded for `y` within `x₀/2` of `x`, `x₀ > 0`. -/
theorem exists_weight_factor_le {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : 0 < p.1) :
    ∃ K, 0 ≤ K ∧ ∀ q : ℝ × EuclideanPoint n, dist q p < p.1 / 2 → 0 < q.1 ∧
      (1 + q.1) ^ N * (1 + q.1⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
        Real.exp (-(ρ * q.1)) ≤ K := by
  have h2p : 0 < 2 / p.1 := div_pos two_pos hp
  refine ⟨(1 + 3 * p.1 / 2) ^ N * (1 + 2 / p.1) ^ (N + 1) * (1 + (‖p.2‖ + p.1 / 2)) ^ (N * n),
    ?_, fun q hq => ?_⟩
  · refine mul_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))
      (pow_nonneg (by positivity) _)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hq
  obtain ⟨h1, h2⟩ := hq
  have h1' := abs_lt.1 h1
  have hq0 : 0 < q.1 := by linarith
  refine ⟨hq0, ?_⟩
  have e1 : 1 + q.1 ≤ 1 + 3 * p.1 / 2 := by linarith
  have e2 : 1 + q.1⁻¹ ≤ 1 + 2 / p.1 := by
    have : q.1⁻¹ ≤ 2 / p.1 := by
      rw [inv_eq_one_div, div_le_div_iff₀ hq0 hp]
      linarith
    linarith
  have e3 : 1 + ‖q.2‖ ≤ 1 + (‖p.2‖ + p.1 / 2) := by
    linarith [norm_sub_norm_le q.2 p.2]
  have e4 : Real.exp (-(ρ * q.1)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hρ hq0).le)
  have hq1 : 0 ≤ 1 + q.1 := by linarith
  have hq2 : 0 ≤ 1 + q.1⁻¹ := by have := inv_pos.2 hq0; linarith
  have hq3 : 0 ≤ 1 + ‖q.2‖ := by positivity
  calc _ ≤ (1 + q.1) ^ N * (1 + q.1⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) * 1 := by
        gcongr
    _ ≤ _ := by
        rw [mul_one]
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hq1 e1 N) (pow_le_pow_left₀ hq2 e2 _)
          (pow_nonneg hq2 _) (pow_nonneg (by linarith) _)) (pow_le_pow_left₀ hq3 e3 _)
          (pow_nonneg hq3 _) (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

/-- **The weighted estimates of the first `x`-derivatives of `α E₂`, uniformly near `x`**
[BDS82, 31.7–31.8, pp. 256–257]: for `x₀ > 0` and every `N` there is `M` with
`(1 + ‖t‖)^N ‖D_t^j ∂_v (α E₂)(t, y)‖ ≤ M` for `v` among `(1, 0)`, `(0, eᵢ)`, `j ≤ N`, `t ∈ ℝⁿ`
and `y` within `x₀/2` of `x`; from the estimates of `∂₀ (α E₂)` and `α ∂ᵢ E₂`. -/
theorem exists_weighted_norm_iteratedFDeriv_fderiv_cliffordLaplaceUpperKernel_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) (N : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : 0 < p.1) :
    ∃ M, ∀ q : ℝ × EuclideanPoint n, dist q p < p.1 / 2 → ∀ o : Option (Fin n), ∀ j ≤ N,
      ∀ t : EuclideanPoint n, (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ j
        (fun t => fderiv ℝ (cliffordLaplaceUpperKernel α) (q, t) (ckAxisDirection o, 0)) t‖ ≤
          M := by
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_weighted_norm_iteratedFDeriv_cutoff_fst_cliffordExpUpper_le hα hρ hα0 hαb N
  choose Ci hCi0 hCi using fun i : Fin n =>
    exists_weighted_norm_iteratedFDeriv_cutoff_update_cliffordExpUpper_le hα hρ hα0 hαb i N
  obtain ⟨K, hK0, hK⟩ := exists_weight_factor_le hρ N hp
  have hsum : 0 ≤ ∑ i, Ci i := Finset.sum_nonneg fun i _ => hCi0 i
  refine ⟨(C₀ + ∑ i, Ci i) * K, fun q hq o j hj t => ?_⟩
  obtain ⟨hq0, hqK⟩ := hK q hq
  cases o with
  | none =>
    have hf : (fun t => fderiv ℝ (cliffordLaplaceUpperKernel α) (q, t) (ckAxisDirection none, 0)) =
        fun t => α t • (-(euclideanNorm t) • 𝔈 (cliffordExpUpper t (q.1, q.2))) := by
      funext t
      exact fderiv_cliffordLaplaceUpperKernel_fst hα hρ hα0 q t
    rw [hf]
    calc _ ≤ C₀ * (1 + q.1) ^ N * (1 + q.1⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
          Real.exp (-(ρ * q.1)) := hC₀ q.1 hq0 q.2 j hj t
      _ = C₀ * ((1 + q.1) ^ N * (1 + q.1⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
          Real.exp (-(ρ * q.1))) := by ring
      _ ≤ C₀ * K := by gcongr
      _ ≤ (C₀ + ∑ i, Ci i) * K := by gcongr; linarith
  | some i =>
    have hf : (fun t =>
        fderiv ℝ (cliffordLaplaceUpperKernel α) (q, t) (ckAxisDirection (some i), 0)) =
        fun t => α t • deriv (fun s => 𝔈 (cliffordExpUpper t (q.1, Function.update q.2 i s)))
          (q.2 i) := by
      funext t
      exact fderiv_cliffordLaplaceUpperKernel_update hα hρ hα0 q t i
    rw [hf]
    calc _ ≤ Ci i * (1 + q.1) ^ N * (1 + q.1⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
          Real.exp (-(ρ * q.1)) := hCi i q.1 hq0 q.2 j hj t
      _ = Ci i * ((1 + q.1) ^ N * (1 + q.1⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
          Real.exp (-(ρ * q.1))) := by ring
      _ ≤ Ci i * K := by gcongr; exact hCi0 i
      _ ≤ (C₀ + ∑ i, Ci i) * K := by
          gcongr
          have := Finset.single_le_sum (f := Ci) (fun i _ => hCi0 i) (Finset.mem_univ i)
          linarith

/-! ## `LT` is `C¹` on `x₀ > 0` -/

theorem ckCoordinates_cliffordLaplaceUpperDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (α : EuclideanPoint n → ℝ) :
    ckCoordinates (cliffordLaplaceUpperDist T α) =
      fun q => T fun t => cliffordLaplaceUpperKernel α (q, t) := by
  funext q
  simp only [ckCoordinates, cliffordLaplaceUpperDist, LinearEquiv.apply_symm_apply]
  rfl

/-- **`LT` is differentiable on `x₀ > 0`, with derivative `T(D_x(α E₂))`** [BDS82, 31.8, p. 257]:
for `T` tempered of order `k` and `α` a cut-off as in 31.7, at `x₀ > 0` the coordinates of `LT`
have the derivative `h ↦ T(D_x(α E₂)(·, x) h)`. -/
theorem hasFDerivAt_ckCoordinates_cliffordLaplaceUpperDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) {p : ℝ × EuclideanPoint n}
    (hp : 0 < p.1) :
    ∃ L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n,
      HasFDerivAt (ckCoordinates (cliffordLaplaceUpperDist T α)) L p ∧
        ∀ h, L h = T fun t => fderiv ℝ (cliffordLaplaceUpperKernel α) (p, t) (h, 0) :=
  by
  obtain ⟨M, hM⟩ := exists_weighted_norm_iteratedFDeriv_fderiv_cliffordLaplaceUpperKernel_le hα hρ
    hα0 hαb (k + 1) hp
  rw [ckCoordinates_cliffordLaplaceUpperDist]
  exact hasFDerivAt_apply_slice_of_axis_le hT (contDiff_cliffordLaplaceUpperKernel hα hρ hα0)
    (half_pos hp) hM

/-- **`LT` is `C¹` on `x₀ > 0`** [BDS82, 31.8, p. 257]: its partial derivatives
`T(∂_v (α E₂)(·, x))` are continuous by the weighted estimates one power higher. -/
theorem contDiffOn_ckCoordinates_cliffordLaplaceUpperDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) :
    ContDiffOn ℝ 1 (ckCoordinates (cliffordLaplaceUpperDist T α)) {p | 0 < p.1} :=
  contDiffOn_one_of_axis_le hT (contDiff_cliffordLaplaceUpperKernel hα hρ hα0)
    (isOpen_lt continuous_const continuous_fst)
    (fun _ hq => hasFDerivAt_ckCoordinates_cliffordLaplaceUpperDist hT hα hρ hα0 hαb hq)
    fun _ hq => ⟨_, half_pos hq,
      exists_weighted_norm_iteratedFDeriv_fderiv_cliffordLaplaceUpperKernel_le hα hρ hα0 hαb (k + 1)
        hq⟩

/-! ## `LT` is left monogenic on `x₀ > 0` -/

/-- **`(∂₀ + D)ₓ (α E₂) = 0`**: the first `x`-derivatives of the kernel combine to `0` for every
`t`; `E₂(t, ·)` is monogenic for `t ≠ 0` and `α(0) = 0`. -/
theorem fderiv_cliffordLaplaceUpperKernel_dirac {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α)
    {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0) (p : ℝ × EuclideanPoint n)
    (t : EuclideanPoint n) :
    fderiv ℝ (cliffordLaplaceUpperKernel α) (p, t) (((1 : ℝ), (0 : EuclideanPoint n)), 0) +
      ∑ j, cliffordCoordinateMulι j
        (fderiv ℝ (cliffordLaplaceUpperKernel α) (p, t) (((0 : ℝ), standardBasisVector j), 0)) =
      0 :=
  fderiv_cutoff_kernel_dirac hρ hα0 rfl (contDiff_cliffordLaplaceUpperKernel hα hρ hα0) p
    (fun _ ht => smoothCKMonogenicAt_cliffordExpUpper ht p) t

/-- **`(∂₀ + D) LT = T((∂₀ + D)ₓ (α E₂)) = 0` on `x₀ > 0`** [BDS82, 31.8, p. 257]: for `T`
linear on smooth functions, tempered of order `k`, and commuting with the left multiplications by
`e₁, …, eₙ`, the derivative of `LT` is `T(D_x(α E₂))`, and `(∂₀ + D)ₓ (α E₂) = 0`. -/
theorem smoothCKDirac_cliffordLaplaceUpperDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) :
    ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → smoothCKDirac (cliffordLaplaceUpperDist T α) p = 0 :=
  fun p hp => smoothCKDirac_eq_zero_of_kernel hT hmul
    (contDiff_cliffordLaplaceUpperKernel hα hρ hα0)
    (hasFDerivAt_ckCoordinates_cliffordLaplaceUpperDist hT hα hρ hα0 hαb hp)
    (fderiv_cliffordLaplaceUpperKernel_dirac hα hρ hα0 p)

/-- **The Laplace transform of a tempered distribution is left monogenic on `x₀ > 0`**
[BDS82, 31.8, p. 257]: for `T` linear on smooth functions, tempered of order `k`, and commuting
with the left multiplications by `e₁, …, eₙ`, and `α` a cut-off as in 31.7,
`LT(x) = ⟨T_t, α(t) E₂(t, x)⟩` is `C¹` on `x₀ > 0` with `(∂₀ + D) LT = 0`
(`smoothCKDirac_cliffordLaplaceUpperDist`), so monogenic there
(`smoothCKMonogenicOnNhd_of_contDiffOn_one`); for `n = 0` the cut-off vanishes identically and
`LT` is constant. -/
theorem smoothCKMonogenicOnNhd_cliffordLaplaceUpperDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) :
    SmoothCKMonogenicOnNhd (cliffordLaplaceUpperDist T α) {p | 0 < p.1} := by
  have hD := smoothCKDirac_cliffordLaplaceUpperDist hT hmul hα hρ hα0 hαb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : ckCoordinates (cliffordLaplaceUpperDist T α) = fun _ => T 0 := by
      funext q
      rw [ckCoordinates_cliffordLaplaceUpperDist]
      refine congrArg T (funext fun t => ?_)
      have hαt : α t = 0 := hα0 t (by simp [euclideanNorm, euclideanNormSq, hρ.le])
      simp [cliffordLaplaceUpperKernel, hαt]
    intro p hp
    exact ⟨by rw [hc]; exact contDiffAt_const, hD p hp⟩
  have hU : IsOpen {p : ℝ × EuclideanPoint n | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  exact smoothCKMonogenicOnNhd_of_contDiffOn_one hn hU
    (contDiffOn_ckCoordinates_cliffordLaplaceUpperDist hT hα hρ hα0 hαb) hD

/-! ## The first `x`-derivatives of `α E₁`, lower half-space -/

/-- **`∂₀ E₁ = |t| E₁`** in coordinates. -/
theorem hasDerivAt_cliffordExpLower_fst (t : EuclideanPoint n) (x₀ : ℝ) (x : EuclideanPoint n) :
    HasDerivAt (fun y => 𝔈 (cliffordExpLower t (y, x)))
      (euclideanNorm t • 𝔈 (cliffordExpLower t (x₀, x))) x₀ := by
  simp only [cliffordExpLower_coord_eq, smul_smul]
  have h := (((hasDerivAt_id x₀).neg).const_mul (euclideanNorm t)).neg.exp
  refine (h.smul_const (∑ S, cliffordExpCoeff t x S • cliffordExpLowerCoeffCoord S t)).congr_deriv
    ?_
  congr 1
  simp only [Pi.neg_apply, id]
  ring_nf

/-- **The weighted estimates of `∂₀ (α E₁) = |t| α E₁`** on `x₀ < 0`: for `α` as in
`exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpLower_le` and every `N`,
`(1 + ‖t‖)^N ‖D_t^i (|t| α E₁)(t, x)‖ ≤
C (1 + |x₀|)^N (1 + |x₀|⁻¹)^{N + 1} (1 + ‖x‖)^{N n} e^{−ρ |x₀|}`. -/
theorem exists_weighted_norm_iteratedFDeriv_cutoff_fst_cliffordExpLower_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x₀ : ℝ, x₀ < 0 → ∀ x : EuclideanPoint n, ∀ i ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ i
        (fun t => α t • (euclideanNorm t • 𝔈 (cliffordExpLower t (x₀, x)))) t‖ ≤
        C * (1 + |x₀|) ^ N * (1 + |x₀|⁻¹) ^ (N + 1) * (1 + ‖x‖) ^ (N * n) *
          Real.exp (-(ρ * |x₀|)) := by
  have hb : ∀ S : Finset (Fin n), ContDiffOn ℝ ∞
      (fun t => euclideanNorm t • cliffordExpLowerCoeffCoord S t) {t | t ≠ 0} := fun S =>
    contDiffOn_euclideanNorm.smul (contDiffOn_cliffordExpLowerCoeffCoord S)
  obtain ⟨C, hC0, hC⟩ := exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff_growth hα hρ
    hα0 hαb (b := fun S t => euclideanNorm t • cliffordExpLowerCoeffCoord S t) hb
    (fun S j => exists_norm_iteratedFDerivWithin_euclideanNorm_smul_le
      (contDiffOn_cliffordExpLowerCoeffCoord S) hρ
      (fun j => exists_norm_iteratedFDerivWithin_cliffordExpLowerCoeffCoord_le S j hρ) j) N
  refine ⟨C, hC0, fun x₀ hx₀ x i hi t => ?_⟩
  have hf : (fun t => α t • (euclideanNorm t • 𝔈 (cliffordExpLower t (x₀, x)))) =
      fun t => α t • (Real.exp (-(euclideanNorm t * |x₀|)) •
        ∑ S, cliffordExpCoeff t x S • (euclideanNorm t • cliffordExpLowerCoeffCoord S t)) := by
    funext t
    rw [cliffordExpLower_coord_eq, abs_of_neg hx₀]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    module
  rw [hf]
  exact hC |x₀| (abs_pos.2 hx₀.ne) x i hi t

/-- **`∂ᵢ E₁`** in coordinates: `∂ᵢ E₁(t, x) = e^{|t| x₀} ∑_S H_S(t, x) (±tᵢ) (−A_{S △ {i}}(t))`,
the sign `+` when `i ∈ S △ {i}`. -/
theorem hasDerivAt_cliffordExpLower_update (t : EuclideanPoint n) (x₀ : ℝ)
    (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun s => 𝔈 (cliffordExpLower t (x₀, Function.update x i s)))
      (Real.exp (-(euclideanNorm t * -x₀)) • ∑ S, cliffordExpCoeff t x S •
        (((if i ∈ symmDiff S {i} then 1 else -1) * t i) •
          cliffordExpLowerCoeffCoord (symmDiff S {i}) t)) (x i) := by
  simp only [cliffordExpLower_coord_eq]
  have h : HasDerivAt (fun s => ∑ S, cliffordExpCoeff t (Function.update x i s) S •
      cliffordExpLowerCoeffCoord S t)
      (∑ S, ((if i ∈ S then 1 else -1) * t i * cliffordExpCoeff t x (symmDiff S {i})) •
        cliffordExpLowerCoeffCoord S t) (x i) :=
    HasDerivAt.fun_sum fun S _ => (hasDerivAt_cliffordExpCoeff_update t x S i).smul_const _
  refine (h.const_smul (Real.exp (-(euclideanNorm t * -x₀)))).congr_deriv ?_
  congr 1
  refine Fintype.sum_bijective (fun S => symmDiff S {i}) (symmDiff_left_involutive {i}).bijective
    _ _ fun S => ?_
  simp only [symmDiff_symmDiff_cancel_right, smul_smul]
  ring_nf

/-- **The weighted estimates of `∂ᵢ (α E₁)`** on `x₀ < 0`: for `α` as in
`exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpLower_le`, every `i` and `N`,
`(1 + ‖t‖)^N ‖D_t^j (α ∂ᵢ E₁)(t, x)‖ ≤
C (1 + |x₀|)^N (1 + |x₀|⁻¹)^{N + 1} (1 + ‖x‖)^{N n} e^{−ρ |x₀|}`. -/
theorem exists_weighted_norm_iteratedFDeriv_cutoff_update_cliffordExpLower_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) (i : Fin n) (N : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x₀ : ℝ, x₀ < 0 → ∀ x : EuclideanPoint n, ∀ j ≤ N, ∀ t : EuclideanPoint n,
      (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ j (fun t => α t •
        deriv (fun s => 𝔈 (cliffordExpLower t (x₀, Function.update x i s))) (x i)) t‖ ≤
        C * (1 + |x₀|) ^ N * (1 + |x₀|⁻¹) ^ (N + 1) * (1 + ‖x‖) ^ (N * n) *
          Real.exp (-(ρ * |x₀|)) := by
  set σ : Finset (Fin n) → ℝ := fun S => if i ∈ symmDiff S {i} then 1 else -1
  have hgi : ContDiffOn ℝ ∞ (fun t : EuclideanPoint n => t i) {t | t ≠ 0} :=
    (contDiff_apply ℝ (fun _ => ℝ) i).contDiffOn
  have hb : ∀ S : Finset (Fin n), ContDiffOn ℝ ∞
      (fun t => (σ S * t i) • cliffordExpLowerCoeffCoord (symmDiff S {i}) t) {t | t ≠ 0} :=
    fun S => (contDiffOn_const.mul hgi).smul (contDiffOn_cliffordExpLowerCoeffCoord _)
  have hgrowth : ∀ (S : Finset (Fin n)) (j : ℕ), ∃ B, 0 ≤ B ∧ ∀ t : EuclideanPoint n,
      ρ ≤ euclideanNorm t → ‖iteratedFDerivWithin ℝ j
        (fun t => (σ S * t i) • cliffordExpLowerCoeffCoord (symmDiff S {i}) t) {t | t ≠ 0} t‖ ≤
        B * (1 + euclideanNorm t) := fun S j =>
    exists_norm_iteratedFDerivWithin_smul_le_of_homogeneous_one
      (contDiffOn_const.mul hgi)
      (fun c _ t => by simp only [Pi.smul_apply, smul_eq_mul, zpow_one]; ring)
      (fun t => by
        have hσ : |σ S| = 1 := by simp only [σ]; split_ifs <;> simp
        rw [abs_mul, hσ, one_mul]
        calc |t i| = ‖t i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖t‖ := norm_le_pi_norm t i
          _ ≤ euclideanNorm t := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s => by
              rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
              exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun s => t s ^ 2)
                (fun _ _ => sq_nonneg _) (Finset.mem_univ s)))
      (contDiffOn_cliffordExpLowerCoeffCoord _) hρ
      (fun j => exists_norm_iteratedFDerivWithin_cliffordExpLowerCoeffCoord_le _ j hρ) j
  obtain ⟨C, hC0, hC⟩ := exists_weighted_norm_iteratedFDeriv_cutoff_le_of_coeff_growth hα hρ
    hα0 hαb (b := fun S t => (σ S * t i) • cliffordExpLowerCoeffCoord (symmDiff S {i}) t) hb
    hgrowth N
  refine ⟨C, hC0, fun x₀ hx₀ x j hj t => ?_⟩
  have hf : (fun t => α t •
      deriv (fun s => 𝔈 (cliffordExpLower t (x₀, Function.update x i s))) (x i)) =
      fun t => α t • (Real.exp (-(euclideanNorm t * |x₀|)) •
        ∑ S, cliffordExpCoeff t x S •
          ((σ S * t i) • cliffordExpLowerCoeffCoord (symmDiff S {i}) t)) := by
    funext t
    rw [(hasDerivAt_cliffordExpLower_update t x₀ x i).deriv, abs_of_neg hx₀]
  rw [hf]
  exact hC |x₀| (abs_pos.2 hx₀.ne) x j hj t

/-! ## The lower half-space: `LT` on `x₀ < 0` -/

/-- The cut-off kernel `(x, t) ↦ α(t) E₁(t, x)` in coordinates, on `ℝ^{n+1} × ℝⁿ`. -/
def cliffordLaplaceLowerKernel (α : EuclideanPoint n → ℝ) :
    (ℝ × EuclideanPoint n) × EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun z => α z.2 • 𝔈 (cliffordExpLower z.2 z.1)

/-- **`α E₁` is jointly smooth** in `(x, t)`: `E₁` is smooth off `t = 0` and `α` vanishes near
`t = 0`. -/
theorem contDiff_cliffordLaplaceLowerKernel {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α)
    {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0) :
    ContDiff ℝ ∞ (cliffordLaplaceLowerKernel α) :=
  contDiff_cutoff_smul_kernel (E := fun t p => 𝔈 (cliffordExpLower t p)) contDiffOn_cliffordExpLower hα hρ hα0

/-- **`∂₀ (α E₁) = |t| α E₁`** as the derivative of the kernel along `((1, 0), 0)`. -/
theorem fderiv_cliffordLaplaceLowerKernel_fst {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α)
    {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0) (q : ℝ × EuclideanPoint n)
    (t : EuclideanPoint n) :
    fderiv ℝ (cliffordLaplaceLowerKernel α) (q, t) (((1 : ℝ), (0 : EuclideanPoint n)), 0) =
      α t • (euclideanNorm t • 𝔈 (cliffordExpLower t q)) :=
  fderiv_cutoff_smul_kernel_fst (E := fun t p => 𝔈 (cliffordExpLower t p))
    (contDiff_cliffordLaplaceLowerKernel hα hρ hα0) q t
    (hasDerivAt_cliffordExpLower_fst t q.1 q.2)

/-- **`∂ᵢ (α E₁) = α ∂ᵢ E₁`** as the derivative of the kernel along `((0, eᵢ), 0)`. -/
theorem fderiv_cliffordLaplaceLowerKernel_update {α : EuclideanPoint n → ℝ}
    (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (q : ℝ × EuclideanPoint n) (t : EuclideanPoint n) (i : Fin n) :
    fderiv ℝ (cliffordLaplaceLowerKernel α) (q, t) (((0 : ℝ), standardBasisVector i), 0) =
      α t • deriv (fun s => 𝔈 (cliffordExpLower t (q.1, Function.update q.2 i s))) (q.2 i) :=
  fderiv_cutoff_smul_kernel_update (E := fun t p => 𝔈 (cliffordExpLower t p))
    (contDiff_cliffordLaplaceLowerKernel hα hρ hα0) q t i
    (hasDerivAt_cliffordExpLower_update t q.1 q.2 i).differentiableAt

/-- The weight factor of the lower half-space is bounded for `y` within `|x₀|/2` of `x`,
`x₀ < 0`: `exists_weight_factor_le` at `(−x₀, x)`. -/
theorem exists_weight_factor_le_of_neg {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : p.1 < 0) :
    ∃ K, 0 ≤ K ∧ ∀ q : ℝ × EuclideanPoint n, dist q p < -p.1 / 2 → q.1 < 0 ∧
      (1 + |q.1|) ^ N * (1 + |q.1|⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
        Real.exp (-(ρ * |q.1|)) ≤ K := by
  obtain ⟨K, hK0, hK⟩ := exists_weight_factor_le hρ N (p := (-p.1, p.2)) (by simpa using hp)
  refine ⟨K, hK0, fun q hq => ?_⟩
  have hd : dist ((-q.1, q.2) : ℝ × EuclideanPoint n) (-p.1, p.2) = dist q p := by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    congr 1
    rw [← abs_neg]
    ring_nf
  obtain ⟨hq0, hqK⟩ := hK (-q.1, q.2) (by rw [hd]; exact hq)
  have hq0' : q.1 < 0 := by simpa using hq0
  refine ⟨hq0', ?_⟩
  rw [abs_of_neg hq0']
  exact hqK

/-- **The weighted estimates of the first `x`-derivatives of `α E₁`, uniformly near `x`**
[BDS82, 31.7–31.8, pp. 256–257]: for `x₀ < 0` and every `N` there is `M` with
`(1 + ‖t‖)^N ‖D_t^j ∂_v (α E₁)(t, y)‖ ≤ M` for `v` among `(1, 0)`, `(0, eᵢ)`, `j ≤ N`, `t ∈ ℝⁿ`
and `y` within `|x₀|/2` of `x`; from the estimates of `∂₀ (α E₁)` and `α ∂ᵢ E₁`. -/
theorem exists_weighted_norm_iteratedFDeriv_fderiv_cliffordLaplaceLowerKernel_le
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) (N : ℕ) {p : ℝ × EuclideanPoint n}
    (hp : p.1 < 0) :
    ∃ M, ∀ q : ℝ × EuclideanPoint n, dist q p < -p.1 / 2 → ∀ o : Option (Fin n), ∀ j ≤ N,
      ∀ t : EuclideanPoint n, (1 + ‖t‖) ^ N * ‖iteratedFDeriv ℝ j
        (fun t => fderiv ℝ (cliffordLaplaceLowerKernel α) (q, t) (ckAxisDirection o, 0)) t‖ ≤
          M := by
  obtain ⟨C₀, hC₀0, hC₀⟩ :=
    exists_weighted_norm_iteratedFDeriv_cutoff_fst_cliffordExpLower_le hα hρ hα0 hαb N
  choose Ci hCi0 hCi using fun i : Fin n =>
    exists_weighted_norm_iteratedFDeriv_cutoff_update_cliffordExpLower_le hα hρ hα0 hαb i N
  obtain ⟨K, hK0, hK⟩ := exists_weight_factor_le_of_neg hρ N hp
  have hsum : 0 ≤ ∑ i, Ci i := Finset.sum_nonneg fun i _ => hCi0 i
  refine ⟨(C₀ + ∑ i, Ci i) * K, fun q hq o j hj t => ?_⟩
  obtain ⟨hq0, hqK⟩ := hK q hq
  cases o with
  | none =>
    have hf : (fun t => fderiv ℝ (cliffordLaplaceLowerKernel α) (q, t) (ckAxisDirection none, 0)) =
        fun t => α t • (euclideanNorm t • 𝔈 (cliffordExpLower t (q.1, q.2))) := by
      funext t
      exact fderiv_cliffordLaplaceLowerKernel_fst hα hρ hα0 q t
    rw [hf]
    calc _ ≤ C₀ * (1 + |q.1|) ^ N * (1 + |q.1|⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
          Real.exp (-(ρ * |q.1|)) := hC₀ q.1 hq0 q.2 j hj t
      _ = C₀ * ((1 + |q.1|) ^ N * (1 + |q.1|⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
          Real.exp (-(ρ * |q.1|))) := by ring
      _ ≤ C₀ * K := by gcongr
      _ ≤ (C₀ + ∑ i, Ci i) * K := by gcongr; linarith
  | some i =>
    have hf : (fun t =>
        fderiv ℝ (cliffordLaplaceLowerKernel α) (q, t) (ckAxisDirection (some i), 0)) =
        fun t => α t • deriv (fun s => 𝔈 (cliffordExpLower t (q.1, Function.update q.2 i s)))
          (q.2 i) := by
      funext t
      exact fderiv_cliffordLaplaceLowerKernel_update hα hρ hα0 q t i
    rw [hf]
    calc _ ≤ Ci i * (1 + |q.1|) ^ N * (1 + |q.1|⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
          Real.exp (-(ρ * |q.1|)) := hCi i q.1 hq0 q.2 j hj t
      _ = Ci i * ((1 + |q.1|) ^ N * (1 + |q.1|⁻¹) ^ (N + 1) * (1 + ‖q.2‖) ^ (N * n) *
          Real.exp (-(ρ * |q.1|))) := by ring
      _ ≤ Ci i * K := by gcongr; exact hCi0 i
      _ ≤ (C₀ + ∑ i, Ci i) * K := by
          gcongr
          have := Finset.single_le_sum (f := Ci) (fun i _ => hCi0 i) (Finset.mem_univ i)
          linarith

/-! ## `LT` is `C¹` on `x₀ < 0` -/

theorem ckCoordinates_cliffordLaplaceLowerDist
    (T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n)
    (α : EuclideanPoint n → ℝ) :
    ckCoordinates (cliffordLaplaceLowerDist T α) =
      fun q => T fun t => cliffordLaplaceLowerKernel α (q, t) := by
  funext q
  simp only [ckCoordinates, cliffordLaplaceLowerDist, LinearEquiv.apply_symm_apply]
  rfl

/-- **`LT` is differentiable on `x₀ < 0`, with derivative `T(D_x(α E₁))`** [BDS82, 31.8, p. 257]:
for `T` tempered of order `k` and `α` a cut-off as in 31.7, at `x₀ < 0` the coordinates of `LT`
have the derivative `h ↦ T(D_x(α E₁)(·, x) h)`. -/
theorem hasFDerivAt_ckCoordinates_cliffordLaplaceLowerDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) {p : ℝ × EuclideanPoint n}
    (hp : p.1 < 0) :
    ∃ L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n,
      HasFDerivAt (ckCoordinates (cliffordLaplaceLowerDist T α)) L p ∧
        ∀ h, L h = T fun t => fderiv ℝ (cliffordLaplaceLowerKernel α) (p, t) (h, 0) :=
  by
  obtain ⟨M, hM⟩ := exists_weighted_norm_iteratedFDeriv_fderiv_cliffordLaplaceLowerKernel_le hα hρ
    hα0 hαb (k + 1) hp
  rw [ckCoordinates_cliffordLaplaceLowerDist]
  exact hasFDerivAt_apply_slice_of_axis_le hT (contDiff_cliffordLaplaceLowerKernel hα hρ hα0)
    (half_pos (neg_pos.2 hp)) hM

/-- **`LT` is `C¹` on `x₀ < 0`** [BDS82, 31.8, p. 257]: its partial derivatives
`T(∂_v (α E₁)(·, x))` are continuous by the weighted estimates one power higher. -/
theorem contDiffOn_ckCoordinates_cliffordLaplaceLowerDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) :
    ContDiffOn ℝ 1 (ckCoordinates (cliffordLaplaceLowerDist T α)) {p | p.1 < 0} :=
  contDiffOn_one_of_axis_le hT (contDiff_cliffordLaplaceLowerKernel hα hρ hα0)
    (isOpen_lt continuous_fst continuous_const)
    (fun _ hq => hasFDerivAt_ckCoordinates_cliffordLaplaceLowerDist hT hα hρ hα0 hαb hq)
    fun _ hq => ⟨_, half_pos (neg_pos.2 hq),
      exists_weighted_norm_iteratedFDeriv_fderiv_cliffordLaplaceLowerKernel_le hα hρ hα0 hαb (k + 1)
        hq⟩

/-! ## `LT` is left monogenic on `x₀ < 0` -/

/-- **`(∂₀ + D)ₓ (α E₁) = 0`**: the first `x`-derivatives of the kernel combine to `0` for every
`t`; `E₁(t, ·)` is monogenic for `t ≠ 0` and `α(0) = 0`. -/
theorem fderiv_cliffordLaplaceLowerKernel_dirac {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α)
    {ρ : ℝ} (hρ : 0 < ρ) (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0) (p : ℝ × EuclideanPoint n)
    (t : EuclideanPoint n) :
    fderiv ℝ (cliffordLaplaceLowerKernel α) (p, t) (((1 : ℝ), (0 : EuclideanPoint n)), 0) +
      ∑ j, cliffordCoordinateMulι j
        (fderiv ℝ (cliffordLaplaceLowerKernel α) (p, t) (((0 : ℝ), standardBasisVector j), 0)) =
      0 :=
  fderiv_cutoff_kernel_dirac hρ hα0 rfl (contDiff_cliffordLaplaceLowerKernel hα hρ hα0) p
    (fun _ ht => smoothCKMonogenicAt_cliffordExpLower ht p) t

/-- **`(∂₀ + D) LT = T((∂₀ + D)ₓ (α E₁)) = 0` on `x₀ < 0`** [BDS82, 31.8, p. 257]: for `T`
linear on smooth functions, tempered of order `k`, and commuting with the left multiplications by
`e₁, …, eₙ`, the derivative of `LT` is `T(D_x(α E₁))`, and `(∂₀ + D)ₓ (α E₁) = 0`. -/
theorem smoothCKDirac_cliffordLaplaceLowerDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) :
    ∀ p : ℝ × EuclideanPoint n, p.1 < 0 → smoothCKDirac (cliffordLaplaceLowerDist T α) p = 0 :=
  fun p hp => smoothCKDirac_eq_zero_of_kernel hT hmul
    (contDiff_cliffordLaplaceLowerKernel hα hρ hα0)
    (hasFDerivAt_ckCoordinates_cliffordLaplaceLowerDist hT hα hρ hα0 hαb hp)
    (fderiv_cliffordLaplaceLowerKernel_dirac hα hρ hα0 p)

/-- **The Laplace transform of a tempered distribution is left monogenic on `x₀ < 0`**
[BDS82, 31.8, p. 257]: for `T` linear on smooth functions, tempered of order `k`, and commuting
with the left multiplications by `e₁, …, eₙ`, and `α` a cut-off as in 31.7,
`LT(x) = ⟨T_t, α(t) E₁(t, x)⟩` is `C¹` on `x₀ < 0` with `(∂₀ + D) LT = 0`
(`smoothCKDirac_cliffordLaplaceLowerDist`), so monogenic there
(`smoothCKMonogenicOnNhd_of_contDiffOn_one`); for `n = 0` the cut-off vanishes identically and
`LT` is constant. -/
theorem smoothCKMonogenicOnNhd_cliffordLaplaceLowerDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    (hmul : ∀ (j : Fin n) (w : EuclideanPoint n → EuclideanCliffordCoordinates n),
      ContDiff ℝ ∞ w →
        T (fun t => cliffordCoordinateMulι j (w t)) = cliffordCoordinateMulι j (T w))
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanNorm t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A) :
    SmoothCKMonogenicOnNhd (cliffordLaplaceLowerDist T α) {p | p.1 < 0} := by
  have hD := smoothCKDirac_cliffordLaplaceLowerDist hT hmul hα hρ hα0 hαb
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hc : ckCoordinates (cliffordLaplaceLowerDist T α) = fun _ => T 0 := by
      funext q
      rw [ckCoordinates_cliffordLaplaceLowerDist]
      refine congrArg T (funext fun t => ?_)
      have hαt : α t = 0 := hα0 t (by simp [euclideanNorm, euclideanNormSq, hρ.le])
      simp [cliffordLaplaceLowerKernel, hαt]
    intro p hp
    exact ⟨by rw [hc]; exact contDiffAt_const, hD p hp⟩
  have hU : IsOpen {p : ℝ × EuclideanPoint n | p.1 < 0} := isOpen_lt continuous_fst continuous_const
  exact smoothCKMonogenicOnNhd_of_contDiffOn_one hn hU
    (contDiffOn_ckCoordinates_cliffordLaplaceLowerDist hT hα hρ hα0 hαb) hD

end CliffordAnalysis
