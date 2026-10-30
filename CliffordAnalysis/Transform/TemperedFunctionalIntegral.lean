/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceDistributionMonogenic
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Integrals under a tempered functional

[BDS82, 31.11, p. 258]: the proof of Theorem 31.11 opens with
`∫ φ(x) LT(x + x₀) dx = ⟨T_t, ∫ φ(x) B_ε(t, x) e^{−|t| x₀} dx⟩`, obtained by approximating the
integral by Riemann sums which converge in `S_(1)(ℝᵐ; A)` with all their `t`-derivatives. Here
the same interchange is proved for a tempered functional of finite order, through the
Hahn–Banach theorem instead of Riemann sums:

* `hasFDerivAt_integral_smul_slice`, `iteratedFDeriv_integral_smul_slice`,
  `contDiff_iteratedFDeriv_prodMk_right`, `contDiff_integral_smul_slice` — for `φ` continuous with
  compact support and `G` smooth on `P × Q`, `D_t^j ∫ φ(x) G(x, t) dx = ∫ φ(x) D_t^j G(x, t) dx`,
  and the integral is smooth in `t`;
* `eventually_weighted_norm_iteratedFDeriv_sub_le` — under the weighted bounds one power higher,
  `(1 + ‖t‖)^k ‖D_t^i G(q, t) − D_t^i G(p, t)‖ → 0` as `q → p`, uniformly in `t`;
* `WeightedJet`, `weightedJet`, `weightedJetBCF`, `norm_weightedJet_apply`,
  `norm_weightedJet_le_iff`, `continuous_weightedJet`, `eq_of_weightedJet_eq`, `weightedJet_add`,
  `weightedJet_smul`, `weightedJet_zero`, `weightedJetSubspace` — the weighted jets
  `t ↦ ((1 + ‖t‖)^k D^i w(t))_{i ≤ k}` as bounded continuous functions, a Banach space whose norm
  is the weighted seminorm of the tempered estimate;
* `IsTemperedFunctional.exists_clm_weightedJet` — **a tempered functional is a continuous linear
  map on the weighted jets** (Hahn–Banach): `Λ(jet w) = T w`;
* `IsTemperedFunctional.apply_integral_smul_slice` — **Fubini under a tempered functional**:
  `T(∫ φ(x) G(x, ·) dx) = ∫ φ(x) T(G(x, ·)) dx`, the jets of `G(x, ·)` being continuous in `x`
  and integrable as functions into the Banach space;
* `integral_smul_cliffordLaplaceUpperDist`, `integral_smul_cliffordLaplaceLowerDist` — **the first
  identity of the proof of 31.11**: `∫ φ(x) LT(x₀, x) dx = ⟨T_t, α(t) ∫ φ(x) E₂(t, (x₀, x)) dx⟩`
  on `x₀ > 0`, with `E₁` on `x₀ < 0`.

## Deviations from the source

* `T` is a tempered functional of finite order with values in `ℝ^ι` (`IsTemperedFunctional`; the
  step from the topology of `S` is not formalized, as in
  `Transform/LaplaceDistribution.lean`). The interchange of `T` with the integral goes through
  a Hahn–Banach extension of `T` to the Banach space of bounded weighted jets and the Bochner
  integral there, rather than through Riemann sums converging in `S`.
* `φ` is real-valued, continuous with compact support, rather than in `S_(1)(ℝᵐ; A)`; a
  Clifford-valued `φ` on the left needs `T` to commute with left multiplications, which is not
  used here. The kernel is `α E₂` with the cut-off `α` of 31.8 rather than the source's
  `B_ε e^{−|t| x₀}`, and `x₀ < 0` is stated for `LT(x₀, x)` rather than `LT(x − x₀)`.
* The rest of 31.11, the limit `x₀ → 0+` in `S*` and `BV LT = FT`, needs the Fourier transform of
  `φ` to be rapidly decreasing with its derivatives and is not formalized here; for functions it
  is `tendsto_integral_mul_cliffordLaplace_jump`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff BoundedContinuousFunction

namespace CliffordAnalysis

/-! ## Derivatives in `t` of `∫ φ(x) G(x, t) dx` -/

section Parametric

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {φ : P → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ)
include hφ hφc

/-- **Differentiation under the integral sign in `t`**: for `φ` continuous with compact support
and `G` smooth on `P × Q`, `D_t ∫ φ(x) G(x, t) dx = ∫ φ(x) D_t G(x, t) dx`. -/
theorem hasFDerivAt_integral_smul_slice {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : P × Q → W} (hG : ContDiff ℝ ∞ G) (t₀ : Q) :
    HasFDerivAt (fun t => ∫ x, φ x • G (x, t) ∂μ)
      (∫ x, φ x • (fderiv ℝ G (x, t₀)).comp (ContinuousLinearMap.inr ℝ P Q) ∂μ) t₀ := by
  have hc : Continuous fun q : P × Q => (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ P Q) :=
    (hG.continuous_fderiv (by simp)).clm_comp continuous_const
  obtain ⟨B, hB⟩ := (hφc.isCompact.prod (isCompact_closedBall t₀ 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hB0 : ∀ x t, t ∈ Metric.closedBall t₀ 1 →
      ‖φ x • (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inr ℝ P Q)‖ ≤ |B| * ‖φ x‖ := by
    intro x t ht
    by_cases hx : x ∈ tsupport φ
    · rw [norm_smul, mul_comm]
      gcongr
      exact (hB (x, t) ⟨hx, ht⟩).trans (le_abs_self B)
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_smul, norm_zero, norm_zero, mul_zero]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun t x => φ x • (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inr ℝ P Q))
    (bound := fun x => |B| * ‖φ x‖) (Metric.closedBall_mem_nhds t₀ one_pos)
    (Eventually.of_forall fun t =>
      (hφ.smul (hG.continuous.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable)
    ((hφ.smul (hG.continuous.comp
      (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      (hφc.smul_right))
    (hφ.smul (hc.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun x t ht => hB0 x t ht)
    ((continuous_const.mul hφ.norm).integrable_of_hasCompactSupport hφc.norm.mul_left)
    (Eventually.of_forall fun x t _ => (hasFDerivAt_slice_right hG x t).const_smul (φ x))

/-- **Iterated derivatives in `t` under the integral sign**: for `φ` continuous with compact
support and `G` smooth on `P × Q`, `D_t^j ∫ φ(x) G(x, t) dx = ∫ φ(x) D_t^j G(x, t) dx`. -/
theorem iteratedFDeriv_integral_smul_slice (j : ℕ) :
    ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {G : P × Q → W},
      ContDiff ℝ ∞ G → ∀ t : Q,
        iteratedFDeriv ℝ j (fun t => ∫ x, φ x • G (x, t) ∂μ) t =
          ∫ x, φ x • iteratedFDeriv ℝ j (fun t => G (x, t)) t ∂μ := by
  induction j with
  | zero =>
    intro W _ _ _ G hG t
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    have h := ((continuousMultilinearCurryFin0 ℝ Q W).symm.toLinearIsometry).integral_comp_comm
      (μ := μ) (fun x => φ x • G (x, t))
    refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
    simp
  | succ j ih =>
    intro W _ _ _ G hG t
    have hfd : (fun t => fderiv ℝ (fun t => ∫ x, φ x • G (x, t) ∂μ) t) =
        fun t => ∫ x, φ x • (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inr ℝ P Q) ∂μ :=
      funext fun t => (hasFDerivAt_integral_smul_slice μ hφ hφc hG t).fderiv
    have hG' : ContDiff ℝ ∞ fun q : P × Q => (fderiv ℝ G q).comp (ContinuousLinearMap.inr ℝ P Q) :=
      (hG.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hfd, ih hG' t]
    have hcomm := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      ((continuousMultilinearCurryRightEquiv' ℝ j Q W).symm.toLinearIsometry :
        (Q [×j]→L[ℝ] Q →L[ℝ] W) →ₗᵢ[ℝ] (Q [×j.succ]→L[ℝ] W))
      (fun x => φ x • iteratedFDeriv ℝ j
        (fun t => (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inr ℝ P Q)) t)
    refine (Eq.trans (by exact hcomm.symm) ?_)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hs : (fun y => fderiv ℝ (fun t => G (x, t)) y) =
        fun t => (fderiv ℝ G (x, t)).comp (ContinuousLinearMap.inr ℝ P Q) :=
      funext fun y => (hasFDerivAt_slice_right hG x y).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hs, map_smul]
    rfl

omit [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] [FiniteDimensional ℝ Q] hφ hφc in
/-- The derivatives of `t ↦ G(p, t)` at `t` are jointly smooth in `(p, t)`. -/
theorem contDiff_iteratedFDeriv_prodMk_right {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : P × Q → W} (hG : ContDiff ℝ ∞ G) (i : ℕ) :
    ContDiff ℝ ∞ fun q : P × Q => iteratedFDeriv ℝ i (fun t => G (q.1, t)) q.2 := by
  let L : (P × Q [×i]→L[ℝ] W) →L[ℝ] (Q [×i]→L[ℝ] W) := LinearMap.mkContinuous
    { toFun := fun f => f.compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ P Q
      map_add' := fun f g => by ext; simp
      map_smul' := fun c f => by ext; simp }
    (∏ _ : Fin i, ‖ContinuousLinearMap.inr ℝ P Q‖) fun f => by
      rw [mul_comm]; exact f.norm_compContinuousLinearMap_le _
  have h : (fun q : P × Q => iteratedFDeriv ℝ i (fun t => G (q.1, t)) q.2) =
      fun q => L (iteratedFDeriv ℝ i G q) := by
    funext q
    rw [iteratedFDeriv_prodMk_right_eq hG]
    rfl
  rw [h]
  exact L.contDiff.comp (hG.iteratedFDeriv_right (m := ∞) (by simp))

/-- **`t ↦ ∫ φ(x) G(x, t) dx` is smooth** for `φ` continuous with compact support and `G` smooth
on `P × Q`. -/
theorem contDiff_integral_smul_slice {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {G : P × Q → W} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ fun t => ∫ x, φ x • G (x, t) ∂μ := by
  refine contDiff_infty.2 fun m => contDiff_of_differentiable_iteratedFDeriv fun j _ => ?_
  have h : iteratedFDeriv ℝ j (fun t => ∫ x, φ x • G (x, t) ∂μ) = fun t =>
      ∫ x, φ x • (fun q : P × Q => iteratedFDeriv ℝ j (fun t => G (q.1, t)) q.2) (x, t) ∂μ :=
    funext fun t => iteratedFDeriv_integral_smul_slice μ hφ hφc j hG t
  rw [h]
  exact fun t => (hasFDerivAt_integral_smul_slice μ hφ hφc
    (contDiff_iteratedFDeriv_prodMk_right hG j) t).differentiableAt

end Parametric

/-! ## The weighted jets -/

section Jets

variable {P Q W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The weighted derivatives depend continuously on the parameter**: for `G` smooth on `P × Q`
with `(1 + ‖t‖)^{k+1} ‖D_t^j G(q, t)‖ ≤ M` for `q` near `p`, `j ≤ k`, the differences
`(1 + ‖t‖)^k ‖D_t^i G(q, t) − D_t^i G(p, t)‖`, `i ≤ k`, are eventually `≤ η` uniformly in `t`:
uniform continuity on `‖t‖ ≤ L`, the extra power of `1 + ‖t‖` on the tail. -/
theorem eventually_weighted_norm_iteratedFDeriv_sub_le {G : P × Q → W} (hG : ContDiff ℝ ∞ G)
    (p : P) {k : ℕ} {r M : ℝ} (hr : 0 < r)
    (hdecay : ∀ q : P, dist q p < r → ∀ j ≤ k, ∀ t : Q,
      (1 + ‖t‖) ^ (k + 1) * ‖iteratedFDeriv ℝ j (fun t => G (q, t)) t‖ ≤ M) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ q in 𝓝 p, ∀ i ≤ k, ∀ t : Q, (1 + ‖t‖) ^ k *
      ‖iteratedFDeriv ℝ i (fun t => G (q, t)) t - iteratedFDeriv ℝ i (fun t => G (p, t)) t‖ ≤
        η := by
  have hM : 0 ≤ M := by
    have := hdecay p (by simpa using hr) 0 (Nat.zero_le _) 0
    exact (mul_nonneg (by positivity) (norm_nonneg _)).trans this
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (i : ℕ) → P × Q → (Q [×i]→L[ℝ] W), Ψ = fun i q =>
      iteratedFDeriv ℝ i (fun t => G (q.1, t)) q.2 := ⟨_, rfl⟩
  have hΨc : ∀ i, Continuous (Ψ i) := fun i =>
    hΨ ▸ continuous_iteratedFDeriv_prodMk_right hG i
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
  filter_upwards [hall, Metric.ball_mem_nhds p hr] with q hδp hqr i hi t
  have hpos : 0 < (1 + ‖t‖) ^ k := by positivity
  have hint : ‖iteratedFDeriv ℝ i (fun t => G (q, t)) t -
      iteratedFDeriv ℝ i (fun t => G (p, t)) t‖ ≤ η / (1 + ‖t‖) ^ k := by
    by_cases htL : ‖t‖ ≤ L
    · have hclose : dist (Ψ i (p, t)) (Ψ i (q, t)) < η' :=
        hδp i (Finset.mem_range.2 (by omega)) ⟨t, by rwa [mem_closedBall_zero_iff]⟩
      simp only [hΨ] at hclose
      rw [dist_comm, dist_eq_norm] at hclose
      have hk : (1 + ‖t‖) ^ k ≤ (1 + L) ^ k := by gcongr
      calc _ ≤ η' := hclose.le
        _ = η / (1 + L) ^ k := rfl
        _ ≤ η / (1 + ‖t‖) ^ k := by gcongr
    · push Not at htL
      have h1 := hdecay q hqr i hi t
      have h2 := hdecay p (by simpa using hr) i hi t
      have hpos1 : 0 < (1 + ‖t‖) ^ (k + 1) := by positivity
      have hb1 : ‖iteratedFDeriv ℝ i (fun t => G (q, t)) t‖ ≤ M / (1 + ‖t‖) ^ (k + 1) := by
        rw [le_div_iff₀ hpos1, mul_comm]; exact h1
      have hb2 : ‖iteratedFDeriv ℝ i (fun t => G (p, t)) t‖ ≤ M / (1 + ‖t‖) ^ (k + 1) := by
        rw [le_div_iff₀ hpos1, mul_comm]; exact h2
      have hLt : 2 * M ≤ η * (1 + ‖t‖) := by
        have : 2 * M = η * L := by simp only [L]; field_simp
        rw [this]
        gcongr
        linarith
      calc _ ≤ M / (1 + ‖t‖) ^ (k + 1) + M / (1 + ‖t‖) ^ (k + 1) :=
            (norm_sub_le _ _).trans (add_le_add hb1 hb2)
        _ = 2 * M / (1 + ‖t‖) ^ (k + 1) := by ring
        _ ≤ η * (1 + ‖t‖) / (1 + ‖t‖) ^ (k + 1) := by gcongr
        _ = η / (1 + ‖t‖) ^ k := by
            rw [pow_succ]
            field_simp
  calc _ ≤ (1 + ‖t‖) ^ k * (η / (1 + ‖t‖) ^ k) := by gcongr
    _ = η := by field_simp

variable (Q W) in
/-- The jets of order `≤ k` with values in `W`, as a normed space: `Π_{i ≤ k} L^i(Q; W)`. A
`def` with its own instances, so that its subspaces of bounded continuous functions find their
norms. -/
def WeightedJet (k : ℕ) : Type :=
  ∀ i : Fin (k + 1), ContinuousMultilinearMap ℝ (fun _ : Fin i.val => Q) W

instance (k : ℕ) : NormedAddCommGroup (WeightedJet Q W k) :=
  inferInstanceAs (NormedAddCommGroup
    (∀ i : Fin (k + 1), ContinuousMultilinearMap ℝ (fun _ : Fin i.val => Q) W))

instance (k : ℕ) : NormedSpace ℝ (WeightedJet Q W k) :=
  inferInstanceAs (NormedSpace ℝ
    (∀ i : Fin (k + 1), ContinuousMultilinearMap ℝ (fun _ : Fin i.val => Q) W))

omit [FiniteDimensional ℝ Q] in
theorem WeightedJet.norm_le_iff {k : ℕ} (x : WeightedJet Q W k) {M : ℝ} (hM : 0 ≤ M) :
    ‖x‖ ≤ M ↔ ∀ i, ‖x i‖ ≤ M :=
  pi_norm_le_iff_of_nonneg (G := fun i : Fin (k + 1) =>
    ContinuousMultilinearMap ℝ (fun _ : Fin i.val => Q) W) (x := x) hM

omit [FiniteDimensional ℝ Q] in
theorem WeightedJet.norm_apply_le {k : ℕ} (x : WeightedJet Q W k) (i : Fin (k + 1)) :
    ‖x i‖ ≤ ‖x‖ :=
  norm_le_pi_norm (G := fun i : Fin (k + 1) =>
    ContinuousMultilinearMap ℝ (fun _ : Fin i.val => Q) W) x i

/-- **The weighted jet** `t ↦ ((1 + ‖t‖)^k D^i w(t))_{i ≤ k}` of `w`. -/
def weightedJet (k : ℕ) (w : Q → W) (t : Q) : WeightedJet Q W k :=
  fun i => (1 + ‖t‖) ^ k • iteratedFDeriv ℝ i w t

omit [FiniteDimensional ℝ Q] in
theorem norm_weightedJet_apply (k : ℕ) (w : Q → W) (t : Q) (i : Fin (k + 1)) :
    ‖weightedJet k w t i‖ = (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ := by
  rw [weightedJet, norm_smul, Real.norm_of_nonneg (by positivity)]

omit [FiniteDimensional ℝ Q] in
theorem norm_weightedJet_le_iff (k : ℕ) (w : Q → W) (t : Q) {M : ℝ} (hM : 0 ≤ M) :
    ‖weightedJet k w t‖ ≤ M ↔ ∀ i ≤ k, (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ ≤ M := by
  rw [WeightedJet.norm_le_iff _ hM]
  refine ⟨fun h i hi => ?_, fun h i => ?_⟩
  · have := h ⟨i, Nat.lt_succ_of_le hi⟩
    rwa [norm_weightedJet_apply] at this
  · rw [norm_weightedJet_apply]
    exact h i (Nat.lt_succ_iff.1 i.2)

omit [FiniteDimensional ℝ Q] in
theorem continuous_weightedJet (k : ℕ) {w : Q → W} (hw : ContDiff ℝ ∞ w) :
    Continuous (weightedJet k w) :=
  continuous_pi fun _ => ((continuous_const.add continuous_norm).pow k).smul
    (hw.continuous_iteratedFDeriv (mod_cast le_top))

/-- The weighted jet of `w` as a bounded continuous function, for `w` smooth with
`(1 + ‖t‖)^k ‖D^i w(t)‖ ≤ M`, `i ≤ k`. -/
def weightedJetBCF (k : ℕ) (w : Q → W) (hw : ContDiff ℝ ∞ w) (M : ℝ)
    (hM : ∀ i ≤ k, ∀ t, (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ ≤ M) :
    Q →ᵇ WeightedJet Q W k :=
  BoundedContinuousFunction.ofNormedAddCommGroup (weightedJet k w) (continuous_weightedJet k hw)
    M fun t => (norm_weightedJet_le_iff k w t ((mul_nonneg (by positivity) (norm_nonneg _)).trans
      (hM 0 (Nat.zero_le _) t))).2 fun i hi => hM i hi t

omit [FiniteDimensional ℝ Q] in
@[simp]
theorem weightedJetBCF_apply (k : ℕ) (w : Q → W) (hw : ContDiff ℝ ∞ w) (M : ℝ)
    (hM : ∀ i ≤ k, ∀ t, (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ ≤ M) (t : Q) :
    weightedJetBCF k w hw M hM t = weightedJet k w t := rfl

omit [FiniteDimensional ℝ Q] in
/-- The weighted jet determines the function. -/
theorem eq_of_weightedJet_eq {k : ℕ} {w₁ w₂ : Q → W} (h : weightedJet k w₁ = weightedJet k w₂) :
    w₁ = w₂ := by
  funext t
  have h0 := congrFun (congrFun h t) 0
  simp only [weightedJet] at h0
  have h1 := congrArg (fun f : Q [×((0 : Fin (k + 1)) : ℕ)]→L[ℝ] W => f 0) h0
  simp at h1
  exact smul_right_injective W (pow_pos (by positivity : (0 : ℝ) < 1 + ‖t‖) k).ne' h1

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem weightedJet_add (k : ℕ) {w₁ w₂ : Q → W} (h₁ : ContDiff ℝ ∞ w₁) (h₂ : ContDiff ℝ ∞ w₂) :
    weightedJet k (w₁ + w₂) = weightedJet k w₁ + weightedJet k w₂ := by
  funext t
  change (fun i : Fin (k + 1) => (1 + ‖t‖) ^ k • iteratedFDeriv ℝ i (w₁ + w₂) t) =
    fun i : Fin (k + 1) =>
      (1 + ‖t‖) ^ k • iteratedFDeriv ℝ i w₁ t + (1 + ‖t‖) ^ k • iteratedFDeriv ℝ i w₂ t
  funext i
  rw [iteratedFDeriv_add_apply (h₁.contDiffAt.of_le (mod_cast le_top))
      (h₂.contDiffAt.of_le (mod_cast le_top)), smul_add]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem weightedJet_smul (k : ℕ) (c : ℝ) {w : Q → W} (hw : ContDiff ℝ ∞ w) :
    weightedJet k (c • w) = c • weightedJet k w := by
  funext t
  change (fun i : Fin (k + 1) => (1 + ‖t‖) ^ k • iteratedFDeriv ℝ i (c • w) t) =
    fun i : Fin (k + 1) => c • ((1 + ‖t‖) ^ k • iteratedFDeriv ℝ i w t)
  funext i
  rw [iteratedFDeriv_const_smul_apply (hw.contDiffAt.of_le (mod_cast le_top)), smul_comm]

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem weightedJet_zero (k : ℕ) : weightedJet k (0 : Q → W) = 0 := by
  funext t
  change (fun i : Fin (k + 1) => (1 + ‖t‖) ^ k • iteratedFDeriv ℝ i (0 : Q → W) t) = fun _ => 0
  funext i
  simp

variable (Q W) in
/-- The weighted jets of smooth functions, a subspace of the bounded continuous functions. -/
def weightedJetSubspace (k : ℕ) : Submodule ℝ (Q →ᵇ WeightedJet Q W k) where
  carrier := {b | ∃ w : Q → W, ContDiff ℝ ∞ w ∧ ⇑b = weightedJet k w}
  add_mem' := by
    rintro b₁ b₂ ⟨w₁, h₁, e₁⟩ ⟨w₂, h₂, e₂⟩
    exact ⟨w₁ + w₂, h₁.add h₂, by rw [BoundedContinuousFunction.coe_add, e₁, e₂,
      weightedJet_add k h₁ h₂]⟩
  zero_mem' := ⟨0, contDiff_const, by rw [BoundedContinuousFunction.coe_zero, weightedJet_zero]⟩
  smul_mem' := by
    rintro c b ⟨w, hw, e⟩
    refine ⟨c • w, hw.const_smul c, ?_⟩
    rw [BoundedContinuousFunction.coe_smul, e, weightedJet_smul k c hw]
    rfl

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
/-- **A tempered functional is continuous on the weighted jets** (Hahn–Banach): for `T` linear
on smooth functions and tempered of order `k`, with values in `ℝ^ι`, there is a continuous
linear `Λ` on the bounded continuous jets with `Λ((1 + ‖t‖)^k D^i w(t))_{i ≤ k} = T w` for every
smooth `w` with bounded weighted derivatives. -/
theorem IsTemperedFunctional.exists_clm_weightedJet {ι : Type} [Fintype ι]
    {T : (Q → W) → (ι → ℝ)} {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C) :
    ∃ Λ : (Q →ᵇ WeightedJet Q W k) →L[ℝ] (ι → ℝ), ∀ (w : Q → W) (hw : ContDiff ℝ ∞ w) (M : ℝ)
      (hM : ∀ i ≤ k, ∀ t, (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ ≤ M),
        Λ (weightedJetBCF k w hw M hM) = T w := by
  choose rep hrep using fun b : (weightedJetSubspace Q W k) => b.2
  have hrep_eq : ∀ (b : (weightedJetSubspace Q W k)) (w : Q → W),
      ⇑(b : Q →ᵇ WeightedJet Q W k) = weightedJet k w →
      rep b = w := fun b w h => eq_of_weightedJet_eq ((hrep b).2.symm.trans h)
  let f : (weightedJetSubspace Q W k) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun b => T (rep b)
      map_add' := fun b₁ b₂ => by
        have e : rep (b₁ + b₂) = rep b₁ + rep b₂ := hrep_eq _ _ (by
          rw [Submodule.coe_add, BoundedContinuousFunction.coe_add, (hrep b₁).2, (hrep b₂).2,
            weightedJet_add k (hrep b₁).1 (hrep b₂).1])
        rw [e, hT.map_add (hrep b₁).1 (hrep b₂).1]
      map_smul' := fun c b => by
        have e : rep (c • b) = c • rep b := hrep_eq _ _ (by
          rw [Submodule.coe_smul, BoundedContinuousFunction.coe_smul, (hrep b).2,
            weightedJet_smul k c (hrep b).1]; rfl)
        simp only [RingHom.id_apply]
        rw [e, hT.map_smul c (hrep b).1] }
  have hf : ∀ b : (weightedJetSubspace Q W k),
      ‖f b‖ ≤ |C| * ‖(b : Q →ᵇ WeightedJet Q W k)‖ := fun b => by
    have hb := hT.norm_le (rep b) (hrep b).1 ‖(b : Q →ᵇ WeightedJet Q W k)‖ fun i hi t => by
      rw [← norm_weightedJet_apply k (rep b) t ⟨i, Nat.lt_succ_of_le hi⟩, ← (hrep b).2]
      exact (WeightedJet.norm_apply_le _ _).trans ((b : Q →ᵇ WeightedJet Q W k).norm_coe_le_norm t)
    exact hb.trans (by gcongr; exact le_abs_self C)
  set c : NNReal := ⟨|C|, abs_nonneg C⟩
  have hfs : ∀ s : ι, ∃ g : StrongDual ℝ (Q →ᵇ WeightedJet Q W k),
      ∀ b : (weightedJetSubspace Q W k), g b = f b s := fun s => by
    obtain ⟨g, hg, -⟩ := Module.Dual.exists_continuous_extension_of_le_seminorm_real
      (weightedJetSubspace Q W k) ((LinearMap.proj s).comp f) (p := c • normSeminorm ℝ _)
      (continuous_norm.const_smul c) fun b => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
          Function.eval, smul_apply, coe_normSeminorm, NNReal.smul_def, smul_eq_mul]
        exact (le_abs_self _).trans (((Real.norm_eq_abs _).symm.le.trans
          (norm_le_pi_norm (f b) s)).trans (hf b))
    exact ⟨g, fun b => hg b⟩
  choose g hg using hfs
  refine ⟨ContinuousLinearMap.pi g, fun w hw M hM => ?_⟩
  funext s
  have hmem : weightedJetBCF k w hw M hM ∈ (weightedJetSubspace Q W k) := ⟨w, hw, rfl⟩
  rw [ContinuousLinearMap.pi_apply, hg s ⟨_, hmem⟩]
  change T (rep ⟨_, hmem⟩) s = T w s
  rw [hrep_eq ⟨_, hmem⟩ w rfl]

instance [CompleteSpace W] (k : ℕ) : CompleteSpace (WeightedJet Q W k) :=
  inferInstanceAs (CompleteSpace
    (∀ i : Fin (k + 1), ContinuousMultilinearMap ℝ (fun _ : Fin i.val => Q) W))

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem WeightedJet.ext {k : ℕ} {x y : WeightedJet Q W k} (h : ∀ i, x i = y i) : x = y :=
  funext h

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem WeightedJet.sub_apply {k : ℕ} (x y : WeightedJet Q W k) (i : Fin (k + 1)) :
    (x - y) i = x i - y i := rfl

end Jets

/-! ## Fubini under a tempered functional -/

section Fubini

variable {P Q W : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **Fubini under a tempered functional** [BDS82, 31.11, p. 258]: for `T` linear on smooth
functions and tempered of order `k` with values in `ℝ^ι`, `φ` continuous with compact support and
`G` smooth on `P × Q` with `(1 + ‖t‖)^{k+1} ‖D_t^j G(x, t)‖` bounded for `x` near each point,
`j ≤ k`, `T(∫ φ(x) G(x, ·) dx) = ∫ φ(x) T(G(x, ·)) dx`. Through the Hahn–Banach extension of `T`
to the bounded weighted jets (`IsTemperedFunctional.exists_clm_weightedJet`), the jets of
`G(x, ·)` being continuous in `x` (`eventually_weighted_norm_iteratedFDeriv_sub_le`) and the jet
of the integral the integral of the jets (`iteratedFDeriv_integral_smul_slice`). -/
theorem IsTemperedFunctional.apply_integral_smul_slice {ι : Type} [Fintype ι]
    {T : (Q → W) → (ι → ℝ)} {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {φ : P → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {G : P × Q → W}
    (hG : ContDiff ℝ ∞ G)
    (hdecay : ∀ x₁ : P, ∃ r > 0, ∃ M, ∀ x : P, dist x x₁ < r → ∀ j ≤ k, ∀ t : Q,
      (1 + ‖t‖) ^ (k + 1) * ‖iteratedFDeriv ℝ j (fun t => G (x, t)) t‖ ≤ M) :
    T (fun t => ∫ x, φ x • G (x, t) ∂μ) = ∫ x, φ x • T (fun t => G (x, t)) ∂μ := by
  obtain ⟨Λ, hΛ⟩ := hT.exists_clm_weightedJet
  have hGs : ∀ x : P, ContDiff ℝ ∞ fun t => G (x, t) := fun x =>
    hG.comp (contDiff_prodMk_right x)
  have hMx : ∀ x : P, ∃ M, ∀ i ≤ k, ∀ t : Q,
      (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i (fun t => G (x, t)) t‖ ≤ M := fun x => by
    obtain ⟨r, hr, M, hM⟩ := hdecay x
    refine ⟨M, fun i hi t => (?_ : _ ≤ _).trans (hM x (by simpa using hr) i hi t)⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖t‖ := by have := norm_nonneg t; linarith
    gcongr
    exact Nat.le_succ k
  choose Mx hMx using hMx
  set F : P → Q →ᵇ WeightedJet Q W k := fun x => weightedJetBCF k _ (hGs x) (Mx x) (hMx x)
    with hFdef
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun x₁ => Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨r, hr, M, hM⟩ := hdecay x₁
    filter_upwards [eventually_weighted_norm_iteratedFDeriv_sub_le hG x₁ hr hM
      (half_pos hη)] with x hx
    refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hη).le).2 fun t => ?_)
      (half_lt_self hη)
    rw [dist_eq_norm, WeightedJet.norm_le_iff _ (half_pos hη).le]
    intro i
    simp only [hFdef, weightedJetBCF_apply]
    rw [WeightedJet.sub_apply]
    simp only [weightedJet]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact hx i (Nat.lt_succ_iff.1 i.2) t
  have hint : Integrable (fun x => φ x • F x) μ :=
    (hφ.smul hFc).integrable_of_hasCompactSupport hφc.smul_right
  set w : Q → W := fun t => ∫ x, φ x • G (x, t) ∂μ with hwdef
  have hw : ContDiff ℝ ∞ w := contDiff_integral_smul_slice μ hφ hφc hG
  -- the jet of the integral is the integral of the jets
  have hJ : ∀ t : Q, (∫ x, φ x • F x ∂μ) t = weightedJet k w t := fun t => by
    have h1 := (BoundedContinuousFunction.evalCLM ℝ t).integral_comp_comm hint
    simp only [BoundedContinuousFunction.evalCLM_apply] at h1
    rw [← h1]
    refine WeightedJet.ext fun i => ?_
    have hint' : Integrable (fun x => (φ x • F x) t) μ :=
      (BoundedContinuousFunction.evalCLM ℝ t).integrable_comp hint
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin (k + 1) =>
      ContinuousMultilinearMap ℝ (fun _ : Fin i.val => Q) W) i).integral_comp_comm hint'
    refine h2.symm.trans ?_
    change ∫ x, φ x • ((1 + ‖t‖) ^ k • iteratedFDeriv ℝ i (fun t => G (x, t)) t) ∂μ =
      (1 + ‖t‖) ^ k • iteratedFDeriv ℝ i w t
    simp_rw [smul_comm (φ _) ((1 + ‖t‖) ^ k)]
    rw [integral_smul, hwdef, iteratedFDeriv_integral_smul_slice μ hφ hφc i hG t]
  have hwM : ∀ i ≤ k, ∀ t, (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ ≤ ‖∫ x, φ x • F x ∂μ‖ :=
    fun i hi t => by
      rw [← norm_weightedJet_apply k w t ⟨i, Nat.lt_succ_of_le hi⟩, ← hJ t]
      exact (WeightedJet.norm_apply_le _ _).trans
        ((∫ x, φ x • F x ∂μ).norm_coe_le_norm t)
  have hBCF : weightedJetBCF k w hw _ hwM = ∫ x, φ x • F x ∂μ :=
    BoundedContinuousFunction.ext fun t => (hJ t).symm
  rw [← hΛ w hw _ hwM, hBCF, ← Λ.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show Λ (φ x • F x) = φ x • T fun t => G (x, t)
  rw [Λ.map_smul, hFdef, hΛ]

end Fubini

/-! ## The first step of 31.11 -/

section Laplace

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **`∫ φ(x) LT(x₀, x) dx = ⟨T_t, α(t) ∫ φ(x) E₂(t, x) dx⟩`** [BDS82, 31.11, p. 258], `x₀ > 0`:
the first identity of the proof of Theorem 31.11, for `φ` real, continuous with compact support,
by Fubini under `T` (`IsTemperedFunctional.apply_integral_smul_slice`) and the weighted estimates
of `α E₂` (`exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpUpper_le`). -/
theorem integral_smul_cliffordLaplaceUpperDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanAbs t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
    {φ : EuclideanPoint n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {x₀ : ℝ}
    (hx₀ : 0 < x₀) :
    ∫ x, φ x • 𝔈 (cliffordLaplaceUpperDist T α (x₀, x)) =
      T fun t => ∫ x, φ x • (α t • 𝔈 (cliffordExpUpper t (x₀, x))) := by
  obtain ⟨B, hB0, hB⟩ :=
    exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpUpper_le hα hρ hα0 hαb (k + 1)
  have hG : ContDiff ℝ ∞ fun z : EuclideanPoint n × EuclideanPoint n =>
      cliffordLaplaceUpperKernel α ((x₀, z.1), z.2) :=
    (contDiff_cliffordLaplaceUpperKernel hα hρ hα0).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have h := hT.apply_integral_smul_slice volume hφ hφc hG fun x₁ => by
    refine ⟨1, one_pos, B * (1 + x₀) ^ (k + 1) * (1 + x₀⁻¹) ^ (k + 1) *
      (1 + (‖x₁‖ + 1)) ^ ((k + 1) * n) * Real.exp (-(ρ * x₀)), fun x hx j hj t => ?_⟩
    refine (hB x₀ hx₀ x j (by omega) t).trans ?_
    have hxn : ‖x‖ ≤ ‖x₁‖ + 1 := by
      have := norm_sub_norm_le x x₁
      rw [dist_eq_norm] at hx
      linarith
    gcongr
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (h.symm.trans rfl)
  simp only [cliffordLaplaceUpperDist, LinearEquiv.apply_symm_apply]
  rfl

/-- **`∫ φ(x) LT(x₀, x) dx = ⟨T_t, α(t) ∫ φ(x) E₁(t, x) dx⟩`** [BDS82, 31.11, p. 258], `x₀ < 0`. -/
theorem integral_smul_cliffordLaplaceLowerDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {C : ℝ} (hT : IsTemperedFunctional T k C)
    {α : EuclideanPoint n → ℝ} (hα : ContDiff ℝ ∞ α) {ρ : ℝ} (hρ : 0 < ρ)
    (hα0 : ∀ t, euclideanAbs t ≤ ρ → α t = 0)
    (hαb : ∀ j, ∃ A, ∀ t, ‖iteratedFDeriv ℝ j α t‖ ≤ A)
    {φ : EuclideanPoint n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) {x₀ : ℝ}
    (hx₀ : x₀ < 0) :
    ∫ x, φ x • 𝔈 (cliffordLaplaceLowerDist T α (x₀, x)) =
      T fun t => ∫ x, φ x • (α t • 𝔈 (cliffordExpLower t (x₀, x))) := by
  obtain ⟨B, hB0, hB⟩ :=
    exists_weighted_norm_iteratedFDeriv_cutoff_cliffordExpLower_le hα hρ hα0 hαb (k + 1)
  have hG : ContDiff ℝ ∞ fun z : EuclideanPoint n × EuclideanPoint n =>
      cliffordLaplaceLowerKernel α ((x₀, z.1), z.2) :=
    (contDiff_cliffordLaplaceLowerKernel hα hρ hα0).comp
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have h := hT.apply_integral_smul_slice volume hφ hφc hG fun x₁ => by
    refine ⟨1, one_pos, B * (1 + |x₀|) ^ (k + 1) * (1 + |x₀|⁻¹) ^ (k + 1) *
      (1 + (‖x₁‖ + 1)) ^ ((k + 1) * n) * Real.exp (-(ρ * |x₀|)), fun x hx j hj t => ?_⟩
    refine (hB x₀ hx₀ x j (by omega) t).trans ?_
    have hxn : ‖x‖ ≤ ‖x₁‖ + 1 := by
      have := norm_sub_norm_le x x₁
      rw [dist_eq_norm] at hx
      linarith
    gcongr
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans (h.symm.trans rfl)
  simp only [cliffordLaplaceLowerDist, LinearEquiv.apply_symm_apply]
  rfl

end Laplace

end CliffordAnalysis
