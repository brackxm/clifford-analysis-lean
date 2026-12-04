/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceDistributionBoundary

/-!
# The Fourier transform of a distribution with compact support tested against a function

[BDS82, 30.16, p. 251]: for `T ∈ E*_(1)(ℝᵐ; A)` and `φ ∈ S_(1)(ℝᵐ; A)`,
`⟨FT, φ⟩ = ⟨T, φF⟩ = ⟨T, ∫ φ(x) E(t, x) dx⟩ = ∫ φ(x) ⟨T_t, E(t, x)⟩ dx = ∫ φ(x) T̃(x) dx`,
which leads the source to the definition 30.17 of `FT(x) = ⟨T_t, E(t, x)⟩` on `ℝ^{m+1}`. Here,
for `T` of finite order with compact support (`IsFiniteOrderFunctional`,
`Transform/FourierDistributionMonogenic.lean`) and `φ` real:

* `IsFiniteOrderFunctional.isTemperedFunctional` — a functional of finite order on a set is
  tempered of the same order;
* `IsFiniteOrderFunctional.eq_of_eqOn` — it sees only a neighbourhood of that set;
* `integral_smul_cliffordFourierDist` — **`∫ φ(x) FT(x₀, x) dx = ⟨T_t, ∫ φ(x) E(t, (x₀, x)) dx⟩`**
  for every `x₀`, by Fubini under `T` (`IsTemperedFunctional.apply_integral_smul_slice`) after a
  cut-off equal to `1` near the support;
* `integral_smul_cliffordFourierDist_zero` — **`∫ φ(x) T̃(x) dx = ⟨T, φF⟩`** on `x₀ = 0`.

## Deviations from the source

* `T ∈ E*_(1)` is read as a functional linear on smooth functions with the order-`k` estimate on
  `|t| ≤ R`, as in `Transform/FourierDistributionMonogenic.lean`; `φ` is real, continuous with
  compact support rather than in `S_(1)(ℝᵐ; A)`. The source's interchange "`⟨T, ∫ φ E⟩ =
  ∫ φ ⟨T, E⟩`" is proved through the Hahn–Banach extension of `T` to the bounded weighted jets
  (`Transform/TemperedFunctionalIntegral.lean`), the kernel cut off near the support of `T`.
* The identity is also stated off `x₀ = 0`, where the source has no counterpart.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

section General

variable {Q W V : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
/-- **A functional of finite order on `K` is tempered**: the weight `(1 + ‖t‖)^k ≥ 1`. -/
theorem IsFiniteOrderFunctional.isTemperedFunctional {T : (Q → W) → V} {k : ℕ} {K : Set Q}
    {C : ℝ} (hT : IsFiniteOrderFunctional T k K C) : IsTemperedFunctional T k C :=
  ⟨hT.map_smul_add, fun w hw M hM => hT.norm_le w hw M fun i hi t _ => by
    have h1 : 1 ≤ (1 + ‖t‖) ^ k := one_le_pow₀ (by have := norm_nonneg t; linarith)
    calc ‖iteratedFDeriv ℝ i w t‖ = 1 * ‖iteratedFDeriv ℝ i w t‖ := (one_mul _).symm
      _ ≤ (1 + ‖t‖) ^ k * ‖iteratedFDeriv ℝ i w t‖ := by gcongr
      _ ≤ M := hM i hi t⟩

omit [FiniteDimensional ℝ Q] [CompleteSpace W] in
/-- **A functional of finite order on `K` sees only a neighbourhood of `K`**: smooth functions
equal on an open set containing `K` have the same image. -/
theorem IsFiniteOrderFunctional.eq_of_eqOn {T : (Q → W) → V} {k : ℕ} {K : Set Q} {C : ℝ}
    (hT : IsFiniteOrderFunctional T k K C) {w₁ w₂ : Q → W} (h₁ : ContDiff ℝ ∞ w₁)
    (h₂ : ContDiff ℝ ∞ w₂) {U : Set Q} (hU : IsOpen U) (hKU : K ⊆ U) (h : EqOn w₁ w₂ U) :
    T w₁ = T w₂ := by
  have hz := hT.norm_le (w₁ - w₂) (h₁.sub h₂) 0 fun i _ t ht => by
    have hev : (w₁ - w₂) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hU.mem_nhds (hKU ht)] with s hs
      rw [Pi.sub_apply, h hs, sub_self]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
  rw [mul_zero, norm_le_zero_iff, hT.map_sub h₁ h₂, sub_eq_zero] at hz
  exact hz

end General

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **30.16 for distributions of finite order with compact support** [BDS82, 30.16, p. 251]: for
`T` linear on smooth functions and of order `k` on `|t| ≤ R`, and `φ` real, continuous with
compact support, `∫ φ(x) FT(x₀, x) dx = ⟨T_t, ∫ φ(x) E(t, (x₀, x)) dx⟩` for every `x₀`. A cut-off
`χ` equal to `1` near `|t| ≤ R` makes the kernel `χ(t) E(t, (x₀, x))` rapidly decreasing in `t`;
Fubini under the tempered functional `T` (`IsTemperedFunctional.apply_integral_smul_slice`) and
the locality of `T` (`IsFiniteOrderFunctional.eq_of_eqOn`) remove it. -/
theorem integral_smul_cliffordFourierDist
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {R C : ℝ} (hT : IsFiniteOrderFunctional T k {t | √(∑ j, t j ^ 2) ≤ R} C)
    {φ : EuclideanPoint n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) (x₀ : ℝ) :
    ∫ x, φ x • 𝔈 (cliffordFourierDist T (x₀, x)) =
      T fun t => ∫ x, φ x • 𝔈 (cliffordExp t (x₀, x)) := by
  obtain ⟨a, ha, ha0, ha1, -⟩ := exists_laplaceCutoff (n := n) (R := |R| + 2) (ε := 1) one_pos
    (by linarith [abs_nonneg R])
  obtain ⟨U, hUdef⟩ : ∃ U : Set (EuclideanPoint n), U = {t | euclideanNorm t < |R| + 1} :=
    ⟨_, rfl⟩
  have hUo : IsOpen U := hUdef ▸ isOpen_lt continuous_euclideanNorm continuous_const
  have hKU : {t : EuclideanPoint n | √(∑ j, t j ^ 2) ≤ R} ⊆ U := fun t ht => by
    rw [hUdef]
    change euclideanNorm t < |R| + 1
    have : euclideanNorm t ≤ R := ht
    linarith [le_abs_self R]
  have hχ1 : ∀ t ∈ U, 1 - a t = 1 := fun t ht => by
    rw [hUdef] at ht
    rw [ha0 t (by have : euclideanNorm t < |R| + 1 := ht; linarith), sub_zero]
  have hEx : ContDiff ℝ ∞ fun z : EuclideanPoint n × EuclideanPoint n =>
      𝔈 (cliffordExp z.2 (x₀, z.1)) :=
    (contDiff_cliffordExp (n := n)).comp
      (f := fun z : EuclideanPoint n × EuclideanPoint n => ((x₀, z.1), z.2))
      ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  obtain ⟨G, hGdef⟩ : ∃ G : EuclideanPoint n × EuclideanPoint n → EuclideanCliffordCoordinates n,
      G = fun z => (1 - a z.2) • 𝔈 (cliffordExp z.2 (x₀, z.1)) := ⟨_, rfl⟩
  have hG : ContDiff ℝ ∞ G := hGdef ▸ (contDiff_const.sub (ha.comp contDiff_snd)).smul hEx
  obtain ⟨ρ', hρdef⟩ : ∃ ρ' : ℝ, ρ' = |R| + 2 := ⟨_, rfl⟩
  have hdecay : ∀ x₁ : EuclideanPoint n, ∃ r > 0, ∃ M, ∀ x : EuclideanPoint n,
      dist x x₁ < r → ∀ j ≤ k, ∀ t : EuclideanPoint n,
        (1 + ‖t‖) ^ (k + 1) * ‖iteratedFDeriv ℝ j (fun t => G (x, t)) t‖ ≤ M := by
    intro x₁
    have hS : IsCompact (Metric.closedBall x₁ 1 ×ˢ Metric.closedBall (0 : EuclideanPoint n) ρ') :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    choose B hB using fun j : ℕ => hS.exists_bound_of_continuousOn
      (continuous_iteratedFDeriv_prodMk_right hG j).continuousOn
    refine ⟨1, one_pos, (1 + ρ') ^ (k + 1) * ∑ j ∈ Finset.range (k + 1), |B j|,
      fun x hx j hj t => ?_⟩
    have hρ' : 0 ≤ ρ' := by rw [hρdef]; positivity
    have hsum : |B j| ≤ ∑ j ∈ Finset.range (k + 1), |B j| :=
      Finset.single_le_sum (f := fun j => |B j|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))
    by_cases ht : ‖t‖ ≤ ρ'
    · have hmem : (x, t) ∈ Metric.closedBall x₁ 1 ×ˢ Metric.closedBall (0 : EuclideanPoint n) ρ' :=
        ⟨Metric.mem_closedBall.2 hx.le, mem_closedBall_zero_iff.2 ht⟩
      have hb := (hB j (x, t) hmem).trans (le_abs_self _)
      calc _ ≤ (1 + ρ') ^ (k + 1) * |B j| := by
            gcongr
        _ ≤ _ := by gcongr
    · replace ht := not_le.1 ht
      have hev : (fun t => G (x, t)) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds ht] with s hs
        have hs' : |R| + 2 - 1 / 2 ≤ euclideanNorm s := by
          have := norm_le_euclideanNorm s
          have : ρ' < ‖s‖ := hs
          rw [hρdef] at this
          linarith
        rw [hGdef]
        simp only
        rw [ha1 s hs', sub_self, zero_smul]
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero,
        mul_zero]
      have : 0 ≤ ∑ j ∈ Finset.range (k + 1), |B j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      positivity
  have h := hT.isTemperedFunctional.apply_integral_smul_slice volume hφ hφc hG hdecay
  have hloc1 : ∀ x : EuclideanPoint n,
      T (fun t => G (x, t)) = 𝔈 (cliffordFourierDist T (x₀, x)) := fun x => by
    rw [cliffordFourierDist, LinearEquiv.apply_symm_apply]
    have h₁ : ContDiff ℝ ∞ fun t => G (x, t) := hG.comp (contDiff_prodMk_right x)
    have h₂ : ContDiff ℝ ∞ fun t => 𝔈 (cliffordExp t (x₀, x)) :=
      hEx.comp (f := fun t : EuclideanPoint n => (x, t)) (contDiff_prodMk_right x)
    refine hT.eq_of_eqOn h₁ h₂ hUo hKU fun t ht => ?_
    rw [hGdef]
    simp only
    rw [hχ1 t ht, one_smul]
  have hloc2 : (T fun t => ∫ x, φ x • G (x, t)) =
      T fun t => ∫ x, φ x • 𝔈 (cliffordExp t (x₀, x)) :=
    hT.eq_of_eqOn (contDiff_integral_smul_slice volume hφ hφc hG)
      (contDiff_integral_smul_slice volume hφ hφc hEx) hUo hKU fun t ht => by
        rw [hGdef]
        simp only
        rw [hχ1 t ht]
        simp only [one_smul]
  rw [← hloc2, h]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [hloc1])

/-- **`⟨FT, φ⟩ = ⟨T, φF⟩ = ∫ φ(x) T̃(x) dx`** [BDS82, 30.16, p. 251]: on `x₀ = 0`, for `T` of
finite order with compact support and `φ` real, continuous with compact support,
`∫ φ(x) FT(0, x) dx = ⟨T, φF⟩`, `φF(t) = ∫ φ(x) E(t, (0, x)) dx`. -/
theorem integral_smul_cliffordFourierDist_zero
    {T : (EuclideanPoint n → EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    {k : ℕ} {R C : ℝ} (hT : IsFiniteOrderFunctional T k {t | √(∑ j, t j ^ 2) ≤ R} C)
    {φ : EuclideanPoint n → ℝ} (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    ∫ x, φ x • 𝔈 (cliffordFourierDist T (0, x)) = T (boundaryFourierScalar φ) := by
  rw [integral_smul_cliffordFourierDist hT hφ hφc 0]
  congr 1
  funext t
  rw [boundaryFourierScalar_eq_integral_cliffordExp]

end CliffordAnalysis
