/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.DiracSolvabilityOpen
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Primitives of monogenic functions

For `G` monogenic for `∂₀ + D` on an open `Ω ⊆ ℝ × ℝ^{n+1}` containing with each point `(t, x)` the segment from
`(0, x)`, there is `F` monogenic on `Ω` with `∂₀ F = G` [BDS82, 20.3, p. 166], `n + 1 ≥ 2`.

* `integral_unitInterval_smul_comp_mul` — `∫₀¹ t g(tu) du = ∫₀ᵗ g`.
* `exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq` — **monogenic primitives** [BDS82, 20.3].
* `smoothCKMonogenicOnNhd_smoothCKConjugateDirac` — `(∂₀ + D)(∂₀ − D) = Δ_{n+1}`, so `(∂₀ − D) F` is monogenic
  for `F` harmonic.
* `exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero` — **a harmonic function is
  `F₁ + F₂` with `(∂₀ + D) F₁ = 0`, `(∂₀ − D) F₂ = 0`** [BDS82, 28.2, Lemma 1].
* `smoothCKMonogenicOnNhd_integral_param` — **parametric integrals of monogenic functions are
  monogenic**: `p ↦ ∫ c(a) K(p, j(a)) dμ(a)` over a compact parameter space, `K` jointly smooth.

## The argument

As [BDS82, 20.3]: `F(t, x) = ∫₀ᵗ G(s, x) ds + ψ(x)` with `D ψ = −G(0, ·)` on `Ω₀ = {x : (0, x) ∈ Ω}`
(`exists_smoothDirac_eqOn_of_cliffordSmoothOn`). Written as `t ∫₀¹ G(tu, x) du`, the integral is over a compact
parameter space: it is smooth (`contDiffOn_integral_of_contDiffOn`) and differentiated in `x` under the integral
(`hasFDerivAt_integral_of_continuousOn`), so `D ∫₀ᵗ G = ∫₀ᵗ D G = −∫₀ᵗ ∂₀ G = G(0, ·) − G`, and `(∂₀ + D) F = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff unitInterval

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)

/-- `∫₀¹ t g(tu) du = ∫₀ᵗ g(s) ds`, the integral over the unit interval as a measure space. -/
theorem integral_unitInterval_smul_comp_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : ℝ → V) (t : ℝ) :
    ∫ u : I, t • g (t * u) = ∫ s in (0 : ℝ)..t, g s := by
  have h1 : ∫ u : I, t • g (t * u) = ∫ u in (0 : ℝ)..1, t • g (t * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_subtype_comap measurableSet_Icc]
    rfl
  rw [h1]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [intervalIntegral.integral_smul, intervalIntegral.integral_comp_mul_left (fun s => g s) ht, mul_zero, mul_one,
    smul_inv_smul₀ ht]

/-- **The monogenic primitive with a given `ψ`**: for `Ω ⊆ ℝ × ℝ^{n+1}` open, containing with each
`(t, x)` the segment from `(0, x)`, `G` monogenic for `∂₀ + D` on `Ω` and `ψ` smooth on the slice `{x : (0, x) ∈ Ω}`
with `D ψ = −G(0, ·)` there, `F(t, x) = ∫₀ᵗ G(s, x) ds + ψ(x)` is monogenic on `Ω` with `∂₀ F = G`. -/
theorem smoothCKMonogenicOnNhd_integral_add
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hG : SmoothCKMonogenicOnNhd G Ω)
    {ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hψs : CliffordSmoothOn ψ ((fun x => ((0 : ℝ), x)) ⁻¹' Ω))
    (hψD : ∀ x ∈ (fun x => ((0 : ℝ), x)) ⁻¹' Ω, smoothDirac ψ x = -G ((0 : ℝ), x)) :
    SmoothCKMonogenicOnNhd (fun p => (𝔈).symm ((∫ s in (0 : ℝ)..p.1, ckCoordinates G (s, p.2)) +
        cliffordCoordinates ψ p.2)) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative (fun p => (𝔈).symm ((∫ s in (0 : ℝ)..p.1, ckCoordinates G (s, p.2)) +
        cliffordCoordinates ψ p.2)) p = G p := by
  obtain ⟨hGs, hGD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hG
  obtain ⟨Gc, hGcdef⟩ : ∃ Gc : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Gc = ckCoordinates G := ⟨_, rfl⟩
  rw [← hGcdef] at hGs
  have hsegu : ∀ p ∈ Ω, ∀ u : I, (p.1 * u, p.2) ∈ Ω := fun p hp u => by
    refine hseg p hp _ ?_
    have hu0 := u.2.1
    have hu1 := u.2.2
    rw [mem_uIcc]
    rcases le_total 0 p.1 with h | h
    · exact Or.inl ⟨mul_nonneg h hu0, mul_le_of_le_one_right h hu1⟩
    · exact Or.inr ⟨by nlinarith, mul_nonpos_of_nonpos_of_nonneg h hu0⟩
  have hGcont : ContinuousOn Gc Ω := hGs.continuousOn
  have hdGc : ContinuousOn (fderiv ℝ Gc) Ω := hGs.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hdiffG : ∀ q ∈ Ω, HasFDerivAt Gc (fderiv ℝ Gc q) q := fun q hq =>
    ((hGs.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  -- the slice `{x : (0, x) ∈ Ω}` and `ψ`
  obtain ⟨Ω₀, hΩ₀def⟩ : ∃ Ω₀ : Set (EuclideanPoint (n + 1)), Ω₀ = (fun x => ((0 : ℝ), x)) ⁻¹' Ω := ⟨_, rfl⟩
  have hΩ₀ : IsOpen Ω₀ := hΩ₀def ▸ hΩ.preimage (continuous_const.prodMk continuous_id)
  have hpΩ₀ : ∀ p ∈ Ω, p.2 ∈ Ω₀ := fun p hp => by rw [hΩ₀def]; exact hseg p hp 0 left_mem_uIcc
  rw [← hΩ₀def] at hψs hψD
  -- the integral `Φ(t, x) = ∫₀ᵗ G(s, x) ds`
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Φ = fun p => ∫ s in (0 : ℝ)..p.1, Gc (s, p.2) := ⟨_, rfl⟩
  have hΦrep : ∀ p, Φ p = ∫ u : I, p.1 • Gc (p.1 * u, p.2) := fun p => by
    rw [hΦdef]; exact (integral_unitInterval_smul_comp_mul (fun s => Gc (s, p.2)) p.1).symm
  have hcontu : ∀ {W : Type} [TopologicalSpace W] {H : ℝ × EuclideanPoint (n + 1) → W}, ContinuousOn H Ω →
      ∀ p ∈ Ω, Continuous fun u : I => H (p.1 * u, p.2) := fun hH p hp =>
    hH.comp_continuous (f := fun u : I => (p.1 * (u : ℝ), p.2)) (by fun_prop) (hsegu p hp)
  have hint : ∀ p ∈ Ω, Integrable (fun u : I => p.1 • Gc (p.1 * u, p.2)) := fun p hp =>
    ((hcontu hGcont p hp).const_smul p.1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  -- `Φ` is smooth on `Ω`
  have hΦs : ContDiffOn ℝ ∞ Φ Ω := by
    rw [contDiffOn_pi]
    intro s
    obtain ⟨K, hKdef⟩ : ∃ K : (ℝ × EuclideanPoint (n + 1)) × ℝ → ℝ,
        K = fun q => q.1.1 * Gc (q.1.1 * q.2, q.1.2) s := ⟨_, rfl⟩
    have hm : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint (n + 1)) × ℝ => (q.1.1 * q.2, q.1.2) := by fun_prop
    have hW : IsOpen {q : (ℝ × EuclideanPoint (n + 1)) × ℝ | (q.1.1 * q.2, q.1.2) ∈ Ω} :=
      hΩ.preimage hm.continuous
    have hK : ContDiffOn ℝ ∞ K {q : (ℝ × EuclideanPoint (n + 1)) × ℝ | (q.1.1 * q.2, q.1.2) ∈ Ω} := by
      rw [hKdef]
      have h2 : ContDiffOn ℝ ∞ (fun q : (ℝ × EuclideanPoint (n + 1)) × ℝ => Gc (q.1.1 * q.2, q.1.2) s)
          {q : (ℝ × EuclideanPoint (n + 1)) × ℝ | (q.1.1 * q.2, q.1.2) ∈ Ω} :=
        (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (hGs.comp hm.contDiffOn fun q hq => hq)
      exact (contDiff_fst.fst.contDiffOn).mul h2
    have h := contDiffOn_integral_of_contDiffOn (μ := (volume : Measure I)) hW hK (j := Subtype.val)
      continuous_subtype_val (c := fun _ => (1 : ℝ)) continuous_const hΩ (fun p hp u => hsegu p hp u)
    refine h.congr fun p hp => ?_
    rw [hΦrep p]
    have := (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ).integral_comp_comm (hint p hp)
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [← this]
    simp [hKdef]
  -- `∂₀ Φ = G`
  have hΦt : ∀ p ∈ Ω, HasDerivAt (fun t => Φ (t, p.2)) (Gc p) p.1 := fun p hp => by
    have hO : IsOpen {s : ℝ | (s, p.2) ∈ Ω} := hΩ.preimage (continuous_id.prodMk continuous_const)
    have hc : ContinuousOn (fun s => Gc (s, p.2)) {s : ℝ | (s, p.2) ∈ Ω} :=
      hGcont.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => hs
    have hsub : uIcc 0 p.1 ⊆ {s : ℝ | (s, p.2) ∈ Ω} := fun s hs => hseg p hp s hs
    have hp' : p.1 ∈ {s : ℝ | (s, p.2) ∈ Ω} := by simpa using hp
    rw [hΦdef]
    exact intervalIntegral.integral_hasDerivAt_right ((hc.mono hsub).intervalIntegrable)
      (hc.stronglyMeasurableAtFilter hO p.1 hp') (hc.continuousAt (hO.mem_nhds hp'))
  have hΦd : ∀ p ∈ Ω, HasFDerivAt Φ (fderiv ℝ Φ p) p := fun p hp =>
    ((hΦs.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  -- the spatial derivatives of `Φ`, under the integral
  have hΦx : ∀ p ∈ Ω, ∀ v : EuclideanPoint (n + 1),
      fderiv ℝ Φ p ((0 : ℝ), v) = ∫ u : I, p.1 • fderiv ℝ Gc (p.1 * u, p.2) ((0 : ℝ), v) := by
    intro p hp v
    have hSc : IsCompact (range fun u : I => (p.1 * (u : ℝ), p.2)) := isCompact_range (by fun_prop)
    obtain ⟨δ, hδ, hδΩ⟩ := hSc.exists_thickening_subset_open hΩ (range_subset_iff.2 fun u => hsegu p hp u)
    have hUb : ∀ y ∈ ball p.2 δ, ∀ u : I, (p.1 * u, y) ∈ Ω := fun y hy u => hδΩ (mem_thickening_iff.2
      ⟨_, ⟨u, rfl⟩, by rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hy⟩)
    obtain ⟨F', hF'def⟩ : ∃ F' : EuclideanPoint (n + 1) → I →
        EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1),
        F' = fun y (u : I) => p.1 • (fderiv ℝ Gc (p.1 * (u : ℝ), y)).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanPoint (n + 1))) := ⟨_, rfl⟩
    have hd : ∀ y ∈ ball p.2 δ, ∀ u : I, HasFDerivAt (fun z => p.1 • Gc (p.1 * u, z)) (F' y u) y :=
      fun y hy u => by
        rw [hF'def]
        exact ((hdiffG _ (hUb y hy u)).comp y (hasFDerivAt_prodMk_right (p.1 * (u : ℝ)) y)).const_smul p.1
    have hFc : ∀ y ∈ ball p.2 δ, Continuous fun u : I => p.1 • Gc (p.1 * u, y) := fun y hy =>
      (hGcont.comp_continuous (f := fun u : I => (p.1 * (u : ℝ), y)) (by fun_prop) (hUb y hy)).const_smul p.1
    have hF'c : ContinuousOn (fun q : EuclideanPoint (n + 1) × I => F' q.1 q.2) (ball p.2 δ ×ˢ univ) := by
      rw [hF'def]
      refine ContinuousOn.const_smul (ContinuousOn.clm_comp ?_ continuousOn_const) p.1
      exact hdGc.comp (Continuous.continuousOn (by fun_prop)) fun q hq => hUb q.1 hq.1 q.2
    have h := hasFDerivAt_integral_of_continuousOn (μ := (volume : Measure I)) isOpen_ball hFc hF'c hd
      (mem_ball_self hδ)
    have hslice : (fun y => ∫ u : I, p.1 • Gc (p.1 * u, y)) = fun y => Φ (p.1, y) :=
      funext fun y => (hΦrep (p.1, y)).symm
    rw [hslice] at h
    have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ p) (p.1, p.2) := hΦd p hp
    have h2 := hΦd'.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    have heq := congrArg (fun L => L v) (h.unique h2)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at heq
    rw [← heq, ContinuousLinearMap.integral_apply]
    · simp [hF'def]
    · exact (ContinuousOn.comp_continuous hF'c (f := fun u : I => (p.2, u)) (by fun_prop)
        fun u => ⟨mem_ball_self hδ, mem_univ _⟩).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  -- `F = Φ + ψ`
  obtain ⟨ψc, hψcdef⟩ : ∃ ψc : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      ψc = cliffordCoordinates ψ := ⟨_, rfl⟩
  have hψcs : ContDiffOn ℝ ∞ ψc Ω₀ := by rw [hψcdef]; exact hψs
  obtain ⟨Fc, hFcdef⟩ : ∃ Fc : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      Fc = fun p => Φ p + ψc p.2 := ⟨_, rfl⟩
  have hFcs : ContDiffOn ℝ ∞ Fc Ω := by
    rw [hFcdef]; exact hΦs.add (hψcs.comp contDiff_snd.contDiffOn fun p hp => hpΩ₀ p hp)
  have hck : ckCoordinates (fun p => (𝔈).symm (Fc p)) = Fc := by funext p; simp [ckCoordinates]
  have hψd : ∀ x ∈ Ω₀, HasFDerivAt ψc (fderiv ℝ ψc x) x := fun x hx =>
    ((hψcs.contDiffAt (hΩ₀.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hFd : ∀ p ∈ Ω, HasFDerivAt Fc (fderiv ℝ Φ p + (fderiv ℝ ψc p.2).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint (n + 1)))) p := fun p hp => by
    rw [hFcdef]
    exact (hΦd p hp).add ((hψd p.2 (hpΩ₀ p hp)).comp p hasFDerivAt_snd)
  -- `∂₀ Φ = G` as a derivative of `Φ`
  have hΦ10 : ∀ p ∈ Ω, fderiv ℝ Φ p ((1 : ℝ), (0 : EuclideanPoint (n + 1))) = Gc p := fun p hp => by
    have hΦd' : HasFDerivAt Φ (fderiv ℝ Φ p) (p.1, p.2) := hΦd p hp
    have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint (n + 1))) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact (hΦd'.comp_hasDerivAt p.1 hl).unique (hΦt p hp)
  have hFeq : (fun p => (𝔈).symm ((∫ s in (0 : ℝ)..p.1, ckCoordinates G (s, p.2)) +
      cliffordCoordinates ψ p.2)) = fun p => (𝔈).symm (Fc p) := by
    funext p; rw [hFcdef, hΦdef, hψcdef, hGcdef]
  rw [hFeq]
  refine ⟨?_, fun p hp => ?_⟩
  · rw [smoothCKMonogenicOnNhd_iff_of_isOpen hΩ, hck]
    refine ⟨hFcs, fun p hp => ?_⟩
    apply (𝔈).injective
    rw [euclideanCliffordCoordinateEquiv_smoothCKDirac (by rw [hck]; exact (hFd p hp).differentiableAt), hck,
      (hFd p hp).fderiv, Pi.zero_apply, map_zero]
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
      map_zero, add_zero, hΦ10 p hp, map_add, Finset.sum_add_distrib, hΦx p hp]
    -- `D ψ = −G(0, ·)`
    have hx₀ := hpΩ₀ p hp
    have hDψ := euclideanCliffordCoordinateEquiv_smoothDirac_eq_sum_fderiv (n := n + 1)
      (hψcdef ▸ (hψd p.2 hx₀).differentiableAt)
    have hG0 : 𝔈 (G ((0 : ℝ), p.2)) = Gc ((0 : ℝ), p.2) := by rw [hGcdef]; rfl
    rw [hψD p.2 hx₀, map_neg, hG0, ← hψcdef] at hDψ
    rw [← hDψ]
    -- `D ∫₀ᵗ G = −∫₀ᵗ ∂₀ G`
    have hint' : ∀ j, Integrable fun u : I => p.1 • fderiv ℝ Gc (p.1 * u, p.2) ((0 : ℝ), standardBasisVector j) :=
      fun j => ((hcontu (W := EuclideanCliffordCoordinates (n + 1))
        (H := fun q => fderiv ℝ Gc q ((0 : ℝ), standardBasisVector j))
        (hdGc.clm_apply continuousOn_const) p hp).const_smul p.1).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hsum : ∑ j, cliffordCoordinateMulι j
        (∫ u : I, p.1 • fderiv ℝ Gc (p.1 * u, p.2) ((0 : ℝ), standardBasisVector j)) =
        -∫ u : I, p.1 • fderiv ℝ Gc (p.1 * u, p.2) ((1 : ℝ), (0 : EuclideanPoint (n + 1))) := by
      simp only [← fun j => (cliffordCoordinateMulι j).integral_comp_comm (hint' j)]
      rw [← integral_finsetSum _ fun j _ => ((cliffordCoordinateMulι j).integrable_comp (hint' j)), ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      have hq := hsegu p hp u
      have hCK := euclideanCliffordCoordinateEquiv_smoothCKDirac (n := n + 1) (F := G)
        (hGcdef ▸ (hdiffG _ hq).differentiableAt)
      rw [hGD hq, Pi.zero_apply, map_zero, ← hGcdef] at hCK
      simp only [map_smul, ← Finset.smul_sum, ← smul_neg]
      congr 1
      exact (neg_eq_of_add_eq_zero_right hCK.symm).symm
    rw [hsum]
    -- `∫₀ᵗ ∂₀ G = G(t, x) − G(0, x)`
    have hftc : ∫ u : I, p.1 • fderiv ℝ Gc (p.1 * u, p.2) ((1 : ℝ), (0 : EuclideanPoint (n + 1))) =
        Gc p - Gc ((0 : ℝ), p.2) := by
      rw [integral_unitInterval_smul_comp_mul (fun s => fderiv ℝ Gc (s, p.2) ((1 : ℝ), (0 : EuclideanPoint (n + 1))))]
      have hsub : ∀ s ∈ uIcc 0 p.1, (s, p.2) ∈ Ω := fun s hs => hseg p hp s hs
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => Gc (s, p.2)) (fun s hs => ?_) ?_
      · exact (hdiffG _ (hsub s hs)).comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s p.2))
      · exact ContinuousOn.intervalIntegrable ((hdGc.clm_apply continuousOn_const).comp
          (continuous_id.prodMk continuous_const).continuousOn fun s hs => hsub s hs)
    rw [hftc]
    abel
  · -- `∂₀ F = G`
    have hd : HasDerivAt (fun t => Fc (t, p.2)) (Gc p) p.1 := by
      convert (hΦt p hp).add_const (ψc p.2) using 1
      funext t; rw [hFcdef]
    have hG' : 𝔈 (G p) = Gc p := by rw [hGcdef]; rfl
    rw [smoothCKTimeDerivative]
    apply (𝔈).injective
    rw [LinearEquiv.apply_symm_apply, hG']
    funext s
    simp only [LinearEquiv.apply_symm_apply]
    exact ((ContinuousLinearMap.proj s : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      p.1 hd).deriv

/-- **Monogenic primitives** [BDS82, 20.3, p. 166], `n + 1 ≥ 2`: for `Ω ⊆ ℝ × ℝ^{n+1}` open, containing with each
`(t, x)` the segment from `(0, x)`, and `G` monogenic for `∂₀ + D` on `Ω`, some `F` monogenic on `Ω` has `∂₀ F = G`:
`F(t, x) = ∫₀ᵗ G(s, x) ds + ψ(x)`, `D ψ = −G(0, ·)` (`exists_smoothDirac_eqOn_of_cliffordSmoothOn`). -/
theorem exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq (hn : 2 ≤ n + 1)
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hG : SmoothCKMonogenicOnNhd G Ω) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F Ω ∧ ∀ p ∈ Ω, smoothCKTimeDerivative F p = G p := by
  obtain ⟨hGs, -⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hG
  have hΩ₀ : IsOpen ((fun x => ((0 : ℝ), x)) ⁻¹' Ω) := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hg₀ : CliffordSmoothOn (fun x => -G ((0 : ℝ), x)) ((fun x => ((0 : ℝ), x)) ⁻¹' Ω) := by
    rw [cliffordSmoothOn_iff, show cliffordCoordinates (fun x => -G ((0 : ℝ), x)) =
      fun x => -ckCoordinates G ((0 : ℝ), x) by funext x; simp [cliffordCoordinates_apply, ckCoordinates]]
    exact (hGs.comp (contDiffOn_const.prodMk contDiffOn_id) fun x hx => hx).neg
  obtain ⟨ψ, hψs, hψD⟩ := exists_smoothDirac_eqOn_of_cliffordSmoothOn hn hΩ₀ hg₀
  have h := smoothCKMonogenicOnNhd_integral_add hΩ hseg hG hψs (fun x hx => hψD x hx)
  exact ⟨_, h.1, h.2⟩

/-! ## Parametric integrals of monogenic functions -/

section Param

local notation "𝔈ₙ" => euclideanCliffordCoordinateEquiv n

/-- **Parametric integrals of monogenic functions are monogenic**: over a compact parameter
space `α` with a finite measure, for `K` smooth on an open `W ⊆ (ℝ × ℝⁿ) × P`, `j` and `c`
continuous, `U` open with `(p, j(a)) ∈ W` for `p ∈ U`, and each `p ↦ K(p, j(a))` monogenic on `U`
(in coordinates), `p ↦ ∫ c(a) K(p, j(a)) dμ(a)` is monogenic on `U`. -/
theorem smoothCKMonogenicOnNhd_integral_param {α P : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup P] [NormedSpace ℝ P]
    {K : (ℝ × EuclideanPoint n) × P → EuclideanCliffordCoordinates n}
    {W : Set ((ℝ × EuclideanPoint n) × P)} (hW : IsOpen W) (hK : ContDiffOn ℝ ∞ K W)
    {j : α → P} (hj : Continuous j) {c : α → ℝ} (hc : Continuous c)
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) (hUW : ∀ p ∈ U, ∀ a, (p, j a) ∈ W)
    (hmono : ∀ a, ∀ p ∈ U, smoothCKDirac (fun q => (𝔈ₙ).symm (K (q, j a))) p = 0) :
    SmoothCKMonogenicOnNhd (fun p => (𝔈ₙ).symm (∫ a, c a • K (p, j a) ∂μ)) U := by
  have hdK : ContinuousOn (fderiv ℝ K) W := hK.continuousOn_fderiv_of_isOpen hW (by simp)
  have hdiffK : ∀ q ∈ W, HasFDerivAt K (fderiv ℝ K q) q := fun q hq =>
    ((hK.contDiffAt (hW.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n,
      Φ = fun p => ∫ a, c a • K (p, j a) ∂μ := ⟨_, rfl⟩
  have hck : ckCoordinates (fun p => (𝔈ₙ).symm (Φ p)) = Φ := by
    funext p; simp [ckCoordinates]
  have hcont : ∀ p ∈ U, Continuous fun a => c a • K (p, j a) := fun p hp =>
    hc.smul (hK.continuousOn.comp_continuous (by fun_prop) (hUW p hp))
  have hint : ∀ p ∈ U, Integrable (fun a => c a • K (p, j a)) μ := fun p hp =>
    (hcont p hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- `Φ` is smooth on `U`
  have hΦs : ContDiffOn ℝ ∞ Φ U := by
    rw [contDiffOn_pi]
    intro s
    have hKs : ContDiffOn ℝ ∞ (fun q => K q s) W :=
      (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ).contDiff.comp_contDiffOn
        hK
    have h := contDiffOn_integral_of_contDiffOn (μ := μ) hW hKs hj hc hU hUW
    refine h.congr fun p hp => ?_
    have := (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ).integral_comp_comm
      (hint p hp)
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [hΦdef]
    simp only
    rw [← this]
    simp
  -- the derivative of `Φ`, under the integral
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ × EuclideanPoint n → α →
      (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n,
      D = fun p a => (fderiv ℝ K (p, j a)).comp (ContinuousLinearMap.inl ℝ _ P) := ⟨_, rfl⟩
  have hDK : ∀ p ∈ U, ∀ a, HasFDerivAt (fun q => K (q, j a)) (D p a) p := fun p hp a => by
    rw [hDdef]
    exact (hdiffK _ (hUW p hp a)).comp p (hasFDerivAt_prodMk_left p (j a))
  have hΦd : ∀ p ∈ U, HasFDerivAt Φ (∫ a, c a • D p a ∂μ) p := fun p hp => by
    have hF'c : ContinuousOn
        (fun q : (ℝ × EuclideanPoint n) × α => c q.2 • D q.1 q.2) (U ×ˢ univ) := by
      rw [hDdef]
      exact (hc.comp continuous_snd).continuousOn.smul
        ((hdK.comp (Continuous.continuousOn (by fun_prop))
          fun q (hq : q ∈ U ×ˢ univ) => hUW _ hq.1 _).clm_comp
          continuousOn_const)
    rw [hΦdef]
    exact hasFDerivAt_integral_of_continuousOn hU (fun x hx => hcont x hx) hF'c
      (fun x hx a => (hDK x hx a).const_smul (c a)) hp
  rw [show (fun p => (𝔈ₙ).symm (∫ a, c a • K (p, j a) ∂μ)) = fun p => (𝔈ₙ).symm (Φ p) by
    rw [hΦdef]]
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen hU, hck]
  refine ⟨hΦs, fun p hp => ?_⟩
  apply (𝔈ₙ).injective
  have hL : Continuous fun a => c a • D p a := by
    rw [hDdef]
    exact hc.smul ((hdK.comp_continuous (by fun_prop) (hUW p hp)).clm_comp continuous_const)
  have hLi : Integrable (fun a => c a • D p a) μ :=
    hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac
      (by rw [hck]; exact (hΦd p hp).differentiableAt),
    hck, (hΦd p hp).fderiv, Pi.zero_apply, map_zero, ContinuousLinearMap.integral_apply hLi]
  have hint' : ∀ v : ℝ × EuclideanPoint n, Integrable (fun a => c a • D p a v) μ := fun v =>
    (hL.clm_apply (continuous_const (y := v))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [ContinuousLinearMap.integral_apply hLi]
  simp only [smul_apply]
  simp only [← fun i => (cliffordCoordinateMulι i).integral_comp_comm (hint' ((0 : ℝ),
    standardBasisVector i))]
  rw [← integral_finsetSum _ fun i _ => ((cliffordCoordinateMulι i).integrable_comp
    (hint' ((0 : ℝ), standardBasisVector i))), ← integral_add (hint' _)
    (integrable_finsetSum _ fun i _ => ((cliffordCoordinateMulι i).integrable_comp
      (hint' ((0 : ℝ), standardBasisVector i))))]
  refine (integral_congr_ae (Eventually.of_forall fun a => ?_)).trans (integral_zero _ _)
  have hcka : ckCoordinates (fun q => (𝔈ₙ).symm (K (q, j a))) = fun q => K (q, j a) := by
    funext q; simp [ckCoordinates]
  have hCK := euclideanCliffordCoordinateEquiv_smoothCKDirac (n := n)
    (F := fun q => (𝔈ₙ).symm (K (q, j a))) (by rw [hcka]; exact (hDK p hp a).differentiableAt)
  rw [hmono a p hp, map_zero, hcka, (hDK p hp a).fderiv] at hCK
  simp only [map_smul, ← Finset.smul_sum, ← smul_add]
  rw [← hCK, smul_zero]

end Param

/-! ## Harmonic functions split into a monogenic and a conjugate-monogenic part [BDS82, 28.2] -/

section Split

open InnerProductSpace Laplacian

/-- `∂₀ F` in coordinates: the derivative of the coordinates along `(1, 0)`. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hG : DifferentiableAt ℝ (ckCoordinates F) p) :
    euclideanCliffordCoordinateEquiv n (smoothCKTimeDerivative F p) =
      fderiv ℝ (ckCoordinates F) p ((1 : ℝ), (0 : EuclideanPoint n)) := by
  have hG' : HasFDerivAt (ckCoordinates F) (fderiv ℝ (ckCoordinates F) p) (p.1, p.2) :=
    hG.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint n)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hc := hG'.comp_hasDerivAt p.1 hl
  rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  funext s
  exact (hasDerivAt_pi.1 hc s).deriv

/-- `(∂₀ − D) F` in coordinates: `∂₀G − ∑ⱼ Mⱼ ∂ⱼG`. -/
theorem euclideanCliffordCoordinateEquiv_smoothCKConjugateDirac
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {p : ℝ × EuclideanPoint n}
    (hG : DifferentiableAt ℝ (ckCoordinates F) p) :
    euclideanCliffordCoordinateEquiv n (smoothCKConjugateDirac F p) =
      fderiv ℝ (ckCoordinates F) p ((1 : ℝ), (0 : EuclideanPoint n)) -
        ∑ j, cliffordCoordinateMulι j
          (fderiv ℝ (ckCoordinates F) p ((0 : ℝ), standardBasisVector j)) := by
  have hS : smoothCKConjugateDirac F p =
      (2 : ℝ) • smoothCKTimeDerivative F p - smoothCKDirac F p := by
    simp only [smoothCKConjugateDirac, smoothCKDirac, two_smul]
    abel
  rw [hS, map_sub, map_smul, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hG,
    euclideanCliffordCoordinateEquiv_smoothCKDirac hG, two_smul]
  abel

/-- **`D̄` of a harmonic function is monogenic**, `n + 1 ≥ 2`: `(∂₀ + D)(∂₀ − D) = Δ_{n+1}`, so for `F`
with harmonic coordinates on an open `Ω`, `(∂₀ − D) F` is monogenic there. -/
theorem smoothCKMonogenicOnNhd_smoothCKConjugateDirac (hn : 2 ≤ n + 1)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (ℝ × EuclideanPoint n)}
    (hΩ : IsOpen Ω)
    (hF : HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv n) (ckSpaceEquiv n ⁻¹' Ω)) :
    SmoothCKMonogenicOnNhd (smoothCKConjugateDirac F) Ω := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = ckCoordinates F := ⟨_, rfl⟩
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ × EuclideanPoint n, d₀ = ((1 : ℝ), (0 : EuclideanPoint n)) :=
    ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n → ℝ × EuclideanPoint n,
      d = fun j => ((0 : ℝ), standardBasisVector j) := ⟨_, rfl⟩
  rw [← hGdef] at hF
  have hsmp : ∀ p ∈ Ω, ContDiffAt ℝ ∞ G p := fun p hp => by
    have hy : (ckSpaceEquiv n).symm p ∈ ckSpaceEquiv n ⁻¹' Ω := by simpa using hp
    have h := (contDiffAt_of_harmonicAt_pi hn (hF _ hy)).comp p
      (ckSpaceEquiv n).symm.contDiff.contDiffAt
    rwa [show (G ∘ ckSpaceEquiv n) ∘ (ckSpaceEquiv n).symm = G from
      funext fun x => by simp] at h
  have hsm : ContDiffOn ℝ ∞ G Ω := fun p hp => (hsmp p hp).contDiffWithinAt
  -- the coordinates of `D̄ F`
  obtain ⟨G', hG'⟩ : ∃ G' : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n,
      G' = fun q => fderiv ℝ G q d₀ - ∑ j, cliffordCoordinateMulι j (fderiv ℝ G q (d j)) :=
    ⟨_, rfl⟩
  have hcoord : Set.EqOn (ckCoordinates (smoothCKConjugateDirac F)) G' Ω := fun q hq => by
    rw [hG', hd₀, hd, hGdef]
    exact euclideanCliffordCoordinateEquiv_smoothCKConjugateDirac
      (hGdef ▸ (hsmp q hq).differentiableAt (by simp))
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ G) Ω := hsm.fderiv_of_isOpen hΩ (by simp)
  have hG'sm : ContDiffOn ℝ ∞ G' Ω := by
    rw [hG']
    refine ((ContinuousLinearMap.apply ℝ _ d₀).contDiff.comp_contDiffOn hfd).sub ?_
    exact ContDiffOn.sum fun j _ => (cliffordCoordinateMulι j).contDiff.comp_contDiffOn
      (show ContDiffOn ℝ ∞ (fun x => fderiv ℝ G x (d j)) Ω from
        ContDiff.comp_contDiffOn
          (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) (d j)).contDiff hfd)
  refine (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨hG'sm.congr hcoord, fun p hp => ?_⟩
  -- `D D̄ F = Δ F = 0` at `p`
  have hG : ContDiffAt ℝ ∞ G p := hsmp p hp
  have hS : HasFDerivAt (fderiv ℝ G) (fderiv ℝ (fderiv ℝ G) p) p :=
    ((hG.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have hap : ∀ v, HasFDerivAt (fun q => fderiv ℝ G q v)
      ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) v).comp
        (fderiv ℝ (fderiv ℝ G) p)) p := fun v =>
    (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n) v).hasFDerivAt.comp p hS
  have hG'd : HasFDerivAt G' (((ContinuousLinearMap.apply ℝ _ d₀).comp
      (fderiv ℝ (fderiv ℝ G) p)) - ∑ j, (cliffordCoordinateMulι j).comp
        ((ContinuousLinearMap.apply ℝ _ (d j)).comp (fderiv ℝ (fderiv ℝ G) p))) p := by
    rw [hG']
    exact (hap d₀).sub (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
      (cliffordCoordinateMulι j).hasFDerivAt.comp p (hap (d j)))
  have hev : ckCoordinates (smoothCKConjugateDirac F) =ᶠ[𝓝 p] G' :=
    Filter.eventually_of_mem (hΩ.mem_nhds hp) hcoord
  have hdiff : DifferentiableAt ℝ (ckCoordinates (smoothCKConjugateDirac F)) p :=
    (hG'd.congr_of_eventuallyEq hev).differentiableAt
  have hfder : fderiv ℝ (ckCoordinates (smoothCKConjugateDirac F)) p = _ :=
    (hG'd.congr_of_eventuallyEq hev).fderiv
  have hval : ∀ w, fderiv ℝ (ckCoordinates (smoothCKConjugateDirac F)) p w =
      fderiv ℝ (fderiv ℝ G) p w d₀ -
        ∑ j, cliffordCoordinateMulι j (fderiv ℝ (fderiv ℝ G) p w (d j)) := fun w => by
    rw [hfder]
    simp
  have hdk : ∀ k, ((0 : ℝ), standardBasisVector k) = d k := fun k => by rw [hd]
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hdiff, Pi.zero_apply, map_zero, ← hd₀]
  simp only [hdk, hval, map_sub, map_sum]
  have hsymm := hG.isSymmSndFDerivAt (by simp)
  have hlap : fderiv ℝ (fderiv ℝ G) p d₀ d₀ + ∑ k, fderiv ℝ (fderiv ℝ G) p (d k) (d k) = 0 := by
    have hy : (ckSpaceEquiv n).symm p ∈ ckSpaceEquiv n ⁻¹' Ω := by simpa using hp
    have h := (hF _ hy).2.self_of_nhds
    rw [laplacian_comp_ckSpaceEquiv, ContinuousLinearEquiv.apply_symm_apply] at h
    rw [hd₀, hd]
    exact h
  have hss := sum_sum_cliffordCoordinateMulι_of_symm
    (fun k j => fderiv ℝ (fderiv ℝ G) p (d k) (d j)) (fun j k => hsymm _ _)
  simp only [hsymm (d _) d₀] at *
  rw [Finset.sum_sub_distrib, hss]
  calc fderiv ℝ (fderiv ℝ G) p d₀ d₀ - ∑ j, cliffordCoordinateMulι j
        (fderiv ℝ (fderiv ℝ G) p d₀ (d j)) +
      (∑ k, cliffordCoordinateMulι k (fderiv ℝ (fderiv ℝ G) p d₀ (d k)) -
        -∑ k, fderiv ℝ (fderiv ℝ G) p (d k) (d k))
      = fderiv ℝ (fderiv ℝ G) p d₀ d₀ + ∑ k, fderiv ℝ (fderiv ℝ G) p (d k) (d k) := by abel
    _ = 0 := hlap

/-- A real multiple of a monogenic function is monogenic. -/
theorem SmoothCKMonogenicOnNhd.const_smul {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hF : SmoothCKMonogenicOnNhd F Ω) (c : ℝ) :
    SmoothCKMonogenicOnNhd (fun p => c • F p) Ω := by
  obtain ⟨hs, hD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hF
  have hc : ckCoordinates (fun p => c • F p) = c • ckCoordinates F := by
    funext p; simp [ckCoordinates]
  refine (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨by rw [hc]; exact hs.const_smul c,
    fun p hp => ?_⟩
  have hd : DifferentiableAt ℝ (ckCoordinates F) p :=
    (hs.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hd' : DifferentiableAt ℝ (ckCoordinates fun p => c • F p) p := by
    rw [hc]; exact hd.const_smul c
  apply (euclideanCliffordCoordinateEquiv n).injective
  have e := euclideanCliffordCoordinateEquiv_smoothCKDirac hd
  rw [hD hp, Pi.zero_apply, map_zero] at e
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hd', hc, fderiv_const_smul hd, Pi.zero_apply,
    map_zero]
  simp only [smul_apply, map_smul, ← Finset.smul_sum, ← smul_add, ← e,
    smul_zero]

/-- **A harmonic function is the sum of a monogenic and a conjugate-monogenic function**
[BDS82, 28.2, Lemma 1, p. 215], `n + 1 ≥ 2`: for `F` with harmonic coordinates on an open
`Ω ⊆ ℝ × ℝ^{n+1}` containing with each `(t, x)` the segment from `(0, x)`, `F = F₁ + F₂` with
`(∂₀ + D) F₁ = 0` and `(∂₀ − D) F₂ = 0` on `Ω`. As the source: `g = (∂₀ − D) F` is monogenic, `h` a
monogenic primitive with `∂₀ h = g` (`exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq`), and
`F₁ = h/2`, `F₂ = F − h/2`, since `(∂₀ − D) h = 2 ∂₀ h` for monogenic `h`. -/
theorem exists_eq_add_smoothCKMonogenicOnNhd_smoothCKConjugateDirac_eq_zero (hn : 2 ≤ n + 1)
    {Ω : Set (ℝ × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : HarmonicOnNhd (ckCoordinates F ∘ ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ F₁ F₂ : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F₁ Ω ∧ (∀ p ∈ Ω, smoothCKConjugateDirac F₂ p = 0) ∧
        ∀ p, F p = F₁ p + F₂ p := by
  have hG := smoothCKMonogenicOnNhd_smoothCKConjugateDirac (by omega) hΩ hF
  obtain ⟨H, hH, hHt⟩ := exists_smoothCKMonogenicOnNhd_smoothCKTimeDerivative_eq hn hΩ hseg hG
  refine ⟨fun p => (1 / 2 : ℝ) • H p, fun p => F p - (1 / 2 : ℝ) • H p,
    hH.const_smul hΩ _, fun p hp => ?_, fun p => by rw [add_sub_cancel]⟩
  obtain ⟨hHs, hHD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hH
  have hdH : DifferentiableAt ℝ (ckCoordinates H) p :=
    (hHs.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
  have hdF : DifferentiableAt ℝ (ckCoordinates F) p := by
    have hy : (ckSpaceEquiv (n + 1)).symm p ∈ ckSpaceEquiv (n + 1) ⁻¹' Ω := by simpa using hp
    have h := (contDiffAt_of_harmonicAt_pi (by omega) (hF _ hy)).comp p
      (ckSpaceEquiv (n + 1)).symm.contDiff.contDiffAt
    rw [show (ckCoordinates F ∘ ckSpaceEquiv (n + 1)) ∘ (ckSpaceEquiv (n + 1)).symm =
      ckCoordinates F from funext fun x => by simp] at h
    exact h.differentiableAt (by simp)
  have hc : ckCoordinates (fun p => F p - (1 / 2 : ℝ) • H p) =
      ckCoordinates F - (1 / 2 : ℝ) • ckCoordinates H := by
    funext q; simp [ckCoordinates]
  have hd : DifferentiableAt ℝ (ckCoordinates fun p => F p - (1 / 2 : ℝ) • H p) p := by
    rw [hc]; exact hdF.sub (hdH.const_smul _)
  have eD := euclideanCliffordCoordinateEquiv_smoothCKDirac hdH
  rw [hHD hp, Pi.zero_apply, map_zero] at eD
  have eT := euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative hdH
  rw [hHt p hp, euclideanCliffordCoordinateEquiv_smoothCKConjugateDirac hdF] at eT
  apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKConjugateDirac hd, hc,
    fderiv_sub hdF (hdH.const_smul _), fderiv_const_smul hdH, map_zero]
  simp only [sub_apply, smul_apply, map_sub, map_smul,
    Finset.sum_sub_distrib, ← Finset.smul_sum]
  have hsum : ∑ j, cliffordCoordinateMulι j
      (fderiv ℝ (ckCoordinates H) p ((0 : ℝ), standardBasisVector j)) =
        -fderiv ℝ (ckCoordinates H) p ((1 : ℝ), (0 : EuclideanPoint (n + 1))) :=
    eq_neg_of_add_eq_zero_right eD.symm
  rw [hsum, ← eT]
  module

end Split

end CliffordAnalysis
