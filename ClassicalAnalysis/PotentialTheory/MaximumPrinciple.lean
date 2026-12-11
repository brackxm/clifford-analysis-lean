/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import ClassicalAnalysis.PotentialTheory.PoissonKernel

/-!
# The weak maximum principle

Clifford-free statements on a finite-dimensional real inner product space `E`, offered to mathlib
as they stand (`plan.md` §4, M2).

* **Second-order necessary condition at a maximum** (`deriv_deriv_nonpos_of_isLocalMax`,
  `fderiv_fderiv_apply_self_nonpos_of_isLocalMax`, `laplacian_nonpos_of_isLocalMax`): mathlib's
  `DerivativeTest` has the sufficient conditions only; the necessary one follows from them, since
  `f'' > 0` at a maximum would make it also a minimum, so `f` locally constant and `f'' = 0`.
* **The weak maximum principle** (`le_of_forall_frontier_le`): `Δu ≥ 0` on a bounded open `Ω`,
  `u` continuous on `closure Ω` and `≤ M` on `frontier Ω` give `u ≤ M` on `closure Ω`; for
  harmonic `u`, `|u| ≤ M` on the frontier bounds `|u|` on the closure
  (`abs_le_of_forall_frontier_abs_le`), and two harmonic functions equal on the frontier are equal
  on the closure (`eqOn_closure_of_eqOn_frontier`).
* **With boundary limits** (`le_zero_of_tendsto_frontier`, `eq_zero_of_tendsto_frontier`): on an
  open `Ω`, bounded or not, `u → 0` at the frontier from inside and at infinity within `Ω` replaces
  continuity on the closure.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Laplacian InnerProductSpace

namespace ClassicalAnalysis

/-- **Second-derivative test, necessary half**: at a local maximum of `f : ℝ → ℝ` continuous
there, `f'' ≤ 0` (with mathlib's junk value `0` when `f'` is not differentiable). -/
theorem deriv_deriv_nonpos_of_isLocalMax {f : ℝ → ℝ} {x₀ : ℝ} (h : IsLocalMax f x₀)
    (hc : ContinuousAt f x₀) : deriv (deriv f) x₀ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd : DifferentiableAt ℝ (deriv f) x₀ := differentiableAt_of_deriv_ne_zero hpos.ne'
  have h0 : deriv f x₀ = 0 := h.deriv_eq_zero
  have hmin : IsLocalMin f x₀ := isLocalMin_of_deriv_deriv_pos hpos h0 hc
  have hconst : ∀ᶠ x in 𝓝 x₀, f x = f x₀ := by
    filter_upwards [h, hmin] with x h1 h2
    exact le_antisymm h1 h2
  have hd0 : deriv f =ᶠ[𝓝 x₀] fun _ => 0 := by
    filter_upwards [hconst.eventually_nhds] with x hx
    have hx' : f =ᶠ[𝓝 x] fun _ => f x₀ := hx
    rw [hx'.deriv_eq]
    simp
  rw [hd0.deriv_eq] at hpos
  simp at hpos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a local maximum of a `C²` function, every second directional derivative is `≤ 0`: restrict
to the line `t ↦ p + t e`. -/
theorem fderiv_fderiv_apply_self_nonpos_of_isLocalMax {v : E → ℝ} {p : E} (h : IsLocalMax v p)
    (hv : ContDiffAt ℝ 2 v p) (e : E) : fderiv ℝ (fderiv ℝ v) p e e ≤ 0 := by
  set g : ℝ → ℝ := fun t => v (p + t • e)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => p + s • e) e t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const e).const_add p
  have hg : IsLocalMax g 0 := by
    have h' : IsLocalMax v (p + (0 : ℝ) • e) := by simpa using h
    exact IsLocalMax.comp_continuous (g := fun s : ℝ => p + s • e) h' (hline 0).continuousAt
  have hvd : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ v y :=
    (hv.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hvd' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ v (p + t • e) := by
    have := (hline 0).continuousAt.tendsto.eventually (by simpa using hvd)
    simpa using this
  have hdg : deriv g =ᶠ[𝓝 0] fun t => fderiv ℝ v (p + t • e) e := by
    filter_upwards [hvd'] with t ht
    exact (ht.hasFDerivAt.comp_hasDerivAt t (hline t)).deriv
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) p :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hL : HasDerivAt (fun t : ℝ => fderiv ℝ v (p + t • e)) (fderiv ℝ (fderiv ℝ v) p e) 0 := by
    exact hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hline 0) (by simp)
  have hL' : HasDerivAt (fun t : ℝ => fderiv ℝ v (p + t • e) e)
      (fderiv ℝ (fderiv ℝ v) p e e) 0 := hL.clm_apply (hasDerivAt_const 0 e) |>.congr_deriv (by simp)
  have hgc : ContinuousAt g 0 := by
    exact hv.continuousAt.comp_of_eq (hline 0).continuousAt (by simp)
  have := deriv_deriv_nonpos_of_isLocalMax hg hgc
  rwa [hdg.deriv_eq, hL'.deriv] at this

variable [FiniteDimensional ℝ E]

/-- At a local maximum of a `C²` function, `Δv ≤ 0`. -/
theorem laplacian_nonpos_of_isLocalMax {v : E → ℝ} {p : E} (h : IsLocalMax v p)
    (hv : ContDiffAt ℝ 2 v p) : Δ v p ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  exact fderiv_fderiv_apply_self_nonpos_of_isLocalMax h hv _

/-- `Δ ‖x‖² = 2 dim E`. -/
theorem laplacian_norm_sq (x : E) :
    Δ (fun y : E => ‖y‖ ^ 2) x = 2 * Module.finrank ℝ E := by
  have h1 : ∀ᶠ y in 𝓝 x, HasFDerivAt (fun y : E => ‖y‖ ^ 2) (innerSL ℝ ((2 : ℝ) • y)) y :=
    Eventually.of_forall fun y => by
      convert (hasStrictFDerivAt_norm_sq y).hasFDerivAt using 1
      ext z; simp
  have h2 : HasFDerivAt (fun y : E => (2 : ℝ) • y) ((2 : ℝ) • ContinuousLinearMap.id ℝ E) x :=
    ((ContinuousLinearMap.id ℝ E).hasFDerivAt).const_smul (2 : ℝ)
  rw [laplacian_eq_sum_inner_of_hasFDerivAt h1 h2 (stdOrthonormalBasis ℝ E),
    sum_inner_smul_id]
  simp

/-- **The weak maximum principle**: a `C²` function with `Δu ≥ 0` on a bounded open set,
continuous on its closure, is bounded by its supremum on the frontier.  At an interior maximum of
`u + ε‖x‖²` the Laplacian would be both `≤ 0` and `≥ 2ε dim E > 0`; let `ε → 0`. -/
theorem le_of_forall_frontier_le [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : E → ℝ} (hc : ContinuousOn u (closure Ω))
    (h2 : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hΔ : ∀ x ∈ Ω, 0 ≤ Δ u x) {M : ℝ}
    (hM : ∀ x ∈ frontier Ω, u x ≤ M) {x₀ : E} (hx₀ : x₀ ∈ closure Ω) : u x₀ ≤ M := by
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨R, hR⟩ := hb.closure.exists_norm_le
  have hkey : ∀ ε > 0, u x₀ ≤ M + ε * R ^ 2 := by
    intro ε hε
    set v : E → ℝ := fun x => u x + ε * ‖x‖ ^ 2
    have hvc : ContinuousOn v (closure Ω) := hc.add (by fun_prop)
    obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨x₀, hx₀⟩ hvc
    have hp : p ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      refine ⟨hpK, fun hpΩ => ?_⟩
      have hloc : IsLocalMax v p :=
        Filter.mem_of_superset (hΩ.mem_nhds hpΩ) fun y hy => hpmax (subset_closure hy)
      have hq : ContDiffAt ℝ 2 (fun x : E => ε * ‖x‖ ^ 2) p := by
        have : ContDiff ℝ 2 (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
        exact (this.const_smul ε).contDiffAt
      have hvΔ : Δ v p = Δ u p + ε * (2 * Module.finrank ℝ E) := by
        have := (h2 p hpΩ).laplacian_add hq
        rw [show v = u + fun x : E => ε * ‖x‖ ^ 2 from rfl, this]
        congr 1
        rw [show (fun x : E => ε * ‖x‖ ^ 2) = ε • fun x : E => ‖x‖ ^ 2 from rfl,
          laplacian_smul ε (contDiff_norm_sq ℝ).contDiffAt, laplacian_norm_sq]
        simp
      have hneg := laplacian_nonpos_of_isLocalMax hloc ((h2 p hpΩ).add hq)
      have hpos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
      nlinarith [hΔ p hpΩ]
    have h1 : u x₀ ≤ v x₀ := by simp only [v]; nlinarith [sq_nonneg ‖x₀‖]
    have h2' : v p ≤ M + ε * R ^ 2 := by
      have hpR : ‖p‖ ≤ R := hR p hpK
      have : ‖p‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpR 2
      simp only [v]; nlinarith [hM p hp]
    exact h1.trans ((hpmax hx₀).trans h2')
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have := hkey (δ / (R ^ 2 + 1)) (by positivity)
  have : δ / (R ^ 2 + 1) * R ^ 2 ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg R]
  linarith

/-- **The weak maximum principle for harmonic functions**, two-sided: `|u| ≤ M` on the frontier
gives `|u| ≤ M` on the closure. -/
theorem abs_le_of_forall_frontier_abs_le [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : E → ℝ} (hc : ContinuousOn u (closure Ω))
    (hu : HarmonicOnNhd u Ω) {M : ℝ} (hM : ∀ x ∈ frontier Ω, |u x| ≤ M) {x₀ : E}
    (hx₀ : x₀ ∈ closure Ω) : |u x₀| ≤ M := by
  have hΔ : ∀ x ∈ Ω, Δ u x = 0 := fun x hx => (hu x hx).2.self_of_nhds
  rw [abs_le]
  constructor
  · have := le_of_forall_frontier_le hΩ hb hc.neg (fun x hx => (hu x hx).1.neg)
      (fun x hx => by rw [laplacian_neg]; simp [hΔ x hx]) (M := M)
      (fun x hx => by simp only [Pi.neg_apply]; linarith [neg_le_of_abs_le (hM x hx)]) hx₀
    simp only [Pi.neg_apply] at this
    linarith
  · exact le_of_forall_frontier_le hΩ hb hc (fun x hx => (hu x hx).1)
      (fun x hx => (hΔ x hx).symm.le) (fun x hx => le_of_abs_le (hM x hx)) hx₀

/-- **Uniqueness for the Dirichlet problem on bounded open sets**: two functions harmonic on a bounded
open `Ω`, continuous on its closure and equal on its frontier, are equal on the closure. -/
theorem eqOn_closure_of_eqOn_frontier [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u v : E → ℝ} (hu : ContinuousOn u (closure Ω))
    (hv : ContinuousOn v (closure Ω)) (hu' : HarmonicOnNhd u Ω) (hv' : HarmonicOnNhd v Ω)
    (h : Set.EqOn u v (frontier Ω)) : Set.EqOn u v (closure Ω) := fun x hx => by
  have hw := abs_le_of_forall_frontier_abs_le hΩ hb (u := u - v) (hu.sub hv)
    (fun y hy => HarmonicAt.sub (hu' y hy) (hv' y hy)) (M := 0)
    (fun y hy => by simp [h hy]) hx
  simpa [sub_eq_zero] using hw

/-- **The weak maximum principle with boundary limits**: a `C²` function with `Δu ≥ 0` on an open
`Ω`, tending to `0` at every frontier point from inside `Ω` and at infinity within `Ω`, is `≤ 0`
on `Ω`.  The set `K = {u ≥ δ/2}` of a point with `u = δ > 0` is compact (closed by the frontier
limits, bounded by the limit at infinity), and a maximum of `u + ε‖x‖²` on `K` would be an
interior local maximum, where the Laplacian is both `≤ 0` and `≥ 2ε dim E`. -/
theorem le_zero_of_tendsto_frontier [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (h2 : ∀ x ∈ Ω, ContDiffAt ℝ 2 u x) (hΔ : ∀ x ∈ Ω, 0 ≤ Δ u x)
    (hfr : ∀ ξ ∈ frontier Ω, Tendsto u (𝓝[Ω] ξ) (𝓝 0))
    (hinf : Tendsto u (cocompact E ⊓ 𝓟 Ω) (𝓝 0)) {x₁ : E} (hx₁ : x₁ ∈ Ω) : u x₁ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  set δ := u x₁
  set K : Set E := {x | x ∈ Ω ∧ δ / 2 ≤ u x}
  have hlt : ∀ᶠ x in cocompact E ⊓ 𝓟 Ω, u x < δ / 2 :=
    hinf.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨C, hCc, hC⟩ : ∃ C, IsCompact C ∧ ∀ x ∈ Ω, x ∉ C → u x < δ / 2 := by
    rw [Filter.eventually_inf_principal, Filter.Eventually, Filter.mem_cocompact] at hlt
    obtain ⟨C, hCc, hC⟩ := hlt
    exact ⟨C, hCc, fun x hx hxC => hC hxC hx⟩
  have hKC : K ⊆ C := fun x (hx : x ∈ Ω ∧ δ / 2 ≤ u x) => by
    by_contra hxC; exact absurd hx.2 (not_le.2 (hC x hx.1 hxC))
  have hcont : ∀ x ∈ Ω, ContinuousAt u x := fun x hx => (h2 x hx).continuousAt
  have hKcl : IsClosed K := by
    refine isClosed_of_closure_subset fun y hy => ?_
    by_cases hyΩ : y ∈ Ω
    · refine ⟨hyΩ, ?_⟩
      have hK' : K ⊆ {x | δ / 2 ≤ u x} := fun x hx => hx.2
      have hy' : y ∈ closure {x | δ / 2 ≤ u x} := closure_mono hK' hy
      by_contra hneg
      push Not at hneg
      have hnb : ∀ᶠ x in 𝓝 y, u x < δ / 2 := (hcont y hyΩ).eventually (Iio_mem_nhds hneg)
      obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.1 hy' _ hnb
      exact absurd (show δ / 2 ≤ u x from hx2) (not_le.2 hx1)
    · have hyfr : y ∈ frontier Ω := by
        rw [frontier, hΩ.interior_eq]
        exact ⟨closure_mono (show K ⊆ Ω from fun x hx => hx.1) hy, hyΩ⟩
      have hev : ∀ᶠ x in 𝓝[Ω] y, u x < δ / 2 := (hfr y hyfr).eventually (Iio_mem_nhds (by linarith))
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨x, hx1, hx2⟩ := mem_closure_iff_nhds.1 hy _ hev
      exact absurd hx2.2 (not_le.2 (hx1 hx2.1))
  have hK : IsCompact K := hCc.of_isClosed_subset hKcl hKC
  obtain ⟨R, hR⟩ := hCc.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR x₁ (hKC ⟨hx₁, by simp only [δ]; linarith⟩))
  set ε : ℝ := δ / (4 * (R + 1) ^ 2) with hε
  have hεpos : 0 < ε := by positivity
  have hεR : ε * (R + 1) ^ 2 = δ / 4 := by rw [hε]; field_simp
  set v : E → ℝ := fun x => u x + ε * ‖x‖ ^ 2
  have hvc : ContinuousOn v K := fun x hx =>
    ((hcont x hx.1).add (by fun_prop : ContinuousAt (fun x : E => ε * ‖x‖ ^ 2) x)).continuousWithinAt
  have hx₁K : x₁ ∈ K := ⟨hx₁, by simp only [δ]; linarith⟩
  obtain ⟨p, hpK, hpmax⟩ := hK.exists_isMaxOn ⟨x₁, hx₁K⟩ hvc
  have hvp : δ ≤ v p := le_trans (by simp only [v, δ]; nlinarith [sq_nonneg ‖x₁‖]) (hpmax hx₁K)
  have hpR : ‖p‖ ≤ R := hR p (hKC hpK)
  have hloc : IsLocalMax v p := by
    have hball : Metric.ball p 1 ∩ Ω ∈ 𝓝 p :=
      Filter.inter_mem (Metric.ball_mem_nhds p one_pos) (hΩ.mem_nhds hpK.1)
    refine Filter.mem_of_superset hball fun x hx => ?_
    by_cases hxK : x ∈ K
    · exact hpmax hxK
    · have hux : u x < δ / 2 := by
        by_contra h; exact hxK ⟨hx.2, not_lt.1 h⟩
      have hxn : ‖x‖ ≤ R + 1 := by
        have := norm_le_norm_add_norm_sub' x p
        have h1 : ‖x - p‖ < 1 := by rw [← dist_eq_norm]; exact hx.1
        linarith
      have hsq : ‖x‖ ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hxn 2
      show v x ≤ v p
      simp only [v]
      nlinarith
  have hq : ContDiffAt ℝ 2 (fun x : E => ε * ‖x‖ ^ 2) p :=
    ((contDiff_norm_sq ℝ).const_smul ε).contDiffAt
  have hvΔ : Δ v p = Δ u p + ε * (2 * Module.finrank ℝ E) := by
    have := (h2 p hpK.1).laplacian_add hq
    rw [show v = u + fun x : E => ε * ‖x‖ ^ 2 from rfl, this]
    congr 1
    rw [show (fun x : E => ε * ‖x‖ ^ 2) = ε • fun x : E => ‖x‖ ^ 2 from rfl,
      laplacian_smul ε (contDiff_norm_sq ℝ).contDiffAt, laplacian_norm_sq]
    simp
  have hneg := laplacian_nonpos_of_isLocalMax hloc ((h2 p hpK.1).add hq)
  have hdim : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  nlinarith [hΔ p hpK.1]

/-- **Uniqueness with boundary limits**: a function harmonic on an open `Ω`, tending to `0` at every
frontier point from inside `Ω` and at infinity within `Ω`, vanishes on `Ω`. -/
theorem eq_zero_of_tendsto_frontier [Nontrivial E] {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : HarmonicOnNhd u Ω) (hfr : ∀ ξ ∈ frontier Ω, Tendsto u (𝓝[Ω] ξ) (𝓝 0))
    (hinf : Tendsto u (cocompact E ⊓ 𝓟 Ω) (𝓝 0)) {x : E} (hx : x ∈ Ω) : u x = 0 := by
  have hΔ : ∀ y ∈ Ω, Δ u y = 0 := fun y hy => (hu y hy).2.self_of_nhds
  refine le_antisymm (le_zero_of_tendsto_frontier hΩ (fun y hy => (hu y hy).1)
    (fun y hy => (hΔ y hy).symm.le) hfr hinf hx) ?_
  have := le_zero_of_tendsto_frontier hΩ (u := fun y => -u y) (fun y hy => (hu y hy).1.neg)
    (fun y hy => by rw [show (fun y => -u y) = -u from rfl, laplacian_neg]; simp [hΔ y hy])
    (fun ξ hξ => by simpa using (hfr ξ hξ).neg) (by simpa using hinf.neg) hx
  simpa using this

end ClassicalAnalysis
