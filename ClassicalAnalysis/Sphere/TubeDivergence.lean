/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.BallDivergence

/-!
# The divergence theorem on tubes `[c, d] × B_ρ`

[DSS92, II.5.4, proof of Theorem 5.4.2, p. 276]: the source computes `⟨L_k(f), φ⟩` as the flux
of `ϕ dσ f` through the boundary of the tubes `V_n = B(0, 1/n) × U` about a compact piece of the
axis `ℝ^q`, `q = 1`, which consists of the sphere bundle `S_ρ × U` and the two end caps. This
module gives the underlying divergence theorem, for a field on `ℝ × ℝⁿ` split into an `x`-part
`Ψ(t, x) ∈ L(ℝⁿ, V)` and a `t`-part `h(t, x) ∈ V`, with divergence
`div (Ψ, h) = div_x Ψ(t, ·) + ∂ₜ h`. The flux through the boundary of `(c, d) × B_ρ` is

`tubeFlux Ψ h c d ρ = ∫_c^d ρ^{n−1} ∫_{S^{n−1}} Ψ(t, ρω) ω dσ dt + ∫_{B_ρ} (h(d, x) − h(c, x)) dx`

(`tubeFlux`: the sphere bundle, then the caps with their outward normals `±e_t`). For `Ψ`, `h` of
class `C¹` on an open `W`, divergence free there:

* `tubeTDeriv`, `tubeTDeriv_eq_fderiv`, `continuousOn_tubeTDeriv`, `hasDerivAt_tubeTDeriv` — the
  `t`-derivative `∂ₜ h`, continuous where `h` is `C¹`.
* `integral_integral_deriv_eq` — Fubini and the fundamental theorem of calculus in `t`:
  `∫_a^b ∫_S ∂ₜ h = ∫_S (h(b, ·) − h(a, ·))` for `S` inside a compact `C` with `[a, b] × C ⊆ W`.
* `tubeFlux_eq_zero` — **Cauchy's theorem on solid tubes**: if the closed tube `[a, b] × B̄_ρ`
  lies in `W`, the flux vanishes; by the divergence theorem on balls in each slice.
* `tubeFlux_eq_of_shell` — **the flux does not depend on the radius**: if `[c, d] × {ρ₁ ≤ |x| ≤ ρ₂}`
  lies in `W` (the axis may be excluded), the fluxes through the tubes of radii `ρ₁` and `ρ₂`
  agree; by the divergence theorem on annuli in each slice, the caps differing by the annulus.
* `tubeFlux_add` — additivity in the interval; hence `tubeFlux_eq_of_cylinder_right`,
  `tubeFlux_eq_of_cylinder_left`: **the flux does not depend on the end caps** as long as they
  move inside `W`.
* `tendsto_setIntegral_ball_zero` — **the caps are negligible**: `∫_{B_ρ} g → 0` as `ρ → 0+`.
* `continuousOn_sphereFlux_slice` — the flux through the sphere bundle is continuous in `t`.

## Deviations from the source

The source takes the boundary integral over `∂V_n` for granted; here it is the explicit sum of the
sphere-bundle and cap integrals, and the divergence theorem is proved slice by slice from the one
on balls and annuli (`ClassicalAnalysis/Sphere/BallDivergence.lean`), with Fubini, rather than on the tube as a
manifold with corners.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory

namespace ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The flux through the boundary of the tube `(c, d) × B_ρ`**: the sphere bundle
`∫_c^d ρ^{n−1} ∫ Ψ(t, ρω) ω dσ dt` and the end caps `∫_{B_ρ} (h(d, x) − h(c, x)) dx`. -/
def tubeFlux (Ψ : ℝ × 𝔼 → 𝔼 →L[ℝ] V) (h : ℝ × 𝔼 → V) (c d ρ : ℝ) : V :=
  (∫ t in c..d, sphereFlux (fun x => Ψ (t, x)) ρ) + ∫ x in ball (0 : 𝔼) ρ, (h (d, x) - h (c, x))

/-- The `t`-derivative `∂ₜ h(t, x)`. -/
def tubeTDeriv (h : ℝ × 𝔼 → V) (p : ℝ × 𝔼) : V :=
  deriv (fun t => h (t, p.2)) p.1

section Smooth

variable {Ψ : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] V}
  {h : ℝ × EuclideanSpace ℝ (Fin n) → V} {W : Set (ℝ × EuclideanSpace ℝ (Fin n))}

theorem tubeTDeriv_eq_fderiv (hW : IsOpen W) (hh : ContDiffOn ℝ 1 h W) {p : ℝ × 𝔼} (hp : p ∈ W) :
    tubeTDeriv h p = fderiv ℝ h p (1, 0) := by
  have hd : HasFDerivAt h (fderiv ℝ h p) p :=
    ((hh.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (t, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hc := hd.comp_hasDerivAt (x := p.1) (by simpa using hl)
  exact hc.deriv

theorem continuousOn_tubeTDeriv (hW : IsOpen W) (hh : ContDiffOn ℝ 1 h W) :
    ContinuousOn (tubeTDeriv h) W := by
  have h1 : ContinuousOn (fun p => fderiv ℝ h p (1, 0)) W :=
    (hh.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  exact h1.congr fun p hp => tubeTDeriv_eq_fderiv hW hh hp

theorem hasDerivAt_tubeTDeriv (hW : IsOpen W) (hh : ContDiffOn ℝ 1 h W) {p : ℝ × 𝔼} (hp : p ∈ W) :
    HasDerivAt (fun t => h (t, p.2)) (tubeTDeriv h p) p.1 := by
  have hd : DifferentiableAt ℝ h p :=
    (hh.contDiffAt (hW.mem_nhds hp)).differentiableAt one_ne_zero
  have hl : DifferentiableAt ℝ (fun t : ℝ => (t, p.2)) p.1 :=
    differentiableAt_id.prodMk (differentiableAt_const _)
  exact (hd.comp p.1 hl).hasDerivAt

/-- **Fubini and the fundamental theorem of calculus in `t`**: for `S` measurable inside a compact
`C` with `[a, b] × C ⊆ W`, `∫_a^b ∫_S ∂ₜ h = ∫_S (h(b, ·) − h(a, ·))`. -/
theorem integral_integral_deriv_eq [CompleteSpace V]
    (hW : IsOpen W) (hh : ContDiffOn ℝ 1 h W) {a b : ℝ}
    (hab : a ≤ b) {S C : Set 𝔼} (hS : MeasurableSet S) (hC : IsCompact C) (hSC : S ⊆ C)
    (hsub : Icc a b ×ˢ C ⊆ W) :
    ∫ t in a..b, ∫ x in S, tubeTDeriv h (t, x) = ∫ x in S, (h (b, x) - h (a, x)) := by
  have hD := continuousOn_tubeTDeriv hW hh
  have hK : IsCompact (Icc a b ×ˢ C) := isCompact_Icc.prod hC
  have hint : IntegrableOn (tubeTDeriv h) (Ioc a b ×ˢ S) :=
    ((hD.mono hsub).integrableOn_compact hK).mono_set (prod_mono Ioc_subset_Icc_self hSC)
  have hint' : Integrable (Function.uncurry fun t x => tubeTDeriv h (t, x))
      ((volume.restrict (Ioc a b)).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint
  rw [intervalIntegral.integral_of_le hab, integral_integral_swap hint']
  refine setIntegral_congr_fun hS fun x hx => ?_
  rw [← intervalIntegral.integral_of_le hab]
  have hmem : ∀ t ∈ uIcc a b, (t, x) ∈ W := fun t ht =>
    hsub ⟨by rw [uIcc_of_le hab] at ht; exact ht, hSC hx⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => h (t, x))
    (fun t ht => ?_) ?_
  · exact hasDerivAt_tubeTDeriv hW hh (hmem t ht)
  · refine ContinuousOn.intervalIntegrable ?_
    exact hD.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht => hmem t ht

/-- **The flux through the sphere bundle is continuous in `t`** on `[a, b]`, for `Ψ` continuous
on `W ⊇ [a, b] × S_ρ`. -/
theorem continuousOn_sphereFlux_slice (hΨ : ContinuousOn Ψ W) {a b ρ : ℝ}
    (hsub : ∀ t ∈ Icc a b, ∀ ω : unitSphere n, (t, ρ • (ω : 𝔼)) ∈ W) :
    ContinuousOn (fun t => sphereFlux (fun x => Ψ (t, x)) ρ) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (Function.uncurry fun (t : Icc a b) (ω : unitSphere n) =>
      ρ ^ (n - 1) • Ψ ((t : ℝ), ρ • (ω : 𝔼)) ω) := by
    have hm : Continuous fun q : Icc a b × unitSphere n => ((q.1 : ℝ), ρ • (q.2 : 𝔼)) := by
      fun_prop
    have hΨ' : Continuous fun q : Icc a b × unitSphere n => Ψ ((q.1 : ℝ), ρ • (q.2 : 𝔼)) :=
      hΨ.comp_continuous hm fun q => hsub q.1 q.1.2 q.2
    exact continuous_const.smul (hΨ'.clm_apply (continuous_subtype_val.comp continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure n) hc isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

/-- **Cauchy's theorem on solid tubes**: if the closed tube `[a, b] × B̄_ρ` lies in `W`, where
`Ψ`, `h` are of class `C¹` and `div_x Ψ + ∂ₜ h = 0`, the flux through its boundary vanishes. -/
theorem tubeFlux_eq_zero [CompleteSpace V] (hn : 0 < n) (hW : IsOpen W) (hΨ : ContDiffOn ℝ 1 Ψ W)
    (hh : ContDiffOn ℝ 1 h W)
    (hdiv : ∀ p ∈ W, ballDiv (fun x => Ψ (p.1, x)) p.2 + tubeTDeriv h p = 0) {a b ρ : ℝ}
    (hab : a ≤ b) (hρ : 0 < ρ) (hsub : Icc a b ×ˢ closedBall (0 : 𝔼) ρ ⊆ W) :
    tubeFlux Ψ h a b ρ = 0 := by
  have hslice : ∀ t ∈ Icc a b, sphereFlux (fun x => Ψ (t, x)) ρ =
      -∫ x in ball (0 : 𝔼) ρ, tubeTDeriv h (t, x) := fun t ht => by
    have hU : IsOpen {x : 𝔼 | (t, x) ∈ W} :=
      hW.preimage (continuous_const.prodMk continuous_id)
    have hΨt : ContDiffOn ℝ 1 (fun x => Ψ (t, x)) {x : 𝔼 | (t, x) ∈ W} :=
      hΨ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => hx
    rw [← integral_ball_ballDiv hn hU hΨt hρ fun x hx => hsub ⟨ht, hx⟩, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_ball fun x hx => ?_
    exact eq_neg_of_add_eq_zero_left (hdiv (t, x) (hsub ⟨ht, ball_subset_closedBall hx⟩))
  have hfub := integral_integral_deriv_eq hW hh hab measurableSet_ball
    (isCompact_closedBall (0 : 𝔼) ρ) ball_subset_closedBall hsub
  rw [tubeFlux, intervalIntegral.integral_congr (g := fun t =>
      -∫ x in ball (0 : 𝔼) ρ, tubeTDeriv h (t, x)) (fun t ht => by
        rw [uIcc_of_le hab] at ht; exact hslice t ht),
    intervalIntegral.integral_neg, hfub, neg_add_cancel]

/-- **The flux does not depend on the radius** [DSS92, II.5.4, proof of Theorem 5.4.2, p. 276]:
if the shell `[c, d] × {ρ₁ ≤ |x| ≤ ρ₂}` lies in `W`, where `Ψ`, `h` are of class `C¹` and
divergence free, and the caps are integrable, the fluxes through the tubes of radii `ρ₁`, `ρ₂`
agree; the axis `{|x| = 0}` need not lie in `W`. -/
theorem tubeFlux_eq_of_shell [CompleteSpace V]
    (hn : 0 < n) (hW : IsOpen W) (hΨ : ContDiffOn ℝ 1 Ψ W)
    (hh : ContDiffOn ℝ 1 h W)
    (hdiv : ∀ p ∈ W, ballDiv (fun x => Ψ (p.1, x)) p.2 + tubeTDeriv h p = 0) {c d ρ₁ ρ₂ : ℝ}
    (hcd : c ≤ d) (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂)
    (hsub : Icc c d ×ˢ {x : 𝔼 | ‖x‖ ∈ Icc ρ₁ ρ₂} ⊆ W)
    (hcap : IntegrableOn (fun x => h (d, x) - h (c, x)) (ball (0 : 𝔼) ρ₂)) :
    tubeFlux Ψ h c d ρ₂ = tubeFlux Ψ h c d ρ₁ := by
  set A : Set 𝔼 := {x : 𝔼 | ρ₁ < ‖x‖ ∧ ‖x‖ < ρ₂} with hA
  have hAm : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hCc : IsCompact {x : 𝔼 | ‖x‖ ∈ Icc ρ₁ ρ₂} := by
    have : {x : 𝔼 | ‖x‖ ∈ Icc ρ₁ ρ₂} = closedBall 0 ρ₂ ∩ {x | ρ₁ ≤ ‖x‖} := by
      ext x; simp [mem_Icc, and_comm]
    rw [this]
    exact (isCompact_closedBall 0 ρ₂).inter_right (isClosed_le continuous_const continuous_norm)
  have hAC : A ⊆ {x : 𝔼 | ‖x‖ ∈ Icc ρ₁ ρ₂} := fun x hx => ⟨hx.1.le, hx.2.le⟩
  -- each slice: the divergence theorem on the annulus
  have hslice : ∀ t ∈ Icc c d, sphereFlux (fun x => Ψ (t, x)) ρ₂ -
      sphereFlux (fun x => Ψ (t, x)) ρ₁ = -∫ x in A, tubeTDeriv h (t, x) := fun t ht => by
    have hU : IsOpen {x : 𝔼 | (t, x) ∈ W} :=
      hW.preimage (continuous_const.prodMk continuous_id)
    have hΨt : ContDiffOn ℝ 1 (fun x => Ψ (t, x)) {x : 𝔼 | (t, x) ∈ W} :=
      hΨ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun x hx => hx
    rw [← integral_annulus_ballDiv hn hU hΨt h1 h12 fun x hx => hsub ⟨ht, hx⟩, ← integral_neg]
    refine setIntegral_congr_fun hAm fun x hx => ?_
    exact eq_neg_of_add_eq_zero_left (hdiv (t, x) (hsub ⟨ht, hAC hx⟩))
  -- the sphere bundles
  have hlat : ∀ ρ, ρ₁ ≤ ρ → ρ ≤ ρ₂ →
      IntervalIntegrable (fun t => sphereFlux (fun x => Ψ (t, x)) ρ) volume c d := fun ρ hρ₁ hρ₂ =>
    (continuousOn_sphereFlux_slice hΨ.continuousOn fun t ht ω => hsub ⟨ht, by
      rw [mem_ofPred_eq, norm_smul, norm_coe_unitSphere, mul_one, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      exact ⟨hρ₁, hρ₂⟩⟩).intervalIntegrable_of_Icc hcd
  have hfub := integral_integral_deriv_eq hW hh hcd hAm hCc hAC hsub
  have hlatd : (∫ t in c..d, sphereFlux (fun x => Ψ (t, x)) ρ₂) -
      ∫ t in c..d, sphereFlux (fun x => Ψ (t, x)) ρ₁ =
        -∫ x in A, (h (d, x) - h (c, x)) := by
    rw [← intervalIntegral.integral_sub (hlat ρ₂ h12.le le_rfl) (hlat ρ₁ le_rfl h12.le),
      intervalIntegral.integral_congr (g := fun t => -∫ x in A, tubeTDeriv h (t, x)) (fun t ht => by
        rw [uIcc_of_le hcd] at ht; exact hslice t ht),
      intervalIntegral.integral_neg, hfub]
  -- the caps differ by the annulus
  have hsph : (ball (0 : 𝔼) ρ₂ \ ball 0 ρ₁ : Set 𝔼) =ᵐ[volume] A := by
    have hnt : Nontrivial 𝔼 := by
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      infer_instance
    refine (ae_eq_set).2 ⟨?_, ?_⟩
    · refine measure_mono_null (t := sphere (0 : 𝔼) ρ₁) (fun x hx => ?_)
        (Measure.addHaar_sphere volume (0 : 𝔼) ρ₁)
      obtain ⟨⟨hx2, hx1⟩, hxA⟩ := hx
      simp only [mem_ball_zero_iff, not_lt] at hx2 hx1
      rw [mem_sphere_zero_iff_norm]
      by_contra hne
      exact hxA ⟨lt_of_le_of_ne hx1 (Ne.symm hne), hx2⟩
    · have : A \ (ball (0 : 𝔼) ρ₂ \ ball 0 ρ₁) = ∅ := by
        ext x
        constructor
        · rintro ⟨⟨hx1, hx2⟩, hx⟩
          exact hx ⟨mem_ball_zero_iff.2 hx2, fun hb => lt_asymm hx1 (mem_ball_zero_iff.1 hb)⟩
        · intro hx; exact hx.elim
      rw [this, measure_empty]
  have hcaps : (∫ x in ball (0 : 𝔼) ρ₂, (h (d, x) - h (c, x))) =
      (∫ x in ball (0 : 𝔼) ρ₁, (h (d, x) - h (c, x))) + ∫ x in A, (h (d, x) - h (c, x)) := by
    have hsplit : ball (0 : 𝔼) ρ₂ = ball 0 ρ₁ ∪ (ball 0 ρ₂ \ ball 0 ρ₁) := by
      rw [union_sdiff_cancel (ball_subset_ball h12.le)]
    rw [hsplit, setIntegral_union disjoint_sdiff_right
      (measurableSet_ball.diff measurableSet_ball)
      (hcap.mono_set (ball_subset_ball h12.le)) (hcap.mono_set sdiff_subset),
      setIntegral_congr_set hsph]
  rw [tubeFlux, tubeFlux, hcaps]
  have := hlatd
  rw [sub_eq_iff_eq_add] at this
  rw [this]
  abel

/-- **Additivity in the interval**: the fluxes through `(c, d) × B_ρ` and `(d, e) × B_ρ` add up to
the flux through `(c, e) × B_ρ`. -/
theorem tubeFlux_add {Ψ : ℝ × 𝔼 → 𝔼 →L[ℝ] V} {h : ℝ × 𝔼 → V} {c d e ρ : ℝ}
    (h₁ : IntervalIntegrable (fun t => sphereFlux (fun x => Ψ (t, x)) ρ) volume c d)
    (h₂ : IntervalIntegrable (fun t => sphereFlux (fun x => Ψ (t, x)) ρ) volume d e)
    (hc : IntegrableOn (fun x => h (c, x)) (ball (0 : 𝔼) ρ))
    (hd : IntegrableOn (fun x => h (d, x)) (ball (0 : 𝔼) ρ))
    (he : IntegrableOn (fun x => h (e, x)) (ball (0 : 𝔼) ρ)) :
    tubeFlux Ψ h c e ρ = tubeFlux Ψ h c d ρ + tubeFlux Ψ h d e ρ := by
  rw [tubeFlux, tubeFlux, tubeFlux, ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    integral_sub he hc, integral_sub hd hc, integral_sub he hd]
  abel

/-- **The far end cap can move** inside `W`: for `c ≤ d₁ ≤ d₂` with `[d₁, d₂] × B̄_ρ ⊆ W`,
`[c, d₂] × S_ρ ⊆ W` and the cap at `c` integrable, the fluxes through `(c, d₁) × B_ρ` and
`(c, d₂) × B_ρ` agree. -/
theorem tubeFlux_eq_of_cylinder_right [CompleteSpace V]
    (hn : 0 < n) (hW : IsOpen W) (hΨ : ContDiffOn ℝ 1 Ψ W)
    (hh : ContDiffOn ℝ 1 h W)
    (hdiv : ∀ p ∈ W, ballDiv (fun x => Ψ (p.1, x)) p.2 + tubeTDeriv h p = 0) {c d₁ d₂ ρ : ℝ}
    (hcd : c ≤ d₁) (hd : d₁ ≤ d₂) (hρ : 0 < ρ)
    (hcyl : Icc d₁ d₂ ×ˢ closedBall (0 : 𝔼) ρ ⊆ W)
    (hlat : ∀ t ∈ Icc c d₂, ∀ ω : unitSphere n, (t, ρ • (ω : 𝔼)) ∈ W)
    (hc : IntegrableOn (fun x => h (c, x)) (ball (0 : 𝔼) ρ)) :
    tubeFlux Ψ h c d₂ ρ = tubeFlux Ψ h c d₁ ρ := by
  have hcont := continuousOn_sphereFlux_slice hΨ.continuousOn hlat
  have hcap : ∀ t ∈ Icc d₁ d₂, IntegrableOn (fun x => h (t, x)) (ball (0 : 𝔼) ρ) := fun t ht =>
    ((hh.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => hcyl ⟨ht, hx⟩).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [tubeFlux_add ((hcont.mono (Icc_subset_Icc le_rfl hd)).intervalIntegrable_of_Icc hcd)
    ((hcont.mono (Icc_subset_Icc hcd le_rfl)).intervalIntegrable_of_Icc hd) hc
    (hcap d₁ ⟨le_rfl, hd⟩) (hcap d₂ ⟨hd, le_rfl⟩),
    tubeFlux_eq_zero hn hW hΨ hh hdiv hd hρ hcyl, add_zero]

/-- **The near end cap can move** inside `W`: for `c₁ ≤ c₂ ≤ d` with `[c₁, c₂] × B̄_ρ ⊆ W`,
`[c₁, d] × S_ρ ⊆ W` and the cap at `d` integrable, the fluxes through `(c₁, d) × B_ρ` and
`(c₂, d) × B_ρ` agree. -/
theorem tubeFlux_eq_of_cylinder_left [CompleteSpace V]
    (hn : 0 < n) (hW : IsOpen W) (hΨ : ContDiffOn ℝ 1 Ψ W)
    (hh : ContDiffOn ℝ 1 h W)
    (hdiv : ∀ p ∈ W, ballDiv (fun x => Ψ (p.1, x)) p.2 + tubeTDeriv h p = 0) {c₁ c₂ d ρ : ℝ}
    (hc : c₁ ≤ c₂) (hcd : c₂ ≤ d) (hρ : 0 < ρ)
    (hcyl : Icc c₁ c₂ ×ˢ closedBall (0 : 𝔼) ρ ⊆ W)
    (hlat : ∀ t ∈ Icc c₁ d, ∀ ω : unitSphere n, (t, ρ • (ω : 𝔼)) ∈ W)
    (hd : IntegrableOn (fun x => h (d, x)) (ball (0 : 𝔼) ρ)) :
    tubeFlux Ψ h c₁ d ρ = tubeFlux Ψ h c₂ d ρ := by
  have hcont := continuousOn_sphereFlux_slice hΨ.continuousOn hlat
  have hcap : ∀ t ∈ Icc c₁ c₂, IntegrableOn (fun x => h (t, x)) (ball (0 : 𝔼) ρ) := fun t ht =>
    ((hh.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx => hcyl ⟨ht, hx⟩).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  rw [tubeFlux_add ((hcont.mono (Icc_subset_Icc le_rfl hcd)).intervalIntegrable_of_Icc
    hc) ((hcont.mono (Icc_subset_Icc hc le_rfl)).intervalIntegrable_of_Icc hcd)
    (hcap c₁ ⟨le_rfl, hc⟩) (hcap c₂ ⟨hc, le_rfl⟩) hd,
    tubeFlux_eq_zero hn hW hΨ hh hdiv hc hρ hcyl, zero_add]

/-- **The caps are negligible** as the radius tends to `0`: for `g` continuous on `B̄_{ρ₀}`,
`∫_{B_ρ} g → 0` as `ρ → 0+`, `n > 0`. -/
theorem tendsto_setIntegral_ball_zero (hn : 0 < n) {g : EuclideanSpace ℝ (Fin n) → V} {ρ₀ : ℝ}
    (hρ₀ : 0 < ρ₀) (hg : ContinuousOn g (closedBall 0 ρ₀)) :
    Tendsto (fun ρ => ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) ρ, g x) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ₀).exists_bound_of_continuousOn hg
  have hvol : ∀ ρ : ℝ, 0 < ρ → volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) ρ) =
      ρ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := fun ρ hρ => by
    rw [measureReal_def, Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), measureReal_def]
  have hpow : Tendsto (fun ρ : ℝ => ρ ^ n) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hn.ne'] using (continuous_pow n).tendsto (0 : ℝ)
  have hlim : Tendsto
      (fun ρ : ℝ => M * (ρ ^ n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hpow.mul_const _).const_mul M).mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT hρ₀] with ρ hρ
  rw [← hvol ρ hρ.1]
  exact norm_setIntegral_le_of_norm_le_const measure_ball_lt_top fun x hx =>
    hM x (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ.2.le) hx)

end Smooth

end ClassicalAnalysis
