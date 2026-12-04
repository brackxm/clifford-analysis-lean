/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CanonicalExtension
public import CliffordAnalysis.Harmonic.WeylLemma
public import CliffordAnalysis.Harmonic.UniqueContinuation

/-!
# Solutions of `D F = δ(x_k) ⊗ e_k φ` and their boundary values

[BDS82, 27.3, p. 210]: if `F` solves `D F = δ(x₀) ⊗ T`, then `F` is the canonical extension of
`f = F|Ω ∖ Ω̃`, which is monogenic off the hyperplane, and `BV f = T`. Here for `F` locally
integrable and `T = e_k φ` with `φ` continuous on the hyperplane `x_k = 0`, in the model `ℝ^{n+1}`,
`D = ∑ eᵢ ∂ᵢ`, of the library:

* `exists_smoothMonogenicOnNhd_ae_eq_of_integral_eq_jump` — `F` agrees almost everywhere with a
  function monogenic on `Ω ∩ {x_k ≠ 0}`: off the hyperplane the right-hand side vanishes and Weyl's
  lemma (`exists_smoothMonogenicOnNhd_ae_eq_of_integral_sum_fderiv_smul_eq_zero`) applies;
* `jump_eq_of_integral_eq_jump` — **the boundary value is the jump**: for `f` `C¹` and monogenic
  on `Ω ∩ {x_k ≠ 0}` with continuous extensions `f₊`, `f₋` up to the hyperplane from both sides,
  `D f = δ(x_k) ⊗ e_k φ` weakly forces `f₊ − f₋ = φ` on `Ω ∩ {x_k = 0}`;
* `jump_eq_of_ae_eq_of_integral_eq_jump` — the same for `F` locally integrable equal almost
  everywhere to such an `f`;
* `integrable_sum_fderiv_smul_cliffordCoordinateMulι` — the weak Dirac integrand of a locally
  integrable function against a test function is integrable;
* `ae_eq_of_integral_sum_fderiv_smul_eq` — **the uniqueness of the canonical extension**
  [BDS82, 26.4, proof, p. 206]: two locally integrable functions on a connected open `Ω` with the
  same weak `D` that agree almost everywhere on a nonempty open `V ⊆ Ω` agree almost everywhere
  on `Ω` (Weyl's lemma and the identity theorem `eqOn_of_smoothDirac_of_eventuallyEq`).

The second compares the identity with the canonical extension
(`integral_sum_fderiv_smul_cliffordCoordinateMulι_eq`, `D f = δ(x_k) ⊗ e_k (f₊ − f₋)`): the
difference `e_k ∫ ψ(0, y) (f₊ − f₋ − φ)(0, y) dy` vanishes for every test function `ψ`, `e_k` is
invertible, and a bump `ψ` at a point where a coordinate of `f₊ − f₋ − φ` does not vanish gives a
positive integral.

## Deviations from the source

The source's `F` and `T` are distributions and its boundary values distributional limits; here
`F` is a locally integrable function, `T = e_k φ` with `φ` continuous on the trace of `Ω`, the
identity is read against real smooth test functions with compact support in `Ω`, and the boundary
values in the second statement are continuous extensions, whose existence is assumed (it does not
follow for a merely continuous `φ`). The source's `x₀` with `e₀ = 1` becomes any coordinate `x_k`
of `ℝ^{n+1}` with `D = ∑ eᵢ ∂ᵢ` and `Cl_{0,n+1}`, so that `δ(x_k) ⊗ T` carries the factor `e_k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- Off the hyperplane, the weak identity `D F = δ(x_k) ⊗ e_k φ` makes `F` agree almost everywhere
with a monogenic function [BDS82, 27.3, p. 210]: for `n + 1 ≥ 2` and `F` with coordinates locally
integrable on an open `Ω`, there is a function monogenic on `Ω ∩ {x_k ≠ 0}` equal to `F` almost
everywhere there. -/
theorem exists_smoothMonogenicOnNhd_ae_eq_of_integral_eq_jump (hn : 2 ≤ n + 1)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) (k : Fin (n + 1))
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : LocallyIntegrableOn (cliffordCoordinates F) Ω volume)
    {φ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hjump : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates F x)
        = -cliffordCoordinateMulι k (∫ y, ψ (k.insertNth 0 y) • φ (k.insertNth 0 y))) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd f (Ω ∩ {x | x k ≠ 0}) ∧
        ∀ᵐ x ∂(volume.restrict (Ω ∩ {x | x k ≠ 0})),
          cliffordCoordinates f x = cliffordCoordinates F x := by
  refine exists_smoothMonogenicOnNhd_ae_eq_of_integral_sum_fderiv_smul_eq_zero hn
    (hΩ.inter (isOpen_ne_fun (continuous_apply k) continuous_const)) (hF.mono_set inter_subset_left)
    fun ψ hψ hψc hψU => ?_
  rw [hjump ψ hψ hψc (hψU.trans inter_subset_left)]
  have : ∀ y, ψ (k.insertNth 0 y) • φ (k.insertNth 0 y) = 0 := by
    intro y
    have h0 : ψ (k.insertNth 0 y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hs => ?_
      have := (hψU hs).2
      simp at this
    rw [h0, zero_smul]
  simp [this]

/-- The point of the hyperplane `x_k = 0` with the other coordinates `y`. -/
private theorem continuous_insertNth_zero (k : Fin (n + 1)) :
    Continuous fun y : Fin n → ℝ => (k.insertNth (0 : ℝ) y : EuclideanPoint (n + 1)) :=
  continuous_const.finInsertNth k continuous_id

/-- Restricted to the hyperplane, `ψ g` is continuous with compact support when `ψ` is a
continuous function with compact support in `Ω` and `g` is continuous on `Ω ∩ {x_k = 0}`. -/
private theorem continuous_hasCompactSupport_trace {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (k : Fin (n + 1)) {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : EuclideanPoint (n + 1) → E} (hg : ContinuousOn g (Ω ∩ {x | x k = 0})) :
    Continuous (fun y => ψ (k.insertNth 0 y) • g (k.insertNth 0 y)) ∧
      HasCompactSupport (fun y => ψ (k.insertNth 0 y) • g (k.insertNth 0 y)) := by
  set ins := fun y : Fin n → ℝ => (k.insertNth (0 : ℝ) y : EuclideanPoint (n + 1))
  have hins : Continuous ins := continuous_insertNth_zero k
  constructor
  · refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : ins y ∈ tsupport ψ
    · have hN : ins ⁻¹' Ω ∈ 𝓝 y := hins.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hψΩ hy))
      have hmaps : MapsTo ins (ins ⁻¹' Ω) (Ω ∩ {x | x k = 0}) := fun z hz => ⟨hz, by simp [ins]⟩
      have hgc : ContinuousWithinAt (g ∘ ins) (ins ⁻¹' Ω) y :=
        (hg (ins y) (hmaps (mem_of_mem_nhds hN))).comp hins.continuousWithinAt hmaps
      exact ((hψ.comp hins).continuousAt).smul (hgc.continuousAt hN)
    · have hev : (fun y => ψ (ins y) • g (ins y)) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [hins.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hy)] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]
      exact continuousAt_const.congr hev.symm
  · refine HasCompactSupport.intro (hψc.isCompact.image (continuous_pi fun j =>
      continuous_apply (k.succAbove j))) fun y hy => ?_
    have h0 : ψ (ins y) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hs => hy ⟨ins y, hs, ?_⟩
      funext j; simp [ins]
    simp only [ins] at h0
    rw [h0, zero_smul]

/-- **The boundary value is the jump** [BDS82, 27.3, p. 210]: for `f` of class `C¹` and monogenic
in `Ω ∩ {x_k ≠ 0}`, `Ω` open, whose coordinates agree there with `f₊` continuous on
`Ω ∩ {x_k ≥ 0}` and `f₋` continuous on `Ω ∩ {x_k ≤ 0}`, if `D f = δ(x_k) ⊗ e_k φ` weakly in `Ω`,
`φ` continuous on `Ω ∩ {x_k = 0}`, then `f₊ − f₋ = φ` on `Ω ∩ {x_k = 0}`. -/
theorem jump_eq_of_integral_eq_jump {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (k : Fin (n + 1)) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (Ω ∩ {x | x k ≠ 0}))
    (hD : EqOn (smoothDirac f) 0 (Ω ∩ {x | x k ≠ 0}))
    {gp gm : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hgp : ContinuousOn gp (Ω ∩ {x | 0 ≤ x k}))
    (hfp : EqOn (cliffordCoordinates f) gp (Ω ∩ {x | 0 < x k}))
    (hgm : ContinuousOn gm (Ω ∩ {x | x k ≤ 0}))
    (hfm : EqOn (cliffordCoordinates f) gm (Ω ∩ {x | x k < 0}))
    {φ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hφ : ContinuousOn φ (Ω ∩ {x | x k = 0}))
    (hjump : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates f x)
        = -cliffordCoordinateMulι k (∫ y, ψ (k.insertNth 0 y) • φ (k.insertNth 0 y)))
    {x₀ : EuclideanPoint (n + 1)} (hx₀ : x₀ ∈ Ω) (hx₀k : x₀ k = 0) :
    gp x₀ - gm x₀ = φ x₀ := by
  set H := Ω ∩ {x : EuclideanPoint (n + 1) | x k = 0} with hHdef
  have hgpH : ContinuousOn gp H := hgp.mono fun x hx => ⟨hx.1, le_of_eq hx.2.symm⟩
  have hgmH : ContinuousOn gm H := hgm.mono fun x hx => ⟨hx.1, le_of_eq hx.2⟩
  set w := fun x => gp x - gm x - φ x with hwdef
  have hw : ContinuousOn w H := (hgpH.sub hgmH).sub hφ
  -- for every test function, `∫ ψ(0, y) w(0, y) dy = 0`
  have hzero : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → ∫ y, ψ (k.insertNth 0 y) • w (k.insertNth 0 y) = 0 := by
    intro ψ hψ hψc hψΩ
    have hce := integral_sum_fderiv_smul_cliffordCoordinateMulι_eq hΩ k hf hD hgp hfp hgm hfm
      (hψ.of_le (by simp)) hψc hψΩ
    rw [hjump ψ hψ hψc hψΩ] at hce
    have ip := (continuous_hasCompactSupport_trace hΩ k hψ.continuous hψc hψΩ hgpH)
    have im := (continuous_hasCompactSupport_trace hΩ k hψ.continuous hψc hψΩ hgmH)
    have iφ := (continuous_hasCompactSupport_trace hΩ k hψ.continuous hψc hψΩ hφ)
    have hip := ip.1.integrable_of_hasCompactSupport (μ := volume) ip.2
    have him := im.1.integrable_of_hasCompactSupport (μ := volume) im.2
    have hiφ := iφ.1.integrable_of_hasCompactSupport (μ := volume) iφ.2
    have hsplit : ∫ y, ψ (k.insertNth 0 y) • w (k.insertNth 0 y) =
        (∫ y, ψ (k.insertNth 0 y) • gp (k.insertNth 0 y)) -
          (∫ y, ψ (k.insertNth 0 y) • gm (k.insertNth 0 y)) -
            ∫ y, ψ (k.insertNth 0 y) • φ (k.insertNth 0 y) := by
      have hfun : (fun y => ψ (k.insertNth 0 y) • w (k.insertNth 0 y)) = fun y =>
          (ψ (k.insertNth 0 y) • gp (k.insertNth 0 y) - ψ (k.insertNth 0 y) • gm (k.insertNth 0 y))
            - ψ (k.insertNth 0 y) • φ (k.insertNth 0 y) := by
        funext y; simp only [hwdef, smul_sub]
      have hpm : Integrable fun y =>
          ψ (k.insertNth 0 y) • gp (k.insertNth 0 y) - ψ (k.insertNth 0 y) • gm (k.insertNth 0 y) :=
        hip.sub him
      rw [hfun, integral_sub hpm hiφ, integral_sub hip him]
    rw [hsplit]
    apply cliffordCoordinateMulι_injective k
    rw [map_sub] at hce
    have hC : cliffordCoordinateMulι k (∫ y, ψ (k.insertNth 0 y) • φ (k.insertNth 0 y)) =
        cliffordCoordinateMulι k (∫ y, ψ (k.insertNth 0 y) • gp (k.insertNth 0 y)) -
          cliffordCoordinateMulι k (∫ y, ψ (k.insertNth 0 y) • gm (k.insertNth 0 y)) := by
      rw [← neg_neg (cliffordCoordinateMulι k _), hce, neg_sub]
    rw [map_zero, map_sub, map_sub, hC, sub_self]
  -- a bump where a coordinate of `w` keeps its sign
  by_contra hne
  have hw0 : w x₀ ≠ 0 := fun h => hne (by simp only [hwdef] at h; exact sub_eq_zero.1 h)
  obtain ⟨s, hs⟩ : ∃ s, w x₀ s ≠ 0 := by
    by_contra h; push Not at h; exact hw0 (funext h)
  set c := w x₀ s
  set u := fun x => c * w x s with hudef
  have hu : ContinuousOn u H :=
    continuousOn_const.mul ((continuous_apply s).comp_continuousOn hw)
  have hux₀ : 0 < u x₀ := by simp only [hudef, c]; exact mul_self_pos.2 hs
  have hx₀H : x₀ ∈ H := ⟨hx₀, hx₀k⟩
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousWithinAt_iff.1 (hu x₀ hx₀H) (u x₀ / 2) (by linarith)
  obtain ⟨δ', hδ', hδ'Ω⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  set ρ := min δ δ' / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  set b : ContDiffBump x₀ := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  have hbs : tsupport b ⊆ ball x₀ (min δ δ') := by
    rw [b.tsupport_eq]; exact closedBall_subset_ball (by simp only [b]; linarith)
  have hbΩ : tsupport b ⊆ Ω :=
    hbs.trans ((ball_subset_ball (min_le_right _ _)).trans hδ'Ω)
  have hint := hzero b b.contDiff b.hasCompactSupport hbΩ
  -- the `s`-coordinate, multiplied by `c`, is a nonnegative function with a positive value
  have hcoord : ∫ y, b (k.insertNth 0 y) * u (k.insertNth 0 y) = 0 := by
    have iw := continuous_hasCompactSupport_trace hΩ k b.continuous b.hasCompactSupport hbΩ hw
    have h1 : (∫ y, b (k.insertNth 0 y) • w (k.insertNth 0 y)) s =
        ∫ y, b (k.insertNth 0 y) * w (k.insertNth 0 y) s := by
      have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ)
        s).integral_comp_comm (iw.1.integrable_of_hasCompactSupport (μ := volume) iw.2)
      simpa using this.symm
    have h2 : ∫ y, b (k.insertNth 0 y) * u (k.insertNth 0 y) =
        c * ∫ y, b (k.insertNth 0 y) * w (k.insertNth 0 y) s := by
      rw [← integral_const_mul]
      congr 1; funext y; simp only [hudef]; ring
    rw [h2, ← h1, hint, Pi.zero_apply, mul_zero]
  have iu := continuous_hasCompactSupport_trace hΩ k b.continuous b.hasCompactSupport hbΩ hu
  have hpos : 0 < ∫ y, b (k.insertNth 0 y) * u (k.insertNth 0 y) := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (x := fun j => x₀ (k.succAbove j)) iu.1 iu.2 (fun y => ?_) ?_
    · simp only [Pi.zero_apply]
      by_cases hy : k.insertNth (0 : ℝ) y ∈ tsupport b
      · refine mul_nonneg b.nonneg ?_
        have hyb := hbs hy
        have hyH : (k.insertNth (0 : ℝ) y : EuclideanPoint (n + 1)) ∈ H :=
          ⟨hbΩ hy, by simp⟩
        have hd : dist (k.insertNth (0 : ℝ) y : EuclideanPoint (n + 1)) x₀ < δ :=
          lt_of_lt_of_le (mem_ball.1 hyb) (min_le_left _ _)
        have := hδu hyH hd
        rw [Real.dist_eq, abs_lt] at this
        linarith
      · rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    · have hx : (k.insertNth (0 : ℝ) (fun j => x₀ (k.succAbove j)) : EuclideanPoint (n + 1)) =
          x₀ := by
        conv_rhs => rw [← Fin.insertNth_self_removeNth k x₀, hx₀k]
        rfl
      simp only [hx, b.one_of_mem_closedBall (mem_closedBall_self (by positivity)),
        one_mul]
      exact hux₀.ne'
  linarith

/-- **The boundary value is the jump, for a locally integrable `F`** [BDS82, 27.3, p. 210]: if
`D F = δ(x_k) ⊗ e_k φ` weakly in `Ω`, `φ` continuous on `Ω ∩ {x_k = 0}`, and `F` agrees almost
everywhere on `Ω` with an `f` of class `C¹` and monogenic in `Ω ∩ {x_k ≠ 0}` with continuous
extensions `f₊`, `f₋` up to the hyperplane, then `f₊ − f₋ = φ` on `Ω ∩ {x_k = 0}`. -/
theorem jump_eq_of_ae_eq_of_integral_eq_jump {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (k : Fin (n + 1)) {F f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hFf : ∀ᵐ x ∂(volume.restrict Ω), cliffordCoordinates F x = cliffordCoordinates f x)
    (hf : CliffordContDiffOn 1 f (Ω ∩ {x | x k ≠ 0}))
    (hD : EqOn (smoothDirac f) 0 (Ω ∩ {x | x k ≠ 0}))
    {gp gm : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hgp : ContinuousOn gp (Ω ∩ {x | 0 ≤ x k}))
    (hfp : EqOn (cliffordCoordinates f) gp (Ω ∩ {x | 0 < x k}))
    (hgm : ContinuousOn gm (Ω ∩ {x | x k ≤ 0}))
    (hfm : EqOn (cliffordCoordinates f) gm (Ω ∩ {x | x k < 0}))
    {φ : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hφ : ContinuousOn φ (Ω ∩ {x | x k = 0}))
    (hjump : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates F x)
        = -cliffordCoordinateMulι k (∫ y, ψ (k.insertNth 0 y) • φ (k.insertNth 0 y)))
    {x₀ : EuclideanPoint (n + 1)} (hx₀ : x₀ ∈ Ω) (hx₀k : x₀ k = 0) :
    gp x₀ - gm x₀ = φ x₀ := by
  refine jump_eq_of_integral_eq_jump hΩ k hf hD hgp hfp hgm hfm hφ (fun ψ hψ hψc hψΩ => ?_)
    hx₀ hx₀k
  rw [← hjump ψ hψ hψc hψΩ]
  refine integral_congr_ae ?_
  have hae := (ae_restrict_iff' hΩ.measurableSet).1 hFf
  filter_upwards [hae] with x hx
  by_cases hxΩ : x ∈ Ω
  · rw [hx hxΩ]
  · have h0 : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ fun h => hxΩ (hψΩ h)
    simp [h0]

/-- The weak Dirac integrand of a locally integrable function against a `C¹` test function with
compact support in `Ω` is integrable. -/
theorem integrable_sum_fderiv_smul_cliffordCoordinateMulι {Ω : Set (EuclideanPoint (n + 1))}
    {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : LocallyIntegrableOn (cliffordCoordinates F) Ω volume)
    {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψΩ : tsupport ψ ⊆ Ω) :
    Integrable fun x =>
      ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates F x) := by
  have hK : IntegrableOn (cliffordCoordinates F) (tsupport ψ) volume :=
    hF.integrableOn_compact_subset hψΩ hψc.isCompact
  refine integrable_finsetSum _ fun i _ => ?_
  have hon : IntegrableOn (fun x => fderiv ℝ ψ x (Pi.single i 1) •
      cliffordCoordinateMulι i (cliffordCoordinates F x)) (tsupport ψ) volume :=
    IntegrableOn.continuousOn_smul
      (show IntegrableOn (fun x => cliffordCoordinateMulι i (cliffordCoordinates F x))
        (tsupport ψ) volume from (cliffordCoordinateMulι i).integrable_comp hK)
      ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn hψc.isCompact
  refine hon.integrable_of_forall_notMem_eq_zero fun x hx => ?_
  simp [fderiv_of_notMem_tsupport ℝ hx]

/-- **The uniqueness of the canonical extension** [BDS82, 26.4, proof, p. 206], for locally
integrable functions: for `n + 1 ≥ 2`, two functions with coordinates locally integrable on a
connected open `Ω`, with the same weak `D` in `Ω` and equal almost everywhere on a nonempty open
`V ⊆ Ω`, are equal almost everywhere on `Ω`: their difference is weakly monogenic, so almost
everywhere a monogenic function (Weyl's lemma) vanishing on `V`, hence on `Ω`. -/
theorem ae_eq_of_integral_sum_fderiv_smul_eq (hn : 2 ≤ n + 1) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {F₁ F₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (h₁ : LocallyIntegrableOn (cliffordCoordinates F₁) Ω volume)
    (h₂ : LocallyIntegrableOn (cliffordCoordinates F₂) Ω volume)
    (hD : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates F₁ x)
        = ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) •
          cliffordCoordinateMulι i (cliffordCoordinates F₂ x))
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hVne : V.Nonempty) (hVΩ : V ⊆ Ω)
    (hEq : ∀ᵐ x ∂(volume.restrict V), cliffordCoordinates F₁ x = cliffordCoordinates F₂ x) :
    ∀ᵐ x ∂(volume.restrict Ω), cliffordCoordinates F₁ x = cliffordCoordinates F₂ x := by
  set F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun x => F₁ x - F₂ x
  have hFc : cliffordCoordinates F = cliffordCoordinates F₁ - cliffordCoordinates F₂ := by
    funext x; simp [F, cliffordCoordinates_apply, map_sub]
  have hFl : LocallyIntegrableOn (cliffordCoordinates F) Ω volume := by
    rw [hFc]; exact h₁.sub h₂
  have hweak : ∀ ψ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω →
      ∫ x, ∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates F x)
        = 0 := by
    intro ψ hψ hψc hψΩ
    have i₁ := integrable_sum_fderiv_smul_cliffordCoordinateMulι h₁ (hψ.of_le (by simp)) hψc hψΩ
    have i₂ := integrable_sum_fderiv_smul_cliffordCoordinateMulι h₂ (hψ.of_le (by simp)) hψc hψΩ
    have hfun : (fun x => ∑ i, fderiv ℝ ψ x (Pi.single i 1) •
        cliffordCoordinateMulι i (cliffordCoordinates F x)) = fun x =>
        (∑ i, fderiv ℝ ψ x (Pi.single i 1) • cliffordCoordinateMulι i (cliffordCoordinates F₁ x))
          - ∑ i, fderiv ℝ ψ x (Pi.single i 1) •
            cliffordCoordinateMulι i (cliffordCoordinates F₂ x) := by
      funext x
      rw [hFc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.sub_apply, map_sub, smul_sub]
    rw [hfun, integral_sub i₁ i₂, hD ψ hψ hψc hψΩ, sub_self]
  obtain ⟨G, hG, hGae⟩ :=
    exists_smoothMonogenicOnNhd_ae_eq_of_integral_sum_fderiv_smul_eq_zero hn hΩ hFl hweak
  obtain ⟨hGs, hGD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hG
  -- `G` vanishes on `V`
  have hGV : EqOn (cliffordCoordinates G) 0 V := by
    have hae : cliffordCoordinates G =ᵐ[volume.restrict V] 0 := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hVΩ hGae
      filter_upwards [h1, hEq] with x hx1 hx2
      rw [hx1, hFc, Pi.sub_apply, hx2, sub_self, Pi.zero_apply]
    exact Measure.eqOn_open_of_ae_eq hae hV
      (fun x hx => (hG x (hVΩ hx)).1.continuousAt.continuousWithinAt) continuousOn_const
  obtain ⟨x₀, hx₀⟩ := hVne
  have hev : G =ᶠ[𝓝 x₀] 0 := by
    filter_upwards [hV.mem_nhds hx₀] with x hx
    have := hGV hx
    simp only [cliffordCoordinates_apply, Pi.zero_apply] at this
    simpa using this
  have hG0 := eqOn_of_smoothDirac_of_eventuallyEq hn hΩ hΩc (hGs.cliffordContDiffOn 2) hGD
    (by
      unfold CliffordContDiffOn
      exact (contDiffOn_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))).congr
        fun x _ => by simp [cliffordCoordinates_apply])
    (by rw [smoothDirac_zero]; exact fun _ _ => rfl) (hVΩ hx₀) hev
  filter_upwards [hGae, self_mem_ae_restrict hΩ.measurableSet] with x hx hxΩ
  have h0 : cliffordCoordinates G x = 0 := by
    simp only [cliffordCoordinates_apply, hG0 hxΩ, Pi.zero_apply, map_zero]
  rw [h0, hFc, Pi.sub_apply, eq_comm, sub_eq_zero] at hx
  exact hx

end CliffordAnalysis
