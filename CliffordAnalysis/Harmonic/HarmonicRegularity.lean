/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PoissonRepresentation
public import CliffordAnalysis.Analysis.ParametricSmooth
public import CliffordAnalysis.Smooth.Local
public import CliffordAnalysis.Analysis.HarmonicConstructions

/-!
# Harmonic functions are smooth

The Poisson integral of continuous data is `C^∞` in the open unit ball
(`contDiffOn_poissonIntegral`), the kernel being `C^∞` off the diagonal and smoothness passing under
the integral (`Analysis/ParametricSmooth.lean`).  Near each point a harmonic function is the Poisson
integral of its values on a small sphere, so **harmonic functions are `C^∞`**, `n ≥ 2`
(`contDiffAt_of_harmonicAt`, `contDiffOn_of_harmonicOnNhd`, coordinatewise
`contDiffAt_of_harmonicAt_pi`) — mathlib's harmonicity asks only for `C²` — and their directional
derivatives are harmonic (`harmonicOnNhd_fderiv_apply`).  Hence a `C²` function
with `D f = 0` on an open set is monogenic in the library's `C^∞` sense
(`smoothMonogenicOnNhd_of_cliffordContDiffOn`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The Poisson integral is `C^∞`** in the open unit ball. -/
theorem contDiffOn_poissonIntegral {f : unitSphere n → ℝ} (hf : Continuous f) :
    ContDiffOn ℝ ∞ (poissonIntegral n f) (ball 0 1) := by
  set σ := (sphereMeasure n).real Set.univ
  have hW : IsOpen {q : 𝔼 × 𝔼 | q.1 ≠ q.2} := isOpen_ne_fun continuous_fst continuous_snd
  have hK : ContDiffOn ℝ ∞ (fun q : 𝔼 × 𝔼 => poissonKernelFun n q.2 q.1) {q | q.1 ≠ q.2} := by
    intro q hq
    have hq0 : ‖q.1 - q.2‖ ^ 2 ≠ 0 := by
      have : 0 < ‖q.1 - q.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hq)
      positivity
    refine ContDiffAt.contDiffWithinAt ?_
    unfold poissonKernelFun
    refine ContDiffAt.mul ?_ ?_
    · exact (contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp q contDiffAt_fst))
    · exact ((contDiff_norm_sq ℝ).contDiffAt.comp q (contDiffAt_fst.sub contDiffAt_snd)).rpow_const_of_ne
        hq0
  have h := contDiffOn_integral_of_contDiffOn (μ := sphereMeasure n) hW hK continuous_subtype_val
    (c := fun w => σ⁻¹ * f w) (continuous_const.mul hf) (U := ball (0 : 𝔼) 1) isOpen_ball fun x hx w h0 => by
      have hw : ‖(w : 𝔼)‖ = 1 := mem_unitSphere_iff.1 w.2
      have hx' : ‖x‖ < 1 := by simpa using hx
      rw [show x = w from h0, hw] at hx'
      exact lt_irrefl _ hx'
  exact h.congr fun x _ => rfl

/-- **Harmonic functions are `C^∞`**, `n ≥ 2`: near each point a harmonic function is the Poisson
integral of its values on a small sphere. -/
theorem contDiffAt_of_harmonicAt (hn : 2 ≤ n) {u : 𝔼 → ℝ} {x : 𝔼} (hu : HarmonicAt u x) :
    ContDiffAt ℝ ∞ u x := by
  obtain ⟨ε, hε, hεH⟩ := Metric.eventually_nhds_iff_ball.1 hu.eventually
  have hH : HarmonicOnNhd u (ball x ε) := fun y hy => hεH y hy
  set r := ε / 2
  have hr : 0 < r := half_pos hε
  have hB : closedBall x r ⊆ ball x ε := closedBall_subset_ball (half_lt_self hε)
  set g : unitSphere n → ℝ := fun w => u (x + r • (w : 𝔼))
  have hg : Continuous g := hH.continuousOn.comp_continuous (by fun_prop) fun w =>
    hB (add_smul_mem_closedBall x hr.le w)
  have hP0 : ContDiffAt ℝ ∞ (poissonIntegral n g) (r⁻¹ • (x - x)) := by
    rw [sub_self, smul_zero]
    exact (contDiffOn_poissonIntegral hg).contDiffAt (ball_mem_nhds 0 one_pos)
  have hA : ContDiffAt ℝ ∞ (fun y : 𝔼 => r⁻¹ • (y - x)) x :=
    (contDiffAt_id.sub contDiffAt_const).const_smul r⁻¹
  have hP : ContDiffAt ℝ ∞ (fun y => poissonIntegral n g (r⁻¹ • (y - x))) x :=
    ContDiffAt.comp (g := poissonIntegral n g) (f := fun y : 𝔼 => r⁻¹ • (y - x)) x hP0 hA
  refine hP.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact eq_poissonIntegral_ball_of_harmonicOnNhd hn hr (hH.continuousOn.mono hB)
    (hH.mono (ball_subset_closedBall.trans hB)) hy

/-- Harmonic functions are `C^∞` on the set where they are harmonic, `n ≥ 2`. -/
theorem contDiffOn_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hu : HarmonicOnNhd u Ω) : ContDiffOn ℝ ∞ u Ω := fun x hx =>
  (contDiffAt_of_harmonicAt hn (hu x hx)).contDiffWithinAt

/-- Harmonic functions with values in `ι → ℝ`, `ι` finite, are `C^∞`, coordinatewise. -/
theorem contDiffAt_of_harmonicAt_pi (hn : 2 ≤ n) {ι : Type*} [Fintype ι] {u : 𝔼 → ι → ℝ}
    {x : 𝔼} (hu : HarmonicAt u x) : ContDiffAt ℝ ∞ u x :=
  contDiffAt_pi.2 fun i => contDiffAt_of_harmonicAt hn
    (hu.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i))

/-- **Derivatives of harmonic functions are harmonic**, `n ≥ 2`: `∂ᵥ u` is harmonic wherever `u` is
(`harmonicAt_fderiv_apply`, `u` being `C^∞`). -/
theorem harmonicOnNhd_fderiv_apply (hn : 2 ≤ n) {u : 𝔼 → ℝ} {Ω : Set 𝔼}
    (hu : HarmonicOnNhd u Ω) (v : 𝔼) : HarmonicOnNhd (fun z => fderiv ℝ u z v) Ω := fun x hx =>
  harmonicAt_fderiv_apply (hu x hx) ((hu x hx).eventually.mono fun _ hz =>
    (contDiffAt_of_harmonicAt hn hz).of_le (by norm_cast)) v

/-- **Monogenic functions of class `C²` are smooth**, `n ≥ 2`: `f` `C²` with `D f = 0` on an open
`Ω` is monogenic on `Ω` in the library's `C^∞` sense.  Its coordinates are harmonic, hence `C^∞`. -/
theorem smoothMonogenicOnNhd_of_cliffordContDiffOn (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) :
    SmoothMonogenicOnNhd f Ω := by
  refine (smoothMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨?_, hD⟩
  set e := euclideanSpaceEquiv n
  have hH := hf.harmonicOnNhd hΩ hD
  have hcoord : cliffordCoordinates f = cliffordCoordinatesL2 f ∘ e.symm := by
    funext x; simp [cliffordCoordinatesL2, e]
  change ContDiffOn ℝ ∞ (cliffordCoordinates f) Ω
  rw [hcoord]
  have hL2 : ContDiffOn ℝ ∞ (cliffordCoordinatesL2 f) (e ⁻¹' Ω) := fun y hy =>
    (contDiffAt_of_harmonicAt_pi hn (hH y hy)).contDiffWithinAt
  exact hL2.comp e.symm.contDiff.contDiffOn fun x hx => by simpa using hx

end CliffordAnalysis
