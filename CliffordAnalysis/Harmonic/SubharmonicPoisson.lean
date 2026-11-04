/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.DirichletBall

/-!
# Subharmonic functions lie below their Poisson integrals

For `n ≥ 2`, a real function `u` continuous on the closed ball `B̄(0, R)` of `ℝⁿ`, `C²` with
`Δu ≥ 0` in the open ball, is at most the Poisson integral of its values on the sphere of radius
`R`: `u(Ry) ≤ P[u(R ·)](y)` for `|y| < 1` (`le_poissonIntegral_of_laplacian_nonneg`).

## The argument

`v = u(R ·)` has `Δv(y) = R² Δu(Ry) ≥ 0` (`laplacian_comp_add_smul`). The Poisson extension `P` of
`v` on the unit sphere is continuous on the closed ball and harmonic inside
(`poissonExtension_dirichlet`), so `v − P` is continuous on the closed ball, `C²` with `Δ ≥ 0`
inside, and `0` on the sphere; the weak maximum principle (`le_of_forall_frontier_le`) gives
`v ≤ P`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace Laplacian

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **A subharmonic function lies below its Poisson integral**, `n ≥ 2`: `u` continuous on
`B̄(0, R)`, `C²` with `Δu ≥ 0` in `B(0, R)`, has `u(Ry) ≤ P[u(R ·)](y)` for `|y| < 1`. -/
theorem le_poissonIntegral_of_laplacian_nonneg (hn : 2 ≤ n) {u : 𝔼 → ℝ} {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn u (closedBall 0 R)) (h2 : ∀ x ∈ ball (0 : 𝔼) R, ContDiffAt ℝ 2 u x)
    (hΔ : ∀ x ∈ ball (0 : 𝔼) R, 0 ≤ Δ u x) {y : 𝔼} (hy : y ∈ ball (0 : 𝔼) 1) :
    u (R • y) ≤ poissonIntegral n (fun ω => u (R • (ω : 𝔼))) y := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set v : 𝔼 → ℝ := fun z => u (R • z)
  have hmapc : ∀ z ∈ closedBall (0 : 𝔼) 1, R • z ∈ closedBall (0 : 𝔼) R := fun z hz => by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at *
    nlinarith
  have hmapo : ∀ z ∈ ball (0 : 𝔼) 1, R • z ∈ ball (0 : 𝔼) R := fun z hz => by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hR] at *
    nlinarith
  have hvc : ContinuousOn v (closedBall 0 1) :=
    hc.comp (continuous_const_smul R).continuousOn hmapc
  have hv2 : ∀ z ∈ ball (0 : 𝔼) 1, ContDiffAt ℝ 2 v z := fun z hz =>
    (h2 _ (hmapo z hz)).comp z (contDiffAt_id.const_smul R)
  have hvΔ : ∀ z ∈ ball (0 : 𝔼) 1, 0 ≤ Δ v z := fun z hz => by
    have h := h2 _ (hmapo z hz)
    rw [show R • z = 0 + R • z by rw [zero_add]] at h
    have e := laplacian_comp_add_smul (c := (0 : 𝔼)) (r := R) h
    simp only [zero_add] at e
    change 0 ≤ Δ (fun z => u (R • z)) z
    rw [e, smul_eq_mul]
    exact mul_nonneg (sq_nonneg R) (hΔ _ (hmapo z hz))
  set f : unitSphere n → ℝ := fun ω => v ω
  have hf : Continuous f :=
    hvc.comp_continuous continuous_subtype_val fun ω => sphere_subset_closedBall ω.2
  obtain ⟨hPc, hPh, hPb⟩ := poissonExtension_dirichlet hn hf
  set w : 𝔼 → ℝ := fun z => v z - poissonExtension n f z
  have hw := le_of_forall_frontier_le (Ω := ball (0 : 𝔼) 1) (u := w) isOpen_ball isBounded_ball
    (by rw [closure_ball _ one_ne_zero]; exact hvc.sub hPc)
    (fun z hz => (hv2 z hz).sub (hPh z hz).1)
    (fun z hz => by
      have e := (hv2 z hz).laplacian_sub (hPh z hz).1
      change 0 ≤ Δ (v - poissonExtension n f) z
      rw [e, (hPh z hz).2.eq_of_nhds, Pi.zero_apply, sub_zero]
      exact hvΔ z hz)
    (M := 0) (fun z hz => by
      rw [frontier_ball _ one_ne_zero] at hz
      have hz' : z ∈ unitSphere n := by simpa using hz
      have := hPb ⟨z, hz'⟩
      simp only [w, this, f, sub_self, le_refl])
    (subset_closure hy)
  have hPy := poissonExtension_eqOn_ball f hy
  simp only [w, hPy, sub_nonpos] at hw
  exact hw

end CliffordAnalysis
