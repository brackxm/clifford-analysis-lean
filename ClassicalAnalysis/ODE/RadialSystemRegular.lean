/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.ODE.RadialModes

/-!
# The regular solutions of the radial system of a spherical mode

Clifford-free.  The system `a′ = (k/R) a + μ b`, `b′ = −(K/R) b − μ a` on `(0, 1)` of
`ClassicalAnalysis/ODE/RadialModes.lean` (one spherical mode of an eigenfunction of the Dirac operator,
`K = n + k`), for `k < K`, has a one-dimensional space of solutions continuous on `[0, 1)`
(`exists_eq_smul_of_radial_system`): two such solutions `(a, b)`, `(u, v)`, the second without
zero on `(0, 1)`, are proportional.  Their Wronskian `W = a v − b u` satisfies
`W′ = ((k − K)/R) W`, so `R^{K−k} W` is constant, and it tends to `0` at `0`: `W = 0`.  Then
`c = (a u + b v)/(u² + v²)` has derivative `2(k + K) u v W/(R (u² + v²)²) = 0`, and `a = c u`,
`b = c v`.  The integral identities of the Stokes formula give the system
(`hasDerivAt_of_radial_integral`, `ClassicalAnalysis/ODE/RadialModes.lean`).

This is how the Bessel expansion of [BDSVA, §4, p. 4] is reached in
`Hardy/DiracEigenBessel.lean`: the mode coefficients of an eigenfunction are multiples of those
of the Bessel modes.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

namespace ClassicalAnalysis

/-- **The regular solutions are proportional**: for `k < K`, solutions `(a, b)` and `(u, v)` of
`a′ = (k/R) a + μ b`, `b′ = −(K/R) b − μ a` on `(0, 1)`, continuous on `[0, 1)`, with
`u² + v² ≠ 0` on `(0, 1)`, satisfy `(a, b) = c (u, v)` on `(0, 1)` for one constant `c`. -/
theorem exists_eq_smul_of_radial_system {a b u v : ℝ → ℝ} {μ : ℝ} {k K : ℕ} (hkK : k < K)
    (ha : ContinuousOn a (Ico 0 1)) (hb : ContinuousOn b (Ico 0 1))
    (hu : ContinuousOn u (Ico 0 1)) (hv : ContinuousOn v (Ico 0 1))
    (hab : ∀ R ∈ Ioo (0 : ℝ) 1,
      HasDerivAt a (k / R * a R + μ * b R) R ∧ HasDerivAt b (-(K / R * b R) - μ * a R) R)
    (huv : ∀ R ∈ Ioo (0 : ℝ) 1,
      HasDerivAt u (k / R * u R + μ * v R) R ∧ HasDerivAt v (-(K / R * v R) - μ * u R) R)
    (hne : ∀ R ∈ Ioo (0 : ℝ) 1, u R ^ 2 + v R ^ 2 ≠ 0) :
    ∃ c : ℝ, ∀ R ∈ Ioo (0 : ℝ) 1, a R = c * u R ∧ b R = c * v R := by
  set W : ℝ → ℝ := fun R => a R * v R - b R * u R with hW
  set G : ℝ → ℝ := fun R => R ^ (K - k) * W R with hG
  have hKk : (K : ℝ) - k = ((K - k : ℕ) : ℝ) := by rw [Nat.cast_sub hkK.le]
  -- `R^{K−k} W` is constant
  have hGd : ∀ R ∈ Ioo (0 : ℝ) 1, HasDerivAt G 0 R := by
    intro R hR
    obtain ⟨ha', hb'⟩ := hab R hR
    obtain ⟨hu', hv'⟩ := huv R hR
    have hR0 : R ≠ 0 := hR.1.ne'
    have hW' := (ha'.mul hv').sub (hb'.mul hu')
    have hp := hasDerivAt_pow (K - k) R
    refine (hp.mul hW').congr_deriv ?_
    obtain ⟨j, hj⟩ : ∃ j, K - k = j + 1 := ⟨K - k - 1, by omega⟩
    have hjc : ((K - k : ℕ) : ℝ) = j + 1 := by rw [hj]; push_cast; ring
    rw [hj, pow_succ, Nat.add_sub_cancel]
    have hKk' : (K : ℝ) = k + j + 1 := by linarith
    rw [hKk']
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    push_cast
    ring
  have hIoo : IsOpen (Ioo (0 : ℝ) 1) := isOpen_Ioo
  have hGc : ∀ R ∈ Ioo (0 : ℝ) 1, G R = G (1 / 2) := fun R hR =>
    hIoo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hGd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hGd x hx).deriv) hR ⟨by norm_num, by norm_num⟩
  -- the limit at `0`
  have hWc : ContinuousOn W (Ico 0 1) := (ha.mul hv).sub (hb.mul hu)
  have hmem : Ico (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Ico_self
  have hlim : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) :=
      ((hWc 0 ⟨le_rfl, one_pos⟩).tendsto).mono_left (nhdsWithin_le_of_mem hmem)
    have h2 : Tendsto (fun R : ℝ => R ^ (K - k)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun R : ℝ => R ^ (K - k)) (𝓝 0) (𝓝 (0 ^ (K - k))) :=
        (continuous_pow _).tendsto 0
      rw [zero_pow (by omega)] at this
      exact this.mono_left nhdsWithin_le_nhds
    simpa using h2.mul h1
  have hG0 : G (1 / 2) = 0 := by
    have hc : Tendsto G (𝓝[>] 0) (𝓝 (G (1 / 2))) :=
      tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT one_pos)
        fun R hR => (hGc R hR).symm)
    exact tendsto_nhds_unique hc hlim
  have hW0 : ∀ R ∈ Ioo (0 : ℝ) 1, W R = 0 := fun R hR => by
    have h := hGc R hR
    rw [hG0] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hR.1.ne')
  -- the ratio is constant
  set c : ℝ → ℝ := fun R => (a R * u R + b R * v R) / (u R ^ 2 + v R ^ 2) with hc
  have hcd : ∀ R ∈ Ioo (0 : ℝ) 1, HasDerivAt c 0 R := by
    intro R hR
    obtain ⟨ha', hb'⟩ := hab R hR
    obtain ⟨hu', hv'⟩ := huv R hR
    have hR0 : R ≠ 0 := hR.1.ne'
    have hD := hne R hR
    have hWR := hW0 R hR
    simp only [hW] at hWR
    refine (((ha'.mul hu').add (hb'.mul hv')).div ((hu'.pow 2).add (hv'.pow 2)) hD).congr_deriv ?_
    rw [div_eq_zero_iff]
    left
    have e : a R * v R = b R * u R := by linarith
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination (2 * (k + K) * u R * v R) * e
  have hcc : ∀ R ∈ Ioo (0 : ℝ) 1, c R = c (1 / 2) := fun R hR =>
    hIoo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx => (hcd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hcd x hx).deriv) hR ⟨by norm_num, by norm_num⟩
  refine ⟨c (1 / 2), fun R hR => ?_⟩
  have hD := hne R hR
  have hWR := hW0 R hR
  simp only [hW] at hWR
  rw [← hcc R hR]
  simp only [hc]
  constructor
  · field_simp
    linear_combination (v R) * hWR
  · field_simp
    linear_combination (-u R) * hWR

end ClassicalAnalysis
