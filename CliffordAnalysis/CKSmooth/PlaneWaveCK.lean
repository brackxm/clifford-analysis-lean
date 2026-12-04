/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.PlaneWave
public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# The CK extension of a plane wave

[DSS92, II.0.2.4, Example (3), pp. 153–154]. For a unit vector `ω` and `f` holomorphic on an open
`D ⊆ ℂ`, the monogenic plane wave `F(x₀, x) = ψ_ω(f(⟨x, ω⟩ + i x₀))` (`CKSmooth/PlaneWave.lean`) is
monogenic on the preimage of `D` (`smoothCKMonogenicOnNhd_monogenicPlaneWave`); if `f` is real on
the real axis, `F(0, x) = f(⟨x, ω⟩)`, so `F` is the CK extension of the plane wave `f(⟨x, ω⟩)`: the
only monogenic function with these values on `x₀ = 0` on any connected open set meeting it
(`eqOn_monogenicPlaneWave`). Its series is the source's

`f*(x₀, x) = ∑ₖ (−x₀ ω)ᵏ/k! f⁽ᵏ⁾(⟨x, ω⟩)`   (`hasSum_monogenicPlaneWave`),

the Taylor series of `f` at `⟨x, ω⟩` read through `ψ_ω(i) = −ω`, for `|x₀|` below the radius of a
disc of holomorphy.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Filter Topology
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `ψ_ω` in coordinates, a continuous real-linear map. -/
def planeWaveHomCLM (η : unitSphere n) : ℂ →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ (planeWaveHom η).toLinearMap)

theorem planeWaveHomCLM_apply (η : unitSphere n) (z : ℂ) :
    planeWaveHomCLM η z = 𝔈 (planeWaveHom η z) := rfl

/-- **Monogenic plane waves on domains**: for `f` holomorphic on an open `D`,
`ψ_ω(f(⟨x, ω⟩ + i x₀))` is monogenic where `⟨x, ω⟩ + i x₀ ∈ D`. -/
theorem smoothCKMonogenicOnNhd_monogenicPlaneWave (η : unitSphere n) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) :
    SmoothCKMonogenicOnNhd (fun q => planeWaveHom η (f (planeWaveCoord η q)))
      (planeWaveCoord η ⁻¹' D) := by
  intro p hp
  have hfa : ContDiffAt ℝ ∞ f (planeWaveCoord η p) :=
    ((hf.contDiffOn hD).contDiffAt (hD.mem_nhds hp)).restrict_scalars ℝ
  have hc : ckCoordinates (fun q => planeWaveHom η (f (planeWaveCoord η q))) =
      planeWaveHomCLM η ∘ f ∘ planeWaveCoord η := rfl
  refine ⟨?_, smoothCKDirac_monogenicPlaneWave η (hf.differentiableAt (hD.mem_nhds hp))⟩
  rw [hc]
  exact (planeWaveHomCLM η).contDiff.contDiffAt.comp p
    (hfa.comp p (planeWaveCoord η).contDiff.contDiffAt)

/-- `⟨x, ω⟩ + i · 0 = ⟨x, ω⟩`. -/
theorem planeWaveCoord_zero_fst (η : unitSphere n) (x : EuclideanPoint n) :
    planeWaveCoord η (0, x) = ((∑ j, x j * euclideanSpaceEquiv n (η : 𝔼) j : ℝ) : ℂ) := by
  simp [planeWaveCoord_apply]

/-- On `x₀ = 0` the plane wave of a function real on the real axis is `f(⟨x, ω⟩)`. -/
theorem monogenicPlaneWave_zero_fst (η : unitSphere n) {f : ℂ → ℂ} (x : EuclideanPoint n)
    (hreal : (f ((∑ j, x j * euclideanSpaceEquiv n (η : 𝔼) j : ℝ) : ℂ)).im = 0) :
    planeWaveHom η (f (planeWaveCoord η (0, x))) =
      (f ((∑ j, x j * euclideanSpaceEquiv n (η : 𝔼) j : ℝ) : ℂ)).re • 1 := by
  rw [planeWaveCoord_zero_fst, planeWaveHom_apply, hreal, zero_smul, sub_zero,
    Algebra.algebraMap_eq_smul_one]

/-- **The plane wave is the CK extension of `f(⟨x, ω⟩)`** [DSS92, II.0.2.4, Example (3), p. 153],
`n ≥ 1`: for `f` holomorphic on an open `D` and real on the real axis, a monogenic function on a
connected open `Ω` inside `⟨x, ω⟩ + i x₀ ∈ D`, meeting `x₀ = 0` and equal to `f(⟨x, ω⟩)` there, is
`ψ_ω(f(⟨x, ω⟩ + i x₀))`. -/
theorem eqOn_monogenicPlaneWave (hn : 1 ≤ n) (η : unitSphere n) {f : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hreal : ∀ u : ℝ, (f u).im = 0)
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩD : Ω ⊆ planeWaveCoord η ⁻¹' D) {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G Ω) {p₀ : ℝ × EuclideanPoint n} (hp₀ : p₀ ∈ Ω) (hp₀0 : p₀.1 = 0)
    (h0 : ∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ Ω →
      G (0, x) = (f ((∑ j, x j * euclideanSpaceEquiv n (η : 𝔼) j : ℝ) : ℂ)).re • 1) :
    Set.EqOn G (fun q => planeWaveHom η (f (planeWaveCoord η q))) Ω := by
  refine eqOn_of_smoothCKMonogenicOnNhd hn hΩ hΩc hG
    ((smoothCKMonogenicOnNhd_monogenicPlaneWave η hD hf).mono hΩD) hΩ subset_rfl hp₀ hp₀0 ?_
  intro p hp hp0
  obtain ⟨t, x⟩ := p
  simp only at hp0
  subst hp0
  rw [h0 x hp, monogenicPlaneWave_zero_fst η x (hreal _)]

/-- **The series of the CK extension of a plane wave** [DSS92, II.0.2.4, Example (3), p. 153]:
for `f` holomorphic on the disc of radius `r` about `u = ⟨x, ω⟩` and `|x₀| < r`,
`ψ_ω(f(⟨x, ω⟩ + i x₀)) = ∑ₖ (x₀ᵏ/k!) (−ω)ᵏ ψ_ω(f⁽ᵏ⁾(⟨x, ω⟩))`, in coordinates. -/
theorem hasSum_monogenicPlaneWave (η : unitSphere n) {f : ℂ → ℂ} {p : ℝ × EuclideanPoint n}
    {r : ℝ} (hf : DifferentiableOn ℂ f (Metric.ball (planeWaveCoord η (0, p.2)) r))
    (hp : |p.1| < r) :
    HasSum (fun k : ℕ => ((k ! : ℝ)⁻¹ * p.1 ^ k) •
        𝔈 ((-CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) ^ k *
          planeWaveHom η (iteratedDeriv k f (planeWaveCoord η (0, p.2)))))
      (𝔈 (planeWaveHom η (f (planeWaveCoord η p)))) := by
  set c := planeWaveCoord η (0, p.2)
  have hz : planeWaveCoord η p ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : planeWaveCoord η p - c = (p.1 : ℂ) * I := by
      simp [c, planeWaveCoord_apply]
    rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hp
  have h := (Complex.hasSum_taylorSeries_on_ball hf hz).mapL (planeWaveHomCLM η)
  have hzc : planeWaveCoord η p - c = (p.1 : ℂ) * I := by
    simp [c, planeWaveCoord_apply]
  refine h.congr_fun fun k => ?_
  have hcalc : ((k ! : ℂ))⁻¹ • (planeWaveCoord η p - c) ^ k • iteratedDeriv k f c =
      ((k ! : ℝ)⁻¹ * p.1 ^ k) • (I ^ k * iteratedDeriv k f c) := by
    rw [hzc, Complex.real_smul, smul_eq_mul, smul_eq_mul]
    push_cast
    ring
  rw [hcalc, map_smul, planeWaveHomCLM_apply, map_mul (planeWaveHom η), map_pow (planeWaveHom η),
    planeWaveHom_I]

end CliffordAnalysis
