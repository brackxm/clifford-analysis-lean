/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.PolarAxialMonogenic
public import CliffordAnalysis.CKSmooth.PlaneWaveFunkHecke
public import CliffordAnalysis.GeneralizedPower.PlaneWaveGlobal

/-!
# Monogenic plane-wave integrals solve the Vekua system

[DSS92, III.4.1, p. 338] closes its discussion of the monogenic plane-wave integrals
`∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) Pₖ(ω) dσ(ω)` (4.5) by observing that such an integral "is of the form
`(A(x₀, ρ) + ξ B(x₀, ρ)) Pₖ(ξ)` where `A` and `B` satisfy the Vekua system (II)'", so that "the
Funk–Hecke Theorem establishes a link between solutions of, respectively, the Cauchy–Riemann and
the Vekua systems".  Here, for `f` entire and `Pₖ` homogeneous monogenic of degree `k`:

* `planeWaveVekuaA`, `planeWaveVekuaB` — the Funk–Hecke coefficients
  `A(x₀, ρ) = λ_k(Re f(ρ · + i x₀))`, `B(x₀, ρ) = −λ_{k+1}(Im f(ρ · + i x₀))`.
* `planeWaveIntegral_eq_axialPolarMul` — off the axis the plane-wave integral is
  `(A + ωB) Pₖ(ω)` (`sphereIntegral_planeWave_mul_sphereRestrict`, read in polar form).
* `planeWaveVekua_contDiffOn_axialCauchyRiemann` — **the Funk–Hecke link**: for `0 < n` and
  `Pₖ ≠ 0`, `A` and `B` are smooth on the half plane `ρ > 0` and solve
  `∂₀A − ∂_ρB = (k + n − 1)/ρ B`, `∂₀B + ∂_ρA = k/ρ A` there; by
  `axialPolarCauchyRiemann_of_smoothCKMonogenicOnNhd`, since the integral is monogenic
  (`smoothCKMonogenicOnNhd_planeWaveIntegral`).

## Deviations from the source

The source takes a pair `(g₁, g₂)` solving the Cauchy–Riemann system (4.1) on a domain of `ℂ`;
here `g₁ + i g₂ = f` is entire, so the integral is monogenic on all of `ℝ^{n+1}` and the system
holds on the whole half plane `ρ > 0`.  The source's constants `A_{m−1} I_k(g)` are the library's
Funk–Hecke coefficients `λ_k(g)`.  The smoothness of `A` and `B`, which the source takes for
granted, is derived from that of the integral (`contDiffOn_of_eqOn_axialPolarMul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n k : ℕ}

/-- The scalar coefficient `A(x₀, ρ) = λ_k(Re f(ρ · + i x₀))` of a plane-wave integral against a
spherical monogenic of degree `k`. -/
def planeWaveVekuaA (n k : ℕ) (f : ℂ → ℂ) : ℝ × ℝ → ℝ :=
  fun q => funkHeckeCoefficient n k (fun t => (f ((q.2 * t : ℝ) + q.1 * I)).re)

/-- The vector coefficient `B(x₀, ρ) = −λ_{k+1}(Im f(ρ · + i x₀))` of a plane-wave integral
against a spherical monogenic of degree `k`. -/
def planeWaveVekuaB (n k : ℕ) (f : ℂ → ℂ) : ℝ × ℝ → ℝ :=
  fun q => -funkHeckeCoefficient n (k + 1) (fun t => (f ((q.2 * t : ℝ) + q.1 * I)).im)

/-- **Plane-wave integrals against `Pₖ` in polar axial form** [DSS92, III.4.1, p. 338, after
(4.5)]: off the axis, `∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) Pₖ(ω) dσ(ω) = (A(x₀, ρ) + ω B(x₀, ρ)) Pₖ(ω)`,
`ρ = |x|`, `ω = x/ρ`, with `A`, `B` the Funk–Hecke coefficients. -/
theorem planeWaveIntegral_eq_axialPolarMul {f : ℂ → ℂ} (hf : Continuous f)
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    {p : ℝ × EuclideanPoint n} (hp : p.2 ≠ 0) :
    planeWaveIntegral n f (sphereRestrictCoord n M) p =
      axialPolarMul n (planeWaveVekuaA n k f) (planeWaveVekuaB n k f)
        (cliffordPolynomialRealize n M) p := by
  obtain ⟨x₀, x⟩ := p
  obtain ⟨r, hr, η, rfl⟩ := exists_eq_smul_euclideanSpaceEquiv (x := x) hp
  have hc : Continuous fun s : ℝ => f ((r * s : ℝ) + x₀ * I) :=
    hf.comp ((continuous_ofReal.comp (continuous_const.mul continuous_id)).add continuous_const)
  have hsq : √(euclideanNormSq (r • euclideanSpaceEquiv n η.1)) = r :=
    sqrt_euclideanNormSq_smul_unitSphere η hr.le
  have hrep := sphereIntegral_planeWave_mul_sphereRestrict_of_continuous hc hM η
  simp only [planeWaveIntegral, sphereRestrictCoord_apply, sphereCoordinates_apply,
    LinearEquiv.symm_apply_apply]
  rw [hrep]
  simp only [axialPolarMul, hsq, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, planeWaveVekuaA,
    planeWaveVekuaB, sphereRestrict_apply, neg_smul, sub_eq_add_neg]

/-- **The Funk–Hecke link between the Cauchy–Riemann and the Vekua systems** [DSS92, III.4.1,
p. 338]: for `0 < n`, `f` entire and `Pₖ ≠ 0` homogeneous monogenic of degree `k`, the
coefficients `A(x₀, ρ) = λ_k(Re f(ρ · + i x₀))`, `B(x₀, ρ) = −λ_{k+1}(Im f(ρ · + i x₀))` of the
monogenic plane-wave integral `∫ ψ_ω(f(⟨x, ω⟩ + i x₀)) Pₖ(ω) dσ(ω)` are smooth on `ρ > 0` and
solve the Vekua system `∂₀A − ∂_ρB = (k + n − 1)/ρ B`, `∂₀B + ∂_ρA = k/ρ A` there. -/
theorem planeWaveVekua_contDiffOn_axialCauchyRiemann (hn : 0 < n) {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (hM0 : M ≠ 0) :
    ContDiffOn ℝ ∞ (planeWaveVekuaA n k f) {q : ℝ × ℝ | 0 < q.2} ∧
      ContDiffOn ℝ ∞ (planeWaveVekuaB n k f) {q : ℝ × ℝ | 0 < q.2} ∧
      ∀ q : ℝ × ℝ, 0 < q.2 →
        axialTimeDeriv (planeWaveVekuaA n k f) q - axialRadialDeriv (planeWaveVekuaB n k f) q =
            ((n : ℝ) + k - 1) / q.2 * planeWaveVekuaB n k f q ∧
          axialTimeDeriv (planeWaveVekuaB n k f) q + axialRadialDeriv (planeWaveVekuaA n k f) q =
            k / q.2 * planeWaveVekuaA n k f q := by
  obtain ⟨hPk, hmono⟩ := (mem_homogeneousMonogenicSubmodule M).1 hM
  have hV : IsOpen {q : ℝ × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hF : SmoothCKMonogenicOnNhd (planeWaveIntegral n f (sphereRestrictCoord n M))
      (axialPolarDomain n {q : ℝ × ℝ | 0 < q.2}) :=
    (smoothCKMonogenicOnNhd_planeWaveIntegral isOpen_univ hf.differentiableOn
      (sphereRestrictCoord n M) isOpen_univ fun _ _ _ => Set.mem_univ _).mono
      (Set.subset_univ _)
  have hFeq : Set.EqOn (planeWaveIntegral n f (sphereRestrictCoord n M))
      (axialPolarMul n (planeWaveVekuaA n k f) (planeWaveVekuaB n k f)
        (cliffordPolynomialRealize n M)) (axialPolarDomain n {q : ℝ × ℝ | 0 < q.2}) :=
    fun p hp => planeWaveIntegral_eq_axialPolarMul hf.continuous hM fun h => by
      have := hp
      simp only [axialPolarDomain, Set.mem_ofPred_eq, h] at this
      simp [euclideanNormSq] at this
  obtain ⟨hA, hB, hsys⟩ := axialPolarCauchyRiemann_of_smoothCKMonogenicOnNhd hn hV (fun q hq => hq)
    hPk hmono hM0 hF hFeq
  exact ⟨hA, hB, fun q hq => hsys q hq⟩

end CliffordAnalysis
