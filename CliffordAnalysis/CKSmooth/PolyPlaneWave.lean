/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.ExponentialPlaneWave

/-!
# The CK extensions of `xʲ Pₖ` as plane-wave integrals

[Som88, Proposition 4, p. 110]; [DSS92, III.4.1, p. 338]. For `Pₖ` a homogeneous monogenic
polynomial of degree `k`, the polynomial plane-wave integrals

`∫_{S^{n−1}} ωᵏ (x₀ + ⟨x, ω⟩ ω)^{k+j} Pₖ(ω) dσ(ω)`

(`planeWaveIntegral` of `(−i)ᵏ (−i z)^{k+j}`, `CKSmooth/ExponentialPlaneWave.lean`) are monogenic
polynomials (`smoothCKMonogenicOnNhd_polyPlaneWave`), equal on `x₀ = 0` to `μ_{k+j} xʲ Pₖ(x)` with
the Funk–Hecke constant `μ_{k+j} = (−1)ᵏ λ(t^{k+j})`, so by the uniqueness of the CK extension

`∫ ωᵏ (x₀ + ⟨x, ω⟩ ω)^{k+j} Pₖ(ω) dσ(ω) = CK(μ_{k+j} xʲ Pₖ)`
(`planeWaveIntegral_polyPlaneWave_eq_ckExtension`),

the source's plane-wave representation of the axial monogenics `p_{k+2s,k,m} Pₖ` and
`q_{k+2s+1,k,m} Pₖ` (`j = 2s`, `2s + 1`), which span the inner spherical monogenics. The source's
plane wave is `(⟨x, t⟩ − x₀ t)ˡ`, its weight `Pₖ(t)` or `t Pₖ(t)`, and its constants
`ω_{m−1} C_k(l)` through Γ-functions; here the weight `ωᵏ` keeps every `j` in one formula and the
constant is `μ_{k+j}`, not evaluated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- The moments `K_c(x) = ∫ ⟨x, ω⟩ᶜ ω^{c+k} Pₖ(ω) dσ(ω)` are polynomial, hence smooth. -/
theorem contDiff_expPlaneWaveMoment (hn : 0 < n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (c : ℕ) :
    ContDiff ℝ ∞ fun x => 𝔈 (expPlaneWaveMoment k c P x) := by
  rcases lt_or_ge c k with h | h
  · have hfun : (fun x => 𝔈 (expPlaneWaveMoment k c P x)) = fun _ => 0 := by
      funext x
      rw [expPlaneWaveMoment_eq_zero hn hP h, map_zero]
    rw [hfun]
    exact contDiff_const
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    have hfun : (fun x => 𝔈 (expPlaneWaveMoment k (k + j) P x)) = fun x =>
        expPlaneWaveCoeff n k j •
          𝔈 (cliffordPolynomialRealize n (polynomialPositionPower j P) x) := by
      funext x
      rw [expPlaneWaveMoment_eq hn hP, map_smul]
    rw [hfun]
    exact (contDiff_const (c := expPlaneWaveCoeff n k j)).smul
      (cliffordPolynomialRealize_smooth (polynomialPositionPower j P))

/-- **The polynomial plane-wave integrals are monogenic** on `ℝ^{n+1}`, `n ≥ 1`. -/
theorem smoothCKMonogenicOnNhd_polyPlaneWave (hn : 0 < n) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (b : ℕ) :
    SmoothCKMonogenicOnNhd
      (planeWaveIntegral n (fun z => (-I) ^ k * (-I * z) ^ b) (sphereRestrictCoord n P)) univ := by
  have hfun : ckCoordinates (planeWaveIntegral n (fun z => (-I) ^ k * (-I * z) ^ b)
      (sphereRestrictCoord n P)) = fun p => ∑ c ∈ Finset.range (b + 1),
        ((b.choose c : ℝ) * p.1 ^ (b - c)) • 𝔈 (expPlaneWaveMoment k c P p.2) := by
    funext ⟨t, x⟩
    simp only [ckCoordinates]
    rw [planeWaveIntegral_polyPlaneWave, map_sum]
    simp only [map_smul]
  have hsm : ContDiff ℝ ∞ (ckCoordinates (planeWaveIntegral n (fun z => (-I) ^ k * (-I * z) ^ b)
      (sphereRestrictCoord n P))) := by
    rw [hfun]
    exact ContDiff.sum fun c _ => (contDiff_const.mul (contDiff_fst.pow _)).smul
      ((contDiff_expPlaneWaveMoment hn hP c).comp contDiff_snd)
  exact fun p _ => ⟨hsm.contDiffAt, smoothCKDirac_planeWaveIntegral (by fun_prop) _ p⟩

/-- **The CK extension of `xʲ Pₖ` as a plane-wave integral** [Som88, Proposition 4, p. 110],
`n ≥ 1`: `∫ ωᵏ (x₀ + ⟨x, ω⟩ ω)^{k+j} Pₖ(ω) dσ(ω) = CK(μ_{k+j} xʲ Pₖ)`, `μ_{k+j}` the Funk–Hecke
constant `(−1)ᵏ λ(t^{k+j})`. -/
theorem planeWaveIntegral_polyPlaneWave_eq_ckExtension (hn : 1 ≤ n) {k : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) (j : ℕ) :
    planeWaveIntegral n (fun z => (-I) ^ k * (-I * z) ^ (k + j)) (sphereRestrictCoord n P) =
      ckRealize n (ckExtension (expPlaneWaveCoeff n k j • polynomialPositionPower j P)) := by
  funext p
  refine eqOn_ckRealize_ckExtension hn isOpen_univ isPreconnected_univ
    (smoothCKMonogenicOnNhd_polyPlaneWave (by omega) hP (k + j)) isOpen_univ subset_rfl
    (p₀ := (0, 0)) (mem_univ _) rfl ?_ (mem_univ p)
  rintro ⟨t, x⟩ - ht
  simp only at ht
  subst ht
  rw [planeWaveIntegral_polyPlaneWave_zero, expPlaneWaveMoment_eq (by omega) hP, map_smul]
  rfl

end CliffordAnalysis
