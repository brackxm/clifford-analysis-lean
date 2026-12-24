/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.SphericalHarmonics.ZonalCircle
public import CliffordAnalysis.Spherical.Moments
public import ClassicalAnalysis.Gegenbauer.Completeness
public import CliffordAnalysis.Spherical.HilbertSum
public import CliffordAnalysis.Spherical.Spin.Rotation

/-!
# The Funk–Hecke formula

For a function `F` of one real variable and a pole `η ∈ S^{n−1}`, the function
`ω ↦ F(⟨ω, η⟩)` is invariant under the rotations fixing `η`, and so is its projection onto the
spherical harmonics `H_k` of degree `k`; the invariant elements of `H_k` are the multiples of the
zonal harmonic `Z_k(·, η)` of `ClassicalAnalysis/SphericalHarmonics/Zonal.lean`.  Pairing with `Y ∈ H_k` sees only that
projection, hence **the Funk–Hecke formula**

  `∫_{S^{n−1}} F(⟨ω, η⟩) Y(ω) dσ(ω) = λ_k(F) Y(η)`,

with a constant `λ_k(F)` depending only on `n`, `k` and `F`.  For `n ≥ 3` it is
`∫ F(⟨ω, η⟩) C_k^μ(⟨ω, η⟩) dσ(ω) / C_k^μ(1)`, `μ = (n − 2)/2`, and, through the pushforward of
`σ` under `ω ↦ ⟨ω, η⟩`, the classical
`σ(S^{n−2}) ∫_{−1}^{1} F(t) C_k^μ(t)/C_k^μ(1) (1 − t²)^{(n−3)/2} dt`; on the circle `T_k` replaces
`C_k^μ / C_k^μ(1)`.

## Main results

* `funkHeckeCoefficient`, `funkHeckeCoefficient_eq` — the constant
  `λ_k(F) = (dim H_k)⁻¹ ∫∫ F(⟨ω, η⟩) Z_k(ω, η) dσ(ω) dσ(η)`, and
  `λ_k(F) = ∫ F(⟨ω, η⟩) Z_k(ω, η) dσ(ω) / Z_k(η, η)` for every `η`
  (`integral_comp_inner_mul_zonalKernel_eq`: the inner integral does not depend on `η`).
* `integral_comp_inner_mul_sphericalHarmonic` — **the Funk–Hecke formula**: for `F` continuous,
  `Y ∈ H_k` and every `η`, `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = λ_k(F) Y(η)`; no hypothesis on `n`.
* `eval_inner_eq_sum_funkHeckeCoefficient_mul_zonalKernel` — **the expansion**: for a real
  polynomial `F`, `F(⟨ω, η⟩) = ∑_{k ≤ deg F} λ_k(F) Z_k(ω, η)`; for `n ≥ 3`, in Gegenbauer
  polynomials (`eval_inner_eq_sum_funkHeckeCoefficient_mul_gegenbauerPolynomial`).
* `funkHeckeCoefficient_add`, `funkHeckeCoefficient_const_mul` — `λ_k` is linear on continuous
  functions.
* `funkHeckeCoefficient_eq_integral_gegenbauerPolynomial`,
  `integral_comp_inner_mul_sphericalHarmonic_eq_gegenbauer` — `n ≥ 3`:
  `λ_k(F) = ∫ F(⟨ω, η⟩) C_k^μ(⟨ω, η⟩) dσ(ω) / C_k^μ(1)`;
  `funkHeckeCoefficient_two_eq_integral_chebyshev` — `n = 2`:
  `λ_k(F) = ∫ F(⟨ω, η⟩) T_k(⟨ω, η⟩) dσ(ω)`.
* `integral_eval_inner_eq_gegenbauerIntegral`, `integral_eval_inner_two_eq_gegenbauerIntegral` —
  **the pushforward of `σ` under `ω ↦ ⟨ω, η⟩`** on polynomials `G`:
  `∫ G(⟨ω, η⟩) dσ(ω) = σ(S^{n−2}) ∫_{−1}^{1} G(t) (1 − t²)^{(n−3)/2} dt` for `n ≥ 3` and `n = 2`.
* `funkHeckeCoefficient_eq_intervalIntegral`, `funkHeckeCoefficient_two_eq_intervalIntegral` —
  **the one-variable form** for polynomial `F`:
  `λ_k(F) = σ(S^{n−2}) ∫_{−1}^{1} F(t) C_k^μ(t)/C_k^μ(1) (1 − t²)^{(n−3)/2} dt` (`n ≥ 3`) and
  `λ_k(F) = 2 ∫_{−1}^{1} F(t) T_k(t) (1 − t²)^{−1/2} dt` (`n = 2`).
* Auxiliary: `eq_div_zonalKernel_mul_of_invariant` (an element of `H_k` invariant under the
  rotations fixing `ξ` is `Y(ξ) Z_k(·, ξ)/Z_k(ξ, ξ)`, every `n`), `integral_zonalKernel_mul_of_mem`
  (the reproducing property for functions), `sphereMeasure_real_univ_eq_mul_integral`
  (`σ(S^{n−1}) = σ(S^{n−2}) ∫_{−1}^{1} (1 − t²)^{(n−3)/2} dt`),
  `gegenbauerIntegral_zero_chebyshev_T` (`∫ T_k (1 − t²)^{−1/2} = 0`, `k ≥ 1`),
  `span_range_eq_top_of_coeff_ne_zero`.

## The route

The projection of `F(⟨·, η⟩)` onto `H_k` is `ω ↦ ∫ Z_k(ω, ζ) F(⟨ζ, η⟩) dσ(ζ)` (the reproducing
property `integral_zonalKernel_mul`); the rotation invariance of `σ` and of `Z_k` makes it
invariant under the stabilizer of `η`, and such a harmonic is a multiple of `Z_k(·, η)`: for
`n ≥ 2` both are profiles in `⟨ω, η⟩` solving the zonal equation (`exists_profile_of_invariant`,
`exists_zonalProfile`), whose polynomial solutions of degree at most `k` form a line; for `n = 1`
the harmonic is `⟨ω, η⟩ᵏ` times its value at `η`.  The pushforward is proved on the basis
`C_k^μ` (`T_k` for `n = 2`) of `ℝ[X]`: both sides are `σ(S^{n−1})` at `k = 0` and vanish for
`k ≥ 1`, by the mean zero of the spherical harmonic `C_k^μ(⟨·, η⟩)` on the sphere and by the
orthogonality of `C_k^μ` to `C_0^μ = 1` on `[−1, 1]`.  No moment of the sphere is computed.

## Hypotheses

The formula, the expansion and the linearity hold for every `n` (for `n = 0` the sphere is empty
and `λ_k = 0`); `F` continuous for the formula, a polynomial for the expansion.  The Gegenbauer
forms need `n ≥ 3` (`C_k^0 = 0` for `k ≥ 1`), the Chebyshev ones `n = 2`; the pushforward and the
one-variable form are stated here for polynomials.

## Sources

The Funk–Hecke formula is classical; nothing here is pinned to a page of the sources.

## What is not here

The pushforward and the one-variable form for continuous `F`, and the pushforward as a measure,
are in `Spherical/FunkHeckeContinuous.lean`; the Funk–Hecke formula for spherical monogenics is
`Spherical/MonogenicFunkHecke.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## The zonal harmonic as a function -/

/-- `ζ ↦ Z_k(ω, ζ)` is a spherical harmonic of degree `k`. -/
theorem zonalKernel_mem_sphericalHarmonicSubmodule (k : ℕ) (ω : unitSphere n) :
    (fun ζ => zonalKernel n k ω ζ) ∈ sphericalHarmonicSubmodule n k := by
  obtain ⟨p, hp, hpZ⟩ := exists_sphericalHarmonicEval_eq k (zonalHarmonic n k ω)
  exact ⟨p, hp, funext fun ζ => (hpZ ζ).symm⟩

/-- `ζ ↦ Z_k(ω, ζ)` is continuous. -/
theorem continuous_zonalKernel_right (k : ℕ) (ω : unitSphere n) :
    Continuous fun ζ => zonalKernel n k ω ζ :=
  continuous_sphericalHarmonicEval k (zonalHarmonic n k ω)

/-- `ω ↦ Z_k(ω, η)` is continuous. -/
theorem continuous_zonalKernel_left (k : ℕ) (η : unitSphere n) :
    Continuous fun ω => zonalKernel n k ω η :=
  (continuous_zonalKernel_right k η).congr fun ω => zonalKernel_comm k η ω

/-- A spherical harmonic is continuous on the sphere. -/
theorem continuous_of_mem_sphericalHarmonicSubmodule {k : ℕ} {Y : unitSphere n → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule n k) : Continuous Y := by
  obtain ⟨p, -, rfl⟩ := hY
  exact continuous_scalarSphereRestrict p

/-- **The reproducing property for spherical harmonics as functions**: for `Y ∈ H_k`,
`∫ Z_k(ω, ζ) Y(ζ) dσ(ζ) = Y(ω)`. -/
theorem integral_zonalKernel_mul_of_mem {k : ℕ} {Y : unitSphere n → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule n k) (ω : unitSphere n) :
    ∫ ζ, zonalKernel n k ω ζ * Y ζ ∂sphereMeasure n = Y ω := by
  obtain ⟨p, hp, rfl⟩ := hY
  have hmem : sphereRestrictLp n p ∈ sphericalHarmonicLp n k := ⟨p, hp, rfl⟩
  have hS : sphericalHarmonicProjection n k (sphereRestrictLp n p) = sphereRestrictLp n p :=
    Submodule.starProjection_eq_self_iff.2 hmem
  calc ∫ ζ, zonalKernel n k ω ζ * scalarSphereRestrict n p ζ ∂sphereMeasure n
      = ∫ ζ, zonalKernel n k ω ζ * sphereRestrictLp n p ζ ∂sphereMeasure n :=
        integral_congr_ae (by filter_upwards [sphereRestrictLp_ae_eq p] with ζ h; rw [h])
    _ = sphericalHarmonicEval n k ω ⟨sphericalHarmonicProjection n k (sphereRestrictLp n p),
          sphericalHarmonicProjection_mem k _⟩ := integral_zonalKernel_mul k ω _
    _ = sphericalHarmonicEval n k ω ⟨sphereRestrictLp n p, p, hp, rfl⟩ := by
        congr 1
        exact Subtype.ext hS
    _ = scalarSphereRestrict n p ω := sphericalHarmonicEval_sphereRestrictLp hp ω

/-- For `Y ∈ H_j`, `j ≠ k`: `∫ Z_k(ω, ζ) Y(ζ) dσ(ζ) = 0`. -/
theorem integral_zonalKernel_mul_eq_zero_of_ne {j k : ℕ} {Y : unitSphere n → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule n j) (hjk : j ≠ k) (ω : unitSphere n) :
    ∫ ζ, zonalKernel n k ω ζ * Y ζ ∂sphereMeasure n = 0 :=
  integral_sphericalHarmonic_mul_eq_zero_of_ne (zonalKernel_mem_sphericalHarmonicSubmodule k ω) hY
    (Ne.symm hjk)

/-! ## Spherical harmonics invariant about a pole -/

/-- On `S⁰ = {±1}` every spherical harmonic of degree `k` is a multiple of `Z_k(·, ξ)`. -/
theorem exists_eq_mul_zonalKernel_one {k : ℕ} {Y : unitSphere 1 → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule 1 k) (ξ : unitSphere 1) :
    ∃ c : ℝ, ∀ ω, Y ω = c * zonalKernel 1 k ω ξ := by
  obtain ⟨p, hp, rfl⟩ := hY
  rcases eq_or_ne (Module.finrank ℝ (scalarHarmonicSubmodule 1 k)) 0 with hd | hd
  · have hbot := Submodule.finrank_eq_zero.1 hd
    rw [SetLike.mem_coe, hbot, Submodule.mem_bot] at hp
    exact ⟨0, fun ω => by rw [hp, map_zero, zero_mul]; rfl⟩
  have hd' : (Module.finrank ℝ (scalarHarmonicSubmodule 1 k) : ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨2 / Module.finrank ℝ (scalarHarmonicSubmodule 1 k) * scalarSphereRestrict 1 p ξ,
    fun ω => ?_⟩
  rw [SetLike.mem_coe, mem_scalarHarmonicSubmodule] at hp
  set t := inner ℝ (ω : EuclideanSpace ℝ (Fin 1)) ξ with ht
  have hξ := sum_sq_of_mem_unitSphere ξ.2
  have hωt : (ω : EuclideanSpace ℝ (Fin 1)) = t • (ξ : EuclideanSpace ℝ (Fin 1)) := by
    ext i
    fin_cases i
    simp only [Fin.sum_univ_one] at hξ
    simp only [t, real_inner_euclideanSpace_eq_sum, Fin.sum_univ_one, PiLp.smul_apply,
      smul_eq_mul, Fin.zero_eta]
    linear_combination -(ω : EuclideanSpace ℝ (Fin 1)) 0 * hξ
  have hY : scalarSphereRestrict 1 p ω = t ^ k * scalarSphereRestrict 1 p ξ := by
    rw [scalarSphereRestrict_apply, scalarSphereRestrict_apply, hωt, map_smul,
      mvPolynomial_eval_smul_of_isHomogeneous hp.1]
  rw [hY, zonalKernel_one, ← ht]
  field_simp

/-- **Spherical harmonics invariant under the stabilizer of a pole are zonal**: if `Y ∈ H_k`
satisfies `Y(A ω) = Y(ω)` for every `A ∈ O(n)` fixing `ξ`, then `Y = c Z_k(·, ξ)` for a constant
`c`.  No hypothesis on `n`: for `n ≥ 2` both `Y` and `Z_k(·, ξ)` are profiles in `⟨ω, ξ⟩`
solving the zonal equation, whose polynomial solutions of degree at most `k` form a line; for
`n = 1`, `dim H_k ≤ 1`; for `n = 0` there is no `ξ`. -/
theorem exists_eq_mul_zonalKernel_of_invariant {k : ℕ} {Y : unitSphere n → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule n k) (ξ : unitSphere n)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, orthogonalSphereHomeomorph A ξ = ξ →
      ∀ ω, Y (orthogonalSphereHomeomorph A ω) = Y ω) :
    ∃ c : ℝ, ∀ ω, Y ω = c * zonalKernel n k ω ξ := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n
    · exact isEmptyElim ξ
    · exact exists_eq_mul_zonalKernel_one hY ξ
  obtain ⟨p, hp, rfl⟩ := hY
  obtain ⟨R, hR, -⟩ := exists_orthogonal_apply_eq (zonalPole hn) ξ
  -- `q = p ∘ R`, a harmonic whose restriction depends only on `ω₀`
  set q := scalarLinearSubst (orthogonalMatrix R) p
  have hq : q ∈ scalarHarmonicSubmodule n k := scalarLinearSubst_mem_scalarHarmonicSubmodule R.2 hp
  have hqR : ∀ ζ, scalarSphereRestrict n q ζ =
      scalarSphereRestrict n p (orthogonalSphereHomeomorph R ζ) := fun ζ => by
    rw [scalarSphereRestrict_scalarLinearSubst]
  have hinner : ∀ ζ : unitSphere n, inner ℝ (orthogonalSphereHomeomorph R ζ :
      EuclideanSpace ℝ (Fin n)) ξ = (ζ : EuclideanSpace ℝ (Fin n)) ⟨0, by omega⟩ := fun ζ => by
    rw [← hR, inner_orthogonalSphereHomeomorph, inner_zonalPole]
  obtain ⟨F, hdeg, hL, hF⟩ := exists_profile_of_invariant hn hq fun ζ ζ' h => by
    rw [hqR, hqR]
    obtain ⟨A, hA, hAξ⟩ := exists_orthogonal_apply_eq_apply_eq (ω := orthogonalSphereHomeomorph R ζ)
      (η := ξ) (ω' := orthogonalSphereHomeomorph R ζ') (η' := ξ) (by rw [hinner, hinner, h])
    rw [← hA, hinv A hAξ]
  have key : ∀ ω', scalarSphereRestrict n p ω' =
      F.eval (inner ℝ (ω' : EuclideanSpace ℝ (Fin n)) ξ) := fun ω' => by
    have hω' : orthogonalSphereHomeomorph R (orthogonalSphereHomeomorph R⁻¹ ω') = ω' := by
      rw [← orthogonalSphereHomeomorph_mul, mul_inv_cancel, orthogonalSphereHomeomorph_one]
    have h := hF (orthogonalSphereHomeomorph R⁻¹ ω')
    rw [hqR, hω', ← hinner, hω'] at h
    exact h
  -- the profile `G` of the zonal kernel solves the same equation
  obtain ⟨G, hGdeg, hGL, hGZ⟩ := exists_zonalProfile hn k
  have hc : ∀ i < k, (k : ℝ) * (k + n - 2) - (i : ℝ) * ((i : ℝ) - 1) - ((n : ℝ) - 1) * i ≠ 0 := by
    intro i hi
    have hik : (i : ℝ) + 1 ≤ k := by exact_mod_cast hi
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [show (k : ℝ) * (k + n - 2) - (i : ℝ) * ((i : ℝ) - 1) - ((n : ℝ) - 1) * i =
      (k - i) * (k + i + n - 2) by ring]
    exact mul_ne_zero (by linarith) (by linarith)
  by_cases hGk : G.coeff k = 0
  · -- then `Z_k = 0`, every `Z_ω` vanishes and so does every element of `H_k`
    have hG0 := eq_zero_of_zonalOperator_eq_zero hc hGL hGdeg hGk
    refine ⟨0, fun ω => ?_⟩
    have hZ0 : zonalHarmonic n k ω = 0 := by
      have h := zonalKernel_self_eq_norm_sq k ω
      rw [hGZ, hG0, Polynomial.eval_zero] at h
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h.symm)
    rw [zero_mul, ← sphericalHarmonicEval_sphereRestrictLp hp, ← inner_zonalHarmonic, hZ0,
      inner_zero_left]
  · have hFG := eq_C_mul_of_zonalOperator_eq_zero hc hL hGL hdeg hGdeg hGk
    refine ⟨F.coeff k / G.coeff k, fun ω => ?_⟩
    rw [key]
    conv_lhs => rw [hFG]
    rw [Polynomial.eval_mul, Polynomial.eval_C, hGZ]

/-- **The normalized form**: an invariant `Y ∈ H_k` is `Y(ω) = Y(ξ) Z_k(ω, ξ) / Z_k(ξ, ξ)`.  No
hypothesis on `n`; if `Z_k(ξ, ξ) = 0` both sides vanish. -/
theorem eq_div_zonalKernel_mul_of_invariant {k : ℕ} {Y : unitSphere n → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule n k) (ξ : unitSphere n)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, orthogonalSphereHomeomorph A ξ = ξ →
      ∀ ω, Y (orthogonalSphereHomeomorph A ω) = Y ω)
    (ω : unitSphere n) :
    Y ω = Y ξ / zonalKernel n k ξ ξ * zonalKernel n k ω ξ := by
  obtain ⟨c, hc⟩ := exists_eq_mul_zonalKernel_of_invariant hY ξ hinv
  rcases eq_or_ne (zonalKernel n k ξ ξ) 0 with h0 | h0
  · have h := abs_zonalKernel_le k ω ξ
    rw [h0] at h
    rw [hc, abs_nonpos_iff.1 h, h0]
    simp
  · rw [hc ω, hc ξ]
    field_simp

/-! ## The Funk–Hecke formula -/

/-- **The Funk–Hecke constant** `λ_k(F) = (dim H_k)⁻¹ ∫∫ F(⟨ω, η⟩) Z_k(ω, η) dσ(ω) dσ(η)`.  The
inner integral does not depend on `η` (`integral_comp_inner_mul_zonalKernel_eq`), so
`λ_k(F) = ∫ F(⟨ω, η⟩) Z_k(ω, η) dσ(ω) / Z_k(η, η)` for every `η` (`funkHeckeCoefficient_eq`). -/
def funkHeckeCoefficient (n k : ℕ) (F : ℝ → ℝ) : ℝ :=
  (∫ η, ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * zonalKernel n k ω η
      ∂sphereMeasure n ∂sphereMeasure n) /
    Module.finrank ℝ (scalarHarmonicSubmodule n k)

/-- `∫ F(⟨ω, η⟩) Z_k(ω, η) dσ(ω)` does not depend on `η`: `O(n)` is transitive on the sphere and
`σ`, `⟨·, ·⟩` and `Z_k` are invariant. -/
theorem integral_comp_inner_mul_zonalKernel_eq (k : ℕ) (F : ℝ → ℝ) (η η' : unitSphere n) :
    ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * zonalKernel n k ω η ∂sphereMeasure n =
      ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η') * zonalKernel n k ω η'
        ∂sphereMeasure n := by
  obtain ⟨A, rfl, -⟩ := exists_orthogonal_apply_eq η η'
  have h := integral_comp_orthogonalSphereHomeomorph A (fun ω =>
    F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) (orthogonalSphereHomeomorph A η)) *
      zonalKernel n k ω (orthogonalSphereHomeomorph A η))
  simp only [inner_orthogonalSphereHomeomorph, zonalKernel_orthogonalSphereHomeomorph] at h
  exact h

/-- **The Funk–Hecke constant at a pole**: for every `η`,
`λ_k(F) = ∫ F(⟨ω, η⟩) Z_k(ω, η) dσ(ω) / Z_k(η, η)`. -/
theorem funkHeckeCoefficient_eq (k : ℕ) (F : ℝ → ℝ) (η : unitSphere n) :
    funkHeckeCoefficient n k F =
      (∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * zonalKernel n k ω η
        ∂sphereMeasure n) / zonalKernel n k η η := by
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · exact isEmptyElim η
    · exact h
  rw [funkHeckeCoefficient, zonalKernel_self_eq_finrank_div hn,
    show (fun η' : unitSphere n => ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η') *
        zonalKernel n k ω η' ∂sphereMeasure n) = fun _ => ∫ ω,
        F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * zonalKernel n k ω η ∂sphereMeasure n from
      funext fun η' => integral_comp_inner_mul_zonalKernel_eq k F η' η,
    integral_const, smul_eq_mul, div_div_eq_mul_div]
  ring

/-- **The Funk–Hecke formula**: for `F : ℝ → ℝ` continuous, `Y` a spherical harmonic of degree
`k` and `η ∈ S^{n−1}`, `∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = λ_k(F) Y(η)`, with `λ_k(F)`
(`funkHeckeCoefficient`) depending only on `n`, `k` and `F`.  No hypothesis on `n`.

`ω ↦ ∫ Z_k(ω, ζ) F(⟨ζ, η⟩) dσ(ζ)` is the projection of `F(⟨·, η⟩)` onto `H_k` (the reproducing
property); it is invariant under the rotations fixing `η`, hence a multiple of `Z_k(·, η)`
(`eq_div_zonalKernel_mul_of_invariant`), and the pairing with `Y` only sees this projection. -/
theorem integral_comp_inner_mul_sphericalHarmonic {F : ℝ → ℝ} (hF : Continuous F) {k : ℕ}
    {Y : unitSphere n → ℝ} (hY : Y ∈ sphericalHarmonicSubmodule n k) (η : unitSphere n) :
    ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * Y ω ∂sphereMeasure n =
      funkHeckeCoefficient n k F * Y η := by
  have hFc : Continuous fun ω : unitSphere n => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) :=
    hF.comp (continuous_subtype_val.inner continuous_const)
  obtain ⟨fL, hfL⟩ : ∃ fL : Lp ℝ 2 (sphereMeasure n),
      fL =ᵐ[sphereMeasure n] fun ω => F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) :=
    ⟨ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure n) ℝ ⟨_, hFc⟩,
      ContinuousMap.coeFn_toLp (E := ℝ) (𝕜 := ℝ) (sphereMeasure n) _⟩
  set I : unitSphere n → ℝ := fun ω =>
    ∫ ζ, zonalKernel n k ω ζ * F (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n
    with hIdef
  -- `I` is the projection of `F(⟨·, η⟩)` onto `H_k`
  have hIs : ∀ ω, I ω = sphericalHarmonicEval n k ω
      ⟨sphericalHarmonicProjection n k fL, sphericalHarmonicProjection_mem k fL⟩ := fun ω => by
    rw [← integral_zonalKernel_mul k ω fL]
    refine integral_congr_ae ?_
    filter_upwards [hfL] with ζ h
    rw [h]
  have hImem : I ∈ sphericalHarmonicSubmodule n k := by
    obtain ⟨p, hp, hpe⟩ := exists_sphericalHarmonicEval_eq k
      ⟨sphericalHarmonicProjection n k fL, sphericalHarmonicProjection_mem k fL⟩
    exact ⟨p, hp, funext fun ω => by rw [hIs, hpe]⟩
  -- `I` is invariant under the rotations fixing `η`
  have hIinv : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, orthogonalSphereHomeomorph A η = η →
      ∀ ω, I (orthogonalSphereHomeomorph A ω) = I ω := by
    intro A hA ω
    simp only [hIdef]
    rw [← integral_comp_orthogonalSphereHomeomorph A]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    have e : inner ℝ (orthogonalSphereHomeomorph A ζ : EuclideanSpace ℝ (Fin n)) η =
        inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η := by
      conv_lhs => rw [← hA]
      exact inner_orthogonalSphereHomeomorph A ζ η
    simp only [zonalKernel_orthogonalSphereHomeomorph, e]
  have hIc := eq_div_zonalKernel_mul_of_invariant hImem η hIinv
  have hlam : funkHeckeCoefficient n k F = I η / zonalKernel n k η η := by
    rw [funkHeckeCoefficient_eq k F η, hIdef]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [zonalKernel_comm k ω η, mul_comm]
  -- the pairing with `Y` sees only the projection `I`
  obtain ⟨p, hp, rfl⟩ := hY
  have hy : sphereRestrictLp n p ∈ sphericalHarmonicLp n k := ⟨p, hp, rfl⟩
  have h1 : ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * scalarSphereRestrict n p ω
      ∂sphereMeasure n = inner ℝ fL (sphereRestrictLp n p) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hfL, sphereRestrictLp_ae_eq p] with ω h₁ h₂
    rw [h₁, h₂, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _
  have h2 : inner ℝ fL (sphereRestrictLp n p) =
      inner ℝ (sphericalHarmonicProjection n k fL) (sphereRestrictLp n p) := by
    rw [sphericalHarmonicProjection, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hy]
  have h3 : inner ℝ (sphericalHarmonicProjection n k fL) (sphereRestrictLp n p) =
      ∫ ω, I ω * scalarSphereRestrict n p ω ∂sphereMeasure n := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [sphericalHarmonicEval_ae_eq k
      ⟨sphericalHarmonicProjection n k fL, sphericalHarmonicProjection_mem k fL⟩,
      sphereRestrictLp_ae_eq p] with ω h₁ h₂
    have h₁' : (sphericalHarmonicProjection n k fL : unitSphere n → ℝ) ω =
        sphericalHarmonicEval n k ω
          ⟨sphericalHarmonicProjection n k fL, sphericalHarmonicProjection_mem k fL⟩ := h₁
    rw [RCLike.inner_apply, conj_trivial, hIs, h₁', h₂]
    ring
  rw [h1, h2, h3, show (fun ω => I ω * scalarSphereRestrict n p ω) = fun ω =>
      I η / zonalKernel n k η η * (zonalKernel n k η ω * scalarSphereRestrict n p ω) from
    funext fun ω => by rw [hIc ω, zonalKernel_comm k ω η]; ring,
    integral_const_mul, integral_zonalKernel_mul_of_mem ⟨p, hp, rfl⟩ η, hlam]

/-! ## Linearity -/

/-- For `n = 0` the constant is `0`. -/
theorem funkHeckeCoefficient_of_isEmpty [IsEmpty (unitSphere n)] (k : ℕ) (F : ℝ → ℝ) :
    funkHeckeCoefficient n k F = 0 := by
  simp [funkHeckeCoefficient, Measure.eq_zero_of_isEmpty (sphereMeasure n)]

/-- **`λ_k` is additive** on continuous functions. -/
theorem funkHeckeCoefficient_add {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) (k : ℕ) :
    funkHeckeCoefficient n k (fun t => F t + G t) =
      funkHeckeCoefficient n k F + funkHeckeCoefficient n k G := by
  rcases isEmpty_or_nonempty (unitSphere n) with h | ⟨⟨η⟩⟩
  · simp only [funkHeckeCoefficient_of_isEmpty, add_zero]
  have hi : ∀ H : ℝ → ℝ, Continuous H → Integrable (fun ω : unitSphere n =>
      H (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * zonalKernel n k ω η) (sphereMeasure n) :=
    fun H hH => integrable_sphereMeasure_of_continuous
      ((hH.comp (continuous_subtype_val.inner continuous_const)).mul
        (continuous_zonalKernel_left k η))
  rw [funkHeckeCoefficient_eq k _ η, funkHeckeCoefficient_eq k F η, funkHeckeCoefficient_eq k G η,
    ← add_div, ← integral_add (hi F hF) (hi G hG)]
  simp only [add_mul]

/-- **`λ_k` is homogeneous**: `λ_k(c F) = c λ_k(F)`, for every `F`. -/
theorem funkHeckeCoefficient_const_mul (c : ℝ) (F : ℝ → ℝ) (k : ℕ) :
    funkHeckeCoefficient n k (fun t => c * F t) = c * funkHeckeCoefficient n k F := by
  simp only [funkHeckeCoefficient, mul_assoc, integral_const_mul, mul_div_assoc]

/-! ## The expansion of `F(⟨ω, η⟩)` in zonal harmonics -/

/-- **The Funk–Hecke expansion**: for a real polynomial `F` of degree `d` and `ω`, `η` on the
sphere, `F(⟨ω, η⟩) = ∑_{k ≤ d} λ_k(F) Z_k(ω, η)`.  `ω ↦ F(⟨ω, η⟩)` is the restriction of a
polynomial of degree at most `d`, hence a sum `∑_{j ≤ d} Y_j` with `Y_j ∈ H_j`
(`scalarSphereRestrict_mem_iSup_sphericalHarmonicSubmodule`); the reproducing property and the
orthogonality of the `H_j` recover `Y_k(ω) = ∫ Z_k(ω, ζ) F(⟨ζ, η⟩) dσ(ζ)`, which the Funk–Hecke
formula for `Y = Z_k(ω, ·)` evaluates to `λ_k(F) Z_k(ω, η)`.  No hypothesis on `n`. -/
theorem eval_inner_eq_sum_funkHeckeCoefficient_mul_zonalKernel (F : Polynomial ℝ)
    (ω η : unitSphere n) :
    F.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) =
      ∑ k ∈ Finset.range (F.natDegree + 1),
        funkHeckeCoefficient n k (fun t => F.eval t) * zonalKernel n k ω η := by
  set L : MvPolynomial (Fin n) ℝ :=
    ∑ i, MvPolynomial.C ((η : EuclideanSpace ℝ (Fin n)) i) * MvPolynomial.X i with hL
  have hP : ∀ ζ : unitSphere n, scalarSphereRestrict n (Polynomial.aeval L F) ζ =
      F.eval (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η) := by
    intro ζ
    rw [scalarSphereRestrict_apply, Polynomial.aeval_eq_sum_range, map_sum,
      Polynomial.eval_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.smul_eval, map_pow]
    congr 2
    simp [hL, real_inner_euclideanSpace_eq_sum, euclideanSpaceEquiv_apply_coord, mul_comm]
  have hdeg : (Polynomial.aeval L F).totalDegree ≤ F.natDegree := by
    have hL1 : L.totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    rw [Polynomial.aeval_eq_sum_range]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_pow _ _).trans ?_)
    have := Finset.mem_range.1 hi
    calc i * L.totalDegree ≤ i * 1 := Nat.mul_le_mul_left _ hL1
      _ ≤ F.natDegree := by omega
  have hmem : scalarSphereRestrict n (Polynomial.aeval L F) ∈
      ⨆ k ∈ Finset.range (F.natDegree + 1), sphericalHarmonicSubmodule n k :=
    (iSup₂_mono' fun k hk => ⟨k, Finset.mem_range.2 (by omega), le_rfl⟩ :
      (⨆ (k : ℕ) (_ : k ≤ (Polynomial.aeval L F).totalDegree), sphericalHarmonicSubmodule n k) ≤
        _) (scalarSphereRestrict_mem_iSup_sphericalHarmonicSubmodule _)
  obtain ⟨Y, hY⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hmem
  have hsum : ∀ ζ : unitSphere n, F.eval (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η) =
      ∑ j ∈ Finset.range (F.natDegree + 1), (Y j : unitSphere n → ℝ) ζ := fun ζ => by
    rw [← hP, ← hY, Finset.sum_apply]
  have hproj : ∀ k ∈ Finset.range (F.natDegree + 1),
      ∫ ζ, zonalKernel n k ω ζ * F.eval (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η)
        ∂sphereMeasure n = (Y k : unitSphere n → ℝ) ω := by
    intro k hk
    simp_rw [hsum, Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ => (integrable_sphereMeasure_of_continuous
      ((continuous_zonalKernel_right k ω).mul
        (continuous_of_mem_sphericalHarmonicSubmodule (Y j).2)) :
        Integrable (fun ζ => zonalKernel n k ω ζ * (Y j : unitSphere n → ℝ) ζ) (sphereMeasure n)),
      Finset.sum_eq_single k]
    · exact integral_zonalKernel_mul_of_mem (Y k).2 ω
    · intro j _ hjk
      exact integral_zonalKernel_mul_eq_zero_of_ne (Y j).2 hjk ω
    · intro h
      exact absurd hk h
  rw [hsum ω]
  refine Finset.sum_congr rfl fun k hk => ?_
  have h := integral_comp_inner_mul_sphericalHarmonic F.continuous
    (zonalKernel_mem_sphericalHarmonicSubmodule k ω) η
  beta_reduce at h
  rw [← hproj k hk, ← h]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ζ => mul_comm _ _)

/-! ## Gegenbauer and Chebyshev forms -/

/-- **The Funk–Hecke constant through Gegenbauer**, `n ≥ 3`, `μ = (n − 2)/2`:
`λ_k(F) = ∫ F(⟨ω, η⟩) C_k^μ(⟨ω, η⟩) dσ(ω) / C_k^μ(1)` for every `η`, the Funk–Hecke formula
for `Y = C_k^μ(⟨·, η⟩)`. -/
theorem funkHeckeCoefficient_eq_integral_gegenbauerPolynomial (hn : 3 ≤ n) {F : ℝ → ℝ}
    (k : ℕ) (η : unitSphere n) :
    funkHeckeCoefficient n k F =
      (∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) *
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n) /
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have ha : 0 < (2 * k + n - 2) / ((n - 2) * (sphereMeasure n).real Set.univ) :=
    div_pos (by linarith) (mul_pos (by linarith) (sphereMeasure_real_univ_pos (by omega)))
  rw [funkHeckeCoefficient_eq k F η]
  simp_rw [zonalKernel_eq_gegenbauerPolynomial hn k]
  rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 η.2, one_pow]
  simp_rw [mul_left_comm (F _)]
  rw [integral_const_mul, mul_div_mul_left _ _ ha.ne']

/-- **The Funk–Hecke formula in Gegenbauer form**, `n ≥ 3`: for `Y ∈ H_k`,
`∫ F(⟨ω, η⟩) Y(ω) dσ(ω) = (∫ F(⟨ζ, η⟩) C_k^μ(⟨ζ, η⟩) dσ(ζ) / C_k^μ(1)) Y(η)`. -/
theorem integral_comp_inner_mul_sphericalHarmonic_eq_gegenbauer (hn : 3 ≤ n) {F : ℝ → ℝ}
    (hF : Continuous F) {k : ℕ} {Y : unitSphere n → ℝ} (hY : Y ∈ sphericalHarmonicSubmodule n k)
    (η : unitSphere n) :
    ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) * Y ω ∂sphereMeasure n =
      (∫ ζ, F (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η) *
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
            (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n) /
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1 * Y η := by
  rw [integral_comp_inner_mul_sphericalHarmonic hF hY η,
    funkHeckeCoefficient_eq_integral_gegenbauerPolynomial hn k η]

/-- **The expansion in Gegenbauer polynomials**, `n ≥ 3`: for a real polynomial `F`,
`F(⟨ω, η⟩) = ∑_{k ≤ deg F} λ_k(F) (2k + n − 2)/((n − 2) σ(S^{n−1})) C_k^μ(⟨ω, η⟩)`. -/
theorem eval_inner_eq_sum_funkHeckeCoefficient_mul_gegenbauerPolynomial (hn : 3 ≤ n)
    (F : Polynomial ℝ) (ω η : unitSphere n) :
    F.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) =
      ∑ k ∈ Finset.range (F.natDegree + 1), funkHeckeCoefficient n k (fun t => F.eval t) *
        ((2 * k + n - 2) / ((n - 2) * (sphereMeasure n).real Set.univ) *
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) := by
  rw [eval_inner_eq_sum_funkHeckeCoefficient_mul_zonalKernel F ω η]
  exact Finset.sum_congr rfl fun k _ => by rw [zonalKernel_eq_gegenbauerPolynomial hn]

/-- **The Funk–Hecke constant on the circle**, `n = 2`:
`λ_k(F) = ∫ F(⟨ω, η⟩) T_k(⟨ω, η⟩) dσ(ω)` for every `η`, `T_k` the Chebyshev polynomial of the
first kind (`T_k(1) = 1`). -/
theorem funkHeckeCoefficient_two_eq_integral_chebyshev {F : ℝ → ℝ} (hF : Continuous F) (k : ℕ)
    (η : unitSphere 2) :
    funkHeckeCoefficient 2 k F =
      ∫ ω, F (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) *
        (Polynomial.Chebyshev.T ℝ k).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η)
          ∂sphereMeasure 2 := by
  have h := integral_comp_inner_mul_sphericalHarmonic hF
    (chebyshev_T_inner_mem_sphericalHarmonicSubmodule k η) η
  beta_reduce at h
  rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 η.2, one_pow,
    Polynomial.Chebyshev.T_eval_one, mul_one] at h
  exact h.symm

/-! ## The one-variable form, `n ≥ 3` -/

/-- `σ(S^{n−1}) = σ(S^{n−2}) ∫_{−1}^{1} (1 − t²)^{(n−3)/2} dt` for `n ≥ 2`. -/
theorem sphereMeasure_real_univ_eq_mul_integral (hn : 2 ≤ n) :
    (sphereMeasure n).real Set.univ = (sphereMeasure (n - 1)).real Set.univ *
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ ((((n : ℝ) - 2) / 2) - 1 / 2) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [integral_gegenbauerWeight (by linarith), sphereMeasure_real_univ_eq_two_mul,
    sphereMeasure_real_univ_eq_two_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega,
    show (((m + 2 : ℕ) : ℝ) - 2) / 2 + 1 / 2 = ((m + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
    show (((m + 2 : ℕ) : ℝ) - 2) / 2 + 1 = ((m + 2 : ℕ) : ℝ) / 2 by push_cast; ring]
  have hΓ : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hΓ' : 0 < Real.Gamma (((m + 2 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  field_simp
  ring

/-- **The pushforward of `σ` under `ω ↦ ⟨ω, η⟩`**, `n ≥ 3`, on polynomials: for every real
polynomial `G`, `∫ G(⟨ω, η⟩) dσ(ω) = σ(S^{n−2}) ∫_{−1}^{1} G(t) (1 − t²)^{(n−3)/2} dt`.  Both sides
are linear in `G`; on `C_k^μ`, `μ = (n − 2)/2`, which span `ℝ[X]`, they are `σ(S^{n−1})` for
`k = 0` and vanish for `k ≥ 1` (mean zero of the spherical harmonic `C_k^μ(⟨·, η⟩)`, orthogonality
of `C_k^μ` to `C_0^μ = 1`). -/
theorem integral_eval_inner_eq_gegenbauerIntegral (hn : 3 ≤ n) (G : Polynomial ℝ)
    (η : unitSphere n) :
    ∫ ω, G.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) ∂sphereMeasure n =
      (sphereMeasure (n - 1)).real Set.univ * gegenbauerIntegral (((n : ℝ) - 2) / 2) G := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hμ : -1 / 2 < ((n : ℝ) - 2) / 2 := by linarith
  have hint : ∀ p : Polynomial ℝ, Integrable (fun ω : unitSphere n =>
      p.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) (sphereMeasure n) := fun p =>
    integrable_sphereMeasure_of_continuous
      (p.continuous.comp (continuous_subtype_val.inner continuous_const))
  have hG : G ∈ Submodule.span ℝ (Set.range (gegenbauerPolynomial (((n : ℝ) - 2) / 2))) := by
    rw [span_gegenbauerPolynomial_eq_top fun k => (ascPochhammer_pos k _ (by linarith)).ne']
    exact Submodule.mem_top
  induction hG using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k, rfl⟩ := hp
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [gegenbauerPolynomial_zero, Polynomial.eval_one, integral_const, smul_eq_mul,
        mul_one, gegenbauerIntegral]
      exact sphereMeasure_real_univ_eq_mul_integral (n := n) (by omega)
    · rw [integral_eq_zero_of_mem_sphericalHarmonicSubmodule hk.ne'
        (gegenbauerPolynomial_inner_mem_sphericalHarmonicSubmodule hn k η)]
      have h := gegenbauerIntegral_gegenbauerPolynomial_mul hμ (k := k) (l := 0) hk.ne'
      rw [gegenbauerPolynomial_zero, mul_one] at h
      rw [h, mul_zero]
  | zero => simp [gegenbauerIntegral]
  | add p q _ _ hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (hint p) (hint q), hp, hq, gegenbauerIntegral_add hμ, mul_add]
  | smul c p _ hp =>
    simp only [Polynomial.eval_smul, smul_eq_mul]
    rw [integral_const_mul, hp, Polynomial.smul_eq_C_mul, gegenbauerIntegral_C_mul]
    ring

/-- **The Funk–Hecke constant as a one-variable integral**, `n ≥ 3`, `μ = (n − 2)/2`: for a real
polynomial `F`,
`λ_k(F) = σ(S^{n−2}) ∫_{−1}^{1} F(t) C_k^μ(t)/C_k^μ(1) (1 − t²)^{(n−3)/2} dt`. -/
theorem funkHeckeCoefficient_eq_intervalIntegral (hn : 3 ≤ n) (F : Polynomial ℝ) (k : ℕ) :
    funkHeckeCoefficient n k (fun t => F.eval t) =
      (sphereMeasure (n - 1)).real Set.univ *
        ∫ t in (-1 : ℝ)..1, F.eval t * ((gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t /
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1) *
            (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  obtain ⟨u, hu⟩ := unitSphere_nonempty (by omega : 0 < n)
  set η : unitSphere n := ⟨u, hu⟩
  rw [funkHeckeCoefficient_eq_integral_gegenbauerPolynomial hn k η]
  simp_rw [← Polynomial.eval_mul]
  rw [integral_eval_inner_eq_gegenbauerIntegral hn _ η, gegenbauerIntegral,
    show ((n : ℝ) - 2) / 2 - 1 / 2 = ((n : ℝ) - 3) / 2 by ring, mul_div_assoc,
    ← intervalIntegral.integral_div]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Polynomial.eval_mul]
  ring

/-! ## The one-variable form on the circle, `n = 2` -/

/-- A family `P_k` of real polynomials with `deg P_k ≤ k` and nonzero coefficient of `t^k` spans
`ℝ[X]`. -/
theorem span_range_eq_top_of_coeff_ne_zero {P : ℕ → Polynomial ℝ}
    (hdeg : ∀ k, (P k).natDegree ≤ k) (hlc : ∀ k, (P k).coeff k ≠ 0) :
    Submodule.span ℝ (Set.range P) = ⊤ := by
  set V := Submodule.span ℝ (Set.range P)
  have hmem : ∀ k, P k ∈ V := fun k => Submodule.subset_span ⟨k, rfl⟩
  have key : ∀ k (p : Polynomial ℝ), p.natDegree ≤ k → p ∈ V := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have h0 := hmem 0
      rw [Polynomial.eq_C_of_natDegree_le_zero (hdeg 0)] at h0
      rw [Polynomial.eq_C_of_natDegree_le_zero hp,
        show Polynomial.C (p.coeff 0) =
            (p.coeff 0 / (P 0).coeff 0) • Polynomial.C ((P 0).coeff 0) by
          rw [Polynomial.smul_C, smul_eq_mul, div_mul_cancel₀ _ (hlc 0)]]
      exact V.smul_mem _ h0
    | succ k ih =>
      intro p hp
      set c := p.coeff (k + 1) / (P (k + 1)).coeff (k + 1)
      have hq : (p - c • P (k + 1)).natDegree ≤ k := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases (Nat.succ_le_of_lt hN).eq_or_lt with h | h
        · subst h
          rw [div_mul_cancel₀ _ (hlc _), sub_self]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg _).trans_lt h),
            (Polynomial.natDegree_le_iff_coeff_eq_zero.mp hp) N h]
          ring
      have := V.add_mem (ih _ hq) (V.smul_mem c (hmem (k + 1)))
      rwa [sub_add_cancel] at this
  exact eq_top_iff.mpr fun p _ => key _ p le_rfl

/-- **`T_k` is orthogonal to `1` for the Chebyshev weight**: for `k ≥ 1`,
`∫_{−1}^{1} T_k(t) (1 − t²)^{−1/2} dt = 0`.  `k² T_k = −((1 − t²) T_k'' − t T_k')`, and the
Sturm–Liouville identity at `μ = 0` (`gegenbauerIntegral_sturmLiouville`). -/
theorem gegenbauerIntegral_zero_chebyshev_T {k : ℕ} (hk : k ≠ 0) :
    gegenbauerIntegral 0 (Polynomial.Chebyshev.T ℝ k) = 0 := by
  have hSL := gegenbauerIntegral_sturmLiouville (μ := 0) (by norm_num)
    (Polynomial.derivative (Polynomial.Chebyshev.T ℝ k))
  have hZ := zonalOperator_chebyshev_T k
  rw [zonalOperator_apply] at hZ
  have e : (1 - Polynomial.X ^ 2) * Polynomial.derivative
        (Polynomial.derivative (Polynomial.Chebyshev.T ℝ k)) -
      Polynomial.C (2 * 0 + 1) * Polynomial.X *
        Polynomial.derivative (Polynomial.Chebyshev.T ℝ k) =
      Polynomial.C (-((k : ℝ) * (k + (2 : ℕ) - 2))) * Polynomial.Chebyshev.T ℝ k := by
    rw [show (2 : ℝ) * 0 + 1 = ((2 : ℕ) : ℝ) - 1 by norm_num, Polynomial.C_neg]
    linear_combination hZ
  rw [e, gegenbauerIntegral_C_mul] at hSL
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine (mul_eq_zero.1 hSL).resolve_left ?_
  push_cast
  rw [show (k : ℝ) + 2 - 2 = k by ring]
  exact neg_ne_zero.2 (mul_ne_zero hk' hk')

/-- **The pushforward of `σ` under `ω ↦ ⟨ω, η⟩` on the circle**: for every real polynomial `G`,
`∫_{S¹} G(⟨ω, η⟩) dσ(ω) = 2 ∫_{−1}^{1} G(t) (1 − t²)^{−1/2} dt`, `2 = σ(S⁰)`.  As for `n ≥ 3`,
with the Chebyshev polynomials `T_k` in place of `C_k^μ`. -/
theorem integral_eval_inner_two_eq_gegenbauerIntegral (G : Polynomial ℝ) (η : unitSphere 2) :
    ∫ ω, G.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) ∂sphereMeasure 2 =
      (sphereMeasure 1).real Set.univ * gegenbauerIntegral 0 G := by
  have hint : ∀ p : Polynomial ℝ, Integrable (fun ω : unitSphere 2 =>
      p.eval (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η)) (sphereMeasure 2) := fun p =>
    integrable_sphereMeasure_of_continuous
      (p.continuous.comp (continuous_subtype_val.inner continuous_const))
  have hdegT : ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).natDegree = k := fun k => by
    rw [Polynomial.Chebyshev.natDegree_T]
    simp
  have hG : G ∈ Submodule.span ℝ (Set.range fun k : ℕ => Polynomial.Chebyshev.T ℝ k) := by
    rw [span_range_eq_top_of_coeff_ne_zero (fun k => (hdegT k).le) fun k => by
      have h := Polynomial.coeff_natDegree (p := Polynomial.Chebyshev.T ℝ k)
      rw [hdegT k, Polynomial.Chebyshev.leadingCoeff_T] at h
      rw [h]
      positivity]
    exact Submodule.mem_top
  induction hG using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨k, rfl⟩ := hp
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one, integral_const,
        smul_eq_mul, mul_one, gegenbauerIntegral]
      have h := sphereMeasure_real_univ_eq_mul_integral (n := 2) le_rfl
      norm_num at h ⊢
      exact h
    · rw [integral_eq_zero_of_mem_sphericalHarmonicSubmodule hk.ne'
        (chebyshev_T_inner_mem_sphericalHarmonicSubmodule k η),
        gegenbauerIntegral_zero_chebyshev_T hk.ne', mul_zero]
  | zero => simp [gegenbauerIntegral]
  | add p q _ _ hp hq =>
    simp only [Polynomial.eval_add]
    rw [integral_add (hint p) (hint q), hp, hq, gegenbauerIntegral_add (by norm_num), mul_add]
  | smul c p _ hp =>
    simp only [Polynomial.eval_smul, smul_eq_mul]
    rw [integral_const_mul, hp, Polynomial.smul_eq_C_mul, gegenbauerIntegral_C_mul]
    ring

/-- **The Funk–Hecke constant on the circle as a one-variable integral**: for a real polynomial
`F`, `λ_k(F) = 2 ∫_{−1}^{1} F(t) T_k(t) (1 − t²)^{−1/2} dt`. -/
theorem funkHeckeCoefficient_two_eq_intervalIntegral (F : Polynomial ℝ) (k : ℕ) :
    funkHeckeCoefficient 2 k (fun t => F.eval t) =
      2 * ∫ t in (-1 : ℝ)..1, F.eval t * (Polynomial.Chebyshev.T ℝ k).eval t *
        (1 - t ^ 2) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨u, hu⟩ := unitSphere_nonempty (by norm_num : 0 < 2)
  set η : unitSphere 2 := ⟨u, hu⟩
  rw [funkHeckeCoefficient_two_eq_integral_chebyshev F.continuous k η]
  simp_rw [← Polynomial.eval_mul]
  rw [integral_eval_inner_two_eq_gegenbauerIntegral _ η, sphereMeasure_real_univ_one,
    gegenbauerIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [Polynomial.eval_mul]
  norm_num
  ring

end CliffordAnalysis
