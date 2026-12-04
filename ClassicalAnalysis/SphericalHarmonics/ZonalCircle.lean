/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.SphericalHarmonics.Zonal

/-!
# Zonal harmonics of the circle

`ClassicalAnalysis/SphericalHarmonics/Zonal.lean` proves the characterization of the zonal harmonic of [BDS82, 11.1.2,
p. 66] for `n ≥ 3`, through the Gegenbauer polynomial `C_k^{(n−2)/2}`, which vanishes at `n = 2`
for `k ≥ 1`.  On the circle `S¹` the Chebyshev polynomial `T_k` of the first kind takes its
place: it solves the zonal equation `(1 − t²) y'' − t y' + k² y = 0` (mathlib's
`one_sub_X_sq_mul_derivative_derivative_T_eq_poly_in_T`), its polynomial solutions of degree at
most `k` are the multiples of `T_k`, and `T_k(1) = 1` (`eq_C_mul_chebyshev_T`, in
`ClassicalAnalysis/SphericalHarmonics/Zonal.lean`).
The rest of the argument is that of `eq_gegenbauerPolynomial_of_invariant`: rotate the pole to
`e₀`, and the invariant harmonic becomes a profile in `ω₀` (`exists_profile_of_invariant`).

## Main results

* `chebyshev_T_inner_mem_sphericalHarmonicSubmodule` — `ω ↦ T_k(⟨ω, ξ⟩)` is a spherical
  harmonic of degree `k` on `S¹`.
* `eq_chebyshev_T_of_invariant` — **uniqueness**: a spherical harmonic `Y` of degree `k` on `S¹`
  invariant under the orthogonal maps fixing `ξ` is `Y(ω) = Y(ξ) T_k(⟨ω, ξ⟩)`.

No hypothesis on `k`: at `k = 0`, `T₀ = 1` and `H₀` is the constants.

## Sources

[BDS82, 11.1.2, p. 66] at `m = 1` (`n = 2`): the unique surface harmonic of order `k` equal to
`1` at `ω*` and invariant under the orthogonal maps fixing `ω*` is `T_k(⟨ω, ω*⟩)`; the source
writes it `L_{k,2}`, defined by its Rodrigues formula (`chebyshev_T_eq_rodrigues`,
`ClassicalAnalysis/Gegenbauer/Rodrigues.lean`).  Checked on the page image.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace ClassicalAnalysis

/-- **The zonal harmonic of the circle exists**, the `n = 2` analogue of
`gegenbauerPolynomial_inner_mem_sphericalHarmonicSubmodule`: for every `k` and every pole `ξ`,
`ω ↦ T_k(⟨ω, ξ⟩)` is a spherical harmonic of degree `k`; for `k ≥ 1` it is `π` times the zonal
harmonic (`zonalKernel_two_eq_chebyshev`), and `T₀ = 1`. -/
theorem chebyshev_T_inner_mem_sphericalHarmonicSubmodule (k : ℕ) (ξ : unitSphere 2) :
    (fun ω : unitSphere 2 => (Polynomial.Chebyshev.T ℝ k).eval
      (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) ξ)) ∈ sphericalHarmonicSubmodule 2 k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨1, (mem_scalarHarmonicSubmodule _).2 ⟨MvPolynomial.isHomogeneous_one _ _,
      by rw [ScalarHarmonic, scalarLaplacian_apply]; simp⟩, funext fun ω => ?_⟩
    simp [scalarSphereRestrict_apply]
  obtain ⟨p, hp, hpZ⟩ := exists_sphericalHarmonicEval_eq k (zonalHarmonic 2 k ξ)
  have h : (fun ω : unitSphere 2 => (Polynomial.Chebyshev.T ℝ k).eval
      (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) ξ)) = Real.pi • scalarSphereRestrict 2 p := by
    funext ω
    rw [Pi.smul_apply, ← hpZ, ← zonalKernel, zonalKernel_comm, zonalKernel_two_eq_chebyshev hk,
      smul_eq_mul, mul_div_cancel₀ _ Real.pi_ne_zero]
  rw [h]
  exact Submodule.smul_mem _ _ ⟨p, hp, rfl⟩

/-- **The zonal harmonic of the circle is unique**, the `n = 2` analogue of
`eq_gegenbauerPolynomial_of_invariant`: for every `k`, a spherical harmonic `Y` of degree `k` on
`S¹` with `Y(A ω) = Y(ω)` for every `A ∈ O(2)` fixing the pole `ξ` is
`Y(ω) = Y(ξ) T_k(⟨ω, ξ⟩)`. -/
theorem eq_chebyshev_T_of_invariant {k : ℕ} {Y : unitSphere 2 → ℝ}
    (hY : Y ∈ sphericalHarmonicSubmodule 2 k) (ξ : unitSphere 2)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin 2) ℝ, orthogonalSphereHomeomorph A ξ = ξ →
      ∀ ω, Y (orthogonalSphereHomeomorph A ω) = Y ω)
    (ω : unitSphere 2) :
    Y ω = Y ξ * (Polynomial.Chebyshev.T ℝ k).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) ξ) := by
  obtain ⟨p, hp, rfl⟩ := hY
  obtain ⟨R, hR, -⟩ := exists_orthogonal_apply_eq (zonalPole le_rfl) ξ
  -- `q = p ∘ R`, a harmonic whose restriction depends only on `ω₀`
  set q := scalarLinearSubst (orthogonalMatrix R) p
  have hq : q ∈ scalarHarmonicSubmodule 2 k := scalarLinearSubst_mem_scalarHarmonicSubmodule R.2 hp
  have hqR : ∀ ζ, scalarSphereRestrict 2 q ζ =
      scalarSphereRestrict 2 p (orthogonalSphereHomeomorph R ζ) := fun ζ => by
    rw [scalarSphereRestrict_scalarLinearSubst]
  have hinner : ∀ ζ : unitSphere 2, inner ℝ (orthogonalSphereHomeomorph R ζ :
      EuclideanSpace ℝ (Fin 2)) ξ = (ζ : EuclideanSpace ℝ (Fin 2)) ⟨0, by omega⟩ := fun ζ => by
    rw [← hR, inner_orthogonalSphereHomeomorph, inner_zonalPole]
  obtain ⟨F, hdeg, hL, hF⟩ := exists_profile_of_invariant le_rfl hq fun ζ ζ' h => by
    rw [hqR, hqR]
    obtain ⟨A, hA, hAξ⟩ := exists_orthogonal_apply_eq_apply_eq (ω := orthogonalSphereHomeomorph R ζ)
      (η := ξ) (ω' := orthogonalSphereHomeomorph R ζ') (η' := ξ) (by rw [hinner, hinner, h])
    rw [← hA, hinv A hAξ]
  have hF' := eq_C_mul_chebyshev_T hdeg hL
  -- evaluate at `ζ = R⁻¹ ω`
  have key : ∀ ω' : unitSphere 2, scalarSphereRestrict 2 p ω' =
      F.eval 1 * (Polynomial.Chebyshev.T ℝ k).eval
        (inner ℝ (ω' : EuclideanSpace ℝ (Fin 2)) ξ) := fun ω' => by
    have hω' : orthogonalSphereHomeomorph R (orthogonalSphereHomeomorph R⁻¹ ω') = ω' := by
      rw [← orthogonalSphereHomeomorph_mul, mul_inv_cancel, orthogonalSphereHomeomorph_one]
    have h := hF (orthogonalSphereHomeomorph R⁻¹ ω')
    rw [hqR, hω', ← hinner, hω', hF', Polynomial.eval_mul, Polynomial.eval_C] at h
    exact h
  have hξ := key ξ
  rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 ξ.2, one_pow,
    Polynomial.Chebyshev.T_eval_one, mul_one] at hξ
  rw [key ω, hξ]

end ClassicalAnalysis
