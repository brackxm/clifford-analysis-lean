/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.Zonal
public import ClassicalAnalysis.SphericalHarmonics.SolidGegenbauer
public import ClassicalAnalysis.Gegenbauer.ParameterRaising

/-!
# The zonal harmonics `Z_k^λ` of [ADW21, (1.13), (1.14)] and the reproducing kernel

[ADW21, §1.2, pp. 5–6] normalizes the inner product of spherical harmonics by the area,
`⟨P, Q⟩_S = (1/ω_{N−1}) ∫_{S^{N−1}} P Q dσ`, so its zonal harmonic is `σ(S^{N−1})` times the
reproducing kernel `zonalKernel N k` of `ClassicalAnalysis/SphericalHarmonics/Zonal.lean`:

* `sphereMeasure_mul_zonalKernel_eq` — **(1.13)** on the sphere, `N ≥ 3`, `λ = (N − 2)/2`:
  `σ(S^{N−1}) Z_k(ω, η) = (k + λ)/λ C_k^λ(⟨ω, η⟩)`;
* `solidZonal_eq_sphereMeasure_mul_zonalKernel` — **(1.13)** in `ℝᴺ ∖ {0}`:
  `Z_k^λ(x, y) = (|x||y|)ᵏ σ(S^{N−1}) Z_k(x/|x|, y/|y|)`;
* `sphereMeasure_mul_zonalKernel_two_eq` — **(1.14)** on the circle, `k ≥ 1`:
  `σ(S¹) Z_k(ω, η) = 2T_k(⟨ω, η⟩)`;
* `tendsto_solidZonal_nhdsNE_zero` — the limit **(1.14)**: `Z_k^λ(x, y) → 2T_k(w)(|x||y|)ᵏ` as
  `λ → 0`, `k ≥ 1`, for all `x`, `y` of any real inner product space.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Polynomial

namespace ClassicalAnalysis

/-- **(1.13) on the sphere** [ADW21, (1.13), p. 6]: for `N ≥ 3` and `λ = (N − 2)/2`, the zonal
harmonic of the normalized inner product is `σ(S^{N−1}) Z_k(ω, η) = (k + λ)/λ C_k^λ(⟨ω, η⟩)`. -/
theorem sphereMeasure_mul_zonalKernel_eq {n : ℕ} (hn : 3 ≤ n) (k : ℕ) (ω η : unitSphere n) :
    (sphereMeasure n).real Set.univ * zonalKernel n k ω η =
      ((k : ℝ) + ((n : ℝ) - 2) / 2) / (((n : ℝ) - 2) / 2) *
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval
          (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) := by
  rw [zonalKernel_eq_gegenbauerPolynomial hn]
  have hσ := (sphereMeasure_real_univ_pos (by omega : 0 < n)).ne'
  have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have : (n : ℝ) - 2 ≠ 0 := by intro h; linarith
  field_simp
  ring

/-- **(1.13) in `ℝᴺ ∖ {0}`** [ADW21, (1.13), p. 6]: for `N ≥ 3`, `λ = (N − 2)/2` and `x, y ≠ 0`,
`Z_k^λ(x, y) = (|x||y|)ᵏ σ(S^{N−1}) Z_k(x/|x|, y/|y|)`. -/
theorem solidZonal_eq_sphereMeasure_mul_zonalKernel {n : ℕ} (hn : 3 ≤ n) (k : ℕ)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0) (ω η : unitSphere n)
    (hω : (ω : EuclideanSpace ℝ (Fin n)) = ‖x‖⁻¹ • x)
    (hη : (η : EuclideanSpace ℝ (Fin n)) = ‖y‖⁻¹ • y) :
    solidZonal (((n : ℝ) - 2) / 2) k x y =
      (‖x‖ * ‖y‖) ^ k * ((sphereMeasure n).real Set.univ * zonalKernel n k ω η) := by
  rw [sphereMeasure_mul_zonalKernel_eq hn, solidZonal, solidGegenbauer, hω, hη]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [show ‖y‖⁻¹ * (‖x‖⁻¹ * inner ℝ x y) = inner ℝ x y / (‖x‖ * ‖y‖) by
    field_simp]
  ring

/-- **(1.14) on the circle** [ADW21, (1.14), p. 6]: for `k ≥ 1`,
`σ(S¹) Z_k(ω, η) = 2T_k(⟨ω, η⟩)`. -/
theorem sphereMeasure_mul_zonalKernel_two_eq {k : ℕ} (hk : 1 ≤ k) (ω η : unitSphere 2) :
    (sphereMeasure 2).real Set.univ * zonalKernel 2 k ω η =
      2 * (Chebyshev.T ℝ k).eval (inner ℝ (ω : EuclideanSpace ℝ (Fin 2)) η) := by
  rw [zonalKernel_two_eq_chebyshev hk, sphereMeasure_real_univ_two]
  have := Real.pi_pos.ne'
  field_simp

/-- **The limit (1.14)** [ADW21, (1.14), p. 6]: for `k ≥ 1`,
`Z_k^λ(x, y) = (k + λ)/λ C_k^λ(w)(|x||y|)ᵏ → 2T_k(w)(|x||y|)ᵏ` as `λ → 0`, `λ ≠ 0`. -/
theorem tendsto_solidZonal_nhdsNE_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℕ} (hk : 1 ≤ k) (x y : E) :
    Tendsto (fun μ : ℝ => solidZonal μ k x y) (𝓝[≠] 0) (𝓝 (2 * solidChebyshev k x y)) := by
  have h := (tendsto_add_div_mul_gegenbauerPolynomial_eval hk
    (inner ℝ x y / (‖x‖ * ‖y‖))).mul_const ((‖x‖ * ‖y‖) ^ k)
  simp only [solidZonal, solidGegenbauer, solidChebyshev, ← mul_assoc]
  exact h

end ClassicalAnalysis
