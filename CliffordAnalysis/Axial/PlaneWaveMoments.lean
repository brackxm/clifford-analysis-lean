/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AppellPlaneWave
public import CliffordAnalysis.Spherical.FunkHecke

/-!
# The plane-wave moments `∫ ⟨x, ω⟩ʲ P_k(ω) dS_ω`

[DG26, Theorem 4.2, p. 13] quotes the Funk–Hecke theorem in the form

`∫_{S^{m−1}} ⟨x, ω⟩ʲ P_k(ω) dS_ω =
  j!/(j − k)! · 2π^{(m−1)/2}/2ᵏ · Γ((j − k + 1)/2)/Γ((m + j + k)/2) · |x|^{j−k} P_k(x)`

(`funkHeckePowerConstant n j k` for the constant, `√π^{n−1} = π^{(n−1)/2}`), and applies it with
`k = 0`, `P₀ = 1`, and `k = 1`, `P₁(ω) = ω`, to get [DG26, (4.1), (4.2), p. 13]. The source's `m`
is the library's `n ≥ 1`, `⟨x, ω⟩ = x ⬝ᵥ spherePoint ω`, `dS = sphereMeasure n`, and Clifford-valued
integrals are taken in coordinates `𝔈`.

* **`k = 0`**: `∫ ⟨x, ω⟩^{2j} dS = C(n, 2j, 0) |x|^{2j}` (`integral_dotProduct_pow_two_mul`) and
  `∫ ⟨x, ω⟩^{2j+1} dS = 0` (`integral_dotProduct_pow_two_mul_add_one`).
* **`k = 1`**: `∫ ⟨x, ω⟩^{2j+1} ωᵢ dS = C(n, 2j + 1, 1) |x|^{2j} xᵢ`
  (`integral_dotProduct_pow_mul_spherePoint`), and with the vector `ω`,
  `∫ ⟨x, ω⟩^{2j+1} ω dS = C(n, 2j + 1, 1) |x|^{2j} x` (`integral_dotProduct_pow_smul_ι`).
* **(4.1)** `x^{2j} = (−1)ʲ|x|^{2j} = (−1)ʲ Γ(n/2 + j)/(2π^{(n−1)/2} Γ(j + 1/2)) ∫ ⟨x, ω⟩^{2j} dS`
  (`ι_pow_two_mul_eq_integral`);
  **(4.2)** `x^{2j+1} = (−1)ʲ x|x|^{2j}
  = (−1)ʲ Γ(n/2 + j + 1)/((2j + 1) π^{(n−1)/2} Γ(j + 1/2)) ∫ ⟨x, ω⟩^{2j+1} ω dS`
  (`ι_pow_two_mul_add_one_eq_integral`).
* **every harmonic `P_k`**, `n ≥ 2`: for `p ∈ H_k` (`scalarHarmonicSubmodule n k`),
  `∫ ⟨x, ω⟩^{k+m} p(ω) dS = C(n, k + m, k) |x|ᵐ p(x)` for even `m` and `0` for odd `m`
  (`integral_dotProduct_pow_mul_harmonic`; in the source's form
  `integral_dotProduct_pow_mul_harmonic_of_even`, `integral_dotProduct_pow_mul_harmonic_of_odd`).

The moments `M_b = ∫ ⟨η, ω⟩ᵇ dS`, `η` a unit vector, and their reduction to `|x|` are
`Axial/AppellPlaneWave.lean`; here `M_{2j} = 2π^{(n−1)/2} Γ(j + 1/2)/Γ(n/2 + j)`
(`integral_inner_pow_two_mul_eq`), from `M₀ = σ(S^{n−1})` and the recursion
`(2j + n) M_{2j+2} = (2j + 1) M_{2j}`; the odd scalar moments vanish by Pizzetti's formula
(`integral_scalarSphereRestrict_of_isHomogeneous`).

For general `k` the Funk–Hecke constants `λ_k(tʲ)` (`funkHeckeCoefficient`) are not computed through
Gegenbauer integrals. Multiplying `p ∈ H_{k+1}` by `⟨η, ω⟩` and splitting
`⟨η, x⟩ p = A + |x|² B`, `B = (n + 2k)⁻¹ ∑ ηᵢ ∂ᵢp ∈ H_k`, `A ∈ H_{k+2}`, gives on the sphere the
three-term relation `λ_{k+1}(t^{j+1}) = (1 − c) λ_{k+2}(tʲ) + c λ_k(tʲ)`, `c = (k + 1)/(n + 2k)`,
read at a point `η` where `p(η) ≠ 0`. Starting from `λ₀(tᵐ) = M_m` and `λ₁(tʲ) = λ₀(t^{j+1})`, this
determines every `λ_k(t^{k+m})`, and the closed form satisfies it. Witnesses of non-vanishing in
lower degrees are the directional derivatives `∑ ηᵢ ∂ᵢp`, of value `(k + 1) p(η)` (Euler). Dividing
by `1 − c = (n + k − 1)/(n + 2k)` needs `n ≥ 2`. For `n = 1`, where `H_k = 0` for `k ≥ 2`, the cases
`k = 0, 1` above hold.

## Departures from the source

* **Theorem 4.2 is false as printed.** It assumes only that `P_k` is homogeneous of degree `k`;
  the Funk–Hecke theorem needs `P_k` harmonic, and the formula holds only for `k ≤ j` with
  `j − k` even (for `k ≤ j` with `j − k` odd the integral is `0`, for `j < k` too). Two
  counterexamples: `j = 1`, `k = 0`, `P₀ = 1`, where the left side is `∫ ⟨x, ω⟩ dS = 0` and the
  right side `C(n, 1, 0) |x| ≠ 0` (`integral_dotProduct_pow_one_ne_printed`); and `j = k = 2`,
  `P₂(x) = |x|²`, homogeneous but not harmonic, where the left side is `C(n, 2, 0)|x|²` and the
  right side `C(n, 2, 2)|x|² = C(n, 2, 0)|x|²/(n/2 + 1)`
  (`integral_dotProduct_sq_mul_normSq_ne_printed`). The source uses only `k = 0` and `k = 1` with
  `j − k` even. The corrected statement is proved for every harmonic `P_k` (scalar), `k ≤ j`,
  `n ≥ 2`, and for `k = 0, 1`, `n ≥ 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **The constant of [DG26, Theorem 4.2, p. 13]**:
`j!/(j − k)! · 2π^{(n−1)/2}/2ᵏ · Γ((j − k + 1)/2)/Γ((n + j + k)/2)`, with `√π^{n−1}` for
`π^{(n−1)/2}`. -/
def funkHeckePowerConstant (n j k : ℕ) : ℝ :=
  (j.factorial / (j - k).factorial : ℝ) * (2 * √π ^ (n - 1) / 2 ^ k) *
    (Gamma (((j : ℝ) - k + 1) / 2) / Gamma (((n : ℝ) + j + k) / 2))

theorem funkHeckePowerConstant_two_mul_zero (j : ℕ) :
    funkHeckePowerConstant n (2 * j) 0 =
      2 * √π ^ (n - 1) * Gamma (j + 1 / 2) / Gamma (n / 2 + j) := by
  have hf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  rw [funkHeckePowerConstant, Nat.sub_zero, div_self hf]
  push_cast
  rw [show (2 * (j : ℝ) - 0 + 1) / 2 = j + 1 / 2 by ring,
    show ((n : ℝ) + 2 * j + 0) / 2 = n / 2 + j by ring]
  ring

theorem funkHeckePowerConstant_two_mul_add_one_one (j : ℕ) :
    funkHeckePowerConstant n (2 * j + 1) 1 =
      (2 * j + 1) * √π ^ (n - 1) * Gamma (j + 1 / 2) / Gamma (n / 2 + j + 1) := by
  rw [funkHeckePowerConstant, show 2 * j + 1 - 1 = 2 * j by omega, Nat.factorial_succ]
  have hf : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  rw [show (2 * (j : ℝ) + 1 - 1 + 1) / 2 = j + 1 / 2 by ring,
    show ((n : ℝ) + (2 * j + 1) + 1) / 2 = n / 2 + j + 1 by ring]
  field_simp

/-- A point of the sphere makes `n ≥ 1`. -/
private theorem ne_zero_of_unitSphere (η : unitSphere n) : n ≠ 0 := by
  rintro rfl
  have h := η.2
  rw [mem_sphere_zero_iff_norm, Subsingleton.elim (η : EuclideanSpace ℝ (Fin 0)) 0,
    norm_zero] at h
  exact zero_ne_one h

/-- A unit vector for `n ≥ 1`. -/
private def someUnit (hn : n ≠ 0) : unitSphere n :=
  ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ (1 : ℝ), by simp⟩

/-- **The even moments of the sphere**: `∫ ⟨η, ω⟩^{2j} dS = 2π^{(n−1)/2} Γ(j + 1/2)/Γ(n/2 + j)`
for a unit vector `η`. -/
theorem integral_inner_pow_two_mul_eq (η : unitSphere n) (j : ℕ) :
    ∫ ω, inner ℝ (η : EuclideanSpace ℝ (Fin n)) ω ^ (2 * j) ∂sphereMeasure n =
      2 * √π ^ (n - 1) * Gamma (j + 1 / 2) / Gamma (n / 2 + j) := by
  have hn := ne_zero_of_unitSphere η
  induction j with
  | zero =>
    simp only [mul_zero, pow_zero, integral_const, smul_eq_mul, mul_one, CharP.cast_eq_zero,
      zero_add, add_zero, Gamma_one_half_eq]
    rw [sphereMeasure_real_univ_eq_two_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    ring
  | succ j ih =>
    have h := integral_inner_pow_add_two η j
    rw [ih] at h
    have hpos : (2 * j : ℝ) + n ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      positivity
    have hG1 : Gamma (((j + 1 : ℕ) : ℝ) + 1 / 2) = (j + 1 / 2) * Gamma (j + 1 / 2) := by
      rw [show (((j + 1 : ℕ) : ℝ) + 1 / 2) = (j + 1 / 2) + 1 by push_cast; ring,
        Gamma_add_one (by positivity)]
    have hG2 : Gamma ((n : ℝ) / 2 + ((j + 1 : ℕ) : ℝ)) = (n / 2 + j) * Gamma (n / 2 + j) := by
      rw [show ((n : ℝ) / 2 + ((j + 1 : ℕ) : ℝ)) = (n / 2 + j) + 1 by push_cast; ring,
        Gamma_add_one (by positivity)]
    have hΓ : 0 < Gamma ((n : ℝ) / 2 + j) := Gamma_pos_of_pos (by positivity)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, hG1, hG2]
    have h2 : (n / 2 + (j : ℝ)) ≠ 0 := by positivity
    field_simp
    field_simp at h
    linear_combination h

private theorem dotProduct_self_eq (x : EuclideanPoint n) : x ⬝ᵥ x = euclideanNormSq x := by
  simp [dotProduct, euclideanNormSq, sq]

/-- **[DG26, Theorem 4.2, p. 13], `k = 0`, `j` even**: `∫ ⟨x, ω⟩^{2j} dS = C(n, 2j, 0) |x|^{2j}`,
`n ≥ 1`. -/
theorem integral_dotProduct_pow_two_mul (hn : n ≠ 0) (x : EuclideanPoint n) (j : ℕ) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j) ∂sphereMeasure n =
      funkHeckePowerConstant n (2 * j) 0 * euclideanNorm x ^ (2 * j) := by
  rw [integral_dotProduct_pow_even (someUnit hn) x j, integral_inner_pow_two_mul_eq,
    funkHeckePowerConstant_two_mul_zero, dotProduct_self_eq, pow_mul, sq_euclideanNorm]
  ring

/-- **[DG26, Theorem 4.2, p. 13], `k = 0`, `j` odd**: `∫ ⟨x, ω⟩^{2j+1} dS = 0` (the source's
right side does not vanish, `integral_dotProduct_pow_one_ne_printed`). By Pizzetti's formula:
`Δʲ⟨x, ·⟩^{2j+1}` is homogeneous of degree `1`. -/
theorem integral_dotProduct_pow_two_mul_add_one (x : EuclideanPoint n) (j : ℕ) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j + 1) ∂sphereMeasure n = 0 := by
  have hp := isHomogeneous_sum_smul_X_pow x (2 * j + 1)
  have h := integral_scalarSphereRestrict_of_isHomogeneous hp
  rw [eval_zero_eq_zero_of_isHomogeneous (hp.scalarLaplacian_iterate _) (by omega), zero_div,
    mul_zero] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp [scalarSphereRestrict_apply, dotProduct, spherePoint]

/-- **[DG26, Theorem 4.2, p. 13], `k = 1`, `P₁(ω) = ωᵢ`**:
`∫ ⟨x, ω⟩^{2j+1} ωᵢ dS = C(n, 2j + 1, 1) |x|^{2j} xᵢ`, `n ≥ 1`. -/
theorem integral_dotProduct_pow_mul_spherePoint (hn : n ≠ 0) (x : EuclideanPoint n) (j : ℕ)
    (i : Fin n) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j + 1) * spherePoint ω i ∂sphereMeasure n =
      funkHeckePowerConstant n (2 * j + 1) 1 * euclideanNorm x ^ (2 * j) * x i := by
  have h := integral_dotProduct_pow_odd_mul (someUnit hn) x (Pi.single i 1) j
  simp only [dotProduct_single, single_dotProduct, mul_one, one_mul] at h
  rw [h, show 2 * j + 2 = 2 * (j + 1) by ring, integral_inner_pow_two_mul_eq,
    funkHeckePowerConstant_two_mul_add_one_one, dotProduct_self_eq, pow_mul, sq_euclideanNorm]
  have hG1 : Gamma (((j + 1 : ℕ) : ℝ) + 1 / 2) = (j + 1 / 2) * Gamma (j + 1 / 2) := by
    rw [show (((j + 1 : ℕ) : ℝ) + 1 / 2) = (j + 1 / 2) + 1 by push_cast; ring,
      Gamma_add_one (by positivity)]
  have hΓ : 0 < Gamma ((n : ℝ) / 2 + j + 1) := Gamma_pos_of_pos (by positivity)
  rw [hG1, show ((n : ℝ) / 2 + ((j + 1 : ℕ) : ℝ)) = n / 2 + j + 1 by push_cast; ring]
  field_simp

/-- **[DG26, Theorem 4.2, p. 13], `k = 1`, `P₁(ω) = ω` the vector**:
`∫ ⟨x, ω⟩^{2j+1} ω dS = C(n, 2j + 1, 1) |x|^{2j} x`, `n ≥ 1`, in coordinates. -/
theorem integral_dotProduct_pow_smul_ι (hn : n ≠ 0) (x : EuclideanPoint n) (j : ℕ) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j + 1) • 𝔈 (ιₙ (spherePoint ω)) ∂sphereMeasure n =
      (funkHeckePowerConstant n (2 * j + 1) 1 * euclideanNorm x ^ (2 * j)) • 𝔈 (ιₙ x) := by
  obtain ⟨c, hc⟩ : ∃ c : Fin n → EuclideanCliffordCoordinates n, c = fun i =>
      𝔈 (ιₙ (standardBasisVector i)) := ⟨_, rfl⟩
  have hι : ∀ v : Fin n → ℝ, 𝔈 (ιₙ v) = ∑ i, v i • c i := fun v => by
    rw [ι_eq_sum_smul_generator v, map_sum, hc]
    simp only [map_smul]
  simp only [hι, Finset.smul_sum, smul_smul]
  rw [integral_finsetSum _ fun i _ => (Continuous.integrable_of_hasCompactSupport (by
    have := continuous_dotProduct_spherePoint (n := n) x
    have h2 : Continuous fun ω : unitSphere n => spherePoint ω i :=
      (continuous_apply i).comp continuous_spherePoint
    fun_prop) (HasCompactSupport.of_compactSpace _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_const, integral_dotProduct_pow_mul_spherePoint hn]

/-- **[DG26, (4.1), p. 13]**, `n ≥ 1`: `x^{2j} = (−1)ʲ|x|^{2j}` and
`x^{2j} = (−1)ʲ Γ(n/2 + j)/(2π^{(n−1)/2} Γ(j + 1/2)) ∫ ⟨x, ω⟩^{2j} dS_ω`. -/
theorem ι_pow_two_mul_eq_integral (hn : n ≠ 0) (x : EuclideanPoint n) (j : ℕ) :
    ιₙ x ^ (2 * j) = ((-1) ^ j * euclideanNorm x ^ (2 * j)) • (1 : EuclideanCliffordAlgebra n) ∧
      ιₙ x ^ (2 * j) = ((-1) ^ j * Gamma (n / 2 + j) / (2 * √π ^ (n - 1) * Gamma (j + 1 / 2)) *
        ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j) ∂sphereMeasure n) •
        (1 : EuclideanCliffordAlgebra n) := by
  have h1 : ιₙ x ^ (2 * j) = ((-1) ^ j * euclideanNorm x ^ (2 * j)) •
      (1 : EuclideanCliffordAlgebra n) := by
    rw [ι_pow_even, neg_pow, pow_mul, sq_euclideanNorm]
  refine ⟨h1, ?_⟩
  rw [h1, integral_dotProduct_pow_two_mul hn, funkHeckePowerConstant_two_mul_zero]
  have hΓ : 0 < Gamma ((n : ℝ) / 2 + j) := Gamma_pos_of_pos (by positivity)
  have hΓ' : 0 < Gamma ((j : ℝ) + 1 / 2) := Gamma_pos_of_pos (by positivity)
  have hπ : 0 < √π ^ (n - 1) := pow_pos (Real.sqrt_pos.2 pi_pos) _
  congr 1
  field_simp

/-- **[DG26, (4.2), p. 13]**, `n ≥ 1`: `x^{2j+1} = (−1)ʲ x|x|^{2j}` and
`x^{2j+1} = (−1)ʲ Γ(n/2 + j + 1)/((2j + 1) π^{(n−1)/2} Γ(j + 1/2)) ∫ ⟨x, ω⟩^{2j+1} ω dS_ω`, the
integral in coordinates. -/
theorem ι_pow_two_mul_add_one_eq_integral (hn : n ≠ 0) (x : EuclideanPoint n) (j : ℕ) :
    ιₙ x ^ (2 * j + 1) = ((-1) ^ j * euclideanNorm x ^ (2 * j)) • ιₙ x ∧
      𝔈 (ιₙ x ^ (2 * j + 1)) = ((-1) ^ j * Gamma (n / 2 + j + 1) /
        ((2 * j + 1) * √π ^ (n - 1) * Gamma (j + 1 / 2))) •
          ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (2 * j + 1) • 𝔈 (ιₙ (spherePoint ω)) ∂sphereMeasure n := by
  have h1 : ιₙ x ^ (2 * j + 1) = ((-1) ^ j * euclideanNorm x ^ (2 * j)) • ιₙ x := by
    rw [ι_pow_odd, neg_pow, pow_mul, sq_euclideanNorm]
  refine ⟨h1, ?_⟩
  rw [h1, integral_dotProduct_pow_smul_ι hn, funkHeckePowerConstant_two_mul_add_one_one, smul_smul,
    map_smul]
  have hΓ : 0 < Gamma ((n : ℝ) / 2 + j + 1) := Gamma_pos_of_pos (by positivity)
  have hΓ' : 0 < Gamma ((j : ℝ) + 1 / 2) := Gamma_pos_of_pos (by positivity)
  have hπ : 0 < √π ^ (n - 1) := pow_pos (Real.sqrt_pos.2 pi_pos) _
  congr 1
  field_simp

/-- `C(n, j, k) > 0` for `k ≤ j`, `n ≥ 1`. -/
private theorem funkHeckePowerConstant_pos (hn : n ≠ 0) {j k : ℕ} (hkj : k ≤ j) :
    0 < funkHeckePowerConstant n j k := by
  have hπ : 0 < √π ^ (n - 1) := pow_pos (Real.sqrt_pos.2 pi_pos) _
  have h1 : (0 : ℝ) < ((j : ℝ) - k + 1) / 2 := by
    have : (k : ℝ) ≤ j := by exact_mod_cast hkj
    linarith
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have h2 : (0 : ℝ) < ((n : ℝ) + j + k) / 2 := by positivity
  unfold funkHeckePowerConstant
  have := Gamma_pos_of_pos h1
  have := Gamma_pos_of_pos h2
  positivity

/-- **[DG26, Theorem 4.2, p. 13] fails for `j − k` odd**: at `j = 1`, `k = 0`, `P₀ = 1`, the left
side `∫ ⟨x, ω⟩ dS` is `0` and the printed right side `C(n, 1, 0) |x|` is not, `x ≠ 0`, `n ≥ 1`. -/
theorem integral_dotProduct_pow_one_ne_printed (hn : n ≠ 0) {x : EuclideanPoint n} (hx : x ≠ 0) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ 1 * 1 ∂sphereMeasure n ≠
      funkHeckePowerConstant n 1 0 * euclideanNorm x ^ (1 - 0) * 1 := by
  have h := integral_dotProduct_pow_two_mul_add_one x 0
  simp only [mul_zero, zero_add] at h
  simp only [mul_one, h]
  exact (mul_pos (funkHeckePowerConstant_pos hn (Nat.zero_le _))
    (pow_pos (euclideanNorm_pos_of_ne_zero hx) _)).ne

/-- **[DG26, Theorem 4.2, p. 13] fails for `P_k` not harmonic**: at `j = k = 2`,
`P₂(x) = |x|²`, the left side `∫ ⟨x, ω⟩² |ω|² dS` is `C(n, 2, 0)|x|²` and the printed right side
`C(n, 2, 2) |x|⁰ |x|² = C(n, 2, 0)|x|²/(n/2 + 1)`, `x ≠ 0`, `n ≥ 1`. -/
theorem integral_dotProduct_sq_mul_normSq_ne_printed (hn : n ≠ 0) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ 2 * (spherePoint ω ⬝ᵥ spherePoint ω) ∂sphereMeasure n ≠
      funkHeckePowerConstant n 2 2 * euclideanNorm x ^ (2 - 2) * (x ⬝ᵥ x) := by
  simp only [spherePoint_dotProduct_self, mul_one]
  have h := integral_dotProduct_pow_two_mul hn x 1
  rw [funkHeckePowerConstant_two_mul_zero] at h
  simp only [mul_one] at h
  rw [h, dotProduct_self_eq, ← sq_euclideanNorm]
  have e2 : funkHeckePowerConstant n 2 2 =
      √π ^ (n - 1) * Gamma (1 / 2) / ((n / 2 + 1) * Gamma (n / 2 + 1)) := by
    rw [funkHeckePowerConstant, ← Gamma_add_one (by positivity)]
    norm_num
    rw [show ((n : ℝ) + 2 + 2) / 2 = n / 2 + 1 + 1 by ring]
    ring
  have e1 : Gamma ((1 : ℕ) + 1 / 2) = Gamma (1 / 2) / 2 := by
    rw [show (((1 : ℕ) : ℝ) + 1 / 2) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num)]
    ring
  rw [e1, e2]
  have hπ : 0 < √π ^ (n - 1) := pow_pos (Real.sqrt_pos.2 pi_pos) _
  have hΓ : 0 < Gamma ((n : ℝ) / 2 + 1) := Gamma_pos_of_pos (by positivity)
  have hΓ' : 0 < Gamma (1 / 2 : ℝ) := Gamma_pos_of_pos (by norm_num)
  have hr : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  intro heq
  field_simp at heq
  norm_num at heq
  have hΓ2 : 0 < Gamma (((n : ℝ) + 2) / 2) := Gamma_pos_of_pos (by positivity)
  exact heq.elim hn hΓ2.ne'

/-! ## The general harmonic `P_k` -/

section General

open MvPolynomial

/-- `⟨ω, η⟩` as a dot product of the library's coordinates. -/
private theorem inner_eq_spherePoint_dotProduct (ω η : unitSphere n) :
    inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η = spherePoint η ⬝ᵥ spherePoint ω := by
  rw [real_inner_comm, inner_eq_dotProduct_spherePoint]
  rfl

private theorem continuous_inner_unitSphere (η : unitSphere n) :
    Continuous fun ω : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
  continuous_subtype_val.inner continuous_const

/-- Funk–Hecke for a scalar harmonic polynomial and the kernel `tʲ`. -/
private theorem funkHecke_pow {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) (η : unitSphere n) (j : ℕ) :
    ∫ ω, inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ^ j * eval (spherePoint ω) p ∂sphereMeasure n =
      funkHeckeCoefficient n k (fun t => t ^ j) * eval (spherePoint η) p :=
  integral_comp_inner_mul_sphericalHarmonic (continuous_pow j) ⟨p, hp, rfl⟩ η

private theorem integrable_inner_pow_mul_eval (η : unitSphere n) (j : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun ω : unitSphere n =>
      inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ^ j * eval (spherePoint ω) p) (sphereMeasure n) :=
  integrable_sphereMeasure_of_continuous
    (((continuous_inner_unitSphere η).pow j).mul (continuous_eval_spherePoint p))

/-- The linear form `⟨e, ·⟩` is harmonic of degree `1`. -/
private theorem linearForm_mem (e : Fin n → ℝ) :
    (∑ i, e i • X i : MvPolynomial (Fin n) ℝ) ∈ scalarHarmonicSubmodule n 1 := by
  rw [mem_scalarHarmonicSubmodule]
  have h : (∑ i, e i • X i : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 := by
    simpa using isHomogeneous_sum_smul_X_pow e 1
  exact ⟨h, scalarLaplacian_eq_zero_of_isHomogeneous_lt_two h (by norm_num)⟩

private theorem pderiv_linearForm (e : Fin n → ℝ) (a : Fin n) :
    pderiv a (∑ i, e i • X i : MvPolynomial (Fin n) ℝ) = C (e a) := by
  simp [pderiv_X, Pi.single_apply, smul_eq_C_mul]

/-- **The directional derivative `∑ eᵢ ∂ᵢ` maps `H_{k+1}` to `H_k`**, and at `e` it is `(k + 1)`
times the value (Euler). -/
private theorem dirDeriv_mem {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n (k + 1)) (e : Fin n → ℝ) :
    (∑ i, e i • pderiv i p) ∈ scalarHarmonicSubmodule n k ∧
      eval e (∑ i, e i • pderiv i p) = (k + 1) * eval e p := by
  rw [mem_scalarHarmonicSubmodule] at hp
  refine ⟨(mem_scalarHarmonicSubmodule _).2 ⟨IsHomogeneous.sum _ _ _ fun i _ => by
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C (Fin n) (e i)).mul hp.1.pderiv, ?_⟩, ?_⟩
  · have hcomm : ∀ a, scalarLaplacian (pderiv a p) = pderiv a (scalarLaplacian p) := fun a => by
      simp only [scalarLaplacian_apply, map_sum]
      exact Finset.sum_congr rfl fun b _ => by
        rw [mvPolynomial_pderiv_comm b a, mvPolynomial_pderiv_comm b a (pderiv b p)]
    have h0 : scalarLaplacian p = 0 := hp.2
    simp [ScalarHarmonic, map_sum, map_smul, hcomm, h0]
  · have h := congrArg (eval e) hp.1.sum_X_mul_pderiv
    simp only [map_sum, map_mul, eval_X, nsmul_eq_mul, map_natCast] at h
    simp only [map_sum, smul_eval, h]
    push_cast
    ring

/-- The squared radius is `1` on the sphere. -/
private theorem eval_scalarRadiusSq_spherePoint (ω : unitSphere n) :
    eval (spherePoint ω) (scalarRadiusSq n) = 1 := by
  rw [← spherePoint_dotProduct_self ω]
  simp [scalarRadiusSq, polyRadiusSq, dotProduct, sq]

/-- **The `k = 0` step**: `λ₀(t^{j+1}) = λ₁(tʲ)`, from `1 ∈ H₀` and `⟨η, ·⟩ ∈ H₁`. -/
private theorem funkHecke_step_zero (η : unitSphere n) (j : ℕ) :
    funkHeckeCoefficient n 0 (fun t => t ^ (j + 1)) =
      funkHeckeCoefficient n 1 (fun t => t ^ j) := by
  have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ scalarHarmonicSubmodule n 0 :=
    (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_one _ _,
      scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (isHomogeneous_one _ _) (by norm_num)⟩
  have hA := funkHecke_pow h1 η (j + 1)
  have hB := funkHecke_pow (linearForm_mem (spherePoint η)) η j
  have hval : ∀ ω : unitSphere n, eval (spherePoint ω)
      (∑ i, spherePoint η i • X i : MvPolynomial (Fin n) ℝ) =
        inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η := fun ω => by
    rw [inner_eq_spherePoint_dotProduct]
    simp [dotProduct]
  simp only [hval, map_one, mul_one] at hA hB
  rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 η.2, one_pow, mul_one] at hB
  rw [← hA, ← hB]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only
  ring

/-- **The step `k + 1`**: for `p ∈ H_{k+1}` and a unit `η`, with `c = (k + 1)/(n + 2k)`,
`λ_{k+1}(t^{j+1}) p(η) = λ_{k+2}(tʲ) (1 − c) p(η) + λ_k(tʲ) c p(η)`. Multiplication by `⟨η, ω⟩`
splits `p` into `A ∈ H_{k+2}` and `|ω|² B`, `B ∈ H_k`. -/
private theorem funkHecke_step (hn : n ≠ 0) {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n (k + 1)) (η : unitSphere n) (j : ℕ) :
    funkHeckeCoefficient n (k + 1) (fun t => t ^ (j + 1)) * eval (spherePoint η) p =
      funkHeckeCoefficient n (k + 2) (fun t => t ^ j) *
          ((1 - (k + 1) / ((n : ℝ) + 2 * k)) * eval (spherePoint η) p) +
        funkHeckeCoefficient n k (fun t => t ^ j) *
          ((k + 1) / ((n : ℝ) + 2 * k) * eval (spherePoint η) p) := by
  set e := spherePoint η with he
  have hN : (n : ℝ) + 2 * k ≠ 0 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
    positivity
  obtain ⟨hD, hDe⟩ := dirDeriv_mem hp e
  set D := ∑ i, e i • pderiv i p with hDdef
  set B : MvPolynomial (Fin n) ℝ := ((n : ℝ) + 2 * k)⁻¹ • D with hBdef
  set L : MvPolynomial (Fin n) ℝ := ∑ i, e i • X i with hLdef
  set A : MvPolynomial (Fin n) ℝ := L * p - scalarRadiusSq n * B with hAdef
  have hB : B ∈ scalarHarmonicSubmodule n k := Submodule.smul_mem _ _ hD
  have hBh := (mem_scalarHarmonicSubmodule B).1 hB
  have hph := (mem_scalarHarmonicSubmodule p).1 hp
  have hLh := (mem_scalarHarmonicSubmodule L).1 (linearForm_mem e)
  have hA : A ∈ scalarHarmonicSubmodule n (k + 2) := by
    rw [mem_scalarHarmonicSubmodule]
    refine ⟨?_, ?_⟩
    · have h1 : (L * p).IsHomogeneous (k + 2) := by
        simpa [add_comm, add_left_comm] using hLh.1.mul hph.1
      have h2 : (scalarRadiusSq n * B).IsHomogeneous (k + 2) := by
        simpa [mul_comm] using polyRadiusSq_pow_mul_isHomogeneous (𝕜 := ℝ) 1 hBh.1
      exact h1.sub h2
    · have hΔLp : scalarLaplacian (L * p) = 2 * D := by
        rw [scalarLaplacian_mul, hph.2, hLh.2, mul_zero, mul_zero, add_zero, zero_add,
          scalarGradientPairing]
        rw [hLdef]
        simp only [pderiv_linearForm]
        simp only [hDdef, smul_eq_C_mul]
      have hΔRB : scalarLaplacian (scalarRadiusSq n * B) = 2 * D := by
        have h := polyLaplacian_polyRadiusSq_mul (𝕜 := ℝ) (n := n) hBh.1
        change scalarLaplacian (scalarRadiusSq n * B) = _ at h
        rw [h, hBh.2, mul_zero, zero_add, hBdef, smul_smul]
        rw [Nat.cast_smul_eq_nsmul ℝ] at *
        have : ((2 * n + 4 * k : ℕ) : ℝ) * ((n : ℝ) + 2 * k)⁻¹ = 2 := by
          push_cast
          field_simp
          ring
        rw [this, two_smul, two_mul]
      rw [ScalarHarmonic, hAdef, map_sub, hΔLp, hΔRB, sub_self]
  -- values on the sphere
  have hsplit : ∀ ω : unitSphere n,
      inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η * eval (spherePoint ω) p =
        eval (spherePoint ω) A + eval (spherePoint ω) B := fun ω => by
    rw [hAdef, map_sub, map_mul, map_mul, eval_scalarRadiusSq_spherePoint, one_mul,
      inner_eq_spherePoint_dotProduct, hLdef]
    simp [dotProduct, he]
  have hI := funkHecke_pow hp η (j + 1)
  have hsum : ∫ ω, inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ^ (j + 1) * eval (spherePoint ω) p
      ∂sphereMeasure n =
      ∫ ω, inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ^ j * eval (spherePoint ω) A
        ∂sphereMeasure n +
      ∫ ω, inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ^ j * eval (spherePoint ω) B
        ∂sphereMeasure n := by
    rw [← integral_add (integrable_inner_pow_mul_eval η j A)
      (integrable_inner_pow_mul_eval η j B)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only
    rw [← mul_add, ← hsplit, pow_succ]
    ring
  rw [hI, funkHecke_pow hA, funkHecke_pow hB] at hsum
  rw [hsum]
  have hAe : eval e A = eval e p - eval e B := by
    have h := hsplit η
    rw [real_inner_self_eq_norm_sq, mem_unitSphere_iff.1 η.2, one_pow, one_mul] at h
    rw [← he] at h
    linarith
  have hBe : eval e B = (k + 1) / ((n : ℝ) + 2 * k) * eval e p := by
    rw [hBdef, smul_eval, hDe]
    field_simp
  rw [hAe, hBe]
  ring

/-- The Funk–Hecke constant of `t^{k+m}` in degree `k`: `C(n, k + m, k)` for even `m`, else `0`. -/
private def powerValue (n k m : ℕ) : ℝ :=
  if Even m then funkHeckePowerConstant n (k + m) k else 0

/-- `C(n, k + 2i, k) = (k + 2i)!/(2i)! · 2π^{(n−1)/2}/2ᵏ · Γ(i + 1/2)/Γ(n/2 + k + i)`. -/
private theorem funkHeckePowerConstant_add_two_mul (k i : ℕ) :
    funkHeckePowerConstant n (k + 2 * i) k = ((k + 2 * i).factorial / (2 * i).factorial : ℝ) *
      (2 * √π ^ (n - 1) / 2 ^ k) * (Gamma (i + 1 / 2) / Gamma (n / 2 + k + i)) := by
  rw [funkHeckePowerConstant, show k + 2 * i - k = 2 * i by omega]
  push_cast
  rw [show ((k : ℝ) + 2 * i - k + 1) / 2 = i + 1 / 2 by ring,
    show ((n : ℝ) + (k + 2 * i) + k) / 2 = n / 2 + k + i by ring]

private theorem even_add_two_iff (m : ℕ) : Even (m + 2) ↔ Even m := by
  simp [Nat.even_add]

/-- The base `k = 0`: `λ₀(tᵐ) = M_m`. -/
private theorem funkHecke_pow_zero (hn : n ≠ 0) (m : ℕ) :
    funkHeckeCoefficient n 0 (fun t => t ^ (0 + m)) = powerValue n 0 m := by
  set η := someUnit hn
  have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ scalarHarmonicSubmodule n 0 :=
    (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_one _ _,
      scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (isHomogeneous_one _ _) (by norm_num)⟩
  have h := funkHecke_pow h1 η (0 + m)
  simp only [map_one, mul_one] at h
  rw [← h]
  simp_rw [inner_eq_spherePoint_dotProduct, zero_add]
  have hnorm : euclideanNorm (spherePoint η) = 1 := by
    rw [euclideanNorm, ← dotProduct_self_eq, spherePoint_dotProduct_self, Real.sqrt_one]
  rw [powerValue]
  rcases Nat.even_or_odd' m with ⟨i, rfl | rfl⟩
  · rw [ite_eq_left (even_two_mul i), integral_dotProduct_pow_two_mul hn,
      hnorm, one_pow, mul_one, zero_add]
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one i)),
      integral_dotProduct_pow_two_mul_add_one]

/-- `C(n, m + 2, 0) = C(n, 1 + m, 1)` for even `m`: the closed form across the step `k = 0`. -/
private theorem powerValue_zero_add_two (m : ℕ) : powerValue n 0 (m + 2) = powerValue n 1 m := by
  rw [powerValue, powerValue, if_congr (even_add_two_iff m) rfl rfl]
  split_ifs with hm
  · obtain ⟨i, rfl⟩ := hm
    rw [show 0 + (i + i + 2) = 2 * (i + 1) by ring, show 1 + (i + i) = 2 * i + 1 by ring,
      funkHeckePowerConstant_two_mul_zero, funkHeckePowerConstant_two_mul_add_one_one]
    have hG1 : Gamma (((i + 1 : ℕ) : ℝ) + 1 / 2) = (i + 1 / 2) * Gamma (i + 1 / 2) := by
      rw [show (((i + 1 : ℕ) : ℝ) + 1 / 2) = (i + 1 / 2) + 1 by push_cast; ring,
        Gamma_add_one (by positivity)]
    have hΓ : 0 < Gamma ((n : ℝ) / 2 + i + 1) := Gamma_pos_of_pos (by positivity)
    rw [hG1, show ((n : ℝ) / 2 + ((i + 1 : ℕ) : ℝ)) = n / 2 + i + 1 by push_cast; ring]
    field_simp
  · rfl

/-- **The closed form solves the recursion of `funkHecke_step`**:
`C(k + 2) (1 − c) = C(k + 1) − C(k) c`, `c = (k + 1)/(n + 2k)`, on the right powers. -/
private theorem powerValue_rec (hn : n ≠ 0) (k m : ℕ) :
    powerValue n (k + 2) m * (1 - (k + 1) / ((n : ℝ) + 2 * k)) =
      powerValue n (k + 1) (m + 2) - powerValue n k (m + 2) * ((k + 1) / ((n : ℝ) + 2 * k)) := by
  rw [powerValue, powerValue, powerValue, if_congr (even_add_two_iff m) rfl rfl,
    if_congr (even_add_two_iff m) rfl rfl]
  split_ifs with hm
  · obtain ⟨i, rfl⟩ := hm
    rw [show k + 2 + (i + i) = (k + 2) + 2 * i by ring,
      show k + 1 + (i + i + 2) = (k + 1) + 2 * (i + 1) by ring,
      show k + (i + i + 2) = k + 2 * (i + 1) by ring, funkHeckePowerConstant_add_two_mul,
      funkHeckePowerConstant_add_two_mul, funkHeckePowerConstant_add_two_mul]
    set F : ℝ := ((k + 2 * i + 2).factorial : ℝ) with hF
    have e2 : (((k + 2 + 2 * i).factorial : ℕ) : ℝ) = F := by
      rw [hF, show k + 2 + 2 * i = k + 2 * i + 2 by ring]
    have e1 : (((k + 1 + 2 * (i + 1)).factorial : ℕ) : ℝ) = (k + 2 * i + 3) * F := by
      rw [hF, show k + 1 + 2 * (i + 1) = (k + 2 * i + 2) + 1 by ring, Nat.factorial_succ]
      push_cast
      ring
    have e0 : (((k + 2 * (i + 1)).factorial : ℕ) : ℝ) = F := by
      rw [hF, show k + 2 * (i + 1) = k + 2 * i + 2 by ring]
    have ei : (((2 * (i + 1)).factorial : ℕ) : ℝ) =
        (2 * i + 2) * (2 * i + 1) * (2 * i).factorial := by
      rw [show 2 * (i + 1) = 2 * i + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hG1 : Gamma (((i + 1 : ℕ) : ℝ) + 1 / 2) = (i + 1 / 2) * Gamma (i + 1 / 2) := by
      rw [show (((i + 1 : ℕ) : ℝ) + 1 / 2) = (i + 1 / 2) + 1 by push_cast; ring,
        Gamma_add_one (by positivity)]
    have hg2 : Gamma ((n : ℝ) / 2 + ((k + 2 : ℕ) : ℝ) + i) =
        ((n : ℝ) / 2 + k + i + 1) * Gamma (n / 2 + k + i + 1) := by
      rw [show (n : ℝ) / 2 + ((k + 2 : ℕ) : ℝ) + i = (n / 2 + k + i + 1) + 1 by push_cast; ring,
        Gamma_add_one (by positivity)]
    have hg1 : Gamma ((n : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ)) =
        ((n : ℝ) / 2 + k + i + 1) * Gamma (n / 2 + k + i + 1) := by
      rw [show (n : ℝ) / 2 + ((k + 1 : ℕ) : ℝ) + ((i + 1 : ℕ) : ℝ) = (n / 2 + k + i + 1) + 1 by
        push_cast; ring, Gamma_add_one (by positivity)]
    have hg0 : Gamma ((n : ℝ) / 2 + (k : ℝ) + ((i + 1 : ℕ) : ℝ)) =
        Gamma (n / 2 + k + i + 1) := by
      congr 1
      push_cast
      ring
    rw [e2, e1, e0, ei, hG1, hg2, hg1, hg0]
    have hΓ : 0 < Gamma ((n : ℝ) / 2 + k + i + 1) := Gamma_pos_of_pos (by positivity)
    have hfi : (0 : ℝ) < (2 * i).factorial := by positivity
    have hN : (n : ℝ) + 2 * k ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      positivity
    field_simp
    ring
  · simp

/-- **`λ_k(t^{k+m})` in closed form**, `n ≥ 2`, for every `k` with a harmonic of degree `k` not
vanishing at some point of the sphere: by the step `funkHecke_step` downwards in `k`, the witnesses
in degrees `k − 1`, `k − 2` being directional derivatives (Euler). -/
private theorem funkHecke_pow_eq (hn : 2 ≤ n) (k : ℕ) :
    (∃ η : unitSphere n, ∃ p ∈ scalarHarmonicSubmodule n k, eval (spherePoint η) p ≠ 0) →
      ∀ m, funkHeckeCoefficient n k (fun t => t ^ (k + m)) = powerValue n k m := by
  have hn0 : n ≠ 0 := by omega
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ => exact fun _ m => funkHecke_pow_zero hn0 m
  | 1, _ =>
    rintro ⟨η, -⟩ m
    have h := funkHecke_step_zero η (1 + m)
    have h0 := funkHecke_pow_zero hn0 (m + 2)
    rw [show 0 + (m + 2) = 1 + m + 1 by ring] at h0
    rw [← h, h0, powerValue_zero_add_two]
  | k + 2, ih =>
    rintro ⟨η, G, hG, hGη⟩ m
    set e := spherePoint η
    obtain ⟨hH, hHe⟩ := dirDeriv_mem (k := k + 1) hG e
    set H := ∑ i, e i • pderiv i G
    have hHη : eval e H ≠ 0 := by
      rw [hHe]
      exact mul_ne_zero (by positivity) hGη
    obtain ⟨hB, hBe⟩ := dirDeriv_mem (k := k) hH e
    have hBη : eval e (∑ i, e i • pderiv i H) ≠ 0 := by
      rw [hBe]
      exact mul_ne_zero (by positivity) hHη
    have s := funkHecke_step hn0 hH η (k + 2 + m)
    have i1 := ih (k + 1) (by omega) ⟨η, H, hH, hHη⟩ (m + 2)
    have i0 := ih k (by omega) ⟨η, _, hB, hBη⟩ (m + 2)
    rw [show k + 2 + m + 1 = k + 1 + (m + 2) by ring, i1,
      show k + 2 + m = k + (m + 2) by ring, i0] at s
    have hrec := powerValue_rec hn0 k m
    have hc : (1 - (k + 1) / ((n : ℝ) + 2 * k)) * eval e H ≠ 0 := by
      refine mul_ne_zero ?_ hHη
      have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hN : 0 < (n : ℝ) + 2 * k := by positivity
      have hlt : ((k : ℝ) + 1) / ((n : ℝ) + 2 * k) < 1 := (div_lt_one hN).2 (by linarith)
      exact (sub_pos.2 hlt).ne'
    apply mul_right_cancel₀ hc
    rw [show k + 2 + m = k + (m + 2) by ring] at *
    linear_combination -s - eval e H * hrec

/-- **[DG26, Theorem 4.2, p. 13], corrected, for every harmonic `P_k`**, `n ≥ 2`: for `p`
homogeneous harmonic of degree `k` and every `m`,

`∫ ⟨x, ω⟩^{k+m} p(ω) dS_ω = C(n, k + m, k) |x|ᵐ p(x)` for even `m`, and `0` for odd `m`. -/
theorem integral_dotProduct_pow_mul_harmonic (hn : 2 ≤ n) {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) (x : EuclideanPoint n) (m : ℕ) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ (k + m) * eval (spherePoint ω) p ∂sphereMeasure n =
      (if Even m then funkHeckePowerConstant n (k + m) k else 0) * euclideanNorm x ^ m *
        eval x p := by
  obtain ⟨r, u, hu, hxu⟩ := exists_smul_mem_unitSphere (by omega) ((euclideanSpaceEquiv n).symm x)
  set η : unitSphere n := ⟨u, hu⟩
  have hx : x = r • spherePoint η := by
    apply (euclideanSpaceEquiv n).symm.injective
    simp [spherePoint, η, hxu]
  rw [hx]
  have hint : ∀ ω : unitSphere n, ((r • spherePoint η) ⬝ᵥ spherePoint ω) ^ (k + m) *
      eval (spherePoint ω) p = r ^ (k + m) *
        (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ^ (k + m) * eval (spherePoint ω) p) :=
    fun ω => by
      rw [smul_dotProduct, smul_eq_mul, mul_pow, inner_eq_spherePoint_dotProduct]
      ring
  simp_rw [hint]
  rw [integral_const_mul, funkHecke_pow hp η (k + m),
    mvPolynomial_eval_smul_of_isHomogeneous ((mem_scalarHarmonicSubmodule p).1 hp).1,
    euclideanNorm_smul]
  have hnorm : euclideanNorm (spherePoint η) = 1 := by
    rw [euclideanNorm, ← dotProduct_self_eq, spherePoint_dotProduct_self, Real.sqrt_one]
  rw [hnorm, mul_one]
  by_cases h0 : eval (spherePoint η) p = 0
  · simp [h0]
  rw [funkHecke_pow_eq hn k ⟨η, p, hp, h0⟩ m, powerValue]
  split_ifs with hm
  · rw [hm.pow_abs, pow_add]
    ring
  · simp

/-- **[DG26, Theorem 4.2, p. 13], corrected**, `n ≥ 2`: for `p` homogeneous harmonic of degree
`k ≤ j` with `j − k` even,
`∫ ⟨x, ω⟩ʲ p(ω) dS_ω = C(n, j, k) |x|^{j−k} p(x)`. -/
theorem integral_dotProduct_pow_mul_harmonic_of_even (hn : 2 ≤ n) {k j : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n k) (x : EuclideanPoint n)
    (hkj : k ≤ j) (hjk : Even (j - k)) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ j * eval (spherePoint ω) p ∂sphereMeasure n =
      funkHeckePowerConstant n j k * euclideanNorm x ^ (j - k) * eval x p := by
  have h := integral_dotProduct_pow_mul_harmonic hn hp x (j - k)
  rw [ite_eq_left hjk, Nat.add_sub_cancel' hkj] at h
  exact h

/-- **The odd case of [DG26, Theorem 4.2, p. 13]**, `n ≥ 2`: for `p` homogeneous harmonic of
degree `k ≤ j` with `j − k` odd, `∫ ⟨x, ω⟩ʲ p(ω) dS_ω = 0`. -/
theorem integral_dotProduct_pow_mul_harmonic_of_odd (hn : 2 ≤ n) {k j : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n k) (x : EuclideanPoint n)
    (hkj : k ≤ j) (hjk : ¬ Even (j - k)) :
    ∫ ω, (x ⬝ᵥ spherePoint ω) ^ j * eval (spherePoint ω) p ∂sphereMeasure n = 0 := by
  have h := integral_dotProduct_pow_mul_harmonic hn hp x (j - k)
  rw [ite_eq_right hjk, Nat.add_sub_cancel' hkj, zero_mul, zero_mul] at h
  exact h

end General

end CliffordAnalysis
