/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.PlaneWaveNegativeInteger

/-!
# The plane wave decomposition of the Cauchy kernel, DSS92's form

[DSS92, III.4.3, Theorem 4.3.9, p. 347] is Theorem 4.3.8 at `k = s = 0`: with `q_{−m,0,m}` the
Cauchy kernel `E(x) = x̄/|x|^{m+1}` and `A_{m+1}` the area of `S^m`,

`E(x)/A_{m+1} = ±(−1)^{m/2} (m − 1)!/(2(2π)^m) ∫ (⟨x, ω⟩ − x₀ ω)^{−m} dΣ(ω)`   (`m` even,
`±x₀ > 0`), and
`E(x)/A_{m+1} = (−1)^{(m+1)/2} (m − 1)!/(2(2π)^m) ∫ (⟨x, ω⟩ − x₀ ω)^{−m} ω dΣ(ω)`   (`m` odd),

`(⟨x, ω⟩ − x₀ ω)^{−m}` being `ψ_ω((⟨x, ω⟩ + i x₀)^{−m})`. Here, `m = n`:

* `planeWaveIntegral_zpow_neg_dim_eq_ckCauchyKernel`,
  `planeWaveIntegral_zpow_neg_dim_sphereMulWeight_eq_ckCauchyKernel` — the integrals are
  `±(−1)^{n/2} σ(S^{n−1}) E` on `±x₀ > 0` for `n ≥ 2` even, and `(−1)^{(n+1)/2} σ(S^{n−1}) E` off
  `x₀ = 0` for `n ≥ 3` odd (`n = 1` in `GeneralizedPower/PlaneWaveReflection.lean`): Theorem 4.3.8
  with `Q = −J[1] = −E` (`planeWaveOuterNeg_zero_one`) and `σ(S^{n−2}) K₁(−n) = −σ(S^{n−1})`
  (`sphereMeasure_mul_planeWaveConstK_one_neg`);
* `inv_smul_ckCauchyKernel_eq_planeWaveIntegral`,
  `inv_smul_ckCauchyKernel_eq_planeWaveIntegral_sphereMulWeight` — the source's normalization, from
  `σ(S^{n−1}) σ(Sⁿ) (n − 1)! = 2(2π)ⁿ` (`sphereMeasure_real_univ_mul_succ_mul_factorial`),
  Legendre's duplication formula.

For `n` even, `ψ_ω(z^{−n}) = (−1)^{n/2} (x₀ + ⟨x, ω⟩ ω)^{−n}`, so the first identity is `(−1)^{n/2}`
times the decomposition of [DDG23, Remark 5.5]
(`GeneralizedPower/GeneralizedCKCauchyPlaneWave.lean`), there near the axis, here on the whole half
spaces.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Real

namespace CliffordAnalysis

variable {n : ℕ}

/-- The CK extension of `1` is `1`. -/
theorem ckExtension_one : ckExtension (1 : CliffordPolynomial n) = 1 :=
  (ckExtension_unique _ _ (by simp) (by simp)).symm

/-- `Q = −J[CK(1)]` is `−E`. -/
theorem planeWaveOuterNeg_zero_one (p : ℝ × EuclideanPoint n) :
    planeWaveOuterNeg n 0 1 p = -ckCauchyKernel n p := by
  simp [planeWaveOuterNeg, ckInversion, ckExtension_one]

/-- `1` is a homogeneous monogenic polynomial of degree `0`. -/
theorem one_mem_homogeneousMonogenicSubmodule :
    (1 : CliffordPolynomial n) ∈ homogeneousMonogenicSubmodule n 0 := by
  refine mem_homogeneousMonogenicSubmodule_zero ⟨(1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ]
    ⟨1, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_one _ _)⟩, ?_⟩
  rfl

/-- `σ(S^{n−2}) K₁(−n) = −σ(S^{n−1})`, `n ≥ 2`. -/
theorem sphereMeasure_mul_planeWaveConstK_one_neg (hn : 2 ≤ n) :
    (sphereMeasure (n - 1)).real univ * planeWaveConstK n 1 (-(n : ℝ)) =
      -(sphereMeasure n).real univ := by
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have hpos : (0 : ℝ) < ((n : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hG1 : Gamma (((n : ℝ) - 1) / 2) ≠ 0 := (Gamma_pos_of_pos hpos).ne'
  have hn2 : (n : ℝ) / 2 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hG2 : Gamma ((n : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    positivity)).ne'
  have hsq : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  rw [sphereMeasure_real_univ_eq_two_mul, sphereMeasure_real_univ_eq_two_mul, hn1, planeWaveConstK,
    show (((1 : ℕ) : ℝ) + 1 - -(n : ℝ)) / 2 = (n : ℝ) / 2 + 1 by push_cast; ring,
    show (-(n : ℝ) + ((1 : ℕ) : ℝ) + n) / 2 = 1 / 2 by push_cast; ring,
    Gamma_add_one hn2, Gamma_one_half_eq]
  simp only [planeWavePoch, Finset.prod_range_one, Nat.cast_one, pow_one]
  have hpi : π = Real.sqrt π ^ 2 := (Real.sq_sqrt pi_pos.le).symm
  generalize Real.sqrt π = r at *
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  field_simp
  rw [hpi]
  push_cast
  ring

/-- `sin(π(−2j − 1)/2) = −(−1)ʲ`. -/
theorem sin_pi_mul_neg_two_mul_sub_one_div_two (j : ℕ) :
    Real.sin (π * (-((2 * j : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2) = -(-1) ^ j := by
  rw [show π * (-((2 * j : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 = -(π / 2 + j * π) by push_cast; ring,
    Real.sin_neg, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_nat_mul_pi,
    Real.sin_nat_mul_pi]
  ring

/-- `cos(π(−(2j + 1) − 1)/2) = (−1)^{j+1}`. -/
theorem cos_pi_mul_neg_two_mul_add_one_sub_one_div_two (j : ℕ) :
    Real.cos (π * (-((2 * j + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2) = (-1) ^ (j + 1) := by
  rw [show π * (-((2 * j + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2 = -(((j + 1 : ℕ) : ℝ) * π) by
    push_cast; ring, Real.cos_neg, Real.cos_nat_mul_pi]

/-- **The plane wave decomposition of the Cauchy kernel, `m` even** [DSS92, III.4.3,
Theorem 4.3.9 (i), p. 347], `n = 2j ≥ 2`: on the half spaces `±x₀ > 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−n}) dσ(ω) = ±(−1)ʲ σ(S^{n−1}) E(x)`, `E(x) = x̄/|x|^{n+1}`. -/
theorem planeWaveIntegral_zpow_neg_dim_eq_ckCauchyKernel (j : ℕ) (hj : 1 ≤ j) :
    EqOn (planeWaveIntegral (2 * j) (fun z => z ^ (-((2 * j : ℕ) : ℤ)))
          (sphereRestrictCoord (2 * j) 1))
        (fun p => ((-1) ^ j * (sphereMeasure (2 * j)).real univ) • ckCauchyKernel (2 * j) p)
        {p | 0 < p.1} ∧
      EqOn (planeWaveIntegral (2 * j) (fun z => z ^ (-((2 * j : ℕ) : ℤ)))
          (sphereRestrictCoord (2 * j) 1))
        (fun p => (-((-1) ^ j * (sphereMeasure (2 * j)).real univ)) • ckCauchyKernel (2 * j) p)
        {p | p.1 < 0} := by
  have hn : 2 ≤ 2 * j := by omega
  have h := planeWaveIntegral_zpow_neg_eq hn one_mem_homogeneousMonogenicSubmodule 0
    (l := 2 * j) (by ring)
  have hc : (sphereMeasure (2 * j - 1)).real univ * planeWaveConstIm (2 * j) (0 + 1)
      (-((2 * j : ℕ) : ℝ)) = (-1) ^ j * (sphereMeasure (2 * j)).real univ := by
    rw [planeWaveConstIm, zero_add, sin_pi_mul_neg_two_mul_sub_one_div_two, mul_left_comm,
      sphereMeasure_mul_planeWaveConstK_one_neg hn]
    ring
  rw [hc] at h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rw [h.1 hp]; dsimp only; rw [planeWaveOuterNeg_zero_one, smul_neg, neg_smul, neg_neg]
  · rw [h.2 hp]; dsimp only; rw [planeWaveOuterNeg_zero_one, smul_neg, neg_smul]

/-- **The plane wave decomposition of the Cauchy kernel, `m` odd** [DSS92, III.4.3,
Theorem 4.3.9 (ii), p. 347], `n = 2j + 1 ≥ 3`: off `x₀ = 0`,
`∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−n}) ω dσ(ω) = (−1)^{j+1} σ(S^{n−1}) E(x)`. -/
theorem planeWaveIntegral_zpow_neg_dim_sphereMulWeight_eq_ckCauchyKernel (j : ℕ) (hj : 1 ≤ j) :
    EqOn (planeWaveIntegral (2 * j + 1) (fun z => z ^ (-((2 * j + 1 : ℕ) : ℤ)))
          (sphereMulWeight (sphereRestrictCoord (2 * j + 1) 1)))
        (fun p => ((-1) ^ (j + 1) * (sphereMeasure (2 * j + 1)).real univ) •
          ckCauchyKernel (2 * j + 1) p) {p | p.1 ≠ 0} := by
  have hn : 2 ≤ 2 * j + 1 := by omega
  have h := planeWaveIntegral_zpow_neg_sphereMulWeight_eq hn
    one_mem_homogeneousMonogenicSubmodule 0 (l := 2 * j + 1) (by ring)
  have hc : (sphereMeasure (2 * j + 1 - 1)).real univ * planeWaveConstRe (2 * j + 1) (0 + 1)
      (-((2 * j + 1 : ℕ) : ℝ)) = -((-1) ^ (j + 1) * (sphereMeasure (2 * j + 1)).real univ) := by
    rw [planeWaveConstRe, zero_add, cos_pi_mul_neg_two_mul_add_one_sub_one_div_two, mul_left_comm,
      sphereMeasure_mul_planeWaveConstK_one_neg hn]
    ring
  rw [hc] at h
  intro p hp
  rw [h hp]; dsimp only; rw [planeWaveOuterNeg_zero_one, smul_neg, neg_smul, neg_neg]

/-- `σ(S^{n−1}) σ(Sⁿ) (n − 1)! = 2(2π)ⁿ`, `n ≥ 1`, by Legendre's duplication formula. -/
theorem sphereMeasure_real_univ_mul_succ_mul_factorial (hn : 1 ≤ n) :
    (sphereMeasure n).real univ * (sphereMeasure (n + 1)).real univ * ((n - 1).factorial : ℝ) =
      2 * (2 * π) ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdup := Gamma_mul_Gamma_add_half (((m + 1 : ℕ) : ℝ) / 2)
  rw [show ((m + 1 : ℕ) : ℝ) / 2 + 1 / 2 = ((m + 1 + 1 : ℕ) : ℝ) / 2 by push_cast; ring,
    show 2 * (((m + 1 : ℕ) : ℝ) / 2) = (m : ℝ) + 1 by push_cast; ring,
    show (1 : ℝ) - ((m : ℝ) + 1) = -(m : ℝ) by ring, Gamma_nat_eq_factorial m] at hdup
  have hG1 : Gamma (((m + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hG2 : Gamma (((m + 1 + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  rw [sphereMeasure_real_univ_eq_two_mul, sphereMeasure_real_univ_eq_two_mul,
    show m + 1 - 1 = m from rfl]
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hG1 hG2), hdup,
    Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hpi : π = Real.sqrt π ^ 2 := (Real.sq_sqrt pi_pos.le).symm
  have hsq : Real.sqrt π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  generalize Real.sqrt π = r at *
  rw [hpi]
  field_simp
  ring

/-- `σ(S^{n−1}) (n − 1)!/(2(2π)ⁿ) = 1/σ(Sⁿ)`, `n ≥ 1`. -/
theorem sphereMeasure_real_univ_mul_factorial_div (hn : 1 ≤ n) :
    (sphereMeasure n).real univ * ((n - 1).factorial : ℝ) / (2 * (2 * π) ^ n) =
      ((sphereMeasure (n + 1)).real univ)⁻¹ := by
  have h := sphereMeasure_real_univ_mul_succ_mul_factorial hn
  have hA : (sphereMeasure (n + 1)).real univ ≠ 0 := by
    rw [sphereMeasure_real_univ_eq_two_mul]
    have : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / 2 := by positivity
    exact div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ (Real.sqrt_pos.2 pi_pos).ne'))
      (Gamma_pos_of_pos this).ne'
  have hB : (2 : ℝ) * (2 * π) ^ n ≠ 0 := by positivity
  field_simp
  linear_combination h

/-- **Theorem 4.3.9 (i) as printed** [DSS92, III.4.3, Theorem 4.3.9 (i), p. 347], `m = 2j ≥ 2`:
on `±x₀ > 0`, `E(x)/A_{m+1} = ±(−1)^{m/2} (m − 1)!/(2(2π)^m) ∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−m}) dσ(ω)`,
`A_{m+1} = σ(S^m)`. -/
theorem inv_smul_ckCauchyKernel_eq_planeWaveIntegral (j : ℕ) (hj : 1 ≤ j) :
    EqOn (fun p => ((sphereMeasure (2 * j + 1)).real univ)⁻¹ • ckCauchyKernel (2 * j) p)
        (fun p => ((-1) ^ j * (((2 * j - 1).factorial : ℝ) / (2 * (2 * π) ^ (2 * j)))) •
          planeWaveIntegral (2 * j) (fun z => z ^ (-((2 * j : ℕ) : ℤ)))
            (sphereRestrictCoord (2 * j) 1) p) {p | 0 < p.1} ∧
      EqOn (fun p => ((sphereMeasure (2 * j + 1)).real univ)⁻¹ • ckCauchyKernel (2 * j) p)
        (fun p => (-((-1) ^ j * (((2 * j - 1).factorial : ℝ) / (2 * (2 * π) ^ (2 * j))))) •
          planeWaveIntegral (2 * j) (fun z => z ^ (-((2 * j : ℕ) : ℤ)))
            (sphereRestrictCoord (2 * j) 1) p) {p | p.1 < 0} := by
  have h := planeWaveIntegral_zpow_neg_dim_eq_ckCauchyKernel j hj
  have hA := sphereMeasure_real_univ_mul_factorial_div (n := 2 * j) (by omega)
  have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · simp only
    rw [h.1 hp, smul_smul, ← hA]
    congr 1
    linear_combination -((sphereMeasure (2 * j)).real univ * ((2 * j - 1).factorial : ℝ) /
      (2 * (2 * π) ^ (2 * j))) * hsq
  · simp only
    rw [h.2 hp, smul_smul, ← hA]
    congr 1
    linear_combination -((sphereMeasure (2 * j)).real univ * ((2 * j - 1).factorial : ℝ) /
      (2 * (2 * π) ^ (2 * j))) * hsq

/-- **Theorem 4.3.9 (ii) as printed** [DSS92, III.4.3, Theorem 4.3.9 (ii), p. 347],
`m = 2j + 1 ≥ 3`: off `x₀ = 0`,
`E(x)/A_{m+1} = (−1)^{(m+1)/2} (m − 1)!/(2(2π)^m) ∫ ψ_ω((⟨x, ω⟩ + i x₀)^{−m}) ω dσ(ω)`. -/
theorem inv_smul_ckCauchyKernel_eq_planeWaveIntegral_sphereMulWeight (j : ℕ) (hj : 1 ≤ j) :
    EqOn (fun p => ((sphereMeasure (2 * j + 1 + 1)).real univ)⁻¹ • ckCauchyKernel (2 * j + 1) p)
        (fun p => ((-1) ^ (j + 1) * (((2 * j + 1 - 1).factorial : ℝ) /
            (2 * (2 * π) ^ (2 * j + 1)))) •
          planeWaveIntegral (2 * j + 1) (fun z => z ^ (-((2 * j + 1 : ℕ) : ℤ)))
            (sphereMulWeight (sphereRestrictCoord (2 * j + 1) 1)) p) {p | p.1 ≠ 0} := by
  have h := planeWaveIntegral_zpow_neg_dim_sphereMulWeight_eq_ckCauchyKernel j hj
  have hA := sphereMeasure_real_univ_mul_factorial_div (n := 2 * j + 1) (by omega)
  have hsq : ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  intro p hp
  simp only
  rw [h hp, smul_smul, ← hA]
  congr 1
  linear_combination -((sphereMeasure (2 * j + 1)).real univ * ((2 * j + 1 - 1).factorial : ℝ) /
    (2 * (2 * π) ^ (2 * j + 1))) * hsq

end CliffordAnalysis
