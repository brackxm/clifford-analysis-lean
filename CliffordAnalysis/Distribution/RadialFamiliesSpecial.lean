/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamiliesCartesian

/-!
# Some specific distributions of the families `T_λ`, `U_λ`

[Bra24a, Appendix 3]. The property lists of the source, cartesian part (the actions of `x`, `∂`,
`Δ`, `E`, `Γ` and `Δ* = Γ(m − 2 − Γ)`), each list bundled as one conjunction of specializations of
the general formulas of §§8.1–8.4:

* `distT_zero_apply_eq_integral`, `distU_zero_apply_eq_integral` — `T₀ = 1` and `U₀ = ω` as
  regular distributions;
* `distU_zero_operators` (`U₀ = ω`), `distT_two_sub_operators` (`T_{−m+2} = 1/r^{m−2}`),
  `distT_one_sub_operators` (`T_{−m+1}`), `distU_one_sub_operators` (`U_{−m+1} = ω/r^{m−1}`),
  `distT_neg_operators` (`T_{−m}`), `distU_neg_operators` (`U_{−m} = Pv ω/r^m`),
  `distT_neg_sub_one_operators` (`T_{−m−1}`).

The radial–angular splittings and the spherical actions of the lists (`ω∂_r`, `r⁻¹∂_ω`, `∂_ω`,
`r⁻²Δ*`, `∂_r²`, `r⁻¹∂_r`, `D`, `Z`, `r⁻²Z*`), as memberships of the source's values, by
specializing §§8.7–8.9: `distU_zero_spherical_operators`, `distT_two_sub_spherical_operators`,
`distT_one_sub_spherical_operators`, `distU_one_sub_spherical_operators`,
`distT_neg_spherical_operators` (with `ΔT_{−m}`), `distU_neg_spherical_operators`,
`distT_neg_sub_one_spherical_operators`; `tendsto_integral_distT_neg` (`T_{−m}` as
`lim (∫_{r>ε} φ/r^m + a_mφ(0) ln ε)`), `tendsto_integral_distU_neg_pv` (`U_{−m} = Pv ω/r^m`),
`diracD_hilbertDiracKernel` (`∂(−(2/a_{m+1})Pv ω/r^m) = −(2/a_{m+1})Fp 1/r^{m+1}`,
`∂𝓗 = 𝓗∂`); `lapD_fundamentalSolution_distT`, `diracD_fundamentalSolution_distU` (the fundamental
solutions `−(1/a_m)(1/(m − 2))r^{2−m}` of `Δ` and `−(1/a_m)ω/r^{m−1}` of `∂`).
The convolution operators `H`, `(−Δ)^{1/2}`, `HD` themselves (pp. 116–119) are commentary and
not restated.

`logD` — `ln r` as a regular distribution, `diracD_logD` (`∂ ln r = U_{−1}`) and
`diracD_distT_zero` (`∂T₀ = 0`) [Bra24a, §8.2, p. 27].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions
open Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-- **[Bra24a, Appendix 3]**: `⟨T₀, φ⟩ = ∫φ`, so `T₀ = 1`. -/
theorem distT_zero_apply_eq_integral (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    radialFamilyT m 0 φ = ((∫ y, φ y : ℝ) : ℂ) := by
  have hs : ∀ l : ℕ, (0 : ℝ) ≠ -(m : ℝ) - 2 * l := fun l h => by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ l := by positivity
    linarith
  have h := radialFamilyT_ofReal (m := m) φ.contDiff φ.hasCompactSupport hs
  rw [Complex.ofReal_zero] at h
  rw [h, radialFinitePart_eq_integral hm φ.contDiff φ.hasCompactSupport
    (by exact_mod_cast (show -(m : ℤ) < 0 by omega))]
  simp

/-- **[Bra24a, Appendix 3]**: `⟨U₀, φ⟩ⱼ = ∫ωⱼφ`, so `U₀ = ω`. -/
theorem distU_zero_apply_eq_integral (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) (j : Fin m) :
    radialFamilyU m j 0 φ = ((∫ y, y j / euclideanNorm y * φ y : ℝ) : ℂ) := by
  have hs : ∀ l : ℕ, (0 : ℝ) ≠ -(m : ℝ) - 2 * l - 1 := fun l h => by
    have : (0 : ℝ) ≤ l := by positivity
    have : (0 : ℝ) ≤ m := by positivity
    linarith
  have h := radialFamilyU_ofReal (m := m) φ.contDiff φ.hasCompactSupport j hs
  rw [Complex.ofReal_zero] at h
  rw [h, radialFinitePartCoord_zero_eq_integral hm φ.contDiff φ.hasCompactSupport]

/-- **[Bra24a, Appendix 3], `U₀ = ω`** (`m ≥ 2`): `xU₀ = −T₁`, `∂U₀ = −(m − 1)T_{−1}`,
`ΔU₀ = −(m − 1)U_{−2}`, `EU₀ = 0`, `ΓU₀ = (m − 1)U₀`, `Δ*U₀ = −(m − 1)U₀`. -/
theorem distU_zero_operators (hm : 2 ≤ m) :
    vecMulD (distU m 0) = -distT m 1 ∧
      diracD (distU m 0) = -((m : ℂ) - 1) • distT m (-1) ∧
      lapD (distU m 0) = -((m : ℂ) - 1) • distU m (-2) ∧
      eulerD (distU m 0) = 0 ∧
      gammaD (distU m 0) = ((m : ℂ) - 1) • distU m 0 ∧
      lapBeltramiD (distU m 0) = -((m : ℂ) - 1) • distU m 0 := by
  have hs : ∀ l : ℕ, (0 : ℂ) ≠ -(m : ℂ) - 2 * l + 1 := ClassicalAnalysis.ne_neg_sub_two_mul_add_of_re fun l h => by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ l := by positivity
    simp at h; linarith
  refine ⟨by rw [vecMulD_distU, zero_add], by rw [diracD_distU hs]; congr 1 <;> ring_nf, ?_,
    by rw [eulerD_distU hs, zero_smul], gammaD_distU 0, (lapBeltramiD_distU_sZStar 0).1⟩
  rw [lapD_distU hs]; congr 1 <;> ring_nf

/-- **[Bra24a, Appendix 3], `T_{−m+2} = 1/r^{m−2}`**: `xT_{−m+2} = U_{−m+3}`,
`∂T_{−m+2} = −(m − 2)U_{−m+1}`, `ΔT_{−m+2} = −a_m(m − 2)δ`, `ET_{−m+2} = −(m − 2)T_{−m+2}`,
`ΓT_{−m+2} = 0`, `Δ*T_{−m+2} = 0`. -/
theorem distT_two_sub_operators :
    vecMulD (distT m (2 - m)) = distU m (3 - m) ∧
      diracD (distT m (2 - m)) = -((m : ℂ) - 2) • distU m (1 - m) ∧
      lapD (distT m (2 - m)) = -(((sphereArea m * (m - 2) : ℝ)) : ℂ) • deltaD m ∧
      eulerD (distT m (2 - m)) = -((m : ℂ) - 2) • distT m (2 - m) ∧
      gammaD (distT m (2 - m)) = 0 ∧ lapBeltramiD (distT m (2 - m)) = 0 := by
  have hs : ∀ l : ℕ, (2 : ℂ) - m ≠ -(m : ℂ) - 2 * l := fun l h => by
    have h' := ClassicalAnalysis.ne_neg_sub_two_mul_add_of_re (m := m) (c := 2 - m) (d := 0) (fun l h => by
      have : (0 : ℝ) ≤ l := by positivity
      simp at h; linarith) l
    exact h' (by rw [h]; ring)
  refine ⟨by rw [vecMulD_distT]; congr 1; ring, ?_, ?_, ?_, gammaD_distT _,
    (lapBeltramiD_distT_sZStar _).1⟩
  · rw [diracD_distT hs]; congr 1 <;> ring_nf
  · rw [lapD_distT_two_sub]; congr 1; push_cast; ring
  · rw [eulerD_distT hs]; congr 1; ring

/-- **[Bra24a, Appendix 3], `T_{−m+1} = 1/r^{m−1}`**: `xT_{−m+1} = U_{−m+2}`,
`∂T_{−m+1} = −(m − 1)U_{−m}`, `ΔT_{−m+1} = (m − 1)T_{−m−1}`, `ET_{−m+1} = −(m − 1)T_{−m+1}`,
`ΓT_{−m+1} = 0`, `Δ*T_{−m+1} = 0`. -/
theorem distT_one_sub_operators :
    vecMulD (distT m (1 - m)) = distU m (2 - m) ∧
      diracD (distT m (1 - m)) = -((m : ℂ) - 1) • distU m (-(m : ℂ)) ∧
      lapD (distT m (1 - m)) = ((m : ℂ) - 1) • distT m (-(m : ℂ) - 1) ∧
      eulerD (distT m (1 - m)) = -((m : ℂ) - 1) • distT m (1 - m) ∧
      gammaD (distT m (1 - m)) = 0 ∧ lapBeltramiD (distT m (1 - m)) = 0 := by
  have hs0 : ∀ l : ℕ, (1 : ℂ) - m ≠ -(m : ℂ) - 2 * l + 0 := ClassicalAnalysis.ne_neg_sub_two_mul_add_of_re
    fun l h => by
      simp at h
      have : (2 * l : ℝ) = -1 := by linarith
      have : (0 : ℝ) ≤ l := by positivity
      linarith
  have hs : ∀ l : ℕ, (1 : ℂ) - m ≠ -(m : ℂ) - 2 * l := fun l h => hs0 l (by rw [h]; ring)
  have hs2 : ∀ l : ℕ, (1 : ℂ) - m ≠ -(m : ℂ) - 2 * l + 2 := ClassicalAnalysis.ne_neg_sub_two_mul_add_of_re
    fun l h => by
      simp at h
      have : (2 * l : ℝ) = 1 := by linarith
      have : (2 * l : ℕ) = 1 := by exact_mod_cast this
      omega
  refine ⟨by rw [vecMulD_distT]; congr 1; ring, ?_, ?_, ?_, gammaD_distT _,
    (lapBeltramiD_distT_sZStar _).1⟩
  · rw [diracD_distT hs]; congr 1 <;> ring_nf
  · rw [lapD_distT hs2]; congr 1 <;> ring_nf
  · rw [eulerD_distT hs]; congr 1; ring

/-- **[Bra24a, Appendix 3], `U_{−m+1} = ω/r^{m−1}`**: `xU_{−m+1} = −T_{−m+2}`,
`∂U_{−m+1} = −a_mδ`, `ΔU_{−m+1} = a_m∂δ`, `EU_{−m+1} = −(m − 1)U_{−m+1}`,
`ΓU_{−m+1} = (m − 1)U_{−m+1}`, `Δ*U_{−m+1} = −(m − 1)U_{−m+1}`. -/
theorem distU_one_sub_operators (hm : 0 < m) :
    vecMulD (distU m (1 - m)) = -distT m (2 - m) ∧
      diracD (distU m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • deltaD m ∧
      lapD (distU m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∧
      eulerD (distU m (1 - m)) = -((m : ℂ) - 1) • distU m (1 - m) ∧
      gammaD (distU m (1 - m)) = ((m : ℂ) - 1) • distU m (1 - m) ∧
      lapBeltramiD (distU m (1 - m)) = -((m : ℂ) - 1) • distU m (1 - m) := by
  refine ⟨by rw [vecMulD_distU]; congr 2; ring, diracD_distU_one_sub, lapD_distU_one_sub, ?_,
    gammaD_distU _, (lapBeltramiD_distU_sZStar _).1⟩
  rw [eulerD_distU_one_sub hm]; congr 1; ring

/-- **[Bra24a, Appendix 3], `T_{−m}`**: `xT_{−m} = U_{−m+1}`,
`∂T_{−m} = −mU_{−m−1} − (1/m)a_m∂δ`, `ET_{−m} = −mT_{−m} + a_mδ`, `ΓT_{−m} = 0`,
`Δ*T_{−m} = 0`. -/
theorem distT_neg_operators (hm : 0 < m) :
    vecMulD (distT m (-(m : ℂ))) = distU m (1 - m) ∧
      diracD (distT m (-(m : ℂ))) = -(m : ℂ) • distU m (-(m : ℂ) - 1) -
        ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∧
      eulerD (distT m (-(m : ℂ))) = -(m : ℂ) • distT m (-(m : ℂ)) +
        ((sphereArea m : ℝ) : ℂ) • deltaD m ∧
      gammaD (distT m (-(m : ℂ))) = 0 ∧ lapBeltramiD (distT m (-(m : ℂ))) = 0 := by
  refine ⟨by rw [vecMulD_distT]; congr 1; ring, ?_, eulerD_distT_neg hm, gammaD_distT _,
    (lapBeltramiD_distT_sZStar _).1⟩
  have h := diracD_distT_exceptional hm 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, pow_one,
    cmlCoeff_zero hm] at h
  rw [h]
  push_cast
  module

/-- **[Bra24a, Appendix 3], `U_{−m} = Pv ω/r^m`**: `xU_{−m} = −T_{−m+1}`, `∂U_{−m} = T_{−m−1}`,
`ΔU_{−m} = (m + 1)U_{−m−2}`, `EU_{−m} = −mU_{−m}`, `ΓU_{−m} = (m − 1)U_{−m}`,
`Δ*U_{−m} = −(m − 1)U_{−m}`. -/
theorem distU_neg_operators :
    vecMulD (distU m (-(m : ℂ))) = -distT m (1 - m) ∧
      diracD (distU m (-(m : ℂ))) = distT m (-(m : ℂ) - 1) ∧
      lapD (distU m (-(m : ℂ))) = ((m : ℂ) + 1) • distU m (-(m : ℂ) - 2) ∧
      eulerD (distU m (-(m : ℂ))) = -(m : ℂ) • distU m (-(m : ℂ)) ∧
      gammaD (distU m (-(m : ℂ))) = ((m : ℂ) - 1) • distU m (-(m : ℂ)) ∧
      lapBeltramiD (distU m (-(m : ℂ))) = -((m : ℂ) - 1) • distU m (-(m : ℂ)) := by
  have hs : ∀ l : ℕ, -(m : ℂ) ≠ -(m : ℂ) - 2 * l + 1 := ClassicalAnalysis.ne_neg_sub_two_mul_add_of_re
    fun l h => by
      simp at h
      have : (2 * l : ℝ) = 1 := by linarith
      have : (2 * l : ℕ) = 1 := by exact_mod_cast this
      omega
  refine ⟨by rw [vecMulD_distU]; congr 2; ring, ?_, ?_, by rw [eulerD_distU hs], gammaD_distU _,
    (lapBeltramiD_distU_sZStar _).1⟩
  · rw [diracD_distU hs, show -(m : ℂ) + m - 1 = -1 by ring, neg_neg, one_smul]
  · rw [lapD_distU hs]; congr 1; ring_nf

/-- **[Bra24a, Appendix 3], `T_{−m−1}`**: `xT_{−m−1} = U_{−m}`, `∂T_{−m−1} = −(m + 1)U_{−m−2}`,
`ΔT_{−m−1} = 3(m + 1)T_{−m−3}`, `ET_{−m−1} = −(m + 1)T_{−m−1}`, `ΓT_{−m−1} = 0`,
`Δ*T_{−m−1} = 0`. -/
theorem distT_neg_sub_one_operators :
    vecMulD (distT m (-(m : ℂ) - 1)) = distU m (-(m : ℂ)) ∧
      diracD (distT m (-(m : ℂ) - 1)) = -((m : ℂ) + 1) • distU m (-(m : ℂ) - 2) ∧
      lapD (distT m (-(m : ℂ) - 1)) = (3 * ((m : ℂ) + 1)) • distT m (-(m : ℂ) - 3) ∧
      eulerD (distT m (-(m : ℂ) - 1)) = -((m : ℂ) + 1) • distT m (-(m : ℂ) - 1) ∧
      gammaD (distT m (-(m : ℂ) - 1)) = 0 ∧ lapBeltramiD (distT m (-(m : ℂ) - 1)) = 0 := by
  have hs0 : ∀ l : ℕ, -(m : ℂ) - 1 ≠ -(m : ℂ) - 2 * l + 0 := ClassicalAnalysis.ne_neg_sub_two_mul_add_of_re
    fun l h => by
      simp at h
      have : (2 * l : ℝ) = 1 := by linarith
      have : (2 * l : ℕ) = 1 := by exact_mod_cast this
      omega
  have hs : ∀ l : ℕ, -(m : ℂ) - 1 ≠ -(m : ℂ) - 2 * l := fun l h => hs0 l (by rw [h]; ring)
  have hs2 : ∀ l : ℕ, -(m : ℂ) - 1 ≠ -(m : ℂ) - 2 * l + 2 := ClassicalAnalysis.ne_neg_sub_two_mul_add_of_re
    fun l h => by
      simp at h
      have : (2 * l : ℝ) = 3 := by linarith
      have : (2 * l : ℕ) = 3 := by exact_mod_cast this
      omega
  refine ⟨by rw [vecMulD_distT]; congr 1; ring, ?_, ?_, ?_, gammaD_distT _,
    (lapBeltramiD_distT_sZStar _).1⟩
  · rw [diracD_distT hs]; congr 1 <;> ring_nf
  · rw [lapD_distT hs2]; congr 1 <;> ring_nf
  · rw [eulerD_distT hs]; congr 1; ring

/-! ## The spherical actions of Appendix 3 -/

/-- **[Bra24a, Appendix 3], `U₀ = ω`, spherical part** (`m ≥ 2`): `(ω∂_r)U₀ = 0`,
`(r⁻¹∂_ω)U₀ = −(m − 1)T_{−1}`, `∂_ωU₀ = −(m − 1)ˢT₀`, `r⁻²Δ*U₀ = −(m − 1)U_{−2}`, `∂_r²U₀ = 0`,
`r⁻¹∂_rU₀ = 0`, `DU₀ = 0`, `ZU₀ = 0`, `r⁻²Z*U₀ = 0`. -/
theorem distU_zero_spherical_operators (hm : 2 ≤ m) :
    (0 : CliffordDist m) ∈ radialDiracD (distU m 0) ∧
      -((m : ℂ) - 1) • distT m (-1) ∈ angularDiracD (distU m 0) ∧
      angularDerivD (distU m 0) = -((m : ℂ) - 1) • signumT m 0 ∧
      -((m : ℂ) - 1) • distU m (-2) ∈ lapBeltramiOverR2D (distU m 0) ∧
      (0 : CliffordDist m) ∈ radialSecondD (distU m 0) ∧
      (0 : CliffordDist m) ∈ radialFirstOverRD (distU m 0) ∧
      (0 : CliffordDist m) ∈ signumDiracD (distU m 0) ∧
      (0 : CliffordDist m) ∈ signumLapD (distU m 0) ∧
      (0 : CliffordDist m) ∈ zStarOverR2D (distU m 0) := by
  have hs : ∀ l : ℕ, (0 : ℂ) ≠ -(m : ℂ) - 2 * l + 1 := ClassicalAnalysis.ne_neg_sub_two_mul_add_of_re fun l h => by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ l := by positivity
    simp at h; linarith
  obtain ⟨h1, h2, -, h4⟩ := dirac_distU hs
  obtain ⟨h5, h6, h7, h8, -, -⟩ := lapParts_distU hs
  have h9 := (signumLapD_distU hs).2.2
  simp only [neg_zero, zero_smul, zero_sub, zero_mul] at h1 h2 h4 h5 h6 h7 h9
  exact ⟨h1, h2, angularDerivD_distU 0, h7, h5, h6, h4, h9, h8⟩

/-- **[Bra24a, Appendix 3], `T_{−m+2} = 1/r^{m−2}`, spherical part**:
`(ω∂_r)T_{−m+2} = −(m − 2)U_{−m+1}`, `(r⁻¹∂_ω)T_{−m+2} = 0`,
`∂_r²T_{−m+2} = (m − 2)(m − 1)T_{−m} − a_m(m − 2)δ`, `r⁻¹∂_rT_{−m+2} = −(m − 2)T_{−m}`,
`r⁻²Δ*T_{−m+2} = 0`, `DT_{−m+2} = U_{−m+1}`, `ZT_{−m+2} = −(m − 1)T_{−m} + a_mδ`,
`r⁻²Z*T_{−m+2} = −(m − 1)T_{−m} + (m − 1)a_mδ`. -/
theorem distT_two_sub_spherical_operators (hm : 0 < m) :
    -((m : ℂ) - 2) • distU m (1 - m) ∈ radialDiracD (distT m (2 - m)) ∧
      (0 : CliffordDist m) ∈ angularDiracD (distT m (2 - m)) ∧
      (((m : ℂ) - 2) * ((m : ℂ) - 1)) • distT m (-(m : ℂ)) -
          ((sphereArea m : ℝ) * ((m : ℂ) - 2)) • deltaD m ∈ radialSecondD (distT m (2 - m)) ∧
      -((m : ℂ) - 2) • distT m (-(m : ℂ)) ∈ radialFirstOverRD (distT m (2 - m)) ∧
      (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (2 - m)) ∧
      distU m (1 - m) ∈ signumDiracD (distT m (2 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • deltaD m ∈
        signumLapD (distT m (2 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) + (((m : ℂ) - 1) * (sphereArea m : ℝ)) • deltaD m ∈
        zStarOverR2D (distT m (2 - m)) := by
  obtain ⟨h1, h2, -, -⟩ := dirac_distT (ClassicalAnalysis.two_sub_ne_exceptional (m := m))
  obtain ⟨h3, -, -, h4, h5, h6⟩ := lapParts_distT_two_sub (m := m) 0
    (-((sphereArea m : ℝ) : ℂ) • 1)
  obtain ⟨h7, -, h8⟩ := signumLapD_distT_two_sub (m := m) hm
  rw [show (2 : ℂ) - m - 1 = 1 - m by ring] at h1
  rw [show rmulD (0 : ComplexClifford m) (deltaD m) = 0 by ext φ; simp, add_zero] at h4
  rw [rmulD_smul_one_eq_smul] at h6
  refine ⟨by convert h1 using 1; module, h2, by convert h3 using 2 <;> ring_nf, h4, h5, h7, h8,
    by convert h6 using 1; module⟩

/-- **[Bra24a, Appendix 3], `T_{−m+1} = 1/r^{m−1}`, spherical part**:
`(ω∂_r)T_{−m+1} = −(m − 1)U_{−m}`, `(r⁻¹∂_ω)T_{−m+1} = 0`, `∂_r²T_{−m+1} = (m − 1)mT_{−m−1}`,
`r⁻¹∂_rT_{−m+1} = −(m − 1)T_{−m−1}`, `r⁻²Δ*T_{−m+1} = 0`, `DT_{−m+1} = 0`, `ZT_{−m+1} = 0`,
`r⁻²Z*T_{−m+1} = −(m − 1)T_{−m−1}`. -/
theorem distT_one_sub_spherical_operators :
    -((m : ℂ) - 1) • distU m (-(m : ℂ)) ∈ radialDiracD (distT m (1 - m)) ∧
      (0 : CliffordDist m) ∈ angularDiracD (distT m (1 - m)) ∧
      (((m : ℂ) - 1) * m) • distT m (-(m : ℂ) - 1) ∈ radialSecondD (distT m (1 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ) - 1) ∈ radialFirstOverRD (distT m (1 - m)) ∧
      (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (1 - m)) ∧
      (0 : CliffordDist m) ∈ signumDiracD (distT m (1 - m)) ∧
      (0 : CliffordDist m) ∈ signumLapD (distT m (1 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ) - 1) ∈ zStarOverR2D (distT m (1 - m)) := by
  have hs : ∀ l : ℕ, (1 : ℂ) - m ≠ -(m : ℂ) - 2 * l := fun l h => by
    have h' := congrArg Complex.re h
    simp at h'
    have : (2 * l : ℝ) = -1 := by linarith
    have : (0 : ℝ) ≤ l := by positivity
    linarith
  have hs2 : ∀ l : ℕ, (1 : ℂ) - m ≠ -(m : ℂ) - 2 * l + 2 := fun l h => by
    have h' := congrArg Complex.re h
    simp at h'
    have : (2 * l : ℝ) = 1 := by linarith
    have : (2 * l : ℕ) = 1 := by exact_mod_cast this
    omega
  obtain ⟨h1, h2, -, h4⟩ := dirac_distT hs
  obtain ⟨h5, h6, h7, h8, -, -⟩ := lapParts_distT hs2
  have h9 := (signumLapD_distT hs2).2.2
  refine ⟨by convert h1 using 2 <;> ring_nf, h2, by convert h5 using 2 <;> ring_nf,
    by convert h6 using 2 <;> ring_nf, h7, by convert h4 using 1; ring_nf; simp, ?_,
    by convert h8 using 2; ring_nf⟩
  convert h9 using 1; ring_nf; simp

/-- **[Bra24a, Appendix 3], `U_{−m+1} = ω/r^{m−1}`, spherical part**:
`(ω∂_r)U_{−m+1} = (m − 1)T_{−m} − a_mδ`, `(r⁻¹∂_ω)U_{−m+1} = −(m − 1)T_{−m}`,
`r⁻²Δ*U_{−m+1} = −(m − 1)U_{−m−1}`, `∂_r²U_{−m+1} = (m − 1)mU_{−m−1} + ((2m − 1)/m)a_m∂δ`,
`r⁻¹∂_rU_{−m+1} = −(m − 1)U_{−m−1} − (1/m)a_m∂δ`, `DU_{−m+1} = (m − 1)T_{−m} − a_mδ`,
`ZU_{−m+1} = (m − 1)U_{−m−1} + a_m∂δ`, `r⁻²Z*U_{−m+1} = 0`. -/
theorem distU_one_sub_spherical_operators (hm : 0 < m) :
    ((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m ∈
        radialDiracD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ)) ∈ angularDiracD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) ∈ lapBeltramiOverR2D (distU m (1 - m)) ∧
      (((m : ℂ) - 1) * m) • distU m (-(m : ℂ) - 1) +
          (((2 * m - 1) / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        radialSecondD (distU m (1 - m)) ∧
      -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        radialFirstOverRD (distU m (1 - m)) ∧
      ((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m ∈
        signumDiracD (distU m (1 - m)) ∧
      ((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) + ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        signumLapD (distU m (1 - m)) ∧
      (0 : CliffordDist m) ∈ zStarOverR2D (distU m (1 - m)) := by
  have hc : rmulD (-((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m)) (deltaD m) =
      -((sphereArea m : ℝ) : ℂ) • deltaD m := rmulD_smul_one_eq_smul _ _
  have hz : rmulD (0 : ComplexClifford m) (deltaD m) = 0 := by ext φ; simp
  obtain ⟨h1, h2, -, h4, -⟩ := dirac_distU_signumT_one_sub hm
    (-((sphereArea m : ℝ) : ℂ) • 1) 0 (-((sphereArea m : ℝ) : ℂ) • 1)
  obtain ⟨h5, h6, h7, h8, -⟩ := lapParts_distU_one_sub hm
  have h9 := (signumLapD_distU_one_sub hm).2.2
  rw [hc] at h1 h4
  rw [hz, add_zero] at h2
  refine ⟨by convert h1 using 1; module, h2, h7, by convert h5 using 2; ring_nf, h6,
    by convert h4 using 1; module, h9, h8⟩

/-- **[Bra24a, Appendix 3], `T_{−m}`**: `ΔT_{−m} = 2mT_{−m−2} + ((m + 2)/2m)a_m∂²δ`, and the
spherical part: `(ω∂_r)T_{−m} = −mU_{−m−1} − (1/m)a_m∂δ`, `(r⁻¹∂_ω)T_{−m} = 0`,
`∂_r²T_{−m} = m(m + 1)T_{−m−2} + ((2m + 1)/2m)a_m∂²δ`, `r⁻¹∂_rT_{−m} = −mT_{−m−2} −
(1/2m)a_m∂²δ`, `r⁻²Δ*T_{−m} = 0`, `DT_{−m} = −U_{−m−1} − (1/m)a_m∂δ`,
`ZT_{−m} = (m + 1)T_{−m−2} + ((m + 2)/2m)a_m∂²δ`, `r⁻²Z*T_{−m} = −(m − 1)T_{−m−2}`. -/
theorem distT_neg_spherical_operators (hm : 0 < m) :
    lapD (distT m (-(m : ℂ))) = (2 * (m : ℂ)) • distT m (-(m : ℂ) - 2) +
        (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 ∧
      -(m : ℂ) • distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        radialDiracD (distT m (-(m : ℂ))) ∧
      (0 : CliffordDist m) ∈ angularDiracD (distT m (-(m : ℂ))) ∧
      ((m : ℂ) * (m + 1)) • distT m (-(m : ℂ) - 2) +
          (((2 * m + 1) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 ∈
        radialSecondD (distT m (-(m : ℂ))) ∧
      -(m : ℂ) • distT m (-(m : ℂ) - 2) - ((sphereArea m / (2 * m) : ℝ) : ℂ) • diracDeltaPow m 2 ∈
        radialFirstOverRD (distT m (-(m : ℂ))) ∧
      (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (-(m : ℂ))) ∧
      -distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        signumDiracD (distT m (-(m : ℂ))) ∧
      ((m : ℂ) + 1) • distT m (-(m : ℂ) - 2) +
          (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 ∈
        signumLapD (distT m (-(m : ℂ))) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ) - 2) ∈ zStarOverR2D (distT m (-(m : ℂ))) := by
  obtain ⟨h1, h2, -, h4⟩ := dirac_distT_neg hm
  obtain ⟨h5, h6, h7, h8, -⟩ := lapParts_distT_neg hm
  exact ⟨lapD_distT_neg hm, h1, h2, h5, h6, h7, h4, (signumLapD_distT_neg hm).2.2, h8⟩

/-- **[Bra24a, Appendix 3], `U_{−m} = Pv ω/r^m`, spherical part**: `(ω∂_r)U_{−m} = mT_{−m−1}`,
`(r⁻¹∂_ω)U_{−m} = −(m − 1)T_{−m−1}`, `r⁻²Δ*U_{−m} = −(m − 1)U_{−m−2}`,
`∂_r²U_{−m} = m(m + 1)U_{−m−2}`, `r⁻¹∂_rU_{−m} = −mU_{−m−2}`, `DU_{−m} = mT_{−m−1}`,
`ZU_{−m} = 2mU_{−m−2}`, `r⁻²Z*U_{−m} = 0`. -/
theorem distU_neg_spherical_operators :
    (m : ℂ) • distT m (-(m : ℂ) - 1) ∈ radialDiracD (distU m (-(m : ℂ))) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ) - 1) ∈ angularDiracD (distU m (-(m : ℂ))) ∧
      -((m : ℂ) - 1) • distU m (-(m : ℂ) - 2) ∈ lapBeltramiOverR2D (distU m (-(m : ℂ))) ∧
      ((m : ℂ) * (m + 1)) • distU m (-(m : ℂ) - 2) ∈ radialSecondD (distU m (-(m : ℂ))) ∧
      -(m : ℂ) • distU m (-(m : ℂ) - 2) ∈ radialFirstOverRD (distU m (-(m : ℂ))) ∧
      (m : ℂ) • distT m (-(m : ℂ) - 1) ∈ signumDiracD (distU m (-(m : ℂ))) ∧
      (2 * (m : ℂ)) • distU m (-(m : ℂ) - 2) ∈ signumLapD (distU m (-(m : ℂ))) ∧
      (0 : CliffordDist m) ∈ zStarOverR2D (distU m (-(m : ℂ))) := by
  have hs : ∀ l : ℕ, -(m : ℂ) ≠ -(m : ℂ) - 2 * l + 1 := fun l h => by
    have h' := congrArg Complex.re h
    simp at h'
    have : (2 * l : ℝ) = 1 := by linarith
    have : (2 * l : ℕ) = 1 := by exact_mod_cast this
    omega
  obtain ⟨h1, h2, -, h4⟩ := dirac_distU hs
  obtain ⟨h5, h6, h7, h8, -, -⟩ := lapParts_distU hs
  have h9 := (signumLapD_distU hs).2.2
  refine ⟨by convert h1 using 2; ring_nf, h2, h7, by convert h5 using 2; ring_nf, h6,
    by convert h4 using 2; ring_nf, by convert h9 using 2; ring_nf, h8⟩

/-- **[Bra24a, Appendix 3], `T_{−m−1} = Fp 1/r^{m+1}`, spherical part**:
`(ω∂_r)T_{−m−1} = −(m + 1)U_{−m−2}`, `(r⁻¹∂_ω)T_{−m−1} = 0`,
`∂_r²T_{−m−1} = (m + 1)(m + 2)T_{−m−3}`, `r⁻¹∂_rT_{−m−1} = −(m + 1)T_{−m−3}`,
`r⁻²Δ*T_{−m−1} = 0`, `DT_{−m−1} = −2U_{−m−2}`, `ZT_{−m−1} = 2(m + 2)T_{−m−3}`,
`r⁻²Z*T_{−m−1} = −(m − 1)T_{−m−3}`. -/
theorem distT_neg_sub_one_spherical_operators :
    -((m : ℂ) + 1) • distU m (-(m : ℂ) - 2) ∈ radialDiracD (distT m (-(m : ℂ) - 1)) ∧
      (0 : CliffordDist m) ∈ angularDiracD (distT m (-(m : ℂ) - 1)) ∧
      (((m : ℂ) + 1) * (m + 2)) • distT m (-(m : ℂ) - 3) ∈
        radialSecondD (distT m (-(m : ℂ) - 1)) ∧
      -((m : ℂ) + 1) • distT m (-(m : ℂ) - 3) ∈ radialFirstOverRD (distT m (-(m : ℂ) - 1)) ∧
      (0 : CliffordDist m) ∈ lapBeltramiOverR2D (distT m (-(m : ℂ) - 1)) ∧
      -(2 : ℂ) • distU m (-(m : ℂ) - 2) ∈ signumDiracD (distT m (-(m : ℂ) - 1)) ∧
      (2 * ((m : ℂ) + 2)) • distT m (-(m : ℂ) - 3) ∈ signumLapD (distT m (-(m : ℂ) - 1)) ∧
      -((m : ℂ) - 1) • distT m (-(m : ℂ) - 3) ∈ zStarOverR2D (distT m (-(m : ℂ) - 1)) := by
  have hs : ∀ l : ℕ, -(m : ℂ) - 1 ≠ -(m : ℂ) - 2 * l := fun l h => by
    have h' := congrArg Complex.re h
    simp at h'
    have : (2 * l : ℝ) = 1 := by linarith
    have : (2 * l : ℕ) = 1 := by exact_mod_cast this
    omega
  have hs2 : ∀ l : ℕ, -(m : ℂ) - 1 ≠ -(m : ℂ) - 2 * l + 2 := fun l h => by
    have h' := congrArg Complex.re h
    simp at h'
    have : (2 * l : ℝ) = 3 := by linarith
    have : (2 * l : ℕ) = 3 := by exact_mod_cast this
    omega
  obtain ⟨h1, h2, -, h4⟩ := dirac_distT hs
  obtain ⟨h5, h6, h7, h8, -, -⟩ := lapParts_distT hs2
  have h9 := (signumLapD_distT hs2).2.2
  refine ⟨by convert h1 using 2 <;> ring_nf, h2, by convert h5 using 2 <;> ring_nf,
    by convert h6 using 2 <;> ring_nf, h7, by convert h4 using 2 <;> ring_nf,
    by convert h9 using 2 <;> ring_nf, by convert h8 using 2; ring_nf⟩

/-- **[Bra24a, Appendix 3], `T_{−m}`**: `⟨T_{−m}, φ⟩ = lim_{ε→0+} (∫_{|x|>ε} φ/r^m + C₀φ(0) ln ε)`,
`C₀ = a_m` the residue constant of `T_λ` at `λ = −m` (`radialResidueCoeff m 0`). -/
theorem tendsto_integral_distT_neg (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    Tendsto (fun ε : ℝ => (∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * φ y) + radialResidueCoeff m 0 * φ 0 * Real.log ε)
      (𝓝[>] 0) (𝓝 (radialFamilyT m (-(m : ℂ)) φ).re) := by
  have h := tendsto_setIntegral_add_sum_log hm φ.contDiff φ.hasCompactSupport 0
  have hT := radialFamilyT_pole (m := m) φ.contDiff φ.hasCompactSupport 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, Finset.range_zero, Finset.sum_empty, add_zero,
    Function.iterate_zero, id] at h hT
  rw [hT, Complex.ofReal_re]
  simpa using h

/-- **[Bra24a, Appendix 3], `U_{−m} = Pv ω/r^m`**: `⟨U_{−m}, φ⟩ⱼ = lim_{R→∞} ∫_{|x|<R}
(ωⱼ/r^m)(φ(x) − φ(0))`, the principal value of `ωⱼ/r^m` ([BDS04, §6.2]). -/
theorem tendsto_integral_distU_neg_pv (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) (j : Fin m) :
    Tendsto (fun R : ℝ => ∫ y in {y : EuclideanPoint m | euclideanNorm y < R},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * (φ y - φ 0)))
      atTop (𝓝 (radialFamilyU m j (-(m : ℂ)) φ).re) := by
  have hs : ∀ l : ℕ, -(m : ℝ) ≠ -(m : ℝ) - 2 * l - 1 := fun l h => by
    have : (0 : ℝ) ≤ l := by positivity
    linarith
  have hU := radialFamilyU_ofReal (m := m) φ.contDiff φ.hasCompactSupport j hs
  push_cast at hU
  rw [hU, Complex.ofReal_re]
  exact tendsto_setIntegral_ball_coord_div_rpow_neg hm φ.contDiff φ.hasCompactSupport j

/-- **[Bra24a, Appendix 3], p. 119**: the kernel of the Hilbert–Dirac operator,
`∂(−(2/a_{m+1})Pv ω/r^m) = −(2/a_{m+1})Fp 1/r^{m+1}`, and `∂𝓗 = 𝓗∂`. -/
theorem diracD_hilbertDiracKernel :
    diracD (-((2 / sphereArea (m + 1) : ℝ) : ℂ) • distU m (-(m : ℂ))) =
        -((2 / sphereArea (m + 1) : ℝ) : ℂ) • distT m (-(m : ℂ) - 1) ∧
      rightDiracD (distU m (-(m : ℂ))) = diracD (distU m (-(m : ℂ))) :=
  ⟨by rw [map_smul, (distU_neg_operators (m := m)).2.1], rightDiracD_distU _⟩

/-- **[Bra24a, Appendix 3], p. 112**: `−(1/a_m)(1/(m − 2))(1/r^{m−2})` is the fundamental
solution of the Laplace operator (`m ≥ 3`). -/
theorem lapD_fundamentalSolution_distT (hm : 2 < m) :
    lapD (-((1 / (sphereArea m * (m - 2)) : ℝ) : ℂ) • distT m (2 - m)) = deltaD m := by
  have ha : ((sphereArea m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sphereArea_pos (by omega)).ne'
  have h2 : ((m : ℂ) - 2) ≠ 0 := fun h => by
    have : ((m : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by rw [Nat.cast_ofNat]; linear_combination h
    exact absurd (Nat.cast_injective this) (by omega)
  rw [map_smul, (distT_two_sub_operators (m := m)).2.2.1, smul_smul]
  convert one_smul ℂ (deltaD m) using 2
  push_cast
  field_simp

/-- **[Bra24a, Appendix 3], p. 114**: `−(1/a_m)ω/r^{m−1}` is the fundamental solution of the Dirac
operator. -/
theorem diracD_fundamentalSolution_distU (hm : 0 < m) :
    diracD (-((1 / sphereArea m : ℝ) : ℂ) • distU m (1 - m)) = deltaD m := by
  have ha : ((sphereArea m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sphereArea_pos hm).ne'
  rw [map_smul, diracD_distU_one_sub, smul_smul]
  convert one_smul ℂ (deltaD m) using 2
  push_cast
  field_simp

/-! ## `ln r` -/

variable (m) in
/-- **`ln r`** [Bra24a, §8.2, p. 27], the regular scalar distribution
`⟨ln r, φ⟩ = ∫ ln|y| φ(y) dV(y)` (`m ≥ 1`). -/
def logD (hm : 0 < m) : CliffordDist m := scalarD
  { toFun := fun φ => ((∫ y, Real.log (euclideanNorm y) * φ y : ℝ) : ℂ)
    map_add' := fun φ ψ => by
      rw [← Complex.ofReal_add, ← MeasureTheory.integral_add
        (integrable_log_euclideanNorm_mul hm φ.contDiff φ.hasCompactSupport)
        (integrable_log_euclideanNorm_mul hm ψ.contDiff ψ.hasCompactSupport)]
      simp [mul_add]
    map_smul' := fun c φ => by
      rw [RingHom.id_apply, Complex.real_smul, ← Complex.ofReal_mul,
        ← MeasureTheory.integral_const_mul]
      congr 2; funext y; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring }

theorem logD_apply (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    logD m hm φ = ((∫ y, Real.log (euclideanNorm y) * φ y : ℝ) : ℂ) • (1 : ComplexClifford m) :=
  rfl

/-- **`∂ ln r = U_{−1}`** [Bra24a, §8.2, p. 27]. -/
theorem diracD_logD (hm : 0 < m) : diracD (logD m hm) = distU m (-1) := by
  ext φ
  have hs : ∀ l : ℕ, (-1 : ℝ) ≠ -(m : ℝ) - 2 * l - 1 := fun l h => by
    have : (0 : ℝ) ≤ l := by positivity
    have : (0 : ℝ) < m := by exact_mod_cast hm
    linarith
  rw [diracD_apply, distU_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hU := radialFamilyU_ofReal (m := m) φ.contDiff φ.hasCompactSupport j hs
  push_cast at hU
  rw [hU, ← neg_integral_log_mul_coordDeriv φ.contDiff φ.hasCompactSupport j]
  simp only [lmulD_apply, coordDerivD_apply, logD_apply, coe_testCoordDeriv]
  rw [Complex.ofReal_neg, neg_smul, mul_neg, mul_smul_comm, mul_one]

/-- **`∂T₀ = 0`** [Bra24a, §8.2, p. 27]: `T₀ = 1`. -/
theorem diracD_distT_zero (hm : 0 < m) : diracD (distT m 0) = 0 := by
  have hs : ∀ l : ℕ, (0 : ℂ) ≠ -(m : ℂ) - 2 * l := fun l h => by
    have h' := congrArg Complex.re h
    have : (0 : ℝ) ≤ l := by positivity
    have : (0 : ℝ) < m := by exact_mod_cast hm
    simp at h'; linarith
  rw [diracD_distT hs, zero_smul]

end CliffordAnalysis
