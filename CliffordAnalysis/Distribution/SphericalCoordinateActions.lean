/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialDerivativeDeltaAgreement

/-!
# The spherical actions of [Bra18] on general distributions

[Bra18, §§4, 6–9]: the statements of the spherical co-ordinates approach that hold for every
distribution of a kind (radial, angular, signum-radial, homogeneous), beyond the ones the library has
from [Bra24a] and [Bra24c]. An action that is a class is stated as the membership of the value the
source gives.

* `diracD_mem_radialDiracD_of_isRadialD`, `zero_mem_angularDiracD_of_isRadialD` — **Case 1 of §4**:
  for a radial `T`, `(ω∂_r)T ∋ ∂T` and `(r⁻¹∂_ω)T ∋ 0`; `zero_mem_radialDiracD_of_eulerD_eq_zero`,
  `diracD_mem_angularDiracD_of_eulerD_eq_zero` — **Case 2**: for an angular `T` (`ET = 0`),
  `(ω∂_r)T ∋ 0` and `(r⁻¹∂_ω)T ∋ ∂T`;
* `neg_inv_smul_diracD_mem_divX` — **§4 (iv)**: `x⁻¹T ∋ −(1/k)∂T` for `T` radial and homogeneous
  of degree `k ≠ 0`;
* `vee_neg_diracD_mem_radialDerivD` — **Remark 5**: `∂_rT ∋ (−∂T)^∨` for a radial `T`;
* `neg_smul_mem_radialDiracD_of_isHomogeneousD`, `diracD_add_smul_mem_angularDiracD_of_isHomogeneousD`
  — **Corollary 1**: `(ω∂_r)T^{(k)} ∋ −kS`, `(r⁻¹∂_ω)T^{(k)} ∋ ∂T^{(k)} + kS` for `xS = T^{(k)}`;
* `signumPartner_gammaD_sq` — the signum-pair
  `(Γ² − 2(m − 1)Γ + (m − 1)², Γ²)` of §7;
* `angularDerivD_of_isSignumRadialD`, `sGamma_of_isSignumRadial` — **Proposition 8**: for a
  signum-radial `T`, `∂_ωT = (m − 1)ωT`, and `ΓˢU = (m − 1)ˢU` for a signum-radial ˢU;
* `zero_mem_signumPartnerSet_angularDiracD`, `angularDerivD_sOmega_of_isSignumRadial` —
  **Proposition 9**; `sDirac_mem_signumPartnerSet_radialDiracD` — **Corollary 3**: `DˢU = (ω∂_r)ˢU`;
* `sRadialMul_vee`, `sRadialMul_of_mem_radialDerivD`, `sRadialMul_angularDerivD`,
  `image_sOmega_radialDerivD`, `mem_radialSecondD_of_mem_sRadialDeriv` — **§8**: `r(ωT) = xT`,
  `r(∂_rT) = ET`, `r(∂_ωT) = xΓT`, `ω[∂_rT] = [(ω∂_r)T]`, `∂_r(∂_rT) ⊆ ∂_r²T`;
* `zStarD_deltaD`, `smul_diracDeltaPow_two_mem_signumDiracD`, `mem_dCoordD_deltaD` — **Examples 12,
  14, 25**: `Z*δ = −(m − 1)δ`, `D∂δ ∋ ½(m + 1)∂²δ`, `dⱼδ ∋ (1/m)∂δeⱼ + (m + 1)/m ∂ⱼδ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## §4: the radial and angular parts of the Dirac operator -/

/-- **[Bra18, §4, Case 1]**: for a radial `T`, `(ω∂_r)T ∋ ∂T`: `x∂T = −ET − ΓT = −ET`. -/
theorem diracD_mem_radialDiracD_of_isRadialD {T : CliffordDist m} (h : IsRadialD T) :
    diracD T ∈ radialDiracD T := by
  change vecMulD (diracD T) = -eulerD T
  rw [vecMulD_diracD, gammaD_eq_zero_of_isRadialD h, sub_zero]

/-- **[Bra18, §4, Case 1]**: for a radial `T`, `(r⁻¹∂_ω)T ∋ 0`. -/
theorem zero_mem_angularDiracD_of_isRadialD {T : CliffordDist m} (h : IsRadialD T) :
    (0 : CliffordDist m) ∈ angularDiracD T := by
  change vecMulD 0 = -gammaD T
  rw [map_zero, gammaD_eq_zero_of_isRadialD h, neg_zero]

/-- **[Bra18, §4, Case 2]**: for an angular `T`, `ET = 0`, `(ω∂_r)T ∋ 0`. -/
theorem zero_mem_radialDiracD_of_eulerD_eq_zero {T : CliffordDist m} (h : eulerD T = 0) :
    (0 : CliffordDist m) ∈ radialDiracD T := by
  change vecMulD 0 = -eulerD T
  rw [map_zero, h, neg_zero]

/-- **[Bra18, §4, Case 2]**: for an angular `T`, `ET = 0`, `(r⁻¹∂_ω)T ∋ ∂T`. -/
theorem diracD_mem_angularDiracD_of_eulerD_eq_zero {T : CliffordDist m} (h : eulerD T = 0) :
    diracD T ∈ angularDiracD T := by
  change vecMulD (diracD T) = -gammaD T
  rw [vecMulD_diracD, h, neg_zero, zero_sub]

/-- **[Bra18, §4 (iv)]**: for `T` radial and homogeneous of degree `k ≠ 0`,
`x⁻¹T ∋ −(1/k)∂T`: `x∂T = −ET − ΓT = −kT`. -/
theorem neg_inv_smul_diracD_mem_divX {T : CliffordDist m} (hR : IsRadialD T) {k : ℂ} (hk : k ≠ 0)
    (hh : IsHomogeneousD k T) : (-(1 / k)) • diracD T ∈ divX T := by
  change vecMulD ((-(1 / k)) • diracD T) = T
  rw [map_smul, vecMulD_diracD, gammaD_eq_zero_of_isRadialD hR, sub_zero,
    show eulerD T = k • T from hh, smul_neg, neg_smul, neg_neg, smul_smul, one_div,
    inv_mul_cancel₀ hk, one_smul]

/-- **[Bra18, Corollary 1]**: for `T` homogeneous of degree `k` and `xS = T`,
`(ω∂_r)T ∋ −kS`. -/
theorem neg_smul_mem_radialDiracD_of_isHomogeneousD {T S : CliffordDist m} {k : ℂ}
    (hh : IsHomogeneousD k T) (hS : S ∈ divX T) : (-k) • S ∈ radialDiracD T := by
  change vecMulD ((-k) • S) = -eulerD T
  rw [map_smul, show vecMulD S = T from hS, show eulerD T = k • T from hh, neg_smul]

/-- **[Bra18, Corollary 1]**: for `T` homogeneous of degree `k` and `xS = T`,
`(r⁻¹∂_ω)T ∋ ∂T + kS`. -/
theorem diracD_add_smul_mem_angularDiracD_of_isHomogeneousD {T S : CliffordDist m} {k : ℂ}
    (hh : IsHomogeneousD k T) (hS : S ∈ divX T) : diracD T + k • S ∈ angularDiracD T := by
  change vecMulD (diracD T + k • S) = -gammaD T
  rw [map_add, map_smul, vecMulD_diracD, show vecMulD S = T from hS,
    show eulerD T = k • T from hh]
  abel

/-- `rmulD c δ = rmulD c' δ` only for `c = c'`. -/
theorem rmulD_deltaD_inj {c c' : ComplexClifford m} :
    rmulD c (deltaD m) = rmulD c' (deltaD m) ↔ c = c' := by
  rw [← sub_eq_zero, ← rmulD_sub_left, rmulD_deltaD_eq_zero_iff, sub_eq_zero]

/-- **[Bra18, Example 3], the entanglement condition**: the representatives
`(m − 1)T_{−m} + δc₀ ∈ (ω∂_r)U_{1−m}` and `−(m − 1)T_{−m} + δc₁ ∈ (r⁻¹∂_ω)U_{1−m}` add up to
`∂U_{1−m} = −a_mδ` if and only if `c₀ + c₁ = −a_m`. -/
theorem entanglement_iff_distU_one_sub (c₀ c₁ : ComplexClifford m) :
    ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₀ (deltaD m) +
        (-((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₁ (deltaD m)) = diracD (distU m (1 - m)) ↔
      c₀ + c₁ = -((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  have h : ((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₀ (deltaD m) +
      (-((m : ℂ) - 1) • distT m (-(m : ℂ)) + rmulD c₁ (deltaD m)) = rmulD (c₀ + c₁) (deltaD m) := by
    rw [← rmulD_add_rmulD]; module
  have h' : diracD (distU m (1 - m)) =
      rmulD (-((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m)) (deltaD m) := by
    rw [diracD_distU_one_sub, rmulD_smul_deltaD]
    congr 1; ext φ; simp
  rw [h, h', rmulD_deltaD_inj]

/-! ## §6: the radial and angular derivatives -/

/-- **[Bra18, Remark 5]**: for a radial `T`, `∂_rT ∋ (−∂T)^∨`: `x(−∂T) = ET + ΓT = ET`. -/
theorem vee_neg_diracD_mem_radialDerivD {T : CliffordDist m} (h : IsRadialD T) :
    vee (-diracD T) ∈ radialDerivD T :=
  ⟨-diracD T, by
    change vecMulD (-diracD T) = eulerD T
    rw [map_neg, vecMulD_diracD, gammaD_eq_zero_of_isRadialD h, sub_zero, neg_neg], rfl⟩

/-- **[Bra18, §7]**: the signum-pair `(Γ² − 2(m − 1)Γ + (m − 1)², Γ²)`: the signum-partner of
`((m − 1) − Γ)² = Γ² − 2(m − 1)Γ + (m − 1)²` is `Γ` twice on signumdistributions. -/
theorem signumPartner_gammaD_sq :
    signumPartner (m := m) (gammaD ∘ₗ gammaD - (2 * ((m : ℂ) - 1)) • gammaD +
      (((m : ℂ) - 1) ^ 2) • LinearMap.id) = sGamma ∘ₗ sGamma := by
  refine LinearMap.ext fun S => ?_
  simp only [sGamma, LinearMap.comp_apply, signumPartner_apply, wedge_vee]
  congr 1
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_sub, map_smul]
  module

/-! ## §9: signum-radial (signum)distributions -/

/-- **[Bra18, Proposition 8 (i)]**: for a signum-radial `T`, `∂_ωT = (m − 1)ωT`. -/
theorem angularDerivD_of_isSignumRadialD {T : CliffordDist m} (h : IsSignumRadialD T) :
    angularDerivD T = ((m : ℂ) - 1) • vee T := by
  rw [angularDerivD, show gammaD T = ((m : ℂ) - 1) • T from h, map_smul]

/-- **[Bra18, Proposition 8 (ii)]**: for a signum-radial `ˢU` (its associated distribution radial),
`ΓˢU = (m − 1)ˢU`. -/
theorem sGamma_of_isSignumRadial {S : CliffordSignum m} (h : IsSignumRadial S) :
    sGamma S = ((m : ℂ) - 1) • S := by
  rw [sGamma, signumPartner_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    gammaD_eq_zero_of_isRadialD h, sub_zero, map_smul, vee_wedge]

/-- **[Bra18, Proposition 9]**: for a signum-radial `ˢU`,
`(−r⁻¹∂_ω + (m − 1)r⁻¹ω)ˢU ∋ 0`, the partner class of `r⁻¹∂_ω` on the radial `ˢU^∧`. -/
theorem zero_mem_signumPartnerSet_angularDiracD {S : CliffordSignum m} (h : IsSignumRadial S) :
    (0 : CliffordSignum m) ∈ signumPartnerSet angularDiracD S :=
  ⟨0, zero_mem_angularDiracD_of_isRadialD h, map_zero _⟩

/-- **[Bra18, Proposition 9]**: for a signum-radial `ˢU`, `∂_ωωˢU = 0`. -/
theorem angularDerivD_sOmega_of_isSignumRadial {S : CliffordSignum m} (h : IsSignumRadial S) :
    angularDerivD (sOmega S) = 0 := by
  rw [angularDerivD, sOmega, map_neg, gammaD_eq_zero_of_isRadialD h, neg_zero, map_zero]

/-- **[Bra18, Corollary 3]**: for a signum-radial `ˢU`, `DˢU = (ω∂_r)ˢU`. -/
theorem sDirac_mem_signumPartnerSet_radialDiracD {S : CliffordSignum m} (h : IsSignumRadial S) :
    sDirac S ∈ signumPartnerSet radialDiracD S :=
  ⟨diracD (wedge S), diracD_mem_radialDiracD_of_isRadialD h, rfl⟩

/-! ## §8: composite actions -/

/-- **[Bra18, §8.2]**: `r(ωT) = xT`. -/
theorem sRadialMul_vee (T : CliffordDist m) : sRadialMul (vee T) = vecMulD T := by
  rw [sRadialMul, wedge_vee]

/-- **[Bra18, §8.3]**: `r(∂_rT) = ET` for every member of `[∂_rT]`. -/
theorem sRadialMul_of_mem_radialDerivD {T : CliffordDist m} {S : CliffordSignum m}
    (hS : S ∈ radialDerivD T) : sRadialMul S = eulerD T := by
  obtain ⟨R, hR, rfl⟩ := hS
  rw [sRadialMul_vee]
  exact hR

/-- **[Bra18, §8.4]**: `r(∂_ωT) = xΓT`. -/
theorem sRadialMul_angularDerivD (T : CliffordDist m) :
    sRadialMul (angularDerivD T) = vecMulD (gammaD T) :=
  sRadialMul_vee _

/-- **[Bra18, §8.6]**: `ω[∂_rT] = [(ω∂_r)T]`. -/
theorem image_sOmega_radialDerivD (T : CliffordDist m) :
    sOmega '' radialDerivD T = radialDiracD T := by
  ext R
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    change vecMulD (sOmega (vee Q)) = -eulerD T
    rw [sOmega, wedge_vee, map_neg, show vecMulD Q = eulerD T from hQ]
  · intro hR
    refine ⟨vee (-R), ⟨-R, ?_, rfl⟩, ?_⟩
    · change vecMulD (-R) = eulerD T
      rw [map_neg, show vecMulD R = -eulerD T from hR, neg_neg]
    · rw [sOmega, wedge_vee, neg_neg]

/-- **[Bra18, §8.8]**: `∂_r(∂_rT) ⊆ ∂_r²T`: for `S ∈ [∂_rT]`, every member of `∂_rS` solves
`r²R = E(ET) − ET`, as `x(ER) = E(xR) − xR`. -/
theorem mem_radialSecondD_of_mem_sRadialDeriv {T : CliffordDist m} {S : CliffordSignum m}
    (hS : S ∈ radialDerivD T) {R : CliffordDist m} (hR : R ∈ sRadialDeriv S) :
    R ∈ radialSecondD T := by
  obtain ⟨Q, hQ, rfl⟩ := hS
  obtain ⟨P, hP, rfl⟩ := hR
  rw [wedge_vee] at hP
  change normSqMulD (-P) = eulerD (eulerD T) - eulerD T
  rw [map_neg, ← vecMulD_vecMulD, show vecMulD P = eulerD Q from hP, vecMulD_eulerD,
    show vecMulD Q = eulerD T from hQ]

/-! ## Examples 12 and 14 on `δ` -/

/-- **[Bra18, Example 12]**: `Z*δ = −(m − 1)δ`. -/
theorem zStarD_deltaD : zStarD (deltaD m) = -((m : ℂ) - 1) • deltaD m := by
  rw [zStarD_apply, gammaD_deltaD, map_zero, neg_zero, smul_zero, zero_add, zero_sub, neg_smul]

/-- **[Bra18, Example 14]**: `D∂δ ∋ ½(m + 1)∂²δ = −½(m + 1)Δδ`:
`x⁻¹(−E + Γ − (m − 1))∂δ = (m + 1)x⁻¹∂δ` and `x∂²δ = 2∂δ`. -/
theorem smul_diracDeltaPow_two_mem_signumDiracD :
    (((m : ℂ) + 1) / 2) • diracDeltaPow m 2 ∈ signumDiracD (diracDeltaPow m 1) := by
  change vecMulD ((((m : ℂ) + 1) / 2) • diracDeltaPow m 2) =
    -eulerD (diracDeltaPow m 1) + gammaD (diracDeltaPow m 1) - ((m : ℂ) - 1) • diracDeltaPow m 1
  have h2 := vecMulD_diracDeltaPow_even (m := m) 0
  have hΓ := gammaD_diracDeltaPow_odd (m := m) 0
  simp only [mul_zero, zero_add, CharP.cast_eq_zero] at h2 hΓ
  rw [map_smul, h2, eulerD_diracDeltaPow, hΓ, smul_smul]
  push_cast
  module

/-- **[Bra18, Example 25]**: `dⱼδ = (1/m)∂δeⱼ + (m + 1)/m ∂ⱼδ`, a member of the class `dⱼδ` of
Definition 16, through `x⁻¹(eⱼδ) ∋ (1/m)∂δeⱼ` and `r⁻²δ ∋ (1/2m)Δδ`, `xⱼΔδ = −2∂ⱼδ`. -/
theorem mem_dCoordD_deltaD (hm : 0 < m) (j : Fin m) :
    rmulD (cliffordE j) (((1 : ℂ) / m) • diracDeltaPow m 1) +
      (((m : ℂ) + 1) / m) • coordDerivD j (deltaD m) ∈ dCoordD j (deltaD m) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨rmulD (cliffordE j) (((1 : ℂ) / m) • diracDeltaPow m 1), ?_,
    ((1 : ℂ) / (2 * m)) • lapD (deltaD m), ?_, ?_⟩
  · change vecMulD _ = lmulD (cliffordE j) (deltaD m)
    rw [vecMulD_rmulD, map_smul, vecMulD_diracDeltaPow_one, smul_smul, one_div,
      inv_mul_cancel₀ hm', one_smul]
    ext φ; simp
  · rw [mem_divNormSq, map_smul, normSqMulD_lapD_deltaD, smul_smul,
      show (1 : ℂ) / (2 * m) * (2 * m) = 1 by field_simp, one_smul]
  · have hx : coordMulD j (lapD (deltaD m)) = -(2 : ℂ) • coordDerivD j (deltaD m) := by
      simpa using coordMulD_lapD_iterate_deltaD (m := m) j 0
    rw [LinearMap.map_smul (coordMulD j), hx, smul_smul]
    have hc : ((m : ℂ) + 1) / m = -(1 / (2 * m) * -2) + 1 := by field_simp; ring
    rw [hc]
    module

/-! ## The examples of [Bra18] on regular distributions -/

/-- **[Bra18, Example 4]**: `x⁻¹δ ∋ (1/m)∂δ`, `x∂δ = mδ`. -/
theorem smul_diracDeltaPow_one_mem_divX_deltaD (hm : 0 < m) :
    ((1 : ℂ) / m) • diracDeltaPow m 1 ∈ divX (deltaD m) := by
  change vecMulD _ = _
  rw [map_smul, vecMulD_diracDeltaPow_one, smul_smul, one_div,
    inv_mul_cancel₀ (by exact_mod_cast hm.ne'), one_smul]

/-- **[Bra18, Example 5]**: for `ω = U₀` (`m ≥ 2`): `Eω = 0`, so `(ω∂_r)ω ∋ 0`,
`(r⁻¹∂_ω)ω ∋ ∂ω = −(m − 1)/r`, and `x⁻¹ω ∋ 1/r`. -/
theorem spherical_actions_distU_zero (hm : 2 ≤ m) :
    eulerD (distU m 0) = 0 ∧ (0 : CliffordDist m) ∈ radialDiracD (distU m 0) ∧
      diracD (distU m 0) = -((m : ℂ) - 1) • distT m (-1) ∧
      diracD (distU m 0) ∈ angularDiracD (distU m 0) ∧ distT m (-1) ∈ divX (distU m 0) := by
  have hs : ∀ l : ℕ, (0 : ℂ) ≠ -(m : ℂ) - 2 * l + 1 := fun l h => by
    have : ((m + 2 * l : ℕ) : ℂ) = 1 := by push_cast; linear_combination h
    norm_cast at this; omega
  have hE : eulerD (distU m 0) = 0 := by rw [eulerD_distU hs, zero_smul]
  refine ⟨hE, zero_mem_radialDiracD_of_eulerD_eq_zero hE, ?_,
    diracD_mem_angularDiracD_of_eulerD_eq_zero hE, ?_⟩
  · rw [diracD_distU hs]; congr 1 <;> ring_nf
  · have h := distT_mem_divX_distU (m := m) 0
    rwa [zero_sub] at h

theorem one_ne_neg_sub_two_mul_add_one (hm : 0 < m) (l : ℕ) : (1 : ℂ) ≠ -(m : ℂ) - 2 * l + 1 :=
  fun h => by
    have : ((m + 2 * l : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
    norm_cast at this; omega

theorem vecMulD_distT_zero : vecMulD (distT m 0) = distU m 1 := by
  have h := distT_mem_divX_distU (m := m) 1
  rwa [sub_self] at h

/-- **[Bra18, Example 13]**: `∂(−x) = m`, with `ω∂_r(−x) ∋ 1`, `r⁻¹∂_ω(−x) ∋ m − 1`
(`x = U₁`, `1 = T₀`). -/
theorem spherical_actions_neg_distU_one (hm : 0 < m) :
    diracD (-distU m 1) = (m : ℂ) • distT m 0 ∧ distT m 0 ∈ radialDiracD (-distU m 1) ∧
      ((m : ℂ) - 1) • distT m 0 ∈ angularDiracD (-distU m 1) := by
  have hs := one_ne_neg_sub_two_mul_add_one hm
  refine ⟨?_, ?_, ?_⟩
  · rw [map_neg, diracD_distU hs]; simp
  · change vecMulD (distT m 0) = -eulerD (-distU m 1)
    rw [vecMulD_distT_zero, map_neg, neg_neg, eulerD_distU hs, one_smul]
  · change vecMulD (((m : ℂ) - 1) • distT m 0) = -gammaD (-distU m 1)
    rw [map_smul, vecMulD_distT_zero, map_neg, neg_neg, gammaD_distU]

/-- **[Bra18, Example 17]**: for `x = U₁`: `x⁻¹x ∋ 1`, `(ω∂_r)x ∋ −1`, `(r⁻¹∂_ω)x ∋ −m + 1`,
in agreement with `∂x = −m`. -/
theorem spherical_actions_distU_one (hm : 0 < m) :
    distT m 0 ∈ divX (distU m 1) ∧ -distT m 0 ∈ radialDiracD (distU m 1) ∧
      (-((m : ℂ) - 1)) • distT m 0 ∈ angularDiracD (distU m 1) ∧
      diracD (distU m 1) = -(m : ℂ) • distT m 0 := by
  have hs := one_ne_neg_sub_two_mul_add_one hm
  refine ⟨vecMulD_distT_zero, ?_, ?_, ?_⟩
  · change vecMulD (-distT m 0) = -eulerD (distU m 1)
    rw [map_neg, vecMulD_distT_zero, eulerD_distU hs, one_smul]
  · simpa using (neg_smul_distT_mem_angularDiracD_distU (m := m) 1)
  · rw [diracD_distU hs]; simp

/-- **[Bra18, Remark 2]**: for a radial `T`, `Δ*T = 0`, and representatives of `∂_r²T`,
`r⁻¹∂_rT` add up to `ΔT` up to the kernel of `r²`. -/
theorem lapBeltramiD_eq_zero_and_entanglement_of_isRadialD {T A B : CliffordDist m}
    (h : IsRadialD T) (hA : A ∈ radialSecondD T) (hB : B ∈ radialFirstOverRD T) :
    lapBeltramiD T = 0 ∧ normSqMulD (A + ((m : ℂ) - 1) • B) = normSqMulD (lapD T) := by
  have h0 : lapBeltramiD T = 0 := by
    rw [lapBeltramiD_apply, gammaD_eq_zero_of_isRadialD h, map_zero, smul_zero, sub_zero]
  refine ⟨h0, ?_⟩
  have h1 := normSqMulD_entanglement hA hB (C := 0) (by
    change normSqMulD 0 = lapBeltramiD T
    rw [map_zero, h0])
  rwa [add_zero] at h1

/-- **[Bra18, Corollary 2 (i)]**: `ω∂_ω = −Γ` and `∂_ωω = (1 − m) + Γ` keep a radial and a
signum-radial distribution so. -/
theorem isRadialD_isSignumRadialD_gammaD_angOmegaD {T : CliffordDist m} :
    (IsRadialD T → IsRadialD (-gammaD T) ∧ IsRadialD (angOmegaD T)) ∧
      (IsSignumRadialD T → IsSignumRadialD (-gammaD T) ∧ IsSignumRadialD (angOmegaD T)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := gammaD_eq_zero_of_isRadialD h
    rw [angOmegaD_apply, h0, neg_zero, zero_sub, ← neg_smul]
    exact ⟨fun j k => by simp, h.smul _⟩
  · have h' : gammaD T = ((m : ℂ) - 1) • T := h
    have hs : ∀ c : ℂ, IsSignumRadialD (c • T) := fun c => by
      change gammaD (c • T) = ((m : ℂ) - 1) • (c • T)
      rw [map_smul, h', smul_comm]
    rw [angOmegaD_apply, h', sub_self, ← neg_smul]
    exact ⟨hs _, by simpa using hs 0⟩

/-- **[Bra18, Corollary 2 (ii)]**: `∂_ω` turns a radial distribution into `0` and a signum-radial
one into the radial signumdistribution `(m − 1)ωT`. -/
theorem angularDerivD_of_isRadialD_isSignumRadialD {T : CliffordDist m} :
    (IsRadialD T → angularDerivD T = 0) ∧
      (IsSignumRadialD T → IsRadialSignum (angularDerivD T)) := by
  refine ⟨fun h => by rw [angularDerivD, gammaD_eq_zero_of_isRadialD h, map_zero], fun h => ?_⟩
  rw [angularDerivD_of_isSignumRadialD h]
  change gammaD (wedge (((m : ℂ) - 1) • vee T)) = ((m : ℂ) - 1) • wedge (((m : ℂ) - 1) • vee T)
  rw [map_smul, wedge_vee, map_smul, show gammaD T = ((m : ℂ) - 1) • T from h]

/-- **[Bra18, Remark 16]**: with a radial `S ∈ x⁻¹T`, `S` and `S + δ` are distinct radial members of
the class `S + δc`. -/
theorem radial_members_deltaCoset {S : CliffordDist m} (h : IsRadialD S) :
    S ∈ deltaCoset S ∧ S + rmulD 1 (deltaD m) ∈ deltaCoset S ∧ IsRadialD S ∧
      IsRadialD (S + rmulD 1 (deltaD m)) ∧ S ≠ S + rmulD 1 (deltaD m) := by
  refine ⟨⟨0, by rw [(rmulD_deltaD_eq_zero_iff 0).2 rfl, add_zero]⟩, ⟨1, rfl⟩, h, fun j k => ?_,
    fun he => ?_⟩
  · rw [map_add, h j k, isRadialD_rmulD_deltaD 1 j k, add_zero]
  · have := (rmulD_deltaD_eq_zero_iff (m := m) 1).1 (by
      have := congrArg (· - S) he
      simpa using this.symm)
    exact one_ne_zero this

end CliffordAnalysis
