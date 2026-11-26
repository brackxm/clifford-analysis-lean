/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.CliffordPowers

/-!
# `T_λ` and `U_λ` as meromorphic functions of `λ`: removable singularities and residues

[Bra24a, §8 (pp. 22–23), §10.3, Appendix 2]. With `μ = λ + m − 1`,
`⟨T_λ, φ⟩ = a_m⟨Fp r₊^μ, Σ⁰[φ]⟩` and `⟨U_λ, φ⟩ = a_m⟨Fp r₊^μ, Σ¹[φ]⟩`:

* `meromorphicAt_radialFamilyT`, `meromorphicAt_radialFamilyU` — `λ ↦ ⟨T_λ, φ⟩`,
  `λ ↦ ⟨U_λ, φ⟩ⱼ` are meromorphic on `ℂ`;
* `continuousAt_radialFamilyT_removable`, `continuousAt_radialFamilyU_removable` — the singular
  points `λ = −m − 2ℓ − 1` of `T_λ` and `λ = −m − 2ℓ` of `U_λ` are removable and the limit there is
  the monomial pseudofunction (`radialFamilyT_removable_eq`, `radialFamilyU_removable_eq`), the
  remark of §8, pp. 22–23;
* `tendsto_mul_radialFamilyT`, `residue_distT` — `Res_{λ=−m−2ℓ} T_λ = (−1)^ℓ (m + 2ℓ)/C(m, ℓ)
  a_m ∂^{2ℓ}δ`; `tendsto_mul_radialFamilyU`, `residue_distU` — `Res_{λ=−m−2ℓ−1} U_λ =
  (−1)^{ℓ+1} a_m/C(m, ℓ) ∂^{2ℓ+1}δ` (Appendix 2, pp. 108–109);
* §10.3, §10.4: the source claims that `(ix)^λ` (`m` odd) and `ˢ(ix)^λ` (`m` even) are entire
  functions of `λ`. At `λ₀ = −m − 2ℓ` the pole of `T_λ` is cancelled by the zero of the
  coefficient, so the singularity is removable, but the limit is not the defined value:
  `tendsto_ixPow_coeff_of_odd`, `tendsto_sIxPow_coeff_of_even` give the limits
  `−(iπ/2) Res T` and `(π/2) Res T` of the scalar coefficient, whose value at `λ₀` is `0`, and
  `ixPow_continuousAt_printed`, `sIxPow_continuousAt_printed` refute the continuity.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Distributions ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-! ## Meromorphy and the removable singularities -/

/-- **[Bra24a, Appendix 2]**: `λ ↦ ⟨T_λ, φ⟩` is meromorphic on `ℂ`. -/
theorem meromorphicAt_radialFamilyT (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (z : ℂ) :
    MeromorphicAt (fun s => radialFamilyT m s φ) z :=
  (meromorphicAt_finitePartComplex (contDiff_sphereIntegralRadial hφ)
    (hasCompactSupport_sphereIntegralRadial hcs) (z + m - 1)).comp_analyticAt
    (g := fun s : ℂ => s + m - 1) (by fun_prop)

/-- **[Bra24a, Appendix 2]**: `λ ↦ ⟨U_λ, φ⟩ⱼ` is meromorphic on `ℂ`. -/
theorem meromorphicAt_radialFamilyU (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m)
    (z : ℂ) : MeromorphicAt (fun s => radialFamilyU m j s φ) z :=
  (meromorphicAt_finitePartComplex (contDiff_sphereIntegralRadialCoord hφ j)
    (hasCompactSupport_sphereIntegralRadialCoord hcs j) (z + m - 1)).comp_analyticAt
    (g := fun s : ℂ => s + m - 1) (by fun_prop)

/-- **[Bra24a, §8, p. 22; Appendix 2]**: the singular points `λ = −m − 2ℓ − 1` of `T_λ` are
removable, `⟨T_λ, φ⟩ → ⟨T_{−m−2ℓ−1}, φ⟩`, since `Σ⁰[φ]` has vanishing odd derivatives at `0`. -/
theorem continuousAt_radialFamilyT_removable (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (l : ℕ) : ContinuousAt (fun s => radialFamilyT m s φ) (-(m : ℂ) - 2 * l - 1) := by
  have h := continuousAt_finitePartComplex_of_removable (contDiff_sphereIntegralRadial hφ)
    (hasCompactSupport_sphereIntegralRadial hcs) (n := 2 * l + 1)
    (iteratedDeriv_sphereIntegralRadial_zero_of_odd hφ ⟨l, rfl⟩)
  rw [show -((2 * l + 1 : ℕ) : ℂ) - 1 = -(m : ℂ) - 2 * l - 1 + m - 1 by push_cast; ring] at h
  exact h.comp (f := fun s : ℂ => s + m - 1) (by fun_prop)

/-- **[Bra24a, §8, p. 22]**: "remarkably, this limit is precisely `a_m⟨Fp r₊^{−2ℓ−2}, Σ⁰[φ]⟩`", the
monomial pseudofunction. -/
theorem radialFamilyT_removable_eq (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    radialFamilyT m (-(m : ℂ) - 2 * l - 1) φ =
      pseudofunction (2 * l + 2) (sphereIntegralRadial m φ) := by
  rw [radialFamilyT, show -(m : ℂ) - 2 * l - 1 + m - 1 = ((-((2 * l + 2 : ℕ) : ℝ) : ℝ) : ℂ) by
    push_cast; ring, finitePartComplex_ofReal (contDiff_sphereIntegralRadial hφ)
    (hasCompactSupport_sphereIntegralRadial hcs), finitePartPow_neg_natCast (by omega)]

/-- **[Bra24a, §8, p. 22; Appendix 2]**: the singular points `λ = −m − 2ℓ` of `U_λ` are removable,
`⟨U_λ, φ⟩ⱼ → ⟨U_{−m−2ℓ}, φ⟩ⱼ`, since `Σ¹[φ]` has vanishing even derivatives at `0`. -/
theorem continuousAt_radialFamilyU_removable (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) (l : ℕ) : ContinuousAt (fun s => radialFamilyU m j s φ) (-(m : ℂ) - 2 * l) := by
  have h := continuousAt_finitePartComplex_of_removable (contDiff_sphereIntegralRadialCoord hφ j)
    (hasCompactSupport_sphereIntegralRadialCoord hcs j) (n := 2 * l)
    (iteratedDeriv_sphereIntegralRadialCoord_zero_of_even j φ (even_two_mul l))
  rw [show -((2 * l : ℕ) : ℂ) - 1 = -(m : ℂ) - 2 * l + m - 1 by push_cast; ring] at h
  exact h.comp (f := fun s : ℂ => s + m - 1) (by fun_prop)

/-- **[Bra24a, §8, p. 22]**: the limit at `λ = −m − 2ℓ` is `a_m⟨Fp r₊^{−2ℓ−1}, Σ¹[φ]⟩`, the
monomial pseudofunction. -/
theorem radialFamilyU_removable_eq (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m)
    (l : ℕ) : radialFamilyU m j (-(m : ℂ) - 2 * l) φ =
      pseudofunction (2 * l + 1) (sphereIntegralRadialCoord m j φ) := by
  rw [radialFamilyU, show -(m : ℂ) - 2 * l + m - 1 = ((-((2 * l + 1 : ℕ) : ℝ) : ℝ) : ℂ) by
    push_cast; ring, finitePartComplex_ofReal (contDiff_sphereIntegralRadialCoord hφ j)
    (hasCompactSupport_sphereIntegralRadialCoord hcs j), finitePartPow_neg_natCast (by omega)]

/-! ## The residues -/

/-- **[Bra24a, Appendix 2, p. 108]**: `Res_{λ=−m−2ℓ}⟨T_λ, φ⟩ = (−1)^ℓ (m + 2ℓ)/C(m, ℓ) a_m
{∂^{2ℓ}φ}(0)`, i.e. `(λ + m + 2ℓ)⟨T_λ, φ⟩` tends to it as `λ → −m − 2ℓ`; here
`{∂^{2ℓ}φ}(0) = (−1)^ℓΔ^ℓφ(0)`. -/
theorem tendsto_mul_radialFamilyT (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (l : ℕ) :
    Tendsto (fun s => (s + m + 2 * l) * radialFamilyT m s φ) (𝓝[≠] (-(m : ℂ) - 2 * l))
      (𝓝 (((-1) ^ l * (m + 2 * l) / cmlCoeff m l * sphereArea m *
        ((-1) ^ l * (hessianTrace^[l] φ) 0) : ℝ) : ℂ)) := by
  have h := tendsto_mul_finitePartComplex (contDiff_sphereIntegralRadial hφ)
    (hasCompactSupport_sphereIntegralRadial hcs) (2 * l)
  rw [iteratedDeriv_two_mul_sphereIntegralRadial_div_factorial hm hφ,
    radialResidueCoeff_eq_cmlCoeff hm] at h
  have hshift := tendsto_add_const_nhdsNE ((m : ℂ) - 1) (-(m : ℂ) - 2 * l)
  rw [show -(m : ℂ) - 2 * l + (m - 1) = -((2 * l : ℕ) : ℂ) - 1 by push_cast; ring] at hshift
  have hsq : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  convert h.comp hshift using 2 with s
  · rw [Function.comp_apply, radialFamilyT, show (s : ℂ) + m - 1 = s + (m - 1) by ring]
    push_cast; ring
  · congr 1
    linear_combination ((m + 2 * l) / cmlCoeff m l * sphereArea m * (hessianTrace^[l] φ) 0) * hsq

/-- **[Bra24a, Appendix 2, p. 108]**: `Res_{λ=−m−2ℓ−1}⟨U_λ, φ⟩ = (−1)^{ℓ+1} a_m/C(m, ℓ)
{∂^{2ℓ+1}φ}(0)`, in coordinates: `(λ + m + 2ℓ + 1)⟨U_λ, φ⟩ⱼ` tends to it as `λ → −m − 2ℓ − 1`,
`{∂^{2ℓ+1}φ}ⱼ(0) = −(−1)^ℓ∂ⱼΔ^ℓφ(0)`. -/
theorem tendsto_mul_radialFamilyU (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) (l : ℕ) :
    Tendsto (fun s => (s + m + 2 * l + 1) * radialFamilyU m j s φ)
      (𝓝[≠] (-(m : ℂ) - 2 * l - 1))
      (𝓝 (((-1) ^ (l + 1) / cmlCoeff m l * sphereArea m *
        (-(-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) : ℝ) : ℂ)) := by
  have h := tendsto_mul_finitePartComplex (contDiff_sphereIntegralRadialCoord hφ j)
    (hasCompactSupport_sphereIntegralRadialCoord hcs j) (2 * l + 1)
  rw [iteratedDeriv_two_mul_add_one_sphereIntegralRadialCoord_div_factorial hm hφ] at h
  have hshift := tendsto_add_const_nhdsNE ((m : ℂ) - 1) (-(m : ℂ) - 2 * l - 1)
  rw [show -(m : ℂ) - 2 * l - 1 + (m - 1) = -((2 * l + 1 : ℕ) : ℂ) - 1 by push_cast; ring]
    at hshift
  have h2 := two_mul_succ_radialResidueCoeff hm l
  convert h.comp hshift using 2 with s
  · rw [Function.comp_apply, radialFamilyU, show (s : ℂ) + m - 1 = s + (m - 1) by ring]
    push_cast; ring
  · congr 1
    linear_combination (-(-1) ^ (l + 1) * (-(-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0)) * h2

/-- **[Bra24a, Appendix 2, p. 108]**: `Res_{λ=−m−2ℓ} T_λ = (−1)^ℓ (m + 2ℓ)/C(m, ℓ) a_m ∂^{2ℓ}δ`:
for every test function the residue of `⟨T_λ, φ⟩` exists and is `⟨(−1)^ℓ (m + 2ℓ)/C(m, ℓ) a_m
∂^{2ℓ}δ, φ⟩`. -/
theorem residue_distT (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    ∃ z : ℂ, Tendsto (fun s => (s + m + 2 * l) * radialFamilyT m s φ)
        (𝓝[≠] (-(m : ℂ) - 2 * l)) (𝓝 z) ∧
      z • (1 : ComplexClifford m) = (((-1) ^ l * (m + 2 * l) / cmlCoeff m l * sphereArea m : ℝ) :
        ℂ) • diracDeltaPow m (2 * l) φ := by
  refine ⟨_, tendsto_mul_radialFamilyT hm φ.contDiff φ.hasCompactSupport l, ?_⟩
  rw [diracDeltaPow_even_apply, smul_smul]
  congr 1
  push_cast; ring

/-- **[Bra24a, Appendix 2, p. 109]**: `Res_{λ=−m−2ℓ−1} U_λ = (−1)^{ℓ+1} a_m/C(m, ℓ) ∂^{2ℓ+1}δ`:
for every test function the residues of the coordinates `⟨U_λ, φ⟩ⱼ` exist and assemble to
`⟨(−1)^{ℓ+1} a_m/C(m, ℓ) ∂^{2ℓ+1}δ, φ⟩`. -/
theorem residue_distU (hm : 0 < m) (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    ∃ z : Fin m → ℂ, (∀ j, Tendsto (fun s => (s + m + 2 * l + 1) * radialFamilyU m j s φ)
        (𝓝[≠] (-(m : ℂ) - 2 * l - 1)) (𝓝 (z j))) ∧
      ∑ j, z j • cliffordE j = (((-1) ^ (l + 1) / cmlCoeff m l * sphereArea m : ℝ) : ℂ) •
        diracDeltaPow m (2 * l + 1) φ := by
  refine ⟨_, fun j => tendsto_mul_radialFamilyU hm φ.contDiff φ.hasCompactSupport j l, ?_⟩
  rw [diracDeltaPow_odd_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]
  congr 1
  push_cast; ring

/-! ## §§10.3–10.4: `(ix)^λ` and `ˢ(ix)^λ` are not entire -/

/-- **[Bra24a, §10.3]**, `m` odd, corrected: at `λ₀ = −m − 2ℓ` the singularity of `(ix)^λ` is
removable, but `(ix)^λ → iU_{λ₀} − (iπ/2)(m + 2ℓ)/C(m, ℓ) a_m Δ^ℓδ`, not `(ix)^{λ₀} = iU_{λ₀}`: the
coefficient `½(1 + e^{iπλ})⟨T_λ, φ⟩` tends to `−(iπ/2) Res_{λ₀}⟨T_λ, φ⟩`, the coefficients
`i½(1 − e^{iπλ})⟨U_λ, φ⟩ⱼ` to `i⟨U_{λ₀}, φ⟩ⱼ`. -/
theorem tendsto_ixPow_coeff_of_odd (hm : Odd m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) :
    Tendsto (fun s => (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * radialFamilyT m s φ)
        (𝓝[≠] (-(m : ℂ) - 2 * l))
        (𝓝 (-(Real.pi * Complex.I / 2) *
          (((m + 2 * l) / cmlCoeff m l * sphereArea m * (hessianTrace^[l] φ) 0 : ℝ) : ℂ))) ∧
      ∀ j, Tendsto (fun s => Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) *
          radialFamilyU m j s φ) (𝓝[≠] (-(m : ℂ) - 2 * l))
        (𝓝 (Complex.I * radialFamilyU m j (-(m : ℂ) - 2 * l) φ)) := by
  have he : Complex.exp (Real.pi * Complex.I * (-(m : ℂ) - 2 * l)) = -1 :=
    ClassicalAnalysis.exp_pi_mul_I_of_odd (odd_neg_sub_two_mul (l := l) hm) (by push_cast; ring)
  refine ⟨?_, fun j => ?_⟩
  · have h := ClassicalAnalysis.tendsto_mul_of_hasDerivAt_of_eq_zero (F := fun s => radialFamilyT m s φ)
      (((ClassicalAnalysis.hasDerivAt_cexp_pi_mul_I _).const_add 1).div_const 2) (by simp only [he]; norm_num)
      ((tendsto_mul_radialFamilyT hm.pos hφ hcs l).congr fun s => by ring)
    have hsq : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
    convert h using 2
    rw [he]
    push_cast
    linear_combination (Real.pi * Complex.I / 2 * ((m + 2 * l) / cmlCoeff m l * sphereArea m *
      (hessianTrace^[l] φ) 0)) * hsq
  · have hc : ContinuousAt (fun s : ℂ => Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) /
        2)) (-(m : ℂ) - 2 * l) := by fun_prop
    have h := (hc.mul (continuousAt_radialFamilyU_removable hφ hcs j l)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {-(m : ℂ) - 2 * l}ᶜ))
    convert h using 2
    simp only [Pi.mul_apply, he]
    ring

/-- **[Bra24a, §10.3]** (misprint, D25), `m` odd: "`(ix)^λ` is an entire function of `λ ∈ ℂ`
showing no singularities" fails: the scalar coefficient `½(1 + e^{iπλ})⟨T_λ, φ⟩` of `(ix)^λ` is not
continuous at `λ₀ = −m − 2ℓ` (witness `ℓ = 0` and the bump `φ`, `φ(0) = 1`); see
`tendsto_ixPow_coeff_of_odd`. -/
theorem ixPow_continuousAt_printed (hm : Odd m) :
    ¬ ∀ (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)), ContinuousAt
      (fun s => (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * radialFamilyT m s φ)
      (-(m : ℂ) - 2 * l) := by
  intro h
  have hm0 := hm.pos
  have h1 := (h 0 (originBumpTest m)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {-(m : ℂ) - 2 * ((0 : ℕ) : ℂ)}ᶜ))
  have h2 := (tendsto_ixPow_coeff_of_odd hm (originBumpTest m).contDiff
    (originBumpTest m).hasCompactSupport 0).1
  have he : Complex.exp (Real.pi * Complex.I * (-(m : ℂ) - 2 * ((0 : ℕ) : ℂ))) = -1 :=
    ClassicalAnalysis.exp_pi_mul_I_of_odd (odd_neg_sub_two_mul (l := 0) hm) (by push_cast; ring)
  have h3 := tendsto_nhds_unique h1 h2
  rw [he, add_neg_cancel, zero_div, zero_mul, Function.iterate_zero, id,
    show (originBumpTest m : EuclideanPoint m → ℝ) 0 = 1 from originBumpTest_zero,
    cmlCoeff_zero hm0] at h3
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hA := (sphereArea_pos hm0).ne'
  simp [hm', hA, Real.pi_ne_zero, Complex.I_ne_zero] at h3

/-- **[Bra24a, §10.4]**, `m` even, corrected: at `λ₀ = −m − 2ℓ` the singularity of `ˢ(ix)^λ` is
removable, but the limit is not `ˢ(ix)^{λ₀} = ˢT_{λ₀}`: the coefficient `i½(1 − e^{iπλ})⟨T_λ, φ⟩` of
`ˢU_λ` (its pairing being `−⟨T_λ, φ⟩`) tends to `(π/2) Res_{λ₀}⟨T_λ, φ⟩`, and the coefficients
`½(1 + e^{iπλ})⟨U_λ, φ⟩ⱼ` of `ˢT_λ` to `⟨U_{λ₀}, φ⟩ⱼ`. -/
theorem tendsto_sIxPow_coeff_of_even (hm : Even m) (hm0 : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) :
    Tendsto (fun s => Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) *
          radialFamilyT m s φ) (𝓝[≠] (-(m : ℂ) - 2 * l))
        (𝓝 ((Real.pi / 2 : ℂ) *
          (((m + 2 * l) / cmlCoeff m l * sphereArea m * (hessianTrace^[l] φ) 0 : ℝ) : ℂ))) ∧
      ∀ j, Tendsto (fun s => (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 *
          radialFamilyU m j s φ) (𝓝[≠] (-(m : ℂ) - 2 * l))
        (𝓝 (radialFamilyU m j (-(m : ℂ) - 2 * l) φ)) := by
  have he : Complex.exp (Real.pi * Complex.I * (-(m : ℂ) - 2 * l)) = 1 :=
    ClassicalAnalysis.exp_pi_mul_I_of_even (even_neg_sub_two_mul (l := l) hm) (by push_cast; ring)
  refine ⟨?_, fun j => ?_⟩
  · have h := ClassicalAnalysis.tendsto_mul_of_hasDerivAt_of_eq_zero (F := fun s => radialFamilyT m s φ)
      ((((ClassicalAnalysis.hasDerivAt_cexp_pi_mul_I _).const_sub 1).div_const 2).const_mul Complex.I)
      (by simp only [he]; norm_num)
      ((tendsto_mul_radialFamilyT hm0 hφ hcs l).congr fun s => by ring)
    have hsq : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
    convert h using 2
    rw [he]
    push_cast
    linear_combination (Real.pi / 2 * ((m + 2 * l) / cmlCoeff m l * sphereArea m *
      (hessianTrace^[l] φ) 0) * (-1) ^ l * (-1) ^ l) * Complex.I_sq - (Real.pi / 2 *
      ((m + 2 * l) / cmlCoeff m l * sphereArea m * (hessianTrace^[l] φ) 0)) * hsq
  · have hc : ContinuousAt (fun s : ℂ => (1 + Complex.exp (Real.pi * Complex.I * s)) / 2)
        (-(m : ℂ) - 2 * l) := by fun_prop
    have h := (hc.mul (continuousAt_radialFamilyU_removable hφ hcs j l)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {-(m : ℂ) - 2 * l}ᶜ))
    convert h using 2
    simp only [Pi.mul_apply, he]
    ring

/-- **[Bra24a, §10.4]** (misprint, D25), `m` even: "`ˢ(ix)^λ` is an entire function of `λ ∈ ℂ`"
fails: the coefficient `i½(1 − e^{iπλ})⟨T_λ, φ⟩` of `ˢ(ix)^λ` is not continuous at
`λ₀ = −m − 2ℓ` (witness `ℓ = 0` and the bump); see `tendsto_sIxPow_coeff_of_even`. -/
theorem sIxPow_continuousAt_printed (hm : Even m) (hm0 : 0 < m) :
    ¬ ∀ (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)), ContinuousAt
      (fun s => Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) *
        radialFamilyT m s φ) (-(m : ℂ) - 2 * l) := by
  intro h
  have h1 := (h 0 (originBumpTest m)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := {-(m : ℂ) - 2 * ((0 : ℕ) : ℂ)}ᶜ))
  have h2 := (tendsto_sIxPow_coeff_of_even hm hm0 (originBumpTest m).contDiff
    (originBumpTest m).hasCompactSupport 0).1
  have he : Complex.exp (Real.pi * Complex.I * (-(m : ℂ) - 2 * ((0 : ℕ) : ℂ))) = 1 :=
    ClassicalAnalysis.exp_pi_mul_I_of_even (even_neg_sub_two_mul (l := 0) hm) (by push_cast; ring)
  have h3 := tendsto_nhds_unique h1 h2
  rw [he, sub_self, zero_div, mul_zero, zero_mul, Function.iterate_zero, id,
    show (originBumpTest m : EuclideanPoint m → ℝ) 0 = 1 from originBumpTest_zero,
    cmlCoeff_zero hm0] at h3
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hA := (sphereArea_pos hm0).ne'
  simp [hm', hA, Real.pi_ne_zero] at h3

end CliffordAnalysis
