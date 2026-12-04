/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordFourierTransform
public import CliffordAnalysis.CKSmooth.HermiteGenerating
public import CliffordAnalysis.Spherical.CliffordHermiteTransform
public import ClassicalAnalysis.SpecialFunctions.LaguerreKummerWeber

/-!
# The generalized Clifford–Hermite polynomials in Kummer form, and the steps of their Fourier spectrum

The forms of the generalized Clifford–Hermite polynomials and functions that [BDeSS09b, §2.4]
(pp. 15–20) uses and the library had not stated:

* `cliffordPolynomialRealize_cliffordHermite_two_mul_kummerM`,
  `cliffordPolynomialRealize_cliffordHermite_two_mul_add_one_kummerM` — **(2.12)**,
  `H_{2p,k}(x) P_k(x) = 2ᵖ Γ(p + m/2 + k)/Γ(m/2 + k) ₁F₁(−p; m/2 + k; |x|²/2) P_k(x)` and
  `H_{2p+1,k}(x) P_k(x) = 2ᵖ Γ(p + m/2 + k + 1)/Γ(m/2 + k + 1) ₁F₁(−p; m/2 + k + 1; |x|²/2) x P_k(x)`,
  from the Laguerre form (`cliffordPolynomialRealize_cliffordHermite_two_mul`) and
  `generalizedLaguerre_eval_eq_ascPochhammer_mul_kummerM`;
* `cliffordHermiteFunction_two_mul_kummerM`, `cliffordHermiteFunction_two_mul_add_one_kummerM` —
  the basis functions `e^{−|x|²/2} H_{s,k}(√2 x) P_k(√2 x)` as constant multiples of
  `₁F₁(−p; m/2 + k; |x|²) e^{−|x|²/2} P_k(x)` and `₁F₁(−p; m/2 + k + 1; |x|²) e^{−|x|²/2} x P_k(x)`;
* the steps of the proof of Proposition 2.7 (pp. 19–20), on `φ_s = e^{−|x|²/2} H_{s,k}(√2 x) P_k(√2 x)`
  (`cliffordHermiteFunction m s P`): `cliffordHermiteFunction_succ_eq_add` — the recurrence (2.14) after
  `x ↦ √2 x`, `φ_{s+1} = √2 x φ_s + C_{s,k} φ_{s−1}`; `unitaryFourier_cliffordHermiteFunction_succ` —
  its Fourier transform, `𝓕[φ_{s+1}] = √2 i ∂ 𝓕[φ_s] + C_{s,k} 𝓕[φ_{s−1}]`;
  `dirac_cliffordHermiteFunction` — `∂ φ_s = −x φ_s − √2 C_{s,k} φ_{s−1}`;
  `unitaryFourier_cliffordHermiteFunction_succ_of_mem` — the display after the induction hypothesis;
  `unitaryFourier_cliffordHermiteFunction_succ_eq_smul` — the final display.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis Real

namespace CliffordAnalysis

variable {m : ℕ}

/-- **(2.12), even degree**: `H_{2p,k}(x) P_k(x) = 2ᵖ Γ(p + m/2 + k)/Γ(m/2 + k)
₁F₁(−p; m/2 + k; |x|²/2) P_k(x)`, `m ≥ 1`. -/
theorem cliffordPolynomialRealize_cliffordHermite_two_mul_kummerM (hm : 0 < m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p) P) x =
      (2 ^ p * Gamma (p + m / 2 + k) / Gamma (m / 2 + k) *
        kummerM (-(p : ℝ)) (m / 2 + k) (euclideanNormSq x / 2)) • cliffordPolynomialRealize m P x := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hα : (-1 : ℝ) < k + m / 2 - 1 := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  have hb : (0 : ℝ) < m / 2 + k := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
  rw [cliffordPolynomialRealize_cliffordHermite_two_mul hP,
    generalizedLaguerre_eval_eq_ascPochhammer_mul_kummerM hα,
    show (k : ℝ) + m / 2 - 1 + 1 = m / 2 + k by ring, (ascPochhammer_eval_eq_Gamma_div hb p).2,
    show (m : ℝ) / 2 + k + p = p + m / 2 + k by ring]
  congr 1
  have hn0 : (p.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **(2.12), odd degree**: `H_{2p+1,k}(x) P_k(x) = 2ᵖ Γ(p + m/2 + k + 1)/Γ(m/2 + k + 1)
₁F₁(−p; m/2 + k + 1; |x|²/2) x P_k(x)`. -/
theorem cliffordPolynomialRealize_cliffordHermite_two_mul_add_one_kummerM {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * p + 1) P) x =
      (2 ^ p * Gamma (p + m / 2 + k + 1) / Gamma (m / 2 + k + 1) *
        kummerM (-(p : ℝ)) (m / 2 + k + 1) (euclideanNormSq x / 2)) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) x * cliffordPolynomialRealize m P x) := by
  have hα : (-1 : ℝ) < k + m / 2 := by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    linarith
  have hb : (0 : ℝ) < m / 2 + k + 1 := by linarith
  rw [cliffordPolynomialRealize_cliffordHermite_two_mul_add_one hP,
    generalizedLaguerre_eval_eq_ascPochhammer_mul_kummerM hα,
    show (k : ℝ) + m / 2 + 1 = m / 2 + k + 1 by ring, (ascPochhammer_eval_eq_Gamma_div hb p).2,
    show (m : ℝ) / 2 + k + 1 + p = p + m / 2 + k + 1 by ring]
  congr 1
  have hn0 : (p.factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **The even basis functions in Kummer form**: `e^{−|x|²/2} H_{2p,k}(√2 x) P_k(√2 x) =
2ᵖ Γ(p + m/2 + k)/Γ(m/2 + k) 2^{k/2} ₁F₁(−p; m/2 + k; |x|²) e^{−|x|²/2} P_k(x)`, `m ≥ 1`. -/
theorem cliffordHermiteFunction_two_mul_kummerM (hm : 0 < m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p) P x =
      (2 ^ p * Gamma (p + m / 2 + k) / Gamma (m / 2 + k) * √2 ^ k *
          kummerM (-(p : ℝ)) (m / 2 + k) (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
        cliffordC m (cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
  rw [cliffordHermiteFunction_apply,
    show (fun j => √2 * WithLp.ofLp x j) = (√2 : ℝ) • WithLp.ofLp x from rfl,
    cliffordPolynomialRealize_cliffordHermite_two_mul_kummerM hm hP,
    euclideanNormSq_sqrt_two_smul_ofLp,
    cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule P).1 hP).1,
    smul_smul, map_smul, smul_smul]
  congr 1
  ring

/-- **The odd basis functions in Kummer form**: `e^{−|x|²/2} H_{2p+1,k}(√2 x) P_k(√2 x) =
2ᵖ Γ(p + m/2 + k + 1)/Γ(m/2 + k + 1) 2^{(k+1)/2} ₁F₁(−p; m/2 + k + 1; |x|²) e^{−|x|²/2} x P_k(x)`. -/
theorem cliffordHermiteFunction_two_mul_add_one_kummerM {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    cliffordHermiteFunction m (2 * p + 1) P x =
      (2 ^ p * Gamma (p + m / 2 + k + 1) / Gamma (m / 2 + k + 1) * √2 ^ (k + 1) *
          kummerM (-(p : ℝ)) (m / 2 + k + 1) (‖x‖ ^ 2) * Real.exp (-‖x‖ ^ 2 / 2)) •
        cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) *
          cliffordPolynomialRealize m P (WithLp.ofLp x)) := by
  rw [cliffordHermiteFunction_apply,
    show (fun j => √2 * WithLp.ofLp x j) = (√2 : ℝ) • WithLp.ofLp x from rfl,
    cliffordPolynomialRealize_cliffordHermite_two_mul_add_one_kummerM hP,
    euclideanNormSq_sqrt_two_smul_ofLp,
    cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule P).1 hP).1,
    show CliffordAlgebra.ι (euclideanQuadraticForm m) ((√2 : ℝ) • WithLp.ofLp x) =
      (√2 : ℝ) • CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) from map_smul _ _ _,
    smul_mul_smul_comm, map_smul, smul_smul, map_smul, smul_smul]
  congr 1
  ring

/-! ### The steps of the proof of Proposition 2.7 -/

/-- **(2.14) after `x ↦ √2 x`**: `φ_{s+1} = √2 x φ_s + C_{s,k} φ_{s−1}`,
`φ_s = e^{−|x|²/2} H_{s,k}(√2 x) P_k(√2 x)`. -/
theorem cliffordHermiteFunction_succ_eq_add {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    cliffordHermiteFunction m (s + 1) P =
      (√2 : ℂ) • (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) +
        (positionPowerDiracConstant m k s : ℂ) • cliffordHermiteFunction m (s - 1) P := by
  have hc := dirac_sub_pos_cliffordHermiteFunction (m := m) s P
  have ha := dirac_add_pos_cliffordHermiteFunction hP hPm s
  rw [LinearMap.sub_apply] at hc
  rw [LinearMap.add_apply] at ha
  have hr0 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hrr : (√2 : ℂ) * √2 = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hd : (schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) =
      -(schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) -
        ((√2 : ℂ) * (positionPowerDiracConstant m k s : ℂ)) • cliffordHermiteFunction m (s - 1) P := by
    rw [← sub_eq_zero]
    have := sub_eq_zero.2 ha
    push_cast at this
    rw [← this]
    abel
  apply smul_right_injective _ hr0
  simp only
  rw [smul_add, smul_smul, hrr, smul_smul]
  have hc' : (√2 : ℂ) • cliffordHermiteFunction m (s + 1) P =
      (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) -
        (schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) := by
    rw [← neg_sub, hc, neg_neg]
  rw [hc', hd]
  module

/-- **The Fourier transform of the recurrence**: `𝓕[φ_{s+1}] = √2 i ∂ 𝓕[φ_s] + C_{s,k} 𝓕[φ_{s−1}]`. -/
theorem unitaryFourier_cliffordHermiteFunction_succ {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m (s + 1) P) =
      ((√2 : ℂ) * Complex.I) • (schwartzDiracWeyl m).dirac
          (unitaryFourier _ _ (cliffordHermiteFunction m s P)) +
        (positionPowerDiracConstant m k s : ℂ) •
          unitaryFourier _ _ (cliffordHermiteFunction m (s - 1) P) := by
  have hF := LinearMap.congr_fun (schwartzDiracWeylFourier m).F_pos (cliffordHermiteFunction m s P)
  simp only [mul_apply_eq_comp, LinearMap.smul_apply, schwartzDiracWeylFourier_F_apply] at hF
  rw [cliffordHermiteFunction_succ_eq_add hP hPm s, map_add, map_smul, map_smul, hF, smul_smul]

/-- **`∂ φ_s = −x φ_s − √2 C_{s,k} φ_{s−1}`** (Proposition 2.5 (ii) after `x ↦ √2 x`). -/
theorem dirac_cliffordHermiteFunction {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (s : ℕ) :
    (schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) =
      -(schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) -
        ((√2 : ℂ) * (positionPowerDiracConstant m k s : ℂ)) • cliffordHermiteFunction m (s - 1) P := by
  have ha := dirac_add_pos_cliffordHermiteFunction hP hPm s
  rw [LinearMap.add_apply] at ha
  rw [← sub_eq_zero]
  have := sub_eq_zero.2 ha
  push_cast at this
  rw [← this]
  abel

/-- **The display after the induction hypothesis**:
`𝓕[φ_{s+1}] = √2 i (−i)^{s+k} ∂ φ_s + C_{s,k} (−i)^{s−1+k} φ_{s−1}`. -/
theorem unitaryFourier_cliffordHermiteFunction_succ_of_mem (hm : 0 < m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m (s + 1) P) =
      ((√2 : ℂ) * Complex.I * (-Complex.I) ^ (s + k)) •
          (schwartzDiracWeyl m).dirac (cliffordHermiteFunction m s P) +
        ((positionPowerDiracConstant m k s : ℂ) * (-Complex.I) ^ (s - 1 + k)) •
          cliffordHermiteFunction m (s - 1) P := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  rw [unitaryFourier_cliffordHermiteFunction_succ hPh hPm, unitaryFourier_cliffordHermiteFunction_of_mem hm hP,
    unitaryFourier_cliffordHermiteFunction_of_mem hm hP, map_smul, smul_smul, smul_smul]

/-- **The final display of the proof of Proposition 2.7**:
`𝓕[φ_{s+1}] = (−i)^{s+1+k} (√2 x φ_s + C_{s,k} φ_{s−1}) = (−i)^{s+1+k} φ_{s+1}`. -/
theorem unitaryFourier_cliffordHermiteFunction_succ_eq_smul (hm : 0 < m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    unitaryFourier _ _ (cliffordHermiteFunction m (s + 1) P) =
        (-Complex.I) ^ (s + 1 + k) • ((√2 : ℂ) • (schwartzDiracWeyl m).pos (cliffordHermiteFunction m s P) +
          (positionPowerDiracConstant m k s : ℂ) • cliffordHermiteFunction m (s - 1) P) ∧
      unitaryFourier _ _ (cliffordHermiteFunction m (s + 1) P) =
        (-Complex.I) ^ (s + 1 + k) • cliffordHermiteFunction m (s + 1) P := by
  obtain ⟨hPh, hPm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  refine ⟨?_, unitaryFourier_cliffordHermiteFunction_of_mem hm hP⟩
  rw [unitaryFourier_cliffordHermiteFunction_of_mem hm hP, ← cliffordHermiteFunction_succ_eq_add hPh hPm]

end CliffordAnalysis
