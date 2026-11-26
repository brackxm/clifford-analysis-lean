/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DeltaSignumCalculus

/-!
# Quotients of the delta distribution by powers of `r`

[Bra24c, §18]. The quotients by `r` and its powers are cross operations: `r^{−2k}` is cartesian,
`r^{−2k} = (−1)ᵏx^{−2k}` (`divNormSqPow`), while `r^{−2k−1} = ω(−1)ᵏx^{−2k−1}` maps distributions to
signumdistributions (`radialDivOddPowD`) and signumdistributions to distributions
(`sRadialDivOddPow`); `sDivNormSqPow` is `r^{−2k}` on signumdistributions. On `∂ⁿδ`, `∂_r^{2k}δ`,
`ω∂_r^{2k+1}δ` and `∂_r^{2k+1}δ` every class has a member that is a multiple of a member of the two
sequences of §19, `(m + 2l − 1)!/(m + 2l + 2k)!` and the like appearing as
`1/(m + 2l)(m + 2l + 1)⋯` (`ClassicalAnalysis.prod_range_two_mul_eq`, `ClassicalAnalysis.factorial_add_eq (R := ℂ)`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Products -/

/-- `(m + 2l + j − 1)!/(m + 2l − 1)! = (m + 2l)(m + 2l + 1)⋯(m + 2l + j − 1)`. -/
theorem factorial_ratio_eq (hm : 0 < m) (l j : ℕ) :
    ((m + 2 * l + j - 1).factorial : ℂ) / (m + 2 * l - 1).factorial =
      ∏ i ∈ Finset.range j, ((m : ℂ) + 2 * l + i) := by
  have h := ClassicalAnalysis.factorial_add_eq (R := ℂ) (m + 2 * l - 1) j
  rw [show m + 2 * l - 1 + j = m + 2 * l + j - 1 by omega] at h
  rw [h]
  have : ((m + 2 * l - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [mul_div_cancel_left₀ _ this]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.cast_sub (by omega)]; push_cast; ring

theorem radialCoeff_add (l k : ℕ) :
    radialCoeff m (l + k) = radialCoeff m l * ((∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i + 1)) /
      (2 ^ k * ∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, radialCoeff_succ, ih, Finset.prod_range_succ, Finset.prod_range_succ,
      pow_succ]
    have : ∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : l + 1 + i ≠ 0)
    have : ((l : ℂ) + 1 + k) ≠ 0 := by exact_mod_cast (by omega : l + 1 + k ≠ 0)
    rw [show (2 * ((l + k : ℕ) : ℂ) + 2) = 2 * ((l : ℂ) + 1 + k) by push_cast; ring]
    push_cast; field_simp; ring

/-! ## The classes -/

/-- **`r^{−2k}T`**: the solutions `S` of `r^{2k}S = T`. -/
def divNormSqPow (k : ℕ) (T : CliffordDist m) : Set (CliffordDist m) :=
  {S | normSqMulD^[k] S = T}

theorem mem_divNormSqPow_iff {k : ℕ} {S T : CliffordDist m} :
    S ∈ divNormSqPow k T ↔ S ∈ divXPow (2 * k) (((-1 : ℂ) ^ k) • T) := by
  rw [divNormSqPow, divXPow, Set.mem_ofPred_eq, Set.mem_ofPred_eq, normSqMulD_iterate_eq]
  constructor <;> intro h
  · rw [← h, smul_smul, ← mul_pow]; simp
  · rw [h, smul_smul, ← mul_pow]; simp

/-- **`r^{−2k−1}T = (−1)ᵏ[x^{−2k−1}T]^∨`**, a class of signumdistributions. -/
def radialDivOddPowD (k : ℕ) (T : CliffordDist m) : Set (CliffordSignum m) :=
  vee '' divXPow (2 * k + 1) (((-1 : ℂ) ^ k) • T)

/-- **`r^{−2k}ˢU`**, the partner of `r^{−2k}` on signumdistributions. -/
def sDivNormSqPow (k : ℕ) (S : CliffordSignum m) : Set (CliffordSignum m) :=
  vee '' divNormSqPow k (wedge S)

/-- **`r^{−2k−1}ˢU`**, a class of distributions. -/
def sRadialDivOddPow (k : ℕ) (S : CliffordSignum m) : Set (CliffordDist m) :=
  (fun R => -R) '' divXPow (2 * k + 1) (((-1 : ℂ) ^ k) • wedge S)

/-! ## §18: `r⁻¹δ` and `r^{−n}δ` -/

/-- **`r⁻¹δ = (1/m)ω∂δ`** [Bra24c, Definition 21]. -/
theorem smul_omegaD_mem_radialDivD_deltaD (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ radialDivD (deltaD m) := by
  refine ⟨((1 : ℂ) / m) • diracDeltaPow m 1, ?_, by rw [omegaD, vee_smul]⟩
  have h := mem_divXPow_diracDeltaPow (m := m) hm 1 0
  simpa [deltaMulCoeff, divXPow_one, diracDeltaPow_zero] using h

/-- **`x⁻¹(ωδ) = r⁻¹δ = (1/m)ω∂δ`** [Bra24c, Definition 21]. -/
theorem smul_omegaD_mem_sDivX_omegaD_deltaD (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ sDivX (omegaD (deltaD m)) := by
  obtain ⟨R, hR, h⟩ := smul_omegaD_mem_radialDivD_deltaD (m := m) hm
  exact ⟨R, by rwa [omegaD, wedge_vee], h⟩

/-- **`r^{−2k−1}δ = (−1)ᵏ/C(m, k) ω∂^{2k+1}δ`** [Bra24c, Definition 22]. -/
theorem smul_omegaD_mem_radialDivOddPowD_deltaD (hm : 0 < m) (k : ℕ) :
    (((-1 : ℂ) ^ k) / (cmlCoeff m k : ℂ)) • omegaD (diracDeltaPow m (2 * k + 1)) ∈
      radialDivOddPowD k (deltaD m) := by
  refine ⟨(((-1 : ℂ) ^ k) / (cmlCoeff m k : ℂ)) • diracDeltaPow m (2 * k + 1), ?_,
    by rw [omegaD, vee_smul]⟩
  have hc : ((cmlCoeff m k : ℝ) : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm k
  rw [divXPow, Set.mem_ofPred_eq, linearMap_iterate_smul,
    vecMulD_iterate_diracDeltaPow_odd_self hm, smul_smul, div_mul_cancel₀ _ hc]

/-- **`r^{−2k−1}δ = −(m − 1)!/(m + 2k)! ∂_r^{2k+1}δ`** [Bra24c, Definition 22]. -/
theorem omegaD_diracDeltaPow_odd_eq_radialOddPowDelta (hm : 0 < m) (k : ℕ) :
    (((-1 : ℂ) ^ k) / (cmlCoeff m k : ℂ)) • omegaD (diracDeltaPow m (2 * k + 1)) =
      -(((m - 1).factorial : ℂ) / (m + 2 * k).factorial) • radialOddPowDelta m k := by
  rw [radialOddPowDelta, omegaRadialOddPowDelta_eq, omegaD, omegaD, vee_smul]
  simp only [smul_smul, ← neg_smul]
  congr 1
  have hr := factorial_ratio_eq (m := m) hm 0 (2 * k + 1)
  simp only [mul_zero, add_zero, show m + (2 * k + 1) - 1 = m + 2 * k by omega,
    CharP.cast_eq_zero] at hr
  have h1 : ((m - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h2 : ((m + 2 * k).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * i ≠ 0)
  have hq : ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * i + 1 ≠ 0)
  rw [div_eq_iff h1, ClassicalAnalysis.prod_range_two_mul_add_one_eq] at hr
  rw [cmlCoeff_eq_prod hm, hr]
  unfold radialCoeff
  push_cast
  field_simp

/-- **`r^{−2k}δ = (−1)ᵏ/(2ᵏk!m(m + 2)⋯(m + 2k − 2)) ∂^{2k}δ`** [Bra24c, Definition 23]. -/
theorem smul_diracDeltaPow_mem_divNormSqPow_deltaD (hm : 0 < m) (k : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * k.factorial * ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i))) •
      diracDeltaPow m (2 * k) ∈ divNormSqPow k (deltaD m) := by
  have h := smul_mem_divXPow (mem_divXPow_even_diracDeltaPow_even (m := m) hm k 0) ((-1 : ℂ) ^ k)
  rw [mem_divNormSqPow_iff]
  simp only [CharP.cast_eq_zero, mul_zero, add_zero, zero_add, diracDeltaPow_zero, smul_smul] at h
  convert h using 2
  rw [div_eq_mul_inv]; congr 1
  congr 1
  have : ∏ i ∈ Finset.range k, ((1 : ℂ) + i) = k.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial]; push_cast
    exact Finset.prod_congr rfl fun i _ => by ring
  rw [this]

/-- **`r^{−2k}δ = (m − 1)!/(m + 2k − 1)! ∂_r^{2k}δ`** [Bra24c, Definition 23]. -/
theorem smul_diracDeltaPow_eq_radialSecondPowDelta (hm : 0 < m) (k : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * k.factorial * ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i))) •
      diracDeltaPow m (2 * k) =
      (((m - 1).factorial : ℂ) / (m + 2 * k - 1).factorial) • radialSecondPowDelta m k := by
  rw [radialSecondPowDelta_eq, smul_smul]
  congr 1
  have hr := factorial_ratio_eq (m := m) hm 0 (2 * k)
  simp only [mul_zero, add_zero, CharP.cast_eq_zero] at hr
  have h1 : ((m - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hp : ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * i ≠ 0)
  have hq : ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * i + 1 ≠ 0)
  rw [div_eq_iff h1, ClassicalAnalysis.prod_range_two_mul_eq] at hr
  rw [hr]
  unfold radialCoeff
  field_simp

/-- **`r^{−2k}(ωδ) = (m − 1)!/(m + 2k − 1)! ω∂_r^{2k}δ`** [Bra24c, Definition 24]. -/
theorem smul_omegaD_mem_sDivNormSqPow_omegaD_deltaD (hm : 0 < m) (k : ℕ) :
    (((m - 1).factorial : ℂ) / (m + 2 * k - 1).factorial) • omegaD (radialSecondPowDelta m k) ∈
      sDivNormSqPow k (omegaD (deltaD m)) := by
  refine ⟨_, ?_, by rw [omegaD, vee_smul]⟩
  rw [omegaD, wedge_vee, ← smul_diracDeltaPow_eq_radialSecondPowDelta hm]
  exact smul_diracDeltaPow_mem_divNormSqPow_deltaD hm k

/-- **`r⁻¹∂^{2k}δ = 1/(m + 2k) ω∂^{2k+1}δ`** [Bra24c, §18]. -/
theorem smul_omegaD_mem_radialDivD_diracDeltaPow_even (hm : 0 < m) (k : ℕ) :
    ((1 : ℂ) / (m + 2 * k)) • omegaD (diracDeltaPow m (2 * k + 1)) ∈
      radialDivD (diracDeltaPow m (2 * k)) := by
  refine ⟨((1 : ℂ) / (m + 2 * k)) • diracDeltaPow m (2 * k + 1), ?_, by rw [omegaD, vee_smul]⟩
  have : ((m : ℂ) + 2 * k) ≠ 0 := by exact_mod_cast (by omega : m + 2 * k ≠ 0)
  rw [mem_divX, map_smul, vecMulD_diracDeltaPow_odd, smul_smul, one_div, inv_mul_cancel₀ this,
    one_smul]

/-- **`r⁻¹∂^{2k+1}δ = 1/(2k + 2) ω∂^{2k+2}δ`** [Bra24c, §18]. -/
theorem smul_omegaD_mem_radialDivD_diracDeltaPow_odd (k : ℕ) :
    ((1 : ℂ) / (2 * k + 2)) • omegaD (diracDeltaPow m (2 * k + 2)) ∈
      radialDivD (diracDeltaPow m (2 * k + 1)) := by
  refine ⟨((1 : ℂ) / (2 * k + 2)) • diracDeltaPow m (2 * k + 2), ?_, by rw [omegaD, vee_smul]⟩
  have : (2 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
  rw [mem_divX, map_smul, vecMulD_diracDeltaPow_even, smul_smul, one_div, inv_mul_cancel₀ this,
    one_smul]

/-- **`r⁻¹∂_r^{2k}δ = −1/(m + 2k) ∂_r^{2k+1}δ`** [Bra24c, §18]. -/
theorem neg_smul_radialOddPowDelta_mem_radialDivD (hm : 0 < m) (k : ℕ) :
    -((1 : ℂ) / (m + 2 * k)) • radialOddPowDelta m k ∈ radialDivD (radialSecondPowDelta m k) := by
  refine ⟨((1 : ℂ) / (m + 2 * k)) • omegaRadialOddPowDelta m k, ?_, ?_⟩
  · have : ((m : ℂ) + 2 * k) ≠ 0 := by exact_mod_cast (by omega : m + 2 * k ≠ 0)
    rw [mem_divX, map_smul, vecMulD_omegaRadialOddPowDelta, smul_smul, one_div,
      inv_mul_cancel₀ this, one_smul]
  · rw [radialOddPowDelta, vee_smul, omegaD, smul_neg, neg_smul, neg_neg]

/-- **`r⁻¹(ω∂_r^{2k+1})δ = −1/(m + 2k + 1) ω∂_r^{2k+2}δ`** [Bra24c, §18]. -/
theorem neg_smul_omegaD_mem_radialDivD (k : ℕ) :
    -((1 : ℂ) / (m + 2 * k + 1)) • omegaD (radialSecondPowDelta m (k + 1)) ∈
      radialDivD (omegaRadialOddPowDelta m k) := by
  refine ⟨-((1 : ℂ) / (m + 2 * k + 1)) • radialSecondPowDelta m (k + 1), ?_, by
    rw [omegaD, vee_smul]⟩
  have : ((m : ℂ) + 2 * k + 1) ≠ 0 := by exact_mod_cast (by omega : m + 2 * k + 1 ≠ 0)
  rw [mem_divX, map_smul, vecMulD_radialSecondPowDelta_succ, smul_smul]
  rw [show -((1 : ℂ) / (m + 2 * k + 1)) * -((m : ℂ) + 2 * k + 1) = 1 by field_simp, one_smul]

/-- **(ii)**: `r^{−2k}∂^{2l}δ = (−1)ᵏ/(2ᵏ(l + 1)⋯(l + k)(m + 2l)⋯(m + 2l + 2k − 2)) ∂^{2l+2k}δ`. -/
theorem smul_diracDeltaPow_mem_divNormSqPow_even (hm : 0 < m) (k l : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i))) • diracDeltaPow m (2 * l + 2 * k) ∈
      divNormSqPow k (diracDeltaPow m (2 * l)) := by
  rw [mem_divNormSqPow_iff, div_eq_mul_inv, mul_smul]
  exact smul_mem_divXPow (mem_divXPow_even_diracDeltaPow_even hm k l) _

/-- **(iv)**: `r^{−2k}∂^{2l+1}δ = (−1)ᵏ/(2ᵏ(l + 1)⋯(l + k)(m + 2l + 2)⋯(m + 2l + 2k)) ∂^{2l+2k+1}δ`. -/
theorem smul_diracDeltaPow_mem_divNormSqPow_odd (hm : 0 < m) (k l : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i))) • diracDeltaPow m (2 * l + 2 * k + 1) ∈
      divNormSqPow k (diracDeltaPow m (2 * l + 1)) := by
  rw [mem_divNormSqPow_iff, div_eq_mul_inv, mul_smul]
  exact smul_mem_divXPow (mem_divXPow_even_diracDeltaPow_odd hm k l) _

/-- **(i)**: `r^{−2k−1}∂^{2l}δ = (−1)ᵏ/(2ᵏ(l + 1)⋯(l + k)(m + 2l)⋯(m + 2l + 2k)) ω∂^{2l+2k+1}δ`. -/
theorem smul_omegaD_mem_radialDivOddPowD_even (hm : 0 < m) (k l : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i))) •
      omegaD (diracDeltaPow m (2 * l + 2 * k + 1)) ∈ radialDivOddPowD k (diracDeltaPow m (2 * l)) := by
  refine ⟨_, ?_, by rw [omegaD, vee_smul]⟩
  rw [div_eq_mul_inv, mul_smul]
  exact smul_mem_divXPow (mem_divXPow_odd_diracDeltaPow_even hm k l) _

/-- **(iii)**: `r^{−2k−1}∂^{2l+1}δ = (−1)ᵏ/(2^{k+1}(l + 1)⋯(l + k + 1)(m + 2l + 2)⋯(m + 2l + 2k))
ω∂^{2l+2k+2}δ`. -/
theorem smul_omegaD_mem_radialDivOddPowD_odd (hm : 0 < m) (k l : ℕ) :
    (((-1 : ℂ) ^ k) / (2 ^ (k + 1) * (∏ i ∈ Finset.range (k + 1), ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i))) •
      omegaD (diracDeltaPow m (2 * l + 2 * k + 2)) ∈
        radialDivOddPowD k (diracDeltaPow m (2 * l + 1)) := by
  refine ⟨_, ?_, by rw [omegaD, vee_smul]⟩
  rw [div_eq_mul_inv, mul_smul]
  exact smul_mem_divXPow (mem_divXPow_odd_diracDeltaPow_odd hm k l) _

theorem prod_add_two_mul_ne_zero (hm : 0 < m) (a k : ℕ) :
    ∏ i ∈ Finset.range k, ((m : ℂ) + a + 2 * i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + a + 2 * i ≠ 0)

/-- **(ii)**: `r^{−2k}∂_r^{2l}δ = (m + 2l − 1)!/(m + 2l + 2k − 1)! ∂_r^{2l+2k}δ`. -/
theorem smul_radialSecondPowDelta_mem_divNormSqPow (hm : 0 < m) (k l : ℕ) :
    (((m + 2 * l - 1).factorial : ℂ) / (m + 2 * l + 2 * k - 1).factorial) •
      radialSecondPowDelta m (l + k) ∈ divNormSqPow k (radialSecondPowDelta m l) := by
  have h := smul_mem_divXPow (smul_mem_divXPow (mem_divXPow_even_diracDeltaPow_even hm k l)
    ((-1 : ℂ) ^ k)) ((-1) ^ l * radialCoeff m l)
  simp only [smul_smul] at h
  rw [mem_divNormSqPow_iff, radialSecondPowDelta_eq, radialSecondPowDelta_eq,
    show 2 * (l + k) = 2 * l + 2 * k by ring, smul_smul,
    smul_smul, mul_comm (((-1 : ℂ) ^ k)) ((-1) ^ l * radialCoeff m l)]
  convert h using 2
  have hr := factorial_ratio_eq (m := m) hm l (2 * k)
  have h1 : ((m + 2 * l - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [div_eq_iff h1, ClassicalAnalysis.prod_range_two_mul_eq] at hr
  rw [hr, radialCoeff_add]
  have := ClassicalAnalysis.prod_nat_add_one_ne_zero (R := ℂ) l k
  have := prod_add_two_mul_ne_zero (m := m) hm (2 * l) k
  have : ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * l + 2 * i + 1 ≠ 0)
  field_simp
  ring

theorem smul_mem_divNormSqPow {k : ℕ} {S T : CliffordDist m} (h : S ∈ divNormSqPow k T) (c : ℂ) :
    c • S ∈ divNormSqPow k (c • T) := by
  rw [mem_divNormSqPow_iff] at h ⊢
  rw [smul_comm]; exact smul_mem_divXPow h c

/-- **(i)**: `r^{−2k−1}∂_r^{2l}δ = −(m + 2l − 1)!/(m + 2l + 2k)! ∂_r^{2l+2k+1}δ`. -/
theorem neg_smul_radialOddPowDelta_mem_radialDivOddPowD (hm : 0 < m) (k l : ℕ) :
    -(((m + 2 * l - 1).factorial : ℂ) / (m + 2 * l + 2 * k).factorial) •
      radialOddPowDelta m (l + k) ∈ radialDivOddPowD k (radialSecondPowDelta m l) := by
  have h := smul_mem_divXPow (mem_divXPow_odd_diracDeltaPow_even hm k l)
    ((-1 : ℂ) ^ k * ((-1) ^ l * radialCoeff m l))
  simp only [smul_smul] at h
  refine ⟨_, by rw [radialSecondPowDelta_eq, smul_smul]; exact h, ?_⟩
  have e : -(((m + 2 * l - 1).factorial : ℂ) / (m + 2 * l + 2 * k).factorial) •
      radialOddPowDelta m (l + k) = ((((m + 2 * l - 1).factorial : ℂ) /
        (m + 2 * l + 2 * k).factorial) * ((-1) ^ (l + k) * radialCoeff m (l + k))) •
          vee (diracDeltaPow m (2 * l + 2 * k + 1)) := by
    rw [radialOddPowDelta, omegaRadialOddPowDelta_eq, omegaD, vee_smul,
      show 2 * (l + k) + 1 = 2 * l + 2 * k + 1 by ring]
    module
  rw [e, vee_smul]
  congr 1
  have hr := factorial_ratio_eq (m := m) hm l (2 * k + 1)
  have h1 : ((m + 2 * l - 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show m + 2 * l + (2 * k + 1) - 1 = m + 2 * l + 2 * k by omega, div_eq_iff h1,
    ClassicalAnalysis.prod_range_two_mul_add_one_eq] at hr
  rw [hr, radialCoeff_add, pow_add]
  have hC := ClassicalAnalysis.prod_nat_add_one_ne_zero (R := ℂ) l k
  have hA : ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * l + 2 * i ≠ 0)
  have hB : ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * l + 2 * i + 1 ≠ 0)
  generalize ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i) = A at *
  generalize ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i + 1) = B at *
  generalize ∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i) = C at *
  field_simp

/-- **(iv)**: `r^{−2k}∂_r^{2l+1}δ = (m + 2l)!/(m + 2l + 2k)! ∂_r^{2l+2k+1}δ`. -/
theorem smul_radialOddPowDelta_mem_sDivNormSqPow (hm : 0 < m) (k l : ℕ) :
    (((m + 2 * l).factorial : ℂ) / (m + 2 * l + 2 * k).factorial) • radialOddPowDelta m (l + k) ∈
      sDivNormSqPow k (radialOddPowDelta m l) := by
  have h := smul_mem_divNormSqPow (smul_diracDeltaPow_mem_divNormSqPow_odd hm k l)
    (-((-1 : ℂ) ^ l * radialCoeff m l))
  simp only [smul_smul] at h
  have hw : wedge (radialOddPowDelta m l) =
      (-((-1 : ℂ) ^ l * radialCoeff m l)) • diracDeltaPow m (2 * l + 1) := by
    rw [radialOddPowDelta, omegaD, map_neg, wedge_vee, omegaRadialOddPowDelta_eq, ← neg_smul]
  rw [sDivNormSqPow, hw]
  refine ⟨_, h, ?_⟩
  have e : (((m + 2 * l).factorial : ℂ) / (m + 2 * l + 2 * k).factorial) •
      radialOddPowDelta m (l + k) = (-(((m + 2 * l).factorial : ℂ) /
        (m + 2 * l + 2 * k).factorial) * ((-1) ^ (l + k) * radialCoeff m (l + k))) •
          vee (diracDeltaPow m (2 * l + 2 * k + 1)) := by
    rw [radialOddPowDelta, omegaRadialOddPowDelta_eq, omegaD, vee_smul,
      show 2 * (l + k) + 1 = 2 * l + 2 * k + 1 by ring]
    module
  rw [e, vee_smul]
  congr 1
  have hr := ClassicalAnalysis.factorial_add_eq (R := ℂ) (m + 2 * l) (2 * k)
  rw [ClassicalAnalysis.prod_range_two_mul_eq, show m + 2 * l + 2 * k = m + 2 * l + 2 * k from rfl] at hr
  have h1 : ((m + 2 * l).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [hr, radialCoeff_add, pow_add]
  have := ClassicalAnalysis.prod_nat_add_one_ne_zero (R := ℂ) l k
  have : ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * l + 2 + 2 * i ≠ 0)
  have : ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * l + 2 * i + 1 ≠ 0)
  have e1 : ∏ i ∈ Finset.range k, (((m + 2 * l : ℕ) : ℂ) + 1 + 2 * i) =
      ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i + 1) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  have e2 : ∏ i ∈ Finset.range k, (((m + 2 * l : ℕ) : ℂ) + 1 + 2 * i + 1) =
      ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  rw [e1, e2]
  generalize ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i + 1) = B at *
  generalize ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i) = A at *
  generalize ∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i) = C at *
  field_simp

/-- **(iii)**: `r^{−2k−1}∂_r^{2l+1}δ = −(m + 2l)!/(m + 2l + 2k + 1)! ∂_r^{2l+2k+2}δ`. -/
theorem neg_smul_radialSecondPowDelta_mem_sRadialDivOddPow (hm : 0 < m) (k l : ℕ) :
    -(((m + 2 * l).factorial : ℂ) / (m + 2 * l + 2 * k + 1).factorial) •
      radialSecondPowDelta m (l + k + 1) ∈ sRadialDivOddPow k (radialOddPowDelta m l) := by
  have h := smul_mem_divXPow (mem_divXPow_odd_diracDeltaPow_odd hm k l)
    ((-1 : ℂ) ^ k * -((-1) ^ l * radialCoeff m l))
  simp only [smul_smul] at h
  have hw : ((-1 : ℂ) ^ k) • wedge (radialOddPowDelta m l) =
      ((-1 : ℂ) ^ k * -((-1) ^ l * radialCoeff m l)) • diracDeltaPow m (2 * l + 1) := by
    rw [radialOddPowDelta, omegaD, map_neg, wedge_vee, omegaRadialOddPowDelta_eq]; module
  rw [sRadialDivOddPow, hw]
  refine ⟨_, h, ?_⟩
  have e : -(((m + 2 * l).factorial : ℂ) / (m + 2 * l + 2 * k + 1).factorial) •
      radialSecondPowDelta m (l + k + 1) = (-(((m + 2 * l).factorial : ℂ) /
        (m + 2 * l + 2 * k + 1).factorial) * ((-1) ^ (l + k + 1) * radialCoeff m (l + k + 1))) •
          diracDeltaPow m (2 * l + 2 * k + 2) := by
    rw [radialSecondPowDelta_eq, show 2 * (l + k + 1) = 2 * l + 2 * k + 2 by ring]
    module
  rw [e]
  show -(_ • _) = _
  rw [← neg_smul]
  congr 1
  have hr := ClassicalAnalysis.factorial_add_eq (R := ℂ) (m + 2 * l) (2 * k + 1)
  rw [ClassicalAnalysis.prod_range_two_mul_add_one_eq, show m + 2 * l + (2 * k + 1) = m + 2 * l + 2 * k + 1 by ring]
    at hr
  rw [hr, show l + k + 1 = l + (k + 1) by ring, radialCoeff_add, pow_add, pow_succ]
  have := ClassicalAnalysis.prod_nat_add_one_ne_zero (R := ℂ) l (k + 1)
  have : ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * l + 2 + 2 * i ≠ 0)
  have : ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i + 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : m + 2 * l + 2 * i + 1 ≠ 0)
  have e1 : ∏ i ∈ Finset.range (k + 1), (((m + 2 * l : ℕ) : ℂ) + 1 + 2 * i) =
      ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i + 1) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  have e2 : ∏ i ∈ Finset.range k, (((m + 2 * l : ℕ) : ℂ) + 1 + 2 * i + 1) =
      ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i) :=
    Finset.prod_congr rfl fun i _ => by push_cast; ring
  have h1 : ((m + 2 * l).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [e1, e2]
  generalize ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i + 1) = B at *
  generalize ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i) = A at *
  generalize ∏ i ∈ Finset.range (k + 1), ((l : ℂ) + 1 + i) = C at *
  field_simp
  ring

end CliffordAnalysis
