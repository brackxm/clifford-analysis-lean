/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AppellPolynomial

/-!
# A misprint in the Appell polynomials of DDG23

[DDG23, (4.8), p. 14] prints the Appell polynomials as
`Q_k^m(x) = ∑_j T_j^k(m) x̄^{k−j} x^j`,
`T_j^k(m) = k!/(m)_k · ((m+1)/2)_{k−j} ((m−1)/2)_j/((k−j)! j!)`, with `x = x₀ + x` and
`x̄ = x₀ − x`, and states (i) that they are monogenic. At `k = 1` the printed form is
`T_0^1 x̄ + T_1^1 x = (m+1)/(2m) (x₀ − x) + (m−1)/(2m) (x₀ + x) = x₀ − x/m`, and
`(∂₀ + D)(x₀ − x/m) = 1 + 1 = 2`: it is not monogenic (`ckDirac_printedAppellOne_ne_zero`).
With the bars exchanged, `∑_j T_j^k x^{k−j} x̄^j`, the case `k = 1` is `x₀ + x/m`, the library's
`Q_1` (`correctedAppellOne_eq`), monogenic and `x₀` on the axis
(`Axial/AppellPolynomial.lean`). The proof of the refutation uses only the uniqueness of the axial
monogenic polynomial that is `x₀` on the axis (`ckAxialSum_eq_ckAppellPolynomial`). Every
`k ≥ 1`, and the Pochhammer form with the bars exchanged, are `Axial/AppellPochhammer.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The printed `Q_1`** [DDG23, (4.8), p. 14]: `T_0^1 x̄ + T_1^1 x` with
`T_0^1 = (n+1)/(2n)`, `T_1^1 = (n−1)/(2n)`. -/
def printedAppellOne (n : ℕ) : CKPolynomial n :=
  (((n : ℝ) + 1) / (2 * n)) • (ckAxialMonomial n 1 0 - ckAxialMonomial n 0 1) +
    (((n : ℝ) - 1) / (2 * n)) • (ckAxialMonomial n 1 0 + ckAxialMonomial n 0 1)

@[deprecated (since := "2026-11-18")] alias ddg23PrintedAppellOne := printedAppellOne

/-- **`Q_1` with the bars exchanged**: `T_0^1 x + T_1^1 x̄`. -/
def correctedAppellOne (n : ℕ) : CKPolynomial n :=
  (((n : ℝ) + 1) / (2 * n)) • (ckAxialMonomial n 1 0 + ckAxialMonomial n 0 1) +
    (((n : ℝ) - 1) / (2 * n)) • (ckAxialMonomial n 1 0 - ckAxialMonomial n 0 1)

@[deprecated (since := "2026-11-18")] alias ddg23CorrectedAppellOne := correctedAppellOne

/-- `ckAxialSum` over `[0, 2)²` with only `c(1, 0)` and `c(0, 1)` nonzero. -/
theorem ckAxialSum_two_eq (c : ℕ → ℕ → ℝ) (h00 : c 0 0 = 0) (h11 : c 1 1 = 0) :
    ckAxialSum n 2 c = c 1 0 • ckAxialMonomial n 1 0 + c 0 1 • ckAxialMonomial n 0 1 := by
  simp only [ckAxialSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h00, h11,
    zero_smul, add_zero]
  abel

/-- The coefficients `c(1, 0) = 1`, `c(0, 1) = s`. -/
def appellOneCoeff (s : ℝ) : ℕ → ℕ → ℝ :=
  fun a b => if a = 1 ∧ b = 0 then 1 else if a = 0 ∧ b = 1 then s else 0

theorem axialSupported_appellOneCoeff (s : ℝ) : AxialSupported 2 (appellOneCoeff s) := by
  intro a b h
  simp only [appellOneCoeff]
  split_ifs with h1 h2
  · obtain ⟨rfl, rfl⟩ := h1; omega
  · obtain ⟨rfl, rfl⟩ := h2; omega
  · rfl

theorem ckAxialSum_appellOneCoeff (s : ℝ) :
    ckAxialSum n 2 (appellOneCoeff s) = ckAxialMonomial n 1 0 + s • ckAxialMonomial n 0 1 := by
  rw [ckAxialSum_two_eq _ (by simp [appellOneCoeff]) (by simp [appellOneCoeff])]
  simp [appellOneCoeff]

theorem printedAppellOne_eq (hn : n ≠ 0) :
    printedAppellOne n = ckAxialSum n 2 (appellOneCoeff (-(1 / (n : ℝ)))) := by
  rw [ckAxialSum_appellOneCoeff, printedAppellOne]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have e1 : ((n : ℝ) + 1) / (2 * n) + ((n : ℝ) - 1) / (2 * n) = 1 := by field_simp; ring
  have e2 : -(((n : ℝ) + 1) / (2 * n)) + ((n : ℝ) - 1) / (2 * n) = -(1 / (n : ℝ)) := by
    field_simp; ring
  linear_combination (norm := module) e1 • ckAxialMonomial n 1 0 + e2 • ckAxialMonomial n 0 1

@[deprecated (since := "2026-11-18")] alias ddg23PrintedAppellOne_eq := printedAppellOne_eq

/-- **`Q_1` with the bars exchanged is the library's `Q_1`**: `x₀ + x/n`. -/
theorem correctedAppellOne_eq (hn : n ≠ 0) :
    correctedAppellOne n = ckAppellPolynomial n 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hc10 : appellCoeff n 1 1 0 = 1 := by simp [appellCoeff, appellDenominator]
  have hc01 : appellCoeff n 1 0 1 = 1 / (n : ℝ) := by
    simp [appellCoeff, appellDenominator, positionPowerDiracConstant]
  rw [ckAppellPolynomial, ckAxialSum_two_eq _ (by simp [appellCoeff]) (by simp [appellCoeff]),
    correctedAppellOne, hc10, hc01]
  have e1 : ((n : ℝ) + 1) / (2 * n) + ((n : ℝ) - 1) / (2 * n) = 1 := by field_simp; ring
  have e2 : ((n : ℝ) + 1) / (2 * n) - ((n : ℝ) - 1) / (2 * n) = 1 / (n : ℝ) := by
    field_simp; ring
  linear_combination (norm := module) e1 • ckAxialMonomial n 1 0 + e2 • ckAxialMonomial n 0 1

@[deprecated (since := "2026-11-18")] alias ddg23CorrectedAppellOne_eq := correctedAppellOne_eq

/-- **The printed `Q_1` of [DDG23, (4.8)] is not monogenic**, `n ≥ 1`: it is axial and `x₀` on
the axis, so if it were monogenic it would be `Q_1 = x₀ + x/n`, whereas it is `x₀ − x/n`. -/
theorem ckDirac_printedAppellOne_ne_zero (hn : n ≠ 0) :
    ckDirac (printedAppellOne n) ≠ 0 := by
  intro hD
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [printedAppellOne_eq hn] at hD
  have hax : ∀ t : ℝ, ckRealize n (ckAxialSum n 2 (appellOneCoeff (-(1 / (n : ℝ))))) (t, 0) =
      t ^ 1 • 1 := fun t => by
    rw [ckAxialSum_appellOneCoeff, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
      ckRealize_ckAxialMonomial_axis, ckRealize_ckAxialMonomial_axis]
    simp
  have heq := ckAxialSum_eq_ckAppellPolynomial hn (axialSupported_appellOneCoeff _) hD hax
  rw [← correctedAppellOne_eq hn, ← printedAppellOne_eq hn] at heq
  have hdiff : correctedAppellOne n - printedAppellOne n =
      (2 / (n : ℝ)) • ckAxialMonomial n 0 1 := by
    simp only [correctedAppellOne, printedAppellOne]
    module
  rw [heq, sub_self] at hdiff
  have hm : ckAxialMonomial n 0 1 = 0 :=
    (smul_eq_zero.1 hdiff.symm).resolve_left (div_ne_zero two_ne_zero hn')
  set e : EuclideanPoint n := standardBasisVector ⟨0, Nat.pos_of_ne_zero hn⟩
  have he : ∑ i, e i ^ 2 = 1 := by
    simp only [e, standardBasisVector]
    rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hn⟩ (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have h := congrArg (fun F => ckRealize n F ((1 : ℝ), e)) hm
  simp only [ckRealize_ckAxialMonomial, map_zero, Pi.zero_apply, pow_zero, pow_one,
    one_smul] at h
  have hι := ι_mul_ι_self_of_unit he
  rw [h, zero_mul] at hι
  exact one_ne_zero (neg_eq_zero.1 hι.symm)

@[deprecated (since := "2026-11-18")] alias ckDirac_ddg23PrintedAppellOne_ne_zero :=
  ckDirac_printedAppellOne_ne_zero

end CliffordAnalysis
