/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.CliffordHermite

/-!
# `∂(x H_ℓ P)` and the three-term recurrence of the Clifford–Hermite polynomials

[BDeKS07, Proposition 1]. For `M` homogeneous monogenic of degree `k` in `ℝⁿ` and the
Clifford–Hermite polynomials `H_ℓ(M) = (x − D)^ℓ M` of `Polynomial/CliffordHermite.lean`:

* `polynomialDirac_polynomialPosition_cliffordHermite` — **`D(x H_ℓ M) = a_ℓ H_ℓ M + x D(H_ℓ M)`**, with
  `a_ℓ = −(n + 2k)` for even `ℓ` and `n + 2k − 2` for odd `ℓ` (`hermitePositionDiracConstant`): termwise
  on `x^t M`, where `D(x^{t+1}M) − x D(x^t M) = −(κ(t + 1) − κ(t)) x^t M`;
* `cliffordHermite_succ_sub` — **the three-term recurrence**
  `H_{ℓ+1} M − x H_ℓ M − C(ℓ) H_{ℓ−1} M = 0`, from `H_{ℓ+1} = (x − D) H_ℓ` and `D H_ℓ = −C(ℓ) H_{ℓ−1}`;
* `two_mul_positionPowerDiracConstant_sub` — `2C(ℓ) − a_ℓ − n = 2ℓ + 2k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {n : ℕ}

/-- `a_ℓ = −(n + 2k)` for even `ℓ`, `n + 2k − 2` for odd `ℓ`. -/
def hermitePositionDiracConstant (n k ℓ : ℕ) : ℝ :=
  if Even ℓ then -((n : ℝ) + 2 * k) else (n : ℝ) + 2 * k - 2

/-- **`2C(ℓ) − a_ℓ − n = 2ℓ + 2k`**. -/
theorem two_mul_positionPowerDiracConstant_sub (k ℓ : ℕ) :
    2 * positionPowerDiracConstant n k ℓ - hermitePositionDiracConstant n k ℓ - n = 2 * ℓ + 2 * k := by
  unfold positionPowerDiracConstant hermitePositionDiracConstant
  split_ifs <;> ring

/-- **`a_s − C_s = −C_{s+1}`**. -/
theorem hermitePositionDiracConstant_sub_positionPowerDiracConstant (k s : ℕ) :
    hermitePositionDiracConstant n k s - positionPowerDiracConstant n k s =
      -positionPowerDiracConstant n k (s + 1) := by
  unfold positionPowerDiracConstant hermitePositionDiracConstant
  rcases Nat.even_or_odd s with h | h
  · simp [h, Nat.even_add_one]; ring
  · simp [Nat.not_even_iff_odd.2 h, h]; ring

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hmono : PolynomialMonogenic M)
include hM hmono

/-- `D(x · x^t M) − x D(x^t M) = a_t x^t M`. -/
theorem polynomialDirac_polynomialPosition_polynomialPositionPower (t : ℕ) :
    polynomialDirac (polynomialPosition (polynomialPositionPower t M)) -
        polynomialPosition (polynomialDirac (polynomialPositionPower t M)) =
      hermitePositionDiracConstant n k t • polynomialPositionPower t M := by
  have h1 : polynomialDirac (polynomialPosition (polynomialPositionPower t M)) =
      -(positionPowerDiracConstant n k (t + 1) • polynomialPositionPower t M) :=
    polynomialDirac_polynomialPositionPower_succ hM hmono t
  have h2 : polynomialPosition (polynomialDirac (polynomialPositionPower t M)) =
      -(positionPowerDiracConstant n k t • polynomialPositionPower t M) := by
    rcases t with _ | t
    · have hD : polynomialDirac M = 0 := hmono
      simp only [polynomialPositionPower, hD, positionPowerDiracConstant]
      simp [polynomialPosition]
    · rw [polynomialDirac_polynomialPositionPower_succ hM hmono t, polynomialPosition_neg_smul]
      rfl
  have h3 := positionPowerDiracConstant_succ_sub (n := n) k t
  rw [h1, h2]
  have h4 : hermitePositionDiracConstant n k t =
      -(positionPowerDiracConstant n k (t + 1) - positionPowerDiracConstant n k t) := by
    rw [h3, hermitePositionDiracConstant]; split_ifs <;> ring
  rw [h4]
  module

/-- **[BDeKS07, Proposition 1 (i)]**: `D(x H_ℓ M) = a_ℓ H_ℓ M + x D(H_ℓ M)`. -/
theorem polynomialDirac_polynomialPosition_cliffordHermite (ℓ : ℕ) :
    polynomialDirac (polynomialPosition (cliffordHermite ℓ M)) =
      hermitePositionDiracConstant n k ℓ • cliffordHermite ℓ M +
        polynomialPosition (polynomialDirac (cliffordHermite ℓ M)) := by
  rw [← sub_eq_iff_eq_add]
  have hsum : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ), (∀ i ∈ s, (Even (e i) ↔ Even ℓ)) →
      polynomialDirac (polynomialPosition (∑ i ∈ s, c i • polynomialPositionPower (e i) M)) -
          polynomialPosition (polynomialDirac (∑ i ∈ s, c i • polynomialPositionPower (e i) M)) =
        hermitePositionDiracConstant n k ℓ • ∑ i ∈ s, c i • polynomialPositionPower (e i) M := by
    intro s c e he
    have hx : ∀ f : CliffordPolynomial n, polynomialPosition f = polynomialPositionLinearMap f := fun f => rfl
    simp only [hx, ← polynomialDiracLinearMap_apply, map_sum, map_smul, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := polynomialDirac_polynomialPosition_polynomialPositionPower hM hmono (e i)
    simp only [hx, ← polynomialDiracLinearMap_apply] at this
    have hc : hermitePositionDiracConstant n k (e i) = hermitePositionDiracConstant n k ℓ := by
      simp only [hermitePositionDiracConstant, he i hi]
    rw [hc] at this
    set A := polynomialDiracLinearMap (polynomialPositionLinearMap (polynomialPositionPower (e i) M))
    set B := polynomialPositionLinearMap (polynomialDiracLinearMap (polynomialPositionPower (e i) M))
    have e1 : c i • A - c i • B = c i • (A - B) := by module
    rw [e1, this]
    module
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' ℓ
  · rw [(cliffordHermite_eq_hermiteSum hM hmono p).1, hermiteEvenSum]
    exact hsum _ _ _ fun i _ => by simp
  · rw [(cliffordHermite_eq_hermiteSum hM hmono p).2, hermiteOddSum]
    exact hsum _ _ _ fun i _ => by simp

/-- **The three-term recurrence** `H_{ℓ+1} M − x H_ℓ M − C(ℓ) H_{ℓ−1} M = 0`
([BDeKS07, §4.1], from Proposition 1 (ii) and (6)); for `ℓ = 0`, `C(0) = 0`. -/
theorem cliffordHermite_succ_sub (ℓ : ℕ) :
    cliffordHermite (ℓ + 1) M - polynomialPosition (cliffordHermite ℓ M) -
        positionPowerDiracConstant n k ℓ • cliffordHermite (ℓ - 1) M = 0 := by
  rw [cliffordHermite_succ]
  rcases ℓ with _ | ℓ
  · have hD : polynomialDirac M = 0 := hmono
    simp [hD, positionPowerDiracConstant]
  · rw [polynomialDirac_cliffordHermite_succ hM hmono, Nat.add_sub_cancel]
    module

/-- **The induction step of the annihilation equation**, line by line [BDeSS09b, proof of
Proposition 2.5 (ii)]: with `H_ℓ = H_{ℓ,k}M`, `ℓ = s + 2`,
`∂H_ℓ = ∂(xH_{ℓ−1}) − ∂²H_{ℓ−1} = ∂(xH_{ℓ−1}) + C_{ℓ−1}∂H_{ℓ−2}
= a_{ℓ−1}H_{ℓ−1} + x∂H_{ℓ−1} + C_{ℓ−1}∂H_{ℓ−2} = a_{ℓ−1}H_{ℓ−1} − C_{ℓ−1}(x − ∂)H_{ℓ−2} = −C_ℓH_{ℓ−1}`. -/
theorem polynomialDirac_cliffordHermite_add_two_chain (s : ℕ) :
    polynomialDirac (cliffordHermite (s + 2) M) =
        polynomialDirac (polynomialPosition (cliffordHermite (s + 1) M)) -
          polynomialDirac (polynomialDirac (cliffordHermite (s + 1) M)) ∧
      polynomialDirac (polynomialPosition (cliffordHermite (s + 1) M)) -
          polynomialDirac (polynomialDirac (cliffordHermite (s + 1) M)) =
        polynomialDirac (polynomialPosition (cliffordHermite (s + 1) M)) +
          positionPowerDiracConstant n k (s + 1) • polynomialDirac (cliffordHermite s M) ∧
      polynomialDirac (polynomialPosition (cliffordHermite (s + 1) M)) +
          positionPowerDiracConstant n k (s + 1) • polynomialDirac (cliffordHermite s M) =
        hermitePositionDiracConstant n k (s + 1) • cliffordHermite (s + 1) M +
          polynomialPosition (polynomialDirac (cliffordHermite (s + 1) M)) +
          positionPowerDiracConstant n k (s + 1) • polynomialDirac (cliffordHermite s M) ∧
      hermitePositionDiracConstant n k (s + 1) • cliffordHermite (s + 1) M +
          polynomialPosition (polynomialDirac (cliffordHermite (s + 1) M)) +
          positionPowerDiracConstant n k (s + 1) • polynomialDirac (cliffordHermite s M) =
        hermitePositionDiracConstant n k (s + 1) • cliffordHermite (s + 1) M -
          positionPowerDiracConstant n k (s + 1) •
            (polynomialPosition (cliffordHermite s M) - polynomialDirac (cliffordHermite s M)) ∧
      hermitePositionDiracConstant n k (s + 1) • cliffordHermite (s + 1) M -
          positionPowerDiracConstant n k (s + 1) •
            (polynomialPosition (cliffordHermite s M) - polynomialDirac (cliffordHermite s M)) =
        -(positionPowerDiracConstant n k (s + 2) • cliffordHermite (s + 1) M) := by
  have hD := polynomialDirac_cliffordHermite_succ hM hmono s
  have hpos : polynomialPosition (positionPowerDiracConstant n k (s + 1) • cliffordHermite s M) =
      positionPowerDiracConstant n k (s + 1) • polynomialPosition (cliffordHermite s M) := by
    simp only [polynomialPosition, map_smul]
  have hlin : ∀ f g : CliffordPolynomial n,
      polynomialDirac (f - g) = polynomialDirac f - polynomialDirac g :=
    fun f g => by simp only [← polynomialDiracLinearMap_apply, map_sub]
  have hneg : ∀ (c : ℝ) (f : CliffordPolynomial n),
      polynomialDirac (-(c • f)) = -(c • polynomialDirac f) :=
    fun c f => by simp only [← polynomialDiracLinearMap_apply, map_neg, map_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cliffordHermite_succ (s + 1) M, hlin]
  · rw [hD, hneg, sub_neg_eq_add]
  · rw [polynomialDirac_polynomialPosition_cliffordHermite hM hmono (s + 1)]
  · rw [hD, polynomialPosition, map_neg, ← polynomialPosition, hpos]; module
  · rw [← cliffordHermite_succ]
    have h := hermitePositionDiracConstant_sub_positionPowerDiracConstant (n := n) k (s + 1)
    calc _ = (hermitePositionDiracConstant n k (s + 1) - positionPowerDiracConstant n k (s + 1)) •
          cliffordHermite (s + 1) M := by module
      _ = _ := by rw [h]; module

/-- **The second order equation, line by line** [BDeSS09b, proof of Proposition 2.5 (iii)]:
`∂²H_ℓ − x∂H_ℓ = −C_ℓ∂H_{ℓ−1} + C_ℓxH_{ℓ−1} = C_ℓ(x − ∂)H_{ℓ−1} = C_ℓH_ℓ`, `ℓ = s + 1`. -/
theorem polynomialDirac_sub_polynomialPosition_cliffordHermite_chain (s : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite (s + 1) M)) -
        polynomialPosition (polynomialDirac (cliffordHermite (s + 1) M)) =
      -(positionPowerDiracConstant n k (s + 1) • polynomialDirac (cliffordHermite s M)) +
        positionPowerDiracConstant n k (s + 1) • polynomialPosition (cliffordHermite s M) ∧
    -(positionPowerDiracConstant n k (s + 1) • polynomialDirac (cliffordHermite s M)) +
        positionPowerDiracConstant n k (s + 1) • polynomialPosition (cliffordHermite s M) =
      positionPowerDiracConstant n k (s + 1) •
        (polynomialPosition (cliffordHermite s M) - polynomialDirac (cliffordHermite s M)) ∧
    positionPowerDiracConstant n k (s + 1) •
        (polynomialPosition (cliffordHermite s M) - polynomialDirac (cliffordHermite s M)) =
      positionPowerDiracConstant n k (s + 1) • cliffordHermite (s + 1) M := by
  have hD := polynomialDirac_cliffordHermite_succ hM hmono s
  refine ⟨?_, by module, by rw [← cliffordHermite_succ]⟩
  rw [hD]
  simp only [← polynomialDiracLinearMap_apply, polynomialPosition, map_neg, map_smul]
  abel


end Monogenic

end CliffordAnalysis
