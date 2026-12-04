/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.Moments

/-!
# The moments of the sphere in factorial form, and their recursion

[DSS92, III.5.2, (5.8), p. 350] contracts the moments of the sphere against the symmetric form
`D^{2j}φ(0)`. This file puts the moments of `Sphere/Moments.lean`
(`integral_unitSphere_prod_pow`) into the form that contraction needs:

* `gamma_nat_add_half_mul` — `Γ(b + 1/2) 4^b b! = (2b)! √π`.
* `integral_unitSphere_prod_pow_two_mul` — **the even moments**: for `β ∈ ℕ^m`, `|β| = j`,
  `∫_{S^{m−1}} ω^{2β} dσ = σ(S^{m−1}) Γ(m/2) ∏_i ((2β_i)!/β_i!) / (4^j Γ(m/2 + j))`.
* `integral_unitSphere_prod_pow_add_two` — **the recursion**:
  `(|α| + m) ∫ ω^{α + 2e_k} dσ = (α_k + 1) ∫ ω^α dσ`, for every `α` (both sides vanish unless
  `α` is even).

## Deviations from the source

The source quotes the expansion of the spherical mean from [45]; the contraction of these
moments against `D^{2j}φ(0)` that gives `Δ^jφ(0)` for general `j` is not done here
(`ClassicalAnalysis/RadialDistribution/RadialPowerResidueLaplacian.lean` does `j = 1`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory

namespace ClassicalAnalysis

/-- `Γ(b + 1/2) 4^b b! = (2b)! √π`. -/
theorem gamma_nat_add_half_mul (b : ℕ) :
    Real.Gamma (b + 1 / 2) * (4 ^ b * b.factorial) = (2 * b).factorial * √Real.pi := by
  induction b with
  | zero => simpa [one_div] using Real.Gamma_one_half_eq
  | succ b ih =>
    have hG : Real.Gamma ((b + 1 : ℕ) + 1 / 2) = ((b : ℝ) + 1 / 2) * Real.Gamma (b + 1 / 2) := by
      rw [show ((b + 1 : ℕ) : ℝ) + 1 / 2 = ((b : ℝ) + 1 / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [hG, show 2 * (b + 1) = (2 * b + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    push_cast
    linear_combination (2 * ((b : ℝ) + 1) * (2 * b + 1)) * ih

variable {m : ℕ}

/-- **The even moments of the sphere in factorial form**: for `β ∈ ℕ^m`,
`∫ ω^{2β} dσ = σ(S^{m−1}) Γ(m/2) ∏_i ((2β_i)!/β_i!) / (4^{|β|} Γ(m/2 + |β|))`. -/
theorem integral_unitSphere_prod_pow_two_mul (β : Fin m → ℕ) :
    ∫ w, ∏ i, euclideanSpaceEquiv m w i ^ (2 * β i) ∂sphereMeasure m =
      (sphereMeasure m).real univ * Real.Gamma (m / 2) *
        (∏ i, ((2 * β i).factorial / (β i).factorial : ℝ)) /
          (4 ^ (∑ i, β i) * Real.Gamma (m / 2 + ∑ i, β i)) := by
  have hev : ∀ i, Even (2 * β i) := fun i => even_two_mul _
  rw [integral_unitSphere_prod_pow (fun i => 2 * β i)]
  simp only [hev, implies_true, ↓reduceIte]
  have hG : ∀ i, Real.Gamma ((((2 * β i : ℕ) : ℝ) + 1) / 2) =
      ((2 * β i).factorial / (β i).factorial : ℝ) * √Real.pi / 4 ^ β i := fun i => by
    have h := gamma_nat_add_half_mul (β i)
    have key : Real.Gamma ((((2 * β i : ℕ) : ℝ) + 1) / 2) = Real.Gamma ((β i : ℝ) + 1 / 2) := by
      congr 1
      push_cast
      ring
    rw [key]
    have h4 : (4 : ℝ) ^ β i ≠ 0 := by positivity
    have hf : ((β i).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff h4, div_mul_eq_mul_div, ← h, mul_div_assoc, mul_div_cancel_right₀ _ hf]
  simp only [hG]
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sphereMeasure_real_univ_eq_two_mul]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hΓ : Real.Gamma ((m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsum : (((∑ i, 2 * β i : ℕ) : ℝ) + m) / 2 = m / 2 + ∑ i, (β i : ℝ) := by
    rw [← Finset.mul_sum]
    push_cast
    ring
  rw [hsum]
  push_cast
  field_simp

/-- **The recursion of the moments**: `(|α| + m) ∫ ω^{α + 2e_k} dσ = (α_k + 1) ∫ ω^α dσ`. -/
theorem integral_unitSphere_prod_pow_add_two (hm : 0 < m) (α : Fin m → ℕ) (k : Fin m) :
    (((∑ i, α i : ℕ) : ℝ) + m) * ∫ w, ∏ i, euclideanSpaceEquiv m w i ^
        (α + Pi.single k 2 : Fin m → ℕ) i ∂sphereMeasure m =
      ((α k : ℝ) + 1) * ∫ w, ∏ i, euclideanSpaceEquiv m w i ^ α i ∂sphereMeasure m := by
  classical
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin m → ℕ, γ = α + Pi.single k 2 := ⟨_, rfl⟩
  rw [← hγ, integral_unitSphere_prod_pow, integral_unitSphere_prod_pow]
  have hγk : γ k = α k + 2 := by rw [hγ]; simp
  have hγi : ∀ i, i ≠ k → γ i = α i := fun i hi => by rw [hγ]; simp [hi]
  have hev : (∀ i, Even (γ i)) ↔ ∀ i, Even (α i) := by
    refine forall_congr' fun i => ?_
    by_cases hi : i = k
    · subst hi
      rw [hγk, Nat.even_add]
      simp
    · rw [hγi i hi]
  by_cases h : ∀ i, Even (α i)
  · have h' := hev.2 h
    simp only [h, h', implies_true, ↓reduceIte]
    have hsum : (∑ i, γ i : ℕ) = (∑ i, α i) + 2 := by
      rw [hγ]
      simp [Finset.sum_add_distrib]
    have hprod : ∏ i, Real.Gamma ((((γ i : ℕ) : ℝ) + 1) / 2) =
        ((α k : ℝ) + 1) / 2 * ∏ i, Real.Gamma ((((α i : ℕ) : ℝ) + 1) / 2) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
        ← Finset.mul_prod_erase _ (fun i => Real.Gamma ((((α i : ℕ) : ℝ) + 1) / 2))
          (Finset.mem_univ k)]
      have hrest : ∏ i ∈ Finset.univ.erase k, Real.Gamma ((((γ i : ℕ) : ℝ) + 1) / 2) =
          ∏ i ∈ Finset.univ.erase k, Real.Gamma ((((α i : ℕ) : ℝ) + 1) / 2) :=
        Finset.prod_congr rfl fun i hi => by rw [hγi i (Finset.ne_of_mem_erase hi)]
      rw [hrest, hγk,
        show (((α k + 2 : ℕ) : ℝ) + 1) / 2 = (((α k : ℝ) + 1) / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
      ring
    have hG : Real.Gamma (((((∑ i, α i) + 2 : ℕ) : ℝ) + m) / 2) =
        (((∑ i, α i : ℕ) : ℝ) + m) / 2 * Real.Gamma ((((∑ i, α i : ℕ) : ℝ) + m) / 2) := by
      rw [show ((((∑ i, α i) + 2 : ℕ) : ℝ) + m) / 2 =
          ((((∑ i, α i : ℕ) : ℝ) + m) / 2) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [hsum, hprod, hG]
    have hpos : (0 : ℝ) < ((∑ i, α i : ℕ) : ℝ) + m := by positivity
    have hΓ : Real.Gamma ((((∑ i, α i : ℕ) : ℝ) + m) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp
  · have h' : ¬ ∀ i, Even (γ i) := fun h' => h (hev.1 h')
    simp only [h, h', ↓reduceIte, mul_zero]

end ClassicalAnalysis
