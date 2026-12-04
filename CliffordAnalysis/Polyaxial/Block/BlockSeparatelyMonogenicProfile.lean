/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockSeparatelyMonogenicRadial

/-!
# Solving the system (3.4) for a separately monogenic function

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, `m ≥ 2`, and `f` separately monogenic on an open
set containing `B(0, R)`, the profiles `A_{σ,i}` of the pieces of `Π_{(k)} f`
(`polySignProfile`) satisfy the system (3.4) of [DSS92, II.3.4.1, p. 249]:
`(∂_{r_j} + λ_j/r_j) A_{σ',i} = 0`, `σ' = (σ_1, …, 1 − σ_j, …, σ_N)`,
`λ_j = (−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1)`
(`fderiv_polySignProfile_add_eq_zero_of_separatelyMonogenic`). Here:

* `sum_signed_eq_zero_of_forall_eq_zero`,
  `sum_fderiv_polySignProfile_eq_zero_of_separatelyMonogenic`
  — **every solution of (3.4) solves (2.9)** ([DSS92, II.3.4.1, p. 249]: "Obviously, each solution
  of (3.4) is a solution of (2.9)"): the `j`-th term of (2.9) for `τ` is a sign times the
  equation (3.4) for `σ = τ` and `j`; abstractly for any family of profiles satisfying the
  per-`j` equations, and for the profiles of a separately monogenic `f`, recovering the equation
  of `sum_fderiv_polySignProfile_eq_zero`.
* `rpow_mul_polySignProfile_update_eq` — **(3.4) integrated**: on each segment of the radial
  domain along the `j`-th radius, `r_j^{λ_j} A_{σ',i}` is constant, i.e.
  `t^{λ_j} A_{σ',i}(ρ_1, …, t, …, ρ_N) = ρ_j^{λ_j} A_{σ',i}(ρ)`, so
  `A_{σ',i}(ρ) = ρ_j^{−λ_j} B(ρ)` with `B` independent of `ρ_j`.

## Deviations from the source

The coefficient `λ_j` is that of the display above the printed (3.4), which drops a `+` (see
`Polyaxial/Block/BlockSeparatelyMonogenicRadial.lean`). The radial domain is `ρ_l > 0`,
`√(∑_l ρ_l²) < R`; its sections along the `j`-th radius are intervals, on which the constancy
holds.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open ClassicalAnalysis

namespace CliffordAnalysis

/-- **Every solution of the per-`j` equations solves their signed sum** ([DSS92, II.3.4.1,
p. 249], abstractly): if `E j = 0` for every `j`, then `∑_j εⱼ E j = 0`. -/
theorem sum_signed_eq_zero_of_forall_eq_zero {N : ℕ} (ε E : Fin N → ℝ) (hE : ∀ j, E j = 0) :
    ∑ j, ε j * E j = 0 :=
  Finset.sum_eq_zero fun j _ => by rw [hE j, mul_zero]

variable {N : ℕ} {m : Fin N → ℕ}

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω)
  (hf : IsPolyBlockSeparatelyMonogenicOn m f Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hB

/-- **The solutions of (3.4) solve (2.9)** ([DSS92, II.3.4.1, p. 249]), for the profiles of a
separately monogenic `f`: at radii `ρ_l > 0`, `√(∑_l ρ_l²) < R`, for every `τ` and `i`,
`∑_j (−1)^{τ_1 + ⋯ + τ_j} (∂_{r_j} + (1/r_j)((−1)^{τ_j} k_j + (1 − τ_j)(m_j − 1)))
A_{(τ_1, …, 1 − τ_j, …, τ_N), i} = 0` — the equation of `sum_fderiv_polySignProfile_eq_zero`,
each term vanishing by (3.4) (`fderiv_polySignProfile_add_eq_zero_of_separatelyMonogenic`). -/
theorem sum_fderiv_polySignProfile_eq_zero_of_separatelyMonogenic (τ : Fin N → Bool)
    (k : Fin N → ℕ) (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ0 : ∀ l, 0 < ρ l)
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) :
    ∑ j, (-1 : ℝ) ^ (blockSignExponent τ j + (τ j).toNat) *
      (fderiv ℝ (fun ρ => polySignProfile m f (blockFlip j τ) k ρ i) ρ (Pi.single j 1) +
        ((-1 : ℝ) ^ (τ j).toNat * k j + (1 - (τ j).toNat : ℝ) * ((m j : ℝ) - 1)) / ρ j *
          polySignProfile m f (blockFlip j τ) k ρ i) = 0 :=
  sum_signed_eq_zero_of_forall_eq_zero _ _ fun j =>
    fderiv_polySignProfile_add_eq_zero_of_separatelyMonogenic hm hn hΩ hf hB τ k j i hρ0 hρ

/-- **(3.4) integrated** ([DSS92, II.3.4.1, (3.4), p. 249]), `m_j ≥ 1`, `m ≥ 2`, `f` separately
monogenic near `B(0, R)`: with `λ_j = (−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1)` and
`σ' = (σ_1, …, 1 − σ_j, …, σ_N)`, along the `j`-th radius `r_j^{λ_j} A_{σ',i}` is constant: for
radii `ρ_l > 0` and `t > 0` with `ρ` and `(ρ_1, …, t, …, ρ_N)` in `√(∑_l ρ_l²) < R`,
`t^{λ_j} A_{σ',i}(ρ_1, …, t, …, ρ_N) = ρ_j^{λ_j} A_{σ',i}(ρ)`. The derivative of
`t ↦ t^{λ_j} A_{σ',i}(…, t, …)` is `t^{λ_j}(∂_{r_j} + λ_j/r_j) A_{σ',i} = 0` on the section of the
radial domain, an interval. -/
theorem rpow_mul_polySignProfile_update_eq (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N)
    (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ0 : ∀ l, 0 < ρ l)
    (hρ : Real.sqrt (∑ l, ρ l ^ 2) < R) {t : ℝ} (ht : 0 < t)
    (htR : Real.sqrt (∑ l, Function.update ρ j t l ^ 2) < R) :
    t ^ ((-1 : ℝ) ^ (σ j).toNat * k j + (1 - (σ j).toNat : ℝ) * ((m j : ℝ) - 1)) *
        polySignProfile m f (blockFlip j σ) k (Function.update ρ j t) i =
      ρ j ^ ((-1 : ℝ) ^ (σ j).toNat * k j + (1 - (σ j).toNat : ℝ) * ((m j : ℝ) - 1)) *
        polySignProfile m f (blockFlip j σ) k ρ i := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ,
      L = (-1 : ℝ) ^ (σ j).toNat * k j + (1 - (σ j).toNat : ℝ) * ((m j : ℝ) - 1) := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨A, hA⟩ : ∃ A : (Fin N → ℝ) → ℝ, A = fun ρ => polySignProfile m f (blockFlip j σ) k ρ i :=
    ⟨_, rfl⟩
  have hAe : ∀ p, polySignProfile m f (blockFlip j σ) k p i = A p := fun p => by rw [hA]
  simp only [hAe]
  obtain ⟨s, hs⟩ : ∃ s : Set ℝ,
      s = {t | 0 < t ∧ Real.sqrt (∑ l, Function.update ρ j t l ^ 2) < R} := ⟨_, rfl⟩
  have hcu : Continuous fun t : ℝ => Function.update ρ j t :=
    continuous_const.update j continuous_id
  have hso : IsOpen s := hs ▸ (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt (Real.continuous_sqrt.comp (continuous_finsetSum _ fun l _ =>
      ((continuous_apply l).comp hcu).pow 2)) continuous_const)
  have hsc : s.OrdConnected := by
    refine ⟨fun a ha b hb c hc => ?_⟩
    rw [hs] at ha hb ⊢
    refine ⟨ha.1.trans_le hc.1, lt_of_le_of_lt (Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun l _ => ?_)) hb.2⟩
    by_cases hl : l = j
    · subst hl
      simp only [Function.update_self]
      exact pow_le_pow_left₀ (ha.1.le.trans hc.1) hc.2 2
    · simp only [Function.update_of_ne hl, le_refl]
  -- the profile along the section
  have hmem : ∀ u ∈ s, (∀ l, 0 < Function.update ρ j u l) ∧
      Real.sqrt (∑ l, Function.update ρ j u l ^ 2) < R := fun u hu => by
    rw [hs] at hu
    refine ⟨fun l => ?_, hu.2⟩
    by_cases hl : l = j
    · subst hl; simpa using hu.1
    · rw [Function.update_of_ne hl]; exact hρ0 l
  have hAd : ∀ p : Fin N → ℝ, Real.sqrt (∑ l, p l ^ 2) < R → DifferentiableAt ℝ A p :=
    fun p hp => hA ▸
      ((contDiffOn_pi.1 (contDiffOn_polySignProfile hm hn hΩ hf.1 hf.smoothDirac_eqOn_zero hB
        (blockFlip j σ) k) i).contDiffAt
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hp)).differentiableAt (by simp)
  have hg : ∀ u ∈ s, HasDerivAt (fun t => A (Function.update ρ j t))
      (fderiv ℝ A (Function.update ρ j u) (Pi.single j 1)) u := fun u hu =>
    (hAd _ (hmem u hu).2).hasFDerivAt.comp_hasDerivAt u (hasDerivAt_update ρ j u)
  have hF : ∀ u ∈ s, HasDerivAt (fun t => t ^ L * A (Function.update ρ j t)) 0 u := by
    intro u hu
    have hu0 : 0 < u := by rw [hs] at hu; exact hu.1
    have h := (Real.hasDerivAt_rpow_const (p := L) (Or.inl hu0.ne')).mul (hg u hu)
    have heq := fderiv_polySignProfile_add_eq_zero_of_separatelyMonogenic hm hn hΩ hf hB σ k j i
      (hmem u hu).1 (hmem u hu).2
    rw [Function.update_self, ← hL, hAe, ← hA] at heq
    convert h using 1
    rw [Real.rpow_sub_one hu0.ne']
    have hd : fderiv ℝ A (Function.update ρ j u) (Pi.single j 1) =
        -(L / u * A (Function.update ρ j u)) := eq_neg_of_add_eq_zero_left heq
    rw [hd]
    field_simp
    ring
  have hρs : ρ j ∈ s := by
    rw [hs]
    exact ⟨hρ0 j, by rwa [Function.update_eq_self]⟩
  have hts : t ∈ s := by rw [hs]; exact ⟨ht, htR⟩
  have hconst := hso.is_const_of_deriv_eq_zero hsc.isPreconnected
    (fun u hu => (hF u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hF u hu).deriv) hts hρs
  rw [hconst, Function.update_eq_self]

end CliffordAnalysis
