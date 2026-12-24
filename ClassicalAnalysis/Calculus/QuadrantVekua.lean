/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.PlanarVekua
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The biradial Laplacians of the quadrant and the biaxial Vekua systems

On an open set `Ξ` of the plane `(t₁, t₂) = (r, ρ)` off the axes, with `Δ₂ = ∂²ᵣ + ∂²_ρ`
(`planarLaplacian`), `r⁻¹∂ᵣ`, `∂ᵣ r⁻¹` (`invCoordDeriv 0`, `derivInvCoord 0`) and `ρ⁻¹∂_ρ`,
`∂_ρ ρ⁻¹` (`invCoordDeriv 1`, `derivInvCoord 1`), the operators

`Δ₂ + a Eᵣ + b E_ρ`   (`quadrantLaplacian a b s₁ s₂`),

`Eᵣ = r⁻¹∂ᵣ` for `s₁ = false`, `∂ᵣ r⁻¹` for `s₁ = true` (`quadrantRadialDeriv 0 s₁`), and the
same in `ρ`, are the Laplacian of `ℝ^{p+q}` on the four biaxial forms
`h(r, ρ) ω^{s₁} ν^{s₂} Pₖ(x) Pℓ(y)` for `a = 2k + p − 1`, `b = 2ℓ + q − 1` ([PSS17, (5)];
`Polyaxial/BiaxialFueter.lean`). This file proves their algebra, Clifford-free:

* `quadrantLaplacian_iterate_eqOn` — the expansion of [PSS17, Lemma 2]:
  `(Δ₂ + aEᵣ + bE_ρ)ⁿ g = ∑_{j₁+j₂≤n} C(n, j₂) C(n − j₂, j₁) dₐ(j₁) d_b(j₂) Eᵣ^{j₁} E_ρ^{j₂}
  Δ₂^{n−j₁−j₂} g`, `d_c(j) = c(c − 2)⋯(c − 2j + 2)`;
* `quadrantLaplacian_iterate_eqOn_of_laplacian_eq_zero` — the collapse in the proof of
  [PSS17, Theorem 3]: for `a = 2K₁`, `b = 2K₂` and `Δ₂^{μ+1} g = 0`,
  `(Δ₂ + aEᵣ + bE_ρ)^{μ+K₁+K₂} g = (2K₁)!! (2K₂)!! C(μ + K₁ + K₂, K₂) C(μ + K₁, K₁)
  Eᵣ^{K₁} E_ρ^{K₂} Δ₂^μ g`;
* `quadrantVekua_even`, `quadrantVekua_odd` — the two Vekua-type systems of [PSS17, Remark 2] for
  `A = (r⁻¹∂ᵣ)^{K₁}(ρ⁻¹∂_ρ)^{K₂} U`, `B = (∂ᵣr⁻¹)^{K₁}(∂_ρρ⁻¹)^{K₂} V` and
  `C = (∂ᵣr⁻¹)^{K₁}(ρ⁻¹∂_ρ)^{K₂} U`, `D = (r⁻¹∂ᵣ)^{K₁}(∂_ρρ⁻¹)^{K₂} V`, when `U + iV` is
  antiholomorphic (`∂ᵣU + ∂_ρV = 0`, `∂ᵣV − ∂_ρU = 0`);
* `planarLaplacian_quadrantRadialDeriv_iterate_eqOn`,
  `quadrantLaplacian_quadrantRadialDeriv_iterate_eqOn` — the induction step of the paper's proof
  of Lemma 2: `Δ₂ Eᵣ^{j₁} E_ρ^{j₂} Δ₂ᵐ g = Eᵣ^{j₁} E_ρ^{j₂} Δ₂ᵐ⁺¹ g − 2j₁ Eᵣ^{j₁+1} E_ρ^{j₂} Δ₂ᵐ g
  − 2j₂ Eᵣ^{j₁} E_ρ^{j₂+1} Δ₂ᵐ g`, and the same with `Δ₂ + aEᵣ + bE_ρ` and `a − 2j₁`, `b − 2j₂`;
* `sum_multinomial_three_succ` — the regrouping `T₁ + T₂ + T₃` of [PSS17, (6)] by Pascal's rule
  for trinomial coefficients.

The algebra runs in `Module.End ℝ (smoothOnZero Ξ)` as in `Calculus/PlanarVekua.lean`: the
operators in `r` commute with those in `ρ`, and `Δ₂ Eⱼ = Eⱼ Δ₂ − 2Eⱼ²`, so `add_smul_pow_eq_sum`
expands `((Δ₂ + aEᵣ) + bE_ρ)ⁿ` and then each `(Δ₂ + aEᵣ)ⁿ⁻ʲ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Nat

namespace ClassicalAnalysis

variable {Ξ : Set (Fin 2 → ℝ)}

/-! ## The operators -/

/-- `tⱼ⁻¹∂ₜⱼ` for `s = false`, `∂ₜⱼ tⱼ⁻¹` for `s = true`: the radial derivative of [PSS17, Lemma 2]
on `h ω^{s}` (`j = 0`) and `h ν^{s}` (`j = 1`). -/
def quadrantRadialDeriv (j : Fin 2) (s : Bool) : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → ℝ :=
  bif s then derivInvCoord j else invCoordDeriv j

@[simp]
theorem quadrantRadialDeriv_false (j : Fin 2) : quadrantRadialDeriv j false = invCoordDeriv j := rfl

@[simp]
theorem quadrantRadialDeriv_true (j : Fin 2) : quadrantRadialDeriv j true = derivInvCoord j := rfl

/-- **`Δ₂ + a Eᵣ + b E_ρ`**, the Laplacian of `ℝ^{p+q}` on `h(r, ρ) ω^{s₁} ν^{s₂} Pₖ(x) Pℓ(y)`
for `a = 2k + p − 1`, `b = 2ℓ + q − 1` ([PSS17, (5)]). -/
def quadrantLaplacian (a b : ℝ) (s₁ s₂ : Bool) (g : (Fin 2 → ℝ) → ℝ) : (Fin 2 → ℝ) → ℝ :=
  fun t => planarLaplacian g t + a * quadrantRadialDeriv 0 s₁ g t + b * quadrantRadialDeriv 1 s₂ g t

@[simp]
theorem quadrantLaplacian_zero (a b : ℝ) (s₁ s₂ : Bool) :
    quadrantLaplacian a b s₁ s₂ (0 : (Fin 2 → ℝ) → ℝ) = 0 := by
  funext t
  cases s₁ <;> cases s₂ <;> simp [quadrantLaplacian, planarLaplacian]

/-! ## The endomorphisms of `C^∞(Ξ)` -/

section Endo

variable (hΞ : IsOpen Ξ) (h₀ : ∀ t ∈ Ξ, t 0 ≠ 0) (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0)

private abbrev P0 := smoothOnZeroPartial Ξ hΞ 0
private abbrev P1 := smoothOnZeroPartial Ξ hΞ 1
private abbrev M0 := invCoordMul Ξ h₀
private abbrev M1 := invCoordMul Ξ h₁
private abbrev Lap := P0 hΞ * P0 hΞ + P1 hΞ * P1 hΞ

/-- The endomorphism realizing `quadrantRadialDeriv 0 s`. -/
private abbrev E0 (s : Bool) : Module.End ℝ (smoothOnZero Ξ) :=
  bif s then P0 hΞ * M0 h₀ else M0 h₀ * P0 hΞ

/-- The endomorphism realizing `quadrantRadialDeriv 1 s`. -/
private abbrev E1 (s : Bool) : Module.End ℝ (smoothOnZero Ξ) :=
  bif s then P1 hΞ * M1 h₁ else M1 h₁ * P1 hΞ

include hΞ h₀ in
private theorem realizesOn_radialDeriv0 (s : Bool) :
    RealizesOn Ξ (quadrantRadialDeriv 0 s) (E0 hΞ h₀ s) := by
  cases s
  · exact realizesOn_invCoordDeriv hΞ h₀
  · exact realizesOn_derivInvCoord hΞ h₀

include hΞ h₁ in
private theorem realizesOn_radialDeriv1 (s : Bool) :
    RealizesOn Ξ (quadrantRadialDeriv 1 s) (E1 hΞ h₁ s) := by
  cases s
  · exact realizesOn_invCoordDeriv hΞ h₁
  · exact realizesOn_derivInvCoord hΞ h₁

include hΞ h₀ h₁ in
private theorem realizesOn_quadrantLaplacian (a b : ℝ) (s₁ s₂ : Bool) :
    RealizesOn Ξ (quadrantLaplacian a b s₁ s₂)
      (Lap hΞ + a • E0 hΞ h₀ s₁ + b • E1 hΞ h₁ s₂) := by
  have h := (((realizesOn_planarLaplacian hΞ).add ((realizesOn_radialDeriv0 hΞ h₀ s₁).smul a)).add
    ((realizesOn_radialDeriv1 hΞ h₁ s₂).smul b))
  intro f F hf t ht
  have := h hf ht
  simpa [quadrantLaplacian, smul_eq_mul] using this

/-! ### The commutation relations -/

include hΞ h₀ in
private theorem p0_m0 : P0 hΞ * M0 h₀ = M0 h₀ * P0 hΞ - M0 h₀ * M0 h₀ :=
  smoothOnZeroPartial_mul_invCoordMul hΞ h₀

include hΞ h₁ in
private theorem p1_m1 : P1 hΞ * M1 h₁ = M1 h₁ * P1 hΞ - M1 h₁ * M1 h₁ :=
  smoothOnZeroPartial_mul_invCoordMul hΞ h₁

include hΞ h₀ h₁ in
/-- The operators in `t₁` commute with those in `t₂`. -/
private theorem commute_cross :
    Commute (P0 hΞ) (P1 hΞ) ∧ Commute (P0 hΞ) (M1 h₁) ∧ Commute (M0 h₀) (P1 hΞ) ∧
      Commute (M0 h₀) (M1 h₁) :=
  ⟨smoothOnZeroPartial_comm hΞ 0 1, smoothOnZeroPartial_mul_invCoordMul_of_ne hΞ h₁ (by decide),
    (smoothOnZeroPartial_mul_invCoordMul_of_ne hΞ h₀ (by decide)).symm, smoothMul_comm _ _⟩

omit hΞ h₀ h₁ in
private theorem commute_mul_mul {R : Type*} [Semigroup R] {a b c d : R} (hac : Commute a c)
    (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d) : Commute (a * b) (c * d) :=
  (hac.mul_right had).mul_left (hbc.mul_right hbd)

include hΞ h₀ h₁ in
private theorem commute_E0_E1 (s₁ s₂ : Bool) : Commute (E0 hΞ h₀ s₁) (E1 hΞ h₁ s₂) := by
  obtain ⟨c1, c2, c3, c4⟩ := commute_cross hΞ h₀ h₁
  cases s₁ <;> cases s₂ <;> simp only [Bool.cond_false, Bool.cond_true]
  · exact commute_mul_mul c4 c3 c2 c1
  · exact commute_mul_mul c3 c4 c1 c2
  · exact commute_mul_mul c2 c1 c4 c3
  · exact commute_mul_mul c1 c2 c3 c4

include hΞ h₀ h₁ in
/-- `Δ₂ E = E Δ₂ − 2E²` for `E` a radial derivative in `t₁`. -/
private theorem lap_E0 (s : Bool) :
    Lap hΞ * E0 hΞ h₀ s = E0 hΞ h₀ s * Lap hΞ - 2 • (E0 hΞ h₀ s * E0 hΞ h₀ s) := by
  obtain ⟨c1, c2, c3, c4⟩ := commute_cross hΞ h₀ h₁
  cases s
  · have h1 := mul_mul_pow_mul_eq (R := Module.End ℝ (smoothOnZero Ξ)) (p0_m0 hΞ h₀) 1
    have hc : Commute (P1 hΞ * P1 hΞ) (M0 h₀ * P0 hΞ) :=
      commute_mul_mul c3.symm c1.symm c3.symm c1.symm
    simp only [pow_one, mul_one, Nat.reduceAdd, pow_two] at h1
    simp only [Bool.cond_false]
    rw [add_mul, h1, hc.eq, mul_add]
    abel
  · have h1 := mul_mul_pow_mul_eq' (R := Module.End ℝ (smoothOnZero Ξ)) (p0_m0 hΞ h₀) 1
    have hc : Commute (P1 hΞ * P1 hΞ) (P0 hΞ * M0 h₀) :=
      commute_mul_mul c1.symm c3.symm c1.symm c3.symm
    simp only [pow_one, mul_one, Nat.reduceAdd, pow_two] at h1
    simp only [Bool.cond_true]
    rw [add_mul, h1, hc.eq, mul_add]
    abel

include hΞ h₀ h₁ in
/-- `Δ₂ E = E Δ₂ − 2E²` for `E` a radial derivative in `t₂`. -/
private theorem lap_E1 (s : Bool) :
    Lap hΞ * E1 hΞ h₁ s = E1 hΞ h₁ s * Lap hΞ - 2 • (E1 hΞ h₁ s * E1 hΞ h₁ s) := by
  obtain ⟨c1, c2, c3, c4⟩ := commute_cross hΞ h₀ h₁
  cases s
  · have h1 := mul_mul_pow_mul_eq (R := Module.End ℝ (smoothOnZero Ξ)) (p1_m1 hΞ h₁) 1
    have hc : Commute (P0 hΞ * P0 hΞ) (M1 h₁ * P1 hΞ) := commute_mul_mul c2 c1 c2 c1
    simp only [pow_one, mul_one, Nat.reduceAdd, pow_two] at h1
    simp only [Bool.cond_false]
    rw [add_mul, hc.eq, h1, mul_add]
    abel
  · have h1 := mul_mul_pow_mul_eq' (R := Module.End ℝ (smoothOnZero Ξ)) (p1_m1 hΞ h₁) 1
    have hc : Commute (P0 hΞ * P0 hΞ) (P1 hΞ * M1 h₁) := commute_mul_mul c1 c2 c1 c2
    simp only [pow_one, mul_one, Nat.reduceAdd, pow_two] at h1
    simp only [Bool.cond_true]
    rw [add_mul, hc.eq, h1, mul_add]
    abel

include hΞ h₀ h₁ in
/-- `(Δ₂ + aE₀) E₁ = E₁ (Δ₂ + aE₀) − 2E₁²`. -/
private theorem lapE0_E1 (a : ℝ) (s₁ s₂ : Bool) :
    (Lap hΞ + a • E0 hΞ h₀ s₁) * E1 hΞ h₁ s₂ =
      E1 hΞ h₁ s₂ * (Lap hΞ + a • E0 hΞ h₀ s₁) - 2 • (E1 hΞ h₁ s₂ * E1 hΞ h₁ s₂) := by
  rw [add_mul, lap_E1 hΞ h₀ h₁, smul_mul_assoc, (commute_E0_E1 hΞ h₀ h₁ s₁ s₂).eq]
  simp only [mul_add, mul_smul_comm]
  abel


omit hΞ h₀ h₁ in
/-- `L Eʲ = Eʲ L − 2j Eʲ⁺¹` in a ring where `L E = E L − 2E²`. -/
private theorem mul_pow_eq_pow_mul_sub_of_mul_eq {R : Type*} [Ring R] [Algebra ℝ R] {L E : R}
    (h : L * E = E * L - 2 • (E * E)) (j : ℕ) :
    L * E ^ j = E ^ j * L - (2 * j : ℝ) • E ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ih, sub_mul, mul_assoc, h]
    simp only [mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc, ← pow_succ]
    push_cast
    module

omit hΞ h₀ h₁ in
/-- `L E^{j₁} F^{j₂} Lᵐ = E^{j₁} F^{j₂} Lᵐ⁺¹ − 2j₁ E^{j₁+1} F^{j₂} Lᵐ − 2j₂ E^{j₁} F^{j₂+1} Lᵐ` and
`(L + aE + bF) E^{j₁} F^{j₂} Lᵐ = E^{j₁} F^{j₂} Lᵐ⁺¹ + (a − 2j₁) E^{j₁+1} F^{j₂} Lᵐ
+ (b − 2j₂) E^{j₁} F^{j₂+1} Lᵐ` in a ring where `L E = E L − 2E²`, `L F = F L − 2F²` and `E`, `F`
commute. -/
private theorem mul_monomial_eq {R : Type*} [Ring R] [Algebra ℝ R] {L E F : R}
    (hE : L * E = E * L - 2 • (E * E)) (hF : L * F = F * L - 2 • (F * F)) (c : Commute E F)
    (a b : ℝ) (j₁ j₂ m : ℕ) :
    L * (E ^ j₁ * F ^ j₂ * L ^ m) = E ^ j₁ * F ^ j₂ * L ^ (m + 1) -
        (2 * j₁ : ℝ) • (E ^ (j₁ + 1) * F ^ j₂ * L ^ m) -
        (2 * j₂ : ℝ) • (E ^ j₁ * F ^ (j₂ + 1) * L ^ m) ∧
      (L + a • E + b • F) * (E ^ j₁ * F ^ j₂ * L ^ m) = E ^ j₁ * F ^ j₂ * L ^ (m + 1) +
        (a - 2 * j₁) • (E ^ (j₁ + 1) * F ^ j₂ * L ^ m) +
        (b - 2 * j₂) • (E ^ j₁ * F ^ (j₂ + 1) * L ^ m) := by
  have h0 : L * (E ^ j₁ * F ^ j₂ * L ^ m) = E ^ j₁ * F ^ j₂ * L ^ (m + 1) -
      (2 * j₁ : ℝ) • (E ^ (j₁ + 1) * F ^ j₂ * L ^ m) -
      (2 * j₂ : ℝ) • (E ^ j₁ * F ^ (j₂ + 1) * L ^ m) := by
    rw [← mul_assoc, ← mul_assoc, mul_pow_eq_pow_mul_sub_of_mul_eq hE, sub_mul, mul_assoc _ L,
      mul_pow_eq_pow_mul_sub_of_mul_eq hF, pow_succ' L m]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module
  refine ⟨h0, ?_⟩
  have h1 : E * (E ^ j₁ * F ^ j₂ * L ^ m) = E ^ (j₁ + 1) * F ^ j₂ * L ^ m := by
    rw [pow_succ', mul_assoc, mul_assoc, mul_assoc]
  have h2 : F * (E ^ j₁ * F ^ j₂ * L ^ m) = E ^ j₁ * F ^ (j₂ + 1) * L ^ m := by
    rw [← mul_assoc, ← mul_assoc, (c.symm.pow_right j₁).eq, mul_assoc (E ^ j₁) F, ← pow_succ']
  rw [add_mul, add_mul, h0, smul_mul_assoc, smul_mul_assoc, h1, h2]
  module


omit hΞ h₀ h₁ in
/-- The value at a point of `(∑ᵢ aᵢ • Tᵢ) F`. -/
private theorem sum_smul_apply {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (T : ι → Module.End ℝ (smoothOnZero Ξ)) (F : smoothOnZero Ξ) (t : Fin 2 → ℝ) :
    ((∑ i ∈ S, c i • T i) F : (Fin 2 → ℝ) → ℝ) t = ∑ i ∈ S, c i * (T i F : (Fin 2 → ℝ) → ℝ) t := by
  rw [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  rfl

include hΞ h₀ h₁ in
/-- **The expansion of `(Δ₂ + aE₀ + bE₁)ⁿ`** in `C^∞(Ξ)`. -/
private theorem pow_eq_sum (a b : ℝ) (s₁ s₂ : Bool) (n : ℕ) :
    (Lap hΞ + a • E0 hΞ h₀ s₁ + b • E1 hΞ h₁ s₂) ^ n =
      ∑ j₂ ∈ Finset.range (n + 1), ∑ j₁ ∈ Finset.range (n - j₂ + 1),
        ((n.choose j₂ : ℝ) * (n - j₂).choose j₁ * lemmaTwoCoeff a j₁ * lemmaTwoCoeff b j₂) •
          (E0 hΞ h₀ s₁ ^ j₁ * E1 hΞ h₁ s₂ ^ j₂ * Lap hΞ ^ (n - j₂ - j₁)) := by
  rw [add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) b (lapE0_E1 hΞ h₀ h₁ a s₁ s₂) n]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [add_smul_pow_eq_sum (R := Module.End ℝ (smoothOnZero Ξ)) a (lap_E0 hΞ h₀ h₁ s₁) (n - j₂),
      Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [mul_smul_comm, smul_smul, ← mul_assoc (E1 hΞ h₁ s₂ ^ j₂),
    ← ((commute_E0_E1 hΞ h₀ h₁ s₁ s₂).pow_pow j₁ j₂).eq, lemmaTwoCoeff, lemmaTwoCoeff]
  congr 1
  ring

end Endo

section Expansion

variable (hΞ : IsOpen Ξ) (h₀ : ∀ t ∈ Ξ, t 0 ≠ 0) (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0)
  {g : (Fin 2 → ℝ) → ℝ} (hg : ContDiffOn ℝ ∞ g Ξ)
include hΞ h₀ h₁ hg

/-- **[PSS17, Lemma 2], in the quadrant**: on `Ξ`,
`(Δ₂ + aEᵣ + bE_ρ)ⁿ g = ∑_{j₂ ≤ n} ∑_{j₁ ≤ n − j₂} C(n, j₂) C(n − j₂, j₁) dₐ(j₁) d_b(j₂)
Eᵣ^{j₁} E_ρ^{j₂} Δ₂^{n−j₂−j₁} g`. -/
theorem quadrantLaplacian_iterate_eqOn (a b : ℝ) (s₁ s₂ : Bool) (n : ℕ) :
    EqOn ((quadrantLaplacian a b s₁ s₂)^[n] g) (fun t => ∑ j₂ ∈ Finset.range (n + 1),
      ∑ j₁ ∈ Finset.range (n - j₂ + 1),
        (n.choose j₂ : ℝ) * (n - j₂).choose j₁ * lemmaTwoCoeff a j₁ * lemmaTwoCoeff b j₂ *
          (quadrantRadialDeriv 0 s₁)^[j₁]
              ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[n - j₂ - j₁] g)) t)
      Ξ := by
  intro t ht
  rw [((realizesOn_quadrantLaplacian hΞ h₀ h₁ a b s₁ s₂).iterate n).apply hg ht,
    pow_eq_sum hΞ h₀ h₁, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j₂ _ => ?_
  rw [sum_smul_apply]
  refine Finset.sum_congr rfl fun j₁ _ => ?_
  rw [((((realizesOn_radialDeriv0 hΞ h₀ s₁).iterate j₁).comp
    ((realizesOn_radialDeriv1 hΞ h₁ s₂).iterate j₂)).comp
      ((realizesOn_planarLaplacian hΞ).iterate _)).apply hg ht]


/-- **[PSS17, proof of Lemma 2], by Lemma 1 (i)–(iv)**: on `Ξ`,
`Δ₂ (Eᵣ^{j₁} E_ρ^{j₂} Δ₂ᵐ g) = Eᵣ^{j₁} E_ρ^{j₂} Δ₂ᵐ⁺¹ g − 2j₁ Eᵣ^{j₁+1} E_ρ^{j₂} Δ₂ᵐ g
− 2j₂ Eᵣ^{j₁} E_ρ^{j₂+1} Δ₂ᵐ g`. -/
theorem planarLaplacian_quadrantRadialDeriv_iterate_eqOn (s₁ s₂ : Bool) (j₁ j₂ m : ℕ) :
    EqOn (planarLaplacian ((quadrantRadialDeriv 0 s₁)^[j₁]
        ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[m] g))))
      (fun t => (quadrantRadialDeriv 0 s₁)^[j₁]
          ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[m + 1] g)) t -
        2 * j₁ * (quadrantRadialDeriv 0 s₁)^[j₁ + 1]
          ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[m] g)) t -
        2 * j₂ * (quadrantRadialDeriv 0 s₁)^[j₁]
          ((quadrantRadialDeriv 1 s₂)^[j₂ + 1] (planarLaplacian^[m] g)) t) Ξ := by
  intro t ht
  have r := fun i₁ i₂ i => ((((realizesOn_radialDeriv0 hΞ h₀ s₁).iterate i₁).comp
    ((realizesOn_radialDeriv1 hΞ h₁ s₂).iterate i₂)).comp
      ((realizesOn_planarLaplacian hΞ).iterate i)).apply hg ht
  beta_reduce
  rw [r j₁ j₂ (m + 1), r (j₁ + 1) j₂ m, r j₁ (j₂ + 1) m,
    ((realizesOn_planarLaplacian hΞ).comp ((((realizesOn_radialDeriv0 hΞ h₀ s₁).iterate j₁).comp
      ((realizesOn_radialDeriv1 hΞ h₁ s₂).iterate j₂)).comp
        ((realizesOn_planarLaplacian hΞ).iterate m))).apply hg ht,
    (mul_monomial_eq (R := Module.End ℝ (smoothOnZero Ξ)) (lap_E0 hΞ h₀ h₁ s₁)
      (lap_E1 hΞ h₀ h₁ s₂) (commute_E0_E1 hΞ h₀ h₁ s₁ s₂) 0 0 j₁ j₂ m).1]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Submodule.coe_sub,
    Submodule.coe_smul_of_tower, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- **[PSS17, proof of Lemma 2], with (5)**: on `Ξ`,
`(Δ₂ + aEᵣ + bE_ρ)(Eᵣ^{j₁} E_ρ^{j₂} Δ₂ᵐ g) = Eᵣ^{j₁} E_ρ^{j₂} Δ₂ᵐ⁺¹ g
+ (a − 2j₁) Eᵣ^{j₁+1} E_ρ^{j₂} Δ₂ᵐ g + (b − 2j₂) Eᵣ^{j₁} E_ρ^{j₂+1} Δ₂ᵐ g`. -/
theorem quadrantLaplacian_quadrantRadialDeriv_iterate_eqOn (a b : ℝ) (s₁ s₂ : Bool)
    (j₁ j₂ m : ℕ) :
    EqOn (quadrantLaplacian a b s₁ s₂ ((quadrantRadialDeriv 0 s₁)^[j₁]
        ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[m] g))))
      (fun t => (quadrantRadialDeriv 0 s₁)^[j₁]
          ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[m + 1] g)) t +
        (a - 2 * j₁) * (quadrantRadialDeriv 0 s₁)^[j₁ + 1]
          ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[m] g)) t +
        (b - 2 * j₂) * (quadrantRadialDeriv 0 s₁)^[j₁]
          ((quadrantRadialDeriv 1 s₂)^[j₂ + 1] (planarLaplacian^[m] g)) t) Ξ := by
  intro t ht
  have r := fun i₁ i₂ i => ((((realizesOn_radialDeriv0 hΞ h₀ s₁).iterate i₁).comp
    ((realizesOn_radialDeriv1 hΞ h₁ s₂).iterate i₂)).comp
      ((realizesOn_planarLaplacian hΞ).iterate i)).apply hg ht
  beta_reduce
  rw [r j₁ j₂ (m + 1), r (j₁ + 1) j₂ m, r j₁ (j₂ + 1) m,
    ((realizesOn_quadrantLaplacian hΞ h₀ h₁ a b s₁ s₂).comp
      ((((realizesOn_radialDeriv0 hΞ h₀ s₁).iterate j₁).comp
        ((realizesOn_radialDeriv1 hΞ h₁ s₂).iterate j₂)).comp
          ((realizesOn_planarLaplacian hΞ).iterate m))).apply hg ht,
    (mul_monomial_eq (R := Module.End ℝ (smoothOnZero Ξ)) (lap_E0 hΞ h₀ h₁ s₁)
      (lap_E1 hΞ h₀ h₁ s₂) (commute_E0_E1 hΞ h₀ h₁ s₁ s₂) a b j₁ j₂ m).2]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply, smul_eq_mul]


/-- **The iterates of `Δ₂ + aEᵣ + bE_ρ` keep `g` smooth on `Ξ`.** -/
theorem contDiffOn_quadrantLaplacian_iterate (a b : ℝ) (s₁ s₂ : Bool) (n : ℕ) :
    ContDiffOn ℝ ∞ ((quadrantLaplacian a b s₁ s₂)^[n] g) Ξ :=
  contDiffOn_of_eqOn (((realizesOn_quadrantLaplacian hΞ h₀ h₁ a b s₁ s₂).iterate n)
    (eqOn_smoothOnZeroOf g hg))

/-- **`Eᵣ^{j₁} E_ρ^{j₂} Δ₂ⁱ g` is smooth on `Ξ`.** -/
theorem contDiffOn_quadrantRadialDeriv_iterate (s₁ s₂ : Bool) (j₁ j₂ i : ℕ) :
    ContDiffOn ℝ ∞
        ((quadrantRadialDeriv 0 s₁)^[j₁]
            ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[i] g))) Ξ :=
  contDiffOn_of_eqOn (((((realizesOn_radialDeriv0 hΞ h₀ s₁).iterate j₁).comp
    ((realizesOn_radialDeriv1 hΞ h₁ s₂).iterate j₂)).comp
      ((realizesOn_planarLaplacian hΞ).iterate i)) (eqOn_smoothOnZeroOf g hg))


omit hΞ h₀ h₁ hg in
/-- A realized operator kills a function vanishing on `Ξ`. -/
private theorem eqOn_zero_of_realizesOn {op : ((Fin 2 → ℝ) → ℝ) → (Fin 2 → ℝ) → ℝ}
    {T : Module.End ℝ (smoothOnZero Ξ)} (h : RealizesOn Ξ op T) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ∀ t ∈ Ξ, f t = 0) : ∀ t ∈ Ξ, op f t = 0 := fun t ht => by
  have := h (f := f) (F := 0) (fun s hs => by rw [hf s hs]; rfl) ht
  rw [this, map_zero]
  rfl

/-- **The collapse in the proof of [PSS17, Theorem 3], in the quadrant**: for `Δ₂^{μ+1} g = 0` on
`Ξ`, `(Δ₂ + 2K₁Eᵣ + 2K₂E_ρ)^{μ+K₁+K₂} g = d(K₁) d(K₂) C(μ + K₁ + K₂, K₂) C(μ + K₁, K₁)
Eᵣ^{K₁} E_ρ^{K₂} Δ₂^μ g`, `d(K) = (2K)!!`: the other terms of the expansion have a power of `Δ₂`
above `μ` or a vanishing coefficient. -/
theorem quadrantLaplacian_iterate_eqOn_of_laplacian_eq_zero (μ K₁ K₂ : ℕ)
    (h : ∀ t ∈ Ξ, planarLaplacian^[μ + 1] g t = 0) (s₁ s₂ : Bool) :
    EqOn ((quadrantLaplacian (2 * K₁) (2 * K₂) s₁ s₂)^[μ + K₁ + K₂] g)
      (fun t => lemmaTwoCoeff (2 * K₁) K₁ * lemmaTwoCoeff (2 * K₂) K₂ *
        (μ + K₁ + K₂).choose K₂ * (μ + K₁).choose K₁ *
          (quadrantRadialDeriv 0 s₁)^[K₁]
              ((quadrantRadialDeriv 1 s₂)^[K₂] (planarLaplacian^[μ] g)) t) Ξ := by
  intro t ht
  rw [quadrantLaplacian_iterate_eqOn hΞ h₀ h₁ hg _ _ s₁ s₂ _ ht]
  beta_reduce
  -- the terms with a power of `Δ₂` above `μ` vanish
  have hz : ∀ j₁ j₂ m, μ + 1 ≤ m →
      (quadrantRadialDeriv 0 s₁)^[j₁]
          ((quadrantRadialDeriv 1 s₂)^[j₂] (planarLaplacian^[m] g)) t = 0 := by
    intro j₁ j₂ m hm
    have hL : ∀ t ∈ Ξ, planarLaplacian^[m] g t = 0 := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      rw [add_comm]
      intro s hs
      rw [Function.iterate_add_apply]
      exact eqOn_zero_of_realizesOn ((realizesOn_planarLaplacian hΞ).iterate d) h s hs
    exact eqOn_zero_of_realizesOn (((realizesOn_radialDeriv0 hΞ h₀ s₁).iterate j₁).comp
      ((realizesOn_radialDeriv1 hΞ h₁ s₂).iterate j₂)) hL t ht
  rw [Finset.sum_eq_single K₂]
  · rw [Finset.sum_eq_single K₁]
    · rw [show μ + K₁ + K₂ - K₂ = μ + K₁ by omega, show μ + K₁ - K₁ = μ by omega]
      ring
    · intro j₁ hj₁ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hz _ _ _ (by omega), mul_zero]
      · rw [lemmaTwoCoeff_two_mul_eq_zero hgt]; ring
    · intro hK; exact absurd (Finset.mem_range.2 (by omega)) hK
  · intro j₂ hj₂ hne
    refine Finset.sum_eq_zero fun j₁ hj₁ => ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases le_or_gt j₁ K₁ with hle | hgt'
      · rw [hz _ _ _ (by have := Finset.mem_range.1 hj₁; omega), mul_zero]
      · rw [lemmaTwoCoeff_two_mul_eq_zero hgt']; ring
    · rw [lemmaTwoCoeff_two_mul_eq_zero hgt]; ring
  · intro hK; exact absurd (Finset.mem_range.2 (by omega)) hK

end Expansion

/-- **[PSS17, proof of Theorem 3]**: for `p` odd, `D(j, 0) = ∏_{s=1}^{j} (2k + p − (2s − 1))`
vanishes for `j ≥ k + (p + 1)/2`. -/
theorem prod_Icc_two_mul_add_sub_eq_zero {p k j : ℕ} (hp : Odd p) (hj : k + (p + 1) / 2 ≤ j) :
    ∏ s ∈ Finset.Icc 1 j, ((2 * k + p : ℝ) - (2 * s - 1)) = 0 := by
  obtain ⟨P, rfl⟩ := hp
  refine Finset.prod_eq_zero (i := k + P + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) ?_
  push_cast; ring


/-! ## The regrouping of [PSS17, (6)] -/

/-- `C(x; x, y, z) = (x + y + z)!/(x! y! z!)`. -/
private theorem multinomial_three_eq (x y z : ℕ) :
    (Nat.multinomial Finset.univ ![x, y, z] : ℝ) = (x + y + z)! / (x ! * y ! * z !) := by
  have hs := Nat.multinomial_spec Finset.univ ![x, y, z]
  simp only [Fin.prod_univ_three, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hs
  rw [eq_div_iff (by positivity), mul_comm]
  exact_mod_cast hs

/-- `(x − 1)! = x!/x` for `x ≥ 1`. -/
private theorem factorial_pred_eq {x : ℕ} (hx : 1 ≤ x) : ((x - 1)! : ℝ) = x ! / x := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Pascal's rule for trinomial coefficients**, the three terms written as they arise in
[PSS17, (6)]: for `a + b ≤ n + 1`, `c = n + 1 − a − b`,
`C(n; a, b, c − 1) + C(n; a − 1, b, c) + C(n; a, b − 1, c) = C(n + 1; a, b, c)`, a term with an
index `−1` being `0`. -/
private theorem multinomial_three_pascal {n a b : ℕ} (h : a + b ≤ n + 1) :
    ((if a + b ≤ n then (Nat.multinomial Finset.univ ![a, b, n - a - b] : ℝ) else 0) +
      (if 1 ≤ a then (Nat.multinomial Finset.univ ![a - 1, b, n + 1 - a - b] : ℝ) else 0) +
      (if 1 ≤ b then (Nat.multinomial Finset.univ ![a, b - 1, n + 1 - a - b] : ℝ) else 0)) =
      Nat.multinomial Finset.univ ![a, b, n + 1 - a - b] := by
  set c := n + 1 - a - b with hc
  have hsum : (a : ℝ) + b + c = n + 1 := by
    have : a + b + c = n + 1 := by omega
    exact_mod_cast this
  have hD : (a ! * b ! * c ! : ℝ) ≠ 0 := by positivity
  have e1 : (if a + b ≤ n then (Nat.multinomial Finset.univ ![a, b, n - a - b] : ℝ) else 0) =
      c * n ! / (a ! * b ! * c !) := by
    split_ifs with h1
    · have hc1 : 1 ≤ c := by omega
      rw [multinomial_three_eq, show n - a - b = c - 1 by omega, factorial_pred_eq hc1,
        show a + b + (c - 1) = n by omega]
      have : (c : ℝ) ≠ 0 := by exact_mod_cast (by omega : c ≠ 0)
      field_simp
    · rw [show c = 0 by omega]; simp
  have e2 : (if 1 ≤ a then (Nat.multinomial Finset.univ ![a - 1, b, c] : ℝ) else 0) =
      a * n ! / (a ! * b ! * c !) := by
    split_ifs with h1
    · rw [multinomial_three_eq, factorial_pred_eq h1, show a - 1 + b + c = n by omega]
      have : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      field_simp
    · rw [show a = 0 by omega]; simp
  have e3 : (if 1 ≤ b then (Nat.multinomial Finset.univ ![a, b - 1, c] : ℝ) else 0) =
      b * n ! / (a ! * b ! * c !) := by
    split_ifs with h1
    · rw [multinomial_three_eq, factorial_pred_eq h1, show a + (b - 1) + c = n by omega]
      have : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
      field_simp
    · rw [show b = 0 by omega]; simp
  rw [e1, e2, e3, multinomial_three_eq, show a + b + c = n + 1 by omega, Nat.factorial_succ,
    ← add_div, ← add_div]
  push_cast
  congr 1
  linear_combination (n ! : ℝ) * hsum

/-- **The regrouping of [PSS17, proof of Lemma 2]**: with
`T₁ = ∑_{j₁+j₂≤n} C(n; j₁, j₂, n − j₁ − j₂) c(j₁, j₂) w(j₁, j₂)`,
`T₂ = ∑_{j₁+j₂≤n+1, j₁≥1} C(n; j₁ − 1, j₂, n + 1 − j₁ − j₂) c(j₁, j₂) w(j₁, j₂)` and
`T₃ = ∑_{j₁+j₂≤n+1, j₂≥1} C(n; j₁, j₂ − 1, n + 1 − j₁ − j₂) c(j₁, j₂) w(j₁, j₂)`,
`T₁ + T₂ + T₃ = ∑_{j₁+j₂≤n+1} C(n + 1; j₁, j₂, n + 1 − j₁ − j₂) c(j₁, j₂) w(j₁, j₂)`, for any
`c`, `w` (Pascal's rule `multinomial_three_pascal`). -/
theorem sum_multinomial_three_succ (n : ℕ) (c w : ℕ → ℕ → ℝ) :
    (∑ j ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun j => j.1 + j.2 ≤ n),
        (Nat.multinomial Finset.univ ![j.1, j.2, n - j.1 - j.2] : ℝ) * c j.1 j.2 * w j.1 j.2) +
      (∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
          (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.1),
        (Nat.multinomial Finset.univ ![j.1 - 1, j.2, n + 1 - j.1 - j.2] : ℝ) * c j.1 j.2 *
          w j.1 j.2) +
      (∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
          (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.2),
        (Nat.multinomial Finset.univ ![j.1, j.2 - 1, n + 1 - j.1 - j.2] : ℝ) * c j.1 j.2 *
          w j.1 j.2) =
    ∑ j ∈ (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
        (fun j => j.1 + j.2 ≤ n + 1),
      (Nat.multinomial Finset.univ ![j.1, j.2, n + 1 - j.1 - j.2] : ℝ) * c j.1 j.2 * w j.1 j.2 := by
  have h1 : (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun j => j.1 + j.2 ≤ n) =
      ((Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
        (fun j => j.1 + j.2 ≤ n + 1)).filter (fun j => j.1 + j.2 ≤ n) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have h2 : (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
      (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.1) =
      ((Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
        (fun j => j.1 + j.2 ≤ n + 1)).filter (fun j => 1 ≤ j.1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have h3 : (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
      (fun j => j.1 + j.2 ≤ n + 1 ∧ 1 ≤ j.2) =
      ((Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
        (fun j => j.1 + j.2 ≤ n + 1)).filter (fun j => 1 ≤ j.2) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  rw [h1, h2, h3]
  generalize hS : (Finset.range (n + 1 + 1) ×ˢ Finset.range (n + 1 + 1)).filter
    (fun j => j.1 + j.2 ≤ n + 1) = S
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j.1 + j.2 ≤ n + 1 := by rw [← hS] at hj; exact (Finset.mem_filter.1 hj).2
  rw [← multinomial_three_pascal hj']
  split_ifs <;> ring



/-! ## The biaxial Vekua systems -/

section VekuaRing

variable {R : Type*} [Ring R] {p₀ m₀ p₁ m₁ : R}

/-- `∂(M∂)ᴷ = (∂M)ᴷ∂` ([PS10, Lemma 1 (iii)] in a ring). -/
private theorem mul_pow_mul (K : ℕ) : p₀ * (m₀ * p₀) ^ K = (p₀ * m₀) ^ K * p₀ :=
  (pow_mul_mul_eq_mul_mul_pow p₀ m₀ K).symm

/-- `∂(∂M)ᴷ = (M∂)ᴷ∂ − 2K M(∂M)ᴷ` ([PS10, Lemma 1 (iv)] in a ring). -/
private theorem mul_pow_mul' (h : p₀ * m₀ = m₀ * p₀ - m₀ * m₀) (K : ℕ) :
    p₀ * (p₀ * m₀) ^ K = (m₀ * p₀) ^ K * p₀ - (2 * K) • (m₀ * (p₀ * m₀) ^ K) := by
  rw [← pow_mul_sub_mul_pow_eq h K]; abel

end VekuaRing

section Vekua

/-- `r⁻¹∂ᵣ`, `∂ᵣr⁻¹`, `ρ⁻¹∂_ρ`, `∂_ρρ⁻¹` on `C^∞(Ξ)`. -/
private abbrev Ra (hΞ : IsOpen Ξ) (h₀ : ∀ t ∈ Ξ, t 0 ≠ 0) := M0 h₀ * P0 hΞ
private abbrev Rb (hΞ : IsOpen Ξ) (h₀ : ∀ t ∈ Ξ, t 0 ≠ 0) := P0 hΞ * M0 h₀
private abbrev Sa (hΞ : IsOpen Ξ) (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0) := M1 h₁ * P1 hΞ
private abbrev Sb (hΞ : IsOpen Ξ) (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0) := P1 hΞ * M1 h₁

variable (hΞ : IsOpen Ξ) (h₀ : ∀ t ∈ Ξ, t 0 ≠ 0) (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0)
variable {U V : (Fin 2 → ℝ) → ℝ} (hU : ContDiffOn ℝ ∞ U Ξ) (hV : ContDiffOn ℝ ∞ V Ξ)
  (hc₁ : ∀ t ∈ Ξ, coordDeriv 0 U t + coordDeriv 1 V t = 0)
  (hc₂ : ∀ t ∈ Ξ, coordDeriv 0 V t - coordDeriv 1 U t = 0)

include hΞ hU hV hc₁ hc₂ in
/-- The antiholomorphy of `U + iV` in `C^∞(Ξ)`: `∂ᵣU = −∂_ρV`, `∂ᵣV = ∂_ρU`. -/
private theorem antiCR_endo :
    P0 hΞ (smoothOnZeroOf U hU) = -P1 hΞ (smoothOnZeroOf V hV) ∧
      P0 hΞ (smoothOnZeroOf V hV) = P1 hΞ (smoothOnZeroOf U hU) := by
  have r := fun (j : Fin 2) (w : (Fin 2 → ℝ) → ℝ) (hw : ContDiffOn ℝ ∞ w Ξ) {t} (ht : t ∈ Ξ) =>
    (realizesOn_coordDeriv hΞ j).apply hw ht
  constructor
  · ext t
    by_cases ht : t ∈ Ξ
    · have := hc₁ t ht
      rw [r 0 U hU ht, r 1 V hV ht] at this
      rw [Submodule.coe_neg, Pi.neg_apply]
      exact eq_neg_of_add_eq_zero_left this
    · rw [Submodule.coe_neg, Pi.neg_apply, smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht,
        smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht, neg_zero]
  · ext t
    by_cases ht : t ∈ Ξ
    · have := hc₂ t ht
      rw [r 0 V hV ht, r 1 U hU ht] at this
      exact sub_eq_zero.1 this
    · rw [smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht,
        smoothOnZeroPartial_apply_of_notMem hΞ _ _ ht]

include hΞ hU hV hc₁ hc₂ in
/-- **An antiholomorphic pair is harmonic**: `Δ₂U = Δ₂V = 0` on `Ξ`. -/
private theorem planarLaplacian_eq_zero_of_antiCauchyRiemann :
    (∀ t ∈ Ξ, planarLaplacian U t = 0) ∧ ∀ t ∈ Ξ, planarLaplacian V t = 0 := by
  obtain ⟨h₁', h₂'⟩ := harmonic_of_cauchyRiemann hΞ hU hV (i := 1) (j := 0)
    (fun t ht => by linarith [hc₂ t ht]) (fun t ht => by linarith [hc₁ t ht])
  exact ⟨fun t ht => by rw [planarLaplacian, add_comm]; exact h₁' t ht,
    fun t ht => by rw [planarLaplacian, add_comm]; exact h₂' t ht⟩

include hΞ h₀ h₁ in
/-- The pointwise relations of the operators of `C^∞(Ξ)` used for the Vekua systems. -/
private theorem vekua_relations (K₁ K₂ : ℕ) :
    (∀ x, P0 hΞ ((Ra hΞ h₀ ^ K₁) x) = (Rb hΞ h₀ ^ K₁) (P0 hΞ x)) ∧
    (∀ x, P0 hΞ ((Rb hΞ h₀ ^ K₁) x) =
      (Ra hΞ h₀ ^ K₁) (P0 hΞ x) - (2 * K₁) • M0 h₀ ((Rb hΞ h₀ ^ K₁) x)) ∧
    (∀ x, P1 hΞ ((Sa hΞ h₁ ^ K₂) x) = (Sb hΞ h₁ ^ K₂) (P1 hΞ x)) ∧
    (∀ x, P1 hΞ ((Sb hΞ h₁ ^ K₂) x) =
      (Sa hΞ h₁ ^ K₂) (P1 hΞ x) - (2 * K₂) • M1 h₁ ((Sb hΞ h₁ ^ K₂) x)) ∧
    (∀ T : Module.End ℝ (smoothOnZero Ξ), T = Sa hΞ h₁ ^ K₂ ∨ T = Sb hΞ h₁ ^ K₂ →
      ∀ x, P0 hΞ (T x) = T (P0 hΞ x) ∧ M0 h₀ (T x) = T (M0 h₀ x)) ∧
    (∀ T : Module.End ℝ (smoothOnZero Ξ), T = Ra hΞ h₀ ^ K₁ ∨ T = Rb hΞ h₀ ^ K₁ →
      ∀ x, P1 hΞ (T x) = T (P1 hΞ x) ∧ M1 h₁ (T x) = T (M1 h₁ x)) := by
  obtain ⟨c1, c2, c3, c4⟩ := commute_cross hΞ h₀ h₁
  have ap : ∀ (A B : Module.End ℝ (smoothOnZero Ξ)), Commute A B → ∀ x, A (B x) = B (A x) :=
    fun A B h x => by simpa only [mul_apply_eq_comp] using LinearMap.congr_fun h.eq x
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · have := LinearMap.congr_fun
      (mul_pow_mul (R := Module.End ℝ (smoothOnZero Ξ)) (p₀ := P0 hΞ) (m₀ := M0 h₀) K₁) x
    simpa only [mul_apply_eq_comp] using this
  · have := LinearMap.congr_fun
      (mul_pow_mul' (R := Module.End ℝ (smoothOnZero Ξ)) (p0_m0 hΞ h₀) K₁) x
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply] using this
  · have := LinearMap.congr_fun
      (mul_pow_mul (R := Module.End ℝ (smoothOnZero Ξ)) (p₀ := P1 hΞ) (m₀ := M1 h₁) K₂) x
    simpa only [mul_apply_eq_comp] using this
  · have := LinearMap.congr_fun
      (mul_pow_mul' (R := Module.End ℝ (smoothOnZero Ξ)) (p1_m1 hΞ h₁) K₂) x
    simpa only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply] using this
  · rintro T (rfl | rfl) x
    · exact ⟨ap _ _ ((c2.mul_right c1).pow_right K₂) x, ap _ _ ((c4.mul_right c3).pow_right K₂) x⟩
    · exact ⟨ap _ _ ((c1.mul_right c2).pow_right K₂) x, ap _ _ ((c3.mul_right c4).pow_right K₂) x⟩
  · rintro T (rfl | rfl) x
    · exact ⟨ap _ _ ((c3.symm.mul_right c1.symm).pow_right K₁) x,
        ap _ _ ((c4.symm.mul_right c2.symm).pow_right K₁) x⟩
    · exact ⟨ap _ _ ((c1.symm.mul_right c3.symm).pow_right K₁) x,
        ap _ _ ((c2.symm.mul_right c4.symm).pow_right K₁) x⟩

/-- Reading an identity of `C^∞(Ξ)` at a point. -/
private theorem coe_apply_eq {F G : smoothOnZero Ξ} (h : F = G) (t : Fin 2 → ℝ) :
    (F : (Fin 2 → ℝ) → ℝ) t = (G : (Fin 2 → ℝ) → ℝ) t := by rw [h]

include hΞ h₀ h₁ hU hV hc₁ hc₂

/-- **The first Vekua-type system of [PSS17, Remark 2]**, from the proof of [PSS17, Theorem 3]:
for `U + iV` antiholomorphic on `Ξ`, `A = (r⁻¹∂ᵣ)^{K₁}(ρ⁻¹∂_ρ)^{K₂} U` and
`B = (∂ᵣr⁻¹)^{K₁}(∂_ρρ⁻¹)^{K₂} V` satisfy `∂ᵣA + ∂_ρB = −(2K₂/ρ) B` and
`∂_ρA − ∂ᵣB = (2K₁/r) B` on `Ξ`. -/
theorem quadrantVekua_even (K₁ K₂ : ℕ) :
    (∀ t ∈ Ξ, coordDeriv 0 ((invCoordDeriv 0)^[K₁] ((invCoordDeriv 1)^[K₂] U)) t +
        coordDeriv 1 ((derivInvCoord 0)^[K₁] ((derivInvCoord 1)^[K₂] V)) t =
      -(2 * K₂ / t 1 * (derivInvCoord 0)^[K₁] ((derivInvCoord 1)^[K₂] V) t)) ∧
    (∀ t ∈ Ξ, coordDeriv 1 ((invCoordDeriv 0)^[K₁] ((invCoordDeriv 1)^[K₂] U)) t -
        coordDeriv 0 ((derivInvCoord 0)^[K₁] ((derivInvCoord 1)^[K₂] V)) t =
      2 * K₁ / t 0 * (derivInvCoord 0)^[K₁] ((derivInvCoord 1)^[K₂] V) t) := by
  obtain ⟨e₁, e₂⟩ := antiCR_endo hΞ hU hV hc₁ hc₂
  obtain ⟨j1, j2, j3, j4, k0, k1⟩ := vekua_relations hΞ h₀ h₁ K₁ K₂
  set FU := smoothOnZeroOf U hU
  set FV := smoothOnZeroOf V hV
  have rA := ((realizesOn_invCoordDeriv hΞ h₀).iterate K₁).comp
    ((realizesOn_invCoordDeriv hΞ h₁).iterate K₂)
  have rB := ((realizesOn_derivInvCoord hΞ h₀).iterate K₁).comp
    ((realizesOn_derivInvCoord hΞ h₁).iterate K₂)
  have v1 : P0 hΞ ((Ra hΞ h₀ ^ K₁) ((Sa hΞ h₁ ^ K₂) FU)) +
      P1 hΞ ((Rb hΞ h₀ ^ K₁) ((Sb hΞ h₁ ^ K₂) FV)) =
        -((2 * K₂) • M1 h₁ ((Rb hΞ h₀ ^ K₁) ((Sb hΞ h₁ ^ K₂) FV))) := by
    rw [j1, (k0 _ (Or.inl rfl) FU).1, e₁, (k1 _ (Or.inr rfl) _).1, j4, map_neg, map_neg, map_sub,
      map_nsmul, ← (k1 _ (Or.inr rfl) _).2]
    abel
  have v2 : P1 hΞ ((Ra hΞ h₀ ^ K₁) ((Sa hΞ h₁ ^ K₂) FU)) -
      P0 hΞ ((Rb hΞ h₀ ^ K₁) ((Sb hΞ h₁ ^ K₂) FV)) =
        (2 * K₁) • M0 h₀ ((Rb hΞ h₀ ^ K₁) ((Sb hΞ h₁ ^ K₂) FV)) := by
    rw [(k1 _ (Or.inl rfl) _).1, j3, j2, (k0 _ (Or.inr rfl) FV).1, ← e₂]
    abel
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := coe_apply_eq v1 t
    rw [((realizesOn_coordDeriv hΞ 0).comp rA).apply hU ht,
      ((realizesOn_coordDeriv hΞ 1).comp rB).apply hV ht, rB.apply hV ht]
    simp only [Ra, Rb, Sa, Sb, P0, P1, M0, M1, mul_apply_eq_comp, Submodule.coe_add,
      Pi.add_apply, Submodule.coe_neg, Pi.neg_apply, invCoordMul, smoothMul_apply,
      Submodule.coe_smul_of_tower,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at this ⊢
    rw [this]
    push_cast
    ring
  · have := coe_apply_eq v2 t
    rw [((realizesOn_coordDeriv hΞ 1).comp rA).apply hU ht,
      ((realizesOn_coordDeriv hΞ 0).comp rB).apply hV ht, rB.apply hV ht]
    simp only [Ra, Rb, Sa, Sb, P0, P1, M0, M1, mul_apply_eq_comp, Submodule.coe_sub, Pi.sub_apply,
      invCoordMul, smoothMul_apply,
      Submodule.coe_smul_of_tower, Pi.smul_apply, nsmul_eq_mul] at this ⊢
    rw [this]
    push_cast
    ring

/-- **The second Vekua-type system of [PSS17, Remark 2]**, from the proof of [PSS17, Theorem 3]:
for `U + iV` antiholomorphic on `Ξ`, `C = (∂ᵣr⁻¹)^{K₁}(ρ⁻¹∂_ρ)^{K₂} U` and
`D = (r⁻¹∂ᵣ)^{K₁}(∂_ρρ⁻¹)^{K₂} V` satisfy `∂ᵣC + ∂_ρD = −(2K₁/r) C − (2K₂/ρ) D` and
`∂_ρC − ∂ᵣD = 0` on `Ξ`. -/
theorem quadrantVekua_odd (K₁ K₂ : ℕ) :
    (∀ t ∈ Ξ, coordDeriv 0 ((derivInvCoord 0)^[K₁] ((invCoordDeriv 1)^[K₂] U)) t +
        coordDeriv 1 ((invCoordDeriv 0)^[K₁] ((derivInvCoord 1)^[K₂] V)) t =
      -(2 * K₁ / t 0 * (derivInvCoord 0)^[K₁] ((invCoordDeriv 1)^[K₂] U) t) -
        2 * K₂ / t 1 * (invCoordDeriv 0)^[K₁] ((derivInvCoord 1)^[K₂] V) t) ∧
    (∀ t ∈ Ξ, coordDeriv 1 ((derivInvCoord 0)^[K₁] ((invCoordDeriv 1)^[K₂] U)) t -
        coordDeriv 0 ((invCoordDeriv 0)^[K₁] ((derivInvCoord 1)^[K₂] V)) t = 0) := by
  obtain ⟨e₁, e₂⟩ := antiCR_endo hΞ hU hV hc₁ hc₂
  obtain ⟨j1, j2, j3, j4, k0, k1⟩ := vekua_relations hΞ h₀ h₁ K₁ K₂
  set FU := smoothOnZeroOf U hU
  set FV := smoothOnZeroOf V hV
  have rC := ((realizesOn_derivInvCoord hΞ h₀).iterate K₁).comp
    ((realizesOn_invCoordDeriv hΞ h₁).iterate K₂)
  have rD := ((realizesOn_invCoordDeriv hΞ h₀).iterate K₁).comp
    ((realizesOn_derivInvCoord hΞ h₁).iterate K₂)
  have v1 : P0 hΞ ((Rb hΞ h₀ ^ K₁) ((Sa hΞ h₁ ^ K₂) FU)) +
      P1 hΞ ((Ra hΞ h₀ ^ K₁) ((Sb hΞ h₁ ^ K₂) FV)) =
        -((2 * K₁) • M0 h₀ ((Rb hΞ h₀ ^ K₁) ((Sa hΞ h₁ ^ K₂) FU))) -
          (2 * K₂) • M1 h₁ ((Ra hΞ h₀ ^ K₁) ((Sb hΞ h₁ ^ K₂) FV)) := by
    rw [j2, (k0 _ (Or.inl rfl) FU).1, e₁, (k1 _ (Or.inl rfl) _).1, j4, map_neg, map_neg, map_sub,
      map_nsmul, ← (k1 _ (Or.inl rfl) _).2]
    abel
  have v2 : P1 hΞ ((Rb hΞ h₀ ^ K₁) ((Sa hΞ h₁ ^ K₂) FU)) -
      P0 hΞ ((Ra hΞ h₀ ^ K₁) ((Sb hΞ h₁ ^ K₂) FV)) = 0 := by
    rw [(k1 _ (Or.inr rfl) _).1, j3, j1, (k0 _ (Or.inr rfl) FV).1, ← e₂, sub_self]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have := coe_apply_eq v1 t
    rw [((realizesOn_coordDeriv hΞ 0).comp rC).apply hU ht,
      ((realizesOn_coordDeriv hΞ 1).comp rD).apply hV ht, rC.apply hU ht, rD.apply hV ht]
    simp only [Ra, Rb, Sa, Sb, P0, P1, M0, M1, mul_apply_eq_comp, Submodule.coe_add,
      Pi.add_apply, Submodule.coe_neg, Pi.neg_apply, Submodule.coe_sub, Pi.sub_apply, invCoordMul,
      smoothMul_apply,
      Submodule.coe_smul_of_tower, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply] at this ⊢
    rw [this]
    push_cast
    ring
  · have := coe_apply_eq v2 t
    rw [((realizesOn_coordDeriv hΞ 1).comp rC).apply hU ht,
      ((realizesOn_coordDeriv hΞ 0).comp rD).apply hV ht]
    simp only [Ra, Rb, Sa, Sb, P0, P1, mul_apply_eq_comp, Submodule.coe_sub, Pi.sub_apply,
      Submodule.coe_zero,
      Pi.zero_apply] at this ⊢
    exact this


end Vekua

/-- **[PSS17, proof of Theorem 3]**: a solution of (2) solves `Δ₂^{μ+1} w = 0`. -/
theorem planarLaplacian_iterate_succ_eq_zero_of_antiCauchyRiemann {Ξ : Set (Fin 2 → ℝ)}
    (hΞ : IsOpen Ξ) {μ : ℕ} {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (hv : ContDiffOn ℝ ∞ v Ξ)
    (h₁ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] u) s +
      coordDeriv 1 (planarLaplacian^[μ] v) s = 0)
    (h₂ : ∀ s ∈ Ξ, coordDeriv 0 (planarLaplacian^[μ] v) s -
      coordDeriv 1 (planarLaplacian^[μ] u) s = 0) :
    (∀ s ∈ Ξ, planarLaplacian^[μ + 1] u s = 0) ∧ ∀ s ∈ Ξ, planarLaplacian^[μ + 1] v s = 0 := by
  have hU : ContDiffOn ℝ ∞ (planarLaplacian^[μ] u) Ξ :=
    contDiffOn_of_eqOn (((realizesOn_planarLaplacian hΞ).iterate μ) (eqOn_smoothOnZeroOf u hu))
  have hV : ContDiffOn ℝ ∞ (planarLaplacian^[μ] v) Ξ :=
    contDiffOn_of_eqOn (((realizesOn_planarLaplacian hΞ).iterate μ) (eqOn_smoothOnZeroOf v hv))
  obtain ⟨e₁, e₂⟩ := planarLaplacian_eq_zero_of_antiCauchyRiemann hΞ hU hV h₁ h₂
  exact ⟨fun s hs => by rw [Function.iterate_succ_apply']; exact e₁ s hs,
    fun s hs => by rw [Function.iterate_succ_apply']; exact e₂ s hs⟩


/-! ## The factorization of `Δ₂ + aEᵣ + bE_ρ` through the biaxial Dirac operator

The Dirac operator maps `(M + ωνN) Pₖ Pℓ` to `(ωα + νβ) Pₖ Pℓ` with `α = ∂ᵣM + ∂_ρN + (b/ρ)N`,
`β = ∂_ρM − ∂ᵣN − (a/r)N`, and `(ωC + νD) Pₖ Pℓ` to `(M' + ωνN') Pₖ Pℓ` with
`M' = −(∂ᵣC + (a/r)C + ∂_ρD + (b/ρ)D)`, `N' = ∂ᵣD − ∂_ρC` (`Polyaxial/BiaxialDirac.lean`);
`Δ = −∂²` then reads off the four operators `Δ₂ + aEᵣ + bE_ρ` ([PSS17, (5)]). -/

section Factor

variable (hΞ : IsOpen Ξ) (h₀ : ∀ t ∈ Ξ, t 0 ≠ 0) (h₁ : ∀ t ∈ Ξ, t 1 ≠ 0)
  {M N : (Fin 2 → ℝ) → ℝ} (hM : ContDiffOn ℝ ∞ M Ξ) (hN : ContDiffOn ℝ ∞ N Ξ) (a b : ℝ)

/-- `α = ∂ᵣM + ∂_ρN + (b/ρ)N`, the `ω`-coefficient of `∂[(M + ωνN) Pₖ Pℓ]`. -/
def biaxialDiracFst (b : ℝ) (M N : (Fin 2 → ℝ) → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  coordDeriv 0 M s + coordDeriv 1 N s + b / s 1 * N s

/-- `β = ∂_ρM − ∂ᵣN − (a/r)N`, the `ν`-coefficient of `∂[(M + ωνN) Pₖ Pℓ]`. -/
def biaxialDiracSnd (a : ℝ) (M N : (Fin 2 → ℝ) → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  coordDeriv 1 M s - coordDeriv 0 N s - a / s 0 * N s

/-- `M' = −(∂ᵣC + (a/r)C + ∂_ρD + (b/ρ)D)`, the scalar coefficient of `∂[(ωC + νD) Pₖ Pℓ]`. -/
def biaxialOddDiracFst (a b : ℝ) (C D : (Fin 2 → ℝ) → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  -(coordDeriv 0 C s + a / s 0 * C s + coordDeriv 1 D s + b / s 1 * D s)

/-- `N' = ∂ᵣD − ∂_ρC`, the `ων`-coefficient of `∂[(ωC + νD) Pₖ Pℓ]`. -/
def biaxialOddDiracSnd (C D : (Fin 2 → ℝ) → ℝ) (s : Fin 2 → ℝ) : ℝ :=
  coordDeriv 0 D s - coordDeriv 1 C s

include hΞ h₀ h₁ hM hN

omit hM hN in
/-- The normal form pushing the multiplications by `1/tⱼ` outwards. -/
private theorem commute_normal :
    (∀ x, P1 hΞ (M0 h₀ x) = M0 h₀ (P1 hΞ x)) ∧ (∀ x, P0 hΞ (M1 h₁ x) = M1 h₁ (P0 hΞ x)) ∧
      ∀ x, P1 hΞ (P0 hΞ x) = P0 hΞ (P1 hΞ x) := by
  obtain ⟨c1, c2, c3, -⟩ := commute_cross hΞ h₀ h₁
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simpa only [mul_apply_eq_comp] using (LinearMap.congr_fun c3.eq x).symm
  · simpa only [mul_apply_eq_comp] using LinearMap.congr_fun c2.eq x
  · simpa only [mul_apply_eq_comp] using (LinearMap.congr_fun c1.eq x).symm

omit h₀ in
private theorem eqOn_biaxialDiracFst :
    EqOn (biaxialDiracFst b M N) ((P0 hΞ (smoothOnZeroOf M hM) + P1 hΞ (smoothOnZeroOf N hN) +
      b • M1 h₁ (smoothOnZeroOf N hN) : smoothOnZero Ξ) : (Fin 2 → ℝ) → ℝ) Ξ := fun t ht => by
  simp only [biaxialDiracFst, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, M1, invCoordMul, smoothMul_apply,
    ← (realizesOn_coordDeriv hΞ 0).apply hM ht, ← (realizesOn_coordDeriv hΞ 1).apply hN ht,
    ← eqOn_smoothOnZeroOf N hN ht]
  ring

omit h₁ in
private theorem eqOn_biaxialDiracSnd :
    EqOn (biaxialDiracSnd a M N) ((P1 hΞ (smoothOnZeroOf M hM) - P0 hΞ (smoothOnZeroOf N hN) -
      a • M0 h₀ (smoothOnZeroOf N hN) : smoothOnZero Ξ) : (Fin 2 → ℝ) → ℝ) Ξ := fun t ht => by
  simp only [biaxialDiracSnd, Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, M0, invCoordMul, smoothMul_apply,
    ← (realizesOn_coordDeriv hΞ 1).apply hM ht, ← (realizesOn_coordDeriv hΞ 0).apply hN ht,
    ← eqOn_smoothOnZeroOf N hN ht]
  ring

private theorem eqOn_biaxialOddDiracFst :
    EqOn (biaxialOddDiracFst a b M N) ((-(P0 hΞ (smoothOnZeroOf M hM) +
      a • M0 h₀ (smoothOnZeroOf M hM) + P1 hΞ (smoothOnZeroOf N hN) +
        b • M1 h₁ (smoothOnZeroOf N hN)) : smoothOnZero Ξ) : (Fin 2 → ℝ) → ℝ) Ξ :=
    fun t ht => by
  simp only [biaxialOddDiracFst, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_smul,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, M0, M1, invCoordMul,
    smoothMul_apply, ← (realizesOn_coordDeriv hΞ 0).apply hM ht,
    ← (realizesOn_coordDeriv hΞ 1).apply hN ht, ← eqOn_smoothOnZeroOf N hN ht,
    ← eqOn_smoothOnZeroOf M hM ht]
  ring

omit h₀ h₁ in
private theorem eqOn_biaxialOddDiracSnd :
    EqOn (biaxialOddDiracSnd M N)
      ((P0 hΞ (smoothOnZeroOf N hN) - P1 hΞ (smoothOnZeroOf M hM) : smoothOnZero Ξ) :
        (Fin 2 → ℝ) → ℝ) Ξ := fun t ht => by
  simp only [biaxialOddDiracSnd, Submodule.coe_sub, Pi.sub_apply,
    ← (realizesOn_coordDeriv hΞ 0).apply hN ht, ← (realizesOn_coordDeriv hΞ 1).apply hM ht]

/-- **[PSS17, (5)] for `(M + ωνN) Pₖ Pℓ`, the scalar part**: `∂ᵣα + (a/r)α + ∂_ρβ + (b/ρ)β =
(Δ₂ + a r⁻¹∂ᵣ + b ρ⁻¹∂_ρ) M` on `Ξ`. -/
theorem biaxialDirac_even_fst :
    ∀ t ∈ Ξ, coordDeriv 0 (biaxialDiracFst b M N) t + a / t 0 * biaxialDiracFst b M N t +
      coordDeriv 1 (biaxialDiracSnd a M N) t + b / t 1 * biaxialDiracSnd a M N t =
        quadrantLaplacian a b false false M t := by
  intro t ht
  obtain ⟨kA, kB, kC⟩ := commute_normal hΞ h₀ h₁
  have eα := eqOn_biaxialDiracFst hΞ h₁ hM hN b
  have eβ := eqOn_biaxialDiracSnd hΞ h₀ hM hN a
  rw [(realizesOn_coordDeriv hΞ 0) eα ht, (realizesOn_coordDeriv hΞ 1) eβ ht, eα ht, eβ ht,
    (realizesOn_quadrantLaplacian hΞ h₀ h₁ a b false false).apply hM ht]
  simp only [map_add, map_sub, map_smul, Bool.cond_false, LinearMap.add_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kA, kB, kC]
  simp only [M0, M1, invCoordMul, smoothMul_apply]
  ring

/-- **[PSS17, (5)] for `(M + ωνN) Pₖ Pℓ`, the `ων` part**: `∂_ρα − ∂ᵣβ =
(Δ₂ + a ∂ᵣr⁻¹ + b ∂_ρρ⁻¹) N` on `Ξ`. -/
theorem biaxialDirac_even_snd :
    ∀ t ∈ Ξ, coordDeriv 1 (biaxialDiracFst b M N) t - coordDeriv 0 (biaxialDiracSnd a M N) t =
      quadrantLaplacian a b true true N t := by
  intro t ht
  obtain ⟨-, -, kC⟩ := commute_normal hΞ h₀ h₁
  have eα := eqOn_biaxialDiracFst hΞ h₁ hM hN b
  have eβ := eqOn_biaxialDiracSnd hΞ h₀ hM hN a
  rw [(realizesOn_coordDeriv hΞ 1) eα ht, (realizesOn_coordDeriv hΞ 0) eβ ht,
    (realizesOn_quadrantLaplacian hΞ h₀ h₁ a b true true).apply hN ht]
  simp only [map_add, map_sub, map_smul, Bool.cond_true, LinearMap.add_apply,
    LinearMap.smul_apply, mul_apply_eq_comp, Submodule.coe_add, Submodule.coe_sub,
    Submodule.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kC]
  ring

/-- **[PSS17, (5)] for `(ωC + νD) Pₖ Pℓ`, the `ω` part**: `−(∂ᵣM' + ∂_ρN' + (b/ρ)N') =
(Δ₂ + a ∂ᵣr⁻¹ + b ρ⁻¹∂_ρ) C` on `Ξ`, for `C = M`, `D = N`. -/
theorem biaxialDirac_odd_fst :
    ∀ t ∈ Ξ, -(coordDeriv 0 (biaxialOddDiracFst a b M N) t +
      coordDeriv 1 (biaxialOddDiracSnd M N) t + b / t 1 * biaxialOddDiracSnd M N t) =
        quadrantLaplacian a b true false M t := by
  intro t ht
  obtain ⟨-, kB, kC⟩ := commute_normal hΞ h₀ h₁
  have eM := eqOn_biaxialOddDiracFst hΞ h₀ h₁ hM hN a b
  have eN := eqOn_biaxialOddDiracSnd hΞ hM hN
  rw [(realizesOn_coordDeriv hΞ 0) eM ht, (realizesOn_coordDeriv hΞ 1) eN ht, eN ht,
    (realizesOn_quadrantLaplacian hΞ h₀ h₁ a b true false).apply hM ht]
  simp only [map_add, map_sub, map_neg, map_smul, Bool.cond_true, Bool.cond_false,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul, kB, kC]
  simp only [M1, invCoordMul, smoothMul_apply]
  ring

/-- **[PSS17, (5)] for `(ωC + νD) Pₖ Pℓ`, the `ν` part**: `−(∂_ρM' − ∂ᵣN' − (a/r)N') =
(Δ₂ + a r⁻¹∂ᵣ + b ∂_ρρ⁻¹) D` on `Ξ`, for `C = M`, `D = N`. -/
theorem biaxialDirac_odd_snd :
    ∀ t ∈ Ξ, -(coordDeriv 1 (biaxialOddDiracFst a b M N) t -
      coordDeriv 0 (biaxialOddDiracSnd M N) t - a / t 0 * biaxialOddDiracSnd M N t) =
        quadrantLaplacian a b false true N t := by
  intro t ht
  obtain ⟨kA, -, kC⟩ := commute_normal hΞ h₀ h₁
  have eM := eqOn_biaxialOddDiracFst hΞ h₀ h₁ hM hN a b
  have eN := eqOn_biaxialOddDiracSnd hΞ hM hN
  rw [(realizesOn_coordDeriv hΞ 1) eM ht, (realizesOn_coordDeriv hΞ 0) eN ht, eN ht,
    (realizesOn_quadrantLaplacian hΞ h₀ h₁ a b false true).apply hN ht]
  simp only [map_add, map_sub, map_neg, map_smul, Bool.cond_true, Bool.cond_false,
    LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, Submodule.coe_add,
    Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply,
    Pi.neg_apply, Pi.smul_apply, smul_eq_mul, kA, kC]
  simp only [M0, invCoordMul, smoothMul_apply]
  ring

/-- The coefficients are smooth on `Ξ`. -/
theorem contDiffOn_biaxialDirac :
    ContDiffOn ℝ ∞ (biaxialDiracFst b M N) Ξ ∧ ContDiffOn ℝ ∞ (biaxialDiracSnd a M N) Ξ ∧
      ContDiffOn ℝ ∞ (biaxialOddDiracFst a b M N) Ξ ∧ ContDiffOn ℝ ∞ (biaxialOddDiracSnd M N) Ξ :=
  ⟨contDiffOn_of_eqOn (eqOn_biaxialDiracFst hΞ h₁ hM hN b),
    contDiffOn_of_eqOn (eqOn_biaxialDiracSnd hΞ h₀ hM hN a),
    contDiffOn_of_eqOn (eqOn_biaxialOddDiracFst hΞ h₀ h₁ hM hN a b),
    contDiffOn_of_eqOn (eqOn_biaxialOddDiracSnd hΞ hM hN)⟩

end Factor

end ClassicalAnalysis
