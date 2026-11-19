/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracWeylAlgebra

/-!
# Intertwining maps, reflections and multipliers of Dirac–Weyl systems

Clifford-free algebra on top of `ClassicalAnalysis/DiracWeyl/DiracWeylAlgebra.lean`, used to carry the
operators of a `DiracWeylSystem` from one realization to another
(`CliffordAnalysis/Transform/SmoothCliffordDiracWeyl.lean`).

* `IntertwinesC`, `IntertwinesC.diracWeyl` — a complex-linear map `φ` with `φ a = b φ` for the
  generators of two Dirac–Weyl systems intertwines `∂`, `x`, `E`, `Γ`, `Δ`, `r²`, `𝓗`;
* `diracWeyl_reflection` — an element commuting with the `Gⱼ` and anticommuting with the `Dⱼ`,
  `Xⱼ` anticommutes with `∂` and `x` and commutes with `E` and `Γ`;
* `diracWeyl_multiplier` — for `U`, `V` commuting with the `Xⱼ` and `Gⱼ` and `[Dⱼ, U] = V Xⱼ`,
  `∂ U = V x + U ∂` and `Γ U = U Γ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## Intertwining linear maps -/

section Intertwining

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- **`φ a = b φ`**: the linear map `φ` intertwines the endomorphisms `a` and `b`. -/
def IntertwinesC (φ : M →ₗ[ℂ] N) (a : Module.End ℂ M) (b : Module.End ℂ N) : Prop :=
  φ ∘ₗ a = b ∘ₗ φ

namespace IntertwinesC

variable {φ : M →ₗ[ℂ] N} {a a' : Module.End ℂ M} {b b' : Module.End ℂ N}

/-- Pointwise form of `φ a = b φ`. -/
theorem apply (h : IntertwinesC φ a b) (x : M) : φ (a x) = b (φ x) := LinearMap.congr_fun h x

/-- `φ a = b φ` from its pointwise form. -/
theorem of_apply (h : ∀ x, φ (a x) = b (φ x)) : IntertwinesC φ a b := LinearMap.ext h

/-- Intertwining is multiplicative. -/
theorem mul (h : IntertwinesC φ a b) (h' : IntertwinesC φ a' b') :
    IntertwinesC φ (a * a') (b * b') :=
  of_apply fun x => by rw [mul_apply_eq_comp, mul_apply_eq_comp, h.apply, h'.apply]

/-- Intertwining is additive. -/
theorem add (h : IntertwinesC φ a b) (h' : IntertwinesC φ a' b') :
    IntertwinesC φ (a + a') (b + b') :=
  of_apply fun x => by rw [LinearMap.add_apply, LinearMap.add_apply, map_add, h.apply, h'.apply]

/-- Intertwining passes to differences. -/
theorem sub (h : IntertwinesC φ a b) (h' : IntertwinesC φ a' b') :
    IntertwinesC φ (a - a') (b - b') :=
  of_apply fun x => by rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, h.apply, h'.apply]

/-- Intertwining passes to negatives. -/
theorem neg (h : IntertwinesC φ a b) : IntertwinesC φ (-a) (-b) :=
  of_apply fun x => by rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, h.apply]

/-- Intertwining passes to complex multiples. -/
theorem smul (c : ℂ) (h : IntertwinesC φ a b) : IntertwinesC φ (c • a) (c • b) :=
  of_apply fun x => by rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, h.apply]

/-- Every linear map intertwines the natural numbers. -/
theorem natCast (n : ℕ) : IntertwinesC φ (n : Module.End ℂ M) (n : Module.End ℂ N) :=
  of_apply fun x => by rw [natCast_apply_eq_smul, natCast_apply_eq_smul, map_nsmul]

/-- Intertwining passes to finite sums. -/
theorem sum {ι : Type*} (s : Finset ι) {a : ι → Module.End ℂ M} {b : ι → Module.End ℂ N}
    (h : ∀ i ∈ s, IntertwinesC φ (a i) (b i)) : IntertwinesC φ (∑ i ∈ s, a i) (∑ i ∈ s, b i) :=
  of_apply fun x => by
    rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).apply x

end IntertwinesC

/-- **A linear map intertwining the generators of two Dirac–Weyl systems** intertwines `∂`, `x`,
`E`, `Γ`, `Δ`, `r²` and `𝓗`. -/
theorem IntertwinesC.diracWeyl {S : DiracWeylSystem (Module.End ℂ M) m}
    {T : DiracWeylSystem (Module.End ℂ N) m} {φ : M →ₗ[ℂ] N}
    (hD : ∀ j, IntertwinesC φ (S.D j) (T.D j)) (hX : ∀ j, IntertwinesC φ (S.X j) (T.X j))
    (hG : ∀ j, IntertwinesC φ (S.G j) (T.G j)) :
    IntertwinesC φ S.dirac T.dirac ∧ IntertwinesC φ S.pos T.pos ∧
      IntertwinesC φ S.euler T.euler ∧ IntertwinesC φ S.gamma T.gamma ∧
      IntertwinesC φ S.laplacian T.laplacian ∧ IntertwinesC φ S.normSq T.normSq ∧
      IntertwinesC φ S.oscillator T.oscillator := by
  have hΔ : IntertwinesC φ S.laplacian T.laplacian :=
    IntertwinesC.sum _ fun i _ => (hD i).mul (hD i)
  have hr : IntertwinesC φ S.normSq T.normSq := IntertwinesC.sum _ fun i _ => (hX i).mul (hX i)
  refine ⟨IntertwinesC.sum _ fun i _ => (hG i).mul (hD i),
    IntertwinesC.sum _ fun i _ => (hG i).mul (hX i),
    IntertwinesC.sum _ fun i _ => (hX i).mul (hD i),
    (IntertwinesC.sum _ fun i _ => IntertwinesC.sum _ fun j _ =>
      ((hG i).mul (hG j)).mul (((hX i).mul (hD j)).sub ((hX j).mul (hD i)))).neg, hΔ, hr,
    IntertwinesC.smul _ ((hΔ.neg.add hr).sub (IntertwinesC.natCast m))⟩

end Intertwining

section Algebra

variable {R : Type*} [Ring R] {m : ℕ} (S : DiracWeylSystem R m)

/-- If `s` anticommutes with `a` and commutes with `b`, it anticommutes with `b a`. -/
theorem diracWeyl_mul_anticomm_of_comm {s a b : R} (hb : s * b = b * s) (ha : s * a = -(a * s)) :
    s * (b * a) = -(b * a * s) := by
  rw [← mul_assoc, hb, mul_assoc, ha, mul_neg, mul_assoc]

/-- If `s` anticommutes with `a` and `b`, it commutes with `a b`. -/
theorem diracWeyl_mul_comm_of_anticomm {s a b : R} (ha : s * a = -(a * s))
    (hb : s * b = -(b * s)) : s * (a * b) = a * b * s := by
  rw [← mul_assoc, ha, neg_mul, mul_assoc, hb, mul_neg, neg_neg, mul_assoc]

/-- **An element commuting with the `Gⱼ` and anticommuting with the `Dⱼ`, `Xⱼ`** anticommutes
with `∂` and `x` and commutes with `E` and `Γ`. -/
theorem diracWeyl_reflection {s : R} (hG : ∀ j, s * S.G j = S.G j * s)
    (hD : ∀ j, s * S.D j = -(S.D j * s)) (hX : ∀ j, s * S.X j = -(S.X j * s)) :
    s * S.dirac = -(S.dirac * s) ∧ s * S.pos = -(S.pos * s) ∧ s * S.euler = S.euler * s ∧
      s * S.gamma = S.gamma * s := by
  have hGG : ∀ i j, s * (S.G i * S.G j) = S.G i * S.G j * s := fun i j => by
    rw [← mul_assoc, hG, mul_assoc, hG, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [DiracWeylSystem.dirac, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => diracWeyl_mul_anticomm_of_comm (hG j) (hD j)
  · simp only [DiracWeylSystem.pos, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => diracWeyl_mul_anticomm_of_comm (hG j) (hX j)
  · simp only [WeylSystem.euler, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => diracWeyl_mul_comm_of_anticomm (hX j) (hD j)
  · simp only [DiracWeylSystem.gamma, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [← mul_assoc, hGG, mul_assoc, mul_sub, diracWeyl_mul_comm_of_anticomm (hX i) (hD j),
      diracWeyl_mul_comm_of_anticomm (hX j) (hD i), ← sub_mul]
    simp only [mul_assoc]

/-- **Multipliers `U` with `[Dⱼ, U] = V Xⱼ`**, `U`, `V` commuting with the `Xⱼ` and `Gⱼ`:
`∂ U = V x + U ∂` and `Γ U = U Γ`. -/
theorem diracWeyl_multiplier {U V : R} (hD : ∀ j, S.D j * U = U * S.D j + V * S.X j)
    (hX : ∀ j, S.X j * U = U * S.X j) (hXV : ∀ j, S.X j * V = V * S.X j)
    (hG : ∀ j, S.G j * U = U * S.G j) (hGV : ∀ j, S.G j * V = V * S.G j) :
    S.dirac * U = V * S.pos + U * S.dirac ∧ S.gamma * U = U * S.gamma := by
  have h1 : ∀ i j, S.X i * S.D j * U = U * (S.X i * S.D j) + V * (S.X i * S.X j) := fun i j => by
    rw [mul_assoc, hD, mul_add, ← mul_assoc, hX, mul_assoc, ← mul_assoc (S.X i), hXV, mul_assoc]
  have hGG : ∀ i j, S.G i * S.G j * U = U * (S.G i * S.G j) := fun i j => by
    rw [mul_assoc, hG, ← mul_assoc, hG, mul_assoc]
  refine ⟨?_, ?_⟩
  · simp only [DiracWeylSystem.dirac, DiracWeylSystem.pos, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, hD, mul_add, ← mul_assoc, hG, ← mul_assoc, hGV, add_comm, mul_assoc, mul_assoc]
  · simp only [DiracWeylSystem.gamma, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [mul_assoc, sub_mul, h1, h1, S.X_comm j i, add_sub_add_right_eq_sub, ← mul_sub,
      ← mul_assoc, hGG, mul_assoc]

end Algebra

end ClassicalAnalysis
