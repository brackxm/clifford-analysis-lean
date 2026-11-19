/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Operator.LadderOperators

/-!
# Reflected ladders of a pair of commuting operators

For two elements `O₁`, `O₂` of a `𝕜`-algebra `R` and `c ∈ 𝕜`, an element `B` is a *reflected
ladder* of degree `(λ, κ)` (`IsReflectedLadder O₁ O₂ c B λ κ`) if `[O₁, B] = λB` and
`O₂ B = B (c − O₂) + κB`: `B` shifts the eigenvalues of `O₁` by `λ` and reflects those of `O₂` in
`c/2` before shifting them by `κ`.  These are the PCH-anti-monogenic operators of [BDeSS06c, §4,
Definition 4.1 (ii)] for `O₁ = ∂² + E`, `O₂ = Γ`, `c = m − 1`, beside the ladders (`IsLadder`,
`ClassicalAnalysis/Operator/LadderOperators.lean`), its PCH-monogenic operators.

* `IsReflectedLadder.mul`, `IsLadder.mul_isReflectedLadder`, `IsReflectedLadder.mul_isLadder` —
  **the composition rules** [BDeSS06c, Proposition 4.1]: reflected · reflected is a ladder of
  degree `(λ + λ', κ − κ')`, ladder · reflected and reflected · ladder are reflected ladders of
  degrees `(λ + λ', κ + κ')` and `(λ + λ', κ' − κ)`, all from `mul_mul_eq_of_mul_eq` with the
  relation for `c − O₂` (`IsReflectedLadder.algebraMap_sub_mul`, `IsLadder.algebraMap_sub_mul`);
* `IsReflectedLadder.add`, `.sub`, `.neg`, `.smul`, `isReflectedLadder_zero` — a submodule;
* `IsJointEigenDecomposition.isReflectedLadder_mem_iSup` — on a joint eigenspace decomposition, a
  reflected ladder of degree `(λ, κ)` maps `Nᵢ` into the sum of the `Nⱼ` with
  `μ j = ((μ i).1 + λ, c − (μ i).2 + κ)` [BDeSS06c, Proposition 4.2].

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

section Algebra

variable {𝕜 R : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R]

/-- **A reflected ladder of degree `(λ, κ)`** for `O₁`, `O₂` and `c`: `[O₁, B] = λB` and
`O₂ B = B (c − O₂) + κB`. -/
def IsReflectedLadder (O₁ O₂ : R) (c : 𝕜) (B : R) (a b : 𝕜) : Prop :=
  O₁ * B - B * O₁ = a • B ∧ O₂ * B = B * (algebraMap 𝕜 R c - O₂) + b • B

variable {O₁ O₂ A B : R} {c a b a' b' : 𝕜}

theorem IsReflectedLadder.mul_left₁ (h : IsReflectedLadder O₁ O₂ c B a b) :
    O₁ * B = B * O₁ + a • B := by
  rw [← h.1]; abel

/-- The second relation with `c` as a scalar: `O₂ B = c • B − B O₂ + κB`. -/
theorem IsReflectedLadder.mul_left₂ (h : IsReflectedLadder O₁ O₂ c B a b) :
    O₂ * B = c • B - B * O₂ + b • B := by
  rw [h.2, mul_sub, ← Algebra.commutes, ← Algebra.smul_def]

theorem isReflectedLadder_iff : IsReflectedLadder O₁ O₂ c B a b ↔
    O₁ * B = B * O₁ + a • B ∧ O₂ * B = c • B - B * O₂ + b • B := by
  refine ⟨fun h => ⟨h.mul_left₁, h.mul_left₂⟩, fun h => ⟨by rw [h.1]; abel, ?_⟩⟩
  rw [h.2, mul_sub, ← Algebra.commutes, ← Algebra.smul_def]

/-- **The relation for `c − O₂`**: `(c − O₂) B = B O₂ − κB`, the second relation read from the
reflected side. -/
theorem IsReflectedLadder.algebraMap_sub_mul (h : IsReflectedLadder O₁ O₂ c B a b) :
    (algebraMap 𝕜 R c - O₂) * B = B * O₂ + (-b) • B := by
  rw [sub_mul, h.2, Algebra.commutes, mul_sub, neg_smul]; abel

/-- A ladder of degree `(λ, κ)` for `O₂` is one of degree `−κ` for `c − O₂`:
`(c − O₂) A = A (c − O₂) − κA`. -/
theorem IsLadder.algebraMap_sub_mul (h : IsLadder O₁ O₂ A a b) :
    (algebraMap 𝕜 R c - O₂) * A = A * (algebraMap 𝕜 R c - O₂) + (-b) • A := by
  rw [sub_mul, h.mul_left₂, Algebra.commutes, mul_sub, neg_smul]; abel

/-- `reflected (λ, κ) · reflected (λ', κ') ∈ ladder (λ + λ', κ − κ')`. -/
theorem IsReflectedLadder.mul (hA : IsReflectedLadder O₁ O₂ c A a b)
    (hB : IsReflectedLadder O₁ O₂ c B a' b') : IsLadder O₁ O₂ (A * B) (a + a') (b - b') := by
  rw [isLadder_iff, sub_eq_add_neg b b']
  exact ⟨mul_mul_eq_of_mul_eq hA.mul_left₁ hB.mul_left₁,
    mul_mul_eq_of_mul_eq hA.2 hB.algebraMap_sub_mul⟩

/-- `ladder (λ, κ) · reflected (λ', κ') ∈ reflected (λ + λ', κ + κ')`. -/
theorem IsLadder.mul_isReflectedLadder (hA : IsLadder O₁ O₂ A a b)
    (hB : IsReflectedLadder O₁ O₂ c B a' b') :
    IsReflectedLadder O₁ O₂ c (A * B) (a + a') (b + b') := by
  rw [isLadder_iff] at hA
  exact And.intro (by rw [mul_mul_eq_of_mul_eq hA.1 hB.mul_left₁]; abel)
    (mul_mul_eq_of_mul_eq hA.2 hB.2)

/-- `reflected (λ', κ') · ladder (λ, κ) ∈ reflected (λ + λ', κ' − κ)`. -/
theorem IsReflectedLadder.mul_isLadder (hB : IsReflectedLadder O₁ O₂ c B a' b')
    (hA : IsLadder O₁ O₂ A a b) :
    IsReflectedLadder O₁ O₂ c (B * A) (a + a') (b' - b) := by
  refine And.intro (by rw [mul_mul_eq_of_mul_eq hB.mul_left₁ hA.mul_left₁, add_comm a' a]; abel) ?_
  rw [sub_eq_add_neg b' b]
  exact mul_mul_eq_of_mul_eq hB.2 hA.algebraMap_sub_mul

theorem IsReflectedLadder.add (hA : IsReflectedLadder O₁ O₂ c A a b)
    (hB : IsReflectedLadder O₁ O₂ c B a b) : IsReflectedLadder O₁ O₂ c (A + B) a b := by
  rw [isReflectedLadder_iff] at hA hB ⊢
  constructor
  · rw [mul_add, add_mul, hA.1, hB.1, smul_add]; abel
  · rw [mul_add, add_mul, hA.2, hB.2, smul_add, smul_add]; abel

theorem IsReflectedLadder.smul (r : 𝕜) (hA : IsReflectedLadder O₁ O₂ c A a b) :
    IsReflectedLadder O₁ O₂ c (r • A) a b := by
  rw [isReflectedLadder_iff] at hA ⊢
  constructor
  · rw [mul_smul_comm, hA.1, smul_mul_assoc, smul_add, smul_comm r a]
  · rw [mul_smul_comm, hA.2, smul_mul_assoc, smul_add, smul_sub, smul_comm r c, smul_comm r b]

theorem IsReflectedLadder.neg (hA : IsReflectedLadder O₁ O₂ c A a b) :
    IsReflectedLadder O₁ O₂ c (-A) a b := by
  simpa using hA.smul (-1)

theorem IsReflectedLadder.sub (hA : IsReflectedLadder O₁ O₂ c A a b)
    (hB : IsReflectedLadder O₁ O₂ c B a b) : IsReflectedLadder O₁ O₂ c (A - B) a b := by
  simpa [sub_eq_add_neg] using hA.add hB.neg

theorem isReflectedLadder_zero : IsReflectedLadder O₁ O₂ c (0 : R) a b := by
  simp [IsReflectedLadder]

end Algebra

section Decomposition

variable {K V ι : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [DecidableEq ι]

namespace IsJointEigenDecomposition

variable {O₁ O₂ : Module.End K V} {N : ι → Submodule K V} {μ : ι → ℤ × ℤ}
  (h : IsJointEigenDecomposition O₁ O₂ N μ)
include h

/-- **A reflected ladder of degree `(λ, κ)` maps `Nᵢ` into the sum of the `Nⱼ` with
`μ j = ((μ i).1 + λ, c − (μ i).2 + κ)`** [BDeSS06c, Proposition 4.2]. -/
theorem isReflectedLadder_mem_iSup {B : Module.End K V} {c a b : K}
    (hB : IsReflectedLadder O₁ O₂ c B a b) {i : ι} {v : V} (hv : v ∈ N i) :
    B v ∈ ⨆ (j) (_ : (((μ j).1 : ℤ) : K) = ((μ i).1 : ℤ) + a ∧
      (((μ j).2 : ℤ) : K) = c - ((μ i).2 : ℤ) + b), N j := by
  refine h.mem_iSup_of_eigen ?_ ?_
  · rw [← mul_apply_eq_comp, hB.mul_left₁, LinearMap.add_apply, mul_apply_eq_comp,
      h.eigen₁ i v hv, map_smul, LinearMap.smul_apply, add_smul]
  · rw [← mul_apply_eq_comp, hB.mul_left₂, LinearMap.add_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, h.eigen₂ i v hv, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      add_smul, sub_smul]

end IsJointEigenDecomposition

end Decomposition

end ClassicalAnalysis
