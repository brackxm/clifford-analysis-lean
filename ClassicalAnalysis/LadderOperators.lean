/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import ClassicalAnalysis.Algebra.InternalDirectSum

/-!
# Ladder operators of a pair of commuting operators and the decomposition of endomorphisms

For two elements `O₁`, `O₂` of a `𝕜`-algebra `R`, an element `A` is a *ladder* of degree `(λ, κ)`
(`IsLadder O₁ O₂ A λ κ`) if `[O₁, A] = λA` and `[O₂, A] = κA`, and an *anti-ladder*
(`IsAntiLadder`) if `O₁ B = B O₂ + λB` and `O₂ B = B O₁ + κB`: the CH-monogenic and
CH-anti-monogenic operators of [BDeSS06b, §4] for `O₁ = ½(∂ − x)(∂ + x)`, `O₂ = ½(∂ + x)(∂ − x)`.

* `IsLadder.mul`, `IsAntiLadder.mul`, `IsLadder.mul_isAntiLadder`, `IsAntiLadder.mul_isLadder` —
  the composition rules: ladder · ladder and anti · anti are ladders, mixed products anti-ladders,
  with the degrees of [BDeSS06b, Proposition 3];
* `isLadder_iff_half`, `isAntiLadder_iff_half` — the same relations for `P = ½(O₁ + O₂)` and
  `Q = ½(O₁ − O₂)` [BDeSS06b, §4, Remarks 3–4];
* `IsLadder.ringInverse` — the inverse of an invertible degree-`(0, 0)` ladder is one;
* `invariantEndSubalgebra`, `invariantEndRestrict` — the endomorphisms leaving a subspace `p`
  invariant, and their restriction to `p`, an algebra homomorphism;
* on a vector space `V = ⨁ᵢ Nᵢ` whose pieces are joint eigenspaces (the projections, the
  decomposition and the maps given on the pieces from the `DirectSum.IsInternal` layer of
  `ClassicalAnalysis/Algebra/InternalDirectSum.lean`), `O₁ = (μ i).1`,
  `O₂ = (μ i).2` on `Nᵢ` with `μ : ι → ℤ × ℤ` injective (`IsJointEigenDecomposition`):
  `IsJointEigenDecomposition.isInternal` — the sum is direct;
  `IsJointEigenDecomposition.mem_iSup_of_eigen` — a joint eigenvector lies in the sum of the pieces
  of its eigenvalue; `IsJointEigenDecomposition.isLadder_mem_iSup`,
  `IsJointEigenDecomposition.isAntiLadder_mem_iSup` — a ladder of degree `p` maps `Nᵢ` into the sum
  of the `Nⱼ` with `μ j = μ i + p` (and an anti-ladder into those with `μ j = swap (μ i) + p`);
  `proj` — the projections onto the pieces, `eq_finsum_proj`; `isLadder_block`,
  `isAntiLadder_block` — the blocks `proj i' ∘ A ∘ proj i` are both;
  `exists_ladder_decomposition` — **every endomorphism is a locally finite sum of ladders**,
  `A = ∑_p A_p`, `[O₁, A_p] = p.1 A_p`, `[O₂, A_p] = p.2 A_p`;
  `isUnit_of_eigen` — an operator acting on each piece by a nonzero scalar is invertible;
* `exists_iSup_le_of_unique`, `mem_of_mem_iSup_of_imp`, `eq_zero_of_mem_iSup_of_not` — a sum of
  pieces over a condition with at most one solution lies in one piece, and is `0` if there is none.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-! ## Ladders and anti-ladders in an algebra -/

section Algebra

variable {𝕜 R S : Type*} [CommRing 𝕜] [Ring R] [Algebra 𝕜 R] [Ring S] [Algebra 𝕜 S]

/-- **A ladder of degree `(λ, κ)`** for `O₁`, `O₂`: `[O₁, A] = λA` and `[O₂, A] = κA`. -/
def IsLadder (O₁ O₂ A : R) (a b : 𝕜) : Prop :=
  O₁ * A - A * O₁ = a • A ∧ O₂ * A - A * O₂ = b • A

/-- **An anti-ladder of degree `(λ, κ)`** for `O₁`, `O₂`: `O₁ B = B O₂ + λB`, `O₂ B = B O₁ + κB`. -/
def IsAntiLadder (O₁ O₂ B : R) (a b : 𝕜) : Prop :=
  O₁ * B = B * O₂ + a • B ∧ O₂ * B = B * O₁ + b • B

variable {O₁ O₂ A B : R} {a b c d : 𝕜}

/-- **The composition step**: from `X A = A Y + a A` and `Y B = B Z + c B`,
`X (A B) = (A B) Z + (a + c)(A B)`. -/
theorem mul_mul_eq_of_mul_eq {X Y Z : R} (hA : X * A = A * Y + a • A) (hB : Y * B = B * Z + c • B) :
    X * (A * B) = A * B * Z + (a + c) • (A * B) := by
  rw [← mul_assoc, hA, add_mul, mul_assoc, hB, smul_mul_assoc, mul_add, mul_smul_comm, add_smul,
    mul_assoc]
  abel

theorem IsLadder.mul_left₁ (h : IsLadder O₁ O₂ A a b) : O₁ * A = A * O₁ + a • A := by
  rw [← h.1]; abel

theorem IsLadder.mul_left₂ (h : IsLadder O₁ O₂ A a b) : O₂ * A = A * O₂ + b • A := by
  rw [← h.2]; abel

theorem isLadder_iff : IsLadder O₁ O₂ A a b ↔ O₁ * A = A * O₁ + a • A ∧ O₂ * A = A * O₂ + b • A :=
  ⟨fun h => ⟨h.mul_left₁, h.mul_left₂⟩, fun h => ⟨by rw [h.1]; abel, by rw [h.2]; abel⟩⟩

/-- `ladder (λ, κ) · ladder (λ', κ') ∈ ladder (λ + λ', κ + κ')`. -/
theorem IsLadder.mul (hA : IsLadder O₁ O₂ A a b) (hB : IsLadder O₁ O₂ B c d) :
    IsLadder O₁ O₂ (A * B) (a + c) (b + d) := by
  rw [isLadder_iff] at hA hB ⊢
  exact ⟨mul_mul_eq_of_mul_eq hA.1 hB.1, mul_mul_eq_of_mul_eq hA.2 hB.2⟩

/-- `anti (λ, κ) · anti (λ', κ') ∈ ladder (λ + κ', λ' + κ)` [BDeSS06b, Proposition 3 (ii)]. -/
theorem IsAntiLadder.mul (hA : IsAntiLadder O₁ O₂ A a b) (hB : IsAntiLadder O₁ O₂ B c d) :
    IsLadder O₁ O₂ (A * B) (a + d) (c + b) := by
  rw [isLadder_iff]
  exact ⟨mul_mul_eq_of_mul_eq hA.1 hB.2, by rw [add_comm c b]; exact mul_mul_eq_of_mul_eq hA.2 hB.1⟩

/-- `ladder (λ, κ) · anti (λ', κ') ∈ anti (λ + λ', κ + κ')` [BDeSS06b, Proposition 3 (iii)]. -/
theorem IsLadder.mul_isAntiLadder (hA : IsLadder O₁ O₂ A a b) (hB : IsAntiLadder O₁ O₂ B c d) :
    IsAntiLadder O₁ O₂ (A * B) (a + c) (b + d) := by
  rw [isLadder_iff] at hA
  exact And.intro (mul_mul_eq_of_mul_eq hA.1 hB.1) (mul_mul_eq_of_mul_eq hA.2 hB.2)

/-- `anti (λ', κ') · ladder (λ, κ) ∈ anti (λ' + κ, λ + κ')` [BDeSS06b, Proposition 3 (iii)]. -/
theorem IsAntiLadder.mul_isLadder (hB : IsAntiLadder O₁ O₂ B c d) (hA : IsLadder O₁ O₂ A a b) :
    IsAntiLadder O₁ O₂ (B * A) (c + b) (a + d) := by
  rw [isLadder_iff] at hA
  exact And.intro (mul_mul_eq_of_mul_eq hB.1 hA.2)
    (by rw [add_comm a d]; exact mul_mul_eq_of_mul_eq hB.2 hA.1)

theorem IsLadder.add (hA : IsLadder O₁ O₂ A a b) (hB : IsLadder O₁ O₂ B a b) :
    IsLadder O₁ O₂ (A + B) a b := by
  constructor
  · rw [mul_add, add_mul, smul_add, ← hA.1, ← hB.1]; abel
  · rw [mul_add, add_mul, smul_add, ← hA.2, ← hB.2]; abel

theorem IsAntiLadder.add (hA : IsAntiLadder O₁ O₂ A a b) (hB : IsAntiLadder O₁ O₂ B a b) :
    IsAntiLadder O₁ O₂ (A + B) a b := by
  constructor
  · rw [mul_add, add_mul, smul_add, hA.1, hB.1]; abel
  · rw [mul_add, add_mul, smul_add, hA.2, hB.2]; abel

theorem IsLadder.smul (r : 𝕜) (hA : IsLadder O₁ O₂ A a b) : IsLadder O₁ O₂ (r • A) a b := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hA.1, smul_comm]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hA.2, smul_comm]

theorem IsAntiLadder.smul (r : 𝕜) (hA : IsAntiLadder O₁ O₂ A a b) :
    IsAntiLadder O₁ O₂ (r • A) a b := by
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, hA.1, smul_add, smul_comm]
  · rw [mul_smul_comm, smul_mul_assoc, hA.2, smul_add, smul_comm]

theorem isLadder_zero : IsLadder O₁ O₂ (0 : R) a b := by simp [IsLadder]

theorem isAntiLadder_zero : IsAntiLadder O₁ O₂ (0 : R) a b := by simp [IsAntiLadder]

/-- `O₁` and `O₂` are ladders of degree `(0, 0)` once they commute. -/
theorem isLadder_self (h : O₁ * O₂ = O₂ * O₁) : IsLadder O₁ O₂ O₁ (0 : 𝕜) 0 ∧
    IsLadder O₁ O₂ O₂ (0 : 𝕜) 0 := by
  simp [IsLadder, h]

/-- A degree-`(0, 0)` ladder is an element commuting with `O₁` and `O₂`. -/
theorem isLadder_zero_iff : IsLadder O₁ O₂ A (0 : 𝕜) 0 ↔ O₁ * A = A * O₁ ∧ O₂ * A = A * O₂ := by
  simp [IsLadder, sub_eq_zero]

/-- **The inverse of an invertible degree-`(0, 0)` ladder is one.** -/
theorem IsLadder.ringInverse (h : IsLadder O₁ O₂ A (0 : 𝕜) 0) (hA : IsUnit A) :
    IsLadder O₁ O₂ (Ring.inverse A) (0 : 𝕜) 0 := by
  obtain ⟨u, rfl⟩ := hA
  rw [isLadder_zero_iff] at h ⊢
  rw [Ring.inverse_unit]
  exact ⟨(Commute.units_inv_right h.1).eq, (Commute.units_inv_right h.2).eq⟩

/-- Ladders are preserved by algebra homomorphisms. -/
theorem IsLadder.map (φ : R →ₐ[𝕜] S) (h : IsLadder O₁ O₂ A a b) :
    IsLadder (φ O₁) (φ O₂) (φ A) a b := by
  constructor
  · rw [← map_mul, ← map_mul, ← map_sub, h.1, map_smul]
  · rw [← map_mul, ← map_mul, ← map_sub, h.2, map_smul]

/-- Anti-ladders are preserved by algebra homomorphisms. -/
theorem IsAntiLadder.map (φ : R →ₐ[𝕜] S) (h : IsAntiLadder O₁ O₂ A a b) :
    IsAntiLadder (φ O₁) (φ O₂) (φ A) a b := by
  constructor
  · rw [← map_mul, ← map_mul, h.1, map_add, map_smul, map_mul]
  · rw [← map_mul, ← map_mul, h.2, map_add, map_smul, map_mul]

end Algebra

section Half

variable {𝕜 R : Type*} [Field 𝕜] [CharZero 𝕜] [Ring R] [Algebra 𝕜 R] {O₁ O₂ P Q A B : R} {a b : 𝕜}

/-- **The ladder relations for `P = ½(O₁ + O₂)` and `Q = ½(O₁ − O₂)`**: `A` is a ladder of degree
`(λ, κ)` iff `[P, A] = ½(λ + κ)A` and `[Q, A] = ½(λ − κ)A`. -/
theorem isLadder_iff_half (hP : O₁ + O₂ = (2 : 𝕜) • P) (hQ : O₁ - O₂ = (2 : 𝕜) • Q) :
    IsLadder O₁ O₂ A a b ↔
      P * A - A * P = ((a + b) / 2) • A ∧ Q * A - A * Q = ((a - b) / 2) • A := by
  have h1 : O₁ = P + Q := by
    have : (2 : 𝕜) • O₁ = (2 : 𝕜) • (P + Q) := by
      rw [smul_add, ← hP, ← hQ, two_smul]; abel
    exact smul_right_injective R (two_ne_zero) this
  have h2 : O₂ = P - Q := by
    have : (2 : 𝕜) • O₂ = (2 : 𝕜) • (P - Q) := by
      rw [smul_sub, ← hP, ← hQ, two_smul]; abel
    exact smul_right_injective R (two_ne_zero) this
  subst h1 h2
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : P * A - A * P = (1 / 2 : 𝕜) • ((P + Q) * A - A * (P + Q) + ((P - Q) * A - A * (P - Q))) := by
      rw [← sub_eq_zero]; simp only [mul_add, add_mul, mul_sub, sub_mul]; module
    have e2 : Q * A - A * Q = (1 / 2 : 𝕜) • ((P + Q) * A - A * (P + Q) - ((P - Q) * A - A * (P - Q))) := by
      rw [← sub_eq_zero]; simp only [mul_add, add_mul, mul_sub, sub_mul]; module
    rw [e1, e2, h1, h2]
    constructor <;> module
  · rintro ⟨h1, h2⟩
    constructor
    · have : (P + Q) * A - A * (P + Q) = (P * A - A * P) + (Q * A - A * Q) := by noncomm_ring
      rw [this, h1, h2]; module
    · have : (P - Q) * A - A * (P - Q) = (P * A - A * P) - (Q * A - A * Q) := by noncomm_ring
      rw [this, h1, h2]; module

/-- **The anti-ladder relations for `P = ½(O₁ + O₂)` and `Q = ½(O₁ − O₂)`**: `B` is an anti-ladder
of degree `(λ, κ)` iff `PB = BP + ½(λ + κ)B` and `QB = −BQ + ½(λ − κ)B`. -/
theorem isAntiLadder_iff_half (hP : O₁ + O₂ = (2 : 𝕜) • P) (hQ : O₁ - O₂ = (2 : 𝕜) • Q) :
    IsAntiLadder O₁ O₂ B a b ↔
      P * B = B * P + ((a + b) / 2) • B ∧ Q * B = -(B * Q) + ((a - b) / 2) • B := by
  have h1 : O₁ = P + Q := by
    have : (2 : 𝕜) • O₁ = (2 : 𝕜) • (P + Q) := by
      rw [smul_add, ← hP, ← hQ, two_smul]; abel
    exact smul_right_injective R (two_ne_zero) this
  have h2 : O₂ = P - Q := by
    have : (2 : 𝕜) • O₂ = (2 : 𝕜) • (P - Q) := by
      rw [smul_sub, ← hP, ← hQ, two_smul]; abel
    exact smul_right_injective R (two_ne_zero) this
  subst h1 h2
  constructor
  · rintro ⟨h1, h2⟩
    have e1 : P * B = (1 / 2 : 𝕜) • ((P + Q) * B + (P - Q) * B) := by
      rw [← sub_eq_zero]; simp only [add_mul, sub_mul]; module
    have e2 : Q * B = (1 / 2 : 𝕜) • ((P + Q) * B - (P - Q) * B) := by
      rw [← sub_eq_zero]; simp only [add_mul, sub_mul]; module
    rw [e1, e2, h1, h2]
    simp only [mul_add, mul_sub]
    constructor <;> module
  · rintro ⟨h1, h2⟩
    constructor
    · rw [add_mul, h1, h2, mul_sub]; module
    · rw [sub_mul, h1, h2, mul_add]; module

end Half

/-- A combination `αu + βv` of eigenvectors of eigenvalues `0` and `2`, both coefficients nonzero,
is no eigenvector. -/
theorem apply_smul_add_smul_ne_smul_of_eigen_zero_two {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    {O : Module.End K V} {u v : V} (hu : O u = 0) (hv : O v = (2 : K) • v) (hu0 : u ≠ 0)
    (hv0 : v ≠ 0) {α β : K} (hα : α ≠ 0) (hβ : β ≠ 0) (c : K) :
    O (α • u + β • v) ≠ c • (α • u + β • v) := by
  intro h
  rw [map_add, map_smul, map_smul, hu, hv, smul_zero, zero_add, smul_smul] at h
  have h2 := congrArg O h
  rw [map_smul, hv, map_smul, map_add, map_smul, map_smul, hu, hv, smul_zero, zero_add, smul_smul,
    smul_smul, smul_smul] at h2
  -- `2(2β) v = c (2β) v`, so `c = 2`
  have hc : c = 2 := by
    have : ((2 : K) * (β * 2) - c * (β * 2)) • v = 0 := by
      rw [sub_smul, show (2 : K) * (β * 2) = β * 2 * 2 by ring, show c * (β * 2) = c * β * 2 by ring,
        h2, sub_self]
    rcases smul_eq_zero.1 this with e | e
    · have : (2 - c) * (β * 2) = 0 := by rw [← e]; ring
      rcases mul_eq_zero.1 this with e' | e'
      · exact (sub_eq_zero.1 e').symm
      · exact absurd e' (mul_ne_zero hβ two_ne_zero)
    · exact absurd e hv0
  subst hc
  have : ((2 : K) * α) • u = 0 := by
    have h' := h
    rw [smul_add, smul_smul, smul_smul, mul_comm (2 : K) β] at h'
    exact add_eq_right.1 h'.symm
  rcases smul_eq_zero.1 this with e | e
  · exact mul_ne_zero two_ne_zero hα e
  · exact hu0 e

/-! ## The endomorphisms leaving a subspace invariant -/

section Invariant

variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- The endomorphisms leaving `p` invariant, a subalgebra of `End(V)`. -/
def invariantEndSubalgebra (p : Submodule K V) : Subalgebra K (Module.End K V) where
  carrier := {T | ∀ f ∈ p, T f ∈ p}
  mul_mem' hS hT f hf := hS _ (hT f hf)
  add_mem' hS hT f hf := add_mem (hS f hf) (hT f hf)
  algebraMap_mem' c f hf := by
    rw [Module.algebraMap_end_apply]; exact Submodule.smul_mem _ _ hf

theorem mem_invariantEndSubalgebra {p : Submodule K V} {T : Module.End K V} :
    T ∈ invariantEndSubalgebra p ↔ ∀ f ∈ p, T f ∈ p :=
  Iff.rfl

/-- **The restriction `T ↦ T|_p`**, an algebra homomorphism from the endomorphisms leaving `p`
invariant to `End(p)`. -/
def invariantEndRestrict (p : Submodule K V) :
    invariantEndSubalgebra p →ₐ[K] Module.End K p where
  toFun T := (T : Module.End K V).restrict T.2
  map_one' := LinearMap.ext fun _ => rfl
  map_mul' _ _ := LinearMap.ext fun _ => rfl
  map_zero' := LinearMap.ext fun _ => rfl
  map_add' _ _ := LinearMap.ext fun _ => rfl
  commutes' _ := LinearMap.ext fun _ => rfl

theorem invariantEndRestrict_apply (p : Submodule K V) (T : invariantEndSubalgebra p) (f : p) :
    ((invariantEndRestrict p T f : p) : V) = (T : Module.End K V) f := rfl

end Invariant

/-! ## Joint eigenspace decompositions -/

section Decomposition

variable {K V ι : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] [DecidableEq ι]

/-- **A joint eigenspace decomposition**: `V = ⨆ᵢ Nᵢ`, `O₁ = (μ i).1` and `O₂ = (μ i).2` on `Nᵢ`,
`O₁` and `O₂` commuting, `μ` injective. -/
structure IsJointEigenDecomposition (O₁ O₂ : Module.End K V) (N : ι → Submodule K V)
    (μ : ι → ℤ × ℤ) : Prop where
  comm : O₁ * O₂ = O₂ * O₁
  top : ⨆ i, N i = ⊤
  eigen₁ : ∀ i, ∀ v ∈ N i, O₁ v = (((μ i).1 : ℤ) : K) • v
  eigen₂ : ∀ i, ∀ v ∈ N i, O₂ v = (((μ i).2 : ℤ) : K) • v
  inj : Function.Injective μ

omit [DecidableEq ι] in
/-- **Joint eigenspaces of commuting operators with distinct eigenvalues are independent.** -/
theorem iSupIndep_of_jointEigen {O₁ O₂ : Module.End K V} (comm : O₁ * O₂ = O₂ * O₁)
    {N : ι → Submodule K V} {μ : ι → ℤ × ℤ}
    (eigen₁ : ∀ i, ∀ v ∈ N i, O₁ v = (((μ i).1 : ℤ) : K) • v)
    (eigen₂ : ∀ i, ∀ v ∈ N i, O₂ v = (((μ i).2 : ℤ) : K) • v)
    (inj : Function.Injective μ) : iSupIndep N := by
  let f : Fin 2 → Module.End K V := ![O₁, O₂]
  have hcomm : ∀ i j, Commute (f i) (f j) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, Commute, SemiconjBy, comm]
  have hind := Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun i j φ => Module.End.mapsTo_maxGenEigenspace_of_comm (hcomm j i) φ)
  let χ : ι → Fin 2 → K := fun i => ![(((μ i).1 : ℤ) : K), (((μ i).2 : ℤ) : K)]
  have hχ : Function.Injective χ := by
    intro i j hij
    have h1 := congrFun hij 0
    have h2 := congrFun hij 1
    simp only [χ, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_inj] at h1 h2
    exact inj (Prod.ext h1 h2)
  refine (hind.comp hχ).mono fun i v hv => ?_
  simp only [Function.comp_apply, Submodule.mem_iInf]
  intro j
  refine Module.End.eigenspace_le_maxGenEigenspace ?_
  rw [Module.End.mem_eigenspace_iff]
  fin_cases j
  · simpa [f, χ] using eigen₁ i v hv
  · simpa [f, χ] using eigen₂ i v hv

namespace IsJointEigenDecomposition

variable {O₁ O₂ : Module.End K V} {N : ι → Submodule K V} {μ : ι → ℤ × ℤ}
  (h : IsJointEigenDecomposition O₁ O₂ N μ)
include h

omit [DecidableEq ι] in
/-- **The pieces are independent.** -/
theorem iSupIndep : iSupIndep N :=
  iSupIndep_of_jointEigen h.comm h.eigen₁ h.eigen₂ h.inj

/-- **The sum is direct.** -/
theorem isInternal : DirectSum.IsInternal N :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.iSupIndep h.top

/-- Two linear maps out of `V` agreeing on every piece are equal. -/
theorem ext_on {W : Type*} [AddCommGroup W] [Module K W] {L L' : V →ₗ[K] W}
    (hL : ∀ i, ∀ v ∈ N i, L v = L' v) : L = L' :=
  h.isInternal.linearMap_ext hL

/-- The decomposition `V ≃ ⨁ᵢ Nᵢ`, `DirectSum.IsInternal.equiv`. -/
abbrev equiv : (DirectSum ι fun i => N i) ≃ₗ[K] V := h.isInternal.equiv

theorem equiv_symm_of_mem {i : ι} {v : V} (hv : v ∈ N i) :
    h.equiv.symm v = DirectSum.lof K ι (fun i => N i) i ⟨v, hv⟩ :=
  h.isInternal.equiv_symm_of_mem hv

/-- **The projection** onto `Nᵢ` along the other pieces, `DirectSum.IsInternal.proj`. -/
def proj (i : ι) : Module.End K V := h.isInternal.proj i

theorem proj_of_mem (i : ι) {j : ι} {v : V} (hv : v ∈ N j) :
    h.proj i v = if j = i then v else 0 :=
  h.isInternal.proj_of_mem i hv

theorem proj_mem (i : ι) (v : V) : h.proj i v ∈ N i := h.isInternal.proj_mem i v

theorem proj_eq_self {i : ι} {v : V} (hv : v ∈ N i) : h.proj i v = v := h.isInternal.proj_eq_self hv

theorem proj_eq_zero {i j : ι} (hij : j ≠ i) {v : V} (hv : v ∈ N j) : h.proj i v = 0 :=
  h.isInternal.proj_eq_zero hij hv

theorem proj_eigen₁ (i : ι) : h.proj i * O₁ = (((μ i).1 : ℤ) : K) • h.proj i := by
  refine h.ext_on fun j v hv => ?_
  rw [Module.End.mul_apply, h.eigen₁ j v hv, map_smul, LinearMap.smul_apply, h.proj_of_mem i hv]
  split_ifs with hji
  · subst hji; rfl
  · simp

theorem proj_eigen₂ (i : ι) : h.proj i * O₂ = (((μ i).2 : ℤ) : K) • h.proj i := by
  refine h.ext_on fun j v hv => ?_
  rw [Module.End.mul_apply, h.eigen₂ j v hv, map_smul, LinearMap.smul_apply, h.proj_of_mem i hv]
  split_ifs with hji
  · subst hji; rfl
  · simp

theorem eigen₁_proj (i : ι) : O₁ * h.proj i = (((μ i).1 : ℤ) : K) • h.proj i :=
  LinearMap.ext fun v => h.eigen₁ i _ (h.proj_mem i v)

theorem eigen₂_proj (i : ι) : O₂ * h.proj i = (((μ i).2 : ℤ) : K) • h.proj i :=
  LinearMap.ext fun v => h.eigen₂ i _ (h.proj_mem i v)

/-- **`v = ∑ᵢ proj i v`**, a finite sum. -/
theorem eq_finsum_proj (v : V) :
    (Function.support fun i => h.proj i v).Finite ∧ v = ∑ᶠ i, h.proj i v :=
  h.isInternal.eq_finsum_proj v

/-- **A joint eigenvector lies in the sum of the pieces of its eigenvalue.** -/
theorem mem_iSup_of_eigen {w : V} {c d : K} (h₁ : O₁ w = c • w) (h₂ : O₂ w = d • w) :
    w ∈ ⨆ (j) (_ : (((μ j).1 : ℤ) : K) = c ∧ (((μ j).2 : ℤ) : K) = d), N j := by
  obtain ⟨hfin, hw⟩ := h.eq_finsum_proj w
  rw [hw, finsum_eq_sum _ hfin]
  refine Submodule.sum_mem _ fun j _ => ?_
  have e₁ : (((μ j).1 : ℤ) : K) • h.proj j w = c • h.proj j w := by
    rw [← LinearMap.smul_apply, ← h.proj_eigen₁, Module.End.mul_apply, h₁, map_smul]
  have e₂ : (((μ j).2 : ℤ) : K) • h.proj j w = d • h.proj j w := by
    rw [← LinearMap.smul_apply, ← h.proj_eigen₂, Module.End.mul_apply, h₂, map_smul]
  by_cases hj : (((μ j).1 : ℤ) : K) = c ∧ (((μ j).2 : ℤ) : K) = d
  · exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (h.proj_mem j w))
  · have hz : h.proj j w = 0 := by
      rcases not_and_or.1 hj with hj | hj
      · rw [← sub_eq_zero, ← sub_smul] at e₁
        rcases smul_eq_zero.1 e₁ with e | e
        · exact absurd (sub_eq_zero.1 e) hj
        · exact e
      · rw [← sub_eq_zero, ← sub_smul] at e₂
        rcases smul_eq_zero.1 e₂ with e | e
        · exact absurd (sub_eq_zero.1 e) hj
        · exact e
    rw [hz]; exact zero_mem _

/-- **A ladder of degree `(λ, κ)` maps `Nᵢ` into the sum of the `Nⱼ` with `μ j = μ i + (λ, κ)`**
[BDeSS06b, Proposition 4]. -/
theorem isLadder_mem_iSup {A : Module.End K V} {a b : K} (hA : IsLadder O₁ O₂ A a b) {i : ι}
    {v : V} (hv : v ∈ N i) :
    A v ∈ ⨆ (j) (_ : (((μ j).1 : ℤ) : K) = ((μ i).1 : ℤ) + a ∧
      (((μ j).2 : ℤ) : K) = ((μ i).2 : ℤ) + b), N j := by
  refine h.mem_iSup_of_eigen ?_ ?_
  · rw [← Module.End.mul_apply, hA.mul_left₁, LinearMap.add_apply, Module.End.mul_apply,
      h.eigen₁ i v hv, map_smul, LinearMap.smul_apply, add_smul]
  · rw [← Module.End.mul_apply, hA.mul_left₂, LinearMap.add_apply, Module.End.mul_apply,
      h.eigen₂ i v hv, map_smul, LinearMap.smul_apply, add_smul]

/-- **An anti-ladder of degree `(λ, κ)` maps `Nᵢ` into the sum of the `Nⱼ` with
`μ j = ((μ i).2 + λ, (μ i).1 + κ)`** [BDeSS06b, Proposition 5]. -/
theorem isAntiLadder_mem_iSup {B : Module.End K V} {a b : K} (hB : IsAntiLadder O₁ O₂ B a b)
    {i : ι} {v : V} (hv : v ∈ N i) :
    B v ∈ ⨆ (j) (_ : (((μ j).1 : ℤ) : K) = ((μ i).2 : ℤ) + a ∧
      (((μ j).2 : ℤ) : K) = ((μ i).1 : ℤ) + b), N j := by
  refine h.mem_iSup_of_eigen ?_ ?_
  · rw [← Module.End.mul_apply, hB.1, LinearMap.add_apply, Module.End.mul_apply,
      h.eigen₂ i v hv, map_smul, LinearMap.smul_apply, add_smul]
  · rw [← Module.End.mul_apply, hB.2, LinearMap.add_apply, Module.End.mul_apply,
      h.eigen₁ i v hv, map_smul, LinearMap.smul_apply, add_smul]

/-! ### The blocks `proj i' ∘ A ∘ proj i` -/

/-- The block `A^{i'}_i = proj i' ∘ A ∘ proj i` of an endomorphism. -/
def block (A : Module.End K V) (i i' : ι) : Module.End K V := h.proj i' * A * h.proj i

/-- **`A v = ∑ᵢ A (proj i v)`**, the decomposition `A = ∑ᵢ Aᵢ`, a finite sum on each `v`. -/
theorem apply_eq_finsum_proj (A : Module.End K V) (v : V) :
    (Function.support fun i => A (h.proj i v)).Finite ∧ A v = ∑ᶠ i, A (h.proj i v) := by
  obtain ⟨hfin, hv⟩ := h.eq_finsum_proj v
  have hsub : (Function.support fun i => A (h.proj i v)) ⊆ Function.support fun i => h.proj i v :=
    fun i hi hz => hi (by simp only at hz ⊢; rw [hz, map_zero])
  refine ⟨hfin.subset hsub, ?_⟩
  conv_lhs => rw [hv]
  rw [finsum_eq_sum _ hfin, map_sum, finsum_eq_sum_of_support_subset _ (s := hfin.toFinset)
    fun i hi => hfin.mem_toFinset.2 (hsub hi)]

/-- **`A (proj i v) = ∑_{i'} A^{i'}_i v`**, a finite sum. -/
theorem proj_apply_eq_finsum_block (A : Module.End K V) (i : ι) (v : V) :
    (Function.support fun i' => h.block A i i' v).Finite ∧
      A (h.proj i v) = ∑ᶠ i', h.block A i i' v :=
  h.eq_finsum_proj (A (h.proj i v))

/-- `Aᵢ = A ∘ proj i` is `A` on `Nᵢ` and `0` on the other pieces. -/
theorem proj_restrict (A : Module.End K V) {i j : ι} {v : V} (hv : v ∈ N j) :
    A (h.proj i v) = if j = i then A v else 0 := by
  rw [h.proj_of_mem i hv]; split_ifs <;> simp

/-- The block `A^{i'}_i` maps into `N i'`. -/
theorem block_mem (A : Module.End K V) (i i' : ι) (v : V) : h.block A i i' v ∈ N i' :=
  h.proj_mem i' _

/-- The block `A^{i'}_i` vanishes on `Nⱼ`, `j ≠ i`. -/
theorem block_eq_zero (A : Module.End K V) {i i' j : ι} (hj : j ≠ i) {v : V} (hv : v ∈ N j) :
    h.block A i i' v = 0 := by
  simp [block, h.proj_eq_zero hj hv]

/-- **The block `A^{i'}_i` is a ladder of degree `μ i' − μ i`.** -/
theorem isLadder_block (A : Module.End K V) (i i' : ι) :
    IsLadder O₁ O₂ (h.block A i i') (((μ i').1 - (μ i).1 : ℤ) : K)
      (((μ i').2 - (μ i).2 : ℤ) : K) := by
  constructor
  · rw [block, ← mul_assoc, ← mul_assoc, h.eigen₁_proj, mul_assoc, mul_assoc, h.proj_eigen₁]
    simp only [smul_mul_assoc, mul_smul_comm, Int.cast_sub, sub_smul, mul_assoc]
  · rw [block, ← mul_assoc, ← mul_assoc, h.eigen₂_proj, mul_assoc, mul_assoc, h.proj_eigen₂]
    simp only [smul_mul_assoc, mul_smul_comm, Int.cast_sub, sub_smul, mul_assoc]

/-- **The block `A^{i'}_i` is an anti-ladder of degree
`((μ i').1 − (μ i).2, (μ i').2 − (μ i).1)`.** -/
theorem isAntiLadder_block (A : Module.End K V) (i i' : ι) :
    IsAntiLadder O₁ O₂ (h.block A i i') (((μ i').1 - (μ i).2 : ℤ) : K)
      (((μ i').2 - (μ i).1 : ℤ) : K) := by
  constructor
  · rw [block, ← mul_assoc, ← mul_assoc, h.eigen₁_proj, mul_assoc, mul_assoc, h.proj_eigen₂]
    simp only [smul_mul_assoc, mul_smul_comm, Int.cast_sub, sub_smul, mul_assoc]
    abel
  · rw [block, ← mul_assoc, ← mul_assoc, h.eigen₂_proj, mul_assoc, mul_assoc, h.proj_eigen₁]
    simp only [smul_mul_assoc, mul_smul_comm, Int.cast_sub, sub_smul, mul_assoc]
    abel

/-! ### The decomposition into ladders -/

/-- The projection onto the joint eigenspace of eigenvalue `q`, `∑_{μ i = q} proj i`. -/
def eigenProj (q : ℤ × ℤ) : Module.End K V :=
  h.isInternal.lift fun i => if μ i = q then (N i).subtype else 0

theorem eigenProj_of_mem (q : ℤ × ℤ) {j : ι} {v : V} (hv : v ∈ N j) :
    h.eigenProj q v = if μ j = q then v else 0 := by
  rw [eigenProj, h.isInternal.lift_of_mem _ hv]
  split_ifs <;> rfl

theorem eigen₁_eigenProj (q : ℤ × ℤ) (w : V) :
    O₁ (h.eigenProj q w) = ((q.1 : ℤ) : K) • h.eigenProj q w := by
  have := h.ext_on (L := O₁ * h.eigenProj q) (L' := ((q.1 : ℤ) : K) • h.eigenProj q)
    fun j v hv => by
      rw [Module.End.mul_apply, LinearMap.smul_apply, h.eigenProj_of_mem q hv]
      split_ifs with hj
      · rw [h.eigen₁ j v hv, hj]
      · simp
  exact congrArg (fun L : Module.End K V => L w) this

theorem eigen₂_eigenProj (q : ℤ × ℤ) (w : V) :
    O₂ (h.eigenProj q w) = ((q.2 : ℤ) : K) • h.eigenProj q w := by
  have := h.ext_on (L := O₂ * h.eigenProj q) (L' := ((q.2 : ℤ) : K) • h.eigenProj q)
    fun j v hv => by
      rw [Module.End.mul_apply, LinearMap.smul_apply, h.eigenProj_of_mem q hv]
      split_ifs with hj
      · rw [h.eigen₂ j v hv, hj]
      · simp
  exact congrArg (fun L : Module.End K V => L w) this

/-- `w = ∑_q eigenProj q w`, a finite sum. -/
theorem eq_finsum_eigenProj (w : V) :
    (Function.support fun q => h.eigenProj q w).Finite ∧ w = ∑ᶠ q, h.eigenProj q w := by
  refine Submodule.iSup_induction N
    (motive := fun w => (Function.support fun q => h.eigenProj q w).Finite ∧
      w = ∑ᶠ q, h.eigenProj q w)
    (h.top ▸ Submodule.mem_top) (fun j v hv => ?_) (by simp) (fun x y hx hy => ?_)
  · have hz : ∀ q, q ≠ μ j → h.eigenProj q v = 0 := fun q hq => by
      simp [h.eigenProj_of_mem q hv, Ne.symm hq]
    refine ⟨(Set.finite_singleton (μ j)).subset fun q hq => by_contra fun hne => hq (hz q hne), ?_⟩
    rw [finsum_eq_single _ (μ j) hz, h.eigenProj_of_mem _ hv]
    simp
  · simp only [map_add]
    refine ⟨(hx.1.union hy.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hx.1 hy.1, ← hx.2, ← hy.2]

/-- **The part `A_p` of degree `p` of an endomorphism**:
`A_p = ∑ᵢ eigenProj (μ i + p) ∘ A ∘ proj i`. -/
def ladderPart (A : Module.End K V) (p : ℤ × ℤ) : Module.End K V :=
  h.isInternal.lift fun i => h.eigenProj (μ i + p) ∘ₗ A ∘ₗ (N i).subtype

theorem ladderPart_of_mem (A : Module.End K V) (p : ℤ × ℤ) {i : ι} {v : V} (hv : v ∈ N i) :
    h.ladderPart A p v = h.eigenProj (μ i + p) (A v) :=
  h.isInternal.lift_of_mem _ hv

/-- **`A_p` is a ladder of degree `p`.** -/
theorem isLadder_ladderPart (A : Module.End K V) (p : ℤ × ℤ) :
    IsLadder O₁ O₂ (h.ladderPart A p) ((p.1 : ℤ) : K) ((p.2 : ℤ) : K) := by
  constructor
  · refine h.ext_on fun i v hv => ?_
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h.eigen₁ i v hv, map_smul,
      h.ladderPart_of_mem A p hv, h.eigen₁_eigenProj, LinearMap.smul_apply,
      h.ladderPart_of_mem A p hv, ← sub_smul]
    congr 1; simp only [Prod.fst_add]; push_cast; ring
  · refine h.ext_on fun i v hv => ?_
    rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply, h.eigen₂ i v hv, map_smul,
      h.ladderPart_of_mem A p hv, h.eigen₂_eigenProj, LinearMap.smul_apply,
      h.ladderPart_of_mem A p hv, ← sub_smul]
    congr 1; simp only [Prod.snd_add]; push_cast; ring

/-- **`A = ∑_p A_p`**: on each `v` finitely many `A_p v` are nonzero and they sum to `A v`. -/
theorem eq_finsum_ladderPart (A : Module.End K V) (v : V) :
    (Function.support fun p => h.ladderPart A p v).Finite ∧ A v = ∑ᶠ p, h.ladderPart A p v := by
  refine Submodule.iSup_induction N
    (motive := fun v => (Function.support fun p => h.ladderPart A p v).Finite ∧
      A v = ∑ᶠ p, h.ladderPart A p v)
    (h.top ▸ Submodule.mem_top) (fun i v hv => ?_) (by simp) (fun x y hx hy => ?_)
  · simp only [h.ladderPart_of_mem A _ hv]
    obtain ⟨hfin, hw⟩ := h.eq_finsum_eigenProj (A v)
    let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.addLeft (μ i)
    refine ⟨(hfin.preimage e.injective.injOn).subset fun p hp => hp, ?_⟩
    conv_lhs => rw [hw]
    exact (finsum_comp_equiv e).symm
  · simp only [map_add]
    refine ⟨(hx.1.union hy.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hx.1 hy.1, ← hx.2, ← hy.2]

/-- **Every endomorphism is a locally finite sum of ladders**: `A = ∑_p A_p` with `A_p` a ladder
of degree `p`. -/
theorem exists_ladder_decomposition (A : Module.End K V) :
    ∃ Ap : ℤ × ℤ → Module.End K V,
      (∀ p, IsLadder O₁ O₂ (Ap p) ((p.1 : ℤ) : K) ((p.2 : ℤ) : K)) ∧
      ∀ v, (Function.support fun p => Ap p v).Finite ∧ A v = ∑ᶠ p, Ap p v :=
  ⟨h.ladderPart A, h.isLadder_ladderPart A, h.eq_finsum_ladderPart A⟩

/-- **An operator acting on each piece by a nonzero scalar is invertible.** -/
theorem isUnit_of_eigen {T : Module.End K V} (ν : ι → K) (hν : ∀ i, ν i ≠ 0)
    (hT : ∀ i, ∀ v ∈ N i, T v = ν i • v) : IsUnit T := by
  rw [Module.End.isUnit_iff]
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hc : ∀ j, h.proj j v = 0 := by
      intro j
      have hPT : h.proj j * T = ν j • h.proj j := h.ext_on fun i u hu => by
        rw [Module.End.mul_apply, hT i u hu, map_smul, LinearMap.smul_apply, h.proj_of_mem j hu]
        split_ifs with hij
        · subst hij; rfl
        · simp
      have := congrArg (fun L : Module.End K V => L v) hPT
      simp only [Module.End.mul_apply, hv, map_zero, LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (hν j)
    rw [(h.eq_finsum_proj v).2]
    simp [hc]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← h.top, iSup_le_iff]
    intro i v hv
    refine ⟨(ν i)⁻¹ • v, ?_⟩
    rw [map_smul, hT i v hv, smul_smul, inv_mul_cancel₀ (hν i), one_smul]

end IsJointEigenDecomposition

/-- **The decomposition for one operator**: if `O` acts on `Nᵢ` by `ν i`, `ν` injective and
`V = ⨆ Nᵢ`, every endomorphism is a locally finite sum `A = ∑_ℓ A_ℓ` with `[O, A_ℓ] = ℓ A_ℓ`, and
`A_ℓ` maps `Nᵢ` into the sum of the `Nⱼ` with `ν j = ν i + ℓ`. -/
theorem exists_ladder_decomposition_single {O : Module.End K V} {N : ι → Submodule K V}
    {ν : ι → ℤ} (htop : ⨆ i, N i = ⊤) (heig : ∀ i, ∀ v ∈ N i, O v = ((ν i : ℤ) : K) • v)
    (hinj : Function.Injective ν) (A : Module.End K V) :
    ∃ Aℓ : ℤ → Module.End K V,
      (∀ ℓ, O * Aℓ ℓ - Aℓ ℓ * O = ((ℓ : ℤ) : K) • Aℓ ℓ) ∧
      (∀ ℓ i, ∀ v ∈ N i, Aℓ ℓ v ∈ ⨆ (j) (_ : ν j = ν i + ℓ), N j) ∧
      ∀ v, (Function.support fun ℓ => Aℓ ℓ v).Finite ∧ A v = ∑ᶠ ℓ, Aℓ ℓ v := by
  have h : IsJointEigenDecomposition O O N (fun i => (ν i, ν i)) :=
    ⟨rfl, htop, heig, heig, fun i j hij => hinj (Prod.ext_iff.1 hij).1⟩
  let g : ℤ → ℤ × ℤ := fun ℓ => (ℓ, ℓ)
  have hg : Function.Injective g := fun a b hab => (Prod.ext_iff.1 hab).1
  have hoff : ∀ p : ℤ × ℤ, p.1 ≠ p.2 → h.ladderPart A p = 0 := by
    intro p hp
    have h1 := (h.isLadder_ladderPart A p).1
    have h2 := (h.isLadder_ladderPart A p).2
    rw [h1, ← sub_eq_zero, ← sub_smul] at h2
    rcases smul_eq_zero.1 h2 with e | e
    · exact absurd (by exact_mod_cast sub_eq_zero.1 e) hp
    · exact e
  refine ⟨fun ℓ => h.ladderPart A (g ℓ), fun ℓ => (h.isLadder_ladderPart A (g ℓ)).1,
    fun ℓ i v hv => ?_, fun v => ?_⟩
  · have := h.isLadder_mem_iSup (h.isLadder_ladderPart A (g ℓ)) hv
    exact (iSup₂_le fun j hj => le_iSup₂_of_le (f := fun j (_ : ν j = ν i + ℓ) => N j) j
      (by exact_mod_cast hj.1) le_rfl) this
  · obtain ⟨hfin, hsum⟩ := h.eq_finsum_ladderPart A v
    have hsub : (Function.support fun p => h.ladderPart A p v) ⊆ Set.range g := by
      intro p hp
      by_contra hnot
      refine hp ?_
      have : p.1 ≠ p.2 := fun e => hnot ⟨p.1, Prod.ext rfl e⟩
      simp [hoff p this]
    refine ⟨(hfin.preimage hg.injOn).subset fun ℓ hℓ => hℓ, ?_⟩
    rw [hsum, ← finsum_mem_range hg (f := fun p => h.ladderPart A p v), finsum_mem_def,
      Set.indicator_eq_self.2 hsub]

end Decomposition

section Pieces

/-! ### Sums of pieces over a condition -/

variable {K V ι : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **A sum of pieces over a condition with at most one solution lies in one piece.** -/
theorem exists_iSup_le_of_unique [Nonempty ι] (N : ι → Submodule K V) {p : ι → Prop} (hp : ∀ j j', p j → p j' → j = j') :
    ∃ j₀, ⨆ (j) (_ : p j), N j ≤ N j₀ := by
  by_cases hex : ∃ j, p j
  · obtain ⟨j₀, hj₀⟩ := hex
    exact ⟨j₀, iSup₂_le fun j hj => (hp j j₀ hj hj₀) ▸ le_rfl⟩
  · exact ⟨Classical.arbitrary ι, iSup₂_le fun j hj => absurd ⟨j, hj⟩ hex⟩

/-- A vector of a sum of pieces over a condition satisfied only by `j₀` lies in `N j₀`. -/
theorem mem_of_mem_iSup_of_imp {N : ι → Submodule K V} {p : ι → Prop} {j₀ : ι}
    (hp : ∀ j, p j → j = j₀) {v : V} (hv : v ∈ ⨆ (j) (_ : p j), N j) : v ∈ N j₀ :=
  (iSup₂_le fun j hj => (hp j hj) ▸ le_rfl : ⨆ (j) (_ : p j), N j ≤ N j₀) hv

/-- A vector of a sum of pieces over a condition satisfied by no index is `0`. -/
theorem eq_zero_of_mem_iSup_of_not {N : ι → Submodule K V} {p : ι → Prop} (hp : ∀ j, ¬ p j) {v : V} (hv : v ∈ ⨆ (j) (_ : p j), N j) : v = 0 := by
  have : ⨆ (j) (_ : p j), N j = ⊥ := by simp [hp]
  rw [this] at hv
  exact (Submodule.mem_bot K).1 hv

end Pieces

end ClassicalAnalysis
