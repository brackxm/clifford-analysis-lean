/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamIrreducibility
public import CliffordAnalysis.Spherical.HodgeDeRhamDimension

/-!
# The `O(m)`-modules `H^s_k` are irreducible for `m ≤ 2`

[DLS11, Theorem 2]: the spaces `H^s_k` of `k`-homogeneous solutions of `d P = d* P = 0` with
`Cl^s_m`-valued `P` are irreducible under the action `(A · P)(x) = Λ(A) P(A⁻¹ x)` of `O(m)`
(`formOrthogonalAction`). `Spherical/HodgeDeRhamIrreducibility.lean` proves it for `m ≥ 3`; here
the low dimensions and the combined statement:

* `hodgeDeRham_eq_bot_or_eq_of_invariant_one` (`m = 1`), `hodgeDeRham_eq_bot_or_eq_of_invariant_two`
  (`m = 2`), and `hodgeDeRham_eq_bot_or_eq_of_invariant'` — **for every `m ≥ 1`, an
  `O(m)`-invariant subspace of `H^s_k` is `0` or `H^s_k`**;
* on the plane: `e₀e₁` anticommutes with the `1`-vectors
  (`mul_planeBivector_of_mem_euclideanGrade_one`, `polynomialRightMul_planeBivector_of_mem`),
  `L₀₁ = −k e₀e₁` on `H^1_k` (`polynomialAngularMomentum_of_mem_hodgeDeRham_two_one`), and
  `dim H^1_k = 2` (`finrank_hodgeDeRham_two_one`).

## The argument

For `s = 0` and `s = m` the space `H^s_k` is `0` for `k ≥ 1` and a line (`ℝ`, `ℝ e_N`) for `k = 0`,
and `H^s_k = 0` for `s > m`; a line has no subspaces but `0` and itself. This settles `m = 1`
and `m = 2`, `s ≠ 1`. For `m = 2`, `s = 1`, `dim H^1_k = 2` (`finrank_hodgeDeRhamSubmodule`), so a
proper invariant subspace `V ≠ 0` is a line `ℝ P`. Every `A ∈ O(2)` acts on it by a scalar `λ_A`,
and the invariance of the sphere pairing gives `λ_A² = 1`. The rotor `s(t)` of the plane is
`s(t/2)²`, so its action is `λ²` with `λ = λ_{A_{s(t/2)}}`: every rotation fixes `P`. Then
`polynomialAngularMomentum_eq_of_spinConj_spinRotor` gives `L₀₁ P = ½(e₀e₁ P − P e₀e₁) = e₀e₁ P`,
as `e₀e₁` anticommutes with the `1`-vectors of `Cl_{0,2}`, and `Γ = −e₀e₁ L₀₁`
(`polynomialAngular_eq_sum`) gives `Γ P = P`. But `Γ P = −k P` for the `k`-homogeneous monogenic
`P` (`polynomialAngular_of_homogeneous_monogenic`), so `(k + 1) P = 0` and `P = 0`.

See the reference key in `references.md`.

-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Lines and the extreme degrees -/

/-- A subspace of a line `ℝ Q₀` is `0` or the whole line. -/
private theorem eq_bot_or_eq_of_forall_eq_smul {H V : Submodule ℝ (CliffordPolynomial m)}
    (hV : V ≤ H) (Q₀ : CliffordPolynomial m) (hH : ∀ P ∈ H, ∃ r : ℝ, P = r • Q₀) :
    V = ⊥ ∨ V = H := by
  by_cases hV0 : V = ⊥
  · exact Or.inl hV0
  right
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
  obtain ⟨r, rfl⟩ := hH P (hV hP)
  have hr : r ≠ 0 := fun h => hP0 (by rw [h, zero_smul])
  refine le_antisymm hV fun Q hQ => ?_
  obtain ⟨r', rfl⟩ := hH Q hQ
  rw [show r' • Q₀ = (r' / r) • (r • Q₀) by rw [smul_smul, div_mul_cancel₀ _ hr]]
  exact V.smul_mem _ hP

/-- For `s = 0` or `s ≥ m`, every subspace of `H^s_k` is `0` or `H^s_k`. -/
private theorem hodgeDeRham_eq_bot_or_eq_of_extreme {s k : ℕ} (hs : s = 0 ∨ m ≤ s)
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeDeRhamSubmodule m s k) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule m s k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rcases hs with rfl | hs
    · exact eq_bot_or_eq_of_forall_eq_smul hV _ fun P hP => mem_hodgeDeRham_zero_zero_iff.1 hP
    · rcases hs.lt_or_eq with hs | rfl
      · exact Or.inl (eq_bot_iff.2 (hV.trans (hodgeDeRhamSubmodule_eq_bot_of_lt hs).le))
      · exact eq_bot_or_eq_of_forall_eq_smul hV _ fun P hP => mem_hodgeDeRham_self_zero_iff.1 hP
  · left
    refine eq_bot_iff.2 (hV.trans ?_)
    rcases hs with rfl | hs
    · exact (hodgeDeRhamSubmodule_zero_left_eq_bot hk.ne').le
    · rcases hs.lt_or_eq with hs | rfl
      · exact (hodgeDeRhamSubmodule_eq_bot_of_lt hs).le
      · exact (hodgeDeRhamSubmodule_self_eq_bot hk.ne').le

/-! ## The plane: `e₀ e₁` on `H^1_k(ℝ²)` -/

local notation "𝔢₀" => euclideanCliffordGenerator (0 : Fin 2)
local notation "𝔢₁" => euclideanCliffordGenerator (1 : Fin 2)

private theorem plane_ne : (0 : Fin 2) ≠ 1 := by decide

/-- `e₀ e₁` anticommutes with the `1`-vectors of `Cl_{0,2}`. -/
theorem mul_planeBivector_of_mem_euclideanGrade_one {c : EuclideanCliffordAlgebra 2}
    (hc : c ∈ euclideanGrade 2 1) : c * (𝔢₀ * 𝔢₁) = -(𝔢₀ * 𝔢₁ * c) := by
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨S, hS, rfl⟩ := hx
    rw [euclideanCliffordBasis_eq_monomial]
    obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hS
    fin_cases t
    · change euclideanCliffordMonomial 2 {0} * (𝔢₀ * 𝔢₁) =
        -(𝔢₀ * 𝔢₁ * euclideanCliffordMonomial 2 {0})
      rw [bivector_mul_monomial_anticomm (by simp) (by simp), neg_neg]
    · change euclideanCliffordMonomial 2 {1} * (𝔢₀ * 𝔢₁) =
        -(𝔢₀ * 𝔢₁ * euclideanCliffordMonomial 2 {1})
      have h := bivector_mul_monomial_anticomm (m := 2) (i := 1) (j := 0) (S := {1})
        (by simp) (by simp)
      rw [eq_neg_of_add_eq_zero_right (euclideanCliffordGenerator_anticommute plane_ne), neg_mul,
        mul_neg, neg_neg] at h
      exact h.symm
  | zero => rw [zero_mul, mul_zero, neg_zero]
  | add x y _ _ hx hy => rw [add_mul, hx, hy, mul_add, neg_add]
  | smul r x _ hx => rw [smul_mul_assoc, hx, mul_smul_comm, smul_neg]

/-- On `H^1_k(ℝ²)`, `P e₀e₁ = −e₀e₁ P`. -/
theorem polynomialRightMul_planeBivector_of_mem {k : ℕ} {P : CliffordPolynomial 2}
    (hP : P ∈ hodgeDeRhamSubmodule 2 1 k) :
    polynomialRightMul (𝔢₀ * 𝔢₁) P = -((𝔢₀ * 𝔢₁) • P) := by
  apply cliffordPolynomialRealize_injective 2
  funext x
  rw [cliffordPolynomialRealize_polynomialRightMul, map_neg, Pi.neg_apply,
    cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_planeBivector_of_mem_euclideanGrade_one
    (cliffordPolynomialRealize_mem_euclideanGrade hP.2 x)

/-- **`L₀₁ = −k e₀e₁` on `H^1_k(ℝ²)`**: `Γ = −e₀e₁ L₀₁` on the plane (`polynomialAngular_eq_sum`)
and `Γ = −k` on `k`-homogeneous monogenics. -/
theorem polynomialAngularMomentum_of_mem_hodgeDeRham_two_one {k : ℕ} {P : CliffordPolynomial 2}
    (hP : P ∈ hodgeDeRhamSubmodule 2 1 k) :
    polynomialAngularMomentum 0 1 P = -(k : ℝ) • ((𝔢₀ * 𝔢₁) • P) := by
  have hΓ := polynomialAngular_eq_sum P
  rw [Fin.sum_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
    show Finset.Ioi (1 : Fin 2) = ∅ by decide, Finset.sum_singleton, Finset.sum_empty,
    add_zero] at hΓ
  obtain ⟨hhom, hmon⟩ := (mem_homogeneousMonogenicSubmodule _).1 hP.1
  rw [polynomialAngular_of_homogeneous_monogenic hhom hmon] at hΓ
  have h := congrArg (fun Q => (𝔢₀ * 𝔢₁) • Q) hΓ
  simp only [smul_neg, smul_smul, planeBivector_mul_self, neg_smul, one_smul, neg_neg] at h
  rw [← h, smul_comm]

/-- The rotor of the plane is a square: `s(t) = s(t/2)²`. -/
private theorem plane_spinRotor_eq_mul_self (t : ℝ) :
    spinRotor plane_ne t = spinRotor plane_ne (t / 2) * spinRotor plane_ne (t / 2) := by
  apply Subtype.ext
  change (spinRotor plane_ne t : EuclideanCliffordAlgebra 2) =
    (spinRotor plane_ne (t / 2) : EuclideanCliffordAlgebra 2) * spinRotor plane_ne (t / 2)
  rw [coe_spinRotor, coe_spinRotor]
  have hc : Real.cos (t / 2) = Real.cos (t / 2 / 2) ^ 2 - Real.sin (t / 2 / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (t / 2 / 2)
    have h2 := Real.sin_sq_add_cos_sq (t / 2 / 2)
    rw [show 2 * (t / 2 / 2) = t / 2 by ring] at h1
    linarith
  have hs : Real.sin (t / 2) = 2 * Real.sin (t / 2 / 2) * Real.cos (t / 2 / 2) := by
    rw [← Real.sin_two_mul]
    ring_nf
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [planeBivector_mul_self, hc, hs]
  module

/-- **A rotation-fixed element of `H^1_k(ℝ²)` vanishes**: `L₀₁ P = e₀e₁ P` and `L₀₁ P = −k e₀e₁ P`,
so `e₀e₁ P = 0`. -/
private theorem eq_zero_of_spinConj_plane_fixed {k : ℕ} {P : CliffordPolynomial 2}
    (hP : P ∈ hodgeDeRhamSubmodule 2 1 k)
    (hfix : ∀ t, spinConj (spinRotor plane_ne t) P = P) : P = 0 := by
  have hL := polynomialAngularMomentum_eq_of_spinConj_spinRotor plane_ne hfix
  rw [polynomialRightMul_planeBivector_of_mem hP, sub_neg_eq_add,
    ← two_smul ℝ ((𝔢₀ * 𝔢₁) • P), smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
    polynomialAngularMomentum_of_mem_hodgeDeRham_two_one hP] at hL
  have h : ((k : ℝ) + 1) • ((𝔢₀ * 𝔢₁) • P) = 0 := by
    generalize (𝔢₀ * 𝔢₁) • P = Q at hL ⊢
    rw [add_smul, one_smul]
    nth_rw 2 [← hL]
    module
  have hB := (smul_eq_zero.1 h).resolve_left (by positivity)
  have := congrArg (fun Q => (𝔢₀ * 𝔢₁) • Q) hB
  simpa only [smul_smul, planeBivector_mul_self, neg_smul, one_smul, smul_zero, neg_eq_zero]
    using this

/-- **`dim H^1_k(ℝ²) = 2`** (`finrank_hodgeDeRhamSubmodule`). -/
theorem finrank_hodgeDeRham_two_one (k : ℕ) :
    Module.finrank ℝ (hodgeDeRhamSubmodule 2 1 k) = 2 := by
  have h := finrank_hodgeDeRhamSubmodule le_rfl (by norm_num : 1 ≤ 2) k
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [hodgeDeRhamDim, ite_eq_right (by norm_num)] at h
  norm_num at h
  rw [show (k : ℝ) + 2 - 1 = k + 1 by ring, show (2 * (k : ℝ) + 2) * ((k : ℝ) + 1) /
    (((k : ℝ) + 1) * ((k : ℝ) + 1)) = 2 by rw [div_eq_iff (mul_ne_zero hk hk)]; ring] at h
  exact_mod_cast h

/-- An `O(2)`-invariant subspace of `H^1_k(ℝ²)` is `0` or `H^1_k`. -/
private theorem hodgeDeRham_two_one_eq_bot_or_eq {k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial 2)} (hV : V ≤ hodgeDeRhamSubmodule 2 1 k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin 2) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule 2 1 k := by
  by_cases hV0 : V = ⊥
  · exact Or.inl hV0
  right
  by_contra hne
  obtain ⟨P, hPV, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
  have : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hV
  have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hV hne)
  rw [finrank_hodgeDeRham_two_one] at hlt
  have hspan : V = ℝ ∙ P := by
    refine (Submodule.eq_of_le_of_finrank_le
      ((Submodule.span_singleton_le_iff_mem _ _).2 hPV) ?_).symm
    rw [finrank_span_singleton hP0]
    omega
  have hact : ∀ A, ∃ r : ℝ, formOrthogonalAction A P = r • P := fun A => by
    have h := hinv A P hPV
    rw [hspan, Submodule.mem_span_singleton] at h
    obtain ⟨r, hr⟩ := h
    exact ⟨r, hr.symm⟩
  have hq : polynomialSphereForm 2 P P ≠ 0 := by
    rw [polynomialSphereForm_apply, Ne,
      sphereScalarInner_self_eq_zero_iff (continuous_sphereCoordinates_sphereRestrict _)]
    exact fun h => hP0 (eq_zero_of_sphereRestrict_eq_zero (by norm_num)
      ((mem_homogeneousMonogenicSubmodule _).1 (hV hPV).1).1 h)
  have hsq : ∀ A, formOrthogonalAction A (formOrthogonalAction A P) = P := fun A => by
    obtain ⟨r, hr⟩ := hact A
    have h1 := polynomialSphereForm_formOrthogonalAction A P P
    rw [hr] at h1
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    have hr2 : r * r = 1 := by
      have h2 : (r * r - 1) * polynomialSphereForm 2 P P = 0 := by linear_combination h1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hq)
    rw [hr, map_smul, hr, smul_smul, hr2, one_smul]
  refine hP0 (eq_zero_of_spinConj_plane_fixed (hV hPV) fun t => ?_)
  rw [plane_spinRotor_eq_mul_self, spinConj_eq_formOrthogonalAction, spinOrthogonal_mul,
    mul_inv_rev, formOrthogonalAction_mul]
  exact hsq _

/-! ## Irreducibility for `m ≤ 2` -/

/-- **[DLS11, Theorem 2] for `m = 1`**: an `O(1)`-invariant subspace of `H^s_k(ℝ)` is `0` or
`H^s_k`; every `H^s_k(ℝ)` is `0` or a line. -/
theorem hodgeDeRham_eq_bot_or_eq_of_invariant_one {s k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial 1)} (hV : V ≤ hodgeDeRhamSubmodule 1 s k)
    (_hinv : ∀ A : Matrix.orthogonalGroup (Fin 1) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule 1 s k :=
  hodgeDeRham_eq_bot_or_eq_of_extreme (by omega) hV

/-- **[DLS11, Theorem 2] for `m = 2`**: an `O(2)`-invariant subspace of `H^s_k(ℝ²)` is `0` or
`H^s_k`. For `s ≠ 1`, `H^s_k` is `0` or a line; on the plane `H^1_k` no line is fixed by the
rotations. -/
theorem hodgeDeRham_eq_bot_or_eq_of_invariant_two {s k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial 2)} (hV : V ≤ hodgeDeRhamSubmodule 2 s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin 2) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule 2 s k := by
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s
    · exact hodgeDeRham_eq_bot_or_eq_of_extreme (Or.inl rfl) hV
    · exact hodgeDeRham_two_one_eq_bot_or_eq hV hinv
  · exact hodgeDeRham_eq_bot_or_eq_of_extreme (Or.inr hs) hV

/-- **[DLS11, Theorem 2]: the `O(m)`-modules `H^s_k` are irreducible**, every `m ≥ 1`, `s`, `k`:
a subspace of `H^s_k` invariant under every `A ∈ O(m)` is `0` or `H^s_k`
(`hodgeDeRham_eq_bot_or_eq_of_invariant_one`, `hodgeDeRham_eq_bot_or_eq_of_invariant_two`,
`hodgeDeRham_eq_bot_or_eq_of_invariant`). -/
theorem hodgeDeRham_eq_bot_or_eq_of_invariant' (hm : 1 ≤ m) {s k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeDeRhamSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeDeRhamSubmodule m s k := by
  rcases Nat.lt_or_ge m 3 with h3 | h3
  · interval_cases m
    · exact hodgeDeRham_eq_bot_or_eq_of_invariant_one hV hinv
    · exact hodgeDeRham_eq_bot_or_eq_of_invariant_two hV hinv
  · exact hodgeDeRham_eq_bot_or_eq_of_invariant h3 hV hinv

end CliffordAnalysis
