/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The Skolem–Noether theorem for complex matrix algebras

An injective algebra map `φ : ℂ(n) → ℂ(n')` between matrix algebras of the same size is
conjugation by a bijective `P`, `φ(B) P = P B` (`exists_bijective_mul_eq`); for `n = n'`, every
injective algebra endomorphism of `ℂ(N)` is inner (`exists_isUnit_mul_eq`). mathlib has no
Skolem–Noether theorem; the matrix case is proved directly. `P` has `j`-th column `φ(E_{j j₀}) v`
for a nonzero `v = φ(E_{j₀ j₀}) u`; it intertwines because `B E_{j j₀} = ∑ₖ B_{kj} E_{k j₀}`, and it
is injective because its kernel is invariant under every matrix, the column `j₀` being `v ≠ 0`.

It is Clifford-free, used for the spinor representations (`Euclidean/OddSpinorEquivalence.lean`,
`Euclidean/FockHermitian.lean`).
-/

@[expose] public section

noncomputable section

open Matrix

namespace CliffordAnalysis

/-- **The Skolem–Noether theorem for matrix algebras**: an injective algebra map
`φ : ℂ(n) → ℂ(n')`, `#n = #n'`, is conjugation by a bijective `P`, `φ(B) P = P B`; the `j`-th
column of `P` is `φ(E_{j j₀}) v` for a nonzero `v = φ(E_{j₀ j₀}) u`. -/
theorem exists_bijective_mul_eq {n n' : Type*} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] (hcard : Fintype.card n = Fintype.card n')
    (φ : Matrix n n ℂ →ₐ[ℂ] Matrix n' n' ℂ) (hφ : Function.Injective φ) :
    ∃ P : Matrix n' n ℂ, Function.Bijective P.mulVec ∧ ∀ B, φ B * P = P * B := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨j₀⟩⟩
  · have : IsEmpty n' := Fintype.card_eq_zero_iff.mp (hcard ▸ Fintype.card_eq_zero)
    exact ⟨0, ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩,
      fun B => Subsingleton.elim _ _⟩
  set E : n → Matrix n n ℂ := fun j => single j j₀ 1
  have hF : φ (E j₀) ≠ 0 := fun h => by
    have := hφ (h.trans (map_zero φ).symm)
    have h00 := congrFun (congrFun this j₀) j₀
    simp [E, single] at h00
  obtain ⟨u, hu⟩ : ∃ u, φ (E j₀) *ᵥ u ≠ 0 := by
    by_contra! h
    exact hF (Matrix.toLin'.injective (LinearMap.ext fun u => by simpa using h u))
  set v := φ (E j₀) *ᵥ u
  set P : Matrix n' n ℂ := Matrix.of fun i j => (φ (E j) *ᵥ v) i
  have hBE : ∀ (B : Matrix n n ℂ) j, B * E j = ∑ k, B k j • E k := by
    intro B j
    ext a b
    simp only [E, Matrix.mul_apply, single, of_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
    by_cases hb : j₀ = b
    · simp [hb]
    · simp [hb]
  have hint : ∀ B, φ B * P = P * B := by
    intro B
    ext i j
    have h1 : (φ B * P) i j = (φ (B * E j) *ᵥ v) i := by
      rw [map_mul, ← mulVec_mulVec]
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, P, of_apply]
    rw [h1, hBE, map_sum, Matrix.sum_mulVec, Finset.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have hinj : Function.Injective P.mulVec := by
    intro x y hxy
    by_contra hne
    have hw : x - y ≠ 0 := sub_ne_zero.mpr hne
    have hP0 : P *ᵥ (x - y) = 0 := by rw [mulVec_sub, hxy, sub_self]
    obtain ⟨a, ha⟩ : ∃ a, (x - y) a ≠ 0 := by
      by_contra! h
      exact hw (funext h)
    set B : Matrix n n ℂ := ((x - y) a)⁻¹ • single j₀ a 1
    have hBw : B *ᵥ (x - y) = Pi.single j₀ 1 := by
      rw [smul_mulVec, single_mulVec, one_mul]
      funext i
      by_cases hi : i = j₀
      · subst hi
        simpa using inv_mul_cancel₀ ha
      · simp [hi]
    have hEE : E j₀ * E j₀ = E j₀ := by simp [E, single_mul_single_same]
    have hcol : P *ᵥ Pi.single j₀ 1 = v := by
      rw [mulVec_single_one]
      change φ (E j₀) *ᵥ (φ (E j₀) *ᵥ u) = v
      rw [mulVec_mulVec, ← map_mul, hEE]
    apply hu
    rw [← hcol, ← hBw, mulVec_mulVec, ← hint, ← mulVec_mulVec, hP0, mulVec_zero]
  refine ⟨P, ⟨hinj, ?_⟩, hint⟩
  have hd : Module.finrank ℂ (n → ℂ) = Module.finrank ℂ (n' → ℂ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, hcard]
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := Matrix.toLin' P)).mp fun x y h => hinj (by rwa [Matrix.toLin'_apply,
      Matrix.toLin'_apply] at h)
  intro y
  obtain ⟨x, hx⟩ := this y
  exact ⟨x, by rwa [Matrix.toLin'_apply] at hx⟩

/-- **Every injective algebra endomorphism of `ℂ(N)` is inner**: `φ(B) P = P B` for an invertible
`P`. -/
theorem exists_isUnit_mul_eq {N : ℕ}
    (φ : Matrix (Fin N) (Fin N) ℂ →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ) (hφ : Function.Injective φ) :
    ∃ P : Matrix (Fin N) (Fin N) ℂ, IsUnit P ∧ ∀ B, φ B * P = P * B := by
  obtain ⟨P, hP, h⟩ := exists_bijective_mul_eq rfl φ hφ
  exact ⟨P, mulVec_injective_iff_isUnit.mp hP.1, h⟩

end CliffordAnalysis
