/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Equiv

/-!
# The Weyl relations of partial derivatives and coordinates

In a ring `R`, elements `Dᵢ`, `Xᵢ` (`i < n`) with the relations of the partial derivatives and the
multiplications by the coordinates of `ℝⁿ`,

`[Dᵢ, Dⱼ] = [Xᵢ, Xⱼ] = 0`, `[Dᵢ, Xⱼ] = δᵢⱼ`

(`WeylSystem`), and the operators built from them alone: the Euler operator `E = ∑ Xᵢ Dᵢ`, the
Laplacian `Δ = ∑ Dᵢ²` and `|x|² = ∑ Xᵢ²`, with `[E, Xₖ] = Xₖ` (`euler_mul_X`) and
`[Dₖ, E] = Dₖ` (`D_mul_euler`).

This is the common base of the calculus of differential forms (`ClassicalAnalysis.FormCalculus`,
which adds the exterior multiplications and the contractions) and of the Dirac–Weyl algebra
(`ClassicalAnalysis.DiracWeylSystem`, which adds the Clifford generators); both extend it, and
`ClassicalAnalysis.CoordinateWeyl` is it on the endomorphisms of a space of coefficients.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-- **The Weyl relations of `∂ᵢ` and `xᵢ`** in a ring: commuting `Dᵢ`, commuting `Xᵢ` and
`[Dᵢ, Xⱼ] = δᵢⱼ`. -/
structure WeylSystem (R : Type*) [Ring R] (n : ℕ) where
  /-- The partial derivatives `∂ᵢ`. -/
  D : Fin n → R
  /-- The multiplications by the coordinates `xᵢ`. -/
  X : Fin n → R
  D_comm : ∀ i j, D i * D j = D j * D i
  X_comm : ∀ i j, X i * X j = X j * X i
  D_X : ∀ i j, D i * X j = X j * D i + if i = j then 1 else 0

namespace WeylSystem

variable {R : Type*} [Ring R] {n : ℕ} (S : WeylSystem R n)

/-- The Euler operator `E = ∑ xᵢ ∂ᵢ`. -/
def euler : R := ∑ i, S.X i * S.D i

/-- The Laplacian `Δ = ∑ ∂ᵢ²`. -/
def laplacian : R := ∑ i, S.D i * S.D i

/-- `|x|² = ∑ xᵢ²`. -/
def normSq : R := ∑ i, S.X i * S.X i

theorem D_X_of_ne {i j : Fin n} (h : i ≠ j) : S.D i * S.X j = S.X j * S.D i := by
  simp [S.D_X, h]

theorem D_X_self (i : Fin n) : S.D i * S.X i = S.X i * S.D i + 1 := by
  simp [S.D_X]

/-- `E xₖ = xₖ E + xₖ`. -/
theorem euler_mul_X (k : Fin n) : S.euler * S.X k = S.X k * S.euler + S.X k := by
  have h : ∀ i, S.X i * S.D i * S.X k = S.X k * (S.X i * S.D i) + if i = k then S.X k else 0 := by
    intro i
    rw [mul_assoc, S.D_X, mul_add, ← mul_assoc, S.X_comm, mul_assoc]
    split_ifs with h <;> simp [h]
  simp only [euler, sum_mul, mul_sum]
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib]
  simp

/-- `∂ₖ E = E ∂ₖ + ∂ₖ`. -/
theorem D_mul_euler (k : Fin n) : S.D k * S.euler = S.euler * S.D k + S.D k := by
  have h : ∀ i, S.D k * (S.X i * S.D i) = S.X i * S.D i * S.D k + if k = i then S.D k else 0 := by
    intro i
    rw [← mul_assoc, S.D_X, add_mul, mul_assoc, S.D_comm]
    split_ifs with h <;> simp [h, mul_assoc]
  simp only [euler, sum_mul, mul_sum]
  rw [sum_congr rfl fun i _ => h i, sum_add_distrib]
  simp

/-- The image of the relations under a ring isomorphism. -/
def map {R' : Type*} [Ring R'] (f : R ≃+* R') : WeylSystem R' n where
  D i := f (S.D i)
  X i := f (S.X i)
  D_comm i j := by rw [← map_mul, S.D_comm, map_mul]
  X_comm i j := by rw [← map_mul, S.X_comm, map_mul]
  D_X i j := by rw [← map_mul, S.D_X, map_add, map_mul]; split_ifs <;> simp

section map

variable {R' : Type*} [Ring R'] (f : R ≃+* R')

theorem map_euler : (S.map f).euler = f S.euler := by simp [euler, map, map_sum]
theorem map_laplacian : (S.map f).laplacian = f S.laplacian := by simp [laplacian, map, map_sum]
theorem map_normSq : (S.map f).normSq = f S.normSq := by simp [normSq, map, map_sum]

end map

end WeylSystem

end ClassicalAnalysis
