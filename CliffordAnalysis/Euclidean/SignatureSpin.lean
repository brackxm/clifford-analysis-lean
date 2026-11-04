/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Algebra.CliffordSpinSigned
public import CliffordAnalysis.Euclidean.SignatureLipschitz

/-!
# `Pin(p, q) → O(p, q)` and `Spin(p, q) → SO(p, q)` are onto with kernel `{±1}`

For `ℝ^{p,q}` with its orthonormal basis `e₁, …, e_{p+q}` [DSS92, I.1.10.1–I.1.10.2, pp. 70–73]:

* `exists_quadReflectionProd_sigQuadraticForm_eq`: **Cartan–Dieudonné for `ℝ^{p,q}`** (bound
  `2(p + q)`): every linear map preserving the quadratic form is a product of reflections in
  non-null vectors;
* `exists_pinSigned_sigQuadraticForm_twistedActionHom_eq`: **`Pin(p, q)` maps onto `O(p, q)`**;
* `exists_spinSigned_sigQuadraticForm_twistedActionHom_eq`: **`Spin(p, q)` maps onto `SO(p, q)`**
  (it acts by `SO(p, q)` by `det_twistedActionHom_of_mem_spinSigned`);
* `twistedActionHom_eq_one_iff_of_mem_pinSigned_sigQuadraticForm`: **the kernel on `Pin(p, q)` is
  `{±1}`** (the kernel `ℝ*` on the Lipschitz group, `twistedActionHom_sigQuadraticForm_eq_one_iff`,
  cut down by `N(s) = ±1`);
* `twistedActionHom_eq_iff_of_mem_pinSigned_sigQuadraticForm`: **two elements of `Pin(p, q)` act
  alike iff they agree up to sign**: `Pin(p, q) → O(p, q)` is two-to-one.

Source pin: [DSS92, I.1.10.1–I.1.10.2, pp. 70–73].

## Deviations from the source

* The Cartan–Dieudonné bound here is `2(p + q)`; the sharp bound `p + q` (which the source does
  not state) is in `Euclidean/SignatureCartanDieudonne.lean`.
* `O(p, q)` and `SO(p, q)` are the linear maps preserving the form (of determinant `1`); the
  source's further statement that `Spin(p, q)` is the double cover of `SO₀(p, q)` (the identity
  component) is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

open CliffordAlgebra QuadraticMap

namespace CliffordAnalysis

open ClassicalAnalysis

variable {p q : ℕ}

theorem polar_sigQuadraticForm_sigVecBasis {i j : Fin (p + q)} (h : i ≠ j) :
    polar (sigQuadraticForm p q) (sigVecBasis p q i) (sigVecBasis p q j) = 0 := by
  rw [sigVecBasis_apply, sigVecBasis_apply]
  exact (sigVec_isOrtho h).polar_eq_zero

theorem sigQuadraticForm_sigVecBasis_ne_zero (i : Fin (p + q)) :
    sigQuadraticForm p q (sigVecBasis p q i) ≠ 0 := by
  rw [sigVecBasis_apply]
  exact sigQuadraticForm_sigVec_ne_zero i

/-- **Cartan–Dieudonné for `ℝ^{p,q}`** [DSS92, I.1.10.1, p. 70], with the bound `2(p + q)`: every
linear map preserving the form is a product of reflections in non-null vectors. -/
theorem exists_quadReflectionProd_sigQuadraticForm_eq
    {f : Module.End ℝ ((Fin p → ℝ) × (Fin q → ℝ))}
    (hf : ∀ v, sigQuadraticForm p q (f v) = sigQuadraticForm p q v) :
    ∃ l : List ((Fin p → ℝ) × (Fin q → ℝ)), (∀ v ∈ l, sigQuadraticForm p q v ≠ 0) ∧
      l.length ≤ 2 * (p + q) ∧ f = quadReflectionProd (sigQuadraticForm p q) l :=
  exists_quadReflectionProd_eq (sigVecBasis p q) (fun _ _ => polar_sigQuadraticForm_sigVecBasis)
    sigQuadraticForm_sigVecBasis_ne_zero hf

/-- **`Pin(p, q)` maps onto `O(p, q)`** [DSS92, I.1.10.2, p. 73]. -/
theorem exists_pinSigned_sigQuadraticForm_twistedActionHom_eq
    {f : Module.End ℝ ((Fin p → ℝ) × (Fin q → ℝ))}
    (hf : ∀ v, sigQuadraticForm p q (f v) = sigQuadraticForm p q v) :
    ∃ x : lipschitzGroup (sigQuadraticForm p q),
      (x : (SigCliffordAlgebra p q)ˣ) ∈ pinSigned (sigQuadraticForm p q) ∧
        twistedActionHom x = f :=
  exists_pinSigned_twistedActionHom_eq (sigVecBasis p q)
    (fun _ _ => polar_sigQuadraticForm_sigVecBasis) sigQuadraticForm_sigVecBasis_ne_zero hf

/-- **`Spin(p, q)` maps onto `SO(p, q)`** [DSS92, I.1.10.2, p. 73]. -/
theorem exists_spinSigned_sigQuadraticForm_twistedActionHom_eq
    {f : Module.End ℝ ((Fin p → ℝ) × (Fin q → ℝ))}
    (hf : ∀ v, sigQuadraticForm p q (f v) = sigQuadraticForm p q v)
    (hdet : LinearMap.det f = 1) :
    ∃ x : lipschitzGroup (sigQuadraticForm p q),
      (x : (SigCliffordAlgebra p q)ˣ) ∈ spinSigned (sigQuadraticForm p q) ∧
        twistedActionHom x = f :=
  exists_spinSigned_twistedActionHom_eq (sigVecBasis p q)
    (fun _ _ => polar_sigQuadraticForm_sigVecBasis) sigQuadraticForm_sigVecBasis_ne_zero hf hdet

/-- **The kernel of `Pin(p, q) → O(p, q)` is `{±1}`** [DSS92, I.1.10.2, p. 73]. -/
theorem twistedActionHom_eq_one_iff_of_mem_pinSigned_sigQuadraticForm
    {x : lipschitzGroup (sigQuadraticForm p q)}
    (hx : (x : (SigCliffordAlgebra p q)ˣ) ∈ pinSigned (sigQuadraticForm p q)) :
    twistedActionHom x = 1 ↔
      (((x : (SigCliffordAlgebra p q)ˣ)) : SigCliffordAlgebra p q) = 1 ∨
        (((x : (SigCliffordAlgebra p q)ˣ)) : SigCliffordAlgebra p q) = -1 := by
  rw [twistedActionHom_sigQuadraticForm_eq_one_iff]
  constructor
  · rintro ⟨r, hr⟩
    have hN := hx.2
    rw [hr, star_algebraMap, ← map_mul, ← map_one (algebraMap ℝ (SigCliffordAlgebra p q)),
      ← map_neg] at hN
    have hrr : r * r = 1 := by
      rcases hN with h | h
      · exact cliffordAlgebraMap_injective _ h
      · have h' := cliffordAlgebraMap_injective _ h
        nlinarith [mul_self_nonneg r]
    rcases mul_self_eq_one_iff.1 hrr with rfl | rfl
    · left; rw [hr, map_one]
    · right; rw [hr, map_neg, map_one]
  · rintro (h | h)
    · exact ⟨1, by rw [h, map_one]⟩
    · exact ⟨-1, by rw [h, map_neg, map_one]⟩

/-- **`Pin(p, q) → O(p, q)` is two-to-one**: two elements of `Pin(p, q)` have the same twisted
action iff they agree up to sign [DSS92, I.1.10.2, p. 73]. -/
theorem twistedActionHom_eq_iff_of_mem_pinSigned_sigQuadraticForm
    {x y : lipschitzGroup (sigQuadraticForm p q)}
    (hx : (x : (SigCliffordAlgebra p q)ˣ) ∈ pinSigned (sigQuadraticForm p q))
    (hy : (y : (SigCliffordAlgebra p q)ˣ) ∈ pinSigned (sigQuadraticForm p q)) :
    twistedActionHom x = twistedActionHom y ↔
      (((y : (SigCliffordAlgebra p q)ˣ)) : SigCliffordAlgebra p q) =
          (((x : (SigCliffordAlgebra p q)ˣ)) : SigCliffordAlgebra p q) ∨
        (((y : (SigCliffordAlgebra p q)ˣ)) : SigCliffordAlgebra p q) =
          -(((x : (SigCliffordAlgebra p q)ˣ)) : SigCliffordAlgebra p q) := by
  have hz : ((x⁻¹ * y : lipschitzGroup (sigQuadraticForm p q)) : (SigCliffordAlgebra p q)ˣ) ∈
      pinSigned (sigQuadraticForm p q) := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    exact mul_mem (inv_mem hx) hy
  have key : twistedActionHom x = twistedActionHom y ↔ twistedActionHom (x⁻¹ * y) = 1 := by
    have hU : ∀ z : lipschitzGroup (sigQuadraticForm p q), twistedActionHom z =
        ((twistedActionUnits z : (Module.End ℝ _)ˣ) : Module.End ℝ _) := fun _ => rfl
    rw [hU, hU, hU, ← Units.val_one, Units.val_inj, Units.val_inj, map_mul, map_inv,
      inv_mul_eq_one]
  rw [key, twistedActionHom_eq_one_iff_of_mem_pinSigned_sigQuadraticForm hz]
  set X : SigCliffordAlgebra p q := ((x : (SigCliffordAlgebra p q)ˣ) : SigCliffordAlgebra p q)
  have hXX : X * ((x⁻¹ : (SigCliffordAlgebra p q)ˣ) : SigCliffordAlgebra p q) = 1 := by
    simp [X]
  rw [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
  constructor
  · rintro (h | h)
    · left
      have := congrArg (X * ·) h
      simpa only [← mul_assoc, hXX, one_mul, mul_one] using this
    · right
      have := congrArg (X * ·) h
      simpa only [← mul_assoc, hXX, one_mul, mul_neg, mul_one] using this
  · rintro (h | h)
    · left
      rw [h]
      simp [X]
    · right
      rw [h, mul_neg]
      simp [X]

end CliffordAnalysis
