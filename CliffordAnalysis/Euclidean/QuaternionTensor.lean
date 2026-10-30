/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.ComplexClifford
public import CliffordAnalysis.Euclidean.Quaternion
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Tensor products of `ℂ` and `ℍ`: `ℍ ⊗ ℍ ≅ ℝ(4)`, `ℂ ⊗ ℍ ≅ ℂ(2)`, `ℂ ⊗ ℂ ≅ ℂ ⊕ ℂ`

[DSS92, I.2.3, (2.2), p. 79]: the tensor products over `ℝ`
`ℂ ⊗ ℂ ≅ ²ℂ = ℂ ⊕ ℂ`, `ℍ ⊗ ℂ ≅ ℂ(2)`, `ℍ ⊗ ℍ ≅ ℝ(4)`, which, with (2.1),
`ℝ(n) ⊗ ℝ(m) ≅ ℝ(nm)`, `ℝ(n) ⊗ K ≅ K(n)` (mathlib's `kroneckerAlgEquiv`, and
`matrixTensorEquiv` from mathlib's `matrixEquivTensor`), reduce the tensor products of the
classification of `R_{p,q}` [DSS92, I.2.4, pp. 80–83] to matrix algebras.

`ℍ ⊗ ℍ` acts on `ℍ ≅ ℝ⁴` by `(q ⊗ r) x = q x r̄` (`quaternionTensorHom`,
`quaternionTensorHom_tmul`). The map is onto: with `u₀, …, u₃ = 1, i, j, k`,
`∑ᵦ uᵦ y ūᵦ = 4 Re y` (`sum_quaternionUnit_mul_mul_star`) and `x = ∑ⱼ Re(ūⱼ x) uⱼ`
(`eq_sum_re_star_mul_smul`), so every real-linear `f` is the image of
`¼ ∑ⱼ ∑ᵦ f(uⱼ) uᵦ ūⱼ ⊗ uᵦ` (`quaternionTensorHom_preimage`); both sides of real dimension `16`,
it is bijective (`quaternionTensorEquiv`), and the basis `1, i, j, k` gives `ℍ ⊗ ℍ ≅ ℝ(4)`
(`quaternionTensorMatrixEquiv`). The source states (2.2) as "well known", without proof.

`ℂ ⊗ ℍ ≅ ℂ ⊗ Cl_{0,2} = ℂ₂ ≅ ℂ(2)` through `Cl_{0,2} ≅ ℍ` (`cliffordQuaternionEquiv`) and
`ℂ_{2m} ≅ ℂ(2^m)` [DSS92, I.3.5, p. 88] for `m = 1` (`complexQuaternionEquiv`), an isomorphism
of complex algebras; the factors are in the order `ℂ ⊗ ℍ`, the source's `ℍ ⊗ ℂ` swapped, so that
the complex structure comes from the left factor. `ℂ ⊗ ℂ → ℂ × ℂ`, `z ⊗ w ↦ (z w, z w̄)`
(`complexTensorHom`, `complexTensorHom_tmul`), is onto, `(a, b)` being the image of
`½(a + b) ⊗ 1 − ½ i(a − b) ⊗ i`, hence bijective, both sides of complex dimension `2`
(`complexTensorEquiv`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace CliffordAnalysis

section QuaternionTensor

/-- Right multiplication by the conjugate, `r ↦ (x ↦ x r̄)`, an algebra map
`ℍ → End_ℝ(ℍ)`: `x (r s)‾ = (x s̄) r̄`. -/
def quaternionRightConj : Quaternion ℝ →ₐ[ℝ] Module.End ℝ (Quaternion ℝ) where
  toFun r := LinearMap.mulRight ℝ (star r)
  map_one' := by ext x <;> simp
  map_mul' r s := by
    refine LinearMap.ext fun x => ?_
    simp [Module.End.mul_apply, star_mul, mul_assoc]
  map_zero' := by ext x <;> simp
  map_add' r s := by
    refine LinearMap.ext fun x => ?_
    simp [mul_add]
  commutes' c := by
    refine LinearMap.ext fun x => ?_
    simp [Module.algebraMap_end_apply, Quaternion.mul_coe_eq_smul]

@[simp]
theorem quaternionRightConj_apply (r x : Quaternion ℝ) :
    quaternionRightConj r x = x * star r := rfl

/-- `ℍ ⊗ ℍ → End_ℝ(ℍ)`, `q ⊗ r ↦ (x ↦ q x r̄)`. -/
def quaternionTensorHom : Quaternion ℝ ⊗[ℝ] Quaternion ℝ →ₐ[ℝ] Module.End ℝ (Quaternion ℝ) :=
  Algebra.TensorProduct.lift (Algebra.lmul ℝ (Quaternion ℝ)) quaternionRightConj
    fun q r => by
      unfold Commute SemiconjBy
      refine LinearMap.ext fun x => ?_
      simp [Module.End.mul_apply, mul_assoc]

theorem quaternionTensorHom_tmul (q r x : Quaternion ℝ) :
    quaternionTensorHom (q ⊗ₜ r) x = q * x * star r := by
  rw [quaternionTensorHom, Algebra.TensorProduct.lift_tmul, Module.End.mul_apply,
    quaternionRightConj_apply]
  simp [mul_assoc]

/-- The units `1, i, j, k`. -/
def quaternionUnit : Fin 4 → Quaternion ℝ :=
  ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- **`∑ᵦ uᵦ y ūᵦ = 4 Re y`**, `uᵦ = 1, i, j, k`. -/
theorem sum_quaternionUnit_mul_mul_star (y : Quaternion ℝ) :
    ∑ b, quaternionUnit b * y * star (quaternionUnit b) = ((4 * y.re : ℝ) : Quaternion ℝ) := by
  ext <;> simp [Fin.sum_univ_four, quaternionUnit]
  ring

/-- **`x = ∑ⱼ Re(ūⱼ x) uⱼ`**, `uⱼ = 1, i, j, k`. -/
theorem eq_sum_re_star_mul_smul (x : Quaternion ℝ) :
    x = ∑ j, (star (quaternionUnit j) * x).re • quaternionUnit j := by
  ext <;> simp [Fin.sum_univ_four, quaternionUnit]

/-- **Every real-linear map of `ℍ` is an `x ↦ ∑ qᵢ x r̄ᵢ`**: `f` is the image of
`¼ ∑ⱼ ∑ᵦ f(uⱼ) uᵦ ūⱼ ⊗ uᵦ`. -/
theorem quaternionTensorHom_preimage (f : Module.End ℝ (Quaternion ℝ)) :
    quaternionTensorHom (∑ j, ∑ b, (1 / 4 : ℝ) •
      ((f (quaternionUnit j) * quaternionUnit b * star (quaternionUnit j)) ⊗ₜ[ℝ]
        quaternionUnit b)) = f := by
  refine LinearMap.ext fun x => ?_
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    quaternionTensorHom_tmul]
  conv_rhs => rw [eq_sum_re_star_mul_smul x, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : ∀ b, f (quaternionUnit j) * quaternionUnit b * star (quaternionUnit j) * x *
      star (quaternionUnit b) = f (quaternionUnit j) *
        (quaternionUnit b * (star (quaternionUnit j) * x) * star (quaternionUnit b)) :=
    fun b => by simp only [mul_assoc]
  simp only [h, ← Finset.smul_sum, ← Finset.mul_sum, sum_quaternionUnit_mul_mul_star, map_smul,
    Quaternion.mul_coe_eq_smul, smul_smul]
  congr 1
  ring

theorem quaternionTensorHom_surjective : Function.Surjective quaternionTensorHom :=
  fun f => ⟨_, quaternionTensorHom_preimage f⟩

theorem quaternionTensorHom_bijective : Function.Bijective quaternionTensorHom := by
  have hd : Module.finrank ℝ (Quaternion ℝ ⊗[ℝ] Quaternion ℝ) =
      Module.finrank ℝ (Module.End ℝ (Quaternion ℝ)) := by
    rw [Module.finrank_tensorProduct, Module.finrank_linearMap, Quaternion.finrank_eq_four]
  have : Module.Finite ℝ (Quaternion ℝ ⊗[ℝ] Quaternion ℝ) := Module.Finite.of_basis
    ((QuaternionAlgebra.basisOneIJK _ _ _).tensorProduct (QuaternionAlgebra.basisOneIJK _ _ _))
  refine ⟨?_, quaternionTensorHom_surjective⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := quaternionTensorHom.toLinearMap)).mpr quaternionTensorHom_surjective

/-- **`ℍ ⊗ ℍ ≅ End_ℝ(ℍ)`** [DSS92, I.2.3, (2.2), p. 79], `q ⊗ r ↦ (x ↦ q x r̄)`. -/
def quaternionTensorEquiv : Quaternion ℝ ⊗[ℝ] Quaternion ℝ ≃ₐ[ℝ] Module.End ℝ (Quaternion ℝ) :=
  AlgEquiv.ofBijective quaternionTensorHom quaternionTensorHom_bijective

theorem quaternionTensorEquiv_tmul (q r x : Quaternion ℝ) :
    quaternionTensorEquiv (q ⊗ₜ r) x = q * x * star r :=
  quaternionTensorHom_tmul q r x

/-- **`ℍ ⊗ ℍ ≅ ℝ(4)`** [DSS92, I.2.3, (2.2), p. 79], the matrices of `x ↦ q x r̄` in the basis
`1, i, j, k`. -/
def quaternionTensorMatrixEquiv :
    Quaternion ℝ ⊗[ℝ] Quaternion ℝ ≃ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
  quaternionTensorEquiv.trans (LinearMap.toMatrixAlgEquiv (QuaternionAlgebra.basisOneIJK _ _ _))

end QuaternionTensor

section ComplexTensor

/-- **`ℂ ⊗ ℍ ≅ ℂ(2)`** [DSS92, I.2.3, (2.2), p. 79], as complex algebras, through
`ℍ ≅ Cl_{0,2}` and `ℂ₂ ≅ ℂ(2)` [DSS92, I.3.5, p. 88]. -/
def complexQuaternionEquiv : ℂ ⊗[ℝ] Quaternion ℝ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (Algebra.TensorProduct.congr AlgEquiv.refl cliffordQuaternionEquiv.symm).trans
    ((complexCliffordEquiv 1).trans (Matrix.reindexAlgEquiv ℂ ℂ (finCongr (by norm_num))))

/-- `ℂ ⊗ ℂ → ℂ × ℂ`, `z ⊗ w ↦ (z w, z w̄)`. -/
def complexTensorHom : ℂ ⊗[ℝ] ℂ →ₐ[ℂ] ℂ × ℂ :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ (ℂ × ℂ))
    ((AlgHom.id ℝ ℂ).prod Complex.conjAe.toAlgHom) fun _ _ => Commute.all _ _

theorem complexTensorHom_tmul (z w : ℂ) :
    complexTensorHom (z ⊗ₜ w) = (z * w, z * (starRingEnd ℂ) w) := by
  simp [complexTensorHom, Algebra.ofId_apply]

theorem complexTensorHom_surjective : Function.Surjective complexTensorHom := by
  rintro ⟨a, b⟩
  refine ⟨((a + b) / 2) ⊗ₜ (1 : ℂ) + (-(Complex.I * (a - b)) / 2) ⊗ₜ Complex.I, ?_⟩
  rw [map_add, complexTensorHom_tmul, complexTensorHom_tmul]
  simp only [map_one, mul_one, Complex.conj_I, Prod.mk_add_mk, Prod.mk.injEq]
  constructor
  · linear_combination (-(a - b) / 2) * Complex.I_sq
  · linear_combination ((a - b) / 2) * Complex.I_sq

theorem complexTensorHom_bijective : Function.Bijective complexTensorHom := by
  have hd : Module.finrank ℂ (ℂ ⊗[ℝ] ℂ) = Module.finrank ℂ (ℂ × ℂ) := by
    rw [Module.finrank_baseChange, Complex.finrank_real_complex, Module.finrank_prod,
      Module.finrank_self]
  have : Module.Finite ℂ (ℂ ⊗[ℝ] ℂ) := Module.Finite.of_basis (Complex.basisOneI.baseChange ℂ)
  refine ⟨?_, complexTensorHom_surjective⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := complexTensorHom.toLinearMap)).mpr complexTensorHom_surjective

/-- **`ℂ ⊗ ℂ ≅ ²ℂ = ℂ ⊕ ℂ`** [DSS92, I.2.3, (2.2), p. 79], `z ⊗ w ↦ (z w, z w̄)`, as complex
algebras. -/
def complexTensorEquiv : ℂ ⊗[ℝ] ℂ ≃ₐ[ℂ] ℂ × ℂ :=
  AlgEquiv.ofBijective complexTensorHom complexTensorHom_bijective

theorem complexTensorEquiv_tmul (z w : ℂ) :
    complexTensorEquiv (z ⊗ₜ w) = (z * w, z * (starRingEnd ℂ) w) :=
  complexTensorHom_tmul z w

end ComplexTensor

/-- **`ℝ(n) ⊗ K ≅ K(n)`** [DSS92, I.2.3, (2.1), p. 79], for `K = ℂ, ℍ` and any real algebra `K`:
mathlib's `matrixEquivTensor` with the factors swapped. -/
def matrixTensorEquiv (n K : Type*) [Fintype n] [DecidableEq n] [Ring K] [Algebra ℝ K] :
    Matrix n n ℝ ⊗[ℝ] K ≃ₐ[ℝ] Matrix n n K :=
  (Algebra.TensorProduct.comm ℝ _ _).trans (matrixEquivTensor n ℝ K).symm

theorem matrixTensorEquiv_tmul {n K : Type*} [Fintype n] [DecidableEq n] [Ring K] [Algebra ℝ K]
    (M : Matrix n n ℝ) (k : K) : matrixTensorEquiv n K (M ⊗ₜ k) = M.map fun x => x • k := by
  ext i j
  simp [matrixTensorEquiv, Algebra.smul_def, Algebra.commutes]

end CliffordAnalysis
