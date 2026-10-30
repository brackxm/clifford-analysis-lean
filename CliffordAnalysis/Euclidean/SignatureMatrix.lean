/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureClifford
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Matrix models of the low-dimensional `ℝ_{p,q}`

[DSS92, I.2.2, pp. 78–79] realizes the Clifford algebras with `p + q ≤ 2` by Pauli matrices, and
[I.1.6.2, pp. 59–60] the space-time algebra `ℝ_{3,1}` by the real `4 × 4` Majorana matrices.  Here:

* `finrank_sigCliffordAlgebra` — `dim ℝ_{p,q} = 2^{p+q}`, through the exterior algebra;
  `sigEquivOfSurjective` — an algebra map from `ℝ_{p,q}` onto an algebra of that dimension is an
  isomorphism.
* `sigOneZeroEquiv` — **`ℝ_{1,0} ≅ ℝ ⊕ ℝ`**, `e₁ ↦ (1, −1)` [I.2.2.1, p. 78].
* `sigTwoZeroMatrixEquiv` — **`ℝ_{2,0} ≅ ℝ(2)`**, `e₁ ↦ σ₁`, `e₂ ↦ σ₃` [I.2.2.2 (1), p. 78].
* `sigOneOneMatrixEquiv` — **`ℝ_{1,1} ≅ ℝ(2)`**, `e₁ ↦ σ₁`, `e₂ ↦ iσ₂` [I.2.2.2 (2), pp. 78–79].
* `matrixTwoTensorEquiv`, `sigThreeOneMatrixEquiv` — **`ℝ_{3,1} ≅ ℝ(4)`**, through
  `ℝ_{3,1} ≅ ℝ_{2,0} ⊗ ℝ_{1,1}` (Corollary 2.1.3 (i), `sigTwoZeroTensorEquiv`) and
  `ℝ(2) ⊗ ℝ(2) ≅ ℝ(4)`.
* `sigOneOneMatrixTensorEquiv` — **`ℝ_{p+1,q+1} ≅ ℝ_{p,q}(2)`**; with the periodicity theorem the
  matrix type of `ℝ_{p,q}` depends only on `p − q (mod 8)` [I.2.4, p. 80].

## Deviations from the source

The source verifies the matrix models by the relations of the generators and a dimension count of
the algebra they generate; here the algebra maps are lifted from the generators and are bijective
because they are onto an algebra of dimension `2^{p+q} = dim ℝ_{p,q}`.  The source's explicit
Majorana matrices `γ₁, …, γ₄` are not used: the isomorphism `ℝ_{3,1} ≅ ℝ(4)` is the one obtained
from the reduction theorem, its generators being Kronecker products of Pauli matrices.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct

namespace CliffordAnalysis

/-- **`dim ℝ_{p,q} = 2^{p+q}`**, through the exterior algebra (`equivExterior`). -/
theorem finrank_sigCliffordAlgebra (p q : ℕ) :
    Module.finrank ℝ (SigCliffordAlgebra p q) = 2 ^ (p + q) := by
  let b : Module.Basis (Fin (p + q)) ℝ ((Fin p → ℝ) × (Fin q → ℝ)) :=
    (Pi.basisFun ℝ (Fin (p + q))).map (finAppendLinearEquiv p q).symm
  rw [Module.finrank_eq_card_basis (b.ExteriorAlgebra.map
    (CliffordAlgebra.equivExterior (sigQuadraticForm p q)).symm), Fintype.card_finset,
    Fintype.card_fin]

/-- An algebra map out of `ℝ_{p,q}` onto an algebra of dimension `2^{p+q}` is an isomorphism. -/
def sigEquivOfSurjective {p q : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]
    [FiniteDimensional ℝ A] (f : SigCliffordAlgebra p q →ₐ[ℝ] A) (hf : Function.Surjective f)
    (hA : Module.finrank ℝ A = 2 ^ (p + q)) : SigCliffordAlgebra p q ≃ₐ[ℝ] A :=
  have : FiniteDimensional ℝ (SigCliffordAlgebra p q) :=
    Module.finite_of_finrank_pos (by rw [finrank_sigCliffordAlgebra]; positivity)
  AlgEquiv.ofBijective f
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_sigCliffordAlgebra, hA]) (f := f.toLinearMap)).2 hf, hf⟩

/-! ### `ℝ_{1,0} ≅ ℝ ⊕ ℝ` -/

/-- The generator of `ℝ_{1,0}` as `(1, −1) ∈ ℝ × ℝ`. -/
def sigOneZeroVector : (Fin 1 → ℝ) × (Fin 0 → ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun v := (v.1 0, -v.1 0)
  map_add' v w := by simp [add_comm]
  map_smul' r v := by simp

/-- `ℝ_{1,0} → ℝ × ℝ`, `e₁ ↦ (1, −1)`. -/
def sigOneZeroHom : SigCliffordAlgebra 1 0 →ₐ[ℝ] ℝ × ℝ :=
  CliffordAlgebra.lift _ ⟨sigOneZeroVector, fun v => by
    ext <;> simp [sigOneZeroVector, sigQuadraticForm_apply]⟩

theorem sigOneZeroHom_ι (v : (Fin 1 → ℝ) × (Fin 0 → ℝ)) :
    sigOneZeroHom (ι _ v) = (v.1 0, -v.1 0) :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- **`ℝ_{1,0} ≅ ℝ ⊕ ℝ`** [DSS92, I.2.2.1, p. 78]. -/
def sigOneZeroEquiv : SigCliffordAlgebra 1 0 ≃ₐ[ℝ] ℝ × ℝ :=
  sigEquivOfSurjective sigOneZeroHom (fun x => by
    refine ⟨algebraMap ℝ _ ((x.1 + x.2) / 2) +
      ι _ ((fun _ => (x.1 - x.2) / 2, 0) : (Fin 1 → ℝ) × (Fin 0 → ℝ)), ?_⟩
    rw [map_add, AlgHom.commutes, sigOneZeroHom_ι]
    ext <;> simp <;> ring)
    (by rw [Module.finrank_prod, Module.finrank_self]; norm_num)

/-! ### `ℝ_{2,0} ≅ ℝ(2)` and `ℝ_{1,1} ≅ ℝ(2)` -/

/-- `v₁ σ₁ + v₂ σ₃` for `ℝ_{2,0}`. -/
def sigTwoZeroVector : (Fin 2 → ℝ) × (Fin 0 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun v := !![v.1 1, v.1 0; v.1 0, -v.1 1]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_smul' r v := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `ℝ_{2,0} → ℝ(2)`, `e₁ ↦ σ₁`, `e₂ ↦ σ₃` (the Pauli matrices). -/
def sigTwoZeroHom : SigCliffordAlgebra 2 0 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  CliffordAlgebra.lift _ ⟨sigTwoZeroVector, fun v => by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigTwoZeroVector, sigQuadraticForm_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring⟩

theorem sigTwoZeroHom_ι (v : (Fin 2 → ℝ) × (Fin 0 → ℝ)) :
    sigTwoZeroHom (ι _ v) = !![v.1 1, v.1 0; v.1 0, -v.1 1] :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- **`ℝ_{2,0} ≅ ℝ(2)`** [DSS92, I.2.2.2 (1), p. 78]. -/
def sigTwoZeroMatrixEquiv : SigCliffordAlgebra 2 0 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  sigEquivOfSurjective sigTwoZeroHom (fun M => by
    let e : Fin 2 → (Fin 2 → ℝ) × (Fin 0 → ℝ) := fun i => (Pi.single i 1, 0)
    refine ⟨algebraMap ℝ _ ((M 0 0 + M 1 1) / 2) + ((M 0 1 + M 1 0) / 2) • ι _ (e 0) +
      ((M 0 0 - M 1 1) / 2) • ι _ (e 1) + ((M 1 0 - M 0 1) / 2) • (ι _ (e 0) * ι _ (e 1)), ?_⟩
    simp only [map_add, map_smul, map_mul, AlgHom.commutes, sigTwoZeroHom_ι, e]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one] <;> ring)
    (by rw [Module.finrank_matrix]; simp)

/-- `x σ₁ + y (iσ₂)` for `ℝ_{1,1}`. -/
def sigOneOneVector : (Fin 1 → ℝ) × (Fin 1 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun v := !![0, v.1 0 + v.2 0; v.1 0 - v.2 0, 0]
  map_add' v w := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r v := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `ℝ_{1,1} → ℝ(2)`, `e₁ ↦ σ₁`, `e₂ ↦ iσ₂`. -/
def sigOneOneHom : SigCliffordAlgebra 1 1 →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  CliffordAlgebra.lift _ ⟨sigOneOneVector, fun v => by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sigOneOneVector, sigQuadraticForm_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring⟩

theorem sigOneOneHom_ι (v : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    sigOneOneHom (ι _ v) = !![0, v.1 0 + v.2 0; v.1 0 - v.2 0, 0] :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- **`ℝ_{1,1} ≅ ℝ(2)`** [DSS92, I.2.2.2 (2), pp. 78–79]. -/
def sigOneOneMatrixEquiv : SigCliffordAlgebra 1 1 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  sigEquivOfSurjective sigOneOneHom (fun M => by
    let e₁ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (fun _ => 1, 0)
    let e₂ : (Fin 1 → ℝ) × (Fin 1 → ℝ) := (0, fun _ => 1)
    refine ⟨algebraMap ℝ _ ((M 0 0 + M 1 1) / 2) + ((M 0 1 + M 1 0) / 2) • ι _ e₁ +
      ((M 0 1 - M 1 0) / 2) • ι _ e₂ + ((M 1 1 - M 0 0) / 2) • (ι _ e₁ * ι _ e₂), ?_⟩
    simp only [map_add, map_smul, map_mul, AlgHom.commutes, sigOneOneHom_ι, e₁, e₂]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Algebra.algebraMap_eq_smul_one] <;> ring)
    (by rw [Module.finrank_matrix]; simp)

/-! ### The Majorana algebra `ℝ_{3,1} ≅ ℝ(4)` -/

/-- `ℝ(2) ⊗ ℝ(2) ≅ ℝ(4)`. -/
def matrixTwoTensorEquiv :
    Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℝ ≃ₐ[ℝ]
      Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (matrixEquivTensor (Fin 2) ℝ (Matrix (Fin 2) (Fin 2) ℝ)).symm.trans
    (Matrix.compAlgEquiv (Fin 2) (Fin 2) ℝ ℝ)

/-- **`ℝ_{3,1} ≅ ℝ(4)`** [DSS92, I.1.6.2, pp. 59–60; I.2.4, table, p. 81]:
`ℝ_{3,1} ≅ ℝ_{2,0} ⊗ ℝ_{1,1}` by Corollary 2.1.3 (i), and `ℝ(2) ⊗ ℝ(2) ≅ ℝ(4)`. -/
def sigThreeOneMatrixEquiv :
    SigCliffordAlgebra 3 1 ≃ₐ[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  (sigCliffordCongr (by norm_num : 3 = 2 + 1) rfl).trans
    ((sigTwoZeroTensorEquiv 1 1).trans
      ((Algebra.TensorProduct.congr sigTwoZeroMatrixEquiv sigOneOneMatrixEquiv).trans
        matrixTwoTensorEquiv))

/-! ### `ℝ_{p+1,q+1} ≅ ℝ_{p,q}(2)` -/

/-- `ℝ(2) ⊗ A ≅ A(2)`. -/
def matrixTwoTensorLeftEquiv (A : Type*) [Ring A] [Algebra ℝ A] :
    Matrix (Fin 2) (Fin 2) ℝ ⊗[ℝ] A ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) A :=
  (Algebra.TensorProduct.comm ℝ _ _).trans (matrixEquivTensor (Fin 2) ℝ A).symm

/-- **`ℝ_{p+1,q+1} ≅ ℝ_{1,1} ⊗ ℝ_{p,q} ≅ ℝ_{p,q}(2)`** [DSS92, I.2.1.2 and I.2.4, p. 80]: the
pseudoscalar `e₁e₂` of `ℝ_{1,1}` squares to `1`.  With the periodicity theorem
(`sigPeriodicityEquivRight`, `sigPeriodicityEquivLeft`) it reduces every `ℝ_{p,q}` to a matrix
algebra over `ℝ_{p−q,0}` or `ℝ_{0,q−p}` with `|p − q| < 8`: the matrix type of `ℝ_{p,q}` is
determined by `p − q (mod 8)`. -/
def sigOneOneMatrixTensorEquiv (p q : ℕ) :
    SigCliffordAlgebra (1 + p) (1 + q) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (SigCliffordAlgebra p q) :=
  (sigTensorEquivOfSqOne 1 1 p q (by decide) (by norm_num)).trans
    ((Algebra.TensorProduct.congr sigOneOneMatrixEquiv AlgEquiv.refl).trans
      (matrixTwoTensorLeftEquiv _))

end CliffordAnalysis
