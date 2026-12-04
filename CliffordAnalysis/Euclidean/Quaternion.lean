/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Ideals
public import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs

/-!
# Low dimensions: `Cl_{0,2} ≅ ℍ`, `Cl⁺_{0,2} ≅ ℂ`, `Cl_{0,3} ≅ ℍ × ℍ`

[BDS82, 1.7, p. 6]: the real quaternions `ℍ`, with `i j + j i = 0`, `i² = j² = −1`, are the
universal Clifford algebra over `V_{2,0}`, here `Cl_{0,2}` (`cliffordQuaternionEquiv`). The
coordinate swap `(Fin 2 → ℝ) ≅ ℝ × ℝ` is an isometry of `Q_2` onto mathlib's `Q(−1, −1)`
(`euclideanQuaternionIsometry`), and mathlib's `CliffordAlgebraQuaternion.equiv` does the rest;
`e₁ ↦ i`, `e₂ ↦ j` (`cliffordQuaternionEquiv_ι`).

The other small cases follow. `Cl_{0,1} ≅ ℂ` through mathlib's `CliffordAlgebraComplex.equiv`
(`euclideanComplexEquiv`), so the even subalgebra of `ℍ`, spanned by `1` and `ij`, is `ℂ`
[BDS82, 1.7, p. 6] (`evenComplexEquiv`, `evenComplexEquiv_gen_mul_gen`). `Cl⁺_{0,3} ≅ Cl_{0,2} ≅ ℍ`
(`evenQuaternionEquiv`), and the splitting `Cl_{0,3} ≅ Cl⁺_{0,3} × Cl⁺_{0,3}` of
`Euclidean/Ideals.lean` gives `Cl_{0,3} ≅ ℍ × ℍ` (`cliffordQuaternionProdEquiv`); then
`Cl⁺_{0,4} ≅ ℍ × ℍ` [DSS92, 0.5.2, p. 38] (`evenQuaternionProdEquiv`).
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

open ClassicalAnalysis

namespace CliffordAnalysis

/-- `Q_2` and mathlib's `Q(−1, −1)` on `ℝ × ℝ` are isometric. -/
def euclideanQuaternionIsometry :
    (euclideanQuadraticForm 2).IsometryEquiv (CliffordAlgebraQuaternion.Q (-1 : ℝ) (-1)) where
  toLinearEquiv := LinearEquiv.piFinTwo ℝ fun _ => ℝ
  map_app' v := by
    simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two,
      CliffordAlgebraQuaternion.Q_apply]
    ring

/-- **`Cl_{0,2} ≅ ℍ`** [BDS82, 1.7, p. 6]. -/
def cliffordQuaternionEquiv : EuclideanCliffordAlgebra 2 ≃ₐ[ℝ] Quaternion ℝ :=
  (equivOfIsometry euclideanQuaternionIsometry).trans CliffordAlgebraQuaternion.equiv

/-- The generators go to `i` and `j`: `v ↦ v₁ i + v₂ j`. -/
theorem cliffordQuaternionEquiv_ι (v : Fin 2 → ℝ) :
    cliffordQuaternionEquiv (ι (euclideanQuadraticForm 2) v) =
      (⟨0, v 0, v 1, 0⟩ : Quaternion ℝ) := by
  rw [cliffordQuaternionEquiv, AlgEquiv.trans_apply, equivOfIsometry_apply, map_apply_ι]
  exact CliffordAlgebraQuaternion.toQuaternion_ι _

/-- `Q_1` on `Fin 1 → ℝ` and mathlib's `−r²` on `ℝ` are isometric. -/
def euclideanComplexIsometry :
    (euclideanQuadraticForm 1).IsometryEquiv CliffordAlgebraComplex.Q where
  toLinearEquiv := LinearEquiv.funUnique (Fin 1) ℝ ℝ
  map_app' v := by
    simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply,
      CliffordAlgebraComplex.Q_apply]

/-- **`Cl_{0,1} ≅ ℂ`** [BDS82, 1.7, p. 6], through mathlib's `CliffordAlgebraComplex.equiv`. -/
def euclideanComplexEquiv : EuclideanCliffordAlgebra 1 ≃ₐ[ℝ] ℂ :=
  (equivOfIsometry euclideanComplexIsometry).trans CliffordAlgebraComplex.equiv

/-- The generator goes to `i`: `v ↦ v₁ i`. -/
theorem euclideanComplexEquiv_ι (v : Fin 1 → ℝ) :
    euclideanComplexEquiv (ι (euclideanQuadraticForm 1) v) = v 0 • Complex.I := by
  rw [euclideanComplexEquiv, AlgEquiv.trans_apply, equivOfIsometry_apply, map_apply_ι]
  exact CliffordAlgebraComplex.toComplex_ι _

/-- **The even subalgebra of `ℍ = Cl_{0,2}` is `ℂ`** [BDS82, 1.7, p. 6]: `Cl⁺_{0,2} ≅ Cl_{0,1} ≅ ℂ`,
with `e₁ e₂ ↦ i`. -/
def evenComplexEquiv : CliffordAlgebra.even (euclideanQuadraticForm 2) ≃ₐ[ℝ] ℂ :=
  (euclideanEvenEquiv 1).symm.trans euclideanComplexEquiv

/-- `e₁ e₂ ↦ i`. -/
theorem evenComplexEquiv_gen_mul_gen
    (h : ι (euclideanQuadraticForm 2) (standardBasisVector 0) *
        ι (euclideanQuadraticForm 2) (standardBasisVector 1) ∈
      CliffordAlgebra.even (euclideanQuadraticForm 2)) :
    evenComplexEquiv ⟨_, h⟩ = Complex.I := by
  have he : (⟨_, h⟩ : CliffordAlgebra.even (euclideanQuadraticForm 2)) =
      euclideanEvenEquiv 1 (ι (euclideanQuadraticForm 1) (standardBasisVector 0)) := by
    apply Subtype.ext
    rw [euclideanEvenEquiv_ι]
    have h0 : (Fin.cons 1 0 : Fin 2 → ℝ) = standardBasisVector 0 := by
      funext j; fin_cases j <;> simp [standardBasisVector]
    have h1 : (Fin.cons 0 (standardBasisVector 0) : Fin 2 → ℝ) = standardBasisVector 1 := by
      funext j; fin_cases j <;> simp [standardBasisVector]
    exact congrArg₂ (ι (euclideanQuadraticForm 2) · * ι (euclideanQuadraticForm 2) ·)
      h0.symm h1.symm
  rw [he, evenComplexEquiv, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    euclideanComplexEquiv_ι]
  simp [standardBasisVector]

/-- **`Cl⁺_{0,3} ≅ ℍ`**: `Cl⁺_{0,3} ≅ Cl_{0,2}` [DSS92, I.1.7.2, Theorem, p. 63] and
`Cl_{0,2} ≅ ℍ` [BDS82, 1.7, p. 6]. -/
def evenQuaternionEquiv : CliffordAlgebra.even (euclideanQuadraticForm 3) ≃ₐ[ℝ] Quaternion ℝ :=
  (euclideanEvenEquiv 2).symm.trans cliffordQuaternionEquiv

/-- **`Cl_{0,3} ≅ ℍ × ℍ`** [DSS92, 0.5.2, p. 39]: the splitting of `Cl_{0,3}`, `3 ≡ 3 (mod 4)`, into
two simple ideals [DSS92, I.1.9.2 (2)₂, p. 68], each a copy of `Cl⁺_{0,3} ≅ ℍ`. -/
def cliffordQuaternionProdEquiv :
    EuclideanCliffordAlgebra 3 ≃ₐ[ℝ] Quaternion ℝ × Quaternion ℝ :=
  (euclideanSplitEquiv (n := 3) rfl).symm.trans
    (AlgEquiv.prodCongr evenQuaternionEquiv evenQuaternionEquiv)

/-- **`Cl⁺_{0,4} ≅ ℍ × ℍ`** [DSS92, 0.5.2, p. 38]: `Cl⁺_{0,4} ≅ Cl_{0,3} ≅ ℍ × ℍ`. -/
def evenQuaternionProdEquiv :
    CliffordAlgebra.even (euclideanQuadraticForm 4) ≃ₐ[ℝ] Quaternion ℝ × Quaternion ℝ :=
  (euclideanEvenEquiv 3).symm.trans cliffordQuaternionProdEquiv

end CliffordAnalysis
