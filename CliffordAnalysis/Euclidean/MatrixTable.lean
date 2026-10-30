/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.RealMatrix
public import CliffordAnalysis.Euclidean.Quaternion
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# `Cl_{0,5} ≅ ℂ(4)`, `Cl_{0,7} ≅ ℝ(8) × ℝ(8)`: the table of `Cl_{0,n}`, `n ≤ 8`

[DSS92, I.2.4, p. 81], the column `p = 0` of the table: `R_{0,5} ≅ ℂ(4)` (`cliffordFiveEquiv`) and
`R_{0,7} ≅ ²ℝ(8)` (`cliffordSevenEquiv`). With `Cl_{0,1} ≅ ℂ`, `Cl_{0,2} ≅ ℍ`, `Cl_{0,3} ≅ ℍ × ℍ`
(`Euclidean/Quaternion.lean`), `Cl_{0,4} ≅ ℍ(2)` (`Euclidean/QuaternionMatrix.lean`),
`Cl_{0,6} ≅ ℝ(8)` and `Cl_{0,8} ≅ ℝ(16)` (`Euclidean/RealMatrix.lean`) the column is complete up
to `n = 8`, and periodicity (`cliffordPeriodicityMatrixEquiv`) gives
`Cl_{0,8+n} ≅ Cl_{0,n} ⊗ ℝ(16)`.

`ℂ(4)` is generated over `ℝ` by the five anticommuting matrices `1 ⊗ J`, `J ⊗ X`, `i 1 ⊗ Z`,
`i X ⊗ X`, `i Z ⊗ X` of square `−1`, and `Cl_{0,5}` is simple, `5 ≡ 1 (mod 4)`
(`isSimpleRing_of_mod_four_eq_one`), so the induced map is bijective, both sides of real dimension
`32`. `Cl_{0,7}` splits into two copies of `Cl⁺_{0,7} ≅ Cl_{0,6}` (`euclideanSplitEquiv`,
`euclideanEvenEquiv`). The even subalgebras follow (`evenFiveEquiv`, `evenSixEquiv`,
`evenSevenEquiv`, `evenEightEquiv`, `evenNineEquiv`), `Cl⁺_{0,n+1} ≅ Cl_{0,n}`
[DSS92, I.1.7.2, p. 63].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Matrix Kronecker

namespace CliffordAnalysis

/-- The five generators of `ℂ(4)` over `ℝ`: `1 ⊗ J`, `J ⊗ X`, `i 1 ⊗ Z`, `i X ⊗ X`, `i Z ⊗ X`. -/
def complexFourGen : Fin 5 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ![1 ⊗ₖ pauliJ, pauliJ ⊗ₖ pauliX, Complex.I • (1 ⊗ₖ pauliZ), Complex.I • (pauliX ⊗ₖ pauliX),
    Complex.I • (pauliZ ⊗ₖ pauliX)]

theorem complexFourGen_mul_self (i : Fin 5) : complexFourGen i * complexFourGen i = -1 := by
  fin_cases i <;>
    simp [complexFourGen, ← mul_kronecker_mul, smul_smul, pauliX_mul_self, pauliZ_mul_self,
      pauliJ_mul_self, neg_kronecker, kronecker_neg]

theorem complexFourGen_anticommute (i j : Fin 5) (h : i ≠ j) :
    complexFourGen i * complexFourGen j = -(complexFourGen j * complexFourGen i) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl h |
    simp [complexFourGen, ← mul_kronecker_mul, pauliX_mul_self, pauliX_mul_pauliZ,
      pauliZ_mul_pauliX, pauliX_mul_pauliJ, pauliJ_mul_pauliX, pauliZ_mul_pauliJ, pauliJ_mul_pauliZ,
      neg_kronecker, kronecker_neg]

/-- `Cl_{0,5} → ℂ(4)`, `eᵢ ↦` the `i`th of `complexFourGen`. -/
def cliffordFiveHom :
    EuclideanCliffordAlgebra 5 →ₐ[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  CliffordAlgebra.lift _ ⟨Fintype.linearCombination ℝ complexFourGen,
    linearCombination_mul_self_of_anticommute _ complexFourGen_mul_self complexFourGen_anticommute⟩

theorem cliffordFiveHom_ι (v : Fin 5 → ℝ) :
    cliffordFiveHom (ι (euclideanQuadraticForm 5) v) = ∑ i, v i • complexFourGen i := by
  rw [cliffordFiveHom, CliffordAlgebra.lift_ι_apply]
  exact Fintype.linearCombination_apply ℝ _ _

/-- The map is injective, `Cl_{0,5}` being simple, hence bijective, both sides of real dimension
`32`. -/
theorem cliffordFiveHom_bijective : Function.Bijective cliffordFiveHom := by
  have := isSimpleRing_of_mod_four_eq_one (n := 5) rfl
  have hinj : Function.Injective cliffordFiveHom := RingHom.injective cliffordFiveHom.toRingHom
  refine ⟨hinj, ?_⟩
  have hd : Module.finrank ℝ (EuclideanCliffordAlgebra 5) =
      Module.finrank ℝ (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [finrank_euclideanCliffordAlgebra, Module.finrank_matrix, Complex.finrank_real_complex]
    simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
    (f := cliffordFiveHom.toLinearMap)).mp hinj

/-- **`Cl_{0,5} ≅ ℂ(4)`** [DSS92, I.2.4, p. 81]. -/
def cliffordFiveEquiv :
    EuclideanCliffordAlgebra 5 ≃ₐ[ℝ] Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  AlgEquiv.ofBijective cliffordFiveHom cliffordFiveHom_bijective

/-- `Cl⁺_{0,7} ≅ Cl_{0,6} ≅ ℝ(8)`. -/
def evenSevenEquiv : CliffordAlgebra.even (euclideanQuadraticForm 7) ≃ₐ[ℝ]
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ :=
  (euclideanEvenEquiv 6).symm.trans cliffordSixEquiv

/-- **`Cl_{0,7} ≅ ℝ(8) × ℝ(8)`** [DSS92, I.2.4, p. 81]: `7 ≡ 3 (mod 4)`, so `Cl_{0,7}` splits into
two copies of `Cl⁺_{0,7}` [DSS92, I.1.9.2 (2)₂, p. 68]. -/
def cliffordSevenEquiv : EuclideanCliffordAlgebra 7 ≃ₐ[ℝ]
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ ×
      Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ :=
  (euclideanSplitEquiv (n := 7) rfl).symm.trans (AlgEquiv.prodCongr evenSevenEquiv evenSevenEquiv)

/-- `Cl⁺_{0,5} ≅ Cl_{0,4} ≅ ℍ(2)`. -/
def evenFiveEquiv :
    CliffordAlgebra.even (euclideanQuadraticForm 5) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (Quaternion ℝ) :=
  (euclideanEvenEquiv 4).symm.trans cliffordQuaternionMatrixEquiv

/-- `Cl⁺_{0,6} ≅ Cl_{0,5} ≅ ℂ(4)`. -/
def evenSixEquiv : CliffordAlgebra.even (euclideanQuadraticForm 6) ≃ₐ[ℝ]
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (euclideanEvenEquiv 5).symm.trans cliffordFiveEquiv

/-- `Cl⁺_{0,8} ≅ Cl_{0,7} ≅ ℝ(8) × ℝ(8)`. -/
def evenEightEquiv : CliffordAlgebra.even (euclideanQuadraticForm 8) ≃ₐ[ℝ]
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ ×
      Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℝ :=
  (euclideanEvenEquiv 7).symm.trans cliffordSevenEquiv

/-- `Cl⁺_{0,9} ≅ Cl_{0,8} ≅ ℝ(16)`. -/
def evenNineEquiv : CliffordAlgebra.even (euclideanQuadraticForm 9) ≃ₐ[ℝ]
    Matrix (Fin 2 × Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2 × Fin 2) ℝ :=
  (euclideanEvenEquiv 8).symm.trans cliffordEightMatrixEquiv

end CliffordAnalysis
