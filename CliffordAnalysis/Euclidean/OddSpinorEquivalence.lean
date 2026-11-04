/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.MatrixSkolemNoether
public import CliffordAnalysis.Euclidean.OddSpinor

/-!
# The odd spinor representations of `Spin(2m+1)` are equivalent

[DSS92, I.4.4.2, p. 99]: `Spin(2m+1)` lies in `Cl⁺_{0,2m+1} ≅ Cl_{0,2m}`, whose complexification
`ℂ_{2m}` is simple, so its three irreducible representations `S⁺`, `S⁻` (the two factors of
`ℂ_{2m+1} ≅ ℂ(2^m) × ℂ(2^m)`) and `S_{2m}` are equivalent (`exists_spinGroup_intertwine_oddSpinor`).

The equivalence comes from the Skolem–Noether theorem for matrix algebras
(`ClassicalAnalysis/Algebra/MatrixSkolemNoether.lean`), applied to `ℂ_{2m} ≅ ℂ(2^m)` followed by a factor of
`ℂ_{2m+1}` (`oddFactorEvenHom`, injective since `ℂ_{2m}` is simple), which gives the intertwiners
(`exists_isUnit_intertwine_oddFactor`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Matrix TensorProduct

namespace CliffordAnalysis

open ClassicalAnalysis

variable (m : ℕ)

local notation "𝕄" => Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ

/-- `ℂ_{2m} ≅ ℂ ⊗ Cl⁺_{0,2m+1} → ℂ(2^m)`, through a factor `π` of `ℂ_{2m+1} ≅ ℂ(2^m)²`. -/
def oddFactorEvenHom (π : 𝕄 × 𝕄 →ₐ[ℝ] 𝕄) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) →ₐ[ℂ] 𝕄 :=
  Algebra.TensorProduct.lift (Algebra.ofId ℂ _)
    ((π.comp (cliffordComplexOddHom m)).comp
      ((CliffordAlgebra.even (euclideanQuadraticForm (2 * m + 1))).val.comp
        (euclideanEvenEquiv (2 * m)).toAlgHom))
    fun z _ => Algebra.commute_algebraMap_left z _

theorem oddFactorEvenHom_tmul (π : 𝕄 × 𝕄 →ₐ[ℝ] 𝕄) (z : ℂ)
    (x : EuclideanCliffordAlgebra (2 * m)) :
    oddFactorEvenHom m π (z ⊗ₜ x) =
      algebraMap ℂ 𝕄 z * π (cliffordComplexOddHom m (euclideanEvenEquiv (2 * m) x)) :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

/-- **Each factor of `ℂ_{2m+1}` restricted to `Cl⁺_{0,2m+1} ≅ Cl_{0,2m}` is equivalent to
`S_{2m}`**: an invertible `P` with `π(γ(x)) P = P γ'(x)`, `γ'` the representation of `Cl_{0,2m}` on
`ℂ^{2^m}`. -/
theorem exists_isUnit_intertwine_oddFactor (π : 𝕄 × 𝕄 →ₐ[ℝ] 𝕄) :
    ∃ P : 𝕄, IsUnit P ∧ ∀ x : EuclideanCliffordAlgebra (2 * m),
      π (cliffordComplexOddHom m (euclideanEvenEquiv (2 * m) x)) * P =
        P * cliffordComplexGenHom m x := by
  have hinj : Function.Injective (oddFactorEvenHom m π) :=
    injective_of_complexClifford (oddFactorEvenHom m π)
  obtain ⟨P, hP, hPB⟩ := exists_isUnit_mul_eq
    ((oddFactorEvenHom m π).comp (complexCliffordEquiv m).symm.toAlgHom)
    (hinj.comp (complexCliffordEquiv m).symm.injective)
  refine ⟨P, hP, fun x => ?_⟩
  have hx := complexCliffordEquiv_symm_cliffordComplexGenHom m x
  have := hPB (cliffordComplexGenHom m x)
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hx, oddFactorEvenHom_tmul, map_one,
    one_mul] at this
  exact this

/-- **`S⁺ ≅ S_{2m} ≅ S⁻` as `Spin(2m+1)`-modules** [DSS92, I.4.4.2, p. 99]: both factors of
`ℂ_{2m+1}`, restricted to `Spin(2m+1)`, are equivalent to `ℂ^{2^m}` with `Spin(2m+1)` acting
through `Cl⁺_{0,2m+1} ≅ Cl_{0,2m}`, `ℂ_{2m}` being simple. -/
theorem exists_spinGroup_intertwine_oddSpinor :
    ∃ P₁ P₂ : 𝕄, IsUnit P₁ ∧ IsUnit P₂ ∧
      ∀ s (hs : s ∈ spinGroup (euclideanQuadraticForm (2 * m + 1))),
        (cliffordComplexOddHom m s).1 * P₁ =
            P₁ * cliffordComplexGenHom m ((euclideanEvenEquiv (2 * m)).symm ⟨s, hs.2⟩) ∧
          (cliffordComplexOddHom m s).2 * P₂ =
            P₂ * cliffordComplexGenHom m ((euclideanEvenEquiv (2 * m)).symm ⟨s, hs.2⟩) := by
  obtain ⟨P₁, hP₁, h₁⟩ := exists_isUnit_intertwine_oddFactor m (AlgHom.fst ℝ 𝕄 𝕄)
  obtain ⟨P₂, hP₂, h₂⟩ := exists_isUnit_intertwine_oddFactor m (AlgHom.snd ℝ 𝕄 𝕄)
  refine ⟨P₁, P₂, hP₁, hP₂, fun s hs => ⟨?_, ?_⟩⟩
  · have := h₁ ((euclideanEvenEquiv (2 * m)).symm ⟨s, hs.2⟩)
    rwa [AlgEquiv.apply_symm_apply] at this
  · have := h₂ ((euclideanEvenEquiv (2 * m)).symm ⟨s, hs.2⟩)
    rwa [AlgEquiv.apply_symm_apply] at this

end CliffordAnalysis
