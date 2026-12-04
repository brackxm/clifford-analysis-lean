/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.LinearSubstitution

/-!
# Permuting the coordinates of a monogenic function

The Dirac operator `D = ∑ⱼ eⱼ ∂ⱼ` of `ℝⁿ` does not depend on the order of the coordinates, once
the generators are relabelled with them [DSS92, II.1.12.2, Prop. 1 (ii), p. 221, for the
orthogonal group; here only permutations, which need no `Spin` lift]: for a permutation `σ` of
`{0, …, n − 1}`, the matrix `A` with `(A y)ⱼ = y_{σ j}` (`permMatrix`) and the automorphism `α`
of `Cl_{0,n}` with `α(eⱼ) = e_{σ j}` (`permCliffordHom`, `CliffordAlgebra.map` of the isometry
`permIsometry`),

`D (α ∘ f ∘ A) (x) = α ((D f)(A x))`   (`smoothDirac_permCliffordHom_comp_apply`),

so `α ∘ f ∘ A` is monogenic at `x` exactly where `f` is at `A x`
(`SmoothMonogenicAt.permCliffordHom_comp`, `SmoothMonogenicOnNhd.permCliffordHom_comp`); `α`
commutes with the main involution (`involute_permCliffordHom`). The
inverse is the same construction for `σ⁻¹` (`permCliffordHom_symm_apply`,
`linearSubstMap_permMatrix_symm`, `linearSubstMap_permMatrix_linearSubstMap_symm`). This is the
step that moves the axis coordinate `x₀` of the `(x₀, x)` model (first, `ckIdentification`) to
the last place, where the generalized Taylor and Laurent series of `Hardy/GeneralizedTaylor*.lean`
put the axis block.

## Deviations from the source

Only permutations of the coordinates, by a direct chain rule; the general orthogonal case is the
`Spin` action of `Smooth/LinearSubstitution.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- The isometry `v ↦ v ∘ σ⁻¹` of the Euclidean form, sending `eⱼ` to `e_{σ j}`. -/
def permIsometry (σ : Equiv.Perm (Fin n)) :
    (euclideanQuadraticForm n).Isometry (euclideanQuadraticForm n) where
  toLinearMap := LinearMap.funLeft ℝ ℝ σ.symm
  map_app' v := by
    simp only [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply]
    exact Equiv.sum_comp σ.symm fun i => (-1 : ℝ) • (v i * v i)

theorem permIsometry_apply (σ : Equiv.Perm (Fin n)) (v : Fin n → ℝ) :
    permIsometry σ v = fun k => v (σ.symm k) := rfl

/-- **The automorphism `eⱼ ↦ e_{σ j}` of `Cl_{0,n}`**. -/
def permCliffordHom (σ : Equiv.Perm (Fin n)) :
    EuclideanCliffordAlgebra n →ₐ[ℝ] EuclideanCliffordAlgebra n :=
  CliffordAlgebra.map (permIsometry σ)

theorem permCliffordHom_ι_standardBasisVector (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permCliffordHom σ (ιₙ (standardBasisVector j)) = ιₙ (standardBasisVector (σ j)) := by
  rw [permCliffordHom, CliffordAlgebra.map_apply_ι, permIsometry_apply]
  congr 1
  funext k
  simp only [standardBasisVector, Pi.single_apply, Equiv.symm_apply_eq]

/-- `permCliffordHom σ⁻¹` undoes `permCliffordHom σ`. -/
theorem permCliffordHom_symm_apply (σ : Equiv.Perm (Fin n)) (c : EuclideanCliffordAlgebra n) :
    permCliffordHom σ.symm (permCliffordHom σ c) = c := by
  rw [← AlgHom.comp_apply, permCliffordHom, permCliffordHom, CliffordAlgebra.map_comp_map]
  have : (permIsometry σ.symm).comp (permIsometry σ) = QuadraticMap.Isometry.id _ := by
    ext v k
    simp [QuadraticMap.Isometry.comp_apply, permIsometry_apply]
  rw [this, CliffordAlgebra.map_id, AlgHom.id_apply]

/-- `permCliffordHom σ` commutes with the main involution. -/
theorem involute_permCliffordHom (σ : Equiv.Perm (Fin n)) (a : EuclideanCliffordAlgebra n) :
    CliffordAlgebra.involute (permCliffordHom σ a) =
      permCliffordHom σ (CliffordAlgebra.involute a) := by
  have h : (CliffordAlgebra.involute (Q := euclideanQuadraticForm n)).comp (permCliffordHom σ) =
      (permCliffordHom σ).comp CliffordAlgebra.involute :=
    CliffordAlgebra.hom_ext (LinearMap.ext fun v => by simp [permCliffordHom])
  exact AlgHom.congr_fun h a

/-- The permutation matrix: `(A y)ⱼ = y_{σ j}`. -/
def permMatrix (σ : Equiv.Perm (Fin n)) : Fin n → Fin n → ℝ :=
  fun j k => if k = σ j then 1 else 0

theorem linearSubstMap_permMatrix_apply (σ : Equiv.Perm (Fin n)) (y : EuclideanPoint n)
    (j : Fin n) : linearSubstMap (permMatrix σ) y j = y (σ j) := by
  simp [linearSubstMap_apply, permMatrix]

theorem linearSubstMap_permMatrix_symm (σ : Equiv.Perm (Fin n)) (y : EuclideanPoint n) :
    linearSubstMap (permMatrix σ.symm) (linearSubstMap (permMatrix σ) y) = y := by
  funext j
  simp [linearSubstMap_permMatrix_apply]

theorem linearSubstMap_permMatrix_linearSubstMap_symm (σ : Equiv.Perm (Fin n))
    (y : EuclideanPoint n) :
    linearSubstMap (permMatrix σ) (linearSubstMap (permMatrix σ.symm) y) = y := by
  funext j
  simp [linearSubstMap_permMatrix_apply]

variable {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}

/-- **The Dirac operator commutes with permuting the coordinates**: for `A` the permutation
matrix of `σ` and `α` the automorphism `eⱼ ↦ e_{σ j}`, `D (α ∘ f ∘ A) (x) = α ((D f)(A x))`,
wherever `f` is differentiable at `A x`. -/
theorem smoothDirac_permCliffordHom_comp_apply (σ : Equiv.Perm (Fin n))
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (linearSubstMap (permMatrix σ) x)) :
    smoothDirac (fun y => permCliffordHom σ (f (linearSubstMap (permMatrix σ) y))) x =
      permCliffordHom σ (smoothDirac f (linearSubstMap (permMatrix σ) x)) := by
  set A := permMatrix σ
  have hg : DifferentiableAt ℝ (cliffordCoordinates (fun y => f (linearSubstMap A y))) x :=
    hf.comp x (linearSubstMap A).differentiableAt
  have hi : ∀ i, smoothPartial i
      (fun y => permCliffordHom σ (f (linearSubstMap A y))) x =
      permCliffordHom σ (∑ j, A j i • smoothPartial j f (linearSubstMap A x)) := fun i => by
    rw [show (fun y => permCliffordHom σ (f (linearSubstMap A y))) =
        fun y => (permCliffordHom σ).toLinearMap (f (linearSubstMap A y)) from rfl,
      smoothPartial_comp_linearMap_apply i _ hg, AlgHom.toLinearMap_apply,
      smoothPartial_comp_linearSubstMap_apply A i hf]
  simp only [smoothDirac, hi, smul_eq_mul, map_sum, map_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, permCliffordHom_ι_standardBasisVector]
  rw [Finset.sum_eq_single (σ j)]
  · simp [A, permMatrix]
  · intro i _ hi
    simp [A, permMatrix, hi]
  · simp

/-- Smoothness is preserved by `f ↦ α ∘ f ∘ A`. -/
theorem CliffordSmoothAt.permCliffordHom_comp (σ : Equiv.Perm (Fin n))
    (hf : CliffordSmoothAt f (linearSubstMap (permMatrix σ) x)) :
    CliffordSmoothAt (fun y => permCliffordHom σ (f (linearSubstMap (permMatrix σ) y))) x := by
  change ContDiffAt ℝ ∞ (cliffordCoordinates fun y => (permCliffordHom σ).toLinearMap
    (f (linearSubstMap (permMatrix σ) y))) x
  rw [cliffordCoordinates_comp_linearMap]
  have hcomp : ContDiffAt ℝ ∞ (cliffordCoordinates f ∘ linearSubstMap (permMatrix σ)) x :=
    ContDiffAt.comp (g := cliffordCoordinates f) x hf
      (linearSubstMap (permMatrix σ)).contDiff.contDiffAt
  exact (cliffordCoordinateMap _).contDiff.contDiffAt.comp x hcomp

/-- **Permuting the coordinates preserves monogenicity**: `f` monogenic at `A x` makes
`α ∘ f ∘ A` monogenic at `x`. -/
theorem SmoothMonogenicAt.permCliffordHom_comp (σ : Equiv.Perm (Fin n))
    (hf : SmoothMonogenicAt f (linearSubstMap (permMatrix σ) x)) :
    SmoothMonogenicAt (fun y => permCliffordHom σ (f (linearSubstMap (permMatrix σ) y))) x :=
  ⟨hf.1.permCliffordHom_comp σ, by
    rw [smoothDirac_permCliffordHom_comp_apply σ (hf.1.differentiableAt (by simp)), hf.2,
      map_zero]⟩

/-- On a neighbourhood: `f` monogenic near `Ω` makes `α ∘ f ∘ A` monogenic near `A⁻¹(Ω)`. -/
theorem SmoothMonogenicOnNhd.permCliffordHom_comp (σ : Equiv.Perm (Fin n))
    {Ω : Set (EuclideanPoint n)} (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothMonogenicOnNhd (fun y => permCliffordHom σ (f (linearSubstMap (permMatrix σ) y)))
      (linearSubstMap (permMatrix σ) ⁻¹' Ω) :=
  fun _ hy => (hf _ hy).permCliffordHom_comp σ

end CliffordAnalysis
