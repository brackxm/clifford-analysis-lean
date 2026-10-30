/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.QuaternionMatrix
public import CliffordAnalysis.Euclidean.VectorAlgebraThree
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# `Cl_{0,4+n} ≅ Cl_{0,4} ⊗ Cl_{0,n}` and periodicity modulo `8`

[DSS92, I.2.1.1, p. 76], the dimensional reduction theorem, for `X = ℝ^{0,4+n}` and `Y` the span of
the first four basis vectors: `e_Y = e₁e₂e₃e₄` squares to `1` (`quadVolume_mul_self`), so
`e_Y² B_{Y⊥} = B_{Y⊥}` and `C(X) ≅ C(Y) ⊗ C(Y⊥)` (`dimensionalReductionEquiv`). Iterated, it gives
`Cl_{0,8+n} ≅ Cl_{0,8} ⊗ Cl_{0,n}` (`cliffordPeriodicityEquiv`), the Euclidean half of the
periodicity theorem [DSS92, I.2.4.1, p. 80], and `Cl_{0,8} ≅ Cl_{0,4} ⊗ Cl_{0,4}`
(`cliffordEightEquiv`).

The map `Cl_{0,4+n} → Cl_{0,4} ⊗ Cl_{0,n}` sends `v = (a, b)` to `a ⊗ 1 + e_Y ⊗ b`, which squares to
`Q(a) + Q(b)` because `e_Y` anticommutes with the vectors of `Y` (`ι_mul_quadVolume`); its inverse
sends `a ⊗ 1 ↦ a` and `1 ⊗ b ↦ e_Y b`, the two images commuting. The two facts about `e_Y` are read
off in the matrix model `Cl_{0,4} ≅ ℍ(2)` (`Euclidean/QuaternionMatrix.lean`), where `e_Y` is
`[[0, −1], [−1, 0]]`. The source proves the theorem for any even-dimensional nondegenerate `Y` and
any signature; in `Cl_{0,·}` only `dim Y ≡ 0 (mod 4)` keeps the form on `Y⊥` negative definite. The
general form is `Algebra/CliffordTensorReduction.lean`, every signature
`Euclidean/SignatureClifford.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "ι₄" => CliffordAlgebra.ι (euclideanQuadraticForm 4)
local notation "ιₓ" => CliffordAlgebra.ι (euclideanQuadraticForm (4 + n))

/-- The pseudoscalar `e₁e₂e₃e₄` of `Cl_{0,4}`. -/
def quadVolume : EuclideanCliffordAlgebra 4 :=
  ι₄ (standardBasisVector 0) * ι₄ (standardBasisVector 1) * ι₄ (standardBasisVector 2) *
    ι₄ (standardBasisVector 3)

theorem cliffordQuaternionMatrixHom_quadVolume :
    cliffordQuaternionMatrixHom quadVolume = !![0, -1; -1, 0] := by
  simp only [quadVolume, map_mul, cliffordQuaternionMatrixHom_ι, quaternionMatrixVector,
    Fintype.linearCombination_apply, standardBasisVector, Fin.sum_univ_four, quaternionMatrixGen]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `e_Y² = 1`. -/
theorem quadVolume_mul_self : quadVolume * quadVolume = 1 := by
  refine cliffordQuaternionMatrixHom_bijective.1 ?_
  rw [map_mul, map_one, cliffordQuaternionMatrixHom_quadVolume]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- `e_Y` anticommutes with the vectors of `Y`. -/
theorem ι_mul_quadVolume (a : Fin 4 → ℝ) : ι₄ a * quadVolume = -(quadVolume * ι₄ a) := by
  refine cliffordQuaternionMatrixHom_bijective.1 ?_
  rw [map_mul, map_neg, map_mul, cliffordQuaternionMatrixHom_quadVolume,
    cliffordQuaternionMatrixHom_ι]
  simp only [quaternionMatrixVector, Fintype.linearCombination_apply, Fin.sum_univ_four,
    quaternionMatrixGen]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem involute_quadVolume : involute quadVolume = quadVolume := by
  simp [quadVolume, involute_ι]

/-- The coordinates on `Y`. -/
def reductionLeft (n : ℕ) : (Fin (4 + n) → ℝ) →ₗ[ℝ] Fin 4 → ℝ :=
  LinearMap.funLeft ℝ ℝ (Fin.castAdd n)

/-- The coordinates on `Y⊥`. -/
def reductionRight (n : ℕ) : (Fin (4 + n) → ℝ) →ₗ[ℝ] Fin n → ℝ :=
  LinearMap.funLeft ℝ ℝ (Fin.natAdd 4)

/-- `Y ↪ X`. -/
def reductionInl (n : ℕ) : (Fin 4 → ℝ) →ₗ[ℝ] Fin (4 + n) → ℝ where
  toFun a := Fin.append a 0
  map_add' a b := funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' r a := funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

/-- `Y⊥ ↪ X`. -/
def reductionInr (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Fin (4 + n) → ℝ where
  toFun b := Fin.append 0 b
  map_add' a b := funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  map_smul' r a := funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem reductionInl_add_reductionInr (v : Fin (4 + n) → ℝ) :
    reductionInl n (reductionLeft n v) + reductionInr n (reductionRight n v) = v :=
  funext fun i => by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
      simp [reductionInl, reductionInr, reductionLeft, reductionRight, LinearMap.funLeft]

@[simp] theorem reductionLeft_inl (a : Fin 4 → ℝ) : reductionLeft n (reductionInl n a) = a :=
  funext fun i => by simp [reductionInl, reductionLeft, LinearMap.funLeft]

@[simp] theorem reductionRight_inl (a : Fin 4 → ℝ) : reductionRight n (reductionInl n a) = 0 :=
  funext fun i => by simp [reductionInl, reductionRight, LinearMap.funLeft]

@[simp] theorem reductionLeft_inr (b : Fin n → ℝ) : reductionLeft n (reductionInr n b) = 0 :=
  funext fun i => by simp [reductionInr, reductionLeft, LinearMap.funLeft]

@[simp] theorem reductionRight_inr (b : Fin n → ℝ) : reductionRight n (reductionInr n b) = b :=
  funext fun i => by simp [reductionInr, reductionRight, LinearMap.funLeft]

/-- `Q(a, b) = Q(a) + Q(b)`. -/
theorem euclideanQuadraticForm_reduction (v : Fin (4 + n) → ℝ) :
    euclideanQuadraticForm (4 + n) v =
      euclideanQuadraticForm 4 (reductionLeft n v) +
        euclideanQuadraticForm n (reductionRight n v) := by
  simp only [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_add,
    reductionLeft, reductionRight, LinearMap.funLeft_apply]

theorem euclideanQuadraticForm_reductionInl (a : Fin 4 → ℝ) :
    euclideanQuadraticForm (4 + n) (reductionInl n a) = euclideanQuadraticForm 4 a := by
  rw [euclideanQuadraticForm_reduction, reductionLeft_inl, reductionRight_inl, map_zero, add_zero]

theorem euclideanQuadraticForm_reductionInr (b : Fin n → ℝ) :
    euclideanQuadraticForm (4 + n) (reductionInr n b) = euclideanQuadraticForm n b := by
  rw [euclideanQuadraticForm_reduction, reductionLeft_inr, reductionRight_inr, map_zero, zero_add]

/-- Vectors of `Y` and of `Y⊥` anticommute. -/
theorem ι_reductionInl_mul_ι_reductionInr (a : Fin 4 → ℝ) (b : Fin n → ℝ) :
    ιₓ (reductionInl n a) * ιₓ (reductionInr n b) =
      -(ιₓ (reductionInr n b) * ιₓ (reductionInl n a)) := by
  rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_ι_mul_ι_euclidean]
  have : reductionInl n a ⬝ᵥ reductionInr n b = 0 := by
    simp [dotProduct, Fin.sum_univ_add, reductionInl, reductionInr]
  rw [this, mul_zero, map_zero]

/-- `Cl_{0,4} → Cl_{0,4+n}`, induced by `Y ↪ X`. -/
def reductionInlHom (n : ℕ) : EuclideanCliffordAlgebra 4 →ₐ[ℝ] EuclideanCliffordAlgebra (4 + n) :=
  CliffordAlgebra.lift _ ⟨ι _ ∘ₗ reductionInl n, fun a => by
    rw [LinearMap.comp_apply, ι_sq_scalar, euclideanQuadraticForm_reductionInl]⟩

@[simp] theorem reductionInlHom_ι (a : Fin 4 → ℝ) :
    reductionInlHom n (ι₄ a) = ιₓ (reductionInl n a) :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- `e_Y` in `Cl_{0,4+n}`. -/
def reductionVolume (n : ℕ) : EuclideanCliffordAlgebra (4 + n) :=
  reductionInlHom n quadVolume

theorem reductionVolume_mul_self : reductionVolume n * reductionVolume n = 1 := by
  rw [reductionVolume, ← map_mul, quadVolume_mul_self, map_one]

/-- A vector of `Y⊥` twists `Cl(Y)` by the main involution. -/
theorem ι_reductionInr_mul_reductionInlHom (b : Fin n → ℝ) (x : EuclideanCliffordAlgebra 4) :
    ιₓ (reductionInr n b) * reductionInlHom n x =
      reductionInlHom n (involute x) * ιₓ (reductionInr n b) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes, Algebra.commutes]
  | ι a =>
    rw [involute_ι, map_neg, reductionInlHom_ι, neg_mul, ι_reductionInl_mul_ι_reductionInr, neg_neg]
  | mul x y hx hy =>
    rw [map_mul, map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]
  | add x y hx hy => rw [map_add, map_add, map_add, mul_add, add_mul, hx, hy]

theorem ι_reductionInr_commute_reductionVolume (b : Fin n → ℝ) :
    Commute (ιₓ (reductionInr n b)) (reductionVolume n) := by
  rw [Commute, SemiconjBy, reductionVolume, ι_reductionInr_mul_reductionInlHom, involute_quadVolume]

/-- `Cl_{0,n} → Cl_{0,4+n}`, `b ↦ e_Y b`. -/
def reductionInrHom (n : ℕ) : EuclideanCliffordAlgebra n →ₐ[ℝ] EuclideanCliffordAlgebra (4 + n) :=
  CliffordAlgebra.lift _ ⟨LinearMap.mulLeft ℝ (reductionVolume n) ∘ₗ ι _ ∘ₗ reductionInr n,
    fun b => by
      have hc := (ι_reductionInr_commute_reductionVolume (n := n) b).eq
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
      rw [mul_assoc, ← mul_assoc (ι (euclideanQuadraticForm (4 + n)) (reductionInr n b)), hc,
        mul_assoc,
        ← mul_assoc, reductionVolume_mul_self, one_mul, ι_sq_scalar,
        euclideanQuadraticForm_reductionInr]⟩

@[simp] theorem reductionInrHom_ι (b : Fin n → ℝ) :
    reductionInrHom n (ιₙ b) = reductionVolume n * ιₓ (reductionInr n b) :=
  CliffordAlgebra.lift_ι_apply _ _ _

theorem commute_reductionInlHom_ι_reductionInrHom (a : Fin 4 → ℝ) (y : EuclideanCliffordAlgebra n) :
    Commute (ιₓ (reductionInl n a)) (reductionInrHom n y) := by
  induction y using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
  | ι b =>
    rw [reductionInrHom_ι, Commute, SemiconjBy, ← mul_assoc, ← reductionInlHom_ι, reductionVolume,
      ← map_mul, ι_mul_quadVolume, map_neg, map_mul, neg_mul, mul_assoc, reductionInlHom_ι,
      ι_reductionInl_mul_ι_reductionInr, mul_neg, neg_neg, mul_assoc]
  | mul x y hx hy => rw [map_mul]; exact hx.mul_right hy
  | add x y hx hy => rw [map_add]; exact hx.add_right hy

theorem commute_reductionInlHom_reductionInrHom (x : EuclideanCliffordAlgebra 4)
    (y : EuclideanCliffordAlgebra n) : Commute (reductionInlHom n x) (reductionInrHom n y) := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left _ _
  | ι a => rw [reductionInlHom_ι]; exact commute_reductionInlHom_ι_reductionInrHom a y
  | mul x x' hx hx' => rw [map_mul]; exact hx.mul_left hx'
  | add x x' hx hx' => rw [map_add]; exact hx.add_left hx'

/-- `Cl_{0,4} ⊗ Cl_{0,n} → Cl_{0,4+n}`, `x ⊗ y ↦ x · ψ(y)` with `ψ(b) = e_Y b`. -/
def reductionInvHom (n : ℕ) :
    EuclideanCliffordAlgebra 4 ⊗[ℝ] EuclideanCliffordAlgebra n →ₐ[ℝ]
      EuclideanCliffordAlgebra (4 + n) :=
  Algebra.TensorProduct.lift (reductionInlHom n) (reductionInrHom n)
    commute_reductionInlHom_reductionInrHom

/-- `v = (a, b) ↦ a ⊗ 1 + e_Y ⊗ b`. -/
def reductionVector (n : ℕ) :
    (Fin (4 + n) → ℝ) →ₗ[ℝ] EuclideanCliffordAlgebra 4 ⊗[ℝ] EuclideanCliffordAlgebra n :=
  (Algebra.TensorProduct.includeLeft.toLinearMap ∘ₗ ι _ ∘ₗ reductionLeft n) +
    (TensorProduct.mk ℝ _ _ quadVolume ∘ₗ ι _ ∘ₗ reductionRight n)

theorem reductionVector_apply (v : Fin (4 + n) → ℝ) :
    reductionVector n v = ι₄ (reductionLeft n v) ⊗ₜ 1 + quadVolume ⊗ₜ ιₙ (reductionRight n v) :=
  rfl

theorem reductionVector_mul_self (v : Fin (4 + n) → ℝ) :
    reductionVector n v * reductionVector n v =
      algebraMap ℝ _ (euclideanQuadraticForm (4 + n) v) := by
  rw [reductionVector_apply, euclideanQuadraticForm_reduction]
  set a := reductionLeft n v
  set b := reductionRight n v
  have hcross : (ι₄ a ⊗ₜ[ℝ] (1 : EuclideanCliffordAlgebra n)) * (quadVolume ⊗ₜ ιₙ b) +
      (quadVolume ⊗ₜ[ℝ] ιₙ b) * (ι₄ a ⊗ₜ 1) = 0 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ← TensorProduct.add_tmul, ι_mul_quadVolume, neg_add_cancel, TensorProduct.zero_tmul]
  have hswap : ∀ p q r t : EuclideanCliffordAlgebra 4 ⊗[ℝ] EuclideanCliffordAlgebra n,
      p + q + (r + t) = p + t + (q + r) := fun _ _ _ _ => by abel
  rw [add_mul, mul_add, mul_add, hswap, hcross, add_zero,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, quadVolume_mul_self,
    ι_sq_scalar, ι_sq_scalar, one_mul]
  have h1 : ∀ r : ℝ,
      (1 : EuclideanCliffordAlgebra 4) ⊗ₜ[ℝ] algebraMap ℝ (EuclideanCliffordAlgebra n) r =
      algebraMap ℝ (EuclideanCliffordAlgebra 4) r ⊗ₜ 1 := fun r => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
  rw [h1, ← TensorProduct.add_tmul, ← map_add, Algebra.TensorProduct.algebraMap_apply]

/-- `Cl_{0,4+n} → Cl_{0,4} ⊗ Cl_{0,n}`, `(a, b) ↦ a ⊗ 1 + e_Y ⊗ b`. -/
def reductionHom (n : ℕ) :
    EuclideanCliffordAlgebra (4 + n) →ₐ[ℝ]
      EuclideanCliffordAlgebra 4 ⊗[ℝ] EuclideanCliffordAlgebra n :=
  CliffordAlgebra.lift _ ⟨reductionVector n, reductionVector_mul_self⟩

theorem reductionHom_ι (v : Fin (4 + n) → ℝ) : reductionHom n (ιₓ v) = reductionVector n v :=
  CliffordAlgebra.lift_ι_apply _ _ _

theorem reductionHom_comp_reductionInlHom :
    (reductionHom n).comp (reductionInlHom n) = Algebra.TensorProduct.includeLeft := by
  refine CliffordAlgebra.hom_ext (LinearMap.ext fun a => ?_)
  simp [reductionHom_ι, reductionVector_apply]

theorem reductionInvHom_comp_reductionHom :
    (reductionInvHom n).comp (reductionHom n) = AlgHom.id ℝ _ := by
  refine CliffordAlgebra.hom_ext (LinearMap.ext fun v => ?_)
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, reductionHom_ι,
    reductionVector_apply, map_add, reductionInvHom, Algebra.TensorProduct.lift_tmul, map_one,
    mul_one, reductionInrHom_ι, reductionInlHom_ι, AlgHom.id_apply]
  rw [← reductionVolume, ← mul_assoc, reductionVolume_mul_self, one_mul, ← map_add,
    reductionInl_add_reductionInr]

theorem reductionHom_comp_reductionInvHom :
    (reductionHom n).comp (reductionInvHom n) = AlgHom.id ℝ _ := by
  refine Algebra.TensorProduct.ext ?_ ?_
  · refine CliffordAlgebra.hom_ext (LinearMap.ext fun a => ?_)
    simp [reductionInvHom, reductionHom_ι, reductionVector_apply]
  · refine CliffordAlgebra.hom_ext (LinearMap.ext fun b => ?_)
    have hv : reductionHom n (reductionVolume n) = quadVolume ⊗ₜ 1 := by
      rw [reductionVolume, ← AlgHom.comp_apply, reductionHom_comp_reductionInlHom]; rfl
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply, reductionInvHom,
      Algebra.TensorProduct.lift_tmul, map_one, one_mul, reductionInrHom_ι, map_mul, hv,
      reductionHom_ι, reductionVector_apply, reductionLeft_inr, reductionRight_inr, map_zero,
      TensorProduct.zero_tmul, zero_add, Algebra.TensorProduct.tmul_mul_tmul, quadVolume_mul_self,
      AlgHom.id_apply]

/-- **The dimensional reduction theorem** [DSS92, I.2.1.1, p. 76],
`Cl_{0,4+n} ≅ Cl_{0,4} ⊗ Cl_{0,n}`. -/
def dimensionalReductionEquiv (n : ℕ) :
    EuclideanCliffordAlgebra (4 + n) ≃ₐ[ℝ]
      EuclideanCliffordAlgebra 4 ⊗[ℝ] EuclideanCliffordAlgebra n :=
  AlgEquiv.ofAlgHom (reductionHom n) (reductionInvHom n) reductionHom_comp_reductionInvHom
    reductionInvHom_comp_reductionHom

theorem dimensionalReductionEquiv_ι (v : Fin (4 + n) → ℝ) :
    dimensionalReductionEquiv n (ιₓ v) =
      ι₄ (reductionLeft n v) ⊗ₜ 1 + quadVolume ⊗ₜ ιₙ (reductionRight n v) :=
  reductionHom_ι v

/-- `Cl_{0,m} ≅ Cl_{0,n}` for `m = n`. -/
def euclideanCliffordCongr {m n : ℕ} (h : m = n) :
    EuclideanCliffordAlgebra m ≃ₐ[ℝ] EuclideanCliffordAlgebra n := by
  subst h; exact AlgEquiv.refl

/-- `Cl_{0,8} ≅ Cl_{0,4} ⊗ Cl_{0,4}`. -/
def cliffordEightEquiv :
    EuclideanCliffordAlgebra 8 ≃ₐ[ℝ] EuclideanCliffordAlgebra 4 ⊗[ℝ] EuclideanCliffordAlgebra 4 :=
  dimensionalReductionEquiv 4

/-- **Periodicity** [DSS92, I.2.4.1, p. 80], `Cl_{0,8+n} ≅ Cl_{0,8} ⊗ Cl_{0,n}`. -/
def cliffordPeriodicityEquiv (n : ℕ) :
    EuclideanCliffordAlgebra (8 + n) ≃ₐ[ℝ]
      EuclideanCliffordAlgebra 8 ⊗[ℝ] EuclideanCliffordAlgebra n :=
  (euclideanCliffordCongr (by omega : 8 + n = 4 + (4 + n))).trans <|
    (dimensionalReductionEquiv (4 + n)).trans <|
      (Algebra.TensorProduct.congr AlgEquiv.refl (dimensionalReductionEquiv n)).trans <|
        (Algebra.TensorProduct.assoc ℝ ℝ ℝ _ _ _).symm.trans <|
          Algebra.TensorProduct.congr cliffordEightEquiv.symm AlgEquiv.refl

end CliffordAnalysis
