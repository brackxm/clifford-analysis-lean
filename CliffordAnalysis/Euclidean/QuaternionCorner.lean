/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Quaternion
public import CliffordAnalysis.Euclidean.Centre

/-!
# `ℍ` as a corner of `Cl_{0,3}`

The vectors of `ℝ³` map to the pure quaternions, `eᵢ ↦ i, j, k`, and since
`(v₁i + v₂j + v₃k)² = −|v|²` this extends to an algebra map `ρ : Cl_{0,3} → ℍ`
(`quaternionCornerHom`).  It sends the pseudoscalar `e_N = e₁e₂e₃` to `ijk = −1`, so it kills the
ideal `(1 + e_N) Cl_{0,3}` and is one-to-one on the other one, `w Cl_{0,3}` with the central
idempotent `w = (1 − e_N)/2` (`quaternionCornerIdem`): the inverse is

`σ(q) = w (q₀ + q₁e₁ + q₂e₂ + q₃e₃)` (`quaternionCorner`),

and `x σ(q) = σ(ρ(x) q)`, `σ(q) x = σ(q ρ(x))` for every `x ∈ Cl_{0,3}`
(`mul_quaternionCorner`, `quaternionCorner_mul`).  So `σ` is multiplicative, `ρ ∘ σ = id`, and
`σ(ρ(x)) = w x`.  This is how statements about `ℍ`-valued functions of a quaternion variable are
read off the library's `Cl_{0,3}`-valued ones: `σ` carries an `ℍ`-valued function into
`Cl_{0,3}`, every operator built from left and right multiplication by the `eᵢ` passes through
it, and `ρ` brings the result back.  It is the projection onto one factor of
`Cl_{0,3} ≅ ℍ × ℍ` [DSS92, 0.5.2, p. 39] (`cliffordQuaternionProdEquiv`), written so that the
generators go to `i`, `j`, `k`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

local notation "𝔢" i:max => CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i)

/-- `v ↦ v₁ i + v₂ j + v₃ k`. -/
def quaternionVector : (Fin 3 → ℝ) →ₗ[ℝ] Quaternion ℝ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp

theorem quaternionVector_mul_self (v : Fin 3 → ℝ) :
    quaternionVector v * quaternionVector v =
      algebraMap ℝ (Quaternion ℝ) (euclideanQuadraticForm 3 v) := by
  simp only [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  ext <;> simp [quaternionVector] <;> ring

/-- **`ρ : Cl_{0,3} → ℍ`**, `eᵢ ↦ i, j, k`. -/
def quaternionCornerHom : EuclideanCliffordAlgebra 3 →ₐ[ℝ] Quaternion ℝ :=
  CliffordAlgebra.lift _ ⟨quaternionVector, quaternionVector_mul_self⟩

@[simp]
theorem quaternionCornerHom_ι (v : Fin 3 → ℝ) :
    quaternionCornerHom (ι (euclideanQuadraticForm 3) v) = ⟨0, v 0, v 1, v 2⟩ :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- `q ↦ q₀ + q₁e₁ + q₂e₂ + q₃e₃`. -/
def quaternionLift : Quaternion ℝ →ₗ[ℝ] EuclideanCliffordAlgebra 3 where
  toFun q := algebraMap ℝ _ q.re + ι (euclideanQuadraticForm 3) ![q.imI, q.imJ, q.imK]
  map_add' p q := by
    rw [Quaternion.re_add, map_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      show ![p.imI + q.imI, p.imJ + q.imJ, p.imK + q.imK] = ![p.imI, p.imJ, p.imK] +
        ![q.imI, q.imJ, q.imK] by funext i; fin_cases i <;> rfl, map_add]
    abel
  map_smul' c q := by
    have h : ![c * q.imI, c * q.imJ, c * q.imK] = c • ![q.imI, q.imJ, q.imK] := by
      funext i; fin_cases i <;> rfl
    simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      RingHom.id_apply, smul_add, Algebra.algebraMap_eq_smul_one, smul_smul, smul_eq_mul, h,
      map_smul]

/-- The central idempotent `w = (1 − e_N)/2`. -/
def quaternionCornerIdem : EuclideanCliffordAlgebra 3 :=
  (1 / 2 : ℝ) • (1 - euclideanPseudoscalar 3)

/-- **`σ(q) = w (q₀ + q₁e₁ + q₂e₂ + q₃e₃)`**. -/
def quaternionCorner : Quaternion ℝ →ₗ[ℝ] EuclideanCliffordAlgebra 3 :=
  LinearMap.mulLeft ℝ quaternionCornerIdem ∘ₗ quaternionLift

theorem quaternionCorner_apply (q : Quaternion ℝ) :
    quaternionCorner q = quaternionCornerIdem * quaternionLift q :=
  rfl

/-! ### Normal ordering in `Cl_{0,3}` -/

theorem gen_one_mul_gen_zero : 𝔢 1 * 𝔢 0 = -(𝔢 0 * 𝔢 1) := ι_standardBasisVector_mul_comm (by decide)
theorem gen_two_mul_gen_zero : 𝔢 2 * 𝔢 0 = -(𝔢 0 * 𝔢 2) := ι_standardBasisVector_mul_comm (by decide)
theorem gen_two_mul_gen_one : 𝔢 2 * 𝔢 1 = -(𝔢 1 * 𝔢 2) := ι_standardBasisVector_mul_comm (by decide)

theorem gen_one_mul_gen_zero_mul (x : EuclideanCliffordAlgebra 3) :
    𝔢 1 * (𝔢 0 * x) = -(𝔢 0 * (𝔢 1 * x)) := by
  rw [← mul_assoc, gen_one_mul_gen_zero, neg_mul, mul_assoc]
theorem gen_two_mul_gen_zero_mul (x : EuclideanCliffordAlgebra 3) :
    𝔢 2 * (𝔢 0 * x) = -(𝔢 0 * (𝔢 2 * x)) := by
  rw [← mul_assoc, gen_two_mul_gen_zero, neg_mul, mul_assoc]
theorem gen_two_mul_gen_one_mul (x : EuclideanCliffordAlgebra 3) :
    𝔢 2 * (𝔢 1 * x) = -(𝔢 1 * (𝔢 2 * x)) := by
  rw [← mul_assoc, gen_two_mul_gen_one, neg_mul, mul_assoc]
theorem gen_mul_gen_self_mul (i : Fin 3) (x : EuclideanCliffordAlgebra 3) :
    𝔢 i * (𝔢 i * x) = -x := by
  rw [← mul_assoc, gen_mul_gen_self, neg_one_mul]

/-- `e_N = e₁e₂e₃`. -/
theorem euclideanPseudoscalar_three : euclideanPseudoscalar 3 = 𝔢 0 * (𝔢 1 * 𝔢 2) := by
  rw [euclideanPseudoscalar_eq_prod_finRange]
  simp [List.finRange_succ]

theorem euclideanPseudoscalar_three_mul_self :
    euclideanPseudoscalar 3 * euclideanPseudoscalar 3 = 1 :=
  euclideanPseudoscalar_mul_self_of_mod_four_eq_three rfl

theorem commute_euclideanPseudoscalar_three (x : EuclideanCliffordAlgebra 3) :
    Commute (euclideanPseudoscalar 3) x :=
  (Subalgebra.mem_center_iff.mp (euclideanPseudoscalar_mem_center ⟨1, rfl⟩) x).symm

theorem commute_quaternionCornerIdem (x : EuclideanCliffordAlgebra 3) :
    Commute quaternionCornerIdem x :=
  ((Commute.one_left x).sub_left (commute_euclideanPseudoscalar_three x)).smul_left _

theorem quaternionCornerIdem_mul_euclideanPseudoscalar :
    quaternionCornerIdem * euclideanPseudoscalar 3 = -quaternionCornerIdem := by
  rw [quaternionCornerIdem, smul_mul_assoc, sub_mul, one_mul, euclideanPseudoscalar_three_mul_self,
    ← smul_neg, neg_sub]

/-- `w e₁e₂ = w e₃`, `w e₂e₃ = w e₁`, `w e₃e₁ = w e₂`: `ij = k`, `jk = i`, `ki = j`. -/
theorem quaternionCornerIdem_mul_gen_zero_mul_gen_one :
    quaternionCornerIdem * (𝔢 0 * 𝔢 1) = quaternionCornerIdem * 𝔢 2 := by
  have h : euclideanPseudoscalar 3 * 𝔢 2 = -(𝔢 0 * 𝔢 1) := by
    simp only [euclideanPseudoscalar_three, mul_assoc, gen_mul_gen_self, mul_neg, mul_one]
  rw [← neg_neg (𝔢 0 * 𝔢 1), ← h, mul_neg, ← mul_assoc, quaternionCornerIdem_mul_euclideanPseudoscalar,
    neg_mul, neg_neg]

theorem quaternionCornerIdem_mul_gen_one_mul_gen_two :
    quaternionCornerIdem * (𝔢 1 * 𝔢 2) = quaternionCornerIdem * 𝔢 0 := by
  have h : euclideanPseudoscalar 3 * 𝔢 0 = -(𝔢 1 * 𝔢 2) := by
    simp only [euclideanPseudoscalar_three, mul_assoc, gen_one_mul_gen_zero_mul,
      gen_mul_gen_self_mul, gen_two_mul_gen_zero, mul_neg, neg_neg]
  rw [← neg_neg (𝔢 1 * 𝔢 2), ← h, mul_neg, ← mul_assoc, quaternionCornerIdem_mul_euclideanPseudoscalar,
    neg_mul, neg_neg]

theorem quaternionCornerIdem_mul_gen_two_mul_gen_zero :
    quaternionCornerIdem * (𝔢 2 * 𝔢 0) = quaternionCornerIdem * 𝔢 1 := by
  have h : euclideanPseudoscalar 3 * 𝔢 1 = -(𝔢 2 * 𝔢 0) := by
    simp only [euclideanPseudoscalar_three, mul_assoc, gen_mul_gen_self_mul, gen_two_mul_gen_zero,
      gen_two_mul_gen_one, mul_neg, neg_neg]
  rw [← neg_neg (𝔢 2 * 𝔢 0), ← h, mul_neg, ← mul_assoc, quaternionCornerIdem_mul_euclideanPseudoscalar,
    neg_mul, neg_neg]

theorem quaternionCornerIdem_mul_gen_zero_mul_gen_two :
    quaternionCornerIdem * (𝔢 0 * 𝔢 2) = -(quaternionCornerIdem * 𝔢 1) := by
  rw [← quaternionCornerIdem_mul_gen_two_mul_gen_zero, gen_two_mul_gen_zero, mul_neg, neg_neg]

/-! ### `ρ` and `σ` -/

theorem ι_three_eq (v : Fin 3 → ℝ) :
    ι (euclideanQuadraticForm 3) v = v 0 • 𝔢 0 + v 1 • 𝔢 1 + v 2 • 𝔢 2 := by
  have hv : v = v 0 • standardBasisVector 0 + v 1 • standardBasisVector 1 +
      v 2 • standardBasisVector 2 := by
    funext i; fin_cases i <;> simp [standardBasisVector]
  conv_lhs => rw [hv]
  simp only [map_add, map_smul]

theorem quaternionLift_apply (q : Quaternion ℝ) :
    quaternionLift q = q.re • 1 + q.imI • 𝔢 0 + q.imJ • 𝔢 1 + q.imK • 𝔢 2 := by
  change algebraMap ℝ _ q.re + ι (euclideanQuadraticForm 3) ![q.imI, q.imJ, q.imK] = _
  rw [ι_three_eq, Algebra.algebraMap_eq_smul_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  abel

@[simp]
theorem quaternionCornerHom_euclideanPseudoscalar :
    quaternionCornerHom (euclideanPseudoscalar 3) = -1 := by
  rw [euclideanPseudoscalar_three, map_mul, map_mul]
  simp only [quaternionCornerHom_ι, standardBasisVector]
  ext <;> simp

@[simp]
theorem quaternionCornerHom_quaternionCornerIdem : quaternionCornerHom quaternionCornerIdem = 1 := by
  rw [quaternionCornerIdem, map_smul, map_sub, map_one, quaternionCornerHom_euclideanPseudoscalar,
    sub_neg_eq_add, ← two_smul ℝ (1 : Quaternion ℝ), smul_smul]
  norm_num

@[simp]
theorem quaternionCornerHom_quaternionLift (q : Quaternion ℝ) :
    quaternionCornerHom (quaternionLift q) = q := by
  rw [quaternionLift_apply]
  simp only [map_add, map_smul, map_one, quaternionCornerHom_ι, standardBasisVector]
  ext <;> simp

/-- **`ρ ∘ σ = id`**. -/
@[simp]
theorem quaternionCornerHom_quaternionCorner (q : Quaternion ℝ) :
    quaternionCornerHom (quaternionCorner q) = q := by
  rw [quaternionCorner_apply, map_mul, quaternionCornerHom_quaternionCornerIdem, one_mul,
    quaternionCornerHom_quaternionLift]

theorem quaternionCorner_injective : Function.Injective quaternionCorner :=
  Function.LeftInverse.injective quaternionCornerHom_quaternionCorner

/-- The generators against the corner, on the left. -/
theorem ι_mul_quaternionCorner (v : Fin 3 → ℝ) (q : Quaternion ℝ) :
    ι (euclideanQuadraticForm 3) v * quaternionCorner q =
      quaternionCorner (quaternionVector v * q) := by
  rw [quaternionCorner_apply, quaternionCorner_apply, ← mul_assoc,
    ← (commute_quaternionCornerIdem _).eq, mul_assoc, ι_three_eq, quaternionLift_apply, quaternionLift_apply]
  simp only [quaternionVector, LinearMap.coe_mk, AddHom.coe_mk, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, mul_one, gen_mul_gen_self, gen_one_mul_gen_zero, gen_two_mul_gen_zero,
    gen_two_mul_gen_one, mul_neg, smul_add, smul_neg, quaternionCornerIdem_mul_gen_zero_mul_gen_one,
    quaternionCornerIdem_mul_gen_one_mul_gen_two, quaternionCornerIdem_mul_gen_zero_mul_gen_two]
  module

/-- The generators against the corner, on the right. -/
theorem quaternionCorner_mul_ι (v : Fin 3 → ℝ) (q : Quaternion ℝ) :
    quaternionCorner q * ι (euclideanQuadraticForm 3) v =
      quaternionCorner (q * quaternionVector v) := by
  rw [quaternionCorner_apply, quaternionCorner_apply, mul_assoc, ι_three_eq, quaternionLift_apply,
    quaternionLift_apply]
  simp only [quaternionVector, LinearMap.coe_mk, AddHom.coe_mk, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, gen_mul_gen_self, gen_one_mul_gen_zero, gen_two_mul_gen_zero,
    gen_two_mul_gen_one, mul_neg, smul_add, smul_neg, quaternionCornerIdem_mul_gen_zero_mul_gen_one,
    quaternionCornerIdem_mul_gen_one_mul_gen_two, quaternionCornerIdem_mul_gen_zero_mul_gen_two]
  module

/-- **`x σ(q) = σ(ρ(x) q)`**. -/
theorem mul_quaternionCorner (x : EuclideanCliffordAlgebra 3) (q : Quaternion ℝ) :
    x * quaternionCorner q = quaternionCorner (quaternionCornerHom x * q) := by
  induction x using CliffordAlgebra.induction generalizing q with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_mul_assoc, one_mul, map_smul]
  | ι v => rw [ι_mul_quaternionCorner, quaternionCornerHom_ι]; rfl
  | mul a b ha hb => rw [mul_assoc, hb, ha, map_mul quaternionCornerHom, mul_assoc]
  | add a b ha hb => rw [add_mul, ha, hb, map_add, add_mul, map_add]

/-- **`σ(q) x = σ(q ρ(x))`**. -/
theorem quaternionCorner_mul (x : EuclideanCliffordAlgebra 3) (q : Quaternion ℝ) :
    quaternionCorner q * x = quaternionCorner (q * quaternionCornerHom x) := by
  induction x using CliffordAlgebra.induction generalizing q with
  | algebraMap r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_one, mul_smul_comm, mul_one, map_smul]
  | ι v => rw [quaternionCorner_mul_ι, quaternionCornerHom_ι]; rfl
  | mul a b ha hb => rw [← mul_assoc, ha, hb, map_mul quaternionCornerHom, mul_assoc]
  | add a b ha hb => rw [mul_add, ha, hb, map_add, mul_add, map_add]

/-- `σ` is multiplicative. -/
theorem quaternionCorner_mul_quaternionCorner (p q : Quaternion ℝ) :
    quaternionCorner p * quaternionCorner q = quaternionCorner (p * q) := by
  rw [quaternionCorner_mul, quaternionCornerHom_quaternionCorner]

theorem quaternionCorner_one : quaternionCorner 1 = quaternionCornerIdem := by
  rw [quaternionCorner_apply, quaternionLift_apply]
  simp

/-- **`σ(ρ(x)) = w x`**. -/
theorem quaternionCorner_quaternionCornerHom (x : EuclideanCliffordAlgebra 3) :
    quaternionCorner (quaternionCornerHom x) = quaternionCornerIdem * x := by
  rw [← mul_one (quaternionCornerHom x), ← mul_quaternionCorner, quaternionCorner_one,
    (commute_quaternionCornerIdem x).eq]

end CliffordAnalysis
