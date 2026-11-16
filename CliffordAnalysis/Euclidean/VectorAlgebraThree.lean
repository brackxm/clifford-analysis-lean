/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Centre
public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.CliffordAlgebra.Star
public import Mathlib.Tactic.NoncommRing

/-!
# Vector algebra in `Cl_{0,3}`

[DSS92, 0.4.3.1–0.4.3.3, pp. 19–25]: how the vector algebra of `ℝ³` sits in `R_{0,3}`.

* The outer product of two vectors is dual to the cross product, `x ∧ y = ½(xy − yx) = −(x × y) e₁₂₃`
  (4.8) (`ι_wedge_ι_three`); with a bivector, `x · (y ∧ z) = x × (y × z)` (4.14)
  (`ι_dot_wedge_three`) and `x ∧ (y ∧ z) = ⟨x, y × z⟩ e₁₂₃` (4.13) (`ι_wedge_wedge_three`), and the
  trivector part of `xyz` is `⟨x, y × z⟩ e₁₂₃` (p. 25) (`ι_mul_ι_mul_ι_trivector_three`); `e₁₂₃² = 1`
  (`e123_mul_self_three`).
* `|xy| = |x||y|` for vectors (p. 21, every `n`) (`ι_mul_ι_mul_star`), and `a = 2 + e₁₂₃` is
  invertible although `a ā = 5 + 4 e₁₂₃` is not a positive real (p. 21) (`two_add_e123_three`).
* **Proposition 1** (p. 25), here for every `n`: for `X = y ∧ z` and `x = x_∥ + x_⊥`, `x_∥` in the
  plane of `y`, `z` and `x_⊥` orthogonal to it, `x · X = ½(xX − Xx) = x_∥ X` and
  `x ∧ X = ½(xX + Xx) = x_⊥ X` (`wedgeBivector_projections`), `X² = −(|y|²|z|² − ⟨y, z⟩²)`
  (`wedgeBivector_mul_self`); so `(x · X) X⁻¹` and `(x ∧ X) X⁻¹` are the two projections.
* The vectors as pure quaternions, `v ↦ v₁ i + v₂ j + v₃ k` (`pureQuaternion`, linear), and the
  split of `⟨L, w⟩` and `L × w` along `L` (`dotProduct_crossProduct_projection`).

The identities in `Cl_{0,3}` are checked in the explicit model `Cl_{0,3} ≅ ℍ × ℍ`,
`eᵢ ↦ (uᵢ, −uᵢ)`, `u = (i, j, k)` (`cliffordThreeQuaternionEquiv`): the pair `(ρ, ρ ∘ α)` of the
algebra map `ρ : Cl_{0,3} → ℍ`, `eᵢ ↦ uᵢ` (`quaternionCornerHom`, extending `pureQuaternion`), and
`ρ` after the grade involution `α` (`fst_cliffordThreeQuaternionHom`,
`snd_cliffordThreeQuaternionHom`), onto because `e₁₂₃ ↦ (−1, 1)`
separates the factors, hence bijective in dimension `8`; there each identity is a computation with
quaternion components. Proposition 1 rests only on the anticommutation of a vector of the plane with
`X` and the commutation of a normal vector with it.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

/-- The pure quaternion `v₁ i + v₂ j + v₃ k`, linear in `v`. -/
def pureQuaternion : (Fin 3 → ℝ) →ₗ[ℝ] Quaternion ℝ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp

theorem pureQuaternion_apply (v : Fin 3 → ℝ) : pureQuaternion v = ⟨0, v 0, v 1, v 2⟩ := rfl

@[simp] theorem re_pureQuaternion (v : Fin 3 → ℝ) : (pureQuaternion v).re = 0 := rfl
@[simp] theorem imI_pureQuaternion (v : Fin 3 → ℝ) : (pureQuaternion v).imI = v 0 := rfl
@[simp] theorem imJ_pureQuaternion (v : Fin 3 → ℝ) : (pureQuaternion v).imJ = v 1 := rfl
@[simp] theorem imK_pureQuaternion (v : Fin 3 → ℝ) : (pureQuaternion v).imK = v 2 := rfl

theorem star_pureQuaternion (v : Fin 3 → ℝ) : star (pureQuaternion v) = -pureQuaternion v := by
  ext <;> simp

theorem pureQuaternion_add (v w : Fin 3 → ℝ) :
    pureQuaternion (v + w) = pureQuaternion v + pureQuaternion w :=
  map_add _ v w

theorem pureQuaternion_smul (c : ℝ) (v : Fin 3 → ℝ) :
    pureQuaternion (c • v) = c • pureQuaternion v :=
  map_smul _ c v

theorem pureQuaternion_neg (v : Fin 3 → ℝ) : pureQuaternion (-v) = -pureQuaternion v :=
  map_neg _ v

/-- `v̂² = −|v|²`. -/
theorem pureQuaternion_mul_self (v : Fin 3 → ℝ) :
    pureQuaternion v * pureQuaternion v =
      algebraMap ℝ (Quaternion ℝ) (euclideanQuadraticForm 3 v) := by
  simp only [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three]
  ext <;> simp <;> ring

/-- **`ρ : Cl_{0,3} → ℍ`**, `eᵢ ↦ i, j, k` (the corner map of `Euclidean/QuaternionCorner.lean`). -/
def quaternionCornerHom : EuclideanCliffordAlgebra 3 →ₐ[ℝ] Quaternion ℝ :=
  CliffordAlgebra.lift _ ⟨pureQuaternion, pureQuaternion_mul_self⟩

@[simp]
theorem quaternionCornerHom_ι (v : Fin 3 → ℝ) :
    quaternionCornerHom (ι (euclideanQuadraticForm 3) v) = ⟨0, v 0, v 1, v 2⟩ :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- `ρ` sends a vector to its pure quaternion. -/
theorem quaternionCornerHom_ι_eq_pureQuaternion (v : Fin 3 → ℝ) :
    quaternionCornerHom (ι (euclideanQuadraticForm 3) v) = pureQuaternion v :=
  quaternionCornerHom_ι v

/-- `v ↦ (v̂, −v̂)`. -/
def vectorQuaternionPair : (Fin 3 → ℝ) →ₗ[ℝ] Quaternion ℝ × Quaternion ℝ :=
  pureQuaternion.prod (-pureQuaternion)

theorem vectorQuaternionPair_mul_self (v : Fin 3 → ℝ) :
    vectorQuaternionPair v * vectorQuaternionPair v =
      algebraMap ℝ _ (euclideanQuadraticForm 3 v) := by
  ext : 1 <;> simp [vectorQuaternionPair, pureQuaternion_mul_self, Prod.algebraMap_apply]

/-- `Cl_{0,3} → ℍ × ℍ`, `eᵢ ↦ (uᵢ, −uᵢ)` with `u = (i, j, k)`: `ρ` and `ρ ∘ α`, `α` the grade
involution. -/
def cliffordThreeQuaternionHom : EuclideanCliffordAlgebra 3 →ₐ[ℝ] Quaternion ℝ × Quaternion ℝ :=
  quaternionCornerHom.prod (quaternionCornerHom.comp involute)

/-- The first factor of `Cl_{0,3} ≅ ℍ × ℍ` (`cliffordThreeQuaternionHom`) is `ρ`. -/
theorem fst_cliffordThreeQuaternionHom (x : EuclideanCliffordAlgebra 3) :
    (cliffordThreeQuaternionHom x).1 = quaternionCornerHom x := rfl

/-- The second factor of `Cl_{0,3} ≅ ℍ × ℍ` (`cliffordThreeQuaternionHom`) is `ρ ∘ α`, `α` the
grade involution. -/
theorem snd_cliffordThreeQuaternionHom (x : EuclideanCliffordAlgebra 3) :
    (cliffordThreeQuaternionHom x).2 = quaternionCornerHom (involute x) := rfl

theorem cliffordThreeQuaternionHom_ι (v : Fin 3 → ℝ) :
    cliffordThreeQuaternionHom (ι (euclideanQuadraticForm 3) v) =
      (pureQuaternion v, -pureQuaternion v) := by
  ext : 1
  · exact quaternionCornerHom_ι_eq_pureQuaternion v
  · rw [snd_cliffordThreeQuaternionHom, involute_ι, map_neg,
      quaternionCornerHom_ι_eq_pureQuaternion]

local notation "ι₃" => ι (euclideanQuadraticForm 3)
local notation "𝔢" i:max => ι (euclideanQuadraticForm 3) (Pi.single (M := fun _ : Fin 3 => ℝ) i 1)

/-- The pseudoscalar `e₁₂₃ = e₁ e₂ e₃` goes to `(−1, 1)`. -/
theorem cliffordThreeQuaternionHom_e123 :
    cliffordThreeQuaternionHom (𝔢 0 * 𝔢 1 * 𝔢 2) = (-1, 1) := by
  simp only [map_mul, cliffordThreeQuaternionHom_ι]
  ext <;> simp [pureQuaternion]

theorem cliffordThreeQuaternionHom_surjective : Function.Surjective cliffordThreeQuaternionHom := by
  rintro ⟨a, b⟩
  set e := 𝔢 0 * 𝔢 1 * 𝔢 2
  have he : cliffordThreeQuaternionHom e = (-1, 1) := cliffordThreeQuaternionHom_e123
  refine ⟨(algebraMap ℝ _ a.re + a.imI • 𝔢 0 + a.imJ • 𝔢 1 + a.imK • 𝔢 2) *
      ((2⁻¹ : ℝ) • (1 - e)) +
    (algebraMap ℝ _ b.re - b.imI • 𝔢 0 - b.imJ • 𝔢 1 - b.imK • 𝔢 2) * ((2⁻¹ : ℝ) • (1 + e)), ?_⟩
  simp only [map_add, map_sub, map_mul, map_smul, AlgHom.commutes, map_one, he,
    cliffordThreeQuaternionHom_ι]
  ext <;> simp [pureQuaternion, Prod.algebraMap_apply] <;> ring

/-- **`Cl_{0,3} ≅ ℍ × ℍ`**, `eᵢ ↦ (uᵢ, −uᵢ)`: onto, hence bijective, both having dimension `8`. -/
def cliffordThreeQuaternionEquiv : EuclideanCliffordAlgebra 3 ≃ₐ[ℝ] Quaternion ℝ × Quaternion ℝ :=
  AlgEquiv.ofBijective cliffordThreeQuaternionHom (by
    refine ⟨?_, cliffordThreeQuaternionHom_surjective⟩
    have hd : Module.finrank ℝ (EuclideanCliffordAlgebra 3) =
        Module.finrank ℝ (Quaternion ℝ × Quaternion ℝ) := by
      rw [finrank_euclideanCliffordAlgebra, Module.finrank_prod, Quaternion.finrank_eq_four]
      norm_num
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd
      (f := cliffordThreeQuaternionHom.toLinearMap)).mpr cliffordThreeQuaternionHom_surjective)

theorem cliffordThreeQuaternionHom_injective : Function.Injective cliffordThreeQuaternionHom :=
  cliffordThreeQuaternionEquiv.injective

open Matrix

/-- **The outer product of two vectors is dual to the cross product** [DSS92, 0.4.3.2, (4.8), p. 23]:
`x ∧ y = ½(xy − yx) = −(x × y) e₁₂₃`. -/
theorem ι_wedge_ι_three (x y : Fin 3 → ℝ) :
    (2⁻¹ : ℝ) • (ι₃ x * ι₃ y - ι₃ y * ι₃ x) = -(ι₃ (crossProduct x y) * (𝔢 0 * 𝔢 1 * 𝔢 2)) := by
  apply cliffordThreeQuaternionHom_injective
  simp only [map_smul, map_sub, map_neg, map_mul, cliffordThreeQuaternionHom_ι]
  ext <;> simp [pureQuaternion, cross_apply] <;> ring

/-- **The inner product of a vector and a bivector** [DSS92, 0.4.3.2, (4.14), p. 24]:
`x · (y ∧ z) = ½(x X − X x) = x × (y × z)`, `X = ½(yz − zy)`. -/
theorem ι_dot_wedge_three (x y z : Fin 3 → ℝ) :
    (2⁻¹ : ℝ) • (ι₃ x * ((2⁻¹ : ℝ) • (ι₃ y * ι₃ z - ι₃ z * ι₃ y)) -
      (2⁻¹ : ℝ) • (ι₃ y * ι₃ z - ι₃ z * ι₃ y) * ι₃ x) = ι₃ (crossProduct x (crossProduct y z)) := by
  apply cliffordThreeQuaternionHom_injective
  simp only [map_smul, map_sub, map_mul, cliffordThreeQuaternionHom_ι]
  ext <;> simp [pureQuaternion, cross_apply] <;> ring

/-- **The outer product of a vector and a bivector** [DSS92, 0.4.3.2, (4.13), p. 24]:
`x ∧ (y ∧ z) = ½(x X + X x) = ⟨x, y × z⟩ e₁₂₃`, the oriented volume. -/
theorem ι_wedge_wedge_three (x y z : Fin 3 → ℝ) :
    (2⁻¹ : ℝ) • (ι₃ x * ((2⁻¹ : ℝ) • (ι₃ y * ι₃ z - ι₃ z * ι₃ y)) +
      (2⁻¹ : ℝ) • (ι₃ y * ι₃ z - ι₃ z * ι₃ y) * ι₃ x) =
      (x ⬝ᵥ (crossProduct y z)) • (𝔢 0 * 𝔢 1 * 𝔢 2) := by
  apply cliffordThreeQuaternionHom_injective
  simp only [map_smul, map_add, map_sub, map_mul, cliffordThreeQuaternionHom_ι]
  ext <;> simp [pureQuaternion, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- **The trivector part of a product of three vectors** [DSS92, 0.4.3.2, p. 25]:
`[xyz]₃ = ½(xyz − zyx) = x ∧ y ∧ z = ⟨x, y × z⟩ e₁₂₃`. -/
theorem ι_mul_ι_mul_ι_trivector_three (x y z : Fin 3 → ℝ) :
    (2⁻¹ : ℝ) • (ι₃ x * ι₃ y * ι₃ z - ι₃ z * ι₃ y * ι₃ x) =
      (x ⬝ᵥ (crossProduct y z)) • (𝔢 0 * 𝔢 1 * 𝔢 2) := by
  apply cliffordThreeQuaternionHom_injective
  simp only [map_smul, map_sub, map_mul, cliffordThreeQuaternionHom_ι]
  ext <;> simp [pureQuaternion, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- `e₁₂₃² = 1` in `Cl_{0,3}`. -/
theorem e123_mul_self_three : (𝔢 0 * 𝔢 1 * 𝔢 2) * (𝔢 0 * 𝔢 1 * 𝔢 2) = 1 := by
  apply cliffordThreeQuaternionHom_injective
  simp only [map_mul, map_one, cliffordThreeQuaternionHom_ι]
  ext <;> simp [pureQuaternion]

/-- **`ā a ∈ ℝ⁺` is not necessary for invertibility** [DSS92, 0.4.3.1, p. 21]: `a = 2 + e₁₂₃` has
inverse `(2 − e₁₂₃)/3`, while `a ā = 5 + 4 e₁₂₃`. -/
theorem two_add_e123_three :
    (algebraMap ℝ _ 2 + 𝔢 0 * 𝔢 1 * 𝔢 2) * ((3⁻¹ : ℝ) • (algebraMap ℝ _ 2 - 𝔢 0 * 𝔢 1 * 𝔢 2)) = 1 ∧
      (algebraMap ℝ _ 2 + 𝔢 0 * 𝔢 1 * 𝔢 2) * star (algebraMap ℝ _ 2 + 𝔢 0 * 𝔢 1 * 𝔢 2) =
        algebraMap ℝ _ 5 + (4 : ℝ) • (𝔢 0 * 𝔢 1 * 𝔢 2) := by
  have hstar : star (𝔢 0 * 𝔢 1 * 𝔢 2) = 𝔢 0 * 𝔢 1 * 𝔢 2 := by
    apply cliffordThreeQuaternionHom_injective
    simp only [star_mul, CliffordAlgebra.star_def, involute_ι, map_neg, reverse_ι, map_mul,
      cliffordThreeQuaternionHom_ι, neg_mul, mul_neg, neg_neg]
    ext <;> simp [pureQuaternion]
  constructor
  · apply cliffordThreeQuaternionHom_injective
    simp only [map_mul, map_smul, map_add, map_sub, map_one, AlgHom.commutes, cliffordThreeQuaternionHom_ι]
    ext <;> simp [pureQuaternion, Prod.algebraMap_apply] <;> norm_num
  · rw [star_add, CliffordAlgebra.star_algebraMap, hstar]
    apply cliffordThreeQuaternionHom_injective
    simp only [map_mul, map_smul, map_add, AlgHom.commutes, cliffordThreeQuaternionHom_ι]
    ext <;> simp [pureQuaternion, Prod.algebraMap_apply] <;> norm_num

/-! ### [DSS92, 0.4.3.3, Proposition 1]: projections onto a plane, in every dimension -/

section Projection

variable {n : ℕ}

local notation "ιₙ" => ι (euclideanQuadraticForm n)

/-- The bivector `y ∧ z = ½(yz − zy)`. -/
def wedgeBivector (y z : Fin n → ℝ) : EuclideanCliffordAlgebra n :=
  (2⁻¹ : ℝ) • (ιₙ y * ιₙ z - ιₙ z * ιₙ y)

/-- A vector `y` anticommutes with `y ∧ z`. -/
theorem ι_mul_wedgeBivector_left (y z : Fin n → ℝ) :
    ιₙ y * wedgeBivector y z = -(wedgeBivector y z * ιₙ y) := by
  have hy := ι_sq_scalar (euclideanQuadraticForm n) y
  have cy := Algebra.commutes (euclideanQuadraticForm n y) (ιₙ z)
  rw [wedgeBivector, mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  rw [eq_neg_iff_add_eq_zero]
  calc ιₙ y * (ιₙ y * ιₙ z - ιₙ z * ιₙ y) + (ιₙ y * ιₙ z - ιₙ z * ιₙ y) * ιₙ y
      = ιₙ y * ιₙ y * ιₙ z - ιₙ z * (ιₙ y * ιₙ y) := by noncomm_ring
    _ = 0 := by rw [hy, cy, sub_self]

/-- A vector `z` anticommutes with `y ∧ z`. -/
theorem ι_mul_wedgeBivector_right (y z : Fin n → ℝ) :
    ιₙ z * wedgeBivector y z = -(wedgeBivector y z * ιₙ z) := by
  have hz := ι_sq_scalar (euclideanQuadraticForm n) z
  have cz := Algebra.commutes (euclideanQuadraticForm n z) (ιₙ y)
  rw [wedgeBivector, mul_smul_comm, smul_mul_assoc, ← smul_neg]
  congr 1
  rw [eq_neg_iff_add_eq_zero]
  calc ιₙ z * (ιₙ y * ιₙ z - ιₙ z * ιₙ y) + (ιₙ y * ιₙ z - ιₙ z * ιₙ y) * ιₙ z
      = ιₙ y * (ιₙ z * ιₙ z) - ιₙ z * ιₙ z * ιₙ y := by noncomm_ring
    _ = 0 := by rw [hz, cz, sub_self]

/-- A vector of the plane anticommutes with its bivector. -/
theorem ι_mul_wedgeBivector_of_mem_span (y z : Fin n → ℝ) (a b : ℝ) :
    ιₙ (a • y + b • z) * wedgeBivector y z = -(wedgeBivector y z * ιₙ (a • y + b • z)) := by
  rw [map_add, map_smul, map_smul, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, ι_mul_wedgeBivector_left, ι_mul_wedgeBivector_right]
  module

/-- A vector orthogonal to the plane commutes with its bivector. -/
theorem ι_mul_wedgeBivector_of_orthogonal {x y z : Fin n → ℝ} (hy : x ⬝ᵥ y = 0) (hz : x ⬝ᵥ z = 0) :
    ιₙ x * wedgeBivector y z = wedgeBivector y z * ιₙ x := by
  have ay : ιₙ x * ιₙ y = -(ιₙ y * ιₙ x) := by
    rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_ι_mul_ι, hy, mul_zero, map_zero]
  have az : ιₙ x * ιₙ z = -(ιₙ z * ιₙ x) := by
    rw [eq_neg_iff_add_eq_zero, ι_mul_ι_add_ι_mul_ι, hz, mul_zero, map_zero]
  simp only [wedgeBivector, mul_smul_comm, smul_mul_assoc]
  congr 1
  calc ιₙ x * (ιₙ y * ιₙ z - ιₙ z * ιₙ y)
      = ιₙ x * ιₙ y * ιₙ z - ιₙ x * ιₙ z * ιₙ y := by noncomm_ring
    _ = ιₙ y * ιₙ z * ιₙ x - ιₙ z * ιₙ y * ιₙ x := by
      rw [ay, az, neg_mul, neg_mul, mul_assoc, az, mul_assoc (ιₙ z), ay]
      noncomm_ring
    _ = (ιₙ y * ιₙ z - ιₙ z * ιₙ y) * ιₙ x := by noncomm_ring

/-- **The inner and outer products with a plane bivector split a vector** [DSS92, 0.4.3.3,
Proposition 1, p. 25]: for `x = x_∥ + x_⊥` with `x_∥ = a y + b z` and `x_⊥ ⊥ y, z`,
`x · X = ½(xX − Xx) = x_∥ X` and `x ∧ X = ½(xX + Xx) = x_⊥ X`, `X = y ∧ z`; so, `X` being
invertible, `(x · X) X⁻¹` and `(x ∧ X) X⁻¹` are the projections onto the plane and its normal. -/
theorem wedgeBivector_projections {y z w : Fin n → ℝ} (a b : ℝ) (hy : w ⬝ᵥ y = 0) (hz : w ⬝ᵥ z = 0) :
    (2⁻¹ : ℝ) • (ιₙ (a • y + b • z + w) * wedgeBivector y z -
        wedgeBivector y z * ιₙ (a • y + b • z + w)) = ιₙ (a • y + b • z) * wedgeBivector y z ∧
      (2⁻¹ : ℝ) • (ιₙ (a • y + b • z + w) * wedgeBivector y z +
        wedgeBivector y z * ιₙ (a • y + b • z + w)) = ιₙ w * wedgeBivector y z := by
  have h1 := ι_mul_wedgeBivector_of_mem_span y z a b
  have h2 := ι_mul_wedgeBivector_of_orthogonal hy hz
  rw [map_add (ιₙ) (a • y + b • z) w]
  constructor
  · rw [add_mul, mul_add, h2, h1]
    module
  · rw [add_mul, mul_add, h2, h1]
    module

/-- `(y ∧ z)² = −(|y|²|z|² − ⟨y, z⟩²)`, nonzero for independent `y`, `z`. -/
theorem wedgeBivector_mul_self (y z : Fin n → ℝ) :
    wedgeBivector y z * wedgeBivector y z =
      algebraMap ℝ _ (-((y ⬝ᵥ y) * (z ⬝ᵥ z) - (y ⬝ᵥ z) ^ 2)) := by
  have hzy : ιₙ z * ιₙ y = algebraMap ℝ _ (-2 * (y ⬝ᵥ z)) - ιₙ y * ιₙ z := by
    rw [← ι_mul_ι_add_ι_mul_ι]; abel
  have hX : wedgeBivector y z = ιₙ y * ιₙ z + algebraMap ℝ _ (y ⬝ᵥ z) := by
    rw [wedgeBivector, hzy]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    module
  have hQ : ∀ v : Fin n → ℝ, euclideanQuadraticForm n v = -(v ⬝ᵥ v) := fun v => by
    rw [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, dotProduct,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp
  have hy := ι_sq_scalar (euclideanQuadraticForm n) y
  have hz := ι_sq_scalar (euclideanQuadraticForm n) z
  rw [hQ, Algebra.algebraMap_eq_smul_one] at hy hz
  rw [Algebra.algebraMap_eq_smul_one] at hzy hX
  rw [Algebra.algebraMap_eq_smul_one, hX]
  set c := y ⬝ᵥ z
  have hPP : ιₙ y * ιₙ z * (ιₙ y * ιₙ z) = (-2 * c) • (ιₙ y * ιₙ z) - ((y ⬝ᵥ y) * (z ⬝ᵥ z)) • 1 := by
    calc ιₙ y * ιₙ z * (ιₙ y * ιₙ z) = ιₙ y * (ιₙ z * ιₙ y) * ιₙ z := by noncomm_ring
      _ = ιₙ y * ((-2 * c) • 1 - ιₙ y * ιₙ z) * ιₙ z := by rw [hzy]
      _ = (-2 * c) • (ιₙ y * ιₙ z) - (ιₙ y * ιₙ y) * (ιₙ z * ιₙ z) := by
        rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one]; noncomm_ring
      _ = _ := by rw [hy, hz, smul_mul_smul_comm, one_mul, neg_mul_neg]
  rw [add_mul, mul_add, mul_add, hPP, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    smul_mul_smul_comm, one_mul]
  module

/-- **`|xy| = |x||y|` for vectors** [DSS92, 0.4.3.1, p. 21]: `(xy)(xy)‾ = |x|²|y|²`. -/
theorem ι_mul_ι_mul_star (x y : Fin n → ℝ) :
    ιₙ x * ιₙ y * star (ιₙ x * ιₙ y) = algebraMap ℝ _ ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
  have hQ : ∀ v : Fin n → ℝ, euclideanQuadraticForm n v = -(v ⬝ᵥ v) := fun v => by
    rw [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, dotProduct,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp
  have hs : ∀ v : Fin n → ℝ, star (ιₙ v) = -ιₙ v := fun v => by
    rw [CliffordAlgebra.star_def, involute_ι, map_neg, reverse_ι]
  have hy := ι_sq_scalar (euclideanQuadraticForm n) y
  have hx := ι_sq_scalar (euclideanQuadraticForm n) x
  rw [star_mul, hs, hs, neg_mul_neg]
  calc ιₙ x * ιₙ y * (ιₙ y * ιₙ x) = ιₙ x * (ιₙ y * ιₙ y) * ιₙ x := by noncomm_ring
    _ = algebraMap ℝ _ ((x ⬝ᵥ x) * (y ⬝ᵥ y)) := by
      rw [hy, ← Algebra.commutes, mul_assoc, hx, ← map_mul, hQ, hQ]
      ring_nf

end Projection

/-- **The parallel and the orthogonal part of a vector** [BDeSSqh, §4.3]: with `w = w_∥ + w_⊥`
split along `L`, `⟨L, w⟩ = ⟨L, w_∥⟩` and `L × w = L × w_⊥`. -/
theorem dotProduct_crossProduct_projection (L w : Fin 3 → ℝ) :
    L ⬝ᵥ w = L ⬝ᵥ ((L ⬝ᵥ w / L ⬝ᵥ L) • L) ∧
      crossProduct L w = crossProduct L (w - (L ⬝ᵥ w / L ⬝ᵥ L) • L) := by
  refine ⟨?_, ?_⟩
  · rw [dotProduct_smul, smul_eq_mul]
    by_cases h : L ⬝ᵥ L = 0
    · have hL : L = 0 := dotProduct_self_eq_zero.1 h
      simp [hL]
    · field_simp
  · rw [map_sub, map_smul, cross_self, smul_zero, sub_zero]

end CliffordAnalysis
