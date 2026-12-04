/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureCentre

/-!
# The geometric algebra `ℝ_{3,0}` of space and the embedding `κ : Cl_{0,2} → ℝ⁺_{3,0}`

[BDKD06c, §§2.2, 4, 5.2] works in `ℝ₃ = ℝ_{3,0}`, `eⱼ² = 1`, with `x̲ = x + ze₃` and the
Cauchy–Riemann operator `D_x = e₃∂̲ = ∂_z + e₃e₁∂ₓ + e₃e₂∂_y`.  The library's Cauchy–Kowalewski
model works in `Cl_{0,2}` on `ℝ × ℝ²`, with `∂_{x₀} + 𝐠₁∂₁ + 𝐠₂∂₂`.  The two meet in the even
subalgebra: `(e₃eⱼ)² = −1` and `e₃e₁`, `e₃e₂` anticommute, so `𝐠ⱼ ↦ e₃eⱼ` is an algebra map.  Here:

* `spaceGen` — the generators `e₁, e₂, e₃` (`spaceGen 0`, `spaceGen 1`, `spaceGen 2`), with
  `eⱼ² = 1`, `eᵢeⱼ + eⱼeᵢ = 0`, the dimension `8` and `x̲ = xe₁ + ye₂ + ze₃` [BDKD06c, §2.2].
* `planeToSpace` — `ℝ_{2,0} ⊂ ℝ_{3,0}`, `eⱼ ↦ eⱼ`, through the isometry `planeSpaceIsometry`;
  `spaceGen_two_mul_planeVector` — `e₃x = −xe₃`.
* `spaceEven` — **`κ : Cl_{0,2} → ℝ⁺_{3,0}`, `𝐠ⱼ ↦ e₃eⱼ`**, through `CliffordAlgebra.lift`;
  `spaceEven_ι` — `κ(x) = e₃x`, so `κ(x₀ − x) = x₀ + xe₃` is the paper's `x̲e₃`;
  `spaceGen_two_mul_spaceEven` — `e₃κ(a) = κ(â)e₃`; `spaceEven_injective` — `κ` is injective,
  through `Cl_{0,2} ≅ ℍ` (`cliffordQuaternionEquiv`), a division ring.
  [DSS92, I.1.7.2]'s isomorphism `ℝ_{0,2} ≅ ℝ⁺_{3,0}` (`sigEvenEquivSwap`) goes through `e₁`, not
  the paper's `e₃`.
* `spaceCoord` — the coordinates of `ℝ_{3,0}` in the basis `e_A`, through which `ℝ_{3,0}`-valued
  functions are integrated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ### `ℝ_{3,0}` -/

/-- The generator `e_{j+1}` of `ℝ_{3,0}`. -/
def spaceGen (j : Fin 3) : SigCliffordAlgebra 3 0 := ι (sigQuadraticForm 3 0) (sigVec 3 0 j)

/-- **`eⱼ² = 1` in `ℝ₃`.** -/
theorem spaceGen_mul_self (j : Fin 3) : spaceGen j * spaceGen j = 1 := by
  rw [spaceGen, ι_sq_scalar, sigQuadraticForm_sigVec_zero, map_one]

/-- **`eᵢeⱼ + eⱼeᵢ = 0` for `i ≠ j` in `ℝ₃`.** -/
theorem spaceGen_anticommute {i j : Fin 3} (h : i ≠ j) :
    spaceGen i * spaceGen j + spaceGen j * spaceGen i = 0 :=
  ι_mul_ι_add_swap_of_isOrtho (sigVec_isOrtho h)

/-- `eⱼeᵢ = −eᵢeⱼ` for `i ≠ j`. -/
theorem spaceGen_mul_comm_of_ne {i j : Fin 3} (h : i ≠ j) :
    spaceGen j * spaceGen i = -(spaceGen i * spaceGen j) :=
  ι_mul_ι_comm_of_isOrtho (sigVec_isOrtho h.symm)

/-- **`ℝ₃` has the basis `(1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, e₁₂₃)`**: dimension `8`. -/
theorem finrank_spaceAlgebra : Module.finrank ℝ (SigCliffordAlgebra 3 0) = 8 := by
  rw [Module.finrank_eq_card_basis (sigCliffordBasis 3 0), Fintype.card_finset]
  rfl

/-- **`x̲ = x + ze₃`**: the vector of `ℝ₃` with the vector `x` of the plane. -/
theorem spaceVec_eq (x y z : ℝ) :
    ι (sigQuadraticForm 3 0) (![x, y, z], 0) = x • spaceGen 0 + y • spaceGen 1 + z • spaceGen 2 := by
  have : ((![x, y, z], 0) : (Fin 3 → ℝ) × (Fin 0 → ℝ)) =
      x • sigVec 3 0 0 + y • sigVec 3 0 1 + z • sigVec 3 0 2 := by
    rw [sigVec_zero, sigVec_zero, sigVec_zero]
    refine Prod.ext (funext fun k => ?_) (Subsingleton.elim _ _)
    fin_cases k <;> simp
  rw [this, map_add, map_add, map_smul, map_smul, map_smul, spaceGen, spaceGen, spaceGen]

/-- The coordinates of `ℝ_{3,0}` in the basis `e_A`. -/
def spaceCoord : SigCliffordAlgebra 3 0 ≃ₗ[ℝ] (Finset (Fin 3) → ℝ) :=
  (sigCliffordBasis 3 0).equivFun

instance : Nontrivial (SigCliffordAlgebra 3 0) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_spaceAlgebra]; norm_num)

/-! ### `ℝ_{2,0} ⊂ ℝ_{3,0}` -/

/-- The plane in space, `(x, y) ↦ (x, y, 0)`. -/
def planeSpaceLinear : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  (LinearMap.proj 0).smulRight (Pi.single 0 1) + (LinearMap.proj 1).smulRight (Pi.single 1 1)

theorem planeSpaceLinear_apply (x : Fin 2 → ℝ) :
    planeSpaceLinear x = ![x 0, x 1, 0] := by
  funext k
  fin_cases k <;> simp [planeSpaceLinear]

/-- `ℝ^{2,0} ⊂ ℝ^{3,0}` is an isometry. -/
def planeSpaceIsometry : (sigQuadraticForm 2 0) →qᵢ (sigQuadraticForm 3 0) where
  toLinearMap := LinearMap.prodMap planeSpaceLinear 0
  map_app' v := by
    rw [sigQuadraticForm_apply, sigQuadraticForm_apply]
    change ∑ i, planeSpaceLinear v.1 i * planeSpaceLinear v.1 i - _ = _
    simp [planeSpaceLinear_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- **`ℝ_{2,0} ⊂ ℝ_{3,0}`**, `eⱼ ↦ eⱼ`. -/
def planeToSpace : SigCliffordAlgebra 2 0 →ₐ[ℝ] SigCliffordAlgebra 3 0 :=
  CliffordAlgebra.map planeSpaceIsometry

theorem planeToSpace_ι (v : (Fin 2 → ℝ) × (Fin 0 → ℝ)) :
    planeToSpace (ι (sigQuadraticForm 2 0) v) = v.1 0 • spaceGen 0 + v.1 1 • spaceGen 1 := by
  rw [planeToSpace, map_apply_ι]
  change ι (sigQuadraticForm 3 0) (planeSpaceLinear v.1, 0) = _
  rw [planeSpaceLinear_apply, show ((![v.1 0, v.1 1, 0], 0) : (Fin 3 → ℝ) × (Fin 0 → ℝ)) =
    (![v.1 0, v.1 1, 0], 0) from rfl, spaceVec_eq, zero_smul, add_zero]

theorem planeToSpace_gen (j : Fin 2) :
    planeToSpace (ι (sigQuadraticForm 2 0) (sigVec 2 0 j)) = spaceGen (Fin.castSucc j) := by
  rw [planeToSpace_ι]
  fin_cases j <;> simp [sigVec, finAppendLinearEquiv]

/-- `e₃` anticommutes with the vectors of the plane. -/
theorem spaceGen_two_mul_planeVector (x : Fin 2 → ℝ) :
    spaceGen 2 * (x 0 • spaceGen 0 + x 1 • spaceGen 1) =
      -((x 0 • spaceGen 0 + x 1 • spaceGen 1) * spaceGen 2) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, neg_add, ← smul_neg,
    spaceGen_mul_comm_of_ne (show (0 : Fin 3) ≠ 2 by decide),
    spaceGen_mul_comm_of_ne (show (1 : Fin 3) ≠ 2 by decide)]

/-- The square of a vector of the plane in `ℝ_{3,0}`: `x² = |x|²`. -/
theorem planeVector_mul_self (x : Fin 2 → ℝ) :
    (x 0 • spaceGen 0 + x 1 • spaceGen 1) * (x 0 • spaceGen 0 + x 1 • spaceGen 1) =
      algebraMap ℝ _ (x 0 * x 0 + x 1 * x 1) := by
  have h := planeToSpace_ι (x, 0)
  rw [← h, ← map_mul, ι_sq_scalar, AlgHom.commutes, sigQuadraticForm_apply]
  simp [Fin.sum_univ_two]

/-! ### `κ : Cl_{0,2} → ℝ⁺_{3,0}`, `𝐠ⱼ ↦ e₃eⱼ` -/

/-- `x ↦ e₃x`, `x = x₁e₁ + x₂e₂`. -/
def spaceEvenLinear : (Fin 2 → ℝ) →ₗ[ℝ] SigCliffordAlgebra 3 0 :=
  LinearMap.mulLeft ℝ (spaceGen 2) ∘ₗ ((LinearMap.proj 0).smulRight (spaceGen 0) +
    (LinearMap.proj 1).smulRight (spaceGen 1))

theorem spaceEvenLinear_apply (x : Fin 2 → ℝ) :
    spaceEvenLinear x = spaceGen 2 * (x 0 • spaceGen 0 + x 1 • spaceGen 1) := rfl

theorem spaceEvenLinear_mul_self (x : Fin 2 → ℝ) :
    spaceEvenLinear x * spaceEvenLinear x = algebraMap ℝ _ (euclideanQuadraticForm 2 x) := by
  rw [spaceEvenLinear_apply, mul_assoc, ← mul_assoc _ (spaceGen 2), ← neg_neg (_ * spaceGen 2),
    ← spaceGen_two_mul_planeVector, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, spaceGen_mul_self,
    one_mul, planeVector_mul_self, ← map_neg, euclideanQuadraticForm_eq_neg_sum_mul,
    Fin.sum_univ_two]

/-- **The embedding `κ : Cl_{0,2} → ℝ⁺_{3,0}`, `𝐠ⱼ ↦ e₃eⱼ`** (`(e₃eⱼ)² = −1`). -/
def spaceEven : EuclideanCliffordAlgebra 2 →ₐ[ℝ] SigCliffordAlgebra 3 0 :=
  lift (euclideanQuadraticForm 2) ⟨spaceEvenLinear, spaceEvenLinear_mul_self⟩

/-- **`κ(x) = e₃x`.** -/
theorem spaceEven_ι (x : Fin 2 → ℝ) :
    spaceEven (ι (euclideanQuadraticForm 2) x) = spaceGen 2 * (x 0 • spaceGen 0 + x 1 • spaceGen 1) :=
  lift_ι_apply _ _ _

/-- **`κ(x) = −xe₃`**: the vector `x` of `Cl_{0,2}` is the bivector `−xe₃` of `ℝ_{3,0}`. -/
theorem spaceEven_ι' (x : Fin 2 → ℝ) :
    spaceEven (ι (euclideanQuadraticForm 2) x) = -((x 0 • spaceGen 0 + x 1 • spaceGen 1) * spaceGen 2) := by
  rw [spaceEven_ι, spaceGen_two_mul_planeVector]

theorem spaceEven_gen (j : Fin 2) :
    spaceEven (ι (euclideanQuadraticForm 2) (standardBasisVector j)) =
      spaceGen 2 * spaceGen (Fin.castSucc j) := by
  rw [spaceEven_ι]
  fin_cases j <;> simp [standardBasisVector]

/-- **`e₃κ(a) = κ(â)e₃`.** -/
theorem spaceGen_two_mul_spaceEven (a : EuclideanCliffordAlgebra 2) :
    spaceGen 2 * spaceEven a = spaceEven (involute a) * spaceGen 2 := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι v =>
      have hw : (v 0 • spaceGen 0 + v 1 • spaceGen 1) * spaceGen 2 =
          -(spaceGen 2 * (v 0 • spaceGen 0 + v 1 • spaceGen 1)) := by
        rw [spaceGen_two_mul_planeVector, neg_neg]
      rw [involute_ι, map_neg, spaceEven_ι, ← mul_assoc, spaceGen_mul_self, one_mul, neg_mul,
        mul_assoc, hw, mul_neg, neg_neg, ← mul_assoc, spaceGen_mul_self, one_mul]
  | mul a b ha hb => rw [map_mul, map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, mul_add, ha, hb, add_mul]

/-- **`κ` is injective**: `Cl_{0,2} ≅ ℍ` is a division ring. -/
theorem spaceEven_injective : Function.Injective spaceEven := by
  have h : Function.Injective ((spaceEven.comp cliffordQuaternionEquiv.symm.toAlgHom :
      Quaternion ℝ →ₐ[ℝ] SigCliffordAlgebra 3 0) : Quaternion ℝ →+* SigCliffordAlgebra 3 0) :=
    RingHom.injective _
  intro a b hab
  have := @h (cliffordQuaternionEquiv a) (cliffordQuaternionEquiv b) (by simpa using hab)
  exact cliffordQuaternionEquiv.injective this

end CliffordAnalysis
