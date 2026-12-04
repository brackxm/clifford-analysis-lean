/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The transformation laws of tensors

[BDeSS06f, §2.1]: under a change of co-ordinates `x ↦ x̃` the components of a tensor transform
with the Jacobian matrix `J = (∂x̃ʲ/∂xᵏ)` at a point and its inverse `J⁻¹ = (∂xᵏ/∂x̃ʲ)`. Here
`J` is any invertible real matrix:

* `contravariantTransform J A = J A` — **`Ãʲ = ∑ₖ (∂x̃ʲ/∂xᵏ) Aᵏ`**; `covariantTransform J A` —
  **`Ãⱼ = ∑ₖ (∂xᵏ/∂x̃ʲ) Aₖ`**;
* `jacobian φ x` and `fderiv_eq_contravariantTransform` — **the differentials are contravariant**
  (the chain rule); `jacobian_vecMul`, `vecMul_eq_contravariantTransform` — for `x̃ = xA` the
  co-ordinates are contravariant;
* `contravariantTransform₂`, `mixedTransform₂`, `covariantTransform₂` — the laws of rank 2, and the
  outer products (`vecMulVec_contravariant`, …) obey them;
* `mixedTransform₂_one` — **the Kronecker delta is a mixed tensor**; `mixedTransform₂_transpose`
  — so is the transformation matrix;
* `trace_mixedTransform₂`, `contraction_mixedTransform₃` — **contraction lowers the rank by 2**;
  `covariantTransform_dotProduct` — **the inner tensorial product is a scalar**;
  `sum_contravariant_smul_covariant` — `αʲeⱼ` is invariant (a tensor of rank `0`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ClassicalAnalysis

variable {N : ℕ}

/-! ## Vectors -/

/-- **A contravariant vector** transforms by `Ãʲ = ∑ₖ (∂x̃ʲ/∂xᵏ) Aᵏ`, `J j k = ∂x̃ʲ/∂xᵏ`. -/
def contravariantTransform (J : Matrix (Fin N) (Fin N) ℝ) (A : Fin N → ℝ) : Fin N → ℝ :=
  fun j => ∑ k, J j k * A k

/-- **A covariant vector** transforms by `Ãⱼ = ∑ₖ (∂xᵏ/∂x̃ʲ) Aₖ`, `J⁻¹ k j = ∂xᵏ/∂x̃ʲ`. -/
def covariantTransform (J : Matrix (Fin N) (Fin N) ℝ) (A : Fin N → ℝ) : Fin N → ℝ :=
  fun j => ∑ k, J⁻¹ k j * A k

theorem contravariantTransform_eq_mulVec (J : Matrix (Fin N) (Fin N) ℝ) (A : Fin N → ℝ) :
    contravariantTransform J A = J *ᵥ A := rfl

theorem covariantTransform_eq_vecMul (J : Matrix (Fin N) (Fin N) ℝ) (A : Fin N → ℝ) :
    covariantTransform J A = A ᵥ* J⁻¹ := by
  funext j
  simp [covariantTransform, vecMul, dotProduct, mul_comm]

/-- The Jacobian matrix `(∂φʲ/∂xᵏ)` of `φ` at `x`. -/
def jacobian (φ : (Fin N → ℝ) → Fin N → ℝ) (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k => fderiv ℝ φ x (Pi.single k 1) j

/-- **The differentials are contravariant**: `dx̃ʲ = ∑ₖ (∂x̃ʲ/∂xᵏ) dxᵏ` (the chain rule). -/
theorem fderiv_eq_contravariantTransform (φ : (Fin N → ℝ) → Fin N → ℝ) (x v : Fin N → ℝ) :
    fderiv ℝ φ x v = contravariantTransform (jacobian φ x) v := by
  funext j
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : Fin N → ℝ) by
    ext i; simp [Pi.single_apply]]
  simp [contravariantTransform, jacobian, map_sum, mul_comm]

/-- For `x̃ = xA`, `x̃ʲ = ∑ₖ xᵏ aₖʲ`, the Jacobian is `∂x̃ʲ/∂xᵏ = aₖʲ`. -/
theorem jacobian_vecMul (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    jacobian (fun y => y ᵥ* A) x = Aᵀ := by
  have h : (fun y : Fin N → ℝ => y ᵥ* A) =
      ⇑(LinearMap.toContinuousLinearMap (Matrix.vecMulLinear A)) := rfl
  funext j k
  rw [jacobian, h, ContinuousLinearMap.fderiv]
  simp [vecMul, dotProduct, Pi.single_apply]

/-- **For `x̃ = xA` the co-ordinates are contravariant**: `x̃ʲ = ∑ₖ (∂x̃ʲ/∂xᵏ) xᵏ`. -/
theorem vecMul_eq_contravariantTransform (A : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) :
    x ᵥ* A = contravariantTransform (jacobian (fun y => y ᵥ* A) x) x := by
  rw [jacobian_vecMul]
  funext j
  simp [contravariantTransform, vecMul, dotProduct, mul_comm]

/-! ## Tensors of rank 2 -/

/-- The law of a contravariant tensor of rank 2: `C̃ʲᵏ = ∑ᵢ∑ₗ (∂x̃ʲ/∂xⁱ)(∂x̃ᵏ/∂xˡ) Cⁱˡ`. -/
def contravariantTransform₂ (J C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k => ∑ i, ∑ l, J j i * J k l * C i l

/-- The law of a mixed tensor of rank 2: `C̃ⱼᵏ = ∑ᵢ∑ₗ (∂xⁱ/∂x̃ʲ)(∂x̃ᵏ/∂xˡ) Cᵢˡ`, `C i l = Cᵢˡ`. -/
def mixedTransform₂ (J C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k => ∑ i, ∑ l, J⁻¹ i j * J k l * C i l

/-- The law of a covariant tensor of rank 2: `C̃ⱼₖ = ∑ᵢ∑ₗ (∂xⁱ/∂x̃ʲ)(∂xˡ/∂x̃ᵏ) Cᵢₗ`. -/
def covariantTransform₂ (J C : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun j k => ∑ i, ∑ l, J⁻¹ i j * J⁻¹ l k * C i l

theorem mixedTransform₂_eq (J C : Matrix (Fin N) (Fin N) ℝ) :
    mixedTransform₂ J C = (J⁻¹)ᵀ * C * Jᵀ := by
  funext j k
  simp only [mixedTransform₂, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

/-- **The outer product of two contravariant vectors** is a contravariant tensor of rank 2. -/
theorem vecMulVec_contravariant (J : Matrix (Fin N) (Fin N) ℝ) (A B : Fin N → ℝ) :
    vecMulVec (contravariantTransform J A) (contravariantTransform J B) =
      contravariantTransform₂ J (vecMulVec A B) := by
  funext j k
  simp only [vecMulVec_apply, contravariantTransform, contravariantTransform₂, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- **The outer product of a covariant and a contravariant vector** is a mixed tensor. -/
theorem vecMulVec_mixed (J : Matrix (Fin N) (Fin N) ℝ) (A B : Fin N → ℝ) :
    vecMulVec (covariantTransform J A) (contravariantTransform J B) =
      mixedTransform₂ J (vecMulVec A B) := by
  funext j k
  simp only [vecMulVec_apply, contravariantTransform, covariantTransform, mixedTransform₂,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- **The outer product of two covariant vectors** is a covariant tensor of rank 2. -/
theorem vecMulVec_covariant (J : Matrix (Fin N) (Fin N) ℝ) (A B : Fin N → ℝ) :
    vecMulVec (covariantTransform J A) (covariantTransform J B) =
      covariantTransform₂ J (vecMulVec A B) := by
  funext j k
  simp only [vecMulVec_apply, covariantTransform, covariantTransform₂, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring

/-- **The Kronecker delta is a mixed tensor of rank 2**: its components are `δⱼᵏ` in every
co-ordinate system. -/
theorem mixedTransform₂_one {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det) :
    mixedTransform₂ J 1 = 1 := by
  rw [mixedTransform₂_eq, Matrix.mul_one, ← transpose_mul, mul_nonsing_inv _ hJ, transpose_one]

/-- **The transformation matrix `aₖʲ = ∂x̃ʲ/∂xᵏ` is a mixed tensor of rank 2**: `Cₖʲ = aₖʲ`,
i.e. `C = Jᵀ`, has the same components after the transformation. -/
theorem mixedTransform₂_transpose {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det) :
    mixedTransform₂ J Jᵀ = Jᵀ := by
  rw [mixedTransform₂_eq, ← transpose_mul, ← transpose_mul, mul_nonsing_inv _ hJ,
    Matrix.mul_one]

/-! ## Contraction and the inner product -/

/-- **The contraction of a mixed tensor of rank 2 is a scalar**: `∑ⱼ C̃ⱼʲ = ∑ⱼ Cⱼʲ`. -/
theorem trace_mixedTransform₂ {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det)
    (C : Matrix (Fin N) (Fin N) ℝ) : ∑ j, mixedTransform₂ J C j j = ∑ j, C j j := by
  have h := congrArg Matrix.trace (mixedTransform₂_eq J C)
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← transpose_mul,
    nonsing_inv_mul _ hJ, transpose_one, Matrix.mul_one] at h
  simpa [Matrix.trace] using h

/-- The law of a mixed tensor of rank 3 `Cᵢʲᵏ`:
`C̃ᵢʲᵏ = ∑ₐ∑_b∑_c (∂xᵃ/∂x̃ⁱ)(∂x̃ʲ/∂xᵇ)(∂x̃ᵏ/∂xᶜ) Cₐᵇᶜ`. -/
def mixedTransform₃ (J : Matrix (Fin N) (Fin N) ℝ) (C : Fin N → Fin N → Fin N → ℝ) :
    Fin N → Fin N → Fin N → ℝ :=
  fun i j k => ∑ a, ∑ b, ∑ c, J⁻¹ a i * J j b * J k c * C a b c

/-- **The contraction `Dᵏ = ∑ⱼ Cⱼʲᵏ` of a mixed tensor of rank 3 is a contravariant vector.** -/
theorem contraction_mixedTransform₃ {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det)
    (C : Fin N → Fin N → Fin N → ℝ) :
    (fun k => ∑ j, mixedTransform₃ J C j j k) =
      contravariantTransform J (fun k => ∑ j, C j j k) := by
  funext k
  have hδ : ∀ a b, ∑ j, J⁻¹ a j * J j b = if a = b then 1 else 0 := fun a b => by
    have := congrFun (congrFun (nonsing_inv_mul J hJ) a) b
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  calc ∑ j, mixedTransform₃ J C j j k
      = ∑ a, ∑ b, ∑ c, (∑ j, J⁻¹ a j * J j b) * (J k c * C a b c) := by
        simp only [mixedTransform₃, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ a, ∑ c, J k c * C a a c := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a (fun b _ hb => by simp [hδ, Ne.symm hb]) (by simp)]
        simp [hδ]
    _ = contravariantTransform J (fun k => ∑ j, C j j k) k := by
        simp only [contravariantTransform, Finset.mul_sum]
        rw [Finset.sum_comm]

/-- **The inner tensorial product of a covariant and a contravariant vector is a scalar**:
`∑ⱼ ÃⱼB̃ʲ = ∑ⱼ AⱼBʲ`. -/
theorem covariantTransform_dotProduct {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det)
    (A B : Fin N → ℝ) :
    covariantTransform J A ⬝ᵥ contravariantTransform J B = A ⬝ᵥ B := by
  rw [covariantTransform_eq_vecMul, contravariantTransform_eq_mulVec, ← dotProduct_mulVec,
    mulVec_mulVec, nonsing_inv_mul _ hJ, one_mulVec]

/-- **A Clifford vector `αʲeⱼ` is a tensor of rank `0`**: with `α` contravariant and the basis
`(eⱼ)` covariant, `∑ⱼ α̃ʲẽⱼ = ∑ⱼ αʲeⱼ`, in any real vector space. -/
theorem sum_contravariant_smul_covariant {M : Type*} [AddCommGroup M] [Module ℝ M]
    {J : Matrix (Fin N) (Fin N) ℝ} (hJ : IsUnit J.det) (α : Fin N → ℝ) (e : Fin N → M) :
    ∑ j, contravariantTransform J α j • ∑ k, J⁻¹ k j • e k = ∑ j, α j • e j := by
  have hδ : ∀ a b, ∑ j, J⁻¹ b j * J j a = if b = a then 1 else 0 := fun a b => by
    have := congrFun (congrFun (nonsing_inv_mul J hJ) b) a
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  simp only [contravariantTransform, Finset.smul_sum, smul_smul, Finset.sum_mul]
  calc ∑ j, ∑ k, (∑ i, J j i * α i * J⁻¹ k j) • e k
      = ∑ k, ∑ i, (∑ j, J⁻¹ k j * J j i) • (α i • e k) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Finset.sum_smul, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul, Finset.sum_smul]
        exact Finset.sum_congr rfl fun j _ => by ring_nf
    _ = ∑ j, α j • e j := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [hδ]

/-- **The reciprocal tensor** `gʲᵏ = Gʲᵏ/det(g)`, `Gʲᵏ` the cofactors (the adjugate), with
`gʲˡgₗₖ = δʲₖ`. -/
theorem inv_eq_adjugate_and_inv_mul {G : Matrix (Fin N) (Fin N) ℝ} (hG : IsUnit G.det) :
    G⁻¹ = (G.det)⁻¹ • G.adjugate ∧ G⁻¹ * G = 1 :=
  ⟨by rw [inv_def, Ring.inverse_eq_inv'], nonsing_inv_mul _ hG⟩

end ClassicalAnalysis
