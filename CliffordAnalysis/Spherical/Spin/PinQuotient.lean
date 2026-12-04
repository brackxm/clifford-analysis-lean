/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Spin.PinSurjective

/-!
# `Pin(n)/{±1} ≅ O(n)` and `Spin(n)/{±1} ≅ SO(n)` as groups

[DSS92, I.1.10.2, p. 73]: the exact sequences `1 → ℤ₂ → Pin(n) → O(n) → 1` and
`1 → ℤ₂ → Spin(n) → SO(n) → 1`, as isomorphisms of groups (`pinQuotientEquiv`, `spinQuotientEquiv`).

The twisted action composes in reverse in the row convention, `A_{st} = A_t A_s`
(`pinMatrix_mul`, `pinOrthogonal_mul`), so `s ↦ A_s⁻¹` is a homomorphism (`pinHom`, `spinHom`). It is
onto `O(n)` (`pinHom_surjective`, from `exists_pinOrthogonal_eq`), its restriction to `Spin(n)` has
image the matrices of determinant `1` (`mem_range_spinHom`), and both kernels are `{±1}`
(`mem_ker_pinHom`, `mem_ker_spinHom`), from `Spherical/Spin/PinSurjective.lean` and
`Spherical/Spin/SpinKernel.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- The twisted action is an anti-homomorphism: `A_{st} = A_t A_s` in the row convention. -/
theorem pinMatrix_mul (s t : pinGroup (euclideanQuadraticForm n)) :
    pinMatrix (s * t) = matrixMul (pinMatrix t) (pinMatrix s) := by
  classical
  funext j
  refine row_eq_of_sum_eq (B := matrixMul (pinMatrix t) (pinMatrix s)) ?_
  rw [pinMatrix_spec]
  have hexpand : (∑ i, matrixMul (pinMatrix t) (pinMatrix s) j i • ιₙ (standardBasisVector i)) =
      ∑ k, pinMatrix t j k • ∑ i, pinMatrix s k i • ιₙ (standardBasisVector i) := by
    simp only [matrixMul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [hexpand]
  simp only [pinMatrix_spec, pinGroup.coe_star]
  rw [show (∑ k, pinMatrix t j k • (involute (s : EuclideanCliffordAlgebra n) *
        ιₙ (standardBasisVector k) * star (s : EuclideanCliffordAlgebra n))) =
      involute (s : EuclideanCliffordAlgebra n) *
        (∑ k, pinMatrix t j k • ιₙ (standardBasisVector k)) * star (s : EuclideanCliffordAlgebra n) from by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc]]
  rw [pinMatrix_spec, pinGroup.coe_star,
    show ((s * t : pinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) =
      (s : EuclideanCliffordAlgebra n) * t from rfl, map_mul, star_mul]
  noncomm_ring

theorem pinOrthogonal_mul (s t : pinGroup (euclideanQuadraticForm n)) :
    pinOrthogonal (s * t) = pinOrthogonal t * pinOrthogonal s :=
  Subtype.ext (by
    change Matrix.of (pinMatrix (s * t)) = Matrix.of (pinMatrix t) * Matrix.of (pinMatrix s)
    rw [pinMatrix_mul, of_matrixMul])

theorem pinOrthogonal_one : pinOrthogonal (1 : pinGroup (euclideanQuadraticForm n)) = 1 := by
  classical
  refine Subtype.ext (Matrix.ext fun j i => ?_)
  have hr : pinMatrix (1 : pinGroup (euclideanQuadraticForm n)) j = idMatrix n j := by
    refine row_eq_of_sum_eq ?_
    rw [pinMatrix_spec, Finset.sum_eq_single j (fun k _ hk => by simp [idMatrix, Ne.symm hk])
      (by simp)]
    simp [idMatrix]
  have := congrFun hr i
  simpa [pinOrthogonal, idMatrix, Matrix.one_apply] using this

/-- `Pin(n) → O(n)`, `s ↦ (x ↦ ŝ x s̄)` read as a homomorphism (the row matrices compose in the
reverse order, so the inverse is taken). -/
def pinHom : pinGroup (euclideanQuadraticForm n) →* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun s := (pinOrthogonal s)⁻¹
  map_one' := by rw [pinOrthogonal_one, inv_one]
  map_mul' s t := by rw [pinOrthogonal_mul, mul_inv_rev]

theorem pinHom_apply (s : pinGroup (euclideanQuadraticForm n)) : pinHom s = (pinOrthogonal s)⁻¹ :=
  rfl

theorem pinHom_surjective : Function.Surjective (pinHom (n := n)) := fun A => by
  obtain ⟨s, -, -, -, hs, -⟩ := exists_pinOrthogonal_eq A⁻¹
  exact ⟨s, by rw [pinHom_apply, hs, inv_inv]⟩

/-- The kernel of `Pin(n) → O(n)` is `{±1}`. -/
theorem mem_ker_pinHom (s : pinGroup (euclideanQuadraticForm n)) :
    s ∈ (pinHom (n := n)).ker ↔
      (s : EuclideanCliffordAlgebra n) = 1 ∨ (s : EuclideanCliffordAlgebra n) = -1 := by
  rw [MonoidHom.mem_ker, pinHom_apply, inv_eq_one,
    pinOrthogonal_eq_one_iff]

/-- **`Pin(n)/{±1} ≅ O(n)`** [DSS92, I.1.10.2, p. 73] (`ker` is `{±1}` by `mem_ker_pinHom`). -/
def pinQuotientEquiv :
    pinGroup (euclideanQuadraticForm n) ⧸ (pinHom (n := n)).ker ≃* Matrix.orthogonalGroup (Fin n) ℝ :=
  QuotientGroup.quotientKerEquivOfSurjective _ pinHom_surjective

/-- `Spin(n) → O(n)`, the restriction of `pinHom`. -/
def spinHom : spinGroup (euclideanQuadraticForm n) →* Matrix.orthogonalGroup (Fin n) ℝ :=
  (pinHom (n := n)).comp (Submonoid.inclusion fun _ h => spinGroup.mem_pin h)

theorem spinHom_apply (s : spinGroup (euclideanQuadraticForm n)) :
    spinHom s = (spinOrthogonal s)⁻¹ := by
  have h : (Submonoid.inclusion (fun _ h => spinGroup.mem_pin h) s :
      pinGroup (euclideanQuadraticForm n)) = ⟨s, s.2.1⟩ := Subtype.ext rfl
  rw [spinHom, MonoidHom.comp_apply, h, pinHom_apply, pinOrthogonal_eq_spinOrthogonal]

/-- **The image of `Spin(n)` is `SO(n)`.** -/
theorem mem_range_spinHom (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    A ∈ (spinHom (n := n)).range ↔ (A : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
  have hdetinv : ∀ B : Matrix.orthogonalGroup (Fin n) ℝ,
      ((B⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det = 1 ↔
        (B : Matrix (Fin n) (Fin n) ℝ).det = 1 := fun B => by
    have h := congrArg (fun C : Matrix.orthogonalGroup (Fin n) ℝ => (C : Matrix (Fin n) (Fin n) ℝ).det)
      (inv_mul_cancel B)
    simp only [Submonoid.coe_mul, Matrix.det_mul, OneMemClass.coe_one, Matrix.det_one] at h
    constructor
    · intro h1; rw [h1, one_mul] at h; exact h
    · intro h1; rw [h1, mul_one] at h; exact h
  constructor
  · rintro ⟨s, rfl⟩
    rw [spinHom_apply, hdetinv]
    exact det_spinOrthogonal s
  · intro hA
    obtain ⟨t, ht⟩ := exists_spinOrthogonal_eq A⁻¹ ((hdetinv A).mpr hA)
    exact ⟨t, by rw [spinHom_apply, ht, inv_inv]⟩

/-- The kernel of `Spin(n) → SO(n)` is `{±1}`. -/
theorem mem_ker_spinHom (s : spinGroup (euclideanQuadraticForm n)) :
    s ∈ (spinHom (n := n)).ker ↔
      (s : EuclideanCliffordAlgebra n) = 1 ∨ (s : EuclideanCliffordAlgebra n) = -1 := by
  rw [MonoidHom.mem_ker, spinHom_apply, inv_eq_one, spinOrthogonal_eq_one_iff_eq_one_or_eq_neg_one]

/-- **`Spin(n)/{±1} ≅ SO(n)`** [DSS92, I.1.10.2, p. 73]: the quotient by the kernel `{±1}`
(`mem_ker_spinHom`) is the image, the orthogonal matrices of determinant `1` (`mem_range_spinHom`). -/
def spinQuotientEquiv :
    spinGroup (euclideanQuadraticForm n) ⧸ (spinHom (n := n)).ker ≃* (spinHom (n := n)).range :=
  QuotientGroup.quotientKerEquivRange _

end CliffordAnalysis
