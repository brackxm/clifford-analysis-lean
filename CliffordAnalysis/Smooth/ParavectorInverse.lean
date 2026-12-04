/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.ComplexCliffordProduct

/-!
# Inverses of vectors and paravectors; the complexification `ℂ_m = ℝ_{0,m} ⊕ i ℝ_{0,m}`

The algebraic facts of [BDeSS09b, §2.1] (pp. 6–7) that the library had not stated:

* `neg_inv_smul_ι_mul_ι` — **each non-zero vector is invertible**, `x⁻¹ = −x/|x|²` (from
  `x² = −|x|²`, `ι_mul_ι_self`; the other side is `ι_mul_neg_inv_smul_ι` of
  `Spherical/InversionProjection.lean`);
* `paravector_mul_inv`, `paravector_inv_mul` — **each non-zero paravector is invertible**,
  `(x₀ + x)⁻¹ = (x₀ − x)/|x₀ + x|²`, `|x₀ + x|² = x₀² + |x|²`;
* `existsUnique_cliffordC_add_I_smul` — every `λ ∈ ℂ_m` is uniquely `a + i b` with
  `a, b ∈ ℝ_{0,m}`, and `cliffordDagger_cliffordC_add_I_smul` — `(a + i b)† = ā − i b̄`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- **A non-zero vector is invertible**, `(−x/|x|²) x = 1` (the other side is
`ι_mul_neg_inv_smul_ι`). -/
theorem neg_inv_smul_ι_mul_ι {x : EuclideanPoint m} (hx : euclideanNormSq x ≠ 0) :
    ((-(euclideanNormSq x)⁻¹) • CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
        CliffordAlgebra.ι (euclideanQuadraticForm m) x = 1 := by
  rw [smul_mul_assoc, ι_mul_ι_self, smul_smul, neg_mul_neg, inv_mul_cancel₀ hx, one_smul]

/-- `(x₀ + x)(x₀ − x) = (x₀² + |x|²)`. -/
theorem paravector_mul_conj (x₀ : ℝ) (x : EuclideanPoint m) :
    (x₀ • (1 : EuclideanCliffordAlgebra m) + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
        (x₀ • (1 : EuclideanCliffordAlgebra m) - CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      (x₀ ^ 2 + euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) := by
  have h := ι_mul_ι_self x
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- `(x₀ − x)(x₀ + x) = (x₀² + |x|²)`. -/
theorem paravector_conj_mul (x₀ : ℝ) (x : EuclideanPoint m) :
    (x₀ • (1 : EuclideanCliffordAlgebra m) - CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
        (x₀ • (1 : EuclideanCliffordAlgebra m) + CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      (x₀ ^ 2 + euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) := by
  have h := ι_mul_ι_self x
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h]
  module

/-- **A non-zero paravector is invertible**, `(x₀ + x) (x₀ − x)/|x₀ + x|² = 1`. -/
theorem paravector_mul_inv {x₀ : ℝ} {x : EuclideanPoint m} (h : x₀ ^ 2 + euclideanNormSq x ≠ 0) :
    (x₀ • (1 : EuclideanCliffordAlgebra m) + CliffordAlgebra.ι (euclideanQuadraticForm m) x) *
        ((x₀ ^ 2 + euclideanNormSq x)⁻¹ •
          (x₀ • (1 : EuclideanCliffordAlgebra m) - CliffordAlgebra.ι (euclideanQuadraticForm m) x)) =
      1 := by
  rw [mul_smul_comm, paravector_mul_conj, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- **A non-zero paravector is invertible**, `((x₀ − x)/|x₀ + x|²) (x₀ + x) = 1`. -/
theorem paravector_inv_mul {x₀ : ℝ} {x : EuclideanPoint m} (h : x₀ ^ 2 + euclideanNormSq x ≠ 0) :
    ((x₀ ^ 2 + euclideanNormSq x)⁻¹ •
        (x₀ • (1 : EuclideanCliffordAlgebra m) - CliffordAlgebra.ι (euclideanQuadraticForm m) x)) *
      (x₀ • (1 : EuclideanCliffordAlgebra m) + CliffordAlgebra.ι (euclideanQuadraticForm m) x) =
      1 := by
  rw [smul_mul_assoc, paravector_conj_mul, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- **The complexification** `ℂ_m = ℝ_{0,m} ⊕ i ℝ_{0,m}`: every `λ ∈ ℂ_m` is `a + i b` for unique
`a, b ∈ ℝ_{0,m}`. -/
theorem existsUnique_cliffordC_add_I_smul (v : CliffordCoordVec m) :
    ∃! p : EuclideanCliffordAlgebra m × EuclideanCliffordAlgebra m,
      cliffordC m p.1 + Complex.I • cliffordC m p.2 = v := by
  have hcoord : ∀ (a b : EuclideanCliffordAlgebra m) (A : Finset (Fin m)),
      (cliffordC m a + Complex.I • cliffordC m b) A =
        ((euclideanCliffordCoordinateEquiv m a A : ℝ) : ℂ) +
          Complex.I * ((euclideanCliffordCoordinateEquiv m b A : ℝ) : ℂ) := fun a b A => rfl
  refine ⟨((euclideanCliffordCoordinateEquiv m).symm fun A => (v A).re,
    (euclideanCliffordCoordinateEquiv m).symm fun A => (v A).im), ?_, ?_⟩
  · refine PiLp.ext fun A => ?_
    rw [hcoord]
    simp only [LinearEquiv.apply_symm_apply]
    rw [mul_comm]
    exact Complex.re_add_im (v A)
  · rintro ⟨a, b⟩ hab
    have hre : ∀ A, euclideanCliffordCoordinateEquiv m a A = (v A).re := fun A => by
      rw [← hab, hcoord]; simp
    have him : ∀ A, euclideanCliffordCoordinateEquiv m b A = (v A).im := fun A => by
      rw [← hab, hcoord]; simp
    refine Prod.ext ?_ ?_
    · exact (euclideanCliffordCoordinateEquiv m).injective (by
        rw [LinearEquiv.apply_symm_apply]; exact funext hre)
    · exact (euclideanCliffordCoordinateEquiv m).injective (by
        rw [LinearEquiv.apply_symm_apply]; exact funext him)

/-- **The Hermitian conjugation on `ℂ_m = ℝ_{0,m} ⊕ i ℝ_{0,m}`**: `(a + i b)† = ā − i b̄`. -/
theorem cliffordDagger_cliffordC_add_I_smul (a b : EuclideanCliffordAlgebra m) :
    cliffordDagger m (cliffordC m a + Complex.I • cliffordC m b) =
      cliffordC m (cliffordConj a) - Complex.I • cliffordC m (cliffordConj b) := by
  rw [map_add, cliffordDagger_smul, cliffordDagger_cliffordC, cliffordDagger_cliffordC,
    Complex.conj_I, neg_smul, ← sub_eq_add_neg]

end CliffordAnalysis
