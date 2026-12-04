/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Abel.AbelRegularity

@[expose] public section

/-!
# The actual degree operator loses one graph level

On the Hardy space `N = -Γ`. A vector in the graph of `(1+|Γ|)^(s+1)` is
represented by `(f,y)` with `y = (1+|Γ|)^(s+1) f`. Applying the bounded
spectral multipliers `-λ/(1+|λ|)^(s+1)` and `-λ/(1+|λ|)` to `y` produces
`Nf` and `(1+|Γ|)^s Nf`. Both multipliers have absolute value at most one.

This constructs an actual continuous linear operator between adjacent
Hardy graph spaces and identifies its first component with the released
unbounded `sphereAngularL2`. It asserts no boundedness of `N` on L² alone.
-/

noncomputable section

open Filter Topology ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingDegreeScale

open ExistingAbelRegularity

/-- The spectral multiplier `−λ / (1 + |λ|)^(s+1)` of the spherical Dirac eigenvalue `λ`. -/
def lowCoeff (n s : ℕ) (i : ℕ ⊕ ℕ) : ℝ :=
  -sphericalDiracEigenvalue n i / (1 + |sphericalDiracEigenvalue n i|) ^ (s + 1)

/-- The spectral multiplier `−λ / (1 + |λ|)` of the spherical Dirac eigenvalue `λ`. -/
def highCoeff (n : ℕ) (i : ℕ ⊕ ℕ) : ℝ :=
  -sphericalDiracEigenvalue n i / (1 + |sphericalDiracEigenvalue n i|)

theorem abs_lowCoeff_le_one (n s : ℕ) (i : ℕ ⊕ ℕ) : |lowCoeff n s i| ≤ 1 := by
  have hb : 0 < 1 + |sphericalDiracEigenvalue n i| := by positivity
  rw [lowCoeff, abs_div, abs_neg, abs_of_pos (pow_pos hb _)]
  apply (div_le_one (pow_pos hb _)).2
  have hp : 1 ≤ (1 + |sphericalDiracEigenvalue n i|) ^ s :=
    one_le_pow₀ (by linarith [abs_nonneg (sphericalDiracEigenvalue n i)])
  rw [pow_succ]
  nlinarith [abs_nonneg (sphericalDiracEigenvalue n i)]

theorem abs_highCoeff_le_one (n : ℕ) (i : ℕ ⊕ ℕ) : |highCoeff n i| ≤ 1 := by
  simpa only [lowCoeff, zero_add, pow_one, highCoeff] using abs_lowCoeff_le_one n 0 i

/-- The bounded spectral multiplier with coefficients `lowCoeff n s` on `L²` of the sphere. -/
def lowMultiplier (n s : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  boundedMultiplier n (lowCoeff n s) (abs_lowCoeff_le_one n s)

/-- The bounded spectral multiplier with coefficients `highCoeff n` on `L²` of the sphere. -/
def highMultiplier (n : ℕ) : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n :=
  boundedMultiplier n (highCoeff n) (abs_highCoeff_le_one n)

theorem highCoeff_eq_degreeWeight_mul_lowCoeff (n s : ℕ) (i : ℕ ⊕ ℕ) :
    highCoeff n i = degreeWeight n s i * lowCoeff n s i := by
  have hb : 1 + |sphericalDiracEigenvalue n i| ≠ 0 := by positivity
  simp only [highCoeff, degreeWeight, lowCoeff, pow_succ]
  field_simp [hb]

theorem lowCoeff_mul_degreeWeight_succ (n s : ℕ) (i : ℕ ⊕ ℕ) :
    lowCoeff n s i * degreeWeight n (s + 1) i = -sphericalDiracEigenvalue n i := by
  exact div_mul_cancel₀ _ (pow_ne_zero _ (by positivity))

/-- The two bounded multipliers yield a genuine graph pair at level `s`. -/
theorem low_high_mem_diagonalGraph (n s : ℕ) (y : CliffordSphereL2 n) :
    (lowMultiplier n s y, highMultiplier n y) ∈ diagonalGraph n (degreeWeight n s) := by
  have hproj : ∀ i, (sphericalDiracPiece n i).starProjection (highMultiplier n y) =
      degreeWeight n s i • (sphericalDiracPiece n i).starProjection (lowMultiplier n s y) := by
    intro i
    simp only [lowMultiplier, highMultiplier, starProjection_boundedMultiplier, smul_smul]
    rw [highCoeff_eq_degreeWeight_mul_lowCoeff]
  exact mem_diagonalGraph_of_starProjection_eq (degreeWeight n s) hproj

/-- Both components of the lowered graph pair are controlled by the
weighted component of the input. -/
theorem norm_low_high_pair_le (n s : ℕ) (y : CliffordSphereL2 n) :
    max ‖lowMultiplier n s y‖ ‖highMultiplier n y‖ ≤ ‖y‖ := by
  exact max_le (norm_boundedMultiplier_apply_le n _ _ _)
    (norm_boundedMultiplier_apply_le n _ _ _)

/-- The actual degree operator as a contraction from Hardy graph level `s+1`
to level `s`. This norm is a graph norm, not the unweighted L² norm. -/
def degreeLowering (n s : ℕ) : hardyDegreeGraph n (s + 1) →L[ℝ] hardyDegreeGraph n s :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨(lowMultiplier n s f.1.2, highMultiplier n f.1.2),
        low_high_mem_diagonalGraph n s f.1.2,
        boundedMultiplier_mem_hardyL2 _ _ f.2.2.2,
        boundedMultiplier_mem_hardyL2 _ _ f.2.2.2⟩
      map_add' := fun f g => by
        apply Subtype.ext
        apply Prod.ext <;> simp
      map_smul' := fun c f => by
        apply Subtype.ext
        apply Prod.ext <;> simp }
    1 (fun f => by
      change max ‖lowMultiplier n s f.1.2‖ ‖highMultiplier n f.1.2‖ ≤
        1 * max ‖f.1.1‖ ‖f.1.2‖
      rw [one_mul]
      exact (norm_low_high_pair_le n s f.1.2).trans (le_max_right _ _))

theorem degreeLowering_apply (n s : ℕ) (f : hardyDegreeGraph n (s + 1)) :
    (degreeLowering n s f : CliffordSphereL2 n × CliffordSphereL2 n) =
      (lowMultiplier n s f.1.2, highMultiplier n f.1.2) := rfl

theorem norm_degreeLowering_le (n s : ℕ) : ‖degreeLowering n s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change max ‖lowMultiplier n s f.1.2‖ ‖highMultiplier n f.1.2‖ ≤
    1 * max ‖f.1.1‖ ‖f.1.2‖
  rw [one_mul]
  exact (norm_low_high_pair_le n s f.1.2).trans (le_max_right _ _)

/-- The first component of degree lowering has precisely the negative
angular eigenvalue on each mode, independent of the graph level. -/
theorem starProjection_degreeLowering_first (n s : ℕ)
    (f : hardyDegreeGraph n (s + 1)) (i : ℕ ⊕ ℕ) :
    (sphericalDiracPiece n i).starProjection (degreeLowering n s f).1.1 =
      (-sphericalDiracEigenvalue n i) •
        (sphericalDiracPiece n i).starProjection f.1.1 := by
  have htop := (mem_graph_diagonalOperator_iff
    (degreeWeight n (s + 1)) sphericalDiracPiece_isHilbertSum).1 f.2.1
  change (sphericalDiracPiece n i).starProjection (lowMultiplier n s f.1.2) = _
  simp only [lowMultiplier, starProjection_boundedMultiplier, htop.2, smul_smul]
  rw [lowCoeff_mul_degreeWeight_succ]

/-- Identification with the released unbounded angular operator: the first
component of `degreeLowering` is exactly `-Γ f`, on its genuine domain. -/
theorem degreeLowering_realizes_negative_sphereAngularL2 (n s : ℕ)
    (f : hardyDegreeGraph n (s + 1)) :
    (f.1.1, -(degreeLowering n s f).1.1) ∈ (sphereAngularL2 n).graph := by
  have hproj : ∀ i, (sphericalDiracPiece n i).starProjection
      (-(degreeLowering n s f).1.1) =
      sphericalDiracEigenvalue n i • (sphericalDiracPiece n i).starProjection f.1.1 := by
    intro i
    rw [map_neg, starProjection_degreeLowering_first, neg_smul, neg_neg]
  change (f.1.1, -(degreeLowering n s f).1.1) ∈
    (diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily
      (sphericalDiracEigenvalue n)).graph
  exact mem_diagonalGraph_of_starProjection_eq (sphericalDiracEigenvalue n) hproj

end CliffordAnalysis.SzegoDiagonals.ExistingDegreeScale
