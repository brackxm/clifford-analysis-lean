/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.FinitePartRadialComplex
public import ClassicalAnalysis.SphericalHarmonics.Rotation
public import ClassicalAnalysis.Algebra.PlaneRotationGenerators

/-!
# The spherical means and `T_λ` under `SO(m)`

Clifford-free. The spherical mean `Σ⁰[φ](r) = ∫_{S^{m−1}} φ(rω) dσ(ω)` does not see a rotation
`Q ∈ SO(m)`: `Σ⁰[φ∘Q] = Σ⁰[φ]` (`sphereIntegralRadial_comp_soCLE`), `σ` being rotation invariant
(`integral_comp_orthogonalSphereHomeomorph`); so neither does
`⟨T_λ, φ⟩ = ⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩` (`radialFamilyT_comp_soCLE`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace ClassicalAnalysis

variable {m : ℕ}

/-- `Q(rω)` is `r` times the rotated point of the sphere. -/
theorem soCLE_smul_euclideanSpaceEquiv (Q : Matrix.specialOrthogonalGroup (Fin m) ℝ) (r : ℝ)
    (w : unitSphere m) :
    soCLE Q (r • euclideanSpaceEquiv m w) = r • euclideanSpaceEquiv m
      (orthogonalSphereHomeomorph ⟨Q, (Matrix.mem_specialOrthogonalGroup_iff.1 Q.2).1⟩ w) := by
  rw [map_smul, coe_orthogonalSphereHomeomorph, euclideanSpaceEquiv_orthogonalIsometry]
  congr 1

/-- **The spherical mean is rotation invariant**: `Σ⁰[φ∘Q] = Σ⁰[φ]` for `Q ∈ SO(m)`. -/
theorem sphereIntegralRadial_comp_soCLE (Q : Matrix.specialOrthogonalGroup (Fin m) ℝ)
    (φ : EuclideanPoint m → ℝ) :
    sphereIntegralRadial m (φ ∘ soCLE Q) = sphereIntegralRadial m φ := by
  funext r
  simp only [sphereIntegralRadial, Function.comp_apply, soCLE_smul_euclideanSpaceEquiv]
  exact integral_comp_orthogonalSphereHomeomorph _
    fun w : unitSphere m => φ (r • euclideanSpaceEquiv m w)

/-- **`⟨T_λ, φ∘Q⟩ = ⟨T_λ, φ⟩`** for `Q ∈ SO(m)` and every `λ ∈ ℂ`. -/
theorem radialFamilyT_comp_soCLE (Q : Matrix.specialOrthogonalGroup (Fin m) ℝ) (s : ℂ)
    (φ : EuclideanPoint m → ℝ) : radialFamilyT m s (φ ∘ soCLE Q) = radialFamilyT m s φ := by
  rw [radialFamilyT, radialFamilyT, sphereIntegralRadial_comp_soCLE]

end ClassicalAnalysis
