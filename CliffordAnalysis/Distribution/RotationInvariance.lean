/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialDerivativeDeltaAgreement
public import ClassicalAnalysis.DistributionTheory.ParameterDifferenceQuotient
public import ClassicalAnalysis.RadialDistribution.RotationInvariantMeans

/-!
# Radial (signum)distributions under the rotation group

[Bra24a, Definition 10] with the rotations themselves: a distribution is radial when it is
`SO(m)`-invariant, `T(Qx) = T(x)`: `IsRotationInvariantD T` is `⟨T, φ∘Q⟩ = ⟨T, φ⟩` for every
`Q ∈ SO(m)` (`soCLE`, `testCompCLE`). A signumdistribution is signum-radial when its associated
distribution is radial (Definition 10 (ii), `IsRotationInvariantSignum`).

* `isRotationInvariantD_iff_planeRot` — invariance under `SO(m)` is invariance under the rotations
  of the coordinate planes, which generate it (`closure_planeRot_eq_top`), the rotations leaving
  `T` invariant being a subgroup (`rotationStabilizer`);
* `angMomD_apply_eq` — `⟨L_{jk}T, φ⟩ = −⟨T, L_{jk}φ⟩`;
* `isRotationInvariantD_iff_isRadialD` — **a continuous distribution is rotation invariant iff it
  is radial in the infinitesimal sense** (`IsRadialD`: `L_{jk}T = 0`): one way through the
  difference quotients of `θ ↦ φ∘R_θ` in every `Cᵏ` norm and the finite order of a continuous
  functional, the other through `d/dθ ⟨T, φ∘R_θ⟩ = ⟨T, L_{jk}(φ∘R_θ)⟩ = 0`
  (`ClassicalAnalysis/DistributionTheory/ParameterDifferenceQuotient.lean`); so [Bra24a, §6]
  (i), (iv), (v), read with `IsRadialD`, are statements about the group reading;
* `isRotationInvariantSignum_iff_isSignumRadial` — the same for signumdistributions;
* `isRotationInvariantD_distT`, `isRotationInvariantSignum_signumU` — **`T_λ` and `ˢU_λ` are
  invariant under `SO(m)`** for every `λ ∈ ℂ`, without continuity, the spherical means being
  rotation invariant (`ClassicalAnalysis/RadialDistribution/RotationInvariantMeans.lean`);
* `isRotationInvariantD_deltaD` — `δ` is rotation invariant.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- **Radial distributions under the rotation group** [Bra24a, Definition 10 (i)]: `T(Qx) = T(x)`
for every `Q ∈ SO(m)`, `⟨T, φ∘Q⟩ = ⟨T, φ⟩`. -/
def IsRotationInvariantD (T : CliffordDist m) : Prop :=
  ∀ Q : Matrix.specialOrthogonalGroup (Fin m) ℝ, T ∘ₗ testCompCLE (soCLE Q) = T

/-- **Signum-radial signumdistributions under the rotation group** [Bra24a, Definition 10 (ii)]:
the associated distribution is rotation invariant. -/
def IsRotationInvariantSignum (S : CliffordSignum m) : Prop := IsRotationInvariantD (wedge S)

/-- `φ∘(QR) = (φ∘Q)∘R`. -/
theorem testCompCLE_soCLE_mul (Q R : Matrix.specialOrthogonalGroup (Fin m) ℝ)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    testCompCLE (soCLE (Q * R)) φ = testCompCLE (soCLE R) (testCompCLE (soCLE Q) φ) :=
  DFunLike.ext _ _ fun x => by simp only [testCompCLE_apply, soCLE_mul]

theorem testCompCLE_soCLE_one (φ : 𝓓(euclideanOpens m, ℝ)) :
    testCompCLE (soCLE (1 : Matrix.specialOrthogonalGroup (Fin m) ℝ)) φ = φ :=
  DFunLike.ext _ _ fun x => by simp only [testCompCLE_apply, soCLE_one]

/-- **The rotations leaving `T` invariant** form a subgroup of `SO(m)`. -/
def rotationStabilizer (T : CliffordDist m) : Subgroup (Matrix.specialOrthogonalGroup (Fin m) ℝ)
    where
  carrier := {Q | T ∘ₗ testCompCLE (soCLE Q) = T}
  one_mem' := LinearMap.ext fun φ => by
    change T (testCompCLE (soCLE 1) φ) = T φ
    rw [testCompCLE_soCLE_one]
  mul_mem' := fun {Q R} hQ hR => LinearMap.ext fun φ => by
    change T (testCompCLE (soCLE (Q * R)) φ) = T φ
    rw [testCompCLE_soCLE_mul]
    exact (LinearMap.congr_fun hR _).trans (LinearMap.congr_fun hQ φ)
  inv_mem' := fun {Q} hQ => LinearMap.ext fun φ => by
    change T (testCompCLE (soCLE Q⁻¹) φ) = T φ
    have h := LinearMap.congr_fun hQ (testCompCLE (soCLE Q⁻¹) φ)
    rw [LinearMap.comp_apply, ← testCompCLE_soCLE_mul, inv_mul_cancel,
      testCompCLE_soCLE_one] at h
    exact h.symm

/-- **Invariance under `SO(m)` is invariance under the rotations of the coordinate planes**, which
generate it (`closure_planeRot_eq_top`). -/
theorem isRotationInvariantD_iff_planeRot {T : CliffordDist m} :
    IsRotationInvariantD T ↔
      ∀ (j k : Fin m) (hjk : j ≠ k) (θ : ℝ), T ∘ₗ testCompCLE (planeRotCLE hjk θ) = T := by
  constructor
  · intro h j k hjk θ
    have := h (planeRot hjk θ)
    rwa [soCLE_planeRot] at this
  · intro h Q
    have hle : Subgroup.closure (planeRotSet m) ≤ rotationStabilizer T := by
      rw [Subgroup.closure_le]
      rintro _ ⟨j, k, hjk, θ, rfl⟩
      change T ∘ₗ testCompCLE (soCLE (planeRot hjk θ)) = T
      rw [soCLE_planeRot]
      exact h j k hjk θ
    rw [closure_planeRot_eq_top] at hle
    exact hle (Subgroup.mem_top Q)

/-- `⟨L_{jk}T, φ⟩ = −⟨T, L_{jk}φ⟩`. -/
theorem angMomD_apply_eq (j k : Fin m) (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    angMomD j k T φ = -T (testAngMom j k φ) := by
  simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply, coordMulD_apply,
    coordDerivD_apply, testCoordDeriv_testCoordMul, testAngMom,
    ContinuousLinearMap.coe_coe, map_sub, map_add]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]; abel

/-- **A continuous rotation-invariant distribution is radial** in the infinitesimal sense of
`IsRadialD`: `L_{jk}T = 0` for all `j`, `k`. -/
theorem isRadialD_of_isRotationInvariantD {T : CliffordDist m} (hc : IsContinuousD T)
    (h : IsRotationInvariantD T) : IsRadialD T := by
  intro j k
  by_cases hjk : j = k
  · subst hjk; simp [angMomD]
  refine LinearMap.ext fun φ => ?_
  rw [angMomD_apply_eq, LinearMap.zero_apply, neg_eq_zero]
  have hℓ : ∀ ℓ : Module.Dual ℂ (ComplexClifford m), ℓ (T (testAngMom j k φ)) = 0 := fun ℓ =>
    apply_angMom_eq_zero_of_forall_rotation (V := ℂ) ((ℓ.restrictScalars ℝ) ∘ₗ T) (hc ℓ) hjk
      (fun θ ψ => testCompCLE (planeRotCLE hjk θ) ψ) (fun _ _ _ => rfl)
      (fun θ ψ => by
        change ℓ ((T ∘ₗ testCompCLE (planeRotCLE hjk θ)) ψ) = ℓ (T ψ)
        rw [isRotationInvariantD_iff_planeRot.1 h j k hjk θ]) φ
  exact (Module.forall_dual_apply_eq_zero_iff ℂ _).1 hℓ

/-- **A signumdistribution whose associated distribution is continuous and rotation invariant is
signum-radial** in the infinitesimal sense of `IsSignumRadial`. -/
theorem isSignumRadial_of_isRotationInvariantSignum {S : CliffordSignum m}
    (hc : IsContinuousD (wedge S)) (h : IsRotationInvariantSignum S) : IsSignumRadial S :=
  isRadialD_of_isRotationInvariantD hc h

/-- **A continuous radial distribution is rotation invariant**: `θ ↦ ⟨T, φ∘R_θ⟩` has derivative
`⟨T, L_{jk}(φ∘R_θ)⟩ = −⟨L_{jk}T, φ∘R_θ⟩ = 0`. -/
theorem isRotationInvariantD_of_isRadialD {T : CliffordDist m} (hc : IsContinuousD T)
    (h : IsRadialD T) : IsRotationInvariantD T := by
  rw [isRotationInvariantD_iff_planeRot]
  intro j k hjk θ
  refine LinearMap.ext fun φ => ?_
  rw [LinearMap.comp_apply]
  have hℓ : ∀ ℓ : Module.Dual ℂ (ComplexClifford m),
      ℓ (T (testCompCLE (planeRotCLE hjk θ) φ) - T φ) = 0 := fun ℓ => by
    rw [map_sub, sub_eq_zero]
    exact apply_comp_planeRotation_eq_of_angMom (V := ℂ) ((ℓ.restrictScalars ℝ) ∘ₗ T) (hc ℓ) hjk
      (fun θ ψ => testCompCLE (planeRotCLE hjk θ) ψ) (fun _ _ _ => rfl)
      (fun ψ => by
        change ℓ (T (testAngMom j k ψ)) = 0
        have h0 := LinearMap.congr_fun (h j k) ψ
        rw [angMomD_apply_eq, LinearMap.zero_apply, neg_eq_zero] at h0
        rw [h0, map_zero]) θ φ
  exact sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hℓ)

/-- **A continuous distribution is rotation invariant iff it is radial** in the infinitesimal sense
of `IsRadialD`. -/
theorem isRotationInvariantD_iff_isRadialD {T : CliffordDist m} (hc : IsContinuousD T) :
    IsRotationInvariantD T ↔ IsRadialD T :=
  ⟨isRadialD_of_isRotationInvariantD hc, isRotationInvariantD_of_isRadialD hc⟩

/-- **A signumdistribution with continuous associated distribution is rotation invariant iff it is
signum-radial** in the infinitesimal sense of `IsSignumRadial`. -/
theorem isRotationInvariantSignum_iff_isSignumRadial {S : CliffordSignum m}
    (hc : IsContinuousD (wedge S)) : IsRotationInvariantSignum S ↔ IsSignumRadial S :=
  isRotationInvariantD_iff_isRadialD hc

/-- **`T_λ` is invariant under `SO(m)`** for every `λ ∈ ℂ`. -/
theorem isRotationInvariantD_distT (s : ℂ) : IsRotationInvariantD (distT m s) := by
  intro Q
  refine LinearMap.ext fun φ => ?_
  have h : tFunctional m s (testCompCLE (soCLE Q) φ) = tFunctional m s φ :=
    radialFamilyT_comp_soCLE Q s φ
  simp only [LinearMap.comp_apply, distT, scalarD_apply, h]

/-- **`ˢU_λ` is signum-radial under `SO(m)`** for every `λ ∈ ℂ`: its associated distribution is
`T_λ`. -/
theorem isRotationInvariantSignum_signumU (s : ℂ) : IsRotationInvariantSignum (signumU m s) := by
  rw [IsRotationInvariantSignum, wedge_signumU]
  exact isRotationInvariantD_distT s

/-- **`δ` is rotation invariant**: `φ(Q0) = φ(0)`. -/
theorem isRotationInvariantD_deltaD : IsRotationInvariantD (deltaD m) := by
  intro Q
  refine LinearMap.ext fun φ => ?_
  simp [Matrix.mulVec_zero]

end CliffordAnalysis
