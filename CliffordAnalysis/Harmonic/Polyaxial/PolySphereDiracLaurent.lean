/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereAngularProjection
public import CliffordAnalysis.Harmonic.Polyaxial.PolyaxialDomainCommutation

/-!
# `∂ₓ Π_{(k)} = Π_{(k)} ∂ₓ` on a product of spheres: the Laurent system in `L₂`

[DSS92, II.2.3.3, proof of the Theorem, pp. 237–238]: with `∂_{x_j} = ω_j(∂_{r_j} + Γ_{ω_j}/r_j)`
and `∂ₓ = ∑_j ∂_{x_j}`, Lemma 2.3.2 gives `∂ₓ Π_{(k)} f = Π_{(k)} ∂ₓ f`. On the product of
spheres of radii `ρ_j ≠ 0`, for `f` of class `C¹` nearby, this file proves the identity behind
it in `L₂(S; V)`:

* `smoothBlockPosition_polySphereRadialPoint`, `smoothBlockDirac_polySphereRadialPoint` — on the
  product, `x_j = ρ_j ω_j` and **`∂_{x_j} f = ρ_j⁻¹ ω_j (Γ_{ω_j} + E_j) f`**, `E_j = r_j ∂_{r_j}`
  the block Euler operator.
* `polySphereVecL2_polySphereRadialClass` — `Ω_j` on restrictions is the multiplication by `ω_j`.
* `starProjection_polySphereMonogenicL2_smoothBlockDirac` — **`Π_{(k)} (∂_{x_j} f)|_ρ =
  ρ_j⁻¹ Ω_j (∑_σ λ_j(σ) P^σ_{(k)} f|_ρ + Π_{(k)} (E_j f)|_ρ)`**, from (iii) and (iv)
  (`starProjection_polySphereMonogenicL2_smoothBlockAngular`,
  `starProjection_polySphereMonogenicL2_polySphereVecL2`).
* `starProjection_polySphereMonogenicL2_smoothDirac` — summed over the blocks: `Π_{(k)} (∂ₓ f)|_ρ`
  is `∑_j ρ_j⁻¹ Ω_j (Γ_{ω_j} + E_j)` applied to the components; for `f` monogenic near the
  product, **the Laurent system**
  `∑_j ρ_j⁻¹ Ω_j (∑_σ λ_j(σ) P^σ_{(k)} f|_ρ + Π_{(k)} (E_j f)|_ρ) = 0`
  (`sum_polySphereVecL2_eq_zero_of_smoothDirac_eq_zero`), the `L₂` form of
  [DSS92, II.2.3.4, (2.8)–(2.9), pp. 238–239] on any domain.

## Deviations from the source

The source concludes that `Π_{(k)} f` is monogenic; here the commutation is the identity of
`L₂(S; V)` classes on one product of spheres, with the radial derivative in the form `E_j/ρ_j`.
Turning the system into the monogenicity of a representative of `Π_{(k)} f` on an open
invariant domain is not done here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- In the block `j`, `(ρ_1ω_1, …)_i = ρ_j ω_i`. -/
theorem polySphereRadialPoint_of_mem_polyBlock (ρ : Fin N → ℝ) (q : PolySphere m) {j : Fin N}
    {i : Fin (polyDim m)} (hi : i ∈ polyBlock m j) :
    polySphereRadialPoint m ρ q i = ρ j * polySpherePoint m q i := by
  obtain ⟨r, rfl⟩ := mem_polyBlock.1 hi
  simp [polySphereRadialPoint, polySpherePoint, polyFlattenEquiv_polyIndex]

/-- **`x_j = ρ_j ω_j` on the product of spheres.** -/
theorem smoothBlockPosition_polySphereRadialPoint (ρ : Fin N → ℝ) (q : PolySphere m) (j : Fin N)
    (h : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) :
    smoothBlockPosition (polyBlock m j) h (polySphereRadialPoint m ρ q) =
      ρ j • (polySphereVec m j q * h (polySphereRadialPoint m ρ q)) := by
  simp only [smoothBlockPosition, polySphereVec, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [polySphereRadialPoint_of_mem_polyBlock ρ q hi, mul_smul, smul_mul_assoc]

/-- **`∂_{x_j} f = ρ_j⁻¹ ω_j (Γ_{ω_j} + E_j) f`** on the product of spheres of radii `ρ_j ≠ 0`
([DSS92, II.2.3.3, p. 238]). -/
theorem smoothBlockDirac_polySphereRadialPoint {ρ : Fin N → ℝ} {j : Fin N} (hρ : ρ j ≠ 0)
    (q : PolySphere m) (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) :
    smoothBlockDirac (polyBlock m j) f (polySphereRadialPoint m ρ q) =
      (ρ j)⁻¹ • (polySphereVec m j q * (smoothBlockAngular (polyBlock m j) f
        (polySphereRadialPoint m ρ q) + smoothBlockEuler (polyBlock m j) f
          (polySphereRadialPoint m ρ q))) := by
  simp only [smoothBlockAngular, sub_add_cancel, smoothBlockPosition_polySphereRadialPoint]
  simp [smul_smul, inv_mul_cancel₀ hρ]
  rw [← mul_assoc, polySphereVec_mul_self, neg_one_mul, neg_neg]

/-! ## Continuity of the first-order operators on the product -/

section Continuity

variable {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {U : Set (EuclideanPoint (polyDim m))}

theorem continuous_coord_smoothPartial (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (ρ : Fin N → ℝ) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U) (i : Fin (polyDim m)) :
    Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (smoothPartial i f (polySphereRadialPoint m ρ q)) := by
  have hcP := continuous_polySphereRadialPoint (m := m) ρ
  have heq : (fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (smoothPartial i f (polySphereRadialPoint m ρ q))) = fun q => fderiv ℝ
        (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y))
          (polySphereRadialPoint m ρ q) (Pi.single i 1) := by
    funext q
    rw [smoothPartial_eq_fderiv i ((hf.contDiffAt (hU.mem_nhds (hS q))).differentiableAt
      one_ne_zero), LinearEquiv.apply_symm_apply]
  rw [heq]
  exact ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous hcP hS).clm_apply
    continuous_const

theorem continuous_coord_smoothBlockDirac (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (ρ : Fin N → ℝ) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (S : Finset (Fin (polyDim m))) :
    Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (smoothBlockDirac S f (polySphereRadialPoint m ρ q)) := by
  simp only [smoothBlockDirac, map_sum]
  exact continuous_finsetSum _ fun i _ => continuous_coord_mul (F := fun _ : PolySphere m =>
    euclideanCliffordGenerator i) continuous_const
    (continuous_coord_smoothPartial hU hf ρ hS i)

theorem continuous_coord_smoothBlockEuler (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (ρ : Fin N → ℝ) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (S : Finset (Fin (polyDim m))) :
    Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (smoothBlockEuler S f (polySphereRadialPoint m ρ q)) := by
  simp only [smoothBlockEuler, map_sum, map_smul]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_polySphereRadialPoint ρ)).smul
      (continuous_coord_smoothPartial hU hf ρ hS i)

theorem continuous_coord_smoothDirac (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (ρ : Fin N → ℝ) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U) :
    Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (smoothDirac f (polySphereRadialPoint m ρ q)) := by
  have h := continuous_coord_smoothBlockDirac hU hf ρ hS Finset.univ
  simpa only [smoothBlockDirac, smoothDirac, euclideanCliffordGenerator, smul_eq_mul] using h

end Continuity

/-! ## The commutation in `L₂(S; V)` -/

/-- The class of `ω_j h` on the product of spheres is `Ω_j` of the class of `h`. -/
theorem polySphereVecL2_polySphereRadialClass (ρ : Fin N → ℝ) (j : Fin N)
    {h : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (h (polySphereRadialPoint m ρ q))) :
    polySphereVecL2 m j (polySphereRadialClass m ρ h hc) =ᵐ[polySphereMeasure m] fun q =>
      cliffordCoordinatesEuclideanEquiv (polyDim m) (euclideanCliffordCoordinateEquiv (polyDim m)
        (polySphereVec m j q * h (polySphereRadialPoint m ρ q))) := by
  filter_upwards [polySphereVecL2_ae_eq j (polySphereRadialClass m ρ h hc),
    polySphereContinuousL2_ae_eq ⟨_, hc⟩] with q h₁ h₂
  rw [h₁]
  simp only [polySphereL2Clifford, polySphereRadialClass] at h₂ ⊢
  rw [h₂]
  simp

/-- **`∂_{x_j} = ρ_j⁻¹ Ω_j (Γ_{ω_j} + E_j)` in `L₂(S; V)`** on the product of spheres of radii
`ρ_j ≠ 0`, for `f` of class `C¹` nearby. -/
theorem polySphereRadialClass_smoothBlockDirac {f : EuclideanPoint (polyDim m) →
      EuclideanCliffordAlgebra (polyDim m)} {U : Set (EuclideanPoint (polyDim m))}
    (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    {ρ : Fin N → ℝ} (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U) {j : Fin N} (hρ : ρ j ≠ 0) :
    polySphereRadialClass m ρ (smoothBlockDirac (polyBlock m j) f)
        (continuous_coord_smoothBlockDirac hU hf ρ hS _) =
      (ρ j)⁻¹ • polySphereVecL2 m j
        (polySphereRadialClass m ρ (smoothBlockAngular (polyBlock m j) f)
          (continuous_coord_smoothBlockAngular hU hf ρ hS _) +
        polySphereRadialClass m ρ (smoothBlockEuler (polyBlock m j) f)
          (continuous_coord_smoothBlockEuler hU hf ρ hS _)) := by
  have hadd : polySphereRadialClass m ρ (smoothBlockAngular (polyBlock m j) f)
        (continuous_coord_smoothBlockAngular hU hf ρ hS _) +
      polySphereRadialClass m ρ (smoothBlockEuler (polyBlock m j) f)
        (continuous_coord_smoothBlockEuler hU hf ρ hS _) =
      polySphereRadialClass m ρ (fun x => smoothBlockAngular (polyBlock m j) f x +
        smoothBlockEuler (polyBlock m j) f x) (by
          simp only [map_add]
          exact (continuous_coord_smoothBlockAngular hU hf ρ hS _).add
            (continuous_coord_smoothBlockEuler hU hf ρ hS _)) := by
    simp only [polySphereRadialClass, ← map_add]
    congr 1
    ext q s
    simp
  rw [hadd]
  refine Lp.ext ?_
  filter_upwards [polySphereContinuousL2_ae_eq ⟨_, continuous_coord_smoothBlockDirac hU hf ρ hS
      (polyBlock m j)⟩,
    Lp.coeFn_smul (ρ j)⁻¹ (polySphereVecL2 m j (polySphereRadialClass m ρ _ _)),
    polySphereVecL2_polySphereRadialClass ρ j (h := fun x => smoothBlockAngular (polyBlock m j)
      f x + smoothBlockEuler (polyBlock m j) f x) _] with q h₁ h₂ h₃
  rw [h₂, Pi.smul_apply, h₃]
  simp only [polySphereRadialClass] at ⊢
  rw [h₁]
  simp only [ContinuousMap.coe_mk, smoothBlockDirac_polySphereRadialPoint hρ q f, map_smul]

/-- **`Π_{(k)} ∂_{x_j}` on the product of spheres** ([DSS92, II.2.3.3, proof of the Theorem,
pp. 237–238]), `m_j ≥ 1`, all `ρ_j ≠ 0`: for `f` of class `C¹` nearby,
`Π_{(k)} (∂_{x_j} f)|_ρ = ρ_j⁻¹ Ω_j (∑_σ λ_j(σ) P^σ_{(k)} f|_ρ + Π_{(k)} (E_j f)|_ρ)`, by (iii)
and (iv) of Lemma 2.3.2. -/
theorem starProjection_polySphereMonogenicL2_smoothBlockDirac (hm : ∀ j, 0 < m j)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    {ρ : Fin N → ℝ} (hρ : ∀ j, ρ j ≠ 0) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (k : Fin N → ℕ) (j : Fin N) :
    (polySphereMonogenicL2 m k).starProjection (polySphereRadialClass m ρ
        (smoothBlockDirac (polyBlock m j) f) (continuous_coord_smoothBlockDirac hU hf ρ hS _)) =
      (ρ j)⁻¹ • polySphereVecL2 m j
        (∑ σ, ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)) •
          (polySpherePieceL2 m σ k).starProjection (polySphereRadialClass m ρ f
            (hf.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS)) +
        (polySphereMonogenicL2 m k).starProjection (polySphereRadialClass m ρ
          (smoothBlockEuler (polyBlock m j) f)
          (continuous_coord_smoothBlockEuler hU hf ρ hS _))) := by
  rw [polySphereRadialClass_smoothBlockDirac hU hf hS (hρ j), map_smul,
    starProjection_polySphereMonogenicL2_polySphereVecL2 hm, map_add,
    starProjection_polySphereMonogenicL2_smoothBlockAngular hm hU hf ρ hρ hS k j]

/-- `∂ₓ = ∑_j ∂_{x_j}` on restrictions to the product of spheres. -/
theorem polySphereRadialClass_smoothDirac
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (ρ : Fin N → ℝ) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U) :
    polySphereRadialClass m ρ (smoothDirac f) (continuous_coord_smoothDirac hU hf ρ hS) =
      ∑ j, polySphereRadialClass m ρ (smoothBlockDirac (polyBlock m j) f)
        (continuous_coord_smoothBlockDirac hU hf ρ hS _) := by
  simp only [polySphereRadialClass, ← map_sum]
  congr 1
  ext q s
  simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply]
  have hcover : ∀ i, ∃ j, i ∈ polyBlock m j := fun i => by
    obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
    exact ⟨j, mem_polyBlock.2 ⟨r, rfl⟩⟩
  have hsum : smoothDirac f (polySphereRadialPoint m ρ q) =
      ∑ c, smoothBlockDirac (polyBlock m c) f (polySphereRadialPoint m ρ q) := by
    simp only [smoothDirac, smoothBlockDirac, euclideanCliffordGenerator, smul_eq_mul]
    exact sum_eq_sum_blocks (polyBlock m) (polyBlock_disjoint m) hcover _
  rw [hsum, map_sum, Finset.sum_apply]

/-- **The Laurent system in `L₂(S; V)`** ([DSS92, II.2.3.3–2.3.4, pp. 237–239]), `m_j ≥ 1`, all
`ρ_j ≠ 0`: for `f` monogenic near the product of spheres of radii `ρ_j`, the components satisfy
`∑_j ρ_j⁻¹ Ω_j (∑_σ λ_j(σ) P^σ_{(k)} f|_ρ + Π_{(k)} (E_j f)|_ρ) = 0`, i.e.
`Π_{(k)} ∂ₓ f = 0` written through `∂_{x_j} = ω_j(∂_{r_j} + Γ_{ω_j}/r_j)`. -/
theorem sum_polySphereVecL2_eq_zero_of_smoothDirac_eq_zero (hm : ∀ j, 0 < m j)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (hD : ∀ x ∈ U, smoothDirac f x = 0)
    {ρ : Fin N → ℝ} (hρ : ∀ j, ρ j ≠ 0) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (k : Fin N → ℕ) :
    ∑ j, (ρ j)⁻¹ • polySphereVecL2 m j
        (∑ σ, ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)) •
          (polySpherePieceL2 m σ k).starProjection (polySphereRadialClass m ρ f
            (hf.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS)) +
        (polySphereMonogenicL2 m k).starProjection (polySphereRadialClass m ρ
          (smoothBlockEuler (polyBlock m j) f)
          (continuous_coord_smoothBlockEuler hU hf ρ hS _))) = 0 := by
  have h0 : polySphereRadialClass m ρ (smoothDirac f) (continuous_coord_smoothDirac hU hf ρ hS)
      = 0 := by
    simp only [polySphereRadialClass]
    have : (⟨_, continuous_coord_smoothDirac hU hf ρ hS⟩ :
        C(PolySphere m, EuclideanCliffordCoordinates (polyDim m))) = 0 := by
      ext q s
      simp [hD _ (hS q)]
    rw [this, map_zero]
  have h := congrArg (polySphereMonogenicL2 m k).starProjection
    (polySphereRadialClass_smoothDirac hU hf ρ hS)
  rw [h0, map_zero, map_sum] at h
  simp only [starProjection_polySphereMonogenicL2_smoothBlockDirac hm hU hf hρ hS k] at h
  exact h.symm

end CliffordAnalysis
