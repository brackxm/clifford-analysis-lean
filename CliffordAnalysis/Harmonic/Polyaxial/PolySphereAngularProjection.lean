/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereAngularSelfAdjoint
public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereFibreL2

/-!
# `[Π_{(k)}, Γ_{ω_j}] = 0` for `C¹` functions

[DSS92, II.2.3.2, Lemma (iii), p. 236]: `Π_{(k)}` commutes with `Γ_{ω_j}`; the proof (p. 237)
uses that the spaces of `M_{(k)}` are eigenspaces of the `Γ_{ω_j}`. On a product of spheres of
radii `ρ_j ≠ 0`, for `g` of class `C¹` nearby:

* `inner_polySphereRadialClass` — the `L₂(S; V)` pairing of the restrictions of two functions
  to the product of spheres of radii `ρ_j` is `∫_S [f̄ g]₀ dΣ`.
* `continuous_coord_smoothBlockAngular` — `Γ_{ω_j} g` is continuous on the product.
* `starProjection_polySpherePieceL2_smoothBlockAngular` — **(iii) for `C¹` functions**:
  `P^σ_{(k)} (Γ_{ω_j} g)|_ρ = λ_j P^σ_{(k)} g|_ρ` with `λ_j = (−1)^{σ_j+1} k_j + σ_j (m_j − 1)`,
  the eigenvalue of `Γ_{ω_j}` on `x^σ M⁺_{(k)}`. Each element of `M^σ_{(k)}` is the restriction of
  an eigenfunction `x^σ P` of `Γ_{ω_j}`, and `Γ_{ω_j}` is symmetric on the product of spheres
  (`integral_scalar_smoothBlockAngular`).
* `starProjection_polySphereMonogenicL2_smoothBlockAngular` — hence
  `Π_{(k)} (Γ_{ω_j} g)|_ρ = ∑_σ λ_j(σ) P^σ_{(k)} g|_ρ = Γ_{ω_j} Π_{(k)} g|_ρ`.

## Deviations from the source

The source states (iii) on `L₂(Ω; V) ∩ C(Ω; V)`; here `g` is `C¹` near one product of spheres
and the statement is on that product, the radii `ρ_j` nonzero. `Γ_{ω_j} Π_{(k)} g` is written
as `∑_σ λ_j(σ) P^σ_{(k)} g`, `Γ_{ω_j}` acting on `M^σ_{(k)}` by `λ_j(σ)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

variable (m) in
/-- The restriction `q ↦ h(ρ_1q_1, …, ρ_Nq_N)` of `h`, continuous on the product of spheres of
radii `ρ_j`, as a class in `L₂(S; V)`. -/
def polySphereRadialClass (ρ : Fin N → ℝ)
    (h : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m))
    (hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (h (polySphereRadialPoint m ρ q))) : PolySphereL2 m :=
  polySphereContinuousL2 m ⟨_, hc⟩

theorem inner_polySphereRadialClass (ρ : Fin N → ℝ)
    {f g : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hf : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (f (polySphereRadialPoint m ρ q)))
    (hg : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (g (polySphereRadialPoint m ρ q))) :
    ⟪polySphereRadialClass m ρ f hf, polySphereRadialClass m ρ g hg⟫ =
      ∫ q, cliffordScalarCoord (polyDim m) (cliffordConj (f (polySphereRadialPoint m ρ q)) *
        g (polySphereRadialPoint m ρ q)) ∂polySphereMeasure m := by
  rw [polySphereRadialClass, polySphereRadialClass, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [polySphereContinuousL2_ae_eq ⟨_, hf⟩, polySphereContinuousL2_ae_eq ⟨_, hg⟩]
    with q h₁ h₂
  rw [h₁, h₂]
  exact inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv _ _

/-- `Γ_{ω_j} g` is continuous on the product of spheres, `g` of class `C¹` nearby. -/
theorem continuous_coord_smoothBlockAngular
    {g : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (g y)) U)
    (ρ : Fin N → ℝ) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U) (S : Finset (Fin (polyDim m))) :
    Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (smoothBlockAngular S g (polySphereRadialPoint m ρ q)) := by
  have hcP := continuous_polySphereRadialPoint (m := m) ρ
  have hd : ∀ q, DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (g y))
      (polySphereRadialPoint m ρ q) := fun q =>
    (hg.contDiffAt (hU.mem_nhds (hS q))).differentiableAt one_ne_zero
  have heq : (fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (smoothBlockAngular S g (polySphereRadialPoint m ρ q))) = fun q =>
      -(1 / 2 : ℝ) • ∑ a ∈ S, ∑ b ∈ S, euclideanCliffordCoordinateEquiv (polyDim m)
        (euclideanCliffordGenerator a * euclideanCliffordGenerator b *
          polyAngularDeriv a b g (polySphereRadialPoint m ρ q)) := by
    funext q
    rw [smoothBlockAngular_eq_sum_polyAngularDeriv S (hd q), map_smul, map_sum]
    simp only [map_sum]
  have hterm : ∀ a b, Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (euclideanCliffordGenerator a * euclideanCliffordGenerator b *
        polyAngularDeriv a b g (polySphereRadialPoint m ρ q)) := by
    intro a b
    have hL : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
        (polyAngularDeriv a b g (polySphereRadialPoint m ρ q)) := by
      simp only [polyAngularDeriv, LinearEquiv.apply_symm_apply]
      exact ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous hcP hS).clm_apply
        ((continuous_polyAngularField _ _).comp hcP)
    exact continuous_coord_mul (F := fun _ : PolySphere m =>
      euclideanCliffordGenerator a * euclideanCliffordGenerator b) continuous_const hL
  rw [heq]
  exact (continuous_finsetSum S fun a _ => continuous_finsetSum S fun b _ =>
    hterm a b).const_smul (-(1 / 2 : ℝ))

/-- **(iii) for `C¹` functions** ([DSS92, II.2.3.2, Lemma (iii), pp. 236–237]): for
`g` of class `C¹` near the product of spheres of radii `ρ_j ≠ 0`,
`P^σ_{(k)} (Γ_{ω_j} g)|_ρ = λ_j P^σ_{(k)} g|_ρ`, `λ_j = (−1)^{σ_j+1} k_j + σ_j (m_j − 1)`. -/
theorem starProjection_polySpherePieceL2_smoothBlockAngular
    {g : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (g y)) U)
    (ρ : Fin N → ℝ) (hρ : ∀ j, ρ j ≠ 0) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (σ : Fin N → Bool) (k : Fin N → ℕ) (j : Fin N) :
    (polySpherePieceL2 m σ k).starProjection (polySphereRadialClass m ρ
        (smoothBlockAngular (polyBlock m j) g)
        (continuous_coord_smoothBlockAngular hU hg ρ hS _)) =
      ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)) •
        (polySpherePieceL2 m σ k).starProjection (polySphereRadialClass m ρ g
          (hg.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS)) := by
  set lam : ℝ := (-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Submodule.starProjection_apply_eq_zero_iff]
  rw [Submodule.mem_orthogonal]
  intro v hv
  obtain ⟨P, hP, rfl⟩ := mem_polySpherePieceL2.1 hv
  -- the eigenfunction `x^σ P`
  have hψ : smoothBlockAngular (polyBlock m j)
      (cliffordPolynomialRealize (polyDim m) (blockPositionMonomial (polyBlock m) σ P)) =
      fun x => lam • cliffordPolynomialRealize (polyDim m)
        (blockPositionMonomial (polyBlock m) σ P) x := by
    rw [smoothBlockAngular_cliffordPolynomialRealize, blockAngular_blockPositionMonomial
      (polyBlock m) (polyBlock_disjoint m) k (fun j => (hP j).1) (fun j => (hP j).2) σ j]
    funext x
    rw [map_smul]
    simp only [polyBlock, Finset.card_map, Finset.card_univ, Fintype.card_fin, lam]
    rfl
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = blockPositionMonomial (polyBlock m) σ P := ⟨_, rfl⟩
  rw [← hψdef] at hψ ⊢
  have hE : ∀ j, blockEuler (polyBlock m j) ψ = ((k j + (σ j).toNat : ℕ) : ℝ) • ψ := fun j => by
    rw [hψdef]
    exact blockEuler_blockPositionMonomial (polyBlock m) (polyBlock_disjoint m) k
      (fun j => (hP j).2) σ j
  have hψc : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m)
      (cliffordPolynomialRealize (polyDim m) ψ y)) U :=
    ((cliffordPolynomialRealize_smooth ψ).of_le (by simp)).contDiffOn
  have hψcont : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (cliffordPolynomialRealize (polyDim m) ψ (polySphereRadialPoint m ρ q)) :=
    hψc.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS
  have hrad : polySphereRadialClass m ρ (cliffordPolynomialRealize (polyDim m) ψ) hψcont =
      (∏ j, ρ j ^ (k j + (σ j).toNat)) • polySphereRestrictL2 m ψ := by
    rw [← polySphereRadialRestrictL2_of_blockEuler ρ hE]
    rfl
  have hc : (∏ j, ρ j ^ (k j + (σ j).toNat)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hρ j)
  have hR : polySphereRestrictL2 m ψ = (∏ j, ρ j ^ (k j + (σ j).toNat))⁻¹ •
      polySphereRadialClass m ρ (cliffordPolynomialRealize (polyDim m) ψ) hψcont := by
    rw [hrad, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hsym := integral_scalar_smoothBlockAngular hU hψc hg ρ hS j
  rw [hψ] at hsym
  simp only [map_smul, smul_mul_assoc, smul_eq_mul] at hsym
  rw [integral_const_mul] at hsym
  rw [hR, inner_smul_left, inner_sub_right, inner_smul_right, inner_polySphereRadialClass,
    inner_polySphereRadialClass, ← hsym]
  simp

/-- **`Π_{(k)} Γ_{ω_j} = Γ_{ω_j} Π_{(k)}` for `C¹` functions** ([DSS92, II.2.3.2, Lemma (iii),
pp. 236–237]), `m_j ≥ 1`: on the product of spheres of radii `ρ_j ≠ 0`,
`Π_{(k)} (Γ_{ω_j} g)|_ρ = ∑_σ λ_j(σ) P^σ_{(k)} g|_ρ`, the action of `Γ_{ω_j}` on
`Π_{(k)} g|_ρ = ∑_σ P^σ_{(k)} g|_ρ`. -/
theorem starProjection_polySphereMonogenicL2_smoothBlockAngular (hm : ∀ j, 0 < m j)
    {g : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (g y)) U)
    (ρ : Fin N → ℝ) (hρ : ∀ j, ρ j ≠ 0) (hS : ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (k : Fin N → ℕ) (j : Fin N) :
    (polySphereMonogenicL2 m k).starProjection (polySphereRadialClass m ρ
        (smoothBlockAngular (polyBlock m j) g)
        (continuous_coord_smoothBlockAngular hU hg ρ hS _)) =
      ∑ σ, ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)) •
        (polySpherePieceL2 m σ k).starProjection (polySphereRadialClass m ρ g
          (hg.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS)) := by
  rw [starProjection_polySphereMonogenicL2_eq_sum hm]
  exact Finset.sum_congr rfl fun σ _ =>
    starProjection_polySpherePieceL2_smoothBlockAngular hU hg ρ hρ hS σ k j

end CliffordAnalysis
