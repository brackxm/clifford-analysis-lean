/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolyaxialDomainKernel

/-!
# `[Π_{(k)}, ∂_{r_j}] = 0` on `Ω_D` for `C¹` functions

[DSS92, II.2.3.2, Lemma (i), p. 236]: on `L₂(Ω; V) ∩ C(Ω; V)`, `[Π_{(k)}, ∂_{r_j}] = 0`, from the
integral representation (2.5). For `f₀ ∈ C¹(ℝ^m; V)`:

* `polyPolarReal`, `hasDerivAt_polyPolarReal` — `(r, ω) ↦ (r_1ω_1, …, r_Nω_N)` for real radii,
  with `∂_{r_j}(r_1ω_1, …, r_Nω_N) = ω_j` (`polyBlockDir`, the vector `ω_j` of the block `j`).
* `polyKernelRep` — the integral form
  `Π_{(k)} f₀ (r, ω) = ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f₀(r_1η_1, …, r_Nη_N) dΣ(η)` (2.5).
* `hasDerivAt_polyKernelRep` — **(i)**: `∂_{r_j} Π_{(k)} f₀ (r, ω) = Π_{(k)}(∂_{r_j} f₀)(r, ω)`
  for every `r` and `ω`, `∂_{r_j} f₀(rη) = Df₀(rη)(η_j)` the radial derivative in the block `j`.
* `polyDomainMonogenicProjection_ae_eq_polyKernelRep` — if `f ∈ L₂(Ω_D; V)` is represented on
  `Ω_D` by `f₀`, then `Π_{(k)} f (x) = Π_{(k)} f₀ (r(x), ω(x))` for almost every `x ∈ Ω_D`, so
  `Π_{(k)} f` has the representative `Π_{(k)} f₀` in polar coordinates, which (i) differentiates.

## Deviations from the source

`f₀` is `C¹` on all of `ℝ^m`, where the source's `f` is continuous (in the source's notation
`𝓔`, smooth) on `Ω`; the commutation is for the integral representative, the `L₂` class of
`Π_{(k)} f` having no pointwise derivative. `V = Cl_{0,m}`, `m_j ≥ 1`, and the identification
with `Π_{(k)}` needs `2k_j + m_j − 2 ≠ 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

variable (m) in
/-- **Polar coordinates with real radii**, `(r, ω) ↦ (r_1ω_1, …, r_Nω_N)`. -/
def polyPolarReal (r : Fin N → ℝ) (ω : PolySphere m) : EuclideanPoint (polyDim m) :=
  polyFlattenEquiv m fun j => r j • euclideanSpaceEquiv (m j) (ω j)

theorem continuous_polyPolarReal :
    Continuous fun p : (Fin N → ℝ) × PolySphere m => polyPolarReal m p.1 p.2 := by
  unfold polyPolarReal
  refine (continuous_polyFlattenEquiv m).comp (continuous_pi fun j => ?_)
  exact ((continuous_apply j).comp continuous_fst).smul
    ((euclideanSpaceEquiv (m j)).continuous.comp
      (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd)))

variable (m) in
/-- The vector `ω_j` of the block `j`, as a point of `ℝ^m`. -/
def polyBlockDir (j : Fin N) (ω : PolySphere m) : EuclideanPoint (polyDim m) :=
  polyFlattenEquiv m fun j' => (Pi.single j 1 : Fin N → ℝ) j' • euclideanSpaceEquiv (m j') (ω j')

theorem continuous_polyBlockDir (j : Fin N) : Continuous (polyBlockDir m j) := by
  unfold polyBlockDir
  refine (continuous_polyFlattenEquiv m).comp (continuous_pi fun j' => ?_)
  exact (continuous_const (y := (Pi.single j 1 : Fin N → ℝ) j')).smul
    ((euclideanSpaceEquiv (m j')).continuous.comp (continuous_subtype_val.comp
      (continuous_apply j' : Continuous fun ω : PolySphere m => ω j')))

/-- **`∂_{r_j}(r_1ω_1, …, r_Nω_N) = ω_j`.** -/
theorem hasDerivAt_polyPolarReal (r : Fin N → ℝ) (j : Fin N) (ω : PolySphere m) (t : ℝ) :
    HasDerivAt (fun t => polyPolarReal m (Function.update r j t) ω) (polyBlockDir m j ω) t := by
  rw [hasDerivAt_pi]
  intro i
  obtain ⟨j', r', rfl⟩ := exists_polyIndex_eq m i
  simp only [polyPolarReal, polyBlockDir, polyFlattenEquiv_polyIndex, Pi.smul_apply, smul_eq_mul]
  exact (hasDerivAt_pi.1 (hasDerivAt_update r j t) j').mul_const _

/-- **The integral form (2.5)** of `Π_{(k)} f₀` in polar coordinates with real radii:
`∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f₀(r_1η_1, …, r_Nη_N) dΣ(η)`. -/
def polyKernelRep (k : Fin N → ℕ)
    (f₀ : EuclideanPoint (polyDim m) → EuclideanCliffordCoordinates (polyDim m))
    (r : Fin N → ℝ) (ω : PolySphere m) : EuclideanCliffordCoordinates (polyDim m) :=
  euclideanCliffordCoordinateEquiv (polyDim m)
    (∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
      polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) *
        (euclideanCliffordCoordinateEquiv (polyDim m)).symm (f₀ (polyPolarReal m r η))))

/-- **(i) for `C¹` functions** ([DSS92, II.2.3.2, Lemma (i), pp. 236–237]): for
`f₀ ∈ C¹(ℝ^m; V)`, every `r ∈ ℝᴺ`, `ω ∈ S` and block `j`,
`∂_{r_j} ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f₀(rη) dΣ(η) =
∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ ∂_{r_j}f₀(rη) dΣ(η)`, with `∂_{r_j} f₀(rη) = Df₀(rη)(η_j)`. -/
theorem hasDerivAt_polyKernelRep (k : Fin N → ℕ)
    {f₀ : EuclideanPoint (polyDim m) → EuclideanCliffordCoordinates (polyDim m)}
    (hf : ContDiff ℝ 1 f₀) (r : Fin N → ℝ) (j : Fin N) (ω : PolySphere m) :
    HasDerivAt (fun t => polyKernelRep k f₀ (Function.update r j t) ω)
      (euclideanCliffordCoordinateEquiv (polyDim m)
        (∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
          polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) *
            (euclideanCliffordCoordinateEquiv (polyDim m)).symm
              (fderiv ℝ f₀ (polyPolarReal m r η) (polyBlockDir m j η))))) (r j) := by
  have hγ : Continuous fun p : ℝ × PolySphere m =>
      polyPolarReal m (Function.update r j p.1) p.2 :=
    continuous_polyPolarReal.comp
      (((continuous_const.update j continuous_id).comp continuous_fst).prodMk continuous_snd)
  have h := hasDerivAt_polySphereKernelProjection k
    (f := fun t η => f₀ (polyPolarReal m (Function.update r j t) η))
    (f' := fun t η => fderiv ℝ f₀ (polyPolarReal m (Function.update r j t) η) (polyBlockDir m j η))
    (fun t => hf.continuous.comp (hγ.comp (continuous_const.prodMk continuous_id)))
    ((hf.continuous_fderiv one_ne_zero).comp hγ |>.clm_apply
      ((continuous_polyBlockDir j).comp continuous_snd))
    (fun t η => ((hf.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_polyPolarReal r j η t)) (r j) ω
  simp only [Function.update_eq_self] at h
  exact h

/-- **`Π_{(k)} f` has the representative `Π_{(k)} f₀` on `Ω_D`** ([DSS92, II.2.3.2, (2.5),
p. 236]), `m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0`: if `f ∈ L₂(Ω_D; V)` equals `f₀` almost everywhere on
`Ω_D`, then `Π_{(k)} f (x) = Π_{(k)} f₀ (r(x), ω(x))` for almost every `x ∈ Ω_D`, `(r(x), ω(x))`
the polar coordinates of `x`; `hasDerivAt_polyKernelRep` differentiates it in `r_j`. -/
theorem polyDomainMonogenicProjection_ae_eq_polyKernelRep {D : Set (Fin N → ℝ)}
    (hm : ∀ j, 0 < m j) (hD : MeasurableSet D) {k : Fin N → ℕ}
    (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) {f : PolyDomainL2 m D}
    {f₀ : EuclideanPoint (polyDim m) → EuclideanCliffordCoordinates (polyDim m)}
    (hf : (f : EuclideanPoint (polyDim m) → _) =ᵐ[volume.restrict (polyDomain m D)]
      fun x => cliffordCoordinatesEuclideanEquiv (polyDim m) (f₀ x)) :
    (polyDomainMonogenicProjection hm hD k f : EuclideanPoint (polyDim m) → _)
      =ᵐ[volume.restrict (polyDomain m D)] fun x =>
        cliffordCoordinatesEuclideanEquiv (polyDim m) (polyKernelRep k f₀
          (fun j => ((polyPolarInv m (polyPolarBase hm) x).1 j : ℝ))
          (polyPolarInv m (polyPolarBase hm) x).2) := by
  have hq := (measurePreserving_polyPolarInv hm hD (polyPolarBase hm)).quasiMeasurePreserving
  -- `f ∘ Φ = f₀ ∘ Φ` on almost every fibre
  have hF := Measure.ae_ae_of_ae_prod
    ((measurePreserving_polyPolar_restrict hm hD).quasiMeasurePreserving.ae_eq_comp hf)
  filter_upwards [polyDomainMonogenicProjection_ae_eq_kernel hm hD hc f,
    hq.ae (Measure.quasiMeasurePreserving_fst.ae hF)] with x h₁ h₂
  rw [h₁]
  simp only [polyKernelRep]
  have hσ : ∀ σ, cliffordCoordIntegral (polySphereMeasure m) (fun η =>
      polySphereMonogenicKernel m k (polyPolarInv m (polyPolarBase hm) x).2 η *
        (cliffordConj (polySphereSign m σ η) * polyDomainClifford f
          (polyPolar m ((polyPolarInv m (polyPolarBase hm) x).1, η)))) =
      cliffordCoordIntegral (polySphereMeasure m) (fun η =>
        polySphereMonogenicKernel m k (polyPolarInv m (polyPolarBase hm) x).2 η *
          (cliffordConj (polySphereSign m σ η) *
            (euclideanCliffordCoordinateEquiv (polyDim m)).symm (f₀ (polyPolarReal m
              (fun j => ((polyPolarInv m (polyPolarBase hm) x).1 j : ℝ)) η)))) := fun σ =>
    cliffordCoordIntegral_congr_ae (h₂.mono fun η hη => by
      simp only [Function.comp_apply] at hη
      simp only [polyDomainClifford]
      rw [hη, ContinuousLinearEquiv.symm_apply_apply]
      rfl)
  simp only [hσ]

end CliffordAnalysis
