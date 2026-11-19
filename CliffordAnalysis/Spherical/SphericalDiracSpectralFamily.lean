/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalDiracL2
public import ClassicalAnalysis.Operator.DiagonalFunctionalCalculus

/-!
# The spectral family of the spherical Dirac operator

[DSS92, II.1.3, pp. 166–167] proves `Γ` essentially self-adjoint on `L²(Sᵐ; V)` through the
family of projections `U_λ f = ∑_{−k ≤ λ} P(k) f` for `λ ≤ 0` and `U_λ f = U₀ f + ∑_{k+m ≤ λ} Q(k) f`
for `λ > 0`, `P(k)`, `Q(k)` the projections onto `M_k` and `ω M_k`: it shows `U_λ² = U_λ* = U_λ`,
`U_λ U_μ = U_{min(λ, μ)}`, `U_λ → 0` as `λ → −∞` and `U_λ → 1` as `λ → +∞` strongly, and `λ ↦ U_λ`
continuous from the right, so that `(U_λ)` is a spectral family and `Γ = ∫ λ dU_λ`. In
`L²(σ; Cl_{0,n})`, `m = n − 1`, with `Γ` the diagonal operator `sphereAngularL2` of eigenvalues `−k`
on `M_k` and `k + n − 1` on `ω M_k`:

* `sphereAngularSpectralFamily` — `U_λ f = ∑_{μᵢ ≤ λ} Pᵢ f` over the pieces of
  `sphericalDiracPiece_isHilbertSum`, the source's family (`spectralFamily`,
  `ClassicalAnalysis/Operator/DiagonalSpectralFamily.lean`).
* `starProjection_sphereAngularSpectralFamily_inl`, `_inr` — its projections onto `M_k` and
  `ω M_k`: `P(k) U_λ f = P(k) f` for `−k ≤ λ`, `Q(k) U_λ f = Q(k) f` for `k + n − 1 ≤ λ`, else `0`.
* `sphereAngularSpectralFamily_sphereAngularSpectralFamily`, `inner_sphereAngularSpectralFamily_left`,
  `tendsto_sphereAngularSpectralFamily_atBot`, `tendsto_sphereAngularSpectralFamily_atTop`,
  `continuousWithinAt_sphereAngularSpectralFamily` — **`(U_λ)` is a spectral family**.

* `sphereAngularSpectralMeasure_Iic`, `integral_id_sphereAngularSpectralMeasure` — **`Γ = ∫ λ dU_λ`** in the
  weak form: the spectral measure `μ_f = ∑ᵢ ‖Pᵢ f‖² δ_{μᵢ}` has `μ_f((−∞, λ]) = ‖U_λ f‖²` and
  `⟪Γ f, f⟫ = ∫ λ dμ_f(λ)` for `f` in the domain of `Γ` (`ClassicalAnalysis/Operator/DiagonalFunctionalCalculus.lean`).

## Deviations from the source

The integral `Γ = ∫ λ dU_λ` is stated weakly, through the measures `d⟪U_λ f, f⟫ = d‖U_λ f‖²`; `Γ` is the
diagonal operator `T f = ∑ᵢ μᵢ Pᵢ f` (`hasSum_sphereAngularL2`), the same decomposition.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- **The spectral family of `Γ`** [DSS92, II.1.3, p. 166]: `U_λ f = ∑_{μᵢ ≤ λ} Pᵢ f`, `μ = −k` on
`M_k` and `k + n − 1` on `ω M_k`. -/
def sphereAngularSpectralFamily (n : ℕ) (lam : ℝ) (f : CliffordSphereL2 n) : CliffordSphereL2 n :=
  spectralFamily (sphericalDiracPiece n) (sphericalDiracEigenvalue n) lam f

/-- `P(k) U_λ f = P(k) f` for `−k ≤ λ`, else `0`. -/
theorem starProjection_sphereAngularSpectralFamily_inl (lam : ℝ) (f : CliffordSphereL2 n) (k : ℕ) :
    (sphericalMonogenicL2 n k).starProjection (sphereAngularSpectralFamily n lam f) =
      if -(k : ℝ) ≤ lam then (sphericalMonogenicL2 n k).starProjection f else 0 :=
  starProjection_spectralFamily sphericalDiracPiece_isHilbertSum _ lam f (.inl k)

/-- `Q(k) U_λ f = Q(k) f` for `k + n − 1 ≤ λ`, else `0`. -/
theorem starProjection_sphereAngularSpectralFamily_inr (lam : ℝ) (f : CliffordSphereL2 n) (k : ℕ) :
    (sphericalMonogenicPositionL2 n k).starProjection (sphereAngularSpectralFamily n lam f) =
      if (k + n : ℝ) - 1 ≤ lam then (sphericalMonogenicPositionL2 n k).starProjection f else 0 :=
  starProjection_spectralFamily sphericalDiracPiece_isHilbertSum _ lam f (.inr k)

/-- `U_λ U_ν = U_{min(λ, ν)}`. -/
theorem sphereAngularSpectralFamily_sphereAngularSpectralFamily (lam nu : ℝ) (f : CliffordSphereL2 n) :
    sphereAngularSpectralFamily n lam (sphereAngularSpectralFamily n nu f) =
      sphereAngularSpectralFamily n (min lam nu) f :=
  spectralFamily_spectralFamily sphericalDiracPiece_isHilbertSum _ lam nu f

/-- `⟪U_λ f, g⟫ = ⟪f, U_λ g⟫`. -/
theorem inner_sphereAngularSpectralFamily_left (lam : ℝ) (f g : CliffordSphereL2 n) :
    inner ℝ (sphereAngularSpectralFamily n lam f) g = inner ℝ f (sphereAngularSpectralFamily n lam g) :=
  inner_spectralFamily_left sphericalDiracPiece_isHilbertSum _ lam f g

/-- `U_λ f → 0` as `λ → −∞`. -/
theorem tendsto_sphereAngularSpectralFamily_atBot (f : CliffordSphereL2 n) :
    Tendsto (fun lam => sphereAngularSpectralFamily n lam f) atBot (𝓝 0) :=
  tendsto_spectralFamily_atBot sphericalDiracPiece_isHilbertSum _ f

/-- `U_λ f → f` as `λ → +∞`. -/
theorem tendsto_sphereAngularSpectralFamily_atTop (f : CliffordSphereL2 n) :
    Tendsto (fun lam => sphereAngularSpectralFamily n lam f) atTop (𝓝 f) :=
  tendsto_spectralFamily_atTop sphericalDiracPiece_isHilbertSum _ f

/-- `λ ↦ U_λ f` is continuous from the right. -/
theorem continuousWithinAt_sphereAngularSpectralFamily (lam₀ : ℝ) (f : CliffordSphereL2 n) :
    ContinuousWithinAt (fun lam => sphereAngularSpectralFamily n lam f) (Set.Ici lam₀) lam₀ :=
  continuousWithinAt_spectralFamily sphericalDiracPiece_isHilbertSum _ lam₀ f

/-- The spectral measure `μ_f = ∑ᵢ ‖Pᵢ f‖² δ_{μᵢ}` of `f` for `Γ`. -/
def sphereAngularSpectralMeasure (n : ℕ) (f : CliffordSphereL2 n) : MeasureTheory.Measure ℝ :=
  spectralMeasure (sphericalDiracPiece n) (sphericalDiracEigenvalue n) f

/-- `μ_f((−∞, λ]) = ‖U_λ f‖²`. -/
theorem sphereAngularSpectralMeasure_Iic (lam : ℝ) (f : CliffordSphereL2 n) :
    sphereAngularSpectralMeasure n f (Set.Iic lam) =
      ENNReal.ofReal (‖sphereAngularSpectralFamily n lam f‖ ^ 2) :=
  spectralMeasure_Iic sphericalDiracPiece_isHilbertSum _ lam f

/-- **`Γ = ∫ λ dU_λ`** [DSS92, II.1.3, p. 166], weakly: `⟪Γ f, f⟫ = ∫ λ dμ_f(λ)` for `f` in the domain of `Γ`. -/
theorem integral_id_sphereAngularSpectralMeasure (f : (sphereAngularL2 n).domain) :
    ∫ t, t ∂(sphereAngularSpectralMeasure n (f : CliffordSphereL2 n)) =
      inner ℝ (sphereAngularL2 n f) (f : CliffordSphereL2 n) :=
  integral_id_spectralMeasure sphericalDiracPiece_isHilbertSum _ f

end CliffordAnalysis
