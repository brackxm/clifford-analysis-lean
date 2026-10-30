/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalDiracSpectrum
public import CliffordAnalysis.Spherical.SphericalDiracSpectralFamily

/-!
# Functions of the spherical Dirac operator

[DSS92, II.1.3, p. 171]: since `Γ` is self-adjoint with pure point spectrum, for a real Borel function
`φ` the operator `φ(Γ) = ∫ φ(λ) dU_λ` is self-adjoint, with spectral family `∫_{φ ≤ ν} dU_λ`; for a
polynomial it is `∑ⱼ aⱼ Γʲ` (Theorem 1.3.7). Here `φ(Γ)` is the diagonal operator along
`L²(σ; Cl_{0,n}) = ⨁̂ M_k ⊕ ⨁̂ ω M_k` with eigenvalues `φ(−k)`, `φ(k + n − 1)`, for any real `φ`.

* `sphereAngularFunL2` — `φ(Γ)`; `sphereAngularFunL2_id`, `sphereAngularFunL2_eval` — `id(Γ) = Γ`
  and `p(Γ)` for polynomials.
* `isSelfAdjoint_sphereAngularFunL2` — **`φ(Γ)` is self-adjoint**, for every real `φ`.
* `linearPMapPointSpectrum_sphereAngularFunL2` — `σ_p(φ(Γ)) = φ(σ_p(Γ))`, `n ≥ 2`.
* `inner_sphereAngularFunL2` — **`⟪φ(Γ) f, f⟫ = ∫ φ dμ_f`** for measurable `φ` and `f` in the domain,
  `μ_f` the spectral measure of `Γ`: the weak form of `φ(Γ) = ∫ φ(λ) dU_λ`.
* `sphereAngularFunL2_spectralFamily` — the spectral family of `φ(Γ)` is `1_{φ ≤ ν}(Γ)`.

The source requires `|φ(λ)| → ∞` as `λ → ±∞`; it is not needed here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-- **`φ(Γ)`** [DSS92, II.1.3, p. 171]: the diagonal operator along
`L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k` with eigenvalues `φ(−k)` on `M_k` and `φ(k + n − 1)` on `ω M_k`. -/
def sphereAngularFunL2 (n : ℕ) (φ : ℝ → ℝ) : CliffordSphereL2 n →ₗ.[ℝ] CliffordSphereL2 n :=
  diagonalOperator (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily
    (φ ∘ sphericalDiracEigenvalue n)

/-- `id(Γ) = Γ`. -/
theorem sphereAngularFunL2_id : sphereAngularFunL2 n id = sphereAngularL2 n := rfl

/-- For a polynomial, `φ(Γ)` is `p(Γ) = ∑ⱼ aⱼ Γʲ` (`sphereAngularPolyL2`). -/
theorem sphereAngularFunL2_eval (p : Polynomial ℝ) :
    sphereAngularFunL2 n (fun t => p.eval t) = sphereAngularPolyL2 n p := rfl

/-- **`φ(Γ)` is self-adjoint** for every real `φ` [DSS92, II.1.3, p. 171]. -/
theorem isSelfAdjoint_sphereAngularFunL2 (φ : ℝ → ℝ) : IsSelfAdjoint (sphereAngularFunL2 n φ) :=
  isSelfAdjoint_diagonalOperator _ sphericalDiracPiece_isHilbertSum

/-- `φ(Γ)` acts on `M_k` by `φ(−k)` and on `ω M_k` by `φ(k + n − 1)`. -/
theorem sphereAngularFunL2_of_mem (φ : ℝ → ℝ) {i : ℕ ⊕ ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalDiracPiece n i) :
    sphereAngularFunL2 n φ ⟨f, mem_diagonalDomain_of_mem sphericalDiracPiece_orthogonalFamily
      _ hf⟩ = φ (sphericalDiracEigenvalue n i) • f :=
  diagonalOperator_of_mem _ _ hf

/-- **The point spectrum of `φ(Γ)`** [DSS92, II.1.3, p. 171], `n ≥ 2`: `σ_p(φ(Γ)) = φ(σ_p(Γ))`. -/
theorem linearPMapPointSpectrum_sphereAngularFunL2 (hn : 2 ≤ n) (φ : ℝ → ℝ) :
    linearPMapPointSpectrum (sphereAngularFunL2 n φ) =
      φ '' linearPMapPointSpectrum (sphereAngularL2 n) := by
  rw [sphereAngularFunL2, sphereAngularL2,
    linearPMapPointSpectrum_diagonalOperator sphericalDiracPiece_isHilbertSum,
    linearPMapPointSpectrum_diagonalOperator sphericalDiracPiece_isHilbertSum]
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨_, ⟨i, sphericalDiracPiece_ne_bot hn i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, -, rfl⟩, rfl⟩
    exact ⟨i, sphericalDiracPiece_ne_bot hn i, rfl⟩

/-- **`⟪φ(Γ) f, f⟫ = ∫ φ dμ_f`** [DSS92, II.1.3, p. 171, `φ(Γ) = ∫ φ(λ) dU_λ`, in weak form], for
measurable `φ` and `f` in the domain of `φ(Γ)`, `μ_f = ∑ ‖P(k) f‖² δ_{−k} + ‖Q(k) f‖² δ_{k+n−1}` the
spectral measure of `Γ`. -/
theorem inner_sphereAngularFunL2 {φ : ℝ → ℝ} (hφ : Measurable φ)
    (f : (sphereAngularFunL2 n φ).domain) :
    inner ℝ (sphereAngularFunL2 n φ f) (f : CliffordSphereL2 n) =
      ∫ t, φ t ∂(sphereAngularSpectralMeasure n (f : CliffordSphereL2 n)) :=
  (integral_comp_spectralMeasure sphericalDiracPiece_isHilbertSum _ hφ f).symm

/-- **The spectral family of `φ(Γ)`** [DSS92, II.1.3, p. 171, `∫_{φ ≤ ν} dU_λ`]: `1_{φ ≤ ν}(Γ)`. -/
theorem sphereAngularFunL2_spectralFamily (φ : ℝ → ℝ) (nu : ℝ) (f : CliffordSphereL2 n) :
    spectralFamily (sphericalDiracPiece n) (φ ∘ sphericalDiracEigenvalue n) nu f =
      diagonalCalc (sphericalDiracPiece n) (sphericalDiracEigenvalue n)
        ((φ ⁻¹' Set.Iic nu).indicator fun _ => 1) f :=
  spectralFamily_comp sphericalDiracPiece_isHilbertSum _ φ nu f

end CliffordAnalysis
