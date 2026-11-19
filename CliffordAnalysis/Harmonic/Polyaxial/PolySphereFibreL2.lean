/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereKernelL2
public import ClassicalAnalysis.Operator.FibreHilbertSum

/-!
# The decomposition of `L₂(Ω̃ × S; V)` along `L₂(S; V) = ⨁̂_{(k)} M_{(k)}`

[DSS92, II.2.3.1, p. 235] writes an invariant domain `Ω ⊆ ℝ^{m_1} × ⋯ × ℝ^{m_n}` as `Ω̃ × S`,
`Ω̃` the set of radii `(r_1, …, r_n)`, `S = S^{m_1−1} × ⋯ × S^{m_n−1}`, defines `Π_{(k)} f` for
`f ∈ L₂(Ω; V)` by applying the projection `Π_{(k)}` of `L₂(S; V)` to almost every fibre
`f(r_1·, …, r_n·)`, observes from the integral representation (2.2) that `Π_{(k)} f` is measurable
on `Ω̃ × S`, and concludes the Lemma `f = ∑_{(k)} Π_{(k)} f`, the terms mutually orthogonal.
[DSS92, II.2.3.2, (2.4)–(2.5), p. 236] records `Π_{(k)} f = ∑_σ P^σ_{(k)} f` and, at fixed radii,
`P^σ_{(k)} f(r_1ω_1, …) = ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(r_1η_1, …) dΣ(η)`.

This file proves these on `L₂(μ × Σ; V)` (`PolyFibreL2`) for any σ-finite measure `μ` on a space
`X` of radii (in the source, `∏_j r_j^{m_j−1} dr_j` on `Ω̃`), by instantiating
`ClassicalAnalysis/Operator/FibreHilbertSum.lean` with `L₂(S; V) = ⨁̂_{(k)} M_{(k)}`
(`polySphereMonogenicL2_isHilbertSum`) and the integral forms of
`Harmonic/Polyaxial/PolySphereKernelL2.lean`.

* `polyFibreMonogenicL2`, `polyFibrePieceL2` — the subspaces of `L₂(μ × Σ; V)` with fibres in
  `M_{(k)}`, resp. `M^σ_{(k)}`; their orthogonal projections act fibrewise
  (`ae_l2Fibre_starProjection_polyFibreMonogenicL2`, `ae_l2Fibre_starProjection_polyFibrePieceL2`).
* `polyFibreMonogenicL2_isHilbertSum`, `hasSum_polyFibreMonogenicProjection`,
  `inner_polyFibreMonogenicProjection_eq_zero` — **the Lemma of II.2.3.1**: `f = ∑_{(k)} Π_{(k)} f`
  in `L₂(μ × Σ; V)`, the `Π_{(k)} f` mutually orthogonal, uniquely
  (`polyFibreMonogenicProjection_eq_of_hasSum`), with Parseval
  (`hasSum_norm_sq_polyFibreMonogenicProjection`); also `f = ∑_{σ,(k)} P^σ_{(k)} f`
  (`hasSum_polyFibrePieceProjection`).
* `starProjection_polyFibreMonogenicL2_eq_sum` — **(2.4)**: `Π_{(k)} f = ∑_σ P^σ_{(k)} f`, from
  `starProjection_polySphereMonogenicL2_eq_sum` on `S`.
* `polyFibrePieceProjection_ae_eq`, `polyFibreMonogenicProjection_ae_eq` — **(2.5)**: for almost
  every radius `x`, `P^σ_{(k)} f(x, ω) = ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(x, η) dΣ(η)` for almost
  every `ω`, and `Π_{(k)} f(x, ω) = ∑_σ` of these.

## Deviations from the source

As in `Harmonic/Polyaxial/PolySphereKernelL2.lean`: `V = Cl_{0,m}`, `m_j ≥ 1`, and the kernel formulas need
`2k_j + m_j − 2 ≠ 0`. The domain `Ω` is replaced by the product `X × S` with a measure `μ ⊗ Σ`,
the polar coordinates `x_j = r_j ω_j` being a separate change of variables; for the source's
`Ω`, `X = Ω̃` and `μ = ∏_j r_j^{m_j−1} dr_j`. The source's measurability argument through the
kernel is replaced by the measurability of the coefficients `x ↦ ⟪b, f(x, ·)⟫` against an
orthonormal basis `b` of `M_{(k)}` (`ae_l2Fibre_starProjection_fibreLift`), and its completeness
argument by a direct one (`fibreLift_iSup_topologicalClosure`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {N : ℕ} {m : Fin N → ℕ}

/-! ## The decomposition of `L₂(S; V)` used fibrewise -/

/-- **`Π_{(k)} = ∑_σ P^σ_{(k)}` on `L₂(S; V)`** ([DSS92, II.2.2, (2.3), p. 232]), `m_j ≥ 1`:
`M_{(k)}` is the orthogonal sum of the `M^σ_{(k)}`. -/
theorem starProjection_polySphereMonogenicL2_eq_sum (hm : ∀ j, 0 < m j) (k : Fin N → ℕ)
    (f : PolySphereL2 m) :
    (polySphereMonogenicL2 m k).starProjection f =
      ∑ σ, (polySpherePieceL2 m σ k).starProjection f := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun σ _ => (le_iSup (fun s => polySpherePieceL2 m s k) σ)
      (Submodule.starProjection_apply_mem _ f)) fun w hw => ?_
  refine Submodule.iSup_induction (fun s => polySpherePieceL2 m s k)
    (motive := fun w => ⟪f - ∑ σ, (polySpherePieceL2 m σ k).starProjection f, w⟫ = 0) hw
    (fun τ w hw => ?_) (inner_zero_right _) (fun w w' h h' => by rw [inner_add_right, h, h',
      add_zero])
  rw [inner_sub_left, sum_inner, Finset.sum_eq_single τ (fun σ _ hστ =>
    (polySpherePieceL2_isOrtho hm (Or.inl hστ)).inner_eq (Submodule.starProjection_apply_mem _ f)
      hw) (fun h => absurd (Finset.mem_univ τ) h),
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hw,
    sub_self]

/-! ## The subspaces of `L₂(μ × Σ; V)` -/

variable (μ m) in
/-- **`L₂(X × S; V)`** for the measure `μ ⊗ Σ`: in the source, `L₂(Ω; V)` in the coordinates
`Ω̃ × S` of [DSS92, II.2.3.1, p. 235], with `μ = ∏_j r_j^{m_j−1} dr_j` on the radii `Ω̃`. -/
abbrev PolyFibreL2 :=
  Lp (EuclideanSpace ℝ (Finset (Fin (polyDim m)))) 2 (μ.prod (polySphereMeasure m))

variable (μ m) in
/-- The elements of `L₂(μ × Σ; V)` with almost every fibre in `M_{(k)}`. -/
abbrev polyFibreMonogenicL2 (k : Fin N → ℕ) : Submodule ℝ (PolyFibreL2 μ m) :=
  fibreLift μ (polySphereMonogenicL2 m k)

variable (μ m) in
/-- The elements of `L₂(μ × Σ; V)` with almost every fibre in `M^σ_{(k)}`. -/
abbrev polyFibrePieceL2 (σ : Fin N → Bool) (k : Fin N → ℕ) : Submodule ℝ (PolyFibreL2 μ m) :=
  fibreLift μ (polySpherePieceL2 m σ k)

/-- **`Π_{(k)} f` is the fibrewise projection** ([DSS92, II.2.3.1, p. 235]): for almost every
`x`, `(Π_{(k)} f)(x, ·) = Π_{(k)} (f(x, ·))`. -/
theorem ae_l2Fibre_starProjection_polyFibreMonogenicL2 (k : Fin N → ℕ) (F : PolyFibreL2 μ m) :
    ∀ᵐ x ∂μ, l2Fibre ((polyFibreMonogenicL2 μ m k).starProjection F) x =
      (polySphereMonogenicL2 m k).starProjection (l2Fibre F x) :=
  ae_l2Fibre_starProjection_fibreLift _ F

/-- `P^σ_{(k)} f` is the fibrewise projection. -/
theorem ae_l2Fibre_starProjection_polyFibrePieceL2 (σ : Fin N → Bool) (k : Fin N → ℕ)
    (F : PolyFibreL2 μ m) :
    ∀ᵐ x ∂μ, l2Fibre ((polyFibrePieceL2 μ m σ k).starProjection F) x =
      (polySpherePieceL2 m σ k).starProjection (l2Fibre F x) :=
  ae_l2Fibre_starProjection_fibreLift _ F

/-! ## The Lemma of II.2.3.1 -/

/-- **`L₂(μ × Σ; V) = ⨁̂_{(k)} Π_{(k)} L₂(μ × Σ; V)`** ([DSS92, II.2.3.1, p. 235]), `m_j ≥ 1`. -/
theorem polyFibreMonogenicL2_isHilbertSum (hm : ∀ j, 0 < m j) :
    IsHilbertSum ℝ (fun k => polyFibreMonogenicL2 μ m k)
      fun k => (polyFibreMonogenicL2 μ m k).subtypeₗᵢ :=
  fibreLift_isHilbertSum _ (fun _ _ hkl => polySphereMonogenicL2_isOrtho hm hkl)
    (iSup_polySphereMonogenicL2_topologicalClosure hm).ge

/-- **The Lemma of II.2.3.1** ([DSS92, II.2.3.1, Lemma, p. 235]), `m_j ≥ 1`: every
`f ∈ L₂(μ × Σ; V)` is `f = ∑_{(k)} Π_{(k)} f`, convergent in `L₂(μ × Σ; V)`, with
`Π_{(k)} f` the fibrewise projection onto `M_{(k)}`. -/
theorem hasSum_polyFibreMonogenicProjection (hm : ∀ j, 0 < m j) (F : PolyFibreL2 μ m) :
    HasSum (fun k => (polyFibreMonogenicL2 μ m k).starProjection F) F :=
  hasSum_starProjection_of_isHilbertSum (polyFibreMonogenicL2_isHilbertSum hm) F

/-- **`Π_{(k)} ⊥ Π_{(l)}` for `(k) ≠ (l)`** ([DSS92, II.2.3.1, p. 235]), `m_j ≥ 1`. -/
theorem inner_polyFibreMonogenicProjection_eq_zero (hm : ∀ j, 0 < m j) {k l : Fin N → ℕ}
    (hkl : k ≠ l) (F G : PolyFibreL2 μ m) :
    ⟪(polyFibreMonogenicL2 μ m k).starProjection F,
      (polyFibreMonogenicL2 μ m l).starProjection G⟫ = 0 :=
  (fibreLift_isOrtho (polySphereMonogenicL2_isOrtho hm hkl)).inner_eq
    (Submodule.starProjection_apply_mem _ F) (Submodule.starProjection_apply_mem _ G)

/-- **The expansion is unique**: if `f = ∑_{(k)} f_{(k)}` with each `f_{(k)}` having almost all
fibres in `M_{(k)}`, then `f_{(k)} = Π_{(k)} f`. -/
theorem polyFibreMonogenicProjection_eq_of_hasSum (hm : ∀ j, 0 < m j)
    {g : (Fin N → ℕ) → PolyFibreL2 μ m} (hg : ∀ k, g k ∈ polyFibreMonogenicL2 μ m k)
    {F : PolyFibreL2 μ m} (hF : HasSum g F) (k : Fin N → ℕ) :
    (polyFibreMonogenicL2 μ m k).starProjection F = g k :=
  starProjection_eq_of_hasSum (polyFibreMonogenicL2_isHilbertSum hm).OrthogonalFamily hg hF k

/-- **Parseval on `X × S`**: `‖f‖² = ∑_{(k)} ‖Π_{(k)} f‖²`. -/
theorem hasSum_norm_sq_polyFibreMonogenicProjection (hm : ∀ j, 0 < m j) (F : PolyFibreL2 μ m) :
    HasSum (fun k => ‖(polyFibreMonogenicL2 μ m k).starProjection F‖ ^ 2) (‖F‖ ^ 2) :=
  hasSum_norm_sq_starProjection_of_isHilbertSum (polyFibreMonogenicL2_isHilbertSum hm) F

/-- **`L₂(μ × Σ; V) = ⨁̂_{σ,(k)} P^σ_{(k)} L₂(μ × Σ; V)`**, `m_j ≥ 1`. -/
theorem polyFibrePieceL2_isHilbertSum (hm : ∀ j, 0 < m j) :
    IsHilbertSum ℝ (fun t : (Fin N → Bool) × (Fin N → ℕ) => polyFibrePieceL2 μ m t.1 t.2)
      fun t => (polyFibrePieceL2 μ m t.1 t.2).subtypeₗᵢ :=
  fibreLift_isHilbertSum (fun t : (Fin N → Bool) × (Fin N → ℕ) => polySpherePieceL2 m t.1 t.2)
    (fun t t' htt => polySpherePieceL2_isOrtho hm (by
      by_contra! h
      exact htt (Prod.ext h.1 h.2)))
    (iSup_polySpherePieceL2_topologicalClosure hm).ge

/-- **`f = ∑_{σ,(k)} P^σ_{(k)} f`** in `L₂(μ × Σ; V)` ([DSS92, II.2.3.1–2.3.2, pp. 235–236]),
`m_j ≥ 1`. -/
theorem hasSum_polyFibrePieceProjection (hm : ∀ j, 0 < m j) (F : PolyFibreL2 μ m) :
    HasSum (fun t : (Fin N → Bool) × (Fin N → ℕ) =>
      (polyFibrePieceL2 μ m t.1 t.2).starProjection F) F :=
  hasSum_starProjection_of_isHilbertSum (polyFibrePieceL2_isHilbertSum hm) F

/-- **(2.4)** ([DSS92, II.2.3.2, (2.4), p. 236]), `m_j ≥ 1`: `Π_{(k)} f = ∑_σ P^σ_{(k)} f` in
`L₂(μ × Σ; V)`, fibre by fibre from `starProjection_polySphereMonogenicL2_eq_sum`. -/
theorem starProjection_polyFibreMonogenicL2_eq_sum (hm : ∀ j, 0 < m j) (k : Fin N → ℕ)
    (F : PolyFibreL2 μ m) :
    (polyFibreMonogenicL2 μ m k).starProjection F =
      ∑ σ, (polyFibrePieceL2 μ m σ k).starProjection F := by
  rw [← sub_eq_zero]
  refine eq_zero_of_ae_l2Fibre_eq_zero ?_
  have hσ : ∀ᵐ x ∂μ, ∀ σ, l2Fibre ((polyFibrePieceL2 μ m σ k).starProjection F) x =
      (polySpherePieceL2 m σ k).starProjection (l2Fibre F x) :=
    ae_all_iff.2 fun σ => ae_l2Fibre_starProjection_polyFibrePieceL2 σ k F
  filter_upwards [ae_l2Fibre_sub ((polyFibreMonogenicL2 μ m k).starProjection F)
      (∑ σ, (polyFibrePieceL2 μ m σ k).starProjection F),
    ae_l2Fibre_sum Finset.univ fun σ => (polyFibrePieceL2 μ m σ k).starProjection F,
    ae_l2Fibre_starProjection_polyFibreMonogenicL2 k F, hσ] with x h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, starProjection_polySphereMonogenicL2_eq_sum hm, sub_eq_zero]
  exact Finset.sum_congr rfl fun σ _ => (h₄ σ).symm

/-! ## (2.5): the kernel form on almost every fibre -/

/-- An element of `L₂(μ × Σ; V)` read as a Clifford-valued function on `X × S`. -/
def polyFibreClifford (F : PolyFibreL2 μ m) (z : X × PolySphere m) :
    EuclideanCliffordAlgebra (polyDim m) :=
  (euclideanCliffordCoordinateEquiv (polyDim m)).symm
    ((cliffordCoordinatesEuclideanEquiv (polyDim m)).symm (F z))

/-- The fibres, read as Clifford-valued functions, are the sections of `F`. -/
theorem ae_polySphereL2Clifford_l2Fibre (F : PolyFibreL2 μ m) :
    ∀ᵐ x ∂μ, polySphereL2Clifford (l2Fibre F x) =ᵐ[polySphereMeasure m]
      fun η => polyFibreClifford F (x, η) := by
  filter_upwards [ae_l2Fibre_ae_eq F] with x h
  filter_upwards [h] with η hη
  simp only [polySphereL2Clifford, polyFibreClifford, hη]

/-- **(2.5) on `L₂(μ × Σ; V)`** ([DSS92, II.2.3.2, (2.5), p. 236]), `m_j ≥ 1`,
`2k_j + m_j − 2 ≠ 0`: for almost every `x`,
`P^σ_{(k)} f(x, ω) = ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(x, η) dΣ(η)` for almost every `ω ∈ S`. -/
theorem polyFibrePieceProjection_ae_eq (hm : ∀ j, 0 < m j) {k : Fin N → ℕ}
    (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (σ : Fin N → Bool) (F : PolyFibreL2 μ m) :
    ∀ᵐ x ∂μ, (fun ω => (polyFibrePieceL2 μ m σ k).starProjection F (x, ω)) =ᵐ[polySphereMeasure m]
      fun ω => cliffordCoordinatesEuclideanEquiv (polyDim m)
        (euclideanCliffordCoordinateEquiv (polyDim m)
          (polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
            polySphereMonogenicKernel m k ω η *
              (cliffordConj (polySphereSign m σ η) * polyFibreClifford F (x, η)))) := by
  filter_upwards [ae_l2Fibre_ae_eq ((polyFibrePieceL2 μ m σ k).starProjection F),
    ae_l2Fibre_starProjection_polyFibrePieceL2 σ k F, ae_polySphereL2Clifford_l2Fibre F]
    with x h₁ h₂ h₃
  refine h₁.symm.trans ?_
  rw [h₂]
  refine (starProjection_polySpherePieceL2_ae_eq hm hc σ (l2Fibre F x)).trans
    (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [cliffordCoordIntegral_congr_ae (h₃.mono fun η hη => by
    simp only [hη] : (fun η => polySphereMonogenicKernel m k ω η *
      (cliffordConj (polySphereSign m σ η) * polySphereL2Clifford (l2Fibre F x) η)) =ᵐ[_]
      fun η => polySphereMonogenicKernel m k ω η *
        (cliffordConj (polySphereSign m σ η) * polyFibreClifford F (x, η)))]

/-- **(2.4)–(2.5) for `Π_{(k)}`** ([DSS92, II.2.3.2, (2.4)–(2.5), p. 236]), `m_j ≥ 1`,
`2k_j + m_j − 2 ≠ 0`: for almost every `x`,
`Π_{(k)} f(x, ω) = ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(x, η) dΣ(η)` for almost every `ω ∈ S`. -/
theorem polyFibreMonogenicProjection_ae_eq (hm : ∀ j, 0 < m j) {k : Fin N → ℕ}
    (hc : ∀ j, (2 * k j + m j - 2 : ℝ) ≠ 0) (F : PolyFibreL2 μ m) :
    ∀ᵐ x ∂μ, (fun ω => (polyFibreMonogenicL2 μ m k).starProjection F (x, ω))
      =ᵐ[polySphereMeasure m] fun ω => cliffordCoordinatesEuclideanEquiv (polyDim m)
        (euclideanCliffordCoordinateEquiv (polyDim m)
          (∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
            polySphereMonogenicKernel m k ω η *
              (cliffordConj (polySphereSign m σ η) * polyFibreClifford F (x, η)))) := by
  filter_upwards [ae_l2Fibre_ae_eq ((polyFibreMonogenicL2 μ m k).starProjection F),
    ae_l2Fibre_starProjection_polyFibreMonogenicL2 k F, ae_polySphereL2Clifford_l2Fibre F]
    with x h₁ h₂ h₃
  refine h₁.symm.trans ?_
  rw [h₂]
  refine (starProjection_polySphereMonogenicL2_ae_eq hm hc (l2Fibre F x)).trans
    (Filter.Eventually.of_forall fun ω => ?_)
  have hσ : ∀ σ, cliffordCoordIntegral (polySphereMeasure m) (fun η =>
      polySphereMonogenicKernel m k ω η *
        (cliffordConj (polySphereSign m σ η) * polySphereL2Clifford (l2Fibre F x) η)) =
      cliffordCoordIntegral (polySphereMeasure m) (fun η => polySphereMonogenicKernel m k ω η *
        (cliffordConj (polySphereSign m σ η) * polyFibreClifford F (x, η))) := fun σ =>
    cliffordCoordIntegral_congr_ae (h₃.mono fun η hη => by simp only [hη])
  simp only [hσ]

end CliffordAnalysis
