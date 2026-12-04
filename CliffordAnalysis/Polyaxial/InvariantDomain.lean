/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.UniformConvergence
public import ClassicalAnalysis.Sphere.SpecialOrthogonal
public import CliffordAnalysis.Axial.Domain

/-!
# Invariant domains are described by their radii

[DSS92, II.2.3, p. 235] takes `Ω ⊆ ℝ^{m_1} × ⋯ × ℝ^{m_n}` open and invariant under
`Spin(m_1) × ⋯ × Spin(m_n)`, acting through `SO(m_1) × ⋯ × SO(m_n)` on the blocks. This file
shows that such an `Ω`, minus the block axes, is the region `Ω_W` of its radii `W`, an open
subset of `(0, ∞)ᴺ`, so that the Theorem of II.2.3.3 (`polyComponent_of_smoothMonogenicOnNhd`)
applies on it.

* `polyBlockAct` — `(A_1, …, A_N) · x = (A_1x_1, …, A_Nx_N)`.
* `PolyBlockInvariant` — invariance under the `A` with `A_j ∈ SO(m_j)`, and `A_j ∈ O(m_j)` for
  `m_j = 1` (where `SO(1)` is trivial and `S⁰` has two points).
* `polyInvariantRadii`, `isOpen_polyInvariantRadii`, `polyDomain_polyInvariantRadii` — **for `Ω`
  open and invariant, `Ω ∖ {block axes} = Ω_W`, `W` the set of its radii, open**: `SO(m_j)`,
  `m_j ≥ 2`, and `O(1)` are transitive on the spheres of each block
  (`exists_specialOrthogonal_linearSubstMap_eq`, `exists_orthogonal_linearSubstMap_eq`).
* `polyComponent_of_smoothMonogenicOnNhd_invariant` — **the Theorem of II.2.3.3 on an invariant
  domain**: for `f` monogenic on `Ω`, every `Π_{(k)} f` is monogenic on `Ω ∖ {block axes}` and
  `f = ∑_{(k)} Π_{(k)} f` uniformly on its compact subsets.

## Deviations from the source

The group is `SO(m_j)` in each block with `m_j ≥ 2` (the image of `Spin(m_j)`) and `O(1)` for
blocks of size one, where the source's `Spin(1)`-invariance would be empty; the block axes are
removed, as the source assumes `Ω ∩ ℝ^{m_j} = ∅`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

variable (m) in
/-- **The block action** `(A_1, …, A_N) · x = (A_1x_1, …, A_Nx_N)`. -/
def polyBlockAct (A : (j : Fin N) → Matrix.orthogonalGroup (Fin (m j)) ℝ)
    (x : EuclideanPoint (polyDim m)) : EuclideanPoint (polyDim m) :=
  polyFlattenEquiv m fun j => linearSubstMap (orthogonalMatrix (A j)) (polyBlockPoint m x j)

variable (m) in
/-- **Invariance** under `SO(m_1) × ⋯ × SO(m_N)`, with `O(1)` on blocks of size one. -/
def PolyBlockInvariant (Ω : Set (EuclideanPoint (polyDim m))) : Prop :=
  ∀ A : (j : Fin N) → Matrix.orthogonalGroup (Fin (m j)) ℝ,
    (∀ j, m j ≠ 1 → ((A j : Matrix (Fin (m j)) (Fin (m j)) ℝ)).det = 1) →
      ∀ x ∈ Ω, polyBlockAct m A x ∈ Ω

/-- Points with the same block radii are related by the block action. -/
theorem exists_polyBlockAct_eq {x y : EuclideanPoint (polyDim m)}
    (h : polyRadius m x = polyRadius m y) :
    ∃ A : (j : Fin N) → Matrix.orthogonalGroup (Fin (m j)) ℝ,
      (∀ j, m j ≠ 1 → ((A j : Matrix (Fin (m j)) (Fin (m j)) ℝ)).det = 1) ∧
        polyBlockAct m A x = y := by
  have hsq : ∀ j, euclideanNormSq (polyBlockPoint m x j) =
      euclideanNormSq (polyBlockPoint m y j) := fun j => by
    have := congrFun h j
    simp only [polyRadius] at this
    rw [← sq_euclideanNorm, ← sq_euclideanNorm, this]
  have hA : ∀ j, ∃ A : Matrix.orthogonalGroup (Fin (m j)) ℝ,
      (m j ≠ 1 → ((A : Matrix (Fin (m j)) (Fin (m j)) ℝ)).det = 1) ∧
        linearSubstMap (orthogonalMatrix A) (polyBlockPoint m x j) = polyBlockPoint m y j := by
    intro j
    by_cases hj : m j = 1
    · obtain ⟨A, hA⟩ := exists_orthogonal_linearSubstMap_eq (hsq j)
      exact ⟨A, fun h => absurd hj h, hA⟩
    · obtain ⟨A, hdet, hA⟩ := exists_specialOrthogonal_linearSubstMap_eq hj (hsq j)
      exact ⟨A, fun _ => hdet, hA⟩
  choose A hdet hAx using hA
  refine ⟨A, hdet, ?_⟩
  rw [polyBlockAct]
  conv_rhs => rw [← (polyFlattenEquiv m).apply_symm_apply y]
  congr 1
  funext j
  exact hAx j

/-- The block radii of `(ρ_1ω_1, …, ρ_Nω_N)` are the `ρ_j ≥ 0`. -/
theorem polyRadius_polySphereRadialPoint {ρ : Fin N → ℝ} (hρ : ∀ j, 0 ≤ ρ j)
    (q : PolySphere m) : polyRadius m (polySphereRadialPoint m ρ q) = ρ := by
  funext j
  have h := polyBlockRadiusSq_polySphereRadialPoint ρ q j
  rw [polyBlockRadiusSq_eq_polyRadius_sq] at h
  have h0 : 0 ≤ polyRadius m (polySphereRadialPoint m ρ q) j := Real.sqrt_nonneg _
  exact (pow_left_inj₀ h0 (hρ j) two_ne_zero).1 h

variable (m) in
/-- **The radii** of `Ω` off the block axes. -/
def polyInvariantRadii (Ω : Set (EuclideanPoint (polyDim m))) : Set (Fin N → ℝ) :=
  {ρ | (∀ j, 0 < ρ j) ∧ ∃ x ∈ Ω, polyRadius m x = ρ}

/-- **An invariant `Ω` off the block axes is `Ω_W`** for its radii `W`. -/
theorem polyDomain_polyInvariantRadii {Ω : Set (EuclideanPoint (polyDim m))}
    (hΩ : PolyBlockInvariant m Ω) :
    polyDomain m (polyInvariantRadii m Ω) = Ω ∩ {x | ∀ j, 0 < polyRadius m x j} := by
  ext x
  constructor
  · rintro ⟨hx, -, y, hy, hyx⟩
    obtain ⟨A, hdet, hA⟩ := exists_polyBlockAct_eq hyx
    exact ⟨hA ▸ hΩ A hdet y hy, hx⟩
  · rintro ⟨hx, hpos⟩
    exact ⟨hpos, hpos, x, hx, rfl⟩

/-- **The radii of an open invariant set are open**: with a base point `q₀ ∈ S`,
`W = (0, ∞)ᴺ ∩ {ρ : (ρ_1q₀_1, …) ∈ Ω}`. -/
theorem isOpen_polyInvariantRadii (hm : ∀ j, 0 < m j) {Ω : Set (EuclideanPoint (polyDim m))}
    (hΩo : IsOpen Ω) (hΩ : PolyBlockInvariant m Ω) : IsOpen (polyInvariantRadii m Ω) := by
  obtain ⟨⟨-, q₀⟩⟩ := nonempty_polyPolarDomain hm
  have h : polyInvariantRadii m Ω = {ρ | ∀ j, 0 < ρ j} ∩
      (fun ρ => polySphereRadialPoint m ρ q₀) ⁻¹' Ω := by
    ext ρ
    constructor
    · rintro ⟨hρ, y, hy, hyρ⟩
      refine ⟨hρ, ?_⟩
      have hr : polyRadius m y = polyRadius m (polySphereRadialPoint m ρ q₀) := by
        rw [hyρ, polyRadius_polySphereRadialPoint fun j => (hρ j).le]
      obtain ⟨A, hdet, hA⟩ := exists_polyBlockAct_eq hr
      show polySphereRadialPoint m ρ q₀ ∈ Ω
      rw [← hA]
      exact hΩ A hdet y hy
    · rintro ⟨hρ, hx⟩
      exact ⟨hρ, _, hx, polyRadius_polySphereRadialPoint (fun j => (hρ j).le) q₀⟩
  rw [h]
  refine IsOpen.inter ?_ (hΩo.preimage (continuous_polyPolarReal.comp
    (continuous_id.prodMk continuous_const)))
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)

/-- **The Theorem of II.2.3.3 on an invariant domain** ([DSS92, II.2.3.3, Theorem, pp. 237–238]),
`m_j ≥ 1`, `m ≥ 1`: for `Ω` open and invariant under `SO(m_1) × ⋯ × SO(m_N)` (`O(1)` on blocks of
size one) and `f` monogenic on `Ω`, every component `Π_{(k)} f` (`polyComponent`) is monogenic on
`Ω` off the block axes, and `f = ∑_{(k)} Π_{(k)} f` uniformly on compact subsets there. -/
theorem polyComponent_of_smoothMonogenicOnNhd_invariant (hm : ∀ j, 0 < m j)
    (hd : 0 < polyDim m) {Ω : Set (EuclideanPoint (polyDim m))} (hΩo : IsOpen Ω)
    (hΩ : PolyBlockInvariant m Ω)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hfm : SmoothMonogenicOnNhd f Ω) :
    (∀ k, ∀ x ∈ Ω ∩ {x | ∀ j, 0 < polyRadius m x j},
      smoothDirac (polyComponent hm f k) x = 0) ∧
      TendstoLocallyUniformlyOn (fun (F : Finset (Fin N → ℕ)) x =>
        euclideanCliffordCoordinateEquiv (polyDim m) (∑ k ∈ F, polyComponent hm f k x))
        (fun x => euclideanCliffordCoordinateEquiv (polyDim m) (f x)) atTop
        (Ω ∩ {x | ∀ j, 0 < polyRadius m x j}) := by
  have hW := isOpen_polyInvariantRadii hm hΩo hΩ
  have hdom := polyDomain_polyInvariantRadii hΩ
  have hU : IsOpen (polyDomain m (polyInvariantRadii m Ω)) := isOpen_polyDomain hW
  have hfm' : SmoothMonogenicOnNhd f (polyDomain m (polyInvariantRadii m Ω)) := fun x hx =>
    hfm x (hdom ▸ hx).1
  have hpos : ∀ ρ ∈ polyInvariantRadii m Ω, ∀ j, 0 < ρ j := fun ρ hρ => hρ.1
  have hS : ∀ ρ ∈ polyInvariantRadii m Ω, ∀ q,
      polySphereRadialPoint m ρ q ∈ polyDomain m (polyInvariantRadii m Ω) := fun ρ hρ q => by
    have hr := polyRadius_polySphereRadialPoint (fun j => (hρ.1 j).le) q
    refine ⟨fun j => ?_, ?_⟩
    · rw [hr]
      exact hρ.1 j
    · rw [hr]
      exact hρ
  obtain ⟨h1, h2⟩ := polyComponent_of_smoothMonogenicOnNhd hm hd hU hfm' hW hpos hS
  rw [← hdom]
  refine ⟨fun k x hx => ?_, h2⟩
  obtain ⟨ρ, hρ, q, rfl⟩ := exists_polySphereRadialPoint_eq_of_mem_polyDomain hx
  exact h1 k ρ hρ q

end CliffordAnalysis
