/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialHilbertSum
public import CliffordAnalysis.Spherical.Polyaxial.PolyaxialProjection

/-!
# `Π_{(k)}` on a product of `N` spheres of any radii

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, `m_j ≥ 1`, and `S = S^{m_1−1} × ⋯ × S^{m_N−1}`, the projection
`Π_{(k)}` of polynomials (`Spherical/Polyaxial/PolyaxialProjection.lean`) acts on the sphere variables for
fixed radii: restricted to the product of spheres of radii `ρ_1, …, ρ_N`, it is the orthogonal
projection of `L₂(S; V)` onto `M_{(k)}` ([DSS92, II.2.2, Remarks 2.2.2 (1), p. 234; II.2.3.1–2.3.2,
pp. 235–236]). This is the `N`-block form of `starProjection_biSphereRadialRestrictL2`
(`Spherical/Polyaxial/PolyaxialProjection.lean`), on the `L₂` decomposition of `Spherical/Polyaxial/PolyaxialHilbertSum.lean`.

* `polySphereRadialPoint` — the point `(ρ_1 ω_1, …, ρ_N ω_N)`.
* `cliffordPolynomialRealize_polySphereRadialPoint` — a polynomial of degree `d_j` in each block is
  `∏_j ρ_j^{d_j}` times its value on `S` there.
* `polySphereRadialRestrictL2` — `ω ↦ P(ρ_1 ω_1, …, ρ_N ω_N)` as a class in `L₂(S; V)`.
* `starProjection_polySphereRadialRestrictL2`, `starProjection_polySphereRestrictL2` — **`Π_{(k)}` is
  the orthogonal projection onto `M_{(k)}`** at every set of radii, and on `S`.
* `hasSum_polySphereRadialRestrictL2_polyaxialProjection` — `f = ∑_{(k)} Π_{(k)} f` in `L₂` of every
  product of spheres (Lemma 2.3.1 for polynomials).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- The point `(ρ_1 ω_1, …, ρ_N ω_N)` of the product of spheres of radii `ρ_j`
([DSS92, II.2.3.1, p. 235]: `x = ∑_j r_j ω_j`). -/
def polySphereRadialPoint (m : Fin N → ℕ) (ρ : Fin N → ℝ) (q : PolySphere m) :
    EuclideanPoint (polyDim m) :=
  polyFlattenEquiv m fun j => ρ j • euclideanSpaceEquiv (m j) (q j)

theorem continuous_polySphereRadialPoint (ρ : Fin N → ℝ) :
    Continuous (polySphereRadialPoint m ρ) :=
  (continuous_polyFlattenEquiv m).comp (continuous_pi fun j => by
    have h : Continuous fun q : PolySphere m => euclideanSpaceEquiv (m j) (q j) :=
      (euclideanSpaceEquiv (m j)).continuous.comp (continuous_subtype_val.comp (continuous_apply j))
    exact (continuous_const (y := ρ j)).smul h)

theorem polySphereRadialPoint_one (q : PolySphere m) :
    polySphereRadialPoint m (fun _ => 1) q = polySpherePoint m q := by
  simp [polySphereRadialPoint, polySpherePoint]

/-- **Homogeneity in each block**: if `P` has degree `d_j` in the block `j` for every `j`, then
scaling the blocks in `T` by `ρ_j` multiplies `P` by `∏_{j ∈ T} ρ_j^{d_j}`. -/
theorem cliffordPolynomialRealize_polyFlattenEquiv_scale {P : CliffordPolynomial (polyDim m)}
    {d : Fin N → ℕ} (hE : ∀ j, blockEuler (polyBlock m j) P = (d j : ℝ) • P) (ρ : Fin N → ℝ)
    (x : (j : Fin N) → EuclideanPoint (m j)) (T : Finset (Fin N)) :
    cliffordPolynomialRealize (polyDim m) P
        (polyFlattenEquiv m fun j => if j ∈ T then ρ j • x j else x j) =
      (∏ j ∈ T, ρ j ^ d j) • cliffordPolynomialRealize (polyDim m) P (polyFlattenEquiv m x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
      have hpt : (polyFlattenEquiv m fun j' => if j' ∈ insert j T then ρ j' • x j' else x j') =
          blockScale (polyBlock m j) (ρ j)
            (polyFlattenEquiv m fun j' => if j' ∈ T then ρ j' • x j' else x j') := by
        rw [blockScale_polyFlattenEquiv]
        congr 1
        funext j'
        by_cases h : j' = j
        · subst h; simp [hj]
        · simp [Finset.mem_insert, h]
      rw [hpt, cliffordPolynomialRealize_blockScale_of_blockEuler _ (hE j), ih, smul_smul,
        Finset.prod_insert hj, mul_comm]

/-- At radii `ρ_j`, a polynomial of degree `d_j` in each block is `∏_j ρ_j^{d_j}` times its value
on `S`. -/
theorem cliffordPolynomialRealize_polySphereRadialPoint {P : CliffordPolynomial (polyDim m)}
    {d : Fin N → ℕ} (hE : ∀ j, blockEuler (polyBlock m j) P = (d j : ℝ) • P) (ρ : Fin N → ℝ)
    (q : PolySphere m) :
    cliffordPolynomialRealize (polyDim m) P (polySphereRadialPoint m ρ q) =
      (∏ j, ρ j ^ d j) • cliffordPolynomialRealize (polyDim m) P (polySpherePoint m q) := by
  have h := cliffordPolynomialRealize_polyFlattenEquiv_scale hE ρ
    (fun j => euclideanSpaceEquiv (m j) (q j)) Finset.univ
  simpa [polySphereRadialPoint, polySpherePoint] using h

/-- `ω ↦ P(ρ_1 ω_1, …, ρ_N ω_N)` on `S`, as continuous coordinate functions. -/
def polySphereRadialRestrictCoord (m : Fin N → ℕ) (ρ : Fin N → ℝ) :
    CliffordPolynomial (polyDim m) →ₗ[ℝ]
      C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)) where
  toFun P := ⟨fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (cliffordPolynomialRealize (polyDim m) P (polySphereRadialPoint m ρ q)),
    (cliffordPolynomialRealize_smooth P).continuous.comp (continuous_polySphereRadialPoint ρ)⟩
  map_add' P Q := ContinuousMap.ext fun q => by simp
  map_smul' c P := ContinuousMap.ext fun q => by simp

/-- **The restriction of `P` to the product of spheres of radii `ρ_j`**, as a class in
`L₂(S; V)`: `ω ↦ P(ρ_1 ω_1, …, ρ_N ω_N)` ([DSS92, II.2.3.1, p. 235]). -/
def polySphereRadialRestrictL2 (m : Fin N → ℕ) (ρ : Fin N → ℝ) :
    CliffordPolynomial (polyDim m) →ₗ[ℝ] PolySphereL2 m :=
  (polySphereContinuousL2 m).toLinearMap ∘ₗ polySphereRadialRestrictCoord m ρ

/-- At radii `1` the radial restriction is the restriction to `S`. -/
theorem polySphereRadialRestrictL2_one :
    polySphereRadialRestrictL2 m (fun _ => 1) = polySphereRestrictL2 m := by
  refine LinearMap.ext fun P => ?_
  have hc : polySphereRadialRestrictCoord m (fun _ => 1) P = polySphereRestrictCoord m P :=
    ContinuousMap.ext fun q => by
      simp [polySphereRadialRestrictCoord, polySphereRadialPoint_one, polySphereRestrict]
  simp only [polySphereRadialRestrictL2, polySphereRestrictL2, LinearMap.comp_apply, hc]

/-- **Homogeneity on the product of spheres**: if `P` has degree `d_j` in the block `j`, then
`P(ρ_1 ω_1, …, ρ_N ω_N) = ∏_j ρ_j^{d_j} P(ω)`. -/
theorem polySphereRadialRestrictL2_of_blockEuler (ρ : Fin N → ℝ) {d : Fin N → ℕ}
    {P : CliffordPolynomial (polyDim m)}
    (hE : ∀ j, blockEuler (polyBlock m j) P = (d j : ℝ) • P) :
    polySphereRadialRestrictL2 m ρ P = (∏ j, ρ j ^ d j) • polySphereRestrictL2 m P := by
  have hc : polySphereRadialRestrictCoord m ρ P = (∏ j, ρ j ^ d j) • polySphereRestrictCoord m P :=
    ContinuousMap.ext fun q => by
      simp only [polySphereRadialRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk,
        ContinuousMap.coe_mk, ContinuousMap.smul_apply, polySphereRestrictCoord_apply,
        polySphereRestrict, cliffordPolynomialRealize_polySphereRadialPoint hE, map_smul]
  simp only [polySphereRadialRestrictL2, polySphereRestrictL2, LinearMap.comp_apply, hc, map_smul]

/-- The restriction of a piece `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`, to any product of spheres lies in
`M_{(k)}`. -/
theorem polySphereRadialRestrictL2_piece_mem (ρ : Fin N → ℝ) (i : Fin N →₀ ℕ) (s : Fin N → Bool)
    {k : Fin N → ℕ} {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ blockMonogenicSubmodule (polyBlock m) k) :
    polySphereRadialRestrictL2 m ρ (polyaxialFischerPiece (polyBlock m) i s P) ∈
      polySphereMonogenicL2 m k := by
  rw [polySphereRadialRestrictL2_of_blockEuler ρ
    (blockEuler_polyaxialFischerPiece (polyBlock_disjoint m) k (fun j => (hP j).2) i s)]
  refine Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem s (mem_polySpherePieceL2.2 ⟨P, hP, ?_⟩))
  exact (polySphereRestrictL2_polyaxialFischerPiece i s P).symm

/-- **`Π_{(k)}` acts on the sphere variables for fixed radii** ([DSS92, II.2.3.2, (2.4)–(2.5),
p. 236; II.2.2, Remarks 2.2.2 (1), p. 234]), for `S = S^{m_1−1} × ⋯ × S^{m_N−1}`, `m_j ≥ 1`: for
every polynomial `f` and radii `ρ_j`, the class in `L₂(S; V)` of
`ω ↦ (Π_{(k)} f)(ρ_1 ω_1, …, ρ_N ω_N)` is the orthogonal projection onto `M_{(k)}` of the class of
`ω ↦ f(ρ_1 ω_1, …, ρ_N ω_N)`. -/
theorem starProjection_polySphereRadialRestrictL2 (hm : ∀ j, 0 < m j) (ρ : Fin N → ℝ)
    (k : Fin N → ℕ) (f : CliffordPolynomial (polyDim m)) :
    (polySphereMonogenicL2 m k).starProjection (polySphereRadialRestrictL2 m ρ f) =
      polySphereRadialRestrictL2 m ρ (polyaxialProjection (polyBlock m) k f) := by
  induction f using polyaxialFischer_induction (polyBlock_disjoint m) (polyBlock_nonempty hm) with
  | piece i s l P hP =>
      have hmem := polySphereRadialRestrictL2_piece_mem ρ i s hP
      rw [polyaxialProjection_piece (polyBlock_disjoint m) (polyBlock_nonempty hm) k l i s hP]
      split_ifs with hl
      · subst hl
        exact Submodule.starProjection_eq_self_iff.2 hmem
      · rw [map_zero]
        exact (Submodule.starProjection_apply_eq_zero_iff _).2
          ((polySphereMonogenicL2_isOrtho hm hl).le hmem)
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]

/-- **On `S` itself**: the restriction of `Π_{(k)} f` to `S` is the orthogonal projection of
`L₂(S; V)` onto `M_{(k)}` applied to the restriction of `f` ([DSS92, II.2.2, Remarks 2.2.2 (1),
p. 234]). -/
theorem starProjection_polySphereRestrictL2 (hm : ∀ j, 0 < m j) (k : Fin N → ℕ)
    (f : CliffordPolynomial (polyDim m)) :
    (polySphereMonogenicL2 m k).starProjection (polySphereRestrictL2 m f) =
      polySphereRestrictL2 m (polyaxialProjection (polyBlock m) k f) := by
  rw [← polySphereRadialRestrictL2_one]
  exact starProjection_polySphereRadialRestrictL2 hm _ k f

/-- **`f = ∑_{(k)} Π_{(k)} f` on every product of spheres** ([DSS92, II.2.3.1, Lemma, p. 235]): for
every polynomial `f` and radii `ρ_j`, the restrictions of the `Π_{(k)} f` sum to that of `f` in
`L₂(S; V)`, and they are the components of the Hilbert sum `L₂(S; V) = ⨁̂_{(k)} M_{(k)}`. -/
theorem hasSum_polySphereRadialRestrictL2_polyaxialProjection (hm : ∀ j, 0 < m j)
    (ρ : Fin N → ℝ) (f : CliffordPolynomial (polyDim m)) :
    HasSum (fun k => polySphereRadialRestrictL2 m ρ (polyaxialProjection (polyBlock m) k f))
      (polySphereRadialRestrictL2 m ρ f) := by
  simp only [← starProjection_polySphereRadialRestrictL2 hm]
  exact hasSum_polySphereMonogenicProjection hm _

end CliffordAnalysis
