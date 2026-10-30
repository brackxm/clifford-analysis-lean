/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereSupBound
public import CliffordAnalysis.GeneralizedTaylor.Existence
public import CliffordAnalysis.GeneralizedTaylor.LaurentSeriesAxisComplement

/-!
# The space of degree `k` on `S^{a−1}` is `M⁺(a, k) ⊕ ω M⁺(a, k)`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`: [DSS92, II.5.2, Definition 5.2.1, p. 269] projects
onto the restrictions to the spheres of the polynomials of `T_k`; on the unit sphere
`S^{a−1} × {0}` these are exactly the functions `ω ↦ P(ω) + ω Q(ω)` with `P`, `Q` homogeneous
of degree `k` and monogenic in `x`, with values in `Cl_{0,a+b}` — the spherical monogenics of
order `k` of the `x`-block, inner and outer ([DSS92, II, Theorem 1.3.1, p. 161]):

* `xSpherePairSpace` — the restrictions to `S^{a−1} × {0}` of `G₀ + x G₁`, `G₀`, `G₁` in
  `blockMonogenicSubmodule` of the `x`-block, degree `k` (`M⁺(a, k) ⊗ Cl_{0,a+b}`, `y` free, which
  `y = 0` freezes).
* `xSphereDegreeC_le_xSpherePairSpace` — `⊆`, from `Π(k) P = G₀ + x G₁` on `S^{a−1} × {0}`
  (`exists_xSphereRestrictCoord_blockProjection`).
* `xSpherePairSpace_le_xSphereDegreeC` — `⊇`, since `Π(k)` fixes `G₀` and `x G₁`
  (`blockProjection_blockPosition_iterate`).
* `xSphereDegreeC_eq_xSpherePairSpace` — **equality**.
* `IsXSphereOrder.mem_xSpherePairSpace` — so the terms of the generalized Laurent series
  (`GeneralizedTaylor/LaurentSeriesAxisComplement.lean`) are of the form `P(ω) + ω Q(ω)` on every
  sphere.

## Deviations from the source

The `x`-monogenic polynomials are taken with coefficients depending on `y` (the library's
`blockMonogenicSubmodule`); on `S^{a−1} × {0}` only their values at `y = 0` matter, which are
polynomials of `x` alone, the source's `M⁺(a, k; Cl_{0,a+b})`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

variable {a b : ℕ}

/-- **`M⁺(a, k) ⊕ ω M⁺(a, k)` on `S^{a−1} × {0}`**: the restrictions of `G₀ + x G₁` with
`G₀`, `G₁` monogenic in `x`, homogeneous of degree `k` in `x`. -/
def xSpherePairSpace (a b k : ℕ) :
    Submodule ℝ C(unitSphere a, EuclideanCliffordCoordinates (a + b)) :=
  (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) (fun _ => k) ⊔
    (blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) (fun _ => k)).map
      (blockPosition (firstBlock a b))).map
    (xSphereRestrictCoord (a := a) (b := b) 1 0)

theorem xPiece_false (G : CliffordPolynomial (a + b)) : xPiece false G = G := rfl

theorem xPiece_true (G : CliffordPolynomial (a + b)) :
    xPiece true G = blockPosition (firstBlock a b) G := rfl

/-- `T_k` on `S^{a−1} × {0}` lies in `M⁺(a, k) ⊕ ω M⁺(a, k)`. -/
theorem xSphereDegreeC_le_xSpherePairSpace (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    xSphereDegreeC a b k ≤ xSpherePairSpace a b k := by
  rintro _ ⟨P, rfl⟩
  obtain ⟨G, hG, he⟩ := exists_xSphereRestrictCoord_blockProjection ha hb k P
  refine ⟨G false + blockPosition (firstBlock a b) (G true),
    Submodule.add_mem_sup (hG false) ⟨G true, hG true, rfl⟩, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply]
  rw [he, Fintype.sum_bool, map_add, xPiece_false, xPiece_true]
  exact add_comm _ _

/-- `M⁺(a, k) ⊕ ω M⁺(a, k)` on `S^{a−1} × {0}` lies in `T_k`. -/
theorem xSpherePairSpace_le_xSphereDegreeC (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    xSpherePairSpace a b k ≤ xSphereDegreeC a b k := by
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨G₀, hG₀, G', ⟨G₁, hG₁, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hP
  refine ⟨G₀ + blockPosition (firstBlock a b) G₁, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply]
  congr 1
  rw [map_add]
  have h0 := blockProjection_blockPosition_iterate ha hb k 0 hG₀
  have h1 := blockProjection_blockPosition_iterate ha hb k 1 hG₁
  simp only [Function.iterate_zero, id_eq, Function.iterate_one] at h0 h1
  rw [h0, h1]

/-- **The space of degree `k` on `S^{a−1}` is `M⁺(a, k) ⊕ ω M⁺(a, k)`** [DSS92, II.5.2,
Definition 5.2.1, p. 269; II, Theorem 1.3.1, p. 161]: the restrictions to `S^{a−1} × {0}` of the
polynomials of `T_k` are exactly the functions `ω ↦ P(ω) + ω Q(ω)`, `P`, `Q` monogenic in `x`,
homogeneous of degree `k`, `Cl_{0,a+b}`-valued. -/
theorem xSphereDegreeC_eq_xSpherePairSpace (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    xSphereDegreeC a b k = xSpherePairSpace a b k :=
  le_antisymm (xSphereDegreeC_le_xSpherePairSpace ha hb k)
    (xSpherePairSpace_le_xSphereDegreeC ha hb k)

/-- **The terms of the generalized Laurent series are spherical monogenics of order `k` on every
sphere** [DSS92, II.5.3.2, Definition 5.3.3, p. 273]: for `g` of order `k` (`IsXSphereOrder`), on
every sphere `{(ρω, y)}`, `ρ > 0`, `ω ↦ g(ρω, y)` is `P(ω) + ω Q(ω)` with `P`, `Q` monogenic in
`x`, homogeneous of degree `k`. -/
theorem IsXSphereOrder.mem_xSpherePairSpace (ha : 0 < a) (hb : 0 < b) {k : ℕ}
    {g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} (hg : IsXSphereOrder k g)
    {ρ : ℝ} (hρ : 0 < ρ) (y : EuclideanPoint b) :
    ∃ h ∈ xSpherePairSpace a b k, ∀ ω : unitSphere a,
      euclideanCliffordCoordinateEquiv (a + b) (g (xSpherePoint ρ y ω)) = h ω := by
  obtain ⟨h, hh, he⟩ := hg ρ hρ y
  exact ⟨h, xSphereDegreeC_le_xSpherePairSpace ha hb k hh, he⟩

end CliffordAnalysis
