/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HilbertSum

/-!
# Surface spherical harmonics as inner plus outer surface spherical monogenics

[BDS82, 28.8, p. 219]: each Clifford-valued surface spherical harmonic of order `k + 1` is, in a unique way, the sum of a
surface inner spherical monogenic of order `k + 1` and a surface outer spherical monogenic of order `k`.

* `map_homogeneousHarmonicSubmodule_sphereRestrict` — `H_{k+1}|_S = M⁺(k + 1)|_S ⊕ M⁻(k)|_S`, `n ≥ 2`: the Fischer
  decomposition `H_{k+1} = M_{k+1} ⊕ x M_k` restricted to the sphere, with `(x M_k)|_S = M⁻(k)|_S`.

See the reference key in `references.md`.
-/

@[expose] public section

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Surface spherical harmonics split into inner and outer surface spherical monogenics** [BDS82, 28.8, p. 219],
`n ≥ 2`: the restrictions to the sphere of the harmonic polynomials of degree `k + 1` are the direct sum of the
restrictions of `M⁺(k + 1)` and of `M⁻(k)`. The Fischer decomposition `H_{k+1} = M_{k+1} ⊕ x M_k`
(`homogeneousHarmonic_fischer_directSum`) restricts, restriction being injective on homogeneous polynomials
(`sphereRestrict_injOn_homogeneous`), and `(x M_k)|_S = M⁻(k)|_S`
(`map_outerSphericalMonogenicSubmodule_sphereRestrictFunction`). -/
theorem map_homogeneousHarmonicSubmodule_sphereRestrict (hn : 2 ≤ n) (k : ℕ) :
    (homogeneousHarmonicSubmodule n (k + 1)).map (sphereRestrict n) =
        sphericalMonogenicSubmodule n (k + 1) ⊔
          (outerSphericalMonogenicSubmodule n k).map (sphereRestrictFunction n) ∧
      Disjoint (sphericalMonogenicSubmodule n (k + 1))
        ((outerSphericalMonogenicSubmodule n k).map (sphereRestrictFunction n)) := by
  obtain ⟨hsup, hdis⟩ := homogeneousHarmonic_fischer_directSum (n := n) (k := k) (by omega)
  rw [map_outerSphericalMonogenicSubmodule_sphereRestrictFunction hn,
    ← homogeneousMonogenicPositionSubmodule_map_sphereRestrict]
  refine ⟨by rw [hsup, Submodule.map_sup]; rfl, ?_⟩
  rw [Submodule.disjoint_def]
  rintro v ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
  have haH : a ∈ homogeneousCliffordSubmodule n (k + 1) := ((mem_homogeneousMonogenicSubmodule a).1 ha).1
  have hbH : b ∈ homogeneousCliffordSubmodule n (k + 1) := by
    obtain ⟨P, hP, rfl⟩ := hb
    exact polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have heq : b = a := sphereRestrict_injOn_homogeneous (by omega) hbH haH hab
  subst heq
  rw [Submodule.disjoint_def.1 hdis b ha hb, map_zero]

end CliffordAnalysis
