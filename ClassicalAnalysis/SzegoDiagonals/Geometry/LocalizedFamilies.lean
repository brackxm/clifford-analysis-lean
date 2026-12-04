/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.SzegoDiagonals.Coefficient.CapIntegral

/-!
# The normalized cap profiles of the localized families

The four normalized radial cap profiles at the explicit centers (`profiles`), disjointly supported,
of integral one and positive at their centers, and the limit of the concrete cap integral
(`concrete_cap_limit`, `ClassicalAnalysis.SzegoDiagonals.ExistingCapIntegral.eventually_pos_localizedCapIntegral_inDimension`).  Split out of
`CliffordAnalysis/Hardy/SzegoDiagonals/Geometry/LocalizedFamilies.lean` on 2026-12-02 (decision D26),
where the localized bump families built on the Szegő kernel stay.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology
open ClassicalAnalysis.SzegoDiagonals

namespace ClassicalAnalysis

namespace SzegoDiagonals.ExistingLocalizedFamilies

open ExistingCenters ExistingRadialFamily ExistingCapIntegral

/-- Four normalized disjoint profiles at the exact manuscript centers. -/
def profiles (m : ℕ) (hm : 4 ≤ m) (k : ℕ) : RadialProfiles m :=
  profilesAt (sphereInDimension m hm) k

theorem profiles_disjoint (m : ℕ) (hm : 4 ≤ m) (k : ℕ)
    {i j : Fin 4} (hij : i ≠ j) :
    Disjoint (Function.support ((profiles m hm k).bump i))
      (Function.support ((profiles m hm k).bump j)) := by
  apply normalizedProfiles_disjoint (sphereInDimension m hm) (capWidth_pos k) _ hij
  intro i j hij
  have hsep := sphereInDimension_separation m hm hij
  have hr := capWidth_le k
  change 4 * capWidth k ≤ dist (sphereInDimension m hm i) (sphereInDimension m hm j)
  linarith

theorem profiles_integral_one (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (i : Fin 4) :
    (∫ θ : unitSphere m, (profiles m hm k).bump i θ.1 ∂sphereMeasure m) = 1 :=
  integral_capProfile (sphereInDimension m hm i) (capWidth_pos k)

theorem profiles_center_pos (m : ℕ) (hm : 4 ≤ m) (k : ℕ) (i : Fin 4) :
    0 < (profiles m hm k).bump i (sphereInDimension m hm i).1 :=
  capProfile_self_pos (sphereInDimension m hm i) (capWidth_pos k)

/-- The entire scalar cap limit, with concrete normalized measures and
shrinking radii, is proved independently of the kernel-variation identity. -/
theorem concrete_cap_limit (m : ℕ) (hm : 4 ≤ m) :
    Tendsto
      (fun k => localizedCapIntegral hm ((sphereMeasure m).real Set.univ)
        (sphereInDimension m hm) k) atTop
      (𝓝 (GeneralDimension.normalizedCenterCoefficient m
        ((sphereMeasure m).real Set.univ))) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  simpa only [sphereInDimension_four_add] using
    tendsto_localizedCapIntegral d hm ((sphereMeasure (4 + d)).real Set.univ)

end SzegoDiagonals.ExistingLocalizedFamilies

end ClassicalAnalysis
