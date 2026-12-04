/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
public import ClassicalAnalysis.RadialDistribution.SphericalTestTopology

/-!
# Signumdistributions as bounded functionals on `Ω`

[Bra18, §2, pp. 5–6; Bra19, §3; Bra24a, §2]: a signumdistribution is a bounded linear functional
on `Ω = {ωφ : φ ∈ D(ℝ^m)}`, the topology of `Ω` being that of `W = ωV ⊂ D(ℝ × S^{m−1}; ℝ^m)`,
which `ωΞ ↦ Ξ` carries to `V`. A `CliffordSignum m` is its pairing `φ ↦ ⟨ˢU, ωφ⟩`, any linear
functional; `IsSignumDistribution S` asks that it be bounded through `V`, for every complex
functional `ℓ` on `ℂ ⊗ ℝ_{0,m}` (`IsBoundedOnV`,
`ClassicalAnalysis/RadialDistribution/SphericalTestTopology.lean`).

* `isSignumDistribution_iff_isContinuousD` — **bounded on `Ω` iff its pairing is a continuous
  distribution** (`m ≥ 1`), the topology through `V` being that of `D(ℝ^m)`;
* `isSignumDistribution_iff_wedge` — **iff its associated distribution `ˢU^∧` is continuous**;
* `isSignumDistribution_vee` — `T^∨` is a signumdistribution iff `T` is a continuous distribution.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- **A signumdistribution** [Bra18, §2, p. 5]: a functional on `Ω` bounded through `W ≅ V`, its
pairing `φ ↦ ℓ⟨ˢU, ωφ⟩` bounded through `V` for every complex functional `ℓ`. -/
def IsSignumDistribution (S : CliffordSignum m) : Prop :=
  ∀ ℓ : Module.Dual ℂ (ComplexClifford m), IsBoundedOnV ((ℓ.restrictScalars ℝ) ∘ₗ S.pairing)

/-- **A signumdistribution is a functional whose pairing is a continuous distribution**
(`m ≥ 1`). -/
theorem isSignumDistribution_iff_isContinuousD (hm : 0 < m) {S : CliffordSignum m} :
    IsSignumDistribution S ↔ IsContinuousD S.pairing :=
  forall_congr' fun _ => isBoundedOnV_iff_continuous hm

theorem isContinuousD_neg_iff {T : CliffordDist m} : IsContinuousD (-T) ↔ IsContinuousD T := by
  refine ⟨fun h ℓ => ?_, fun h ℓ => ?_⟩
  · exact (h ℓ).neg.congr fun φ => by simp
  · exact (h ℓ).neg.congr fun φ => by simp

/-- **A signumdistribution is a functional whose associated distribution `ˢU^∧` is continuous**
(`m ≥ 1`). -/
theorem isSignumDistribution_iff_wedge (hm : 0 < m) {S : CliffordSignum m} :
    IsSignumDistribution S ↔ IsContinuousD (wedge S) := by
  rw [isSignumDistribution_iff_isContinuousD hm]
  exact isContinuousD_neg_iff.symm

/-- **`T^∨` is a signumdistribution iff `T` is a continuous distribution** (`m ≥ 1`). -/
theorem isSignumDistribution_vee (hm : 0 < m) {T : CliffordDist m} :
    IsSignumDistribution (vee T) ↔ IsContinuousD T := by
  rw [isSignumDistribution_iff_isContinuousD hm]
  exact isContinuousD_neg_iff

end CliffordAnalysis
