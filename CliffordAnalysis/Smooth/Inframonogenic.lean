/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.RightDirac

/-!
# Inframonogenic functions

[MPS10, Definition 1, p. 3]: a `Cl_{0,m}`-valued `f ∈ C²(Ω)`, `Ω ⊆ ℝᵐ` open, is
**inframonogenic** in `Ω` when it satisfies the "sandwich" equation `∂ₓ f ∂ₓ = 0` in `Ω`. The
equation is written `D (f D_r) = 0`, `smoothDirac (smoothRightDirac f)`; on `C²` functions the
order of the two operators does not matter.

The polynomial form of the equation is [Lav10]'s, `Spherical/HodgeInframonogenic.lean`
(`inframonogenic_iff`); the function theory of [MPS10, §2] is `Harmonic/InframonogenicBasic.lean` and
`Harmonic/InframonogenicMultivector.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- **[MPS10, Definition 1]**: `f` is *inframonogenic* in `Ω`: `C²` on `Ω` and `∂ₓ f ∂ₓ = 0`
at every point of `Ω`. As for `SmoothMonogenic`, the regularity conjunct is load-bearing, the
Dirac operators being total. -/
def InframonogenicOn (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (Ω : Set (EuclideanPoint m)) : Prop :=
  CliffordContDiffOn 2 f Ω ∧ ∀ x ∈ Ω, smoothDirac (smoothRightDirac f) x = 0

theorem InframonogenicOn.cliffordContDiffOn {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : InframonogenicOn f Ω) : CliffordContDiffOn 2 f Ω :=
  hf.1

theorem InframonogenicOn.sandwich_eq_zero {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : InframonogenicOn f Ω) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    smoothDirac (smoothRightDirac f) x = 0 :=
  hf.2 x hx

end CliffordAnalysis
