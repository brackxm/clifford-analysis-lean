/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceCauchy
public import CliffordAnalysis.Harmonic.CauchyPiecewiseSmooth

/-!
# The Clifford flux of a piecewise-smooth domain against that of a smooth domain

Plan item 7, stage 1:
where a piecewise-smooth domain (`ClassicalAnalysis/Forms/PiecewiseSmoothDomain.lean`) is a.e. the
interior `{ρ < 0}` of a domain with a smooth defining function, the flux `∫_{∂Ω} g dσ f` through its
outer boundary chain (`Harmonic/CauchyPiecewiseSmooth.lean`) is the surface-measure flux
`∫_{∂Ω} g ν f dσ` of `Hardy/HypersurfaceCauchy.lean`
(`PiecewiseSmoothDomain.fluxMul_eq_boundaryFlux`), both being `∫_Ω ((gD)f + g(Df))`; so the Cauchy
integrals of the two classes agree inside
(`PiecewiseSmoothDomain.fluxMul_fundamentalSolution_sub_eq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

open ClassicalAnalysis

namespace ClassicalAnalysis.PiecewiseSmoothDomain

open CliffordAnalysis

variable {n : ℕ} (D : PiecewiseSmoothDomain n) (S : SmoothDomain (n + 1))

/-- **The flux through the outer boundary chain is the surface-measure flux**: if `Ω̄` is a.e. the
interior of the smooth domain `S`, then `∫_{∂Ω} g dσ f = ∫_{∂S} g ν f dσ` for `g`, `f` of class `C¹`
near both closures. -/
theorem fluxMul_eq_boundaryFlux (hDS : D.carrier =ᵐ[volume] domainInner S)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hS : closure (domainInner S) ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) :
    cubeChainFluxMul D.boundary g f = boundaryFlux S g f := by
  rw [D.fluxMul_eq_integral hU hK hg hf, setIntegral_congr_set hDS,
    boundaryFlux_eq_integral_inner S hU hS hg hf]

/-- **The Cauchy integrals agree inside**: `∫_{∂Ω} E(y − x) dσ_y f(y) = ∫_{∂S} E(ζ − x) ν f dσ` for
`x` interior to `Ω̄`, off its outer faces and in `S`, `f` of class `C¹` near both closures, both
being `f(x) + ∫_Ω E(y − x) Df(y) dy`. -/
theorem fluxMul_fundamentalSolution_sub_eq (hDS : D.carrier =ᵐ[volume] domainInner S)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hS : closure (domainInner S) ⊆ U) (hf : CliffordContDiffOn 1 f U)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ interior D.carrier)
    (hxb : ∀ τ ∈ D.boundary.support, x ∉ τ.1 '' cubeSet n) (hxS : x ∈ domainInner S) :
    cubeChainFluxMul D.boundary (fun y => fundamentalSolution (n + 1) (y - x)) f =
      boundaryFlux S (fun y => fundamentalSolution (n + 1) (y - x)) f := by
  have h1 := D.cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub hU hK hf hx hxb
  have h2 := cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub S hxS hU hS hf
  rw [setIntegral_congr_set hDS] at h1
  exact sub_left_injective (h1.symm.trans h2)

end ClassicalAnalysis.PiecewiseSmoothDomain
