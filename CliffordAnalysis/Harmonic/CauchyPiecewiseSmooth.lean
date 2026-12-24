/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyCubeChain
public import ClassicalAnalysis.Forms.PiecewiseSmoothDomain

/-!
# The Cauchy formulas on a piecewise-smooth domain

Plan item 7, stage 1: the formulas of
`Harmonic/CauchyCubeChain.lean` restated on the structure `PiecewiseSmoothDomain`
(`ClassicalAnalysis/Forms/PiecewiseSmoothDomain.lean`), the flux taken through its outer boundary
chain `∂Ω`, so interior faces glued through different parametrizations are dropped, together with
the exterior formula.

* `PiecewiseSmoothDomain.cubeChainFluxMul_boundary` — the flux through `∂(∑ₖ φₖ)` is the flux
  through `∂Ω`;
* `PiecewiseSmoothDomain.fluxMul_eq_integral`, `fluxMul_eq_zero` — **the Clifford–Stokes theorem**
  `∫_{∂Ω} g dσ f = ∫_Ω ((gD)f + g(Df))` and **Cauchy's theorem**;
* `PiecewiseSmoothDomain.fluxMul_cauchyKernel_sub_eq`,
  `cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub`, `fluxMul_fundamentalSolution_sub` —
  **the Cauchy–Pompeiu formula and the Cauchy integral formula**
  `f(x) = ∫_{∂Ω} E(y − x) dσ_y f(y)` at every interior `x` off the faces of the outer boundary, so
  at points of interior faces absent from the chain `∂Ω` (e.g. `ballOuterChain`);
* `PiecewiseSmoothDomain.fluxMul_cauchyKernel_sub_of_notMem`,
  `fluxMul_fundamentalSolution_sub_of_notMem`, `fluxMul_fundamentalSolution_sub_eq_zero_of_notMem`
  — **the exterior formulas**: for `x ∉ Ω̄`,
  `∫_{∂Ω} E(y − x) dσ_y f(y) − ∫_Ω E(y − x) D f(y) dy = 0`, so `∫_{∂Ω} E(y − x) dσ_y f(y) = 0` for
  `f` monogenic [BDS82, 9.5–9.6];
* `PiecewiseSmoothDomain.fluxMul_box_eq_boxFluxMul` — on the box `[a, b]` as one affine cube, the
  flux is the box flux of `Harmonic/Morera.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

open ClassicalAnalysis

namespace ClassicalAnalysis.PiecewiseSmoothDomain

open CliffordAnalysis

variable {n : ℕ} (D : PiecewiseSmoothDomain n)

/-- The flux through `∂(∑ₖ φₖ)` is the flux through the outer boundary. -/
private theorem cubeChainFluxMul_boundary (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    cubeChainFluxMul (cubeChainBoundary (∑ k, Finsupp.single (D.cube k) 1)) g f =
      cubeChainFluxMul D.boundary g f :=
  D.cubeChainIntegral_boundary _

/-- **The Clifford–Stokes theorem on a piecewise-smooth domain**:
`∫_{∂Ω} g dσ f = ∫_Ω ((g D) f + g (D f))` for `g`, `f` of class `C¹` on an open `U ⊇ Ω̄`. -/
theorem fluxMul_eq_integral {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    cubeChainFluxMul D.boundary g f = ∫ x in D.carrier,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  rw [← D.cubeChainFluxMul_boundary]
  exact cubeChainFluxMul_eq_integral D.cube D.injOn D.det_pos D.aedisjoint hU (D.mapsTo_cube hK)
    hg hf

/-- **Cauchy's theorem on a piecewise-smooth domain**: `∫_{∂Ω} g dσ f = 0` for `g` right and `f`
left monogenic of class `C¹` near `Ω̄`. -/
theorem fluxMul_eq_zero {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U)
    (hDg : EqOn (smoothRightDirac g) 0 U) (hDf : EqOn (smoothDirac f) 0 U) :
    cubeChainFluxMul D.boundary g f = 0 := by
  rw [← D.cubeChainFluxMul_boundary]
  exact cubeChainFluxMul_eq_zero D.cube D.injOn D.det_pos D.aedisjoint hU (D.mapsTo_cube hK) hg hf
    hDg hDf

/-- **The Cauchy–Pompeiu formula on a piecewise-smooth domain**, unnormalized:
`∫_{∂Ω} K(y − x) dσ_y f(y) = −σ(S^n) f(x) + ∫_Ω K(y − x) D f(y) dy` for `x` interior to `Ω̄` and
off the faces of the outer boundary `∂Ω`. -/
theorem fluxMul_cauchyKernel_sub_eq {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : x ∈ interior D.carrier)
    (hxb : ∀ τ ∈ D.boundary.support, x ∉ τ.1 '' cubeSet n) :
    cubeChainFluxMul D.boundary (fun y => cauchyKernel (n + 1) (y - x)) f =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) +
        ∫ y in D.carrier,
          cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hae := D.interior_ae_eq_carrier
  rw [← setIntegral_congr_set hae]
  refine cauchyPompeiu_of_stokes isOpen_interior D.isCompact_carrier interior_subset hU hK hx hf
    (fun g => cubeChainFluxMul D.boundary g f) (fun g hg => ?_) ?_
  · rw [setIntegral_congr_set hae]
    exact D.fluxMul_eq_integral hU hK hg hf
  · have hfc : ContinuousOn (cliffordCoordinates f) U :=
      (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
    simp only [cubeChainFluxMul, cubeChainIntegral]
    exact continuous_finsetSum _ fun τ hτ => (continuous_const_smul ((D.boundary τ : ℤ) : ℝ)).comp
      (continuous_singularCubeIntegral_regularizedCauchyKernel (hxb τ hτ)
        (hfc.mono ((D.boundary_subset τ hτ).trans hK)))

/-- **The Cauchy–Pompeiu formula on a piecewise-smooth domain** [BDS82, 9.5, p. 53]:
`f(x) = ∫_{∂Ω} E(y − x) dσ_y f(y) − ∫_Ω E(y − x) D f(y) dy` for `x` interior to `Ω̄` and off the
faces of `∂Ω`. -/
theorem cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : x ∈ interior D.carrier)
    (hxb : ∀ τ ∈ D.boundary.support, x ∉ τ.1 '' cubeSet n) :
    cliffordCoordinates f x =
      cubeChainFluxMul D.boundary (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in D.carrier,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y := by
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  rw [integral_fundamentalSolution_sub_mul]
  unfold fundamentalSolution
  rw [cubeChainFluxMul_smul_left, D.fluxMul_cauchyKernel_sub_eq hU hK hf hx hxb, smul_add,
    smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul,
    add_sub_cancel_right]

/-- **The Cauchy integral formula on a piecewise-smooth domain** [BDS82, 9.6, p. 54]:
`f(x) = ∫_{∂Ω} E(y − x) dσ_y f(y)` for `f` monogenic near `Ω̄`, `x` interior and off the faces of
the outer boundary; a point of an interior face absent from the chain `∂Ω` is allowed. -/
theorem fluxMul_fundamentalSolution_sub
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ interior D.carrier)
    (hxb : ∀ τ ∈ D.boundary.support, x ∉ τ.1 '' cubeSet n) :
    cubeChainFluxMul D.boundary (fun y => fundamentalSolution (n + 1) (y - x)) f =
      cliffordCoordinates f x := by
  rw [D.cliffordCoordinates_eq_fluxMul_fundamentalSolution_sub hU hK hf hx hxb,
    setIntegral_congr_fun D.measurableSet_carrier (g := fun _ => 0) fun y hy => by
      simp [cliffordCoordinates_apply, hD (hK hy)]]
  simp

/-! ## Outside the domain -/

/-- Outside the domain, unnormalized: `∫_{∂Ω} K(y − x) dσ_y f(y) = ∫_Ω K(y − x) D f(y) dy` for
`x ∉ Ω̄`. -/
theorem fluxMul_cauchyKernel_sub_of_notMem
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : x ∉ D.carrier) :
    cubeChainFluxMul D.boundary (fun y => cauchyKernel (n + 1) (y - x)) f =
      ∫ y in D.carrier,
        cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hsubV : D.carrier ⊆ U ∩ {x}ᶜ := fun y hy => ⟨hK hy, fun h => hx (h ▸ hy)⟩
  rw [D.fluxMul_eq_integral (hU.inter isOpen_compl_singleton) hsubV
    ((show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub x).mono inter_subset_right)
    ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).mono inter_subset_left)]
  refine setIntegral_congr_fun D.measurableSet_carrier fun y hy => ?_
  simp [cliffordCoordinates_apply, smoothRightDirac_cauchyKernel_sub x (hsubV hy).2]

/-- **The Cauchy–Pompeiu formula outside a piecewise-smooth domain** [BDS82, 9.5, p. 53]:
`∫_{∂Ω} E(y − x) dσ_y f(y) − ∫_Ω E(y − x) D f(y) dy = 0` for `x ∉ Ω̄`. -/
theorem fluxMul_fundamentalSolution_sub_of_notMem
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hf : CliffordContDiffOn 1 f U) {x : EuclideanPoint (n + 1)} (hx : x ∉ D.carrier) :
    cubeChainFluxMul D.boundary (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in D.carrier,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y =
      0 := by
  rw [integral_fundamentalSolution_sub_mul]
  unfold fundamentalSolution
  rw [cubeChainFluxMul_smul_left, D.fluxMul_cauchyKernel_sub_of_notMem hU hK hf hx, sub_self]

/-- **The exterior Cauchy formula**: `∫_{∂Ω} E(y − x) dσ_y f(y) = 0` for `f` monogenic near `Ω̄`
and `x ∉ Ω̄`. -/
theorem fluxMul_fundamentalSolution_sub_eq_zero_of_notMem
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : D.carrier ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) {x : EuclideanPoint (n + 1)}
    (hx : x ∉ D.carrier) :
    cubeChainFluxMul D.boundary (fun y => fundamentalSolution (n + 1) (y - x)) f = 0 := by
  have h := D.fluxMul_fundamentalSolution_sub_of_notMem hU hK hf hx
  rwa [setIntegral_congr_fun D.measurableSet_carrier (g := fun _ => 0) fun y hy => by
      simp [cliffordCoordinates_apply, hD (hK hy)], integral_zero, sub_zero] at h

/-! ## Agreement with the box -/

/-- **The flux through the boundary of the box as a piecewise-smooth domain is the box flux** of
`Harmonic/Morera.lean`: `∫_{∂[a, b]} g dσ f` computed on the affine cube `u ↦ a + (b − a) ⊙ u`
equals `boxFluxMul a b g f`, both being `∫_{[a, b]} ((gD)f + g(Df))`. -/
theorem fluxMul_box_eq_boxFluxMul {a b : EuclideanPoint (n + 1)} (hab : ∀ i, a i < b i)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    cubeChainFluxMul (box a b hab).boundary g f = boxFluxMul a b g f := by
  have hK : (box a b hab).carrier ⊆ U := by rw [carrier_box]; exact hsub
  rw [(box a b hab).fluxMul_eq_integral hU hK hg hf, carrier_box,
    boxFluxMul_eq_integral (fun i => (hab i).le) hU hsub hg hf]

end ClassicalAnalysis.PiecewiseSmoothDomain
