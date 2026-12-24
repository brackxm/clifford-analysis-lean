/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.LipschitzDomain
public import ClassicalAnalysis.Forms.PiecewiseSmoothDomain

/-!
# Green's identities on a Lipschitz domain

Plan item 7, stage 2: Green's identities on a
`LipschitzDomain` (`ClassicalAnalysis/Forms/LipschitzDomain.lean`), from the divergence theorem
`LipschitzDomain.setIntegral_familyDiv` and `div(u ∇v) = ⟨∇u, ∇v⟩ + u Δv`
(`familyDiv_green_eq`, `ClassicalAnalysis/Forms/PiecewiseSmoothDomain.lean`).

* `LipschitzDomain.flux_comp` — a continuous linear equivalence commutes with the boundary flux;
* `LipschitzDomain.setIntegral_green_first`, `setIntegral_green_second` — **Green's identities**
  `∫_Ω (⟨∇u, ∇v⟩ + u Δv) = ∫_{∂Ω} ⟨u∇v, ν⟩ dσ` and
  `∫_Ω (u Δv − v Δu) = ∫_{∂Ω} ⟨u∇v, ν⟩ dσ − ∫_{∂Ω} ⟨v∇u, ν⟩ dσ`, the boundary integrals being the
  boundary fluxes `D.flux`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace ClassicalAnalysis.LipschitzDomain

variable {n : ℕ} (D : LipschitzDomain n)

/-- **A continuous linear equivalence commutes with the boundary flux**:
`flux (L ∘ V) = L (flux V)`. -/
theorem flux_comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
    [NormedSpace ℝ G] (L : F ≃L[ℝ] G) (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) :
    D.flux (fun j y => L (V j y)) = L (D.flux V) := by
  simp only [flux, LipschitzChart.flux, graphFlux, motionField, map_sum, map_sub, map_smul,
    ← L.integral_comp_comm]

/-- **Green's first identity on a Lipschitz domain**:
`∫_Ω (⟨∇u, ∇v⟩ + u Δv) = ∫_{∂Ω} ⟨u∇v, ν⟩ dσ`, `u` of class `C¹` and `v` of class `C²` on an open
`U ⊇ Ω̄`. -/
theorem setIntegral_green_first {u v : (Fin (n + 1) → ℝ) → ℝ} {U : Set (Fin (n + 1) → ℝ)}
    (hU : IsOpen U) (hK : closure D.Ω ⊆ U) (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 2 v U) :
    ∫ x in D.Ω, (∑ j, familyGradient u j x * familyGradient v j x +
        u x * familyDiv (familyGradient v) x) =
      D.flux fun j y => u y * familyGradient v j y := by
  rw [← D.setIntegral_familyDiv hU hK (contDiffOn_mul_familyGradient hU hu hv)]
  exact setIntegral_congr_fun D.isOpen_Ω.measurableSet fun x hx =>
    (familyDiv_green_eq hU hu hv (hK (subset_closure hx))).symm

/-- **Green's second identity on a Lipschitz domain**:
`∫_Ω (u Δv − v Δu) = ∫_{∂Ω} ⟨u∇v, ν⟩ dσ − ∫_{∂Ω} ⟨v∇u, ν⟩ dσ`, `u`, `v` of class `C²` on an open
`U ⊇ Ω̄`. -/
theorem setIntegral_green_second {u v : (Fin (n + 1) → ℝ) → ℝ} {U : Set (Fin (n + 1) → ℝ)}
    (hU : IsOpen U) (hK : closure D.Ω ⊆ U) (hu : ContDiffOn ℝ 2 u U) (hv : ContDiffOn ℝ 2 v U) :
    ∫ x in D.Ω, (u x * familyDiv (familyGradient v) x - v x * familyDiv (familyGradient u) x) =
      (D.flux fun j y => u y * familyGradient v j y) -
        D.flux fun j y => v y * familyGradient u j y := by
  have hu1 : ContDiffOn ℝ 1 u U := hu.of_le (by norm_num)
  have hv1 : ContDiffOn ℝ 1 v U := hv.of_le (by norm_num)
  have hint : ∀ {a b : (Fin (n + 1) → ℝ) → ℝ}, ContDiffOn ℝ 1 a U → ContDiffOn ℝ 2 b U →
      IntegrableOn (familyDiv fun j y => a y * familyGradient b j y) D.Ω := fun ha hb =>
    (((continuousOn_familyDiv hU (contDiffOn_mul_familyGradient hU ha hb)).mono
      hK).integrableOn_compact D.isCompact_closure).mono_set subset_closure
  rw [← D.setIntegral_familyDiv hU hK (contDiffOn_mul_familyGradient hU hu1 hv),
    ← D.setIntegral_familyDiv hU hK (contDiffOn_mul_familyGradient hU hv1 hu),
    ← integral_sub (hint hu1 hv) (hint hv1 hu)]
  refine setIntegral_congr_fun D.isOpen_Ω.measurableSet fun x hx => ?_
  rw [familyDiv_green_eq hU hu1 hv (hK (subset_closure hx)),
    familyDiv_green_eq hU hv1 hu (hK (subset_closure hx))]
  simp only [mul_comm (familyGradient u _ x)]
  ring

end ClassicalAnalysis.LipschitzDomain
