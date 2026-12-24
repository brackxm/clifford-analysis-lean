/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.GreenPiecewiseSmooth
public import ClassicalAnalysis.Forms.LipschitzGreen

/-!
# Green's representation formula on a Lipschitz domain

Plan item 7, stage 2: the representation of a `C²` function
by Green's formula with the Newtonian kernel on a `LipschitzDomain`
(`ClassicalAnalysis/Forms/LipschitzDomain.lean`), through `greenRepresentation_of_stokes`
(`Harmonic/GreenPiecewiseSmooth.lean`) with the boundary flux `D.flux` as the flux functional.

* `LipschitzDomain.continuous_flux_greenField` — the flux of the Green field
  `u ∇Γ_ε(· − x) − Γ_ε(· − x) ∇u` is continuous in `ε` for `x ∈ Ω` (the graph points carrying
  flux lie in `∂Ω`, at positive distance from `x`; `LipschitzChart.continuous_flux` chart by
  chart);
* `LipschitzDomain.greenRepresentation`, `greenRepresentation_of_harmonic` — **Green's
  representation formula on a Lipschitz domain**
  `∫_{∂Ω} ⟨u∇Γ(·−x) − Γ(·−x)∇u, ν⟩ dσ = σ(Sⁿ) u(x) − ∫_Ω Γ(y − x) Δu(y) dy` at every `x ∈ Ω`, and
  for `u` harmonic `u(x) = σ(Sⁿ)⁻¹ ∫_{∂Ω} ⟨u∇Γ(·−x) − Γ(·−x)∇u, ν⟩ dσ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace ClassicalAnalysis.LipschitzDomain

open CliffordAnalysis

variable {n : ℕ} (D : LipschitzDomain n)

/-- The flux of the Green field `u ∇Γ_ε(· − x) − Γ_ε(· − x) ∇u` is continuous in `ε` for `x ∈ Ω`
and `u` of class `C²` on an open `U ⊇ Ω̄`. -/
private theorem continuous_flux_greenField {u : EuclideanPoint (n + 1) → ℝ}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) {x : EuclideanPoint (n + 1)} (hx : x ∈ D.Ω) :
    Continuous fun ε => D.flux (greenField n u x ε) := by
  simp only [flux]
  refine continuous_finsetSum _ fun i _ => ?_
  set K := tsupport (D.ψ (some i)) ∩ frontier D.Ω
  have hKc : IsCompact K := (D.hasCompactSupport_ψ _).inter_right isClosed_frontier
  have hxK : x ∉ K := fun h => by
    have h2 := h.2
    rw [frontier, D.isOpen_Ω.interior_eq] at h2
    exact h2.2 hx
  have hKU : K ⊆ U := fun y hy => hK (frontier_subset_closure hy.2)
  refine (D.chart i).continuous_flux hKc (fun ε j x' hx' => ?_) fun j => ?_
  · by_contra hne
    have h0 : D.ψ (some i) (rigidMotion (D.chart i).Q (D.chart i).x₀
        (graphPoint (D.chart i).k (D.chart i).φ x')) ≠ 0 := fun h => hne (by simp [h])
    exact hx' (D.mem_frontier_of_ψ_ne_zero i x' h0)
  · exact ((D.contDiff_ψ _).continuous.comp continuous_snd).continuousOn.smul
      (continuousOn_greenField hU hu hKU hxK j)

/-- **Green's representation formula on a Lipschitz domain**:
`∫_{∂Ω} ⟨u∇Γ(·−x) − Γ(·−x)∇u, ν⟩ dσ = σ(Sⁿ) u(x) − ∫_Ω Γ(y − x) Δu(y) dy` for `u` of class `C²` on
an open `U ⊇ Ω̄`, `Γ` the Newtonian kernel, and every `x ∈ Ω`. -/
theorem greenRepresentation {u : EuclideanPoint (n + 1) → ℝ} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hK : closure D.Ω ⊆ U) (hu : ContDiffOn ℝ 2 u U) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ D.Ω) :
    D.flux (greenField n u x 0) =
      (sphereMeasure (n + 1)).real univ * u x -
        ∫ y in D.Ω, newtonKernel n (y - x) * familyDiv (familyGradient u) y :=
  greenRepresentation_of_stokes D.isOpen_Ω D.isCompact_closure subset_closure hU hK hx hu
    (fun V => D.flux V) (fun _V hV => (D.setIntegral_familyDiv hU hK hV).symm)
    (D.continuous_flux_greenField hU hK hu hx)

/-- **The representation of a harmonic function on a Lipschitz domain**:
`u(x) = σ(Sⁿ)⁻¹ ∫_{∂Ω} ⟨u∇Γ(·−x) − Γ(·−x)∇u, ν⟩ dσ` for `u` harmonic of class `C²` on an open
`U ⊇ Ω̄` and every `x ∈ Ω`. -/
theorem greenRepresentation_of_harmonic {u : EuclideanPoint (n + 1) → ℝ}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hK : closure D.Ω ⊆ U)
    (hu : ContDiffOn ℝ 2 u U) (hΔ : EqOn (familyDiv (familyGradient u)) 0 U)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ D.Ω) :
    u x = ((sphereMeasure (n + 1)).real univ)⁻¹ * D.flux (greenField n u x 0) := by
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  rw [D.greenRepresentation hU hK hu hx, setIntegral_congr_fun D.isOpen_Ω.measurableSet
    (g := fun _ => 0) fun y hy => by simp [hΔ (hK (subset_closure hy))], integral_zero, sub_zero,
    inv_mul_cancel_left₀ hσ.ne']

end ClassicalAnalysis.LipschitzDomain
