/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereXDirac
public import CliffordAnalysis.Spherical.BallDivergence

/-!
# Integration by parts on the spheres `{(ρω, y)}`

For `ℝ^{a+b} = ℝ^a × ℝ^b`: the integration-by-parts identities on the spheres of `ℝ^a` for
functions with values in `Cl_{0,a+b}`, through the Clifford pairing `[p̄ q]` in coordinates — the
analytic ingredients of the commutation of `D(k)` with `∂_x` on the spheres `{(ρω, y)}`
([DSS92, II.5.2, p. 269], referring to II.1.12.2, Corollary 2).

* `coordPairing`, `coordPairing_apply` — the pairing `(p, q) ↦ [p̄ q]` on coordinates.
* `integral_coordPairing_angularField` — **angular integration by parts**:
  `∫_{S} [ū L_{ij} v] dσ = −∫_{S} [(L_{ij} u)‾ v] dσ` on the sphere of radius `r` of `ℝ^a`.
* `isOpen_setOf_sphere_subset`, `hasDerivAt_integral_coordPairing_radial` — **radial
  differentiation** of `s ↦ ∫ [u(sω)‾ v(sω)] dσ(ω)` under the integral.

## Deviations from the source

The source works with `Γ_ω` and `∂_ρ` on `L₂(S^{a−1})`; here the identities are stated for
`C¹` functions near the sphere, with the rotation fields `L_{ij}` in place of `Γ_ω`, as used for
`∂_x (f − f_k) ⊥ T_k` (`GeneralizedTaylor/SphereXCommute.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- The Clifford pairing `(p, q) ↦ [p̄ q]` on coordinates, a continuous bilinear map. -/
def coordPairing (a b : ℕ) :
    EuclideanCliffordCoordinates (a + b) →L[ℝ]
      EuclideanCliffordCoordinates (a + b) →L[ℝ] EuclideanCliffordCoordinates (a + b) :=
  (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := a + b))).comp
    (cliffordConjCoordinates (a + b)).toContinuousLinearMap

theorem coordPairing_apply (p q : EuclideanCliffordAlgebra (a + b)) :
    coordPairing a b (𝔈 p) (𝔈 q) = 𝔈 (cliffordConj p * q) := by
  simp [coordPairing, cliffordConjCoordinates_apply]

attribute [irreducible] coordPairing

local notation "𝔅" => coordPairing a b

/-- A continuous function on a neighbourhood of a sphere is integrable on it. -/
theorem integrable_sphere_of_continuousOn {U : Set (EuclideanSpace ℝ (Fin a))}
    {F : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)} (hF : ContinuousOn F U)
    {r : ℝ} (hS : ∀ ω : unitSphere a, r • (ω : EuclideanSpace ℝ (Fin a)) ∈ U) :
    Integrable (fun ω : unitSphere a => F (r • (ω : EuclideanSpace ℝ (Fin a))))
      (sphereMeasure a) := by
  have hc : Continuous fun ω : unitSphere a => r • (ω : EuclideanSpace ℝ (Fin a)) := by
    fun_prop
  exact (hF.comp_continuous hc hS).integrable_of_hasCompactSupport (μ := sphereMeasure a)
    (HasCompactSupport.of_compactSpace _)

/-- **Angular integration by parts on `S^{a−1}`**, values in `Cl_{0,a+b}`: for `u`, `v` of class
`C¹` near the sphere of radius `r`,
`∫ [ū L_{ij} v] dσ = −∫ [(L_{ij} u)‾ v] dσ`, `L_{ij} = xᵢ ∂ⱼ − xⱼ ∂ᵢ` the derivative along the
rotation field of the plane `(i, j)` (`0` for `i = j`); the sphere measure is rotation invariant
(`integral_fderiv_angularField_eq_zero`). -/
theorem integral_coordPairing_angularField {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U)
    {u v : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U) {r : ℝ}
    (hS : ∀ ω : unitSphere a, r • (ω : EuclideanSpace ℝ (Fin a)) ∈ U) (i j : Fin a) :
    ∫ ω, coordPairing a b (u (r • (ω : EuclideanSpace ℝ (Fin a))))
        (fderiv ℝ v (r • (ω : EuclideanSpace ℝ (Fin a)))
          (angularField i j (r • (ω : EuclideanSpace ℝ (Fin a))))) ∂sphereMeasure a =
      -∫ ω, coordPairing a b (fderiv ℝ u (r • (ω : EuclideanSpace ℝ (Fin a)))
          (angularField i j (r • (ω : EuclideanSpace ℝ (Fin a)))))
        (v (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a := by
  rcases eq_or_ne i j with rfl | hij
  · simp [angularField_self]
  have hdu : ∀ x ∈ U, DifferentiableAt ℝ u x := fun x hx =>
    (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hdv : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (hv.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hh : ContDiffOn ℝ 1 (fun x => 𝔅 (u x) (v x)) U :=
    ((coordPairing a b).contDiff.comp_contDiffOn hu).clm_apply hv
  have hderiv : ∀ x ∈ U, ∀ d, fderiv ℝ (fun x => 𝔅 (u x) (v x)) x d =
      𝔅 (u x) (fderiv ℝ v x d) + 𝔅 (fderiv ℝ u x d) (v x) := fun x hx d => by
    have h := ((coordPairing a b).hasFDerivAt.comp x (hdu x hx).hasFDerivAt).clm_apply
      (hdv x hx).hasFDerivAt
    rw [show (fun x => 𝔅 (u x) (v x)) = fun y => ((⇑𝔅 ∘ u) y) (v y) from rfl, h.fderiv]
    simp
  have h0 := integral_fderiv_angularField_eq_zero hU hh hS hij
  have hcont : ∀ (w₁ w₂ : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)),
      ContinuousOn w₁ U → ContinuousOn w₂ U →
      Integrable (fun ω : unitSphere a => 𝔅 (w₁ (r • (ω : EuclideanSpace ℝ (Fin a))))
        (w₂ (r • (ω : EuclideanSpace ℝ (Fin a))))) (sphereMeasure a) := fun w₁ w₂ h₁ h₂ =>
    integrable_sphere_of_continuousOn (F := fun x => 𝔅 (w₁ x) (w₂ x))
      ((𝔅).continuous₂.comp_continuousOn (h₁.prodMk h₂)) hS
  have hAc : Continuous (angularField (n := a) i j) := by
    unfold angularField; fun_prop
  have hDu : ContinuousOn (fun x => fderiv ℝ u x (angularField i j x)) U :=
    (hu.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hAc.continuousOn
  have hDv : ContinuousOn (fun x => fderiv ℝ v x (angularField i j x)) U :=
    (hv.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply hAc.continuousOn
  have hsplit : ∫ ω, fderiv ℝ (fun x => 𝔅 (u x) (v x)) (r • (ω : EuclideanSpace ℝ (Fin a)))
      (angularField i j (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a =
      (∫ ω, 𝔅 (u (r • (ω : EuclideanSpace ℝ (Fin a))))
        (fderiv ℝ v (r • (ω : EuclideanSpace ℝ (Fin a)))
          (angularField i j (r • (ω : EuclideanSpace ℝ (Fin a))))) ∂sphereMeasure a) +
      ∫ ω, 𝔅 (fderiv ℝ u (r • (ω : EuclideanSpace ℝ (Fin a)))
          (angularField i j (r • (ω : EuclideanSpace ℝ (Fin a)))))
        (v (r • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a := by
    rw [← integral_add (hcont _ _ hu.continuousOn hDv) (hcont _ _ hDu hv.continuousOn)]
    exact integral_congr_ae (Eventually.of_forall fun ω => hderiv _ (hS ω) _)
  rw [hsplit] at h0
  exact eq_neg_of_add_eq_zero_left h0

/-- The radii whose spheres lie in `U` form an open set. -/
theorem isOpen_setOf_sphere_subset {U : Set (EuclideanSpace ℝ (Fin a))} (hU : IsOpen U) :
    IsOpen {s : ℝ | ∀ ω : unitSphere a, s • (ω : EuclideanSpace ℝ (Fin a)) ∈ U} := by
  have hV : IsOpen {q : ℝ × unitSphere a | q.1 • (q.2 : EuclideanSpace ℝ (Fin a)) ∈ U} :=
    hU.preimage (by fun_prop)
  have hC := isClosedMap_fst_of_compactSpace (X := ℝ) (Y := unitSphere a) _ hV.isClosed_compl
  convert hC.isOpen_compl using 1
  ext s
  constructor
  · rintro h ⟨q, hq, rfl⟩
    exact hq (h q.2)
  · intro h ω
    by_contra hω
    exact h ⟨(s, ω), hω, rfl⟩

/-- **Radial differentiation of the pairing on spheres**: for `u`, `v` of class `C¹` near the sphere
of radius `r`, `d/ds ∫ [u(sω)‾ v(sω)] dσ(ω)` at `s = r` is
`∫ [(u'(rω) ω)‾ v(rω)] + [u(rω)‾ v'(rω) ω] dσ(ω)`. -/
theorem hasDerivAt_integral_coordPairing_radial {U : Set (EuclideanSpace ℝ (Fin a))}
    (hU : IsOpen U) {u v : EuclideanSpace ℝ (Fin a) → EuclideanCliffordCoordinates (a + b)}
    (hu : ContDiffOn ℝ 1 u U) (hv : ContDiffOn ℝ 1 v U) {r : ℝ}
    (hS : ∀ ω : unitSphere a, r • (ω : EuclideanSpace ℝ (Fin a)) ∈ U) :
    HasDerivAt (fun s : ℝ => ∫ ω, coordPairing a b (u (s • (ω : EuclideanSpace ℝ (Fin a))))
        (v (s • (ω : EuclideanSpace ℝ (Fin a)))) ∂sphereMeasure a)
      (∫ ω, (coordPairing a b (fderiv ℝ u (r • (ω : EuclideanSpace ℝ (Fin a))) ω)
          (v (r • (ω : EuclideanSpace ℝ (Fin a)))) +
        coordPairing a b (u (r • (ω : EuclideanSpace ℝ (Fin a))))
          (fderiv ℝ v (r • (ω : EuclideanSpace ℝ (Fin a))) ω)) ∂sphereMeasure a) r := by
  have hdu : ∀ x ∈ U, DifferentiableAt ℝ u x := fun x hx =>
    (hu.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hdv : ∀ x ∈ U, DifferentiableAt ℝ v x := fun x hx =>
    (hv.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  obtain ⟨W, hWdef⟩ : ∃ W : Set ℝ, W = {s : ℝ | ∀ ω : unitSphere a,
      s • (ω : EuclideanSpace ℝ (Fin a)) ∈ U} := ⟨_, rfl⟩
  have hW : IsOpen W := hWdef ▸ isOpen_setOf_sphere_subset hU
  have hrW : r ∈ W := by rw [hWdef]; exact hS
  have hpt : Continuous fun q : ℝ × unitSphere a => q.1 • (q.2 : EuclideanSpace ℝ (Fin a)) := by
    fun_prop
  set F' : ℝ → unitSphere a → ℝ →L[ℝ] EuclideanCliffordCoordinates (a + b) :=
      fun s ω => (ContinuousLinearMap.id ℝ ℝ).smulRight
        (coordPairing a b (fderiv ℝ u (s • (ω : EuclideanSpace ℝ (Fin a))) ω)
            (v (s • (ω : EuclideanSpace ℝ (Fin a)))) +
          coordPairing a b (u (s • (ω : EuclideanSpace ℝ (Fin a))))
            (fderiv ℝ v (s • (ω : EuclideanSpace ℝ (Fin a))) ω)) with hF'
  have hFc : ∀ s ∈ W, Continuous fun ω : unitSphere a =>
      coordPairing a b (u (s • (ω : EuclideanSpace ℝ (Fin a))))
        (v (s • (ω : EuclideanSpace ℝ (Fin a)))) := fun s hs => by
    rw [hWdef] at hs
    have hc : Continuous fun ω : unitSphere a => s • (ω : EuclideanSpace ℝ (Fin a)) := by
      fun_prop
    exact (coordPairing a b).continuous₂.comp
      ((hu.continuousOn.comp_continuous hc hs).prodMk (hv.continuousOn.comp_continuous hc hs))
  have hF'c : ContinuousOn (fun p : ℝ × unitSphere a => F' p.1 p.2) (W ×ˢ Set.univ) := by
    have hmaps : ∀ p ∈ W ×ˢ (Set.univ : Set (unitSphere a)),
        p.1 • (p.2 : EuclideanSpace ℝ (Fin a)) ∈ U := fun p hp => by
      rw [hWdef] at hp; exact hp.1 p.2
    have hu1 := (hu.continuousOn_fderiv_of_isOpen hU le_rfl).comp hpt.continuousOn hmaps
    have hv1 := (hv.continuousOn_fderiv_of_isOpen hU le_rfl).comp hpt.continuousOn hmaps
    have hu0 := hu.continuousOn.comp hpt.continuousOn hmaps
    have hv0 := hv.continuousOn.comp hpt.continuousOn hmaps
    have hω : Continuous fun p : ℝ × unitSphere a => (p.2 : EuclideanSpace ℝ (Fin a)) := by
      fun_prop
    have h1 : ContinuousOn (fun p : ℝ × unitSphere a =>
        coordPairing a b (fderiv ℝ u (p.1 • (p.2 : EuclideanSpace ℝ (Fin a))) p.2)
            (v (p.1 • (p.2 : EuclideanSpace ℝ (Fin a)))) +
          coordPairing a b (u (p.1 • (p.2 : EuclideanSpace ℝ (Fin a))))
            (fderiv ℝ v (p.1 • (p.2 : EuclideanSpace ℝ (Fin a))) p.2)) (W ×ˢ Set.univ) :=
      ((coordPairing a b).continuous₂.comp_continuousOn ((hu1.clm_apply hω.continuousOn).prodMk
        hv0)).add ((coordPairing a b).continuous₂.comp_continuousOn (hu0.prodMk
          (hv1.clm_apply hω.continuousOn)))
    rw [hF']
    exact (ContinuousLinearMap.smulRightL ℝ ℝ _
      (ContinuousLinearMap.id ℝ ℝ)).continuous.comp_continuousOn h1
  have hd : ∀ s ∈ W, ∀ ω : unitSphere a, HasFDerivAt (fun s => coordPairing a b
      (u (s • (ω : EuclideanSpace ℝ (Fin a)))) (v (s • (ω : EuclideanSpace ℝ (Fin a)))))
      (F' s ω) s := by
    intro s hs ω
    rw [hWdef] at hs
    have hline : HasDerivAt (fun s : ℝ => s • (ω : EuclideanSpace ℝ (Fin a)))
        (ω : EuclideanSpace ℝ (Fin a)) s := by
      simpa using (hasDerivAt_id s).smul_const (ω : EuclideanSpace ℝ (Fin a))
    have hU1 := (hdu _ (hs ω)).hasFDerivAt.comp_hasDerivAt s hline
    have hV1 := (hdv _ (hs ω)).hasFDerivAt.comp_hasDerivAt s hline
    have h := (coordPairing a b).hasFDerivAt.comp_hasDerivAt s hU1
    have h2 := h.clm_apply hV1
    refine h2.hasFDerivAt.congr_fderiv ?_
    rw [hF']
    ext
    simp [add_comm]
  have hI := hasFDerivAt_integral_of_continuousOn (μ := sphereMeasure a) hW hFc hF'c hd hrW
  have hint : Integrable (F' r) (sphereMeasure a) :=
    (hF'c.comp_continuous (continuous_const.prodMk continuous_id) fun ω =>
      ⟨hrW, Set.mem_univ _⟩).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD := hI.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hint] at hD
  convert hD using 1
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  rw [hF']
  simp

end CliffordAnalysis
