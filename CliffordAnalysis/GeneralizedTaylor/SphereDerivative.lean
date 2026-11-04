/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereFiniteRank

/-!
# `∂_y` commutes with `D(k)`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`, and `f` with `C^∞` coordinates on an open `Ω` whose
spheres `{(|x|ω, y)}` stay in `Ω`: off the axis, the derivative of `f_k = D(k) f`
(`GeneralizedTaylor/SphereFiniteRank.lean`) in a direction `y_j` is `D(k)` of the derivative
of `f` — the half `∂_y` of the commutation of `D(k)` with `∂_x + ∂_y` that [DSS92, II.5.2, p. 269]
refers to II.1.12.2, Corollary 2. In the finite-rank formula `f_k(ρω, y) = ∑ᵢ cᵢ(ρ, y) φᵢ(ω)` only
the coefficients `cᵢ(ρ, y) = ∫ ⟪φᵢ(η), f(ρη, y)⟫ dσ(η)` depend on `y`, and their derivatives pass
under the integral over the compact sphere.

* `axisYDir`, `yDerivative` — the direction `e_{y_j}` and `∂_{y_j} f`, through the coordinates.
* `axialXPart_add_smul_axisYDir`, `axialYPart_add_smul_axisYDir`, `xSpherePoint_add_smul` —
  moving in `y_j` keeps `x`, so `ρ` and `ω`.
* `cliffordCoordinates_offAxisGeneralizedTaylorFunction` — the finite-rank formula, pointwise.
* `hasDerivAt_xSphereCoefficient` — `∂_{y_j}` of a coefficient is the coefficient of `∂_{y_j} f`.
* `hasDerivAt_offAxisGeneralizedTaylorFunction_axisYDir` — **`∂_{y_j} f_k = (∂_{y_j} f)_k`** off the
  axis.

## Deviations from the source

The derivatives are taken coordinatewise, and only in the directions `y_j`. The other half, the
commutation of `D(k)` with `∂_x`, which would make `f_k` monogenic on `Ω` for `f` monogenic, is not
proved: `∂_x` keeps the functions `∑ᵢ hᵢ(ρ, y) φᵢ(ω)` of degree `k` (it acts on `P(ω)` and `ωP(ω)`,
`P ∈ M⁺(k)`, through `∂_ρ` and the spherical Dirac operator), but `(∂_x f)_k = ∂_x f_k` needs `∂_x`
to pass through the expansion `f = ∑_j f_j` on the spheres, which is only an `L₂` expansion on
each sphere, with no control of the derivative in `ρ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- `C^∞`, the order `∞` of `ContDiff` (its scoped notation would make `ω` a keyword). -/
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The unit vector of the coordinate `y_j`. -/
def axisYDir (a : ℕ) (j : Fin b) : EuclideanPoint (a + b) := Pi.single (Fin.natAdd a j) 1

/-- `∂_{y_j} f`, read through the coordinates. -/
def yDerivative (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (j : Fin b) :
    EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
  fun w => (euclideanCliffordCoordinateEquiv (a + b)).symm
    (fderiv ℝ (cliffordCoordinates f) w (axisYDir a j))

theorem axialXPart_add_smul_axisYDir (z : EuclideanPoint (a + b)) (j : Fin b) (t : ℝ) :
    axialXPart (z + t • axisYDir a j) = axialXPart z := by
  ext i
  simp [axialXPart, axisYDir, castAdd_ne_natAdd]

theorem axialYPart_add_smul_axisYDir (z : EuclideanPoint (a + b)) (j : Fin b) (t : ℝ) :
    axialYPart (z + t • axisYDir a j) = axialYPart z + t • Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h; simp [axialYPart, axisYDir]
  · simp [axialYPart, axisYDir, h, Fin.natAdd_inj]

theorem xSpherePoint_add_smul (ρ : ℝ) (y : EuclideanPoint b) (j : Fin b) (t : ℝ)
    (ω : unitSphere a) :
    xSpherePoint ρ (y + t • Pi.single j 1) ω = xSpherePoint ρ y ω + t • axisYDir a j := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp [xSpherePoint, axisYDir, castAdd_ne_natAdd]
  · by_cases h : i = j
    · subst h; simp [xSpherePoint, axisYDir]
    · simp [xSpherePoint, axisYDir, h, Fin.natAdd_inj]

/-- **The finite-rank formula**, pointwise: `f_k(ρω₀, y) = ∑ᵢ cᵢ(ρ, y) φᵢ(ω₀)`. -/
theorem cliffordCoordinates_offAxisGeneralizedTaylorFunction (ha : 0 < a) (hb : 0 < b)
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ)
    {z : EuclideanPoint (a + b)} (hx : ‖axialXPart z‖ ≠ 0)
    (hc : Continuous fun ω : unitSphere a =>
      𝔈 (f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω))) :
    cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k) z =
      ∑ i, (∑ s, ∫ ω, xSphereDegreeBasisRep ha hb k i ω s *
          𝔈 (f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) s ∂sphereMeasure a) •
        xSphereDegreeBasisRep ha hb k i ⟨‖axialXPart z‖⁻¹ • axialXPart z,
          mem_sphere_zero_iff_norm.2 (norm_inv_smul_axialXPart hx)⟩ := by
  simp only [cliffordCoordinates_apply, offAxisGeneralizedTaylorFunction, ne_eq, hx,
    not_false_eq_true, ↓reduceDIte, LinearEquiv.apply_symm_apply, xSphereDegreeRep_eq_sum,
    ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    inner_xSphereDegreeBasis_xSphereFunctionL2 ha hb k _ hc]

/-- **Differentiation of a coefficient in `y_j` under the integral**:
`∂_t ∫ φ(η)ₛ f(ρη, y + t e_j)ₛ dσ(η) = ∫ φ(η)ₛ (∂_{y_j} f)(ρη, y)ₛ dσ(η)` at `t = 0`, for `f` with
`C^∞` coordinates on an open `Ω` containing the sphere `{(ρη, y)}`. -/
theorem hasDerivAt_xSphereCoefficient {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hf : ContDiffOn ℝ ∞' (cliffordCoordinates f) Ω)
    (φ : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) (s : Finset (Fin (a + b)))
    {ρ : ℝ} {y : EuclideanPoint b} (hS : ∀ ω : unitSphere a, xSpherePoint ρ y ω ∈ Ω) (j : Fin b) :
    HasDerivAt (fun t : ℝ => ∫ ω, φ ω s * 𝔈 (f (xSpherePoint ρ (y + t • Pi.single j 1) ω)) s
        ∂sphereMeasure a)
      (∫ ω, φ ω s * 𝔈 (yDerivative f j (xSpherePoint ρ y ω)) s ∂sphereMeasure a) 0 := by
  set v := axisYDir (b := b) a j
  have hd : ∀ w ∈ Ω, DifferentiableAt ℝ (cliffordCoordinates f) w := fun w hw =>
    (hf.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
  have hfd : ContinuousOn (fderiv ℝ (cliffordCoordinates f)) Ω :=
    hf.continuousOn_fderiv_of_isOpen hΩ (by simp)
  -- the parameters keeping the sphere in `Ω`
  obtain ⟨U, hUdef⟩ : ∃ U : Set ℝ, U = {t | ∀ ω : unitSphere a, xSpherePoint ρ y ω + t • v ∈ Ω} :=
    ⟨_, rfl⟩
  have hU : IsOpen U := by
    have h := (isOpen_xSphereParams (a := a) hΩ).preimage
      (show Continuous fun t : ℝ => (ρ, y + t • (Pi.single j 1 : EuclideanPoint b)) by fun_prop)
    convert h using 1
    rw [hUdef]
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, xSphereParams, xSpherePoint_add_smul]
    exact Iff.rfl
  have h0 : (0 : ℝ) ∈ U := by rw [hUdef]; intro ω; simpa using hS ω
  have hcont : Continuous fun q : ℝ × unitSphere a => xSpherePoint ρ y q.2 + q.1 • v :=
    ((continuous_xSpherePoint ρ y).comp continuous_snd).add (continuous_fst.smul continuous_const)
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → unitSphere a → ℝ →L[ℝ] ℝ, F' = fun t ω =>
      (φ ω s * fderiv ℝ (cliffordCoordinates f) (xSpherePoint ρ y ω + t • v) v s) •
        ContinuousLinearMap.id ℝ ℝ := ⟨_, rfl⟩
  have hF'c : ContinuousOn (fun p : ℝ × unitSphere a => F' p.1 p.2) (U ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun p : ℝ × unitSphere a =>
        fderiv ℝ (cliffordCoordinates f) (xSpherePoint ρ y p.2 + p.1 • v)) (U ×ˢ Set.univ) :=
      hfd.comp hcont.continuousOn fun p hp => by rw [hUdef] at hp; exact hp.1 p.2
    have hc : ContinuousOn (fun p : ℝ × unitSphere a => φ p.2 s *
        fderiv ℝ (cliffordCoordinates f) (xSpherePoint ρ y p.2 + p.1 • v) v s) (U ×ˢ Set.univ) :=
      ((continuous_apply s).comp (φ.continuous.comp continuous_snd)).continuousOn.mul
        ((continuous_apply s).comp_continuousOn
          ((ContinuousLinearMap.apply ℝ _ v).continuous.comp_continuousOn h1))
    rw [hF']
    exact hc.smul continuousOn_const
  have hFc : ∀ t ∈ U, Continuous fun ω : unitSphere a =>
      φ ω s * cliffordCoordinates f (xSpherePoint ρ y ω + t • v) s := fun t ht => by
    rw [hUdef] at ht
    exact ((continuous_apply s).comp φ.continuous).mul ((continuous_apply s).comp
      (hf.continuousOn.comp_continuous (hcont.comp (continuous_const.prodMk continuous_id)) ht))
  have hdF : ∀ t ∈ U, ∀ ω : unitSphere a, HasFDerivAt
      (fun t => φ ω s * cliffordCoordinates f (xSpherePoint ρ y ω + t • v) s) (F' t ω) t := by
    intro t ht ω
    rw [hUdef] at ht
    have hline : HasDerivAt (fun t : ℝ => xSpherePoint ρ y ω + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add (xSpherePoint ρ y ω)
    have h2 := (hd _ (ht ω)).hasFDerivAt.comp_hasDerivAt t hline
    have h3 := (hasDerivAt_pi.1 h2 s).const_mul (φ ω s)
    convert h3.hasFDerivAt using 1
    all_goals first
      | rfl
      | (rw [hF']; ext; simp [mul_comm])
  have hI := hasFDerivAt_integral_of_continuousOn (μ := sphereMeasure a) hU hFc hF'c hdF h0
  have hint : Integrable (F' 0) (sphereMeasure a) :=
    (hF'c.comp_continuous (continuous_const.prodMk continuous_id) fun ω =>
      ⟨h0, Set.mem_univ _⟩).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD := hI.hasDerivAt
  rw [ContinuousLinearMap.integral_apply hint] at hD
  convert hD using 1
  · funext t
    simp only [xSpherePoint_add_smul, cliffordCoordinates_apply]
    rfl
  · refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    rw [hF']
    simp [yDerivative, v]

theorem continuous_yDerivative_xSpherePoint {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hf : ContDiffOn ℝ ∞' (cliffordCoordinates f) Ω) (j : Fin b) {ρ : ℝ} {y : EuclideanPoint b}
    (hS : ∀ ω : unitSphere a, xSpherePoint ρ y ω ∈ Ω) :
    Continuous fun ω : unitSphere a => 𝔈 (yDerivative f j (xSpherePoint ρ y ω)) := by
  have hfd : ContinuousOn (fderiv ℝ (cliffordCoordinates f)) Ω :=
    hf.continuousOn_fderiv_of_isOpen hΩ (by simp)
  refine ((ContinuousLinearMap.apply ℝ _ (axisYDir a j)).continuous.comp
    (hfd.comp_continuous (continuous_xSpherePoint ρ y) hS)).congr fun ω => ?_
  simp [yDerivative]

/-- **`∂_{y_j} f_k = (∂_{y_j} f)_k` off the axis** ([DSS92, II.5.2, p. 269]: `D(k)` commutes with
`∂_y`): for `f` with `C^∞` coordinates on an open `Ω` whose spheres `{(|x|ω, y)}` stay in it, at
every point `z ∈ Ω` off the axis, the derivative of `f_k` in the direction `y_j` is the generalized
Taylor function of order `k` of `∂_{y_j} f`, in coordinates. In the finite-rank formula
`f_k(ρω, y) = ∑ᵢ cᵢ(ρ, y) φᵢ(ω)` only the coefficients depend on `y`, and their derivatives pass
under the integral (`hasDerivAt_xSphereCoefficient`). -/
theorem hasDerivAt_offAxisGeneralizedTaylorFunction_axisYDir (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞' (cliffordCoordinates f) Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
    (k : ℕ) (j : Fin b) {z : EuclideanPoint (a + b)} (hz : z ∈ Ω) (hx : ‖axialXPart z‖ ≠ 0) :
    HasDerivAt (fun t : ℝ =>
        cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k) (z + t • axisYDir a j))
      (cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb (yDerivative f j) k) z) 0 := by
  have hS : ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω := hsym z hz
  -- near `t = 0`, the finite-rank formula with the coefficients at `(ρ, y + t e_j)`
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), z + t • axisYDir a j ∈ Ω := by
    have hc : Continuous fun t : ℝ => z + t • axisYDir a j := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hΩ.mem_nhds hz)
  have hev : (fun t : ℝ =>
      cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k) (z + t • axisYDir a j))
        =ᶠ[𝓝 0]
      fun t => ∑ i, (∑ s, ∫ ω, xSphereDegreeBasisRep ha hb k i ω s *
          𝔈 (f (xSpherePoint ‖axialXPart z‖ (axialYPart z + t • Pi.single j 1) ω)) s
            ∂sphereMeasure a) •
        xSphereDegreeBasisRep ha hb k i ⟨‖axialXPart z‖⁻¹ • axialXPart z,
          mem_sphere_zero_iff_norm.2 (norm_inv_smul_axialXPart hx)⟩ := by
    filter_upwards [hnear] with t ht
    have hxt : ‖axialXPart (z + t • axisYDir a j)‖ ≠ 0 := by
      rwa [axialXPart_add_smul_axisYDir]
    have hct : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint
        ‖axialXPart (z + t • axisYDir a j)‖ (axialYPart (z + t • axisYDir a j)) ω)) :=
      hf.continuousOn.comp_continuous (continuous_xSpherePoint _ _) (hsym _ ht)
    rw [cliffordCoordinates_offAxisGeneralizedTaylorFunction ha hb f k hxt hct]
    simp only [axialXPart_add_smul_axisYDir, axialYPart_add_smul_axisYDir]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hc' : Continuous fun ω : unitSphere a =>
      𝔈 (yDerivative f j (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) :=
    continuous_yDerivative_xSpherePoint hΩ hf j hS
  rw [cliffordCoordinates_offAxisGeneralizedTaylorFunction ha hb (yDerivative f j) k hx hc']
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.smul_const (HasDerivAt.fun_sum fun s _ => ?_) _
  exact hasDerivAt_xSphereCoefficient hΩ hf _ s hS j

end CliffordAnalysis
