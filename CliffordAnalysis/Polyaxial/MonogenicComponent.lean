/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereRadialSmooth
public import CliffordAnalysis.Polyaxial.Block.BlockLaurentRadialConverse

/-!
# The components `Π_{(k)} f` of a monogenic function are monogenic, on any polyaxial domain

[DSS92, II.2.3.3, Theorem, pp. 237–238]: for `f` monogenic in `Ω`, every `Π_{(k)} f` is monogenic
in `Ω`, because `∂ₓ Π_{(k)} f = Π_{(k)} ∂ₓ f` (Lemma 2.3.2 with
`∂_{x_j} = ω_j(∂_{r_j} + Γ_{ω_j}/r_j)`). Here `Ω` is any union of products of spheres
`{(ρ_1ω_1, …, ρ_Nω_N) : ρ ∈ W}`, `W` an open set of radii in `(0, ∞)ᴺ` — products of annuli,
for instance — not only a ball (where `Polyaxial/Block/BlockLaurent.lean` obtains the components from
the Taylor series).

* `polySignFrameL2`, `polySignFrameEquiv`, `polySignCoordCLM` — `M^σ_{(k)} ≅ ℝᴰ` through the
  basis `ω^σ P_i(ω)`, and the coordinates `L₂(S; V) → ℝᴰ` of `P^σ_{(k)}`.
* `polyComponentCoeff`, `polyComponentG`, `polyComponent` — **the component as a function on
  `ℝ^m`**: with the radial profiles `c_{σ,i}(ρ)` of `P^σ_{(k)} f|_ρ = ∑_i c_{σ,i}(ρ) ω^σ P_i(ω)`
  ([DSS92, II.2.3.4, (2.6), p. 238]), the radial sum `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i`,
  `G_{σ,i}(s) = c_{σ,i}(√s)/∏_j √s_j^{k_j + σ_j}`; it represents `Π_{(k)} f` on every product of
  spheres (`polySphereRadialClassFn_polyComponent`) and is `C¹` (`contDiffOn_polyComponentG`,
  `contDiffOn_polyComponent`, from `contDiffOn_polySphereRadialClassFn`).
* `polySphereRadialClass_smoothDirac_polyRadialSum_mem` — `∂ₓ` of a radial sum of order `(k)`
  restricts into `M_{(k)}` (`smoothDirac_polyRadialSum`).
* `smoothDirac_polyComponent_eq_zero` — **the Theorem's monogenicity**: for `f` of class `C¹` and
  monogenic on an open set containing the products of spheres of radii in `W`, `Π_{(k)} f` is
  monogenic there. The proof: the Laurent identity of `Harmonic/Polyaxial/PolySphereDiracLaurent.lean`
  applied to `Π_{(k)} f` and to `f` has the same right side — the pieces `P^σ_{(k)}` agree, and
  the Euler terms agree by differentiating `ρ ↦ Π_{(k)} f|_ρ` (`hasDerivAt_polySphereRadialClassFn`)
  — so `Π_{(k)} (∂ₓ Π_{(k)} f)|_ρ = Π_{(k)} (∂ₓ f)|_ρ = 0`; and `(∂ₓ Π_{(k)} f)|_ρ ∈ M_{(k)}`,
  so it vanishes in `L₂(S; V)`, hence everywhere on the product, being continuous.

## Deviations from the source

`V = Cl_{0,m}`, `m_j ≥ 1`, `f` of class `C¹` (a monogenic function is smooth, but that is not
used); `Ω` is described by the open set `W` of radii, the source's invariance under
`Spin(m_1) × ⋯ × Spin(m_n)`. The source's first claim, `f = ∑_{(k)} Π_{(k)} f` uniformly on
compact sets of `Ω` ([DSS92, II.2.3.3]; via its Theorem 0.2.10), is not proved here: the
expansion holds in `L₂` on every product of spheres (`hasSum_polySphereMonogenicProjection`) and
on `Ω_D` (`hasSum_polyDomainMonogenicProjection`), but the passage from `L₂` to locally uniform
convergence for series of monogenic functions is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

instance polySphereMeasure.instIsOpenPosMeasure : (polySphereMeasure m).IsOpenPosMeasure := by
  unfold polySphereMeasure
  infer_instance

/-- A continuous function with zero class in `L₂(S; V)` is zero. -/
theorem eq_zero_of_polySphereContinuousL2_eq_zero
    {F : C(PolySphere m, EuclideanCliffordCoordinates (polyDim m))}
    (h : polySphereContinuousL2 m F = 0) : F = 0 := by
  have hae : (fun q => cliffordCoordinatesEuclideanEquiv (polyDim m) (F q)) =ᵐ[polySphereMeasure m]
      fun _ => 0 := by
    filter_upwards [polySphereContinuousL2_ae_eq F, Lp.coeFn_zero (E := EuclideanSpace ℝ
      (Finset (Fin (polyDim m)))) (p := 2) (μ := polySphereMeasure m)] with q h₁ h₂
    rw [← h₁, h, h₂]
    rfl
  have hc : Continuous fun q => cliffordCoordinatesEuclideanEquiv (polyDim m) (F q) :=
    (cliffordCoordinatesEuclideanEquiv (polyDim m)).continuous.comp F.continuous
  have := (Continuous.ae_eq_iff_eq (polySphereMeasure m) hc continuous_const).1 hae
  ext q s
  have hq := congrFun this q
  simp only [map_eq_zero_iff _ (cliffordCoordinatesEuclideanEquiv (polyDim m)).injective] at hq
  simp [hq]

/-! ## The frame of `M^σ_{(k)}` -/

variable (m) in
/-- **The frame** `c ↦ ∑_i c_i ω^σ P_i(ω)` into `L₂(S; V)`. -/
def polySignFrameL2 (σ : Fin N → Bool) (k : Fin N → ℕ) :
    (Fin (polySignDim m k) → ℝ) →ₗ[ℝ] PolySphereL2 m :=
  polySphereRestrictL2 m ∘ₗ polyaxialFischerPiece (polyBlock m) 0 σ ∘ₗ
    (blockMonogenicSubmodule (polyBlock m) k).subtype ∘ₗ
      (polySignBasis m k).equivFun.symm.toLinearMap

theorem range_polySignFrameL2 (σ : Fin N → Bool) (k : Fin N → ℕ) :
    LinearMap.range (polySignFrameL2 m σ k) = polySpherePieceL2 m σ k := by
  rw [polySignFrameL2, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp,
    LinearEquiv.range, Submodule.map_top, Submodule.range_subtype, polySpherePieceL2,
    Submodule.map_comp]

theorem polySignFrameL2_injective (hm : ∀ j, 0 < m j) (σ : Fin N → Bool) (k : Fin N → ℕ) :
    Function.Injective (polySignFrameL2 m σ k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro c hc
  refine polySignFrame_injective hm σ k (funext fun q => ?_)
  have h0 : polySphereRestrictCoord m (blockPositionMonomial (polyBlock m) σ
      ((polySignBasis m k).equivFun.symm c)) = 0 := by
    refine eq_zero_of_polySphereContinuousL2_eq_zero ?_
    have := LinearMap.mem_ker.1 hc
    simp only [polySignFrameL2, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Submodule.coe_subtype, polyaxialFischerPiece_zero] at this
    exact this
  have hq := congrArg (fun F => F q) h0
  simp only [polySphereRestrictCoord_apply, ContinuousMap.zero_apply,
    map_eq_zero_iff _ (euclideanCliffordCoordinateEquiv (polyDim m)).injective] at hq
  rw [polySignFrame_apply, map_zero, Pi.zero_apply]
  exact hq

/-- `ℝᴰ ≃ M^σ_{(k)}` through the frame. -/
def polySignFrameEquiv (hm : ∀ j, 0 < m j) (σ : Fin N → Bool) (k : Fin N → ℕ) :
    (Fin (polySignDim m k) → ℝ) ≃ₗ[ℝ] polySpherePieceL2 m σ k :=
  (LinearEquiv.ofInjective _ (polySignFrameL2_injective hm σ k)).trans
    (LinearEquiv.ofEq _ _ (range_polySignFrameL2 σ k))

theorem coe_polySignFrameEquiv (hm : ∀ j, 0 < m j) (σ : Fin N → Bool) (k : Fin N → ℕ)
    (c : Fin (polySignDim m k) → ℝ) :
    (polySignFrameEquiv hm σ k c : PolySphereL2 m) = polySignFrameL2 m σ k c :=
  rfl

/-- **The coordinates of `P^σ_{(k)}`**: `L₂(S; V) → ℝᴰ`, `f ↦ c` with
`P^σ_{(k)} f = ∑_i c_i ω^σ P_i(ω)`. -/
def polySignCoordCLM (hm : ∀ j, 0 < m j) (σ : Fin N → Bool) (k : Fin N → ℕ) :
    PolySphereL2 m →L[ℝ] (Fin (polySignDim m k) → ℝ) :=
  (LinearMap.toContinuousLinearMap (polySignFrameEquiv hm σ k).symm.toLinearMap).comp
    (polySpherePieceL2 m σ k).orthogonalProjectionOnto

/-- The frame of the coordinates is the projection: `∑_i c_i ω^σ P_i = P^σ_{(k)} f`. -/
theorem polySignFrameL2_polySignCoordCLM (hm : ∀ j, 0 < m j) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (v : PolySphereL2 m) :
    polySignFrameL2 m σ k (polySignCoordCLM hm σ k v) =
      (polySpherePieceL2 m σ k).starProjection v := by
  rw [← coe_polySignFrameEquiv hm, polySignCoordCLM]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Submodule.starProjection_apply]

/-! ## The component as a radial sum -/

section Component

variable (hm : ∀ j, 0 < m j)
  (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (k : Fin N → ℕ)

/-- **The radial profiles** `c_{σ,i}(ρ)` of `Π_{(k)} f`: `P^σ_{(k)} f|_ρ = ∑_i c_{σ,i}(ρ) ω^σ P_i`
([DSS92, II.2.3.4, (2.6), p. 238]). -/
def polyComponentCoeff (σ : Fin N → Bool) (ρ : Fin N → ℝ) : Fin (polySignDim m k) → ℝ :=
  polySignCoordCLM hm σ k (polySphereRadialClassFn m ρ f)

/-- The coefficients `G_{σ,i}(s) = c_{σ,i}(√s)/∏_j √s_j^{k_j + σ_j}` in the squared radii. -/
def polyComponentG (σ : Fin N → Bool) (i : Fin (polySignDim m k)) (s : Fin N → ℝ) : ℝ :=
  polyComponentCoeff hm f k σ (fun j => √(s j)) i / ∏ j, √(s j) ^ (k j + (σ j).toNat)

/-- **The component `Π_{(k)} f` as a function on `ℝ^m`**: the radial sum
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i`. -/
def polyComponent : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m) :=
  polyRadialSum m k (polyComponentG hm f k)

/-- On the product of spheres of radii `ρ_j > 0`, the component is `∑_σ ∑_i c_{σ,i}(ρ) ω^σ P_i`. -/
theorem polyComponent_polySphereRadialPoint {ρ : Fin N → ℝ} (hρ : ∀ j, 0 < ρ j)
    (q : PolySphere m) :
    polyComponent hm f k (polySphereRadialPoint m ρ q) = ∑ σ, ∑ i,
      polyComponentCoeff hm f k σ ρ i • cliffordPolynomialRealize (polyDim m)
        (polySignPoly m σ k i) (polySpherePoint m q) := by
  have hr : polyBlockRadiusSq m (polySphereRadialPoint m ρ q) = fun j => ρ j ^ 2 :=
    funext (polyBlockRadiusSq_polySphereRadialPoint ρ q)
  have hsq : (fun j => √(ρ j ^ 2)) = ρ := funext fun j => Real.sqrt_sq (hρ j).le
  simp only [polyComponent, polyRadialSum, hr]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordPolynomialRealize_polySphereRadialPoint (blockEuler_polySignPoly σ k i) ρ q,
    smul_smul, polyComponentG, hsq]
  have hne : (∏ j, ρ j ^ (k j + (σ j).toNat)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hρ j).ne'
  have hsq' : ∀ j, √(ρ j ^ 2) = ρ j := fun j => Real.sqrt_sq (hρ j).le
  simp only [hsq', div_mul_cancel₀ _ hne]

theorem continuous_coord_polyComponent {ρ : Fin N → ℝ} (hρ : ∀ j, 0 < ρ j) :
    Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (polyComponent hm f k (polySphereRadialPoint m ρ q)) := by
  simp only [polyComponent_polySphereRadialPoint hm f k hρ, map_sum, map_smul]
  refine continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun i _ => ?_
  have hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i) (polySpherePoint m q)) :=
    (cliffordPolynomialRealize_smooth _).continuous.comp (continuous_polySpherePoint m)
  exact hc.const_smul (polyComponentCoeff hm f k σ ρ i)

/-- **The component represents `Π_{(k)} f`**: on every product of spheres of radii `ρ_j > 0`,
`(Π_{(k)} f)|_ρ = Π_{(k)} (f|_ρ)` in `L₂(S; V)`. -/
theorem polySphereRadialClassFn_polyComponent {ρ : Fin N → ℝ} (hρ : ∀ j, 0 < ρ j) :
    polySphereRadialClassFn m ρ (polyComponent hm f k) =
      (polySphereMonogenicL2 m k).starProjection (polySphereRadialClassFn m ρ f) := by
  rw [starProjection_polySphereMonogenicL2_eq_sum hm]
  simp only [← polySignFrameL2_polySignCoordCLM hm]
  rw [polySphereRadialClassFn_eq ρ (continuous_coord_polyComponent hm f k hρ),
    polySphereRadialClass]
  simp only [polySignFrameL2, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Submodule.coe_subtype, polyaxialFischerPiece_zero, polySphereRestrictL2,
    ← map_sum]
  change polySphereContinuousL2 m _ = polySphereContinuousL2 m _
  congr 1
  ext q s
  simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, Finset.sum_apply,
    polySphereRestrictCoord_apply, polyComponent_polySphereRadialPoint hm f k hρ, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := polySignFrame_apply_eq_sum σ k
    (polySignCoordCLM hm σ k (polySphereRadialClassFn m ρ f)) q
  rw [polySignFrame_apply] at h
  rw [polySphereRestrict, h, map_sum, Finset.sum_apply]
  rfl

end Component

/-! ## Regularity of the component -/

section Regularity

variable {hm : ∀ j, 0 < m j}
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)} {k : Fin N → ℕ}
  {U : Set (EuclideanPoint (polyDim m))} {W : Set (Fin N → ℝ)}

variable (W) in
/-- The squared radii `s` with `√s ∈ W`, all `s_j > 0`. -/
def polySqRadiusSet : Set (Fin N → ℝ) := {s | (∀ j, 0 < s j) ∧ (fun j => √(s j)) ∈ W}

theorem isOpen_polySqRadiusSet (hW : IsOpen W) : IsOpen (polySqRadiusSet W) := by
  have h1 : IsOpen {s : Fin N → ℝ | ∀ j, 0 < s j} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  exact h1.inter (hW.preimage (continuous_pi fun j => (continuous_apply j).sqrt))

theorem contDiffOn_sqrt_pi :
    ContDiffOn ℝ 1 (fun s : Fin N → ℝ => fun j => √(s j)) {s | ∀ j, 0 < s j} := fun s hs =>
  (contDiffAt_pi.2 fun j => (Real.contDiffAt_sqrt (hs j).ne').comp s
    (contDiffAt_apply ℝ (fun _ => ℝ) j s)).contDiffWithinAt

/-- **The coefficients `G_{σ,i}` are `C¹`** on the squared radii of `W`, for `f` of class `C¹` on
an open set containing the products of spheres of radii in `W`. -/
theorem contDiffOn_polyComponentG (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (hW : IsOpen W) (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U) (σ : Fin N → Bool)
    (i : Fin (polySignDim m k)) :
    ContDiffOn ℝ 1 (polyComponentG hm f k σ i) (polySqRadiusSet W) := by
  have hsq : ContDiffOn ℝ 1 (fun s : Fin N → ℝ => fun j => √(s j)) (polySqRadiusSet W) :=
    contDiffOn_sqrt_pi.mono fun s hs => hs.1
  have hc : ContDiffOn ℝ 1 (fun s : Fin N → ℝ => polyComponentCoeff hm f k σ
      (fun j => √(s j))) (polySqRadiusSet W) :=
    (polySignCoordCLM hm σ k).contDiff.comp_contDiffOn
      ((contDiffOn_polySphereRadialClassFn hU hf hW hS).comp hsq fun s hs => hs.2)
  refine ContDiffOn.div (contDiffOn_pi.1 hc i) ?_ fun s hs =>
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (Real.sqrt_pos.2 (hs.1 j)).ne'
  exact contDiffOn_prod fun j _ => (contDiffOn_pi.1 hsq j).pow _

theorem contDiff_polyBlockRadiusSq : ContDiff ℝ 1 (polyBlockRadiusSq m) :=
  contDiff_pi.2 fun _ => ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).pow 2

/-- **The component is `C¹`** on `{x : r²(x) ∈ s(W)}`. -/
theorem contDiffOn_polyComponent (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (hW : IsOpen W) (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U) :
    ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m)
      (polyComponent hm f k y)) (polyBlockRadiusSq m ⁻¹' polySqRadiusSet W) := by
  simp only [polyComponent, polyRadialSum, map_sum, map_smul]
  refine ContDiffOn.sum fun σ _ => ContDiffOn.sum fun i _ => ?_
  exact ((contDiffOn_polyComponentG hU hf hW hS σ i).comp
    contDiff_polyBlockRadiusSq.contDiffOn fun _ hx => hx).smul
    ((cliffordPolynomialRealize_smooth _).of_le (by simp)).contDiffOn

end Regularity

/-! ## Monogenicity of the component -/

section Monogenic

theorem update_mem_ball {ρ : Fin N → ℝ} {ε : ℝ} (hε : 0 < ε) (j : Fin N) {t : ℝ}
    (ht : t ∈ Metric.ball (ρ j) ε) : Function.update ρ j t ∈ Metric.ball ρ ε := by
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro i
  by_cases h : i = j
  · subst h
    simpa using ht
  · simp [Function.update_of_ne h, hε]

/-- The restriction of `∂ₓ` of a radial sum of order `(k)` to a product of spheres lies in
`M_{(k)}`. -/
theorem polySphereRadialClass_smoothDirac_polyRadialSum_mem
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ) (ρ : Fin N → ℝ)
    (hG : ∀ q σ i, DifferentiableAt ℝ (G σ i)
      (polyBlockRadiusSq m (polySphereRadialPoint m ρ q)))
    (hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (smoothDirac (polyRadialSum m k G) (polySphereRadialPoint m ρ q))) :
    polySphereRadialClass m ρ (smoothDirac (polyRadialSum m k G)) hc ∈
      polySphereMonogenicL2 m k := by
  have heq : polySphereRadialClass m ρ (smoothDirac (polyRadialSum m k G)) hc =
      ∑ τ, ∑ i, ((∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
        polyaxialLaurentCoeffSmooth m k j (!τ j) (G (blockFlip j τ) i) (fun j => ρ j ^ 2)) *
          ∏ j, ρ j ^ (k j + (τ j).toNat)) • polySphereRestrictL2 m (polySignPoly m τ k i) := by
    simp only [polySphereRestrictL2, LinearMap.coe_comp, Function.comp_apply,
      ← map_smul, ← map_sum, polySphereRadialClass]
    change polySphereContinuousL2 m _ = polySphereContinuousL2 m _
    congr 1
    ext q s
    have h1 := smoothDirac_polyRadialSum k G (hG q)
    have h2 : polyBlockRadiusSq m (polySphereRadialPoint m ρ q) = fun j => ρ j ^ 2 :=
      funext (polyBlockRadiusSq_polySphereRadialPoint ρ q)
    rw [h2] at h1
    simp only [ContinuousMap.coe_mk, h1, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, polySphereRestrictCoord_apply, map_sum, map_smul,
      cliffordPolynomialRealize_polySphereRadialPoint (blockEuler_polySignPoly _ k _) ρ q,
      smul_smul, polySphereRestrict]
  rw [heq]
  refine Submodule.sum_mem _ fun τ _ => Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ ?_
  exact (le_iSup (fun s => polySpherePieceL2 m s k) τ)
    (mem_polySpherePieceL2.2 ⟨_, (polySignBasis m k i).2, rfl⟩)

end Monogenic

/-- **The components of a monogenic function are monogenic** ([DSS92, II.2.3.3, Theorem,
pp. 237–238]), `m_j ≥ 1`: let `f` be of class `C¹` and monogenic on an open `U` containing the
products of spheres of radii `ρ ∈ W`, `W` open in `(0, ∞)ᴺ`. Then the component
`Π_{(k)} f` (`polyComponent`, which represents `Π_{(k)} f|_ρ` on every such product,
`polySphereRadialClassFn_polyComponent`) is monogenic at every point `(ρ_1ω_1, …, ρ_Nω_N)`,
`ρ ∈ W`: `∂ₓ Π_{(k)} f = Π_{(k)} ∂ₓ f = 0`. -/
theorem smoothDirac_polyComponent_eq_zero (hm : ∀ j, 0 < m j)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (hD : ∀ x ∈ U, smoothDirac f x = 0) {W : Set (Fin N → ℝ)} (hW : IsOpen W)
    (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j) (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (k : Fin N → ℕ) {ρ : Fin N → ℝ} (hρW : ρ ∈ W) (q : PolySphere m) :
    smoothDirac (polyComponent hm f k) (polySphereRadialPoint m ρ q) = 0 := by
  -- the component and its domain
  obtain ⟨UR, hURdef⟩ : ∃ UR, UR = polyBlockRadiusSq m ⁻¹' polySqRadiusSet W := ⟨_, rfl⟩
  have hUR : IsOpen UR := hURdef ▸ (isOpen_polySqRadiusSet hW).preimage
    continuous_polyBlockRadiusSq
  have hR : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m)
      (polyComponent hm f k y)) UR := hURdef ▸ contDiffOn_polyComponent hU hf hW hS
  have hSR : ∀ ρ' ∈ W, ∀ q, polySphereRadialPoint m ρ' q ∈ UR := fun ρ' hρ' q => by
    rw [hURdef, mem_preimage, funext (polyBlockRadiusSq_polySphereRadialPoint ρ' q)]
    refine ⟨fun j => pow_pos (hpos ρ' hρ' j) 2, ?_⟩
    have : (fun j => √(ρ' j ^ 2)) = ρ' := funext fun j => Real.sqrt_sq (hpos ρ' hρ' j).le
    rw [this]
    exact hρ'
  have hρ : ∀ j, ρ j ≠ 0 := fun j => (hpos ρ hρW j).ne'
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW ρ hρW
  have hball : ∀ j, ∀ t ∈ Metric.ball (ρ j) ε, Function.update ρ j t ∈ W := fun j t ht =>
    hεW (update_mem_ball hε j ht)
  -- the Euler terms agree
  have hE : ∀ j, (polySphereMonogenicL2 m k).starProjection (polySphereRadialClass m ρ
      (smoothBlockEuler (polyBlock m j) (polyComponent hm f k))
      (continuous_coord_smoothBlockEuler hUR hR ρ (hSR ρ hρW) _)) =
      (polySphereMonogenicL2 m k).starProjection (polySphereRadialClass m ρ
        (smoothBlockEuler (polyBlock m j) f)
        (continuous_coord_smoothBlockEuler hU hf ρ (hS ρ hρW) _)) := by
    intro j
    have hdR := hasDerivAt_polySphereRadialClassFn hUR hR (hρ j) hε
      (fun t ht q => hSR _ (hball j t ht) q)
    have hdf := (polySphereMonogenicL2 m k).starProjection.hasFDerivAt.comp_hasDerivAt (ρ j)
      (hasDerivAt_polySphereRadialClassFn hU hf (hρ j) hε (fun t ht q => hS _ (hball j t ht) q))
    have heq : (fun t => (polySphereMonogenicL2 m k).starProjection
        (polySphereRadialClassFn m (Function.update ρ j t) f)) =ᶠ[𝓝 (ρ j)]
        fun t => polySphereRadialClassFn m (Function.update ρ j t) (polyComponent hm f k) := by
      filter_upwards [Metric.ball_mem_nhds (ρ j) hε] with t ht
      exact (polySphereRadialClassFn_polyComponent hm f k (hpos _ (hball j t ht))).symm
    have h := (hdf.congr_of_eventuallyEq heq.symm).unique hdR
    have h2 := congrArg (polySphereMonogenicL2 m k).starProjection h
    have hidem : ∀ v, (polySphereMonogenicL2 m k).starProjection
        ((polySphereMonogenicL2 m k).starProjection v) =
        (polySphereMonogenicL2 m k).starProjection v := fun v =>
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ v)
    simp only [map_smul, hidem] at h2
    exact (smul_right_injective _ (inv_ne_zero (hρ j))) h2.symm
  have hS0R := hSR ρ hρW
  have hS0 := hS ρ hρW
  -- the pieces agree
  have hclassR : polySphereRadialClass m ρ (polyComponent hm f k)
      (hR.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS0R) =
      (polySphereMonogenicL2 m k).starProjection (polySphereRadialClass m ρ f
        (hf.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS0)) := by
    rw [← polySphereRadialClassFn_eq, ← polySphereRadialClassFn_eq]
    exact polySphereRadialClassFn_polyComponent hm f k (hpos ρ hρW)
  have hP : ∀ σ, (polySpherePieceL2 m σ k).starProjection (polySphereRadialClass m ρ
      (polyComponent hm f k)
        (hR.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS0R)) =
      (polySpherePieceL2 m σ k).starProjection (polySphereRadialClass m ρ f
        (hf.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS0)) := by
    intro σ
    rw [hclassR, ← ContinuousLinearMap.comp_apply,
      Submodule.starProjection_comp_starProjection_of_le
        (show polySpherePieceL2 m σ k ≤ polySphereMonogenicL2 m k from
          le_iSup (fun s => polySpherePieceL2 m s k) σ)]
  -- `Π_{(k)} (∂ₓ R)|_ρ = Π_{(k)} (∂ₓ f)|_ρ = 0`
  have hzero : (polySphereMonogenicL2 m k).starProjection (polySphereRadialClass m ρ
      (smoothDirac (polyComponent hm f k)) (continuous_coord_smoothDirac hUR hR ρ hS0R)) = 0 := by
    rw [polySphereRadialClass_smoothDirac hUR hR ρ hS0R, map_sum]
    simp only [starProjection_polySphereMonogenicL2_smoothBlockDirac hm hUR hR hρ hS0R k, hP,
      hE]
    exact sum_polySphereVecL2_eq_zero_of_smoothDirac_eq_zero hm hU hf hD hρ hS0 k
  -- `(∂ₓ R)|_ρ ∈ M_{(k)}`
  have hG : ∀ q σ i, DifferentiableAt ℝ (polyComponentG hm f k σ i)
      (polyBlockRadiusSq m (polySphereRadialPoint m ρ q)) := fun q σ i =>
    ((contDiffOn_polyComponentG hU hf hW hS σ i).differentiableOn one_ne_zero _
      (by have := hSR ρ hρW q; rwa [hURdef] at this)).differentiableAt
      ((isOpen_polySqRadiusSet hW).mem_nhds (by have := hSR ρ hρW q; rwa [hURdef] at this))
  have hmem : polySphereRadialClass m ρ (smoothDirac (polyComponent hm f k))
      (continuous_coord_smoothDirac hUR hR ρ hS0R) ∈ polySphereMonogenicL2 m k :=
    polySphereRadialClass_smoothDirac_polyRadialSum_mem (k := k)
      (polyComponentG hm f k) ρ hG (continuous_coord_smoothDirac hUR hR ρ hS0R)
  have hcl0 : polySphereRadialClass m ρ (smoothDirac (polyComponent hm f k))
      (continuous_coord_smoothDirac hUR hR ρ hS0R) = 0 := by
    rw [← Submodule.starProjection_eq_self_iff.2 hmem]
    exact hzero
  have h0 := congrArg (fun F => F q) (eq_zero_of_polySphereContinuousL2_eq_zero hcl0)
  simp only [ContinuousMap.coe_mk, ContinuousMap.zero_apply,
    map_eq_zero_iff _ (euclideanCliffordCoordinateEquiv (polyDim m)).injective] at h0
  exact h0

end CliffordAnalysis
