/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereKernelL2

/-!
# `[Π_{(k)}, ∂_{r_j}] = 0` for the integral form of `Π_{(k)}`

[DSS92, II.2.3.2, Lemma (i), p. 236]: on `L₂(Ω; V) ∩ C(Ω; V)`, `Π_{(k)}` commutes with
`∂_{r_j}`, "as `Π_{(k)}` is an angular and `∂_{r_j}` a radial operator, … immediately from the
integral representation (2.5)" (p. 237). This file proves that for a function `f(t, ω)` on
`ℝ × S`, `t` standing for one radius `r_j` with the others fixed, continuous with a continuous
partial derivative `∂_t f`:

* `hasDerivAt_continuousMap_of_partial` — on a compact space, `t ↦ f(t, ·) ∈ C(S, E)` has the
  derivative `∂_t f(t, ·)` for the sup norm, by the mean value theorem and the uniform
  continuity of `∂_t f`.
* `hasDerivAt_starProjection_polySphereMonogenicL2` — **(i) in `L₂(S; V)`**:
  `∂_t Π_{(k)} f(t, ·) = Π_{(k)} ∂_t f(t, ·)`, `Π_{(k)}` being continuous and linear.
* `IsSeparableKernel.exists_clm` — for a separable kernel and fixed `ω`,
  `g ↦ ∫_S G(ω, η) g(η) dΣ(η)` is a continuous linear functional on `L₂(S; V)`.
* `hasDerivAt_polySphereKernelProjection` — **(i) for (2.5)**, pointwise: for every `ω ∈ S`,
  `∂_t ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(t, η) dΣ(η) =
  ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ ∂_t f(t, η) dΣ(η)`.

## Deviations from the source

The source's `f` is continuous on `Ω`; here the radius `r_j` is a real parameter `t` and the
hypotheses (continuity of `f(t, ·)` for each `t`, of `∂_t f` jointly) are the ones the argument
uses. `V = Cl_{0,m}`, `m_j ≥ 1`, `2k_j + m_j − 2 ≠ 0` for the identification with the
projection; the pointwise statement for the integral needs neither.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Differentiating a family of continuous functions on a compact space -/

section Curry

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **A family `f(t, ·)` of continuous functions on a compact space with a jointly continuous
partial derivative `∂_t f` is differentiable in `C(Y, E)`**, with derivative `∂_t f(t, ·)`. -/
theorem hasDerivAt_continuousMap_of_partial {f f' : ℝ → Y → E} (hf : ∀ t, Continuous (f t))
    (hf' : Continuous fun p : ℝ × Y => f' p.1 p.2)
    (hd : ∀ t y, HasDerivAt (fun s => f s y) (f' t y) t) (t₀ : ℝ) :
    HasDerivAt (fun t => (⟨f t, hf t⟩ : C(Y, E)))
      ⟨f' t₀, hf'.comp (continuous_const.prodMk continuous_id)⟩ t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hc : Continuous fun t =>
      (⟨f' t, hf'.comp (continuous_const.prodMk continuous_id)⟩ : C(Y, E)) :=
    (ContinuousMap.curry ⟨fun p : ℝ × Y => f' p.1 p.2, hf'⟩).continuous
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuous_iff.1 hc t₀ ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
  have hb : ∀ τ ∈ Metric.ball t₀ δ, ‖f' τ y - f' t₀ y‖ ≤ ε := by
    intro τ hτ
    have := hδε τ hτ
    rw [← dist_eq_norm]
    exact ((ContinuousMap.dist_apply_le_dist y).trans_lt this).le
  have hg : ∀ τ, HasDerivAt (fun τ => f τ y - τ • f' t₀ y) (f' τ y - f' t₀ y) τ := fun τ => by
    have := (hd τ y).sub ((hasDerivAt_id τ).smul_const (f' t₀ y))
    convert this using 1
    · funext s
      simp
    · simp
  have key := (convex_ball t₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => f τ y - τ • f' t₀ y) (f' := fun τ => f' τ y - f' t₀ y)
    (fun τ _ => (hg τ).hasDerivWithinAt)
    hb (Metric.mem_ball_self hδ)
    (show t₀ + h ∈ Metric.ball t₀ δ by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← sub_zero h, ← dist_eq_norm]
      exact hh)
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply]
  rw [add_sub_cancel_left] at key
  convert key using 2
  rw [add_smul]
  abel

end Curry

/-! ## `(i)` in `L₂(S; V)` -/

variable {N : ℕ} {m : Fin N → ℕ}

/-- **(i) in `L₂(S; V)`** ([DSS92, II.2.3.2, Lemma (i), p. 236]), `m_j ≥ 1`: for `f(t, ·)`
continuous on `S` with a jointly continuous `∂_t f`, `t ↦ Π_{(k)} f(t, ·)` has the derivative
`Π_{(k)} ∂_t f(t, ·)` in `L₂(S; V)`. -/
theorem hasDerivAt_starProjection_polySphereMonogenicL2 (k : Fin N → ℕ)
    {f f' : ℝ → PolySphere m → EuclideanCliffordCoordinates (polyDim m)}
    (hf : ∀ t, Continuous (f t)) (hf' : Continuous fun p : ℝ × PolySphere m => f' p.1 p.2)
    (hd : ∀ t ω, HasDerivAt (fun s => f s ω) (f' t ω) t) (t₀ : ℝ) :
    HasDerivAt (fun t => (polySphereMonogenicL2 m k).starProjection
        (polySphereContinuousL2 m ⟨f t, hf t⟩))
      ((polySphereMonogenicL2 m k).starProjection (polySphereContinuousL2 m
        ⟨f' t₀, hf'.comp (continuous_const.prodMk continuous_id)⟩)) t₀ :=
  ((polySphereMonogenicL2 m k).starProjection.comp (polySphereContinuousL2 m)).hasFDerivAt
    |>.comp_hasDerivAt t₀ (hasDerivAt_continuousMap_of_partial hf hf' hd t₀)

/-! ## `(i)` for the integral form -/

/-- **A separable kernel at a fixed `ω` is a continuous linear functional on `L₂(S; V)`**:
`g ↦ ∫_S G(ω, η) g(η) dΣ(η)`. -/
theorem IsSeparableKernel.exists_clm
    {G : PolySphere m → PolySphere m → EuclideanCliffordAlgebra (polyDim m)}
    (hG : IsSeparableKernel G) (ω : PolySphere m) :
    ∃ Λ : PolySphereL2 m →L[ℝ] EuclideanCliffordCoordinates (polyDim m), ∀ g, Λ g =
      euclideanCliffordCoordinateEquiv (polyDim m)
        (cliffordCoordIntegral (polySphereMeasure m) fun η =>
          G ω η * polySphereL2Clifford g η) := by
  obtain ⟨ι, _, w, b, hw, hb, hGe⟩ := hG
  set e := euclideanCliffordCoordinateEquiv (polyDim m)
  refine ⟨∑ i, (LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ LinearMap.mulLeft ℝ (b i ω) ∘ₗ
    e.symm.toLinearMap)).comp (polySphereWeightL2 ⟨w i, hw i⟩), fun g => ?_⟩
  have hfun : (fun η => G ω η * polySphereL2Clifford g η) = fun η => ∑ i,
      b i ω * (w i η • polySphereL2Clifford g η) := by
    funext η
    rw [hGe, Finset.sum_mul]
    simp only [smul_mul_assoc, mul_smul_comm]
  rw [hfun, cliffordCoordIntegral_finset_sum
    (F := fun i η => b i ω * (w i η • polySphereL2Clifford g η)) _
    fun i _ => integrable_coord_linearMap
    (LinearMap.mulLeft ℝ (b i ω)) (integrable_coord_smul_polySphereL2Clifford (hw i) g), map_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordCoordIntegral_mul_left _ (integrable_coord_smul_polySphereL2Clifford (hw i) g)]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe, LinearMap.mulLeft_apply, polySphereWeightL2_apply, ContinuousMap.coe_mk]
  congr 2
  rw [cliffordCoordIntegral]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp [coord_polySphereL2Clifford]

/-- `∫ (∑_σ ω^σ K_{(k)}(ω, η) η̄^σ) F(η) dΣ(η) = ∑_σ ω^σ ∫ K_{(k)}(ω, η) η̄^σ F(η) dΣ(η)` for
`F` integrable against continuous functions. -/
theorem cliffordCoordIntegral_sum_polySphereSignKernel_mul (k : Fin N → ℕ)
    {F : PolySphere m → EuclideanCliffordAlgebra (polyDim m)}
    (hF : ∀ g : PolySphere m → EuclideanCliffordAlgebra (polyDim m),
      (Continuous fun η => euclideanCliffordCoordinateEquiv (polyDim m) (g η)) →
        Integrable (fun η => euclideanCliffordCoordinateEquiv (polyDim m) (g η * F η))
          (polySphereMeasure m)) (ω : PolySphere m) :
    cliffordCoordIntegral (polySphereMeasure m) (fun η => (∑ σ ∈ Finset.univ,
        polySphereSign m σ ω *
          (polySphereMonogenicKernel m k ω η * cliffordConj (polySphereSign m σ η))) * F η) =
      ∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
        polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) * F η) := by
  simp only [Finset.sum_mul]
  rw [cliffordCoordIntegral_finset_sum _ fun σ _ =>
    hF _ (continuous_coord_polySphereSignKernel k σ ω)]
  exact Finset.sum_congr rfl fun σ _ => cliffordCoordIntegral_polySphereSignKernel_mul k σ hF ω

/-- **(i) for the integral form (2.5)** ([DSS92, II.2.3.2, Lemma (i), pp. 236–237]): for
`f(t, ·)` continuous on `S` with a jointly continuous `∂_t f`, and every `ω ∈ S`,
`∂_t ∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ f(t, η) dΣ(η) =
∑_σ ω^σ ∫_S K_{(k)}(ω, η) η̄^σ ∂_t f(t, η) dΣ(η)`, `f` read in Clifford coordinates. -/
theorem hasDerivAt_polySphereKernelProjection (k : Fin N → ℕ)
    {f f' : ℝ → PolySphere m → EuclideanCliffordCoordinates (polyDim m)}
    (hf : ∀ t, Continuous (f t)) (hf' : Continuous fun p : ℝ × PolySphere m => f' p.1 p.2)
    (hd : ∀ t ω, HasDerivAt (fun s => f s ω) (f' t ω) t) (t₀ : ℝ) (ω : PolySphere m) :
    HasDerivAt (fun t => euclideanCliffordCoordinateEquiv (polyDim m)
        (∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
          polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) *
            (euclideanCliffordCoordinateEquiv (polyDim m)).symm (f t η))))
      (euclideanCliffordCoordinateEquiv (polyDim m)
        (∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
          polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) *
            (euclideanCliffordCoordinateEquiv (polyDim m)).symm (f' t₀ η)))) t₀ := by
  obtain ⟨Λ, hΛ⟩ := (isSeparableKernel_sum (X := PolySphere m) (Y := PolySphere m)
    Finset.univ fun σ => isSeparableKernel_polySphereSignKernel (m := m) k σ).exists_clm ω
  have hval : ∀ (g : C(PolySphere m, EuclideanCliffordCoordinates (polyDim m))),
      Λ (polySphereContinuousL2 m g) = euclideanCliffordCoordinateEquiv (polyDim m)
        (∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
          polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) *
            (euclideanCliffordCoordinateEquiv (polyDim m)).symm (g η))) := by
    intro g
    have hcl : polySphereL2Clifford (polySphereContinuousL2 m g) =ᵐ[polySphereMeasure m]
        fun η => (euclideanCliffordCoordinateEquiv (polyDim m)).symm (g η) := by
      filter_upwards [polySphereContinuousL2_ae_eq g] with η h
      simp [polySphereL2Clifford, h]
    rw [hΛ, cliffordCoordIntegral_mul_congr_ae hcl,
      cliffordCoordIntegral_sum_polySphereSignKernel_mul (m := m) k (fun g' hg' =>
        (continuous_coord_mul hg' (show Continuous fun η =>
          euclideanCliffordCoordinateEquiv (polyDim m)
            ((euclideanCliffordCoordinateEquiv (polyDim m)).symm (g η)) by
          simpa using g.continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) ω]
  have h := (Λ.comp (polySphereContinuousL2 m)).hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_continuousMap_of_partial hf hf' hd t₀)
  have hfun : (fun t => euclideanCliffordCoordinateEquiv (polyDim m)
      (∑ σ, polySphereSign m σ ω * cliffordCoordIntegral (polySphereMeasure m) fun η =>
        polySphereMonogenicKernel m k ω η * (cliffordConj (polySphereSign m σ η) *
          (euclideanCliffordCoordinateEquiv (polyDim m)).symm (f t η)))) =
      ⇑(Λ.comp (polySphereContinuousL2 m)) ∘ fun t => (⟨f t, hf t⟩ : C(PolySphere m, _)) :=
    funext fun t => (hval ⟨f t, hf t⟩).symm
  rw [ContinuousLinearMap.comp_apply, hval] at h
  rw [hfun]
  exact h

end CliffordAnalysis
