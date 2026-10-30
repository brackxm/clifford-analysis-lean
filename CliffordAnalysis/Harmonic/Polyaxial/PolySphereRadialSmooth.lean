/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereRadialLaurent

/-!
# `ρ ↦ f|_ρ` is differentiable in all radii

[DSS92, II.2.3.1–2.3.4, pp. 235–239] treats `Π_{(k)} f` as a function of the radii
`(r_1, …, r_n)` and differentiates it. For `f` of class `C¹` near the products of spheres of
radii close to `ρ`, this file proves that `ρ ↦ f|_ρ ∈ L₂(S; V)`, and hence `ρ ↦ Π_{(k)} f|_ρ`, is
Fréchet differentiable in `ρ ∈ ℝᴺ`, the derivative in the direction `v` being the restriction of
`Df(ρω)(v_1ω_1, …, v_Nω_N)`:

* `hasFDerivAt_continuousMap_of_partial_local` — a family `f(t, ·)` of continuous functions on a
  compact space, `t` in a normed space, with a partial derivative `D_t f` jointly continuous near
  `t₀`, is Fréchet differentiable at `t₀` in `C(Y, E)`.
* `polySphereRadialPointCLM` — `ρ ↦ (ρ_1ω_1, …, ρ_Nω_N)` is linear.
* `hasFDerivAt_polySphereRadialClassFn` — **the Fréchet derivative of `ρ ↦ f|_ρ`** in `L₂(S; V)`.
* `continuousMapFlipCLM`, `polyRadialPartial`, `contDiffOn_polySphereRadialClassFn` —
  **`ρ ↦ f|_ρ` is `C¹`** on every open set of radii whose products of spheres lie in the domain
  of `f`; composing with `Π_{(k)}` or `P^σ_{(k)}`, so are the components of `f` in the radii.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace CliffordAnalysis

section Curry

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Y : Type*} [UniformSpace Y]
  [CompactSpace Y] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The continuous linear map `v ↦ (y ↦ L(y) v)` of a continuous family of operators `L`. -/
def continuousMapApplyCLM {L : Y → P →L[ℝ] E} (hL : Continuous L) : P →L[ℝ] C(Y, E) :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun y => L y v, hL.clm_apply continuous_const⟩
      map_add' := fun v w => ContinuousMap.ext fun y => by simp
      map_smul' := fun c v => ContinuousMap.ext fun y => by simp }
    ‖(⟨L, hL⟩ : C(Y, P →L[ℝ] E))‖ fun v => by
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
      exact ((L y).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        ((⟨L, hL⟩ : C(Y, P →L[ℝ] E)).norm_coe_le_norm y) (norm_nonneg v))

theorem continuousMapApplyCLM_apply {L : Y → P →L[ℝ] E} (hL : Continuous L) (v : P) (y : Y) :
    continuousMapApplyCLM hL v y = L y v :=
  rfl

/-- `L ↦ (v ↦ (y ↦ L(y) v))`, a continuous linear map `C(Y, P →L E) →L (P →L C(Y, E))`. -/
def continuousMapFlipCLM : C(Y, P →L[ℝ] E) →L[ℝ] (P →L[ℝ] C(Y, E)) :=
  LinearMap.mkContinuous
    { toFun := fun (L : C(Y, P →L[ℝ] E)) => continuousMapApplyCLM L.continuous
      map_add' := fun L L' => ContinuousLinearMap.ext fun v => ContinuousMap.ext fun y => by
        simp [continuousMapApplyCLM_apply]
      map_smul' := fun c L => ContinuousLinearMap.ext fun v => ContinuousMap.ext fun y => by
        simp [continuousMapApplyCLM_apply] }
    1 fun L => by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) fun v => ?_
      refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
      change ‖L y v‖ ≤ _
      exact ((L y).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (L.norm_coe_le_norm y) (norm_nonneg v))

theorem continuousMapFlipCLM_apply (L : C(Y, P →L[ℝ] E)) :
    continuousMapFlipCLM L = continuousMapApplyCLM L.continuous :=
  rfl

/-- **Fréchet differentiation of a family of continuous functions** on a compact space: if
`F t = f(t, ·)` for `t` near `t₀`, with `D_t f(t, y)` existing there and jointly continuous, then
`F` has at `t₀` the derivative `v ↦ (y ↦ D_t f(t₀, y) v)` in `C(Y, E)`. -/
theorem hasFDerivAt_continuousMap_of_partial_local [FiniteDimensional ℝ P] {f : P → Y → E}
    {f' : P → Y → P →L[ℝ] E}
    {F : P → C(Y, E)} {t₀ : P} {ε : ℝ} (hε : 0 < ε)
    (hF : ∀ t ∈ Metric.ball t₀ ε, ⇑(F t) = f t)
    (hf' : ContinuousOn (fun p : P × Y => f' p.1 p.2) (Metric.ball t₀ ε ×ˢ univ))
    (hd : ∀ t ∈ Metric.ball t₀ ε, ∀ y, HasFDerivAt (fun s => f s y) (f' t y) t)
    (hc : Continuous (f' t₀)) :
    HasFDerivAt F (continuousMapApplyCLM hc) t₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro η hη
  have : ProperSpace P := FiniteDimensional.proper_real P
  have hTU : TendstoUniformly f' (f' t₀) (𝓝 t₀) :=
    ContinuousOn.tendstoUniformly (f := f') (Metric.ball_mem_nhds t₀ hε) hf'
  have hU := Metric.tendstoUniformly_iff.1 hTU η hη
  obtain ⟨δ, hδ, hδη⟩ := Metric.eventually_nhds_iff.1 hU
  have hδ'0 : 0 < min δ ε := lt_min hδ hε
  have hsub : Metric.ball t₀ (min δ ε) ⊆ Metric.ball t₀ ε :=
    Metric.ball_subset_ball (min_le_right _ _)
  filter_upwards [Metric.ball_mem_nhds (0 : P) hδ'0] with h hh
  have hth : t₀ + h ∈ Metric.ball t₀ (min δ ε) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← sub_zero h, ← dist_eq_norm]
    exact hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
  have hb : ∀ τ ∈ Metric.ball t₀ (min δ ε), ‖f' τ y - f' t₀ y‖ ≤ η := by
    intro τ hτ
    have := hδη (lt_of_lt_of_le hτ (min_le_left _ _)) y
    rw [← dist_eq_norm, dist_comm]
    exact this.le
  have hg : ∀ τ ∈ Metric.ball t₀ (min δ ε), HasFDerivAt (fun τ => f τ y - f' t₀ y τ)
      (f' τ y - f' t₀ y) τ := fun τ hτ => (hd τ (hsub hτ) y).sub (f' t₀ y).hasFDerivAt
  have key := (convex_ball t₀ (min δ ε)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun τ => f τ y - f' t₀ y τ) (f' := fun τ => f' τ y - f' t₀ y)
    (fun τ hτ => (hg τ hτ).hasFDerivWithinAt) hb (Metric.mem_ball_self hδ'0) hth
  simp only [ContinuousMap.sub_apply, continuousMapApplyCLM_apply,
    hF _ (hsub hth), hF _ (hsub (Metric.mem_ball_self hδ'0))]
  rw [add_sub_cancel_left, map_add] at key
  convert key using 2
  abel

end Curry

variable {N : ℕ} {m : Fin N → ℕ}

variable (m) in
/-- `ρ ↦ (ρ_1ω_1, …, ρ_Nω_N)` for fixed `ω`, a continuous linear map. -/
def polySphereRadialPointCLM (q : PolySphere m) : (Fin N → ℝ) →L[ℝ] EuclideanPoint (polyDim m) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ρ => polySphereRadialPoint m ρ q
      map_add' := fun ρ ρ' => by
        simp only [polySphereRadialPoint, ← polyFlattenEquiv_add]
        congr 1
        funext j
        simp [add_smul]
      map_smul' := fun c ρ => by
        simp only [polySphereRadialPoint, RingHom.id_apply, ← polyFlattenEquiv_smul]
        congr 1
        funext j
        simp [smul_smul] }

theorem polySphereRadialPointCLM_apply (q : PolySphere m) (ρ : Fin N → ℝ) :
    polySphereRadialPointCLM m q ρ = polySphereRadialPoint m ρ q :=
  rfl

theorem continuous_polySphereRadialPointCLM :
    Continuous (polySphereRadialPointCLM m) :=
  continuous_clm_apply.2 fun ρ => continuous_polySphereRadialPoint ρ

/-- **`ρ ↦ f|_ρ` is Fréchet differentiable in `L₂(S; V)`**: for `f` of class `C¹` on an open set
containing the products of spheres of radii in the ball of radius `ε` about `ρ`, the derivative
in the direction `v` is the class of `ω ↦ Df(ρω)(vω)`. -/
theorem hasFDerivAt_polySphereRadialClassFn
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    {ρ : Fin N → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ ρ' ∈ Metric.ball ρ ε, ∀ q, polySphereRadialPoint m ρ' q ∈ U) :
    ∃ hc : Continuous fun q => (fderiv ℝ (fun y => euclideanCliffordCoordinateEquiv (polyDim m)
        (f y)) (polySphereRadialPoint m ρ q)).comp (polySphereRadialPointCLM m q),
      HasFDerivAt (fun ρ' => polySphereRadialClassFn m ρ' f)
        ((polySphereContinuousL2 m).comp (continuousMapApplyCLM hc)) ρ := by
  classical
  obtain ⟨Fc, hFc⟩ : ∃ Fc, Fc = fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y) :=
    ⟨_, rfl⟩
  rw [← hFc] at hf ⊢
  have hS0 : ∀ q, polySphereRadialPoint m ρ q ∈ U := fun q => hS ρ (Metric.mem_ball_self hε) q
  have hγ : Continuous fun p : (Fin N → ℝ) × PolySphere m => polySphereRadialPoint m p.1 p.2 :=
    continuous_polyPolarReal
  have hfd := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hc : Continuous fun q => (fderiv ℝ Fc (polySphereRadialPoint m ρ q)).comp
      (polySphereRadialPointCLM m q) :=
    (hfd.comp_continuous (continuous_polySphereRadialPoint ρ) hS0).clm_comp
      continuous_polySphereRadialPointCLM
  refine ⟨hc, ?_⟩
  obtain ⟨F, hF⟩ : ∃ F : (Fin N → ℝ) → C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)),
      F = fun ρ' => if hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
        (f (polySphereRadialPoint m ρ' q)) then ⟨_, hc⟩ else 0 := ⟨_, rfl⟩
  have hfun : (fun ρ' => polySphereRadialClassFn m ρ' f) =
      fun ρ' => polySphereContinuousL2 m (F ρ') := by
    funext ρ'
    simp only [hF, polySphereRadialClassFn]
    split_ifs with h
    · rfl
    · exact (map_zero _).symm
  have hcont : ∀ ρ' ∈ Metric.ball ρ ε, Continuous fun q => euclideanCliffordCoordinateEquiv
      (polyDim m) (f (polySphereRadialPoint m ρ' q)) := fun ρ' hρ' => by
    have := hf.continuousOn.comp_continuous (hγ.comp (continuous_const.prodMk continuous_id))
      (fun q => hS ρ' hρ' q)
    rw [hFc] at this
    exact this
  have hmaps : MapsTo (fun p : (Fin N → ℝ) × PolySphere m => polySphereRadialPoint m p.1 p.2)
      (Metric.ball ρ ε ×ˢ univ) U := fun p hp => hS p.1 hp.1 p.2
  have hd := hasFDerivAt_continuousMap_of_partial_local (F := F) (t₀ := ρ)
    (f := fun ρ' q => Fc (polySphereRadialPoint m ρ' q))
    (f' := fun ρ' q => (fderiv ℝ Fc (polySphereRadialPoint m ρ' q)).comp
      (polySphereRadialPointCLM m q)) hε
    (fun ρ' hρ' => by
      rw [hF]
      simp only [hcont ρ' hρ', ↓reduceDIte, ContinuousMap.coe_mk, hFc])
    ((hfd.comp hγ.continuousOn hmaps).clm_comp
      (continuous_polySphereRadialPointCLM.comp continuous_snd).continuousOn)
    (fun ρ' hρ' q => ((hf.contDiffAt (hU.mem_nhds (hS ρ' hρ' q))).differentiableAt
      one_ne_zero).hasFDerivAt.comp ρ' (polySphereRadialPointCLM m q).hasFDerivAt)
    hc
  rw [hfun]
  exact (polySphereContinuousL2 m).hasFDerivAt.comp ρ hd

variable (m) in
/-- The radial derivative `v ↦ Df(ρω)(v_1ω_1, …, v_Nω_N)` of `f` at `ρω`. -/
abbrev polyRadialPartial
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (ρ : Fin N → ℝ)
    (q : PolySphere m) : (Fin N → ℝ) →L[ℝ] EuclideanCliffordCoordinates (polyDim m) :=
  (fderiv ℝ (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y))
    (polySphereRadialPoint m ρ q)).comp (polySphereRadialPointCLM m q)

/-- **`ρ ↦ f|_ρ` is `C¹` in the radii** in `L₂(S; V)`: for `f` of class `C¹` on an open set
containing the products of spheres of radii in an open `W`. -/
theorem contDiffOn_polySphereRadialClassFn
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    {W : Set (Fin N → ℝ)} (hW : IsOpen W) (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U) :
    ContDiffOn ℝ 1 (fun ρ => polySphereRadialClassFn m ρ f) W := by
  classical
  have hfd := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hγ : Continuous fun p : (Fin N → ℝ) × PolySphere m => polySphereRadialPoint m p.1 p.2 :=
    continuous_polyPolarReal
  obtain ⟨G, hG⟩ : ∃ G : (Fin N → ℝ) → C(PolySphere m, (Fin N → ℝ) →L[ℝ]
      EuclideanCliffordCoordinates (polyDim m)), G = fun ρ =>
        if h : Continuous fun q => polyRadialPartial m f ρ q then ⟨_, h⟩ else 0 := ⟨_, rfl⟩
  have hball : ∀ ρ ∈ W, ∃ ε > 0, Metric.ball ρ ε ⊆ W := fun ρ hρ => Metric.isOpen_iff.1 hW ρ hρ
  have hderiv : ∀ ρ ∈ W, HasFDerivAt (fun ρ' => polySphereRadialClassFn m ρ' f)
      ((polySphereContinuousL2 m).comp (continuousMapFlipCLM (G ρ))) ρ := by
    intro ρ hρ
    obtain ⟨ε, hε, hεW⟩ := hball ρ hρ
    obtain ⟨hc, hd⟩ := hasFDerivAt_polySphereRadialClassFn hU hf hε
      (fun ρ' hρ' q => hS ρ' (hεW hρ') q)
    have hG' : G ρ = ⟨_, hc⟩ := by
      rw [hG]
      simp only [hc, ↓reduceDIte]
    rw [hG', continuousMapFlipCLM_apply]
    exact hd
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen hW]
  refine ⟨fun ρ hρ => (hderiv ρ hρ).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr (f := fun ρ => (polySphereContinuousL2 m).comp
    (continuousMapFlipCLM (G ρ))) ?_ fun ρ hρ => (hderiv ρ hρ).fderiv
  refine ((ContinuousLinearMap.compL ℝ _ _ _ (polySphereContinuousL2 m)).continuous.comp
    continuousMapFlipCLM.continuous).comp_continuousOn ?_
  intro ρ hρ
  obtain ⟨ε, hε, hεW⟩ := hball ρ hρ
  refine ContinuousAt.continuousWithinAt ?_
  have hmaps : MapsTo (fun p : (Fin N → ℝ) × PolySphere m => polySphereRadialPoint m p.1 p.2)
      (Metric.ball ρ ε ×ˢ univ) U := fun p hp => hS p.1 (hεW hp.1) p.2
  have hcont : ContinuousOn (fun p : (Fin N → ℝ) × PolySphere m =>
      polyRadialPartial m f p.1 p.2)
      (Metric.ball ρ ε ×ˢ univ) :=
    (hfd.comp hγ.continuousOn hmaps).clm_comp
      (continuous_polySphereRadialPointCLM.comp continuous_snd).continuousOn
  have hTU := ContinuousOn.tendstoUniformly (f := fun ρ' q =>
    polyRadialPartial m f ρ' q)
    (Metric.ball_mem_nhds ρ hε) hcont
  have hGeq : ∀ ρ' ∈ Metric.ball ρ ε, ⇑(G ρ') = fun q =>
      polyRadialPartial m f ρ' q := by
    intro ρ' hρ'
    have hc' : Continuous fun q => polyRadialPartial m f ρ' q :=
      (hfd.comp_continuous (continuous_polySphereRadialPoint ρ')
        (fun q => hS ρ' (hεW hρ') q)).clm_comp continuous_polySphereRadialPointCLM
    rw [hG]
    simp only [hc', ↓reduceDIte, ContinuousMap.coe_mk]
  rw [ContinuousAt, ContinuousMap.tendsto_iff_tendstoUniformly]
  rw [Metric.tendstoUniformly_iff] at hTU ⊢
  intro η hη
  filter_upwards [hTU η hη, Metric.ball_mem_nhds ρ hε] with ρ' h₁ h₂ q
  have e₁ : G ρ q = polyRadialPartial m f ρ q := congrFun (hGeq ρ (Metric.mem_ball_self hε)) q
  have e₂ : G ρ' q = polyRadialPartial m f ρ' q := congrFun (hGeq ρ' h₂) q
  show dist (G ρ q) (G ρ' q) < η
  rw [e₁, e₂]
  exact h₁ q

end CliffordAnalysis
