/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicQuaternion
public import CliffordAnalysis.Harmonic.PolyharmonicConvergence

/-!
# Weierstrass's theorem for (k)-monogenic functions of a quaternion variable

[Bra76b, Theorem 1.7, p. 140; BraHM, Theorem 4.1, p. 6]: for `f : ℝ⁴ → ℍ` and
`D = ∂₀ + i∂₁ + j∂₂ + k∂₃` (`quaternionDirac`), a locally uniform limit of left-`(k)`-monogenic
functions on an open set is left-`(k)`-monogenic (`quaternionDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn`),
and every `Dⁱfⱼ` converges locally uniformly to `Dⁱf`
(`tendstoLocallyUniformlyOn_quaternionDirac_iterate`).

## The argument

Through `Φ ∘ σ : ℍ → Cl_{0,4}` (`ckToVector 3 ∘ quaternionCorner`), a left-`(k)`-monogenic `f` is
polyharmonic, `Δᵏ(Φσf) = 0` (`smoothLaplacian_iterate_ckToVector_eqOn_zero`), so a locally uniform
limit of such is smooth and its first derivatives are the limits of theirs
(`tendstoLocallyUniformlyOn_fderiv_of_polyharmonic`, `Harmonic/PolyharmonicConvergence.lean`);
`Φσ` has a continuous linear left inverse, and `D` is a fixed linear combination of first
derivatives (`quaternionDirac_eq_quaternionDiracOfFDeriv`). By induction on `i`, `Dⁱfⱼ`, again
left-`(k)`-monogenic, converges to `Dⁱf`; at `i = k` the limit is `0`.

The paper's own statement: `Literature/Brackx1976NonKMonogenicPoints.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv 4

/-- `q ↦ 𝔈(Φ(σ q))`, the coordinates of `ℍ ↪ Cl_{0,3} ↪ Cl_{0,4}`. -/
def quaternionVectorCoord : ℍ →L[ℝ] EuclideanCliffordCoordinates 4 :=
  (ckCoordinateMap (n := 3) (ckToVector 3)).comp quaternionCornerCoord

/-- A left inverse of `quaternionVectorCoord`. -/
def quaternionVectorCoordInv : EuclideanCliffordCoordinates 4 →L[ℝ] ℍ :=
  quaternionCornerCoordInv.comp (ckToVectorCoordInv 3)

theorem quaternionVectorCoord_apply (q : ℍ) :
    quaternionVectorCoord q = 𝔈 4 (ckToVector 3 (quaternionCorner q)) := by
  simp [quaternionVectorCoord, ckCoordinateMap, quaternionCornerCoord_apply]

theorem quaternionVectorCoordInv_apply (q : ℍ) :
    quaternionVectorCoordInv (quaternionVectorCoord q) = q := by
  rw [quaternionVectorCoordInv, ContinuousLinearMap.comp_apply, quaternionVectorCoord_apply,
    ckToVectorCoordInv_apply, ← quaternionCornerCoord_apply, quaternionCornerCoordInv_apply]

/-- The `Cl_{0,4}`-valued form `Φ(σ f)` of `f : ℝ⁴ → ℍ`. -/
def quaternionVectorForm (f : EuclideanPoint 4 → ℍ) :
    EuclideanPoint 4 → EuclideanCliffordAlgebra 4 :=
  fun y => ckToVector 3 (quaternionCorner (f y))

theorem cliffordCoordinatesL2_quaternionVectorForm (f : EuclideanPoint 4 → ℍ) :
    cliffordCoordinatesL2 (quaternionVectorForm f) = quaternionVectorCoord ∘ f ∘ 𝔢 := by
  funext z
  simp [cliffordCoordinatesL2, cliffordCoordinates_apply, quaternionVectorForm,
    quaternionVectorCoord_apply]

/-- `f = Ψ ∘ u ∘ 𝔢⁻¹` for `u` the coordinates of `Φ(σ f)`. -/
theorem eq_quaternionVectorCoordInv_comp (f : EuclideanPoint 4 → ℍ) :
    f = fun y => quaternionVectorCoordInv
      (cliffordCoordinatesL2 (quaternionVectorForm f) ((𝔢).symm y)) := by
  funext y
  simp [cliffordCoordinatesL2_quaternionVectorForm, quaternionVectorCoordInv_apply]

/-- `Φ(σ f)` is smooth with `f`. -/
theorem cliffordSmoothOn_quaternionVectorForm {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hf : ContDiffOn ℝ ∞ f U) :
    CliffordSmoothOn (quaternionVectorForm f) U := by
  rw [cliffordSmoothOn_iff]
  refine (quaternionVectorCoord.contDiff.comp_contDiffOn hf).congr fun y _ => ?_
  simp [cliffordCoordinates_apply, quaternionVectorForm, quaternionVectorCoord_apply]

/-- **A left-`(k)`-monogenic function is polyharmonic in its `Cl_{0,4}`-valued form**: for `f`
smooth on `U` open with `Dᵏ f = 0`, `Φ(σ f)` is smooth with `Δᵏ Φ(σ f) = 0`. -/
theorem quaternionVectorForm_polyharmonic {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    CliffordSmoothOn (quaternionVectorForm f) U ∧
      ∀ y ∈ U, (smoothLaplacian^[k] (quaternionVectorForm f)) y = 0 :=
  ⟨cliffordSmoothOn_quaternionVectorForm hf, fun _ hy =>
    smoothLaplacian_iterate_ckToVector_eqOn_zero (n := 3) hU
      (contDiffOn_quaternionCornerCoord hf) (eqOn_ckPointDirac_iterate_quaternionCorner hD) hy⟩

/-- `D` read off the derivative of the coordinates of `Φ(σ f)`:
`Λ T = Ψ(T e₀) + iΨ(T e₁) + jΨ(T e₂) + kΨ(T e₃)`. -/
def quaternionDiracOfFDeriv :
    (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanCliffordCoordinates 4) →L[ℝ] ℍ :=
  let e : Fin 4 → (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanCliffordCoordinates 4) →L[ℝ] ℍ :=
    fun i => quaternionVectorCoordInv.comp
      (ContinuousLinearMap.apply ℝ _ ((𝔢).symm (standardBasisVector i)))
  e 0 + (ContinuousLinearMap.mul ℝ ℍ ⟨0, 1, 0, 0⟩).comp (e 1) +
    (ContinuousLinearMap.mul ℝ ℍ ⟨0, 0, 1, 0⟩).comp (e 2) +
    (ContinuousLinearMap.mul ℝ ℍ ⟨0, 0, 0, 1⟩).comp (e 3)

set_option maxRecDepth 8000 in
/-- **`D f(x) = Λ(Du(𝔢⁻¹x))`** for `f` smooth on `U` open, `x ∈ U`, `u` the coordinates of
`Φ(σ f)`. -/
theorem quaternionDirac_eq_quaternionDiracOfFDeriv {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : EuclideanPoint 4}
    (hx : x ∈ U) :
    quaternionDirac f x = quaternionDiracOfFDeriv
      (fderiv ℝ (cliffordCoordinatesL2 (quaternionVectorForm f)) ((𝔢).symm x)) := by
  set u := cliffordCoordinatesL2 (quaternionVectorForm f)
  have hsm := (cliffordSmoothOn_quaternionVectorForm hf).contDiffOn_cliffordCoordinatesL2
  have hd : DifferentiableAt ℝ u ((𝔢).symm x) :=
    (hsm.contDiffAt ((hU.preimage (𝔢).continuous).mem_nhds (by simpa using hx))).differentiableAt
      (by simp)
  have hfd : fderiv ℝ f x = quaternionVectorCoordInv.comp
      ((fderiv ℝ u ((𝔢).symm x)).comp ((𝔢).symm : EuclideanPoint 4 →L[ℝ] _)) := by
    conv_lhs => rw [eq_quaternionVectorCoordInv_comp f]
    exact (quaternionVectorCoordInv.hasFDerivAt.comp x
      (hd.hasFDerivAt.comp x (𝔢).symm.hasFDerivAt)).fderiv
  have hp : ∀ i, quaternionPartial i f x =
      quaternionVectorCoordInv (fderiv ℝ u ((𝔢).symm x) ((𝔢).symm (standardBasisVector i))) :=
    fun i => by rw [quaternionPartial, hfd]; rfl
  simp only [quaternionDirac, hp, quaternionDiracOfFDeriv, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.mul_apply']

/-- If `h = 0` on an open `U`, so is every `Dʳ h`. -/
theorem quaternionDirac_iterate_eqOn_zero_of_eqOn_zero {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) {h : EuclideanPoint 4 → ℍ} (h0 : EqOn h 0 U) (r : ℕ) :
    EqOn (quaternionDirac^[r] h) 0 U := by
  induction r with
  | zero => exact h0
  | succ r ih =>
    intro y hy
    have hfd : fderiv ℝ (quaternionDirac^[r] h) y = 0 := by
      have hev : quaternionDirac^[r] h =ᶠ[𝓝 y] fun _ => (0 : ℍ) :=
        Filter.eventuallyEq_of_mem (hU.mem_nhds hy) ih
      rw [hev.fderiv_eq]
      exact fderiv_const_apply _
    simp [Function.iterate_succ_apply', quaternionDirac, quaternionPartial, hfd]

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → EuclideanPoint 4 → ℍ}
  {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}

set_option maxRecDepth 8000 in
/-- **`D` passes to locally uniform limits of left-`(k)`-monogenic functions**: the limit is
smooth, and `D Fⱼ → D f` locally uniformly. -/
theorem tendstoLocallyUniformlyOn_quaternionDirac {k : ℕ} (hU : IsOpen U)
    (hF : ∀ᶠ j in l, ContDiffOn ℝ ∞ (F j) U ∧ EqOn (quaternionDirac^[k] (F j)) 0 U)
    (hlim : TendstoLocallyUniformlyOn F f l U) :
    ContDiffOn ℝ ∞ f U ∧
      TendstoLocallyUniformlyOn (fun j => quaternionDirac (F j)) (quaternionDirac f) l U := by
  have hlim' : TendstoLocallyUniformlyOn
      (fun j => cliffordCoordinatesL2 (quaternionVectorForm (F j)))
      (cliffordCoordinatesL2 (quaternionVectorForm f)) l (𝔢 ⁻¹' U) := by
    simp only [cliffordCoordinatesL2_quaternionVectorForm]
    exact (quaternionVectorCoord.uniformContinuous.comp_tendstoLocallyUniformlyOn hlim).comp
      (𝔢) (fun _ hz => hz) (𝔢).continuous.continuousOn
  obtain ⟨hsm, hfd⟩ := tendstoLocallyUniformlyOn_fderiv_of_polyharmonic (N := 4) (m := k)
    (by norm_num) hU (hF.mono fun _ hj => quaternionVectorForm_polyharmonic hU hj.1 hj.2) hlim'
  have hf : ContDiffOn ℝ ∞ f U := by
    have h := quaternionVectorCoordInv.contDiff.comp_contDiffOn
      ((cliffordSmoothOn_iff.1 hsm))
    refine h.congr fun y _ => ?_
    simp [cliffordCoordinates_apply, quaternionVectorForm, ← quaternionVectorCoord_apply,
      quaternionVectorCoordInv_apply]
  refine ⟨hf, ?_⟩
  have hmaps : MapsTo (𝔢).symm U (𝔢 ⁻¹' U) := fun x hx => by simpa using hx
  refine TendstoLocallyUniformlyOn.congr_right (TendstoLocallyUniformlyOn.congr_eventually
    ((quaternionDiracOfFDeriv.uniformContinuous.comp_tendstoLocallyUniformlyOn hfd).comp
      (𝔢).symm hmaps (𝔢).symm.continuous.continuousOn) ?_)
    fun x hx => (quaternionDirac_eq_quaternionDiracOfFDeriv hU hf hx).symm
  filter_upwards [hF] with j hj x hx
  exact (quaternionDirac_eq_quaternionDiracOfFDeriv hU hj.1 hx).symm

/-- **Weierstrass's theorem for `Dᵏ`, with derivatives** [BraHM, Theorem 4.1, p. 6]: for
left-`(k)`-monogenic `Fⱼ` on `U` open converging locally uniformly to `f`, every `Dⁱ f` is smooth
and `Dⁱ Fⱼ → Dⁱ f` locally uniformly. -/
theorem tendstoLocallyUniformlyOn_quaternionDirac_iterate {k : ℕ} (hU : IsOpen U)
    (hF : ∀ᶠ j in l, ContDiffOn ℝ k (F j) U ∧ EqOn (quaternionDirac^[k] (F j)) 0 U)
    (hlim : TendstoLocallyUniformlyOn F f l U) (i : ℕ) :
    ContDiffOn ℝ ∞ (quaternionDirac^[i] f) U ∧
      TendstoLocallyUniformlyOn (fun j => quaternionDirac^[i] (F j)) (quaternionDirac^[i] f) l U := by
  have hpoly : ∀ i, ∀ᶠ j in l, ContDiffOn ℝ ∞ (quaternionDirac^[i] (F j)) U ∧
      EqOn (quaternionDirac^[k] (quaternionDirac^[i] (F j))) 0 U := fun i => by
    filter_upwards [hF] with j hj
    have hs := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hj.1 hj.2
    refine ⟨contDiffOn_infty.2 fun m => contDiffOn_quaternionDirac_iterate i hU
      (hs.of_le (by exact_mod_cast le_top)), ?_⟩
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply]
    exact quaternionDirac_iterate_eqOn_zero_of_eqOn_zero hU hj.2 i
  induction i with
  | zero => exact ⟨(tendstoLocallyUniformlyOn_quaternionDirac hU (hpoly 0) hlim).1, hlim⟩
  | succ i ih =>
    obtain ⟨-, h2⟩ := tendstoLocallyUniformlyOn_quaternionDirac hU (hpoly i) ih.2
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact contDiffOn_infty.2 fun m => contDiffOn_quaternionDirac_iterate (m := m) 1 hU
        (ih.1.of_le (by exact_mod_cast le_top))
    · simp only [Function.iterate_succ_apply']; exact h2

/-- **Weierstrass's theorem** [Bra76b, Theorem 1.7, p. 140]: a locally uniform limit of
left-`(k)`-monogenic functions on an open `U ⊆ ℝ⁴` is left-`(k)`-monogenic, and smooth. -/
theorem quaternionDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn {k : ℕ} (hU : IsOpen U)
    (hF : ∀ᶠ j in l, ContDiffOn ℝ k (F j) U ∧ EqOn (quaternionDirac^[k] (F j)) 0 U)
    (hlim : TendstoLocallyUniformlyOn F f l U) :
    ContDiffOn ℝ ∞ f U ∧ EqOn (quaternionDirac^[k] f) 0 U := by
  refine ⟨(tendstoLocallyUniformlyOn_quaternionDirac_iterate hU hF hlim 0).1, fun y hy => ?_⟩
  have h := (tendstoLocallyUniformlyOn_quaternionDirac_iterate hU hF hlim k).2.tendsto_at hy
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [hF] with j hj
  exact (hj.2 hy).symm

end Limits

end CliffordAnalysis
