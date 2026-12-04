/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicQuaternionConvergence
public import CliffordAnalysis.Harmonic.PolymonogenicSingularity

/-!
# Removable singularities of (k)-monogenic functions of a quaternion variable

[Bra76b, Theorem 6.1, p. 146]: for `f : ℝ⁴ → ℍ` and `D = ∂₀ + i∂₁ + j∂₂ + k∂₃`, a function
left-`(k)`-monogenic on `Ω ∖ {0}` whose `Dʲ f`, `j < k`, are bounded on a punctured ball about `0`
extends to a function left-`(k)`-monogenic on `Ω` (`exists_quaternionDirac_iterate_extension_of_bounded`).

## The argument

As for `Cl_{0,N}`-valued functions (`Harmonic/PolymonogenicSingularity.lean`), by induction on `k`
through `D f`, with three pieces in `ℍ`:

* **`k = 1`** (`exists_quaternionDirac_extension_of_bounded`): through `Φσ : ℍ → Cl_{0,4}`,
  `D(Φσ w) = θσ(D w)`, and the removable singularity theorem for monogenic functions of `ℝ⁴`.
* **`D u = G` near a point** (`exists_quaternionDirac_eqOn_ball`): `u = D̄V` with `ΔV = G`, since
  `D D̄ = Δ` (`quaternionDirac_quaternionConjDirac`, by the symmetry of second derivatives) and
  Poisson's equation is solvable in `Cl_{0,4}` (`exists_smoothLaplacian_eq_of_cliffordSmoothOn`),
  read back in `ℍ` through `Φσ`.
* **The value at `0`**: `Dᵏ h` is continuous and vanishes off `0`, so at `0` too.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## `D D̄ = Δ` -/

/-- **`D̄f = ∂₀f − i∂₁f − j∂₂f − k∂₃f`**. -/
def quaternionConjDirac (f : EuclideanPoint 4 → ℍ) (x : EuclideanPoint 4) : ℍ :=
  quaternionPartial 0 f x - ⟨0, 1, 0, 0⟩ * quaternionPartial 1 f x -
    ⟨0, 0, 1, 0⟩ * quaternionPartial 2 f x - ⟨0, 0, 0, 1⟩ * quaternionPartial 3 f x

/-- `∂ₐ∂_b f(x) = D²f(x)(eₐ, e_b)`. -/
theorem quaternionPartial_quaternionPartial {f : EuclideanPoint 4 → ℍ} {x : EuclideanPoint 4}
    (hf : ContDiff ℝ ∞ f) (a b : Fin 4) :
    quaternionPartial a (quaternionPartial b f) x =
      fderiv ℝ (fderiv ℝ f) x (standardBasisVector a) (standardBasisVector b) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
  have h := (hd.hasFDerivAt.clm_apply
    (hasFDerivAt_const (standardBasisVector b : EuclideanPoint 4) x)).fderiv
  show fderiv ℝ (fun y => fderiv ℝ f y (standardBasisVector b)) x (standardBasisVector a) = _
  rw [h]
  simp

/-- `∂ₐ(c f + g) = c ∂ₐf + ∂ₐg`, for differentiable `f`, `g`. -/
theorem quaternionPartial_const_mul_add {f g : EuclideanPoint 4 → ℍ} {x : EuclideanPoint 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (c : ℍ) (a : Fin 4) :
    quaternionPartial a (fun y => c * f y + g y) x =
      c * quaternionPartial a f x + quaternionPartial a g x := by
  have h : HasFDerivAt (fun y => c * f y + g y) (c • fderiv ℝ f x + fderiv ℝ g x) x :=
    (hf.hasFDerivAt.const_mul c).add hg.hasFDerivAt
  simp only [quaternionPartial]
  rw [h.fderiv]
  rfl

/-- **`D D̄ = Δ`** on smooth functions. -/
theorem quaternionDirac_quaternionConjDirac {V : EuclideanPoint 4 → ℍ} (hV : ContDiff ℝ ∞ V)
    (x : EuclideanPoint 4) :
    quaternionDirac (quaternionConjDirac V) x = quaternionLaplacian V x := by
  have hP : ∀ b, ContDiff ℝ ∞ (quaternionPartial b V) := fun b =>
    (hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hd : ∀ b y, DifferentiableAt ℝ (quaternionPartial b V) y := fun b y =>
    ((hP b).differentiable (by simp)) y
  have hD : quaternionConjDirac V = fun y => (1 : ℍ) * quaternionPartial 0 V y +
      ((-⟨0, 1, 0, 0⟩ : ℍ) * quaternionPartial 1 V y + ((-⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 V y +
        ((-⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 V y + 0))) := by
    funext y; simp only [quaternionConjDirac]; noncomm_ring
  have hpa : ∀ a, quaternionPartial a (quaternionConjDirac V) x =
      quaternionPartial a (quaternionPartial 0 V) x -
        ⟨0, 1, 0, 0⟩ * quaternionPartial a (quaternionPartial 1 V) x -
        ⟨0, 0, 1, 0⟩ * quaternionPartial a (quaternionPartial 2 V) x -
        ⟨0, 0, 0, 1⟩ * quaternionPartial a (quaternionPartial 3 V) x := by
    intro a
    rw [hD]
    have h0 : DifferentiableAt ℝ (fun _ : EuclideanPoint 4 => (0 : ℍ)) x := differentiableAt_const _
    have h3 : DifferentiableAt ℝ
        (fun y => (-⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 V y + 0) x :=
      ((hd 3 x).const_mul _).add h0
    have h2 : DifferentiableAt ℝ (fun y => (-⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 V y +
        ((-⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 V y + 0)) x :=
      ((hd 2 x).const_mul _).add h3
    have h1 : DifferentiableAt ℝ (fun y => (-⟨0, 1, 0, 0⟩ : ℍ) * quaternionPartial 1 V y +
        ((-⟨0, 0, 1, 0⟩ : ℍ) * quaternionPartial 2 V y +
          ((-⟨0, 0, 0, 1⟩ : ℍ) * quaternionPartial 3 V y + 0))) x :=
      ((hd 1 x).const_mul _).add h2
    rw [quaternionPartial_const_mul_add (hd 0 x) h1, quaternionPartial_const_mul_add (hd 1 x) h2,
      quaternionPartial_const_mul_add (hd 2 x) h3, quaternionPartial_const_mul_add (hd 3 x) h0]
    simp only [quaternionPartial, fderiv_const_apply, zero_apply, add_zero]
    noncomm_ring
  have hs := (hV.contDiffAt (x := x)).isSymmSndFDerivAt (n := ∞) (by simp)
  simp only [quaternionDirac, quaternionLaplacian, hpa, Fin.sum_univ_four,
    quaternionPartial_quaternionPartial hV]
  rw [hs (standardBasisVector 1) (standardBasisVector 0),
    hs (standardBasisVector 2) (standardBasisVector 0),
    hs (standardBasisVector 3) (standardBasisVector 0),
    hs (standardBasisVector 2) (standardBasisVector 1),
    hs (standardBasisVector 3) (standardBasisVector 1),
    hs (standardBasisVector 3) (standardBasisVector 2)]
  ext <;> simp <;> ring

/-- `D̄` preserves smoothness. -/
theorem contDiff_quaternionConjDirac {V : EuclideanPoint 4 → ℍ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (quaternionConjDirac V) := by
  have hP : ∀ b, ContDiff ℝ ∞ (quaternionPartial b V) := fun b =>
    (hV.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  exact (((hP 0).sub (contDiff_const.mul (hP 1))).sub (contDiff_const.mul (hP 2))).sub
    (contDiff_const.mul (hP 3))

/-! ## Local pieces -/

/-- `Dʳ` of two functions agreeing on an open set agree there. -/
theorem quaternionDirac_iterate_eqOn_of_eqOn {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {f g : EuclideanPoint 4 → ℍ} (h : EqOn f g U) (r : ℕ) :
    EqOn (quaternionDirac^[r] f) (quaternionDirac^[r] g) U := by
  induction r with
  | zero => exact h
  | succ r ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact quaternionDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) ih)

/-- `D(f − g) = Df − Dg` at a point where both are differentiable. -/
theorem quaternionDirac_sub_apply {f g : EuclideanPoint 4 → ℍ} {x : EuclideanPoint 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    quaternionDirac (fun y => f y - g y) x = quaternionDirac f x - quaternionDirac g x := by
  have h : ∀ j, quaternionPartial j (fun y => f y - g y) x =
      quaternionPartial j f x - quaternionPartial j g x := fun j => by
    simp only [quaternionPartial]
    rw [fderiv_fun_sub hf hg]
    rfl
  simp only [quaternionDirac, h]
  noncomm_ring

set_option maxRecDepth 8000 in
/-- **`D u = G` near a point**: for `G` smooth on `U` open and `x ∈ U`, there are a ball
`B(x, r) ⊆ U` and a smooth `u` on `ℝ⁴` with `D u = G` on it: `u = D̄V` with `ΔV = bG`, `b` a bump
equal to `1` near `x`. -/
theorem exists_quaternionDirac_eqOn_ball {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {G : EuclideanPoint 4 → ℍ} (hG : ContDiffOn ℝ ∞ G U) {x : EuclideanPoint 4} (hx : x ∈ U) :
    ∃ r > 0, Metric.ball x r ⊆ U ∧ ∃ u : EuclideanPoint 4 → ℍ, ContDiff ℝ ∞ u ∧
      ∀ y ∈ Metric.ball x r, quaternionDirac u y = G y := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  let b : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsupp : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp [b]; linarith)).trans hball
  set bG : EuclideanPoint 4 → ℍ := fun y => b y • G y
  have hbG : ContDiff ℝ ∞ bG := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ U
    · exact b.contDiff.contDiffAt.smul (hG.contDiffAt (hU.mem_nhds hy))
    · have hy' : y ∉ tsupport b := fun h => hy (hsupp h)
      refine (contDiffAt_const (c := (0 : ℍ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy'] with z hz
      simp [bG, hz]
  obtain ⟨W, hW, hΔW⟩ := exists_smoothLaplacian_eq_of_cliffordSmoothOn (n := 3) (by norm_num)
    (cliffordSmoothOn_quaternionVectorForm (U := univ) hbG.contDiffOn)
  set V : EuclideanPoint 4 → ℍ := fun y => quaternionVectorCoordInv (cliffordCoordinates W y)
  have hV : ContDiff ℝ ∞ V :=
    quaternionVectorCoordInv.contDiff.comp (contDiffOn_univ.1 (cliffordSmoothOn_iff.1 hW))
  set L : EuclideanCliffordAlgebra 4 →ₗ[ℝ] EuclideanCliffordAlgebra 4 :=
    (ckToVector 3).comp (quaternionCorner.comp
      (quaternionVectorCoordInv.toLinearMap.comp (𝔈 4).toLinearMap))
  have hVL : quaternionVectorForm V = fun y => L (W y) := by
    funext y; simp [quaternionVectorForm, V, L, cliffordCoordinates_apply]
  have hΔV : ∀ y, quaternionLaplacian V y = bG y := fun y => by
    have h1 := smoothLaplacian_ckToVector_quaternionCorner isOpen_univ hV.contDiffOn (mem_univ y)
    have h2 := smoothLaplacian_comp_linearMap_apply L
      (((contDiffOn_univ.1 (cliffordSmoothOn_iff.1 hW)).contDiffAt).of_le (by simp) : ContDiffAt ℝ 2
        (cliffordCoordinates W) y)
    change smoothLaplacian (quaternionVectorForm V) y = _ at h1
    rw [hVL, h2, hΔW] at h1
    have h3 : L (quaternionVectorForm bG y) = quaternionVectorForm bG y := by
      simp only [L, quaternionVectorForm, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        LinearEquiv.coe_coe, ← quaternionVectorCoord_apply, quaternionVectorCoordInv_apply]
    rw [h3] at h1
    exact quaternionCorner_injective (ckToVector_injective h1.symm)
  refine ⟨ε / 4, by positivity, (Metric.ball_subset_ball (by linarith)).trans hball,
    quaternionConjDirac V, contDiff_quaternionConjDirac hV, fun y hy => ?_⟩
  rw [quaternionDirac_quaternionConjDirac hV, hΔV]
  simp only [bG, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy), one_smul]

set_option maxRecDepth 8000 in
/-- **The removable singularity theorem for left monogenic functions** of a quaternion variable:
for `w` smooth with `D w = 0` on `Ω ∖ {0}` and bounded on a punctured ball, there is `h` smooth
on `Ω` with `h = w` off `0`: through `Φσ`, `D(Φσ w) = θσ(D w) = 0`, and the theorem in `ℝ⁴`
(`exists_update_smoothDirac_eqOn_zero_of_bounded`). -/
theorem exists_quaternionDirac_extension_of_bounded {Ω : Set (EuclideanPoint 4)} (hΩ : IsOpen Ω)
    (h0 : (0 : EuclideanPoint 4) ∈ Ω) {w : EuclideanPoint 4 → ℍ}
    (hw : ContDiffOn ℝ ∞ w (Ω \ {0})) (hD : EqOn (quaternionDirac w) 0 (Ω \ {0})) {R M : ℝ}
    (hR : 0 < R) (hbd : ∀ x, x ≠ 0 → euclideanNorm x < R → ‖w x‖ ≤ M) :
    ∃ h : EuclideanPoint 4 → ℍ, ContDiffOn ℝ ∞ h Ω ∧ EqOn h w (Ω \ {0}) := by
  have hΩ0 : IsOpen (Ω \ {0}) := hΩ.sdiff isClosed_singleton
  set F := quaternionVectorForm w
  have hF : CliffordSmoothOn F (Ω \ {0}) := cliffordSmoothOn_quaternionVectorForm hw
  have hDF : EqOn (smoothDirac F) 0 (Ω \ {0}) := fun y hy => by
    have hd : DifferentiableAt ℝ (fun z => 𝔈 3 (quaternionCorner (w z))) y :=
      (contDiffOn_quaternionCornerCoord hw).differentiableOn (by simp) y hy
        |>.differentiableAt (hΩ0.mem_nhds hy)
    change smoothDirac (fun z => ckToVector 3 (quaternionCorner (w z))) y = 0
    rw [smoothDirac_ckToVector hd, ckPointDirac_quaternionCorner, hD hy, Pi.zero_apply, map_zero,
      map_zero]
  have hbF : ∀ x, x ≠ 0 → euclideanNorm x < R →
      ‖cliffordCoordinates F x‖ ≤ ‖quaternionVectorCoord‖ * M := fun x hx hxR => by
    have : cliffordCoordinates F x = quaternionVectorCoord (w x) := by
      simp [F, quaternionVectorForm, cliffordCoordinates_apply, quaternionVectorCoord_apply]
    rw [this]
    exact (quaternionVectorCoord.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hbd x hx hxR) (norm_nonneg _))
  obtain ⟨a, ha, haD⟩ := exists_update_smoothDirac_eqOn_zero_of_bounded (n := 4) (by norm_num) hΩ h0
    (hF.cliffordContDiffOn 2) hDF hR hbF
  have hs := cliffordSmoothOn_of_smoothDirac_eqOn_zero (by norm_num) hΩ (ha.of_le (by norm_num)) haD
  refine ⟨fun y => quaternionVectorCoordInv (cliffordCoordinates (Function.update F 0 a) y),
    quaternionVectorCoordInv.contDiff.comp_contDiffOn (cliffordSmoothOn_iff.1 hs), fun y hy => ?_⟩
  simp only [Function.update_of_ne hy.2, cliffordCoordinates_apply, F, quaternionVectorForm,
    ← quaternionVectorCoord_apply, quaternionVectorCoordInv_apply]

/-- A function continuous at `0` and vanishing on a punctured neighbourhood vanishes at `0`. -/
theorem eq_zero_of_continuousAt_of_eqOn_sdiff {g : EuclideanPoint 4 → ℍ}
    {Ω : Set (EuclideanPoint 4)} (h0 : Ω ∈ 𝓝 (0 : EuclideanPoint 4)) (hg : ContinuousAt g 0)
    (hz : EqOn g 0 (Ω \ {0})) : g 0 = 0 := by
  refine tendsto_nhds_unique (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set (EuclideanPoint 4)) h0] with y hy
  exact (hz ⟨hy.2, hy.1⟩).symm

/-! ## The theorem -/

/-- **The removable singularity theorem for `Dᵏ`** [Bra76b, Theorem 6.1, p. 146]: for `f : ℝ⁴ → ℍ`
smooth with `Dᵏ f = 0` on `Ω ∖ {0}`, `Ω` open and containing `0`, and `|Dʲ f| ≤ Mⱼ`, `j < k`, on
the punctured ball `0 < |x| < R`, there is `h` smooth on `Ω` with `Dᵏ h = 0` there and `h = f` on
`Ω ∖ {0}`. -/
theorem exists_quaternionDirac_iterate_extension_of_bounded {Ω : Set (EuclideanPoint 4)}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanPoint 4) ∈ Ω) (k : ℕ) {f : EuclideanPoint 4 → ℍ}
    (hf : ContDiffOn ℝ ∞ f (Ω \ {0})) (hD : EqOn (quaternionDirac^[k] f) 0 (Ω \ {0}))
    {R : ℝ} (hR : 0 < R) {M : ℕ → ℝ}
    (hbd : ∀ j < k, ∀ x, x ≠ 0 → euclideanNorm x < R → ‖(quaternionDirac^[j] f) x‖ ≤ M j) :
    ∃ h : EuclideanPoint 4 → ℍ, ContDiffOn ℝ ∞ h Ω ∧ EqOn h f (Ω \ {0}) ∧
      EqOn (quaternionDirac^[k] h) 0 Ω := by
  have hΩ0 : IsOpen (Ω \ {0}) := hΩ.sdiff isClosed_singleton
  -- a smooth extension suffices: `Dᵏ h` vanishes off `0`, and at `0` by continuity
  suffices hext : ∃ h : EuclideanPoint 4 → ℍ, ContDiffOn ℝ ∞ h Ω ∧ EqOn h f (Ω \ {0}) by
    obtain ⟨h, hs, hhf⟩ := hext
    have hoff : EqOn (quaternionDirac^[k] h) 0 (Ω \ {0}) := fun y hy => by
      rw [quaternionDirac_iterate_eqOn_of_eqOn hΩ0 hhf k hy]; exact hD hy
    refine ⟨h, hs, hhf, fun y hy => ?_⟩
    by_cases hy0 : y = 0
    · subst hy0
      have hc := (contDiffOn_quaternionDirac_iterate (m := 0) k hΩ
        (hs.of_le (by exact_mod_cast le_top))).continuousOn
      exact eq_zero_of_continuousAt_of_eqOn_sdiff (hΩ.mem_nhds h0)
        (hc.continuousAt (hΩ.mem_nhds h0)) hoff
    · exact hoff ⟨hy, hy0⟩
  induction k generalizing f M with
  | zero => exact ⟨0, contDiffOn_const, fun y hy => (hD hy).symm⟩
  | succ k ih =>
    -- the theorem for `D f`
    have hDf : ContDiffOn ℝ ∞ (quaternionDirac f) (Ω \ {0}) := contDiffOn_infty.2 fun m =>
      contDiffOn_quaternionDirac_iterate (m := m) 1 hΩ0 (hf.of_le (by exact_mod_cast le_top))
    obtain ⟨G, hG, hGf⟩ := ih (f := quaternionDirac f) (M := fun j => M (j + 1)) hDf
      (fun y hy => by rw [← Function.iterate_succ_apply]; exact hD hy)
      (fun j hj x hx hxR => by
        rw [← Function.iterate_succ_apply]; exact hbd (j + 1) (by omega) x hx hxR)
    -- `D u = G` near `0`
    obtain ⟨r, hr, hrΩ, u, hu, hDu⟩ := exists_quaternionDirac_eqOn_ball hΩ hG h0
    set B := Metric.ball (0 : EuclideanPoint 4) r
    have hB0 : B \ {0} ⊆ Ω \ {0} := sdiff_subset_sdiff_left hrΩ
    set w : EuclideanPoint 4 → ℍ := fun y => f y - u y
    have hw : ContDiffOn ℝ ∞ w (B \ {0}) := (hf.mono hB0).sub hu.contDiffOn
    have hdu : ∀ y, DifferentiableAt ℝ u y := fun y => hu.differentiable (by simp) y
    have hDw : EqOn (quaternionDirac w) 0 (B \ {0}) := fun y hy => by
      have hdf : DifferentiableAt ℝ f y :=
        (hf.contDiffAt (hΩ0.mem_nhds (hB0 hy))).differentiableAt (by simp)
      rw [quaternionDirac_sub_apply hdf (hdu y), hDu y hy.1, ← hGf (hB0 hy), sub_self]
      rfl
    -- `w` is bounded near `0`
    obtain ⟨C, hC⟩ := (isCompact_euclideanClosedBall (0 : EuclideanPoint 4) R).exists_bound_of_continuousOn
      hu.continuous.continuousOn
    have hbw : ∀ x, x ≠ 0 → euclideanNorm x < R → ‖w x‖ ≤ M 0 + C := fun x hx hxR =>
      (norm_sub_le _ _).trans (add_le_add (by simpa using hbd 0 (by omega) x hx hxR)
        (hC x (show euclideanNorm (x - 0) ≤ R by rw [sub_zero]; exact hxR.le)))
    obtain ⟨W, hWs, hWw⟩ := exists_quaternionDirac_extension_of_bounded Metric.isOpen_ball
      (Metric.mem_ball_self hr) hw hDw hR hbw
    -- the extension
    set h := Function.update f 0 (W 0 + u 0)
    have hhB : EqOn h (fun y => W y + u y) B := fun y hy => by
      by_cases hy0 : y = 0
      · subst hy0; simp [h]
      · simp only [h, Function.update_of_ne hy0, hWw ⟨hy, hy0⟩, w, sub_add_cancel]
    have hhf : EqOn h f (Ω \ {0}) := fun y hy => Function.update_of_ne hy.2 _ _
    refine ⟨h, contDiffOn_of_locally_contDiffOn fun y hy => ?_, hhf⟩
    by_cases hy0 : y = 0
    · refine ⟨B, Metric.isOpen_ball, by rw [hy0]; exact Metric.mem_ball_self hr, ?_⟩
      exact ((hWs.add hu.contDiffOn).congr fun z hz => hhB hz).mono inter_subset_right
    · exact ⟨Ω \ {0}, hΩ0, ⟨hy, hy0⟩, (hf.congr fun z hz => hhf hz).mono inter_subset_right⟩

end CliffordAnalysis
