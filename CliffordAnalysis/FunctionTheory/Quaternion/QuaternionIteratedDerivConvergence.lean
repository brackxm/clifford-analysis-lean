/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionLaurentDirac

/-!
# All derivatives of locally uniform limits of (k)-monogenic functions

[BraHM, Theorem 4.1, p. 6], the derivatives: if left-`(k)`-monogenic `Fⱼ : ℝ⁴ → ℍ` converge
locally uniformly on an open `U` to `f`, then every iterated derivative `Dⁿ Fⱼ` (the Fréchet
derivative of order `n`, `iteratedFDeriv`) converges locally uniformly on `U` to `Dⁿ f`.

## The argument

* The partial derivatives `∂ᵢ Fⱼ` converge locally uniformly to `∂ᵢ f`: they are read off the
  derivatives of the coordinates of the polyharmonic `Φ(σ Fⱼ)`, which converge
  (`tendstoLocallyUniformlyOn_quaternionPartial`).
* `∂ᵢ` commutes with `D` on `U`, so `∂ᵢ Fⱼ` is again left-`(k)`-monogenic
  (`quaternionDirac_iterate_quaternionPartial_eqOn`).
* `D^{n+1}G(x)(m) = ∑ᵢ (m_last)ᵢ Dⁿ(∂ᵢG)(x)(m_init)`, so
  `‖D^{n+1}A(x) − D^{n+1}B(x)‖ ≤ ∑ᵢ ‖Dⁿ∂ᵢA(x) − Dⁿ∂ᵢB(x)‖` (`norm_iteratedFDeriv_succ_sub_le`), and
  induction on `n` (`tendstoLocallyUniformlyOn_iteratedFDeriv_of_quaternionDirac_iterate`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

set_option maxRecDepth 8000 in
/-- **`∂ᵢ f(x) = Ψ(Du(𝔢⁻¹x)(𝔢⁻¹eᵢ))`** for `f` smooth on `U` open, `x ∈ U`, `u` the coordinates
of `Φ(σ f)`. -/
theorem quaternionPartial_eq_fderiv_quaternionVectorForm {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : EuclideanPoint 4}
    (hx : x ∈ U) (i : Fin 4) :
    quaternionPartial i f x = quaternionVectorCoordInv
      (fderiv ℝ (cliffordCoordinatesL2 (quaternionVectorForm f)) ((𝔢).symm x)
        ((𝔢).symm (standardBasisVector i))) := by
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
  rw [quaternionPartial, hfd]
  rfl

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → EuclideanPoint 4 → ℍ}
  {f : EuclideanPoint 4 → ℍ} {U : Set (EuclideanPoint 4)}

set_option maxRecDepth 8000 in
/-- **`∂ᵢ` passes to locally uniform limits of left-`(k)`-monogenic functions**:
`∂ᵢ Fⱼ → ∂ᵢ f` locally uniformly. -/
theorem tendstoLocallyUniformlyOn_quaternionPartial {k : ℕ} (hU : IsOpen U)
    (hF : ∀ᶠ j in l, ContDiffOn ℝ ∞ (F j) U ∧ EqOn (quaternionDirac^[k] (F j)) 0 U)
    (hlim : TendstoLocallyUniformlyOn F f l U) (i : Fin 4) :
    TendstoLocallyUniformlyOn (fun j => quaternionPartial i (F j)) (quaternionPartial i f) l U := by
  have hf := (tendstoLocallyUniformlyOn_quaternionDirac hU hF hlim).1
  have hlim' : TendstoLocallyUniformlyOn
      (fun j => cliffordCoordinatesL2 (quaternionVectorForm (F j)))
      (cliffordCoordinatesL2 (quaternionVectorForm f)) l (𝔢 ⁻¹' U) := by
    simp only [cliffordCoordinatesL2_quaternionVectorForm]
    exact (quaternionVectorCoord.uniformContinuous.comp_tendstoLocallyUniformlyOn hlim).comp
      (𝔢) (fun _ hz => hz) (𝔢).continuous.continuousOn
  obtain ⟨-, hfd⟩ := tendstoLocallyUniformlyOn_fderiv_of_polyharmonic (N := 4) (m := k)
    (by norm_num) hU (hF.mono fun _ hj => quaternionVectorForm_polyharmonic hU hj.1 hj.2) hlim'
  set e : (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanCliffordCoordinates 4) →L[ℝ] ℍ :=
    quaternionVectorCoordInv.comp
      (ContinuousLinearMap.apply ℝ _ ((𝔢).symm (standardBasisVector i)))
  have hmaps : MapsTo (𝔢).symm U (𝔢 ⁻¹' U) := fun x hx => by simpa using hx
  refine TendstoLocallyUniformlyOn.congr_right (TendstoLocallyUniformlyOn.congr_eventually
    ((e.uniformContinuous.comp_tendstoLocallyUniformlyOn hfd).comp
      (𝔢).symm hmaps (𝔢).symm.continuous.continuousOn) ?_)
    fun x hx => (quaternionPartial_eq_fderiv_quaternionVectorForm hU hf hx i).symm
  filter_upwards [hF] with j hj x hx
  exact (quaternionPartial_eq_fderiv_quaternionVectorForm hU hj.1 hx i).symm

end Limits

/-- **`Dʳ ∂ᵢ f = ∂ᵢ Dʳ f`** on `U` open, for `f` smooth on `U`. -/
theorem quaternionDirac_iterate_quaternionPartial_eqOn {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ ∞ f U) (i : Fin 4) :
    ∀ r : ℕ, EqOn (quaternionDirac^[r] (quaternionPartial i f))
      (quaternionPartial i (quaternionDirac^[r] f)) U
  | 0 => fun _ _ => rfl
  | r + 1 => fun x hx => by
    have ih := quaternionDirac_iterate_quaternionPartial_eqOn hU hf i r
    have hsm : ContDiffOn ℝ ∞ (quaternionDirac^[r] f) U :=
      contDiffOn_infty.2 fun m => contDiffOn_quaternionDirac_iterate r hU
        (hf.of_le (by exact_mod_cast le_top))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      quaternionDirac_congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hx) ih),
      quaternionDirac_quaternionPartial_of_contDiffAt (hsm.contDiffAt (hU.mem_nhds hx)) i]

/-- **`∂ᵢ` keeps left-`(k)`-monogenic functions left-`(k)`-monogenic**, on `U` open. -/
theorem quaternionPartial_smooth_monogenic {k : ℕ} {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {f : EuclideanPoint 4 → ℍ} (hf : ContDiffOn ℝ ∞ f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) (i : Fin 4) :
    ContDiffOn ℝ ∞ (quaternionPartial i f) U ∧
      EqOn (quaternionDirac^[k] (quaternionPartial i f)) 0 U := by
  refine ⟨contDiffOn_quaternionPartial hU hf i, fun x hx => ?_⟩
  rw [quaternionDirac_iterate_quaternionPartial_eqOn hU hf i k hx,
    quaternionPartial_congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hx) hD) i]
  simp [quaternionPartial]

/-- **`DG(y)v = ∑ᵢ vᵢ ∂ᵢG(y)`**: a linear map on `ℝ⁴` is the sum of its values on the basis. -/
theorem fderiv_apply_eq_sum_quaternionPartial (G : EuclideanPoint 4 → ℍ) (y v : EuclideanPoint 4) :
    fderiv ℝ G y v = ∑ i, v i • quaternionPartial i G y := by
  have hv : v = ∑ i, v i • standardBasisVector i := by
    funext j
    simp [standardBasisVector, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, quaternionPartial]

/-- **`D^{n+1}G(x)(m) = ∑ᵢ (m_last)ᵢ Dⁿ(∂ᵢG)(x)(m_init)`** on `U` open, for `G` smooth on `U`. -/
theorem iteratedFDeriv_succ_apply_eq_sum_quaternionPartial {U : Set (EuclideanPoint 4)}
    (hU : IsOpen U) {G : EuclideanPoint 4 → ℍ} (hG : ContDiffOn ℝ ∞ G U) (n : ℕ)
    {x : EuclideanPoint 4} (hx : x ∈ U) (m : Fin (n + 1) → EuclideanPoint 4) :
    iteratedFDeriv ℝ (n + 1) G x m = ∑ i, m (Fin.last n) i •
      iteratedFDeriv ℝ n (quaternionPartial i G) x (Fin.init m) := by
  have hd : ContDiffAt ℝ n (fun y => fderiv ℝ G y) x :=
    ((hG.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hx)).of_le
      (by exact_mod_cast le_top)
  have hp : ∀ i, ContDiffAt ℝ n (quaternionPartial i G) x := fun i =>
    ((contDiffOn_quaternionPartial hU hG i).contDiffAt (hU.mem_nhds hx)).of_le
      (by exact_mod_cast le_top)
  rw [iteratedFDeriv_succ_apply_right]
  set v := m (Fin.last n)
  have h1 := (ContinuousLinearMap.apply ℝ ℍ v).iteratedFDeriv_comp_left hd le_rfl
  have h2 : iteratedFDeriv ℝ n (fun y => fderiv ℝ G y) x (Fin.init m) v =
      iteratedFDeriv ℝ n ((ContinuousLinearMap.apply ℝ ℍ v) ∘ fun y => fderiv ℝ G y) x
        (Fin.init m) := by
    rw [h1]
    rfl
  rw [h2, show ((ContinuousLinearMap.apply ℝ ℍ v) ∘ fun y => fderiv ℝ G y) =
      fun y => ∑ i, v i • quaternionPartial i G y from
    funext fun y => fderiv_apply_eq_sum_quaternionPartial G y v,
    iteratedFDeriv_fun_sum_apply fun i _ => (hp i).const_smul (v i)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (hp i), smul_apply]

/-- **`‖D^{n+1}A(x) − D^{n+1}B(x)‖ ≤ ∑ᵢ ‖Dⁿ∂ᵢA(x) − Dⁿ∂ᵢB(x)‖`** on `U` open, for `A`, `B`
smooth on `U`. -/
theorem norm_iteratedFDeriv_succ_sub_le {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    {A B : EuclideanPoint 4 → ℍ} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (n : ℕ)
    {x : EuclideanPoint 4} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ (n + 1) A x - iteratedFDeriv ℝ (n + 1) B x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ n (quaternionPartial i A) x -
        iteratedFDeriv ℝ n (quaternionPartial i B) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun m => ?_
  rw [sub_apply,
    iteratedFDeriv_succ_apply_eq_sum_quaternionPartial hU hA n hx,
    iteratedFDeriv_succ_apply_eq_sum_quaternionPartial hU hB n hx, ← Finset.sum_sub_distrib,
    Fin.prod_univ_castSucc]
  calc ‖∑ i, (m (Fin.last n) i • iteratedFDeriv ℝ n (quaternionPartial i A) x (Fin.init m) -
        m (Fin.last n) i • iteratedFDeriv ℝ n (quaternionPartial i B) x (Fin.init m))‖
      ≤ ∑ i, ‖m (Fin.last n) i • (iteratedFDeriv ℝ n (quaternionPartial i A) x -
          iteratedFDeriv ℝ n (quaternionPartial i B) x) (Fin.init m)‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [sub_apply, smul_sub]
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ n (quaternionPartial i A) x -
          iteratedFDeriv ℝ n (quaternionPartial i B) x‖ *
          ((∏ j : Fin n, ‖m (Fin.castSucc j)‖) * ‖m (Fin.last n)‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        have hle := ContinuousMultilinearMap.le_opNorm
          (iteratedFDeriv ℝ n (quaternionPartial i A) x -
            iteratedFDeriv ℝ n (quaternionPartial i B) x) (Fin.init m)
        have hv : ‖m (Fin.last n) i‖ ≤ ‖m (Fin.last n)‖ := norm_le_pi_norm (m (Fin.last n)) i
        calc ‖m (Fin.last n) i‖ * ‖(iteratedFDeriv ℝ n (quaternionPartial i A) x -
              iteratedFDeriv ℝ n (quaternionPartial i B) x) (Fin.init m)‖
            ≤ ‖m (Fin.last n)‖ * (‖iteratedFDeriv ℝ n (quaternionPartial i A) x -
                iteratedFDeriv ℝ n (quaternionPartial i B) x‖ * ∏ j, ‖Fin.init m j‖) :=
              mul_le_mul hv hle (norm_nonneg _) (norm_nonneg _)
          _ = _ := by simp only [Fin.init]; ring
    _ = _ := by rw [Finset.sum_mul]

/-- **All derivatives pass to locally uniform limits of left-`(k)`-monogenic functions**
[BraHM, Theorem 4.1, p. 6]: for left-`(k)`-monogenic `Fⱼ` on `U` open converging locally
uniformly to `f`, the derivatives of order `n` converge locally uniformly, for every `n`. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_of_quaternionDirac_iterate {k : ℕ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (n : ℕ) :
    ∀ {F : ℕ → EuclideanPoint 4 → ℍ} {f : EuclideanPoint 4 → ℍ},
      (∀ j, ContDiffOn ℝ ∞ (F j) U ∧ EqOn (quaternionDirac^[k] (F j)) 0 U) →
      TendstoLocallyUniformlyOn F f atTop U →
      TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ n (F j)) (iteratedFDeriv ℝ n f) atTop U := by
  induction n with
  | zero =>
    intro F f _ hlim
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ (EuclideanPoint 4) ℍ).symm.isometry.uniformContinuous
      |>.comp_tendstoLocallyUniformlyOn hlim
  | succ n ih =>
    intro F f hF hlim
    have hf := (tendstoLocallyUniformlyOn_quaternionDirac (l := atTop) hU
      (Eventually.of_forall hF) hlim).1
    have hpart : ∀ i, TendstoLocallyUniformlyOn
        (fun j => iteratedFDeriv ℝ n (quaternionPartial i (F j)))
        (iteratedFDeriv ℝ n (quaternionPartial i f)) atTop U := fun i =>
      ih (fun j => quaternionPartial_smooth_monogenic hU (hF j).1 (hF j).2 i)
        (tendstoLocallyUniformlyOn_quaternionPartial hU (Eventually.of_forall hF) hlim i)
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    have hε4 : 0 < ε / 4 := by positivity
    choose t ht hev using fun i => Metric.tendstoLocallyUniformlyOn_iff.1 (hpart i) _ hε4 x hx
    refine ⟨(⋂ i, t i) ∩ U, Filter.inter_mem (Filter.iInter_mem.2 ht) self_mem_nhdsWithin, ?_⟩
    filter_upwards [Filter.eventually_all.2 hev] with j hj y hy
    rw [dist_eq_norm]
    calc ‖iteratedFDeriv ℝ (n + 1) f y - iteratedFDeriv ℝ (n + 1) (F j) y‖
        ≤ ∑ i, ‖iteratedFDeriv ℝ n (quaternionPartial i f) y -
            iteratedFDeriv ℝ n (quaternionPartial i (F j)) y‖ :=
          norm_iteratedFDeriv_succ_sub_le hU hf (hF j).1 n hy.2
      _ < ∑ _i : Fin 4, ε / 4 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
          rw [← dist_eq_norm]
          exact hj i y (mem_iInter.1 hy.1 i)
      _ = ε := by simp; ring

/-- [BraHM, Theorem 4.1] with the hypotheses of the paper: `Fⱼ ∈ C_k(Ω)` with `Dᵏ Fⱼ = 0`. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_of_quaternionDirac_iterate' {k : ℕ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (n : ℕ) {F : ℕ → EuclideanPoint 4 → ℍ}
    {f : EuclideanPoint 4 → ℍ}
    (hF : ∀ j, ContDiffOn ℝ k (F j) U ∧ EqOn (quaternionDirac^[k] (F j)) 0 U)
    (hlim : TendstoLocallyUniformlyOn F f atTop U) :
    TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ n (F j)) (iteratedFDeriv ℝ n f) atTop U :=
  tendstoLocallyUniformlyOn_iteratedFDeriv_of_quaternionDirac_iterate hU n
    (fun j => ⟨contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU (hF j).1 (hF j).2, (hF j).2⟩) hlim

end CliffordAnalysis
