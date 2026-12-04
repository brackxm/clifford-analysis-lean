/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotentialBound

/-!
# Limits of functions regular at infinity

[DB79, Theorem 3.1, p. 25]: for `n ≥ 1`, a locally uniform limit in `Ω` of left `(k + 1)`-monogenic
functions regular at infinity with respect to `g_{k+1}` is regular at infinity
(`isCKRegularAtInfinity_of_tendstoLocallyUniformlyOn`): `M̃_k(Ω; A)` is closed in `M_k(Ω; A)`.

## The argument

* `Dᵐ` is a fixed continuous linear map `Lₘ` of the `m`-th derivative of the coordinates
  (`exists_coords_ckPointDirac_iterate_eq`), from `𝔈(Df) = Λ(D(𝔈 ∘ f))` (`coords_ckPointDirac_eq_ckDiracCLM`).
* `D ∂ᵢ = ∂ᵢ D` by the symmetry of second derivatives (`ckPointDirac_ckPartial_eq`), so `∂ᵢ` keeps
  left `(k)`-monogenic functions left `(k)`-monogenic (`ckPartial_smooth_monogenic`); the first
  derivatives of locally uniform limits converge (`tendstoLocallyUniformlyOn_fderiv_coords`, through
  the polyharmonic vector form), and by induction all of them
  (`tendstoLocallyUniformlyOn_iteratedFDeriv_coords`).
* `D^{k+1}(ψ f)` vanishes off the compact `supp ψ ∩ supp(1 − ψ)` (`ckPointDirac_iterate_smul_eq_zero`)
  and there `D^{k+1}(ψ Fⱼ) → D^{k+1}(ψ f)` uniformly, by Leibniz's rule; `g_{k+1}` being locally
  integrable, the representation `ψ(x)Fⱼ(x) = ∫ g_{k+1}(x − t) D^{k+1}(ψFⱼ)(t) dt` passes to the limit.

The paper's own statements: `Literature/DelangheBrackx1979RegularAtInfinity.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `D` read off the derivative of the coordinates: `Λ T = T e₀ + ∑ eᵢ T eᵢ`. -/
def ckDiracCLM : (EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n) →L[ℝ]
    EuclideanCliffordCoordinates n :=
  ContinuousLinearMap.apply ℝ _ (standardBasisVector 0) +
    ∑ i : Fin n, (cliffordMulCoord n (𝔈 n (ιₙ (standardBasisVector i)))).comp
      (ContinuousLinearMap.apply ℝ _ (standardBasisVector i.succ))

/-- **`D f` in coordinates**: `𝔈(Df(y)) = Λ(D(𝔈 ∘ f)(y))`. -/
theorem coords_ckPointDirac_eq_ckDiracCLM (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (y : EuclideanPoint (n + 1)) :
    𝔈 n (ckPointDirac f y) = ckDiracCLM (fderiv ℝ (fun z => 𝔈 n (f z)) y) := by
  simp only [ckPointDirac, map_add, map_sum, ckDiracCLM, add_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, coords_ckPartial]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cliffordMulCoord_apply, coords_ckPartial]

/-- **`Dᵐ` is a fixed linear map of the `m`-th derivative**: there is `Lₘ` with
`𝔈(Dᵐh(y)) = Lₘ(Dᵐ(𝔈 ∘ h)(y))` for every `h` smooth on an open `U` and `y ∈ U`. -/
theorem exists_coords_ckPointDirac_iterate_eq (m : ℕ) :
    ∃ L : ContinuousMultilinearMap ℝ (fun _ : Fin m => EuclideanPoint (n + 1))
        (EuclideanCliffordCoordinates n) →L[ℝ] EuclideanCliffordCoordinates n,
      ∀ {U : Set (EuclideanPoint (n + 1))}, IsOpen U →
        ∀ {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
          ContDiffOn ℝ ∞ (fun z => 𝔈 n (h z)) U → ∀ y ∈ U,
            𝔈 n ((ckPointDirac^[m] h) y) = L (iteratedFDeriv ℝ m (fun z => 𝔈 n (h z)) y) := by
  induction m with
  | zero =>
    refine ⟨(continuousMultilinearCurryFin0 ℝ (EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates n)).toContinuousLinearEquiv.toContinuousLinearMap,
      fun _ _ _ y _ => ?_⟩
    simp
  | succ m ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨ckDiracCLM.comp ((ContinuousLinearMap.compL ℝ (EuclideanPoint (n + 1)) _ _ L).comp
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => EuclideanPoint (n + 1))
        (EuclideanCliffordCoordinates n)).toContinuousLinearEquiv.toContinuousLinearMap),
      fun {U} hU {h} hh y hy => ?_⟩
    set g := fun z => 𝔈 n (h z)
    have hev : (fun z => 𝔈 n ((ckPointDirac^[m] h) z)) =ᶠ[𝓝 y]
        fun z => L (iteratedFDeriv ℝ m g z) :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hL hU hh z hz
    have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m g) y :=
      (hh.contDiffAt (hU.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (by exact_mod_cast WithTop.coe_lt_top _)
    have hfd : fderiv ℝ (fun z => L (iteratedFDeriv ℝ m g z)) y =
        L.comp (fderiv ℝ (iteratedFDeriv ℝ m g) y) :=
      (L.hasFDerivAt.comp y hd.hasFDerivAt).fderiv
    rw [Function.iterate_succ_apply', coords_ckPointDirac_eq_ckDiracCLM, hev.fderiv_eq, hfd]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.compL_apply]
    congr 2

/-- **`D ∂ᵢ f = ∂ᵢ D f`** at `x` for `f` smooth near `x`. -/
theorem ckPointDirac_ckPartial_eq (i : Fin (n + 1))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (hf : ContDiffAt ℝ ∞ (fun z => 𝔈 n (f z)) x) :
    ckPointDirac (ckPartial i f) x = ckPartial i (ckPointDirac f) x := by
  set g := fun z => 𝔈 n (f z)
  apply (𝔈 n).injective
  rw [coords_ckPointDirac_eq_ckDiracCLM, coords_ckPartial]
  have e1 : (fun z => 𝔈 n (ckPartial i f z)) = fun z => fderiv ℝ g z (standardBasisVector i) :=
    funext fun z => coords_ckPartial i f z
  have e2 : (fun z => 𝔈 n (ckPointDirac f z)) = fun z => ckDiracCLM (fderiv ℝ g z) :=
    funext fun z => coords_ckPointDirac_eq_ckDiracCLM f z
  rw [e1, e2]
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hfd2 : fderiv ℝ (fun z => ckDiracCLM (fderiv ℝ g z)) x =
      ckDiracCLM.comp (fderiv ℝ (fderiv ℝ g) x) := (ckDiracCLM.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  rw [fderiv_clm_apply hd (differentiableAt_const _), hfd2]
  have hs := hf.isSymmSndFDerivAt (by simp)
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  ext v
  simp [hs v (standardBasisVector i)]

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- `∂ᵢ` keeps smoothness on an open set. -/
theorem contDiffOn_coords_ckPartial {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun z => 𝔈 n (f z)) U) (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z => 𝔈 n (ckPartial i f z)) U := by
  have e : (fun z => 𝔈 n (ckPartial i f z)) =
      fun z => fderiv ℝ (fun z => 𝔈 n (f z)) z (standardBasisVector i) :=
    funext fun z => coords_ckPartial i f z
  rw [e]
  exact (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

/-- **`Dʳ ∂ᵢ f = ∂ᵢ Dʳ f`** on `U` open, for `f` smooth on `U`. -/
theorem ckPointDirac_iterate_ckPartial_eqOn {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun z => 𝔈 n (f z)) U) (i : Fin (n + 1)) :
    ∀ r : ℕ, EqOn (ckPointDirac^[r] (ckPartial i f)) (ckPartial i (ckPointDirac^[r] f)) U
  | 0 => fun _ _ => rfl
  | r + 1 => fun x hx => by
    have ih := ckPointDirac_iterate_ckPartial_eqOn hU hf i r
    have hsm : ContDiffOn ℝ ∞ (fun z => 𝔈 n ((ckPointDirac^[r] f) z)) U :=
      contDiffOn_infty.2 fun m => contDiffOn_ckPointDirac_iterate r hU
        (hf.of_le (by exact_mod_cast le_top))
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ckPointDirac_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hx) ih),
      ckPointDirac_ckPartial_eq i (hsm.contDiffAt (hU.mem_nhds hx))]

/-- **`∂ᵢ` keeps left `(k)`-monogenic functions left `(k)`-monogenic** on `U` open. -/
theorem ckPartial_smooth_monogenic {k : ℕ} {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun z => 𝔈 n (f z)) U) (hD : EqOn (ckPointDirac^[k] f) 0 U)
    (i : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun z => 𝔈 n (ckPartial i f z)) U ∧
      EqOn (ckPointDirac^[k] (ckPartial i f)) 0 U := by
  refine ⟨contDiffOn_coords_ckPartial hU hf i, fun x hx => ?_⟩
  rw [ckPointDirac_iterate_ckPartial_eqOn hU hf i k hx]
  apply (𝔈 n).injective
  have h0 : (fun y => 𝔈 n ((ckPointDirac^[k] f) y)) =ᶠ[𝓝 x]
      fun _ => (0 : EuclideanCliffordCoordinates n) :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy => by simp [hD hy]
  rw [coords_ckPartial, h0.fderiv_eq]
  simp

section Limits

variable {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
  {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}

/-- **The derivatives of the coordinates pass to locally uniform limits** of left `(k)`-monogenic
functions, `n ≥ 1`. -/
theorem tendstoLocallyUniformlyOn_fderiv_coords (hn : 1 ≤ n) {k : ℕ} (hU : IsOpen U)
    (hF : ∀ j, ContDiffOn ℝ ∞ (fun y => 𝔈 n (F j y)) U ∧ EqOn (ckPointDirac^[k] (F j)) 0 U)
    (hlim : TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) atTop U) :
    TendstoLocallyUniformlyOn (fun j => fderiv ℝ (fun y => 𝔈 n (F j y)))
      (fderiv ℝ (fun y => 𝔈 n (f y))) atTop U := by
  have hform : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      cliffordCoordinatesL2 (ckVectorForm G) =
        (ckCoordinateMap (ckToVector n)) ∘ (fun y => 𝔈 n (G y)) ∘ (𝔢) := fun G =>
    funext fun z => cliffordCoordinatesL2_ckVectorForm G z
  have hlim' : TendstoLocallyUniformlyOn (fun j => cliffordCoordinatesL2 (ckVectorForm (F j)))
      (cliffordCoordinatesL2 (ckVectorForm f)) atTop (𝔢 ⁻¹' U) := by
    simp only [hform]
    exact ((ckCoordinateMap (ckToVector n)).uniformContinuous.comp_tendstoLocallyUniformlyOn
      hlim).comp (𝔢) (fun _ hz => hz) (𝔢).continuous.continuousOn
  obtain ⟨hsm, hfd⟩ := tendstoLocallyUniformlyOn_fderiv_of_polyharmonic (N := n + 1) (m := k)
    (by omega) hU (Eventually.of_forall fun j => ckVectorForm_polyharmonic hU (hF j).1 (hF j).2)
    hlim'
  have hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U := by
    have h := (ckToVectorCoordInv n).contDiff.comp_contDiffOn (cliffordSmoothOn_iff.1 hsm)
    refine h.congr fun y _ => ?_
    simp [cliffordCoordinates_apply, ckVectorForm, ckToVectorCoordInv_apply]
  -- `D(𝔈 ∘ G)(x) = T ∘ Du(𝔢⁻¹x) ∘ 𝔢⁻¹`
  have hD : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) U → ∀ x ∈ U,
      fderiv ℝ (fun y => 𝔈 n (G y)) x = (ckToVectorCoordInv n).comp
        ((fderiv ℝ (cliffordCoordinatesL2 (ckVectorForm G)) ((𝔢).symm x)).comp
          ((𝔢).symm : EuclideanPoint (n + 1) →L[ℝ] _)) := fun G hG x hx => by
    set u := cliffordCoordinatesL2 (ckVectorForm G)
    have hsmG := (cliffordSmoothOn_ckVectorForm hG).contDiffOn_cliffordCoordinatesL2
    have hd : DifferentiableAt ℝ u ((𝔢).symm x) :=
      (hsmG.contDiffAt ((hU.preimage (𝔢).continuous).mem_nhds (by simpa using hx))).differentiableAt
        (by simp)
    conv_lhs => rw [eq_ckToVectorCoordInv_comp G]
    exact ((ckToVectorCoordInv n).hasFDerivAt.comp x
      (hd.hasFDerivAt.comp x (𝔢).symm.hasFDerivAt)).fderiv
  set Φ : (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1)) →L[ℝ]
      (EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n) :=
    ((ContinuousLinearMap.compL ℝ _ _ _ (ckToVectorCoordInv n))).comp
      ((ContinuousLinearMap.compL ℝ _ _ _).flip ((𝔢).symm : EuclideanPoint (n + 1) →L[ℝ] _))
  have hmaps : MapsTo (𝔢).symm U (𝔢 ⁻¹' U) := fun x hx => by simpa using hx
  refine TendstoLocallyUniformlyOn.congr_right (TendstoLocallyUniformlyOn.congr_eventually
    ((Φ.uniformContinuous.comp_tendstoLocallyUniformlyOn hfd).comp
      (𝔢).symm hmaps (𝔢).symm.continuous.continuousOn) ?_) fun x hx => ?_
  · refine Eventually.of_forall fun j x hx => ?_
    simp only [Function.comp_apply, Φ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    exact (hD (F j) (hF j).1 x hx).symm
  · simp only [Function.comp_apply, Φ, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    exact (hD f hf x hx).symm

end Limits

section Iterated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **`DG(y)v = ∑ᵢ vᵢ ∂ᵢG(y)`**. -/
theorem fderiv_apply_eq_sum_partial (G : EuclideanPoint (n + 1) → E) (y v : EuclideanPoint (n + 1)) :
    fderiv ℝ G y v = ∑ i, v i • fderiv ℝ G y (standardBasisVector i) := by
  have hv : v = ∑ i, v i • standardBasisVector i := by
    funext j
    simp [standardBasisVector, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-- **`D^{m+1}G(x)(v) = ∑ᵢ (v_last)ᵢ Dᵐ(∂ᵢG)(x)(v_init)`** on `U` open, `G` smooth on `U`. -/
theorem iteratedFDeriv_succ_apply_eq_sum_partial {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {G : EuclideanPoint (n + 1) → E} (hG : ContDiffOn ℝ ∞ G U) (m : ℕ) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ U) (v : Fin (m + 1) → EuclideanPoint (n + 1)) :
    iteratedFDeriv ℝ (m + 1) G x v = ∑ i, v (Fin.last m) i •
      iteratedFDeriv ℝ m (fun z => fderiv ℝ G z (standardBasisVector i)) x (Fin.init v) := by
  have hd : ContDiffAt ℝ m (fun y => fderiv ℝ G y) x :=
    ((hG.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt (hU.mem_nhds hx)).of_le
      (by exact_mod_cast le_top)
  have hp : ∀ i : Fin (n + 1), ContDiffAt ℝ m (fun z => fderiv ℝ G z (standardBasisVector i)) x :=
    fun i => hd.clm_apply contDiffAt_const
  rw [iteratedFDeriv_succ_apply_right]
  set w := v (Fin.last m)
  have h1 := (ContinuousLinearMap.apply ℝ E w).iteratedFDeriv_comp_left hd le_rfl
  have h2 : iteratedFDeriv ℝ m (fun y => fderiv ℝ G y) x (Fin.init v) w =
      iteratedFDeriv ℝ m ((ContinuousLinearMap.apply ℝ E w) ∘ fun y => fderiv ℝ G y) x
        (Fin.init v) := by
    rw [h1]
    rfl
  rw [h2, show ((ContinuousLinearMap.apply ℝ E w) ∘ fun y => fderiv ℝ G y) =
      fun y => ∑ i, w i • fderiv ℝ G y (standardBasisVector i) from
    funext fun y => fderiv_apply_eq_sum_partial G y w,
    iteratedFDeriv_fun_sum_apply fun i _ => (hp i).const_smul (w i)]
  simp only [sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_const_smul_apply' (hp i), smul_apply]

/-- **`‖D^{m+1}A(x) − D^{m+1}B(x)‖ ≤ ∑ᵢ ‖Dᵐ∂ᵢA(x) − Dᵐ∂ᵢB(x)‖`** on `U` open. -/
theorem norm_iteratedFDeriv_succ_sub_le_partial {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {A B : EuclideanPoint (n + 1) → E} (hA : ContDiffOn ℝ ∞ A U) (hB : ContDiffOn ℝ ∞ B U) (m : ℕ)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ U) :
    ‖iteratedFDeriv ℝ (m + 1) A x - iteratedFDeriv ℝ (m + 1) B x‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ A z (standardBasisVector i)) x -
        iteratedFDeriv ℝ m (fun z => fderiv ℝ B z (standardBasisVector i)) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound
    (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
  rw [sub_apply,
    iteratedFDeriv_succ_apply_eq_sum_partial hU hA m hx,
    iteratedFDeriv_succ_apply_eq_sum_partial hU hB m hx, ← Finset.sum_sub_distrib,
    Fin.prod_univ_castSucc]
  set PA := fun i : Fin (n + 1) => iteratedFDeriv ℝ m (fun z => fderiv ℝ A z (standardBasisVector i)) x
  set PB := fun i : Fin (n + 1) => iteratedFDeriv ℝ m (fun z => fderiv ℝ B z (standardBasisVector i)) x
  calc ‖∑ i, (v (Fin.last m) i • PA i (Fin.init v) - v (Fin.last m) i • PB i (Fin.init v))‖
      ≤ ∑ i, ‖v (Fin.last m) i • (PA i - PB i) (Fin.init v)‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
        rw [sub_apply, smul_sub]
    _ ≤ ∑ i, ‖PA i - PB i‖ * ((∏ j : Fin m, ‖v (Fin.castSucc j)‖) * ‖v (Fin.last m)‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        have hle := ContinuousMultilinearMap.le_opNorm (PA i - PB i) (Fin.init v)
        have hv : ‖v (Fin.last m) i‖ ≤ ‖v (Fin.last m)‖ := norm_le_pi_norm (v (Fin.last m)) i
        calc ‖v (Fin.last m) i‖ * ‖(PA i - PB i) (Fin.init v)‖
            ≤ ‖v (Fin.last m)‖ * (‖PA i - PB i‖ * ∏ j, ‖Fin.init v j‖) :=
              mul_le_mul hv hle (norm_nonneg _) (norm_nonneg _)
          _ = _ := by simp only [Fin.init]; ring
    _ = _ := by rw [Finset.sum_mul]

end Iterated

/-- **All derivatives pass to locally uniform limits** of left `(k)`-monogenic functions, CK,
`n ≥ 1`: the coordinates' derivatives of every order converge locally uniformly. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_coords (hn : 1 ≤ n) {k : ℕ}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (m : ℕ) :
    ∀ {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
      {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      (∀ j, ContDiffOn ℝ ∞ (fun y => 𝔈 n (F j y)) U ∧ EqOn (ckPointDirac^[k] (F j)) 0 U) →
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U → EqOn (ckPointDirac^[k] f) 0 U →
      TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) atTop U →
      TendstoLocallyUniformlyOn (fun j => iteratedFDeriv ℝ m (fun y => 𝔈 n (F j y)))
        (iteratedFDeriv ℝ m (fun y => 𝔈 n (f y))) atTop U := by
  induction m with
  | zero =>
    intro F f _ _ _ hlim
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ (EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates n)).symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn
      hlim
  | succ m ih =>
    intro F f hF hf hfD hlim
    have hfd := tendstoLocallyUniformlyOn_fderiv_coords hn hU hF hlim
    have hpart : ∀ i : Fin (n + 1), TendstoLocallyUniformlyOn
        (fun j => iteratedFDeriv ℝ m (fun z => fderiv ℝ (fun y => 𝔈 n (F j y)) z
          (standardBasisVector i)))
        (iteratedFDeriv ℝ m (fun z => fderiv ℝ (fun y => 𝔈 n (f y)) z (standardBasisVector i)))
        atTop U := fun i => by
      have e : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
          (fun z => fderiv ℝ (fun y => 𝔈 n (G y)) z (standardBasisVector i)) =
            fun z => 𝔈 n (ckPartial i G z) := fun G => funext fun z => (coords_ckPartial i G z).symm
      simp only [e]
      refine ih (fun j => ckPartial_smooth_monogenic hU (hF j).1 (hF j).2 i)
        (ckPartial_smooth_monogenic hU hf hfD i).1 (ckPartial_smooth_monogenic hU hf hfD i).2 ?_
      have h := ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n)
        (standardBasisVector i)).uniformContinuous.comp_tendstoLocallyUniformlyOn hfd)
      simpa [Function.comp_def, coords_ckPartial] using h
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    have hεN : 0 < ε / (n + 2) := by positivity
    choose t ht hev using fun i => Metric.tendstoLocallyUniformlyOn_iff.1 (hpart i) _ hεN x hx
    refine ⟨(⋂ i, t i) ∩ U, Filter.inter_mem (Filter.iInter_mem.2 ht) self_mem_nhdsWithin, ?_⟩
    filter_upwards [Filter.eventually_all.2 hev] with j hj y hy
    rw [dist_eq_norm]
    calc ‖iteratedFDeriv ℝ (m + 1) (fun y => 𝔈 n (f y)) y -
          iteratedFDeriv ℝ (m + 1) (fun y => 𝔈 n (F j y)) y‖
        ≤ ∑ i, ‖iteratedFDeriv ℝ m (fun z => fderiv ℝ (fun y => 𝔈 n (f y)) z
            (standardBasisVector i)) y - iteratedFDeriv ℝ m (fun z => fderiv ℝ
              (fun y => 𝔈 n (F j y)) z (standardBasisVector i)) y‖ :=
          norm_iteratedFDeriv_succ_sub_le_partial hU hf (hF j).1 m hy.2
      _ < ∑ _i : Fin (n + 1), ε / (n + 2) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by
            rw [← dist_eq_norm]
            exact hj i y (mem_iInter.1 hy.1 i)
      _ ≤ ε := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          push_cast
          nlinarith

/-- `Dᵐ(ψ f)` vanishes off `supp ψ ∩ supp(1 − ψ)` for `f` left `(k + 1)`-monogenic in `Ω ⊇ supp ψ`,
`m = k + 1`. -/
theorem ckPointDirac_iterate_smul_eq_zero {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hfD : EqOn (ckPointDirac^[k + 1] f) 0 Ω) {ψ : EuclideanPoint (n + 1) → ℝ}
    (hψΩ : tsupport ψ ⊆ Ω) {t : EuclideanPoint (n + 1)}
    (ht : t ∉ tsupport ψ ∩ tsupport (fun y => 1 - ψ y)) :
    (ckPointDirac^[k + 1] (fun y => ψ y • f y)) t = 0 := by
  by_cases h1 : t ∈ tsupport ψ
  · have h2 : t ∉ tsupport (fun y => 1 - ψ y) := fun h => ht ⟨h1, h⟩
    have hev : (fun y => ψ y • f y) =ᶠ[𝓝 t] f := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h2] with y hy
      have : ψ y = 1 := by simp only [Pi.zero_apply] at hy; linarith
      simp [this]
    rw [(ckPointDirac_iterate_eventuallyEq (k + 1) hev).eq_of_nhds]
    exact hfD (hψΩ h1)
  · have hev : (fun y => ψ y • f y) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h1] with y hy
      simp [hy]
    rw [(ckPointDirac_iterate_eventuallyEq (k + 1) hev).eq_of_nhds]
    exact ckPointDirac_iterate_eventuallyEq_zero (k + 1) (Filter.EventuallyEq.rfl) |>.eq_of_nhds

/-- **[DB79, Theorem 3.1]**: a locally uniform limit `f` in `Ω` of left `(k + 1)`-monogenic functions
`Fⱼ` regular at infinity is regular at infinity, `n ≥ 1`: `Dᵏ⁺¹(ψ Fⱼ) → Dᵏ⁺¹(ψ f)` uniformly on the
compact `supp ψ ∩ supp(1 − ψ)`, all derivatives of `Fⱼ` converging there, and `g_{k+1}` is locally
integrable. -/
theorem isCKRegularAtInfinity_of_tendstoLocallyUniformlyOn (hn : 1 ≤ n) {k : ℕ}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ j, ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (F j y)) Ω ∧
      EqOn (ckPointDirac^[k + 1] (F j)) 0 Ω ∧ IsCKRegularAtInfinity k (F j) Ω)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) Ω ∧ EqOn (ckPointDirac^[k + 1] f) 0 Ω)
    (hlim : TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) atTop Ω) :
    IsCKRegularAtInfinity k f Ω := by
  intro ψ hψ hψΩ hψc x
  set m := k + 1
  set M := cliffordMulCoord n
  have hFs : ∀ j, ContDiffOn ℝ ∞ (fun y => 𝔈 n (F j y)) Ω := fun j =>
    contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hΩ (hF j).1 (hF j).2.1
  have hfs : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) Ω :=
    contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hΩ hf.1 hf.2
  obtain ⟨L, hL⟩ := exists_coords_ckPointDirac_iterate_eq (n := n) m
  set K := tsupport ψ ∩ tsupport (fun y => 1 - ψ y)
  have hK : IsCompact K := hψc.isCompact.inter_left (isClosed_tsupport ψ)
  have hKΩ : K ⊆ Ω := fun t ht => hψΩ ht.1
  have hsmul : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) Ω →
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (ψ y • G y)) Ω := fun G hG => by
    simp only [map_smul]
    exact hψ.contDiffOn.smul hG
  -- the integrands
  set I : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanPoint (n + 1) →
      EuclideanCliffordCoordinates n := fun G t =>
    𝔈 n (ckPolyFundamentalSolution n k (x - t) * ckPointDirac^[m] (fun y => ψ y • G y) t)
  -- the kernel is integrable on `K`
  have hgK : IntegrableOn (fun t => ‖𝔈 n (ckPolyFundamentalSolution n k (x - t))‖) K := by
    have h := integrableOn_norm_ckPolyFundamentalSolution_sub_rpow (n := n) k zero_le_one
      (by nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) hK x
    simpa using h
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  -- `Dᵐ(ψ G)` continuous on `Ω`, zero off `K`
  have hcont : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) Ω →
      ContinuousOn (fun t => 𝔈 n ((ckPointDirac^[m] (fun y => ψ y • G y)) t)) Ω := fun G hG =>
    (contDiffOn_ckPointDirac_iterate (m := 0) m hΩ
      ((hsmul G hG).of_le (by exact_mod_cast le_top))).continuousOn
  have hint : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun y => 𝔈 n (G y)) Ω → EqOn (ckPointDirac^[m] G) 0 Ω → Integrable (I G) := by
    intro G hG hGD
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hcont G hG).mono hKΩ)
    refine ((integrable_indicator_iff hKm).2 (hgK.const_mul (‖M‖ * |C|))).mono' ?_ ?_
    · simp only [I]
      simp_rw [← cliffordMulCoord_apply]
      refine M.continuous₂.comp_aestronglyMeasurable₂
        ((measurable_ckPolyFundamentalSolution k).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        ?_
      have he : (fun t => 𝔈 n ((ckPointDirac^[m] (fun y => ψ y • G y)) t)) =
          K.indicator (fun t => 𝔈 n ((ckPointDirac^[m] (fun y => ψ y • G y)) t)) := by
        funext t
        by_cases ht : t ∈ K
        · rw [indicator_of_mem ht]
        · rw [indicator_of_notMem ht, ckPointDirac_iterate_smul_eq_zero hGD hψΩ ht, map_zero]
      rw [he, aestronglyMeasurable_indicator_iff hKm]
      exact ((hcont G hG).mono hKΩ).aestronglyMeasurable hKm
    · refine Eventually.of_forall fun t => ?_
      by_cases ht : t ∈ K
      · simp only [I, indicator_of_mem ht]
        rw [← cliffordMulCoord_apply]
        calc ‖M (𝔈 n (ckPolyFundamentalSolution n k (x - t)))
              (𝔈 n ((ckPointDirac^[m] (fun y => ψ y • G y)) t))‖
            ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - t))‖ *
              ‖𝔈 n ((ckPointDirac^[m] (fun y => ψ y • G y)) t)‖ := M.le_opNorm₂ _ _
          _ ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - t))‖ * |C| := by
              gcongr
              exact (hC t ht).trans (le_abs_self C)
          _ = _ := by ring
      · simp only [I, indicator_of_notMem ht]
        rw [ckPointDirac_iterate_smul_eq_zero hGD hψΩ ht, mul_zero, map_zero, norm_zero]
  -- uniform convergence of `Dᵐ(ψ Fⱼ)` on `K`
  set g := fun y => 𝔈 n (f y)
  set gj := fun j y => 𝔈 n (F j y)
  have hTU : ∀ l : ℕ, TendstoUniformlyOn (fun j => iteratedFDeriv ℝ l (gj j)) (iteratedFDeriv ℝ l g)
      atTop K := fun l =>
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).1
      (tendstoLocallyUniformlyOn_iteratedFDeriv_coords hn hΩ l (fun j => ⟨hFs j, (hF j).2.1⟩)
        hfs hf.2 hlim) K hKΩ hK
  obtain ⟨Bψ, hBψ⟩ : ∃ B : ℝ, ∀ t ∈ K, ∑ i ∈ Finset.range (m + 1),
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ t‖ ≤ B := by
    have hc : ContinuousOn (fun t => ∑ i ∈ Finset.range (m + 1),
        (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ t‖) K :=
      (continuous_finsetSum _ fun i _ => continuous_const.mul
        (hψ.continuous_iteratedFDeriv (by exact_mod_cast le_top)).norm).continuousOn
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨B, fun t ht => (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hB t ht))⟩
  have hunif : ∀ ε > 0, ∀ᶠ j in atTop, ∀ t ∈ K,
      ‖𝔈 n ((ckPointDirac^[m] (fun y => ψ y • F j y)) t) -
        𝔈 n ((ckPointDirac^[m] (fun y => ψ y • f y)) t)‖ ≤ ε := by
    intro ε hε
    set η := ε / ((‖L‖ + 1) * (|Bψ| + 1))
    have hη : 0 < η := by positivity
    have hall : ∀ᶠ j in atTop, ∀ l ∈ Finset.range (m + 1), ∀ t ∈ K,
        dist (iteratedFDeriv ℝ l g t) (iteratedFDeriv ℝ l (gj j) t) < η :=
      (Filter.eventually_all_finset _).2 fun l _ => Metric.tendstoUniformlyOn_iff.1 (hTU l) η hη
    filter_upwards [hall] with j hj t ht
    have htΩ : t ∈ Ω := hKΩ ht
    have hΩn : Ω ∈ 𝓝 t := hΩ.mem_nhds htΩ
    have hsj := hsmul (F j) (hFs j)
    have hsf := hsmul f hfs
    rw [hL hΩ hsj t htΩ, hL hΩ hsf t htΩ, ← map_sub,
      ← iteratedFDeriv_sub_apply ((hsj.contDiffAt hΩn).of_le (by exact_mod_cast le_top))
        ((hsf.contDiffAt hΩn).of_le (by exact_mod_cast le_top))]
    have hfun : ((fun y => 𝔈 n (ψ y • F j y)) - fun y => 𝔈 n (ψ y • f y)) =
        fun y => ψ y • (gj j y - g y) := by
      funext y
      simp only [Pi.sub_apply, map_smul, smul_sub, gj, g]
    rw [hfun]
    have hdiff : ContDiffOn ℝ ∞ (fun y => gj j y - g y) Ω := (hFs j).sub hfs
    have hleib := norm_iteratedFDerivWithin_smul_le (n := m) hψ.contDiffOn hdiff
      hΩ.uniqueDiffOn htΩ (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen m hΩ htΩ] at hleib
    have hterm : ∀ i ∈ Finset.range (m + 1),
        ‖iteratedFDerivWithin ℝ (m - i) (fun y => gj j y - g y) Ω t‖ ≤ η := fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen (m - i) hΩ htΩ]
      show ‖iteratedFDeriv ℝ (m - i) (gj j - g) t‖ ≤ η
      have hle : ((m - i : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
      rw [iteratedFDeriv_sub_apply (((hFs j).contDiffAt hΩn).of_le hle)
          ((hfs.contDiffAt hΩn).of_le hle), ← dist_eq_norm, dist_comm]
      exact (hj (m - i) (Finset.mem_range.2 (by omega)) t ht).le
    have hsum : ‖iteratedFDeriv ℝ m (fun y => ψ y • (gj j y - g y)) t‖ ≤ |Bψ| * η := by
      refine hleib.trans ?_
      calc ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i ψ Ω t‖ *
            ‖iteratedFDerivWithin ℝ (m - i) (fun y => gj j y - g y) Ω t‖
          ≤ ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ t‖ * η := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [iteratedFDerivWithin_of_isOpen i hΩ htΩ]
            exact mul_le_mul_of_nonneg_left (hterm i hi) (by positivity)
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i ψ t‖) * η := by
            rw [Finset.sum_mul]
        _ ≤ |Bψ| * η := mul_le_mul_of_nonneg_right ((hBψ t ht).trans (le_abs_self _)) hη.le
    calc ‖L (iteratedFDeriv ℝ m (fun y => ψ y • (gj j y - g y)) t)‖
        ≤ ‖L‖ * ‖iteratedFDeriv ℝ m (fun y => ψ y • (gj j y - g y)) t‖ := L.le_opNorm _
      _ ≤ ‖L‖ * (|Bψ| * η) := mul_le_mul_of_nonneg_left hsum L.opNorm_nonneg
      _ ≤ ε := by
          have hL0 := L.opNorm_nonneg
          have hB0 := abs_nonneg Bψ
          have hD : 0 < (‖L‖ + 1) * (|Bψ| + 1) := by positivity
          have e : ‖L‖ * (|Bψ| * η) = (‖L‖ * |Bψ|) * ε / ((‖L‖ + 1) * (|Bψ| + 1)) := by
            simp only [η]; ring
          rw [e, div_le_iff₀ hD]
          nlinarith [mul_nonneg hL0 hB0]
  -- the right-hand sides converge
  have hRHS : Tendsto (fun j => ∫ t, I (F j) t) atTop (𝓝 (∫ t, I f t)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set c := ‖M‖ * ∫ t in K, ‖𝔈 n (ckPolyFundamentalSolution n k (x - t))‖
    have hc : 0 ≤ c := mul_nonneg M.opNorm_nonneg (integral_nonneg fun _ => norm_nonneg _)
    obtain ⟨J, hJ⟩ := eventually_atTop.1 (hunif (ε / (c + 1)) (by positivity))
    refine ⟨J, fun j hj => ?_⟩
    rw [dist_eq_norm, ← integral_sub (hint (F j) (hFs j) (hF j).2.1) (hint f hfs hf.2)]
    have hpt : ∀ t, ‖I (F j) t - I f t‖ ≤ K.indicator (fun t => ‖M‖ *
        ‖𝔈 n (ckPolyFundamentalSolution n k (x - t))‖ * (ε / (c + 1))) t := fun t => by
      by_cases ht : t ∈ K
      · rw [indicator_of_mem ht]
        simp only [I]
        rw [← cliffordMulCoord_apply, ← cliffordMulCoord_apply, ← map_sub]
        calc ‖M (𝔈 n (ckPolyFundamentalSolution n k (x - t)))
              (𝔈 n ((ckPointDirac^[m] (fun y => ψ y • F j y)) t) -
                𝔈 n ((ckPointDirac^[m] (fun y => ψ y • f y)) t))‖
            ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - t))‖ *
              ‖𝔈 n ((ckPointDirac^[m] (fun y => ψ y • F j y)) t) -
                𝔈 n ((ckPointDirac^[m] (fun y => ψ y • f y)) t)‖ := M.le_opNorm₂ _ _
          _ ≤ _ := by gcongr; exact hJ j hj t ht
      · rw [indicator_of_notMem ht]
        simp only [I]
        rw [ckPointDirac_iterate_smul_eq_zero (hF j).2.1 hψΩ ht,
          ckPointDirac_iterate_smul_eq_zero hf.2 hψΩ ht, mul_zero, map_zero, sub_zero, norm_zero]
    calc ‖∫ t, (I (F j) t - I f t)‖
        ≤ ∫ t, K.indicator (fun t => ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (x - t))‖ *
            (ε / (c + 1))) t :=
          norm_integral_le_of_norm_le ((integrable_indicator_iff hKm).2
            ((hgK.const_mul ‖M‖).mul_const _)) (Eventually.of_forall hpt)
      _ = c * (ε / (c + 1)) := by
          rw [integral_indicator hKm, integral_mul_const, integral_const_mul]
      _ < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  -- the left-hand sides converge
  have hLHS : Tendsto (fun j => 𝔈 n (ψ x • F j x)) atTop (𝓝 (𝔈 n (ψ x • f x))) := by
    by_cases hx : x ∈ Ω
    · simp only [map_smul]
      exact (hlim.tendsto_at hx).const_smul (ψ x)
    · have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hψΩ h)
      simp [hψx]
  exact tendsto_nhds_unique hLHS (hRHS.congr fun j => ((hF j).2.2 ψ hψ hψΩ hψc x).symm)

end CliffordAnalysis
