/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicRepresentation
public import CliffordAnalysis.Harmonic.PolyharmonicConvergence

/-!
# Weierstrass's theorem for `Dᵏ`, CK

[DB78, Theorem 3.1] for the CK operator `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{n+1}`, `n ≥ 1`: if left
`(k)`-monogenic `Fⱼ` on an open `U` converge locally uniformly to `f`, then every `Dⁱf` is smooth
and `DⁱFⱼ → Dⁱf` locally uniformly (`tendstoLocallyUniformlyOn_ckPointDirac_iterate`); in
particular `f` is left `(k)`-monogenic, and the space `M_k(U; A)` is complete for compact
convergence (`exists_limit_of_uniformCauchySeqOn_ck`).

As for `ℍ` (`FunctionTheory/Polymonogenic/PolymonogenicQuaternionConvergence.lean`): `Φ f = ckToVector ∘ f` is
polyharmonic (`smoothLaplacian_iterate_ckToVector_eqOn_zero`), so its derivative converges with it
(`tendstoLocallyUniformlyOn_fderiv_of_polyharmonic`), and `Df` is a fixed linear image of that
derivative (`ckDiracOfFDeriv`).

The paper's own statements: `Literature/DelangheBrackx1978HilbertModules.lean`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- The `Cl_{0,n+1}`-valued form `Φ f` of `f : ℝ^{n+1} → Cl_{0,n}`. -/
def ckVectorForm (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  fun y => ckToVector n (f y)

theorem cliffordCoordinatesL2_ckVectorForm (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordCoordinatesL2 (ckVectorForm f) z = ckCoordinateMap (ckToVector n) (𝔈 n (f (𝔢 z))) := by
  simp [cliffordCoordinatesL2, cliffordCoordinates_apply, ckVectorForm]

theorem eq_ckToVectorCoordInv_comp (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    (fun y => 𝔈 n (f y)) = fun y =>
      ckToVectorCoordInv n (cliffordCoordinatesL2 (ckVectorForm f) ((𝔢).symm y)) := by
  funext y
  simp [cliffordCoordinatesL2, cliffordCoordinates_apply, ckVectorForm, ckToVectorCoordInv_apply]

theorem cliffordSmoothOn_ckVectorForm {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U) :
    CliffordSmoothOn (ckVectorForm f) U := by
  rw [cliffordSmoothOn_iff]
  refine ((ckCoordinateMap (ckToVector n)).contDiff.comp_contDiffOn hf).congr fun y _ => ?_
  simp [cliffordCoordinates_apply, ckVectorForm]

theorem ckVectorForm_polyharmonic {k : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac^[k] f) 0 U) :
    CliffordSmoothOn (ckVectorForm f) U ∧
      ∀ y ∈ U, (smoothLaplacian^[k] (ckVectorForm f)) y = 0 :=
  ⟨cliffordSmoothOn_ckVectorForm hf, fun _ hy => smoothLaplacian_iterate_ckToVector_eqOn_zero hU hf hD hy⟩

/-- `D` read off the derivative of the coordinates of `Φ f`. -/
def ckDiracOfFDeriv :
    (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1)) →L[ℝ]
      EuclideanCliffordCoordinates n :=
  let e : Fin (n + 1) → (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1))
      →L[ℝ] EuclideanCliffordCoordinates n :=
    fun i => (ckToVectorCoordInv n).comp
      (ContinuousLinearMap.apply ℝ _ ((𝔢).symm (standardBasisVector i)))
  e 0 + ∑ i : Fin n, (cliffordGeneratorCoordinateMap n i).comp (e i.succ)

theorem coords_ckPointDirac_eq_ckDiracOfFDeriv
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ U) :
    𝔈 n (ckPointDirac f x) = ckDiracOfFDeriv
      (fderiv ℝ (cliffordCoordinatesL2 (ckVectorForm f)) ((𝔢).symm x)) := by
  set u := cliffordCoordinatesL2 (ckVectorForm f)
  have hsm := (cliffordSmoothOn_ckVectorForm hf).contDiffOn_cliffordCoordinatesL2
  have hd : DifferentiableAt ℝ u ((𝔢).symm x) :=
    (hsm.contDiffAt ((hU.preimage (𝔢).continuous).mem_nhds (by simpa using hx))).differentiableAt
      (by simp)
  have hfd : fderiv ℝ (fun y => 𝔈 n (f y)) x = (ckToVectorCoordInv n).comp
      ((fderiv ℝ u ((𝔢).symm x)).comp ((𝔢).symm : EuclideanPoint (n + 1) →L[ℝ] _)) := by
    conv_lhs => rw [eq_ckToVectorCoordInv_comp f]
    exact ((ckToVectorCoordInv n).hasFDerivAt.comp x
      (hd.hasFDerivAt.comp x (𝔢).symm.hasFDerivAt)).fderiv
  have hp : ∀ j, 𝔈 n (ckPartial j f x) =
      ckToVectorCoordInv n (fderiv ℝ u ((𝔢).symm x) ((𝔢).symm (standardBasisVector j))) :=
    fun j => by simp only [ckPartial, LinearEquiv.apply_symm_apply, hfd]; rfl
  simp only [ckPointDirac, map_add, map_sum, ckDiracOfFDeriv, add_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, hp]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hp, cliffordGeneratorCoordinateMap, cliffordCoordinateMap_apply]
  rfl

/-- If `h = 0` on an open `U`, so is every `Dʳh`. -/
theorem ckPointDirac_iterate_eqOn_zero_of_eqOn_zero {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (h0 : EqOn h 0 U)
    (r : ℕ) : EqOn (ckPointDirac^[r] h) 0 U := fun _ hy =>
  (ckPointDirac_iterate_eventuallyEq_zero r
    (Filter.eventuallyEq_of_mem (hU.mem_nhds hy) h0)).eq_of_nhds

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot]
  {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
  {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}

/-- **`D` passes to locally uniform limits of left `(k)`-monogenic functions**, CK, `n ≥ 1`. -/
theorem tendstoLocallyUniformlyOn_ckPointDirac (hn : 1 ≤ n) {k : ℕ} (hU : IsOpen U)
    (hF : ∀ᶠ j in l, ContDiffOn ℝ ∞ (fun y => 𝔈 n (F j y)) U ∧ EqOn (ckPointDirac^[k] (F j)) 0 U)
    (hlim : TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) l U) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U ∧
      TendstoLocallyUniformlyOn (fun j y => 𝔈 n (ckPointDirac (F j) y))
        (fun y => 𝔈 n (ckPointDirac f y)) l U := by
  have hform : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      cliffordCoordinatesL2 (ckVectorForm G) =
        (ckCoordinateMap (ckToVector n)) ∘ (fun y => 𝔈 n (G y)) ∘ (𝔢) := fun G =>
    funext fun z => cliffordCoordinatesL2_ckVectorForm G z
  have hlim' : TendstoLocallyUniformlyOn (fun j => cliffordCoordinatesL2 (ckVectorForm (F j)))
      (cliffordCoordinatesL2 (ckVectorForm f)) l (𝔢 ⁻¹' U) := by
    simp only [hform]
    exact ((ckCoordinateMap (ckToVector n)).uniformContinuous.comp_tendstoLocallyUniformlyOn
      hlim).comp (𝔢) (fun _ hz => hz) (𝔢).continuous.continuousOn
  obtain ⟨hsm, hfd⟩ := tendstoLocallyUniformlyOn_fderiv_of_polyharmonic (N := n + 1) (m := k)
    (by omega) hU (hF.mono fun _ hj => ckVectorForm_polyharmonic hU hj.1 hj.2) hlim'
  have hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U := by
    have h := (ckToVectorCoordInv n).contDiff.comp_contDiffOn (cliffordSmoothOn_iff.1 hsm)
    refine h.congr fun y _ => ?_
    simp [cliffordCoordinates_apply, ckVectorForm, ckToVectorCoordInv_apply]
  refine ⟨hf, ?_⟩
  have hmaps : MapsTo (𝔢).symm U (𝔢 ⁻¹' U) := fun x hx => by simpa using hx
  refine TendstoLocallyUniformlyOn.congr_right (TendstoLocallyUniformlyOn.congr_eventually
    ((ckDiracOfFDeriv.uniformContinuous.comp_tendstoLocallyUniformlyOn hfd).comp
      (𝔢).symm hmaps (𝔢).symm.continuous.continuousOn) ?_)
    fun x hx => (coords_ckPointDirac_eq_ckDiracOfFDeriv hU hf hx).symm
  filter_upwards [hF] with j hj x hx
  exact (coords_ckPointDirac_eq_ckDiracOfFDeriv hU hj.1 hx).symm

/-- **Weierstrass's theorem for `Dᵏ`, with derivatives**, CK, `n ≥ 1` [DB78, Theorem 3.1]: for
left `(k)`-monogenic `Fⱼ` on `U` open converging locally uniformly to `f`, every `Dⁱf` is smooth and
`DⁱFⱼ → Dⁱf` locally uniformly. -/
theorem tendstoLocallyUniformlyOn_ckPointDirac_iterate (hn : 1 ≤ n) {k : ℕ} (hU : IsOpen U)
    (hF : ∀ᶠ j in l, ContDiffOn ℝ k (fun y => 𝔈 n (F j y)) U ∧ EqOn (ckPointDirac^[k] (F j)) 0 U)
    (hlim : TendstoLocallyUniformlyOn (fun j y => 𝔈 n (F j y)) (fun y => 𝔈 n (f y)) l U) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n ((ckPointDirac^[i] f) y)) U ∧
      TendstoLocallyUniformlyOn (fun j y => 𝔈 n ((ckPointDirac^[i] (F j)) y))
        (fun y => 𝔈 n ((ckPointDirac^[i] f) y)) l U := by
  have hpoly : ∀ i, ∀ᶠ j in l, ContDiffOn ℝ ∞ (fun y => 𝔈 n ((ckPointDirac^[i] (F j)) y)) U ∧
      EqOn (ckPointDirac^[k] (ckPointDirac^[i] (F j))) 0 U := fun i => by
    filter_upwards [hF] with j hj
    have hs := contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hU hj.1 hj.2
    refine ⟨contDiffOn_infty.2 fun m => contDiffOn_ckPointDirac_iterate i hU
      (hs.of_le (by exact_mod_cast le_top)), ?_⟩
    rw [← Function.iterate_add_apply, Nat.add_comm k i, Function.iterate_add_apply]
    exact ckPointDirac_iterate_eqOn_zero_of_eqOn_zero hU hj.2 i
  induction i with
  | zero => exact ⟨(tendstoLocallyUniformlyOn_ckPointDirac hn hU (hpoly 0) hlim).1, hlim⟩
  | succ i ih =>
    obtain ⟨-, h2⟩ := tendstoLocallyUniformlyOn_ckPointDirac hn hU (hpoly i) ih.2
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact contDiffOn_infty.2 fun m => contDiffOn_ckPointDirac_iterate (m := m) 1 hU
        (ih.1.of_le (by exact_mod_cast le_top))
    · simp only [Function.iterate_succ_apply']; exact h2

end Limits

/-- **[DB78, Theorem 3.1]**: `M_k(Ω; A)` is complete for compact convergence: a sequence of left
`(k)`-monogenic functions, uniformly Cauchy on the compact subsets of `Ω`, converges uniformly on them
to a left `(k)`-monogenic `f`, with `Dʲfᵢ → Dʲf`, `n ≥ 1`. -/
theorem exists_limit_of_uniformCauchySeqOn_ck (hn : 1 ≤ n) {k : ℕ}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i, ContDiffOn ℝ k (fun y => 𝔈 n (F i y)) Ω ∧ EqOn (ckPointDirac^[k] (F i)) 0 Ω)
    (hC : ∀ K ⊆ Ω, IsCompact K → UniformCauchySeqOn (fun i y => 𝔈 n (F i y)) atTop K) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (ContDiffOn ℝ k (fun y => 𝔈 n (f y)) Ω ∧ EqOn (ckPointDirac^[k] f) 0 Ω) ∧
      ∀ j, TendstoLocallyUniformlyOn (fun i y => 𝔈 n ((ckPointDirac^[j] (F i)) y))
        (fun y => 𝔈 n ((ckPointDirac^[j] f) y)) atTop Ω := by
  have hpt : ∀ x ∈ Ω, CauchySeq fun i => 𝔈 n (F i x) := fun x hx =>
    (hC {x} (singleton_subset_iff.2 hx) isCompact_singleton).cauchySeq (mem_singleton x)
  choose! c hc using fun x hx => cauchySeq_tendsto_of_complete (hpt x hx)
  set f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun x => (𝔈 n).symm (c x)
  have hlim : TendstoLocallyUniformlyOn (fun i y => 𝔈 n (F i y)) (fun y => 𝔈 n (f y)) atTop Ω := by
    simp only [f, LinearEquiv.apply_symm_apply]
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).2 fun K hK hKc =>
      (hC K hK hKc).tendstoUniformlyOn_of_tendsto fun x hx => hc x (hK hx)
  have h := tendstoLocallyUniformlyOn_ckPointDirac_iterate hn hΩ (Eventually.of_forall hF) hlim
  refine ⟨f, ⟨(h 0).1.of_le (by exact_mod_cast le_top), fun y hy => ?_⟩, fun j => (h j).2⟩
  -- `Dᵏf(y) = lim DᵏFᵢ(y) = 0`
  have hy' := ((h k).2.tendsto_at hy)
  have h0 : (fun i => 𝔈 n ((ckPointDirac^[k] (F i)) y)) = fun _ => 0 := funext fun i => by
    rw [(hF i).2 hy, Pi.zero_apply, map_zero]
  rw [h0] at hy'
  exact (𝔈 n).injective (by rw [Pi.zero_apply, map_zero]; exact tendsto_nhds_unique hy' tendsto_const_nhds)

end CliffordAnalysis
