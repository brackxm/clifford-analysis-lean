/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregular

/-!
# The representation of `C²` functions in the biregular setting

[BP86, Proposition 2.1] for the CK operators `D_x`, `D_y` on `ℝ^{n+1} × ℝ^{n+1}`: the
Cauchy–Pompeiu formula for `·D` (`ckCoords_eq_ckBallFlux_sub_right`), by reversion, and then, for
`f` of class `C²` near a product of closed balls, the representation of `f` by the boundary and
volume terms in `y` and in `x` (`ckCoords_eq_biregular_representation`), iterated: the formula in
`y` at `x`, then in `x` at every `v`. That `x ↦ (f(x, ·) D_y)(v)` is `C¹` is read off the
derivative of `f` (`coords_ckPointRightDirac`, `contDiffOn_ckPointRightDirac_slice`). For `f`
biregular all but the boundary term vanish: [BP84, Theorem 2.6]
(`ckCoords_eq_ckBallFlux_ckBallFlux`).

The paper's own statements: `Literature/BrackxPincket1986BiregularSeries.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-- **The Cauchy–Pompeiu formula for `·D`** on a ball: for `g` of class `C¹` near the closed ball
and `y` inside, `g(y) = ∫_{|v−c|=R} g dσ_v E(v − y) − ∫_{|v−c|<R} (g D)(v) E(v − y) dv`, by
reversion of the left-handed formula. -/
theorem ckCoords_eq_ckBallFlux_sub_right {c y : EuclideanPoint (n + 1)} {R : ℝ}
    (hy : y ∈ euclideanBall c R) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hg : ContDiffOn ℝ 1 (fun v => 𝔈 n (g v)) U) :
    𝔈 n (g y) = ckBallFlux c R g (fun v => ckFundamentalSolution n (v - y)) -
      ∫ v in euclideanBall c R, 𝔈 n (ckPointRightDirac g v * ckFundamentalSolution n (v - y)) := by
  have h := ckCoords_eq_ckBallFlux_sub hy hU hsub (contDiffOn_reverse hg)
  have h2 := congrArg (reverseCoordEquiv n) h
  rw [← coords_reverse, CliffordAlgebra.reverse_reverse, map_sub, ckBallFlux,
    ← (reverseCoordEquiv n).integral_comp_comm,
    ← (reverseCoordEquiv n).integral_comp_comm] at h2
  rw [h2, ckBallFlux]
  congr 1
  · refine integral_congr_ae (.of_forall fun u => ?_)
    dsimp only
    rw [map_smul, ← coords_reverse, CliffordAlgebra.reverse.map_mul,
      CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_reverse,
      reverse_ckParavectorPoint, ← ckPolyFundamentalSolution_zero,
      reverse_ckPolyFundamentalSolution, mul_assoc]
  · refine integral_congr_ae (.of_forall fun v => ?_)
    dsimp only
    rw [← coords_reverse, CliffordAlgebra.reverse.map_mul, ckPointDirac_reverse_eq,
      CliffordAlgebra.reverse_reverse, ← ckPolyFundamentalSolution_zero,
      reverse_ckPolyFundamentalSolution]

/-! ## `·D` read off the derivative -/

/-- `g D` read off the derivative of the coordinates of `g`. -/
def ckRightDiracCoord :
    (EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n) →L[ℝ]
      EuclideanCliffordCoordinates n :=
  ContinuousLinearMap.apply ℝ _ (standardBasisVector 0) +
    ∑ i : Fin n, ((cliffordMulCoord n).flip (𝔈 n (ιₙ (standardBasisVector i)))).comp
      (ContinuousLinearMap.apply ℝ _ (standardBasisVector i.succ))

theorem coords_ckPointRightDirac (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (v : EuclideanPoint (n + 1)) :
    𝔈 n (ckPointRightDirac g v) = ckRightDiracCoord (fderiv ℝ (fun y => 𝔈 n (g y)) v) := by
  simp only [ckPointRightDirac, map_add, map_sum, ckRightDiracCoord,
    add_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, ← coords_ckPartial, cliffordMulCoord_apply]

/-- The partial derivative in `y` of a function differentiable at `(x, y)`. -/
theorem fderiv_slice_right {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E × E → G} {p : E × E}
    (hF : DifferentiableAt ℝ F p) :
    fderiv ℝ (fun v => F (p.1, v)) p.2 = (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ E E) :=
  (hF.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- For `f` of class `C²` on an open `Ω`, `x ↦ (f(x, ·) D_y)(y)` is of class `C¹` on the slice. -/
theorem contDiffOn_ckPointRightDirac_slice
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 2 (fun p => 𝔈 n (f p)) Ω) (y : EuclideanPoint (n + 1)) :
    ContDiffOn ℝ 1 (fun x => 𝔈 n (ckPointRightDirac (fun v => f (x, v)) y))
      {x | (x, y) ∈ Ω} := by
  set T : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n)
      →L[ℝ] EuclideanCliffordCoordinates n :=
    ckRightDiracCoord.comp
      ((ContinuousLinearMap.compL ℝ _ _ _).flip (ContinuousLinearMap.inr ℝ _ _))
  have hd : ContDiffOn ℝ 1 (fderiv ℝ fun p => 𝔈 n (f p)) Ω :=
    hf.fderiv_of_isOpen hΩ (by norm_num)
  have hc : ContDiffOn ℝ 1 (fun x => T (fderiv ℝ (fun p => 𝔈 n (f p)) (x, y)))
      {x | (x, y) ∈ Ω} :=
    T.contDiff.comp_contDiffOn (hd.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      fun _ hx => hx)
  refine hc.congr fun x hx => ?_
  have hdiff : DifferentiableAt ℝ (fun p => 𝔈 n (f p)) (x, y) :=
    (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by norm_num)
  simp only [T, coords_ckPointRightDirac, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  rw [fderiv_slice_right (p := (x, y)) hdiff]

/-! ## [BP86, Proposition 2.1] -/

/-- **The representation of a `C²` function on a product of balls** [BP86, Proposition 2.1],
iterated: for `f` of class `C²` near `B̄(a, R₁) × B̄(b, R₂)` and `(x, y)` inside,
`f(x, y) = ∫_{∂B_b} φ(v) dσ_v E(v − y) − ∫_{B_b} ψ(v) E(v − y) dv`, where
`φ(v) = ∫_{∂B_a} E(u − x) dσ_u f(u, v) − ∫_{B_a} E(u − x) (D_x f)(u, v) du` and
`ψ(v) = ∫_{∂B_a} E(u − x) dσ_u (f D_y)(u, v) − ∫_{B_a} E(u − x) (D_x f D_y)(u, v) du`: the
Cauchy–Pompeiu formula in `y` and then in `x`. -/
theorem ckCoords_eq_biregular_representation
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ 2 (fun p => 𝔈 n (f p)) Ω) {a b x y : EuclideanPoint (n + 1)}
    {R₁ R₂ : ℝ} (hsub : euclideanClosedBall a R₁ ×ˢ euclideanClosedBall b R₂ ⊆ Ω)
    (hx : x ∈ euclideanBall a R₁) (hy : y ∈ euclideanBall b R₂) :
    𝔈 n (f (x, y)) =
      ckBallFlux b R₂ (fun v => (𝔈 n).symm
          (ckBallFlux a R₁ (fun u => ckFundamentalSolution n (u - x)) (fun u => f (u, v)) -
            ∫ u in euclideanBall a R₁, 𝔈 n (ckFundamentalSolution n (u - x) *
              ckPointDirac (fun u' => f (u', v)) u)))
        (fun v => ckFundamentalSolution n (v - y)) -
      ∫ v in euclideanBall b R₂, 𝔈 n ((𝔈 n).symm
          (ckBallFlux a R₁ (fun u => ckFundamentalSolution n (u - x))
              (fun u => ckPointRightDirac (fun v' => f (u, v')) v) -
            ∫ u in euclideanBall a R₁, 𝔈 n (ckFundamentalSolution n (u - x) *
              ckPointDirac (fun u' => ckPointRightDirac (fun v' => f (u', v')) v) u)) *
          ckFundamentalSolution n (v - y)) := by
  have hxc : x ∈ euclideanClosedBall a R₁ := euclideanBall_subset_euclideanClosedBall a R₁ hx
  have hR : 0 < R₂ := lt_of_le_of_lt (euclideanNorm_nonneg _) hy
  have hslx : ∀ v, ContDiffOn ℝ 2 (fun u => 𝔈 n (f (u, v))) {u | (u, v) ∈ Ω} := fun v =>
    hf.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hu => hu
  have hsly : ContDiffOn ℝ 2 (fun v => 𝔈 n (f (x, v))) {v | (x, v) ∈ Ω} :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hv => hv
  have hs : euclideanClosedBall b R₂ ⊆ {v | (x, v) ∈ Ω} := fun v hv => hsub (mk_mem_prod hxc hv)
  rw [ckCoords_eq_ckBallFlux_sub_right hy (isOpen_slice_right hΩ x) hs
    (hsly.of_le (by norm_num))]
  congr 1
  · rw [ckBallFlux, ckBallFlux]
    refine integral_congr_ae (.of_forall fun w => ?_)
    have hw : b + R₂ • 𝔢 w ∈ euclideanClosedBall b R₂ := by
      show euclideanNorm (b + R₂ • 𝔢 w - b) ≤ R₂
      rw [add_sub_cancel_left, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
        Real.norm_eq_abs, abs_of_pos hR, norm_eq_of_mem_sphere w, mul_one]
    have hs' : euclideanClosedBall a R₁ ⊆ {u | (u, b + R₂ • 𝔢 w) ∈ Ω} := fun u hu =>
      hsub (mk_mem_prod hu hw)
    dsimp only
    rw [← ckCoords_eq_ckBallFlux_sub hx (isOpen_slice_left hΩ _) hs'
      ((hslx _).of_le (by norm_num)), LinearEquiv.symm_apply_apply]
  · refine setIntegral_congr_fun (measurableSet_euclideanBall b R₂) fun v hv => ?_
    have hv' := euclideanBall_subset_euclideanClosedBall b R₂ hv
    have hs' : euclideanClosedBall a R₁ ⊆ {u | (u, v) ∈ Ω} := fun u hu =>
      hsub (mk_mem_prod hu hv')
    rw [← ckCoords_eq_ckBallFlux_sub hx (isOpen_slice_left hΩ v) hs'
      (contDiffOn_ckPointRightDirac_slice hΩ hf v), LinearEquiv.symm_apply_apply]

end CliffordAnalysis
