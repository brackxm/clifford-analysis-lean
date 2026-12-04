/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularRepresentation
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularMaximum

/-!
# The inhomogeneous biregular system

[BP84, Lemma 3.2] for the CK operators `D_x`, `D_y` on `ℝ^{n+1} × ℝ^{n+1}`: for `φ, ψ` of class
`C^p`, `p ≥ 1`, with compact support and `φ D_y = D_x ψ`, there is exactly one `f` of class `C^p`
with compact support and `D_x f = φ`, `f D_y = ψ` (`existsUnique_ckPointDirac_ckPointRightDirac`).

* **The slice potential** `f(x, y) = (E ∗ φ(·, y))(x)` (`ckSlicePotential`), the Newtonian potential
  of [BP84, Lemma 3.1] in `x` at each `y`, is a convolution in `x` with a parameter `y`, so of
  class `C^p` jointly (`contDiff_ckSlicePotential`, mathlib's
  `contDiffOn_convolution_right_with_param`), and `D_x f = φ` by Lemma 3.1.
* **Its `D_y`**: differentiating under the convolution, `f D_y = E ∗_x (φ D_y)`
  (`coords_ckPointRightDirac_ckSlicePotential`): `D_y` read off the derivative
  (`ckRightDiracCoord`) commutes with left multiplication, so it passes through the integral.
* **The Cauchy–Pompeiu formula on a large ball**: `E ∗ (D g) = g` for `g` of class `C¹` with compact
  support (`ckNewtonianPotential_ckPointDirac`); with `φ D_y = D_x ψ` this gives `f D_y = ψ`, and it
  gives the uniqueness: a solution `f'` with compact support is `E ∗_x (D_x f') = E ∗_x φ = f`.
* **The support**: for `x` off the projection of `supp ψ`, `f(x, ·)` is right monogenic in all of
  `ℝ^{n+1}` and vanishes off the projection of `supp φ`, so it vanishes by the identity theorem,
  `n ≥ 1`.

The paper's own statements: `Literature/BrackxPincket1985HartogsTheorems.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The Cauchy–Pompeiu formula on a large ball -/

/-- **`E ∗ (D g) = g`** for `g` of class `C¹` with compact support: the Cauchy–Pompeiu formula
on a ball containing the support, whose boundary term vanishes, with `E(x − y) = −E(y − x)`. -/
theorem ckNewtonianPotential_ckPointDirac {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiff ℝ 1 (fun y => 𝔈 n (g y))) (hgc : HasCompactSupport g) :
    ckNewtonianPotential 0 (ckPointDirac g) = g := by
  funext x
  apply (𝔈 n).injective
  obtain ⟨B, hB⟩ := (hgc.isCompact.insert x).exists_bound_of_continuousOn
    continuous_euclideanNorm.continuousOn
  set R : ℝ := max B 0 + 1
  have hR : 0 < R := by positivity
  have hout : ∀ y, R ≤ euclideanNorm y → y ∉ insert x (tsupport g) := fun y hy hmem => by
    have := hB y hmem
    rw [Real.norm_eq_abs, abs_of_nonneg (euclideanNorm_nonneg _)] at this
    linarith [le_max_left B 0]
  have hx : x ∈ euclideanBall 0 R := by
    have : ¬ R ≤ euclideanNorm x := fun h => hout x h (mem_insert x _)
    change euclideanNorm (x - 0) < R
    rw [sub_zero]
    exact lt_of_not_ge this
  have hcp := ckCoords_eq_ckBallFlux_sub hx isOpen_univ (subset_univ _) hg.contDiffOn
  have hflux : ckBallFlux 0 R (fun y => ckFundamentalSolution n (y - x)) g = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
    have hu : euclideanNorm (R • 𝔢 u) = R := by
      rw [← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
        Real.norm_eq_abs, abs_of_pos hR, norm_eq_of_mem_sphere u, mul_one]
    have h0 := image_eq_zero_of_notMem_tsupport fun h => hout _ hu.ge (mem_insert_of_mem x h)
    simp [h0]
  have hball : ∫ y in euclideanBall 0 R,
      𝔈 n (ckFundamentalSolution n (y - x) * ckPointDirac g y) =
      ∫ y, 𝔈 n (ckFundamentalSolution n (y - x) * ckPointDirac g y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      have hy' : y ∉ tsupport g := fun h => hout y (by
        have : ¬ euclideanNorm (y - 0) < R := hy
        rw [sub_zero] at this; exact not_lt.1 this) (mem_insert_of_mem x h)
      have hD : ckPointDirac g y = 0 := by
        simpa using ckPointDirac_iterate_eq_zero_of_notMem_tsupport 1 hy'
      rw [hD, mul_zero, map_zero]
  rw [hflux, hball, zero_sub] at hcp
  rw [hcp, coords_ckNewtonianPotential, ← integral_neg]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  rw [ckPolyFundamentalSolution_zero, ← map_neg, ← neg_mul, ← ckFundamentalSolution_neg, neg_sub]

/-! ## The slice potential -/

/-- **The slice potential** `f(x, y) = (E ∗ φ(·, y))(x)`, the Newtonian potential of [BP84,
Lemma 3.1] in `x` at each `y`. -/
def ckSlicePotential
    (φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckNewtonianPotential 0 (fun u => φ (u, p.2)) p.1

theorem coords_ckSlicePotential
    (φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x y : EuclideanPoint (n + 1)) :
    𝔈 n (ckSlicePotential φ (x, y)) =
      ((fun z => 𝔈 n (ckPolyFundamentalSolution n 0 z)) ⋆[cliffordMulCoord n, volume]
        fun u => 𝔈 n (φ (u, y))) x :=
  congrFun (coords_ckNewtonianPotential_eq_convolution _) x

/-- The projection of the support of `φ` to the first factor bounds the support of its slices. -/
theorem eq_zero_of_notMem_image_fst_tsupport {E : Type*} [Zero E]
    {φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → E} {u y : EuclideanPoint (n + 1)}
    (hu : u ∉ Prod.fst '' tsupport φ) : φ (u, y) = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hu ⟨_, h, rfl⟩

/-- **The slice potential is of class `C^p`** jointly, for `φ ∈ D^p`: a convolution in `x` with
the parameter `y`. -/
theorem contDiff_ckSlicePotential {p : ℕ∞}
    {φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ p (fun q => 𝔈 n (φ q))) (hφc : HasCompactSupport φ) :
    ContDiff ℝ p (fun q => 𝔈 n (ckSlicePotential φ q)) := by
  set g : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun y u => 𝔈 n (φ (u, y)) with hgdef
  have hk : IsCompact (Prod.fst '' tsupport φ) := hφc.isCompact.image continuous_fst
  have hgs : ∀ y u, y ∈ (univ : Set (EuclideanPoint (n + 1))) →
      u ∉ Prod.fst '' tsupport φ → g y u = 0 := fun y u _ hu => by
    rw [hgdef]
    dsimp only
    rw [eq_zero_of_notMem_image_fst_tsupport hu, map_zero]
  have hg : ContDiffOn ℝ p (Function.uncurry g) (univ ×ˢ univ) :=
    (hφ.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
  have h := contDiffOn_convolution_right_with_param (𝕜 := ℝ) (μ := volume) (cliffordMulCoord n)
    (P := EuclideanPoint (n + 1)) (G := EuclideanPoint (n + 1)) (g := g)
    isOpen_univ hk hgs (locallyIntegrable_ckPolyFundamentalSolution 0) hg
  rw [univ_prod_univ, contDiffOn_univ] at h
  have h2 := h.comp (contDiff_snd.prodMk contDiff_fst)
  have h3 : (fun q => 𝔈 n (ckSlicePotential φ q)) = fun q =>
      ((fun z => 𝔈 n (ckPolyFundamentalSolution n 0 z)) ⋆[cliffordMulCoord n, volume]
        g q.2) q.1 := funext fun q => coords_ckSlicePotential φ q.1 q.2
  rw [h3]
  exact h2

/-- **`D_x` of the slice potential** [BP84, Lemma 3.1]: `D_x f = φ`. -/
theorem ckPointDirac_ckSlicePotential {p : ℕ∞} (hp : 1 ≤ p)
    {φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ p (fun q => 𝔈 n (φ q))) (hφc : HasCompactSupport φ)
    (x y : EuclideanPoint (n + 1)) :
    ckPointDirac (fun x => ckSlicePotential φ (x, y)) x = φ (x, y) := by
  have hs : ContDiff ℝ p (fun u => 𝔈 n (φ (u, y))) := hφ.comp (contDiff_id.prodMk contDiff_const)
  have hsc : HasCompactSupport fun u => φ (u, y) :=
    HasCompactSupport.intro (hφc.isCompact.image continuous_fst) fun u hu =>
      eq_zero_of_notMem_image_fst_tsupport hu
  exact congrFun (ckPointDirac_ckNewtonianPotential_zero hp hs hsc) x

/-- `D_y`, read off the derivative, commutes with left multiplication. -/
theorem ckRightDiracCoord_mulLeft (a : EuclideanCliffordCoordinates n)
    (B : EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n) :
    ckRightDiracCoord ((cliffordMulCoord n a).comp B) =
      cliffordMulCoord n a (ckRightDiracCoord B) := by
  obtain ⟨α, rfl⟩ := (𝔈 n).surjective a
  have key : ∀ (v : EuclideanCliffordCoordinates n) (c : EuclideanCliffordAlgebra n),
      cliffordMulCoord n (cliffordMulCoord n (𝔈 n α) v) (𝔈 n c) =
        cliffordMulCoord n (𝔈 n α) (cliffordMulCoord n v (𝔈 n c)) := fun v c => by
    obtain ⟨β, rfl⟩ := (𝔈 n).surjective v
    simp only [cliffordMulCoord_apply, mul_assoc]
  unfold ckRightDiracCoord
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, map_add]
  rw [sum_apply, sum_apply, map_sum]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.flip_apply, key]

/-- **`D_y` of the slice potential**: `f D_y = E ∗_x (φ D_y)`, differentiating under the
convolution. -/
theorem coords_ckPointRightDirac_ckSlicePotential
    {φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ 1 (fun q => 𝔈 n (φ q))) (hφc : HasCompactSupport φ)
    (x y : EuclideanPoint (n + 1)) :
    𝔈 n (ckPointRightDirac (fun v => ckSlicePotential φ (x, v)) y) =
      ((fun z => 𝔈 n (ckPolyFundamentalSolution n 0 z)) ⋆[cliffordMulCoord n, volume]
        fun u => 𝔈 n (ckPointRightDirac (fun v => φ (u, v)) y)) x := by
  set g : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun y u => 𝔈 n (φ (u, y)) with hgdef
  set K := fun z => 𝔈 n (ckPolyFundamentalSolution n 0 z)
  have hk : IsCompact (Prod.fst '' tsupport φ) := hφc.isCompact.image continuous_fst
  have hgs : ∀ y u, y ∈ (univ : Set (EuclideanPoint (n + 1))) →
      u ∉ Prod.fst '' tsupport φ → g y u = 0 := fun y u _ hu => by
    rw [hgdef]
    dsimp only
    rw [eq_zero_of_notMem_image_fst_tsupport hu, map_zero]
  have hg1 : ContDiff ℝ 1 (Function.uncurry g) := hφ.comp (contDiff_snd.prodMk contDiff_fst)
  have hD := hasFDerivAt_convolution_right_with_param (𝕜 := ℝ) (μ := volume)
    (cliffordMulCoord n) (P := EuclideanPoint (n + 1)) (G := EuclideanPoint (n + 1)) (g := g)
    isOpen_univ hk hgs (locallyIntegrable_ckPolyFundamentalSolution 0) hg1.contDiffOn (y, x)
    (mem_univ _)
  have hfun : (fun v => 𝔈 n (ckSlicePotential φ (x, v))) =
      (fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => (K ⋆[cliffordMulCoord n, volume]
        g q.1) q.2) ∘ fun v => (v, x) := by
    funext v
    exact coords_ckSlicePotential φ x v
  have hcomp := hD.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y x)
  rw [coords_ckPointRightDirac, hfun, hcomp.fderiv]
  set T : ((EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) →L[ℝ]
      EuclideanCliffordCoordinates n) →L[ℝ] EuclideanCliffordCoordinates n :=
    ckRightDiracCoord.comp ((ContinuousLinearMap.compL ℝ _ _ _).flip
      (ContinuousLinearMap.inl ℝ _ _)) with hT
  have hTapp : ∀ B, T B = ckRightDiracCoord (B.comp (ContinuousLinearMap.inl ℝ _ _)) := fun B => by
    simp [hT]
  have hG0 : ∀ u ∉ Prod.fst '' tsupport φ, fderiv ℝ (Function.uncurry g) (y, u) = 0 :=
    fun u hu => by
      have hev : Function.uncurry g =ᶠ[𝓝 (y, u)] fun _ => 0 := by
        have hm : (univ : Set (EuclideanPoint (n + 1))) ×ˢ (Prod.fst '' tsupport φ)ᶜ ∈ 𝓝 (y, u) :=
          prod_mem_nhds univ_mem (hk.isClosed.isOpen_compl.mem_nhds hu)
        filter_upwards [hm] with q hq
        exact hgs q.1 q.2 trivial hq.2
      rw [hev.fderiv_eq]
      exact fderiv_const_apply 0
  have hGc : HasCompactSupport fun u => fderiv ℝ (Function.uncurry g) (y, u) :=
    HasCompactSupport.intro hk hG0
  have hGcont : Continuous fun u => fderiv ℝ (Function.uncurry g) (y, u) :=
    (hg1.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)
  have hint := hGc.convolutionExists_right
    ((cliffordMulCoord n).precompR (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (locallyIntegrable_ckPolyFundamentalSolution 0) hGcont x
  rw [← hTapp, convolution_def]
  refine (T.integral_comp_comm hint).symm.trans ?_
  rw [convolution_def]
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [hTapp, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_assoc,
    ckRightDiracCoord_mulLeft, coords_ckPointRightDirac]
  congr 2
  have hd : DifferentiableAt ℝ (Function.uncurry g) (y, x - t) := hg1.differentiable one_ne_zero _
  exact ((hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_left (𝕜 := ℝ) y (x - t))).fderiv).symm

/-! ## [BP84, Lemma 3.2] -/

/-- A right monogenic function on `ℝ^{n+1}`, `n ≥ 1`, vanishing off a compact set vanishes. -/
theorem eq_zero_of_ckPointRightDirac_of_hasCompactSupport (hn : 1 ≤ n)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiff ℝ 1 (fun y => 𝔈 n (h y))) (hD : ∀ y, ckPointRightDirac h y = 0)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hzero : ∀ y ∉ K, h y = 0)
    (y : EuclideanPoint (n + 1)) : h y = 0 := by
  have hA := analyticOnNhd_ckCoords_of_ckPointRightDirac hn isOpen_univ hh.contDiffOn
    fun y _ => hD y
  obtain ⟨z, hz⟩ : ∃ z, z ∉ K := by
    by_contra hall
    push Not at hall
    exact hK.ne_univ (eq_univ_of_forall hall)
  have hev : (fun y => 𝔈 n (h y)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
    rw [hzero w hw, map_zero, Pi.zero_apply]
  have h0 := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ z) hev (mem_univ y)
  exact (𝔈 n).injective (by simpa using h0)

/-- **[BP84, Lemma 3.2]**, `n ≥ 1`: for `φ, ψ ∈ D^p(ℝ^{n+1} × ℝ^{n+1}; A)`, `p ≥ 1`, with
`φ D_y = D_x ψ`, there is exactly one `f ∈ D^p` with `D_x f = φ` and `f D_y = ψ`: the slice
potential `E ∗_x φ`. -/
theorem existsUnique_ckPointDirac_ckPointRightDirac (hn : 1 ≤ n) {p : ℕ∞} (hp : 1 ≤ p)
    {φ ψ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hφ : ContDiff ℝ p (fun q => 𝔈 n (φ q))) (hφc : HasCompactSupport φ)
    (hψ : ContDiff ℝ p (fun q => 𝔈 n (ψ q))) (hψc : HasCompactSupport ψ)
    (hc : ∀ x y, ckPointRightDirac (fun y => φ (x, y)) y = ckPointDirac (fun x => ψ (x, y)) x) :
    ∃! f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (ContDiff ℝ p (fun q => 𝔈 n (f q)) ∧ HasCompactSupport f) ∧
      (∀ x y, ckPointDirac (fun x => f (x, y)) x = φ (x, y)) ∧
      ∀ x y, ckPointRightDirac (fun y => f (x, y)) y = ψ (x, y) := by
  have hp' : (1 : WithTop ℕ∞) ≤ p := by exact_mod_cast hp
  have hφ1 : ContDiff ℝ 1 (fun q => 𝔈 n (φ q)) := hφ.of_le hp'
  have hψ1 : ContDiff ℝ 1 (fun q => 𝔈 n (ψ q)) := hψ.of_le hp'
  -- the slices of `ψ` in `x`
  have hψx : ∀ y, ContDiff ℝ 1 (fun u => 𝔈 n (ψ (u, y))) := fun y =>
    hψ1.comp (contDiff_id.prodMk contDiff_const)
  have hψxc : ∀ y, HasCompactSupport fun u => ψ (u, y) := fun y =>
    HasCompactSupport.intro (hψc.isCompact.image continuous_fst) fun u hu =>
      eq_zero_of_notMem_image_fst_tsupport hu
  set f := ckSlicePotential φ with hfdef
  have hf : ContDiff ℝ p (fun q => 𝔈 n (f q)) := contDiff_ckSlicePotential hφ hφc
  have hf1 : ContDiff ℝ 1 (fun q => 𝔈 n (f q)) := hf.of_le hp'
  -- `f D_y = ψ`
  have hfy : ∀ x y, ckPointRightDirac (fun y => f (x, y)) y = ψ (x, y) := by
    intro x y
    apply (𝔈 n).injective
    rw [hfdef, coords_ckPointRightDirac_ckSlicePotential hφ1 hφc]
    simp_rw [hc]
    rw [← coords_ckNewtonianPotential_eq_convolution]
    rw [ckNewtonianPotential_ckPointDirac (hψx y) (hψxc y)]
  -- the support of `f`
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro ((hψc.isCompact.image continuous_fst).prod
      (hφc.isCompact.image continuous_snd)) fun q hq => ?_
    obtain ⟨x, y⟩ := q
    by_cases hx : x ∈ Prod.fst '' tsupport ψ
    · have hy : y ∉ Prod.snd '' tsupport φ := fun hy => hq ⟨hx, hy⟩
      show ckNewtonianPotential 0 (fun u => φ (u, y)) x = 0
      have h0 : (fun u => φ (u, y)) = 0 := funext fun u =>
        image_eq_zero_of_notMem_tsupport fun h => hy ⟨_, h, rfl⟩
      rw [h0]
      apply (𝔈 n).injective
      simp [coords_ckNewtonianPotential]
    · refine eq_zero_of_ckPointRightDirac_of_hasCompactSupport hn (h := fun v => f (x, v))
        (hf1.comp (contDiff_const.prodMk contDiff_id)) (fun y => ?_)
        (hφc.isCompact.image continuous_snd) (fun v hv => ?_) y
      · rw [hfy x y, eq_zero_of_notMem_image_fst_tsupport hx]
      · show ckNewtonianPotential 0 (fun u => φ (u, v)) x = 0
        have h0 : (fun u => φ (u, v)) = 0 := funext fun u =>
          image_eq_zero_of_notMem_tsupport fun h => hv ⟨_, h, rfl⟩
        rw [h0]
        apply (𝔈 n).injective
        simp [coords_ckNewtonianPotential]
  refine ⟨f, ⟨⟨hf, hfc⟩, fun x y => ckPointDirac_ckSlicePotential hp hφ hφc x y, hfy⟩, ?_⟩
  -- uniqueness: `f' = E ∗_x (D_x f') = E ∗_x φ`
  rintro f' ⟨⟨hf', hf'c⟩, hDf', -⟩
  funext ⟨x, y⟩
  have hs : ContDiff ℝ 1 (fun u => 𝔈 n (f' (u, y))) :=
    (hf'.of_le hp').comp (contDiff_id.prodMk contDiff_const)
  have hsc : HasCompactSupport fun u => f' (u, y) :=
    HasCompactSupport.intro (hf'c.isCompact.image continuous_fst) fun u hu =>
      eq_zero_of_notMem_image_fst_tsupport hu
  have h := congrFun (ckNewtonianPotential_ckPointDirac hs hsc) x
  rw [← h]
  show ckNewtonianPotential 0 (ckPointDirac fun u => f' (u, y)) x =
    ckNewtonianPotential 0 (fun u => φ (u, y)) x
  congr 1
  funext u
  exact hDf' u y

end CliffordAnalysis
