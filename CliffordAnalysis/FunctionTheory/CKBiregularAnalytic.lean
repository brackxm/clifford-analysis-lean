/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CKBiregularMaximum
public import ClassicalAnalysis.ParametricSmoothWeighted

/-!
# Locally bounded biregular functions are real-analytic

[BP84, Theorem 2.2] for the CK operators `D_x`, `D_y` on `ℝ^{n+1} × ℝ^{n+1}`, `n ≥ 1`: a biregular
function that is bounded on the compact subsets of `Ω` is real-analytic in `Ω`
(`analyticOnNhd_of_isCKBiregular_of_locallyBounded`); on the way it is of class `C^∞` jointly
(`contDiffOn_of_isCKBiregular_of_locallyBounded`) and harmonic in all `2n + 2` variables
(`sum_iteratedFDeriv_two_eq_zero_of_isCKBiregular`).

* **Joint continuity** (`continuousOn_of_isCKBiregular_of_locallyBounded`): by Cauchy's formula in
  `x`, `f(x, y) = ∫_{|u−a|=ρ} E(u − x) dσ_u f(u, y)`; the integrand is continuous in `(x, y)` for
  each `u`, each slice of `f` being continuous, and bounded by the bound of `f` on a compact
  neighbourhood, so the integral is continuous by dominated convergence.
* **Joint smoothness**: Cauchy's formula on a product of balls ([BP84, Theorem 2.6], iterated,
  `ckCoords_eq_ckBallFlux_ckBallFlux`) is, by Fubini, a single integral over the product of the
  two spheres of the kernel `E(u − x) dσ_u [·] dσ_v E(v − y)`, smooth off `{u = x} ∪ {v = y}`,
  against the continuous weight `f(u, v)`; it is smooth in `(x, y)` inside the product of balls
  (`ClassicalAnalysis.contDiffOn_integral_clm_apply`).
* **Harmonicity and analyticity**: the second derivatives of `f` along `(eᵢ, 0)` are those of its
  slices in `x`, whose coordinates are harmonic, and likewise in `y`; so `f`, read on
  `ℝ^{2n+2}` (`biEuclideanEquiv`), is harmonic, hence analytic
  (`analyticOnNhd_of_harmonicOnNhd_pi`).

The paper's own statements: `Literature/BrackxPincket1985HartogsTheorems.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## Second derivatives of slices -/

/-- The second derivative of the slice `x ↦ G(x, y)` along `v` is that of `G` along `(v, 0)`. -/
theorem iteratedFDeriv_two_slice_left {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : E × E → V} {x y : E}
    (hG : ContDiffAt ℝ 2 G (x, y)) (v : E) :
    iteratedFDeriv ℝ 2 (fun x' => G (x', y)) x ![v, v] =
      iteratedFDeriv ℝ 2 G (x, y) ![(v, 0), (v, 0)] := by
  set T : (E × E →L[ℝ] V) →L[ℝ] (E →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ _ _ _).flip (ContinuousLinearMap.inl ℝ E E) with hT
  have hcont : Continuous fun x' : E => (x', y) := continuous_id.prodMk continuous_const
  have hev : (fderiv ℝ fun x'' => G (x'', y)) =ᶠ[𝓝 x] fun x' => T (fderiv ℝ G (x', y)) := by
    have h2 : ∀ᶠ p in 𝓝 (x, y), ContDiffAt ℝ 2 G p := hG.eventually (by simp)
    filter_upwards [hcont.continuousAt.tendsto.eventually h2] with x' hx'
    have hd : DifferentiableAt ℝ G (x', y) := hx'.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp x' (hasFDerivAt_prodMk_left x' y)).fderiv
  have hD : HasFDerivAt (fun x' => T (fderiv ℝ G (x', y)))
      (T.comp ((fderiv ℝ (fderiv ℝ G) (x, y)).comp (ContinuousLinearMap.inl ℝ E E))) x := by
    have hd : DifferentiableAt ℝ (fderiv ℝ G) (x, y) :=
      (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact T.hasFDerivAt.comp x (hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y))
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hev.fderiv_eq, hD.fderiv]
  simp [hT]

/-- The second derivative of the slice `y ↦ G(x, y)` along `v` is that of `G` along `(0, v)`. -/
theorem iteratedFDeriv_two_slice_right {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {G : E × E → V} {x y : E}
    (hG : ContDiffAt ℝ 2 G (x, y)) (v : E) :
    iteratedFDeriv ℝ 2 (fun y' => G (x, y')) y ![v, v] =
      iteratedFDeriv ℝ 2 G (x, y) ![(0, v), (0, v)] := by
  set T : (E × E →L[ℝ] V) →L[ℝ] (E →L[ℝ] V) :=
    (ContinuousLinearMap.compL ℝ _ _ _).flip (ContinuousLinearMap.inr ℝ E E) with hT
  have hcont : Continuous fun y' : E => (x, y') := continuous_const.prodMk continuous_id
  have hev : (fderiv ℝ fun y'' => G (x, y'')) =ᶠ[𝓝 y] fun y' => T (fderiv ℝ G (x, y')) := by
    have h2 : ∀ᶠ p in 𝓝 (x, y), ContDiffAt ℝ 2 G p := hG.eventually (by simp)
    filter_upwards [hcont.continuousAt.tendsto.eventually h2] with y' hy'
    have hd : DifferentiableAt ℝ G (x, y') := hy'.differentiableAt (by norm_num)
    exact (hd.hasFDerivAt.comp y' (hasFDerivAt_prodMk_right x y')).fderiv
  have hD : HasFDerivAt (fun y' => T (fderiv ℝ G (x, y')))
      (T.comp ((fderiv ℝ (fderiv ℝ G) (x, y)).comp (ContinuousLinearMap.inr ℝ E E))) y := by
    have hd : DifferentiableAt ℝ (fderiv ℝ G) (x, y) :=
      (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact T.hasFDerivAt.comp y (hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y))
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hev.fderiv_eq, hD.fderiv]
  simp [hT]

/-- The Laplacian of `G ∘ 𝔢` at `𝔢⁻¹ x` in coordinates: `∑ᵢ ∂ᵢ²G(x)`. -/
theorem laplacian_comp_euclideanSpaceEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {m : ℕ} (G : EuclideanPoint m → V) (x : EuclideanPoint m) :
    Δ (G ∘ euclideanSpaceEquiv m) ((euclideanSpaceEquiv m).symm x) =
      ∑ i, iteratedFDeriv ℝ 2 G x ![Pi.single i 1, Pi.single i 1] := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin m) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (euclideanSpaceEquiv m).iteratedFDerivWithin_comp_right G uniqueDiffOn_univ
    (mem_univ ((euclideanSpaceEquiv m) ((euclideanSpaceEquiv m).symm x))) 2
  simp only [iteratedFDerivWithin_univ, preimage_univ] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  congr 1
  funext j
  fin_cases j <;> exact euclideanSpaceEquiv_basisFun i

/-- A function whose `G ∘ 𝔢` is harmonic at `𝔢⁻¹ x` has `∑ᵢ ∂ᵢ²G(x) = 0`. -/
theorem sum_iteratedFDeriv_two_eq_zero_of_harmonicAt {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {m : ℕ} {G : EuclideanPoint m → V} {x : EuclideanPoint m}
    (hG : HarmonicAt (G ∘ euclideanSpaceEquiv m) ((euclideanSpaceEquiv m).symm x)) :
    ∑ i, iteratedFDeriv ℝ 2 G x ![Pi.single i 1, Pi.single i 1] = 0 := by
  rw [← laplacian_comp_euclideanSpaceEquiv]
  exact hG.2.self_of_nhds

/-! ## `ℝ^{2n+2}` as a product -/

/-- `ℝ^{N+N} ≅ ℝ^N × ℝ^N`, the first `N` coordinates and the last `N`. -/
def biEuclideanEquiv (N : ℕ) :
    EuclideanSpace ℝ (Fin (N + N)) ≃L[ℝ] EuclideanPoint N × EuclideanPoint N :=
  ((euclideanSpaceEquiv (N + N)).toLinearEquiv.trans
    ((LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv).trans
      (LinearEquiv.sumArrowLequivProdArrow (Fin N) (Fin N) ℝ ℝ))).toContinuousLinearEquiv

theorem biEuclideanEquiv_apply (N : ℕ) (z : EuclideanSpace ℝ (Fin (N + N))) :
    biEuclideanEquiv N z = (fun i => z (Fin.castAdd N i), fun i => z (Fin.natAdd N i)) := by
  ext i <;> simp [biEuclideanEquiv, euclideanSpaceEquiv, LinearEquiv.funCongrLeft_apply]

theorem biEuclideanEquiv_basisFun_castAdd (N : ℕ) (i : Fin N) :
    biEuclideanEquiv N (EuclideanSpace.basisFun (Fin (N + N)) ℝ (Fin.castAdd N i)) =
      (Pi.single i 1, 0) := by
  rw [biEuclideanEquiv_apply]
  ext j
  · simp [Pi.single_apply]
  · simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exfalso
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega

theorem biEuclideanEquiv_basisFun_natAdd (N : ℕ) (i : Fin N) :
    biEuclideanEquiv N (EuclideanSpace.basisFun (Fin (N + N)) ℝ (Fin.natAdd N i)) =
      (0, Pi.single i 1) := by
  rw [biEuclideanEquiv_apply]
  ext j
  · simp only [EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exfalso
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  · simp [Pi.single_apply]

/-- The Laplacian of `G` read on `ℝ^{N+N}`: the sum of the second derivatives along `(eᵢ, 0)` and
`(0, eᵢ)`. -/
theorem laplacian_comp_biEuclideanEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N : ℕ} (G : EuclideanPoint N × EuclideanPoint N → V) (z : EuclideanSpace ℝ (Fin (N + N))) :
    Δ (G ∘ biEuclideanEquiv N) z =
      ∑ i : Fin N, (iteratedFDeriv ℝ 2 G (biEuclideanEquiv N z)
          ![(Pi.single i 1, 0), (Pi.single i 1, 0)] +
        iteratedFDeriv ℝ 2 G (biEuclideanEquiv N z) ![(0, Pi.single i 1), (0, Pi.single i 1)]) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin (N + N)) ℝ)]
  dsimp only
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := (biEuclideanEquiv N).iteratedFDerivWithin_comp_right G uniqueDiffOn_univ
    (mem_univ (biEuclideanEquiv N z)) 2
  simp only [iteratedFDerivWithin_univ, preimage_univ] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 2
  · funext j
    fin_cases j <;> exact biEuclideanEquiv_basisFun_castAdd N i
  · funext j
    fin_cases j <;> exact biEuclideanEquiv_basisFun_natAdd N i

/-! ## From smooth biregular functions to harmonic and analytic ones -/

/-- **A biregular function of class `C²` is harmonic** in all `2n + 2` variables, `n ≥ 1`:
`∑ᵢ (∂²_{xᵢ} + ∂²_{yᵢ}) f = 0`, the slices having harmonic coordinates. -/
theorem sum_iteratedFDeriv_two_eq_zero_of_isCKBiregular (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (hs : ContDiffOn ℝ 2 (fun p => 𝔈 n (f p)) Ω) {p}
    (hp : p ∈ Ω) :
    ∑ i : Fin (n + 1), (iteratedFDeriv ℝ 2 (fun p => 𝔈 n (f p)) p
        ![(Pi.single i 1, 0), (Pi.single i 1, 0)] +
      iteratedFDeriv ℝ 2 (fun p => 𝔈 n (f p)) p ![(0, Pi.single i 1), (0, Pi.single i 1)]) =
      0 := by
  obtain ⟨x, y⟩ := p
  have hG : ContDiffAt ℝ 2 (fun p => 𝔈 n (f p)) (x, y) := hs.contDiffAt (hΩ.mem_nhds hp)
  rw [Finset.sum_add_distrib]
  simp_rw [← iteratedFDeriv_two_slice_left hG, ← iteratedFDeriv_two_slice_right hG]
  have hx := harmonicOnNhd_ckCoords_of_ckPointDirac hn (isOpen_slice_left hΩ y) (hf.1 y)
    (fun u hu => hf.2.2.1 (u, y) hu) ((𝔢).symm x) (by simpa using hp)
  have hy := harmonicOnNhd_ckCoords_of_ckPointRightDirac hn (isOpen_slice_right hΩ x) (hf.2.1 x)
    (fun v hv => hf.2.2.2 (x, v) hv) ((𝔢).symm y) (by simpa using hp)
  rw [sum_iteratedFDeriv_two_eq_zero_of_harmonicAt (G := fun x' => 𝔈 n (f (x', y))) hx,
    sum_iteratedFDeriv_two_eq_zero_of_harmonicAt (G := fun y' => 𝔈 n (f (x, y'))) hy, add_zero]

/-- **A biregular function of class `C²` is real-analytic**, `n ≥ 1`: harmonic on `ℝ^{2n+2}`. -/
theorem analyticOnNhd_of_isCKBiregular_of_contDiffOn (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (hs : ContDiffOn ℝ 2 (fun p => 𝔈 n (f p)) Ω) :
    AnalyticOnNhd ℝ (fun p => 𝔈 n (f p)) Ω := by
  set Ψ := biEuclideanEquiv (n + 1)
  set G := fun p => 𝔈 n (f p)
  have hΩ' : IsOpen (Ψ ⁻¹' Ω) := hΩ.preimage Ψ.continuous
  have hH : HarmonicOnNhd (G ∘ Ψ) (Ψ ⁻¹' Ω) := by
    intro z hz
    refine ⟨(hs.contDiffAt (hΩ.mem_nhds hz)).comp z Ψ.contDiff.contDiffAt, ?_⟩
    filter_upwards [hΩ'.mem_nhds hz] with z' hz'
    rw [laplacian_comp_biEuclideanEquiv, Pi.zero_apply]
    exact sum_iteratedFDeriv_two_eq_zero_of_isCKBiregular hn hΩ hf hs hz'
  have hA := analyticOnNhd_of_harmonicOnNhd_pi (by omega) hΩ' hH
  intro p hp
  have hp' : Ψ.symm p ∈ Ψ ⁻¹' Ω := by simpa using hp
  have hΨ : AnalyticAt ℝ Ψ.symm p := Ψ.symm.analyticAt p
  have h := (hA _ hp').comp hΨ
  convert h using 1
  funext q
  simp [G]

/-! ## Joint continuity of locally bounded biregular functions -/

/-- The paravector normal in coordinates, as a continuous linear map. -/
def ckParavectorCoordCLM (n : ℕ) : EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap ((𝔈 n).toLinearMap ∘ₗ
    ((Algebra.linearMap ℝ (EuclideanCliffordAlgebra n)).comp (LinearMap.proj 0) +
      (CliffordAlgebra.ι (euclideanQuadraticForm n)).comp (LinearMap.funLeft ℝ ℝ Fin.succ)))

theorem ckParavectorCoordCLM_apply (v : EuclideanPoint (n + 1)) :
    ckParavectorCoordCLM n v = 𝔈 n (ckParavectorPoint v) :=
  rfl

/-- `u ↦ E(u)` is continuous off the origin, in coordinates. -/
theorem continuousAt_ckFundamentalSolution {z : EuclideanPoint (n + 1)} (hz : z ≠ 0) :
    ContinuousAt (fun y => 𝔈 n (ckFundamentalSolution n y)) z :=
  (contDiffAt_ckFundamentalSolution hz).continuousAt

theorem coords_mul (a b : EuclideanCliffordAlgebra n) :
    𝔈 n (a * b) = cliffordMulCoord n (𝔈 n a) (𝔈 n b) :=
  (cliffordMulCoord_apply a b).symm

/-- A point of the sphere `|u − a| = ρ` is at distance `ρ` from `a`. -/
theorem euclideanNorm_add_smul_sub (a : EuclideanPoint (n + 1)) {ρ : ℝ} (hρ : 0 < ρ)
    (w₁ : unitSphere (n + 1)) : euclideanNorm (a + ρ • 𝔢 w₁ - a) = ρ := by
  rw [add_sub_cancel_left, ← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul,
    Real.norm_eq_abs, abs_of_pos hρ, norm_eq_of_mem_sphere w₁, mul_one]

theorem continuous_add_smul_unitSphere (a : EuclideanPoint (n + 1)) (ρ : ℝ) :
    Continuous fun w : unitSphere (n + 1) => a + ρ • 𝔢 w := by
  have h : Continuous fun w : unitSphere (n + 1) => 𝔢 w :=
    (𝔢).continuous.comp continuous_subtype_val
  exact continuous_const.add (h.const_smul ρ)

/-- A product of closed Euclidean balls around `p ∈ Ω` inside the open `Ω`. -/
theorem exists_euclideanClosedBall_prod_subset
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {a b}
    (hp : (a, b) ∈ Ω) :
    ∃ R > 0, euclideanClosedBall a R ×ˢ euclideanClosedBall b R ⊆ Ω := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ _ hp
  refine ⟨ε / 2, half_pos hε, fun q hq => hball ?_⟩
  have h1 : ‖q.1 - a‖ ≤ ε / 2 := (norm_le_euclideanNorm _).trans hq.1
  have h2 : ‖q.2 - b‖ ≤ ε / 2 := (norm_le_euclideanNorm _).trans hq.2
  rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  exact max_lt (by linarith) (by linarith)

/-- Cauchy's formula in `x` for a biregular function, on a sphere around `a`. -/
theorem ckCoords_eq_ckBallFlux_of_isCKBiregular
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {a x y : EuclideanPoint (n + 1)} {ρ : ℝ}
    (hsub : ∀ u ∈ euclideanClosedBall a ρ, (u, y) ∈ Ω) (hx : x ∈ euclideanBall a ρ) :
    𝔈 n (f (x, y)) =
      ckBallFlux a ρ (fun u => ckFundamentalSolution n (u - x)) (fun u => f (u, y)) := by
  have hc : ContDiffOn ℝ ((0 + 1 : ℕ) : ℕ∞) (fun u => 𝔈 n (f (u, y))) {u | (u, y) ∈ Ω} := by
    rw [zero_add, Nat.cast_one]; exact hf.1 y
  have hD : EqOn (ckPointDirac^[0 + 1] fun u => f (u, y)) 0 {u | (u, y) ∈ Ω} := fun u hu => by
    rw [zero_add, Function.iterate_one]; exact hf.2.2.1 (u, y) hu
  have h := ckCoords_eq_sum_ckBallFlux 0 hx (isOpen_slice_left hΩ y) hsub hc hD
  rw [h, Finset.sum_range_one, pow_zero, one_smul, Function.iterate_zero, id,
    ckPolyFundamentalSolution_zero]

theorem continuousAt_cliffordMulCoord {X : Type*} [TopologicalSpace X]
    {f g : X → EuclideanCliffordCoordinates n} {x : X} (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : ContinuousAt (fun y => cliffordMulCoord n (f y) (g y)) x :=
  ((cliffordMulCoord n).continuous.continuousAt.comp hf).clm_apply hg

theorem continuous_cliffordMulCoord {X : Type*} [TopologicalSpace X]
    {f g : X → EuclideanCliffordCoordinates n} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => cliffordMulCoord n (f y) (g y) :=
  ((cliffordMulCoord n).continuous.comp hf).clm_apply hg

theorem euclideanNorm_sub_self (a : EuclideanPoint (n + 1)) : euclideanNorm (a - a) = 0 := by
  rw [sub_self, show (0 : EuclideanPoint (n + 1)) = 𝔢 0 from (map_zero _).symm,
    euclideanNorm_euclideanSpaceEquiv, norm_zero]

/-- The kernel `E(u − x) n(u)` of Cauchy's formula on the sphere `|u − a| = ρ`, in
coordinates. -/
def ckSphereKernel (a : EuclideanPoint (n + 1)) (ρ : ℝ)
    (q : EuclideanPoint (n + 1) × unitSphere (n + 1)) : EuclideanCliffordCoordinates n :=
  cliffordMulCoord n (𝔈 n (ckFundamentalSolution n (a + ρ • 𝔢 q.2 - q.1)))
    (ckParavectorCoordCLM n (𝔢 q.2))

/-- **A locally bounded biregular function is continuous** in `Ω`: Cauchy's formula in `x` and
dominated convergence. -/
theorem continuousOn_of_isCKBiregular_of_locallyBounded
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f)
    (hb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    ContinuousOn (fun p => 𝔈 n (f p)) Ω := by
  rintro ⟨a, b⟩ hp
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨ρ, hρ, hsub⟩ := exists_euclideanClosedBall_prod_subset hΩ hp
  obtain ⟨C, hC⟩ := hb _ hsub ((isCompact_euclideanClosedBall a ρ).prod
    (isCompact_euclideanClosedBall b ρ))
  have hun : ∀ w : unitSphere (n + 1), euclideanNorm (a + ρ • 𝔢 w - a) = ρ :=
    euclideanNorm_add_smul_sub a hρ
  have hub : ∀ w : unitSphere (n + 1), a + ρ • 𝔢 w ∈ euclideanClosedBall a ρ :=
    fun w => (hun w).le
  have hne : ∀ x ∈ euclideanClosedBall a (ρ / 2), ∀ w : unitSphere (n + 1),
      a + ρ • 𝔢 w - x ≠ 0 := fun x hx w h => by
    have h1 := euclideanNorm_add_le (a + ρ • 𝔢 w - x) (x - a)
    have h0 := euclideanNorm_sub_self a
    rw [sub_self] at h0
    rw [sub_add_sub_cancel, hun w, h, h0] at h1
    have h3 : euclideanNorm (x - a) ≤ ρ / 2 := hx
    linarith
  -- the kernel `E(u − x) n(u)`, continuous and bounded for `|x − a| ≤ ρ/2`
  have hkat : ∀ q : EuclideanPoint (n + 1) × unitSphere (n + 1),
      q.1 ∈ euclideanClosedBall a (ρ / 2) →
      ContinuousAt (ckSphereKernel a ρ) q := fun q hq =>
    continuousAt_cliffordMulCoord
      ((continuousAt_ckFundamentalSolution (hne q.1 hq q.2)).comp
        (f := fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) => a + ρ • 𝔢 q.2 - q.1)
        ((((continuous_add_smul_unitSphere a ρ).comp continuous_snd).sub
          continuous_fst).continuousAt))
      ((ckParavectorCoordCLM n).continuous.comp
        ((𝔢).continuous.comp (continuous_subtype_val.comp continuous_snd))).continuousAt
  obtain ⟨Ck, hCk⟩ := ((isCompact_euclideanClosedBall a (ρ / 2)).prod
    (isCompact_univ (X := unitSphere (n + 1)))).exists_bound_of_continuousOn
    fun q hq => (hkat q hq.1).continuousWithinAt
  have hnear : euclideanBall a (ρ / 2) ×ˢ euclideanBall b ρ ∈ 𝓝 (a, b) := by
    refine prod_mem_nhds ((isOpen_euclideanBall a _).mem_nhds ?_)
      ((isOpen_euclideanBall b _).mem_nhds ?_)
    · show euclideanNorm (a - a) < ρ / 2
      rw [euclideanNorm_sub_self]
      positivity
    · show euclideanNorm (b - b) < ρ
      rw [euclideanNorm_sub_self]
      exact hρ
  have hrepr : (fun p => 𝔈 n (f p)) =ᶠ[𝓝 (a, b)] fun q => ∫ w,
      ρ ^ n • cliffordMulCoord n (ckSphereKernel a ρ (q.1, w))
        (𝔈 n (f (a + ρ • 𝔢 w, q.2))) ∂sphereMeasure (n + 1) := by
    filter_upwards [hnear] with q hq
    obtain ⟨x, y⟩ := q
    have hx : x ∈ euclideanBall a ρ := lt_of_lt_of_le hq.1 (half_le_self hρ.le)
    rw [ckCoords_eq_ckBallFlux_of_isCKBiregular hΩ hf (fun w hw => hsub ⟨hw,
      euclideanBall_subset_euclideanClosedBall b ρ hq.2⟩) hx, ckBallFlux]
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [ckSphereKernel, coords_mul, ckParavectorCoordCLM_apply]
  refine ContinuousAt.congr ?_ hrepr.symm
  have hyb : ∀ y ∈ euclideanBall b ρ, ∀ w : unitSphere (n + 1), (a + ρ • 𝔢 w, y) ∈ Ω :=
    fun y hy w => hsub ⟨hub w, euclideanBall_subset_euclideanClosedBall b ρ hy⟩
  refine continuousAt_of_dominated (bound := fun _ => ρ ^ n * (‖cliffordMulCoord n‖ * Ck * C))
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hnear] with q hq
    refine Continuous.aestronglyMeasurable ((continuous_cliffordMulCoord ?_ ?_).const_smul (ρ ^ n))
    · refine continuous_iff_continuousAt.2 fun w => ?_
      have h := hkat (q.1, w) (euclideanBall_subset_euclideanClosedBall a _ hq.1)
      have h' : ContinuousAt (fun w : unitSphere (n + 1) => (q.1, w)) w :=
        (continuous_const.prodMk continuous_id).continuousAt
      exact h.comp h'
    · exact (hf.1 q.2).continuousOn.comp_continuous (continuous_add_smul_unitSphere a ρ)
        fun w => hyb q.2 hq.2 w
  · filter_upwards [hnear] with q hq
    refine .of_forall fun w => ?_
    have h1 := hCk (q.1, w) ⟨euclideanBall_subset_euclideanClosedBall a _ hq.1, mem_univ _⟩
    have h2 : ‖𝔈 n (f (a + ρ • 𝔢 w, q.2))‖ ≤ C :=
      hC _ ⟨hub w, euclideanBall_subset_euclideanClosedBall b ρ hq.2⟩
    have h3 := (cliffordMulCoord n).le_opNorm₂ (ckSphereKernel a ρ (q.1, w))
      (𝔈 n (f (a + ρ • 𝔢 w, q.2)))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hρ n)]
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
    have hCk0 : 0 ≤ Ck := (norm_nonneg _).trans h1
    gcongr
  · refine .of_forall fun w => ?_
    have ha : a ∈ euclideanClosedBall a (ρ / 2) := by
      show euclideanNorm (a - a) ≤ ρ / 2
      rw [euclideanNorm_sub_self]
      positivity
    have hK : ContinuousAt (fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
        ckSphereKernel a ρ (q.1, w)) (a, b) :=
      continuousAt_cliffordMulCoord (ContinuousAt.comp
        (g := fun y => 𝔈 n (ckFundamentalSolution n y)) (x := (a, b))
        (f := fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => a + ρ • 𝔢 w - q.1)
        (continuousAt_ckFundamentalSolution (hne a ha w))
        (continuous_const.sub continuous_fst).continuousAt) continuousAt_const
    have hmem : (a + ρ • 𝔢 w, b) ∈ Ω := hyb b (by
      show euclideanNorm (b - b) < ρ
      rw [euclideanNorm_sub_self]
      exact hρ) w
    have hs := ((hf.2.1 (a + ρ • 𝔢 w)).continuousOn.continuousAt
      ((isOpen_slice_right hΩ (a + ρ • 𝔢 w)).mem_nhds hmem))
    have hF : ContinuousAt (fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
        𝔈 n (f (a + ρ • 𝔢 w, q.2))) (a, b) :=
      ContinuousAt.comp (g := fun y => 𝔈 n (f (a + ρ • 𝔢 w, y))) hs
        (f := fun q : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => q.2)
        continuous_snd.continuousAt
    exact (continuousAt_cliffordMulCoord hK hF).tendsto.const_smul (ρ ^ n)

/-! ## Joint smoothness -/

/-- The kernel of Cauchy's formula on a product of balls, as an operator on the coordinates of
`f(u, v)`: `z ↦ E(u − x) n_u z n_v E(v − y)`. -/
def ckBiregularKernel (a b : EuclideanPoint (n + 1)) (R : ℝ)
    (q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  (cliffordMulCoord n (cliffordMulCoord n (𝔈 n (ckFundamentalSolution n (q.2.1 - q.1.1)))
    (ckParavectorCoordCLM n (R⁻¹ • (q.2.1 - a))))).comp
    ((cliffordMulCoord n).flip (cliffordMulCoord n (ckParavectorCoordCLM n (R⁻¹ • (q.2.2 - b)))
      (𝔈 n (ckFundamentalSolution n (q.2.2 - q.1.2)))))

theorem contDiffOn_ckBiregularKernel (a b : EuclideanPoint (n + 1)) (R : ℝ) :
    ContDiffOn ℝ ∞ (ckBiregularKernel a b R) {q | q.2.1 - q.1.1 ≠ 0 ∧ q.2.2 - q.1.2 ≠ 0} := by
  unfold ckBiregularKernel
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have hE1 : ContDiffAt ℝ ∞ (fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) =>
      𝔈 n (ckFundamentalSolution n (q.2.1 - q.1.1))) q :=
    (contDiffAt_ckFundamentalSolution hq.1).comp q
      (f := fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
        (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) => q.2.1 - q.1.1) (by fun_prop)
  have hE2 : ContDiffAt ℝ ∞ (fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) =>
      𝔈 n (ckFundamentalSolution n (q.2.2 - q.1.2))) q :=
    (contDiffAt_ckFundamentalSolution hq.2).comp q
      (f := fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
        (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) => q.2.2 - q.1.2) (by fun_prop)
  have hP1 : ContDiffAt ℝ ∞ (fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) =>
      ckParavectorCoordCLM n (R⁻¹ • (q.2.1 - a))) q :=
    (ckParavectorCoordCLM n).contDiff.contDiffAt.comp q (by fun_prop)
  have hP2 : ContDiffAt ℝ ∞ (fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) =>
      ckParavectorCoordCLM n (R⁻¹ • (q.2.2 - b))) q :=
    (ckParavectorCoordCLM n).contDiff.contDiffAt.comp q (by fun_prop)
  have hi1 : ContDiffAt ℝ ∞ (fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) =>
      cliffordMulCoord n (𝔈 n (ckFundamentalSolution n (q.2.1 - q.1.1)))
        (ckParavectorCoordCLM n (R⁻¹ • (q.2.1 - a)))) q :=
    ((cliffordMulCoord n).contDiff.contDiffAt.comp q hE1).clm_apply hP1
  have hi2 : ContDiffAt ℝ ∞ (fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) =>
      cliffordMulCoord n (ckParavectorCoordCLM n (R⁻¹ • (q.2.2 - b)))
        (𝔈 n (ckFundamentalSolution n (q.2.2 - q.1.2)))) q :=
    ((cliffordMulCoord n).contDiff.contDiffAt.comp q hP2).clm_apply hE2
  have h1 : ContDiffAt ℝ ∞ (fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) =>
      cliffordMulCoord n (cliffordMulCoord n (𝔈 n (ckFundamentalSolution n (q.2.1 - q.1.1)))
        (ckParavectorCoordCLM n (R⁻¹ • (q.2.1 - a))))) q :=
    (cliffordMulCoord n).contDiff.contDiffAt.comp q hi1
  have h2 : ContDiffAt ℝ ∞ (fun q : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) =>
      (cliffordMulCoord n).flip (cliffordMulCoord n (ckParavectorCoordCLM n (R⁻¹ • (q.2.2 - b)))
        (𝔈 n (ckFundamentalSolution n (q.2.2 - q.1.2))))) q :=
    (cliffordMulCoord n).flip.contDiff.contDiffAt.comp q hi2
  exact h1.clm_comp h2

theorem ckBiregularKernel_apply (a b : EuclideanPoint (n + 1)) {R : ℝ} (hR : R ≠ 0)
    (x y : EuclideanPoint (n + 1)) (w₁ w₂ : unitSphere (n + 1)) (c : EuclideanCliffordAlgebra n) :
    ckBiregularKernel a b R ((x, y), (a + R • 𝔢 w₁, b + R • 𝔢 w₂)) (𝔈 n c) =
      𝔈 n (ckFundamentalSolution n (a + R • 𝔢 w₁ - x) * ckParavectorPoint (𝔢 w₁) * c *
        (ckParavectorPoint (𝔢 w₂) * ckFundamentalSolution n (b + R • 𝔢 w₂ - y))) := by
  have h1 : R⁻¹ • (a + R • 𝔢 w₁ - a) = 𝔢 w₁ := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR, one_smul]
  have h2 : R⁻¹ • (b + R • 𝔢 w₂ - b) = 𝔢 w₂ := by
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hR, one_smul]
  simp only [ckBiregularKernel, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    h1, h2, ckParavectorCoordCLM_apply, ← coords_mul, mul_assoc]

set_option maxRecDepth 4000 in
/-- **A locally bounded biregular function is of class `C^∞`** in `Ω`: Cauchy's formula on a
product of balls is an integral of a smooth kernel against the continuous weight `f`. -/
theorem contDiffOn_of_isCKBiregular_of_locallyBounded
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f)
    (hb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    ContDiffOn ℝ ∞ (fun p => 𝔈 n (f p)) Ω := by
  have hcont := continuousOn_of_isCKBiregular_of_locallyBounded hΩ hf hb
  refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨R, hR, hsub⟩ := exists_euclideanClosedBall_prod_subset hΩ hp
  set U := euclideanBall a R ×ˢ euclideanBall b R
  have hU : IsOpen U := (isOpen_euclideanBall a R).prod (isOpen_euclideanBall b R)
  have hzero : ∀ c : EuclideanPoint (n + 1), c ∈ euclideanBall c R := fun c => by
    show euclideanNorm (c - c) < R
    rw [sub_self, show (0 : EuclideanPoint (n + 1)) = 𝔢 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]
    exact hR
  refine ⟨U, hU, ⟨hzero a, hzero b⟩, (ContDiffOn.mono ?_ inter_subset_right)⟩
  -- the measure on the product of the spheres, pushed to `ℝ^{n+1} × ℝ^{n+1}`
  set σ := sphereMeasure (n + 1)
  set j : unitSphere (n + 1) × unitSphere (n + 1) →
      EuclideanPoint (n + 1) × EuclideanPoint (n + 1) :=
    fun w => (a + R • 𝔢 w.2, b + R • 𝔢 w.1) with hj
  have hjc : Continuous j := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_add_smul_unitSphere _ _).comp continuous_snd
    · exact (continuous_add_smul_unitSphere _ _).comp continuous_fst
  have hjinj : Function.Injective j := by
    rintro ⟨w₁, w₂⟩ ⟨w₁', w₂'⟩ h
    simp only [hj, Prod.mk.injEq, add_right_inj] at h
    have hinj : ∀ w₁ w₂ : unitSphere (n + 1), R • 𝔢 w₁ = R • 𝔢 w₂ → w₁ = w₂ := fun w₁ w₂ h => by
      have := smul_right_injective _ hR.ne' h
      exact Subtype.ext ((𝔢).injective this)
    rw [hinj _ _ h.1, hinj _ _ h.2]
  have hjemb : MeasurableEmbedding j := (hjc.isClosedEmbedding hjinj).measurableEmbedding
  set μ := Measure.map j (σ.prod σ)
  set S := range j
  have hS : IsCompact S := isCompact_range hjc
  have hSΩ : S ⊆ euclideanClosedBall a R ×ˢ euclideanClosedBall b R := by
    rintro _ ⟨w, rfl⟩
    exact ⟨(euclideanNorm_add_smul_sub a hR w.2).le, (euclideanNorm_add_smul_sub b hR w.1).le⟩
  set w : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    S.indicator fun q => (R ^ n * R ^ n) • 𝔈 n (f q) with hw
  have hwi : Integrable w μ := by
    rw [hw, integrable_indicator_iff hS.measurableSet]
    exact ((hcont.mono (hSΩ.trans hsub)).const_smul (R ^ n * R ^ n)).integrableOn_compact hS
  have hwS : ∀ q ∉ S, w q = 0 := fun q hq => indicator_of_notMem hq _
  set W : Set ((EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :=
    {q | q.2.1 - q.1.1 ≠ 0 ∧ q.2.2 - q.1.2 ≠ 0}
  have hW : IsOpen W := (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)
  have hUW : ∀ x ∈ U, ∀ q ∈ S, (x, q) ∈ W := by
    rintro ⟨x, y⟩ hx _ ⟨⟨w₂, w₁⟩, rfl⟩
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : euclideanNorm (x - a) < R := hx.1
      have h2 : a + R • 𝔢 w₁ = x := sub_eq_zero.1 h
      rw [← h2, euclideanNorm_add_smul_sub a hR] at h1
      exact lt_irrefl _ h1
    · have h1 : euclideanNorm (y - b) < R := hx.2
      have h2 : b + R • 𝔢 w₂ = y := sub_eq_zero.1 h
      rw [← h2, euclideanNorm_add_smul_sub b hR] at h1
      exact lt_irrefl _ h1
  have hsmooth := ClassicalAnalysis.contDiffOn_integral_clm_apply (μ := μ) hW
    (contDiffOn_ckBiregularKernel a b R) hS hwi hwS (ContinuousLinearMap.id ℝ _) hU hUW
  refine hsmooth.congr fun p hp => ?_
  obtain ⟨x, y⟩ := p
  simp only [ContinuousLinearMap.id_apply]
  rw [hjemb.integral_map]
  -- the iterated Cauchy formula as an integral over the product of the spheres
  have hgc : Continuous fun w' : unitSphere (n + 1) × unitSphere (n + 1) =>
      ckBiregularKernel a b R ((x, y), j w') (w (j w')) := by
    have hwj : ∀ w', w (j w') = (R ^ n * R ^ n) • 𝔈 n (f (j w')) := fun w' =>
      indicator_of_mem (mem_range_self w') _
    have hfj : Continuous fun w' => 𝔈 n (f (j w')) :=
      hcont.comp_continuous hjc fun w' => hsub (hSΩ (mem_range_self w'))
    have hK : Continuous fun w' => ckBiregularKernel a b R ((x, y), j w') :=
      (contDiffOn_ckBiregularKernel a b R).continuousOn.comp_continuous
        (continuous_const.prodMk hjc) fun w' => hUW (x, y) hp _ (mem_range_self w')
    have hfun : (fun w' => ckBiregularKernel a b R ((x, y), j w') (w (j w'))) = fun w' =>
        ckBiregularKernel a b R ((x, y), j w') ((R ^ n * R ^ n) • 𝔈 n (f (j w'))) :=
      funext fun w' => by rw [hwj]
    rw [hfun]
    exact hK.clm_apply (hfj.const_smul (R ^ n * R ^ n))
  have hgi := hgc.integrable_of_hasCompactSupport (μ := σ.prod σ)
    (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hgi]
  rw [ckCoords_eq_ckBallFlux_ckBallFlux hΩ hf hsub hp.1 hp.2, ckBallFlux]
  refine integral_congr_ae (.of_forall fun w₂ => ?_)
  dsimp only
  set v := b + R • 𝔢 w₂ with hv
  set c := ckParavectorPoint (𝔢 w₂) * ckFundamentalSolution n (v - y) with hc
  have hu : Continuous fun w₁ : unitSphere (n + 1) => a + R • 𝔢 w₁ :=
    continuous_add_smul_unitSphere _ _
  have hE : Continuous fun w₁ : unitSphere (n + 1) =>
      𝔈 n (ckFundamentalSolution n (a + R • 𝔢 w₁ - x)) := by
    refine continuous_iff_continuousAt.2 fun w₁ => ?_
    exact (continuousAt_ckFundamentalSolution (hUW (x, y) hp _ (mem_range_self (w₂, w₁))).1).comp
      (f := fun w₁ : unitSphere (n + 1) => a + R • 𝔢 w₁ - x) (hu.sub continuous_const).continuousAt
  have hP : Continuous fun w₁ : unitSphere (n + 1) => ckParavectorCoordCLM n (𝔢 w₁) :=
    (ckParavectorCoordCLM n).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hF : Continuous fun w₁ : unitSphere (n + 1) => 𝔈 n (f (a + R • 𝔢 w₁, v)) :=
    hcont.comp_continuous (hu.prodMk continuous_const) fun w₁ =>
      hsub (hSΩ (mem_range_self (w₂, w₁)))
  have hint : Integrable (fun w₁ : unitSphere (n + 1) => R ^ n • 𝔈 n
      (ckFundamentalSolution n (a + R • 𝔢 w₁ - x) * ckParavectorPoint (𝔢 w₁) *
        f (a + R • 𝔢 w₁, v))) σ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    simp only [coords_mul, ← ckParavectorCoordCLM_apply]
    exact (continuous_cliffordMulCoord (continuous_cliffordMulCoord hE hP) hF).const_smul (R ^ n)
  have hI : 𝔈 n ((𝔈 n).symm (ckBallFlux a R (fun u => ckFundamentalSolution n (u - x))
      (fun u => f (u, v))) * ckParavectorPoint (𝔢 w₂) * ckFundamentalSolution n (v - y)) =
      ∫ w₁, (cliffordMulCoord n).flip (𝔈 n c) (R ^ n • 𝔈 n
        (ckFundamentalSolution n (a + R • 𝔢 w₁ - x) * ckParavectorPoint (𝔢 w₁) *
          f (a + R • 𝔢 w₁, v))) ∂σ := by
    rw [ContinuousLinearMap.integral_comp_comm _ hint, mul_assoc, coords_mul,
      LinearEquiv.apply_symm_apply, ContinuousLinearMap.flip_apply]
    rfl
  rw [hI, ← integral_smul]
  refine integral_congr_ae (.of_forall fun w₁ => ?_)
  beta_reduce
  show _ = ckBiregularKernel a b R ((x, y), j (w₂, w₁)) (w (j (w₂, w₁)))
  rw [show w (j (w₂, w₁)) = (R ^ n * R ^ n) • 𝔈 n (f (j (w₂, w₁))) from
    indicator_of_mem (mem_range_self _) _,
    (ckBiregularKernel a b R ((x, y), j (w₂, w₁))).map_smul]
  show _ = (R ^ n * R ^ n) • ckBiregularKernel a b R ((x, y), (a + R • 𝔢 w₁, b + R • 𝔢 w₂))
    (𝔈 n (f (a + R • 𝔢 w₁, b + R • 𝔢 w₂)))
  rw [ckBiregularKernel_apply a b hR.ne', ContinuousLinearMap.map_smul, smul_smul,
    ContinuousLinearMap.flip_apply, ← coords_mul]

/-! ## [BP84, Theorem 2.2] -/

/-- **[BP84, Theorem 2.2]** (the weak Hartogs theorem), `n ≥ 1`: a biregular function bounded on
the compact subsets of `Ω` is real-analytic in `Ω`. -/
theorem analyticOnNhd_of_isCKBiregular_of_locallyBounded (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f)
    (hb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C) :
    AnalyticOnNhd ℝ (fun p => 𝔈 n (f p)) Ω :=
  analyticOnNhd_of_isCKBiregular_of_contDiffOn hn hΩ hf
    ((contDiffOn_of_isCKBiregular_of_locallyBounded hΩ hf hb).of_le (by simp))

end CliffordAnalysis
