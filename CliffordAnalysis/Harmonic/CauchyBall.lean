/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.CauchyBox
import CliffordAnalysis.Spherical.BallDivergence

/-!
# Cauchy's theorem and formula on balls

For the ball `|y − c| < R` of `ℝ^{n+1}` (`euclideanBall`) and its sphere, with the flux
`∫_{|y − c| = R} g dσ f = R^n ∫_{S^n} g(c + Rω) ω f(c + Rω) dσ(ω)` (`ballFluxMul`):

* **Stokes' theorem** [BDS82, 9.2, p. 52], `∫_{|y − c| = R} g dσ f = ∫_{|y − c| < R} ((g D) f + g (D f))` for `f`,
  `g` of class `C¹` near the closed ball (`ballFluxMul_eq_integral`), from the divergence theorem on balls
  (`Spherical/BallDivergence.lean`) for the field `v ↦ g v f` (`mulFieldBilin`, `ballDiv_mulFieldBilin`);
  hence **Cauchy's theorem** [BDS82, 9.3, p. 52] (`ballFluxMul_eq_zero`);
* **the Cauchy–Pompeiu formula** [BDS82, 9.5, p. 53],
  `f(x) = ∫_{|y − c| = R} E(y − x) dσ_y f(y) − ∫_{|y − c| < R} E(y − x) D f(y) dy`
  (`cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub`), and **the Cauchy integral formula**
  [BDS82, 9.6, p. 54] for `f` monogenic (`ballFluxMul_fundamentalSolution_sub`), also for `f` monogenic in the
  open ball and only continuous on its closure [DSS92, II.0.2.2, Theorem 1, p. 147]
  (`ballFluxMul_fundamentalSolution_sub_of_continuousOn`), the smaller spheres tending to the boundary; for right
  monogenic `f`, `f(x) = ∫_{|y − c| = R} f(y) dσ_y E(y − x)` by reversion (`ballFluxMul_fundamentalSolution_sub_right`);
* on the annulus `R₁ < |y − c| < R₂` (`euclideanAnnulus`), Stokes' theorem
  (`ballFluxMul_sub_ballFluxMul_eq_integral`), Cauchy's theorem, the flux being the same through both
  spheres (`ballFluxMul_eq_ballFluxMul_of_annulus`), and the Cauchy integral formula
  `f(x) = ∫_{|y−c|=R₂} E(y − x) dσ_y f(y) − ∫_{|y−c|=R₁} E(y − x) dσ_y f(y)`
  (`ballFluxMul_sub_ballFluxMul_fundamentalSolution_sub`);
* outside a ball [BDS82, 9.8, p. 55], `f(x) = A − ∫_{|y−c|=R} E(y − x) dσ_y f(y)` for `f` monogenic on
  `|y − c| ≥ R` with limit `A` at infinity (`cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto`): the
  annulus formula, and the flux of `f − A` through the large spheres tending to `0`;
* **the residue theorem** [BDS82, 12.4.3, p. 101]: around finitely many isolated singular points `a_j` in a
  ball, `∫_{|y−c|=R} g dσ f = ∑_j ∫_{|y−a_j|=r_j} g dσ f` (`ballFluxMul_eq_sum_ballFluxMul`), through a smooth
  radial cutoff vanishing near the `a_j` (`ballCutoff`);
* **Morera's theorem with spheres** [BDS82, 10.4, p. 63]: a continuous function with vanishing flux through every
  small sphere is monogenic (`smoothMonogenicOnNhd_of_ballFluxMul_eq_zero`,
  `smoothMonogenicOnNhd_iff_ballFluxMul_eq_zero`), the flux of a mollification being the mollified fluxes
  (`ballFluxMul_one_convolution`) and a function with vanishing integrals over all small balls vanishing
  (`eqOn_zero_of_setIntegral_euclideanBall_eq_zero`); hence harmonic functions by the fluxes of `D f`
  [BDS82, 10.5, p. 64] (`harmonicOnNhd_iff_ballFluxMul_smoothDirac_eq_zero`); by reversion, for right monogenic
  functions (`smoothRightMonogenicOnNhd_of_ballFluxMul_eq_zero`); under its hypotheses, Cauchy's theorem with right
  monogenic weights [BDS82, 10.2, p. 60] and the Cauchy integral formula [BDS82, 10.3, pp. 62–63]
  (`ballFluxMul_eq_zero_of_ballFluxMul_eq_zero`, `ballFluxMul_fundamentalSolution_sub_of_ballFluxMul_eq_zero`);
* **the derivatives** [BDS82, 12.1.2 (ii), p. 85],
  `∂ᵥ f(x) = σ(S^{n−1})⁻¹ ∫_{|y−c|=R} (∂ᵥ K)(y − x) dσ_y f(y)` for `f` monogenic in the open ball and continuous on
  its closure (`fderiv_cliffordCoordinates_eq_ballFluxMul`), differentiating under the integral
  (`hasFDerivAt_ballFluxMul_cauchyKernel_sub`);
* **the Cauchy integral formula on a ball with holes** [BDS82, 9.6, p. 54],
  `f(x) = ∫_{|y−c|=R} E(y − x) dσ_y f(y) − ∑_j ∫_{|y−a_j|=r_j} E(y − x) dσ_y f(y)`
  (`ballFluxMul_sub_sum_ballFluxMul_fundamentalSolution_sub`), by the residue theorem with `x` as one more point;
  and outside the closed ball the Cauchy–Pompeiu expression vanishes [BDS82, 9.5, p. 53]
  (`ballFluxMul_fundamentalSolution_sub_of_notMem`);
* **the Cauchy integral** `x ↦ ∫_{|y−c|=R} E(y − x) dσ_y f(y)` of continuous data is monogenic off the sphere
  (`smoothMonogenicOnNhd_ballFluxMul_fundamentalSolution`), by Morera's theorem with spheres and Fubini, and
  vanishes at infinity (`tendsto_ballFluxMul_fundamentalSolution_cocompact`);
* the representation formulas through the fundamental solution, `f = E ⋆ D f` and the Teodorescu transform, are in
  `Harmonic/CauchyTransform.lean`.

The argument is that of `Harmonic/CauchyBox.lean`, for any open set with compact closure on which
Stokes' theorem holds (`cauchyPompeiu_of_stokes`, stated there): Stokes' theorem with the regularized kernel, whose
right Dirac derivative is an approximate identity, and `ε → 0`; the flux is continuous in `ε`
because the spheres miss `x` (`continuous_ballFluxMul_regularizedCauchyKernel`).

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ιv" i => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)

/-- The Clifford vector `ι v`, in coordinates, as a continuous linear map of `v ∈ ℝⁿ`. -/
def cliffordVectorCoord (n : ℕ) : EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n : _ →ₗ[ℝ] _) ∘ₗ CliffordAlgebra.ι (euclideanQuadraticForm n))

theorem cliffordVectorCoord_apply (v : EuclideanPoint n) :
    cliffordVectorCoord n v =
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) v) := rfl

/-- The flux `∫_{|y − c| = R} g dσ f = R^n ∫_{S^n} g(c + Rω) ω f(c + Rω) dσ(ω)` of the pair `g`, `f`
through the sphere of centre `c` and radius `R` in `ℝ^{n+1}`, in coordinates. -/
def ballFluxMul (c : EuclideanPoint (n + 1)) (R : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  ∫ u, R ^ n • cliffordCoordinates
    (fun y => g y * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) * f y)
    (c + R • 𝔢 u) ∂sphereMeasure (n + 1)

/-- The bilinear map `(G, F) ↦ (v ↦ G v F)`, Clifford products in coordinates, `v ∈ ℝ^{n+1}`. -/
def mulFieldBilin (n : ℕ) : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
    EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1)) :=
  (((ContinuousLinearMap.compL ℝ _ _ _).comp (cliffordMulCoord (n + 1)).flip).flip).comp
    (((ContinuousLinearMap.compL ℝ _ _ _).flip
      ((cliffordVectorCoord (n + 1)).comp (euclideanSpaceEquiv (n + 1)).toContinuousLinearMap)).comp
        (cliffordMulCoord (n + 1)))

theorem mulFieldBilin_apply (G F : EuclideanCliffordCoordinates (n + 1))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    mulFieldBilin n G F v = 𝕄 (𝕄 G (cliffordVectorCoord (n + 1) (𝔢 v))) F := by
  simp [mulFieldBilin]

attribute [irreducible] mulFieldBilin

/-- The divergence of `y ↦ g(y) (·) f(y)` is `(g D) f + g (D f)`. -/
theorem ballDiv_mulFieldBilin {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hg : DifferentiableAt ℝ (cliffordCoordinates g) (𝔢 y))
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (𝔢 y)) :
    ballDiv (fun y => mulFieldBilin n (cliffordCoordinates g (𝔢 y)) (cliffordCoordinates f (𝔢 y))) y =
      cliffordCoordinates (fun x => smoothRightDirac g x * f x + g x * smoothDirac f x) (𝔢 y) := by
  have he : HasFDerivAt (fun y => 𝔢 y) (𝔢).toContinuousLinearMap y :=
    (𝔢).toContinuousLinearMap.hasFDerivAt
  have hG := hg.hasFDerivAt.comp y he
  have hF := hf.hasFDerivAt.comp y he
  have h : HasFDerivAt (fun y => mulFieldBilin n (cliffordCoordinates g (𝔢 y))
      (cliffordCoordinates f (𝔢 y))) _ y := (mulFieldBilin n).hasFDerivAt_of_bilinear hG hF
  rw [ballDiv, h.fderiv]
  have h1 : ∀ i, fderiv ℝ (cliffordCoordinates f) (𝔢 y) (Pi.single i 1) =
      𝔈 (smoothPartial i f (𝔢 y)) := fun i => by
    rw [← standardBasisVector, ← cliffordCoordinates_smoothPartial_apply i f _ hf,
      cliffordCoordinates_apply]
  have h2 : ∀ i, fderiv ℝ (cliffordCoordinates g) (𝔢 y) (Pi.single i 1) =
      𝔈 (smoothPartial i g (𝔢 y)) := fun i => by
    rw [← standardBasisVector, ← cliffordCoordinates_smoothPartial_apply i g _ hg,
      cliffordCoordinates_apply]
  simp only [add_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, mulFieldBilin_apply,
    ContinuousLinearEquiv.coe_coe, euclideanSpaceEquiv_single, h1, h2, cliffordVectorCoord_apply]
  simp only [cliffordCoordinates_apply, cliffordMulCoord_apply, ← map_add, ← map_sum]
  congr 1
  simp only [smoothRightDirac, smoothDirac, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib, mul_assoc, standardBasisVector]
  exact add_comm _ _

/-- The closed Euclidean ball `|x − c| ≤ R`. -/
def euclideanClosedBall (c : EuclideanPoint n) (R : ℝ) : Set (EuclideanPoint n) :=
  {x | euclideanNorm (x - c) ≤ R}

theorem mem_euclideanBall_iff {c : EuclideanPoint n} {R : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    euclideanSpaceEquiv n y ∈ euclideanBall c R ↔ y ∈ ball ((euclideanSpaceEquiv n).symm c) R := by
  change euclideanNorm _ < R ↔ _
  rw [mem_ball, dist_eq_norm, ← norm_euclideanSpaceEquiv_symm, map_sub,
    ContinuousLinearEquiv.symm_apply_apply]

theorem mem_euclideanClosedBall_iff {c : EuclideanPoint n} {R : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    euclideanSpaceEquiv n y ∈ euclideanClosedBall c R ↔
      y ∈ closedBall ((euclideanSpaceEquiv n).symm c) R := by
  change euclideanNorm _ ≤ R ↔ _
  rw [mem_closedBall, dist_eq_norm, ← norm_euclideanSpaceEquiv_symm, map_sub,
    ContinuousLinearEquiv.symm_apply_apply]

/-- The field `v ↦ g v f` of the Stokes formulas, in the coordinates of `EuclideanSpace`, is `C¹`
where `f` and `g` are. -/
theorem contDiffOn_mulFieldBilin_comp
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    ContDiffOn ℝ 1 (fun y => mulFieldBilin n (cliffordCoordinates g (𝔢 y))
      (cliffordCoordinates f (𝔢 y))) (𝔢 ⁻¹' U) := by
  have hmaps : MapsTo (fun y => 𝔢 y) (𝔢 ⁻¹' U) U := fun y hy => hy
  have hG' : ContDiffOn ℝ 1 (fun y => cliffordCoordinates g (𝔢 y)) (𝔢 ⁻¹' U) :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates g) U from hg).comp (𝔢).contDiff.contDiffOn hmaps
  have hF' : ContDiffOn ℝ 1 (fun y => cliffordCoordinates f (𝔢 y)) (𝔢 ⁻¹' U) :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).comp (𝔢).contDiff.contDiffOn hmaps
  exact (mulFieldBilin n).isBoundedBilinearMap.contDiff.comp_contDiffOn (hG'.prodMk hF')

/-- **Stokes' theorem on a ball** for `g dσ f`: `∫_{|y − c| = R} g dσ f = ∫_{|y − c| < R} ((g D) f + g (D f))`
for `f`, `g` of class `C¹` near the closed ball. -/
theorem ballFluxMul_eq_integral {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) :
    ballFluxMul c R g f = ∫ x in euclideanBall c R,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  have hG : ContDiffOn ℝ 1 (cliffordCoordinates g) U := hg
  have hF : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hΦ := contDiffOn_mulFieldBilin_comp hg hf
  have hball : closedBall ((𝔢).symm c) R ⊆ 𝔢 ⁻¹' U := fun y hy =>
    hsub (mem_euclideanClosedBall_iff.2 hy)
  have h := integral_ball_ballDiv_center (Nat.succ_pos n) hU' hΦ ((𝔢).symm c) hR hball
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ (cliffordCoordinates f) x ∧
      DifferentiableAt ℝ (cliffordCoordinates g) x := fun x hx =>
    ⟨(hF.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero,
      (hG.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero⟩
  obtain ⟨S, hS⟩ : ∃ S : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      S = cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) :=
    ⟨_, rfl⟩
  rw [← hS]
  have hdiv : ∀ y ∈ ball ((𝔢).symm c) R, ballDiv (fun y => mulFieldBilin n
      (cliffordCoordinates g (𝔢 y)) (cliffordCoordinates f (𝔢 y))) y = S (𝔢 y) := fun y hy => by
    rw [hS]
    exact ballDiv_mulFieldBilin (hdiff _ (hball (ball_subset_closedBall hy))).2
      (hdiff _ (hball (ball_subset_closedBall hy))).1
  rw [setIntegral_congr_fun measurableSet_ball hdiv] at h
  have hvol : ∫ y in ball ((𝔢).symm c) R, S (𝔢 y) = ∫ x in euclideanBall c R, S x := by
    rw [← integral_indicator measurableSet_ball,
      ← integral_indicator (measurableSet_euclideanBall c R), ← integral_euclideanSpaceEquiv]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    by_cases hy : y ∈ ball ((𝔢).symm c) R
    · rw [indicator_of_mem hy, indicator_of_mem (mem_euclideanBall_iff.2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy (mem_euclideanBall_iff.1 h))]
  rw [← hvol, h, sphereFlux, ballFluxMul, Nat.succ_sub_one]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mulFieldBilin_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    cliffordCoordinates_apply, cliffordVectorCoord_apply, cliffordMulCoord_apply]

theorem euclideanBall_subset_euclideanClosedBall (c : EuclideanPoint n) (R : ℝ) :
    euclideanBall c R ⊆ euclideanClosedBall c R := fun _ hx => show euclideanNorm _ ≤ R from le_of_lt hx

theorem isCompact_euclideanClosedBall (c : EuclideanPoint n) (R : ℝ) :
    IsCompact (euclideanClosedBall c R) := by
  have h : euclideanClosedBall c R =
      euclideanSpaceEquiv n '' closedBall ((euclideanSpaceEquiv n).symm c) R := by
    ext x
    constructor
    · intro hx
      refine ⟨(euclideanSpaceEquiv n).symm x, mem_euclideanClosedBall_iff.1 ?_, by simp⟩
      simpa using hx
    · rintro ⟨y, hy, rfl⟩
      exact mem_euclideanClosedBall_iff.2 hy
  rw [h]
  exact (isCompact_closedBall _ _).image (euclideanSpaceEquiv n).continuous

theorem isOpen_euclideanBall (c : EuclideanPoint n) (R : ℝ) : IsOpen (euclideanBall c R) :=
  isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- **Cauchy's theorem on a ball**: `∫_{|y − c| = R} g dσ f = 0` for `g` right and `f` left monogenic,
of class `C¹` near the closed ball. -/
theorem ballFluxMul_eq_zero {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) (hDg : EqOn (smoothRightDirac g) 0 U)
    (hDf : EqOn (smoothDirac f) 0 U) :
    ballFluxMul c R g f = 0 := by
  rw [ballFluxMul_eq_integral hR hU hsub hg hf,
    setIntegral_congr_fun (g := fun _ => 0) (measurableSet_euclideanBall c R) fun x hx => by
      have hx' := hsub (euclideanBall_subset_euclideanClosedBall c R hx)
      simp [cliffordCoordinates_apply, hDg hx', hDf hx']]
  simp

/-- The points `c + Rω` of the sphere miss every `x` off it. -/
theorem sphere_point_sub_ne_zero {c x : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 ≤ R)
    (hx : euclideanNorm (x - c) ≠ R) (u : unitSphere (n + 1)) : c + R • 𝔢 u - x ≠ 0 := by
  intro h
  have h1 : euclideanNorm (c + R • 𝔢 u - c) = R := by
    rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR]
  rw [sub_eq_zero.1 h] at h1
  exact hx h1

/-- The flux through the sphere of the regularized kernel is continuous in `ε`, `ε = 0` included. -/
theorem continuous_ballFluxMul_regularizedCauchyKernel {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 ≤ R) (hx : euclideanNorm (x - c) ≠ R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R}) :
    Continuous fun ε => ballFluxMul c R (fun y => regularizedCauchyKernel (n + 1) ε (y - x)) f := by
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hpB : ∀ u : unitSphere (n + 1), c + R • 𝔢 u ∈ {y | euclideanNorm (y - c) = R} := fun u =>
    show euclideanNorm _ = R by rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR]
  have hN : Continuous fun z : EuclideanPoint (n + 1) => euclideanNormSq z := by
    simp only [euclideanNormSq]; fun_prop
  have hK : Continuous fun q : ℝ × unitSphere (n + 1) =>
      𝔈 (regularizedCauchyKernel (n + 1) q.1 (c + R • 𝔢 q.2 - x)) := by
    have hz : Continuous fun q : ℝ × unitSphere (n + 1) => c + R • 𝔢 q.2 - x := by fun_prop
    have hpos : ∀ q : ℝ × unitSphere (n + 1),
        euclideanNormSq (c + R • 𝔢 q.2 - x) + q.1 ^ 2 ≠ 0 := fun q =>
      (add_pos_of_pos_of_nonneg (lt_of_le_of_ne (euclideanNormSq_nonneg _)
        (euclideanNormSq_ne_zero (sphere_point_sub_ne_zero hR hx q.2)).symm) (sq_nonneg _)).ne'
    have : (fun q : ℝ × unitSphere (n + 1) =>
        𝔈 (regularizedCauchyKernel (n + 1) q.1 (c + R • 𝔢 q.2 - x))) = fun q =>
        (euclideanNormSq (c + R • 𝔢 q.2 - x) + q.1 ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) •
          cliffordVectorCoord (n + 1) (c + R • 𝔢 q.2 - x) := by
      funext q; rw [regularizedCauchyKernel_eq_smul, map_smul]; rfl
    rw [this]
    exact (((hN.comp hz).add (continuous_fst.pow 2)).rpow_const fun q => Or.inl (hpos q)).smul
      ((cliffordVectorCoord (n + 1)).continuous.comp hz)
  unfold ballFluxMul
  refine continuousOn_univ.1 (continuousOn_sphereIntegral isOpen_univ ?_)
  have heq : (fun q : ℝ × unitSphere (n + 1) => R ^ n • cliffordCoordinates
      (fun y => regularizedCauchyKernel (n + 1) q.1 (y - x) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 q.2) * f y) (c + R • 𝔢 q.2)) =
      fun q => R ^ n • 𝕄 (𝕄 (𝔈 (regularizedCauchyKernel (n + 1) q.1 (c + R • 𝔢 q.2 - x)))
        (cliffordVectorCoord (n + 1) (𝔢 q.2))) (cliffordCoordinates f (c + R • 𝔢 q.2)) := by
    funext q
    simp only [cliffordCoordinates_apply, cliffordVectorCoord_apply, cliffordMulCoord_apply]
  rw [heq]
  have hv : Continuous fun q : ℝ × unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 q.2) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp
      (continuous_subtype_val.comp continuous_snd))
  have hF : Continuous fun q : ℝ × unitSphere (n + 1) => cliffordCoordinates f (c + R • 𝔢 q.2) :=
    hf.comp_continuous (hp.comp continuous_snd) fun q => hpB q.2
  have hc : Continuous fun q : ℝ × unitSphere (n + 1) =>
      𝕄 (𝕄 (𝔈 (regularizedCauchyKernel (n + 1) q.1 (c + R • 𝔢 q.2 - x)))
        (cliffordVectorCoord (n + 1) (𝔢 q.2))) (cliffordCoordinates f (c + R • 𝔢 q.2)) := by
    have h1 : Continuous fun q : ℝ × unitSphere (n + 1) =>
        𝕄 (𝔈 (regularizedCauchyKernel (n + 1) q.1 (c + R • 𝔢 q.2 - x))) :=
      (𝕄).continuous.comp hK
    have h2 : Continuous fun q : ℝ × unitSphere (n + 1) =>
        𝕄 (𝔈 (regularizedCauchyKernel (n + 1) q.1 (c + R • 𝔢 q.2 - x)))
          (cliffordVectorCoord (n + 1) (𝔢 q.2)) := h1.clm_apply hv
    have h3 : Continuous fun q : ℝ × unitSphere (n + 1) =>
        𝕄 (𝕄 (𝔈 (regularizedCauchyKernel (n + 1) q.1 (c + R • 𝔢 q.2 - x)))
          (cliffordVectorCoord (n + 1) (𝔢 q.2))) := (𝕄).continuous.comp h2
    exact h3.clm_apply hF
  exact (hc.const_smul (R ^ n)).continuousOn

/-- The Cauchy–Pompeiu formula on a ball, unnormalized: `∫_{|y − c| = R} K(y − x) dσ_y f(y) =
−σ(S^n) f(x) + ∫_{|y − c| < R} K(y − x) D f(y) dy`, `K(z) = z/|z|^{n+1}`, for `x` inside the ball and `f` of
class `C¹` near the closed ball. -/
theorem ballFluxMul_cauchyKernel_sub_eq {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    ballFluxMul c R (fun y => cauchyKernel (n + 1) (y - x)) f =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) +
        ∫ y in euclideanBall c R,
          cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hR : 0 < R := lt_of_le_of_lt (euclideanNorm_nonneg _) hx
  exact cauchyPompeiu_of_stokes (isOpen_euclideanBall c R) (isCompact_euclideanClosedBall c R)
    (euclideanBall_subset_euclideanClosedBall c R) hU hsub hx hf (fun g => ballFluxMul c R g f)
    (fun g hg => ballFluxMul_eq_integral hR hU hsub hg hf)
    (continuous_ballFluxMul_regularizedCauchyKernel hR.le (ne_of_lt hx)
      ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn.mono fun y hy =>
        hsub (show euclideanNorm _ ≤ R from le_of_eq hy)))

/-- The flux `∫_{|y − c| = R} g dσ f` is real linear in `g`. -/
theorem ballFluxMul_smul_left (c : EuclideanPoint (n + 1)) (R r : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul c R (fun y => r • g y) f = r • ballFluxMul c R g f := by
  simp only [ballFluxMul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, smul_mul_assoc, map_smul, smul_comm r]

/-- **The Cauchy–Pompeiu formula on a ball** [BDS82, 9.5, p. 53]:
`f(x) = ∫_{|y − c| = R} E(y − x) dσ_y f(y) − ∫_{|y − c| < R} E(y − x) D f(y) dy` for `x` inside the ball and
`f` of class `C¹` near the closed ball, `E = −x/(σ(S^n) |x|^{n+1})` the fundamental solution. -/
theorem cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub {c x : EuclideanPoint (n + 1)}
    {R : ℝ} (hx : x ∈ euclideanBall c R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hf : CliffordContDiffOn 1 f U) :
    cliffordCoordinates f x = ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in euclideanBall c R,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y := by
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have h : (fun y => fundamentalSolution (n + 1) (y - x)) =
      fun y => (-σ⁻¹) • cauchyKernel (n + 1) (y - x) := by
    funext y; rfl
  have hint : ∫ y in euclideanBall c R,
      cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y =
      (-σ⁻¹) • ∫ y in euclideanBall c R,
        cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [cliffordCoordinates_apply, fundamentalSolution, σ]
  rw [hint, h, ballFluxMul_smul_left, ballFluxMul_cauchyKernel_sub_eq hx hU hsub hf, smul_add,
    smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, add_sub_cancel_right]

/-- **The Cauchy integral formula on a ball** [BDS82, 9.6, p. 54]: `f(x) = ∫_{|y − c| = R} E(y − x) dσ_y f(y)`
for `x` inside the ball and `f` monogenic of class `C¹` near the closed ball. -/
theorem ballFluxMul_fundamentalSolution_sub {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) :
    ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x := by
  rw [cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub hx hU hsub hf,
    setIntegral_congr_fun (measurableSet_euclideanBall c R) (g := fun _ => 0) fun y hy => by
      simp [cliffordCoordinates_apply, hD (hsub (euclideanBall_subset_euclideanClosedBall c R hy))]]
  simp

/-! ## Annuli -/

/-- The open annulus `R₁ < |x − c| < R₂`. -/
def euclideanAnnulus (c : EuclideanPoint n) (R₁ R₂ : ℝ) : Set (EuclideanPoint n) :=
  {x | R₁ < euclideanNorm (x - c) ∧ euclideanNorm (x - c) < R₂}

/-- The closed annulus `R₁ ≤ |x − c| ≤ R₂`. -/
def euclideanClosedAnnulus (c : EuclideanPoint n) (R₁ R₂ : ℝ) : Set (EuclideanPoint n) :=
  {x | R₁ ≤ euclideanNorm (x - c) ∧ euclideanNorm (x - c) ≤ R₂}

theorem euclideanNorm_euclideanSpaceEquiv_sub (c : EuclideanPoint n) (y : EuclideanSpace ℝ (Fin n)) :
    euclideanNorm (euclideanSpaceEquiv n y - c) = ‖y - (euclideanSpaceEquiv n).symm c‖ := by
  rw [← norm_euclideanSpaceEquiv_symm, map_sub, ContinuousLinearEquiv.symm_apply_apply]

theorem isOpen_euclideanAnnulus (c : EuclideanPoint n) (R₁ R₂ : ℝ) :
    IsOpen (euclideanAnnulus c R₁ R₂) := by
  have h : Continuous fun x : EuclideanPoint n => euclideanNorm (x - c) :=
    continuous_euclideanNorm.comp (continuous_id.sub continuous_const)
  exact (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

theorem isCompact_euclideanClosedAnnulus (c : EuclideanPoint n) (R₁ R₂ : ℝ) :
    IsCompact (euclideanClosedAnnulus c R₁ R₂) := by
  have h : Continuous fun x : EuclideanPoint n => euclideanNorm (x - c) :=
    continuous_euclideanNorm.comp (continuous_id.sub continuous_const)
  refine (isCompact_euclideanClosedBall c R₂).of_isClosed_subset
    ((isClosed_le continuous_const h).inter (isClosed_le h continuous_const)) fun x hx => hx.2

theorem euclideanAnnulus_subset (c : EuclideanPoint n) (R₁ R₂ : ℝ) :
    euclideanAnnulus c R₁ R₂ ⊆ euclideanClosedAnnulus c R₁ R₂ := fun _ hx => ⟨hx.1.le, hx.2.le⟩

/-- The flux through a sphere is the `sphereFlux` of the field `v ↦ g v f`. -/
theorem ballFluxMul_eq_sphereFlux (c : EuclideanPoint (n + 1)) (R : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul c R g f = sphereFlux (fun y => mulFieldBilin n
      (cliffordCoordinates g (𝔢 ((𝔢).symm c + y))) (cliffordCoordinates f (𝔢 ((𝔢).symm c + y)))) R := by
  rw [sphereFlux, ballFluxMul, Nat.succ_sub_one]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mulFieldBilin_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    cliffordCoordinates_apply, cliffordVectorCoord_apply, cliffordMulCoord_apply]

/-- **Stokes' theorem on an annulus** for `g dσ f`: `∫_{|y−c|=R₂} g dσ f − ∫_{|y−c|=R₁} g dσ f =
∫_{R₁<|y−c|<R₂} ((g D) f + g (D f))` for `f`, `g` of class `C¹` near the closed annulus, `0 < R₁ < R₂`. -/
theorem ballFluxMul_sub_ballFluxMul_eq_integral {c : EuclideanPoint (n + 1)} {R₁ R₂ : ℝ}
    (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) :
    ballFluxMul c R₂ g f - ballFluxMul c R₁ g f = ∫ x in euclideanAnnulus c R₁ R₂,
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  have hG : ContDiffOn ℝ 1 (cliffordCoordinates g) U := hg
  have hF : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hΦ := contDiffOn_mulFieldBilin_comp hg hf
  have hann : ∀ y, ‖y - (𝔢).symm c‖ ∈ Icc R₁ R₂ → y ∈ 𝔢 ⁻¹' U := fun y hy =>
    hsub (by show R₁ ≤ _ ∧ _ ≤ R₂; rw [euclideanNorm_euclideanSpaceEquiv_sub]; exact hy)
  have h := integral_annulus_ballDiv_center (Nat.succ_pos n) hU' hΦ ((𝔢).symm c) h1 h12 hann
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ (cliffordCoordinates f) x ∧
      DifferentiableAt ℝ (cliffordCoordinates g) x := fun x hx =>
    ⟨(hF.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero,
      (hG.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero⟩
  obtain ⟨S, hS⟩ : ∃ S : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
      S = cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) :=
    ⟨_, rfl⟩
  rw [← hS]
  set A' := {x : EuclideanSpace ℝ (Fin (n + 1)) | R₁ < ‖x - (𝔢).symm c‖ ∧ ‖x - (𝔢).symm c‖ < R₂}
  have hA'm : MeasurableSet A' :=
    (measurableSet_lt measurable_const (measurable_norm.comp (measurable_id.sub measurable_const))).inter
      (measurableSet_lt (measurable_norm.comp (measurable_id.sub measurable_const)) measurable_const)
  have hmemA : ∀ y, y ∈ A' ↔ 𝔢 y ∈ euclideanAnnulus c R₁ R₂ := fun y => by
    show _ ↔ _ < euclideanNorm _ ∧ euclideanNorm _ < _
    rw [euclideanNorm_euclideanSpaceEquiv_sub]; rfl
  have hdiv : ∀ y ∈ A', ballDiv (fun y => mulFieldBilin n
      (cliffordCoordinates g (𝔢 y)) (cliffordCoordinates f (𝔢 y))) y = S (𝔢 y) := fun y hy => by
    have hyU : 𝔢 y ∈ U := hsub (euclideanAnnulus_subset c R₁ R₂ ((hmemA y).1 hy))
    rw [hS]
    exact ballDiv_mulFieldBilin (hdiff _ hyU).2 (hdiff _ hyU).1
  rw [setIntegral_congr_fun hA'm hdiv] at h
  have hvol : ∫ y in A', S (𝔢 y) = ∫ x in euclideanAnnulus c R₁ R₂, S x := by
    rw [← integral_indicator hA'm,
      ← integral_indicator (isOpen_euclideanAnnulus c R₁ R₂).measurableSet,
      ← integral_euclideanSpaceEquiv]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    by_cases hy : y ∈ A'
    · rw [indicator_of_mem hy, indicator_of_mem ((hmemA y).1 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (fun h => hy ((hmemA y).2 h))]
  rw [← hvol, h, ballFluxMul_eq_sphereFlux, ballFluxMul_eq_sphereFlux]

/-- **Cauchy's theorem on an annulus**: `∫_{|y−c|=R₂} g dσ f = ∫_{|y−c|=R₁} g dσ f` for `g` right and `f`
left monogenic of class `C¹` near the closed annulus. -/
theorem ballFluxMul_eq_ballFluxMul_of_annulus {c : EuclideanPoint (n + 1)} {R₁ R₂ : ℝ}
    (h1 : 0 < R₁) (h12 : R₁ < R₂)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) (hDg : EqOn (smoothRightDirac g) 0 U)
    (hDf : EqOn (smoothDirac f) 0 U) :
    ballFluxMul c R₂ g f = ballFluxMul c R₁ g f := by
  rw [← sub_eq_zero, ballFluxMul_sub_ballFluxMul_eq_integral h1 h12 hU hsub hg hf,
    setIntegral_congr_fun (g := fun _ => 0) (isOpen_euclideanAnnulus c R₁ R₂).measurableSet
      fun x hx => by
        have hx' := hsub (euclideanAnnulus_subset c R₁ R₂ hx)
        simp [cliffordCoordinates_apply, hDg hx', hDf hx']]
  simp

/-- **The Cauchy integral formula on an annulus** [BDS82, 9.6, p. 54]:
`f(x) = ∫_{|y−c|=R₂} E(y − x) dσ_y f(y) − ∫_{|y−c|=R₁} E(y − x) dσ_y f(y)` for `x` in the annulus
`R₁ < |x − c| < R₂` and `f` monogenic of class `C¹` near the closed annulus. -/
theorem ballFluxMul_sub_ballFluxMul_fundamentalSolution_sub {c x : EuclideanPoint (n + 1)}
    {R₁ R₂ : ℝ} (h1 : 0 < R₁) (hx : x ∈ euclideanAnnulus c R₁ R₂)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedAnnulus c R₁ R₂ ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) :
    ballFluxMul c R₂ (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ballFluxMul c R₁ (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x := by
  have h12 : R₁ < R₂ := hx.1.trans hx.2
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  have hsph : ∀ R, R = R₁ ∨ R = R₂ → {y | euclideanNorm (y - c) = R} ⊆ U := fun R hR y hy => by
    refine hsub ?_
    show R₁ ≤ _ ∧ _ ≤ R₂
    rw [show euclideanNorm (y - c) = R from hy]
    rcases hR with rfl | rfl
    · exact ⟨le_rfl, h12.le⟩
    · exact ⟨h12.le, le_rfl⟩
  have hP := cauchyPompeiu_of_stokes (isOpen_euclideanAnnulus c R₁ R₂)
    (isCompact_euclideanClosedAnnulus c R₁ R₂) (euclideanAnnulus_subset c R₁ R₂) hU hsub hx hf
    (fun g => ballFluxMul c R₂ g f - ballFluxMul c R₁ g f)
    (fun g hg => ballFluxMul_sub_ballFluxMul_eq_integral h1 h12 hU hsub hg hf)
    ((continuous_ballFluxMul_regularizedCauchyKernel (h1.trans h12).le (ne_of_lt hx.2)
      (hfc.mono (hsph R₂ (Or.inr rfl)))).sub
      (continuous_ballFluxMul_regularizedCauchyKernel h1.le (ne_of_gt hx.1)
        (hfc.mono (hsph R₁ (Or.inl rfl)))))
  have h0 : ∫ y in euclideanAnnulus c R₁ R₂,
      cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y = 0 := by
    rw [setIntegral_congr_fun (g := fun _ => 0) (isOpen_euclideanAnnulus c R₁ R₂).measurableSet
      fun y hy => by
        simp [cliffordCoordinates_apply, hD (hsub (euclideanAnnulus_subset c R₁ R₂ hy))]]
    simp
  rw [h0, add_zero] at hP
  have h : (fun y => fundamentalSolution (n + 1) (y - x)) =
      fun y => (-σ⁻¹) • cauchyKernel (n + 1) (y - x) := by
    funext y; rfl
  rw [h, ballFluxMul_smul_left, ballFluxMul_smul_left, ← smul_sub, hP, smul_neg, neg_smul, neg_neg,
    smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]

/-! ## Outside a ball -/

theorem ballFluxMul_integrand_eq (c : EuclideanPoint (n + 1)) (R : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (u : unitSphere (n + 1)) :
    R ^ n • cliffordCoordinates (fun y => g y * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) *
      f y) (c + R • 𝔢 u) = R ^ n • 𝕄 (𝕄 (cliffordCoordinates g (c + R • 𝔢 u))
        (cliffordVectorCoord (n + 1) (𝔢 u))) (cliffordCoordinates f (c + R • 𝔢 u)) := by
  simp only [cliffordCoordinates_apply, cliffordVectorCoord_apply, cliffordMulCoord_apply]

theorem continuous_ballFluxMul_integrand {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 ≤ R)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ContinuousOn (cliffordCoordinates g) {y | euclideanNorm (y - c) = R})
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R}) :
    Continuous fun u : unitSphere (n + 1) => R ^ n • cliffordCoordinates
      (fun y => g y * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) * f y) (c + R • 𝔢 u) := by
  simp only [ballFluxMul_integrand_eq]
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hpS : ∀ u : unitSphere (n + 1), c + R • 𝔢 u ∈ {y | euclideanNorm (y - c) = R} := fun u =>
    show euclideanNorm _ = R by rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR]
  have hG := hg.comp_continuous hp hpS
  have hF := hf.comp_continuous hp hpS
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have h1 : Continuous fun u : unitSphere (n + 1) => 𝕄 (cliffordCoordinates g (c + R • 𝔢 u)) :=
    (𝕄).continuous.comp hG
  have h2 : Continuous fun u : unitSphere (n + 1) =>
      𝕄 (cliffordCoordinates g (c + R • 𝔢 u)) (cliffordVectorCoord (n + 1) (𝔢 u)) := h1.clm_apply hv
  have h3 : Continuous fun u : unitSphere (n + 1) =>
      𝕄 (𝕄 (cliffordCoordinates g (c + R • 𝔢 u)) (cliffordVectorCoord (n + 1) (𝔢 u))) :=
    (𝕄).continuous.comp h2
  exact (h3.clm_apply hF).const_smul (R ^ n)

/-- The flux is additive in `f`, for data continuous on the sphere. -/
theorem ballFluxMul_sub_right {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 ≤ R)
    {g f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ContinuousOn (cliffordCoordinates g) {y | euclideanNorm (y - c) = R})
    (hf₁ : ContinuousOn (cliffordCoordinates f₁) {y | euclideanNorm (y - c) = R})
    (hf₂ : ContinuousOn (cliffordCoordinates f₂) {y | euclideanNorm (y - c) = R}) :
    ballFluxMul c R g (fun y => f₁ y - f₂ y) = ballFluxMul c R g f₁ - ballFluxMul c R g f₂ := by
  unfold ballFluxMul
  rw [← integral_sub (integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR hg hf₁))
    (integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR hg hf₂))]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, mul_sub, map_sub, smul_sub]

/-- `‖∫_{|y−c|=R} g dσ f‖ ≤ R^n σ(S^n) M` for a bound `M` of the integrand. -/
theorem norm_ballFluxMul_le {c : EuclideanPoint (n + 1)} {R : ℝ}
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {M : ℝ}
    (hM : ∀ u : unitSphere (n + 1), ‖𝕄 (𝕄 (cliffordCoordinates g (c + R • 𝔢 u))
      (cliffordVectorCoord (n + 1) (𝔢 u))) (cliffordCoordinates f (c + R • 𝔢 u))‖ ≤ M) :
    ‖ballFluxMul c R g f‖ ≤ ‖R ^ n‖ * M * (sphereMeasure (n + 1)).real univ := by
  unfold ballFluxMul
  simp only [ballFluxMul_integrand_eq]
  refine (norm_integral_le_of_norm_le_const (C := ‖R ^ n‖ * M)
    (Eventually.of_forall fun u => ?_)).trans (le_of_eq ?_)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM u) (norm_nonneg _)
  · rw [mul_comm, measureReal_def]

theorem euclideanNorm_add_le' (a b : EuclideanPoint n) :
    euclideanNorm (a + b) ≤ euclideanNorm a + euclideanNorm b := by
  rw [← norm_euclideanSpaceEquiv_symm, ← norm_euclideanSpaceEquiv_symm, ← norm_euclideanSpaceEquiv_symm,
    map_add]
  exact norm_add_le _ _

theorem norm_le_euclideanNorm (z : EuclideanPoint n) : ‖z‖ ≤ euclideanNorm z := by
  rw [euclideanNorm, ← Real.sqrt_sq (norm_nonneg z)]
  exact Real.sqrt_le_sqrt (sq_norm_le_euclideanNormSq _)

/-- **The flux through large spheres of a function vanishing at infinity vanishes**: for `f → 0` at infinity,
`∫_{|y−c|=ρ} E(y − x) dσ_y f(y) → 0` as `ρ → ∞`, the kernel being `O(ρ^{−n})` on spheres of area `O(ρⁿ)`. -/
theorem tendsto_ballFluxMul_fundamentalSolution_atTop (c x : EuclideanPoint (n + 1))
    {f₀ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hlim₀ : Tendsto (cliffordCoordinates f₀) (cocompact _) (𝓝 0)) :
    Tendsto (fun ρ => ballFluxMul c ρ (fun y => fundamentalSolution (n + 1) (y - x)) f₀) atTop (𝓝 0) := by
  obtain ⟨E, hEdef⟩ : ∃ E : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      E = fun y => fundamentalSolution (n + 1) (y - x) := ⟨_, rfl⟩
  rw [← hEdef]
  set d := euclideanNorm (x - c)
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hσ : 0 < σ := hσdef ▸ sphereMeasure_real_univ_pos (Nat.succ_pos n)
  obtain ⟨CE, hCE0, hCE⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le (n + 1)
  set Cv := ‖cliffordVectorCoord (n + 1)‖
  have hCv0 : 0 ≤ Cv := norm_nonneg _
  have hv : ∀ u : unitSphere (n + 1), ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ ≤ Cv := fun u => by
    refine ((cliffordVectorCoord (n + 1)).le_opNorm _).trans ?_
    have h1 : ‖𝔢 u‖ ≤ 1 := by
      refine (norm_le_euclideanNorm _).trans (le_of_eq ?_)
      rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 u.2]
    simpa using mul_le_mul_of_nonneg_left h1 hCv0
  have hEK : ∀ y, cliffordCoordinates E y =
      (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) (y - x) := fun y => by
    simp [hEdef, cliffordCoordinates_apply, fundamentalSolution, hσdef]
  set P := ‖𝕄‖ * ‖𝕄‖ * Cv * (σ⁻¹ * CE)
  have hP0 : 0 ≤ P := by positivity
  show Tendsto (fun ρ => ballFluxMul c ρ E f₀) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨η, hη, hηdef⟩ : ∃ η, 0 < η ∧ η = ε / (2 * (P * 2 ^ n * σ + 1)) := ⟨_, by positivity, rfl⟩
  obtain ⟨t, ht, hts⟩ := Filter.mem_cocompact.1 (hlim₀.eventually (Metric.ball_mem_nhds _ hη))
  obtain ⟨T, hT₀⟩ := ht.exists_bound_of_continuousOn
    (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).continuousOn
  have hT : ∀ y ∈ t, euclideanNorm (y - c) ≤ T := fun y hy => by
    have := hT₀ y hy
    simp only [Function.comp_apply, Pi.sub_apply, id_eq, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  refine ⟨max (2 * d) (|T| + 1) + 1, fun ρ hρ => ?_⟩
  have hρ1 : 2 * d < ρ := by linarith [le_max_left (2 * d) (|T| + 1)]
  have hρ2 : |T| + 1 < ρ := by linarith [le_max_right (2 * d) (|T| + 1)]
  have hd0 : 0 ≤ d := euclideanNorm_nonneg _
  have hρ0 : 0 < ρ := by linarith [abs_nonneg T]
  rw [dist_zero_right]
  have hbound : ∀ u : unitSphere (n + 1), ‖𝕄 (𝕄 (cliffordCoordinates E (c + ρ • 𝔢 u))
      (cliffordVectorCoord (n + 1) (𝔢 u))) (cliffordCoordinates f₀ (c + ρ • 𝔢 u))‖ ≤
      P * (ρ / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) * η := by
    intro u
    set y := c + ρ • 𝔢 u
    have hyc : euclideanNorm (y - c) = ρ := by
      simp only [y, add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hρ0.le]
    have hdist : ρ / 2 ≤ euclideanNorm (y - x) := by
      have htri := euclideanNorm_add_le' (y - x) (x - c)
      rw [show y - x + (x - c) = y - c by abel, hyc] at htri
      linarith
    have hEy : ‖cliffordCoordinates E y‖ ≤ σ⁻¹ * CE * (ρ / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) := by
      rw [hEK, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hσ.le), mul_assoc]
      refine mul_le_mul_of_nonneg_left ((hCE _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) hdist (by push_cast; linarith)) hCE0))
        (inv_nonneg.2 hσ.le)
    have hfy : ‖cliffordCoordinates f₀ y‖ ≤ η := by
      have hyt : y ∉ t := fun hyt => by
        have := hT y hyt
        rw [hyc] at this
        linarith [le_abs_self T]
      exact (mem_ball_zero_iff.1 (hts hyt)).le
    have hm1 := (𝕄 (𝕄 (cliffordCoordinates E y) (cliffordVectorCoord (n + 1) (𝔢 u)))).le_opNorm
      (cliffordCoordinates f₀ y)
    have hm2 := (𝕄).le_opNorm (𝕄 (cliffordCoordinates E y) (cliffordVectorCoord (n + 1) (𝔢 u)))
    have hm3 := (𝕄).le_opNorm₂ (cliffordCoordinates E y) (cliffordVectorCoord (n + 1) (𝔢 u))
    have hE0 := norm_nonneg (cliffordCoordinates E y)
    have hM0 := (𝕄).opNorm_nonneg
    have hf0 := norm_nonneg (cliffordCoordinates f₀ y)
    calc _ ≤ ‖𝕄 (𝕄 (cliffordCoordinates E y) (cliffordVectorCoord (n + 1) (𝔢 u)))‖ *
          ‖cliffordCoordinates f₀ y‖ := hm1
      _ ≤ (‖𝕄‖ * (‖𝕄‖ * ‖cliffordCoordinates E y‖ * ‖cliffordVectorCoord (n + 1) (𝔢 u)‖)) * η := by
          apply mul_le_mul _ hfy hf0 (by positivity)
          exact hm2.trans (mul_le_mul_of_nonneg_left hm3 hM0)
      _ ≤ (‖𝕄‖ * (‖𝕄‖ * (σ⁻¹ * CE * (ρ / 2) ^ (1 - ((n + 1 : ℕ) : ℝ))) * Cv)) * η := by
          gcongr
          exact hv u
      _ = P * (ρ / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) * η := by ring
  refine (norm_ballFluxMul_le hbound).trans_lt ?_
  have hscale : ρ ^ n * (ρ / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) = 2 ^ n := by
    rw [show (1 : ℝ) - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, div_eq_iff (by positivity),
      ← mul_pow]
    congr 1; field_simp
  rw [Real.norm_of_nonneg (pow_nonneg hρ0.le _), ← hσdef]
  have hfinal : ρ ^ n * (P * (ρ / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) * η) * σ = (P * 2 ^ n * σ) * η := by
    rw [← hscale]; ring
  rw [hfinal, hηdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
  have : 0 ≤ P * 2 ^ n * σ := by positivity
  nlinarith

/-- **The Cauchy integral formula outside a ball** [BDS82, 9.8, p. 55]: for `f` monogenic of class `C¹` on
`|y − c| ≥ R` with limit `A` at infinity, `f(x) = A − ∫_{|y−c|=R} E(y − x) dσ_y f(y)` for `|x − c| > R`. -/
theorem cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) (hxR : R < euclideanNorm (x - c))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : {y | R ≤ euclideanNorm (y - c)} ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) {A : EuclideanCliffordAlgebra (n + 1)}
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 (𝔈 A))) :
    cliffordCoordinates f x =
      𝔈 A - ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f := by
  obtain ⟨E, hEdef⟩ : ∃ E : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      E = fun y => fundamentalSolution (n + 1) (y - x) := ⟨_, rfl⟩
  rw [← hEdef]
  set f₀ := fun y => f y - A
  have hcc₀ : cliffordCoordinates f₀ = fun y => cliffordCoordinates f y - 𝔈 A := by
    funext y; simp [f₀, cliffordCoordinates_apply]
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  have hf₀ : CliffordContDiffOn 1 f₀ U := by
    unfold CliffordContDiffOn
    rw [hcc₀]
    exact (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).sub contDiffOn_const
  have hD₀ : EqOn (smoothDirac f₀) 0 U := by
    rw [show smoothDirac f₀ = smoothDirac f from smoothDirac_sub_const f A]; exact hD
  set d := euclideanNorm (x - c)
  -- the annulus formula
  have hann : ∀ ρ, d < ρ → cliffordCoordinates f₀ x =
      ballFluxMul c ρ E f₀ - ballFluxMul c R E f₀ := fun ρ hρ => by
    rw [hEdef]
    exact (ballFluxMul_sub_ballFluxMul_fundamentalSolution_sub hR ⟨hxR, hρ⟩ hU
      (fun y hy => hsub hy.1) hf₀ hD₀).symm
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hEK : ∀ y, cliffordCoordinates E y =
      (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) (y - x) := fun y => by
    simp [hEdef, cliffordCoordinates_apply, fundamentalSolution, hσdef]
  -- the flux through the large spheres tends to `0`
  have hlim₀ : Tendsto (cliffordCoordinates f₀) (cocompact _) (𝓝 0) := by
    rw [hcc₀, ← sub_self (𝔈 A)]
    exact hlim.sub_const _
  have hto : Tendsto (fun ρ => ballFluxMul c ρ E f₀) atTop (𝓝 0) := by
    rw [hEdef]; exact tendsto_ballFluxMul_fundamentalSolution_atTop c x hlim₀
  -- the flux through the sphere of radius `R`
  have hev : ∀ᶠ ρ in atTop, ballFluxMul c ρ E f₀ = cliffordCoordinates f₀ x + ballFluxMul c R E f₀ :=
    (eventually_gt_atTop d).mono fun ρ hρ => by rw [hann ρ hρ]; abel
  have h0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun ρ h => h.symm)) hto
  have hsph : {y | euclideanNorm (y - c) = R} ⊆ U := fun y hy => hsub (le_of_eq hy.symm)
  have hEc : ContinuousOn (cliffordCoordinates E) {y | euclideanNorm (y - c) = R} := fun y hy => by
    have hyx : y - x ≠ 0 := sub_ne_zero.2 fun h => by
      have := hy; simp only [mem_ofPred_eq] at this; rw [h] at this; linarith
    have h1 : ContinuousAt (cliffordCoordinates (cauchyKernel (n + 1))) (y - x) :=
      (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hyx)).continuousAt
    rw [show cliffordCoordinates E = fun y =>
      (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) (y - x) from funext hEK]
    have h2 : ContinuousAt (fun z : EuclideanPoint (n + 1) => z - x) y :=
      continuousAt_id.sub continuousAt_const
    exact ((h1.comp_of_eq h2 rfl).const_smul (-σ⁻¹ : ℝ)).continuousWithinAt
  have hsplit := ballFluxMul_sub_right hR.le hEc (hfc.mono hsph) (continuousOn_const (c := 𝔈 A))
  have hA : ballFluxMul c R E (fun _ => A) = 0 := by
    have hKE : E = fun y => (-σ⁻¹) • cauchyKernel (n + 1) (y - x) := by
      rw [hEdef]; funext y; simp [fundamentalSolution, hσdef]
    rw [hKE, ballFluxMul_smul_left]
    set V : Set (EuclideanPoint (n + 1)) := {x}ᶜ
    have hsubV : euclideanClosedBall c R ⊆ V := fun y hy h => by
      have : euclideanNorm (y - c) ≤ R := hy
      rw [show y = x from h] at this; linarith
    have hK : CliffordContDiffOn 1 (fun y => cauchyKernel (n + 1) (y - x)) V := by
      unfold CliffordContDiffOn
      have : cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x)) =
          cliffordCoordinates (cauchyKernel (n + 1)) ∘ fun y => y - x := rfl
      rw [this]
      exact fun y hy => (((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel
        (sub_ne_zero.2 hy))).comp y (contDiffAt_id.sub contDiffAt_const)).of_le
        (by simp)).contDiffWithinAt
    have hDr : EqOn (smoothRightDirac fun y => cauchyKernel (n + 1) (y - x)) 0 V := fun y hy => by
      have : (fun y => cauchyKernel (n + 1) (y - x)) = fun y => cauchyKernel (n + 1) (y + -x) := by
        funext y; rw [sub_eq_add_neg]
      rw [this, smoothRightDirac_comp_add, ← sub_eq_add_neg]
      exact (smoothRightMonogenicOnNhd_cauchyKernel (y - x) (sub_ne_zero.2 hy)).2
    have hDc : smoothDirac (fun _ : EuclideanPoint (n + 1) => A) = 0 := by
      funext y; simp [smoothDirac, smoothPartial_const]
    rw [ballFluxMul_eq_zero hR isOpen_compl_singleton hsubV hK
      (by unfold CliffordContDiffOn; exact contDiffOn_const) hDr (by rw [hDc]; exact fun _ _ => rfl),
      smul_zero]
  rw [show (fun y => f y - A) = f₀ from rfl, hA, sub_zero] at hsplit
  have hx₀ : cliffordCoordinates f₀ x = cliffordCoordinates f x - 𝔈 A := by rw [hcc₀]
  rw [hsplit, hx₀] at h0
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h0]
  abel

/-! ## Around finitely many singular points -/

/-- A smooth radial cutoff: `0` on `|y − a| ≤ r₁`, `1` on `|y − a| ≥ r₂`. -/
def ballCutoff (a : EuclideanPoint n) (r₁ r₂ : ℝ) (y : EuclideanPoint n) : ℝ :=
  Real.smoothTransition ((euclideanNormSq (y - a) - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

theorem contDiff_ballCutoff (a : EuclideanPoint n) (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (ballCutoff a r₁ r₂) := by
  have hN : ContDiff ℝ ∞ fun y : EuclideanPoint n => euclideanNormSq (y - a) := by
    simp only [euclideanNormSq]; fun_prop
  exact Real.smoothTransition.contDiff.comp ((hN.sub contDiff_const).div_const _)

theorem ballCutoff_eq_zero {a y : EuclideanPoint n} {r₁ r₂ : ℝ} (h12 : r₁ < r₂) (h1 : 0 ≤ r₁)
    (hy : euclideanNorm (y - a) ≤ r₁) : ballCutoff a r₁ r₂ y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
  · rw [← sq_euclideanNorm]; nlinarith [euclideanNorm_nonneg (y - a)]
  · nlinarith

theorem ballCutoff_eq_one {a y : EuclideanPoint n} {r₁ r₂ : ℝ} (h12 : r₁ < r₂) (h1 : 0 ≤ r₁)
    (hy : r₂ ≤ euclideanNorm (y - a)) : ballCutoff a r₁ r₂ y = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by nlinarith), one_mul, ← sq_euclideanNorm]
  nlinarith

/-- The flux depends only on `g` and `f` on the sphere. -/
theorem ballFluxMul_congr {c : EuclideanPoint (n + 1)} {R : ℝ}
    {g₁ g₂ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (h : ∀ u : unitSphere (n + 1), g₁ (c + R • 𝔢 u) = g₂ (c + R • 𝔢 u) ∧
      f₁ (c + R • 𝔢 u) = f₂ (c + R • 𝔢 u)) :
    ballFluxMul c R g₁ f₁ = ballFluxMul c R g₂ f₂ := by
  unfold ballFluxMul
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [cliffordCoordinates_apply, (h u).1, (h u).2]

theorem euclideanNorm_sphere_point {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 ≤ R)
    (u : unitSphere (n + 1)) : euclideanNorm (c + R • 𝔢 u - c) = R := by
  rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR]

/-- **The residue theorem on a ball** [BDS82, 12.4.3, p. 101]: for `g` right and `f` left monogenic of class `C¹`
on a neighbourhood of the closed ball `|y − c| ≤ R` minus finitely many points `a_j`, surrounded by disjoint closed
balls `|y − a_j| ≤ r_j` inside it, `∫_{|y−c|=R} g dσ f = ∑_j ∫_{|y−a_j|=r_j} g dσ f`. -/
theorem ballFluxMul_eq_sum_ballFluxMul {ι : Type*} (s : Finset ι) {c : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) {a : ι → EuclideanPoint (n + 1)} {r : ι → ℝ} (hr : ∀ j ∈ s, 0 < r j)
    (hin : ∀ j ∈ s, euclideanClosedBall (a j) (r j) ⊆ euclideanBall c R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (euclideanClosedBall (a i) (r i)) (euclideanClosedBall (a j) (r j)))
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R \ a '' s ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) (hDg : EqOn (smoothRightDirac g) 0 U)
    (hDf : EqOn (smoothDirac f) 0 U) :
    ballFluxMul c R g f = ∑ j ∈ s, ballFluxMul (a j) (r j) g f := by
  classical
  set χ : EuclideanPoint (n + 1) → ℝ := fun y => ∏ j ∈ s, ballCutoff (a j) (r j / 3) (2 * r j / 3) y
  have hχs : ContDiff ℝ ∞ χ := contDiff_prod fun j _ => contDiff_ballCutoff _ _ _
  have hlt : ∀ j ∈ s, r j / 3 < 2 * r j / 3 := fun j hj => by linarith [hr j hj]
  have hnn : ∀ j ∈ s, 0 ≤ r j / 3 := fun j hj => by linarith [hr j hj]
  -- `χ = 1` near the points far from every `a_j`
  set Far : Set (EuclideanPoint (n + 1)) := ⋂ j ∈ s, {y | 2 * r j / 3 < euclideanNorm (y - a j)}
  have hFar : IsOpen Far := isOpen_biInter_finset fun j _ =>
    isOpen_lt continuous_const (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
  have hχ1 : ∀ y ∈ Far, χ y = 1 := fun y hy => Finset.prod_eq_one fun j hj =>
    ballCutoff_eq_one (hlt j hj) (hnn j hj) (mem_iInter₂.1 hy j hj).le
  -- `χ = 0` near each `a_j`
  have hχ0 : ∀ j ∈ s, ∀ y ∈ euclideanBall (a j) (r j / 3), χ y = 0 := fun j hj y hy =>
    Finset.prod_eq_zero hj (ballCutoff_eq_zero (hlt j hj) (hnn j hj) (le_of_lt hy))
  set W := U ∪ ⋃ j ∈ s, euclideanBall (a j) (r j / 3)
  have hW : IsOpen W := hU.union (isOpen_biUnion fun j _ => isOpen_euclideanBall _ _)
  have hBW : euclideanClosedBall c R ⊆ W := fun y hy => by
    by_cases hya : y ∈ a '' s
    · obtain ⟨j, hj, rfl⟩ := hya
      refine Or.inr (mem_iUnion₂.2 ⟨j, hj, ?_⟩)
      show euclideanNorm (a j - a j) < r j / 3
      rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by simp [euclideanNorm,
        euclideanNormSq]]
      linarith [hr j hj]
    · exact Or.inl (hsub ⟨hy, hya⟩)
  have hmul : ∀ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 h U → CliffordContDiffOn 1 (fun y => χ y • h y) W := by
    intro h hh
    have hcoord : cliffordCoordinates (fun y => χ y • h y) = fun y => χ y • cliffordCoordinates h y := by
      funext y; simp [cliffordCoordinates_apply]
    unfold CliffordContDiffOn
    rw [hcoord]
    intro y hy
    rcases hy with hyU | hyB
    · exact ((hχs.contDiffAt.of_le (by simp)).smul
        ((show ContDiffOn ℝ 1 (cliffordCoordinates h) U from hh).contDiffAt
          (hU.mem_nhds hyU))).contDiffWithinAt
    · obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyB
      have hev : (fun y => χ y • cliffordCoordinates h y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_euclideanBall (a j) (r j / 3)).mem_nhds hyj] with z hz
        rw [hχ0 j hj z hz, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  set g' := fun y => χ y • g y
  set f' := fun y => χ y • f y
  have hg' := hmul g hg
  have hf' := hmul f hf
  -- the Stokes integrand vanishes off the small balls
  have hzero : ∀ y ∈ euclideanBall c R \ ⋃ j ∈ s, euclideanBall (a j) (r j),
      cliffordCoordinates (fun y => smoothRightDirac g' y * f' y + g' y * smoothDirac f' y) y = 0 := by
    intro y hy
    have hfar : ∀ j ∈ s, r j ≤ euclideanNorm (y - a j) := fun j hj => by
      by_contra h'
      exact hy.2 (mem_iUnion₂.2 ⟨j, hj, lt_of_not_ge h'⟩)
    have hyFar : y ∈ Far := mem_iInter₂.2 fun j hj => by
      show 2 * r j / 3 < euclideanNorm (y - a j); linarith [hfar j hj, hr j hj]
    have hnear : ∀ᶠ z in 𝓝 y, χ z = 1 := by
      filter_upwards [hFar.mem_nhds hyFar] with z hz using hχ1 z hz
    have hev_g : g' =ᶠ[𝓝 y] g := hnear.mono fun z hz => by simp [g', hz]
    have hev_f : f' =ᶠ[𝓝 y] f := hnear.mono fun z hz => by simp [f', hz]
    have hyU : y ∈ U := hsub ⟨euclideanBall_subset_euclideanClosedBall c R hy.1, fun ⟨j, hj, hja⟩ => by
      have := hfar j hj
      rw [← hja, sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
        simp [euclideanNorm, euclideanNormSq]] at this
      linarith [hr j hj]⟩
    have h1 : smoothRightDirac g' y = 0 := by
      have := hDg hyU
      simp only [smoothRightDirac, Pi.zero_apply] at this ⊢
      rw [← this]
      simp only [smoothPartial_congr_of_eventuallyEq _ hev_g]
    have h2 : smoothDirac f' y = 0 := by
      rw [smoothDirac_congr_of_eventuallyEq hev_f]; exact hDf hyU
    simp [cliffordCoordinates_apply, h1, h2]
  -- `χ = 1` on all the spheres
  have hbig : ∀ u : unitSphere (n + 1), χ (c + R • 𝔢 u) = 1 := fun u => by
    refine hχ1 _ (mem_iInter₂.2 fun j hj => ?_)
    show 2 * r j / 3 < euclideanNorm (c + R • 𝔢 u - a j)
    by_contra h'
    have hin' := hin j hj (show euclideanNorm (c + R • 𝔢 u - a j) ≤ r j by linarith [hr j hj])
    have : euclideanNorm (c + R • 𝔢 u - c) < R := hin'
    rw [euclideanNorm_sphere_point hR.le] at this
    exact lt_irrefl R this
  have hsmall : ∀ j ∈ s, ∀ u : unitSphere (n + 1), χ (a j + r j • 𝔢 u) = 1 := fun j hj u => by
    refine hχ1 _ (mem_iInter₂.2 fun i hi => ?_)
    show 2 * r i / 3 < euclideanNorm (a j + r j • 𝔢 u - a i)
    by_cases hij : i = j
    · subst hij
      rw [euclideanNorm_sphere_point (hr i hi).le]; linarith [hr i hi]
    · by_contra h'
      have hmemj : a j + r j • 𝔢 u ∈ euclideanClosedBall (a j) (r j) :=
        show euclideanNorm _ ≤ r j by rw [euclideanNorm_sphere_point (hr j hj).le]
      have hmemi : a j + r j • 𝔢 u ∈ euclideanClosedBall (a i) (r i) :=
        show euclideanNorm _ ≤ r i by linarith [hr i hi]
      exact Set.disjoint_left.1 (hdisj i hi j hj hij) hmemi hmemj
  have hint : ∀ j ∈ s, IntegrableOn (cliffordCoordinates
      (fun y => smoothRightDirac g' y * f' y + g' y * smoothDirac f' y)) (euclideanBall (a j) (r j)) :=
    fun j hj => (((continuousOn_stokesIntegrand hW hg' hf').mono ((hin j hj).trans
      ((euclideanBall_subset_euclideanClosedBall c R).trans hBW))).integrableOn_compact
      (isCompact_euclideanClosedBall _ _)).mono_set (euclideanBall_subset_euclideanClosedBall _ _)
  have hpair : Set.Pairwise (↑s) (Function.onFun Disjoint fun j => euclideanBall (a j) (r j)) :=
    fun i hi j hj hij => (hdisj i hi j hj hij).mono (euclideanBall_subset_euclideanClosedBall _ _)
      (euclideanBall_subset_euclideanClosedBall _ _)
  have hUnion : (⋃ j ∈ s, euclideanBall (a j) (r j)) ⊆ euclideanBall c R := iUnion₂_subset fun j hj =>
    (euclideanBall_subset_euclideanClosedBall _ _).trans (hin j hj)
  calc ballFluxMul c R g f = ballFluxMul c R g' f' :=
        ballFluxMul_congr fun u => by simp [g', f', hbig u]
    _ = ∫ y in euclideanBall c R, cliffordCoordinates
          (fun y => smoothRightDirac g' y * f' y + g' y * smoothDirac f' y) y :=
        ballFluxMul_eq_integral hR hW hBW hg' hf'
    _ = ∫ y in ⋃ j ∈ s, euclideanBall (a j) (r j), cliffordCoordinates
          (fun y => smoothRightDirac g' y * f' y + g' y * smoothDirac f' y) y :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_euclideanBall c R) hUnion hzero
    _ = ∑ j ∈ s, ∫ y in euclideanBall (a j) (r j), cliffordCoordinates
          (fun y => smoothRightDirac g' y * f' y + g' y * smoothDirac f' y) y :=
        integral_biUnion_finset s (fun j _ => measurableSet_euclideanBall _ _) hpair hint
    _ = ∑ j ∈ s, ballFluxMul (a j) (r j) g' f' := Finset.sum_congr rfl fun j hj =>
        (ballFluxMul_eq_integral (hr j hj) hW ((hin j hj).trans
          ((euclideanBall_subset_euclideanClosedBall c R).trans hBW)) hg' hf').symm
    _ = ∑ j ∈ s, ballFluxMul (a j) (r j) g f := Finset.sum_congr rfl fun j hj =>
        ballFluxMul_congr fun u => by simp [g', f', hsmall j hj u]

/-- The integrand of the flux, `u ↦ ρ^n g(c + ρu) u f(c + ρu)` in coordinates. -/
def ballFluxIntegrand (c : EuclideanPoint (n + 1)) (ρ : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (u : unitSphere (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  ρ ^ n • 𝕄 (𝕄 (cliffordCoordinates g (c + ρ • 𝔢 u)) (cliffordVectorCoord (n + 1) (𝔢 u)))
    (cliffordCoordinates f (c + ρ • 𝔢 u))

theorem ballFluxMul_eq_integral_ballFluxIntegrand (c : EuclideanPoint (n + 1)) (ρ : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul c ρ g f = ∫ u, ballFluxIntegrand c ρ g f u ∂sphereMeasure (n + 1) := by
  unfold ballFluxMul; simp only [ballFluxMul_integrand_eq, ballFluxIntegrand]

attribute [irreducible] ballFluxIntegrand

/-- **The Cauchy integral formula for continuous boundary values** [BDS82, 9.6, p. 54], [DSS92, II.0.2.2,
Theorem 1, p. 147]: for `f` monogenic of class `C¹` in the open ball `|y − c| < R` and continuous on its closure,
`f(x) = ∫_{|y−c|=R} E(y − x) dσ_y f(y)` for `|x − c| < R`; the formula on the spheres of radius `ρ < R`, and
`ρ → R`. -/
theorem ballFluxMul_fundamentalSolution_sub_of_continuousOn {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (euclideanBall c R)) (hD : EqOn (smoothDirac f) 0 (euclideanBall c R))
    (hc : ContinuousOn (cliffordCoordinates f) (euclideanClosedBall c R)) :
    ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x := by
  set d := euclideanNorm (x - c)
  have hdR : d < R := hx
  have hd0 : 0 ≤ d := euclideanNorm_nonneg _
  set ρ₀ := (d + R) / 2
  have hρ₀ : d < ρ₀ ∧ ρ₀ < R := ⟨by simp only [ρ₀]; linarith, by simp only [ρ₀]; linarith⟩
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      E = fun y => fundamentalSolution (n + 1) (y - x) := ⟨_, rfl⟩
  rw [← hEdef]
  have hEK : ∀ y, cliffordCoordinates E y =
      (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) (y - x) := fun y => by
    simp [hEdef, cliffordCoordinates_apply, fundamentalSolution, hσdef]
  have hEc : ContinuousOn (cliffordCoordinates E) {y | y ≠ x} := fun y hy => by
    have hyx : y - x ≠ 0 := sub_ne_zero.2 hy
    have h1 : ContinuousAt (cliffordCoordinates (cauchyKernel (n + 1))) (y - x) :=
      (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hyx)).continuousAt
    rw [show cliffordCoordinates E = fun y =>
      (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) (y - x) from funext hEK]
    have h2 : ContinuousAt (fun z : EuclideanPoint (n + 1) => z - x) y :=
      continuousAt_id.sub continuousAt_const
    exact ((h1.comp_of_eq h2 rfl).const_smul (-σ⁻¹ : ℝ)).continuousWithinAt
  -- the flux as a parametric integral over `[ρ₀, R]`
  have hflux : ∀ ρ, ballFluxMul c ρ E f = ∫ u, ballFluxIntegrand c ρ E f u ∂sphereMeasure (n + 1) := fun ρ =>
    ballFluxMul_eq_integral_ballFluxIntegrand c ρ E f
  have hp : Continuous fun q : ℝ × unitSphere (n + 1) => c + q.1 • 𝔢 q.2 := by fun_prop
  have hpB : ∀ q ∈ Icc ρ₀ R ×ˢ (univ : Set (unitSphere (n + 1))),
      c + q.1 • 𝔢 q.2 ∈ euclideanClosedBall c R := fun q hq => by
    show euclideanNorm _ ≤ R
    rw [euclideanNorm_sphere_point (hd0.trans hρ₀.1.le |>.trans hq.1.1)]; exact hq.1.2
  have hpx : ∀ q ∈ Icc ρ₀ R ×ˢ (univ : Set (unitSphere (n + 1))), c + q.1 • 𝔢 q.2 ≠ x := fun q hq h => by
    have h1 := euclideanNorm_sphere_point (c := c) (hd0.trans hρ₀.1.le |>.trans hq.1.1) q.2
    rw [h] at h1
    linarith [hq.1.1, hρ₀.1]
  have hv : Continuous fun q : ℝ × unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 q.2) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp
      (continuous_subtype_val.comp continuous_snd))
  have hKc : ContinuousOn (fun q : ℝ × unitSphere (n + 1) => ballFluxIntegrand c q.1 E f q.2) (Icc ρ₀ R ×ˢ univ) := by
    have hE' : ContinuousOn (fun q : ℝ × unitSphere (n + 1) => cliffordCoordinates E (c + q.1 • 𝔢 q.2))
        (Icc ρ₀ R ×ˢ univ) := hEc.comp hp.continuousOn hpx
    have hF' : ContinuousOn (fun q : ℝ × unitSphere (n + 1) => cliffordCoordinates f (c + q.1 • 𝔢 q.2))
        (Icc ρ₀ R ×ˢ univ) := hc.comp hp.continuousOn hpB
    have h1 : ContinuousOn (fun q : ℝ × unitSphere (n + 1) =>
        𝕄 (cliffordCoordinates E (c + q.1 • 𝔢 q.2))) (Icc ρ₀ R ×ˢ univ) :=
      (𝕄).continuous.comp_continuousOn hE'
    have h2 : ContinuousOn (fun q : ℝ × unitSphere (n + 1) =>
        𝕄 (cliffordCoordinates E (c + q.1 • 𝔢 q.2)) (cliffordVectorCoord (n + 1) (𝔢 q.2)))
        (Icc ρ₀ R ×ˢ univ) := h1.clm_apply hv.continuousOn
    have h3 : ContinuousOn (fun q : ℝ × unitSphere (n + 1) =>
        𝕄 (𝕄 (cliffordCoordinates E (c + q.1 • 𝔢 q.2)) (cliffordVectorCoord (n + 1) (𝔢 q.2))))
        (Icc ρ₀ R ×ˢ univ) := (𝕄).continuous.comp_continuousOn h2
    unfold ballFluxIntegrand
    exact ((continuous_fst.pow n).continuousOn).smul (h3.clm_apply hF')
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hKc
  have hcont : ContinuousOn (fun ρ => ∫ u, ballFluxIntegrand c ρ E f u ∂sphereMeasure (n + 1)) (Icc ρ₀ R) := by
    refine continuousOn_of_dominated (bound := fun _ => C) (fun ρ hρ => ?_)
      (fun ρ hρ => Eventually.of_forall fun u => hC (ρ, u) ⟨hρ, trivial⟩) (integrable_const C)
      (Eventually.of_forall fun u => ?_)
    · have h : Continuous fun u : unitSphere (n + 1) => ballFluxIntegrand c ρ E f u :=
        hKc.comp_continuous (f := fun u : unitSphere (n + 1) => (ρ, u))
          (continuous_const.prodMk continuous_id) fun u => ⟨hρ, trivial⟩
      exact h.aestronglyMeasurable
    · have h : ContinuousOn (fun ρ => ballFluxIntegrand c ρ E f u) (Icc ρ₀ R) :=
        hKc.comp (f := fun ρ : ℝ => (ρ, u)) (continuous_id.prodMk continuous_const).continuousOn
          fun ρ hρ => ⟨hρ, trivial⟩
      exact h
  -- the formula on the smaller spheres
  have hsmall : ∀ ρ ∈ Ico ρ₀ R, ∫ u, ballFluxIntegrand c ρ E f u ∂sphereMeasure (n + 1) = cliffordCoordinates f x := by
    intro ρ hρ
    rw [← hflux]
    rw [hEdef]
    exact ballFluxMul_fundamentalSolution_sub (show d < ρ by linarith [hρ.1, hρ₀.1])
      (isOpen_euclideanBall c R) (fun y hy => show euclideanNorm (y - c) < R from
        lt_of_le_of_lt hy hρ.2) hf hD
  have hlim := (hcont R ⟨hρ₀.2.le, le_rfl⟩).mono Ico_subset_Icc_self
  have := right_nhdsWithin_Ico_neBot hρ₀.2
  rw [hflux]
  exact tendsto_nhds_unique hlim.tendsto (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall
    fun ρ hρ => (hsmall ρ hρ).symm))

/-! ## Morera's theorem with spheres -/

/-- A continuous function whose integral over every small Euclidean ball in an open set vanishes
vanishes there. -/
theorem eqOn_zero_of_setIntegral_euclideanBall_eq_zero {m : ℕ} (hm : 0 < m) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {V : Set (EuclideanPoint m)}
    (hV : IsOpen V) {u : EuclideanPoint m → E} (hu : ContinuousOn u V)
    (h : ∀ c r, 0 < r → euclideanClosedBall c r ⊆ V → ∫ x in euclideanBall c r, u x = 0) :
    EqOn u 0 V := by
  intro y hy
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV y hy
  obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.1 (hu y hy) ε hε
  set ρ := min δ η / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hsub : euclideanClosedBall y ρ ⊆ ball y (min δ η) := fun z hz => by
    rw [mem_ball, dist_eq_norm]
    have : euclideanNorm (z - y) ≤ ρ := hz
    exact lt_of_le_of_lt ((norm_le_euclideanNorm _).trans this) (by simp only [ρ]; linarith [lt_min hδ hη])
  have hV' : euclideanClosedBall y ρ ⊆ V := fun z hz => hball (ball_subset_ball (min_le_left _ _) (hsub hz))
  have hvol : 0 < volume.real (euclideanBall y ρ) := by
    rw [volume_real_euclideanBall hm y hρ0.le]
    have := sphereMeasure_real_univ_pos hm
    positivity
  have hfin : volume (euclideanBall y ρ) < ⊤ :=
    measure_lt_top_of_subset (euclideanBall_subset_euclideanClosedBall y ρ)
      (isCompact_euclideanClosedBall y ρ).measure_lt_top.ne
  have hint : IntegrableOn u (euclideanBall y ρ) :=
    ((hu.mono hV').integrableOn_compact (isCompact_euclideanClosedBall y ρ)).mono_set
      (euclideanBall_subset_euclideanClosedBall y ρ)
  have hbound := norm_setIntegral_le_of_norm_le_const (f := fun z => u z - u y) hfin fun z hz => by
    rw [← dist_eq_norm]
    exact (hcont (hV' (euclideanBall_subset_euclideanClosedBall y ρ hz))
      (ball_subset_ball (min_le_right _ _) (hsub (euclideanBall_subset_euclideanClosedBall y ρ hz)))).le
  rw [integral_sub hint (integrableOn_const hfin.ne), h _ _ hρ0 hV', setIntegral_const, zero_sub, norm_neg,
    norm_smul, Real.norm_of_nonneg hvol.le] at hbound
  have := le_of_mul_le_mul_left (by linarith [hbound] : volume.real _ * ‖u y‖ ≤ volume.real _ * ε) hvol
  simpa using this.trans (le_add_of_nonneg_left le_rfl)

/-- **The flux of a mollified function** through a sphere is the mollifier integrated against the fluxes
through the translated spheres. -/
theorem ballFluxMul_one_convolution {ψ : EuclideanPoint (n + 1) → ℝ} (hψ : Continuous ψ)
    (hψs : HasCompactSupport ψ) {h : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)}
    (hh : Continuous h) (c : EuclideanPoint (n + 1)) (r : ℝ) :
    ballFluxMul c r (fun _ => 1)
        (fun y => (𝔈).symm ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y)) =
      ∫ t, ψ t • ballFluxMul (c - t) r (fun _ => 1) (fun y => (𝔈).symm (h y)) := by
  set L : unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
    fun u => r ^ n • 𝕄 (𝕄 (𝔈 1) (cliffordVectorCoord (n + 1) (𝔢 u)))
  have hflux : ∀ (c' : EuclideanPoint (n + 1)) (H : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1)),
      ballFluxMul c' r (fun _ => 1) (fun y => (𝔈).symm (H y)) =
        ∫ u, L u (H (c' + r • 𝔢 u)) ∂sphereMeasure (n + 1) := fun c' H => by
    unfold ballFluxMul
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [L, FunLike.coe_smul, Pi.smul_apply, cliffordCoordinates_apply]
    congr 1
    conv_rhs => rw [cliffordVectorCoord_apply, ← LinearEquiv.apply_symm_apply 𝔈 (H (c' + r • 𝔢 u)),
      cliffordMulCoord_apply, cliffordMulCoord_apply]
  have hLc : Continuous L := by
    have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
      (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
    have h1 : Continuous fun u : unitSphere (n + 1) => 𝕄 (𝔈 1) (cliffordVectorCoord (n + 1) (𝔢 u)) :=
      (𝕄 (𝔈 1)).continuous.comp hv
    have h2 : Continuous fun u : unitSphere (n + 1) => 𝕄 (𝕄 (𝔈 1) (cliffordVectorCoord (n + 1) (𝔢 u))) :=
      (𝕄).continuous.comp h1
    exact h2.const_smul (r ^ n)
  set F : unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) :=
    fun u t => ψ t • L u (h (c + r • 𝔢 u - t))
  have hFc : Continuous (Function.uncurry F) := by
    simp only [F]
    exact (hψ.comp continuous_snd).smul ((hLc.comp continuous_fst).clm_apply
      (hh.comp (by fun_prop)))
  have hFs : HasCompactSupport (Function.uncurry F) := by
    refine HasCompactSupport.intro (isCompact_univ.prod hψs) fun p hp => ?_
    have ht : p.2 ∉ tsupport ψ := fun ht => hp ⟨trivial, ht⟩
    simp [F, Function.uncurry, image_eq_zero_of_notMem_tsupport ht]
  have hint : Integrable (Function.uncurry F) ((sphereMeasure (n + 1)).prod volume) :=
    hFc.integrable_of_hasCompactSupport hFs
  rw [hflux]
  have hin : ∀ u, L u ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) (c + r • 𝔢 u)) = ∫ t, F u t := by
    intro u
    rw [convolution_lsmul, ← (L u).integral_comp_comm]
    · simp only [F, map_smul]
    · exact (hψ.smul (hh.comp (by fun_prop))).integrable_of_hasCompactSupport hψs.smul_right
  simp only [hin]
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [F]
  rw [integral_smul, hflux]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  congr 2
  abel

/-- **Morera's theorem with spheres** [BDS82, 10.4, p. 63], `n ≥ 2`: a function continuous on an open set, with
vanishing flux `∫_{|y−c|=ρ} dσ f` through every sphere bounding a closed ball in it, is monogenic there — as for
boxes (`smoothMonogenicOnNhd_of_boxFlux_eq_zero`), by mollification, Stokes' theorem on balls and Weierstrass'
theorem (`smoothMonogenicOnNhd_of_convolution`). -/
theorem smoothMonogenicOnNhd_of_ballFluxMul_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hflux : ∀ c ρ, 0 < ρ → euclideanClosedBall c ρ ⊆ U → ballFluxMul c ρ (fun _ => 1) f = 0) :
    SmoothMonogenicOnNhd f U := by
  refine smoothMonogenicOnNhd_of_convolution hn hU hf fun x₀ r hr0 hKU φ hφ h hh hhK => ?_
  set K := closedBall x₀ (3 * r)
  set g := φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h
  have hgs : ContDiff ℝ ∞ g :=
    φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hh.locallyIntegrable
  set F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y =>
    (euclideanCliffordCoordinateEquiv (n + 1)).symm (g y)
  have hFc : cliffordCoordinates F = g := by
    funext y; simp [cliffordCoordinates_apply, F]
  set V := ball x₀ r
  -- the mollified function has vanishing flux through spheres in `V`
  have hgflux : ∀ c ρ, 0 < ρ → euclideanClosedBall c ρ ⊆ V →
      ballFluxMul c ρ (fun _ => 1) F = 0 := by
    intro c ρ hρ hsub
    rw [show F = fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm
      ((φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] h) y) from rfl,
      ballFluxMul_one_convolution (φ.contDiff_normed (n := 0)).continuous
        φ.hasCompactSupport_normed hh]
    rw [← integral_zero (EuclideanPoint (n + 1)) (EuclideanCliffordCoordinates (n + 1))]
    congr 1
    funext t
    by_cases ht : φ.normed volume t = 0
    · simp [ht]
    have htb : t ∈ ball 0 φ.rOut := by
      rw [← φ.support_normed_eq (μ := volume)]; exact ht
    have hsubK : euclideanClosedBall (c - t) ρ ⊆ K := fun z hz => by
      have hz' : z + t ∈ V := hsub (show euclideanNorm (z + t - c) ≤ ρ by
        have : euclideanNorm (z - (c - t)) ≤ ρ := hz
        rwa [show z + t - c = z - (c - t) by abel])
      rw [mem_ball_zero_iff] at htb
      rw [mem_closedBall]
      calc dist z x₀ ≤ dist z (z + t) + dist (z + t) x₀ := dist_triangle _ _ _
        _ = ‖t‖ + dist (z + t) x₀ := by rw [dist_eq_norm, sub_add_cancel_left, norm_neg]
        _ ≤ 3 * r := by linarith [mem_ball.1 hz']
    have hcongr : ballFluxMul (c - t) ρ (fun _ => 1)
        (fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm (h y)) =
        ballFluxMul (c - t) ρ (fun _ => 1) f := ballFluxMul_congr fun u => ⟨rfl, by
      have hy : c - t + ρ • 𝔢 u ∈ K := hsubK (show euclideanNorm _ ≤ ρ by
        rw [euclideanNorm_sphere_point hρ.le])
      rw [hhK hy, cliffordCoordinates_apply, LinearEquiv.symm_apply_apply]⟩
    rw [hcongr, hflux _ _ hρ (hsubK.trans hKU), smul_zero]
  -- so it is monogenic in `V`
  have hF1 : CliffordContDiffOn 1 F univ := by
    change ContDiffOn ℝ 1 (cliffordCoordinates F) univ
    rw [hFc]; exact hgs.contDiffOn.of_le (by simp)
  have h1 : CliffordContDiffOn 1 (fun _ : EuclideanPoint (n + 1) =>
      (1 : EuclideanCliffordAlgebra (n + 1))) univ := by
    unfold CliffordContDiffOn; exact contDiffOn_const
  have hz := eqOn_zero_of_setIntegral_euclideanBall_eq_zero (Nat.succ_pos n) isOpen_ball
    ((continuousOn_cliffordCoordinates_smoothDirac isOpen_univ hF1).mono (subset_univ V))
    fun c ρ hρ hsub => by
      have hS := ballFluxMul_eq_integral (c := c) hρ isOpen_univ (subset_univ (euclideanClosedBall c ρ)) h1 hF1
      rw [hgflux c ρ hρ hsub] at hS
      rw [hS]
      refine setIntegral_congr_fun (measurableSet_euclideanBall c ρ) fun y _ => ?_
      simp [cliffordCoordinates_apply, smoothRightDirac, smoothPartial_const]
  intro y hy
  have := hz hy
  simp only [cliffordCoordinates_apply, Pi.zero_apply] at this
  simpa using this

/-- **Monogenicity by spheres**, `n ≥ 2`: `f` is monogenic on an open `U` iff it is continuous there with
vanishing flux through every sphere bounding a closed ball in `U`. -/
theorem smoothMonogenicOnNhd_iff_ballFluxMul_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) :
    SmoothMonogenicOnNhd f U ↔ ContinuousOn (cliffordCoordinates f) U ∧
      ∀ c ρ, 0 < ρ → euclideanClosedBall c ρ ⊆ U → ballFluxMul c ρ (fun _ => 1) f = 0 := by
  refine ⟨fun h => ?_, fun h => smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hU h.1 h.2⟩
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 h
  have hs' : ContDiffOn ℝ ∞ (cliffordCoordinates f) U := hs
  have h1 : CliffordContDiffOn 1 (fun _ : EuclideanPoint (n + 1) => (1 : EuclideanCliffordAlgebra (n + 1))) U := by
    unfold CliffordContDiffOn; exact contDiffOn_const
  have hD1 : EqOn (smoothRightDirac fun _ : EuclideanPoint (n + 1) => (1 : EuclideanCliffordAlgebra (n + 1))) 0 U :=
    fun y _ => by simp [smoothRightDirac, smoothPartial_const]
  exact ⟨hs'.continuousOn, fun _ _ hρ hsub =>
    ballFluxMul_eq_zero hρ hU hsub h1 (hs.cliffordContDiffOn 1) hD1 hD⟩

/-- **Harmonic functions by spheres** [BDS82, 10.5, p. 64], `n ≥ 2`: a `C²` function is harmonic on an open `U` iff
the flux of `D f` through every sphere bounding a closed ball in `U` vanishes. -/
theorem harmonicOnNhd_iff_ballFluxMul_smoothDirac_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) (euclideanSpaceEquiv (n + 1) ⁻¹' U) ↔
      ∀ c ρ, 0 < ρ → euclideanClosedBall c ρ ⊆ U → ballFluxMul c ρ (fun _ => 1) (smoothDirac f) = 0 := by
  have hDf := cliffordContDiffOn_one_smoothDirac hU hf
  have hsq := hf.smoothDirac_smoothDirac_eqOn hU
  have h1 : CliffordContDiffOn 1 (fun _ : EuclideanPoint (n + 1) => (1 : EuclideanCliffordAlgebra (n + 1))) U := by
    unfold CliffordContDiffOn; exact contDiffOn_const
  have hD1 : EqOn (smoothRightDirac fun _ : EuclideanPoint (n + 1) => (1 : EuclideanCliffordAlgebra (n + 1))) 0 U :=
    fun y _ => by simp [smoothRightDirac, smoothPartial_const]
  constructor
  · intro hH c ρ hρ hsub
    refine ballFluxMul_eq_zero hρ hU hsub h1 hDf hD1 fun x hx => ?_
    have hy : (euclideanSpaceEquiv (n + 1)).symm x ∈ euclideanSpaceEquiv (n + 1) ⁻¹' U := by
      simpa using hx
    rw [hsq hx, Pi.neg_apply, Pi.zero_apply, neg_eq_zero, smoothLaplacian,
      (hH _ hy).2.eq_of_nhds]
    simp
  · intro h
    have hc : ContinuousOn (cliffordCoordinates (smoothDirac f)) U :=
      (show ContDiffOn ℝ 1 (cliffordCoordinates (smoothDirac f)) U from hDf).continuousOn
    obtain ⟨-, hDD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1
      (smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hU hc h)
    have hlap : EqOn (smoothLaplacian f) 0 U := fun x hx => by
      have := hsq hx
      rw [hDD hx, Pi.neg_apply, Pi.zero_apply, eq_comm, neg_eq_zero] at this
      exact this
    exact fun y hy => harmonicAt_of_smoothLaplacian_eqOn_zero hf hU hlap hy

/-! ## The derivatives -/

/-- The linear map `w ↦ w v F` on coordinates. -/
def sphereMulCoord (v F : EuclideanCliffordCoordinates (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
  ((𝕄).flip F).comp ((𝕄).flip v)

theorem sphereMulCoord_apply (v F w : EuclideanCliffordCoordinates (n + 1)) :
    sphereMulCoord v F w = 𝕄 (𝕄 w v) F := rfl

/-- **Differentiation under the Cauchy integral on a sphere**: for `x₀` inside the ball and `f` continuous
on the sphere, `x ↦ ∫_{|y−c|=R} K(y − x) dσ_y f(y)` is differentiable at `x₀`, the kernel differentiated
under the integral. -/
theorem hasFDerivAt_ballFluxMul_cauchyKernel_sub {c x₀ : EuclideanPoint (n + 1)} {R : ℝ}
    (hx₀ : x₀ ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R}) :
    HasFDerivAt (fun x => ballFluxMul c R (fun y => cauchyKernel (n + 1) (y - x)) f)
      (∫ u, R ^ n • (sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u))).comp
          ((fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (c + R • 𝔢 u - x₀)).comp
            (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))) ∂sphereMeasure (n + 1)) x₀ := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates (cauchyKernel (n + 1)) := ⟨_, rfl⟩
  rw [← hGdef]
  have hR : 0 ≤ R := (euclideanNorm_nonneg _).trans (le_of_lt hx₀)
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := fun z hz => by
    rw [hGdef]; exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  have hG' : ContinuousOn (fderiv ℝ G) {0}ᶜ :=
    hG.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  obtain ⟨d, hd⟩ : ∃ d, d = euclideanNorm (x₀ - c) := ⟨_, rfl⟩
  have hdR : d < R := hd ▸ hx₀
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = (R - d) / 2 := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hpS : ∀ u : unitSphere (n + 1), c + R • 𝔢 u ∈ {y | euclideanNorm (y - c) = R} := fun u =>
    euclideanNorm_sphere_point hR u
  have hne : ∀ x ∈ euclideanClosedBall x₀ ε, ∀ u : unitSphere (n + 1), c + R • 𝔢 u - x ≠ 0 :=
    fun x hx u h => by
      have h1 := euclideanNorm_sphere_point (c := c) hR u
      rw [sub_eq_zero.1 h] at h1
      have hxx : euclideanNorm (x - x₀) ≤ ε := hx
      have htri := euclideanNorm_add_le' (x - x₀) (x₀ - c)
      rw [show x - x₀ + (x₀ - c) = x - c by abel, h1] at htri
      rw [hεdef] at hxx
      rw [← hd] at htri
      linarith
  have hK : IsCompact (euclideanClosedBall x₀ ε) := isCompact_euclideanClosedBall x₀ ε
  have hBn : euclideanBall x₀ ε ∈ 𝓝 x₀ := (isOpen_euclideanBall x₀ ε).mem_nhds (by
    show euclideanNorm (x₀ - x₀) < ε
    rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
      simp [euclideanNorm, euclideanNormSq]]; exact hε)
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hfy : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (c + R • 𝔢 u) :=
    hf.comp_continuous hp hpS
  have hSc : Continuous fun u : unitSphere (n + 1) =>
      sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u)) := by
    have h1 : Continuous fun u : unitSphere (n + 1) => (𝕄).flip (cliffordCoordinates f (c + R • 𝔢 u)) :=
      (𝕄).flip.continuous.comp hfy
    have h2 : Continuous fun u : unitSphere (n + 1) => (𝕄).flip (cliffordVectorCoord (n + 1) (𝔢 u)) :=
      (𝕄).flip.continuous.comp hv
    exact h1.clm_comp h2
  obtain ⟨F', hF'def⟩ : ∃ F' : EuclideanPoint (n + 1) → unitSphere (n + 1) →
      EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1), F' = fun x (u : unitSphere (n + 1)) =>
    R ^ n • (sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u))).comp
      ((fderiv ℝ G (c + R • 𝔢 u - x)).comp (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))) :=
    ⟨_, rfl⟩
  have hF'c : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) => F' q.1 q.2)
      (euclideanClosedBall x₀ ε ×ˢ univ) := by
    have h2 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        fderiv ℝ G (c + R • 𝔢 q.2 - q.1)) (euclideanClosedBall x₀ ε ×ˢ univ) :=
      hG'.comp ((hp.comp continuous_snd).sub continuous_fst).continuousOn fun q hq => hne q.1 hq.1 q.2
    have h3 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        (fderiv ℝ G (c + R • 𝔢 q.2 - q.1)).comp (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))))
        (euclideanClosedBall x₀ ε ×ˢ univ) := h2.clm_comp continuousOn_const
    have h4 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 q.2)) (cliffordCoordinates f (c + R • 𝔢 q.2)))
        (euclideanClosedBall x₀ ε ×ˢ univ) := (hSc.comp continuous_snd).continuousOn
    rw [hF'def]
    beta_reduce
    exact (continuousOn_const (c := R ^ n)).smul (h4.clm_comp h3)
  obtain ⟨B, hB⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn hF'c
  have hrep : ∀ x (u : unitSphere (n + 1)), R ^ n • cliffordCoordinates
      (fun y => cauchyKernel (n + 1) (y - x) * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) *
        f y) (c + R • 𝔢 u) =
      R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u))
        (G (c + R • 𝔢 u - x)) := fun x u => by
    simp [sphereMulCoord_apply, hGdef, cliffordCoordinates_apply, cliffordMulCoord_apply,
      cliffordVectorCoord_apply]
  have hfun : (fun x => ballFluxMul c R (fun y => cauchyKernel (n + 1) (y - x)) f) = fun x =>
      ∫ u, R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u))
        (G (c + R • 𝔢 u - x)) ∂sphereMeasure (n + 1) := by
    funext x
    unfold ballFluxMul
    exact integral_congr_ae (Eventually.of_forall fun u => hrep x u)
  have hFc : ∀ x ∈ euclideanClosedBall x₀ ε, Continuous fun u : unitSphere (n + 1) =>
      R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u))
        (G (c + R • 𝔢 u - x)) := by
    intro x hx
    have h1 : Continuous fun u : unitSphere (n + 1) => G (c + R • 𝔢 u - x) :=
      hG.continuousOn.comp_continuous (hp.sub continuous_const) fun u => hne x hx u
    exact (hSc.clm_apply h1).const_smul (R ^ n)
  have hx₀K : x₀ ∈ euclideanClosedBall x₀ ε := euclideanBall_subset_euclideanClosedBall x₀ ε (mem_of_mem_nhds hBn)
  rw [hfun]
  suffices h : HasFDerivAt _ (∫ u, F' x₀ u ∂sphereMeasure (n + 1)) x₀ by rw [hF'def] at h; exact h
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => B)
    (F := fun x (u : unitSphere (n + 1)) => R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
      (cliffordCoordinates f (c + R • 𝔢 u)) (G (c + R • 𝔢 u - x))) (F' := F') hBn ?_ (integrable_sphereMeasure_of_continuous (hFc x₀ hx₀K)) ?_ ?_
    (integrable_const B) ?_
  · filter_upwards [hBn] with x hx
    exact (hFc x (euclideanBall_subset_euclideanClosedBall x₀ ε hx)).aestronglyMeasurable
  · have h : Continuous fun u : unitSphere (n + 1) => F' x₀ u :=
      hF'c.comp_continuous (f := fun u : unitSphere (n + 1) => (x₀, u))
        (continuous_const.prodMk continuous_id) fun u => ⟨hx₀K, trivial⟩
    exact h.aestronglyMeasurable
  · exact Eventually.of_forall fun u x hx =>
      hB (x, u) ⟨euclideanBall_subset_euclideanClosedBall x₀ ε hx, trivial⟩
  · refine Eventually.of_forall fun u x hx => ?_
    have hz := hne x (euclideanBall_subset_euclideanClosedBall x₀ ε hx) u
    have hd : HasFDerivAt G (fderiv ℝ G (c + R • 𝔢 u - x)) (c + R • 𝔢 u - x) :=
      ((hG.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hsub : HasFDerivAt (fun x' : EuclideanPoint (n + 1) => c + R • 𝔢 u - x')
        (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))) x := (hasFDerivAt_id x).const_sub _
    have hGc := hd.comp x hsub
    obtain ⟨L, hL⟩ : ∃ L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1),
        L = R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u)) :=
      ⟨_, rfl⟩
    have hcomp := L.hasFDerivAt.comp x hGc
    subst hL
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)).congr_fderiv ?_
    · simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply]
    · rw [hF'def]
      ext w
      simp [ContinuousLinearMap.comp_apply]


/-- **Cauchy's formula for the derivatives on a ball**: for `f` monogenic of class `C¹` in the open ball
`|x − c| < R` and continuous up to the sphere, and `x₀` inside,
`∂ᵥ f(x₀) = σ(S^{n−1})⁻¹ ∫_{|y−c|=R} (∂ᵥ K)(y − x₀) dσ_y f(y)`, `K(z) = z/|z|ⁿ`, in coordinates. -/
theorem fderiv_cliffordCoordinates_eq_ballFluxMul {c x₀ : EuclideanPoint (n + 1)} {R : ℝ}
    (hx₀ : x₀ ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f (euclideanBall c R)) (hD : EqOn (smoothDirac f) 0 (euclideanBall c R))
    (hc : ContinuousOn (cliffordCoordinates f) (euclideanClosedBall c R)) (v : EuclideanPoint (n + 1)) :
    fderiv ℝ (cliffordCoordinates f) x₀ v = ((sphereMeasure (n + 1)).real univ)⁻¹ •
      ballFluxMul c R (fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (y - x₀) v)) f := by
  have hR : 0 ≤ R := (euclideanNorm_nonneg _).trans (le_of_lt hx₀)
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hfs : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R} :=
    hc.mono fun y hy => le_of_eq hy
  have hev : cliffordCoordinates f =ᶠ[𝓝 x₀] fun x =>
      (-σ⁻¹) • ballFluxMul c R (fun y => cauchyKernel (n + 1) (y - x)) f := by
    filter_upwards [(isOpen_euclideanBall c R).mem_nhds hx₀] with x hx
    rw [← ballFluxMul_fundamentalSolution_sub_of_continuousOn hx hf hD hc, ← ballFluxMul_smul_left]
    rfl
  have hder := ((hasFDerivAt_ballFluxMul_cauchyKernel_sub hx₀ hfs).const_smul (-σ⁻¹)).congr_of_eventuallyEq hev
  rw [hder.fderiv]
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates (cauchyKernel (n + 1)) := ⟨_, rfl⟩
  rw [← hGdef]
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := fun z hz => by
    rw [hGdef]; exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  have hG' : ContinuousOn (fderiv ℝ G) {0}ᶜ :=
    hG.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hne : ∀ u : unitSphere (n + 1), c + R • 𝔢 u - x₀ ≠ 0 := fun u h => by
    have h1 := euclideanNorm_sphere_point (c := c) hR u
    rw [sub_eq_zero.1 h] at h1
    exact (ne_of_lt hx₀) h1
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hfy : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (c + R • 𝔢 u) :=
    hfs.comp_continuous hp fun u => euclideanNorm_sphere_point hR u
  have hSc : Continuous fun u : unitSphere (n + 1) =>
      sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u)) :=
    ((𝕄).flip.continuous.comp hfy).clm_comp ((𝕄).flip.continuous.comp hv)
  have h2 : Continuous fun u : unitSphere (n + 1) => fderiv ℝ G (c + R • 𝔢 u - x₀) :=
    hG'.comp_continuous (hp.sub continuous_const) hne
  have hint : Integrable (fun u : unitSphere (n + 1) => R ^ n •
      (sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u)) (cliffordCoordinates f (c + R • 𝔢 u))).comp
        ((fderiv ℝ G (c + R • 𝔢 u - x₀)).comp (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))))
      (sphereMeasure (n + 1)) :=
    integrable_sphereMeasure_of_continuous
      ((continuous_const (y := R ^ n)).smul (hSc.clm_comp (h2.clm_comp continuous_const)))
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.integral_apply hint, ballFluxMul, neg_smul,
    ← smul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, sphereMulCoord_apply, cliffordCoordinates_apply, smul_neg, neg_neg]
  rw [← cliffordMulCoord_apply, ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply,
    cliffordVectorCoord_apply]


/-! ## Balls with holes -/

/-- An open set of the coordinate model contains a closed Euclidean ball around each of its points. -/
theorem exists_euclideanClosedBall_subset {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ V) : ∃ ρ, 0 < ρ ∧ euclideanClosedBall x ρ ⊆ V := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV x hx
  refine ⟨δ / 2, by positivity, fun z hz => hball ?_⟩
  rw [mem_ball, dist_eq_norm]
  have : euclideanNorm (z - x) ≤ δ / 2 := hz
  exact lt_of_le_of_lt ((norm_le_euclideanNorm _).trans this) (by linarith)

theorem isClosed_euclideanClosedBall (c : EuclideanPoint (n + 1)) (R : ℝ) :
    IsClosed (euclideanClosedBall c R) :=
  isClosed_le (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

/-- The Cauchy kernel `y ↦ K(y − x)` is of class `C¹` and right monogenic off `x`. -/
theorem cliffordContDiffOn_cauchyKernel_sub (x : EuclideanPoint (n + 1)) :
    CliffordContDiffOn 1 (fun y => cauchyKernel (n + 1) (y - x)) {x}ᶜ := by
  unfold CliffordContDiffOn
  have : cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x)) =
      cliffordCoordinates (cauchyKernel (n + 1)) ∘ fun y => y - x := rfl
  rw [this]
  exact fun y hy => (((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel
    (sub_ne_zero.2 hy))).comp y (contDiffAt_id.sub contDiffAt_const)).of_le
    (by simp)).contDiffWithinAt

theorem smoothRightDirac_cauchyKernel_sub (x : EuclideanPoint (n + 1)) :
    EqOn (smoothRightDirac fun y => cauchyKernel (n + 1) (y - x)) 0 {x}ᶜ := fun y hy => by
  have : (fun y => cauchyKernel (n + 1) (y - x)) = fun y => cauchyKernel (n + 1) (y + -x) := by
    funext y; rw [sub_eq_add_neg]
  rw [this, smoothRightDirac_comp_add, ← sub_eq_add_neg]
  exact (smoothRightMonogenicOnNhd_cauchyKernel (y - x) (sub_ne_zero.2 hy)).2

/-- **The Cauchy integral formula on a ball with holes** [BDS82, 9.6, p. 54]: for `f` monogenic of class `C¹` on a
neighbourhood of the closed ball `|y − c| ≤ R` minus finitely many points `a_j`, surrounded by disjoint closed balls
`|y − a_j| ≤ r_j` inside it, and `x` in the ball outside them,
`f(x) = ∫_{|y−c|=R} E(y − x) dσ_y f(y) − ∑_j ∫_{|y−a_j|=r_j} E(y − x) dσ_y f(y)`. -/
theorem ballFluxMul_sub_sum_ballFluxMul_fundamentalSolution_sub {κ : Type*} (s : Finset κ)
    {c x : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R) {a : κ → EuclideanPoint (n + 1)} {r : κ → ℝ}
    (hr : ∀ j ∈ s, 0 < r j) (hin : ∀ j ∈ s, euclideanClosedBall (a j) (r j) ⊆ euclideanBall c R)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (euclideanClosedBall (a i) (r i)) (euclideanClosedBall (a j) (r j)))
    (hx : x ∈ euclideanBall c R) (hxa : ∀ j ∈ s, x ∉ euclideanClosedBall (a j) (r j))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R \ a '' s ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) :
    ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∑ j ∈ s, ballFluxMul (a j) (r j) (fun y => fundamentalSolution (n + 1) (y - x)) f =
        cliffordCoordinates f x := by
  classical
  have hxU : x ∈ U := hsub ⟨euclideanBall_subset_euclideanClosedBall c R hx, by
    rintro ⟨j, hj, rfl⟩
    refine hxa j hj (show euclideanNorm (a j - a j) ≤ r j from ?_)
    rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
      simp [euclideanNorm, euclideanNormSq]]
    exact (hr j hj).le⟩
  -- a small closed ball around `x` inside everything
  obtain ⟨W, hWdef⟩ : ∃ W : Set (EuclideanPoint (n + 1)),
      W = euclideanBall c R ∩ U ∩ ⋂ j ∈ s, (euclideanClosedBall (a j) (r j))ᶜ := ⟨_, rfl⟩
  have hW : IsOpen W := by
    rw [hWdef]
    exact ((isOpen_euclideanBall c R).inter hU).inter (isOpen_biInter_finset fun j _ =>
      (isClosed_euclideanClosedBall (a j) (r j)).isOpen_compl)
  have hxW : x ∈ W := by
    rw [hWdef]
    exact ⟨⟨hx, hxU⟩, mem_iInter₂.2 fun j hj => hxa j hj⟩
  obtain ⟨ρ, hρ, hρW⟩ := exists_euclideanClosedBall_subset hW hxW
  have hρB : euclideanClosedBall x ρ ⊆ euclideanBall c R := fun y hy => by
    have := hρW hy; rw [hWdef] at this; exact this.1.1
  have hρU : euclideanClosedBall x ρ ⊆ U := fun y hy => by
    have := hρW hy; rw [hWdef] at this; exact this.1.2
  have hρa : ∀ j ∈ s, Disjoint (euclideanClosedBall x ρ) (euclideanClosedBall (a j) (r j)) :=
    fun j hj => Set.disjoint_left.2 fun y hy => by
      have := hρW hy; rw [hWdef] at this; exact mem_iInter₂.1 this.2 j hj
  -- the residue theorem with `x` as one more point
  obtain ⟨a', ha'⟩ : ∃ a' : Option κ → EuclideanPoint (n + 1), a' = fun o => o.elim x a := ⟨_, rfl⟩
  obtain ⟨r', hr'⟩ : ∃ r' : Option κ → ℝ, r' = fun o => o.elim ρ r := ⟨_, rfl⟩
  have hres := ballFluxMul_eq_sum_ballFluxMul (Finset.insertNone s) hR (a := a') (r := r')
    (fun o ho => by
      cases o with
      | none => rw [hr']; exact hρ
      | some j => rw [hr']; exact hr j (Finset.some_mem_insertNone.1 ho))
    (fun o ho => by
      cases o with
      | none => rw [ha', hr']; exact hρB
      | some j => rw [ha', hr']; exact hin j (Finset.some_mem_insertNone.1 ho))
    (fun o ho o' ho' hne => by
      cases o with
      | none =>
        cases o' with
        | none => exact absurd rfl hne
        | some j => rw [ha', hr']; exact hρa j (Finset.some_mem_insertNone.1 ho')
      | some i =>
        cases o' with
        | none => rw [ha', hr']; exact (hρa i (Finset.some_mem_insertNone.1 ho)).symm
        | some j =>
          rw [ha', hr']
          exact hdisj i (Finset.some_mem_insertNone.1 ho) j (Finset.some_mem_insertNone.1 ho')
            fun h => hne (h ▸ rfl))
    (hU.inter isOpen_compl_singleton)
    (fun y hy => by
      refine ⟨hsub ⟨hy.1, ?_⟩, ?_⟩
      · rintro ⟨j, hj, rfl⟩
        exact hy.2 ⟨some j, Finset.some_mem_insertNone.2 hj, by rw [ha']; rfl⟩
      · intro h
        exact hy.2 ⟨none, Finset.none_mem_insertNone, by rw [ha', show y = x from h]; rfl⟩)
    (g := fun y => cauchyKernel (n + 1) (y - x))
    ((show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub x).mono inter_subset_right)
    ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).mono inter_subset_left)
    ((smoothRightDirac_cauchyKernel_sub x).mono inter_subset_right) (hD.mono inter_subset_left)
  rw [Finset.sum_insertNone] at hres
  subst ha' hr'
  simp only [Option.elim] at hres
  set σ := (sphereMeasure (n + 1)).real univ
  have h : (fun y => fundamentalSolution (n + 1) (y - x)) =
      fun y => (-σ⁻¹) • cauchyKernel (n + 1) (y - x) := by
    funext y; rfl
  have hloc := ballFluxMul_fundamentalSolution_sub (c := x) (x := x) (R := ρ)
    (show euclideanNorm (x - x) < ρ by
      rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
        simp [euclideanNorm, euclideanNormSq]]; exact hρ) hU hρU hf hD
  rw [← hloc, h, ballFluxMul_smul_left, ballFluxMul_smul_left, hres]
  simp only [ballFluxMul_smul_left, ← Finset.smul_sum]
  rw [← smul_sub, add_sub_cancel_right]


/-! ## Outside the ball -/

/-- `∫_{|y−c|=R} K(y − x) dσ_y f(y) = ∫_{|y−c|<R} K(y − x) D f(y) dy` for `x` outside the closed ball and `f` of
class `C¹` near it. -/
theorem ballFluxMul_cauchyKernel_sub_of_notMem {c x : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hx : x ∉ euclideanClosedBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    ballFluxMul c R (fun y => cauchyKernel (n + 1) (y - x)) f =
      ∫ y in euclideanBall c R, cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hsubV : euclideanClosedBall c R ⊆ U ∩ {x}ᶜ := fun y hy => ⟨hsub hy, fun h => hx (h ▸ hy)⟩
  rw [ballFluxMul_eq_integral hR (hU.inter isOpen_compl_singleton) hsubV
    ((show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub x).mono inter_subset_right)
    ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).mono inter_subset_left)]
  refine setIntegral_congr_fun (measurableSet_euclideanBall c R) fun y hy => ?_
  simp [cliffordCoordinates_apply,
    smoothRightDirac_cauchyKernel_sub x (hsubV (euclideanBall_subset_euclideanClosedBall c R hy)).2]

/-- **The Cauchy–Pompeiu formula outside the ball** [BDS82, 9.5, p. 53]:
`∫_{|y−c|=R} E(y − x) dσ_y f(y) − ∫_{|y−c|<R} E(y − x) D f(y) dy = 0` for `x` outside the closed ball and `f` of
class `C¹` near it; `0` for `f` monogenic. -/
theorem ballFluxMul_fundamentalSolution_sub_of_notMem {c x : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hx : x ∉ euclideanClosedBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in euclideanBall c R,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y = 0 := by
  set σ := (sphereMeasure (n + 1)).real univ
  have h : (fun y => fundamentalSolution (n + 1) (y - x)) =
      fun y => (-σ⁻¹) • cauchyKernel (n + 1) (y - x) := by
    funext y; rfl
  have hint : ∫ y in euclideanBall c R,
      cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y =
      (-σ⁻¹) • ∫ y in euclideanBall c R,
        cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
    rw [← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp [cliffordCoordinates_apply, fundamentalSolution, σ]
  rw [hint, h, ballFluxMul_smul_left, ballFluxMul_cauchyKernel_sub_of_notMem hR hx hU hsub hf, sub_self]


/-! ## Right monogenic functions -/

/-- Reversion turns the flux `∫_{|y−c|=R} f dσ` into `∫_{|y−c|=R} dσ f̃`, `f̃` the reverse of `f`. -/
theorem ballFluxMul_smoothReverse (c : EuclideanPoint (n + 1)) (R : ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul c R (fun _ => 1) (smoothReverse f) = reverseCoordEquiv (n + 1) (ballFluxMul c R f fun _ => 1) := by
  rw [ballFluxMul, ballFluxMul, ← (reverseCoordEquiv (n + 1)).integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [reverseCoordEquiv, cliffordCoordinates_apply, smoothReverse]
  rw [show ∀ a, LinearEquiv.ofInvolutive (CliffordAlgebra.reverse (Q := euclideanQuadraticForm (n + 1)))
      (fun a => CliffordAlgebra.reverse_reverse a) a = CliffordAlgebra.reverse a from fun _ => rfl,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι]

/-- **Morera's theorem with spheres for right monogenic functions** [BDS82, 10.4, p. 63], `n ≥ 2`: `f` continuous on
an open `U` with `∫_{|y−c|=ρ} f dσ = 0` for every closed ball `|y − c| ≤ ρ` in `U` is right monogenic there. -/
theorem smoothRightMonogenicOnNhd_of_ballFluxMul_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hflux : ∀ c ρ, 0 < ρ → euclideanClosedBall c ρ ⊆ U → ballFluxMul c ρ f (fun _ => 1) = 0) :
    SmoothRightMonogenicOnNhd f U := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse]
  refine smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hU ?_ fun c ρ hρ hsub => ?_
  · rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).continuous.comp_continuousOn hf
  · rw [ballFluxMul_smoothReverse, hflux c ρ hρ hsub, map_zero]


/-! ## Under Morera's hypotheses -/

/-- **Right monogenic weights under Morera's hypotheses, with spheres** [BDS82, 10.2, p. 60], `n ≥ 2`: for `f`
continuous on an open `U` with vanishing flux through every sphere bounding a closed ball in `U`,
`∫_{|y−c|=R} h dσ f = 0` for every closed ball `|y − c| ≤ R` in `U` and `h` right monogenic of class `C¹` on `U`. -/
theorem ballFluxMul_eq_zero_of_ballFluxMul_eq_zero (hn : 2 ≤ n + 1) {c : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 < R) {h f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hh : CliffordContDiffOn 1 h U) (hDh : EqOn (smoothRightDirac h) 0 U)
    (hf : ContinuousOn (cliffordCoordinates f) U)
    (hflux : ∀ c ρ, 0 < ρ → euclideanClosedBall c ρ ⊆ U → ballFluxMul c ρ (fun _ => 1) f = 0) :
    ballFluxMul c R h f = 0 := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1
    (smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hU hf hflux)
  exact ballFluxMul_eq_zero hR hU hsub hh (hs.cliffordContDiffOn 1) hDh hD

/-- **The Cauchy integral formula on a ball under Morera's hypotheses** [BDS82, 10.3, pp. 62–63], `n ≥ 2`: for `f`
continuous on an open `U` with vanishing flux through every sphere bounding a closed ball in `U`,
`f(x) = ∫_{|y−c|=R} E(y − x) dσ_y f(y)` for every closed ball `|y − c| ≤ R` in `U` and `x` inside it. -/
theorem ballFluxMul_fundamentalSolution_sub_of_ballFluxMul_eq_zero (hn : 2 ≤ n + 1)
    {c x : EuclideanPoint (n + 1)} {R : ℝ} (hx : x ∈ euclideanBall c R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hflux : ∀ c ρ, 0 < ρ → euclideanClosedBall c ρ ⊆ U → ballFluxMul c ρ (fun _ => 1) f = 0) :
    ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1
    (smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hU hf hflux)
  exact ballFluxMul_fundamentalSolution_sub hx hU hsub (hs.cliffordContDiffOn 1) hD


/-! ## The Cauchy integral off the sphere -/

/-- `x ↦ K(x − y) a` is of class `C¹` off `y`, for a constant `a`. -/
theorem cliffordContDiffOn_cauchyKernel_sub_mul (y : EuclideanPoint (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)) :
    CliffordContDiffOn 1 (fun x => cauchyKernel (n + 1) (x - y) * a) {y}ᶜ := by
  unfold CliffordContDiffOn
  have h : cliffordCoordinates (fun x => cauchyKernel (n + 1) (x - y) * a) =
      fun x => ((𝕄).flip (𝔈 a)) (cliffordCoordinates (fun x => cauchyKernel (n + 1) (x - y)) x) := by
    funext x
    simp [cliffordCoordinates_apply, cliffordMulCoord_apply]
  rw [h]
  exact ((𝕄).flip (𝔈 a)).contDiff.comp_contDiffOn (cliffordContDiffOn_cauchyKernel_sub y)

/-- `x ↦ K(x − y) a` is left monogenic off `y`, for a constant `a`. -/
theorem smoothDirac_cauchyKernel_sub_mul (y : EuclideanPoint (n + 1)) (a : EuclideanCliffordAlgebra (n + 1)) :
    EqOn (smoothDirac fun x => cauchyKernel (n + 1) (x - y) * a) 0 {y}ᶜ := fun x hx => by
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun x => cauchyKernel (n + 1) (x - y)) x :=
    ((show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub y).differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds hx)
  rw [smoothDirac_mul_const_apply hd]
  have : (fun x => cauchyKernel (n + 1) (x - y)) = fun x => cauchyKernel (n + 1) (x + -y) := by
    funext x; rw [sub_eq_add_neg]
  rw [this, smoothDirac_comp_add, ← sub_eq_add_neg,
    smoothDirac_cauchyKernel (sub_ne_zero.2 hx), zero_mul, Pi.zero_apply]

/-- **The Cauchy integral of continuous data on a sphere is monogenic off the sphere**, `n ≥ 2`: for `f` continuous
on `|y − c| = R`, `x ↦ ∫_{|y−c|=R} E(y − x) dσ_y f(y)` is monogenic on `|x − c| ≠ R`. By Morera's theorem with
spheres: its flux through a small sphere is, by Fubini, the integral over `|y − c| = R` of the fluxes of
`x ↦ E(y − x) ω f(y)`, which vanish by Cauchy's theorem. -/
theorem smoothMonogenicOnNhd_ballFluxMul_fundamentalSolution (hn : 2 ≤ n + 1) {c : EuclideanPoint (n + 1)}
    {R : ℝ} (hR : 0 < R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R}) :
    SmoothMonogenicOnNhd (fun x => (𝔈).symm (ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f))
      {x | euclideanNorm (x - c) ≠ R} := by
  obtain ⟨U, hUdef⟩ : ∃ U : Set (EuclideanPoint (n + 1)), U = {x | euclideanNorm (x - c) ≠ R} := ⟨_, rfl⟩
  rw [← hUdef]
  have hU : IsOpen U := by
    rw [hUdef]; exact isOpen_ne_fun (continuous_euclideanNorm.comp (continuous_id.sub continuous_const))
      continuous_const
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hE : ∀ x y, fundamentalSolution (n + 1) (y - x) = σ⁻¹ • cauchyKernel (n + 1) (x - y) := fun x y => by
    rw [fundamentalSolution, ← neg_sub x y, cauchyKernel_neg, smul_neg, neg_smul, neg_neg, hσdef]
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      Φ = fun x => (𝔈).symm (ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f) := ⟨_, rfl⟩
  rw [← hΦdef]
  -- the integrand, jointly continuous off the sphere
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hpS : ∀ u : unitSphere (n + 1), euclideanNorm (c + R • 𝔢 u - c) = R := fun u =>
    euclideanNorm_sphere_point hR.le u
  have hpU : ∀ u : unitSphere (n + 1), c + R • 𝔢 u ∉ U := fun u h => by
    rw [hUdef] at h; exact h (hpS u)
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hfy : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (c + R • 𝔢 u) :=
    hf.comp_continuous hp hpS
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates (cauchyKernel (n + 1)) := ⟨_, rfl⟩
  have hGc : ContinuousOn G {0}ᶜ := fun z hz => by
    rw [hGdef]
    exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).continuousAt.continuousWithinAt
  obtain ⟨H, hHdef⟩ : ∃ H : EuclideanPoint (n + 1) → unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1),
      H = fun x (u : unitSphere (n + 1)) => R ^ n • 𝕄 (𝕄 (σ⁻¹ • G (x - (c + R • 𝔢 u))) (cliffordVectorCoord (n + 1) (𝔢 u)))
        (cliffordCoordinates f (c + R • 𝔢 u)) := ⟨_, rfl⟩
  have hHc : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) => H q.1 q.2) (U ×ˢ univ) := by
    rw [hHdef]
    have h1 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) => G (q.1 - (c + R • 𝔢 q.2)))
        (U ×ˢ univ) :=
      hGc.comp (continuous_fst.sub (hp.comp continuous_snd)).continuousOn fun q hq h =>
        hpU q.2 (by rw [show c + R • 𝔢 q.2 = q.1 from (sub_eq_zero.1 h).symm]; exact hq.1)
    have h2 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        σ⁻¹ • G (q.1 - (c + R • 𝔢 q.2))) (U ×ˢ univ) := (continuousOn_const (c := σ⁻¹)).smul h1
    have h3 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        𝕄 (σ⁻¹ • G (q.1 - (c + R • 𝔢 q.2))) (cliffordVectorCoord (n + 1) (𝔢 q.2))) (U ×ˢ univ) :=
      ((𝕄).continuous.comp_continuousOn h2).clm_apply (hv.comp continuous_snd).continuousOn
    have h4 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        𝕄 (𝕄 (σ⁻¹ • G (q.1 - (c + R • 𝔢 q.2))) (cliffordVectorCoord (n + 1) (𝔢 q.2)))
          (cliffordCoordinates f (c + R • 𝔢 q.2))) (U ×ˢ univ) :=
      ((𝕄).continuous.comp_continuousOn h3).clm_apply (hfy.comp continuous_snd).continuousOn
    exact (continuousOn_const (c := R ^ n)).smul h4
  have hΦc : ∀ x, cliffordCoordinates Φ x = ∫ u, H x u ∂sphereMeasure (n + 1) := fun x => by
    rw [hΦdef, hHdef]
    change 𝔈 ((𝔈).symm _) = _
    rw [LinearEquiv.apply_symm_apply, ballFluxMul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [ballFluxMul_integrand_eq]
    congr 3
    rw [cliffordCoordinates_apply, hE, map_smul, hGdef, cliffordCoordinates_apply]
  -- continuity off the sphere
  have hcont : ContinuousOn (cliffordCoordinates Φ) U := by
    rw [show cliffordCoordinates Φ = fun x => ∫ u, H x u ∂sphereMeasure (n + 1) from funext hΦc]
    have := hU.locallyCompactSpace
    have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure (n + 1))
      (f := fun (x : U) (u : unitSphere (n + 1)) => H x u)
      (hHc.comp_continuous (continuous_subtype_val.prodMap continuous_id) fun q => ⟨q.1.2, trivial⟩)
      isCompact_univ
    have h' : Continuous fun x : U => ∫ u, H x u ∂sphereMeasure (n + 1) := by
      simpa [Measure.restrict_univ] using h
    exact continuousOn_iff_continuous_domRestrict.2 h'
  refine smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hU hcont fun c' ρ hρ hsub => ?_
  -- the flux through a small sphere, by Fubini
  have hp' : Continuous fun u : unitSphere (n + 1) => c' + ρ • 𝔢 u := by fun_prop
  have hp'U : ∀ u' : unitSphere (n + 1), c' + ρ • 𝔢 u' ∈ U := fun u' =>
    hsub (show euclideanNorm _ ≤ ρ by rw [euclideanNorm_sphere_point hρ.le u'])
  obtain ⟨J, hJdef⟩ : ∃ J : unitSphere (n + 1) → unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1),
      J = fun (u' u : unitSphere (n + 1)) => ρ ^ n • 𝕄 (cliffordVectorCoord (n + 1) (𝔢 u')) (H (c' + ρ • 𝔢 u') u) := ⟨_, rfl⟩
  have hJc : Continuous (Function.uncurry J) := by
    rw [hJdef]
    show Continuous fun q : unitSphere (n + 1) × unitSphere (n + 1) =>
      ρ ^ n • 𝕄 (cliffordVectorCoord (n + 1) (𝔢 q.1)) (H (c' + ρ • 𝔢 q.1) q.2)
    have h1 : Continuous fun q : unitSphere (n + 1) × unitSphere (n + 1) => H (c' + ρ • 𝔢 q.1) q.2 :=
      hHc.comp_continuous ((hp'.comp continuous_fst).prodMk continuous_snd) fun q => ⟨hp'U q.1, trivial⟩
    exact (continuous_const (y := ρ ^ n)).smul (((𝕄).continuous.comp (hv.comp continuous_fst)).clm_apply h1)
  have hJi : Integrable (Function.uncurry J) ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) :=
    hJc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hflux1 : ballFluxMul c' ρ (fun _ => 1) Φ = ∫ u', ∫ u, J u' u ∂sphereMeasure (n + 1) ∂sphereMeasure (n + 1) := by
    unfold ballFluxMul
    refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
    have hint : Integrable (fun u => H (c' + ρ • 𝔢 u') u) (sphereMeasure (n + 1)) :=
      integrable_sphereMeasure_of_continuous (hHc.comp_continuous (continuous_const.prodMk continuous_id)
        fun u => ⟨hp'U u', trivial⟩)
    simp only [hJdef]
    rw [integral_smul, ContinuousLinearMap.integral_comp_comm _ hint, ← hΦc]
    simp [cliffordCoordinates_apply, cliffordVectorCoord_apply, cliffordMulCoord_apply]
  rw [hflux1, integral_integral_swap hJi]
  refine (integral_congr_ae (Eventually.of_forall fun u => ?_)).trans (integral_zero _ _)
  -- for fixed `y` on the sphere, the flux of `x ↦ E(y − x) ω f(y)` vanishes
  obtain ⟨y, hy⟩ : ∃ y, y = c + R • 𝔢 u := ⟨_, rfl⟩
  have hsubV : euclideanClosedBall c' ρ ⊆ {y}ᶜ := fun x hx h => by
    rw [show x = y from h, hy] at hx; exact hpU u (hsub hx)
  have hzero := ballFluxMul_eq_zero hρ isOpen_compl_singleton hsubV
    (g := fun _ => 1) (f := fun x => cauchyKernel (n + 1) (x - y) *
      (σ⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) * f y)))
    (by unfold CliffordContDiffOn; exact contDiffOn_const) (cliffordContDiffOn_cauchyKernel_sub_mul y _)
    (fun _ _ => by simp [smoothRightDirac, smoothPartial_const]) (smoothDirac_cauchyKernel_sub_mul y _)
  show ∫ u', J u' u ∂sphereMeasure (n + 1) = 0
  rw [← smul_zero (R ^ n), ← hzero, ballFluxMul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
  rw [hJdef, hHdef, hy]
  simp only [cliffordCoordinates_apply, cliffordVectorCoord_apply, map_smul, one_mul, smul_comm (R ^ n)]
  rw [hGdef, cliffordCoordinates_apply, FunLike.coe_smul, Pi.smul_apply, cliffordMulCoord_apply,
    ← (𝔈).map_smul σ⁻¹, cliffordMulCoord_apply,
    cliffordMulCoord_apply]
  congr 3
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]


/-- **The Cauchy integral vanishes at infinity**: for `f` continuous on `|y − c| = R`,
`∫_{|y−c|=R} E(y − x) dσ_y f(y) → 0` as `x → ∞`, as `O(|x|^{−n})`. -/
theorem tendsto_ballFluxMul_fundamentalSolution_cocompact (hn : 2 ≤ n + 1) {c : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 ≤ R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R}) :
    Tendsto (fun x => ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f) (cocompact _) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le (n + 1)
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hσ : 0 < σ := hσdef ▸ sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hfy : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (c + R • 𝔢 u) :=
    hf.comp_continuous hp fun u => euclideanNorm_sphere_point hR u
  obtain ⟨BV₀, hBV₀⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  obtain ⟨BF₀, hBF₀⟩ := isCompact_univ.exists_bound_of_continuousOn hfy.continuousOn
  obtain ⟨BV, hBVdef⟩ : ∃ BV, BV = max BV₀ 0 := ⟨_, rfl⟩
  obtain ⟨BF, hBFdef⟩ : ∃ BF, BF = max BF₀ 0 := ⟨_, rfl⟩
  have hBV : ∀ u ∈ (univ : Set (unitSphere (n + 1))), ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ ≤ BV :=
    fun u hu => hBVdef ▸ le_max_of_le_left (hBV₀ u hu)
  have hBF : ∀ u ∈ (univ : Set (unitSphere (n + 1))), ‖cliffordCoordinates f (c + R • 𝔢 u)‖ ≤ BF :=
    fun u hu => hBFdef ▸ le_max_of_le_left (hBF₀ u hu)
  have hBV0 : 0 ≤ BV := hBVdef ▸ le_max_right _ _
  have hBF0 : 0 ≤ BF := hBFdef ▸ le_max_right _ _
  obtain ⟨e, hedef⟩ : ∃ e, e = euclideanNorm c + R := ⟨_, rfl⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = ‖R ^ n‖ * (‖𝕄‖ * ‖𝕄‖ * (σ⁻¹ * C) * BV * BF) * σ := ⟨_, rfl⟩
  have hbound : ∀ x : EuclideanPoint (n + 1), e + 1 < ‖x‖ →
      ‖ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) f‖ ≤ K * (‖x‖ - e) ^ (-(n : ℝ)) := by
    intro x hx
    have ht : 0 < ‖x‖ - e := by linarith
    have hdist : ∀ u : unitSphere (n + 1), ‖x‖ - e ≤ euclideanNorm (c + R • 𝔢 u - x) := fun u => by
      have h1 := euclideanNorm_add_le' (x - (c + R • 𝔢 u)) (c + R • 𝔢 u - c)
      have h2 := euclideanNorm_add_le' (x - c) c
      rw [show x - (c + R • 𝔢 u) + (c + R • 𝔢 u - c) = x - c by abel, euclideanNorm_sphere_point hR u] at h1
      rw [sub_add_cancel] at h2
      have h3 : euclideanNorm (x - (c + R • 𝔢 u)) = euclideanNorm (c + R • 𝔢 u - x) := by
        rw [euclideanNorm, euclideanNorm, euclideanNormSq_sub_comm]
      have h4 := norm_le_euclideanNorm x
      rw [hedef]; linarith
    refine (norm_ballFluxMul_le (M := ‖𝕄‖ * ‖𝕄‖ * (σ⁻¹ * C * (‖x‖ - e) ^ (-(n : ℝ))) * BV * BF)
      fun u => ?_).trans (le_of_eq (by rw [hKdef, ← hσdef]; ring))
    have hG : ‖cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x)) (c + R • 𝔢 u)‖ ≤
        σ⁻¹ * C * (‖x‖ - e) ^ (-(n : ℝ)) := by
      have hpos : 0 < euclideanNorm (c + R • 𝔢 u - x) := ht.trans_le (hdist u)
      rw [cliffordCoordinates_apply, fundamentalSolution, map_smul, norm_smul, norm_neg, norm_inv,
        Real.norm_of_nonneg (by rw [← hσdef]; exact hσ.le), ← hσdef, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hσ.le)
      refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
      rw [show (1 : ℝ) - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]
      exact Real.rpow_le_rpow_of_nonpos ht (hdist u) (by simp)
    calc ‖𝕄 (𝕄 (cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x)) (c + R • 𝔢 u))
          (cliffordVectorCoord (n + 1) (𝔢 u))) (cliffordCoordinates f (c + R • 𝔢 u))‖
        ≤ ‖𝕄‖ * (‖𝕄‖ * ‖cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x)) (c + R • 𝔢 u)‖ *
          ‖cliffordVectorCoord (n + 1) (𝔢 u)‖) * ‖cliffordCoordinates f (c + R • 𝔢 u)‖ := by
          refine ((𝕄).le_opNorm₂ _ _).trans ?_
          gcongr
          exact (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * (‖𝕄‖ * (σ⁻¹ * C * (‖x‖ - e) ^ (-(n : ℝ))) * BV) * BF := by
          gcongr
          · exact hBV u trivial
          · exact hBF u trivial
      _ = _ := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  have hnorm : Tendsto (fun x : EuclideanPoint (n + 1) => ‖x‖) (cocompact _) atTop := tendsto_norm_cocompact_atTop
  have hlim : Tendsto (fun x : EuclideanPoint (n + 1) => K * (‖x‖ - e) ^ (-(n : ℝ))) (cocompact _) (𝓝 0) := by
    have h1 := (tendsto_rpow_neg_atTop (y := (n : ℝ)) (by exact_mod_cast (show 0 < n by omega))).comp
      ((tendsto_atTop_add_const_right _ (-e) tendsto_id).comp hnorm)
    simpa [sub_eq_add_neg] using h1.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hnorm.eventually (eventually_gt_atTop (e + 1))] with x hx
  exact hbound x hx


/-! ## Right monogenic functions: the Cauchy formula -/

/-- Reversion turns `∫_{|y−c|=R} g dσ f` into `∫_{|y−c|=R} f̃ dσ g̃`. -/
theorem ballFluxMul_smoothReverse_smoothReverse (c : EuclideanPoint (n + 1)) (R : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ballFluxMul c R (smoothReverse f) (smoothReverse g) = reverseCoordEquiv (n + 1) (ballFluxMul c R g f) := by
  rw [ballFluxMul, ballFluxMul, ← (reverseCoordEquiv (n + 1)).integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [reverseCoordEquiv, cliffordCoordinates_apply, smoothReverse]
  rw [show ∀ a, LinearEquiv.ofInvolutive (CliffordAlgebra.reverse (Q := euclideanQuadraticForm (n + 1)))
      (fun a => CliffordAlgebra.reverse_reverse a) a = CliffordAlgebra.reverse a from fun _ => rfl,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, mul_assoc]

/-- **The Cauchy integral formula on a ball for right monogenic functions** [BDS82, 9.6, p. 54]: for `f` right
monogenic of class `C¹` near the closed ball and `x` inside, `f(x) = ∫_{|y−c|=R} f(y) dσ_y E(y − x)`. -/
theorem ballFluxMul_fundamentalSolution_sub_right {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothRightDirac f) 0 U) :
    ballFluxMul c R f (fun y => fundamentalSolution (n + 1) (y - x)) = cliffordCoordinates f x := by
  have hfc : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  have hg : CliffordContDiffOn 1 (smoothReverse f) U := by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv (n + 1)).contDiff.comp_contDiffOn hfc
  have hDg : EqOn (smoothDirac (smoothReverse f)) 0 U := fun y hy => by
    have hd : DifferentiableAt ℝ (cliffordCoordinates f) y :=
      (hfc.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hy)
    have h := smoothRightDirac_apply_eq_reverse hd
    rw [hD hy, Pi.zero_apply] at h
    have h' := congrArg CliffordAlgebra.reverse h
    rw [CliffordAlgebra.reverse_reverse, map_zero] at h'
    exact h'.symm
  have hE : smoothReverse (fun y => fundamentalSolution (n + 1) (y - x)) =
      fun y => fundamentalSolution (n + 1) (y - x) := by
    funext y
    have := congrFun (smoothReverse_cauchyKernel (n := n + 1)) (y - x)
    simp only [smoothReverse] at this ⊢
    rw [fundamentalSolution, map_smul, this]
  have h := ballFluxMul_fundamentalSolution_sub hx hU hsub hg hDg
  have h2 := ballFluxMul_smoothReverse_smoothReverse c R (fun y => fundamentalSolution (n + 1) (y - x))
    (smoothReverse f)
  rw [smoothReverse_smoothReverse, hE, h, cliffordCoordinates_smoothReverse] at h2
  rw [h2, Function.comp_apply]
  exact (reverseCoordEquiv (n + 1)).injective.eq_iff.1 (by
    simp [reverseCoordEquiv, cliffordCoordinates_apply]
    exact CliffordAlgebra.reverse_reverse _)


end CliffordAnalysis
