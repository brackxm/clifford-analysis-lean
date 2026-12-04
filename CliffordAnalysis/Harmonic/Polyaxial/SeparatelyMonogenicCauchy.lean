/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyBall
public import CliffordAnalysis.Smooth.SeparatelyMonogenic

/-!
# Cauchy's integral formula on products of balls for separately monogenic functions

[DSS92, II.3.2, p. 244] splits `ℝᵐ = ℝ^{m₁} × ⋯ × ℝ^{m_n}`, calls `f` separately monogenic when
`∂_{x_j} f = 0` on every slice in the `j`-th block [DSS92, II.3.1, Definition 3.1.1, p. 243], and
obtains, "by applying Cauchy's Integral Formula repeatedly", **Theorem 3.2.2** [DSS92, II.3.2,
Theorem 3.2.2, pp. 244–245]:

`f(x) = ∫_{∏ ∂Σ_j} (∏_j E_j(y_j − x_j) dσ_j(y)) f(y)`,  `E_j(x_j) = x̄_j/(A_{m_j} |x_j|^{m_j})`.

This file proves it for two factors that are balls, along the source's route.

* Values: a finite-dimensional real normed space `W` on which each block's Clifford algebra
  `Cl_{0,m_j}` acts through an algebra homomorphism `ρ_j : Cl_{0,m_j} → End W` (the source's `V`,
  a module over `Cl_{0,m}` restricted to the block subalgebras). The block Dirac operator is
  `∂_{x_j} f = ∑ₖ ρ_j(e_k) ∂_k f` (`actDirac`) and the flux through the sphere `|y − c| = R` is
  `∫_{|y−c|=R} g dσ_y f = R^{m−1} ∫_{S^{m−1}} ρ(g(c + Rω) ω) f(c + Rω) dσ(ω)` (`actFlux`), the
  library's `ballFluxMul` with the product acting on `W`.
* **The Cauchy integral formula for one block** (`actFlux_fundamentalSolution_sub`):
  `f(x) = ∫_{|y−c|=R} E(y − x) dσ_y f(y)` for `f` of class `C¹` near the closed ball with
  `∂_x f = 0`, from the Cauchy–Pompeiu formula on a ball [BDS82, 9.5, p. 53]
  (`cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub`) applied to the scalar coordinates
  of `f` in a basis of `W`: summed against the basis, the volume terms add up to
  `∫ ρ(E(y − x)) ∂_x f(y) dy = 0`.
* **Theorem 3.2.2 for `B(c₁, R₁) × B(c₂, R₂)`** (`actFlux_actFlux_fundamentalSolution_sub`): for
  `f` separately monogenic on an open `Ω ⊇ B̄(c₁, R₁) × B̄(c₂, R₂)` (`IsSeparatelyMonogenicPairOn`)
  and `x = (x₁, x₂)` in the open product,
  `f(x) = ∫_{|y₁−c₁|=R₁} E₁(y₁ − x₁) dσ₁ (∫_{|y₂−c₂|=R₂} E₂(y₂ − x₂) dσ₂ f(y₁, y₂))`, the
  one-block formula in `x₁` at `x₂` and then in `x₂` at every `y₁` of the first sphere, on a product
  `U₁ × U₂ ⊆ Ω` given by the tube lemma; and, for `f` jointly continuous on the closed product,
  as one integral over `S^{m₁−1} × S^{m₂−1}` with the product measure
  (`eq_integral_prod_fundamentalSolution_sub`),
  `f(x) = ∫ R₁^{m₁−1} R₂^{m₂−1} ρ₁(E₁(y₁ − x₁) ω₁) ρ₂(E₂(y₂ − x₂) ω₂) f(y₁, y₂) dσ(ω₁) dσ(ω₂)`.
* The source's setting `V = Cl_{0,m}`, `m = m₁ + m₂`: `ρ₁`, `ρ₂` are left multiplication through
  the block embeddings `Cl_{0,m₁}, Cl_{0,m₂} → Cl_{0,m}`, `e_k ↦ e_k`, `e_k ↦ e_{m₁+k}`
  (`blockLeftAction`, `blockRightAction`), and `actDirac` is then `∑_{k ∈ M_j} e_k ∂_k`, the
  source's `∂_{x_j}` (`actDirac_blockLeftAction`, `actDirac_blockRightAction`).

Deviations from the source. Two factors, not `n`; the domains `Σ_j` are balls rather than compact
oriented manifolds with boundary. The source does not ask `f` to be `C¹` (its Theorem 3.2.1, via
Siciak's theorem, gives real analyticity); here `f` is assumed `C¹` in each block separately, and
for the single integral over the product of spheres also jointly continuous on the closed product,
while the iterated form needs no joint regularity. The source's `V` (a spinor space) is any
finite-dimensional real normed space with the two block actions, and the values in `V = Cl_{0,m}`
are taken in coordinates. `E(x) = x̄/(A_m |x|^m)` is `fundamentalSolution`; the surface element
`dσ_y = ω R^{m−1} dσ(ω)` is the parametrization of `ballFluxMul`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

section OneBlock

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The Dirac operator `∂_x f = ∑ₖ e_k ∂_k f` of one block, `e_k` acting on `W` through `ρ`
([DSS92, II.3.1, (iv), p. 243]). -/
def actDirac (ρ : EuclideanCliffordAlgebra n →ₐ[ℝ] Module.End ℝ W) (f : EuclideanPoint n → W)
    (x : EuclideanPoint n) : W :=
  ∑ i, ρ (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
    (coordPartial i f x)

/-- The flux `∫_{|y − c| = R} g dσ_y f = R^n ∫_{S^n} ρ(g(c + Rω) ω) f(c + Rω) dσ(ω)` of the
pair `g`, `f`, the product `g dσ f` acting on `W` through `ρ`: `ballFluxMul` for `W`-valued `f`. -/
def actFlux (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    (c : EuclideanPoint (n + 1)) (R : ℝ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (f : EuclideanPoint (n + 1) → W) : W :=
  ∫ u, R ^ n • ρ (g (c + R • euclideanSpaceEquiv (n + 1) u) *
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) u))
    (f (c + R • euclideanSpaceEquiv (n + 1) u)) ∂sphereMeasure (n + 1)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem differentiableAt_comp_update {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : EuclideanPoint n → V} {y : EuclideanPoint n} (hf : DifferentiableAt ℝ f y) (i : Fin n) :
    DifferentiableAt ℝ (fun t => f (Function.update y i t)) (y i) :=
  (by rwa [Function.update_eq_self] : DifferentiableAt ℝ f (Function.update y i (y i))).comp (y i)
    (hasDerivAt_update y i (y i)).differentiableAt

theorem coordPartial_clm_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : W →L[ℝ] V) {f : EuclideanPoint n → W} {y : EuclideanPoint n}
    (hf : DifferentiableAt ℝ f y) (i : Fin n) :
    coordPartial i (fun z => L (f z)) y = L (coordPartial i f y) :=
  (L.hasFDerivAt.comp_hasDerivAt (y i) (differentiableAt_comp_update hf i).hasDerivAt).deriv

theorem smoothPartial_algebraMap {g : EuclideanPoint n → ℝ} {y : EuclideanPoint n} (i : Fin n)
    (hd : DifferentiableAt ℝ (fun t => g (Function.update y i t)) (y i)) :
    smoothPartial i (fun z => algebraMap ℝ (EuclideanCliffordAlgebra n) (g z)) y =
      algebraMap ℝ (EuclideanCliffordAlgebra n) (coordPartial i g y) := by
  have h : (fun s => deriv (fun t => euclideanCliffordCoordinateEquiv n
      (algebraMap ℝ (EuclideanCliffordAlgebra n) (g (Function.update y i t))) s) (y i)) =
      euclideanCliffordCoordinateEquiv n
        (algebraMap ℝ (EuclideanCliffordAlgebra n) (coordPartial i g y)) := by
    funext s
    simp only [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, smul_eq_mul]
    exact deriv_mul_const hd _
  simp only [smoothPartial]
  rw [h, LinearEquiv.symm_apply_apply]


omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
theorem cliffordCoordinates_fundamentalSolution_sub (x y : EuclideanPoint n) :
    cliffordCoordinates (fun y => fundamentalSolution n (y - x)) y =
      (-((sphereMeasure n).real univ)⁻¹) • cliffordCoordinates (cauchyKernel n) (y - x) := by
  simp [cliffordCoordinates_apply, fundamentalSolution]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- `y ↦ E(y − x) g(y)` is integrable on a compact set where `g` is continuous. -/
theorem integrableOn_fundamentalSolution_sub_mul {x : EuclideanPoint n}
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {K : Set (EuclideanPoint n)}
    (hK : IsCompact K) (hg : ContinuousOn (cliffordCoordinates g) K) :
    IntegrableOn (fun y => cliffordCoordinates (fun y => fundamentalSolution n (y - x) * g y) y)
      K := by
  have hK' : IsCompact ((fun y => y - x) '' K) := hK.image (continuous_id.sub continuous_const)
  have hloc :=
    (locallyIntegrable_cliffordCoordinates_cauchyKernel (n := n)).integrableOn_isCompact hK'
  have hKer : IntegrableOn (fun y => cliffordCoordinates (cauchyKernel n) (y - x)) K :=
    (((measurePreserving_sub_right volume x).integrableOn_comp_preimage
      (measurableEmbedding_subRight x)).2 hloc).mono_set (subset_preimage_image _ _)
  have hE : IntegrableOn (fun y => cliffordCoordinates (fun y => fundamentalSolution n (y - x)) y)
      K := by
    simp only [cliffordCoordinates_fundamentalSolution_sub]
    exact hKer.smul (-((sphereMeasure n).real univ)⁻¹ : ℝ)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
  have hmeas := (cliffordMulCoord n).aestronglyMeasurable_comp₂ hE.aestronglyMeasurable
    (hg.aestronglyMeasurable hK.measurableSet)
  have heq : (fun y => cliffordCoordinates (fun y => fundamentalSolution n (y - x) * g y) y) =
      fun y => cliffordMulCoord n
        (cliffordCoordinates (fun y => fundamentalSolution n (y - x)) y)
        (cliffordCoordinates g y) := by
    funext y
    simp only [cliffordCoordinates_apply, cliffordMulCoord_apply]
  rw [heq]
  refine Integrable.mono' (hE.norm.const_mul (‖cliffordMulCoord n‖ * M)) hmeas ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
  rw [mul_right_comm]
  gcongr
  exact hM y hy

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- `E(· − x)` is continuous off `x`. -/
theorem continuousOn_fundamentalSolution_sub (x : EuclideanPoint n) :
    ContinuousOn (cliffordCoordinates fun y => fundamentalSolution n (y - x)) {y | y ≠ x} := by
  intro y hy
  have h1 : ContinuousAt (cliffordCoordinates (cauchyKernel n)) (y - x) :=
    (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel (sub_ne_zero.2 hy))).continuousAt
  exact (((h1.comp_of_eq (continuousAt_id.sub continuousAt_const) rfl).const_smul
    (-((sphereMeasure n).real univ)⁻¹ : ℝ)).congr (Eventually.of_forall fun y =>
      (cliffordCoordinates_fundamentalSolution_sub x y).symm)).continuousWithinAt


/-- **The Cauchy integral formula on a ball for `W`-valued functions** [BDS82, 9.6, p. 54]:
`f(x) = ∫_{|y − c| = R} E(y − x) dσ_y f(y)` for `x` inside the ball and `f` of class `C¹` near
the closed ball with `∂_x f = 0`, `Cl_{0,n+1}` acting on `W` through `ρ`. -/
theorem actFlux_fundamentalSolution_sub [FiniteDimensional ℝ W]
    (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) {c x : EuclideanPoint (n + 1)}
    {R : ℝ} (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → W}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (hD : ∀ y ∈ U, actDirac ρ f y = 0) :
    actFlux ρ c R (fun y => fundamentalSolution (n + 1) (y - x)) f = f x := by
  classical
  have hR : 0 < R := lt_of_le_of_lt (euclideanNorm_nonneg _) hx
  let b := Module.finBasis ℝ W
  let L : Fin (Module.finrank ℝ W) → W →L[ℝ] ℝ := fun k =>
    LinearMap.toContinuousLinearMap (b.coord k)
  let u : Fin (Module.finrank ℝ W) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun k y => algebraMap ℝ _ (L k (f y))
  let T : Fin (Module.finrank ℝ W) → EuclideanCliffordCoordinates (n + 1) →L[ℝ] W := fun k =>
    LinearMap.toContinuousLinearMap ((LinearMap.applyₗ (b k)) ∘ₗ ρ.toLinearMap ∘ₗ
      (euclideanCliffordCoordinateEquiv (n + 1)).symm.toLinearMap)
  have hT : ∀ k a, T k (euclideanCliffordCoordinateEquiv (n + 1) a) = ρ a (b k) := by
    intro k a; simp [T]
  have hsum : ∀ w : W, ∑ k, L k w • b k = w := fun w => by
    simp [L, b.sum_repr w]
  have hρalg : ∀ (r : ℝ) (w : W), ρ (algebraMap ℝ _ r) w = r • w := fun r w => by
    rw [AlgHom.commutes, Module.algebraMap_end_apply]
  have hcoordu : ∀ k, cliffordCoordinates (u k) =
      fun y => L k (f y) • euclideanCliffordCoordinateEquiv (n + 1) 1 := fun k => by
    funext y; simp [u, cliffordCoordinates_apply, Algebra.algebraMap_eq_smul_one]
  have huC : ∀ k, CliffordContDiffOn 1 (u k) U := fun k => by
    show ContDiffOn ℝ 1 (cliffordCoordinates (u k)) U
    rw [hcoordu]
    exact ((L k).contDiff.comp_contDiffOn hf).smul contDiffOn_const
  have hdiff : ∀ y ∈ U, DifferentiableAt ℝ f y := fun y hy =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hy)
  have hsph : {y | euclideanNorm (y - c) = R} ⊆ euclideanClosedBall c R := fun _ => le_of_eq
  have hsphx : {y | euclideanNorm (y - c) = R} ⊆ {y | y ≠ x} := by
    rintro y hy rfl; exact (ne_of_lt hx) hy
  have hint : ∀ k, Integrable (fun u' : unitSphere (n + 1) => R ^ n • cliffordCoordinates
      (fun y => fundamentalSolution (n + 1) (y - x) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) u') * u k y)
      (c + R • euclideanSpaceEquiv (n + 1) u')) (sphereMeasure (n + 1)) := fun k =>
    integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hR.le
      ((continuousOn_fundamentalSolution_sub x).mono hsphx)
      ((show ContDiffOn ℝ 1 (cliffordCoordinates (u k)) U from huC k).continuousOn.mono
        (hsph.trans hsub)))
  have hCP := fun k => cliffordCoordinates_eq_ballFluxMul_fundamentalSolution_sub hx hU hsub (huC k)
  have h1 : f x = ∑ k, T k (cliffordCoordinates (u k) x) := by
    simp only [cliffordCoordinates_apply, hT, u, hρalg]
    exact (hsum (f x)).symm
  have hflux : ∑ k, T k (ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) (u k)) =
      actFlux ρ c R (fun y => fundamentalSolution (n + 1) (y - x)) f := by
    simp only [ballFluxMul]
    rw [Finset.sum_congr rfl fun k _ => ((T k).integral_comp_comm (hint k)).symm,
      ← integral_finsetSum _ fun k _ => (T k).integrable_comp (hint k)]
    unfold actFlux
    refine integral_congr_ae (Eventually.of_forall fun u' => ?_)
    simp only [map_smul, cliffordCoordinates_apply, hT, u]
    rw [← Finset.smul_sum]
    congr 1
    simp only [← Algebra.commutes, ← Algebra.smul_def, map_smul, LinearMap.smul_apply]
    conv_rhs => rw [← hsum (f (c + R • euclideanSpaceEquiv (n + 1) u'))]
    simp only [map_sum, map_smul]
  have hvol : ∑ k, T k (∫ y in euclideanBall c R, cliffordCoordinates
      (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac (u k) y) y) = 0 := by
    have hiv : ∀ k, IntegrableOn (fun y => cliffordCoordinates
        (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac (u k) y) y)
        (euclideanBall c R) := fun k =>
      (integrableOn_fundamentalSolution_sub_mul (isCompact_euclideanClosedBall c R)
        ((continuousOn_cliffordCoordinates_smoothDirac hU (huC k)).mono hsub)).mono_set
        (euclideanBall_subset_euclideanClosedBall c R)
    rw [Finset.sum_congr rfl fun k _ => ((T k).integral_comp_comm (hiv k)).symm,
      ← integral_finsetSum _ fun k _ => (T k).integrable_comp (hiv k)]
    refine (setIntegral_congr_fun (measurableSet_euclideanBall c R) (g := fun _ => 0)
      fun y hy => ?_).trans (by simp)
    have hyU := hsub (euclideanBall_subset_euclideanClosedBall c R hy)
    simp only [cliffordCoordinates_apply, hT]
    have hDu : ∀ k, smoothDirac (u k) y = ∑ i, coordPartial i (fun z => L k (f z)) y •
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) := fun k => by
      simp only [smoothDirac, u]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smoothPartial_algebraMap (g := fun z => L k (f z)) i
        (differentiableAt_comp_update (f := fun z => L k (f z))
          ((L k).differentiableAt.comp y (hdiff y hyU)) i),
        smul_eq_mul, ← Algebra.commutes, ← Algebra.smul_def]
    simp only [hDu, coordPartial_clm_comp _ (hdiff y hyU), Finset.mul_sum, mul_smul_comm, map_sum,
      map_smul, map_mul, LinearMap.sum_apply, LinearMap.smul_apply,
      mul_apply_eq_comp]
    rw [Finset.sum_comm]
    have h0 := hD y hyU
    unfold actDirac at h0
    calc _ = ρ (fundamentalSolution (n + 1) (y - x))
          (∑ i, ρ (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i))
            (coordPartial i f y)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [← hsum (coordPartial i f y)]
          simp [map_sum, map_smul]
      _ = 0 := by rw [h0, map_zero]
  have h2 : ∑ k, T k (cliffordCoordinates (u k) x) =
      ∑ k, T k (ballFluxMul c R (fun y => fundamentalSolution (n + 1) (y - x)) (u k)) -
        ∑ k, T k (∫ y in euclideanBall c R, cliffordCoordinates
          (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac (u k) y) y) := by
    simp only [hCP, map_sub, Finset.sum_sub_distrib]
  rw [h1, h2, hflux, hvol, sub_zero]

/-- `ρ` in coordinates, as a continuous linear map into the operators on `W`. -/
def actCoordCLM [FiniteDimensional ℝ W] (ρ : EuclideanCliffordAlgebra n →ₐ[ℝ] Module.End ℝ W) :
    EuclideanCliffordCoordinates n →L[ℝ] (W →L[ℝ] W) :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    ρ.toLinearMap ∘ₗ (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

theorem actCoordCLM_apply [FiniteDimensional ℝ W]
    (ρ : EuclideanCliffordAlgebra n →ₐ[ℝ] Module.End ℝ W) (A : EuclideanCliffordAlgebra n) (w : W) :
    actCoordCLM ρ (euclideanCliffordCoordinateEquiv n A) w = ρ A w := by
  simp [actCoordCLM]

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
/-- The kernel `E(y − x) ω` on the sphere `y = c + Rω`, in coordinates, is continuous in `ω`. -/
theorem continuous_fundamentalSolution_sub_mul_ι {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 ≤ R) (hx : euclideanNorm (x - c) ≠ R) :
    Continuous fun u : unitSphere (n + 1) => euclideanCliffordCoordinateEquiv (n + 1)
      (fundamentalSolution (n + 1) (c + R • euclideanSpaceEquiv (n + 1) u - x) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) u)) := by
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • euclideanSpaceEquiv (n + 1) u := by
    fun_prop
  have hG : Continuous fun u : unitSphere (n + 1) =>
      cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x))
        (c + R • euclideanSpaceEquiv (n + 1) u) :=
    (continuousOn_fundamentalSolution_sub x).comp_continuous hp
      fun u => sub_ne_zero.1 (sphere_point_sub_ne_zero hR hx u)
  have hv : Continuous fun u : unitSphere (n + 1) =>
      cliffordVectorCoord (n + 1) (euclideanSpaceEquiv (n + 1) u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp
      ((euclideanSpaceEquiv (n + 1)).continuous.comp continuous_subtype_val)
  refine (((cliffordMulCoord (n + 1)).continuous.comp hG).clm_apply hv).congr fun u => ?_
  simp only [Function.comp_apply, cliffordCoordinates_apply, cliffordVectorCoord_apply,
    cliffordMulCoord_apply]


end OneBlock

section TwoBlocks

variable {a b : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `f` is separately monogenic on `Ω ⊆ ℝ^{m₁} × ℝ^{m₂}` [DSS92, II.3.1, Definition 3.1.1,
p. 243]: on every slice it is `C¹` in the block variable and `∂_{x_j} f = 0`, `j = 1, 2`, the
block Dirac operators acting through `ρ₁`, `ρ₂`. -/
def IsSeparatelyMonogenicPairOn (ρ₁ : EuclideanCliffordAlgebra a →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra b →ₐ[ℝ] Module.End ℝ W)
    (f : EuclideanPoint a × EuclideanPoint b → W) (Ω : Set (EuclideanPoint a × EuclideanPoint b)) :
    Prop :=
  (∀ y₂, ContDiffOn ℝ 1 (fun y₁ => f (y₁, y₂)) {y₁ | (y₁, y₂) ∈ Ω}) ∧
  (∀ y₁, ContDiffOn ℝ 1 (fun y₂ => f (y₁, y₂)) {y₂ | (y₁, y₂) ∈ Ω}) ∧
  (∀ y ∈ Ω, actDirac ρ₁ (fun y₁ => f (y₁, y.2)) y.1 = 0) ∧
  (∀ y ∈ Ω, actDirac ρ₂ (fun y₂ => f (y.1, y₂)) y.2 = 0)

theorem sphere_point_mem_euclideanClosedBall {n : ℕ} (c : EuclideanPoint (n + 1)) {R : ℝ}
    (hR : 0 ≤ R) (u : unitSphere (n + 1)) :
    c + R • euclideanSpaceEquiv (n + 1) u ∈ euclideanClosedBall c R :=
  show euclideanNorm _ ≤ R by
    rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR]

/-- **Cauchy's integral formula on a product of balls** [DSS92, II.3.2, Theorem 3.2.2,
pp. 244–245], iterated:
`f(x₁, x₂) = ∫_{|y₁−c₁|=R₁} E₁(y₁ − x₁) dσ₁ ∫_{|y₂−c₂|=R₂} E₂(y₂ − x₂) dσ₂ f(y₁, y₂)` for `f`
separately monogenic near the closed product of balls and `x` in the open product. -/
theorem actFlux_actFlux_fundamentalSolution_sub [FiniteDimensional ℝ W]
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    {c₁ x₁ : EuclideanPoint (a + 1)} {c₂ x₂ : EuclideanPoint (b + 1)} {R₁ R₂ : ℝ}
    (hx₁ : x₁ ∈ euclideanBall c₁ R₁) (hx₂ : x₂ ∈ euclideanBall c₂ R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall c₁ R₁ ×ˢ euclideanClosedBall c₂ R₂ ⊆ Ω)
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω) :
    actFlux ρ₁ c₁ R₁ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁))
      (fun y₁ => actFlux ρ₂ c₂ R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂))
        (fun y₂ => f (y₁, y₂))) = f (x₁, x₂) := by
  obtain ⟨U₁, U₂, hU₁, hU₂, hs₁, hs₂, hUΩ⟩ := generalized_tube_lemma
    (isCompact_euclideanClosedBall c₁ R₁) (isCompact_euclideanClosedBall c₂ R₂) hΩ hsub
  obtain ⟨hC₁, hC₂, hD₁, hD₂⟩ := hf
  have hR₁ : 0 ≤ R₁ := (euclideanNorm_nonneg _).trans hx₁.le
  have hx₂U : x₂ ∈ U₂ := hs₂ (euclideanBall_subset_euclideanClosedBall c₂ R₂ hx₂)
  have h₂ : ∀ y₁ ∈ U₁, actFlux ρ₂ c₂ R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂))
      (fun y₂ => f (y₁, y₂)) = f (y₁, x₂) := fun y₁ hy₁ =>
    actFlux_fundamentalSolution_sub ρ₂ hx₂ hU₂ hs₂
      ((hC₂ y₁).mono fun y₂ hy₂ => hUΩ ⟨hy₁, hy₂⟩)
      fun y₂ hy₂ => hD₂ (y₁, y₂) (hUΩ ⟨hy₁, hy₂⟩)
  have h₁ := actFlux_fundamentalSolution_sub ρ₁ hx₁ hU₁ hs₁
      ((hC₁ x₂).mono fun y₁ hy₁ => hUΩ ⟨hy₁, hx₂U⟩)
      fun y₁ hy₁ => hD₁ (y₁, x₂) (hUΩ ⟨hy₁, hx₂U⟩)
  rw [← h₁]
  unfold actFlux at h₂ ⊢
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only
  rw [h₂ _ (hs₁ (sphere_point_mem_euclideanClosedBall c₁ hR₁ u))]

/-- **Cauchy's integral formula on a product of balls** [DSS92, II.3.2, Theorem 3.2.2,
pp. 244–245], over the product of the spheres:
`f(x) = ∫_{S^{m₁−1} × S^{m₂−1}} R₁^{m₁−1} R₂^{m₂−1} ρ₁(E₁(y₁ − x₁) ω₁) ρ₂(E₂(y₂ − x₂) ω₂) f(y)`,
`y_j = c_j + R_j ω_j`, for `f` separately monogenic near the closed product and continuous on
it, by Fubini from the iterated form. -/
theorem eq_integral_prod_fundamentalSolution_sub [FiniteDimensional ℝ W]
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W)
    {c₁ x₁ : EuclideanPoint (a + 1)} {c₂ x₂ : EuclideanPoint (b + 1)} {R₁ R₂ : ℝ}
    (hx₁ : x₁ ∈ euclideanBall c₁ R₁) (hx₂ : x₂ ∈ euclideanBall c₂ R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall c₁ R₁ ×ˢ euclideanClosedBall c₂ R₂ ⊆ Ω)
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω)
    (hc : ContinuousOn f (euclideanClosedBall c₁ R₁ ×ˢ euclideanClosedBall c₂ R₂)) :
    f (x₁, x₂) = ∫ q, (R₁ ^ a * R₂ ^ b) •
      ρ₁ (fundamentalSolution (a + 1) (c₁ + R₁ • euclideanSpaceEquiv (a + 1) q.1 - x₁) *
          CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (euclideanSpaceEquiv (a + 1) q.1))
        (ρ₂ (fundamentalSolution (b + 1) (c₂ + R₂ • euclideanSpaceEquiv (b + 1) q.2 - x₂) *
            CliffordAlgebra.ι (euclideanQuadraticForm (b + 1)) (euclideanSpaceEquiv (b + 1) q.2))
          (f (c₁ + R₁ • euclideanSpaceEquiv (a + 1) q.1,
            c₂ + R₂ • euclideanSpaceEquiv (b + 1) q.2)))
      ∂(sphereMeasure (a + 1)).prod (sphereMeasure (b + 1)) := by
  have hR₁ : 0 ≤ R₁ := (euclideanNorm_nonneg _).trans hx₁.le
  have hR₂ : 0 ≤ R₂ := (euclideanNorm_nonneg _).trans hx₂.le
  set k₁ := fun u : unitSphere (a + 1) => euclideanCliffordCoordinateEquiv (a + 1)
    (fundamentalSolution (a + 1) (c₁ + R₁ • euclideanSpaceEquiv (a + 1) u - x₁) *
      CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (euclideanSpaceEquiv (a + 1) u)) with hk₁
  set k₂ := fun u : unitSphere (b + 1) => euclideanCliffordCoordinateEquiv (b + 1)
    (fundamentalSolution (b + 1) (c₂ + R₂ • euclideanSpaceEquiv (b + 1) u - x₂) *
      CliffordAlgebra.ι (euclideanQuadraticForm (b + 1)) (euclideanSpaceEquiv (b + 1) u)) with hk₂
  have hk₁c : Continuous k₁ := continuous_fundamentalSolution_sub_mul_ι hR₁ (ne_of_lt hx₁)
  have hk₂c : Continuous k₂ := continuous_fundamentalSolution_sub_mul_ι hR₂ (ne_of_lt hx₂)
  set p₁ := fun u : unitSphere (a + 1) => c₁ + R₁ • euclideanSpaceEquiv (a + 1) u with hp₁
  set p₂ := fun u : unitSphere (b + 1) => c₂ + R₂ • euclideanSpaceEquiv (b + 1) u with hp₂
  have hp₁c : Continuous p₁ := by fun_prop
  have hp₂c : Continuous p₂ := by fun_prop
  have hF : Continuous fun q : unitSphere (a + 1) × unitSphere (b + 1) => f (p₁ q.1, p₂ q.2) :=
    hc.comp_continuous ((hp₁c.comp continuous_fst).prodMk (hp₂c.comp continuous_snd))
      fun q => ⟨sphere_point_mem_euclideanClosedBall c₁ hR₁ q.1,
        sphere_point_mem_euclideanClosedBall c₂ hR₂ q.2⟩
  have hform : ∀ q : unitSphere (a + 1) × unitSphere (b + 1),
      (R₁ ^ a * R₂ ^ b) •
        ρ₁ (fundamentalSolution (a + 1) (c₁ + R₁ • euclideanSpaceEquiv (a + 1) q.1 - x₁) *
            CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (euclideanSpaceEquiv (a + 1) q.1))
          (ρ₂ (fundamentalSolution (b + 1) (c₂ + R₂ • euclideanSpaceEquiv (b + 1) q.2 - x₂) *
              CliffordAlgebra.ι (euclideanQuadraticForm (b + 1)) (euclideanSpaceEquiv (b + 1) q.2))
            (f (c₁ + R₁ • euclideanSpaceEquiv (a + 1) q.1,
              c₂ + R₂ • euclideanSpaceEquiv (b + 1) q.2))) =
      (R₁ ^ a * R₂ ^ b) • actCoordCLM ρ₁ (k₁ q.1) (actCoordCLM ρ₂ (k₂ q.2) (f (p₁ q.1, p₂ q.2))) :=
    fun q => by simp only [hk₁, hk₂, hp₁, hp₂, actCoordCLM_apply]
  simp only [hform]
  have hcont : Continuous fun q : unitSphere (a + 1) × unitSphere (b + 1) =>
      (R₁ ^ a * R₂ ^ b) • actCoordCLM ρ₁ (k₁ q.1) (actCoordCLM ρ₂ (k₂ q.2) (f (p₁ q.1, p₂ q.2))) :=
    (((actCoordCLM ρ₁).continuous.comp (hk₁c.comp continuous_fst)).clm_apply
      (((actCoordCLM ρ₂).continuous.comp (hk₂c.comp continuous_snd)).clm_apply hF)).const_smul _
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← actFlux_actFlux_fundamentalSolution_sub ρ₁ ρ₂ hx₁ hx₂ hΩ hsub hf]
  unfold actFlux
  refine integral_congr_ae (Eventually.of_forall fun u₁ => ?_)
  have hg : Continuous fun u₂ : unitSphere (b + 1) =>
      R₂ ^ b • actCoordCLM ρ₂ (k₂ u₂) (f (p₁ u₁, p₂ u₂)) :=
    (((actCoordCLM ρ₂).continuous.comp hk₂c).clm_apply
      (hF.comp (continuous_const.prodMk continuous_id))).const_smul _
  have hM := ((R₁ ^ a) • actCoordCLM ρ₁ (k₁ u₁)).integral_comp_comm
    (integrable_sphereMeasure_of_continuous hg)
  simp only [hk₁, hk₂, hp₁, hp₂, actCoordCLM_apply, smul_apply, map_smul,
    smul_smul] at hM ⊢
  rw [← hM]
  refine integral_congr_ae (Eventually.of_forall fun u₂ => ?_)
  simp only [mul_comm]

end TwoBlocks

section Blocks

variable {p q : ℕ}
/-- The embedding `ℝ^p → ℝ^{p+q}`, `v ↦ (v, 0)`, of the first block. -/
def blockInclLeft (p q : ℕ) : (Fin p → ℝ) →ₗ[ℝ] (Fin (p + q) → ℝ) where
  toFun v := Fin.append v 0
  map_add' v w := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' r v := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
/-- The embedding `ℝ^q → ℝ^{p+q}`, `v ↦ (0, v)`, of the second block. -/
def blockInclRight (p q : ℕ) : (Fin q → ℝ) →ₗ[ℝ] (Fin (p + q) → ℝ) where
  toFun v := Fin.append 0 v
  map_add' v w := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  map_smul' r v := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
/-- `v ↦ (v, 0)` is an isometry of the Euclidean quadratic forms. -/
def blockIsometryLeft (p q : ℕ) :
    (euclideanQuadraticForm p).Isometry (euclideanQuadraticForm (p + q)) where
  toLinearMap := blockInclLeft p q
  map_app' v := by
    simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_add,
      blockInclLeft]
/-- `v ↦ (0, v)` is an isometry of the Euclidean quadratic forms. -/
def blockIsometryRight (p q : ℕ) :
    (euclideanQuadraticForm q).Isometry (euclideanQuadraticForm (p + q)) where
  toLinearMap := blockInclRight p q
  map_app' v := by
    simp [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_add,
      blockInclRight]

theorem blockInclLeft_standardBasisVector (i : Fin p) :
    blockInclLeft p q (standardBasisVector i) = standardBasisVector (Fin.castAdd q i) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [blockInclLeft, standardBasisVector, Pi.single_apply]
  · simp [blockInclLeft, standardBasisVector, Pi.single_apply, Fin.ext_iff]
    omega

theorem blockInclRight_standardBasisVector (i : Fin q) :
    blockInclRight p q (standardBasisVector i) = standardBasisVector (Fin.natAdd p i) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [blockInclRight, standardBasisVector, Pi.single_apply, Fin.ext_iff]
    omega
  · simp [blockInclRight, standardBasisVector, Pi.single_apply]

/-- `Cl_{0,p}` acting on `Cl_{0,p+q}`, in coordinates, by left multiplication through the block
embedding `e_k ↦ e_k`: the first block's `ρ₁` when `V = Cl_{0,p+q}`. -/
def blockLeftAction (p q : ℕ) :
    EuclideanCliffordAlgebra p →ₐ[ℝ] Module.End ℝ (EuclideanCliffordCoordinates (p + q)) :=
  ((euclideanCliffordCoordinateEquiv (p + q)).conjAlgEquiv ℝ).toAlgHom.comp
    ((Algebra.lmul ℝ _).comp (CliffordAlgebra.map (blockIsometryLeft p q)))

/-- `Cl_{0,q}` acting on `Cl_{0,p+q}`, in coordinates, by left multiplication through the block
embedding `e_k ↦ e_{p+k}`: the second block's `ρ₂` when `V = Cl_{0,p+q}`. -/
def blockRightAction (p q : ℕ) :
    EuclideanCliffordAlgebra q →ₐ[ℝ] Module.End ℝ (EuclideanCliffordCoordinates (p + q)) :=
  ((euclideanCliffordCoordinateEquiv (p + q)).conjAlgEquiv ℝ).toAlgHom.comp
    ((Algebra.lmul ℝ _).comp (CliffordAlgebra.map (blockIsometryRight p q)))

theorem blockLeftAction_apply (A : EuclideanCliffordAlgebra p)
    (C : EuclideanCliffordAlgebra (p + q)) :
    blockLeftAction p q A (euclideanCliffordCoordinateEquiv (p + q) C) =
      euclideanCliffordCoordinateEquiv (p + q)
        (CliffordAlgebra.map (blockIsometryLeft p q) A * C) := by
  simp [blockLeftAction, LinearEquiv.conjAlgEquiv_apply]

theorem blockLeftAction_ι (i : Fin p) :
    CliffordAlgebra.map (blockIsometryLeft p q)
      (CliffordAlgebra.ι (euclideanQuadraticForm p) (standardBasisVector i)) =
      CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
        (standardBasisVector (Fin.castAdd q i)) :=
  (CliffordAlgebra.map_apply_ι _ _).trans (congrArg _ (blockInclLeft_standardBasisVector i))

/-- With `V = Cl_{0,p+q}`, `actDirac` of the first block is `∑_{k < p} e_k ∂_k`, the source's
`∂_{x_1}` [DSS92, II.3.1, (iv), p. 243]. -/
theorem actDirac_blockLeftAction (g : EuclideanPoint p → EuclideanCliffordCoordinates (p + q))
    (x : EuclideanPoint p) :
    actDirac (blockLeftAction p q) g x = euclideanCliffordCoordinateEquiv (p + q)
      (∑ i, CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
          (standardBasisVector (Fin.castAdd q i)) *
        (euclideanCliffordCoordinateEquiv (p + q)).symm (coordPartial i g x)) := by
  rw [actDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    rw [← (euclideanCliffordCoordinateEquiv (p + q)).apply_symm_apply (coordPartial i g x)]
  rw [blockLeftAction_apply, blockLeftAction_ι]

theorem blockRightAction_apply (A : EuclideanCliffordAlgebra q)
    (C : EuclideanCliffordAlgebra (p + q)) :
    blockRightAction p q A (euclideanCliffordCoordinateEquiv (p + q) C) =
      euclideanCliffordCoordinateEquiv (p + q)
        (CliffordAlgebra.map (blockIsometryRight p q) A * C) := by
  simp [blockRightAction, LinearEquiv.conjAlgEquiv_apply]

theorem blockRightAction_ι (i : Fin q) :
    CliffordAlgebra.map (blockIsometryRight p q)
      (CliffordAlgebra.ι (euclideanQuadraticForm q) (standardBasisVector i)) =
      CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
        (standardBasisVector (Fin.natAdd p i)) :=
  (CliffordAlgebra.map_apply_ι _ _).trans (congrArg _ (blockInclRight_standardBasisVector i))

/-- With `V = Cl_{0,p+q}`, `actDirac` of the second block is `∑_{k < q} e_{p+k} ∂_k`, the
source's `∂_{x_2}` [DSS92, II.3.1, (iv), p. 243]. -/
theorem actDirac_blockRightAction (g : EuclideanPoint q → EuclideanCliffordCoordinates (p + q))
    (x : EuclideanPoint q) :
    actDirac (blockRightAction p q) g x = euclideanCliffordCoordinateEquiv (p + q)
      (∑ i, CliffordAlgebra.ι (euclideanQuadraticForm (p + q))
          (standardBasisVector (Fin.natAdd p i)) *
        (euclideanCliffordCoordinateEquiv (p + q)).symm (coordPartial i g x)) := by
  rw [actDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs =>
    rw [← (euclideanCliffordCoordinateEquiv (p + q)).apply_symm_apply (coordPartial i g x)]
  rw [blockRightAction_apply, blockRightAction_ι]

end Blocks

end CliffordAnalysis
