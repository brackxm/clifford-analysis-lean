/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentKernelEstimate
public import CliffordAnalysis.FunctionTheory.OuterBasis
public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicCauchy
public import CliffordAnalysis.Harmonic.SphericalTransformIntegral

/-!
# The Taylor series of a separately monogenic function on a product of balls

**Theorem 3.3.2** of [DSS92, II.3.3, p. 246]: a function `f` separately monogenic in
`B(0, R₁) × ⋯ × B(0, R_n)` is `f = ∑_{(k)} P_{(k)} f`, uniformly on compact subsets, for a unique
sequence of inner separately spherical monogenic polynomials `P_{(k)} f` of degree `(k)`. The source
obtains it from Cauchy's integral formula on product domains (Theorem 3.2.2) by expanding each Cauchy
kernel in spherical monogenics. This file proves it for two blocks, `ℝ^{a+1} × ℝ^{b+1}`, along that
route, with values in a finite-dimensional real normed space `W` on which the two blocks act
through `ρ₁`, `ρ₂`, as in `Harmonic/Polyaxial/SeparatelyMonogenicCauchy.lean`.

* **The kernel** `κₖ(x, y) = −σ⁻¹ qₖ(x, y)` (`taylorKernel`, `qₖ` the `laurentKernel` of
  [BDS82, 15.8.1]), the diagonal of a continuous multilinear map in `x` (`taylorKernelCMM`):
  `E(y − x) = ∑ₖ κₖ(x, y)` for `|x| < |y|` (`hasSum_taylorKernel`), `κₖ` is homogeneous of degree `k`
  (`taylorKernelCMM_smul`) and monogenic (`sum_cliffordCoordinateMulι_linearDeriv_taylorKernelCMM`)
  in `x`, and `|κₖ(x, y)| ≤ C (|x|/(θ|y|))ᵏ |y|^{1−n}` for every `θ ∈ (0, 1)`, `n ≥ 2`
  (`exists_norm_taylorKernelCMM_le`), from the Cauchy estimate for harmonic functions
  (`exists_norm_laurentKernel_le_of_two_le`).
* **One block**: the fluxes `∫_{|y|=R} κₖ(x, y) dσ_y h(y)` are bounded by `K (|x|/(θR))ᵏ sup |h|`
  (`exists_norm_actFlux_taylorKernel_le`) and sum to the Cauchy flux `∫_{|y|=R} E(y − x) dσ_y h(y)`
  (`hasSum_actFlux_taylorKernel`); each is the diagonal `N(x, …, x)` of a continuous multilinear map
  whose block Dirac operator vanishes (`exists_actFlux_taylorKernel_eq_diag`), the Dirac operator
  passing under the integral through the multilinear structure.
* **Two blocks**: `P_{(k,l)} f(x) = ∫_{|y₁|=R₁} κₖ(x₁, y₁) dσ_{y₁} ∫_{|y₂|=R₂} κₗ(x₂, y₂) dσ_{y₂} f(y)`
  (`sepTaylorTerm`), bounded by `C r₁ᵏ r₂ˡ`, `rⱼ < 1`, on `|xⱼ| ≤ sⱼ < Rⱼ`
  (`exists_norm_sepTaylorTerm_le`); `f = ∑_{(k,l)} P_{(k,l)} f` (`hasSum_sepTaylorTerm`), from the
  Cauchy formula `actFlux_actFlux_fundamentalSolution_sub`, the inner series under the outer integral
  by dominated convergence, and the double series from its iterated sums
  (`hasSum_prod_of_hasSum_of_norm_le`). `P_{(k,l)} f` is homogeneous of degree `(k, l)`
  (`sepTaylorTerm_smul`); bihomogeneous expansions are unique (`eq_zero_of_hasSum_bihomogeneous`,
  `eq_of_hasSum_bihomogeneous_euclideanBall`), so the terms built with the `x₂`-flux outside are the
  same (`sepTaylorTerm_eq_swap`), and `P_{(k,l)} f` is separately monogenic, `C^∞` in each block
  (`isSeparatelyMonogenicPairOn_sepTaylorTerm`). On the open product the terms do not depend on the
  radii of the spheres (`sepTaylorTerm_radius_eq`), and **the theorem**
  (`hasSum_sepTaylorTerm_euclideanBall`): `f = ∑_{(k,l)} P_{(k,l)} f` on `B(0, R₁) × B(0, R₂)`,
  uniformly on every `B̄(0, s₁) × B̄(0, s₂)`, `sⱼ < Rⱼ`.

## Deviations from the source

Two blocks, not `n`, each of dimension at least `2`, which the expansion of the Cauchy kernel
(`hasSum_taylorKernel`) needs; in a block of dimension `1` a separately monogenic function is
constant in that block. `f` is assumed continuous on the product as well as
`C¹` in each block (`IsSeparatelyMonogenicPairOn`); the source needs neither, its Theorem 3.2.1
(Siciak's theorem, not formalized) giving real analyticity. "Polynomial" is read in each block: in
`x₁` and in `x₂`, `P_{(k,l)} f` is the diagonal of a continuous multilinear map, a homogeneous
polynomial function. The coefficients of `P_{(k,l)} f` in the products of the Fueter bases of
Theorem 3.3.1, the mixed derivatives of `f` at `0`, are
`Polyaxial/SeparatelyMonogenicTaylorCoefficients.lean` and
`Polyaxial/SeparatelyMonogenicTaylorDerivatives.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CliffordAnalysis


section Diagonal

variable {k : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative of the diagonal `x ↦ M(x, …, x)` of a continuous multilinear map. -/
theorem hasFDerivAt_multilinear_diag_linearDeriv (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => E) F)
    (x : E) :
    HasFDerivAt (fun x => M fun _ => x)
      ((M.linearDeriv fun _ => x).comp (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E))
      x :=
  (M.hasStrictFDerivAt fun _ => x).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E).hasFDerivAt

/-- The partial derivatives of the diagonal: `∂ᵢ M(x, …, x) = ∑ₚ M(x, …, eᵢ, …, x)`. -/
theorem coordPartial_multilinear_diag {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint m) F) (i : Fin m)
    (x : EuclideanPoint m) :
    coordPartial i (fun x => M fun _ => x) x =
      M.linearDeriv (fun _ => x) fun _ => standardBasisVector i := by
  have h := (hasFDerivAt_multilinear_diag_linearDeriv M (Function.update x i (x i))).comp_hasDerivAt (x i)
    (hasDerivAt_update x i (x i))
  rw [Function.update_eq_self] at h
  exact h.deriv

end Diagonal

section Kernel

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n

/-- The `k`-th term of the Taylor series of `x ↦ E(y − x)` at `x = 0` as a continuous multilinear
map: `κₖ(x, y) = −σ⁻¹ qₖ(x, y)`, `qₖ(u, y) = D^k E(y)(−u, …, −u)/k!` (`laurentKernel`), in
coordinates and on `EuclideanPoint n`. -/
def taylorKernelCMM (n k : ℕ) (y : EuclideanPoint n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint n) (EuclideanCliffordCoordinates n) :=
  (-((sphereMeasure n).real univ)⁻¹ * ((k.factorial : ℝ))⁻¹ * (-1) ^ k) •
    (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel n))
      ((euclideanSpaceEquiv n).symm y)).compContinuousLinearMap
      fun _ => ((euclideanSpaceEquiv n).symm : EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n))

/-- **The kernel** `κₖ(x, y) = −σ⁻¹ qₖ(x, y)`, homogeneous of degree `k` in `x`, with
`E(y − x) = ∑ₖ κₖ(x, y)` for `|x| < |y|` (`hasSum_taylorKernel`). -/
def taylorKernel (n k : ℕ) (x y : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm (taylorKernelCMM n k y fun _ => x)

theorem coord_taylorKernel (k : ℕ) (x y : EuclideanPoint n) :
    𝔈 (taylorKernel n k x y) =
      (-((sphereMeasure n).real univ)⁻¹) • laurentKernel n k ((𝔢).symm x) ((𝔢).symm y) := by
  have hneg : (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel n)) ((𝔢).symm y))
      (fun _ => -(𝔢).symm x) = (-1 : ℝ) ^ k •
        (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel n)) ((𝔢).symm y))
          (fun _ => (𝔢).symm x) := by
    have h := (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel n))
      ((𝔢).symm y)).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => (𝔢).symm x)
    simp only [neg_one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    exact h
  simp only [taylorKernel, taylorKernelCMM, LinearEquiv.apply_symm_apply,
    smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, laurentKernel, cliffordCoordinatesL2_cliffordTaylorTerm]
  simp only [hneg, smul_smul]
  congr 1
  ring

/-- `E(y − x) = ∑ₖ κₖ(x, y)` for `|x| < |y|`, `n ≥ 2`, in coordinates. -/
theorem hasSum_taylorKernel (hn : 2 ≤ n) {x y : EuclideanPoint n}
    (hxy : euclideanNorm x < euclideanNorm y) :
    HasSum (fun k => 𝔈 (taylorKernel n k x y)) (𝔈 (fundamentalSolution n (y - x))) := by
  simpa only [coord_taylorKernel] using (hasSum_fundamentalSolution_sub_laurentKernel hn hxy).1

/-- `κₖ(t x, y) = tᵏ κₖ(x, y)`. -/
theorem taylorKernelCMM_smul (k : ℕ) (y : EuclideanPoint n) (t : ℝ) (x : EuclideanPoint n) :
    (taylorKernelCMM n k y fun _ => t • x) = t ^ k • taylorKernelCMM n k y fun _ => x := by
  simpa using (taylorKernelCMM n k y).map_smul_univ (fun _ => t) (fun _ => x)

/-- **The uniform bound** `|κₖ(x, y)| ≤ C (|x|/(θ|y|))ᵏ |y|^{1−n}`, `n ≥ 2`, for every `θ ∈ (0, 1)`
(`exists_norm_laurentKernel_le_of_two_le`). -/
theorem exists_norm_taylorKernelCMM_le (hn : 2 ≤ n) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C, 0 ≤ C ∧ ∀ (k : ℕ) (x y : EuclideanPoint n), y ≠ 0 →
      ‖taylorKernelCMM n k y fun _ => x‖ ≤
        C * (euclideanNorm x / (θ * euclideanNorm y)) ^ k * euclideanNorm y ^ (1 - (n : ℝ)) := by
  obtain ⟨C, hC, hq⟩ := exists_norm_laurentKernel_le_of_two_le (n := n) hn hθ0 hθ1
  refine ⟨((sphereMeasure n).real univ)⁻¹ * C, by positivity, fun k x y hy => ?_⟩
  have hy' : (𝔢).symm y ≠ 0 := by simpa using hy
  have hK := hq k ((𝔢).symm x) ((𝔢).symm y) hy'
  rw [norm_euclideanSpaceEquiv_symm, norm_euclideanSpaceEquiv_symm] at hK
  have hcoord : (taylorKernelCMM n k y fun _ => x) = 𝔈 (taylorKernel n k x y) := by
    simp [taylorKernel]
  rw [hcoord, coord_taylorKernel, norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg
    measureReal_nonneg, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hK) (by positivity)

/-- **`κₖ(·, y)` is monogenic**, `n ≥ 2`, `y ≠ 0`, in coordinates:
`∑ᵢ eᵢ ∂ᵢ κₖ(x, y) = 0`, the partials those of the multilinear diagonal. The Taylor terms of the
Cauchy kernel are monogenic (`smoothDirac_cliffordTaylorTerm`). -/
theorem sum_cliffordCoordinateMulι_linearDeriv_taylorKernelCMM (hn : 2 ≤ n) {y : EuclideanPoint n}
    (hy : y ≠ 0) (k : ℕ) (x : EuclideanPoint n) :
    ∑ i, cliffordCoordinateMulι i ((taylorKernelCMM n k y).linearDeriv (fun _ => x)
      fun _ => standardBasisVector i) = 0 := by
  set M := taylorKernelCMM n k y
  set c : ℝ := -((sphereMeasure n).real univ)⁻¹ * ((k.factorial : ℝ))⁻¹ * (-1) ^ k
  set T := cliffordTaylorTerm (cauchyKernel n) ((𝔢).symm y) k
  have hfun : (fun z => taylorKernel n k z y) = fun z => c • T z := by
    funext z
    simp [taylorKernel, taylorKernelCMM, T, cliffordTaylorTerm, c]
  have hT0 : smoothDirac T = 0 := smoothDirac_cliffordTaylorTerm hn isOpen_compl_singleton
    cliffordContDiffOn_cauchyKernel eqOn_smoothDirac_cauchyKernel (by simpa using hy) k
  have hTd : DifferentiableAt ℝ (cliffordCoordinates T) x :=
    (contDiff_cliffordTaylorTerm _ _ k).differentiable (by simp) x
  have hcoord : cliffordCoordinates (fun z => taylorKernel n k z y) = fun z => M fun _ => z := by
    funext z; simp [taylorKernel, M]
  have hgd : DifferentiableAt ℝ (cliffordCoordinates fun z => taylorKernel n k z y) x := by
    rw [hcoord]; exact (hasFDerivAt_multilinear_diag_linearDeriv M x).differentiableAt
  have h0 : smoothDirac (fun z => taylorKernel n k z y) x = 0 := by
    rw [hfun, smoothDirac_const_smul_apply hTd, hT0, Pi.zero_apply, smul_zero]
  have h := euclideanCliffordCoordinateEquiv_smoothDirac hgd
  rw [h0, map_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  have hL2 : cliffordCoordinatesL2 (fun z => taylorKernel n k z y) = fun u => M fun _ => 𝔢 u := by
    funext u; exact congrFun hcoord (𝔢 u)
  have hd : HasFDerivAt (fun u => M fun _ => 𝔢 u) _ ((𝔢).symm x) :=
    (hasFDerivAt_multilinear_diag_linearDeriv M (𝔢 ((𝔢).symm x))).comp ((𝔢).symm x) (𝔢).hasFDerivAt
  rw [hL2, hd.fderiv]
  simp

/-- `y ↦ κₖ(·, y)` is continuous off the origin. -/
theorem continuousAt_taylorKernelCMM (k : ℕ) {y : EuclideanPoint n} (hy : y ≠ 0) :
    ContinuousAt (taylorKernelCMM n k) y := by
  have hy' : (𝔢).symm y ≠ 0 := by simpa using hy
  have h1 : ContinuousAt (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel n)))
      ((𝔢).symm y) :=
    (contDiffAt_cliffordCoordinatesL2_cauchyKernel hy').continuousAt_iteratedFDeriv
      (by exact_mod_cast le_top)
  set L := ContinuousMultilinearMap.compContinuousLinearMapL (F := EuclideanCliffordCoordinates n)
    fun _ : Fin k => ((𝔢).symm : EuclideanPoint n →L[ℝ] EuclideanSpace ℝ (Fin n))
  have h2 := (L.continuous.continuousAt.comp
      (h1.comp (𝔢).symm.continuous.continuousAt)).const_smul
    (-((sphereMeasure n).real univ)⁻¹ * ((k.factorial : ℝ))⁻¹ * (-1) ^ k)
  exact h2

end Kernel

section OneBlock

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

theorem act_mul_ι_eq (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    (A : EuclideanCliffordAlgebra (n + 1)) (v : EuclideanPoint (n + 1)) (w : W) :
    ρ (A * ι v) w = actCoordCLM ρ (cliffordMulCoord (n + 1) (𝔈 A) (cliffordVectorCoord (n + 1) v)) w := by
  rw [cliffordVectorCoord_apply, cliffordMulCoord_apply, actCoordCLM_apply]

theorem euclideanNorm_zero_add_sphere {R : ℝ} (hR : 0 ≤ R) (u : unitSphere (n + 1)) :
    euclideanNorm ((0 : EuclideanPoint (n + 1)) + R • 𝔢 u) = R := by
  rw [zero_add, euclideanNorm_smul_euclideanSpaceEquiv hR]

/-- The integrand of `∫_{|y|=R} κₖ(x, y) dσ_y w`, bounded uniformly on the sphere, `n + 1 ≥ 2`:
`|Rⁿ ρ(κₖ(x, Rω) ω) w| ≤ K (|x|/(θR))ᵏ |w|`. -/
theorem exists_norm_taylorFlux_integrand_le (hn : 2 ≤ n + 1)
    (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) {R : ℝ} (hR : 0 < R) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ K, 0 ≤ K ∧ ∀ (k : ℕ) (x : EuclideanPoint (n + 1)) (u : unitSphere (n + 1)) (w : W),
      ‖R ^ n • ρ (taylorKernel (n + 1) k x (0 + R • 𝔢 u) * ι (𝔢 u)) w‖ ≤
        K * (euclideanNorm x / (θ * R)) ^ k * ‖w‖ := by
  obtain ⟨C, hC, hK⟩ := exists_norm_taylorKernelCMM_le (n := n + 1) hn hθ0 hθ1
  set eL : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanPoint (n + 1) := (𝔢).toContinuousLinearMap
  refine ⟨R ^ n * ‖actCoordCLM ρ‖ * ‖cliffordMulCoord (n + 1)‖ * (C * R ^ (1 - ((n + 1 : ℕ) : ℝ))) *
    (‖cliffordVectorCoord (n + 1)‖ * ‖eL‖),
    by positivity, fun k x u w => ?_⟩
  set y : EuclideanPoint (n + 1) := 0 + R • 𝔢 u
  have hy : euclideanNorm y = R := euclideanNorm_zero_add_sphere hR.le u
  have hy0 : y ≠ 0 := by
    intro h; rw [h] at hy; simp [euclideanNorm, euclideanNormSq] at hy; linarith
  have hA : ‖𝔈 (taylorKernel (n + 1) k x y)‖ ≤
      C * (euclideanNorm x / (θ * R)) ^ k * R ^ (1 - ((n + 1 : ℕ) : ℝ)) := by
    have := hK k x y hy0
    rw [hy] at this
    simpa [taylorKernel] using this
  have hv : ‖cliffordVectorCoord (n + 1) (𝔢 u)‖ ≤
      ‖cliffordVectorCoord (n + 1)‖ * ‖eL‖ := by
    refine ((cliffordVectorCoord (n + 1)).le_opNorm _).trans ?_
    gcongr
    refine (eL.le_opNorm _).trans ?_
    rw [norm_eq_of_mem_sphere u, mul_one]
  rw [act_mul_ι_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 := (actCoordCLM ρ).le_opNorm₂ (cliffordMulCoord (n + 1) (𝔈 (taylorKernel (n + 1) k x y))
    (cliffordVectorCoord (n + 1) (𝔢 u))) w
  have h2 := (cliffordMulCoord (n + 1)).le_opNorm₂ (𝔈 (taylorKernel (n + 1) k x y))
    (cliffordVectorCoord (n + 1) (𝔢 u))
  have hq : 0 ≤ (euclideanNorm x / (θ * R)) ^ k := by
    have := euclideanNorm_nonneg x; positivity
  calc R ^ n * ‖(actCoordCLM ρ (cliffordMulCoord (n + 1) (𝔈 (taylorKernel (n + 1) k x y))
        (cliffordVectorCoord (n + 1) (𝔢 u)))) w‖
      ≤ R ^ n * (‖actCoordCLM ρ‖ * (‖cliffordMulCoord (n + 1)‖ *
          (C * (euclideanNorm x / (θ * R)) ^ k * R ^ (1 - ((n + 1 : ℕ) : ℝ))) *
          (‖cliffordVectorCoord (n + 1)‖ * ‖eL‖)) * ‖w‖) := by
        gcongr
        refine h1.trans ?_
        gcongr
        refine h2.trans ?_
        gcongr
    _ = _ := by ring

theorem zero_add_sphere_ne_zero {R : ℝ} (hR : 0 < R) (u : unitSphere (n + 1)) :
    (0 : EuclideanPoint (n + 1)) + R • 𝔢 u ≠ 0 := by
  intro h
  have := euclideanNorm_zero_add_sphere hR.le u
  rw [h] at this
  simp [euclideanNorm, euclideanNormSq] at this
  linarith

/-- `ω ↦ κₖ(·, Rω)` is continuous on the sphere, `R > 0`. -/
theorem continuous_taylorKernelCMM_sphere (k : ℕ) {R : ℝ} (hR : 0 < R) :
    Continuous fun u : unitSphere (n + 1) => taylorKernelCMM (n + 1) k (0 + R • 𝔢 u) :=
  have hp : Continuous fun u : unitSphere (n + 1) => (0 : EuclideanPoint (n + 1)) + R • 𝔢 u :=
    continuous_const.add (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  continuous_iff_continuousAt.2 fun u =>
    ContinuousAt.comp (g := taylorKernelCMM (n + 1) k)
      (f := fun u : unitSphere (n + 1) => (0 : EuclideanPoint (n + 1)) + R • 𝔢 u)
      (continuousAt_taylorKernelCMM k (zero_add_sphere_ne_zero hR u)) hp.continuousAt

/-- The kernel `ω ↦ Rⁿ ρ(κₖ(x, Rω) ω)` as a continuous family of operators on `W`. -/
theorem continuous_taylorFlux_kernel (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    (k : ℕ) {R : ℝ} (hR : 0 < R) (x : EuclideanPoint (n + 1)) :
    Continuous fun u : unitSphere (n + 1) => R ^ n • actCoordCLM ρ (cliffordMulCoord (n + 1)
      (𝔈 (taylorKernel (n + 1) k x (0 + R • 𝔢 u))) (cliffordVectorCoord (n + 1) (𝔢 u))) := by
  have hA : Continuous fun u : unitSphere (n + 1) => 𝔈 (taylorKernel (n + 1) k x (0 + R • 𝔢 u)) := by
    have h1 := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
        (EuclideanCliffordCoordinates (n + 1)) fun _ => x).continuous.comp
        (continuous_taylorKernelCMM_sphere k hR)
    refine h1.congr fun u => ?_
    simp only [Function.comp_apply, ContinuousMultilinearMap.apply_apply, taylorKernel,
      LinearEquiv.apply_symm_apply]
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have h3 : Continuous fun u : unitSphere (n + 1) => actCoordCLM ρ (cliffordMulCoord (n + 1)
      (𝔈 (taylorKernel (n + 1) k x (0 + R • 𝔢 u))) (cliffordVectorCoord (n + 1) (𝔢 u))) :=
    (actCoordCLM ρ).continuous.comp (((cliffordMulCoord (n + 1)).continuous.comp hA).clm_apply hv)
  exact h3.const_smul (R ^ n)

/-- The Cauchy kernel `ω ↦ Rⁿ ρ(E(Rω − x) ω)` as a continuous family of operators on `W`, `|x| ≠ R`. -/
theorem continuous_cauchyFlux_kernel (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    {R : ℝ} (hR : 0 ≤ R) {x : EuclideanPoint (n + 1)} (hx : euclideanNorm (x - 0) ≠ R) :
    Continuous fun u : unitSphere (n + 1) => R ^ n • actCoordCLM ρ
      (𝔈 (fundamentalSolution (n + 1) (0 + R • 𝔢 u - x) * ι (𝔢 u))) := by
  have h : Continuous fun u : unitSphere (n + 1) => actCoordCLM ρ
      (𝔈 (fundamentalSolution (n + 1) (0 + R • 𝔢 u - x) * ι (𝔢 u))) :=
    (actCoordCLM ρ).continuous.comp (continuous_fundamentalSolution_sub_mul_ι hR hx)
  exact h.const_smul (R ^ n)

/-- The integrand `Rⁿ ρ(κₖ(x, Rω) ω) h(Rω)` is continuous in `ω`. -/
theorem continuous_taylorFlux_integrand (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    (k : ℕ) {R : ℝ} (hR : 0 < R) (x : EuclideanPoint (n + 1)) {h : unitSphere (n + 1) → W}
    (hh : Continuous h) :
    Continuous fun u : unitSphere (n + 1) =>
      R ^ n • ρ (taylorKernel (n + 1) k x (0 + R • 𝔢 u) * ι (𝔢 u)) (h u) := by
  simp only [act_mul_ι_eq]
  have h := (continuous_taylorFlux_kernel ρ k hR x).clm_apply hh
  simpa only [smul_apply] using h

/-- **The flux of `κₖ`, bounded**: `|∫_{|y|=R} κₖ(x, y) dσ_y h(y)| ≤ K (|x|/(θR))ᵏ H` when `|h| ≤ H` on
the sphere, `n + 1 ≥ 2`. -/
theorem exists_norm_actFlux_taylorKernel_le (hn : 2 ≤ n + 1)
    (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) {R : ℝ} (hR : 0 < R) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ K, 0 ≤ K ∧ ∀ (k : ℕ) (x : EuclideanPoint (n + 1)) (h : EuclideanPoint (n + 1) → W) (H : ℝ),
      (∀ u : unitSphere (n + 1), ‖h (0 + R • 𝔢 u)‖ ≤ H) →
      ‖actFlux ρ 0 R (fun y => taylorKernel (n + 1) k x y) h‖ ≤
        K * (euclideanNorm x / (θ * R)) ^ k * H := by
  obtain ⟨K, hK, hb⟩ := exists_norm_taylorFlux_integrand_le hn ρ hR hθ0 hθ1
  refine ⟨K * (sphereMeasure (n + 1)).real univ, mul_nonneg hK measureReal_nonneg, fun k x h H hH => ?_⟩
  have hq : 0 ≤ (euclideanNorm x / (θ * R)) ^ k := by
    have := euclideanNorm_nonneg x; positivity
  have h1 := norm_integral_le_of_norm_le_const (μ := sphereMeasure (n + 1))
    (f := fun u => R ^ n • ρ (taylorKernel (n + 1) k x (0 + R • 𝔢 u) * ι (𝔢 u)) (h (0 + R • 𝔢 u)))
    (C := K * (euclideanNorm x / (θ * R)) ^ k * H)
    (Eventually.of_forall fun u => (hb k x u _).trans (by gcongr; exact hH u))
  refine (show ‖actFlux ρ 0 R (fun y => taylorKernel (n + 1) k x y) h‖ ≤ _ from h1).trans_eq ?_
  ring

/-- **The Cauchy flux as a series of the fluxes of the `κₖ`**, `n + 1 ≥ 2`, `|x| < R`:
`∫_{|y|=R} E(y − x) dσ_y h(y) = ∑ₖ ∫_{|y|=R} κₖ(x, y) dσ_y h(y)` for `h` continuous on the sphere. -/
theorem hasSum_actFlux_taylorKernel (hn : 2 ≤ n + 1)
    (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) {R : ℝ} (hR : 0 < R)
    {x : EuclideanPoint (n + 1)} (hx : euclideanNorm x < R) {h : EuclideanPoint (n + 1) → W}
    (hh : Continuous fun u : unitSphere (n + 1) => h (0 + R • 𝔢 u)) :
    HasSum (fun k => actFlux ρ 0 R (fun y => taylorKernel (n + 1) k x y) h)
      (actFlux ρ 0 R (fun y => fundamentalSolution (n + 1) (y - x)) h) := by
  set θ := (1 + euclideanNorm x / R) / 2
  have hxR : euclideanNorm x / R < 1 := (div_lt_one hR).2 hx
  have hx0 : 0 ≤ euclideanNorm x / R := div_nonneg (euclideanNorm_nonneg x) hR.le
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by simp only [θ]; linarith
  set q := euclideanNorm x / (θ * R)
  have hq0 : 0 ≤ q := div_nonneg (euclideanNorm_nonneg x) (mul_pos hθ0 hR).le
  have hq1 : q < 1 := by
    simp only [q]
    rw [div_lt_one (mul_pos hθ0 hR)]
    have : euclideanNorm x = euclideanNorm x / R * R := by field_simp
    rw [this]
    exact mul_lt_mul_of_pos_right (by simp only [θ]; linarith) hR
  obtain ⟨K, hK, hb⟩ := exists_norm_taylorFlux_integrand_le hn ρ hR hθ0 hθ1
  obtain ⟨H, hH⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuousOn
  unfold actFlux
  refine hasSum_integral_of_dominated_convergence (fun k _ => K * q ^ k * H)
    (fun k => (continuous_taylorFlux_integrand ρ k hR x hh).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun u => (hb k x u _).trans (by gcongr; exact hH u trivial))
    (Eventually.of_forall fun _ =>
      ((summable_geometric_of_lt_one hq0 hq1).mul_left K).mul_right H)
    (integrable_const _) (Eventually.of_forall fun u => ?_)
  set y : EuclideanPoint (n + 1) := 0 + R • 𝔢 u
  have hxy : euclideanNorm x < euclideanNorm y := by
    rw [euclideanNorm_zero_add_sphere hR.le u]; exact hx
  set L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] W := R ^ n •
    (ContinuousLinearMap.apply ℝ W (h y)).comp
      ((actCoordCLM ρ).comp ((cliffordMulCoord (n + 1)).flip (cliffordVectorCoord (n + 1) (𝔢 u))))
  have hs := (hasSum_taylorKernel (by omega) hxy).mapL L
  simp only [act_mul_ι_eq]
  exact hs

theorem actCoordCLM_apply_symm (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    (c : EuclideanCliffordCoordinates (n + 1)) (w : W) : actCoordCLM ρ c w = ρ ((𝔈).symm c) w := by
  rw [← actCoordCLM_apply, LinearEquiv.apply_symm_apply]

/-- `ρ(eᵢ)` against `ρ` in coordinates: left multiplication by `eᵢ` (`cliffordCoordinateMulι`). -/
theorem act_ι_actCoordCLM (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) (i : Fin (n + 1))
    (c : EuclideanCliffordCoordinates (n + 1)) (w : W) :
    ρ (ι (standardBasisVector i)) (actCoordCLM ρ c w) =
      actCoordCLM ρ (cliffordCoordinateMulι i c) w := by
  rw [actCoordCLM_apply_symm, actCoordCLM_apply_symm]
  simp [cliffordCoordinateMulι, Module.End.mul_apply]

omit [FiniteDimensional ℝ W] in
/-- `actDirac` of a multilinear diagonal. -/
theorem actDirac_multilinear_diag (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) {k : ℕ}
    (N : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1)) W)
    (x : EuclideanPoint (n + 1)) :
    actDirac ρ (fun x => N fun _ => x) x =
      ∑ i, ρ (ι (standardBasisVector i)) (N.linearDeriv (fun _ => x) fun _ => standardBasisVector i) := by
  simp only [actDirac, coordPartial_multilinear_diag]

/-- **The flux of `κₖ` is a homogeneous monogenic polynomial in `x`**: for `h` continuous on the sphere
of radius `R > 0`, `x ↦ ∫_{|y|=R} κₖ(x, y) dσ_y h(y)` is the diagonal `N(x, …, x)` of a continuous
multilinear map, and for `n + 1 ≥ 2` its block Dirac operator vanishes: the integral of the
multilinear kernels `κₖ(·, Rω)`, each monogenic (`sum_cliffordCoordinateMulι_linearDeriv_taylorKernelCMM`). -/
theorem exists_actFlux_taylorKernel_eq_diag (hn : 2 ≤ n + 1)
    (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W) (k : ℕ) {R : ℝ} (hR : 0 < R)
    {h : EuclideanPoint (n + 1) → W} (hh : Continuous fun u : unitSphere (n + 1) => h (0 + R • 𝔢 u)) :
    ∃ N : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (n + 1)) W,
      (∀ x, actFlux ρ 0 R (fun y => taylorKernel (n + 1) k x y) h = N fun _ => x) ∧
      ∀ x, actDirac ρ (fun x => N fun _ => x) x = 0 := by
  set M := fun u : unitSphere (n + 1) => taylorKernelCMM (n + 1) k (0 + R • 𝔢 u)
  set w := fun u : unitSphere (n + 1) => ρ (ι (𝔢 u)) (h (0 + R • 𝔢 u))
  set Φ := fun u : unitSphere (n + 1) =>
    R ^ n • ((actCoordCLM ρ).flip (w u)).compContinuousMultilinearMap (M u)
  have hM : Continuous M := continuous_taylorKernelCMM_sphere k hR
  have hw : Continuous w := by
    have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
      (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
    refine (((actCoordCLM ρ).continuous.comp hv).clm_apply hh).congr fun u => ?_
    simp [w, cliffordVectorCoord_apply, actCoordCLM_apply]
  have hΦ : Continuous Φ :=
    (((ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin k => EuclideanPoint (n + 1))
      (EuclideanCliffordCoordinates (n + 1)) W).continuous.comp
        ((actCoordCLM ρ).flip.continuous.comp hw)).clm_apply hM).const_smul (R ^ n)
  have hint : ∀ m : Fin k → EuclideanPoint (n + 1),
      Integrable (fun u => Φ u m) (sphereMeasure (n + 1)) := fun m =>
    integrable_sphereMeasure_of_continuous
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanPoint (n + 1)) W m).continuous.comp hΦ)
  set N := ∫ u, Φ u ∂sphereMeasure (n + 1)
  have heval : ∀ m, N m = ∫ u, Φ u m ∂sphereMeasure (n + 1) := fun m =>
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanPoint (n + 1)) W m).integral_comp_comm
      (integrable_sphereMeasure_of_continuous hΦ)).symm
  have hΦapply : ∀ u m, Φ u m = R ^ n • actCoordCLM ρ (M u m) (w u) := fun u m => by
    simp [Φ]
  refine ⟨N, fun x => ?_, fun x => ?_⟩
  · rw [heval]
    unfold actFlux
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hΦapply, actCoordCLM_apply_symm, M, w, map_mul, Module.End.mul_apply, taylorKernel]
  · rw [actDirac_multilinear_diag]
    have hD : ∀ i, N.linearDeriv (fun _ => x) (fun _ => standardBasisVector i) =
        ∫ u, R ^ n • actCoordCLM ρ ((M u).linearDeriv (fun _ => x) fun _ => standardBasisVector i)
          (w u) ∂sphereMeasure (n + 1) := fun i => by
      simp only [ContinuousMultilinearMap.linearDeriv_apply, heval]
      rw [← integral_finsetSum _ fun p _ => hint _]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [hΦapply, map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]
    have hint' : ∀ i, Integrable (fun u => R ^ n • actCoordCLM ρ
        ((M u).linearDeriv (fun _ => x) fun _ => standardBasisVector i) (w u))
        (sphereMeasure (n + 1)) := fun i => by
      refine (integrable_finsetSum Finset.univ fun p _ => hint (Function.update (fun _ => x) p
        (standardBasisVector i))).congr (Eventually.of_forall fun u => ?_)
      simp only [hΦapply, ContinuousMultilinearMap.linearDeriv_apply, map_sum,
        FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]
    simp only [hD]
    have hρ : ∀ i (g : unitSphere (n + 1) → W), Integrable g (sphereMeasure (n + 1)) →
        ρ (ι (standardBasisVector i)) (∫ u, g u ∂sphereMeasure (n + 1)) =
          ∫ u, ρ (ι (standardBasisVector i)) (g u) ∂sphereMeasure (n + 1) := fun i g hg =>
      ((LinearMap.toContinuousLinearMap (ρ (ι (standardBasisVector i)))).integral_comp_comm hg).symm
    simp only [fun i => hρ i _ (hint' i)]
    rw [← integral_finsetSum _ fun i _ => ?_]
    · refine (integral_congr_ae (Eventually.of_forall fun u => ?_)).trans (integral_zero _ _)
      simp only [map_smul, act_ι_actCoordCLM, ← Finset.smul_sum, ← sum_apply,
        ← map_sum, M, sum_cliffordCoordinateMulι_linearDeriv_taylorKernelCMM hn
          (zero_add_sphere_ne_zero hR u), map_zero, zero_apply, smul_zero]
    · exact (LinearMap.toContinuousLinearMap (ρ (ι (standardBasisVector i)))).integrable_comp
        (hint' i)

omit [FiniteDimensional ℝ W] in
theorem actFlux_smul_kernel (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    (c : EuclideanPoint (n + 1)) (R t : ℝ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (h : EuclideanPoint (n + 1) → W) :
    actFlux ρ c R (fun y => t • g y) h = t • actFlux ρ c R g h := by
  unfold actFlux
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, smul_comm t]

omit [FiniteDimensional ℝ W] in
theorem actFlux_smul_fun (ρ : EuclideanCliffordAlgebra (n + 1) →ₐ[ℝ] Module.End ℝ W)
    (c : EuclideanPoint (n + 1)) (R t : ℝ)
    (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (h : EuclideanPoint (n + 1) → W) :
    actFlux ρ c R g (fun y => t • h y) = t • actFlux ρ c R g h := by
  unfold actFlux
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [map_smul, smul_comm t]

theorem taylorKernel_smul (k : ℕ) (t : ℝ) (x y : EuclideanPoint (n + 1)) :
    taylorKernel (n + 1) k (t • x) y = t ^ k • taylorKernel (n + 1) k x y := by
  simp only [taylorKernel, taylorKernelCMM_smul, map_smul]

end OneBlock

section TwoBlocks

/-- A double series from its iterated sums: if `∑ₖ T(k, l) = s(l)`, `∑ₗ s(l) = σ` and
`|T(k, l)| ≤ u(k) v(l)` with `u`, `v` summable, then `∑_{(k,l)} T(k, l) = σ`. -/
theorem hasSum_prod_of_hasSum_of_norm_le {α β V : Type*} [NormedAddCommGroup V]
    [CompleteSpace V] {T : α → β → V} {s : β → V} {σ : V} {u : α → ℝ} {v : β → ℝ}
    (hu : Summable u) (hv : Summable v) (hu0 : 0 ≤ u) (hv0 : 0 ≤ v)
    (hT : ∀ k l, ‖T k l‖ ≤ u k * v l) (hs : ∀ l, HasSum (fun k => T k l) (s l))
    (hσ : HasSum s σ) : HasSum (fun p : α × β => T p.1 p.2) σ := by
  have hsum : Summable fun p : α × β => T p.1 p.2 :=
    .of_norm_bounded (hu.mul_of_nonneg hv hu0 hv0) fun p => hT p.1 p.2
  have hswap : HasSum (fun p : β × α => T p.2 p.1) (∑' p : α × β, T p.1 p.2) :=
    (Equiv.prodComm β α).hasSum_iff.2 hsum.hasSum
  have h := hswap.prod_fiberwise fun l => hs l
  rw [← h.unique hσ]
  exact hsum.hasSum

/-- `θ = (1 + s/R)/2 ∈ (0, 1)` and `s/(θR) ∈ [0, 1)` for `0 ≤ s < R`. -/
theorem taylorRatio_lt_one {s R : ℝ} (hs : 0 ≤ s) (hsR : s < R) :
    0 < (1 + s / R) / 2 ∧ (1 + s / R) / 2 < 1 ∧ 0 ≤ s / ((1 + s / R) / 2 * R) ∧
      s / ((1 + s / R) / 2 * R) < 1 := by
  have hR : 0 < R := hs.trans_lt hsR
  have h1 : s / R < 1 := (div_lt_one hR).2 hsR
  have h0 : 0 ≤ s / R := div_nonneg hs hR.le
  have hθ0 : 0 < (1 + s / R) / 2 := by positivity
  refine ⟨hθ0, by linarith, div_nonneg hs (mul_pos hθ0 hR).le, ?_⟩
  rw [div_lt_one (mul_pos hθ0 hR)]
  have : (1 + s / R) / 2 * R = (R + s) / 2 := by field_simp
  rw [this]; linarith

variable {a b : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The terms of the Taylor series** of `f` on the product of the balls `|x₁| < R₁`, `|x₂| < R₂`
[DSS92, II.3.3, Theorem 3.3.2, p. 246]:
`P_{(k,l)} f(x) = ∫_{|y₁|=R₁} κₖ(x₁, y₁) dσ_{y₁} ∫_{|y₂|=R₂} κₗ(x₂, y₂) dσ_{y₂} f(y₁, y₂)`, the two
Cauchy kernels of Theorem 3.2.2 replaced by their homogeneous Taylor terms. -/
def sepTaylorTerm (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (R₁ R₂ : ℝ)
    (f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) (k l : ℕ)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) : W :=
  actFlux ρ₁ 0 R₁ (fun y₁ => taylorKernel (a + 1) k x.1 y₁) fun y₁ =>
    actFlux ρ₂ 0 R₂ (fun y₂ => taylorKernel (b + 1) l x.2 y₂) fun y₂ => f (y₁, y₂)

omit [NormedSpace ℝ W] [FiniteDimensional ℝ W] in
theorem continuous_sphere_prod_of_continuousOn {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hc : ContinuousOn f (euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂)) :
    Continuous fun q : unitSphere (a + 1) × unitSphere (b + 1) =>
      f (0 + R₁ • euclideanSpaceEquiv (a + 1) q.1, 0 + R₂ • euclideanSpaceEquiv (b + 1) q.2) := by
  have hp₁ : Continuous fun u : unitSphere (a + 1) =>
      (0 : EuclideanPoint (a + 1)) + R₁ • euclideanSpaceEquiv (a + 1) u :=
    continuous_const.add (((euclideanSpaceEquiv (a + 1)).continuous.comp continuous_subtype_val).const_smul R₁)
  have hp₂ : Continuous fun u : unitSphere (b + 1) =>
      (0 : EuclideanPoint (b + 1)) + R₂ • euclideanSpaceEquiv (b + 1) u :=
    continuous_const.add (((euclideanSpaceEquiv (b + 1)).continuous.comp continuous_subtype_val).const_smul R₂)
  exact hc.comp_continuous ((hp₁.comp continuous_fst).prodMk (hp₂.comp continuous_snd))
    fun q => ⟨sphere_point_mem_euclideanClosedBall 0 hR₁ q.1,
      sphere_point_mem_euclideanClosedBall 0 hR₂ q.2⟩

/-- The inner flux `y₁ ↦ ∫_{|y₂|=R₂} κₗ(x₂, y₂) dσ_{y₂} f(y₁, y₂)` is continuous on the sphere
`|y₁| = R₁` for `f` continuous on the closed product. -/
theorem continuous_inner_actFlux_taylorKernel
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (l : ℕ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR₂ : 0 < R₂) (x₂ : EuclideanPoint (b + 1))
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hc : ContinuousOn f (euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂)) :
    Continuous fun u : unitSphere (a + 1) =>
      actFlux ρ₂ 0 R₂ (fun y₂ => taylorKernel (b + 1) l x₂ y₂) fun y₂ =>
        f (0 + R₁ • euclideanSpaceEquiv (a + 1) u, y₂) := by
  have hF := continuous_sphere_prod_of_continuousOn hR₁ hR₂.le hc
  have hK := continuous_taylorFlux_kernel ρ₂ l hR₂ x₂
  have hG : Continuous (Function.uncurry fun (u₁ : unitSphere (a + 1)) (u₂ : unitSphere (b + 1)) =>
      (R₂ ^ b • actCoordCLM ρ₂ (cliffordMulCoord (b + 1)
        (euclideanCliffordCoordinateEquiv (b + 1) (taylorKernel (b + 1) l x₂
          (0 + R₂ • euclideanSpaceEquiv (b + 1) u₂)))
        (cliffordVectorCoord (b + 1) (euclideanSpaceEquiv (b + 1) u₂))))
      (f (0 + R₁ • euclideanSpaceEquiv (a + 1) u₁, 0 + R₂ • euclideanSpaceEquiv (b + 1) u₂))) :=
    (hK.comp continuous_snd).clm_apply hF
  have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure (b + 1)) hG isCompact_univ
  simp only [Measure.restrict_univ] at h
  refine h.congr fun u => ?_
  unfold actFlux
  refine integral_congr_ae (Eventually.of_forall fun u₂ => ?_)
  simp only [smul_apply, act_mul_ι_eq]

/-- **The normal bound** [DSS92, II.3.3, Theorem 3.3.2]: for `0 ≤ sⱼ < Rⱼ` there are `C` and
`r₁, r₂ ∈ [0, 1)` with `|P_{(k,l)} f(x)| ≤ C r₁ᵏ r₂ˡ` for `|x₁| ≤ s₁`, `|x₂| ≤ s₂`, blocks of
dimension at least `2`, `f` continuous on the closed product. -/
theorem exists_norm_sepTaylorTerm_le (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ}
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hc : ContinuousOn f (euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂)) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁R : s₁ < R₁) (hs₂ : 0 ≤ s₂) (hs₂R : s₂ < R₂) :
    ∃ C r₁ r₂ : ℝ, 0 ≤ C ∧ 0 ≤ r₁ ∧ r₁ < 1 ∧ 0 ≤ r₂ ∧ r₂ < 1 ∧
      ∀ k l (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
        euclideanNorm x.1 ≤ s₁ → euclideanNorm x.2 ≤ s₂ →
          ‖sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l x‖ ≤ C * r₁ ^ k * r₂ ^ l := by
  have hR₁ : 0 < R₁ := hs₁.trans_lt hs₁R
  have hR₂ : 0 < R₂ := hs₂.trans_lt hs₂R
  obtain ⟨hθ₁0, hθ₁1, hr₁0, hr₁1⟩ := taylorRatio_lt_one hs₁ hs₁R
  obtain ⟨hθ₂0, hθ₂1, hr₂0, hr₂1⟩ := taylorRatio_lt_one hs₂ hs₂R
  obtain ⟨K₁, hK₁, hb₁⟩ := exists_norm_actFlux_taylorKernel_le ha ρ₁ hR₁ hθ₁0 hθ₁1
  obtain ⟨K₂, hK₂, hb₂⟩ := exists_norm_actFlux_taylorKernel_le hb ρ₂ hR₂ hθ₂0 hθ₂1
  obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sphere_prod_of_continuousOn hR₁.le hR₂.le hc).continuousOn
  set θ₁ := (1 + s₁ / R₁) / 2
  set θ₂ := (1 + s₂ / R₂) / 2
  refine ⟨K₁ * K₂ * max S 0, s₁ / (θ₁ * R₁), s₂ / (θ₂ * R₂), by positivity, hr₁0, hr₁1, hr₂0, hr₂1,
    fun k l x hx₁ hx₂ => ?_⟩
  have hq₁ : (euclideanNorm x.1 / (θ₁ * R₁)) ^ k ≤ (s₁ / (θ₁ * R₁)) ^ k := by
    have := euclideanNorm_nonneg x.1
    gcongr
  have hq₂ : (euclideanNorm x.2 / (θ₂ * R₂)) ^ l ≤ (s₂ / (θ₂ * R₂)) ^ l := by
    have := euclideanNorm_nonneg x.2
    gcongr
  have hinner : ∀ u₁ : unitSphere (a + 1),
      ‖actFlux ρ₂ 0 R₂ (fun y₂ => taylorKernel (b + 1) l x.2 y₂) fun y₂ =>
        f (0 + R₁ • euclideanSpaceEquiv (a + 1) u₁, y₂)‖ ≤
        K₂ * (euclideanNorm x.2 / (θ₂ * R₂)) ^ l * max S 0 := fun u₁ =>
    hb₂ l x.2 _ _ fun u₂ => (hS (u₁, u₂) trivial).trans (le_max_left _ _)
  refine (hb₁ k x.1 _ _ hinner).trans ?_
  have h0 : 0 ≤ (euclideanNorm x.1 / (θ₁ * R₁)) ^ k := by
    have := euclideanNorm_nonneg x.1; positivity
  calc K₁ * (euclideanNorm x.1 / (θ₁ * R₁)) ^ k * (K₂ * (euclideanNorm x.2 / (θ₂ * R₂)) ^ l * max S 0)
      ≤ K₁ * (s₁ / (θ₁ * R₁)) ^ k * (K₂ * (s₂ / (θ₂ * R₂)) ^ l * max S 0) := by
        have := euclideanNorm_nonneg x.2
        have : 0 ≤ θ₂ * R₂ := (mul_pos hθ₂0 hR₂).le
        gcongr
    _ = _ := by ring

/-- **The Taylor series of a separately monogenic function on a product of balls**
[DSS92, II.3.3, Theorem 3.3.2, p. 246], blocks of dimension at least `2`: for `f` separately
monogenic near `B̄(0, R₁) × B̄(0, R₂)` and continuous there, `f(x) = ∑_{(k,l)} P_{(k,l)} f(x)` on the
open product. The Cauchy formula on the product (`actFlux_actFlux_fundamentalSolution_sub`) with
each kernel expanded (`hasSum_actFlux_taylorKernel`), the inner series under the outer integral by
dominated convergence, and the double series from the normal bound
(`exists_norm_sepTaylorTerm_le`). -/
theorem hasSum_sepTaylorTerm (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ}
    {x₁ : EuclideanPoint (a + 1)} {x₂ : EuclideanPoint (b + 1)}
    (hx₁ : x₁ ∈ euclideanBall 0 R₁) (hx₂ : x₂ ∈ euclideanBall 0 R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂ ⊆ Ω)
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω)
    (hc : ContinuousOn f (euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂)) :
    HasSum (fun p : ℕ × ℕ => sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f p.1 p.2 (x₁, x₂)) (f (x₁, x₂)) := by
  have hx₁' : euclideanNorm x₁ < R₁ := by simpa [euclideanBall] using hx₁
  have hx₂' : euclideanNorm x₂ < R₂ := by simpa [euclideanBall] using hx₂
  have hR₁ : 0 < R₁ := (euclideanNorm_nonneg _).trans_lt hx₁'
  have hR₂ : 0 < R₂ := (euclideanNorm_nonneg _).trans_lt hx₂'
  obtain ⟨C, r₁, r₂, hC, hr₁0, hr₁1, hr₂0, hr₂1, hT⟩ := exists_norm_sepTaylorTerm_le ha hb ρ₁ ρ₂ hc
    (euclideanNorm_nonneg x₁) hx₁' (euclideanNorm_nonneg x₂) hx₂'
  -- the inner bound
  obtain ⟨hθ0, hθ1, hq0, hq1⟩ := taylorRatio_lt_one (euclideanNorm_nonneg x₂) hx₂'
  obtain ⟨K₂, hK₂, hb₂⟩ := exists_norm_actFlux_taylorKernel_le hb ρ₂ hR₂ hθ0 hθ1
  have hF := continuous_sphere_prod_of_continuousOn hR₁.le hR₂.le hc
  obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨q, hqdef⟩ : ∃ q, q = euclideanNorm x₂ / ((1 + euclideanNorm x₂ / R₂) / 2 * R₂) := ⟨_, rfl⟩
  rw [← hqdef] at hq0 hq1
  obtain ⟨g, hgdef⟩ : ∃ g : ℕ → EuclideanPoint (a + 1) → W, g = fun l y₁ =>
      actFlux ρ₂ 0 R₂ (fun y₂ => taylorKernel (b + 1) l x₂ y₂) fun y₂ => f (y₁, y₂) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : EuclideanPoint (a + 1) → W, G = fun y₁ =>
      actFlux ρ₂ 0 R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂)) fun y₂ => f (y₁, y₂) :=
    ⟨_, rfl⟩
  have hg : ∀ l (u : unitSphere (a + 1)),
      ‖g l (0 + R₁ • euclideanSpaceEquiv (a + 1) u)‖ ≤ K₂ * q ^ l * max S 0 := fun l u => by
    rw [hgdef, hqdef]
    exact hb₂ l x₂ _ _ fun u₂ => (hS (u, u₂) trivial).trans (le_max_left _ _)
  have hgc : ∀ l, Continuous fun u : unitSphere (a + 1) =>
      g l (0 + R₁ • euclideanSpaceEquiv (a + 1) u) := fun l => by
    rw [hgdef]
    exact continuous_inner_actFlux_taylorKernel ρ₂ l hR₁.le hR₂ x₂ hc
  -- the outer kernel
  have hx₁ne : euclideanNorm (x₁ - 0) ≠ R₁ := by rw [sub_zero]; exact hx₁'.ne
  have hK := continuous_cauchyFlux_kernel ρ₁ hR₁.le hx₁ne
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  have hKw : ∀ (u : unitSphere (a + 1)) (w : W),
      R₁ ^ a • ρ₁ (fundamentalSolution (a + 1) (0 + R₁ • euclideanSpaceEquiv (a + 1) u - x₁) *
        CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (euclideanSpaceEquiv (a + 1) u)) w =
      (R₁ ^ a • actCoordCLM ρ₁ (euclideanCliffordCoordinateEquiv (a + 1)
        (fundamentalSolution (a + 1) (0 + R₁ • euclideanSpaceEquiv (a + 1) u - x₁) *
          CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (euclideanSpaceEquiv (a + 1) u)))) w :=
    fun u w => by rw [smul_apply, actCoordCLM_apply]
  -- the inner series under the outer integral
  have hstep1 : HasSum (fun l => actFlux ρ₁ 0 R₁
      (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁)) (g l))
      (actFlux ρ₁ 0 R₁ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁)) G) := by
    unfold actFlux
    simp only [hKw]
    refine hasSum_integral_of_dominated_convergence (fun l _ => max B 0 * (K₂ * q ^ l * max S 0))
      (fun l => (hK.clm_apply (hgc l)).aestronglyMeasurable)
      (fun l => Eventually.of_forall fun u => ?_)
      (Eventually.of_forall fun _ =>
        ((summable_geometric_of_lt_one hq0 hq1).mul_left K₂ |>.mul_right (max S 0)).mul_left _)
      (integrable_const _) (Eventually.of_forall fun u => ?_)
    · refine ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
      exact mul_le_mul ((hB u trivial).trans (le_max_left _ _)) (hg l u) (norm_nonneg _)
        (le_max_right _ _)
    · have hcont : Continuous fun u₂ : unitSphere (b + 1) =>
          f (0 + R₁ • euclideanSpaceEquiv (a + 1) u, 0 + R₂ • euclideanSpaceEquiv (b + 1) u₂) :=
        hF.comp (continuous_const.prodMk continuous_id)
      rw [hgdef, hGdef]
      exact (hasSum_actFlux_taylorKernel hb ρ₂ hR₂ hx₂' hcont).mapL _
  have hstep2 : ∀ l, HasSum (fun k => sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (x₁, x₂))
      (actFlux ρ₁ 0 R₁ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁)) (g l)) := fun l => by
    rw [hgdef]
    exact hasSum_actFlux_taylorKernel ha ρ₁ hR₁ hx₁'
      (continuous_inner_actFlux_taylorKernel ρ₂ l hR₁.le hR₂ x₂ hc)
  have hCauchy := actFlux_actFlux_fundamentalSolution_sub ρ₁ ρ₂ hx₁ hx₂ hΩ hsub hf
  rw [← hCauchy, show (fun y₁ => actFlux ρ₂ 0 R₂ (fun y₂ => fundamentalSolution (b + 1) (y₂ - x₂))
    fun y₂ => f (y₁, y₂)) = G from hGdef.symm]
  refine hasSum_prod_of_hasSum_of_norm_le
    (T := fun k l => sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (x₁, x₂))
    (s := fun l => actFlux ρ₁ 0 R₁ (fun y₁ => fundamentalSolution (a + 1) (y₁ - x₁)) (g l))
    (u := fun k => C * r₁ ^ k) (v := fun l => r₂ ^ l)
    ((summable_geometric_of_lt_one hr₁0 hr₁1).mul_left C)
    (summable_geometric_of_lt_one hr₂0 hr₂1) (fun k => by positivity) (fun l => by positivity)
    (fun k l => ?_) hstep2 hstep1
  exact hT k l (x₁, x₂) le_rfl le_rfl

omit [FiniteDimensional ℝ W] in
/-- **`P_{(k,l)} f` is homogeneous of degree `(k, l)`**:
`P_{(k,l)} f(t₁ x₁, t₂ x₂) = t₁ᵏ t₂ˡ P_{(k,l)} f(x₁, x₂)`. -/
theorem sepTaylorTerm_smul (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) (R₁ R₂ : ℝ)
    (f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W) (k l : ℕ) (t₁ t₂ : ℝ)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) :
    sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (t₁ • x.1, t₂ • x.2) =
      (t₁ ^ k * t₂ ^ l) • sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l x := by
  simp only [sepTaylorTerm, taylorKernel_smul, actFlux_smul_kernel, actFlux_smul_fun, smul_smul,
    mul_comm (t₂ ^ l)]

/-- **Uniqueness of bihomogeneous expansions**: if `P(k, l)` is homogeneous of degree `(k, l)`,
`P(k, l)(t₁ x₁, t₂ x₂) = t₁ᵏ t₂ˡ P(k, l)(x)`, and `∑_{(k,l)} P(k, l)(t₁ x₁, t₂ x₂) = 0` for all
small `t₁, t₂ > 0` at every `x`, then every `P(k, l)` vanishes. The double series is summed in `l`
and then in `k`, and the coefficients of the two power series vanish
(`eq_of_hasSum_pow_smul`). -/
theorem eq_zero_of_hasSum_bihomogeneous {E₁ E₂ V : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {P : ℕ → ℕ → E₁ × E₂ → V}
    (hP : ∀ k l (t₁ t₂ : ℝ) (x : E₁ × E₂), P k l (t₁ • x.1, t₂ • x.2) = (t₁ ^ k * t₂ ^ l) • P k l x)
    (h : ∀ x : E₁ × E₂, ∃ ε > 0, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ ε → 0 < t₂ → t₂ ≤ ε →
      HasSum (fun p : ℕ × ℕ => P p.1 p.2 (t₁ • x.1, t₂ • x.2)) 0) :
    ∀ k l x, P k l x = 0 := by
  intro k l x
  obtain ⟨ε, hε, hx⟩ := h x
  set c : ℕ → ℕ → V := fun k l => P k l (ε • x.1, ε • x.2)
  have hc : ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ 1 → 0 < s₂ → s₂ ≤ 1 →
      HasSum (fun p : ℕ × ℕ => (s₁ ^ p.1 * s₂ ^ p.2) • c p.1 p.2) 0 := by
    intro s₁ s₂ hs₁ hs₁1 hs₂ hs₂1
    have := hx (s₁ * ε) (s₂ * ε) (by positivity) (by nlinarith) (by positivity) (by nlinarith)
    convert this using 2 with p
    have h' := hP p.1 p.2 s₁ s₂ (ε • x.1, ε • x.2)
    simp only [smul_smul] at h'
    rw [h']
  -- the coefficients are bounded
  obtain ⟨B, hB⟩ : ∃ B, ∀ k l, ‖c k l‖ ≤ B := by
    have h1 := (hc 1 1 one_pos le_rfl one_pos le_rfl).summable
    simp only [one_pow, mul_one, one_smul] at h1
    obtain ⟨B, hB⟩ := (h1.tendsto_cofinite_zero.norm).bddAbove_range_of_cofinite
    exact ⟨B, fun k l => hB ⟨(k, l), rfl⟩⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 0)
  -- the sums in `l`
  have hA : ∀ s₂ : ℝ, 0 < s₂ → s₂ < 1 → ∀ k, HasSum (fun l => s₂ ^ l • c k l) 0 := by
    intro s₂ hs₂ hs₂1 k
    have hsum : ∀ k, Summable fun l => s₂ ^ l • c k l := fun k =>
      .of_norm_bounded ((summable_geometric_of_lt_one hs₂.le hs₂1).mul_left B) fun l => by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB k l) (by positivity)
    have hfib : ∀ s₁ : ℝ, 0 < s₁ → s₁ < 1 →
        HasSum (fun k => s₁ ^ k • ∑' l, s₂ ^ l • c k l) 0 := by
      intro s₁ hs₁ hs₁1
      refine (hc s₁ s₂ hs₁ hs₁1.le hs₂ hs₂1.le).prod_fiberwise fun k => ?_
      simp only [mul_smul]
      exact (hsum k).hasSum.const_smul _ |>.congr_fun fun l => rfl
    have hbd : ∀ k, ‖∑' l, s₂ ^ l • c k l‖ ≤ B * (1 - s₂)⁻¹ * 1 ^ k := fun k => by
      rw [one_pow, mul_one]
      refine (norm_tsum_le_tsum_norm ?_).trans ?_
      · exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_right (hB k l) (by positivity))
          ((summable_geometric_of_lt_one hs₂.le hs₂1).mul_left B)
      · rw [← tsum_geometric_of_lt_one hs₂.le hs₂1, ← tsum_mul_left]
        refine Summable.tsum_le_tsum (fun l => ?_) ?_ ?_
        · rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
          exact mul_le_mul_of_nonneg_right (hB k l) (by positivity)
        · exact .of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
            exact mul_le_mul_of_nonneg_right (hB k l) (by positivity))
            ((summable_geometric_of_lt_one hs₂.le hs₂1).mul_left B)
        · exact (summable_geometric_of_lt_one hs₂.le hs₂1).mul_left B
    have hz := eq_of_hasSum_pow_smul (k := 0) (b := (0 : V)) one_pos zero_le_one hbd
      fun R hR hR1 => by simpa using hfib R hR hR1
    have hk := hz k
    simp only [ite_self] at hk
    rw [← hk]
    exact (hsum k).hasSum
  -- the coefficients
  have hcl : c k l = 0 := by
    have hz := eq_of_hasSum_pow_smul (k := 0) (b := (0 : V)) (C := B) (r := 1) one_pos zero_le_one
      (fun l => by rw [one_pow, mul_one]; exact hB k l) fun R hR hR1 => by simpa using hA R hR hR1 k
    simpa using hz l
  have h' := hP k l ε ε x
  rw [show c k l = P k l (ε • x.1, ε • x.2) from rfl] at hcl
  rw [hcl] at h'
  exact (smul_eq_zero.1 h'.symm).resolve_left (by positivity)

omit [FiniteDimensional ℝ W] in
/-- Separate monogenicity does not depend on the order of the blocks. -/
theorem IsSeparatelyMonogenicPairOn.swap {ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W}
    {ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W}
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω) :
    IsSeparatelyMonogenicPairOn ρ₂ ρ₁ (f ∘ Prod.swap) (Prod.swap ⁻¹' Ω) :=
  ⟨fun y₁ => hf.2.1 y₁, fun y₂ => hf.1 y₂, fun y hy => hf.2.2.2 y.swap hy,
    fun y hy => hf.2.2.1 y.swap hy⟩

/-- For every `x` the points `(t₁ x₁, t₂ x₂)`, `0 < tⱼ ≤ ε`, lie in the product of the open balls. -/
theorem exists_smul_mem_euclideanBall_prod {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) :
    ∃ ε > 0, ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ ≤ ε → 0 < t₂ → t₂ ≤ ε →
      t₁ • x.1 ∈ euclideanBall 0 R₁ ∧ t₂ • x.2 ∈ euclideanBall 0 R₂ := by
  have h₁ := euclideanNorm_nonneg x.1
  have h₂ := euclideanNorm_nonneg x.2
  refine ⟨min (R₁ / (euclideanNorm x.1 + 1)) (R₂ / (euclideanNorm x.2 + 1)), by positivity,
    fun t₁ t₂ ht₁ ht₁ε ht₂ ht₂ε => ⟨?_, ?_⟩⟩
  · show euclideanNorm (t₁ • x.1 - 0) < R₁
    rw [sub_zero, euclideanNorm_smul, abs_of_pos ht₁]
    have h := ht₁ε.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  · show euclideanNorm (t₂ • x.2 - 0) < R₂
    rw [sub_zero, euclideanNorm_smul, abs_of_pos ht₂]
    have h := ht₂ε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith

/-- **The terms do not depend on the order of the blocks**: `P_{(k,l)} f` built with the `x₁`-flux
outside equals the term built with the `x₂`-flux outside, both expansions of `f` being
bihomogeneous (`eq_zero_of_hasSum_bihomogeneous`). -/
theorem sepTaylorTerm_eq_swap (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂ ⊆ Ω)
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω)
    (hc : ContinuousOn f (euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂)) (k l : ℕ)
    (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)) :
    sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l x = sepTaylorTerm ρ₂ ρ₁ R₂ R₁ (f ∘ Prod.swap) l k x.swap := by
  have hΩ' : IsOpen (Prod.swap ⁻¹' Ω) := hΩ.preimage continuous_swap
  have hsub' : euclideanClosedBall 0 R₂ ×ˢ euclideanClosedBall 0 R₁ ⊆ Prod.swap ⁻¹' Ω :=
    fun y hy => hsub ⟨hy.2, hy.1⟩
  have hc' : ContinuousOn (f ∘ Prod.swap) (euclideanClosedBall 0 R₂ ×ˢ euclideanClosedBall 0 R₁) :=
    hc.comp continuous_swap.continuousOn fun y hy => ⟨hy.2, hy.1⟩
  refine sub_eq_zero.1 (eq_zero_of_hasSum_bihomogeneous
    (P := fun k l x => sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l x -
      sepTaylorTerm ρ₂ ρ₁ R₂ R₁ (f ∘ Prod.swap) l k x.swap) ?_ ?_ k l x)
  · intro k l t₁ t₂ x
    have h2 := sepTaylorTerm_smul ρ₂ ρ₁ R₂ R₁ (f ∘ Prod.swap) l k t₂ t₁ x.swap
    simp only [Prod.swap] at h2 ⊢
    rw [sepTaylorTerm_smul, h2, smul_sub, mul_comm (t₂ ^ l)]
  · intro x
    obtain ⟨ε, hε, hεx⟩ := exists_smul_mem_euclideanBall_prod hR₁ hR₂ x
    refine ⟨ε, hε, fun t₁ t₂ ht₁ ht₁ε ht₂ ht₂ε => ?_⟩
    obtain ⟨hx₁, hx₂⟩ := hεx t₁ t₂ ht₁ ht₁ε ht₂ ht₂ε
    have h1 := hasSum_sepTaylorTerm ha hb ρ₁ ρ₂ hx₁ hx₂ hΩ hsub hf hc
    have h2 := hasSum_sepTaylorTerm hb ha ρ₂ ρ₁ hx₂ hx₁ hΩ' hsub' hf.swap hc'
    have h2' := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h2
    simpa using h1.sub h2'

/-- In the outer variable `x₁`, `P_{(k,l)} f` is a homogeneous monogenic polynomial: the diagonal of a
continuous multilinear map annihilated by the block Dirac operator
(`exists_actFlux_taylorKernel_eq_diag`). -/
theorem exists_sepTaylorTerm_eq_diag_fst (ha : 2 ≤ a + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hc : ContinuousOn f (euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂)) (k l : ℕ)
    (x₂ : EuclideanPoint (b + 1)) :
    ∃ N : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint (a + 1)) W,
      (∀ x₁, sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (x₁, x₂) = N fun _ => x₁) ∧
      ∀ x₁, actDirac ρ₁ (fun x => N fun _ => x) x₁ = 0 :=
  exists_actFlux_taylorKernel_eq_diag ha ρ₁ k hR₁
    (h := fun y₁ => actFlux ρ₂ 0 R₂ (fun y₂ => taylorKernel (b + 1) l x₂ y₂) fun y₂ => f (y₁, y₂))
    (continuous_inner_actFlux_taylorKernel ρ₂ l hR₁.le hR₂ x₂ hc)

/-- **`P_{(k,l)} f` is separately monogenic** [DSS92, II.3.3, Theorem 3.3.2, p. 246]: in each block
it is `C^∞` (a multilinear diagonal) and annihilated by the block Dirac operator; in `x₂` through
`sepTaylorTerm_eq_swap`. -/
theorem isSeparatelyMonogenicPairOn_sepTaylorTerm (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {Ω : Set (EuclideanPoint (a + 1) × EuclideanPoint (b + 1))} (hΩ : IsOpen Ω)
    (hsub : euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂ ⊆ Ω)
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f Ω)
    (hc : ContinuousOn f (euclideanClosedBall 0 R₁ ×ˢ euclideanClosedBall 0 R₂)) (k l : ℕ) :
    IsSeparatelyMonogenicPairOn ρ₁ ρ₂ (sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l) univ := by
  have hc' : ContinuousOn (f ∘ Prod.swap) (euclideanClosedBall 0 R₂ ×ˢ euclideanClosedBall 0 R₁) :=
    hc.comp continuous_swap.continuousOn fun y hy => ⟨hy.2, hy.1⟩
  have hfst : ∀ x₂, (fun x₁ => sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (x₁, x₂)) =
      fun x₁ => (exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₁ ρ₂ hR₁ hR₂ hc k l x₂).choose
        fun _ => x₁ := fun x₂ =>
    funext (exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₁ ρ₂ hR₁ hR₂ hc k l x₂).choose_spec.1
  have hsnd : ∀ x₁, (fun x₂ => sepTaylorTerm ρ₁ ρ₂ R₁ R₂ f k l (x₁, x₂)) =
      fun x₂ => (exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₂ ρ₁ hR₂ hR₁ hc' l k x₁).choose
        fun _ => x₂ := fun x₁ => funext fun x₂ => by
    rw [sepTaylorTerm_eq_swap ha hb ρ₁ ρ₂ hR₁ hR₂ hΩ hsub hf hc]
    exact (exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₂ ρ₁ hR₂ hR₁ hc' l k x₁).choose_spec.1 x₂
  refine ⟨fun x₂ => ?_, fun x₁ => ?_, fun y _ => ?_, fun y _ => ?_⟩
  · rw [hfst]
    exact (ContinuousMultilinearMap.contDiff _ |>.comp
      (contDiff_pi.2 fun _ => contDiff_id)).contDiffOn
  · rw [hsnd]
    exact (ContinuousMultilinearMap.contDiff _ |>.comp
      (contDiff_pi.2 fun _ => contDiff_id)).contDiffOn
  · rw [hfst]
    exact (exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₁ ρ₂ hR₁ hR₂ hc k l y.2).choose_spec.2 y.1
  · rw [hsnd]
    exact (exists_sepTaylorTerm_eq_diag_fst (by omega) ρ₂ ρ₁ hR₂ hR₁ hc' l k y.1).choose_spec.2 y.2

omit [FiniteDimensional ℝ W] in
theorem euclideanClosedBall_prod_subset {R₁ R₂ r₁ r₂ : ℝ} (h₁ : r₁ < R₁) (h₂ : r₂ < R₂) :
    euclideanClosedBall (0 : EuclideanPoint (a + 1)) r₁ ×ˢ euclideanClosedBall (0 : EuclideanPoint (b + 1)) r₂ ⊆
      euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂ :=
  fun _ hy => ⟨show euclideanNorm _ < R₁ from lt_of_le_of_lt hy.1 h₁,
    show euclideanNorm _ < R₂ from lt_of_le_of_lt hy.2 h₂⟩

/-- **Uniqueness**: two bihomogeneous families whose double series both sum to `f` on the product of
the open balls coincide [DSS92, II.3.3, Theorem 3.3.2, "a unique sequence", p. 246]. -/
theorem eq_of_hasSum_bihomogeneous_euclideanBall {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    {P Q : ℕ → ℕ → EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hP : ∀ k l (t₁ t₂ : ℝ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      P k l (t₁ • x.1, t₂ • x.2) = (t₁ ^ k * t₂ ^ l) • P k l x)
    (hQ : ∀ k l (t₁ t₂ : ℝ) (x : EuclideanPoint (a + 1) × EuclideanPoint (b + 1)),
      Q k l (t₁ • x.1, t₂ • x.2) = (t₁ ^ k * t₂ ^ l) • Q k l x)
    (hPs : ∀ x ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂, HasSum (fun p : ℕ × ℕ => P p.1 p.2 x) (f x))
    (hQs : ∀ x ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂, HasSum (fun p : ℕ × ℕ => Q p.1 p.2 x) (f x))
    (k l : ℕ) : P k l = Q k l := by
  funext x
  refine sub_eq_zero.1 (eq_zero_of_hasSum_bihomogeneous (P := fun k l x => P k l x - Q k l x)
    (fun k l t₁ t₂ x => by rw [hP, hQ, smul_sub]) (fun x => ?_) k l x)
  obtain ⟨ε, hε, hεx⟩ := exists_smul_mem_euclideanBall_prod hR₁ hR₂ x
  refine ⟨ε, hε, fun t₁ t₂ ht₁ ht₁ε ht₂ ht₂ε => ?_⟩
  obtain ⟨hx₁, hx₂⟩ := hεx t₁ t₂ ht₁ ht₁ε ht₂ ht₂ε
  have h := (hPs (t₁ • x.1, t₂ • x.2) ⟨hx₁, hx₂⟩).sub (hQs (t₁ • x.1, t₂ • x.2) ⟨hx₁, hx₂⟩)
  rw [sub_self] at h
  exact h

/-- **The terms do not depend on the radii**: for `0 < rⱼ ≤ r'ⱼ < Rⱼ` and `f` separately monogenic
and continuous on the product of the open balls of radii `Rⱼ`, the terms built on the spheres of
radii `rⱼ` and `r'ⱼ` agree. -/
theorem sepTaylorTerm_radius_eq (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ r₁ r₂ r₁' r₂' : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h₁ : r₁ ≤ r₁') (h₂ : r₂ ≤ r₂') (h₁' : r₁' < R₁) (h₂' : r₂' < R₂)
    {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    (hc : ContinuousOn f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂)) (k l : ℕ) :
    sepTaylorTerm ρ₁ ρ₂ r₁ r₂ f k l = sepTaylorTerm ρ₁ ρ₂ r₁' r₂' f k l := by
  have hΩ : IsOpen (euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂) :=
    (isOpen_euclideanBall 0 R₁).prod (isOpen_euclideanBall 0 R₂)
  have hs := euclideanClosedBall_prod_subset (a := a) (b := b) (h₁.trans_lt h₁') (h₂.trans_lt h₂')
  have hs' := euclideanClosedBall_prod_subset (a := a) (b := b) h₁' h₂'
  refine eq_of_hasSum_bihomogeneous_euclideanBall hr₁ hr₂ (sepTaylorTerm_smul ρ₁ ρ₂ r₁ r₂ f)
    (sepTaylorTerm_smul ρ₁ ρ₂ r₁' r₂' f) (f := f) (fun x hx => ?_) (fun x hx => ?_) k l
  · exact hasSum_sepTaylorTerm ha hb ρ₁ ρ₂ hx.1 hx.2 hΩ hs hf (hc.mono hs)
  · exact hasSum_sepTaylorTerm ha hb ρ₁ ρ₂
      (show euclideanNorm _ < r₁' from lt_of_lt_of_le hx.1 h₁)
      (show euclideanNorm _ < r₂' from lt_of_lt_of_le hx.2 h₂) hΩ hs' hf (hc.mono hs')

/-- **The Taylor series of a separately monogenic function** [DSS92, II.3.3, Theorem 3.3.2,
p. 246], for `ℝ^{a+1} × ℝ^{b+1}`, `a + 1, b + 1 ≥ 2`, and `f` separately monogenic and continuous on
`B(0, R₁) × B(0, R₂)`: there are `P_{(k,l)} f`, separately monogenic and homogeneous of degree
`(k, l)`, with `f = ∑_{(k,l)} P_{(k,l)} f` on the product, uniformly on every
`B̄(0, s₁) × B̄(0, s₂)`, `sⱼ < Rⱼ`; they are unique (`eq_of_hasSum_bihomogeneous_euclideanBall`). Here
`P_{(k,l)} f = sepTaylorTerm ρ₁ ρ₂ (R₁/2) (R₂/2) f k l`, and any radii `rⱼ ∈ (0, Rⱼ)` give the same
terms (`sepTaylorTerm_radius_eq`). -/
theorem hasSum_sepTaylorTerm_euclideanBall (ha : 2 ≤ a + 1) (hb : 2 ≤ b + 1)
    (ρ₁ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W)
    (ρ₂ : EuclideanCliffordAlgebra (b + 1) →ₐ[ℝ] Module.End ℝ W) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₂ : 0 < R₂) {f : EuclideanPoint (a + 1) × EuclideanPoint (b + 1) → W}
    (hf : IsSeparatelyMonogenicPairOn ρ₁ ρ₂ f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂))
    (hc : ContinuousOn f (euclideanBall 0 R₁ ×ˢ euclideanBall 0 R₂)) :
    (∀ k l, IsSeparatelyMonogenicPairOn ρ₁ ρ₂ (sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f k l) univ) ∧
    (∀ x ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ euclideanBall (0 : EuclideanPoint (b + 1)) R₂,
      HasSum (fun p : ℕ × ℕ => sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f p.1 p.2 x) (f x)) ∧
    ∀ s₁ s₂, 0 ≤ s₁ → s₁ < R₁ → 0 ≤ s₂ → s₂ < R₂ →
      TendstoUniformlyOn (fun t : Finset (ℕ × ℕ) => fun x =>
        ∑ p ∈ t, sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f p.1 p.2 x) f atTop
        (euclideanClosedBall (0 : EuclideanPoint (a + 1)) s₁ ×ˢ
          euclideanClosedBall (0 : EuclideanPoint (b + 1)) s₂) := by
  have hΩ : IsOpen (euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂) :=
    (isOpen_euclideanBall 0 R₁).prod (isOpen_euclideanBall 0 R₂)
  -- radii `r ∈ [R/2, R)` above a given `s < R`
  have hrad : ∀ {s R : ℝ}, 0 ≤ s → s < R → 0 < R / 2 ∧ R / 2 ≤ max (R / 2) ((s + R) / 2) ∧
      s < max (R / 2) ((s + R) / 2) ∧ max (R / 2) ((s + R) / 2) < R := fun hs hsR =>
    ⟨by linarith, le_max_left _ _, lt_max_of_lt_right (by linarith), max_lt (by linarith) (by linarith)⟩
  have hsum : ∀ x ∈ euclideanBall (0 : EuclideanPoint (a + 1)) R₁ ×ˢ
      euclideanBall (0 : EuclideanPoint (b + 1)) R₂, HasSum (fun p : ℕ × ℕ => sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f p.1 p.2 x) (f x) := by
    intro x hx
    have hx₁ : euclideanNorm x.1 < R₁ := by simpa [euclideanBall] using hx.1
    have hx₂ : euclideanNorm x.2 < R₂ := by simpa [euclideanBall] using hx.2
    obtain ⟨h1, h2, h3, h4⟩ := hrad (euclideanNorm_nonneg x.1) hx₁
    obtain ⟨h1', h2', h3', h4'⟩ := hrad (euclideanNorm_nonneg x.2) hx₂
    have hs := euclideanClosedBall_prod_subset (a := a) (b := b) h4 h4'
    have h := hasSum_sepTaylorTerm ha hb ρ₁ ρ₂ (x₁ := x.1) (x₂ := x.2)
      (show euclideanNorm _ < _ by rw [sub_zero]; exact h3)
      (show euclideanNorm _ < _ by rw [sub_zero]; exact h3') hΩ hs hf (hc.mono hs)
    simp only [Prod.mk.eta] at h
    simpa only [sepTaylorTerm_radius_eq ha hb ρ₁ ρ₂ h1 h1' h2 h2' h4 h4' hf hc] using h
  refine ⟨fun k l => isSeparatelyMonogenicPairOn_sepTaylorTerm ha hb ρ₁ ρ₂ (by linarith)
      (by linarith) hΩ (euclideanClosedBall_prod_subset (by linarith) (by linarith)) hf
      (hc.mono (euclideanClosedBall_prod_subset (by linarith) (by linarith))) k l, hsum,
    fun s₁ s₂ hs₁ hs₁R hs₂ hs₂R => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hrad hs₁ hs₁R
  obtain ⟨h1', h2', h3', h4'⟩ := hrad hs₂ hs₂R
  have hs := euclideanClosedBall_prod_subset (a := a) (b := b) h4 h4'
  obtain ⟨C, r₁, r₂, hC, hr₁0, hr₁1, hr₂0, hr₂1, hT⟩ :=
    exists_norm_sepTaylorTerm_le ha hb ρ₁ ρ₂ (hc.mono hs) hs₁ h3 hs₂ h3'
  have hu : Summable fun p : ℕ × ℕ => C * r₁ ^ p.1 * r₂ ^ p.2 :=
    ((summable_geometric_of_lt_one hr₁0 hr₁1).mul_left C).mul_of_nonneg
      (summable_geometric_of_lt_one hr₂0 hr₂1) (fun k => by positivity) (fun l => by positivity)
  have hU := tendstoUniformlyOn_tsum hu (s := euclideanClosedBall 0 s₁ ×ˢ euclideanClosedBall 0 s₂)
    (f := fun p x => sepTaylorTerm ρ₁ ρ₂ (R₁ / 2) (R₂ / 2) f p.1 p.2 x) fun p x hx => by
      rw [sepTaylorTerm_radius_eq ha hb ρ₁ ρ₂ h1 h1' h2 h2' h4 h4' hf hc]
      exact hT p.1 p.2 x (by simpa [euclideanClosedBall] using hx.1)
        (by simpa [euclideanClosedBall] using hx.2)
  refine hU.congr_right fun x hx => ?_
  exact (hsum x (euclideanClosedBall_prod_subset (by linarith) (by linarith) hx)).tsum_eq

end TwoBlocks

end CliffordAnalysis
