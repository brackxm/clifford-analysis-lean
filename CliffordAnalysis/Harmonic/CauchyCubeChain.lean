/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.CauchyBox
public import ClassicalAnalysis.Forms.CubeUnion

/-!
# The Cauchy formulas on piecewise-smooth domains

Plan item 7, stage 1: on a piecewise-smooth domain of
`ℝ^{n+1}`, the union `K = ⋃ₖ φₖ(I^{n+1})` of finitely many images of the unit cube under `C²` maps
`φₖ`, each injective on the cube with `det Dφₖ > 0` there, meeting in null sets
(`ClassicalAnalysis/Forms/CubeDivergence.lean`, `CubeUnion.lean`), the boundary being the cubical
chain `∂c`, `c = ∑ₖ φₖ`:

* `cubeChainFluxMul b g f = ∫_b g dσ f`, **the flux of the pair `g`, `f` through a cubical chain**,
  the chain integral of the flux form of the field `(g eⱼ f)ⱼ`, i.e.
  `∑_τ n_τ ∫_{Iⁿ} ∑ⱼ Nⱼ^τ(u) g(τ u) eⱼ f(τ u) du`, `N^τ` the normal of the face `τ`;
* `familyDiv_fluxMulField` — the divergence of `(g eⱼ f)ⱼ` is `(g D) f + g (D f)`;
* `cubeChainFluxMul_eq_integral` — **the Clifford–Stokes theorem**
  `∫_{∂c} g dσ f = ∫_K ((g D) f + g (D f))`, and **Cauchy's theorem**
  (`cubeChainFluxMul_eq_zero`) for `g` right and `f` left monogenic;
* `cubeChainFluxMul_cauchyKernel_sub_eq` — **the Cauchy–Pompeiu formula**, unnormalized,
  `∫_{∂c} K(y − x) dσ_y f(y) = −σ(S^n) f(x) + ∫_K K(y − x) D f(y) dy` for `x` interior to `K` and
  off the faces of `∂c`, by `cauchyPompeiu_of_stokes` (`Harmonic/CauchyBox.lean`): the flux along
  the regularized kernels is continuous, each face being a parametric integral over the compact
  `Iⁿ` missing `x`;
* `cliffordCoordinates_eq_cubeChainFluxMul_fundamentalSolution_sub` — Cauchy–Pompeiu
  `f(x) = ∫_{∂c} E(y − x) dσ_y f(y) − ∫_K E(y − x) D f(y) dy` with the fundamental solution `E`, and
  `cubeChainFluxMul_fundamentalSolution_sub` — **the Cauchy integral formula**
  `f(x) = ∫_{∂c} E(y − x) dσ_y f(y)` for `f` monogenic [BDS82, 9.6, p. 54], and at every point `φ(u)`,
  `u ∈ (0, 1)^{n+1}`, of a single cube image (`cubeChainFluxMul_fundamentalSolution_sub_image`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "ιv" i => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)

/-! ## The flux of a pair through a cubical chain -/

/-- The field `(g eⱼ f)ⱼ`, in Clifford coordinates. -/
def fluxMulField (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    Fin (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) :=
  fun j => cliffordCoordinates (fun y => g y * (ιv j) * f y)

/-- **The flux `∫_b g dσ f` of the pair `g`, `f` through a cubical `n`-chain `b`** of `ℝ^{n+1}`:
the chain integral of the flux form of `(g eⱼ f)ⱼ`, in coordinates. -/
def cubeChainFluxMul (b : CubeChain (EuclideanPoint (n + 1)) n)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) :=
  cubeChainIntegral b (fluxForm (fluxMulField g f))

private theorem fluxMulField_eq (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (j : Fin (n + 1)) :
    fluxMulField g f j = fun y => 𝕄 (𝕄 (cliffordCoordinates g y) (𝔈 (ιv j)))
      (cliffordCoordinates f y) := by
  funext y; simp only [fluxMulField, cliffordCoordinates_apply, cliffordMulCoord_apply]

theorem contDiffOn_fluxMulField {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) (j : Fin (n + 1)) :
    ContDiffOn ℝ 1 (fluxMulField g f j) U := by
  have hG : ContDiffOn ℝ 1 (cliffordCoordinates g) U := hg
  have hF : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  rw [fluxMulField_eq]
  exact ((𝕄).contDiff.comp_contDiffOn (((𝕄).contDiff.comp_contDiffOn hG).clm_apply
    contDiffOn_const)).clm_apply hF

/-- **The divergence of `(g eⱼ f)ⱼ` is `(g D) f + g (D f)`**, at a point where `g`, `f` are
differentiable. -/
theorem familyDiv_fluxMulField {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {x : EuclideanPoint (n + 1)} (hg : DifferentiableAt ℝ (cliffordCoordinates g) x)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    familyDiv (fluxMulField g f) x =
      cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  have hfield := fun i => fluxMulField_eq g f i
  set G := cliffordCoordinates g
  set F := cliffordCoordinates f
  set Φ' : Fin (n + 1) → EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
    fun i => (𝕄 (𝕄 (G x) (𝔈 (ιv i)))).comp (fderiv ℝ F x) +
      ((𝕄).flip (F x)).comp (((𝕄).flip (𝔈 (ιv i))).comp (fderiv ℝ G x))
  have hΦ : ∀ i, HasFDerivAt (fun y => 𝕄 (𝕄 (G y) (𝔈 (ιv i))) (F y)) (Φ' i) x :=
    fun i => ((𝕄).hasFDerivAt_of_bilinear
      (((𝕄).flip (𝔈 (ιv i))).hasFDerivAt.comp x hg.hasFDerivAt) hf.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun _ => by
        simp only [add_apply, ContinuousLinearMap.precompR_apply,
          ContinuousLinearMap.precompL_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, Φ', Function.comp_apply])
  have h1 : ∀ i, fderiv ℝ F x (Pi.single i 1) = 𝔈 (smoothPartial i f x) := fun i => by
    rw [← standardBasisVector, ← cliffordCoordinates_smoothPartial_apply i f x hf,
      cliffordCoordinates_apply]
  have h2 : ∀ i, fderiv ℝ G x (Pi.single i 1) = 𝔈 (smoothPartial i g x) := fun i => by
    rw [← standardBasisVector, ← cliffordCoordinates_smoothPartial_apply i g x hg,
      cliffordCoordinates_apply]
  have hsum : familyDiv (fluxMulField g f) x = ∑ i, Φ' i (Pi.single i 1) := by
    simp only [familyDiv, hfield, fun i => (hΦ i).fderiv]
  rw [hsum]
  simp only [Φ', add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, h1, h2]
  simp only [G, F, cliffordCoordinates_apply, cliffordMulCoord_apply, ← map_add, ← map_sum]
  congr 1
  simp only [smoothRightDirac, smoothDirac, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib, mul_assoc]
  exact add_comm _ _

/-- The flux is real-linear in `g`. -/
theorem cubeChainFluxMul_smul_left (b : CubeChain (EuclideanPoint (n + 1)) n) (r : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    cubeChainFluxMul b (fun y => r • g y) f = r • cubeChainFluxMul b g f := by
  simp only [cubeChainFluxMul, cubeChainIntegral, Finsupp.smul_sum]
  refine Finsupp.sum_congr fun τ _ => ?_
  rw [singularCubeIntegral_fluxForm, singularCubeIntegral_fluxForm, ← integral_smul,
    ← integral_smul, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Finset.smul_sum, fluxMulField, cliffordCoordinates_apply, smul_mul_assoc, map_smul]
  exact Finset.sum_congr rfl fun j _ => by module

/-! ## The Clifford–Stokes theorem -/

/-- **The Clifford–Stokes theorem on a piecewise-smooth domain**: for `φₖ` singular
`(n + 1)`-cubes injective on `I^{n+1}` with `det Dφₖ > 0` there, their images meeting in null sets,
and `g`, `f` of class `C¹` on an open `U` containing every image,
`∫_{∂c} g dσ f = ∫_{⋃ φₖ(I^{n+1})} ((g D) f + g (D f))`, `c = ∑ₖ φₖ`. -/
theorem cubeChainFluxMul_eq_integral {ι : Type*} [Fintype ι]
    (φ : ι → SingularCube (EuclideanPoint (n + 1)) (n + 1))
    (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det)
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1)))
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hφU : ∀ k, MapsTo (φ k).1 (cubeSet (n + 1)) U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) :
    cubeChainFluxMul (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1)) g f =
      ∫ x in ⋃ k, (φ k).1 '' cubeSet (n + 1),
        cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) x := by
  have hG : ContDiffOn ℝ 1 (cliffordCoordinates g) U := hg
  have hF : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  rw [cubeChainFluxMul, ← setIntegral_iUnion_familyDiv φ hinj hdet hdisj hU
    (contDiffOn_fluxMulField hg hf) hφU]
  have hK : MeasurableSet (⋃ k, (φ k).1 '' cubeSet (n + 1)) :=
    (isCompact_cubeUnion φ).isClosed.measurableSet
  refine setIntegral_congr_fun hK fun x hx => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 hx
  obtain ⟨u, hu, rfl⟩ := hk
  have hxU := hφU k hu
  exact familyDiv_fluxMulField ((hG.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)
    ((hF.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero)

/-- **Cauchy's theorem on a piecewise-smooth domain**: `∫_{∂c} g dσ f = 0` for `g` right and `f`
left monogenic of class `C¹` near the domain. -/
theorem cubeChainFluxMul_eq_zero {ι : Type*} [Fintype ι]
    (φ : ι → SingularCube (EuclideanPoint (n + 1)) (n + 1))
    (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det)
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1)))
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hφU : ∀ k, MapsTo (φ k).1 (cubeSet (n + 1)) U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) (hDg : EqOn (smoothRightDirac g) 0 U)
    (hDf : EqOn (smoothDirac f) 0 U) :
    cubeChainFluxMul (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1)) g f = 0 := by
  rw [cubeChainFluxMul_eq_integral φ hinj hdet hdisj hU hφU hg hf]
  have hsub : (⋃ k, (φ k).1 '' cubeSet (n + 1)) ⊆ U := iUnion_subset fun k => (hφU k).image_subset
  have hK : MeasurableSet (⋃ k, (φ k).1 '' cubeSet (n + 1)) :=
    (isCompact_cubeUnion φ).isClosed.measurableSet
  rw [setIntegral_congr_fun hK (g := fun _ => 0) fun y hy => by
    simp [cliffordCoordinates_apply, hDg (hsub hy), hDf (hsub hy)]]
  simp

/-! ## Continuity of the flux along the regularized kernels -/

/-- The clamp of `ℝᵖ` onto `Iᵖ`. -/
private def cubeClamp (p : ℕ) (u : Fin p → ℝ) : Fin p → ℝ := fun k => max 0 (min 1 (u k))

private theorem continuous_cubeClamp (p : ℕ) : Continuous (cubeClamp p) :=
  continuous_pi fun k => continuous_const.max (continuous_const.min (continuous_apply k))

private theorem cubeClamp_mem (p : ℕ) (u : Fin p → ℝ) : cubeClamp p u ∈ cubeSet p :=
  ⟨fun _ => le_max_left _ _, fun _ => max_le zero_le_one (min_le_left _ _)⟩

private theorem cubeClamp_of_mem {p : ℕ} {u : Fin p → ℝ} (hu : u ∈ cubeSet p) :
    cubeClamp p u = u := by
  funext k
  have h1 : u k ≤ 1 := hu.2 k
  have h0 : 0 ≤ u k := hu.1 k
  rw [cubeClamp, min_eq_right h1, max_eq_right h0]

/-- The regularized kernel `E_ε(z)` is jointly continuous in `(ε, z)` away from `z = 0`. -/
theorem continuous_regularizedCauchyKernel_comp {X : Type*} [TopologicalSpace X]
    {h : X → EuclideanPoint (n + 1)} (hh : Continuous h) (h0 : ∀ q, h q ≠ 0) {e : X → ℝ}
    (he : Continuous e) :
    Continuous fun q => 𝔈 (regularizedCauchyKernel (n + 1) (e q) (h q)) := by
  have hN : Continuous fun z : EuclideanPoint (n + 1) => euclideanNormSq z := by
    simp only [euclideanNormSq]; fun_prop
  have hpos : ∀ q, euclideanNormSq (h q) + e q ^ 2 ≠ 0 := fun q => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h0 q)
    have h1 := sq_le_euclideanNormSq (h q) i
    have h2 : 0 < h q i ^ 2 := pow_pos (abs_pos.2 hi) 2 |>.trans_eq (sq_abs _)
    have := sq_nonneg (e q)
    linarith
  have heq : (fun q => 𝔈 (regularizedCauchyKernel (n + 1) (e q) (h q))) =
      fun q => ∑ j, regularizedCauchyKernelCoeff (n + 1) (e q) j (h q) • 𝔈 (ιv j) := by
    funext q; simp [regularizedCauchyKernel, map_sum, map_smul]
  rw [heq]
  refine continuous_finsetSum _ fun j _ => ?_
  exact (((continuous_apply j).comp hh).mul
    (((hN.comp hh).add (he.pow 2)).rpow_const fun q => Or.inl (hpos q))).smul continuous_const

/-- The flux of `E_ε(· − x) dσ f` through a singular cube missing `x`, on which `f` is continuous,
is continuous in `ε`, `ε = 0` included. -/
theorem continuous_singularCubeIntegral_regularizedCauchyKernel
    {τ : SingularCube (EuclideanPoint (n + 1)) n} {x : EuclideanPoint (n + 1)}
    (hx : x ∉ τ.1 '' cubeSet n) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) (τ.1 '' cubeSet n)) :
    Continuous fun ε : ℝ => singularCubeIntegral τ
      (fluxForm (fluxMulField (fun y => regularizedCauchyKernel (n + 1) ε (y - x)) f)) := by
  simp only [singularCubeIntegral_fluxForm]
  set ψ : (Fin n → ℝ) → EuclideanPoint (n + 1) := fun u => τ.1 (cubeClamp n u)
  have hψ : Continuous ψ := τ.2.continuous.comp (continuous_cubeClamp n)
  have hψI : ∀ u, ψ u ∈ τ.1 '' cubeSet n := fun u => ⟨_, cubeClamp_mem n u, rfl⟩
  have hD : Continuous (fderiv ℝ τ.1) := τ.2.continuous_fderiv (by norm_num)
  have hN : ∀ j, Continuous fun u => faceNormal τ.1 (cubeClamp n u) j := fun j => by
    unfold faceNormal
    have hDc : Continuous fun u => fderiv ℝ τ.1 (cubeClamp n u) := hD.comp (continuous_cubeClamp n)
    refine continuous_const.mul (Continuous.matrix_det (continuous_matrix fun k l => ?_))
    simp only [Matrix.of_apply]
    exact (continuous_apply _).comp (hDc.clm_apply continuous_const)
  have hfc : Continuous fun u => cliffordCoordinates f (ψ u) :=
    hf.comp_continuous hψ hψI
  have heq : ∀ ε, (∫ u in cubeSet n, ∑ j, faceNormal τ.1 u j •
      fluxMulField (fun y => regularizedCauchyKernel (n + 1) ε (y - x)) f j (τ.1 u)) =
      ∫ u in cubeSet n, ∑ j, faceNormal τ.1 (cubeClamp n u) j •
        𝕄 (𝕄 (𝔈 (regularizedCauchyKernel (n + 1) ε (ψ u - x))) (𝔈 (ιv j)))
          (cliffordCoordinates f (ψ u)) := fun ε => by
    refine setIntegral_congr_fun (measurableSet_cubeSet n) fun u hu => ?_
    simp only [ψ, cubeClamp_of_mem hu, fluxMulField, cliffordCoordinates_apply,
      cliffordMulCoord_apply]
  simp only [heq]
  refine continuous_parametric_integral_of_continuous ?_ (isCompact_cubeSet n)
  refine continuous_finsetSum _ fun j _ => ((hN j).comp continuous_snd).smul ?_
  have hK := continuous_regularizedCauchyKernel_comp (n := n)
    (h := fun q : ℝ × (Fin n → ℝ) => ψ q.2 - x) (hψ.comp continuous_snd |>.sub continuous_const)
    (fun q h0 => hx (by rw [← sub_eq_zero.1 h0]; exact hψI q.2)) continuous_fst
  have h1 : Continuous fun q : ℝ × (Fin n → ℝ) =>
      𝕄 (𝔈 (regularizedCauchyKernel (n + 1) q.1 (ψ q.2 - x))) := (𝕄).continuous.comp hK
  have h2 : Continuous fun q : ℝ × (Fin n → ℝ) =>
      𝕄 (𝔈 (regularizedCauchyKernel (n + 1) q.1 (ψ q.2 - x))) (𝔈 (ιv j)) :=
    h1.clm_apply continuous_const
  exact ((𝕄).continuous.comp h2).clm_apply (hfc.comp continuous_snd)

/-! ## The Cauchy–Pompeiu and Cauchy formulas -/

/-- **The Cauchy–Pompeiu formula on a piecewise-smooth domain**, unnormalized:
`∫_{∂c} K(y − x) dσ_y f(y) = −σ(S^n) f(x) + ∫_K K(y − x) D f(y) dy`, `K(z) = z/|z|^{n+1}`, for `x`
interior to `K = ⋃ φₖ(I^{n+1})` and off the faces of `∂c`, and `f` of class `C¹` near `K`. -/
theorem cubeChainFluxMul_cauchyKernel_sub_eq {ι : Type*} [Fintype ι]
    (φ : ι → SingularCube (EuclideanPoint (n + 1)) (n + 1))
    (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det)
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1)))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hφU : ∀ k, MapsTo (φ k).1 (cubeSet (n + 1)) U) (hf : CliffordContDiffOn 1 f U)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ interior (⋃ k, (φ k).1 '' cubeSet (n + 1)))
    (hxb : ∀ τ ∈ (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1)).support,
      x ∉ τ.1 '' cubeSet n) :
    cubeChainFluxMul (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1))
        (fun y => cauchyKernel (n + 1) (y - x)) f =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) +
        ∫ y in ⋃ k, (φ k).1 '' cubeSet (n + 1),
          cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  set K := ⋃ k, (φ k).1 '' cubeSet (n + 1)
  set b := cubeChainBoundary (∑ k, Finsupp.single (φ k) 1)
  have hKc : IsCompact K := isCompact_cubeUnion φ
  have hKU : K ⊆ U := iUnion_subset fun k => (hφU k).image_subset
  have hae := interior_ae_eq_cubeUnion φ hdet
  rw [← setIntegral_congr_set hae]
  refine cauchyPompeiu_of_stokes isOpen_interior hKc interior_subset hU hKU hx hf
    (fun g => cubeChainFluxMul b g f) (fun g hg => ?_) ?_
  · rw [setIntegral_congr_set hae]
    exact cubeChainFluxMul_eq_integral φ hinj hdet hdisj hU hφU hg hf
  · have hτK : ∀ τ ∈ b.support, τ.1 '' cubeSet n ⊆ K := fun τ hτ =>
      image_subset_cubeUnion_of_mem_support φ hτ
    have hfc : ContinuousOn (cliffordCoordinates f) U :=
      (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
    simp only [cubeChainFluxMul, cubeChainIntegral]
    exact continuous_finsetSum _ fun τ hτ => (continuous_const_smul ((b τ : ℤ) : ℝ)).comp
      (continuous_singularCubeIntegral_regularizedCauchyKernel (hxb τ hτ)
        (hfc.mono ((hτK τ hτ).trans hKU)))

/-- **The Cauchy–Pompeiu formula on a piecewise-smooth domain** [BDS82, 9.5, p. 53]:
`f(x) = ∫_{∂c} E(y − x) dσ_y f(y) − ∫_K E(y − x) D f(y) dy`, `E` the fundamental solution, for `x`
interior to `K = ⋃ φₖ(I^{n+1})` and off the faces of `∂c`. -/
theorem cliffordCoordinates_eq_cubeChainFluxMul_fundamentalSolution_sub {ι : Type*} [Fintype ι]
    (φ : ι → SingularCube (EuclideanPoint (n + 1)) (n + 1))
    (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det)
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1)))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hφU : ∀ k, MapsTo (φ k).1 (cubeSet (n + 1)) U) (hf : CliffordContDiffOn 1 f U)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ interior (⋃ k, (φ k).1 '' cubeSet (n + 1)))
    (hxb : ∀ τ ∈ (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1)).support,
      x ∉ τ.1 '' cubeSet n) :
    cliffordCoordinates f x =
      cubeChainFluxMul (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1))
        (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in ⋃ k, (φ k).1 '' cubeSet (n + 1),
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y := by
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  rw [integral_fundamentalSolution_sub_mul]
  unfold fundamentalSolution
  rw [cubeChainFluxMul_smul_left, cubeChainFluxMul_cauchyKernel_sub_eq φ hinj hdet hdisj hU hφU hf
    hx hxb, smul_add, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul,
    add_sub_cancel_right]

/-- **The Cauchy integral formula on a piecewise-smooth domain** [BDS82, 9.6, p. 54]:
`f(x) = ∫_{∂c} E(y − x) dσ_y f(y)` for `f` monogenic of class `C¹` near `K = ⋃ φₖ(I^{n+1})` and `x`
interior to `K`, off the faces of `∂c`. -/
theorem cubeChainFluxMul_fundamentalSolution_sub {ι : Type*} [Fintype ι]
    (φ : ι → SingularCube (EuclideanPoint (n + 1)) (n + 1))
    (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det)
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1)))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hφU : ∀ k, MapsTo (φ k).1 (cubeSet (n + 1)) U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ interior (⋃ k, (φ k).1 '' cubeSet (n + 1)))
    (hxb : ∀ τ ∈ (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1)).support,
      x ∉ τ.1 '' cubeSet n) :
    cubeChainFluxMul (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1))
      (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x := by
  have hsub : (⋃ k, (φ k).1 '' cubeSet (n + 1)) ⊆ U := iUnion_subset fun k => (hφU k).image_subset
  have hK : MeasurableSet (⋃ k, (φ k).1 '' cubeSet (n + 1)) :=
    (isCompact_cubeUnion φ).isClosed.measurableSet
  rw [cliffordCoordinates_eq_cubeChainFluxMul_fundamentalSolution_sub φ hinj hdet hdisj hU hφU hf
    hx hxb, setIntegral_congr_fun hK (g := fun _ => 0) fun y hy => by
      simp [cliffordCoordinates_apply, hD (hsub hy)]]
  simp

/-- **The Cauchy integral formula on the image of a cube** [BDS82, 9.6, p. 54]: for `φ` a singular
`(n + 1)`-cube injective on `I^{n+1}` with `det Dφ > 0` there, `f` monogenic of class `C¹` near
`φ(I^{n+1})` and `u` in the open cube, `f(φ u) = ∫_{∂φ} E(y − φ u) dσ_y f(y)`. -/
theorem cubeChainFluxMul_fundamentalSolution_sub_image
    (φ : SingularCube (EuclideanPoint (n + 1)) (n + 1)) (hinj : InjOn φ.1 (cubeSet (n + 1)))
    (hdet : ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ φ.1 u).det)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hφU : MapsTo φ.1 (cubeSet (n + 1)) U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U)
    {u : EuclideanPoint (n + 1)} (hu : u ∈ cubeInterior (n + 1)) :
    cubeChainFluxMul (cubeChainBoundary (Finsupp.single φ 1))
      (fun y => fundamentalSolution (n + 1) (y - φ.1 u)) f = cliffordCoordinates f (φ.1 u) := by
  have h := cubeChainFluxMul_fundamentalSolution_sub (fun _ : Unit => φ) (fun _ => hinj)
    (fun _ => hdet) (fun k l hkl => absurd (Subsingleton.elim k l) hkl) hU (fun _ => hφU) hf hD
    (x := φ.1 u) (interior_maximal (subset_iUnion_of_subset () (image_mono
      (cubeInterior_subset _))) (isOpen_image_cubeInterior φ hdet) ⟨u, hu, rfl⟩)
    (fun τ hτ => notMem_image_of_mem_support_cubeChainBoundary_single hinj hu
      (by rwa [Fintype.sum_unique] at hτ))
  rwa [Fintype.sum_unique] at h

end CliffordAnalysis
