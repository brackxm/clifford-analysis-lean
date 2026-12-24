/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.CubeStokes
public import ClassicalAnalysis.Forms.ContractiblePoincare

/-!
# The divergence theorem on piecewise-smooth domains

Plan item 7, stage 1: the divergence theorem on the image of
the unit cube under a `C²` embedding, and on finite unions of such images glued along faces, the
boundary being the cubical boundary chain (`ClassicalAnalysis/Forms/CubeStokes.lean`). For a family
`V = (V₀, …, V_n)` of functions `ℝ^{n+1} → F`, `F` a finite-dimensional real normed space:

* `familyDiv V = ∑ⱼ ∂ⱼVⱼ`, the divergence;
* `fluxForm V = ∑ⱼ (−1)ʲ Vⱼ dx^{0…ĵ…n}`, **the flux form** `ι_V dx` (`fluxForm_apply`), and
  `extDeriv_fluxForm_apply` — `d(ι_V dx) = (div V) dx`;
* `faceNormal τ`, the normal `Nⱼ = (−1)ʲ det (Dτ without row j)` of a singular `n`-cube `τ`, the
  generalized cross product of the columns of `Dτ`, and `singularCubeIntegral_fluxForm` — the flux
  through a face is `∫_{Iⁿ} ∑ⱼ Nⱼ(u) Vⱼ(τ u) du`, i.e. `∫ ⟨V, ν⟩ dσ`, `ν = N/|N|` the normal of the
  parametrization (outward after the sign of the face in `∂σ`), `dσ = |N| du`;
* `alternatingMap_eq_det_smulRight`, `alternatingMap_apply_comp` — a top-degree alternating map is
  `det` times its value on a basis, so `ω(Ae₀, …, Aeₙ) = det A · ω(e₀, …, eₙ)`;
* `setIntegral_image_familyDiv` — **the divergence theorem on a cube image**: for `φ` a singular
  `(n + 1)`-cube injective on `I^{n+1}` with `det Dφ > 0` there, and `V` of class `C¹` near
  `φ(I^{n+1})`, `∫_{φ(I^{n+1})} div V = ∫_{∂φ} ι_V dx`; by change of variables,
  `φ*((div V) dx) = d(φ*(ι_V dx))` and Stokes on the cube;
* `setIntegral_iUnion_familyDiv` — **the divergence theorem on a glued union**: for finitely many
  such cubes `φₖ` whose images meet in null sets, `∫_{⋃ φₖ(I^{n+1})} div V = ∫_{∂c} ι_V dx`,
  `c = ∑ φₖ`; the faces shared by two cubes with opposite orientations cancel in `∂c`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset Module

namespace ClassicalAnalysis

/-! ## Top-degree alternating maps -/

/-- **A top-degree alternating map is the determinant times its value on a basis**:
`f = det_e · f(e)`, for any target module. -/
theorem alternatingMap_eq_det_smulRight {ι M N : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] (e : Basis ι ℝ M)
    (f : M [⋀^ι]→ₗ[ℝ] N) : f = e.det.smulRight (f e) := by
  refine Basis.ext_alternating e fun i h => ?_
  let σ : Equiv.Perm ι := Equiv.ofBijective i (Finite.injective_iff_bijective.1 h)
  change f (e ∘ σ) = (e.det.smulRight (f e)) (e ∘ σ)
  simp [AlternatingMap.map_perm, Basis.det_self, Units.smul_def]

/-- `ω(Ae₀, …, Aeₙ) = det A · ω(e₀, …, eₙ)` for a top-degree alternating map `ω`. -/
theorem alternatingMap_apply_comp {ι M N : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N] (e : Basis ι ℝ M)
    (f : M [⋀^ι]→ₗ[ℝ] N) (A : M →ₗ[ℝ] M) :
    f (fun i => A (e i)) = LinearMap.det A • f e := by
  conv_lhs => rw [alternatingMap_eq_det_smulRight e f]
  rw [AlternatingMap.smulRight_apply]
  congr 1
  rw [show (fun i => A (e i)) = A ∘ e from rfl, Basis.det_comp, Basis.det_self, mul_one]

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The divergence and the flux form -/

/-- **The divergence** `div V = ∑ⱼ ∂ⱼVⱼ` of a family `V = (V₀, …, V_{n−1})` of functions
`ℝⁿ → F`. -/
def familyDiv (V : Fin n → (Fin n → ℝ) → F) (x : Fin n → ℝ) : F :=
  ∑ j, fderiv ℝ (V j) x (Pi.single j 1)

/-- `z ↦ f.smulRight z`, as a continuous linear map. -/
private def formSmulRightCLM [FiniteDimensional ℝ F] {k : ℕ} (f : (Fin n → ℝ) [⋀^Fin k]→L[ℝ] ℝ) :
    F →L[ℝ] ((Fin n → ℝ) [⋀^Fin k]→L[ℝ] F) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => f.smulRight z
      map_add' := fun z w => by ext v; simp
      map_smul' := fun c z => by ext v; simp [smul_smul, mul_comm] }

/-- **The flux form** `ι_V dx = ∑ⱼ (−1)ʲ Vⱼ dx^{0…ĵ…n}` of a family `V = (V₀, …, V_n)`. -/
def fluxForm (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) (x : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) [⋀^Fin n]→L[ℝ] F :=
  ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) • (dxAlt (n := n + 1) j.succAbove).smulRight (V j x)

theorem fluxForm_apply (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) (x : Fin (n + 1) → ℝ)
    (v : Fin n → Fin (n + 1) → ℝ) :
    fluxForm V x v = ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun k l => v k (j.succAbove l))) • V j x := by
  simp [fluxForm, ContinuousAlternatingMap.sum_apply, dxAlt_apply, mul_smul]

private theorem contDiffOn_fluxForm [FiniteDimensional ℝ F] {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    {r : WithTop ℕ∞} {U : Set (Fin (n + 1) → ℝ)} (hV : ∀ j, ContDiffOn ℝ r (V j) U) :
    ContDiffOn ℝ r (fluxForm V) U := by
  have h : fluxForm V = fun x => ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) •
      formSmulRightCLM (dxAlt (n := n + 1) j.succAbove) (V j x) := rfl
  rw [h]
  exact ContDiffOn.sum fun j _ =>
    ((formSmulRightCLM _).contDiff.comp_contDiffOn (hV j)).const_smul _

/-- The minors of the face frame: `dx^{0…ĵ…n}(e₀, …, êᵢ, …, eₙ) = δᵢⱼ`. -/
private theorem dxAlt_succAbove_removeNth (i j : Fin (n + 1)) :
    dxAlt (n := n + 1) j.succAbove
      (i.removeNth fun k => (Pi.single k 1 : Fin (n + 1) → ℝ)) = if i = j then 1 else 0 := by
  rw [dxAlt_apply]
  split_ifs with h
  · subst h
    rw [show (Matrix.of fun k l => (i.removeNth fun k => (Pi.single k 1 : Fin (n + 1) → ℝ)) k
        (i.succAbove l)) = 1 by
      ext k l
      simp [Fin.removeNth, Pi.single_apply, Matrix.one_apply, eq_comm]]
    exact Matrix.det_one
  · obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq h
    refine Matrix.det_eq_zero_of_column_eq_zero l fun k => ?_
    simp [Fin.removeNth, Pi.single_apply, hl, (Fin.succAbove_ne i k).symm]

/-- The flux form on the face frame: `ι_V dx(e₀, …, êᵢ, …, eₙ) = (−1)ⁱ Vᵢ`. -/
private theorem fluxForm_removeNth (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) (x : Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) :
    fluxForm V x (i.removeNth fun k => (Pi.single k 1 : Fin (n + 1) → ℝ)) =
      ((-1 : ℝ) ^ (i : ℕ)) • V i x := by
  simp [fluxForm, ContinuousAlternatingMap.sum_apply, dxAlt_succAbove_removeNth]

/-- **`d(ι_V dx) = (div V) dx`**, at a point where every `Vⱼ` is differentiable. -/
theorem extDeriv_fluxForm_apply [FiniteDimensional ℝ F]
    {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F} {x : Fin (n + 1) → ℝ}
    (hV : ∀ j, DifferentiableAt ℝ (V j) x) :
    extDeriv (fluxForm V) x (fun i => Pi.single i 1) = familyDiv V x := by
  have hd : DifferentiableAt ℝ (fluxForm V) x := by
    have h : fluxForm V = fun x => ∑ j : Fin (n + 1), ((-1 : ℝ) ^ (j : ℕ)) •
        formSmulRightCLM (dxAlt (n := n + 1) j.succAbove) (V j x) := rfl
    rw [h]
    exact DifferentiableAt.fun_sum fun j _ =>
      ((formSmulRightCLM _).differentiableAt.comp x (hV j)).fun_const_smul _
  rw [extDeriv_apply hd, familyDiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun y => fluxForm V y (i.removeNth fun k => (Pi.single k 1 : Fin (n + 1) → ℝ))) =
      fun y => ((-1 : ℝ) ^ (i : ℕ)) • V i y := funext fun y => fluxForm_removeNth V y i
  rw [h, fderiv_fun_const_smul (hV i), ← Int.cast_smul_eq_zsmul ℝ]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_smul]
  push_cast
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-! ## The flux through a face -/

/-- **The normal of a singular `n`-cube** `τ` of `ℝ^{n+1}`: `Nⱼ = (−1)ʲ det (Dτ without row j)`,
the generalized cross product of the columns `∂ₖτ` of `Dτ`. -/
def faceNormal (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ) (u : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (-1) ^ (j : ℕ) * Matrix.det (Matrix.of fun k l => fderiv ℝ τ u (Pi.single k 1) (j.succAbove l))

/-- The pulled-back flux form is `∑ⱼ Nⱼ Vⱼ ∘ τ`. -/
private theorem formPullback_fluxForm (τ : (Fin n → ℝ) → Fin (n + 1) → ℝ)
    (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) (u : Fin n → ℝ) :
    formPullback τ (fluxForm V) u (fun k => Pi.single k 1) =
      ∑ j, faceNormal τ u j • V j (τ u) := by
  rw [formPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply, fluxForm_apply]
  rfl

/-- **The flux through a face**: `∫_τ ι_V dx = ∫_{Iⁿ} ∑ⱼ Nⱼ(u) Vⱼ(τ u) du`, the integral of
`⟨V, ν⟩` against the surface measure of the face, `N du = ν dσ`, `ν = N/|N|` set by `τ`. -/
theorem singularCubeIntegral_fluxForm (τ : SingularCube (Fin (n + 1) → ℝ) n)
    (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) :
    singularCubeIntegral τ (fluxForm V) =
      ∫ u in cubeSet n, ∑ j, faceNormal τ.1 u j • V j (τ.1 u) := by
  simp only [singularCubeIntegral, cubeIntegral, formPullback_fluxForm]

/-! ## The divergence theorem -/

variable [FiniteDimensional ℝ F]

/-- **The divergence theorem on the image of a cube**: for a singular `(n + 1)`-cube `φ`, injective
on `I^{n+1}` with `det Dφ > 0` there, and `V` of class `C¹` on an open `U ⊇ φ(I^{n+1})`,
`∫_{φ(I^{n+1})} div V = ∫_{∂φ} ι_V dx`. -/
theorem setIntegral_image_familyDiv (φ : SingularCube (Fin (n + 1) → ℝ) (n + 1))
    (hinj : InjOn φ.1 (cubeSet (n + 1)))
    (hdet : ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ φ.1 u).det)
    {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F} {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U)
    (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) (hφU : MapsTo φ.1 (cubeSet (n + 1)) U) :
    ∫ x in φ.1 '' cubeSet (n + 1), familyDiv V x =
      cubeChainIntegral (cubeChainBoundary (Finsupp.single φ 1)) (fluxForm V) := by
  have hφd : ∀ u, HasFDerivAt φ.1 (fderiv ℝ φ.1 u) u := fun u =>
    (φ.2.differentiable (by norm_num) u).hasFDerivAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_cubeSet _)
    (fun u _ => (hφd u).hasFDerivWithinAt) hinj]
  rw [← cubeChainIntegral_extDeriv hU (contDiffOn_fluxForm hV) _ (fun σ hσ => by
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hσ
    exact hσ ▸ hφU), cubeChainIntegral_single, Int.cast_one, one_smul, singularCubeIntegral,
    cubeIntegral]
  refine setIntegral_congr_fun (measurableSet_cubeSet _) fun u hu => ?_
  have hx := hφU hu
  have hVd : ∀ j, DifferentiableAt ℝ (V j) (φ.1 u) := fun j =>
    ((hV j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  rw [abs_of_pos (hdet u hu), formPullback, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h := alternatingMap_apply_comp (Pi.basisFun ℝ (Fin (n + 1)))
    (extDeriv (fluxForm V) (φ.1 u)).toAlternatingMap (fderiv ℝ φ.1 u : _ →ₗ[ℝ] _)
  simp only [Pi.basisFun_apply, ContinuousAlternatingMap.coe_toAlternatingMap,
    ContinuousLinearMap.coe_coe] at h
  have hb : ⇑(Pi.basisFun ℝ (Fin (n + 1))) = fun i => Pi.single i 1 :=
    funext fun i => Pi.basisFun_apply ℝ (Fin (n + 1)) i
  refine Eq.trans ?_ h.symm
  rw [hb, extDeriv_fluxForm_apply hVd]

/-- **The divergence theorem on a union of cube images glued along faces**: for finitely many
singular `(n + 1)`-cubes `φₖ`, each injective on `I^{n+1}` with `det Dφₖ > 0` there, whose images
meet in null sets, and `V` of class `C¹` on an open `U` containing every image,
`∫_{⋃ φₖ(I^{n+1})} div V = ∫_{∂c} ι_V dx` for the chain `c = ∑ₖ φₖ`. A face shared by two cubes
with opposite orientations, the same map with opposite signs, cancels in `∂c`. -/
theorem setIntegral_iUnion_familyDiv {ι : Type*} [Fintype ι]
    (φ : ι → SingularCube (Fin (n + 1) → ℝ) (n + 1))
    (hinj : ∀ k, InjOn (φ k).1 (cubeSet (n + 1)))
    (hdet : ∀ k, ∀ u ∈ cubeSet (n + 1), 0 < (fderiv ℝ (φ k).1 u).det)
    (hdisj : Pairwise fun k l =>
      AEDisjoint volume ((φ k).1 '' cubeSet (n + 1)) ((φ l).1 '' cubeSet (n + 1)))
    {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F} {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U)
    (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) (hφU : ∀ k, MapsTo (φ k).1 (cubeSet (n + 1)) U) :
    ∫ x in ⋃ k, (φ k).1 '' cubeSet (n + 1), familyDiv V x =
      cubeChainIntegral (cubeChainBoundary (∑ k, Finsupp.single (φ k) 1)) (fluxForm V) := by
  have hK : ∀ k, IsCompact ((φ k).1 '' cubeSet (n + 1)) := fun k =>
    (isCompact_cubeSet _).image (φ k).2.continuous
  have hdivc : ContinuousOn (familyDiv V) U := continuousOn_finsetSum _ fun j _ =>
    ((hV j).continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hsubU : (⋃ k, (φ k).1 '' cubeSet (n + 1)) ⊆ U :=
    iUnion_subset fun k => (hφU k).image_subset
  have hint : IntegrableOn (familyDiv V) (⋃ k, (φ k).1 '' cubeSet (n + 1)) :=
    (hdivc.mono hsubU).integrableOn_compact (isCompact_iUnion hK)
  rw [integral_iUnion_ae (fun k => (hK k).isClosed.measurableSet.nullMeasurableSet) hdisj hint,
    tsum_fintype, map_sum, cubeChainIntegral_eq_hom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [setIntegral_image_familyDiv (φ k) (hinj k) (hdet k) hU hV (hφU k), cubeChainIntegral_eq_hom]

end ClassicalAnalysis
