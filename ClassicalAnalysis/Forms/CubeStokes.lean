/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.SingularChain
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Stokes's theorem on the cube and for cubical chains

The cubical counterpart of `ClassicalAnalysis/Forms/SimplexStokes.lean` and `SingularChain.lean`,
the first stage of the divergence theorem on piecewise-smooth domains,
on cubes:

* `cubeSet p = Iᵖ = [0, 1]ᵖ` and `cubeIntegral ω = ∫_{Iᵖ} ω(x)(e₀, …, e_{p−1}) dx`, the integral of
  a top-degree form;
* `cubeFace p i t`, **the face maps** `Fᵢᵗ y = (y₀, …, y_{i−1}, t, yᵢ, …)` of `I^{p+1}`;
* `cubeIntegral_extDeriv` — **Stokes's theorem on the cube**
  `∫_{I^{p+1}} dω = ∑ᵢ (−1)ⁱ (∫_{Iᵖ} (Fᵢ¹)*ω − ∫_{Iᵖ} (Fᵢ⁰)*ω)` for a `p`-form of class `C¹` near
  the cube, from mathlib's divergence theorem on a box
  (`integral_divergence_of_hasFDerivAt_off_countable'`);
* `SingularCube E p`, a `C²` map `ℝᵖ → E` integrated over `Iᵖ`, and `CubeChain E p`, the finitely
  supported `ℤ`-combinations; `cubeChainIntegral c ω = ∑ n_σ ∫_{Iᵖ} σ*ω`;
* `singularCubeBoundary σ = ∑ᵢ (−1)ⁱ (σ ∘ Fᵢ¹ − σ ∘ Fᵢ⁰)`, extended linearly to `cubeChainBoundary`;
* `singularCubeIntegral_extDeriv`, `cubeChainIntegral_extDeriv` — **Stokes's theorem for cubical
  chains** `∫_c dω = ∫_{∂c} ω`, for `ω` of class `C¹` on an open set containing the image of every
  cube of `c`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset

namespace ClassicalAnalysis

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## The cube and its faces -/

/-- **The unit cube** `Iᵖ = [0, 1]ᵖ`. -/
def cubeSet (p : ℕ) : Set (Fin p → ℝ) := Icc 0 1

theorem isCompact_cubeSet (p : ℕ) : IsCompact (cubeSet p) := isCompact_Icc

theorem measurableSet_cubeSet (p : ℕ) : MeasurableSet (cubeSet p) := measurableSet_Icc

/-- **The integral of a `p`-form over `Iᵖ`**, `∫_{Iᵖ} ω(x)(e₀, …, e_{p−1}) dx`. -/
def cubeIntegral {p : ℕ} (ω : (Fin p → ℝ) → (Fin p → ℝ) [⋀^Fin p]→L[ℝ] F) : F :=
  ∫ x in cubeSet p, ω x (fun i => Pi.single i 1)

/-- **The face maps** `Fᵢᵗ y = (y₀, …, y_{i−1}, t, yᵢ, …)` of `I^{p+1}`. -/
def cubeFace (p : ℕ) (i : Fin (p + 1)) (t : ℝ) (y : Fin p → ℝ) : Fin (p + 1) → ℝ :=
  Fin.insertNth (α := fun _ => ℝ) i t y

/-- The linear part `y ↦ (y₀, …, y_{i−1}, 0, yᵢ, …)` of the face maps. -/
def cubeFaceLinear (p : ℕ) (i : Fin (p + 1)) : (Fin p → ℝ) →L[ℝ] (Fin (p + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap (simplexFaceSuccLinear i)

private theorem cubeFace_eq_add (p : ℕ) (i : Fin (p + 1)) (t : ℝ) (y : Fin p → ℝ) :
    cubeFace p i t y = cubeFaceLinear p i y + t • Pi.single i 1 :=
  insertNth_eq_add_smul i t y

private theorem hasFDerivAt_cubeFace (p : ℕ) (i : Fin (p + 1)) (t : ℝ) (y : Fin p → ℝ) :
    HasFDerivAt (cubeFace p i t) (cubeFaceLinear p i) y := by
  have h : cubeFace p i t = fun y => cubeFaceLinear p i y + t • Pi.single i 1 :=
    funext (cubeFace_eq_add p i t)
  rw [h]
  exact (cubeFaceLinear p i).hasFDerivAt.add_const _

theorem contDiff_cubeFace {n : WithTop ℕ∞} (p : ℕ) (i : Fin (p + 1)) (t : ℝ) :
    ContDiff ℝ n (cubeFace p i t) := by
  have h : cubeFace p i t = fun y => cubeFaceLinear p i y + t • Pi.single i 1 :=
    funext (cubeFace_eq_add p i t)
  rw [h]
  exact (cubeFaceLinear p i).contDiff.add contDiff_const

private theorem cubeFaceLinear_single (p : ℕ) (i : Fin (p + 1)) (k : Fin p) :
    cubeFaceLinear p i (Pi.single k 1) = Pi.single (i.succAbove k) 1 :=
  insertNth_zero_single i k

theorem cubeFace_mem_cubeSet {p : ℕ} (i : Fin (p + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {y : Fin p → ℝ} (hy : y ∈ cubeSet p) : cubeFace p i t y ∈ cubeSet (p + 1) := by
  refine ⟨fun k => ?_, fun k => ?_⟩ <;> refine Fin.succAboveCases i ?_ (fun l => ?_) k
  · simpa [cubeFace] using ht.1
  · simpa [cubeFace] using hy.1 l
  · simpa [cubeFace] using ht.2
  · simpa [cubeFace] using hy.2 l

private theorem cubeFace_mapsTo (p : ℕ) (i : Fin (p + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MapsTo (cubeFace p i t) (cubeSet p) (cubeSet (p + 1)) :=
  fun _ hy => cubeFace_mem_cubeSet i ht hy

/-! ## Stokes's theorem on the cube -/

/-- **Stokes's theorem on the unit cube**: for a `p`-form `ω` of class `C¹` on an open set
containing `I^{p+1}`, `∫_{I^{p+1}} dω = ∑ᵢ (−1)ⁱ (∫_{Iᵖ} (Fᵢ¹)*ω − ∫_{Iᵖ} (Fᵢ⁰)*ω)`. -/
theorem cubeIntegral_extDeriv {p : ℕ}
    {ω : (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) [⋀^Fin p]→L[ℝ] F}
    {U : Set (Fin (p + 1) → ℝ)} (hU : IsOpen U) (hI : cubeSet (p + 1) ⊆ U)
    (hω : ContDiffOn ℝ 1 ω U) :
    cubeIntegral (extDeriv ω) = ∑ i : Fin (p + 1), ((-1 : ℝ) ^ (i : ℕ)) •
      (cubeIntegral (fun y => (ω (cubeFace p i 1 y)).compContinuousLinearMap (cubeFaceLinear p i)) -
        cubeIntegral (fun y => (ω (cubeFace p i 0 y)).compContinuousLinearMap
          (cubeFaceLinear p i))) := by
  set E : Fin (p + 1) → (Fin (p + 1) → ℝ) := fun i => Pi.single i 1 with hE
  set g : Fin (p + 1) → (Fin (p + 1) → ℝ) → F := fun j x => ω x (j.removeNth E) with hgdef
  have hg : ∀ j, ContDiffOn ℝ 1 (g j) U := fun j =>
    (ContinuousAlternatingMap.apply ℝ (Fin (p + 1) → ℝ) F (j.removeNth E)).contDiff.comp_contDiffOn
      hω
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ ω x := fun x hx =>
    (hω.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hgd : ∀ j, ∀ x ∈ U, HasFDerivAt (g j) (fderiv ℝ (g j) x) x := fun j x hx =>
    (((hg j).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  set f : Fin (p + 1) → (Fin (p + 1) → ℝ) → F := fun j x => ((-1 : ℝ) ^ (j : ℕ)) • g j x
  set f' : Fin (p + 1) → (Fin (p + 1) → ℝ) → (Fin (p + 1) → ℝ) →L[ℝ] F :=
    fun j x => ((-1 : ℝ) ^ (j : ℕ)) • fderiv ℝ (g j) x
  have hpt : ∀ x ∈ cubeSet (p + 1), extDeriv ω x E = ∑ j, f' j x (E j) := by
    intro x hx
    rw [extDeriv_apply (hdiff x (hI hx))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ]
    push_cast
    rfl
  have hcontf' : ContinuousOn (fun x => ∑ j, f' j x (E j)) (cubeSet (p + 1)) :=
    continuousOn_finsetSum _ fun j _ => ((((hg j).continuousOn_fderiv_of_isOpen hU le_rfl).mono
      hI).clm_apply continuousOn_const).const_smul _
  have hdiv := integral_divergence_of_hasFDerivAt_off_countable' (0 : Fin (p + 1) → ℝ) 1
    zero_le_one f f' ∅ countable_empty
    (fun j => (((hg j).continuousOn).mono hI).const_smul _)
    (fun x hx j => (hgd j x (hI ⟨fun k => (hx.1 k trivial).1.le,
      fun k => (hx.1 k trivial).2.le⟩)).const_smul _)
    (hcontf'.integrableOn_compact (isCompact_cubeSet _))
  have hface : ∀ (j : Fin (p + 1)) (t : ℝ) (y : Fin p → ℝ),
      (ω (cubeFace p j t y)).compContinuousLinearMap (cubeFaceLinear p j)
        (fun i => Pi.single i 1) = g j (Fin.insertNth (α := fun _ => ℝ) j t y) := by
    intro j t y
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simp only [Function.comp_def, cubeFaceLinear_single]
    rfl
  rw [cubeIntegral, setIntegral_congr_fun (measurableSet_cubeSet _) hpt]
  rw [show cubeSet (p + 1) = Icc (0 : Fin (p + 1) → ℝ) 1 from rfl, hdiv]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [cubeIntegral, hface, f]
  rw [integral_smul, integral_smul, smul_sub]
  rfl

/-! ## Singular cubes and cubical chains -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (E) in
/-- **A smooth singular `p`-cube** of `E`: a `C²` map `ℝᵖ → E`, integrated over `Iᵖ`. -/
def SingularCube (p : ℕ) := {σ : (Fin p → ℝ) → E // ContDiff ℝ 2 σ}

variable (E) in
/-- **A cubical `p`-chain**: a finitely supported `ℤ`-combination of singular `p`-cubes. -/
abbrev CubeChain (p : ℕ) := SingularCube E p →₀ ℤ

/-- **The integral of a `p`-form over a singular `p`-cube**, `∫_σ ω = ∫_{Iᵖ} σ*ω`. -/
def singularCubeIntegral {p : ℕ} (σ : SingularCube E p) (ω : E → E [⋀^Fin p]→L[ℝ] F) : F :=
  cubeIntegral (formPullback σ.1 ω)

/-- **The integral of a `p`-form over a cubical `p`-chain**, `∑_σ n_σ ∫_σ ω`. -/
def cubeChainIntegral {p : ℕ} (c : CubeChain E p) (ω : E → E [⋀^Fin p]→L[ℝ] F) : F :=
  c.sum fun σ n => (n : ℝ) • singularCubeIntegral σ ω

/-- The face `σ ∘ Fᵢᵗ` of a singular `(p + 1)`-cube. -/
def SingularCube.face {p : ℕ} (σ : SingularCube E (p + 1)) (i : Fin (p + 1)) (t : ℝ) :
    SingularCube E p :=
  ⟨σ.1 ∘ cubeFace p i t, σ.2.comp (contDiff_cubeFace p i t)⟩

/-- **The boundary of a singular cube**, `∂σ = ∑ᵢ (−1)ⁱ (σ ∘ Fᵢ¹ − σ ∘ Fᵢ⁰)`. -/
def singularCubeBoundary {p : ℕ} (σ : SingularCube E (p + 1)) : CubeChain E p :=
  ∑ i : Fin (p + 1), (Finsupp.single (σ.face i 1) ((-1 : ℤ) ^ (i : ℕ)) -
    Finsupp.single (σ.face i 0) ((-1 : ℤ) ^ (i : ℕ)))

/-- **The boundary of a cubical chain**, the linear extension of `singularCubeBoundary`. -/
def cubeChainBoundary {p : ℕ} : CubeChain E (p + 1) →ₗ[ℤ] CubeChain E p :=
  Finsupp.linearCombination ℤ singularCubeBoundary

/-- The cubical chain integral as an additive map. -/
def cubeChainIntegralHom {p : ℕ} (ω : E → E [⋀^Fin p]→L[ℝ] F) : CubeChain E p →+ F :=
  Finsupp.liftAddHom fun σ => zmultiplesHom F (singularCubeIntegral σ ω)

theorem cubeChainIntegral_eq_hom {p : ℕ} (c : CubeChain E p) (ω : E → E [⋀^Fin p]→L[ℝ] F) :
    cubeChainIntegral c ω = cubeChainIntegralHom ω c := by
  rw [cubeChainIntegral, cubeChainIntegralHom, Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [zmultiplesHom_apply, Int.cast_smul_eq_zsmul]

theorem cubeChainIntegralHom_single {p : ℕ} (ω : E → E [⋀^Fin p]→L[ℝ] F) (σ : SingularCube E p)
    (n : ℤ) : cubeChainIntegralHom ω (Finsupp.single σ n) = n • singularCubeIntegral σ ω := by
  rw [cubeChainIntegralHom, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]

theorem cubeChainIntegral_single {p : ℕ} (ω : E → E [⋀^Fin p]→L[ℝ] F) (σ : SingularCube E p)
    (n : ℤ) : cubeChainIntegral (Finsupp.single σ n) ω = (n : ℝ) • singularCubeIntegral σ ω := by
  rw [cubeChainIntegral_eq_hom, cubeChainIntegralHom_single, Int.cast_smul_eq_zsmul]

private theorem cubeChainIntegral_add {p : ℕ} (c d : CubeChain E p) (ω : E → E [⋀^Fin p]→L[ℝ] F) :
    cubeChainIntegral (c + d) ω = cubeChainIntegral c ω + cubeChainIntegral d ω := by
  simp only [cubeChainIntegral_eq_hom, map_add]

/-- **The pull-back to a face**: `(σ ∘ Fᵢᵗ)*ω = (Fᵢᵗ)*(σ*ω)`. -/
private theorem formPullback_cubeFace {p : ℕ} (σ : SingularCube E (p + 1))
    (ω : E → E [⋀^Fin p]→L[ℝ] F) (i : Fin (p + 1)) (t : ℝ) (y : Fin p → ℝ) :
    formPullback (σ.face i t).1 ω y =
      (formPullback σ.1 ω (cubeFace p i t y)).compContinuousLinearMap (cubeFaceLinear p i) := by
  have hd : fderiv ℝ (σ.1 ∘ cubeFace p i t) y =
      (fderiv ℝ σ.1 (cubeFace p i t y)).comp (cubeFaceLinear p i) :=
    ((σ.2.differentiable (by norm_num) _).hasFDerivAt.comp y
      (hasFDerivAt_cubeFace p i t y)).fderiv
  ext v
  simp [formPullback, SingularCube.face, hd]
  rfl

/-- **Stokes's theorem for a singular cube**: `∫_σ dω = ∫_{∂σ} ω`, written out as
`∑ᵢ (−1)ⁱ (∫_{σ∘Fᵢ¹} ω − ∫_{σ∘Fᵢ⁰} ω)`, for `ω` of class `C¹` on an open `U ⊇ σ(I^{p+1})`. -/
theorem singularCubeIntegral_extDeriv {p : ℕ}
    {ω : E → E [⋀^Fin p]→L[ℝ] F} {U : Set E} (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U)
    (σ : SingularCube E (p + 1)) (hσ : MapsTo σ.1 (cubeSet (p + 1)) U) :
    singularCubeIntegral σ (extDeriv ω) = ∑ i : Fin (p + 1), ((-1 : ℝ) ^ (i : ℕ)) •
      (singularCubeIntegral (σ.face i 1) ω - singularCubeIntegral (σ.face i 0) ω) := by
  have hV : IsOpen (σ.1 ⁻¹' U) := hU.preimage σ.2.continuous
  have hI : cubeSet (p + 1) ⊆ σ.1 ⁻¹' U := fun x hx => hσ hx
  have hω' := contDiffOn_formPullback hU hω σ.2
  have hnat : ∀ x ∈ cubeSet (p + 1),
      formPullback σ.1 (extDeriv ω) x (fun i => Pi.single i 1) =
        extDeriv (formPullback σ.1 ω) x (fun i => Pi.single i 1) := by
    intro x hx
    rw [extDeriv_formPullback ((hω.contDiffAt (hU.mem_nhds (hσ hx))).differentiableAt
      one_ne_zero) σ.2.contDiffAt]
  rw [singularCubeIntegral, cubeIntegral, setIntegral_congr_fun (measurableSet_cubeSet _) hnat]
  have h := cubeIntegral_extDeriv hV hI hω'
  rw [cubeIntegral] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [singularCubeIntegral]
  congr 2 <;> congr 1 <;> funext y <;> rw [formPullback_cubeFace]

/-- **Stokes's theorem for cubical chains**: `∫_c dω = ∫_{∂c} ω`, for a `p`-form `ω` of class `C¹`
on an open set `U` containing `σ(I^{p+1})` for every cube `σ` of `c`. -/
theorem cubeChainIntegral_extDeriv {p : ℕ} {ω : E → E [⋀^Fin p]→L[ℝ] F}
    {U : Set E} (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U) (c : CubeChain E (p + 1))
    (hc : ∀ σ ∈ c.support, MapsTo σ.1 (cubeSet (p + 1)) U) :
    cubeChainIntegral c (extDeriv ω) = cubeChainIntegral (cubeChainBoundary c) ω := by
  rw [cubeChainIntegral_eq_hom, cubeChainIntegral_eq_hom, cubeChainBoundary,
    Finsupp.linearCombination_apply, map_finsuppSum]
  conv_lhs => rw [cubeChainIntegralHom, Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun σ hσ => ?_
  rw [map_zsmul, singularCubeBoundary, map_sum, zmultiplesHom_apply,
    singularCubeIntegral_extDeriv hU hω σ (hc σ hσ), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, cubeChainIntegralHom_single, cubeChainIntegralHom_single, ← smul_sub, smul_comm,
    ← Int.cast_smul_eq_zsmul ℝ ((-1 : ℤ) ^ (i : ℕ))]
  push_cast
  exact smul_comm _ _ _

end ClassicalAnalysis
