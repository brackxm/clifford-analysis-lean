/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.SimplexStokes
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# Smooth singular chains and Stokes's theorem for chains

For a finite-dimensional real normed space `E` (an oriented `p`-surface of `E` being read as a
smooth singular `p`-chain):

* `formPullback σ ω` — **the pull-back** `σ*ω(x) = ω(σ x)(Dσ(x)·, …, Dσ(x)·)` of a form along a map;
  `contDiffOn_formPullback` — it is `C¹` where `ω` is, for `σ` of class `C²`;
  `extDeriv_formPullback` — **`d(σ*ω) = σ*(dω)`** (mathlib's `extDeriv_pullback`);
* `SingularSimplex E p` — a smooth singular `p`-simplex, a `C²` map `σ : ℝᵖ → E` restricted in
  integrals to the standard simplex `Δᵖ`; `SingularChain E p` — finitely supported `ℤ`-combinations;
* `singularSimplexIntegral σ ω = ∫_{Δᵖ} σ*ω` and `chainIntegral c ω = ∑ n_σ ∫_σ ω`;
* `SingularSimplex.face σ i = σ ∘ Fᵢ`, `singularSimplexBoundary σ = ∑ᵢ (−1)ⁱ σ ∘ Fᵢ`, extended
  linearly to `chainBoundary`;
* `singularSimplexIntegral_extDeriv`, `chainIntegral_extDeriv` — **Stokes's theorem for chains**
  `∫_c dω = ∫_{∂c} ω`, for `ω` of class `C¹` on an open set containing the image of each simplex
  of `c`, from Stokes's theorem on the standard simplex (`simplexIntegral_extDeriv`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Finset

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Pull-back of forms -/

section Pullback

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **The pull-back** `σ*ω(x)(v₁, …, v_q) = ω(σ x)(Dσ(x)v₁, …, Dσ(x)v_q)` of a `q`-form. -/
def formPullback {q : ℕ} (σ : X → E) (ω : E → E [⋀^Fin q]→L[ℝ] F) (x : X) :
    X [⋀^Fin q]→L[ℝ] F :=
  (ω (σ x)).compContinuousLinearMap (fderiv ℝ σ x)

/-- **The pull-back commutes with the exterior derivative**: `d(σ*ω) = σ*(dω)` at `x`, for `ω`
differentiable at `σ x` and `σ` of class `C²` near `x`. -/
theorem extDeriv_formPullback {q : ℕ} {σ : X → E} {ω : E → E [⋀^Fin q]→L[ℝ] F} {x : X}
    (hω : DifferentiableAt ℝ ω (σ x)) (hσ : ContDiffAt ℝ 2 σ x) :
    extDeriv (formPullback σ ω) x = formPullback σ (extDeriv ω) x :=
  extDeriv_pullback hω hσ (by simp)

/-- **The pull-back of a `C¹` form along a `C²` map is `C¹`**. -/
theorem contDiffOn_formPullback {q : ℕ} {σ : X → E} {ω : E → E [⋀^Fin q]→L[ℝ] F} {U : Set E}
    (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U) (hσ : ContDiff ℝ 2 σ) :
    ContDiffOn ℝ 1 (formPullback σ ω) (σ ⁻¹' U) := by
  set V := σ ⁻¹' U
  have hV : IsOpen V := hU.preimage hσ.continuous
  have hA : ContDiff ℝ 1 (fderiv ℝ σ) := hσ.fderiv_right (by norm_num)
  have hωσ : ContDiffOn ℝ 1 (fun x => ω (σ x)) V :=
    hω.comp (hσ.of_le (by norm_num)).contDiffOn fun _ hx => hx
  set TX := ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := X) (F := F)
    (ι := Fin q)
  set TE := ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := F)
    (ι := Fin q)
  set Ψ := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin q => X) (fun _ : Fin q => E) F
  have key : (fun x => TX (formPullback σ ω x)) =
      fun x => Ψ (fun _ => fderiv ℝ σ x) (TE (ω (σ x))) := by
    funext x; ext v; simp [formPullback, Ψ, TX, TE]; rfl
  have hTh : ContDiffOn ℝ 1 (fun x => TX (formPullback σ ω x)) V := by
    rw [key]
    exact (Ψ.contDiff.comp (contDiff_pi.2 fun _ => hA)).contDiffOn.clm_apply
      (TE.toContinuousLinearMap.contDiff.comp_contDiffOn hωσ)
  have hdx : ∀ x ∈ V, DifferentiableAt ℝ (formPullback σ ω) x := fun x hx =>
    DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
      ((hωσ.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero)
      (hA.differentiable one_ne_zero x)
  rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen hV]
  refine ⟨fun x hx => (hdx x hx).differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  refine (LinearIsometry.postcomp TX).isometry.comp_continuousOn_iff.1 ?_
  refine (hTh.continuousOn_fderiv_of_isOpen hV le_rfl).congr fun x hx => ?_
  simp only [Function.comp_apply, LinearIsometry.postcomp]
  exact ((TX.toContinuousLinearMap.hasFDerivAt.comp x (hdx x hx).hasFDerivAt).fderiv).symm

end Pullback

/-! ## Singular simplices and chains -/

variable (E) in
/-- **A smooth singular `p`-simplex** of `E`: a `C²` map `ℝᵖ → E`, integrated over `Δᵖ`. -/
def SingularSimplex (p : ℕ) := {σ : (Fin p → ℝ) → E // ContDiff ℝ 2 σ}

variable (E) in
/-- **A smooth singular `p`-chain**: a finitely supported `ℤ`-combination of singular simplices. -/
abbrev SingularChain (p : ℕ) := SingularSimplex E p →₀ ℤ

/-- **The integral of a `p`-form over a singular `p`-simplex**, `∫_σ ω = ∫_{Δᵖ} σ*ω`. -/
def singularSimplexIntegral {p : ℕ} (σ : SingularSimplex E p) (ω : E → E [⋀^Fin p]→L[ℝ] F) : F :=
  simplexIntegral (formPullback σ.1 ω)

/-- **The integral of a `p`-form over a singular `p`-chain**, `∑_σ n_σ ∫_σ ω`. -/
def chainIntegral {p : ℕ} (c : SingularChain E p) (ω : E → E [⋀^Fin p]→L[ℝ] F) : F :=
  c.sum fun σ n => (n : ℝ) • singularSimplexIntegral σ ω

/-- The `i`-th face `σ ∘ Fᵢ` of a singular `(p + 1)`-simplex. -/
def SingularSimplex.face {p : ℕ} (σ : SingularSimplex E (p + 1)) (i : Fin (p + 2)) :
    SingularSimplex E p :=
  ⟨σ.1 ∘ simplexFace p i, σ.2.comp (contDiff_simplexFace p i)⟩

/-- **The boundary of a singular simplex**, `∂σ = ∑ᵢ (−1)ⁱ σ ∘ Fᵢ`. -/
def singularSimplexBoundary {p : ℕ} (σ : SingularSimplex E (p + 1)) : SingularChain E p :=
  ∑ i : Fin (p + 2), Finsupp.single (σ.face i) ((-1 : ℤ) ^ (i : ℕ))

/-- **The boundary of a singular chain**, the linear extension of `singularSimplexBoundary`. -/
def chainBoundary {p : ℕ} : SingularChain E (p + 1) →ₗ[ℤ] SingularChain E p :=
  Finsupp.linearCombination ℤ singularSimplexBoundary

/-- The chain integral as an additive map. -/
def chainIntegralHom {p : ℕ} (ω : E → E [⋀^Fin p]→L[ℝ] F) : SingularChain E p →+ F :=
  Finsupp.liftAddHom fun σ => zmultiplesHom F (singularSimplexIntegral σ ω)

theorem chainIntegral_eq_hom {p : ℕ} (c : SingularChain E p) (ω : E → E [⋀^Fin p]→L[ℝ] F) :
    chainIntegral c ω = chainIntegralHom ω c := by
  rw [chainIntegral, chainIntegralHom, Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [zmultiplesHom_apply, Int.cast_smul_eq_zsmul]

theorem chainIntegralHom_single {p : ℕ} (ω : E → E [⋀^Fin p]→L[ℝ] F) (σ : SingularSimplex E p)
    (n : ℤ) : chainIntegralHom ω (Finsupp.single σ n) = n • singularSimplexIntegral σ ω := by
  rw [chainIntegralHom, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]

/-- **The pull-back to a face**: `(σ ∘ Fᵢ)*ω = Fᵢ*(σ*ω)`. -/
theorem formPullback_face {p : ℕ} (σ : SingularSimplex E (p + 1)) (ω : E → E [⋀^Fin p]→L[ℝ] F)
    (i : Fin (p + 2)) (y : Fin p → ℝ) :
    formPullback (σ.face i).1 ω y =
      (formPullback σ.1 ω (simplexFace p i y)).compContinuousLinearMap (simplexFaceLinear p i) := by
  have hd : fderiv ℝ (σ.1 ∘ simplexFace p i) y =
      (fderiv ℝ σ.1 (simplexFace p i y)).comp (simplexFaceLinear p i) :=
    ((σ.2.differentiable (by norm_num) _).hasFDerivAt.comp y
      (hasFDerivAt_simplexFace p i y)).fderiv
  ext v
  simp [formPullback, SingularSimplex.face, hd]
  rfl

/-- **Stokes's theorem for a singular simplex**: `∫_σ dω = ∫_{∂σ} ω`, written out as
`∑ᵢ (−1)ⁱ ∫_{σ∘Fᵢ} ω`, for `ω` of class `C¹` on an open `U ⊇ σ(Δ^{p+1})`. -/
theorem singularSimplexIntegral_extDeriv [CompleteSpace F] {p : ℕ}
    {ω : E → E [⋀^Fin p]→L[ℝ] F} {U : Set E} (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U)
    (σ : SingularSimplex E (p + 1)) (hσ : MapsTo σ.1 (simplexSet (p + 1)) U) :
    singularSimplexIntegral σ (extDeriv ω) =
      ∑ i : Fin (p + 2), ((-1 : ℝ) ^ (i : ℕ)) • singularSimplexIntegral (σ.face i) ω := by
  have hV : IsOpen (σ.1 ⁻¹' U) := hU.preimage σ.2.continuous
  have hΔ : simplexSet (p + 1) ⊆ σ.1 ⁻¹' U := fun x hx => hσ hx
  have hω' := contDiffOn_formPullback hU hω σ.2
  have hnat : ∀ x ∈ simplexSet (p + 1),
      formPullback σ.1 (extDeriv ω) x (fun i => Pi.single i 1) =
        extDeriv (formPullback σ.1 ω) x (fun i => Pi.single i 1) := by
    intro x hx
    rw [extDeriv_formPullback ((hω.contDiffAt (hU.mem_nhds (hσ hx))).differentiableAt
      one_ne_zero) σ.2.contDiffAt]
  rw [singularSimplexIntegral, simplexIntegral,
    setIntegral_congr_fun (measurableSet_simplexSet _) hnat]
  have h := simplexIntegral_extDeriv hV hΔ hω'
  rw [simplexIntegral] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [singularSimplexIntegral]
  congr 1
  funext y
  rw [formPullback_face]

/-- **Stokes's theorem for smooth singular chains**: `∫_c dω = ∫_{∂c} ω`, for a `p`-form `ω` of
class `C¹` on an open set `U` containing `σ(Δ^{p+1})` for every simplex `σ` of `c`. -/
theorem chainIntegral_extDeriv [CompleteSpace F] {p : ℕ} {ω : E → E [⋀^Fin p]→L[ℝ] F}
    {U : Set E} (hU : IsOpen U) (hω : ContDiffOn ℝ 1 ω U) (c : SingularChain E (p + 1))
    (hc : ∀ σ ∈ c.support, MapsTo σ.1 (simplexSet (p + 1)) U) :
    chainIntegral c (extDeriv ω) = chainIntegral (chainBoundary c) ω := by
  rw [chainIntegral_eq_hom, chainIntegral_eq_hom, chainBoundary, Finsupp.linearCombination_apply,
    map_finsuppSum]
  conv_lhs => rw [chainIntegralHom, Finsupp.liftAddHom_apply]
  refine Finsupp.sum_congr fun σ hσ => ?_
  rw [map_zsmul, singularSimplexBoundary, map_sum, zmultiplesHom_apply,
    singularSimplexIntegral_extDeriv hU hω σ (hc σ hσ), Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chainIntegralHom_single, smul_comm, ← Int.cast_smul_eq_zsmul ℝ ((-1 : ℤ) ^ (i : ℕ))]
  push_cast
  exact smul_comm _ _ _

end ClassicalAnalysis
