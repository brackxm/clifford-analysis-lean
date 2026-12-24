/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianCauchySplitting
public import ClassicalAnalysis.Calculus.ParametricSmoothWeighted

/-!
# `∂_{z̄ⱼ}` of `ℂ_{2n}`-valued functions and differentiation under the boundary integral

Calculus for the Hermitean Cauchy integrals of [BDeSLS20, §§3, 7] on a smooth domain `Γ⁺` of
`ℝ^{2n}` (dimension `n + 1 + n + 1`):

* `∂_{z̄ⱼ} = ½(∂_{xⱼ} + i∂_{yⱼ})` on `ℂ_{2n}`-valued functions (`cDzbar`, on both parts through
  `cPartial`) and `∂_{zⱼ}` of complex functions (`dzC`); on `φ A`, `φ` complex and `A` constant,
  `∂ₖ(φA) = (∂ₖφ)A`, `∂_{z̄ⱼ}(φA) = (∂_{z̄ⱼ}φ)A` and `∂_Z(φA) = Σⱼ(∂_{zⱼ}φ)𝔣ⱼ†A`
  (`cPartial_smul_const`, `cDzbar_smul_const`, `hDiracZ_smul_const`); the coordinate functions
  `zⱼ`, `z̄ⱼ` (`dzC_zC`, `dzbar_zbarC`, `contDiff_zC`) and the product rule for `∂_{z̄ⱼ}`
  (`dzbar_mul`);
* the real coordinates `ℂ_{2n} ≃ ℝ^{2^{2n}} × ℝ^{2^{2n}}` (`cCoordEquiv`), in which complex
  multiplication is a continuous bilinear map (`cSmulL`) and the boundary integral is the Bochner
  integral (`cCoordEquiv_hIntegral`);
* **differentiation under the boundary integral** (`hasFDerivAt_hIntegral_smul`): for `φ` smooth
  off the origin and `Y ∉ ∂Γ`, `Y ↦ ∫_{∂Γ} φ(ζ − Y) F(ζ) dS` is differentiable at `Y`, with the
  derivative under the integral sign.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

/-! ## Partial derivatives and `∂_{z̄ⱼ}` of `ℂ_{2n}`-valued functions -/

section Partials

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))

/-- **`∂_{z̄ⱼ} = ½(∂_{xⱼ} + i∂_{yⱼ})`** on `ℂ_{2n}`-valued functions. -/
def cDzbar (F : 𝔼 → 𝔸) (x : 𝔼) (j : Fin (n + 1)) : 𝔸 :=
  (1 / 2 : ℂ) •
    (cPartial (Fin.castAdd (n + 1) j) F x + Complex.I • cPartial (Fin.natAdd (n + 1) j) F x)

variable (n) in
/-- **`∂_{zⱼ}φ = ½(∂_{xⱼ} − i∂_{yⱼ})φ`** of a complex function. -/
def dzC (φ : 𝔼 → ℂ) (x : 𝔼) (j : Fin (n + 1)) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ x (standardBasisVector (Fin.castAdd (n + 1) j)) -
    Complex.I * fderiv ℝ φ x (standardBasisVector (Fin.natAdd (n + 1) j)))

/-- `∂ₖ(φ A) = (∂ₖφ) A` for a complex function `φ` and a constant `A`. -/
theorem cPartial_smul_const {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) (A : 𝔸)
    (k : Fin (n + 1 + n + 1)) :
    cPartial k (fun y => φ y • A) x = fderiv ℝ φ x (standardBasisVector k) • A := by
  rw [cPartial, smoothPartial_reF_smul hφ, smoothPartial_imF_smul hφ]
  conv_rhs => rw [eq_cplx A, smul_cplx]

/-- `∂_{z̄ⱼ}(φ A) = (∂_{z̄ⱼ}φ) A`. -/
theorem cDzbar_smul_const {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) (A : 𝔸)
    (j : Fin (n + 1)) : cDzbar (fun y => φ y • A) x j = dzbar n φ x j • A := by
  rw [cDzbar, cPartial_smul_const hφ, cPartial_smul_const hφ, dzbar, smul_smul, ← add_smul,
    smul_smul]

/-- **`∂_Z(φ A) = Σⱼ (∂_{zⱼ}φ) 𝔣ⱼ† A`** for a complex function `φ` and a constant `A`. -/
theorem hDiracZ_smul_const {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) (A : 𝔸) :
    hDiracZ (fun y => φ y • A) x = ∑ j, dzC n φ x j • ((𝔖).wittDagger j * A) := by
  rw [hDiracZ, cDirac_smul_const hφ, cDiracJ_smul_const hφ]
  have e := sum_smul_G_eq (n := n) fun k => fderiv ℝ φ x (standardBasisVector k)
  have e' := sum_smul_JG_eq (n := n) fun k => fderiv ℝ φ x (standardBasisVector k)
  have h1 : ∑ k, fderiv ℝ φ x (standardBasisVector k) •
      ((1 : ℂ) ⊗ₜ CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector k) *
        A) = (∑ k : Fin (n + 1 + (n + 1)), fderiv ℝ φ x (standardBasisVector k) • (𝔖).G k) * A := by
    rw [Finset.sum_mul]; simp only [smul_mul_assoc]; rfl
  have h2 : ∑ k, fderiv ℝ φ x (standardBasisVector k) •
      ((1 : ℂ) ⊗ₜ cliffordJ (n + 1)
        (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector k)) * A) =
      (∑ k : Fin (n + 1 + (n + 1)), fderiv ℝ φ x (standardBasisVector k) •
        ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (euclideanCliffordGenerator k))) * A := by
    rw [Finset.sum_mul]; simp only [smul_mul_assoc]; rfl
  rw [h1, h2, e, e', Finset.sum_mul, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_mul, sub_mul, smul_mul_assoc, dzC, smul_add, smul_sub, smul_smul]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf

/-- **`∂_{Z†}(φ A) = Σⱼ (∂_{z̄ⱼ}φ) 𝔣ⱼ A`** for a complex function `φ` and a constant `A`. -/
theorem hDiracZDagger_smul_const {φ : 𝔼 → ℂ} {x : 𝔼} (hφ : DifferentiableAt ℝ φ x) (A : 𝔸) :
    hDiracZDagger (fun y => φ y • A) x = ∑ j, dzbar n φ x j • ((𝔖).witt j * A) := by
  rw [hDiracZDagger, cDirac_smul_const hφ, cDiracJ_smul_const hφ]
  have e := sum_smul_G_eq (n := n) fun k => fderiv ℝ φ x (standardBasisVector k)
  have e' := sum_smul_JG_eq (n := n) fun k => fderiv ℝ φ x (standardBasisVector k)
  have h1 : ∑ k, fderiv ℝ φ x (standardBasisVector k) •
      ((1 : ℂ) ⊗ₜ CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector k) *
        A) = (∑ k : Fin (n + 1 + (n + 1)), fderiv ℝ φ x (standardBasisVector k) • (𝔖).G k) * A := by
    rw [Finset.sum_mul]; simp only [smul_mul_assoc]; rfl
  have h2 : ∑ k, fderiv ℝ φ x (standardBasisVector k) •
      ((1 : ℂ) ⊗ₜ cliffordJ (n + 1)
        (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1)) (standardBasisVector k)) * A) =
      (∑ k : Fin (n + 1 + (n + 1)), fderiv ℝ φ x (standardBasisVector k) •
        ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (euclideanCliffordGenerator k))) * A := by
    rw [Finset.sum_mul]; simp only [smul_mul_assoc]; rfl
  rw [h1, h2, e, e', Finset.sum_mul, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [add_mul, sub_mul, smul_mul_assoc, dzbar, smul_add, smul_sub, smul_smul]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf

/-- `zⱼ` as a continuous real-linear map. -/
def zCL (j : Fin (n + 1)) : 𝔼 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd (n + 1) j)) +
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.natAdd (n + 1) j))

/-- `zⱼᶜ` as a continuous real-linear map. -/
private def zbarCL (j : Fin (n + 1)) : 𝔼 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.castAdd (n + 1) j)) -
    Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj (Fin.natAdd (n + 1) j))

/-- `zⱼ` is the continuous linear map `zCL j`. -/
theorem zC_eq_zCL (j : Fin (n + 1)) : zC n j = ⇑(zCL j) :=
  funext fun y => by simp [zCL, zC]

private theorem zbarC_eq_zbarCL (j : Fin (n + 1)) : zbarC n j = ⇑(zbarCL j) :=
  funext fun y => by simp [zbarCL, zbarC]

private theorem fderiv_zC_apply (j : Fin (n + 1)) (x : 𝔼) (v : 𝔼) :
    fderiv ℝ (zC n j) x v =
      ((v (Fin.castAdd (n + 1) j) : ℝ) : ℂ) + Complex.I * ((v (Fin.natAdd (n + 1) j) : ℝ) : ℂ) := by
  rw [zC_eq_zCL, (zCL j).fderiv]
  simp [zCL]

private theorem single_castAdd_castAdd (j k : Fin (n + 1)) :
    (standardBasisVector (Fin.castAdd (n + 1) k) : 𝔼) (Fin.castAdd (n + 1) j) =
      if k = j then 1 else 0 := by
  simp only [standardBasisVector, Pi.single_apply, Fin.castAdd_inj, eq_comm]

private theorem single_natAdd_natAdd (j k : Fin (n + 1)) :
    (standardBasisVector (Fin.natAdd (n + 1) k) : 𝔼) (Fin.natAdd (n + 1) j) =
      if k = j then 1 else 0 := by
  simp only [standardBasisVector, Pi.single_apply, Fin.natAdd_inj, eq_comm]

private theorem single_castAdd_natAdd (j k : Fin (n + 1)) :
    (standardBasisVector (Fin.castAdd (n + 1) k) : 𝔼) (Fin.natAdd (n + 1) j) = 0 := by
  simp only [standardBasisVector, Pi.single_apply, CliffordGens.natAdd_ne_castAdd, ↓reduceIte]

private theorem single_natAdd_castAdd (j k : Fin (n + 1)) :
    (standardBasisVector (Fin.natAdd (n + 1) k) : 𝔼) (Fin.castAdd (n + 1) j) = 0 := by
  simp only [standardBasisVector, Pi.single_apply, CliffordGens.castAdd_ne_natAdd, ↓reduceIte]

/-- `∂_{zₖ} zⱼ = δⱼₖ`. -/
theorem dzC_zC (j : Fin (n + 1)) (x : 𝔼) (k : Fin (n + 1)) :
    dzC n (zC n j) x k = if k = j then 1 else 0 := by
  rw [dzC, fderiv_zC_apply, fderiv_zC_apply, single_castAdd_castAdd, single_castAdd_natAdd,
    single_natAdd_castAdd, single_natAdd_natAdd]
  by_cases h : k = j <;> norm_num [h, Complex.ext_iff]

/-- `zⱼ` is differentiable. -/
theorem differentiable_zC (j : Fin (n + 1)) : Differentiable ℝ (zC n j) := by
  rw [zC_eq_zCL]; exact (zCL j).differentiable

/-- `zⱼ` is smooth. -/
theorem contDiff_zC (j : Fin (n + 1)) : ContDiff ℝ 1 (zC n j) := by
  rw [zC_eq_zCL]; exact (zCL j).contDiff

/-- `zⱼᶜ` is smooth. -/
theorem contDiff_zbarC (j : Fin (n + 1)) : ContDiff ℝ 1 (zbarC n j) := by
  rw [zbarC_eq_zbarCL]; exact (zbarCL j).contDiff

private theorem fderiv_zbarC_apply (j : Fin (n + 1)) (x : 𝔼) (v : 𝔼) :
    fderiv ℝ (zbarC n j) x v =
      ((v (Fin.castAdd (n + 1) j) : ℝ) : ℂ) - Complex.I * ((v (Fin.natAdd (n + 1) j) : ℝ) : ℂ) := by
  rw [zbarC_eq_zbarCL, (zbarCL j).fderiv]
  simp [zbarCL]

/-- `zⱼᶜ` is antiholomorphic: `∂_{z̄ₖ} zⱼᶜ = δⱼₖ`. -/
theorem dzbar_zbarC (j : Fin (n + 1)) (x : 𝔼) (k : Fin (n + 1)) :
    dzbar n (zbarC n j) x k = if k = j then 1 else 0 := by
  rw [dzbar, fderiv_zbarC_apply, fderiv_zbarC_apply, single_castAdd_castAdd, single_castAdd_natAdd,
    single_natAdd_castAdd, single_natAdd_natAdd]
  by_cases h : k = j <;> norm_num [h, Complex.ext_iff]

/-- `zⱼᶜ` is antiholomorphic: `∂_{zₖ} zⱼᶜ = 0`. -/
theorem dzC_zbarC (j : Fin (n + 1)) (x : 𝔼) (k : Fin (n + 1)) : dzC n (zbarC n j) x k = 0 := by
  rw [dzC, fderiv_zbarC_apply, fderiv_zbarC_apply, single_castAdd_castAdd, single_castAdd_natAdd,
    single_natAdd_castAdd, single_natAdd_natAdd]
  by_cases h : k = j <;> norm_num [h, Complex.ext_iff]

/-- `∂_{z̄ₖ}` of `Y ↦ φ(v − Y)` is `−(∂_{z̄ₖ}φ)(v − Y)`. -/
theorem dzbar_comp_const_sub {φ : 𝔼 → ℂ} {v Y : 𝔼} (h : DifferentiableAt ℝ φ (v - Y))
    (k : Fin (n + 1)) : dzbar n (fun Y' => φ (v - Y')) Y k = -dzbar n φ (v - Y) k := by
  have hd : HasFDerivAt (fun Y' => φ (v - Y'))
      ((fderiv ℝ φ (v - Y)).comp (-ContinuousLinearMap.id ℝ 𝔼)) Y :=
    h.hasFDerivAt.comp Y ((hasFDerivAt_id Y).const_sub v)
  rw [dzbar, dzbar, hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]
  ring

/-- **The Leibniz rule for `∂_{z̄ₖ}`.** -/
theorem dzbar_mul {f g : 𝔼 → ℂ} {x : 𝔼} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (k : Fin (n + 1)) :
    dzbar n (fun y => f y * g y) x k = dzbar n f x k * g x + f x * dzbar n g x k := by
  rw [dzbar, dzbar, dzbar, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `2/(a_{2n}|X|^{2n}) ψ(X)` is `C¹` off the origin for `ψ` smooth. -/
theorem contDiffOn_hermRadial_mul {ψ : 𝔼 → ℂ} (hψ : ContDiff ℝ 1 ψ) :
    ContDiffOn ℝ 1 (fun x => hermRadial x * ψ x) {x | x ≠ 0} := by
  intro x hx
  have hσ : (sphereMeasure (n + 1 + n + 1)).real univ ≠ 0 :=
    (sphereMeasure_real_univ_pos (by omega)).ne'
  have hn : euclideanNorm x ≠ 0 := (euclideanNorm_pos_of_ne_zero hx).ne'
  have h1 : ContDiffAt ℝ 1 (fun x : 𝔼 =>
      2 / ((sphereMeasure (n + 1 + n + 1)).real univ * euclideanNorm x ^ (n + 1 + n + 1))) x :=
    contDiffAt_const.div (contDiffAt_const.mul ((contDiffAt_euclideanNorm hx).pow _))
      (mul_ne_zero hσ (pow_ne_zero _ hn))
  have h2 := (Complex.ofRealCLM.contDiff.contDiffAt (x := _)).comp x h1
  exact (h2.mul hψ.contDiffAt).contDiffWithinAt

/-- The radial factor `2/(a_{2n}|X|^{2n})` is differentiable off the origin. -/
theorem differentiableAt_hermRadial {x : 𝔼} (hx : x ≠ 0) :
    DifferentiableAt ℝ (hermRadial (n := n)) x := by
  have := ((contDiffOn_hermRadial_mul (n := n) (ψ := fun _ => 1) contDiff_const).differentiableOn
    one_ne_zero).differentiableAt (isOpen_ne.mem_nhds hx)
  simpa using this

end Partials

/-! ## Coordinates of `ℂ_{2n}` and differentiation under the boundary integral -/

section Coordinates

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔠" => EuclideanCliffordCoordinates (n + 1 + n + 1)

variable (n) in
/-- **The coordinates `(Re, Im)` of `ℂ_{2n}`**, a real linear equivalence onto `𝔠 × 𝔠`. -/
def cCoordEquiv : 𝔸 ≃ₗ[ℝ] 𝔠 × 𝔠 where
  toFun a := (𝔈 (complexifyRe a), 𝔈 (complexifyIm a))
  invFun u := cplx ((𝔈).symm u.1) ((𝔈).symm u.2)
  map_add' a b := by simp
  map_smul' c a := by simp
  left_inv a := by simp [cplx_re_im]
  right_inv u := by simp

variable (n) in
/-- **Multiplication by a complex number** in the coordinates `cCoordEquiv`. -/
def cSmulL : ℂ →L[ℝ] (𝔠 × 𝔠) →L[ℝ] (𝔠 × 𝔠) :=
  Complex.reCLM.smulRight (ContinuousLinearMap.id ℝ (𝔠 × 𝔠)) +
    Complex.imCLM.smulRight ((-(ContinuousLinearMap.snd ℝ 𝔠 𝔠)).prod (ContinuousLinearMap.fst ℝ 𝔠 𝔠))

/-- The coordinates of `x` are those of `Re x` and `Im x`. -/
private theorem cCoordEquiv_apply (a : 𝔸) : cCoordEquiv n a = (𝔈 (complexifyRe a), 𝔈 (complexifyIm a)) :=
  rfl

/-- `(a + ib)(u, v) = (au − bv, av + bu)`. -/
private theorem cSmulL_apply (z : ℂ) (u : 𝔠 × 𝔠) :
    cSmulL n z u = (z.re • u.1 - z.im • u.2, z.re • u.2 + z.im • u.1) := by
  refine Prod.ext ?_ ?_ <;> simp [cSmulL, sub_eq_add_neg]

/-- Complex multiples in coordinates. -/
theorem cCoordEquiv_smul (z : ℂ) (a : 𝔸) :
    cCoordEquiv n (z • a) = cSmulL n z (cCoordEquiv n a) := by
  rw [cCoordEquiv_apply, cCoordEquiv_apply, cSmulL_apply, complexifyRe_smul, complexifyIm_smul,
    map_sub, map_add, map_smul, map_smul, map_smul, map_smul]

/-- A constant is continuous. -/
theorem cCont_const {α : Type*} [TopologicalSpace α] {S : Set α} (a : 𝔸) : CCont S (fun _ => a) :=
  ⟨(continuousOn_const (c := 𝔈 (complexifyRe a))).congr fun _ _ => rfl,
    (continuousOn_const (c := 𝔈 (complexifyIm a))).congr fun _ _ => rfl⟩

/-- Complex multiples from coordinates. -/
theorem cCoordEquiv_symm_cSmulL (z : ℂ) (u : 𝔠 × 𝔠) :
    (cCoordEquiv n).symm (cSmulL n z u) = z • (cCoordEquiv n).symm u := by
  apply (cCoordEquiv n).injective
  rw [LinearEquiv.apply_symm_apply, cCoordEquiv_smul, LinearEquiv.apply_symm_apply]

/-- `CCont` is continuity of the coordinates. -/
theorem CCont.cCoordEquiv {α : Type*} [TopologicalSpace α] {S : Set α} {F : α → 𝔸}
    (h : CCont S F) : ContinuousOn (fun a => cCoordEquiv n (F a)) S :=
  h.1.prodMk h.2

/-- **The partial derivatives from the derivative of the coordinates.** -/
theorem cPartial_of_hasFDerivAt {F : 𝔼 → 𝔸} {x : 𝔼} {L : 𝔼 →L[ℝ] 𝔠 × 𝔠}
    (h : HasFDerivAt (fun y => cCoordEquiv n (F y)) L x) (k : Fin (n + 1 + n + 1)) :
    cPartial k F x = (cCoordEquiv n).symm (L (standardBasisVector k)) := by
  have h1 : HasFDerivAt (cliffordCoordinates (reF F)) ((ContinuousLinearMap.fst ℝ 𝔠 𝔠).comp L) x :=
    (ContinuousLinearMap.fst ℝ 𝔠 𝔠).hasFDerivAt.comp x h
  have h2 : HasFDerivAt (cliffordCoordinates (imF F)) ((ContinuousLinearMap.snd ℝ 𝔠 𝔠).comp L) x :=
    (ContinuousLinearMap.snd ℝ 𝔠 𝔠).hasFDerivAt.comp x h
  have e1 : smoothPartial k (reF F) x = (𝔈).symm (L (standardBasisVector k)).1 := by
    apply (𝔈).injective
    rw [LinearEquiv.apply_symm_apply, ← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply k _ x h1.differentiableAt, h1.fderiv]
    rfl
  have e2 : smoothPartial k (imF F) x = (𝔈).symm (L (standardBasisVector k)).2 := by
    apply (𝔈).injective
    rw [LinearEquiv.apply_symm_apply, ← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply k _ x h2.differentiableAt, h2.fderiv]
    rfl
  rw [cPartial, e1, e2]
  rfl

/-- The coordinates of a `C¹` function have a derivative at the interior points. -/
theorem PartsContDiffOn.hasFDerivAt {F : 𝔼 → 𝔸} {U : Set 𝔼} (hF : PartsContDiffOn F U)
    (hU : IsOpen U) {x : 𝔼} (hx : x ∈ U) :
    HasFDerivAt (fun y => cCoordEquiv n (F y)) (fderiv ℝ (fun y => cCoordEquiv n (F y)) x) x := by
  have h1 : DifferentiableAt ℝ (cliffordCoordinates (reF F)) x :=
    (hF.re.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have h2 : DifferentiableAt ℝ (cliffordCoordinates (imF F)) x :=
    (hF.im.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  exact (h1.prodMk h2).hasFDerivAt

/-- **The coordinates of a boundary integral** are the integral of the coordinates. -/
theorem cCoordEquiv_hIntegral (D : SmoothDomain (n + 1 + n + 1)) {F : 𝔼₂ → 𝔸}
    (hF : Integrable (fun ζ => cCoordEquiv n (F ζ)) D.surfaceMeasure) :
    cCoordEquiv n (hIntegral D F) = ∫ ζ, cCoordEquiv n (F ζ) ∂D.surfaceMeasure := by
  have h1 := (ContinuousLinearMap.fst ℝ 𝔠 𝔠).integral_comp_comm hF
  have h2 := (ContinuousLinearMap.snd ℝ 𝔠 𝔠).integral_comp_comm hF
  refine Prod.ext ?_ ?_
  · change 𝔈 (complexifyRe (hIntegral D F)) = ContinuousLinearMap.fst ℝ 𝔠 𝔠 _
    rw [← h1, hIntegral, complexifyRe_cplx, LinearEquiv.apply_symm_apply]
    rfl
  · change 𝔈 (complexifyIm (hIntegral D F)) = ContinuousLinearMap.snd ℝ 𝔠 𝔠 _
    rw [← h2, hIntegral, complexifyIm_cplx, LinearEquiv.apply_symm_apply]
    rfl

/-- The integrand `φ(ζ − Y) C(ζ)` is integrable for `Y` off the boundary. -/
theorem integrable_cCoordEquiv_smul (D : SmoothDomain (n + 1 + n + 1)) {φ : 𝔼 → ℂ}
    (hφ : ContinuousOn φ {x | x ≠ 0}) {C : 𝔼₂ → 𝔸}
    (hC : ContinuousOn (fun ζ => cCoordEquiv n (C ζ)) D.boundary) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    Integrable (fun ζ => cCoordEquiv n (φ (𝔢 ζ - Y) • C ζ)) D.surfaceMeasure := by
  have hφc : ContinuousOn (fun ζ => φ (𝔢 ζ - Y)) D.boundary :=
    hφ.comp (by fun_prop : Continuous fun ζ : 𝔼₂ => 𝔢 ζ - Y).continuousOn
      fun ζ hζ => sub_ne_zero_of_mem_boundary D hY hζ
  have hc : ContinuousOn (fun ζ => cCoordEquiv n (φ (𝔢 ζ - Y) • C ζ)) D.boundary := by
    simp_rw [cCoordEquiv_smul]
    exact ((cSmulL n).continuous.comp_continuousOn hφc).clm_apply hC
  exact D.integrable_of_continuousOn hc

/-- **Differentiation under the boundary integral**: for `φ` of class `C¹` off the origin and `C`
continuous on `∂Γ`, `Y ↦ ∫_{∂Γ} φ(ζ − Y) C(ζ) dσ(ζ)` is differentiable off `∂Γ`, with the derivative
`∫_{∂Γ} D_Y[φ(ζ − Y)] C(ζ) dσ(ζ)` (in the coordinates `cCoordEquiv`). -/
theorem hasFDerivAt_hIntegral_smul (D : SmoothDomain (n + 1 + n + 1)) {φ : 𝔼 → ℂ}
    (hφ : ContDiffOn ℝ 1 φ {x | x ≠ 0}) {C : 𝔼₂ → 𝔸}
    (hC : ContinuousOn (fun ζ => cCoordEquiv n (C ζ)) D.boundary) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    Integrable (fun ζ => ((cSmulL n).flip (D.boundary.indicator (fun ζ => cCoordEquiv n (C ζ)) ζ)).comp
      (fderiv ℝ (fun Y' => φ (𝔢 ζ - Y')) Y)) D.surfaceMeasure ∧
    HasFDerivAt (fun Y' => cCoordEquiv n (hIntegral D fun ζ => φ (𝔢 ζ - Y') • C ζ))
      (∫ ζ, ((cSmulL n).flip (D.boundary.indicator (fun ζ => cCoordEquiv n (C ζ)) ζ)).comp
        (fderiv ℝ (fun Y' => φ (𝔢 ζ - Y')) Y) ∂D.surfaceMeasure) Y := by
  set K : 𝔼 × 𝔼₂ → ℂ := fun q => φ (𝔢 q.2 - q.1) with hKdef
  set W : Set (𝔼 × 𝔼₂) := {q | 𝔢 q.2 - q.1 ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun (by fun_prop) continuous_const
  have hsm : ContDiff ℝ 1 (fun q : 𝔼 × 𝔼₂ => 𝔢 q.2 - q.1) :=
    ((𝔢).contDiff.comp contDiff_snd).sub contDiff_fst
  have hK : ContDiffOn ℝ 1 K W := hφ.comp hsm.contDiffOn fun q hq => hq
  set w : 𝔼₂ → 𝔠 × 𝔠 := D.boundary.indicator fun ζ => cCoordEquiv n (C ζ) with hwdef
  have hw : Integrable w D.surfaceMeasure :=
    (integrable_indicator_iff D.isClosed_boundary.measurableSet).2
      (hC.integrableOn_compact D.isCompact_boundary)
  have hwS : ∀ ζ ∉ D.boundary, w ζ = 0 := fun ζ hζ => indicator_of_notMem hζ _
  have hU : IsOpen (domainBoundary D)ᶜ := (isClosed_domainBoundary D).isOpen_compl
  have hUW : ∀ x ∈ (domainBoundary D)ᶜ, ∀ ζ ∈ D.boundary, (x, ζ) ∈ W := fun x hx ζ hζ =>
    sub_ne_zero_of_mem_boundary D hx hζ
  obtain ⟨hint, hD⟩ := hasFDerivAt_integral_clm_apply_of_contDiffOn_one hW hK
    D.isCompact_boundary hw hwS (cSmulL n) hU hUW hY
  have heq : ∀ ζ, ((cSmulL n).flip (w ζ)).comp ((fderiv ℝ K (Y, ζ)).comp
      (ContinuousLinearMap.inl ℝ 𝔼 𝔼₂)) =
        ((cSmulL n).flip (w ζ)).comp (fderiv ℝ (fun Y' => φ (𝔢 ζ - Y')) Y) := by
    intro ζ
    by_cases hζ : ζ ∈ D.boundary
    · have hKd : DifferentiableAt ℝ K (Y, ζ) :=
        (hK.contDiffAt (hW.mem_nhds (hUW Y hY ζ hζ))).differentiableAt (by simp)
      have hl : HasFDerivAt (fun Y' : 𝔼 => (Y', ζ)) (ContinuousLinearMap.inl ℝ 𝔼 𝔼₂) Y :=
        (hasFDerivAt_id Y).prodMk (hasFDerivAt_const ζ Y)
      rw [show (fun Y' => φ (𝔢 ζ - Y')) = K ∘ fun Y' : 𝔼 => (Y', ζ) from rfl,
        (hKd.hasFDerivAt.comp Y hl).fderiv]
    · rw [hwS ζ hζ, map_zero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]
  simp only [heq] at hint hD
  refine ⟨hint, hD.congr_of_eventuallyEq ?_⟩
  filter_upwards [hU.mem_nhds hY] with Y' hY'
  rw [cCoordEquiv_hIntegral D (integrable_cCoordEquiv_smul D hφ.continuousOn hC hY')]
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [cCoordEquiv_smul, hwdef, indicator_of_mem hζ]

end Coordinates
end CliffordAnalysis
