/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.MetricEigenframe
public import CliffordAnalysis.Polynomial.LinearSubstitution
public import CliffordAnalysis.Polynomial.SeparatelyMonogenic
public import CliffordAnalysis.Polynomial.CliffordHStar

/-!
# Metric dependent Clifford polynomials

[BDeSS06f, §§2.4–2.6] on the Clifford-valued polynomials `CliffordPolynomial m` of the model of
`CliffordAnalysis/Euclidean/MetricClifford.lean` (`Cl_{0,m}` with the covariant basis
`eₖ = ι(B std_k)`, `BᵀB = G`, `B = metricFactor G`):

* `metricPolyDirac G` — **`∂ = ∑ₖ eᵏ ∂ₓₖ`**; `metricPolyPosition G` — **`x = ∑ⱼ eⱼ xʲ`**;
  `metricPolyLaplacian G` — **`Δ_g = ∑ⱼₖ gʲᵏ ∂ⱼ∂ₖ`**; `metricPolyRadiusSq G` — multiplication by
  **`‖x‖² = gⱼₖ xʲxᵏ`**; `metricPolyAngular G` — **`Γ = −½ xʲ∂ₖ (eⱼeᵏ − eᵏeⱼ)`**;
  `metricPolyRightDirac G` — the right Dirac operator `f ↦ ∑ₖ (∂ₖ f) eᵏ`;
* `metricPolyDirac_metricPolyDirac` — **`∂² = −Δ_g`**; `metricPolyPosition_metricPolyPosition` —
  **`x² = −‖x‖²`**; `metricPolyPosition_metricPolyDirac` — **`x∂ = −E − Γ`** (2.5);
* `metricFischerPairing G R S` — `R†(g^{1j}∂ⱼ, …, g^{mj}∂ⱼ)[S]` at `0`: the substitution
  `xᵏ ↦ gᵏʲXⱼ` (`cliffordLinearSubst G⁻¹`) followed by the Euclidean Fischer form
  `cliffordFischerInner` (`Xⱼ ↦ ∂ⱼ`); `metricFischerInner G R S` its scalar part, **the Fischer
  inner product**;
* `metricSubst G` — **the transfer** `f ↦ f ∘ B` (`metricSubstEquiv`, a linear equivalence), which
  carries the Euclidean operators to the metric ones (`metricPolyDirac_metricSubst`,
  `metricPolyPosition_metricSubst`, `polynomialEuler_metricSubst`, …), preserves homogeneity
  (`metricSubst_mem_homogeneous_iff`) and the Fischer form
  (`metricFischerPairing_metricSubst`), the last through the adjointness of a linear substitution,
  `⟨p ∘ C, q⟩ = ⟨p, q ∘ Cᵀ⟩` (`fischerInner_scalarLinearSubst`);
* `metricFischerInner_self_pos` — **the Fischer inner product is positive definite**;
  `metricFischerPairing_metricPolyPosition` — **`(xR, S) = −(R, ∂S)`** (2.4).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis MvPolynomial

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Linear substitutions: identity, inverse, Euler operator -/

theorem matrixMul_eq_mul (A B : Matrix (Fin m) (Fin m) ℝ) : matrixMul A B = A * B := by
  funext j l
  simp [matrixMul, Matrix.mul_apply]

/-- The substitution by the identity matrix is the identity. -/
theorem scalarLinearSubst_of_eq_one {A : Fin m → Fin m → ℝ}
    (hA : ∀ j k, A j k = if j = k then 1 else 0) (p : MvPolynomial (Fin m) ℝ) :
    scalarLinearSubst A p = p := by
  have h : scalarLinearSubst A = AlgHom.id ℝ _ := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [scalarLinearSubst_X]
    simp [hA]
  rw [h, AlgHom.id_apply]

theorem cliffordLinearSubst_of_eq_one {A : Fin m → Fin m → ℝ}
    (hA : ∀ j k, A j k = if j = k then 1 else 0) (f : CliffordPolynomial m) :
    cliffordLinearSubst A f = f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change cliffordLinearSubst _ (CliffordPolynomial.tmul a p) = _
      rw [cliffordLinearSubst_tmul, scalarLinearSubst_of_eq_one hA]
  | add f g hf hg => rw [map_add, hf, hg]

/-- Real scalars move through a substitution. -/
theorem cliffordLinearSubst_real_smul (A : Fin m → Fin m → ℝ) (c : ℝ) (f : CliffordPolynomial m) :
    cliffordLinearSubst A (c • f) = c • cliffordLinearSubst A f :=
  LinearMap.map_smul_of_tower _ c f

/-- **The Euler operator commutes with a linear substitution**: a substitution preserves the
degree. -/
theorem polynomialEuler_cliffordLinearSubst (A : Fin m → Fin m → ℝ) (f : CliffordPolynomial m) :
    polynomialEuler (cliffordLinearSubst A f) = cliffordLinearSubst A (polynomialEuler f) := by
  rw [polynomialEuler_eq_sum, polynomialEuler_eq_sum, map_sum]
  simp only [polynomialPartialDerivative_cliffordLinearSubst, map_sum,
    cliffordLinearSubst_coordinateMultiplication]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.map_smul_of_tower]

/-- Substitutions commute with right multiplication. -/
theorem cliffordLinearSubst_polynomialRightMul (A : Fin m → Fin m → ℝ)
    (a : EuclideanCliffordAlgebra m) (f : CliffordPolynomial m) :
    cliffordLinearSubst A (polynomialRightMul a f) =
      polynomialRightMul a (cliffordLinearSubst A f) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p => rfl
  | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]

/-! ## The adjoint of a substitution for the Fischer form -/

theorem constantCoeff_scalarLinearSubst (A : Fin m → Fin m → ℝ) (p : MvPolynomial (Fin m) ℝ) :
    constantCoeff (scalarLinearSubst A p) = constantCoeff p := by
  have h : (constantCoeff : MvPolynomial (Fin m) ℝ →+* ℝ).comp
      (scalarLinearSubst A : MvPolynomial (Fin m) ℝ →+* MvPolynomial (Fin m) ℝ) =
      constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro j; simp [scalarLinearSubst_X]
  exact congrArg (fun T : MvPolynomial (Fin m) ℝ →+* ℝ => T p) h

theorem fischerInner_C_left (r : ℝ) (q : MvPolynomial (Fin m) ℝ) :
    fischerInner (C r) q = r * constantCoeff q := by
  by_cases hr : r = 0
  · subst hr
    simp [fischerInner]
  · rw [fischerInner, MvPolynomial.support_C]
    simp [hr, fischerWeight, MvPolynomial.coeff_C, constantCoeff_eq]

/-- **The adjoint of a linear substitution**: `⟨p ∘ C, q⟩ = ⟨p, q ∘ Cᵀ⟩` for the Fischer form. -/
theorem fischerInner_scalarLinearSubst (A : Fin m → Fin m → ℝ) (p q : MvPolynomial (Fin m) ℝ) :
    fischerInner (scalarLinearSubst A p) q =
      fischerInner p (scalarLinearSubst (fun j k => A k j) q) := by
  induction p using MvPolynomial.induction_on generalizing q with
  | C r =>
      rw [scalarLinearSubst_C, fischerInner_C_left, fischerInner_C_left,
        constantCoeff_scalarLinearSubst]
  | add p₁ p₂ h₁ h₂ =>
      rw [map_add, fischerInner_add_left, fischerInner_add_left, h₁, h₂]
  | mul_X p k hp =>
      have hT : pderiv k (scalarLinearSubst (fun j k => A k j) q) =
          scalarLinearSubst (fun j k => A k j) (∑ l, A k l • pderiv l q) := by
        rw [pderiv_scalarLinearSubst, map_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_smul, MvPolynomial.smul_eq_C_mul]
      conv_rhs => rw [mul_comm p, fischerInner_X_mul, hT, ← hp]
      rw [map_mul, scalarLinearSubst_X, Finset.mul_sum, fischerInner_sum_left,
        fischerInner_sum_right]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show scalarLinearSubst A p * (C (A k l) * X l) =
          A k l • (X l * scalarLinearSubst A p) by rw [MvPolynomial.smul_eq_C_mul]; ring,
        fischerInner_smul_left, fischerInner_X_mul, fischerInner_smul_right]

/-- **The adjoint of a linear substitution** on Clifford polynomials. -/
theorem cliffordFischerInner_cliffordLinearSubst (A : Fin m → Fin m → ℝ)
    (f g : CliffordPolynomial m) :
    cliffordFischerInner (cliffordLinearSubst A f) g =
      cliffordFischerInner f (cliffordLinearSubst (fun j k => A k j) g) := by
  induction f using TensorProduct.inductionOn with
  | add f₁ f₂ h₁ h₂ =>
      rw [map_add, cliffordFischerInner_add_left, cliffordFischerInner_add_left, h₁, h₂]
  | tmul a p =>
      induction g using TensorProduct.inductionOn with
      | add g₁ g₂ h₁ h₂ =>
          rw [map_add, cliffordFischerInner_add_right, cliffordFischerInner_add_right, h₁, h₂]
      | tmul b q =>
          change cliffordFischerInner (cliffordLinearSubst A (CliffordPolynomial.tmul a p))
              (CliffordPolynomial.tmul b q) = cliffordFischerInner (CliffordPolynomial.tmul a p)
              (cliffordLinearSubst _ (CliffordPolynomial.tmul b q))
          rw [cliffordLinearSubst_tmul, cliffordLinearSubst_tmul, cliffordFischerInner_tmul,
            cliffordFischerInner_tmul, fischerInner_scalarLinearSubst]

/-! ## The two bases against the orthonormal generators -/

/-- `B G⁻¹ Bᵀ = 1` for `B = metricFactor G`. -/
theorem metricFactor_mul_inv_mul_transpose_eq_one {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) : metricFactor G * G⁻¹ * (metricFactor G)ᵀ = 1 := by
  have hU : IsUnit (metricFactor G).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  have hUT : IsUnit (metricFactor G)ᵀ.det := by rwa [det_transpose]
  rw [show G⁻¹ = ((metricFactor G)ᵀ * metricFactor G)⁻¹ by
      rw [metricFactor_transpose_mul_self hG], Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hU, Matrix.one_mul, nonsing_inv_mul _ hUT]

/-- `∑ₖ Bⱼₖ eᵏ = εⱼ`, the `j`th orthonormal generator. -/
theorem sum_metricFactor_smul_metricDualBasis_eq {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (j : Fin m) :
    ∑ k, metricFactor G j k • metricDualBasis G k =
      CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j) := by
  have hv : ∀ v : Fin m → ℝ, ∑ k, v k • (Pi.single k 1 : Fin m → ℝ) = v := fun v => by
    ext i; simp [Pi.single_apply]
  have h1 : ∑ k, metricFactor G j k • (metricFactor G *ᵥ (G⁻¹ *ᵥ Pi.single k 1)) =
      (metricFactor G * G⁻¹ * (metricFactor G)ᵀ) *ᵥ Pi.single j 1 := by
    rw [← Matrix.mulVec_mulVec, ← hv ((metricFactor G)ᵀ *ᵥ Pi.single j 1), mulVec_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulVec_smul, mulVec_mulVec]
    congr 1
    simp [mulVec, dotProduct, Pi.single_apply]
  simp only [metricDualBasis, metricVector, ← map_smul, ← map_sum]
  rw [h1, metricFactor_mul_inv_mul_transpose_eq_one hG, one_mulVec]
  rfl

/-- `eₖ = ∑ⱼ Bⱼₖ εⱼ`. -/
theorem metricBasis_eq_sum_metricFactor (G : Matrix (Fin m) (Fin m) ℝ) (k : Fin m) :
    metricBasis G k = ∑ j, metricFactor G j k •
      CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j) := by
  simp only [metricBasis, metricVector, ← map_smul, ← map_sum]
  congr 1
  ext i
  simp [mulVec, dotProduct, Pi.single_apply, standardBasisVector, Finset.sum_apply]

/-! ## The metric operators on polynomials -/

/-- **The Dirac operator** `∂ = ∑ₖ eᵏ ∂ₓₖ` on Clifford polynomials. -/
def metricPolyDirac (G : Matrix (Fin m) (Fin m) ℝ) :
    CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  ∑ k, metricDualBasis G k • (polynomialPartialDerivative k).restrictScalars ℝ

theorem metricPolyDirac_apply (G : Matrix (Fin m) (Fin m) ℝ) (f : CliffordPolynomial m) :
    metricPolyDirac G f = ∑ k, metricDualBasis G k • polynomialPartialDerivative k f := by
  simp [metricPolyDirac]

/-- **The vector variable** `x = ∑ⱼ eⱼ xʲ`, as the multiplication operator. -/
def metricPolyPosition (G : Matrix (Fin m) (Fin m) ℝ) :
    CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  ∑ j, metricBasis G j • (polynomialCoordinateMultiplication j).restrictScalars ℝ

theorem metricPolyPosition_apply (G : Matrix (Fin m) (Fin m) ℝ) (f : CliffordPolynomial m) :
    metricPolyPosition G f = ∑ j, metricBasis G j • polynomialCoordinateMultiplication j f := by
  simp [metricPolyPosition]

/-! ## The transfer `f ↦ f ∘ B` -/

/-- **The transfer** `f ↦ f ∘ B`, `B = metricFactor G`, `BᵀB = G`: the substitution
`xʲ ↦ ∑ₖ Bⱼₖ xᵏ`. -/
def metricSubst (G : Matrix (Fin m) (Fin m) ℝ) :
    CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] CliffordPolynomial m :=
  cliffordLinearSubst fun j k => metricFactor G j k

theorem metricSubst_cliffordLinearSubst_inv {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricSubst G (cliffordLinearSubst (fun j k => (metricFactor G)⁻¹ j k) f) = f := by
  have hU : IsUnit (metricFactor G).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  rw [metricSubst, cliffordLinearSubst_comp]
  refine cliffordLinearSubst_of_eq_one (fun j k => ?_) f
  have h := congrFun (congrFun (nonsing_inv_mul _ hU) j) k
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [matrixMul] using h

theorem cliffordLinearSubst_inv_metricSubst {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    cliffordLinearSubst (fun j k => (metricFactor G)⁻¹ j k) (metricSubst G f) = f := by
  have hU : IsUnit (metricFactor G).det := isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)
  rw [metricSubst, cliffordLinearSubst_comp]
  refine cliffordLinearSubst_of_eq_one (fun j k => ?_) f
  have h := congrFun (congrFun (mul_nonsing_inv _ hU) j) k
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  simpa [matrixMul] using h

/-- **The transfer is a linear equivalence**, with inverse the substitution by `B⁻¹`. -/
def metricSubstEquiv {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    CliffordPolynomial m ≃ₗ[EuclideanCliffordAlgebra m] CliffordPolynomial m :=
  { metricSubst G with
    invFun := cliffordLinearSubst (fun j k => (metricFactor G)⁻¹ j k)
    left_inv := cliffordLinearSubst_inv_metricSubst hG
    right_inv := metricSubst_cliffordLinearSubst_inv hG }

theorem metricSubstEquiv_apply {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) : metricSubstEquiv hG f = metricSubst G f := rfl

/-- Every Clifford polynomial is transferred from a Euclidean one. -/
theorem exists_metricSubst_eq {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) : ∃ f', metricSubst G f' = f :=
  ⟨_, metricSubst_cliffordLinearSubst_inv hG f⟩

theorem metricSubst_injective {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    Function.Injective (metricSubst G) :=
  (metricSubstEquiv hG).injective

theorem metricSubst_real_smul (G : Matrix (Fin m) (Fin m) ℝ) (c : ℝ) (f : CliffordPolynomial m) :
    metricSubst G (c • f) = c • metricSubst G f :=
  cliffordLinearSubst_real_smul _ c f

/-- **The transfer preserves the degree**: `f ∘ B ∈ 𝒫_k ⟺ f ∈ 𝒫_k`. -/
theorem metricSubst_mem_homogeneous_iff {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) {k : ℕ}
    {f : CliffordPolynomial m} :
    metricSubst G f ∈ homogeneousCliffordSubmodule m k ↔ f ∈ homogeneousCliffordSubmodule m k := by
  refine ⟨fun h => ?_, cliffordLinearSubst_mem_homogeneous _⟩
  rw [← cliffordLinearSubst_inv_metricSubst hG f]
  exact cliffordLinearSubst_mem_homogeneous _ h

/-- **The Euler operator under the transfer**: `E(f ∘ B) = (Ef) ∘ B`. -/
theorem polynomialEuler_metricSubst (G : Matrix (Fin m) (Fin m) ℝ) (f : CliffordPolynomial m) :
    polynomialEuler (metricSubst G f) = metricSubst G (polynomialEuler f) :=
  polynomialEuler_cliffordLinearSubst _ f

/-- **The Dirac operator under the transfer**: `∂(f ∘ B) = (∂_E f) ∘ B`, `∂_E` the Euclidean
Dirac operator. -/
theorem metricPolyDirac_metricSubst {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyDirac G (metricSubst G f) = metricSubst G (polynomialDirac f) := by
  rw [metricPolyDirac_apply, polynomialDirac_eq_sum, map_sum, metricSubst]
  simp only [polynomialPartialDerivative_cliffordLinearSubst, Finset.smul_sum, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_metricFactor_smul_metricDualBasis_eq hG j, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_assoc, smul_comm]

/-- **The vector variable under the transfer**: `x (f ∘ B) = (x_E f) ∘ B`. -/
theorem metricPolyPosition_metricSubst (G : Matrix (Fin m) (Fin m) ℝ)
    (f : CliffordPolynomial m) :
    metricPolyPosition G (metricSubst G f) = metricSubst G (polynomialPosition f) := by
  rw [metricPolyPosition_apply, metricSubst, cliffordLinearSubst_polynomialPosition]
  simp only [metricBasis_eq_sum_metricFactor, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_assoc, euclideanCliffordGenerator, smul_comm]

/-- **The right Dirac operator** `f ↦ ∑ₖ (∂ₖ f) eᵏ`. -/
def metricPolyRightDirac (G : Matrix (Fin m) (Fin m) ℝ) :
    CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  ∑ k, (polynomialRightMul (metricDualBasis G k)).comp
    ((polynomialPartialDerivative k).restrictScalars ℝ)

theorem metricPolyRightDirac_apply (G : Matrix (Fin m) (Fin m) ℝ) (f : CliffordPolynomial m) :
    metricPolyRightDirac G f =
      ∑ k, polynomialRightMul (metricDualBasis G k) (polynomialPartialDerivative k f) := by
  simp [metricPolyRightDirac]

/-- **The right Dirac operator under the transfer**. -/
theorem metricPolyRightDirac_metricSubst {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyRightDirac G (metricSubst G f) = metricSubst G (polynomialRightDirac f) := by
  rw [metricPolyRightDirac_apply, polynomialRightDirac_eq_sum, map_sum, metricSubst]
  simp only [polynomialPartialDerivative_cliffordLinearSubst, map_sum,
    cliffordLinearSubst_polynomialRightMul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_metricFactor_smul_metricDualBasis_eq hG j]
  induction (cliffordLinearSubst (fun j k => metricFactor G j k) (polynomialPartialDerivative j f))
    using TensorProduct.inductionOn with
  | tmul a p =>
      simp only [polynomialRightMul_tmul, LinearMap.map_smul_of_tower, Finset.mul_sum,
        TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [TensorProduct.smul_tmul', mul_smul_comm]
  | add f g hf hg => simp only [smul_add, map_add, Finset.sum_add_distrib, ← hf, ← hg]

/-! ## Symmetric contractions -/

/-- `(a − b) • f = a • f − b • f` for the left Clifford action. -/
theorem clifford_sub_smul (a b : EuclideanCliffordAlgebra m) (f : CliffordPolynomial m) :
    (a - b) • f = a • f - b • f :=
  eq_sub_of_add_eq (by rw [← add_smul, sub_add_cancel])

/-- **A symmetric contraction**: for Clifford numbers with `uⱼuₖ + uₖuⱼ = −2Mⱼₖ` and a symmetric
family `X`, `∑ⱼₖ uⱼuₖ Xⱼₖ = −∑ⱼₖ Mⱼₖ Xⱼₖ`. -/
theorem sum_smul_smul_of_anticomm {u : Fin m → EuclideanCliffordAlgebra m}
    {M : Fin m → Fin m → ℝ}
    (hu : ∀ j k, u j * u k + u k * u j = algebraMap ℝ _ (-2 * M j k))
    (X : Fin m → Fin m → CliffordPolynomial m) (hX : ∀ j k, X j k = X k j) :
    ∑ j, ∑ k, u j • u k • X j k = -∑ j, ∑ k, M j k • X j k := by
  set S := ∑ j, ∑ k, u j • u k • X j k
  have hswap : S = ∑ j, ∑ k, u k • u j • X j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hX]
  have h2 : S + S = ∑ j, ∑ k, (-2 * M j k) • X j k := by
    conv_lhs => arg 2; rw [hswap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_smul, ← mul_smul, ← add_smul, hu, algebraMap_smul]
  have h3 : (2 : ℝ) • S = (2 : ℝ) • -∑ j, ∑ k, M j k • X j k := by
    rw [two_smul, h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← neg_smul]
    congr 1
    ring
  exact smul_right_injective _ two_ne_zero h3

/-! ## The g-Laplacian, `‖x‖²` and the angular Dirac operator -/

/-- **The g-Laplacian** `Δ_g = ∑ⱼₖ gʲᵏ ∂ⱼ∂ₖ`. -/
def metricPolyLaplacian (G : Matrix (Fin m) (Fin m) ℝ) :
    CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  ∑ j, ∑ k, G⁻¹ j k • ((polynomialPartialDerivative j).comp
    (polynomialPartialDerivative k)).restrictScalars ℝ

theorem metricPolyLaplacian_apply (G : Matrix (Fin m) (Fin m) ℝ) (f : CliffordPolynomial m) :
    metricPolyLaplacian G f = ∑ j, ∑ k,
      G⁻¹ j k • polynomialPartialDerivative j (polynomialPartialDerivative k f) := by
  simp [metricPolyLaplacian]

/-- Multiplication by **`‖x‖² = ∑ⱼₖ gⱼₖ xʲxᵏ`**. -/
def metricPolyRadiusSq (G : Matrix (Fin m) (Fin m) ℝ) :
    CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  ∑ j, ∑ k, G j k • ((polynomialCoordinateMultiplication j).comp
    (polynomialCoordinateMultiplication k)).restrictScalars ℝ

theorem metricPolyRadiusSq_apply (G : Matrix (Fin m) (Fin m) ℝ) (f : CliffordPolynomial m) :
    metricPolyRadiusSq G f = ∑ j, ∑ k,
      G j k • polynomialCoordinateMultiplication j (polynomialCoordinateMultiplication k f) := by
  simp [metricPolyRadiusSq]

/-- **The angular Dirac operator** `Γ = −½ ∑ⱼₖ xʲ∂ₖ (eⱼeᵏ − eᵏeⱼ)`. -/
def metricPolyAngular (G : Matrix (Fin m) (Fin m) ℝ) :
    CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  -((1 / 2 : ℝ) • ∑ j, ∑ k, (metricBasis G j * metricDualBasis G k -
    metricDualBasis G k * metricBasis G j) • ((polynomialCoordinateMultiplication j).comp
      (polynomialPartialDerivative k)).restrictScalars ℝ)

theorem metricPolyAngular_apply (G : Matrix (Fin m) (Fin m) ℝ) (f : CliffordPolynomial m) :
    metricPolyAngular G f = -((1 / 2 : ℝ) • ∑ j, ∑ k, (metricBasis G j * metricDualBasis G k -
      metricDualBasis G k * metricBasis G j) •
        polynomialCoordinateMultiplication j (polynomialPartialDerivative k f)) := by
  simp [metricPolyAngular]

/-- **`∂² = −Δ_g`** on Clifford polynomials. -/
theorem metricPolyDirac_metricPolyDirac {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyDirac G (metricPolyDirac G f) = -metricPolyLaplacian G f := by
  rw [metricPolyDirac_apply, metricPolyLaplacian_apply]
  simp only [metricPolyDirac_apply, map_sum, map_smul, Finset.smul_sum]
  exact sum_smul_smul_of_anticomm (metricDualBasis_mul_add hG) _
    fun j k => polynomialPartialDerivative_comm_apply j k f

/-- **`x² = −‖x‖²`** on Clifford polynomials. -/
theorem metricPolyPosition_metricPolyPosition {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyPosition G (metricPolyPosition G f) = -metricPolyRadiusSq G f := by
  rw [metricPolyPosition_apply, metricPolyRadiusSq_apply]
  simp only [metricPolyPosition_apply, map_sum, map_smul, Finset.smul_sum]
  exact sum_smul_smul_of_anticomm (metricBasis_mul_add hG) _
    fun j k => polynomialCoordinateMultiplication_comm_apply j k f

/-- **(2.5)**: **`x∂ = −E − Γ`**. -/
theorem metricPolyPosition_metricPolyDirac {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyPosition G (metricPolyDirac G f) = -polynomialEuler f - metricPolyAngular G f := by
  rw [metricPolyPosition_apply, metricPolyAngular_apply, polynomialEuler_eq_sum]
  simp only [metricPolyDirac_apply, map_sum, map_smul, Finset.smul_sum, smul_smul]
  have key : ∀ j k, (metricBasis G j * metricDualBasis G k) •
      polynomialCoordinateMultiplication j (polynomialPartialDerivative k f) =
      (1 / 2 : ℝ) • ((metricBasis G j * metricDualBasis G k - metricDualBasis G k *
        metricBasis G j) • polynomialCoordinateMultiplication j (polynomialPartialDerivative k f))
        - (if j = k then (1 : ℝ) else 0) •
          polynomialCoordinateMultiplication j (polynomialPartialDerivative k f) := by
    intro j k
    have h := metricBasis_mul_dualBasis_add hG j k
    rw [show metricBasis G j * metricDualBasis G k - metricDualBasis G k * metricBasis G j =
      (2 : ℝ) • (metricBasis G j * metricDualBasis G k) - algebraMap ℝ _ (-2 * if j = k then 1
        else 0) by rw [← h, two_smul]; abel, clifford_sub_smul, algebraMap_smul, smul_assoc]
    set Y := polynomialCoordinateMultiplication j (polynomialPartialDerivative k f)
    set Z := (metricBasis G j * metricDualBasis G k) • Y
    rw [smul_sub, smul_smul, smul_smul]
    split_ifs <;> norm_num
  simp only [key, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [sub_neg_eq_add, neg_add_eq_sub]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp

/-- **The g-Laplacian under the transfer**: `Δ_g(f ∘ B) = (Δf) ∘ B`. -/
theorem metricPolyLaplacian_metricSubst {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyLaplacian G (metricSubst G f) = metricSubst G (polynomialLaplacian f) := by
  rw [← neg_neg (metricPolyLaplacian G _), ← metricPolyDirac_metricPolyDirac hG,
    metricPolyDirac_metricSubst hG, metricPolyDirac_metricSubst hG, polynomialDirac_sq, map_neg,
    neg_neg]

/-- **`‖x‖²` under the transfer**. -/
theorem metricPolyRadiusSq_metricSubst {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyRadiusSq G (metricSubst G f) = metricSubst G (polynomialRadiusSq f) := by
  rw [← neg_neg (metricPolyRadiusSq G _), ← metricPolyPosition_metricPolyPosition hG,
    metricPolyPosition_metricSubst, metricPolyPosition_metricSubst,
    polynomialPosition_sq_eq_neg_radiusSq, map_neg, neg_neg]

/-- **The angular Dirac operator under the transfer**: `Γ(f ∘ B) = (Γ_E f) ∘ B`. -/
theorem metricPolyAngular_metricSubst {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    metricPolyAngular G (metricSubst G f) = metricSubst G (polynomialAngular f) := by
  have h := metricPolyPosition_metricPolyDirac hG (metricSubst G f)
  rw [metricPolyDirac_metricSubst hG, metricPolyPosition_metricSubst,
    polynomialEuler_metricSubst] at h
  rw [polynomialAngular, map_sub, map_neg, h]
  abel

/-! ## The Fischer inner product -/

/-- **The Fischer pairing** `R†(g^{1j}∂ⱼ, …, g^{mj}∂ⱼ)[S]` at `x = 0`: the substitution
`xᵏ ↦ gᵏʲXⱼ` in `R`, followed by the Euclidean pairing `cliffordFischerInner`, which is
`R†(∂)[S]` at `0` (`Xⱼ ↦ ∂ⱼ` and `eₖ ↦ −eₖ`). -/
def metricFischerPairing (G : Matrix (Fin m) (Fin m) ℝ) (R S : CliffordPolynomial m) :
    EuclideanCliffordAlgebra m :=
  cliffordFischerInner (cliffordLinearSubst (fun j k => G⁻¹ j k) R) S

/-- **The Fischer inner product** `(R, S) = [R†(g^{1j}∂ⱼ, …, g^{mj}∂ⱼ)[S]|ₓ₌₀]₀`. -/
def metricFischerInner (G : Matrix (Fin m) (Fin m) ℝ) (R S : CliffordPolynomial m) : ℝ :=
  cliffordScalarCoord m (metricFischerPairing G R S)

/-- **The Fischer pairing under the transfer**: `(R ∘ B, S ∘ B) = ⟨R, S⟩_E`, the Euclidean
Fischer pairing, since `B G⁻¹ Bᵀ = 1`. -/
theorem metricFischerPairing_metricSubst {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (R S : CliffordPolynomial m) :
    metricFischerPairing G (metricSubst G R) (metricSubst G S) = cliffordFischerInner R S := by
  rw [metricFischerPairing, metricSubst, cliffordLinearSubst_comp,
    cliffordFischerInner_cliffordLinearSubst, cliffordLinearSubst_comp]
  congr 1
  refine cliffordLinearSubst_of_eq_one (fun j l => ?_) S
  have h := congrFun (congrFun (metricFactor_mul_inv_mul_transpose_eq_one hG) j) l
  simp only [Matrix.mul_apply, Matrix.one_apply, transpose_apply] at h
  rw [← h]
  simp only [matrixMul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hG.inv.isHermitian.isSymm.apply k i]
  ring

theorem metricFischerInner_metricSubst {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (R S : CliffordPolynomial m) :
    metricFischerInner G (metricSubst G R) (metricSubst G S) =
      cliffordScalarCoord m (cliffordFischerInner R S) := by
  rw [metricFischerInner, metricFischerPairing_metricSubst hG]

/-- **The Fischer pairing is Hermitian**: `(S, R) = (R, S)†`. -/
theorem metricFischerPairing_comm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (R S : CliffordPolynomial m) :
    metricFischerPairing G S R = cliffordConj (metricFischerPairing G R S) := by
  obtain ⟨R', rfl⟩ := exists_metricSubst_eq hG R
  obtain ⟨S', rfl⟩ := exists_metricSubst_eq hG S
  rw [metricFischerPairing_metricSubst hG, metricFischerPairing_metricSubst hG,
    cliffordFischerInner_conj]

/-- **The Fischer inner product is symmetric**. -/
theorem metricFischerInner_comm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (R S : CliffordPolynomial m) :
    metricFischerInner G S R = metricFischerInner G R S := by
  rw [metricFischerInner, metricFischerPairing_comm hG, CliffordAnalysis.cliffordScalarCoord_cliffordConj,
    metricFischerInner]

/-- **The Fischer inner product is positive definite**. -/
theorem metricFischerInner_self_pos {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {R : CliffordPolynomial m} (hR : R ≠ 0) : 0 < metricFischerInner G R R := by
  obtain ⟨R', rfl⟩ := exists_metricSubst_eq hG R
  rw [metricFischerInner_metricSubst hG]
  exact cliffordScalarCoord_cliffordFischerInner_self_pos fun h => hR (by rw [h, map_zero])

theorem metricFischerInner_self_eq_zero_iff {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (R : CliffordPolynomial m) : metricFischerInner G R R = 0 ↔ R = 0 := by
  refine ⟨fun h => by_contra fun hR => (metricFischerInner_self_pos hG hR).ne' h, ?_⟩
  rintro rfl
  simp [metricFischerInner, metricFischerPairing]

/-- **(2.4)**: **`(xR, S) = −(R, ∂S)`**, `−∂` is the Fischer dual of `x`. -/
theorem metricFischerPairing_metricPolyPosition {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (R S : CliffordPolynomial m) :
    metricFischerPairing G (metricPolyPosition G R) S =
      -metricFischerPairing G R (metricPolyDirac G S) := by
  obtain ⟨R', rfl⟩ := exists_metricSubst_eq hG R
  obtain ⟨S', rfl⟩ := exists_metricSubst_eq hG S
  rw [metricPolyPosition_metricSubst, metricPolyDirac_metricSubst hG,
    metricFischerPairing_metricSubst hG, metricFischerPairing_metricSubst hG,
    cliffordFischerInner_polynomialPosition]

theorem metricFischerInner_metricPolyPosition {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (R S : CliffordPolynomial m) :
    metricFischerInner G (metricPolyPosition G R) S =
      -metricFischerInner G R (metricPolyDirac G S) := by
  rw [metricFischerInner, metricFischerPairing_metricPolyPosition hG, map_neg,
    metricFischerInner]

/-- **`−Δ_g` is the Fischer dual of `x²`**: `(x²R, S) = −(R, Δ_g S)`. -/
theorem metricFischerPairing_metricPolyPosition_sq {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (R S : CliffordPolynomial m) :
    metricFischerPairing G (metricPolyPosition G (metricPolyPosition G R)) S =
      -metricFischerPairing G R (metricPolyLaplacian G S) := by
  rw [metricFischerPairing_metricPolyPosition hG, metricFischerPairing_metricPolyPosition hG,
    neg_neg, metricPolyDirac_metricPolyDirac hG, metricFischerPairing, metricFischerPairing,
    cliffordFischerInner_neg_right]

/-! ## Fischer duality: `x ↦ −∂`, `x² ↦ −Δ_g`, and the split of `x∂` -/

/-- **The Fischer dual of `x = xʲeⱼ` is `−∂`**: `eⱼ ↦ −eⱼ`, `xʲ ↦ gʲᵏ∂ₖ` give
`−∑ⱼₖ gʲᵏ eⱼ ∂ₖ = −∑ₖ eᵏ∂ₖ`. -/
theorem metricFischerDual_position {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    ∑ j, ∑ k, G⁻¹ j k • (-metricBasis G j) • polynomialPartialDerivative k f =
      -metricPolyDirac G f := by
  rw [metricPolyDirac_apply, ← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [metricDualBasis_eq_sum hG, Finset.sum_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hG.inv.isHermitian.isSymm.apply j k, smul_assoc,
    show (-metricBasis G j) • polynomialPartialDerivative k f =
      -(metricBasis G j • polynomialPartialDerivative k f) from
      eq_neg_of_add_eq_zero_left (by rw [← add_smul, neg_add_cancel, zero_smul]), smul_neg]

/-- **The Fischer dual of `x² = −gⱼₖxʲxᵏ` is `−Δ_g`**: `gⱼₖ gʲⁱ gᵏˡ = gⁱˡ`. -/
theorem sum_metric_mul_inv_mul_inv {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) (i l : Fin m) :
    ∑ j, ∑ k, G j k * G⁻¹ j i * G⁻¹ k l = G⁻¹ i l := by
  have hdet : IsUnit G.det := isUnit_iff_ne_zero.2 (det_pos_of_posDef hG).ne'
  have h : (G⁻¹ * G * G⁻¹) i l = G⁻¹ i l := by rw [nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [Matrix.mul_apply] at h
  simp only [Matrix.mul_apply, Finset.sum_mul] at h
  rw [← h, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hG.inv.isHermitian.isSymm.apply i k]
  ring

/-- **Proposition 2.27**: the scalar part of the coefficients of `x∂`, `[eⱼeᵏ]₀ = −δⱼᵏ`. -/
theorem cliffordScalarCoord_metricBasis_mul_dualBasis {G : Matrix (Fin m) (Fin m) ℝ}
    (hG : G.PosDef) (j k : Fin m) :
    cliffordScalarCoord m (metricBasis G j * metricDualBasis G k) = -(if j = k then 1 else 0) := by
  have h := congrArg (cliffordScalarCoord m) (metricBasis_mul_dualBasis_add hG j k)
  rw [map_add, cliffordScalarCoord_mul_comm (metricDualBasis G k), Algebra.algebraMap_eq_smul_one,
    map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one] at h
  linarith

/-- **Proposition 2.27**: the coefficients `½(eⱼeᵏ − eᵏeⱼ)` of `x ∧ ∂ = −Γ` have no scalar part. -/
theorem cliffordScalarCoord_metricBasis_commutator (G : Matrix (Fin m) (Fin m) ℝ) (j k : Fin m) :
    cliffordScalarCoord m (metricBasis G j * metricDualBasis G k -
      metricDualBasis G k * metricBasis G j) = 0 := by
  rw [map_sub, cliffordScalarCoord_mul_comm, sub_self]

/-- **Proposition 2.27**: **`x • ∂ = ½∑ⱼₖ (eⱼeᵏ + eᵏeⱼ) xʲ∂ₖ = −E`**. -/
theorem metricPolyInnerPositionDirac {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (f : CliffordPolynomial m) :
    (1 / 2 : ℝ) • ∑ j, ∑ k, (metricBasis G j * metricDualBasis G k +
      metricDualBasis G k * metricBasis G j) •
        polynomialCoordinateMultiplication j (polynomialPartialDerivative k f) =
      -polynomialEuler f := by
  simp only [metricBasis_mul_dualBasis_add hG, algebraMap_smul]
  rw [polynomialEuler_eq_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp only [ite_true, mul_one, smul_smul]
  norm_num

end CliffordAnalysis
