/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MetricDirac
public import CliffordAnalysis.FunctionTheory.SphericalConjugatePotential
public import CliffordAnalysis.CKSmooth.ExponentialPlaneWave

/-!
# The metric dependent Euler and angular Dirac operators on functions

[BDeSS06f, §§2.4–2.6] at the level of functions `ℝᵐ → ℝ_{0,m}`, in the model of
`CliffordAnalysis/Euclidean/MetricClifford.lean` (`eₖ = metricBasis G k`,
`eᵏ = metricDualBasis G k`, `x = metricVector G x`), for a symmetric positive definite metric
tensor `G`:

* `metricRightDirac`, `MetricRightMonogenicOn` — the right Dirac operator `f ∂ = ∑ₖ (∂ₖf) eᵏ`;
  `metricCKDirac`, `MetricCKMonogenicOn` — the Cauchy–Riemann operator `∂_{x⁰} + ∂` on `ℝ^{m+1}`;
* `IsMetricInnerSphericalMonogenic`, `IsMetricOuterSphericalMonogenic` — solid inner and outer
  spherical monogenics;
* `metricNorm` (`r = ‖x‖`), `metricUnitVector` (`ω = x/r`), `metricRadialDeriv` (`∂_r`),
  `metricAngular` (`Γ = −xʲ∂ₖ eⱼ ∧ eᵏ`), `metricLaplaceBeltrami` (`Δ*_g = ((m − 2) − Γ)Γ`);
* `metricVector_mul_metricDirac` — **`x∂ = −E − Γ`**; `metricDirac_metricVector_mul` —
  **`∂x = −E − m + Γ`**; the eigenvalue and commutation relations of `Γ`, the spherical form
  `∂ = ω(∂_r + Γ/r)`, the factorization `Δ_g = (E + m − Γ)(1/‖x‖²)(E + Γ)` and the
  `g`-Laplace–Beltrami operator; the spherical transform between inner and outer spherical
  monogenics, transported from `Cl_{0,m}` along `x ↦ Bx`, `BᵀB = G`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝔞" => algebraMap ℝ (EuclideanCliffordAlgebra m)

/-! ## Definitions -/

/-- **The right Dirac operator** `f ∂ = ∑ₖ (∂ₓₖ f) eᵏ`. -/
def metricRightDirac (G : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  ∑ k, smoothPartial k f x * metricDualBasis G k

/-- **Right `g`-monogenic in `Ω`**: continuously differentiable with `f ∂ = 0` in `Ω`. -/
def MetricRightMonogenicOn (G : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (Ω : Set (EuclideanPoint m)) : Prop :=
  ContDiffOn ℝ 1 (cliffordCoordinates f) Ω ∧ ∀ x ∈ Ω, metricRightDirac G f x = 0

/-- **The Cauchy–Riemann operator** `∂_{x⁰} + ∂` on functions of `(x⁰, x) ∈ ℝ^{m+1}`. -/
def metricCKDirac (G : Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) (p : ℝ × EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  smoothCKTimeDerivative F p + metricDirac G (fun x => F (p.1, x)) p.2

/-- **Left `g`-monogenic in an open region of `ℝ^{m+1}`**: `(∂_{x⁰} + ∂) F = 0`. -/
def MetricCKMonogenicOn (G : Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) (Ω : Set (ℝ × EuclideanPoint m)) :
    Prop :=
  ContDiffOn ℝ 1 (ckCoordinates F) Ω ∧ ∀ p ∈ Ω, metricCKDirac G F p = 0

/-- **The right Cauchy–Riemann operator** `F∂_{x⁰} + F∂`. -/
def metricCKRightDirac (G : Matrix (Fin m) (Fin m) ℝ)
    (F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) (p : ℝ × EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  smoothCKTimeDerivative F p + metricRightDirac G (fun x => F (p.1, x)) p.2

/-- **The norm** `r = ‖x‖ = (gⱼₖxʲxᵏ)^{1/2}`. -/
def metricNorm (G : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanPoint m) : ℝ := √(metricSq G x)

/-- **The point `ω = x/r`** of the unit sphere `S^{m−1} = {‖ω‖ = 1}`, as a point of `ℝᵐ`. -/
def metricUnitPoint (G : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanPoint m) : EuclideanPoint m :=
  (metricNorm G x)⁻¹ • x

/-- **The Clifford vector `ω = x/r`**. -/
def metricUnitVector (G : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  metricVector G (metricUnitPoint G x)

/-- **The radial derivative** `∂_r f(x) = d/dt f(tω)` at `t = r`, `x = rω`. -/
def metricRadialDeriv (G : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  (𝔈).symm (deriv (fun t : ℝ => 𝔈 (f (t • metricUnitPoint G x))) (metricNorm G x))

/-- **The second radial derivative** `∂_r² f(x) = d²/dt² f(tω)` at `t = r`. -/
def metricRadialDeriv2 (G : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  (𝔈).symm (deriv (deriv fun t : ℝ => 𝔈 (f (t • metricUnitPoint G x))) (metricNorm G x))

/-- **The angular Dirac operator** `Γ = −½ xʲ ∂ₓₖ (eⱼeᵏ − eᵏeⱼ) = −xʲ∂ₓₖ eⱼ ∧ eᵏ`. -/
def metricAngular (G : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  -∑ j, ∑ k, x j • ((2 : ℝ)⁻¹ • (metricBasis G j * metricDualBasis G k -
    metricDualBasis G k * metricBasis G j) * smoothPartial k f x)

/-- **The `g`-Laplace–Beltrami operator** `Δ*_g = ((m − 2) − Γ)Γ`. -/
def metricLaplaceBeltrami (G : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  ((m : ℝ) - 2) • metricAngular G f x - metricAngular G (metricAngular G f) x

/-- **A solid inner spherical monogenic of order `k`**: (the realization of) a homogeneous
Clifford polynomial of degree `k`, left `g`-monogenic in `ℝᵐ`. -/
def IsMetricInnerSphericalMonogenic (G : Matrix (Fin m) (Fin m) ℝ) (k : ℕ)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) : Prop :=
  ∃ R ∈ homogeneousCliffordSubmodule m k, P = cliffordPolynomialRealize m R ∧
    ∀ x, metricDirac G P x = 0

/-- **A solid outer spherical monogenic of order `k`**: a smooth left `g`-monogenic function in
`ℝᵐ ∖ {0}`, homogeneous of degree `−(k + m − 1)` there. -/
def IsMetricOuterSphericalMonogenic (G : Matrix (Fin m) (Fin m) ℝ) (k : ℕ)
    (Q : EuclideanPoint m → EuclideanCliffordAlgebra m) : Prop :=
  CliffordSmoothOn Q {0}ᶜ ∧ (∀ x, x ≠ 0 → metricDirac G Q x = 0) ∧
    ∀ t : ℝ, 0 < t → ∀ y, y ≠ 0 → Q (t • y) = t ^ (-((k : ℝ) + m - 1)) • Q y

/-! ## Algebraic identities -/

variable {G : Matrix (Fin m) (Fin m) ℝ}

/-- `x ↦ x` as a linear map into `ℝ_{0,m}`. -/
def metricVectorLinear (G : Matrix (Fin m) (Fin m) ℝ) :
    EuclideanPoint m →ₗ[ℝ] EuclideanCliffordAlgebra m where
  toFun := metricVector G
  map_add' := metricVector_add G
  map_smul' := metricVector_smul G

theorem metricVectorLinear_apply (G : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanPoint m) :
    metricVectorLinear G x = metricVector G x := rfl

theorem isUnit_det_of_posDef (hG : G.PosDef) : IsUnit G.det :=
  hG.isUnit.map Matrix.detMonoidHom

/-- `⟨x, y⟩_g = ⟨y, x⟩_g`. -/
theorem dotProduct_mulVec_comm (hG : G.PosDef) (x y : Fin m → ℝ) :
    x ⬝ᵥ (G *ᵥ y) = y ⬝ᵥ (G *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm, hG.isHermitian.isSymm.eq]

/-- `∑ₖ (Gx)ₖ eᵏ = x`. -/
theorem sum_mulVec_smul_metricDualBasis (hG : G.PosDef) (x : EuclideanPoint m) :
    ∑ k, (G *ᵥ x) k • metricDualBasis G k = metricVector G x := by
  simp only [metricDualBasis, ← metricVector_smul, ← metricVector_sum]
  congr 1
  have hv : ∀ v : Fin m → ℝ, ∑ k, v k • (Pi.single k 1 : Fin m → ℝ) = v := fun v => by
    ext i; simp [Pi.single_apply]
  rw [show ∑ k, (G *ᵥ x) k • (G⁻¹ *ᵥ Pi.single k 1) = G⁻¹ *ᵥ (G *ᵥ x) by
    conv_rhs => rw [← hv (G *ᵥ x)]
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [mulVec_smul]]
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_of_posDef hG), one_mulVec]

/-- `eᵏx + xeᵏ = −2xᵏ`. -/
theorem metricDualBasis_mul_metricVector_add (hG : G.PosDef) (x : EuclideanPoint m)
    (k : Fin m) :
    metricDualBasis G k * metricVector G x + metricVector G x * metricDualBasis G k =
      𝔞 (-2 * x k) := by
  rw [metricDualBasis, metricVector_mul_add hG, metricInner, dotProduct_mulVec_comm hG,
    mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_of_posDef hG), one_mulVec]
  simp [dotProduct, Pi.single_apply]

/-- `eⱼeᵏ = eⱼ ∧ eᵏ − δⱼᵏ`, `eⱼ ∧ eᵏ = ½(eⱼeᵏ − eᵏeⱼ)`. -/
theorem metricBasis_mul_metricDualBasis (hG : G.PosDef) (j k : Fin m) :
    metricBasis G j * metricDualBasis G k =
      (2 : ℝ)⁻¹ • (metricBasis G j * metricDualBasis G k -
        metricDualBasis G k * metricBasis G j) + 𝔞 (-if j = k then 1 else 0) := by
  have h := metricBasis_mul_dualBasis_add hG j k
  have h2 : metricDualBasis G k * metricBasis G j =
      𝔞 (-2 * if j = k then 1 else 0) - metricBasis G j * metricDualBasis G k := by
    rw [← h]; abel
  rw [h2, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  module

/-- `∑ₖ eᵏ eₖ = −m`. -/
theorem sum_metricDualBasis_mul_metricBasis (hG : G.PosDef) :
    ∑ k, metricDualBasis G k * metricBasis G k = 𝔞 (-(m : ℝ)) := by
  have hsum : ∑ k, (metricBasis G k * metricDualBasis G k +
      metricDualBasis G k * metricBasis G k) = 𝔞 (-2 * m) := by
    simp only [metricBasis_mul_dualBasis_add hG, ↓reduceIte, ← map_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; ring
  -- the trace `∑ₖ eₖeᵏ = ∑ₖ eᵏeₖ`
  have hsym : ∑ k, metricBasis G k * metricDualBasis G k =
      ∑ k, metricDualBasis G k * metricBasis G k := by
    simp only [metricDualBasis_eq_sum hG, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hG.inv.isHermitian.isSymm.apply k l]
  rw [Finset.sum_add_distrib, hsym, ← two_smul ℝ] at hsum
  have := congrArg (fun a => (2 : ℝ)⁻¹ • a) hsum
  simp only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul] at this
  rw [this, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1; ring

/-! ## The operator identities `x∂ = −E − Γ` and `∂x = −E − m + Γ` -/

/-- **`x∂ = −E − Γ`** [BDeSS06f, (2.5)], at every point. -/
theorem metricVector_mul_metricDirac (hG : G.PosDef)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    metricVector G x * metricDirac G f x = -smoothEuler f x - metricAngular G f x := by
  rw [metricVector_eq_sum, metricDirac, Finset.sum_mul, smoothEuler, metricAngular,
    sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  have h : ∀ k, x j • metricBasis G j * (metricDualBasis G k * smoothPartial k f x) =
      x j • ((2 : ℝ)⁻¹ • (metricBasis G j * metricDualBasis G k -
        metricDualBasis G k * metricBasis G j) * smoothPartial k f x) +
      (if j = k then -(x j • smoothPartial k f x) else 0) := fun k => by
    conv_lhs => rw [smul_mul_assoc, ← mul_assoc, metricBasis_mul_metricDualBasis hG j k,
      add_mul, smul_add]
    congr 1
    split_ifs <;> simp
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  abel

/-- `E f = ∑ⱼ xʲ ∂ⱼ f`. -/
theorem smoothEuler_apply (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) : smoothEuler f x = ∑ j, x j • smoothPartial j f x := rfl

/-- **`∂(xf) = −Ef − mf + Γf`** [BDeSS06f, (2.6)], where `f` is differentiable. -/
theorem metricDirac_metricVector_mul (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricDirac G (fun y => metricVector G y * f y) x =
      -smoothEuler f x - (m : ℝ) • f x + metricAngular G f x := by
  have hpart : ∀ k, smoothPartial k (fun y => metricVector G y * f y) x =
      metricBasis G k * f x + metricVector G x * smoothPartial k f x := fun k => by
    have := smoothPartial_linearMul_apply k (metricVectorLinear G) hf
    simpa [metricVectorLinear_apply, metricBasis, standardBasisVector] using this
  have hsw : ∀ k, metricDualBasis G k * metricVector G x =
      𝔞 (-2 * x k) - metricVector G x * metricDualBasis G k := fun k => by
    rw [← metricDualBasis_mul_metricVector_add hG x k]; abel
  have h5 := metricVector_mul_metricDirac hG f x
  simp only [metricDirac, Finset.mul_sum, ← mul_assoc] at h5
  simp only [metricDirac, hpart, mul_add, ← mul_assoc, hsw, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, sum_metricDualBasis_mul_metricBasis hG, h5]
  have hE : ∑ k, 𝔞 (-2 * x k) * smoothPartial k f x = (-2 : ℝ) • smoothEuler f x := by
    rw [smoothEuler, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
  rw [hE, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  module

/-- **`x∂ + ∂x = −2E − m`** [BDeSS06f, (2.6)]. -/
theorem metricDirac_metricVector_mul_add (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricVector G x * metricDirac G f x + metricDirac G (fun y => metricVector G y * f y) x =
      -((2 : ℝ) • smoothEuler f x) - (m : ℝ) • f x := by
  rw [metricVector_mul_metricDirac hG, metricDirac_metricVector_mul hG hf]
  module

/-- **`E(xf) = xf + xEf`**, where `f` is differentiable. -/
theorem smoothEuler_metricVector_mul {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler (fun y => metricVector G y * f y) x =
      metricVector G x * f x + metricVector G x * smoothEuler f x := by
  have hpart : ∀ k, smoothPartial k (fun y => metricVector G y * f y) x =
      metricBasis G k * f x + metricVector G x * smoothPartial k f x := fun k => by
    have := smoothPartial_linearMul_apply k (metricVectorLinear G) hf
    simpa [metricVectorLinear_apply, metricBasis, standardBasisVector] using this
  simp only [smoothEuler, hpart, smul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_smul_comm]
  congr 1
  rw [metricVector_eq_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc]

/-! ## The norm and radial functions -/

theorem differentiable_metricSq (G : Matrix (Fin m) (Fin m) ℝ) :
    Differentiable ℝ (metricSq G) := by
  unfold metricSq
  simp only [dotProduct, mulVec]
  fun_prop

/-- The derivative of `‖x‖² = gⱼₖxʲxᵏ`: `v ↦ 2⟨v, x⟩_g`. -/
theorem fderiv_metricSq (hG : G.PosDef) (x v : EuclideanPoint m) :
    fderiv ℝ (metricSq G) x v = 2 * (v ⬝ᵥ (G *ᵥ x)) := by
  rw [← (differentiable_metricSq G x).lineDeriv_eq_fderiv, lineDeriv]
  have hexp : (fun t : ℝ => metricSq G (x + t • v)) = fun t =>
      metricSq G x + (t * (2 * (v ⬝ᵥ (G *ᵥ x))) + t ^ 2 * metricSq G v) := by
    funext t
    simp only [metricSq, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_mulVec_comm hG x v]
    ring
  rw [hexp]
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const (2 * (v ⬝ᵥ (G *ᵥ x)))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (metricSq G v))).const_add (metricSq G x)
  simpa using hd.deriv

theorem metricSq_pos_of_ne (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    0 < metricSq G x := metricSq_pos hG hx

theorem metricNorm_pos (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    0 < metricNorm G x := Real.sqrt_pos.2 (metricSq_pos hG hx)

theorem metricNorm_sq (hG : G.PosDef) (x : EuclideanPoint m) :
    metricNorm G x ^ 2 = metricSq G x := Real.sq_sqrt (metricSq_nonneg hG x)

theorem metricNorm_mul_self (hG : G.PosDef) (x : EuclideanPoint m) :
    metricNorm G x * metricNorm G x = metricSq G x := Real.mul_self_sqrt (metricSq_nonneg hG x)

theorem hasFDerivAt_metricNorm (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    HasFDerivAt (metricNorm G)
      ((1 / (2 * metricNorm G x)) • fderiv ℝ (metricSq G) x) x :=
  (differentiable_metricSq G x).hasFDerivAt.sqrt (metricSq_pos hG hx).ne'

theorem differentiableAt_metricNorm (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    DifferentiableAt ℝ (metricNorm G) x := (hasFDerivAt_metricNorm hG hx).differentiableAt

/-- The derivative of `r = ‖x‖`: `v ↦ ⟨v, x⟩_g / r`. -/
theorem fderiv_metricNorm (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0)
    (v : EuclideanPoint m) :
    fderiv ℝ (metricNorm G) x v = (v ⬝ᵥ (G *ᵥ x)) / metricNorm G x := by
  rw [(hasFDerivAt_metricNorm hG hx).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderiv_metricSq hG]
  have := (metricNorm_pos hG hx).ne'
  field_simp

/-- **`∂ⱼ r = gⱼₖxᵏ / r`** [BDeSS06f, Lemma 2.35 (i)]. -/
theorem fderiv_metricNorm_single (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0)
    (j : Fin m) :
    fderiv ℝ (metricNorm G) x (Pi.single j 1) = (∑ k, G j k * x k) / metricNorm G x := by
  rw [fderiv_metricNorm hG hx]
  congr 1
  simp [dotProduct, mulVec, Pi.single_apply]

/-- `∂ₖ (a ∘ u) = a(∂ₖu)` for a real function `u`. -/
theorem smoothPartial_algebraMap_comp {u : EuclideanPoint m → ℝ} {x : EuclideanPoint m}
    (hu : DifferentiableAt ℝ u x) (k : Fin m) :
    smoothPartial k (fun y => 𝔞 (u y)) x = 𝔞 (fderiv ℝ u x (Pi.single k 1)) := by
  have h := smoothPartial_linearMap_comp_apply (Algebra.linearMap ℝ
    (EuclideanCliffordAlgebra m)) hu k
  simpa [standardBasisVector] using h

/-- A real function whose gradient at `x` is `c Gx`: `∂ᵥu(x) = c⟨v, x⟩_g`. -/
def IsMetricRadialAt (G : Matrix (Fin m) (Fin m) ℝ) (u : EuclideanPoint m → ℝ)
    (c : ℝ) (x : EuclideanPoint m) : Prop :=
  DifferentiableAt ℝ u x ∧ ∀ v, fderiv ℝ u x v = c * (v ⬝ᵥ (G *ᵥ x))

/-- A function of `r` is radial: `u(r)` has `c = u'(r)/r`. -/
theorem isMetricRadialAt_comp_metricNorm (hG : G.PosDef) {u : ℝ → ℝ} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hu : DifferentiableAt ℝ u (metricNorm G x)) :
    IsMetricRadialAt G (fun y => u (metricNorm G y)) (deriv u (metricNorm G x) /
      metricNorm G x) x := by
  have h := hu.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_metricNorm hG hx)
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [show (fun y => u (metricNorm G y)) = u ∘ metricNorm G from rfl, h.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderiv_metricSq hG]
  have := (metricNorm_pos hG hx).ne'
  field_simp

/-- The coordinate derivatives of `u · h` for `u` radial. -/
theorem smoothPartial_radial_mul {u : EuclideanPoint m → ℝ} {c : ℝ}
    {x : EuclideanPoint m} (hu : IsMetricRadialAt G u c x)
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) (k : Fin m) :
    smoothPartial k (fun y => 𝔞 (u y) * h y) x =
      (c * (G *ᵥ x) k) • h x + 𝔞 (u x) * smoothPartial k h x := by
  have hu' : DifferentiableAt ℝ (cliffordCoordinates fun y => 𝔞 (u y)) x :=
    differentiableAt_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _) hu.1
  rw [smoothPartial_mul_apply k hu' hh, smoothPartial_algebraMap_comp hu.1, hu.2,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  congr 2
  simp [dotProduct, Pi.single_apply]

/-- `∂(u h) = c x h + u ∂h` for `u` radial. -/
theorem metricDirac_radial_mul (hG : G.PosDef) {u : EuclideanPoint m → ℝ} {c : ℝ}
    {x : EuclideanPoint m} (hu : IsMetricRadialAt G u c x)
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    metricDirac G (fun y => 𝔞 (u y) * h y) x =
      c • (metricVector G x * h x) + 𝔞 (u x) * metricDirac G h x := by
  simp only [metricDirac, smoothPartial_radial_mul hu hh, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1
  · rw [← sum_mulVec_smul_metricDualBasis hG, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_assoc, ← mul_assoc, Algebra.commutes]

/-- `E(u h) = c‖x‖² h + u E h` for `u` radial. -/
theorem smoothEuler_radial_mul {u : EuclideanPoint m → ℝ} {c : ℝ}
    {x : EuclideanPoint m} (hu : IsMetricRadialAt G u c x)
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    smoothEuler (fun y => 𝔞 (u y) * h y) x =
      (c * metricSq G x) • h x + 𝔞 (u x) * smoothEuler h x := by
  simp only [smoothEuler, smoothPartial_radial_mul hu hh, smul_add, Finset.sum_add_distrib,
    Finset.mul_sum, mul_smul_comm, smul_smul]
  congr 1
  rw [← Finset.sum_smul]
  congr 1
  simp only [metricSq, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **`Γ` commutes with radial functions**: `Γ(u h) = u Γh`. -/
theorem metricAngular_radial_mul (hG : G.PosDef) {u : EuclideanPoint m → ℝ} {c : ℝ}
    {x : EuclideanPoint m} (hu : IsMetricRadialAt G u c x)
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hh : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    metricAngular G (fun y => 𝔞 (u y) * h y) x = 𝔞 (u x) * metricAngular G h x := by
  have h1 := metricVector_mul_metricDirac hG (fun y => 𝔞 (u y) * h y) x
  have h2 := metricVector_mul_metricDirac hG h x
  rw [metricDirac_radial_mul hG hu hh, smoothEuler_radial_mul hu hh, mul_add,
    mul_smul_comm, ← mul_assoc, metricVector_mul_self hG, ← mul_assoc,
    ← Algebra.commutes, mul_assoc, h2] at h1
  have h3 : metricAngular G (fun y => 𝔞 (u y) * h y) x =
      -((c * metricSq G x) • h x + 𝔞 (u x) * smoothEuler h x) -
        (c • (𝔞 (-metricSq G x) * h x) + 𝔞 (u x) * (-smoothEuler h x - metricAngular G h x)) := by
    rw [h1]; abel
  rw [h3, Algebra.algebraMap_eq_smul_one (-metricSq G x), smul_mul_assoc, one_mul, mul_sub,
    mul_neg, smul_smul]
  have : c * -metricSq G x = -(c * metricSq G x) := by ring
  rw [this, neg_smul]
  abel

/-! ## [BDeSS06f, Lemmas 2.35–2.36]: derivatives of `r` -/

/-- **`∂r = x/r`** [BDeSS06f, Lemma 2.35 (ii)]. -/
theorem metricDirac_metricNorm (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricDirac G (fun y => 𝔞 (metricNorm G y)) x =
      (metricNorm G x)⁻¹ • metricVector G x := by
  simp only [metricDirac, smoothPartial_algebraMap_comp (differentiableAt_metricNorm hG hx),
    fderiv_metricNorm hG hx]
  rw [← sum_mulVec_smul_metricDualBasis hG, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul]
  congr 1
  simp [dotProduct, Pi.single_apply, div_eq_inv_mul]

/-- **`E r = r`** [BDeSS06f, Lemma 2.36 (i)]. -/
theorem smoothEuler_metricNorm (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothEuler (fun y => 𝔞 (metricNorm G y)) x = 𝔞 (metricNorm G x) := by
  simp only [smoothEuler, smoothPartial_algebraMap_comp (differentiableAt_metricNorm hG hx),
    fderiv_metricNorm hG hx, Algebra.smul_def, ← map_mul, ← map_sum]
  congr 1
  have hr := (metricNorm_pos hG hx).ne'
  have hs : ∀ i, Pi.single i 1 ⬝ᵥ (G *ᵥ x) = (G *ᵥ x) i := fun i => by
    simp [dotProduct, Pi.single_apply]
  simp only [hs, mul_div_assoc', ← Finset.sum_div]
  rw [show ∑ i, x i * (G *ᵥ x) i = metricSq G x from rfl, ← metricNorm_mul_self hG]
  field_simp

/-- **`x∂r = −r`** [BDeSS06f, Lemma 2.36 (ii)]. -/
theorem metricVector_mul_metricDirac_metricNorm (hG : G.PosDef) {x : EuclideanPoint m}
    (hx : x ≠ 0) :
    metricVector G x * metricDirac G (fun y => 𝔞 (metricNorm G y)) x = -𝔞 (metricNorm G x) := by
  rw [metricDirac_metricNorm hG hx, mul_smul_comm, metricVector_mul_self hG,
    ← metricNorm_mul_self hG, Algebra.smul_def, ← map_mul, ← map_neg]
  congr 1
  have hr := (metricNorm_pos hG hx).ne'
  field_simp

/-- **`Γr = 0`** [BDeSS06f, Lemma 2.36 (iii)]: `Γ` acts only on the angular co-ordinates. -/
theorem metricAngular_metricNorm (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricAngular G (fun y => 𝔞 (metricNorm G y)) x = 0 := by
  have h := metricVector_mul_metricDirac hG (fun y => 𝔞 (metricNorm G y)) x
  rw [metricVector_mul_metricDirac_metricNorm hG hx, smoothEuler_metricNorm hG hx] at h
  exact sub_eq_self.mp h.symm

/-! ## [BDeSS06f, Proposition 2.43 (ii), Lemma 2.42, Proposition 2.43 (i)] -/

/-- **`Γx = x(m − 1 − Γ)`** [BDeSS06f, Proposition 2.43 (ii)], where `f` is differentiable. -/
theorem metricAngular_metricVector_mul (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricAngular G (fun y => metricVector G y * f y) x =
      metricVector G x * (((m : ℝ) - 1) • f x - metricAngular G f x) := by
  have h5 := metricVector_mul_metricDirac hG (fun y => metricVector G y * f y) x
  rw [metricDirac_metricVector_mul hG hf, smoothEuler_metricVector_mul hf] at h5
  have : metricAngular G (fun y => metricVector G y * f y) x =
      -(metricVector G x * f x + metricVector G x * smoothEuler f x) -
        metricVector G x * (-smoothEuler f x - (m : ℝ) • f x + metricAngular G f x) := by
    rw [h5]; abel
  rw [this, mul_sub, mul_smul_comm, sub_smul, one_smul]
  simp only [mul_add, mul_sub, mul_neg, mul_smul_comm]
  abel

theorem metricUnitVector_eq (G : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanPoint m) :
    metricUnitVector G x = 𝔞 ((metricNorm G x)⁻¹) * metricVector G x := by
  rw [metricUnitVector, metricUnitPoint, metricVector_smul, Algebra.smul_def]

theorem metricUnitVector_mul_self (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricUnitVector G x * metricUnitVector G x = -1 := by
  rw [metricUnitVector, metricVector_mul_self hG, metricUnitPoint, metricSq_smul,
    ← metricNorm_mul_self hG]
  have hr := (metricNorm_pos hG hx).ne'
  rw [show (metricNorm G x)⁻¹ ^ 2 * (metricNorm G x * metricNorm G x) = 1 by field_simp,
    map_neg, map_one]

theorem isMetricRadialAt_inv (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    IsMetricRadialAt G (fun y => (metricNorm G y)⁻¹)
      (deriv (fun t : ℝ => t⁻¹) (metricNorm G x) / metricNorm G x) x :=
  isMetricRadialAt_comp_metricNorm hG hx
    (differentiableAt_inv (metricNorm_pos hG hx).ne')

/-- **`Γω = ω(m − 1 − Γ)`** [BDeSS06f, Proposition 2.43 (i)], in `ℝᵐ ∖ {0}`. -/
theorem metricAngular_metricUnitVector_mul (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricAngular G (fun y => metricUnitVector G y * f y) x =
      metricUnitVector G x * (((m : ℝ) - 1) • f x - metricAngular G f x) := by
  have hxf : DifferentiableAt ℝ (cliffordCoordinates fun y => metricVector G y * f y) x :=
    differentiableAt_cliffordCoordinates_mul
      (differentiableAt_cliffordCoordinates_linearMap (metricVectorLinear G) x) hf
  have hfun : (fun y => metricUnitVector G y * f y) =
      fun y => 𝔞 ((metricNorm G y)⁻¹) * (metricVector G y * f y) := by
    funext y; rw [metricUnitVector_eq, mul_assoc]
  rw [hfun, metricAngular_radial_mul hG (isMetricRadialAt_inv hG hx) hxf,
    metricAngular_metricVector_mul hG hf, ← mul_assoc, ← metricUnitVector_eq]

/-- **`Γ[ω] = (m − 1)ω`** [BDeSS06f, Lemma 2.42], in `ℝᵐ ∖ {0}`. -/
theorem metricAngular_metricUnitVector (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricAngular G (metricUnitVector G) x = ((m : ℝ) - 1) • metricUnitVector G x := by
  have h := metricAngular_metricUnitVector_mul hG (f := fun _ => 1) hx
    (differentiableAt_const _)
  have h0 : metricAngular G (fun _ => (1 : EuclideanCliffordAlgebra m)) x = 0 := by
    simp [metricAngular, smoothPartial_const]
  simp only [mul_one, h0, sub_zero, mul_smul_comm] at h
  exact h

/-! ## [BDeSS06f, Propositions 2.40–2.41]: spherical co-ordinates -/

theorem metricNorm_smul_metricUnitPoint (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricNorm G x • metricUnitPoint G x = x := by
  rw [metricUnitPoint, smul_smul, mul_inv_cancel₀ (metricNorm_pos hG hx).ne', one_smul]

/-- The radial derivative as a directional derivative: `∂_r f(x) = Df(x)[x/r]`. -/
theorem metricRadialDeriv_eq (hG : G.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hx : x ≠ 0) (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricRadialDeriv G f x =
      (𝔈).symm (fderiv ℝ (cliffordCoordinates f) x (metricUnitPoint G x)) := by
  have hd : HasDerivAt (fun t : ℝ => cliffordCoordinates f (t • metricUnitPoint G x))
      (fderiv ℝ (cliffordCoordinates f) x (metricUnitPoint G x)) (metricNorm G x) :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq (metricNorm G x)
      (((hasDerivAt_id _).smul_const (metricUnitPoint G x)).congr_deriv (one_smul ℝ _))
      (metricNorm_smul_metricUnitPoint hG hx).symm
  rw [metricRadialDeriv, ← hd.deriv]
  rfl

/-- **`E = r∂_r`** [BDeSS06f, Proposition 2.40], in `ℝᵐ ∖ {0}`. -/
theorem smoothEuler_eq_metricNorm_smul_metricRadialDeriv (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothEuler f x = metricNorm G x • metricRadialDeriv G f x := by
  apply (𝔈).injective
  rw [cliffordCoordinates_smoothEuler_apply hf, metricRadialDeriv_eq hG hx hf, map_smul,
    LinearEquiv.apply_symm_apply, ← map_smul, metricNorm_smul_metricUnitPoint hG hx]

/-- **`ω∂ = −(∂_r + Γ/r)`** [BDeSS06f, proof of Proposition 2.41], in `ℝᵐ ∖ {0}`. -/
theorem metricUnitVector_mul_metricDirac (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricUnitVector G x * metricDirac G f x =
      -(metricRadialDeriv G f x + (metricNorm G x)⁻¹ • metricAngular G f x) := by
  have hr := (metricNorm_pos hG hx).ne'
  rw [metricUnitVector_eq, mul_assoc, metricVector_mul_metricDirac hG,
    smoothEuler_eq_metricNorm_smul_metricRadialDeriv hG hx hf, ← Algebra.smul_def, smul_sub,
    smul_neg, smul_smul, inv_mul_cancel₀ hr, one_smul]
  abel

/-- **`∂ = ω(∂_r + Γ/r)`** [BDeSS06f, Proposition 2.41], in `ℝᵐ ∖ {0}`. -/
theorem metricDirac_eq_metricUnitVector_mul (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} (hx : x ≠ 0)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricDirac G f x = metricUnitVector G x *
      (metricRadialDeriv G f x + (metricNorm G x)⁻¹ • metricAngular G f x) := by
  rw [← neg_neg (metricRadialDeriv G f x + _), ← metricUnitVector_mul_metricDirac hG hx hf,
    mul_neg, ← mul_assoc, metricUnitVector_mul_self hG hx, neg_one_mul, neg_neg]

/-! ## Linearity, regularity and locality -/

theorem metricDirac_add_apply {u v : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hv : DifferentiableAt ℝ (cliffordCoordinates v) x) :
    metricDirac G (fun y => u y + v y) x = metricDirac G u x + metricDirac G v x := by
  simp only [metricDirac, smoothPartial_add_apply _ hu hv, mul_add, Finset.sum_add_distrib]

theorem smoothPartial_const_smul_apply (k : Fin m) (c : ℝ)
    (u : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    smoothPartial k (fun y => c • u y) x = c • smoothPartial k u x := by
  simp only [smoothPartial, map_smul]
  rw [← map_smul]
  congr 1
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field']

theorem metricDirac_smul_apply (c : ℝ) (u : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) :
    metricDirac G (fun y => c • u y) x = c • metricDirac G u x := by
  simp only [metricDirac, Finset.smul_sum, smoothPartial_const_smul_apply, mul_smul_comm]

theorem smoothEuler_smul_apply (c : ℝ) (u : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) :
    smoothEuler (fun y => c • u y) x = c • smoothEuler u x := by
  simp only [smoothEuler, Finset.smul_sum, smoothPartial_const_smul_apply, smul_comm c]

theorem metricAngular_add_apply (hG : G.PosDef)
    {u v : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hv : DifferentiableAt ℝ (cliffordCoordinates v) x) :
    metricAngular G (fun y => u y + v y) x = metricAngular G u x + metricAngular G v x := by
  have h1 := metricVector_mul_metricDirac hG (fun y => u y + v y) x
  rw [metricDirac_add_apply hu hv, smoothEuler_add_apply hu hv, mul_add,
    metricVector_mul_metricDirac hG, metricVector_mul_metricDirac hG] at h1
  have : metricAngular G (fun y => u y + v y) x =
      -(smoothEuler u x + smoothEuler v x) -
        (-smoothEuler u x - metricAngular G u x + (-smoothEuler v x - metricAngular G v x)) := by
    rw [h1]; abel
  rw [this]; abel

theorem metricAngular_smul_apply (hG : G.PosDef) (c : ℝ)
    (u : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    metricAngular G (fun y => c • u y) x = c • metricAngular G u x := by
  have h1 := metricVector_mul_metricDirac hG (fun y => c • u y) x
  rw [metricDirac_smul_apply, smoothEuler_smul_apply, mul_smul_comm,
    metricVector_mul_metricDirac hG] at h1
  have : metricAngular G (fun y => c • u y) x =
      -(c • smoothEuler u x) - c • (-smoothEuler u x - metricAngular G u x) := by
    rw [h1]; abel
  rw [this]; module

theorem metricAngular_sub_apply (hG : G.PosDef)
    {u v : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hv : DifferentiableAt ℝ (cliffordCoordinates v) x) :
    metricAngular G (fun y => u y - v y) x = metricAngular G u x - metricAngular G v x := by
  have hv' : DifferentiableAt ℝ (cliffordCoordinates fun y => (-1 : ℝ) • v y) x := by
    have : cliffordCoordinates (fun y => (-1 : ℝ) • v y) = (-1 : ℝ) • cliffordCoordinates v := by
      funext y; simp
    rw [this]; exact hv.const_smul _
  have := metricAngular_add_apply hG hu hv'
  rw [metricAngular_smul_apply hG, neg_one_smul, ← sub_eq_add_neg] at this
  simpa only [neg_one_smul, ← sub_eq_add_neg] using this

theorem metricDirac_sub_apply {u v : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hv : DifferentiableAt ℝ (cliffordCoordinates v) x) :
    metricDirac G (fun y => u y - v y) x = metricDirac G u x - metricDirac G v x := by
  have hv' : DifferentiableAt ℝ (cliffordCoordinates fun y => (-1 : ℝ) • v y) x := by
    have : cliffordCoordinates (fun y => (-1 : ℝ) • v y) = (-1 : ℝ) • cliffordCoordinates v := by
      funext y; simp
    rw [this]; exact hv.const_smul _
  have := metricDirac_add_apply (G := G) hu hv'
  rw [metricDirac_smul_apply, neg_one_smul, ← sub_eq_add_neg] at this
  simpa only [neg_one_smul, ← sub_eq_add_neg] using this

theorem CliffordContDiff.const_smul' {k : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordContDiff k f) (c : ℝ) : CliffordContDiff k (fun y => c • f y) := by
  rw [cliffordContDiff_iff] at hf ⊢
  have : cliffordCoordinates (fun y => c • f y) = fun y => c • cliffordCoordinates f y := by
    funext y; simp
  rw [this]; exact hf.const_smul c

theorem CliffordContDiff.metricDirac {k : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordContDiff (k + 1) f) : CliffordContDiff k (metricDirac G f) :=
  CliffordContDiff.sum Finset.univ fun j _ => (hf.smoothPartial j).clifford_smul _

theorem CliffordContDiff.metricVector_mul {k : ℕ}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff k f) :
    CliffordContDiff k (fun y => metricVector G y * f y) := by
  have hcoord : cliffordCoordinates (fun y => metricVector G y * f y) = fun y =>
      (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := m))
        (cliffordCoordinates (fun z => metricVectorLinear G z) y)) (cliffordCoordinates f y) := by
    funext y
    simp only [cliffordCoordinates_apply, LinearMap.coe_toContinuousLinearMap',
      cliffordCoordinateMul_apply, metricVectorLinear_apply]
  rw [cliffordContDiff_iff, hcoord]
  exact ContDiff.clm_apply
    ((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := m))).contDiff.comp
      ((contDiff_cliffordCoordinates_linearMap (metricVectorLinear G)).of_le (mod_cast le_top))) hf

/-- `Γ = −x∂ − E` as functions. -/
theorem metricAngular_eq_fun (hG : G.PosDef)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    metricAngular G f = fun y => (-1 : ℝ) • (metricVector G y * metricDirac G f y) +
      (-1 : ℝ) • smoothEuler f y := by
  funext y
  have := metricVector_mul_metricDirac hG f y
  rw [neg_one_smul, neg_one_smul, this]; abel

theorem CliffordContDiff.metricAngular (hG : G.PosDef) {k : ℕ}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff (k + 1) f) :
    CliffordContDiff k (metricAngular G f) := by
  rw [metricAngular_eq_fun hG]
  exact ((hf.metricDirac).metricVector_mul.const_smul' _).add (hf.smoothEuler.const_smul' _)

theorem metricAngular_congr_of_eventuallyEq {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (h : f =ᶠ[𝓝 x] g) : metricAngular G f x = metricAngular G g x := by
  simp only [metricAngular, smoothPartial_congr_of_eventuallyEq _ h]

theorem metricAngular_eventuallyEq {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (h : f =ᶠ[𝓝 x] g) : metricAngular G f =ᶠ[𝓝 x] metricAngular G g := by
  filter_upwards [Filter.Eventually.eventually_nhds h] with y hy
  exact metricAngular_congr_of_eventuallyEq hy

theorem smoothEuler_eventuallyEq {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (h : f =ᶠ[𝓝 x] g) : smoothEuler f =ᶠ[𝓝 x] smoothEuler g := by
  filter_upwards [Filter.Eventually.eventually_nhds h] with y hy
  exact smoothEuler_congr_of_eventuallyEq hy

theorem CliffordContDiff.differentiableAt' {k : ℕ}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff (k + 1) f)
    (x : EuclideanPoint m) : DifferentiableAt ℝ (cliffordCoordinates f) x :=
  ((hf : ContDiff ℝ (k + 1) _).differentiable (by simp)) x

/-! ## `[E, ∂] = −∂` and `[E, Γ] = 0` -/

theorem smoothPartial_metricDirac_of_cliffordContDiff (i : Fin m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff 2 f)
    (x : EuclideanPoint m) :
    smoothPartial i (metricDirac G f) x =
      ∑ k, metricDualBasis G k * smoothPartial i (smoothPartial k f) x := by
  have h1 : ∀ l, CliffordContDiff 1 (smoothPartial l f) := fun l => hf.smoothPartial l
  have hsum := smoothPartial_sum_of_cliffordContDiff i Finset.univ
    (g := fun l y => metricDualBasis G l • smoothPartial l f y)
    (fun l _ => (h1 l).clifford_smul _)
  have := congrFun hsum x
  rw [show metricDirac G f = fun y => ∑ l, metricDualBasis G l • smoothPartial l f y from rfl,
    this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smoothPartial_clifford_smul_of_cliffordContDiff i (h1 l)]
  rfl

/-- **`E∂ = ∂E − ∂`** on `C²` functions. -/
theorem smoothEuler_metricDirac_of_cliffordContDiff
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff 2 f)
    (x : EuclideanPoint m) :
    smoothEuler (metricDirac G f) x = metricDirac G (smoothEuler f) x - metricDirac G f x := by
  have hE : smoothEuler f = fun y => ∑ i, y i • smoothPartial i f y := rfl
  have hf1 : ∀ i, CliffordContDiff 1 (smoothPartial i f) := fun i =>
    CliffordContDiff.smoothPartial (k := 1) hf i
  have hDE : ∀ j, smoothPartial j (smoothEuler f) x =
      smoothPartial j f x + ∑ i, x i • smoothPartial i (smoothPartial j f) x := by
    intro j
    have hsum := smoothPartial_sum_of_cliffordContDiff j Finset.univ
      (g := fun i y => y i • smoothPartial i f y) fun i _ => (hf1 i).coord_smul i
    rw [hE, hsum]
    have hd := fun i => ((hf1 i : ContDiff ℝ 1 _).differentiable (by simp)) x
    simp only [smoothPartial_coord_smul_apply _ _ (hd _), Finset.sum_add_distrib]
    have h1 : ∑ i, standardBasisVector j i • smoothPartial i f x = smoothPartial j f x := by
      rw [Finset.sum_eq_single j (fun b _ hb => by simp [standardBasisVector, hb])
        (by simp)]
      simp [standardBasisVector]
    have h2 : ∑ i, x i • smoothPartial j (smoothPartial i f) x =
        ∑ i, x i • smoothPartial i (smoothPartial j f) x :=
      Finset.sum_congr rfl fun i _ => by rw [smoothPartial_comm_of_cliffordContDiff j i hf]
    rw [h1, h2]
  simp only [smoothEuler, smoothPartial_metricDirac_of_cliffordContDiff _ hf, metricDirac, hDE,
    mul_add, Finset.sum_add_distrib, add_sub_cancel_left, Finset.smul_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm]

/-- **`EΓ = ΓE`** on `C²` functions. -/
theorem smoothEuler_metricAngular_of_cliffordContDiff (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff 2 f)
    (x : EuclideanPoint m) :
    smoothEuler (metricAngular G f) x = metricAngular G (smoothEuler f) x := by
  have hD : DifferentiableAt ℝ (cliffordCoordinates (metricDirac G f)) x :=
    (hf.metricDirac (k := 1)).differentiableAt' x
  have hxD : DifferentiableAt ℝ (cliffordCoordinates fun y =>
      metricVector G y * metricDirac G f y) x :=
    ((hf.metricDirac (k := 1)).metricVector_mul).differentiableAt' x
  have hEf : DifferentiableAt ℝ (cliffordCoordinates (smoothEuler f)) x :=
    (hf.smoothEuler (k := 1)).differentiableAt' x
  have h1 := metricVector_mul_metricDirac hG (smoothEuler f) x
  rw [metricAngular_eq_fun hG f,
    smoothEuler_add_apply ((hxD.const_smul (-1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp)) ((hEf.const_smul (-1 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp)),
    smoothEuler_smul_apply, smoothEuler_smul_apply, smoothEuler_metricVector_mul hD,
    smoothEuler_metricDirac_of_cliffordContDiff hf]
  have : metricAngular G (smoothEuler f) x =
      -smoothEuler (smoothEuler f) x - metricVector G x * metricDirac G (smoothEuler f) x := by
    rw [h1]; abel
  rw [this, mul_sub]
  module

/-! ## [BDeSS06f, Proposition 2.43 (iii)]: `Γ∂ = ∂(m − 1 − Γ)` -/

theorem metricDirac_metricAngular_of_cliffordContDiff (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff 2 f)
    (x : EuclideanPoint m) :
    metricDirac G (metricAngular G f) x =
      ((m : ℝ) - 1) • metricDirac G f x - metricAngular G (metricDirac G f) x := by
  have hD : DifferentiableAt ℝ (cliffordCoordinates (metricDirac G f)) x :=
    (hf.metricDirac (k := 1)).differentiableAt' x
  have hxD := ((hf.metricDirac (G := G) (k := 1)).metricVector_mul (G := G)).const_smul'
    (-1 : ℝ)
  have hEf := (hf.smoothEuler (k := 1)).const_smul' (-1 : ℝ)
  rw [metricAngular_eq_fun hG f, metricDirac_add_apply (hxD.differentiableAt' x)
    (hEf.differentiableAt' x), metricDirac_smul_apply, metricDirac_smul_apply,
    metricDirac_metricVector_mul hG hD]
  have hE := smoothEuler_metricDirac_of_cliffordContDiff (G := G) hf x
  have hEm : metricDirac G (smoothEuler f) x =
      smoothEuler (metricDirac G f) x + metricDirac G f x := by rw [hE]; abel
  rw [hEm]
  module

/-- **`Γ∂ = ∂(m − 1 − Γ)`** [BDeSS06f, Proposition 2.43 (iii)] on `C²` functions. -/
theorem metricAngular_metricDirac_of_cliffordContDiff (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff 2 f)
    (x : EuclideanPoint m) :
    metricAngular G (metricDirac G f) x =
      metricDirac G (fun y => ((m : ℝ) - 1) • f y - metricAngular G f y) x := by
  rw [metricDirac_sub_apply ((hf.const_smul' _).differentiableAt' x)
    ((hf.metricAngular hG (k := 1)).differentiableAt' x), metricDirac_smul_apply,
    metricDirac_metricAngular_of_cliffordContDiff hG hf]
  abel

/-- **`Γ∂ = ∂(m − 1 − Γ)`** [BDeSS06f, Proposition 2.43 (iii)], for `f` of class `C²` on an open
set. -/
theorem metricAngular_metricDirac (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) {x : EuclideanPoint m} (hx : x ∈ U) :
    metricAngular G (metricDirac G f) x =
      metricDirac G (fun y => ((m : ℝ) - 1) • f y - metricAngular G f y) x := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordContDiff_eventuallyEq hU hx
  have h1 : (fun y => ((m : ℝ) - 1) • f y - metricAngular G f y) =ᶠ[𝓝 x]
      fun y => ((m : ℝ) - 1) • g y - metricAngular G g y := by
    filter_upwards [hfg, metricAngular_eventuallyEq (G := G) hfg] with y hy hy'
    rw [hy, hy']
  rw [metricAngular_congr_of_eventuallyEq (metricDirac_eventuallyEq G hfg),
    (metricDirac_eventuallyEq G h1).eq_of_nhds,
    metricAngular_metricDirac_of_cliffordContDiff hG hg]

/-! ## [BDeSS06f, Corollary 2.33]: `Δ_g = (E + m − Γ)(1/‖x‖²)(E + Γ)` -/

theorem differentiableAt_metricSq_inv_smul {k : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hx : metricSq G x ≠ 0)
    (hk : DifferentiableAt ℝ (cliffordCoordinates k) x) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => (metricSq G y)⁻¹ • k y) x := by
  have : cliffordCoordinates (fun y => (metricSq G y)⁻¹ • k y) =
      fun y => (metricSq G y)⁻¹ • cliffordCoordinates k y := by
    funext y; simp
  rw [this]
  exact ((differentiable_metricSq G x).inv hx).smul hk

/-- `Δ_g g = (E + m − Γ)h`, `h = (1/‖x‖²)(E + Γ)g`, for `g` of class `C²`, `x ≠ 0`. -/
theorem metricLaplacian_eq_of_cliffordContDiff (hG : G.PosDef)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordContDiff 2 g)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricLaplacian G g x =
      smoothEuler (fun y => (metricSq G y)⁻¹ • (smoothEuler g y + metricAngular G g y)) x +
        (m : ℝ) • ((metricSq G x)⁻¹ • (smoothEuler g x + metricAngular G g x)) -
        metricAngular G (fun y => (metricSq G y)⁻¹ • (smoothEuler g y + metricAngular G g y))
          x := by
  set h := fun y => (metricSq G y)⁻¹ • (smoothEuler g y + metricAngular G g y) with hh
  have hs : metricSq G x ≠ 0 := (metricSq_pos hG hx).ne'
  have hEΓ : (fun y => smoothEuler g y + metricAngular G g y) =
      fun y => -(metricVector G y * metricDirac G g y) := by
    funext y; rw [metricVector_mul_metricDirac hG]; abel
  have hhd : DifferentiableAt ℝ (cliffordCoordinates h) x := by
    refine differentiableAt_metricSq_inv_smul hs ?_
    rw [hEΓ, cliffordCoordinates_neg]
    exact ((hg.metricDirac (k := 1)).metricVector_mul.differentiableAt' x).neg
  have hloc : metricDirac G g =ᶠ[𝓝 x] fun y => metricVector G y * h y := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hsy : metricSq G y ≠ 0 := (metricSq_pos hG hy).ne'
    show metricDirac G g y = metricVector G y *
      ((metricSq G y)⁻¹ • (smoothEuler g y + metricAngular G g y))
    have h1 : smoothEuler g y + metricAngular G g y =
        -(metricVector G y * metricDirac G g y) := by
      rw [metricVector_mul_metricDirac hG]; abel
    rw [h1, mul_smul_comm, mul_neg, ← mul_assoc, metricVector_mul_self hG,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ hsy, one_smul]
  have hDD := metricDirac_metricDirac (Gt := G) hG hg
  have h2 := congrFun hDD x
  rw [(metricDirac_eventuallyEq G hloc).eq_of_nhds, metricDirac_metricVector_mul hG hhd] at h2
  have hhx : h x = (metricSq G x)⁻¹ • (smoothEuler g x + metricAngular G g x) := rfl
  rw [← neg_neg (metricLaplacian G g x), ← h2, ← hhx]
  abel

/-- **`Δ_g = (E + m − Γ)(1/‖x‖²)(E + Γ)`** [BDeSS06f, Corollary 2.33], in `ℝᵐ ∖ {0}`, for `f` of
class `C²` on an open set. -/
theorem metricLaplacian_eq_factorization (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) {x : EuclideanPoint m} (hx : x ∈ U)
    (hx0 : x ≠ 0) :
    metricLaplacian G f x =
      smoothEuler (fun y => (metricSq G y)⁻¹ • (smoothEuler f y + metricAngular G f y)) x +
        (m : ℝ) • ((metricSq G x)⁻¹ • (smoothEuler f x + metricAngular G f x)) -
        metricAngular G (fun y => (metricSq G y)⁻¹ • (smoothEuler f y + metricAngular G f y))
          x := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordContDiff_eventuallyEq hU hx
  have h1 : (fun y => (metricSq G y)⁻¹ • (smoothEuler f y + metricAngular G f y)) =ᶠ[𝓝 x]
      fun y => (metricSq G y)⁻¹ • (smoothEuler g y + metricAngular G g y) := by
    filter_upwards [smoothEuler_eventuallyEq hfg, metricAngular_eventuallyEq (G := G) hfg]
      with y hy hy'
    rw [hy, hy']
  rw [(metricLaplacian_eventuallyEq G hfg).eq_of_nhds, smoothEuler_congr_of_eventuallyEq h1,
    metricAngular_congr_of_eventuallyEq h1, h1.eq_of_nhds,
    metricLaplacian_eq_of_cliffordContDiff hG hg hx0]

/-! ## [BDeSS06f, §2.6]: the `g`-Laplace–Beltrami operator -/

theorem metricNorm_smul (t : ℝ) (y : EuclideanPoint m) :
    metricNorm G (t • y) = |t| * metricNorm G y := by
  rw [metricNorm, metricSq_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]
  rfl

theorem metricNorm_metricUnitPoint (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricNorm G (metricUnitPoint G x) = 1 := by
  rw [metricUnitPoint, metricNorm_smul, abs_inv, abs_of_pos (metricNorm_pos hG hx),
    inv_mul_cancel₀ (metricNorm_pos hG hx).ne']

theorem metricUnitPoint_smul (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) {t : ℝ}
    (ht : 0 < t) : metricUnitPoint G (t • metricUnitPoint G x) = metricUnitPoint G x := by
  conv_lhs => rw [metricUnitPoint]
  rw [metricNorm_smul, abs_of_pos ht, metricNorm_metricUnitPoint hG hx, mul_one, smul_smul,
    inv_mul_cancel₀ ht.ne', one_smul]

theorem smul_metricUnitPoint_ne_zero (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0)
    {t : ℝ} (ht : 0 < t) : t • metricUnitPoint G x ≠ 0 := by
  intro h
  have := metricNorm_smul (G := G) t (metricUnitPoint G x)
  rw [h, metricNorm_metricUnitPoint hG hx, abs_of_pos ht, mul_one] at this
  simp [metricNorm, metricSq] at this
  exact ht.ne' this.symm

/-- **`E² = r∂_r(r∂_r) = r∂_r + r²∂_r²`** on `C²` functions, in `ℝᵐ ∖ {0}`. -/
theorem smoothEuler_smoothEuler_of_cliffordContDiff (hG : G.PosDef)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordContDiff 2 g)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothEuler (smoothEuler g) x =
      metricNorm G x • metricRadialDeriv G g x +
        metricNorm G x ^ 2 • metricRadialDeriv2 G g x := by
  have hr : 0 < metricNorm G x := metricNorm_pos hG hx
  set ν := metricUnitPoint G x with hω
  set ℓ : ℝ → EuclideanCliffordCoordinates m := fun t => 𝔈 (g (t • ν)) with hℓ
  have hℓc : ContDiff ℝ (1 + 1) ℓ :=
    (hg : ContDiff ℝ 2 _).comp (contDiff_id.smul contDiff_const)
  have hℓ1 : Differentiable ℝ (deriv ℓ) :=
    ((contDiff_succ_iff_deriv.1 hℓc).2.2).differentiable (by simp)
  have hline : ∀ t : ℝ, 0 < t → 𝔈 (smoothEuler g (t • ν)) = t • deriv ℓ t := by
    intro t ht
    rw [smoothEuler_eq_metricNorm_smul_metricRadialDeriv hG
      (smul_metricUnitPoint_ne_zero hG hx ht) (hg.differentiableAt' _), metricRadialDeriv,
      metricUnitPoint_smul hG hx ht, metricNorm_smul, abs_of_pos ht,
      metricNorm_metricUnitPoint hG hx, mul_one, map_smul, LinearEquiv.apply_symm_apply]
  have hev : (fun t : ℝ => 𝔈 (smoothEuler g (t • ν))) =ᶠ[𝓝 (metricNorm G x)]
      fun t => t • deriv ℓ t := by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    exact hline t ht
  have hd : HasDerivAt (fun t : ℝ => t • deriv ℓ t)
      (metricNorm G x • deriv (deriv ℓ) (metricNorm G x) + (1 : ℝ) • deriv ℓ (metricNorm G x))
      (metricNorm G x) :=
    (hasDerivAt_id _).smul (hℓ1 _).hasDerivAt
  rw [smoothEuler_eq_metricNorm_smul_metricRadialDeriv hG hx
      ((hg.smoothEuler (k := 1)).differentiableAt' x), metricRadialDeriv, ← hω, hev.deriv_eq,
    hd.deriv, one_smul, map_add, map_smul, smul_add, smul_smul, ← sq, add_comm]
  rfl

theorem isMetricRadialAt_metricSq_inv (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    IsMetricRadialAt G (fun y => (metricSq G y)⁻¹) (-2 * (metricSq G x ^ 2)⁻¹) x := by
  have hs := (metricSq_pos hG hx).ne'
  have h := (hasDerivAt_inv hs).comp_hasFDerivAt x (differentiable_metricSq G x).hasFDerivAt
  refine ⟨h.differentiableAt, fun v => ?_⟩
  rw [show (fun y => (metricSq G y)⁻¹) = (fun t : ℝ => t⁻¹) ∘ metricSq G from rfl, h.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderiv_metricSq hG]
  ring

/-- The `g`-Laplace–Beltrami decomposition for `g` of class `C²`, `x ≠ 0`. -/
theorem metricLaplacian_eq_radial_of_cliffordContDiff (hG : G.PosDef)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordContDiff 2 g)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricLaplacian G g x = metricRadialDeriv2 G g x +
      (((m : ℝ) - 1) / metricNorm G x) • metricRadialDeriv G g x +
      (metricSq G x)⁻¹ • metricLaplaceBeltrami G g x := by
  have hr := (metricNorm_pos hG hx).ne'
  have hEg := (hg.smoothEuler (k := 1)).differentiableAt' x
  have hΓg := (hg.metricAngular hG (k := 1)).differentiableAt' x
  have hk : DifferentiableAt ℝ (cliffordCoordinates fun y =>
      smoothEuler g y + metricAngular G g y) x := by
    rw [cliffordCoordinates_add]; exact hEg.add hΓg
  have hfun : (fun y => (metricSq G y)⁻¹ • (smoothEuler g y + metricAngular G g y)) =
      fun y => 𝔞 ((metricSq G y)⁻¹) * (smoothEuler g y + metricAngular G g y) := by
    funext y; rw [Algebra.smul_def]
  rw [metricLaplacian_eq_of_cliffordContDiff hG hg hx, hfun,
    smoothEuler_radial_mul (isMetricRadialAt_metricSq_inv hG hx) hk,
    metricAngular_radial_mul hG (isMetricRadialAt_metricSq_inv hG hx) hk,
    smoothEuler_add_apply hEg hΓg, metricAngular_add_apply hG hEg hΓg,
    smoothEuler_metricAngular_of_cliffordContDiff hG hg,
    smoothEuler_smoothEuler_of_cliffordContDiff hG hg hx,
    smoothEuler_eq_metricNorm_smul_metricRadialDeriv hG hx (hg.differentiableAt' x),
    metricLaplaceBeltrami, ← Algebra.smul_def, ← Algebra.smul_def, ← metricNorm_sq hG x]
  match_scalars <;> field_simp <;> ring

theorem metricRadialDeriv_congr (hG : G.PosDef)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} (hx : x ≠ 0)
    (h : f =ᶠ[𝓝 x] g) :
    metricRadialDeriv G f x = metricRadialDeriv G g x ∧
      metricRadialDeriv2 G f x = metricRadialDeriv2 G g x := by
  have ht : Tendsto (fun t : ℝ => t • metricUnitPoint G x) (𝓝 (metricNorm G x)) (𝓝 x) := by
    have hc : Continuous fun t : ℝ => t • metricUnitPoint G x :=
      continuous_id.smul continuous_const
    have := hc.tendsto (metricNorm G x)
    rwa [metricNorm_smul_metricUnitPoint hG hx] at this
  have hℓ : (fun t : ℝ => 𝔈 (f (t • metricUnitPoint G x))) =ᶠ[𝓝 (metricNorm G x)]
      fun t => 𝔈 (g (t • metricUnitPoint G x)) :=
    (h.comp_tendsto ht).fun_comp 𝔈
  exact ⟨by rw [metricRadialDeriv, metricRadialDeriv, hℓ.deriv_eq],
    by rw [metricRadialDeriv2, metricRadialDeriv2, hℓ.deriv.deriv_eq]⟩

theorem metricLaplaceBeltrami_eventuallyEq {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (h : f =ᶠ[𝓝 x] g) :
    metricLaplaceBeltrami G f =ᶠ[𝓝 x] metricLaplaceBeltrami G g := by
  have h1 := metricAngular_eventuallyEq (G := G) h
  filter_upwards [h1, metricAngular_eventuallyEq (G := G) h1] with y hy hy'
  rw [metricLaplaceBeltrami, metricLaplaceBeltrami, hy, hy']

/-- **`Δ_g = ∂_r² + ((m − 1)/r)∂_r + Δ*_g/r²`** [BDeSS06f, §2.6, p. 34], in `ℝᵐ ∖ {0}`, for `f`
of class `C²` on an open set; `Δ*_g = ((m − 2) − Γ)Γ` is the `g`-Laplace–Beltrami operator. -/
theorem metricLaplacian_eq_radial (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordContDiffOn 2 f U) {x : EuclideanPoint m} (hx : x ∈ U)
    (hx0 : x ≠ 0) :
    metricLaplacian G f x = metricRadialDeriv2 G f x +
      (((m : ℝ) - 1) / metricNorm G x) • metricRadialDeriv G f x +
      (metricNorm G x ^ 2)⁻¹ • metricLaplaceBeltrami G f x := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordContDiff_eventuallyEq hU hx
  obtain ⟨h1, h2⟩ := metricRadialDeriv_congr hG hx0 hfg
  rw [(metricLaplacian_eventuallyEq G hfg).eq_of_nhds, h1, h2,
    (metricLaplaceBeltrami_eventuallyEq hfg).eq_of_nhds, metricNorm_sq hG,
    metricLaplacian_eq_radial_of_cliffordContDiff hG hg hx0]

/-- **`[Γ, Δ*_g] = 0`** [BDeSS06f, §2.6, p. 34] on `C³` functions. -/
theorem metricAngular_metricLaplaceBeltrami_of_cliffordContDiff (hG : G.PosDef)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordContDiff 3 g)
    (x : EuclideanPoint m) :
    metricAngular G (metricLaplaceBeltrami G g) x =
      metricLaplaceBeltrami G (metricAngular G g) x := by
  have h2 : CliffordContDiff 2 (metricAngular G g) := hg.metricAngular hG (k := 2)
  have h1 : CliffordContDiff 1 (metricAngular G (metricAngular G g)) :=
    h2.metricAngular hG (k := 1)
  rw [show metricLaplaceBeltrami G g = fun y => ((m : ℝ) - 2) • metricAngular G g y -
      metricAngular G (metricAngular G g) y from rfl,
    metricAngular_sub_apply hG ((h2.const_smul' _).differentiableAt' x) (h1.differentiableAt' x),
    metricAngular_smul_apply hG, metricLaplaceBeltrami]

/-- **`[Γ, Δ*_g] = 0`** [BDeSS06f, §2.6, p. 34], for `f` of class `C³` on an open set. -/
theorem metricAngular_metricLaplaceBeltrami (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordContDiffOn 3 f U) {x : EuclideanPoint m} (hx : x ∈ U) :
    metricAngular G (metricLaplaceBeltrami G f) x =
      metricLaplaceBeltrami G (metricAngular G f) x := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordContDiff_eventuallyEq hU hx
  rw [metricAngular_congr_of_eventuallyEq (metricLaplaceBeltrami_eventuallyEq hfg),
    (metricLaplaceBeltrami_eventuallyEq (metricAngular_eventuallyEq (G := G) hfg)).eq_of_nhds,
    metricAngular_metricLaplaceBeltrami_of_cliffordContDiff hG hg]

/-- **`[Γ, Δ_g] = 0`** on `C³` functions. -/
theorem metricAngular_metricLaplacian_of_cliffordContDiff (hG : G.PosDef)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordContDiff 3 g)
    (x : EuclideanPoint m) :
    metricAngular G (metricLaplacian G g) x = metricLaplacian G (metricAngular G g) x := by
  have hg2 : CliffordContDiff 2 g := hg.of_le (by norm_num)
  have hD2 : CliffordContDiff 2 (metricDirac G g) := hg.metricDirac (k := 2)
  have hΓ2 : CliffordContDiff 2 (metricAngular G g) := hg.metricAngular hG (k := 2)
  have hΔ : metricLaplacian G g = fun y => (-1 : ℝ) • metricDirac G (metricDirac G g) y := by
    rw [metricDirac_metricDirac (Gt := G) hG hg2]; funext y; simp
  have hΓΔ : metricLaplacian G (metricAngular G g) =
      fun y => (-1 : ℝ) • metricDirac G (metricDirac G (metricAngular G g)) y := by
    rw [metricDirac_metricDirac (Gt := G) hG hΓ2]; funext y; simp
  have hfun : (fun y => ((m : ℝ) - 1) • metricDirac G g y -
      metricAngular G (metricDirac G g) y) = metricDirac G (metricAngular G g) := by
    funext y
    rw [metricAngular_metricDirac_of_cliffordContDiff hG hg2,
      metricDirac_sub_apply ((hg2.const_smul' _).differentiableAt' y)
        ((hg2.metricAngular hG (k := 1)).differentiableAt' y), metricDirac_smul_apply]
    abel
  rw [hΔ, metricAngular_smul_apply hG, metricAngular_metricDirac_of_cliffordContDiff hG hD2,
    hfun, hΓΔ]

/-- **`[Γ, Δ_g] = 0`** [BDeSS06f, §2.6, p. 34], for `f` of class `C³` on an open set. -/
theorem metricAngular_metricLaplacian (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hU : IsOpen U) (hf : CliffordContDiffOn 3 f U) {x : EuclideanPoint m} (hx : x ∈ U) :
    metricAngular G (metricLaplacian G f) x = metricLaplacian G (metricAngular G f) x := by
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordContDiff_eventuallyEq hU hx
  rw [metricAngular_congr_of_eventuallyEq (metricLaplacian_eventuallyEq G hfg),
    (metricLaplacian_eventuallyEq G (metricAngular_eventuallyEq (G := G) hfg)).eq_of_nhds,
    metricAngular_metricLaplacian_of_cliffordContDiff hG hg]

/-! ## [BDeSS06f, Definition 2.22]: right monogenicity and Hermitian conjugation -/

/-- A real-linear map of `ℝ_{0,m}` read on coordinates. -/
def coordLinearCLM (T : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    EuclideanCliffordCoordinates m →L[ℝ] EuclideanCliffordCoordinates m :=
  LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ T ∘ₗ (𝔈).symm.toLinearMap)

theorem cliffordCoordinates_linearMap_comp
    (T : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    cliffordCoordinates (fun y => T (f y)) = coordLinearCLM T ∘ cliffordCoordinates f := by
  funext y; simp [coordLinearCLM]

/-- `∂ᵢ(T ∘ f) = T(∂ᵢ f)` for a real-linear `T`, where `f` is differentiable. -/
theorem smoothPartial_linearMap_apply (i : Fin m)
    (T : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (fun y => T (f y)) x = T (smoothPartial i f x) := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun y => T (f y)) x := by
    rw [cliffordCoordinates_linearMap_comp]; exact (coordLinearCLM T).differentiableAt.comp x hf
  apply (𝔈).injective
  change cliffordCoordinates (smoothPartial i (fun y => T (f y))) x = _
  rw [cliffordCoordinates_smoothPartial_apply i _ x hd, cliffordCoordinates_linearMap_comp,
    fderiv_comp x (coordLinearCLM T).differentiableAt hf, ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply, ← cliffordCoordinates_smoothPartial_apply i f x hf]
  simp [coordLinearCLM]

/-- **`∂† = −∂`**: the right Dirac operator of `f†` is `−(∂f)†` [BDeSS06f, Definition 2.22],
where `f` is differentiable. -/
theorem metricRightDirac_cliffordConj {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricRightDirac G (fun y => cliffordConj (f y)) x = -cliffordConj (metricDirac G f x) := by
  simp only [metricRightDirac, metricDirac, smoothPartial_linearMap_apply _ cliffordConj hf,
    map_sum, cliffordConj_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show cliffordConj (metricDualBasis G k) = -metricDualBasis G k from cliffordConj_ι _,
    mul_neg, neg_neg]

/-- **If `f` is left monogenic in an open region, `f†` is right monogenic there**
[BDeSS06f, Definition 2.22]. -/
theorem MetricMonogenicOn.metricRightMonogenicOn_cliffordConj
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) (hf : MetricMonogenicOn G f Ω) :
    MetricRightMonogenicOn G (fun y => cliffordConj (f y)) Ω := by
  refine ⟨?_, fun x hx => ?_⟩
  · rw [cliffordCoordinates_linearMap_comp]
    exact (coordLinearCLM cliffordConj).contDiff.comp_contDiffOn hf.1
  · have hd : DifferentiableAt ℝ (cliffordCoordinates f) x :=
      ((hf.1 x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    rw [metricRightDirac_cliffordConj hd, hf.2 x hx, map_zero, neg_zero]

/-! ## [BDeSS06f, Lemma 2.21]: the Dirac operator in the orthonormal frame -/

theorem metricEigenFactor_transpose (hG : G.PosDef) :
    (metricEigenFactor hG)ᵀ = metricEigenMatrix hG * metricEigenScale hG := by
  rw [metricEigenFactor, transpose_mul, transpose_transpose, metricEigenScale,
    diagonal_transpose]

theorem isUnit_det_metricEigenFactor (hG : G.PosDef) : IsUnit (metricEigenFactor hG).det := by
  have h := congrArg Matrix.det (metricEigenFactor_transpose_mul_self hG)
  rw [det_mul, det_transpose] at h
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, mul_zero] at h
  exact (det_pos_of_posDef hG).ne' h.symm

/-- `G⁻¹(PAᵀ)ᵀ eⱼ = Aeⱼ/√λⱼ`. -/
theorem inv_mulVec_metricEigenFactor_transpose (hG : G.PosDef) (j : Fin m) :
    G⁻¹ *ᵥ ((metricEigenFactor hG)ᵀ *ᵥ Pi.single j 1) =
      (√(metricEigenvalue hG j))⁻¹ • (metricEigenMatrix hG *ᵥ Pi.single j 1) := by
  have hlam := metricEigenvalue_pos hG j
  have hs : √(metricEigenvalue hG j) ≠ 0 := (Real.sqrt_pos.2 hlam).ne'
  have hGA : G * metricEigenMatrix hG = metricEigenMatrix hG * diagonal (metricEigenvalue hG) := by
    calc G * metricEigenMatrix hG = (metricEigenMatrix hG * diagonal (metricEigenvalue hG) *
          (metricEigenMatrix hG)ᵀ) * metricEigenMatrix hG :=
          congrArg (fun M => M * metricEigenMatrix hG) (eq_metricEigenMatrix_mul_diagonal hG)
      _ = _ := by
          rw [Matrix.mul_assoc, metricEigenMatrix_transpose_mul_self hG, Matrix.mul_one]
  have hkey : G *ᵥ ((√(metricEigenvalue hG j))⁻¹ • (metricEigenMatrix hG *ᵥ Pi.single j 1)) =
      (metricEigenFactor hG)ᵀ *ᵥ Pi.single j 1 := by
    have hsm : ∀ (c a : ℝ), c • (Pi.single j a : Fin m → ℝ) = Pi.single j (c * a) := by
      intro c a; ext i; simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [mulVec_smul, mulVec_mulVec, hGA, metricEigenFactor_transpose, ← mulVec_mulVec,
      ← mulVec_mulVec, diagonal_mulVec_single, metricEigenScale, diagonal_mulVec_single,
      ← mulVec_smul, hsm]
    congr 2
    rw [mul_one, mul_one, inv_mul_eq_iff_eq_mul₀ hs, Real.mul_self_sqrt hlam.le]
  rw [← hkey, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_of_posDef hG), one_mulVec]

/-- `∑ₖ (PAᵀ)ⱼₖ eᵏ = ηⱼ`. -/
theorem sum_metricEigenFactor_smul_metricDualBasis (hG : G.PosDef) (j : Fin m) :
    ∑ k, metricEigenFactor hG j k • metricDualBasis G k = metricOrthoFrame hG j := by
  have hv : ∑ k, metricEigenFactor hG j k • (G⁻¹ *ᵥ Pi.single k 1) =
      G⁻¹ *ᵥ ((metricEigenFactor hG)ᵀ *ᵥ Pi.single j 1) := by
    have h1 : (metricEigenFactor hG)ᵀ *ᵥ Pi.single j 1 =
        ∑ k, metricEigenFactor hG j k • (Pi.single k 1 : Fin m → ℝ) := by
      ext i; simp [mulVec, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [h1, mulVec_sum]
    exact Finset.sum_congr rfl fun k _ => (mulVec_smul _ _ _).symm
  simp only [metricDualBasis, ← metricVector_smul, ← metricVector_sum]
  rw [hv, inv_mulVec_metricEigenFactor_transpose hG, metricVector_smul, metricOrthoFrame,
    metricEigenBasis_eq_metricVector]

/-- **`∂ = ∑ⱼ ηⱼ ∂_{x'ʲ}`** [BDeSS06f, Lemma 2.21]: in the co-ordinates `x' = PAᵀx` of the
orthonormal frame `ηⱼ`, where `f` is differentiable. -/
theorem metricDirac_eq_sum_metricOrthoFrame (hG : G.PosDef)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    metricDirac G f x = ∑ j, metricOrthoFrame hG j *
      smoothPartial j (fun x' => f ((metricEigenFactor hG)⁻¹ *ᵥ x')) (metricPrimeCoord hG x) := by
  set L := metricEigenFactor hG
  have hU := isUnit_det_metricEigenFactor hG
  set F : EuclideanPoint m → EuclideanCliffordAlgebra m := fun x' => f (L⁻¹ *ᵥ x')
  have hfF : f = fun y => F (linearSubstMap L y) := by
    funext y
    change f y = f (L⁻¹ *ᵥ (L *ᵥ y))
    rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
  have hF : DifferentiableAt ℝ (cliffordCoordinates F) (linearSubstMap L x) := by
    have hx : L⁻¹ *ᵥ (linearSubstMap L x) = x := by
      change L⁻¹ *ᵥ (L *ᵥ x) = x
      rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
    have hlin : DifferentiableAt ℝ (fun x' : EuclideanPoint m => L⁻¹ *ᵥ x')
        (linearSubstMap L x) := (Matrix.mulVecLin L⁻¹).toContinuousLinearMap.differentiableAt
    exact (hx ▸ hf).comp _ hlin
  conv_lhs => rw [hfF]
  simp only [metricDirac, smoothPartial_comp_linearSubstMap_apply L _ hF, Finset.mul_sum,
    mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_metricEigenFactor_smul_metricDualBasis hG j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by rw [smul_mul_assoc]; rfl

/-! ## [BDeSS06f, (2.7)–(2.8), Propositions 2.40, 2.43]: spherical co-ordinates -/

/-- **The spherical co-ordinates** `x ↦ (r, ω)`. -/
def metricSphericalCoords (G : Matrix (Fin m) (Fin m) ℝ) (x : EuclideanPoint m) :
    ℝ × EuclideanPoint m :=
  (metricNorm G x, metricUnitPoint G x)

/-- `∂_r F(r, ω)` for a function `F` of the spherical co-ordinates. -/
def sphericalRadialPartial (F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m)
    (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (𝔈).symm (fderiv ℝ (ckCoordinates F) p (1, 0))

/-- `∂_{ωᵏ} F(r, ω)` for a function `F` of the spherical co-ordinates. -/
def sphericalOmegaPartial (F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m) (k : Fin m)
    (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (𝔈).symm (fderiv ℝ (ckCoordinates F) p (0, Pi.single k 1))

theorem hasFDerivAt_metricUnitPoint (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    HasFDerivAt (metricUnitPoint G)
      ((metricNorm G x)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanPoint m) +
        ((-(metricNorm G x ^ 2)⁻¹) • fderiv ℝ (metricNorm G) x).smulRight x) x := by
  have hr := (metricNorm_pos hG hx).ne'
  have hc := (hasDerivAt_inv hr).comp_hasFDerivAt x (hasFDerivAt_metricNorm hG hx)
  have h := hc.smul (hasFDerivAt_id x)
  rw [← (hasFDerivAt_metricNorm hG hx).fderiv] at h
  exact h

/-- `∂_v ω = v/r − (⟨v, x⟩_g/r³) x`. -/
theorem fderiv_metricUnitPoint (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0)
    (v : EuclideanPoint m) :
    fderiv ℝ (metricUnitPoint G) x v =
      (metricNorm G x)⁻¹ • v - ((v ⬝ᵥ (G *ᵥ x)) / metricNorm G x ^ 3) • x := by
  have hr := (metricNorm_pos hG hx).ne'
  rw [(hasFDerivAt_metricUnitPoint hG hx).fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, fderiv_metricNorm hG hx,
    smul_eq_mul, sub_eq_add_neg, ← neg_smul]
  congr 2
  field_simp

/-- **`∂ωᵏ/∂xʲ = (δⱼᵏ − ωᵏ ∑ₜ gⱼₜωᵗ)/r`** [BDeSS06f, proof of Proposition 2.40, p. 29]. -/
theorem fderiv_metricUnitPoint_single (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0)
    (j k : Fin m) :
    fderiv ℝ (metricUnitPoint G) x (Pi.single j 1) k =
      ((if j = k then 1 else 0) - metricUnitPoint G x k *
        ∑ t, G j t * metricUnitPoint G x t) / metricNorm G x := by
  have hr := (metricNorm_pos hG hx).ne'
  rw [fderiv_metricUnitPoint hG hx]
  have hs : Pi.single j 1 ⬝ᵥ (G *ᵥ x) = ∑ t, G j t * x t := by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hω : ∀ t, metricUnitPoint G x t = (metricNorm G x)⁻¹ * x t := fun t => rfl
  simp only [hω, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hs]
  rw [show ∑ t, G j t * ((metricNorm G x)⁻¹ * x t) = (metricNorm G x)⁻¹ * ∑ t, G j t * x t by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring]
  by_cases h : j = k
  · subst h
    simp only [Pi.single_eq_same, ite_true]
    field_simp
  · have hk : k ≠ j := Ne.symm h
    simp only [Pi.single_apply, hk, h, ite_false]
    field_simp

theorem differentiableAt_metricSphericalCoords (hG : G.PosDef) {x : EuclideanPoint m}
    (hx : x ≠ 0) : HasFDerivAt (metricSphericalCoords G)
      ((fderiv ℝ (metricNorm G) x).prod (fderiv ℝ (metricUnitPoint G) x)) x :=
  (differentiableAt_metricNorm hG hx).hasFDerivAt.prodMk
    (hasFDerivAt_metricUnitPoint hG hx).differentiableAt.hasFDerivAt

/-- **The chain rule in spherical co-ordinates** [BDeSS06f, (2.7)]:
`∂ₓⱼ = (∂r/∂xʲ) ∂_r + ∑ₖ (∂ωᵏ/∂xʲ) ∂_{ωᵏ}`. -/
theorem smoothPartial_comp_metricSphericalCoords (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x))
    (j : Fin m) :
    smoothPartial j (fun y => F (metricSphericalCoords G y)) x =
      fderiv ℝ (metricNorm G) x (Pi.single j 1) •
          sphericalRadialPartial F (metricSphericalCoords G x) +
        ∑ k, fderiv ℝ (metricUnitPoint G) x (Pi.single j 1) k •
          sphericalOmegaPartial F k (metricSphericalCoords G x) := by
  have hφ := differentiableAt_metricSphericalCoords hG hx
  have hcomp : cliffordCoordinates (fun y => F (metricSphericalCoords G y)) =
      ckCoordinates F ∘ metricSphericalCoords G := rfl
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun y => F (metricSphericalCoords G y)) x := by
    rw [hcomp]; exact hF.comp x hφ.differentiableAt
  apply (𝔈).injective
  change cliffordCoordinates (smoothPartial j fun y => F (metricSphericalCoords G y)) x = _
  rw [cliffordCoordinates_smoothPartial_apply j _ x hd, hcomp,
    fderiv_comp x hF hφ.differentiableAt, hφ.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply]
  set a := fderiv ℝ (metricNorm G) x (standardBasisVector j)
  set b := fderiv ℝ (metricUnitPoint G) x (standardBasisVector j)
  have hab : ((a, b) : ℝ × EuclideanPoint m) =
      a • ((1 : ℝ), (0 : EuclideanPoint m)) + ∑ k, b k • ((0 : ℝ), (Pi.single k 1 : _)) := by
    ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_zero, zero_add]
      rename_i i
      simp [Finset.sum_apply, Pi.single_apply]
  rw [hab, map_add, map_smul, map_sum]
  simp only [map_smul, map_add, map_sum, sphericalRadialPartial, sphericalOmegaPartial,
    LinearEquiv.apply_symm_apply, standardBasisVector, a, b]

/-- **[BDeSS06f, (2.8)]**: `∂ₓⱼ = (1/r)(∑ₜ gⱼₜxᵗ)∂_r + (1/r)∂_{ωʲ} − (1/r)∑ₖ ωᵏ(∑ₜ gⱼₜωᵗ)∂_{ωᵏ}`. -/
theorem smoothPartial_comp_metricSphericalCoords_eq (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x))
    (j : Fin m) :
    smoothPartial j (fun y => F (metricSphericalCoords G y)) x =
      ((metricNorm G x)⁻¹ * ∑ t, G j t * x t) •
          sphericalRadialPartial F (metricSphericalCoords G x) +
        (metricNorm G x)⁻¹ • sphericalOmegaPartial F j (metricSphericalCoords G x) -
        (metricNorm G x)⁻¹ • ∑ k, (metricUnitPoint G x k * ∑ t, G j t * metricUnitPoint G x t) •
          sphericalOmegaPartial F k (metricSphericalCoords G x) := by
  rw [smoothPartial_comp_metricSphericalCoords hG hx hF, fderiv_metricNorm_single hG hx]
  simp only [fderiv_metricUnitPoint_single hG hx, sub_div, sub_smul, Finset.sum_sub_distrib,
    Finset.smul_sum, smul_smul]
  rw [div_eq_inv_mul, add_sub_assoc]
  congr 1
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
  simp [div_eq_inv_mul]

/-- **`E = r∂_r`** [BDeSS06f, Proposition 2.40], in the spherical co-ordinates `(r, ω)`. -/
theorem smoothEuler_comp_metricSphericalCoords (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x)) :
    smoothEuler (fun y => F (metricSphericalCoords G y)) x =
      metricNorm G x • sphericalRadialPartial F (metricSphericalCoords G x) := by
  have hφ := differentiableAt_metricSphericalCoords hG hx
  have hcomp : cliffordCoordinates (fun y => F (metricSphericalCoords G y)) =
      ckCoordinates F ∘ metricSphericalCoords G := rfl
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun y => F (metricSphericalCoords G y)) x := by
    rw [hcomp]; exact hF.comp x hφ.differentiableAt
  have hr := (metricNorm_pos hG hx).ne'
  have h1 : fderiv ℝ (metricNorm G) x x = metricNorm G x := by
    rw [fderiv_metricNorm hG hx, show x ⬝ᵥ (G *ᵥ x) = metricSq G x from rfl,
      ← metricNorm_mul_self hG]
    field_simp
  have h2 : fderiv ℝ (metricUnitPoint G) x x = 0 := by
    rw [fderiv_metricUnitPoint hG hx, show x ⬝ᵥ (G *ᵥ x) = metricSq G x from rfl,
      ← metricNorm_mul_self hG, sub_eq_zero]
    congr 1
    field_simp
  apply (𝔈).injective
  rw [cliffordCoordinates_smoothEuler_apply hd, hcomp, fderiv_comp x hF hφ.differentiableAt,
    hφ.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h1, h2,
    sphericalRadialPartial, map_smul, LinearEquiv.apply_symm_apply, ← map_smul]
  congr 1
  ext <;> simp

/-- **`∂ = ω∂_r − (ω/r)ω∑ⱼeʲ∂_{ωʲ} − (ω/r)∑ₖωᵏ∂_{ωᵏ}`** [BDeSS06f, proof of Proposition 2.43,
p. 31], in the spherical co-ordinates `(r, ω)`. -/
theorem metricDirac_comp_metricSphericalCoords (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x)) :
    metricDirac G (fun y => F (metricSphericalCoords G y)) x =
      metricUnitVector G x * sphericalRadialPartial F (metricSphericalCoords G x) -
        (metricNorm G x)⁻¹ • (metricUnitVector G x * (metricUnitVector G x *
          ∑ j, metricDualBasis G j * sphericalOmegaPartial F j (metricSphericalCoords G x))) -
        (metricNorm G x)⁻¹ • (metricUnitVector G x *
          ∑ k, metricUnitPoint G x k • sphericalOmegaPartial F k (metricSphericalCoords G x)) := by
  have hr := (metricNorm_pos hG hx).ne'
  set R := sphericalRadialPartial F (metricSphericalCoords G x)
  set W := fun k => sphericalOmegaPartial F k (metricSphericalCoords G x)
  set ν := metricUnitPoint G x
  have hωv : ∑ j, (G *ᵥ ν) j • metricDualBasis G j = metricUnitVector G x :=
    sum_mulVec_smul_metricDualBasis hG ν
  have hxv : ∑ j, ((metricNorm G x)⁻¹ * ∑ t, G j t * x t) • metricDualBasis G j =
      metricUnitVector G x := by
    rw [← hωv]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [ν, metricUnitPoint, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  have hsq := metricUnitVector_mul_self hG hx
  simp only [metricDirac, smoothPartial_comp_metricSphericalCoords_eq hG hx hF, mul_add,
    mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul_comm]
  have e1 : ∑ j, ((metricNorm G x)⁻¹ * ∑ t, G j t * x t) • (metricDualBasis G j * R) =
      metricUnitVector G x * R := by
    rw [← hxv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc]
  have e2 : ∑ j, (metricNorm G x)⁻¹ • (metricDualBasis G j * W j) =
      -((metricNorm G x)⁻¹ • (metricUnitVector G x * (metricUnitVector G x *
        ∑ j, metricDualBasis G j * W j))) := by
    rw [← mul_assoc, hsq, ← Finset.smul_sum]
    simp
  have e3 : ∑ j, (metricNorm G x)⁻¹ • (metricDualBasis G j *
      ∑ k, (ν k * ∑ t, G j t * ν t) • W k) =
      (metricNorm G x)⁻¹ • (metricUnitVector G x * ∑ k, ν k • W k) := by
    rw [← Finset.smul_sum, ← hωv]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_smul,
      Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [mulVec, dotProduct, Finset.mul_sum]
  rw [e1, e2, e3]
  abel

/-- **`Γ = −ω∑ⱼeʲ∂_{ωʲ} − ∑ₖωᵏ∂_{ωᵏ}`** [BDeSS06f, proof of Proposition 2.43, p. 31]: `Γ` acts on
the angular co-ordinates only. -/
theorem metricAngular_comp_metricSphericalCoords (hG : G.PosDef)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hx : x ≠ 0) (hF : DifferentiableAt ℝ (ckCoordinates F) (metricSphericalCoords G x)) :
    metricAngular G (fun y => F (metricSphericalCoords G y)) x =
      -(metricUnitVector G x *
          ∑ j, metricDualBasis G j * sphericalOmegaPartial F j (metricSphericalCoords G x)) -
        ∑ k, metricUnitPoint G x k • sphericalOmegaPartial F k (metricSphericalCoords G x) := by
  have hr := (metricNorm_pos hG hx).ne'
  have hxω : metricVector G x = metricNorm G x • metricUnitVector G x := by
    rw [metricUnitVector, ← metricVector_smul, metricNorm_smul_metricUnitPoint hG hx]
  set R := sphericalRadialPartial F (metricSphericalCoords G x)
  set S := ∑ j, metricDualBasis G j * sphericalOmegaPartial F j (metricSphericalCoords G x)
  set T := ∑ k, metricUnitPoint G x k • sphericalOmegaPartial F k (metricSphericalCoords G x)
  set ν := metricUnitVector G x
  have hsq : ν * ν = -1 := metricUnitVector_mul_self hG hx
  have hL : (metricNorm G x • ν) * (ν * R - (metricNorm G x)⁻¹ • (ν * (ν * S)) -
      (metricNorm G x)⁻¹ • (ν * T)) = -(metricNorm G x • R) + ν * S + T := by
    rw [smul_mul_assoc, mul_sub, mul_sub, ← mul_assoc ν ν R, hsq, mul_smul_comm,
      mul_smul_comm, ← mul_assoc ν ν (ν * S), hsq, ← mul_assoc ν ν T, hsq]
    simp only [neg_one_mul, smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hr, one_smul]
    abel
  have h5 := metricVector_mul_metricDirac hG (fun y => F (metricSphericalCoords G y)) x
  rw [metricDirac_comp_metricSphericalCoords hG hx hF,
    smoothEuler_comp_metricSphericalCoords hG hx hF, hxω, hL] at h5
  have h7 : metricAngular G (fun y => F (metricSphericalCoords G y)) x =
      -(metricNorm G x • R) - (-(metricNorm G x • R) + ν * S + T) := by
    rw [h5]; abel
  rw [h7]; abel
/-! ## [BDeSS06f, Proposition 2.39]: the spherical transform -/

theorem contDiff_metricSq (G : Matrix (Fin m) (Fin m) ℝ) : ContDiff ℝ ∞ (metricSq G) := by
  unfold metricSq
  simp only [dotProduct, mulVec]
  fun_prop

theorem contDiffAt_metricNorm (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (metricNorm G) x :=
  ((contDiff_metricSq G).contDiffAt).sqrt (metricSq_pos hG hx).ne'

theorem IsMetricInnerSphericalMonogenic.homogeneous {k : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsMetricInnerSphericalMonogenic G k P) (t : ℝ) (y : EuclideanPoint m) :
    P (t • y) = t ^ k • P y := by
  obtain ⟨R, hR, rfl, -⟩ := hP
  exact cliffordPolynomialRealize_smul_of_mem_homogeneous hR t y

theorem IsMetricInnerSphericalMonogenic.cliffordSmooth {k : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsMetricInnerSphericalMonogenic G k P) : CliffordSmooth P := by
  obtain ⟨R, -, rfl, -⟩ := hP
  exact cliffordPolynomialRealize_smooth R

/-- **`E P_k = kP_k`**, **`ΓP_k = −kP_k`** for a solid inner spherical monogenic. -/
theorem IsMetricInnerSphericalMonogenic.smoothEuler_metricAngular (hG : G.PosDef) {k : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsMetricInnerSphericalMonogenic G k P) (x : EuclideanPoint m) :
    smoothEuler P x = (k : ℝ) • P x ∧ metricAngular G P x = -((k : ℝ) • P x) := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates P) x :=
    ((hP.cliffordSmooth : ContDiff ℝ ∞ _).differentiable (by simp)) x
  have hE : smoothEuler P x = (k : ℝ) • P x :=
    smoothEuler_eq_smul_of_homogeneous (fun t _ => by
      rw [hP.homogeneous, Real.rpow_natCast]) hd
  refine ⟨hE, ?_⟩
  have h5 := metricVector_mul_metricDirac hG P x
  obtain ⟨R, -, -, hD⟩ := hP
  rw [hD x, mul_zero, hE] at h5
  have : metricAngular G P x = -((k : ℝ) • P x) - 0 := by rw [h5]; abel
  rw [this, sub_zero]

theorem metricSq_ne_zero (hG : G.PosDef) {x : EuclideanPoint m} (hx : x ≠ 0) :
    metricSq G x ≠ 0 := (metricSq_pos hG hx).ne'

/-- **[BDeSS06f, Proposition 2.39]**: for a solid inner spherical monogenic `P_k`,
`Q_k(x) = x/‖x‖^m P_k(x/‖x‖²) = x/‖x‖^{2k+m} P_k(x)` is a solid outer spherical monogenic. -/
theorem IsMetricInnerSphericalMonogenic.isMetricOuterSphericalMonogenic (hG : G.PosDef)
    {k : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsMetricInnerSphericalMonogenic G k P) :
    IsMetricOuterSphericalMonogenic G k
        (fun x => (metricNorm G x ^ (2 * k + m))⁻¹ • (metricVector G x * P x)) ∧
      ∀ x, x ≠ 0 → (metricNorm G x ^ m)⁻¹ • (metricVector G x *
        P ((metricNorm G x ^ 2)⁻¹ • x)) =
        (metricNorm G x ^ (2 * k + m))⁻¹ • (metricVector G x * P x) := by
  have hPs := hP.cliffordSmooth
  have hxP : CliffordSmooth fun y => metricVector G y * P y := by
    have hcoord : cliffordCoordinates (fun y => metricVector G y * P y) = fun y =>
        (LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := m))
          (cliffordCoordinates (fun z => metricVectorLinear G z) y))
          (cliffordCoordinates P y) := by
      funext y
      simp only [cliffordCoordinates_apply, LinearMap.coe_toContinuousLinearMap',
        cliffordCoordinateMul_apply, metricVectorLinear_apply]
    rw [cliffordSmooth_iff, hcoord]
    exact ContDiff.clm_apply
      ((LinearMap.toContinuousLinearMap (cliffordCoordinateMul (n := m))).contDiff.comp
        (contDiff_cliffordCoordinates_linearMap (metricVectorLinear G))) hPs
  set n := 2 * k + m with hn
  clear_value n
  refine ⟨⟨?_, fun x hx => ?_, fun t ht y hy => ?_⟩, fun x hx => ?_⟩
  · intro x hx
    have hc : cliffordCoordinates (fun x => (metricNorm G x ^ n)⁻¹ •
        (metricVector G x * P x)) = fun x => (metricNorm G x ^ n)⁻¹ •
          cliffordCoordinates (fun y => metricVector G y * P y) x := by
      funext y; simp
    rw [hc]
    have hxPc : ContDiffAt ℝ ∞ (cliffordCoordinates fun y => metricVector G y * P y) x :=
      (hxP : ContDiff ℝ ∞ _).contDiffAt
    have hφ : ContDiffAt ℝ ∞ (fun y => (metricNorm G y ^ n)⁻¹) x :=
      ((contDiffAt_metricNorm hG hx).pow n).inv (pow_ne_zero _ (metricNorm_pos hG hx).ne')
    exact (hφ.smul hxPc).contDiffWithinAt
  · have hr := (metricNorm_pos hG hx).ne'
    have hpow : (n : ℝ) * metricNorm G x ^ (n - 1) * metricNorm G x =
        n * metricNorm G x ^ n := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0]; simp
      · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
    have hu : HasDerivAt (fun t : ℝ => (t ^ n)⁻¹)
        (-(n : ℝ) * (metricNorm G x ^ n)⁻¹ / metricNorm G x) (metricNorm G x) := by
      have h0 := (hasDerivAt_pow n (metricNorm G x)).inv (pow_ne_zero n hr)
      refine h0.congr_deriv ?_
      have hrn : metricNorm G x ^ n ≠ 0 := pow_ne_zero _ hr
      have h1 : (n : ℝ) * metricNorm G x ^ (n - 1) = n * metricNorm G x ^ n / metricNorm G x := by
        rw [eq_div_iff hr, hpow]
      rw [h1]
      field_simp
    have hrad := isMetricRadialAt_comp_metricNorm hG hx hu.differentiableAt
    have hd : DifferentiableAt ℝ (cliffordCoordinates P) x :=
      ((hPs : ContDiff ℝ ∞ _).differentiable (by simp)) x
    have hxPd : DifferentiableAt ℝ (cliffordCoordinates fun y => metricVector G y * P y) x :=
      ((hxP : ContDiff ℝ ∞ _).differentiable (by simp)) x
    obtain ⟨hE, hΓ⟩ := hP.smoothEuler_metricAngular hG x
    have hfun : (fun x => (metricNorm G x ^ n)⁻¹ • (metricVector G x * P x)) =
        fun y => 𝔞 ((fun t : ℝ => (t ^ n)⁻¹) (metricNorm G y)) * (metricVector G y * P y) := by
      funext y; rw [Algebra.smul_def]
    rw [hfun, metricDirac_radial_mul hG hrad hxPd, ← mul_assoc, metricVector_mul_self hG,
      metricDirac_metricVector_mul hG hd, hE, hΓ, hu.deriv]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul]
    rw [← metricNorm_mul_self hG]
    have hrn : metricNorm G x ^ n ≠ 0 := pow_ne_zero _ hr
    rw [← sub_eq_zero]
    match_scalars
    · rw [hn]
      push_cast
      field_simp
      ring
  · beta_reduce
    rw [metricNorm_smul, abs_of_pos ht, metricVector_smul, hP.homogeneous, smul_mul_smul_comm,
      mul_pow]
    simp only [smul_smul]
    have hr := (metricNorm_pos hG hy).ne'
    congr 1
    rw [show (-((k : ℝ) + m - 1)) = ((k + 1 : ℕ) : ℝ) - (n : ℕ) by rw [hn]; push_cast; ring,
      Real.rpow_sub ht, Real.rpow_natCast, Real.rpow_natCast]
    field_simp
    ring
  · have hr := (metricNorm_pos hG hx).ne'
    rw [hP.homogeneous, mul_smul_comm, smul_smul]
    congr 1
    rw [hn, inv_pow, ← pow_mul, ← mul_inv, ← pow_add, add_comm]

theorem euclideanNormSq_metricFactor_mulVec (hG : G.PosDef) (x : EuclideanPoint m) :
    euclideanNormSq (metricFactor G *ᵥ x) = metricSq G x := by
  rw [CliffordAnalysis.euclideanNormSq_eq_dotProduct, metricSq_eq_dotProduct hG]

theorem isUnit_det_metricFactor (hG : G.PosDef) : IsUnit (metricFactor G).det :=
  isUnit_iff_ne_zero.2 (det_metricFactor_ne_zero hG)

theorem metricFactor_mulVec_inv_mulVec (hG : G.PosDef) (z : EuclideanPoint m) :
    metricFactor G *ᵥ ((metricFactor G)⁻¹ *ᵥ z) = z := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_metricFactor hG), one_mulVec]

theorem inv_mulVec_metricFactor_mulVec (hG : G.PosDef) (x : EuclideanPoint m) :
    (metricFactor G)⁻¹ *ᵥ (metricFactor G *ᵥ x) = x := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_metricFactor hG), one_mulVec]

/-- A solid outer spherical monogenic of the metric `G`, read in the co-ordinates `Bx`, is a
solid outer spherical monogenic of `Cl_{0,m}` (set to `0` at the origin). -/
theorem IsMetricOuterSphericalMonogenic.isOuterSphericalMonogenic (hG : G.PosDef) {k : ℕ}
    {Q : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hQ : IsMetricOuterSphericalMonogenic G k Q) :
    IsOuterSphericalMonogenic k
      (fun z => if z = 0 then 0 else Q ((metricFactor G)⁻¹ *ᵥ z)) := by
  set Binv := (metricFactor G)⁻¹
  have hBinv : ∀ z : EuclideanPoint m, z ≠ 0 → Binv *ᵥ z ≠ 0 := fun z hz h => hz (by
    rw [← metricFactor_mulVec_inv_mulVec hG z, h, mulVec_zero])
  have hlin : Continuous fun z : EuclideanPoint m => Binv *ᵥ z :=
    (Matrix.mulVecLin Binv).continuous_of_finiteDimensional
  refine ⟨fun z hz => ?_, fun t ht y => ?_⟩
  · have hz : z ≠ 0 := hz
    have hev : (fun z => if z = 0 then 0 else Q (Binv *ᵥ z)) =ᶠ[𝓝 z]
        fun w => Q (Binv *ᵥ w) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
      simp [hw]
    have hsm : CliffordSmoothAt (fun w => Q (Binv *ᵥ w)) z := by
      have h1 : ContDiffAt ℝ ∞ (cliffordCoordinates Q) (Binv *ᵥ z) :=
        (hQ.1 _ (hBinv z hz)).contDiffAt (isOpen_compl_singleton.mem_nhds (hBinv z hz))
      exact h1.comp z (Matrix.mulVecLin Binv).toContinuousLinearMap.contDiff.contDiffAt
    refine ⟨?_, ?_⟩
    · exact hsm.congr_of_eventuallyEq (hev.fun_comp _)
    · rw [smoothDirac_congr_of_eventuallyEq hev]
      have hd : DifferentiableAt ℝ (cliffordCoordinates fun w => Q (Binv *ᵥ w))
          (metricFactor G *ᵥ (Binv *ᵥ z)) := by
        rw [metricFactor_mulVec_inv_mulVec hG]; exact hsm.differentiableAt (by simp)
      have h := metricDirac_comp_metricFactor hG hd
      rw [metricFactor_mulVec_inv_mulVec hG] at h
      rw [← h]
      have hfun : (fun y => Q (Binv *ᵥ (metricFactor G *ᵥ y))) = Q := by
        funext y; rw [inv_mulVec_metricFactor_mulVec hG]
      rw [hfun]
      exact hQ.2.1 _ (hBinv z hz)
  · by_cases hy : y = 0
    · simp [hy]
    · have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
      simp only [hty, hy, ↓reduceIte]
      rw [mulVec_smul, hQ.2.2 t ht _ (hBinv y hy)]

/-- **[BDeSS06f, Proposition 2.39]**, the converse, for `m ≥ 2`: for a solid outer spherical
monogenic `Q̃_k`, `P̃_k(x) = x/‖x‖^m Q̃_k(x/‖x‖²) = x‖x‖^{2k+m−2} Q̃_k(x)` in `ℝᵐ ∖ {0}` is (the
restriction of) a solid inner spherical monogenic. -/
theorem IsMetricOuterSphericalMonogenic.exists_isMetricInnerSphericalMonogenic (hG : G.PosDef)
    (hm : 2 ≤ m) {k : ℕ} {Q : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hQ : IsMetricOuterSphericalMonogenic G k Q) :
    ∃ P, IsMetricInnerSphericalMonogenic G k P ∧ ∀ x, x ≠ 0 →
      P x = metricNorm G x ^ (2 * (k : ℝ) + m - 2) • (metricVector G x * Q x) ∧
      (metricNorm G x ^ m)⁻¹ • (metricVector G x * Q ((metricNorm G x ^ 2)⁻¹ • x)) =
        metricNorm G x ^ (2 * (k : ℝ) + m - 2) • (metricVector G x * Q x) := by
  obtain ⟨P, hP, hPQ⟩ := exists_eq_smoothInversion_of_isOuterSphericalMonogenic hm
    (hQ.isOuterSphericalMonogenic hG)
  have hnP : -P ∈ homogeneousMonogenicSubmodule m k := Submodule.neg_mem _ hP
  have hmem := (mem_homogeneousMonogenicSubmodule _).1 hnP
  set A : Fin m → Fin m → ℝ := fun i j => metricFactor G i j with hA
  have hlin : ∀ y, linearSubstMap A y = metricFactor G *ᵥ y := fun y => by
    funext j; rw [linearSubstMap_apply]; rfl
  refine ⟨cliffordPolynomialRealize m (cliffordLinearSubst A (-P)),
    ⟨_, CliffordAnalysis.cliffordLinearSubst_mem_homogeneous _ hmem.1, rfl, fun x => ?_⟩,
    fun x hx => ⟨?_, ?_⟩⟩
  · rw [cliffordPolynomialRealize_cliffordLinearSubst]
    have hd : DifferentiableAt ℝ (cliffordCoordinates (cliffordPolynomialRealize m (-P)))
        (metricFactor G *ᵥ x) :=
      ((cliffordPolynomialRealize_smooth (-P) : ContDiff ℝ ∞ _).differentiable (by simp)) _
    simp only [hlin]
    rw [metricDirac_comp_metricFactor hG hd,
      (polynomialMonogenic_iff_smoothDirac_realize_eq_zero _).1 hmem.2]
    rfl
  · rw [cliffordPolynomialRealize_cliffordLinearSubst]
    set z := metricFactor G *ᵥ x with hz
    have hz0 : z ≠ 0 := metricFactor_mulVec_ne_zero hG hx
    have hQx : Q x = cauchyKernel m z * cliffordPolynomialRealize m P (inversionMap z) := by
      have := congrFun hPQ z
      have hx' : (metricFactor G)⁻¹ *ᵥ z = x := inv_mulVec_metricFactor_mulVec hG x
      simp only [hz0, ↓reduceIte, hx'] at this
      exact this
    have hs := metricSq_pos hG hx
    have hsq : euclideanNormSq z = metricSq G x := euclideanNormSq_metricFactor_mulVec hG x
    have hinv : inversionMap z = (euclideanNormSq z)⁻¹ • z := by
      funext j; simp [inversionMap, mul_comm]
    have hPh := (mem_homogeneousMonogenicSubmodule _).1 hP
    have h1 : metricVector G x * Q x = ((metricSq G x)⁻¹ ^ k * metricSq G x ^ (-(m : ℝ) / 2)) •
        (metricVector G x * CliffordAlgebra.ι (euclideanQuadraticForm m) z *
          cliffordPolynomialRealize m P z) := by
      rw [hQx, cauchyKernel_eq_smul_ι, hinv, cliffordPolynomialRealize_smul_of_mem_homogeneous
        hPh.1, hsq]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_assoc]
    have hιι : metricVector G x * CliffordAlgebra.ι (euclideanQuadraticForm m) z =
        𝔞 (-metricSq G x) :=
      metricVector_mul_self hG x
    show cliffordPolynomialRealize m (-P) (linearSubstMap A x) = _
    rw [hlin, ← hz, map_neg, Pi.neg_apply, h1, hιι, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_smul, smul_smul,
      ← neg_one_smul ℝ (cliffordPolynomialRealize m P z)]
    congr 1
    have hk : (metricSq G x)⁻¹ ^ k = metricSq G x ^ (-(k : ℝ)) := by
      rw [← Real.rpow_natCast, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
    have hscal : metricNorm G x ^ (2 * (k : ℝ) + m - 2) *
        ((metricSq G x)⁻¹ ^ k * metricSq G x ^ (-(m : ℝ) / 2)) * metricSq G x = 1 := by
      rw [hk, metricNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul hs.le,
        ← Real.rpow_add hs (-(k : ℝ)), ← Real.rpow_add hs, ← Real.rpow_add_one hs.ne',
        show 1 / 2 * (2 * (k : ℝ) + m - 2) + (-(k : ℝ) + -m / 2) + 1 = 0 by ring,
        Real.rpow_zero]
    linear_combination hscal
  · have hr := metricNorm_pos hG hx
    have ht : 0 < (metricNorm G x ^ 2)⁻¹ := by positivity
    rw [hQ.2.2 _ ht x hx, mul_smul_comm, smul_smul]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg hr.le,
      ← Real.rpow_neg hr.le, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    congr 1
    push_cast
    ring

/-- **[BDeSS06f, Proposition 2.39], the converse as printed, fails for `m = 1`**: `Q̃ ≡ 1` is a
solid outer spherical monogenic of order `0` on `ℝ ∖ {0}`, while `x‖x‖^{2k+m−2}Q̃(x) = x/‖x‖`
takes opposite values at `±1` and is the restriction of no polynomial of degree `0`. -/
theorem not_exists_isMetricInnerSphericalMonogenic_one :
    ¬ ∀ G : Matrix (Fin 1) (Fin 1) ℝ, G.PosDef → ∀ (k : ℕ)
      (Q : EuclideanPoint 1 → EuclideanCliffordAlgebra 1), IsMetricOuterSphericalMonogenic G k Q →
      ∃ P, IsMetricInnerSphericalMonogenic G k P ∧ ∀ x, x ≠ 0 →
        P x = metricNorm G x ^ (2 * (k : ℝ) + 1 - 2) • (metricVector G x * Q x) := by
  intro h
  have hG : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hQ : IsMetricOuterSphericalMonogenic 1 0 (fun _ => (1 : EuclideanCliffordAlgebra 1)) := by
    refine ⟨contDiffOn_const, fun x _ => ?_, fun t _ y _ => ?_⟩
    · simp [metricDirac, smoothPartial_const]
    · simp
  obtain ⟨P, hP, hform⟩ := h 1 hG 0 _ hQ
  set x₁ : EuclideanPoint 1 := fun _ => 1
  have hx₁ : x₁ ≠ 0 := fun h0 => by simpa [x₁] using congrFun h0 0
  have hx₂ : -x₁ ≠ 0 := neg_ne_zero.2 hx₁
  have hsym : P (-x₁) = P x₁ := by
    rw [show -x₁ = (-1 : ℝ) • x₁ by simp, hP.homogeneous, pow_zero, one_smul]
  have h1 := hform x₁ hx₁
  have h2 := hform (-x₁) hx₂
  rw [hsym, metricNorm, metricSq_neg, ← metricNorm, metricVector_neg, neg_mul, smul_neg,
    ← h1] at h2
  have h0 : P x₁ = 0 := by
    have : (2 : ℝ) • P x₁ = 0 := by rw [two_smul]; nth_rewrite 1 [h2]; abel
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  rw [h0, mul_one] at h1
  have hr := metricNorm_pos hG hx₁
  have hv : metricVector 1 x₁ = 0 :=
    (smul_eq_zero.1 h1.symm).resolve_left (Real.rpow_pos_of_pos hr _).ne'
  have := metricVector_mul_self hG x₁
  rw [hv, mul_zero, Algebra.algebraMap_eq_smul_one, eq_comm, smul_eq_zero] at this
  rcases this with h | h
  · exact (metricSq_pos hG hx₁).ne' (neg_eq_zero.1 h)
  · exact euclideanClifford_one_ne_zero h

end CliffordAnalysis
