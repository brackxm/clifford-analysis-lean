/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.SmoothCliffordDiracWeyl
public import CliffordAnalysis.Euclidean.BivectorLie
public import ClassicalAnalysis.SpecialFunctions.BesselProfile
public import ClassicalAnalysis.DistributionTheory.TemperateKernelIntegral

/-!
# The Fourier–Bessel kernel

[BDeSS10, §4, p. 721].  On `ℝᵐ` (`E = EuclideanSpace ℝ (Fin m)`), with the vector `x` of `ℝ_{0,m}`
(`euclideanVec`), the bivector `x ∧ ξ` (`euclideanWedge`, the library's `wedgeBivector`) and
`|x ∧ ξ|² = |x|²|ξ|² − ⟨x, ξ⟩²` (`wedgeNormSq`), the kernel of the Fourier–Bessel transform

`J(x ∧ ξ) = 2^{(m−3)/2} Γ((m−1)/2) |x ∧ ξ|^{(3−m)/2} (J_{(m−3)/2}(|x ∧ ξ|)
  + (x ∧ ξ)/|x ∧ ξ| J_{(m−1)/2}(|x ∧ ξ|))`

is, through the Bessel profile `Φ_μ(u) = Γ(μ + 1) Λ_μ(u)` (`ClassicalAnalysis/SpecialFunctions/BesselProfile.lean`,
`Φ_μ(z²) = Γ(μ + 1)(z/2)^{−μ} J_μ(z)`), the entire function

`J(x ∧ ξ) = Φ_ν(|x ∧ ξ|²) + Φ_{ν+1}(|x ∧ ξ|²)/(m − 1) · (x ∧ ξ)`, `ν = (m − 3)/2`

(`fourierBesselKernelR`, real Clifford-valued; `fourierBesselKernel`, the same in the coordinates
`ℂ_m` of `Smooth/ComplexCliffordCoordinates.lean`, as a function on `E × E`).

## Main results

* `euclideanWedge_mul_self` — **(1)** `(x ∧ ξ)² = −|x ∧ ξ|²`; `euclideanWedge_eq` —
  `x ∧ ξ = x ξ + ⟨x, ξ⟩`.
* `fourierBesselKernelR_neg_right`, `fourierBesselKernelR_neg_left` — `J(x ∧ (−ξ)) = J(ξ ∧ x)` is
  `Φ_ν − Φ_{ν+1}/(m − 1) (x ∧ ξ)`, and `J((−x) ∧ ξ) = J(x ∧ (−ξ))`.
* `besselWedgeKernelR` — the kernel `K_ν(x ∧ ξ) = Φ_ν(|x ∧ ξ|²) + Φ_{ν+1}(|x ∧ ξ|²)/(2(ν + 1)) (x ∧ ξ)`
  of any order `ν`; `J` is `K_{(m−3)/2}` (`fourierBesselKernelR_eq_besselWedgeKernelR`), the
  cylindrical kernel `e^{x ∧ ξ}` of `Transform/CylindricalFourierKernel.lean` is `K_{−1/2}`;
  `hasTemperateGrowth_besselWedgeKernel`, `fderiv_besselWedgeKernel` — for `ν ≥ −1/2` it is smooth
  with polynomially bounded derivatives, its derivative `besselWedgeKernelDerivR`;
  `sum_besselWedgeKernelDerivR_mul_euclideanVec`, `sum_euclideanVec_mul_besselWedgeKernelDerivR` —
  its Dirac operators, `ξ K_ν(x ∧ (−ξ))` and `K_ν(x ∧ (−ξ)) x` up to
  `((m − 1)/(2(ν + 1)) − 1) Φ_{ν+1}` times `ξ`, resp. `x`, a term that vanishes for `ν = (m − 3)/2`.
* `hasTemperateGrowth_fourierBesselKernel` — `m ≥ 2`: the kernel is smooth on `E × E` with
  polynomially bounded derivatives.
* `fderiv_fourierBesselKernel` — its derivative, `fourierBesselKernelDerivR`.
* `sum_fourierBesselKernelDerivR_mul_euclideanVec` — **the right Dirac operator in `x`**:
  `∑ⱼ ∂_{xⱼ}J(x ∧ ξ) eⱼ = ξ J(x ∧ (−ξ))`;
  `sum_euclideanVec_mul_fourierBesselKernelDerivR` — **the left Dirac operator in `ξ`**:
  `∑ⱼ eⱼ ∂_{ξⱼ}J(x ∧ ξ) = J(x ∧ (−ξ)) x`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "ιm" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Vectors and bivectors of `ℝᵐ` in `ℝ_{0,m}` -/

/-- The vector variable `x = ∑ eⱼ xⱼ` in `ℝ_{0,m}`. -/
def euclideanVec (x : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m := ιm (WithLp.ofLp x)

/-- The bivector `x ∧ ξ`. -/
def euclideanWedge (x ξ : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m :=
  wedgeBivector (WithLp.ofLp x) (WithLp.ofLp ξ)

/-- `|x ∧ ξ|² = |x|²|ξ|² − ⟨x, ξ⟩²`. -/
def wedgeNormSq (x ξ : EuclideanSpace ℝ (Fin m)) : ℝ := ‖x‖ ^ 2 * ‖ξ‖ ^ 2 - ⟪x, ξ⟫ ^ 2

theorem wedgeNormSq_nonneg (x ξ : E) : 0 ≤ wedgeNormSq x ξ := by
  have h := abs_real_inner_le_norm x ξ
  have h2 : ⟪x, ξ⟫ ^ 2 ≤ (‖x‖ * ‖ξ‖) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [wedgeNormSq]; nlinarith

theorem wedgeNormSq_neg_right (x ξ : E) : wedgeNormSq x (-ξ) = wedgeNormSq x ξ := by
  simp [wedgeNormSq]

theorem wedgeNormSq_neg_left (x ξ : E) : wedgeNormSq (-x) ξ = wedgeNormSq x ξ := by
  simp [wedgeNormSq]

theorem wedgeNormSq_comm (x ξ : E) : wedgeNormSq ξ x = wedgeNormSq x ξ := by
  simp [wedgeNormSq, real_inner_comm, mul_comm]

theorem euclideanVec_add (x y : E) : euclideanVec (x + y) = euclideanVec x + euclideanVec y := by
  simp [euclideanVec]

theorem euclideanVec_smul (c : ℝ) (x : E) : euclideanVec (c • x) = c • euclideanVec x := by
  simp [euclideanVec]

theorem euclideanVec_neg (x : E) : euclideanVec (-x) = -euclideanVec x := by
  simp [euclideanVec]

/-- `x² = −|x|²`. -/
theorem euclideanVec_mul_self (x : E) :
    euclideanVec x * euclideanVec x = algebraMap ℝ _ (-‖x‖ ^ 2) := by
  rw [euclideanVec, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply, euclideanNormSq,
    EuclideanSpace.real_norm_sq_eq]

/-- `xξ + ξx = −2⟨x, ξ⟩`. -/
theorem euclideanVec_mul_add_mul (x ξ : E) :
    euclideanVec x * euclideanVec ξ + euclideanVec ξ * euclideanVec x =
        algebraMap ℝ _ (-2 * ⟪x, ξ⟫) := by
  have h := ι_mul_ι_add_ι_mul_ι (WithLp.ofLp x) (WithLp.ofLp ξ)
  rwa [ofLp_dotProduct_ofLp] at h

/-- **`x ∧ ξ = x ξ + ⟨x, ξ⟩`**. -/
theorem euclideanWedge_eq (x ξ : E) : euclideanWedge x ξ = euclideanVec x * euclideanVec ξ +
    algebraMap ℝ _ ⟪x, ξ⟫ := by
  rw [euclideanWedge, euclideanVec, euclideanVec, ι_mul_ι_eq_wedgeBivector, ofLp_dotProduct_ofLp,
      sub_add_cancel]

/-- **(1)**: `(x ∧ ξ)² = −|x ∧ ξ|² = ⟨x, ξ⟩² − |x|²|ξ|²`. -/
theorem euclideanWedge_mul_self (x ξ : E) : euclideanWedge x ξ * euclideanWedge x ξ =
    algebraMap ℝ _ (-wedgeNormSq x ξ) := by
  rw [euclideanWedge, wedgeBivector_mul_self, ofLp_dotProduct_ofLp, ofLp_dotProduct_ofLp,
    ofLp_dotProduct_ofLp, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, wedgeNormSq]

/-- **(1)** in both forms: `(x ∧ ξ)² = −|x ∧ ξ|²` and `−|x ∧ ξ|² = ⟨x, ξ⟩² − |x|²|ξ|²`. -/
theorem euclideanWedge_mul_self_eq (x ξ : E) :
    euclideanWedge x ξ * euclideanWedge x ξ = algebraMap ℝ _ (-wedgeNormSq x ξ) ∧
      -wedgeNormSq x ξ = ⟪x, ξ⟫ ^ 2 - ‖x‖ ^ 2 * ‖ξ‖ ^ 2 :=
  ⟨euclideanWedge_mul_self x ξ, by rw [wedgeNormSq]; ring⟩

theorem euclideanWedge_add_left (x y ξ : E) : euclideanWedge (x + y) ξ = euclideanWedge x ξ +
    euclideanWedge y ξ := by
  simp only [euclideanWedge_eq, euclideanVec_add, add_mul, inner_add_left, map_add]; abel

theorem euclideanWedge_add_right (x ξ η : E) : euclideanWedge x (ξ + η) = euclideanWedge x ξ +
    euclideanWedge x η := by
  simp only [euclideanWedge_eq, euclideanVec_add, mul_add, inner_add_right, map_add]; abel

theorem euclideanWedge_smul_left (c : ℝ) (x ξ : E) : euclideanWedge (c • x) ξ = c •
    euclideanWedge x ξ := by
  simp only [euclideanWedge_eq, euclideanVec_smul, smul_mul_assoc, real_inner_smul_left, smul_add,
    Algebra.algebraMap_eq_smul_one, smul_smul]

theorem euclideanWedge_smul_right (c : ℝ) (x ξ : E) : euclideanWedge x (c • ξ) = c •
    euclideanWedge x ξ := by
  simp only [euclideanWedge_eq, euclideanVec_smul, mul_smul_comm, real_inner_smul_right, smul_add,
    Algebra.algebraMap_eq_smul_one, smul_smul]

theorem euclideanWedge_neg_right (x ξ : E) : euclideanWedge x (-ξ) = -euclideanWedge x ξ := by
  rw [← neg_one_smul ℝ ξ, euclideanWedge_smul_right, neg_one_smul]

theorem euclideanWedge_neg_left (x ξ : E) : euclideanWedge (-x) ξ = -euclideanWedge x ξ := by
  rw [← neg_one_smul ℝ x, euclideanWedge_smul_left, neg_one_smul]

theorem euclideanWedge_swap (x ξ : E) : euclideanWedge ξ x = -euclideanWedge x ξ :=
    wedgeBivector_swap _ _

/-- `x ∧ x = 0`. -/
theorem euclideanWedge_self (x : E) : euclideanWedge x x = 0 := by
  have h := euclideanWedge_swap x x
  have : (2 : ℝ) • euclideanWedge x x = 0 := by rw [two_smul]; nth_rw 1 [h]; abel
  exact (smul_eq_zero.1 this).resolve_left two_ne_zero

/-- The conjugate of the bivector `x ∧ ξ` is `−(x ∧ ξ)`. -/
theorem cliffordConj_euclideanWedge (x ξ : E) : cliffordConj (euclideanWedge x ξ) =
    -euclideanWedge x ξ := by
  rw [← euclideanWedge_swap, euclideanWedge_eq x ξ, euclideanWedge_eq ξ x, real_inner_comm ξ x,
    map_add, cliffordConj_mul, Algebra.algebraMap_eq_smul_one, map_smul, cliffordConj_one,
    euclideanVec, euclideanVec, cliffordConj_ι, cliffordConj_ι, neg_mul_neg]

/-- `ξ (x ∧ ξ) = −(x ∧ ξ) ξ`. -/
theorem euclideanVec_right_mul_euclideanWedge (x ξ : E) : euclideanVec ξ * euclideanWedge x ξ =
    -(euclideanWedge x ξ * euclideanVec ξ) :=
  ι_mul_wedgeBivector_right _ _

/-- `x (x ∧ ξ) = −(x ∧ ξ) x`. -/
theorem euclideanVec_left_mul_euclideanWedge (x ξ : E) : euclideanVec x * euclideanWedge x ξ =
    -(euclideanWedge x ξ * euclideanVec x) :=
  ι_mul_wedgeBivector_left _ _

/-- `(x ∧ ξ) ξ = −|ξ|² x + ⟨x, ξ⟩ ξ`. -/
theorem euclideanWedge_mul_euclideanVec_right (x ξ : E) :
    euclideanWedge x ξ * euclideanVec ξ = (-‖ξ‖ ^ 2) • euclideanVec x + ⟪x, ξ⟫ •
        euclideanVec ξ := by
  rw [euclideanWedge_eq, add_mul, mul_assoc, euclideanVec_mul_self, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]

/-- `x (x ∧ ξ) = −|x|² ξ + ⟨x, ξ⟩ x`. -/
theorem euclideanVec_mul_euclideanWedge_left (x ξ : E) :
    euclideanVec x * euclideanWedge x ξ = (-‖x‖ ^ 2) • euclideanVec ξ + ⟪x, ξ⟫ •
        euclideanVec x := by
  rw [euclideanWedge_eq, mul_add, ← mul_assoc, euclideanVec_mul_self,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one]

/-- The unit vector `eⱼ` of `E`. -/
theorem euclideanVec_single (j : Fin m) :
    euclideanVec (EuclideanSpace.single j (1 : ℝ)) = euclideanCliffordGenerator j := by
  rw [euclideanVec, euclideanCliffordGenerator]
  congr 1

/-- `∑ⱼ ξⱼ eⱼ = ξ`. -/
theorem sum_smul_euclideanVec_single (ξ : E) :
    ∑ j, ξ j • euclideanVec (EuclideanSpace.single j (1 : ℝ)) = euclideanVec ξ := by
  simp_rw [euclideanVec_single]
  rw [euclideanVec, ι_eq_sum_smul_generator]
  rfl

/-- `eⱼ ξ eⱼ = ξ − 2ξⱼ eⱼ`. -/
theorem euclideanVec_single_mul_mul_single (ξ : E) (j : Fin m) :
    euclideanVec (EuclideanSpace.single j (1 : ℝ)) * euclideanVec ξ *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      euclideanVec ξ - (2 * ξ j) • euclideanVec (EuclideanSpace.single j (1 : ℝ)) := by
  set e := euclideanVec (EuclideanSpace.single j (1 : ℝ)) with he
  have h1 : e * euclideanVec ξ = algebraMap ℝ _ (-2 * ⟪EuclideanSpace.single j (1 : ℝ), ξ⟫) -
      euclideanVec ξ * e := by rw [← euclideanVec_mul_add_mul]; abel
  have hee : e * e = -1 := by rw [he, euclideanVec_single, euclideanCliffordGenerator_sq]
  have hin : ⟪EuclideanSpace.single j (1 : ℝ), ξ⟫ = ξ j := by
    simp [EuclideanSpace.inner_single_left]
  rw [h1, sub_mul, mul_assoc, hee, hin, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [mul_neg, mul_one]
  have : (-2 * ξ j) • e = -((2 * ξ j) • e) := by rw [← neg_smul]; ring_nf
  rw [this]; abel

/-- **`∑ⱼ (eⱼ ∧ ξ) eⱼ = (m − 1) ξ`**. -/
theorem sum_euclideanWedge_single_mul_euclideanVec_single (ξ : E) :
    ∑ j, euclideanWedge (EuclideanSpace.single j (1 : ℝ)) ξ *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      ((m : ℝ) - 1) • euclideanVec ξ := by
  have h : ∀ j, euclideanWedge (EuclideanSpace.single j (1 : ℝ)) ξ *
      euclideanVec (EuclideanSpace.single j 1) =
      euclideanVec ξ - (2 * ξ j) • euclideanVec (EuclideanSpace.single j (1 : ℝ)) +
        ξ j • euclideanVec (EuclideanSpace.single j (1 : ℝ)) := fun j => by
    have hin : ⟪EuclideanSpace.single j (1 : ℝ), ξ⟫ = ξ j := by
      simp [EuclideanSpace.inner_single_left]
    rw [euclideanWedge_eq, add_mul, euclideanVec_single_mul_mul_single, hin,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
    sum_smul_euclideanVec_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- **`∑ⱼ eⱼ (x ∧ eⱼ) = (m − 1) x`**. -/
theorem sum_euclideanVec_single_mul_euclideanWedge_single (x : E) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        euclideanWedge x (EuclideanSpace.single j (1 : ℝ)) =
      ((m : ℝ) - 1) • euclideanVec x := by
  have h : ∀ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
      euclideanWedge x (EuclideanSpace.single j 1) =
      euclideanVec x - (2 * x j) • euclideanVec (EuclideanSpace.single j (1 : ℝ)) +
        x j • euclideanVec (EuclideanSpace.single j (1 : ℝ)) := fun j => by
    have hin : ⟪x, EuclideanSpace.single j (1 : ℝ)⟫ = x j := by
      simp [EuclideanSpace.inner_single_right]
    rw [euclideanWedge_eq, mul_add, ← mul_assoc, euclideanVec_single_mul_mul_single, hin,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
    sum_smul_euclideanVec_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  module

/-! ## The kernel -/

variable (m) in
/-- The order `ν = (m − 3)/2` of the even part of the kernel. -/
def fourierBesselIndex : ℝ := ((m : ℝ) - 3) / 2

theorem fourierBesselIndex_ge (hm : 2 ≤ m) : -1 / 2 ≤ fourierBesselIndex m := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [fourierBesselIndex]; linarith

theorem fourierBesselIndex_add_one_mul_two : 2 * (fourierBesselIndex m + 1) = (m : ℝ) - 1 := by
  rw [fourierBesselIndex]; ring

/-- **The Fourier–Bessel kernel** `J(x ∧ ξ) = Φ_ν(|x ∧ ξ|²) + Φ_{ν+1}(|x ∧ ξ|²)/(m − 1) (x ∧ ξ)`,
`ν = (m − 3)/2`, in `ℝ_{0,m}`. -/
def fourierBesselKernelR (x ξ : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m :=
  besselProfile (fourierBesselIndex m) (wedgeNormSq x ξ) • (1 : EuclideanCliffordAlgebra m) +
    (besselProfile (fourierBesselIndex m + 1) (wedgeNormSq x ξ) / ((m : ℝ) - 1)) •
        euclideanWedge x ξ

/-- `J(x ∧ (−ξ)) = Φ_ν − Φ_{ν+1}/(m − 1) (x ∧ ξ)`. -/
theorem fourierBesselKernelR_neg_right (x ξ : E) :
    fourierBesselKernelR x (-ξ) =
      besselProfile (fourierBesselIndex m) (wedgeNormSq x ξ) • (1 : EuclideanCliffordAlgebra m) -
        (besselProfile (fourierBesselIndex m + 1) (wedgeNormSq x ξ) / ((m : ℝ) - 1)) •
            euclideanWedge x ξ := by
  rw [fourierBesselKernelR, wedgeNormSq_neg_right, euclideanWedge_neg_right, smul_neg,
      ← sub_eq_add_neg]

/-- `J((−x) ∧ ξ) = J(x ∧ (−ξ))`. -/
theorem fourierBesselKernelR_neg_left (x ξ : E) :
    fourierBesselKernelR (-x) ξ = fourierBesselKernelR x (-ξ) := by
  rw [fourierBesselKernelR, fourierBesselKernelR, wedgeNormSq_neg_left, wedgeNormSq_neg_right,
    euclideanWedge_neg_left, euclideanWedge_neg_right]

/-- `J(ξ ∧ x) = J(x ∧ (−ξ))`. -/
theorem fourierBesselKernelR_swap (x ξ : E) :
    fourierBesselKernelR ξ x = fourierBesselKernelR x (-ξ) := by
  rw [fourierBesselKernelR, fourierBesselKernelR, wedgeNormSq_neg_right, wedgeNormSq_comm,
    euclideanWedge_swap, euclideanWedge_neg_right]

/-! ## In the coordinates `ℂ_m` -/

variable (m) in
/-- The bilinear map `(x, ξ) ↦ x ∧ ξ` into `ℂ_m`. -/
def euclideanWedgeCL : E →L[ℝ] E →L[ℝ] CliffordCoordVec m :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] CliffordCoordVec m) ≃ₗ[ℝ] _).toLinearMap ∘ₗ
      LinearMap.mk₂ ℝ (fun x ξ => cliffordC m (euclideanWedge x ξ))
        (fun x y ξ => by rw [euclideanWedge_add_left, map_add])
        (fun c x ξ => by rw [euclideanWedge_smul_left, map_smul])
        (fun x ξ η => by rw [euclideanWedge_add_right, map_add])
        (fun c x ξ => by rw [euclideanWedge_smul_right, map_smul]))

@[simp]
theorem euclideanWedgeCL_apply (x ξ : E) : euclideanWedgeCL m x ξ =
    cliffordC m (euclideanWedge x ξ) := rfl

theorem hasTemperateGrowth_wedgeNormSq :
    (fun p : E × E => wedgeNormSq p.1 p.2).HasTemperateGrowth := by
  exact (hasTemperateGrowth_norm_sq_mul_norm_sq :
    (fun p : E × E => ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2).HasTemperateGrowth).sub
    ((hasTemperateGrowth_inner_prod : (fun p : E × E => ⟪p.1, p.2⟫).HasTemperateGrowth).pow 2)

variable (m) in
/-- **The Fourier–Bessel kernel in `ℂ_m`**, `p = (x, ξ) ↦ J(x ∧ ξ)`. -/
def fourierBesselKernel (p : E × E) : CliffordCoordVec m :=
  cliffordC m (fourierBesselKernelR p.1 p.2)

theorem fourierBesselKernel_eq (p : E × E) :
    fourierBesselKernel m p =
      besselProfile (fourierBesselIndex m) (wedgeNormSq p.1 p.2) • cliffordC m 1 +
        (besselProfile (fourierBesselIndex m + 1) (wedgeNormSq p.1 p.2) / ((m : ℝ) - 1)) •
          euclideanWedgeCL m p.1 p.2 := by
  rw [fourierBesselKernel, fourierBesselKernelR, map_add, map_smul, map_smul,
      euclideanWedgeCL_apply]

/-! ## The derivative of `|x ∧ ξ|²` -/

/-- The derivative of `|x ∧ ξ|²` in the direction `(a, b)`. -/
def wedgeNormSqDeriv (x ξ a b : E) : ℝ :=
  2 * ⟪x, a⟫ * ‖ξ‖ ^ 2 + 2 * ‖x‖ ^ 2 * ⟪ξ, b⟫ - 2 * ⟪x, ξ⟫ * (⟪a, ξ⟫ + ⟪x, b⟫)

theorem hasDerivAt_wedgeNormSq_line (x ξ a b : E) :
    HasDerivAt (fun t : ℝ => wedgeNormSq (x + t • a) (ξ + t • b)) (wedgeNormSqDeriv x ξ a b) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hξ : HasDerivAt (fun t : ℝ => ξ + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add ξ
  have h := (hx.norm_sq.mul hξ.norm_sq).sub ((hx.inner ℝ hξ).pow 2)
  refine h.congr_deriv ?_
  simp only [wedgeNormSqDeriv, Nat.cast_ofNat, zero_smul, add_zero]
  ring

/-- `∑ⱼ D_{eⱼ}|x ∧ ξ|² eⱼ = 2|ξ|² x − 2⟨x, ξ⟩ ξ`. -/
theorem sum_wedgeNormSqDeriv_left_smul (x ξ : E) :
    ∑ j, wedgeNormSqDeriv x ξ (EuclideanSpace.single j (1 : ℝ)) 0 •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (2 * ‖ξ‖ ^ 2) • euclideanVec x - (2 * ⟪x, ξ⟫) • euclideanVec ξ := by
  have h : ∀ j, wedgeNormSqDeriv x ξ (EuclideanSpace.single j (1 : ℝ)) 0 =
      (2 * ‖ξ‖ ^ 2) * x j - (2 * ⟪x, ξ⟫) * ξ j := fun j => by
    simp [wedgeNormSqDeriv, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
    ring
  simp_rw [h, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
      sum_smul_euclideanVec_single]

/-- `∑ⱼ eⱼ D_{eⱼ}|x ∧ ξ|² = 2|x|² ξ − 2⟨x, ξ⟩ x` (derivative in `ξ`). -/
theorem sum_wedgeNormSqDeriv_right_smul (x ξ : E) :
    ∑ j, wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j (1 : ℝ)) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (2 * ‖x‖ ^ 2) • euclideanVec ξ - (2 * ⟪x, ξ⟫) • euclideanVec x := by
  have h : ∀ j, wedgeNormSqDeriv x ξ 0 (EuclideanSpace.single j (1 : ℝ)) =
      (2 * ‖x‖ ^ 2) * ξ j - (2 * ⟪x, ξ⟫) * x j := fun j => by
    simp [wedgeNormSqDeriv, EuclideanSpace.inner_single_right]
  simp_rw [h, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum,
      sum_smul_euclideanVec_single]

/-- `(x ∧ ξ) x = |x|² ξ − ⟨x, ξ⟩ x`. -/
theorem euclideanWedge_mul_euclideanVec_left (x ξ : E) :
    euclideanWedge x ξ * euclideanVec x = ‖x‖ ^ 2 • euclideanVec ξ - ⟪x, ξ⟫ • euclideanVec x := by
  have h := euclideanVec_left_mul_euclideanWedge x ξ
  rw [euclideanVec_mul_euclideanWedge_left] at h
  linear_combination (norm := module) h

/-- `ξ (x ∧ ξ) = |ξ|² x − ⟨x, ξ⟩ ξ`. -/
theorem euclideanVec_mul_euclideanWedge_right (x ξ : E) :
    euclideanVec ξ * euclideanWedge x ξ = ‖ξ‖ ^ 2 • euclideanVec x - ⟪x, ξ⟫ • euclideanVec ξ := by
  rw [euclideanVec_right_mul_euclideanWedge, euclideanWedge_mul_euclideanVec_right]; module

theorem euclideanWedge_zero_right (x : E) : euclideanWedge x 0 = 0 := by
  simpa using euclideanWedge_smul_right 0 x x

theorem euclideanWedge_zero_left (ξ : E) : euclideanWedge 0 ξ = 0 := by
  simpa using euclideanWedge_smul_left 0 ξ ξ

/-! ## The Bessel–wedge kernel of order `ν` -/

/-- **The Bessel–wedge kernel of order `ν`**,
`K_ν(x ∧ ξ) = Φ_ν(|x ∧ ξ|²) + Φ_{ν+1}(|x ∧ ξ|²)/(2(ν + 1)) (x ∧ ξ)`, in `ℝ_{0,m}`: the
Fourier–Bessel kernel is `ν = (m − 3)/2` (`fourierBesselKernelR_eq_besselWedgeKernelR`), the
cylindrical Fourier kernel `e^{x ∧ ξ}` is `ν = −1/2` (`Transform/CylindricalFourierKernel.lean`). -/
def besselWedgeKernelR (ν : ℝ) (x ξ : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m :=
  besselProfile ν (wedgeNormSq x ξ) • (1 : EuclideanCliffordAlgebra m) +
    (besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) • euclideanWedge x ξ

/-- `K_ν(x ∧ (−ξ)) = Φ_ν − Φ_{ν+1}/(2(ν + 1)) (x ∧ ξ)`. -/
theorem besselWedgeKernelR_neg_right (ν : ℝ) (x ξ : E) :
    besselWedgeKernelR ν x (-ξ) =
      besselProfile ν (wedgeNormSq x ξ) • (1 : EuclideanCliffordAlgebra m) -
        (besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) • euclideanWedge x ξ := by
  rw [besselWedgeKernelR, wedgeNormSq_neg_right, euclideanWedge_neg_right, smul_neg,
    ← sub_eq_add_neg]

/-- `K_ν(x ∧ ξ)` in `ℂ_m`. -/
theorem cliffordC_besselWedgeKernelR (ν : ℝ) (x ξ : E) :
    cliffordC m (besselWedgeKernelR ν x ξ) =
      besselProfile ν (wedgeNormSq x ξ) • cliffordC m 1 +
        (besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) • euclideanWedgeCL m x ξ := by
  rw [besselWedgeKernelR, map_add, map_smul, map_smul, euclideanWedgeCL_apply]

/-- **The kernel of order `ν ≥ −1/2` has temperate growth** on `E × E`. -/
theorem hasTemperateGrowth_besselWedgeKernel {ν : ℝ} (hν : -1 / 2 ≤ ν) :
    (fun p : E × E => cliffordC m (besselWedgeKernelR ν p.1 p.2)).HasTemperateGrowth := by
  have h0 := hasTemperateGrowth_besselProfile_comp hν hasTemperateGrowth_wedgeNormSq
    (fun p : E × E => wedgeNormSq_nonneg p.1 p.2)
  have h1 := hasTemperateGrowth_besselProfile_comp (μ := ν + 1) (by linarith)
    hasTemperateGrowth_wedgeNormSq (fun p : E × E => wedgeNormSq_nonneg p.1 p.2)
  have h := (h0.smul (Function.HasTemperateGrowth.const (cliffordC m 1))).add
    ((h1.mul (Function.HasTemperateGrowth.const (2 * (ν + 1))⁻¹)).smul
      (hasTemperateGrowth_bilinear_prod (euclideanWedgeCL m)))
  convert h using 1
  funext p
  rw [cliffordC_besselWedgeKernelR]
  simp only [Pi.add_apply, Pi.smul_apply', Pi.mul_apply, div_eq_mul_inv]

/-- **The derivative of the kernel of order `ν`** at `(x, ξ)` in the direction `(a, b)`, in
`ℝ_{0,m}`: `Φ_ν′ D + (Φ_{ν+1}′ D/(2(ν + 1))) (x ∧ ξ) + Φ_{ν+1}/(2(ν + 1)) (a ∧ ξ + x ∧ b)`, `D`
the derivative of `|x ∧ ξ|²` and `Φ_μ′ = −Φ_{μ+1}/(4(μ + 1))`. -/
def besselWedgeKernelDerivR (ν : ℝ) (x ξ a b : E) : EuclideanCliffordAlgebra m :=
  (-(besselProfile (ν + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1)) * wedgeNormSqDeriv x ξ a b) •
      (1 : EuclideanCliffordAlgebra m) +
    (-(besselProfile (ν + 1 + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1 + 1)) *
        wedgeNormSqDeriv x ξ a b / (2 * (ν + 1))) • euclideanWedge x ξ +
    (besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) •
        (euclideanWedge a ξ + euclideanWedge x b)

theorem hasDerivAt_besselWedgeKernel_line {ν : ℝ} (hν : -1 < ν) (x ξ a b : E) :
    HasDerivAt (fun t : ℝ => cliffordC m (besselWedgeKernelR ν (x + t • a) (ξ + t • b)))
      (cliffordC m (besselWedgeKernelDerivR ν x ξ a b)) 0 := by
  have hq := hasDerivAt_wedgeNormSq_line x ξ a b
  have hq0 : wedgeNormSq (x + (0 : ℝ) • a) (ξ + (0 : ℝ) • b) = wedgeNormSq x ξ := by simp
  have h0 := ((hasDerivAt_besselProfile hν (wedgeNormSq x ξ)).comp_of_eq (0 : ℝ) hq
      hq0.symm).smul_const (cliffordC m 1)
  have h1 := ((hasDerivAt_besselProfile (μ := ν + 1) (by linarith)
      (wedgeNormSq x ξ)).comp_of_eq (0 : ℝ) hq hq0.symm).div_const (2 * (ν + 1))
  have hx : HasDerivAt (fun t : ℝ => x + t • a) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hξ : HasDerivAt (fun t : ℝ => ξ + t • b) b 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const b).const_add ξ
  have hW : HasDerivAt (fun t : ℝ => euclideanWedgeCL m (x + t • a) (ξ + t • b))
      (euclideanWedgeCL m x b + euclideanWedgeCL m a ξ) 0 := by
    simpa using (euclideanWedgeCL m).hasDerivAt_of_bilinear (fun _ => hx) (fun _ => hξ)
  simp_rw [cliffordC_besselWedgeKernelR]
  refine (h0.add (h1.smul hW)).congr_deriv ?_
  simp only [besselWedgeKernelDerivR, map_add, map_smul, euclideanWedgeCL_apply,
    zero_smul, add_zero, Function.comp_apply]
  abel_nf

/-- **The derivative of the kernel of order `ν ≥ −1/2`**: `DK_ν(x, ξ)(a, b)` is
`besselWedgeKernelDerivR`. -/
theorem fderiv_besselWedgeKernel {ν : ℝ} (hν : -1 / 2 ≤ ν) (p v : E × E) :
    fderiv ℝ (fun p : E × E => cliffordC m (besselWedgeKernelR ν p.1 p.2)) p v =
      cliffordC m (besselWedgeKernelDerivR ν p.1 p.2 v.1 v.2) := by
  have hK := (hasTemperateGrowth_besselWedgeKernel (m := m) hν).1.differentiable (by simp)
  have hℓ : HasDerivAt (fun t : ℝ => p + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
  have h1 := (hK (p + (0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hℓ
  simp only [zero_smul, add_zero] at h1
  exact h1.unique (hasDerivAt_besselWedgeKernel_line (by linarith) p.1 p.2 v.1 v.2)

/-- `−Φ_{ν+2}(q)/(4(ν + 2)) · 2q/(2(ν + 1)) + Φ_{ν+1}(q) = Φ_ν(q)`. -/
theorem besselProfile_wedge_recurrence {ν : ℝ} (hν : -1 < ν) (q : ℝ) :
    -(besselProfile (ν + 1 + 1) q) / (4 * (ν + 1 + 1)) * (2 * q) / (2 * (ν + 1)) +
        besselProfile (ν + 1) q = besselProfile ν q := by
  have h := besselProfile_recurrence hν q
  rw [show ν + 2 = ν + 1 + 1 by ring] at h
  rw [← h]
  have h1 : ν + 1 ≠ 0 := by linarith
  have h2 : ν + 1 + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **The right Dirac operator of the kernel of order `ν` in `x`**:
`∑ⱼ ∂_{xⱼ}K_ν(x ∧ ξ) eⱼ = ξ K_ν(x ∧ (−ξ)) + ((m − 1)/(2(ν + 1)) − 1) Φ_{ν+1}(|x ∧ ξ|²) ξ`. -/
theorem sum_besselWedgeKernelDerivR_mul_euclideanVec {ν : ℝ} (hν : -1 < ν) (x ξ : E) :
    ∑ j, besselWedgeKernelDerivR ν x ξ (EuclideanSpace.single j (1 : ℝ)) 0 *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      euclideanVec ξ * besselWedgeKernelR ν x (-ξ) +
        ((((m : ℝ) - 1) / (2 * (ν + 1)) - 1) * besselProfile (ν + 1) (wedgeNormSq x ξ)) •
          euclideanVec ξ := by
  have hD : ∀ j, besselWedgeKernelDerivR ν x ξ (EuclideanSpace.single j (1 : ℝ)) 0 *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (-(besselProfile (ν + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1))) •
          (wedgeNormSqDeriv x ξ (EuclideanSpace.single j (1 : ℝ)) 0 •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
        (-(besselProfile (ν + 1 + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1 + 1)) /
            (2 * (ν + 1))) • (euclideanWedge x ξ *
                (wedgeNormSqDeriv x ξ (EuclideanSpace.single j (1 : ℝ)) 0 •
              euclideanVec (EuclideanSpace.single j (1 : ℝ)))) +
          (besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) •
            (euclideanWedge (EuclideanSpace.single j (1 : ℝ)) ξ *
              euclideanVec (EuclideanSpace.single j (1 : ℝ))) := fun j => by
    simp only [besselWedgeKernelDerivR, euclideanWedge_zero_right, add_zero, add_mul,
      smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
    congr 2; ring_nf
  simp_rw [hD, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.mul_sum]
  rw [sum_wedgeNormSqDeriv_left_smul, sum_euclideanWedge_single_mul_euclideanVec_single,
      besselWedgeKernelR_neg_right]
  simp only [mul_sub, mul_smul_comm, mul_one, euclideanVec_mul_euclideanWedge_right,
    euclideanWedge_mul_euclideanVec_right, euclideanWedge_mul_euclideanVec_left]
  have hrec := besselProfile_wedge_recurrence hν (wedgeNormSq x ξ)
  have hν1 : ν + 1 ≠ 0 := by linarith
  have h2 : -(besselProfile (ν + 1) (wedgeNormSq x ξ)) / (4 * (ν + 1)) * 2 =
      -(besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1))) := by field_simp; ring
  have h3 : besselProfile (ν + 1) (wedgeNormSq x ξ) / (2 * (ν + 1)) * ((m : ℝ) - 1) =
      besselProfile (ν + 1) (wedgeNormSq x ξ) +
        (((m : ℝ) - 1) / (2 * (ν + 1)) - 1) * besselProfile (ν + 1) (wedgeNormSq x ξ) := by
    ring
  rw [← hrec]
  simp only [wedgeNormSq] at h2 h3 ⊢
  linear_combination (norm := module) h2 • (‖ξ‖ ^ 2 • euclideanVec x - ⟪x, ξ⟫ • euclideanVec ξ) +
      h3 • euclideanVec ξ

/-- **The left Dirac operator of the kernel of order `ν` in `ξ`**:
`∑ⱼ eⱼ ∂_{ξⱼ}K_ν(x ∧ η) = K_ν(x ∧ (−η)) x + ((m − 1)/(2(ν + 1)) − 1) Φ_{ν+1}(|x ∧ η|²) x`. -/
theorem sum_euclideanVec_mul_besselWedgeKernelDerivR {ν : ℝ} (hν : -1 < ν) (x η : E) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        besselWedgeKernelDerivR ν x η 0 (EuclideanSpace.single j (1 : ℝ)) =
      besselWedgeKernelR ν x (-η) * euclideanVec x +
        ((((m : ℝ) - 1) / (2 * (ν + 1)) - 1) * besselProfile (ν + 1) (wedgeNormSq x η)) •
          euclideanVec x := by
  have hD : ∀ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        besselWedgeKernelDerivR ν x η 0 (EuclideanSpace.single j (1 : ℝ)) =
      (-(besselProfile (ν + 1) (wedgeNormSq x η)) / (4 * (ν + 1))) •
          (wedgeNormSqDeriv x η 0 (EuclideanSpace.single j (1 : ℝ)) •
            euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
        (-(besselProfile (ν + 1 + 1) (wedgeNormSq x η)) / (4 * (ν + 1 + 1)) /
            (2 * (ν + 1))) • ((wedgeNormSqDeriv x η 0 (EuclideanSpace.single j (1 : ℝ)) •
              euclideanVec (EuclideanSpace.single j (1 : ℝ))) * euclideanWedge x η) +
          (besselProfile (ν + 1) (wedgeNormSq x η) / (2 * (ν + 1))) •
            (euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
              euclideanWedge x (EuclideanSpace.single j (1 : ℝ))) := fun j => by
    simp only [besselWedgeKernelDerivR, euclideanWedge_zero_left, zero_add, mul_add,
      smul_mul_assoc, mul_one, mul_smul_comm, smul_smul]
    congr 2; ring_nf
  simp_rw [hD, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_mul]
  rw [sum_wedgeNormSqDeriv_right_smul, sum_euclideanVec_single_mul_euclideanWedge_single,
      besselWedgeKernelR_neg_right]
  simp only [sub_mul, smul_mul_assoc, one_mul, euclideanVec_mul_euclideanWedge_right,
    euclideanWedge_mul_euclideanVec_left, euclideanVec_mul_euclideanWedge_left]
  have hrec := besselProfile_wedge_recurrence hν (wedgeNormSq x η)
  have hν1 : ν + 1 ≠ 0 := by linarith
  have h2 : -(besselProfile (ν + 1) (wedgeNormSq x η)) / (4 * (ν + 1)) * 2 =
      -(besselProfile (ν + 1) (wedgeNormSq x η) / (2 * (ν + 1))) := by field_simp; ring
  have h3 : besselProfile (ν + 1) (wedgeNormSq x η) / (2 * (ν + 1)) * ((m : ℝ) - 1) =
      besselProfile (ν + 1) (wedgeNormSq x η) +
        (((m : ℝ) - 1) / (2 * (ν + 1)) - 1) * besselProfile (ν + 1) (wedgeNormSq x η) := by
    ring
  rw [← hrec]
  simp only [wedgeNormSq] at h2 h3 ⊢
  linear_combination (norm := module) h2 • (‖x‖ ^ 2 • euclideanVec η - ⟪x, η⟫ • euclideanVec x) +
      h3 • euclideanVec x

/-! ## The Fourier–Bessel kernel as the kernel of order `(m − 3)/2` -/

/-- `J(x ∧ ξ) = K_ν(x ∧ ξ)`, `ν = (m − 3)/2`: `2(ν + 1) = m − 1`. -/
theorem fourierBesselKernelR_eq_besselWedgeKernelR (x ξ : E) :
    fourierBesselKernelR x ξ = besselWedgeKernelR (fourierBesselIndex m) x ξ := by
  rw [besselWedgeKernelR, fourierBesselIndex_add_one_mul_two, fourierBesselKernelR]

theorem fourierBesselKernel_eq_besselWedgeKernelR :
    fourierBesselKernel m = fun p : E × E =>
      cliffordC m (besselWedgeKernelR (fourierBesselIndex m) p.1 p.2) :=
  funext fun p => by rw [fourierBesselKernel, fourierBesselKernelR_eq_besselWedgeKernelR]

/-- **The kernel has temperate growth** on `E × E`, `m ≥ 2`. -/
theorem hasTemperateGrowth_fourierBesselKernel (hm : 2 ≤ m) :
    (fourierBesselKernel m).HasTemperateGrowth := by
  rw [fourierBesselKernel_eq_besselWedgeKernelR]
  exact hasTemperateGrowth_besselWedgeKernel (fourierBesselIndex_ge hm)

/-- **The derivative of the kernel** at `(x, ξ)` in the direction `(a, b)`, in `ℝ_{0,m}`:
`Φ_ν′ D + (Φ_{ν+1}′ D/(m − 1)) (x ∧ ξ) + Φ_{ν+1}/(m − 1) (a ∧ ξ + x ∧ b)`, `D` the derivative of
`|x ∧ ξ|²`. -/
def fourierBesselKernelDerivR (x ξ a b : E) : EuclideanCliffordAlgebra m :=
  (-(besselProfile (fourierBesselIndex m + 1) (wedgeNormSq x ξ)) /
      (4 * (fourierBesselIndex m + 1)) * wedgeNormSqDeriv x ξ a b) •
      (1 : EuclideanCliffordAlgebra m) +
    (-(besselProfile (fourierBesselIndex m + 1 + 1) (wedgeNormSq x ξ)) /
        (4 * (fourierBesselIndex m + 1 + 1)) *
        wedgeNormSqDeriv x ξ a b / ((m : ℝ) - 1)) • euclideanWedge x ξ +
    (besselProfile (fourierBesselIndex m + 1) (wedgeNormSq x ξ) / ((m : ℝ) - 1)) •
        (euclideanWedge a ξ + euclideanWedge x b)

theorem fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR (x ξ a b : E) :
    fourierBesselKernelDerivR x ξ a b =
      besselWedgeKernelDerivR (fourierBesselIndex m) x ξ a b := by
  rw [besselWedgeKernelDerivR, fourierBesselIndex_add_one_mul_two, fourierBesselKernelDerivR]

theorem hasDerivAt_fourierBesselKernel_line (hm : 2 ≤ m) (x ξ a b : E) :
    HasDerivAt (fun t : ℝ => fourierBesselKernel m (x + t • a, ξ + t • b))
      (cliffordC m (fourierBesselKernelDerivR x ξ a b)) 0 := by
  rw [fourierBesselKernel_eq_besselWedgeKernelR, fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR]
  exact hasDerivAt_besselWedgeKernel_line (by linarith [fourierBesselIndex_ge hm]) x ξ a b

/-- **The derivative of the kernel**: `DJ(x, ξ)(a, b)` is `fourierBesselKernelDerivR`. -/
theorem fderiv_fourierBesselKernel (hm : 2 ≤ m) (p v : E × E) :
    fderiv ℝ (fourierBesselKernel m) p v =
      cliffordC m (fourierBesselKernelDerivR p.1 p.2 v.1 v.2) := by
  rw [fourierBesselKernel_eq_besselWedgeKernelR, fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR]
  exact fderiv_besselWedgeKernel (fourierBesselIndex_ge hm) p v

/-! ## The Dirac operators of the kernel -/

theorem fourierBesselIndex_add_one_ne_zero (hm : 2 ≤ m) : fourierBesselIndex m + 1 ≠ 0 := by
  have := fourierBesselIndex_ge hm; intro h; linarith

theorem fourierBesselIndex_add_two_ne_zero (hm : 2 ≤ m) : fourierBesselIndex m + 1 + 1 ≠ 0 := by
  have := fourierBesselIndex_ge hm; intro h; linarith

theorem cast_sub_one_ne_zero (hm : 2 ≤ m) : (m : ℝ) - 1 ≠ 0 := by
  have : (2 : ℝ) ≤ m := by exact_mod_cast hm
  intro h; linarith

/-- `2q Φ_{ν+1}′/(m − 1) + Φ_{ν+1}`, in the closed form `Φ_ν`. -/
theorem besselProfile_fourierBesselIndex_recurrence (hm : 2 ≤ m) (q : ℝ) :
    -(besselProfile (fourierBesselIndex m + 1 + 1) q) / (4 * (fourierBesselIndex m + 1 + 1)) *
        (2 * q) / ((m : ℝ) - 1) +
        besselProfile (fourierBesselIndex m + 1) q = besselProfile (fourierBesselIndex m) q := by
  rw [← fourierBesselIndex_add_one_mul_two]
  exact besselProfile_wedge_recurrence (by linarith [fourierBesselIndex_ge hm]) q

/-- `(m − 1)/(2(ν + 1)) − 1 = 0` for `ν = (m − 3)/2`: the extra term of the Dirac operators of
`K_ν` vanishes. -/
theorem cast_sub_one_div_fourierBesselIndex_sub_one (hm : 2 ≤ m) :
    ((m : ℝ) - 1) / (2 * (fourierBesselIndex m + 1)) - 1 = 0 := by
  rw [fourierBesselIndex_add_one_mul_two, div_self (cast_sub_one_ne_zero hm), sub_self]

/-- **The right Dirac operator of the kernel in `x`**: `∑ⱼ ∂_{xⱼ}J(x ∧ ξ) eⱼ = ξ J(x ∧ (−ξ))`. -/
theorem sum_fourierBesselKernelDerivR_mul_euclideanVec (hm : 2 ≤ m) (x ξ : E) :
    ∑ j, fourierBesselKernelDerivR x ξ (EuclideanSpace.single j (1 : ℝ)) 0 *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) = euclideanVec ξ *
            fourierBesselKernelR x (-ξ) := by
  simp only [fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR,
    fourierBesselKernelR_eq_besselWedgeKernelR]
  rw [sum_besselWedgeKernelDerivR_mul_euclideanVec (by linarith [fourierBesselIndex_ge hm]),
    cast_sub_one_div_fourierBesselIndex_sub_one hm, zero_mul, zero_smul, add_zero]

/-- **The left Dirac operator of the kernel in `ξ`**: `∑ⱼ eⱼ ∂_{ξⱼ}J(x ∧ η) = J(x ∧ (−η)) x`. -/
theorem sum_euclideanVec_mul_fourierBesselKernelDerivR (hm : 2 ≤ m) (x η : E) :
    ∑ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
        fourierBesselKernelDerivR x η 0 (EuclideanSpace.single j (1 : ℝ)) =
      fourierBesselKernelR x (-η) * euclideanVec x := by
  simp only [fourierBesselKernelDerivR_eq_besselWedgeKernelDerivR,
    fourierBesselKernelR_eq_besselWedgeKernelR]
  rw [sum_euclideanVec_mul_besselWedgeKernelDerivR (by linarith [fourierBesselIndex_ge hm]),
    cast_sub_one_div_fourierBesselIndex_sub_one hm, zero_mul, zero_smul, add_zero]

end CliffordAnalysis
