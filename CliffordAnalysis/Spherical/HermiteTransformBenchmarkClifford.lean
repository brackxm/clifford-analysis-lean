/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HermiteTransform.HermiteTransformBenchmark
public import CliffordAnalysis.Spherical.SphereIntegral

/-!
# Benchmarking the three-dimensional Hermite filter function, with Clifford vectors

[BDeSS03, §9] writes the filter function of order one in `ℝ³` with the Clifford vector variable,
`D_1^σ(x) = 2^{3/2}/(σ³γ_1) H_1(−√2 x/σ) e^{−|x|²/σ²} = 4/(σ³γ_1) (−x/σ) e^{−|x|²/σ²}`, `H_1` the
radial Clifford–Hermite polynomial `H_1(x) = x`, and its coefficients
`L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dx` as Clifford vectors `… e_1 + … e_2 + … e_3`.  This file restates
the results of `ClassicalAnalysis/HermiteTransform/HermiteTransformBenchmark.lean` so: the filter function on
`EuclideanPoint 3` with `x = ι x` (`cliffordBenchmarkFilter`), its Hermite form
(`cliffordBenchmarkFilter_eq_hermite`), the coefficients as Clifford-valued integrals
`cliffordCoordIntegral` (`cliffordBenchmarkCoefficient_eq`), and the coefficients of the four
benchmark signals with `e_i = euclideanCliffordGenerator i`.  The integral commutes with the
embedding `v ↦ ι v` of `ℝ³` (`cliffordCoordIntegral_ι_euclideanSpaceEquiv`), so each Clifford
coefficient is the image of the vector one.

## Main results

* `cliffordPolynomialRealize_cliffordHermite_one`: `H_1(x) = x`;
* `cliffordBenchmarkFilter`, `cliffordBenchmarkFilter_eq_hermite`, `cliffordBenchmarkFilter_eq`;
* `cliffordBenchmarkCoefficient`, `cliffordBenchmarkCoefficient_eq`;
* `cliffordInfiniteRodCoefficient_eq`, `cliffordThinPlateCoefficient_eq`,
  `cliffordSemiInfiniteRodCoefficient_eq`, `cliffordFiniteRodCoefficient_eq`, with the axis
  values `cliffordSemiInfiniteRodCoefficient_axis`, `cliffordFiniteRodCoefficient_axis`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Set ClassicalAnalysis

namespace CliffordAnalysis

variable {σ : ℝ}

local notation "𝔢" => euclideanSpaceEquiv 3
local notation "ιₓ" => CliffordAlgebra.ι (euclideanQuadraticForm 3)

/-- The radial Clifford–Hermite polynomial of degree one is the position vector: `H_1(x) = x`. -/
theorem cliffordPolynomialRealize_cliffordHermite_one {n : ℕ} (y : EuclideanPoint n) :
    cliffordPolynomialRealize n (cliffordHermite 1 (CliffordPolynomial.ofClifford 1)) y =
      CliffordAlgebra.ι (euclideanQuadraticForm n) y := by
  rw [cliffordHermite_succ, cliffordHermite_zero, polynomialDirac_ofClifford, sub_zero,
    cliffordPolynomialRealize_polynomialPosition]
  simp [smoothPosition, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]

/-- The filter function `D_1^σ(x) = 4/(σ³γ_1) (−x/σ) e^{−|x|²/σ²}` of [BDeSS03, §9] with the
Clifford vector `x`, `γ_1` a parameter `γ`. -/
def cliffordBenchmarkFilter (σ γ : ℝ) (x : EuclideanPoint 3) : EuclideanCliffordAlgebra 3 :=
  (4 / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) • -(σ⁻¹ • ιₓ x)

/-- **[BDeSS03, §9]**: `D_1^σ(x) = 2^{3/2}/(σ³γ_1) H_1(−√2 x/σ) e^{−|x|²/σ²}`. -/
theorem cliffordBenchmarkFilter_eq_hermite (σ γ : ℝ) (x : EuclideanPoint 3) :
    (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) •
        cliffordPolynomialRealize 3 (cliffordHermite 1 (CliffordPolynomial.ofClifford 1))
          (-(√2 / σ) • x) = cliffordBenchmarkFilter σ γ x := by
  have h : (2 : ℝ) ^ ((3 : ℝ) / 2) * √2 = 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
  rw [cliffordPolynomialRealize_cliffordHermite_one, map_smul, cliffordBenchmarkFilter]
  simp only [smul_smul, neg_smul, smul_neg]
  congr 2
  rw [show 2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2) * (√2 / σ) =
    2 ^ ((3 : ℝ) / 2) * √2 / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2) * σ⁻¹ by ring, h]

/-- The Clifford filter function is the image of the vector one of
`ClassicalAnalysis/HermiteTransform/HermiteTransformBenchmark.lean` under `v ↦ ι v`. -/
theorem cliffordBenchmarkFilter_eq (σ γ : ℝ) (x : EuclideanPoint 3) :
    cliffordBenchmarkFilter σ γ x = ιₓ (𝔢 (benchmarkFilter σ γ ((𝔢).symm x))) := by
  rw [benchmarkFilter, norm_sq_euclideanSpaceEquiv_symm]
  simp only [map_smul, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rfl

/-- The Clifford-valued integral commutes with the embedding `v ↦ ι v` of `ℝⁿ`. -/
theorem cliffordCoordIntegral_ι_euclideanSpaceEquiv {n : ℕ} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → EuclideanSpace ℝ (Fin n)} (hf : Integrable f μ) :
    cliffordCoordIntegral μ
        (fun x => CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (f x))) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n (∫ x, f x ∂μ)) := by
  set L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ (euclideanSpaceEquiv n).toLinearMap)
  have hL : ∀ v, L v = euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n v)) := fun v => rfl
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_cliffordCoordIntegral, ← hL, ← L.integral_comp_comm hf]
  simp only [hL]

/-- The Clifford–Hermite coefficients `L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dx` of a real signal `L`
[BDeSS03, §9], Clifford-valued. -/
def cliffordBenchmarkCoefficient (σ γ : ℝ) (L : EuclideanPoint 3 → ℝ) (p : EuclideanPoint 3) :
    EuclideanCliffordAlgebra 3 :=
  cliffordCoordIntegral volume fun x => L x • cliffordBenchmarkFilter σ γ (p - x)

/-- **[BDeSS03, §9]**: `L_1^σ(p) = 4/(σ³γ_1) ∫ L(x) (x − p)/σ e^{−|x−p|²/σ²} dx`. -/
theorem cliffordBenchmarkCoefficient_eq (σ γ : ℝ) (L : EuclideanPoint 3 → ℝ)
    (p : EuclideanPoint 3) :
    cliffordBenchmarkCoefficient σ γ L p =
      (4 / (σ ^ 3 * γ)) • cliffordCoordIntegral volume fun x =>
        (L x * rexp (-euclideanNormSq (x - p) / σ ^ 2)) • (σ⁻¹ • ιₓ (x - p)) := by
  rw [cliffordBenchmarkCoefficient, ← cliffordCoordIntegral_smul]
  congr 1; funext x
  have hn : euclideanNormSq (p - x) = euclideanNormSq (x - p) := by
    simp only [euclideanNormSq]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring
  rw [cliffordBenchmarkFilter, hn, map_sub, map_sub]
  module

/-- The vector `t e_1` of `EuclideanPoint 3` is the image of `t e_1` of `ℝ³`. -/
theorem euclideanSpaceEquiv_symm_sub_smul (p : EuclideanPoint 3) (t : ℝ) :
    (𝔢).symm (p - t • standardBasisVector 0) = (𝔢).symm p - t • EuclideanSpace.single 0 1 := by
  rw [map_sub, map_smul]; rfl

/-- `ι` sends the basis vector `e_i` of `ℝ³` to the generator `e_i`. -/
theorem ι_euclideanSpaceEquiv_single (i : Fin 3) :
    ιₓ (𝔢 (EuclideanSpace.single i 1)) = euclideanCliffordGenerator i :=
  rfl

/-- The coefficients of the infinite rod `δ(y)δ(z)`, Clifford-valued [BDeSS03, §9]. -/
def cliffordInfiniteRodCoefficient (σ γ : ℝ) (p : EuclideanPoint 3) : EuclideanCliffordAlgebra 3 :=
  cliffordCoordIntegral volume fun t : ℝ =>
    cliffordBenchmarkFilter σ γ (p - t • standardBasisVector 0)

/-- The Clifford coefficients of the infinite rod are the images of the vector ones. -/
theorem cliffordInfiniteRodCoefficient_eq_ι (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordInfiniteRodCoefficient σ γ p = ιₓ (𝔢 (infiniteRodCoefficient σ γ ((𝔢).symm p))) := by
  simp_rw [cliffordInfiniteRodCoefficient, cliffordBenchmarkFilter_eq,
    euclideanSpaceEquiv_symm_sub_smul]
  exact cliffordCoordIntegral_ι_euclideanSpaceEquiv (integrable_benchmarkFilter_line hσ γ _)

/-- **[BDeSS03, §9]**: the infinite rod,
`L_1^σ(p) = −4√π/(σ³γ_1) e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e_2 + p_3e_3)`. -/
theorem cliffordInfiniteRodCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordInfiniteRodCoefficient σ γ p =
      (-(4 * √π / (σ ^ 3 * γ)) * rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
        (p 1 • euclideanCliffordGenerator 1 + p 2 • euclideanCliffordGenerator 2) := by
  rw [cliffordInfiniteRodCoefficient_eq_ι hσ, infiniteRodCoefficient_eq hσ]
  simp only [map_smul, map_add, ι_euclideanSpaceEquiv_single]
  rfl


/-- The coefficients of the thin plate `δ(z)`, Clifford-valued [BDeSS03, §9]. -/
def cliffordThinPlateCoefficient (σ γ : ℝ) (p : EuclideanPoint 3) : EuclideanCliffordAlgebra 3 :=
  cliffordCoordIntegral volume fun st : ℝ × ℝ =>
    cliffordBenchmarkFilter σ γ (p - (st.1 • standardBasisVector 0 + st.2 • standardBasisVector 1))

/-- The Clifford coefficients of the thin plate are the images of the vector ones. -/
theorem cliffordThinPlateCoefficient_eq_ι (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordThinPlateCoefficient σ γ p = ιₓ (𝔢 (thinPlateCoefficient σ γ ((𝔢).symm p))) := by
  have h : ∀ st : ℝ × ℝ,
      (𝔢).symm (p - (st.1 • standardBasisVector 0 + st.2 • standardBasisVector 1)) =
      (𝔢).symm p - (st.1 • EuclideanSpace.single 0 1 + st.2 • EuclideanSpace.single 1 1) :=
    fun st => by rw [map_sub, map_add, map_smul, map_smul]; rfl
  simp_rw [cliffordThinPlateCoefficient, cliffordBenchmarkFilter_eq, h]
  exact cliffordCoordIntegral_ι_euclideanSpaceEquiv (integrable_benchmarkFilter_plane hσ γ _)

/-- **[BDeSS03, §9]**: the thin plate, `F_1^σ(p) = −4π/(σ²γ_1) e^{−p_3²/σ²} p_3 e_3`. -/
theorem cliffordThinPlateCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordThinPlateCoefficient σ γ p =
      (-(4 * π / (σ ^ 2 * γ)) * rexp (-p 2 ^ 2 / σ ^ 2) * p 2) • euclideanCliffordGenerator 2 := by
  rw [cliffordThinPlateCoefficient_eq_ι hσ, thinPlateCoefficient_eq hσ]
  simp only [map_smul, ι_euclideanSpaceEquiv_single]
  rfl

/-- The coefficients of the semi-infinite rod `δ(y)δ(z)Y(x)`, Clifford-valued [BDeSS03, §9]. -/
def cliffordSemiInfiniteRodCoefficient (σ γ : ℝ) (p : EuclideanPoint 3) :
    EuclideanCliffordAlgebra 3 :=
  cliffordCoordIntegral (volume.restrict (Ioi 0)) fun t : ℝ =>
    cliffordBenchmarkFilter σ γ (p - t • standardBasisVector 0)

/-- The Clifford coefficients of the semi-infinite rod are the images of the vector ones. -/
theorem cliffordSemiInfiniteRodCoefficient_eq_ι (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordSemiInfiniteRodCoefficient σ γ p =
      ιₓ (𝔢 (semiInfiniteRodCoefficient σ γ ((𝔢).symm p))) := by
  simp_rw [cliffordSemiInfiniteRodCoefficient, cliffordBenchmarkFilter_eq,
    euclideanSpaceEquiv_symm_sub_smul]
  exact cliffordCoordIntegral_ι_euclideanSpaceEquiv
    (integrable_benchmarkFilter_line hσ γ _).integrableOn

/-- **[BDeSS03, §9]**: the semi-infinite rod, `R_1^σ(p) = e_1 (2/(σ²γ_1) e^{−|p|²/σ²})
− 2√π/(σ³γ_1) (1 + erf(p_1/σ)) e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e_2 + p_3e_3)`. -/
theorem cliffordSemiInfiniteRodCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordSemiInfiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-euclideanNormSq p / σ ^ 2)) • euclideanCliffordGenerator 0 -
        (2 * √π / (σ ^ 3 * γ) * (1 + erf (p 0 / σ)) * rexp (-p 1 ^ 2 / σ ^ 2) *
          rexp (-p 2 ^ 2 / σ ^ 2)) •
          (p 1 • euclideanCliffordGenerator 1 + p 2 • euclideanCliffordGenerator 2) := by
  rw [cliffordSemiInfiniteRodCoefficient_eq_ι hσ, semiInfiniteRodCoefficient_eq hσ,
    norm_sq_euclideanSpaceEquiv_symm]
  simp only [map_sub, map_smul, map_add, ι_euclideanSpaceEquiv_single]
  rfl

/-- **[BDeSS03, §9]**: on the `x`-axis, `R_1^σ(p_1e_1) = e_1 (2/(σ²γ_1) e^{−p_1²/σ²})`. -/
theorem cliffordSemiInfiniteRodCoefficient_axis (hσ : 0 < σ) (γ t : ℝ) :
    cliffordSemiInfiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * rexp (-t ^ 2 / σ ^ 2)) • euclideanCliffordGenerator 0 := by
  rw [cliffordSemiInfiniteRodCoefficient_eq_ι hσ, map_smul]
  rw [show (𝔢).symm (standardBasisVector 0) = EuclideanSpace.single 0 1 from rfl,
    semiInfiniteRodCoefficient_axis hσ]
  simp only [map_smul, ι_euclideanSpaceEquiv_single]

/-- The coefficients of the finite rod `δ(y)δ(z)χ_{[−1,1]}(x)`, Clifford-valued [BDeSS03, §9]. -/
def cliffordFiniteRodCoefficient (σ γ : ℝ) (p : EuclideanPoint 3) : EuclideanCliffordAlgebra 3 :=
  cliffordCoordIntegral (volume.restrict (Icc (-1) 1)) fun t : ℝ =>
    cliffordBenchmarkFilter σ γ (p - t • standardBasisVector 0)

/-- The Clifford coefficients of the finite rod are the images of the vector ones. -/
theorem cliffordFiniteRodCoefficient_eq_ι (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordFiniteRodCoefficient σ γ p = ιₓ (𝔢 (finiteRodCoefficient σ γ ((𝔢).symm p))) := by
  simp_rw [cliffordFiniteRodCoefficient, cliffordBenchmarkFilter_eq,
    euclideanSpaceEquiv_symm_sub_smul]
  exact cliffordCoordIntegral_ι_euclideanSpaceEquiv
    (integrable_benchmarkFilter_line hσ γ _).integrableOn

/-- **[BDeSS03, §9]**: the finite rod, `T_1^σ(p) = e_1 2/(σ²γ_1) e^{−(p_2²+p_3²)/σ²}
(e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²}) − (p_2e_2 + p_3e_3) 2√π/(σ³γ_1)
(erf((1+p_1)/σ) − erf((−1+p_1)/σ)) e^{−p_2²/σ²} e^{−p_3²/σ²}`. -/
theorem cliffordFiniteRodCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    cliffordFiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) *
          (rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2))) •
          euclideanCliffordGenerator 0 -
        (2 * √π / (σ ^ 3 * γ) * (erf ((1 + p 0) / σ) - erf ((-1 + p 0) / σ)) *
          rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
          (p 1 • euclideanCliffordGenerator 1 + p 2 • euclideanCliffordGenerator 2) := by
  rw [cliffordFiniteRodCoefficient_eq_ι hσ, finiteRodCoefficient_eq hσ]
  simp only [map_sub, map_smul, map_add, ι_euclideanSpaceEquiv_single]
  rfl

/-- **[BDeSS03, §9]**: on the `x`-axis,
`T_1^σ(p_1e_1) = e_1 2/(σ²γ_1) (e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²})`. -/
theorem cliffordFiniteRodCoefficient_axis (hσ : 0 < σ) (γ t : ℝ) :
    cliffordFiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * (rexp (-(1 + t) ^ 2 / σ ^ 2) - rexp (-(1 - t) ^ 2 / σ ^ 2))) •
        euclideanCliffordGenerator 0 := by
  rw [cliffordFiniteRodCoefficient_eq_ι hσ, map_smul]
  rw [show (𝔢).symm (standardBasisVector 0) = EuclideanSpace.single 0 1 from rfl,
    finiteRodCoefficient_axis hσ]
  simp only [map_smul, ι_euclideanSpaceEquiv_single]

end CliffordAnalysis
