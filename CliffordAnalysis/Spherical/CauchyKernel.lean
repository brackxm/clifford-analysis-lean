/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.Poisson
public import CliffordAnalysis.Spherical.ProjectionKernel

/-!
# The Cauchy kernel of the unit ball as a series of monogenic kernels

**The expansion of the Cauchy kernel** [DSS92, II.1.6.1, (1.7), p. 180]: for `n ≥ 3`,
`ω, η ∈ S^{n−1}` and `|r| < 1`,

`∑_k rᵏ K_k(ω, η) = (1 + r ω η) / (σ(S^{n−1}) |rω − η|ⁿ)`,

`K_k` the reproducing kernel of the spherical monogenics of degree `k`
(`Spherical/MonogenicKernel.lean`). With `x = rω`, the right side is `(x − η) η / (σ |x − η|ⁿ)`,
the Cauchy kernel `E(η − x) = (x − η)/(σ |x − η|ⁿ)` of `Cl_{0,n}` times the outer normal `η`, so
that the terms `|x|ᵏ K_k(x/|x|, η)` of its Taylor expansion in `x` are the kernels of the
projections `P(k)`.

## The argument

By `sphericalMonogenicKernel_eq`, `K_k = ((k + n − 2) C_k^μ(t) + C_k^μ'(t) (ω η + t)) / ((n − 2) σ)`,
`μ = (n − 2)/2`, `t = ⟨ω, η⟩`. With `D = 1 − 2tr + r² = |rω − η|²`:
`∑ (k + 2μ) C_k^μ(t) rᵏ = μ (1 − r²)/D^{μ+1} + μ/D^μ = 2μ (1 − tr)/D^{μ+1}`
(`hasSum_add_mul_gegenbauerPolynomial_eval_mul_pow` and the generating function), and
`∑ C_k^μ'(t) rᵏ = 2μ r ∑ C_k^{μ+1}(t) rᵏ = 2μ r/D^{μ+1}` since `C_{k+1}^μ' = 2μ C_k^{μ+1}`. The sum
is `((1 − tr) + r (ω η + t))/(σ D^{n/2}) = (1 + r ω η)/(σ |rω − η|ⁿ)`.

Integrated termwise against `M ∈ M_j`, the series gives `∑ rᵏ P(k) M = rʲ M = M(rω)`: the Cauchy
integral formula on the ball [DSS92, II.1.6.2], here for monogenic polynomials. The termwise
integration is dominated convergence, with `|C_k^μ(t)| ≤ C_k^μ(1)`, `|C_k^μ'(t)| ≤ C_k^μ'(1)` and the
same generating functions at `t = 1`, `r ↦ |r|`.

## Main results

* `hasSum_pow_smul_sphericalMonogenicKernel` — **the Cauchy kernel as `∑ rᵏ K_k`**, `n ≥ 3`, in
  coordinates.
* `exists_norm_sphericalMonogenicKernel_le` — a bound `‖K_k(ω, η)‖ ≤ B_k`, uniform in `η`, with
  `∑ |r|ᵏ B_k < ∞`.
* `hasSum_sphereIntegral_mul_of_hasSum`, `hasSum_sphereIntegral_cauchyKernel_mul` — termwise
  integration against an integrable function.
* `sphereIntegral_cauchyKernel_mul_eq`, `sphereIntegral_cauchyKernel_mul_eq_of_polynomialMonogenic` —
  **the Cauchy integral formula on the unit ball**: `P(rω) = ∫ (1 + r ω η) P(η) / (σ |rω − η|ⁿ) dσ(η)`
  for every monogenic polynomial `P`, `n ≥ 3`, `|r| < 1`.
* `exists_hasSum_sphereIntegral_cauchyKernel_mul`, `exists_hasSum_sphereIntegral_cauchyKernel_mul_outer`
  — **the Cauchy transform of `f ∈ L²`** [DSS92, II.1.6.2, (1.20)–(1.23)]: inside the ball the series
  `∑ M_k(x)` of its spherical monogenic components `M_k|_S = P(k) f`; outside it the series of the
  outer spherical monogenics `x |x|^{−n−2k} N_k(x)`, `(ω N_k)|_S = −Q(k) f`.

* `add_two_mul_gegenbauerPolynomial_eval_succ`, `sphericalMonogenicKernel_succ_eq_gegenbauer_half`,
  `sphericalMonogenicProjection_succ_ae_eq_gegenbauer_half` — `(k + 2μ) C_k^μ = 2μ (C_k^{μ+1} − t C_{k−1}^{μ+1})`
  [DLMF, (18.9.8)], and **the kernel `K_{k+1} = (C_{k+1}^{n/2}(t) + C_k^{n/2}(t) ω η)/σ`** with the
  integral formula for `P(k + 1)` on `L²` [DSS92, II.1.7, Theorem 1.7.2];
  `sphericalMonogenicPositionProjection_succ_ae_eq_gegenbauer_half` — the same for `Q(k + 1)`.
* `cliffordMulCoord`, `CliffordSmooth.mul` — the product of `Cl_{0,n}` in coordinates, a
  continuous bilinear map, so products of smooth functions are smooth.

## What is not here

The plane, `n = 2`, where `K_k` has no Gegenbauer form with `μ = 0`. The formula for monogenic
functions in the ball with `L²` boundary values is `Hardy/Cauchy.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- For unit vectors and `|r| < 1`, `1 − 2⟨ω, η⟩ r + r² > 0`. -/
theorem one_sub_two_mul_inner_mul_add_sq_pos (ω η : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    0 < 1 - 2 * inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η * r + r ^ 2 := by
  have ht := abs_inner_le_one_of_mem_unitSphere ω η
  have h1 : inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η * r ≤ |r| :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ht)
  have h2 : 0 < (1 - |r|) ^ 2 := pow_pos (by linarith) 2
  nlinarith [sq_abs r]

/-- `∑ (k + n − 2) C_k^μ(t) rᵏ = μ (1 − r²)/D^{μ+1} + μ/D^μ`, `μ = (n − 2)/2`, `D = 1 − 2tr + r²`. -/
theorem hasSum_add_sub_two_mul_gegenbauerPolynomial_eval_mul_pow (n : ℕ) {t r : ℝ} (ht : |t| ≤ 1)
    (hr : |r| < 1) :
    HasSum (fun k : ℕ => (((k : ℝ) + n - 2) *
        (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t) * r ^ k)
      (((n : ℝ) - 2) / 2 * (1 - r ^ 2) / (1 - 2 * t * r + r ^ 2) ^ (((n : ℝ) - 2) / 2 + 1) +
        ((n : ℝ) - 2) / 2 * (1 / (1 - 2 * t * r + r ^ 2) ^ (((n : ℝ) - 2) / 2))) := by
  convert (hasSum_add_mul_gegenbauerPolynomial_eval_mul_pow (((n : ℝ) - 2) / 2) ht hr).add
    ((hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one (((n : ℝ) - 2) / 2) ht hr).mul_left
      (((n : ℝ) - 2) / 2)) using 1
  funext k
  ring

/-- `∑ C_k^μ'(t) rᵏ = 2μ r/D^{μ+1}`, `μ = (n − 2)/2`, `D = 1 − 2tr + r²`. -/
theorem hasSum_derivative_gegenbauerPolynomial_eval_mul_pow (μ : ℝ) {t r : ℝ} (ht : |t| ≤ 1)
    (hr : |r| < 1) :
    HasSum (fun k : ℕ => (Polynomial.derivative (gegenbauerPolynomial μ k)).eval t * r ^ k)
      (2 * μ * r * (1 / (1 - 2 * t * r + r ^ 2) ^ (μ + 1))) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, gegenbauerPolynomial_zero,
    Polynomial.derivative_one, Polynomial.eval_zero, zero_mul, sub_zero]
  convert (hasSum_gegenbauerPolynomial_eval_mul_pow_of_abs_le_one (μ + 1) ht hr).mul_left
    (2 * μ * r) using 1
  funext k
  rw [derivative_gegenbauerPolynomial, Polynomial.eval_mul, Polynomial.eval_C]
  ring

/-- **The Cauchy kernel of the unit ball as a series of monogenic kernels** [DSS92, II.1.6.1, (1.7),
p. 180]: for `n ≥ 3`, `ω, η ∈ S^{n−1}` and `|r| < 1`,
`∑_k rᵏ K_k(ω, η) = (1 + r ω η) / (σ(S^{n−1}) |rω − η|ⁿ)`, the vectors multiplied in `Cl_{0,n}`. -/
theorem hasSum_pow_smul_sphericalMonogenicKernel (hn : 3 ≤ n) (ω η : unitSphere n) {r : ℝ}
    (hr : |r| < 1) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv n (r ^ k • sphericalMonogenicKernel n k ω η))
      (euclideanCliffordCoordinateEquiv n
        (((sphereMeasure n).real Set.univ * ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
          (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))))) := by
  have ht := abs_inner_le_one_of_mem_unitSphere ω η
  have hA := hasSum_add_sub_two_mul_gegenbauerPolynomial_eval_mul_pow n ht hr
  have hB := hasSum_derivative_gegenbauerPolynomial_eval_mul_pow (((n : ℝ) - 2) / 2) ht hr
  set t := inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η
  set μ : ℝ := ((n : ℝ) - 2) / 2 with hμ
  set σ := (sphereMeasure n).real Set.univ with hσdef
  set D := 1 - 2 * t * r + r ^ 2 with hDdef
  set W := CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
    CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  have hD : 0 < D := one_sub_two_mul_inner_mul_add_sq_pos ω η hr
  set e := euclideanCliffordCoordinateEquiv n
  have h := ((hA.smul_const (e 1)).add
    (hB.smul_const (e (W + algebraMap ℝ _ t)))).const_smul ((((n : ℝ) - 2) * σ)⁻¹)
  simp only [← map_smul, ← map_add] at h
  have hnorm : D ^ (μ + 1) = ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n := by
    rw [hDdef, show 2 * t * r = 2 * t * r from rfl, ← norm_smul_sub_sq_of_mem_unitSphere,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _),
      show (((2 : ℕ) : ℝ) * (μ + 1)) = (n : ℕ) by rw [hμ]; push_cast; ring, Real.rpow_natCast]
  have hpow : D ^ (μ + 1) = D ^ μ * D := by rw [Real.rpow_add hD, Real.rpow_one]
  have hDμ : 0 < D ^ μ := Real.rpow_pos_of_pos hD μ
  convert h using 1
  · funext k
    congr 1
    rw [sphericalMonogenicKernel_eq hn]
    module
  · congr 1
    rw [← hnorm, hpow, Algebra.algebraMap_eq_smul_one]
    have e2 : (n : ℝ) - 2 = 2 * μ := by rw [hμ]; ring
    have hμ0 : μ ≠ 0 := by rw [hμ]; intro h; linarith
    rw [e2]
    match_scalars
    · field_simp
      rw [hDdef]
      ring
    · field_simp

/-! ## The Cauchy integral formula for monogenic polynomials -/

/-- The product of `Cl_{0,n}` in coordinates, as a continuous bilinear map. -/
def cliffordMulCoord (n : ℕ) : EuclideanCliffordCoordinates n →L[ℝ]
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    (((LinearMap.mul ℝ (EuclideanCliffordAlgebra n)).compl₁₂
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap).compr₂
      (euclideanCliffordCoordinateEquiv n).toLinearMap))

theorem cliffordMulCoord_apply (a b : EuclideanCliffordAlgebra n) :
    cliffordMulCoord n (euclideanCliffordCoordinateEquiv n a) (euclideanCliffordCoordinateEquiv n b) =
      euclideanCliffordCoordinateEquiv n (a * b) := by
  simp [cliffordMulCoord]

/-- The product of `Cl_{0,n}` is bounded in coordinates. -/
theorem norm_euclideanCliffordCoordinateEquiv_mul_le (u v : EuclideanCliffordAlgebra n) :
    ‖euclideanCliffordCoordinateEquiv n (u * v)‖ ≤ ‖cliffordMulCoord n‖ * ‖euclideanCliffordCoordinateEquiv n u‖ * ‖euclideanCliffordCoordinateEquiv n v‖ := by
  rw [← cliffordMulCoord_apply]
  exact (cliffordMulCoord n).le_opNorm₂ _ _

/-- The coordinate product is associative. -/
theorem cliffordMulCoord_assoc (a b c : EuclideanCliffordCoordinates n) :
    cliffordMulCoord n (cliffordMulCoord n a b) c =
      cliffordMulCoord n a (cliffordMulCoord n b c) := by
  rw [← (euclideanCliffordCoordinateEquiv n).apply_symm_apply a,
    ← (euclideanCliffordCoordinateEquiv n).apply_symm_apply b,
    ← (euclideanCliffordCoordinateEquiv n).apply_symm_apply c]
  simp only [cliffordMulCoord_apply, mul_assoc]

/-- **Smoothness is preserved by products**: the multiplication of `Cl_{0,n}` is bilinear on
coordinates (`cliffordMulCoord`). -/
theorem CliffordSmooth.mul {u f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : CliffordSmooth u) (hf : CliffordSmooth f) : CliffordSmooth (fun x => u x * f x) := by
  unfold CliffordSmooth at *
  simp_rw [← cliffordMulCoord_apply]
  exact ((cliffordMulCoord n).contDiff.comp hu).clm_apply hf

/-- `|C_k^μ'(t)| ≤ C_k^μ'(1)` on `[−1, 1]`, `μ = (n − 2)/2`, `n ≥ 3`: `C_{k+1}^μ' = 2μ C_k^{μ+1}`
and `μ + 1 = ((n + 2) − 2)/2`. -/
theorem abs_derivative_gegenbauerPolynomial_le (hn : 3 ≤ n) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval t| ≤
      (Polynomial.derivative (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k)).eval 1 := by
  rcases k with _ | k
  · simp [gegenbauerPolynomial_zero]
  · have h := abs_gegenbauerPolynomial_le (n := n + 2) (by omega) k ht
    have e : (((n + 2 : ℕ) : ℝ) - 2) / 2 = ((n : ℝ) - 2) / 2 + 1 := by push_cast; ring
    rw [e] at h
    have hμ : 0 ≤ 2 * (((n : ℝ) - 2) / 2) := by
      have : (3 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [derivative_gegenbauerPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left h hμ

/-- `η ↦ ω η`, in coordinates, is continuous. -/
theorem continuous_euclideanCliffordCoordinateEquiv_ι_mul_ι (ω : unitSphere n) :
    Continuous fun η : unitSphere n => euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)) := by
  set L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanCliffordCoordinates n :=
    (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
      LinearMap.mulLeft ℝ (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω)) ∘ₗ
        (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ (euclideanSpaceEquiv n).toLinearMap
  have h : Continuous fun v => L v := LinearMap.continuous_of_finiteDimensional L
  convert h.comp continuous_subtype_val using 1
  funext η
  simp [L]

/-- `η ↦ ω η + ⟨ω, η⟩`, in coordinates, is continuous. -/
theorem continuous_euclideanCliffordCoordinateEquiv_ι_mul_ι_add (ω : unitSphere n) :
    Continuous fun η : unitSphere n => euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) +
        algebraMap ℝ _ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)) := by
  have h := continuous_euclideanCliffordCoordinateEquiv_ι_mul_ι ω
  have hi : Continuous fun η : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_const.inner continuous_subtype_val
  simp_rw [map_add, Algebra.algebraMap_eq_smul_one, map_smul]
  fun_prop

/-- **A bound for the monogenic kernels**, uniform on the sphere and summable against `|r|ᵏ`,
`|r| < 1`, `n ≥ 3`. -/
theorem exists_norm_sphericalMonogenicKernel_le (hn : 3 ≤ n) (ω : unitSphere n) {r : ℝ}
    (hr : |r| < 1) : ∃ B : ℕ → ℝ, Summable (fun k => |r| ^ k * B k) ∧
      ∀ k η, ‖euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω η)‖ ≤ B k := by
  set μ : ℝ := ((n : ℝ) - 2) / 2 with hμ
  set σ := (sphereMeasure n).real Set.univ
  set e := euclideanCliffordCoordinateEquiv n
  set X := fun η : unitSphere n => CliffordAlgebra.ι (euclideanQuadraticForm n)
    (euclideanSpaceEquiv n ω) * CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η) +
      algebraMap ℝ _ (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η)
  set cX := ‖(⟨fun η => e (X η), continuous_euclideanCliffordCoordinateEquiv_ι_mul_ι_add ω⟩ :
    C(unitSphere n, EuclideanCliffordCoordinates n))‖
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  have hc : 0 ≤ (((n : ℝ) - 2) * σ)⁻¹ := inv_nonneg.2 (mul_nonneg (by linarith) hσ.le)
  refine ⟨fun k => (((n : ℝ) - 2) * σ)⁻¹ * ((((k : ℝ) + n - 2) *
      (gegenbauerPolynomial μ k).eval 1) * ‖e 1‖ +
      (Polynomial.derivative (gegenbauerPolynomial μ k)).eval 1 * cX), ?_, fun k η => ?_⟩
  · have h1 : |(1 : ℝ)| ≤ 1 := by simp
    have hr' : |(|r|)| < 1 := by rwa [abs_abs]
    have hA := (hasSum_add_sub_two_mul_gegenbauerPolynomial_eval_mul_pow n h1 hr').summable
    have hB := (hasSum_derivative_gegenbauerPolynomial_eval_mul_pow μ h1 hr').summable
    refine (((hA.mul_right ‖e 1‖).add (hB.mul_right cX)).mul_left
      (((n : ℝ) - 2) * σ)⁻¹).congr fun k => ?_
    ring
  · have ht : inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.1 (abs_inner_le_one_of_mem_unitSphere ω η)
    have hk : (0 : ℝ) ≤ (k : ℝ) + n - 2 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    rw [sphericalMonogenicKernel_eq hn, map_smul, map_add, map_smul, map_smul, norm_smul,
      Real.norm_of_nonneg hc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hc
    · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hk, mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (abs_gegenbauerPolynomial_le hn k ht) (norm_nonneg _)) hk
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_derivative_gegenbauerPolynomial_le hn k ht)
        ((⟨fun η => e (X η), continuous_euclideanCliffordCoordinateEquiv_ι_mul_ι_add ω⟩ :
          C(unitSphere n, EuclideanCliffordCoordinates n)).norm_coe_le_norm η)
        (norm_nonneg _) ((abs_nonneg _).trans (abs_derivative_gegenbauerPolynomial_le hn k ht))

/-- `η ↦ K_k(ω, η)`, in coordinates, is continuous, `n ≥ 3`. -/
theorem continuous_euclideanCliffordCoordinateEquiv_sphericalMonogenicKernel (hn : 3 ≤ n) (k : ℕ)
    (ω : unitSphere n) :
    Continuous fun η => euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω η) := by
  have hi : Continuous fun η : unitSphere n => inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η :=
    continuous_const.inner continuous_subtype_val
  have hX := continuous_euclideanCliffordCoordinateEquiv_ι_mul_ι_add ω
  simp_rw [sphericalMonogenicKernel_eq hn, map_smul, map_add, map_smul]
  fun_prop

/-- A function with continuous coordinates times an integrable one is integrable. -/
theorem integrable_sphereCoordinates_mul_of_continuous {A F : unitSphere n → EuclideanCliffordAlgebra n}
    (hA : Continuous fun η => euclideanCliffordCoordinateEquiv n (A η))
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) :
    Integrable (sphereCoordinates fun η => A η * F η) (sphereMeasure n) := by
  set Ac : C(unitSphere n, EuclideanCliffordCoordinates n) := ⟨_, hA⟩
  have h : sphereCoordinates (fun η => A η * F η) =
      fun η => cliffordMulCoord n (Ac η) (sphereCoordinates F η) := by
    funext η
    exact (cliffordMulCoord_apply _ _).symm
  rw [h]
  refine (hF.norm.const_mul (‖cliffordMulCoord n‖ * ‖Ac‖)).mono'
    ((cliffordMulCoord n).aestronglyMeasurable_comp₂ Ac.continuous.aestronglyMeasurable
      hF.aestronglyMeasurable) (Filter.Eventually.of_forall fun η => ?_)
  refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Ac.norm_coe_le_norm η)
    (norm_nonneg (cliffordMulCoord n))) (norm_nonneg _)

/-- **Termwise integration against an integrable function**: if `∑ₖ aₖ(η) = A(η)` in coordinates
for every `η`, with `aₖ` continuous and `‖aₖ(η)‖ ≤ bₖ`, `∑ bₖ < ∞`, then `∑ₖ ∫ aₖ F dσ = ∫ A F dσ`
for every integrable `F`. Dominated convergence. -/
theorem hasSum_sphereIntegral_mul_of_hasSum {a : ℕ → unitSphere n → EuclideanCliffordAlgebra n}
    {A : unitSphere n → EuclideanCliffordAlgebra n} {b : ℕ → ℝ}
    (ha : ∀ k, Continuous fun η => euclideanCliffordCoordinateEquiv n (a k η)) (hb : Summable b)
    (hab : ∀ k η, ‖euclideanCliffordCoordinateEquiv n (a k η)‖ ≤ b k)
    (hA : ∀ η, HasSum (fun k => euclideanCliffordCoordinateEquiv n (a k η))
      (euclideanCliffordCoordinateEquiv n (A η)))
    {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv n (sphereIntegral fun η => a k η * F η))
      (euclideanCliffordCoordinateEquiv n (sphereIntegral fun η => A η * F η)) := by
  obtain ⟨G, hGdef⟩ : ∃ G : ℕ → unitSphere n → EuclideanCliffordCoordinates n,
      G = fun k η => cliffordMulCoord n (euclideanCliffordCoordinateEquiv n (a k η))
        (sphereCoordinates F η) := ⟨_, rfl⟩
  have hG : ∀ k η, G k η = euclideanCliffordCoordinateEquiv n (a k η * F η) := fun k η => by
    simp only [hGdef, sphereCoordinates_apply]
    exact cliffordMulCoord_apply _ _
  have hlim : ∀ η, HasSum (fun k => G k η) (euclideanCliffordCoordinateEquiv n (A η * F η)) :=
    fun η => by
      have h := (hA η).mapL ((cliffordMulCoord n).flip (sphereCoordinates F η))
      simp only [ContinuousLinearMap.flip_apply, sphereCoordinates_apply,
        cliffordMulCoord_apply] at h
      simpa only [hG] using h
  have hsum : ∀ η, Summable fun k => ‖cliffordMulCoord n‖ * b k * ‖sphereCoordinates F η‖ :=
    fun η => (hb.mul_left _).mul_right _
  have hint : Integrable (fun η => ∑' k, ‖cliffordMulCoord n‖ * b k * ‖sphereCoordinates F η‖)
      (sphereMeasure n) := by
    simp_rw [tsum_mul_right]
    exact hF.norm.const_mul _
  have hS := hasSum_integral_of_dominated_convergence
    (fun k η => ‖cliffordMulCoord n‖ * b k * ‖sphereCoordinates F η‖)
    (fun k => by
      rw [hGdef]
      exact (cliffordMulCoord n).aestronglyMeasurable_comp₂ (ha k).aestronglyMeasurable
        hF.aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun η => by
      simp only [hGdef]
      exact ((cliffordMulCoord n).le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hab k η) (norm_nonneg (cliffordMulCoord n))) (norm_nonneg _)))
    (Filter.Eventually.of_forall hsum) hint (Filter.Eventually.of_forall hlim)
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral]
  convert hS using 1
  · funext k
    rw [euclideanCliffordCoordinateEquiv_sphereIntegral]
    exact integral_congr_ae (Filter.Eventually.of_forall fun η => (hG k η).symm)
  · rfl

/-- **The Cauchy kernel integrated termwise**: for `n ≥ 3`, `|r| < 1` and `F` integrable,
`∫ (1 + r ω η) F(η)/(σ |rω − η|ⁿ) dσ(η) = ∑ₖ rᵏ ∫ K_k(ω, η) F(η) dσ(η)`, in coordinates. -/
theorem hasSum_sphereIntegral_cauchyKernel_mul (hn : 3 ≤ n) (ω : unitSphere n) {r : ℝ}
    (hr : |r| < 1) {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : Integrable (sphereCoordinates F) (sphereMeasure n)) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (sphereIntegral fun η => r ^ k • sphericalMonogenicKernel n k ω η * F η))
      (euclideanCliffordCoordinateEquiv n (sphereIntegral fun η : unitSphere n =>
        (((sphereMeasure n).real Set.univ * ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
          (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) * F η)) := by
  obtain ⟨B, hBs, hB⟩ := exists_norm_sphericalMonogenicKernel_le hn ω hr
  refine hasSum_sphereIntegral_mul_of_hasSum (b := fun k => |r| ^ k * B k) (fun k => ?_) hBs
    (fun k η => ?_) (fun η => hasSum_pow_smul_sphericalMonogenicKernel hn ω η hr) hF
  · have hK := continuous_euclideanCliffordCoordinateEquiv_sphericalMonogenicKernel hn k ω
    simp_rw [map_smul]
    fun_prop
  · rw [map_smul, norm_smul, Real.norm_eq_abs, abs_pow]
    exact mul_le_mul_of_nonneg_left (hB k η) (by positivity)

/-- **The Cauchy integral formula on the unit ball for spherical monogenics** [DSS92, II.1.6.2,
(1.19), pp. 185–186]: for `M ∈ M_j`, `n ≥ 3`, `ω ∈ S^{n−1}` and `|r| < 1`,
`∫ (1 + r ω η) M(η) / (σ(S^{n−1}) |rω − η|ⁿ) dσ(η) = rʲ M(ω)`, the value of `M` at `rω`. The
series of `hasSum_pow_smul_sphericalMonogenicKernel` is integrated termwise
(`hasSum_sphereIntegral_cauchyKernel_mul`); its terms are `rᵏ P(k) M = δ_{jk} rʲ M`. -/
theorem sphereIntegral_cauchyKernel_mul_eq (hn : 3 ≤ n) {j : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n j) (ω : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    sphereIntegral (fun η : unitSphere n => (((sphereMeasure n).real Set.univ *
        ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
          (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereRestrict n M η) = r ^ j • sphereRestrict n M ω := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hS := hasSum_sphereIntegral_cauchyKernel_mul hn ω hr
    (integrable_sphereCoordinates (continuous_sphereCoordinates_sphereRestrict M))
  have hterm : ∀ k, euclideanCliffordCoordinateEquiv n (sphereIntegral fun η =>
      r ^ k • sphericalMonogenicKernel n k ω η * sphereRestrict n M η) =
      if k = j then euclideanCliffordCoordinateEquiv n (r ^ j • sphereRestrict n M ω) else 0 := by
    intro k
    have hc : (2 * k + n - 2 : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    simp_rw [smul_mul_assoc]
    rw [sphereIntegral_smul]
    split_ifs with hkj
    · subst hkj
      rw [sphereIntegral_sphericalMonogenicKernel_mul hM hc]
    · rw [sphereIntegral_sphericalMonogenicKernel_mul_eq_zero_of_ne (Ne.symm hkj) hM, smul_zero,
        map_zero]
  simp_rw [hterm] at hS
  exact (euclideanCliffordCoordinateEquiv n).injective (hS.unique (hasSum_ite_eq j _))

/-- The Cauchy integral formula for `M ∈ M_j`, as the value `M(rω)`. -/
theorem sphereIntegral_cauchyKernel_mul_eq_realize (hn : 3 ≤ n) {j : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n j) (ω : unitSphere n) {r : ℝ} (hr : |r| < 1) :
    sphereIntegral (fun η : unitSphere n => (((sphereMeasure n).real Set.univ *
        ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
          (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereRestrict n M η) =
      cliffordPolynomialRealize n M (euclideanSpaceEquiv n (r • (ω : EuclideanSpace ℝ (Fin n)))) := by
  rw [sphereIntegral_cauchyKernel_mul_eq hn hM ω hr, map_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule M).1 hM).1,
    sphereRestrict_apply]

/-- `η ↦ (1 + r ω η)/(σ |rω − η|ⁿ)`, in coordinates, is continuous for `|r| < 1`. -/
theorem continuous_euclideanCliffordCoordinateEquiv_cauchyKernel (hn : 3 ≤ n) (ω : unitSphere n)
    {r : ℝ} (hr : |r| < 1) :
    Continuous fun η : unitSphere n => euclideanCliffordCoordinateEquiv n
      (((sphereMeasure n).real Set.univ * ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) := by
  have hσ : 0 < (sphereMeasure n).real Set.univ := sphereMeasure_real_univ_pos (by omega)
  have hpos : ∀ η : unitSphere n,
      (sphereMeasure n).real Set.univ * ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n ≠ 0 :=
    fun η => by
      refine mul_ne_zero hσ.ne' (pow_ne_zero _ fun h0 => ?_)
      have h1 := norm_smul_sub_sq_of_mem_unitSphere ω η r
      have h2 := one_sub_two_mul_inner_mul_add_sq_pos ω η hr
      rw [h0] at h1
      linarith [h1.symm ▸ h2, show (0 : ℝ) ^ 2 = 0 by norm_num]
  have hc : Continuous fun η : unitSphere n =>
      ((sphereMeasure n).real Set.univ * ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ :=
    (continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.pow n)).inv₀ hpos
  have h := continuous_euclideanCliffordCoordinateEquiv_ι_mul_ι ω
  simp_rw [map_smul, map_add, map_smul]
  fun_prop

/-- **The Cauchy integral formula on the unit ball for monogenic polynomials** [DSS92, II.1.6.2,
(1.19), pp. 185–186]: for `P` a monogenic Clifford polynomial, `n ≥ 3`, `ω ∈ S^{n−1}` and `|r| < 1`,
`P(rω) = ∫ (1 + r ω η) P(η) / (σ(S^{n−1}) |rω − η|ⁿ) dσ(η)`: `P` is the sum of its homogeneous
components, each in some `M_j`. -/
theorem sphereIntegral_cauchyKernel_mul_eq_of_polynomialMonogenic (hn : 3 ≤ n)
    {P : CliffordPolynomial n} (hP : PolynomialMonogenic P) (ω : unitSphere n) {r : ℝ}
    (hr : |r| < 1) :
    sphereIntegral (fun η : unitSphere n => (((sphereMeasure n).real Set.univ *
        ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
          (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereRestrict n P η) =
      cliffordPolynomialRealize n P (euclideanSpaceEquiv n (r • (ω : EuclideanSpace ℝ (Fin n)))) := by
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent P
  have hsum := hN N le_rfl
  have hC := continuous_euclideanCliffordCoordinateEquiv_cauchyKernel hn ω hr
  have hint : ∀ k, Integrable (sphereCoordinates fun η : unitSphere n =>
      (((sphereMeasure n).real Set.univ * ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
        (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereRestrict n (cliffordHomogeneousComponent k P) η) (sphereMeasure n) := fun k => by
    refine integrable_sphereCoordinates ?_
    have hM := continuous_sphereCoordinates_sphereRestrict (cliffordHomogeneousComponent k P)
    have e : ∀ (a b : unitSphere n → EuclideanCliffordAlgebra n), sphereCoordinates
        (fun η => a η * b η) = fun η => cliffordMulCoord n
          (euclideanCliffordCoordinateEquiv n (a η)) (sphereCoordinates b η) :=
      fun a b => funext fun η => (cliffordMulCoord_apply _ _).symm
    rw [e]
    exact ((cliffordMulCoord n).continuous.comp hC).clm_apply hM
  conv_lhs => rw [← hsum]
  simp_rw [map_sum, Finset.sum_apply, Finset.mul_sum]
  rw [sphereIntegral_finset_sum _ fun k _ => hint k]
  conv_rhs => rw [← hsum]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact sphereIntegral_cauchyKernel_mul_eq_realize hn ((mem_homogeneousMonogenicSubmodule _).2
    ⟨cliffordHomogeneousComponent_mem k P, hP.cliffordHomogeneousComponent k⟩) ω hr

/-! ## The Cauchy transform of an `L²` function -/

/-- A polynomial whose class is `P(k) f` restricts to the kernel integral of `f`:
`M(ω) = ∫ K_k(ω, η) f(η) dσ(η)` for every `ω`, both sides being continuous and equal almost
everywhere (`sphericalMonogenicProjection_eq_sphericalMonogenicKernelOp`). -/
theorem sphereRestrict_eq_sphereIntegral_of_sphereRestrictL2_eq (hn : 0 < n) {k : ℕ}
    (hc : (2 * k + n - 2 : ℝ) ≠ 0) {f : CliffordSphereL2 n} {M : CliffordPolynomial n}
    (hM : sphereRestrictL2 n M = sphericalMonogenicProjection n k f) (ω : unitSphere n) :
    sphereRestrict n M ω =
      sphereIntegral fun η => sphericalMonogenicKernel n k ω η * sphereL2Clifford f η := by
  rw [← sphereRestrict_sphericalMonogenicKernelPolyL2]
  have h0 : sphereRestrictL2 n (M - sphericalMonogenicKernelPolyL2 n k f) = 0 := by
    rw [map_sub, hM, ← sphericalMonogenicKernelOp_apply,
      ← sphericalMonogenicProjection_eq_sphericalMonogenicKernelOp hn hc, sub_self]
  have h' := inner_sphereRestrictL2 (M - sphericalMonogenicKernelPolyL2 n k f)
    (M - sphericalMonogenicKernelPolyL2 n k f)
  rw [h0, inner_zero_left] at h'
  have h1 := congrFun ((sphereScalarInner_self_eq_zero_iff
    (continuous_sphereCoordinates_sphereRestrict _)).1 h'.symm) ω
  rw [map_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at h1
  exact h1

/-- **The Cauchy transform of `f ∈ L²` inside the unit ball is the series of its spherical monogenic
components** [DSS92, II.1.6.2, (1.20)–(1.21), p. 186]: for `n ≥ 3` there are `M_k ∈ M_k` with
`M_k|_S = P(k) f`, and for `ω ∈ S^{n−1}` and `|r| < 1`,
`∫ (1 + r ω η) f(η)/(σ(S^{n−1}) |rω − η|ⁿ) dσ(η) = ∑_k M_k(rω)`, in coordinates. The terms of
`hasSum_sphereIntegral_cauchyKernel_mul` are `rᵏ ∫ K_k(ω, η) f(η) dσ(η) = rᵏ M_k(ω)`. -/
theorem exists_hasSum_sphereIntegral_cauchyKernel_mul (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    ∃ M : ℕ → CliffordPolynomial n, (∀ k, M k ∈ homogeneousMonogenicSubmodule n k ∧
      sphereRestrictL2 n (M k) = sphericalMonogenicProjection n k f) ∧
      ∀ (ω : unitSphere n) {r : ℝ}, |r| < 1 → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (M k)
          (euclideanSpaceEquiv n (r • (ω : EuclideanSpace ℝ (Fin n))))))
        (euclideanCliffordCoordinateEquiv n (sphereIntegral fun η : unitSphere n =>
          (((sphereMeasure n).real Set.univ * ‖r • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
            (1 + r • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
            sphereL2Clifford f η)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : ∀ k : ℕ, (2 * k + n - 2 : ℝ) ≠ 0 := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hmem : ∀ k, ∃ M ∈ homogeneousMonogenicSubmodule n k,
      sphereRestrictL2 n M = sphericalMonogenicProjection n k f := fun k =>
    (sphericalMonogenicL2 n k).starProjection_apply_mem f
  choose M hM hMe using hmem
  refine ⟨M, fun k => ⟨hM k, hMe k⟩, fun ω r hr => ?_⟩
  convert hasSum_sphereIntegral_cauchyKernel_mul hn ω hr
    (integrable_sphereCoordinates_sphereL2Clifford f) using 1
  funext k
  rw [map_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous
    ((mem_homogeneousMonogenicSubmodule _).1 (hM k)).1, ← sphereRestrict_apply,
    sphereRestrict_eq_sphereIntegral_of_sphereRestrictL2_eq (by omega) (hc k) (hMe k)]
  simp_rw [smul_mul_assoc]
  rw [sphereIntegral_smul]

/-- For `0 < s` and unit vectors, `|s⁻¹ω − η| = s⁻¹ |sω − η|`. -/
theorem norm_inv_smul_sub_of_mem_unitSphere (ω η : unitSphere n) {s : ℝ} (hs : 0 < s) :
    ‖s⁻¹ • (ω : EuclideanSpace ℝ (Fin n)) - η‖ = s⁻¹ * ‖s • (ω : EuclideanSpace ℝ (Fin n)) - η‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, norm_smul_sub_sq_of_mem_unitSphere, norm_smul_sub_sq_of_mem_unitSphere]
  field_simp
  ring

/-- **The Cauchy transform of `f ∈ L²` outside the unit ball is the series of its outer spherical
monogenic components** [DSS92, II.1.6.2, (1.22)–(1.23), p. 186]: for `n ≥ 3` there are `N_k ∈ M_k`
with `(ω N_k)|_S = −Q(k) f`, and for `ω ∈ S^{n−1}` and `0 < s < 1`, at `x = ω/s`,
`∫ (1 + x η) f(η)/(σ(S^{n−1}) |x − η|ⁿ) dσ(η) = ∑_k s^{n−1+k} ω N_k(ω)`, in coordinates — the
terms are the outer spherical monogenics `x |x|^{−n−2k} N_k(x)` at `x`, so the transform is
`−∑_k Q_k f(x)`. From `hasSum_pow_smul_sphericalMonogenicKernel` at `s`, multiplied by `ω` on the
left and `η` on the right: `ω (1 + s ω η) η = s + ω η`. -/
theorem exists_hasSum_sphereIntegral_cauchyKernel_mul_outer (hn : 3 ≤ n) (f : CliffordSphereL2 n) :
    ∃ N : ℕ → CliffordPolynomial n, (∀ k, N k ∈ homogeneousMonogenicSubmodule n k ∧
      sphereRestrictL2 n (polynomialPosition (N k)) = -sphericalMonogenicPositionProjection n k f) ∧
      ∀ (ω : unitSphere n) {s : ℝ}, 0 < s → s < 1 → HasSum (fun k =>
        euclideanCliffordCoordinateEquiv n (s ^ (n - 1 + k) •
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
            sphereRestrict n (N k) ω)))
        (euclideanCliffordCoordinateEquiv n (sphereIntegral fun η : unitSphere n =>
          (((sphereMeasure n).real Set.univ * ‖s⁻¹ • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
            (1 + s⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
            sphereL2Clifford f η)) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : ∀ k : ℕ, (2 * k + n - 2 : ℝ) ≠ 0 := fun k => by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  set g := spherePositionL2 n f
  have hmem : ∀ k, ∃ N ∈ homogeneousMonogenicSubmodule n k,
      sphereRestrictL2 n N = sphericalMonogenicProjection n k g := fun k =>
    (sphericalMonogenicL2 n k).starProjection_apply_mem g
  choose N hN hNe using hmem
  refine ⟨N, fun k => ⟨hN k, ?_⟩, fun ω s hs0 hs1 => ?_⟩
  · rw [← spherePositionL2_sphereRestrictL2, hNe, sphericalMonogenicPositionProjection_eq_neg, neg_neg]
  set ιω := CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω)
  have hs : |s| < 1 := by rw [abs_of_pos hs0]; exact hs1
  have hω2 : ιω * ιω = -1 := ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv ω)
  -- the inner series at `s`, multiplied by `s^{n−1} ω` on the left
  obtain ⟨B, hBs, hB⟩ := exists_norm_sphericalMonogenicKernel_le hn ω hs
  have hG := integrable_sphereCoordinates_sphereL2Clifford g
  have hS := hasSum_sphereIntegral_mul_of_hasSum
    (a := fun k η => s ^ (n - 1 + k) • (ιω * sphericalMonogenicKernel n k ω η))
    (A := fun η => s ^ (n - 1) • (ιω * ((((sphereMeasure n).real Set.univ *
      ‖s • (ω : EuclideanSpace ℝ (Fin n)) - η‖ ^ n)⁻¹ •
        (1 + s • (ιω * CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))))))
    (b := fun k => s ^ (n - 1) * (‖cliffordMulCoord n‖ * ‖euclideanCliffordCoordinateEquiv n ιω‖) *
      (s ^ k * B k))
    (fun k => ?_) ?_ (fun k η => ?_) (fun η => ?_) hG
  rotate_left
  · have hK := continuous_euclideanCliffordCoordinateEquiv_sphericalMonogenicKernel hn k ω
    have h : (fun η => euclideanCliffordCoordinateEquiv n
        (s ^ (n - 1 + k) • (ιω * sphericalMonogenicKernel n k ω η))) = fun η =>
        s ^ (n - 1 + k) • cliffordMulCoord n (euclideanCliffordCoordinateEquiv n ιω)
          (euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω η)) := by
      funext η
      rw [map_smul, cliffordMulCoord_apply]
    rw [h]
    fun_prop
  · have h := hBs.mul_left (s ^ (n - 1) * (‖cliffordMulCoord n‖ *
      ‖euclideanCliffordCoordinateEquiv n ιω‖))
    simpa only [abs_of_pos hs0] using h
  · rw [map_smul, ← cliffordMulCoord_apply, norm_smul, Real.norm_of_nonneg (by positivity), pow_add]
    have h := (cliffordMulCoord n).le_opNorm₂ (euclideanCliffordCoordinateEquiv n ιω)
      (euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω η))
    have hpos : 0 ≤ s ^ (n - 1) * s ^ k := by positivity
    calc s ^ (n - 1) * s ^ k * ‖cliffordMulCoord n (euclideanCliffordCoordinateEquiv n ιω)
          (euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω η))‖
        ≤ s ^ (n - 1) * s ^ k * (‖cliffordMulCoord n‖ * ‖euclideanCliffordCoordinateEquiv n ιω‖ *
            B k) :=
          mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hB k η)
            (mul_nonneg (norm_nonneg (cliffordMulCoord n)) (norm_nonneg _)))) hpos
      _ = _ := by ring
  · have h := (hasSum_pow_smul_sphericalMonogenicKernel hn ω η hs).mapL
      (s ^ (n - 1) • cliffordMulCoord n (euclideanCliffordCoordinateEquiv n ιω))
    simp only [← map_smul] at h ⊢
    convert h using 2 with k
    · rw [cliffordMulCoord_apply, smul_mul_smul_comm, ← pow_add]
    · rw [cliffordMulCoord_apply, smul_mul_assoc]
  -- the terms
  have hterm : ∀ k, euclideanCliffordCoordinateEquiv n (sphereIntegral fun η =>
      s ^ (n - 1 + k) • (ιω * sphericalMonogenicKernel n k ω η) * sphereL2Clifford g η) =
      euclideanCliffordCoordinateEquiv n (s ^ (n - 1 + k) • (ιω * sphereRestrict n (N k) ω)) :=
    fun k => by
      congr 1
      simp_rw [smul_mul_assoc, mul_assoc]
      rw [sphereIntegral_smul, sphereIntegral_mul_left _ (integrable_sphereCoordinates_mul_of_continuous
          (continuous_euclideanCliffordCoordinateEquiv_sphericalMonogenicKernel hn k ω) hG),
        sphereRestrict_eq_sphereIntegral_of_sphereRestrictL2_eq (by omega) (hc k) (hNe k)]
  simp_rw [hterm] at hS
  convert hS using 2
  -- the value
  refine sphereIntegral_congr_ae ?_
  filter_upwards [sphereL2Clifford_spherePositionL2_ae_eq f] with η hη
  rw [hη]
  set ιη := CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)
  have hη2 : ιη * ιη = -1 := ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv η)
  have hσ : 0 < (sphereMeasure n).real Set.univ := sphereMeasure_real_univ_pos (by omega)
  have hN : 0 < ‖s • (ω : EuclideanSpace ℝ (Fin n)) - η‖ := by
    have h1 := norm_smul_sub_sq_of_mem_unitSphere ω η s
    have h2 := one_sub_two_mul_inner_mul_add_sq_pos ω η hs
    refine (norm_nonneg _).lt_of_ne fun h0 => ?_
    rw [← h0] at h1
    nlinarith
  rw [norm_inv_smul_sub_of_mem_unitSphere ω η hs0]
  have hω2' : ∀ Y : EuclideanCliffordAlgebra n, ιω * (ιω * Y) = -Y := fun Y => by
    rw [← mul_assoc, hω2, neg_one_mul]
  have hη2' : ∀ Y : EuclideanCliffordAlgebra n, ιη * (ιη * Y) = -Y := fun Y => by
    rw [← mul_assoc, hη2, neg_one_mul]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul,
    mul_assoc, hω2', hη2', neg_neg, smul_neg, neg_mul]
  match_scalars
  all_goals
    field_simp
    rw [div_pow]
    field_simp
    ring

/-! ## The kernel through `C^{n/2}` -/

/-- **`(k + 2μ) C_k^μ = 2μ (C_k^{μ+1} − t C_{k−1}^{μ+1})`** [DLMF, (18.9.8)], at `k + 1`, for `μ ≥ 0`:
from `(k + μ) C_k^μ = μ (C_k^{μ+1} − C_{k−2}^{μ+1})` and the three-term recurrence for `C^{μ+1}`. -/
theorem add_two_mul_gegenbauerPolynomial_eval_succ {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ) (k : ℕ) :
    ((k : ℝ) + 1 + 2 * μ) * (gegenbauerPolynomial μ (k + 1)).eval t =
      2 * μ * ((gegenbauerPolynomial (μ + 1) (k + 1)).eval t -
        t * (gegenbauerPolynomial (μ + 1) k).eval t) := by
  rcases k with _ | j
  · simp [gegenbauerPolynomial_one, gegenbauerPolynomial_zero]
    ring
  · have hA := congrArg (Polynomial.eval t) (gegenbauerPolynomial_add_two_mul_add_eq μ j)
    have hR := congrArg (Polynomial.eval t) (gegenbauerPolynomial_recurrence (μ + 1) j)
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X] at hA hR
    have hne : (j : ℝ) + 2 + μ ≠ 0 := by positivity
    have h : ((j : ℝ) + 2 + μ) * ((((j + 1 : ℕ) : ℝ) + 1 + 2 * μ) *
        (gegenbauerPolynomial μ (j + 1 + 1)).eval t - 2 * μ *
          ((gegenbauerPolynomial (μ + 1) (j + 1 + 1)).eval t -
            t * (gegenbauerPolynomial (μ + 1) (j + 1)).eval t)) = 0 := by
      push_cast
      linear_combination ((j : ℝ) + 2 + 2 * μ) * hA - μ * hR
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne)

/-- **The kernel through `C^{n/2}`** [DSS92, II.1.7, Theorem 1.7.2, p. 195], `n ≥ 3`, `ν = n/2`:
`K_{k+1}(ω, η) = (C_{k+1}^ν(t) + C_k^ν(t) ω η)/σ(S^{n−1})`, `t = ⟨ω, η⟩`; and `K_0 = 1/σ`
(`sphericalMonogenicKernel_zero_eq`). -/
theorem sphericalMonogenicKernel_succ_eq_gegenbauer_half (hn : 3 ≤ n) (k : ℕ) (ω η : unitSphere n) :
    sphericalMonogenicKernel n (k + 1) ω η =
      ((sphereMeasure n).real Set.univ)⁻¹ •
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • (1 : EuclideanCliffordAlgebra n) +
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : ((n : ℝ) - 2) ≠ 0 := by linarith
  set t := inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η
  have hid := add_two_mul_gegenbauerPolynomial_eval_succ (μ := ((n : ℝ) - 2) / 2)
    (by linarith) t k
  have hc : ((k : ℝ) + n - 1) / (n - 2) *
      (gegenbauerPolynomial (((n : ℝ) - 2) / 2) (k + 1)).eval t =
      (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval t -
        t * (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval t := by
    rw [div_mul_eq_mul_div, div_eq_iff hn2]
    linear_combination hid
  rw [sphericalMonogenicKernel_succ_eq hn, hc, Algebra.algebraMap_eq_smul_one]
  module

/-- **Theorem 1.7.2** [DSS92, II.1.7, p. 195], `n ≥ 3`, `ν = n/2`: for every `f ∈ L²(S^{n−1}; Cl_{0,n})`,
`P(k + 1) f (ω) = σ⁻¹ ∫ (C_{k+1}^ν(⟨ω, η⟩) + C_k^ν(⟨ω, η⟩) ω η) f(η) dσ(η)` for almost every `ω`:
`sphericalMonogenicProjection_ae_eq` with the kernel through `C^{n/2}`. -/
theorem sphericalMonogenicProjection_succ_ae_eq_gegenbauer_half (hn : 3 ≤ n) (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicProjection n (k + 1) f =ᵐ[sphereMeasure n] fun ω => cliffordEuclideanCoord n
      (sphereIntegral fun η => (((sphereMeasure n).real Set.univ)⁻¹ •
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • (1 : EuclideanCliffordAlgebra n) +
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereL2Clifford f η) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (2 * ((k + 1 : ℕ) : ℝ) + n - 2 : ℝ) ≠ 0 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    linarith
  have h := sphericalMonogenicProjection_ae_eq (by omega) hc f
  simp_rw [sphericalMonogenicKernel_succ_eq_gegenbauer_half hn] at h
  exact h

/-- **`Q(k + 1)` from the Gegenbauer form of its kernel**: wherever
`K_{k+1}(ω, η) = (C_{k+1}^ν(t) + C_k^ν(t) ω η)/σ` with `K_{k+1}(ω, ·)` continuous, `ν = n/2`,
`Q(k + 1) f (ω) = −σ⁻¹ ∫ (C_k^ν(⟨ω, η⟩) + C_{k+1}^ν(⟨ω, η⟩) ω η) f(η) dσ(η)` for almost every
`ω`, since the kernel of `Q(k + 1)` is `−ω K_{k+1}(ω, η) η` and `ω² = η² = −1`. The common step
of `n ≥ 3` (below) and `n = 2` (`Spherical/ProjectionKernelPlane.lean`). -/
theorem sphericalMonogenicPositionProjection_succ_ae_eq_of_kernel_eq (hn : 2 ≤ n) (k : ℕ)
    (hK : ∀ ω η : unitSphere n, sphericalMonogenicKernel n (k + 1) ω η =
      ((sphereMeasure n).real Set.univ)⁻¹ •
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • (1 : EuclideanCliffordAlgebra n) +
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η))))
    (hcont : ∀ ω : unitSphere n, Continuous fun η =>
      euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n (k + 1) ω η))
    (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n (k + 1) f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n (sphereIntegral fun η => -(((sphereMeasure n).real Set.univ)⁻¹ •
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • (1 : EuclideanCliffordAlgebra n) +
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereL2Clifford f η) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (2 * ((k + 1 : ℕ) : ℝ) + n - 2 : ℝ) ≠ 0 :=
    ne_of_gt (by push_cast; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)])
  have hι : Continuous fun η : unitSphere n => euclideanCliffordCoordinateEquiv n
      (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n)))) := by
    set L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanCliffordCoordinates n :=
      (euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ
        (CliffordAlgebra.ι (euclideanQuadraticForm n)) ∘ₗ (euclideanSpaceEquiv n).toLinearMap
    exact (LinearMap.continuous_of_finiteDimensional L).comp continuous_subtype_val
  filter_upwards [sphericalMonogenicPositionProjection_ae_eq (by omega) hc f] with ω hω
  rw [hω]
  congr 1
  have hsq : ∀ (u : unitSphere n) (Y : EuclideanCliffordAlgebra n),
      CliffordAlgebra.ι (euclideanQuadraticForm n)
          (euclideanSpaceEquiv n (u : EuclideanSpace ℝ (Fin n))) *
        (CliffordAlgebra.ι (euclideanQuadraticForm n)
          (euclideanSpaceEquiv n (u : EuclideanSpace ℝ (Fin n))) * Y) = -Y := fun u Y => by
    rw [← mul_assoc, ι_mul_ι_self_of_unit (sum_sq_euclideanSpaceEquiv u), neg_one_mul]
  have hint : Integrable (sphereCoordinates fun η => sphericalMonogenicKernel n (k + 1) ω η *
      (CliffordAlgebra.ι (euclideanQuadraticForm n)
        (euclideanSpaceEquiv n (η : EuclideanSpace ℝ (Fin n))) *
        sphereL2Clifford f η)) (sphereMeasure n) :=
    integrable_sphereCoordinates_mul_of_continuous (hcont ω)
      (integrable_sphereCoordinates_mul_of_continuous hι
        (integrable_sphereCoordinates_sphereL2Clifford f))
  rw [← sphereIntegral_mul_left _ hint, ← sphereIntegral_neg]
  congr 1
  funext η
  rw [hK]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc, hsq ω, hsq η,
    neg_mul, neg_neg]
  abel_nf

/-- **Theorem 1.7.2 for `Q(k)`** [DSS92, II.1.7, p. 195], `n ≥ 3`, `ν = n/2`: for every
`f ∈ L²(S^{n−1}; Cl_{0,n})`, `Q(k + 1) f (ω) = −σ⁻¹ ∫ (C_k^ν(⟨ω, η⟩) + C_{k+1}^ν(⟨ω, η⟩) ω η) f(η) dσ(η)`
for almost every `ω`: the kernel of `Q(k + 1)` is `−ω K_{k+1}(ω, η) η`, and `ω² = η² = −1`. -/
theorem sphericalMonogenicPositionProjection_succ_ae_eq_gegenbauer_half (hn : 3 ≤ n) (k : ℕ)
    (f : CliffordSphereL2 n) :
    sphericalMonogenicPositionProjection n (k + 1) f =ᵐ[sphereMeasure n] fun ω =>
      cliffordEuclideanCoord n (sphereIntegral fun η => -(((sphereMeasure n).real Set.univ)⁻¹ •
        ((gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) k).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) • (1 : EuclideanCliffordAlgebra n) +
          (gegenbauerPolynomial (((n : ℝ) - 2) / 2 + 1) (k + 1)).eval
            (inner ℝ (ω : EuclideanSpace ℝ (Fin n)) η) •
            (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n η)))) *
        sphereL2Clifford f η) :=
  sphericalMonogenicPositionProjection_succ_ae_eq_of_kernel_eq (by omega) k
    (sphericalMonogenicKernel_succ_eq_gegenbauer_half hn k)
    (continuous_euclideanCliffordCoordinateEquiv_sphericalMonogenicKernel hn (k + 1)) f

end CliffordAnalysis
