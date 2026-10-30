/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Orthogonality
public import CliffordAnalysis.Scalar.Almansi
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Moments of the sphere and the mean-value property

Three classical computations of integrals of polynomials over the unit sphere `S^{n−1}`, for the
surface measure `σ = sphereMeasure n` of `Spherical/Polar.lean`.

* **The moments of the sphere.**  For a multi-index `α`,

  `∫_{S^{n−1}} ω^α dσ = 2 ∏ᵢ Γ((αᵢ + 1)/2) / Γ((|α| + n)/2)`  if every `αᵢ` is even, `0` otherwise.

  The Gaussian integral `∫_{ℝⁿ} x^α e^{−|x|²/2} dx` is computed twice: by Fubini it is a product
  of one-variable moments `∫_ℝ t^a e^{−t²/2} dt` (zero for odd `a`, `2^{(a+1)/2} Γ((a+1)/2)` for
  even `a`), and by polar coordinates it is `2^{(n+|α|)/2−1} Γ((n+|α|)/2)` times the sphere
  integral (`integral_gaussian_smul_homogeneous`).  The library's Gaussian `e^{−|x|²/2}` is used
  throughout; the powers of `2` cancel, and the result is the one usually derived with
  `e^{−|x|²}`.
* **The mean-value property.**  For a real harmonic polynomial `h` and any radius `r`,
  `∫_{S^{n−1}} h(rω) dσ(ω) = σ(S^{n−1}) h(0)`, and likewise for Clifford-valued harmonic, in
  particular monogenic, polynomials.  The homogeneous components `h_k` of `h` are harmonic, and
  for `k ≥ 1` orthogonal in `L²(σ)` to the constant `1` of degree `0`
  (`integral_scalarSphereRestrict_mul_eq_zero_of_ne`), so they have mean zero; `h₀ = h(0)`.
* **Pizzetti's formula.**  For every real polynomial `p`,

  `∫_{S^{n−1}} p dσ = σ(S^{n−1}) ∑_{j ≥ 0} Δʲ p(0) / (2ʲ j! n(n+2)⋯(n+2j−2))`.

  For `p` homogeneous of degree `d`, the Fischer decomposition `p = ∑ⱼ |x|^{2j} Hⱼ`
  (`exists_scalarHarmonicFischer_decomposition`) restricts on the sphere to `∑ⱼ Hⱼ`, whose mean
  is `H_{d/2}(0)` by the mean-value property, while `Δ^{d/2} p = C · H_{d/2}` with `C` the
  iterated radial constant `radialLaplacianIterateConstant n 0 0 (d/2)` of `Scalar/Almansi.lean`.

## Main results

* `integral_pow_mul_exp_neg_sq_div_two_of_odd`, `integral_pow_mul_exp_neg_sq_div_two_of_even` —
  the one-variable Gaussian moments; `integral_prod_pow_mul_gaussian` — their product is the
  Gaussian integral of a monomial on `ℝⁿ`.
* `integral_unitSphere_prod_pow` — **the moments of the sphere**, for every `n` (at `n = 0` the
  sphere is empty and mathlib's `Γ(0) = 0`); `integral_scalarSphereRestrict_monomial` — the same
  for the monomials of `MvPolynomial`.
* `integral_scalarSphereRestrict_eq_zero_of_mem_scalarHarmonicSubmodule`,
  `integral_eq_zero_of_mem_sphericalHarmonicSubmodule` — spherical harmonics of positive degree
  have mean zero.
* `integral_eval_smul_of_scalarHarmonic`, `integral_scalarSphereRestrict_of_scalarHarmonic` —
  **the mean-value property** for real harmonic polynomials, on the sphere of radius `r` and on
  the unit sphere; no hypothesis on `n`.
* `cliffordPolynomialCoordinate_polynomialLaplacian` — the coordinates of `Δ P` are the Laplacians
  of the coordinates, so those of a harmonic `P` are harmonic.
* `sphereIntegral_realize_smul_of_polynomialHarmonic`,
  `sphereIntegral_sphereRestrict_of_polynomialHarmonic`,
  `sphereIntegral_sphereRestrict_of_polynomialMonogenic` — the Clifford-valued mean-value
  property, `∫_{S^{n−1}} P dσ = σ(S^{n−1}) P(0)`, for harmonic and monogenic `P`.
* `integral_scalarSphereRestrict_of_isHomogeneous`, `integral_scalarSphereRestrict_eq_sum` —
  **Pizzetti's formula**, for homogeneous and for arbitrary real polynomials; no hypothesis on
  `n` (at `n = 0` both sides vanish, mathlib's `x / 0 = 0` included).  `radialLaplacianIterateConstant_zero_zero` — its
  denominators are `2ʲ j! n(n+2)⋯(n+2j−2)`.

## What is not here

Only spheres centred at the origin: other centres and balls are `Spherical/MeanValue.lean`,
through the harmonic translate `h(· + c)`.  The mean-value property for harmonic functions that
are not polynomials is not stated.  Pizzetti's formula is proved for polynomials only, where
the series is a finite sum.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## One-variable Gaussian moments -/

/-- **Odd Gaussian moments vanish**: `∫_ℝ t^a e^{−t²/2} dt = 0` for odd `a`, the integrand
being odd. -/
theorem integral_pow_mul_exp_neg_sq_div_two_of_odd {a : ℕ} (ha : Odd a) :
    ∫ t : ℝ, t ^ a * Real.exp (-t ^ 2 / 2) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => t ^ a * Real.exp (-t ^ 2 / 2)) volume
  simp only [ha.neg_pow, neg_sq, neg_mul, integral_neg] at h
  linarith

/-- **Even Gaussian moments**: `∫_ℝ t^a e^{−t²/2} dt = 2^{(a+1)/2} Γ((a+1)/2)` for even `a`,
twice the half-line moment `integral_Ioi_pow_mul_exp_neg_sq_div_two`. -/
theorem integral_pow_mul_exp_neg_sq_div_two_of_even {a : ℕ} (ha : Even a) :
    ∫ t : ℝ, t ^ a * Real.exp (-t ^ 2 / 2) =
      2 ^ (((a : ℝ) + 1) / 2) * Real.Gamma (((a : ℝ) + 1) / 2) := by
  have h := integral_comp_abs (f := fun t : ℝ => t ^ a * Real.exp (-t ^ 2 / 2))
  simp only [ha.pow_abs, sq_abs] at h
  rw [h, integral_Ioi_pow_mul_exp_neg_sq_div_two, Real.rpow_sub (by norm_num), Real.rpow_one]
  ring

/-! ## Gaussian moments on `ℝⁿ` -/

/-- **Gaussian integrals of monomials factor**:
`∫_{ℝⁿ} x^α e^{−|x|²/2} dx = ∏ᵢ ∫_ℝ t^{αᵢ} e^{−t²/2} dt` (Fubini). -/
theorem integral_prod_pow_mul_gaussian (α : Fin n → ℕ) :
    ∫ x : EuclideanPoint n, (∏ i, x i ^ α i) * gaussian x =
      ∏ i, ∫ t : ℝ, t ^ α i * Real.exp (-t ^ 2 / 2) := by
  simp_rw [gaussian_eq_prod, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => t ^ α i * Real.exp (-t ^ 2 / 2))

/-! ## Moments of the sphere -/

/-- A monomial `x^α` is homogeneous of degree `|α|` along rays. -/
theorem prod_pow_smul (α : Fin n → ℕ) (r : ℝ) (x : EuclideanPoint n) :
    ∏ i, (r • x) i ^ α i = r ^ (∑ i, α i) * ∏ i, x i ^ α i := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_pow]

/-- **The moments of the sphere.**  For a multi-index `α`,

`∫_{S^{n−1}} ω^α dσ(ω) = 2 ∏ᵢ Γ((αᵢ + 1)/2) / Γ((|α| + n)/2)`  if every `αᵢ` is even,

and `0` otherwise.  The Gaussian integral of `x^α` is a product of one-variable moments
(`integral_prod_pow_mul_gaussian`), and also `2^{(n+|α|)/2−1} Γ((n+|α|)/2)` times the sphere
integral (`integral_gaussian_smul_homogeneous`).  True for every `n`: at `n = 0` the sphere is
empty and `Γ(0) = 0` in mathlib. -/
theorem integral_unitSphere_prod_pow (α : Fin n → ℕ) :
    ∫ ω, ∏ i, euclideanSpaceEquiv n ω i ^ α i ∂sphereMeasure n =
      if ∀ i, Even (α i) then
        2 * (∏ i, Real.Gamma (((α i : ℝ) + 1) / 2)) /
          Real.Gamma ((((∑ i, α i : ℕ) : ℝ) + n) / 2)
      else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Measure.eq_zero_of_isEmpty (sphereMeasure 0)]
  set k := ∑ i, α i
  have hkey := integral_gaussian_smul_homogeneous hn (fun x : EuclideanPoint n => ∏ i, x i ^ α i)
    k (fun ω r _ => by simp only [prod_pow_smul, smul_eq_mul]; rfl)
  simp only [smul_eq_mul] at hkey
  rw [show (fun x : EuclideanPoint n => gaussian x * ∏ i, x i ^ α i) =
      fun x => (∏ i, x i ^ α i) * gaussian x from funext fun x => mul_comm _ _,
    integral_prod_pow_mul_gaussian] at hkey
  set I := ∫ ω, ∏ i, euclideanSpaceEquiv n ω i ^ α i ∂sphereMeasure n
  have hC : 0 < 2 ^ (((n : ℝ) + k) / 2 - 1) * Real.Gamma (((n : ℝ) + k) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity))
  split_ifs with hα
  · rw [Finset.prod_congr rfl fun i _ => integral_pow_mul_exp_neg_sq_div_two_of_even (hα i),
      Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by norm_num)] at hkey
    have hsum : ∑ i, ((α i : ℝ) + 1) / 2 = ((n : ℝ) + k) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp [k, add_comm]
    rw [hsum] at hkey
    have hΓ : Real.Gamma (((n : ℝ) + k) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h2 : (2 : ℝ) ^ (((n : ℝ) + k) / 2) = 2 ^ (((n : ℝ) + k) / 2 - 1) * 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_mul_cancel₀ _ (by norm_num)]
    have h2' : (0 : ℝ) < 2 ^ (((n : ℝ) + k) / 2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
    rw [add_comm (k : ℝ)]
    rw [h2] at hkey
    field_simp
    nlinarith [hkey]
  · push Not at hα
    obtain ⟨i, hi⟩ := hα
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (integral_pow_mul_exp_neg_sq_div_two_of_odd (Nat.not_even_iff_odd.1 hi))] at hkey
    exact (mul_eq_zero.1 hkey.symm).resolve_left hC.ne'

/-- **The moments of the sphere, for monomials**: `integral_unitSphere_prod_pow` read on the
restriction of the monomial `x^α` of `MvPolynomial`. -/
theorem integral_scalarSphereRestrict_monomial (α : Fin n →₀ ℕ) :
    ∫ ω, scalarSphereRestrict n (MvPolynomial.monomial α 1) ω ∂sphereMeasure n =
      if ∀ i, Even (α i) then
        2 * (∏ i, Real.Gamma (((α i : ℝ) + 1) / 2)) /
          Real.Gamma ((((∑ i, α i : ℕ) : ℝ) + n) / 2)
      else 0 := by
  rw [← integral_unitSphere_prod_pow]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [scalarSphereRestrict_apply, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _)]

/-! ## The mean-value property -/

/-- Restrictions of real polynomials, read at any radius, are continuous on the sphere. -/
theorem continuous_eval_smul_euclideanSpaceEquiv (r : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun ω : unitSphere n => MvPolynomial.eval (r • euclideanSpaceEquiv n ω) p :=
  (MvPolynomial.continuous_eval p).comp
    (((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val).const_smul r)

/-- Restrictions of real polynomials are continuous on the sphere. -/
theorem continuous_scalarSphereRestrict (p : MvPolynomial (Fin n) ℝ) :
    Continuous (scalarSphereRestrict n p) := by
  have h := continuous_eval_smul_euclideanSpaceEquiv (n := n) 1 p
  simp only [one_smul] at h
  exact h

/-- **A spherical harmonic of positive degree has mean zero**: for `p` homogeneous harmonic of
degree `k ≠ 0`, `∫_{S^{n−1}} p dσ = 0`.  This is its orthogonality to the constant `1 ∈ H₀`
(`integral_scalarSphereRestrict_mul_eq_zero_of_ne`). -/
theorem integral_scalarSphereRestrict_eq_zero_of_mem_scalarHarmonicSubmodule {k : ℕ}
    (hk : k ≠ 0) {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ scalarHarmonicSubmodule n k) :
    ∫ ω, scalarSphereRestrict n p ω ∂sphereMeasure n = 0 := by
  have h1 : (1 : MvPolynomial (Fin n) ℝ) ∈ scalarHarmonicSubmodule n 0 := by
    rw [mem_scalarHarmonicSubmodule]
    exact ⟨MvPolynomial.isHomogeneous_one _ _,
      scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (MvPolynomial.isHomogeneous_one _ _)
        (by norm_num)⟩
  simpa using integral_scalarSphereRestrict_mul_eq_zero_of_ne hp h1 hk


/-- The same on the sphere: a spherical harmonic of degree `k ≠ 0` has mean zero. -/
theorem integral_eq_zero_of_mem_sphericalHarmonicSubmodule {k : ℕ} (hk : k ≠ 0)
    {F : unitSphere n → ℝ} (hF : F ∈ sphericalHarmonicSubmodule n k) :
    ∫ ω, F ω ∂sphereMeasure n = 0 := by
  obtain ⟨p, hp, rfl⟩ := hF
  exact integral_scalarSphereRestrict_eq_zero_of_mem_scalarHarmonicSubmodule hk hp

/-- **The mean-value property on spheres centred at the origin.**  For a real harmonic
polynomial `h` and every radius `r`, `∫_{S^{n−1}} h(rω) dσ(ω) = σ(S^{n−1}) h(0)`.  Each
homogeneous component `h_k` is harmonic (`ScalarHarmonic.homogeneousComponent`) and scales as
`h_k(rω) = r^k h_k(ω)`; for `k ≥ 1` it has mean zero, and `h₀ = h(0)`.  No hypothesis on `n`. -/
theorem integral_eval_smul_of_scalarHarmonic {p : MvPolynomial (Fin n) ℝ}
    (hp : ScalarHarmonic p) (r : ℝ) :
    ∫ ω, MvPolynomial.eval (r • euclideanSpaceEquiv n ω) p ∂sphereMeasure n =
      (sphereMeasure n).real univ * MvPolynomial.eval 0 p := by
  classical
  have hsplit : ∀ ω : unitSphere n, MvPolynomial.eval (r • euclideanSpaceEquiv n ω) p =
      ∑ k ∈ Finset.range (p.totalDegree + 1), r ^ k *
        scalarSphereRestrict n (MvPolynomial.homogeneousComponent k p) ω := by
    intro ω
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mvPolynomial_eval_smul_of_isHomogeneous
      (MvPolynomial.homogeneousComponent_isHomogeneous k p), scalarSphereRestrict_apply]
  simp_rw [hsplit]
  rw [integral_finsetSum _ fun k _ => (integrable_sphereMeasure_of_continuous
    (continuous_scalarSphereRestrict _)).const_mul _]
  rw [Finset.sum_eq_single 0]
  · rw [MvPolynomial.homogeneousComponent_zero]
    simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff]
  · intro k _ hk
    rw [integral_const_mul, integral_scalarSphereRestrict_eq_zero_of_mem_scalarHarmonicSubmodule hk
      ((mem_scalarHarmonicSubmodule _).2 ⟨MvPolynomial.homogeneousComponent_isHomogeneous k p,
        hp.homogeneousComponent k⟩), mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.succ_pos _)) h

/-- **The mean-value property for harmonic polynomials**: for a real harmonic polynomial `h`,
`∫_{S^{n−1}} h dσ = σ(S^{n−1}) h(0)`. -/
theorem integral_scalarSphereRestrict_of_scalarHarmonic {p : MvPolynomial (Fin n) ℝ}
    (hp : ScalarHarmonic p) :
    ∫ ω, scalarSphereRestrict n p ω ∂sphereMeasure n =
      (sphereMeasure n).real univ * MvPolynomial.eval 0 p := by
  simpa using integral_eval_smul_of_scalarHarmonic hp 1

/-! ## Clifford-valued harmonic and monogenic polynomials -/

/-- **The coordinates of `Δ P` are the Laplacians of the coordinates**: the Laplacian acts on the
polynomial factor only. -/
theorem cliffordPolynomialCoordinate_polynomialLaplacian (P : CliffordPolynomial n)
    (s : Finset (Fin n)) :
    cliffordPolynomialCoordinate n (polynomialLaplacian P) s =
      scalarLaplacian (cliffordPolynomialCoordinate n P s) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polynomialLaplacian_eq_sum]
      have hterm : ∀ i : Fin n,
          polynomialPartialDerivative i
              (polynomialPartialDerivative i (CliffordPolynomial.tmul a p)) =
            CliffordPolynomial.tmul a (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
        intro i
        rw [polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul]
      rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl,
        Finset.sum_congr rfl (fun i _ => hterm i), map_sum, Finset.sum_apply]
      simp only [CliffordPolynomial.tmul, cliffordPolynomialCoordinate_tmul]
      rw [map_smul, scalarLaplacian_apply, Finset.smul_sum]
  | add P Q hP hQ =>
      rw [polynomialLaplacian_add, map_add, map_add, Pi.add_apply, Pi.add_apply, hP, hQ,
        map_add]

/-- The coordinate polynomials of a harmonic Clifford polynomial are harmonic. -/
theorem PolynomialHarmonic.scalarHarmonic_cliffordPolynomialCoordinate {P : CliffordPolynomial n}
    (hP : PolynomialHarmonic P) (s : Finset (Fin n)) :
    ScalarHarmonic (cliffordPolynomialCoordinate n P s) := by
  rw [ScalarHarmonic, ← cliffordPolynomialCoordinate_polynomialLaplacian,
    show polynomialLaplacian P = 0 from hP, map_zero, Pi.zero_apply]

/-- **The mean-value property for Clifford-valued harmonic polynomials**, on the sphere of any
radius centred at the origin: `∫_{S^{n−1}} P(rω) dσ(ω) = σ(S^{n−1}) P(0)`, coordinatewise from
`integral_eval_smul_of_scalarHarmonic`. -/
theorem sphereIntegral_realize_smul_of_polynomialHarmonic {P : CliffordPolynomial n}
    (hP : PolynomialHarmonic P) (r : ℝ) :
    sphereIntegral (fun ω : unitSphere n =>
        cliffordPolynomialRealize n P (r • euclideanSpaceEquiv n ω)) =
      (sphereMeasure n).real univ • cliffordPolynomialRealize n P 0 := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_sphereIntegral, map_smul]
  funext s
  have hint : Integrable (sphereCoordinates fun ω : unitSphere n =>
      cliffordPolynomialRealize n P (r • euclideanSpaceEquiv n ω)) (sphereMeasure n) :=
    integrable_sphereCoordinates ((cliffordPolynomialRealize_smooth P).continuous.comp
      (((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val).const_smul r))
  have hs := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply] at hs
  rw [← hs]
  simp only [sphereCoordinates_apply,
    euclideanCliffordCoordinateEquiv_cliffordPolynomialRealize, Pi.smul_apply, smul_eq_mul]
  exact integral_eval_smul_of_scalarHarmonic
    (hP.scalarHarmonic_cliffordPolynomialCoordinate s) r

/-- **The mean-value property for Clifford-valued harmonic polynomials**:
`∫_{S^{n−1}} P dσ = σ(S^{n−1}) P(0)`. -/
theorem sphereIntegral_sphereRestrict_of_polynomialHarmonic {P : CliffordPolynomial n}
    (hP : PolynomialHarmonic P) :
    sphereIntegral (sphereRestrict n P) =
      (sphereMeasure n).real univ • cliffordPolynomialRealize n P 0 := by
  have h := sphereIntegral_realize_smul_of_polynomialHarmonic hP 1
  simp only [one_smul] at h
  exact h

/-- **The mean-value property for monogenic polynomials**: a monogenic `P` is harmonic, so
`∫_{S^{n−1}} P dσ = σ(S^{n−1}) P(0)`. -/
theorem sphereIntegral_sphereRestrict_of_polynomialMonogenic {P : CliffordPolynomial n}
    (hP : PolynomialMonogenic P) :
    sphereIntegral (sphereRestrict n P) =
      (sphereMeasure n).real univ • cliffordPolynomialRealize n P 0 :=
  sphereIntegral_sphereRestrict_of_polynomialHarmonic (PolynomialMonogenic.polynomialHarmonic P hP)

/-! ## Pizzetti's formula -/

/-- A homogeneous polynomial of positive degree vanishes at the origin. -/
theorem eval_zero_eq_zero_of_isHomogeneous {d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hd : d ≠ 0) : MvPolynomial.eval 0 p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  by_contra h
  exact hd (by simpa using (hp h).symm)

/-- `Δʲ p` vanishes at the origin for `p` homogeneous of degree `d`, unless `j = ⌊d/2⌋`: below,
`Δʲ p` is homogeneous of positive degree; above, `Δʲ p = 0`. -/
theorem eval_zero_scalarLaplacian_iterate_eq_zero {d j : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hj : j ≠ d / 2) :
    MvPolynomial.eval 0 (scalarLaplacian^[j] p) = 0 := by
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact eval_zero_eq_zero_of_isHomogeneous (hp.scalarLaplacian_iterate j) (by omega)
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 1 + d / 2 := ⟨j - (1 + d / 2), by omega⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply,
      scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (hp.scalarLaplacian_iterate (d / 2))
        (by omega), iterate_map_zero, map_zero]

/-- The denominator of Pizzetti's formula: `Δᵐ |x|^{2m} = 2ᵐ m! n(n+2)⋯(n+2m−2)`, the iterated
radial constant `radialLaplacianIterateConstant n 0 0 m` of `Scalar/Almansi.lean`. -/
theorem radialLaplacianIterateConstant_zero_zero (m : ℕ) :
    radialLaplacianIterateConstant n 0 0 m =
      2 ^ m * m.factorial * ∏ i ∈ Finset.range m, (n + 2 * i) := by
  induction m with
  | zero => simp [radialLaplacianIterateConstant]
  | succ m ih =>
      rw [radialLaplacianIterateConstant, Finset.prod_range_succ, ← radialLaplacianIterateConstant,
        ih, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
      ring

/-- **Pizzetti's formula for a homogeneous polynomial.**  For `p` homogeneous of degree `d`,
with `m = ⌊d/2⌋`,

`∫_{S^{n−1}} p dσ = σ(S^{n−1}) · Δᵐ p(0) / (2ᵐ m! n(n+2)⋯(n+2m−2))`,

the denominator being `radialLaplacianIterateConstant n 0 0 m`; for odd `d` both sides vanish,
and at `n = 0` the sphere is empty.
From the Fischer decomposition `p = ∑ⱼ |x|^{2j} Hⱼ`: on the sphere `p = ∑ⱼ Hⱼ`, whose mean is
`H_m(0)` by the mean-value property, and `Δᵐ p = C · H_m`
(`scalarLaplacian_iterate_scalarRadiusSquared_pow_add_mul`). -/
theorem integral_scalarSphereRestrict_of_isHomogeneous {d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    ∫ ω, scalarSphereRestrict n p ω ∂sphereMeasure n =
      (sphereMeasure n).real univ * (MvPolynomial.eval 0 (scalarLaplacian^[d / 2] p) /
        (radialLaplacianIterateConstant n 0 0 (d / 2) : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Measure.eq_zero_of_isEmpty (sphereMeasure 0)]
  obtain ⟨H, hH, hsum⟩ := exists_scalarHarmonicFischer_decomposition hn hp
  have hHm : ∀ j ∈ Finset.range (d / 2 + 1), H j ∈ scalarHarmonicSubmodule n (d - 2 * j) :=
    fun j hj => (mem_scalarHarmonicSubmodule _).2 (hH j hj)
  have hmem : d / 2 ∈ Finset.range (d / 2 + 1) := Finset.self_mem_range_succ _
  -- the sphere side
  have hL : ∫ ω, scalarSphereRestrict n p ω ∂sphereMeasure n =
      (sphereMeasure n).real univ * MvPolynomial.eval 0 (H (d / 2)) := by
    conv_lhs => rw [hsum, map_sum]
    simp only [scalarSphereRestrict_scalarRadiusSquared_pow_mul, Finset.sum_apply]
    rw [integral_finsetSum _ fun j _ => integrable_sphereMeasure_of_continuous
      (continuous_scalarSphereRestrict (H j))]
    rw [Finset.sum_congr rfl fun j hj =>
      integral_scalarSphereRestrict_of_scalarHarmonic (n := n) (hH j hj).2,
      ← Finset.mul_sum, Finset.sum_eq_single (d / 2)]
    · intro j hj hjm
      rw [eval_zero_eq_zero_of_isHomogeneous (hH j hj).1 (by simp at hj; omega)]
    · exact fun h => absurd hmem h
  -- the Laplacian side
  have hR : scalarLaplacian^[d / 2] p =
      radialLaplacianIterateConstant n (d - 2 * (d / 2)) 0 (d / 2) • H (d / 2) := by
    rw [← scalarLaplacian_pow_apply, hsum, map_sum, Finset.sum_eq_single (d / 2)]
    · have h := scalarLaplacian_iterate_scalarRadiusSquared_pow_add_mul (hHm _ hmem) 0 (d / 2)
      simp only [zero_add, pow_zero, one_mul] at h
      rw [scalarLaplacian_pow_apply, h]
    · intro j hj hjm
      rw [scalarLaplacian_pow_apply]
      exact scalarLaplacian_iterate_scalarRadiusSquared_pow_mul_eq_zero (hHm j hj)
        (by simp at hj; omega)
    · exact fun h => absurd hmem h
  rw [hL, hR, map_nsmul, nsmul_eq_mul]
  rcases Nat.even_or_odd d with hd | hd
  · have h0 : d - 2 * (d / 2) = 0 := by obtain ⟨m, rfl⟩ := hd; omega
    rw [h0]
    have hc : (radialLaplacianIterateConstant n 0 0 (d / 2) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (radialLaplacianIterateConstant_ne_zero hn 0 0 _)
    field_simp
  · rw [eval_zero_eq_zero_of_isHomogeneous (hH _ hmem).1
      (by obtain ⟨m, rfl⟩ := hd; omega)]
    simp

/-- **Pizzetti's formula** for real polynomials:

`∫_{S^{n−1}} p dσ = σ(S^{n−1}) ∑_{j ≥ 0} Δʲ p(0) / (2ʲ j! n(n+2)⋯(n+2j−2))`,

the denominators being `radialLaplacianIterateConstant n 0 0 j`, the sum finite
(`j ≤ deg p`).  Componentwise from `integral_scalarSphereRestrict_of_isHomogeneous`: `Δʲ p_d(0)`
is zero unless `d = 2j` or `d = 2j + 1`, and zero also then when `d` is odd. -/
theorem integral_scalarSphereRestrict_eq_sum (p : MvPolynomial (Fin n) ℝ) :
    ∫ ω, scalarSphereRestrict n p ω ∂sphereMeasure n =
      (sphereMeasure n).real univ * ∑ j ∈ Finset.range (p.totalDegree + 1),
        MvPolynomial.eval 0 (scalarLaplacian^[j] p) /
          (radialLaplacianIterateConstant n 0 0 j : ℝ) := by
  classical
  have hcomp : ∀ j, MvPolynomial.eval 0 (scalarLaplacian^[j] p) =
      ∑ d ∈ Finset.range (p.totalDegree + 1),
        MvPolynomial.eval 0 (scalarLaplacian^[j] (MvPolynomial.homogeneousComponent d p)) := by
    intro j
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    rw [← scalarLaplacian_pow_apply, map_sum, map_sum]
    simp only [scalarLaplacian_pow_apply]
  simp_rw [hcomp, Finset.sum_div]
  rw [Finset.sum_comm]
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ fun d _ => integrable_sphereMeasure_of_continuous
    (continuous_scalarSphereRestrict _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hpd := MvPolynomial.homogeneousComponent_isHomogeneous d p
  rw [integral_scalarSphereRestrict_of_isHomogeneous hpd, Finset.sum_eq_single (d / 2)]
  · intro j _ hj
    rw [eval_zero_scalarLaplacian_iterate_eq_zero hpd hj, zero_div]
  · intro h
    exact absurd (Finset.mem_range.2 (by simp at hd; omega)) h

end CliffordAnalysis
