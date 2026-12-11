/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereConjugateHarmonic
public import CliffordAnalysis.Hardy.ConjugatePoissonGegenbauer

/-!
# The examples of the spherical construction of conjugate harmonic functions

[BDeS04, §6]: the construction of Theorem 3, `h(rω) = r^{2−m}(∫_c^r ρ^{m−3}u(ρω) dρ + C(ω))`,
`w = −Γ[h]`, `f = u + w` monogenic, on three examples, with the limit cases `c = 0` and `c = +∞`
the paper uses (the library's Theorem 3 takes `0 < c < ∞`).

* `∂ₓ`, `E` and `Γ` on linear functions: `Γ T(x) = −x ∑ₖ eₖT(eₖ) − T(x)`
  (`smoothAngular_linearMap`).
* Example 1, `u = xᵢ`, `c = 0`: `h = xᵢ/(m − 1)` (`sphericalConjugatePotential_coord`),
  `w = (x eᵢ + xᵢ)/(m − 1) = (1/(m − 1))∑_{k≠i} xₖeₖeᵢ`
  (`neg_smoothAngular_sphericalConjugatePotential_coord`, `example1W_eq_sum`),
  `v = −ωw = (r/(m − 1))[(1 − ωᵢ²)eᵢ − ∑_{k≠i} ωᵢωₖeₖ]` (`neg_mul_example1W`; the printed form
  without the factors `ωᵢ` refuted, `not_forall_neg_mul_example1W_printed`), `E`, `Γ` of `u` and
  `w`, and the second monogenic `g = xᵢ + xⱼeⱼeᵢ` with (8), (9) and `Γ[w − w̃] = −E[w − w̃]`
  (`example1_eight`, `example1_nine`, `example1_gamma_sub`).
* Example 2, `u = xᵢ/rᵐ`, `c = +∞`: `h = −xᵢ/rᵐ` (`example2_potential`),
  `w = −Γ[h] = −(x eᵢ + xᵢ)/rᵐ` (`neg_smoothAngular_neg_coord_div`; the printed `w = Γ[h]`
  refuted, `not_forall_smoothAngular_neg_coord_div_printed`), `v` and `f = (x̄/rᵐ)eᵢ` monogenic
  (`example2_tangential`, `example2_f`, `smoothDirac_example2`).
* Example 4, the Poisson kernel, `c = 0`: for `x ≠ 0` the potential is the radial average
  `∫₀¹ s^{m−3}P(sx) ds` (`sphericalConjugatePotential_eq_radialScalarAverage`), whose gradient is
  the radial average of `∇P` (`coordGradient_radialScalarAverage`), so that `−Γ[h] = x ∧ ∇h` is
  [BVA93]'s `Q_m` (`neg_smoothAngular_sphericalConjugatePotential_poisson`, through
  `cliffordOuter_radialConjugateField_poisson`); and
  `Q = −(1/r^{m−2})∫₀ʳ ρ^{m−3}Γ[P(ρω, η)] dρ` (`ballConjPoisson_eq_integral_smoothAngular`).

The paper's own statements: `Literature/BrackxDeSchepper2004ConjugateHarmonicSpherical.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis
open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔞" => algebraMap ℝ (EuclideanCliffordAlgebra m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝐞" k:max => CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector k)

/-! ## `∂ₓ`, `E` and `Γ` on linear functions -/

theorem smoothDirac_linearMap (T : EuclideanPoint m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) :
    smoothDirac (fun y => T y) x = ∑ k, 𝐞 k * T (standardBasisVector k) := by
  simp only [smoothDirac, smoothPartial_linearMap, smul_eq_mul]

theorem smoothEuler_linearMap (T : EuclideanPoint m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) : smoothEuler (fun y => T y) x = T x := by
  have hx : x = ∑ k, x k • standardBasisVector k := by
    funext k; simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  simp only [smoothEuler, smoothPartial_linearMap]
  conv_rhs => rw [hx]
  simp [map_sum]

/-- **`Γ` on a linear function**: `Γ T(x) = −x ∑ₖ eₖ T(eₖ) − T(x)`. -/
theorem smoothAngular_linearMap (T : EuclideanPoint m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) :
    smoothAngular (fun y => T y) x = -(ιₘ x * ∑ k, 𝐞 k * T (standardBasisVector k)) - T x := by
  rw [smoothAngular, smoothDirac_linearMap, smoothEuler_linearMap]

/-- `∑_{k ≠ i} xₖ eₖ eᵢ = x eᵢ + xᵢ`. -/
private theorem sum_erase_smul_generator_mul (x : EuclideanPoint m) (i : Fin m) :
    ∑ k ∈ Finset.univ.erase i, x k • (𝐞 k * 𝐞 i) = ιₘ x * 𝐞 i + 𝔞 (x i) := by
  rw [ι_eq_sum_smul_generator x, Finset.sum_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    smul_mul_assoc, gen_mul_gen_self, Algebra.algebraMap_eq_smul_one]
  simp only [smul_mul_assoc, smul_neg]
  abel

private theorem sum_generator_mul_algebraMap_single (i : Fin m) :
    ∑ k, 𝐞 k * 𝔞 (standardBasisVector k i) = 𝐞 i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by
    simp [standardBasisVector, Ne.symm hk]) (by simp)]
  simp [standardBasisVector]

private theorem sum_generator_mul_generator_mul (a : EuclideanCliffordAlgebra m) :
    ∑ k, 𝐞 k * (𝐞 k * a) = -(m : ℝ) • a := by
  simp only [← mul_assoc, gen_mul_gen_self, neg_mul, one_mul, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, neg_smul, ← Nat.cast_smul_eq_nsmul ℝ]

/-! ## [BDeS04, Example 1]: `u = xᵢ` -/

section Example1

variable (i : Fin m)

/-- The linear function `xᵢ`. -/
def coordLinear : EuclideanPoint m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
  Algebra.linearMap ℝ _ ∘ₗ LinearMap.proj i

/-- The linear function `(x eᵢ + xᵢ)/(m − 1) = (1/(m − 1))∑_{k≠i} xₖ eₖ eᵢ`. -/
def example1W : EuclideanPoint m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
  ((m : ℝ) - 1)⁻¹ • (LinearMap.mulRight ℝ (𝐞 i) ∘ₗ ιₘ + coordLinear i)

private theorem coordLinear_apply (x : EuclideanPoint m) : coordLinear i x = 𝔞 (x i) := rfl

theorem example1W_apply (x : EuclideanPoint m) :
    example1W i x = ((m : ℝ) - 1)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) := rfl

private theorem sum_generator_mul_coordLinear :
    ∑ k, 𝐞 k * coordLinear i (standardBasisVector k) = 𝐞 i :=
  sum_generator_mul_algebraMap_single i

private theorem sum_generator_mul_example1W (hm : 2 ≤ m) :
    ∑ k, 𝐞 k * example1W i (standardBasisVector k) = -𝐞 i := by
  simp only [example1W_apply, mul_smul_comm, ← Finset.smul_sum, mul_add, Finset.sum_add_distrib,
    sum_generator_mul_generator_mul, sum_generator_mul_algebraMap_single]
  have h : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  calc ((m : ℝ) - 1)⁻¹ • (-(m : ℝ) • 𝐞 i + 𝐞 i) = (((m : ℝ) - 1)⁻¹ * (-(m : ℝ) + 1)) • 𝐞 i := by
        module
    _ = -𝐞 i := by
        rw [show ((m : ℝ) - 1)⁻¹ * (-(m : ℝ) + 1) = -1 by field_simp; ring, neg_one_smul]

end Example1

section Example1b

variable (i : Fin m)

/-- `Γ[xᵢ] = −x eᵢ − xᵢ`. -/
theorem smoothAngular_coord (x : EuclideanPoint m) :
    smoothAngular (fun y => 𝔞 (y i)) x = -(ιₘ x * 𝐞 i) - 𝔞 (x i) := by
  have := smoothAngular_linearMap (coordLinear i) x
  rwa [sum_generator_mul_coordLinear] at this

/-- `E[xᵢ] = xᵢ`. -/
theorem smoothEuler_coord (x : EuclideanPoint m) :
    smoothEuler (fun y => 𝔞 (y i)) x = 𝔞 (x i) :=
  smoothEuler_linearMap (coordLinear i) x

theorem smoothEuler_example1W (x : EuclideanPoint m) :
    smoothEuler (fun y => example1W i y) x = example1W i x :=
  smoothEuler_linearMap _ x

private theorem smoothAngular_example1W (hm : 2 ≤ m) (x : EuclideanPoint m) :
    smoothAngular (fun y => example1W i y) x = ιₘ x * 𝐞 i - example1W i x := by
  rw [smoothAngular_linearMap, sum_generator_mul_example1W i hm, mul_neg, neg_neg]

/-- `x eᵢ + xᵢ = ∑_{k≠i} xₖ eₖ eᵢ`, so `w = (1/(m − 1))∑_{k≠i} xₖ eₖ eᵢ`. -/
theorem example1W_eq_sum (x : EuclideanPoint m) :
    example1W i x = ((m : ℝ) - 1)⁻¹ • ∑ k ∈ Finset.univ.erase i, x k • (𝐞 k * 𝐞 i) := by
  rw [example1W_apply, sum_erase_smul_generator_mul]

/-- `Γ[w] = −xᵢ + ((m − 2)/(m − 1))∑_{k≠i} xₖ eₖ eᵢ`. -/
theorem smoothAngular_example1W_eq_sum (hm : 2 ≤ m) (x : EuclideanPoint m) :
    smoothAngular (fun y => example1W i y) x =
      -𝔞 (x i) + (((m : ℝ) - 2) / ((m : ℝ) - 1)) • ∑ k ∈ Finset.univ.erase i, x k • (𝐞 k * 𝐞 i) := by
  have h : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [smoothAngular_example1W i hm, example1W_eq_sum, sum_erase_smul_generator_mul]
  have hs : ((m : ℝ) - 2) / ((m : ℝ) - 1) = 1 - ((m : ℝ) - 1)⁻¹ := by field_simp; ring
  rw [hs, sub_smul, one_smul]
  abel

/-- `u + w` is monogenic, `D(u + w) = 0`. -/
theorem smoothDirac_coord_add_example1W (hm : 2 ≤ m) (x : EuclideanPoint m) :
    smoothDirac (fun y => 𝔞 (y i) + example1W i y) x = 0 := by
  have := smoothDirac_linearMap (coordLinear i + example1W i) x
  simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib, sum_generator_mul_coordLinear,
    sum_generator_mul_example1W i hm, add_neg_cancel] at this
  exact this

/-- `−ω w = (r/(m − 1))[(1 − ωᵢ²)eᵢ − ∑_{k≠i} ωᵢωₖ eₖ]`, `ω = x/r`. -/
theorem neg_mul_example1W (x : EuclideanPoint m) (hx : x ≠ 0) :
    -(ιₘ ((euclideanNorm x)⁻¹ • x) * example1W i x) =
      (euclideanNorm x / ((m : ℝ) - 1)) • ((1 - (x i / euclideanNorm x) ^ 2) • 𝐞 i -
        ∑ k ∈ Finset.univ.erase i, (x i / euclideanNorm x * (x k / euclideanNorm x)) • 𝐞 k) := by
  have hr : euclideanNorm x ≠ 0 := (euclideanNorm_pos_of_ne_zero hx).ne'
  set r := euclideanNorm x
  have h1 : (x i / r ^ 2) • ιₘ x = (x i / r * (x i / r)) • 𝐞 i +
      ∑ k ∈ Finset.univ.erase i, (x i / r * (x k / r)) • 𝐞 k := by
    rw [ι_eq_sum_smul_generator x, Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [smul_smul]
    congr 1
    · congr 1; ring
    · exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have hsum : ∑ k ∈ Finset.univ.erase i, (x i / r * (x k / r)) • 𝐞 k =
      (x i / r ^ 2) • ιₘ x - (x i / r * (x i / r)) • 𝐞 i := by
    rw [h1]; abel
  have hxx : ιₘ x * ιₘ x = (-r ^ 2) • (1 : EuclideanCliffordAlgebra m) := by
    rw [ι_mul_ι_self, ← sq_euclideanNorm]
  rw [hsum, example1W_apply, map_smul, smul_mul_smul_comm, mul_add, ← mul_assoc, hxx,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  match_scalars <;> field_simp
  ring

/-- **[BDeS04, Example 1], p. 12**, as printed: `v = (r/(m − 1))[(1 − ωᵢ²)eᵢ − ∑_{k≠i} ωₖeₖ]`
fails at `x = eⱼ`, `j ≠ i`. -/
theorem not_forall_neg_mul_example1W_printed (hm : 2 ≤ m) :
    ¬ ∀ x : EuclideanPoint m, x ≠ 0 → -(ιₘ ((euclideanNorm x)⁻¹ • x) * example1W i x) =
      (euclideanNorm x / ((m : ℝ) - 1)) • ((1 - (x i / euclideanNorm x) ^ 2) • 𝐞 i -
        ∑ k ∈ Finset.univ.erase i, (x k / euclideanNorm x) • 𝐞 k) := by
  intro h
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
    by_contra hc
    push Not at hc
    have h2 : Fintype.card (Fin m) ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (hc a).trans (hc b).symm
    simp at h2; omega
  set x : EuclideanPoint m := standardBasisVector j
  have hx : x ≠ 0 := fun h0 => by
    have := congrFun h0 j; simp [x, standardBasisVector] at this
  have hr : euclideanNorm x = 1 := euclideanNorm_standardBasisVector j
  have hxi : x i = 0 := by simp [x, standardBasisVector, Ne.symm hj]
  have h1 := h x hx
  rw [neg_mul_example1W i x hx, hr, hxi] at h1
  simp only [div_one, zero_mul, zero_smul, Finset.sum_const_zero, sub_zero] at h1
  have hsum : ∑ k ∈ Finset.univ.erase i, x k • 𝐞 k = 𝐞 j := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [x, standardBasisVector, Ne.symm hk])
      (fun hj' => absurd (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩) hj')]
    simp [x, standardBasisVector]
  rw [hsum] at h1
  have hm1 : (1 / ((m : ℝ) - 1)) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    exact one_div_ne_zero (by linarith)
  have h2 : (1 / ((m : ℝ) - 1)) • 𝐞 j = 0 := by
    rw [smul_sub] at h1
    exact sub_eq_self.1 h1.symm
  exact generator_ne_zero j ((smul_eq_zero.1 h2).resolve_left hm1)

/-- **[BDeS04, Example 1], p. 12**: the potential of Theorem 3 with `c = 0`, `C = 0` for `u = xᵢ`,
`h = r^{2−m}∫₀ʳ ρ^{m−3}ρωᵢ dρ = xᵢ/(m − 1)`. -/
theorem sphericalConjugatePotential_coord (hm : 2 ≤ m) (x : EuclideanPoint m) :
    sphericalConjugatePotential (fun y => y i) (fun _ => 0) 0 x = x i / ((m : ℝ) - 1) := by
  by_cases hx : x = 0
  · subst hx; simp [sphericalConjugatePotential]
  rw [sphericalConjugatePotential_homogeneous (k := 1) (by omega) (fun y t _ => by simp) hx]
  push_cast; ring_nf

/-- **[BDeS04, Example 1], p. 12**: `w = −Γ[h] = (x eᵢ + xᵢ)/(m − 1)`. -/
theorem neg_smoothAngular_sphericalConjugatePotential_coord (hm : 2 ≤ m) (x : EuclideanPoint m) :
    -smoothAngular (fun y => 𝔞 (sphericalConjugatePotential (fun y => y i) (fun _ => 0) 0 y)) x =
      example1W i x := by
  have hf : (fun y => 𝔞 (sphericalConjugatePotential (fun y => y i) (fun _ => 0) 0 y)) =
      fun y => (((m : ℝ) - 1)⁻¹ • coordLinear i) y := by
    funext y
    rw [sphericalConjugatePotential_coord i hm, LinearMap.smul_apply, coordLinear_apply,
      div_eq_inv_mul, map_mul, ← Algebra.smul_def]
  rw [hf, smoothAngular_linearMap]
  simp only [LinearMap.smul_apply, mul_smul_comm, ← Finset.smul_sum, example1W_apply,
    coordLinear_apply]
  rw [sum_generator_mul_algebraMap_single, smul_add]
  abel

/-! ### The second function `g = xᵢ + xⱼeⱼeᵢ` -/

variable (j : Fin m)

/-- The linear function `w̃ = xⱼ eⱼeᵢ`. -/
private def example1Wt : EuclideanPoint m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
  (LinearMap.proj j : EuclideanPoint m →ₗ[ℝ] ℝ).smulRight (𝐞 j * 𝐞 i)

private theorem example1Wt_apply (x : EuclideanPoint m) : example1Wt i j x = x j • (𝐞 j * 𝐞 i) := rfl

private theorem sum_generator_mul_example1Wt : ∑ k, 𝐞 k * example1Wt i j (standardBasisVector k) = -𝐞 i := by
  simp only [example1Wt_apply, mul_smul_comm]
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [standardBasisVector, Ne.symm hk]) (by simp)]
  have h1 : standardBasisVector (n := m) j j = 1 := by simp [standardBasisVector]
  rw [h1, one_smul, ← mul_assoc, gen_mul_gen_self, neg_one_mul]

/-- `∑_{k≠i} = xⱼeⱼeᵢ + ∑_{k≠i,j}`. -/
private theorem sum_erase_erase (hij : j ≠ i) (x : EuclideanPoint m) :
    ∑ k ∈ Finset.univ.erase i, x k • (𝐞 k * 𝐞 i) =
      x j • (𝐞 j * 𝐞 i) + ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) :=
  (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hij, Finset.mem_univ j⟩)).symm

theorem smoothEuler_example1Wt (x : EuclideanPoint m) :
    smoothEuler (fun y => y j • (𝐞 j * 𝐞 i)) x = x j • (𝐞 j * 𝐞 i) :=
  smoothEuler_linearMap (example1Wt i j) x

/-- `Γ[w̃] = −xᵢ + ∑_{k≠i,j} xₖeₖeᵢ`. -/
theorem smoothAngular_example1Wt (hij : j ≠ i) (x : EuclideanPoint m) :
    smoothAngular (fun y => y j • (𝐞 j * 𝐞 i)) x =
      -𝔞 (x i) + ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) := by
  have h := smoothAngular_linearMap (example1Wt i j) x
  rw [sum_generator_mul_example1Wt, example1Wt_apply] at h
  rw [show (fun y => y j • (𝐞 j * 𝐞 i)) = fun y => example1Wt i j y from rfl, h]
  have := sum_erase_erase i j hij x
  rw [sum_erase_smul_generator_mul] at this
  rw [mul_neg, neg_neg]
  rw [eq_sub_of_add_eq' this.symm]
  abel

/-- `g = xᵢ + xⱼeⱼeᵢ` is monogenic. -/
theorem smoothDirac_coord_add_example1Wt (x : EuclideanPoint m) :
    smoothDirac (fun y => 𝔞 (y i) + y j • (𝐞 j * 𝐞 i)) x = 0 := by
  have := smoothDirac_linearMap (coordLinear i + example1Wt i j) x
  simp only [LinearMap.add_apply, mul_add, Finset.sum_add_distrib, sum_generator_mul_coordLinear,
    sum_generator_mul_example1Wt, add_neg_cancel] at this
  exact this

private theorem smoothEuler_example1W_sub (x : EuclideanPoint m) :
    smoothEuler (fun y => example1W i y - y j • (𝐞 j * 𝐞 i)) x =
      example1W i x - x j • (𝐞 j * 𝐞 i) :=
  smoothEuler_linearMap (example1W i - example1Wt i j) x

/-- `w − w̃ = (1/(m − 1))[−(m − 2)xⱼeⱼ + ∑_{k≠i,j} xₖeₖ]eᵢ`. -/
private theorem example1W_sub_eq (hm : 2 ≤ m) (hij : j ≠ i) (x : EuclideanPoint m) :
    example1W i x - x j • (𝐞 j * 𝐞 i) = ((m : ℝ) - 1)⁻¹ • (-((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) +
      ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i)) := by
  have h : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [example1W_eq_sum, sum_erase_erase i j hij]
  set a := x j • (𝐞 j * 𝐞 i)
  set S := ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i)
  calc ((m : ℝ) - 1)⁻¹ • (a + S) - a = ((m : ℝ) - 1)⁻¹ • (a + S) - (((m : ℝ) - 1)⁻¹ * ((m : ℝ) - 1)) • a := by
        rw [inv_mul_cancel₀ h, one_smul]
    _ = _ := by module

/-- **(8) on Example 1**: `E[u] + (Γ − m + 2)[w̃] = [−(m − 2)xⱼeⱼ + ∑_{k≠i,j} xₖeₖ]eᵢ = (E + m − 2)[w − w̃]`. -/
theorem example1_eight (hm : 2 ≤ m) (hij : j ≠ i) (x : EuclideanPoint m) :
    smoothEuler (fun y => 𝔞 (y i)) x +
        (smoothAngular (fun y => y j • (𝐞 j * 𝐞 i)) x - ((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i))) =
      -((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) + ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) ∧
    -((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) + ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) =
      smoothEuler (fun y => example1W i y - y j • (𝐞 j * 𝐞 i)) x +
        ((m : ℝ) - 2) • (example1W i x - x j • (𝐞 j * 𝐞 i)) := by
  have h : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine ⟨?_, ?_⟩
  · rw [smoothEuler_coord, smoothAngular_example1Wt i j hij]; module
  · rw [smoothEuler_example1W_sub, example1W_sub_eq i j hm hij]
    set B := -((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) +
      ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i)
    symm
    calc ((m : ℝ) - 1)⁻¹ • B + ((m : ℝ) - 2) • ((m : ℝ) - 1)⁻¹ • B =
        (((m : ℝ) - 1) * ((m : ℝ) - 1)⁻¹) • B := by module
      _ = B := by rw [mul_inv_cancel₀ h, one_smul]

/-- **(9) on Example 1**: `Γ[u] + (E + m − 2)[w̃] = [(m − 2)xⱼeⱼ − ∑_{k≠i,j} xₖeₖ]eᵢ = −(E + m − 2)[w − w̃]`. -/
theorem example1_nine (hm : 2 ≤ m) (hij : j ≠ i) (x : EuclideanPoint m) :
    smoothAngular (fun y => 𝔞 (y i)) x +
        (smoothEuler (fun y => y j • (𝐞 j * 𝐞 i)) x + ((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i))) =
      ((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) - ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) ∧
    ((m : ℝ) - 2) • (x j • (𝐞 j * 𝐞 i)) - ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) =
      -(smoothEuler (fun y => example1W i y - y j • (𝐞 j * 𝐞 i)) x +
        ((m : ℝ) - 2) • (example1W i x - x j • (𝐞 j * 𝐞 i))) := by
  refine ⟨?_, ?_⟩
  · have := sum_erase_erase i j hij x
    rw [sum_erase_smul_generator_mul] at this
    rw [smoothAngular_coord, smoothEuler_example1Wt,
      show -(ιₘ x * 𝐞 i) - 𝔞 (x i) = -(ιₘ x * 𝐞 i + 𝔞 (x i)) by abel, this]
    module
  · rw [← (example1_eight i j hm hij x).2]; module

/-- **Example 1**: `Γ[w − w̃] = ((m − 2)/(m − 1))xⱼeⱼeᵢ − (1/(m − 1))∑_{k≠i,j} xₖeₖeᵢ = −E[w − w̃]`. -/
theorem example1_gamma_sub (hm : 2 ≤ m) (hij : j ≠ i) (x : EuclideanPoint m) :
    smoothAngular (fun y => example1W i y - y j • (𝐞 j * 𝐞 i)) x =
      (((m : ℝ) - 2) / ((m : ℝ) - 1)) • (x j • (𝐞 j * 𝐞 i)) -
        (1 / ((m : ℝ) - 1)) • ∑ k ∈ (Finset.univ.erase i).erase j, x k • (𝐞 k * 𝐞 i) ∧
    smoothAngular (fun y => example1W i y - y j • (𝐞 j * 𝐞 i)) x =
      -smoothEuler (fun y => example1W i y - y j • (𝐞 j * 𝐞 i)) x := by
  have hΓ : smoothAngular (fun y => example1W i y - y j • (𝐞 j * 𝐞 i)) x =
      -(example1W i x - x j • (𝐞 j * 𝐞 i)) := by
    have h := smoothAngular_linearMap (example1W i - example1Wt i j) x
    simp only [LinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib] at h
    rw [sum_generator_mul_example1W i hm, sum_generator_mul_example1Wt] at h
    simp only [sub_self, neg_zero, zero_sub, example1Wt_apply] at h
    exact h
  refine ⟨?_, ?_⟩
  · rw [hΓ, example1W_sub_eq i j hm hij]
    have h : ((m : ℝ) - 1) ≠ 0 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    match_scalars <;> field_simp
  · rw [hΓ, smoothEuler_example1W_sub]

end Example1b

/-! ## [BDeS04, Example 2]: `u = xᵢ/rᵐ` -/

section Example2

variable (i : Fin m)

/-- **[BDeS04, Example 2], p. 13**: the potential with `c = +∞`, `C = 0`:
`h = r^{2−m}∫_{+∞}^r ρ^{m−3} u(ρω) dρ = −xᵢ/rᵐ`. -/
theorem example2_potential {x : EuclideanPoint m} (hx : x ≠ 0) :
    euclideanNorm x ^ (2 - (m : ℤ)) * -∫ ρ in Ioi (euclideanNorm x), ρ ^ ((m : ℤ) - 3) *
      (((ρ / euclideanNorm x) • x) i / euclideanNorm ((ρ / euclideanNorm x) • x) ^ m) =
      -(x i / euclideanNorm x ^ m) := by
  have hr : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  set r := euclideanNorm x
  have hint : ∀ ρ ∈ Ioi r, ρ ^ ((m : ℤ) - 3) *
      (((ρ / r) • x) i / euclideanNorm ((ρ / r) • x) ^ m) = x i / r * ρ ^ ((-2 : ℤ) : ℝ) := by
    intro ρ hρ
    have hρ0 : 0 < ρ := hr.trans hρ
    rw [euclideanNorm_smul, abs_of_pos (div_pos hρ0 hr), div_mul_cancel₀ _ hr.ne', Pi.smul_apply,
      smul_eq_mul, Real.rpow_intCast]
    have h3 : ρ ^ ((m : ℤ) - 3) = ρ ^ (-2 : ℤ) * ρ ^ m / ρ := by
      rw [← zpow_natCast, ← zpow_add₀ hρ0.ne', eq_div_iff hρ0.ne', ← zpow_add_one₀ hρ0.ne']
      congr 1; ring
    rw [h3]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hint, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hr]
  have h1 : r ^ (2 - (m : ℤ)) = r ^ 2 / r ^ m := by
    rw [zpow_sub₀ hr.ne', zpow_natCast]; norm_cast
  rw [h1]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp

/-- `Γ[−xᵢ/rᵐ] = (x eᵢ + xᵢ)/rᵐ` at `x ≠ 0`. -/
private theorem smoothAngular_neg_coord_div {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothAngular (fun y => 𝔞 (-(y i / euclideanNorm y ^ m))) x =
      (euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) := by
  have hr : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  set a : ℝ → ℝ := fun t => -(t ^ m)⁻¹ with ha_def
  have ha : DifferentiableAt ℝ a (euclideanNorm x) := by
    rw [ha_def]
    have : (euclideanNorm x) ^ m ≠ 0 := pow_ne_zero _ hr.ne'
    fun_prop (disch := exact this)
  have hφ : DifferentiableAt ℝ (fun y => a (euclideanNorm y)) x :=
    ha.comp x (hasFDerivAt_euclideanNorm hx).differentiableAt
  have hf : (fun y => 𝔞 (-(y i / euclideanNorm y ^ m))) =
      fun y => 𝔞 (a (euclideanNorm y)) * coordLinear i y := by
    funext y
    rw [coordLinear_apply, ← map_mul]
    congr 1
    simp only [a]; ring
  rw [hf, smoothAngular_algebraMap_mul hφ (differentiableAt_cliffordCoordinates_linearMap _ x),
    smoothAngular_algebraMap_comp_euclideanNorm hx ha, zero_mul, add_zero,
    show (fun y => coordLinear i y) = fun y => 𝔞 (y i) from rfl, smoothAngular_coord,
    ← Algebra.smul_def]
  simp only [a, smul_sub, smul_neg, neg_smul]
  rw [neg_neg, smul_add]
  abel

/-- **[BDeS04, Example 2], p. 13**: `w = −Γ[h] = −(1/r^{m−1})(ωeᵢ + ωᵢ) = −(x eᵢ + xᵢ)/rᵐ`. -/
theorem neg_smoothAngular_neg_coord_div {x : EuclideanPoint m} (hx : x ≠ 0) :
    -smoothAngular (fun y => 𝔞 (-(y i / euclideanNorm y ^ m))) x =
      -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) := by
  rw [smoothAngular_neg_coord_div i hx, neg_smul]

/-- **[BDeS04, Example 2], p. 13**, as printed: `w = Γ[h]`; with `w = −(x eᵢ + xᵢ)/rᵐ` it fails
at `x = eⱼ`, `j ≠ i`. -/
theorem not_forall_smoothAngular_neg_coord_div_printed (hm : 2 ≤ m) :
    ¬ ∀ x : EuclideanPoint m, x ≠ 0 →
      smoothAngular (fun y => 𝔞 (-(y i / euclideanNorm y ^ m))) x =
        -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) := by
  intro h
  obtain ⟨j, hj⟩ : ∃ j : Fin m, j ≠ i := by
    by_contra hc
    push Not at hc
    have h2 : Fintype.card (Fin m) ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (hc a).trans (hc b).symm
    simp at h2; omega
  set x : EuclideanPoint m := standardBasisVector j
  have hx : x ≠ 0 := fun h0 => by
    have := congrFun h0 j; simp [x, standardBasisVector] at this
  have h1 := h x hx
  rw [smoothAngular_neg_coord_div i hx, ← sub_eq_zero, neg_smul, sub_neg_eq_add, ← two_smul ℝ,
    smul_smul] at h1
  have hr : euclideanNorm x = 1 := euclideanNorm_standardBasisVector j
  have hxi : x i = 0 := by simp [x, standardBasisVector, Ne.symm hj]
  rw [hr, hxi, map_zero, add_zero, one_pow, inv_one, mul_one] at h1
  have h2 : 𝐞 j * 𝐞 i = 0 := by
    have := (smul_eq_zero.1 h1).resolve_left (by norm_num)
    exact this
  apply generator_ne_zero i
  have := congrArg (fun z => 𝐞 j * z) h2
  simp only [← mul_assoc, gen_mul_gen_self, mul_zero, neg_one_mul, neg_eq_zero] at this
  exact this

/-- **[BDeS04, Example 2], p. 13**: `v = −ω w = (1/r^{m−1})[(ωᵢ² − 1)eᵢ + ∑_{k≠i} ωᵢωₖeₖ]`. -/
theorem example2_tangential {x : EuclideanPoint m} (hx : x ≠ 0) :
    -(ιₘ ((euclideanNorm x)⁻¹ • x) * (-(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)))) =
      (euclideanNorm x ^ (m - 1))⁻¹ • (((x i / euclideanNorm x) ^ 2 - 1) • 𝐞 i +
        ∑ k ∈ Finset.univ.erase i, (x i / euclideanNorm x * (x k / euclideanNorm x)) • 𝐞 k) := by
  have hr : euclideanNorm x ≠ 0 := (euclideanNorm_pos_of_ne_zero hx).ne'
  set r := euclideanNorm x
  have h1 : (x i / r ^ 2) • ιₘ x = (x i / r * (x i / r)) • 𝐞 i +
      ∑ k ∈ Finset.univ.erase i, (x i / r * (x k / r)) • 𝐞 k := by
    rw [ι_eq_sum_smul_generator x, Finset.smul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [smul_smul]
    congr 1
    · congr 1; ring
    · exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have hsum : ∑ k ∈ Finset.univ.erase i, (x i / r * (x k / r)) • 𝐞 k =
      (x i / r ^ 2) • ιₘ x - (x i / r * (x i / r)) • 𝐞 i := by
    rw [h1]; abel
  have hxx : ιₘ x * ιₘ x = (-r ^ 2) • (1 : EuclideanCliffordAlgebra m) := by
    rw [ι_mul_ι_self, ← sq_euclideanNorm]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact absurd (Subsingleton.elim x 0) hx
  have hpow : r ^ m = r ^ (m - 1) * r := by rw [← pow_succ, Nat.sub_add_cancel hm]
  rw [hsum, map_smul, smul_mul_smul_comm, mul_add, ← mul_assoc, hxx,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, hpow]
  match_scalars <;> field_simp
  ring

/-- **[BDeS04, Example 2], p. 13**: `f = u + w = −(1/r^{m−1})(∑ ωₖeₖ)eᵢ = (x̄/rᵐ)eᵢ`. -/
theorem example2_f (x : EuclideanPoint m) :
    𝔞 (x i / euclideanNorm x ^ m) + -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i + 𝔞 (x i)) =
      -(euclideanNorm x ^ m)⁻¹ • (ιₘ x * 𝐞 i) := by
  rw [div_eq_inv_mul, map_mul, ← Algebra.smul_def]
  module

/-- **[BDeS04, Example 2], p. 13**: `f = u + w` is monogenic in `ℝᵐ ∖ {0}`. -/
theorem smoothDirac_example2 {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac (fun y => 𝔞 (y i / euclideanNorm y ^ m) +
      -(euclideanNorm y ^ m)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i))) x = 0 := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; exact absurd (Subsingleton.elim x 0) hx
  have hK : ∀ y : EuclideanPoint m, (euclideanNorm y ^ m)⁻¹ • ιₘ y = cauchyKernel m y := by
    intro y
    rw [cauchyKernel_eq_rpow_smul_ι]
    congr 1
    have h0 : 0 ≤ euclideanNormSq y := Finset.sum_nonneg fun i _ => sq_nonneg (y i)
    rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0, neg_div,
      Real.rpow_neg h0]
    ring_nf
  have hf : (fun y => 𝔞 (y i / euclideanNorm y ^ m) +
      -(euclideanNorm y ^ m)⁻¹ • (ιₘ y * 𝐞 i + 𝔞 (y i))) = fun y => cauchyKernel m y * -𝐞 i := by
    funext y
    rw [example2_f, ← hK, smul_mul_assoc, mul_neg, smul_neg, neg_smul]
  rw [hf, smoothDirac_mul_const_apply ((cliffordSmoothAt_cauchyKernel hx).differentiableAt (by simp)),
    smoothDirac_cauchyKernel hx, zero_mul]

end Example2

/-! ## [BDeS04, Example 4]: the Poisson kernel -/

section Example4

open unitInterval

variable {Ω : Set (EuclideanPoint m)}

/-- **The radial average** `H(x) = ∫₀¹ s^{m−3} P(sx) ds` of a real function on a set star-shaped
with respect to `0` has the derivative `H'(x) = ∫₀¹ s^{m−2} P'(sx) ds`, `m ≥ 3`. -/
theorem hasFDerivAt_radialScalarAverage (hm : 3 ≤ m) (hΩ : IsOpen Ω)
    (hstar : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ Ω) {P : EuclideanPoint m → ℝ}
    (hP : ContDiffOn ℝ ∞ P Ω) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    HasFDerivAt (fun x => ∫ u : I, (u : ℝ) ^ (m - 3) * P ((u : ℝ) • x))
      (∫ u : I, (u : ℝ) ^ (m - 2) • fderiv ℝ P ((u : ℝ) • x)) x := by
  have hdP : ContinuousOn (fderiv ℝ P) Ω := hP.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hd : ∀ z ∈ Ω, HasFDerivAt P (fderiv ℝ P z) z := fun z hz =>
    ((hP.contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have hF : ∀ x ∈ Ω, Continuous fun u : I => (u : ℝ) ^ (m - 3) * P ((u : ℝ) • x) := fun x hx =>
    continuous_unitInterval_pow_smul_comp hstar hP.continuousOn (m - 3) hx
  have hcomp : Continuous fun q : EuclideanPoint m × I => ((q.2 : ℝ)) • q.1 := by fun_prop
  have hF' : ContinuousOn (fun q : EuclideanPoint m × I =>
      ((q.2 : ℝ)) ^ (m - 2) • fderiv ℝ P (((q.2 : ℝ)) • q.1)) (Ω ×ˢ univ) :=
    ((continuous_subtype_val.comp continuous_snd).pow (m - 2)).continuousOn.smul
      (hdP.comp hcomp.continuousOn fun q hq => hstar q.1 hq.1 q.2 q.2.2)
  have hD : ∀ y ∈ Ω, ∀ u : I, HasFDerivAt (fun x => (u : ℝ) ^ (m - 3) * P ((u : ℝ) • x))
      ((u : ℝ) ^ (m - 2) • fderiv ℝ P ((u : ℝ) • y)) y := by
    intro y hy u
    have h1 := ((hd _ (hstar y hy u u.2)).comp y ((hasFDerivAt_id y).const_smul (u : ℝ))).const_mul
      ((u : ℝ) ^ (m - 3))
    refine h1.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
    rw [show m - 2 = m - 3 + 1 by omega, pow_succ]
    ring
  exact hasFDerivAt_integral_of_continuousOn (μ := (volume : Measure I))
    (F := fun x (u : I) => (u : ℝ) ^ (m - 3) * P ((u : ℝ) • x))
    (F' := fun x (u : I) => (u : ℝ) ^ (m - 2) • fderiv ℝ P ((u : ℝ) • x)) hΩ hF hF' hD hx

/-- `∇H(x) = ∫₀¹ s^{m−2} ∇P(sx) ds`, the radial average of `∇P` (`radialConjugateField`). -/
theorem coordGradient_radialScalarAverage (hm : 3 ≤ m) (hΩ : IsOpen Ω)
    (hstar : ∀ x ∈ Ω, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ Ω) {P : EuclideanPoint m → ℝ}
    (hP : ContDiffOn ℝ ∞ P Ω) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    coordGradient (fun x => ∫ s in (0 : ℝ)..1, s ^ (m - 3) * P (s • x)) x =
      radialConjugateField m (coordGradient P) x := by
  have hrep : (fun x => ∫ s in (0 : ℝ)..1, s ^ (m - 3) * P (s • x)) =
      fun x => ∫ u : I, (u : ℝ) ^ (m - 3) * P ((u : ℝ) • x) :=
    funext fun x => intervalIntegral_zero_one_eq_integral_unitInterval _
  have hdP : ContinuousOn (fderiv ℝ P) Ω := hP.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hc1 : Continuous fun u : I => (u : ℝ) ^ (m - 2) • fderiv ℝ P ((u : ℝ) • x) :=
    continuous_unitInterval_pow_smul_comp hstar hdP (m - 2) hx
  have hint1 : Integrable fun u : I => (u : ℝ) ^ (m - 2) • fderiv ℝ P ((u : ℝ) • x) :=
    hc1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable fun u : I => (u : ℝ) ^ (m - 2) • coordGradient P ((u : ℝ) • x) :=
    (continuous_unitInterval_pow_smul_comp hstar (contDiffOn_coordGradient hΩ hP).continuousOn
      _ hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  funext k
  rw [coordGradient, hrep, (hasFDerivAt_radialScalarAverage hm hΩ hstar hP hx).fderiv,
    radialConjugateField, intervalIntegral_zero_one_eq_integral_unitInterval,
    ContinuousLinearMap.integral_apply hint1]
  have := (ContinuousLinearMap.proj k : EuclideanPoint m →L[ℝ] ℝ).integral_comp_comm hint2
  simp only [ContinuousLinearMap.proj_apply] at this
  rw [← this]
  exact integral_congr_ae (Eventually.of_forall fun u => by
    simp [coordGradient, smul_eq_mul])

/-- **The potential of Theorem 3 with `c = 0`, `C = 0`** is the radial average:
`r^{2−m}∫₀ʳ ρ^{m−3}P(ρω) dρ = ∫₀¹ s^{m−3}P(sx) ds`, `x ≠ 0`, `m ≥ 3`. -/
theorem sphericalConjugatePotential_eq_radialScalarAverage (hm : 3 ≤ m) (P : EuclideanPoint m → ℝ)
    {x : EuclideanPoint m} (hx : x ≠ 0) :
    sphericalConjugatePotential P (fun _ => 0) 0 x = ∫ s in (0 : ℝ)..1, s ^ (m - 3) * P (s • x) := by
  have hr : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  set r := euclideanNorm x
  have hz : ((m : ℤ) - 3) = ((m - 3 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hm]; ring
  set f : ℝ → ℝ := fun ρ => ρ ^ ((m : ℤ) - 3) * P ((ρ / r) • x) with hfdef
  set H := ∫ s in (0 : ℝ)..1, s ^ (m - 3) * P (s • x)
  have hf : ∀ s, f (r * s) = r ^ (m - 3) * (s ^ (m - 3) * P (s • x)) := by
    intro s
    simp only [hfdef]
    rw [mul_div_cancel_left₀ _ hr.ne', mul_zpow, hz, zpow_natCast, zpow_natCast]
    ring
  have hint : ∫ ρ in (0 : ℝ)..r, f ρ = r ^ (m - 3 + 1) * H := by
    have h := intervalIntegral.integral_comp_mul_left f hr.ne' (a := 0) (b := 1)
    simp only [mul_zero, mul_one] at h
    rw [show (∫ s in (0 : ℝ)..1, f (r * s)) = r ^ (m - 3) * H by
      simp_rw [hf]; rw [intervalIntegral.integral_const_mul]] at h
    rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hr.ne'] at h
    rw [← h, pow_succ]
    ring
  rw [sphericalConjugatePotential, add_zero]
  change r ^ (2 - (m : ℤ)) * ∫ ρ in (0 : ℝ)..r, f ρ = H
  rw [hint, ← mul_assoc]
  have h1 : r ^ (2 - (m : ℤ)) * r ^ (m - 3 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hr.ne']
    convert zpow_zero r using 2
    push_cast [Nat.cast_sub hm]; ring
  rw [h1, one_mul]

/-- **[BDeS04, Example 4], p. 15**: with `c = 0`, `C = 0`, the potential of the Poisson kernel
`P(x, η) = (1 − |x|²)/|x − η|ᵐ` gives `Q = −Γ[h]`, [BVA93]'s conjugate Poisson kernel,
`0 < |x| < 1`, `|η| = 1`, `m ≥ 3`. -/
theorem neg_smoothAngular_sphericalConjugatePotential_poisson (hm : 3 ≤ m) {η : EuclideanPoint m}
    (hη : euclideanNormSq η = 1) {x : EuclideanPoint m} (hx0 : x ≠ 0) (hx : euclideanNormSq x < 1) :
    -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential
      (fun z => (1 - euclideanNormSq z) / euclideanNorm (z - η) ^ m) (fun _ => 0) 0 z)) x =
      ballConjPoisson x η := by
  set P : EuclideanPoint m → ℝ := fun z => (1 - euclideanNormSq z) / euclideanNorm (z - η) ^ m
  set B : Set (EuclideanPoint m) := {x | euclideanNormSq x < 1}
  have hB : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have hstar : ∀ x ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ B := fun x hx s hs => smul_mem_unitBall hx hs
  have hP : ContDiffOn ℝ ∞ P B := contDiffOn_poisson hη
  set H : EuclideanPoint m → ℝ := fun x => ∫ s in (0 : ℝ)..1, s ^ (m - 3) * P (s • x)
  have hev : (fun z => 𝔞 (sphericalConjugatePotential P (fun _ => 0) 0 z)) =ᶠ[𝓝 x]
      fun z => 𝔞 (H z) := by
    filter_upwards [isOpen_ne.mem_nhds hx0] with z hz
    rw [sphericalConjugatePotential_eq_radialScalarAverage hm P hz]
  have hHd : DifferentiableAt ℝ H x := by
    have h := hasFDerivAt_radialScalarAverage hm hB hstar hP hx
    have hrep : H = fun x => ∫ u : unitInterval, (u : ℝ) ^ (m - 3) * P ((u : ℝ) • x) :=
      funext fun x => intervalIntegral_zero_one_eq_integral_unitInterval _
    rw [hrep]; exact h.differentiableAt
  rw [smoothAngular_congr_of_eventuallyEq hev, neg_smoothAngular_algebraMap_comp_eq hHd,
    coordGradient_radialScalarAverage hm hB hstar hP hx, cliffordOuter_radialConjugateField_poisson hη hx]

/-- **[BDeS04, Example 4], p. 15**: `Q = −Γ[h] = −(1/r^{m−2})∫₀ʳ ρ^{m−3}Γ[P(ρω, η)] dρ`,
`0 < |x| < 1`, `|η| = 1`, the integral of the `ℝ_{0,m}`-valued integrand taken in the coordinates
`𝔈`. -/
theorem ballConjPoisson_eq_integral_smoothAngular (hm : 3 ≤ m) {η : EuclideanPoint m}
    (hη : euclideanNormSq η = 1) {x : EuclideanPoint m} (hx0 : x ≠ 0) (hx : euclideanNormSq x < 1) :
    𝔈 (ballConjPoisson x η) = -(euclideanNorm x ^ (2 - (m : ℤ))) • ∫ ρ in (0 : ℝ)..euclideanNorm x,
      ρ ^ ((m : ℤ) - 3) • 𝔈 (smoothAngular
        (fun z => 𝔞 ((1 - euclideanNormSq z) / euclideanNorm (z - η) ^ m))
        ((ρ / euclideanNorm x) • x)) := by
  have hr : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx0
  set r := euclideanNorm x
  set O := cliffordOuter (ιₘ x) (ιₘ η)
  set g : ℝ → ℝ := fun ρ => -(ρ ^ ((m : ℤ) - 3) * ((m : ℝ) *
    (1 - euclideanNormSq ((ρ / r) • x)) / euclideanNorm (η - (ρ / r) • x) ^ (m + 2)) * (ρ / r))
    with hgdef
  have hpt : ∀ ρ ∈ Set.uIcc (0 : ℝ) r, ρ ^ ((m : ℤ) - 3) • 𝔈 (smoothAngular
      (fun z => 𝔞 ((1 - euclideanNormSq z) / euclideanNorm (z - η) ^ m)) ((ρ / r) • x)) =
      g ρ • 𝔈 O := by
    intro ρ hρ
    rw [Set.uIcc_of_le hr.le] at hρ
    have hne : (ρ / r) • x ≠ η := fun h => by
      have h1 : euclideanNormSq ((ρ / r) • x) < 1 := smul_mem_unitBall hx
        ⟨div_nonneg hρ.1 hr.le, (div_le_one hr).2 hρ.2⟩
      rw [h, hη] at h1; exact lt_irrefl _ h1
    rw [smoothAngular_poisson hη hne, show ιₘ ((ρ / r) • x) = (ρ / r) • ιₘ x from map_smul _ _ _,
      LinearMap.map_smul₂, map_smul, map_smul, smul_smul, smul_smul]
    congr 1
    simp only [hgdef]
    ring
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_smul_const, smul_smul,
    ballConjPoisson, map_smul]
  congr 1
  -- the substitution `ρ = rs`
  have hsub := intervalIntegral.integral_comp_mul_left g hr.ne' (a := 0) (b := 1)
  simp only [mul_zero, mul_one] at hsub
  rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hr.ne'] at hsub
  rw [← hsub]
  have hz : ((m : ℤ) - 3) = ((m - 3 : ℕ) : ℤ) := by push_cast [Nat.cast_sub hm]; ring
  have hg : ∀ s, g (r * s) = -(r ^ (m - 3) * ((1 - euclideanNormSq x * s ^ 2) /
      euclideanNorm (s • x - η) ^ (m + 2) * s ^ (m - 2) * (m : ℝ))) := by
    intro s
    simp only [hgdef]
    rw [mul_div_cancel_left₀ _ hr.ne', mul_zpow, hz, zpow_natCast, zpow_natCast, euclideanNormSq_smul,
      euclideanNorm_sub_comm η, show m - 2 = m - 3 + 1 by omega, pow_succ]
    ring
  simp_rw [hg]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_mul_const]
  have h1 : r ^ (2 - (m : ℤ)) * r ^ (m - 3 + 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hr.ne']
    convert zpow_zero r using 2
    push_cast [Nat.cast_sub hm]; ring
  rw [pow_succ] at h1
  linear_combination (-(∫ s in (0 : ℝ)..1, (1 - euclideanNormSq x * s ^ 2) /
    euclideanNorm (s • x - η) ^ (m + 2) * s ^ (m - 2)) * (m : ℝ)) * h1

end Example4

end CliffordAnalysis
