/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.FueterSce

/-!
# Sommen's generalization of the Fueter–Sce theorem

Sommen's theorem [Som00, Theorem 1, p. 900] on polynomials: for odd `n = 2m + 1` and `Pₖ` an
inner spherical monogenic of degree `k` — a homogeneous monogenic polynomial in the `n` spatial
variables —

`(∂₀ + D) Δ_{n+1}^{k+m} [(x₀ + x)ʲ Pₖ] = 0`,

that is, `Δ_{n+1}^{k+(n−1)/2}` maps `(x₀ + x)ʲ Pₖ` to a monogenic polynomial
(`ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift`), which is therefore the CK
extension of its own boundary value
(`ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_ckExtension`).  At `k = 0`, `P₀ = 1` it
is the Fueter–Sce theorem of `CK/FueterSce.lean`.

## The argument

It is [Som00, §3, p. 901]: on `g(x₀, r) Pₖ` the Laplacian in `n + 1` variables acts as the axial
Laplacian in `n + 2k + 1`, so Sce's recursion runs as in dimension `n + 2k` and stops after
`k + (n − 1)/2` steps.  Algebraically, the arrays of `CK/FueterSce.lean` carry over to
`x₀ᵃ xᵇ Pₖ` unchanged except for the constants:

* `xᵇ · Pₖ` is the lift of the Clifford polynomial `xᵇ Pₖ`
  (`ckSpatialPosition_pow_mul_boundaryLift`), so `D(x₀ᵃ xᵇ⁺¹ Pₖ) = −κₖ(b+1) x₀ᵃ xᵇ Pₖ` with the degree-`k` constants of
  `polynomialDirac_polynomialPositionPower_succ`, and `∂₀` does not see `Pₖ`.
* `κₖ(t)` in dimension `n` is `κ₀(t)` in dimension `n + 2k`
  (`positionPowerDiracConstant_eq_add_two_mul`).  So an axial sum times `Pₖ` is handled by the
  arrays of dimension `n + 2k = 2(m + k) + 1` (`ckDirac_ckAxialSum_mul_boundaryLift`,
  `ckLaplacian_iterate_ckAxialSum_mul_boundaryLift`), and the recursion
  `sceLaplacian_iterate_sceSeed_self` at `m + k` finishes the proof.

## The closed form

For `m + k ≥ 1` and `j = s + 2(m + k)`,

`Δ^{m+k}[(x₀ + x)^{s+2(m+k)} Pₖ] = c(m + k, s) · CK(xˢ Pₖ)`

with the constant `fueterSceConstant` of `CK/FueterSce.lean`
(`ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension`), in Gegenbauer form
with `μ = (n − 1)/2 + k` (`…_eq_smul_ckGegenbauerExtension`).  In particular the polynomial is
nonzero whenever `Pₖ` is (`ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_ne_zero`): the
statement is never vacuous.  [Som00] proves monogenicity only; the closed form is this library's.

## Scope

Odd `n`, the power functions `zʲ`, polynomials; by linearity every polynomial intrinsic function.
[Som00, p. 900] expects the result for even `n` as well; for even `n` no finite power of `Δ` is
available, and the statement is not formalized.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### The monomials `x₀ᵃ xᵇ Pₖ` -/

/-- `xᵇ · lift P = lift (xᵇ P)`. -/
theorem ckSpatialPosition_pow_mul_boundaryLift (b : ℕ) (P : CliffordPolynomial n) :
    ckSpatialPosition n ^ b * ckBoundaryLift P = ckBoundaryLift (polynomialPositionPower b P) := by
  induction b with
  | zero => rw [pow_zero, one_mul, polynomialPositionPower_zero]
  | succ b ih =>
      rw [pow_succ', mul_assoc, ih, polynomialPositionPower_succ,
        ckBoundaryLift_polynomialPosition]

/-- `∂₀` does not see a lifted factor: `∂₀(F · lift P) = ∂₀F · lift P`. -/
theorem ckTimeDerivative_mul_boundaryLift (F : CKPolynomial n) (P : CliffordPolynomial n) :
    ckTimeDerivative (F * ckBoundaryLift P) = ckTimeDerivative F * ckBoundaryLift P := by
  rw [ckTimeDerivative_mul, ckTimeDerivative_boundaryLift, mul_zero, add_zero]

/-- The degree-`k` constants in dimension `n` are the degree-`0` constants in dimension
`n + 2k`: `κₖ(t) = κ₀(t)` there. -/
theorem positionPowerDiracConstant_eq_add_two_mul (n k t : ℕ) :
    positionPowerDiracConstant n k t = positionPowerDiracConstant (n + 2 * k) 0 t := by
  unfold positionPowerDiracConstant
  split_ifs
  · rfl
  · push_cast
    ring

/-- `D(x₀ᵃ xᵇ⁺¹ Pₖ) = −κₖ(b+1) x₀ᵃ xᵇ Pₖ`. -/
theorem ckSpatialDirac_ckAxialMonomial_succ_mul_boundaryLift {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P) (a t : ℕ) :
    ckSpatialDirac (ckAxialMonomial n a (t + 1) * ckBoundaryLift P) =
      (-positionPowerDiracConstant n k (t + 1)) •
        (ckAxialMonomial n a t * ckBoundaryLift P) := by
  have h : ckSpatialDirac (ckSpatialPosition n ^ (t + 1) * ckBoundaryLift P) =
      (-positionPowerDiracConstant n k (t + 1)) • (ckSpatialPosition n ^ t * ckBoundaryLift P) := by
    rw [ckSpatialPosition_pow_mul_boundaryLift, ckSpatialDirac_boundaryLift,
      polynomialDirac_polynomialPositionPower_succ hP hmono, ckSpatialPosition_pow_mul_boundaryLift,
      map_neg, LinearMap.map_smul_of_tower]
    exact (neg_smul _ _).symm
  rw [ckAxialMonomial, mul_assoc, ckSpatialDirac_timePow_mul, h, mul_smul_comm, ckAxialMonomial,
    mul_assoc]

/-- `D(x₀ᵃ Pₖ) = 0`. -/
theorem ckSpatialDirac_ckAxialMonomial_zero_mul_boundaryLift {P : CliffordPolynomial n}
    (hmono : PolynomialMonogenic P) (a : ℕ) :
    ckSpatialDirac (ckAxialMonomial n a 0 * ckBoundaryLift P) = 0 := by
  rw [ckAxialMonomial, mul_assoc, ckSpatialDirac_timePow_mul,
    ckSpatialPosition_pow_mul_boundaryLift, ckSpatialDirac_boundaryLift,
    polynomialPositionPower_zero, hmono, map_zero, mul_zero]

/-! ### Axial sums times `Pₖ` -/

/-- `∂₀` on an axial sum times `Pₖ`. -/
theorem ckTimeDerivative_ckAxialSum_mul_boundaryLift {N : ℕ} {c : ℕ → ℕ → ℝ}
    (hc : AxialSupported N c) (P : CliffordPolynomial n) :
    ckTimeDerivative (ckAxialSum n N c * ckBoundaryLift P) =
      ckAxialSum n N (axialTimeShift c) * ckBoundaryLift P := by
  rw [ckTimeDerivative_mul_boundaryLift, ckTimeDerivative_ckAxialSum hc]

/-- `D` on an axial sum times `Pₖ`: the shift of dimension `n + 2k`. -/
theorem ckSpatialDirac_ckAxialSum_mul_boundaryLift {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P) {N : ℕ}
    {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckSpatialDirac (ckAxialSum n N c * ckBoundaryLift P) =
      ckAxialSum n N (axialDiracShift (n + 2 * k) c) * ckBoundaryLift P := by
  have hlin : ∀ (r : ℝ) (F : CKPolynomial n), ckSpatialDirac (r • F) = r • ckSpatialDirac F :=
    fun r F => by
      simp only [ckSpatialDirac_eq_sum, Finset.smul_sum, LinearMap.map_smul_of_tower]
      exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _
  have hsum : ∀ (s : Finset ℕ) (F : ℕ → CKPolynomial n),
      ckSpatialDirac (∑ x ∈ s, F x) = ∑ x ∈ s, ckSpatialDirac (F x) := fun s F => by
    classical
    induction s using Finset.induction_on with
    | empty => simp [ckSpatialDirac_zero]
    | insert x s hx ih => rw [Finset.sum_insert hx, ckSpatialDirac_add, ih, Finset.sum_insert hx]
  simp only [ckAxialSum, Finset.sum_mul, smul_mul_assoc, hsum, hlin]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (sum_range_shift N 1
    (fun b => c a b • ckSpatialDirac (ckAxialMonomial n a b * ckBoundaryLift P)) ?_ ?_).symm.trans
    (Finset.sum_congr rfl fun b _ => ?_)
  · intro x hx
    obtain rfl : x = 0 := by omega
    rw [ckSpatialDirac_ckAxialMonomial_zero_mul_boundaryLift hmono, smul_zero]
  · intro x hx
    rw [hc a x (Or.inr hx), zero_smul]
  · rw [ckSpatialDirac_ckAxialMonomial_succ_mul_boundaryLift hP hmono, smul_smul,
      axialDiracShift, positionPowerDiracConstant_eq_add_two_mul]
    ring_nf

/-- `(∂₀ + D)` on an axial sum times `Pₖ`. -/
theorem ckDirac_ckAxialSum_mul_boundaryLift {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P) {N : ℕ}
    {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckDirac (ckAxialSum n N c * ckBoundaryLift P) =
      ckAxialSum n N (axialTimeShift c + axialDiracShift (n + 2 * k) c) * ckBoundaryLift P := by
  rw [ckDirac, ckTimeDerivative_ckAxialSum_mul_boundaryLift hc,
    ckSpatialDirac_ckAxialSum_mul_boundaryLift hP hmono hc, ckAxialSum_add, add_mul]

/-- `(∂₀ − D)` on an axial sum times `Pₖ`. -/
theorem ckConjugateDirac_ckAxialSum_mul_boundaryLift {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P) {N : ℕ}
    {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckConjugateDirac (ckAxialSum n N c * ckBoundaryLift P) =
      ckAxialSum n N (axialTimeShift c + (-1 : ℝ) • axialDiracShift (n + 2 * k) c) *
        ckBoundaryLift P := by
  rw [ckConjugateDirac_eq_add_neg, ckTimeDerivative_ckAxialSum_mul_boundaryLift hc,
    ckSpatialDirac_ckAxialSum_mul_boundaryLift hP hmono hc, ckAxialSum_add, ckAxialSum_smul,
    add_mul, smul_mul_assoc]

/-- `Δ_{n+1}` on an axial sum times `Pₖ`: the axial Laplacian of dimension `n + 2k`. -/
theorem ckLaplacian_ckAxialSum_mul_boundaryLift {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic P) {N : ℕ}
    {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckLaplacian (ckAxialSum n N c * ckBoundaryLift P) =
      ckAxialSum n N (axialTimeShift (axialTimeShift c) +
        (-1 : ℝ) • axialDiracShift (n + 2 * k) (axialDiracShift (n + 2 * k) c)) *
        ckBoundaryLift P := by
  rw [ckLaplacian_eq_time_add_neg_dirac, ckTimeDerivative_ckAxialSum_mul_boundaryLift hc,
    ckTimeDerivative_ckAxialSum_mul_boundaryLift hc.axialTimeShift,
    ckSpatialDirac_ckAxialSum_mul_boundaryLift hP hmono hc,
    ckSpatialDirac_ckAxialSum_mul_boundaryLift hP hmono hc.axialDiracShift, ckAxialSum_add,
    ckAxialSum_smul, add_mul, smul_mul_assoc]

/-- `Δ_{n+1}ʲ` on an even-supported axial sum times `Pₖ`, `n = 2m + 1`: Sce's `L_{m+k}`. -/
theorem ckLaplacian_iterate_ckAxialSum_mul_boundaryLift (m : ℕ) {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c)
    (he : EvenSupported c) (j : ℕ) :
    ckLaplacian^[j] (ckAxialSum (2 * m + 1) N c * ckBoundaryLift P) =
      ckAxialSum (2 * m + 1) N ((sceLaplacian ((m + k : ℕ) : ℝ))^[j] c) * ckBoundaryLift P := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        ckLaplacian_ckAxialSum_mul_boundaryLift hP hmono hc,
        show 2 * m + 1 + 2 * k = 2 * (m + k) + 1 by ring,
        axialLaplacian_eq_sceLaplacian (m + k) he,
        ih (hc.sceLaplacian _) (he.sceLaplacian _)]

/-- `(sceLaplacian ν)ʲ` is linear in scalars. -/
theorem sceLaplacian_iterate_smul (ν : ℝ) (j : ℕ) (r : ℝ) (c : ℕ → ℕ → ℝ) :
    (sceLaplacian ν)^[j] (r • c) = r • (sceLaplacian ν)^[j] c := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, sceLaplacian_smul, Function.iterate_succ_apply']

/-! ### Sommen's theorem -/

/-- `(x₀ + x)ʲ Pₖ` as an axial sum times `Pₖ`, and its image under `∂₀ + D`:
`−2(m + k) · β/Y`, Sce's seed in dimension `n + 2k`. -/
theorem ckDirac_ckPosition_pow_mul_boundaryLift (m : ℕ) {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) (j : ℕ) :
    ckDirac (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P) =
      ckAxialSum (2 * m + 1) (j + 1) ((-2 * ((m + k : ℕ) : ℝ)) • sceSeed j) *
        ckBoundaryLift P := by
  rw [ckPosition_pow_eq_ckAxialSum,
    ckDirac_ckAxialSum_mul_boundaryLift hP hmono (axialSupported_paravectorCoeff j),
    show 2 * m + 1 + 2 * k = 2 * (m + k) + 1 by ring, axialDirac_paravectorCoeff]

/-- **Sommen's theorem on polynomials** [Som00, Theorem 1], for odd `n = 2m + 1` and `Pₖ` a
homogeneous monogenic polynomial of degree `k`: `Δ_{n+1}^{k+(n−1)/2} [(x₀ + x)ʲ Pₖ]` is monogenic
for `∂₀ + D`. -/
theorem ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift (m : ℕ) {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) (j : ℕ) :
    ckDirac (ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P)) = 0 := by
  have hs : AxialSupported (j + 1) ((-2 * ((m + k : ℕ) : ℝ)) • sceSeed j) := fun a b h => by
    simp [axialSupported_sceSeed j a b h]
  have he : EvenSupported ((-2 * ((m + k : ℕ) : ℝ)) • sceSeed j) := fun a b h => by
    simp [evenSupported_sceSeed j a b h]
  rw [ckDirac_ckLaplacian_iterate, ckDirac_ckPosition_pow_mul_boundaryLift m hP hmono,
    ckLaplacian_iterate_ckAxialSum_mul_boundaryLift m hP hmono hs he, add_comm k m,
    sceLaplacian_iterate_smul]
  rcases Nat.eq_zero_or_pos (m + k) with h0 | hpos
  · rw [h0]
    simp [ckAxialSum_zero]
  · rw [sceLaplacian_iterate_sceSeed_self hpos.ne', smul_zero, ckAxialSum_zero, zero_mul]

/-- Sommen's polynomial is the CK extension of its own restriction to `x₀ = 0`. -/
theorem ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_ckExtension (m : ℕ) {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) (j : ℕ) :
    ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P) =
      ckExtension (ckBoundaryEval
        (ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P))) :=
  ckExtension_unique _ _ (ckDirac_ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift m hP hmono j)
    rfl

/-! ### The closed form -/

/-- Boundary values of the monomials: `x₀ᵃ xᵇ Pₖ ↦ xᵇ Pₖ` if `a = 0`, else `0`. -/
theorem ckBoundaryEval_ckAxialMonomial_mul_boundaryLift (a b : ℕ) (P : CliffordPolynomial n) :
    ckBoundaryEval (ckAxialMonomial n a b * ckBoundaryLift P) =
      if a = 0 then polynomialPositionPower b P else 0 := by
  have hev : ckBoundaryScalarEval n (X none ^ a) = (0 : MvPolynomial (Fin n) ℝ) ^ a := by
    change MvPolynomial.aeval (ckBoundaryScalarAssignment n) (X none ^ a) = _
    simp [ckBoundaryScalarAssignment]
  rw [ckAxialMonomial, mul_assoc, ckSpatialPosition_pow_mul_boundaryLift, ckBoundaryEval_mul,
    ckBoundaryEval_boundaryLift, ckBoundaryEval_tmul, hev]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pow_zero, ite_eq_left rfl, CliffordPolynomial.tmul, ← Algebra.TensorProduct.one_def,
      one_mul]
  · rw [zero_pow ha.ne', ite_eq_right ha.ne', CliffordPolynomial.tmul, TensorProduct.tmul_zero,
      zero_mul]

/-- The boundary value of an axial sum times `Pₖ` is its `a = 0` row. -/
theorem ckBoundaryEval_ckAxialSum_mul_boundaryLift (N : ℕ) (c : ℕ → ℕ → ℝ)
    (P : CliffordPolynomial n) :
    ckBoundaryEval (ckAxialSum n N c * ckBoundaryLift P) =
      ∑ b ∈ Finset.range N, c 0 b • polynomialPositionPower b P := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ckAxialSum]
  rw [ckAxialSum, Finset.sum_mul, map_sum, Finset.sum_eq_single 0]
  · rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_assoc, LinearMap.map_smul_of_tower,
      ckBoundaryEval_ckAxialMonomial_mul_boundaryLift, ite_eq_left rfl]
  · intro a _ ha
    rw [Finset.sum_mul, map_sum]
    exact Finset.sum_eq_zero fun b _ => by
      rw [smul_mul_assoc, LinearMap.map_smul_of_tower,
        ckBoundaryEval_ckAxialMonomial_mul_boundaryLift, ite_eq_right ha, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hN) h

/-- The product of Sce's factors, `−2(M+1) ∏_{t<M} (2 − 2(M+1) + 2t) = (−2)^{M+1} (M+1)!`. -/
private theorem sommen_sce_prefactor (M : ℕ) :
    (-2 * ((M + 1 : ℕ) : ℝ)) * ∏ t ∈ Finset.range M, (2 - 2 * ((M + 1 : ℕ) : ℝ) + 2 * t) =
      (-2 : ℝ) ^ (M + 1) * (M + 1).factorial := by
  have h : ∏ t ∈ Finset.range M, (2 - 2 * ((M + 1 : ℕ) : ℝ) + 2 * t) =
      (-2 : ℝ) ^ M * M.factorial := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      show (-2 : ℝ) ^ M = ∏ _i ∈ Finset.range M, (-2 : ℝ) by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h, Nat.factorial_succ, pow_succ]
  push_cast
  ring

/-- **Sommen's polynomial in closed form**: for `n = 2m + 1` and `m + k = M + 1 ≥ 1`,
`Δ^{m+k}[(x₀ + x)^{s + 2(m+k)} Pₖ] = c(m + k, s) · CK(xˢ Pₖ)`. -/
theorem ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension (m : ℕ)
    {k : ℕ} {P : CliffordPolynomial (2 * m + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k) (hmono : PolynomialMonogenic P)
    (hmk : m + k ≠ 0) (s : ℕ) :
    ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ (s + 2 * (m + k)) * ckBoundaryLift P) =
      fueterSceConstant (m + k) s • ckExtension (polynomialPositionPower s P) := by
  obtain ⟨M', hM'⟩ : ∃ M', m + k = M' + 1 := ⟨m + k - 1, by omega⟩
  set M := m + k with hM
  set j := s + 2 * M with hj
  set R : ℝ := (-2 * (M : ℝ)) * ∏ t ∈ Finset.range M', (2 - 2 * (M : ℝ) + 2 * t) with hR
  set E : ℕ → ℕ → ℝ := fun a b =>
    R * ((∏ i ∈ Finset.range M', ((b : ℝ) + 2 + 2 * i)) * sceSeed j a (b + 2 * M')) with hE
  have hEsupp : AxialSupported (j + 1) E := fun a b h => by
    simp only [hE, sceSeed]
    rw [ite_eq_right (fun h' => by omega), mul_zero, mul_zero]
  -- the array of `Δ^{m+k}[(x₀ + x)ʲ Pₖ]`
  have hF : ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P) =
      ckAxialSum (2 * m + 1) (j + 1)
        (axialTimeShift E + (-1 : ℝ) • axialDiracShift (2 * M + 1) E) * ckBoundaryLift P := by
    have hs : AxialSupported (j + 1) ((-2 * (M : ℝ)) • sceSeed j) := fun a b h => by
      simp [axialSupported_sceSeed j a b h]
    have he : EvenSupported ((-2 * (M : ℝ)) • sceSeed j) := fun a b h => by
      simp [evenSupported_sceSeed j a b h]
    have hEeq : (sceLaplacian (M : ℝ))^[M'] ((-2 * (M : ℝ)) • sceSeed j) = E := by
      rw [sceLaplacian_iterate_smul, sceLaplacian_iterate_sceSeed, smul_smul]
      funext a b
      simp only [Pi.smul_apply, smul_eq_mul, sceShift_iterate_apply, hE, hR]
    rw [add_comm k m, ← hM, hM', Function.iterate_succ_apply, ← ckConjugateDirac_ckDirac,
      ← ckConjugateDirac_ckLaplacian_iterate, ckDirac_ckPosition_pow_mul_boundaryLift m hP hmono,
      ← hM, ckLaplacian_iterate_ckAxialSum_mul_boundaryLift m hP hmono hs he, ← hM, hEeq,
      ckConjugateDirac_ckAxialSum_mul_boundaryLift hP hmono hEsupp,
      show 2 * m + 1 + 2 * k = 2 * M + 1 by omega, hM']
  -- its boundary value
  have hA : ∀ b, (axialTimeShift E + (-1 : ℝ) • axialDiracShift (2 * M + 1) E) 0 b =
      if b = s then fueterSceConstant M s else 0 := by
    intro b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axialTimeShift, axialDiracShift, hE,
      sceSeed]
    by_cases hb : b = s
    · subst hb
      rw [ite_eq_left rfl, hM', fueterSceConstant, ← sommen_sce_prefactor, ← hM', ← hR, hM']
      rcases Nat.even_or_odd b with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h1 : 1 + (b + 2 * M') + 1 = j ∧ Even (b + 2 * M') :=
          ⟨by omega, ⟨t + M', by omega⟩⟩
        have h2 : ¬(0 + (b + 1 + 2 * M') + 1 = j ∧ Even (b + 1 + 2 * M')) := fun h =>
          (Nat.not_even_iff_odd.mpr ⟨t + M', by omega⟩) h.2
        rw [ite_eq_left h1, ite_eq_right h2, Finset.prod_range_succ,
          show b / 2 = t by omega, hj, hM']
        subst ht
        rw [Nat.choose_one_right]
        push_cast
        ring_nf
      · have h1 : ¬(1 + (b + 2 * M') + 1 = j ∧ Even (b + 2 * M')) := fun h =>
          (Nat.not_even_iff_odd.mpr ⟨t + M', by omega⟩) h.2
        have h2 : 0 + (b + 1 + 2 * M') + 1 = j ∧ Even (b + 1 + 2 * M') :=
          ⟨by omega, ⟨t + M' + 1, by omega⟩⟩
        have hodd : ¬Even b := Nat.not_even_iff_odd.mpr ⟨t, ht⟩
        rw [ite_eq_right h1, ite_eq_left h2, positionPowerDiracConstant_odd_dim,
          ite_eq_right hodd, Finset.prod_range_succ', show b / 2 = t by omega]
        subst ht
        rw [Nat.choose_zero_right]
        push_cast
        ring_nf
    · have h1 : ¬(1 + (b + 2 * M') + 1 = j ∧ Even (b + 2 * M')) := fun h => hb (by omega)
      have h2 : ¬(0 + (b + 1 + 2 * M') + 1 = j ∧ Even (b + 1 + 2 * M')) := fun h =>
        hb (by omega)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hb]
      ring
  have hbd : ckBoundaryEval
      (ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ j * ckBoundaryLift P)) =
      fueterSceConstant M s • polynomialPositionPower s P := by
    rw [hF, ckBoundaryEval_ckAxialSum_mul_boundaryLift, Finset.sum_eq_single s]
    · rw [hA, ite_eq_left rfl]
    · intro b _ hb
      rw [hA, ite_eq_right hb, zero_smul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_ckExtension m hP hmono, hbd,
    ckExtension_real_smul]

/-- **The closed form in Gegenbauer form** [DSS92, III.2.2]: with `μ = (n − 1)/2 + k`,
`Δ^{m+k}[(x₀ + x)^{s + 2(m+k)} Pₖ] = c(m + k, s) · A₀ˢ (G_s^μ + (2μ/(s + 2μ)) G_{s−1}^{μ+1} x) Pₖ`.
-/
theorem ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckGegenbauerExtension
    (m : ℕ) {k : ℕ} {P : CliffordPolynomial (2 * m + 1)}
    (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k) (hmono : PolynomialMonogenic P)
    (hmk : m + k ≠ 0) (s : ℕ) :
    ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ (s + 2 * (m + k)) * ckBoundaryLift P) =
      fueterSceConstant (m + k) s •
        ckGegenbauerExtension ((((2 * m + 1 : ℕ) : ℝ) - 1) / 2 + k) s P := by
  rw [ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension m hP hmono hmk,
    ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension hP hmono (by omega)]

/-- `c(M, s) ≠ 0`: every factor of the constant is nonzero. -/
theorem fueterSceConstant_ne_zero (M s : ℕ) : fueterSceConstant M s ≠ 0 := by
  unfold fueterSceConstant
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))) ?_
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  positivity

/-- **Non-vacuity**: for `m + k ≥ 1` and `Pₖ ≠ 0`, Sommen's polynomial
`Δ^{m+k}[(x₀ + x)^{2(m+k)} Pₖ]` is nonzero, since its boundary value is `c(m + k, 0) · Pₖ`. -/
theorem ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_ne_zero (m : ℕ) {k : ℕ}
    {P : CliffordPolynomial (2 * m + 1)} (hP : P ∈ homogeneousCliffordSubmodule (2 * m + 1) k)
    (hmono : PolynomialMonogenic P) (hmk : m + k ≠ 0) (hP0 : P ≠ 0) :
    ckLaplacian^[k + m] (ckPosition (2 * m + 1) ^ (2 * (m + k)) * ckBoundaryLift P) ≠ 0 := by
  intro h
  have h0 := ckLaplacian_iterate_ckPosition_pow_mul_boundaryLift_eq_smul_ckExtension m hP hmono
    hmk 0
  rw [zero_add, h, polynomialPositionPower_zero] at h0
  have hb := congrArg ckBoundaryEval h0
  rw [map_zero, ← ckExtension_real_smul, ckBoundaryEval_ckExtension] at hb
  exact hP0 ((smul_eq_zero.mp hb.symm).resolve_left (fueterSceConstant_ne_zero _ _))

end CliffordAnalysis
