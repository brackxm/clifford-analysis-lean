/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.ConjugateDirac
public import CliffordAnalysis.CK.Gegenbauer
public import CliffordAnalysis.CK.HarmonicScalarPart
public import CliffordAnalysis.CK.Symmetrized
public import CliffordAnalysis.CK.Uniqueness
public import CliffordAnalysis.Polynomial.PositionPowerDirac
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Tactic.LinearCombination

/-!
# The Fueter–Sce theorem on polynomials

Sce's form of Fueter's theorem [DDG23, (1.2), p. 2, and Theorems 3.2–3.3, pp. 8–9] for the
holomorphic function `z ↦ zᵏ`: for odd `n = 2m + 1`,

`(∂₀ + D) Δ_{n+1}ᵐ (x₀ + x)ᵏ = 0`,

that is, `Δ_{n+1}^{(n−1)/2}` maps the slice monogenic paravector power `(x₀ + x)ᵏ` to a monogenic
polynomial (`ckDirac_ckLaplacian_iterate_ckPosition_pow`), which is therefore the CK extension
of its own boundary value (`ckLaplacian_iterate_ckPosition_pow_eq_ckExtension`).
`Examples/FueterSce.lean` shows the statement is not vacuous: `Δ(x₀ + x)³ ≠ 0` for `n = 3`.

## The argument

It is Sce's, made algebraic.  Everything happens on the *axial monomials* `x₀ᵃ xᵇ`
(`ckAxialMonomial`), on which the operators act by shifts: `∂₀(x₀ᵃ xᵇ) = a x₀ᵃ⁻¹ xᵇ` and
`D(x₀ᵃ xᵇ⁺¹) = −κ(b+1) x₀ᵃ xᵇ` with the constants `κ` of `Polynomial/PositionPowerDirac.lean` at
`M = 1`, so a polynomial `∑ c(a,b) x₀ᵃ xᵇ` is handled through its coefficient array
(`ckAxialSum`, `ckDirac_ckAxialSum`, `ckLaplacian_ckAxialSum`).

* `(x₀ + x)ᵏ = ∑ C(k,a) x₀ᵃ xᵏ⁻ᵃ`, since `x₀` is central (`ckPosition_pow_eq_ckAxialSum`).
* `κ(b+1) = b + 1` for odd `b` and `b + 1 + 2m` for even `b`.  The `b + 1` parts cancel against
  `∂₀`, exactly as for a holomorphic power, and what is left is
  `D(x₀ + x)ᵏ = −2m · β/Y`, the odd part of `(x₀ + x)ᵏ` divided by `x`
  (`axialDirac_paravectorCoeff`, `sceSeed`).
* On arrays with even powers of `x` only, `Δ_{n+1}` is
  `L_m c(a,b) = (a+2)(a+1) c(a+2,b) − (b+2)(b+1+2m) c(a,b+2)` (`sceLaplacian`), the radial
  Laplacian `∂₀² − ∂_Y² − (2m/Y) ∂_Y` with `Y² = x² = −|x|²`.  Sce's operator `ℓ = (1/Y) ∂_Y`
  (`sceShift`) intertwines `ℓ L_ν = L_{ν+1} ℓ` (`sceShift_sceLaplacian`), and on `β/Y`,
  `L_ν (β/Y) = (2 − 2ν) ℓ (β/Y)` (`sceLaplacian_sceSeed`).  Hence
  `L_mʲ (β/Y) = ∏_{t<j} (2 − 2m + 2t) · ℓʲ (β/Y)`, and the factor `t = m − 1` is zero.
* `D` commutes with `Δ_{n+1}` (`ckDirac_ckLaplacian`), so
  `D Δᵐ (x₀ + x)ᵏ = Δᵐ D (x₀ + x)ᵏ = −2m · L_mᵐ(β/Y) = 0`.

## Scope

## The closed form

For `m ≥ 1` and `k = s + 2m`,

`Δᵐ(x₀ + x)^{s+2m} = c(m, s) · CK(xˢ)`,   `c(m, s) = (−2)ᵐ m! ∏_{i<m} (2⌊s/2⌋ + 2 + 2i)`

(`ckLaplacian_iterate_ckPosition_pow_eq_smul_ckExtension`, `fueterSceConstant`), and hence in the
Gegenbauer form of `CK/Gegenbauer.lean` with `μ = m`
(`ckLaplacian_iterate_ckPosition_pow_eq_smul_ckGegenbauerExtension`).  Writing
`Δᵐ = Δ^{m−1} D̄ D`, the recursion above already computes the array of `Δ^{m−1} D (x₀ + x)ᵏ`,
and `D̄` of it has boundary value `c · xˢ`; the polynomial is then the CK extension of that value.
[DDG23, Theorem 4.2] expresses the same polynomial through the *generalized* CK extension from
the real line; for the powers `x₀ᵏ` that extension is the Appell polynomial `Q_k` of
`Axial/AppellPolynomial.lean`, a multiple of `CK(xᵏ)`.

## Scope

Odd `n`, the power functions `zᵏ`, polynomials.  By linearity this covers every polynomial
intrinsic function.  The analytic statement and the even-dimensional case of Qian (a Fourier
multiplier) are not formalized.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-! ### The paravector and the axial monomials `x₀ᵃ xᵇ` -/

/-- The spatial position vector `x = ∑ᵢ eᵢ xᵢ` as a CK polynomial. -/
def ckSpatialPosition (n : ℕ) : CKPolynomial n :=
  ∑ i, CKPolynomial.tmul (euclideanCliffordGenerator i) (X (some i))

/-- The paravector `x₀ + x` of `CK/HarmonicScalarPart.lean` is `x₀` plus the spatial vector. -/
theorem ckPosition_eq_time_add_spatial (n : ℕ) :
    ckPosition n = CKPolynomial.timeCoordinate + ckSpatialPosition n :=
  rfl

/-- Lifting boundary data commutes with the position operator: `lift (x f) = x · lift f`. -/
theorem ckBoundaryLift_polynomialPosition (f : CliffordPolynomial n) :
    ckBoundaryLift (polynomialPosition f) = ckSpatialPosition n * ckBoundaryLift f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change ckBoundaryLift (polynomialPosition (CliffordPolynomial.tmul a p)) =
        ckSpatialPosition n * ckBoundaryLift (CliffordPolynomial.tmul a p)
      rw [polynomialPosition_tmul, map_sum, ckSpatialPosition, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ckBoundaryLift_tmul, ckBoundaryLift_tmul, CKPolynomial.tmul, CKPolynomial.tmul,
        Algebra.TensorProduct.tmul_mul_tmul, map_mul, rename_X]
  | add f g hf hg =>
      rw [show polynomialPosition (f + g) = polynomialPosition f + polynomialPosition g from
        map_add polynomialPositionLinearMap f g, map_add, map_add, hf, hg, mul_add]

/-- `xᵇ` is the lift of the Clifford polynomial `xᵇ · 1`. -/
theorem ckSpatialPosition_pow_eq_boundaryLift (b : ℕ) :
    ckSpatialPosition n ^ b =
      ckBoundaryLift (polynomialPositionPower b (CliffordPolynomial.ofClifford 1)) := by
  induction b with
  | zero =>
      rw [pow_zero, polynomialPositionPower_zero, CliffordPolynomial.ofClifford,
        ckBoundaryLift_tmul, map_one]
      rfl
  | succ b ih =>
      rw [pow_succ', ih, polynomialPositionPower_succ, ckBoundaryLift_polynomialPosition]

/-- The axial monomial `x₀ᵃ xᵇ`. -/
def ckAxialMonomial (n a b : ℕ) : CKPolynomial n :=
  CKPolynomial.tmul 1 (X none ^ a) * ckSpatialPosition n ^ b

/-- `x₀⁰ x⁰ = 1`. -/
theorem ckAxialMonomial_zero_zero : ckAxialMonomial n 0 0 = 1 := by
  simp only [ckAxialMonomial, pow_zero, mul_one]
  rfl

/-- `x₀ᵃ` is central: it commutes with every constant Clifford coefficient. -/
theorem ckTimePow_mul_comm (a : ℕ) (F : CKPolynomial n) :
    CKPolynomial.tmul 1 (X none ^ a) * F = F * CKPolynomial.tmul 1 (X none ^ a) := by
  induction F using TensorProduct.inductionOn with
  | tmul c q =>
      change CKPolynomial.tmul 1 (X none ^ a) * CKPolynomial.tmul c q =
        CKPolynomial.tmul c q * CKPolynomial.tmul 1 (X none ^ a)
      rw [CKPolynomial.tmul, CKPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_comm]
  | add F G hF hG => rw [mul_add, add_mul, hF, hG]

/-- `∂₀(x₀ᵃ xᵇ) = a x₀ᵃ⁻¹ xᵇ`. -/
theorem ckTimeDerivative_ckAxialMonomial (a b : ℕ) :
    ckTimeDerivative (ckAxialMonomial n a b) = (a : ℝ) • ckAxialMonomial n (a - 1) b := by
  have hp : pderiv none (X none ^ a : MvPolynomial (Option (Fin n)) ℝ) =
      (a : ℝ) • X none ^ (a - 1) := by
    rw [pderiv_pow, pderiv_X_self, mul_one, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]
  rw [ckAxialMonomial, ckTimeDerivative_mul, ckSpatialPosition_pow_eq_boundaryLift,
    ckTimeDerivative_boundaryLift, mul_zero, add_zero, ckTimeDerivative_tmul, hp,
    CKPolynomial.tmul, TensorProduct.tmul_smul, smul_mul_assoc, ckAxialMonomial,
    ckSpatialPosition_pow_eq_boundaryLift]

/-- The spatial Dirac operator passes through `x₀ᵃ`. -/
theorem ckSpatialDirac_timePow_mul (a : ℕ) (G : CKPolynomial n) :
    ckSpatialDirac (CKPolynomial.tmul 1 (X none ^ a) * G) =
      CKPolynomial.tmul 1 (X none ^ a) * ckSpatialDirac G := by
  have hD : ckSpatialDirac (CKPolynomial.tmul 1 (X none ^ a) : CKPolynomial n) = 0 := by
    rw [ckSpatialDirac_eq_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [ckSpatialPartialDerivative_tmul, pderiv_pow,
      pderiv_X_of_ne (Option.some_ne_none i).symm, mul_zero, CKPolynomial.tmul, TensorProduct.tmul_zero,
      smul_zero]
  rw [ckSpatialDirac_mul, hD, zero_mul, zero_add, ckSpatialDirac_eq_sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ckTimePow_mul_comm, mul_assoc]

/-- `D xᵇ⁺¹ = −κ(b+1) xᵇ`, the constants of `polynomialDirac_polynomialPositionPower_succ` at
`M = 1`. -/
theorem ckSpatialDirac_ckSpatialPosition_pow_succ (t : ℕ) :
    ckSpatialDirac (ckSpatialPosition n ^ (t + 1)) =
      (-positionPowerDiracConstant n 0 (t + 1)) • ckSpatialPosition n ^ t := by
  have hM : CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n) ∈
      homogeneousCliffordSubmodule n 0 := CliffordPolynomial.ofClifford_mem_degree_zero 1
  rw [ckSpatialPosition_pow_eq_boundaryLift, ckSpatialDirac_boundaryLift,
    polynomialDirac_polynomialPositionPower_succ hM (polynomialDirac_ofClifford 1),
    ckSpatialPosition_pow_eq_boundaryLift, map_neg, LinearMap.map_smul_of_tower]
  exact (neg_smul _ _).symm

/-- `D` kills `x⁰ = 1`. -/
theorem ckSpatialDirac_ckSpatialPosition_pow_zero :
    ckSpatialDirac (ckSpatialPosition n ^ 0) = 0 := by
  rw [ckSpatialPosition_pow_eq_boundaryLift, ckSpatialDirac_boundaryLift, polynomialPositionPower_zero,
    polynomialDirac_ofClifford, map_zero]

/-- `D(x₀ᵃ xᵇ⁺¹) = −κ(b+1) x₀ᵃ xᵇ`. -/
theorem ckSpatialDirac_ckAxialMonomial_succ (a t : ℕ) :
    ckSpatialDirac (ckAxialMonomial n a (t + 1)) =
      (-positionPowerDiracConstant n 0 (t + 1)) • ckAxialMonomial n a t := by
  rw [ckAxialMonomial, ckSpatialDirac_timePow_mul, ckSpatialDirac_ckSpatialPosition_pow_succ,
    mul_smul_comm, ckAxialMonomial]

/-- `D(x₀ᵃ) = 0`. -/
theorem ckSpatialDirac_ckAxialMonomial_zero (a : ℕ) :
    ckSpatialDirac (ckAxialMonomial n a 0) = 0 := by
  rw [ckAxialMonomial, ckSpatialDirac_timePow_mul, ckSpatialDirac_ckSpatialPosition_pow_zero, mul_zero]

/-! ### Axial polynomials as coefficient arrays -/

/-- A finite shift of summation index: if `g` vanishes below `s` and from `N` on, then
`∑_{x<N} g (x + s) = ∑_{x<N} g x`. -/
theorem sum_range_shift {M : Type*} [AddCommMonoid M] (N s : ℕ) (g : ℕ → M)
    (hlow : ∀ x < s, g x = 0) (hhigh : ∀ x, N ≤ x → g x = 0) :
    ∑ x ∈ Finset.range N, g (x + s) = ∑ x ∈ Finset.range N, g x := by
  have h1 : ∑ x ∈ Finset.range (s + N), g x = ∑ x ∈ Finset.range N, g (x + s) := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun x hx => hlow x (Finset.mem_range.mp hx),
      zero_add]
    exact Finset.sum_congr rfl fun x _ => by rw [add_comm]
  have h2 : ∑ x ∈ Finset.range (N + s), g x = ∑ x ∈ Finset.range N, g x := by
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun x _ => hhigh (N + x) (Nat.le_add_right _ _),
      add_zero]
  rw [← h1, add_comm, h2]

/-- The axial polynomial `∑_{a,b<N} c(a,b) x₀ᵃ xᵇ` with coefficient array `c`. -/
def ckAxialSum (n N : ℕ) (c : ℕ → ℕ → ℝ) : CKPolynomial n :=
  ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, c a b • ckAxialMonomial n a b

/-- The coefficient array vanishes outside `[0, N)²`. -/
def AxialSupported (N : ℕ) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ a b, N ≤ a ∨ N ≤ b → c a b = 0

theorem ckAxialSum_add (N : ℕ) (c c' : ℕ → ℕ → ℝ) :
    ckAxialSum n N (c + c') = ckAxialSum n N c + ckAxialSum n N c' := by
  simp only [ckAxialSum, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ckAxialSum_smul (N : ℕ) (r : ℝ) (c : ℕ → ℕ → ℝ) :
    ckAxialSum n N (r • c) = r • ckAxialSum n N c := by
  simp only [ckAxialSum, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem ckAxialSum_zero (N : ℕ) : ckAxialSum n N 0 = 0 := by
  simp [ckAxialSum]

/-- `∂₀` on coefficient arrays: `(T₀c)(a,b) = (a+1) c(a+1,b)`. -/
def axialTimeShift (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun a b => ((a : ℝ) + 1) * c (a + 1) b

/-- `D` on coefficient arrays: `(T_D c)(a,b) = −κ(b+1) c(a,b+1)`. -/
def axialDiracShift (n : ℕ) (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun a b => -positionPowerDiracConstant n 0 (b + 1) * c a (b + 1)

theorem AxialSupported.axialTimeShift {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    AxialSupported N (axialTimeShift c) := fun a b h => by
  simp only [CliffordAnalysis.axialTimeShift, hc (a + 1) b (by omega), mul_zero]

theorem AxialSupported.axialDiracShift {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    AxialSupported N (axialDiracShift n c) := fun a b h => by
  simp only [CliffordAnalysis.axialDiracShift, hc a (b + 1) (by omega), mul_zero]

theorem AxialSupported.add {N : ℕ} {c c' : ℕ → ℕ → ℝ} (hc : AxialSupported N c)
    (hc' : AxialSupported N c') : AxialSupported N (c + c') := fun a b h => by
  simp [hc a b h, hc' a b h]

theorem AxialSupported.smul {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) (r : ℝ) :
    AxialSupported N (r • c) := fun a b h => by
  simp [hc a b h]

/-- `∂₀` on an axial sum. -/
theorem ckTimeDerivative_ckAxialSum {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckTimeDerivative (ckAxialSum n N c) = ckAxialSum n N (axialTimeShift c) := by
  simp only [ckAxialSum, map_sum, LinearMap.map_smul_of_tower, ckTimeDerivative_ckAxialMonomial,
    smul_smul]
  symm
  refine sum_range_shift N 1 (fun a => ∑ b ∈ Finset.range N, (c a b * a) • ckAxialMonomial n (a - 1) b)
    ?_ ?_ |>.symm.trans ?_ |>.symm
  · intro x hx
    obtain rfl : x = 0 := by omega
    simp
  · intro x hx
    exact Finset.sum_eq_zero fun b _ => by rw [hc x b (Or.inl hx), zero_mul, zero_smul]
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [CliffordAnalysis.axialTimeShift, Nat.add_sub_cancel]
    push_cast
    ring_nf

/-- `D` on an axial sum. -/
theorem ckSpatialDirac_ckAxialSum {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckSpatialDirac (ckAxialSum n N c) = ckAxialSum n N (axialDiracShift n c) := by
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
  simp only [ckAxialSum, hsum, hlin]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (sum_range_shift N 1 (fun b => c a b • ckSpatialDirac (ckAxialMonomial n a b)) ?_ ?_).symm.trans
    (Finset.sum_congr rfl fun b _ => ?_)
  · intro x hx
    obtain rfl : x = 0 := by omega
    rw [ckSpatialDirac_ckAxialMonomial_zero, smul_zero]
  · intro x hx
    rw [hc a x (Or.inr hx), zero_smul]
  · rw [ckSpatialDirac_ckAxialMonomial_succ, smul_smul, CliffordAnalysis.axialDiracShift]
    ring_nf

/-- `(∂₀ + D)` on an axial sum. -/
theorem ckDirac_ckAxialSum {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckDirac (ckAxialSum n N c) = ckAxialSum n N (axialTimeShift c + axialDiracShift n c) := by
  rw [ckDirac, ckTimeDerivative_ckAxialSum hc, ckSpatialDirac_ckAxialSum hc, ckAxialSum_add]

/-- `Δ_{n+1} = ∂₀² − D²`, with the minus sign written as `(−1) •`. -/
theorem ckLaplacian_eq_time_add_neg_dirac (f : CKPolynomial n) :
    ckLaplacian f =
      ckTimeDerivative (ckTimeDerivative f) + (-1 : ℝ) • ckSpatialDirac (ckSpatialDirac f) := by
  rw [ckLaplacian_eq_time_add_spatial, ckSpatialDirac_sq]
  exact congrArg _ ((neg_one_smul ℝ (-(∑ i, ckSpatialPartialDerivative i
    (ckSpatialPartialDerivative i f)))).trans (neg_neg _)).symm

/-- `Δ_{n+1}` on an axial sum. -/
theorem ckLaplacian_ckAxialSum {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckLaplacian (ckAxialSum n N c) =
      ckAxialSum n N (axialTimeShift (axialTimeShift c) +
        (-1 : ℝ) • axialDiracShift n (axialDiracShift n c)) := by
  rw [ckLaplacian_eq_time_add_neg_dirac, ckTimeDerivative_ckAxialSum hc,
    ckTimeDerivative_ckAxialSum hc.axialTimeShift, ckSpatialDirac_ckAxialSum hc,
    ckSpatialDirac_ckAxialSum hc.axialDiracShift, ckAxialSum_add, ckAxialSum_smul]

/-- `D` commutes with `Δ_{n+1}`. -/
theorem ckDirac_ckLaplacian (f : CKPolynomial n) :
    ckDirac (ckLaplacian f) = ckLaplacian (ckDirac f) := by
  rw [← ckConjugateDirac_ckDirac, ckDirac_ckConjugateDirac]

/-- `D` commutes with `Δ_{n+1}ʲ`. -/
theorem ckDirac_ckLaplacian_iterate (j : ℕ) (f : CKPolynomial n) :
    ckDirac (ckLaplacian^[j] f) = ckLaplacian^[j] (ckDirac f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
      ckDirac_ckLaplacian]

/-! ### The paravector power as an axial sum -/

/-- The binomial coefficients of `(x₀ + x)ᵏ`: `p(a, b) = C(k, a)` when `a + b = k`. -/
def paravectorCoeff (k : ℕ) : ℕ → ℕ → ℝ :=
  fun a b => if a + b = k then (k.choose a : ℝ) else 0

theorem axialSupported_paravectorCoeff (k : ℕ) : AxialSupported (k + 1) (paravectorCoeff k) :=
  fun a b h => by
    simp only [paravectorCoeff]
    rw [ite_eq_right (by omega)]

/-- **`(x₀ + x)ᵏ = ∑_a C(k, a) x₀ᵃ xᵏ⁻ᵃ`**: `x₀` is central, so the binomial theorem applies. -/
theorem ckPosition_pow_eq_ckAxialSum (k : ℕ) :
    ckPosition n ^ k = ckAxialSum n (k + 1) (paravectorCoeff k) := by
  have hcomm : Commute (CKPolynomial.timeCoordinate : CKPolynomial n) (ckSpatialPosition n) := by
    have h := ckTimePow_mul_comm (n := n) 1 (ckSpatialPosition n)
    rw [pow_one] at h
    exact h
  rw [ckPosition_eq_time_add_spatial, hcomm.add_pow, ckAxialSum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  rw [Finset.sum_eq_single (k - a)]
  · simp only [paravectorCoeff, show a + (k - a) = k by omega, ite_true]
    rw [ckAxialMonomial, CKPolynomial.timeCoordinate, CKPolynomial.ofMvPolynomial,
      CKPolynomial.tmul, Algebra.TensorProduct.tmul_pow, one_pow, ← nsmul_eq_mul',
      Nat.cast_smul_eq_nsmul]
  · intro b _ hb
    simp only [paravectorCoeff]
    rw [ite_eq_right (by omega), zero_smul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-! ### Sce's recursion on coefficient arrays -/

/-- For odd `n = 2m + 1`: `κ(b+1) = b + 1 + 2m` if `b` is even, `b + 1` if `b` is odd. -/
theorem positionPowerDiracConstant_odd_dim (m b : ℕ) :
    positionPowerDiracConstant (2 * m + 1) 0 (b + 1) =
      if Even b then (b : ℝ) + 1 + 2 * m else (b : ℝ) + 1 := by
  unfold positionPowerDiracConstant
  by_cases hb : Even b
  · have : ¬Even (b + 1) := Nat.not_even_iff_odd.mpr hb.add_one
    rw [ite_eq_right this, ite_eq_left hb]
    push_cast
    ring
  · have : Even (b + 1) := (Nat.not_even_iff_odd.mp hb).add_one
    rw [ite_eq_left this, ite_eq_right hb]
    push_cast
    ring

/-- The Laplacian on even-supported coefficient arrays in `ℝ^{2ν+2}`:
`(L_ν c)(a,b) = (a+2)(a+1) c(a+2,b) − (b+2)(b+1+2ν) c(a,b+2)`. -/
def sceLaplacian (ν : ℝ) (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun a b => ((a : ℝ) + 2) * ((a : ℝ) + 1) * c (a + 2) b -
    ((b : ℝ) + 2) * ((b : ℝ) + 1 + 2 * ν) * c a (b + 2)

/-- Sce's operator `ℓ = (1/Y) ∂_Y` on even-supported arrays: `(ℓc)(a,b) = (b+2) c(a,b+2)`. -/
def sceShift (c : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ :=
  fun a b => ((b : ℝ) + 2) * c a (b + 2)

/-- The coefficient array has only even powers of `x`. -/
def EvenSupported (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ a b, ¬Even b → c a b = 0

theorem EvenSupported.sceLaplacian {c : ℕ → ℕ → ℝ} (hc : EvenSupported c) (ν : ℝ) :
    EvenSupported (sceLaplacian ν c) := fun a b hb => by
  have hb2 : ¬Even (b + 2) := fun h => hb (by simpa using (Nat.even_add.mp h).mpr even_two)
  simp only [CliffordAnalysis.sceLaplacian, hc _ _ hb, hc _ _ hb2, mul_zero, sub_zero]

theorem AxialSupported.sceLaplacian {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) (ν : ℝ) :
    AxialSupported N (sceLaplacian ν c) := fun a b h => by
  simp only [CliffordAnalysis.sceLaplacian, hc (a + 2) b (by omega), hc a (b + 2) (by omega),
    mul_zero, sub_zero]

/-- On even-supported arrays `∂₀² − D²` is `L_m`, `n = 2m + 1`. -/
theorem axialLaplacian_eq_sceLaplacian (m : ℕ) {c : ℕ → ℕ → ℝ} (hc : EvenSupported c) :
    axialTimeShift (axialTimeShift c) +
        (-1 : ℝ) • axialDiracShift (2 * m + 1) (axialDiracShift (2 * m + 1) c) =
      sceLaplacian m c := by
  funext a b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axialTimeShift, axialDiracShift,
    sceLaplacian]
  by_cases hb : Even b
  · have hb1 : ¬Even (b + 1) := Nat.not_even_iff_odd.mpr hb.add_one
    rw [positionPowerDiracConstant_odd_dim, ite_eq_left hb,
      show b + 1 + 1 = (b + 1) + 1 by rfl, positionPowerDiracConstant_odd_dim, ite_eq_right hb1]
    push_cast
    ring
  · have hb2 : ¬Even (b + 2) := fun h => hb (by simpa using (Nat.even_add.mp h).mpr even_two)
    rw [hc a (b + 2) hb2]
    push_cast
    ring

/-- **The intertwining** `ℓ L_ν = L_{ν+1} ℓ`. -/
theorem sceShift_sceLaplacian (ν : ℝ) (c : ℕ → ℕ → ℝ) :
    sceShift (sceLaplacian ν c) = sceLaplacian (ν + 1) (sceShift c) := by
  funext a b
  simp only [sceShift, sceLaplacian]
  push_cast
  ring

theorem sceLaplacian_smul (ν r : ℝ) (c : ℕ → ℕ → ℝ) :
    sceLaplacian ν (r • c) = r • sceLaplacian ν c := by
  funext a b
  simp only [sceLaplacian, Pi.smul_apply, smul_eq_mul]
  ring

theorem sceShift_iterate_smul (j : ℕ) (r : ℝ) (c : ℕ → ℕ → ℝ) :
    sceShift^[j] (r • c) = r • sceShift^[j] c := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
      congr 1
      funext a b
      simp only [sceShift, Pi.smul_apply, smul_eq_mul]
      ring

/-- `L_ν ℓʲ = ℓʲ L_{ν−j}`. -/
theorem sceLaplacian_sceShift_iterate (j : ℕ) (ν : ℝ) (c : ℕ → ℕ → ℝ) :
    sceLaplacian ν (sceShift^[j] c) = sceShift^[j] (sceLaplacian (ν - j) c) := by
  induction j generalizing ν with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have h := sceShift_sceLaplacian (ν - 1) (sceShift^[j] c)
      rw [sub_add_cancel] at h
      rw [← h, ih]
      push_cast
      ring_nf

/-- The array of `β/Y` for `(x₀ + x)ᵏ`: `C(k, a)` at `a + b + 1 = k`, `b` even. -/
def sceSeed (k : ℕ) : ℕ → ℕ → ℝ :=
  fun a b => if a + b + 1 = k ∧ Even b then (k.choose a : ℝ) else 0

theorem evenSupported_sceSeed (k : ℕ) : EvenSupported (sceSeed k) := fun a b hb => by
  simp only [sceSeed]
  rw [ite_eq_right (fun h => absurd h.2 hb)]

theorem axialSupported_sceSeed (k : ℕ) : AxialSupported (k + 1) (sceSeed k) := fun a b h => by
  simp only [sceSeed]
  rw [ite_eq_right (fun h' => by omega)]

/-- `C(k, a+1)(a+1) = C(k, a)(b+1)` when `a + b + 1 = k`, over `ℝ`. -/
private theorem choose_succ_mul_real (a b : ℕ) :
    ((a + b + 1).choose (a + 1) : ℝ) * ((a : ℝ) + 1) = ((a + b + 1).choose a : ℝ) * ((b : ℝ) + 1) := by
  have h := Nat.choose_succ_right_eq (a + b + 1) a
  rw [show a + b + 1 - a = b + 1 by omega] at h
  exact_mod_cast h

/-- **The first step of Sce's recursion**: `L_ν (β/Y) = (2 − 2ν) ℓ (β/Y)`. -/
theorem sceLaplacian_sceSeed (ν : ℝ) (k : ℕ) :
    sceLaplacian ν (sceSeed k) = (2 - 2 * ν) • sceShift (sceSeed k) := by
  funext a b
  simp only [sceLaplacian, sceShift, sceSeed, Pi.smul_apply, smul_eq_mul]
  by_cases h : Even b ∧ a + b + 3 = k
  · obtain ⟨hb, rfl⟩ := h
    have hb2 : Even (b + 2) := (Nat.even_add.mpr (iff_of_true hb even_two))
    rw [ite_eq_left ⟨by omega, hb⟩, ite_eq_left ⟨by omega, hb2⟩]
    have h1 := choose_succ_mul_real a (b + 2)
    have h2 := choose_succ_mul_real (a + 1) (b + 1)
    rw [show a + (b + 2) + 1 = a + b + 3 by omega] at h1
    rw [show a + 1 + (b + 1) + 1 = a + b + 3 by omega, show a + 1 + 1 = a + 2 by omega] at h2
    push_cast at h1 h2 ⊢
    linear_combination ((a : ℝ) + 1) * h2 + ((b : ℝ) + 2) * h1
  · have e1 : ¬(a + 2 + b + 1 = k ∧ Even b) := fun h' => h ⟨h'.2, by omega⟩
    have e2 : ¬(a + (b + 2) + 1 = k ∧ Even (b + 2)) := fun h' =>
      h ⟨(Nat.even_add.mp h'.2).mpr even_two, by omega⟩
    rw [ite_eq_right e1, ite_eq_right e2]
    ring

/-- **Sce's recursion**: `L_νʲ (β/Y) = ∏_{t<j} (2 − 2ν + 2t) · ℓʲ (β/Y)`. -/
theorem sceLaplacian_iterate_sceSeed (ν : ℝ) (k j : ℕ) :
    (sceLaplacian ν)^[j] (sceSeed k) =
      (∏ t ∈ Finset.range j, (2 - 2 * ν + 2 * t)) • sceShift^[j] (sceSeed k) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply', ih, sceLaplacian_smul, sceLaplacian_sceShift_iterate,
        sceLaplacian_sceSeed, sceShift_iterate_smul, smul_smul, Finset.prod_range_succ,
        Function.iterate_succ_apply]
      congr 1
      ring

/-- **The recursion stops at `m` steps**: `L_mᵐ (β/Y) = 0` for `m ≥ 1`, because the factor
`t = m − 1` is `2 − 2m + 2(m − 1) = 0`. -/
theorem sceLaplacian_iterate_sceSeed_self {m : ℕ} (hm : m ≠ 0) (k : ℕ) :
    (sceLaplacian m)^[m] (sceSeed k) = 0 := by
  rw [sceLaplacian_iterate_sceSeed, Finset.prod_eq_zero (i := m - 1)
    (Finset.mem_range.mpr (by omega)) (by push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hm)]; ring),
    zero_smul]

/-- `Δ_{n+1}ʲ` on an even-supported axial sum, `n = 2m + 1`. -/
theorem ckLaplacian_iterate_ckAxialSum (m : ℕ) {N : ℕ} {c : ℕ → ℕ → ℝ}
    (hc : AxialSupported N c) (he : EvenSupported c) (j : ℕ) :
    ckLaplacian^[j] (ckAxialSum (2 * m + 1) N c) =
      ckAxialSum (2 * m + 1) N ((sceLaplacian m)^[j] c) := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ckLaplacian_ckAxialSum hc,
        axialLaplacian_eq_sceLaplacian m he, ih (hc.sceLaplacian _) (he.sceLaplacian _)]

/-- **`D(x₀ + x)ᵏ = −2m · β/Y`** for `n = 2m + 1`: the holomorphic part cancels, and the
defect of `D` on odd powers of `x` leaves the odd part of `(x₀ + x)ᵏ` divided by `x`. -/
theorem axialDirac_paravectorCoeff (m k : ℕ) :
    axialTimeShift (paravectorCoeff k) + axialDiracShift (2 * m + 1) (paravectorCoeff k) =
      (-2 * (m : ℝ)) • sceSeed k := by
  funext a b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axialTimeShift, axialDiracShift,
    paravectorCoeff, sceSeed]
  by_cases h : a + b + 1 = k
  · subst h
    rw [ite_eq_left (by omega), ite_eq_left (by omega), positionPowerDiracConstant_odd_dim]
    have hc := choose_succ_mul_real a b
    by_cases hb : Even b
    · rw [ite_eq_left hb, ite_eq_left ⟨rfl, hb⟩]
      linear_combination hc
    · rw [ite_eq_right hb, ite_eq_right fun h' => hb h'.2]
      linear_combination hc
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right fun h' => h h'.1]
    ring

/-- **The Fueter–Sce theorem on polynomials**, for odd `n = 2m + 1`:
`Δ_{n+1}^{(n−1)/2} (x₀ + x)ᵏ` is monogenic for `∂₀ + D`. -/
theorem ckDirac_ckLaplacian_iterate_ckPosition_pow (m k : ℕ) :
    ckDirac (ckLaplacian^[m] (ckPosition (2 * m + 1) ^ k)) = 0 := by
  have hs : AxialSupported (k + 1) ((-2 * (m : ℝ)) • sceSeed k) := fun a b h => by
    simp [axialSupported_sceSeed k a b h]
  have he : EvenSupported ((-2 * (m : ℝ)) • sceSeed k) := fun a b h => by
    simp [evenSupported_sceSeed k a b h]
  rw [ckDirac_ckLaplacian_iterate, ckPosition_pow_eq_ckAxialSum,
    ckDirac_ckAxialSum (axialSupported_paravectorCoeff k), axialDirac_paravectorCoeff,
    ckLaplacian_iterate_ckAxialSum m hs he]
  have hzero : (sceLaplacian m)^[m] ((-2 * (m : ℝ)) • sceSeed k) = 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hlin : ∀ (j : ℕ) (c : ℕ → ℕ → ℝ) (r : ℝ),
          (sceLaplacian m)^[j] (r • c) = r • (sceLaplacian m)^[j] c := by
        intro j
        induction j with
        | zero => intro c r; rfl
        | succ j ih => intro c r; rw [Function.iterate_succ_apply', ih, sceLaplacian_smul,
            Function.iterate_succ_apply']
      rw [hlin, sceLaplacian_iterate_sceSeed_self hm.ne', smul_zero]
  rw [hzero, ckAxialSum_zero]

/-- The Fueter–Sce polynomial is the CK extension of its own restriction to `x₀ = 0`. -/
theorem ckLaplacian_iterate_ckPosition_pow_eq_ckExtension (m k : ℕ) :
    ckLaplacian^[m] (ckPosition (2 * m + 1) ^ k) =
      ckExtension (ckBoundaryEval (ckLaplacian^[m] (ckPosition (2 * m + 1) ^ k))) :=
  ckExtension_unique _ _ (ckDirac_ckLaplacian_iterate_ckPosition_pow m k) rfl

/-! ### The closed form -/

/-- `D̄ = ∂₀ − D`, with the minus sign written as `(−1) •`. -/
theorem ckConjugateDirac_eq_add_neg (f : CKPolynomial n) :
    ckConjugateDirac f = ckTimeDerivative f + (-1 : ℝ) • ckSpatialDirac f :=
  (sub_eq_add_neg _ _).trans (congrArg _ (neg_one_smul ℝ _).symm)

/-- `D̄` on an axial sum. -/
theorem ckConjugateDirac_ckAxialSum {N : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) :
    ckConjugateDirac (ckAxialSum n N c) =
      ckAxialSum n N (axialTimeShift c + (-1 : ℝ) • axialDiracShift n c) := by
  rw [ckConjugateDirac_eq_add_neg, ckTimeDerivative_ckAxialSum hc, ckSpatialDirac_ckAxialSum hc,
    ckAxialSum_add, ckAxialSum_smul]

/-- `D̄` commutes with `Δ_{n+1}ʲ`. -/
theorem ckConjugateDirac_ckLaplacian_iterate (j : ℕ) (f : CKPolynomial n) :
    ckConjugateDirac (ckLaplacian^[j] f) = ckLaplacian^[j] (ckConjugateDirac f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih,
        ← ckDirac_ckConjugateDirac, ckConjugateDirac_ckDirac]

/-- `ℓʲ` explicitly: `(ℓʲ c)(a,b) = ∏_{i<j} (b + 2 + 2i) · c(a, b + 2j)`. -/
theorem sceShift_iterate_apply (j : ℕ) (c : ℕ → ℕ → ℝ) (a b : ℕ) :
    sceShift^[j] c a b = (∏ i ∈ Finset.range j, ((b : ℝ) + 2 + 2 * i)) * c a (b + 2 * j) := by
  induction j generalizing c with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply, ih, sceShift, Finset.prod_range_succ]
      rw [show b + 2 * j + 2 = b + 2 * (j + 1) by ring]
      push_cast
      ring

/-- Boundary values of the axial monomials: `x₀ᵃ xᵇ ↦ xᵇ` if `a = 0`, else `0`. -/
theorem ckBoundaryEval_ckAxialMonomial (a b : ℕ) :
    ckBoundaryEval (ckAxialMonomial n a b) =
      if a = 0 then polynomialPositionPower b (CliffordPolynomial.ofClifford 1) else 0 := by
  have hev : ckBoundaryScalarEval n (X none ^ a) = (0 : MvPolynomial (Fin n) ℝ) ^ a := by
    change MvPolynomial.aeval (ckBoundaryScalarAssignment n) (X none ^ a) = _
    simp [ckBoundaryScalarAssignment]
  rw [ckAxialMonomial, ckBoundaryEval_mul, ckSpatialPosition_pow_eq_boundaryLift,
    ckBoundaryEval_boundaryLift, ckBoundaryEval_tmul, hev]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pow_zero, ite_eq_left rfl]
    change CliffordPolynomial.ofClifford 1 * _ = _
    rw [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, ← Algebra.TensorProduct.one_def,
      one_mul]
  · rw [zero_pow ha.ne', ite_eq_right ha.ne', CliffordPolynomial.tmul, TensorProduct.tmul_zero,
      zero_mul]

/-- The boundary value of an axial sum is its `a = 0` row. -/
theorem ckBoundaryEval_ckAxialSum (N : ℕ) (c : ℕ → ℕ → ℝ) :
    ckBoundaryEval (ckAxialSum n N c) =
      ∑ b ∈ Finset.range N, c 0 b • polynomialPositionPower b (CliffordPolynomial.ofClifford 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ckAxialSum]
  rw [ckAxialSum, map_sum, Finset.sum_eq_single 0]
  · refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun b _ => ?_)
    rw [LinearMap.map_smul_of_tower, ckBoundaryEval_ckAxialMonomial, ite_eq_left rfl]
  · intro a _ ha
    rw [map_sum]
    exact Finset.sum_eq_zero fun b _ => by
      rw [LinearMap.map_smul_of_tower, ckBoundaryEval_ckAxialMonomial, ite_eq_right ha, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hN) h

/-- The constant of the closed form, `c(m, s) = (−2)ᵐ m! ∏_{i<m} (2⌊s/2⌋ + 2 + 2i)`. -/
def fueterSceConstant (m s : ℕ) : ℝ :=
  (-2 : ℝ) ^ m * m.factorial * ∏ i ∈ Finset.range m, (2 * ((s / 2 : ℕ) : ℝ) + 2 + 2 * i)

/-- The product of Sce's factors, `−2(m+1) ∏_{t<m} (2 − 2(m+1) + 2t) = (−2)^{m+1} (m+1)!`. -/
private theorem sce_prefactor (m : ℕ) :
    (-2 * ((m + 1 : ℕ) : ℝ)) * ∏ t ∈ Finset.range m, (2 - 2 * ((m + 1 : ℕ) : ℝ) + 2 * t) =
      (-2 : ℝ) ^ (m + 1) * (m + 1).factorial := by
  have h : ∏ t ∈ Finset.range m, (2 - 2 * ((m + 1 : ℕ) : ℝ) + 2 * t) =
      (-2 : ℝ) ^ m * m.factorial := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod,
      show (-2 : ℝ) ^ m = ∏ _i ∈ Finset.range m, (-2 : ℝ) by simp,
      ← Finset.prod_mul_distrib, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun t ht => ?_
    have := Finset.mem_range.mp ht
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h, Nat.factorial_succ, pow_succ]
  push_cast
  ring

/-- **The Fueter–Sce polynomial in closed form**: for `n = 2(m+1) + 1`,
`Δ^{m+1}(x₀ + x)^{s + 2(m+1)} = c(m+1, s) · CK(xˢ)`. -/
theorem ckLaplacian_iterate_ckPosition_pow_eq_smul_ckExtension (m s : ℕ) :
    ckLaplacian^[m + 1] (ckPosition (2 * (m + 1) + 1) ^ (s + 2 * (m + 1))) =
      fueterSceConstant (m + 1) s •
        ckExtension (polynomialPositionPower s (CliffordPolynomial.ofClifford 1)) := by
  set M := m + 1 with hM
  set k := s + 2 * M with hk
  set R : ℝ := (-2 * (M : ℝ)) * ∏ t ∈ Finset.range m, (2 - 2 * (M : ℝ) + 2 * t) with hR
  set E : ℕ → ℕ → ℝ := fun a b =>
    R * ((∏ i ∈ Finset.range m, ((b : ℝ) + 2 + 2 * i)) * sceSeed k a (b + 2 * m)) with hE
  have hEsupp : AxialSupported (k + 1) E := fun a b h => by
    simp only [hE, sceSeed]
    rw [ite_eq_right (fun h' => by omega), mul_zero, mul_zero]
  -- the array of `Δ^{m+1}(x₀ + x)ᵏ`
  have hF : ckLaplacian^[m + 1] (ckPosition (2 * M + 1) ^ k) =
      ckAxialSum (2 * M + 1) (k + 1) (axialTimeShift E + (-1 : ℝ) • axialDiracShift (2 * M + 1) E) := by
    have hs : AxialSupported (k + 1) ((-2 * (M : ℝ)) • sceSeed k) := fun a b h => by
      simp [axialSupported_sceSeed k a b h]
    have he : EvenSupported ((-2 * (M : ℝ)) • sceSeed k) := fun a b h => by
      simp [evenSupported_sceSeed k a b h]
    have hlin : ∀ (j : ℕ) (c : ℕ → ℕ → ℝ) (r : ℝ),
        (sceLaplacian M)^[j] (r • c) = r • (sceLaplacian M)^[j] c := by
      intro j
      induction j with
      | zero => intro c r; rfl
      | succ j ih => intro c r; rw [Function.iterate_succ_apply', ih, sceLaplacian_smul,
          Function.iterate_succ_apply']
    have hEeq : (sceLaplacian M)^[m] ((-2 * (M : ℝ)) • sceSeed k) = E := by
      rw [hlin, sceLaplacian_iterate_sceSeed, smul_smul]
      funext a b
      simp only [Pi.smul_apply, smul_eq_mul, sceShift_iterate_apply, hE, hR]
    rw [Function.iterate_succ_apply, ← ckConjugateDirac_ckDirac,
      ← ckConjugateDirac_ckLaplacian_iterate, ckPosition_pow_eq_ckAxialSum,
      ckDirac_ckAxialSum (axialSupported_paravectorCoeff k), axialDirac_paravectorCoeff,
      ckLaplacian_iterate_ckAxialSum M hs he, hEeq, ckConjugateDirac_ckAxialSum hEsupp]
  -- its boundary value
  have hA : ∀ b, (axialTimeShift E + (-1 : ℝ) • axialDiracShift (2 * M + 1) E) 0 b =
      if b = s then fueterSceConstant M s else 0 := by
    intro b
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, axialTimeShift, axialDiracShift, hE,
      sceSeed]
    by_cases hb : b = s
    · subst hb
      rw [ite_eq_left rfl, fueterSceConstant, ← sce_prefactor, ← hM, ← hR]
      rcases Nat.even_or_odd b with ⟨t, ht⟩ | ⟨t, ht⟩
      · have h1 : 1 + (b + 2 * m) + 1 = k ∧ Even (b + 2 * m) := ⟨by omega, ⟨t + m, by omega⟩⟩
        have h2 : ¬(0 + (b + 1 + 2 * m) + 1 = k ∧ Even (b + 1 + 2 * m)) := fun h =>
          (Nat.not_even_iff_odd.mpr ⟨t + m, by omega⟩) h.2
        rw [ite_eq_left h1, ite_eq_right h2, Finset.prod_range_succ,
          show b / 2 = t by omega, hk, hM]
        subst ht
        rw [Nat.choose_one_right]
        push_cast
        ring_nf
      · have h1 : ¬(1 + (b + 2 * m) + 1 = k ∧ Even (b + 2 * m)) := fun h =>
          (Nat.not_even_iff_odd.mpr ⟨t + m, by omega⟩) h.2
        have h2 : 0 + (b + 1 + 2 * m) + 1 = k ∧ Even (b + 1 + 2 * m) :=
          ⟨by omega, ⟨t + m + 1, by omega⟩⟩
        have hodd : ¬Even b := Nat.not_even_iff_odd.mpr ⟨t, ht⟩
        rw [ite_eq_right h1, ite_eq_left h2, positionPowerDiracConstant_odd_dim, ite_eq_right hodd,
          Finset.prod_range_succ', show b / 2 = t by omega]
        subst ht
        rw [Nat.choose_zero_right]
        push_cast
        ring_nf
    · have h1 : ¬(1 + (b + 2 * m) + 1 = k ∧ Even (b + 2 * m)) := fun h => hb (by omega)
      have h2 : ¬(0 + (b + 1 + 2 * m) + 1 = k ∧ Even (b + 1 + 2 * m)) := fun h => hb (by omega)
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hb]
      ring
  have hbd : ckBoundaryEval (ckLaplacian^[m + 1] (ckPosition (2 * M + 1) ^ k)) =
      fueterSceConstant M s • polynomialPositionPower s (CliffordPolynomial.ofClifford 1) := by
    rw [hF, ckBoundaryEval_ckAxialSum, Finset.sum_eq_single s]
    · rw [hA, ite_eq_left rfl]
    · intro b _ hb
      rw [hA, ite_eq_right hb, zero_smul]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  rw [ckLaplacian_iterate_ckPosition_pow_eq_ckExtension, hbd, ckExtension_real_smul]

/-- **The closed form in Gegenbauer form** [DSS92, III.2.2]: with `μ = (n − 1)/2 = m + 1`,
`Δ^{m+1}(x₀ + x)^{s + 2(m+1)} = c(m+1, s) · A₀ˢ (G_s^μ + (2μ/(s + 2μ)) G_{s−1}^{μ+1} x)`. -/
theorem ckLaplacian_iterate_ckPosition_pow_eq_smul_ckGegenbauerExtension (m s : ℕ) :
    ckLaplacian^[m + 1] (ckPosition (2 * (m + 1) + 1) ^ (s + 2 * (m + 1))) =
      fueterSceConstant (m + 1) s •
        ckGegenbauerExtension ((((2 * (m + 1) + 1 : ℕ) : ℝ) - 1) / 2 + (0 : ℕ)) s
          (CliffordPolynomial.ofClifford 1) := by
  rw [ckLaplacian_iterate_ckPosition_pow_eq_smul_ckExtension,
    ckExtension_polynomialPositionPower_eq_ckGegenbauerExtension
      (CliffordPolynomial.ofClifford_mem_degree_zero 1) (polynomialDirac_ofClifford 1) (by omega)]

end CliffordAnalysis
