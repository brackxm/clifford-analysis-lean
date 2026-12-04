/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.HarmonicGradient
public import CliffordAnalysis.Transform.CliffordHermiteWaveletProperties
public import CliffordAnalysis.Spherical.HermiteFilterCliffordExpansion
public import CliffordAnalysis.Polynomial.GegenbauerHermiteExpansion

/-!
# Two-sided Clifford–Hermite wavelets

[BS01, §§2, 5, 6], pp. 5, 11–15, builds wavelets from a homogeneous two-sided monogenic `P_k` of
degree `k` by letting the Dirac operator act on the Gaussian from both sides:

`ψ_{p,q,k} = (−∂)^p (e^{−|x|²/2} P_k) (−∂)^q` (`twoSidedHermiteWavelet`),

with `(f)(−∂) = −∑ᵢ (∂ᵢ f) eᵢ` the right Dirac operator.  On polynomials, `(−∂)(e F) = e (x − ∂)F`
and `(e F)(−∂) = e F(x − ∂)` (`neg_smoothDirac_gaussian_smul_realize`,
`neg_smoothRightDirac_gaussian_smul_realize`), so `ψ_{p,q,k} = e ((x − ∂)^p P_k)(x − ∂)^q`
(`twoSidedHermiteWavelet_eq`), and every statement of the section reduces to the two Hermite
steps `F ↦ xF − ∂F` (`cliffordHermiteStep`) and `F ↦ Fx − F∂` (`rightCliffordHermiteStep`).

## Main results

* `cliffordHermiteStep_comm_rightCliffordHermiteStep`, `iterate_neg_smoothDirac_iterate_neg_smoothRightDirac`
  — the left and right operators commute, `(−∂)^p[(eP)(−∂)^q] = [(−∂)^p(eP)](−∂)^q`;
* `cliffordHermiteStep_sq_eq`, `iterate_two_neg_smoothRightDirac_gaussian_smul_realize`,
  `iterate_two_neg_smoothDirac_gaussian_smul_realize` — `∂² = −Δ` on both sides, so
  `(−∂)²(eF) = (eF)(−∂)² = −Δ(eF)`, and even powers move across: `ψ_{p+2,q,k} = ψ_{p,q+2,k}`
  (`twoSidedHermiteWavelet_add_two`);
* `exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize`,
  `gaussian_smul_cliffordHermiteRadial_mul_realize` — the one-sided wavelets of [BS01, §2], p. 5:
  `ψ_{n,k} = e^{−|x|²/2} H_{n,k} P_k = (−1)ⁿ ∂ⁿ(e^{−|x|²/2} P_k)`;
* the four cases of [BS01, §5], pp. 12–13, `n = p + q`:
  `twoSidedHermiteWavelet_two_mul_two_mul` (A, `ψ_{2p,2q,k} = e H_{2n,k} P_k`),
  `twoSidedHermiteWavelet_two_mul_add_one_two_mul` (B, `ψ_{2p+1,2q,k} = e (x − ∂)H_{2n,k} P_k =
  e H̃_{2n,k} x P_k`), `twoSidedHermiteWavelet_two_mul_two_mul_add_one` (C,
  `ψ_{2p,2q+1,k} = e P_k H_{2n+1,k} = e H̃_{2n,k} P_k x`) and
  `twoSidedHermiteWavelet_two_mul_add_one_two_mul_add_one` (D, `ψ_{2p+1,2q+1,k} =
  e((x − ∂)H̃_{2n,k} P_k x − (m − 2) H̃_{2n,k} P_k)` for `P_k = ∂S_{k+1}`), with their closed forms;
* `cliffordHermiteTilde` — `H̃_{n,k} = H_{n,k+1}`, with `H_{2n+1,k} = H̃_{2n,k} x = x H̃_{2n,k}`
  (`cliffordHermiteRadial_two_mul_add_one_eq_tilde`), `H_{2n+1,k} = (x − ∂)H_{2n,k}` and
  `H̃_{2n+1,k} = (x − ∂)H̃_{2n,k}` (`ι_mul_cliffordHermiteRadial_sub_smoothDirac`,
  `ι_mul_cliffordHermiteTilde_sub_smoothDirac`);
* `cliffordHermiteRadial_even_le_four`, `cliffordHermiteRadial_odd_le_five`,
  `cliffordHermiteTilde_one_three` — the polynomials of [BS01, §5], p. 14;
  `not_forall_cliffordHermiteRadial_five_eq_printed` — the printed `H_{5,k}` is wrong;
* `iterate_neg_smoothDirac_two_mul_add_two_eq`, `cliffordHermiteRadial_two_mul_add_two`,
  `cliffordHermiteRadial_two_mul_add_two_eq_sub` — `e H_{2n+2,k} P_k = (−∂)(e H̃_{2n,k} x P_k) =
  e((x − ∂)H̃_{2n,k} x P_k + (m + 2k) H̃_{2n,k} P_k)`, `H_{2n+2,k} = H̃_{2n+1,k} x + (m + 2k) H̃_{2n,k}`
  and the recurrence `H_{2n+2,k} = (x − ∂)H_{2n+1,k} − 2k (x/|x|²) H_{2n+1,k}`;
* `generalizedMarrWavelet`, `generalizedMarrWavelet_eq` — [BS01, §6], p. 15:
  `φ_{N,k+1} = (−Δ)^N(e S_{k+1}) = −(2(k + 1))⁻¹ (ψ_{2N+1,0,k} + ψ_{2N,1,k})`.

## Printed forms

[BS01, §5], p. 14 prints `H_{5,k} = x(x⁴ + 2(2k + m + 2)x² + (2k + m + 2)(2k + m + 4))`; the
middle coefficient is `2(2k + m + 4)`, as `H_{5,k} = x H̃_{4,k} = x H_{4,k+1}` gives
(`cliffordHermiteRadial_odd_le_five`, `not_forall_cliffordHermiteRadial_five_eq_printed`).  The
recurrence of p. 14 writes `x/|x²|`; with `|x²| = |x|²` it is read as `x/|x|²`.  Case D uses
`(−∂)(P_k x) = −(m − 2) P_k`, true for the vector-valued `P_k = ∂S_{k+1}` but not for every
`R_k ∈ M_k` as [BS01, §3] states it (`Smooth/HarmonicGradient.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The right Hermite operator `F ↦ F x − F ∂` -/

variable (m) in
/-- The right Hermite step `F ↦ F x − F∂`, the mirror image of `cliffordHermiteStep`. -/
def rightCliffordHermiteStep : CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  polynomialRightPositionLinearMap - polynomialRightDiracLinearMap

/-- The right step unfolds to `F x − F∂`. -/
theorem rightCliffordHermiteStep_apply (f : CliffordPolynomial m) :
    rightCliffordHermiteStep m f = polynomialRightPosition f - polynomialRightDirac f := by
  simp [rightCliffordHermiteStep, polynomialRightDiracLinearMap_apply, polynomialRightPosition]

/-- The right Clifford–Hermite polynomial `F (x − ∂)^s`, the operator acting from the right. -/
def rightCliffordHermite (s : ℕ) (f : CliffordPolynomial m) : CliffordPolynomial m :=
  (rightCliffordHermiteStep m ^ s) f

/-- `F (x − ∂)⁰ = F`. -/
@[simp]
theorem rightCliffordHermite_zero (f : CliffordPolynomial m) : rightCliffordHermite 0 f = f := by
  simp [rightCliffordHermite]

/-- `F (x − ∂)^{s+1} = (F (x − ∂)^s)(x − ∂)`. -/
theorem rightCliffordHermite_succ (s : ℕ) (f : CliffordPolynomial m) :
    rightCliffordHermite (s + 1) f = rightCliffordHermiteStep m (rightCliffordHermite s f) := by
  rw [rightCliffordHermite, pow_succ', mul_apply_eq_comp]
  rfl

/-- `(x − ∂)^{s+1} F = (x − ∂)((x − ∂)^s F)`, as the power of the step. -/
theorem cliffordHermite_succ_eq_step (s : ℕ) (f : CliffordPolynomial m) :
    cliffordHermite (s + 1) f = cliffordHermiteStep m (cliffordHermite s f) := by
  rw [cliffordHermite, pow_succ', mul_apply_eq_comp]
  rfl

/-- **Reversion intertwines the left and right steps**: `rev((x − ∂)F) = (rev F)(x − ∂)`. -/
theorem polynomialReverse_cliffordHermiteStep (f : CliffordPolynomial m) :
    polynomialReverse (cliffordHermiteStep m f) = rightCliffordHermiteStep m (polynomialReverse f) := by
  rw [cliffordHermiteStep_apply, rightCliffordHermiteStep_apply, map_sub,
    polynomialReverse_polynomialPosition, polynomialReverse_polynomialDirac]

/-- `rev((x − ∂)^s F) = (rev F)(x − ∂)^s`. -/
theorem polynomialReverse_cliffordHermite (s : ℕ) (f : CliffordPolynomial m) :
    polynomialReverse (cliffordHermite s f) = rightCliffordHermite s (polynomialReverse f) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [cliffordHermite_succ_eq_step, polynomialReverse_cliffordHermiteStep, ih,
      rightCliffordHermite_succ]

/-- `F (x − ∂)^s = rev((x − ∂)^s rev F)`. -/
theorem rightCliffordHermite_eq_polynomialReverse (s : ℕ) (f : CliffordPolynomial m) :
    rightCliffordHermite s f = polynomialReverse (cliffordHermite s (polynomialReverse f)) := by
  rw [polynomialReverse_cliffordHermite, polynomialReverse_polynomialReverse]

/-! ## The two steps commute -/

/-- The left step on a pure tensor: `(x − ∂)(a ⊗ p) = ∑ᵢ eᵢa ⊗ (xᵢp − ∂ᵢp)`. -/
theorem cliffordHermiteStep_tmul (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    cliffordHermiteStep m (CliffordPolynomial.tmul a p) =
      ∑ i, CliffordPolynomial.tmul (euclideanCliffordGenerator i * a)
        (MvPolynomial.X i * p - MvPolynomial.pderiv i p) := by
  rw [cliffordHermiteStep_apply, polynomialPosition_tmul, polynomialDirac_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialPartialDerivative_tmul]
  change _ - _ • (a ⊗ₜ[ℝ] _) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul]
  change (euclideanCliffordGenerator i * a) ⊗ₜ[ℝ] _ - (euclideanCliffordGenerator i * a) ⊗ₜ[ℝ] _ = _
  rw [← TensorProduct.tmul_sub]

/-- The right step on a pure tensor: `(a ⊗ p)(x − ∂) = ∑ᵢ aeᵢ ⊗ (xᵢp − ∂ᵢp)`. -/
theorem rightCliffordHermiteStep_tmul (a : EuclideanCliffordAlgebra m) (p : MvPolynomial (Fin m) ℝ) :
    rightCliffordHermiteStep m (CliffordPolynomial.tmul a p) =
      ∑ i, CliffordPolynomial.tmul (a * euclideanCliffordGenerator i)
        (MvPolynomial.X i * p - MvPolynomial.pderiv i p) := by
  rw [rightCliffordHermiteStep_apply, polynomialRightPosition_eq_sum, polynomialRightDirac_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialCoordinateMultiplication_tmul, polynomialRightMul_tmul, polynomialPartialDerivative_tmul,
    polynomialRightMul_tmul]
  change (a * euclideanCliffordGenerator i) ⊗ₜ[ℝ] _ - (a * euclideanCliffordGenerator i) ⊗ₜ[ℝ] _ = _
  rw [← TensorProduct.tmul_sub]

/-- `∂ᵢ(xⱼ p) = xⱼ ∂ᵢp + δᵢⱼ p`. -/
theorem mvPolynomial_pderiv_X_mul (i j : Fin m) (p : MvPolynomial (Fin m) ℝ) :
    MvPolynomial.pderiv i (MvPolynomial.X j * p) =
      MvPolynomial.X j * MvPolynomial.pderiv i p + (if i = j then p else 0) := by
  classical
  rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul]
  split_ifs with h
  · subst h; simp [add_comm]
  · simp [Ne.symm h]

/-- **The left and right Hermite steps commute** ([BS01, §5], p. 11): `(x − ∂)(F(x − ∂)) =
((x − ∂)F)(x − ∂)`, i.e. `x` and `∂` acting from the left commute with `x` and `∂` acting from
the right. -/
theorem cliffordHermiteStep_comm_rightCliffordHermiteStep :
    cliffordHermiteStep m ∘ₗ rightCliffordHermiteStep m =
      rightCliffordHermiteStep m ∘ₗ cliffordHermiteStep m := by
  refine TensorProduct.ext' fun a p => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change cliffordHermiteStep m (rightCliffordHermiteStep m (CliffordPolynomial.tmul a p)) =
    rightCliffordHermiteStep m (cliffordHermiteStep m (CliffordPolynomial.tmul a p))
  rw [rightCliffordHermiteStep_tmul, cliffordHermiteStep_tmul, map_sum, map_sum]
  simp only [cliffordHermiteStep_tmul, rightCliffordHermiteStep_tmul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  congr 1
  simp only [mul_sub, map_sub, mvPolynomial_pderiv_X_mul, mvPolynomial_pderiv_comm i j]
  split_ifs with h1 h2 h2
  · subst h1; ring
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · ring

/-- `(x − ∂)^p(F(x − ∂)^q) = ((x − ∂)^p F)(x − ∂)^q`. -/
theorem cliffordHermite_rightCliffordHermite (p q : ℕ) (f : CliffordPolynomial m) :
    cliffordHermite p (rightCliffordHermite q f) = rightCliffordHermite q (cliffordHermite p f) := by
  have hc : Commute (cliffordHermiteStep m) (rightCliffordHermiteStep m) :=
    cliffordHermiteStep_comm_rightCliffordHermiteStep
  simp only [cliffordHermite, rightCliffordHermite, ← mul_apply_eq_comp]
  rw [(hc.pow_pow p q).eq]

/-! ## The squares of the two steps agree -/

/-- Reversion commutes with multiplication by `|x|²`. -/
theorem polynomialReverse_polynomialRadiusSq (f : CliffordPolynomial m) :
    polynomialReverse (polynomialRadiusSq f) = polynomialRadiusSq (polynomialReverse f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
    change polynomialReverse (polynomialRadiusSq (CliffordPolynomial.tmul a p)) =
      polynomialRadiusSq (polynomialReverse (CliffordPolynomial.tmul a p))
    rw [polynomialRadiusSq_tmul, polynomialReverse_tmul, polynomialReverse_tmul, polynomialRadiusSq_tmul]
  | add f g hf hg =>
    have hadd : ∀ u v : CliffordPolynomial m,
        polynomialRadiusSq (u + v) = polynomialRadiusSq u + polynomialRadiusSq v :=
      fun u v => map_add polynomialRadiusSqLinearMap u v
    rw [hadd, map_add, hf, hg, map_add, hadd]

/-- Reversion commutes with the Euler operator. -/
theorem polynomialReverse_polynomialEuler (f : CliffordPolynomial m) :
    polynomialReverse (polynomialEuler f) = polynomialEuler (polynomialReverse f) := by
  rw [polynomialEuler_eq_sum, polynomialEuler_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialReverse_polynomialCoordinateMultiplication,
    polynomialReverse_polynomialPartialDerivative]

/-- **`(x − ∂)² = −|x|² + 2E + m − Δ`**, from `x² = −|x|²`, `∂x + x∂ = −2E − m` and `∂² = −Δ`. -/
theorem cliffordHermiteStep_cliffordHermiteStep (f : CliffordPolynomial m) :
    cliffordHermiteStep m (cliffordHermiteStep m f) =
      -polynomialRadiusSq f + ((2 : ℕ) • polynomialEuler f + m • f) - polynomialLaplacian f := by
  have ha := polynomialDirac_polynomialPosition_anticomm f
  have hP : polynomialPosition (polynomialPosition f - polynomialDirac f) =
      polynomialPosition (polynomialPosition f) - polynomialPosition (polynomialDirac f) :=
    map_sub polynomialPositionLinearMap _ _
  have hD : polynomialDirac (polynomialPosition f - polynomialDirac f) =
      polynomialDirac (polynomialPosition f) - polynomialDirac (polynomialDirac f) := by
    rw [← polynomialDiracLinearMap_apply, map_sub, polynomialDiracLinearMap_apply,
      polynomialDiracLinearMap_apply]
  rw [cliffordHermiteStep_apply, cliffordHermiteStep_apply, hP, hD, polynomialDirac_sq,
    polynomialRadiusSq_apply, eq_sub_of_add_eq ha]
  abel

/-- **`∂² = −Δ` on both sides, so the squares of the two steps agree** ([BS01, §5], p. 11):
`(x − ∂)²F = F(x − ∂)²`. -/
theorem cliffordHermiteStep_sq_eq (f : CliffordPolynomial m) :
    cliffordHermiteStep m (cliffordHermiteStep m f) =
      rightCliffordHermiteStep m (rightCliffordHermiteStep m f) := by
  have h1 : ∀ g, rightCliffordHermiteStep m g =
      polynomialReverse (cliffordHermiteStep m (polynomialReverse g)) := fun g => by
    rw [polynomialReverse_cliffordHermiteStep, polynomialReverse_polynomialReverse]
  rw [h1, h1, polynomialReverse_polynomialReverse,
    cliffordHermiteStep_cliffordHermiteStep (polynomialReverse f), map_sub, map_add, map_neg,
    map_add, map_nsmul, map_nsmul, polynomialReverse_polynomialRadiusSq,
    polynomialReverse_polynomialEuler, polynomialReverse_polynomialLaplacian,
    polynomialReverse_polynomialReverse, cliffordHermiteStep_cliffordHermiteStep]

/-- **Even powers move across**: `(x − ∂)^{p+2}F (x − ∂)^q = (x − ∂)^pF (x − ∂)^{q+2}`. -/
theorem rightCliffordHermite_cliffordHermite_add_two (p q : ℕ) (f : CliffordPolynomial m) :
    rightCliffordHermite q (cliffordHermite (p + 2) f) =
      rightCliffordHermite (q + 2) (cliffordHermite p f) := by
  rw [show p + 2 = p + 1 + 1 from rfl, cliffordHermite_succ_eq_step, cliffordHermite_succ_eq_step,
    cliffordHermiteStep_sq_eq, rightCliffordHermite, rightCliffordHermite, pow_add,
    mul_apply_eq_comp, pow_two, mul_apply_eq_comp]

/-! ## Realization -/

/-- Realization intertwines reversion: `(rev F)(y) = rev(F(y))`. -/
theorem cliffordPolynomialRealize_polynomialReverse (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialReverse F) y =
      CliffordAlgebra.reverse (cliffordPolynomialRealize m F y) :=
  (congrFun (smoothReverse_cliffordPolynomialRealize F) y).symm

/-- `(F x)(y) = F(y) y`. -/
theorem cliffordPolynomialRealize_polynomialRightPosition (F : CliffordPolynomial m)
    (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (polynomialRightPosition F) y =
      cliffordPolynomialRealize m F y * ιₘ y := by
  have h := polynomialReverse_polynomialRightPosition F
  rw [← polynomialReverse_polynomialReverse (polynomialRightPosition F), h,
    cliffordPolynomialRealize_polynomialReverse, cliffordPolynomialRealize_polynomialPosition,
    smoothPosition, CliffordAlgebra.reverse.map_mul, cliffordPolynomialRealize_polynomialReverse,
    CliffordAlgebra.reverse_reverse, CliffordAlgebra.reverse_ι]

/-- `((x − ∂)F)(y) = y F(y) − ∂F(y)`. -/
theorem cliffordPolynomialRealize_cliffordHermiteStep (F : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermiteStep m F) y =
      ιₘ y * cliffordPolynomialRealize m F y - smoothDirac (cliffordPolynomialRealize m F) y := by
  rw [cliffordHermiteStep_apply, map_sub, Pi.sub_apply, cliffordPolynomialRealize_polynomialPosition,
    smoothDirac_cliffordPolynomialRealize]
  rfl

/-- **`H_{2n,k}` is scalar**: `H_{2n,k}(y)` is a real multiple of `1`. -/
theorem cliffordHermiteRadial_two_mul_eq_algebraMap (k n : ℕ) (y : EuclideanPoint m) :
    ∃ c : ℝ, cliffordHermiteRadial m k (2 * n) y = algebraMap ℝ (EuclideanCliffordAlgebra m) c := by
  refine ⟨∑ i ∈ Finset.range (2 * n / 2 + 1), hermiteCoeff (m + 2 * k) (2 * n % 2) (2 * n / 2) i *
    (-euclideanNormSq y) ^ i, ?_⟩
  rw [cliffordHermiteRadial, hermiteRadial, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, show 2 * n % 2 = 0 by omega, add_zero,
    ι_pow_two_mul_eq_algebraMap, map_mul]

/-- `H_{2n,k}(y)` commutes with every element. -/
theorem cliffordHermiteRadial_two_mul_mul_comm (k n : ℕ) (y : EuclideanPoint m)
    (a : EuclideanCliffordAlgebra m) :
    cliffordHermiteRadial m k (2 * n) y * a = a * cliffordHermiteRadial m k (2 * n) y := by
  obtain ⟨c, hc⟩ := cliffordHermiteRadial_two_mul_eq_algebraMap k n y
  rw [hc, Algebra.commutes]

/-! ## The radial Hermite sums -/

/-- The even Hermite sum is `h(x) f` with `h = hermiteRadial (m + 2k) (2p)`. -/
theorem hermiteEvenSum_eq_aeval (k p : ℕ) (f : CliffordPolynomial m) :
    hermiteEvenSum m k p f =
      Polynomial.aeval (polynomialPositionLinearMap (n := m)) (hermiteRadial (m + 2 * k) (2 * p)) f := by
  rw [hermiteRadial, aeval_polynomialPosition_sum, show 2 * p / 2 = p by omega,
    show 2 * p % 2 = 0 by omega, hermiteEvenSum]
  simp only [add_zero, hermiteCoeff_eq_hermiteCoeff_add m k]

/-- The odd Hermite sum is `h(x) f` with `h = hermiteRadial (m + 2k) (2p + 1)`. -/
theorem hermiteOddSum_eq_aeval (k p : ℕ) (f : CliffordPolynomial m) :
    hermiteOddSum m k p f =
      Polynomial.aeval (polynomialPositionLinearMap (n := m)) (hermiteRadial (m + 2 * k) (2 * p + 1)) f := by
  rw [hermiteRadial, aeval_polynomialPosition_sum, show (2 * p + 1) / 2 = p by omega,
    show (2 * p + 1) % 2 = 1 by omega, hermiteOddSum]
  simp only [hermiteCoeff_succ_eq_hermiteCoeff_add m k]

/-- `(∑ c_k(p, i) x^{2i} f)(y) = H_{2p,k}(y) f(y)`. -/
theorem cliffordPolynomialRealize_hermiteEvenSum (k p : ℕ) (f : CliffordPolynomial m)
    (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (hermiteEvenSum m k p f) y =
      cliffordHermiteRadial m k (2 * p) y * cliffordPolynomialRealize m f y := by
  rw [hermiteEvenSum_eq_aeval, cliffordPolynomialRealize_aeval_polynomialPosition]
  rfl

/-- `(∑ c_{k+1}(p, i) x^{2i+1} f)(y) = H_{2p+1,k}(y) f(y)`. -/
theorem cliffordPolynomialRealize_hermiteOddSum (k p : ℕ) (f : CliffordPolynomial m)
    (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (hermiteOddSum m k p f) y =
      cliffordHermiteRadial m k (2 * p + 1) y * cliffordPolynomialRealize m f y := by
  rw [hermiteOddSum_eq_aeval, cliffordPolynomialRealize_aeval_polynomialPosition]
  rfl

/-- `H_{2p,k}` is the realization of the even sum on `1`. -/
theorem cliffordHermiteRadial_two_mul_eq_realize (k p : ℕ) :
    cliffordHermiteRadial m k (2 * p) =
      cliffordPolynomialRealize m (hermiteEvenSum m k p (CliffordPolynomial.ofClifford 1)) :=
  funext fun y => by
    rw [cliffordPolynomialRealize_hermiteEvenSum, cliffordPolynomialRealize_ofClifford_one, mul_one]

/-- `H_{2p+1,k}` is the realization of the odd sum on `1`. -/
theorem cliffordHermiteRadial_two_mul_add_one_eq_realize (k p : ℕ) :
    cliffordHermiteRadial m k (2 * p + 1) =
      cliffordPolynomialRealize m (hermiteOddSum m k p (CliffordPolynomial.ofClifford 1)) :=
  funext fun y => by
    rw [cliffordPolynomialRealize_hermiteOddSum, cliffordPolynomialRealize_ofClifford_one, mul_one]

/-- **`H_{2p+1,k}(y) = y H̃_{2p,k}(y)`**, `H̃_{2p,k} = H_{2p,k+1}` ([DSS92, III.1.2.4,
Corollary (i), p. 309]; [BS01, §5], p. 12). -/
theorem cliffordHermiteRadial_two_mul_add_one (k p : ℕ) (y : EuclideanPoint m) :
    cliffordHermiteRadial m k (2 * p + 1) y = ιₘ y * cliffordHermiteRadial m (k + 1) (2 * p) y := by
  rw [cliffordHermiteRadial_two_mul_add_one_eq_realize, hermiteOddSum_eq_polynomialPosition,
    cliffordPolynomialRealize_polynomialPosition, smoothPosition,
    cliffordPolynomialRealize_hermiteEvenSum, cliffordPolynomialRealize_ofClifford_one, mul_one]

/-- `D(x^{2i+2}f) = x^{2i+2}Df − (2i + 2) x^{2i+1}f`, for every polynomial `f`. -/
theorem polynomialDirac_polynomialPositionPower_two_mul_add_two (i : ℕ) (f : CliffordPolynomial m) :
    polynomialDirac (polynomialPositionPower (2 * i + 2) f) =
      polynomialPositionPower (2 * i + 2) (polynomialDirac f) -
        (2 * (i : ℝ) + 2) • polynomialPositionPower (2 * i + 1) f := by
  induction i with
  | zero =>
    simp only [Nat.mul_zero, zero_add, polynomialPositionPower_succ, polynomialPositionPower_zero]
    rw [polynomialDirac_polynomialPosition_polynomialPosition]
    norm_num
  | succ i ih =>
    rw [show 2 * (i + 1) + 2 = 2 * i + 2 + 1 + 1 by ring, show 2 * (i + 1) + 1 = 2 * i + 2 + 1 by ring]
    simp only [polynomialPositionPower_succ] at ih ⊢
    rw [polynomialDirac_polynomialPosition_polynomialPosition, ih]
    simp only [polynomialPosition, map_sub, map_smul]
    push_cast
    module

/-- `D(∑ c_k(p, i) x^{2i} f) = ∑ c_k(p, i) x^{2i} Df − ∑_{i < p} (2i + 2) c_k(p, i + 1) x^{2i+1} f`. -/
theorem polynomialDirac_hermiteEvenSum (k p : ℕ) (f : CliffordPolynomial m) :
    polynomialDirac (hermiteEvenSum m k p f) =
      hermiteEvenSum m k p (polynomialDirac f) -
        ∑ i ∈ Finset.range p, (hermiteCoeff m k p (i + 1) * (2 * (i : ℝ) + 2)) •
          polynomialPositionPower (2 * i + 1) f := by
  rw [hermiteEvenSum, hermiteEvenSum, ← polynomialDiracLinearMap_apply, map_sum,
    Finset.sum_range_succ', Finset.sum_range_succ' (fun i => hermiteCoeff m k p i •
      polynomialPositionPower (2 * i) (polynomialDirac f))]
  simp only [map_smul, polynomialDiracLinearMap_apply, Nat.mul_zero, polynomialPositionPower_zero,
    show ∀ i : ℕ, 2 * (i + 1) = 2 * i + 2 from fun i => by ring,
    polynomialDirac_polynomialPositionPower_two_mul_add_two, smul_sub, Finset.sum_sub_distrib, smul_smul]
  abel

/-- The odd sum split by `c_{k+1}(p, i) = c_k(p, i) + (2i + 2) c_k(p, i + 1)`. -/
theorem hermiteOddSum_eq_sum_add_sum (k p : ℕ) (f : CliffordPolynomial m) :
    hermiteOddSum m k p f =
      ∑ i ∈ Finset.range (p + 1), hermiteCoeff m k p i • polynomialPositionPower (2 * i + 1) f +
        ∑ i ∈ Finset.range p, (hermiteCoeff m k p (i + 1) * (2 * (i : ℝ) + 2)) •
          polynomialPositionPower (2 * i + 1) f := by
  rw [hermiteOddSum]
  simp only [hermiteCoeff_succ_k, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_range_succ, hermiteCoeff_of_lt (Nat.lt_succ_self p), mul_zero, zero_smul, add_zero]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

/-- **`(x − ∂)(H_{2p,k} f) = H_{2p+1,k} f − H_{2p,k} ∂f`**, for every polynomial `f`. -/
theorem cliffordHermiteStep_hermiteEvenSum_eq (k p : ℕ) (f : CliffordPolynomial m) :
    cliffordHermiteStep m (hermiteEvenSum m k p f) =
      hermiteOddSum m k p f - hermiteEvenSum m k p (polynomialDirac f) := by
  rw [cliffordHermiteStep_apply, polynomialDirac_hermiteEvenSum, hermiteOddSum_eq_sum_add_sum]
  have hP : polynomialPosition (hermiteEvenSum m k p f) =
      ∑ i ∈ Finset.range (p + 1), hermiteCoeff m k p i • polynomialPositionPower (2 * i + 1) f := by
    rw [hermiteEvenSum, polynomialPosition, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, polynomialPositionPower_succ]
    rfl
  rw [hP]
  abel

/-- **`(x − ∂)(H_{2p,k} f)(y) = H_{2p+1,k}(y) f(y) − H_{2p,k}(y) ∂f(y)`**, realized. -/
theorem cliffordPolynomialRealize_cliffordHermiteStep_hermiteEvenSum (k p : ℕ)
    (f : CliffordPolynomial m) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermiteStep m (hermiteEvenSum m k p f)) y =
      cliffordHermiteRadial m k (2 * p + 1) y * cliffordPolynomialRealize m f y -
        cliffordHermiteRadial m k (2 * p) y * cliffordPolynomialRealize m (polynomialDirac f) y := by
  rw [cliffordHermiteStep_hermiteEvenSum_eq, map_sub, Pi.sub_apply,
    cliffordPolynomialRealize_hermiteOddSum, cliffordPolynomialRealize_hermiteEvenSum]

/-- **`(x − ∂)H_{2p,k} = H_{2p+1,k}`** as functions ([BS01, §5], p. 12): with `∂` acting on the
scalar function `H_{2p,k}`. -/
theorem ι_mul_cliffordHermiteRadial_sub_smoothDirac (k p : ℕ) :
    (fun y => ιₘ y * cliffordHermiteRadial m k (2 * p) y -
        smoothDirac (cliffordHermiteRadial m k (2 * p)) y) =
      cliffordHermiteRadial m k (2 * p + 1) := by
  funext y
  rw [cliffordHermiteRadial_two_mul_eq_realize, ← cliffordPolynomialRealize_cliffordHermiteStep,
    cliffordPolynomialRealize_cliffordHermiteStep_hermiteEvenSum, polynomialDirac_ofClifford,
    map_zero, Pi.zero_apply, mul_zero, sub_zero, cliffordPolynomialRealize_ofClifford_one, mul_one]

/-! ## The Gaussian and the right Dirac operator -/

/-- `e^{−|x|²/2} F` is smooth. -/
theorem cliffordSmooth_gaussian_smul_realize (F : CliffordPolynomial m) :
    CliffordSmooth (fun y => gaussian y • cliffordPolynomialRealize m F y) := by
  have he : cliffordCoordinates (fun y => gaussian y • cliffordPolynomialRealize m F y) =
      fun y => gaussian y • cliffordCoordinates (cliffordPolynomialRealize m F) y := by
    funext y
    simp [cliffordCoordinates]
  rw [cliffordSmooth_iff, he]
  exact contDiff_gaussian.smul (cliffordPolynomialRealize_smooth F)

/-- **`(e F)(−∂) = e (F x − F∂)`**: one right step on the Gaussian times a polynomial. -/
theorem neg_smoothRightDirac_gaussian_smul_realize (F : CliffordPolynomial m) :
    -smoothRightDirac (fun y => gaussian y • cliffordPolynomialRealize m F y) =
      fun y => gaussian y • cliffordPolynomialRealize m (rightCliffordHermiteStep m F) y := by
  funext x
  have hrev : smoothReverse (fun y => gaussian y • cliffordPolynomialRealize m F y) =
      fun y => gaussian y • cliffordPolynomialRealize m (polynomialReverse F) y := by
    funext y
    rw [cliffordPolynomialRealize_polynomialReverse]
    exact map_smul CliffordAlgebra.reverse _ _
  have hd := (cliffordSmooth_gaussian_smul_realize F).differentiable_cliffordCoordinates x
  have hd' := (cliffordPolynomialRealize_smooth (polynomialReverse F)).differentiable_cliffordCoordinates x
  rw [Pi.neg_apply, smoothRightDirac_apply_eq_reverse hd, hrev, smoothDirac_gaussian_smul hd',
    show smoothDirac (cliffordPolynomialRealize m (polynomialReverse F)) x -
        ιₘ x * cliffordPolynomialRealize m (polynomialReverse F) x =
      -cliffordPolynomialRealize m (cliffordHermiteStep m (polynomialReverse F)) x by
      rw [cliffordPolynomialRealize_cliffordHermiteStep, neg_sub],
    smul_neg, map_neg, map_smul, neg_neg, ← cliffordPolynomialRealize_polynomialReverse,
    polynomialReverse_cliffordHermiteStep, polynomialReverse_polynomialReverse]

/-- **`(e F)(−∂)^s = e F(x − ∂)^s`**, the right form of Rodrigues' formula. -/
theorem iterate_neg_smoothRightDirac_gaussian_smul_realize (F : CliffordPolynomial m) (s : ℕ) :
    (fun h => -smoothRightDirac h)^[s] (fun y => gaussian y • cliffordPolynomialRealize m F y) =
      fun y => gaussian y • cliffordPolynomialRealize m (rightCliffordHermite s F) y := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, neg_smoothRightDirac_gaussian_smul_realize,
      rightCliffordHermite_succ]

/-- **`(−∂)(e F) = e (x − ∂)F`**: one left step on the Gaussian times a polynomial. -/
theorem neg_smoothDirac_gaussian_smul_realize (F : CliffordPolynomial m) :
    -smoothDirac (fun y => gaussian y • cliffordPolynomialRealize m F y) =
      fun y => gaussian y • cliffordPolynomialRealize m (cliffordHermiteStep m F) y := by
  have h := gaussian_smul_realize_cliffordHermite F 1
  rw [Function.iterate_one, show cliffordHermite 1 F = cliffordHermiteStep m F by
    rw [cliffordHermite_succ_eq_step, cliffordHermite_zero]] at h
  exact h.symm

/-! ## The two-sided Hermite wavelets -/

/-- **The two-sided Hermite wavelets** `ψ_{p,q,k} = (−∂)^p (e^{−|x|²/2} P_k) (−∂)^q` of
[BS01, §5], p. 11: `p` left and `q` right Dirac derivatives of the Gaussian times `P`. -/
def twoSidedHermiteWavelet (P : CliffordPolynomial m) (p q : ℕ) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  (fun h => -smoothRightDirac h)^[q]
    ((fun h => -smoothDirac h)^[p] (fun y => gaussian y • cliffordPolynomialRealize m P y))

variable (m) in
/-- **The polynomial `H̃_{n,k}`** of [BS01, §5], p. 12: `H̃_{n,k} = H_{n,k+1}`, the radial Hermite
polynomial of `ℝ^{m+2k+2}` in the vector variable of `ℝᵐ`, so that `H_{2n+1,k} = x H̃_{2n,k}`
(`cliffordHermiteRadial_two_mul_add_one`). -/
def cliffordHermiteTilde (k n : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cliffordHermiteRadial m (k + 1) n x

/-- **The wavelets in closed form**: `ψ_{p,q} = e^{−|x|²/2} ((x − ∂)^p P)(x − ∂)^q`, for every
Clifford polynomial `P`. -/
theorem twoSidedHermiteWavelet_eq (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P p q = fun y =>
      gaussian y • cliffordPolynomialRealize m (rightCliffordHermite q (cliffordHermite p P)) y := by
  rw [twoSidedHermiteWavelet, ← gaussian_smul_realize_cliffordHermite,
    iterate_neg_smoothRightDirac_gaussian_smul_realize]

/-- **The left and right operators commute** ([BS01, §5], p. 11):
`(−∂)^p[(e P)(−∂)^q] = [(−∂)^p(e P)](−∂)^q = ψ_{p,q}`. -/
theorem iterate_neg_smoothDirac_iterate_neg_smoothRightDirac (P : CliffordPolynomial m) (p q : ℕ) :
    (fun h => -smoothDirac h)^[p]
        ((fun h => -smoothRightDirac h)^[q] (fun y => gaussian y • cliffordPolynomialRealize m P y)) =
      twoSidedHermiteWavelet P p q := by
  rw [iterate_neg_smoothRightDirac_gaussian_smul_realize, ← gaussian_smul_realize_cliffordHermite,
    twoSidedHermiteWavelet_eq, cliffordHermite_rightCliffordHermite]

/-- `(x − ∂)²F = F(x − ∂)²`, as the second Hermite polynomials. -/
theorem cliffordHermite_two_eq_rightCliffordHermite_two (F : CliffordPolynomial m) :
    cliffordHermite 2 F = rightCliffordHermite 2 F := by
  rw [show 2 = 0 + 1 + 1 from rfl, cliffordHermite_succ_eq_step, cliffordHermite_succ_eq_step,
    rightCliffordHermite_succ, rightCliffordHermite_succ, cliffordHermite_zero, rightCliffordHermite_zero,
    cliffordHermiteStep_sq_eq]

/-- **`(−∂)² = −Δ` on the left** on the Gaussian times a polynomial. -/
theorem iterate_two_neg_smoothDirac_gaussian_smul_realize (F : CliffordPolynomial m) :
    (fun h => -smoothDirac h)^[2] (fun y => gaussian y • cliffordPolynomialRealize m F y) =
      -smoothLaplacian (fun y => gaussian y • cliffordPolynomialRealize m F y) := by
  rw [show 2 = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
    show (-smoothDirac (fun y => gaussian y • cliffordPolynomialRealize m F y)) =
      (-1 : ℝ) • smoothDirac (fun y => gaussian y • cliffordPolynomialRealize m F y) from
      (neg_one_smul ℝ _).symm,
    smoothDirac_real_smul, neg_one_smul, neg_neg, smoothDirac_sq (cliffordSmooth_gaussian_smul_realize F)]

/-- **`∂² = −Δ` on both sides** ([BS01, §5], p. 11): `(−∂)²(e F) = (e F)(−∂)² = −Δ(e F)`. -/
theorem iterate_two_neg_smoothRightDirac_gaussian_smul_realize (F : CliffordPolynomial m) :
    (fun h => -smoothRightDirac h)^[2] (fun y => gaussian y • cliffordPolynomialRealize m F y) =
      (fun h => -smoothDirac h)^[2] (fun y => gaussian y • cliffordPolynomialRealize m F y) := by
  rw [iterate_neg_smoothRightDirac_gaussian_smul_realize, ← gaussian_smul_realize_cliffordHermite,
    cliffordHermite_two_eq_rightCliffordHermite_two]

/-- **Even powers move across** ([BS01, §5], p. 11): `ψ_{p+2,q} = ψ_{p,q+2}`. -/
theorem twoSidedHermiteWavelet_add_two (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (p + 2) q = twoSidedHermiteWavelet P p (q + 2) := by
  rw [twoSidedHermiteWavelet_eq, twoSidedHermiteWavelet_eq, rightCliffordHermite_cliffordHermite_add_two]

/-- `ψ_{p+2j,q} = ψ_{p,q+2j}`. -/
theorem twoSidedHermiteWavelet_add_two_mul (P : CliffordPolynomial m) (p q j : ℕ) :
    twoSidedHermiteWavelet P (p + 2 * j) q = twoSidedHermiteWavelet P p (q + 2 * j) := by
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    rw [show p + 2 * (j + 1) = p + 2 * j + 2 by ring, twoSidedHermiteWavelet_add_two, ih,
      show q + 2 + 2 * j = q + 2 * (j + 1) by ring]

/-! ## The wavelets on a two-sided monogenic -/

section Monogenic

variable {k : ℕ} {P : CliffordPolynomial m}

/-- `(P(x − ∂)^s)(y) = P(y) H_{s,k}(y)` for `P` homogeneous right monogenic of degree `k`. -/
theorem cliffordPolynomialRealize_rightCliffordHermite (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPr : PolynomialRightMonogenic P) (s : ℕ) (y : EuclideanPoint m) :
    cliffordPolynomialRealize m (rightCliffordHermite s P) y =
      cliffordPolynomialRealize m P y * cliffordHermiteRadial m k s y := by
  rw [rightCliffordHermite_eq_polynomialReverse, cliffordPolynomialRealize_polynomialReverse,
    ← cliffordHermiteRadial_mul_realize (polynomialReverse_mem_homogeneous hP)
      ((polynomialMonogenic_polynomialReverse_iff P).2 hPr),
    CliffordAlgebra.reverse.map_mul, reverse_cliffordHermiteRadial,
    cliffordPolynomialRealize_polynomialReverse, CliffordAlgebra.reverse_reverse]

/-- **`ψ_{n,0} = e^{−|x|²/2} H_{n,k} P_k`** for `P` homogeneous left monogenic of degree `k`
([BS01, §2], p. 5). -/
theorem twoSidedHermiteWavelet_right_zero (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) :
    twoSidedHermiteWavelet P n 0 =
      fun y => gaussian y • (cliffordHermiteRadial m k n y * cliffordPolynomialRealize m P y) := by
  rw [twoSidedHermiteWavelet_eq]
  funext y
  rw [rightCliffordHermite_zero, cliffordHermiteRadial_mul_realize hP hPm]

/-- **`ψ_{0,n} = e^{−|x|²/2} P_k H_{n,k}`** for `P` homogeneous right monogenic of degree `k`. -/
theorem twoSidedHermiteWavelet_left_zero (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPr : PolynomialRightMonogenic P) (n : ℕ) :
    twoSidedHermiteWavelet P 0 n =
      fun y => gaussian y • (cliffordPolynomialRealize m P y * cliffordHermiteRadial m k n y) := by
  rw [twoSidedHermiteWavelet_eq]
  funext y
  rw [cliffordHermite_zero, cliffordPolynomialRealize_rightCliffordHermite hP hPr]

/-- **The one-sided Hermite wavelets** ([BS01, §2], p. 5):
`e^{|x|²/2} ((−∂)ⁿ(e^{−|x|²/2} P_k))(x) = H_{n,k}(x) P_k(x)` for `P` homogeneous left monogenic. -/
theorem exp_smul_iterate_neg_smoothDirac_gaussian_smul_realize
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (x : EuclideanPoint m) :
    Real.exp (euclideanNormSq x / 2) •
        ((fun h => -smoothDirac h)^[n] (fun y => gaussian y • cliffordPolynomialRealize m P y)) x =
      cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x := by
  rw [← gaussian_smul_realize_cliffordHermite, smul_smul, gaussian, ← Real.exp_add,
    show euclideanNormSq x / 2 + -euclideanNormSq x / 2 = 0 by ring, Real.exp_zero, one_smul,
    cliffordHermiteRadial_mul_realize hP hPm]

/-- **`ψ_{n,k} = e^{−|x|²/2} H_{n,k} P_k = (−1)ⁿ ∂ⁿ(e^{−|x|²/2} P_k)`** ([BS01, §2], p. 5). -/
theorem gaussian_smul_cliffordHermiteRadial_mul_realize (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) :
    (fun y => gaussian y • (cliffordHermiteRadial m k n y * cliffordPolynomialRealize m P y)) =
      ((-1 : ℝ) ^ n) • smoothDirac^[n] (fun y => gaussian y • cliffordPolynomialRealize m P y) := by
  rw [← twoSidedHermiteWavelet_right_zero hP hPm, twoSidedHermiteWavelet, Function.iterate_zero_apply,
    iterate_neg_smoothDirac]

/-! ### Case A: `p` and `q` even -/

/-- **Case A** ([BS01, §5], p. 12): `ψ_{2p,2q,k} = ψ_{2p+2q,0,k} = ψ_{0,2p+2q,k} = (−∂)^{2p+2q}(e P_k)`,
for every `P`. -/
theorem twoSidedHermiteWavelet_two_mul_two_mul (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p) (2 * q) = twoSidedHermiteWavelet P (2 * (p + q)) 0 ∧
      twoSidedHermiteWavelet P (2 * (p + q)) 0 = twoSidedHermiteWavelet P 0 (2 * (p + q)) ∧
      twoSidedHermiteWavelet P (2 * (p + q)) 0 =
        (fun h => -smoothDirac h)^[2 * (p + q)]
          (fun y => gaussian y • cliffordPolynomialRealize m P y) := by
  refine ⟨?_, ?_, rfl⟩
  · have h := twoSidedHermiteWavelet_add_two_mul P (2 * p) 0 q
    rw [zero_add] at h
    rw [← h, mul_add]
  · have h := twoSidedHermiteWavelet_add_two_mul P 0 0 (p + q)
    rwa [zero_add] at h

/-- **Case A, closed form** ([BS01, §5], p. 12): `ψ_{2p,2q,k} = e^{−|x|²/2} H_{2p+2q,k} P_k`. -/
theorem twoSidedHermiteWavelet_two_mul_two_mul_eq (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p) (2 * q) = fun y =>
      gaussian y • (cliffordHermiteRadial m k (2 * (p + q)) y * cliffordPolynomialRealize m P y) := by
  rw [(twoSidedHermiteWavelet_two_mul_two_mul P p q).1, twoSidedHermiteWavelet_right_zero hP hPm]

/-! ### Case B: `p` odd, `q` even -/

/-- **Case B** ([BS01, §5], p. 12): `ψ_{2p+1,2q,k} = ψ_{2n+1,0,k} = ψ_{1,2n,k} = (−∂)ψ_{0,2n,k}`,
`n = p + q`, for every `P`. -/
theorem twoSidedHermiteWavelet_two_mul_add_one_two_mul (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p + 1) (2 * q) = twoSidedHermiteWavelet P (2 * (p + q) + 1) 0 ∧
      twoSidedHermiteWavelet P (2 * (p + q) + 1) 0 = twoSidedHermiteWavelet P 1 (2 * (p + q)) ∧
      -smoothDirac (twoSidedHermiteWavelet P 0 (2 * (p + q))) =
        twoSidedHermiteWavelet P 1 (2 * (p + q)) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := twoSidedHermiteWavelet_add_two_mul P (2 * p + 1) 0 q
    rw [zero_add] at h
    rw [← h, show 2 * p + 1 + 2 * q = 2 * (p + q) + 1 by ring]
  · have h := twoSidedHermiteWavelet_add_two_mul P 1 0 (p + q)
    rw [zero_add] at h
    rw [← h, add_comm]
  · have h := iterate_neg_smoothDirac_iterate_neg_smoothRightDirac P 1 (2 * (p + q))
    rw [Function.iterate_one] at h
    rw [← h, twoSidedHermiteWavelet, Function.iterate_zero_apply]

/-- **Case B, closed forms** ([BS01, §5], p. 12): `ψ_{2n+1,0,k} = e(x − ∂)H_{2n,k} P_k =
e H_{2n+1,k} P_k = e H̃_{2n,k} x P_k`, for `P` homogeneous left monogenic of degree `k`. -/
theorem twoSidedHermiteWavelet_two_mul_add_one_zero_eq (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) :
    twoSidedHermiteWavelet P (2 * n + 1) 0 = (fun y => gaussian y •
        ((ιₘ y * cliffordHermiteRadial m k (2 * n) y -
          smoothDirac (cliffordHermiteRadial m k (2 * n)) y) * cliffordPolynomialRealize m P y)) ∧
      twoSidedHermiteWavelet P (2 * n + 1) 0 = (fun y => gaussian y •
        (cliffordHermiteRadial m k (2 * n + 1) y * cliffordPolynomialRealize m P y)) ∧
      twoSidedHermiteWavelet P (2 * n + 1) 0 = (fun y => gaussian y •
        (cliffordHermiteTilde m k (2 * n) y * ιₘ y * cliffordPolynomialRealize m P y)) := by
  refine ⟨?_, twoSidedHermiteWavelet_right_zero hP hPm _, ?_⟩
  · rw [twoSidedHermiteWavelet_right_zero hP hPm]
    funext y
    rw [← ι_mul_cliffordHermiteRadial_sub_smoothDirac k n]
  · rw [twoSidedHermiteWavelet_right_zero hP hPm]
    funext y
    rw [cliffordHermiteRadial_two_mul_add_one, cliffordHermiteTilde,
      cliffordHermiteRadial_two_mul_mul_comm]

/-- **`H_{2n+1,k} = H̃_{2n,k} x = x H̃_{2n,k}`** ([BS01, §5], pp. 12–13). -/
theorem cliffordHermiteRadial_two_mul_add_one_eq_tilde (k n : ℕ) (y : EuclideanPoint m) :
    cliffordHermiteRadial m k (2 * n + 1) y = cliffordHermiteTilde m k (2 * n) y * ιₘ y ∧
      cliffordHermiteRadial m k (2 * n + 1) y = ιₘ y * cliffordHermiteTilde m k (2 * n) y := by
  rw [cliffordHermiteRadial_two_mul_add_one, cliffordHermiteTilde, cliffordHermiteRadial_two_mul_mul_comm]
  exact ⟨rfl, rfl⟩

/-! ### Case C: `p` even, `q` odd -/

/-- **Case C** ([BS01, §5], p. 13): `ψ_{2p,2q+1,k} = ψ_{2n,1,k} = ψ_{0,2n+1,k} = ψ_{0,2n,k}(−∂)`,
`n = p + q`, for every `P`. -/
theorem twoSidedHermiteWavelet_two_mul_two_mul_add_one (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p) (2 * q + 1) = twoSidedHermiteWavelet P (2 * (p + q)) 1 ∧
      twoSidedHermiteWavelet P (2 * (p + q)) 1 = twoSidedHermiteWavelet P 0 (2 * (p + q) + 1) ∧
      twoSidedHermiteWavelet P 0 (2 * (p + q) + 1) =
        -smoothRightDirac (twoSidedHermiteWavelet P 0 (2 * (p + q))) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := twoSidedHermiteWavelet_add_two_mul P (2 * p) 1 q
    rw [← mul_add] at h
    rw [h, add_comm]
  · have h := twoSidedHermiteWavelet_add_two_mul P 0 1 (p + q)
    rw [zero_add] at h
    rw [h, add_comm]
  · rw [twoSidedHermiteWavelet, twoSidedHermiteWavelet, Function.iterate_succ_apply']

/-- **Case C, closed forms** ([BS01, §5], p. 13): `ψ_{2n,1,k} = (e H_{2n,k} P_k)(−∂) =
e P_k H_{2n+1,k} = e H̃_{2n,k} P_k x`, for `P` homogeneous two-sided monogenic of degree `k`. -/
theorem twoSidedHermiteWavelet_two_mul_one_eq (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPt : PolynomialTwoSidedMonogenic P) (n : ℕ) :
    twoSidedHermiteWavelet P (2 * n) 1 = -smoothRightDirac (fun y => gaussian y •
        (cliffordHermiteRadial m k (2 * n) y * cliffordPolynomialRealize m P y)) ∧
      twoSidedHermiteWavelet P (2 * n) 1 = (fun y => gaussian y •
        (cliffordPolynomialRealize m P y * cliffordHermiteRadial m k (2 * n + 1) y)) ∧
      twoSidedHermiteWavelet P (2 * n) 1 = (fun y => gaussian y •
        (cliffordHermiteTilde m k (2 * n) y * cliffordPolynomialRealize m P y * ιₘ y)) := by
  have h1 : twoSidedHermiteWavelet P (2 * n) 1 = twoSidedHermiteWavelet P 0 (2 * n + 1) := by
    have h := (twoSidedHermiteWavelet_two_mul_two_mul_add_one P n 0).2.1
    rwa [add_zero] at h
  have h2 : twoSidedHermiteWavelet P (2 * n) 1 = fun y => gaussian y •
      (cliffordPolynomialRealize m P y * cliffordHermiteRadial m k (2 * n + 1) y) := by
    rw [h1, twoSidedHermiteWavelet_left_zero hP hPt.2]
  refine ⟨?_, h2, ?_⟩
  · rw [← twoSidedHermiteWavelet_right_zero hP hPt.1]
    rfl
  · rw [h2]
    funext y
    rw [(cliffordHermiteRadial_two_mul_add_one_eq_tilde k n y).1, cliffordHermiteTilde, ← mul_assoc,
      cliffordHermiteRadial_two_mul_mul_comm]

end Monogenic

/-! ### Case D: `p` and `q` odd -/

/-- **Case D** ([BS01, §5], p. 13): `ψ_{2p+1,2q+1,k} = ψ_{2n+1,1,k} = ψ_{1,2n+1,k} = (−∂)ψ_{0,2n+1,k}`,
`n = p + q`, for every `P`. -/
theorem twoSidedHermiteWavelet_two_mul_add_one_two_mul_add_one (P : CliffordPolynomial m) (p q : ℕ) :
    twoSidedHermiteWavelet P (2 * p + 1) (2 * q + 1) = twoSidedHermiteWavelet P (2 * (p + q) + 1) 1 ∧
      twoSidedHermiteWavelet P (2 * (p + q) + 1) 1 = twoSidedHermiteWavelet P 1 (2 * (p + q) + 1) ∧
      -smoothDirac (twoSidedHermiteWavelet P 0 (2 * (p + q) + 1)) =
        twoSidedHermiteWavelet P 1 (2 * (p + q) + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := twoSidedHermiteWavelet_add_two_mul P (2 * p + 1) 1 q
    rw [show 2 * p + 1 + 2 * q = 2 * (p + q) + 1 by ring, add_comm 1 (2 * q)] at h
    exact h.symm
  · have h := twoSidedHermiteWavelet_add_two_mul P 1 1 (p + q)
    rwa [add_comm 1 (2 * (p + q))] at h
  · have h := iterate_neg_smoothDirac_iterate_neg_smoothRightDirac P 1 (2 * (p + q) + 1)
    rw [Function.iterate_one] at h
    rw [← h, twoSidedHermiteWavelet, Function.iterate_zero_apply]

/-- **`H̃_{2n+1,k} = (x − ∂)H̃_{2n,k}`** as functions ([BS01, §5], p. 13). -/
theorem ι_mul_cliffordHermiteTilde_sub_smoothDirac (k n : ℕ) :
    (fun y => ιₘ y * cliffordHermiteTilde m k (2 * n) y -
        smoothDirac (cliffordHermiteTilde m k (2 * n)) y) =
      cliffordHermiteTilde m k (2 * n + 1) :=
  ι_mul_cliffordHermiteRadial_sub_smoothDirac (k + 1) n

section HarmonicGradient

variable {k : ℕ} {S : MvPolynomial (Fin m) ℝ}

/-- **Case D, the last step** ([BS01, §5], p. 13): `(−∂)(e H̃_{2n,k} P_k x) =
e((x − ∂)H̃_{2n,k} P_k x − (m − 2) H̃_{2n,k} P_k)` for `P_k = ∂S_{k+1}`, by the corrected second
fundamental formula `∂(P_k x) = (m − 2) P_k`. -/
theorem neg_smoothDirac_gaussian_smul_cliffordHermiteTilde_mul_harmonicGradient_mul
    (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) (n : ℕ) :
    -smoothDirac (fun y => gaussian y • (cliffordHermiteTilde m k (2 * n) y *
        cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y)) =
      fun y => gaussian y •
        ((ιₘ y * cliffordHermiteTilde m k (2 * n) y - smoothDirac (cliffordHermiteTilde m k (2 * n)) y) *
            cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y -
          ((m : ℝ) - 2) • (cliffordHermiteTilde m k (2 * n) y *
            cliffordPolynomialRealize m (harmonicGradient S) y)) := by
  have hfun : (fun y => gaussian y • (cliffordHermiteTilde m k (2 * n) y *
        cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y)) =
      fun y => gaussian y • cliffordPolynomialRealize m
        (hermiteEvenSum m (k + 1) n (polynomialRightPosition (harmonicGradient S))) y := by
    funext y
    rw [cliffordPolynomialRealize_hermiteEvenSum, cliffordPolynomialRealize_polynomialRightPosition,
      cliffordHermiteTilde, mul_assoc]
  rw [hfun, neg_smoothDirac_gaussian_smul_realize]
  funext y
  have hpt := congrFun (ι_mul_cliffordHermiteTilde_sub_smoothDirac (m := m) k n) y
  rw [hpt, cliffordPolynomialRealize_cliffordHermiteStep_hermiteEvenSum,
    polynomialDirac_polynomialRightPosition_harmonicGradient hS hΔ, map_smul, Pi.smul_apply,
    cliffordPolynomialRealize_polynomialRightPosition, cliffordHermiteTilde, cliffordHermiteTilde,
    mul_smul_comm, mul_assoc]

/-- **Case D, closed form** ([BS01, §5], p. 13): for `P_k = ∂S_{k+1}`,
`ψ_{2n+1,1,k} = (−∂)(e H̃_{2n,k} P_k x) = e((x − ∂)H̃_{2n,k} P_k x − (m − 2) H̃_{2n,k} P_k)`. -/
theorem twoSidedHermiteWavelet_two_mul_add_one_one_eq (hS : S.IsHomogeneous (k + 1))
    (hΔ : ScalarHarmonic S) (n : ℕ) :
    twoSidedHermiteWavelet (harmonicGradient S) (2 * n + 1) 1 =
        -smoothDirac (fun y => gaussian y • (cliffordHermiteTilde m k (2 * n) y *
          cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y)) ∧
      twoSidedHermiteWavelet (harmonicGradient S) (2 * n + 1) 1 = fun y => gaussian y •
        ((ιₘ y * cliffordHermiteTilde m k (2 * n) y - smoothDirac (cliffordHermiteTilde m k (2 * n)) y) *
            cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y -
          ((m : ℝ) - 2) • (cliffordHermiteTilde m k (2 * n) y *
            cliffordPolynomialRealize m (harmonicGradient S) y)) := by
  have hC := (twoSidedHermiteWavelet_two_mul_one_eq (harmonicGradient_mem_homogeneous hS)
    (polynomialTwoSidedMonogenic_harmonicGradient hΔ) n).2.2
  have h01 := (twoSidedHermiteWavelet_two_mul_two_mul_add_one (harmonicGradient S) n 0).2.1
  have hD := twoSidedHermiteWavelet_two_mul_add_one_two_mul_add_one (harmonicGradient S) n 0
  simp only [add_zero] at h01 hD
  have h1 : twoSidedHermiteWavelet (harmonicGradient S) (2 * n + 1) 1 =
      -smoothDirac (fun y => gaussian y • (cliffordHermiteTilde m k (2 * n) y *
        cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y)) := by
    rw [hD.2.1, ← hD.2.2, ← h01, hC]
  exact ⟨h1, h1.trans (neg_smoothDirac_gaussian_smul_cliffordHermiteTilde_mul_harmonicGradient_mul hS hΔ n)⟩

end HarmonicGradient

/-! ## The recurrence of `H_{n,k}` -/

/-- The even sum of order `p + 1`: `∑ c_k(p + 1, i) x^{2i} f =
x ∑ c_{k+2}(p, i) x^{2i+1} f + (m + 2k) ∑ c_{k+1}(p, i) x^{2i} f`. -/
theorem hermiteEvenSum_succ_eq (k p : ℕ) (f : CliffordPolynomial m) :
    hermiteEvenSum m k (p + 1) f =
      polynomialPosition (hermiteOddSum m (k + 1) p f) + ((m : ℝ) + 2 * k) • hermiteEvenSum m (k + 1) p f := by
  have hc : ∀ j : ℕ, hermiteCoeff m k (p + 1) (j + 1) =
      hermiteCoeff m (k + 1 + 1) p j + ((m : ℝ) + 2 * k) * hermiteCoeff m (k + 1) p (j + 1) := by
    intro j
    rw [hermiteCoeff_succ_succ, hermiteCoeff_succ_k m (k + 1), hermiteFactor]
    push_cast
    ring
  have h0 : hermiteCoeff m k (p + 1) 0 = ((m : ℝ) + 2 * k) * hermiteCoeff m (k + 1) p 0 := by
    rw [hermiteCoeff_succ_zero, hermiteFactor]
    push_cast
    ring
  have hL : hermiteEvenSum m k (p + 1) f =
      ∑ j ∈ Finset.range (p + 1), hermiteCoeff m k (p + 1) (j + 1) • polynomialPositionPower (2 * j + 2) f +
        hermiteCoeff m k (p + 1) 0 • f := by
    rw [hermiteEvenSum, Finset.sum_range_succ']
    simp only [Nat.mul_zero, polynomialPositionPower_zero, show ∀ j : ℕ, 2 * (j + 1) = 2 * j + 2 from
      fun j => by ring]
  have hO : polynomialPosition (hermiteOddSum m (k + 1) p f) =
      ∑ j ∈ Finset.range (p + 1), hermiteCoeff m (k + 1 + 1) p j • polynomialPositionPower (2 * j + 2) f := by
    rw [hermiteOddSum, polynomialPosition, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    rfl
  have hE : hermiteEvenSum m (k + 1) p f =
      ∑ j ∈ Finset.range (p + 1), hermiteCoeff m (k + 1) p (j + 1) • polynomialPositionPower (2 * j + 2) f +
        hermiteCoeff m (k + 1) p 0 • f := by
    rw [hermiteEvenSum, Finset.sum_range_succ']
    conv_rhs => rw [Finset.sum_range_succ, hermiteCoeff_of_lt (Nat.lt_succ_self p), zero_smul, add_zero]
    simp only [Nat.mul_zero, polynomialPositionPower_zero, show ∀ j : ℕ, 2 * (j + 1) = 2 * j + 2 from
      fun j => by ring]
  rw [hL, hO, hE, smul_add, Finset.smul_sum, smul_smul]
  simp only [hc, h0, add_smul, Finset.sum_add_distrib, smul_smul]
  abel

/-- **`H_{2n+2,k} = H̃_{2n+1,k} x + (m + 2k) H̃_{2n,k}`** ([BS01, §5], p. 14). -/
theorem cliffordHermiteRadial_two_mul_add_two (k n : ℕ) (y : EuclideanPoint m) :
    cliffordHermiteRadial m k (2 * n + 2) y =
      cliffordHermiteTilde m k (2 * n + 1) y * ιₘ y + ((m : ℝ) + 2 * k) • cliffordHermiteTilde m k (2 * n) y := by
  rw [show 2 * n + 2 = 2 * (n + 1) by ring, cliffordHermiteRadial_two_mul_eq_realize, hermiteEvenSum_succ_eq,
    map_add, map_smul, Pi.add_apply, Pi.smul_apply, cliffordPolynomialRealize_polynomialPosition,
    smoothPosition, cliffordPolynomialRealize_hermiteOddSum, cliffordPolynomialRealize_hermiteEvenSum,
    cliffordPolynomialRealize_ofClifford_one, mul_one, mul_one, cliffordHermiteTilde, cliffordHermiteTilde,
    cliffordHermiteRadial_two_mul_add_one (k + 1) n y, mul_assoc,
    cliffordHermiteRadial_two_mul_mul_comm (k + 1 + 1) n y (ιₘ y)]

/-- `x^{-1} = −x/|x|²`: `(x/|x|²) H_{2n+1,k}(x) = −H̃_{2n,k}(x)` for `x ≠ 0`. -/
theorem smul_ι_mul_cliffordHermiteRadial_two_mul_add_one {y : EuclideanPoint m} (hy : y ≠ 0) (k n : ℕ) :
    ((euclideanNormSq y)⁻¹ • ιₘ y) * cliffordHermiteRadial m k (2 * n + 1) y =
      -cliffordHermiteTilde m k (2 * n) y := by
  have hy' := euclideanNormSq_ne_zero hy
  rw [(cliffordHermiteRadial_two_mul_add_one_eq_tilde k n y).2, smul_mul_assoc, ← mul_assoc, ι_mul_ι_self,
    smul_mul_assoc, one_mul, smul_smul, show (euclideanNormSq y)⁻¹ * -euclideanNormSq y = -1 by
      field_simp, neg_one_smul]

/-- **The recurrence** ([BS01, §5], p. 14): for `x ≠ 0`,
`H_{2n+2,k}(x) = (x − ∂)H_{2n+1,k}(x) − 2k (x/|x|²) H_{2n+1,k}(x)` (the paper's `x/|x²|`, with
`|x²| = |x|²`). -/
theorem cliffordHermiteRadial_two_mul_add_two_eq_sub {y : EuclideanPoint m} (hy : y ≠ 0) (k n : ℕ) :
    cliffordHermiteRadial m k (2 * n + 2) y =
      ιₘ y * cliffordHermiteRadial m k (2 * n + 1) y - smoothDirac (cliffordHermiteRadial m k (2 * n + 1)) y -
        (2 * (k : ℝ)) • (((euclideanNormSq y)⁻¹ • ιₘ y) * cliffordHermiteRadial m k (2 * n + 1) y) := by
  have hfun : cliffordHermiteRadial m k (2 * n + 1) = cliffordPolynomialRealize m
      (hermiteEvenSum m (k + 1) n (polynomialPosition (CliffordPolynomial.ofClifford 1))) := by
    funext z
    rw [cliffordPolynomialRealize_hermiteEvenSum, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
      cliffordPolynomialRealize_ofClifford_one, mul_one,
      (cliffordHermiteRadial_two_mul_add_one_eq_tilde k n z).1,
      cliffordHermiteTilde]
  have hstep : ιₘ y * cliffordHermiteRadial m k (2 * n + 1) y -
        smoothDirac (cliffordHermiteRadial m k (2 * n + 1)) y =
      cliffordHermiteTilde m k (2 * n + 1) y * ιₘ y + (m : ℝ) • cliffordHermiteTilde m k (2 * n) y := by
    rw [hfun, ← cliffordPolynomialRealize_cliffordHermiteStep,
      cliffordPolynomialRealize_cliffordHermiteStep_hermiteEvenSum,
      polynomialDirac_polynomialPosition_of_homogeneous_monogenic
        (CliffordPolynomial.ofClifford_mem_degree_zero 1) (polynomialDirac_ofClifford 1),
      map_neg, map_nsmul, Pi.neg_apply, Pi.smul_apply, cliffordPolynomialRealize_polynomialPosition,
      smoothPosition, cliffordPolynomialRealize_ofClifford_one, mul_one, mul_neg, sub_neg_eq_add,
      ← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm, mul_one, cliffordHermiteTilde, cliffordHermiteTilde]
    push_cast
    rw [zero_add]
  rw [hstep, smul_ι_mul_cliffordHermiteRadial_two_mul_add_one hy, cliffordHermiteRadial_two_mul_add_two]
  module

section MonogenicRecurrence

variable {k : ℕ} {P : CliffordPolynomial m}

/-- **The chain of [BS01, §5], p. 14**: for `P` homogeneous left monogenic of degree `k`,
`e H_{2n+2,k} P_k = (−∂)^{2n+2}(e P_k) = (−∂)(e H̃_{2n,k} x P_k) =
e((x − ∂)H̃_{2n,k} x P_k + (m + 2k) H̃_{2n,k} P_k)`. -/
theorem iterate_neg_smoothDirac_two_mul_add_two_eq (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (n : ℕ) :
    (fun h => -smoothDirac h)^[2 * n + 2] (fun y => gaussian y • cliffordPolynomialRealize m P y) =
        (fun y => gaussian y • (cliffordHermiteRadial m k (2 * n + 2) y * cliffordPolynomialRealize m P y)) ∧
      (fun h => -smoothDirac h)^[2 * n + 2] (fun y => gaussian y • cliffordPolynomialRealize m P y) =
        -smoothDirac (fun y => gaussian y •
          (cliffordHermiteTilde m k (2 * n) y * (ιₘ y * cliffordPolynomialRealize m P y))) ∧
      -smoothDirac (fun y => gaussian y •
          (cliffordHermiteTilde m k (2 * n) y * (ιₘ y * cliffordPolynomialRealize m P y))) =
        fun y => gaussian y •
          ((ιₘ y * cliffordHermiteTilde m k (2 * n) y - smoothDirac (cliffordHermiteTilde m k (2 * n)) y) *
              (ιₘ y * cliffordPolynomialRealize m P y) +
            ((m : ℝ) + 2 * k) • (cliffordHermiteTilde m k (2 * n) y * cliffordPolynomialRealize m P y)) := by
  refine ⟨twoSidedHermiteWavelet_right_zero hP hPm (2 * n + 2), ?_, ?_⟩
  · have h := (twoSidedHermiteWavelet_two_mul_add_one_zero_eq hP hPm n).2.2
    rw [twoSidedHermiteWavelet, Function.iterate_zero_apply] at h
    rw [Function.iterate_succ_apply', h]
    simp only [mul_assoc]
  · have hfun : (fun y => gaussian y •
          (cliffordHermiteTilde m k (2 * n) y * (ιₘ y * cliffordPolynomialRealize m P y))) =
        fun y => gaussian y • cliffordPolynomialRealize m
          (hermiteEvenSum m (k + 1) n (polynomialPosition P)) y := by
      funext y
      rw [cliffordPolynomialRealize_hermiteEvenSum, cliffordPolynomialRealize_polynomialPosition,
        cliffordHermiteTilde]
      rfl
    rw [hfun, neg_smoothDirac_gaussian_smul_realize]
    funext y
    have hpt := congrFun (ι_mul_cliffordHermiteTilde_sub_smoothDirac (m := m) k n) y
    rw [hpt, cliffordPolynomialRealize_cliffordHermiteStep_hermiteEvenSum,
      polynomialDirac_polynomialPosition_of_homogeneous_monogenic hP hPm, map_neg, map_nsmul,
      Pi.neg_apply, Pi.smul_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
      mul_neg, sub_neg_eq_add, ← Nat.cast_smul_eq_nsmul ℝ, mul_smul_comm, cliffordHermiteTilde,
      cliffordHermiteTilde, show ((2 * k + m : ℕ) : ℝ) = (m : ℝ) + 2 * k by push_cast; ring]

end MonogenicRecurrence

/-! ## The first polynomials -/

/-- The radial Hermite polynomials up to order four, evaluated at `x`. -/
theorem aeval_ι_hermiteRadial_le_four (N : ℕ) (x : EuclideanPoint m) :
    Polynomial.aeval (ιₘ x) (hermiteRadial N 0) = 1 ∧
      Polynomial.aeval (ιₘ x) (hermiteRadial N 1) = ιₘ x ∧
      Polynomial.aeval (ιₘ x) (hermiteRadial N 2) = ιₘ x ^ 2 + (N : ℝ) • 1 ∧
      Polynomial.aeval (ιₘ x) (hermiteRadial N 3) = ιₘ x * (ιₘ x ^ 2 + ((N : ℝ) + 2) • 1) ∧
      Polynomial.aeval (ιₘ x) (hermiteRadial N 4) =
        ιₘ x ^ 4 + (2 * ((N : ℝ) + 2)) • ιₘ x ^ 2 + ((N : ℝ) * (N + 2)) • 1 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hermiteRadial_le_four N
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, map_one]
  · rw [h1, Polynomial.aeval_X]
  · rw [h2, map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  · rw [h3, map_add, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, mul_add, mul_smul_comm, mul_one, ← pow_succ', smul_mul_assoc, one_mul]
  · rw [h4, map_add, map_add, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C, Polynomial.aeval_C,
      map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]

/-- **The even polynomials** ([BS01, §5], p. 14): `H_{0,k} = 1`, `H_{2,k} = x² + 2k + m`,
`H_{4,k} = x⁴ + 2(2k + m + 2)x² + (2k + m)(2k + m + 2)`, with `x² = −|x|²`. -/
theorem cliffordHermiteRadial_even_le_four (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k 0 x = 1 ∧
      cliffordHermiteRadial m k 2 x = ιₘ x ^ 2 + (2 * (k : ℝ) + m) • 1 ∧
      cliffordHermiteRadial m k 4 x = ιₘ x ^ 4 + (2 * (2 * (k : ℝ) + m + 2)) • ιₘ x ^ 2 +
        ((2 * (k : ℝ) + m) * (2 * k + m + 2)) • 1 := by
  obtain ⟨h0, -, h2, -, h4⟩ := aeval_ι_hermiteRadial_le_four (m + 2 * k) x
  have hc : ((m + 2 * k : ℕ) : ℝ) = 2 * (k : ℝ) + m := by push_cast; ring
  rw [hc] at h2 h4
  exact ⟨h0, h2, h4⟩

/-- **The odd polynomials** ([BS01, §5], p. 14): `H_{1,k} = x H̃_{0,k} = x`,
`H_{3,k} = x H̃_{2,k} = x(x² + 2k + m + 2)` and
`H_{5,k} = x H̃_{4,k} = x(x⁴ + 2(2k + m + 4)x² + (2k + m + 2)(2k + m + 4))`. -/
theorem cliffordHermiteRadial_odd_le_five (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k 1 x = ιₘ x * cliffordHermiteTilde m k 0 x ∧
      cliffordHermiteRadial m k 1 x = ιₘ x ∧
      cliffordHermiteRadial m k 3 x = ιₘ x * cliffordHermiteTilde m k 2 x ∧
      cliffordHermiteRadial m k 3 x = ιₘ x * (ιₘ x ^ 2 + (2 * (k : ℝ) + m + 2) • 1) ∧
      cliffordHermiteRadial m k 5 x = ιₘ x * cliffordHermiteTilde m k 4 x ∧
      cliffordHermiteRadial m k 5 x = ιₘ x * (ιₘ x ^ 4 + (2 * (2 * (k : ℝ) + m + 4)) • ιₘ x ^ 2 +
        ((2 * (k : ℝ) + m + 2) * (2 * k + m + 4)) • 1) := by
  have e1 := (cliffordHermiteRadial_two_mul_add_one_eq_tilde (m := m) k 0 x).2
  have e3 := (cliffordHermiteRadial_two_mul_add_one_eq_tilde (m := m) k 1 x).2
  have e5 := (cliffordHermiteRadial_two_mul_add_one_eq_tilde (m := m) k 2 x).2
  obtain ⟨h0, h2, h4⟩ := cliffordHermiteRadial_even_le_four (m := m) (k + 1) x
  simp only [Nat.mul_zero, zero_add, Nat.mul_one] at e1 e3 e5
  rw [show 2 * 1 + 1 = 3 from rfl] at e3
  rw [show 2 * 2 + 1 = 5 from rfl, show 2 * 2 = 4 from rfl] at e5
  have t0 : cliffordHermiteTilde m k 0 x = 1 := h0
  have t2 : cliffordHermiteTilde m k 2 x = ιₘ x ^ 2 + (2 * (k : ℝ) + m + 2) • 1 := by
    rw [cliffordHermiteTilde, h2, show 2 * ((k + 1 : ℕ) : ℝ) + m = 2 * (k : ℝ) + m + 2 by push_cast; ring]
  have t4 : cliffordHermiteTilde m k 4 x = ιₘ x ^ 4 + (2 * (2 * (k : ℝ) + m + 4)) • ιₘ x ^ 2 +
      ((2 * (k : ℝ) + m + 2) * (2 * k + m + 4)) • 1 := by
    rw [cliffordHermiteTilde, h4, show 2 * ((k + 1 : ℕ) : ℝ) + m + 2 = 2 * (k : ℝ) + m + 4 by push_cast; ring,
      show 2 * ((k + 1 : ℕ) : ℝ) + m = 2 * (k : ℝ) + m + 2 by push_cast; ring]
  exact ⟨e1, by rw [e1, t0, mul_one], e3, by rw [e3, t2], e5, by rw [e5, t4]⟩

/-- **`H̃_{1,k} = x`, `H̃_{3,k} = x(x² + 2k + m + 4)`** ([BS01, §5], p. 14). -/
theorem cliffordHermiteTilde_one_three (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteTilde m k 1 x = ιₘ x ∧
      cliffordHermiteTilde m k 3 x = ιₘ x * (ιₘ x ^ 2 + (2 * (k : ℝ) + m + 4) • 1) := by
  obtain ⟨-, h1, -, h3, -, -⟩ := cliffordHermiteRadial_odd_le_five (m := m) (k + 1) x
  refine ⟨h1, ?_⟩
  rw [cliffordHermiteTilde, h3, show 2 * ((k + 1 : ℕ) : ℝ) + m + 2 = 2 * (k : ℝ) + m + 4 by push_cast; ring]

/-- **The printed `H_{5,k}` is wrong** ([BS01, §5], p. 14 prints `2(2k + m + 2)` as the middle
coefficient): for `m ≥ 1` it differs from `H_{5,k}` at `x = e₁`. -/
theorem not_forall_cliffordHermiteRadial_five_eq_printed (hm : 0 < m) (k : ℕ) :
    ¬ ∀ x : EuclideanPoint m, cliffordHermiteRadial m k 5 x =
      ιₘ x * (ιₘ x ^ 4 + (2 * (2 * (k : ℝ) + m + 2)) • ιₘ x ^ 2 +
        ((2 * (k : ℝ) + m + 2) * (2 * k + m + 4)) • 1) := by
  intro h
  set x : EuclideanPoint m := standardBasisVector ⟨0, hm⟩
  have h1 := h x
  rw [(cliffordHermiteRadial_odd_le_five k x).2.2.2.2.2, ← sub_eq_zero, ← mul_sub] at h1
  have hd : ιₘ x ^ 4 + (2 * (2 * (k : ℝ) + m + 4)) • ιₘ x ^ 2 +
        ((2 * (k : ℝ) + m + 2) * (2 * k + m + 4)) • (1 : EuclideanCliffordAlgebra m) -
      (ιₘ x ^ 4 + (2 * (2 * (k : ℝ) + m + 2)) • ιₘ x ^ 2 +
        ((2 * (k : ℝ) + m + 2) * (2 * k + m + 4)) • 1) = (4 : ℝ) • ιₘ x ^ 2 := by
    module
  have he : ιₘ x * ιₘ x = -1 := euclideanCliffordGenerator_sq ⟨0, hm⟩
  rw [hd, mul_smul_comm, sq, ← mul_assoc, he, neg_one_mul, smul_neg, neg_eq_zero,
    smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · apply euclideanClifford_one_ne_zero (n := m)
    rw [← neg_eq_zero, ← he, h1, zero_mul]

/-! ## The generalized Marr wavelets -/

/-- **The generalized Marr wavelets** `φ_{N,k+1} = (−Δ)^N (e^{−|x|²/2} S_{k+1})` of [BS01, §6], p. 15. -/
def generalizedMarrWavelet (S : MvPolynomial (Fin m) ℝ) (N : ℕ) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  (fun f => -smoothLaplacian f)^[N]
    (fun y => gaussian y • cliffordPolynomialRealize m (CliffordPolynomial.ofMvPolynomial S) y)

/-- `(−Δ)^N (e F) = (−∂)^{2N}(e F)`. -/
theorem iterate_neg_smoothLaplacian_gaussian_smul_realize (F : CliffordPolynomial m) (N : ℕ) :
    (fun f => -smoothLaplacian f)^[N] (fun y => gaussian y • cliffordPolynomialRealize m F y) =
      (fun h => -smoothDirac h)^[2 * N] (fun y => gaussian y • cliffordPolynomialRealize m F y) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, show 2 * (N + 1) = 2 + 2 * N by ring, Function.iterate_add_apply,
      ← gaussian_smul_realize_cliffordHermite, iterate_two_neg_smoothDirac_gaussian_smul_realize]

/-- `(x − ∂)^{s+1}F = (x − ∂)^s((x − ∂)F)`. -/
theorem cliffordHermite_succ_eq_cliffordHermite_step (s : ℕ) (f : CliffordPolynomial m) :
    cliffordHermite (s + 1) f = cliffordHermite s (cliffordHermiteStep m f) := by
  rw [cliffordHermite, pow_succ, mul_apply_eq_comp]
  rfl

/-- **The generalized Marr wavelets** ([BS01, §6], p. 15): for `S = S_{k+1}` harmonic,
homogeneous of degree `k + 1`, and `P_k = ∂S_{k+1}`,
`φ_{N,k+1} = (−∂)^{2N}(e S_{k+1}) = −(2(k + 1))⁻¹ (−∂)^{2N}(e (x P_k + P_k x))
= −(2(k + 1))⁻¹ (ψ_{2N+1,0,k} + ψ_{2N,1,k})`. -/
theorem generalizedMarrWavelet_eq {k : ℕ} {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous (k + 1))
    (hΔ : ScalarHarmonic S) (N : ℕ) :
    generalizedMarrWavelet S N = (fun h => -smoothDirac h)^[2 * N]
        (fun y => gaussian y • cliffordPolynomialRealize m (CliffordPolynomial.ofMvPolynomial S) y) ∧
      generalizedMarrWavelet S N = (-(2 * ((k : ℝ) + 1))⁻¹) • (fun h => -smoothDirac h)^[2 * N]
        (fun y => gaussian y • (ιₘ y * cliffordPolynomialRealize m (harmonicGradient S) y +
          cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y)) ∧
      generalizedMarrWavelet S N = (-(2 * ((k : ℝ) + 1))⁻¹) •
        (twoSidedHermiteWavelet (harmonicGradient S) (2 * N + 1) 0 +
          twoSidedHermiteWavelet (harmonicGradient S) (2 * N) 1) := by
  have h1 : generalizedMarrWavelet S N = (fun h => -smoothDirac h)^[2 * N]
      (fun y => gaussian y • cliffordPolynomialRealize m (CliffordPolynomial.ofMvPolynomial S) y) :=
    iterate_neg_smoothLaplacian_gaussian_smul_realize _ N
  have hS' : CliffordPolynomial.ofMvPolynomial S = (-(2 * ((k : ℝ) + 1))⁻¹) •
      (polynomialPosition (harmonicGradient S) + polynomialRightPosition (harmonicGradient S)) := by
    rw [ofMvPolynomial_eq_smul_harmonicGradient hS, show 2 * ((k : ℝ) + 1) = 2 * k + 2 by ring]
  have hfun : (fun y => gaussian y • (ιₘ y * cliffordPolynomialRealize m (harmonicGradient S) y +
        cliffordPolynomialRealize m (harmonicGradient S) y * ιₘ y)) =
      fun y => gaussian y • cliffordPolynomialRealize m
        (polynomialPosition (harmonicGradient S) + polynomialRightPosition (harmonicGradient S)) y := by
    funext y
    rw [map_add, Pi.add_apply, cliffordPolynomialRealize_polynomialPosition,
      cliffordPolynomialRealize_polynomialRightPosition]
    rfl
  have hL : cliffordHermiteStep m (harmonicGradient S) = polynomialPosition (harmonicGradient S) := by
    rw [cliffordHermiteStep_apply, polynomialMonogenic_harmonicGradient hΔ, sub_zero]
  have hR : rightCliffordHermite 1 (harmonicGradient S) =
      polynomialRightPosition (harmonicGradient S) := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, rightCliffordHermite_succ, rightCliffordHermite_zero,
      rightCliffordHermiteStep_apply, polynomialRightMonogenic_harmonicGradient hΔ, sub_zero]
  have hpoly : cliffordHermite (2 * N) (CliffordPolynomial.ofMvPolynomial S) =
      (-(2 * ((k : ℝ) + 1))⁻¹) • (rightCliffordHermite 0 (cliffordHermite (2 * N + 1) (harmonicGradient S)) +
        rightCliffordHermite 1 (cliffordHermite (2 * N) (harmonicGradient S))) := by
    rw [rightCliffordHermite_zero, cliffordHermite_succ_eq_cliffordHermite_step, hL,
      ← cliffordHermite_rightCliffordHermite, hR, hS']
    simp only [cliffordHermite, map_smul, map_add]
  refine ⟨h1, ?_, ?_⟩
  · rw [hfun, ← gaussian_smul_realize_cliffordHermite, h1, ← gaussian_smul_realize_cliffordHermite, hS']
    funext y
    simp only [cliffordHermite, map_smul, Pi.smul_apply]
    rw [smul_comm]
  · rw [h1, ← gaussian_smul_realize_cliffordHermite, hpoly, twoSidedHermiteWavelet_eq,
      twoSidedHermiteWavelet_eq]
    funext y
    simp only [map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_add]
    rw [smul_comm (gaussian y), smul_comm (gaussian y)]

end CliffordAnalysis
