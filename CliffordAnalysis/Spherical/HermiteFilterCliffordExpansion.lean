/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.GaussianDifferentialOperators
public import CliffordAnalysis.Spherical.CliffordHermiteTransform
public import ClassicalAnalysis.HermiteTransform.HermiteTransformGaussianDerivative

/-!
# The classical filter functions in Clifford–Hermite polynomials

[BDeSS03, §5] (pp. 10–14) expands the filter functions of the higher dimensional Hermite
transform into the generalized Clifford–Hermite polynomials. Its starting point is the term
`F_k(u; x) = (1/k!)⟨u, ∂ₓ⟩ᵏ V(x)`, `V(x) = e^{−|x|²/2}` (`gaussianDirectionalTerm`), and the
Fischer decomposition `(1/k!)⟨u, x⟩ᵏ = ∑ₛ uˢ Z_{k,s}(u, x) xˢ` into zonal monogenics. Every
statement here is proved for **any** family `Z_{k,s}(u, ·)` of Clifford polynomials with that
decomposition, `Z_{k,s}(u, ·)` homogeneous of degree `k − s` and right monogenic; the explicit
Gegenbauer formula for `Z_{k,s}` is not used.

## Main results

* `cliffordGaussianOperator_one_of_harmonic`, `cliffordPolynomialDiffOp_gaussian_of_harmonic` —
  Hobson's formula `S(∂ₓ) V = (−1)ᵏ S V` for a Clifford-valued harmonic `S` homogeneous of degree
  `k`: **the Proposition of p. 11 with its constant corrected to `1`**;
* `gaussianDirectionalTerm_eq_sum_cliffordPolynomialDiffOp`,
  `gaussianDirectionalTerm_eq_sum_smoothRightDirac` — **(4)**:
  `F_k(u; x) = ∑ₛ uˢ Z_{k,s}(u, ∂ₓ) ∂ₓˢ V(x) = ∑ₛ uˢ (Z_{k,s}(u, ∂ₓ) V(x)) ∂ₓˢ`;
* `iterate_smoothDirac_gaussian_smul_monogenic` — the generalized Clifford–Hermite polynomials,
  `∂ₓⁿ(V Pₖ) = (−1)ⁿ V H_{n,k} Pₖ` for `Pₖ ∈ M_l(k)`, `H_{n,k}(x)` (`cliffordHermiteRadial`) a
  real polynomial in the vector `x`, so scalar for even and vector for odd `n`;
* `iterate_smoothRightDirac_gaussian_smul_rightMonogenic` — `(Z V) ∂ₓˢ = Z H̄_{s,k} V` for `Z`
  right monogenic homogeneous of degree `k`, `H̄_{s,k} = (−1)ˢ H_{s,k}`
  (`cliffordHermiteFactorBar`),
  through reversion;
* `cliffordHermiteRadial_even_eq_algebraMap`, `cliffordHermiteRadial_odd_eq_smul` — `H_{n,k}` is scalar for `n` even
  and a real multiple of `x` for `n` odd;
* `gaussianDirectionalTerm_eq_sum_smoothRightDirac_gaussian`,
  `gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar` — (4) with the Proposition,
  `F_k(u; x) = ∑ₛ (−1)^{k−s} uˢ (Z_{k,s}(u, x) V(x)) ∂ₓˢ`, and the decomposition
  `F_k(u; x) = ∑ₛ (−1)^{k−s} uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x) V(x)` (the source's constant
  corrected to `1`); `gaussianDirectionalTerm_inv_smul`, `gaussianDirectionalTerm_inv_smul_eq_sum`
  — their rescaled forms `F_k(u; x/σ) = σᵏ (1/k!)⟨u, ∂ₓ⟩ᵏ V^σ(x)
  = σ⁻ᵏ ∑ₛ (−1)^{k−s} σˢ uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x/σ) V^σ(x)`;
* `hermiteFilterGeneratingTerm_smul_one_eq_sum` — `F̃_i^{√2σ}(u; x)` in the same terms;
* `hermiteFilterMulti_smul_one_eq_sum` — **the final formula of p. 14** with the corrected
  constant: `D_α^{√2σ}(x) = 1/((2π)^{m/2} σ^{m+i₁}) (α!)^{−1/2}
  ∑ₛ (−1)^{i₁−s} σˢ ∂_u^α(uˢ Z_{i₁,s}(u, x)) H̄_{s,i₁−s}(x/σ) V^σ(x)`, `|α| = i₁`.

The printed constants are refuted in `Spherical/HermiteFilterGaussianFourier.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

open ClassicalAnalysis Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-! ### Hobson's formula for Clifford polynomials -/

/-- `(c ⊗ p)(∂ − x) 1 = c ⊗ p(∂ − x) 1`. -/
theorem cliffordGaussianOperator_tmul_ofClifford_one (c : EuclideanCliffordAlgebra m)
    (p : MvPolynomial (Fin m) ℝ) :
    cliffordGaussianOperator m (CliffordPolynomial.tmul c p) (CliffordPolynomial.ofClifford 1) =
      CliffordPolynomial.tmul c (gaussianOperator m p 1) := by
  rw [cliffordGaussianOperator_tmul, CliffordPolynomial.ofClifford, CliffordPolynomial.tmul,
    TensorProduct.map_tmul, LinearMap.mulLeft_apply, mul_one]

/-- **Hobson's formula on Clifford polynomials**: `S(∂ − x) 1 = (−1)ᵏ S` for `S` harmonic and
homogeneous of degree `k`, coordinatewise from `gaussianOperator_one_of_harmonic`. -/
theorem cliffordGaussianOperator_one_of_harmonic {k : ℕ} {S : CliffordPolynomial m}
    (hS : S ∈ homogeneousCliffordSubmodule m k) (hH : PolynomialHarmonic S) :
    cliffordGaussianOperator m S (CliffordPolynomial.ofClifford 1) = (-1 : ℝ) ^ k • S := by
  conv_lhs => rw [← sum_tmul_cliffordPolynomialCoordinate S]
  conv_rhs => rw [← sum_tmul_cliffordPolynomialCoordinate S]
  rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show euclideanCliffordBasis m A ⊗ₜ[ℝ] cliffordPolynomialCoordinate m S A =
      CliffordPolynomial.tmul (euclideanCliffordBasis m A) (cliffordPolynomialCoordinate m S A)
      from rfl, cliffordGaussianOperator_tmul_ofClifford_one,
    gaussianOperator_one_of_harmonic k _ (isHomogeneous_cliffordPolynomialCoordinate hS A)
      (hH.scalarHarmonic_cliffordPolynomialCoordinate A)]
  exact TensorProduct.tmul_smul _ _ _

/-- The Clifford-valued Gaussian `V · 1` is `V` times the realized constant `1`. -/
theorem gaussian_smul_one_eq :
    (fun y : EuclideanPoint m => gaussian y • (1 : EuclideanCliffordAlgebra m)) =
      fun y => gaussian y • cliffordPolynomialRealize m (CliffordPolynomial.ofClifford 1) y := by
  funext y
  rw [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul]

/-- **Hobson's formula** (the corrected Proposition of [BDeSS03, §5], p. 11): for a
Clifford-valued `S` harmonic and homogeneous of degree `k`,
`S(∂ₓ) e^{−|x|²/2} = (−1)ᵏ S(x) e^{−|x|²/2}`. -/
theorem cliffordPolynomialDiffOp_gaussian_of_harmonic {k : ℕ} {S : CliffordPolynomial m}
    (hS : S ∈ homogeneousCliffordSubmodule m k) (hH : PolynomialHarmonic S)
    (x : EuclideanPoint m) :
    cliffordPolynomialDiffOp S (fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x =
      ((-1 : ℝ) ^ k * gaussian x) • cliffordPolynomialRealize m S x := by
  rw [gaussian_smul_one_eq, cliffordPolynomialDiffOp_gaussian_smul_realize,
    cliffordGaussianOperator_one_of_harmonic hS hH, map_smul]
  simp only [Pi.smul_apply, smul_smul, mul_comm]

/-! ### The generalized Clifford–Hermite polynomials -/

/-- `H̄_{s,k} = H_{s,k}` for `s` even and `−H_{s,k}` for `s` odd [BDeSS03, §5]. -/
def cliffordHermiteFactorBar (s k : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (-1 : ℝ) ^ s • cliffordHermiteRadial m k s x

/-- `H_{0,k} = 1`. -/
theorem cliffordHermiteRadial_index_zero (k : ℕ) (x : EuclideanPoint m) :
    cliffordHermiteRadial m k 0 x = 1 := by
  simp [cliffordHermiteRadial, hermiteRadial, hermiteCoeff_self]

/-- **The generalized Clifford–Hermite polynomials** [BDeSS03, §5], p. 13:
`∂ₓⁿ(V(x) Pₖ(x)) = (−1)ⁿ V(x) H_{n,k}(x) Pₖ(x)` for `Pₖ ∈ M_l(k)`. -/
theorem iterate_smoothDirac_gaussian_smul_monogenic {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) (hPm : PolynomialMonogenic P) (n : ℕ)
    (x : EuclideanPoint m) :
    smoothDirac^[n] (fun y => gaussian y • cliffordPolynomialRealize m P y) x =
      (-1 : ℝ) ^ n •
        (gaussian x • (cliffordHermiteRadial m k n x * cliffordPolynomialRealize m P x)) := by
  rw [iterate_smoothDirac_gaussian_smul_cliffordPolynomialRealize,
      cliffordGaussianOperator_position_pow, map_smul]
  simp only [Pi.smul_apply]
  rw [cliffordHermite_eq_aeval_hermiteRadial hP hPm,
    cliffordPolynomialRealize_aeval_polynomialPosition, smul_comm]
  rfl

/-- Reversion fixes `H_{n,k}(x)`, a real polynomial in the vector `x`. -/
theorem reverse_cliffordHermiteRadial (n k : ℕ) (x : EuclideanPoint m) :
    CliffordAlgebra.reverse (cliffordHermiteRadial m k n x) = cliffordHermiteRadial m k n x := by
  have hpow : ∀ j : ℕ,
      CliffordAlgebra.reverse (CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j) =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, CliffordAlgebra.reverse.map_mul, ih, CliffordAlgebra.reverse_ι, ← pow_succ',
        pow_succ]
  rw [cliffordHermiteRadial, Polynomial.aeval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, hpow]

/-- Reversion intertwines the iterated left and right Dirac operators on `V Q`. -/
theorem iterate_smoothRightDirac_smoothReverse (s : ℕ) (Q : CliffordPolynomial m) :
    smoothRightDirac^[s] (smoothReverse fun y => gaussian y • cliffordPolynomialRealize m Q y) =
      smoothReverse (smoothDirac^[s] fun y => gaussian y • cliffordPolynomialRealize m Q y) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      iterate_smoothDirac_gaussian_smul_cliffordPolynomialRealize]
    funext x
    have hd : DifferentiableAt ℝ (cliffordCoordinates fun y => gaussian y •
        cliffordPolynomialRealize m (cliffordGaussianOperator m
          (cliffordPositionPolynomial m ^ s) Q) y) x := by
      rw [show (fun y => gaussian y • cliffordPolynomialRealize m (cliffordGaussianOperator m
          (cliffordPositionPolynomial m ^ s) Q) y) = fun y =>
            cliffordPolynomialRealize m (cliffordGaussianOperator m
              (cliffordPositionPolynomial m ^ s) Q) y * (gaussian y • 1) by
        funext y; rw [mul_smul_comm, mul_one]]
      exact differentiableAt_cliffordCoordinates_mul
        ((cliffordPolynomialRealize_smooth _).differentiable_cliffordCoordinates x)
        (differentiableAt_cliffordCoordinates_gaussian x)
    exact (reverse_smoothDirac_apply hd).symm

/-- **The right Clifford–Hermite polynomials** [BDeSS03, §5], p. 13: for `Z` right monogenic
and homogeneous of degree `k`, `(Z(x) V(x)) ∂ₓˢ = Z(x) H̄_{s,k}(x) V(x)`, `f ∂ₓ = ∑ⱼ ∂ⱼ f eⱼ`. -/
theorem iterate_smoothRightDirac_gaussian_smul_rightMonogenic {k : ℕ} {Z : CliffordPolynomial m}
    (hZ : Z ∈ homogeneousCliffordSubmodule m k) (hZm : PolynomialRightMonogenic Z) (s : ℕ)
    (x : EuclideanPoint m) :
    smoothRightDirac^[s] (fun y => gaussian y • cliffordPolynomialRealize m Z y) x =
      gaussian x • (cliffordPolynomialRealize m Z x * cliffordHermiteFactorBar s k x) := by
  have hrev : (fun y => gaussian y • cliffordPolynomialRealize m Z y) =
      smoothReverse fun y => gaussian y • cliffordPolynomialRealize m (polynomialReverse Z) y := by
    funext y
    rw [smoothReverse, map_smul, ← smoothReverse_cliffordPolynomialRealize]
    simp [smoothReverse]
  have hm : PolynomialMonogenic (polynomialReverse Z) := by
    rw [← polynomialRightMonogenic_polynomialReverse_iff, polynomialReverse_polynomialReverse]
    exact hZm
  rw [hrev, iterate_smoothRightDirac_smoothReverse, smoothReverse,
    iterate_smoothDirac_gaussian_smul_monogenic (polynomialReverse_mem_homogeneous hZ) hm,
    map_smul, map_smul, CliffordAlgebra.reverse.map_mul, reverse_cliffordHermiteRadial,
    ← smoothReverse_cliffordPolynomialRealize, smoothReverse, CliffordAlgebra.reverse_reverse,
    cliffordHermiteFactorBar, mul_smul_comm, smul_comm]

/-! ### The term `F_k(u; x)` and the expansion (4) -/

/-- The term `F_k(u; x) = (1/k!)⟨u, ∂ₓ⟩ᵏ V(x)` of [BDeSS03, §5], `V(x) = e^{−|x|²/2}`, with
`⟨u, ∂ₓ⟩` the derivative in the direction `u`. -/
def gaussianDirectionalTerm (k : ℕ) (u x : EuclideanPoint m) : ℝ :=
  (k.factorial : ℝ)⁻¹ * (fun g y => lineDeriv ℝ g y u)^[k] (gaussian (n := m)) x

/-- The linear form `⟨u, x⟩ = ∑ⱼ uⱼ xⱼ` as a real polynomial in `x`. -/
def innerPolynomial (u : EuclideanPoint m) : MvPolynomial (Fin m) ℝ :=
  ∑ j, MvPolynomial.C (u j) * MvPolynomial.X j

/-- `⟨u, x⟩` evaluated. -/
theorem eval_innerPolynomial (u x : EuclideanPoint m) :
    MvPolynomial.eval x (innerPolynomial u) = ∑ j, u j * x j := by
  simp [innerPolynomial]

/-- `F_k(u; x) = (1/k!) V(x) · (⟨u, ∂ − x⟩ᵏ 1)(x)`. -/
theorem gaussianDirectionalTerm_eq (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x = (k.factorial : ℝ)⁻¹ * (gaussian x *
      MvPolynomial.eval x (gaussianOperator m (innerPolynomial u ^ k) 1)) := by
  have h := congrFun (iterate_lineDeriv_gaussian_mul_eval u k (1 : MvPolynomial (Fin m) ℝ)) x
  simp only [map_one, mul_one] at h
  rw [gaussianDirectionalTerm,
      show (gaussian : EuclideanPoint m → ℝ) = fun y => gaussian y from rfl,
    h, innerPolynomial]

/-- The realized powers of the position vector are the powers of `x`. -/
theorem cliffordPolynomialRealize_cliffordPositionPolynomial_pow (s : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordPositionPolynomial m ^ s) x =
      CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s := by
  induction s with
  | zero =>
    rw [pow_zero, pow_zero, Algebra.TensorProduct.one_def]
    change cliffordPolynomialRealize m (CliffordPolynomial.tmul 1 1) x = 1
    rw [cliffordPolynomialRealize_tmul, map_one, one_smul]
  | succ s ih =>
    rw [pow_succ, cliffordPolynomialRealize_mul, ih, cliffordPositionPolynomial,
      cliffordPolynomialRealize_polynomialPosition]
    simp only [smoothPosition, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul,
      map_one, one_smul, mul_one, pow_succ]

/-- **The Fischer decomposition as a polynomial identity**: the pointwise
`(1/k!)⟨u, x⟩ᵏ = ∑ₛ uˢ Zₛ(x) xˢ` is the identity of Clifford polynomials
`(1/k!)⟨u, x⟩ᵏ = ∑ₛ uˢ Zₛ xˢ`. -/
theorem zonal_decomposition_polynomial {k : ℕ} {u : EuclideanPoint m}
    {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) :
    (k.factorial : ℝ)⁻¹ • CliffordPolynomial.ofMvPolynomial (innerPolynomial u ^ k) =
      ∑ s ∈ range (k + 1), CliffordPolynomial.ofClifford
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s) * Z s *
          cliffordPositionPolynomial m ^ s := by
  apply cliffordPolynomialRealize_injective m
  funext x
  rw [map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, CliffordPolynomial.ofMvPolynomial,
    cliffordPolynomialRealize_tmul, map_pow, eval_innerPolynomial, smul_smul, hZ x]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [cliffordPolynomialRealize_mul, cliffordPolynomialRealize_mul,
    cliffordPolynomialRealize_cliffordPositionPolynomial_pow, CliffordPolynomial.ofClifford,
    cliffordPolynomialRealize_tmul, map_one, one_smul]

/-- `F_k(u; x) · 1` as a realized polynomial: `V · (1/k!)⟨u, x⟩ᵏ(∂ − x) 1`. -/
theorem gaussianDirectionalTerm_smul_one (k : ℕ) (u x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      gaussian x • cliffordPolynomialRealize m (cliffordGaussianOperator m
        ((k.factorial : ℝ)⁻¹ • CliffordPolynomial.ofMvPolynomial (innerPolynomial u ^ k))
          (CliffordPolynomial.ofClifford 1)) x := by
  rw [map_smul, LinearMap.smul_apply, CliffordPolynomial.ofMvPolynomial,
    cliffordGaussianOperator_tmul_ofClifford_one, map_smul, Pi.smul_apply,
    cliffordPolynomialRealize_tmul, gaussianDirectionalTerm_eq, smul_smul, smul_smul]
  congr 1
  ring

/-- The common value of the two lines of (4): `V · ∑ₛ uˢ (Zₛ xˢ)(∂ − x) 1`. -/
theorem gaussianDirectionalTerm_smul_one_eq_sum {k : ℕ} {u : EuclideanPoint m}
    {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        (gaussian x • cliffordPolynomialRealize m (cliffordGaussianOperator m
          (Z s * cliffordPositionPolynomial m ^ s) (CliffordPolynomial.ofClifford 1)) x) := by
  rw [gaussianDirectionalTerm_smul_one, zonal_decomposition_polynomial hZ, map_sum,
    LinearMap.sum_apply, map_sum, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_assoc, cliffordGaussianOperator_mul, mul_apply_eq_comp,
    cliffordGaussianOperator_ofClifford, cliffordPolynomialRealize_mul,
    CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_one, one_smul,
    mul_smul_comm]

/-- **(4), first line** [BDeSS03, §5, (4)], p. 11:
`F_k(u; x) = ∑ₛ uˢ Z_{k,s}(u, ∂ₓ) ∂ₓˢ V(x)`, for any Clifford polynomials `Zₛ = Z_{k,s}(u, ·)` with
`(1/k!)⟨u, x⟩ᵏ = ∑ₛ uˢ Zₛ(x) xˢ`. -/
theorem gaussianDirectionalTerm_eq_sum_cliffordPolynomialDiffOp {k : ℕ} {u : EuclideanPoint m}
    {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialDiffOp (Z s)
          (smoothDirac^[s] fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x := by
  rw [gaussianDirectionalTerm_smul_one_eq_sum hZ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [gaussian_smul_one_eq, iterate_smoothDirac_gaussian_smul_cliffordPolynomialRealize,
    cliffordPolynomialDiffOp_gaussian_smul_realize, cliffordGaussianOperator_mul,
    mul_apply_eq_comp]

/-- **(4), second line** [BDeSS03, §5, (4)], p. 11:
`F_k(u; x) = ∑ₛ uˢ (Z_{k,s}(u, ∂ₓ) V(x)) ∂ₓˢ`, `f ∂ₓ = ∑ⱼ ∂ⱼ f eⱼ`. -/
theorem gaussianDirectionalTerm_eq_sum_smoothRightDirac {k : ℕ} {u : EuclideanPoint m}
    {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1), CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        smoothRightDirac^[s] (cliffordPolynomialDiffOp (Z s)
          fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x := by
  rw [gaussianDirectionalTerm_smul_one_eq_sum hZ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [gaussian_smul_one_eq, cliffordPolynomialDiffOp_gaussian_smul_realize,
    iterate_smoothRightDirac_gaussian_smul_realize, iterate_cliffordGaussianRightDirac]

/-! ### The decomposition into Clifford–Hermite polynomials -/

/-- `(Zₛ(∂) V) ∂ˢ = (−1)^{k−s} Zₛ H̄_{s,k−s} V` for `Zₛ` right monogenic homogeneous of degree
`k − s`: the Proposition, then the right Clifford–Hermite polynomials. -/
theorem iterate_smoothRightDirac_cliffordPolynomialDiffOp_gaussian {k s : ℕ}
    {Z : CliffordPolynomial m} (hZ : Z ∈ homogeneousCliffordSubmodule m k)
    (hZm : PolynomialRightMonogenic Z) (x : EuclideanPoint m) :
    smoothRightDirac^[s] (cliffordPolynomialDiffOp Z
        fun y => gaussian y • (1 : EuclideanCliffordAlgebra m)) x =
      (-1 : ℝ) ^ k • (cliffordPolynomialRealize m Z x * cliffordHermiteFactorBar s k x *
        algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian x)) := by
  rw [gaussian_smul_one_eq, cliffordPolynomialDiffOp_gaussian_smul_realize,
    iterate_smoothRightDirac_gaussian_smul_realize, cliffordGaussianOperator_one_of_harmonic hZ
      hZm.polynomialHarmonic, ← FunLike.coe_pow_eq_iterate, map_smul, FunLike.coe_pow_eq_iterate,
      map_smul]
  have h := congrFun (iterate_smoothRightDirac_gaussian_smul_realize s Z) x
  simp only [Pi.smul_apply]
  rw [smul_comm (gaussian x), ← h, iterate_smoothRightDirac_gaussian_smul_rightMonogenic hZ hZm,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

/-- **The decomposition** [BDeSS03, §5], p. 13, with the constant corrected to `1`:
`F_k(u; x) = (1/k!)⟨u, ∂ₓ⟩ᵏ V(x) = ∑ₛ (−1)^{k−s} uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x) V(x)`, for any
`Zₛ = Z_{k,s}(u, ·)` right monogenic and homogeneous of degree `k − s` with
`(1/k!)⟨u, x⟩ᵏ = ∑ₛ uˢ Zₛ(x) xˢ`. -/
theorem gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar {k : ℕ} {u : EuclideanPoint m}
    {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s)
    (hhom : ∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s))
    (hmono : ∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1),
          (-1 : ℝ) ^ (k - s) • (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        cliffordPolynomialRealize m (Z s) x * cliffordHermiteFactorBar s (k - s) x *
          algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian x)) := by
  rw [gaussianDirectionalTerm_eq_sum_smoothRightDirac hZ]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [iterate_smoothRightDirac_cliffordPolynomialDiffOp_gaussian (hhom s hs) (hmono s hs),
    mul_smul_comm, mul_assoc, mul_assoc, mul_assoc]

/-! ### The rescaled decomposition -/

/-- `V(x/σ) = e^{−|x|²/(2σ²)}`. -/
theorem gaussian_inv_smul (σ : ℝ) (x : EuclideanPoint m) :
    gaussian (σ⁻¹ • x) = Real.exp (-euclideanNormSq x / (2 * σ ^ 2)) := by
  rw [gaussian, euclideanNormSq_smul]
  congr 1
  field_simp

/-- **Rescaling** [BDeSS03, §5], p. 13: `F_k(u; x/σ) = σᵏ (1/k!)⟨u, ∂ₓ⟩ᵏ V^σ(x)`,
`V^σ(x) = V(x/σ)`. -/
theorem gaussianDirectionalTerm_inv_smul (k : ℕ) (u x : EuclideanPoint m) {σ : ℝ}
    (hσ : σ ≠ 0) :
    gaussianDirectionalTerm k u (σ⁻¹ • x) = σ ^ k * ((k.factorial : ℝ)⁻¹ *
      (fun g y => lineDeriv ℝ g y u)^[k] (fun y => gaussian (σ⁻¹ • y)) x) := by
  rw [iterate_lineDeriv_comp_smul, gaussianDirectionalTerm, inv_pow]
  field_simp

/-- **The rescaled decomposition** [BDeSS03, §5], p. 13, with the constant corrected to `1`:
`F_k(u; x/σ) = σ⁻ᵏ ∑ₛ (−1)^{k−s} σˢ uˢ Z_{k,s}(u, x) H̄_{s,k−s}(x/σ) V^σ(x)`. -/
theorem gaussianDirectionalTerm_inv_smul_eq_sum {k : ℕ} {u : EuclideanPoint m}
    {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s)
    (hhom : ∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s))
    (hmono : ∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) {σ : ℝ} (hσ : σ ≠ 0)
    (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u (σ⁻¹ • x) • (1 : EuclideanCliffordAlgebra m) =
      (σ ^ k)⁻¹ • ∑ s ∈ range (k + 1), ((-1 : ℝ) ^ (k - s) * σ ^ s) •
        (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          cliffordHermiteFactorBar s (k - s) (σ⁻¹ • x) *
            algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) := by
  rw [gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar hZ hhom hmono, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsk : s ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous (hhom s hs), smul_smul, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, smul_smul]
  congr 1
  rw [inv_pow, pow_sub₀ _ hσ hsk]
  field_simp

/-! ### Derivatives in `u` -/

/-- `∂ⱼ(h a) = (∂ⱼ h) a` for a real function `h` and a constant `a`, for every `h`. -/
theorem smoothPartial_smul_const (j : Fin m) (h : EuclideanPoint m → ℝ)
    (a : EuclideanCliffordAlgebra m) :
    smoothPartial j (fun u => h u • a) = fun u => smoothScalarPartial j h u • a := by
  funext u
  apply (euclideanCliffordCoordinateEquiv m).injective
  rw [smoothPartial, LinearEquiv.apply_symm_apply, map_smul]
  funext S
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, deriv_mul_const_field, smoothScalarPartial]

/-- `∂^α(h a) = (∂^α h) a`, for every `h`. -/
theorem smoothPartialMulti_smul_const (α : Fin m → ℕ) (h : EuclideanPoint m → ℝ)
    (a : EuclideanCliffordAlgebra m) :
    smoothPartialMulti α (fun u => h u • a) = fun u => smoothScalarPartialMulti α h u • a := by
  have hit : ∀ (j : Fin m) (k : ℕ) (h : EuclideanPoint m → ℝ),
      (smoothPartial j)^[k] (fun u => h u • a) = fun u => (smoothScalarPartial j)^[k] h u • a := by
    intro j k
    induction k with
    | zero => intro h; rfl
    | succ k ih =>
      intro h
      rw [Function.iterate_succ_apply, smoothPartial_smul_const, ih, Function.iterate_succ_apply]
  rw [smoothPartialMulti_eq_multiIndexIterate, smoothScalarPartialMulti, multiIndexIterate,
    multiIndexIterate]
  induction (List.finRange m) with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, ih, hit, List.foldr_cons]

/-- The coordinate partial derivative of `g ∘ toLp` is A2's `euclideanPartial`, for every `g`. -/
theorem smoothScalarPartial_comp_toLp (j : Fin m) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    smoothScalarPartial j (fun u => g (WithLp.toLp 2 u)) =
      fun u => euclideanPartial j g (WithLp.toLp 2 u) := by
  classical
  funext u
  have hu : ∀ t : ℝ, WithLp.toLp 2 (Function.update u j t) =
      WithLp.toLp 2 u + (t - u j) • EuclideanSpace.single j (1 : ℝ) := by
    intro t
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [smoothScalarPartial, euclideanPartial, lineDeriv]
  simp only [hu]
  rw [deriv_comp_sub_const (f := fun s => g (WithLp.toLp 2 u + s • EuclideanSpace.single j 1)),
    sub_self]

/-- `∂^α (g ∘ toLp) = (∂^α g) ∘ toLp`, A2's `euclideanPartialMulti`, for every `g`. -/
theorem smoothScalarPartialMulti_comp_toLp (α : Fin m → ℕ) (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    smoothScalarPartialMulti α (fun u => g (WithLp.toLp 2 u)) =
      fun u => euclideanPartialMulti α g (WithLp.toLp 2 u) := by
  have hit : ∀ (j : Fin m) (k : ℕ) (g : EuclideanSpace ℝ (Fin m) → ℝ),
      (smoothScalarPartial j)^[k] (fun u => g (WithLp.toLp 2 u)) =
        fun u => (euclideanPartial j)^[k] g (WithLp.toLp 2 u) := by
    intro j k
    induction k with
    | zero => intro g; rfl
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply, smoothScalarPartial_comp_toLp, ih,
        Function.iterate_succ_apply]
  rw [smoothScalarPartialMulti, euclideanPartialMulti, multiIndexIterate, multiIndexIterate]
  induction (List.finRange m) with
  | nil => rfl
  | cons j l ih => rw [List.foldr_cons, ih, hit, List.foldr_cons]

@[deprecated (since := "2026-11-18")]
alias smoothScalarMultiPartial_comp_toLp := smoothScalarPartialMulti_comp_toLp

/-- Directional derivatives commute with `toLp`, for every `g`. -/
theorem iterate_lineDeriv_comp_toLp (k : ℕ) (u : EuclideanPoint m)
    (g : EuclideanSpace ℝ (Fin m) → ℝ) :
    (fun f y => lineDeriv ℝ f y u)^[k] (fun y => g (WithLp.toLp 2 y)) =
      fun y => (fun f y => lineDeriv ℝ f y (WithLp.toLp 2 u))^[k] g (WithLp.toLp 2 y) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext y
    unfold lineDeriv
    congr 1

/-- `∂ⱼᵏ` keeps smoothness. -/
theorem cliffordSmooth_iterate_smoothPartial {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (j : Fin m) (k : ℕ) : CliffordSmooth ((smoothPartial j)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.smoothPartial j

/-- `∂^α` commutes with a real-linear map of the values, on smooth functions; and `∂^α f` is
smooth. -/
theorem smoothPartialMulti_comp_linearMap (α : Fin m → ℕ)
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) :
    smoothPartialMulti α (fun u => L (f u)) = (fun u => L (smoothPartialMulti α f u)) ∧
      CliffordSmooth (smoothPartialMulti α f) := by
  have hit : ∀ (j : Fin m) (k : ℕ) (f : EuclideanPoint m → EuclideanCliffordAlgebra m),
      CliffordSmooth f → (smoothPartial j)^[k] (fun u => L (f u)) =
        fun u => L ((smoothPartial j)^[k] f u) := by
    intro j k
    induction k with
    | zero => intro f _; rfl
    | succ k ih =>
      intro f hf
      rw [Function.iterate_succ_apply, smoothPartial_comp_linearMap j hf, ih _ (hf.smoothPartial j),
        Function.iterate_succ_apply]
  simp only [smoothPartialMulti_eq_multiIndexIterate, multiIndexIterate]
  induction (List.finRange m) with
  | nil => exact ⟨rfl, hf⟩
  | cons j l ih =>
    rw [List.foldr_cons, ih.1, hit _ _ _ ih.2, List.foldr_cons]
    exact ⟨rfl, cliffordSmooth_iterate_smoothPartial ih.2 j (α j)⟩

/-- `∂^α` of a finite sum of smooth functions is the sum of the `∂^α`. -/
theorem smoothPartialMulti_sum (α : Fin m → ℕ) {ι : Type*} (S : Finset ι)
    {g : ι → EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : ∀ s ∈ S, CliffordSmooth (g s)) :
    smoothPartialMulti α (fun u => ∑ s ∈ S, g s u) = fun u => ∑ s ∈ S,
        smoothPartialMulti α (g s) u := by
  have hit : ∀ (j : Fin m) (k : ℕ) (g : ι → EuclideanPoint m → EuclideanCliffordAlgebra m),
      (∀ s ∈ S, CliffordSmooth (g s)) → (smoothPartial j)^[k] (fun u => ∑ s ∈ S, g s u) =
        fun u => ∑ s ∈ S, (smoothPartial j)^[k] (g s) u := by
    intro j k
    induction k with
    | zero => intro g _; rfl
    | succ k ih =>
      intro g hg
      rw [Function.iterate_succ_apply, smoothPartial_sum j S hg,
        ih _ fun s hs => (hg s hs).smoothPartial j]
      funext u
      simp only [Function.iterate_succ_apply]
  have hsm : ∀ (l : List (Fin m)) (f : EuclideanPoint m → EuclideanCliffordAlgebra m),
      CliffordSmooth f → CliffordSmooth (l.foldr (fun j g => (smoothPartial j)^[α j] g) f) := by
    intro l f hf
    induction l with
    | nil => exact hf
    | cons j l ih => exact cliffordSmooth_iterate_smoothPartial ih j (α j)
  simp only [smoothPartialMulti_eq_multiIndexIterate, multiIndexIterate]
  induction (List.finRange m) with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, ih, hit _ _ _ fun s hs => hsm l _ (hg s hs)]
    rfl

/-! ### The filter functions -/

/-- `e^{−|x|²/(2σ²)}` at `x ∈ ℝᵐ` read in `EuclideanSpace` is `V(x/σ)`. -/
theorem exp_neg_norm_toLp_sq (σ : ℝ) (x : EuclideanPoint m) :
    Real.exp (-‖WithLp.toLp 2 x‖ ^ 2 / (2 * σ ^ 2)) = gaussian (σ⁻¹ • x) := by
  rw [gaussian_inv_smul, EuclideanSpace.real_norm_sq_eq]
  rfl

/-- **`F̃_i^{√2σ}` in Clifford–Hermite polynomials** [BDeSS03, §5], p. 13:
`F̃_i^{√2σ}(u; x) = 2^{(i−m)/2}/(π^{m/2} σ^{m−i}) σ^{−2i}
∑ₛ (−1)^{i−s} σˢ uˢ Z_{i,s}(u, x) H̄_{s,i−s}(x/σ) V^σ(x)`. -/
theorem hermiteFilterGeneratingTerm_smul_one_eq_sum {σ : ℝ} (hσ : 0 < σ) {i : ℕ}
    {u : EuclideanPoint m} {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((i.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ i) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (i + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s)
    (hhom : ∀ s ∈ range (i + 1), Z s ∈ homogeneousCliffordSubmodule m (i - s))
    (hmono : ∀ s ∈ range (i + 1), PolynomialRightMonogenic (Z s)) (x : EuclideanPoint m) :
    hermiteFilterGeneratingTerm (√2 * σ) i (WithLp.toLp 2 u) (WithLp.toLp 2 x) •
        (1 : EuclideanCliffordAlgebra m) =
      (2 ^ (((i : ℝ) - m) / 2) / (Real.pi ^ ((m : ℝ) / 2) * σ ^ ((m : ℝ) - i)) * (σ ^ i)⁻¹ *
        (σ ^ i)⁻¹) • ∑ s ∈ range (i + 1), ((-1 : ℝ) ^ (i - s) * σ ^ s) •
          (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
            cliffordPolynomialRealize m (Z s) x * cliffordHermiteFactorBar s (i - s) (σ⁻¹ • x) *
              algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) := by
  have h := iterate_lineDeriv_exp_eq_hermiteFilterGeneratingTerm hσ i (WithLp.toLp 2 u)
    (WithLp.toLp 2 x)
  have hL : (fun g y => lineDeriv ℝ g y (WithLp.toLp 2 u))^[i]
      (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2))) (WithLp.toLp 2 x) =
        (fun g y => lineDeriv ℝ g y u)^[i] (fun y => gaussian (σ⁻¹ • y)) x := by
    have := congrFun (iterate_lineDeriv_comp_toLp i u
      (fun y : EuclideanSpace ℝ (Fin m) => Real.exp (-‖y‖ ^ 2 / (2 * σ ^ 2)))) x
    simp only [exp_neg_norm_toLp_sq] at this
    exact this.symm
  have hF := gaussianDirectionalTerm_inv_smul i u x hσ.ne'
  have hD := gaussianDirectionalTerm_inv_smul_eq_sum hZ hhom hmono hσ.ne' x
  rw [hL] at h
  have hC : 0 < Real.pi ^ ((m : ℝ) / 2) * σ ^ ((m : ℝ) - i) / 2 ^ (((i : ℝ) - m) / 2) := by
    have := Real.pi_pos
    positivity
  have hG : hermiteFilterGeneratingTerm (√2 * σ) i (WithLp.toLp 2 u) (WithLp.toLp 2 x) =
      (Real.pi ^ ((m : ℝ) / 2) * σ ^ ((m : ℝ) - i) / 2 ^ (((i : ℝ) - m) / 2))⁻¹ * (σ ^ i)⁻¹ *
        gaussianDirectionalTerm i u (σ⁻¹ • x) := by
    rw [hF, ← one_div (i.factorial : ℝ), h]
    have : 0 < σ ^ i := pow_pos hσ i
    field_simp
  rw [hG, mul_smul, hD, smul_smul]
  congr 1
  rw [inv_div]

/-- `2^{−i/2} · 2^{(i−m)/2}/(π^{m/2} σ^{m−i}) σ^{−2i} = 1/((2π)^{m/2} σ^{m+i})`. -/
theorem two_rpow_mul_two_rpow_div_pi_rpow {σ : ℝ} (hσ : 0 < σ) (m i : ℕ) :
    1 / 2 ^ ((i : ℝ) / 2) * (2 ^ (((i : ℝ) - m) / 2) /
      (Real.pi ^ ((m : ℝ) / 2) * σ ^ ((m : ℝ) - i)) * (σ ^ i)⁻¹ * (σ ^ i)⁻¹) =
        1 / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ ^ (m + i)) := by
  rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, Real.rpow_sub hσ, Real.rpow_natCast,
    Real.rpow_natCast, show ((i : ℝ) - m) / 2 = (i : ℝ) / 2 - (m : ℝ) / 2 by ring,
    Real.rpow_sub (by norm_num), pow_add]
  have : (0 : ℝ) < 2 ^ ((i : ℝ) / 2) := by positivity
  have : (0 : ℝ) < 2 ^ ((m : ℝ) / 2) := by positivity
  have : 0 < Real.pi ^ ((m : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  have : 0 < σ ^ i := pow_pos hσ i
  have : 0 < σ ^ m := pow_pos hσ m
  field_simp

/-- **The decomposition of the classical filter functions into the generalized Clifford–Hermite
polynomials** [BDeSS03, §5], p. 14, with the corrected constant: for `|α| = i`,
`D_α^{√2σ}(x) = 1/((2π)^{m/2} σ^{m+i}) (α!)^{−1/2}
∑ₛ (−1)^{i−s} σˢ ∂_u^α(uˢ Z_{i,s}(u, x)) H̄_{s,i−s}(x/σ) V^σ(x)`, at every `u = v`, for any
family `Z_{i,s}(u, ·)` of right monogenic Clifford polynomials homogeneous of degree `i − s` with
`(1/i!)⟨u, x⟩ⁱ = ∑ₛ uˢ Z_{i,s}(u, x) xˢ` and `u ↦ uˢ Z_{i,s}(u, x)` smooth. -/
theorem hermiteFilterMulti_smul_one_eq_sum {σ : ℝ} (hσ : 0 < σ) (α : Fin m → ℕ) {i : ℕ}
    (hi : ∑ j, α j = i) {Z : EuclideanPoint m → ℕ → CliffordPolynomial m}
    (hZ : ∀ u x : EuclideanPoint m, ((i.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ i) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (i + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z u s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s)
    (hhom : ∀ u, ∀ s ∈ range (i + 1), Z u s ∈ homogeneousCliffordSubmodule m (i - s))
    (hmono : ∀ u, ∀ s ∈ range (i + 1), PolynomialRightMonogenic (Z u s)) (x : EuclideanPoint m)
    (hsmooth : ∀ s ∈ range (i + 1), CliffordSmooth fun u =>
      CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z u s) x)
    (v : EuclideanPoint m) :
    hermiteFilterMulti (√2 * σ) α (WithLp.toLp 2 x) • (1 : EuclideanCliffordAlgebra m) =
      (1 / ((2 * Real.pi) ^ ((m : ℝ) / 2) * σ ^ (m + i))) •
        (1 / √(∏ j, ((α j).factorial : ℝ))) • ∑ s ∈ range (i + 1), ((-1 : ℝ) ^ (i - s) * σ ^ s) •
          (smoothPartialMulti α (fun u => CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
            cliffordPolynomialRealize m (Z u s) x) v *
              cliffordHermiteFactorBar s (i - s) (σ⁻¹ • x) *
              algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x))) := by
  subst hi
  set i := ∑ j, α j with hi
  set W : ℕ → EuclideanCliffordAlgebra m := fun s => cliffordHermiteFactorBar s (i - s) (σ⁻¹ • x) *
    algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian (σ⁻¹ • x)) with hW
  set f : ℕ → EuclideanPoint m → EuclideanCliffordAlgebra m := fun s u =>
    CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z u s) x
    with hf
  set L : ℕ → EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m := fun s =>
    (2 ^ (((i : ℝ) - m) / 2) / (Real.pi ^ ((m : ℝ) / 2) * σ ^ ((m : ℝ) - i)) *
      (σ ^ i)⁻¹ * (σ ^ i)⁻¹ * ((-1 : ℝ) ^ (i - s) * σ ^ s)) • LinearMap.mulRight ℝ (W s)
    with hLdef
  have hA := hermiteFilterMulti_eq_euclideanPartialMulti_hermiteFilterGeneratingTerm
    (by positivity : 0 < √2 * σ) α (WithLp.toLp 2 x) (WithLp.toLp 2 v)
  have hE : euclideanPartialMulti α (fun u => hermiteFilterGeneratingTerm (√2 * σ) i u
      (WithLp.toLp 2 x)) (WithLp.toLp 2 v) • (1 : EuclideanCliffordAlgebra m) =
        smoothPartialMulti α (fun u => hermiteFilterGeneratingTerm (√2 * σ) i (WithLp.toLp 2 u)
          (WithLp.toLp 2 x) • (1 : EuclideanCliffordAlgebra m)) v := by
    rw [smoothPartialMulti_smul_const, smoothScalarPartialMulti_comp_toLp α
      (fun u : EuclideanSpace ℝ (Fin m) => hermiteFilterGeneratingTerm (√2 * σ) i u
        (WithLp.toLp 2 x))]
  have hfun : (fun u => hermiteFilterGeneratingTerm (√2 * σ) i (WithLp.toLp 2 u)
      (WithLp.toLp 2 x) • (1 : EuclideanCliffordAlgebra m)) =
        fun u => ∑ s ∈ range (i + 1), L s (f s u) := by
    funext u
    rw [hermiteFilterGeneratingTerm_smul_one_eq_sum hσ (hZ u) (hhom u) (hmono u) x,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [hLdef, hf, hW, LinearMap.smul_apply, LinearMap.mulRight_apply, smul_smul, mul_assoc]
  have hsm : ∀ s ∈ range (i + 1), CliffordSmooth fun u => L s (f s u) :=
    fun s hs => (hsmooth s hs).comp_linearMap (L s)
  rw [hA, mul_smul, hE, hfun, smoothPartialMulti_sum α _ hsm, Finset.smul_sum, Finset.smul_sum,
    Finset.smul_sum, ← hi]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(smoothPartialMulti_comp_linearMap α (L s) (hsmooth s hs)).1]
  simp only [hLdef, hW, LinearMap.smul_apply, LinearMap.mulRight_apply, smul_smul]
  rw [← mul_assoc (smoothPartialMulti α _ v)]
  congr 1
  rw [← two_rpow_mul_two_rpow_div_pi_rpow hσ m i]
  ring

/-! ### Parity of `H_{n,k}`, and the combination of (4) with the Proposition -/

/-- **`H_{n,k}` is scalar for `n` even** [BDeSS03, §5], p. 13. -/
theorem cliffordHermiteRadial_even_eq_algebraMap {n : ℕ} (hn : Even n) (k : ℕ) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordHermiteRadial m k n x = algebraMap ℝ (EuclideanCliffordAlgebra m) c := by
  have h2 : n % 2 = 0 := Nat.even_iff.1 hn
  refine ⟨∑ i ∈ range (n / 2 + 1), hermiteCoeff (m + 2 * k) (n % 2) (n / 2) i *
    (-euclideanNormSq x) ^ i, ?_⟩
  rw [cliffordHermiteRadial, hermiteRadial, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, h2, add_zero,
      ι_pow_two_mul_eq_algebraMap,
    map_mul]

/-- **`H_{n,k}` is a vector for `n` odd** [BDeSS03, §5], p. 13: a real multiple of `x`. -/
theorem cliffordHermiteRadial_odd_eq_smul {n : ℕ} (hn : Odd n) (k : ℕ) (x : EuclideanPoint m) :
    ∃ c : ℝ, cliffordHermiteRadial m k n x = c • CliffordAlgebra.ι (euclideanQuadraticForm m) x := by
  have h2 : n % 2 = 1 := Nat.odd_iff.1 hn
  refine ⟨∑ i ∈ range (n / 2 + 1), hermiteCoeff (m + 2 * k) (n % 2) (n / 2) i *
    (-euclideanNormSq x) ^ i, ?_⟩
  rw [cliffordHermiteRadial, hermiteRadial, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, h2, pow_add, pow_one,
    ι_pow_two_mul_eq_algebraMap, ← mul_assoc, ← map_mul, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]

/-- `Z(x) V(x) = V(x) Z(x)`, `V` real. -/
theorem realize_mul_algebraMap_gaussian (Z : CliffordPolynomial m) :
    (fun y => cliffordPolynomialRealize m Z y * algebraMap ℝ (EuclideanCliffordAlgebra m)
      (gaussian y)) = fun y => gaussian y • cliffordPolynomialRealize m Z y := by
  funext y
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

/-- **(4) combined with the Proposition** [BDeSS03, §5], p. 12, with the constant corrected to
`1`: `F_k(u; x) = ∑ₛ (−1)^{k−s} uˢ (Z_{k,s}(u, x) V(x)) ∂ₓˢ`. -/
theorem gaussianDirectionalTerm_eq_sum_smoothRightDirac_gaussian {k : ℕ} {u : EuclideanPoint m}
    {Z : ℕ → CliffordPolynomial m}
    (hZ : ∀ x : EuclideanPoint m, ((k.factorial : ℝ)⁻¹ * (∑ j, u j * x j) ^ k) •
      (1 : EuclideanCliffordAlgebra m) = ∑ s ∈ range (k + 1),
        CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s * cliffordPolynomialRealize m (Z s) x *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x ^ s)
    (hhom : ∀ s ∈ range (k + 1), Z s ∈ homogeneousCliffordSubmodule m (k - s))
    (hmono : ∀ s ∈ range (k + 1), PolynomialRightMonogenic (Z s)) (x : EuclideanPoint m) :
    gaussianDirectionalTerm k u x • (1 : EuclideanCliffordAlgebra m) =
      ∑ s ∈ range (k + 1),
          (-1 : ℝ) ^ (k - s) • (CliffordAlgebra.ι (euclideanQuadraticForm m) u ^ s *
        smoothRightDirac^[s] (fun y => cliffordPolynomialRealize m (Z s) y *
          algebraMap ℝ (EuclideanCliffordAlgebra m) (gaussian y)) x) := by
  rw [gaussianDirectionalTerm_eq_sum_cliffordHermiteFactorBar hZ hhom hmono]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [realize_mul_algebraMap_gaussian, iterate_smoothRightDirac_gaussian_smul_rightMonogenic
    (hhom s hs) (hmono s hs), Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
    mul_smul_comm, mul_assoc]

end CliffordAnalysis
