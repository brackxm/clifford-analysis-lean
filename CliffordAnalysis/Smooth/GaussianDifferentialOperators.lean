/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Smooth.Rodrigues
public import CliffordAnalysis.Scalar.HeckeFourier
public import CliffordAnalysis.Polynomial.BasisConstruction

/-!
# Constant-coefficient differential operators on the Gaussian

[BDeSS03, §5] applies polynomials in the partial derivatives to the Gaussian
`V(x) = e^{−|x|²/2}`: `S_k(∂ₓ) V` for a real polynomial `S_k`, `Z(u, ∂ₓ) V` for a Clifford
polynomial `Z`. This file constructs these operators and computes them on the functions
`V · Q`, `Q` a polynomial: every such operator is computed by substituting the commuting
operators `∂ⱼ − xⱼ` into the polynomial.

## Main results

* `smoothScalarPartialMulti α f` — `∂^α f` for real-valued `f`, the last coordinate
  differentiated first, the real counterpart of `smoothPartialMulti` (`Smooth/Derivative.lean`);
* `scalarPolynomialDiffOp p f = ∑_α p_α ∂^α f` and `cliffordPolynomialDiffOp P f`, the
  substitution `x ↦ ∂ₓ` in a real polynomial `p` and in a Clifford polynomial
  `P = ∑ a ⊗ p` (coefficients on the left: `(a ⊗ p)(∂) f = a · p(∂) f`);
* `gaussianPartialEnd n j = ∂ⱼ − xⱼ` on real polynomials: `∂ⱼ(V q) = V (∂ⱼ − xⱼ) q`
  (`smoothScalarPartial_gaussian_mul_eval`). These operators commute
  (`gaussianPartialEnd_commute`), so substituting them for the variables is an algebra
  homomorphism `gaussianOperator n : ℝ[x] →ₐ End(ℝ[x])`, and `cliffordGaussianOperator n`
  extends it to Clifford polynomials, multiplicatively (`cliffordGaussianOperator_mul`);
* **the transfer** `p(∂)(V q) = V · p(∂ − x) q` (`scalarPolynomialDiffOp_gaussian_mul_eval`)
  and its Clifford form (`cliffordPolynomialDiffOp_gaussian_smul_realize`);
* `gaussianOperator_X_mul` — `[p(∂ − x), xⱼ] = (∂p/∂xⱼ)(∂ − x)`;
* **Hobson's formula** `S(∂) V = (−1)ᵏ S V` for `S` harmonic and homogeneous of degree `k`
  (`gaussianOperator_one_of_harmonic`, `scalarPolynomialDiffOp_gaussian_of_harmonic`), by
  induction on `k` through Euler's identity: the corrected form of the Proposition of
  [BDeSS03, §5], p. 11 (see `Spherical/HermiteFilterGaussianFourier.lean`);
* `cliffordGaussianOperator_position`, `cliffordGaussianOperator_position_pow` —
  `x(∂ − x) = D − x` and `xˢ(∂ − x) = (−1)ˢ Hₛ`, `Hₛ = (x − D)ˢ` (`cliffordHermite`);
  `smoothDirac_gaussian_smul_realize`, `iterate_smoothDirac_gaussian_smul_cliffordPolynomialRealize`
  — `Dˢ(V Q) = V · xˢ(∂ − x) Q`;
* `cliffordGaussianRightDirac`, `smoothRightDirac_gaussian_smul_realize`,
  `iterate_cliffordGaussianRightDirac` — the right Dirac operator `f D_r = ∑ⱼ (∂ⱼ f) eⱼ` on
  `V Q`, commuting with every `P(∂ − x)`: `(P(∂) V) D_rˢ = V · (P xˢ)(∂ − x) 1`;
* `lineDeriv_gaussian_mul_eval`, `iterate_lineDeriv_gaussian_mul_eval` —
  `⟨u, ∂ₓ⟩ᵏ (V q) = V · ⟨u, ∂ − x⟩ᵏ q`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators IsMulCommutative

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Iterated partial derivatives and `p(∂)` on functions -/

/-- The partial derivative `∂^α f = ∂^{α₀}/∂x₀^{α₀} ⋯ ∂^{α_{n−1}}/∂x_{n−1}^{α_{n−1}} f` of a
real-valued function, the last coordinate differentiated first. -/
def smoothScalarPartialMulti (α : Fin n → ℕ) (f : EuclideanPoint n → ℝ) :
    EuclideanPoint n → ℝ :=
  ClassicalAnalysis.multiIndexIterate smoothScalarPartial α f

@[deprecated (since := "2026-11-18")] alias smoothScalarMultiPartial := smoothScalarPartialMulti

/-- **`p(∂) f = ∑_α p_α ∂^α f`**: the real polynomial `p` with the partial derivatives
substituted for the variables, applied to a real-valued function. -/
def scalarPolynomialDiffOp (p : MvPolynomial (Fin n) ℝ) (f : EuclideanPoint n → ℝ) :
    EuclideanPoint n → ℝ :=
  ∑ α ∈ p.support, p.coeff α • smoothScalarPartialMulti α f

/-- The bilinear map `(a, p) ↦ a · p(∂) f` underlying `cliffordPolynomialDiffOp`. -/
def cliffordPolynomialDiffOpBilinear (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanCliffordAlgebra n →ₗ[ℝ] MvPolynomial (Fin n) ℝ →ₗ[ℝ]
      (EuclideanPoint n → EuclideanCliffordAlgebra n) where
  toFun a := (MvPolynomial.basisMonomials (Fin n) ℝ).constr ℝ fun α => a • smoothPartialMulti α f
  map_add' a b := by
    rw [← map_add]
    congr 1
    funext α
    rw [Pi.add_apply, add_smul]
  map_smul' c a := by
    rw [← map_smul]
    congr 1
    funext α
    rw [Pi.smul_apply, smul_assoc, RingHom.id_apply]

/-- **`P(∂) f`** for a Clifford polynomial `P = ∑ a ⊗ p`: `(a ⊗ p)(∂) f = a · p(∂) f`, the
coefficients acting on the left. -/
def cliffordPolynomialDiffOp (P : CliffordPolynomial n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  TensorProduct.lift (cliffordPolynomialDiffOpBilinear f) P

/-- `(a ⊗ p)(∂) f = ∑_α p_α a ∂^α f`. -/
theorem cliffordPolynomialDiffOp_tmul (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordPolynomialDiffOp (CliffordPolynomial.tmul a p) f =
      ∑ α ∈ p.support, p.coeff α • (a • smoothPartialMulti α f) := by
  change (MvPolynomial.basisMonomials (Fin n) ℝ).constr ℝ (fun α => a • smoothPartialMulti α f) p
    = _
  rw [Module.Basis.constr_apply]
  rfl

/-- `(P + Q)(∂) f = P(∂) f + Q(∂) f`. -/
theorem cliffordPolynomialDiffOp_add (P Q : CliffordPolynomial n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordPolynomialDiffOp (P + Q) f =
      cliffordPolynomialDiffOp P f + cliffordPolynomialDiffOp Q f :=
  map_add _ P Q

/-! ### The operators `∂ⱼ − xⱼ` on polynomials -/

/-- `∂ⱼ − xⱼ` on real polynomials: `∂ⱼ(V q) = V (∂ⱼ − xⱼ) q` for `V = e^{−|x|²/2}`. -/
def gaussianPartialEnd (n : ℕ) (j : Fin n) : Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  (MvPolynomial.pderiv j).toLinearMap - LinearMap.mulLeft ℝ (MvPolynomial.X j)

/-- `(∂ⱼ − xⱼ) q = ∂ⱼ q − xⱼ q`. -/
theorem gaussianPartialEnd_apply (j : Fin n) (q : MvPolynomial (Fin n) ℝ) :
    gaussianPartialEnd n j q = MvPolynomial.pderiv j q - MvPolynomial.X j * q :=
  rfl

/-- The operators `∂ⱼ − xⱼ` commute: `[∂ᵢ, xⱼ] = [∂ⱼ, xᵢ] = δᵢⱼ`. -/
theorem gaussianPartialEnd_commute (i j : Fin n) :
    Commute (gaussianPartialEnd n i) (gaussianPartialEnd n j) := by
  classical
  refine LinearMap.ext fun q => ?_
  change gaussianPartialEnd n i (gaussianPartialEnd n j q) =
    gaussianPartialEnd n j (gaussianPartialEnd n i q)
  simp only [gaussianPartialEnd_apply, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    mvPolynomial_pderiv_comm i j q]
  by_cases hij : i = j
  · subst hij; rfl
  · simp only [Pi.single_apply, hij, Ne.symm hij, ite_false]
    ring

/-- The commutative subalgebra of endomorphisms generated by the `∂ⱼ − xⱼ`. -/
def gaussianPartialAlgebra (n : ℕ) : Subalgebra ℝ (Module.End ℝ (MvPolynomial (Fin n) ℝ)) :=
  Algebra.adjoin ℝ (Set.range (gaussianPartialEnd n))

/-- It is commutative, since its generators commute. -/
instance gaussianPartialAlgebra_isMulCommutative (n : ℕ) :
    IsMulCommutative (gaussianPartialAlgebra n) :=
  Algebra.isMulCommutative_adjoin ℝ <| by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact gaussianPartialEnd_commute i j

/-- `∂ⱼ − xⱼ` as an element of the algebra it generates. -/
def gaussianPartialGenerator (n : ℕ) (j : Fin n) : gaussianPartialAlgebra n :=
  ⟨gaussianPartialEnd n j, Algebra.subset_adjoin ⟨j, rfl⟩⟩

/-- **`p ↦ p(∂ − x)`**: substitute the commuting operators `∂ⱼ − xⱼ` for the variables, an
algebra homomorphism into the endomorphisms of the real polynomials. -/
def gaussianOperator (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  (gaussianPartialAlgebra n).val.comp (MvPolynomial.aeval (gaussianPartialGenerator n))

/-- `xⱼ(∂ − x) = ∂ⱼ − xⱼ`. -/
theorem gaussianOperator_X (j : Fin n) :
    gaussianOperator n (MvPolynomial.X j) = gaussianPartialEnd n j := by
  simp [gaussianOperator, gaussianPartialGenerator]

/-- A constant `c` acts as `c`. -/
theorem gaussianOperator_C (c : ℝ) (q : MvPolynomial (Fin n) ℝ) :
    gaussianOperator n (MvPolynomial.C c) q = c • q := by
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]

/-- `p(∂ − x)` is in the algebra generated by the `∂ⱼ − xⱼ`. -/
theorem gaussianOperator_mem (p : MvPolynomial (Fin n) ℝ) :
    gaussianOperator n p ∈ gaussianPartialAlgebra n :=
  (MvPolynomial.aeval (gaussianPartialGenerator n) p).2

/-- `p(∂ − x)` and `q(∂ − x)` commute. -/
theorem gaussianOperator_commute (p q : MvPolynomial (Fin n) ℝ) :
    Commute (gaussianOperator n p) (gaussianOperator n q) := by
  have h := mul_comm (MvPolynomial.aeval (gaussianPartialGenerator n) p)
    (MvPolynomial.aeval (gaussianPartialGenerator n) q)
  exact congrArg Subtype.val h

/-- **The commutator with a coordinate**: `p(∂ − x)(xⱼ q) = xⱼ p(∂ − x) q + (∂ⱼp)(∂ − x) q`,
from `[∂ᵢ − xᵢ, xⱼ] = δᵢⱼ`. -/
theorem gaussianOperator_X_mul (j : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    gaussianOperator n p (MvPolynomial.X j * q) =
      MvPolynomial.X j * gaussianOperator n p q +
        gaussianOperator n (MvPolynomial.pderiv j p) q := by
  classical
  induction p using MvPolynomial.induction_on generalizing q with
  | C a =>
    rw [gaussianOperator_C, gaussianOperator_C, MvPolynomial.pderiv_C, map_zero,
      LinearMap.zero_apply, add_zero, mul_smul_comm]
  | add p r hp hr =>
    simp only [map_add, LinearMap.add_apply, hp, hr]
    ring
  | mul_X p i hp =>
    rw [map_mul (gaussianOperator n) p, mul_apply_eq_comp, gaussianOperator_X,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add,
      map_mul (gaussianOperator n) (MvPolynomial.pderiv j p), LinearMap.add_apply,
      mul_apply_eq_comp, gaussianOperator_X, mul_apply_eq_comp]
    by_cases h : i = j
    · subst h
      have hT : gaussianPartialEnd n i (MvPolynomial.X i * q) =
          MvPolynomial.X i * gaussianPartialEnd n i q + q := by
        simp only [gaussianPartialEnd_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self]
        ring
      rw [hT, map_add, hp, Pi.single_eq_same, mul_one]
      ring
    · have hT : gaussianPartialEnd n i (MvPolynomial.X j * q) =
          MvPolynomial.X j * gaussianPartialEnd n i q := by
        simp only [gaussianPartialEnd_apply, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_X_of_ne (Ne.symm h)]
        ring
      rw [hT, hp, Pi.single_eq_of_ne h, mul_zero, map_zero, LinearMap.zero_apply,
        add_zero]

/-- **Hobson's formula on polynomials**: for `S` harmonic and homogeneous of degree `k`,
`S(∂ − x) 1 = (−1)ᵏ S`. By induction on `k`: Euler's identity `k S = ∑ⱼ xⱼ ∂ⱼS`,
`(∂ⱼ − xⱼ) 1 = −xⱼ`, the commutator `gaussianOperator_X_mul` and `ΔS = 0`. -/
theorem gaussianOperator_one_of_harmonic (k : ℕ) :
    ∀ S : MvPolynomial (Fin n) ℝ, S.IsHomogeneous k → ScalarHarmonic S →
      gaussianOperator n S 1 = (-1 : ℝ) ^ k • S := by
  induction k with
  | zero =>
    intro S hS _
    obtain ⟨c, rfl⟩ : ∃ c, S = MvPolynomial.C c :=
      ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
        ((MvPolynomial.totalDegree_zero_iff_isHomogeneous _).2 hS)⟩
    rw [gaussianOperator_C, pow_zero, one_smul, MvPolynomial.smul_eq_C_mul, mul_one]
  | succ k ih =>
    intro S hS hH
    have hE := hS.sum_X_mul_pderiv
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hj : ∀ j : Fin n, gaussianOperator n (MvPolynomial.X j * MvPolynomial.pderiv j S) 1 =
        -(MvPolynomial.X j * ((-1 : ℝ) ^ k • MvPolynomial.pderiv j S)) -
          gaussianOperator n (MvPolynomial.pderiv j (MvPolynomial.pderiv j S)) 1 := by
      intro j
      have h1 : gaussianPartialEnd n j 1 = -(MvPolynomial.X j * 1) := by
        rw [gaussianPartialEnd_apply, MvPolynomial.pderiv_one, zero_sub]
      rw [mul_comm, map_mul (gaussianOperator n), mul_apply_eq_comp, gaussianOperator_X, h1,
          map_neg,
        gaussianOperator_X_mul, ih _ hS.pderiv (scalarHarmonic_pderiv hH j)]
      ring
    have hΔ : ∑ j : Fin n, MvPolynomial.pderiv j (MvPolynomial.pderiv j S) = 0 := by
      rw [← scalarLaplacian_apply]; exact hH
    have key : ((k + 1 : ℕ) : ℝ) • gaussianOperator n S 1 =
        ((k + 1 : ℕ) : ℝ) • ((-1 : ℝ) ^ (k + 1) • S) := by
      rw [← LinearMap.smul_apply, ← map_smul, Nat.cast_smul_eq_nsmul, ← hE, map_sum,
        LinearMap.sum_apply, Finset.sum_congr rfl fun j _ => hj j, Finset.sum_sub_distrib,
        ← LinearMap.sum_apply, ← map_sum, hΔ, map_zero, LinearMap.zero_apply, sub_zero,
        Finset.sum_neg_distrib]
      simp only [mul_smul_comm, ← Finset.smul_sum, hE]
      rw [smul_comm, pow_succ, mul_neg_one, neg_smul, Nat.cast_smul_eq_nsmul, smul_neg]
    exact smul_right_injective _ hk key

/-- The value of `p(∂ − x)` on a monomial: `∏ⱼ (∂ⱼ − xⱼ)^{αⱼ}`, in the order of the coordinates. -/
theorem gaussianOperator_monomial (α : Fin n →₀ ℕ) :
    gaussianOperator n (MvPolynomial.monomial α 1) =
      ((List.finRange n).map fun j => gaussianPartialEnd n j ^ α j).prod := by
  rw [gaussianOperator, AlgHom.comp_apply, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_def, map_list_prod,
    List.map_map]
  rfl

/-- `p(∂ − x) = ∑_α p_α (∂ − x)^α`. -/
theorem gaussianOperator_eq_sum (p : MvPolynomial (Fin n) ℝ) :
    gaussianOperator n p = ∑ α ∈ p.support,
        p.coeff α • gaussianOperator n (MvPolynomial.monomial α 1) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-! ### The transfer `p(∂)(V q) = V · p(∂ − x) q` -/

/-- **`∂ⱼ(V q) = V (∂ⱼ − xⱼ) q`** for a real polynomial `q`, `V = e^{−|x|²/2}`. -/
theorem smoothScalarPartial_gaussian_mul_eval (j : Fin n) (q : MvPolynomial (Fin n) ℝ) :
    smoothScalarPartial j (fun x => gaussian x * MvPolynomial.eval x q) =
      fun x => gaussian x * MvPolynomial.eval x (gaussianPartialEnd n j q) := by
  classical
  funext x
  have h := (hasDerivAt_gaussian_update x j).mul (mvPolynomial_hasDerivAt_update q j x)
  rw [smoothScalarPartial, show (fun t => gaussian (Function.update x j t) *
    MvPolynomial.eval (Function.update x j t) q) = (fun t => gaussian (Function.update x j t)) *
      fun t => MvPolynomial.eval (Function.update x j t) q from rfl, h.deriv,
    Function.update_eq_self, gaussianPartialEnd_apply, map_sub, map_mul, MvPolynomial.eval_X]
  ring

/-- `∂ⱼᵏ(V q) = V (∂ⱼ − xⱼ)ᵏ q`. -/
theorem iterate_smoothScalarPartial_gaussian_mul_eval (j : Fin n) (k : ℕ)
    (q : MvPolynomial (Fin n) ℝ) :
    (smoothScalarPartial j)^[k] (fun x => gaussian x * MvPolynomial.eval x q) =
      fun x => gaussian x * MvPolynomial.eval x ((gaussianPartialEnd n j ^ k) q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, smoothScalarPartial_gaussian_mul_eval, pow_succ',
      mul_apply_eq_comp]

/-- `∂^α (V q) = V (∂ − x)^α q`. -/
theorem smoothScalarPartialMulti_gaussian_mul_eval (α : Fin n →₀ ℕ)
    (q : MvPolynomial (Fin n) ℝ) :
    smoothScalarPartialMulti α (fun x => gaussian x * MvPolynomial.eval x q) =
      fun x => gaussian x *
        MvPolynomial.eval x (gaussianOperator n (MvPolynomial.monomial α 1) q) := by
  rw [gaussianOperator_monomial, smoothScalarPartialMulti, ClassicalAnalysis.multiIndexIterate]
  induction (List.finRange n) with
  | nil => simp
  | cons j l ih =>
    rw [List.foldr_cons, ih, iterate_smoothScalarPartial_gaussian_mul_eval, List.map_cons,
      List.prod_cons, mul_apply_eq_comp]

@[deprecated (since := "2026-11-18")]
alias smoothScalarMultiPartial_gaussian_mul_eval := smoothScalarPartialMulti_gaussian_mul_eval

/-- **The transfer**: `p(∂)(V q) = V · p(∂ − x) q` for real polynomials `p`, `q`. -/
theorem scalarPolynomialDiffOp_gaussian_mul_eval (p q : MvPolynomial (Fin n) ℝ) :
    scalarPolynomialDiffOp p (fun x => gaussian x * MvPolynomial.eval x q) =
      fun x => gaussian x * MvPolynomial.eval x (gaussianOperator n p q) := by
  funext x
  rw [scalarPolynomialDiffOp, gaussianOperator_eq_sum p, LinearMap.sum_apply, map_sum,
    Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Pi.smul_apply, smoothScalarPartialMulti_gaussian_mul_eval, LinearMap.smul_apply,
    MvPolynomial.smul_eval, smul_eq_mul]
  ring

/-- **Hobson's formula** (the corrected Proposition of [BDeSS03, §5], p. 11): for `S` harmonic
and homogeneous of degree `k`, `S(∂) e^{−|x|²/2} = (−1)ᵏ S(x) e^{−|x|²/2}`. -/
theorem scalarPolynomialDiffOp_gaussian_of_harmonic {k : ℕ} {S : MvPolynomial (Fin n) ℝ}
    (hS : S.IsHomogeneous k) (hH : ScalarHarmonic S) (x : EuclideanPoint n) :
    scalarPolynomialDiffOp S gaussian x = (-1) ^ k * MvPolynomial.eval x S * gaussian x := by
  have h := congrFun (scalarPolynomialDiffOp_gaussian_mul_eval S 1) x
  simp only [map_one, mul_one] at h
  rw [show (gaussian : EuclideanPoint n → ℝ) = fun x => gaussian x from rfl, h,
    gaussianOperator_one_of_harmonic k S hS hH, MvPolynomial.smul_eval]
  ring

/-! ### Clifford polynomials -/

/-- `(∂ⱼ − xⱼ)` acting on the polynomial factor of a Clifford polynomial, realized:
`∂ⱼ Q − xⱼ Q`. -/
theorem cliffordPolynomialRealize_lTensor_gaussianPartialEnd (j : Fin n)
    (Q : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n
        ((gaussianPartialEnd n j).lTensor (EuclideanCliffordAlgebra n) Q) x =
      cliffordPolynomialRealize n (polynomialPartialDerivative j Q) x -
        x j • cliffordPolynomialRealize n Q x := by
  induction Q using TensorProduct.inductionOn with
  | tmul a q =>
    change cliffordPolynomialRealize n (CliffordPolynomial.tmul a (gaussianPartialEnd n j q)) x =
      cliffordPolynomialRealize n (polynomialPartialDerivative j (CliffordPolynomial.tmul a q)) x -
        x j • cliffordPolynomialRealize n (CliffordPolynomial.tmul a q) x
    rw [polynomialPartialDerivative_tmul, cliffordPolynomialRealize_tmul,
      cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, gaussianPartialEnd_apply,
      map_sub, map_mul, MvPolynomial.eval_X, sub_smul, mul_smul]
  | add P Q hP hQ =>
    simp only [map_add, Pi.add_apply, hP, hQ, smul_add]
    abel

/-- **`∂ⱼ(V Q) = V (∂ⱼ − xⱼ) Q`** for a Clifford polynomial `Q`. -/
theorem smoothPartial_gaussian_smul_realize (j : Fin n) (Q : CliffordPolynomial n) :
    smoothPartial j (fun x => gaussian x • cliffordPolynomialRealize n Q x) =
      fun x => gaussian x • cliffordPolynomialRealize n
        ((gaussianPartialEnd n j).lTensor (EuclideanCliffordAlgebra n) Q) x := by
  funext x
  rw [smoothPartial_gaussian_smul j
      ((cliffordPolynomialRealize_smooth Q).differentiable_cliffordCoordinates x),
    smoothPartial_cliffordPolynomialRealize, cliffordPolynomialRealize_lTensor_gaussianPartialEnd]
  module

/-- `∂ⱼᵏ(V Q) = V (∂ⱼ − xⱼ)ᵏ Q`. -/
theorem iterate_smoothPartial_gaussian_smul_realize (j : Fin n) (k : ℕ)
    (Q : CliffordPolynomial n) :
    (smoothPartial j)^[k] (fun x => gaussian x • cliffordPolynomialRealize n Q x) =
      fun x => gaussian x • cliffordPolynomialRealize n
        ((gaussianPartialEnd n j ^ k).lTensor (EuclideanCliffordAlgebra n) Q) x := by
  induction k with
  | zero => simp [Module.End.one_eq_id, LinearMap.lTensor_id]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, smoothPartial_gaussian_smul_realize, pow_succ',
      LinearMap.lTensor_mul, mul_apply_eq_comp]

/-- `∂^α (V Q) = V (∂ − x)^α Q` for a Clifford polynomial `Q`. -/
theorem smoothPartialMulti_gaussian_smul_realize (α : Fin n →₀ ℕ) (Q : CliffordPolynomial n) :
    smoothPartialMulti α (fun x => gaussian x • cliffordPolynomialRealize n Q x) =
      fun x => gaussian x • cliffordPolynomialRealize n
        ((gaussianOperator n (MvPolynomial.monomial α 1)).lTensor (EuclideanCliffordAlgebra n) Q)
          x := by
  rw [gaussianOperator_monomial, smoothPartialMulti_eq_multiIndexIterate,
    ClassicalAnalysis.multiIndexIterate]
  induction (List.finRange n) with
  | nil => simp [Module.End.one_eq_id, LinearMap.lTensor_id]
  | cons j l ih =>
    rw [List.foldr_cons, ih, iterate_smoothPartial_gaussian_smul_realize, List.map_cons,
      List.prod_cons, LinearMap.lTensor_mul, mul_apply_eq_comp]

/-- `P ↦ P(∂ − x)` on Clifford polynomials: `(a ⊗ p)(∂ − x) = (a ·) ⊗ p(∂ − x)`, the
Clifford coefficient multiplying on the left. -/
def cliffordGaussianOperator (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] Module.End ℝ (CliffordPolynomial n) :=
  TensorProduct.lift ((TensorProduct.mapBilinear (σ₁₂ := RingHom.id ℝ)
    (M := EuclideanCliffordAlgebra n) (N := MvPolynomial (Fin n) ℝ)
    (M₂ := EuclideanCliffordAlgebra n) (N₂ := MvPolynomial (Fin n) ℝ)).compl₁₂
    (LinearMap.mul ℝ (EuclideanCliffordAlgebra n)) (gaussianOperator n).toLinearMap)

/-- `(a ⊗ p)(∂ − x) = (a ·) ⊗ p(∂ − x)`. -/
theorem cliffordGaussianOperator_tmul (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) :
    cliffordGaussianOperator n (CliffordPolynomial.tmul a p) =
      TensorProduct.map (LinearMap.mulLeft ℝ a) (gaussianOperator n p) :=
  rfl

/-- Realization of `((a ·) ⊗ f) Q` is `a` times the realization of `(id ⊗ f) Q`. -/
theorem cliffordPolynomialRealize_map_mulLeft (a : EuclideanCliffordAlgebra n)
    (f : Module.End ℝ (MvPolynomial (Fin n) ℝ)) (Q : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (TensorProduct.map (LinearMap.mulLeft ℝ a) f Q) x =
      a * cliffordPolynomialRealize n (f.lTensor (EuclideanCliffordAlgebra n) Q) x := by
  induction Q using TensorProduct.inductionOn with
  | tmul b q =>
    change cliffordPolynomialRealize n (CliffordPolynomial.tmul (a * b) (f q)) x =
      a * cliffordPolynomialRealize n (CliffordPolynomial.tmul b (f q)) x
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, mul_smul_comm]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ, mul_add]

/-- **The transfer for Clifford polynomials**: `P(∂)(V Q) = V · P(∂ − x) Q`. -/
theorem cliffordPolynomialDiffOp_gaussian_smul_realize (P Q : CliffordPolynomial n) :
    cliffordPolynomialDiffOp P (fun x => gaussian x • cliffordPolynomialRealize n Q x) =
      fun x => gaussian x • cliffordPolynomialRealize n (cliffordGaussianOperator n P Q) x := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    funext x
    have hL : ∀ f : Module.End ℝ (MvPolynomial (Fin n) ℝ),
        f.lTensor (EuclideanCliffordAlgebra n) = LinearMap.lTensorHom _ f := fun _ => rfl
    rw [show (a ⊗ₜ[ℝ] p : CliffordPolynomial n) = CliffordPolynomial.tmul a p from rfl,
      cliffordPolynomialDiffOp_tmul, cliffordGaussianOperator_tmul,
      cliffordPolynomialRealize_map_mulLeft, gaussianOperator_eq_sum p, hL, map_sum,
      LinearMap.sum_apply, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, smoothPartialMulti_gaussian_smul_realize, map_smul,
      LinearMap.smul_apply, map_smul, Pi.smul_apply, ← hL, smul_eq_mul, mul_smul_comm,
      smul_comm, mul_smul_comm]
  | add P P' hP hP' =>
    funext x
    rw [cliffordPolynomialDiffOp_add, Pi.add_apply, hP, hP', map_add, LinearMap.add_apply, map_add,
      Pi.add_apply, smul_add]

/-- `P ↦ P(∂ − x)` is multiplicative. -/
theorem cliffordGaussianOperator_mul (P Q : CliffordPolynomial n) :
    cliffordGaussianOperator n (P * Q) =
      cliffordGaussianOperator n P * cliffordGaussianOperator n Q := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    induction Q using TensorProduct.inductionOn with
    | tmul b q =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      change cliffordGaussianOperator n (CliffordPolynomial.tmul (a * b) (p * q)) =
        cliffordGaussianOperator n (CliffordPolynomial.tmul a p) *
          cliffordGaussianOperator n (CliffordPolynomial.tmul b q)
      rw [cliffordGaussianOperator_tmul, cliffordGaussianOperator_tmul,
        cliffordGaussianOperator_tmul, map_mul (gaussianOperator n), LinearMap.mulLeft_mul,
        ← TensorProduct.map_mul]
      rfl
    | add Q Q' hQ hQ' => rw [mul_add, map_add, map_add, hQ, hQ', mul_add]
  | add P P' hP hP' => rw [add_mul, map_add, map_add, hP, hP', add_mul]

/-- `1(∂ − x) = 1`. -/
theorem cliffordGaussianOperator_one : cliffordGaussianOperator n 1 = 1 := by
  rw [Algebra.TensorProduct.one_def]
  change cliffordGaussianOperator n (CliffordPolynomial.tmul 1 1) = 1
  rw [cliffordGaussianOperator_tmul, map_one, LinearMap.mulLeft_one]
  exact TensorProduct.map_one

/-- `(Pˢ)(∂ − x) = P(∂ − x)ˢ`. -/
theorem cliffordGaussianOperator_pow (P : CliffordPolynomial n) (s : ℕ) :
    cliffordGaussianOperator n (P ^ s) = cliffordGaussianOperator n P ^ s := by
  induction s with
  | zero => rw [pow_zero, pow_zero, cliffordGaussianOperator_one]
  | succ s ih => rw [pow_succ, pow_succ, cliffordGaussianOperator_mul, ih]

/-- A constant Clifford coefficient: `(c ⊗ 1)(∂ − x) Q = c Q`. -/
theorem cliffordGaussianOperator_ofClifford (c : EuclideanCliffordAlgebra n)
    (Q : CliffordPolynomial n) :
    cliffordGaussianOperator n (CliffordPolynomial.ofClifford c) Q =
      CliffordPolynomial.ofClifford c * Q := by
  induction Q using TensorProduct.inductionOn with
  | tmul b q =>
    rw [CliffordPolynomial.ofClifford, cliffordGaussianOperator_tmul, map_one,
      TensorProduct.map_tmul]
    rw [CliffordPolynomial.tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  | add Q Q' hQ hQ' => rw [map_add, hQ, hQ', mul_add]

/-- Right multiplication by a constant commutes with `P(∂ − x)`. -/
theorem cliffordGaussianOperator_mul_ofClifford (P Q : CliffordPolynomial n)
    (c : EuclideanCliffordAlgebra n) :
    cliffordGaussianOperator n P (Q * CliffordPolynomial.ofClifford c) =
      cliffordGaussianOperator n P Q * CliffordPolynomial.ofClifford c := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    induction Q using TensorProduct.inductionOn with
    | tmul b q =>
      rw [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      change cliffordGaussianOperator n (CliffordPolynomial.tmul a p) ((b * c) ⊗ₜ[ℝ] q) =
        cliffordGaussianOperator n (CliffordPolynomial.tmul a p) (b ⊗ₜ[ℝ] q) * (c ⊗ₜ[ℝ] 1)
      rw [cliffordGaussianOperator_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, mul_assoc]
    | add Q Q' hQ hQ' => rw [add_mul, map_add, map_add, hQ, hQ', add_mul]
  | add P P' hP hP' => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, hP, hP', add_mul]

/-- `(∂ⱼ − xⱼ)` on the polynomial factor is `xⱼ(∂ − x)`. -/
theorem lTensor_gaussianPartialEnd_eq (j : Fin n) :
    (gaussianPartialEnd n j).lTensor (EuclideanCliffordAlgebra n) =
      cliffordGaussianOperator n (CliffordPolynomial.ofMvPolynomial (MvPolynomial.X j)) := by
  rw [CliffordPolynomial.ofMvPolynomial, cliffordGaussianOperator_tmul, gaussianOperator_X,
    LinearMap.mulLeft_one]
  rfl

/-- `P(∂ − x)` commutes with `(∂ⱼ − xⱼ)` on the polynomial factor. -/
theorem cliffordGaussianOperator_lTensor_comm (P : CliffordPolynomial n) (j : Fin n)
    (Q : CliffordPolynomial n) :
    cliffordGaussianOperator n P ((gaussianPartialEnd n j).lTensor _ Q) =
      (gaussianPartialEnd n j).lTensor _ (cliffordGaussianOperator n P Q) := by
  rw [lTensor_gaussianPartialEnd_eq, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    ← cliffordGaussianOperator_mul, ← cliffordGaussianOperator_mul,
    (CliffordPolynomial.commute_ofMvPolynomial _ P).eq]

/-- The position vector `x = ∑ⱼ eⱼ xⱼ` as a Clifford polynomial. -/
abbrev cliffordPositionPolynomial (n : ℕ) : CliffordPolynomial n :=
  polynomialPosition (CliffordPolynomial.ofClifford 1)

/-- **`x(∂ − x) = D − x`**: substituting `∂ − x` into the position vector gives `D − x`. -/
theorem cliffordGaussianOperator_position (Q : CliffordPolynomial n) :
    cliffordGaussianOperator n (cliffordPositionPolynomial n) Q =
      polynomialDirac Q - polynomialPosition Q := by
  have hpos : cliffordPositionPolynomial n = ∑ i, CliffordPolynomial.tmul
      (euclideanCliffordGenerator i) (MvPolynomial.X i) := by
    rw [cliffordPositionPolynomial, CliffordPolynomial.ofClifford, polynomialPosition_tmul]
    simp only [mul_one]
  rw [hpos, map_sum, LinearMap.sum_apply, polynomialDirac_eq_sum, polynomialPosition_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← euclideanCliffordGenerator]
  induction Q using TensorProduct.inductionOn with
  | tmul b q =>
    change cliffordGaussianOperator n _ (CliffordPolynomial.tmul b q) =
      euclideanCliffordGenerator i • polynomialPartialDerivative i (CliffordPolynomial.tmul b q) -
        euclideanCliffordGenerator i • polynomialCoordinateMultiplication i
          (CliffordPolynomial.tmul b q)
    rw [cliffordGaussianOperator_tmul, polynomialPartialDerivative_tmul,
      polynomialCoordinateMultiplication_tmul, gaussianOperator_X, CliffordPolynomial.tmul,
      CliffordPolynomial.tmul, CliffordPolynomial.tmul, TensorProduct.map_tmul,
      LinearMap.mulLeft_apply, gaussianPartialEnd_apply, TensorProduct.tmul_sub,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul]
  | add Q Q' hQ hQ' =>
    rw [map_add, hQ, hQ', map_add, map_add, smul_add, smul_add]
    abel

/-- `xˢ(∂ − x) = (D − x)ˢ = (−1)ˢ Hₛ`, `Hₛ = (x − D)ˢ` the Clifford–Hermite operator. -/
theorem cliffordGaussianOperator_position_pow (s : ℕ) (Q : CliffordPolynomial n) :
    cliffordGaussianOperator n (cliffordPositionPolynomial n ^ s) Q =
      (-1 : ℝ) ^ s • cliffordHermite s Q := by
  induction s with
  | zero => rw [pow_zero, cliffordGaussianOperator_one, pow_zero, one_smul, cliffordHermite_zero,
      one_apply_eq_self]
  | succ s ih =>
    rw [pow_succ', cliffordGaussianOperator_mul, mul_apply_eq_comp, ih, map_smul,
      cliffordGaussianOperator_position, cliffordHermite_succ, pow_succ, mul_neg_one]
    module

/-- **`D(V Q) = V (D − x) Q = V · x(∂ − x) Q`**. -/
theorem smoothDirac_gaussian_smul_realize (Q : CliffordPolynomial n) :
    smoothDirac (fun x => gaussian x • cliffordPolynomialRealize n Q x) =
      fun x => gaussian x • cliffordPolynomialRealize n
        (cliffordGaussianOperator n (cliffordPositionPolynomial n) Q) x := by
  funext x
  rw [smoothDirac_gaussian_smul
      ((cliffordPolynomialRealize_smooth Q).differentiable_cliffordCoordinates x),
    cliffordGaussianOperator_position, map_sub, smoothDirac_cliffordPolynomialRealize,
    cliffordPolynomialRealize_polynomialPosition]
  rfl

/-- `Dˢ(V Q) = V · xˢ(∂ − x) Q`. -/
theorem iterate_smoothDirac_gaussian_smul_cliffordPolynomialRealize (s : ℕ)
    (Q : CliffordPolynomial n) :
    smoothDirac^[s] (fun x => gaussian x • cliffordPolynomialRealize n Q x) =
      fun x => gaussian x • cliffordPolynomialRealize n
        (cliffordGaussianOperator n (cliffordPositionPolynomial n ^ s) Q) x := by
  induction s with
  | zero => simp [cliffordGaussianOperator_one]
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, smoothDirac_gaussian_smul_realize, pow_succ',
      cliffordGaussianOperator_mul, mul_apply_eq_comp]

/-- Realization of `Q c` for a constant `c`. -/
theorem cliffordPolynomialRealize_mul_ofClifford (Q : CliffordPolynomial n)
    (c : EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (Q * CliffordPolynomial.ofClifford c) x =
      cliffordPolynomialRealize n Q x * c := by
  induction Q using TensorProduct.inductionOn with
  | tmul a q =>
    rw [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    change cliffordPolynomialRealize n (CliffordPolynomial.tmul (a * c) q) x =
      cliffordPolynomialRealize n (CliffordPolynomial.tmul a q) x * c
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, smul_mul_assoc]
  | add P Q hP hQ => rw [add_mul, map_add, Pi.add_apply, hP, hQ, map_add, Pi.add_apply, add_mul]

/-- The right Dirac operator `Q ↦ ∑ⱼ ((∂ⱼ − xⱼ) Q) eⱼ` on Clifford polynomials:
`(V Q) D_r = V · (Q ↦ ∑ⱼ ((∂ⱼ − xⱼ)Q) eⱼ)`. -/
def cliffordGaussianRightDirac (n : ℕ) : Module.End ℝ (CliffordPolynomial n) :=
  ∑ j, LinearMap.mulRight ℝ (CliffordPolynomial.ofClifford (euclideanCliffordGenerator j)) ∘ₗ
    (gaussianPartialEnd n j).lTensor (EuclideanCliffordAlgebra n)

/-- The right Dirac operator on Clifford polynomials, applied. -/
theorem cliffordGaussianRightDirac_apply (Q : CliffordPolynomial n) :
    cliffordGaussianRightDirac n Q = ∑ j, (gaussianPartialEnd n j).lTensor _ Q *
      CliffordPolynomial.ofClifford (euclideanCliffordGenerator j) := by
  simp [cliffordGaussianRightDirac]

/-- **`(V Q) D_r = V · ∑ⱼ ((∂ⱼ − xⱼ)Q) eⱼ`**, `f D_r = ∑ⱼ (∂ⱼ f) eⱼ`. -/
theorem smoothRightDirac_gaussian_smul_realize (Q : CliffordPolynomial n) :
    smoothRightDirac (fun x => gaussian x • cliffordPolynomialRealize n Q x) =
      fun x => gaussian x • cliffordPolynomialRealize n (cliffordGaussianRightDirac n Q) x := by
  funext x
  rw [smoothRightDirac, cliffordGaussianRightDirac_apply, map_sum, Finset.sum_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smoothPartial_gaussian_smul_realize, cliffordPolynomialRealize_mul_ofClifford,
    smul_mul_assoc]
  rfl

/-- `D_rˢ(V Q) = V · (∑ⱼ ((∂ⱼ − xⱼ) ·) eⱼ)ˢ Q`. -/
theorem iterate_smoothRightDirac_gaussian_smul_realize (s : ℕ) (Q : CliffordPolynomial n) :
    smoothRightDirac^[s] (fun x => gaussian x • cliffordPolynomialRealize n Q x) =
      fun x => gaussian x • cliffordPolynomialRealize n ((cliffordGaussianRightDirac n)^[s] Q)
        x := by
  induction s generalizing Q with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply, smoothRightDirac_gaussian_smul_realize, ih,
      Function.iterate_succ_apply]

/-- The right Dirac operator commutes with every `P(∂ − x)`: the Clifford coefficients of
`P(∂ − x)` act on the left, the generators of the right Dirac operator on the right. -/
theorem cliffordGaussianRightDirac_cliffordGaussianOperator (P Q : CliffordPolynomial n) :
    cliffordGaussianRightDirac n (cliffordGaussianOperator n P Q) =
      cliffordGaussianOperator n P (cliffordGaussianRightDirac n Q) := by
  rw [cliffordGaussianRightDirac_apply, cliffordGaussianRightDirac_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordGaussianOperator_mul_ofClifford, cliffordGaussianOperator_lTensor_comm]

/-- `1 D_r = x(∂ − x) 1`, both `∑ⱼ eⱼ ⊗ (−xⱼ)`. -/
theorem cliffordGaussianRightDirac_one :
    cliffordGaussianRightDirac n (CliffordPolynomial.ofClifford 1) =
      cliffordGaussianOperator n (cliffordPositionPolynomial n)
        (CliffordPolynomial.ofClifford 1) := by
  rw [cliffordGaussianRightDirac_apply, cliffordGaussianOperator_position,
      polynomialDirac_ofClifford,
    zero_sub, polynomialPosition_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CliffordPolynomial.ofClifford, CliffordPolynomial.ofClifford, CliffordPolynomial.tmul,
    CliffordPolynomial.tmul, LinearMap.lTensor_tmul, gaussianPartialEnd_apply,
    MvPolynomial.pderiv_one, zero_sub, mul_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one]
  change _ = -(euclideanCliffordGenerator j • (CliffordPolynomial.tmul 1 (MvPolynomial.X j * 1)))
  rw [CliffordPolynomial.tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, mul_one,
    TensorProduct.tmul_neg]

/-- **`(P V) D_rˢ` on polynomials**: `(∑ⱼ ((∂ⱼ − xⱼ) ·) eⱼ)ˢ (P(∂ − x) 1) = (P xˢ)(∂ − x) 1`. -/
theorem iterate_cliffordGaussianRightDirac (s : ℕ) (P : CliffordPolynomial n) :
    (cliffordGaussianRightDirac n)^[s]
        (cliffordGaussianOperator n P (CliffordPolynomial.ofClifford 1)) =
      cliffordGaussianOperator n (P * cliffordPositionPolynomial n ^ s)
        (CliffordPolynomial.ofClifford 1) := by
  induction s with
  | zero => rw [Function.iterate_zero, id, pow_zero, mul_one]
  | succ s ih =>
    rw [Function.iterate_succ_apply', ih, cliffordGaussianRightDirac_cliffordGaussianOperator,
      cliffordGaussianRightDirac_one, ← mul_apply_eq_comp, ← cliffordGaussianOperator_mul,
      pow_succ, mul_assoc]

/-! ### Directional derivatives -/

/-- `∂f/∂xⱼ (x)` is the Fréchet derivative of `f` at `x` along `eⱼ` where `f` is differentiable. -/
theorem smoothScalarPartial_eq_fderiv {f : EuclideanPoint n → ℝ} {x : EuclideanPoint n}
    (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    smoothScalarPartial j f x = fderiv ℝ f x (Pi.single j 1) := by
  classical
  have hf' : DifferentiableAt ℝ f (Function.update x j (x j)) := by
    rwa [Function.update_eq_self]
  have h := hf'.hasFDerivAt.comp_hasDerivAt (x j) (hasDerivAt_update x j (x j))
  rw [Function.update_eq_self] at h
  exact h.deriv

/-- **The directional derivative on the Gaussian**: `∂_u(V q) = V · ⟨u, ∂ − x⟩ q`, with
`⟨u, x⟩ = ∑ⱼ uⱼ xⱼ`. -/
theorem lineDeriv_gaussian_mul_eval (u : EuclideanPoint n) (q : MvPolynomial (Fin n) ℝ)
    (x : EuclideanPoint n) :
    lineDeriv ℝ (fun y => gaussian y * MvPolynomial.eval y q) x u =
      gaussian x * MvPolynomial.eval x (gaussianOperator n
        (∑ j, MvPolynomial.C (u j) * MvPolynomial.X j) q) := by
  classical
  have hd : Differentiable ℝ (fun y => gaussian y * MvPolynomial.eval y q) :=
    (contDiff_gaussian.mul (scalarPolynomialRealize_contDiff q)).differentiable (by simp)
  have hu : u = ∑ j, u j • Pi.single j (1 : ℝ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [(hd x).lineDeriv_eq_fderiv, hu, map_sum]
  simp only [map_smul, smul_eq_mul, ← smoothScalarPartial_eq_fderiv (hd x),
    smoothScalarPartial_gaussian_mul_eval]
  rw [← hu, map_sum, LinearMap.sum_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul (gaussianOperator n), mul_apply_eq_comp, gaussianOperator_C, gaussianOperator_X,
    MvPolynomial.smul_eval]
  ring

/-- **`∂_uᵏ(V q) = V · ⟨u, ∂ − x⟩ᵏ q`**. -/
theorem iterate_lineDeriv_gaussian_mul_eval (u : EuclideanPoint n) (k : ℕ)
    (q : MvPolynomial (Fin n) ℝ) :
    (fun g y => lineDeriv ℝ g y u)^[k] (fun y => gaussian y * MvPolynomial.eval y q) =
      fun x => gaussian x * MvPolynomial.eval x (gaussianOperator n
        ((∑ j, MvPolynomial.C (u j) * MvPolynomial.X j) ^ k) q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    rw [lineDeriv_gaussian_mul_eval, pow_succ', map_mul (gaussianOperator n), mul_apply_eq_comp]

end CliffordAnalysis
