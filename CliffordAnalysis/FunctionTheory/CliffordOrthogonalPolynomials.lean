/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CliffordHeavisideIntegral
public import ClassicalAnalysis.SpecialFunctions.GeneralizedHermite
public import ClassicalAnalysis.SpecialFunctions.HalfRangeRecurrence
public import CliffordAnalysis.CKSmooth.HermiteGenerating
public import Mathlib.RingTheory.Polynomial.Tower

/-!
# Clifford algebra-valued orthogonal polynomials in `ℝᵐ`

[BDeSS05, §§4–6]: real polynomials orthogonal on the real line, evaluated at `ix`, give
`ℂ_m`-valued polynomials orthogonal on `ℝᵐ` (`FunctionTheory/CliffordHeavisideIntegral.lean`).

* **The generalized Clifford–Hermite polynomials** `K_n(ix)` (`generalizedCliffordHermite`), the
  generalized Hermite polynomials `K_n^{(m−1)}` at `ix`: their recurrence, their Laguerre form
  `K_{2n}(ix) = (−1)ⁿ n! L_n^{(m/2−1)}(|x|²)`, `K_{2n+1}(ix) = (−1)ⁿ n! ix L_n^{(m/2)}(|x|²)`, the
  first six, and their relation `K_{2n}(ix) = (−1)ⁿ 2^{−n} H_{2n,m}(√2 x)`,
  `K_{2n+1}(ix) = (−1)ⁿ i 2^{−(n+1/2)} H_{2n+1,m}(√2 x)` to the radial Clifford–Hermite polynomials,
  read as [DSS92]'s `H_s(1) = (x − ∂)ˢ 1` (`cliffordHermite`); they are orthogonal on `ℝᵐ` for
  `e^{−|x|²}` (`integral_conj_generalizedCliffordHermite_mul`).
* **The Clifford–Laguerre polynomials** `L_n^{(α)}(ix)` (`cliffordLaguerre`), `L_n^{(α+m−1)}` at
  `ix`, orthogonal on `ℝᵐ` for `e^{−ix}(ix)^α P⁺`, `α > −m`
  (`integral_conj_cliffordLaguerre_mul`), with `(ix)^α = r^α(P⁺ + e^{iπα} P⁻)` (`iVecRPow`), so
  that `e^{−ix}(ix)^α P⁺ = e^{−r} r^α P⁺`.
* **The half-range Clifford–Hermite polynomials**: a family `φₙ` orthogonal on `[0, ∞)` for
  `x^{m−1} e^{−x²}` gives `φₙ(ix)` orthogonal on `ℝᵐ` for `e^{−(ix)²} P⁺`
  (`integral_conj_halfRange_mul`), with `φ₁(ix)` and `φ₂(ix)` as in
  `ClassicalAnalysis/SpecialFunctions/HalfRangeHermite.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct Polynomial MeasureTheory Set Finset

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ℂₘ" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra m

/-! ### Real polynomials at `ix` -/

/-- `(r : ℂ) • 1 = algebraMap ℝ ℂₘ r`. -/
theorem ofReal_smul_one_complexClifford (r : ℝ) :
    ((r : ℂ) • (1 : ℂₘ)) = algebraMap ℝ ℂₘ r :=
  (Complex.coe_smul r (1 : ℂₘ)).trans (Algebra.algebraMap_eq_smul_one r).symm

/-- `algebraMap ℝ ℂₘ c * y = (c : ℂ) • y`. -/
theorem algebraMap_real_mul_complexClifford (c : ℝ) (y : ℂₘ) :
    algebraMap ℝ ℂₘ c * y = (c : ℂ) • y := by
  rw [← ofReal_smul_one_complexClifford, smul_mul_assoc, one_mul]

theorem aeval_ofReal_complex (P : ℝ[X]) (r : ℝ) : aeval (r : ℂ) P = ((P.eval r : ℝ) : ℂ) := by
  rw [aeval_def, show (r : ℂ) = algebraMap ℝ ℂ r from rfl, eval₂_at_apply]
  rfl

/-- `P(ix) = P(r) P⁺ + P(−r) P⁻` for a real polynomial `P`. -/
theorem aeval_iVec_map (P : ℝ[X]) (x : EuclideanPoint m) :
    aeval (iVec x) (P.map (algebraMap ℝ ℂ)) =
      ((P.eval (euclideanNorm x) : ℝ) : ℂ) • cliffordHeavisidePos x +
        ((P.eval (-euclideanNorm x) : ℝ) : ℂ) • cliffordHeavisideNeg x := by
  rw [aeval_iVec, eval_map_algebraMap, eval_map_algebraMap, ← Complex.ofReal_neg,
    aeval_ofReal_complex, aeval_ofReal_complex]

/-- A real polynomial at `ix` is self-conjugate. -/
theorem complexCliffordConj_aeval_iVec_map (P : ℝ[X]) (x : EuclideanPoint m) :
    complexCliffordConj m (aeval (iVec x) (P.map (algebraMap ℝ ℂ))) =
      aeval (iVec x) (P.map (algebraMap ℝ ℂ)) := by
  rw [aeval_iVec_map, map_add, complexCliffordConj_smul, complexCliffordConj_smul,
    complexCliffordConj_cliffordHeavisidePos, complexCliffordConj_cliffordHeavisideNeg,
    Complex.conj_ofReal, Complex.conj_ofReal]

/-- `c P⁺ + c P⁻ = c`. -/
theorem smul_cliffordHeavisidePos_add_smul_cliffordHeavisideNeg_self (c : ℂ) (x : EuclideanPoint m) :
    c • cliffordHeavisidePos x + c • cliffordHeavisideNeg x = c • (1 : ℂₘ) := by
  rw [← smul_add, cliffordHeavisidePos_add_cliffordHeavisideNeg]

/-- `P(x²)` at `ix` is `P(|x|²)`. -/
theorem aeval_iVec_comp_X_sq (P : ℝ[X]) (x : EuclideanPoint m) :
    aeval (iVec x) ((P.comp (X ^ 2)).map (algebraMap ℝ ℂ)) =
      ((P.eval (euclideanNormSq x) : ℝ) : ℂ) • (1 : ℂₘ) := by
  rw [aeval_iVec_map]
  simp only [eval_comp, eval_pow, eval_X, neg_sq, sq_euclideanNorm]
  exact smul_cliffordHeavisidePos_add_smul_cliffordHeavisideNeg_self _ x

/-- `|r|^k e^{−r²} P(r)` is integrable on `ℝ`. -/
theorem integrable_abs_pow_mul_exp_neg_sq_mul_eval (k : ℕ) (P : ℝ[X]) :
    Integrable fun r : ℝ => |r| ^ k * Real.exp (-r ^ 2) * P.eval r := by
  have hg : ∀ N : ℕ, Integrable fun r : ℝ => r ^ N * Real.exp (-r ^ 2) := fun N => by
    have := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := N) (by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith)
    simpa [Real.rpow_natCast] using this
  have hterm : ∀ j : ℕ, Integrable fun r : ℝ => |r| ^ k * Real.exp (-r ^ 2) * r ^ j := fun j => by
    refine (hg (k + j)).norm.mono' (by fun_prop) (Filter.Eventually.of_forall fun r => ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, abs_of_pos (Real.exp_pos _), pow_add]
    exact le_of_eq (by ring)
  have h : (fun r : ℝ => |r| ^ k * Real.exp (-r ^ 2) * P.eval r) = fun r =>
      ∑ i ∈ range (P.natDegree + 1), P.coeff i * (|r| ^ k * Real.exp (-r ^ 2) * r ^ i) := by
    funext r
    rw [eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact integrable_finsetSum _ fun i _ => (hterm i).const_mul _

/-! ### The generalized Clifford–Hermite polynomials -/

/-- **The generalized Clifford–Hermite polynomials** [BDeSS05, §4]: `K_s(ix)`, the generalized
Hermite polynomial `K_s^{(m−1)}` at `ix`. -/
def generalizedCliffordHermite (m s : ℕ) (x : EuclideanPoint m) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m :=
  aeval (iVec x) ((generalizedHermite ((m : ℝ) - 1) s).map (algebraMap ℝ ℂ))

/-- **[BDeSS05, §4]**, the recurrence: `K_0(ix) = 1`, `K_1(ix) = ix`,
`K_{s+2}(ix) = ix K_{s+1}(ix) − ã_{s+1} K_s(ix)`. -/
theorem generalizedCliffordHermite_recurrence (x : EuclideanPoint m) :
    generalizedCliffordHermite m 0 x = 1 ∧ generalizedCliffordHermite m 1 x = iVec x ∧
      ∀ s : ℕ, generalizedCliffordHermite m (s + 2) x =
        iVec x * generalizedCliffordHermite m (s + 1) x -
          (generalizedHermiteCoeff ((m : ℝ) - 1) (s + 1) : ℂ) • generalizedCliffordHermite m s x := by
  refine ⟨by simp [generalizedCliffordHermite], by simp [generalizedCliffordHermite], fun s => ?_⟩
  simp only [generalizedCliffordHermite, generalizedHermite_add_two, Polynomial.map_sub,
    Polynomial.map_mul, map_X, map_C, map_sub, map_mul, aeval_X, aeval_C]
  rw [Algebra.algebraMap_eq_smul_one (A := ℂₘ), smul_mul_assoc, one_mul]
  rfl

/-- **[BDeSS05, §4]**, the Laguerre form: `K_{2s}(ix) = (−1)ˢ s! L_s^{(m/2−1)}(|x|²)`. -/
theorem generalizedCliffordHermite_two_mul (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s) x =
      (((-1) ^ s * s.factorial * (generalizedLaguerre ((m : ℝ) / 2 - 1) s).eval (euclideanNormSq x) : ℝ) :
        ℂ) • (1 : ℂₘ) := by
  rw [generalizedCliffordHermite, aeval_iVec_map, generalizedHermite_two_mul,
    show ((m : ℝ) - 1) / 2 - 1 / 2 = (m : ℝ) / 2 - 1 by ring]
  simp only [eval_mul, eval_C, eval_comp, eval_pow, eval_X, neg_sq, sq_euclideanNorm]
  exact smul_cliffordHeavisidePos_add_smul_cliffordHeavisideNeg_self _ x

/-- **[BDeSS05, §4]**, the Laguerre form: `K_{2s+1}(ix) = (−1)ˢ s! ix L_s^{(m/2)}(|x|²)`. -/
theorem generalizedCliffordHermite_two_mul_add_one (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s + 1) x =
      (((-1) ^ s * s.factorial * (generalizedLaguerre ((m : ℝ) / 2) s).eval (euclideanNormSq x) : ℝ) :
        ℂ) • iVec x := by
  rw [generalizedCliffordHermite, aeval_iVec_map, generalizedHermite_two_mul_add_one,
    show ((m : ℝ) - 1) / 2 + 1 / 2 = (m : ℝ) / 2 by ring, iVec_eq_cliffordHeaviside]
  simp only [eval_mul, eval_C, eval_comp, eval_pow, eval_X, neg_sq, sq_euclideanNorm]
  rw [smul_sub, smul_smul, smul_smul]
  push_cast
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2 <;> ring

/-- `K_s(ix)` as the real `aeval`. -/
theorem generalizedCliffordHermite_eq_aeval_real (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m s x = aeval (iVec x) (generalizedHermite ((m : ℝ) - 1) s) :=
  aeval_map_algebraMap ℂ _ _

/-- **[BDeSS05, §4]**, the explicit expression:
`K_{2s}(ix) = (−1)ˢ s! ∑_{k ≤ s} (−1)ᵏ C(s + m/2 − 1, s − k) (ix)^{2k}/k!`. -/
theorem generalizedCliffordHermite_two_mul_eq_sum (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s) x =
      (((-1) ^ s * s.factorial : ℝ) : ℂ) • ∑ k ∈ range (s + 1),
        (((-1) ^ k * Ring.choose ((s : ℝ) + ((m : ℝ) / 2 - 1)) (s - k) / k.factorial : ℝ) : ℂ) •
          iVec x ^ (2 * k) := by
  rw [generalizedCliffordHermite_eq_aeval_real, generalizedHermite_two_mul,
    show ((m : ℝ) - 1) / 2 - 1 / 2 = (m : ℝ) / 2 - 1 by ring, generalizedLaguerre_comp_X_sq,
    Finset.mul_sum]
  simp only [C_mul_X_pow_eq_monomial, C_mul_monomial, map_sum, aeval_monomial,
    algebraMap_real_mul_complexClifford, Finset.smul_sum, smul_smul, ← Complex.ofReal_mul]

/-- **[BDeSS05, §4]**, the explicit expression:
`K_{2s+1}(ix) = s! ∑_{k ≤ s} (−1)^{s+k} C(s + m/2, s − k) (ix)^{2k+1}/k!`. -/
theorem generalizedCliffordHermite_two_mul_add_one_eq_sum (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s + 1) x =
      ((s.factorial : ℝ) : ℂ) • ∑ k ∈ range (s + 1),
        (((-1) ^ (s + k) * Ring.choose ((s : ℝ) + (m : ℝ) / 2) (s - k) / k.factorial : ℝ) : ℂ) •
          iVec x ^ (2 * k + 1) := by
  rw [generalizedCliffordHermite_eq_aeval_real, generalizedHermite_two_mul_add_one,
    show ((m : ℝ) - 1) / 2 + 1 / 2 = (m : ℝ) / 2 by ring, generalizedLaguerre_comp_X_sq,
    Finset.mul_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have key : ∀ a b : ℝ, C a * X * (C b * X ^ (2 * k)) = C (a * b) * X ^ (2 * k + 1) :=
    fun a b => by rw [C_mul, pow_succ']; ring
  rw [key, show (-1) ^ s * (s.factorial : ℝ) * ((-1) ^ k * Ring.choose ((s : ℝ) + (m : ℝ) / 2)
      (s - k) / k.factorial) = s.factorial * ((-1) ^ (s + k) * Ring.choose ((s : ℝ) + (m : ℝ) / 2)
        (s - k) / k.factorial) by rw [pow_add]; ring,
    C_mul_X_pow_eq_monomial, aeval_monomial, algebraMap_real_mul_complexClifford, smul_smul,
    ← Complex.ofReal_mul]

/-- The first generalized Hermite polynomials. -/
theorem generalizedHermite_two (γ : ℝ) : generalizedHermite γ 2 = X ^ 2 - C ((1 + γ) / 2) := by
  simp [generalizedHermite_add_two, generalizedHermiteCoeff]
  ring

theorem generalizedHermite_three (γ : ℝ) :
    generalizedHermite γ 3 = X ^ 3 - C ((3 + γ) / 2) * X := by
  rw [show 3 = 1 + 2 by rfl, generalizedHermite_add_two, generalizedHermite_two]
  simp only [generalizedHermiteCoeff, show Even (1 + 1) from ⟨1, rfl⟩, ↓reduceIte,
    generalizedHermite_one]
  rw [show ((1 + 1 : ℕ) : ℝ) / 2 = 1 by norm_num, map_one, ← C_1]
  rw [show C ((3 + γ) / 2) = C ((1 + γ) / 2) + C 1 by rw [← C_add]; congr 1; ring]
  ring

theorem generalizedHermite_four (γ : ℝ) :
    generalizedHermite γ 4 = X ^ 4 - C (3 + γ) * X ^ 2 + C ((3 + γ) / 2 * ((1 + γ) / 2)) := by
  rw [show 4 = 2 + 2 by rfl, generalizedHermite_add_two, generalizedHermite_three,
    generalizedHermite_two]
  simp only [generalizedHermiteCoeff, show ¬ Even (2 + 1) from by decide, ↓reduceIte]
  rw [show (((2 + 1 : ℕ) : ℝ) + γ) / 2 = (3 + γ) / 2 by push_cast; ring,
    show C (3 + γ) = C ((3 + γ) / 2) + C ((3 + γ) / 2) by
      rw [← C_add]; congr 1; ring, C_mul]
  ring

theorem generalizedHermite_five (γ : ℝ) :
    generalizedHermite γ 5 =
      X ^ 5 - C (5 + γ) * X ^ 3 + C ((5 + γ) / 2 * ((3 + γ) / 2)) * X := by
  rw [show 5 = 3 + 2 by rfl, generalizedHermite_add_two, generalizedHermite_four,
    generalizedHermite_three]
  simp only [generalizedHermiteCoeff, show Even (3 + 1) from ⟨2, rfl⟩, ↓reduceIte]
  rw [show ((3 + 1 : ℕ) : ℝ) / 2 = 2 by norm_num,
    show C (5 + γ) = C (3 + γ) + C 2 by rw [← C_add]; congr 1; ring,
    show C ((5 + γ) / 2 * ((3 + γ) / 2)) = C ((3 + γ) / 2 * ((1 + γ) / 2)) + C 2 * C ((3 + γ) / 2) by
      rw [← C_mul, ← C_add]; congr 1; ring]
  ring

/-- **[BDeSS05, §4]**, the first generalized Clifford–Hermite polynomials:
`K_0 = 1`, `K_1 = ix`, `K_2 = (ix)² − m/2`, `K_3 = (ix)³ − ((m + 2)/2) ix`,
`K_4 = (ix)⁴ − (m + 2)(ix)² + ((m + 2)/2)(m/2)`,
`K_5 = (ix)⁵ − (m + 4)(ix)³ + ((m + 4)/2)((m + 2)/2) ix`. -/
theorem generalizedCliffordHermite_first (x : EuclideanPoint m) :
    generalizedCliffordHermite m 0 x = 1 ∧
      generalizedCliffordHermite m 1 x = iVec x ∧
      generalizedCliffordHermite m 2 x = iVec x ^ 2 - ((m : ℂ) / 2) • (1 : ℂₘ) ∧
      generalizedCliffordHermite m 3 x = iVec x ^ 3 - (((m : ℂ) + 2) / 2) • iVec x ∧
      generalizedCliffordHermite m 4 x = iVec x ^ 4 - ((m : ℂ) + 2) • iVec x ^ 2 +
        ((((m : ℂ) + 2) / 2) * ((m : ℂ) / 2)) • (1 : ℂₘ) ∧
      generalizedCliffordHermite m 5 x = iVec x ^ 5 - ((m : ℂ) + 4) • iVec x ^ 3 +
        ((((m : ℂ) + 4) / 2) * (((m : ℂ) + 2) / 2)) • iVec x := by
  refine ⟨(generalizedCliffordHermite_recurrence x).1, (generalizedCliffordHermite_recurrence x).2.1,
    ?_, ?_, ?_, ?_⟩ <;>
  simp only [generalizedCliffordHermite_eq_aeval_real, generalizedHermite_two,
    generalizedHermite_three, generalizedHermite_four, generalizedHermite_five, map_sub, map_add,
    map_mul, map_pow, aeval_X, aeval_C] <;>
  simp only [← ofReal_smul_one_complexClifford, add_mul, sub_mul, smul_mul_assoc, one_mul] <;>
  push_cast <;> module

/-- **[BDeSS05, §4]**: `K_{2s}(ix)` is scalar-valued and `K_{2s+1}(ix)` is a complex vector,
`i` times a real multiple of `x`. -/
theorem generalizedCliffordHermite_scalar_vector (s : ℕ) (x : EuclideanPoint m) :
    (∃ c : ℝ, generalizedCliffordHermite m (2 * s) x = (c : ℂ) • (1 : ℂₘ)) ∧
      ∃ c : ℝ, generalizedCliffordHermite m (2 * s + 1) x = (c : ℂ) • iVec x :=
  ⟨⟨_, generalizedCliffordHermite_two_mul s x⟩, ⟨_, generalizedCliffordHermite_two_mul_add_one s x⟩⟩

/-! ### The radial Clifford–Hermite polynomials -/

theorem ofClifford_one_mem_homogeneousMonogenicSubmodule :
    CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m) ∈
      homogeneousMonogenicSubmodule m 0 :=
  (mem_homogeneousMonogenicSubmodule _).2
    ⟨CliffordPolynomial.ofClifford_mem_degree_zero 1, polynomialDirac_ofClifford 1⟩

/-- **[BDeSS05, §4]**: `H_{2n,m}(√2 x) = 2ⁿ n! L_n^{(m/2−1)}(|x|²)` and
`H_{2n+1,m}(√2 x) = 2ⁿ n! √2 x L_n^{(m/2)}(|x|²)`. -/
theorem cliffordHermite_one_sqrt_two (s : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermite (2 * s) (CliffordPolynomial.ofClifford 1))
        (Real.sqrt 2 • x) =
        (2 ^ s * s.factorial * (generalizedLaguerre ((m : ℝ) / 2 - 1) s).eval
          (euclideanNormSq x)) • (1 : EuclideanCliffordAlgebra m) ∧
      cliffordPolynomialRealize m (cliffordHermite (2 * s + 1) (CliffordPolynomial.ofClifford 1))
        (Real.sqrt 2 • x) =
        (2 ^ s * s.factorial * Real.sqrt 2 * (generalizedLaguerre ((m : ℝ) / 2) s).eval
          (euclideanNormSq x)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x := by
  obtain ⟨h0, h1⟩ := cliffordHermite_one_laguerre s (Real.sqrt 2 • x)
  have hn : euclideanNormSq (Real.sqrt 2 • x) / 2 = euclideanNormSq x := by
    rw [euclideanNormSq_smul, Real.sq_sqrt (by norm_num)]; ring
  rw [hn] at h0 h1
  refine ⟨h0, ?_⟩
  rw [h1, map_smul, smul_smul]
  ring_nf

/-- `1 ⊗ (r a) = r (1 ⊗ a)`, `r` real. -/
theorem one_tmul_real_smul (r : ℝ) (a : EuclideanCliffordAlgebra m) :
    (1 : ℂ) ⊗ₜ[ℝ] (r • a) = (r : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] a) := by
  rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Complex.real_smul,
    mul_one]

/-- **[BDeSS05, §4]**: `K_{2s}(ix) = (−1)ˢ 2^{−s} H_{2s,m}(√2 x)` and
`K_{2s+1}(ix) = (−1)ˢ i 2^{−(s+1/2)} H_{2s+1,m}(√2 x)`, in `ℂ ⊗ ℝ_{0,m}`. -/
theorem generalizedCliffordHermite_eq_cliffordHermite (s : ℕ) (x : EuclideanPoint m) :
    generalizedCliffordHermite m (2 * s) x =
        (((-1) ^ s * (2 : ℝ) ^ (-(s : ℝ)) : ℝ) : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ]
          cliffordPolynomialRealize m (cliffordHermite (2 * s) (CliffordPolynomial.ofClifford 1))
            (Real.sqrt 2 • x)) ∧
      generalizedCliffordHermite m (2 * s + 1) x =
        ((((-1) ^ s * (2 : ℝ) ^ (-((s : ℝ) + 1 / 2)) : ℝ) : ℂ) * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ]
          cliffordPolynomialRealize m (cliffordHermite (2 * s + 1) (CliffordPolynomial.ofClifford 1))
            (Real.sqrt 2 • x)) := by
  obtain ⟨h0, h1⟩ := cliffordHermite_one_sqrt_two s x
  have h2 : (2 : ℝ) ^ (-(s : ℝ)) * 2 ^ s = 1 := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  have h3 : (2 : ℝ) ^ (-((s : ℝ) + 1 / 2)) * 2 ^ s * Real.sqrt 2 = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [generalizedCliffordHermite_two_mul, h0, one_tmul_real_smul, ← Algebra.TensorProduct.one_def,
      smul_smul, ← Complex.ofReal_mul]
    congr 2
    linear_combination (-((-1) ^ s * (s.factorial : ℝ) *
      (generalizedLaguerre ((m : ℝ) / 2 - 1) s).eval (euclideanNormSq x))) * h2
  · rw [generalizedCliffordHermite_two_mul_add_one, h1, one_tmul_real_smul,
      show (1 : ℂ) ⊗ₜ[ℝ] CliffordAlgebra.ι (euclideanQuadraticForm m) x = (-Complex.I) • iVec x by
        rw [iVec, smul_tmul', smul_eq_mul, neg_mul, Complex.I_mul_I, neg_neg], smul_smul, smul_smul]
    congr 1
    set a : ℝ := (-1) ^ s * (2 : ℝ) ^ (-((s : ℝ) + 1 / 2))
    set b : ℝ := 2 ^ s * s.factorial * Real.sqrt 2 *
      (generalizedLaguerre ((m : ℝ) / 2) s).eval (euclideanNormSq x)
    have hab : (a : ℂ) * Complex.I * (b : ℂ) * -Complex.I = ((a * b : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul a b]
      linear_combination (-((a : ℂ) * b)) * Complex.I_sq
    rw [hab]
    congr 1
    simp only [a, b]
    linear_combination (-((-1) ^ s * (s.factorial : ℝ) *
      (generalizedLaguerre ((m : ℝ) / 2) s).eval (euclideanNormSq x))) * h3

/-! ### Orthogonality of the generalized Clifford–Hermite polynomials -/

/-- Two real polynomials at `ix` with a radial scalar weight between them:
`P(ix) (w 1) Q(ix) = (P(r) w Q(r)) P⁺ + (P(−r) w Q(−r)) P⁻`, `x ≠ 0`. -/
theorem aeval_iVec_map_mul_smul_one_mul {P Q : ℝ[X]} {x : EuclideanPoint m} (hx : x ≠ 0) (w : ℂ) :
    aeval (iVec x) (P.map (algebraMap ℝ ℂ)) * (w • (1 : ℂₘ)) * aeval (iVec x) (Q.map (algebraMap ℝ ℂ)) =
      (((P.eval (euclideanNorm x) : ℝ) : ℂ) * w * ((Q.eval (euclideanNorm x) : ℝ) : ℂ)) •
          cliffordHeavisidePos x +
        (((P.eval (-euclideanNorm x) : ℝ) : ℂ) * w * ((Q.eval (-euclideanNorm x) : ℝ) : ℂ)) •
          cliffordHeavisideNeg x := by
  rw [← smul_cliffordHeavisidePos_add_smul_cliffordHeavisideNeg_self w x, aeval_iVec_map,
    aeval_iVec_map, cliffordHeaviside_mul hx, cliffordHeaviside_mul hx]

/-- **[BDeSS05, §4]**: the generalized Clifford–Hermite polynomials are orthogonal on `ℝᵐ` for
`W(ix) = e^{−|ix|²} = e^{−|x|²}`: `∫_{ℝᵐ} K̄_s(ix) e^{−|x|²} K_t(ix) dV = 0` for `s ≠ t`, `m ≥ 1`. -/
theorem integral_conj_generalizedCliffordHermite_mul (hm : 0 < m) {s t : ℕ} (hst : s ≠ t) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
      complexCliffordConj m (generalizedCliffordHermite m s x) *
        ((Real.exp (-euclideanNormSq x) : ℂ) • (1 : ℂₘ)) * generalizedCliffordHermite m t x) = 0 := by
  set Ks := generalizedHermite ((m : ℝ) - 1) s
  set Kt := generalizedHermite ((m : ℝ) - 1) t
  set G : ℝ → ℂ := fun r => ((Ks.eval r * Real.exp (-r ^ 2) * Kt.eval r : ℝ) : ℂ)
  have hpt : ∀ x : EuclideanPoint m, x ≠ 0 →
      complexCliffordConj m (generalizedCliffordHermite m s x) *
        ((Real.exp (-euclideanNormSq x) : ℂ) • (1 : ℂₘ)) * generalizedCliffordHermite m t x =
      G (euclideanNorm x) • cliffordHeavisidePos x + G (-euclideanNorm x) • cliffordHeavisideNeg x := by
    intro x hx
    rw [generalizedCliffordHermite, complexCliffordConj_aeval_iVec_map, generalizedCliffordHermite,
      aeval_iVec_map_mul_smul_one_mul hx]
    simp only [G, ← sq_euclideanNorm, neg_sq]
    push_cast
    rfl
  have hint : Integrable fun r : ℝ => |r| ^ (m - 1) • G r := by
    have h := Complex.ofRealCLM.integrable_comp
      (integrable_abs_pow_mul_exp_neg_sq_mul_eval (m - 1) (Ks * Kt))
    refine h.congr (Filter.Eventually.of_forall fun r => ?_)
    simp only [Complex.ofRealCLM_apply, G, eval_mul, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_pow]
    ring
  rw [complexCliffordIntegral_congr_ae ((ae_ne_zero_euclideanPoint hm).mono hpt),
    complexCliffordIntegral_cliffordHeaviside hm hint]
  have hγ : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  have h1 := integral_generalizedHermite_mul_generalizedHermite (γ := (m : ℝ) - 1)
    (by have h0 : (0 : ℝ) < m := (by exact_mod_cast hm); linarith) hst
  have h2 : ∫ r : ℝ, |r| ^ (m - 1) • G r =
      ((∫ r : ℝ, |r| ^ ((m : ℝ) - 1) * Real.exp (-r ^ 2) * Ks.eval r * Kt.eval r : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [G, Complex.real_smul, ← hγ, Real.rpow_natCast, Complex.ofReal_mul,
      Complex.ofReal_pow]
    ring
  rw [h2, h1, Complex.ofReal_zero, smul_zero, zero_smul]

/-! ### The Clifford–Laguerre polynomials -/

/-- **`(ix)^α = r^α (P⁺ + e^{iπα} P⁻)`** [BDeSS05, §5], after [DSS92, III.5.2]. -/
def iVecRPow (α : ℝ) (x : EuclideanPoint m) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m :=
  ((euclideanNorm x ^ α : ℝ) : ℂ) •
    (cliffordHeavisidePos x + Complex.exp (Real.pi * α * Complex.I) • cliffordHeavisideNeg x)

/-- **[BDeSS05, §5]**: `(ix)^α P⁺ = r^α P⁺`, `x ≠ 0`. -/
theorem iVecRPow_mul_cliffordHeavisidePos (α : ℝ) {x : EuclideanPoint m} (hx : x ≠ 0) :
    iVecRPow α x * cliffordHeavisidePos x = ((euclideanNorm x ^ α : ℝ) : ℂ) • cliffordHeavisidePos x := by
  rw [iVecRPow, smul_mul_assoc, add_mul, smul_mul_assoc, cliffordHeavisidePos_mul_self hx,
    cliffordHeavisideNeg_mul_cliffordHeavisidePos hx, smul_zero, add_zero]

/-- The exponential series: `∑ (−1)ʲ/j! rʲ = e^{−r}`. -/
theorem hasSum_neg_one_pow_div_factorial_mul_pow (r : ℝ) :
    HasSum (fun j : ℕ => (-1 : ℂ) ^ j / j.factorial * (r : ℂ) ^ j) (Complex.exp (-(r : ℂ))) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-(r : ℂ))
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun j => ?_
  rw [neg_pow]
  ring

/-- **[BDeSS05, §5]**: `W(ix) P⁺ = e^{−ix} (ix)^α P⁺ = e^{−r} r^α P⁺`, `x ≠ 0`. -/
theorem iVecSeries_exp_mul_iVecRPow_mul_cliffordHeavisidePos (α : ℝ) {x : EuclideanPoint m}
    (hx : x ≠ 0) :
    iVecSeries (fun j : ℕ => (-1 : ℂ) ^ j / j.factorial) x * iVecRPow α x * cliffordHeavisidePos x =
      ((Real.exp (-euclideanNorm x) * euclideanNorm x ^ α : ℝ) : ℂ) • cliffordHeavisidePos x := by
  rw [mul_assoc, iVecRPow_mul_cliffordHeavisidePos α hx,
    iVecSeries_eq_of_forall (W := fun r : ℝ => Complex.exp (-(r : ℂ)))
      hasSum_neg_one_pow_div_factorial_mul_pow x, mul_smul_comm, add_mul,
    smul_mul_assoc, smul_mul_assoc, cliffordHeavisidePos_mul_self hx,
    cliffordHeavisideNeg_mul_cliffordHeavisidePos hx, smul_zero, add_zero, smul_smul]
  push_cast
  rw [mul_comm]

/-- **The Clifford–Laguerre polynomials** [BDeSS05, §5]: `L_n^{(α)}(ix)`, the generalized Laguerre
polynomial `L_n^{(α+m−1)}` at `ix`. -/
def cliffordLaguerre (m : ℕ) (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    ℂ ⊗[ℝ] EuclideanCliffordAlgebra m :=
  aeval (iVec x) ((generalizedLaguerre (α + m - 1) n).map (algebraMap ℝ ℂ))

/-- **[BDeSS05, §5]**, the explicit form:
`L_n^{(α)}(ix) = ∑_{k ≤ n} (−1)ᵏ C(n + α + m − 1, n − k) (ix)ᵏ/k!`. -/
theorem cliffordLaguerre_eq_sum (α : ℝ) (n : ℕ) (x : EuclideanPoint m) :
    cliffordLaguerre m α n x = ∑ k ∈ range (n + 1),
      (((-1) ^ k * Ring.choose ((n : ℝ) + α + m - 1) (n - k) / k.factorial : ℝ) : ℂ) • iVec x ^ k := by
  rw [cliffordLaguerre, aeval_map_algebraMap, generalizedLaguerre_eq_sum_choose]
  simp only [C_mul_X_pow_eq_monomial, map_sum, aeval_monomial, algebraMap_real_mul_complexClifford]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 3
  ring_nf

/-- **[BDeSS05, §5]**, the recurrence:
`n L_n^{(α)}(ix) = (2n + α + m − 2 − ix) L_{n−1}^{(α)}(ix) − (n + α + m − 2) L_{n−2}^{(α)}(ix)`,
`n = p + 2`. -/
theorem cliffordLaguerre_recurrence (α : ℝ) (p : ℕ) (x : EuclideanPoint m) :
    (((p + 2 : ℕ) : ℝ) : ℂ) • cliffordLaguerre m α (p + 2) x =
      ((2 * ((p + 2 : ℕ) : ℝ) + α + m - 2 : ℝ) : ℂ) • cliffordLaguerre m α (p + 1) x -
        iVec x * cliffordLaguerre m α (p + 1) x -
        ((((p + 2 : ℕ) : ℝ) + α + m - 2 : ℝ) : ℂ) • cliffordLaguerre m α p x := by
  have h := congrArg (aeval (iVec x)) (generalizedLaguerre_recurrence (α + m - 1) p)
  simp only [map_sub, map_mul, aeval_C, aeval_X, algebraMap_real_mul_complexClifford, sub_mul] at h
  simp only [cliffordLaguerre, aeval_map_algebraMap]
  have e1 : (((p + 2 : ℕ) : ℝ) : ℂ) = (((p : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
  have e2 : ((2 * ((p + 2 : ℕ) : ℝ) + α + m - 2 : ℝ) : ℂ) = ((2 * (p : ℝ) + 3 + (α + m - 1) : ℝ) : ℂ) := by
    push_cast; ring
  have e3 : ((((p + 2 : ℕ) : ℝ) + α + m - 2 : ℝ) : ℂ) = (((p : ℝ) + 1 + (α + m - 1) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1, e2, e3]
  exact h

/-- **[BDeSS05, §5]**, the first Clifford–Laguerre polynomials, `a = α + m`:
`L_0 = 1`, `L_1 = −ix + a`, `L_2 = ½(ix)² − (a + 1) ix + ½ a(a + 1)`,
`L_3 = −⅙(ix)³ + ½(a + 2)(ix)² − ½(a + 1)(a + 2) ix + ⅙ a(a + 1)(a + 2)`. -/
theorem cliffordLaguerre_first (α : ℝ) (x : EuclideanPoint m) :
    cliffordLaguerre m α 0 x = 1 ∧
      cliffordLaguerre m α 1 x = -iVec x + ((α + m : ℝ) : ℂ) • (1 : ℂₘ) ∧
      cliffordLaguerre m α 2 x = (1 / 2 : ℂ) • iVec x ^ 2 - ((α + m + 1 : ℝ) : ℂ) • iVec x +
        ((1 / 2 * (α + m) * (α + m + 1) : ℝ) : ℂ) • (1 : ℂₘ) ∧
      cliffordLaguerre m α 3 x = -((1 / 6 : ℂ) • iVec x ^ 3) +
        ((1 / 2 * (α + m + 2) : ℝ) : ℂ) • iVec x ^ 2 -
        ((1 / 2 * (α + m + 1) * (α + m + 2) : ℝ) : ℂ) • iVec x +
        ((1 / 6 * (α + m) * (α + m + 1) * (α + m + 2) : ℝ) : ℂ) • (1 : ℂₘ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp only [cliffordLaguerre_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    ringChoose_eq_prod, Finset.prod_range_succ, Finset.prod_range_zero, pow_zero, pow_one,
    Nat.factorial, Nat.sub_zero, Nat.sub_self, Nat.cast_zero, Nat.cast_one] <;>
  push_cast <;> module

/-- **[BDeSS05, §5]**, the orthogonality relation on the real line, `α > −m`:
`∫₀^∞ e^{−r} r^{α+m−1} L_n^{(α+m−1)}(r) L_k^{(α+m−1)}(r) dr = Γ(α + m) C(n + α + m − 1, n) δ_{nk}`. -/
theorem integral_laguerre_mul_laguerre_shifted {α : ℝ} (hα : -(m : ℝ) < α) (n k : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (α + m - 1) * (generalizedLaguerre (α + m - 1) n).eval r *
        (generalizedLaguerre (α + m - 1) k).eval r =
      if n = k then Real.Gamma (α + m) * Ring.choose ((n : ℝ) + α + m - 1) n else 0 := by
  rw [integral_laguerre_mul_laguerre (by linarith)]
  rw [show α + m - 1 + 1 = α + m by ring, show (n : ℝ) + (α + m - 1) = n + α + m - 1 by ring]

/-- **[BDeSS05, §5]**: the Clifford–Laguerre polynomials are orthogonal on `ℝᵐ` for
`W(ix) P⁺ = e^{−ix} (ix)^α P⁺`, `α > −m`, `m ≥ 1`:
`∫_{ℝᵐ} L̄_n^{(α)}(ix) e^{−ix} (ix)^α P⁺ L_k^{(α)}(ix) dV = 0` for `n ≠ k`. -/
theorem integral_conj_cliffordLaguerre_mul (hm : 0 < m) {α : ℝ} (hα : -(m : ℝ) < α) {n k : ℕ}
    (hnk : n ≠ k) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
      complexCliffordConj m (cliffordLaguerre m α n x) *
        (iVecSeries (fun j : ℕ => (-1 : ℂ) ^ j / j.factorial) x * iVecRPow α x *
          cliffordHeavisidePos x) * cliffordLaguerre m α k x) = 0 := by
  set Ln := generalizedLaguerre (α + m - 1) n
  set Lk := generalizedLaguerre (α + m - 1) k
  set G : ℝ → ℂ := fun r => ((Ln.eval r * (Real.exp (-r) * r ^ α) * Lk.eval r : ℝ) : ℂ)
  have hpt : ∀ x : EuclideanPoint m, x ≠ 0 →
      complexCliffordConj m (cliffordLaguerre m α n x) *
        (iVecSeries (fun j : ℕ => (-1 : ℂ) ^ j / j.factorial) x * iVecRPow α x *
          cliffordHeavisidePos x) * cliffordLaguerre m α k x =
      G (euclideanNorm x) • cliffordHeavisidePos x := by
    intro x hx
    rw [iVecSeries_exp_mul_iVecRPow_mul_cliffordHeavisidePos α hx, cliffordLaguerre,
      complexCliffordConj_aeval_iVec_map, cliffordLaguerre, aeval_iVec_map, aeval_iVec_map,
      show ((Real.exp (-euclideanNorm x) * euclideanNorm x ^ α : ℝ) : ℂ) • cliffordHeavisidePos x =
        ((Real.exp (-euclideanNorm x) * euclideanNorm x ^ α : ℝ) : ℂ) • cliffordHeavisidePos x +
          (0 : ℂ) • cliffordHeavisideNeg x by rw [zero_smul, add_zero],
      cliffordHeaviside_mul hx, cliffordHeaviside_mul hx]
    simp only [mul_zero, zero_mul, zero_smul, add_zero, G]
    push_cast
    rfl
  rw [complexCliffordIntegral_congr_ae ((ae_ne_zero_euclideanPoint hm).mono hpt),
    complexCliffordIntegral_smul_cliffordHeavisidePos hm]
  have h1 := integral_laguerre_mul_laguerre_shifted hα n k
  rw [ite_eq_right hnk] at h1
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ (m - 1) • G r =
      ((∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ (α + m - 1) * Ln.eval r * Lk.eval r : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : (0 : ℝ) < r := hr
    simp only [G, Complex.real_smul]
    rw [show α + m - 1 = α + ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm]; push_cast; ring,
      Real.rpow_add hr, Real.rpow_natCast]
    push_cast
    ring
  rw [h2, h1, Complex.ofReal_zero, smul_zero, zero_smul]

/-! ### The half-range Clifford–Hermite polynomials -/

/-- The series of `e^{−r²}`: `bⱼ = (−1)^{j/2}/(j/2)!` for even `j`, `0` for odd `j`. -/
theorem hasSum_exp_neg_sq_series (r : ℝ) :
    HasSum (fun j : ℕ => (if Even j then (-1 : ℂ) ^ (j / 2) / (j / 2).factorial else 0) * (r : ℂ) ^ j)
      (Complex.exp (-(r : ℂ) ^ 2)) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (-(r : ℂ) ^ 2)
  rw [← Complex.exp_eq_exp_ℂ] at h
  rw [← (Function.Injective.hasSum_iff (g := fun k : ℕ => 2 * k)
    (fun a b hab => by simpa using hab) fun j hj => ?_)]
  · refine h.congr_fun fun k => ?_
    simp only [Function.comp_apply]
    rw [ite_eq_left (even_two_mul k), Nat.mul_div_cancel_left k two_pos, pow_mul]
    ring
  · have hodd : ¬ Even j := fun ⟨i, hi⟩ => hj ⟨i, by simp only; omega⟩
    simp [hodd]

/-- **[BDeSS05, §6]**: `e^{−(ix)²} = e^{−|x|²}`. -/
theorem iVecSeries_exp_neg_sq (x : EuclideanPoint m) :
    iVecSeries (fun j : ℕ => if Even j then (-1 : ℂ) ^ (j / 2) / (j / 2).factorial else 0) x =
      ((Real.exp (-euclideanNormSq x) : ℝ) : ℂ) • (1 : ℂₘ) := by
  rw [iVecSeries_eq_of_forall (W := fun r : ℝ => Complex.exp (-(r : ℂ) ^ 2))
    hasSum_exp_neg_sq_series x]
  simp only [Complex.ofReal_neg, neg_sq]
  rw [
    smul_cliffordHeavisidePos_add_smul_cliffordHeavisideNeg_self, ← sq_euclideanNorm]
  push_cast
  rfl

/-- **[BDeSS05, §6]**: polynomials `φₙ` orthogonal on `[0, ∞)` for `x^{m−1} e^{−x²}` give
`φₙ(ix)` orthogonal on `ℝᵐ` for `W(ix) P⁺ = e^{−(ix)²} P⁺`, `m ≥ 1`. -/
theorem integral_conj_halfRange_mul (hm : 0 < m) {φ : ℕ → ℝ[X]}
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0)
    {s t : ℕ} (hst : s ≠ t) :
    complexCliffordIntegral (fun x : EuclideanPoint m =>
      complexCliffordConj m (aeval (iVec x) ((φ s).map (algebraMap ℝ ℂ))) *
        iVecSeries (fun j : ℕ => if Even j then (-1 : ℂ) ^ (j / 2) / (j / 2).factorial else 0) x *
          cliffordHeavisidePos x * aeval (iVec x) ((φ t).map (algebraMap ℝ ℂ))) = 0 := by
  rw [complexCliffordIntegral_conj_aeval_mul_iVecSeries_mul_cliffordHeavisidePos_mul_aeval hm
    hasSum_exp_neg_sq_series]
  have h2 : ∫ r in Ioi (0 : ℝ), starRingEnd ℂ (((φ s).map (algebraMap ℝ ℂ)).eval (r : ℂ)) *
      Complex.exp (-(r : ℂ) ^ 2) * ((r ^ (m - 1) : ℝ) : ℂ) * ((φ t).map (algebraMap ℝ ℂ)).eval (r : ℂ) =
      ((∫ r in Ioi (0 : ℝ), r ^ ((m : ℝ) - 1) * Real.exp (-r ^ 2) * (φ s).eval r * (φ t).eval r : ℝ) :
        ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr : (0 : ℝ) < r := hr
    rw [eval_map_algebraMap, eval_map_algebraMap, aeval_ofReal_complex, aeval_ofReal_complex,
      Complex.conj_ofReal, show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hm]; simp,
      Real.rpow_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    push_cast
    ring
  rw [h2, horth s t hst, Complex.ofReal_zero, smul_zero, zero_smul]

/-- **[BDeSS05, §6]**: `φ₁(ix) = ix − Γ((m + 1)/2)/Γ(m/2)`, for the half-range family with
`γ = m − 1`, `m ≥ 1`. -/
theorem halfRange_one_iVec (hm : 0 < m) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0)
    (x : EuclideanPoint m) :
    aeval (iVec x) ((φ 1).map (algebraMap ℝ ℂ)) =
      iVec x - ((Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2) : ℝ) : ℂ) • (1 : ℂₘ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [aeval_map_algebraMap, halfRange_one (by linarith) hmon hdeg horth, map_sub, aeval_X, aeval_C,
    ← ofReal_smul_one_complexClifford, show ((m : ℝ) - 1) / 2 + 1 = ((m : ℝ) + 1) / 2 by ring,
    show ((m : ℝ) - 1 + 1) / 2 = (m : ℝ) / 2 by ring]

/-- **[BDeSS05, §6]**: `φ₂(ix) = (ix)² − α̃₀/(2D̃) ix + α̃₀²/(2D̃) − m/2`, `α̃₀ = Γ((m + 1)/2)/Γ(m/2)`,
`D̃ = m/2 − α̃₀²`, for the half-range family with `γ = m − 1`, `m ≥ 1`. -/
theorem halfRange_two_iVec (hm : 0 < m) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0)
    (x : EuclideanPoint m) :
    aeval (iVec x) ((φ 2).map (algebraMap ℝ ℂ)) =
      iVec x ^ 2 -
        ((Real.Gamma (((m : ℝ) + 1) / 2) / (2 * Real.Gamma ((m : ℝ) / 2) *
          ((m : ℝ) / 2 - (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 2)) : ℝ) : ℂ) •
          iVec x +
        ((Real.Gamma (((m : ℝ) + 1) / 2) ^ 2 / (2 * Real.Gamma ((m : ℝ) / 2) ^ 2 *
          ((m : ℝ) / 2 - (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 2)) -
          (m : ℝ) / 2 : ℝ) : ℂ) • (1 : ℂₘ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [aeval_map_algebraMap, halfRange_two (by linarith) hmon hdeg horth, map_add, map_sub, map_mul,
    map_pow, aeval_X, aeval_C, aeval_C, algebraMap_real_mul_complexClifford,
    ← ofReal_smul_one_complexClifford, show ((m : ℝ) - 1) / 2 + 1 = ((m : ℝ) + 1) / 2 by ring,
    show ((m : ℝ) - 1 + 1) / 2 = (m : ℝ) / 2 by ring, show (1 + ((m : ℝ) - 1)) / 2 = (m : ℝ) / 2 by ring]

/-- **[BDeSS05, §6], p. 18**, at `n = 1`: `φ_2(ix) = (ix − α̃₁)φ_1(ix) − β̃₁φ_0(ix)` with
`β̃₁ = m/2 − α̃₀²`, `α̃₁ = (α̃₀³ − ((m − 1)/2)α̃₀)/(m/2 − α̃₀²)`, `α̃₀ = Γ((m + 1)/2)/Γ(m/2)`: §6's
`β₁`, `α₁` at `γ = m − 1`. -/
theorem halfRange_two_eq_recurrence_iVec (hm : 0 < m) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0)
    (x : EuclideanPoint m) :
    aeval (iVec x) ((φ 2).map (algebraMap ℝ ℂ)) =
      (iVec x - ((((Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 3 -
          ((m : ℝ) - 1) / 2 * (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2))) /
        ((m : ℝ) / 2 - (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 2) : ℝ) : ℂ) •
          (1 : ℂₘ)) * aeval (iVec x) ((φ 1).map (algebraMap ℝ ℂ)) -
        (((m : ℝ) / 2 - (Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2)) ^ 2 : ℝ) : ℂ) •
          aeval (iVec x) ((φ 0).map (algebraMap ℝ ℂ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := halfRange_two_eq_recurrence (γ := (m : ℝ) - 1) (by linarith) hmon hdeg horth
  rw [show ((m : ℝ) - 1) / 2 + 1 = ((m : ℝ) + 1) / 2 by ring,
    show ((m : ℝ) - 1 + 1) / 2 = (m : ℝ) / 2 by ring,
    show (1 + ((m : ℝ) - 1)) / 2 = (m : ℝ) / 2 by ring] at h
  simp only [aeval_map_algebraMap]
  rw [h, map_sub, map_mul, map_mul, map_sub, aeval_X, aeval_C, aeval_C,
    algebraMap_real_mul_complexClifford, ← ofReal_smul_one_complexClifford]

/-- **[BDeSS05, §6], p. 18**: the half-range Clifford–Hermite polynomials satisfy
`φ_{n+1}(ix) = (ix − α̃ₙ)φₙ(ix) − β̃ₙφ_{n−1}(ix)`, with Ball's relations for `γ = m − 1`: the
scalar recurrence (`ClassicalAnalysis.halfRange_rec_half`) evaluated at `ix`. -/
theorem halfRange_recurrence_iVec (hm : 0 < m) {φ : ℕ → ℝ[X]} (hmon : ∀ n, (φ n).Monic)
    (hdeg : ∀ n, (φ n).natDegree = n)
    (horth : ∀ n n', n ≠ n' →
      ∫ x in Ioi (0 : ℝ), x ^ ((m : ℝ) - 1) * Real.exp (-x ^ 2) * (φ n).eval x * (φ n').eval x = 0) :
    ∃ α β : ℕ → ℝ, β 0 = 0 ∧
      α 0 = Real.Gamma (((m : ℝ) + 1) / 2) / Real.Gamma ((m : ℝ) / 2) ∧
      (∀ x : EuclideanPoint m, aeval (iVec x) ((φ 1).map (algebraMap ℝ ℂ)) =
        (iVec x - ((α 0 : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) *
          aeval (iVec x) ((φ 0).map (algebraMap ℝ ℂ))) ∧
      (∀ (n : ℕ) (x : EuclideanPoint m), aeval (iVec x) ((φ (n + 2)).map (algebraMap ℝ ℂ)) =
        (iVec x - ((α (n + 1) : ℝ) : ℂ) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) *
            aeval (iVec x) ((φ (n + 1)).map (algebraMap ℝ ℂ)) -
          ((β (n + 1) : ℝ) : ℂ) • aeval (iVec x) ((φ n).map (algebraMap ℝ ℂ))) ∧
      (∀ n : ℕ, 1 ≤ n → β n + β (n - 1) + α (n - 1) ^ 2 = (2 * (n : ℝ) + m - 2) / 2) ∧
      ∀ n : ℕ, 1 ≤ n →
        α n * α (n - 1) * β n = (((n : ℝ) + ((m : ℝ) - 1) / 2) / 2 - β n) ^ 2 - ((m : ℝ) - 1) ^ 2 / 16 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨α, β, h0, ha0, h1, hrec, r1, r2⟩ := halfRange_rec_half (γ := (m : ℝ) - 1) (by linarith)
    hmon hdeg horth
  refine ⟨α, β, h0, ?_, fun x => ?_, fun n x => ?_, fun n hn => ?_, r2⟩
  · rw [ha0, show ((m : ℝ) - 1) / 2 + 1 = ((m : ℝ) + 1) / 2 by ring,
      show ((m : ℝ) - 1 + 1) / 2 = (m : ℝ) / 2 by ring]
  · rw [aeval_map_algebraMap, aeval_map_algebraMap, h1, map_mul, map_sub, aeval_X, aeval_C,
      ← ofReal_smul_one_complexClifford]
  · rw [aeval_map_algebraMap, aeval_map_algebraMap, aeval_map_algebraMap, hrec, map_sub, map_mul,
      map_mul, map_sub, aeval_X, aeval_C, aeval_C, ← ofReal_smul_one_complexClifford,
      algebraMap_real_mul_complexClifford]
  · rw [r1 n hn]; ring

end CliffordAnalysis
