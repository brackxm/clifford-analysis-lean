/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.RightFischerDirectSum
public import CliffordAnalysis.Euclidean.BivectorLie
public import CliffordAnalysis.Smooth.Rodrigues
public import CliffordAnalysis.Polynomial.FischerInner

/-!
# The gradient of a spherical harmonic

[BS01, §3], pp. 7–8, builds the vector-valued two-sided monogenics of its wavelets from a real
scalar spherical harmonic `S_{k+1}` of degree `k + 1`: `P_k = ∂ₓ S_{k+1}` (`harmonicGradient`),
the Dirac derivative of `S_{k+1}`, which is the gradient `∑ⱼ eⱼ ∂ⱼ S_{k+1}` read as a vector.

## Main results

* `harmonicGradient_mem_homogeneous`, `polynomialTwoSidedMonogenic_harmonicGradient` — `P_k` is
  homogeneous of degree `k` and left and right monogenic;
* `polynomialPosition_add_polynomialRightPosition_harmonicGradient` — `x P_k + P_k x = −2(k + 1) S_{k+1}`;
* `polynomialDirac_polynomialRightPosition_harmonicGradient` — the second "fundamental formula" in
  its correct form `(−∂)(P_k x) = −(m − 2) P_k`, for the vector-valued `P_k`;
  `not_forall_neg_polynomialDirac_polynomialRightPosition` — the printed form "for every
  `R_k ∈ M_k`" fails for `m ≥ 2` at `R_0 = 1`, where `(−∂)(x) = m`;
* `harmonicMonogenicPart` — `R_{k+1} = S_{k+1} + (m + 2k)⁻¹ x P_k`, monogenic and homogeneous of
  degree `k + 1` (`polynomialMonogenic_harmonicMonogenicPart`), so
  `S_{k+1} = R_{k+1} − (m + 2k)⁻¹ x P_k`, and by conjugation `S_{k+1} = R̄_{k+1} − (m + 2k)⁻¹ P_k x`
  with `R̄_{k+1}` right monogenic; `harmonicMonogenicPart_eq` — `R_{k+1} =
  −(2k + 2)⁻¹((m − 2)/(m + 2k) x P_k + P_k x)`;
* `cliffordPolynomialRealize_harmonicGradient` and its companions — the pointwise forms
  `P_k(x) = ∂S(x)`, `x P_k(x) = −⟨x, ∂⟩S(x) + x ∧ ∂S(x)`, `P_k(x) x = −⟨x, ∂⟩S(x) − x ∧ ∂S(x)`,
  `⟨x, ∂⟩S = (k + 1) S`, `R_{k+1}(x) = ((m + k − 1)/(m + 2k)) S(x) + (m + 2k)⁻¹ x ∧ ∂S(x)` and
  `P_k(x) P̄_k(x) = |∂S(x)|²`.

## The second fundamental formula

[BS01, §3], p. 7, states "for every `R_k ∈ M_k`, `(−∂)(R_k x) = −(m − 2) R_k`".  For a
general left monogenic `R_k` one has `∂(R_k x) = ∑ⱼ eⱼ R_k eⱼ`, which is `(m − 2) R_k` for a
vector `R_k` but `−m R_k` for a scalar one; the paper only uses it for `P_k = ∂S_{k+1}`, a
vector, where it holds.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The gradient `P_k = ∂S_{k+1}` -/

/-- **The gradient of a scalar polynomial** as a Clifford polynomial, `P = ∂ₓ S = ∑ⱼ eⱼ ∂ⱼ S`
([BS01, §3], p. 7: `P_k = ∂ₓ S_{k+1}`). -/
def harmonicGradient (S : MvPolynomial (Fin m) ℝ) : CliffordPolynomial m :=
  polynomialDirac (CliffordPolynomial.ofMvPolynomial S)

/-- `∂S = ∑ⱼ eⱼ ⊗ ∂ⱼS`: the gradient is vector-valued. -/
theorem harmonicGradient_eq_sum (S : MvPolynomial (Fin m) ℝ) :
    harmonicGradient S =
      ∑ j, CliffordPolynomial.tmul (euclideanCliffordGenerator j) (MvPolynomial.pderiv j S) := by
  rw [harmonicGradient, polynomialDirac_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [CliffordPolynomial.ofMvPolynomial, polynomialPartialDerivative_tmul]
  change _ • ((1 : EuclideanCliffordAlgebra m) ⊗ₜ[ℝ] _) = _
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- **`P_k = ∂S_{k+1}` is homogeneous of degree `k`** ([BS01, §3], p. 7). -/
theorem harmonicGradient_mem_homogeneous {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous (k + 1)) : harmonicGradient S ∈ homogeneousCliffordSubmodule m k := by
  have h := polynomialDirac_mem_homogeneous (CliffordPolynomial.ofMvPolynomial_mem_homogeneous hS)
  simpa [harmonicGradient] using h

/-- `∂S = S∂` for a scalar `S`. -/
theorem polynomialRightDirac_ofMvPolynomial_eq_harmonicGradient (S : MvPolynomial (Fin m) ℝ) :
    polynomialRightDirac (CliffordPolynomial.ofMvPolynomial S) = harmonicGradient S :=
  polynomialRightDirac_ofMvPolynomial S

/-- **`P_k` is left monogenic** for harmonic `S`: `∂P_k = ∂²S = −ΔS = 0` ([BS01, §3], p. 7). -/
theorem polynomialMonogenic_harmonicGradient {S : MvPolynomial (Fin m) ℝ} (hS : ScalarHarmonic S) :
    PolynomialMonogenic (harmonicGradient S) := by
  rw [PolynomialMonogenic, harmonicGradient, polynomialDirac_sq, polynomialLaplacian_ofMvPolynomial,
    hS, CliffordPolynomial.ofMvPolynomial_zero, neg_zero]

/-- **`P_k` is right monogenic** for harmonic `S`: `P_k ∂ = S∂∂ = −ΔS = 0` ([BS01, §3], p. 7). -/
theorem polynomialRightMonogenic_harmonicGradient {S : MvPolynomial (Fin m) ℝ}
    (hS : ScalarHarmonic S) : PolynomialRightMonogenic (harmonicGradient S) := by
  rw [PolynomialRightMonogenic, ← polynomialRightDirac_ofMvPolynomial_eq_harmonicGradient,
    polynomialRightDirac_sq, polynomialLaplacian_ofMvPolynomial, hS,
    CliffordPolynomial.ofMvPolynomial_zero, neg_zero]

/-- **`P_k` is two-sided monogenic** ([BS01, §3], p. 7: `P_k ∈ M_k` left and right). -/
theorem polynomialTwoSidedMonogenic_harmonicGradient {S : MvPolynomial (Fin m) ℝ}
    (hS : ScalarHarmonic S) : PolynomialTwoSidedMonogenic (harmonicGradient S) :=
  ⟨polynomialMonogenic_harmonicGradient hS, polynomialRightMonogenic_harmonicGradient hS⟩

/-- `P_k ∈ M_k` two-sided, as membership in the two-sided submodule. -/
theorem harmonicGradient_mem_homogeneousTwoSidedMonogenicSubmodule {k : ℕ}
    {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) :
    harmonicGradient S ∈ homogeneousTwoSidedMonogenicSubmodule m k :=
  (mem_homogeneousTwoSidedMonogenicSubmodule _).2
    ⟨harmonicGradient_mem_homogeneous hS, polynomialTwoSidedMonogenic_harmonicGradient hΔ⟩

/-- Reversion fixes the vector-valued `P_k`: `rev P_k = P_k`. -/
theorem polynomialReverse_harmonicGradient (S : MvPolynomial (Fin m) ℝ) :
    polynomialReverse (harmonicGradient S) = harmonicGradient S := by
  rw [harmonicGradient_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [polynomialReverse_tmul, reverse_euclideanCliffordGenerator]

/-- Reversion fixes a scalar polynomial. -/
theorem polynomialReverse_ofMvPolynomial (S : MvPolynomial (Fin m) ℝ) :
    polynomialReverse (CliffordPolynomial.ofMvPolynomial S) = CliffordPolynomial.ofMvPolynomial S := by
  rw [CliffordPolynomial.ofMvPolynomial, polynomialReverse_tmul, CliffordAlgebra.reverse.map_one]

/-- Reversion intertwines the right and left position operators. -/
theorem polynomialReverse_polynomialRightPosition (f : CliffordPolynomial m) :
    polynomialReverse (polynomialRightPosition f) = polynomialPosition (polynomialReverse f) := by
  have h := polynomialReverse_polynomialPosition (polynomialReverse f)
  rw [polynomialReverse_polynomialReverse] at h
  rw [← h, polynomialReverse_polynomialReverse]

/-! ## `x P_k + P_k x = −2(k + 1) S_{k+1}` -/

/-- `x (eⱼ ⊗ q) + (eⱼ ⊗ q) x = −2 xⱼ q`. -/
theorem polynomialPosition_add_polynomialRightPosition_tmul_generator (j : Fin m)
    (q : MvPolynomial (Fin m) ℝ) :
    polynomialPosition (CliffordPolynomial.tmul (euclideanCliffordGenerator j) q) +
        polynomialRightPosition (CliffordPolynomial.tmul (euclideanCliffordGenerator j) q) =
      (-2 : ℝ) • CliffordPolynomial.ofMvPolynomial (MvPolynomial.X j * q) := by
  classical
  rw [polynomialPosition_tmul, polynomialRightPosition_eq_sum, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin m,
      CliffordPolynomial.tmul (euclideanCliffordGenerator i * euclideanCliffordGenerator j)
          (MvPolynomial.X i * q) +
        polynomialRightMul (euclideanCliffordGenerator i)
          (polynomialCoordinateMultiplication i
            (CliffordPolynomial.tmul (euclideanCliffordGenerator j) q)) =
      if i = j then (-2 : ℝ) • CliffordPolynomial.ofMvPolynomial (MvPolynomial.X j * q) else 0 := by
    intro i
    rw [polynomialCoordinateMultiplication_tmul, polynomialRightMul_tmul]
    change (_ ⊗ₜ[ℝ] _) + (_ ⊗ₜ[ℝ] _) = _
    rw [← TensorProduct.add_tmul, euclideanCliffordGenerator_anticommutator]
    split_ifs with h
    · subst h
      rw [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul, TensorProduct.smul_tmul']
      congr 1
      simp [Algebra.smul_def, map_ofNat]
    · exact TensorProduct.zero_tmul _ _
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_ite_eq' Finset.univ j]
  simp

/-- **`x P_k + P_k x = −2(k + 1) S_{k+1}`** ([BS01, §3], p. 7), for `S` homogeneous of degree
`k + 1`: by `eᵢeⱼ + eⱼeᵢ = −2δᵢⱼ` and Euler's identity `⟨x, ∂⟩S = (k + 1) S`. -/
theorem polynomialPosition_add_polynomialRightPosition_harmonicGradient {k : ℕ}
    {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous (k + 1)) :
    polynomialPosition (harmonicGradient S) + polynomialRightPosition (harmonicGradient S) =
      (-(2 * ((k : ℝ) + 1))) • CliffordPolynomial.ofMvPolynomial S := by
  rw [harmonicGradient_eq_sum]
  change polynomialPositionLinearMap _ + polynomialRightPositionLinearMap _ = _
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  have h := fun j => polynomialPosition_add_polynomialRightPosition_tmul_generator j
    (MvPolynomial.pderiv j S)
  simp only [polynomialPosition, polynomialRightPosition] at h
  rw [Finset.sum_congr rfl fun j _ => h j, ← Finset.smul_sum]
  have hE := hS.sum_X_mul_pderiv
  have hsum : ∑ j, CliffordPolynomial.ofMvPolynomial (MvPolynomial.X j * MvPolynomial.pderiv j S) =
      ((k : ℝ) + 1) • CliffordPolynomial.ofMvPolynomial S := by
    simp only [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul]
    rw [← TensorProduct.tmul_sum, hE, ← Nat.cast_smul_eq_nsmul ℝ, TensorProduct.tmul_smul]
    push_cast
    rfl
  rw [hsum, smul_smul]
  congr 1
  ring

/-! ## The second fundamental formula -/

/-- **The second fundamental formula, corrected** ([BS01, §3], p. 7):
`∂(P_k x) = (m − 2) P_k`, i.e. `(−∂)(P_k x) = −(m − 2) P_k`, for the vector-valued
`P_k = ∂S_{k+1}`.  From `P_k x = −2(k + 1) S − x P_k`, `∂S = P_k` and `∂(x P_k) = −(m + 2k) P_k`. -/
theorem polynomialDirac_polynomialRightPosition_harmonicGradient {k : ℕ}
    {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) :
    polynomialDirac (polynomialRightPosition (harmonicGradient S)) =
      ((m : ℝ) - 2) • harmonicGradient S := by
  have hc := polynomialPosition_add_polynomialRightPosition_harmonicGradient hS
  have hx := polynomialDirac_polynomialPosition_of_homogeneous_monogenic
    (harmonicGradient_mem_homogeneous hS) (polynomialMonogenic_harmonicGradient hΔ)
  rw [eq_sub_of_add_eq' hc, ← polynomialDiracLinearMap_apply, map_sub, map_smul,
    polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply, hx, ← harmonicGradient,
    ← Nat.cast_smul_eq_nsmul ℝ, sub_neg_eq_add, ← add_smul]
  push_cast
  congr 1
  ring

/-- `∂(x) = −m`: the right position operator on the constant `1` is the position operator. -/
theorem polynomialDirac_polynomialRightPosition_one :
    polynomialDirac (polynomialRightPosition (CliffordPolynomial.ofClifford
      (1 : EuclideanCliffordAlgebra m))) = (-(m : ℝ)) • CliffordPolynomial.ofClifford 1 := by
  have hpos : polynomialRightPosition (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m)) =
      polynomialPosition (CliffordPolynomial.ofClifford 1) := by
    rw [CliffordPolynomial.ofClifford, polynomialRightPosition_eq_sum, polynomialPosition_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polynomialCoordinateMultiplication_tmul, polynomialRightMul_tmul]
    simp only [mul_one, one_mul]
  rw [hpos, polynomialDirac_polynomialPosition_of_homogeneous_monogenic
    (CliffordPolynomial.ofClifford_mem_degree_zero 1) (polynomialDirac_ofClifford 1),
    ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  module

/-- The constant `1` is not the zero polynomial. -/
theorem ofClifford_one_ne_zero : CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra m) ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg (cliffordPolynomialRealize m) h) 0
  rw [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul, map_zero, Pi.zero_apply,
    map_one, one_smul] at h1
  exact (euclideanCliffordBasis m).ne_zero ∅ (by rw [euclideanCliffordBasis_empty]; exact h1)

/-- **The printed second fundamental formula fails** ([BS01, §3], p. 7: "for every `R_k ∈ M_k`,
`(−∂)(R_k x) = −(m − 2) R_k`"): for `m ≥ 2` and `R_0 = 1`, `(−∂)(x) = m ≠ −(m − 2)`. -/
theorem not_forall_neg_polynomialDirac_polynomialRightPosition (hm : 2 ≤ m) :
    ¬ ∀ (k : ℕ) (R : CliffordPolynomial m), R ∈ homogeneousMonogenicSubmodule m k →
      -polynomialDirac (polynomialRightPosition R) = -(((m : ℝ) - 2) • R) := by
  intro h
  have h1 := h 0 (CliffordPolynomial.ofClifford 1) ((mem_homogeneousMonogenicSubmodule _).2
    ⟨CliffordPolynomial.ofClifford_mem_degree_zero 1, polynomialDirac_ofClifford 1⟩)
  rw [polynomialDirac_polynomialRightPosition_one, neg_inj] at h1
  have h3 : ((-(m : ℝ)) - ((m : ℝ) - 2)) • CliffordPolynomial.ofClifford
      (1 : EuclideanCliffordAlgebra m) = 0 := by
    rw [show ((-(m : ℝ)) - ((m : ℝ) - 2)) • CliffordPolynomial.ofClifford
        (1 : EuclideanCliffordAlgebra m) = (-(m : ℝ)) • CliffordPolynomial.ofClifford 1 -
          ((m : ℝ) - 2) • CliffordPolynomial.ofClifford 1 by module, h1, sub_self]
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rcases smul_eq_zero.1 h3 with h2 | h2
  · linarith
  · exact ofClifford_one_ne_zero h2

/-! ## The monogenic part `R_{k+1}` -/

variable (k : ℕ) in
/-- **The monogenic part** `R_{k+1} = S_{k+1} + (m + 2k)⁻¹ x P_k` of [BS01, §3], p. 7, so that
`S_{k+1} = R_{k+1} − (m + 2k)⁻¹ x P_k` is the Fischer decomposition of `S_{k+1}`. -/
def harmonicMonogenicPart (S : MvPolynomial (Fin m) ℝ) : CliffordPolynomial m :=
  CliffordPolynomial.ofMvPolynomial S +
    ((m : ℝ) + 2 * k)⁻¹ • polynomialPosition (harmonicGradient S)

/-- **`S_{k+1} = R_{k+1} − (m + 2k)⁻¹ x P_k`** ([BS01, §3], p. 7). -/
theorem ofMvPolynomial_eq_harmonicMonogenicPart_sub (k : ℕ) (S : MvPolynomial (Fin m) ℝ) :
    CliffordPolynomial.ofMvPolynomial S =
      harmonicMonogenicPart k S - ((m : ℝ) + 2 * k)⁻¹ • polynomialPosition (harmonicGradient S) := by
  rw [harmonicMonogenicPart, add_sub_cancel_right]

/-- `R_{k+1}` is homogeneous of degree `k + 1`. -/
theorem harmonicMonogenicPart_mem_homogeneous {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous (k + 1)) :
    harmonicMonogenicPart k S ∈ homogeneousCliffordSubmodule m (k + 1) :=
  Submodule.add_mem _ (CliffordPolynomial.ofMvPolynomial_mem_homogeneous hS)
    (Submodule.smul_of_tower_mem _ _ (polynomialPosition_mem_homogeneous (harmonicGradient_mem_homogeneous hS)))

/-- **`R_{k+1}` is monogenic** ([BS01, §3], p. 7): `∂R_{k+1} = P_k − (m + 2k)⁻¹(m + 2k)P_k = 0`,
for `m > 0`. -/
theorem polynomialMonogenic_harmonicMonogenicPart (hm : 0 < m) {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) :
    PolynomialMonogenic (harmonicMonogenicPart k S) := by
  have hx := polynomialDirac_polynomialPosition_of_homogeneous_monogenic
    (harmonicGradient_mem_homogeneous hS) (polynomialMonogenic_harmonicGradient hΔ)
  have hm' : ((m : ℝ) + 2 * k) ≠ 0 := by positivity
  rw [PolynomialMonogenic, harmonicMonogenicPart, ← polynomialDiracLinearMap_apply, map_add,
    map_smul, polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply, hx, ← harmonicGradient,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_neg, smul_smul]
  push_cast
  rw [show ((m : ℝ) + 2 * k)⁻¹ * (2 * k + m) = 1 by field_simp; ring, one_smul, add_neg_cancel]

/-- **`R̄_{k+1} = S_{k+1} + (m + 2k)⁻¹ P_k x`**: the reverse of `R_{k+1}`, since `S` and `P_k` are
fixed by reversion. -/
theorem polynomialReverse_harmonicMonogenicPart (k : ℕ) (S : MvPolynomial (Fin m) ℝ) :
    polynomialReverse (harmonicMonogenicPart k S) =
      CliffordPolynomial.ofMvPolynomial S +
        ((m : ℝ) + 2 * k)⁻¹ • polynomialRightPosition (harmonicGradient S) := by
  rw [harmonicMonogenicPart, map_add, map_smul, polynomialReverse_ofMvPolynomial,
    polynomialReverse_polynomialPosition, polynomialReverse_harmonicGradient]

/-- **"By conjugation"** ([BS01, §3], p. 7): `S_{k+1} = R̄_{k+1} − (m + 2k)⁻¹ P_k x`. -/
theorem ofMvPolynomial_eq_polynomialReverse_harmonicMonogenicPart_sub (k : ℕ)
    (S : MvPolynomial (Fin m) ℝ) :
    CliffordPolynomial.ofMvPolynomial S =
      polynomialReverse (harmonicMonogenicPart k S) -
        ((m : ℝ) + 2 * k)⁻¹ • polynomialRightPosition (harmonicGradient S) := by
  rw [polynomialReverse_harmonicMonogenicPart, add_sub_cancel_right]

/-- **`R̄_{k+1}` is right monogenic** ([BS01, §3], p. 7). -/
theorem polynomialRightMonogenic_polynomialReverse_harmonicMonogenicPart (hm : 0 < m) {k : ℕ}
    {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous (k + 1)) (hΔ : ScalarHarmonic S) :
    PolynomialRightMonogenic (polynomialReverse (harmonicMonogenicPart k S)) :=
  (polynomialRightMonogenic_polynomialReverse_iff _).2
    (polynomialMonogenic_harmonicMonogenicPart hm hS hΔ)

/-- `S_{k+1} = −(2k + 2)⁻¹ (x P_k + P_k x)`. -/
theorem ofMvPolynomial_eq_smul_harmonicGradient {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous (k + 1)) :
    CliffordPolynomial.ofMvPolynomial S =
      (-(2 * (k : ℝ) + 2)⁻¹) • (polynomialPosition (harmonicGradient S) +
        polynomialRightPosition (harmonicGradient S)) := by
  rw [polynomialPosition_add_polynomialRightPosition_harmonicGradient hS, smul_smul,
    show -(2 * (k : ℝ) + 2)⁻¹ * -(2 * ((k : ℝ) + 1)) = 1 by field_simp, one_smul]

/-- **`R_{k+1} = −(2k + 2)⁻¹((m − 2)/(m + 2k) x P_k + P_k x)`** ([BS01, §3], p. 8), for `m > 0`. -/
theorem harmonicMonogenicPart_eq (hm : 0 < m) {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous (k + 1)) :
    harmonicMonogenicPart k S =
      (-(2 * (k : ℝ) + 2)⁻¹) • ((((m : ℝ) - 2) / ((m : ℝ) + 2 * k)) •
        polynomialPosition (harmonicGradient S) + polynomialRightPosition (harmonicGradient S)) := by
  have hm' : ((m : ℝ) + 2 * k) ≠ 0 := by positivity
  have hk : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
  rw [harmonicMonogenicPart, ofMvPolynomial_eq_smul_harmonicGradient hS]
  have hc : -(2 * (k : ℝ) + 2)⁻¹ + ((m : ℝ) + 2 * k)⁻¹ =
      -(2 * (k : ℝ) + 2)⁻¹ * (((m : ℝ) - 2) / ((m : ℝ) + 2 * k)) := by
    field_simp
    ring
  linear_combination (norm := module) hc • polynomialPosition (harmonicGradient S)

/-! ## Pointwise forms -/

/-- The gradient vector `∂S(x) = (∂₁S(x), …, ∂_mS(x))`. -/
def scalarGradientAt (S : MvPolynomial (Fin m) ℝ) (x : EuclideanPoint m) : EuclideanPoint m :=
  fun j => MvPolynomial.eval x (MvPolynomial.pderiv j S)

/-- **`P_k(x) = ∂S(x)`**, the vector of the gradient ([BS01, §3], p. 8). -/
theorem cliffordPolynomialRealize_harmonicGradient (S : MvPolynomial (Fin m) ℝ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (harmonicGradient S) x = ιₘ (scalarGradientAt S x) := by
  rw [harmonicGradient_eq_sum, map_sum, Finset.sum_apply, ι_eq_sum_smul_generator]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordPolynomialRealize_tmul]
  rfl

/-- **Euler's identity** `⟨x, ∂S(x)⟩ = (k + 1) S(x)` for `S` homogeneous of degree `k + 1`. -/
theorem dotProduct_scalarGradientAt {k : ℕ} {S : MvPolynomial (Fin m) ℝ}
    (hS : S.IsHomogeneous (k + 1)) (x : EuclideanPoint m) :
    x ⬝ᵥ scalarGradientAt S x = ((k : ℝ) + 1) * MvPolynomial.eval x S := by
  have h := congrArg (MvPolynomial.eval x) hS.sum_X_mul_pderiv
  simp only [map_sum, map_mul, MvPolynomial.eval_X, nsmul_eq_mul, map_natCast] at h
  rw [dotProduct]
  push_cast at h
  exact h

/-- **`x P_k(x) = −⟨x, ∂⟩S(x) + x ∧ ∂S(x)`** ([BS01, §3], p. 8). -/
theorem ι_mul_cliffordPolynomialRealize_harmonicGradient (S : MvPolynomial (Fin m) ℝ)
    (x : EuclideanPoint m) :
    ιₘ x * cliffordPolynomialRealize m (harmonicGradient S) x =
      wedgeBivector x (scalarGradientAt S x) -
        algebraMap ℝ (EuclideanCliffordAlgebra m) (x ⬝ᵥ scalarGradientAt S x) := by
  rw [cliffordPolynomialRealize_harmonicGradient, ι_mul_ι_eq_wedgeBivector]

/-- **`P_k(x) x = −⟨x, ∂⟩S(x) − x ∧ ∂S(x)`** ([BS01, §3], p. 8). -/
theorem cliffordPolynomialRealize_harmonicGradient_mul_ι (S : MvPolynomial (Fin m) ℝ)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (harmonicGradient S) x * ιₘ x =
      -wedgeBivector x (scalarGradientAt S x) -
        algebraMap ℝ (EuclideanCliffordAlgebra m) (x ⬝ᵥ scalarGradientAt S x) := by
  rw [cliffordPolynomialRealize_harmonicGradient, ι_mul_ι_eq_wedgeBivector, wedgeBivector_swap,
    dotProduct_comm]

/-- **`R_{k+1}(x) = S(x) − (m + 2k)⁻¹⟨x, ∂⟩S(x) + (m + 2k)⁻¹ x ∧ ∂S(x)`** ([BS01, §3], p. 8). -/
theorem cliffordPolynomialRealize_harmonicMonogenicPart (k : ℕ) (S : MvPolynomial (Fin m) ℝ)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (harmonicMonogenicPart k S) x =
      (MvPolynomial.eval x S - ((m : ℝ) + 2 * k)⁻¹ * (x ⬝ᵥ scalarGradientAt S x)) • 1 +
        ((m : ℝ) + 2 * k)⁻¹ • wedgeBivector x (scalarGradientAt S x) := by
  rw [harmonicMonogenicPart, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    cliffordPolynomialRealize_polynomialPosition, smoothPosition,
    ι_mul_cliffordPolynomialRealize_harmonicGradient, CliffordPolynomial.ofMvPolynomial,
    cliffordPolynomialRealize_tmul, Algebra.algebraMap_eq_smul_one, smul_sub, sub_smul, smul_smul]
  abel

/-- **`R_{k+1}(x) = ((m + k − 1)/(m + 2k)) S(x) + (m + 2k)⁻¹ x ∧ ∂S(x)`** ([BS01, §3], p. 8),
for `S` homogeneous of degree `k + 1` and `m > 0`. -/
theorem cliffordPolynomialRealize_harmonicMonogenicPart_eq (hm : 0 < m) {k : ℕ}
    {S : MvPolynomial (Fin m) ℝ} (hS : S.IsHomogeneous (k + 1)) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (harmonicMonogenicPart k S) x =
      (((m : ℝ) + k - 1) / ((m : ℝ) + 2 * k) * MvPolynomial.eval x S) • 1 +
        ((m : ℝ) + 2 * k)⁻¹ • wedgeBivector x (scalarGradientAt S x) := by
  have hm' : ((m : ℝ) + 2 * k) ≠ 0 := by positivity
  rw [cliffordPolynomialRealize_harmonicMonogenicPart, dotProduct_scalarGradientAt hS]
  congr 2
  field_simp
  ring

/-- **`P_k(x) P̄_k(x) = |∂S(x)|²`** is real ([BS01, §3], p. 8). -/
theorem cliffordPolynomialRealize_harmonicGradient_mul_cliffordConj (S : MvPolynomial (Fin m) ℝ)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (harmonicGradient S) x *
        cliffordConj (cliffordPolynomialRealize m (harmonicGradient S) x) =
      (∑ j, scalarGradientAt S x j ^ 2) • 1 := by
  rw [cliffordPolynomialRealize_harmonicGradient, cliffordConj_ι, mul_neg, ι_mul_ι_self, neg_smul,
    neg_neg, euclideanNormSq]

end CliffordAnalysis
