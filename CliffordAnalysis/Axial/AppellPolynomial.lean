/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.Realization
public import CliffordAnalysis.CK.FueterSce
public import CliffordAnalysis.CK.PositionPowerExtension
public import CliffordAnalysis.Euclidean.Centre
public import CliffordAnalysis.Spherical.InvariantPolynomial

/-!
# The Appell polynomials `Q_k`, the generalized CK extensions of `x₀ᵏ`

[DDG23, (4.8) i)–iii) and Corollary 4.9, pp. 13–14]. The generalized CK extension extends a function
of `x₀` on the real axis to an axial monogenic function on `ℝ^{n+1}`. For `x₀ᵏ` it is the
polynomial `Q_k` (`ckAppellPolynomial`), written here in the axial monomials `x₀ᵃ xᵇ` of
`CK/FueterSce.lean`:

`Q_k = ∑_{a+b=k} k!/(a! P(b)) x₀ᵃ xᵇ`,   `P(b) = κ(1) ⋯ κ(b)`,

with `D(xᵇ) = −κ(b) xᵇ⁻¹`, `κ(b) = b` for even and `b + n − 1` for odd `b` (`appellDenominator`).
For `n ≥ 1`:

* `Q_k = (k!/P(k)) CK(xᵏ)`, the CK extension from the hyperplane `x₀ = 0` of a multiple of `xᵏ`
  (`ckAppellPolynomial_eq_smul_ckExtension`, from `ckExtension_polynomialPositionPower`); so `Q_k`
  is monogenic (`ckDirac_ckAppellPolynomial`, (4.8) i));
* `∂₀ Q_{k+1} = (k + 1) Q_k`, hence the Appell property `½(∂₀ − D) Q_{k+1} = (k + 1) Q_k`
  (`ckTimeDerivative_ckAppellPolynomial`, `ckConjugateDirac_ckAppellPolynomial`, (4.8) ii));
* `Q_k = x₀ᵏ` on the axis (`ckRealize_ckAppellPolynomial_axis`, so `Q_k(1) = 1`, (4.8) iii));
* it is the only axial monogenic polynomial that is `x₀ᵏ` on the axis
  (`ckAxialSum_eq_ckAppellPolynomial`): the axial monomials are linearly independent, as one sees
  on the line `t + r e₁` (`eq_zero_of_ckAxialSum_eq_zero`), and an axial monogenic polynomial
  vanishing on the axis has coefficients `c(a, b + 1) = (a + 1) c(a + 1, b)/κ(b + 1)` vanishing by
  induction on `b` (`eq_zero_of_ckDirac_ckAxialSum`);
* for `n = 2m + 1`, the Fueter–Sce map sends `x^{k+2m}` to a multiple of `Q_k`:
  `Δᵐ (x₀ + x)^{k+2m} = c(m, k) (P(k)/k!) Q_k` (Corollary 4.9,
  `ckLaplacian_iterate_ckPosition_pow_eq_smul_ckAppellPolynomial`), from the closed form of
  `CK/FueterSce.lean`.

The source writes `Q_k = ∑_j T_j^k x̄^{k−j} xʲ` in the paravector `x = x₀ + x` and its conjugate,
with Pochhammer coefficients `T_j^k`; as printed it is not monogenic for any `k ≥ 1`, and with the
bars exchanged it is this `Q_k` (`Axial/AppellPrinted.lean` for `k = 1`,
`Axial/AppellPochhammer.lean` for every `k`).
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace CliffordAnalysis

variable {n : ℕ}

/-- `P(b) = κ(1) ⋯ κ(b)`. -/
def appellDenominator (n b : ℕ) : ℝ :=
  ∏ i ∈ Finset.range b, positionPowerDiracConstant n 0 (i + 1)

/-- The coefficients of `Q_k` in the axial monomials: `k!/(a! P(b))` for `a + b = k`. -/
def appellCoeff (n k : ℕ) : ℕ → ℕ → ℝ :=
  fun a b => if a + b = k then (k.factorial : ℝ) / (a.factorial * appellDenominator n b) else 0

/-- **The Appell polynomial** `Q_k = ∑_{a+b=k} k!/(a! P(b)) x₀ᵃ xᵇ` [DDG23, (4.8), p. 14]. -/
def ckAppellPolynomial (n k : ℕ) : CKPolynomial n :=
  ckAxialSum n (k + 1) (appellCoeff n k)

/-- The coefficients of `Q_k` vanish outside `[0, k]²`. -/
theorem axialSupported_appellCoeff (k : ℕ) : AxialSupported (k + 1) (appellCoeff n k) :=
  fun a b h => by
    simp only [appellCoeff]
    rw [ite_eq_right (by omega)]

/-- `κ(t+1) ≠ 0` for `n ≥ 1`: it is `t + 1` or `t + n`. -/
theorem positionPowerDiracConstant_ne_zero (hn : n ≠ 0) (t : ℕ) :
    positionPowerDiracConstant n 0 (t + 1) ≠ 0 := by
  unfold positionPowerDiracConstant
  split_ifs
  · positivity
  · have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    push_cast; linarith

/-- `P(b) ≠ 0` for `n ≥ 1`. -/
theorem appellDenominator_ne_zero (hn : n ≠ 0) (b : ℕ) : appellDenominator n b ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun t _ => positionPowerDiracConstant_ne_zero hn t

/-- Padding an axial sum with zero coefficients. -/
theorem ckAxialSum_of_le {N M : ℕ} {c : ℕ → ℕ → ℝ} (hc : AxialSupported N c) (h : N ≤ M) :
    ckAxialSum n M c = ckAxialSum n N c := by
  unfold ckAxialSum
  symm
  rw [Finset.sum_subset (Finset.range_subset_range.mpr h) fun a _ ha =>
    Finset.sum_eq_zero fun b _ => by rw [hc a b (Or.inl (by simpa using ha)), zero_smul]]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Finset.sum_subset (Finset.range_subset_range.mpr h) fun b _ hb => by
    rw [hc a b (Or.inr (by simpa using hb)), zero_smul]

/-- `∂₀` on the coefficients of `Q_{k+1}` gives `(k + 1)` times those of `Q_k`. -/
theorem axialTimeShift_appellCoeff (k : ℕ) :
    axialTimeShift (appellCoeff n (k + 1)) = ((k : ℝ) + 1) • appellCoeff n k := by
  funext a b
  simp only [axialTimeShift, appellCoeff, Pi.smul_apply, smul_eq_mul]
  by_cases h : a + b = k
  · simp only [show a + 1 + b = k + 1 by omega, h, ite_true]
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    by_cases hP : appellDenominator n b = 0
    · simp [hP]
    · field_simp
  · simp only [show ¬(a + 1 + b = k + 1) by omega, h, ite_false]; ring

/-- `∂₀ Q_{k+1} = (k + 1) Q_k`. -/
theorem ckTimeDerivative_ckAppellPolynomial (k : ℕ) :
    ckTimeDerivative (ckAppellPolynomial n (k + 1)) = ((k : ℝ) + 1) • ckAppellPolynomial n k := by
  rw [ckAppellPolynomial, ckTimeDerivative_ckAxialSum (axialSupported_appellCoeff _),
    axialTimeShift_appellCoeff, ckAxialSum_smul,
    ckAxialSum_of_le (axialSupported_appellCoeff k) (by omega)]
  rfl

/-- Multiplying the polynomial factor by `q` is left multiplication by `1 ⊗ q`. -/
theorem ckScalarPolynomialMul_eq_tmul_mul (q : MvPolynomial (Option (Fin n)) ℝ)
    (F : CKPolynomial n) : ckScalarPolynomialMul q F = CKPolynomial.tmul 1 q * F := by
  induction F using TensorProduct.inductionOn with
  | tmul a p =>
      change ckScalarPolynomialMul q (CKPolynomial.tmul a p) = _ * CKPolynomial.tmul a p
      rw [ckScalarPolynomialMul_tmul, CKPolynomial.tmul, CKPolynomial.tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  | add F G hF hG => rw [map_add, hF, hG, mul_add]

/-- An axial sum along the antidiagonal `a + b = k`. -/
theorem ckAxialSum_antidiagonal (k : ℕ) (c : ℕ → ℕ → ℝ) (hc : ∀ a b, a + b ≠ k → c a b = 0) :
    ckAxialSum n (k + 1) c =
      ∑ j ∈ Finset.range (k + 1), c j (k - j) • ckAxialMonomial n j (k - j) := by
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  rw [Finset.sum_eq_single (k - a)]
  · intro b _ hb
    rw [hc a b (by omega), zero_smul]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

/-- `P(k) = P(k − j) κ(k) κ(k − 1) ⋯ κ(k − j + 1)`. -/
theorem appellDenominator_split {j k : ℕ} (hj : j ≤ k) :
    appellDenominator n k = appellDenominator n (k - j) *
      ∏ i ∈ Finset.range j, positionPowerDiracConstant n 0 (k - i) := by
  unfold appellDenominator
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + l - j = l by omega, add_comm j l, Finset.prod_range_add]
  congr 1
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  congr 1
  omega

/-- **`Q_k` is the normalized CK extension of `xᵏ`**: `Q_k = (k!/P(k)) CK(xᵏ)`. -/
theorem ckAppellPolynomial_eq_smul_ckExtension (hn : n ≠ 0) (k : ℕ) :
    ckAppellPolynomial n k = ((k.factorial : ℝ) / appellDenominator n k) •
      ckExtension (polynomialPositionPower k (CliffordPolynomial.ofClifford 1)) := by
  rw [ckExtension_polynomialPositionPower (CliffordPolynomial.ofClifford_mem_degree_zero 1)
    (polynomialDirac_ofClifford 1), Finset.smul_sum, ckAppellPolynomial,
    ckAxialSum_antidiagonal k _ fun a b h => by simp [appellCoeff, h]]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [smul_smul, ← ckSpatialPosition_pow_eq_boundaryLift]
  have hmon : ckScalarPolynomialMul (X none ^ j) (ckSpatialPosition n ^ (k - j)) =
      ckAxialMonomial n j (k - j) := by
    rw [ckScalarPolynomialMul_eq_tmul_mul]
    rfl
  rw [hmon]
  congr 1
  simp only [appellCoeff, show j + (k - j) = k by omega, ite_true]
  rw [appellDenominator_split hj']
  have h1 := appellDenominator_ne_zero hn (k - j)
  have h2 : ∏ i ∈ Finset.range j, positionPowerDiracConstant n 0 (k - i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => by
      have := Finset.mem_range.mp hi
      rw [show k - i = (k - i - 1) + 1 by omega]
      exact positionPowerDiracConstant_ne_zero hn _
  field_simp

/-- **`Q_k` is monogenic** [DDG23, (4.8) i), p. 14]. -/
theorem ckDirac_ckAppellPolynomial (hn : n ≠ 0) (k : ℕ) : ckDirac (ckAppellPolynomial n k) = 0 := by
  rw [ckAppellPolynomial_eq_smul_ckExtension hn, ckDirac_real_smul, ckDirac_ckExtension, smul_zero]

/-- **The Appell property** [DDG23, (4.8) ii), p. 14]: `½(∂₀ − D) Q_{k+1} = (k+1) Q_k`. -/
theorem ckConjugateDirac_ckAppellPolynomial (hn : n ≠ 0) (k : ℕ) :
    (1 / 2 : ℝ) • ckConjugateDirac (ckAppellPolynomial n (k + 1)) =
      ((k : ℝ) + 1) • ckAppellPolynomial n k := by
  have h := ckDirac_ckAppellPolynomial hn (k + 1)
  rw [ckDirac, add_eq_zero_iff_eq_neg] at h
  rw [ckConjugateDirac, ← neg_neg (ckSpatialDirac _), ← h, sub_neg_eq_add,
    ckTimeDerivative_ckAppellPolynomial, ← two_smul ℝ, smul_smul]
  norm_num

/-- An axial monomial on the axis: `x₀ᵃ xᵇ` at `(t, 0)` is `tᵃ` for `b = 0` and `0` otherwise. -/
theorem ckRealize_ckAxialMonomial_axis (a b : ℕ) (t : ℝ) :
    ckRealize n (ckAxialMonomial n a b) (t, 0) = (if b = 0 then t ^ a else 0) • 1 := by
  rw [ckAxialMonomial, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, ckRealize_timePow,
    ckRealize_ckSpatialPosition, map_zero]
  rcases b with _ | b
  · simp
  · simp

/-- **`Q_k` is `x₀ᵏ` on the axis** [DDG23, p. 14]. -/
theorem ckRealize_ckAppellPolynomial_axis (k : ℕ) (t : ℝ) :
    ckRealize n (ckAppellPolynomial n k) (t, 0) = t ^ k • 1 := by
  rw [ckAppellPolynomial, ckAxialSum_antidiagonal k _ fun a b h => by simp [appellCoeff, h],
    map_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · rw [map_smul, Pi.smul_apply, ckRealize_ckAxialMonomial_axis, Nat.sub_self]
    simp [appellCoeff, appellDenominator, Nat.factorial_ne_zero, smul_smul]
  · intro j hj hjk
    have := Finset.mem_range.mp hj
    rw [map_smul, Pi.smul_apply, ckRealize_ckAxialMonomial_axis]
    simp [show k - j ≠ 0 by omega]
  · simp

/-- The functional `y ↦ y_∅ + y_{1}` on a power of `e₁`: `(e₁)ᵇ ↦ (−1)^{⌊b/2⌋}`. -/
theorem coord_add_coord_gen_pow (hn : n ≠ 0) (b : ℕ) :
    ((euclideanCliffordBasis n).coord ∅ +
      (euclideanCliffordBasis n).coord {⟨0, Nat.pos_of_ne_zero hn⟩})
      (euclideanCliffordGenerator ⟨0, Nat.pos_of_ne_zero hn⟩ ^ b) = (-1 : ℝ) ^ (b / 2) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i = ⟨0, Nat.pos_of_ne_zero hn⟩ := ⟨_, rfl⟩
  rw [← hi]
  have hsq : euclideanCliffordGenerator i ^ 2 = -1 := by
    rw [sq]; exact gen_mul_gen_self i
  have hne : (∅ : Finset (Fin n)) ≠ {i} := (Finset.singleton_ne_empty i).symm
  have hm1 : (-1 : EuclideanCliffordAlgebra n) = (-1 : ℝ) • 1 := by rw [neg_one_smul]
  rcases Nat.even_or_odd' b with ⟨j, rfl | rfl⟩
  · have he : euclideanCliffordGenerator i ^ (2 * j) =
        (-1 : ℝ) ^ j • euclideanCliffordBasis n ∅ := by
      rw [pow_mul, hsq, hm1, smul_pow, one_pow, euclideanCliffordBasis_empty]
    rw [he, show 2 * j / 2 = j by omega, map_smul]
    simp only [LinearMap.add_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, hne, ite_true, ite_false, smul_eq_mul]
    ring
  · have ho : euclideanCliffordGenerator i ^ (2 * j + 1) =
        (-1 : ℝ) ^ j • euclideanCliffordBasis n {i} := by
      rw [pow_succ, pow_mul, hsq, hm1, smul_pow, one_pow, smul_mul_assoc, one_mul,
        euclideanCliffordBasis_singleton]
      rfl
    rw [ho, show (2 * j + 1) / 2 = j by omega, map_smul]
    simp only [LinearMap.add_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, hne.symm, ite_true, ite_false, smul_eq_mul]
    ring

/-- `x₀ᵃ xᵇ` realized: `tᵃ xᵇ`. -/
theorem ckRealize_ckAxialMonomial (a b : ℕ) (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckAxialMonomial n a b) p =
      p.1 ^ a • CliffordAlgebra.ι (euclideanQuadraticForm n) p.2 ^ b := by
  rw [ckAxialMonomial, map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, ckRealize_timePow,
    ckRealize_ckSpatialPosition, smul_mul_assoc, one_mul]

/-- **The axial monomials are linearly independent**, `n ≥ 1`: an axial sum vanishes only with its
coefficient array. -/
theorem eq_zero_of_ckAxialSum_eq_zero (hn : n ≠ 0) {N : ℕ} {c : ℕ → ℕ → ℝ}
    (hc : AxialSupported N c) (h : ckAxialSum n N c = 0) : c = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, i = ⟨0, Nat.pos_of_ne_zero hn⟩ := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : EuclideanCliffordAlgebra n →ₗ[ℝ] ℝ,
      φ = (euclideanCliffordBasis n).coord ∅ + (euclideanCliffordBasis n).coord {i} := ⟨_, rfl⟩
  have hgen : ∀ b, φ (euclideanCliffordGenerator i ^ b) = (-1 : ℝ) ^ (b / 2) := fun b => by
    rw [hφ, hi]; exact coord_add_coord_gen_pow hn b
  have key : ∀ t r : ℝ, ∑ b ∈ Finset.range N,
      (∑ a ∈ Finset.range N, (c a b * (-1 : ℝ) ^ (b / 2)) * t ^ a) * r ^ b = 0 := fun t r => by
    have := congrArg (fun F => φ (ckRealize n F (t, r • standardBasisVector i))) h
    simp only [ckAxialSum, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
      ckRealize_ckAxialMonomial, smul_pow, map_zero, Pi.zero_apply] at this
    rw [Finset.sum_comm] at this
    rw [← this]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
      euclideanCliffordGenerator i from rfl, hgen, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  funext a b
  by_cases hab : N ≤ a ∨ N ≤ b
  · exact hc a b hab
  push Not at hab
  have h2 : ∀ t : ℝ, ∑ a ∈ Finset.range N, (c a b * (-1 : ℝ) ^ (b / 2)) * t ^ a = 0 := fun t =>
    coeff_eq_zero_of_forall_sum (key t) b hab.2
  have h3 := coeff_eq_zero_of_forall_sum h2 a hab.1
  simpa using h3

/-- **An axial monogenic polynomial vanishing on the axis vanishes**, `n ≥ 1`. -/
theorem eq_zero_of_ckDirac_ckAxialSum (hn : n ≠ 0) {N : ℕ} {c : ℕ → ℕ → ℝ}
    (hc : AxialSupported N c) (hD : ckDirac (ckAxialSum n N c) = 0)
    (hax : ∀ t : ℝ, ckRealize n (ckAxialSum n N c) (t, 0) = 0) : c = 0 := by
  have hrec := eq_zero_of_ckAxialSum_eq_zero hn (hc.axialTimeShift.add hc.axialDiracShift)
    ((ckDirac_ckAxialSum hc).symm.trans hD)
  have h0 : ∀ a, c a 0 = 0 := by
    have hsum : ∀ t : ℝ, ∑ a ∈ Finset.range N, c a 0 * t ^ a = 0 := fun t => by
      have h := hax t
      simp only [ckAxialSum, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply,
        ckRealize_ckAxialMonomial_axis, smul_smul] at h
      have h1 : (∑ a ∈ Finset.range N, c a 0 * t ^ a) • (1 : EuclideanCliffordAlgebra n) = 0 := by
        rw [← h, Finset.sum_smul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb])
          (fun h' => absurd (Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega)) h')]
        simp
      have hne : (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
        rw [← euclideanCliffordBasis_empty]
        exact (euclideanCliffordBasis n).ne_zero ∅
      exact (smul_eq_zero.mp h1).resolve_right hne
    intro a
    by_cases ha : N ≤ a
    · exact hc a 0 (Or.inl ha)
    · exact coeff_eq_zero_of_forall_sum hsum a (by omega)
  funext a b
  induction b generalizing a with
  | zero => exact h0 a
  | succ b ih =>
      have h := congrFun (congrFun hrec a) b
      simp only [Pi.add_apply, axialTimeShift, axialDiracShift, ih (a + 1), mul_zero, zero_add,
        Pi.zero_apply, neg_mul, neg_eq_zero, mul_eq_zero] at h
      exact h.resolve_left (positionPowerDiracConstant_ne_zero hn b)

/-- **`Q_k` is the unique axial monogenic polynomial equal to `x₀ᵏ` on the axis** [DDG23, p. 14],
`n ≥ 1`. -/
theorem ckAxialSum_eq_ckAppellPolynomial (hn : n ≠ 0) {N k : ℕ} {c : ℕ → ℕ → ℝ}
    (hc : AxialSupported N c) (hD : ckDirac (ckAxialSum n N c) = 0)
    (hax : ∀ t : ℝ, ckRealize n (ckAxialSum n N c) (t, 0) = t ^ k • 1) :
    ckAxialSum n N c = ckAppellPolynomial n k := by
  have hc' : AxialSupported (N + k + 1) c := fun a b h => hc a b (by omega)
  have hq : AxialSupported (N + k + 1) (appellCoeff n k) := fun a b h =>
    axialSupported_appellCoeff k a b (by omega)
  have hd := hc'.add (hq.smul (-1))
  have hsum : ckAxialSum n (N + k + 1) (c + (-1 : ℝ) • appellCoeff n k) =
      ckAxialSum n N c - ckAppellPolynomial n k := by
    rw [ckAxialSum_add, ckAxialSum_smul, ckAxialSum_of_le hc (by omega),
      ckAxialSum_of_le (axialSupported_appellCoeff k) (by omega), sub_eq_add_neg]
    simp only [ckAppellPolynomial, add_right_inj]
    exact neg_one_smul ℝ (ckAxialSum n (k + 1) (appellCoeff n k))
  have hz := eq_zero_of_ckDirac_ckAxialSum hn hd
    (by rw [hsum, sub_eq_add_neg, ← neg_one_smul ℝ (ckAppellPolynomial n k), ckDirac_add,
      ckDirac_real_smul, hD, ckDirac_ckAppellPolynomial hn, smul_zero, add_zero])
    (fun t => by rw [hsum, map_sub, Pi.sub_apply, hax, ckRealize_ckAppellPolynomial_axis, sub_self])
  rw [← sub_eq_zero, ← hsum, hz, ckAxialSum_zero]

/-- `CK(xᵏ) = (P(k)/k!) Q_k`. -/
theorem ckExtension_polynomialPositionPower_one_eq_smul (hn : n ≠ 0) (k : ℕ) :
    ckExtension (polynomialPositionPower k (CliffordPolynomial.ofClifford 1)) =
      (appellDenominator n k / k.factorial) • ckAppellPolynomial n k := by
  rw [ckAppellPolynomial_eq_smul_ckExtension hn, smul_smul,
    div_mul_div_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k),
    div_self (appellDenominator_ne_zero hn k), one_smul]

/-- **The Fueter–Sce map sends `x^{k+2m}` to a multiple of `Q_k`** [DDG23, Corollary 4.9, p. 14]:
for `n = 2m + 1`, `Δᵐ (x₀ + x)^{k+2m} = c(m, k) (P(k)/k!) Q_k`, with `c(m, k)` the constant of
`CK/FueterSce.lean`. -/
theorem ckLaplacian_iterate_ckPosition_pow_eq_smul_ckAppellPolynomial (m k : ℕ) :
    ckLaplacian^[m + 1] (ckPosition (2 * (m + 1) + 1) ^ (k + 2 * (m + 1))) =
      (fueterSceConstant (m + 1) k * (appellDenominator (2 * (m + 1) + 1) k / k.factorial)) •
        ckAppellPolynomial (2 * (m + 1) + 1) k := by
  rw [ckLaplacian_iterate_ckPosition_pow_eq_smul_ckExtension,
    ckExtension_polynomialPositionPower_one_eq_smul (by omega), smul_smul]

end CliffordAnalysis
