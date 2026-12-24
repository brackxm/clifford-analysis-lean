/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.AppellPolynomial
public import CliffordAnalysis.CK.HomogeneousComponent
public import CliffordAnalysis.CK.Primitive
public import CliffordAnalysis.CK.RightModule

/-!
# Shifted Appell sequences of monogenic polynomials

[Pen13]: a sequence `(M_j)` of polynomials on `ℝ^{n+1}`, monogenic (`(∂₀ + D) M_j = 0`) and with
`½ D̄ M_j = j M_{j−1}` for `j ≥ 1` (`D̄ = ∂₀ − D`, `½ D̄` the hypercomplex derivative), is a
**shifted Appell sequence** (`IsShiftedAppellSequence`); its first term `M₀` need not be constant.
For `n ≥ 1`:

* the shifted Appell sequences form a right `Cl_{0,n}`-module (`IsShiftedAppellSequence.add`,
  `.sum`, `.rightMul`); an Appell sequence in the classical sense (`IsCKPolynomialSequence`,
  index = degree) starts with a constant (`IsCKPolynomialSequence.mem_homogeneous_zero`);
* `½ D̄ CK[g] = −D CK[g] = −CK[Dg]` ([Pen13, (5)], `half_smul_ckConjugateDirac_ckExtension`), and
  the CK extension of polynomial data with its series, on all of `ℝ^{n+1}` ([Pen13, Theorem 2] for
  polynomials, `ckExtension_spec`);
* for `P` homogeneous monogenic of degree `d` on `ℝⁿ`, `λ_j = j!/∏_{s=1}^{j} κ_d(ν + s)` and
  `M_j = λ_j CK[x^{ν+j} P]` is a shifted Appell sequence of homogeneous monogenic polynomials of
  degree `d + ν + j` ([Pen13, Lemma 1], `isShiftedAppellSequence_shiftedAppellSequence`), where
  `κ_d(t)` is the constant of `D(xᵗP) = −κ_d(t) x^{t−1}P` (`positionPowerDiracConstant`), with
  the explicit form of `M_j` in `x₀ʲ x^{ν+j−i}P` (`shiftedAppellSequence_eq_sum`);
* every homogeneous monogenic polynomial of degree `k` on `ℝ^{n+1}` is the first term of a shifted
  Appell sequence of homogeneous monogenic polynomials ([Pen13, Theorem 1],
  `exists_isShiftedAppellSequence_of_mem_homogeneousCKSubmodule`): it is `CK` of its restriction
  `∑_ν x^ν P_{k−ν}` (Fischer decomposition), and the sequence is `∑_ν M^{k,ν}_j`; so is every
  monogenic polynomial (`exists_isShiftedAppellSequence`), through its homogeneous components.

The sequence for `P = 1`, `ν = 0` is the Appell sequence `Q_j` of [DDG23]
(`shiftedAppellSequence_one_eq_ckAppellPolynomial`), and for `ν = 0` it is the sequence
`j!/∏_{s=0}^{j} β_d(s) CK[xʲ P]`, `β_d(0) = 1`, of Peña Peña's earlier preprint arXiv:1102.1833,
formula (8) (`shiftedAppellSequence_zero_eq`).
-/

@[expose] public section

noncomputable section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Shifted Appell sequences -/

/-- **A shifted Appell sequence of monogenic polynomials** [Pen13, (1), p. 3]: every `M j` is
monogenic and `½ D̄ M_j = j M_{j−1}` for `j ≥ 1`. -/
def IsShiftedAppellSequence (M : ℕ → CKPolynomial n) : Prop :=
  (∀ j, ckDirac (M j) = 0) ∧
    ∀ j, 1 ≤ j → (1 / 2 : ℝ) • ckConjugateDirac (M j) = (j : ℝ) • M (j - 1)

/-- **A polynomial sequence**: the index of each term is its degree (the components of degree
`> j` of `M j` vanish, its degree-`j` component does not). -/
def IsCKPolynomialSequence (M : ℕ → CKPolynomial n) : Prop :=
  ∀ j, ckHomogeneousComponent j (M j) ≠ 0 ∧ ∀ d, j < d → ckHomogeneousComponent d (M j) = 0

/-- **The first term of a polynomial sequence is a constant** [Pen13, p. 3]. -/
theorem IsCKPolynomialSequence.exists_eq_tmul {M : ℕ → CKPolynomial n}
    (hM : IsCKPolynomialSequence M) : ∃ a, M 0 = CKPolynomial.tmul a 1 := by
  obtain ⟨a, ha⟩ := exists_ckHomogeneousComponent_zero_eq_tmul (M 0)
  refine ⟨a, ?_⟩
  rw [eq_sum_ckHomogeneousComponent (hM 0).2, Finset.sum_range_one, ha]

private theorem ckConjugateDirac_add' (F G : CKPolynomial n) :
    ckConjugateDirac (F + G) = ckConjugateDirac F + ckConjugateDirac G := by
  rw [ckConjugateDirac, ckConjugateDirac, ckConjugateDirac, map_add, ckSpatialDirac_add]
  abel

/-- The sum of two shifted Appell sequences. -/
theorem IsShiftedAppellSequence.add {M N : ℕ → CKPolynomial n} (hM : IsShiftedAppellSequence M)
    (hN : IsShiftedAppellSequence N) : IsShiftedAppellSequence (M + N) := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · rw [Pi.add_apply, ckDirac_add, hM.1 j, hN.1 j, add_zero]
  · rw [Pi.add_apply, Pi.add_apply, ckConjugateDirac_add', smul_add, smul_add, hM.2 j hj,
      hN.2 j hj]

/-- The zero sequence is a shifted Appell sequence. -/
theorem isShiftedAppellSequence_zero : IsShiftedAppellSequence (0 : ℕ → CKPolynomial n) := by
  refine ⟨fun j => ?_, fun j _ => ?_⟩
  · simp [ckDirac, ckSpatialDirac_zero]
  · simp [ckConjugateDirac, ckSpatialDirac_zero]

/-- A finite sum of shifted Appell sequences. -/
theorem IsShiftedAppellSequence.sum {ι : Type*} (s : Finset ι) {M : ι → ℕ → CKPolynomial n}
    (hM : ∀ i ∈ s, IsShiftedAppellSequence (M i)) :
    IsShiftedAppellSequence fun j => ∑ i ∈ s, M i j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      convert isShiftedAppellSequence_zero (n := n) using 1
      funext j
      simp
  | insert i s hi ih =>
      have h := (hM i (Finset.mem_insert_self i s)).add
        (ih fun t ht => hM t (Finset.mem_insert_of_mem ht))
      convert h using 1
      funext j
      simp [Finset.sum_insert hi]

/-- **The right `Cl_{0,n}`-module structure** [Pen13, p. 3]: a shifted Appell sequence times a
Clifford number on the right. -/
theorem IsShiftedAppellSequence.rightMul {M : ℕ → CKPolynomial n}
    (hM : IsShiftedAppellSequence M) (a : EuclideanCliffordAlgebra n) :
    IsShiftedAppellSequence fun j => ckRightMul a (M j) := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · rw [← ckRightMul_ckDirac, hM.1 j, map_zero]
  · have hc : ckConjugateDirac (ckRightMul a (M j)) = ckRightMul a (ckConjugateDirac (M j)) := by
      rw [ckConjugateDirac, ckConjugateDirac, map_sub, ckRightMul_ckTimeDerivative,
        ckRightMul_ckSpatialDirac]
    rw [hc, ← LinearMap.map_smul_of_tower, hM.2 j hj, LinearMap.map_smul_of_tower]

/-- A real multiple of a shifted Appell sequence. -/
theorem IsShiftedAppellSequence.smul {M : ℕ → CKPolynomial n} (hM : IsShiftedAppellSequence M)
    (c : ℝ) : IsShiftedAppellSequence (c • M) := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · rw [Pi.smul_apply, ckDirac_real_smul, hM.1 j, smul_zero]
  · rw [Pi.smul_apply, Pi.smul_apply, ckConjugateDirac_real_smul, smul_comm, hM.2 j hj,
      smul_comm]

/-! ### The hypercomplex derivative -/

/-- **The hypercomplex derivative of a monogenic polynomial** [Pen13, p. 2]:
`½ D̄ F = ∂₀ F = −D F` when `(∂₀ + D) F = 0`. -/
theorem half_smul_ckConjugateDirac_of_ckDirac_eq_zero {F : CKPolynomial n} (hF : ckDirac F = 0) :
    (1 / 2 : ℝ) • ckConjugateDirac F = ckTimeDerivative F ∧
      ckTimeDerivative F = -ckSpatialDirac F := by
  have hs : ckSpatialDirac F = -ckTimeDerivative F := eq_neg_of_add_eq_zero_right hF
  refine ⟨?_, by rw [hs, neg_neg]⟩
  rw [ckConjugateDirac, hs, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- **[Pen13, (5), p. 4]**: `½ D̄ CK[g] = −D CK[g] = −CK[D g]`. -/
theorem half_smul_ckConjugateDirac_ckExtension (g : CliffordPolynomial n) :
    (1 / 2 : ℝ) • ckConjugateDirac (ckExtension g) = -ckSpatialDirac (ckExtension g) ∧
      -ckSpatialDirac (ckExtension g) = -ckExtension (polynomialDirac g) := by
  obtain ⟨h1, h2⟩ := half_smul_ckConjugateDirac_of_ckDirac_eq_zero (ckDirac_ckExtension g)
  exact ⟨h1.trans h2, h2.symm.trans (ckTimeDerivative_ckExtension g)⟩

/-- **[Pen13, Theorem 2], p. 4, for polynomial data**: `CK[g]` is monogenic on `ℝ^{n+1}`, equals
`g` on `x₀ = 0`, is the only such polynomial, and is `∑_j ((−x₀)ʲ/j!) Dʲ g`, the series stopping
at the nilpotence index of `D` on `g`. -/
theorem ckExtension_spec (g : CliffordPolynomial n) :
    (ckDirac (ckExtension g) = 0 ∧ ckBoundaryEval (ckExtension g) = g) ∧
      (∀ F : CKPolynomial n, ckDirac F = 0 → ckBoundaryEval F = g → F = ckExtension g) ∧
        ckExtension g =
          ∑ j ∈ Finset.range (polynomialDiracNilpotenceIndex g + 1),
            ((-1 : ℝ) ^ j / (j.factorial : ℝ)) •
              ckScalarPolynomialMul (X none ^ j) (ckBoundaryLift (polynomialDiracIterate j g)) := by
  refine ⟨⟨ckDirac_ckExtension g, ckBoundaryEval_ckExtension g⟩,
    fun F hF hb => ckExtension_unique g F hF hb, ?_⟩
  rw [ckExtension_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ckSeriesTerm, ckSeriesScalar, ckScalarPolynomialMul_C_mul, ckSeriesCoefficient_eq]

/-! ### The constants -/

/-- `λ_j = j!/∏_{s=1}^{j} κ_d(ν + s)` [Pen13, Lemma 1, p. 5]; `λ₀ = 1`. -/
def shiftedAppellLambda (n d ν j : ℕ) : ℝ :=
  (j.factorial : ℝ) / ∏ s ∈ Finset.Icc 1 j, positionPowerDiracConstant n d (ν + s)

/-- `μ_j = ∏_{s=ν−j+1}^{ν} κ_d(s)` [Pen13, p. 5]; `μ₀ = 1`. -/
def shiftedAppellMu (n d ν j : ℕ) : ℝ :=
  ∏ s ∈ Finset.Icc (ν - j + 1) ν, positionPowerDiracConstant n d s

private theorem prod_Icc_one_eq_prod_range (f : ℕ → ℝ) (ν j : ℕ) :
    ∏ s ∈ Finset.Icc 1 j, f (ν + s) = ∏ i ∈ Finset.range j, f (ν + i + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ, add_assoc]

private theorem prod_Icc_sub_eq_prod_range (f : ℕ → ℝ) {ν j : ℕ} (hj : j ≤ ν) :
    ∏ s ∈ Finset.Icc (ν - j + 1) ν, f s = ∏ i ∈ Finset.range j, f (ν - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Finset.prod_range_succ, ← ih (by omega),
        show ν - (j + 1) + 1 = ν - j by omega,
        ← Finset.insert_Icc_add_one_left_eq_Icc (by omega : ν - j ≤ ν),
        Finset.prod_insert (by simp), mul_comm]

private theorem prod_range_lambda_ne_zero (hn : n ≠ 0) (d ν j : ℕ) :
    ∏ i ∈ Finset.range j, positionPowerDiracConstant n d (ν + i + 1) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ =>
    (positionPowerDiracConstant_succ_pos (Nat.pos_of_ne_zero hn) d _).ne'

private theorem shiftedAppellLambda_eq (n d ν j : ℕ) :
    shiftedAppellLambda n d ν j =
      (j.factorial : ℝ) / ∏ i ∈ Finset.range j, positionPowerDiracConstant n d (ν + i + 1) := by
  rw [shiftedAppellLambda, prod_Icc_one_eq_prod_range]

/-- `λ₀ = 1`. -/
@[simp]
theorem shiftedAppellLambda_zero (n d ν : ℕ) : shiftedAppellLambda n d ν 0 = 1 := by
  simp [shiftedAppellLambda]

/-- `κ_d(ν + j + 1) λ_{j+1} = (j + 1) λ_j`, the step of [Pen13, Lemma 1, proof]. -/
theorem shiftedAppellLambda_succ_mul (hn : n ≠ 0) (d ν j : ℕ) :
    shiftedAppellLambda n d ν (j + 1) * positionPowerDiracConstant n d (ν + j + 1) =
      ((j : ℝ) + 1) * shiftedAppellLambda n d ν j := by
  rw [shiftedAppellLambda_eq, shiftedAppellLambda_eq, Finset.prod_range_succ, Nat.factorial_succ]
  have h1 := prod_range_lambda_ne_zero hn d ν j
  have h2 := (positionPowerDiracConstant_succ_pos (Nat.pos_of_ne_zero hn) d (ν + j)).ne'
  push_cast
  field_simp

/-! ### The sequences `M^{k,ν}` -/

/-- **The sequence `M_j = λ_j CK[x^{ν+j} P]`** [Pen13, Lemma 1, p. 5], `P` of degree `d`. -/
def shiftedAppellSequence (n d ν : ℕ) (P : CliffordPolynomial n) (j : ℕ) : CKPolynomial n :=
  shiftedAppellLambda n d ν j • ckExtension (polynomialPositionPower (ν + j) P)

/-- The first term is `CK[x^ν P]`. -/
theorem shiftedAppellSequence_zero (n d ν : ℕ) (P : CliffordPolynomial n) :
    shiftedAppellSequence n d ν P 0 = ckExtension (polynomialPositionPower ν P) := by
  simp [shiftedAppellSequence]

/-- `M_j` is homogeneous of degree `d + ν + j`. -/
theorem shiftedAppellSequence_mem_homogeneous {d ν : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (j : ℕ) :
    shiftedAppellSequence n d ν P j ∈ homogeneousCKSubmodule n (d + ν + j) := by
  rw [add_assoc]
  exact Submodule.smul_of_tower_mem _ _
    (ckExtension_mem_homogeneous (polynomialPositionPower_mem_homogeneous _ hP))

/-- **[Pen13, Lemma 1], p. 5**: for `P` homogeneous monogenic of degree `d` and `n ≥ 1`,
`M_j = λ_j CK[x^{ν+j} P]` is a shifted Appell sequence. -/
theorem isShiftedAppellSequence_shiftedAppellSequence (hn : n ≠ 0) {d ν : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousCliffordSubmodule n d)
    (hmono : PolynomialMonogenic P) :
    IsShiftedAppellSequence (shiftedAppellSequence n d ν P) := by
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · rw [shiftedAppellSequence, ckDirac_real_smul, ckDirac_ckExtension, smul_zero]
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [shiftedAppellSequence, ckConjugateDirac_real_smul, smul_comm,
      (half_smul_ckConjugateDirac_ckExtension _).1, (half_smul_ckConjugateDirac_ckExtension _).2,
      show ν + (j + 1) = (ν + j) + 1 by omega,
      polynomialDirac_polynomialPositionPower_succ hP hmono, ← ckExtensionRealLinearMap_apply,
      map_neg, map_smul, ckExtensionRealLinearMap_apply, neg_neg, Nat.add_sub_cancel,
      shiftedAppellSequence, smul_smul, smul_smul, shiftedAppellLambda_succ_mul hn]
    push_cast
    rfl

/-- **The first term of `M^{k,ν}`** [Pen13, p. 5]:
`CK[x^ν P] = ∑_{j=0}^{ν} (μ_j/j!) x₀ʲ x^{ν−j} P`. -/
theorem ckExtension_polynomialPositionPower_eq_sum_shiftedAppellMu {d : ℕ}
    {P : CliffordPolynomial n} (hP : P ∈ homogeneousCliffordSubmodule n d)
    (hmono : PolynomialMonogenic P) (ν : ℕ) :
    ckExtension (polynomialPositionPower ν P) =
      ∑ j ∈ Finset.range (ν + 1), (shiftedAppellMu n d ν j / (j.factorial : ℝ)) •
        ckScalarPolynomialMul (X none ^ j)
          (ckBoundaryLift (polynomialPositionPower (ν - j) P)) := by
  rw [ckExtension_polynomialPositionPower hP hmono]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [shiftedAppellMu, prod_Icc_sub_eq_prod_range _ (by simpa [Nat.lt_succ_iff] using hj)]

/-- `∏_{i<j} κ(c − i)`, split at `a ≤ j` when `c = b + a`: the first `a` factors are
`∏_{i<a} κ(b + i + 1)`. -/
private theorem prod_range_sub_split (f : ℕ → ℝ) {a b j : ℕ} (h : a ≤ j) :
    ∏ i ∈ Finset.range j, f (b + a - i) =
      (∏ i ∈ Finset.range a, f (b + i + 1)) * ∏ i ∈ Finset.range (j - a), f (b - i) := by
  obtain ⟨t, rfl⟩ : ∃ t, j = a + t := ⟨j - a, by omega⟩
  rw [Finset.prod_range_add, Nat.add_sub_cancel_left]
  congr 1
  · rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    omega

/-- `∏_{i<j} κ(b + a − i) ∏_{i<a−j} κ(b + i + 1) = ∏_{i<a} κ(b + i + 1)` for `j ≤ a`. -/
private theorem prod_range_sub_mul (f : ℕ → ℝ) {a b j : ℕ} (h : j ≤ a) :
    (∏ i ∈ Finset.range j, f (b + a - i)) * ∏ i ∈ Finset.range (a - j), f (b + i + 1) =
      ∏ i ∈ Finset.range a, f (b + i + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + j := ⟨a - j, by omega⟩
  rw [Nat.add_sub_cancel, Finset.prod_range_add, mul_comm]
  congr 1
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  congr 1
  omega

/-- **The explicit form of `M^{k,ν}_j`** [Pen13, Lemma 1, proof, p. 5]:
`M_j = j! (∑_{i<j} λ_{j−i}/(i!(j−i)!) x₀ⁱ x^{ν+j−i} + ∑_{i=j}^{ν+j} μ_{i−j}/i! x₀ⁱ x^{ν+j−i}) P`
for `n ≥ 1`. -/
theorem shiftedAppellSequence_eq_sum (hn : n ≠ 0) {d ν : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n d) (hmono : PolynomialMonogenic P) (j : ℕ) :
    shiftedAppellSequence n d ν P j =
      (j.factorial : ℝ) •
        (∑ i ∈ Finset.range j,
            (shiftedAppellLambda n d ν (j - i) / ((i.factorial : ℝ) * ((j - i).factorial : ℝ))) •
              ckScalarPolynomialMul (X none ^ i)
                (ckBoundaryLift (polynomialPositionPower (ν + j - i) P)) +
          ∑ i ∈ Finset.Icc j (ν + j), (shiftedAppellMu n d ν (i - j) / (i.factorial : ℝ)) •
              ckScalarPolynomialMul (X none ^ i)
                (ckBoundaryLift (polynomialPositionPower (ν + j - i) P))) := by
  rw [shiftedAppellSequence, ckExtension_polynomialPositionPower hP hmono, Finset.smul_sum,
    ← Finset.sum_range_add_sum_Ico _ (show j ≤ ν + j + 1 by omega), smul_add, Finset.smul_sum,
    Finset.smul_sum, Finset.Ico_add_one_right_eq_Icc]
  have hR : ∀ t, ∏ i ∈ Finset.range t, positionPowerDiracConstant n d (ν + i + 1) ≠ 0 :=
    prod_range_lambda_ne_zero hn d ν
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [smul_smul, smul_smul, shiftedAppellLambda_eq, shiftedAppellLambda_eq]
    congr 1
    have hp := prod_range_sub_mul (positionPowerDiracConstant n d) (b := ν) (le_of_lt hi')
    have hf1 : (i.factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((j - i).factorial : ℝ) ≠ 0 := by positivity
    have h1 := hR j
    have h2 := hR (j - i)
    rw [← hp] at h1 ⊢
    have h3 := left_ne_zero_of_mul h1
    field_simp
  · refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    rw [smul_smul, smul_smul, shiftedAppellLambda_eq, shiftedAppellMu,
      prod_Icc_sub_eq_prod_range _ (show i - j ≤ ν by omega),
      prod_range_sub_split (positionPowerDiracConstant n d) hi1]
    congr 1
    have hf1 : (i.factorial : ℝ) ≠ 0 := by positivity
    have h1 := hR j
    field_simp

/-! ### The main theorem -/

/-- **[Pen13, Theorem 1], p. 3**: for `n ≥ 1`, every homogeneous monogenic polynomial `F` of degree
`k` on `ℝ^{n+1}` is the first term of a shifted Appell sequence, of homogeneous polynomials of
degree `k + j`. -/
theorem exists_isShiftedAppellSequence_of_mem_homogeneousCKSubmodule (hn : n ≠ 0) {k : ℕ}
    {F : CKPolynomial n} (hF : F ∈ homogeneousCKSubmodule n k) (hD : ckDirac F = 0) :
    ∃ M : ℕ → CKPolynomial n, IsShiftedAppellSequence M ∧ M 0 = F ∧
      ∀ j, M j ∈ homogeneousCKSubmodule n (k + j) := by
  obtain ⟨P, hPmem, hPsum⟩ := homogeneousCliffordFischer_classical_exists (Nat.pos_of_ne_zero hn)
    ⟨ckBoundaryEval F, ckBoundaryEval_mem_homogeneous hF⟩
  have hP : ∀ s ∈ Finset.range (k + 1), P s ∈ homogeneousCliffordSubmodule n (k - s) ∧
      PolynomialMonogenic (P s) := fun s hs => by
    have h := hPmem s hs
    have h2 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp h).2
    rw [polynomialDiracLinearMap_apply] at h2
    exact ⟨(Submodule.mem_inf.mp h).1, h2⟩
  refine ⟨fun j => ∑ s ∈ Finset.range (k + 1), shiftedAppellSequence n (k - s) s (P s) j,
    IsShiftedAppellSequence.sum _ fun s hs =>
      isShiftedAppellSequence_shiftedAppellSequence hn (hP s hs).1 (hP s hs).2, ?_, fun j => ?_⟩
  · simp only [shiftedAppellSequence_zero]
    rw [eq_ckExtension_ckBoundaryEval_of_ckDirac_eq_zero F hD]
    simp only at hPsum
    rw [hPsum, ← ckExtensionRealLinearMap_apply, map_sum]
    simp only [ckExtensionRealLinearMap_apply]
  · refine Submodule.sum_mem _ fun s hs => ?_
    have h := shiftedAppellSequence_mem_homogeneous (ν := s) (hP s hs).1 j
    rwa [show k - s + s + j = k + j by have := Finset.mem_range.mp hs; omega] at h

/-- **[Pen13, Abstract and p. 3]**: for `n ≥ 1`, every monogenic polynomial on `ℝ^{n+1}` is the
first term of a shifted Appell sequence. -/
theorem exists_isShiftedAppellSequence (hn : n ≠ 0) {F : CKPolynomial n} (hD : ckDirac F = 0) :
    ∃ M : ℕ → CKPolynomial n, IsShiftedAppellSequence M ∧ M 0 = F := by
  obtain ⟨N, hN⟩ := exists_sum_ckHomogeneousComponent F
  have h : ∀ d, ∃ M : ℕ → CKPolynomial n, IsShiftedAppellSequence M ∧
      M 0 = ckHomogeneousComponent d F := fun d => by
    obtain ⟨M, hM, hM0, -⟩ := exists_isShiftedAppellSequence_of_mem_homogeneousCKSubmodule hn
      (ckHomogeneousComponent_mem d F) (ckDirac_ckHomogeneousComponent_of_ckDirac_eq_zero hD d)
    exact ⟨M, hM, hM0⟩
  choose M hM hM0 using h
  refine ⟨fun j => ∑ d ∈ Finset.range (N + 1), M d j,
    IsShiftedAppellSequence.sum _ fun d _ => hM d, ?_⟩
  simp only [hM0]
  exact hN N le_rfl

/-! ### Bridges -/

/-- **For `P = 1`, `ν = 0` the sequence is the Appell sequence `Q_j` of [DDG23]**, for `n ≥ 1`. -/
theorem shiftedAppellSequence_one_eq_ckAppellPolynomial (hn : n ≠ 0) (j : ℕ) :
    shiftedAppellSequence n 0 0 (CliffordPolynomial.ofClifford 1) j = ckAppellPolynomial n j := by
  rw [ckAppellPolynomial_eq_smul_ckExtension hn, shiftedAppellSequence, shiftedAppellLambda_eq,
    appellDenominator, zero_add]
  simp only [zero_add]

/-- **For `ν = 0` the sequence is that of arXiv:1102.1833, formula (8)**:
`M_j = j!/∏_{s=0}^{j} β_d(s) CK[xʲ P]` with `β_d(0) = 1` and `β_d(s) = κ_d(s)` for `s ≥ 1`
([Pen13, Remark, p. 6]). -/
theorem shiftedAppellSequence_zero_eq (n d : ℕ) (P : CliffordPolynomial n) (j : ℕ) :
    shiftedAppellSequence n d 0 P j =
      ((j.factorial : ℝ) /
          ∏ s ∈ Finset.range (j + 1), if s = 0 then 1 else positionPowerDiracConstant n d s) •
        ckExtension (polynomialPositionPower j P) := by
  rw [shiftedAppellSequence, shiftedAppellLambda_eq, Finset.prod_range_succ', zero_add]
  simp only [add_eq_zero, one_ne_zero, and_false, ↓reduceIte, mul_one, zero_add]

end CliffordAnalysis
