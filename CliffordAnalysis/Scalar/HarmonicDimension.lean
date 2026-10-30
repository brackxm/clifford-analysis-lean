/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HarmonicDimension
public import CliffordAnalysis.Polynomial.HomogeneousDimension
public import CliffordAnalysis.Scalar.Fischer
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Dimension of the homogeneous harmonic polynomials

This file proves the classical dimension formula for the space of degree-`k` homogeneous
harmonic real polynomials in `n` variables,

`finrank ℝ (scalarHarmonicSubmodule n k) = C(n+k-1, k) - C(n+k-3, k-2)`   (`0 < n`, `2 ≤ k`),

together with the finiteness instance and the recurrence it comes from.  It is the scalar
counterpart of `CliffordAnalysis.Polynomial.MonogenicDimension`, and it is obtained the same
way: the Fischer decomposition, read as a linear equivalence, is counted on both sides.

## Proof outline

1. The degree-`d` scalar homogeneous piece has the explicit monomial basis
   `scalarHomogeneousMonomialBasis`, so its dimension is the stars-and-bars count
   `C(n+d-1, d)` (`finrank_scalarHomogeneous_closedForm`), and `scalarHarmonicSubmodule n d`,
   being a submodule of it, is finite-dimensional (`scalarHarmonicModuleFinite`).
2. The scalar harmonic Fischer expansion `p = ∑_{j ≤ d/2} |x|^{2j} H_{d-2j}` exists
   (`exists_scalarHarmonicFischer_decomposition`) and its coefficients are unique
   (`scalarHarmonicFischer_expansion_unique`).  Packaging assembly as a linear map and reading
   those two statements as surjectivity and injectivity gives the linear equivalence
   `scalarFischerAssemblyEquiv`.
3. Counting both sides gives `dim P_d = ∑_{j ≤ d/2} dim H_{d-2j}`, whose two-step telescoping
   is `dim P_{d+2} = dim P_d + dim H_{d+2}`, hence the closed form by stars and bars.

## Degree conventions, stated because the formula is wrong without them

The closed form `C(n+k-1,k) - C(n+k-3,k-2)` holds for `2 ≤ k` and **fails at `k = 0, 1`**: at
`k = 0` it evaluates to `1 - 1 = 0` where the answer is `1` (the constants), and at `k = 1` to
`n - 1` where the answer is `n` (every linear form is harmonic).  The subtracted term only
appears once there is a degree `k-2` to subtract, so the statement below is phrased at `k+2`,
and the two degenerate degrees are separate theorems
(`finrank_scalarHarmonic_degree_zero`, `finrank_scalarHarmonic_degree_one`).

Nothing here is *spherical*: no sphere, no restriction map and no surface measure occur.  The
identification of `scalarHarmonicSubmodule n k` with the spherical harmonics of degree `k` is
`CliffordAnalysis.Spherical.Harmonics`.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-! ### Dimension of the scalar homogeneous pieces -/

/-- The real dimension of the degree-`d` scalar homogeneous space is the number of exponent
vectors of total degree `d`. -/
@[simp]
theorem finrank_scalarHomogeneous (n d : ℕ) :
    Module.finrank ℝ (ScalarHomogeneousPolynomial n d) =
      Nat.card (HomogeneousExponent n d) :=
  Module.finrank_eq_nat_card_basis (scalarHomogeneousMonomialBasis n d)

/-- Each fixed-degree scalar homogeneous space is finite-dimensional. -/
instance scalarHomogeneousModuleFinite (n d : ℕ) :
    Module.Finite ℝ (ScalarHomogeneousPolynomial n d) :=
  Module.Finite.of_basis (scalarHomogeneousMonomialBasis n d)

/-- Stars and bars: the degree-`d` scalar homogeneous space has dimension `C(n+d-1, d)`. -/
theorem finrank_scalarHomogeneous_closedForm (n d : ℕ) :
    Module.finrank ℝ (ScalarHomogeneousPolynomial n d) = (n + d - 1).choose d := by
  rw [finrank_scalarHomogeneous, natCard_homogeneousExponent]

/-! ### The harmonic pieces are finite-dimensional -/

/-- Degree-`d` homogeneous harmonic polynomials form a finite-dimensional real vector space:
they are a submodule of the degree-`d` homogeneous piece, which has an explicit finite
monomial basis. -/
instance scalarHarmonicModuleFinite (n d : ℕ) :
    Module.Finite ℝ ↥(scalarHarmonicSubmodule n d) :=
  Submodule.finiteDimensional_of_le
    (S₁ := scalarHarmonicSubmodule n d)
    (S₂ := MvPolynomial.homogeneousSubmodule (Fin n) ℝ d) inf_le_left

/-- Every real vector space is free; supplying the additive group structure explicitly saves
instance search from unfolding the `MvPolynomial` submodule.  Needed to count the Fischer
product decomposition with `Module.finrank_pi_fintype`. -/
instance scalarHarmonicModuleFree (n d : ℕ) :
    Module.Free ℝ ↥(scalarHarmonicSubmodule n d) :=
  @Module.Free.of_divisionRing ℝ ↥(scalarHarmonicSubmodule n d) Real.instDivisionRing
    (Submodule.addCommGroup _) (by infer_instance)

/-! ### The Fischer decomposition as a linear equivalence -/

/-- The squared radius is homogeneous of degree two. -/
theorem scalarRadiusSquared_isHomogeneous (n : ℕ) :
    (scalarRadiusSquared n).IsHomogeneous 2 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_X_pow i 2

/-- A harmonic coefficient of degree `d - 2j`, multiplied by `|x|^{2j}`, is homogeneous of
degree `d`. -/
theorem scalarRadiusSquared_pow_mul_mem
    {n d j : ℕ} (hj : 2 * j ≤ d) {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n (d - 2 * j)) :
    scalarRadiusSquared n ^ j * p ∈ MvPolynomial.homogeneousSubmodule (Fin n) ℝ d := by
  have hph : p.IsHomogeneous (d - 2 * j) := ((mem_scalarHarmonicSubmodule p).mp hp).1
  have hmul := (((scalarRadiusSquared_isHomogeneous n).pow j).mul hph)
  rwa [show 2 * j + (d - 2 * j) = d by omega] at hmul

/-- A tuple of harmonic Fischer coefficients: one harmonic polynomial in each degree `d - 2j`
with `2j ≤ d`. -/
abbrev ScalarHarmonicTuple (n d : ℕ) :=
  ∀ j : Fin (d / 2 + 1), ↥(scalarHarmonicSubmodule n (d - 2 * (j : ℕ)))

/-- Assembling a tuple of harmonic coefficients lands in the degree-`d` homogeneous piece. -/
theorem scalarFischerAssembly_mem {n d : ℕ} (H : ScalarHarmonicTuple n d) :
    ∑ j : Fin (d / 2 + 1), scalarRadiusSquared n ^ (j : ℕ) * (H j).1 ∈
      MvPolynomial.homogeneousSubmodule (Fin n) ℝ d := by
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj : (j : ℕ) ≤ d / 2 := Nat.lt_succ_iff.mp j.2
  exact scalarRadiusSquared_pow_mul_mem (by omega) (H j).2

/-- The scalar Fischer assembly map `(H_j) ↦ ∑_j |x|^{2j} H_j`, from tuples of harmonic
coefficients to the degree-`d` homogeneous polynomials. -/
def scalarFischerAssembly (n d : ℕ) :
    ScalarHarmonicTuple n d →ₗ[ℝ] ScalarHomogeneousPolynomial n d where
  toFun H := ⟨∑ j : Fin (d / 2 + 1), scalarRadiusSquared n ^ (j : ℕ) * (H j).1,
    scalarFischerAssembly_mem H⟩
  map_add' H K := by
    refine Subtype.ext ?_
    show ∑ j : Fin (d / 2 + 1), scalarRadiusSquared n ^ (j : ℕ) * ((H j).1 + (K j).1) =
      (∑ j : Fin (d / 2 + 1), scalarRadiusSquared n ^ (j : ℕ) * (H j).1) +
        ∑ j : Fin (d / 2 + 1), scalarRadiusSquared n ^ (j : ℕ) * (K j).1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
  map_smul' c H := by
    refine Subtype.ext ?_
    show ∑ j : Fin (d / 2 + 1), scalarRadiusSquared n ^ (j : ℕ) * (c • (H j).1) =
      c • ∑ j : Fin (d / 2 + 1), scalarRadiusSquared n ^ (j : ℕ) * (H j).1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _

/-- Value of the scalar Fischer assembly map; true by `rfl`. -/
@[simp]
theorem scalarFischerAssembly_apply {n d : ℕ} (H : ScalarHarmonicTuple n d) :
    (scalarFischerAssembly n d H).1 =
      ∑ j : Fin (d / 2 + 1), scalarRadiusSquared n ^ (j : ℕ) * (H j).1 :=
  rfl

/-- Extend a tuple of harmonic coefficients to the raw function `ℕ → MvPolynomial (Fin n) ℝ`
used by the Fischer existence and uniqueness statements. -/
private def scalarTupleExtend {n d : ℕ} (H : ScalarHarmonicTuple n d) :
    ℕ → MvPolynomial (Fin n) ℝ :=
  fun j => if h : j < d / 2 + 1 then (H ⟨j, h⟩).1 else 0

/-- The extended family still satisfies the homogeneity and harmonicity conditions the Fischer
uniqueness statement asks for, on the range where it is read. -/
private theorem scalarTupleExtend_spec
    {n d : ℕ} (H : ScalarHarmonicTuple n d) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      (scalarTupleExtend H j).IsHomogeneous (d - 2 * j) ∧
        ScalarHarmonic (scalarTupleExtend H j) := by
  intro j hj
  have h := Finset.mem_range.mp hj
  simp only [scalarTupleExtend, h, ↓reduceDIte]
  exact (mem_scalarHarmonicSubmodule _).mp (H ⟨j, h⟩).2

/-- Extending changes no value inside the range, so the two shapes of the Fischer sum agree. -/
private theorem scalarTupleExtend_sum
    {n d : ℕ} (H : ScalarHarmonicTuple n d) :
    ∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSquared n ^ j * scalarTupleExtend H j =
      ∑ j : Fin (d / 2 + 1), scalarRadiusSquared n ^ (j : ℕ) * (H j).1 := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => scalarRadiusSquared n ^ j * scalarTupleExtend H j) (d / 2 + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [scalarTupleExtend, j.2, ↓reduceDIte, Fin.eta]

/-- Scalar Fischer assembly is injective: this is uniqueness of the harmonic expansion. -/
theorem scalarFischerAssembly_injective {n d : ℕ} (hn : 0 < n) :
    Function.Injective (scalarFischerAssembly n d) := by
  intro H K hHK
  have hsum :
      (∑ j ∈ Finset.range (d / 2 + 1),
          scalarRadiusSquared n ^ j * scalarTupleExtend H j) =
        ∑ j ∈ Finset.range (d / 2 + 1),
          scalarRadiusSquared n ^ j * scalarTupleExtend K j := by
    rw [scalarTupleExtend_sum, scalarTupleExtend_sum]
    exact congrArg Subtype.val hHK
  have hcoef := scalarHarmonicFischer_expansion_unique hn
    (scalarTupleExtend_spec H) (scalarTupleExtend_spec K) hsum
  funext j
  refine Subtype.ext ?_
  have hj := hcoef (j : ℕ) (Finset.mem_range.mpr j.2)
  simpa only [scalarTupleExtend, j.2, ↓reduceDIte, Fin.eta] using hj

/-- Scalar Fischer assembly is surjective: this is existence of the harmonic expansion. -/
theorem scalarFischerAssembly_surjective {n d : ℕ} (hn : 0 < n) :
    Function.Surjective (scalarFischerAssembly n d) := by
  intro p
  obtain ⟨H, hHmem, hHsum⟩ := exists_scalarHarmonicFischer_decomposition hn
    ((MvPolynomial.mem_homogeneousSubmodule d p.1).mp p.2)
  refine ⟨fun j => ⟨H (j : ℕ),
    (mem_scalarHarmonicSubmodule _).mpr (hHmem (j : ℕ) (Finset.mem_range.mpr j.2))⟩, ?_⟩
  refine Subtype.ext ?_
  rw [scalarFischerAssembly_apply, hHsum]
  exact Fin.sum_univ_eq_sum_range
    (fun j => scalarRadiusSquared n ^ j * H j) (d / 2 + 1)

/-- **The scalar harmonic Fischer decomposition as a linear equivalence.**  In positive
dimension the degree-`d` homogeneous polynomials are linearly isomorphic to the tuples of
harmonic coefficients `(H_{d-2j})_{2j ≤ d}`, via `(H_j) ↦ ∑_j |x|^{2j} H_j`.  Existence of the
expansion is surjectivity, uniqueness is injectivity. -/
def scalarFischerAssemblyEquiv {n d : ℕ} (hn : 0 < n) :
    ScalarHarmonicTuple n d ≃ₗ[ℝ] ScalarHomogeneousPolynomial n d :=
  LinearEquiv.ofBijective (scalarFischerAssembly n d)
    ⟨scalarFischerAssembly_injective hn, scalarFischerAssembly_surjective hn⟩

/-! ### Telescoping -/

/-- Counting both sides of the Fischer equivalence: the degree-`d` homogeneous space has the
dimension of the product of the harmonic spaces in the degrees `d, d-2, d-4, …`. -/
theorem finrank_scalarHomogeneous_eq_sum_harmonic
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (ScalarHomogeneousPolynomial n d) =
      ∑ j ∈ Finset.range (d / 2 + 1),
        Module.finrank ℝ ↥(scalarHarmonicSubmodule n (d - 2 * j)) := by
  rw [← (scalarFischerAssemblyEquiv (n := n) (d := d) hn).finrank_eq,
    Module.finrank_pi_fintype ℝ]
  exact Fin.sum_univ_eq_sum_range
    (fun j => Module.finrank ℝ ↥(scalarHarmonicSubmodule n (d - 2 * j))) (d / 2 + 1)

/-- Two-step telescoping: the degree-`d+2` homogeneous space is the degree-`d` one plus the new
harmonic piece. -/
theorem finrank_scalarHomogeneous_add_two
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (ScalarHomogeneousPolynomial n (d + 2)) =
      Module.finrank ℝ (ScalarHomogeneousPolynomial n d) +
        Module.finrank ℝ ↥(scalarHarmonicSubmodule n (d + 2)) := by
  rw [finrank_scalarHomogeneous_eq_sum_harmonic hn (d + 2),
    finrank_scalarHomogeneous_eq_sum_harmonic hn d,
    show (d + 2) / 2 + 1 = (d / 2 + 1) + 1 by omega,
    Finset.sum_range_succ'
      (fun j => Module.finrank ℝ ↥(scalarHarmonicSubmodule n (d + 2 - 2 * j))) (d / 2 + 1)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show d + 2 - 2 * (j + 1) = d - 2 * j by omega]

/-- The harmonic dimension as a difference of two homogeneous dimensions. -/
theorem finrank_scalarHarmonic_eq_sub
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ ↥(scalarHarmonicSubmodule n (d + 2)) =
      Module.finrank ℝ (ScalarHomogeneousPolynomial n (d + 2)) -
        Module.finrank ℝ (ScalarHomogeneousPolynomial n d) := by
  rw [finrank_scalarHomogeneous_add_two hn d]
  omega

/-- **The classical harmonic dimension formula**, phrased at degree `d + 2` so that no
truncated subtraction occurs in the degree: the space of degree-`(d+2)` homogeneous harmonic
polynomials in `n` variables has dimension `C(n+d+1, d+2) - C(n+d-1, d)`. -/
theorem finrank_scalarHarmonic_closedForm
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ ↥(scalarHarmonicSubmodule n (d + 2)) =
      (n + d + 1).choose (d + 2) - (n + d - 1).choose d := by
  rw [finrank_scalarHarmonic_eq_sub hn d, finrank_scalarHomogeneous_closedForm,
    finrank_scalarHomogeneous_closedForm, show n + (d + 2) - 1 = n + d + 1 by omega]

/-- The same formula in the classical indexing `dim H_k = C(n+k-1,k) - C(n+k-3,k-2)`, valid for
`2 ≤ k`.  It is **false** at `k = 0` and `k = 1`; see the module docstring and the two
degenerate-degree theorems below. -/
theorem finrank_scalarHarmonic_closedForm_of_two_le
    {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    Module.finrank ℝ ↥(scalarHarmonicSubmodule n k) =
      (n + k - 1).choose k - (n + k - 3).choose (k - 2) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  rw [finrank_scalarHarmonic_closedForm hn d, show n + (d + 2) - 1 = n + d + 1 by omega,
    show n + (d + 2) - 3 = n + d - 1 by omega, show d + 2 - 2 = d by omega]

/-! ### The degenerate degrees, and low-degree checks -/

/-- Degree `0`: the constants, all harmonic. -/
theorem finrank_scalarHarmonic_degree_zero {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ ↥(scalarHarmonicSubmodule n 0) = 1 := by
  have h := finrank_scalarHomogeneous_eq_sum_harmonic hn 0
  rw [finrank_scalarHomogeneous_closedForm] at h
  simpa using h.symm

/-- Degree `1`: every linear form is harmonic, so the dimension is `n`. -/
theorem finrank_scalarHarmonic_degree_one {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ ↥(scalarHarmonicSubmodule n 1) = n := by
  have h := finrank_scalarHomogeneous_eq_sum_harmonic hn 1
  rw [finrank_scalarHomogeneous_closedForm] at h
  simpa using h.symm

/-- **In one variable there are no harmonics of degree `k ≥ 2`**: the closed form evaluates to
`C(k, k) − C(k − 2, k − 2) = 0`.  So the hypothesis `1 < n` of `scalarHarmonicSubmodule_ne_bot`
is necessary, as `Scalar/Fischer.lean` remarks. -/
theorem scalarHarmonicSubmodule_one_eq_bot {k : ℕ} (hk : 2 ≤ k) :
    scalarHarmonicSubmodule 1 k = ⊥ := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  have h := finrank_scalarHarmonic_closedForm (n := 1) (by norm_num) d
  rw [show 1 + d + 1 = d + 2 by omega, show 1 + d - 1 = d by omega, Nat.choose_self,
    Nat.choose_self] at h
  exact Submodule.finrank_eq_zero.1 h

/-- **In zero variables there are no harmonics of positive degree**: every polynomial is a
constant, homogeneous of degree `0` only. -/
theorem scalarHarmonicSubmodule_zero_eq_bot {k : ℕ} (hk : 1 ≤ k) :
    scalarHarmonicSubmodule 0 k = ⊥ := by
  rw [eq_bot_iff]
  intro p hp
  rw [mem_scalarHarmonicSubmodule] at hp
  rw [Submodule.mem_bot]
  by_contra hne
  have h0 : p.IsHomogeneous 0 := by
    rw [MvPolynomial.eq_C_of_isEmpty p]
    exact MvPolynomial.isHomogeneous_C _ _
  have := hp.1.inj_right h0 hne
  omega

/-- Three variables, degree two: the five real spherical harmonics of degree two. -/
theorem finrank_scalarHarmonic_three_two :
    Module.finrank ℝ ↥(scalarHarmonicSubmodule 3 2) = 5 := by
  rw [finrank_scalarHarmonic_closedForm (by norm_num) 0]
  decide

/-- Three variables, degree three: `2k+1 = 7`. -/
theorem finrank_scalarHarmonic_three_three :
    Module.finrank ℝ ↥(scalarHarmonicSubmodule 3 3) = 7 := by
  rw [finrank_scalarHarmonic_closedForm (by norm_num) 1]
  decide

/-- Two variables: every degree `k ≥ 1` contributes exactly the two harmonics
`Re (x₁ + i x₂)^k` and `Im (x₁ + i x₂)^k`. -/
theorem finrank_scalarHarmonic_two_dim (d : ℕ) :
    Module.finrank ℝ ↥(scalarHarmonicSubmodule 2 (d + 2)) = 2 := by
  rw [finrank_scalarHarmonic_closedForm (by norm_num) d,
    show 2 + d + 1 = d + 2 + 1 by omega, show 2 + d - 1 = d + 1 by omega,
    Nat.choose_succ_self_right, Nat.choose_succ_self_right]
  omega

/-! ### Comparison with the Clifford-valued count

The Clifford coefficients are inert for the Laplacian, so the Clifford-valued harmonic space
should be `2 ^ n` copies of the scalar one.  Both closed forms are known, so this is arithmetic
rather than a new decomposition — but it is the statement a reader will want, and having it
proved stops the two formulas from drifting apart. -/

/-- The Clifford-valued harmonic dimension is `2 ^ n` times the scalar one. -/
theorem finrank_homogeneousHarmonic_eq_two_pow_mul_scalar
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d + 2)) =
      2 ^ n * Module.finrank ℝ ↥(scalarHarmonicSubmodule n (d + 2)) := by
  rw [finrank_homogeneousHarmonic_closedForm hn d, finrank_scalarHarmonic_closedForm hn d]

end CliffordAnalysis
