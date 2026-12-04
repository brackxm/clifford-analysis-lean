/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.PolynomialFischer.Fischer

/-!
# Worked example: the harmonic Fischer decomposition of `x₀²` in two variables

The smallest nontrivial scalar Fischer decomposition is

`x₀² = ½ (x₀² - x₁²) + (x₀² + x₁²) · ½`,

with `½ (x₀² - x₁²)` harmonic of degree `2` and the constant `½` harmonic of
degree `0`.  This file exhibits the two components explicitly and then uses
`scalarHarmonicFischer_components_unique` to prove that they *are* the Fischer
components produced by `scalarHarmonicFischerComponent`.

That last step is what makes this a real example rather than a restatement of
existence: the components of a concrete polynomial are pinned down as concrete
polynomials, which the public scalar API does support.

A second example takes an already-harmonic input `x₀ x₁` and checks that the
decomposition is trivial — leading component equal to the input, everything
below it zero.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

namespace Examples

open MvPolynomial

/-- A formal partial derivative kills every numeral.  Needed because the `simp`
normal form of `pderiv i (X i ^ k)` reintroduces the exponent as a numeral, and
`Derivation.map_natCast` is stated for `Nat.cast` rather than `OfNat`.

There is no `Derivation.map_ofNat` to appeal to: mathlib's `map_ofNat` is for
`RingHomClass`, and a derivation is not a ring hom.  The `ofNat(k)` spelling is
what makes one lemma cover every literal — stating it as `OfNat.ofNat k` elaborates
to an instance that does not match the numerals appearing in goals, and `simp`
then reports the lemma as unused while leaving `(pderiv i) 4` in place. -/
@[simp]
private theorem pderiv_ofNat {n : ℕ} (i : Fin n) (k : ℕ) [k.AtLeastTwo] :
    (pderiv i) (ofNat(k) : MvPolynomial (Fin n) ℝ) = 0 := by
  have h : (ofNat(k) : MvPolynomial (Fin n) ℝ) = ((k : ℕ) : MvPolynomial (Fin n) ℝ) := by
    norm_cast
  rw [h, Derivation.map_natCast]

/-! ### `x₀²` in two variables -/

/-- The explicit harmonic Fischer data of `x₀²` in two variables:
`H₀ = ½(x₀² - x₁²)` and `H₁ = ½`. -/
def sqFischerData : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => C (1 / 2 : ℝ) * (X 0 ^ 2 - X 1 ^ 2)
  | _ + 1 => C (1 / 2 : ℝ)

/-- Defining equation of `sqFischerData` at `0`; true by `rfl`.  That this really is the
Fischer component of `x₀²` is `sqFischerData_eq_component`. -/
@[simp]
theorem sqFischerData_zero :
    sqFischerData 0 = C (1 / 2 : ℝ) * (X 0 ^ 2 - X 1 ^ 2) :=
  rfl

/-- Defining equation of `sqFischerData` at a successor; true by `rfl`. -/
@[simp]
theorem sqFischerData_succ (j : ℕ) :
    sqFischerData (j + 1) = C (1 / 2 : ℝ) :=
  rfl

/-- `H₀ = ½(x₀² - x₁²)` is homogeneous of degree `2`. -/
theorem sqFischerData_zero_isHomogeneous :
    (sqFischerData 0).IsHomogeneous 2 := by
  rw [sqFischerData_zero]
  simpa using
    (isHomogeneous_C (Fin 2) (1 / 2 : ℝ)).mul
      (((isHomogeneous_X ℝ (0 : Fin 2)).pow 2).sub
        ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2))

/-- `H₀ = ½(x₀² - x₁²)` is harmonic. -/
theorem sqFischerData_zero_harmonic : ScalarHarmonic (sqFischerData 0) := by
  rw [ScalarHarmonic, sqFischerData_zero, scalarLaplacian_apply,
    Fin.sum_univ_two]
  simp

/-- `H₁ = ½` is a harmonic constant. -/
theorem sqFischerData_one_harmonic : ScalarHarmonic (sqFischerData 1) := by
  rw [ScalarHarmonic, sqFischerData_succ, scalarLaplacian_apply]
  simp

/-- The two components satisfy the degree and harmonicity hypotheses of the
uniqueness theorem. -/
theorem sqFischerData_spec :
    ∀ j ∈ Finset.range (2 / 2 + 1),
      (sqFischerData j).IsHomogeneous (2 - 2 * j) ∧
        ScalarHarmonic (sqFischerData j) := by
  intro j hj
  rw [Finset.mem_range] at hj
  interval_cases j
  · exact ⟨sqFischerData_zero_isHomogeneous, sqFischerData_zero_harmonic⟩
  · refine ⟨?_, sqFischerData_one_harmonic⟩
    rw [sqFischerData_succ]
    simpa using isHomogeneous_C (Fin 2) (1 / 2 : ℝ)

/-- **The reconstruction, checked by hand:**
`x₀² = ½(x₀² - x₁²) + (x₀² + x₁²) · ½`. -/
theorem sq_eq_sum_sqFischerData :
    (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ) =
      ∑ j ∈ Finset.range (2 / 2 + 1),
        scalarRadiusSq 2 ^ j * sqFischerData j := by
  have hhalf :
      (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) + C (1 / 2 : ℝ) = 1 := by
    rw [← MvPolynomial.C_add]
    norm_num
  have hradius :
      scalarRadiusSq 2 = (X (0 : Fin 2) ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
    rw [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, Fin.sum_univ_two]
  rw [show (2 : ℕ) / 2 + 1 = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one, hradius, sqFischerData_zero, sqFischerData_succ]
  calc (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ)
      = ((C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) + C (1 / 2 : ℝ)) * X 0 ^ 2 := by
        rw [hhalf, one_mul]
    _ = ((X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ 0 *
            (C (1 / 2 : ℝ) * (X 0 ^ 2 - X 1 ^ 2)) +
          (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ 1 * C (1 / 2 : ℝ) :
            MvPolynomial (Fin 2) ℝ) := by ring

/-- The canonical Fischer components of `x₀²` agree with the explicit ones. -/
theorem sqFischerData_eq_component :
    ∀ j ∈ Finset.range (2 / 2 + 1),
      sqFischerData j =
        scalarHarmonicFischerComponent 2 2 j (X (0 : Fin 2) ^ 2) :=
  scalarHarmonicFischer_components_unique (by norm_num)
    (by simpa using (isHomogeneous_X ℝ (0 : Fin 2)).pow 2)
    sqFischerData_spec sq_eq_sum_sqFischerData

/-- **The degree-`2` Fischer component of `x₀²` is `½(x₀² - x₁²)`.** -/
theorem scalarHarmonicFischerComponent_sq_zero :
    scalarHarmonicFischerComponent 2 2 0 (X (0 : Fin 2) ^ 2) =
      C (1 / 2 : ℝ) * (X 0 ^ 2 - X 1 ^ 2) :=
  (sqFischerData_eq_component 0 (by norm_num)).symm

/-- **The degree-`0` Fischer component of `x₀²` is the constant `½`.** -/
theorem scalarHarmonicFischerComponent_sq_one :
    scalarHarmonicFischerComponent 2 2 1 (X (0 : Fin 2) ^ 2) =
      C (1 / 2 : ℝ) :=
  (sqFischerData_eq_component 1 (by norm_num)).symm

/-! ### An already-harmonic input

When the input is harmonic the decomposition is trivial.  That is a *general*
fact about the operator — it is the normalization property
`scalarHarmonicFischerComponent_of_harmonic` — so the only work left here is to
exhibit a concrete harmonic input and read the general theorem off at it.

Earlier revisions of this file proved the two values below directly, from an
explicit `harmonicFischerData`, under docstrings that stated the general
proposition.  Audit part 8 recorded that as finding `P15`: the general statement
existed nowhere, so a reader who believed the docstring and went looking would
not have found it.  It exists now, and these are instances of it. -/

/-- `x₀ x₁` is harmonic in two variables. -/
theorem scalarHarmonic_X_mul_X :
    ScalarHarmonic (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ) := by
  rw [ScalarHarmonic, scalarLaplacian_apply, Fin.sum_univ_two]
  simp

/-- **The Fischer components of `x₀ x₁` are `x₀ x₁` and `0`** — an instance of
`scalarHarmonicFischerComponent_of_harmonic`. -/
theorem harmonicFischerData_eq_component :
    ∀ j ∈ Finset.range (2 / 2 + 1),
      scalarHarmonicFischerComponent 2 2 j
          (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ) =
        if j = 0 then X (0 : Fin 2) * X 1 else 0 :=
  scalarHarmonicFischerComponent_of_harmonic (by norm_num)
    ((isHomogeneous_X ℝ (0 : Fin 2)).mul (isHomogeneous_X ℝ (1 : Fin 2)))
    scalarHarmonic_X_mul_X

/-- The leading Fischer component of `x₀ x₁` is `x₀ x₁` itself. -/
theorem scalarHarmonicFischerComponent_X_mul_X_zero :
    scalarHarmonicFischerComponent 2 2 0
        (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ) =
      X (0 : Fin 2) * X 1 := by
  simpa using harmonicFischerData_eq_component 0 (by norm_num)

/-- The lower Fischer component of `x₀ x₁` vanishes. -/
theorem scalarHarmonicFischerComponent_X_mul_X_one :
    scalarHarmonicFischerComponent 2 2 1
        (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℝ) = 0 := by
  simpa using harmonicFischerData_eq_component 1 (by norm_num)

/-! ### A second point in the parameter space

Every instantiation above is at `n = d = 2`, and audit part 8 recorded (`P14`)
that this file was the only place in the library where
`scalarHarmonicFischerComponent` is applied to concrete numerals at all.

A swap of the two `ℕ` arguments at a *call site* is caught by the elaborator:
`p : MvPolynomial (Fin n) ℝ` ties `n` to the first slot, so
`scalarHarmonicFischerComponent 2 3 j` applied to a polynomial in three
variables is a type error.  But that check only bites when `n ≠ d`, and until
this section no instantiation in the library had `n ≠ d`.  What was untested was
therefore the *role* of each argument inside the definition — any confusion
between the variable count and the degree in
`homogeneousHarmonicFischerComponent n d j`, or introduced by a later refactor,
would have gone unwitnessed with the two numerals equal.

`x₀ x₁` is harmonic in *three* variables too, so separating `n = 3` from `d = 2`
exercises the definition at a point where the two are distinguishable. -/

/-- `x₀ x₁` is harmonic in three variables. -/
theorem scalarHarmonic_X_mul_X_three :
    ScalarHarmonic (X (0 : Fin 3) * X 1 : MvPolynomial (Fin 3) ℝ) := by
  rw [ScalarHarmonic, scalarLaplacian_apply, Fin.sum_univ_three]
  simp

/-- The leading Fischer component of `x₀ x₁` at `n = 3`, `d = 2` — the same
polynomial as above, in one more variable.  Read with
`scalarHarmonicFischerComponent_X_mul_X_zero`, this is the library's only
instantiation with `n ≠ d`. -/
theorem scalarHarmonicFischerComponent_X_mul_X_three_zero :
    scalarHarmonicFischerComponent 3 2 0
        (X (0 : Fin 3) * X 1 : MvPolynomial (Fin 3) ℝ) =
      X (0 : Fin 3) * X 1 := by
  simpa using
    scalarHarmonicFischerComponent_of_harmonic (n := 3) (d := 2) (by norm_num)
      ((isHomogeneous_X ℝ (0 : Fin 3)).mul (isHomogeneous_X ℝ (1 : Fin 3)))
      scalarHarmonic_X_mul_X_three 0 (by norm_num)

/-! ### Degree `4`: a harmonic component of positive degree at `j > 0`

At `d = 2` the index set is `{0, 1}` and the components sit in degrees `2` and
`0`, so the only component with `j > 0` is a constant, where harmonicity is
automatic.  The first degree exercising a component that is *simultaneously*
harmonic, of positive degree, and at `j > 0` is `d = 4`: the index set is
`{0, 1, 2}` and the degrees are `4`, `2`, `0`.  The `j = 1` component below is a
genuine degree-`2` harmonic.

The input is `8 x₀⁴` rather than `x₀⁴`.  The decomposition of `x₀⁴` has
coefficients `⅛`, `½`, `⅜`; scaling by `8` clears them, which keeps every
coefficient a numeral and lets the reconstruction close by `ring`.  Scaling
costs nothing: `scalarHarmonicFischerComponent n d j` is `ℝ`-linear in its
argument, so this pins the components of `x₀⁴` up to the factor `8`. -/

/-- The explicit harmonic Fischer data of `8 x₀⁴` in two variables:
`H₀ = x₀⁴ - 6x₀²x₁² + x₁⁴`, `H₁ = 4(x₀² - x₁²)`, `H₂ = 3`. -/
def quarticFischerData : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => X 0 ^ 4 - C (6 : ℝ) * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4
  | 1 => C (4 : ℝ) * (X 0 ^ 2 - X 1 ^ 2)
  | _ + 2 => C (3 : ℝ)

/-- `H₀ = x₀⁴ - 6x₀²x₁² + x₁⁴` is homogeneous of degree `4`. -/
theorem quarticFischerData_zero_isHomogeneous :
    (quarticFischerData 0).IsHomogeneous 4 := by
  show (X (0 : Fin 2) ^ 4 - C (6 : ℝ) * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4).IsHomogeneous 4
  have hmid : ((C (6 : ℝ) * X (0 : Fin 2) ^ 2 * X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ)).IsHomogeneous 4 := by
    simpa using
      ((isHomogeneous_C (Fin 2) (6 : ℝ)).mul ((isHomogeneous_X ℝ (0 : Fin 2)).pow 2)).mul
        ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2)
  exact (((isHomogeneous_X ℝ (0 : Fin 2)).pow 4).sub hmid).add
    ((isHomogeneous_X ℝ (1 : Fin 2)).pow 4)

/-- `H₁ = 4(x₀² - x₁²)` is homogeneous of degree `2`. -/
theorem quarticFischerData_one_isHomogeneous :
    (quarticFischerData 1).IsHomogeneous 2 := by
  show (C (4 : ℝ) * (X (0 : Fin 2) ^ 2 - X 1 ^ 2)).IsHomogeneous 2
  simpa using (isHomogeneous_C (Fin 2) (4 : ℝ)).mul
    (((isHomogeneous_X ℝ (0 : Fin 2)).pow 2).sub ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2))

/-- `H₀ = x₀⁴ - 6x₀²x₁² + x₁⁴` is harmonic: `12x₀² - 12x₁²` from the first
coordinate cancels `12x₁² - 12x₀²` from the second. -/
theorem quarticFischerData_zero_harmonic : ScalarHarmonic (quarticFischerData 0) := by
  show scalarLaplacian (X (0 : Fin 2) ^ 4 - C (6 : ℝ) * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4) = 0
  rw [scalarLaplacian_apply, Fin.sum_univ_two]
  simp [map_ofNat]
  ring

/-- `H₁ = 4(x₀² - x₁²)` is harmonic. -/
theorem quarticFischerData_one_harmonic : ScalarHarmonic (quarticFischerData 1) := by
  show scalarLaplacian (C (4 : ℝ) * (X (0 : Fin 2) ^ 2 - X 1 ^ 2)) = 0
  rw [scalarLaplacian_apply, Fin.sum_univ_two]
  simp [map_ofNat]

/-- `H₂ = 3` is a harmonic constant. -/
theorem quarticFischerData_two_harmonic : ScalarHarmonic (quarticFischerData 2) := by
  show scalarLaplacian (C (3 : ℝ) : MvPolynomial (Fin 2) ℝ) = 0
  rw [scalarLaplacian_apply, Fin.sum_univ_two]
  simp

/-- The three components satisfy the degree and harmonicity hypotheses. -/
theorem quarticFischerData_spec :
    ∀ j ∈ Finset.range (4 / 2 + 1),
      (quarticFischerData j).IsHomogeneous (4 - 2 * j) ∧
        ScalarHarmonic (quarticFischerData j) := by
  intro j hj
  rw [Finset.mem_range] at hj
  interval_cases j
  · exact ⟨quarticFischerData_zero_isHomogeneous, quarticFischerData_zero_harmonic⟩
  · exact ⟨quarticFischerData_one_isHomogeneous, quarticFischerData_one_harmonic⟩
  · refine ⟨?_, quarticFischerData_two_harmonic⟩
    show (C (3 : ℝ) : MvPolynomial (Fin 2) ℝ).IsHomogeneous (4 - 2 * 2)
    simpa using isHomogeneous_C (Fin 2) (3 : ℝ)

/-- **The reconstruction, checked by hand:**
`8x₀⁴ = (x₀⁴ - 6x₀²x₁² + x₁⁴) + (x₀²+x₁²)·4(x₀²-x₁²) + (x₀²+x₁²)²·3`. -/
theorem quartic_eq_sum_quarticFischerData :
    (C (8 : ℝ) * X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℝ) =
      ∑ j ∈ Finset.range (4 / 2 + 1),
        scalarRadiusSq 2 ^ j * quarticFischerData j := by
  have hradius :
      scalarRadiusSq 2 = (X (0 : Fin 2) ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
    rw [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, Fin.sum_univ_two]
  rw [show (4 : ℕ) / 2 + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hradius]
  show (C (8 : ℝ) * X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℝ) =
    (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ 0 *
        (X 0 ^ 4 - C (6 : ℝ) * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4) +
      (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ 1 * (C (4 : ℝ) * (X 0 ^ 2 - X 1 ^ 2)) +
      (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ 2 * C (3 : ℝ)
  simp only [map_ofNat]
  ring

/-- Homogeneity of the input `8x₀⁴`. -/
theorem quarticInput_isHomogeneous :
    (C (8 : ℝ) * X (0 : Fin 2) ^ 4 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 4 := by
  simpa using (isHomogeneous_C (Fin 2) (8 : ℝ)).mul ((isHomogeneous_X ℝ (0 : Fin 2)).pow 4)

/-- The canonical Fischer components of `8x₀⁴` agree with the explicit ones. -/
theorem quarticFischerData_eq_component :
    ∀ j ∈ Finset.range (4 / 2 + 1),
      quarticFischerData j =
        scalarHarmonicFischerComponent 2 4 j (C (8 : ℝ) * X (0 : Fin 2) ^ 4) :=
  scalarHarmonicFischer_components_unique (by norm_num) quarticInput_isHomogeneous
    quarticFischerData_spec quartic_eq_sum_quarticFischerData

/-- **The degree-`2` Fischer component of `8x₀⁴` is `4(x₀² - x₁²)`** — harmonic,
of positive degree, and at `j = 1`.  This is the component shape `P14` recorded
as untested: at `d = 2` the only `j > 0` component is a constant. -/
theorem scalarHarmonicFischerComponent_quartic_one :
    scalarHarmonicFischerComponent 2 4 1 (C (8 : ℝ) * X (0 : Fin 2) ^ 4) =
      C (4 : ℝ) * (X 0 ^ 2 - X 1 ^ 2) :=
  (quarticFischerData_eq_component 1 (by norm_num)).symm

/-- The top component of `8x₀⁴` is the degree-`4` harmonic. -/
theorem scalarHarmonicFischerComponent_quartic_zero :
    scalarHarmonicFischerComponent 2 4 0 (C (8 : ℝ) * X (0 : Fin 2) ^ 4) =
      X 0 ^ 4 - C (6 : ℝ) * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 :=
  (quarticFischerData_eq_component 0 (by norm_num)).symm

/-! ### Odd degree `3`

For odd `d` the bottom component sits in degree `1`, not `0`, so the constant
that ends every even-degree decomposition never appears.  As above the input is
scaled — here by `4` — to keep every coefficient a numeral. -/

/-- The explicit harmonic Fischer data of `4x₀³`: `H₀ = x₀³ - 3x₀x₁²`,
`H₁ = 3x₀`. -/
def cubicFischerData : ℕ → MvPolynomial (Fin 2) ℝ
  | 0 => X 0 ^ 3 - C (3 : ℝ) * X 0 * X 1 ^ 2
  | _ + 1 => C (3 : ℝ) * X 0

/-- `H₀ = x₀³ - 3x₀x₁²` is homogeneous of degree `3`. -/
theorem cubicFischerData_zero_isHomogeneous :
    (cubicFischerData 0).IsHomogeneous 3 := by
  show (X (0 : Fin 2) ^ 3 - C (3 : ℝ) * X 0 * X 1 ^ 2).IsHomogeneous 3
  have hmid : ((C (3 : ℝ) * X (0 : Fin 2) * X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ)).IsHomogeneous 3 := by
    simpa using
      ((isHomogeneous_C (Fin 2) (3 : ℝ)).mul (isHomogeneous_X ℝ (0 : Fin 2))).mul
        ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2)
  exact ((isHomogeneous_X ℝ (0 : Fin 2)).pow 3).sub hmid

/-- `H₀ = x₀³ - 3x₀x₁²` is harmonic. -/
theorem cubicFischerData_zero_harmonic : ScalarHarmonic (cubicFischerData 0) := by
  show scalarLaplacian (X (0 : Fin 2) ^ 3 - C (3 : ℝ) * X 0 * X 1 ^ 2) = 0
  rw [scalarLaplacian_apply, Fin.sum_univ_two]
  simp [map_ofNat]
  ring

/-- `H₁ = 3x₀` is harmonic, and of degree `1` — not a constant. -/
theorem cubicFischerData_one_harmonic : ScalarHarmonic (cubicFischerData 1) := by
  show scalarLaplacian (C (3 : ℝ) * X (0 : Fin 2)) = 0
  rw [scalarLaplacian_apply, Fin.sum_univ_two]
  simp

/-- The two components satisfy the degree and harmonicity hypotheses. -/
theorem cubicFischerData_spec :
    ∀ j ∈ Finset.range (3 / 2 + 1),
      (cubicFischerData j).IsHomogeneous (3 - 2 * j) ∧
        ScalarHarmonic (cubicFischerData j) := by
  intro j hj
  rw [Finset.mem_range] at hj
  interval_cases j
  · exact ⟨cubicFischerData_zero_isHomogeneous, cubicFischerData_zero_harmonic⟩
  · refine ⟨?_, cubicFischerData_one_harmonic⟩
    show (C (3 : ℝ) * X (0 : Fin 2)).IsHomogeneous (3 - 2 * 1)
    simpa using (isHomogeneous_C (Fin 2) (3 : ℝ)).mul (isHomogeneous_X ℝ (0 : Fin 2))

/-- **The reconstruction:** `4x₀³ = (x₀³ - 3x₀x₁²) + (x₀²+x₁²)·3x₀`. -/
theorem cubic_eq_sum_cubicFischerData :
    (C (4 : ℝ) * X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℝ) =
      ∑ j ∈ Finset.range (3 / 2 + 1),
        scalarRadiusSq 2 ^ j * cubicFischerData j := by
  have hradius :
      scalarRadiusSq 2 = (X (0 : Fin 2) ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) := by
    rw [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, Fin.sum_univ_two]
  rw [show (3 : ℕ) / 2 + 1 = 2 from rfl, Finset.sum_range_succ, Finset.sum_range_one, hradius]
  show (C (4 : ℝ) * X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℝ) =
    (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ 0 * (X 0 ^ 3 - C (3 : ℝ) * X 0 * X 1 ^ 2) +
      (X (0 : Fin 2) ^ 2 + X 1 ^ 2) ^ 1 * (C (3 : ℝ) * X 0)
  simp only [map_ofNat]
  ring

/-- Homogeneity of the input `4x₀³`. -/
theorem cubicInput_isHomogeneous :
    (C (4 : ℝ) * X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 3 := by
  simpa using (isHomogeneous_C (Fin 2) (4 : ℝ)).mul ((isHomogeneous_X ℝ (0 : Fin 2)).pow 3)

/-- **The Fischer components of `4x₀³` at odd degree `3`.** -/
theorem cubicFischerData_eq_component :
    ∀ j ∈ Finset.range (3 / 2 + 1),
      cubicFischerData j =
        scalarHarmonicFischerComponent 2 3 j (C (4 : ℝ) * X (0 : Fin 2) ^ 3) :=
  scalarHarmonicFischer_components_unique (by norm_num) cubicInput_isHomogeneous
    cubicFischerData_spec cubic_eq_sum_cubicFischerData

/-- **The bottom Fischer component of `4x₀³` is `3x₀`** — nonzero and of degree
`1`.  At odd degree the decomposition does not end in a constant, the case no
even-degree example above reaches. -/
theorem scalarHarmonicFischerComponent_cubic_one :
    scalarHarmonicFischerComponent 2 3 1 (C (4 : ℝ) * X (0 : Fin 2) ^ 3) =
      C (3 : ℝ) * X 0 :=
  (cubicFischerData_eq_component 1 (by norm_num)).symm

end Examples

end CliffordAnalysis
