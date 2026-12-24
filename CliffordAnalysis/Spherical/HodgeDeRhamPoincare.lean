/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRham
public import CliffordAnalysis.CK.HomogeneousHarmonicPotential

/-!
# The Poincaré lemmas for multivector-valued homogeneous polynomials

[Del10, §3, pp. 153–156], in `ℝ^m` with values in `Cl_{0,m}`.  `P^s_k` is the space of
`Cl^s_m`-valued polynomials homogeneous of degree `k` (`gradePolynomials m s` inside
`homogeneousCliffordSubmodule m k`), `∂^+ = ∑ eᵢ ∧ ∂ᵢ` and `∂^− = ∑ eᵢ · ∂ᵢ` are `diracOuterOn univ`
and `diracInnerOn univ`, and `[P]_s` is `polyGradeProj m s` (the grade projection on the
coefficients).

* `polyGradeProj_diracOuterOn`, `polyGradeProj_diracInnerOn` — `[∂^+P]_{s+1} = ∂^+[P]_s`,
  `[∂^−P]_s = ∂^−[P]_{s+1}`; `[∂P]_s = ∂^+[P]_{s−1} + ∂^−[P]_{s+1}`
  (`polyGradeProj_polynomialDirac`);
* `diracOuterOn_mul_self`, `diracInnerOn_mul_self` — `(∂^+)² = 0`, `(∂^−)² = 0`, and
  `diracOuter_mul_diracInner_add` — `∂^+∂^− + ∂^−∂^+ = −Δ`;
* `diracOuter_positionInner_add`, `diracInner_positionOuter_add` — the homotopy formulas
  `∂^+(x · P) + x · ∂^+P = −(k + s)P` and `∂^−(x ∧ P) + x ∧ ∂^−P = −(k + m − s)P` on `P^s_k`, the
  Clifford form of `(E⌋d + dE⌋)ω = (k + r)ω` [Del10, (3.1)];
* `diracOuterOn_eq_zero_iff_exists` — **Lemma 3.1** (the Poincaré lemma): for `s ≥ 1`, `∂^+P = 0`
  iff `P = ∂^+Q` for some `Q ∈ P^{s−1}_{k+1}`, and `diracInnerOn_eq_zero_iff_exists` — **Lemma 3.2**
  (the dual Poincaré lemma): for `s < m`, `∂^−P = 0` iff `P = ∂^−Q` for some `Q ∈ P^{s+1}_{k+1}`;
  the primitives are `Q = −(k + s)⁻¹ x · P` and `−(k + m − s)⁻¹ x ∧ P`;
* `exists_polynomialLaplacian_eq_of_mem_grade` — `Δ : P^s_{k+2} → P^s_k` is onto, `m ≥ 1`;
* `exists_diracOuter_diracInner_eq`, `exists_diracInner_diracOuter_eq` — **Lemma 3.4**: `∂^+∂^−`
  maps `ker^s_{k+2} ∂^+` onto `ker^s_k ∂^+`, and `∂^−∂^+` maps `ker^s_{k+2} ∂^−` onto `ker^s_k ∂^−`;
* `exists_diracInner_eq_zero_diracOuter_eq`, `exists_diracOuter_eq_zero_diracInner_eq` —
  **Lemma 3.3**, the refined Poincaré lemmas: the primitive may be taken in `ker ∂^−`, resp.
  `ker ∂^+`;
* `exists_harmonic_diracOuter_eq` — for `s ≥ 2` a harmonic `P ∈ ker^s_k ∂^+` is `∂^+` of a harmonic
  element of `P^{s−1}_{k+1}`, the step of [Del10, §4.1, (4.8)].

## The argument

The homotopy formulas are the anticommutator identity `sum_mul_sum_anticomm` of
`Spherical/HodgeDeRham.lean` with `eᵢ ∧ eⱼ · + eⱼ · eᵢ ∧ = −δᵢⱼ`, the Euler identity `E P = kP`, and
`∑ᵢ eᵢ ∧ eᵢ · = −s`, `∑ᵢ eᵢ · eᵢ ∧ = −(m − s)` on `s`-vectors.  Lemma 3.4 is the source's argument:
for `P ∈ ker^s_k ∂^+`, `P = ∂^+Q` (Lemma 3.1), `Q = −ΔR` (`Δ` onto), and `P' = ∂^+R` has
`∂^+P' = 0` and `∂^+∂^−P' = −ΔP' = ∂^+(−ΔR) = P`; Lemma 3.3 takes `∂^−P'`.  The source derives
Lemma 3.2 from Lemma 3.1 through the pseudoscalar; here it has its own homotopy formula.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ### Grade parts of polynomials -/

/-- `P ↦ [P]_s`, the `s`-vector part of the Clifford coefficients. -/
def polyGradeProj (m s : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  polyCoeffMap (gradeProj m s)

theorem polyGradeProj_mem (s : ℕ) (P : CliffordPolynomial m) :
    polyGradeProj m s P ∈ gradePolynomials m s := by
  rw [gradePolynomials, mem_coordFilterPolynomials, ← gradeProj_eq_cliffordCoordFilter,
    polyGradeProj]
  have h : gradeProj m s * gradeProj m s = gradeProj m s :=
    LinearMap.ext fun a => by rw [mul_apply_eq_comp]; exact gradeProj_of_mem (gradeProj_mem s a)
  rw [← mul_apply_eq_comp, polyCoeffMap_mul, h]

theorem polyGradeProj_of_mem {s : ℕ} {P : CliffordPolynomial m} (hP : P ∈ gradePolynomials m s) :
    polyGradeProj m s P = P := by
  rwa [gradePolynomials, mem_coordFilterPolynomials, ← gradeProj_eq_cliffordCoordFilter] at hP

theorem polyGradeProj_of_mem_of_ne {s t : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m t) (h : t ≠ s) : polyGradeProj m s P = 0 :=
  polyCoeffMap_eq_zero_of_disjoint (p := fun A : Finset (Fin m) => A.card = t)
    (q := fun A : Finset (Fin m) => A.card = s) (fun _ h1 h2 => h (h1.symm.trans h2)) hP

private theorem mem_gradePolynomials_iff_polyGradeProj {s : ℕ} {P : CliffordPolynomial m} :
    P ∈ gradePolynomials m s ↔ polyGradeProj m s P = P := by
  rw [gradePolynomials, mem_coordFilterPolynomials, ← gradeProj_eq_cliffordCoordFilter]
  rfl

/-- `P = ∑_{s ≤ m} [P]_s`. -/
theorem sum_polyGradeProj (P : CliffordPolynomial m) :
    ∑ s ∈ range (m + 1), polyGradeProj m s P = P := by
  have h : ∑ s ∈ range (m + 1), polyGradeProj m s =
      polyCoeffMap (∑ s ∈ range (m + 1), gradeProj m s) := by
    simp only [polyGradeProj, polyCoeffMap_sum]
  have h1 : ∑ s ∈ range (m + 1), gradeProj m s = 1 :=
    LinearMap.ext fun a => by rw [LinearMap.sum_apply]; exact sum_gradeProj a
  rw [← LinearMap.sum_apply, h, h1, polyCoeffMap_one]
  rfl

theorem polyGradeProj_polyPartial (s : ℕ) (i : Fin m) (P : CliffordPolynomial m) :
    polyGradeProj m s (polyPartial i P) = polyPartial i (polyGradeProj m s P) := by
  rw [polyGradeProj, ← mul_apply_eq_comp, polyCoeffMap_mul_polyPartial]
  rfl

theorem polyGradeProj_mem_homogeneous (s : ℕ) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    polyGradeProj m s P ∈ homogeneousCliffordSubmodule m k :=
  polyCoeffMap_mem_homogeneous _ hP

/-- A coefficient map commutes with the Laplacian. -/
theorem polyCoeffMap_polynomialLaplacian
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) (P : CliffordPolynomial m) :
    polyCoeffMap L (polynomialLaplacian P) = polynomialLaplacian (polyCoeffMap L P) := by
  rw [polynomialLaplacian_eq_sum, polynomialLaplacian_eq_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change polyCoeffMap L (polyPartial i (polyPartial i P)) = polyPartial i (polyPartial i _)
  rw [← mul_apply_eq_comp, polyCoeffMap_mul_polyPartial, mul_apply_eq_comp,
    ← mul_apply_eq_comp (polyCoeffMap L), polyCoeffMap_mul_polyPartial]
  rfl

theorem polyGradeProj_polynomialLaplacian (s : ℕ) (P : CliffordPolynomial m) :
    polyGradeProj m s (polynomialLaplacian P) = polynomialLaplacian (polyGradeProj m s P) :=
  polyCoeffMap_polynomialLaplacian _ P

/-- `[u ∧ a]_{s+1} = u ∧ [a]_s`. -/
private theorem gradeProj_succ_comp_vectorOuterL (s : ℕ) (u : Fin m → ℝ) :
    gradeProj m (s + 1) ∘ₗ vectorOuterL u = vectorOuterL u ∘ₗ gradeProj m s := by
  apply (euclideanCliffordBasis m).ext
  intro B
  have hB := euclideanCliffordMonomial_mem_euclideanGrade (n := m) B
  simp only [LinearMap.comp_apply, euclideanCliffordBasis_eq_monomial]
  by_cases h : B.card = s
  · subst h
    rw [gradeProj_of_mem hB]
    exact gradeProj_of_mem (vectorOuter_mem_euclideanGrade u hB)
  · rw [gradeProj_of_mem_of_ne hB h, map_zero]
    exact gradeProj_of_mem_of_ne (vectorOuter_mem_euclideanGrade u hB) (by omega)

/-- `[u ∧ a]_0 = 0`. -/
private theorem gradeProj_zero_comp_vectorOuterL (u : Fin m → ℝ) :
    gradeProj m 0 ∘ₗ vectorOuterL u = 0 := by
  apply (euclideanCliffordBasis m).ext
  intro B
  have hB := euclideanCliffordMonomial_mem_euclideanGrade (n := m) B
  simp only [LinearMap.comp_apply, euclideanCliffordBasis_eq_monomial, LinearMap.zero_apply]
  exact gradeProj_of_mem_of_ne (vectorOuter_mem_euclideanGrade u hB) (by omega)

private theorem vectorInner_one (u : Fin m → ℝ) :
    vectorInner u (euclideanCliffordMonomial m ∅) = 0 := by
  rw [vectorInner_eq_sum]
  exact sum_eq_zero fun i _ => by rw [vectorInner_gen_monomial]; simp

/-- `[u · a]_s = u · [a]_{s+1}`. -/
private theorem gradeProj_comp_vectorInnerL (s : ℕ) (u : Fin m → ℝ) :
    gradeProj m s ∘ₗ vectorInnerL u = vectorInnerL u ∘ₗ gradeProj m (s + 1) := by
  apply (euclideanCliffordBasis m).ext
  intro B
  have hB := euclideanCliffordMonomial_mem_euclideanGrade (n := m) B
  simp only [LinearMap.comp_apply, euclideanCliffordBasis_eq_monomial]
  by_cases h : B.card = s + 1
  · have hB' : euclideanCliffordMonomial m B ∈ euclideanGrade m (s + 1) := h ▸ hB
    rw [gradeProj_of_mem hB']
    have := vectorInner_mem_euclideanGrade u hB'
    rw [Nat.add_sub_cancel] at this
    exact gradeProj_of_mem this
  · rw [gradeProj_of_mem_of_ne hB h, map_zero]
    rcases Nat.eq_zero_or_pos B.card with h0 | h0
    · rw [Finset.card_eq_zero.mp h0]
      change gradeProj m s (vectorInner u _) = 0
      rw [vectorInner_one, map_zero]
    · exact gradeProj_of_mem_of_ne (vectorInner_mem_euclideanGrade u hB) (by omega)

private theorem polyGradeProj_succ_coeffOuter (s : ℕ) (i : Fin m) :
    polyGradeProj m (s + 1) * coeffOuter i = coeffOuter i * polyGradeProj m s := by
  rw [polyGradeProj, polyGradeProj, coeffOuter, polyCoeffMap_mul, polyCoeffMap_mul]
  exact congrArg _ (gradeProj_succ_comp_vectorOuterL s _)

private theorem polyGradeProj_zero_coeffOuter (i : Fin m) :
    polyGradeProj m 0 * coeffOuter i = 0 := by
  rw [polyGradeProj, coeffOuter, polyCoeffMap_mul, Module.End.mul_eq_comp,
    gradeProj_zero_comp_vectorOuterL, polyCoeffMap_zero]

private theorem polyGradeProj_coeffInner (s : ℕ) (i : Fin m) :
    polyGradeProj m s * coeffInner i = coeffInner i * polyGradeProj m (s + 1) := by
  rw [polyGradeProj, polyGradeProj, coeffInner, polyCoeffMap_mul, polyCoeffMap_mul]
  exact congrArg _ (gradeProj_comp_vectorInnerL s _)

/-- `[∂_S ∧ P]_{s+1} = ∂_S ∧ [P]_s`. -/
theorem polyGradeProj_diracOuterOn (s : ℕ) (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    polyGradeProj m (s + 1) (diracOuterOn S P) = diracOuterOn S (polyGradeProj m s P) := by
  simp only [diracOuterOn, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_apply_eq_comp, ← mul_assoc, polyGradeProj_succ_coeffOuter, mul_assoc,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, polyGradeProj_polyPartial]

/-- `[∂_S ∧ P]_0 = 0`. -/
private theorem polyGradeProj_zero_diracOuterOn (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    polyGradeProj m 0 (diracOuterOn S P) = 0 := by
  simp only [diracOuterOn, LinearMap.sum_apply, map_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [← mul_apply_eq_comp, ← mul_assoc, polyGradeProj_zero_coeffOuter, zero_mul,
    LinearMap.zero_apply]

/-- `[∂_S • P]_s = ∂_S • [P]_{s+1}`. -/
theorem polyGradeProj_diracInnerOn (s : ℕ) (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    polyGradeProj m s (diracInnerOn S P) = diracInnerOn S (polyGradeProj m (s + 1) P) := by
  simp only [diracInnerOn, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_apply_eq_comp, ← mul_assoc, polyGradeProj_coeffInner, mul_assoc,
    mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, polyGradeProj_polyPartial]

/-- **`[∂_S P]_{s+1} = ∂_S ∧ [P]_s + ∂_S • [P]_{s+2}`**. -/
theorem polyGradeProj_succ_diracOn (s : ℕ) (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    polyGradeProj m (s + 1) (diracOn S P) =
      diracOuterOn S (polyGradeProj m s P) + diracInnerOn S (polyGradeProj m (s + 2) P) := by
  rw [← diracOuterOn_add_diracInnerOn, LinearMap.add_apply, map_add, polyGradeProj_diracOuterOn,
    polyGradeProj_diracInnerOn]

/-- **`[∂_S P]_0 = ∂_S • [P]_1`**. -/
theorem polyGradeProj_zero_diracOn (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    polyGradeProj m 0 (diracOn S P) = diracInnerOn S (polyGradeProj m 1 P) := by
  rw [← diracOuterOn_add_diracInnerOn, LinearMap.add_apply, map_add,
    polyGradeProj_zero_diracOuterOn, polyGradeProj_diracInnerOn, zero_add]

/-! ### Degrees and grades of the operators -/

theorem diracOuterOn_mem_homogeneous (S : Finset (Fin m)) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    diracOuterOn S P ∈ homogeneousCliffordSubmodule m (k - 1) := by
  rw [diracOuterOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    polyCoeffMap_mem_homogeneous _ (polynomialPartialDerivative_mem_homogeneous i hP)

theorem diracInnerOn_mem_homogeneous (S : Finset (Fin m)) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    diracInnerOn S P ∈ homogeneousCliffordSubmodule m (k - 1) := by
  rw [diracInnerOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    polyCoeffMap_mem_homogeneous _ (polynomialPartialDerivative_mem_homogeneous i hP)

theorem positionInnerOn_mem_homogeneous (S : Finset (Fin m)) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    positionInnerOn S P ∈ homogeneousCliffordSubmodule m (k + 1) := by
  rw [positionInnerOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    polynomialCoordinateMultiplication_mem_homogeneous i (polyCoeffMap_mem_homogeneous _ hP)

theorem positionOuterOn_mem_homogeneous (S : Finset (Fin m)) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) :
    positionOuterOn S P ∈ homogeneousCliffordSubmodule m (k + 1) := by
  rw [positionOuterOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    polynomialCoordinateMultiplication_mem_homogeneous i (polyCoeffMap_mem_homogeneous _ hP)

theorem positionInnerOn_mem_gradePolynomials (S : Finset (Fin m)) {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : positionInnerOn S P ∈ gradePolynomials m (s - 1) := by
  rw [positionInnerOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    polyCoordMul_mem_coordFilterPolynomials i (coeffInner_mem_gradePolynomials i hP)

theorem positionOuterOn_mem_gradePolynomials (S : Finset (Fin m)) {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : positionOuterOn S P ∈ gradePolynomials m (s + 1) := by
  rw [positionOuterOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ =>
    polyCoordMul_mem_coordFilterPolynomials i (coeffOuter_mem_gradePolynomials i hP)

theorem polynomialLaplacian_mem_gradePolynomials {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) : polynomialLaplacian P ∈ gradePolynomials m s := by
  rw [mem_gradePolynomials_iff_polyGradeProj] at hP ⊢
  rw [polyGradeProj_polynomialLaplacian, hP]

/-! ### `(∂^±)² = 0` and `∂^+∂^− + ∂^−∂^+ = −Δ` -/

/-- `(∑ Aᵢ Dᵢ)² = 0` for anticommuting `Aᵢ` and commuting `Dᵢ` that commute with the `Aⱼ`. -/
private theorem sum_mul_mul_self_eq_zero_of_anticomm {R ι : Type*} [Ring R] [Algebra ℝ R]
    (S : Finset ι)
    (A D : ι → R) (hDA : ∀ i j, D i * A j = A j * D i) (hDD : ∀ i j, D i * D j = D j * D i)
    (hAA : ∀ i j, A i * A j = -(A j * A i)) :
    (∑ i ∈ S, A i * D i) * (∑ i ∈ S, A i * D i) = 0 := by
  have key : ∀ i j, A i * D i * (A j * D j) = A i * A j * (D i * D j) := fun i j => by
    rw [mul_assoc, ← mul_assoc (D i), hDA, mul_assoc, ← mul_assoc]
  rw [sum_mul_sum]
  simp_rw [key]
  set T := ∑ i ∈ S, ∑ j ∈ S, A i * A j * (D i * D j)
  have hT : T = -T := by
    conv_lhs => rw [show T = ∑ j ∈ S, ∑ i ∈ S, A i * A j * (D i * D j) from sum_comm]
    simp only [T, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hAA, hDD, neg_mul]
  have h2 : (2 : ℝ) • T = 0 := by rw [two_smul]; nth_rewrite 2 [hT]; exact add_neg_cancel T
  calc T = (2⁻¹ : ℝ) • ((2 : ℝ) • T) := by rw [smul_smul]; norm_num
    _ = 0 := by rw [h2, smul_zero]

/-- **`(∂_S ∧)² = 0`**. -/
theorem diracOuterOn_mul_self (S : Finset (Fin m)) : diracOuterOn S * diracOuterOn S = 0 :=
  sum_mul_mul_self_eq_zero_of_anticomm S coeffOuter polyPartial
    (fun i _ => (polyCoeffMap_mul_polyPartial _ i).symm)
    (fun i j => LinearMap.ext fun P => polynomialPartialDerivative_comm_apply i j P)
    (fun i j => by rw [coeffOuter_mul_coeffOuter]; simp)

/-- **`(∂_S •)² = 0`**. -/
theorem diracInnerOn_mul_self (S : Finset (Fin m)) : diracInnerOn S * diracInnerOn S = 0 :=
  sum_mul_mul_self_eq_zero_of_anticomm S coeffInner polyPartial
    (fun i _ => (polyCoeffMap_mul_polyPartial _ i).symm)
    (fun i j => LinearMap.ext fun P => polynomialPartialDerivative_comm_apply i j P)
    (fun i j => by rw [coeffInner_mul_coeffInner]; simp)

theorem diracOuterOn_diracOuterOn (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    diracOuterOn S (diracOuterOn S P) = 0 := by
  rw [← mul_apply_eq_comp, diracOuterOn_mul_self, LinearMap.zero_apply]

theorem diracInnerOn_diracInnerOn (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    diracInnerOn S (diracInnerOn S P) = 0 := by
  rw [← mul_apply_eq_comp, diracInnerOn_mul_self, LinearMap.zero_apply]

/-- **`∂^+∂^− + ∂^−∂^+ = −Δ`**. -/
theorem diracOuter_diracInner_add (P : CliffordPolynomial m) :
    diracOuterOn univ (diracInnerOn univ P) + diracInnerOn univ (diracOuterOn univ P) =
      -polynomialLaplacian P := by
  rw [← polynomialDirac_sq, ← diracOn_univ, ← diracOn_univ, ← diracOuterOn_add_diracInnerOn]
  simp only [LinearMap.add_apply, map_add, diracOuterOn_diracOuterOn, diracInnerOn_diracInnerOn]
  abel

/-- Partial derivatives commute with `∂_S ∧`, `∂_S •` and the Laplacian. -/
theorem polyPartial_diracOuterOn (i : Fin m) (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    polyPartial i (diracOuterOn S P) = diracOuterOn S (polyPartial i P) := by
  simp only [diracOuterOn, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_apply_eq_comp]
  rw [coeffOuter, ← mul_apply_eq_comp (polyPartial i), ← polyCoeffMap_mul_polyPartial,
    mul_apply_eq_comp]
  exact congrArg _ (polynomialPartialDerivative_comm_apply i j P)

theorem polyPartial_diracInnerOn (i : Fin m) (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    polyPartial i (diracInnerOn S P) = diracInnerOn S (polyPartial i P) := by
  simp only [diracInnerOn, LinearMap.sum_apply, map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_apply_eq_comp]
  rw [coeffInner, ← mul_apply_eq_comp (polyPartial i), ← polyCoeffMap_mul_polyPartial,
    mul_apply_eq_comp]
  exact congrArg _ (polynomialPartialDerivative_comm_apply i j P)

theorem polynomialLaplacian_diracOuterOn (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    polynomialLaplacian (diracOuterOn S P) = diracOuterOn S (polynomialLaplacian P) := by
  rw [polynomialLaplacian_eq_sum, polynomialLaplacian_eq_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change polyPartial i (polyPartial i _) = _
  rw [polyPartial_diracOuterOn, polyPartial_diracOuterOn]
  rfl

theorem polynomialLaplacian_diracInnerOn (S : Finset (Fin m)) (P : CliffordPolynomial m) :
    polynomialLaplacian (diracInnerOn S P) = diracInnerOn S (polynomialLaplacian P) := by
  rw [polynomialLaplacian_eq_sum, polynomialLaplacian_eq_sum, map_sum]
  refine sum_congr rfl fun i _ => ?_
  change polyPartial i (polyPartial i _) = _
  rw [polyPartial_diracInnerOn, polyPartial_diracInnerOn]
  rfl

/-! ### The homotopy formulas -/

/-- `∑ᵢ eᵢ ∧ eᵢ · = −s` on `Cl^s_m`-valued polynomials. -/
theorem sum_coeffOuter_mul_coeffInner_of_mem_grade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) :
    (∑ i, coeffOuter i * coeffInner i) P = (-(s : ℝ)) • P := by
  have hL : (∑ i, vectorOuterL (standardBasisVector i) * vectorInnerL (standardBasisVector i)) *
      gradeProj m s = (-(s : ℝ)) • gradeProj m s := by
    apply (euclideanCliffordBasis m).ext
    intro B
    have hB := euclideanCliffordMonomial_mem_euclideanGrade (n := m) B
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, euclideanCliffordBasis_eq_monomial]
    by_cases h : B.card = s
    · rw [gradeProj_of_mem (h ▸ hB)]
      simp only [LinearMap.sum_apply, mul_apply_eq_comp, vectorInnerL, vectorOuterL,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_vectorOuter_vectorInner_monomial (subset_univ B), h]
    · rw [gradeProj_of_mem_of_ne hB h, map_zero, smul_zero]
  rw [mem_gradePolynomials_iff_polyGradeProj, polyGradeProj] at hP
  rw [show (∑ i, coeffOuter i * coeffInner i) = polyCoeffMap (∑ i,
      vectorOuterL (standardBasisVector i) * vectorInnerL (standardBasisVector i)) by
    simp only [coeffInner, coeffOuter, polyCoeffMap_mul, polyCoeffMap_sum]]
  conv_lhs => rw [← hP]
  rw [← mul_apply_eq_comp, polyCoeffMap_mul, hL, polyCoeffMap_smul, LinearMap.smul_apply, hP]

/-- `∑ᵢ eᵢ · eᵢ ∧ = −(m − s)` on `Cl^s_m`-valued polynomials. -/
private theorem sum_coeffInner_mul_coeffOuter_of_mem_grade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) :
    (∑ i, coeffInner i * coeffOuter i) P = (-((m : ℝ) - s)) • P := by
  have hL : (∑ i, vectorInnerL (standardBasisVector i) * vectorOuterL (standardBasisVector i)) *
      gradeProj m s = (-((m : ℝ) - s)) • gradeProj m s := by
    apply (euclideanCliffordBasis m).ext
    intro B
    have hB := euclideanCliffordMonomial_mem_euclideanGrade (n := m) B
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, euclideanCliffordBasis_eq_monomial]
    by_cases h : B.card = s
    · rw [gradeProj_of_mem (h ▸ hB)]
      simp only [LinearMap.sum_apply, mul_apply_eq_comp, vectorInnerL, vectorOuterL,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [sum_vectorInner_vectorOuter_monomial (subset_univ B), h, card_univ, Fintype.card_fin]
    · rw [gradeProj_of_mem_of_ne hB h, map_zero, smul_zero]
  rw [mem_gradePolynomials_iff_polyGradeProj, polyGradeProj] at hP
  rw [show (∑ i, coeffInner i * coeffOuter i) = polyCoeffMap (∑ i,
      vectorInnerL (standardBasisVector i) * vectorOuterL (standardBasisVector i)) by
    simp only [coeffInner, coeffOuter, polyCoeffMap_mul, polyCoeffMap_sum]]
  conv_lhs => rw [← hP]
  rw [← mul_apply_eq_comp, polyCoeffMap_mul, hL, polyCoeffMap_smul, LinearMap.smul_apply, hP]

private theorem polynomialLaplacian_neg' (P : CliffordPolynomial m) :
    polynomialLaplacian (-P) = -polynomialLaplacian P := by
  simp only [← polynomialLaplacianLinearMap_apply, map_neg]

private theorem polynomialLaplacian_sub' (P Q : CliffordPolynomial m) :
    polynomialLaplacian (P - Q) = polynomialLaplacian P - polynomialLaplacian Q := by
  simp only [← polynomialLaplacianLinearMap_apply, map_sub]

theorem eulerOn_univ_of_mem_homogeneous {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousCliffordSubmodule m k) : eulerOn univ P = (k : ℝ) • P := by
  have h := polynomialEuler_eq_nsmul_of_mem_homogeneous hP
  rw [polynomialEuler_eq_sum] at h
  rw [eulerOn, LinearMap.sum_apply, Nat.cast_smul_eq_nsmul, ← h]
  rfl

/-- **The homotopy formula** `∂^+(x · P) + x · ∂^+P = −(k + s)P` on `P^s_k`. -/
theorem diracOuter_positionInner_add {s k : ℕ} {P : CliffordPolynomial m}
    (hs : P ∈ gradePolynomials m s) (hk : P ∈ homogeneousCliffordSubmodule m k) :
    diracOuterOn univ (positionInnerOn univ P) + positionInnerOn univ (diracOuterOn univ P) =
      (-((k : ℝ) + s)) • P := by
  have h := congrArg (fun T => T P) (diracOuterOn_mul_positionInnerOn (univ : Finset (Fin m)))
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply] at h
  rw [h, sum_coeffOuter_mul_coeffInner_of_mem_grade hs, eulerOn_univ_of_mem_homogeneous hk]
  module

/-- **The dual homotopy formula** `∂^−(x ∧ P) + x ∧ ∂^−P = −(k + m − s)P` on `P^s_k`. -/
theorem diracInner_positionOuter_add {s k : ℕ} {P : CliffordPolynomial m}
    (hs : P ∈ gradePolynomials m s) (hk : P ∈ homogeneousCliffordSubmodule m k) :
    diracInnerOn univ (positionOuterOn univ P) + positionOuterOn univ (diracInnerOn univ P) =
      (-((k : ℝ) + m - s)) • P := by
  have h := congrArg (fun T => T P) (diracInnerOn_mul_positionOuterOn (univ : Finset (Fin m)))
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply] at h
  rw [h, sum_coeffInner_mul_coeffOuter_of_mem_grade hs, eulerOn_univ_of_mem_homogeneous hk]
  module

/-! ### Lemmas 3.1 and 3.2: the Poincaré lemmas -/

/-- **The Poincaré lemma** [Del10, Lemma 3.1]: for `s ≥ 1` and `P ∈ P^s_k`, `∂^+P = 0` iff
`P = ∂^+Q` for some `Q ∈ P^{s−1}_{k+1}`; `Q = −(k + s)⁻¹ x · P` serves. -/
theorem diracOuterOn_eq_zero_iff_exists {s k : ℕ} (hs : 1 ≤ s) {P : CliffordPolynomial m}
    (hPs : P ∈ gradePolynomials m s) (hPk : P ∈ homogeneousCliffordSubmodule m k) :
    diracOuterOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials m (s - 1),
      Q ∈ homogeneousCliffordSubmodule m (k + 1) ∧ P = diracOuterOn univ Q := by
  constructor
  · intro h
    refine ⟨(-((k : ℝ) + s))⁻¹ • positionInnerOn univ P,
      Submodule.smul_mem _ _ (positionInnerOn_mem_gradePolynomials _ hPs),
      Submodule.smul_of_tower_mem _ _ (positionInnerOn_mem_homogeneous _ hPk), ?_⟩
    have hh := diracOuter_positionInner_add hPs hPk
    rw [h, map_zero, add_zero] at hh
    have hne : (-((k : ℝ) + s)) ≠ 0 := by
      have : (1 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    rw [map_smul, hh, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rintro ⟨Q, -, -, rfl⟩
    exact diracOuterOn_diracOuterOn _ Q

/-- **The dual Poincaré lemma** [Del10, Lemma 3.2]: for `s < m` and `P ∈ P^s_k`, `∂^−P = 0` iff
`P = ∂^−Q` for some `Q ∈ P^{s+1}_{k+1}`; `Q = −(k + m − s)⁻¹ x ∧ P` serves. -/
theorem diracInnerOn_eq_zero_iff_exists {s k : ℕ} (hs : s < m) {P : CliffordPolynomial m}
    (hPs : P ∈ gradePolynomials m s) (hPk : P ∈ homogeneousCliffordSubmodule m k) :
    diracInnerOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials m (s + 1),
      Q ∈ homogeneousCliffordSubmodule m (k + 1) ∧ P = diracInnerOn univ Q := by
  constructor
  · intro h
    refine ⟨(-((k : ℝ) + m - s))⁻¹ • positionOuterOn univ P,
      Submodule.smul_mem _ _ (positionOuterOn_mem_gradePolynomials _ hPs),
      Submodule.smul_of_tower_mem _ _ (positionOuterOn_mem_homogeneous _ hPk), ?_⟩
    have hh := diracInner_positionOuter_add hPs hPk
    rw [h, map_zero, add_zero] at hh
    have hne : (-((k : ℝ) + m - s)) ≠ 0 := by
      have : (s : ℝ) + 1 ≤ m := by exact_mod_cast hs
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    rw [map_smul, hh, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rintro ⟨Q, -, -, rfl⟩
    exact diracInnerOn_diracInnerOn _ Q

/-- `x · P = 0` for scalar-valued `P`. -/
theorem positionInnerOn_of_mem_grade_zero {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m 0) : positionInnerOn univ P = 0 := by
  have hL : ∀ i : Fin m, vectorInnerL (standardBasisVector i) * gradeProj m 0 = 0 := fun i => by
    apply (euclideanCliffordBasis m).ext
    intro B
    have hB := euclideanCliffordMonomial_mem_euclideanGrade (n := m) B
    simp only [mul_apply_eq_comp, LinearMap.zero_apply, euclideanCliffordBasis_eq_monomial]
    by_cases h : B.card = 0
    · rw [gradeProj_of_mem (h ▸ hB), Finset.card_eq_zero.mp h]
      exact vectorInner_one _
    · rw [gradeProj_of_mem_of_ne hB h, map_zero]
  rw [mem_gradePolynomials_iff_polyGradeProj, polyGradeProj] at hP
  rw [positionInnerOn, LinearMap.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [mul_apply_eq_comp, coeffInner, ← hP, ← mul_apply_eq_comp (polyCoeffMap _), polyCoeffMap_mul,
    hL, polyCoeffMap_zero, LinearMap.zero_apply, map_zero]

/-- `x ∧ P = 0` for `Cl^m_m`-valued `P`. -/
theorem positionOuterOn_of_mem_grade_top {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m m) : positionOuterOn univ P = 0 := by
  have hL : ∀ i : Fin m, vectorOuterL (standardBasisVector i) * gradeProj m m = 0 := fun i => by
    apply (euclideanCliffordBasis m).ext
    intro B
    have hB := euclideanCliffordMonomial_mem_euclideanGrade (n := m) B
    simp only [mul_apply_eq_comp, LinearMap.zero_apply, euclideanCliffordBasis_eq_monomial]
    by_cases h : B.card = m
    · rw [gradeProj_of_mem (by simpa [h] using hB)]
      have hBu : B = univ := Finset.eq_univ_of_card B (by rw [h, Fintype.card_fin])
      change vectorOuter _ _ = 0
      simp [vectorOuter_gen_monomial, hBu]
    · rw [gradeProj_of_mem_of_ne hB h, map_zero]
  rw [mem_gradePolynomials_iff_polyGradeProj, polyGradeProj] at hP
  rw [positionOuterOn, LinearMap.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [mul_apply_eq_comp, coeffOuter, ← hP, ← mul_apply_eq_comp (polyCoeffMap _), polyCoeffMap_mul,
    hL, polyCoeffMap_zero, LinearMap.zero_apply, map_zero]

/-- A scalar-valued homogeneous polynomial of positive degree with `∂^+P = 0` (zero gradient)
vanishes. -/
theorem eq_zero_of_diracOuterOn_eq_zero_of_grade_zero {k : ℕ} (hk : k ≠ 0)
    {P : CliffordPolynomial m} (hPs : P ∈ gradePolynomials m 0)
    (hPk : P ∈ homogeneousCliffordSubmodule m k) (h : diracOuterOn univ P = 0) : P = 0 := by
  have hh := diracOuter_positionInner_add hPs hPk
  rw [h, map_zero, add_zero, positionInnerOn_of_mem_grade_zero hPs, map_zero] at hh
  have hne : (-((k : ℝ) + (0 : ℕ))) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    push_cast; linarith
  exact (smul_eq_zero.mp hh.symm).resolve_left hne

/-- A `Cl^m_m`-valued homogeneous polynomial of positive degree with `∂^−P = 0` vanishes. -/
theorem eq_zero_of_diracInnerOn_eq_zero_of_grade_top {k : ℕ} (hk : k ≠ 0)
    {P : CliffordPolynomial m} (hPs : P ∈ gradePolynomials m m)
    (hPk : P ∈ homogeneousCliffordSubmodule m k) (h : diracInnerOn univ P = 0) : P = 0 := by
  have hh := diracInner_positionOuter_add hPs hPk
  rw [h, map_zero, add_zero, positionOuterOn_of_mem_grade_top hPs, map_zero] at hh
  have hne : (-((k : ℝ) + m - m)) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    linarith
  exact (smul_eq_zero.mp hh.symm).resolve_left hne

/-! ### The Laplacian is onto `P^s_k` -/

/-- **`Δ : P^s_{k+2} → P^s_k` is onto** for `m ≥ 1`: the coefficientwise Fischer correction
`x²u′` with `Δ(x²u′) = P`, projected to grade `s`. -/
theorem exists_polynomialLaplacian_eq_of_mem_grade (hm : 0 < m) {s k : ℕ}
    {P : CliffordPolynomial m} (hPs : P ∈ gradePolynomials m s)
    (hPk : P ∈ homogeneousCliffordSubmodule m k) :
    ∃ R ∈ gradePolynomials m s, R ∈ homogeneousCliffordSubmodule m (k + 2) ∧
      polynomialLaplacian R = P := by
  set R₀ := polynomialPosition (polynomialPosition (cliffordFischerCorrection m P))
  refine ⟨polyGradeProj m s R₀, polyGradeProj_mem s R₀,
    polyGradeProj_mem_homogeneous s (polynomialPosition_polynomialPosition_mem_homogeneous
      (cliffordFischerCorrection_mem_homogeneous hPk)), ?_⟩
  rw [← polyGradeProj_polynomialLaplacian,
    polynomialLaplacian_polynomialPosition_cliffordFischerCorrection hm, polyGradeProj_of_mem hPs]

/-! ### Lemma 3.4: `∂^+∂^−` and `∂^−∂^+` are onto the kernels -/

/-- **[Del10, Lemma 3.4 (ii)]**: for `m ≥ 1`, `s ≥ 1` or `k ≥ 1`, every `P ∈ ker^s_k ∂^+` is
`∂^+∂^−P'` for some `P' ∈ ker^s_{k+2} ∂^+`. -/
theorem exists_diracOuter_diracInner_eq (hm : 0 < m) {s k : ℕ} (hsk : s ≠ 0 ∨ k ≠ 0)
    {P : CliffordPolynomial m} (hPs : P ∈ gradePolynomials m s)
    (hPk : P ∈ homogeneousCliffordSubmodule m k) (h : diracOuterOn univ P = 0) :
    ∃ P' ∈ gradePolynomials m s, P' ∈ homogeneousCliffordSubmodule m (k + 2) ∧
      diracOuterOn univ P' = 0 ∧ P = diracOuterOn univ (diracInnerOn univ P') := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨0, zero_mem _, zero_mem _, map_zero _, ?_⟩
    rw [map_zero, map_zero]
    exact eq_zero_of_diracOuterOn_eq_zero_of_grade_zero (hsk.resolve_left (by simp)) hPs hPk h
  obtain ⟨Q, hQs, hQk, rfl⟩ := (diracOuterOn_eq_zero_iff_exists hs hPs hPk).mp h
  obtain ⟨R, hRs, hRk, hR⟩ := exists_polynomialLaplacian_eq_of_mem_grade hm hQs hQk
  refine ⟨diracOuterOn univ (-R), ?_, ?_, diracOuterOn_diracOuterOn _ _, ?_⟩
  · have := diracOuterOn_mem_gradePolynomials univ (neg_mem hRs)
    rwa [Nat.sub_add_cancel hs] at this
  · have := diracOuterOn_mem_homogeneous univ (neg_mem hRk)
    rwa [show k + 1 + 2 - 1 = k + 2 by omega] at this
  · have h2 := diracOuter_diracInner_add (diracOuterOn univ (-R))
    rw [diracOuterOn_diracOuterOn, map_zero, add_zero, polynomialLaplacian_diracOuterOn,
      polynomialLaplacian_neg'] at h2
    rw [h2, hR, map_neg, neg_neg]

/-- **[Del10, Lemma 3.4 (i)]**: for `m ≥ 1`, `s ≤ m`, `s < m` or `k ≥ 1`, every
`P ∈ ker^s_k ∂^−` is `∂^−∂^+P'` for some `P' ∈ ker^s_{k+2} ∂^−`. -/
theorem exists_diracInner_diracOuter_eq (hm : 0 < m) {s k : ℕ} (hsm : s ≤ m)
    (hsk : s < m ∨ k ≠ 0) {P : CliffordPolynomial m} (hPs : P ∈ gradePolynomials m s)
    (hPk : P ∈ homogeneousCliffordSubmodule m k) (h : diracInnerOn univ P = 0) :
    ∃ P' ∈ gradePolynomials m s, P' ∈ homogeneousCliffordSubmodule m (k + 2) ∧
      diracInnerOn univ P' = 0 ∧ P = diracInnerOn univ (diracOuterOn univ P') := by
  rcases lt_or_eq_of_le hsm with hs | rfl
  · obtain ⟨Q, hQs, hQk, rfl⟩ := (diracInnerOn_eq_zero_iff_exists hs hPs hPk).mp h
    obtain ⟨R, hRs, hRk, hR⟩ := exists_polynomialLaplacian_eq_of_mem_grade hm hQs hQk
    refine ⟨diracInnerOn univ (-R), ?_, ?_, diracInnerOn_diracInnerOn _ _, ?_⟩
    · have := diracInnerOn_mem_gradePolynomials univ (neg_mem hRs)
      rwa [Nat.add_sub_cancel] at this
    · have := diracInnerOn_mem_homogeneous univ (neg_mem hRk)
      rwa [show k + 1 + 2 - 1 = k + 2 by omega] at this
    · have h2 := diracOuter_diracInner_add (diracInnerOn univ (-R))
      rw [diracInnerOn_diracInnerOn, map_zero, zero_add, polynomialLaplacian_diracInnerOn,
        polynomialLaplacian_neg'] at h2
      rw [h2, hR, map_neg, neg_neg]
  · refine ⟨0, zero_mem _, zero_mem _, map_zero _, ?_⟩
    rw [map_zero, map_zero]
    exact eq_zero_of_diracInnerOn_eq_zero_of_grade_top (hsk.resolve_left (lt_irrefl _)) hPs hPk h

/-! ### Lemma 3.3: the refined Poincaré lemmas -/

/-- **[Del10, Lemma 3.3 (i)]**: for `m ≥ 1`, `s ≥ 1` and `P ∈ P^s_k`, `∂^+P = 0` iff `P = ∂^+Q` for
some `Q ∈ P^{s−1}_{k+1}` with `∂^−Q = 0`. -/
theorem diracOuterOn_eq_zero_iff_exists_diracInnerOn_eq_zero (hm : 0 < m) {s k : ℕ} (hs : 1 ≤ s)
    {P : CliffordPolynomial m} (hPs : P ∈ gradePolynomials m s)
    (hPk : P ∈ homogeneousCliffordSubmodule m k) :
    diracOuterOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials m (s - 1),
      Q ∈ homogeneousCliffordSubmodule m (k + 1) ∧ diracInnerOn univ Q = 0 ∧
        P = diracOuterOn univ Q := by
  constructor
  · intro h
    obtain ⟨P', hP's, hP'k, -, hP⟩ :=
      exists_diracOuter_diracInner_eq hm (Or.inl (by omega)) hPs hPk h
    have hk' := diracInnerOn_mem_homogeneous univ hP'k
    rw [show k + 2 - 1 = k + 1 by omega] at hk'
    exact ⟨diracInnerOn univ P', diracInnerOn_mem_gradePolynomials univ hP's, hk',
      diracInnerOn_diracInnerOn _ _, hP⟩
  · rintro ⟨Q, -, -, -, rfl⟩
    exact diracOuterOn_diracOuterOn _ Q

/-- **[Del10, Lemma 3.3 (ii)]**: for `m ≥ 1`, `s < m` and `P ∈ P^s_k`, `∂^−P = 0` iff `P = ∂^−Q` for
some `Q ∈ P^{s+1}_{k+1}` with `∂^+Q = 0`. -/
theorem diracInnerOn_eq_zero_iff_exists_diracOuterOn_eq_zero (hm : 0 < m) {s k : ℕ} (hs : s < m)
    {P : CliffordPolynomial m} (hPs : P ∈ gradePolynomials m s)
    (hPk : P ∈ homogeneousCliffordSubmodule m k) :
    diracInnerOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials m (s + 1),
      Q ∈ homogeneousCliffordSubmodule m (k + 1) ∧ diracOuterOn univ Q = 0 ∧
        P = diracInnerOn univ Q := by
  constructor
  · intro h
    obtain ⟨P', hP's, hP'k, -, hP⟩ :=
      exists_diracInner_diracOuter_eq hm hs.le (Or.inl hs) hPs hPk h
    have hk' := diracOuterOn_mem_homogeneous univ hP'k
    rw [show k + 2 - 1 = k + 1 by omega] at hk'
    exact ⟨diracOuterOn univ P', diracOuterOn_mem_gradePolynomials univ hP's, hk',
      diracOuterOn_diracOuterOn _ _, hP⟩
  · rintro ⟨Q, -, -, -, rfl⟩
    exact diracInnerOn_diracInnerOn _ Q

/-- **A harmonic `∂^+`-closed `P ∈ P^s_k`, `s ≥ 2`, `k ≥ 1`, is `∂^+` of a harmonic element of
`P^{s−1}_{k+1}`** ([Del10, §4.1, (4.8)]): take `Q` of Lemma 3.3 (i), with `ΔQ = −∂^−P`, and correct
it by `Z ∈ ker ∂^+` with `ΔZ = −∂^−P` (Lemma 3.4 (ii) for `∂^−P ∈ ker^{s−1}_{k−1} ∂^+`). -/
theorem exists_harmonic_diracOuter_eq (hm : 0 < m) {s k : ℕ} (hs : 2 ≤ s) (hk : 1 ≤ k)
    {P : CliffordPolynomial m} (hPs : P ∈ gradePolynomials m s)
    (hPk : P ∈ homogeneousCliffordSubmodule m k) (hΔ : polynomialLaplacian P = 0)
    (h : diracOuterOn univ P = 0) :
    ∃ Y ∈ gradePolynomials m (s - 1), Y ∈ homogeneousCliffordSubmodule m (k + 1) ∧
      polynomialLaplacian Y = 0 ∧ diracOuterOn univ Y = P := by
  obtain ⟨Q, hQs, hQk, hQi, rfl⟩ :=
    (diracOuterOn_eq_zero_iff_exists_diracInnerOn_eq_zero hm (by omega) hPs hPk).mp h
  set G := diracInnerOn univ (diracOuterOn univ Q)
  have hGs : G ∈ gradePolynomials m (s - 1) := by
    have := diracInnerOn_mem_gradePolynomials univ (diracOuterOn_mem_gradePolynomials univ hQs)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ s)] at this
  have hGk : G ∈ homogeneousCliffordSubmodule m (k - 1) := by
    have := diracInnerOn_mem_homogeneous univ (diracOuterOn_mem_homogeneous univ hQk)
    rwa [show k + 1 - 1 - 1 = k - 1 by omega] at this
  have hQΔ : polynomialLaplacian Q = -G := by
    have h2 := diracOuter_diracInner_add Q
    rw [hQi, map_zero, zero_add] at h2
    rw [← neg_neg (polynomialLaplacian Q), ← h2]
  have hG : diracOuterOn univ G = 0 := by
    have h2 := diracOuter_diracInner_add (diracOuterOn univ Q)
    rw [diracOuterOn_diracOuterOn, map_zero, add_zero] at h2
    rw [h2, hΔ, neg_zero]
  obtain ⟨Z, hZs, hZk, hZo, hZ⟩ := exists_diracOuter_diracInner_eq hm
    (Or.inl (by omega)) hGs hGk hG
  have hZΔ : polynomialLaplacian Z = -G := by
    have h2 := diracOuter_diracInner_add Z
    rw [hZo, map_zero, add_zero, ← hZ] at h2
    rw [← neg_neg (polynomialLaplacian Z), ← h2]
  rw [show k - 1 + 2 = k + 1 by omega] at hZk
  refine ⟨Q - Z, sub_mem hQs hZs, sub_mem hQk hZk, ?_, ?_⟩
  · rw [polynomialLaplacian_sub', hQΔ, hZΔ, sub_self]
  · rw [map_sub, hZo, sub_zero]

/-! ### (3.2): right multiplication by the pseudoscalar -/

section Pseudoscalar

variable {n : ℕ}

local notation "e_M" => pseudoscalar n

/-- **[Del10, (3.2)]**: `∂^−(P e_M) = (∂^+P) e_M`. -/
theorem diracInnerOn_polynomialRightMul_pseudoscalar (P : CliffordPolynomial (n + 1)) :
    diracInnerOn univ (polynomialRightMul e_M P) = polynomialRightMul e_M (diracOuterOn univ P) := by
  simp only [diracInnerOn, diracOuterOn, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
  refine sum_congr rfl fun i _ => ?_
  change polyCoeffMap _ (polyPartial i (polyCoeffMap (LinearMap.mulRight ℝ e_M) P)) =
    polyCoeffMap (LinearMap.mulRight ℝ e_M) (polyCoeffMap _ (polyPartial i P))
  rw [← mul_apply_eq_comp (polyPartial i), ← polyCoeffMap_mul_polyPartial, mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp (polyCoeffMap (LinearMap.mulRight ℝ e_M)),
    polyCoeffMap_mul, polyCoeffMap_mul]
  congr 2
  exact LinearMap.ext fun a => vectorInner_mul_pseudoscalar _ a

/-- **[Del10, (3.2)]**: `∂^+(P e_M) = (∂^−P) e_M`. -/
theorem diracOuterOn_polynomialRightMul_pseudoscalar (P : CliffordPolynomial (n + 1)) :
    diracOuterOn univ (polynomialRightMul e_M P) = polynomialRightMul e_M (diracInnerOn univ P) := by
  simp only [diracInnerOn, diracOuterOn, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
  refine sum_congr rfl fun i _ => ?_
  change polyCoeffMap _ (polyPartial i (polyCoeffMap (LinearMap.mulRight ℝ e_M) P)) =
    polyCoeffMap (LinearMap.mulRight ℝ e_M) (polyCoeffMap _ (polyPartial i P))
  rw [← mul_apply_eq_comp (polyPartial i), ← polyCoeffMap_mul_polyPartial, mul_apply_eq_comp,
    ← mul_apply_eq_comp, ← mul_apply_eq_comp (polyCoeffMap (LinearMap.mulRight ℝ e_M)),
    polyCoeffMap_mul, polyCoeffMap_mul]
  congr 2
  exact LinearMap.ext fun a => vectorOuter_mul_pseudoscalar _ a

end Pseudoscalar

/-- Right multiplication by `e_T` sends the coefficients `e_B`, `p B`, to the `e_{B ∆ T}`. -/
theorem polynomialRightMul_monomial_mem_coordFilter {p q : Finset (Fin m) → Prop} [DecidablePred p]
    [DecidablePred q] (T : Finset (Fin m)) (h : ∀ B, p B → q (symmDiff B T))
    {P : CliffordPolynomial m} (hP : P ∈ coordFilterPolynomials p) :
    polynomialRightMul (euclideanCliffordMonomial m T) P ∈ coordFilterPolynomials q :=
  polyCoeffMap_mem_coordFilterPolynomials (cliffordCoordFilter_comp_of_monomial _ fun B hB => by
    simp only [LinearMap.mulRight_apply, euclideanCliffordMonomial_mul, map_smul,
      cliffordCoordFilter_monomial, h B hB, ite_true]) hP

/-! ### (1.10): `∂^±` through the left and the right Dirac operator -/

/-- **[Del10, (1.10)]**: for an `r`-vector valued `F`, `∂^+F = ½(∂F + (−1)^r F∂)`. -/
theorem smoothDiracOuter_eq_half {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {r : ℕ}
    (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    smoothDiracOuter F x =
      (2⁻¹ : ℝ) • (smoothDirac F x + ((-1 : ℝ) ^ r) • smoothRightDirac F x) := by
  rw [← smoothDiracInner_add_smoothDiracOuter, ← smoothRightDiracInner_add_smoothRightDiracOuter,
    smoothDiracInner_eq_smoothRightDiracInner hF, smoothDiracOuter_eq_smoothRightDiracOuter hF,
    pow_succ]
  module

/-- **[Del10, (1.10)]**: for an `r`-vector valued `F`, `∂^−F = ½(∂F − (−1)^r F∂)`. -/
theorem smoothDiracInner_eq_half {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {r : ℕ}
    (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    smoothDiracInner F x =
      (2⁻¹ : ℝ) • (smoothDirac F x - ((-1 : ℝ) ^ r) • smoothRightDirac F x) := by
  rw [← smoothDiracInner_add_smoothDiracOuter, ← smoothRightDiracInner_add_smoothRightDiracOuter,
    smoothDiracInner_eq_smoothRightDiracInner hF, smoothDiracOuter_eq_smoothRightDiracOuter hF,
    pow_succ]
  module

end CliffordAnalysis
