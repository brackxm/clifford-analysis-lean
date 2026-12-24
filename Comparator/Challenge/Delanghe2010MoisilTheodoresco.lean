/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.MoisilTheodorescoLowDimensions
public import ClassicalAnalysis.Forms.PolynomialEuler

/-!
# The comparator challenge: [Del10]

Generated from `CliffordAnalysis/Literature/Delanghe2010MoisilTheodoresco.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Finset

open ClassicalAnalysis

open CliffordAnalysis

namespace CliffordAnalysis.Comparator.Del10

open CliffordAnalysis

variable {m : ℕ}

local notation "e₀" => euclideanCliffordGenerator (0 : Fin (m + 1))

/-! ### §1 -/

/-- **[Del10, (1.8)], p. 148**: `ℝ_{0,m+1} = ⨁_{s=0}^{m+1} ℝ^{(s)}_{0,m+1}`. -/
theorem equation_1_8 : DirectSum.IsInternal fun s : Fin (m + 1 + 1) => euclideanGrade (m + 1) s := sorry

/-- **[Del10, (1.9)], p. 148**: for a `1`-vector `v` and an `s`-vector `w_s`,
`v w_s = [v w_s]_{s−1} + [v w_s]_{s+1}` with `[v w_s]_{s∓1} = ½(v w_s ∓ (−1)^s w_s v)`. -/
theorem equation_1_9 (v : Fin (m + 1) → ℝ) {s : ℕ} {w : EuclideanCliffordAlgebra (m + 1)}
    (hw : w ∈ euclideanGrade (m + 1) s) :
    gradeProj (m + 1) (s - 1) (CliffordAlgebra.ι _ v * w) +
        gradeProj (m + 1) (s + 1) (CliffordAlgebra.ι _ v * w) = CliffordAlgebra.ι _ v * w ∧
      gradeProj (m + 1) (s - 1) (CliffordAlgebra.ι _ v * w) = (2⁻¹ : ℝ) • (CliffordAlgebra.ι _ v * w) +
        (-(2⁻¹ : ℝ) * (-1) ^ s) • (w * CliffordAlgebra.ι _ v) ∧
      gradeProj (m + 1) (s + 1) (CliffordAlgebra.ι _ v * w) = (2⁻¹ : ℝ) • (CliffordAlgebra.ι _ v * w) +
        ((2⁻¹ : ℝ) * (-1) ^ s) • (w * CliffordAlgebra.ι _ v) := sorry

/-- **[Del10, (1.10)], pp. 148–149**: for an `s`-vector valued `W`, `∂ₓ^+W = [∂ₓW]_{s+1} =
½(∂ₓW + (−1)^s W∂ₓ)` and `∂ₓ^−W = [∂ₓW]_{s−1} = ½(∂ₓW − (−1)^s W∂ₓ)`. -/
theorem equation_1_10 {W : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)} {s : ℕ}
    (hW : ∀ y, W y ∈ euclideanGrade (m + 1) s) (x : EuclideanPoint (m + 1)) :
    gradeProj (m + 1) (s + 1) (smoothDirac W x) = smoothDiracOuter W x ∧
      smoothDiracOuter W x = (2⁻¹ : ℝ) • (smoothDirac W x + ((-1 : ℝ) ^ s) • smoothRightDirac W x) ∧
      gradeProj (m + 1) (s - 1) (smoothDirac W x) = smoothDiracInner W x ∧
      smoothDiracInner W x = (2⁻¹ : ℝ) • (smoothDirac W x - ((-1 : ℝ) ^ s) • smoothRightDirac W x) := sorry

/-- **[Del10, (1.11)], p. 149**: `∂ₓW = 0` iff `∂ₓ^−W¹ = 0` and `∂ₓ^+Wˢ + ∂ₓ^−W^{s+2} = 0` for all
`s`. -/
theorem equation_1_11 (W : CliffordPolynomial (m + 1)) :
    polynomialDirac W = 0 ↔ diracInnerOn univ (polyGradeProj (m + 1) 1 W) = 0 ∧
      ∀ s, diracOuterOn univ (polyGradeProj (m + 1) s W) +
        diracInnerOn univ (polyGradeProj (m + 1) (s + 2) W) = 0 := sorry

/-- **[Del10, §1], p. 149**: `∂ₓ^{+2} = 0`, `∂ₓ^{−2} = 0` and `∂ₓ^+∂ₓ^− + ∂ₓ^−∂ₓ^+ = −Δₓ`. -/
theorem section_1_squares (P : CliffordPolynomial (m + 1)) :
    diracOuterOn univ (diracOuterOn univ P) = 0 ∧ diracInnerOn univ (diracInnerOn univ P) = 0 ∧
      diracOuterOn univ (diracInnerOn univ P) + diracInnerOn univ (diracOuterOn univ P) =
        -polynomialLaplacian P := sorry

/-- **[Del10, (1.13)], p. 149, and (2.6), p. 152**: the generalized Moisil–Théodoresco system of
type `(r, p, q)`: for `ℝ^{(r,p,q)}_{0,m+1}`-valued `W`, `∂ₓW = 0` iff `∂ₓ^−W^{r+2p} = 0`,
`∂ₓ^+W^{r+2j} + ∂ₓ^−W^{r+2(j+1)} = 0` (`j = p, …, q − 1`) and `∂ₓ^+W^{r+2q} = 0`. -/
theorem equation_1_13 {r p q : ℕ} {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gmtPolynomials (m + 1) r p q) :
    polynomialDirac W = 0 ↔ diracInnerOn univ (polyGradeProj (m + 1) (r + 2 * p) W) = 0 ∧
      (∀ j ∈ Finset.Ico p q, diracOuterOn univ (polyGradeProj (m + 1) (r + 2 * j) W) +
        diracInnerOn univ (polyGradeProj (m + 1) (r + 2 * (j + 1)) W) = 0) ∧
      diracOuterOn univ (polyGradeProj (m + 1) (r + 2 * q) W) = 0 := sorry

/-! ### §2 -/

/-- **[Del10, (2.2), (2.5)], p. 152**: `W = W⁺ + W⁻`, and `∂ₓW = 0` iff `∂ₓW⁺ = 0` and
`∂ₓW⁻ = 0`. -/
theorem equation_2_5 (W : CliffordPolynomial (m + 1)) :
    W = polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) => Even A.card) W +
        polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) => Odd A.card) W ∧
      (polynomialDirac W = 0 ↔
        polynomialDirac (polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
          Even A.card) W) = 0 ∧
        polynomialDirac (polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
          Odd A.card) W) = 0) := sorry

/-- **[Del10, (2.3)], p. 152**: every `W` is `U + ē₀V` with `U`, `V` `ℝ_{0,m}`-valued. -/
theorem equation_2_3 (W : CliffordPolynomial (m + 1)) :
    ∃ U ∈ spatialCoeffPolynomials m, ∃ V ∈ spatialCoeffPolynomials m, W = U + (-e₀) • V := sorry

/-- **[Del10, (2.3)], p. 152**: the sum is direct: `U + ē₀V = 0` forces `U = V = 0`. -/
theorem equation_2_3_direct {U V : CliffordPolynomial (m + 1)} (hU : U ∈ spatialCoeffPolynomials m)
    (hV : V ∈ spatialCoeffPolynomials m) (h : U + (-e₀) • V = 0) : U = 0 ∧ V = 0 := sorry

/-- **[Del10, (2.4)], p. 152**, with grades: `U + ē₀V` is `ℝ^{(c,p,q)}_{0,m+1}`-valued iff `U` is
`ℝ^{(c,p,q)}_{0,m}`- and `V` is `ℝ^{(c−1,p,q)}_{0,m}`-valued; for `(c, p, q) = (0, 0, q)`,
`(1, 0, q)`, `q` large, `ℝ^±_{0,m+1} = ℝ^±_{0,m} ⊕ ē₀ℝ^∓_{0,m}`. -/
theorem equation_2_4 {c : ℤ} {p q : ℕ} {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hV : V ∈ spatialCoeffPolynomials m) :
    U + (-e₀) • V ∈ gmtPolynomials (m + 1) c p q ↔
      U ∈ gmtPolynomials (m + 1) c p q ∧ V ∈ gmtPolynomials (m + 1) (c - 1) p q := sorry

/-- **[Del10, §2], p. 152**: for `m + 1` odd, `a⁻ ↦ a⁻ e_M` maps `ℝ⁻_{0,m+1}` onto `ℝ⁺_{0,m+1}`. -/
theorem section_2_iso_odd (hm : Odd (m + 1)) :
    (∀ P ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Odd A.card,
      polynomialRightMul (pseudoscalar m) P ∈
        coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Even A.card) ∧
    ∀ Q ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Even A.card,
      ∃ P ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Odd A.card,
        polynomialRightMul (pseudoscalar m) P = Q := sorry

/-- **[Del10, §2], p. 152**: for `m + 1` even, `a⁻ ↦ a⁻ e_{M°}` maps `ℝ⁻_{0,m+1}` onto
`ℝ⁺_{0,m+1}`. -/
theorem section_2_iso_even (hm : Even (m + 1)) :
    (∀ P ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Odd A.card,
      polynomialRightMul (spatialPseudoscalar m) P ∈
        coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Even A.card) ∧
    ∀ Q ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Even A.card,
      ∃ P ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Odd A.card,
        polynomialRightMul (spatialPseudoscalar m) P = Q := sorry

/-- **[Del10, §2], p. 152**: right multiplication commutes with `∂ₓ`, so it suffices to study
`ℝ⁺_{0,m+1}`-valued monogenic functions. -/
theorem section_2_reduction (a : EuclideanCliffordAlgebra (m + 1))
    (W : CliffordPolynomial (m + 1)) :
    polynomialRightMul a (polynomialDirac W) = polynomialDirac (polynomialRightMul a W) := sorry

/-- **[Del10, §2, (i)], p. 153**: `Wˢ e_M` is `ℝ^{(m+1−s)}_{0,m+1}`-valued. -/
theorem section_2_i {s : ℕ} {W : CliffordPolynomial (m + 1)} (hW : W ∈ gradePolynomials (m + 1) s) :
    polynomialRightMul (pseudoscalar m) W ∈ gradePolynomials (m + 1) (m + 1 - s) := sorry

/-- **[Del10, §2, (ii)], p. 153**: `Wˢ e_{M°}` is `ℝ^{(m−s)}_{0,m+1} ⊕ ℝ^{(m−s+2)}_{0,m+1}`-valued.
-/
theorem section_2_ii {s : ℕ} (hs : s ≤ m) {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gradePolynomials (m + 1) s) :
    polynomialRightMul (spatialPseudoscalar m) W ∈ coordFilterPolynomials
      fun A : Finset (Fin (m + 1)) => A.card = m - s ∨ A.card = m - s + 2 := sorry

/-- **[Del10, §2], p. 153**: for `W ∈ ℝ^{(s,p,q)}_{0,m+1}`, `W e_M` is `ℝ^{(s*,0,q*)}`-valued with
`s* = m + 1 − (s + 2q)`, `q* = q − p`. -/
theorem section_2_types_odd {s p q : ℕ} (hpq : p ≤ q) (hsq : s + 2 * q ≤ m + 1)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtPolynomials (m + 1) s p q) :
    polynomialRightMul (pseudoscalar m) W ∈
      gmtPolynomials (m + 1) ((m + 1 - (s + 2 * q) : ℕ) : ℤ) 0 (q - p) := sorry

/-- **[Del10, §2], p. 153**: for `W ∈ ℝ^{(s,p,q)}_{0,m+1}`, `s + 2q ≤ m`, `W e_{M°}` is
`ℝ^{(s*,0,q*)}`-valued with `s* = m − s − 2q`, `q* = q − p + 1`. -/
theorem section_2_types_even {s p q : ℕ} (hpq : p ≤ q) (hsq : s + 2 * q ≤ m)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtPolynomials (m + 1) s p q) :
    polynomialRightMul (spatialPseudoscalar m) W ∈
      gmtPolynomials (m + 1) ((m - s - 2 * q : ℕ) : ℤ) 0 (q - p + 1) := sorry

/-- **[Del10, §2], p. 153**, in `ℝ³`: `ℝ^{(0)} ⊕ ℝ^{(2)} = ℝ⁺_{0,3}`,
`ℝ^{(1)} ⊕ ℝ^{(3)} = ℝ⁻_{0,3}`. -/
theorem section_2_three :
    gmtPolynomials 3 0 0 1 = coordFilterPolynomials (fun A : Finset (Fin 3) => Even A.card) ∧
      gmtPolynomials 3 1 0 1 = coordFilterPolynomials (fun A : Finset (Fin 3) => Odd A.card) := sorry

/-- **[Del10, §2], p. 153**, in `ℝ⁴`: `ℝ^{(0,0,2)} = ℝ⁺_{0,4}` and `ℝ^{(1,0,1)} = ℝ⁻_{0,4}`. -/
theorem section_2_four :
    gmtPolynomials 4 0 0 2 = coordFilterPolynomials (fun A : Finset (Fin 4) => Even A.card) ∧
      gmtPolynomials 4 1 0 1 = coordFilterPolynomials (fun A : Finset (Fin 4) => Odd A.card) := sorry

/-! ### §3 -/

/-- **[Del10, (3.1)], p. 154**, from [BDS05]: `(E⌋d + dE⌋)ω_k^r = (k + r)ω_k^r`. -/
theorem equation_3_1 {k r : ℕ} {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ}
    (hφ : IsPolyFormComponent k r φ) :
    (polyCalculus (m + 1)).lieEuler φ = ((k : ℝ) + r) • φ := sorry

/-- **[Del10, §3.1], p. 154**: a closed polynomial form without scalar part is
`d(E⌋𝓛_E^{−1}ω)`, `𝓛_E^{−1} = (k + r)⁻¹` on `Φ_k^r`. -/
theorem section_3_1_primitive {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ}
    (hφ : φ ∅ = 0) (hdφ : (polyCalculus (m + 1)).d φ = 0) :
    φ = (polyCalculus (m + 1)).d ((polyCalculus (m + 1)).eulerContract (lieEulerInv (m + 1) φ)) := sorry

/-- **[Del10, Lemma 3.1] (the Poincaré lemma), pp. 154–155**: for `r ≥ 1` and `P ∈ P_k^r`,
`∂ₓ^+P = 0` iff `P = ∂ₓ^+Q` for some `Q ∈ P_{k+1}^{r−1}`. -/
theorem lemma_3_1 {r k : ℕ} (hr : 1 ≤ r) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k) :
    diracOuterOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials (m + 1) (r - 1),
      Q ∈ homogeneousCliffordSubmodule (m + 1) (k + 1) ∧ P = diracOuterOn univ Q := sorry

/-- **[Del10, (3.2)], p. 155**: `(∂ₓ^+P)e_M = ∂ₓ^−(Pe_M)` and `(∂ₓ^−P)e_M = ∂ₓ^+(Pe_M)`. -/
theorem equation_3_2 (P : CliffordPolynomial (m + 1)) :
    polynomialRightMul (pseudoscalar m) (diracOuterOn univ P) =
        diracInnerOn univ (polynomialRightMul (pseudoscalar m) P) ∧
      polynomialRightMul (pseudoscalar m) (diracInnerOn univ P) =
        diracOuterOn univ (polynomialRightMul (pseudoscalar m) P) := sorry

/-- **[Del10, §3.1], p. 155**: right multiplication by `e_M` maps `P_k^r` to `P_k^{m+1−r}`, with
inverse right multiplication by `ε_M e_M`, `ε_M = e_M² = ±1`. -/
theorem section_3_1_pseudoscalar {r : ℕ} {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ gradePolynomials (m + 1) r) :
    polynomialRightMul (pseudoscalar m) P ∈ gradePolynomials (m + 1) (m + 1 - r) ∧
      polynomialRightMul (pseudoscalar m) (polynomialRightMul (pseudoscalar m) P) =
        ((-1 : ℝ) ^ ((univ : Finset (Fin (m + 1))).card + (univ : Finset (Fin (m + 1))).card.choose 2))
          • P := sorry

/-- **[Del10, Lemma 3.2] (the dual Poincaré lemma), p. 155**: for `r < m + 1` and `P ∈ P_k^r`,
`∂ₓ^−P = 0` iff `P = ∂ₓ^−Q` for some `Q ∈ P_{k+1}^{r+1}`. -/
theorem lemma_3_2 {r k : ℕ} (hr : r < m + 1) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k) :
    diracInnerOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials (m + 1) (r + 1),
      Q ∈ homogeneousCliffordSubmodule (m + 1) (k + 1) ∧ P = diracInnerOn univ Q := sorry

/-- **[Del10, Lemma 3.3 (i)], p. 155**: for `r ≥ 1`, `∂ₓ^+P = 0` iff `P = ∂ₓ^+Q` for some
`Q ∈ P_{k+1}^{r−1}` with `∂ₓ^−Q = 0`. -/
theorem lemma_3_3_i {r k : ℕ} (hr : 1 ≤ r) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k) :
    diracOuterOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials (m + 1) (r - 1),
      Q ∈ homogeneousCliffordSubmodule (m + 1) (k + 1) ∧ diracInnerOn univ Q = 0 ∧
        P = diracOuterOn univ Q := sorry

/-- **[Del10, Lemma 3.3 (ii)], p. 155**: for `r < m + 1`, `∂ₓ^−P = 0` iff `P = ∂ₓ^−Q` for some
`Q ∈ P_{k+1}^{r+1}` with `∂ₓ^+Q = 0`. -/
theorem lemma_3_3_ii {r k : ℕ} (hr : r < m + 1) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k) :
    diracInnerOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials (m + 1) (r + 1),
      Q ∈ homogeneousCliffordSubmodule (m + 1) (k + 1) ∧ diracOuterOn univ Q = 0 ∧
        P = diracInnerOn univ Q := sorry

/-- **[Del10, Lemma 3.4 (i)], p. 156**: for `k ≥ 1`, `∂ₓ^−∂ₓ^+ : ker_{k+2}^r ∂ₓ^− → ker_k^r ∂ₓ^−` is
onto. -/
theorem lemma_3_4_i {r k : ℕ} (hr : r ≤ m + 1) (hk : 1 ≤ k) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k)
    (h : diracInnerOn univ P = 0) :
    ∃ P' ∈ gradePolynomials (m + 1) r, P' ∈ homogeneousCliffordSubmodule (m + 1) (k + 2) ∧
      diracInnerOn univ P' = 0 ∧ P = diracInnerOn univ (diracOuterOn univ P') := sorry

/-- **[Del10, Lemma 3.4 (ii)], p. 156**: for `k ≥ 1`, `∂ₓ^+∂ₓ^− : ker_{k+2}^r ∂ₓ^+ → ker_k^r ∂ₓ^+`
is onto. -/
theorem lemma_3_4_ii {r k : ℕ} (hk : 1 ≤ k) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k)
    (h : diracOuterOn univ P = 0) :
    ∃ P' ∈ gradePolynomials (m + 1) r, P' ∈ homogeneousCliffordSubmodule (m + 1) (k + 2) ∧
      diracOuterOn univ P' = 0 ∧ P = diracOuterOn univ (diracInnerOn univ P') := sorry

/-! ### §4 -/

/-- **[Del10, §4], p. 156**: `Dₓ = ē₀∂ₓ`, and `D̄ₓDₓ = DₓD̄ₓ = Δₓ`. -/
theorem section_4_cauchyRiemann (P : CliffordPolynomial (m + 1)) :
    cauchyRiemann m P = (-e₀) • polynomialDirac P ∧
      (cauchyRiemann m (conjCauchyRiemann m P) = polynomialLaplacian P ∧
        conjCauchyRiemann m (cauchyRiemann m P) = polynomialLaplacian P) := sorry

/-- **[Del10, (4.2)], p. 156**: for `F = U + ē₀V`, `∂ₓF = 0 ⇔ DₓF = 0 ⇔`
`∂ₓ₀U + ∂_x̲V = 0` and `∂_x̲U + ∂ₓ₀V = 0`. -/
theorem equation_4_2 {U V : CliffordPolynomial (m + 1)} (hU : U ∈ spatialCoeffPolynomials m)
    (hV : V ∈ spatialCoeffPolynomials m) :
    (polynomialDirac (U + (-e₀) • V) = 0 ↔ cauchyRiemann m (U + (-e₀) • V) = 0) ∧
      (polynomialDirac (U + (-e₀) • V) = 0 ↔
        polyPartial 0 U + diracOn (spatialIndices m) V = 0 ∧
          diracOn (spatialIndices m) U + polyPartial 0 V = 0) := sorry

/-- **[Del10, §4], p. 157**: a conjugate harmonic pair is a pair of harmonic functions. -/
theorem section_4_conjugate_harmonic {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hV : V ∈ spatialCoeffPolynomials m)
    (h : polynomialDirac (U + (-e₀) • V) = 0) :
    polynomialLaplacian U = 0 ∧ polynomialLaplacian V = 0 := sorry

/-- **[Del10, §4.1], p. 157**: the necessary condition: if `U + ē₀Ṽ ∈ MT⁺` with `U`
`ℝ^{(r,p,q)}_{0,m}`- and `Ṽ` `ℝ^{(r−1,p,q)}_{0,m}`-valued, then `∂_x̲^+U^{r+2q} = 0`. -/
theorem section_4_1_necessary {r p q : ℕ} {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hUg : U ∈ gmtPolynomials (m + 1) r p q)
    (hV : V ∈ spatialCoeffPolynomials m) (hVg : V ∈ gmtPolynomials (m + 1) ((r : ℤ) - 1) p q)
    (hW : polynomialDirac (U + (-e₀) • V) = 0) :
    diracOuterOn (spatialIndices m) (polyGradeProj (m + 1) (r + 2 * q) U) = 0 := sorry

/-- **[Del10, (4.6)–(4.7)], pp. 157–158**: for `m ≥ 1`, `U ∈ H(m + 1; k; ℝ^{(r,p,q)}_{0,m})` is
`∂ₓ₀H̃` for some `H̃ ∈ H(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m})`. -/
theorem equation_4_6 (hm : 1 ≤ m) {r : ℤ} {p q k : ℕ} {U : CliffordPolynomial (m + 1)}
    (hU : U ∈ harmonicGMTSubmodule m r p q k) :
    ∃ H ∈ harmonicGMTSubmodule m r p q (k + 1), polyPartial 0 H = U := sorry

/-- **[Del10, (4.7)], p. 158**: for `m ≥ 1` and `f` homogeneous of degree `d` on `ℝ^m`, there is
exactly one homogeneous `s` of degree `d` with `Δ_x̲(x̲²s) = f` (the Fischer decomposition, [10]).
-/
theorem equation_4_7 (hm : 0 < m) {d : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m d) :
    ∃! u : CliffordPolynomial m, u ∈ homogeneousCliffordSubmodule m d ∧
      polynomialLaplacian (polynomialPosition (polynomialPosition u)) = f := sorry

/-- **[Del10, (4.8)–(4.9) and Remark (1)], p. 158**: for `m ≥ 1`, `p < q`, `k ≥ 1` and
`U ∈ H₊(m + 1; k; ℝ^{(r,p,q)}_{0,m})` there is a harmonic potential
`H* ∈ H₊(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m})` with `∂ₓ₀H* = U` and
`W̃ = D̄ₓH* = U + ē₀Ṽ ∈ MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})`, `Ṽ = −∂_x̲H*`. -/
theorem equation_4_9 (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hk : 1 ≤ k)
    {U : CliffordPolynomial (m + 1)} (hU : U ∈ harmonicPlusGMTSubmodule m r p q k) :
    ∃ H ∈ harmonicPlusGMTSubmodule m r p q (k + 1), polyPartial 0 H = U ∧
      conjCauchyRiemann m H = U + (-e₀) • (-diracOn (spatialIndices m) H) ∧
      conjCauchyRiemann m H ∈ gmtMonogenicSubmodule (m + 1) r p q k := sorry

/-- **[Del10, Theorem 4.1], p. 159**: `U ∈ H(m + 1; k; ℝ^{(r,p,q)}_{0,m})` has a conjugate harmonic
`Ṽ ∈ H(m + 1; k; ℝ^{(r−1,p,q)}_{0,m})` iff `U ∈ H₊(m + 1; k; ℝ^{(r,p,q)}_{0,m})`. -/
theorem theorem_4_1 (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hk : 1 ≤ k)
    {U : CliffordPolynomial (m + 1)} (hU : U ∈ harmonicGMTSubmodule m r p q k) :
    (∃ V ∈ harmonicGMTSubmodule m ((r : ℤ) - 1) p q k,
      U + (-e₀) • V ∈ gmtMonogenicSubmodule (m + 1) r p q k) ↔
      U ∈ harmonicPlusGMTSubmodule m r p q k := sorry

/-- **[Del10, Proposition 4.2 (i)], p. 159**: if `m + 1` is even and `r + 2q = m + 1`, or `m + 1` is
odd and `r + 2q = m`, then `H₊(m + 1; k; ℝ^{(r,p,q)}_{0,m}) = H(m + 1; k; ℝ^{(r,p,q)}_{0,m})`. -/
theorem proposition_4_2_i {r p q k : ℕ}
    (h : (Even (m + 1) ∧ r + 2 * q = m + 1) ∨ (Odd (m + 1) ∧ r + 2 * q = m)) :
    harmonicPlusGMTSubmodule m r p q k = harmonicGMTSubmodule m r p q k := sorry

/-- **[Del10, Proposition 4.2 (ii)], p. 159**: `H₊(m + 1; k; ℝ⁺_{0,m}) = H(m + 1; k; ℝ⁺_{0,m})`,
`ℝ⁺_{0,m} = ℝ^{(0,0,[(m+1)/2])}_{0,m}`. -/
theorem proposition_4_2_ii (k : ℕ) :
    harmonicPlusGMTSubmodule m 0 0 ((m + 1) / 2) k = harmonicGMTSubmodule m 0 0 ((m + 1) / 2) k := sorry

/-- **[Del10, Lemma 4.3], p. 160**: for `p < q`, `−1 ≤ r`, `r + 2q ≤ m + 1` and
`W ∈ P(m + 1; k) ⊗ ℝ^{(r,p,q)}_{0,m+1}`: `W ∈ MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})` iff `W = ∂ₓH` for
some `H ∈ H(m + 1; k + 1) ⊗ ℝ^{(r+1,p,q−1)}_{0,m+1}`. -/
theorem lemma_4_3 {r : ℤ} {p q k : ℕ} (hpq : p < q) (hr : -1 ≤ r) (hrq : r + 2 * q ≤ m + 1)
    {W : CliffordPolynomial (m + 1)} :
    W ∈ gmtMonogenicSubmodule (m + 1) r p q k ↔ ∃ H ∈ gmtPolynomials (m + 1) (r + 1) p (q - 1),
      H ∈ homogeneousHarmonicSubmodule (m + 1) (k + 1) ∧ polynomialDirac H = W := sorry

/-- **[Del10, Theorem 4.4], p. 161**: for `W ∈ P(m + 1; k) ⊗ ℝ^{(r,p,q)}_{0,m+1}`,
`W ∈ MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})` iff `W = D̄ₓL` for some
`L ∈ H₊(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m})`: `D̄ₓ` maps `H₊` onto `MT⁺`. -/
theorem theorem_4_4 (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hrq : r + 2 * q ≤ m + 1) (hk : 1 ≤ k)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtPolynomials (m + 1) r p q)
    (hWk : W ∈ homogeneousCliffordSubmodule (m + 1) k) :
    W ∈ gmtMonogenicSubmodule (m + 1) r p q k ↔
      ∃ L ∈ harmonicPlusGMTSubmodule m r p q (k + 1), W = conjCauchyRiemann m L := sorry

/-- **[Del10, Proposition 4.5 (i)], p. 161**: if `m + 1` is even and `r + 2q = m + 1`, or `m + 1` is
odd and `r + 2q = m`, then
`D̄ₓ : H(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m}) → MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})` is onto. -/
theorem proposition_4_5_i (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q)
    (h : (Even (m + 1) ∧ r + 2 * q = m + 1) ∨ (Odd (m + 1) ∧ r + 2 * q = m)) (hk : 1 ≤ k)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtMonogenicSubmodule (m + 1) r p q k) :
    ∃ L ∈ harmonicGMTSubmodule m r p q (k + 1), conjCauchyRiemann m L = W := sorry

/-- **[Del10, Proposition 4.5 (ii)], p. 161**: `D̄ₓ : H(m + 1; k + 1; ℝ⁺_{0,m}) →
MT⁺(m + 1; k; ℝ⁺_{0,m+1})` is onto, `ℝ⁺ = ℝ^{(0,0,[(m+1)/2])}`. -/
theorem proposition_4_5_ii (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (m + 1) 0 0 ((m + 1) / 2) k) :
    ∃ L ∈ harmonicGMTSubmodule m 0 0 ((m + 1) / 2) (k + 1), conjCauchyRiemann m L = W := sorry

/-- **[Del10, Theorem 4.6], p. 162**: every `W_k ∈ MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})` is
`D̄ₓW_{k+1}` for some `W_{k+1} ∈ MT⁺(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m+1})`. -/
theorem theorem_4_6 (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hrq : r + 2 * q ≤ m + 1) (hk : 1 ≤ k)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtMonogenicSubmodule (m + 1) r p q k) :
    ∃ W' ∈ gmtMonogenicSubmodule (m + 1) r p q (k + 1), W = conjCauchyRiemann m W' := sorry

/-! ### §5 -/

/-- **[Del10, §5.1], pp. 162–163**: `MT⁺(3; k; ℝ⁻_{0,3}) = MT⁺(3; k; ℝ⁺_{0,3}) e₀e₁e₂`. -/
theorem section_5_1 {k : ℕ} {Q : CliffordPolynomial 3} :
    Q ∈ gmtMonogenicSubmodule 3 1 0 1 k ↔
      ∃ P ∈ gmtMonogenicSubmodule 3 0 0 1 k, Q = polynomialRightMul (pseudoscalar 2) P := sorry

/-- **[Del10, §5.1], p. 163** ([7]): `dim MT⁺(3; k; ℝ⁺_{0,3}) = 4(k + 1)`. -/
theorem section_5_1_dim (k : ℕ) :
    Module.finrank ℝ (gmtMonogenicSubmodule 3 0 0 1 k) = 4 * (k + 1) := sorry

/-- **[Del10, (5.2)], p. 163**: `W_k ∈ MT⁺(4; k; ℝ⁺_{0,4})` is `U_k + ē₀V_k` with `U_k`, `V_k`
harmonic of degree `k`, `ℝ⁺_{0,3}`- and `ℝ⁻_{0,3}`-valued. -/
theorem equation_5_2 {k : ℕ} {W : CliffordPolynomial (3 + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (3 + 1) 0 0 2 k) :
    ∃ U ∈ harmonicGMTSubmodule 3 0 0 2 k, ∃ V ∈ harmonicGMTSubmodule 3 (0 - 1) 0 2 k,
      W = U + (-euclideanCliffordGenerator (0 : Fin (3 + 1))) • V := sorry

/-- **[Del10, §5.2.1], p. 164**: `dim H(4; k) = (k + 1)²` and `dim H(4; k; ℝ⁺_{0,3}) = 4(k + 1)²`.
-/
theorem section_5_2_1_dims (k : ℕ) :
    Module.finrank ℝ (scalarHarmonicSubmodule 4 k) = (k + 1) ^ 2 ∧
      Module.finrank ℝ (harmonicGMTSubmodule 3 0 0 1 k) = 4 * (k + 1) ^ 2 := sorry

/-- **[Del10, (5.3)], p. 164**: lifts `S̃^{(j)}_{k+1}` with `∂ₓ₀S̃^{(j)}_{k+1} = S^{(j)}_k` of a
basis are linearly independent. -/
theorem equation_5_3 {ι : Type*} {S St : ι → MvPolynomial (Fin (3 + 1)) ℝ}
    (hS : LinearIndependent ℝ S) (hSt : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) :
    LinearIndependent ℝ St := sorry

/-- **[Del10, Theorem 5.1 (i)], p. 165**: `dim MT⁺(4; k; ℝ⁺_{0,4}) = 4(k + 1)(k + 2)`. -/
theorem theorem_5_1_i (k : ℕ) :
    Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 0 0 2 k) = 4 * (k + 1) * (k + 2) := sorry

/-- **[Del10, Theorem 5.1 (ii)], p. 165**: for a basis `S` of `H(4; k)`, lifts `S̃` and a basis `B`
of `MT⁺(3; k; ℝ⁺_{0,3})`, `D̄ₓH̃_{k+1} ∪ B e_M`, `H̃_{k+1} = S̃ ⊗ {1, e₂e₃, e₃e₁, e₁e₂}`, is a basis
of `MT⁺(4; k; ℝ⁺_{0,4})`. -/
theorem theorem_5_1_ii {ι ν : Type} [Fintype ι] [Fintype ν] {k : ℕ}
    {S St : ι → MvPolynomial (Fin (3 + 1)) ℝ} (hS : LinearIndependent ℝ S)
    (hSc : Fintype.card ι = Module.finrank ℝ (scalarHarmonicSubmodule (3 + 1) k))
    (hSt : ∀ j, St j ∈ scalarHarmonicSubmodule (3 + 1) (k + 1))
    (hSt0 : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) {B : ν → CliffordPolynomial 3}
    (hB : LinearIndependent ℝ B) (hBm : ∀ b, B b ∈ gmtMonogenicSubmodule 3 0 0 1 k)
    (hBc : Fintype.card ν = Module.finrank ℝ (gmtMonogenicSubmodule 3 0 0 1 k)) :
    LinearIndependent ℝ (mtBasisFamily evenSpatialFrame St B) ∧
      Submodule.span ℝ (Set.range (mtBasisFamily evenSpatialFrame St B)) =
        gmtMonogenicSubmodule (3 + 1) 0 0 2 k := sorry

/-- **[Del10, §5.2.1, Remark (2)], p. 165**: `D̄ₓ : H(4; k + 1; ℝ⁺_{0,3}) → MT⁺(4; k; ℝ⁺_{0,4})` is
onto, and `dim {H_{k+1} ∈ H(4; k + 1; ℝ⁺_{0,3}) : D̄ₓH_{k+1} = 0} = 4(k + 2)`. -/
theorem remark_5_2_1_2 {k : ℕ} (hk : 1 ≤ k) :
    (∀ W ∈ gmtMonogenicSubmodule (3 + 1) 0 0 2 k,
      ∃ L ∈ harmonicGMTSubmodule 3 0 0 2 (k + 1), conjCauchyRiemann 3 L = W) ∧
    Module.finrank ℝ (harmonicGMTSubmodule 3 0 0 1 (k + 1) ⊓ LinearMap.ker (conjCauchyRiemann 3) :
      Submodule ℝ (CliffordPolynomial (3 + 1))) = 4 * (k + 2) := sorry

/-- **[Del10, Theorem 5.2 (i)], p. 166**: `D̄ₓH̃_{0,k+1} ∪ B_k e_M`, `H̃_{0,k+1} = S̃_{k+1} ⊗
{e₂e₃, e₃e₁, e₁e₂}`, is a basis of `MT⁺(4; k; ℝ^{(2)}_{0,4} ⊕ ℝ^{(4)}_{0,4})`. -/
theorem theorem_5_2_i {ι ν : Type} [Fintype ι] [Fintype ν] {k : ℕ} (hk : 1 ≤ k)
    {S St : ι → MvPolynomial (Fin (3 + 1)) ℝ} (hS : LinearIndependent ℝ S)
    (hSc : Fintype.card ι = Module.finrank ℝ (scalarHarmonicSubmodule (3 + 1) k))
    (hSt : ∀ j, St j ∈ scalarHarmonicSubmodule (3 + 1) (k + 1))
    (hSt0 : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) {B : ν → CliffordPolynomial 3}
    (hB : LinearIndependent ℝ B) (hBm : ∀ b, B b ∈ gmtMonogenicSubmodule 3 0 0 1 k)
    (hBc : Fintype.card ν = Module.finrank ℝ (gmtMonogenicSubmodule 3 0 0 1 k)) :
    LinearIndependent ℝ (mtBasisFamily bivectorSpatialFrame St B) ∧
      Submodule.span ℝ (Set.range (mtBasisFamily bivectorSpatialFrame St B)) =
        gmtMonogenicSubmodule (3 + 1) 2 0 1 k := sorry

/-- **[Del10, Theorem 5.2 (ii)], p. 166**: `dim MT⁺(4; k; ℝ^{(2)}_{0,4} ⊕ ℝ^{(4)}_{0,4}) =
(k + 1)(3k + 7)`. -/
theorem theorem_5_2_ii {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 2 0 1 k) = (k + 1) * (3 * k + 7) := sorry

/-- **[Del10, §5.2.2, Remark], p. 166**: `D̄ₓ : H(4; k + 1; ℝ^{(2)}_{0,3}) →
MT⁺(4; k; ℝ^{(2)}_{0,4} ⊕ ℝ^{(4)}_{0,4})` is onto (`ℝ^{(4)}_{0,3} = 0`). -/
theorem remark_5_2_2 {k : ℕ} (hk : 1 ≤ k) {W : CliffordPolynomial (3 + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (3 + 1) 2 0 1 k) :
    ∃ L ∈ harmonicGMTSubmodule 3 2 0 1 (k + 1), conjCauchyRiemann 3 L = W := sorry

/-- **[Del10, §5.2.3], p. 166**:
`ℝ^{(0)}_{0,4} ⊕ ℝ^{(2)}_{0,4} = (ℝ^{(2)}_{0,4} ⊕ ℝ^{(4)}_{0,4}) e_M`, on the monogenics: right
multiplication by `e_M` maps each space into the other. -/
theorem section_5_2_3 {k : ℕ} {W W' : CliffordPolynomial (3 + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (3 + 1) 2 0 1 k)
    (hW' : W' ∈ gmtMonogenicSubmodule (3 + 1) 0 0 1 k) :
    polynomialRightMul (pseudoscalar 3) W ∈ gmtMonogenicSubmodule (3 + 1) 0 0 1 k ∧
      polynomialRightMul (pseudoscalar 3) W' ∈ gmtMonogenicSubmodule (3 + 1) 2 0 1 k := sorry

/-- **[Del10, Theorem 5.3 (i)], p. 166**: `D̄ₓ(H̃_{0,k+1} e_M) ∪ B_k` is a basis of
`MT⁺(4; k; ℝ^{(0)}_{0,4} ⊕ ℝ^{(2)}_{0,4})`. -/
theorem theorem_5_3_i {ι ν : Type} [Fintype ι] [Fintype ν] {k : ℕ} (hk : 1 ≤ k)
    {S St : ι → MvPolynomial (Fin (3 + 1)) ℝ} (hS : LinearIndependent ℝ S)
    (hSc : Fintype.card ι = Module.finrank ℝ (scalarHarmonicSubmodule (3 + 1) k))
    (hSt : ∀ j, St j ∈ scalarHarmonicSubmodule (3 + 1) (k + 1))
    (hSt0 : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) {B : ν → CliffordPolynomial 3}
    (hB : LinearIndependent ℝ B) (hBm : ∀ b, B b ∈ gmtMonogenicSubmodule 3 0 0 1 k)
    (hBc : Fintype.card ν = Module.finrank ℝ (gmtMonogenicSubmodule 3 0 0 1 k)) :
    LinearIndependent ℝ (mtDualBasisFamily bivectorSpatialFrame St B) ∧
      Submodule.span ℝ (Set.range (mtDualBasisFamily bivectorSpatialFrame St B)) =
        gmtMonogenicSubmodule (3 + 1) 0 0 1 k := sorry

/-- **[Del10, Theorem 5.3 (ii)], p. 166**: `dim MT⁺(4; k; ℝ^{(0)}_{0,4} ⊕ ℝ^{(2)}_{0,4}) =
(k + 1)(3k + 7)`. -/
theorem theorem_5_3_ii {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 0 0 1 k) = (k + 1) * (3 * k + 7) := sorry

end CliffordAnalysis.Comparator.Del10
