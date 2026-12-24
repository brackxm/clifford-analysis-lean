/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.MoisilTheodorescoLowDimensions
public import ClassicalAnalysis.Forms.PolynomialEuler

/-!
# [Del10]: On homogeneous polynomial solutions of generalized Moisil–Théodoresco systems

R. Delanghe, "On homogeneous polynomial solutions of generalized Moisil–Théodoresco systems in
Euclidean space," *Cubo* 12(2) (2010), 145–167, doi:10.4067/s0719-06462010000200010 (read in the
published version; the page numbers are the journal's).

The paper's numbered results and claim-making displays, stated as the paper states them, each
proved by one declaration of the library.  The setting: `ℝ_{0,m+1}` is
`EuclideanCliffordAlgebra (m + 1)`, the paper's `e₀, e₁, …, e_m` its generators of index
`0, …, m`, and `ℝ_{0,m}` the span of the `e_A` with `0 ∉ A` (`spatialCoeffPolynomials m` for the
`ℝ_{0,m}`-valued polynomials); `ē₀ = −e₀`.  The polynomials are `CliffordPolynomial (m + 1)` in
`x = (x₀, x₁, …, x_m)`; `∂ₓ` is `polynomialDirac`, `∂ₓ^±` are `diracOuterOn univ`,
`diracInnerOn univ`, `[·]_s` is `polyGradeProj`, and in `ℝ^m` (`x̲`), `∂_x̲`, `∂_x̲^±` are
`diracOn`, `diracOuterOn`, `diracInnerOn (spatialIndices m)`; `Dₓ = ∂₀ + ē₀∂_x̲` is
`cauchyRiemann m`, `D̄ₓ = ∂₀ − ē₀∂_x̲` is `conjCauchyRiemann m`.  `ℝ^{(r,p,q)}_{0,m+1}`-valued
polynomials are `gmtPolynomials (m + 1) r p q` (grades `r + 2j`, `p ≤ j ≤ q`, `r ∈ ℤ` so that
`(r − 1, p, q)` makes sense at `r = 0`), `MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})` is
`gmtMonogenicSubmodule (m + 1) r p q k`, `H(m + 1; k; ℝ^{(r,p,q)}_{0,m})` is
`harmonicGMTSubmodule m r p q k` and `H₊` is `harmonicPlusGMTSubmodule m r p q k`.  A polynomial on
`ℝ^m` is read on `ℝ^{m+1}` through `polyEmbed (Fin.succEmb m)`; `e_M` is `pseudoscalar m`,
`e_{M°} = e₁ ⋯ e_m` is `spatialPseudoscalar m`.  In §5, `ℝ⁴` is `Fin (3 + 1)`.

Where the formal statement departs from the paper:

* everything is stated for polynomials, the paper's subject, except (1.9)–(1.10), stated for
  `r`-vectors and smooth `r`-vector valued functions; the `s`-vector parts of (1.11), (1.13),
  (2.6), (4.10) are `polyGradeProj`, so that the systems are grade-by-grade equalities;
* the even and odd parts `ℝ^±` are the polynomials with coefficients of even and odd grade
  (`coordFilterPolynomials`), and `ℝ⁺ = ℝ^{(0,0,q)}`, `ℝ⁻ = ℝ^{(1,0,q)} = ℝ^{(−1,0,q)}` for `q`
  large (`gmtPolynomials_zero_eq_even`, …); "isomorphism" in §2 is "maps onto, injectively";
* (3.1) and the primitive `ω^{r−1}` are stated for the polynomial forms of [BDS05, §6], the
  primitive with the inverse of `𝓛_E` rather than the factor `(k + r)⁻¹` (they agree on `Φ_k^r`);
  Lemmas 3.1–3.4 are stated in `ℝ^n` with `n ≥ 1` the dimension, the primitives of Lemmas 3.1–3.2
  being the paper's `(k + r)⁻¹ E⌋ω` read through `Θ`: `−(k + s)⁻¹ x · P`, `−(k + n − s)⁻¹ x ∧ P`;
  Lemma 3.4 needs `r ≥ 1` (resp. `r < n`) or `k ≥ 1` (for `r = 0`, `k = 0` it fails);
* (4.6)–(4.7): the lift `H̃` exists with coefficients in any filter; the paper's
  `H̃ = ∫₀^{x₀}U dt − |x̲|² s_{k−1}` is [BD03]'s in the CK model (`ckFischerPotential_eq`), its
  uniqueness `existsUnique_cliffordFischerCorrection`; (4.8) is the harmonic correction
  `exists_harmonic_diracOuter_eq` (`s ≥ 2`), applied inside `exists_harmonicPotential`;
* (4.4)–(4.5) are the grade parts of (4.2) (`polyGradeProj_succ_diracOn`); not restated;
* Theorems 4.1, 4.4, 4.6 and Lemma 4.3 assume `m ≥ 1`, `p < q`, `r + 2q ≤ m + 1` (the paper's
  standing assumptions) and `k ≥ 1`; `r` even is not needed; Lemma 4.3 is stated with
  `r ∈ ℤ`, `−1 ≤ r`, for its use with `r − 1` in Theorem 4.4; Proposition 4.2 (ii) and 4.5 (ii)
  with `ℝ⁺_{0,m} = ℝ^{(0,0,[(m+1)/2])}_{0,m}`;
* §5: the bases `S` of `H(4; k)` and `B` of `MT⁺(3; k; ℝ⁺_{0,3})` are linearly independent
  families of the right size, the lifts (5.3) any `S̃_j ∈ H(4; k + 1)` with `∂₀S̃_j = S_j`;
  Theorems 5.2–5.3 need `k ≥ 1`;
* not restated: (1.1)–(1.7), the classical systems of [17], [20] in the language of differential
  forms (their identification with the multivector systems is [BDS05]'s `table_1_d`,
  `table_1_dStar`, `system_II`), (1.12), Remark (1) of §5.2.1 (the classical Fueter basis of the
  right `ℝ⁺_{0,4}`-module, quoted from [8]), the isomorphism `MT⁺(3; k; ℝ⁺_{0,3}) ≅ M_k(ℍ; ℝ)` and
  the bases of [4], [11], [12] recalled in §5.1.

This file is [Del10]'s reference key: `references.md` points here and records how the paper was
read.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis.Del10

open CliffordAnalysis

variable {m : ℕ}

local notation "e₀" => euclideanCliffordGenerator (0 : Fin (m + 1))

/-! ### §1 -/

/-- **[Del10, (1.8)], p. 148**: `ℝ_{0,m+1} = ⨁_{s=0}^{m+1} ℝ^{(s)}_{0,m+1}`. -/
theorem equation_1_8 : DirectSum.IsInternal fun s : Fin (m + 1 + 1) => euclideanGrade (m + 1) s :=
  isInternal_euclideanGrade

/-- **[Del10, (1.9)], p. 148**: for a `1`-vector `v` and an `s`-vector `w_s`,
`v w_s = [v w_s]_{s−1} + [v w_s]_{s+1}` with `[v w_s]_{s∓1} = ½(v w_s ∓ (−1)^s w_s v)`. -/
theorem equation_1_9 (v : Fin (m + 1) → ℝ) {s : ℕ} {w : EuclideanCliffordAlgebra (m + 1)}
    (hw : w ∈ euclideanGrade (m + 1) s) :
    gradeProj (m + 1) (s - 1) (CliffordAlgebra.ι _ v * w) +
        gradeProj (m + 1) (s + 1) (CliffordAlgebra.ι _ v * w) = CliffordAlgebra.ι _ v * w ∧
      gradeProj (m + 1) (s - 1) (CliffordAlgebra.ι _ v * w) = (2⁻¹ : ℝ) • (CliffordAlgebra.ι _ v * w) +
        (-(2⁻¹ : ℝ) * (-1) ^ s) • (w * CliffordAlgebra.ι _ v) ∧
      gradeProj (m + 1) (s + 1) (CliffordAlgebra.ι _ v * w) = (2⁻¹ : ℝ) • (CliffordAlgebra.ι _ v * w) +
        ((2⁻¹ : ℝ) * (-1) ^ s) • (w * CliffordAlgebra.ι _ v) := by
  rw [(gradeProj_ι_mul v hw).1, (gradeProj_ι_mul v hw).2]
  exact ⟨vectorInner_add_vectorOuter v w, vectorInner_eq_of_mem_euclideanGrade v hw,
    vectorOuter_eq_of_mem_euclideanGrade v hw⟩

/-- **[Del10, (1.10)], pp. 148–149**: for an `s`-vector valued `W`, `∂ₓ^+W = [∂ₓW]_{s+1} =
½(∂ₓW + (−1)^s W∂ₓ)` and `∂ₓ^−W = [∂ₓW]_{s−1} = ½(∂ₓW − (−1)^s W∂ₓ)`. -/
theorem equation_1_10 {W : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)} {s : ℕ}
    (hW : ∀ y, W y ∈ euclideanGrade (m + 1) s) (x : EuclideanPoint (m + 1)) :
    gradeProj (m + 1) (s + 1) (smoothDirac W x) = smoothDiracOuter W x ∧
      smoothDiracOuter W x = (2⁻¹ : ℝ) • (smoothDirac W x + ((-1 : ℝ) ^ s) • smoothRightDirac W x) ∧
      gradeProj (m + 1) (s - 1) (smoothDirac W x) = smoothDiracInner W x ∧
      smoothDiracInner W x = (2⁻¹ : ℝ) • (smoothDirac W x - ((-1 : ℝ) ^ s) • smoothRightDirac W x) :=
  ⟨(gradeProj_smoothDirac hW x).2, smoothDiracOuter_eq_half hW x, (gradeProj_smoothDirac hW x).1,
    smoothDiracInner_eq_half hW x⟩

/-- **[Del10, (1.11)], p. 149**: `∂ₓW = 0` iff `∂ₓ^−W¹ = 0` and `∂ₓ^+Wˢ + ∂ₓ^−W^{s+2} = 0` for all
`s`. -/
theorem equation_1_11 (W : CliffordPolynomial (m + 1)) :
    polynomialDirac W = 0 ↔ diracInnerOn univ (polyGradeProj (m + 1) 1 W) = 0 ∧
      ∀ s, diracOuterOn univ (polyGradeProj (m + 1) s W) +
        diracInnerOn univ (polyGradeProj (m + 1) (s + 2) W) = 0 :=
  polyGradeProj_polynomialDirac_eq_zero_iff W

/-- **[Del10, §1], p. 149**: `∂ₓ^{+2} = 0`, `∂ₓ^{−2} = 0` and `∂ₓ^+∂ₓ^− + ∂ₓ^−∂ₓ^+ = −Δₓ`. -/
theorem section_1_squares (P : CliffordPolynomial (m + 1)) :
    diracOuterOn univ (diracOuterOn univ P) = 0 ∧ diracInnerOn univ (diracInnerOn univ P) = 0 ∧
      diracOuterOn univ (diracInnerOn univ P) + diracInnerOn univ (diracOuterOn univ P) =
        -polynomialLaplacian P :=
  ⟨diracOuterOn_diracOuterOn _ P, diracInnerOn_diracInnerOn _ P, diracOuter_diracInner_add P⟩

/-- **[Del10, (1.13)], p. 149, and (2.6), p. 152**: the generalized Moisil–Théodoresco system of
type `(r, p, q)`: for `ℝ^{(r,p,q)}_{0,m+1}`-valued `W`, `∂ₓW = 0` iff `∂ₓ^−W^{r+2p} = 0`,
`∂ₓ^+W^{r+2j} + ∂ₓ^−W^{r+2(j+1)} = 0` (`j = p, …, q − 1`) and `∂ₓ^+W^{r+2q} = 0`. -/
theorem equation_1_13 {r p q : ℕ} {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gmtPolynomials (m + 1) r p q) :
    polynomialDirac W = 0 ↔ diracInnerOn univ (polyGradeProj (m + 1) (r + 2 * p) W) = 0 ∧
      (∀ j ∈ Finset.Ico p q, diracOuterOn univ (polyGradeProj (m + 1) (r + 2 * j) W) +
        diracInnerOn univ (polyGradeProj (m + 1) (r + 2 * (j + 1)) W) = 0) ∧
      diracOuterOn univ (polyGradeProj (m + 1) (r + 2 * q) W) = 0 :=
  polynomialDirac_eq_zero_iff_gmtSystem hW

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
          Odd A.card) W) = 0) :=
  polynomialDirac_eq_zero_iff_even_odd W

/-- **[Del10, (2.3)], p. 152**: every `W` is `U + ē₀V` with `U`, `V` `ℝ_{0,m}`-valued. -/
theorem equation_2_3 (W : CliffordPolynomial (m + 1)) :
    ∃ U ∈ spatialCoeffPolynomials m, ∃ V ∈ spatialCoeffPolynomials m, W = U + (-e₀) • V :=
  exists_eq_add_conjE0_smul W

/-- **[Del10, (2.3)], p. 152**: the sum is direct: `U + ē₀V = 0` forces `U = V = 0`. -/
theorem equation_2_3_direct {U V : CliffordPolynomial (m + 1)} (hU : U ∈ spatialCoeffPolynomials m)
    (hV : V ∈ spatialCoeffPolynomials m) (h : U + (-e₀) • V = 0) : U = 0 ∧ V = 0 :=
  eq_zero_of_add_conjE0_smul_eq_zero hU hV h

/-- **[Del10, (2.4)], p. 152**, with grades: `U + ē₀V` is `ℝ^{(c,p,q)}_{0,m+1}`-valued iff `U` is
`ℝ^{(c,p,q)}_{0,m}`- and `V` is `ℝ^{(c−1,p,q)}_{0,m}`-valued; for `(c, p, q) = (0, 0, q)`,
`(1, 0, q)`, `q` large, `ℝ^±_{0,m+1} = ℝ^±_{0,m} ⊕ ē₀ℝ^∓_{0,m}`. -/
theorem equation_2_4 {c : ℤ} {p q : ℕ} {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hV : V ∈ spatialCoeffPolynomials m) :
    U + (-e₀) • V ∈ gmtPolynomials (m + 1) c p q ↔
      U ∈ gmtPolynomials (m + 1) c p q ∧ V ∈ gmtPolynomials (m + 1) (c - 1) p q :=
  add_conjE0_smul_mem_gmt_iff hU hV

/-- **[Del10, §2], p. 152**: for `m + 1` odd, `a⁻ ↦ a⁻ e_M` maps `ℝ⁻_{0,m+1}` onto `ℝ⁺_{0,m+1}`. -/
theorem section_2_iso_odd (hm : Odd (m + 1)) :
    (∀ P ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Odd A.card,
      polynomialRightMul (pseudoscalar m) P ∈
        coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Even A.card) ∧
    ∀ Q ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Even A.card,
      ∃ P ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Odd A.card,
        polynomialRightMul (pseudoscalar m) P = Q :=
  polynomialRightMul_odd_monomial (by rwa [card_univ, Fintype.card_fin])

/-- **[Del10, §2], p. 152**: for `m + 1` even, `a⁻ ↦ a⁻ e_{M°}` maps `ℝ⁻_{0,m+1}` onto
`ℝ⁺_{0,m+1}`. -/
theorem section_2_iso_even (hm : Even (m + 1)) :
    (∀ P ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Odd A.card,
      polynomialRightMul (spatialPseudoscalar m) P ∈
        coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Even A.card) ∧
    ∀ Q ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Even A.card,
      ∃ P ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => Odd A.card,
        polynomialRightMul (spatialPseudoscalar m) P = Q :=
  polynomialRightMul_odd_monomial (by
    simpa [spatialIndices] using Nat.not_even_iff_odd.1 fun h => (Nat.even_add_one.1 hm) h)

/-- **[Del10, §2], p. 152**: right multiplication commutes with `∂ₓ`, so it suffices to study
`ℝ⁺_{0,m+1}`-valued monogenic functions. -/
theorem section_2_reduction (a : EuclideanCliffordAlgebra (m + 1))
    (W : CliffordPolynomial (m + 1)) :
    polynomialRightMul a (polynomialDirac W) = polynomialDirac (polynomialRightMul a W) :=
  polynomialRightMul_polynomialDirac a W

/-- **[Del10, §2, (i)], p. 153**: `Wˢ e_M` is `ℝ^{(m+1−s)}_{0,m+1}`-valued. -/
theorem section_2_i {s : ℕ} {W : CliffordPolynomial (m + 1)} (hW : W ∈ gradePolynomials (m + 1) s) :
    polynomialRightMul (pseudoscalar m) W ∈ gradePolynomials (m + 1) (m + 1 - s) :=
  polynomialRightMul_pseudoscalar_mem_grade hW

/-- **[Del10, §2, (ii)], p. 153**: `Wˢ e_{M°}` is `ℝ^{(m−s)}_{0,m+1} ⊕ ℝ^{(m−s+2)}_{0,m+1}`-valued.
-/
theorem section_2_ii {s : ℕ} (hs : s ≤ m) {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gradePolynomials (m + 1) s) :
    polynomialRightMul (spatialPseudoscalar m) W ∈ coordFilterPolynomials
      fun A : Finset (Fin (m + 1)) => A.card = m - s ∨ A.card = m - s + 2 :=
  polynomialRightMul_spatialPseudoscalar_mem hs hW

/-- **[Del10, §2], p. 153**: for `W ∈ ℝ^{(s,p,q)}_{0,m+1}`, `W e_M` is `ℝ^{(s*,0,q*)}`-valued with
`s* = m + 1 − (s + 2q)`, `q* = q − p`. -/
theorem section_2_types_odd {s p q : ℕ} (hpq : p ≤ q) (hsq : s + 2 * q ≤ m + 1)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtPolynomials (m + 1) s p q) :
    polynomialRightMul (pseudoscalar m) W ∈
      gmtPolynomials (m + 1) ((m + 1 - (s + 2 * q) : ℕ) : ℤ) 0 (q - p) :=
  polynomialRightMul_pseudoscalar_mem_gmt hpq hsq hW

/-- **[Del10, §2], p. 153**: for `W ∈ ℝ^{(s,p,q)}_{0,m+1}`, `s + 2q ≤ m`, `W e_{M°}` is
`ℝ^{(s*,0,q*)}`-valued with `s* = m − s − 2q`, `q* = q − p + 1`. -/
theorem section_2_types_even {s p q : ℕ} (hpq : p ≤ q) (hsq : s + 2 * q ≤ m)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtPolynomials (m + 1) s p q) :
    polynomialRightMul (spatialPseudoscalar m) W ∈
      gmtPolynomials (m + 1) ((m - s - 2 * q : ℕ) : ℤ) 0 (q - p + 1) :=
  polynomialRightMul_spatialPseudoscalar_mem_gmt hpq hsq hW

/-- **[Del10, §2], p. 153**, in `ℝ³`: `ℝ^{(0)} ⊕ ℝ^{(2)} = ℝ⁺_{0,3}`,
`ℝ^{(1)} ⊕ ℝ^{(3)} = ℝ⁻_{0,3}`. -/
theorem section_2_three :
    gmtPolynomials 3 0 0 1 = coordFilterPolynomials (fun A : Finset (Fin 3) => Even A.card) ∧
      gmtPolynomials 3 1 0 1 = coordFilterPolynomials (fun A : Finset (Fin 3) => Odd A.card) :=
  ⟨gmtPolynomials_zero_eq_even (by norm_num), gmtPolynomials_one_eq_odd (by norm_num)⟩

/-- **[Del10, §2], p. 153**, in `ℝ⁴`: `ℝ^{(0,0,2)} = ℝ⁺_{0,4}` and `ℝ^{(1,0,1)} = ℝ⁻_{0,4}`. -/
theorem section_2_four :
    gmtPolynomials 4 0 0 2 = coordFilterPolynomials (fun A : Finset (Fin 4) => Even A.card) ∧
      gmtPolynomials 4 1 0 1 = coordFilterPolynomials (fun A : Finset (Fin 4) => Odd A.card) :=
  ⟨gmtPolynomials_zero_eq_even (by norm_num), gmtPolynomials_one_eq_odd (by norm_num)⟩

/-! ### §3 -/

/-- **[Del10, (3.1)], p. 154**, from [BDS05]: `(E⌋d + dE⌋)ω_k^r = (k + r)ω_k^r`. -/
theorem equation_3_1 {k r : ℕ} {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ}
    (hφ : IsPolyFormComponent k r φ) :
    (polyCalculus (m + 1)).lieEuler φ = ((k : ℝ) + r) • φ :=
  lieEuler_of_component hφ

/-- **[Del10, §3.1], p. 154**: a closed polynomial form without scalar part is
`d(E⌋𝓛_E^{−1}ω)`, `𝓛_E^{−1} = (k + r)⁻¹` on `Φ_k^r`. -/
theorem section_3_1_primitive {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ}
    (hφ : φ ∅ = 0) (hdφ : (polyCalculus (m + 1)).d φ = 0) :
    φ = (polyCalculus (m + 1)).d ((polyCalculus (m + 1)).eulerContract (lieEulerInv (m + 1) φ)) :=
  (eq_d_lieEulerInv_of_closed hφ hdφ).2

/-- **[Del10, Lemma 3.1] (the Poincaré lemma), pp. 154–155**: for `r ≥ 1` and `P ∈ P_k^r`,
`∂ₓ^+P = 0` iff `P = ∂ₓ^+Q` for some `Q ∈ P_{k+1}^{r−1}`. -/
theorem lemma_3_1 {r k : ℕ} (hr : 1 ≤ r) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k) :
    diracOuterOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials (m + 1) (r - 1),
      Q ∈ homogeneousCliffordSubmodule (m + 1) (k + 1) ∧ P = diracOuterOn univ Q :=
  diracOuterOn_eq_zero_iff_exists hr hPr hPk

/-- **[Del10, (3.2)], p. 155**: `(∂ₓ^+P)e_M = ∂ₓ^−(Pe_M)` and `(∂ₓ^−P)e_M = ∂ₓ^+(Pe_M)`. -/
theorem equation_3_2 (P : CliffordPolynomial (m + 1)) :
    polynomialRightMul (pseudoscalar m) (diracOuterOn univ P) =
        diracInnerOn univ (polynomialRightMul (pseudoscalar m) P) ∧
      polynomialRightMul (pseudoscalar m) (diracInnerOn univ P) =
        diracOuterOn univ (polynomialRightMul (pseudoscalar m) P) :=
  ⟨(diracInnerOn_polynomialRightMul_pseudoscalar P).symm,
    (diracOuterOn_polynomialRightMul_pseudoscalar P).symm⟩

/-- **[Del10, §3.1], p. 155**: right multiplication by `e_M` maps `P_k^r` to `P_k^{m+1−r}`, with
inverse right multiplication by `ε_M e_M`, `ε_M = e_M² = ±1`. -/
theorem section_3_1_pseudoscalar {r : ℕ} {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ gradePolynomials (m + 1) r) :
    polynomialRightMul (pseudoscalar m) P ∈ gradePolynomials (m + 1) (m + 1 - r) ∧
      polynomialRightMul (pseudoscalar m) (polynomialRightMul (pseudoscalar m) P) =
        ((-1 : ℝ) ^ ((univ : Finset (Fin (m + 1))).card + (univ : Finset (Fin (m + 1))).card.choose 2))
          • P :=
  ⟨polynomialRightMul_pseudoscalar_mem_grade hP, polynomialRightMul_monomial_monomial univ P⟩

/-- **[Del10, Lemma 3.2] (the dual Poincaré lemma), p. 155**: for `r < m + 1` and `P ∈ P_k^r`,
`∂ₓ^−P = 0` iff `P = ∂ₓ^−Q` for some `Q ∈ P_{k+1}^{r+1}`. -/
theorem lemma_3_2 {r k : ℕ} (hr : r < m + 1) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k) :
    diracInnerOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials (m + 1) (r + 1),
      Q ∈ homogeneousCliffordSubmodule (m + 1) (k + 1) ∧ P = diracInnerOn univ Q :=
  diracInnerOn_eq_zero_iff_exists hr hPr hPk

/-- **[Del10, Lemma 3.3 (i)], p. 155**: for `r ≥ 1`, `∂ₓ^+P = 0` iff `P = ∂ₓ^+Q` for some
`Q ∈ P_{k+1}^{r−1}` with `∂ₓ^−Q = 0`. -/
theorem lemma_3_3_i {r k : ℕ} (hr : 1 ≤ r) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k) :
    diracOuterOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials (m + 1) (r - 1),
      Q ∈ homogeneousCliffordSubmodule (m + 1) (k + 1) ∧ diracInnerOn univ Q = 0 ∧
        P = diracOuterOn univ Q :=
  diracOuterOn_eq_zero_iff_exists_diracInnerOn_eq_zero (by omega) hr hPr hPk

/-- **[Del10, Lemma 3.3 (ii)], p. 155**: for `r < m + 1`, `∂ₓ^−P = 0` iff `P = ∂ₓ^−Q` for some
`Q ∈ P_{k+1}^{r+1}` with `∂ₓ^+Q = 0`. -/
theorem lemma_3_3_ii {r k : ℕ} (hr : r < m + 1) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k) :
    diracInnerOn univ P = 0 ↔ ∃ Q ∈ gradePolynomials (m + 1) (r + 1),
      Q ∈ homogeneousCliffordSubmodule (m + 1) (k + 1) ∧ diracOuterOn univ Q = 0 ∧
        P = diracInnerOn univ Q :=
  diracInnerOn_eq_zero_iff_exists_diracOuterOn_eq_zero (by omega) hr hPr hPk

/-- **[Del10, Lemma 3.4 (i)], p. 156**: for `k ≥ 1`, `∂ₓ^−∂ₓ^+ : ker_{k+2}^r ∂ₓ^− → ker_k^r ∂ₓ^−` is
onto. -/
theorem lemma_3_4_i {r k : ℕ} (hr : r ≤ m + 1) (hk : 1 ≤ k) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k)
    (h : diracInnerOn univ P = 0) :
    ∃ P' ∈ gradePolynomials (m + 1) r, P' ∈ homogeneousCliffordSubmodule (m + 1) (k + 2) ∧
      diracInnerOn univ P' = 0 ∧ P = diracInnerOn univ (diracOuterOn univ P') :=
  exists_diracInner_diracOuter_eq (by omega) hr (Or.inr (by omega)) hPr hPk h

/-- **[Del10, Lemma 3.4 (ii)], p. 156**: for `k ≥ 1`, `∂ₓ^+∂ₓ^− : ker_{k+2}^r ∂ₓ^+ → ker_k^r ∂ₓ^+`
is onto. -/
theorem lemma_3_4_ii {r k : ℕ} (hk : 1 ≤ k) {P : CliffordPolynomial (m + 1)}
    (hPr : P ∈ gradePolynomials (m + 1) r) (hPk : P ∈ homogeneousCliffordSubmodule (m + 1) k)
    (h : diracOuterOn univ P = 0) :
    ∃ P' ∈ gradePolynomials (m + 1) r, P' ∈ homogeneousCliffordSubmodule (m + 1) (k + 2) ∧
      diracOuterOn univ P' = 0 ∧ P = diracOuterOn univ (diracInnerOn univ P') :=
  exists_diracOuter_diracInner_eq (by omega) (Or.inr (by omega)) hPr hPk h

/-! ### §4 -/

/-- **[Del10, §4], p. 156**: `Dₓ = ē₀∂ₓ`, and `D̄ₓDₓ = DₓD̄ₓ = Δₓ`. -/
theorem section_4_cauchyRiemann (P : CliffordPolynomial (m + 1)) :
    cauchyRiemann m P = (-e₀) • polynomialDirac P ∧
      (cauchyRiemann m (conjCauchyRiemann m P) = polynomialLaplacian P ∧
        conjCauchyRiemann m (cauchyRiemann m P) = polynomialLaplacian P) :=
  ⟨cauchyRiemann_eq P, cauchyRiemann_conjCauchyRiemann P⟩

/-- **[Del10, (4.2)], p. 156**: for `F = U + ē₀V`, `∂ₓF = 0 ⇔ DₓF = 0 ⇔`
`∂ₓ₀U + ∂_x̲V = 0` and `∂_x̲U + ∂ₓ₀V = 0`. -/
theorem equation_4_2 {U V : CliffordPolynomial (m + 1)} (hU : U ∈ spatialCoeffPolynomials m)
    (hV : V ∈ spatialCoeffPolynomials m) :
    (polynomialDirac (U + (-e₀) • V) = 0 ↔ cauchyRiemann m (U + (-e₀) • V) = 0) ∧
      (polynomialDirac (U + (-e₀) • V) = 0 ↔
        polyPartial 0 U + diracOn (spatialIndices m) V = 0 ∧
          diracOn (spatialIndices m) U + polyPartial 0 V = 0) :=
  ⟨(cauchyRiemann_eq_zero_iff _).symm, polynomialDirac_add_conjE0_smul_eq_zero_iff hU hV⟩

/-- **[Del10, §4], p. 157**: a conjugate harmonic pair is a pair of harmonic functions. -/
theorem section_4_conjugate_harmonic {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hV : V ∈ spatialCoeffPolynomials m)
    (h : polynomialDirac (U + (-e₀) • V) = 0) :
    polynomialLaplacian U = 0 ∧ polynomialLaplacian V = 0 :=
  polynomialLaplacian_eq_zero_of_conjugate hU hV h

/-- **[Del10, §4.1], p. 157**: the necessary condition: if `U + ē₀Ṽ ∈ MT⁺` with `U`
`ℝ^{(r,p,q)}_{0,m}`- and `Ṽ` `ℝ^{(r−1,p,q)}_{0,m}`-valued, then `∂_x̲^+U^{r+2q} = 0`. -/
theorem section_4_1_necessary {r p q : ℕ} {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hUg : U ∈ gmtPolynomials (m + 1) r p q)
    (hV : V ∈ spatialCoeffPolynomials m) (hVg : V ∈ gmtPolynomials (m + 1) ((r : ℤ) - 1) p q)
    (hW : polynomialDirac (U + (-e₀) • V) = 0) :
    diracOuterOn (spatialIndices m) (polyGradeProj (m + 1) (r + 2 * q) U) = 0 :=
  diracOuterOn_top_eq_zero_of_monogenic hU hUg hV hVg hW

/-- **[Del10, (4.6)–(4.7)], pp. 157–158**: for `m ≥ 1`, `U ∈ H(m + 1; k; ℝ^{(r,p,q)}_{0,m})` is
`∂ₓ₀H̃` for some `H̃ ∈ H(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m})`. -/
theorem equation_4_6 (hm : 1 ≤ m) {r : ℤ} {p q k : ℕ} {U : CliffordPolynomial (m + 1)}
    (hU : U ∈ harmonicGMTSubmodule m r p q k) :
    ∃ H ∈ harmonicGMTSubmodule m r p q (k + 1), polyPartial 0 H = U := by
  rw [harmonicGMTSubmodule_eq_inf_coordFilter] at hU ⊢
  obtain ⟨H, hH, hHf, hHU⟩ := exists_harmonic_polyPartial_zero_eq hm hU.1 hU.2
  exact ⟨H, ⟨hH, hHf⟩, hHU⟩

/-- **[Del10, (4.7)], p. 158**: for `m ≥ 1` and `f` homogeneous of degree `d` on `ℝ^m`, there is
exactly one homogeneous `s` of degree `d` with `Δ_x̲(x̲²s) = f` (the Fischer decomposition, [10]).
-/
theorem equation_4_7 (hm : 0 < m) {d : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m d) :
    ∃! u : CliffordPolynomial m, u ∈ homogeneousCliffordSubmodule m d ∧
      polynomialLaplacian (polynomialPosition (polynomialPosition u)) = f :=
  existsUnique_cliffordFischerCorrection hm hf

/-- **[Del10, (4.8)–(4.9) and Remark (1)], p. 158**: for `m ≥ 1`, `p < q`, `k ≥ 1` and
`U ∈ H₊(m + 1; k; ℝ^{(r,p,q)}_{0,m})` there is a harmonic potential
`H* ∈ H₊(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m})` with `∂ₓ₀H* = U` and
`W̃ = D̄ₓH* = U + ē₀Ṽ ∈ MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})`, `Ṽ = −∂_x̲H*`. -/
theorem equation_4_9 (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hk : 1 ≤ k)
    {U : CliffordPolynomial (m + 1)} (hU : U ∈ harmonicPlusGMTSubmodule m r p q k) :
    ∃ H ∈ harmonicPlusGMTSubmodule m r p q (k + 1), polyPartial 0 H = U ∧
      conjCauchyRiemann m H = U + (-e₀) • (-diracOn (spatialIndices m) H) ∧
      conjCauchyRiemann m H ∈ gmtMonogenicSubmodule (m + 1) r p q k := by
  obtain ⟨H, hH, hHU⟩ := exists_harmonicPotential hm hpq hk hU
  exact ⟨H, hH, hHU, by rw [conjCauchyRiemann_apply,
    hHU], (conjCauchyRiemann_mem_gmtMonogenic hH).2⟩

/-- **[Del10, Theorem 4.1], p. 159**: `U ∈ H(m + 1; k; ℝ^{(r,p,q)}_{0,m})` has a conjugate harmonic
`Ṽ ∈ H(m + 1; k; ℝ^{(r−1,p,q)}_{0,m})` iff `U ∈ H₊(m + 1; k; ℝ^{(r,p,q)}_{0,m})`. -/
theorem theorem_4_1 (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hk : 1 ≤ k)
    {U : CliffordPolynomial (m + 1)} (hU : U ∈ harmonicGMTSubmodule m r p q k) :
    (∃ V ∈ harmonicGMTSubmodule m ((r : ℤ) - 1) p q k,
      U + (-e₀) • V ∈ gmtMonogenicSubmodule (m + 1) r p q k) ↔
      U ∈ harmonicPlusGMTSubmodule m r p q k :=
  exists_conjugate_iff hm hpq hk hU

/-- **[Del10, Proposition 4.2 (i)], p. 159**: if `m + 1` is even and `r + 2q = m + 1`, or `m + 1` is
odd and `r + 2q = m`, then `H₊(m + 1; k; ℝ^{(r,p,q)}_{0,m}) = H(m + 1; k; ℝ^{(r,p,q)}_{0,m})`. -/
theorem proposition_4_2_i {r p q k : ℕ}
    (h : (Even (m + 1) ∧ r + 2 * q = m + 1) ∨ (Odd (m + 1) ∧ r + 2 * q = m)) :
    harmonicPlusGMTSubmodule m r p q k = harmonicGMTSubmodule m r p q k :=
  harmonicPlusGMTSubmodule_eq_of_le (by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega)

/-- **[Del10, Proposition 4.2 (ii)], p. 159**: `H₊(m + 1; k; ℝ⁺_{0,m}) = H(m + 1; k; ℝ⁺_{0,m})`,
`ℝ⁺_{0,m} = ℝ^{(0,0,[(m+1)/2])}_{0,m}`. -/
theorem proposition_4_2_ii (k : ℕ) :
    harmonicPlusGMTSubmodule m 0 0 ((m + 1) / 2) k = harmonicGMTSubmodule m 0 0 ((m + 1) / 2) k :=
  harmonicPlusGMTSubmodule_eq_of_le (by omega)

/-- **[Del10, Lemma 4.3], p. 160**: for `p < q`, `−1 ≤ r`, `r + 2q ≤ m + 1` and
`W ∈ P(m + 1; k) ⊗ ℝ^{(r,p,q)}_{0,m+1}`: `W ∈ MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})` iff `W = ∂ₓH` for
some `H ∈ H(m + 1; k + 1) ⊗ ℝ^{(r+1,p,q−1)}_{0,m+1}`. -/
theorem lemma_4_3 {r : ℤ} {p q k : ℕ} (hpq : p < q) (hr : -1 ≤ r) (hrq : r + 2 * q ≤ m + 1)
    {W : CliffordPolynomial (m + 1)} :
    W ∈ gmtMonogenicSubmodule (m + 1) r p q k ↔ ∃ H ∈ gmtPolynomials (m + 1) (r + 1) p (q - 1),
      H ∈ homogeneousHarmonicSubmodule (m + 1) (k + 1) ∧ polynomialDirac H = W :=
  mem_gmtMonogenic_iff_exists_harmonic (by omega) hpq hr (by push_cast; omega)

/-- **[Del10, Theorem 4.4], p. 161**: for `W ∈ P(m + 1; k) ⊗ ℝ^{(r,p,q)}_{0,m+1}`,
`W ∈ MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})` iff `W = D̄ₓL` for some
`L ∈ H₊(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m})`: `D̄ₓ` maps `H₊` onto `MT⁺`. -/
theorem theorem_4_4 (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hrq : r + 2 * q ≤ m + 1) (hk : 1 ≤ k)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtPolynomials (m + 1) r p q)
    (hWk : W ∈ homogeneousCliffordSubmodule (m + 1) k) :
    W ∈ gmtMonogenicSubmodule (m + 1) r p q k ↔
      ∃ L ∈ harmonicPlusGMTSubmodule m r p q (k + 1), W = conjCauchyRiemann m L :=
  mem_gmtMonogenic_iff_exists_conjCauchyRiemann hm hpq hrq hk hW hWk

/-- **[Del10, Proposition 4.5 (i)], p. 161**: if `m + 1` is even and `r + 2q = m + 1`, or `m + 1` is
odd and `r + 2q = m`, then
`D̄ₓ : H(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m}) → MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})` is onto. -/
theorem proposition_4_5_i (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q)
    (h : (Even (m + 1) ∧ r + 2 * q = m + 1) ∨ (Odd (m + 1) ∧ r + 2 * q = m)) (hk : 1 ≤ k)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtMonogenicSubmodule (m + 1) r p q k) :
    ∃ L ∈ harmonicGMTSubmodule m r p q (k + 1), conjCauchyRiemann m L = W :=
  conjCauchyRiemann_surjective_of_le hm hpq (by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega)
    (by rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> omega) hk hW

/-- **[Del10, Proposition 4.5 (ii)], p. 161**: `D̄ₓ : H(m + 1; k + 1; ℝ⁺_{0,m}) →
MT⁺(m + 1; k; ℝ⁺_{0,m+1})` is onto, `ℝ⁺ = ℝ^{(0,0,[(m+1)/2])}`. -/
theorem proposition_4_5_ii (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (m + 1) 0 0 ((m + 1) / 2) k) :
    ∃ L ∈ harmonicGMTSubmodule m 0 0 ((m + 1) / 2) (k + 1), conjCauchyRiemann m L = W :=
  conjCauchyRiemann_surjective_of_le (r := 0) (p := 0) (q := (m + 1) / 2) hm (by omega) (by omega)
    (by omega) hk hW

/-- **[Del10, Theorem 4.6], p. 162**: every `W_k ∈ MT⁺(m + 1; k; ℝ^{(r,p,q)}_{0,m+1})` is
`D̄ₓW_{k+1}` for some `W_{k+1} ∈ MT⁺(m + 1; k + 1; ℝ^{(r,p,q)}_{0,m+1})`. -/
theorem theorem_4_6 (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hrq : r + 2 * q ≤ m + 1) (hk : 1 ≤ k)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtMonogenicSubmodule (m + 1) r p q k) :
    ∃ W' ∈ gmtMonogenicSubmodule (m + 1) r p q (k + 1), W = conjCauchyRiemann m W' :=
  exists_primitive hm hpq hrq hk hW

/-! ### §5 -/

/-- **[Del10, §5.1], pp. 162–163**: `MT⁺(3; k; ℝ⁻_{0,3}) = MT⁺(3; k; ℝ⁺_{0,3}) e₀e₁e₂`. -/
theorem section_5_1 {k : ℕ} {Q : CliffordPolynomial 3} :
    Q ∈ gmtMonogenicSubmodule 3 1 0 1 k ↔
      ∃ P ∈ gmtMonogenicSubmodule 3 0 0 1 k, Q = polynomialRightMul (pseudoscalar 2) P :=
  mem_gmtMonogenic_three_odd_iff

/-- **[Del10, §5.1], p. 163** ([7]): `dim MT⁺(3; k; ℝ⁺_{0,3}) = 4(k + 1)`. -/
theorem section_5_1_dim (k : ℕ) :
    Module.finrank ℝ (gmtMonogenicSubmodule 3 0 0 1 k) = 4 * (k + 1) :=
  finrank_gmtMonogenic_three_even k

/-- **[Del10, (5.2)], p. 163**: `W_k ∈ MT⁺(4; k; ℝ⁺_{0,4})` is `U_k + ē₀V_k` with `U_k`, `V_k`
harmonic of degree `k`, `ℝ⁺_{0,3}`- and `ℝ⁻_{0,3}`-valued. -/
theorem equation_5_2 {k : ℕ} {W : CliffordPolynomial (3 + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (3 + 1) 0 0 2 k) :
    ∃ U ∈ harmonicGMTSubmodule 3 0 0 2 k, ∃ V ∈ harmonicGMTSubmodule 3 (0 - 1) 0 2 k,
      W = U + (-euclideanCliffordGenerator (0 : Fin (3 + 1))) • V :=
  exists_eq_add_conjE0_smul_of_harmonic hW.2 ((mem_homogeneousHarmonicSubmodule _).2
    ⟨((mem_homogeneousMonogenicSubmodule W).1 hW.1).1, by rw [PolynomialHarmonic, ← neg_eq_zero,
      ← polynomialDirac_sq, ((mem_homogeneousMonogenicSubmodule W).1 hW.1).2, polynomialDirac_zero]⟩)

/-- **[Del10, §5.2.1], p. 164**: `dim H(4; k) = (k + 1)²` and `dim H(4; k; ℝ⁺_{0,3}) = 4(k + 1)²`.
-/
theorem section_5_2_1_dims (k : ℕ) :
    Module.finrank ℝ (scalarHarmonicSubmodule 4 k) = (k + 1) ^ 2 ∧
      Module.finrank ℝ (harmonicGMTSubmodule 3 0 0 1 k) = 4 * (k + 1) ^ 2 :=
  ⟨finrank_scalarHarmonicSubmodule_four k, finrank_harmonicGMT_three_even k⟩

/-- **[Del10, (5.3)], p. 164**: lifts `S̃^{(j)}_{k+1}` with `∂ₓ₀S̃^{(j)}_{k+1} = S^{(j)}_k` of a
basis are linearly independent. -/
theorem equation_5_3 {ι : Type*} {S St : ι → MvPolynomial (Fin (3 + 1)) ℝ}
    (hS : LinearIndependent ℝ S) (hSt : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) :
    LinearIndependent ℝ St :=
  linearIndependent_of_pderiv_zero hS hSt

/-- **[Del10, Theorem 5.1 (i)], p. 165**: `dim MT⁺(4; k; ℝ⁺_{0,4}) = 4(k + 1)(k + 2)`. -/
theorem theorem_5_1_i (k : ℕ) :
    Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 0 0 2 k) = 4 * (k + 1) * (k + 2) :=
  finrank_gmtMonogenic_four_even k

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
        gmtMonogenicSubmodule (3 + 1) 0 0 2 k :=
  mtBasisFamily_even hS hSc hSt hSt0 hB hBm hBc

/-- **[Del10, §5.2.1, Remark (2)], p. 165**: `D̄ₓ : H(4; k + 1; ℝ⁺_{0,3}) → MT⁺(4; k; ℝ⁺_{0,4})` is
onto, and `dim {H_{k+1} ∈ H(4; k + 1; ℝ⁺_{0,3}) : D̄ₓH_{k+1} = 0} = 4(k + 2)`. -/
theorem remark_5_2_1_2 {k : ℕ} (hk : 1 ≤ k) :
    (∀ W ∈ gmtMonogenicSubmodule (3 + 1) 0 0 2 k,
      ∃ L ∈ harmonicGMTSubmodule 3 0 0 2 (k + 1), conjCauchyRiemann 3 L = W) ∧
    Module.finrank ℝ (harmonicGMTSubmodule 3 0 0 1 (k + 1) ⊓ LinearMap.ker (conjCauchyRiemann 3) :
      Submodule ℝ (CliffordPolynomial (3 + 1))) = 4 * (k + 2) :=
  ⟨fun _ hW => conjCauchyRiemann_surjective_of_le (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hk hW, finrank_harmonicGMT_three_even_inf_ker k⟩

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
        gmtMonogenicSubmodule (3 + 1) 2 0 1 k :=
  mtBasisFamily_bivector hk hS hSc hSt hSt0 hB hBm hBc

/-- **[Del10, Theorem 5.2 (ii)], p. 166**: `dim MT⁺(4; k; ℝ^{(2)}_{0,4} ⊕ ℝ^{(4)}_{0,4}) =
(k + 1)(3k + 7)`. -/
theorem theorem_5_2_ii {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 2 0 1 k) = (k + 1) * (3 * k + 7) :=
  finrank_gmtMonogenic_four_bivector hk

/-- **[Del10, §5.2.2, Remark], p. 166**: `D̄ₓ : H(4; k + 1; ℝ^{(2)}_{0,3}) →
MT⁺(4; k; ℝ^{(2)}_{0,4} ⊕ ℝ^{(4)}_{0,4})` is onto (`ℝ^{(4)}_{0,3} = 0`). -/
theorem remark_5_2_2 {k : ℕ} (hk : 1 ≤ k) {W : CliffordPolynomial (3 + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (3 + 1) 2 0 1 k) :
    ∃ L ∈ harmonicGMTSubmodule 3 2 0 1 (k + 1), conjCauchyRiemann 3 L = W :=
  conjCauchyRiemann_surjective_of_le (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk hW

/-- **[Del10, §5.2.3], p. 166**:
`ℝ^{(0)}_{0,4} ⊕ ℝ^{(2)}_{0,4} = (ℝ^{(2)}_{0,4} ⊕ ℝ^{(4)}_{0,4}) e_M`, on the monogenics: right
multiplication by `e_M` maps each space into the other. -/
theorem section_5_2_3 {k : ℕ} {W W' : CliffordPolynomial (3 + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (3 + 1) 2 0 1 k)
    (hW' : W' ∈ gmtMonogenicSubmodule (3 + 1) 0 0 1 k) :
    polynomialRightMul (pseudoscalar 3) W ∈ gmtMonogenicSubmodule (3 + 1) 0 0 1 k ∧
      polynomialRightMul (pseudoscalar 3) W' ∈ gmtMonogenicSubmodule (3 + 1) 2 0 1 k :=
  ⟨polynomialRightMul_pseudoscalar_mem_gmtMonogenic_four hW,
    polynomialRightMul_pseudoscalar_mem_gmtMonogenic_four' hW'⟩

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
        gmtMonogenicSubmodule (3 + 1) 0 0 1 k :=
  mtBasisFamily_scalarBivector hk hS hSc hSt hSt0 hB hBm hBc

/-- **[Del10, Theorem 5.3 (ii)], p. 166**: `dim MT⁺(4; k; ℝ^{(0)}_{0,4} ⊕ ℝ^{(2)}_{0,4}) =
(k + 1)(3k + 7)`. -/
theorem theorem_5_3_ii {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 0 0 1 k) = (k + 1) * (3 * k + 7) :=
  finrank_gmtMonogenic_four_scalarBivector hk

end CliffordAnalysis.Del10
