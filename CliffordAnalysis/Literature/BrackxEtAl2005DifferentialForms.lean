/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.MultivectorPoincare

/-!
# [BDS05]: Differential forms and/or multi-vector functions

F. Brackx, R. Delanghe and F. Sommen, "Differential forms and/or multi-vector functions,"
*Cubo* 7 (2005), no. 2, 139–169 (Zbl 1105.58002); read in the authors' LaTeX source and its PDF
(32 pp.), whose pages the docstrings give.  §1, pp. 1–3: introduction.  §2, pp. 3–7: multi-vector
functions, the system (I).  §3, pp. 8–12: differential forms, the system (II).  §4, pp. 12–21:
the identification, its first table (p. 13), the Hodge star, the Euler operator, the contractions
and inflations, Lemma 4.1, the de Witt basis, the fermionic Euler operators, the Lie derivative,
Lemma 4.2, Corollaries 4.3–4.9 and the completed table (p. 21).  §5, pp. 21–27:
Propositions 5.1–5.2, Lemmas 5.3–5.6, Corollary 5.7, Theorems 5.8–5.9, Remarks 5.10.  §6,
pp. 27–29: from the Euler operator to the Poincaré lemma, Remark 6.1.  §7, p. 30: differential
forms versus multivector functions.  References pp. 31–32.

The paper's results the library proves, each stated as the paper states it and proved by one
declaration of the library.  The setting: `ℝ^{m+1}` is `EuclideanPoint (m + 1)`, the indices
`0, …, m` are `Fin (m + 1)`, `ℝ_{0,m+1}` is `EuclideanCliffordAlgebra (m + 1)` with `e_A` the
monomials `euclideanCliffordMonomial`, `[·]_r` is `gradeProj`, `u · a`, `u ∧ a` are `vectorInner`,
`vectorOuter` and `a · u`, `a ∧ u` are `rightVectorInner`, `rightVectorOuter`.  Pointwise, `∂^−F`,
`∂^+F`, `F∂^−`, `F∂^+` are `smoothDiracInner`, `smoothDiracOuter`, `smoothRightDiracInner`,
`smoothRightDiracOuter`.  The smooth multi-vector functions `𝓔(Ω)` on an open `Ω` are
`multivectorOnZero Ω` (functions smooth on `Ω` and `0` off `Ω`), `𝓔_r(Ω)` those with
`IsMultivectorGrade r`; on them `multivectorCalculus hΩ` carries `∂^+ = d`, `∂^− = dStar`,
`∂ = hodgeDirac`, `∂̃ = hodgeDiracTilde`, `Δ = laplacian`, `Δ̃ = modLaplacian`, `E = euler`,
`−x · = eulerContract`, `−x ∧ = eulerInflate`, `∂^+⌋ = degreeOp`, `∂^−⌉ = codegreeOp`; `F∂̃`,
`F∂`, `F^*` are `mvRightTilde`, `mvRightDirac`, `mvInvolute`.  The smooth forms `⋀(Ω)` are
`Finset (Fin (m + 1)) → smoothOnZero Ω` (`ω = ∑_A ω_A dx^A`), `⋀^r(Ω)` those with
`IsFormDegree r`; `dxʲ ∧`, `∂_{xⱼ}⌋` are `formWedge j`, `formContract j`, `dxʲ • = −∂_{xⱼ}⌋`, and
`smoothFormCalculus hΩ` carries `d`, `d*`, `D`, `D̃`, `Δ`, `Δ̃`, `E`, `E⌋`, `E⌉`, `d⌋`, `d*⌉`, `𝓛_E`,
`𝓛*_E` under the same names.  The identification `ω ↦ ∑_A ω_A e_A` is `formMultivectorEquiv Ω`.
The polynomial forms `Φ` of §6 are `Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ` with
`polyCalculus`, `Φ_k^r` is `IsPolyFormComponent k r`, `𝓛_E^{−1}`, `𝓛*_E^{−1}` are `lieEulerInv`,
`lieEulerStarInv`.

Where the formal statement departs from the paper:

* "contractible to a point" (Lemmas 5.3–5.6, Corollary 5.7, Theorems 5.8–5.9, Remarks 5.10, the
  classical (dual) Poincaré lemma of §3) is read as smoothly contractible
  (`IsSmoothlyContractible`): a contraction `H` of `Ω` onto a point that is `C^∞` on an open set
  containing `[0, 1] × Ω`;
* the Laplacian is onto `𝓔_r(Ω)` for `m ≥ 1` (Proposition 5.2, the paper's appeal to [Treves]);
* the operators act on `𝓔(Ω)` and `⋀(Ω)` as endomorphisms, `D = d + d*` and `∂ = ∂^+ + ∂^−` by
  definition; products of operators (`∂∂̃`, `dd*`, …) are compositions, `∂F_r^*∂̃` is read
  `∂(F_r^*∂̃)`;
* the sign `σ` of the Hodge star (the signature of the permutation `(Aᶜ, A)`) is `(−1)` to the
  number of its inversions (`complementSign`); the positions `k` of `(−1)ᵏ` in the formulas for
  `eⱼ · e_A`, `dxʲ • dx^A`, `∂_{xⱼ}⌋dx^A` are `#{a ∈ A : a < j} + 1` (`wedgeSign`);
* "homogeneous of degree `k`" (Corollaries 4.5, 4.9) is `F(tx) = tᵏF(x)` for `t > 0`, `x, tx ∈ Ω`;
* Corollary 5.7 (i) is stated for `r < m + 1`, (ii) for `r ≥ 1`, the ranges of the lemmas its proof
  uses (at `r = m + 1`, resp. `r = 0`, the image is `0` while the kernel holds the constants);
  (iii) for every `r`;
* §6: the decomposition `Φ = ⨁ Φ_k^r` runs over `0 ≤ r ≤ m + 1` (the paper writes `r ≥ 1`);
  `𝓛_E^{−1}` divides the coefficient of `x^α dx^A` by `|α| + #A` and is `0` on the constants (where
  `𝓛_E` vanishes), so `𝓛_E^{−1}𝓛_E = 𝓛_E𝓛_E^{−1} = 1` on the forms without constant scalar part;
  "real-analytic in a ball `B(0, R)` centred at `0`" is read with `R` the radius of the power
  series of the coefficients at `0` (`HasFPowerSeriesOnBall`), on which the homogeneous expansion
  converges (the printed claim that it converges on any ball of analyticity is refuted:
  `section_6_analytic_printed`); the series `∑ₖ (k + r)^{−1}ω_k^r` is shown to converge to the ray
  integral `∫₀¹ t^{r−1}ω(tx) dt`, whose derived series are not needed;
* Remark 6.1 (iii) and (iv) are stated for the forms without constant `n`-form part (on
  `dx⁰ ∧ ⋯ ∧ dx^m`, where `𝓛*_E` vanishes, (iii) fails as printed:
  `remark_6_1_iii_printed`);
* notational slips read as intended: `dxⁱ ∧ dxⁱ = 0` for `i = 0, …, m` (the paper: `m + 1`), the
  entry `d*⌋` of the completed table for `d*⌉`, `𝓔_k^r` for `φ_k^r` in Remark 6.1 (i), `ω^r` for
  `ω_k^r` in Corollary 4.5 (i), `ã` for the main involution in the de Witt basis.

Errata, refuted in the library: the first-step definition of `d*` on p. 9
(`section_3_dStar_printed`); two entries of the completed table on p. 21
(`table_2_euler_sum_printed`, `table_2_inflation_printed`); the four "iff" claims after
Proposition 5.2 on p. 22 (`proposition_5_1_remark_d_printed`, …); the convergence of the
homogeneous expansion on the ball of analyticity on p. 28 (`section_6_analytic_printed`);
Remark 6.1 (iii) on p. 29.

Each declaration's docstring gives the page. This file is [BDS05]'s reference key:
`references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.BDS05

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))

/-! ### §1: Introduction -/

/-- **[BDS05, §1], p. 1**: `d(dω) = 0`. -/
theorem section_1_dd {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).d * (smoothFormCalculus hΩ).d = 0 :=
  (smoothFormCalculus hΩ).d_mul_d

/-! ### §2: Multi-vector functions -/

/-- **[BDS05, §2], p. 4**: `eⱼ · e_A = ∑ₖ (−1)ᵏ δ_{j iₖ} e_{A∖{iₖ}}`. -/
theorem section_2_inner (j : Fin (m + 1)) (A : Finset (Fin (m + 1))) :
    vectorInner (standardBasisVector j) (euclideanCliffordMonomial (m + 1) A) =
      if j ∈ A then (-wedgeSign j (A.erase j)) • euclideanCliffordMonomial (m + 1) (A.erase j)
      else 0 :=
  vectorInner_gen_monomial_eq j A

/-- **[BDS05, §2], p. 4**: `eⱼ ∧ e_A = eⱼ ∧ e_{i₁} ∧ ⋯ ∧ e_{iᵣ}` for `j ∉ A`, `0` for `j ∈ A`. -/
theorem section_2_outer (j : Fin (m + 1)) (A : Finset (Fin (m + 1))) :
    vectorOuter (standardBasisVector j) (euclideanCliffordMonomial (m + 1) A) =
      if j ∈ A then 0 else wedgeSign j A • euclideanCliffordMonomial (m + 1) (insert j A) :=
  vectorOuter_gen_monomial_eq j A

/-- **[BDS05, §2], p. 4**: `eⱼ e_A = eⱼ · e_A + eⱼ ∧ e_A`, and `u v = u · v + u ∧ v`. -/
theorem section_2_product (u : Fin (m + 1) → ℝ) (a : EuclideanCliffordAlgebra (m + 1)) :
    vectorInner u a + vectorOuter u a = ιₘ u * a :=
  vectorInner_add_vectorOuter u a

/-- **[BDS05, §2], p. 4**: `a = ∑_{r=0}^{m+1} [a]_r`. -/
theorem section_2_grades (a : EuclideanCliffordAlgebra (m + 1)) :
    ∑ r ∈ Finset.range (m + 1 + 1), gradeProj (m + 1) r a = a :=
  sum_gradeProj a

/-- **[BDS05, §2], p. 4**: `u · v_r = [u v_r]_{r−1}`, `u ∧ v_r = [u v_r]_{r+1}`. -/
theorem section_2_inner_outer_grades (u : Fin (m + 1) → ℝ) {r : ℕ}
    {v : EuclideanCliffordAlgebra (m + 1)} (hv : v ∈ euclideanGrade (m + 1) r) :
    gradeProj (m + 1) (r - 1) (ιₘ u * v) = vectorInner u v ∧
      gradeProj (m + 1) (r + 1) (ιₘ u * v) = vectorOuter u v :=
  gradeProj_ι_mul u hv

/-- **[BDS05, §2], p. 4**: `u · v_r = ½(u v_r − (−1)^r v_r u)`. -/
theorem section_2_inner_formula (u : Fin (m + 1) → ℝ) {r : ℕ}
    {v : EuclideanCliffordAlgebra (m + 1)} (hv : v ∈ euclideanGrade (m + 1) r) :
    vectorInner u v = (2⁻¹ : ℝ) • (ιₘ u * v) + (-(2⁻¹ : ℝ) * (-1) ^ r) • (v * ιₘ u) :=
  vectorInner_eq_of_mem_euclideanGrade u hv

/-- **[BDS05, §2], p. 4**: `u ∧ v_r = ½(u v_r + (−1)^r v_r u)`. -/
theorem section_2_outer_formula (u : Fin (m + 1) → ℝ) {r : ℕ}
    {v : EuclideanCliffordAlgebra (m + 1)} (hv : v ∈ euclideanGrade (m + 1) r) :
    vectorOuter u v = (2⁻¹ : ℝ) • (ιₘ u * v) + ((2⁻¹ : ℝ) * (-1) ^ r) • (v * ιₘ u) :=
  vectorOuter_eq_of_mem_euclideanGrade u hv

/-- **[BDS05, §2], p. 5**: `∂F_r = ∑ⱼ eⱼ · ∂ⱼF_r + ∑ⱼ eⱼ ∧ ∂ⱼF_r`. -/
theorem section_2_dirac_split (F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (x : EuclideanPoint (m + 1)) :
    smoothDiracInner F x + smoothDiracOuter F x = smoothDirac F x :=
  smoothDiracInner_add_smoothDiracOuter F x

/-- **[BDS05, §2], p. 5**: `F_r∂ = ∑ⱼ ∂ⱼF_r · eⱼ + ∑ⱼ ∂ⱼF_r ∧ eⱼ`. -/
theorem section_2_right_dirac_split (F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1))
    (x : EuclideanPoint (m + 1)) :
    smoothRightDiracInner F x + smoothRightDiracOuter F x = smoothRightDirac F x :=
  smoothRightDiracInner_add_smoothRightDiracOuter F x

/-- **[BDS05, §2], p. 5**: `[∂F_r]_{r−1} = ∑ⱼ eⱼ · ∂ⱼF_r`, `[∂F_r]_{r+1} = ∑ⱼ eⱼ ∧ ∂ⱼF_r`. -/
theorem section_2_grade_parts {F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade (m + 1) r) (x : EuclideanPoint (m + 1)) :
    gradeProj (m + 1) (r - 1) (smoothDirac F x) = smoothDiracInner F x ∧
      gradeProj (m + 1) (r + 1) (smoothDirac F x) = smoothDiracOuter F x :=
  gradeProj_smoothDirac hF x

/-- **[BDS05, §2], p. 5**: `[F_r∂]_{r−1} = ∑ⱼ ∂ⱼF_r · eⱼ`, `[F_r∂]_{r+1} = ∑ⱼ ∂ⱼF_r ∧ eⱼ`. -/
theorem section_2_right_grade_parts {F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade (m + 1) r) (x : EuclideanPoint (m + 1)) :
    gradeProj (m + 1) (r - 1) (smoothRightDirac F x) = smoothRightDiracInner F x ∧
      gradeProj (m + 1) (r + 1) (smoothRightDirac F x) = smoothRightDiracOuter F x :=
  gradeProj_smoothRightDirac hF x

/-- **[BDS05, §2], p. 5**: `∑ⱼ eⱼ · ∂ⱼF_r = (−1)^{r+1} ∑ⱼ ∂ⱼF_r · eⱼ`. -/
theorem section_2_inner_sign {F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade (m + 1) r) (x : EuclideanPoint (m + 1)) :
    smoothDiracInner F x = ((-1 : ℝ) ^ (r + 1)) • smoothRightDiracInner F x :=
  smoothDiracInner_eq_smoothRightDiracInner hF x

/-- **[BDS05, §2], p. 5**: `∑ⱼ eⱼ ∧ ∂ⱼF_r = (−1)^r ∑ⱼ ∂ⱼF_r ∧ eⱼ`. -/
theorem section_2_outer_sign {F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade (m + 1) r) (x : EuclideanPoint (m + 1)) :
    smoothDiracOuter F x = ((-1 : ℝ) ^ r) • smoothRightDiracOuter F x :=
  smoothDiracOuter_eq_smoothRightDiracOuter hF x

/-- **[BDS05, §2, (I)], p. 6**: for an `r`-vector function, left and right monogenicity coincide,
and both are `∂^−F_r = 0`, `∂^+F_r = 0`. -/
theorem system_I {F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)} {r : ℕ}
    (hF : ∀ y, F y ∈ euclideanGrade (m + 1) r) (x : EuclideanPoint (m + 1)) :
    (smoothDirac F x = 0 ↔ smoothRightDirac F x = 0) ∧
      (smoothDirac F x = 0 ↔ smoothDiracInner F x = 0 ∧ smoothDiracOuter F x = 0) :=
  smoothDirac_eq_zero_iff_smoothRightDirac_eq_zero hF x

/-- **[BDS05, §2], p. 6**: `F` is monogenic iff `F_E` and `F_O` are. -/
theorem section_2_even_odd {F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    {x : EuclideanPoint (m + 1)} (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    smoothDirac F x = 0 ↔ smoothDirac (fun y => parityProj (m + 1) 0 (F y)) x = 0 ∧
      smoothDirac (fun y => parityProj (m + 1) 1 (F y)) x = 0 :=
  smoothDirac_eq_zero_iff_even_odd hF

/-- **[BDS05, §2], p. 6**: on `𝓔(Ω)`, `∂ = ∂^+ + ∂^−` is the Dirac operator `∑ⱼ eⱼ∂ⱼ`. -/
theorem section_2_dirac {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) (F : multivectorOnZero Ω)
    {x : EuclideanPoint (m + 1)} (hx : x ∈ Ω) :
    (((multivectorCalculus hΩ).hodgeDirac F : multivectorOnZero Ω) :
      EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x =
      smoothDirac (F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x :=
  multivectorCalculus_hodgeDirac_apply hΩ F hx

/-- **[BDS05, §2], p. 6**: `∂² = −Δ`. -/
theorem section_2_laplace {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (multivectorCalculus hΩ).hodgeDirac * (multivectorCalculus hΩ).hodgeDirac =
        (multivectorCalculus hΩ).d * (multivectorCalculus hΩ).dStar +
          (multivectorCalculus hΩ).dStar * (multivectorCalculus hΩ).d ∧
      (multivectorCalculus hΩ).hodgeDirac * (multivectorCalculus hΩ).hodgeDirac =
        -(multivectorCalculus hΩ).laplacian :=
  (multivectorCalculus hΩ).hodgeDirac_mul_self

/-- **[BDS05, §2], p. 6**: `Δ` is the Laplacian. -/
theorem section_2_laplacian {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (F : multivectorOnZero Ω) {x : EuclideanPoint (m + 1)} (hx : x ∈ Ω) :
    (((multivectorCalculus hΩ).laplacian F : multivectorOnZero Ω) :
      EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x =
      smoothLaplacian (F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x :=
  multivectorCalculus_laplacian_apply hΩ F hx

/-- **[BDS05, §2], p. 7**: `(∂^+)² = 0`. -/
theorem section_2_dPlus_sq {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (multivectorCalculus hΩ).d * (multivectorCalculus hΩ).d = 0 :=
  (multivectorCalculus hΩ).d_mul_d

/-- **[BDS05, §2], p. 7**: `(∂^−)² = 0`. -/
theorem section_2_dMinus_sq {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (multivectorCalculus hΩ).dStar * (multivectorCalculus hΩ).dStar = 0 :=
  (multivectorCalculus hΩ).dStar_mul_dStar

/-- **[BDS05, §2], p. 7**: `−Δ = ∂^−∂^+ + ∂^+∂^−`. -/
theorem section_2_neg_laplace {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (multivectorCalculus hΩ).d * (multivectorCalculus hΩ).dStar +
      (multivectorCalculus hΩ).dStar * (multivectorCalculus hΩ).d = -(multivectorCalculus hΩ).laplacian :=
  (multivectorCalculus hΩ).d_mul_dStar_add_dStar_mul_d

/-- **[BDS05, §2], p. 7**: `∂̃F_r = 0` iff `F_r` is monogenic. -/
theorem section_2_tilde {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).hodgeDiracTilde F = 0 ↔ (multivectorCalculus hΩ).hodgeDirac F = 0 :=
  hodgeDiracTilde_eq_zero_iff hΩ hF

/-- **[BDS05, §2], p. 7**: `F_r∂̃ = 0` iff `F_r` is monogenic. -/
theorem section_2_right_tilde {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    mvRightTilde Ω hΩ F = 0 ↔ (multivectorCalculus hΩ).hodgeDirac F = 0 :=
  mvRightTilde_eq_zero_iff hΩ hF

/-- **[BDS05, §2], p. 7**: `∂∂̃ = ∂^−∂^+ − ∂^+∂^− = Δ̃`. -/
theorem section_2_dirac_tilde {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (multivectorCalculus hΩ).hodgeDirac * (multivectorCalculus hΩ).hodgeDiracTilde =
      (multivectorCalculus hΩ).modLaplacian :=
  (multivectorCalculus hΩ).hodgeDirac_mul_hodgeDiracTilde

/-- **[BDS05, §2], p. 7**: `∂̃∂ = ∂^+∂^− − ∂^−∂^+ = −Δ̃`. -/
theorem section_2_tilde_dirac {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (multivectorCalculus hΩ).hodgeDiracTilde * (multivectorCalculus hΩ).hodgeDirac =
      -(multivectorCalculus hΩ).modLaplacian :=
  (multivectorCalculus hΩ).hodgeDiracTilde_mul_hodgeDirac

/-- **[BDS05, §2], p. 7**: `∂̃∂̃ = −∂^+∂^− − ∂^−∂^+ = Δ`. -/
theorem section_2_tilde_tilde {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (multivectorCalculus hΩ).hodgeDiracTilde * (multivectorCalculus hΩ).hodgeDiracTilde =
        -((multivectorCalculus hΩ).d * (multivectorCalculus hΩ).dStar) -
          (multivectorCalculus hΩ).dStar * (multivectorCalculus hΩ).d ∧
      (multivectorCalculus hΩ).hodgeDiracTilde * (multivectorCalculus hΩ).hodgeDiracTilde =
        (multivectorCalculus hΩ).laplacian :=
  (multivectorCalculus hΩ).hodgeDiracTilde_mul_self

/-- **[BDS05, §2], p. 7**: the modified Laplacian `Δ̃` keeps the order. -/
theorem section_2_modLaplacian {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    IsMultivectorGrade r ((multivectorCalculus hΩ).modLaplacian F) :=
  hF.modLaplacian hΩ

/-- **[BDS05, §2], p. 7**: `∂F_r = F_r^*∂̃`, `∂̃F_r = F_r^*∂`. -/
theorem section_2_involution {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).hodgeDirac F = mvRightTilde Ω hΩ (mvInvolute Ω F) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde F = mvRightDirac Ω hΩ (mvInvolute Ω F) :=
  hodgeDirac_eq_mvRightTilde_mvInvolute hΩ hF

/-- **[BDS05, §2], p. 7**: `−ΔF_r = ∂∂F_r = ∂F_r^*∂̃ = (−1)^r ∂F_r∂̃`. -/
theorem section_2_involution_laplace {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    -(multivectorCalculus hΩ).laplacian F =
        (multivectorCalculus hΩ).hodgeDirac ((multivectorCalculus hΩ).hodgeDirac F) ∧
      (multivectorCalculus hΩ).hodgeDirac ((multivectorCalculus hΩ).hodgeDirac F) =
        (multivectorCalculus hΩ).hodgeDirac (mvRightTilde Ω hΩ (mvInvolute Ω F)) ∧
      (multivectorCalculus hΩ).hodgeDirac (mvRightTilde Ω hΩ (mvInvolute Ω F)) =
        ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDirac (mvRightTilde Ω hΩ F) :=
  neg_laplacian_eq_involute hΩ hF

/-- **[BDS05, §2], p. 7**: `ΔF_r = ∂̃∂̃F_r = ∂̃F_r^*∂ = (−1)^r ∂̃F_r∂`. -/
theorem section_2_involution_laplace_tilde {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    {r : ℕ} {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).laplacian F =
        (multivectorCalculus hΩ).hodgeDiracTilde ((multivectorCalculus hΩ).hodgeDiracTilde F) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde ((multivectorCalculus hΩ).hodgeDiracTilde F) =
        (multivectorCalculus hΩ).hodgeDiracTilde (mvRightDirac Ω hΩ (mvInvolute Ω F)) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde (mvRightDirac Ω hΩ (mvInvolute Ω F)) =
        ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDiracTilde (mvRightDirac Ω hΩ F) :=
  laplacian_eq_involute hΩ hF

/-- **[BDS05, §2], p. 7**: `Δ̃F_r = ∂∂̃F_r = ∂F_r^*∂ = (−1)^r ∂F_r∂`. -/
theorem section_2_involution_modLaplace {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    {r : ℕ} {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).modLaplacian F =
        (multivectorCalculus hΩ).hodgeDirac ((multivectorCalculus hΩ).hodgeDiracTilde F) ∧
      (multivectorCalculus hΩ).hodgeDirac ((multivectorCalculus hΩ).hodgeDiracTilde F) =
        (multivectorCalculus hΩ).hodgeDirac (mvRightDirac Ω hΩ (mvInvolute Ω F)) ∧
      (multivectorCalculus hΩ).hodgeDirac (mvRightDirac Ω hΩ (mvInvolute Ω F)) =
        ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDirac (mvRightDirac Ω hΩ F) :=
  modLaplacian_eq_involute hΩ hF

/-- **[BDS05, §2], p. 7**: `−Δ̃F_r = ∂̃∂F_r = ∂̃F_r^*∂̃ = (−1)^r ∂̃F_r∂̃`. -/
theorem section_2_involution_neg_modLaplace {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    {r : ℕ} {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    -(multivectorCalculus hΩ).modLaplacian F =
        (multivectorCalculus hΩ).hodgeDiracTilde ((multivectorCalculus hΩ).hodgeDirac F) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde ((multivectorCalculus hΩ).hodgeDirac F) =
        (multivectorCalculus hΩ).hodgeDiracTilde (mvRightTilde Ω hΩ (mvInvolute Ω F)) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde (mvRightTilde Ω hΩ (mvInvolute Ω F)) =
        ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDiracTilde (mvRightTilde Ω hΩ F) :=
  neg_modLaplacian_eq_involute hΩ hF

/-! ### §3: Differential forms -/

/-- **[BDS05, §3], p. 8**: `dxⁱ ∧ dxⁱ = 0`. -/
theorem section_3_wedge_sq {S : Type*} [AddCommGroup S] [Module ℝ S] (i : Fin (m + 1)) :
    (formWedge i : Module.End ℝ (Finset (Fin (m + 1)) → S)) * formWedge i = 0 :=
  formWedge_mul_self i

/-- **[BDS05, §3], p. 8**: `dxⁱ ∧ dxʲ + dxʲ ∧ dxⁱ = 0`, `i ≠ j`. -/
theorem section_3_wedge_anticomm {S : Type*} [AddCommGroup S] [Module ℝ S] {i j : Fin (m + 1)}
    (hij : i ≠ j) :
    (formWedge i : Module.End ℝ (Finset (Fin (m + 1)) → S)) * formWedge j =
      -(formWedge j * formWedge i) :=
  formWedge_anticomm hij

/-- **[BDS05, §3], p. 9**: `d(∑_A ω_A dx^A) = ∑_A ∑ⱼ ∂ⱼω_A dxʲ ∧ dx^A`, coefficientwise. -/
theorem section_3_d {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) (B : Finset (Fin (m + 1))) :
    (smoothWeyl hΩ).formCalculus.d w B = ∑ i, if i ∈ B then
      wedgeSign i (B.erase i) • (smoothWeyl hΩ).D i (w (B.erase i)) else 0 :=
  (smoothWeyl hΩ).d_apply w B

/-- **[BDS05, §3], p. 9**, the first step of the definition of `d*` **as printed**, refuted:
`d*(ω_A dx^A) = ∑_{j=1}^r (−1)ʲ ∂_{x_j} ω_A dx^{A∖{i_j}}` reads `d*(ω dx⁰) = −∂_{x₁}ω` on `ℝ²`,
false for `ω = x₀`. -/
theorem section_3_dStar_printed :
    ¬ ∀ f : smoothOnZero (Set.univ : Set (Fin 2 → ℝ)),
      (smoothFormCalculus isOpen_univ).dStar (Pi.single {0} f) =
        -Pi.single ∅ (smoothOnZeroPartial Set.univ isOpen_univ 1 f) :=
  not_forall_dStar_single_printed

/-- **[BDS05, §3], pp. 9 and 12**: `d*(ω_B dx^B) = ∑ₖ (−1)ᵏ ∂_{x_{iₖ}}ω_B dx^{B∖{iₖ}}`. -/
theorem section_3_dStar {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (B : Finset (Fin (m + 1))) (f : smoothOnZero Ω) :
    (smoothFormCalculus hΩ).dStar (Pi.single B f) =
      ∑ i ∈ B, Pi.single (B.erase i) (-(wedgeSign i (B.erase i)) • smoothOnZeroPartial Ω hΩ i f) :=
  dStar_single hΩ B f

/-- **[BDS05, §3], p. 10**: `d*(d*ω) = 0`. -/
theorem section_3_dStar_sq {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).dStar * (smoothFormCalculus hΩ).dStar = 0 :=
  (smoothFormCalculus hΩ).dStar_mul_dStar

/-- **[BDS05, §3, (II)], p. 10**, the Hodge–de Rham system: `Dω^r = 0` iff `dω^r = 0` and
`d*ω^r = 0`. -/
theorem system_II {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w) :
    (smoothFormCalculus hΩ).hodgeDirac w = 0 ↔
      (smoothFormCalculus hΩ).d w = 0 ∧ (smoothFormCalculus hΩ).dStar w = 0 :=
  form_hodgeDirac_eq_zero_iff_and hΩ hw

/-- **[BDS05, §3], p. 10**: `D² = (d + d*)² = dd* + d*d = −Δ`. -/
theorem section_3_D_sq {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).hodgeDirac * (smoothFormCalculus hΩ).hodgeDirac =
        (smoothFormCalculus hΩ).d * (smoothFormCalculus hΩ).dStar +
          (smoothFormCalculus hΩ).dStar * (smoothFormCalculus hΩ).d ∧
      (smoothFormCalculus hΩ).hodgeDirac * (smoothFormCalculus hΩ).hodgeDirac =
        -(smoothFormCalculus hΩ).laplacian :=
  (smoothFormCalculus hΩ).hodgeDirac_mul_self

/-- **[BDS05, §3], p. 10**: a harmonic form satisfies `Δω^r = 0`. -/
theorem section_3_harmonic {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (h : (smoothWeyl hΩ).formCalculus.hodgeDirac w = 0) :
    (smoothWeyl hΩ).formCalculus.laplacian w = 0 :=
  (smoothWeyl hΩ).laplacian_eq_zero_of_hodgeDirac h

/-- **[BDS05, §3], p. 12**: `dxʲ • dx^A = ∑ₖ (−1)ᵏ δ_{j iₖ} dx^{A∖{iₖ}}`, the inner product being
`−∂_{xⱼ}⌋`. -/
theorem section_3_inner {S : Type*} [AddCommGroup S] [Module ℝ S] (j : Fin (m + 1))
    (A : Finset (Fin (m + 1))) (f : S) :
    formContract j (Pi.single A f) =
      Pi.single (A.erase j) (if j ∈ A then wedgeSign j (A.erase j) • f else 0) := by
  rw [formContract_single]; split_ifs <;> simp

/-- **[BDS05, §3], p. 12**: `D = d + d* = ∑ⱼ (Dxʲ ∨)∂ⱼ`, `Dxʲ ∨ = dxʲ • + dxʲ ∧`. -/
theorem section_3_vee {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).hodgeDirac =
      ∑ j, (-(smoothFormCalculus hΩ).C j + (smoothFormCalculus hΩ).W j) * (smoothFormCalculus hΩ).D j :=
  (smoothFormCalculus hΩ).hodgeDirac_eq_sum

/-! ### §4: The identification -/

/-- **[BDS05, §4, the table], p. 13**: `ω^r = ∑_A f_A dx^A ↦ F_r = ∑_A f_A e_A`. -/
theorem table_1_forms {Ω : Set (EuclideanPoint (m + 1))}
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) (x : EuclideanPoint (m + 1)) :
    ((formMultivectorEquiv Ω w : multivectorOnZero Ω) :
      EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x =
      ∑ A, ((w A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) x •
        euclideanCliffordMonomial (m + 1) A :=
  formMultivectorEquiv_apply w x

/-- **[BDS05, §4, the table], p. 13**: `r`-forms are `r`-vector functions. -/
theorem table_1_degree {Ω : Set (EuclideanPoint (m + 1))} {r : ℕ}
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    IsMultivectorGrade r (formMultivectorEquiv Ω w) ↔ IsFormDegree r w :=
  isMultivectorGrade_formMultivectorEquiv_iff w

/-- **[BDS05, §4, the table], p. 13**: `dxʲ ∧ ↔ eⱼ ∧`. -/
theorem table_1_wedge {Ω : Set (EuclideanPoint (m + 1))} (j : Fin (m + 1))
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    formMultivectorEquiv Ω (formWedge j w) = mvWedge Ω j (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_formWedge j w

/-- **[BDS05, §4, the table], p. 13**: `dxʲ • = −∂_{xⱼ}⌋ ↔ eⱼ ·`. -/
theorem table_1_inner {Ω : Set (EuclideanPoint (m + 1))} (j : Fin (m + 1))
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    formMultivectorEquiv Ω (formContract j w) = -mvInner Ω j (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_formContract j w

/-- **[BDS05, §4, the table], p. 13**: `d ↔ ∂^+`. -/
theorem table_1_d {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.d w) =
      (multivectorCalculus hΩ).d (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_d hΩ w

/-- **[BDS05, §4, the table], p. 13**: `d* ↔ ∂^−`. -/
theorem table_1_dStar {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.dStar w) =
      (multivectorCalculus hΩ).dStar (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_dStar hΩ w

/-- **[BDS05, §4, the table], p. 13**: `D = d + d* ↔ ∂ = ∂^+ + ∂^−`. -/
theorem table_1_D {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.hodgeDirac w) =
      (multivectorCalculus hΩ).hodgeDirac (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_hodgeDirac hΩ w

/-- **[BDS05, §4, the table], p. 13**: `ω^r` harmonic `↔ F_r` monogenic. -/
theorem table_1_harmonic {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    (smoothFormCalculus hΩ).hodgeDirac w = 0 ↔
      (multivectorCalculus hΩ).hodgeDirac (formMultivectorEquiv Ω w) = 0 :=
  form_hodgeDirac_eq_zero_iff hΩ w

/-- **[BDS05, §4, the table], p. 13**: `D̃ = d − d* ↔ ∂̃ = ∂^+ − ∂^−`. -/
theorem table_1_D_tilde {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.hodgeDiracTilde w) =
      (multivectorCalculus hΩ).hodgeDiracTilde (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_hodgeDiracTilde hΩ w

/-- **[BDS05, §4, the table], p. 13**: `Δ ↔ Δ`. -/
theorem table_1_laplacian {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.laplacian w) =
      (multivectorCalculus hΩ).laplacian (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_laplacian hΩ w

/-- **[BDS05, §4, the table], p. 13**: `D̃² = (d − d*)² = −dd* − d*d = Δ`. -/
theorem table_1_D_tilde_sq {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).hodgeDiracTilde * (smoothFormCalculus hΩ).hodgeDiracTilde =
        -((smoothFormCalculus hΩ).d * (smoothFormCalculus hΩ).dStar) -
          (smoothFormCalculus hΩ).dStar * (smoothFormCalculus hΩ).d ∧
      (smoothFormCalculus hΩ).hodgeDiracTilde * (smoothFormCalculus hΩ).hodgeDiracTilde =
        (smoothFormCalculus hΩ).laplacian :=
  (smoothFormCalculus hΩ).hodgeDiracTilde_mul_self

/-- **[BDS05, §4, the table], p. 13**: `DD̃ = d*d − dd* = Δ̃`. -/
theorem table_1_D_D_tilde {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).hodgeDirac * (smoothFormCalculus hΩ).hodgeDiracTilde =
      (smoothFormCalculus hΩ).modLaplacian :=
  (smoothFormCalculus hΩ).hodgeDirac_mul_hodgeDiracTilde

/-- **[BDS05, §4, the table], p. 13**: `D̃D = −Δ̃`. -/
theorem table_1_D_tilde_D {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).hodgeDiracTilde * (smoothFormCalculus hΩ).hodgeDirac =
      -(smoothFormCalculus hΩ).modLaplacian :=
  (smoothFormCalculus hΩ).hodgeDiracTilde_mul_hodgeDirac

/-- **[BDS05, §4], p. 14**: `*dx^A = σ dx^{Aᶜ}`, `σ` the signature of `(Aᶜ, A)`. -/
theorem section_4_hodge_star {S : Type*} [AddCommGroup S] [Module ℝ S] (A : Finset (Fin (m + 1)))
    (f : S) : formHodgeStar (Pi.single A f) = Pi.single Aᶜ (complementSign A • f) :=
  formHodgeStar_single A f

/-- **[BDS05, §4], p. 14**: `*e_A = (−1)^r e_M e_A^†`: `σ e_{Aᶜ} = (−1)^{#A} e_M e_A^†`. -/
theorem section_4_hodge_star_clifford (A : Finset (Fin (m + 1))) :
    complementSign A • euclideanCliffordMonomial (m + 1) Aᶜ =
      ((-1 : ℝ) ^ A.card) • (euclideanCliffordMonomial (m + 1) Finset.univ *
        CliffordAlgebra.reverse (euclideanCliffordMonomial (m + 1) A)) :=
  complementSign_smul_monomial_compl A

/-- **[BDS05, §4], p. 14**: the reversion `e_A^† = (−1)^{r(r−1)/2} e_A`. -/
theorem section_4_reversion (A : Finset (Fin (m + 1))) :
    CliffordAlgebra.reverse (euclideanCliffordMonomial (m + 1) A) =
      ((-1 : ℝ) ^ (A.card * (A.card - 1) / 2)) • euclideanCliffordMonomial (m + 1) A :=
  reverse_euclideanCliffordMonomial A

/-- **[BDS05, §4], p. 14**: the Euler operator acts on the coefficients of a form. -/
theorem section_4_euler_forms {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) (A : Finset (Fin (m + 1))) :
    (smoothWeyl hΩ).formCalculus.euler w A = ∑ j, (smoothWeyl hΩ).X j ((smoothWeyl hΩ).D j (w A)) :=
  (smoothWeyl hΩ).euler_apply w A

/-- **[BDS05, §4], p. 14**: and on a multi-vector function, `E F = ∑ⱼ xⱼ∂ⱼF`. -/
theorem section_4_euler_multivector {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (F : multivectorOnZero Ω) {x : EuclideanPoint (m + 1)} (hx : x ∈ Ω) :
    (((multivectorCalculus hΩ).euler F : multivectorOnZero Ω) :
      EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x =
      smoothEuler (F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x :=
  multivectorCalculus_euler_apply hΩ F hx

/-- **[BDS05, §4, Lemma 4.1 (i)], p. 15**: `(E⌋)² = 0`. -/
theorem lemma_4_1_i {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).eulerContract * (smoothFormCalculus hΩ).eulerContract = 0 :=
  (smoothFormCalculus hΩ).eulerContract_mul_self

/-- **[BDS05, §4, Lemma 4.1 (ii)], p. 15**: `(E⌉)² = 0`. -/
theorem lemma_4_1_ii {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).eulerInflate * (smoothFormCalculus hΩ).eulerInflate = 0 :=
  (smoothFormCalculus hΩ).eulerInflate_mul_self

/-- **[BDS05, §4, Lemma 4.1 (iii)], p. 15**: `E⌋ + E⌉ = −∑ⱼ xⱼ(Dxʲ ∨)`. -/
theorem lemma_4_1_iii {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).eulerContract + (smoothFormCalculus hΩ).eulerInflate =
      -∑ j, (smoothFormCalculus hΩ).X j *
        (-(smoothFormCalculus hΩ).C j + (smoothFormCalculus hΩ).W j) :=
  (smoothFormCalculus hΩ).eulerContract_add_eulerInflate

/-- **[BDS05, §4, Lemma 4.1 (iv)], p. 15**: `(E⌋ + E⌉)² = E⌋E⌉ + E⌉E⌋ = −|x|²`. -/
theorem lemma_4_1_iv {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    ((smoothFormCalculus hΩ).eulerContract + (smoothFormCalculus hΩ).eulerInflate) *
        ((smoothFormCalculus hΩ).eulerContract + (smoothFormCalculus hΩ).eulerInflate) =
        (smoothFormCalculus hΩ).eulerContract * (smoothFormCalculus hΩ).eulerInflate +
          (smoothFormCalculus hΩ).eulerInflate * (smoothFormCalculus hΩ).eulerContract ∧
      ((smoothFormCalculus hΩ).eulerContract + (smoothFormCalculus hΩ).eulerInflate) *
        ((smoothFormCalculus hΩ).eulerContract + (smoothFormCalculus hΩ).eulerInflate) =
        -(smoothFormCalculus hΩ).normSq :=
  (smoothFormCalculus hΩ).eulerContract_add_eulerInflate_sq

/-- **[BDS05, §4], p. 16**, the Clifford counterparts of Lemma 4.1: `(−x ·)² = 0`, `(−x ∧)² = 0`,
`(−x ·) + (−x ∧) = −x`, `((−x ·) + (−x ∧))² = (−x ·)(−x ∧) + (−x ∧)(−x ·) = −|x|²`. -/
theorem section_4_lemma_4_1_clifford (x : EuclideanPoint (m + 1)) :
    -vectorInnerL x * -vectorInnerL x = 0 ∧ -vectorOuterL x * -vectorOuterL x = 0 ∧
      -vectorInnerL x + -vectorOuterL x = -LinearMap.mulLeft ℝ (ιₘ x) ∧
      (-vectorInnerL x + -vectorOuterL x) * (-vectorInnerL x + -vectorOuterL x) =
        -vectorInnerL x * -vectorOuterL x + -vectorOuterL x * -vectorInnerL x ∧
      -vectorInnerL x * -vectorOuterL x + -vectorOuterL x * -vectorInnerL x =
        -(∑ i, x i * x i) • (1 : Module.End ℝ (EuclideanCliffordAlgebra (m + 1))) :=
  neg_vectorInnerL_vectorOuterL_relations x

/-- **[BDS05, §4], p. 16**: the de Witt basis, `𝔉ⱼ = ½(eⱼ − εⱼ) = (eⱼ ·)`,
`𝔉'ⱼ = ½(eⱼ + εⱼ) = (eⱼ ∧)`, `εⱼ a = â eⱼ`. -/
theorem section_4_witt (j : Fin (m + 1)) (a : EuclideanCliffordAlgebra (m + 1)) :
    vectorInner (standardBasisVector j) a =
        (2⁻¹ : ℝ) • (ιₘ (standardBasisVector j) * a -
          CliffordAlgebra.involute a * ιₘ (standardBasisVector j)) ∧
      vectorOuter (standardBasisVector j) a =
        (2⁻¹ : ℝ) • (ιₘ (standardBasisVector j) * a +
          CliffordAlgebra.involute a * ιₘ (standardBasisVector j)) :=
  vectorInner_eq_witt j a

/-- **[BDS05, §4], p. 16**: `d⌋ω^r = r ω^r`. -/
theorem section_4_fermionic_d {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w) :
    (smoothWeyl hΩ).formCalculus.degreeOp w = (r : ℝ) • w :=
  (smoothWeyl hΩ).degreeOp_apply_of_isFormDegree hw

/-- **[BDS05, §4], p. 16**: `d*⌉ω^r = (m + 1 − r) ω^r`. -/
theorem section_4_fermionic_dStar {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w) :
    (smoothWeyl hΩ).formCalculus.codegreeOp w = (((m + 1 : ℕ) : ℝ) - r) • w :=
  (smoothWeyl hΩ).codegreeOp_apply_of_isFormDegree hw

/-- **[BDS05, §4], p. 17**: `∂^+⌋F_r = r F_r`. -/
theorem section_4_fermionic_dPlus {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).degreeOp F = (r : ℝ) • F :=
  multivectorCalculus_degreeOp_of_grade hΩ hF

/-- **[BDS05, §4], p. 17**: `∂^−⌉F_r = (m + 1 − r) F_r`. -/
theorem section_4_fermionic_dMinus {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).codegreeOp F = (((m + 1 : ℕ) : ℝ) - r) • F :=
  multivectorCalculus_codegreeOp_of_grade hΩ hF

/-- **[BDS05, §4], p. 17**: for a vector field `v`, `𝓛_v = d v⌋ + v⌋ d` commutes with `d` and with
`v⌋`. -/
theorem section_4_lie {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    {v : Fin (m + 1) → EuclideanPoint (m + 1) → ℝ} (hv : ∀ j, ContDiffOn ℝ ∞ (v j) Ω) :
    ((smoothFormCalculus hΩ).d * (smoothFormCalculus hΩ).lie (fun j => formCoeff (smoothMul (hv j))) =
        (smoothFormCalculus hΩ).lie (fun j => formCoeff (smoothMul (hv j))) * (smoothFormCalculus hΩ).d) ∧
      ((smoothFormCalculus hΩ).fieldContract (fun j => formCoeff (smoothMul (hv j))) *
          (smoothFormCalculus hΩ).lie (fun j => formCoeff (smoothMul (hv j))) =
        (smoothFormCalculus hΩ).lie (fun j => formCoeff (smoothMul (hv j))) *
          (smoothFormCalculus hΩ).fieldContract (fun j => formCoeff (smoothMul (hv j)))) :=
  form_lie_commute hΩ hv

/-- **[BDS05, §4, Lemma 4.2], p. 17**: `𝓛_E = E⌋d + dE⌋ = E + d⌋`. -/
theorem lemma_4_2 {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).lieEuler = (smoothFormCalculus hΩ).euler + (smoothFormCalculus hΩ).degreeOp :=
  (smoothFormCalculus hΩ).lieEuler_eq

/-- **[BDS05, §4, Corollary 4.3], p. 18**: `((−x ·)∂^+ + ∂^+(−x ·))F = (E + ∂^+⌋)F`. -/
theorem corollary_4_3 {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (multivectorCalculus hΩ).lieEuler =
      (multivectorCalculus hΩ).euler + (multivectorCalculus hΩ).degreeOp :=
  (multivectorCalculus hΩ).lieEuler_eq

/-- **[BDS05, §4, Corollary 4.4 (i) and 4.8 (i)], pp. 18 and 20**: `𝓛_E ω^r = (E + r)ω^r`,
`(E⌉d* + d*E⌉)ω^r = (E + m + 1 − r)ω^r`. -/
theorem corollary_4_4_i {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w) :
    (smoothFormCalculus hΩ).lieEuler w = (smoothFormCalculus hΩ).euler w + (r : ℝ) • w ∧
      (smoothFormCalculus hΩ).lieEulerStar w =
        (smoothFormCalculus hΩ).euler w + (((m + 1 : ℕ) : ℝ) - r) • w :=
  form_lieEuler_of_degree hΩ hw

/-- **[BDS05, §4, Corollary 4.4 (ii)], p. 18**: `((−x ·)∂^+ + ∂^+(−x ·))F_r = (E + r)F_r`. -/
theorem corollary_4_4_ii {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).lieEuler F = (multivectorCalculus hΩ).euler F + (r : ℝ) • F :=
  multivectorCalculus_lieEuler_of_grade hΩ hF

/-- **[BDS05, §4, Corollaries 4.5 (i) and 4.9 (i)], pp. 18 and 20**: for `ω_k^r` homogeneous of
degree `k`, `𝓛_E ω_k^r = (k + r)ω_k^r`, `(E⌉d* + d*E⌉)ω_k^r = (k + m + 1 − r)ω_k^r`. -/
theorem corollary_4_5_i {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r k : ℕ}
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w)
    (hk : ∀ A, ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t • x ∈ Ω →
      ((w A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) (t • x) =
        t ^ k * ((w A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) x) :
    (smoothFormCalculus hΩ).lieEuler w = ((k : ℝ) + r) • w ∧
      (smoothFormCalculus hΩ).lieEulerStar w = ((k : ℝ) + (((m + 1 : ℕ) : ℝ) - r)) • w :=
  form_lieEuler_of_homogeneous hΩ hw hk

/-- **[BDS05, §4, Corollaries 4.5 (ii) and 4.9 (ii)], pp. 18 and 20**: for `F_{r,k}` homogeneous of
degree `k`, `((−x ·)∂^+ + ∂^+(−x ·))F_{r,k} = (k + r)F_{r,k}`,
`((−x ∧)∂^− + ∂^−(−x ∧))F_{r,k} = (k + m + 1 − r)F_{r,k}`. -/
theorem corollary_4_5_ii {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r k : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F)
    (hk : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t • x ∈ Ω →
      (F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) (t • x) =
        t ^ k • (F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x) :
    (multivectorCalculus hΩ).lieEuler F = ((k : ℝ) + r) • F ∧
      (multivectorCalculus hΩ).lieEulerStar F = ((k : ℝ) + (((m + 1 : ℕ) : ℝ) - r)) • F :=
  multivectorCalculus_lieEuler_of_homogeneous hΩ hF hk

/-- **[BDS05, §4, Corollary 4.6], p. 19**: `((−x ∧)∂^− + ∂^−(−x ∧))F = (E + ∂^−⌉)F`. -/
theorem corollary_4_6 {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (multivectorCalculus hΩ).lieEulerStar =
      (multivectorCalculus hΩ).euler + (multivectorCalculus hΩ).codegreeOp :=
  (multivectorCalculus hΩ).lieEulerStar_eq

/-- **[BDS05, §4, Corollary 4.7], p. 19**: `(E⌉d* + d*E⌉)ω = (E + d*⌉)ω`. -/
theorem corollary_4_7 {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) :
    (smoothFormCalculus hΩ).lieEulerStar =
      (smoothFormCalculus hΩ).euler + (smoothFormCalculus hΩ).codegreeOp :=
  (smoothFormCalculus hΩ).lieEulerStar_eq

/-- **[BDS05, §4, Corollary 4.8 (ii)], p. 20**: `((−x ∧)∂^− + ∂^−(−x ∧))F_r = (E + m + 1 − r)F_r`. -/
theorem corollary_4_8_ii {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).lieEulerStar F =
      (multivectorCalculus hΩ).euler F + (((m + 1 : ℕ) : ℝ) - r) • F :=
  multivectorCalculus_lieEulerStar_of_grade hΩ hF

/-- **[BDS05, §4, the completed table], p. 21**: `E⌋ ↔ −x ·`. -/
theorem table_2_eulerContract {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (F : multivectorOnZero Ω) (x : EuclideanPoint (m + 1)) :
    (((multivectorCalculus hΩ).eulerContract F : multivectorOnZero Ω) :
      EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x =
      -vectorInner x ((F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x) :=
  multivectorCalculus_eulerContract_apply hΩ F x

/-- **[BDS05, §4, the completed table], p. 21**: `E⌉ ↔ −x ∧`. -/
theorem table_2_eulerInflate {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (F : multivectorOnZero Ω) (x : EuclideanPoint (m + 1)) :
    (((multivectorCalculus hΩ).eulerInflate F : multivectorOnZero Ω) :
      EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x =
      -vectorOuter x ((F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x) :=
  multivectorCalculus_eulerInflate_apply hΩ F x

/-- **[BDS05, §4, the completed table], p. 21**: `E⌋ + E⌉ ↔ (−x ·) + (−x ∧) = −x`. -/
theorem table_2_euler_sum {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (F : multivectorOnZero Ω) (x : EuclideanPoint (m + 1)) :
    (((multivectorCalculus hΩ).eulerContract F + (multivectorCalculus hΩ).eulerInflate F :
      multivectorOnZero Ω) : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x =
      -(ιₘ x * (F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x) :=
  multivectorCalculus_eulerContract_add_eulerInflate_apply hΩ F x

/-- **[BDS05, §4, the completed table], p. 21, as printed**, refuted: `E⌋ + E⌉ = ∑ⱼ xⱼ(dxʲ ∨)`
fails on `ℝ¹`; the sign is `−` (Lemma 4.1 (iii)). -/
theorem table_2_euler_sum_printed :
    (polyCalculus 1).eulerContract + (polyCalculus 1).eulerInflate ≠
      ∑ j, (polyCalculus 1).X j * (-(polyCalculus 1).C j + (polyCalculus 1).W j) :=
  eulerContract_add_eulerInflate_ne_printed

/-- **[BDS05, §4, the completed table], p. 21, as printed**, refuted: `∂_{xⱼ}⌉ = −dxʲ •`; the
inflation is `−dxʲ ∧` (p. 15). -/
theorem table_2_inflation_printed : -(polyCalculus 1).W 0 ≠ (polyCalculus 1).C 0 :=
  inflation_ne_printed

/-- **[BDS05, §4, the completed table], p. 21**: `d⌋ ↔ ∂^+⌋ = ∑ⱼ (eⱼ ∧)(−eⱼ ·)`. -/
theorem table_2_degree {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (F : multivectorOnZero Ω) (x : EuclideanPoint (m + 1)) :
    (((multivectorCalculus hΩ).degreeOp F : multivectorOnZero Ω) :
      EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x =
      ∑ j, vectorOuter (standardBasisVector j) (-vectorInner (standardBasisVector j)
        ((F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x)) :=
  multivectorCalculus_degreeOp_apply hΩ F x

/-- **[BDS05, §4, the completed table], p. 21**: `d*⌉ ↔ ∂^−⌉ = ∑ⱼ (eⱼ ·)(−eⱼ ∧)`. -/
theorem table_2_codegree {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (F : multivectorOnZero Ω) (x : EuclideanPoint (m + 1)) :
    (((multivectorCalculus hΩ).codegreeOp F : multivectorOnZero Ω) :
      EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x =
      ∑ j, vectorInner (standardBasisVector j) (-vectorOuter (standardBasisVector j)
        ((F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)) x)) :=
  multivectorCalculus_codegreeOp_apply hΩ F x

/-! ### §5: The Poincaré and dual Poincaré lemmata -/

/-- **[BDS05, §5, Proposition 5.1], pp. 21–22**: the Helmholtz decomposition of forms,
`ω^r = d*a^{r+1} + db^{r−1}`, `da^{r+1} = 0`, `d*b^{r−1} = 0`. -/
theorem proposition_5_1 (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w) :
    ∃ a b : Finset (Fin (m + 1)) → smoothOnZero Ω, IsFormDegree (r + 1) a ∧
      IsFormDegree (r - 1) b ∧ (smoothFormCalculus hΩ).d a = 0 ∧
      (smoothFormCalculus hΩ).dStar b = 0 ∧
      w = (smoothFormCalculus hΩ).dStar a + (smoothFormCalculus hΩ).d b :=
  form_exists_helmholtz hm hΩ hw

/-- **[BDS05, §5, Proposition 5.2], p. 22**: `F_r = ∂^−A_{r+1} + ∂^+B_{r−1}`, `∂^+A_{r+1} = 0`,
`∂^−B_{r−1} = 0`. -/
theorem proposition_5_2 (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    ∃ A B : multivectorOnZero Ω, IsMultivectorGrade (r + 1) A ∧ IsMultivectorGrade (r - 1) B ∧
      (multivectorCalculus hΩ).d A = 0 ∧ (multivectorCalculus hΩ).dStar B = 0 ∧
      F = (multivectorCalculus hΩ).dStar A + (multivectorCalculus hΩ).d B :=
  exists_helmholtz hm hΩ hF

/-- **[BDS05, §5], p. 22**, after Proposition 5.2: `dω^r = dd*a^{r+1}` and `d*ω^r = d*db^{r−1}`;
so `dω^r = 0` if `a^{r+1}` is harmonic and `d*ω^r = 0` if `b^{r−1}` is. -/
theorem proposition_5_1_remark {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    {w a b : Finset (Fin (m + 1)) → smoothOnZero Ω}
    (hw : w = (smoothFormCalculus hΩ).dStar a + (smoothFormCalculus hΩ).d b) :
    (smoothFormCalculus hΩ).d w = (smoothFormCalculus hΩ).d ((smoothFormCalculus hΩ).dStar a) ∧
      (smoothFormCalculus hΩ).dStar w =
        (smoothFormCalculus hΩ).dStar ((smoothFormCalculus hΩ).d b) :=
  form_d_eq_zero_of_helmholtz hΩ hw

/-- **[BDS05, §5], p. 22, as printed**, refuted: "`dω^r = 0` iff `a^{r+1}` is harmonic". -/
theorem proposition_5_1_remark_d_printed :
    ¬ ∀ (w a b : Finset (Fin 2) → smoothOnZero (Set.univ : Set (Fin 2 → ℝ))),
      IsFormDegree 1 w → IsFormDegree 2 a → IsFormDegree 0 b →
      (smoothFormCalculus isOpen_univ).d a = 0 → (smoothFormCalculus isOpen_univ).dStar b = 0 →
      w = (smoothFormCalculus isOpen_univ).dStar a + (smoothFormCalculus isOpen_univ).d b →
      ((smoothFormCalculus isOpen_univ).d w = 0 ↔
        (smoothFormCalculus isOpen_univ).d a = 0 ∧ (smoothFormCalculus isOpen_univ).dStar a = 0) :=
  not_forall_d_eq_zero_iff_harmonic_printed

/-- **[BDS05, §5], p. 22, as printed**, refuted: "`d*ω^r = 0` iff `b^{r−1}` is harmonic". -/
theorem proposition_5_1_remark_dStar_printed :
    ¬ ∀ (w a b : Finset (Fin 2) → smoothOnZero (Set.univ : Set (Fin 2 → ℝ))),
      IsFormDegree 1 w → IsFormDegree 2 a → IsFormDegree 0 b →
      (smoothFormCalculus isOpen_univ).d a = 0 → (smoothFormCalculus isOpen_univ).dStar b = 0 →
      w = (smoothFormCalculus isOpen_univ).dStar a + (smoothFormCalculus isOpen_univ).d b →
      ((smoothFormCalculus isOpen_univ).dStar w = 0 ↔
        (smoothFormCalculus isOpen_univ).d b = 0 ∧ (smoothFormCalculus isOpen_univ).dStar b = 0) :=
  not_forall_dStar_eq_zero_iff_harmonic_printed

/-- **[BDS05, §5], p. 22, as printed**, refuted: "`∂^+F_r = 0` iff `A_{r+1}` is monogenic". -/
theorem proposition_5_2_remark_dPlus_printed :
    ¬ ∀ F A B : multivectorOnZero (Set.univ : Set (EuclideanPoint 2)), IsMultivectorGrade 1 F →
      IsMultivectorGrade 2 A → IsMultivectorGrade 0 B → (multivectorCalculus isOpen_univ).d A = 0 →
      (multivectorCalculus isOpen_univ).dStar B = 0 →
      F = (multivectorCalculus isOpen_univ).dStar A + (multivectorCalculus isOpen_univ).d B →
      ((multivectorCalculus isOpen_univ).d F = 0 ↔ (multivectorCalculus isOpen_univ).hodgeDirac A = 0) :=
  not_forall_dPlus_eq_zero_iff_monogenic_printed

/-- **[BDS05, §5], p. 22, as printed**, refuted: "`∂^−F_r = 0` iff `B_{r−1}` is monogenic". -/
theorem proposition_5_2_remark_dMinus_printed :
    ¬ ∀ F A B : multivectorOnZero (Set.univ : Set (EuclideanPoint 2)), IsMultivectorGrade 1 F →
      IsMultivectorGrade 2 A → IsMultivectorGrade 0 B → (multivectorCalculus isOpen_univ).d A = 0 →
      (multivectorCalculus isOpen_univ).dStar B = 0 →
      F = (multivectorCalculus isOpen_univ).dStar A + (multivectorCalculus isOpen_univ).d B →
      ((multivectorCalculus isOpen_univ).dStar F = 0 ↔
        (multivectorCalculus isOpen_univ).hodgeDirac B = 0) :=
  not_forall_dMinus_eq_zero_iff_monogenic_printed

/-- **[BDS05, §3, p. 9 and §5, p. 23]**, the classical Poincaré lemma used in the proof of
Lemma 5.3: a closed `r`-form, `r ≥ 1`, is exact. -/
theorem section_5_classical_poincare {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr : 1 ≤ r) {w : Finset (Fin (m + 1)) → smoothOnZero Ω}
    (hw : IsFormDegree r w) (hdw : (smoothFormCalculus hΩ).d w = 0) :
    ∃ v : Finset (Fin (m + 1)) → smoothOnZero Ω, IsFormDegree (r - 1) v ∧
      (smoothFormCalculus hΩ).d v = w :=
  form_exists_d_eq_of_d_eq_zero hΩ hΩc hr hw hdw

/-- **[BDS05, §3, p. 10]**, the classical dual Poincaré lemma: a co-closed `r`-form, `r < m + 1`,
is co-exact. -/
theorem section_5_classical_dual_poincare {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr : r < m + 1) {w : Finset (Fin (m + 1)) → smoothOnZero Ω}
    (hw : IsFormDegree r w) (hdw : (smoothFormCalculus hΩ).dStar w = 0) :
    ∃ v : Finset (Fin (m + 1)) → smoothOnZero Ω, IsFormDegree (r + 1) v ∧
      (smoothFormCalculus hΩ).dStar v = w :=
  form_exists_dStar_eq_of_dStar_eq_zero hΩ hΩc hr hw hdw

/-- **[BDS05, §5, Lemma 5.3 (Poincaré)], p. 22**: `ker^r d = d(ker^{r−1} d*)`, `r ≥ 1`. -/
theorem lemma_5_3 (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr : 1 ≤ r) {w : Finset (Fin (m + 1)) → smoothOnZero Ω}
    (hw : IsFormDegree r w) (hdw : (smoothFormCalculus hΩ).d w = 0) :
    ∃ v : Finset (Fin (m + 1)) → smoothOnZero Ω, IsFormDegree (r - 1) v ∧
      (smoothFormCalculus hΩ).dStar v = 0 ∧ (smoothFormCalculus hΩ).d v = w :=
  form_exists_d_eq_dStar_eq_zero hm hΩ hΩc hr hw hdw

/-- **[BDS05, §5, Lemma 5.4 (Poincaré)], pp. 22–23**: `ker^r ∂^+ = ∂^+(ker^{r−1} ∂^−)`, `r ≥ 1`. -/
theorem lemma_5_4 (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr : 1 ≤ r) {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) (hdF : (multivectorCalculus hΩ).d F = 0) :
    ∃ G : multivectorOnZero Ω, IsMultivectorGrade (r - 1) G ∧ (multivectorCalculus hΩ).dStar G = 0 ∧
      (multivectorCalculus hΩ).d G = F :=
  exists_d_eq_dStar_eq_zero hm hΩ hΩc hr hF hdF

/-- **[BDS05, §5, Lemma 5.5 (dual Poincaré)], p. 23**: `ker^r d* = d*(ker^{r+1} d)`, `r < m + 1`. -/
theorem lemma_5_5 (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr : r < m + 1) {w : Finset (Fin (m + 1)) → smoothOnZero Ω}
    (hw : IsFormDegree r w) (hdw : (smoothFormCalculus hΩ).dStar w = 0) :
    ∃ v : Finset (Fin (m + 1)) → smoothOnZero Ω, IsFormDegree (r + 1) v ∧
      (smoothFormCalculus hΩ).d v = 0 ∧ (smoothFormCalculus hΩ).dStar v = w :=
  form_exists_dStar_eq_d_eq_zero hm hΩ hΩc hr hw hdw

/-- **[BDS05, §5, Lemma 5.6 (dual Poincaré)], p. 23**: `ker^r ∂^− = ∂^−(ker^{r+1} ∂^+)`,
`r < m + 1`. -/
theorem lemma_5_6 (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr : r < m + 1) {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) (hdF : (multivectorCalculus hΩ).dStar F = 0) :
    ∃ G : multivectorOnZero Ω, IsMultivectorGrade (r + 1) G ∧ (multivectorCalculus hΩ).d G = 0 ∧
      (multivectorCalculus hΩ).dStar G = F :=
  exists_dStar_eq_d_eq_zero hm hΩ hΩc hr hF hdF

/-- **[BDS05, §5, Corollary 5.7 (i)], p. 24**: `∂^−∂^+ : ker^r ∂^− → ker^r ∂^−` is onto. -/
theorem corollary_5_7_i (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr : r < m + 1) {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) (hdF : (multivectorCalculus hΩ).dStar F = 0) :
    ∃ G : multivectorOnZero Ω, IsMultivectorGrade r G ∧ (multivectorCalculus hΩ).dStar G = 0 ∧
      (multivectorCalculus hΩ).dStar ((multivectorCalculus hΩ).d G) = F :=
  exists_dStar_d_eq hm hΩ hΩc hr hF hdF

/-- **[BDS05, §5, Corollary 5.7 (ii)], p. 24**: `∂^+∂^− : ker^r ∂^+ → ker^r ∂^+` is onto. -/
theorem corollary_5_7_ii (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr : 1 ≤ r) {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) (hdF : (multivectorCalculus hΩ).d F = 0) :
    ∃ G : multivectorOnZero Ω, IsMultivectorGrade r G ∧ (multivectorCalculus hΩ).d G = 0 ∧
      (multivectorCalculus hΩ).d ((multivectorCalculus hΩ).dStar G) = F :=
  exists_d_dStar_eq hm hΩ hΩc hr hF hdF

/-- **[BDS05, §5, Corollary 5.7 (iii)], pp. 24–25**: `Δ̃ : 𝓔_r(Ω) → 𝓔_r(Ω)` is onto. -/
theorem corollary_5_7_iii (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    ∃ G : multivectorOnZero Ω, IsMultivectorGrade r G ∧ (multivectorCalculus hΩ).modLaplacian G = F :=
  exists_modLaplacian_eq hm hΩ hΩc hF

/-- **[BDS05, §5, Theorem 5.8], p. 25**: for `0 < r < m + 1`, `ω^r` is harmonic iff (ii), (ii'),
(iii), (iii'). -/
theorem theorem_5_8 (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1)
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w) :
    ((smoothFormCalculus hΩ).hodgeDirac w = 0 ↔ ∃ v : Finset (Fin (m + 1)) → smoothOnZero Ω,
        IsFormDegree (r - 1) v ∧ (smoothFormCalculus hΩ).dStar v = 0 ∧
        (smoothFormCalculus hΩ).laplacian v = 0 ∧ w = (smoothFormCalculus hΩ).d v) ∧
      ((smoothFormCalculus hΩ).hodgeDirac w = 0 ↔ ∃ v : Finset (Fin (m + 1)) → smoothOnZero Ω,
        IsFormDegree (r - 1) v ∧ (smoothFormCalculus hΩ).dStar v = 0 ∧
        (smoothFormCalculus hΩ).modLaplacian v = 0 ∧ w = (smoothFormCalculus hΩ).d v) ∧
      ((smoothFormCalculus hΩ).hodgeDirac w = 0 ↔ ∃ v : Finset (Fin (m + 1)) → smoothOnZero Ω,
        IsFormDegree (r + 1) v ∧ (smoothFormCalculus hΩ).d v = 0 ∧
        (smoothFormCalculus hΩ).laplacian v = 0 ∧ w = (smoothFormCalculus hΩ).dStar v) ∧
      ((smoothFormCalculus hΩ).hodgeDirac w = 0 ↔ ∃ v : Finset (Fin (m + 1)) → smoothOnZero Ω,
        IsFormDegree (r + 1) v ∧ (smoothFormCalculus hΩ).d v = 0 ∧
        (smoothFormCalculus hΩ).modLaplacian v = 0 ∧ w = (smoothFormCalculus hΩ).dStar v) :=
  form_harmonic_tfae hm hΩ hΩc hr0 hr hw

/-- **[BDS05, §5, Theorem 5.9], pp. 25–26**: for `0 < r < m + 1`, `F_r` is monogenic iff (ii), (ii'),
(iii), (iii'). -/
theorem theorem_5_9 (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1) {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) :
    ((multivectorCalculus hΩ).hodgeDirac F = 0 ↔ ∃ G : multivectorOnZero Ω,
        IsMultivectorGrade (r - 1) G ∧ (multivectorCalculus hΩ).dStar G = 0 ∧
        (multivectorCalculus hΩ).laplacian G = 0 ∧ F = (multivectorCalculus hΩ).d G) ∧
      ((multivectorCalculus hΩ).hodgeDirac F = 0 ↔ ∃ G : multivectorOnZero Ω,
        IsMultivectorGrade (r - 1) G ∧ (multivectorCalculus hΩ).dStar G = 0 ∧
        (multivectorCalculus hΩ).modLaplacian G = 0 ∧ F = (multivectorCalculus hΩ).d G) ∧
      ((multivectorCalculus hΩ).hodgeDirac F = 0 ↔ ∃ G : multivectorOnZero Ω,
        IsMultivectorGrade (r + 1) G ∧ (multivectorCalculus hΩ).d G = 0 ∧
        (multivectorCalculus hΩ).laplacian G = 0 ∧ F = (multivectorCalculus hΩ).dStar G) ∧
      ((multivectorCalculus hΩ).hodgeDirac F = 0 ↔ ∃ G : multivectorOnZero Ω,
        IsMultivectorGrade (r + 1) G ∧ (multivectorCalculus hΩ).d G = 0 ∧
        (multivectorCalculus hΩ).modLaplacian G = 0 ∧ F = (multivectorCalculus hΩ).dStar G) :=
  monogenic_tfae hm hΩ hΩc hr0 hr hF

/-- **[BDS05, §5, Remarks 5.10 (i)], pp. 26–27**, the rows for forms:
`ker^r D = d(ker^{r−1} d* ∩ ker^{r−1}(d*d)) = d(ker^{r−1} Δ ∩ ker^{r−1} d*) =
d(ker^{r−1} Δ̃ ∩ ker^{r−1} d*)` and the same with `d*`, `d`, `dd*`, `r + 1`. -/
theorem remark_5_10_forms (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1) :
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω | IsFormDegree r w ∧
        (smoothFormCalculus hΩ).hodgeDirac w = 0} =
        (smoothFormCalculus hΩ).d '' {v | IsFormDegree (r - 1) v ∧
          (smoothFormCalculus hΩ).dStar v = 0 ∧
          (smoothFormCalculus hΩ).dStar ((smoothFormCalculus hΩ).d v) = 0} ∧
      {w : Finset (Fin (m + 1)) → smoothOnZero Ω | IsFormDegree r w ∧
        (smoothFormCalculus hΩ).hodgeDirac w = 0} =
        (smoothFormCalculus hΩ).d '' {v | IsFormDegree (r - 1) v ∧
          (smoothFormCalculus hΩ).laplacian v = 0 ∧ (smoothFormCalculus hΩ).dStar v = 0} ∧
      {w : Finset (Fin (m + 1)) → smoothOnZero Ω | IsFormDegree r w ∧
        (smoothFormCalculus hΩ).hodgeDirac w = 0} =
        (smoothFormCalculus hΩ).d '' {v | IsFormDegree (r - 1) v ∧
          (smoothFormCalculus hΩ).modLaplacian v = 0 ∧ (smoothFormCalculus hΩ).dStar v = 0} ∧
      {w : Finset (Fin (m + 1)) → smoothOnZero Ω | IsFormDegree r w ∧
        (smoothFormCalculus hΩ).hodgeDirac w = 0} =
        (smoothFormCalculus hΩ).dStar '' {v | IsFormDegree (r + 1) v ∧
          (smoothFormCalculus hΩ).d v = 0 ∧
          (smoothFormCalculus hΩ).d ((smoothFormCalculus hΩ).dStar v) = 0} ∧
      {w : Finset (Fin (m + 1)) → smoothOnZero Ω | IsFormDegree r w ∧
        (smoothFormCalculus hΩ).hodgeDirac w = 0} =
        (smoothFormCalculus hΩ).dStar '' {v | IsFormDegree (r + 1) v ∧
          (smoothFormCalculus hΩ).laplacian v = 0 ∧ (smoothFormCalculus hΩ).d v = 0} ∧
      {w : Finset (Fin (m + 1)) → smoothOnZero Ω | IsFormDegree r w ∧
        (smoothFormCalculus hΩ).hodgeDirac w = 0} =
        (smoothFormCalculus hΩ).dStar '' {v | IsFormDegree (r + 1) v ∧
          (smoothFormCalculus hΩ).modLaplacian v = 0 ∧ (smoothFormCalculus hΩ).d v = 0} :=
  form_ker_hodgeDirac_eq hm hΩ hΩc hr0 hr

/-- **[BDS05, §5, Remarks 5.10 (i)], p. 27**, the rows for multi-vector functions with `∂^+`. -/
theorem remark_5_10_dPlus (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1) :
    {F : multivectorOnZero Ω | IsMultivectorGrade r F ∧ (multivectorCalculus hΩ).hodgeDirac F = 0} =
        (multivectorCalculus hΩ).d '' {G | IsMultivectorGrade (r - 1) G ∧
          (multivectorCalculus hΩ).dStar G = 0 ∧
          (multivectorCalculus hΩ).dStar ((multivectorCalculus hΩ).d G) = 0} ∧
      {F : multivectorOnZero Ω | IsMultivectorGrade r F ∧ (multivectorCalculus hΩ).hodgeDirac F = 0} =
        (multivectorCalculus hΩ).d '' {G | IsMultivectorGrade (r - 1) G ∧
          (multivectorCalculus hΩ).laplacian G = 0 ∧ (multivectorCalculus hΩ).dStar G = 0} ∧
      {F : multivectorOnZero Ω | IsMultivectorGrade r F ∧ (multivectorCalculus hΩ).hodgeDirac F = 0} =
        (multivectorCalculus hΩ).d '' {G | IsMultivectorGrade (r - 1) G ∧
          (multivectorCalculus hΩ).modLaplacian G = 0 ∧ (multivectorCalculus hΩ).dStar G = 0} :=
  ker_hodgeDirac_eq_image_d hm hΩ hΩc hr0 hr

/-- **[BDS05, §5, Remarks 5.10 (i)], p. 27**, the rows for multi-vector functions with `∂^−`. -/
theorem remark_5_10_dMinus (hm : 1 ≤ m) {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (hΩc : IsSmoothlyContractible Ω) {r : ℕ} (hr0 : 0 < r) (hr : r < m + 1) :
    {F : multivectorOnZero Ω | IsMultivectorGrade r F ∧ (multivectorCalculus hΩ).hodgeDirac F = 0} =
        (multivectorCalculus hΩ).dStar '' {G | IsMultivectorGrade (r + 1) G ∧
          (multivectorCalculus hΩ).d G = 0 ∧
          (multivectorCalculus hΩ).d ((multivectorCalculus hΩ).dStar G) = 0} ∧
      {F : multivectorOnZero Ω | IsMultivectorGrade r F ∧ (multivectorCalculus hΩ).hodgeDirac F = 0} =
        (multivectorCalculus hΩ).dStar '' {G | IsMultivectorGrade (r + 1) G ∧
          (multivectorCalculus hΩ).laplacian G = 0 ∧ (multivectorCalculus hΩ).d G = 0} ∧
      {F : multivectorOnZero Ω | IsMultivectorGrade r F ∧ (multivectorCalculus hΩ).hodgeDirac F = 0} =
        (multivectorCalculus hΩ).dStar '' {G | IsMultivectorGrade (r + 1) G ∧
          (multivectorCalculus hΩ).modLaplacian G = 0 ∧ (multivectorCalculus hΩ).d G = 0} :=
  ker_hodgeDirac_eq_image_dStar hm hΩ hΩc hr0 hr

/-! ### §6: From the Euler operator to the Poincaré lemma -/

/-- **[BDS05, §6], p. 28**: `𝒫 = ⨁ 𝒫_k` is the eigenspace decomposition of `E`:
`E p_k = k p_k` on the homogeneous polynomials of degree `k`. -/
theorem section_6_euler_polynomial {k : ℕ} {p : MvPolynomial (Fin (m + 1)) ℝ}
    (hp : p.IsHomogeneous k) : ∑ i, MvPolynomial.X i * MvPolynomial.pderiv i p = k • p :=
  hp.sum_X_mul_pderiv

/-- **[BDS05, §6], p. 28**: `𝒫 = ⨁_k 𝒫_k`. -/
theorem section_6_polynomial_sum (p : MvPolynomial (Fin (m + 1)) ℝ) :
    ∑ i ∈ Finset.range (p.totalDegree + 1), MvPolynomial.homogeneousComponent i p = p :=
  MvPolynomial.sum_homogeneousComponent p

/-- **[BDS05, §6], p. 28**: `Φ = ⨁_{r,k} Φ_k^r`, every polynomial form the sum of its components. -/
theorem section_6_decomposition (φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ) :
    ∃ N, φ = ∑ r ∈ Finset.range (m + 1 + 1), ∑ k ∈ Finset.range (N + 1), formComponent k r φ :=
  eq_sum_formComponent φ

/-- **[BDS05, §6], p. 28**: the sum is direct: the components of `ψ ∈ Φ_k^r` are `ψ` and `0`. -/
theorem section_6_decomposition_direct {k r k' r' : ℕ}
    {ψ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ} (hψ : IsPolyFormComponent k r ψ) :
    formComponent k' r' ψ = if k' = k ∧ r' = r then ψ else 0 :=
  formComponent_of_isPolyFormComponent hψ

/-- **[BDS05, §6], p. 28**: `𝓛_E φ_k^r = (E⌋d + dE⌋)φ_k^r = (k + r)φ_k^r`. -/
theorem section_6_eigen {k r : ℕ} {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ}
    (hφ : IsPolyFormComponent k r φ) : (polyCalculus (m + 1)).lieEuler φ = ((k : ℝ) + r) • φ :=
  lieEuler_of_component hφ

/-- **[BDS05, §6], p. 28**: `𝓛_E^{−1}φ_k^r = (k + r)^{−1}φ_k^r`. -/
theorem section_6_inverse_eigen {k r : ℕ}
    {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ} (hφ : IsPolyFormComponent k r φ) :
    lieEulerInv (m + 1) φ = ((k : ℝ) + r)⁻¹ • φ :=
  lieEulerInv_of_component hφ

/-- **[BDS05, §6], p. 28**: `𝓛_E^{−1}𝓛_E φ = 𝓛_E𝓛_E^{−1}φ = φ`, `φ` without constant scalar
part. -/
theorem section_6_inverse (φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ)
    (hφ : (φ ∅).coeff 0 = 0) :
    lieEulerInv (m + 1) ((polyCalculus (m + 1)).lieEuler φ) = φ ∧
      (polyCalculus (m + 1)).lieEuler (lieEulerInv (m + 1) φ) = φ :=
  lieEulerInv_lieEuler φ hφ

/-- **[BDS05, §6], p. 28**: `𝓛_E^{−1}d = d𝓛_E^{−1}`. -/
theorem section_6_commute_d :
    lieEulerInv (m + 1) * (polyCalculus (m + 1)).d = (polyCalculus (m + 1)).d * lieEulerInv (m + 1) :=
  lieEulerInv_d

/-- **[BDS05, §6], p. 28**: `𝓛_E^{−1}E⌋ = E⌋𝓛_E^{−1}`. -/
theorem section_6_commute_eulerContract :
    lieEulerInv (m + 1) * (polyCalculus (m + 1)).eulerContract =
      (polyCalculus (m + 1)).eulerContract * lieEulerInv (m + 1) :=
  lieEulerInv_eulerContract

/-- **[BDS05, §6], p. 28**: for `φ` without scalar part,
`φ = 𝓛_E^{−1}E⌋dφ + 𝓛_E^{−1}dE⌋φ = 𝓛_E^{−1}E⌋dφ + d𝓛_E^{−1}E⌋φ`. -/
theorem section_6_inversion {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ}
    (hφ : φ ∅ = 0) :
    φ = lieEulerInv (m + 1) ((polyCalculus (m + 1)).eulerContract ((polyCalculus (m + 1)).d φ)) +
        lieEulerInv (m + 1) ((polyCalculus (m + 1)).d ((polyCalculus (m + 1)).eulerContract φ)) ∧
      φ = lieEulerInv (m + 1) ((polyCalculus (m + 1)).eulerContract ((polyCalculus (m + 1)).d φ)) +
        (polyCalculus (m + 1)).d (lieEulerInv (m + 1) ((polyCalculus (m + 1)).eulerContract φ)) :=
  eq_lieEulerInv_add hφ

/-- **[BDS05, §6], p. 28**: the Poincaré lemma for closed polynomial forms,
`φ_closed = d(𝓛_E^{−1}E⌋φ_closed) = d(E⌋𝓛_E^{−1}φ_closed)`. -/
theorem section_6_closed {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ} (hφ : φ ∅ = 0)
    (hdφ : (polyCalculus (m + 1)).d φ = 0) :
    φ = (polyCalculus (m + 1)).d (lieEulerInv (m + 1) ((polyCalculus (m + 1)).eulerContract φ)) ∧
      φ = (polyCalculus (m + 1)).d ((polyCalculus (m + 1)).eulerContract (lieEulerInv (m + 1) φ)) :=
  eq_d_lieEulerInv_of_closed hφ hdφ

/-- **[BDS05, §6], pp. 28–29**: the Poincaré lemma for a closed real-analytic `r`-form on `B(0, R)`,
here with `R` the radius of the power series `p_A` of the coefficients at `0`: the homogeneous
expansion `∑ₖ ω_k^r`, `ω_k^r ∈ Φ_k^r`, converges locally uniformly on `B(0, R)`, `∑ₖ 𝓛_E^{−1}ω_k^r`
converges to `𝓛_E^{−1}ω^r`, and `ω^r = d(E⌋𝓛_E^{−1}ω^r)`. -/
theorem section_6_analytic {R : ℝ} (hR : 0 < R) {r : ℕ} (hr : 1 ≤ r)
    {w : Finset (Fin (m + 1)) → smoothOnZero (Metric.ball (0 : EuclideanPoint (m + 1)) R)}
    (hw : IsFormDegree r w) (hdw : (smoothFormCalculus Metric.isOpen_ball).d w = 0)
    {p : Finset (Fin (m + 1)) → FormalMultilinearSeries ℝ (EuclideanPoint (m + 1)) ℝ}
    (hp : ∀ A, HasFPowerSeriesOnBall ((w A : smoothOnZero _) : EuclideanPoint (m + 1) → ℝ) (p A) 0
      (ENNReal.ofReal R)) :
    (∀ k, IsPolyFormComponent k r (taylorForm r p k)) ∧
    (∀ A, TendstoLocallyUniformlyOn
      (fun N x => ∑ k ∈ Finset.range N, MvPolynomial.eval x (taylorForm r p k A))
      ((w A : smoothOnZero _) : EuclideanPoint (m + 1) → ℝ) Filter.atTop (Metric.ball 0 R)) ∧
    (∀ x ∈ Metric.ball (0 : EuclideanPoint (m + 1)) R, ∀ A, Filter.Tendsto
      (fun N => ∑ k ∈ Finset.range N, ((k : ℝ) + r)⁻¹ * MvPolynomial.eval x (taylorForm r p k A))
      Filter.atTop (nhds ((((formRayIntegral Metric.isOpen_ball (starConvex_ball_zero hR) r w) A :
        smoothOnZero _) : EuclideanPoint (m + 1) → ℝ) x))) ∧
      w = (smoothFormCalculus Metric.isOpen_ball).d ((smoothFormCalculus Metric.isOpen_ball).eulerContract
        (formRayIntegral Metric.isOpen_ball (starConvex_ball_zero hR) r w)) :=
  ⟨isPolyFormComponent_taylorForm r p, form_analytic_poincare hR hr hw hdw hp⟩

/-- **[BDS05, §6], p. 28, as printed**: "let `ω^r` be a closed real-analytic `r`-form in a ball
`B(0, R)`; then the series `ω^r = ∑ₖ ω_k^r`, `ω_k^r ∈ Φ_k^r`, converges [on] `B(0, R)`".  False:
the closed `2`-form `(1 + x₀²)^{−1} dx⁰ ∧ dx¹`, real-analytic on `B(0, 2) ⊆ ℝ²`, is the sum on the
ball of no series of homogeneous polynomial forms (on the line `(t, 0)` it would be a power series
summing to `(1 + t²)^{−1}` on `(−2, 2)`). -/
theorem section_6_analytic_printed :
    ¬ ∀ (n r : ℕ) (R : ℝ) (w : Finset (Fin n) → smoothOnZero (Metric.ball (0 : Fin n → ℝ) R)),
      IsFormDegree r w → (smoothFormCalculus Metric.isOpen_ball).d w = 0 →
      (∀ A, AnalyticOnNhd ℝ ((w A : smoothOnZero _) : (Fin n → ℝ) → ℝ) (Metric.ball 0 R)) →
      ∃ wk : ℕ → Finset (Fin n) → MvPolynomial (Fin n) ℝ, (∀ k, IsPolyFormComponent k r (wk k)) ∧
        ∀ A, ∀ x ∈ Metric.ball (0 : Fin n → ℝ) R, Filter.Tendsto
          (fun N => ∑ k ∈ Finset.range N, MvPolynomial.eval x (wk k A)) Filter.atTop
          (nhds (((w A : smoothOnZero _) : (Fin n → ℝ) → ℝ) x)) :=
  not_forall_homogeneous_expansion_printed

/-- **[BDS05, §6], p. 29**: the Poincaré lemma for a closed `r`-form real-analytic at `0`, by the
Euler operator: on some ball `B(0, ρ) ⊆ Ω`, `ω^r = d(E⌋𝓛_E^{−1}ω^r)`. -/
theorem section_6_analyticAt {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) (h0 : 0 ∈ Ω)
    {r : ℕ} (hr : 1 ≤ r) {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w)
    (hdw : (smoothFormCalculus hΩ).d w = 0)
    (han : ∀ A, AnalyticAt ℝ ((w A : smoothOnZero Ω) : EuclideanPoint (m + 1) → ℝ) 0) :
    ∃ ρ : ℝ, ∃ hρ : 0 < ρ, ∃ hρΩ : Metric.ball 0 ρ ⊆ Ω,
      (fun A => smoothOnZeroRestrict hρΩ (w A)) =
        (smoothFormCalculus Metric.isOpen_ball).d ((smoothFormCalculus Metric.isOpen_ball).eulerContract
          (formRayIntegral Metric.isOpen_ball (starConvex_ball_zero hρ) r
            fun A => smoothOnZeroRestrict hρΩ (w A))) :=
  form_analyticAt_poincare hΩ h0 hr hw hdw han

/-- **[BDS05, §6, Remark 6.1 (i)], p. 29**: `𝓛*_E φ_k^r = (k + m + 1 − r)φ_k^r`. -/
theorem remark_6_1_i {k r : ℕ} {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ}
    (hφ : IsPolyFormComponent k r φ) :
    (polyCalculus (m + 1)).lieEulerStar φ = ((k : ℝ) + (((m + 1 : ℕ) : ℝ) - r)) • φ :=
  lieEulerStar_of_component hφ

/-- **[BDS05, §6, Remark 6.1 (ii)], p. 29**: `d*𝓛*_E = d*E⌉d* = 𝓛*_E d*`. -/
theorem remark_6_1_ii_dStar :
    (polyCalculus (m + 1)).dStar * (polyCalculus (m + 1)).lieEulerStar =
        (polyCalculus (m + 1)).dStar * (polyCalculus (m + 1)).eulerInflate *
          (polyCalculus (m + 1)).dStar ∧
      (polyCalculus (m + 1)).lieEulerStar * (polyCalculus (m + 1)).dStar =
        (polyCalculus (m + 1)).dStar * (polyCalculus (m + 1)).eulerInflate *
          (polyCalculus (m + 1)).dStar :=
  (polyCalculus (m + 1)).dStar_commute_lieEulerStar

/-- **[BDS05, §6, Remark 6.1 (ii)], p. 29**: `E⌉𝓛*_E = E⌉d*E⌉ = 𝓛*_E E⌉`. -/
theorem remark_6_1_ii_eulerInflate :
    (polyCalculus (m + 1)).eulerInflate * (polyCalculus (m + 1)).lieEulerStar =
        (polyCalculus (m + 1)).eulerInflate * (polyCalculus (m + 1)).dStar *
          (polyCalculus (m + 1)).eulerInflate ∧
      (polyCalculus (m + 1)).lieEulerStar * (polyCalculus (m + 1)).eulerInflate =
        (polyCalculus (m + 1)).eulerInflate * (polyCalculus (m + 1)).dStar *
          (polyCalculus (m + 1)).eulerInflate :=
  (polyCalculus (m + 1)).eulerInflate_commute_lieEulerStar

/-- **[BDS05, §6, Remark 6.1 (iii)], p. 29**: `φ = (𝓛*_E^{−1}E⌉d* + 𝓛*_E^{−1}d*E⌉)φ` for `φ` without
constant `(m + 1)`-form part. -/
theorem remark_6_1_iii {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ}
    (hφ : (φ Finset.univ).coeff 0 = 0) :
    φ = lieEulerStarInv (m + 1) ((polyCalculus (m + 1)).eulerInflate ((polyCalculus (m + 1)).dStar φ)) +
        lieEulerStarInv (m + 1) ((polyCalculus (m + 1)).dStar ((polyCalculus (m + 1)).eulerInflate φ)) :=
  eq_lieEulerStarInv_add hφ

/-- **[BDS05, §6, Remark 6.1 (iii)], p. 29, as printed**, refuted: for every operator `T` the
formula `φ = (TE⌉d* + Td*E⌉)φ` fails on the constant form `dx⁰ ∧ ⋯ ∧ dx^m`. -/
theorem remark_6_1_iii_printed
    (T : Module.End ℝ (Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ)) :
    ¬ ∀ φ, φ = T ((polyCalculus (m + 1)).eulerInflate ((polyCalculus (m + 1)).dStar φ)) +
        T ((polyCalculus (m + 1)).dStar ((polyCalculus (m + 1)).eulerInflate φ)) :=
  not_forall_eq_lieEulerStarInv_add_printed T

/-- **[BDS05, §6, Remark 6.1 (iv)], p. 29**: a co-closed polynomial form without constant
`(m + 1)`-form part is `φ = 𝓛*_E^{−1}d*E⌉φ = d*(𝓛*_E^{−1}E⌉φ)`. -/
theorem remark_6_1_iv {φ : Finset (Fin (m + 1)) → MvPolynomial (Fin (m + 1)) ℝ}
    (hφ : (φ Finset.univ).coeff 0 = 0) (hdφ : (polyCalculus (m + 1)).dStar φ = 0) :
    φ = lieEulerStarInv (m + 1) ((polyCalculus (m + 1)).dStar ((polyCalculus (m + 1)).eulerInflate φ)) ∧
      φ = (polyCalculus (m + 1)).dStar (lieEulerStarInv (m + 1) ((polyCalculus (m + 1)).eulerInflate φ)) :=
  eq_dStar_lieEulerStarInv_of_coclosed hφ hdφ

/-! ### §7: Differential forms versus multivector functions -/

/-- **[BDS05, §7], p. 30**: the Dirac operator of the Cartan algebra, `Dω = D ∨ ω`, is
`D = d + d* = ∑ⱼ (Dxʲ ∨)∂ⱼ`, and it corresponds to `∂`. -/
theorem section_7_dirac {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω)
    (w : Finset (Fin (m + 1)) → smoothOnZero Ω) :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.hodgeDirac w) =
      (multivectorCalculus hΩ).hodgeDirac (formMultivectorEquiv Ω w) :=
  formMultivectorEquiv_hodgeDirac hΩ w

end CliffordAnalysis.BDS05
