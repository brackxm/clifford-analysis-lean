/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.OuterProduct
public import CliffordAnalysis.Smooth.Euler
public import CliffordAnalysis.Smooth.SpinorForms.SpinorFormsLocal
public import CliffordAnalysis.Polynomial.CliffordHStar
public import ClassicalAnalysis.Forms.CoordinateSmooth

/-!
# Multi-vector functions: `∂^±`, the modified Dirac operator and the forms they mirror

[BDS05, §§2 and 4].  For a vector `u` and an `r`-vector `a`, `u · a = [ua]_{r−1}` and
`u ∧ a = [ua]_{r+1}` (`vectorInner`, `vectorOuter`), and on the right `a · u = [au]_{r−1}`,
`a ∧ u = [au]_{r+1}` (`rightVectorInner`, `rightVectorOuter`), `a · u = (−1)^{r+1} u · a`,
`a ∧ u = (−1)^r u ∧ a`.  The operators `uᵢ ∧`, `−uᵢ ·` obey the relations of `dxⁱ ∧` and
`∂_{xᵢ} ⌋` (`vectorOuter_vectorOuter_add`, `vectorInner_vectorInner_add`,
`vectorInner_vectorOuter_add`), and on monomials `eⱼ ∧ e_A = ε(j, A) e_{A∪{j}}` (`j ∉ A`),
`eⱼ · e_A = −ε(j, A∖{j}) e_{A∖{j}}` (`j ∈ A`) with the sign `ε` of the coordinate forms
(`vectorOuter_gen_monomial_eq`, `vectorInner_gen_monomial_eq`).

On functions: `∂^−F = ∑ⱼ eⱼ · ∂ⱼF`, `∂^+F = ∑ⱼ eⱼ ∧ ∂ⱼF` (`smoothDiracInner`, `smoothDiracOuter`,
moved here from `Spherical/MultivectorSphericalMonogenic.lean`), with `∂ = ∂^− + ∂^+`; on the right
`F∂^− = ∑ⱼ ∂ⱼF · eⱼ`, `F∂^+ = ∑ⱼ ∂ⱼF ∧ eⱼ` (`smoothRightDiracInner`, `smoothRightDiracOuter`).
The grade projection `[·]_r` is `gradeProj`.

The space `𝓔(Ω)` of smooth multi-vector functions on an open `Ω` is `multivectorOnZero Ω` (each
function extended by `0` off `Ω`, as `ClassicalAnalysis.smoothOnZero`), and on it
`multivectorCalculus` realizes `ClassicalAnalysis.FormCalculus` with `Wⱼ = eⱼ ∧`, `Cⱼ = −eⱼ ·`:
`d` is `∂^+`, `d*` is `∂^−`, `hodgeDirac` is `∂`, `hodgeDiracTilde` is `∂̃ = ∂^+ − ∂^−`,
`eulerContract` is `−x ·`, `eulerInflate` is `−x ∧`, `degreeOp` is `∂^+⌋`, `codegreeOp` is `∂^−⌉`.
The coefficient map `ω ↦ ∑_A ω_A e_A` (`formMultivectorEquiv`) is a linear isomorphism from the
smooth forms of `ClassicalAnalysis/Forms/CoordinateSmooth.lean` onto `𝓔(Ω)`, sending `dxʲ ∧` to
`eⱼ ∧`, `∂_{xⱼ}⌋` to `−eⱼ ·` and the coefficient operators to themselves
(`formMultivectorEquiv_conj_*`), hence `d ↦ ∂^+`, `d* ↦ ∂^−`, `D ↦ ∂` and every operator of the
calculus to its namesake, and `r`-forms to `r`-vector functions
(`isMultivectorGrade_formMultivectorEquiv_iff`, `formMultivectorEquiv_d`, …).

Further:

* `multivectorCalculus_d_apply`, `…_dStar_apply`, `…_hodgeDirac_apply`, `…_laplacian_apply`,
  `…_euler_apply`, `…_eulerContract_apply`, `…_eulerInflate_apply`, `…_degreeOp_apply`,
  `…_codegreeOp_apply` — the operators at a point of `Ω`;
* `multivectorCalculus_degreeOp_of_grade`, `…_codegreeOp_of_grade` — `∂^+⌋F_r = rF_r`,
  `∂^−⌉F_r = (m − r)F_r`; `multivectorCalculus_lieEuler_of_grade`, `…_of_homogeneous`,
  `form_lieEuler_of_degree`, `form_lieEuler_of_homogeneous` — [BDS05, Corollaries 4.4, 4.5, 4.8,
  4.9]; `multivectorCalculus_euler_of_homogeneous`, `form_euler_of_homogeneous` — Euler's identity;
* `gradeProj_ι_mul`, `gradeProj_smoothDirac`, `gradeProj_smoothRightDirac`,
  `smoothDirac_eq_zero_iff_smoothRightDirac_eq_zero` — `u · v_r = [uv_r]_{r−1}`,
  `[∂F_r]_{r∓1}`, `[F_r∂]_{r∓1}`, the system (I); `parityProj`,
  `smoothDirac_eq_zero_iff_even_odd` — `F` monogenic iff `F_E` and `F_O` are;
* `IsMultivectorGrade.d`, `.dStar`, `.dStar_zero`, `.eq_zero`, `hodgeDirac_eq_zero_iff`,
  `hodgeDiracTilde_eq_zero_iff`, `form_hodgeDirac_eq_zero_iff_and` — grades and the systems (I),
  (II);
* `mvRightTilde`, `mvRightDirac`, `mvInvolute`, `hodgeDirac_eq_mvRightTilde_mvInvolute`,
  `neg_laplacian_eq_involute`, … — `F∂̃`, `F∂`, `F^*` and the formulas of the main involution;
* `complementSign_smul_monomial_compl` — `*e_A = (−1)^r e_M e_A^†`; `vectorInner_eq_witt` — the de
  Witt basis; `neg_vectorInnerL_vectorOuterL_relations` — the Clifford form of Lemma 4.1;
  `form_lie_commute` — `𝓛_v` commutes with `d` and `v⌋`;
* `not_forall_dPlus_eq_zero_iff_monogenic_printed`, `…_dMinus_…` — the claims after
  [BDS05, Proposition 5.2] fail;
* `mvMulPseudoscalar` — `F ↦ F e_M`, `e_M = e₀ ⋯ e_m`: `u ∧ (a e_M) = (u · a) e_M`,
  `u · (a e_M) = (u ∧ a) e_M` (`vectorOuter_mul_pseudoscalar`, `vectorInner_mul_pseudoscalar`), so
  `∂^+(F e_M) = (∂^−F) e_M`, `∂^−(F e_M) = (∂^+F) e_M` (`d_mvMulPseudoscalar`,
  `dStar_mvMulPseudoscalar`), `r`-vectors to `(m + 1 − r)`-vectors, `(F e_M) e_M = ±F`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff symmDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## `s`-vectors and the Dirac operator on them -/

/-- A combination of `s`-vectors is an `s`-vector. -/
theorem sum_smul_mem_euclideanGrade {ι : Type*} [Fintype ι] {b : ι → EuclideanCliffordAlgebra m}
    {s : ℕ} (hb : ∀ k, b k ∈ euclideanGrade m s) (a : ι → ℝ) :
    ∑ k, a k • b k ∈ euclideanGrade m s :=
  Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hb k)

/-- **The coordinate derivatives of an `r`-vector valued function are `r`-vectors.** -/
theorem smoothPartial_mem_euclideanGrade {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade m r) (j : Fin m) (x : EuclideanPoint m) :
    smoothPartial j F x ∈ euclideanGrade m r := by
  rw [mem_euclideanGrade_iff]
  intro A hA
  by_contra hcard
  apply hA
  have h0 : ∀ y, euclideanCliffordCoordinateEquiv m (F y) A = 0 := fun y =>
    repr_eq_zero_of_mem_euclideanGrade (hF y) hcard
  change euclideanCliffordCoordinateEquiv m (smoothPartial j F x) A = 0
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]
  rw [show (fun t : ℝ => euclideanCliffordCoordinateEquiv m (F (Function.update x j t)) A) =
    fun _ => 0 from funext fun t => h0 _, deriv_const]

/-- `u · a = ½ua − ½(−1)^s au` for an `s`-vector `a`. -/
theorem vectorInner_eq_of_mem_euclideanGrade {s : ℕ} (u : Fin m → ℝ)
    {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m s) :
    vectorInner u a = (2⁻¹ : ℝ) • (ιₘ u * a) + (-(2⁻¹ : ℝ) * (-1) ^ s) • (a * ιₘ u) := by
  rw [vectorInner, involute_eq_neg_one_pow_smul ha, smul_mul_assoc, smul_sub]
  module

/-- `u ∧ a = ½ua + ½(−1)^s au` for an `s`-vector `a`. -/
theorem vectorOuter_eq_of_mem_euclideanGrade {s : ℕ} (u : Fin m → ℝ)
    {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m s) :
    vectorOuter u a = (2⁻¹ : ℝ) • (ιₘ u * a) + ((2⁻¹ : ℝ) * (-1) ^ s) • (a * ιₘ u) := by
  rw [vectorOuter, involute_eq_neg_one_pow_smul ha, smul_mul_assoc, smul_add]
  module

/-- **`au = (−1)^{s−1}u · a + (−1)^s u ∧ a`** for an `s`-vector `a`, `s ≥ 1`: the
`(s − 1)`-vector part of `au` is `(−1)^{s−1}u · a` and its `(s + 1)`-vector part
`(−1)^s u ∧ a` [BDKD05, p. 9]. -/
theorem mul_ι_eq_vectorInner_add_vectorOuter {s : ℕ} (hs : 1 ≤ s) (u : Fin m → ℝ)
    {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m s) :
    a * ιₘ u = ((-1 : ℝ) ^ (s - 1)) • vectorInner u a + ((-1 : ℝ) ^ s) • vectorOuter u a := by
  rw [vectorInner_eq_of_mem_euclideanGrade u ha, vectorOuter_eq_of_mem_euclideanGrade u ha]
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  have h2 : (-1 : ℝ) ^ t * (-1) ^ t = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  generalize (-1 : ℝ) ^ t = ε at h2 ⊢
  match_scalars <;> linarith [h2]

/-! ## The Dirac operator on `s`-vector valued functions: `∂^∓F = [∂F]_{s∓1}` -/

/-- **`∂^−F = ∂ • F = ∑ⱼ eⱼ · ∂ⱼF`** [BDKD05, p. 8]: for an `s`-vector valued `F` the
`(s − 1)`-vector part of `∂F`. -/
def smoothDiracInner (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  ∑ j, vectorInner (standardBasisVector j) (smoothPartial j F x)

/-- **`∂^+F = ∂ ∧ F = ∑ⱼ eⱼ ∧ ∂ⱼF`** [BDKD05, p. 8]: for an `s`-vector valued `F` the
`(s + 1)`-vector part of `∂F`. -/
def smoothDiracOuter (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  ∑ j, vectorOuter (standardBasisVector j) (smoothPartial j F x)

/-- **`∂F = ∂^−F + ∂^+F`**. -/
theorem smoothDiracInner_add_smoothDiracOuter (F : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) :
    smoothDiracInner F x + smoothDiracOuter F x = smoothDirac F x := by
  simp only [smoothDiracInner, smoothDiracOuter, ← Finset.sum_add_distrib,
    vectorInner_add_vectorOuter, smoothDirac, smul_eq_mul]

theorem smoothDiracInner_mem_euclideanGrade {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    smoothDiracInner F x ∈ euclideanGrade m (r - 1) :=
  Submodule.sum_mem _ fun j _ =>
    vectorInner_mem_euclideanGrade _ (smoothPartial_mem_euclideanGrade hF j x)

theorem smoothDiracOuter_mem_euclideanGrade {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    smoothDiracOuter F x ∈ euclideanGrade m (r + 1) :=
  Submodule.sum_mem _ fun j _ =>
    vectorOuter_mem_euclideanGrade _ (smoothPartial_mem_euclideanGrade hF j x)

theorem vectorInner_smul (u : Fin m → ℝ) (c : ℝ) (a : EuclideanCliffordAlgebra m) :
    vectorInner u (c • a) = c • vectorInner u a := by
  simp only [vectorInner, map_smul, mul_smul_comm, smul_mul_assoc]
  module

theorem vectorOuter_smul (u : Fin m → ℝ) (c : ℝ) (a : EuclideanCliffordAlgebra m) :
    vectorOuter u (c • a) = c • vectorOuter u a := by
  simp only [vectorOuter, map_smul, mul_smul_comm, smul_mul_assoc]
  module

/-! ## The grade projection -/

/-- **The projection `[·]_r` onto the `r`-vectors**: keep the coefficients of the `e_A`, `#A = r`. -/
def gradeProj (m r : ℕ) : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun A => if A.card = r then LinearMap.proj A else 0) ∘ₗ
      (euclideanCliffordCoordinateEquiv m).toLinearMap

theorem coord_gradeProj (r : ℕ) (a : EuclideanCliffordAlgebra m) (A : Finset (Fin m)) :
    euclideanCliffordCoordinateEquiv m (gradeProj m r a) A =
      if A.card = r then euclideanCliffordCoordinateEquiv m a A else 0 := by
  simp only [gradeProj, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
  split_ifs <;> simp

theorem gradeProj_mem (r : ℕ) (a : EuclideanCliffordAlgebra m) : gradeProj m r a ∈ euclideanGrade m r := by
  rw [mem_euclideanGrade_iff]
  intro A hA
  by_contra h
  exact hA (by change euclideanCliffordCoordinateEquiv m _ A = 0; simp [coord_gradeProj, h])

theorem gradeProj_of_mem {r : ℕ} {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m r) :
    gradeProj m r a = a := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext A
  rw [coord_gradeProj]
  split_ifs with h
  · rfl
  · exact (repr_eq_zero_of_mem_euclideanGrade ha h).symm

theorem gradeProj_of_mem_of_ne {r s : ℕ} {a : EuclideanCliffordAlgebra m}
    (ha : a ∈ euclideanGrade m s) (h : s ≠ r) : gradeProj m r a = 0 := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext A
  rw [coord_gradeProj, map_zero]
  split_ifs with hA
  · exact repr_eq_zero_of_mem_euclideanGrade ha (by omega)
  · rfl

/-- `a = ∑_{r ≤ m} [a]_r`. -/
theorem sum_gradeProj (a : EuclideanCliffordAlgebra m) :
    ∑ r ∈ Finset.range (m + 1), gradeProj m r a = a := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext A
  rw [map_sum, Finset.sum_apply]
  simp only [coord_gradeProj]
  rw [Finset.sum_ite_eq]
  have := A.card_le_univ
  simp only [Fintype.card_fin] at this
  simp [Finset.mem_range.2 (show A.card < m + 1 by omega)]

/-! ## The right inner and outer products with a vector -/

/-- The right inner product `a · u = ½(au − uâ)`: for an `r`-vector `a` the `(r − 1)`-vector part
of `au`. -/
def rightVectorInner (a : EuclideanCliffordAlgebra m) (u : Fin m → ℝ) : EuclideanCliffordAlgebra m :=
  (2⁻¹ : ℝ) • (a * ιₘ u - ιₘ u * CliffordAlgebra.involute a)

/-- The right outer product `a ∧ u = ½(au + uâ)`: for an `r`-vector `a` the `(r + 1)`-vector part
of `au`. -/
def rightVectorOuter (a : EuclideanCliffordAlgebra m) (u : Fin m → ℝ) : EuclideanCliffordAlgebra m :=
  (2⁻¹ : ℝ) • (a * ιₘ u + ιₘ u * CliffordAlgebra.involute a)

theorem rightVectorInner_add_rightVectorOuter (a : EuclideanCliffordAlgebra m) (u : Fin m → ℝ) :
    rightVectorInner a u + rightVectorOuter a u = a * ιₘ u := by
  rw [rightVectorInner, rightVectorOuter, ← smul_add]
  module

/-- `a · u = (−1)^{r+1} u · a` for an `r`-vector `a`. -/
theorem rightVectorInner_eq {r : ℕ} {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m r)
    (u : Fin m → ℝ) : rightVectorInner a u = ((-1 : ℝ) ^ (r + 1)) • vectorInner u a := by
  rw [rightVectorInner, vectorInner, involute_eq_neg_one_pow_smul ha, mul_smul_comm,
    smul_mul_assoc, pow_succ]
  rcases neg_one_pow_eq_or ℝ r with h | h <;> rw [h] <;> module

/-- `a ∧ u = (−1)^r u ∧ a` for an `r`-vector `a`. -/
theorem rightVectorOuter_eq {r : ℕ} {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m r)
    (u : Fin m → ℝ) : rightVectorOuter a u = ((-1 : ℝ) ^ r) • vectorOuter u a := by
  rw [rightVectorOuter, vectorOuter, involute_eq_neg_one_pow_smul ha, mul_smul_comm,
    smul_mul_assoc]
  rcases neg_one_pow_eq_or ℝ r with h | h <;> rw [h] <;> module

/-- `F∂^− = ∑ⱼ ∂ⱼF · eⱼ`. -/
def smoothRightDiracInner (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  ∑ j, rightVectorInner (smoothPartial j F x) (standardBasisVector j)

/-- `F∂^+ = ∑ⱼ ∂ⱼF ∧ eⱼ`. -/
def smoothRightDiracOuter (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  ∑ j, rightVectorOuter (smoothPartial j F x) (standardBasisVector j)

/-- **`F∂ = F∂^− + F∂^+`**. -/
theorem smoothRightDiracInner_add_smoothRightDiracOuter
    (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    smoothRightDiracInner F x + smoothRightDiracOuter F x = smoothRightDirac F x := by
  simp only [smoothRightDiracInner, smoothRightDiracOuter, ← Finset.sum_add_distrib,
    rightVectorInner_add_rightVectorOuter, smoothRightDirac]

/-- **`[∂F_r]_{r−1} = (−1)^{r+1}[F_r∂]_{r−1}`**: `∑ⱼ eⱼ · ∂ⱼF = (−1)^{r+1} ∑ⱼ ∂ⱼF · eⱼ`. -/
theorem smoothDiracInner_eq_smoothRightDiracInner {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    smoothDiracInner F x = ((-1 : ℝ) ^ (r + 1)) • smoothRightDiracInner F x := by
  simp only [smoothRightDiracInner, smoothDiracInner, Finset.smul_sum,
    rightVectorInner_eq (smoothPartial_mem_euclideanGrade hF _ x), smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

/-- **`[∂F_r]_{r+1} = (−1)^r[F_r∂]_{r+1}`**: `∑ⱼ eⱼ ∧ ∂ⱼF = (−1)^r ∑ⱼ ∂ⱼF ∧ eⱼ`. -/
theorem smoothDiracOuter_eq_smoothRightDiracOuter {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    smoothDiracOuter F x = ((-1 : ℝ) ^ r) • smoothRightDiracOuter F x := by
  simp only [smoothRightDiracOuter, smoothDiracOuter, Finset.smul_sum,
    rightVectorOuter_eq (smoothPartial_mem_euclideanGrade hF _ x), smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

theorem smoothRightDiracInner_mem_euclideanGrade {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    smoothRightDiracInner F x ∈ euclideanGrade m (r - 1) := by
  have h := smoothDiracInner_eq_smoothRightDiracInner hF x
  have h2 : smoothRightDiracInner F x = ((-1 : ℝ) ^ (r + 1)) • smoothDiracInner F x := by
    rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [h2]
  exact Submodule.smul_mem _ _ (smoothDiracInner_mem_euclideanGrade hF x)

theorem smoothRightDiracOuter_mem_euclideanGrade {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    smoothRightDiracOuter F x ∈ euclideanGrade m (r + 1) := by
  have h := smoothDiracOuter_eq_smoothRightDiracOuter hF x
  have h2 : smoothRightDiracOuter F x = ((-1 : ℝ) ^ r) • smoothDiracOuter F x := by
    rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [h2]
  exact Submodule.smul_mem _ _ (smoothDiracOuter_mem_euclideanGrade hF x)

/-! ## The relations of `eᵢ ∧` and `−eᵢ ·` -/

theorem vectorOuter_add_left (u v : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    vectorOuter (u + v) a = vectorOuter u a + vectorOuter v a := by
  simp only [vectorOuter, map_add, add_mul, mul_add]; module

theorem vectorInner_add_left (u v : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    vectorInner (u + v) a = vectorInner u a + vectorInner v a := by
  simp only [vectorInner, map_add, add_mul, mul_add]; module

theorem vectorOuter_add (u : Fin m → ℝ) (a b : EuclideanCliffordAlgebra m) :
    vectorOuter u (a + b) = vectorOuter u a + vectorOuter u b := by
  simp only [vectorOuter, map_add, add_mul, mul_add]; module

theorem vectorInner_add (u : Fin m → ℝ) (a b : EuclideanCliffordAlgebra m) :
    vectorInner u (a + b) = vectorInner u a + vectorInner u b := by
  simp only [vectorInner, map_add, add_mul, mul_add]; module

/-- `u ∧ (v ∧ a) + v ∧ (u ∧ a) = 0`. -/
theorem vectorOuter_vectorOuter_add (u v : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    vectorOuter u (vectorOuter v a) + vectorOuter v (vectorOuter u a) = 0 := by
  have h := vectorOuter_vectorOuter (u + v) a
  simp only [vectorOuter_add_left, vectorOuter_add, vectorOuter_vectorOuter, zero_add,
    add_zero] at h
  rw [add_comm]; exact h

/-- `u · (v · a) + v · (u · a) = 0`. -/
theorem vectorInner_vectorInner_add (u v : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    vectorInner u (vectorInner v a) + vectorInner v (vectorInner u a) = 0 := by
  have h := vectorInner_vectorInner (u + v) a
  simp only [vectorInner_add_left, vectorInner_add, vectorInner_vectorInner, zero_add,
    add_zero] at h
  rw [add_comm]; exact h

/-- `u · (v ∧ a) + v ∧ (u · a) = −⟨u, v⟩ a`. -/
theorem vectorInner_vectorOuter_add (u v : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    vectorInner u (vectorOuter v a) + vectorOuter v (vectorInner u a) = (-dotProduct u v) • a := by
  have h := vectorInner_cliffordOuter_ι u v a
  rw [cliffordOuter_ι, cliffordOuter_ι, polar_euclideanQuadraticForm_eq_sum] at h
  rw [h]
  congr 1
  simp only [dotProduct]
  ring

/-! ## On monomials -/

/-- `eⱼ e_A = ε(j, A) e_{A ∪ {j}}` for `j ∉ A`. -/
theorem gen_mul_monomial_of_notMem {j : Fin m} {A : Finset (Fin m)} (hj : j ∉ A) :
    ιₘ (standardBasisVector j) * euclideanCliffordMonomial m A =
      wedgeSign j A • euclideanCliffordMonomial m (insert j A) := by
  simp only [gen_mul_euclideanCliffordMonomial, hj, ↓reduceIte, add_zero, wedgeSign,
    symmDiff_singleton_eq]

/-- `eⱼ e_A = −ε(j, A ∖ {j}) e_{A ∖ {j}}` for `j ∈ A`. -/
theorem gen_mul_monomial_of_mem {j : Fin m} {A : Finset (Fin m)} (hj : j ∈ A) :
    ιₘ (standardBasisVector j) * euclideanCliffordMonomial m A =
      (-wedgeSign j (A.erase j)) • euclideanCliffordMonomial m (A.erase j) := by
  simp only [gen_mul_euclideanCliffordMonomial, hj, ↓reduceIte, wedgeSign, symmDiff_singleton_eq,
    pow_succ, Finset.filter_erase, Finset.erase_eq_of_notMem (show j ∉ A.filter (· < j) by simp),
    mul_neg_one, neg_smul]

/-- **`eⱼ ∧ e_A = ε(j, A) e_{A∪{j}}`** for `j ∉ A`, and `0` for `j ∈ A`. -/
theorem vectorOuter_gen_monomial_eq (j : Fin m) (A : Finset (Fin m)) :
    vectorOuter (standardBasisVector j) (euclideanCliffordMonomial m A) =
      if j ∈ A then 0 else wedgeSign j A • euclideanCliffordMonomial m (insert j A) := by
  rw [vectorOuter_gen_monomial]
  split_ifs with h
  · rfl
  · exact gen_mul_monomial_of_notMem h

/-- **`eⱼ · e_A = −ε(j, A∖{j}) e_{A∖{j}}`** for `j ∈ A` (the paper's `∑ₖ (−1)ᵏ δ_{j iₖ} e_{A∖{iₖ}}`),
and `0` for `j ∉ A`. -/
theorem vectorInner_gen_monomial_eq (j : Fin m) (A : Finset (Fin m)) :
    vectorInner (standardBasisVector j) (euclideanCliffordMonomial m A) =
      if j ∈ A then (-wedgeSign j (A.erase j)) • euclideanCliffordMonomial m (A.erase j) else 0 := by
  rw [vectorInner_gen_monomial]
  split_ifs with h
  · exact gen_mul_monomial_of_mem h
  · rfl

/-! ## Coordinates of `eⱼ ∧ a` and `eⱼ · a` -/

local notation "𝒞" => euclideanCliffordCoordinateEquiv m

theorem coord_monomial (A B : Finset (Fin m)) :
    𝒞 (euclideanCliffordMonomial m A) B = if A = B then 1 else 0 := by
  rw [← euclideanCliffordBasis_eq_monomial, euclideanCliffordCoordinateEquiv_basis_apply]

/-- **The coefficients of `eⱼ ∧ a`**: `(eⱼ ∧ a)_B = ε(j, B ∖ {j}) a_{B∖{j}}` for `j ∈ B`, else `0`. -/
theorem coord_vectorOuter_gen (j : Fin m) (a : EuclideanCliffordAlgebra m) (B : Finset (Fin m)) :
    𝒞 (vectorOuter (standardBasisVector j) a) B =
      if j ∈ B then wedgeSign j (B.erase j) * 𝒞 a (B.erase j) else 0 := by
  conv_lhs => rw [← sum_coord_smul_euclideanCliffordMonomial a]
  have hlin : ∀ (s : Finset (Finset (Fin m))) (c : Finset (Fin m) → ℝ),
      vectorOuter (standardBasisVector j) (∑ A ∈ s, c A • euclideanCliffordMonomial m A) =
        ∑ A ∈ s, c A • vectorOuter (standardBasisVector j) (euclideanCliffordMonomial m A) := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simp [vectorOuter]
    | insert A s hA ih => rw [Finset.sum_insert hA, Finset.sum_insert hA, vectorOuter_add,
        vectorOuter_smul, ih]
  rw [hlin, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, vectorOuter_gen_monomial_eq, smul_eq_mul]
  by_cases hj : j ∈ B
  · rw [Finset.sum_eq_single (B.erase j)]
    · simp [hj, insert_erase hj, coord_monomial, mul_comm]
    · intro A _ hA
      split_ifs with hjA
      · simp
      · have : insert j A ≠ B := by
          rintro rfl
          exact hA (erase_insert hjA).symm
        simp [coord_monomial, this]
    · simp
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun A _ => ?_
    split_ifs with hjA
    · simp
    · have : insert j A ≠ B := by
        rintro rfl
        exact hj (mem_insert_self j A)
      simp [coord_monomial, this]

/-- **The coefficients of `eⱼ · a`**: `(eⱼ · a)_A = −ε(j, A) a_{A∪{j}}` for `j ∉ A`, else `0`. -/
theorem coord_vectorInner_gen (j : Fin m) (a : EuclideanCliffordAlgebra m) (A : Finset (Fin m)) :
    𝒞 (vectorInner (standardBasisVector j) a) A =
      if j ∈ A then 0 else -(wedgeSign j A * 𝒞 a (insert j A)) := by
  conv_lhs => rw [← sum_coord_smul_euclideanCliffordMonomial a]
  have hlin : ∀ (s : Finset (Finset (Fin m))) (c : Finset (Fin m) → ℝ),
      vectorInner (standardBasisVector j) (∑ B ∈ s, c B • euclideanCliffordMonomial m B) =
        ∑ B ∈ s, c B • vectorInner (standardBasisVector j) (euclideanCliffordMonomial m B) := by
    intro s c
    induction s using Finset.induction_on with
    | empty => simp [vectorInner]
    | insert B s hB ih => rw [Finset.sum_insert hB, Finset.sum_insert hB, vectorInner_add,
        vectorInner_smul, ih]
  rw [hlin, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, vectorInner_gen_monomial_eq, smul_eq_mul]
  by_cases hj : j ∈ A
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun B _ => ?_
    split_ifs with hjB
    · have : B.erase j ≠ A := by
        rintro rfl
        exact notMem_erase j B hj
      simp [coord_monomial, this]
    · simp
  · rw [Finset.sum_eq_single (insert j A)]
    · simp [hj, erase_insert hj, coord_monomial, mul_comm]
    · intro B _ hB
      split_ifs with hjB
      · have : B.erase j ≠ A := by
          rintro rfl
          exact hB (insert_erase hjB).symm
        simp [coord_monomial, this]
      · simp
    · simp

/-! ## `𝓔(Ω)`: the smooth multi-vector functions on `Ω` -/

variable (Ω : Set (EuclideanPoint m))

/-- **The smooth multi-vector functions on `Ω`**, extended by `0`: smooth on `Ω` and `0` off `Ω`. -/
def multivectorOnZero : Submodule ℝ (EuclideanPoint m → EuclideanCliffordAlgebra m) where
  carrier := {F | CliffordSmoothOn F Ω ∧ ∀ x ∉ Ω, F x = 0}
  add_mem' {F G} hF hG := ⟨(hF.1.add hG.1).congr fun _ _ => rfl, fun x hx => by
    simp [hF.2 x hx, hG.2 x hx]⟩
  zero_mem' := ⟨cliffordSmoothOn_const 0 Ω, fun _ _ => rfl⟩
  smul_mem' c F hF := ⟨(hF.1.comp_linearMap (c • LinearMap.id)).congr fun _ _ => rfl, fun x hx => by
    simp [hF.2 x hx]⟩

variable {Ω}

theorem mem_multivectorOnZero {F : EuclideanPoint m → EuclideanCliffordAlgebra m} :
    F ∈ multivectorOnZero Ω ↔ CliffordSmoothOn F Ω ∧ ∀ x ∉ Ω, F x = 0 := Iff.rfl

theorem MultivectorOnZero.smooth (F : multivectorOnZero Ω) :
    CliffordSmoothOn (F : EuclideanPoint m → EuclideanCliffordAlgebra m) Ω := F.2.1

theorem MultivectorOnZero.zero (F : multivectorOnZero Ω) {x : EuclideanPoint m} (hx : x ∉ Ω) :
    (F : EuclideanPoint m → EuclideanCliffordAlgebra m) x = 0 := F.2.2 x hx

theorem indicator_mem_multivectorOnZero {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : CliffordSmoothOn F Ω) : Ω.indicator F ∈ multivectorOnZero Ω :=
  ⟨hF.congr fun _ hx => (indicator_of_mem hx F).symm, fun _ hx => indicator_of_notMem hx F⟩

/-- A pointwise linear map of `𝓔(Ω)`. -/
def mvPointwise (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    Module.End ℝ (multivectorOnZero Ω) where
  toFun F := ⟨fun x => L ((F : EuclideanPoint m → EuclideanCliffordAlgebra m) x), mem_multivectorOnZero.2
    ⟨(MultivectorOnZero.smooth F).comp_linearMap L, fun x hx => by
      simp [MultivectorOnZero.zero F hx]⟩⟩
  map_add' F G := Subtype.ext (funext fun x => by
    simp only [Submodule.coe_add, Pi.add_apply, map_add])
  map_smul' c F := Subtype.ext (funext fun x => by
    simp only [SetLike.val_smul, Pi.smul_apply, map_smul, RingHom.id_apply])

theorem mvPointwise_apply (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (F : multivectorOnZero Ω) (x : EuclideanPoint m) :
    ((mvPointwise L F : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m) x =
      L ((F : EuclideanPoint m → EuclideanCliffordAlgebra m) x) :=
  rfl

/-- `a ↦ u ∧ a` as a linear map. -/
def vectorOuterL (u : Fin m → ℝ) : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m where
  toFun := vectorOuter u
  map_add' := vectorOuter_add u
  map_smul' := vectorOuter_smul u

/-- `a ↦ u · a` as a linear map. -/
def vectorInnerL (u : Fin m → ℝ) : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m where
  toFun := vectorInner u
  map_add' := vectorInner_add u
  map_smul' := vectorInner_smul u

variable (Ω) in
/-- `eⱼ ∧` on `𝓔(Ω)`. -/
def mvWedge (j : Fin m) : Module.End ℝ (multivectorOnZero Ω) :=
  mvPointwise (vectorOuterL (standardBasisVector j))

variable (Ω) in
/-- `eⱼ ·` on `𝓔(Ω)`. -/
def mvInner (j : Fin m) : Module.End ℝ (multivectorOnZero Ω) :=
  mvPointwise (vectorInnerL (standardBasisVector j))

variable (Ω) in
/-- `F ↦ xⱼ F` on `𝓔(Ω)`. -/
def mvCoordMul (j : Fin m) : Module.End ℝ (multivectorOnZero Ω) where
  toFun F := ⟨fun x => x j • (F : EuclideanPoint m → EuclideanCliffordAlgebra m) x, mem_multivectorOnZero.2
    ⟨(MultivectorOnZero.smooth F).coord_smul j, fun x hx => by
      simp [MultivectorOnZero.zero F hx]⟩⟩
  map_add' F G := Subtype.ext (funext fun x => by
    simp only [Submodule.coe_add, Pi.add_apply, smul_add])
  map_smul' c F := Subtype.ext (funext fun x => by
    simp only [SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_comm c])

theorem mvCoordMul_apply (j : Fin m) (F : multivectorOnZero Ω) (x : EuclideanPoint m) :
    ((mvCoordMul Ω j F : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m) x =
      x j • (F : EuclideanPoint m → EuclideanCliffordAlgebra m) x := rfl

variable (Ω) in
/-- `∂ⱼ` on `𝓔(Ω)`. -/
def mvPartial (hΩ : IsOpen Ω) (j : Fin m) : Module.End ℝ (multivectorOnZero Ω) where
  toFun F := ⟨Ω.indicator (smoothPartial j (F : EuclideanPoint m → EuclideanCliffordAlgebra m)),
    indicator_mem_multivectorOnZero ((MultivectorOnZero.smooth F).smoothPartial hΩ j)⟩
  map_add' F G := by
    ext x
    change Ω.indicator (smoothPartial j (fun y => (F : EuclideanPoint m → EuclideanCliffordAlgebra m) y +
        (G : EuclideanPoint m → EuclideanCliffordAlgebra m) y)) x =
      Ω.indicator (smoothPartial j (F : EuclideanPoint m → EuclideanCliffordAlgebra m)) x +
        Ω.indicator (smoothPartial j (G : EuclideanPoint m → EuclideanCliffordAlgebra m)) x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
      exact smoothPartial_add_of_cliffordSmoothOn hΩ (MultivectorOnZero.smooth F)
        (MultivectorOnZero.smooth G) j hx
    · simp [indicator_of_notMem hx]
  map_smul' c F := by
    ext x
    change Ω.indicator (smoothPartial j (fun y => c • (F : EuclideanPoint m → EuclideanCliffordAlgebra m) y)) x =
      c • Ω.indicator (smoothPartial j (F : EuclideanPoint m → EuclideanCliffordAlgebra m)) x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have := smoothPartial_comp_linearMap_apply j (c • LinearMap.id)
        (((MultivectorOnZero.smooth F).cliffordContDiffOn 1).differentiableAt hΩ hx)
      simpa using this
    · simp [indicator_of_notMem hx]

theorem mvPartial_apply_of_mem (hΩ : IsOpen Ω) (j : Fin m) (F : multivectorOnZero Ω)
    {x : EuclideanPoint m} (hx : x ∈ Ω) :
    ((mvPartial Ω hΩ j F : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m) x =
      smoothPartial j (F : EuclideanPoint m → EuclideanCliffordAlgebra m) x := by
  simp [mvPartial, indicator_of_mem hx]

theorem mvPartial_apply_of_notMem (hΩ : IsOpen Ω) (j : Fin m) (F : multivectorOnZero Ω)
    {x : EuclideanPoint m} (hx : x ∉ Ω) :
    ((mvPartial Ω hΩ j F : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m) x = 0 := by
  simp [mvPartial, indicator_of_notMem hx]

/-! ## Forms and multi-vector functions: the identification -/

variable (Ω) in
/-- **The identification `ω = ∑_A ω_A dx^A ↦ F = ∑_A ω_A e_A`** of the smooth forms on `Ω` with the
smooth multi-vector functions on `Ω`. -/
def formMultivectorEquiv :
    (Finset (Fin m) → smoothOnZero Ω) ≃ₗ[ℝ] multivectorOnZero Ω where
  toFun w := ⟨fun x => (euclideanCliffordCoordinateEquiv m).symm
      (fun A => ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) x), by
    refine ⟨?_, fun x hx => ?_⟩
    · change ContDiffOn ℝ ∞ (cliffordCoordinates _) Ω
      have h : cliffordCoordinates (fun x => (euclideanCliffordCoordinateEquiv m).symm
          (fun A => ((w A : smoothOnZero Ω) :
          EuclideanPoint m → ℝ) x)) = fun x A => ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) x := by
        funext x; simp [cliffordCoordinates_apply]
      rw [h]
      exact contDiffOn_pi.2 fun A => (w A).2.1
    · change (euclideanCliffordCoordinateEquiv m).symm
        (fun A => ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) x) = 0
      rw [show (fun A => ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) x) = 0 from
        funext fun A => (w A).2.2 x hx, map_zero]⟩
  invFun F A := ⟨fun x => 𝒞 ((F : EuclideanPoint m → EuclideanCliffordAlgebra m) x) A,
    (contDiffOn_pi.1 (MultivectorOnZero.smooth F) A).congr fun x _ => rfl, fun x hx => by
      simp [MultivectorOnZero.zero F hx]⟩
  map_add' w v := by ext x; simp [← map_add]; rfl
  map_smul' c w := by ext x; simp [← map_smul]; rfl
  left_inv w := by funext A; ext x; simp
  right_inv F := by ext x; simp

theorem coord_formMultivectorEquiv (w : Finset (Fin m) → smoothOnZero Ω) (x : EuclideanPoint m)
    (A : Finset (Fin m)) :
    𝒞 (((formMultivectorEquiv Ω w : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m) x) A =
      ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) x := by
  simp [formMultivectorEquiv]

theorem formMultivectorEquiv_apply (w : Finset (Fin m) → smoothOnZero Ω) (x : EuclideanPoint m) :
    ((formMultivectorEquiv Ω w : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m) x =
      ∑ A, ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) x • euclideanCliffordMonomial m A := by
  refine (sum_coord_smul_euclideanCliffordMonomial _).symm.trans ?_
  simp only [coord_formMultivectorEquiv]

theorem formMultivectorEquiv_ext {F G : multivectorOnZero Ω}
    (h : ∀ x A, 𝒞 ((F : EuclideanPoint m → EuclideanCliffordAlgebra m) x) A =
      𝒞 ((G : EuclideanPoint m → EuclideanCliffordAlgebra m) x) A) : F = G := by
  refine Subtype.ext (funext fun x => ?_)
  exact (euclideanCliffordCoordinateEquiv m).injective (funext (h x))

/-- **`dxʲ ∧ ↦ eⱼ ∧`**. -/
theorem formMultivectorEquiv_formWedge (j : Fin m) (w : Finset (Fin m) → smoothOnZero Ω) :
    formMultivectorEquiv Ω (formWedge j w) = mvWedge Ω j (formMultivectorEquiv Ω w) := by
  refine formMultivectorEquiv_ext fun x B => ?_
  rw [coord_formMultivectorEquiv, mvWedge, mvPointwise_apply]
  change _ = 𝒞 (vectorOuter _ _) B
  rw [coord_vectorOuter_gen, formWedge_apply]
  split_ifs <;> simp [coord_formMultivectorEquiv]

/-- **`∂_{xⱼ} ⌋ ↦ −eⱼ ·`**. -/
theorem formMultivectorEquiv_formContract (j : Fin m) (w : Finset (Fin m) → smoothOnZero Ω) :
    formMultivectorEquiv Ω (formContract j w) = -mvInner Ω j (formMultivectorEquiv Ω w) := by
  refine formMultivectorEquiv_ext fun x A => ?_
  rw [coord_formMultivectorEquiv, Submodule.coe_neg, Pi.neg_apply, map_neg, Pi.neg_apply, mvInner,
    mvPointwise_apply]
  change _ = -𝒞 (vectorInner _ _) A
  rw [coord_vectorInner_gen, formContract_apply]
  split_ifs <;> simp [coord_formMultivectorEquiv]

/-- **`xⱼ ↦ xⱼ`**. -/
theorem formMultivectorEquiv_coordMul (j : Fin m) (w : Finset (Fin m) → smoothOnZero Ω) :
    formMultivectorEquiv Ω (formCoeff (smoothCoordMul Ω j) w) =
      mvCoordMul Ω j (formMultivectorEquiv Ω w) := by
  refine formMultivectorEquiv_ext fun x A => ?_
  rw [coord_formMultivectorEquiv, mvCoordMul_apply, map_smul, Pi.smul_apply,
    coord_formMultivectorEquiv, formCoeff_apply]
  rfl

/-- **`∂ⱼ ↦ ∂ⱼ`**. -/
theorem formMultivectorEquiv_partial (hΩ : IsOpen Ω) (j : Fin m)
    (w : Finset (Fin m) → smoothOnZero Ω) :
    formMultivectorEquiv Ω (formCoeff (smoothOnZeroPartial Ω hΩ j) w) =
      mvPartial Ω hΩ j (formMultivectorEquiv Ω w) := by
  refine formMultivectorEquiv_ext fun x A => ?_
  rw [coord_formMultivectorEquiv, formCoeff_apply]
  by_cases hx : x ∈ Ω
  · rw [smoothOnZeroPartial_apply_of_mem hΩ _ _ hx, mvPartial_apply_of_mem hΩ _ _ hx]
    set F := formMultivectorEquiv Ω w
    have hdiff : ∀ B, DifferentiableAt ℝ (fun y => ((w B : smoothOnZero Ω) : EuclideanPoint m → ℝ) y) x :=
      fun B => differentiableAt_of_mem hΩ (w B).2.1 hx
    have hc : (fun y => 𝒞 ((F : EuclideanPoint m → EuclideanCliffordAlgebra m) y)) =
        fun y B => ((w B : smoothOnZero Ω) : EuclideanPoint m → ℝ) y := by
      funext y B; exact coord_formMultivectorEquiv w y B
    have hFd : DifferentiableAt ℝ (fun y => 𝒞 ((F : EuclideanPoint m → EuclideanCliffordAlgebra m) y)) x := by
      rw [hc]; exact differentiableAt_pi.2 hdiff
    rw [smoothPartial_eq_fderiv j hFd, LinearEquiv.apply_symm_apply, hc, fderiv_pi hdiff]
    rfl
  · rw [smoothOnZeroPartial_apply_of_notMem hΩ _ _ hx, mvPartial_apply_of_notMem hΩ _ _ hx]
    simp

/-! ## The calculus of multi-vector functions -/

/-- **The calculus of `∂^±`, `−x ·`, `−x ∧` on `𝓔(Ω)`**: the calculus of the smooth forms carried
over by the identification. -/
def multivectorCalculus (hΩ : IsOpen Ω) :
    FormCalculus (Module.End ℝ (multivectorOnZero Ω)) m :=
  (smoothWeyl hΩ).formCalculus.map (formMultivectorEquiv Ω).conjRingEquiv

theorem conjRingEquiv_formMultivectorEquiv (f : Module.End ℝ (Finset (Fin m) → smoothOnZero Ω))
    (g : Module.End ℝ (multivectorOnZero Ω))
    (h : ∀ w, formMultivectorEquiv Ω (f w) = g (formMultivectorEquiv Ω w)) :
    (formMultivectorEquiv Ω).conjRingEquiv f = g := by
  refine LinearMap.ext fun F => ?_
  have := h ((formMultivectorEquiv Ω).symm F)
  rw [LinearEquiv.apply_symm_apply] at this
  rw [← this]
  simp [LinearEquiv.conjRingEquiv, LinearEquiv.arrowCongrAddEquiv]

theorem multivectorCalculus_W (hΩ : IsOpen Ω) (j : Fin m) :
    (multivectorCalculus hΩ).W j = mvWedge Ω j :=
  conjRingEquiv_formMultivectorEquiv _ _ (formMultivectorEquiv_formWedge j)

theorem multivectorCalculus_C (hΩ : IsOpen Ω) (j : Fin m) :
    (multivectorCalculus hΩ).C j = -mvInner Ω j :=
  conjRingEquiv_formMultivectorEquiv _ _ (formMultivectorEquiv_formContract j)

theorem multivectorCalculus_X (hΩ : IsOpen Ω) (j : Fin m) :
    (multivectorCalculus hΩ).X j = mvCoordMul Ω j :=
  conjRingEquiv_formMultivectorEquiv _ _ (formMultivectorEquiv_coordMul j)

theorem multivectorCalculus_D (hΩ : IsOpen Ω) (j : Fin m) :
    (multivectorCalculus hΩ).D j = mvPartial Ω hΩ j :=
  conjRingEquiv_formMultivectorEquiv _ _ (formMultivectorEquiv_partial hΩ j)

/-- Every operator of the calculus of forms goes to its namesake: `Φ (T ω) = κ(T) (Φ ω)`, `κ` the
conjugation by `Φ`. -/
theorem formMultivectorEquiv_conj (T : Module.End ℝ (Finset (Fin m) → smoothOnZero Ω))
    (w : Finset (Fin m) → smoothOnZero Ω) :
    formMultivectorEquiv Ω (T w) =
      (formMultivectorEquiv Ω).conjRingEquiv T (formMultivectorEquiv Ω w) := by
  simp [LinearEquiv.conjRingEquiv, LinearEquiv.arrowCongrAddEquiv]

/-! ## The operators of `𝓔(Ω)` at a point -/

section Pointwise

variable (hΩ : IsOpen Ω) (F : multivectorOnZero Ω)

local notation "⇑ᵥ" G => ((G : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m)

theorem coe_sum_apply {ι : Type*} (s : Finset ι) (G : ι → multivectorOnZero Ω) (x : EuclideanPoint m) :
    (⇑ᵥ (∑ i ∈ s, G i)) x = ∑ i ∈ s, (⇑ᵥ (G i)) x := by
  rw [Submodule.coe_sum, Finset.sum_apply]

/-- **`d` is `∂^+`**: `∂^+F = ∑ⱼ eⱼ ∧ ∂ⱼF` on `Ω`. -/
theorem multivectorCalculus_d_apply {x : EuclideanPoint m} (hx : x ∈ Ω) :
    (⇑ᵥ ((multivectorCalculus hΩ).d F)) x = smoothDiracOuter (⇑ᵥ F) x := by
  simp only [FormCalculus.d, multivectorCalculus_W, multivectorCalculus_D, LinearMap.sum_apply,
    coe_sum_apply, Module.End.mul_apply, mvWedge, mvPointwise_apply, mvPartial_apply_of_mem hΩ _ _ hx]
  rfl

/-- **`d*` is `∂^−`**: `∂^−F = ∑ⱼ eⱼ · ∂ⱼF` on `Ω`. -/
theorem multivectorCalculus_dStar_apply {x : EuclideanPoint m} (hx : x ∈ Ω) :
    (⇑ᵥ ((multivectorCalculus hΩ).dStar F)) x = smoothDiracInner (⇑ᵥ F) x := by
  simp only [FormCalculus.dStar, multivectorCalculus_C, multivectorCalculus_D, LinearMap.neg_apply,
    LinearMap.sum_apply, coe_sum_apply, Module.End.mul_apply, mvInner, mvPointwise_apply,
    mvPartial_apply_of_mem hΩ _ _ hx, Finset.sum_neg_distrib,
    neg_neg]
  rfl

/-- **`D` is `∂`**: `∂F = ∂^+F + ∂^−F` on `Ω`. -/
theorem multivectorCalculus_hodgeDirac_apply {x : EuclideanPoint m} (hx : x ∈ Ω) :
    (⇑ᵥ ((multivectorCalculus hΩ).hodgeDirac F)) x = smoothDirac (⇑ᵥ F) x := by
  rw [FormCalculus.hodgeDirac, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
    multivectorCalculus_d_apply hΩ F hx, multivectorCalculus_dStar_apply hΩ F hx, add_comm,
    smoothDiracInner_add_smoothDiracOuter]

/-- **`D̃` is `∂̃ = ∂^+ − ∂^−`** on `Ω`. -/
theorem multivectorCalculus_hodgeDiracTilde_apply {x : EuclideanPoint m} (hx : x ∈ Ω) :
    (⇑ᵥ ((multivectorCalculus hΩ).hodgeDiracTilde F)) x =
      smoothDiracOuter (⇑ᵥ F) x - smoothDiracInner (⇑ᵥ F) x := by
  rw [FormCalculus.hodgeDiracTilde, LinearMap.sub_apply, Submodule.coe_sub, Pi.sub_apply,
    multivectorCalculus_d_apply hΩ F hx, multivectorCalculus_dStar_apply hΩ F hx]

/-- **`E⌋` is `−x ·`**: `(∑ⱼ xⱼ(−eⱼ ·))F = −x · F`. -/
theorem multivectorCalculus_eulerContract_apply (x : EuclideanPoint m) :
    (⇑ᵥ ((multivectorCalculus hΩ).eulerContract F)) x = -vectorInner x ((⇑ᵥ F) x) := by
  simp only [FormCalculus.eulerContract, multivectorCalculus_C, multivectorCalculus_X,
    LinearMap.sum_apply, coe_sum_apply, Module.End.mul_apply, LinearMap.neg_apply,
    map_neg, Submodule.coe_neg, Pi.neg_apply, mvCoordMul_apply, mvInner, mvPointwise_apply,
    Finset.sum_neg_distrib, vectorInner_eq_sum x]
  rfl

/-- **`E⌉` is `−x ∧`**: `(∑ⱼ xⱼ(−eⱼ ∧))F = −x ∧ F`. -/
theorem multivectorCalculus_eulerInflate_apply (x : EuclideanPoint m) :
    (⇑ᵥ ((multivectorCalculus hΩ).eulerInflate F)) x = -vectorOuter x ((⇑ᵥ F) x) := by
  simp only [FormCalculus.eulerInflate, multivectorCalculus_W, multivectorCalculus_X,
    LinearMap.neg_apply, LinearMap.sum_apply, Submodule.coe_neg, Pi.neg_apply, coe_sum_apply,
    Module.End.mul_apply, mvCoordMul_apply, mvWedge, mvPointwise_apply, vectorOuter_eq_sum x]
  rfl

/-- **The Euler operator** is `E = ∑ⱼ xⱼ ∂ⱼ` on `Ω`. -/
theorem multivectorCalculus_euler_apply {x : EuclideanPoint m} (hx : x ∈ Ω) :
    (⇑ᵥ ((multivectorCalculus hΩ).euler F)) x = smoothEuler (⇑ᵥ F) x := by
  simp only [WeylSystem.euler, multivectorCalculus_X, multivectorCalculus_D, LinearMap.sum_apply,
    coe_sum_apply, Module.End.mul_apply, mvCoordMul_apply, mvPartial_apply_of_mem hΩ _ _ hx]
  rfl

/-- **`d⌋` is `∂^+⌋ = ∑ⱼ (eⱼ ∧)(−eⱼ ·)`**. -/
theorem multivectorCalculus_degreeOp_apply (x : EuclideanPoint m) :
    (⇑ᵥ ((multivectorCalculus hΩ).degreeOp F)) x =
      ∑ j, vectorOuter (standardBasisVector j) (-vectorInner (standardBasisVector j) ((⇑ᵥ F) x)) := by
  simp only [FormCalculus.degreeOp, multivectorCalculus_W, multivectorCalculus_C, LinearMap.sum_apply,
    coe_sum_apply, Module.End.mul_apply, LinearMap.neg_apply, map_neg, Submodule.coe_neg,
    Pi.neg_apply, mvWedge, mvInner, mvPointwise_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -vectorInner (standardBasisVector j) ((⇑ᵥ F) x) =
    (-1 : ℝ) • vectorInner (standardBasisVector j) ((⇑ᵥ F) x) by rw [neg_one_smul], vectorOuter_smul,
    neg_one_smul]
  rfl

/-- **`d*⌉` is `∂^−⌉ = ∑ⱼ (eⱼ ·)(−eⱼ ∧)`**. -/
theorem multivectorCalculus_codegreeOp_apply (x : EuclideanPoint m) :
    (⇑ᵥ ((multivectorCalculus hΩ).codegreeOp F)) x =
      ∑ j, vectorInner (standardBasisVector j) (-vectorOuter (standardBasisVector j) ((⇑ᵥ F) x)) := by
  simp only [FormCalculus.codegreeOp, multivectorCalculus_W, multivectorCalculus_C,
    LinearMap.sum_apply, coe_sum_apply, Module.End.mul_apply, LinearMap.neg_apply,
    Submodule.coe_neg, Pi.neg_apply, mvWedge, mvInner, mvPointwise_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -vectorOuter (standardBasisVector j) ((⇑ᵥ F) x) =
    (-1 : ℝ) • vectorOuter (standardBasisVector j) ((⇑ᵥ F) x) by rw [neg_one_smul], vectorInner_smul,
    neg_one_smul]
  rfl

/-- **The Laplacian** is `Δ` on `Ω`. -/
theorem multivectorCalculus_laplacian_apply {x : EuclideanPoint m} (hx : x ∈ Ω) :
    (⇑ᵥ ((multivectorCalculus hΩ).laplacian F)) x = smoothLaplacian (⇑ᵥ F) x := by
  have h := congrArg (fun T : Module.End ℝ (multivectorOnZero Ω) => (⇑ᵥ (T F)) x)
    (multivectorCalculus hΩ).hodgeDirac_mul_self.2
  simp only [Module.End.mul_apply, LinearMap.neg_apply, Submodule.coe_neg, Pi.neg_apply] at h
  rw [multivectorCalculus_hodgeDirac_apply hΩ _ hx] at h
  have hloc : (⇑ᵥ ((multivectorCalculus hΩ).hodgeDirac F)) =ᶠ[𝓝 x] smoothDirac (⇑ᵥ F) :=
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => multivectorCalculus_hodgeDirac_apply hΩ F hy
  rw [smoothDirac_congr_of_eventuallyEq hloc,
    (MultivectorOnZero.smooth F).smoothDirac_smoothDirac_eqOn hΩ hx, Pi.neg_apply] at h
  exact (neg_injective h).symm

end Pointwise

/-! ## Grades -/

/-- An `r`-vector function: values in `C^r`. -/
def IsMultivectorGrade (r : ℕ) (F : multivectorOnZero Ω) : Prop :=
  ∀ x, ((F : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m) x ∈ euclideanGrade m r

theorem mem_euclideanGrade_iff_coord {r : ℕ} (a : EuclideanCliffordAlgebra m) :
    a ∈ euclideanGrade m r ↔ ∀ A : Finset (Fin m), A.card ≠ r → 𝒞 a A = 0 := by
  rw [mem_euclideanGrade_iff]
  exact ⟨fun h A hA => by_contra fun h' => hA (h A h'), fun h A hA => by_contra fun h' => hA (h A h')⟩

/-- **`r`-forms are `r`-vector functions**. -/
theorem isMultivectorGrade_formMultivectorEquiv_iff {r : ℕ} (w : Finset (Fin m) → smoothOnZero Ω) :
    IsMultivectorGrade r (formMultivectorEquiv Ω w) ↔ IsFormDegree r w := by
  simp only [IsMultivectorGrade, mem_euclideanGrade_iff_coord, coord_formMultivectorEquiv,
    IsFormDegree]
  constructor
  · intro h A hA
    ext x
    exact h x A hA
  · intro h x A hA
    rw [h A hA]
    rfl

theorem isMultivectorGrade_iff_isFormDegree {r : ℕ} (F : multivectorOnZero Ω) :
    IsMultivectorGrade r F ↔ IsFormDegree r ((formMultivectorEquiv Ω).symm F) := by
  rw [← isMultivectorGrade_formMultivectorEquiv_iff, LinearEquiv.apply_symm_apply]

theorem multivectorCalculus_eq (hΩ : IsOpen Ω) :
    multivectorCalculus hΩ = (smoothWeyl hΩ).formCalculus.map (formMultivectorEquiv Ω).conjRingEquiv :=
  rfl

/-- An operator of `𝓔(Ω)` that is the conjugate of an operator `T` of the forms acts as
`F ↦ Φ (T (Φ⁻¹ F))`. -/
theorem multivectorCalculus_op {T : Module.End ℝ (Finset (Fin m) → smoothOnZero Ω)}
    {T' : Module.End ℝ (multivectorOnZero Ω)} (hT : T' = (formMultivectorEquiv Ω).conjRingEquiv T)
    (F : multivectorOnZero Ω) :
    T' F = formMultivectorEquiv Ω (T ((formMultivectorEquiv Ω).symm F)) := by
  rw [formMultivectorEquiv_conj, ← hT, LinearEquiv.apply_symm_apply]

/-- **`∂^+⌋ F_r = r F_r`**. -/
theorem multivectorCalculus_degreeOp_of_grade (hΩ : IsOpen Ω) {r : ℕ} {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) : (multivectorCalculus hΩ).degreeOp F = (r : ℝ) • F := by
  have h := formMultivectorEquiv_conj ((smoothWeyl hΩ).formCalculus.degreeOp)
    ((formMultivectorEquiv Ω).symm F)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [multivectorCalculus_eq, FormCalculus.map_degreeOp, ← h,
    CoordinateWeyl.degreeOp_apply_of_isFormDegree _ ((isMultivectorGrade_iff_isFormDegree F).1 hF),
    map_smul, LinearEquiv.apply_symm_apply]

/-- **`∂^−⌉ F_r = (m − r) F_r`**. -/
theorem multivectorCalculus_codegreeOp_of_grade (hΩ : IsOpen Ω) {r : ℕ} {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).codegreeOp F = ((m : ℝ) - r) • F := by
  have h := formMultivectorEquiv_conj ((smoothWeyl hΩ).formCalculus.codegreeOp)
    ((formMultivectorEquiv Ω).symm F)
  rw [LinearEquiv.apply_symm_apply] at h
  rw [multivectorCalculus_eq, FormCalculus.map_codegreeOp, ← h, CoordinateWeyl.codegreeOp_apply_of_isFormDegree _
    ((isMultivectorGrade_iff_isFormDegree F).1 hF), map_smul, LinearEquiv.apply_symm_apply]

/-! ## The dictionary of operators -/

section Dictionary

variable (hΩ : IsOpen Ω) (w : Finset (Fin m) → smoothOnZero Ω)

theorem formMultivectorEquiv_d :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.d w) =
      (multivectorCalculus hΩ).d (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_d]

theorem formMultivectorEquiv_dStar :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.dStar w) =
      (multivectorCalculus hΩ).dStar (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_dStar]

theorem formMultivectorEquiv_hodgeDirac :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.hodgeDirac w) =
      (multivectorCalculus hΩ).hodgeDirac (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_hodgeDirac]

theorem formMultivectorEquiv_laplacian :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.laplacian w) =
      (multivectorCalculus hΩ).laplacian (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_laplacian]

theorem formMultivectorEquiv_modLaplacian :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.modLaplacian w) =
      (multivectorCalculus hΩ).modLaplacian (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_modLaplacian]

theorem formMultivectorEquiv_euler :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.euler w) =
      (multivectorCalculus hΩ).euler (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_euler]

theorem formMultivectorEquiv_eulerContract :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.eulerContract w) =
      (multivectorCalculus hΩ).eulerContract (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_eulerContract]

theorem formMultivectorEquiv_eulerInflate :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.eulerInflate w) =
      (multivectorCalculus hΩ).eulerInflate (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_eulerInflate]

theorem formMultivectorEquiv_degreeOp :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.degreeOp w) =
      (multivectorCalculus hΩ).degreeOp (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_degreeOp]

theorem formMultivectorEquiv_codegreeOp :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.codegreeOp w) =
      (multivectorCalculus hΩ).codegreeOp (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_codegreeOp]

end Dictionary

/-! ## Grade separation, left and right monogenicity -/

/-- An `(r − 1)`-vector plus an `(r + 1)`-vector vanishes only if both do (`r ≥ 1`). -/
theorem eq_zero_and_eq_zero_of_add_eq_zero {r : ℕ} (hr : 1 ≤ r) {a b : EuclideanCliffordAlgebra m}
    (ha : a ∈ euclideanGrade m (r - 1)) (hb : b ∈ euclideanGrade m (r + 1)) (h : a + b = 0) :
    a = 0 ∧ b = 0 := by
  have hb' : b ∈ euclideanGrade m (r - 1) := by
    rw [eq_neg_of_add_eq_zero_right h]; exact Submodule.neg_mem _ ha
  have hb0 := eq_zero_of_mem_euclideanGrade_of_mem (show r + 1 ≠ r - 1 by omega) hb hb'
  exact ⟨by rw [hb0, add_zero] at h; exact h, hb0⟩

theorem vectorInner_of_mem_grade_zero (u : Fin m → ℝ) {a : EuclideanCliffordAlgebra m}
    (ha : a ∈ euclideanGrade m 0) : vectorInner u a = 0 := by
  rw [euclideanGrade_zero, Submodule.mem_span_singleton] at ha
  obtain ⟨c, rfl⟩ := ha
  rw [vectorInner_smul]
  simp [vectorInner]

theorem smoothDiracInner_of_grade_zero {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : ∀ y, F y ∈ euclideanGrade m 0) (x : EuclideanPoint m) : smoothDiracInner F x = 0 :=
  Finset.sum_eq_zero fun j _ => vectorInner_of_mem_grade_zero _ (smoothPartial_mem_euclideanGrade hF j x)

/-- **`∂F_r = 0` iff `∂^−F_r = 0` and `∂^+F_r = 0`**, pointwise. -/
theorem smoothDirac_eq_zero_iff {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {r : ℕ}
    (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    smoothDirac F x = 0 ↔ smoothDiracInner F x = 0 ∧ smoothDiracOuter F x = 0 := by
  rw [← smoothDiracInner_add_smoothDiracOuter]
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, add_zero]⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 := smoothDiracInner_of_grade_zero hF x
    rw [h0, zero_add] at h
    exact ⟨h0, h⟩
  · exact eq_zero_and_eq_zero_of_add_eq_zero hr (smoothDiracInner_mem_euclideanGrade hF x)
      (smoothDiracOuter_mem_euclideanGrade hF x) h

/-- **Left and right monogenicity coincide for an `r`-vector function**, pointwise, and both are
the system `∂^−F_r = 0`, `∂^+F_r = 0` (the system (I)). -/
theorem smoothDirac_eq_zero_iff_smoothRightDirac_eq_zero {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {r : ℕ} (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    (smoothDirac F x = 0 ↔ smoothRightDirac F x = 0) ∧
      (smoothDirac F x = 0 ↔ smoothDiracInner F x = 0 ∧ smoothDiracOuter F x = 0) := by
  refine ⟨?_, smoothDirac_eq_zero_iff hF x⟩
  rw [smoothDirac_eq_zero_iff hF x, ← smoothRightDiracInner_add_smoothRightDiracOuter,
    smoothDiracInner_eq_smoothRightDiracInner hF x, smoothDiracOuter_eq_smoothRightDiracOuter hF x]
  have hs : ∀ k : ℕ, ∀ a : EuclideanCliffordAlgebra m, ((-1 : ℝ) ^ k) • a = 0 ↔ a = 0 :=
    fun k a => smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num))
  rw [hs, hs]
  constructor
  · rintro ⟨h1, h2⟩; rw [h1, h2, add_zero]
  · intro h
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have h0 : smoothRightDiracInner F x = 0 := by
        have := smoothDiracInner_eq_smoothRightDiracInner hF x
        rw [smoothDiracInner_of_grade_zero hF x, eq_comm, hs] at this
        exact this
      rw [h0, zero_add] at h
      exact ⟨h0, h⟩
    · exact eq_zero_and_eq_zero_of_add_eq_zero hr (smoothRightDiracInner_mem_euclideanGrade hF x)
        (smoothRightDiracOuter_mem_euclideanGrade hF x) h

/-- **`[∂F_r]_{r−1} = ∂^−F_r`** and **`[∂F_r]_{r+1} = ∂^+F_r`**. -/
theorem gradeProj_smoothDirac {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {r : ℕ}
    (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    gradeProj m (r - 1) (smoothDirac F x) = smoothDiracInner F x ∧
      gradeProj m (r + 1) (smoothDirac F x) = smoothDiracOuter F x := by
  rw [← smoothDiracInner_add_smoothDiracOuter, map_add, map_add,
    gradeProj_of_mem (smoothDiracInner_mem_euclideanGrade hF x),
    gradeProj_of_mem (smoothDiracOuter_mem_euclideanGrade hF x)]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [smoothDiracInner_of_grade_zero hF x, map_zero, zero_add]
    exact ⟨gradeProj_of_mem_of_ne (smoothDiracOuter_mem_euclideanGrade hF x) (by omega), trivial⟩
  · rw [gradeProj_of_mem_of_ne (smoothDiracOuter_mem_euclideanGrade hF x) (by omega),
      gradeProj_of_mem_of_ne (smoothDiracInner_mem_euclideanGrade hF x) (by omega), add_zero, zero_add]
    exact ⟨rfl, rfl⟩

/-- **`[F_r∂]_{r−1} = F_r∂^−`** and **`[F_r∂]_{r+1} = F_r∂^+`**. -/
theorem gradeProj_smoothRightDirac {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {r : ℕ}
    (hF : ∀ y, F y ∈ euclideanGrade m r) (x : EuclideanPoint m) :
    gradeProj m (r - 1) (smoothRightDirac F x) = smoothRightDiracInner F x ∧
      gradeProj m (r + 1) (smoothRightDirac F x) = smoothRightDiracOuter F x := by
  rw [← smoothRightDiracInner_add_smoothRightDiracOuter, map_add, map_add,
    gradeProj_of_mem (smoothRightDiracInner_mem_euclideanGrade hF x),
    gradeProj_of_mem (smoothRightDiracOuter_mem_euclideanGrade hF x)]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : smoothRightDiracInner F x = 0 := by
      have := smoothDiracInner_eq_smoothRightDiracInner hF x
      rw [smoothDiracInner_of_grade_zero hF x, eq_comm,
        smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num))] at this
      exact this
    simp only [h0, map_zero, zero_add]
    exact ⟨gradeProj_of_mem_of_ne (smoothRightDiracOuter_mem_euclideanGrade hF x) (by omega), trivial⟩
  · rw [gradeProj_of_mem_of_ne (smoothRightDiracOuter_mem_euclideanGrade hF x) (by omega),
      gradeProj_of_mem_of_ne (smoothRightDiracInner_mem_euclideanGrade hF x) (by omega), add_zero,
      zero_add]
    exact ⟨rfl, rfl⟩

/-! ## The right operators and the main involution -/

/-- `a ↦ a ∧ eⱼ − a · eⱼ` as a linear map. -/
def rightTildeL (j : Fin m) : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m where
  toFun a := rightVectorOuter a (standardBasisVector j) - rightVectorInner a (standardBasisVector j)
  map_add' a b := by simp only [rightVectorOuter, rightVectorInner, map_add, add_mul, mul_add]; module
  map_smul' c a := by
    simp only [rightVectorOuter, rightVectorInner, map_smul, smul_mul_assoc, mul_smul_comm,
      RingHom.id_apply]
    module

variable (Ω) in
/-- **The modified Dirac operator from the right**, `F∂̃ = F∂^+ − F∂^−`, on `𝓔(Ω)`. -/
def mvRightTilde (hΩ : IsOpen Ω) : Module.End ℝ (multivectorOnZero Ω) :=
  ∑ j, mvPointwise (rightTildeL j) * mvPartial Ω hΩ j

variable (Ω) in
/-- **The Dirac operator from the right**, `F∂ = ∑ⱼ ∂ⱼF eⱼ`, on `𝓔(Ω)`. -/
def mvRightDirac (hΩ : IsOpen Ω) : Module.End ℝ (multivectorOnZero Ω) :=
  ∑ j, mvPointwise (LinearMap.mulRight ℝ (ιₘ (standardBasisVector j))) * mvPartial Ω hΩ j

variable (Ω) in
/-- **The main involution** `F ↦ F^*` on `𝓔(Ω)`. -/
def mvInvolute : Module.End ℝ (multivectorOnZero Ω) :=
  mvPointwise (CliffordAlgebra.involute.toLinearMap)

theorem mvRightTilde_apply_of_mem (hΩ : IsOpen Ω) (F : multivectorOnZero Ω) {x : EuclideanPoint m}
    (hx : x ∈ Ω) :
    ((mvRightTilde Ω hΩ F : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m) x =
      smoothRightDiracOuter (F : EuclideanPoint m → EuclideanCliffordAlgebra m) x -
        smoothRightDiracInner (F : EuclideanPoint m → EuclideanCliffordAlgebra m) x := by
  simp only [mvRightTilde, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
    Module.End.mul_apply, mvPointwise_apply, mvPartial_apply_of_mem hΩ _ _ hx, smoothRightDiracOuter,
    smoothRightDiracInner, ← Finset.sum_sub_distrib]
  rfl

theorem mvRightDirac_apply_of_mem (hΩ : IsOpen Ω) (F : multivectorOnZero Ω) {x : EuclideanPoint m}
    (hx : x ∈ Ω) :
    ((mvRightDirac Ω hΩ F : multivectorOnZero Ω) : EuclideanPoint m → EuclideanCliffordAlgebra m) x =
      smoothRightDirac (F : EuclideanPoint m → EuclideanCliffordAlgebra m) x := by
  simp only [mvRightDirac, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
    Module.End.mul_apply, mvPointwise_apply, mvPartial_apply_of_mem hΩ _ _ hx, smoothRightDirac,
    LinearMap.mulRight_apply]

/-- `F_r∂̃ = (−1)^r ∂F_r`. -/
theorem mvRightTilde_of_grade (hΩ : IsOpen Ω) {r : ℕ} {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) :
    mvRightTilde Ω hΩ F = ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDirac F := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ Ω
  · rw [mvRightTilde_apply_of_mem hΩ F hx, SetLike.val_smul, Pi.smul_apply,
      multivectorCalculus_hodgeDirac_apply hΩ F hx, ← smoothDiracInner_add_smoothDiracOuter,
      smoothDiracInner_eq_smoothRightDiracInner hF x, smoothDiracOuter_eq_smoothRightDiracOuter hF x,
      smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add]
    have e1 : (-1 : ℝ) ^ (r + (r + 1)) = -1 := by
      rw [show r + (r + 1) = 2 * r + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have e2 : (-1 : ℝ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [e1, e2, neg_one_smul, one_smul]
    abel
  · rw [MultivectorOnZero.zero _ hx, SetLike.val_smul, Pi.smul_apply, MultivectorOnZero.zero _ hx,
      smul_zero]

/-- `F_r∂ = (−1)^r ∂̃F_r`. -/
theorem mvRightDirac_of_grade (hΩ : IsOpen Ω) {r : ℕ} {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) :
    mvRightDirac Ω hΩ F = ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDiracTilde F := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ Ω
  · rw [mvRightDirac_apply_of_mem hΩ F hx, SetLike.val_smul, Pi.smul_apply,
      multivectorCalculus_hodgeDiracTilde_apply hΩ F hx, ← smoothRightDiracInner_add_smoothRightDiracOuter,
      smoothDiracInner_eq_smoothRightDiracInner hF x, smoothDiracOuter_eq_smoothRightDiracOuter hF x,
      smul_sub, smul_smul, smul_smul, ← pow_add, ← pow_add]
    have e1 : (-1 : ℝ) ^ (r + (r + 1)) = -1 := by
      rw [show r + (r + 1) = 2 * r + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    have e2 : (-1 : ℝ) ^ (r + r) = 1 := by rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [e1, e2, neg_one_smul, one_smul]
    abel
  · rw [MultivectorOnZero.zero _ hx, SetLike.val_smul, Pi.smul_apply, MultivectorOnZero.zero _ hx,
      smul_zero]

/-- `F_r^* = (−1)^r F_r`. -/
theorem mvInvolute_of_grade {r : ℕ} {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    mvInvolute Ω F = ((-1 : ℝ) ^ r) • F :=
  Subtype.ext (funext fun x => involute_eq_neg_one_pow_smul (hF x))

theorem isMultivectorGrade_mvInvolute {r : ℕ} {F : multivectorOnZero Ω} (hF : IsMultivectorGrade r F) :
    IsMultivectorGrade r (mvInvolute Ω F) := by
  rw [mvInvolute_of_grade hF]; exact fun x => Submodule.smul_mem _ _ (hF x)

/-- **The formulas of the main involution** [BDS05, §2, p. 7]: for `F_r ∈ 𝓔_r(Ω)`,
`∂F_r = F_r^*∂̃` and `∂̃F_r = F_r^*∂`. -/
theorem hodgeDirac_eq_mvRightTilde_mvInvolute (hΩ : IsOpen Ω) {r : ℕ} {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).hodgeDirac F = mvRightTilde Ω hΩ (mvInvolute Ω F) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde F = mvRightDirac Ω hΩ (mvInvolute Ω F) := by
  rw [mvRightTilde_of_grade hΩ (isMultivectorGrade_mvInvolute hF),
    mvRightDirac_of_grade hΩ (isMultivectorGrade_mvInvolute hF), mvInvolute_of_grade hF, map_smul,
    map_smul, smul_smul, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul,
    one_smul]
  exact ⟨rfl, rfl⟩

/-! ## The Hodge star, the de Witt basis, `−x ·` and `−x ∧` -/

theorem monomial_mul_reverse (A : Finset (Fin m)) :
    euclideanCliffordMonomial m A * CliffordAlgebra.reverse (euclideanCliffordMonomial m A) =
      ((-1 : ℝ) ^ A.card) • 1 := by
  rw [reverse_euclideanCliffordMonomial, mul_smul_comm, euclideanCliffordMonomial_mul, symmDiff_self,
    Finset.bot_eq_empty, euclideanCliffordMonomial_empty, smul_smul, euclideanMonomialSign,
    Finset.inter_self, sum_card_filter_lt, ← pow_add]
  rw [Nat.choose_two_right, show A.card * (A.card - 1) / 2 + (A.card + A.card * (A.card - 1) / 2) =
      A.card + 2 * (A.card * (A.card - 1) / 2) by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

theorem complementSign_eq (A : Finset (Fin m)) :
    complementSign A = euclideanMonomialSign Aᶜ A := by
  rw [complementSign, euclideanMonomialSign,
    show Aᶜ ∩ A = ∅ from Finset.disjoint_iff_inter_eq_empty.1 disjoint_compl_left, Finset.card_empty,
    zero_add]
  congr 1
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter]

/-- **`*e_A = (−1)^r e_M e_A^†`** [BDS05, §4, p. 14], the counterpart of `*dx^A = σ(A) dx^{Aᶜ}`:
`σ(A) e_{Aᶜ} = (−1)^{#A} e_M e_A^†`, `e_M = e₀ ⋯ e_m` the pseudoscalar. -/
theorem complementSign_smul_monomial_compl (A : Finset (Fin m)) :
    complementSign A • euclideanCliffordMonomial m Aᶜ =
      ((-1 : ℝ) ^ A.card) • (euclideanCliffordMonomial m Finset.univ *
        CliffordAlgebra.reverse (euclideanCliffordMonomial m A)) := by
  have h1 : euclideanCliffordMonomial m Aᶜ * euclideanCliffordMonomial m A =
      complementSign A • euclideanCliffordMonomial m Finset.univ := by
    rw [euclideanCliffordMonomial_mul, complementSign_eq,
      show Aᶜ ∆ A = Finset.univ by ext x; simp]
  have hσ : complementSign A * complementSign A = 1 := by
    rw [complementSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h2 : euclideanCliffordMonomial m Finset.univ = complementSign A •
      (euclideanCliffordMonomial m Aᶜ * euclideanCliffordMonomial m A) := by
    rw [h1, smul_smul, hσ, one_smul]
  rw [h2, smul_mul_assoc, mul_assoc, monomial_mul_reverse, mul_smul_comm, mul_one, smul_smul,
    smul_smul, show ((-1 : ℝ) ^ A.card * complementSign A * (-1) ^ A.card) =
      complementSign A * ((-1) ^ A.card) ^ 2 by ring, ← pow_mul, mul_comm A.card 2, pow_mul,
    neg_one_sq, one_pow, mul_one]

/-- **The de Witt basis** [BDS05, §4, p. 16]: with `eⱼ a = eⱼ a`, `εⱼ a = â eⱼ`,
`𝔉ⱼ = ½(eⱼ − εⱼ)` is `eⱼ ·` and `𝔉'ⱼ = ½(eⱼ + εⱼ)` is `eⱼ ∧`. -/
theorem vectorInner_eq_witt (j : Fin m) (a : EuclideanCliffordAlgebra m) :
    vectorInner (standardBasisVector j) a =
        (2⁻¹ : ℝ) • (ιₘ (standardBasisVector j) * a - CliffordAlgebra.involute a * ιₘ (standardBasisVector j)) ∧
      vectorOuter (standardBasisVector j) a =
        (2⁻¹ : ℝ) • (ιₘ (standardBasisVector j) * a + CliffordAlgebra.involute a * ιₘ (standardBasisVector j)) :=
  ⟨rfl, rfl⟩

/-- **The Clifford counterparts of Lemma 4.1** [BDS05, §4, p. 16], as operators on `Cl`:
`(−x ·)² = 0`, `(−x ∧)² = 0`, `(−x ·) + (−x ∧) = −x` (Clifford product),
`((−x ·) + (−x ∧))² = (−x ·)(−x ∧) + (−x ∧)(−x ·) = −|x|²`. -/
theorem neg_vectorInnerL_vectorOuterL_relations (x : EuclideanPoint m) :
    -vectorInnerL x * -vectorInnerL x = 0 ∧ -vectorOuterL x * -vectorOuterL x = 0 ∧
      -vectorInnerL x + -vectorOuterL x = -LinearMap.mulLeft ℝ (ιₘ x) ∧
      (-vectorInnerL x + -vectorOuterL x) * (-vectorInnerL x + -vectorOuterL x) =
        -vectorInnerL x * -vectorOuterL x + -vectorOuterL x * -vectorInnerL x ∧
      -vectorInnerL x * -vectorOuterL x + -vectorOuterL x * -vectorInnerL x =
        -(∑ i, x i * x i) • (1 : Module.End ℝ (EuclideanCliffordAlgebra m)) := by
  have h1 : vectorInnerL x * vectorInnerL x = 0 :=
    LinearMap.ext fun a => vectorInner_vectorInner x a
  have h2 : vectorOuterL x * vectorOuterL x = 0 :=
    LinearMap.ext fun a => vectorOuter_vectorOuter x a
  have h3 : vectorInnerL x * vectorOuterL x + vectorOuterL x * vectorInnerL x =
      (-(∑ i, x i * x i)) • (1 : Module.End ℝ (EuclideanCliffordAlgebra m)) :=
    LinearMap.ext fun a => by
      simpa [vectorInnerL, vectorOuterL, dotProduct] using vectorInner_vectorOuter_add x x a
  have nn : ∀ f g : Module.End ℝ (EuclideanCliffordAlgebra m), -f * -g = f * g := fun f g =>
    LinearMap.ext fun a => by simp
  have na : ∀ f g : Module.End ℝ (EuclideanCliffordAlgebra m), -f + -g = -(f + g) := fun f g =>
    LinearMap.ext fun a => by simp only [LinearMap.add_apply, LinearMap.neg_apply]; abel
  refine ⟨by rw [nn, h1], by rw [nn, h2], ?_, ?_, ?_⟩
  · rw [na]
    refine LinearMap.ext fun a => ?_
    simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.mulLeft_apply]
    rw [show vectorInnerL x a + vectorOuterL x a = ιₘ x * a from vectorInner_add_vectorOuter x a]
  · rw [na, nn, add_mul, mul_add, mul_add, h1, h2, nn, nn, zero_add, add_zero]
  · rw [nn, nn, h3]

/-! ## Even and odd parts -/

/-- The part of parity `i`: keep the coefficients of the `e_A`, `#A ≡ i (mod 2)`. -/
def parityProj (m : ℕ) (i : ZMod 2) : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm.toLinearMap ∘ₗ
    (LinearMap.pi fun A => if ((A.card : ZMod 2) = i) then LinearMap.proj A else 0) ∘ₗ
      (euclideanCliffordCoordinateEquiv m).toLinearMap

theorem coord_parityProj (i : ZMod 2) (a : EuclideanCliffordAlgebra m) (A : Finset (Fin m)) :
    𝒞 (parityProj m i a) A = if (A.card : ZMod 2) = i then 𝒞 a A else 0 := by
  simp only [parityProj, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.apply_symm_apply, LinearMap.pi_apply]
  split_ifs <;> simp

theorem mem_evenOdd_iff_coord (i : ZMod 2) (a : EuclideanCliffordAlgebra m) :
    a ∈ CliffordAlgebra.evenOdd (euclideanQuadraticForm m) i ↔
      ∀ A : Finset (Fin m), (A.card : ZMod 2) ≠ i → 𝒞 a A = 0 := by
  rw [mem_evenOdd_iff]
  exact ⟨fun h A hA => by_contra fun h' => hA (h A h'), fun h A hA => by_contra fun h' => hA (h A h')⟩

theorem parityProj_mem (i : ZMod 2) (a : EuclideanCliffordAlgebra m) :
    parityProj m i a ∈ CliffordAlgebra.evenOdd (euclideanQuadraticForm m) i := by
  rw [mem_evenOdd_iff_coord]
  intro A hA
  simp [coord_parityProj, hA]

theorem parityProj_zero_add_one (a : EuclideanCliffordAlgebra m) :
    parityProj m 0 a + parityProj m 1 a = a := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext A
  rw [map_add, Pi.add_apply, coord_parityProj, coord_parityProj]
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (A.card : ZMod 2) with h | h <;> simp [h]

theorem eq_zero_of_mem_evenOdd_zero_one {a : EuclideanCliffordAlgebra m}
    (h0 : a ∈ CliffordAlgebra.evenOdd (euclideanQuadraticForm m) 0)
    (h1 : a ∈ CliffordAlgebra.evenOdd (euclideanQuadraticForm m) 1) : a = 0 := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext A
  rw [map_zero, Pi.zero_apply]
  rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) (A.card : ZMod 2) with h | h
  · exact (mem_evenOdd_iff_coord 1 a).1 h1 A (by rw [h]; decide)
  · exact (mem_evenOdd_iff_coord 0 a).1 h0 A (by rw [h]; decide)

/-- The Dirac operator of `L ∘ F` at a point where `F` is differentiable. -/
theorem smoothDirac_comp_linearMap_apply
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    smoothDirac (fun y => L (F y)) x = ∑ j, ιₘ (standardBasisVector j) * L (smoothPartial j F x) := by
  simp only [smoothDirac, smul_eq_mul, smoothPartial_comp_linearMap_apply _ L hF]

/-- **`F` is monogenic iff `F_E` and `F_O` are** [BDS05, §2, p. 6], pointwise, `F` differentiable. -/
theorem smoothDirac_eq_zero_iff_even_odd {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    smoothDirac F x = 0 ↔ smoothDirac (fun y => parityProj m 0 (F y)) x = 0 ∧
      smoothDirac (fun y => parityProj m 1 (F y)) x = 0 := by
  rw [smoothDirac_comp_linearMap_apply _ hF, smoothDirac_comp_linearMap_apply _ hF]
  have hsum : smoothDirac F x = (∑ j, ιₘ (standardBasisVector j) * parityProj m 0 (smoothPartial j F x)) +
      ∑ j, ιₘ (standardBasisVector j) * parityProj m 1 (smoothPartial j F x) := by
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add, parityProj_zero_add_one, smoothDirac, smul_eq_mul]
  have hodd : (∑ j, ιₘ (standardBasisVector j) * parityProj m 0 (smoothPartial j F x)) ∈
      CliffordAlgebra.evenOdd (euclideanQuadraticForm m) 1 :=
    Submodule.sum_mem _ fun j _ => by
      simpa using SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ _) (parityProj_mem 0 _)
  have heven : (∑ j, ιₘ (standardBasisVector j) * parityProj m 1 (smoothPartial j F x)) ∈
      CliffordAlgebra.evenOdd (euclideanQuadraticForm m) 0 :=
    Submodule.sum_mem _ fun j _ => by
      have := SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ (standardBasisVector j))
        (parityProj_mem 1 (smoothPartial j F x))
      rwa [show (1 : ZMod 2) + 1 = 0 from rfl] at this
  rw [hsum]
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2, add_zero]⟩
  have h1 := eq_neg_of_add_eq_zero_left h
  have hb : (∑ j, ιₘ (standardBasisVector j) * parityProj m 0 (smoothPartial j F x)) ∈
      CliffordAlgebra.evenOdd (euclideanQuadraticForm m) 0 := by
    rw [h1]; exact Submodule.neg_mem _ heven
  have h0 := eq_zero_of_mem_evenOdd_zero_one hb hodd
  refine ⟨h0, ?_⟩
  rw [h0, zero_add] at h
  exact h

/-! ## Homogeneity -/

/-- **Euler's identity on `𝓔(Ω)`**: `E F = k F` for `F` homogeneous of degree `k` on `Ω`,
`F(t x) = tᵏ F(x)` whenever `t > 0`, `x, t x ∈ Ω`. -/
theorem multivectorCalculus_euler_of_homogeneous (hΩ : IsOpen Ω) {k : ℕ} {F : multivectorOnZero Ω}
    (hF : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t • x ∈ Ω →
      (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (t • x) =
        t ^ k • (F : EuclideanPoint m → EuclideanCliffordAlgebra m) x) :
    (multivectorCalculus hΩ).euler F = (k : ℝ) • F := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ Ω
  · rw [multivectorCalculus_euler_apply hΩ F hx, SetLike.val_smul, Pi.smul_apply]
    refine smoothEuler_eq_smul_of_eventually_homogeneous ?_
      (((MultivectorOnZero.smooth F).cliffordContDiffOn 1).differentiableAt hΩ hx)
    have hc : ContinuousAt (fun t : ℝ => t • x) 1 := by fun_prop
    have hmem : ∀ᶠ t in 𝓝 (1 : ℝ), t • x ∈ Ω :=
      hc.preimage_mem_nhds (by rw [one_smul]; exact hΩ.mem_nhds hx)
    filter_upwards [hmem, Ioi_mem_nhds one_pos] with t ht ht0
    rw [hF x hx t ht0 ht, Real.rpow_natCast]
  · rw [MultivectorOnZero.zero _ hx, SetLike.val_smul, Pi.smul_apply, MultivectorOnZero.zero _ hx,
      smul_zero]

/-- **Euler's identity for forms**: `E ω = k ω` for `ω` with coefficients homogeneous of degree `k`
on `Ω`. -/
theorem form_euler_of_homogeneous (hΩ : IsOpen Ω) {k : ℕ} {w : Finset (Fin m) → smoothOnZero Ω}
    (hw : ∀ A, ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t • x ∈ Ω →
      ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) (t • x) =
        t ^ k * ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) x) :
    (smoothFormCalculus hΩ).euler w = (k : ℝ) • w := by
  apply (formMultivectorEquiv Ω).injective
  rw [formMultivectorEquiv_euler, map_smul]
  refine multivectorCalculus_euler_of_homogeneous hΩ fun x hx t ht htx => ?_
  apply (euclideanCliffordCoordinateEquiv m).injective
  funext A
  rw [coord_formMultivectorEquiv, map_smul, Pi.smul_apply, coord_formMultivectorEquiv,
    hw A x hx t ht htx, smul_eq_mul]

/-! ## `𝓔(Ω)`: grades and pointwise maps -/

section Grades

local notation "𝔼" => multivectorOnZero Ω
local notation "⇑ᵥ" G => ((G : multivectorOnZero Ω) : EuclideanPoint m →
  EuclideanCliffordAlgebra m)


theorem multivectorOnZero_ext {F G : 𝔼} (h : ∀ x ∈ Ω, (⇑ᵥ F) x = (⇑ᵥ G) x) : F = G := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ Ω
  · exact h x hx
  · rw [MultivectorOnZero.zero F hx, MultivectorOnZero.zero G hx]

theorem mvPartial_mul_mvPointwise (hΩ : IsOpen Ω) (j : Fin m)
    (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) :
    mvPartial Ω hΩ j * mvPointwise L = mvPointwise L * mvPartial Ω hΩ j := by
  refine LinearMap.ext fun F => multivectorOnZero_ext fun x hx => ?_
  simp only [Module.End.mul_apply, mvPartial_apply_of_mem hΩ _ _ hx, mvPointwise_apply]
  exact smoothPartial_comp_linearMap_apply j L
    (((MultivectorOnZero.smooth F).cliffordContDiffOn 1).differentiableAt hΩ hx)

theorem isMultivectorGrade_mvPointwise_gradeProj (r : ℕ) (F : 𝔼) :
    IsMultivectorGrade r (mvPointwise (gradeProj m r) F) := fun _ => gradeProj_mem r _

theorem mvPointwise_gradeProj_of_grade {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    mvPointwise (gradeProj m r) F = F :=
  Subtype.ext (funext fun x => gradeProj_of_mem (hF x))

theorem IsMultivectorGrade.zero (r : ℕ) : IsMultivectorGrade r (0 : 𝔼) := fun _ =>
  Submodule.zero_mem _

theorem IsMultivectorGrade.add {r : ℕ} {F G : 𝔼} (hF : IsMultivectorGrade r F)
    (hG : IsMultivectorGrade r G) : IsMultivectorGrade r (F + G) := fun x =>
  Submodule.add_mem _ (hF x) (hG x)

theorem IsMultivectorGrade.neg {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    IsMultivectorGrade r (-F) := fun x => Submodule.neg_mem _ (hF x)

theorem IsMultivectorGrade.sub {r : ℕ} {F G : 𝔼} (hF : IsMultivectorGrade r F)
    (hG : IsMultivectorGrade r G) : IsMultivectorGrade r (F - G) := fun x =>
  Submodule.sub_mem _ (hF x) (hG x)

theorem IsMultivectorGrade.smul {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) (c : ℝ) :
    IsMultivectorGrade r (c • F) := fun x => Submodule.smul_mem _ c (hF x)

/-- The pointwise operator `T` on `𝓔(Ω)`, through the identification, as a statement on forms. -/
theorem isMultivectorGrade_of_form {r s : ℕ}
    {T : Module.End ℝ (Finset (Fin m) → smoothOnZero Ω)}
    (hT : ∀ w, IsFormDegree r w → IsFormDegree s (T w)) {F : 𝔼} (hF : IsMultivectorGrade r F) :
    IsMultivectorGrade s (formMultivectorEquiv Ω (T ((formMultivectorEquiv Ω).symm F))) := by
  rw [isMultivectorGrade_formMultivectorEquiv_iff]
  exact hT _ ((isMultivectorGrade_iff_isFormDegree F).1 hF)

/-- `∂^+` raises the grade. -/
theorem IsMultivectorGrade.d (hΩ : IsOpen Ω) {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    IsMultivectorGrade (r + 1) ((multivectorCalculus hΩ).d F) := by
  rw [multivectorCalculus_op (FormCalculus.map_d _ _) F]
  exact isMultivectorGrade_of_form (fun w hw => (smoothWeyl hΩ).isFormDegree_d hw) hF

/-- `∂^−` lowers the grade. -/
theorem IsMultivectorGrade.dStar (hΩ : IsOpen Ω) {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    IsMultivectorGrade (r - 1) ((multivectorCalculus hΩ).dStar F) := by
  rw [multivectorCalculus_op (FormCalculus.map_dStar _ _) F]
  exact isMultivectorGrade_of_form (fun w hw => (smoothWeyl hΩ).isFormDegree_dStar hw) hF

/-- `∂^−` vanishes on scalar functions. -/
theorem IsMultivectorGrade.dStar_zero (hΩ : IsOpen Ω) {F : 𝔼} (hF : IsMultivectorGrade 0 F) :
    (multivectorCalculus hΩ).dStar F = 0 := by
  refine multivectorOnZero_ext fun x hx => ?_
  rw [multivectorCalculus_dStar_apply hΩ F hx]
  refine Finset.sum_eq_zero fun j _ => ?_
  have h := smoothPartial_mem_euclideanGrade hF j x
  rw [euclideanGrade_zero, Submodule.mem_span_singleton] at h
  obtain ⟨c, hc⟩ := h
  rw [← hc, vectorInner_smul]
  simp [vectorInner]

/-- No grade above `m + 1`. -/
theorem IsMultivectorGrade.eq_zero {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) (hr : m < r) :
    F = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  rw [Submodule.coe_zero, Pi.zero_apply]
  refine (euclideanCliffordCoordinateEquiv m).injective (funext fun A => ?_)
  rw [map_zero, Pi.zero_apply]
  refine (mem_euclideanGrade_iff_coord _).1 (hF x) A ?_
  have := A.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

/-- `∂^+` vanishes on `m`-vector functions. -/
theorem IsMultivectorGrade.d_top (hΩ : IsOpen Ω) {F : 𝔼} (hF : IsMultivectorGrade m F) :
    (multivectorCalculus hΩ).d F = 0 :=
  (hF.d hΩ).eq_zero (by omega)

/-- **`∂F_r = 0` iff `∂^+F_r = 0` and `∂^−F_r = 0`**. -/
theorem hodgeDirac_eq_zero_iff (hΩ : IsOpen Ω) {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).hodgeDirac F = 0 ↔
      (multivectorCalculus hΩ).d F = 0 ∧ (multivectorCalculus hΩ).dStar F = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [FormCalculus.hodgeDirac, LinearMap.add_apply, h.1, h.2,
    add_zero]⟩
  rw [FormCalculus.hodgeDirac, LinearMap.add_apply] at h
  rcases Nat.eq_zero_or_pos r with hr | hr
  · subst hr
    have h0 := hF.dStar_zero hΩ
    rw [h0, add_zero] at h
    exact ⟨h, h0⟩
  · have hd := hF.d hΩ
    have hs := hF.dStar hΩ
    have hdF : (multivectorCalculus hΩ).d F = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      have hx := congrArg (fun G : 𝔼 => (⇑ᵥ G) x) h
      simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply] at hx
      have hm : (⇑ᵥ ((multivectorCalculus hΩ).d F)) x ∈ euclideanGrade m (r - 1) := by
        rw [eq_neg_of_add_eq_zero_left hx]
        exact Submodule.neg_mem _ (hs x)
      exact eq_zero_of_mem_euclideanGrade_of_mem (show r + 1 ≠ r - 1 by omega) (hd x) hm
    refine ⟨hdF, ?_⟩
    rwa [hdF, zero_add] at h


variable (hΩo : IsOpen Ω)

theorem form_d_eq_zero_iff (w : Finset (Fin m) → smoothOnZero Ω) :
    (smoothFormCalculus hΩo).d w = 0 ↔ (multivectorCalculus hΩo).d (formMultivectorEquiv Ω w) = 0 := by
  rw [← formMultivectorEquiv_d, LinearEquiv.map_eq_zero_iff]

theorem form_dStar_eq_zero_iff (w : Finset (Fin m) → smoothOnZero Ω) :
    (smoothFormCalculus hΩo).dStar w = 0 ↔
      (multivectorCalculus hΩo).dStar (formMultivectorEquiv Ω w) = 0 := by
  rw [← formMultivectorEquiv_dStar, LinearEquiv.map_eq_zero_iff]

theorem form_hodgeDirac_eq_zero_iff (w : Finset (Fin m) → smoothOnZero Ω) :
    (smoothFormCalculus hΩo).hodgeDirac w = 0 ↔
      (multivectorCalculus hΩo).hodgeDirac (formMultivectorEquiv Ω w) = 0 := by
  rw [← formMultivectorEquiv_hodgeDirac, LinearEquiv.map_eq_zero_iff]

end Grades

/-! ## The remark after Proposition 5.2, as printed -/

section Remark

local notation "𝕌" => (Set.univ : Set (EuclideanPoint 2))
local notation "𝕄" => multivectorCalculus (isOpen_univ : IsOpen 𝕌)
local notation "𝔽𝕌" => smoothFormCalculus (isOpen_univ : IsOpen 𝕌)
local notation "Φ𝕌" => formMultivectorEquiv 𝕌

set_option maxRecDepth 10000 in
/-- **The remark after Proposition 5.2 as printed** [BDS05, §5, p. 22]: "`∂^+F_r = 0` iff
`A_{r+1}` is monogenic"; false on `ℝ²` for `r = 1`, the image of the witness for forms
(`not_forall_d_eq_zero_iff_harmonic_printed`). -/
theorem not_forall_dPlus_eq_zero_iff_monogenic_printed :
    ¬ ∀ F A B : multivectorOnZero 𝕌, IsMultivectorGrade 1 F → IsMultivectorGrade 2 A →
      IsMultivectorGrade 0 B → (𝕄).d A = 0 → (𝕄).dStar B = 0 → F = (𝕄).dStar A + (𝕄).d B →
      ((𝕄).d F = 0 ↔ (𝕄).hodgeDirac A = 0) := by
  intro h
  refine not_forall_d_eq_zero_iff_harmonic_printed fun w a b hw ha hb hda hsb hwab => ?_
  have e := h (Φ𝕌 w) (Φ𝕌 a) (Φ𝕌 b) ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw)
    ((isMultivectorGrade_formMultivectorEquiv_iff a).2 ha)
    ((isMultivectorGrade_formMultivectorEquiv_iff b).2 hb)
    ((form_d_eq_zero_iff isOpen_univ a).1 hda) ((form_dStar_eq_zero_iff isOpen_univ b).1 hsb)
    (by rw [hwab, map_add, formMultivectorEquiv_dStar, formMultivectorEquiv_d])
  exact (form_d_eq_zero_iff isOpen_univ w).trans (e.trans ((hodgeDirac_eq_zero_iff isOpen_univ
    ((isMultivectorGrade_formMultivectorEquiv_iff a).2 ha)).trans
    (and_congr (form_d_eq_zero_iff isOpen_univ a).symm (form_dStar_eq_zero_iff isOpen_univ a).symm)))

set_option maxRecDepth 10000 in
/-- **The same, for `∂^−`, as printed** [BDS05, §5, p. 22]: "`∂^−F_r = 0` iff `B_{r−1}` is
monogenic"; false on `ℝ²` for `r = 1`. -/
theorem not_forall_dMinus_eq_zero_iff_monogenic_printed :
    ¬ ∀ F A B : multivectorOnZero 𝕌, IsMultivectorGrade 1 F → IsMultivectorGrade 2 A →
      IsMultivectorGrade 0 B → (𝕄).d A = 0 → (𝕄).dStar B = 0 → F = (𝕄).dStar A + (𝕄).d B →
      ((𝕄).dStar F = 0 ↔ (𝕄).hodgeDirac B = 0) := by
  intro h
  refine not_forall_dStar_eq_zero_iff_harmonic_printed fun w a b hw ha hb hda hsb hwab => ?_
  have e := h (Φ𝕌 w) (Φ𝕌 a) (Φ𝕌 b) ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw)
    ((isMultivectorGrade_formMultivectorEquiv_iff a).2 ha)
    ((isMultivectorGrade_formMultivectorEquiv_iff b).2 hb)
    ((form_d_eq_zero_iff isOpen_univ a).1 hda) ((form_dStar_eq_zero_iff isOpen_univ b).1 hsb)
    (by rw [hwab, map_add, formMultivectorEquiv_dStar, formMultivectorEquiv_d])
  exact (form_dStar_eq_zero_iff isOpen_univ w).trans (e.trans ((hodgeDirac_eq_zero_iff isOpen_univ
    ((isMultivectorGrade_formMultivectorEquiv_iff b).2 hb)).trans
    (and_congr (form_d_eq_zero_iff isOpen_univ b).symm (form_dStar_eq_zero_iff isOpen_univ b).symm)))

end Remark


/-! ## Further identities of `𝓔(Ω)` -/

section More

local notation "𝔼" => multivectorOnZero Ω
local notation "⇑ᵥ" G => ((G : multivectorOnZero Ω) : EuclideanPoint m →
  EuclideanCliffordAlgebra m)

/-- **`u · v_r = [u v_r]_{r−1}`** and **`u ∧ v_r = [u v_r]_{r+1}`**. -/
theorem gradeProj_ι_mul (u : Fin m → ℝ) {r : ℕ} {v : EuclideanCliffordAlgebra m}
    (hv : v ∈ euclideanGrade m r) :
    gradeProj m (r - 1) (ιₘ u * v) = vectorInner u v ∧
      gradeProj m (r + 1) (ιₘ u * v) = vectorOuter u v := by
  rw [← vectorInner_add_vectorOuter, map_add, map_add, gradeProj_of_mem (vectorInner_mem_euclideanGrade u hv),
    gradeProj_of_mem (vectorOuter_mem_euclideanGrade u hv)]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [vectorInner_of_mem_grade_zero u hv, map_zero, zero_add]
    exact ⟨gradeProj_of_mem_of_ne (vectorOuter_mem_euclideanGrade u hv) (by omega), trivial⟩
  · rw [gradeProj_of_mem_of_ne (vectorOuter_mem_euclideanGrade u hv) (by omega),
      gradeProj_of_mem_of_ne (vectorInner_mem_euclideanGrade u hv) (by omega), add_zero, zero_add]
    exact ⟨rfl, rfl⟩

variable (hΩ : IsOpen Ω)

theorem formMultivectorEquiv_hodgeDiracTilde (w : Finset (Fin m) → smoothOnZero Ω) :
    formMultivectorEquiv Ω ((smoothWeyl hΩ).formCalculus.hodgeDiracTilde w) =
      (multivectorCalculus hΩ).hodgeDiracTilde (formMultivectorEquiv Ω w) := by
  rw [formMultivectorEquiv_conj, multivectorCalculus_eq, FormCalculus.map_hodgeDiracTilde]

/-- **`∂̃F_r = 0` iff `∂F_r = 0`**. -/
theorem hodgeDiracTilde_eq_zero_iff {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).hodgeDiracTilde F = 0 ↔ (multivectorCalculus hΩ).hodgeDirac F = 0 := by
  have h : (multivectorCalculus hΩ).hodgeDiracTilde F =
      (multivectorCalculus hΩ).d F + -(multivectorCalculus hΩ).dStar F := by
    rw [FormCalculus.hodgeDiracTilde, LinearMap.sub_apply, sub_eq_add_neg]
  rw [hodgeDirac_eq_zero_iff hΩ hF, h]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [hF.dStar_zero hΩ, neg_zero, add_zero]
    exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
  · refine ⟨fun h0 => ?_, fun h0 => by rw [h0.1, h0.2, neg_zero, add_zero]⟩
    have hd := hF.d hΩ
    have hs := (hF.dStar hΩ).neg
    have hdF : (multivectorCalculus hΩ).d F = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      have hx := congrArg (fun G : 𝔼 => (⇑ᵥ G) x) h0
      simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply] at hx
      have hm : (⇑ᵥ ((multivectorCalculus hΩ).d F)) x ∈ euclideanGrade m (r - 1) := by
        rw [eq_neg_of_add_eq_zero_left hx]
        exact Submodule.neg_mem _ (hs x)
      exact eq_zero_of_mem_euclideanGrade_of_mem (show r + 1 ≠ r - 1 by omega) (hd x) hm
    refine ⟨hdF, ?_⟩
    rw [hdF, zero_add, neg_eq_zero] at h0
    exact h0

/-- **`F_r∂̃ = 0` iff `∂F_r = 0`**. -/
theorem mvRightTilde_eq_zero_iff {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    mvRightTilde Ω hΩ F = 0 ↔ (multivectorCalculus hΩ).hodgeDirac F = 0 := by
  rw [mvRightTilde_of_grade hΩ hF, smul_eq_zero_iff_right (pow_ne_zero _ (by norm_num))]

/-- **`−ΔF_r = ∂∂F_r = ∂(F_r^*∂̃) = (−1)^r ∂(F_r∂̃)`**. -/
theorem neg_laplacian_eq_involute {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    -(multivectorCalculus hΩ).laplacian F =
        (multivectorCalculus hΩ).hodgeDirac ((multivectorCalculus hΩ).hodgeDirac F) ∧
      (multivectorCalculus hΩ).hodgeDirac ((multivectorCalculus hΩ).hodgeDirac F) =
        (multivectorCalculus hΩ).hodgeDirac (mvRightTilde Ω hΩ (mvInvolute Ω F)) ∧
      (multivectorCalculus hΩ).hodgeDirac (mvRightTilde Ω hΩ (mvInvolute Ω F)) =
        ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDirac (mvRightTilde Ω hΩ F) := by
  refine ⟨?_, by rw [← (hodgeDirac_eq_mvRightTilde_mvInvolute hΩ hF).1], ?_⟩
  · rw [← Module.End.mul_apply, (multivectorCalculus hΩ).hodgeDirac_mul_self.2, LinearMap.neg_apply]
  · rw [mvInvolute_of_grade hF, map_smul, map_smul]

/-- **`ΔF_r = ∂̃∂̃F_r = ∂̃(F_r^*∂) = (−1)^r ∂̃(F_r∂)`**. -/
theorem laplacian_eq_involute {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).laplacian F =
        (multivectorCalculus hΩ).hodgeDiracTilde ((multivectorCalculus hΩ).hodgeDiracTilde F) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde ((multivectorCalculus hΩ).hodgeDiracTilde F) =
        (multivectorCalculus hΩ).hodgeDiracTilde (mvRightDirac Ω hΩ (mvInvolute Ω F)) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde (mvRightDirac Ω hΩ (mvInvolute Ω F)) =
        ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDiracTilde (mvRightDirac Ω hΩ F) := by
  refine ⟨?_, by rw [← (hodgeDirac_eq_mvRightTilde_mvInvolute hΩ hF).2], ?_⟩
  · rw [← Module.End.mul_apply, (multivectorCalculus hΩ).hodgeDiracTilde_mul_self.2]
  · rw [mvInvolute_of_grade hF, map_smul, map_smul]

/-- **`Δ̃F_r = ∂∂̃F_r = ∂(F_r^*∂) = (−1)^r ∂(F_r∂)`**. -/
theorem modLaplacian_eq_involute {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).modLaplacian F =
        (multivectorCalculus hΩ).hodgeDirac ((multivectorCalculus hΩ).hodgeDiracTilde F) ∧
      (multivectorCalculus hΩ).hodgeDirac ((multivectorCalculus hΩ).hodgeDiracTilde F) =
        (multivectorCalculus hΩ).hodgeDirac (mvRightDirac Ω hΩ (mvInvolute Ω F)) ∧
      (multivectorCalculus hΩ).hodgeDirac (mvRightDirac Ω hΩ (mvInvolute Ω F)) =
        ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDirac (mvRightDirac Ω hΩ F) := by
  refine ⟨?_, by rw [← (hodgeDirac_eq_mvRightTilde_mvInvolute hΩ hF).2], ?_⟩
  · rw [← Module.End.mul_apply, (multivectorCalculus hΩ).hodgeDirac_mul_hodgeDiracTilde]
  · rw [mvInvolute_of_grade hF, map_smul, map_smul]

/-- **`−Δ̃F_r = ∂̃∂F_r = ∂̃(F_r^*∂̃) = (−1)^r ∂̃(F_r∂̃)`**. -/
theorem neg_modLaplacian_eq_involute {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    -(multivectorCalculus hΩ).modLaplacian F =
        (multivectorCalculus hΩ).hodgeDiracTilde ((multivectorCalculus hΩ).hodgeDirac F) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde ((multivectorCalculus hΩ).hodgeDirac F) =
        (multivectorCalculus hΩ).hodgeDiracTilde (mvRightTilde Ω hΩ (mvInvolute Ω F)) ∧
      (multivectorCalculus hΩ).hodgeDiracTilde (mvRightTilde Ω hΩ (mvInvolute Ω F)) =
        ((-1 : ℝ) ^ r) • (multivectorCalculus hΩ).hodgeDiracTilde (mvRightTilde Ω hΩ F) := by
  refine ⟨?_, by rw [← (hodgeDirac_eq_mvRightTilde_mvInvolute hΩ hF).1], ?_⟩
  · rw [← Module.End.mul_apply, (multivectorCalculus hΩ).hodgeDiracTilde_mul_hodgeDirac,
      LinearMap.neg_apply]
  · rw [mvInvolute_of_grade hF, map_smul, map_smul]

/-- **`(−x ·) + (−x ∧) = −x`** on `𝓔(Ω)`: `(E⌋ + E⌉)F = −xF`. -/
theorem multivectorCalculus_eulerContract_add_eulerInflate_apply (F : 𝔼) (x : EuclideanPoint m) :
    (⇑ᵥ ((multivectorCalculus hΩ).eulerContract F + (multivectorCalculus hΩ).eulerInflate F)) x =
      -(ιₘ x * (⇑ᵥ F) x) := by
  rw [Submodule.coe_add, Pi.add_apply, multivectorCalculus_eulerContract_apply,
    multivectorCalculus_eulerInflate_apply, ← neg_add, vectorInner_add_vectorOuter]

/-- **Corollary 4.4 (ii)**: `𝓛_E F_r = (E + r)F_r`. -/
theorem multivectorCalculus_lieEuler_of_grade {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).lieEuler F = (multivectorCalculus hΩ).euler F + (r : ℝ) • F := by
  rw [(multivectorCalculus hΩ).lieEuler_eq, LinearMap.add_apply,
    multivectorCalculus_degreeOp_of_grade hΩ hF]

/-- **Corollary 4.8 (ii)**: `𝓛*_E F_r = (E + m − r)F_r`. -/
theorem multivectorCalculus_lieEulerStar_of_grade {r : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F) :
    (multivectorCalculus hΩ).lieEulerStar F =
      (multivectorCalculus hΩ).euler F + ((m : ℝ) - r) • F := by
  rw [(multivectorCalculus hΩ).lieEulerStar_eq, LinearMap.add_apply,
    multivectorCalculus_codegreeOp_of_grade hΩ hF]

/-- **Corollaries 4.5 (ii) and 4.9 (ii)**: for `F_{r,k}` homogeneous of degree `k`,
`𝓛_E F_{r,k} = (k + r)F_{r,k}` and `𝓛*_E F_{r,k} = (k + m − r)F_{r,k}`. -/
theorem multivectorCalculus_lieEuler_of_homogeneous {r k : ℕ} {F : 𝔼} (hF : IsMultivectorGrade r F)
    (hk : ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t • x ∈ Ω → (⇑ᵥ F) (t • x) = t ^ k • (⇑ᵥ F) x) :
    (multivectorCalculus hΩ).lieEuler F = ((k : ℝ) + r) • F ∧
      (multivectorCalculus hΩ).lieEulerStar F = ((k : ℝ) + ((m : ℝ) - r)) • F := by
  rw [multivectorCalculus_lieEuler_of_grade hΩ hF, multivectorCalculus_lieEulerStar_of_grade hΩ hF,
    multivectorCalculus_euler_of_homogeneous hΩ hk, add_smul, add_smul]
  exact ⟨rfl, rfl⟩

/-- **Corollaries 4.4 (i) and 4.8 (i)**: `𝓛_E ω^r = (E + r)ω^r`, `𝓛*_E ω^r = (E + m − r)ω^r`. -/
theorem form_lieEuler_of_degree {r : ℕ} {w : Finset (Fin m) → smoothOnZero Ω} (hw : IsFormDegree r w) :
    (smoothFormCalculus hΩ).lieEuler w = (smoothFormCalculus hΩ).euler w + (r : ℝ) • w ∧
      (smoothFormCalculus hΩ).lieEulerStar w =
        (smoothFormCalculus hΩ).euler w + ((m : ℝ) - r) • w := by
  rw [(smoothFormCalculus hΩ).lieEuler_eq, (smoothFormCalculus hΩ).lieEulerStar_eq,
    LinearMap.add_apply, LinearMap.add_apply,
    CoordinateWeyl.degreeOp_apply_of_isFormDegree _ hw,
    CoordinateWeyl.codegreeOp_apply_of_isFormDegree _ hw]
  exact ⟨rfl, rfl⟩

/-- **Corollaries 4.5 (i) and 4.9 (i)**: for `ω_k^r` with coefficients homogeneous of degree `k`,
`𝓛_E ω_k^r = (k + r)ω_k^r` and `𝓛*_E ω_k^r = (k + m − r)ω_k^r`. -/
theorem form_lieEuler_of_homogeneous {r k : ℕ} {w : Finset (Fin m) → smoothOnZero Ω}
    (hw : IsFormDegree r w)
    (hk : ∀ A, ∀ x ∈ Ω, ∀ t : ℝ, 0 < t → t • x ∈ Ω →
      ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) (t • x) =
        t ^ k * ((w A : smoothOnZero Ω) : EuclideanPoint m → ℝ) x) :
    (smoothFormCalculus hΩ).lieEuler w = ((k : ℝ) + r) • w ∧
      (smoothFormCalculus hΩ).lieEulerStar w = ((k : ℝ) + ((m : ℝ) - r)) • w := by
  rw [(form_lieEuler_of_degree hΩ hw).1, (form_lieEuler_of_degree hΩ hw).2,
    form_euler_of_homogeneous hΩ hk, add_smul, add_smul]
  exact ⟨rfl, rfl⟩

/-- **The Hodge–de Rham system (II)**: `Dω^r = 0` iff `dω^r = 0` and `d*ω^r = 0`. -/
theorem form_hodgeDirac_eq_zero_iff_and {r : ℕ} {w : Finset (Fin m) → smoothOnZero Ω}
    (hw : IsFormDegree r w) :
    (smoothFormCalculus hΩ).hodgeDirac w = 0 ↔
      (smoothFormCalculus hΩ).d w = 0 ∧ (smoothFormCalculus hΩ).dStar w = 0 :=
  (form_hodgeDirac_eq_zero_iff hΩ w).trans ((hodgeDirac_eq_zero_iff hΩ
    ((isMultivectorGrade_formMultivectorEquiv_iff w).2 hw)).trans
      (and_congr (form_d_eq_zero_iff hΩ w).symm (form_dStar_eq_zero_iff hΩ w).symm))

/-- **The Lie derivative along a vector field** `v = ∑ vⱼ ∂ⱼ`, `vⱼ` smooth on `Ω`:
`𝓛_v = d v⌋ + v⌋ d` commutes with `d` and with `v⌋`. -/
theorem form_lie_commute {v : Fin m → EuclideanPoint m → ℝ} (hv : ∀ j, ContDiffOn ℝ ∞ (v j) Ω) :
    ((smoothFormCalculus hΩ).d * (smoothFormCalculus hΩ).lie (fun j => formCoeff (smoothMul (hv j))) =
        (smoothFormCalculus hΩ).lie (fun j => formCoeff (smoothMul (hv j))) * (smoothFormCalculus hΩ).d) ∧
      ((smoothFormCalculus hΩ).fieldContract (fun j => formCoeff (smoothMul (hv j))) *
          (smoothFormCalculus hΩ).lie (fun j => formCoeff (smoothMul (hv j))) =
        (smoothFormCalculus hΩ).lie (fun j => formCoeff (smoothMul (hv j))) *
          (smoothFormCalculus hΩ).fieldContract (fun j => formCoeff (smoothMul (hv j)))) := by
  have hV : ∀ i j, (formCoeff (smoothMul (hv i)) * formCoeff (smoothMul (hv j)) :
      Module.End ℝ (Finset (Fin m) → smoothOnZero Ω)) =
        formCoeff (smoothMul (hv j)) * formCoeff (smoothMul (hv i)) := fun i j => by
    rw [← formCoeff_mul, smoothMul_comm, formCoeff_mul]
  have hVC : ∀ i j, (smoothFormCalculus hΩ).C i * formCoeff (smoothMul (hv j)) =
      formCoeff (smoothMul (hv j)) * (smoothFormCalculus hΩ).C i := fun i j =>
    formContract_mul_formCoeff i _
  have h1 := (smoothFormCalculus hΩ).d_commute_lie (fun j => formCoeff (smoothMul (hv j)))
  have h2 := (smoothFormCalculus hΩ).fieldContract_commute_lie _ hV hVC
  exact ⟨h1.1.trans h1.2.symm, h2.1.trans h2.2.symm⟩

end More

/-! ## Right multiplication by the pseudoscalar -/

section Pseudoscalar

variable {k : ℕ}

local notation "ιₖ" => CliffordAlgebra.ι (euclideanQuadraticForm (k + 1))

/-- The pseudoscalar `e_M = e₀ ⋯ e_k` of `Cl_{0,k+1}`. -/
abbrev pseudoscalar (k : ℕ) : EuclideanCliffordAlgebra (k + 1) :=
  euclideanCliffordMonomial (k + 1) Finset.univ

/-- `e_M u = (−1)^k u e_M` for a vector `u`. -/
theorem pseudoscalar_mul_ι (u : Fin (k + 1) → ℝ) :
    pseudoscalar k * ιₖ u = ((-1 : ℝ) ^ k) • (ιₖ u * pseudoscalar k) := by
  have hu : u = ∑ i, u i • standardBasisVector i := by
    funext j
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  rw [hu]
  simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm,
    smul_mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := gen_mul_euclideanCliffordMonomial_eq i (Finset.univ : Finset (Fin (k + 1)))
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at h
  have key : pseudoscalar k * ιₖ (standardBasisVector i) =
      ((-1 : ℝ) ^ k) • (ιₖ (standardBasisVector i) * pseudoscalar k) := by
    rw [h, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [key, smul_comm]

theorem involute_pseudoscalar :
    CliffordAlgebra.involute (pseudoscalar k) = ((-1 : ℝ) ^ (k + 1)) • pseudoscalar k := by
  rw [involute_euclideanCliffordMonomial, Finset.card_univ, Fintype.card_fin]

/-- **`u ∧ (a e_M) = (u · a) e_M`**. -/
theorem vectorOuter_mul_pseudoscalar (u : Fin (k + 1) → ℝ) (a : EuclideanCliffordAlgebra (k + 1)) :
    vectorOuter u (a * pseudoscalar k) = vectorInner u a * pseudoscalar k := by
  rw [vectorOuter, vectorInner, map_mul, involute_pseudoscalar, mul_smul_comm, smul_mul_assoc,
    mul_assoc, pseudoscalar_mul_ι, mul_smul_comm, smul_smul, ← pow_add,
    show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
    ← mul_assoc]
  simp only [smul_mul_assoc, sub_mul, mul_assoc]
  module

/-- **`u · (a e_M) = (u ∧ a) e_M`**. -/
theorem vectorInner_mul_pseudoscalar (u : Fin (k + 1) → ℝ) (a : EuclideanCliffordAlgebra (k + 1)) :
    vectorInner u (a * pseudoscalar k) = vectorOuter u a * pseudoscalar k := by
  rw [vectorOuter, vectorInner, map_mul, involute_pseudoscalar, mul_smul_comm, smul_mul_assoc,
    mul_assoc, pseudoscalar_mul_ι, mul_smul_comm, smul_smul, ← pow_add,
    show k + 1 + k = 2 * k + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul,
    ← mul_assoc]
  simp only [smul_mul_assoc, add_mul, mul_assoc]
  module

/-- `e_M e_M = ε`, `ε = ±1`. -/
theorem pseudoscalar_mul_self :
    pseudoscalar k * pseudoscalar k =
      euclideanMonomialSign (Finset.univ : Finset (Fin (k + 1))) Finset.univ • 1 := by
  rw [euclideanCliffordMonomial_mul, symmDiff_self, Finset.bot_eq_empty,
    euclideanCliffordMonomial_empty]

/-- Right multiplication by `e_M` maps `r`-vectors to `(k + 1 − r)`-vectors. -/
theorem mul_pseudoscalar_mem_euclideanGrade {r : ℕ} {a : EuclideanCliffordAlgebra (k + 1)}
    (ha : a ∈ euclideanGrade (k + 1) r) :
    a * pseudoscalar k ∈ euclideanGrade (k + 1) (k + 1 - r) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial_mul]
    refine Submodule.smul_mem _ _ ?_
    have : (A ∆ Finset.univ).card = k + 1 - r := by
      rw [show A ∆ Finset.univ = Aᶜ by ext x; simp [Finset.mem_symmDiff], Finset.card_compl, Fintype.card_fin,
        show A.card = r from hA]
    rw [← this]
    exact euclideanCliffordMonomial_mem_euclideanGrade _
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

variable {Ω : Set (EuclideanPoint (k + 1))}

variable (Ω) in
/-- **`F ↦ F e_M`** on `𝓔(Ω)`. -/
def mvMulPseudoscalar : Module.End ℝ (multivectorOnZero Ω) :=
  mvPointwise (LinearMap.mulRight ℝ (pseudoscalar k))

theorem mvMulPseudoscalar_apply (F : multivectorOnZero Ω) (x : EuclideanPoint (k + 1)) :
    ((mvMulPseudoscalar Ω F : multivectorOnZero Ω) : EuclideanPoint (k + 1) →
      EuclideanCliffordAlgebra (k + 1)) x =
      (F : EuclideanPoint (k + 1) → EuclideanCliffordAlgebra (k + 1)) x * pseudoscalar k := rfl

theorem mvMulPseudoscalar_mvMulPseudoscalar (F : multivectorOnZero Ω) :
    mvMulPseudoscalar Ω (mvMulPseudoscalar Ω F) =
      euclideanMonomialSign (Finset.univ : Finset (Fin (k + 1))) Finset.univ • F :=
  Subtype.ext (funext fun x => by
    rw [mvMulPseudoscalar_apply, mvMulPseudoscalar_apply, mul_assoc, pseudoscalar_mul_self,
      mul_smul_comm, mul_one]
    rfl)

theorem isMultivectorGrade_mvMulPseudoscalar {r : ℕ} {F : multivectorOnZero Ω}
    (hF : IsMultivectorGrade r F) : IsMultivectorGrade (k + 1 - r) (mvMulPseudoscalar Ω F) :=
  fun x => mul_pseudoscalar_mem_euclideanGrade (hF x)

theorem mvWedge_mul_mvMulPseudoscalar (j : Fin (k + 1)) :
    mvWedge Ω j * mvMulPseudoscalar Ω = mvMulPseudoscalar Ω * mvInner Ω j :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => vectorOuter_mul_pseudoscalar _ _)

theorem mvInner_mul_mvMulPseudoscalar (j : Fin (k + 1)) :
    mvInner Ω j * mvMulPseudoscalar Ω = mvMulPseudoscalar Ω * mvWedge Ω j :=
  LinearMap.ext fun _ => Subtype.ext (funext fun _ => vectorInner_mul_pseudoscalar _ _)

theorem mvPartial_mul_mvMulPseudoscalar (hΩ : IsOpen Ω) (j : Fin (k + 1)) :
    mvPartial Ω hΩ j * mvMulPseudoscalar Ω = mvMulPseudoscalar Ω * mvPartial Ω hΩ j := by
  refine LinearMap.ext fun F => Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ Ω
  · simp only [Module.End.mul_apply, mvPartial_apply_of_mem hΩ _ _ hx, mvMulPseudoscalar_apply]
    exact smoothPartial_comp_linearMap_apply j (LinearMap.mulRight ℝ (pseudoscalar k))
      (((MultivectorOnZero.smooth F).cliffordContDiffOn 1).differentiableAt hΩ hx)
  · simp only [Module.End.mul_apply, mvPartial_apply_of_notMem hΩ _ _ hx, mvMulPseudoscalar_apply,
      zero_mul]

/-- **`∂^+(F e_M) = (∂^−F) e_M`** [BDS05, proof of Lemma 5.6, p. 24]. -/
theorem d_mvMulPseudoscalar (hΩ : IsOpen Ω) (F : multivectorOnZero Ω) :
    (multivectorCalculus hΩ).d (mvMulPseudoscalar Ω F) =
      mvMulPseudoscalar Ω ((multivectorCalculus hΩ).dStar F) := by
  have h : (multivectorCalculus hΩ).d * mvMulPseudoscalar Ω =
      mvMulPseudoscalar Ω * ∑ j, mvInner Ω j * mvPartial Ω hΩ j := by
    simp only [FormCalculus.d, multivectorCalculus_W, multivectorCalculus_D, Finset.sum_mul,
      Finset.mul_sum, mul_assoc, mvPartial_mul_mvMulPseudoscalar hΩ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mvWedge_mul_mvMulPseudoscalar, mul_assoc]
  have h2 : (multivectorCalculus hΩ).dStar = ∑ j, mvInner Ω j * mvPartial Ω hΩ j := by
    refine LinearMap.ext fun G => ?_
    simp only [FormCalculus.dStar, multivectorCalculus_C, multivectorCalculus_D, LinearMap.neg_apply,
      LinearMap.sum_apply, Module.End.mul_apply, neg_neg, Finset.sum_neg_distrib]
  rw [← Module.End.mul_apply, h, h2]
  rfl

/-- **`∂^−(F e_M) = (∂^+F) e_M`** [BDS05, proof of Lemma 5.6, p. 24]. -/
theorem dStar_mvMulPseudoscalar (hΩ : IsOpen Ω) (F : multivectorOnZero Ω) :
    (multivectorCalculus hΩ).dStar (mvMulPseudoscalar Ω F) =
      mvMulPseudoscalar Ω ((multivectorCalculus hΩ).d F) := by
  have h2 : (multivectorCalculus hΩ).dStar = ∑ j, mvInner Ω j * mvPartial Ω hΩ j := by
    refine LinearMap.ext fun G => ?_
    simp only [FormCalculus.dStar, multivectorCalculus_C, multivectorCalculus_D, LinearMap.neg_apply,
      LinearMap.sum_apply, Module.End.mul_apply, neg_neg, Finset.sum_neg_distrib]
  have h : (∑ j, mvInner Ω j * mvPartial Ω hΩ j) * mvMulPseudoscalar Ω =
      mvMulPseudoscalar Ω * (multivectorCalculus hΩ).d := by
    simp only [FormCalculus.d, multivectorCalculus_W, multivectorCalculus_D, Finset.sum_mul,
      Finset.mul_sum, mul_assoc, mvPartial_mul_mvMulPseudoscalar hΩ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mvInner_mul_mvMulPseudoscalar, mul_assoc]
  rw [h2, ← Module.End.mul_apply, h]
  rfl

end Pseudoscalar

end CliffordAnalysis
