/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamIrreducibility
public import CliffordAnalysis.Spherical.HodgeDeRhamDimension

/-!
# The `O(m)`-modules `H^s_k` are mutually inequivalent

[DLS11, Theorem 2]: the nonzero `O(m)`-modules `H^s_k` (`formOrthogonalAction`,
`Spherical/HodgeDeRhamAction.lean`) are mutually inequivalent. Here, for `m ≥ 3`:

* `hodgeSphereForm`, `hodgeDeRhamAction`, `hodgeDeRhamPoleKernel` — the invariant sphere pairing,
  the action and the reproducing kernel `Z_c` at the pole `e_a` (`⟨Z_c, P⟩ = ⟨c, P(e_a)⟩`) on
  `H^s_k`, as public objects (`hodgeSphereForm_hodgeDeRhamPoleKernel`,
  `hodgeDeRhamAction_hodgeDeRhamPoleKernel`);
* `eq_zero_of_forall_repr_formOrthogonalAction_mem` — the `x ·` companion of the vanishing
  criterion of `Spherical/HodgeDeRhamIrreducibility.lean`;
* `hodgeDeRham_equivariant_poleKernel_eq_zero`, `repr_hodgeDeRham_equivariant_poleKernel_eq_zero`
  — an equivariant `f : H^s_k → H^{s'}_{k'}` is determined on the kernels by its values at the
  pole, and the coordinate reflections in `e_j^⊥`, `j ≠ a`, confine the `e_T`-coordinates of
  `f(Z_{e_S})(e_a)` to `T ∖ {a} = S ∖ {a}`;
* `eq_and_eq_zero_of_equivariant_injective_notMem`, `eq_and_eq_zero_of_equivariant_injective_mem`
  — so an injective equivariant `f` has `s' ∈ {s, s + 1}` unless `H^s_k = H^m_0`, and
  `s' ∈ {s − 1, s}` unless `H^s_k = H^0_0`;
* `hodgeDeRhamDim_lt_succ` — `dim H^s_k` (`finrank_hodgeDeRhamSubmodule`) is strictly increasing
  in `k`, `1 ≤ s ≤ m − 1`;
* `hodgeDeRham_inequivalent` — **an `O(m)`-equivariant isomorphism `H^s_k ≅ H^{s'}_{k'}` between
  nonzero modules forces `(s, k) = (s', k')`**.

## The argument

Applied to the isomorphism and to its inverse, the two pole constraints leave `s' = s`, or
`s' = s ± 1` with both modules among `H^0_0`, `H^m_0`, which needs `m = 1`. With `s' = s` the
dimensions agree, and the dimension determines `k`. No Casimir operator is needed.

## Low dimensions

For `m ≤ 2` the pole kernel argument does not apply (the stabilizer step of
`eq_zero_of_spinConj_equivariant_of_eval_eq_zero` needs a third index, and `dim H^1_k = 2` for
every `k` when `m = 2`); `Spherical/HodgeDeRhamInequivalenceLowDimension.lean` treats `m = 1, 2`
by the rotor generator and states the result for every `m ≥ 1` (`hodgeDeRham_inequivalent'`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "⟪" a ", " b "⟫" => cliffordScalarPair m a b

/-! ## The sphere pairing, the action and the pole kernel on `H^s_k` -/

/-- `H^s_k` is finite-dimensional, a subspace of `M_k`. -/
instance finiteDimensional_hodgeDeRhamSubmodule (m s k : ℕ) :
    FiniteDimensional ℝ (hodgeDeRhamSubmodule m s k) :=
  Submodule.finiteDimensional_of_le
    (inf_le_left : hodgeDeRhamSubmodule m s k ≤ homogeneousMonogenicSubmodule m k)

/-- The sphere pairing `∫ [P̄ Q]₀ dσ` on `H^s_k`. -/
def hodgeSphereForm (m s k : ℕ) : LinearMap.BilinForm ℝ (hodgeDeRhamSubmodule m s k) :=
  (polynomialSphereForm m).restrict _

/-- Unfolding `hodgeSphereForm`; true by `rfl`. -/
theorem hodgeSphereForm_apply {s k : ℕ} (x y : hodgeDeRhamSubmodule m s k) :
    hodgeSphereForm m s k x y = polynomialSphereForm m x y :=
  rfl

/-- The sphere pairing on `H^s_k` is definite, `m ≥ 1`. -/
private theorem eq_zero_of_hodgeSphereForm_self (hm : 0 < m) {s k : ℕ}
    {x : hodgeDeRhamSubmodule m s k}
    (h : hodgeSphereForm m s k x x = 0) : x = 0 := by
  refine Subtype.ext ?_
  rw [hodgeSphereForm_apply, polynomialSphereForm_apply,
    sphereScalarInner_self_eq_zero_iff (continuous_sphereCoordinates_sphereRestrict _)] at h
  exact eq_zero_of_sphereRestrict_eq_zero hm ((mem_homogeneousMonogenicSubmodule _).1 x.2.1).1 h

/-- The sphere pairing on `H^s_k` is nondegenerate, `m ≥ 1`. -/
theorem hodgeSphereForm_nondegenerate (hm : 0 < m) (s k : ℕ) :
    (hodgeSphereForm m s k).Nondegenerate :=
  ⟨fun x hx => eq_zero_of_hodgeSphereForm_self hm (hx x),
    fun y hy => eq_zero_of_hodgeSphereForm_self hm (hy y)⟩

/-- The action of `A ∈ O(m)` on `H^s_k`. -/
def hodgeDeRhamAction (s k : ℕ) (A : Matrix.orthogonalGroup (Fin m) ℝ) :
    hodgeDeRhamSubmodule m s k →ₗ[ℝ] hodgeDeRhamSubmodule m s k :=
  (formOrthogonalAction A).restrict fun _ hP => formOrthogonalAction_mem_hodgeDeRham A hP

/-- The action on `H^s_k` is `formOrthogonalAction`; true by `rfl`. -/
theorem coe_hodgeDeRhamAction {s k : ℕ} (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (x : hodgeDeRhamSubmodule m s k) :
    (hodgeDeRhamAction s k A x : CliffordPolynomial m) = formOrthogonalAction A x :=
  rfl

/-- `A · (A⁻¹ · x) = x` on `H^s_k`. -/
private theorem hodgeDeRhamAction_apply_inv {s k : ℕ} (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (x : hodgeDeRhamSubmodule m s k) : hodgeDeRhamAction s k A (hodgeDeRhamAction s k A⁻¹ x) = x :=
  Subtype.ext (formOrthogonalAction_apply_inv A x)

/-- The sphere pairing on `H^s_k` is invariant. -/
private theorem hodgeSphereForm_hodgeDeRhamAction {s k : ℕ} (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (x y : hodgeDeRhamSubmodule m s k) :
    hodgeSphereForm m s k (hodgeDeRhamAction s k A x) (hodgeDeRhamAction s k A y) =
      hodgeSphereForm m s k x y := by
  rw [hodgeSphereForm_apply, hodgeSphereForm_apply, coe_hodgeDeRhamAction, coe_hodgeDeRhamAction,
    polynomialSphereForm_formOrthogonalAction]

/-- **The reproducing kernel at the pole `e_a`**: `Z_c ∈ H^s_k` with `⟨Z_c, P⟩ = ⟨c, P(e_a)⟩`,
`m ≥ 1`. -/
def hodgeDeRhamPoleKernel (hm : 0 < m) (s k : ℕ) (a : Fin m) :
    EuclideanCliffordAlgebra m →ₗ[ℝ] hodgeDeRhamSubmodule m s k where
  toFun c := ((hodgeSphereForm m s k).toDual (hodgeSphereForm_nondegenerate hm s k)).symm
    ((cliffordScalarPair m).compl₂ ((LinearMap.proj (standardBasisVector a) ∘ₗ
      cliffordPolynomialRealize m) ∘ₗ (hodgeDeRhamSubmodule m s k).subtype) c)
  map_add' c c' := by rw [map_add, map_add]
  map_smul' r c := by rw [map_smul, map_smul]; rfl

/-- **The reproducing property** `⟨Z_c, x⟩ = ⟨c, x(e_a)⟩`. -/
theorem hodgeSphereForm_hodgeDeRhamPoleKernel (hm : 0 < m) {s k : ℕ} (a : Fin m)
    (c : EuclideanCliffordAlgebra m) (x : hodgeDeRhamSubmodule m s k) :
    hodgeSphereForm m s k (hodgeDeRhamPoleKernel hm s k a c) x =
      ⟪c, cliffordPolynomialRealize m (x : CliffordPolynomial m) (standardBasisVector a)⟫ := by
  change ((hodgeSphereForm m s k).toDual (hodgeSphereForm_nondegenerate hm s k))
    (((hodgeSphereForm m s k).toDual (hodgeSphereForm_nondegenerate hm s k)).symm _) x = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Two elements of `H^s_k` with the same pairings are equal. -/
private theorem eq_of_hodgeSphereForm_eq (hm : 0 < m) {s k : ℕ} {u v : hodgeDeRhamSubmodule m s k}
    (h : ∀ x, hodgeSphereForm m s k u x = hodgeSphereForm m s k v x) : u = v :=
  sub_eq_zero.1 ((hodgeSphereForm_nondegenerate hm s k).1 _ fun x => by
    rw [map_sub, LinearMap.sub_apply, h, sub_self])

/-- **The kernel is equivariant under the stabilizer of `e_a`**. -/
theorem hodgeDeRhamAction_hodgeDeRhamPoleKernel (hm : 0 < m) {s k : ℕ} {a : Fin m}
    {R : Matrix.orthogonalGroup (Fin m) ℝ}
    (hR : linearSubstMap (orthogonalMatrix R) (standardBasisVector a) = standardBasisVector a)
    (c : EuclideanCliffordAlgebra m) :
    hodgeDeRhamAction s k R (hodgeDeRhamPoleKernel hm s k a c) =
      hodgeDeRhamPoleKernel hm s k a (cliffordOrthogonalAut R c) := by
  apply eq_of_hodgeSphereForm_eq hm
  intro x
  conv_lhs => rw [← hodgeDeRhamAction_apply_inv R x]
  rw [hodgeSphereForm_hodgeDeRhamAction, hodgeSphereForm_hodgeDeRhamPoleKernel,
    hodgeSphereForm_hodgeDeRhamPoleKernel, coe_hodgeDeRhamAction,
    cliffordPolynomialRealize_formOrthogonalAction, inv_inv, hR,
    ← cliffordScalarPair_cliffordOrthogonalAut R, cliffordOrthogonalAut_apply_inv]

/-- `Z_{e_T} = 0` unless `#T = s`. -/
private theorem hodgeDeRhamPoleKernel_monomial_eq_zero (hm : 0 < m) {s k : ℕ} (a : Fin m)
    {T : Finset (Fin m)} (hT : T.card ≠ s) :
    hodgeDeRhamPoleKernel hm s k a (euclideanCliffordMonomial m T) = 0 :=
  eq_of_hodgeSphereForm_eq hm fun x => by
    rw [hodgeSphereForm_hodgeDeRhamPoleKernel, map_zero, LinearMap.zero_apply,
      cliffordScalarPair_monomial,
      repr_eq_zero_of_mem_euclideanGrade (cliffordPolynomialRealize_mem_euclideanGrade x.2.2 _) hT]

/-! ## Vanishing criteria -/

/-- `x ·` realized: `(x · P)(x) = x · P(x)`. -/
private theorem cliffordPolynomialRealize_positionInnerOn (P : CliffordPolynomial m)
    (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (positionInnerOn univ P) x =
      vectorInner x (cliffordPolynomialRealize m P x) := by
  rw [positionInnerOn, LinearMap.sum_apply, map_sum, Finset.sum_apply, vectorInner_eq_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_apply_eq_comp, coeffInner]
  generalize P = Q
  induction Q using TensorProduct.inductionOn with
  | tmul c p =>
    rw [polyCoeffMap_tmul, polyCoordMul_tmul]
    change cliffordPolynomialRealize m (CliffordPolynomial.tmul _ _) x =
      x i • vectorInner _ (cliffordPolynomialRealize m (CliffordPolynomial.tmul c p) x)
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, map_mul,
      MvPolynomial.eval_X, vectorInner_smul, mul_smul]
    rfl
  | add Q Q' hQ hQ' =>
    rw [map_add, map_add, map_add, Pi.add_apply, hQ, hQ', map_add, Pi.add_apply, vectorInner_add,
      smul_add]

/-- **The companion of `eq_zero_of_forall_repr_formOrthogonalAction`**: if the values at the
pole, in every rotated position, have no component along the `e_S` with `a ∈ S`, then
`x · P(x) = 0`, so `P = 0` (`injOn_positionInnerOn`), for `s ≥ 1` or `k ≥ 1`. -/
theorem eq_zero_of_forall_repr_formOrthogonalAction_mem {a : Fin m} {s k : ℕ}
    (hsk : 1 ≤ s ∨ 1 ≤ k) {P : CliffordPolynomial m} (hP : P ∈ hodgeDeRhamSubmodule m s k)
    (h : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (S : Finset (Fin m)), S.card = s → a ∈ S →
      (euclideanCliffordBasis m).repr
        (cliffordPolynomialRealize m (formOrthogonalAction A P) (standardBasisVector a)) S = 0) :
    P = 0 := by
  classical
  apply injOn_positionInnerOn hsk hP (Submodule.zero_mem _)
  rw [map_zero]
  apply cliffordPolynomialRealize_injective m
  funext x
  rw [cliffordPolynomialRealize_positionInnerOn, map_zero, Pi.zero_apply]
  set ρ := Real.sqrt (∑ i, x i ^ 2)
  have hρ : ρ ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  obtain ⟨A, hA, -⟩ := exists_reflection_linearSubstMap_eq (x := x)
    (y := ρ • standardBasisVector a) (by
      rw [← hρ]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, sum_standardBasisVector_sq,
        mul_one])
  have hhom : formOrthogonalAction A P ∈ homogeneousCliffordSubmodule m k :=
    formOrthogonalAction_mem_homogeneous A ((mem_homogeneousMonogenicSubmodule _).1 hP.1).1
  set z := cliffordPolynomialRealize m (formOrthogonalAction A P) (standardBasisVector a)
  have hz : cliffordOrthogonalAut A (cliffordPolynomialRealize m P x) = ρ ^ k • z := by
    rw [← cliffordPolynomialRealize_smul_of_mem_homogeneous hhom,
      cliffordPolynomialRealize_formOrthogonalAction, ← hA, ← linearSubstMap_matrixMul,
      ← orthogonalMatrix_mul, inv_mul_cancel, orthogonalMatrix_one, linearSubstMap_idMatrix]
  have hzs : z ∈ euclideanGrade m s :=
    cliffordPolynomialRealize_mem_euclideanGrade
      (formOrthogonalAction_mem_gradePolynomials A hP.2) _
  have hdot : vectorInner (standardBasisVector a) z = 0 := by
    rw [eq_sum_cliffordScalarPair_monomial z]
    change vectorInnerFamily m _ _ = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun T _ => ?_
    rw [map_smul]
    change _ • vectorInner _ _ = 0
    rw [vectorInner_gen_monomial, cliffordScalarPair_monomial]
    split_ifs with haT
    · by_cases hT : T.card = s
      · rw [h A T hT haT, zero_smul]
      · rw [repr_eq_zero_of_mem_euclideanGrade hzs hT, zero_smul]
    · rw [smul_zero]
  have hΛ : cliffordOrthogonalAut A (vectorInner x (cliffordPolynomialRealize m P x)) = 0 := by
    rw [cliffordOrthogonalAut_vectorInner, hA, hz]
    change vectorInnerFamily m _ _ = 0
    rw [map_smul, map_smul, LinearMap.smul_apply]
    change ρ ^ k • ρ • vectorInner _ z = 0
    rw [hdot, smul_zero, smul_zero]
  have := congrArg (cliffordOrthogonalAut A⁻¹) hΛ
  rwa [cliffordOrthogonalAut_inv_apply, map_zero] at this

/-- If the pole kernel vanishes on the `e_S`, `#S = s`, `a ∉ S`, then `H^s_k = 0`, for `s < m`
or `k ≥ 1`. -/
private theorem hodgeDeRham_eq_bot_of_poleKernel_notMem (hm : 0 < m) {s k : ℕ} {a : Fin m}
    (hsk : s < m ∨ 1 ≤ k)
    (h : ∀ S : Finset (Fin m), S.card = s → a ∉ S →
      hodgeDeRhamPoleKernel hm s k a (euclideanCliffordMonomial m S) = 0) :
    hodgeDeRhamSubmodule m s k = ⊥ := by
  refine eq_bot_iff.2 fun P hP => (Submodule.mem_bot ℝ).2 ?_
  refine eq_zero_of_forall_repr_formOrthogonalAction (a := a) hsk hP fun A S hS haS => ?_
  have := hodgeSphereForm_hodgeDeRhamPoleKernel hm a (euclideanCliffordMonomial m S)
    (hodgeDeRhamAction s k A ⟨P, hP⟩)
  rwa [h S hS haS, map_zero, LinearMap.zero_apply, coe_hodgeDeRhamAction,
    cliffordScalarPair_monomial, eq_comm] at this

/-- If the pole kernel vanishes on the `e_S`, `#S = s`, `a ∈ S`, then `H^s_k = 0`, for `s ≥ 1`
or `k ≥ 1`. -/
private theorem hodgeDeRham_eq_bot_of_poleKernel_mem (hm : 0 < m) {s k : ℕ} {a : Fin m}
    (hsk : 1 ≤ s ∨ 1 ≤ k)
    (h : ∀ S : Finset (Fin m), S.card = s → a ∈ S →
      hodgeDeRhamPoleKernel hm s k a (euclideanCliffordMonomial m S) = 0) :
    hodgeDeRhamSubmodule m s k = ⊥ := by
  refine eq_bot_iff.2 fun P hP => (Submodule.mem_bot ℝ).2 ?_
  refine eq_zero_of_forall_repr_formOrthogonalAction_mem (a := a) hsk hP fun A S hS haS => ?_
  have := hodgeSphereForm_hodgeDeRhamPoleKernel hm a (euclideanCliffordMonomial m S)
    (hodgeDeRhamAction s k A ⟨P, hP⟩)
  rwa [h S hS haS, map_zero, LinearMap.zero_apply, coe_hodgeDeRhamAction,
    cliffordScalarPair_monomial, eq_comm] at this

/-! ## Equivariant maps at the pole -/

section Equivariant

variable {s k s' k' : ℕ} (hm : 0 < m) {a : Fin m}
  {f : hodgeDeRhamSubmodule m s k →ₗ[ℝ] hodgeDeRhamSubmodule m s' k'}

include hm in
/-- **An equivariant map vanishing at the pole on a stable family of kernels kills it**, `m ≥ 3`:
for `f : H^s_k → H^{s'}_{k'}` commuting with `O(m)` and `π` commuting with `Λ(R)` for `R` fixing
`e_a`, if `f(Z_{π c})(e_a) = 0` for every `c`, then `f(Z_{π c}) = 0`. -/
theorem hodgeDeRham_equivariant_poleKernel_eq_zero (hm3 : 3 ≤ m)
    (hf : ∀ A x, f (hodgeDeRhamAction s k A x) = hodgeDeRhamAction s' k' A (f x))
    (π : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (hπ : ∀ R : Matrix.orthogonalGroup (Fin m) ℝ,
      linearSubstMap (orthogonalMatrix R) (standardBasisVector a) = standardBasisVector a →
        ∀ c, π (cliffordOrthogonalAut R c) = cliffordOrthogonalAut R (π c))
    (h0 : ∀ c, cliffordPolynomialRealize m
      (f (hodgeDeRhamPoleKernel hm s k a (π c)) : CliffordPolynomial m)
        (standardBasisVector a) = 0)
    (c : EuclideanCliffordAlgebra m) : f (hodgeDeRhamPoleKernel hm s k a (π c)) = 0 := by
  set T : EuclideanCliffordAlgebra m →ₗ[ℝ] CliffordPolynomial m :=
    (hodgeDeRhamSubmodule m s' k').subtype ∘ₗ f ∘ₗ hodgeDeRhamPoleKernel hm s k a ∘ₗ π
  have hT : ∀ c, T c = (f (hodgeDeRhamPoleKernel hm s k a (π c)) : CliffordPolynomial m) :=
    fun _ => rfl
  have hK : ∀ t : spinGroup (euclideanQuadraticForm m),
      linearSubstMap (spinMatrix t) (standardBasisVector a) = standardBasisVector a →
        ∀ c, spinConj t (T c) =
          T ((t : EuclideanCliffordAlgebra m) * c * star (t : EuclideanCliffordAlgebra m)) := by
    intro t ht c
    have hR : linearSubstMap (orthogonalMatrix (spinOrthogonal t)⁻¹) (standardBasisVector a) =
        standardBasisVector a :=
      linearSubstMap_inv_of_fix (by rwa [orthogonalMatrix_spinOrthogonal])
    rw [spinConj_eq_formOrthogonalAction, ← cliffordOrthogonalAut_spinOrthogonal_inv, hT, hT,
      ← coe_hodgeDeRhamAction, ← hf, hodgeDeRhamAction_hodgeDeRhamPoleKernel hm hR, hπ _ hR]
  have := eq_zero_of_spinConj_equivariant_of_eval_eq_zero hm3 T
    (fun c => by rw [hT]; exact Subtype.mem _) hK (fun c => by rw [hT]; exact h0 c) c
  exact Subtype.ext this

include hm in
/-- **The coordinate reflections constrain the pole values of an equivariant map**: the
`e_T`-coordinate of `f(Z_{e_S})(e_a)` vanishes when `T` and `S` differ at an index `j ≠ a`. -/
theorem repr_hodgeDeRham_equivariant_poleKernel_eq_zero
    (hf : ∀ A x, f (hodgeDeRhamAction s k A x) = hodgeDeRhamAction s' k' A (f x))
    {S T : Finset (Fin m)} {j : Fin m} (hja : j ≠ a) (hj : ¬(j ∈ T ↔ j ∈ S)) :
    (euclideanCliffordBasis m).repr (cliffordPolynomialRealize m
      (f (hodgeDeRhamPoleKernel hm s k a (euclideanCliffordMonomial m S)) : CliffordPolynomial m)
        (standardBasisVector a)) T = 0 := by
  classical
  set D := coordinateReflection j
  have hD : linearSubstMap (orthogonalMatrix D) (standardBasisVector a) = standardBasisVector a :=
    linearSubstMap_coordinateReflection_of_ne (Ne.symm hja)
  set y := cliffordPolynomialRealize m
    (f (hodgeDeRhamPoleKernel hm s k a (euclideanCliffordMonomial m S)) : CliffordPolynomial m)
      (standardBasisVector a)
  have h1 : (if j ∈ S then -1 else 1 : ℝ) • y = cliffordOrthogonalAut D y := by
    have := congrArg (fun x : hodgeDeRhamSubmodule m s' k' => cliffordPolynomialRealize m
      (x : CliffordPolynomial m) (standardBasisVector a))
      (hf D (hodgeDeRhamPoleKernel hm s k a (euclideanCliffordMonomial m S)))
    rw [hodgeDeRhamAction_hodgeDeRhamPoleKernel hm hD,
      cliffordOrthogonalAut_coordinateReflection_monomial, map_smul, map_smul,
      coe_hodgeDeRhamAction, cliffordPolynomialRealize_formOrthogonalAction,
      linearSubstMap_inv_of_fix hD] at this
    rw [← this, Submodule.coe_smul, map_smul, Pi.smul_apply]
  have h2 : (if j ∈ T then -1 else 1 : ℝ) * ⟪euclideanCliffordMonomial m T,
      cliffordOrthogonalAut D y⟫ = ⟪euclideanCliffordMonomial m T, y⟫ := by
    rw [← cliffordScalarPair_cliffordOrthogonalAut D (euclideanCliffordMonomial m T) y,
      cliffordOrthogonalAut_coordinateReflection_monomial, map_smul, LinearMap.smul_apply,
      smul_eq_mul]
  rw [← cliffordScalarPair_monomial]
  rw [← h1, map_smul, smul_eq_mul] at h2
  by_cases hjT : j ∈ T <;> by_cases hjS : j ∈ S <;> simp only [hjT, hjS] at hj h2 <;>
    simp at h2 hj <;> linarith

end Equivariant

/-! ## Equivariant injections change the degree of forms by at most one -/

section Injective

variable {s k s' k' : ℕ} {f : hodgeDeRhamSubmodule m s k →ₗ[ℝ] hodgeDeRhamSubmodule m s' k'}

private theorem pole_eq_zero_of_card (hm : 0 < m) {a : Fin m}
    (hf : ∀ A x, f (hodgeDeRhamAction s k A x) = hodgeDeRhamAction s' k' A (f x))
    {S : Finset (Fin m)}
    (hcard : ∀ T : Finset (Fin m), (∀ j, j ≠ a → (j ∈ T ↔ j ∈ S)) → S.card = s → T.card ≠ s') :
    cliffordPolynomialRealize m
      (f (hodgeDeRhamPoleKernel hm s k a (euclideanCliffordMonomial m S)) : CliffordPolynomial m)
        (standardBasisVector a) = 0 := by
  classical
  by_cases hS : S.card = s
  swap
  · rw [hodgeDeRhamPoleKernel_monomial_eq_zero hm a hS, map_zero]
    simp
  set y := cliffordPolynomialRealize m
    (f (hodgeDeRhamPoleKernel hm s k a (euclideanCliffordMonomial m S)) : CliffordPolynomial m)
      (standardBasisVector a)
  rw [eq_sum_cliffordScalarPair_monomial y]
  refine Finset.sum_eq_zero fun T _ => ?_
  rw [cliffordScalarPair_monomial]
  by_cases hT : T.card = s'
  · by_cases hj : ∃ j, j ≠ a ∧ ¬(j ∈ T ↔ j ∈ S)
    · obtain ⟨j, hja, hj⟩ := hj
      rw [repr_hodgeDeRham_equivariant_poleKernel_eq_zero hm hf hja hj, zero_smul]
    · push Not at hj
      exact absurd hT (hcard T hj hS)
  · rw [repr_eq_zero_of_mem_euclideanGrade
      (cliffordPolynomialRealize_mem_euclideanGrade (f _).2.2 _) hT, zero_smul]

/-- **An injective equivariant map out of `H^s_k` raises or keeps `s`, on the `e_S`, `a ∉ S`**:
unless `s' ∈ {s, s + 1}`, `H^s_k ≠ 0` forces `s = m`, `k = 0`, `m ≥ 3`. -/
theorem eq_and_eq_zero_of_equivariant_injective_notMem (hm : 3 ≤ m)
    (hf : ∀ A x, f (hodgeDeRhamAction s k A x) = hodgeDeRhamAction s' k' A (f x))
    (hinj : Function.Injective f) (hne : hodgeDeRhamSubmodule m s k ≠ ⊥) (hs : s ≤ m)
    (h1 : s' ≠ s) (h2 : s' ≠ s + 1) : s = m ∧ k = 0 := by
  classical
  have hm0 : 0 < m := by omega
  set a : Fin m := ⟨0, hm0⟩
  have h0 : ∀ c, cliffordPolynomialRealize m (f (hodgeDeRhamPoleKernel hm0 s k a
      (poleComplementProj a c)) : CliffordPolynomial m) (standardBasisVector a) = 0 := by
    have hL : ((LinearMap.proj (standardBasisVector a) ∘ₗ cliffordPolynomialRealize m) ∘ₗ
        (hodgeDeRhamSubmodule m s' k').subtype ∘ₗ f ∘ₗ hodgeDeRhamPoleKernel hm0 s k a ∘ₗ
          poleComplementProj a) = 0 := (euclideanCliffordBasis m).ext fun S => by
      rw [euclideanCliffordBasis_eq_monomial, LinearMap.zero_apply]
      change cliffordPolynomialRealize m (f (hodgeDeRhamPoleKernel hm0 s k a
        (poleComplementProj a (euclideanCliffordMonomial m S))) : CliffordPolynomial m)
          (standardBasisVector a) = 0
      rw [poleComplementProj_monomial]
      split_ifs with haS
      · rw [map_zero, map_zero]
        simp
      · refine pole_eq_zero_of_card hm0 hf fun T hT hS => ?_
        have hST : S ⊆ T := fun j hj => (hT j fun h => haS (h ▸ hj)).2 hj
        have hTS : T ⊆ insert a S := fun j hj => by
          by_cases hja : j = a
          · exact hja ▸ mem_insert_self a S
          · exact mem_insert_of_mem ((hT j hja).1 hj)
        have c1 := card_le_card hST
        have c2 := card_le_card hTS
        rw [card_insert_of_notMem haS] at c2
        omega
    exact fun c => LinearMap.congr_fun hL c
  have hZ := hodgeDeRham_equivariant_poleKernel_eq_zero hm0 hm hf (poleComplementProj a)
    (fun R hR c => poleComplementProj_cliffordOrthogonalAut hR c) h0
  by_contra hcon
  apply hne
  refine hodgeDeRham_eq_bot_of_poleKernel_notMem hm0 (a := a) (by omega) fun S _ haS => ?_
  have := hZ (euclideanCliffordMonomial m S)
  rw [poleComplementProj_monomial, ite_eq_right haS, ← map_zero f] at this
  exact hinj this

/-- **An injective equivariant map out of `H^s_k` lowers or keeps `s`, on the `e_S`, `a ∈ S`**:
unless `s' ∈ {s, s − 1}`, `H^s_k ≠ 0` forces `s = 0`, `k = 0`, `m ≥ 3`. -/
theorem eq_and_eq_zero_of_equivariant_injective_mem (hm : 3 ≤ m)
    (hf : ∀ A x, f (hodgeDeRhamAction s k A x) = hodgeDeRhamAction s' k' A (f x))
    (hinj : Function.Injective f) (hne : hodgeDeRhamSubmodule m s k ≠ ⊥)
    (h1 : s' ≠ s) (h2 : s' + 1 ≠ s) : s = 0 ∧ k = 0 := by
  classical
  have hm0 : 0 < m := by omega
  set a : Fin m := ⟨0, hm0⟩
  set π : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
    LinearMap.id - poleComplementProj a
  have hπ : ∀ S : Finset (Fin m), π (euclideanCliffordMonomial m S) =
      if a ∈ S then euclideanCliffordMonomial m S else 0 := fun S => by
    change euclideanCliffordMonomial m S - poleComplementProj a (euclideanCliffordMonomial m S) = _
    rw [poleComplementProj_monomial]
    split_ifs <;> simp
  have h0 : ∀ c, cliffordPolynomialRealize m (f (hodgeDeRhamPoleKernel hm0 s k a
      (π c)) : CliffordPolynomial m) (standardBasisVector a) = 0 := by
    have hL : ((LinearMap.proj (standardBasisVector a) ∘ₗ cliffordPolynomialRealize m) ∘ₗ
        (hodgeDeRhamSubmodule m s' k').subtype ∘ₗ f ∘ₗ hodgeDeRhamPoleKernel hm0 s k a ∘ₗ
          π) = 0 := (euclideanCliffordBasis m).ext fun S => by
      rw [euclideanCliffordBasis_eq_monomial, LinearMap.zero_apply]
      change cliffordPolynomialRealize m (f (hodgeDeRhamPoleKernel hm0 s k a
        (π (euclideanCliffordMonomial m S))) : CliffordPolynomial m)
          (standardBasisVector a) = 0
      rw [hπ]
      split_ifs with haS
      · refine pole_eq_zero_of_card hm0 hf fun T hT hS => ?_
        have hTS : T ⊆ S := fun j hj => by
          by_cases hja : j = a
          · exact hja ▸ haS
          · exact (hT j hja).1 hj
        have hST : S.erase a ⊆ T := fun j hj =>
          (hT j (mem_erase.1 hj).1).2 (mem_erase.1 hj).2
        have c1 := card_le_card hST
        have c2 := card_le_card hTS
        rw [card_erase_of_mem haS] at c1
        omega
      · rw [map_zero, map_zero]
        simp
    exact fun c => LinearMap.congr_fun hL c
  have hZ := hodgeDeRham_equivariant_poleKernel_eq_zero hm0 hm hf π
    (fun R hR c => by
      change cliffordOrthogonalAut R c - poleComplementProj a (cliffordOrthogonalAut R c) =
        cliffordOrthogonalAut R (c - poleComplementProj a c)
      rw [poleComplementProj_cliffordOrthogonalAut hR, map_sub]) h0
  by_contra hcon
  apply hne
  refine hodgeDeRham_eq_bot_of_poleKernel_mem hm0 (a := a) (by omega) fun S _ haS => ?_
  have := hZ (euclideanCliffordMonomial m S)
  rw [hπ, ite_eq_left_iff.2 (fun h => absurd haS h), ← map_zero f] at this
  exact hinj this

end Injective

/-! ## The dimension grows with `k` -/

private theorem dim_key (K M S : ℝ) (hK : 0 ≤ K) (hS : 1 ≤ S) (hSM : S + 1 ≤ M) (hM : 3 ≤ M) :
    (K + 1) * (2 * K + M) * ((K + S + 1) * (K + M - S + 1)) <
      (2 * K + M + 2) * (K + M) * ((K + S) * (K + M - S)) := by
  have hid : (2 * K + M + 2) * (K + M) * ((K + S) * (K + M - S)) -
      (K + 1) * (2 * K + M) * ((K + S + 1) * (K + M - S + 1)) =
      (K + 1) * ((M - 3) * (2 * K + M) * (K + M) + 2 * (K + M - 1) * (K + M)) +
        (S - 1) * (M - 1 - S) * ((M - 1) * (2 * K + M) + 2 * (K + M)) := by ring
  have h1 : 0 < (K + 1) * ((M - 3) * (2 * K + M) * (K + M) + 2 * (K + M - 1) * (K + M)) := by
    apply mul_pos (by linarith)
    have : 0 ≤ (M - 3) * (2 * K + M) * (K + M) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have : 0 < 2 * (K + M - 1) * (K + M) := mul_pos (by linarith) (by linarith)
    linarith
  have h2 : 0 ≤ (S - 1) * (M - 1 - S) * ((M - 1) * (2 * K + M) + 2 * (K + M)) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by nlinarith)
  linarith

/-- **`dim H^s_k` is strictly increasing in `k`**, `m ≥ 3`, `1 ≤ s ≤ m − 1`. -/
theorem hodgeDeRhamDim_lt_succ (hm : 3 ≤ m) {s : ℕ} (hs1 : 1 ≤ s) (hsm : s + 1 ≤ m) (k : ℕ) :
    hodgeDeRhamDim k m s < hodgeDeRhamDim (k + 1) m s := by
  have hne : ¬(s = 0 ∨ s = m) := by omega
  rw [hodgeDeRhamDim, hodgeDeRhamDim, ite_eq_right hne, ite_eq_right hne]
  have hc : (0 : ℝ) < ((m - 2).choose (s - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hB : (0 : ℝ) < ((k + m - 2).choose (m - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hnat := Nat.choose_mul_succ_eq (k + m - 2) (m - 2)
  rw [show k + m - 2 + 1 = k + 1 + m - 2 by omega,
    show k + 1 + m - 2 - (m - 2) = k + 1 by omega] at hnat
  have hreal : ((k + 1 + m - 2).choose (m - 2) : ℝ) =
      ((k + m - 2).choose (m - 2) : ℝ) * ((k : ℝ) + m - 1) / ((k : ℝ) + 1) := by
    rw [eq_div_iff (by positivity)]
    have h' : ((k + m - 2).choose (m - 2) : ℝ) * ((k + 1 + m - 2 : ℕ) : ℝ) =
        ((k + 1 + m - 2).choose (m - 2) : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [show ((k + 1 + m - 2 : ℕ) : ℝ) = (k : ℝ) + m - 1 by
      rw [Nat.cast_sub (by omega)]; push_cast; ring] at h'
    push_cast at h'
    linarith
  rw [hreal]
  generalize ((k + m - 2).choose (m - 2) : ℝ) = B at hB ⊢
  have hK : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hS1 : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hSM : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
  have hM : (3 : ℝ) ≤ m := by exact_mod_cast hm
  push_cast
  generalize (k : ℝ) = K at hK ⊢
  generalize (s : ℝ) = S at hS1 hSM ⊢
  generalize (m : ℝ) = M at hSM hM ⊢
  have hkey := dim_key K M S hK hS1 hSM hM
  rw [mul_assoc, mul_assoc, mul_lt_mul_iff_of_pos_left hc, ← sub_pos]
  have ha : 0 < K + S := by linarith
  have hb : 0 < K + M - S := by linarith
  have ha' : 0 < K + 1 + S := by linarith
  have hb' : 0 < K + 1 + M - S := by linarith
  have hK1 : 0 < K + 1 := by linarith
  rw [show B * (K + M - 1) / (K + 1) * ((2 * (K + 1) + M) * (K + 1 + M - 1) /
      ((K + 1 + S) * (K + 1 + M - S))) - B * ((2 * K + M) * (K + M - 1) / ((K + S) * (K + M - S))) =
      B * (K + M - 1) / ((K + 1) * ((K + 1 + S) * (K + 1 + M - S)) * ((K + S) * (K + M - S))) *
        ((2 * K + M + 2) * (K + M) * ((K + S) * (K + M - S)) -
          (K + 1) * (2 * K + M) * ((K + S + 1) * (K + M - S + 1))) by
    field_simp
    ring]
  apply mul_pos (div_pos (mul_pos hB (by linarith)) (by positivity))
  linarith

/-- **`k ↦ dim H^s_k` is injective**, `m ≥ 3`, `1 ≤ s ≤ m − 1`. -/
theorem hodgeDeRhamDim_injective (hm : 3 ≤ m) {s : ℕ} (hs1 : 1 ≤ s) (hsm : s + 1 ≤ m) :
    Function.Injective fun k => hodgeDeRhamDim k m s :=
  (strictMono_nat_of_lt_succ (hodgeDeRhamDim_lt_succ hm hs1 hsm)).injective

/-! ## Inequivalence -/

/-- **[DLS11, Theorem 2]: the nonzero `O(m)`-modules `H^s_k` are mutually inequivalent**, `m ≥ 3`:
an `O(m)`-equivariant linear isomorphism `H^s_k ≅ H^{s'}_{k'}` between nonzero ones forces
`(s, k) = (s', k')`. The coordinate reflections in `e_j^⊥`, `j ≠ a`, and the pole kernels show
that `s' ∈ {s − 1, s, s + 1}`, with `s' = s ± 1` possible only for `H^0_0`, `H^m_0`
(`eq_and_eq_zero_of_equivariant_injective_notMem`, `eq_and_eq_zero_of_equivariant_injective_mem`,
applied to the isomorphism and its inverse); for `s' = s` the dimension, strictly increasing in
`k` (`hodgeDeRhamDim_lt_succ`), gives `k = k'`. -/
theorem hodgeDeRham_inequivalent (hm : 3 ≤ m) {s k s' k' : ℕ}
    (hne : hodgeDeRhamSubmodule m s k ≠ ⊥) (hne' : hodgeDeRhamSubmodule m s' k' ≠ ⊥)
    (e : hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m s' k')
    (he : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (e P)) :
    s = s' ∧ k = k' := by
  have hsm : s ≤ m := by
    by_contra h
    exact hne (hodgeDeRhamSubmodule_eq_bot_of_lt (by omega))
  have hsm' : s' ≤ m := by
    by_contra h
    exact hne' (hodgeDeRhamSubmodule_eq_bot_of_lt (by omega))
  have hf : ∀ A x, e.toLinearMap (hodgeDeRhamAction s k A x) =
      hodgeDeRhamAction s' k' A (e.toLinearMap x) := fun A x => Subtype.ext (he A x)
  have hg : ∀ A y, e.symm.toLinearMap (hodgeDeRhamAction s' k' A y) =
      hodgeDeRhamAction s k A (e.symm.toLinearMap y) := fun A y => by
    apply e.injective
    change e (e.symm _) = e (hodgeDeRhamAction s k A (e.symm y))
    rw [LinearEquiv.apply_symm_apply]
    have := hf A (e.symm y)
    change e _ = _ at this
    rw [this]
    exact congrArg _ (e.apply_symm_apply y).symm
  have hss : s = s' := by
    by_contra hne_s
    rcases Nat.lt_or_gt_of_ne hne_s with hlt | hgt
    · by_cases h1 : s' = s + 1
      · have := eq_and_eq_zero_of_equivariant_injective_mem hm hf e.injective hne
          (Ne.symm hne_s) (by omega)
        have := eq_and_eq_zero_of_equivariant_injective_notMem hm hg e.symm.injective hne' hsm'
          hne_s (by omega)
        omega
      · have := eq_and_eq_zero_of_equivariant_injective_notMem hm hf e.injective hne hsm
          (Ne.symm hne_s) h1
        omega
    · by_cases h1 : s = s' + 1
      · have := eq_and_eq_zero_of_equivariant_injective_notMem hm hf e.injective hne hsm
          (Ne.symm hne_s) (by omega)
        have := eq_and_eq_zero_of_equivariant_injective_mem hm hg e.symm.injective hne'
          hne_s (by omega)
        omega
      · have := eq_and_eq_zero_of_equivariant_injective_mem hm hf e.injective hne
          (Ne.symm hne_s) (by omega)
        omega
  subst hss
  refine ⟨rfl, ?_⟩
  by_cases hs0 : s = 0
  · subst hs0
    have hk : k = 0 := by
      by_contra h; exact hne (hodgeDeRhamSubmodule_zero_left_eq_bot h)
    have hk' : k' = 0 := by
      by_contra h; exact hne' (hodgeDeRhamSubmodule_zero_left_eq_bot h)
    rw [hk, hk']
  by_cases hsm0 : s = m
  · subst hsm0
    have hk : k = 0 := by
      by_contra h; exact hne (hodgeDeRhamSubmodule_self_eq_bot h)
    have hk' : k' = 0 := by
      by_contra h; exact hne' (hodgeDeRhamSubmodule_self_eq_bot h)
    rw [hk, hk']
  apply hodgeDeRhamDim_injective (s := s) hm (by omega) (by omega)
  change hodgeDeRhamDim k m s = hodgeDeRhamDim k' m s
  rw [← finrank_hodgeDeRhamSubmodule (by omega) hsm, ← finrank_hodgeDeRhamSubmodule (by omega) hsm,
    e.finrank_eq]

end CliffordAnalysis
