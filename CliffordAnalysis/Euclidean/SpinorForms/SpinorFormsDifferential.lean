/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsDuality
public import CliffordAnalysis.Euclidean.Dirac

/-!
# The de Rham differential and the Dirac operator on spinor-valued forms

[DSS92, IV.2, Definition 2.2 and Lemmas 2.3–2.4, pp. 369–370; Theorem 2.7, p. 372]: an
`S`-valued differential form on `ℝ^m` is `w = ∑_A w_A dx_A` with `S`-valued coefficient functions;
`d w = ∑_{i, A} ∂_{x_i} w_A dx_i ∧ dx_A` is the de Rham differential, and the Dirac operator acts
on the coefficients, `∂_x w = ∑_A (∂_x w_A) dx_A` (Definition 2.2). Here the coefficient
functions are elements of an abstract left `Cl_{0,m}`-module `S`, and the coordinate derivatives
are a family `D : Fin m → S →ₗ[Cl_{0,m}] S` of Clifford-linear maps (the derivatives commute with
left multiplication by constants); `d² = 0` needs in addition that they commute with each other.
On coefficients, with `ε(i, A) = (−1)^{|{a ∈ A : a < i}|}` (`formSign`):

`(d w)_B = ∑_{i ∈ B} ε(i, B ∖ {i}) ∂_i w_{B∖{i}}`, `(∂_x w)_A = ∑_i e_i ∂_i w_A`,
`(δ w)_A = ∑_{i ∉ A} ε(i, A) ∂_i w_{A∪{i}}`,

`δ = ∑_i ∂_{x_i} ⌟ ∂_i` the divergence. The forms at one point of `SpinorForms.lean` are the case
of constant coefficients; `dx ∧ ·` and `∂_x ⌟ ·` act on the coefficients as there.

* `formWedgeWith`, `formContractWith` — `∑_i dx_i ∧ X_i` and `∑_i ∂_{x_i} ⌟ X_i` for a family of
  additive maps `X_i` of `S`; `formWedgeWith_formWedgeWith`, `formContractWith_formContractWith`,
  `formContractWith_formWedgeWith_add` — the (anti)commutation rules when the `X_i` and `Y_j`
  commute for `i ≠ j`.
* `formDeriv`, `formDirac`, `formDiv` — `d`, `∂_x` (Definition 2.2) and `δ`.
* `formDeriv_formDeriv` — **`d² = 0`**.
* `formDeriv_dxWedge`, `formDeriv_dxWedge_iterate` — `dx` is closed: `d (dx ∧ w) = −dx ∧ d w`,
  and `d ((dx)^r ∧ w) = (−1)^r (dx)^r ∧ d w` (the shift used in Theorem 2.5 and Lemma 2.6).
* `formDirac_eq_formDeriv_diracContract_add` — **Lemma 2.3**: `∂_x w = d(∂_x ⌟ w) + ∂_x ⌟ d w`.
* `diracContract_formDeriv_zeroForm` — on functions: `∂_x ⌟ d f = ∂_x f`.
* `two_smul_formDeriv` — **Theorem 2.7, last relation**: `2 d w = −∂_x(dx ∧ w) − dx ∧ ∂_x w`.
* `diracContract_formDirac_add` — `∂_x ⌟ ∂_x w + ∂_x (∂_x ⌟ w) = −2 δ w`;
  `diracContract_formDiv` — `∂_x ⌟ δ w = −δ (∂_x ⌟ w)`.
* `diracContract_diracContract_formDirac` — **Lemma 2.4**: `∂_x ⌟ w = 0` implies
  `∂_x ⌟ (∂_x ⌟ ∂_x w) = 0`.

## Deviations from the source

The coefficient functions are an abstract left `Cl_{0,m}`-module with Clifford-linear coordinate
derivatives, as for the library's algebraic Dirac operator (`euclideanDirac`); the smooth
`Cl_{0,m}`-valued functions on `ℝ^m` are the instance in `Smooth/SpinorForms/SpinorFormsSmooth.lean`. A form is
the family of all its coefficients. The source proves Lemma 2.4 in antisymmetric index notation;
here it is derived from `∂_x ⌟ ∂_x + ∂_x ∂_x ⌟ = −2δ` and `∂_x ⌟ δ = −δ ∂_x ⌟`, both instances of
the Clifford relation `e_i e_l + e_l e_i = −2δ_{il}`.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]

/-- The generator `e_i` of `Cl_{0,m}`. -/
local notation "𝔢" i:max => CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector i)

/-- A sign `ε(i, A)` passes through an additive map. -/
theorem map_formSign_smul (f : S →+ S) (i : Fin m) (A : Finset (Fin m)) (v : S) :
    f (formSign i A • v) = formSign i A • f v := by
  rw [formSign_eq_cast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul]

/-- For `i ≠ j` outside `A`: `ε(i, A ∪ {j}) ε(j, A) = −ε(j, A ∪ {i}) ε(i, A)`. -/
theorem formSign_insert_mul_formSign {i j : Fin m} {A : Finset (Fin m)} (hij : i ≠ j)
    (hi : i ∉ A) (hj : j ∉ A) :
    formSign i (insert j A) * formSign j A = -(formSign j (insert i A) * formSign i A) := by
  rw [formSign_insert hj, formSign_insert hi]
  rcases lt_or_gt_of_ne hij with h | h
  · simp only [h, not_lt_of_gt h, ↓reduceIte, one_mul, neg_mul, neg_neg]
    exact (commute_formSign _ _ _).eq
  · simp only [h, not_lt_of_gt h, ↓reduceIte, one_mul, neg_mul, neg_inj]
    exact (commute_formSign _ _ _).eq

/-- **`∑_i dx_i ∧ X_i`**: `(∑_i dx_i ∧ X_i w)_B = ∑_{i ∈ B} ε(i, B ∖ {i}) X_i w_{B∖{i}}`. -/
def formWedgeWith (X : Fin m → S →+ S) (w : Finset (Fin m) → S) (B : Finset (Fin m)) : S :=
  ∑ i ∈ B, formSign i (B.erase i) • X i (w (B.erase i))

/-- **`∑_i ∂_{x_i} ⌟ X_i`**: `(∑_i ∂_{x_i} ⌟ X_i w)_A = ∑_{i ∉ A} ε(i, A) X_i w_{A∪{i}}`. -/
def formContractWith (X : Fin m → S →+ S) (w : Finset (Fin m) → S) (A : Finset (Fin m)) : S :=
  ∑ i ∈ univ \ A, formSign i A • X i (w (insert i A))

/-- Two wedges anticommute when their operators commute off the diagonal:
`(∑ dx_i ∧ X_i)(∑ dx_j ∧ Y_j) = −(∑ dx_j ∧ Y_j)(∑ dx_i ∧ X_i)`. -/
theorem formWedgeWith_formWedgeWith (X Y : Fin m → S →+ S)
    (hXY : ∀ i j, i ≠ j → ∀ v, X i (Y j v) = Y j (X i v)) (w : Finset (Fin m) → S) :
    formWedgeWith X (formWedgeWith Y w) = -formWedgeWith Y (formWedgeWith X w) := by
  funext C
  have hexp : ∀ X Y : Fin m → S →+ S, formWedgeWith X (formWedgeWith Y w) C =
      ∑ i ∈ C, ∑ j ∈ C.erase i, (formSign i (C.erase i) * formSign j ((C.erase i).erase j)) •
        X i (Y j (w ((C.erase i).erase j))) := by
    intro X Y
    refine sum_congr rfl fun i _ => ?_
    rw [formWedgeWith, map_sum, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_formSign_smul, smul_smul]
  rw [Pi.neg_apply, hexp, hexp, ← sum_neg_distrib,
    sum_comm' (t' := C) (s' := fun j => C.erase j) (fun i j => by
      simp only [mem_erase]; tauto)]
  refine sum_congr rfl fun j hjC => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨hij, hiC⟩ := mem_erase.1 hi
  have hA : (C.erase j).erase i = (C.erase i).erase j := erase_right_comm
  have hCi : insert j ((C.erase i).erase j) = C.erase i :=
    insert_erase (mem_erase.2 ⟨hij.symm, hjC⟩)
  have hCj : insert i ((C.erase i).erase j) = C.erase j := by
    rw [← hA]; exact insert_erase (mem_erase.2 ⟨hij, hiC⟩)
  have hs := formSign_insert_mul_formSign hij (i := i) (j := j) (A := (C.erase i).erase j)
    (by rw [← hA]; exact notMem_erase i _) (notMem_erase j _)
  rw [hCi, hCj] at hs
  rw [hA, hs, neg_smul, hXY i j hij]

/-- Two contractions anticommute when their operators commute off the diagonal. -/
theorem formContractWith_formContractWith (X Y : Fin m → S →+ S)
    (hXY : ∀ i j, i ≠ j → ∀ v, X i (Y j v) = Y j (X i v)) (w : Finset (Fin m) → S) :
    formContractWith X (formContractWith Y w) = -formContractWith Y (formContractWith X w) := by
  funext A
  have hexp : ∀ X Y : Fin m → S →+ S, formContractWith X (formContractWith Y w) A =
      ∑ i ∈ univ \ A, ∑ j ∈ univ \ insert i A, (formSign i A * formSign j (insert i A)) •
        X i (Y j (w (insert j (insert i A)))) := by
    intro X Y
    refine sum_congr rfl fun i _ => ?_
    rw [formContractWith, map_sum, smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_formSign_smul, smul_smul]
  rw [Pi.neg_apply, hexp, hexp, ← sum_neg_distrib,
    sum_comm' (t' := univ \ A) (s' := fun j => univ \ insert j A) (fun i j => by
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]; tauto)]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hi hj
  obtain ⟨hij, hiA⟩ := hi
  have hs := formSign_insert_mul_formSign (Ne.symm hij) hj hiA
  rw [insert_comm, (commute_formSign i A _).eq, hs, neg_smul, hXY i j hij,
    (commute_formSign i (insert j A) _).eq]

/-- The mixed rule: when `X_i` and `Y_j` commute off the diagonal, the cross terms of
`(∑ ∂_{x_j} ⌟ Y_j)(∑ dx_i ∧ X_i) + (∑ dx_i ∧ X_i)(∑ ∂_{x_j} ⌟ Y_j)` cancel. -/
theorem formContractWith_formWedgeWith_add (X Y : Fin m → S →+ S)
    (hXY : ∀ i j, i ≠ j → ∀ v, X i (Y j v) = Y j (X i v)) (w : Finset (Fin m) → S)
    (A : Finset (Fin m)) :
    formContractWith Y (formWedgeWith X w) A + formWedgeWith X (formContractWith Y w) A =
      ∑ j ∈ univ \ A, Y j (X j (w A)) + ∑ i ∈ A, X i (Y i (w A)) := by
  have h1 : formContractWith Y (formWedgeWith X w) A =
      ∑ j ∈ univ \ A, (Y j (X j (w A)) + ∑ i ∈ A,
        (formSign j A * formSign i (insert j (A.erase i))) •
          Y j (X i (w (insert j (A.erase i))))) := by
    refine sum_congr rfl fun j hj => ?_
    have hjA : j ∉ A := (mem_sdiff.1 hj).2
    rw [formWedgeWith, sum_insert hjA, erase_insert hjA, map_add, map_formSign_smul,
      smul_add, smul_smul, formSign_mul_self, one_smul, map_sum, smul_sum]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hji : i ≠ j := fun h => hjA (h ▸ hi)
    rw [erase_insert_of_ne hji.symm, map_formSign_smul, smul_smul]
  have h2 : formWedgeWith X (formContractWith Y w) A =
      ∑ i ∈ A, (X i (Y i (w A)) + ∑ j ∈ univ \ A,
        (formSign i (A.erase i) * formSign j (A.erase i)) •
          X i (Y j (w (insert j (A.erase i))))) := by
    refine sum_congr rfl fun i hi => ?_
    have hsd : univ \ A.erase i = insert i (univ \ A) := by
      ext x
      by_cases hx : x = i
      · subst hx; simp [hi]
      · simp [hx]
    rw [formContractWith, hsd, sum_insert (fun h => (mem_sdiff.1 h).2 hi), insert_erase hi,
      map_add, map_formSign_smul, smul_add, smul_smul, formSign_mul_self, one_smul, map_sum,
      smul_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [map_formSign_smul, smul_smul]
  have hcross : ∑ j ∈ univ \ A, ∑ i ∈ A,
      (formSign j A * formSign i (insert j (A.erase i))) •
        Y j (X i (w (insert j (A.erase i)))) +
      ∑ i ∈ A, ∑ j ∈ univ \ A, (formSign i (A.erase i) * formSign j (A.erase i)) •
        X i (Y j (w (insert j (A.erase i)))) = 0 := by
    rw [sum_comm, ← sum_add_distrib]
    refine sum_eq_zero fun i hi => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun j hj => ?_
    have hjA : j ∉ A := (mem_sdiff.1 hj).2
    have hij : i ≠ j := fun h => hjA (h ▸ hi)
    rw [formSign_mul_formSign_insert hi hjA, neg_smul, hXY i j hij, neg_add_cancel]
  rw [h1, h2, sum_add_distrib, sum_add_distrib, add_add_add_comm, hcross, add_zero]

/-! ### `d`, `∂_x` and `δ` -/

variable (D : Fin m → S →ₗ[EuclideanCliffordAlgebra m] S)

/-- **The de Rham differential**: `(d w)_B = ∑_{i ∈ B} ε(i, B ∖ {i}) ∂_i w_{B∖{i}}`. -/
def formDeriv (w : Finset (Fin m) → S) (B : Finset (Fin m)) : S :=
  ∑ i ∈ B, formSign i (B.erase i) • D i (w (B.erase i))

/-- **The Dirac operator on forms** ([DSS92, IV.2, Definition 2.2, p. 369]):
`(∂_x w)_A = ∂_x w_A = ∑_i e_i ∂_i w_A`. -/
def formDirac (w : Finset (Fin m) → S) (A : Finset (Fin m)) : S :=
  euclideanDirac D (w A)

/-- **The divergence** `δ = ∑_i ∂_{x_i} ⌟ ∂_i`: `(δ w)_A = ∑_{i ∉ A} ε(i, A) ∂_i w_{A∪{i}}`. -/
def formDiv (w : Finset (Fin m) → S) (A : Finset (Fin m)) : S :=
  ∑ i ∈ univ \ A, formSign i A • D i (w (insert i A))

/-- The `0`-form with value `f`: its coefficient at `∅` is `f`, the others vanish. -/
def zeroForm (f : S) : Finset (Fin m) → S :=
  fun A => if A = ∅ then f else 0

theorem formDeriv_eq_formWedgeWith :
    formDeriv D = formWedgeWith (fun i => (D i).toAddMonoidHom) := rfl

theorem formDiv_eq_formContractWith :
    formDiv D = formContractWith (fun i => (D i).toAddMonoidHom) := rfl

theorem dxWedge_eq_formWedgeWith :
    (dxWedge : (Finset (Fin m) → S) → _) =
      formWedgeWith (fun i => DistribSMul.toAddMonoidHom S (𝔢 i)) := by
  funext w B
  exact sum_congr rfl fun i _ => mul_smul _ _ _

theorem diracContract_eq_formContractWith :
    (diracContract : (Finset (Fin m) → S) → _) =
      formContractWith (fun i => DistribSMul.toAddMonoidHom S (𝔢 i)) := by
  funext w A
  exact sum_congr rfl fun i _ => mul_smul _ _ _

theorem euclideanDirac_eq_sum (v : S) : euclideanDirac D v = ∑ i, (𝔢 i) • D i v := by
  simp only [euclideanDirac, dirac, standardCliffordFrame_vec]

theorem euclideanDirac_zero : euclideanDirac D (0 : S) = 0 := by
  simp [euclideanDirac_eq_sum]

theorem formDeriv_add (w v : Finset (Fin m) → S) :
    formDeriv D (w + v) = formDeriv D w + formDeriv D v := by
  funext B
  simp only [formDeriv, Pi.add_apply, map_add, smul_add, sum_add_distrib]

theorem formDeriv_smul (a : EuclideanCliffordAlgebra m) (w : Finset (Fin m) → S) :
    formDeriv D (a • w) = a • formDeriv D w := by
  funext B
  simp only [formDeriv, Pi.smul_apply, map_smul, smul_sum, smul_smul,
    (commute_formSign _ _ a).eq]

theorem formDeriv_zsmul (n : ℤ) (w : Finset (Fin m) → S) :
    formDeriv D (n • w) = n • formDeriv D w := by
  funext B
  simp only [formDeriv, Pi.smul_apply, map_zsmul, smul_sum, smul_comm (formSign _ _) n]

theorem formDeriv_zero : formDeriv D (0 : Finset (Fin m) → S) = 0 := by
  funext B
  simp [formDeriv]

theorem formDeriv_sum {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin m) → S) :
    formDeriv D (∑ i ∈ s, f i) = ∑ i ∈ s, formDeriv D (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [formDeriv_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, formDeriv_add, ih]

theorem formDirac_add (w v : Finset (Fin m) → S) :
    formDirac D (w + v) = formDirac D w + formDirac D v := by
  funext A
  simp only [formDirac, euclideanDirac_eq_sum, Pi.add_apply, map_add, smul_add,
    sum_add_distrib]

/-- `d` maps `k`-forms to `(k + 1)`-forms. -/
theorem isHomogeneousForm_formDeriv {k : ℕ} {w : Finset (Fin m) → S} (hw : IsHomogeneousForm k w) :
    IsHomogeneousForm (k + 1) (formDeriv D w) := by
  intro B hB
  refine sum_eq_zero fun i hi => ?_
  have := card_pos.2 ⟨i, hi⟩
  rw [hw _ (by rw [card_erase_of_mem hi]; omega), map_zero, smul_zero]

/-- `∂_x` preserves the degree. -/
theorem isHomogeneousForm_formDirac {k : ℕ} {w : Finset (Fin m) → S} (hw : IsHomogeneousForm k w) :
    IsHomogeneousForm k (formDirac D w) := by
  intro A hA
  simp only [formDirac, hw A hA, euclideanDirac_zero]

/-- **`d² = 0`** for commuting coordinate derivatives. -/
theorem formDeriv_formDeriv (hD : ∀ i j v, D i (D j v) = D j (D i v))
    (w : Finset (Fin m) → S) : formDeriv D (formDeriv D w) = 0 := by
  have h := formWedgeWith_formWedgeWith (fun i => (D i).toAddMonoidHom)
    (fun i => (D i).toAddMonoidHom) (fun i j _ v => hD i j v) w
  rw [← formDeriv_eq_formWedgeWith, eq_neg_iff_add_eq_zero, ← two_zsmul] at h
  exact eq_zero_of_zsmul_fun_eq_zero m two_ne_zero h

/-- **`dx` is closed**: `d (dx ∧ w) = −dx ∧ d w`. -/
theorem formDeriv_dxWedge (w : Finset (Fin m) → S) :
    formDeriv D (dxWedge w) = -dxWedge (formDeriv D w) := by
  rw [formDeriv_eq_formWedgeWith, dxWedge_eq_formWedgeWith]
  exact formWedgeWith_formWedgeWith _ _ (fun i j _ v => (D i).map_smul _ v) w

/-- `d ((dx)^r ∧ w) = (−1)^r (dx)^r ∧ d w`. -/
theorem formDeriv_dxWedge_iterate (w : Finset (Fin m) → S) :
    ∀ r : ℕ, formDeriv D (dxWedge^[r] w) = ((-1 : ℤ) ^ r) • dxWedge^[r] (formDeriv D w)
  | 0 => by simp
  | r + 1 => by
    rw [Function.iterate_succ_apply', formDeriv_dxWedge, formDeriv_dxWedge_iterate w r,
      dxWedge_zsmul, Function.iterate_succ_apply', pow_succ, mul_neg_one, neg_smul]

/-- **Lemma 2.3** ([DSS92, IV.2, Lemma 2.3, p. 369]): `∂_x w = d(∂_x ⌟ w) + ∂_x ⌟ d w`. -/
theorem formDirac_eq_formDeriv_diracContract_add (w : Finset (Fin m) → S) :
    formDirac D w = formDeriv D (diracContract w) + diracContract (formDeriv D w) := by
  funext A
  rw [Pi.add_apply, add_comm, formDeriv_eq_formWedgeWith, diracContract_eq_formContractWith,
    formContractWith_formWedgeWith_add _ _ (fun i j _ v => (D i).map_smul _ v),
    formDirac, euclideanDirac_eq_sum, ← sum_sdiff (subset_univ A)]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  exact ((D i).map_smul _ _).symm

/-- **On functions**: `∂_x ⌟ d f = ∂_x f`, the coefficient at `∅` of `∂_x ⌟` of the `1`-form
`d f = ∑ ∂_i f dx_i`. -/
theorem diracContract_formDeriv_zeroForm (f : S) :
    diracContract (formDeriv D (zeroForm f)) ∅ = euclideanDirac D f := by
  have h := congrFun (formDirac_eq_formDeriv_diracContract_add D (zeroForm f)) ∅
  have h0 : diracContract (zeroForm (m := m) f) = 0 :=
    diracContract_of_isHomogeneousForm_zero fun A hA => by
      simp only [zeroForm, card_eq_zero.not.1 hA, ↓reduceIte]
  rw [h0, formDeriv_zero, Pi.add_apply, Pi.zero_apply, zero_add, formDirac] at h
  rw [← h]
  simp [zeroForm]

/-- `(d f)_{{i}} = ∂_i f` for a function `f`. -/
theorem formDeriv_zeroForm_singleton (f : S) (i : Fin m) :
    formDeriv D (zeroForm f) {i} = D i f := by
  simp [formDeriv, zeroForm, formSign]

/-- The Clifford relation for the Dirac operator: `e_i ∂_x v + ∂_x (e_i v) = −2 ∂_i v`. -/
theorem gen_smul_euclideanDirac_add (i : Fin m) (v : S) :
    (𝔢 i) • euclideanDirac D v + euclideanDirac D ((𝔢 i) • v) = (-2 : ℤ) • D i v := by
  rw [euclideanDirac_eq_sum, euclideanDirac_eq_sum, smul_sum, ← sum_add_distrib,
    sum_eq_single i]
  · rw [map_smul, smul_smul, gen_mul_gen_self, neg_one_smul]
    abel
  · intro l _ hl
    rw [map_smul, smul_smul, smul_smul, ι_standardBasisVector_mul_comm (Ne.symm hl), neg_smul,
      neg_add_cancel]
  · exact fun h => absurd (mem_univ i) h

theorem euclideanDirac_formSign_smul (i : Fin m) (A : Finset (Fin m)) (v : S) :
    euclideanDirac D (formSign i A • v) = formSign i A • euclideanDirac D v := by
  rw [euclideanDirac_eq_sum, euclideanDirac_eq_sum, smul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [map_smul, smul_smul, smul_smul, (commute_formSign i A _).eq]

theorem euclideanDirac_sum {ι : Type*} (s : Finset ι) (f : ι → S) :
    euclideanDirac D (∑ i ∈ s, f i) = ∑ i ∈ s, euclideanDirac D (f i) := by
  simp only [euclideanDirac_eq_sum, map_sum, smul_sum]
  exact sum_comm

/-- **Theorem 2.7, last relation** ([DSS92, IV.2, Theorem 2.7, p. 372]):
`2 d w = −∂_x (dx ∧ w) − dx ∧ ∂_x w`. -/
theorem two_smul_formDeriv (w : Finset (Fin m) → S) :
    (2 : ℤ) • formDeriv D w = -formDirac D (dxWedge w) - dxWedge (formDirac D w) := by
  funext B
  have key : ∀ i ∈ B, euclideanDirac D ((formSign i (B.erase i) * 𝔢 i) • w (B.erase i)) +
      (formSign i (B.erase i) * 𝔢 i) • euclideanDirac D (w (B.erase i)) =
      (-2 : ℤ) • (formSign i (B.erase i) • D i (w (B.erase i))) := by
    intro i _
    rw [mul_smul, mul_smul, euclideanDirac_formSign_smul, ← smul_add, add_comm,
      gen_smul_euclideanDirac_add, smul_comm]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.neg_apply, formDirac, dxWedge, euclideanDirac_sum]
  rw [show ∀ a b : S, -a - b = -(a + b) from fun a b => by abel, ← sum_add_distrib,
    sum_congr rfl key, ← smul_sum, neg_zsmul, neg_neg, formDeriv]

/-- `∂_x ⌟ ∂_x w + ∂_x (∂_x ⌟ w) = −2 δ w`. -/
theorem diracContract_formDirac_add (w : Finset (Fin m) → S) :
    diracContract (formDirac D w) + formDirac D (diracContract w) = (-2 : ℤ) • formDiv D w := by
  funext A
  simp only [Pi.add_apply, Pi.smul_apply, diracContract, formDirac, formDiv]
  rw [euclideanDirac_sum, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul, mul_smul, euclideanDirac_formSign_smul, ← smul_add,
    gen_smul_euclideanDirac_add, smul_comm]

/-- `∂_x ⌟ δ w = −δ (∂_x ⌟ w)`. -/
theorem diracContract_formDiv (w : Finset (Fin m) → S) :
    diracContract (formDiv D w) = -formDiv D (diracContract w) := by
  rw [formDiv_eq_formContractWith, diracContract_eq_formContractWith]
  exact formContractWith_formContractWith _ _ (fun i j _ v => ((D j).map_smul _ v).symm) w

/-- **Lemma 2.4** ([DSS92, IV.2, Lemma 2.4, p. 370]): if `∂_x ⌟ w = 0`, then
`∂_x ⌟ (∂_x ⌟ ∂_x w) = 0`. -/
theorem diracContract_diracContract_formDirac {w : Finset (Fin m) → S}
    (hw : diracContract w = 0) : diracContract (diracContract (formDirac D w)) = 0 := by
  have h := diracContract_formDirac_add D w
  have h0 : formDirac D (0 : Finset (Fin m) → S) = 0 := by
    funext A; simp [formDirac, euclideanDirac_eq_sum]
  rw [hw, h0, add_zero] at h
  rw [h, diracContract_zsmul, diracContract_formDiv, hw]
  have : formDiv D (0 : Finset (Fin m) → S) = 0 := by funext A; simp [formDiv]
  rw [this, neg_zero, smul_zero]

end CliffordAnalysis
