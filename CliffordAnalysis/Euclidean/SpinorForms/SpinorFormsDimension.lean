/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsMonogenic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The dimensions of `ℰ^{k,j}` and `ℰ^{k′}` (Lemma 3.2)

[DSS92, IV.3, Lemma 3.2, pp. 374–375]: for forms at one point with values in a finite-dimensional
real Clifford module `S`,

`dim ℰ^{k,j} = dim ℰ^{j,j} = (C(m, j) − C(m, j − 1)) dim S`, `dim ℰ^{k′} = C(m − 1, k) dim S`,

the first for `1 ≤ j ≤ k`, `k + j ≤ m`, the second for `2k < m`. As in the source, the first comes
from `ℰ^j = ℰ^{j,j} ⊕ dx ∧ ℰ^{j−1}` with `dx ∧ ·` one-to-one on `ℰ^{j−1}`, and from `(dx)^{k−j}`
one-to-one on `ℰ^{j,j}`; the second sums the first over the pieces `k − j` even, an alternating sum
of binomial coefficients, by Pascal's rule.

* `real_smul_eq_algebraMap_smul`, `dxWedge_real_smul`, `diracContract_real_smul`, `dxWedgeLinear`,
  `dxWedgeLinear_pow_apply` — `dx ∧ ·` and `∂_x ⌟ ·` are real-linear.
* `homogeneousFormSubmodule`, `primitiveFormSubmodule`, `formPieceSubmodule`, `primeFormSubmodule` —
  `ℰ^k`, `ℰ^{j,j}`, `ℰ^{k,j} = (dx)^{k−j} ℰ^{j,j}`, `ℰ^{k′} = ⊕_{i ∈ primePieces} ℰ^{k,i}`, as real
  subspaces; `mem_formPieceSubmodule_iff`, `mem_primeFormSubmodule_iff` — they are the
  `IsFormPiece`, `IsPieceSum` of `SpinorFormsPieces.lean`; `primeFormLinear`,
  `primeFormLinear_apply`, `primeFormLinear_injective` — `(p_i)_i ↦ ∑_i (dx)^{k−i} p_i`, one-to-one
  for `k ≤ m`.
* `finrank_homogeneousFormSubmodule` — `dim ℰ^k = C(m, k) dim S`.
* `dxWedge_injective_on`, `finrank_homogeneousFormSubmodule_succ` —
  `dim ℰ^{j+1} = dim ℰ^{j+1,j+1} + dim ℰ^j`, `2(j + 1) ≤ m`.
* `finrank_primitiveFormSubmodule_zero`, `finrank_primitiveFormSubmodule_succ` —
  `dim ℰ^{0,0} = dim S`, `dim ℰ^{j,j} = (C(m, j) − C(m, j − 1)) dim S`.
* `finrank_formPieceSubmodule` — **Lemma 3.2, first statement**: `dim ℰ^{k,j} = dim ℰ^{j,j}`.
* `sum_primePieces_choose` — `∑_{i ≤ k, k − i even} (C(m, i) − C(m, i − 1)) = C(m − 1, k)`.
* `finrank_primeFormSubmodule` — **Lemma 3.2, second statement**: `dim ℰ^{k′} = C(m − 1, k) dim S`.

## Deviations from the source

The source states Lemma 3.2 for `m = 2l + 1`, `1 ≤ k ≤ l`, with `dim ℰ^{k′} = C(m − 1, k)`: the
dimension counted in units of `dim S`. Here the factor `dim S` is explicit, and the statements hold
for every `m` with `k + j ≤ m`, resp. `2k < m`. The real structure of `S` is a separate
`Module ℝ S` compatible with the Clifford action (`IsScalarTower`).

See the reference key in `references.md`.
-/

@[expose] public section

open Finset Module

namespace CliffordAnalysis

variable {m : ℕ} {S : Type*} [AddCommGroup S] [Module (EuclideanCliffordAlgebra m) S]
  [Module ℝ S] [IsScalarTower ℝ (EuclideanCliffordAlgebra m) S]

theorem real_smul_eq_algebraMap_smul (r : ℝ) (w : Finset (Fin m) → S) :
    r • w = (algebraMap ℝ (EuclideanCliffordAlgebra m) r) • w := by
  funext A
  exact (algebraMap_smul (EuclideanCliffordAlgebra m) r (w A)).symm

theorem dxWedge_real_smul (r : ℝ) (w : Finset (Fin m) → S) :
    dxWedge (r • w) = r • dxWedge w := by
  rw [real_smul_eq_algebraMap_smul, dxWedge_algebraMap_smul, ← real_smul_eq_algebraMap_smul]

theorem diracContract_real_smul (r : ℝ) (w : Finset (Fin m) → S) :
    diracContract (r • w) = r • diracContract w := by
  rw [real_smul_eq_algebraMap_smul, diracContract_algebraMap_smul,
    ← real_smul_eq_algebraMap_smul]

variable (m S) in
/-- `dx ∧ ·` as a real-linear map. -/
def dxWedgeLinear : (Finset (Fin m) → S) →ₗ[ℝ] (Finset (Fin m) → S) where
  toFun := dxWedge
  map_add' := dxWedge_add
  map_smul' := dxWedge_real_smul

theorem dxWedgeLinear_pow_apply (n : ℕ) (w : Finset (Fin m) → S) :
    (dxWedgeLinear m S ^ n) w = dxWedge^[n] w := by
  rw [Module.End.pow_apply]
  rfl

variable (m S) in
/-- **`ℰ^k`**, the `k`-forms, as a real subspace. -/
def homogeneousFormSubmodule (k : ℕ) : Submodule ℝ (Finset (Fin m) → S) where
  carrier := {w | IsHomogeneousForm k w}
  add_mem' hw hv := isHomogeneousForm_add hw hv
  zero_mem' _ _ := rfl
  smul_mem' r w hw A hA := by rw [Pi.smul_apply, hw A hA, smul_zero]

variable (m S) in
/-- **`ℰ^{j,j}`**, the primitive `j`-forms, as a real subspace. -/
def primitiveFormSubmodule (j : ℕ) : Submodule ℝ (Finset (Fin m) → S) where
  carrier := {w | IsPrimitiveForm j w}
  add_mem' hw hv := hw.add hv
  zero_mem' := isPrimitiveForm_zero j
  smul_mem' r w hw := ⟨fun A hA => by rw [Pi.smul_apply, hw.1 A hA, smul_zero],
    by rw [diracContract_real_smul, hw.2, smul_zero]⟩

variable (m S) in
/-- **`ℰ^{k,j} = (dx)^{k−j} ℰ^{j,j}`** as a real subspace. -/
def formPieceSubmodule (k j : ℕ) : Submodule ℝ (Finset (Fin m) → S) :=
  LinearMap.range ((dxWedgeLinear m S ^ (k - j)) ∘ₗ (primitiveFormSubmodule m S j).subtype)

theorem mem_formPieceSubmodule_iff {k j : ℕ} (hjk : j ≤ k) {w : Finset (Fin m) → S} :
    w ∈ formPieceSubmodule m S k j ↔ IsFormPiece k j w := by
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨hjk, p, hp, by simp [dxWedgeLinear_pow_apply]⟩
  · rintro ⟨-, p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, by simp [dxWedgeLinear_pow_apply]⟩

variable [FiniteDimensional ℝ S]

omit [Module (EuclideanCliffordAlgebra m) S] [IsScalarTower ℝ (EuclideanCliffordAlgebra m) S] in
/-- **`dim ℰ^k = C(m, k) dim S`**. -/
theorem finrank_homogeneousFormSubmodule (k : ℕ) :
    finrank ℝ (homogeneousFormSubmodule m S k) = m.choose k * finrank ℝ S := by
  classical
  let e : homogeneousFormSubmodule m S k ≃ₗ[ℝ] ({A : Finset (Fin m) // A.card = k} → S) :=
    { toFun := fun w A => w.1 A.1
      invFun := fun g => ⟨fun A => if h : A.card = k then g ⟨A, h⟩ else 0, fun A hA => by
        simp only [hA, ↓reduceDIte]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun w => by
        refine Subtype.ext (funext fun A => ?_)
        by_cases h : A.card = k
        · simp [h]
        · simp only [h, ↓reduceDIte]
          exact (w.2 A h).symm
      right_inv := fun g => by
        funext A
        simp [A.2] }
  rw [e.finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ, Fintype.card_finset_len,
    Fintype.card_fin, smul_eq_mul]

omit [Module ℝ S] [IsScalarTower ℝ (EuclideanCliffordAlgebra m) S] [FiniteDimensional ℝ S] in
/-- `dx ∧ ·` is one-to-one on `j`-forms, `2(j + 1) ≤ m`. -/
theorem dxWedge_injective_on {j : ℕ} (hj : 2 * (j + 1) ≤ m) {t : Finset (Fin m) → S}
    (ht : IsHomogeneousForm j t) (h : dxWedge t = 0) : t = 0 :=
  (eq_zero_of_primitive_add_dxWedge (p := 0) (fun _ _ => rfl) hj diracContract_zero ht
    (by rw [h, add_zero])).2

/-- **`dim ℰ^{j+1} = dim ℰ^{j+1,j+1} + dim ℰ^j`**, `2(j + 1) ≤ m`: the splitting
`ℰ^{j+1} = ℰ^{j+1,j+1} ⊕ dx ∧ ℰ^j` with `dx ∧ ·` one-to-one on `ℰ^j`. -/
theorem finrank_homogeneousFormSubmodule_succ {j : ℕ} (hj : 2 * (j + 1) ≤ m) :
    finrank ℝ (homogeneousFormSubmodule m S (j + 1)) =
      finrank ℝ (primitiveFormSubmodule m S (j + 1)) +
        finrank ℝ (homogeneousFormSubmodule m S j) := by
  set Q := LinearMap.range (dxWedgeLinear m S ∘ₗ (homogeneousFormSubmodule m S j).subtype) with hQ
  have hinj : Function.Injective
      (dxWedgeLinear m S ∘ₗ (homogeneousFormSubmodule m S j).subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro t ht
    exact Subtype.ext (dxWedge_injective_on hj t.2 ht)
  have hQr : finrank ℝ Q = finrank ℝ (homogeneousFormSubmodule m S j) :=
    LinearMap.finrank_range_of_inj hinj
  have hsup : primitiveFormSubmodule m S (j + 1) ⊔ Q = homogeneousFormSubmodule m S (j + 1) := by
    apply le_antisymm
    · refine sup_le (fun w hw => hw.1) ?_
      rintro _ ⟨t, rfl⟩
      exact isHomogeneousForm_dxWedge t.2
    · intro w hw
      obtain ⟨p, t, hp, hpp, ht, rfl⟩ := exists_primitive_add_dxWedge hw hj
      exact Submodule.add_mem_sup ⟨hp, hpp⟩ ⟨⟨t, (by simpa using ht : IsHomogeneousForm j t)⟩, rfl⟩
  have hinf : primitiveFormSubmodule m S (j + 1) ⊓ Q = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro w ⟨hw, ⟨t, rfl⟩⟩
    have ht : IsHomogeneousForm j (-(t : Finset (Fin m) → S)) := fun A hA => by
      rw [Pi.neg_apply, t.2 A hA, neg_zero]
    have h0 : dxWedge (t : Finset (Fin m) → S) + dxWedge (-(t : Finset (Fin m) → S)) = 0 := by
      rw [← dxWedge_add, add_neg_cancel, dxWedge_zero]
    exact (eq_zero_of_primitive_add_dxWedge hw.1 hj hw.2 ht h0).1
  have h := Submodule.finrank_sup_add_finrank_inf_eq (primitiveFormSubmodule m S (j + 1)) Q
  rwa [hsup, hinf, finrank_bot, add_zero, hQr] at h

theorem finrank_primitiveFormSubmodule_zero :
    finrank ℝ (primitiveFormSubmodule m S 0) = finrank ℝ S := by
  have h : primitiveFormSubmodule m S 0 = homogeneousFormSubmodule m S 0 := by
    ext w
    exact ⟨fun hw => hw.1, fun hw => ⟨hw, diracContract_of_isHomogeneousForm_zero hw⟩⟩
  rw [h, finrank_homogeneousFormSubmodule, Nat.choose_zero_right, one_mul]

/-- **`dim ℰ^{j,j} = (C(m, j) − C(m, j − 1)) dim S`**, `1 ≤ j`, `2j ≤ m`. -/
theorem finrank_primitiveFormSubmodule_succ {j : ℕ} (hj : 2 * (j + 1) ≤ m) :
    finrank ℝ (primitiveFormSubmodule m S (j + 1)) =
      (m.choose (j + 1) - m.choose j) * finrank ℝ S := by
  have h := finrank_homogeneousFormSubmodule_succ (S := S) hj
  rw [finrank_homogeneousFormSubmodule, finrank_homogeneousFormSubmodule] at h
  rw [Nat.sub_mul]
  omega

omit [FiniteDimensional ℝ S] in
/-- **Lemma 3.2, first statement** ([DSS92, IV.3, Lemma 3.2, p. 374]): `dim ℰ^{k,j} = dim ℰ^{j,j}`
for `j ≤ k`, `k + j ≤ m`. -/
theorem finrank_formPieceSubmodule {k j : ℕ} (hjk : j ≤ k) (hkj : k + j ≤ m) :
    finrank ℝ (formPieceSubmodule m S k j) = finrank ℝ (primitiveFormSubmodule m S j) := by
  refine LinearMap.finrank_range_of_inj ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker, LinearMap.comp_apply, dxWedgeLinear_pow_apply] at hp
  exact Subtype.ext (eq_zero_of_diracContract_eq_zero p.2.1 p.2.2 (k - j) (by omega) hp)

/-! ### `dim ℰ^{k′}` -/

/-- The alternating binomial sum of Lemma 3.2: with `c_0 = 1` and
`c_i = C(n + 1, i) − C(n + 1, i − 1)`,
`∑_{i ≤ k, k − i even} c_i = C(n, k)`. -/
theorem sum_primePieces_choose (n : ℕ) :
    ∀ k : ℕ, ∑ i ∈ (range (k + 1)).filter (fun i => Even (k - i)),
      (if i = 0 then (1 : ℤ) else ((n + 1).choose i : ℤ) - ((n + 1).choose (i - 1) : ℤ)) =
        n.choose k
  | 0 => by
    rw [show (range (0 + 1)).filter (fun i => Even (0 - i)) = {0} by decide]
    simp
  | 1 => by
    rw [show (range (1 + 1)).filter (fun i => Even (1 - i)) = {1} by decide]
    simp
  | k + 2 => by
    have hset : (range (k + 2 + 1)).filter (fun i => Even (k + 2 - i)) =
        insert (k + 2) ((range (k + 1)).filter (fun i => Even (k - i))) := by
      ext i
      simp only [mem_filter, mem_range, mem_insert, Nat.even_iff]
      omega
    rw [hset, sum_insert (by simp), sum_primePieces_choose n k]
    simp only [show k + 2 ≠ 0 by omega, ↓reduceIte, show k + 2 - 1 = k + 1 by omega]
    rw [Nat.choose_succ_succ n (k + 1), Nat.choose_succ_succ n k]
    push_cast
    ring

/-- `ℰ^{k′} = ⊕_{i ∈ primePieces} ℰ^{k,i}` as the image of the family of primitive forms
`(p_i)_i ↦ ∑_i (dx)^{k−i} p_i`. -/
def primeFormLinear (b : Bool) (k : ℕ) :
    ((i : ↥(primePieces m b k)) → primitiveFormSubmodule m S i) →ₗ[ℝ] (Finset (Fin m) → S) :=
  ∑ i : ↥(primePieces m b k), (dxWedgeLinear m S ^ (k - i)) ∘ₗ
    (primitiveFormSubmodule m S i).subtype ∘ₗ LinearMap.proj i

variable (m S) in
/-- **`ℰ^{k′}`** as a real subspace. -/
def primeFormSubmodule (b : Bool) (k : ℕ) : Submodule ℝ (Finset (Fin m) → S) :=
  LinearMap.range (primeFormLinear b k)

omit [FiniteDimensional ℝ S] in
theorem primeFormLinear_apply (b : Bool) (k : ℕ)
    (p : (i : ↥(primePieces m b k)) → primitiveFormSubmodule m S i) :
    primeFormLinear b k p = ∑ i ∈ primePieces m b k, dxWedge^[k - i]
      (if h : i ∈ primePieces m b k then (p ⟨i, h⟩ : Finset (Fin m) → S) else 0) := by
  rw [primeFormLinear, LinearMap.sum_apply, ← sum_coe_sort (primePieces m b k)]
  refine sum_congr rfl fun i _ => ?_
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Submodule.coe_subtype,
    dxWedgeLinear_pow_apply, i.2, ↓reduceDIte]

omit [FiniteDimensional ℝ S] in
theorem mem_primeFormSubmodule_iff (b : Bool) (k : ℕ) {w : Finset (Fin m) → S} :
    w ∈ primeFormSubmodule m S b k ↔ IsPieceSum k (primePieces m b k) w := by
  have hle : ∀ i ∈ primePieces m b k, i ≤ k := fun i hi => by
    have := mem_range.1 (primePieces_subset b k hi); omega
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨fun i => if h : i ∈ primePieces m b k then (p ⟨i, h⟩ : Finset (Fin m) → S) else 0,
      fun i hi => ⟨hle i hi, by simp only [hi, ↓reduceDIte]; exact (p ⟨i, hi⟩).2⟩, ?_⟩
    exact primeFormLinear_apply b k p
  · rintro ⟨q, hq, rfl⟩
    refine ⟨fun i => ⟨q i, (hq i i.2).2⟩, ?_⟩
    rw [primeFormLinear_apply]
    exact sum_congr rfl fun i hi => by simp only [hi, ↓reduceDIte]

omit [FiniteDimensional ℝ S] in
theorem primeFormLinear_injective (b : Bool) {k : ℕ} (hkm : k ≤ m) :
    Function.Injective (primeFormLinear (m := m) (S := S) b k) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  rw [LinearMap.mem_ker, primeFormLinear_apply] at hp
  have h0 := pieceSum_eq_zero hkm (L := primePieces m b k)
    (fun l hl => by have := mem_range.1 (primePieces_subset b k hl); omega)
    (q := fun i => if h : i ∈ primePieces m b k then (p ⟨i, h⟩ : Finset (Fin m) → S) else 0)
    (fun l hl => by simp only [hl, ↓reduceDIte]; exact (p ⟨l, hl⟩).2) hp
  funext i
  exact Subtype.ext (by simpa [i.2] using h0 i i.2)

/-- **Lemma 3.2, second statement** ([DSS92, IV.3, Lemma 3.2, p. 374]): for `2k < m`,
`dim ℰ^{k′} = C(m − 1, k) dim S`. -/
theorem finrank_primeFormSubmodule (b : Bool) {k : ℕ} (hk : 2 * k < m) :
    finrank ℝ (primeFormSubmodule m S b k) = (m - 1).choose k * finrank ℝ S := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [primeFormSubmodule, LinearMap.finrank_range_of_inj
    (primeFormLinear_injective (m := n + 1) (S := S) b (by omega)),
    Module.finrank_pi_fintype,
    sum_coe_sort (primePieces (n + 1) b k)
      (fun i => finrank ℝ (primitiveFormSubmodule (n + 1) S i))]
  have hset : primePieces (n + 1) b k = (range (k + 1)).filter (fun i => Even (k - i)) := by
    simp only [primePieces, hk, true_or, ↓reduceIte]
  rw [hset]
  have hterm : ∀ i ∈ (range (k + 1)).filter (fun i => Even (k - i)),
      (finrank ℝ (primitiveFormSubmodule (n + 1) S i) : ℤ) =
        (if i = 0 then (1 : ℤ) else ((n + 1).choose i : ℤ) - ((n + 1).choose (i - 1) : ℤ)) *
          finrank ℝ S := by
    intro i hi
    have hik := mem_range.1 (mem_filter.1 hi).1
    rcases i with _ | j
    · simp [finrank_primitiveFormSubmodule_zero]
    · have h := finrank_homogeneousFormSubmodule_succ (m := n + 1) (S := S) (j := j) (by omega)
      rw [finrank_homogeneousFormSubmodule, finrank_homogeneousFormSubmodule] at h
      simp only [show j + 1 ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
      have h' : ((n + 1).choose (j + 1) : ℤ) * finrank ℝ S =
          finrank ℝ (primitiveFormSubmodule (n + 1) S (j + 1)) +
            ((n + 1).choose j : ℤ) * finrank ℝ S := by exact_mod_cast h
      linear_combination -h'
  have hZ : ((∑ i ∈ (range (k + 1)).filter (fun i => Even (k - i)),
      finrank ℝ (primitiveFormSubmodule (n + 1) S i) : ℕ) : ℤ) =
        (n.choose k : ℤ) * finrank ℝ S := by
    push_cast
    rw [sum_congr rfl hterm, ← sum_mul, sum_primePieces_choose n k]
  rw [Nat.add_sub_cancel]
  exact_mod_cast hZ

end CliffordAnalysis
