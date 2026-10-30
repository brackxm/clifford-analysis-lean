/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Grade
public import CliffordAnalysis.Euclidean.Quaternion
public import CliffordAnalysis.Polynomial.FischerScalarPart
public import CliffordAnalysis.Polynomial.SpinAction
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# `Spin(3) ≅ Sp(1)`, and `Spin(3) = {w v : w, v ∈ S²}`

[DSS92, 0.4.3.4, pp. 29–30]. In `Cl_{0,3}` the product of two vectors is
`w v = −⟨w, v⟩ + ∑_{i<j} (wᵢvⱼ − wⱼvᵢ) eᵢeⱼ` (`ι_mul_ι_three`). Conversely an even
`x = a + b e₁e₂ + c e₁e₃ + d e₂e₃` with `x̄ x = a² + b² + c² + d² = 1` is such a product of two unit
vectors (`exists_eq_ι_mul_ι_three`, Proposition 1, p. 29): with `β = (d, −c, b)`, choose a unit
`w ⊥ β` and put `v = −a w − w × β`, so that `⟨w, v⟩ = −a` and `w × v = β`. A product of two unit
vectors lies in `Spin(n)` for every `n` (`ι_mul_ι_mem_spinGroup`, `Polynomial/SpinAction.lean`), so
`Spin(3)` is the unit sphere of `Cl⁺_{0,3}` and consists of the products `w v`
(`mem_spinGroup_three_iff`, Theorems 1–2, p. 30).

Under `Cl⁺_{0,3} ≅ ℍ` (`evenQuaternionEquiv`), `e₁e₂ ↦ i`, `e₁e₃ ↦ j`, `e₂e₃ ↦ k`
(`evenQuaternionEquiv_apply_three`), so the conjugation of `Cl_{0,3}` goes to that of `ℍ`
(`evenQuaternionEquiv_star`) and `Spin(3)` goes onto the unit quaternions `Sp(1)`
(`spinThreeEquiv`).
-/

@[expose] public section

noncomputable section

open CliffordAlgebra
open Matrix
open scoped symmDiff

namespace CliffordAnalysis

local notation "𝔢" i:max => ι (euclideanQuadraticForm 3) (standardBasisVector (n := 3) i)


/-- Distinct generators anticommute: `eⱼ eᵢ = −eᵢ eⱼ`. -/
theorem gen_mul_gen_of_ne_three {i j : Fin 3} (hij : i ≠ j) : (𝔢 j) * (𝔢 i) = -((𝔢 i) * (𝔢 j)) := by
  have h := gen_mul_euclideanCliffordMonomial_eq (n := 3) j {i}
  rw [Finset.erase_eq_of_notMem (by simpa using hij.symm), Finset.card_singleton, pow_one,
    neg_one_smul,
    euclideanCliffordMonomial_singleton] at h
  exact h

/-- `w = w₁ e₁ + w₂ e₂ + w₃ e₃`. -/
theorem ι_eq_sum_three (w : Fin 3 → ℝ) :
    ι (euclideanQuadraticForm 3) w = w 0 • 𝔢 0 + w 1 • 𝔢 1 + w 2 • 𝔢 2 := by
  have hw : w = w 0 • standardBasisVector 0 + w 1 • standardBasisVector 1 +
      w 2 • standardBasisVector 2 := by
    funext k; fin_cases k <;> simp [standardBasisVector]
  conv_lhs => rw [hw]
  simp only [map_add, map_smul]

/-- **The product of two vectors** [DSS92, 0.4.3.4, p. 29]:
`w v = −⟨w, v⟩ + ∑_{i<j} (wᵢvⱼ − wⱼvᵢ) eᵢeⱼ`. -/
theorem ι_mul_ι_three (w v : Fin 3 → ℝ) :
    ι (euclideanQuadraticForm 3) w * ι (euclideanQuadraticForm 3) v =
      algebraMap ℝ _ (-(w ⬝ᵥ v)) + (w 0 * v 1 - w 1 * v 0) • ((𝔢 0) * (𝔢 1)) +
        (w 0 * v 2 - w 2 * v 0) • ((𝔢 0) * (𝔢 2)) + (w 1 * v 2 - w 2 * v 1) • ((𝔢 1) * (𝔢 2)) := by
  have h00 := gen_mul_gen_self (n := 3) 0
  have h11 := gen_mul_gen_self (n := 3) 1
  have h22 := gen_mul_gen_self (n := 3) 2
  have h10 := gen_mul_gen_of_ne_three (i := 0) (j := 1) (by decide)
  have h20 := gen_mul_gen_of_ne_three (i := 0) (j := 2) (by decide)
  have h21 := gen_mul_gen_of_ne_three (i := 1) (j := 2) (by decide)
  rw [ι_eq_sum_three w, ι_eq_sum_three v]
  simp only [add_mul, mul_add, smul_mul_smul_comm, h00, h11, h22, h10, h20, h21,
    Algebra.algebraMap_eq_smul_one, dotProduct, Fin.sum_univ_three]
  module

/-- The eight subsets of `{0, 1, 2}`. -/
theorem univ_finset_fin_three : (Finset.univ : Finset (Finset (Fin 3))) =
    {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} := by decide

/-- `eᵢ eⱼ = e_{ij}` for `i < j`. -/
theorem gen_mul_gen_eq_euclideanCliffordBasis_three {i j : Fin 3} (hij : i < j) :
    (𝔢 i) * (𝔢 j) = euclideanCliffordBasis 3 {i, j} := by
  rw [euclideanCliffordBasis_eq_monomial, ← euclideanCliffordMonomial_singleton,
    ← euclideanCliffordMonomial_singleton, euclideanCliffordMonomial_mul]
  have hs : ({i} : Finset (Fin 3)) ∆ {j} = {i, j} := by
    ext k; simp [Finset.mem_symmDiff]; omega
  have hsign : euclideanMonomialSign ({i} : Finset (Fin 3)) {j} = 1 := by
    simp [euclideanMonomialSign, Finset.filter_singleton, not_lt.mpr hij.le, hij.ne]
  rw [hs, hsign, one_smul]

/-- An even element of `Cl_{0,3}` is `a + b e₁e₂ + c e₁e₃ + d e₂e₃`. -/
theorem eq_of_mem_evenOdd_zero_three {x : EuclideanCliffordAlgebra 3}
    (hx : x ∈ evenOdd (euclideanQuadraticForm 3) 0) :
    x = algebraMap ℝ _ ((euclideanCliffordBasis 3).repr x ∅) +
      (euclideanCliffordBasis 3).repr x {0, 1} • ((𝔢 0) * (𝔢 1)) +
      (euclideanCliffordBasis 3).repr x {0, 2} • ((𝔢 0) * (𝔢 2)) +
      (euclideanCliffordBasis 3).repr x {1, 2} • ((𝔢 1) * (𝔢 2)) := by
  have hodd : ∀ s : Finset (Fin 3), (s.card : ZMod 2) ≠ 0 →
      (euclideanCliffordBasis 3).repr x s = 0 := fun s hs => by
    by_contra h
    exact hs ((mem_evenOdd_iff x 0).mp hx s h)
  conv_lhs => rw [← (euclideanCliffordBasis 3).sum_repr x]
  rw [univ_finset_fin_three]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hodd {0} (by decide), hodd {1} (by decide), hodd {2} (by decide), hodd {0, 1, 2} (by decide),
    gen_mul_gen_eq_euclideanCliffordBasis_three (by decide : (0 : Fin 3) < 1),
    gen_mul_gen_eq_euclideanCliffordBasis_three (by decide : (0 : Fin 3) < 2),
    gen_mul_gen_eq_euclideanCliffordBasis_three (by decide : (1 : Fin 3) < 2),
    euclideanCliffordBasis_empty,
    Algebra.algebraMap_eq_smul_one]
  simp only [zero_smul, add_zero]
  abel

/-- An even `x` with `x̄ x = 1` has `a² + b² + c² + d² = 1`. -/
theorem repr_sq_sum_eq_one_three {x : EuclideanCliffordAlgebra 3}
    (hx : x ∈ evenOdd (euclideanQuadraticForm 3) 0) (hn : star x * x = 1) :
    (euclideanCliffordBasis 3).repr x ∅ ^ 2 + (euclideanCliffordBasis 3).repr x {0, 1} ^ 2 +
      (euclideanCliffordBasis 3).repr x {0, 2} ^ 2 + (euclideanCliffordBasis 3).repr x {1, 2} ^ 2 =
        1 := by
  have hodd : ∀ s : Finset (Fin 3), (s.card : ZMod 2) ≠ 0 →
      (euclideanCliffordBasis 3).repr x s = 0 := fun s hs => by
    by_contra h
    exact hs ((mem_evenOdd_iff x 0).mp hx s h)
  have h := cliffordScalarCoord_cliffordConj_mul_self x
  rw [cliffordConj_apply, ← CliffordAlgebra.star_def, hn, univ_finset_fin_three,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hodd {0} (by decide), hodd {1} (by decide), hodd {2} (by decide), hodd {0, 1, 2} (by decide)]
    at h
  rw [cliffordScalarCoord, ← euclideanCliffordBasis_empty, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same] at h
  linarith

/-- **[DSS92, 0.4.3.4, Proposition 1, p. 29]**: an even `x ∈ Cl_{0,3}` with `x̄ x = 1` is a product
of two unit vectors. -/
theorem exists_eq_ι_mul_ι_three {x : EuclideanCliffordAlgebra 3}
    (hx : x ∈ evenOdd (euclideanQuadraticForm 3) 0) (hn : star x * x = 1) :
    ∃ w v : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ v ⬝ᵥ v = 1 ∧
      x = ι (euclideanQuadraticForm 3) w * ι (euclideanQuadraticForm 3) v := by
  obtain ⟨c, hc⟩ : ∃ c, c = (euclideanCliffordBasis 3).repr x := ⟨_, rfl⟩
  have hnorm := repr_sq_sum_eq_one_three hx hn
  rw [← hc] at hnorm
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℝ, b = ![c {1, 2}, -c {0, 2}, c {0, 1}] := ⟨_, rfl⟩
  obtain ⟨u, hu, hub, huu⟩ : ∃ u : Fin 3 → ℝ, u = u ∧ u ⬝ᵥ b = 0 ∧ 0 < u ⬝ᵥ u := by
    by_cases h : b 1 = 0 ∧ b 2 = 0
    · refine ⟨![0, 1, 0], rfl, ?_, by simp [dotProduct, Fin.sum_univ_three]⟩
      simp [dotProduct, Fin.sum_univ_three, h.1]
    · refine ⟨![0, b 2, -b 1], rfl, by simp [dotProduct, Fin.sum_univ_three]; ring, ?_⟩
      simp only [dotProduct, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, zero_add]
      rcases not_and_or.mp h with h1 | h2
      · have := sq_nonneg (b 2); have := mul_self_pos.mpr h1; nlinarith
      · have := sq_nonneg (b 1); have := mul_self_pos.mpr h2; nlinarith
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = (Real.sqrt (u ⬝ᵥ u))⁻¹ • u := ⟨_, rfl⟩
  have hsq : Real.sqrt (u ⬝ᵥ u) ^ 2 = u ⬝ᵥ u := Real.sq_sqrt huu.le
  have hs0 : Real.sqrt (u ⬝ᵥ u) ≠ 0 := (Real.sqrt_pos.mpr huu).ne'
  have hww : w ⬝ᵥ w = 1 := by
    rw [hw, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      ← sq, hsq, inv_mul_cancel₀ huu.ne']
  have hwb : w ⬝ᵥ b = 0 := by rw [hw, smul_dotProduct, hub, smul_zero]
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, v = -(c ∅) • w - w ⨯₃ b := ⟨_, rfl⟩
  have hcross : w ⨯₃ v = b := by
    rw [hv, LinearMap.map_sub, LinearMap.map_smul, cross_self, smul_zero, zero_sub,
      cross_cross_eq_smul_sub_smul', hwb, hww, zero_smul, one_smul, zero_sub, neg_neg]
  have hdot : w ⬝ᵥ v = -c ∅ := by
    rw [hv, dotProduct_sub, dotProduct_smul, hww, dot_self_cross, smul_eq_mul, mul_one, sub_zero]
  have hvv : v ⬝ᵥ v = 1 := by
    have hcc := cross_dot_cross w b w b
    rw [hww, hwb] at hcc
    rw [hv]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, hww,
      dot_self_cross, dotProduct_comm (w ⨯₃ b) w, hcc, smul_eq_mul]
    rw [hb] at *
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [hnorm]
  refine ⟨w, v, hww, hvv, ?_⟩
  have h0 := congrFun hcross 0
  have h1 := congrFun hcross 1
  have h2 := congrFun hcross 2
  simp only [cross_apply, hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  rw [ι_mul_ι_three, hdot, neg_neg, eq_of_mem_evenOdd_zero_three hx, ← hc]
  rw [show w 0 * v 1 - w 1 * v 0 = c {0, 1} by linarith,
    show w 0 * v 2 - w 2 * v 0 = c {0, 2} by linarith,
    show w 1 * v 2 - w 2 * v 1 = c {1, 2} by linarith]

/-- **`Spin(3)` is the unit sphere of `Cl⁺_{0,3}`, and every element is a product of two unit
vectors** [DSS92, 0.4.3.4, Theorems 1–2, p. 30]. -/
theorem mem_spinGroup_three_iff (x : EuclideanCliffordAlgebra 3) :
    (x ∈ spinGroup (euclideanQuadraticForm 3) ↔
      x ∈ evenOdd (euclideanQuadraticForm 3) 0 ∧ star x * x = 1) ∧
    (x ∈ spinGroup (euclideanQuadraticForm 3) ↔ ∃ w v : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ v ⬝ᵥ v = 1 ∧
      x = ι (euclideanQuadraticForm 3) w * ι (euclideanQuadraticForm 3) v) := by
  have hev : ∀ y, y ∈ CliffordAlgebra.even (euclideanQuadraticForm 3) ↔
      y ∈ evenOdd (euclideanQuadraticForm 3) 0 := fun y => by
    rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe]
  have h1 : x ∈ spinGroup (euclideanQuadraticForm 3) →
      x ∈ evenOdd (euclideanQuadraticForm 3) 0 ∧ star x * x = 1 := fun h =>
    ⟨(hev x).mp (spinGroup.mem_even h), spinGroup.star_mul_self_of_mem h⟩
  have h2 : (∃ w v : Fin 3 → ℝ, w ⬝ᵥ w = 1 ∧ v ⬝ᵥ v = 1 ∧
      x = ι (euclideanQuadraticForm 3) w * ι (euclideanQuadraticForm 3) v) →
      x ∈ spinGroup (euclideanQuadraticForm 3) := by
    rintro ⟨w, v, hw, hv, rfl⟩
    exact ι_mul_ι_mem_spinGroup (by simpa [dotProduct, sq] using hw)
      (by simpa [dotProduct, sq] using hv)
  exact ⟨⟨h1, fun ⟨he, hn⟩ => h2 (exists_eq_ι_mul_ι_three he hn)⟩,
    ⟨fun h => exists_eq_ι_mul_ι_three (h1 h).1 (h1 h).2, h2⟩⟩

/-- The even subalgebra is the degree-`0` part. -/
theorem mem_even_iff_mem_evenOdd_zero_three (y : EuclideanCliffordAlgebra 3) :
    y ∈ CliffordAlgebra.even (euclideanQuadraticForm 3) ↔
      y ∈ evenOdd (euclideanQuadraticForm 3) 0 := by
  rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe]

/-- `eᵢ eⱼ` as an element of `Cl⁺_{0,3}`. -/
def evenGenThree (i j : Fin 3) : CliffordAlgebra.even (euclideanQuadraticForm 3) :=
  ⟨(𝔢 i) * (𝔢 j), (mem_even_iff_mem_evenOdd_zero_three _).mpr (ι_mul_ι_mem_evenOdd_zero _ _ _)⟩

/-- `e₁ eⱼ₊₁` is the image of `eⱼ` under `Cl_{0,2} ≅ Cl⁺_{0,3}`. -/
theorem evenGenThree_zero (j : Fin 2) :
    evenGenThree 0 j.succ =
      euclideanEvenEquiv 2 (ι (euclideanQuadraticForm 2) (standardBasisVector j)) := by
  apply Subtype.ext
  rw [euclideanEvenEquiv_ι]
  have h0 : (Fin.cons 1 0 : Fin 3 → ℝ) = standardBasisVector 0 := by
    funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp [standardBasisVector]
  have h1 : (Fin.cons 0 (standardBasisVector j) : Fin 3 → ℝ) = standardBasisVector j.succ := by
    funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp [standardBasisVector, Pi.single_apply]
  rw [h0, h1]
  rfl

/-- `e₁ e₂ ↦ i`. -/
theorem evenQuaternionEquiv_evenGenThree_zero_one :
    evenQuaternionEquiv (evenGenThree 0 1) = ⟨0, 1, 0, 0⟩ := by
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, evenGenThree_zero, evenQuaternionEquiv,
    AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, cliffordQuaternionEquiv_ι]
  simp [standardBasisVector]

/-- `e₁ e₃ ↦ j`. -/
theorem evenQuaternionEquiv_evenGenThree_zero_two :
    evenQuaternionEquiv (evenGenThree 0 2) = ⟨0, 0, 1, 0⟩ := by
  rw [show (2 : Fin 3) = (1 : Fin 2).succ from rfl, evenGenThree_zero, evenQuaternionEquiv,
    AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, cliffordQuaternionEquiv_ι]
  simp [standardBasisVector]

/-- `e₂ e₃ = (e₁ e₂)(e₁ e₃)`. -/
theorem evenGenThree_one_two : evenGenThree 1 2 = evenGenThree 0 1 * evenGenThree 0 2 := by
  apply Subtype.ext
  show (𝔢 1) * (𝔢 2) = (𝔢 0) * (𝔢 1) * ((𝔢 0) * (𝔢 2))
  have h00 := gen_mul_gen_self (n := 3) 0
  have h10 := gen_mul_gen_of_ne_three (i := 0) (j := 1) (by decide)
  rw [mul_assoc, ← mul_assoc (𝔢 1), h10, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, h00]
  simp

/-- `e₂ e₃ ↦ k`. -/
theorem evenQuaternionEquiv_evenGenThree_one_two :
    evenQuaternionEquiv (evenGenThree 1 2) = ⟨0, 0, 0, 1⟩ := by
  rw [evenGenThree_one_two, map_mul, evenQuaternionEquiv_evenGenThree_zero_one,
    evenQuaternionEquiv_evenGenThree_zero_two]
  ext <;> simp

/-- An element of `Cl⁺_{0,3}` is `a + b e₁e₂ + c e₁e₃ + d e₂e₃`. -/
theorem even_eq_three (x : CliffordAlgebra.even (euclideanQuadraticForm 3)) :
    x = algebraMap ℝ _ ((euclideanCliffordBasis 3).repr x ∅) +
      (euclideanCliffordBasis 3).repr x {0, 1} • evenGenThree 0 1 +
      (euclideanCliffordBasis 3).repr x {0, 2} • evenGenThree 0 2 +
      (euclideanCliffordBasis 3).repr x {1, 2} • evenGenThree 1 2 := by
  apply Subtype.ext
  exact eq_of_mem_evenOdd_zero_three ((mem_even_iff_mem_evenOdd_zero_three _).mp x.2)

/-- `Cl⁺_{0,3} ≅ ℍ` sends `a + b e₁e₂ + c e₁e₃ + d e₂e₃` to `a + b i + c j + d k`. -/
theorem evenQuaternionEquiv_apply_three (x : CliffordAlgebra.even (euclideanQuadraticForm 3)) :
    evenQuaternionEquiv x = ⟨(euclideanCliffordBasis 3).repr x ∅,
      (euclideanCliffordBasis 3).repr x {0, 1}, (euclideanCliffordBasis 3).repr x {0, 2},
      (euclideanCliffordBasis 3).repr x {1, 2}⟩ := by
  conv_lhs => rw [even_eq_three x]
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, AlgEquiv.commutes,
    evenQuaternionEquiv_evenGenThree_zero_one, evenQuaternionEquiv_evenGenThree_zero_two,
    evenQuaternionEquiv_evenGenThree_one_two]
  ext <;> simp

/-- **`Cl⁺_{0,3} ≅ ℍ` intertwines the conjugations**: `x̄ ↦ q̄`. -/
theorem evenQuaternionEquiv_star {x : EuclideanCliffordAlgebra 3}
    (hx : x ∈ CliffordAlgebra.even (euclideanQuadraticForm 3))
    (hs : star x ∈ CliffordAlgebra.even (euclideanQuadraticForm 3)) :
    evenQuaternionEquiv ⟨star x, hs⟩ = star (evenQuaternionEquiv ⟨x, hx⟩) := by
  have h10 := gen_mul_gen_of_ne_three (i := 0) (j := 1) (by decide)
  have h20 := gen_mul_gen_of_ne_three (i := 0) (j := 2) (by decide)
  have h21 := gen_mul_gen_of_ne_three (i := 1) (j := 2) (by decide)
  have hd := eq_of_mem_evenOdd_zero_three ((mem_even_iff_mem_evenOdd_zero_three _).mp hx)
  have he : (⟨star x, hs⟩ : CliffordAlgebra.even (euclideanQuadraticForm 3)) =
      algebraMap ℝ _ ((euclideanCliffordBasis 3).repr x ∅) -
      (euclideanCliffordBasis 3).repr x {0, 1} • evenGenThree 0 1 -
      (euclideanCliffordBasis 3).repr x {0, 2} • evenGenThree 0 2 -
      (euclideanCliffordBasis 3).repr x {1, 2} • evenGenThree 1 2 := by
    apply Subtype.ext
    show star x = _
    conv_lhs => rw [hd]
    simp only [star_add, CliffordAlgebra.star_smul, star_mul, CliffordAlgebra.star_ι,
      neg_mul_neg, star_algebraMap]
    rw [h10, h20, h21]
    simp [evenGenThree, sub_eq_add_neg]
  rw [he, map_sub, map_sub, map_sub, map_smul, map_smul, map_smul, AlgEquiv.commutes,
    evenQuaternionEquiv_evenGenThree_zero_one, evenQuaternionEquiv_evenGenThree_zero_two,
    evenQuaternionEquiv_evenGenThree_one_two, evenQuaternionEquiv_apply_three]
  ext <;> simp

/-- `Cl⁺_{0,3}` is closed under conjugation. -/
theorem star_mem_even_three {x : EuclideanCliffordAlgebra 3}
    (hx : x ∈ CliffordAlgebra.even (euclideanQuadraticForm 3)) :
    star x ∈ CliffordAlgebra.even (euclideanQuadraticForm 3) := by
  rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_eq_of_mem_even hx,
    mem_even_iff_mem_evenOdd_zero_three,
    reverse_mem_evenOdd_iff, ← mem_even_iff_mem_evenOdd_zero_three]
  exact hx

/-- `Spin(3)` is the unit sphere of `Cl⁺_{0,3}`. -/
theorem mem_spinGroup_three_iff_even (x : EuclideanCliffordAlgebra 3) :
    x ∈ spinGroup (euclideanQuadraticForm 3) ↔
      x ∈ CliffordAlgebra.even (euclideanQuadraticForm 3) ∧ star x * x = 1 := by
  rw [mem_even_iff_mem_evenOdd_zero_three]; exact (mem_spinGroup_three_iff x).1

/-- **`Spin(3) ≅ Sp(1)`** [DSS92, 0.4.3.4, p. 30]: `Cl⁺_{0,3} ≅ ℍ` restricts to an isomorphism of
`Spin(3)` onto the unit quaternions. -/
def spinThreeEquiv : spinGroup (euclideanQuadraticForm 3) ≃* unitary (Quaternion ℝ) where
  toFun s := ⟨evenQuaternionEquiv ⟨s, spinGroup.mem_even s.2⟩, by
    have hs := star_mem_even_three (spinGroup.mem_even s.2)
    have h1 : star (evenQuaternionEquiv ⟨s, spinGroup.mem_even s.2⟩) *
        evenQuaternionEquiv ⟨s, spinGroup.mem_even s.2⟩ = 1 := by
      rw [← evenQuaternionEquiv_star _ hs, ← map_mul, ← map_one evenQuaternionEquiv]
      congr 1
      exact Subtype.ext (spinGroup.star_mul_self_of_mem s.2)
    have h2 : evenQuaternionEquiv ⟨s, spinGroup.mem_even s.2⟩ *
        star (evenQuaternionEquiv ⟨s, spinGroup.mem_even s.2⟩) = 1 := by
      rw [← evenQuaternionEquiv_star _ hs, ← map_mul, ← map_one evenQuaternionEquiv]
      congr 1
      exact Subtype.ext (spinGroup.mul_star_self_of_mem s.2)
    exact Unitary.mem_iff.mpr ⟨h1, h2⟩⟩
  invFun q := ⟨evenQuaternionEquiv.symm q, by
    obtain ⟨y, hy⟩ : ∃ y, y = evenQuaternionEquiv.symm q := ⟨_, rfl⟩
    rw [← hy]
    refine (mem_spinGroup_three_iff_even _).mpr ⟨y.2, ?_⟩
    have hs := star_mem_even_three y.2
    have h := evenQuaternionEquiv_star y.2 hs
    have hq : evenQuaternionEquiv y = q := by rw [hy, AlgEquiv.apply_symm_apply]
    have : (⟨star (y : EuclideanCliffordAlgebra 3), hs⟩ :
        CliffordAlgebra.even (euclideanQuadraticForm 3)) * y = 1 := by
      apply evenQuaternionEquiv.injective
      rw [map_mul, h, Subtype.coe_eta, hq, map_one]
      exact Unitary.star_mul_self_of_mem q.2
    exact congrArg Subtype.val this⟩
  left_inv s := Subtype.ext (by simp)
  right_inv q := Subtype.ext (by simp)
  map_mul' s t := Subtype.ext (by
    show evenQuaternionEquiv _ = evenQuaternionEquiv _ * evenQuaternionEquiv _
    rw [← map_mul]; rfl)

end CliffordAnalysis
