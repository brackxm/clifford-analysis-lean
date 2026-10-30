/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Algebra.CliffordSpinSigned
public import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv

/-!
# `Spin(Q) ≅ Spin(−Q)`, and `Spin` under isometries

[DSS92, I.1.10.2, p. 73] notes that `Spin(p, q) ≅ Spin(q, p)` since `ℝ⁺_{p,q} ≅ ℝ⁺_{q,p}`.  For any
real quadratic module:

* `star_prod_map_ι_mul_self`: `N(v₁ ⋯ v_k) = ∏ (−Q vᵢ)`;
* `mem_spinSigned_iff_exists_prod`: **`Spin` is the set of products of an even number of non-null
  vectors with `∏ (−Q vᵢ) = ±1`**;
* `spinSignedEquivOfIsometry`: an isometry `Q₁ ≅ Q₂` induces `Spin(Q₁) ≃* Spin(Q₂)`;
* `evenToNeg_prod_map_ι`: the isomorphism `ℝ⁺(Q) → ℝ⁺(−Q)` of mathlib (`evenToNeg`) sends
  `v₁ ⋯ v_{2k}` to `(−1)^k v₁ ⋯ v_{2k}`;
* `spinSignedEquivNeg`: **`Spin(Q) ≃* Spin(−Q)`**, the restriction of `ℝ⁺(Q) ≅ ℝ⁺(−Q)`.

Source pin: [DSS92, I.1.10.2, p. 73].

## Deviations from the source

The source states the isomorphism through `ℝ⁺_{p,q} ≅ ℝ⁺_{q,p}`; here the restriction of that
algebra isomorphism to `Spin` is shown to land in `Spin`, through the description of `Spin` as
products of an even number of vectors.  The forms `Q` and `Q'` are on the same module, with
`Q' = −Q` given as a hypothesis (so that the inverse is the same construction).

See the reference key in `references.md`.
-/

@[expose] public section

open CliffordAlgebra

namespace CliffordAnalysis

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {Q : QuadraticForm ℝ M}

/-- `N(v₁ ⋯ v_k) = ∏ (−Q vᵢ)`. -/
theorem star_prod_map_ι_mul_self (l : List M) :
    star (l.map (ι Q)).prod * (l.map (ι Q)).prod =
      algebraMap ℝ (CliffordAlgebra Q) (l.map fun v => -Q v).prod := by
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, star_mul, star_ι, map_mul]
    rw [← ih, mul_assoc, ← mul_assoc (-(ι Q v)), neg_mul, ι_sq_scalar, ← map_neg,
      ← mul_assoc, ← Algebra.commutes, mul_assoc]

theorem prod_map_neg_quadraticForm_of_even {l : List M} (hl : Even l.length) :
    (l.map fun v => -Q v).prod = (l.map fun v => Q v).prod := by
  have : (l.map fun v => -Q v) = (l.map fun v => Q v).map Neg.neg := by
    rw [List.map_map]; rfl
  rw [this, List.prod_map_neg, List.length_map, hl.neg_one_pow, one_mul]

/-- **`Spin` is the set of products of an even number of non-null vectors with
`∏ (−Q vᵢ) = ±1`** [DSS92, I.1.10.2, p. 72]. -/
theorem mem_spinSigned_iff_exists_prod {x : (CliffordAlgebra Q)ˣ} :
    x ∈ spinSigned Q ↔ ∃ l : List M, (∀ v ∈ l, Q v ≠ 0) ∧ Even l.length ∧
      ((l.map fun v => -Q v).prod = 1 ∨ (l.map fun v => -Q v).prod = -1) ∧
        (x : CliffordAlgebra Q) = (l.map (ι Q)).prod := by
  have hinj := cliffordAlgebraMap_injective Q
  constructor
  · rintro ⟨⟨hlip, hN⟩, hev⟩
    obtain ⟨l, hl, hX⟩ := (mem_lipschitzGroup_iff_eq_prod x).1 hlip
    have hlen : Even l.length := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have hpar := prod_map_ι_mem_evenOdd (Q := Q) l
      rw [(ZMod.natCast_eq_one_iff_odd).2 hodd, ← hX] at hpar
      have : Nontrivial (CliffordAlgebra Q) := hinj.nontrivial
      exact x.ne_zero (Submodule.disjoint_def.1 (evenOdd_isCompl Q).disjoint _ hev hpar)
    refine ⟨l, fun v hv => (hl v hv).ne_zero, hlen, ?_, hX⟩
    rw [hX, star_prod_map_ι_mul_self] at hN
    rcases hN with h | h
    · exact Or.inl (hinj (by rw [h, map_one]))
    · exact Or.inr (hinj (by rw [h, map_neg, map_one]))
  · rintro ⟨l, hl, hlen, hN, hX⟩
    refine ⟨⟨mem_lipschitzGroup_of_eq_prod (fun v hv => isUnit_iff_ne_zero.2 (hl v hv)) x hX,
      ?_⟩, ?_⟩
    · rw [hX, star_prod_map_ι_mul_self]
      rcases hN with h | h
      · exact Or.inl (by rw [h, map_one])
      · exact Or.inr (by rw [h, map_neg, map_one])
    · have hpar := prod_map_ι_mem_evenOdd (Q := Q) l
      rwa [(ZMod.natCast_eq_zero_iff_even).2 hlen, ← hX] at hpar

section Isometry

variable {M₂ : Type*} [AddCommGroup M₂] [Module ℝ M₂] {Q₂ : QuadraticForm ℝ M₂}

theorem units_map_mem_spinSigned (e : Q.IsometryEquiv Q₂) {x : (CliffordAlgebra Q)ˣ}
    (hx : x ∈ spinSigned Q) :
    Units.map (equivOfIsometry e : CliffordAlgebra Q →* CliffordAlgebra Q₂) x ∈ spinSigned Q₂ := by
  obtain ⟨l, hl, hlen, hN, hX⟩ := mem_spinSigned_iff_exists_prod.1 hx
  refine mem_spinSigned_iff_exists_prod.2 ⟨l.map e, ?_, by simpa using hlen, ?_, ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    rw [e.map_app]
    exact hl v hv
  · simpa only [List.map_map, Function.comp_def, e.map_app] using hN
  · rw [Units.coe_map, MonoidHom.coe_ofClass, hX, map_list_prod, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    exact map_apply_ι _ v

/-- **An isometry `Q₁ ≅ Q₂` induces `Spin(Q₁) ≃* Spin(Q₂)`.** -/
noncomputable def spinSignedEquivOfIsometry (e : Q.IsometryEquiv Q₂) :
    spinSigned Q ≃* spinSigned Q₂ :=
  ((Units.mapEquiv (equivOfIsometry e).toMulEquiv).subgroupMap (spinSigned Q)).trans
    (MulEquiv.subgroupCongr (le_antisymm
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact units_map_mem_spinSigned e hx)
      (fun y hy => ⟨_, units_map_mem_spinSigned e.symm hy, Units.ext (by
        change equivOfIsometry e (equivOfIsometry e.symm (y : CliffordAlgebra Q₂)) = y
        rw [← equivOfIsometry_symm, AlgEquiv.apply_symm_apply])⟩)))

theorem coe_spinSignedEquivOfIsometry (e : Q.IsometryEquiv Q₂) (x : spinSigned Q) :
    (((spinSignedEquivOfIsometry e x : spinSigned Q₂) : (CliffordAlgebra Q₂)ˣ) :
      CliffordAlgebra Q₂) = equivOfIsometry e ((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q) :=
  rfl

end Isometry

section Neg

/-- mathlib's `ℝ⁺(Q) → ℝ⁺(Q')`, `Q' = −Q`, on products of an even number of vectors:
`v₁ ⋯ v_{2k} ↦ (−1)^k v₁ ⋯ v_{2k}`. -/
theorem evenToNeg_prod_map_ι (Q' : QuadraticForm ℝ M) (h : Q' = -Q) :
    ∀ k : ℕ, ∀ l : List M, l.length = 2 * k → ∀ hl : (l.map (ι Q)).prod ∈ even Q,
      ((evenToNeg Q Q' h ⟨_, hl⟩ : even Q') : CliffordAlgebra Q') =
        (-1 : ℝ) ^ k • (l.map (ι Q')).prod := by
  intro k
  induction k with
  | zero =>
    intro l hl hmem
    obtain rfl := List.length_eq_zero_iff.1 hl
    simp only [List.map_nil, List.prod_nil, pow_zero, one_smul]
    have : (⟨1, hmem⟩ : even Q) = 1 := rfl
    rw [this, map_one]
    rfl
  | succ k ih =>
    rintro (_ | ⟨a, _ | ⟨b, l⟩⟩) hlen hl
    · simp only [List.length_nil] at hlen; omega
    · simp only [List.length_cons, List.length_nil] at hlen; omega
    have hlen' : l.length = 2 * k := by simp only [List.length_cons] at hlen; omega
    have hl' : (l.map (ι Q)).prod ∈ even Q := by
      have hpar := prod_map_ι_mem_evenOdd (Q := Q) l
      rw [(ZMod.natCast_eq_zero_iff_even).2 ⟨k, by omega⟩] at hpar
      rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
      exact hpar
    have hsplit : (⟨((a :: b :: l).map (ι Q)).prod, hl⟩ : even Q) =
        (even.ι Q).bilin a b * ⟨(l.map (ι Q)).prod, hl'⟩ := by
      apply Subtype.ext
      simp only [List.map_cons, List.prod_cons, Subalgebra.coe_mul]
      rw [← mul_assoc]
      rfl
    rw [hsplit, map_mul, evenToNeg_ι, Subalgebra.coe_mul, ih l hlen' hl']
    simp only [Subalgebra.coe_neg, List.map_cons, List.prod_cons, pow_succ, mul_smul_comm,
      neg_mul, ← mul_assoc, mul_neg_one, neg_smul, smul_neg]
    rfl

variable (Q' : QuadraticForm ℝ M) (h : Q' = -Q)

theorem mem_even_of_mem_spinSigned {x : (CliffordAlgebra Q)ˣ} (hx : x ∈ spinSigned Q) :
    (x : CliffordAlgebra Q) ∈ even Q := by
  rw [← Subalgebra.mem_toSubmodule, even_toSubmodule]
  exact hx.2

/-- The image of an element of `Spin(Q)` under `ℝ⁺(Q) → ℝ⁺(Q')`. -/
noncomputable def spinNegVal (x : spinSigned Q) : CliffordAlgebra Q' :=
  (evenToNeg Q Q' h ⟨_, mem_even_of_mem_spinSigned x.2⟩ : even Q')

theorem spinNegVal_mul (x y : spinSigned Q) :
    spinNegVal Q' h (x * y) = spinNegVal Q' h x * spinNegVal Q' h y := by
  unfold spinNegVal
  rw [← Subalgebra.coe_mul, ← map_mul]
  rfl

theorem spinNegVal_one : spinNegVal Q' h (1 : spinSigned Q) = 1 := by
  unfold spinNegVal
  have : (⟨((1 : spinSigned Q) : (CliffordAlgebra Q)ˣ), mem_even_of_mem_spinSigned
      (1 : spinSigned Q).2⟩ : even Q) = 1 := rfl
  rw [this, map_one]
  rfl

/-- The image of an element of `Spin(Q)` as a unit. -/
noncomputable def spinNegUnit (x : spinSigned Q) : (CliffordAlgebra Q')ˣ :=
  ⟨spinNegVal Q' h x, spinNegVal Q' h x⁻¹,
    by rw [← spinNegVal_mul, mul_inv_cancel, spinNegVal_one],
    by rw [← spinNegVal_mul, inv_mul_cancel, spinNegVal_one]⟩

theorem spinNegUnit_mem (x : spinSigned Q) : spinNegUnit Q' h x ∈ spinSigned Q' := by
  obtain ⟨l, hl, hlen, hN, hX⟩ := mem_spinSigned_iff_exists_prod.1 x.2
  obtain ⟨k, hk⟩ := hlen
  have hval : spinNegVal Q' h x = (-1 : ℝ) ^ k • (l.map (ι Q')).prod := by
    unfold spinNegVal
    have hl2 : (l.map (ι Q)).prod ∈ even Q := hX ▸ mem_even_of_mem_spinSigned x.2
    have : (⟨((x : (CliffordAlgebra Q)ˣ) : CliffordAlgebra Q),
        mem_even_of_mem_spinSigned x.2⟩ : even Q) = ⟨_, hl2⟩ := Subtype.ext hX
    rw [this]
    exact evenToNeg_prod_map_ι Q' h k l (by omega) hl2
  have hQ' : ∀ v, Q' v = -Q v := fun v => by rw [h]; rfl
  refine mem_spinSigned_iff_exists_prod.2 ?_
  rcases l with _ | ⟨a, t⟩
  · refine ⟨[], by simp, by simp, Or.inl (by simp), ?_⟩
    change spinNegVal Q' h x = _
    obtain rfl : k = 0 := by simp only [List.length_nil] at hk; omega
    rw [hval]
    simp
  · have hc : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hQa : Q' ((-1 : ℝ) ^ k • a) = -Q a := by
      rw [QuadraticMap.map_smul, smul_eq_mul, hc, one_mul, hQ']
    have hmap : ((((-1 : ℝ) ^ k • a) :: t).map fun v => -Q' v) = (a :: t).map fun v => Q v := by
      rw [List.map_cons, List.map_cons, hQa, neg_neg]
      congr 1
      exact List.map_congr_left fun v _ => by rw [hQ', neg_neg]
    refine ⟨((-1 : ℝ) ^ k • a) :: t, ?_, ⟨k, by simpa using hk⟩, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · rw [hQa, neg_ne_zero]
        exact hl a List.mem_cons_self
      · rw [hQ', neg_ne_zero]
        exact hl v (List.mem_cons_of_mem a hv)
    · rw [hmap, ← prod_map_neg_quadraticForm_of_even ⟨k, hk⟩]
      exact hN
    · change spinNegVal Q' h x = _
      rw [hval, List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, map_smul,
        smul_mul_assoc]

/-- **`Spin(Q) ≃* Spin(−Q)`** [DSS92, I.1.10.2, p. 73]: the restriction of `ℝ⁺(Q) ≅ ℝ⁺(−Q)`. -/
noncomputable def spinSignedEquivNeg (h' : Q = -Q') : spinSigned Q ≃* spinSigned Q' where
  toFun x := ⟨spinNegUnit Q' h x, spinNegUnit_mem Q' h x⟩
  invFun y := ⟨spinNegUnit Q h' y, spinNegUnit_mem Q h' y⟩
  left_inv x := by
    apply Subtype.ext
    apply Units.ext
    change ((evenToNeg Q' Q h' (evenToNeg Q Q' h ⟨_, mem_even_of_mem_spinSigned x.2⟩) : even Q) :
      CliffordAlgebra Q) = _
    rw [← AlgHom.comp_apply, evenToNeg_comp_evenToNeg]
    rfl
  right_inv y := by
    apply Subtype.ext
    apply Units.ext
    change ((evenToNeg Q Q' h (evenToNeg Q' Q h' ⟨_, mem_even_of_mem_spinSigned y.2⟩) : even Q') :
      CliffordAlgebra Q') = _
    rw [← AlgHom.comp_apply, evenToNeg_comp_evenToNeg]
    rfl
  map_mul' x y := Subtype.ext (Units.ext (spinNegVal_mul Q' h x y))

theorem coe_spinSignedEquivNeg (h' : Q = -Q') (x : spinSigned Q) :
    (((spinSignedEquivNeg Q' h h' x : spinSigned Q') : (CliffordAlgebra Q')ˣ) :
      CliffordAlgebra Q') =
      (evenToNeg Q Q' h ⟨_, mem_even_of_mem_spinSigned x.2⟩ : even Q') :=
  rfl

end Neg

end CliffordAnalysis
