/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CK.RieszPotential

/-!
# A basis of the paravector monogenics in `ℝ³` from Fueter polynomials

[Del07, Remark 6, p. 1059], quoting its reference [14]: on `ℝ³` (`n = 2`), with
`F^l_k = ∑ z_{σ₁} ⋯ z_{σ_k}` over the arrangements of `k − l` ones and `l` twos, `zᵢ = xᵢ − x₀ eᵢ`,

`B(3; k) = {F^l_k : l ≤ k} ∪ {F^l_k e₁ + F^{l−1}_k e₂ : l ≤ k + 1}`

is a basis of the paravector-valued homogeneous monogenic polynomials of degree `k`
(`quaternionicFueterBasis`); `F^{−1} = F^{k+1} = 0`. In the library `F^l_k = C(k, l) V_{(k−l, l)}`
(`quaternionicFueter`) and the generators are `e₀`, `e₁` (`quaternionicFueterPair`).

## The argument

* **Paravector-valued.** For paravectors `P`, `Q`, `P e₀ + Q e₁` is a paravector plus
  `([Q]_{e₀} − [P]_{e₁}) e₀e₁` (`ckRightMul_ckParavectorField_add`). By Remark 3,
  `(βᵢ + 1)⁻¹ [V_{β+eᵢ}]_{i}` does not depend on `i` (`inv_smul_ckCoord_ckFueterMonomial_add_single`),
  which with `C(k, l)(k − l) = C(k, l + 1)(l + 1)` gives `[F^l]_{e₀} = [F^{l+1}]_{e₁}`
  (`ckCoord_quaternionicFueter`); the boundary cases use `[V_α]_{j} = 0` for `αⱼ = 0`
  (`ckCoord_singleton_ckFueterMonomial_one_of_eq_zero`). Right multiplication preserves
  monogenicity.
* **Independent.** `F^l e = C(k, l) F_{e,(k−l, l)}` by right linearity of the CK extension, so the
  boundary values are `C(k, l) x^{(k−l, l)}`, `C(k, l) x^{(k−l, l)} e₀ + C(k, l − 1) x^{(k−l+1, l−1)} e₁`;
  their coefficients of `x^{(k−m, m)}`, `x^{(k−m, m)} e₀` and `x^{(0, k)} e₁` (`ckBoundaryCoeff`)
  kill the coefficients one family at a time (`linearIndependent_quaternionicFueterFamily`).
* **Spanning** by dimension: `(k + 1) + (k + 2) = K(2, k) + K(2, k + 1)`.

The source identifies `ℍ` with `ℝ⁺_{0,3}`, `i, j` with `ē₀e₁, ē₀e₂`; its paravector `F₀ + ē₀ ∑ ēⱼFⱼ` is
this library's `F₀ − ∑ eⱼFⱼ`, so its right factors `ē₀e₁`, `ē₀e₂` are this library's `e₀`, `e₁`, and
its `zᵢ = xᵢ − x₀ē₀eᵢ` this library's `xᵢ − x₀eᵢ`.

See the reference key in `references.md`.
-/

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-- **[Del07, Remark 3], two directions at once**: `(β_i + 1)⁻¹ [V_{β+e_i}]_{i}` does not depend
on `i` — both are minus the potential of `V_β`. -/
theorem inv_smul_ckCoord_ckFueterMonomial_add_single (β : Fin n →₀ ℕ) (i j : Fin n) :
    ((β i : ℝ) + 1)⁻¹ • ckCoord {i} (ckFueterMonomial 1 (β + Finsupp.single i 1)) =
      ((β j : ℝ) + 1)⁻¹ • ckCoord {j} (ckFueterMonomial 1 (β + Finsupp.single j 1)) := by
  have hi := rieszPotentialFamily_inl (k := Finsupp.degree β) ⟨β, rfl⟩ i
  have hj := rieszPotentialFamily_inl (k := Finsupp.degree β) ⟨β, rfl⟩ j
  rw [hi, neg_smul, neg_smul, neg_inj] at hj
  exact hj

/-- `V₀ = 1`. -/
theorem ckFueterMonomial_one_zero :
    ckFueterMonomial (1 : EuclideanCliffordAlgebra n) 0 = CKPolynomial.tmul 1 1 := by
  rw [ckFueterMonomial]
  refine (ckExtension_unique _ _ ?_ ?_).symm
  · simp [ckDirac, ckTimeDerivative, ckSpatialDirac, euclideanDirac, dirac,
      ckSpatialPartialDerivative]
  · simp [ckBoundaryEval, ckBoundaryScalarEval, CliffordPolynomial.tmul]

/-- `V_α` has no `eⱼ`-component when `αⱼ = 0`: `[V_α]_{j} = −∂ⱼ H` for its potential `H`, and
`D̄ ∂ⱼ H = ∂ⱼ V_α = CK(∂ⱼ x^α) = 0`. -/
theorem ckCoord_singleton_ckFueterMonomial_one_of_eq_zero {α : Fin n →₀ ℕ} {j : Fin n}
    (hα : α j = 0) : ckCoord {j} (ckFueterMonomial 1 α) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d, Finsupp.degree α = d := ⟨_, rfl⟩
  rcases d with _ | m
  · obtain rfl : α = 0 := (Finsupp.degree_eq_zero_iff α).mp hd
    rw [ckFueterMonomial_one_zero, ckCoord_tmul, euclideanCliffordBasis_repr_one_eq_single,
      Finsupp.single_apply, ite_eq_right (by simp), zero_smul]
  · obtain ⟨H, hHdef⟩ : ∃ H, H = (solidHarmonicEquivParavectorMonogenic n (m + 1)).symm
        ⟨_, ckFueterMonomial_one_mem_paravectorMonogenicSubmodule (⟨α, hd⟩ :
          HomogeneousExponent n (m + 1))⟩ := ⟨_, rfl⟩
    have hD : ckConjugateDirac (CKPolynomial.ofMvPolynomial (H : MvPolynomial (Option (Fin n)) ℝ)) =
        ckFueterMonomial 1 α := by
      rw [← solidHarmonicEquivParavectorMonogenic_apply, hHdef, LinearEquiv.apply_symm_apply]
    have hcoord : ckCoord {j} (ckFueterMonomial 1 α) = -pderiv (some j) (H : _) := by
      rw [← hD, ckConjugateDirac_ofMvPolynomial_eq_ckParavectorField,
        ckCoord_singleton_ckParavectorField, rieszField_some, ckGradient]
    have hG := pderiv_mem_solidHarmonicSubmodule (some j) H.2
    have hD0 : ckConjugateDirac (CKPolynomial.ofMvPolynomial (pderiv (some j) (H : _))) = 0 := by
      rw [ckConjugateDirac_ofMvPolynomial_pderiv, hD,
        show ckPartialDerivative (some j) = ckSpatialPartialDerivative j from rfl, ckFueterMonomial,
        ckSpatialPartialDerivative_ckExtension, polynomialPartialDerivative_tmul, pderiv_monomial,
        hα, Nat.cast_zero, mul_zero, monomial_zero,
        show CliffordPolynomial.tmul (1 : EuclideanCliffordAlgebra n) 0 =
          (0 : ℝ) • CliffordPolynomial.tmul 1 0 by rw [zero_smul]; simp [CliffordPolynomial.tmul],
        ckExtension_real_smul, zero_smul]
    rw [hcoord, eq_zero_of_ckConjugateDirac_eq_zero (mem_solidHarmonicSubmodule.mp hG).1 hD0,
      neg_zero]

/-- The coefficient of `e_S x^β` in the boundary value of a CK polynomial. -/
def ckBoundaryCoeff (S : Finset (Fin n)) (β : Fin n →₀ ℕ) : CKPolynomial n →ₗ[ℝ] ℝ :=
  MvPolynomial.lcoeff ℝ (Finsupp.mapDomain some β) ∘ₗ ckCoord S ∘ₗ
    (ckBoundaryLift (n := n)).restrictScalars ℝ ∘ₗ (ckBoundaryEval (n := n)).restrictScalars ℝ

theorem ckBoundaryCoeff_ckFueterMonomial (S : Finset (Fin n)) (β : Fin n →₀ ℕ)
    (a : EuclideanCliffordAlgebra n) (γ : Fin n →₀ ℕ) :
    ckBoundaryCoeff S β (ckFueterMonomial a γ) =
      (euclideanCliffordBasis n).repr a S * if γ = β then 1 else 0 := by
  simp only [ckBoundaryCoeff, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_restrictScalars,
    ckFueterMonomial, ckBoundaryEval_ckExtension, ckBoundaryLift_tmul, ckCoord_tmul,
    MvPolynomial.lcoeff_apply, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_rename_mapDomain _ (Option.some_injective _), MvPolynomial.coeff_monomial,
    smul_eq_mul]

/-! ### The case `ℝ³`, `n = 2` -/

local notation "e₀" => euclideanCliffordGenerator (0 : Fin 2)
local notation "e₁" => euclideanCliffordGenerator (1 : Fin 2)

/-- The exponent `(k − l, l)`. -/
def quaternionicExponent (k l : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (k - l) + Finsupp.single 1 l

/-- The Fueter polynomial `F^l_k = ∑ z_{σ₁} ⋯ z_{σ_k}` of [Del07, Remark 6] over the arrangements of
`k − l` ones and `l` twos, which is `C(k, l) V_{(k−l, l)}`; it vanishes for `l > k`. -/
def quaternionicFueter (k l : ℕ) : CKPolynomial 2 :=
  (k.choose l : ℝ) • ckFueterMonomial 1 (quaternionicExponent k l)

/-- The second half of [Del07, Remark 6]: `F^l e₁ + F^{l−1} e₂`, `F^{−1} = 0`; here `e₀`, `e₁`. -/
def quaternionicFueterPair (k : ℕ) : ℕ → CKPolynomial 2
  | 0 => ckRightMul e₀ (quaternionicFueter k 0)
  | l + 1 => ckRightMul e₀ (quaternionicFueter k (l + 1)) + ckRightMul e₁ (quaternionicFueter k l)

/-- `P e₀ + Q e₁` for paravector fields `P`, `Q`: a paravector plus `(Q₀ − P₁) e₀e₁`. -/
theorem ckRightMul_ckParavectorField_add (p q : Option (Fin 2) → MvPolynomial (Option (Fin 2)) ℝ) :
    ckRightMul e₀ (ckParavectorField p) + ckRightMul e₁ (ckParavectorField q) =
      ckParavectorField (fun v => Option.elim v (-p (some 0) - q (some 1))
        fun j => if j = 0 then p none else q none) +
      CKPolynomial.tmul (e₀ * e₁) (q (some 0) - p (some 1)) := by
  have h00 : e₀ * e₀ = -1 := euclideanCliffordGenerator_sq 0
  have h11 : e₁ * e₁ = -1 := euclideanCliffordGenerator_sq 1
  have h10 : e₁ * e₀ = -(e₀ * e₁) :=
    eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (by decide))
  simp only [ckParavectorField, CKPolynomial.ofMvPolynomial, map_add, ckRightMul_tmul,
    Fin.sum_univ_two, one_mul, h00, h11, h10, Option.elim, ite_true, one_ne_zero, ite_false]
  simp only [CKPolynomial.tmul, TensorProduct.neg_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_neg]
  abel

theorem degree_quaternionicExponent {k l : ℕ} (hl : l ≤ k) :
    Finsupp.degree (quaternionicExponent k l) = k := by
  simp only [quaternionicExponent, map_add, Finsupp.degree_single]
  omega

theorem quaternionicFueter_eq_zero {k l : ℕ} (hl : k < l) : quaternionicFueter k l = 0 := by
  rw [quaternionicFueter, Nat.choose_eq_zero_of_lt hl, Nat.cast_zero, zero_smul]

theorem quaternionicFueter_mem (k l : ℕ) : quaternionicFueter k l ∈ paravectorMonogenicSubmodule 2 k := by
  by_cases hl : l ≤ k
  · exact Submodule.smul_mem _ _ (ckFueterMonomial_one_mem_paravectorMonogenicSubmodule
      (⟨quaternionicExponent k l, degree_quaternionicExponent hl⟩ : HomogeneousExponent 2 k))
  · rw [quaternionicFueter_eq_zero (not_le.mp hl)]
    exact Submodule.zero_mem _

/-- **The matching coordinates**: `[F^l]_{e₀} = [F^{l+1}]_{e₁}` for `l ≤ k`, by Remark 3 and
`C(k, l) (k − l) = C(k, l + 1) (l + 1)`. -/
theorem ckCoord_quaternionicFueter {k l : ℕ} (hl : l ≤ k) :
    ckCoord {0} (quaternionicFueter k l) = ckCoord {1} (quaternionicFueter k (l + 1)) := by
  rcases hl.lt_or_eq with hl | rfl
  · obtain ⟨β, hβ⟩ : ∃ β : Fin 2 →₀ ℕ, β = Finsupp.single 0 (k - l - 1) + Finsupp.single 1 l :=
      ⟨_, rfl⟩
    have h0 : quaternionicExponent k l = β + Finsupp.single 0 1 := by
      rw [hβ, quaternionicExponent, add_right_comm, ← Finsupp.single_add,
        show k - l - 1 + 1 = k - l by omega]
    have h1 : quaternionicExponent k (l + 1) = β + Finsupp.single 1 1 := by
      rw [hβ, quaternionicExponent, add_assoc, ← Finsupp.single_add, show k - (l + 1) = k - l - 1 by omega]
    have hR := inv_smul_ckCoord_ckFueterMonomial_add_single β 0 1
    rw [← h0, ← h1] at hR
    have hb0 : (β 0 : ℝ) + 1 = (k - l : ℕ) := by
      rw [hβ]; simp; push_cast [show 1 ≤ k - l by omega, Nat.cast_sub (show 1 ≤ k - l by omega)]; ring
    have hb1 : (β 1 : ℝ) + 1 = (l + 1 : ℕ) := by rw [hβ]; simp
    rw [hb0, hb1] at hR
    have hc := Nat.choose_succ_right_eq k l
    rw [quaternionicFueter, quaternionicFueter, map_smul, map_smul]
    have hkl : ((k - l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - l ≠ 0 by omega)
    have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hc' : (k.choose l : ℝ) = (k.choose (l + 1) : ℝ) * ((l + 1 : ℕ) : ℝ) / ((k - l : ℕ) : ℝ) := by
      rw [eq_div_iff hkl]; exact_mod_cast hc.symm
    rw [hc', show ckCoord {0} (ckFueterMonomial 1 (quaternionicExponent k l)) =
        ((k - l : ℕ) : ℝ) • (((l + 1 : ℕ) : ℝ)⁻¹ •
          ckCoord {1} (ckFueterMonomial 1 (quaternionicExponent k (l + 1)))) by
      rw [← hR, smul_smul, mul_inv_cancel₀ hkl, one_smul], smul_smul, smul_smul]
    congr 1
    field_simp
  · rw [quaternionicFueter_eq_zero (Nat.lt_succ_self l), map_zero, quaternionicFueter, map_smul,
      ckCoord_singleton_ckFueterMonomial_one_of_eq_zero (by simp [quaternionicExponent]), smul_zero]

/-- `[F^0]_{e₁} = 0`. -/
theorem ckCoord_one_quaternionicFueter_zero (k : ℕ) : ckCoord {1} (quaternionicFueter k 0) = 0 := by
  rw [quaternionicFueter, map_smul,
    ckCoord_singleton_ckFueterMonomial_one_of_eq_zero (by simp [quaternionicExponent]), smul_zero]

/-- `P e₀ + Q e₁` is a paravector monogenic when `P`, `Q` are and `[Q]_{e₀} = [P]_{e₁}`. -/
theorem ckRightMul_add_mem_paravectorMonogenicSubmodule {k : ℕ} {P Q : CKPolynomial 2}
    (hP : P ∈ paravectorMonogenicSubmodule 2 k) (hQ : Q ∈ paravectorMonogenicSubmodule 2 k)
    (hPQ : ckCoord {0} Q = ckCoord {1} P) :
    ckRightMul e₀ P + ckRightMul e₁ Q ∈ paravectorMonogenicSubmodule 2 k := by
  obtain ⟨⟨p, hp, rfl⟩, hPD⟩ := mem_paravectorMonogenicSubmodule.mp hP
  obtain ⟨⟨q, hq, rfl⟩, hQD⟩ := mem_paravectorMonogenicSubmodule.mp hQ
  rw [ckCoord_singleton_ckParavectorField, ckCoord_singleton_ckParavectorField] at hPQ
  obtain ⟨r, hr⟩ : ∃ r : Option (Fin 2) → MvPolynomial (Option (Fin 2)) ℝ,
      r = fun v => Option.elim v (-p (some 0) - q (some 1)) fun j => if j = 0 then p none else q none :=
    ⟨_, rfl⟩
  have hG : ckRightMul e₀ (ckParavectorField p) + ckRightMul e₁ (ckParavectorField q) =
      ckParavectorField r := by
    rw [ckRightMul_ckParavectorField_add, hPQ, sub_self, hr]
    simp [CKPolynomial.tmul]
  rw [mem_paravectorMonogenicSubmodule]
  refine ⟨⟨r, fun v => ?_, hG.symm⟩, ?_⟩
  · rw [hr]
    rcases v with _ | j
    · exact (hp _).neg.sub (hq _)
    · dsimp only [Option.elim]
      split_ifs
      · exact hp none
      · exact hq none
  · rw [ckDirac_add, ← ckRightMul_ckDirac, ← ckRightMul_ckDirac, hPD, hQD, map_zero, map_zero, add_zero]

theorem quaternionicFueterPair_mem {k l : ℕ} (hl : l ≤ k + 1) :
    quaternionicFueterPair k l ∈ paravectorMonogenicSubmodule 2 k := by
  rcases l with _ | l
  · have h := ckRightMul_add_mem_paravectorMonogenicSubmodule (quaternionicFueter_mem k 0)
      (Submodule.zero_mem _) (by rw [map_zero, ckCoord_one_quaternionicFueter_zero])
    rwa [map_zero, add_zero] at h
  · exact ckRightMul_add_mem_paravectorMonogenicSubmodule (quaternionicFueter_mem k (l + 1))
      (quaternionicFueter_mem k l) (ckCoord_quaternionicFueter (by omega))

/-- `F^l e = C(k, l) • F_{e, (k−l, l)}`. -/
theorem ckRightMul_quaternionicFueter (a : EuclideanCliffordAlgebra 2) (k l : ℕ) :
    ckRightMul a (quaternionicFueter k l) =
      (k.choose l : ℝ) • ckFueterMonomial a (quaternionicExponent k l) := by
  rw [quaternionicFueter, map_smul, ← ckFueterMonomial_eq_ckRightMul]

theorem quaternionicExponent_inj {k l m : ℕ} (h : quaternionicExponent k l = quaternionicExponent k m) :
    l = m := by
  simpa [quaternionicExponent] using congrArg (fun α : Fin 2 →₀ ℕ => α 1) h

/-- The family of [Del07, Remark 6]: `F^l`, `l ≤ k`, and `F^l e₀ + F^{l−1} e₁`, `l ≤ k + 1`. -/
def quaternionicFueterFamily (k : ℕ) :
    Fin (k + 1) ⊕ Fin (k + 2) → paravectorMonogenicSubmodule 2 k :=
  Sum.elim (fun l => ⟨quaternionicFueter k l, quaternionicFueter_mem k l⟩)
    fun l => ⟨quaternionicFueterPair k l, quaternionicFueterPair_mem (by omega)⟩

theorem ckBoundaryCoeff_quaternionicFueter (S : Finset (Fin 2)) (β : Fin 2 →₀ ℕ) (k l : ℕ) :
    ckBoundaryCoeff S β (quaternionicFueter k l) =
      (k.choose l : ℝ) * ((euclideanCliffordBasis 2).repr 1 S *
        if quaternionicExponent k l = β then 1 else 0) := by
  rw [quaternionicFueter, map_smul, ckBoundaryCoeff_ckFueterMonomial, smul_eq_mul]

theorem ckBoundaryCoeff_quaternionicFueterPair (S : Finset (Fin 2)) (β : Fin 2 →₀ ℕ) (k l : ℕ) :
    ckBoundaryCoeff S β (quaternionicFueterPair k l) =
      (k.choose l : ℝ) * ((euclideanCliffordBasis 2).repr e₀ S *
        if quaternionicExponent k l = β then 1 else 0) +
      if l = 0 then 0 else (k.choose (l - 1) : ℝ) * ((euclideanCliffordBasis 2).repr e₁ S *
        if quaternionicExponent k (l - 1) = β then 1 else 0) := by
  rcases l with _ | l
  · simp only [quaternionicFueterPair, ckRightMul_quaternionicFueter, map_smul,
      ckBoundaryCoeff_ckFueterMonomial, smul_eq_mul, ↓reduceIte, add_zero]
  · simp only [quaternionicFueterPair, map_add, ckRightMul_quaternionicFueter, map_smul,
      ckBoundaryCoeff_ckFueterMonomial, smul_eq_mul, Nat.succ_ne_zero, ↓reduceIte,
      Nat.add_sub_cancel]

/-- **[Del07, Remark 6], independence**, through the boundary values `C(k, l) x^{(k−l, l)}` and
`C(k, l) x^{(k−l, l)} e₀ + C(k, l−1) x^{(k−l+1, l−1)} e₁`. -/
theorem linearIndependent_quaternionicFueterFamily (k : ℕ) :
    LinearIndependent ℝ fun i => (quaternionicFueterFamily k i : CKPolynomial 2) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
  have key : ∀ S β, ∑ i, g i * ckBoundaryCoeff S β (quaternionicFueterFamily k i : CKPolynomial 2) =
      0 := fun S β => by
    have := congrArg (ckBoundaryCoeff S β) hg
    simpa [map_sum, map_smul] using this
  have r1 : ∀ S, (euclideanCliffordBasis 2).repr 1 S = if S = ∅ then 1 else 0 := fun S => by
    rw [euclideanCliffordBasis_repr_one_eq_single, Finsupp.single_apply]
    by_cases h : S = ∅ <;> simp [h, eq_comm]
  have rg : ∀ (j : Fin 2) S, (euclideanCliffordBasis 2).repr (euclideanCliffordGenerator j) S =
      if S = {j} then 1 else 0 := fun j S => by
    rw [euclideanCliffordBasis_repr_generator, Finsupp.single_apply]
    by_cases h : S = {j} <;> simp [h, eq_comm]
  have hinj : ∀ l m : ℕ, quaternionicExponent k l = quaternionicExponent k m ↔ l = m :=
    fun l m => ⟨quaternionicExponent_inj, fun h => h ▸ rfl⟩
  have hchoose : ∀ m : Fin (k + 1), (k.choose m : ℝ) ≠ 0 := fun m =>
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp m.2)).ne'
  -- the `F^l`
  have hinl : ∀ m : Fin (k + 1), g (Sum.inl m) = 0 := by
    intro m
    have h := key ∅ (quaternionicExponent k m)
    simp only [Fintype.sum_sum_type, quaternionicFueterFamily, Sum.elim_inl, Sum.elim_inr,
      ckBoundaryCoeff_quaternionicFueter, ckBoundaryCoeff_quaternionicFueterPair, r1, rg, hinj,
      Fin.val_inj, ite_true] at h
    simp only [show ∀ j : Fin 2, (∅ : Finset (Fin 2)) ≠ {j} from fun j => (Finset.singleton_ne_empty j).symm,
      ite_false, zero_mul, mul_zero, add_zero, ite_self, Finset.sum_const_zero] at h
    rw [Finset.sum_eq_single m (fun l _ hl => by simp [hl]) (by simp)] at h
    simpa [hchoose m] using h
  have h01 : ({0} : Finset (Fin 2)) ≠ {1} := by decide
  -- the `e₀`-parts of the pairs
  have hcast : ∀ m : Fin (k + 1), g (Sum.inr m.castSucc) = 0 := by
    intro m
    have h := key {0} (quaternionicExponent k m)
    simp only [Fintype.sum_sum_type, quaternionicFueterFamily, Sum.elim_inl, Sum.elim_inr,
      ckBoundaryCoeff_quaternionicFueter, ckBoundaryCoeff_quaternionicFueterPair, r1, rg, hinj,
      ite_true, Finset.singleton_ne_empty, ite_false, zero_mul, mul_zero, h01, add_zero, ite_self,
      Finset.sum_const_zero, zero_add, one_mul] at h
    rw [Finset.sum_eq_single m.castSucc (fun l _ hl => by
      rw [ite_eq_right (fun h' => absurd (Fin.ext (by simpa using h')) hl), mul_zero, mul_zero]) (by simp)] at h
    simpa [hchoose m] using h
  -- the `e₁`-part of the last pair
  have hlast : g (Sum.inr (Fin.last (k + 1))) = 0 := by
    have h := key {1} (quaternionicExponent k k)
    simp only [Fintype.sum_sum_type, quaternionicFueterFamily, Sum.elim_inl, Sum.elim_inr,
      ckBoundaryCoeff_quaternionicFueter, ckBoundaryCoeff_quaternionicFueterPair, r1, rg, hinj,
      ite_true, Finset.singleton_ne_empty, ite_false, zero_mul, mul_zero, h01.symm, zero_add,
      Finset.sum_const_zero, one_mul] at h
    rw [Finset.sum_eq_single (Fin.last (k + 1)) (fun l _ hl => by
      have hl' : (l : ℕ) ≤ k := Nat.lt_succ_iff.mp (Fin.val_lt_last hl)
      split_ifs with h0 h1
      · simp
      · omega
      · simp) (by simp)] at h
    simpa using h
  rintro (m | l)
  · exact hinl m
  · by_cases hl : l = Fin.last (k + 1)
    · rw [hl]; exact hlast
    · rw [← Fin.castSucc_castPred l hl]; exact hcast _

/-- The index set has `2k + 3 = dim M⁺(ℝ³; ℝ ⊕ e₀ℝ^{0,2}; k)` elements. -/
theorem card_quaternionicFueterIndex (k : ℕ) :
    Fintype.card (Fin (k + 1) ⊕ Fin (k + 2)) = Module.finrank ℝ (paravectorMonogenicSubmodule 2 k) := by
  rw [finrank_paravectorMonogenicSubmodule, natCard_homogeneousExponent,
    natCard_homogeneousExponent, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    show 2 + k - 1 = k + 1 by omega, show 2 + (k + 1) - 1 = k + 1 + 1 by omega,
    Nat.choose_succ_self_right, Nat.choose_succ_self_right]

/-- The family is independent in the submodule. -/
theorem linearIndependent_quaternionicFueterFamily' (k : ℕ) :
    LinearIndependent ℝ (quaternionicFueterFamily k) :=
  LinearIndependent.of_comp (paravectorMonogenicSubmodule 2 k).subtype
    (linearIndependent_quaternionicFueterFamily k)

/-- **[Del07, Remark 6, p. 1059]**: the Fueter polynomials `F^l`, `l ≤ k`, and the
`F^l e₀ + F^{l−1} e₁`, `l ≤ k + 1`, are a basis of the paravector-valued homogeneous monogenic
polynomials of degree `k` on `ℝ³`. -/
def quaternionicFueterBasis (k : ℕ) :
    Module.Basis (Fin (k + 1) ⊕ Fin (k + 2)) ℝ (paravectorMonogenicSubmodule 2 k) :=
  basisOfLinearIndependentOfCardEqFinrank (b := quaternionicFueterFamily k)
    (linearIndependent_quaternionicFueterFamily' k) (card_quaternionicFueterIndex k)

theorem quaternionicFueterBasis_apply (k : ℕ) (i) :
    quaternionicFueterBasis k i = quaternionicFueterFamily k i := by
  rw [quaternionicFueterBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

end CliffordAnalysis
