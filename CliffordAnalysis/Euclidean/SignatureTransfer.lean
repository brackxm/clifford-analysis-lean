/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureCentre

/-!
# The transfer `Cl_{0,n} → ℝ_{n,0}`

The library computes in `Cl_{0,n}` (`eⱼ² = −1`); some sources, as [BDKD06c], work in the geometric
algebra `ℝ_{n,0}` (`eⱼ² = 1`).  The two are not isomorphic as algebras for most `n`, but a linear
isomorphism carries the one's calculus to the other's:

* `sigMonomial_insert_of_lt`, `sigGen_mul_sigMonomial_symmDiff` — **the multiplication table of
  `ℝ_{p,q}` by a generator**: `eᵢe_S = (−1)^{#{s ∈ S : s < i}} Q(eᵢ)^{[i ∈ S]} e_{S ∆ {i}}`, the
  signature's analogue of `gen_mul_euclideanCliffordMonomial`.
* `sigTransfer` — **the transfer `ψ : Cl_{0,n} → ℝ_{n,0}`**, `e_A ↦ (−1)^{C(|A|,2)}e_A`
  (`C(|A|,2) = |A|(|A| − 1)/2`), through the basis `sigTransferBasis`.
* `sigTransfer_gen_mul`, `sigTransfer_mul_gen` — **the twisted rules** `ψ(eⱼa) = eⱼψ(â)` and
  `ψ(aeⱼ) = ψ(â)eⱼ`, `â` the main involution: a generator of `ℝ_{n,0}` acts on `ψ(a)` as the
  generator of `Cl_{0,n}` acts on `â`, the sign `(−1)^{C(|A|,2)}` absorbing the squares
  `eⱼ² = ∓1`.

For `n = 2` this is the transfer of `Euclidean/PlaneGeometricAlgebra.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Finset
open scoped symmDiff

open ClassicalAnalysis

namespace CliffordAnalysis

section Signature

variable {p q : ℕ}

/-- `e_{insert a S} = e_a e_S` for `a` below every index of `S`. -/
theorem sigMonomial_insert_of_lt {s : Finset (Fin (p + q))} {a : Fin (p + q)}
    (h : ∀ x ∈ s, a < x) (ha : a ∉ s) :
    sigMonomial p q (insert a s) = ι (sigQuadraticForm p q) (sigVec p q a) * sigMonomial p q s := by
  unfold sigMonomial sigMonomialList cliffordListProd
  rw [Finset.sort_insert _ (fun x hx => (h x hx).le) ha, List.map_cons, List.map_cons,
    List.prod_cons]

/-- **A generator times a monomial of `ℝ_{p,q}`**: `eᵢ` toggles `i` in `S`; the sign counts the
indices of `S` below `i` that it passes, times `eᵢ² = Q(eᵢ)` if it meets itself. -/
theorem sigGen_mul_sigMonomial_symmDiff (i : Fin (p + q)) (s : Finset (Fin (p + q))) :
    ι (sigQuadraticForm p q) (sigVec p q i) * sigMonomial p q s =
      ((-1 : ℝ) ^ (s.filter (· < i)).card *
        (if i ∈ s then sigQuadraticForm p q (sigVec p q i) else 1)) •
        sigMonomial p q (s ∆ {i}) := by
  induction s using Finset.induction_on_min with
  | empty =>
      simp [symmDiff_singleton_eq, sigMonomial, sigMonomialList, cliffordListProd]
  | insert a s ha ih =>
      have has : a ∉ s := fun h => lt_irrefl a (ha a h)
      rw [sigMonomial_insert_of_lt ha has]
      rcases lt_trichotomy i a with hia | rfl | hai
      · have hi : i ∉ insert a s := by
          simp only [mem_insert, not_or]
          exact ⟨hia.ne, fun h => lt_asymm hia (ha i h)⟩
        have hfilter : (insert a s).filter (· < i) = ∅ := by
          ext x; simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
          rintro (rfl | hx) hlt
          · exact lt_asymm hia hlt
          · exact lt_asymm (lt_trans hia (ha x hx)) hlt
        rw [hfilter, card_empty, pow_zero, one_mul, ite_eq_right hi, one_smul, symmDiff_singleton_eq,
          ite_eq_right hi, sigMonomial_insert_of_lt (fun x hx => by
            rcases mem_insert.1 hx with rfl | hx
            · exact hia
            · exact lt_trans hia (ha x hx)) hi, sigMonomial_insert_of_lt ha has]
      · have hfilter : (insert i s).filter (· < i) = ∅ := by
          ext x; simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
          rintro (rfl | hx) hlt
          · exact lt_irrefl _ hlt
          · exact lt_asymm (ha x hx) hlt
        rw [← mul_assoc, ι_sq_scalar, hfilter, card_empty, pow_zero, one_mul,
          ite_eq_left (mem_insert_self i s), symmDiff_singleton_eq, ite_eq_left (mem_insert_self i s),
          erase_insert has, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      · have hne : a ≠ i := hai.ne
        have hanti : ι (sigQuadraticForm p q) (sigVec p q i) * ι (sigQuadraticForm p q) (sigVec p q a) =
            -(ι (sigQuadraticForm p q) (sigVec p q a) * ι (sigQuadraticForm p q) (sigVec p q i)) :=
          ι_mul_ι_comm_of_isOrtho (sigVec_isOrtho hne.symm)
        have hnot : a ∉ s ∆ {i} := by
          rw [symmDiff_singleton_eq]; split_ifs with hi
          · exact fun h => has (mem_of_mem_erase h)
          · simp only [mem_insert, not_or]; exact ⟨hne, has⟩
        have hlt : ∀ x ∈ s ∆ {i}, a < x := by
          intro x hx
          rcases mem_symmDiff.1 hx with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact ha x hx
          · rw [mem_singleton.1 hx]; exact hai
        have hsd : insert a (s ∆ {i}) = (insert a s) ∆ {i} := by
          ext x; simp only [mem_insert, mem_symmDiff, mem_singleton]
          constructor
          · rintro (rfl | ⟨hx, hxi⟩ | ⟨rfl, hx⟩)
            · exact Or.inl ⟨Or.inl rfl, hne⟩
            · exact Or.inl ⟨Or.inr hx, hxi⟩
            · exact Or.inr ⟨rfl, fun h => h.elim (fun h => hne h.symm) hx⟩
          · rintro (⟨rfl | hx, hxi⟩ | ⟨rfl, hx⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨hx, hxi⟩)
            · exact Or.inr (Or.inr ⟨rfl, fun h => hx (Or.inr h)⟩)
        have hfilter : (insert a s).filter (· < i) = insert a (s.filter (· < i)) := by
          rw [filter_insert, ite_eq_left hai]
        have hite : (if i ∈ insert a s then sigQuadraticForm p q (sigVec p q i) else 1) =
            if i ∈ s then sigQuadraticForm p q (sigVec p q i) else 1 := by
          simp only [mem_insert, hne.symm, false_or]
        rw [← mul_assoc, hanti, neg_mul, mul_assoc, ih, mul_smul_comm, ← hsd,
          sigMonomial_insert_of_lt hlt hnot, hfilter,
          card_insert_of_notMem (fun h => has (mem_filter.1 h).1), hite, ← neg_smul, pow_succ]
        congr 1
        ring

end Signature

variable (n : ℕ)

/-- The basis `(−1)^{C(|A|,2)}e_A` of `ℝ_{n,0}`, `ψ(e_A)`. -/
def sigTransferBasis : Module.Basis (Finset (Fin n)) ℝ (SigCliffordAlgebra n 0) :=
  (sigCliffordBasis n 0).unitsSMul fun S => (-1) ^ S.card.choose 2

/-- **The transfer `ψ : Cl_{0,n} → ℝ_{n,0}`**, `e_A ↦ (−1)^{C(|A|,2)}e_A`. -/
def sigTransfer : EuclideanCliffordAlgebra n ≃ₗ[ℝ] SigCliffordAlgebra n 0 :=
  (euclideanCliffordBasis n).equiv (sigTransferBasis n) (Equiv.refl _)

variable {n}

theorem sigTransferBasis_apply (S : Finset (Fin n)) :
    sigTransferBasis n S = ((-1 : ℝ) ^ S.card.choose 2) • sigMonomial n 0 S := by
  rw [sigTransferBasis, Module.Basis.unitsSMul_apply, sigCliffordBasis_eq_sigMonomial,
    Units.smul_def]
  simp

theorem sigTransfer_basis (S : Finset (Fin n)) :
    sigTransfer n (euclideanCliffordBasis n S) = sigTransferBasis n S := by
  rw [sigTransfer, Module.Basis.equiv_apply, Equiv.refl_apply]

theorem sigTransfer_monomial (S : Finset (Fin n)) :
    sigTransfer n (euclideanCliffordMonomial n S) =
      ((-1 : ℝ) ^ S.card.choose 2) • sigMonomial n 0 S := by
  rw [← euclideanCliffordBasis_eq_monomial, sigTransfer_basis, sigTransferBasis_apply]

@[simp]
theorem sigTransfer_one : sigTransfer n 1 = 1 := by
  have h := sigTransfer_monomial (n := n) ∅
  simpa [sigMonomial, sigMonomialList, cliffordListProd] using h

@[simp]
theorem sigTransfer_gen (i : Fin n) :
    sigTransfer n (ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      ι (sigQuadraticForm n 0) (sigVec n 0 i) := by
  have h := sigTransfer_monomial (n := n) {i}
  simpa [sigMonomial, sigMonomialList, cliffordListProd] using h

/-- The sign arithmetic of the twisted rules: `(−1)^{C(|S ∆ {i}|,2) + [i ∈ S]} =
(−1)^{C(|S|,2) + |S|}`. -/
theorem neg_one_pow_choose_symmDiff (S : Finset (Fin n)) (i : Fin n) :
    (-1 : ℝ) ^ (S ∆ {i}).card.choose 2 * (-1) ^ (if i ∈ S then 1 else 0) =
      (-1) ^ S.card.choose 2 * (-1) ^ S.card := by
  rw [symmDiff_singleton_eq]
  split_ifs with hi
  · obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by
      have := card_pos.2 ⟨i, hi⟩; omega⟩
    rw [card_erase_of_mem hi, hk, Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right,
      pow_add, pow_add, pow_succ]
    have h2 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℝ) ^ k.choose 2 * h2
  · rw [card_insert_of_notMem hi, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
    ring

/-- **`ψ(eⱼa) = eⱼψ(â)`**: the twisted left rule of the transfer. -/
theorem sigTransfer_gen_mul (i : Fin n) (a : EuclideanCliffordAlgebra n) :
    sigTransfer n (ι (euclideanQuadraticForm n) (standardBasisVector i) * a) =
      ι (sigQuadraticForm n 0) (sigVec n 0 i) * sigTransfer n (involute a) := by
  have h : (sigTransfer n).toLinearMap ∘ₗ
      LinearMap.mulLeft ℝ (ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      LinearMap.mulLeft ℝ (ι (sigQuadraticForm n 0) (sigVec n 0 i)) ∘ₗ
        (sigTransfer n).toLinearMap ∘ₗ involute.toLinearMap := by
    refine (euclideanCliffordBasis n).ext fun S => ?_
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, euclideanCliffordBasis_eq_monomial,
      gen_mul_euclideanCliffordMonomial, involute_euclideanCliffordMonomial, map_smul,
      sigTransfer_monomial, sigGen_mul_sigMonomial_symmDiff,
      sigQuadraticForm_sigVec_zero, ite_self, mul_one, smul_smul]
    congr 1
    rw [pow_add]
    linear_combination (-1 : ℝ) ^ (S.filter (· < i)).card * neg_one_pow_choose_symmDiff S i
  exact LinearMap.congr_fun h a

/-- **`ψ(aeⱼ) = ψ(â)eⱼ`**: the twisted right rule of the transfer. -/
theorem sigTransfer_mul_gen (i : Fin n) (a : EuclideanCliffordAlgebra n) :
    sigTransfer n (a * ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      sigTransfer n (involute a) * ι (sigQuadraticForm n 0) (sigVec n 0 i) := by
  have h : (sigTransfer n).toLinearMap ∘ₗ
      LinearMap.mulRight ℝ (ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      LinearMap.mulRight ℝ (ι (sigQuadraticForm n 0) (sigVec n 0 i)) ∘ₗ
        (sigTransfer n).toLinearMap ∘ₗ involute.toLinearMap := by
    refine (euclideanCliffordBasis n).ext fun S => ?_
    have hc := sigGen_mul_sigMonomial (p := n) (q := 0) i S
    have hcomm : sigMonomial n 0 S * ι (sigQuadraticForm n 0) (sigVec n 0 i) =
        ((-1 : ℝ) ^ (S.erase i).card) • (ι (sigQuadraticForm n 0) (sigVec n 0 i) *
          sigMonomial n 0 S) := by
      rw [hc, smul_smul, ← pow_add, ← two_mul, pow_mul]; norm_num
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, euclideanCliffordBasis_eq_monomial,
      euclideanCliffordMonomial_mul_gen, involute_euclideanCliffordMonomial, map_smul,
      sigTransfer_monomial, hcomm, sigGen_mul_sigMonomial_symmDiff,
      sigQuadraticForm_sigVec_zero, ite_self, mul_one, smul_smul]
    congr 1
    rw [card_erase_eq_card_filter_lt_add, pow_add]
    have h2 : ((-1 : ℝ) ^ (S.filter (· < i)).card) * (-1) ^ (S.filter (· < i)).card = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-1 : ℝ) ^ (S.filter (i < ·)).card * neg_one_pow_choose_symmDiff S i -
      (-1 : ℝ) ^ (S.filter (i < ·)).card * (-1) ^ S.card.choose 2 * (-1) ^ S.card * h2
  exact LinearMap.congr_fun h a

end CliffordAnalysis
