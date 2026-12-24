/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.MoisilTheodorescoPotentials
public import CliffordAnalysis.Ball.HarmonicOrthonormalBasis

/-!
# Generalized Moisil–Théodoresco systems in `ℝ³` and `ℝ⁴`

[Del10, §5, pp. 162–166]: dimensions and bases of `MT⁺(4; k; Cl^{(r,p,q)}_{0,4})`, `r` even.

* `finrank_homogeneousHarmonic_inf_coordFilter` — `dim (H(n; k) ⊗ span{e_A : p A}) =
  #{A : p A} · dim H(n; k)`;
* `finrank_gmtMonogenic_even` — the even part of the homogeneous monogenics of degree `k` has half
  their dimension, `2^{n−1} C(n + k − 2, k)`: right multiplication by `e₀` exchanges it with the odd
  part; so `dim MT⁺(3; k; Cl⁺_{0,3}) = 4(k + 1)` and **Theorem 5.1 (i)**,
  `dim MT⁺(4; k; Cl⁺_{0,4}) = 4(k + 1)(k + 2)`;
* `gmtMonogenic_one_eq_vectorMonogenic` — the vector-valued homogeneous monogenics, whose dimension
  is `dim H(n; k + 1)` ([Del07, (2.1)]);
* **Theorem 5.2 (ii), 5.3 (ii)**: `dim MT⁺(4; k; Cl^{(2)} ⊕ Cl^{(4)}) =
  dim MT⁺(4; k; Cl^{(0)} ⊕ Cl^{(2)}) = (k + 1)(3k + 7)`, by rank–nullity for `D̄ₓ`, onto by
  Proposition 4.5 (i), with kernel the bivector-valued monogenics of `ℝ³`;
* **Theorems 5.1 (ii), 5.2 (i), 5.3 (i)**: the bases `D̄ₓH̃_{k+1} ∪ B_k e_M`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ### Clifford-valued harmonics with coefficients in a filter -/

section Filtered

variable {n : ℕ}

private theorem cliffordPolynomialCoordinate_sum_tmul {p : Finset (Fin n) → Prop} [DecidablePred p]
    (h : {A : Finset (Fin n) // p A} → MvPolynomial (Fin n) ℝ) (B : Finset (Fin n)) :
    cliffordPolynomialCoordinate n (∑ A, euclideanCliffordBasis n A.1 ⊗ₜ[ℝ] h A) B =
      if hB : p B then h ⟨B, hB⟩ else 0 := by
  rw [map_sum, Finset.sum_apply]
  simp only [cliffordPolynomialCoordinate_tmul, euclideanCliffordCoordinateEquiv_basis_apply,
    ite_smul, one_smul, zero_smul]
  split_ifs with hB
  · rw [sum_eq_single ⟨B, hB⟩]
    · simp
    · intro A _ hA; simp [show A.1 ≠ B from fun h => hA (Subtype.ext h)]
    · simp
  · exact sum_eq_zero fun A _ => by simp [show A.1 ≠ B from fun h => hB (h ▸ A.2)]

/-- **`dim (H(n; k) ⊗ span{e_A : p A}) = #{A : p A} · dim H(n; k)`**. -/
theorem finrank_homogeneousHarmonic_inf_coordFilter (k : ℕ) (p : Finset (Fin n) → Prop)
    [DecidablePred p] :
    Module.finrank ℝ (homogeneousHarmonicSubmodule n k ⊓ coordFilterPolynomials p :
      Submodule ℝ (CliffordPolynomial n)) =
      (univ.filter p).card * Module.finrank ℝ (scalarHarmonicSubmodule n k) := by
  let φ : ({A : Finset (Fin n) // p A} → scalarHarmonicSubmodule n k) →ₗ[ℝ] CliffordPolynomial n :=
    ∑ A : {A : Finset (Fin n) // p A}, (TensorProduct.mk ℝ _ _ (euclideanCliffordBasis n A.1)) ∘ₗ
      (scalarHarmonicSubmodule n k).subtype ∘ₗ LinearMap.proj A
  have hφ : ∀ h, φ h = ∑ A, euclideanCliffordBasis n A.1 ⊗ₜ[ℝ] (h A : MvPolynomial (Fin n) ℝ) :=
    fun h => by simp [φ]
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro h h0
    funext A
    have := congrArg (fun P => cliffordPolynomialCoordinate n P A.1) h0
    simp only [hφ, map_zero, Pi.zero_apply] at this
    rw [cliffordPolynomialCoordinate_sum_tmul (fun A => (h A : MvPolynomial (Fin n) ℝ))] at this
    exact Subtype.ext (by simpa [A.2] using this)
  have hrange : LinearMap.range φ = homogeneousHarmonicSubmodule n k ⊓ coordFilterPolynomials p := by
    apply le_antisymm
    · rintro _ ⟨h, rfl⟩
      rw [hφ]
      refine Submodule.sum_mem _ fun A _ => Submodule.mem_inf.2 ⟨(mem_homogeneousHarmonicSubmodule _).2
        ⟨CliffordPolynomial.tmul_mem_homogeneous _ ((mem_scalarHarmonicSubmodule _).1 (h A).2).1, ?_⟩,
          ?_⟩
      · rw [PolynomialHarmonic,
          show euclideanCliffordBasis n A.1 ⊗ₜ[ℝ] (h A : MvPolynomial (Fin n) ℝ)
          = CliffordPolynomial.tmul _ _ from rfl, polynomialLaplacian_tmul,
          ((mem_scalarHarmonicSubmodule _).1 (h A).2).2, CliffordPolynomial.tmul,
          TensorProduct.tmul_zero]
      · rw [mem_coordFilterPolynomials, polyCoeffMap_tmul, euclideanCliffordBasis_eq_monomial,
          cliffordCoordFilter_monomial]
        simp [A.2]
    · intro P hP
      obtain ⟨hPh, hPp⟩ := Submodule.mem_inf.1 hP
      rw [mem_homogeneousHarmonicSubmodule] at hPh
      refine ⟨fun A => ⟨cliffordPolynomialCoordinate n P A.1, (mem_scalarHarmonicSubmodule _).2
        ⟨isHomogeneous_cliffordPolynomialCoordinate hPh.1 A.1, by
          rw [ScalarHarmonic, ← cliffordPolynomialCoordinate_polynomialLaplacian,
            show polynomialLaplacian P = 0 from hPh.2, map_zero, Pi.zero_apply]⟩⟩, ?_⟩
      rw [hφ]
      conv_rhs => rw [← sum_tmul_cliffordPolynomialCoordinate P]
      rw [← sum_subtype (univ.filter p) (by simp) (fun A => euclideanCliffordBasis n A ⊗ₜ[ℝ]
        cliffordPolynomialCoordinate n P A)]
      refine (sum_subset (subset_univ _) fun A _ hA => ?_).trans ?_
      · have : ¬p A := by simpa using hA
        have hc := cliffordPolynomialCoordinate_polyCoeffMap_filter p P A
        rw [show polyCoeffMap (cliffordCoordFilter p) P = P from hPp] at hc
        simp only [this, ite_false] at hc
        rw [hc, TensorProduct.tmul_zero]
      · rfl
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype, sum_const,
    card_univ, smul_eq_mul, Fintype.card_subtype]

end Filtered

/-! ### Right multiplication by an invertible monomial -/

section RightMul

variable {n : ℕ}

private theorem polynomialRightMul_mem_homogeneousMonogenic (a : EuclideanCliffordAlgebra n)
    {k : ℕ} {P : CliffordPolynomial n} (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    polynomialRightMul a P ∈ homogeneousMonogenicSubmodule n k := by
  obtain ⟨hk, hD⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  refine (mem_homogeneousMonogenicSubmodule _).2 ⟨polyCoeffMap_mem_homogeneous _ hk, ?_⟩
  rw [PolynomialMonogenic, ← polynomialRightMul_polynomialDirac, show polynomialDirac P = 0 from hD,
    map_zero]

private theorem polynomialRightMul_monomial_mem_inf {G G' : ℕ → Prop} [DecidablePred G]
    [DecidablePred G'] (T : Finset (Fin n)) (h : ∀ B : Finset (Fin n), G B.card →
      G' (symmDiff B T).card) {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k ⊓ coordFilterPolynomials fun A => G A.card) :
    polynomialRightMul (euclideanCliffordMonomial n T) P ∈
      homogeneousMonogenicSubmodule n k ⊓ coordFilterPolynomials fun A => G' A.card :=
  Submodule.mem_inf.2 ⟨polynomialRightMul_mem_homogeneousMonogenic _ (Submodule.mem_inf.1 hP).1,
    polynomialRightMul_monomial_mem_coordFilter T h (Submodule.mem_inf.1 hP).2⟩

private theorem polynomialRightMul_monomial_injective (T : Finset (Fin n)) :
    Function.Injective (polynomialRightMul (euclideanCliffordMonomial n T)) := by
  intro P Q h
  have h2 := congrArg (polynomialRightMul (euclideanCliffordMonomial n T)) h
  have hsq : ∀ R : CliffordPolynomial n, polynomialRightMul (euclideanCliffordMonomial n T)
      (polynomialRightMul (euclideanCliffordMonomial n T) R) =
        ((-1 : ℝ) ^ (T.card + T.card.choose 2)) • R := fun R => by
    induction R using TensorProduct.inductionOn with
    | tmul a q =>
        change polynomialRightMul _ (polynomialRightMul _ (CliffordPolynomial.tmul a q)) = _
        rw [polynomialRightMul_tmul, polynomialRightMul_tmul, mul_assoc,
          euclideanCliffordMonomial_mul_self, mul_smul_comm, mul_one, CliffordPolynomial.tmul,
          ← TensorProduct.smul_tmul']
    | add R S hR hS => rw [map_add, map_add, hR, hS, smul_add]
  rw [hsq, hsq] at h2
  exact smul_right_injective _ (pow_ne_zero _ (by norm_num)) h2

/-- **Duality by right multiplication**: a monomial `e_T` with `G'(#(B ∆ T))` for `G(#B)` and back
gives `dim (M⁺(n; k) ∩ Cl^G) = dim (M⁺(n; k) ∩ Cl^{G'})`. -/
theorem finrank_homogeneousMonogenic_inf_eq_of_monomial {G G' : ℕ → Prop} [DecidablePred G]
    [DecidablePred G'] (T : Finset (Fin n)) (h : ∀ B : Finset (Fin n), G B.card →
      G' (symmDiff B T).card) (h' : ∀ B : Finset (Fin n), G' B.card → G (symmDiff B T).card)
    (k : ℕ) :
    Module.finrank ℝ (homogeneousMonogenicSubmodule n k ⊓ coordFilterPolynomials fun A => G A.card :
      Submodule ℝ (CliffordPolynomial n)) =
      Module.finrank ℝ (homogeneousMonogenicSubmodule n k ⊓ coordFilterPolynomials fun A =>
        G' A.card : Submodule ℝ (CliffordPolynomial n)) := by
  let R := polynomialRightMul (euclideanCliffordMonomial n T)
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective
    (f := (R.restrict fun P hP => polynomialRightMul_monomial_mem_inf T h hP)) ?_)
    (LinearMap.finrank_le_finrank_of_injective
    (f := (R.restrict fun P hP => polynomialRightMul_monomial_mem_inf T h' hP)) ?_) <;>
  · intro P Q hPQ
    exact Subtype.ext (polynomialRightMul_monomial_injective T (congrArg Subtype.val hPQ))

private theorem card_symmDiff_singleton (B : Finset (Fin n)) (i : Fin n) :
    (symmDiff B {i}).card = if i ∈ B then B.card - 1 else B.card + 1 := by
  split_ifs with h
  · rw [show symmDiff B {i} = B.erase i by ext x; by_cases hx : x = i <;> simp [mem_symmDiff, hx, h],
      card_erase_of_mem h]
  · rw [show symmDiff B {i} = insert i B by ext x; by_cases hx : x = i <;> simp [mem_symmDiff, hx, h],
      card_insert_of_notMem h]

/-- **The even part has half the dimension**: right multiplication by `e₀` exchanges the even and
the odd homogeneous monogenics, `dim = 2^{n−1} C(n + k − 2, k)`. -/
theorem finrank_homogeneousMonogenic_inf_even (hn : 0 < n) (k : ℕ) :
    Module.finrank ℝ (homogeneousMonogenicSubmodule n k ⊓
      coordFilterPolynomials fun A : Finset (Fin n) => Even A.card :
        Submodule ℝ (CliffordPolynomial n)) = 2 ^ (n - 1) * (n + k - 2).choose k := by
  set E := homogeneousMonogenicSubmodule n k ⊓
    coordFilterPolynomials fun A : Finset (Fin n) => Even A.card
  set O := homogeneousMonogenicSubmodule n k ⊓
    coordFilterPolynomials fun A : Finset (Fin n) => Odd A.card
  have hEO : Module.finrank ℝ E = Module.finrank ℝ O :=
    finrank_homogeneousMonogenic_inf_eq_of_monomial {⟨0, hn⟩}
      (fun B hB => by
        rw [card_symmDiff_singleton]
        split_ifs with h0
        · obtain ⟨j, hj⟩ := hB
          exact ⟨j - 1, by have := card_pos.2 ⟨_, h0⟩; omega⟩
        · exact hB.add_one)
      (fun B hB => by
        rw [card_symmDiff_singleton]
        split_ifs with h0
        · obtain ⟨j, hj⟩ := hB
          exact ⟨j, by omega⟩
        · obtain ⟨j, hj⟩ := hB
          exact ⟨j + 1, by omega⟩) k
  have hsup : E ⊔ O = homogeneousMonogenicSubmodule n k := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun P hP => ?_
    obtain ⟨hdec, hD⟩ := polynomialDirac_eq_zero_iff_even_odd P
    obtain ⟨hk, hPD⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
    obtain ⟨h1, h2⟩ := hD.1 hPD
    rw [hdec]
    exact Submodule.add_mem_sup
      (Submodule.mem_inf.2 ⟨(mem_homogeneousMonogenicSubmodule _).2
        ⟨polyCoeffMap_mem_homogeneous _ hk, h1⟩, polyCoeffMap_cliffordCoordFilter_mem _ P⟩)
      (Submodule.mem_inf.2 ⟨(mem_homogeneousMonogenicSubmodule _).2
        ⟨polyCoeffMap_mem_homogeneous _ hk, h2⟩, polyCoeffMap_cliffordCoordFilter_mem _ P⟩)
  have hinf : E ⊓ O = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    obtain ⟨⟨-, hPE⟩, ⟨-, hPO⟩⟩ := hP
    rw [Submodule.mem_bot, ← show polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin n) =>
      Odd A.card) P = P from hPO]
    exact polyCoeffMap_eq_zero_of_disjoint (fun A h1 h2 => Nat.not_even_iff_odd.2 h2 h1) hPE
  have h := Submodule.finrank_sup_add_finrank_inf_eq E O
  rw [hsup, hinf, finrank_bot, add_zero, ← hEO] at h
  have hM := finrank_homogeneousMonogenic_closedForm hn k
  change Module.finrank ℝ (homogeneousMonogenicSubmodule n k) = _ at hM
  rw [hM] at h
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [pow_succ] at h
  have h' : 2 * Module.finrank ℝ E = 2 * (2 ^ n' * (n' + 1 + k - 2).choose k) := by
    rw [two_mul, ← h]; ring
  omega

end RightMul

/-! ### Vector-valued monogenics -/

/-- The `Cl^{(1)}`-valued homogeneous monogenics are the vector-valued ones of [Del07]. -/
theorem gmtMonogenic_one_eq_vectorMonogenic (n k : ℕ) :
    gmtMonogenicSubmodule n 1 0 0 k = vectorMonogenicSubmodule n k := by
  ext P
  rw [mem_vectorMonogenicSubmodule]
  constructor
  · rintro ⟨hm, hg⟩
    obtain ⟨hk, hD⟩ := (mem_homogeneousMonogenicSubmodule P).1 hm
    refine ⟨⟨fun i => cliffordPolynomialCoordinate n P {i}, fun i =>
      isHomogeneous_cliffordPolynomialCoordinate hk _, ?_⟩, hD⟩
    conv_rhs => rw [← sum_tmul_cliffordPolynomialCoordinate P]
    have hz : ∀ A : Finset (Fin n), A.card ≠ 1 → cliffordPolynomialCoordinate n P A = 0 := by
      intro A hA
      have hc := cliffordPolynomialCoordinate_polyCoeffMap_filter
        (fun A : Finset (Fin n) => IsGMTGrade 1 0 0 A.card) P A
      rw [show polyCoeffMap _ P = P from hg] at hc
      rw [hc]
      simp only [ite_eq_right_iff]
      rintro ⟨j, hj, he⟩
      simp at hj
      exact absurd (by omega) hA
    rw [cliffordVectorField]
    symm
    calc ∑ A, euclideanCliffordBasis n A ⊗ₜ[ℝ] cliffordPolynomialCoordinate n P A
        = ∑ A ∈ univ.image fun i : Fin n => ({i} : Finset (Fin n)),
            euclideanCliffordBasis n A ⊗ₜ[ℝ] cliffordPolynomialCoordinate n P A := by
          refine (sum_subset (subset_univ _) fun A _ hA => ?_).symm
          rw [hz A (fun h1 => hA (by obtain ⟨i, rfl⟩ := card_eq_one.1 h1; simp)),
            TensorProduct.tmul_zero]
      _ = _ := by
          rw [sum_image fun _ _ _ _ h => singleton_injective h]
          refine sum_congr rfl fun i _ => ?_
          rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial_singleton]
          rfl
  · rintro ⟨⟨F, hF, rfl⟩, hD⟩
    refine ⟨(mem_homogeneousMonogenicSubmodule _).2 ⟨Submodule.sum_mem _ fun i _ =>
      CliffordPolynomial.tmul_mem_homogeneous _ (hF i), hD⟩, ?_⟩
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [gmtPolynomials, mem_coordFilterPolynomials, CliffordPolynomial.tmul, polyCoeffMap_tmul,
      euclideanCliffordGenerator, ← euclideanCliffordMonomial_singleton,
      cliffordCoordFilter_monomial]
    simp [IsGMTGrade]

/-! ### Harmonic dimensions in `ℝ³` and `ℝ⁴` -/

/-- **`dim H(4; k) = (k + 1)²`** [Del10, §5.2.1, p. 164]. -/
theorem finrank_scalarHarmonicSubmodule_four (k : ℕ) :
    Module.finrank ℝ (scalarHarmonicSubmodule 4 k) = (k + 1) ^ 2 := by
  rcases k with _ | k
  · exact finrank_scalarHarmonic_degree_zero (by norm_num)
  · have h := finrank_scalarHarmonic_succ_eq_factorial (m := 3) (by norm_num) k
    rw [show 3 + k - 1 = k + 2 by omega, Nat.factorial_succ (k + 1)] at h
    have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    have : (Module.finrank ℝ (scalarHarmonicSubmodule (3 + 1) (k + 1)) : ℝ) =
        ((k + 1 + 1) ^ 2 : ℕ) := by
      rw [h]; push_cast; field_simp; norm_num; ring
    exact_mod_cast this

/-- `dim H(3; k + 1) = 2k + 3`. -/
private theorem finrank_scalarHarmonicSubmodule_three_succ (k : ℕ) :
    Module.finrank ℝ (scalarHarmonicSubmodule 3 (k + 1)) = 2 * k + 3 := by
  have h := finrank_scalarHarmonic_succ_eq_factorial (m := 2) (by norm_num) k
  rw [show 2 + k - 1 = k + 1 by omega] at h
  have hf : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
  have : (Module.finrank ℝ (scalarHarmonicSubmodule (2 + 1) (k + 1)) : ℝ) = ((2 * k + 3 : ℕ)) := by
    rw [h]; push_cast; field_simp; ring
  exact_mod_cast this

/-! ### The dimensions of §5 -/

theorem harmonicGMTSubmodule_eq_inf_coordFilter (m : ℕ) (c : ℤ) (p q k : ℕ) :
    harmonicGMTSubmodule m c p q k = homogeneousHarmonicSubmodule (m + 1) k ⊓
      coordFilterPolynomials fun A : Finset (Fin (m + 1)) =>
        (0 : Fin (m + 1)) ∉ A ∧ IsGMTGrade c p q A.card := by
  ext P
  rw [mem_harmonicGMTSubmodule, Submodule.mem_inf, mem_coordFilter_and]
  rfl

private theorem gmtMonogenicSubmodule_zero_eq_even {n q : ℕ} (h : n ≤ 2 * q + 1) (k : ℕ) :
    gmtMonogenicSubmodule n 0 0 q k = homogeneousMonogenicSubmodule n k ⊓
      coordFilterPolynomials fun A : Finset (Fin n) => Even A.card := by
  rw [gmtMonogenicSubmodule, gmtPolynomials_zero_eq_even h]

/-- **`dim MT⁺(3; k; Cl⁺_{0,3}) = 4(k + 1)`** [Del10, §5.1, p. 163, from [Del09]]. -/
theorem finrank_gmtMonogenic_three_even (k : ℕ) :
    Module.finrank ℝ (gmtMonogenicSubmodule 3 0 0 1 k) = 4 * (k + 1) := by
  rw [gmtMonogenicSubmodule_zero_eq_even (by norm_num), finrank_homogeneousMonogenic_inf_even
    (by norm_num), show 3 + k - 2 = k + 1 by omega, Nat.choose_succ_self_right]
  norm_num

/-- **[Del10, Theorem 5.1 (i)]**: `dim MT⁺(4; k; Cl⁺_{0,4}) = 4(k + 1)(k + 2)`. -/
theorem finrank_gmtMonogenic_four_even (k : ℕ) :
    Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 0 0 2 k) = 4 * (k + 1) * (k + 2) := by
  rw [gmtMonogenicSubmodule_zero_eq_even (by norm_num), finrank_homogeneousMonogenic_inf_even
    (by norm_num), show 4 + k - 2 = k + 2 by omega,
    Nat.choose_symm_of_eq_add (n := k + 2) (a := k) (b := 2) rfl]
  have h2 : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
    rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (k + 2)).two_dvd]
    rfl
  norm_num
  nlinarith [h2]

/-- **[DLS11, Lemma 2, (5)]**: for `m ≥ 2`, `MT^{(0,0,[m/2])}_k = M⁺_k` and its dimension is
`c(k, m) = 2^{m−1} C(k + m − 2, m − 2)`. -/
theorem finrank_gmtMonogenic_even {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    gmtMonogenicSubmodule m 0 0 (m / 2) k = homogeneousMonogenicSubmodule m k ⊓
        coordFilterPolynomials (fun A : Finset (Fin m) => Even A.card) ∧
      Module.finrank ℝ (gmtMonogenicSubmodule m 0 0 (m / 2) k) =
        2 ^ (m - 1) * (k + m - 2).choose (m - 2) := by
  rw [gmtMonogenicSubmodule_zero_eq_even (by omega), finrank_homogeneousMonogenic_inf_even
    (by omega), show m + k - 2 = k + (m - 2) by omega, show k + m - 2 = k + (m - 2) by omega,
    Nat.choose_symm_add]
  exact ⟨rfl, rfl⟩

/-- **`dim H(4; k; Cl⁺_{0,3}) = 4(k + 1)²`** [Del10, §5.2.1, p. 164]. -/
theorem finrank_harmonicGMT_three_even (k : ℕ) :
    Module.finrank ℝ (harmonicGMTSubmodule 3 0 0 1 k) = 4 * (k + 1) ^ 2 := by
  rw [harmonicGMTSubmodule_eq_inf_coordFilter, finrank_homogeneousHarmonic_inf_coordFilter,
    finrank_scalarHarmonicSubmodule_four]
  congr 1

/-- `dim H(4; k; Cl^{(2)}_{0,3}) = 3(k + 1)²`. -/
private theorem finrank_harmonicGMT_three_bivector (k : ℕ) :
    Module.finrank ℝ (harmonicGMTSubmodule 3 2 0 1 k) = 3 * (k + 1) ^ 2 := by
  rw [harmonicGMTSubmodule_eq_inf_coordFilter, finrank_homogeneousHarmonic_inf_coordFilter,
    finrank_scalarHarmonicSubmodule_four]
  congr 1

/-- **[Del10, §5.2.1, Remark (2)]**: `dim {H ∈ H(4; k + 1; Cl⁺_{0,3}) : D̄ₓH = 0} = 4(k + 2)`. -/
theorem finrank_harmonicGMT_three_even_inf_ker (k : ℕ) :
    Module.finrank ℝ (harmonicGMTSubmodule 3 0 0 1 (k + 1) ⊓ LinearMap.ker (conjCauchyRiemann 3) :
      Submodule ℝ (CliffordPolynomial (3 + 1))) = 4 * (k + 2) := by
  rw [finrank_harmonicGMT_inf_ker_conjCauchyRiemann, finrank_gmtMonogenic_three_even]

/-- The bivector-valued homogeneous monogenics of `ℝ³` have dimension `2k + 3`: right multiplication
by `e₁e₂e₃` carries them onto the vector-valued ones. -/
private theorem finrank_gmtMonogenic_three_bivector (k : ℕ) :
    Module.finrank ℝ (gmtMonogenicSubmodule 3 2 0 1 k) = 2 * k + 3 := by
  have h := finrank_homogeneousMonogenic_inf_eq_of_monomial (n := 3) univ
    (G := IsGMTGrade 2 0 1) (G' := IsGMTGrade 1 0 0)
    (fun B ⟨j, hj, he⟩ => ⟨0, by simp, by
      rw [card_symmDiff_univ]; have := B.card_le_univ; simp at this hj; push_cast; omega⟩)
    (fun B ⟨j, hj, he⟩ => ⟨0, by simp, by
      rw [card_symmDiff_univ]; have := B.card_le_univ; simp at this hj; push_cast; omega⟩) k
  change Module.finrank ℝ (gmtMonogenicSubmodule 3 2 0 1 k) =
    Module.finrank ℝ (gmtMonogenicSubmodule 3 1 0 0 k) at h
  rw [h, gmtMonogenic_one_eq_vectorMonogenic, ← (scalarHarmonicEquivVectorMonogenic 3 k).finrank_eq,
    finrank_scalarHarmonicSubmodule_three_succ]

/-- **[Del10, Theorem 5.2 (ii)]**: for `k ≥ 1`, `dim MT⁺(4; k; Cl^{(2)}_{0,4} ⊕ Cl^{(4)}_{0,4}) =
(k + 1)(3k + 7)`: `D̄ₓ` maps `H(4; k + 1; Cl^{(2)}_{0,3})`, of dimension `3(k + 2)²`, onto it
(Proposition 4.5 (i)), with kernel the bivector-valued monogenics of `ℝ³` of degree `k + 1`. -/
theorem finrank_gmtMonogenic_four_bivector {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 2 0 1 k) = (k + 1) * (3 * k + 7) := by
  set D := harmonicGMTSubmodule 3 2 0 1 (k + 1)
  set g := (conjCauchyRiemann 3).domRestrict D
  have hrange : LinearMap.range g = gmtMonogenicSubmodule (3 + 1) 2 0 1 k := by
    apply le_antisymm
    · rintro _ ⟨L, rfl⟩
      exact (conjCauchyRiemann_mem_gmtMonogenic (r := 2) (p := 0) (q := 1)
        ((harmonicPlusGMTSubmodule_eq_of_le (m := 3) (r := 2) (p := 0) (q := 1) (k := k + 1)
          (by norm_num)).symm ▸ L.2)).2
    · intro W hW
      obtain ⟨L, hL, hLW⟩ := conjCauchyRiemann_surjective_of_le (m := 3) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) hk hW
      exact ⟨⟨L, hL⟩, hLW⟩
  have hker : Module.finrank ℝ (LinearMap.ker g) = 2 * (k + 1) + 3 := by
    rw [← finrank_gmtMonogenic_three_bivector, ← finrank_harmonicGMT_inf_ker_conjCauchyRiemann,
      ← Submodule.map_comap_subtype, ← LinearMap.ker_domRestrict]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ D.injective_subtype _))
  have : FiniteDimensional ℝ D := FiniteDimensional.of_finrank_pos (K := ℝ) (V := ↥D) (by
    rw [finrank_harmonicGMT_three_bivector]; positivity)
  have h := LinearMap.finrank_range_add_finrank_ker (K := ℝ) (V := ↥D)
    (V₂ := CliffordPolynomial (3 + 1)) g
  rw [hrange, hker, finrank_harmonicGMT_three_bivector] at h
  nlinarith [h]

/-- **[Del10, §5.2.3]**: `Cl^{(0)}_{0,4} ⊕ Cl^{(2)}_{0,4} = (Cl^{(2)}_{0,4} ⊕ Cl^{(4)}_{0,4}) e_M`:
right multiplication by `e_M = e₀e₁e₂e₃` carries `MT⁺(4; k; Cl^{(2)} ⊕ Cl^{(4)})` onto
`MT⁺(4; k; Cl^{(0)} ⊕ Cl^{(2)})`. -/
theorem polynomialRightMul_pseudoscalar_mem_gmtMonogenic_four {k : ℕ}
    {W : CliffordPolynomial (3 + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (3 + 1) 2 0 1 k) :
    polynomialRightMul (pseudoscalar 3) W ∈ gmtMonogenicSubmodule (3 + 1) 0 0 1 k :=
  polynomialRightMul_monomial_mem_inf (n := 3 + 1) univ (G := IsGMTGrade 2 0 1)
    (G' := IsGMTGrade 0 0 1) (fun B ⟨j, hj, he⟩ => ⟨1 - j, by simp only [mem_Icc] at hj ⊢; omega, by
      rw [card_symmDiff_univ]; have := B.card_le_univ; simp at this hj; omega⟩) hW

theorem polynomialRightMul_pseudoscalar_mem_gmtMonogenic_four' {k : ℕ}
    {W : CliffordPolynomial (3 + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (3 + 1) 0 0 1 k) :
    polynomialRightMul (pseudoscalar 3) W ∈ gmtMonogenicSubmodule (3 + 1) 2 0 1 k :=
  polynomialRightMul_monomial_mem_inf (n := 3 + 1) univ (G := IsGMTGrade 0 0 1)
    (G' := IsGMTGrade 2 0 1) (fun B ⟨j, hj, he⟩ => ⟨1 - j, by simp only [mem_Icc] at hj ⊢; omega, by
      rw [card_symmDiff_univ]; have := B.card_le_univ; simp at this hj; omega⟩) hW

private theorem finiteDimensional_gmtMonogenicSubmodule {n : ℕ} (hn : 2 ≤ n) (c : ℤ) (p q k : ℕ) :
    FiniteDimensional ℝ (gmtMonogenicSubmodule n c p q k) := by
  have : FiniteDimensional ℝ (homogeneousMonogenicSubmodule n k) :=
    Module.finite_of_finrank_pos (by
      rw [finrank_homogeneousMonogenic_closedForm (by omega : 0 < n) k]
      exact Nat.mul_pos (by positivity) (Nat.choose_pos (by omega)))
  exact Submodule.finiteDimensional_of_le inf_le_left

/-- **[Del10, Theorem 5.3 (ii)]**: for `k ≥ 1`, `dim MT⁺(4; k; Cl^{(0)}_{0,4} ⊕ Cl^{(2)}_{0,4}) =
(k + 1)(3k + 7)`. -/
theorem finrank_gmtMonogenic_four_scalarBivector {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 0 0 1 k) = (k + 1) * (3 * k + 7) := by
  rw [← finrank_gmtMonogenic_four_bivector hk]
  have := finiteDimensional_gmtMonogenicSubmodule (by norm_num : 2 ≤ 3 + 1) 0 0 1 k
  have := finiteDimensional_gmtMonogenicSubmodule (by norm_num : 2 ≤ 3 + 1) 2 0 1 k
  refine le_antisymm (LinearMap.finrank_le_finrank_of_injective
    (f := (polynomialRightMul (pseudoscalar 3)).restrict fun _ hW =>
      polynomialRightMul_pseudoscalar_mem_gmtMonogenic_four' hW) ?_)
    (LinearMap.finrank_le_finrank_of_injective
    (f := (polynomialRightMul (pseudoscalar 3)).restrict fun _ hW =>
      polynomialRightMul_pseudoscalar_mem_gmtMonogenic_four hW) ?_) <;>
  · intro P Q hPQ
    exact Subtype.ext (polynomialRightMul_monomial_injective univ (congrArg Subtype.val hPQ))

/-! ### The bases of §5.2 -/

local notation "ι₃" => polyEmbed (Fin.succEmb 3)

/-- `D̄ₓ` commutes with right multiplication. -/
private theorem conjCauchyRiemann_polynomialRightMul {m : ℕ} (a : EuclideanCliffordAlgebra (m + 1))
    (P : CliffordPolynomial (m + 1)) :
    conjCauchyRiemann m (polynomialRightMul a P) = polynomialRightMul a (conjCauchyRiemann m P) := by
  have hp : ∀ i (Q : CliffordPolynomial (m + 1)),
      polyPartial i (polynomialRightMul a Q) = polynomialRightMul a (polyPartial i Q) := fun i Q =>
    (LinearMap.congr_fun (polyCoeffMap_mul_polyPartial (LinearMap.mulRight ℝ a) i) Q).symm
  have hd : diracOn (spatialIndices m) (polynomialRightMul a P) =
      polynomialRightMul a (diracOn (spatialIndices m) P) := by
    simp only [diracOn, LinearMap.sum_apply, map_sum, mul_apply_eq_comp, polyCoeffMap_mulLeft, hp,
      polynomialRightMul_smul]
  rw [conjCauchyRiemann_apply, conjCauchyRiemann_apply, hp, hd, map_add,
    polynomialRightMul_smul, map_neg]

private theorem polynomialDirac_polyEmbed (b : CliffordPolynomial 3) :
    polynomialDirac (ι₃ b) = ι₃ (polynomialDirac b) := by
  rw [polynomialDirac_eq_genZero_add, polyPartial_zero_polyEmbed, smul_zero, zero_add,
    diracOn_polyEmbed]

/-- **The linear independence behind Theorems 5.1–5.3**: for independent `S_j`, `∂₀S̃_j = S_j`,
nonzero multiples `c_l e_{A_l}` of distinct monomials without `e₀`, and independent `B_b` on `ℝ³`,
the `D̄ₓ(S̃_j c_l e_{A_l})` and `B_b e_M` are independent: the `Cl_{0,3}`-part of the former is
`S_j c_l e_{A_l}`, that of the latter `0`. -/
theorem linearIndependent_conjCauchyRiemann_sum {ι κ ν : Type*} [Fintype ι] [Fintype κ]
    [Fintype ν] {S St : ι → MvPolynomial (Fin (3 + 1)) ℝ} (hS : LinearIndependent ℝ S)
    (hSt : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) {A : κ → Finset (Fin (3 + 1))}
    (hA : Function.Injective A) (h0 : ∀ l, (0 : Fin (3 + 1)) ∉ A l) {c : κ → ℝ} (hc : ∀ l, c l ≠ 0)
    {B : ν → CliffordPolynomial 3} (hB : LinearIndependent ℝ B) :
    LinearIndependent ℝ (Sum.elim
      (fun jl : ι × κ => conjCauchyRiemann 3 (CliffordPolynomial.tmul
        (c jl.2 • euclideanCliffordMonomial (3 + 1) (A jl.2)) (St jl.1)))
      (fun b => polynomialRightMul (pseudoscalar 3) (ι₃ (B b)))) := by
  set Pr := polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (3 + 1)) => (0 : Fin (3 + 1)) ∉ A)
  have hT : ∀ l (p : MvPolynomial (Fin (3 + 1)) ℝ),
      CliffordPolynomial.tmul (c l • euclideanCliffordMonomial (3 + 1) (A l)) p ∈
        spatialCoeffPolynomials 3 := fun l p => by
    rw [spatialCoeffPolynomials, mem_coordFilterPolynomials, CliffordPolynomial.tmul,
      polyCoeffMap_tmul, map_smul, cliffordCoordFilter_monomial]
    simp [h0 l]
  have hv : ∀ jl : ι × κ, Pr (conjCauchyRiemann 3 (CliffordPolynomial.tmul
      (c jl.2 • euclideanCliffordMonomial (3 + 1) (A jl.2)) (St jl.1))) =
        CliffordPolynomial.tmul (c jl.2 • euclideanCliffordMonomial (3 + 1) (A jl.2)) (S jl.1) := by
    intro jl
    rw [conjCauchyRiemann_apply, map_add, filter_notMem_conjE0_smul
      (neg_mem (diracOn_mem_spatial (hT _ _))), add_zero,
      show Pr _ = _ from polyPartial_mem_coordFilterPolynomials 0 (hT jl.2 (St jl.1))]
    rw [CliffordPolynomial.tmul, polyPartial_tmul, hSt]
    rfl
  have hw : ∀ b, Pr (polynomialRightMul (pseudoscalar 3) (ι₃ (B b))) = 0 := fun b =>
    polyCoeffMap_eq_zero_of_disjoint (p := fun A : Finset (Fin (3 + 1)) => (0 : Fin (3 + 1)) ∈ A)
      (fun _ h1 h2 => h2 h1) (polynomialRightMul_monomial_mem_coordFilter univ
        (p := fun A : Finset (Fin (3 + 1)) => (0 : Fin (3 + 1)) ∉ A) (fun B hB => by
          simp [mem_symmDiff, hB]) (polyEmbed_mem_spatial (B b)))
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sum_type] at hg
  have hX : ∀ jl : ι × κ, g (Sum.inl jl) = 0 := by
    have h1 := congrArg Pr hg
    simp only [map_add, map_sum, map_smul, Sum.elim_inl, Sum.elim_inr, hv, hw, smul_zero,
      sum_const_zero, add_zero, map_zero] at h1
    rintro ⟨j, l⟩
    have h2 := congrArg (fun P => cliffordPolynomialCoordinate (3 + 1) P (A l)) h1
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, CliffordPolynomial.tmul,
      cliffordPolynomialCoordinate_tmul, map_smul, ← euclideanCliffordBasis_eq_monomial,
      euclideanCliffordCoordinateEquiv_basis_apply, smul_eq_mul, map_zero, Pi.zero_apply,
      Fintype.sum_prod_type] at h2
    rw [sum_comm] at h2
    rw [sum_eq_single l (fun l' _ hl' => by
      simp [hA.ne hl']) (by simp)] at h2
    simp only [ite_true, mul_one] at h2
    have h3 := (Fintype.linearIndependent_iff.1 hS) (fun j => g (Sum.inl (j, l)) * c l)
      (by simpa [smul_smul] using h2) j
    exact (mul_eq_zero.1 h3).resolve_right (hc l)
  have hY : ∑ b, g (Sum.inr b) • B b = 0 := by
    simp only [Sum.elim_inl, hX, zero_smul, sum_const_zero, zero_add, Sum.elim_inr] at hg
    apply polyEmbed_injective strictMono_succEmb
    apply polynomialRightMul_monomial_injective (univ : Finset (Fin (3 + 1)))
    simpa [map_sum, map_smul] using hg
  rintro (jl | b)
  · exact hX jl
  · exact (Fintype.linearIndependent_iff.1 hB) _ hY b

local notation "eᵢ" => fun i : Fin (3 + 1) => euclideanCliffordGenerator i

/-- The paper's `{1, e₂e₃, e₃e₁, e₁e₂}`, a basis of `Cl⁺_{0,3}` [Del10, §5.2.1, p. 164]. -/
def evenSpatialFrame : Fin 4 → EuclideanCliffordAlgebra (3 + 1) :=
  ![1, eᵢ 2 * eᵢ 3, eᵢ 3 * eᵢ 1, eᵢ 1 * eᵢ 2]

/-- The paper's `{e₂e₃, e₃e₁, e₁e₂}`, a basis of `Cl^{(2)}_{0,3}` [Del10, §5.2.2, p. 166]. -/
def bivectorSpatialFrame : Fin 3 → EuclideanCliffordAlgebra (3 + 1) :=
  ![eᵢ 2 * eᵢ 3, eᵢ 3 * eᵢ 1, eᵢ 1 * eᵢ 2]

/-- The family `D̄ₓ(S̃_j λ_l) ∪ B_b e_M` of [Del10, Theorems 5.1–5.2]. -/
def mtBasisFamily {ι κ ν : Type*} (lam : κ → EuclideanCliffordAlgebra (3 + 1))
    (St : ι → MvPolynomial (Fin (3 + 1)) ℝ) (B : ν → CliffordPolynomial 3) :
    ι × κ ⊕ ν → CliffordPolynomial (3 + 1) :=
  Sum.elim (fun jl => conjCauchyRiemann 3 (CliffordPolynomial.tmul (lam jl.2) (St jl.1)))
    (fun b => polynomialRightMul (pseudoscalar 3) (ι₃ (B b)))

private theorem gen_mul_gen_of_lt {a b : Fin (3 + 1)} (h : a < b) :
    eᵢ a * eᵢ b = euclideanCliffordMonomial (3 + 1) {a, b} := by
  rw [euclideanCliffordMonomial_insert_of_lt (by simpa using h) (by simpa using h.ne),
    euclideanCliffordMonomial_singleton]
  rfl

private theorem evenSpatialFrame_eq :
    evenSpatialFrame = fun l => (![1, 1, -1, 1] : Fin 4 → ℝ) l •
      euclideanCliffordMonomial (3 + 1) ((![∅, {2, 3}, {1, 3}, {1, 2}] : Fin 4 → Finset (Fin (3 + 1))) l) := by
  funext l
  fin_cases l
  · simp [evenSpatialFrame]
  · simp [evenSpatialFrame, gen_mul_gen_of_lt (show (2 : Fin (3 + 1)) < 3 by decide)]
  · simp only [evenSpatialFrame]
    simp [← gen_mul_gen_of_lt (show (1 : Fin (3 + 1)) < 3 by decide),
      eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute
        (show (3 : Fin (3 + 1)) ≠ 1 by decide))]
  · simp [evenSpatialFrame, gen_mul_gen_of_lt (show (1 : Fin (3 + 1)) < 2 by decide)]

private theorem bivectorSpatialFrame_eq :
    bivectorSpatialFrame = fun l => (![1, -1, 1] : Fin 3 → ℝ) l •
      euclideanCliffordMonomial (3 + 1) ((![{2, 3}, {1, 3}, {1, 2}] : Fin 3 → Finset (Fin (3 + 1))) l) := by
  funext l
  fin_cases l
  · simp [bivectorSpatialFrame, gen_mul_gen_of_lt (show (2 : Fin (3 + 1)) < 3 by decide)]
  · simp only [bivectorSpatialFrame]
    simp [← gen_mul_gen_of_lt (show (1 : Fin (3 + 1)) < 3 by decide),
      eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute
        (show (3 : Fin (3 + 1)) ≠ 1 by decide))]
  · simp [bivectorSpatialFrame, gen_mul_gen_of_lt (show (1 : Fin (3 + 1)) < 2 by decide)]

private theorem conjCauchyRiemann_tmul_mem {r q k : ℕ} (hrq : 3 ≤ r + 2 * q) {c : ℝ}
    {A : Finset (Fin (3 + 1))} (hA0 : (0 : Fin (3 + 1)) ∉ A) (hAg : IsGMTGrade r 0 q A.card)
    {St : MvPolynomial (Fin (3 + 1)) ℝ} (hSt : St ∈ scalarHarmonicSubmodule (3 + 1) (k + 1)) :
    conjCauchyRiemann 3 (CliffordPolynomial.tmul (c • euclideanCliffordMonomial (3 + 1) A) St) ∈
      gmtMonogenicSubmodule (3 + 1) r 0 q k := by
  refine (conjCauchyRiemann_mem_gmtMonogenic ?_).2
  rw [harmonicPlusGMTSubmodule_eq_of_le hrq, harmonicGMTSubmodule_eq_inf_coordFilter]
  obtain ⟨hk, hΔ⟩ := (mem_scalarHarmonicSubmodule St).1 hSt
  refine Submodule.mem_inf.2 ⟨(mem_homogeneousHarmonicSubmodule _).2
    ⟨CliffordPolynomial.tmul_mem_homogeneous _ hk, ?_⟩, ?_⟩
  · rw [PolynomialHarmonic, polynomialLaplacian_tmul, show scalarLaplacian St = 0 from hΔ,
      CliffordPolynomial.tmul, TensorProduct.tmul_zero]
  · rw [mem_coordFilterPolynomials, CliffordPolynomial.tmul, polyCoeffMap_tmul, map_smul,
      cliffordCoordFilter_monomial]
    simp [hA0, hAg]

private theorem polynomialRightMul_polyEmbed_mem {r q k : ℕ}
    (hG : ∀ s, IsGMTGrade 0 0 1 s → IsGMTGrade r 0 q (3 + 1 - s)) {b : CliffordPolynomial 3}
    (hb : b ∈ gmtMonogenicSubmodule 3 0 0 1 k) :
    polynomialRightMul (pseudoscalar 3) (ι₃ b) ∈ gmtMonogenicSubmodule (3 + 1) r 0 q k := by
  obtain ⟨hbm, hbg⟩ := hb
  obtain ⟨hbk, hbD⟩ := (mem_homogeneousMonogenicSubmodule b).1 hbm
  refine polynomialRightMul_monomial_mem_inf (n := 3 + 1) univ (G := IsGMTGrade 0 0 1)
    (G' := IsGMTGrade r 0 q) (fun B hB => by rw [card_symmDiff_univ]; exact hG _ hB) ?_
  refine Submodule.mem_inf.2 ⟨(mem_homogeneousMonogenicSubmodule _).2
    ⟨polyEmbed_mem_homogeneous hbk, ?_⟩, polyEmbed_mem_coordFilter_card hbg⟩
  rw [PolynomialMonogenic, polynomialDirac_polyEmbed, show polynomialDirac b = 0 from hbD, map_zero]

private theorem span_eq_of_linearIndependent {ι : Type*} [Fintype ι] {n : ℕ}
    {M : Submodule ℝ (CliffordPolynomial n)} [FiniteDimensional ℝ M] {f : ι → CliffordPolynomial n}
    (hf : LinearIndependent ℝ f) (hmem : ∀ i, f i ∈ M)
      (hcard : Fintype.card ι = Module.finrank ℝ M) :
    Submodule.span ℝ (Set.range f) = M :=
  Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (Set.range_subset_iff.2 hmem))
    (by rw [finrank_span_eq_card hf, hcard])

/-- **[Del10, Theorem 5.1 (ii)]**: for a basis `S` of `H(4; k)`, lifts `S̃_j ∈ H(4; k + 1)` with
`∂₀S̃_j = S_j` (the construction (5.3)), and a basis `B` of `MT⁺(3; k; Cl⁺_{0,3})`,
`D̄ₓH̃_{k+1} ∪ B e_M` with `H̃_{k+1} = S̃ ⊗ {1, e₂e₃, e₃e₁, e₁e₂}` is a basis of
`MT⁺(4; k; Cl⁺_{0,4})`; in particular `D̄ₓH̃_{k+1}` is linearly independent [p. 164]. -/
theorem mtBasisFamily_even {ι ν : Type*} [Fintype ι] [Fintype ν] {k : ℕ}
    {S St : ι → MvPolynomial (Fin (3 + 1)) ℝ} (hS : LinearIndependent ℝ S)
    (hSc : Fintype.card ι = Module.finrank ℝ (scalarHarmonicSubmodule (3 + 1) k))
    (hSt : ∀ j, St j ∈ scalarHarmonicSubmodule (3 + 1) (k + 1))
    (hSt0 : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) {B : ν → CliffordPolynomial 3}
    (hB : LinearIndependent ℝ B) (hBm : ∀ b, B b ∈ gmtMonogenicSubmodule 3 0 0 1 k)
    (hBc : Fintype.card ν = Module.finrank ℝ (gmtMonogenicSubmodule 3 0 0 1 k)) :
    LinearIndependent ℝ (mtBasisFamily evenSpatialFrame St B) ∧
      Submodule.span ℝ (Set.range (mtBasisFamily evenSpatialFrame St B)) =
        gmtMonogenicSubmodule (3 + 1) 0 0 2 k := by
  have hli : LinearIndependent ℝ (mtBasisFamily evenSpatialFrame St B) := by
    have hA : Function.Injective
        (![∅, {2, 3}, {1, 3}, {1, 2}] : Fin 4 → Finset (Fin (3 + 1))) := by decide
    have h0 : ∀ l, (0 : Fin (3 + 1)) ∉
        (![∅, {2, 3}, {1, 3}, {1, 2}] : Fin 4 → Finset (Fin (3 + 1))) l := by decide
    have hc : ∀ l, (![1, 1, -1, 1] : Fin 4 → ℝ) l ≠ 0 := by
      intro l; fin_cases l <;> norm_num
    rw [mtBasisFamily, evenSpatialFrame_eq]
    exact linearIndependent_conjCauchyRiemann_sum hS hSt0 hA h0 hc hB
  refine ⟨hli, ?_⟩
  have := finiteDimensional_gmtMonogenicSubmodule (n := 3 + 1) (by norm_num) 0 0 2 k
  refine span_eq_of_linearIndependent hli ?_ ?_
  · rintro (⟨j, l⟩ | b)
    · simp only [mtBasisFamily, Sum.elim_inl, evenSpatialFrame_eq]
      exact conjCauchyRiemann_tmul_mem (by norm_num) (by fin_cases l <;> decide)
        (by fin_cases l <;> decide) (hSt j)
    · exact polynomialRightMul_polyEmbed_mem (fun s ⟨j, hj, he⟩ => ⟨2 - j, by
        simp only [mem_Icc] at hj ⊢; omega, by simp only [mem_Icc] at hj; push_cast; omega⟩) (hBm b)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hSc, hBc,
      finrank_gmtMonogenic_three_even, finrank_scalarHarmonicSubmodule_four]
    have h4 : Module.finrank ℝ (gmtMonogenicSubmodule (3 + 1) 0 0 2 k) = 4 * (k + 1) * (k + 2) :=
      finrank_gmtMonogenic_four_even k
    rw [h4]
    ring

/-- **[Del10, Theorem 5.2 (i)]**: for `k ≥ 1` and `S`, `S̃`, `B` as in Theorem 5.1,
`D̄ₓH̃_{0,k+1} ∪ B e_M` with `H̃_{0,k+1} = S̃ ⊗ {e₂e₃, e₃e₁, e₁e₂}` is a basis of
`MT⁺(4; k; Cl^{(2)}_{0,4} ⊕ Cl^{(4)}_{0,4})`. -/
theorem mtBasisFamily_bivector {ι ν : Type*} [Fintype ι] [Fintype ν] {k : ℕ} (hk : 1 ≤ k)
    {S St : ι → MvPolynomial (Fin (3 + 1)) ℝ} (hS : LinearIndependent ℝ S)
    (hSc : Fintype.card ι = Module.finrank ℝ (scalarHarmonicSubmodule (3 + 1) k))
    (hSt : ∀ j, St j ∈ scalarHarmonicSubmodule (3 + 1) (k + 1))
    (hSt0 : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) {B : ν → CliffordPolynomial 3}
    (hB : LinearIndependent ℝ B) (hBm : ∀ b, B b ∈ gmtMonogenicSubmodule 3 0 0 1 k)
    (hBc : Fintype.card ν = Module.finrank ℝ (gmtMonogenicSubmodule 3 0 0 1 k)) :
    LinearIndependent ℝ (mtBasisFamily bivectorSpatialFrame St B) ∧
      Submodule.span ℝ (Set.range (mtBasisFamily bivectorSpatialFrame St B)) =
        gmtMonogenicSubmodule (3 + 1) 2 0 1 k := by
  have hli : LinearIndependent ℝ (mtBasisFamily bivectorSpatialFrame St B) := by
    have hA : Function.Injective
        (![{2, 3}, {1, 3}, {1, 2}] : Fin 3 → Finset (Fin (3 + 1))) := by decide
    have h0 : ∀ l, (0 : Fin (3 + 1)) ∉
        (![{2, 3}, {1, 3}, {1, 2}] : Fin 3 → Finset (Fin (3 + 1))) l := by decide
    have hc : ∀ l, (![1, -1, 1] : Fin 3 → ℝ) l ≠ 0 := by
      intro l; fin_cases l <;> norm_num
    rw [mtBasisFamily, bivectorSpatialFrame_eq]
    exact linearIndependent_conjCauchyRiemann_sum hS hSt0 hA h0 hc hB
  refine ⟨hli, ?_⟩
  have := finiteDimensional_gmtMonogenicSubmodule (n := 3 + 1) (by norm_num) 2 0 1 k
  refine span_eq_of_linearIndependent hli ?_ ?_
  · rintro (⟨j, l⟩ | b)
    · simp only [mtBasisFamily, Sum.elim_inl, bivectorSpatialFrame_eq]
      exact conjCauchyRiemann_tmul_mem (by norm_num) (by fin_cases l <;> decide)
        (by fin_cases l <;> decide) (hSt j)
    · exact polynomialRightMul_polyEmbed_mem (fun s ⟨j, hj, he⟩ => ⟨1 - j, by
        simp only [mem_Icc] at hj ⊢; omega, by simp only [mem_Icc] at hj; push_cast; omega⟩) (hBm b)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hSc, hBc,
      finrank_gmtMonogenic_three_even, finrank_scalarHarmonicSubmodule_four,
      finrank_gmtMonogenic_four_bivector hk]
    ring

/-- The family `D̄ₓ(S̃_j λ_l e_M) ∪ B_b` of [Del10, Theorem 5.3]. -/
def mtDualBasisFamily {ι κ ν : Type*} (lam : κ → EuclideanCliffordAlgebra (3 + 1))
    (St : ι → MvPolynomial (Fin (3 + 1)) ℝ) (B : ν → CliffordPolynomial 3) :
    ι × κ ⊕ ν → CliffordPolynomial (3 + 1) :=
  Sum.elim (fun jl => conjCauchyRiemann 3 (polynomialRightMul (pseudoscalar 3)
    (CliffordPolynomial.tmul (lam jl.2) (St jl.1)))) (fun b => ι₃ (B b))

private theorem polynomialRightMul_pseudoscalar_three_sq (P : CliffordPolynomial (3 + 1)) :
    polynomialRightMul (pseudoscalar 3) (polynomialRightMul (pseudoscalar 3) P) = P := by
  induction P using TensorProduct.inductionOn with
  | tmul a q =>
      change polynomialRightMul _ (polynomialRightMul _ (CliffordPolynomial.tmul a q)) = _
      rw [polynomialRightMul_tmul, polynomialRightMul_tmul, mul_assoc, pseudoscalar,
        euclideanCliffordMonomial_mul_self, card_univ, Fintype.card_fin,
        show (4 : ℕ).choose 2 = 6 by decide]
      norm_num
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]

/-- **[Del10, Theorem 5.3 (i)]**: for `k ≥ 1` and `S`, `S̃`, `B` as in Theorem 5.1,
`D̄ₓ(H̃_{0,k+1} e_M) ∪ B` is a basis of `MT⁺(4; k; Cl^{(0)}_{0,4} ⊕ Cl^{(2)}_{0,4})`: the basis of
Theorem 5.2 times `e_M`. -/
theorem mtBasisFamily_scalarBivector {ι ν : Type*} [Fintype ι] [Fintype ν] {k : ℕ} (hk : 1 ≤ k)
    {S St : ι → MvPolynomial (Fin (3 + 1)) ℝ} (hS : LinearIndependent ℝ S)
    (hSc : Fintype.card ι = Module.finrank ℝ (scalarHarmonicSubmodule (3 + 1) k))
    (hSt : ∀ j, St j ∈ scalarHarmonicSubmodule (3 + 1) (k + 1))
    (hSt0 : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) {B : ν → CliffordPolynomial 3}
    (hB : LinearIndependent ℝ B) (hBm : ∀ b, B b ∈ gmtMonogenicSubmodule 3 0 0 1 k)
    (hBc : Fintype.card ν = Module.finrank ℝ (gmtMonogenicSubmodule 3 0 0 1 k)) :
    LinearIndependent ℝ (mtDualBasisFamily bivectorSpatialFrame St B) ∧
      Submodule.span ℝ (Set.range (mtDualBasisFamily bivectorSpatialFrame St B)) =
        gmtMonogenicSubmodule (3 + 1) 0 0 1 k := by
  set f := mtDualBasisFamily bivectorSpatialFrame St B
  obtain ⟨hli, hspan⟩ := mtBasisFamily_bivector hk hS hSc hSt hSt0 hB hBm hBc
  have hf : f = polynomialRightMul (pseudoscalar 3) ∘ mtBasisFamily bivectorSpatialFrame St B := by
    funext i
    rcases i with jl | b
    · simp only [f, mtDualBasisFamily, Function.comp_apply, mtBasisFamily, Sum.elim_inl]
      exact conjCauchyRiemann_polynomialRightMul _ _
    · simp only [f, mtDualBasisFamily, Function.comp_apply, mtBasisFamily, Sum.elim_inr]
      exact (polynomialRightMul_pseudoscalar_three_sq _).symm
  have hli' : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro g hg
    refine hli g (polynomialRightMul_monomial_injective (n := 3 + 1) univ ?_)
    rw [map_sum, map_zero]
    simpa [hf] using hg
  refine ⟨hli', ?_⟩
  have := finiteDimensional_gmtMonogenicSubmodule (n := 3 + 1) (by norm_num) 0 0 1 k
  refine span_eq_of_linearIndependent hli' (fun i => ?_) ?_
  · rw [hf, Function.comp_apply]
    exact polynomialRightMul_pseudoscalar_mem_gmtMonogenic_four
      (hspan ▸ Submodule.subset_span (Set.mem_range_self i))
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hSc, hBc,
      finrank_gmtMonogenic_three_even, finrank_scalarHarmonicSubmodule_four,
      finrank_gmtMonogenic_four_scalarBivector hk]
    ring

/-! ### §5.1 and the lifts -/

/-- **[Del10, §5.1, p. 163]**: `MT⁺(3; k; Cl⁻_{0,3}) = MT⁺(3; k; Cl⁺_{0,3}) e₀e₁e₂`. -/
theorem mem_gmtMonogenic_three_odd_iff {k : ℕ} {Q : CliffordPolynomial 3} :
    Q ∈ gmtMonogenicSubmodule 3 1 0 1 k ↔
      ∃ P ∈ gmtMonogenicSubmodule 3 0 0 1 k, Q = polynomialRightMul (pseudoscalar 2) P := by
  have hpar : ∀ B : Finset (Fin 3), (symmDiff B univ).card % 2 = (B.card + 1) % 2 := fun B => by
    have h := card_symmDiff_add_two_mul_card_inter B (univ : Finset (Fin 3))
    rw [card_univ, Fintype.card_fin] at h
    omega
  rw [gmtMonogenicSubmodule, gmtMonogenicSubmodule, gmtPolynomials_one_eq_odd (by norm_num),
    gmtPolynomials_zero_eq_even (by norm_num)]
  constructor
  · intro hQ
    refine ⟨((-1 : ℝ) ^ ((univ : Finset (Fin 3)).card + (univ : Finset (Fin 3)).card.choose 2)) •
      polynomialRightMul (pseudoscalar 2) Q, Submodule.smul_mem _ _
        (polynomialRightMul_monomial_mem_inf univ (fun B hB => by
          rw [Nat.even_iff, hpar]; rw [Nat.odd_iff] at hB; omega) hQ), ?_⟩
    rw [map_smul, pseudoscalar, polynomialRightMul_monomial_monomial, smul_smul, ← pow_add,
      ← two_mul, pow_mul]
    norm_num
  · rintro ⟨P, hP, rfl⟩
    exact polynomialRightMul_monomial_mem_inf univ (fun B hB => by
      rw [Nat.odd_iff, hpar]; rw [Nat.even_iff] at hB; omega) hP

/-- **[Del10, §5.2.1, p. 164]**: lifts `S̃_j` with `∂₀S̃_j = S_j` of independent `S_j` are
independent. -/
theorem linearIndependent_of_pderiv_zero {ι : Type*} {n : ℕ}
    {S St : ι → MvPolynomial (Fin (n + 1)) ℝ}
    (hS : LinearIndependent ℝ S) (hSt : ∀ j, MvPolynomial.pderiv 0 (St j) = S j) :
    LinearIndependent ℝ St :=
  LinearIndependent.of_comp (MvPolynomial.pderiv (0 : Fin (n + 1))).toLinearMap
    (by convert hS using 1; funext j; exact hSt j)

end CliffordAnalysis
