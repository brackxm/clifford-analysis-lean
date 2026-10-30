/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Grade
public import CliffordAnalysis.Euclidean.Ideals
public import Mathlib.Algebra.Quaternion

/-!
# Universal and non-universal Clifford algebras for `ℝ^{0,n}`

[DSS92, I.1.2.1, p. 51; I.1.3, Theorem, p. 55; I.1.4, pp. 55–56] for `p = 0`, `q = n`. A real
Clifford algebra for `ℝ^{0,n}` is a real algebra `A` with `1 ≠ 0`, a linear `u : ℝⁿ → A` with
`u(v)² = Q(v) = −|v|²` (C.2), whose image generates `A` (C.3) [DSS92, I.1.2.1, p. 51]. By the
universal property [DSS92, I.1.5, Theorem, p. 57], here mathlib's `CliffordAlgebra.lift`, such an
`A` is the image of a surjective algebra map `f : Cl_{0,n} → A`
(`surjective_lift_of_adjoin_eq_top`), and the source's theorem becomes a statement about `f`, with
`e_N = e₁ ⋯ eₙ` (`euclideanPseudoscalar`):

* (i) for even `n`, `f` is injective (`injective_of_even`), so `dim A = 2ⁿ` and the `f(e_A)`,
  `A ⊆ {1, …, n}`, are a basis of `A` (`exists_basis_of_injective`, `finrank_eq_of_injective`);
* (ii) for odd `n` and `f(e_N) ∉ ℝ`, the same (`injective_of_odd_of_not_mem`);
* (iii) for odd `n` and `f(e_N) ∈ ℝ`, `f(e_N) = ±1` and `n ≡ 3 (mod 4)`, the source's
  `p − q − 1 ≡ 0 (mod 4)` (`mod_four_eq_three_of_mem`); then `dim A = 2ⁿ⁻¹`
  (`finrank_eq_of_mem`) and the `f(e_A)`, `#A` even, are a basis of `A`
  (`exists_basis_even_of_mem`).

So `dim A` is `2ⁿ` or `2ⁿ⁻¹` [DSS92, I.1.4, p. 55] (`finrank_eq_or`), and `A` is a universal
Clifford algebra, `dim A = 2ⁿ`, exactly when `f` is an isomorphism (`finrank_eq_iff_injective`).
The source's example of a non-universal one [DSS92, I.1.4, p. 56]: `ℍ` for `ℝ^{0,3}`, through
`v ↦ v₁ i + v₂ j + v₃ k` (`quaternionCliffordHom`), with `ijk = −1`
(`quaternionCliffordHom_euclideanPseudoscalar`) and `dim ℍ = 4 = 2^{3−1}`
(`not_injective_quaternionCliffordHom`, `finrank_quaternion_eq`).

## The argument

The source compares coefficients; here the kernel of `f` is a two-sided ideal of `Cl_{0,n}`, and
those are known (`Euclidean/Ideals.lean`): `Cl_{0,n}` is simple for `n` even or `n ≡ 1 (mod 4)`,
so `f` is injective; for `n ≡ 3 (mod 4)` the kernel is `0` or one of the eigenspaces of `e_N`,
and then `f(e_N) = ∓1`. In case (iii), `f` is injective on the simple `Cl⁺_{0,n}`, and onto `A`,
an odd `x` being `e_N (e_N x)` with `e_N x` even; so `A ≅ Cl⁺_{0,n}` as vector spaces.
-/

@[expose] public section

open CliffordAlgebra

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℝ A]

/-! ### Clifford algebras as images of `Cl_{0,n}` -/

/-- **A Clifford algebra for `ℝ^{0,n}` is an image of `Cl_{0,n}`** [DSS92, I.1.2.1, p. 51;
I.1.5, Theorem, p. 57]: for `u : ℝⁿ → A` with `u(v)² = Q(v)` (C.2) whose image generates `A` (C.3),
the induced algebra map `Cl_{0,n} → A` is onto. -/
theorem surjective_lift_of_adjoin_eq_top (u : (Fin n → ℝ) →ₗ[ℝ] A)
    (hu : ∀ v, u v * u v = algebraMap ℝ A (euclideanQuadraticForm n v))
    (hgen : Algebra.adjoin ℝ (Set.range u) = ⊤) :
    Function.Surjective (lift (euclideanQuadraticForm n) ⟨u, hu⟩) := by
  rw [← AlgHom.range_eq_top, range_lift, hgen]

variable [Nontrivial A] (f : EuclideanCliffordAlgebra n →ₐ[ℝ] A)

/-! ### The theorem of I.1.3 -/

/-- **(i) For even `n` every Clifford algebra for `ℝ^{0,n}` is universal** [DSS92, I.1.3, Theorem
(i), p. 55]: an algebra map from `Cl_{0,n}` to a nontrivial algebra is injective, `Cl_{0,n}` being
simple. -/
theorem injective_of_even (hn : Even n) : Function.Injective f :=
  haveI := isSimpleRing_of_even hn
  f.toRingHom.injective

/-- For `n ≡ 1 (mod 4)` an algebra map from `Cl_{0,n}` to a nontrivial algebra is injective,
`Cl_{0,n}` being simple. -/
theorem injective_of_mod_four_eq_one (hn : n % 4 = 1) : Function.Injective f :=
  haveI := isSimpleRing_of_mod_four_eq_one hn
  f.toRingHom.injective

/-- For `n ≡ 3 (mod 4)`, an algebra map from `Cl_{0,n}` to a nontrivial algebra is injective or
sends `e_N` to `±1`: its kernel is `0` or an eigenspace of `e_N`. -/
theorem injective_or_eq_one_or_eq_neg_one (hn : n % 4 = 3) :
    Function.Injective f ∨ f (euclideanPseudoscalar n) = 1 ∨
      f (euclideanPseudoscalar n) = -1 := by
  have hsq := euclideanPseudoscalar_mul_self_of_mod_four_eq_three hn
  rcases twoSidedIdeal_cases_of_mod_four_eq_three hn (TwoSidedIdeal.ker f) with h | h | h | h
  · exact Or.inl ((TwoSidedIdeal.ker_eq_bot _).1 h)
  · have h1 : (1 : EuclideanCliffordAlgebra n) ∈ TwoSidedIdeal.ker f :=
      h ▸ TwoSidedIdeal.mem_top _
    rw [TwoSidedIdeal.mem_ker, map_one] at h1
    exact absurd h1 one_ne_zero
  · have h1 : 1 + euclideanPseudoscalar n ∈ TwoSidedIdeal.ker f := by
      rw [h, mul_add, mul_one, hsq, add_comm]
    rw [TwoSidedIdeal.mem_ker, map_add, map_one] at h1
    exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_right h1))
  · have h1 : 1 - euclideanPseudoscalar n ∈ TwoSidedIdeal.ker f := by
      rw [h, mul_sub, mul_one, hsq, neg_sub]
    rw [TwoSidedIdeal.mem_ker, map_sub, map_one, sub_eq_zero] at h1
    exact Or.inr (Or.inl h1.symm)

/-- **(ii) For odd `n` and `f(e_N) ∉ ℝ` the Clifford algebra is universal** [DSS92, I.1.3,
Theorem (ii), p. 55]: `f` is injective. -/
theorem injective_of_odd_of_not_mem (hn : Odd n)
    (h : f (euclideanPseudoscalar n) ∉ Set.range (algebraMap ℝ A)) : Function.Injective f := by
  obtain ⟨k, rfl⟩ := hn
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact injective_of_mod_four_eq_one f (by omega)
  · rcases injective_or_eq_one_or_eq_neg_one f (by omega) with h' | h' | h'
    · exact h'
    · exact absurd ⟨1, by rw [h', map_one]⟩ h
    · exact absurd ⟨-1, by rw [h', map_neg, map_one]⟩ h

/-- **(iii) For odd `n` and `f(e_N) ∈ ℝ`, `f(e_N) = ±1` and `n ≡ 3 (mod 4)`** [DSS92, I.1.3,
Theorem (iii), p. 55], the source's `p − q − 1 ≡ 0 (mod 4)` for `p = 0`, `q = n`: for
`n ≡ 1 (mod 4)`, `e_N² = −1` has no real image. -/
theorem mod_four_eq_three_of_mem (hn : Odd n)
    (h : f (euclideanPseudoscalar n) ∈ Set.range (algebraMap ℝ A)) :
    n % 4 = 3 ∧ (f (euclideanPseudoscalar n) = 1 ∨ f (euclideanPseudoscalar n) = -1) := by
  obtain ⟨c, hc⟩ := h
  have hinj : Function.Injective (algebraMap ℝ A) := (algebraMap ℝ A).injective
  obtain ⟨k, rfl⟩ := hn
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hsq := congrArg f (euclideanPseudoscalar_mul_self_of_mod_four_eq_one
      (n := 2 * (j + j) + 1) (by omega))
    rw [map_mul, ← hc, ← map_mul, map_neg, map_one, ← map_one (algebraMap ℝ A),
      ← map_neg] at hsq
    have := hinj hsq
    nlinarith [sq_nonneg c]
  · refine ⟨by omega, ?_⟩
    have hsq := congrArg f (euclideanPseudoscalar_mul_self_of_mod_four_eq_three
      (n := 2 * (2 * j + 1) + 1) (by omega))
    rw [map_mul, ← hc, ← map_mul, map_one, ← map_one (algebraMap ℝ A)] at hsq
    rcases mul_self_eq_one_iff.mp (hinj hsq) with h1 | h1
    · exact Or.inl (by rw [← hc, h1, map_one])
    · exact Or.inr (by rw [← hc, h1, map_neg, map_one])

/-- In case (iii), `f` restricted to the even subalgebra `Cl⁺_{0,n}` is a bijection onto `A`
[DSS92, I.1.3, p. 55]: injective as `Cl⁺_{0,n}` is simple, onto as an odd `x` has
`f(x) = f(e_N) f(e_N x)` with `e_N x` even and `f(e_N) = ±1`. -/
theorem bijective_even_of_mem (hn : Odd n) (hf : Function.Surjective f)
    (h : f (euclideanPseudoscalar n) ∈ Set.range (algebraMap ℝ A)) :
    Function.Bijective (f.comp (CliffordAlgebra.even (euclideanQuadraticForm n)).val) := by
  refine ⟨?_, fun y => ?_⟩
  · have := isSimpleRing_even_of_odd hn
    exact (f.comp (CliffordAlgebra.even (euclideanQuadraticForm n)).val).toRingHom.injective
  obtain ⟨c, hc⟩ := h
  have hsq : euclideanPseudoscalar n * euclideanPseudoscalar n = 1 :=
    euclideanPseudoscalar_mul_self_of_mod_four_eq_three (mod_four_eq_three_of_mem f hn ⟨c, hc⟩).1
  obtain ⟨x, rfl⟩ := hf y
  have hx : x ∈ evenOdd (euclideanQuadraticForm n) 0 ⊔ evenOdd (euclideanQuadraticForm n) 1 := by
    rw [(evenOdd_isCompl (euclideanQuadraticForm n)).sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  have heb : euclideanPseudoscalar n * b ∈ evenOdd (euclideanQuadraticForm n) 0 := by
    have := SetLike.mul_mem_graded (euclideanPseudoscalar_mem_evenOdd (n := n)) hb
    rwa [(ZMod.natCast_eq_one_iff_odd).mpr hn, show (1 + 1 : ZMod 2) = 0 by decide] at this
  have hmem : a + c • (euclideanPseudoscalar n * b) ∈
      CliffordAlgebra.even (euclideanQuadraticForm n) := by
    rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe]
    exact add_mem ha (Submodule.smul_mem _ c heb)
  refine ⟨⟨_, hmem⟩, ?_⟩
  have hfb : f (c • (euclideanPseudoscalar n * b)) = f b := by
    rw [map_smul, map_mul, Algebra.smul_def, hc, ← mul_assoc, ← map_mul, hsq, map_one, one_mul]
  simp only [AlgHom.comp_apply, Subalgebra.coe_val, map_add, hfb]

/-- **(iii) the dimension: `dim A = 2ⁿ⁻¹`** [DSS92, I.1.3, Theorem (iii), p. 55]. -/
theorem finrank_eq_of_mem (hn : Odd n) (hf : Function.Surjective f)
    (h : f (euclideanPseudoscalar n) ∈ Set.range (algebraMap ℝ A)) :
    Module.finrank ℝ A = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by obtain ⟨k, rfl⟩ := hn; omega⟩
  rw [← (LinearEquiv.ofBijective (f.comp (CliffordAlgebra.even _).val).toLinearMap
    (bijective_even_of_mem f hn hf h)).finrank_eq,
    finrank_even_euclideanQuadraticForm, Nat.add_sub_cancel]

/-- **(iii) the basis: the `f(e_A)` with `#A` even are a basis of `A`** [DSS92, I.1.3, Theorem
(iii), p. 55]. -/
theorem exists_basis_even_of_mem (hn : Odd n) (hf : Function.Surjective f)
    (h : f (euclideanPseudoscalar n) ∈ Set.range (algebraMap ℝ A)) :
    ∃ b : Module.Basis {s : Finset (Fin n) // Even s.card} ℝ A,
      ∀ s, b s = f (euclideanCliffordMonomial n s) := by
  classical
  have hbij := bijective_even_of_mem f hn hf h
  have hmem : ∀ s : {s : Finset (Fin n) // Even s.card},
      euclideanCliffordMonomial n s ∈ CliffordAlgebra.even (euclideanQuadraticForm n) := by
    intro s
    rw [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule, SetLike.mem_coe,
      ← (ZMod.natCast_eq_zero_iff_even).mpr s.2]
    exact euclideanCliffordMonomial_mem_evenOdd _
  let g : {s : Finset (Fin n) // Even s.card} → CliffordAlgebra.even (euclideanQuadraticForm n) :=
    fun s => ⟨_, hmem s⟩
  have hg : LinearIndependent ℝ g := by
    refine LinearIndependent.of_comp
      (CliffordAlgebra.even (euclideanQuadraticForm n)).val.toLinearMap ?_
    have := (euclideanCliffordBasis n).linearIndependent.comp _
      (Subtype.val_injective (p := fun s : Finset (Fin n) => Even s.card))
    convert this using 1
    funext s
    simp [g, euclideanCliffordBasis_eq_monomial]
  have hli : LinearIndependent ℝ fun s : {s : Finset (Fin n) // Even s.card} =>
      f (euclideanCliffordMonomial n s) :=
    hg.map' (f.comp (CliffordAlgebra.even (euclideanQuadraticForm n)).val).toLinearMap
      (LinearMap.ker_eq_bot.mpr hbij.1)
  refine ⟨Module.Basis.mk hli ?_, fun s => Module.Basis.mk_apply _ _ _⟩
  rintro y -
  obtain ⟨⟨z, hz⟩, rfl⟩ := hbij.2 y
  have hz0 : z ∈ evenOdd (euclideanQuadraticForm n) 0 := by
    rwa [← SetLike.mem_coe, ← even_toSubmodule, Subalgebra.coe_toSubmodule, SetLike.mem_coe]
  change f z ∈ _
  rw [← (euclideanCliffordBasis n).sum_repr z, map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  by_cases hs : (euclideanCliffordBasis n).repr z s = 0
  · rw [hs, zero_smul, map_zero]
    exact Submodule.zero_mem _
  have he : Even s.card :=
    (ZMod.natCast_eq_zero_iff_even).mp ((mem_evenOdd_iff z 0).mp hz0 s hs)
  rw [map_smul, euclideanCliffordBasis_eq_monomial]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, he⟩, rfl⟩)

/-! ### Universal Clifford algebras -/

omit [Nontrivial A] in
/-- In cases (i) and (ii), **the `f(e_A)`, `A ⊆ {1, …, n}`, are a basis of `A`** [DSS92, I.1.3,
Theorem (i)–(ii), p. 55]. -/
theorem exists_basis_of_injective (hf : Function.Surjective f) (hinj : Function.Injective f) :
    ∃ b : Module.Basis (Finset (Fin n)) ℝ A, ∀ s, b s = f (euclideanCliffordMonomial n s) :=
  ⟨(euclideanCliffordBasis n).map (AlgEquiv.ofBijective f ⟨hinj, hf⟩).toLinearEquiv, fun s => by
    rw [Module.Basis.map_apply, euclideanCliffordBasis_eq_monomial]
    rfl⟩

omit [Nontrivial A] in
/-- In cases (i) and (ii), **`dim A = 2ⁿ`** [DSS92, I.1.3, Theorem (i)–(ii), p. 55]. -/
theorem finrank_eq_of_injective (hf : Function.Surjective f) (hinj : Function.Injective f) :
    Module.finrank ℝ A = 2 ^ n := by
  rw [← (AlgEquiv.ofBijective f ⟨hinj, hf⟩).toLinearEquiv.finrank_eq,
    finrank_euclideanCliffordAlgebra]

/-- **`dim A` is `2ⁿ` or `2ⁿ⁻¹`** [DSS92, I.1.4, p. 55]: a Clifford algebra for `ℝ^{0,n}` is
universal or non-universal. -/
theorem finrank_eq_or (hf : Function.Surjective f) :
    Module.finrank ℝ A = 2 ^ n ∨ Module.finrank ℝ A = 2 ^ (n - 1) := by
  rcases Nat.even_or_odd n with hn | hn
  · exact Or.inl (finrank_eq_of_injective f hf (injective_of_even f hn))
  · by_cases h : f (euclideanPseudoscalar n) ∈ Set.range (algebraMap ℝ A)
    · exact Or.inr (finrank_eq_of_mem f hn hf h)
    · exact Or.inl (finrank_eq_of_injective f hf (injective_of_odd_of_not_mem f hn h))

/-- **Universal means isomorphic to `Cl_{0,n}`** [DSS92, I.1.4, p. 55]: `dim A = 2ⁿ` exactly when
`f` is injective, hence an isomorphism. -/
theorem finrank_eq_iff_injective (hf : Function.Surjective f) :
    Module.finrank ℝ A = 2 ^ n ↔ Function.Injective f := by
  refine ⟨fun hdim => ?_, finrank_eq_of_injective f hf⟩
  rcases Nat.even_or_odd n with hn | hn
  · exact injective_of_even f hn
  by_cases h : f (euclideanPseudoscalar n) ∈ Set.range (algebraMap ℝ A)
  · rw [finrank_eq_of_mem f hn hf h] at hdim
    obtain ⟨k, rfl⟩ := hn
    rw [Nat.add_sub_cancel, pow_succ] at hdim
    have := Nat.one_le_two_pow (n := 2 * k)
    omega
  · exact injective_of_odd_of_not_mem f hn h

/-! ### The example `ℍ` for `ℝ^{0,3}` -/

/-- The vectors of `ℝ^{0,3}` as the pure quaternions, `v ↦ v₁ i + v₂ j + v₃ k`. -/
def quaternionVectorMap : (Fin 3 → ℝ) →ₗ[ℝ] Quaternion ℝ where
  toFun v := ⟨0, v 0, v 1, v 2⟩
  map_add' v w := by ext <;> simp
  map_smul' c v := by ext <;> simp

theorem quaternionVectorMap_mul_self (v : Fin 3 → ℝ) :
    quaternionVectorMap v * quaternionVectorMap v =
      algebraMap ℝ (Quaternion ℝ) (euclideanQuadraticForm 3 v) := by
  simp only [quaternionVectorMap, LinearMap.coe_mk, AddHom.coe_mk, euclideanQuadraticForm,
    QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, smul_eq_mul]
  ext <;> simp <;> ring

/-- **`ℍ` is a Clifford algebra for `ℝ^{0,3}`** [DSS92, I.1.2.2 (4), p. 51]: `e₁, e₂, e₃ ↦ i, j, k`.
-/
def quaternionCliffordHom : EuclideanCliffordAlgebra 3 →ₐ[ℝ] Quaternion ℝ :=
  lift (euclideanQuadraticForm 3) ⟨quaternionVectorMap, quaternionVectorMap_mul_self⟩

theorem quaternionCliffordHom_ι (v : Fin 3 → ℝ) :
    quaternionCliffordHom (ι (euclideanQuadraticForm 3) v) = ⟨0, v 0, v 1, v 2⟩ := by
  rw [quaternionCliffordHom, lift_ι_apply]
  rfl

/-- `ℍ` is generated by `i, j, k`: every `a + b i + c j + d k` is the image of `a + b e₁ + c e₂ +
d e₃`. -/
theorem surjective_quaternionCliffordHom : Function.Surjective quaternionCliffordHom := by
  intro q
  refine ⟨algebraMap ℝ _ q.re + ι (euclideanQuadraticForm 3) ![q.imI, q.imJ, q.imK], ?_⟩
  rw [map_add, AlgHom.commutes, quaternionCliffordHom_ι]
  ext <;> simp

/-- **`ijk = −1`** [DSS92, I.1.4, p. 56]: the image of `e_N = e₁ e₂ e₃` is real. -/
theorem quaternionCliffordHom_euclideanPseudoscalar :
    quaternionCliffordHom (euclideanPseudoscalar 3) = -1 := by
  rw [euclideanPseudoscalar_eq_prod_finRange]
  simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, map_mul, quaternionCliffordHom_ι]
  ext <;> simp [standardBasisVector, Fin.ext_iff]

/-- **`ℍ` is a non-universal Clifford algebra for `ℝ^{0,3}`** [DSS92, I.1.4, p. 56]: the map
`Cl_{0,3} → ℍ` is not injective. -/
theorem not_injective_quaternionCliffordHom : ¬ Function.Injective quaternionCliffordHom := by
  rw [← finrank_eq_iff_injective _ surjective_quaternionCliffordHom, Quaternion.finrank_eq_four]
  norm_num

/-- `dim ℍ = 4 = 2^{3−1}`, as (iii) predicts [DSS92, I.1.4, p. 56], `ijk = −1` being real. -/
theorem finrank_quaternion_eq : Module.finrank ℝ (Quaternion ℝ) = 2 ^ (3 - 1) :=
  finrank_eq_of_mem quaternionCliffordHom ⟨1, rfl⟩ surjective_quaternionCliffordHom
    ⟨-1, by rw [quaternionCliffordHom_euclideanPseudoscalar, map_neg, map_one]⟩

end CliffordAnalysis
