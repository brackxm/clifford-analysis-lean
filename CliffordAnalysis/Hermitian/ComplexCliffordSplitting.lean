/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SpinorValued
public import ClassicalAnalysis.DiracWeyl.HermitianCliffordSplitting

/-!
# The structure of `ℂ_{2n}`: spinor spaces, Grassmann parts, `𝒥`- and `𝒦`-eigenspaces

[BDeSS11b] in `ℂ_{2n} = ℂ ⊗ Cl_{0,n+n}` (`complexEucGens (n + n)`), the algebra of
`ClassicalAnalysis/DiracWeyl/HermitianCliffordSplitting.lean` read in the model:

* the generators `eₐ` generate `ℂ_m` (`adjoin_range_complexEucGens`), so the `4ⁿ` Grassmann vectors
  `𝔣†_A ∧ 𝔣_B` span `ℂ_{2n}` and, `dim ℂ_{2n} = 4ⁿ`, are a basis
  (`linearIndependent_grassmannVec`): `ℂ_{2n} = ⊕_{p,q} ⋀^{p,q}` (`isInternal_grassmannPart`), and
  `ℂ^{(j)} = ⊕_{q−p=j} ⋀^{p,q}` is the `𝒥`-eigenspace `𝔸^{(j)}`;
* the `2ⁿ` spinor spaces `𝕊_A` and dual spinor spaces `𝕋_A` have dimension `2ⁿ`
  (`finrank_hermSpinorSpace`, `finrank_hermDualSpinorSpace`);
* `Iⱼ` and `Kⱼ` are self-adjoint (`complexCliffordConj_wittIdem`,
  `complexCliffordConj_dualWittIdem`);
  `I = I₁ ⋯ Iₙ` is `P_{{1,…,n}}`, so `ℂ_{2n} I` is the spinor space `𝕊_{{1,…,n}∅}`;
* the printed characterization `μω = ½(j − k)μ` of `ℂ^{(j,k)}` fails for `n ≥ 1`
  (`not_forall_mem_jkSpace_iff_printed`): `I ∈ ℂ^{(0,n)}` and `Iω = (n/2) I`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis Finset

namespace CliffordAnalysis

/-- **The generators `eₐ` generate `ℂ_m`**: `ℂ_m` is the span of the products `e_A`. -/
theorem adjoin_range_complexEucGens (m : ℕ) :
    Algebra.adjoin ℂ (Set.range (complexEucGens m).G) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ Submodule.span ℂ (Set.range ((euclideanCliffordBasis m).baseChange ℂ)) := by
    rw [Module.Basis.span_eq]; trivial
  refine (Submodule.span_le.2 ?_ : _ ≤ Subalgebra.toSubmodule (Algebra.adjoin ℂ _)) hx
  rintro _ ⟨A, rfl⟩
  rw [Module.Basis.baseChange_apply, euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial,
    ← Algebra.TensorProduct.includeRight_apply, map_list_prod, List.map_map]
  refine Subalgebra.list_prod_mem _ fun y hy => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
  exact Algebra.subset_adjoin ⟨i, rfl⟩

variable {n : ℕ}

local notation "𝔈" => complexEucGens (n + n)

private instance : FiniteDimensional ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :=
  Module.Finite.of_basis ((euclideanCliffordBasis (n + n)).baseChange ℂ)

private theorem finrank_complexClifford :
    Module.finrank ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) = 2 ^ n * 2 ^ n := by
  rw [Module.finrank_baseChange, finrank_euclideanCliffordAlgebra, pow_add]

/-! ## The Grassmann basis -/

/-- **The `4ⁿ` Grassmann vectors `𝔣†_A ∧ 𝔣_B` are a basis of `ℂ_{2n}`**. -/
theorem linearIndependent_grassmannVec :
    LinearIndependent ℂ fun AB : Finset (Fin n) × Finset (Fin n) => (𝔈).grassmannVec AB.1 AB.2 :=
  linearIndependent_of_top_le_span_of_card_eq_finrank
    ((𝔈).span_grassmannVec (adjoin_range_complexEucGens _)).ge
    (by rw [finrank_complexClifford]; simp [Fintype.card_prod, Fintype.card_finset])

/-- **[BDeSS11b, §2]**: `ℂ_{2n} = ⊕_{p,q} ⋀^{p,q}_{2n}`. -/
theorem isInternal_grassmannPart :
    DirectSum.IsInternal fun pq : ℕ × ℕ => (𝔈).grassmannPart pq.1 pq.2 := by
  set b := fun AB : Finset (Fin n) × Finset (Fin n) => (𝔈).grassmannVec AB.1 AB.2
  set s : ℕ × ℕ → Set (Finset (Fin n) × Finset (Fin n)) :=
    fun pq => {AB | AB.1.card = pq.1 ∧ AB.2.card = pq.2}
  have hW : ∀ pq : ℕ × ℕ, (𝔈).grassmannPart pq.1 pq.2 = Submodule.span ℂ (b '' s pq) := by
    intro pq
    unfold CliffordGens.grassmannPart
    congr 1
    ext x
    constructor
    · rintro ⟨A, B, h1, h2, rfl⟩; exact ⟨(A, B), ⟨h1, h2⟩, rfl⟩
    · rintro ⟨⟨A, B⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨A, B, h1, h2, rfl⟩
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro pq
    simp_rw [hW]
    rw [← Submodule.span_iUnion₂, ← Set.image_iUnion₂]
    refine linearIndependent_grassmannVec.disjoint_span_image ?_
    rw [Set.disjoint_left]
    rintro AB ⟨h1, h2⟩ hAB
    simp only [Set.mem_iUnion] at hAB
    obtain ⟨pq', hne, h1', h2'⟩ := hAB
    exact hne (Prod.ext (h1'.symm.trans h1) (h2'.symm.trans h2))
  · rw [iSup_prod]
    exact (𝔈).iSup_grassmannPart (adjoin_range_complexEucGens _)

/-- **[BDeSS11b, §4]**: `ℂ^{(j)}_{2n} = ⊕_{q−p=j} ⋀^{p,q}_{2n} = ⊕_{v+s=j+n} 𝕌^{(s,v)}
= 𝔸^{(j)}_{2n}`. -/
theorem grassmannDiag_eq_jSpace (j : ℤ) : (𝔈).grassmannDiag j = (𝔈).jSpace j :=
  (𝔈).grassmannDiag_eq_jSpace (adjoin_range_complexEucGens _) j

/-! ## The dimensions of the spinor spaces -/

/-- **`dim 𝕊_A = 2ⁿ`**. -/
theorem finrank_hermSpinorSpace (A : Finset (Fin n)) :
    Module.finrank ℂ ((𝔈).spinorSpace A) = 2 ^ n := by
  have h := (LinearEquiv.ofBijective (DirectSum.coeLinearMap (𝔈).spinorSpace)
    (𝔈).isInternal_spinorSpace).finrank_eq
  rw [Module.finrank_directSum, finrank_complexClifford] at h
  simp_rw [(𝔈).finrank_spinorSpace_eq _ A, sum_const, card_univ, Fintype.card_finset,
    Fintype.card_fin, smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

/-- **`dim 𝕋_A = 2ⁿ`**. -/
theorem finrank_hermDualSpinorSpace (A : Finset (Fin n)) :
    Module.finrank ℂ ((𝔈).dualSpinorSpace A) = 2 ^ n := by
  have h := (LinearEquiv.ofBijective (DirectSum.coeLinearMap (𝔈).dualSpinorSpace)
    (𝔈).isInternal_dualSpinorSpace).finrank_eq
  rw [Module.finrank_directSum, finrank_complexClifford] at h
  simp_rw [(𝔈).finrank_dualSpinorSpace_eq _ A, sum_const, card_univ, Fintype.card_finset,
    Fintype.card_fin, smul_eq_mul] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

/-! ## Self-adjointness, the primitive idempotent -/

private theorem complexCliffordConj_hermWittDagger (j : Fin n) :
    complexCliffordConj (n + n) (hermWittDagger j) = hermWitt j := by
  rw [← complexCliffordConj_hermWitt, complexCliffordConj_complexCliffordConj]

/-- **`Iⱼ† = Iⱼ`**. -/
theorem complexCliffordConj_wittIdem (j : Fin n) :
    complexCliffordConj (n + n) ((𝔈).wittIdem j) = (𝔈).wittIdem j := by
  rw [CliffordGens.wittIdem, complexCliffordConj_mul]
  exact congrArg₂ (· * ·) (complexCliffordConj_hermWittDagger j) (complexCliffordConj_hermWitt j)

/-- **`Kⱼ† = Kⱼ`**. -/
theorem complexCliffordConj_dualWittIdem (j : Fin n) :
    complexCliffordConj (n + n) ((𝔈).dualWittIdem j) = (𝔈).dualWittIdem j := by
  rw [CliffordGens.dualWittIdem, complexCliffordConj_mul]
  exact congrArg₂ (· * ·) (complexCliffordConj_hermWitt j) (complexCliffordConj_hermWittDagger j)

/-- **`Iⱼ`, `Kⱼ` are self-adjoint idempotents**, `IⱼIₖ = IₖIⱼ`, `KⱼKₖ = KₖKⱼ`, `IⱼKₖ = KₖIⱼ` for
`j ≠ k`, `IⱼKⱼ = KⱼIⱼ = 0`. -/
theorem wittIdem_dualWittIdem_relations :
    (∀ j : Fin n, complexCliffordConj (n + n) ((𝔈).wittIdem j) = (𝔈).wittIdem j ∧
      (𝔈).wittIdem j * (𝔈).wittIdem j = (𝔈).wittIdem j) ∧
    (∀ j : Fin n, complexCliffordConj (n + n) ((𝔈).dualWittIdem j) = (𝔈).dualWittIdem j ∧
      (𝔈).dualWittIdem j * (𝔈).dualWittIdem j = (𝔈).dualWittIdem j) ∧
    (∀ j k : Fin n, (𝔈).wittIdem j * (𝔈).wittIdem k = (𝔈).wittIdem k * (𝔈).wittIdem j) ∧
    (∀ j k : Fin n,
      (𝔈).dualWittIdem j * (𝔈).dualWittIdem k = (𝔈).dualWittIdem k * (𝔈).dualWittIdem j) ∧
    (∀ j k : Fin n, j ≠ k →
      (𝔈).wittIdem j * (𝔈).dualWittIdem k = (𝔈).dualWittIdem k * (𝔈).wittIdem j) ∧
    (∀ j : Fin n,
      (𝔈).wittIdem j * (𝔈).dualWittIdem j = 0 ∧ (𝔈).dualWittIdem j * (𝔈).wittIdem j = 0) := by
  refine ⟨fun j => ⟨complexCliffordConj_wittIdem j, (𝔈).wittIdem_mul_self j⟩,
    fun j => ⟨complexCliffordConj_dualWittIdem j, (𝔈).dualWittIdem_mul_self j⟩,
    fun j k => ((𝔈).commute_idem j k).1.eq, fun j k => ((𝔈).commute_idem j k).2.2.2.eq,
    fun j k _ => ((𝔈).commute_idem j k).2.1.eq,
    fun j => ⟨(𝔈).wittIdem_mul_dualWittIdem j, (𝔈).dualWittIdem_mul_wittIdem j⟩⟩

/-- **`I = I₁ ⋯ Iₙ = P_{{1,…,n}}`**. -/
theorem spinorIdem_univ : (𝔈).spinorIdem univ = (𝔈).hermIdem := by
  simp [CliffordGens.spinorIdem, CliffordGens.hermIdem]

/-! ## The printed `ω`-characterization of `ℂ^{(j,k)}` -/

/-- `I ∈ 𝕌^{(0,n)} = ℂ^{(0,n)}`. -/
private theorem hermIdem_mem_jkSpace : (𝔈).hermIdem ∈ (𝔈).jkSpace 0 n := by
  have h := (𝔈).spinorCell_eq_jkSpace 0 n
  simp only [Nat.cast_zero, add_zero, sub_self, sub_zero] at h
  rw [← h, CliffordGens.mem_spinorCell_iff]
  obtain ⟨h1, h2⟩ := (𝔈).hermIdem_spinElt
  exact ⟨by simpa using h1, h2⟩

/-- **[BDeSS11b, §6], as printed**: `ℂ^{(j,k)}_{2n} = {μ : ωμ = ½(j + k)μ, μω = ½(j − k)μ}`. It
fails for `n ≥ 1`: `I ∈ ℂ^{(0,n)}` and `Iω = (n/2) I ≠ −(n/2) I`. -/
theorem not_forall_mem_jkSpace_iff_printed (hn : n ≠ 0) :
    ¬ ∀ (j k : ℤ) (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)), x ∈ (𝔈).jkSpace j k ↔
      (1 / (2 * Complex.I)) • (𝔈).fundForm * x = (((j : ℂ) + k) / 2) • x ∧
        x * ((1 / (2 * Complex.I)) • (𝔈).fundForm) = (((j : ℂ) - k) / 2) • x := by
  intro h
  have hI := hermIdem_mem_jkSpace (n := n)
  have h1 := ((h 0 n _).1 hI).2
  have h2 := (((𝔈).mem_jkSpace_iff_fundForm 0 n _).1 hI).2
  rw [h1] at h2
  have h3 : (n : ℂ) • (𝔈).hermIdem = 0 := by
    have := sub_eq_zero.2 h2
    rw [← sub_smul] at this
    push_cast at this
    rwa [show ((0 : ℂ) - n) / 2 - (n - 0) / 2 = -(n : ℂ) by ring, neg_smul, neg_eq_zero] at this
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact hn (by exact_mod_cast h4)
  · exact hermIdem_ne_zero h4


/-! ## The mirror symmetry `(⋀^{p,q})† = ⋀^{q,p}` -/

private theorem conj_one : complexCliffordConj (n + n) 1 = 1 := by
  have h := complexCliffordConj_mul (m := n + n) 1 (complexCliffordConj (n + n) 1)
  rw [one_mul, complexCliffordConj_complexCliffordConj, one_mul] at h
  exact h.symm

private theorem conj_list_prod (l : List (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n))) :
    complexCliffordConj (n + n) l.prod = (l.map (complexCliffordConj (n + n))).reverse.prod := by
  induction l with
  | nil => simpa using conj_one
  | cons a l ih =>
    rw [List.prod_cons, complexCliffordConj_mul, ih, List.map_cons, List.reverse_cons,
      List.prod_append, List.prod_singleton]

private theorem conj_wittBlock (j : Fin n) (a b : Bool) :
    complexCliffordConj (n + n) ((𝔈).wittBlock j a b) = (𝔈).wittBlock j b a := by
  have e1 : complexCliffordConj (n + n) ((𝔈).witt j) = (𝔈).wittDagger j :=
    complexCliffordConj_hermWitt j
  have e2 : complexCliffordConj (n + n) ((𝔈).wittDagger j) = (𝔈).witt j :=
    complexCliffordConj_hermWittDagger j
  cases a <;> cases b
  · exact conj_one
  · exact e1
  · exact e2
  · simp only [CliffordGens.wittBlock, CliffordGens.wedgeProd, complexCliffordConj_complex_smul,
      map_sub, complexCliffordConj_mul, e1, e2]
    simp [map_ofNat]

/-- Factors of different indices commute up to a scalar. -/
private theorem wittBlock_comm {i j : Fin n} (h : i ≠ j) (a b a' b' : Bool) :
    ∃ c : ℂ, (𝔈).wittBlock i a b * (𝔈).wittBlock j a' b' =
      c • ((𝔈).wittBlock j a' b' * (𝔈).wittBlock i a b) := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩⟩ := (𝔈).witt_mul_wittBlock_of_ne h a' b'
  have hprod : ∀ x y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n), ∀ c d : ℂ,
      x * (𝔈).wittBlock j a' b' = c • ((𝔈).wittBlock j a' b' * x) →
      y * (𝔈).wittBlock j a' b' = d • ((𝔈).wittBlock j a' b' * y) →
      x * y * (𝔈).wittBlock j a' b' = (c * d) • ((𝔈).wittBlock j a' b' * (x * y)) := by
    intro x y c d hx hy
    rw [mul_assoc, hy, mul_smul_comm, ← mul_assoc, hx, smul_mul_assoc, smul_smul, mul_assoc,
      mul_comm c d]
  cases a <;> cases b
  · exact ⟨1, by simp [CliffordGens.wittBlock]⟩
  · exact ⟨c1, h1⟩
  · exact ⟨c2, h2⟩
  · refine ⟨c2 * c1, ?_⟩
    have e := hprod _ _ _ _ h2 h1
    have e' := hprod _ _ _ _ h1 h2
    rw [mul_comm c1 c2] at e'
    show CliffordGens.wedgeProd ((𝔈).wittDagger i) ((𝔈).witt i) * _ =
      _ • (_ * CliffordGens.wedgeProd ((𝔈).wittDagger i) ((𝔈).witt i))
    rw [CliffordGens.wedgeProd, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, e, e']
    module

private theorem reverse_prod_eq_smul {R : Type*} [Ring R] [Module ℂ R] [IsScalarTower ℂ R R]
    [SMulCommClass ℂ R R] : ∀ l : List R, l.Pairwise (fun x y => ∃ c : ℂ, y * x = c • (x * y)) →
      ∃ c : ℂ, l.reverse.prod = c • l.prod
  | [], _ => ⟨1, by simp⟩
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨c, hc⟩ := reverse_prod_eq_smul l h.2
    have hcomm : ∀ l' : List R, (∀ y ∈ l', ∃ c : ℂ, y * a = c • (a * y)) →
        ∃ d : ℂ, l'.prod * a = d • (a * l'.prod) := by
      intro l' hl'
      induction l' with
      | nil => exact ⟨1, by simp⟩
      | cons y l' ih =>
        obtain ⟨d, hd⟩ := ih fun z hz => hl' z (List.mem_cons_of_mem _ hz)
        obtain ⟨e, he⟩ := hl' y List.mem_cons_self
        refine ⟨d * e, ?_⟩
        rw [List.prod_cons, mul_assoc, hd, mul_smul_comm, ← mul_assoc, he, smul_mul_assoc, smul_smul,
          mul_assoc]
    obtain ⟨d, hd⟩ := hcomm l h.1
    refine ⟨c * d, ?_⟩
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, hc, smul_mul_assoc, hd, smul_smul,
      List.prod_cons]

/-- **`(𝔣†_A ∧ 𝔣_B)† = ±𝔣†_B ∧ 𝔣_A`**. -/
theorem complexCliffordConj_grassmannVec (A B : Finset (Fin n)) :
    ∃ c : ℂ, complexCliffordConj (n + n) ((𝔈).grassmannVec A B) = c • (𝔈).grassmannVec B A := by
  rw [CliffordGens.grassmannVec, conj_list_prod, List.map_ofFn]
  simp only [Function.comp_def, conj_wittBlock]
  refine reverse_prod_eq_smul _ (List.pairwise_ofFn.2 fun i j hij => ?_)
  exact wittBlock_comm (ne_of_gt hij) _ _ _ _

private theorem conj_mem_grassmannPart {p q : ℕ} {x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)}
    (hx : x ∈ (𝔈).grassmannPart p q) : complexCliffordConj (n + n) x ∈ (𝔈).grassmannPart q p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, B, hA, hB, rfl⟩ := hx
    obtain ⟨c, hc⟩ := complexCliffordConj_grassmannVec A B
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨B, A, hB, hA, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [complexCliffordConj_complex_smul]; exact Submodule.smul_mem _ _ hx

/-- **[BDeSS11b, §2]**: the mirror symmetry `(⋀^{p,q}_{2n})† = ⋀^{q,p}_{2n}`. -/
theorem complexCliffordConj_mem_grassmannPart_iff (p q : ℕ)
    (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    complexCliffordConj (n + n) x ∈ (𝔈).grassmannPart q p ↔ x ∈ (𝔈).grassmannPart p q :=
  ⟨fun h => complexCliffordConj_complexCliffordConj x ▸ conj_mem_grassmannPart h,
    conj_mem_grassmannPart⟩


/-! ## The exact sequences of the dot and wedge operators -/

/-- **[BDeSS11b, §2]**: in `ℂ_{2n}`, `𝔣ⱼ ∧ : ⋀^{p,q} → ⋀^{p,q+1}` and `𝔣ⱼ† • : ⋀^{p,q+1} → ⋀^{p,q}`,
the first killing `⋀^{p,n}`, the second `⋀^{p,0}`, and the sequence they form is exact. -/
theorem exact_witt_wedge_complex (j : Fin n) (p : ℕ) :
    (∀ q, ∀ z ∈ (𝔈).grassmannPart p q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) z ∈ (𝔈).grassmannPart p (q + 1)) ∧
    (∀ q, ∀ z ∈ (𝔈).grassmannPart p (q + 1),
      CliffordGens.dotOp (complexInvolute _) ((𝔈).wittDagger j) z ∈ (𝔈).grassmannPart p q) ∧
    (∀ z ∈ (𝔈).grassmannPart p 0, CliffordGens.dotOp (complexInvolute _) ((𝔈).wittDagger j) z = 0) ∧
    (∀ z ∈ (𝔈).grassmannPart p n, CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) z = 0) ∧
    (∀ q, ∀ z ∈ (𝔈).grassmannPart p (q + 1),
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) z = 0 →
      ∃ y ∈ (𝔈).grassmannPart p q, CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) y = z) ∧
    (∀ z ∈ (𝔈).grassmannPart p 0,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).witt j) z = 0 → z = 0) ∧
    ∀ q, ∀ z ∈ (𝔈).grassmannPart p q,
      CliffordGens.dotOp (complexInvolute _) ((𝔈).wittDagger j) z = 0 →
      ∃ y ∈ (𝔈).grassmannPart p (q + 1),
        CliffordGens.dotOp (complexInvolute _) ((𝔈).wittDagger j) y = z :=
  ⟨fun _ _ hz => ((𝔈).wedgeOp_witt_mem _ complexInvolute_G j hz).1,
    fun _ _ hz => ((𝔈).dotOp_wittDagger_mem _ complexInvolute_G j).1 hz,
    fun _ hz => ((𝔈).dotOp_wittDagger_mem _ complexInvolute_G j (q := 0)).2 hz,
    fun _ hz => ((𝔈).wedgeOp_witt_mem _ complexInvolute_G j hz).2 rfl,
    (𝔈).exact_witt_wedge _ complexInvolute_G complexInvolute_complexInvolute j p⟩

/-- **[BDeSS11b, §2]**: in `ℂ_{2n}`, `𝔣ⱼ† ∧ : ⋀^{p,q} → ⋀^{p+1,q}` and `𝔣ⱼ • : ⋀^{p+1,q} → ⋀^{p,q}`,
the first killing `⋀^{n,q}`, the second `⋀^{0,q}`, and the sequence they form is exact. -/
theorem exact_wittDagger_wedge_complex (j : Fin n) (q : ℕ) :
    (∀ p, ∀ z ∈ (𝔈).grassmannPart p q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) z ∈ (𝔈).grassmannPart (p + 1) q) ∧
    (∀ p, ∀ z ∈ (𝔈).grassmannPart (p + 1) q,
      CliffordGens.dotOp (complexInvolute _) ((𝔈).witt j) z ∈ (𝔈).grassmannPart p q) ∧
    (∀ z ∈ (𝔈).grassmannPart 0 q, CliffordGens.dotOp (complexInvolute _) ((𝔈).witt j) z = 0) ∧
    (∀ z ∈ (𝔈).grassmannPart n q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) z = 0) ∧
    (∀ p, ∀ z ∈ (𝔈).grassmannPart (p + 1) q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) z = 0 →
      ∃ y ∈ (𝔈).grassmannPart p q, CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) y = z) ∧
    (∀ z ∈ (𝔈).grassmannPart 0 q,
      CliffordGens.wedgeOp (complexInvolute _) ((𝔈).wittDagger j) z = 0 → z = 0) ∧
    ∀ p, ∀ z ∈ (𝔈).grassmannPart p q,
      CliffordGens.dotOp (complexInvolute _) ((𝔈).witt j) z = 0 →
      ∃ y ∈ (𝔈).grassmannPart (p + 1) q, CliffordGens.dotOp (complexInvolute _) ((𝔈).witt j) y = z :=
  ⟨fun _ _ hz => ((𝔈).wedgeOp_wittDagger_mem _ complexInvolute_G j hz).1,
    fun _ _ hz => ((𝔈).dotOp_witt_mem _ complexInvolute_G j).1 hz,
    fun _ hz => ((𝔈).dotOp_witt_mem _ complexInvolute_G j (p := 0)).2 hz,
    fun _ hz => ((𝔈).wedgeOp_wittDagger_mem _ complexInvolute_G j hz).2 rfl,
    (𝔈).exact_wittDagger_wedge _ complexInvolute_G complexInvolute_complexInvolute j q⟩

/-! ## The example `n = 2` -/

/-- **[BDeSS11b, §4], p. 13**: in `ℂ_4`, `𝔸^{(0)}_4` is spanned by
`f₁f₁†f₂f₂†, f₁f₁†f₂†f₂, f₁†f₁f₂f₂†, f₁†f₁f₂†f₂, f₁f₂†, f₂f₁†`, and also by
`1, f₁† ∧ f₁, f₂† ∧ f₂, f₁† ∧ f₂, f₁ ∧ f₂†, f₁† ∧ f₂† ∧ f₁ ∧ f₂`, which span `ℂ^{(0)}_4`. -/
theorem example_jSpace_zero :
    (complexEucGens (2 + 2)).jSpace 0 = Submodule.span ℂ (complexEucGens (2 + 2)).exampleCells ∧
      Submodule.span ℂ (complexEucGens (2 + 2)).exampleCells =
        Submodule.span ℂ (complexEucGens (2 + 2)).exampleGrassmann ∧
      Submodule.span ℂ (complexEucGens (2 + 2)).exampleGrassmann =
        (complexEucGens (2 + 2)).grassmannDiag 0 := by
  refine ⟨?_, (complexEucGens (2 + 2)).span_exampleCells,
    (complexEucGens (2 + 2)).span_exampleGrassmann⟩
  rw [(complexEucGens (2 + 2)).span_exampleCells, (complexEucGens (2 + 2)).span_exampleGrassmann,
    grassmannDiag_eq_jSpace]

end CliffordAnalysis
