/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Scalar.FischerKernel

/-!
# The rank of a function of two rows of variables

[Fis18, §9, (65), pp. 52–54]. A polynomial `A(ξ; x)` in the rows `ξ₁, …, ξ_ν` and
`x₁, …, xₙ` can be written in many ways as

  `A(ξ; x) = Q₁(ξ) P₁(x) + ⋯ + Q_ρ(ξ) P_ρ(x)`   (65)

(`twoRowRep`). The `x`-Schar and the `ξ`-Schar of `A` and the equality of their ranks are in
`Scalar/FischerIsobaricPolar.lean`; this module adds the rank of `A` itself.

* p. 52: the *rank* of `A ≠ 0` is the least `ρ` for which a representation (65) exists, and
  `A = 0` has rank `0` (`twoRowRank`; with `ρ = 0` allowed, the empty sum gives `A = 0` rank `0`
  by the same definition). A representation with this least `ρ` is *shortest*
  (`exists_twoRowRep_twoRowRank`).
* p. 52: the `x`-Schar lies in the smallest Schar containing `P₁, …, P_ρ`
  (`twoRowXSchar_twoRowRep_le`); p. 53: if `Q₁, …, Q_ρ` are linearly independent, it equals
  that Schar (`twoRowXSchar_twoRowRep`), and analogously for the `ξ`-Schar
  (`twoRowXiSchar_twoRowRep_le`, `twoRowXiSchar_twoRowRep`).
* p. 53: the rank of `A` is the common rank of its `x`-Schar and its `ξ`-Schar, a definition
  independent of the representations (`twoRowRank_eq_finrank_twoRowXSchar`,
  `twoRowRank_eq_finrank_twoRowXiSchar`); a representation is shortest exactly when it is
  *doubly linearly independent*, both the `Pₖ` and the `Qₖ` linearly independent
  (`twoRowRank_twoRowRep_eq_iff`).
* p. 54: if `A` has rank `ρ` and `P₁, …, P_ρ` are linearly independent functions of the
  `x`-Schar, there is one and only one representation (65) with exactly these `Pₖ`
  (`existsUnique_twoRowRep`, from `twoRowRep_left_injective`).
* p. 54: `A` is a *two-row function over* a Schar `(F)` of functions of `x` when it has a
  representation (65) with all `Pₖ` in `(F)`, which happens exactly when the `x`-Schar of `A`
  lies in `(F)` (`exists_twoRowRep_mem_iff`); likewise over a Schar `(H)` of functions of `ξ`
  (`exists_twoRowRep_mem_left_iff`), and over `(F)` and `(H)` at once with one representation
  (`exists_twoRowRep_mem_mem_iff`), since every shortest representation has its `Pₖ` in the
  `x`-Schar and its `Qₖ` in the `ξ`-Schar (`twoRowXSchar_eq_span_of_twoRowRank_eq`,
  `twoRowXiSchar_eq_span_of_twoRowRank_eq`).

Fischer's coefficients are complex; here they are real. Fischer proves the equality of the
`x`-Schar with the span of the `Pₖ` by choosing `ρ` points `ξ^(α)` with `|Q_β(ξ^(α))| ≠ 0`
(the footnote on p. 53); here a linear form vanishing on the `x`-Schar but not on some `Pₖ`
would give a nontrivial vanishing combination of the `Qₖ`. The source's hypothesis `ρ > 0` in
the uniqueness statement of p. 54 is not needed. The footnote on p. 53 itself (the rank of a
system `Q₁, …, Q_ρ` as the rank of the matrix `Q_β(ξ^(α))`) and the characterization of the rank
by the vanishing of the `(ρ + 1)`-rowed determinants `|A(ξ^(α); x^(β))|` (pp. 53–54) are
`Scalar/FischerTwoRowDet.lean`. The use of two-row functions over given Scharen for kernels
is `Scalar/FischerKernel.lean`, which takes the condition `twoRowXSchar A ≤ S` proved
equivalent here.

See the reference key in `references.md`.
-/

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n ν : ℕ}

/-! ### Representations (65) -/

/-- **A representation (65)** [Fis18, §9, (65), p. 52]:
`A(ξ; x) = Q₁(ξ) P₁(x) + ⋯ + Q_ρ(ξ) P_ρ(x)`, the `Qₖ` functions of `ξ` alone and the `Pₖ`
functions of `x` alone, indexed by any finite type. -/
def twoRowRep {ι : Type*} [Fintype ι] (Q : ι → MvPolynomial (Fin ν) ℝ)
    (P : ι → MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin ν ⊕ Fin n) ℝ :=
  ∑ k, rename Sum.inl (Q k) * rename Sum.inr (P k)

/-- The specialization of (65) at `ξ = p` is `∑ₖ Qₖ(p) Pₖ(x)`. -/
theorem twoRowSpecRight_twoRowRep {ι : Type*} [Fintype ι] (Q : ι → MvPolynomial (Fin ν) ℝ)
    (P : ι → MvPolynomial (Fin n) ℝ) (p : Fin ν → ℝ) :
    twoRowSpecRight (twoRowRep Q P) p = ∑ k, eval p (Q k) • P k := by
  simp only [twoRowRep, twoRowSpecRight, map_sum, map_mul, aeval_rename, Sum.elim_comp_inl,
    Sum.elim_comp_inr, aeval_C_comp, aeval_X_left_apply, smul_eq_C_mul]

/-- Exchanging the two rows exchanges the `Qₖ` and the `Pₖ`. -/
theorem rename_sumComm_twoRowRep {ι : Type*} [Fintype ι] (Q : ι → MvPolynomial (Fin ν) ℝ)
    (P : ι → MvPolynomial (Fin n) ℝ) :
    rename (Equiv.sumComm (Fin ν) (Fin n)) (twoRowRep Q P) = twoRowRep P Q := by
  simp only [twoRowRep, map_sum, map_mul, rename_rename]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm]
  rfl

/-- The specialization of (65) at `x = q` is `∑ₖ Pₖ(q) Qₖ(ξ)`. -/
theorem twoRowSpecLeft_twoRowRep {ι : Type*} [Fintype ι] (Q : ι → MvPolynomial (Fin ν) ℝ)
    (P : ι → MvPolynomial (Fin n) ℝ) (q : Fin n → ℝ) :
    twoRowSpecLeft (twoRowRep Q P) q = ∑ k, eval q (P k) • Q k := by
  rw [← twoRowSpecRight_rename_sumComm, rename_sumComm_twoRowRep, twoRowSpecRight_twoRowRep]

/-- Re-indexing a representation (65) by an equivalence does not change `A`. -/
theorem twoRowRep_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι)
    (Q : ι → MvPolynomial (Fin ν) ℝ) (P : ι → MvPolynomial (Fin n) ℝ) :
    twoRowRep (Q ∘ e) (P ∘ e) = twoRowRep Q P :=
  Fintype.sum_equiv e _ _ fun _ => rfl

/-- Substituting `P'ₖ = ∑ⱼ cₖⱼ Pⱼ` into a representation (65): `∑ₖ Qₖ P'ₖ = ∑ⱼ (∑ₖ cₖⱼ Qₖ) Pⱼ`. -/
theorem twoRowRep_eq_of_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Q : ι → MvPolynomial (Fin ν) ℝ) (P' : ι → MvPolynomial (Fin n) ℝ)
    (P : κ → MvPolynomial (Fin n) ℝ) (c : ι → κ → ℝ) (h : ∀ k, P' k = ∑ j, c k j • P j) :
    twoRowRep Q P' = twoRowRep (fun j => ∑ k, c k j • Q k) P := by
  simp only [twoRowRep, h, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]

/-- Every `A(ξ; x)` has a representation (65) whose `Pₖ` lie in its `x`-Schar: the rows
`∑_b c_{ab} x^b` of its coefficient matrix, against the `ξ^a`. -/
theorem exists_twoRowRep_mem_twoRowXSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (Q : ι → MvPolynomial (Fin ν) ℝ)
      (P : ι → MvPolynomial (Fin n) ℝ), A = twoRowRep Q P ∧ ∀ k, P k ∈ twoRowXSchar A := by
  refine ⟨twoRowLeftExps A, inferInstance, fun a => monomial (a : Fin ν →₀ ℕ) (1 : ℝ),
    fun a => finsetMonomialMap (twoRowRightExps A) (twoRowMatrix A a), ?_,
    fun a => by rw [twoRowXSchar_eq]; exact Submodule.subset_span ⟨a, rfl⟩⟩
  have hl : ∀ q : MvPolynomial (Fin ν) ℝ,
      aeval ((X : Fin ν ⊕ Fin n → MvPolynomial (Fin ν ⊕ Fin n) ℝ) ∘ Sum.inl) q =
        rename Sum.inl q := fun q => by
    induction q using MvPolynomial.induction_on <;> simp_all
  have hr : ∀ q : MvPolynomial (Fin n) ℝ,
      aeval ((X : Fin ν ⊕ Fin n → MvPolynomial (Fin ν ⊕ Fin n) ℝ) ∘ Sum.inr) q =
        rename Sum.inr q := fun q => by
    induction q using MvPolynomial.induction_on <;> simp_all
  conv_lhs => rw [← aeval_X_left_apply A, aeval_eq_sum_twoRowMatrix]
  simp only [twoRowRep, hl, hr, finsetMonomialMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum,
    map_smul, Finset.mul_sum, mul_smul_comm, twoRowMatrix_apply]

/-! ### The `x`-Schar and the `ξ`-Schar of a representation -/

/-- **The `x`-Schar lies in the span of the `Pₖ`** [Fis18, §9, p. 52]: for every representation
(65), `x`-Schar `≤` the smallest Schar containing `P₁, …, P_ρ`. -/
theorem twoRowXSchar_twoRowRep_le {ι : Type*} [Fintype ι] (Q : ι → MvPolynomial (Fin ν) ℝ)
    (P : ι → MvPolynomial (Fin n) ℝ) :
    twoRowXSchar (twoRowRep Q P) ≤ Submodule.span ℝ (Set.range P) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  rw [twoRowSpecRight_twoRowRep]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- **With linearly independent `Qₖ`, the `x`-Schar is the span of the `Pₖ`**
[Fis18, §9, p. 53]: if `Q₁, …, Q_ρ` are linearly independent, the smallest Schar containing
`P₁, …, P_ρ` is the `x`-Schar of `A`. In place of Fischer's points `ξ^(α)` with
`|Q_β(ξ^(α))| ≠ 0`: a linear form vanishing on the `x`-Schar makes `∑ₖ ℓ(Pₖ) Qₖ` vanish at
every point, hence vanish, so `ℓ(Pₖ) = 0` for all `k`. -/
theorem twoRowXSchar_twoRowRep {ι : Type*} [Fintype ι] {Q : ι → MvPolynomial (Fin ν) ℝ}
    (hQ : LinearIndependent ℝ Q) (P : ι → MvPolynomial (Fin n) ℝ) :
    twoRowXSchar (twoRowRep Q P) = Submodule.span ℝ (Set.range P) := by
  refine le_antisymm (twoRowXSchar_twoRowRep_le Q P) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  by_contra hnot
  obtain ⟨l, hlk, hlW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have h0 : ∀ p, l (twoRowSpecRight (twoRowRep Q P) p) = 0 := fun p => by
    have hm : l (twoRowSpecRight (twoRowRep Q P) p) ∈ (twoRowXSchar (twoRowRep Q P)).map l :=
      Submodule.mem_map_of_mem (twoRowSpecRight_mem_twoRowXSchar _ p)
    rw [hlW] at hm
    exact (Submodule.mem_bot ℝ).mp hm
  have hsum : ∑ j, l (P j) • Q j = 0 := MvPolynomial.funext fun p => by
    have := h0 p
    rw [twoRowSpecRight_twoRowRep, map_sum] at this
    simp only [map_smul, smul_eq_mul] at this
    simp only [map_sum, smul_eval, map_zero, ← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact hlk (Fintype.linearIndependent_iff.mp hQ _ hsum k)

/-- The `ξ`-Schar lies in the span of the `Qₖ` [Fis18, §9, p. 53, "analog"]. -/
theorem twoRowXiSchar_twoRowRep_le {ι : Type*} [Fintype ι] (Q : ι → MvPolynomial (Fin ν) ℝ)
    (P : ι → MvPolynomial (Fin n) ℝ) :
    twoRowXiSchar (twoRowRep Q P) ≤ Submodule.span ℝ (Set.range Q) := by
  rw [← twoRowXSchar_rename_sumComm, rename_sumComm_twoRowRep]
  exact twoRowXSchar_twoRowRep_le P Q

/-- With linearly independent `Pₖ`, the `ξ`-Schar is the span of the `Qₖ`
[Fis18, §9, p. 53, "analog"]. -/
theorem twoRowXiSchar_twoRowRep {ι : Type*} [Fintype ι] (Q : ι → MvPolynomial (Fin ν) ℝ)
    {P : ι → MvPolynomial (Fin n) ℝ} (hP : LinearIndependent ℝ P) :
    twoRowXiSchar (twoRowRep Q P) = Submodule.span ℝ (Set.range Q) := by
  rw [← twoRowXSchar_rename_sumComm, rename_sumComm_twoRowRep]
  exact twoRowXSchar_twoRowRep hP Q

/-! ### The rank -/

/-- **The rank of `A(ξ; x)`** [Fis18, §9, p. 52]: the least `ρ` for which a representation
(65) `A = Q₁(ξ) P₁(x) + ⋯ + Q_ρ(ξ) P_ρ(x)` exists; `A = 0` has rank `0`, the empty sum. -/
def twoRowRank (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) : ℕ :=
  sInf {ρ | ∃ (Q : Fin ρ → MvPolynomial (Fin ν) ℝ) (P : Fin ρ → MvPolynomial (Fin n) ℝ),
    A = twoRowRep Q P}

/-- Every `A(ξ; x)` has a representation (65) with `ρ = finrank` of its `x`-Schar, the `Pₖ` a
basis of the `x`-Schar. -/
theorem exists_twoRowRep_finrank (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    ∃ Q : Fin (Module.finrank ℝ (twoRowXSchar A)) → MvPolynomial (Fin ν) ℝ,
      A = twoRowRep Q fun j => (Module.finBasis ℝ (twoRowXSchar A) j : MvPolynomial (Fin n) ℝ) := by
  obtain ⟨ι, _, Q, P, hA, hP⟩ := exists_twoRowRep_mem_twoRowXSchar A
  set b := Module.finBasis ℝ (twoRowXSchar A)
  refine ⟨_, hA.trans (twoRowRep_eq_of_eq_sum Q P _ (fun k j => b.repr ⟨P k, hP k⟩ j) ?_)⟩
  intro k
  have := congrArg Subtype.val (b.sum_repr ⟨P k, hP k⟩)
  rw [Submodule.coe_sum] at this
  simp only [Submodule.coe_smul] at this
  exact this.symm

/-- Every representation (65) has at least `finrank` of the `x`-Schar terms. -/
theorem finrank_twoRowXSchar_le {ι : Type*} [Fintype ι] (Q : ι → MvPolynomial (Fin ν) ℝ)
    (P : ι → MvPolynomial (Fin n) ℝ) :
    Module.finrank ℝ (twoRowXSchar (twoRowRep Q P)) ≤ Fintype.card ι :=
  haveI := FiniteDimensional.span_of_finite ℝ (Set.finite_range P)
  (Submodule.finrank_mono (twoRowXSchar_twoRowRep_le Q P)).trans (finrank_range_le_card P)

/-- **The rank is the rank of the `x`-Schar** [Fis18, §9, p. 53]: the least `ρ` in (65) is the
dimension of the `x`-Schar of `A(ξ; x)`, "a definition of the rank independent of the
representations (65)". -/
theorem twoRowRank_eq_finrank_twoRowXSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    twoRowRank A = Module.finrank ℝ (twoRowXSchar A) := by
  obtain ⟨Q, hQ⟩ := exists_twoRowRep_finrank A
  refine le_antisymm (Nat.sInf_le ⟨Q, _, hQ⟩) ?_
  obtain ⟨Q', P', hA⟩ := Nat.sInf_mem (s := {ρ | ∃ (Q : Fin ρ → MvPolynomial (Fin ν) ℝ)
    (P : Fin ρ → MvPolynomial (Fin n) ℝ), A = twoRowRep Q P}) ⟨_, Q, _, hQ⟩
  have := finrank_twoRowXSchar_le Q' P'
  rw [← hA, Fintype.card_fin] at this
  exact this

/-- **The rank is the rank of the `ξ`-Schar** [Fis18, §9, p. 53]. -/
theorem twoRowRank_eq_finrank_twoRowXiSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    twoRowRank A = Module.finrank ℝ (twoRowXiSchar A) := by
  rw [twoRowRank_eq_finrank_twoRowXSchar, finrank_twoRowXSchar_eq_finrank_twoRowXiSchar]

/-- `A(ξ; x)` has a shortest representation [Fis18, §9, p. 52]: one with `ρ` its rank. -/
theorem exists_twoRowRep_twoRowRank (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    ∃ (Q : Fin (twoRowRank A) → MvPolynomial (Fin ν) ℝ)
      (P : Fin (twoRowRank A) → MvPolynomial (Fin n) ℝ), A = twoRowRep Q P := by
  obtain ⟨Q, hQ⟩ := exists_twoRowRep_finrank A
  exact Nat.sInf_mem (s := {ρ | ∃ (Q : Fin ρ → MvPolynomial (Fin ν) ℝ)
    (P : Fin ρ → MvPolynomial (Fin n) ℝ), A = twoRowRep Q P}) ⟨_, Q, _, hQ⟩

/-- A shortest representation, with its length as a free variable. -/
theorem exists_twoRowRep_shortest (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    ∃ (ρ : ℕ) (Q : Fin ρ → MvPolynomial (Fin ν) ℝ) (P : Fin ρ → MvPolynomial (Fin n) ℝ),
      A = twoRowRep Q P ∧ twoRowRank A = ρ := by
  obtain ⟨Q, P, hA⟩ := exists_twoRowRep_twoRowRank A
  exact ⟨_, Q, P, hA, rfl⟩

/-- Every representation (65) has at least `rank A` terms [Fis18, §9, p. 52]. -/
theorem twoRowRank_twoRowRep_le {ρ : ℕ} (Q : Fin ρ → MvPolynomial (Fin ν) ℝ)
    (P : Fin ρ → MvPolynomial (Fin n) ℝ) : twoRowRank (twoRowRep Q P) ≤ ρ :=
  Nat.sInf_le ⟨Q, P, rfl⟩

/-- **Shortest means doubly linearly independent** [Fis18, §9, pp. 52–53]: a representation
(65) is a shortest one exactly when both `P₁, …, P_ρ` and `Q₁, …, Q_ρ` are linearly
independent ("doppeltlinearunabhängig"). -/
theorem twoRowRank_twoRowRep_eq_iff {ρ : ℕ} (Q : Fin ρ → MvPolynomial (Fin ν) ℝ)
    (P : Fin ρ → MvPolynomial (Fin n) ℝ) :
    twoRowRank (twoRowRep Q P) = ρ ↔ LinearIndependent ℝ Q ∧ LinearIndependent ℝ P := by
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range P)
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range Q)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
      refine le_antisymm ?_ (finrank_range_le_card Q |>.trans_eq (Fintype.card_fin ρ))
      calc ρ = Module.finrank ℝ (twoRowXiSchar (twoRowRep Q P)) := by
            rw [← twoRowRank_eq_finrank_twoRowXiSchar, h]
        _ ≤ _ := Submodule.finrank_mono (twoRowXiSchar_twoRowRep_le Q P)
    · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
      refine le_antisymm ?_ (finrank_range_le_card P |>.trans_eq (Fintype.card_fin ρ))
      calc ρ = Module.finrank ℝ (twoRowXSchar (twoRowRep Q P)) := by
            rw [← twoRowRank_eq_finrank_twoRowXSchar, h]
        _ ≤ _ := Submodule.finrank_mono (twoRowXSchar_twoRowRep_le Q P)
  · rintro ⟨hQ, hP⟩
    rw [twoRowRank_eq_finrank_twoRowXSchar, twoRowXSchar_twoRowRep hQ, finrank_span_eq_card hP,
      Fintype.card_fin]

/-- In a shortest representation the `Pₖ` span the `x`-Schar [Fis18, §9, pp. 53–54]. -/
theorem twoRowXSchar_eq_span_of_twoRowRank_eq {ρ : ℕ} {Q : Fin ρ → MvPolynomial (Fin ν) ℝ}
    {P : Fin ρ → MvPolynomial (Fin n) ℝ} (h : twoRowRank (twoRowRep Q P) = ρ) :
    twoRowXSchar (twoRowRep Q P) = Submodule.span ℝ (Set.range P) :=
  twoRowXSchar_twoRowRep ((twoRowRank_twoRowRep_eq_iff Q P).mp h).1 P

/-- In a shortest representation the `Qₖ` span the `ξ`-Schar [Fis18, §9, pp. 53–54]. -/
theorem twoRowXiSchar_eq_span_of_twoRowRank_eq {ρ : ℕ} {Q : Fin ρ → MvPolynomial (Fin ν) ℝ}
    {P : Fin ρ → MvPolynomial (Fin n) ℝ} (h : twoRowRank (twoRowRep Q P) = ρ) :
    twoRowXiSchar (twoRowRep Q P) = Submodule.span ℝ (Set.range Q) :=
  twoRowXiSchar_twoRowRep Q ((twoRowRank_twoRowRep_eq_iff Q P).mp h).2

/-! ### Given `Pₖ`: one and only one representation -/

/-- With linearly independent `Pₖ`, the `Qₖ` of a representation (65) are determined by `A`. -/
theorem twoRowRep_left_injective {ι : Type*} [Fintype ι] {P : ι → MvPolynomial (Fin n) ℝ}
    (hP : LinearIndependent ℝ P) :
    Function.Injective fun Q : ι → MvPolynomial (Fin ν) ℝ => twoRowRep Q P := by
  intro Q Q' h
  funext k
  refine MvPolynomial.funext fun p => ?_
  have hp := congrArg (twoRowSpecRight · p) h
  simp only [twoRowSpecRight_twoRowRep] at hp
  have hsub : ∑ j, (eval p (Q j) - eval p (Q' j)) • P j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, hp, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hP _ hsub k)

/-- **One and only one representation with given `Pₖ`** [Fis18, §9, p. 54]: if `A(ξ; x)` has
rank `ρ` and `P₁, …, P_ρ` are linearly independent functions of its `x`-Schar, there is
exactly one representation (65) in which these `Pₖ` occur. The source assumes `ρ > 0`. -/
theorem existsUnique_twoRowRep (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    {P : Fin (twoRowRank A) → MvPolynomial (Fin n) ℝ} (hP : LinearIndependent ℝ P)
    (hPA : ∀ k, P k ∈ twoRowXSchar A) :
    ∃! Q : Fin (twoRowRank A) → MvPolynomial (Fin ν) ℝ, A = twoRowRep Q P := by
  refine existsUnique_of_exists_of_unique ?_ fun Q Q' hQ hQ' =>
    twoRowRep_left_injective hP (hQ.symm.trans hQ')
  have hspan : Submodule.span ℝ (Set.range P) = twoRowXSchar A := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨k, rfl⟩
      exact hPA k
    · rw [finrank_span_eq_card hP, Fintype.card_fin, twoRowRank_eq_finrank_twoRowXSchar]
  obtain ⟨ι, _, Q, P', hA, hP'⟩ := exists_twoRowRep_mem_twoRowXSchar A
  have hc : ∀ k, ∃ c : Fin (twoRowRank A) → ℝ, ∑ j, c j • P j = P' k := fun k =>
    Submodule.mem_span_range_iff_exists_fun ℝ |>.mp (hspan ▸ hP' k)
  choose c hc using hc
  exact ⟨_, hA.trans (twoRowRep_eq_of_eq_sum Q P' P c fun k => (hc k).symm)⟩

/-! ### Two-row functions over given Scharen -/

/-- **Two-row functions over `(F)`** [Fis18, §9, p. 54]: `A(ξ; x)` has a representation (65)
with all `Pₖ` in a Schar `(F)` of functions of `x` exactly when its `x`-Schar lies in `(F)`. -/
theorem exists_twoRowRep_mem_iff (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    (S : Submodule ℝ (MvPolynomial (Fin n) ℝ)) :
    (∃ (ρ : ℕ) (Q : Fin ρ → MvPolynomial (Fin ν) ℝ) (P : Fin ρ → MvPolynomial (Fin n) ℝ),
      A = twoRowRep Q P ∧ ∀ k, P k ∈ S) ↔ twoRowXSchar A ≤ S := by
  constructor
  · rintro ⟨ρ, Q, P, rfl, hP⟩
    refine (twoRowXSchar_twoRowRep_le Q P).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact hP k
  · intro hS
    obtain ⟨ρ, Q, P, rfl, hr⟩ := exists_twoRowRep_shortest A
    refine ⟨ρ, Q, P, rfl, fun k => hS ?_⟩
    rw [twoRowXSchar_eq_span_of_twoRowRank_eq hr]
    exact Submodule.subset_span ⟨k, rfl⟩

/-- **Two-row functions over `(H)`** [Fis18, §9, p. 54]: `A(ξ; x)` has a representation (65)
with all `Qₖ` in a Schar `(H)` of functions of `ξ` exactly when its `ξ`-Schar lies in `(H)`. -/
theorem exists_twoRowRep_mem_left_iff (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    (T : Submodule ℝ (MvPolynomial (Fin ν) ℝ)) :
    (∃ (ρ : ℕ) (Q : Fin ρ → MvPolynomial (Fin ν) ℝ) (P : Fin ρ → MvPolynomial (Fin n) ℝ),
      A = twoRowRep Q P ∧ ∀ k, Q k ∈ T) ↔ twoRowXiSchar A ≤ T := by
  constructor
  · rintro ⟨ρ, Q, P, rfl, hQ⟩
    refine (twoRowXiSchar_twoRowRep_le Q P).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact hQ k
  · intro hT
    obtain ⟨ρ, Q, P, rfl, hr⟩ := exists_twoRowRep_shortest A
    refine ⟨ρ, Q, P, rfl, fun k => hT ?_⟩
    rw [twoRowXiSchar_eq_span_of_twoRowRank_eq hr]
    exact Submodule.subset_span ⟨k, rfl⟩

/-- **Two-row functions over `(F)`, `(H)`** [Fis18, §9, p. 54]: if `A(ξ; x)` is a two-row
function over `(F)` and over `(H)`, one representation (65) has at once all `Pₖ` in `(F)` and
all `Qₖ` in `(H)`, since every shortest representation does. -/
theorem exists_twoRowRep_mem_mem_iff (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    (S : Submodule ℝ (MvPolynomial (Fin n) ℝ)) (T : Submodule ℝ (MvPolynomial (Fin ν) ℝ)) :
    (∃ (ρ : ℕ) (Q : Fin ρ → MvPolynomial (Fin ν) ℝ) (P : Fin ρ → MvPolynomial (Fin n) ℝ),
      A = twoRowRep Q P ∧ (∀ k, P k ∈ S) ∧ ∀ k, Q k ∈ T) ↔
      twoRowXSchar A ≤ S ∧ twoRowXiSchar A ≤ T := by
  constructor
  · rintro ⟨ρ, Q, P, hA, hP, hQ⟩
    exact ⟨(exists_twoRowRep_mem_iff A S).mp ⟨ρ, Q, P, hA, hP⟩,
      (exists_twoRowRep_mem_left_iff A T).mp ⟨ρ, Q, P, hA, hQ⟩⟩
  · rintro ⟨hS, hT⟩
    obtain ⟨ρ, Q, P, rfl, hr⟩ := exists_twoRowRep_shortest A
    refine ⟨ρ, Q, P, rfl, fun k => hS ?_, fun k => hT ?_⟩
    · rw [twoRowXSchar_eq_span_of_twoRowRank_eq hr]
      exact Submodule.subset_span ⟨k, rfl⟩
    · rw [twoRowXiSchar_eq_span_of_twoRowRank_eq hr]
      exact Submodule.subset_span ⟨k, rfl⟩

end CliffordAnalysis
