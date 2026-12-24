/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeMonogenicRefinement

/-!
# The pieces of the Fischer decomposition for the `H`-action

[Lav10, §§2–3, pp. 2–5] on the `Cl_{0,m}`-valued polynomials, in the notation of
`Spherical/HodgeDeRhamFischer.lean` (`x = hodgeX m = −(x ∧)`, `x* = hodgeXStar m = −(x ·)`, the
words `hodgeOmega m w` of `Ω`, `H^s_k = hodgeDeRhamSubmodule m s k`), `O(m)` acting by
`formOrthogonalAction`.

* `IsFormIrreducible`, `IsFormEquivariant`, `FormPairwiseInequivalent` — irreducible `O(m)`-modules,
  `O(m)`-maps, families of pairwise inequivalent modules; `IsHodgeDeRhamCopy.isFormIrreducible`,
  `IsHodgeDeRhamCopy.eq_of_equiv`, `formPairwiseInequivalent_of_isHodgeDeRhamCopy` — copies of
  `H^s_k` are irreducible, and copies of different `H^s_k` inequivalent, `m ≥ 1`;
* **Theorem 1 over `0 ≤ s ≤ m`**: `iSupIndep_hodgeOmegaPieceFin`, `iSup_hodgeOmegaPieceFin`;
* **Remark 1**: `hodgeDeRhamSubmodule_eq_bot_iff` (`H^s_k = 0` exactly for `s ∈ {0, m}`, `k ≥ 1`);
  `hodgeOmegaPiece_zero_eq_bot`, `hodgeOmegaPiece_top_eq_bot`, `injOn_hodgeOmega`,
  `isHodgeDeRhamCopy_hodgeOmegaPiece` (`wH^s_k = 0` when `s = 0` and the first letter applied is
  `x ·`, or `s = m` and it is `x ∧`; otherwise `wH^s_k ≅ H^s_k`);
* **(9)**: `iSupIndep_harmonicFormRadialPiece`, `iSup_harmonicFormRadialPiece` —
  `P* = ⨁_{s,k,p} |x|^{2p} Ker^s_k Δ`;
* **Theorem 2**: `isFormIrreducible_hodgePieces`, `formPairwiseInequivalent_hodgePieces` — the
  pieces `H, x ∧ H, x · H, W` of `Ker^s_k Δ` ([DLS11, Lemma 3]) are irreducible and pairwise
  inequivalent;
* **§3, p. 5**: `exists_eq_iSup_euclideanGrade_of_invariant` — an `O(m)`-invariant subspace of
  `Cl_{0,m}` is a sum of `Cl^s`, through `euclideanGrade_eq_bot_or_eq_of_invariant`;
  `pinGroup_mul_euclideanPseudoscalar_mul_star` — for odd `m` the literal `Pin(m)`-action `r a r⁻¹`
  fixes `e_N`.

## The argument

Inequivalence is read off copies: an `O(m)`-isomorphism of a copy of `H^s_k` with a copy of
`H^{s'}_{k'}` composes to one `H^s_k ≅ H^{s'}_{k'}`, excluded by `hodgeDeRham_inequivalent'`.
(9) is [DLS11]'s graded Fischer decomposition `P^s_k = ⨁_p r^{2p} Ker^s_{k−2p} Δ` read along the
fibres of `(s, k, p) ↦ (s, k + 2p)`. For the invariant subspaces of `Cl_{0,m}`, the coordinate
reflections give the projections `(1 ∓ Λ(Rⱼ))/2` onto the `e_A` with `j ∈ A`, `j ∉ A`, whose
products are the projections onto single monomials and whose sums the grade projections.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔡⁺" => diracOuterOn (univ : Finset (Fin m))
local notation "𝔡⁻" => diracInnerOn (univ : Finset (Fin m))
local notation "𝔵⁺" => positionOuterOn (univ : Finset (Fin m))
local notation "𝔵⁻" => positionInnerOn (univ : Finset (Fin m))

/-! ### Irreducible and inequivalent `O(m)`-modules -/

/-- **`V` is `O(m)`-irreducible**: every invariant subspace of `V` is `0` or `V`. -/
def IsFormIrreducible (V : Submodule ℝ (CliffordPolynomial m)) : Prop :=
  ∀ U ≤ V, (∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ U, formOrthogonalAction A P ∈ U) →
    U = ⊥ ∨ U = V

/-- **`f : V → W` commutes with `O(m)`**: `w = A · v` gives `f w = A · f v`. -/
def IsFormEquivariant {V W : Submodule ℝ (CliffordPolynomial m)} (f : V →ₗ[ℝ] W) : Prop :=
  ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (v w : V),
    (w : CliffordPolynomial m) = formOrthogonalAction A v →
      (f w : CliffordPolynomial m) = formOrthogonalAction A (f v)

/-- **A family of pairwise inequivalent `O(m)`-modules**: no nonzero member is
`O(m)`-isomorphic to another member. -/
def FormPairwiseInequivalent {ι : Type*} (N : ι → Submodule ℝ (CliffordPolynomial m)) : Prop :=
  ∀ i j, i ≠ j → N i ≠ ⊥ → ∀ e : N i ≃ₗ[ℝ] N j, ¬IsFormEquivariant e.toLinearMap

/-- A subfamily of a pairwise inequivalent family is pairwise inequivalent. -/
theorem FormPairwiseInequivalent.comp {ι κ : Type*} {N : ι → Submodule ℝ (CliffordPolynomial m)}
    (h : FormPairwiseInequivalent N) {f : κ → ι} (hf : Function.Injective f) :
    FormPairwiseInequivalent (N ∘ f) :=
  fun i j hij hi e => h (f i) (f j) (fun e' => hij (hf e')) hi e

/-- An `O(m)`-isomorphism `H^s_k ≅ V` makes `V` a copy of `H^s_k`. -/
theorem isHodgeDeRhamCopy_of_equiv {s k : ℕ} {V : Submodule ℝ (CliffordPolynomial m)}
    (e : hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] V)
    (he : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s k),
      (e ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
        CliffordPolynomial m) = formOrthogonalAction A (e P)) :
    IsHodgeDeRhamCopy m s k V := by
  refine ⟨fun A P hP => ?_, e, he⟩
  obtain ⟨Q, hQ⟩ := e.surjective ⟨P, hP⟩
  have := he A Q
  rw [hQ] at this
  rw [← this]
  exact Submodule.coe_mem _

/-- `H^s_k` is a copy of itself. -/
theorem isHodgeDeRhamCopy_self (s k : ℕ) :
    IsHodgeDeRhamCopy m s k (hodgeDeRhamSubmodule m s k) :=
  isHodgeDeRhamCopy_of_equiv (LinearEquiv.refl _ _) fun _ _ => rfl

/-- The image of `H^s_k` under an `O(m)`-equivariant map injective on it is a copy of `H^s_k`. -/
theorem isHodgeDeRhamCopy_map {s k : ℕ} (f : Module.End ℝ (CliffordPolynomial m))
    (hf : ∀ (A : Matrix.orthogonalGroup (Fin m) ℝ) P,
      f (formOrthogonalAction A P) = formOrthogonalAction A (f P))
    (hinj : Set.InjOn f (hodgeDeRhamSubmodule m s k)) :
    IsHodgeDeRhamCopy m s k ((hodgeDeRhamSubmodule m s k).map f) :=
  isHodgeDeRhamCopy_of_equiv (linearEquivMapOfInjOn f _ hinj) fun A P => hf A P

/-- **A copy of `H^s_k` is irreducible**, `m ≥ 1`. -/
theorem IsHodgeDeRhamCopy.isFormIrreducible (hm : 1 ≤ m) {s k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : IsHodgeDeRhamCopy m s k V) :
    IsFormIrreducible V := by
  obtain ⟨hinv, e, he⟩ := hV
  intro U hU hUinv
  set U' : Submodule ℝ (CliffordPolynomial m) :=
    (U.comap (V.subtype ∘ₗ e.toLinearMap)).map (hodgeDeRhamSubmodule m s k).subtype
  have hU' : U' ≤ hodgeDeRhamSubmodule m s k := Submodule.map_subtype_le _ _
  have hU'inv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ U',
      formOrthogonalAction A P ∈ U' := by
    rintro A _ ⟨P, hP, rfl⟩
    refine ⟨⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩, ?_, rfl⟩
    change ((e _ : V) : CliffordPolynomial m) ∈ U
    rw [he]
    exact hUinv A _ hP
  rcases hodgeDeRham_eq_bot_or_eq_of_invariant' hm hU' hU'inv with h | h
  · left
    refine eq_bot_iff.2 fun Q hQ => ?_
    obtain ⟨P, hP⟩ := e.surjective ⟨Q, hU hQ⟩
    have hP' : (P : CliffordPolynomial m) ∈ U' := ⟨P, by
      change ((e P : V) : CliffordPolynomial m) ∈ U
      rw [hP]; exact hQ, rfl⟩
    rw [h, Submodule.mem_bot] at hP'
    have : P = 0 := Subtype.ext hP'
    rw [this, map_zero] at hP
    rw [Submodule.mem_bot]
    exact (congrArg Subtype.val hP).symm
  · right
    refine le_antisymm hU fun Q hQ => ?_
    obtain ⟨P, hP⟩ := e.surjective ⟨Q, hQ⟩
    have hP' : (P : CliffordPolynomial m) ∈ U' := by rw [h]; exact P.2
    obtain ⟨P', hP'U, hPP'⟩ := hP'
    have : P' = P := Subtype.ext hPP'
    subst this
    have hU1 : ((e P' : V) : CliffordPolynomial m) ∈ U := hP'U
    rwa [hP] at hU1

/-- **Copies of different `H^s_k` are inequivalent**: an `O(m)`-isomorphism between a nonzero copy
of `H^s_k` and a copy of `H^{s'}_{k'}` forces `(s, k) = (s', k')`, `m ≥ 1`. -/
theorem IsHodgeDeRhamCopy.eq_of_equiv (hm : 1 ≤ m) {s k s' k' : ℕ}
    {V W : Submodule ℝ (CliffordPolynomial m)} (hV : IsHodgeDeRhamCopy m s k V)
    (hW : IsHodgeDeRhamCopy m s' k' W) (hne : V ≠ ⊥) (e : V ≃ₗ[ℝ] W)
    (he : IsFormEquivariant e.toLinearMap) : s = s' ∧ k = k' := by
  obtain ⟨-, eV, heV⟩ := hV
  obtain ⟨-, eW, heW⟩ := hW
  set g : hodgeDeRhamSubmodule m s k ≃ₗ[ℝ] hodgeDeRhamSubmodule m s' k' :=
    (eV.trans e).trans eW.symm
  have hH : hodgeDeRhamSubmodule m s k ≠ ⊥ := by
    intro h0
    apply hne
    refine eq_bot_iff.2 fun Q hQ => ?_
    obtain ⟨P, hP⟩ := eV.surjective ⟨Q, hQ⟩
    have hP0 : (P : CliffordPolynomial m) = 0 := (Submodule.eq_bot_iff _).1 h0 _ P.2
    have : P = 0 := Subtype.ext hP0
    rw [this, map_zero] at hP
    rw [Submodule.mem_bot]
    exact (congrArg Subtype.val hP).symm
  have hH' : hodgeDeRhamSubmodule m s' k' ≠ ⊥ := by
    intro h0
    apply hH
    refine eq_bot_iff.2 fun Q hQ => ?_
    have hg0 : ((g ⟨Q, hQ⟩ : hodgeDeRhamSubmodule m s' k') : CliffordPolynomial m) = 0 :=
      (Submodule.eq_bot_iff _).1 h0 _ (g ⟨Q, hQ⟩).2
    have : g ⟨Q, hQ⟩ = 0 := Subtype.ext hg0
    have := congrArg Subtype.val (g.injective (this.trans g.map_zero.symm))
    rw [Submodule.mem_bot]
    exact this
  refine hodgeDeRham_inequivalent' hm hH hH' g fun A P => ?_
  -- `eW` intertwines, hence so does its inverse
  have key : ∀ Q : hodgeDeRhamSubmodule m s' k', ∀ w : W,
      (w : CliffordPolynomial m) = formOrthogonalAction A (eW Q) →
      (eW.symm w : CliffordPolynomial m) = formOrthogonalAction A Q := by
    intro Q w hw
    have h1 := heW A Q
    have : eW ⟨formOrthogonalAction A Q, formOrthogonalAction_mem_hodgeDeRham A Q.2⟩ = w :=
      Subtype.ext (h1.trans hw.symm)
    rw [← this, LinearEquiv.symm_apply_apply]
  refine key _ _ ?_
  simp only [g, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact he A (eV P) _ (heV A P)

/-- **Copies of pairwise different `H^s_k` are pairwise inequivalent**, `m ≥ 1`. -/
theorem formPairwiseInequivalent_of_isHodgeDeRhamCopy (hm : 1 ≤ m) {ι : Type*}
    {N : ι → Submodule ℝ (CliffordPolynomial m)} (idx : ι → ℕ × ℕ)
    (hcopy : ∀ i, N i ≠ ⊥ → IsHodgeDeRhamCopy m (idx i).1 (idx i).2 (N i))
    (hidx : ∀ i j, i ≠ j → N i ≠ ⊥ → N j ≠ ⊥ → idx i ≠ idx j) : FormPairwiseInequivalent N := by
  intro i j hij hi e he
  have hj : N j ≠ ⊥ := by
    intro h0
    apply hi
    refine eq_bot_iff.2 fun Q hQ => ?_
    have h1 : ((e ⟨Q, hQ⟩ : N j) : CliffordPolynomial m) = 0 :=
      (Submodule.eq_bot_iff _).1 h0 _ (e ⟨Q, hQ⟩).2
    have := congrArg Subtype.val (e.injective ((Subtype.ext h1 : e ⟨Q, hQ⟩ = 0).trans
      e.map_zero.symm))
    rw [Submodule.mem_bot]
    exact this
  obtain ⟨h1, h2⟩ := (hcopy i hi).eq_of_equiv hm (hcopy j hj) hi e he
  exact hidx i j hij hi hj (Prod.ext h1 h2)

/-- A linear map vanishing only at `0` on `S` is injective on `S`. -/
private theorem injOn_of_eq_zero {S : Submodule ℝ (CliffordPolynomial m)}
    {f : Module.End ℝ (CliffordPolynomial m)} (h : ∀ P ∈ S, f P = 0 → P = 0) : Set.InjOn f S :=
  fun a ha b hb hab => sub_eq_zero.1 (h _ (sub_mem ha hb) (by rw [map_sub, hab, sub_self]))

/-! ### Theorem 1 over `0 ≤ s ≤ m`, and Remark 1 -/

/-- **[Lav10, Theorem 1, (8)]**, the pieces `w H^s_k`, `0 ≤ s ≤ m`, `k ≥ 0`, `w ∈ Ω`. -/
abbrev hodgeOmegaPieceFin (m : ℕ) (i : (Fin (m + 1) × ℕ) × HodgeWord) :
    Submodule ℝ (CliffordPolynomial m) :=
  hodgeOmegaPiece m (((i.1.1 : ℕ), i.1.2), i.2)

/-- **[Lav10, Theorem 1, (8)]**: `P* = ⨁_{s=0}^m ⨁_k ⨁_{w ∈ Ω} w H^s_k`, `m ≥ 1`. -/
theorem iSupIndep_hodgeOmegaPieceFin (hm : 0 < m) : iSupIndep (hodgeOmegaPieceFin m) :=
  (iSupIndep_hodgeOmegaPiece hm).comp fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext (Fin.ext h.1.1) h.1.2) h.2

theorem iSup_hodgeOmegaPieceFin (hm : 0 < m) : ⨆ i, hodgeOmegaPieceFin m i = ⊤ := by
  rw [eq_top_iff, ← iSup_hodgeOmegaPiece hm]
  refine iSup_le fun i => ?_
  obtain ⟨⟨s, k⟩, w⟩ := i
  by_cases hs : s ≤ m
  · exact le_iSup_of_le ((⟨s, by omega⟩, k), w) le_rfl
  · change (hodgeDeRhamSubmodule m s k).map _ ≤ _
    rw [hodgeDeRhamSubmodule_eq_bot_of_lt (by omega), Submodule.map_bot]
    exact bot_le

/-- **[Lav10, Remark 1 (i)]**: for `0 ≤ s ≤ m`, `H^s_k = 0` exactly for `s ∈ {0, m}` and `k ≥ 1`,
`m ≥ 1`. -/
theorem hodgeDeRhamSubmodule_eq_bot_iff (hm : 1 ≤ m) {s k : ℕ} (hs : s ≤ m) :
    hodgeDeRhamSubmodule m s k = ⊥ ↔ (s = 0 ∨ s = m) ∧ 1 ≤ k := by
  constructor
  · intro h
    by_contra hc
    refine hodgeDeRhamSubmodule_ne_bot (m := m) (s := s) (k := k) ?_ h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact mem_hodgeIndexSet_zero hs
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  · rintro ⟨h | h, hk⟩
    · subst h; exact (hodgeDeRhamSubmodule_zero_top_eq_bot hk).1
    · subst h; exact (hodgeDeRhamSubmodule_zero_top_eq_bot hk).2

/-- The words whose first letter (the one applied first) is `x ·`: `x*(xx*)^p`, `(xx*)^{p+1}`. -/
def HodgeWord.StartsInner : HodgeWord → Prop
  | .xStar _ => True
  | .xxStar _ => True
  | _ => False

/-- The words whose first letter is `x ∧`: `x(x*x)^p`, `(x*x)^{p+1}`. -/
def HodgeWord.StartsOuter : HodgeWord → Prop
  | .x _ => True
  | .xStarX _ => True
  | _ => False

/-- `w = w' x*` for a word starting with `x ·`. -/
private theorem hodgeOmega_eq_mul_hodgeXStar {w : HodgeWord} (hw : w.StartsInner) :
    ∃ w' : Module.End ℝ (CliffordPolynomial m), hodgeOmega m w = w' * hodgeXStar m := by
  cases w with
  | xStar p => exact ⟨(hodgeXStar m * hodgeX m) ^ p, (mul_pow_mul _ _ p).symm⟩
  | xxStar p => exact ⟨(hodgeX m * hodgeXStar m) ^ p * hodgeX m, by
      rw [hodgeOmega, pow_succ, mul_assoc]⟩
  | _ => exact absurd hw id

/-- `w = w' x` for a word starting with `x ∧`. -/
private theorem hodgeOmega_eq_mul_hodgeX {w : HodgeWord} (hw : w.StartsOuter) :
    ∃ w' : Module.End ℝ (CliffordPolynomial m), hodgeOmega m w = w' * hodgeX m := by
  cases w with
  | x p => exact ⟨(hodgeX m * hodgeXStar m) ^ p, (mul_pow_mul _ _ p).symm⟩
  | xStarX p => exact ⟨(hodgeXStar m * hodgeX m) ^ p * hodgeXStar m, by
      rw [hodgeOmega, pow_succ, mul_assoc]⟩
  | _ => exact absurd hw id

/-- **[Lav10, Remark 1 (ii)]**: `w H^0_k = 0` for a word `w` starting with `x ·`. -/
theorem hodgeOmegaPiece_zero_eq_bot {w : HodgeWord} (hw : w.StartsInner) (k : ℕ) :
    hodgeOmegaPiece m ((0, k), w) = ⊥ := by
  obtain ⟨w', hw'⟩ := hodgeOmega_eq_mul_hodgeXStar (m := m) hw
  refine eq_bot_iff.2 ?_
  rintro _ ⟨h, hh, rfl⟩
  rw [Submodule.mem_bot, hw', mul_apply_eq_comp, hodgeXStar_apply,
    positionInnerOn_of_mem_grade_zero (hodgeDeRham_le_formPolynomials _ _ hh).1, neg_zero,
    map_zero]

/-- **[Lav10, Remark 1 (ii)]**: `w H^m_k = 0` for a word `w` starting with `x ∧`. -/
theorem hodgeOmegaPiece_top_eq_bot {w : HodgeWord} (hw : w.StartsOuter) (k : ℕ) :
    hodgeOmegaPiece m ((m, k), w) = ⊥ := by
  obtain ⟨w', hw'⟩ := hodgeOmega_eq_mul_hodgeX (m := m) hw
  refine eq_bot_iff.2 ?_
  rintro _ ⟨h, hh, rfl⟩
  rw [Submodule.mem_bot, hw', mul_apply_eq_comp, hodgeX_apply,
    positionOuterOn_of_mem_grade_top (hodgeDeRham_le_formPolynomials _ _ hh).1, neg_zero,
    map_zero]

/-- The words are injective on `H^s_k` outside the two cases of Remark 1 (ii), `m ≥ 1`. -/
theorem injOn_hodgeOmega (hm : 0 < m) {s k : ℕ} {w : HodgeWord} (h0 : s = 0 → ¬w.StartsInner)
    (h1 : s = m → ¬w.StartsOuter) : Set.InjOn (hodgeOmega m w) (hodgeDeRhamSubmodule m s k) := by
  refine injOn_of_eq_zero fun P hP hw => ?_
  have hF := hodgeDeRham_le_formPolynomials _ _ hP
  obtain ⟨-, hd, hδ⟩ := mem_hodgeDeRham_iff_form.1 hP
  rcases Nat.lt_or_ge m s with hms | hsm
  · exact eq_zero_of_mem_gradePolynomials_of_lt hms hF.1
  have hp : ∀ p : ℕ, ∀ Q, ((-1 : ℝ) ^ p) • polynomialRadiusPowerLinearMap p Q = 0 → Q = 0 :=
    fun p Q hQ => by
      have := (smul_eq_zero.1 hQ).resolve_left (pow_ne_zero _ (by norm_num))
      rw [polynomialRadiusPowerLinearMap_apply] at this
      exact polynomialRadiusPower_injective hm p (this.trans (by
        rw [← polynomialRadiusPowerLinearMap_apply, map_zero]))
  have hX : 𝔵⁺ P = 0 → s ≠ m → P = 0 := fun h hne =>
    injOn_positionOuterOn (Or.inl (by omega)) hP (zero_mem _) (h.trans (map_zero _).symm)
  have hXs : 𝔵⁻ P = 0 → s ≠ 0 → P = 0 := fun h hne =>
    injOn_positionInnerOn (Or.inl (by omega)) hP (zero_mem _) (h.trans (map_zero _).symm)
  cases w with
  | one => exact hw
  | x p =>
    rw [hodgeOmega_x_apply] at hw
    exact hX (neg_eq_zero.1 (hp p _ hw)) fun h => h1 h trivial
  | xStar p =>
    rw [hodgeOmega_xStar_apply] at hw
    exact hXs (neg_eq_zero.1 (hp p _ hw)) fun h => h0 h trivial
  | xxStar p =>
    rw [hodgeOmega_xxStar_apply] at hw
    have h := congrArg 𝔡⁻ (hp p _ hw)
    rw [diracInnerOn_positionOuterOn_positionInnerOn hF, hδ, map_zero, map_zero, add_zero,
      map_zero] at h
    refine hXs ((smul_eq_zero.1 h).resolve_left ?_) fun h => h0 h trivial
    have : (s : ℝ) ≤ m := by exact_mod_cast hsm
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    intro h; linarith
  | xStarX p =>
    rw [hodgeOmega_xStarX_apply] at hw
    have h := congrArg 𝔡⁺ (hp p _ hw)
    rw [diracOuterOn_positionInnerOn_positionOuterOn hF, hd, map_zero, map_zero, add_zero,
      map_zero] at h
    refine hX ((smul_eq_zero.1 h).resolve_left ?_) fun h => h1 h trivial
    have : (0 : ℝ) ≤ s := s.cast_nonneg
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    intro h; linarith

/-- **[Lav10, Remark 1 (ii)]**: outside those cases `w H^s_k ≅ H^s_k` as `O(m)`-modules,
`m ≥ 1`. -/
theorem isHodgeDeRhamCopy_hodgeOmegaPiece (hm : 0 < m) {s k : ℕ} {w : HodgeWord}
    (h0 : s = 0 → ¬w.StartsInner) (h1 : s = m → ¬w.StartsOuter) :
    IsHodgeDeRhamCopy m s k (hodgeOmegaPiece m ((s, k), w)) :=
  isHodgeDeRhamCopy_map _ (fun A P => hodgeOmega_formOrthogonalAction w A P)
    (injOn_hodgeOmega hm h0 h1)

/-! ### (9) -/

/-- **The pieces `|x|^{2p} Ker^s_k Δ` of (9)**, for `c = ((s, k), p)`. -/
abbrev harmonicFormRadialPiece (m : ℕ) (c : (ℕ × ℕ) × ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  radialFormPiece (harmonicFormSubmodule m c.1.1 c.1.2) c.2

private theorem harmonicFormRadialPiece_le (c : (ℕ × ℕ) × ℕ) :
    harmonicFormRadialPiece m c ≤ formPolynomials m c.1.1 (c.1.2 + 2 * c.2) := by
  rintro _ ⟨Q, hQ, rfl⟩
  rw [polynomialRadiusPowerLinearMap_apply]
  exact polynomialRadiusPower_mem_form c.2 (mem_harmonicFormSubmodule.1 hQ).1

/-- The pieces `r^{2p} Ker^t_{n−2p} Δ`, `2p ≤ n`, of `P^t_n` are independent, `m ≥ 1`. -/
private theorem iSupIndep_harmonicFormRadial_fiber (hm : 0 < m) (t n : ℕ) :
    iSupIndep fun p : ℕ =>
      if 2 * p ≤ n then radialFormPiece (harmonicFormSubmodule m t (n - 2 * p)) p else ⊥ := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro S v hv hsum
  have hv' : ∀ p ∈ S, ∃ g ∈ harmonicFormSubmodule m t (n - 2 * p),
      polynomialRadiusPower p g = v p ∧ (n < 2 * p → g = 0) := by
    intro p hp
    have := hv p hp
    split_ifs at this with h
    · obtain ⟨g, hg, e⟩ := this
      exact ⟨g, hg, by rw [← e, polynomialRadiusPowerLinearMap_apply], fun h' => by omega⟩
    · rw [Submodule.mem_bot] at this
      exact ⟨0, zero_mem _, by rw [this, polynomialRadiusPower_zero_value], fun _ => rfl⟩
  choose! g hg hgv hg0 using hv'
  set G : ℕ → CliffordPolynomial m := fun p => if p ∈ S then g p else 0
  have hG : ∀ p ∈ range (n / 2 + 1), G p ∈ harmonicFormSubmodule m t (n - 2 * p) := by
    intro p _
    simp only [G]
    split_ifs with h
    · exact hg p h
    · exact zero_mem _
  have hsum' : ∑ p ∈ range (n / 2 + 1), polynomialRadiusPower p (G p) = 0 := by
    rw [← hsum]
    have h1 : ∑ p ∈ range (n / 2 + 1), polynomialRadiusPower p (G p) =
        ∑ p ∈ S ∩ range (n / 2 + 1), v p := by
      rw [← sum_filter_add_sum_filter_not (range (n / 2 + 1)) (· ∈ S)]
      rw [sum_eq_zero (s := (range (n / 2 + 1)).filter (· ∉ S)) fun p hp => by
        simp only [G, (mem_filter.1 hp).2, ite_false, polynomialRadiusPower_zero_value], add_zero,
        inter_comm, ← filter_mem_eq_inter]
      exact sum_congr rfl fun p hp => by simp only [G, (mem_filter.1 hp).2, ite_true, hgv p _]
    rw [h1, ← sum_inter_add_sum_sdiff S (range (n / 2 + 1))]
    refine (add_eq_left.2 (sum_eq_zero fun p hp => ?_)).symm
    obtain ⟨hpS, hpr⟩ := mem_sdiff.1 hp
    rw [← hgv p hpS, hg0 p hpS (by simp at hpr; omega), polynomialRadiusPower_zero_value]
  have huniq := formFischer_unique hm hG hsum'
  intro p hp
  by_cases hpr : p ∈ range (n / 2 + 1)
  · have := huniq p hpr
    simp only [G, hp, ite_true] at this
    rw [← hgv p hp, this, polynomialRadiusPower_zero_value]
  · rw [← hgv p hp, hg0 p hp (by simp at hpr; omega), polynomialRadiusPower_zero_value]

/-- **[Lav10, (9)]**, directness: the pieces `|x|^{2p} Ker^s_k Δ` are independent, `m ≥ 1`. -/
theorem iSupIndep_harmonicFormRadialPiece (hm : 0 < m) : iSupIndep (harmonicFormRadialPiece m) := by
  refine ClassicalAnalysis.iSupIndep_of_fiber (fun c => (c.1.1, c.1.2 + 2 * c.2))
    iSupIndep_formPolynomials harmonicFormRadialPiece_le fun c => ?_
  have := (iSupIndep_harmonicFormRadial_fiber hm c.1 c.2).comp
    (f := fun i : {i : (ℕ × ℕ) × ℕ // (i.1.1, i.1.2 + 2 * i.2) = c} => i.1.2) fun a b hab => by
      have h := a.2.trans b.2.symm
      simp only [Prod.mk.injEq] at h
      have hab' : a.1.2 = b.1.2 := hab
      exact Subtype.ext (Prod.ext (Prod.ext h.1 (by omega)) hab')
  refine this.mono fun i => ?_
  obtain ⟨⟨⟨s, k⟩, p⟩, hi⟩ := i
  subst hi
  change _ ≤ if 2 * p ≤ k + 2 * p then _ else _
  rw [ite_eq_left (by omega), Nat.add_sub_cancel]

/-- **[Lav10, (9)]**, spanning, `m ≥ 1`. -/
theorem iSup_harmonicFormRadialPiece (hm : 0 < m) : ⨆ c, harmonicFormRadialPiece m c = ⊤ := by
  rw [eq_top_iff, ← iSup_formPolynomials]
  refine iSup_le fun c P hP => ?_
  obtain ⟨g, hg, rfl⟩ := exists_formFischer hm hP
  refine Submodule.sum_mem _ fun j hj => ?_
  exact le_iSup (harmonicFormRadialPiece m) ((c.1, c.2 - 2 * j), j)
    ⟨g j, hg j hj, polynomialRadiusPowerLinearMap_apply _ _⟩

/-! ### Theorem 2: the pieces are irreducible and inequivalent -/

/-- The labels `(s, k), (s − 1, k − 1), (s + 1, k − 1), (s, k − 2)` of `H, U, V, W`. -/
def hodgePieceIndex (s k : ℕ) : Fin 4 → ℕ × ℕ :=
  ![(s, k), (s - 1, k - 1), (s + 1, k - 1), (s, k - 2)]

private theorem le_of_harmonicForm_ne_bot {s k : ℕ} {V : Submodule ℝ (CliffordPolynomial m)}
    (hV : V ≤ harmonicFormSubmodule m s k) (hne : V ≠ ⊥) : s ≤ m := by
  by_contra h
  exact hne (eq_bot_iff.2 fun P hP =>
    (Submodule.mem_bot ℝ).2 (eq_zero_of_mem_gradePolynomials_of_lt (by omega)
      (mem_harmonicFormSubmodule.1 (hV hP)).1.1))

theorem indices_of_hodgeUSubmodule_ne_bot {s k : ℕ} (h : hodgeUSubmodule m s k ≠ ⊥) :
    1 ≤ s ∧ 1 ≤ k ∧ s ≤ m := by
  refine ⟨?_, ?_, le_of_harmonicForm_ne_bot (hodgeUSubmodule_le s k) h⟩ <;>
  · by_contra hc
    rw [hodgeUSubmodule, ite_eq_right (by omega)] at h
    exact h rfl

theorem indices_of_hodgeVSubmodule_ne_bot {s k : ℕ} (h : hodgeVSubmodule m s k ≠ ⊥) : 1 ≤ k := by
  by_contra hc
  rw [hodgeVSubmodule, ite_eq_right (by omega)] at h
  exact h rfl

theorem indices_of_hodgeWSubmodule_ne_bot {s k : ℕ} (h : hodgeWSubmodule m s k ≠ ⊥) :
    1 ≤ s ∧ s + 1 ≤ m ∧ 2 ≤ k := by
  have hsm := le_of_harmonicForm_ne_bot (hodgeWSubmodule_le s k) h
  have hk : 2 ≤ k := by
    by_contra hc
    exact h (hodgeWSubmodule_of_lt (by omega))
  have h0 : s ≠ 0 := fun h0 => h (hodgeWSubmodule_eq_bot (Or.inl h0))
  have h1 : s ≠ m := fun h1 => h (hodgeWSubmodule_eq_bot (Or.inr h1))
  exact ⟨by omega, by omega, hk⟩

/-- **[Lav10, Theorem 2]**: each nonzero piece of `Ker^s_k Δ = H ⊕ U ⊕ V ⊕ W` is a copy of
`H^s_k`, `H^{s−1}_{k−1}`, `H^{s+1}_{k−1}`, `H^s_{k−2}`. -/
theorem isHodgeDeRhamCopy_hodgePieces {s k : ℕ} (i : Fin 4) (h : hodgePieces m s k i ≠ ⊥) :
    IsHodgeDeRhamCopy m (hodgePieceIndex s k i).1 (hodgePieceIndex s k i).2
      (hodgePieces m s k i) := by
  fin_cases i
  · exact isHodgeDeRhamCopy_self s k
  · obtain ⟨hs, hk, hsm⟩ := indices_of_hodgeUSubmodule_ne_bot h
    exact isHodgeDeRhamCopy_of_equiv (hodgeUEquiv hs hsm hk)
      (hodgeUEquiv_formOrthogonalAction hs hsm hk)
  · have hk := indices_of_hodgeVSubmodule_ne_bot h
    exact isHodgeDeRhamCopy_of_equiv (hodgeVEquiv hk) (hodgeVEquiv_formOrthogonalAction hk)
  · obtain ⟨hs, hsm, hk⟩ := indices_of_hodgeWSubmodule_ne_bot h
    exact isHodgeDeRhamCopy_of_equiv (hodgeWEquiv hs hsm hk)
      (hodgeWEquiv_formOrthogonalAction hs hsm hk)

/-- **[Lav10, Theorem 2]**: the pieces `H, U, V, W` of `Ker^s_k Δ` are irreducible, `m ≥ 1`. -/
theorem isFormIrreducible_hodgePieces (hm : 1 ≤ m) {s k : ℕ} (i : Fin 4) :
    IsFormIrreducible (hodgePieces m s k i) := by
  by_cases h : hodgePieces m s k i = ⊥
  · intro U hU _
    exact Or.inl (le_bot_iff.1 (h ▸ hU))
  · exact (isHodgeDeRhamCopy_hodgePieces i h).isFormIrreducible hm

/-- **[Lav10, Theorem 2]**: the pieces `H, U, V, W` of `Ker^s_k Δ` are pairwise inequivalent,
`m ≥ 1`. -/
theorem formPairwiseInequivalent_hodgePieces (hm : 1 ≤ m) (s k : ℕ) :
    FormPairwiseInequivalent (hodgePieces m s k) := by
  refine formPairwiseInequivalent_of_isHodgeDeRhamCopy hm (hodgePieceIndex s k)
    isHodgeDeRhamCopy_hodgePieces fun i j hij hi hj => ?_
  have hU := fun h => indices_of_hodgeUSubmodule_ne_bot (m := m) (s := s) (k := k) h
  have hV := fun h => indices_of_hodgeVSubmodule_ne_bot (m := m) (s := s) (k := k) h
  have hW := fun h => indices_of_hodgeWSubmodule_ne_bot (m := m) (s := s) (k := k) h
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | (simp only [hodgePieceIndex, Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, Prod.mk.injEq, not_and]
       first
       | (have := hU hi; omega) | (have := hU hj; omega) | (have := hV hi; omega)
       | (have := hV hj; omega) | (have := hW hi; omega) | (have := hW hj; omega))

/-! ### The `O(m)`-invariant subspaces of `Cl_{0,m}` -/

/-- `A · a = Λ(A) a` on constants. -/
private theorem formOrthogonalAction_ofClifford (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (a : EuclideanCliffordAlgebra m) :
    formOrthogonalAction A (CliffordPolynomial.ofClifford a) =
      CliffordPolynomial.ofClifford (cliffordOrthogonalAut A a) := by
  change cliffordOrthogonalAut A a ⊗ₜ scalarOrthogonalAction A 1 = _
  rw [scalarOrthogonalAction_apply, map_one]
  rfl

/-- **`Cl^s_{0,m}` is an irreducible `O(m)`-module**, `m ≥ 1`: the constants of `H^s_0`. -/
theorem euclideanGrade_eq_bot_or_eq_of_invariant (hm : 1 ≤ m) {s : ℕ}
    {W : Submodule ℝ (EuclideanCliffordAlgebra m)} (hW : W ≤ euclideanGrade m s)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ a ∈ W, cliffordOrthogonalAut A a ∈ W) :
    W = ⊥ ∨ W = euclideanGrade m s := by
  set ι : EuclideanCliffordAlgebra m →ₗ[ℝ] CliffordPolynomial m :=
    (TensorProduct.mk ℝ _ (MvPolynomial (Fin m) ℝ)).flip 1
  have hι : ∀ a, ι a = CliffordPolynomial.ofClifford a := fun _ => rfl
  rcases hodgeDeRham_eq_bot_or_eq_of_invariant' hm (V := W.map ι) (s := s) (k := 0)
      (by rintro _ ⟨a, ha, rfl⟩; exact ofClifford_mem_hodgeDeRham (hW ha))
      (by
        rintro A _ ⟨a, ha, rfl⟩
        exact ⟨_, hinv A a ha, by rw [hι, hι, formOrthogonalAction_ofClifford]⟩) with h | h
  · left
    refine eq_bot_iff.2 fun a ha => ?_
    have : ι a ∈ W.map ι := ⟨a, ha, rfl⟩
    rw [h, Submodule.mem_bot, hι] at this
    exact (Submodule.mem_bot ℝ).2 (ofClifford_injective (this.trans (by simp)))
  · right
    refine le_antisymm hW fun a ha => ?_
    have : ι a ∈ W.map ι := by rw [h]; exact ofClifford_mem_hodgeDeRham ha
    obtain ⟨b, hb, e⟩ := this
    rw [hι, hι] at e
    rwa [← ofClifford_injective e]

/-- Filters with equivalent conditions agree. -/
theorem cliffordCoordFilter_congr {p q : Finset (Fin m) → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ A, p A ↔ q A) : cliffordCoordFilter p = cliffordCoordFilter q := by
  refine (euclideanCliffordBasis m).ext fun B => ?_
  rw [euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial,
    cliffordCoordFilter_monomial]
  have hq : q B ↔ p B := (h B).symm
  by_cases hB : p B <;> simp [hB, hq]

private theorem cliffordCoordFilter_comp_apply (p q : Finset (Fin m) → Prop) [DecidablePred p]
    [DecidablePred q] (a : EuclideanCliffordAlgebra m) :
    cliffordCoordFilter q (cliffordCoordFilter p a) =
      cliffordCoordFilter (fun A => p A ∧ q A) a := by
  rw [← LinearMap.comp_apply]
  congr 1
  refine (euclideanCliffordBasis m).ext fun B => ?_
  rw [LinearMap.comp_apply, euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial,
    cliffordCoordFilter_monomial]
  by_cases hp : p B <;> by_cases hq : q B <;> simp [hp, hq, cliffordCoordFilter_monomial]

/-- **[Lav10, p. 5]**: an `O(m)`-invariant subspace `V` of `Cl_{0,m}` is `Cl^S_{0,m} = ⨁_{s∈S} Cl^s`
for some `S ⊆ {0, …, m}`, `m ≥ 1`: the coordinate reflections make `V` stable under the projections
onto the monomials, hence onto the grades, and the `Cl^s` are irreducible. -/
theorem exists_eq_iSup_euclideanGrade_of_invariant (hm : 1 ≤ m)
    {V : Submodule ℝ (EuclideanCliffordAlgebra m)}
    (hV : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ a ∈ V, cliffordOrthogonalAut A a ∈ V) :
    ∃ S ⊆ range (m + 1), V = ⨆ s ∈ S, euclideanGrade m s := by
  classical
  -- the reflection `Rⱼ` gives the projections onto the `e_A` with `j ∈ A`, `j ∉ A`
  have hin : ∀ j : Fin m, ∀ a ∈ V, cliffordCoordFilter (fun A => j ∈ A) a ∈ V := by
    intro j a ha
    have e : cliffordCoordFilter (fun A => j ∈ A) =
        (2⁻¹ : ℝ) •
          (LinearMap.id - (cliffordOrthogonalAut (coordinateReflection j)).toLinearMap) := by
      refine (euclideanCliffordBasis m).ext fun B => ?_
      rw [euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial, LinearMap.smul_apply,
        LinearMap.sub_apply, LinearMap.id_apply, AlgHom.toLinearMap_apply,
        cliffordOrthogonalAut_coordinateReflection_monomial]
      split_ifs <;> module
    rw [e, LinearMap.smul_apply, LinearMap.sub_apply]
    exact V.smul_mem _ (V.sub_mem ha (hV _ a ha))
  have hout : ∀ j : Fin m, ∀ a ∈ V, cliffordCoordFilter (fun A => j ∉ A) a ∈ V := by
    intro j a ha
    have e : cliffordCoordFilter (fun A => j ∉ A) =
        LinearMap.id - cliffordCoordFilter (fun A => j ∈ A) := by
      refine (euclideanCliffordBasis m).ext fun B => ?_
      rw [euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial, LinearMap.sub_apply,
        LinearMap.id_apply, cliffordCoordFilter_monomial]
      by_cases hj : j ∈ B <;> simp [hj]
    rw [e, LinearMap.sub_apply, LinearMap.id_apply]
    exact V.sub_mem ha (hin j a ha)
  -- hence the projections onto the single monomials
  have hmono : ∀ B0 : Finset (Fin m), ∀ (T : Finset (Fin m)), ∀ a ∈ V,
      cliffordCoordFilter (fun A => ∀ j ∈ T, (j ∈ A ↔ j ∈ B0)) a ∈ V := by
    intro B0 T
    induction T using Finset.induction_on with
    | empty =>
      intro a ha
      have : cliffordCoordFilter (fun A : Finset (Fin m) => ∀ j ∈ (∅ : Finset (Fin m)),
          (j ∈ A ↔ j ∈ B0)) = cliffordCoordFilter (fun _ => True) :=
        cliffordCoordFilter_congr fun A => by simp
      rw [this]
      convert ha using 1
      refine LinearMap.congr_fun ((euclideanCliffordBasis m).ext (f₂ := LinearMap.id) fun B => ?_) a
      rw [euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial]
      simp
    | insert j T hj ih =>
      intro a ha
      have e : cliffordCoordFilter (fun A => ∀ i ∈ insert j T, (i ∈ A ↔ i ∈ B0)) a =
          cliffordCoordFilter (fun A => j ∈ A ↔ j ∈ B0)
            (cliffordCoordFilter (fun A => ∀ i ∈ T, (i ∈ A ↔ i ∈ B0)) a) := by
        rw [cliffordCoordFilter_comp_apply]
        exact LinearMap.congr_fun (cliffordCoordFilter_congr fun A => by
          simp only [mem_insert, forall_eq_or_imp]; tauto) a
      rw [e]
      by_cases hjB : j ∈ B0
      · rw [cliffordCoordFilter_congr (q := fun A => j ∈ A) fun A => by simp [hjB]]
        exact hin j _ (ih a ha)
      · rw [cliffordCoordFilter_congr (q := fun A => j ∉ A) fun A => by simp [hjB]]
        exact hout j _ (ih a ha)
  -- hence the grade projections
  have hgrade : ∀ s, ∀ a ∈ V, gradeProj m s a ∈ V := by
    intro s a ha
    have e : gradeProj m s a = ∑ B0 ∈ univ.filter (fun B : Finset (Fin m) => B.card = s),
        cliffordCoordFilter (fun A => ∀ j ∈ (univ : Finset (Fin m)), (j ∈ A ↔ j ∈ B0)) a := by
      rw [← LinearMap.sum_apply]
      congr 1
      refine (euclideanCliffordBasis m).ext fun B => ?_
      rw [euclideanCliffordBasis_eq_monomial, gradeProj_eq_cliffordCoordFilter,
        cliffordCoordFilter_monomial, LinearMap.sum_apply]
      simp only [cliffordCoordFilter_monomial, mem_univ, true_implies, ← Finset.ext_iff]
      rw [sum_ite_eq]
      simp
    rw [e]
    exact V.sum_mem fun B0 _ => hmono B0 univ a ha
  refine ⟨(range (m + 1)).filter fun s => euclideanGrade m s ≤ V, filter_subset _ _,
    le_antisymm (fun a ha => ?_) (iSup₂_le fun s hs => (mem_filter.1 hs).2)⟩
  rw [← sum_gradeProj a]
  refine Submodule.sum_mem _ fun s hs => ?_
  rcases euclideanGrade_eq_bot_or_eq_of_invariant hm (W := V ⊓ euclideanGrade m s) inf_le_right
      (fun A b hb => ⟨hV A b hb.1, cliffordOrthogonalAut_mem_euclideanGrade A hb.2⟩) with h | h
  · have : gradeProj m s a ∈ V ⊓ euclideanGrade m s := ⟨hgrade s a ha, gradeProj_mem s a⟩
    rw [h, Submodule.mem_bot] at this
    rw [this]
    exact zero_mem _
  · exact (le_iSup₂_of_le (f := fun s (_ : s ∈ (range (m + 1)).filter
      fun s => euclideanGrade m s ≤ V) => euclideanGrade m s) s
      (mem_filter.2 ⟨hs, h ▸ inf_le_left⟩) le_rfl) (gradeProj_mem s a)

/-! ### The literal `H`-action of `Pin(m)` for odd `m` -/

/-- **For odd `m` the `H`-action `r a r⁻¹` of `Pin(m)` fixes `e_N`** (`r⁻¹ = r̄*`): `e_N` is
central. Under the literal action (5) the constants `ℝ = H^0_0` and `ℝ e_N = H^m_0` are both
trivial, hence equivalent, `Pin(m)`-modules, and `ℝ(1 + e_N)` is an invariant subspace of
`Cl_{0,m}` that is not a sum of `Cl^s`; through `O(m)` (`formOrthogonalAction`) `e_N` carries
`det`. -/
theorem pinGroup_mul_euclideanPseudoscalar_mul_star (hm : Odd m)
    (r : pinGroup (euclideanQuadraticForm m)) :
    (r : EuclideanCliffordAlgebra m) * euclideanPseudoscalar m *
        star (r : EuclideanCliffordAlgebra m) =
      euclideanPseudoscalar m := by
  have hc := Subalgebra.mem_center_iff.1 (euclideanPseudoscalar_mem_center hm) r
  rw [hc, mul_assoc, pinGroup.mul_star_self_of_mem r.2, mul_one]

end CliffordAnalysis
