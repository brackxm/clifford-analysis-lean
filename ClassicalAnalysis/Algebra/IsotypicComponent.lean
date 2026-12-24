/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Algebra.InternalDirectSum

/-!
# Independence along fibres, and isotypic components of an internal direct sum

Linear algebra behind the Fischer decomposition for the `H`-action [DLS12]: nothing here is
Clifford-specific.

* `iSupIndep_of_fiber` — a family `Nᵢ ≤ G_{φ i}` is independent when the `G` are and every fibre
  `{i | φ i = c}` is;
* `iSupIndep_of_proj` — a family with projections (`πᵢ` the identity on `Nᵢ`, zero on the other
  pieces) is independent;
* `iSupIndep_of_ne_bot_pair` — a family with at most two nonzero members, disjoint, is
  independent;
* `iSupIndep_of_le_finset_sup` — a family whose members lie in sums of an independent family over
  pairwise disjoint finite sets of indices is independent;
* `iSupIndep.map_of_injective` — independence is kept by an injective linear map;
* `iSupIndep.iSup_fiber_of_iSup_eq_top` — grouping an independent spanning family along the fibres
  of a map keeps it independent;
* `le_iSup_of_equivariant_eq_zero` — **isotypic components**: for an internal direct sum of
  pieces invariant under an action, an invariant subspace `V` lies in the sum of the pieces `Nᵢ`,
  `i ∈ J`, as soon as every equivariant map `V → Nᵢ`, `i ∉ J`, vanishes;
* `bijective_of_equivariant_of_irreducible` — Schur: a nonzero equivariant map between irreducible
  invariant subspaces is bijective.
-/

@[expose] public section

namespace ClassicalAnalysis

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **Independence by fibres**: `pᵢ ≤ Q (g i)` with `Q` independent and `p` independent on each
fibre of `g` gives `p` independent. -/
theorem iSupIndep_of_fiber {ι κ R N : Type*} [Ring R] [AddCommGroup N] [Module R N]
    {p : ι → Submodule R N} (g : ι → κ) {Q : κ → Submodule R N} (hQ : iSupIndep Q)
    (hpQ : ∀ i, p i ≤ Q (g i)) (hfib : ∀ c, iSupIndep fun i : {i // g i = c} => p i) :
    iSupIndep p := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hQ ⊢
  intro s v hv h0 i hi
  have hc := hQ (s.image g) (fun c => ∑ j ∈ s with g j = c, v j)
    (fun c _ => Submodule.sum_mem _ fun j hj => by
      obtain ⟨hj', hg⟩ := Finset.mem_filter.1 hj; rw [← hg]; exact hpQ j (hv j hj'))
    (by rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx), h0])
    (g i) (Finset.mem_image_of_mem g hi)
  have hf := hfib (g i)
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hf
  exact hf (s.subtype fun j => g j = g i) (fun x => v x)
    (fun x hx => hv x (Finset.mem_subtype.1 hx))
    (by rw [Finset.sum_subtype_eq_sum_filter]; exact hc) ⟨i, rfl⟩ (Finset.mem_subtype.2 hi)

/-- **Independence from projections**: if `πᵢ` is the identity on `Nᵢ` and zero on every other
`Nⱼ`, the `N` are independent. -/
theorem iSupIndep_of_proj {ι : Type*} {N : ι → Submodule R M} (π : ι → M →ₗ[R] M)
    (hself : ∀ i, ∀ x ∈ N i, π i x = x) (hzero : ∀ i j, j ≠ i → ∀ x ∈ N j, π i x = 0) :
    iSupIndep N := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ (j) (_ : j ≠ i), N j) ≤ LinearMap.ker (π i) :=
    iSup₂_le fun j hj y hy => hzero i j hj y hy
  rw [← hself i x hx]
  exact hle hx'

/-- A family with at most two nonzero members, disjoint when there are two, is independent. -/
theorem iSupIndep_of_ne_bot_pair {ι : Type*} {N : ι → Submodule R M}
    (h : ∀ i j, i ≠ j → N i ≠ ⊥ → N j ≠ ⊥ → Disjoint (N i) (N j) ∧ ∀ l, N l ≠ ⊥ → l = i ∨ l = j) :
    iSupIndep N := by
  rw [iSupIndep_def]
  intro i
  by_cases hi : N i = ⊥
  · rw [hi]
    exact disjoint_bot_left
  by_cases hex : ∃ j, j ≠ i ∧ N j ≠ ⊥
  · obtain ⟨j, hji, hj⟩ := hex
    obtain ⟨hd, hl⟩ := h i j (Ne.symm hji) hi hj
    refine hd.mono_right (iSup₂_le fun l hli => ?_)
    by_cases hl0 : N l = ⊥
    · rw [hl0]
      exact bot_le
    rcases hl l hl0 with rfl | rfl
    · exact absurd rfl hli
    · exact le_rfl
  · push Not at hex
    refine Disjoint.mono_right (iSup₂_le fun l hli => ?_) disjoint_bot_right
    rw [hex l hli]

/-- **Independence from finitely many pieces each**: if each `Nᵢ` lies in the sum of the `G_c`,
`c ∈ Tᵢ`, the finite sets `Tᵢ` pairwise disjoint and the `G` independent, the `N` are
independent. -/
theorem iSupIndep_of_le_finset_sup {ι κ : Type*} [DecidableEq κ] {N : ι → Submodule R M}
    {G : κ → Submodule R M} (hG : iSupIndep G) (T : ι → Finset κ)
    (hT : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hNG : ∀ i, N i ≤ (T i).sup G) : iSupIndep N := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have hle : (⨆ (j) (_ : j ≠ i), N j) ≤ ⨆ (c) (_ : c ∉ T i), G c := by
    refine iSup₂_le fun j hj => (hNG j).trans (Finset.sup_le fun c hc => ?_)
    exact le_iSup₂_of_le (f := fun c (_ : c ∉ T i) => G c) c
      (Finset.disjoint_left.1 (hT j i hj) hc) le_rfl
  obtain ⟨S, hS⟩ := Submodule.mem_iSup_iff_exists_finset.1 (hle hx')
  have hS' : x ∈ (S.filter (· ∉ T i)).sup G := by
    refine (iSup₂_le fun c hc => ?_ : (⨆ c ∈ S, ⨆ (_ : c ∉ T i), G c) ≤ _) hS
    refine iSup_le fun hcT => ?_
    exact Finset.le_sup (f := G) (Finset.mem_filter.2 ⟨hc, hcT⟩)
  have hd := (hG.supIndep' (T i ∪ S.filter (· ∉ T i))).disjoint_sup_sup
    Finset.subset_union_left Finset.subset_union_right
    (Finset.disjoint_left.2 fun c hc hc' => (Finset.mem_filter.1 hc').2 hc)
  exact Submodule.disjoint_def.1 hd x (hNG i hx) hS'

/-- Independence is kept by an injective linear map. -/
theorem iSupIndep.map_of_injective {ι M' : Type*} [AddCommGroup M'] [Module R M']
    {N : ι → Submodule R M} (h : iSupIndep N) (f : M →ₗ[R] M') (hf : Function.Injective f) :
    iSupIndep fun i => (N i).map f := by
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  rintro _ ⟨x, hx, rfl⟩ hx'
  have hsup : (⨆ (j) (_ : j ≠ i), (N j).map f) = (⨆ (j) (_ : j ≠ i), N j).map f := by
    rw [Submodule.map_iSup]
    exact iSup_congr fun j => (Submodule.map_iSup _ _).symm
  rw [hsup] at hx'
  obtain ⟨y, hy, hyx⟩ := hx'
  rw [hf hyx] at hy
  rw [Submodule.disjoint_def.1 ((iSupIndep_def.1 h) i) x hx hy, map_zero]

/-- **Grouping along fibres**: for an independent family spanning `M`, the fibre suprema
`⨆_{φ i = c} Nᵢ` are independent (the finite-index version is `iSupIndep.iSup_fiber`). -/
theorem iSupIndep.iSup_fiber_of_iSup_eq_top {ι κ : Type*} {N : ι → Submodule R M}
    (hind : iSupIndep N) (htop : ⨆ i, N i = ⊤) (φ : ι → κ) :
    iSupIndep fun c => ⨆ (i) (_ : φ i = c), N i := by
  classical
  have h : DirectSum.IsInternal N :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).2 ⟨hind, htop⟩
  refine iSupIndep_of_proj (fun c => h.lift fun i => if φ i = c then (N i).subtype else 0)
    (fun c x hx => ?_) (fun c c' hne x hx => ?_)
  · have hle : (⨆ (i) (_ : φ i = c), N i) ≤
        LinearMap.eqLocus (h.lift fun i => if φ i = c then (N i).subtype else 0) LinearMap.id :=
      iSup₂_le fun i hi y hy => by
        simp [LinearMap.mem_eqLocus, h.lift_of_mem _ hy, hi]
    exact hle hx
  · have hle : (⨆ (i) (_ : φ i = c'), N i) ≤
        LinearMap.ker (h.lift fun i => if φ i = c then (N i).subtype else 0) :=
      iSup₂_le fun i hi y hy => by
        simp [LinearMap.mem_ker, h.lift_of_mem _ hy, hi, hne]
    exact hle hx

section Action

variable {G : Type*} (act : G → M →ₗ[R] M)

/-- **Isotypic components** of an internal direct sum of invariant pieces: an invariant subspace
`V` lies in `⨆_{i ∈ J} Nᵢ` as soon as every equivariant map `V → Nᵢ` with `i ∉ J` is zero.  The
projections of the decomposition are equivariant, and their restrictions to `V` are such maps. -/
theorem le_iSup_of_equivariant_eq_zero {ι : Type*} {N : ι → Submodule R M} (hind : iSupIndep N)
    (htop : ⨆ i, N i = ⊤) (hN : ∀ i g, ∀ x ∈ N i, act g x ∈ N i) {V : Submodule R M}
    (hV : ∀ g, ∀ x ∈ V, act g x ∈ V) (J : Set ι)
    (hJ : ∀ i ∉ J, ∀ f : V →ₗ[R] N i,
      (∀ g (v : V), (f ⟨act g v, hV g v v.2⟩ : M) = act g (f v)) → f = 0) :
    V ≤ ⨆ i ∈ J, N i := by
  classical
  have h : DirectSum.IsInternal N :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).2 ⟨hind, htop⟩
  have hequiv : ∀ i g x, h.proj i (act g x) = act g (h.proj i x) := by
    intro i g x
    refine h.induction_on (motive := fun x => h.proj i (act g x) = act g (h.proj i x))
      (by simp) (fun j y hy => ?_) (fun x y hx hy => by simp only [map_add, hx, hy]) x
    rw [h.proj_of_mem i (hN j g y hy), h.proj_of_mem i hy]
    split_ifs <;> simp
  intro v hv
  have hzero : ∀ i ∉ J, h.proj i v = 0 := by
    intro i hi
    set f : V →ₗ[R] N i := (h.proj i ∘ₗ V.subtype).codRestrict (N i) fun x => h.proj_mem i _
    have hf := hJ i hi f fun g w => by
      simp only [f, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
        Submodule.coe_subtype]
      exact hequiv i g w
    have := congrArg (fun F : V →ₗ[R] N i => ((F ⟨v, hv⟩ : N i) : M)) hf
    simpa [f] using this
  obtain ⟨hfin, hsum⟩ := h.eq_finsum_proj v
  rw [hsum, finsum_eq_sum _ hfin]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : i ∈ J
  · exact (le_iSup₂_of_le (f := fun i (_ : i ∈ J) => N i) i hi le_rfl) (h.proj_mem i v)
  · rw [hzero i hi]
    exact zero_mem _

/-- **Schur**: a nonzero equivariant map between invariant subspaces `V`, `W` that are
irreducible (every invariant subspace of either is `⊥` or all of it) is bijective. -/
theorem bijective_of_equivariant_of_irreducible {V W : Submodule R M}
    (hV : ∀ g, ∀ x ∈ V, act g x ∈ V)
    (hVirr : ∀ U ≤ V, (∀ g, ∀ x ∈ U, act g x ∈ U) → U = ⊥ ∨ U = V)
    (hWirr : ∀ U ≤ W, (∀ g, ∀ x ∈ U, act g x ∈ U) → U = ⊥ ∨ U = W)
    (f : V →ₗ[R] W) (hf : ∀ g (v : V), (f ⟨act g v, hV g v v.2⟩ : M) = act g (f v))
    (hf0 : f ≠ 0) : Function.Bijective f := by
  constructor
  · rcases hVirr ((LinearMap.ker f).map V.subtype) (Submodule.map_subtype_le _ _)
        (fun g x hx => by
          obtain ⟨y, hy, rfl⟩ := hx
          have hy' : f y = 0 := hy
          refine ⟨⟨act g y, hV g y y.2⟩, ?_, rfl⟩
          show f _ = 0
          apply Subtype.ext
          rw [hf, hy']
          simp) with h | h
    · rw [← LinearMap.ker_eq_bot]
      exact Submodule.map_injective_of_injective V.injective_subtype
        (h.trans (Submodule.map_bot _).symm)
    · exfalso
      apply hf0
      ext ⟨x, hx⟩
      have : x ∈ (LinearMap.ker f).map V.subtype := by rw [h]; exact hx
      obtain ⟨y, hy, rfl⟩ := this
      have hy' : f y = 0 := hy
      simp [hy']
  · rcases hWirr ((LinearMap.range f).map W.subtype) (Submodule.map_subtype_le _ _)
        (fun g x hx => by
          obtain ⟨_, ⟨y, rfl⟩, rfl⟩ := hx
          exact ⟨f ⟨act g y, hV g y y.2⟩, ⟨_, rfl⟩, by simp [hf]⟩) with h | h
    · exfalso
      apply hf0
      exact LinearMap.range_eq_bot.1 (Submodule.map_injective_of_injective W.injective_subtype
        (h.trans (Submodule.map_bot _).symm))
    · intro w
      have : (w : M) ∈ (LinearMap.range f).map W.subtype := by rw [h]; exact w.2
      obtain ⟨y, ⟨x, rfl⟩, hy⟩ := this
      exact ⟨x, Subtype.ext hy⟩

end Action

end ClassicalAnalysis
