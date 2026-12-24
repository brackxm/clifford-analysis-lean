/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.SymplecticSpinorHighestWeight

/-!
# The isotypic decomposition of the spinor-valued polynomials

[BDeSELS18, §4, pp. 12–14], in the polynomial model `ℂ[z, z̄] ⊗ A` with a vacuum `I`.

* **Values**: right multiplication by `I` (`valMulRight`) commutes with every operator built from
  the coordinates, derivatives and generators (`hz_mem_centralizer`, …), so it keeps the cells
  (`ospCellS_map_valMulRight_le`) and maps them into the spinor cells; the raising operators of
  `osp(4|2)` generate `ospRaisingAlg`, which holds the embedding factors of [BDeSELS16] and the
  factors of (7) (`ospWordExpr_mem_ospRaisingAlg`, `commute_of_mem_ospRaisingAlg`).
* **Isotypic components along a direct sum of irreducible pieces** (`ospIsotypic_eq_iSup`): the
  `μ`-isotypic component is the sum of the pieces of type `μ`; so the components span, are
  independent and are nonzero only for the types of nonzero pieces (`iSup_ospIsotypic`,
  `iSupIndep_ospIsotypic`, `exists_of_ospIsotypic_ne_bot`, `exists_of_isOspSpIrreducible`), by the
  uniqueness of the highest weight of an irreducible module
  (`IsOspSpHighestWeight.eq_of_isOspSpIrreducible`).
* **Proposition 3, (6)** (`iSup_ospIsotypic_spinorPoly`), the weights in `Λ`
  (`mem_lambdaWeights_of_isOspSpIrreducible`), **Lemma 5** (`howeHarmSpinor_inf_ospIsotypic`) and
  **Remark 7's equalities** (`remark_7_zero`, `remark_7_zero_pos`, `remark_7_one`, through
  `ospIsotypic_ospHarmCell` and the injectivity of `(a, b, r) ↦ (a, b) + (1^r)` on `Λ`,
  `lambdaWeight_inj`), for `p = q + 2` under `HoweCellDuality`, from the spinor-valued summands of
  Theorems 2, 3 and 4.
* **`p = 1`** (`ospCellS_eq_bot_of_p_one`): only `S⁰_{0,0}` and the `S¹_{a,0}` can be nonzero.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ClassicalAnalysis

/-! ## Operators commuting with the coordinates, derivatives and generators -/

namespace DiracWeylSystem

section Centralizer

variable {R : Type*} [Ring R] [Algebra ℂ R] [Algebra ℝ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p))) {V : R}
  (hX : ∀ i, S.X i ∈ Subalgebra.centralizer ℂ {V})
  (hD : ∀ i, S.D i ∈ Subalgebra.centralizer ℂ {V})
  (hG : ∀ i, S.G i ∈ Subalgebra.centralizer ℂ {V})
include hX hD hG

omit [Algebra ℝ R] in
private theorem atoms_mem (j : Fin (p + p)) :
    S.zCoord j ∈ Subalgebra.centralizer ℂ {V} ∧ S.zcCoord j ∈ Subalgebra.centralizer ℂ {V} ∧
      S.dz j ∈ Subalgebra.centralizer ℂ {V} ∧ S.dzc j ∈ Subalgebra.centralizer ℂ {V} ∧
      S.witt j ∈ Subalgebra.centralizer ℂ {V} ∧
      S.wittDagger j ∈ Subalgebra.centralizer ℂ {V} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zCoord]; exact add_mem (hX _) (Subalgebra.smul_mem _ (hX _) _)
  · rw [zcCoord]; exact sub_mem (hX _) (Subalgebra.smul_mem _ (hX _) _)
  · rw [dz]; exact Subalgebra.smul_mem _ (sub_mem (hD _) (Subalgebra.smul_mem _ (hD _) _)) _
  · rw [dzc]; exact Subalgebra.smul_mem _ (add_mem (hD _) (Subalgebra.smul_mem _ (hD _) _)) _
  · rw [witt_eq]; exact Subalgebra.smul_mem _ (sub_mem (hG _) (Subalgebra.smul_mem _ (hG _) _)) _
  · rw [wittDagger_eq]
    exact neg_mem (Subalgebra.smul_mem _ (add_mem (hG _) (Subalgebra.smul_mem _ (hG _) _)) _)

/-- Closing a membership in the centralizer for a sum of products of the coordinates, derivatives
and Witt elements. -/
local macro "cmem" : tactic => `(tactic| repeat (first
  | with_reducible exact (atoms_mem _ hX hD hG _).1
  | with_reducible exact (atoms_mem _ hX hD hG _).2.1
  | with_reducible exact (atoms_mem _ hX hD hG _).2.2.1
  | with_reducible exact (atoms_mem _ hX hD hG _).2.2.2.1
  | with_reducible exact (atoms_mem _ hX hD hG _).2.2.2.2.1
  | with_reducible exact (atoms_mem _ hX hD hG _).2.2.2.2.2
  | with_reducible refine Subalgebra.sum_mem _ fun _ _ => ?_
  | with_reducible refine Subalgebra.mul_mem _ ?_ ?_
  | with_reducible refine Subalgebra.sub_mem _ ?_ ?_
  | with_reducible refine Subalgebra.add_mem _ ?_ ?_))

omit [Algebra ℝ R] in
/-- `hDirac` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem hDirac_mem_centralizer :
    S.hDirac ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.hDirac]; cmem

omit [Algebra ℝ R] in
/-- `hDiracDagger` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem hDiracDagger_mem_centralizer :
    S.hDiracDagger ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.hDiracDagger]; cmem

/-- `twistHDirac (twistJ p)` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem twistHDirac_mem_centralizer :
    S.twistHDirac (twistJ p) ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.twistHDirac_twistJ]; cmem

/-- `twistHDiracDagger (twistJ p)` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem twistHDiracDagger_mem_centralizer :
    S.twistHDiracDagger (twistJ p) ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.twistHDiracDagger_twistJ]; cmem

omit [Algebra ℝ R] in
/-- `sympE` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem sympE_mem_centralizer :
    S.sympE ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.sympE]; cmem

omit [Algebra ℝ R] in
/-- `wittPair.sympP` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem sympP_mem_centralizer :
    S.wittPair.sympP ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [GrassmannDualPair.sympP, DiracWeylSystem.wittPair_f]; cmem

omit [Algebra ℝ R] in
/-- `spinEuler` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem spinEuler_mem_centralizer :
    S.spinEuler ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.spinEuler]; cmem

omit [Algebra ℝ R] in
/-- `hEuler` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem hEuler_mem_centralizer :
    S.hEuler ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.hEuler]; cmem

omit [Algebra ℝ R] in
/-- `hEulerDagger` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem hEulerDagger_mem_centralizer :
    S.hEulerDagger ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.hEulerDagger]; cmem

omit [Algebra ℝ R] in
/-- `hz` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem hz_mem_centralizer :
    S.hz ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.hz]; cmem

omit [Algebra ℝ R] in
/-- `hzDagger` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem hzDagger_mem_centralizer :
    S.hzDagger ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.hzDagger]; cmem

/-- `twistHz (twistJ p)` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem twistHz_mem_centralizer :
    S.twistHz (twistJ p) ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.twistHz_twistJ]; cmem

/-- `twistHzDagger (twistJ p)` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem twistHzDagger_mem_centralizer :
    S.twistHzDagger (twistJ p) ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.twistHzDagger_twistJ]; cmem

omit [Algebra ℝ R] in
/-- `sympEDagger` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem sympEDagger_mem_centralizer :
    S.sympEDagger ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.sympEDagger]; cmem

omit [Algebra ℝ R] in
/-- `wittPair.sympQ` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem sympQ_mem_centralizer :
    S.wittPair.sympQ ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.sympQ_eq]; cmem

omit [Algebra ℝ R] in
/-- `hNormSq` commutes with what commutes with the coordinates,
derivatives and generators. -/
theorem hNormSq_mem_centralizer :
    S.hNormSq ∈ Subalgebra.centralizer ℂ {V} := by
  simp only [DiracWeylSystem.hNormSq]; cmem

end Centralizer

section Raising

variable {R : Type*} [Ring R] [Algebra ℂ R] [Algebra ℝ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p)))

/-- **The algebra of the raising operators of `osp(4|2)`**: generated by `z`, `z†`, `z^J`, `z^{†J}`,
`𝓔†`, `Q` and `|z|²`; the embedding factors of [BDeSELS16] and the factors `|z|^{2ℓ}Qʲ𝓔†ᵗ` of (7)
lie in it. -/
def ospRaisingAlg : Subalgebra ℂ R :=
  Algebra.adjoin ℂ {S.hz, S.hzDagger, S.twistHz (twistJ p), S.twistHzDagger (twistJ p),
    S.sympEDagger, S.wittPair.sympQ, S.hNormSq}

/-- Closing a membership in `ospRaisingAlg`. -/
local macro "rmem" : tactic => `(tactic| repeat' (first
  | (apply Algebra.subset_adjoin; simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
      true_or, or_true, eq_self_iff_true]; done)
  | exact Subalgebra.zero_mem _ | exact Subalgebra.one_mem _
  | refine Subalgebra.mul_mem _ ?_ ?_ | refine Subalgebra.pow_mem _ ?_ _
  | refine Subalgebra.sub_mem _ ?_ ?_ | refine Subalgebra.add_mem _ ?_ ?_
  | refine Subalgebra.smul_mem _ ?_ _))

/-- The embedding factors of the sixteen components lie in `ospRaisingAlg`. -/
theorem ospWordExpr_mem_ospRaisingAlg (α : ℕ) (a b r : ℂ) :
    S.ospWordExpr α a b r ∈ S.ospRaisingAlg := by
  unfold ospWordExpr ospRaisingAlg
  split
  all_goals (try simp only [ospT11])
  all_goals rmem

/-- A subalgebra containing the seven raising operators contains `ospRaisingAlg`. -/
theorem ospRaisingAlg_le {C : Subalgebra ℂ R} (h1 : S.hz ∈ C) (h2 : S.hzDagger ∈ C)
    (h3 : S.twistHz (twistJ p) ∈ C) (h4 : S.twistHzDagger (twistJ p) ∈ C)
    (h5 : S.sympEDagger ∈ C) (h6 : S.wittPair.sympQ ∈ C) (h7 : S.hNormSq ∈ C) :
    S.ospRaisingAlg ≤ C := by
  refine Algebra.adjoin_le ?_
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end Raising

end DiracWeylSystem

/-! ## Right multiplication on the values -/

section Values

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} (𝔊 : CliffordGens A (p + p + (p + p)))

/-- **Right multiplication by `I` on the values**, `f ⊗ a ↦ f ⊗ aI`; its range is the spinor-valued
polynomials `spinorPoly I`. -/
def valMulRight (I : A) : Module.End ℂ (HPoly A (p + p)) :=
  (LinearMap.mulRight ℂ I).lTensor (HZPoly (p + p))

private theorem hzPolyOp_mem (I : A) (T : Module.End ℂ (HZPoly (p + p))) :
    hzPolyOp A T ∈ Subalgebra.centralizer ℂ {valMulRight I} := by
  rintro _ rfl
  rw [valMulRight, hzPolyOp, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
    LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

private theorem coefOp_mem (I a : A) :
    coefOp (n := p + p) a ∈ Subalgebra.centralizer ℂ {valMulRight I} := by
  rintro _ rfl
  refine TensorProduct.ext' fun f x => ?_
  simp only [valMulRight, mul_apply_eq_comp, coefOp_tmul, LinearMap.lTensor_tmul,
    LinearMap.mulRight_apply, mul_assoc]

/-- **Right multiplication by `I` commutes with the coordinates, the derivatives and the
generators** of the model, hence with every operator of `osp(4|2)` (`hz_mem_centralizer`, …). -/
theorem valMulRight_fields (I : A) :
    (∀ i, (hPolyDW 𝔊).X i ∈ Subalgebra.centralizer ℂ {valMulRight I}) ∧
      (∀ i, (hPolyDW 𝔊).D i ∈ Subalgebra.centralizer ℂ {valMulRight I}) ∧
      ∀ i, (hPolyDW 𝔊).G i ∈ Subalgebra.centralizer ℂ {valMulRight I} :=
  ⟨fun _ => hzPolyOp_mem I _, fun _ => hzPolyOp_mem I _, fun _ => coefOp_mem I _⟩

/-- **A map commuting with the defining operators keeps the cells `S^r_{a,b}`.** -/
theorem ospCellS_map_le {T : Module.End ℂ (HPoly A (p + p))}
    (h1 : T * (hPolyDW 𝔊).hDirac = (hPolyDW 𝔊).hDirac * T)
    (h2 : T * (hPolyDW 𝔊).hDiracDagger = (hPolyDW 𝔊).hDiracDagger * T)
    (h3 : T * (hPolyDW 𝔊).twistHDirac (twistJ p) = (hPolyDW 𝔊).twistHDirac (twistJ p) * T)
    (h4 : T * (hPolyDW 𝔊).twistHDiracDagger (twistJ p) =
      (hPolyDW 𝔊).twistHDiracDagger (twistJ p) * T)
    (h5 : T * (hPolyDW 𝔊).sympE = (hPolyDW 𝔊).sympE * T)
    (h6 : T * (hPolyDW 𝔊).wittPair.sympP = (hPolyDW 𝔊).wittPair.sympP * T)
    (h7 : T * (hPolyDW 𝔊).spinEuler = (hPolyDW 𝔊).spinEuler * T)
    (h8 : T * (hPolyDW 𝔊).hEuler = (hPolyDW 𝔊).hEuler * T)
    (h9 : T * (hPolyDW 𝔊).hEulerDagger = (hPolyDW 𝔊).hEulerDagger * T) (r : ℕ) (a b : ℤ) :
    (ospCellS 𝔊 r a b).map T ≤ ospCellS 𝔊 r a b := by
  have ac : ∀ {X : Module.End ℂ (HPoly A (p + p))}, T * X = X * T → ∀ x, X (T x) = T (X x) :=
    fun h x => by rw [← mul_apply_eq_comp, ← h, mul_apply_eq_comp]
  rcases lt_or_ge a 0 with ha | ha
  · rw [eq_bot_iff.2 ((ospCellS_le_hPolyHom 𝔊 r a b).trans
      (hPolyHom_eq_bot_of_neg_left ha).le), Submodule.map_bot]
  rcases lt_or_ge b 0 with hb | hb
  · rw [eq_bot_iff.2 ((ospCellS_le_hPolyHom 𝔊 r a b).trans
      (hPolyHom_eq_bot_of_neg_right hb).le), Submodule.map_bot]
  lift a to ℕ using ha
  lift b to ℕ using hb
  rintro _ ⟨F, hF, rfl⟩
  have hv := isOspCellVec_of_mem_ospCellS hF
  have eE : (hPolyDW 𝔊).hEuler F = (a : ℂ) • F := by simpa using hv.hEuler
  have eE' : (hPolyDW 𝔊).hEulerDagger F = (b : ℂ) • F := by simpa using hv.hEulerDagger
  have eβ : (hPolyDW 𝔊).spinEuler F = (r : ℂ) • F := hv.spinEuler
  have e𝓔 : (hPolyDW 𝔊).sympE F = 0 := hv.sympE
  simp only [ospCellS, quatMonIn, cellPoly, quatMonPoly, Submodule.mem_inf, LinearMap.mem_ker,
    Module.End.mem_eigenspace_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact mem_hPolyHom_of_euler 𝔊 (by rw [ac h8, eE, map_smul])
      (by rw [ac h9, eE', map_smul])
  · rw [ac h6, show (hPolyDW 𝔊).wittPair.sympP F = 0 from hv.sympP, map_zero]
  · rw [ac h7, eβ, map_smul]
  · rw [ac h1, show (hPolyDW 𝔊).hDirac F = 0 from hv.hDirac, map_zero]
  · rw [ac h2, show (hPolyDW 𝔊).hDiracDagger F = 0 from hv.hDiracDagger, map_zero]
  · rw [ac h3, show (hPolyDW 𝔊).twistHDirac (twistJ p) F = 0 from hv.twistHDirac, map_zero]
  · rw [ac h4, show (hPolyDW 𝔊).twistHDiracDagger (twistJ p) F = 0 from hv.twistHDiracDagger,
      map_zero]
  · rw [← hPolyDW_sympE, ac h5, e𝓔, map_zero]

/-- Right multiplication by `I` keeps the cells. -/
theorem ospCellS_map_valMulRight_le (I : A) (r : ℕ) (a b : ℤ) :
    (ospCellS 𝔊 r a b).map (valMulRight I) ≤ ospCellS 𝔊 r a b := by
  obtain ⟨hX, hD, hG⟩ := valMulRight_fields 𝔊 I
  have c : ∀ {X}, X ∈ Subalgebra.centralizer ℂ {valMulRight (p := p) I} →
      valMulRight I * X = X * valMulRight I := fun h => h _ rfl
  exact ospCellS_map_le 𝔊 (c ((hPolyDW 𝔊).hDirac_mem_centralizer hX hD hG))
    (c ((hPolyDW 𝔊).hDiracDagger_mem_centralizer hX hD hG))
    (c ((hPolyDW 𝔊).twistHDirac_mem_centralizer hX hD hG))
    (c ((hPolyDW 𝔊).twistHDiracDagger_mem_centralizer hX hD hG))
    (c ((hPolyDW 𝔊).sympE_mem_centralizer hX hD hG))
    (c ((hPolyDW 𝔊).sympP_mem_centralizer hX hD hG))
    (c ((hPolyDW 𝔊).spinEuler_mem_centralizer hX hD hG))
    (c ((hPolyDW 𝔊).hEuler_mem_centralizer hX hD hG))
    (c ((hPolyDW 𝔊).hEulerDagger_mem_centralizer hX hD hG)) r a b

/-- Right multiplication by `I` maps the cells into the spinor-valued cells. -/
theorem ospCellS_map_valMulRight_le_spinor (I : A) (r : ℕ) (a b : ℤ) :
    (ospCellS 𝔊 r a b).map (valMulRight I) ≤ ospCellSpinor 𝔊 I r a b :=
  le_inf (ospCellS_map_valMulRight_le 𝔊 I r a b) LinearMap.map_le_range

end Values

/-! ## Isotypic components along a direct sum of irreducible pieces -/

section Isotypic

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} {𝔊 : CliffordGens A (p + p + (p + p))}

/-- A sum of invariant subspaces is invariant. -/
theorem IsOspSpInvariant.iSup {X : Sort*} {P : X → Submodule ℂ (HPoly A (p + p))}
    (h : ∀ x, IsOspSpInvariant 𝔊 (P x)) : IsOspSpInvariant 𝔊 (⨆ x, P x) := by
  intro g hg y hy
  refine Submodule.iSup_induction P (motive := fun y => g y ∈ ⨆ x, P x) hy
    (fun x z hz => Submodule.mem_iSup_of_mem x (h x g hg z hz)) (by rw [map_zero]; exact zero_mem _)
    fun y z hy hz => by rw [map_add]; exact add_mem hy hz

/-- An operator keeping each member of an independent family and acting on a finite sum by a
scalar acts by that scalar on each term. -/
private theorem components_eq {X : Type*} {P : X → Submodule ℂ (HPoly A (p + p))}
    (hind : iSupIndep P) (s : Finset X) (f : X → HPoly A (p + p)) (hf : ∀ x ∈ s, f x ∈ P x)
    (T : Module.End ℂ (HPoly A (p + p))) (hT : ∀ x, ∀ y ∈ P x, T y ∈ P x) (c : ℂ)
    (h : T (∑ x ∈ s, f x) = c • ∑ x ∈ s, f x) : ∀ x ∈ s, T (f x) = c • f x := fun x hx =>
  sub_eq_zero.1 <| (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero P).1 hind s
    (fun x => T (f x) - c • f x)
    (fun x hx => sub_mem (hT x _ (hf x hx)) (Submodule.smul_mem _ c (hf x hx)))
    (by rw [Finset.sum_sub_distrib, ← map_sum, h, Finset.smul_sum, sub_self]) x hx

/-- **The isotypic components along a direct sum of irreducible pieces** ([BDeSELS18, §4]): if
`T = ⨁ₓ Pₓ` with each `Pₓ` zero or irreducible with a highest weight vector of weight `τ x`, and
every highest weight vector in `Pₓ` has weight `τ x`, then the `μ`-isotypic component of `T` is the
sum of the pieces of type `μ`. -/
theorem ospIsotypic_eq_iSup {X : Type*} {T : Submodule ℂ (HPoly A (p + p))}
    {P : X → Submodule ℂ (HPoly A (p + p))} (τ : X → Fin p → ℚ) (hind : iSupIndep P)
    (hsup : ⨆ x, P x = T) (hinv : ∀ x, IsOspSpInvariant 𝔊 (P x))
    (htype : ∀ x, P x ≠ ⊥ →
      IsOspSpIrreducible 𝔊 (P x) ∧ ∃ v ∈ P x, IsOspSpHighestWeight 𝔊 v (τ x))
    (huniq : ∀ x, ∀ w ∈ P x, ∀ ν, IsOspSpHighestWeight 𝔊 w ν → ν = τ x) (μ : Fin p → ℚ) :
    ospIsotypic 𝔊 T μ = ⨆ (x) (_ : τ x = μ), P x := by
  have hQ : IsOspSpInvariant 𝔊 (⨆ (x) (_ : τ x = μ), P x) :=
    IsOspSpInvariant.iSup fun x => IsOspSpInvariant.iSup fun _ => hinv x
  apply le_antisymm
  · refine iSup₂_le fun U ⟨hUT, hU, v, hvU, hv⟩ => ?_
    have hvQ : v ∈ ⨆ (x) (_ : τ x = μ), P x := by
      obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.1 (hsup ▸ hUT hvU)
      obtain ⟨f, hf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hs
      have hfP : ∀ x ∈ s, (f x : HPoly A (p + p)) ∈ P x := fun x _ => (f x).2
      have hC := fun j => components_eq hind s (fun x => (f x : HPoly A (p + p))) hfP _
        (fun x y hy => hinv x _ ((hPolyDW 𝔊).spDiagCartan_mem j) y hy) _
        (by rw [hf]; exact hv.2.1 j)
      have hR := fun g (hg : g ∈ (hPolyDW 𝔊).spDiagRaising) =>
        components_eq hind s (fun x => (f x : HPoly A (p + p))) hfP g
          (fun x y hy => hinv x _ ((hPolyDW 𝔊).spDiagRaising_subset hg) y hy) 0
          (by rw [hf, hv.2.2 g hg, zero_smul])
      rw [← hf]
      refine Submodule.sum_mem _ fun x hx => ?_
      by_cases h0 : (f x : HPoly A (p + p)) = 0
      · rw [h0]; exact zero_mem _
      have hw : IsOspSpHighestWeight 𝔊 (f x) μ :=
        ⟨h0, fun j => hC j x hx, fun g hg => by rw [hR g hg x hx, zero_smul]⟩
      exact Submodule.mem_iSup_of_mem x
        (Submodule.mem_iSup_of_mem (huniq x _ (f x).2 μ hw).symm (f x).2)
    rcases hU.2.2 _ (ospSpSpan_le hU.2.1 hvU) (ospSpSpan_isOspSpInvariant v) with h | h
    · exact absurd h (ospSpSpan_ne_bot hv.1)
    · exact h ▸ ospSpSpan_le hQ hvQ
  · refine iSup₂_le fun x hx => ?_
    by_cases h0 : P x = ⊥
    · rw [h0]; exact bot_le
    obtain ⟨hirr, v, hv, hw⟩ := htype x h0
    exact le_iSup₂_of_le (P x) ⟨hsup ▸ le_iSup P x, hirr, v, hv, hx ▸ hw⟩ le_rfl

section Corollaries

variable {X : Type*} {T : Submodule ℂ (HPoly A (p + p))}
  {P : X → Submodule ℂ (HPoly A (p + p))} (τ : X → Fin p → ℚ) (hind : iSupIndep P)
  (hsup : ⨆ x, P x = T) (hinv : ∀ x, IsOspSpInvariant 𝔊 (P x))
  (htype : ∀ x, P x ≠ ⊥ →
    IsOspSpIrreducible 𝔊 (P x) ∧ ∃ v ∈ P x, IsOspSpHighestWeight 𝔊 v (τ x))
  (huniq : ∀ x, ∀ w ∈ P x, ∀ ν, IsOspSpHighestWeight 𝔊 w ν → ν = τ x)
include hind hsup hinv htype huniq

/-- **`T` is the sum of its isotypic components.** -/
theorem iSup_ospIsotypic : ⨆ μ, ospIsotypic 𝔊 T μ = T := by
  simp_rw [ospIsotypic_eq_iSup τ hind hsup hinv htype huniq, ← hsup]
  exact le_antisymm (iSup_le fun μ => iSup₂_le fun x _ => le_iSup P x)
    (iSup_le fun x => le_iSup_of_le (τ x) (le_iSup₂_of_le x rfl le_rfl))

/-- **The isotypic components of `T` are independent.** -/
theorem iSupIndep_ospIsotypic : iSupIndep (ospIsotypic 𝔊 T) := by
  rw [show ospIsotypic 𝔊 T = fun μ => ⨆ x ∈ {x | τ x = μ}, P x from
    funext (ospIsotypic_eq_iSup τ hind hsup hinv htype huniq)]
  intro μ
  refine (hind.disjoint_biSup_biSup (s := {x | τ x = μ}) (t := {x | τ x ≠ μ})
    (Set.disjoint_left.2 fun x h1 h2 => h2 h1)).mono_right ?_
  exact iSup₂_le fun ν hν => iSup₂_le fun x hx =>
    le_iSup₂_of_le (f := fun x (_ : x ∈ {x | τ x ≠ μ}) => P x) x
      (show τ x ≠ μ from fun h => hν ((show τ x = ν from hx).symm.trans h)) le_rfl

/-- **A nonzero isotypic component comes from a nonzero piece of its type.** -/
theorem exists_of_ospIsotypic_ne_bot {μ : Fin p → ℚ} (h : ospIsotypic 𝔊 T μ ≠ ⊥) :
    ∃ x, τ x = μ ∧ P x ≠ ⊥ := by
  by_contra hc
  push Not at hc
  refine h ?_
  rw [ospIsotypic_eq_iSup τ hind hsup hinv htype huniq μ]
  exact eq_bot_iff.2 (iSup₂_le fun x hx => (hc x hx).le)

/-- **The highest weight of an irreducible submodule of `T` is the type of a nonzero piece.** -/
theorem exists_of_isOspSpIrreducible {U : Submodule ℂ (HPoly A (p + p))} (hUT : U ≤ T)
    (hU : IsOspSpIrreducible 𝔊 U) {w : HPoly A (p + p)} (hw : w ∈ U) {ν : Fin p → ℚ}
    (hwν : IsOspSpHighestWeight 𝔊 w ν) : ∃ x, τ x = ν ∧ P x ≠ ⊥ :=
  exists_of_ospIsotypic_ne_bot τ hind hsup hinv htype huniq fun h =>
    hU.1 (eq_bot_iff.2 (h ▸ le_iSup₂_of_le U ⟨hUT, hU, w, hw, hwν⟩ le_rfl))

end Corollaries

end Isotypic

/-! ## Proposition 3 and Lemma 5 under Howe's theorem -/

section Spinor

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} {𝔊 : CliffordGens A (p + p + (p + p))}

/-- The cells lie in `H^S_{a,b} ⊗ 𝕊^r_r`. -/
theorem ospCellS_le_ospHarmCell (r : ℕ) (a b : ℤ) : ospCellS 𝔊 r a b ≤ ospHarmCell 𝔊 r a b := by
  intro F hF
  have hv := isOspCellVec_of_mem_ospCellS hF
  refine ⟨⟨⟨ospCellS_le_hPolyHom 𝔊 r a b hF, hv.laplacian⟩, hF.2⟩, hF.1.1.2⟩

/-- **The operators of `ospRaisingAlg` commute with the diagonal `𝔰𝔭_{2p}(ℂ)` and act on the
values from the left.** -/
theorem commute_of_mem_ospRaisingAlg (I : A) {T : Module.End ℂ (HPoly A (p + p))}
    (hT : T ∈ (hPolyDW 𝔊).ospRaisingAlg) :
    (∀ g ∈ (hPolyDW 𝔊).spDiagGens, g * T = T * g) ∧ valMulRight I * T = T * valMulRight I := by
  constructor
  · have hle : (hPolyDW 𝔊).ospRaisingAlg ≤ Subalgebra.centralizer ℂ (hPolyDW 𝔊).spDiagGens := by
      have h := fun g (hg : g ∈ (hPolyDW 𝔊).spDiagGens) =>
        (hPolyDW 𝔊).spDiagGens_commute_raising hg
      exact (hPolyDW 𝔊).ospRaisingAlg_le
        ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => (h g hg).1)
        ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => (h g hg).2.1)
        ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => (h g hg).2.2.1)
        ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => (h g hg).2.2.2.1)
        ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => (h g hg).2.2.2.2.1)
        ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => (h g hg).2.2.2.2.2.1)
        ((Subalgebra.mem_centralizer_iff ℂ).2 fun g hg => (h g hg).2.2.2.2.2.2)
    exact fun g hg => (Subalgebra.mem_centralizer_iff ℂ).1 (hle hT) g hg
  · obtain ⟨hX, hD, hG⟩ := valMulRight_fields 𝔊 I
    have hle : (hPolyDW 𝔊).ospRaisingAlg ≤ Subalgebra.centralizer ℂ {valMulRight I} :=
      (hPolyDW 𝔊).ospRaisingAlg_le ((hPolyDW 𝔊).hz_mem_centralizer hX hD hG)
        ((hPolyDW 𝔊).hzDagger_mem_centralizer hX hD hG)
        ((hPolyDW 𝔊).twistHz_mem_centralizer hX hD hG)
        ((hPolyDW 𝔊).twistHzDagger_mem_centralizer hX hD hG)
        ((hPolyDW 𝔊).sympEDagger_mem_centralizer hX hD hG)
        ((hPolyDW 𝔊).sympQ_mem_centralizer hX hD hG)
        ((hPolyDW 𝔊).hNormSq_mem_centralizer hX hD hG)
    exact hle hT _ rfl

/-- The embedding factors and the block operators of (7) lie in `ospRaisingAlg`. -/
theorem howeOp_mul_ospWordOp_mem (t j ℓ : ℕ) (α : Fin 16) (a b r : ℂ) :
    howeOp 𝔊 t j ℓ * ospWordOp 𝔊 α a b r ∈ (hPolyDW 𝔊).ospRaisingAlg := by
  refine Subalgebra.mul_mem _ ?_ ?_
  · refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ ?_ ?_) ?_ <;>
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _
  · unfold ospWordOp
    split_ifs
    · exact Subalgebra.one_mem _
    · exact (hPolyDW 𝔊).ospWordExpr_mem_ospRaisingAlg _ _ _ _

/-- The summands of Theorem 2 have their factors in `ospRaisingAlg`. -/
theorem howeVarOp_mul_mem (i : Fin 4) (k : ℕ) :
    howeVarOp 𝔊 i * (hPolyDW 𝔊).sympEDagger ^ k ∈ (hPolyDW 𝔊).ospRaisingAlg := by
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
  fin_cases i
  · exact Subalgebra.one_mem _
  · exact Algebra.subset_adjoin (by simp [howeVarOp])
  · exact Algebra.subset_adjoin (by simp [howeVarOp])
  · exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp)) (Algebra.subset_adjoin (by simp))

/-- **[BDeSELS18, §4] for `p = 1`**: the only cells that can be nonzero are `S⁰_{0,0}` and the
`S¹_{a,0}`; all others vanish (`r ≥ 2 > p`, `a < b`, and Corollary 1's vanishing, which holds for
every `p`). Notation 1's `Λ` needs two rows and does not apply. -/
theorem ospCellS_eq_bot_of_p_one {𝔊 : CliffordGens A (1 + 1 + (1 + 1))} {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) {r a c : ℕ}
    (h : ¬ (r = 0 ∧ a = 0 ∧ c = 0 ∨ r = 1 ∧ c = 0)) : ospCellS 𝔊 r a c = ⊥ := by
  by_cases hr : 2 ≤ r ∨ a < c
  · exact eq_bot_iff.2 ((ospCellS_le_ospHarmCell r a c).trans
      (ospHarmCell_eq_bot b hG (by omega)).le)
  · exact ospCellS_zero_one_eq_bot 𝔊 b hG (by omega)

/-- **The index set `Λ` as weights** ([BDeSELS18, Notation 1]): the partitions
`(a, b) + (1^r)` with `(a, b, r)` in `Λ`. -/
def lambdaWeights (p : ℕ) : Set (Fin p → ℚ) :=
  {μ | ∃ a b r, IsLambdaIndex p a b r ∧ μ = lambdaWeight p a b r}

end Spinor

section SpinorTwo

variable {A : Type*} [Ring A] [Algebra ℂ A] {q : ℕ}
  {𝔊 : CliffordGens A (q + 2 + (q + 2) + (q + 2 + (q + 2)))} {I : A}
  {ι : Type*} [Fintype ι] {b : Module.Basis ι ℂ A}

/-- **The image of a cell under right multiplication by `I` and an `𝔰𝔭_{2p}`-invariant factor**,
given Howe's theorem: zero, or irreducible with the highest weight `(a, b) + (1^r)` of its source,
the source in `Λ`. -/
theorem cell_map_type (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))
    (hH : HoweCellDuality 𝔊 I) (hI : ∀ k, 𝔊.witt k * I = 0) (hI0 : I ≠ 0)
    {T : Module.End ℂ (HPoly A (q + 2 + (q + 2)))} (hT : T ∈ (hPolyDW 𝔊).ospRaisingAlg)
    (r : ℕ) (a c : ℤ) (h0 : ((ospCellS 𝔊 r a c).map T).map (valMulRight I) ≠ ⊥) :
    0 ≤ a ∧ 0 ≤ c ∧ IsLambdaIndex (q + 2) a.toNat c.toNat r ∧
      IsOspSpIrreducible 𝔊 (((ospCellS 𝔊 r a c).map T).map (valMulRight I)) ∧
      ∃ v ∈ ((ospCellS 𝔊 r a c).map T).map (valMulRight I),
        IsOspSpHighestWeight 𝔊 v (lambdaWeight (q + 2) a.toNat c.toNat r) := by
  obtain ⟨hTg, hTV⟩ := commute_of_mem_ospRaisingAlg I hT
  have e : ((ospCellS 𝔊 r a c).map T).map (valMulRight I) =
      ((ospCellS 𝔊 r a c).map (valMulRight I)).map T := by
    rw [← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (fun f => Submodule.map f (ospCellS 𝔊 r a c)) hTV
  rw [e] at h0 ⊢
  have hC0 : (ospCellS 𝔊 r a c).map (valMulRight I) ≠ ⊥ := fun h =>
    h0 (by rw [h, Submodule.map_bot])
  have hcell : ospCellS 𝔊 r a c ≠ ⊥ := fun h => hC0 (by rw [h, Submodule.map_bot])
  have ha : 0 ≤ a := by
    by_contra ha
    exact hcell (eq_bot_iff.2 ((ospCellS_le_hPolyHom 𝔊 r a c).trans
      (hPolyHom_eq_bot_of_neg_left (not_le.1 ha)).le))
  have hc : 0 ≤ c := by
    by_contra hc
    exact hcell (eq_bot_iff.2 ((ospCellS_le_hPolyHom 𝔊 r a c).trans
      (hPolyHom_eq_bot_of_neg_right (not_le.1 hc)).le))
  lift a to ℕ using ha
  lift c to ℕ using hc
  simp only [Int.toNat_natCast] at *
  have hΛ : IsLambdaIndex (q + 2) a c r := by
    by_contra hΛ
    by_cases hle : c ≤ a ∧ r ≤ q + 2
    · exact hcell (ospCellS_eq_bot_of_not_isLambdaIndex 𝔊 b hG hle.1 hle.2 hΛ)
    · refine hcell (eq_bot_iff.2 ((ospCellS_le_ospHarmCell r a c).trans
        (ospHarmCell_eq_bot b hG (by omega)).le))
  obtain ⟨hirr, -, hw⟩ := ospCellSpinor_eq_ospSpSpan hH hI hI0 hΛ
  have hmem : ospHwVec 𝔊 I a c r ∈ ospCellSpinor 𝔊 I r a c :=
    ⟨ospHwVec_mem_ospCellS hI hΛ, ospHwVec_mem_spinorPoly a c r⟩
  have hCinv : IsOspSpInvariant 𝔊 ((ospCellS 𝔊 r a c).map (valMulRight I)) :=
    (ospCellS_isOspSpInvariant 𝔊 r a c).map_of_commute fun g hg => spDiagGens_commute_rI 𝔊 I hg
  have hCeq : (ospCellS 𝔊 r a c).map (valMulRight I) = ospCellSpinor 𝔊 I r a c :=
    (hirr.2.2 _ (ospCellS_map_valMulRight_le_spinor 𝔊 I r a c) hCinv).resolve_left hC0
  rw [hCeq] at h0 ⊢
  have hTs : T (ospHwVec 𝔊 I a c r) ≠ 0 := by
    intro hz
    have hK : IsOspSpInvariant 𝔊 (ospCellSpinor 𝔊 I r a c ⊓ LinearMap.ker T) := fun g hg x hx =>
      ⟨hirr.2.1 g hg x hx.1, by
        show T (g x) = 0
        rw [← mul_apply_eq_comp, ← hTg g hg, mul_apply_eq_comp,
          show T x = 0 from hx.2, map_zero]⟩
    rcases hirr.2.2 _ inf_le_left hK with h | h
    · exact hw.1 ((Submodule.mem_bot ℂ).1 (h ▸ ⟨hmem, hz⟩))
    · refine h0 (eq_bot_iff.2 fun y hy => ?_)
      obtain ⟨x, hx, rfl⟩ := hy
      have hx' : x ∈ ospCellSpinor 𝔊 I r a c ⊓ LinearMap.ker T := by rw [h]; exact hx
      exact (Submodule.mem_bot ℂ).2 hx'.2
  refine ⟨Int.natCast_nonneg _, Int.natCast_nonneg _, hΛ,
    (hirr.map_of_commute hTg).resolve_left h0, T (ospHwVec 𝔊 I a c r),
    Submodule.mem_map_of_mem hmem, hw.map_of_commute hTg hTs⟩

/-- **`(a, b, r) ↦ (a, b) + (1^r)` is injective on `Λ`** ([BDeSELS18, Notation 1]), `p = q + 2`. -/
theorem lambdaWeight_inj {a b r a' b' r' : ℕ} (h : IsLambdaIndex (q + 2) a b r)
    (h' : IsLambdaIndex (q + 2) a' b' r')
    (he : lambdaWeight (q + 2) a b r = lambdaWeight (q + 2) a' b' r') :
    a = a' ∧ b = b' ∧ r = r' := by
  have ev : ∀ (i : Fin (q + 2)) {a b r : ℕ}, lambdaWeight (q + 2) a b r i =
      (((if i.val = 0 then a else if i.val = 1 then b else 0) +
        (if i.val < r then 1 else 0) : ℕ) : ℚ) := by
    intro i a b r
    simp only [lambdaWeight, spTwoRowWeight, spHighestWeight, Pi.add_apply]
    split_ifs <;> simp_all
  have m0 : ∀ n : ℕ, (if (0 : Fin (q + 2)).val < n then 1 else 0) = min n 1 := fun n => by
    simp only [Fin.val_zero]
    by_cases h : 0 < n <;> simp only [h, ite_true, ite_false] <;> omega
  have m1 : ∀ n : ℕ, (if (1 : Fin (q + 2)).val < n then 1 else 0) = min (n - 1) 1 := fun n => by
    simp only [Fin.val_one]
    by_cases h : 1 < n <;> simp only [h, ite_true, ite_false] <;> omega
  have e0 := congrFun he 0
  have e1 := congrFun he 1
  rw [ev, ev, Nat.cast_inj, m0, m0] at e0
  rw [ev, ev, Nat.cast_inj, m1, m1] at e1
  simp only [Fin.val_zero, Fin.val_one, ite_true, one_ne_zero, ite_false] at e0 e1
  obtain ⟨-, hr, hc⟩ := h
  obtain ⟨-, hr', hc'⟩ := h'
  have key : ∀ {r r' : ℕ}, r < r' → 2 ≤ r → r' ≤ q + 2 → ∀ {a b a' b' : ℕ},
      lambdaWeight (q + 2) a b r ≠ lambdaWeight (q + 2) a' b' r' := by
    intro r r' hlt h2 hr' a b a' b' he
    have := congrFun he ⟨r, by omega⟩
    rw [ev, ev, Nat.cast_inj] at this
    simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, lt_irrefl, hlt, ite_false,
      ite_true] at this
    omega
  rcases Nat.lt_trichotomy r r' with hlt | rfl | hlt
  · by_cases h2 : 2 ≤ r
    · exact absurd he (key hlt h2 hr')
    · omega
  · omega
  · by_cases h2 : 2 ≤ r'
    · exact absurd he.symm (key hlt h2 hr)
    · omega

variable (𝔊 I) in
/-- **The summands of [BDeSELS18, Theorem 4] with spinor values**:
`|z|^{2ℓ}Qʲ𝓔†ᵗ S^{r,α}_{a,b}` applied to `P(ℝ^{4p}; 𝕊)`, the images under `valMulRight I`. -/
def howePieceSpinor (x : ℕ × ℕ × ℕ × Fin 16 × ℕ × ℕ × ℕ) :
    Submodule ℂ (HPoly A (q + 2 + (q + 2))) :=
  (howePiece 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2).map
    (valMulRight I)

variable (q) in
/-- **The type of a summand of Theorem 4**: the weight `(a', b') + (1^{r'})` of its source cell
`S^{r'}_{a',b'}`. -/
def howePieceType (x : ℕ × ℕ × ℕ × Fin 16 × ℕ × ℕ × ℕ) : Fin (q + 2) → ℚ :=
  lambdaWeight (q + 2) ((x.2.1 : ℤ) + (ospShift x.2.2.2.1).2.1).toNat
    ((x.2.2.1 : ℤ) + (ospShift x.2.2.2.1).2.2).toNat ((x.1 : ℤ) + (ospShift x.2.2.2.1).1).toNat

omit [Fintype ι] in
private theorem howePiece_eq_bot_or (r a c : ℕ) (α : Fin 16) (t j ℓ : ℕ) :
    howePiece 𝔊 r a c α t j ℓ = ⊥ ∨ howePiece 𝔊 r a c α t j ℓ =
      (ospCellS 𝔊 ((r : ℤ) + (ospShift α).1).toNat ((a : ℤ) + (ospShift α).2.1)
        ((c : ℤ) + (ospShift α).2.2)).map (howeOp 𝔊 t j ℓ * ospWordOp 𝔊 α a c r) := by
  unfold howePiece ospSummandCorr ospSummand
  split_ifs
  · exact Or.inl (Submodule.map_bot _)
  · exact Or.inr (Submodule.map_comp _ _ _).symm
  · exact Or.inl (Submodule.map_bot _)
  · exact Or.inl rfl

/-- From the types of the pieces to the hypotheses of `ospIsotypic_eq_iSup`. -/
private theorem hyps_of_type {X : Type*} {P : X → Submodule ℂ (HPoly A (q + 2 + (q + 2)))}
    {τ : X → Fin (q + 2) → ℚ}
    (h : ∀ x, P x ≠ ⊥ → IsOspSpIrreducible 𝔊 (P x) ∧ ∃ v ∈ P x, IsOspSpHighestWeight 𝔊 v (τ x)) :
    (∀ x, IsOspSpInvariant 𝔊 (P x)) ∧
      ∀ x, ∀ w ∈ P x, ∀ ν, IsOspSpHighestWeight 𝔊 w ν → ν = τ x := by
  refine ⟨fun x => ?_, fun x w hw ν hν => ?_⟩
  · by_cases h0 : P x = ⊥
    · rw [h0]; intro g _ y hy; rw [(Submodule.mem_bot ℂ).1 hy, map_zero]; exact zero_mem _
    · exact (h x h0).1.2.1
  · have h0 : P x ≠ ⊥ := fun h0 => hν.1 ((Submodule.mem_bot ℂ).1 (h0 ▸ hw))
    obtain ⟨hirr, v, hv, hvτ⟩ := h x h0
    exact (hvτ.eq_of_isOspSpIrreducible hν hirr hv hw).symm

variable (𝔊 I) in
/-- **The spinor-valued Howe harmonics** `H(ℝ^{4p}; 𝕊) = ⨁ H^r_{a,b}` of [BDeSELS18, p. 13]. -/
def howeHarmSpinor : Submodule ℂ (HPoly A (q + 2 + (q + 2))) :=
  ⨆ t : ℕ × ℕ × ℕ, (howeHarm 𝔊 t.1 t.2.1 t.2.2).map (valMulRight I)

variable (𝔊 I) in
/-- **The shifted copies of the cells in Theorem 2, with spinor values**:
`w 𝓔†ᵏ S^{r'}_{a',b'}`, `w ∈ {1, z, z^{†J}, zz^{†J}}`, in `H^r_{a,b}` (corrected at `r = 0`). -/
def howeSPieceSpinor (y : Σ t : ℕ × ℕ × ℕ, Fin (t.2.1 + 1) × Fin 4) :
    Submodule ℂ (HPoly A (q + 2 + (q + 2))) :=
  (howeSPieceCorr 𝔊 y.1.1 y.1.2.1 y.1.2.2 y.2).map (valMulRight I)

variable (q) in
/-- **The type of a shifted copy**: the weight of its source cell. -/
def howeSPieceType (y : Σ t : ℕ × ℕ × ℕ, Fin (t.2.1 + 1) × Fin 4) : Fin (q + 2) → ℚ :=
  lambdaWeight (q + 2) ((y.1.1 : ℤ) + howeDa y.2.2 + (y.2.1 : ℕ)).toNat
    ((y.1.2.1 : ℤ) + howeDc y.2.2 - (y.2.1 : ℕ)).toNat (y.1.2.2 + howeDr y.2.2)

omit [Fintype ι] in
private theorem howeSPieceCorr_eq_bot_or (a c r : ℕ) (x : Fin (c + 1) × Fin 4) :
    howeSPieceCorr 𝔊 a c r x = ⊥ ∨ howeSPieceCorr 𝔊 a c r x =
      (ospCellS 𝔊 (r + howeDr x.2) ((a : ℤ) + howeDa x.2 + (x.1 : ℕ))
        ((c : ℤ) + howeDc x.2 - (x.1 : ℕ))).map
        (howeVarOp 𝔊 x.2 * (hPolyDW 𝔊).sympEDagger ^ (x.1 : ℕ)) := by
  unfold howeSPieceCorr howeSPiece
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Submodule.map_comp _ _ _).symm

variable [FiniteDimensional ℂ A]
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))
  (hH : HoweCellDuality 𝔊 I) (hI : ∀ k, 𝔊.witt k * I = 0) (hI0 : I ≠ 0)
include hG hH hI hI0

/-- The summands of Theorem 4 with spinor values: independent, spanning `P(ℝ^{4p}; 𝕊)`, each zero
or irreducible of the type of its source, the source in `Λ`. -/
private theorem howePieceSpinor_props :
    iSupIndep (howePieceSpinor 𝔊 I) ∧ ⨆ x, howePieceSpinor 𝔊 I x = spinorPoly I ∧
      ∀ x, howePieceSpinor 𝔊 I x ≠ ⊥ → howePieceType q x ∈ lambdaWeights (q + 2) ∧
        IsOspSpIrreducible 𝔊 (howePieceSpinor 𝔊 I x) ∧
        ∃ v ∈ howePieceSpinor 𝔊 I x, IsOspSpHighestWeight 𝔊 v (howePieceType q x) := by
  refine ⟨(iSupIndep_howePiece b hG (by omega)).mono fun x => ?_, ?_, fun x h0 => ?_⟩
  · obtain ⟨r, a, c, α, t, j, ℓ⟩ := x
    show Submodule.map (valMulRight I) (howePiece 𝔊 r a c α t j ℓ) ≤ howePiece 𝔊 r a c α t j ℓ
    rcases howePiece_eq_bot_or (𝔊 := 𝔊) r a c α t j ℓ with h | h <;> rw [h]
    · simp
    · have hV := (commute_of_mem_ospRaisingAlg I (howeOp_mul_ospWordOp_mem (𝔊 := 𝔊) t j ℓ α
        a c r)).2
      rw [← Submodule.map_comp, show (valMulRight I).comp (howeOp 𝔊 t j ℓ *
          ospWordOp 𝔊 α a c r) = (howeOp 𝔊 t j ℓ * ospWordOp 𝔊 α a c r).comp (valMulRight I)
          from hV, Submodule.map_comp]
      exact Submodule.map_mono (ospCellS_map_valMulRight_le 𝔊 I _ _ _)
  · simp only [howePieceSpinor]
    rw [← Submodule.map_iSup, iSup_howePiece b hG (by omega), Submodule.map_top]
    rfl
  · obtain ⟨r, a, c, α, t, j, ℓ⟩ := x
    have h0' := h0
    unfold howePieceSpinor at h0' ⊢
    rcases howePiece_eq_bot_or (𝔊 := 𝔊) r a c α t j ℓ with h | h <;> rw [h] at h0' ⊢
    · exact absurd (Submodule.map_bot _) h0'
    · obtain ⟨-, -, hΛ, hirr, hv⟩ := cell_map_type hG hH hI hI0
        (howeOp_mul_ospWordOp_mem t j ℓ α a c r) _ _ _ h0'
      exact ⟨⟨_, _, _, hΛ, rfl⟩, hirr, hv⟩

/-- **[BDeSELS18, Proposition 3, (6)], p. 12**, `p = q + 2`, given Howe's theorem as
`HoweCellDuality`: `P(ℝ^{4p}; 𝕊)` is the direct sum of its `𝔰𝔭_{2p}`-isotypic components `I_λ`,
and `I_λ ≠ 0` only for `λ ∈ Λ`. -/
theorem iSup_ospIsotypic_spinorPoly :
    ⨆ μ, ospIsotypic 𝔊 (spinorPoly I) μ = spinorPoly I ∧
      iSupIndep (ospIsotypic 𝔊 (spinorPoly I)) ∧
      ∀ μ, ospIsotypic 𝔊 (spinorPoly I) μ ≠ ⊥ → μ ∈ lambdaWeights (q + 2) := by
  obtain ⟨hind, hsup, hP⟩ := howePieceSpinor_props hG hH hI hI0
  have ht : ∀ x, howePieceSpinor 𝔊 I x ≠ ⊥ → _ := fun x h => (hP x h).2
  obtain ⟨hinv, huniq⟩ := hyps_of_type ht
  refine ⟨iSup_ospIsotypic _ hind hsup hinv ht huniq,
    iSupIndep_ospIsotypic _ hind hsup hinv ht huniq,
    fun μ h => ?_⟩
  obtain ⟨x, rfl, hx⟩ := exists_of_ospIsotypic_ne_bot _ hind hsup hinv ht huniq h
  exact (hP x hx).1

/-- **[BDeSELS18, proof of Proposition 3], p. 12**, `p = q + 2`, given Howe's theorem: every
irreducible submodule of `P(ℝ^{4p}; 𝕊)` (in particular of `H^S_{a,b} ⊗ 𝕊^r_r`) with a highest weight
vector of weight `ν` has `ν ∈ Λ`. -/
theorem mem_lambdaWeights_of_isOspSpIrreducible {U : Submodule ℂ (HPoly A (q + 2 + (q + 2)))}
    (hU : U ≤ spinorPoly I) (hirr : IsOspSpIrreducible 𝔊 U) {w : HPoly A (q + 2 + (q + 2))}
    (hw : w ∈ U) {ν : Fin (q + 2) → ℚ} (hν : IsOspSpHighestWeight 𝔊 w ν) :
    ν ∈ lambdaWeights (q + 2) := by
  obtain ⟨hind, hsup, hP⟩ := howePieceSpinor_props hG hH hI hI0
  have ht : ∀ x, howePieceSpinor 𝔊 I x ≠ ⊥ → _ := fun x h => (hP x h).2
  obtain ⟨hinv, huniq⟩ := hyps_of_type ht
  obtain ⟨x, rfl, hx⟩ := exists_of_isOspSpIrreducible _ hind hsup hinv ht huniq hU hirr hw hν
  exact (hP x hx).1

/-- The shifted copies with spinor values: they span the spinor-valued Howe harmonics, each is zero
or irreducible of the type of its source, and lies in `P(ℝ^{4p}; 𝕊)`. -/
private theorem howeSPieceSpinor_props :
    ⨆ y, howeSPieceSpinor 𝔊 I y = howeHarmSpinor 𝔊 I ∧
      (∀ y, howeSPieceSpinor 𝔊 I y ≤ spinorPoly I) ∧
      ∀ y, howeSPieceSpinor 𝔊 I y ≠ ⊥ → IsOspSpIrreducible 𝔊 (howeSPieceSpinor 𝔊 I y) ∧
        ∃ v ∈ howeSPieceSpinor 𝔊 I y, IsOspSpHighestWeight 𝔊 v (howeSPieceType q y) := by
  refine ⟨?_, fun y => LinearMap.map_le_range, fun y h0 => ?_⟩
  · simp only [howeSPieceSpinor, howeHarmSpinor, ← Submodule.map_iSup]
    rw [iSup_sigma]
    exact congrArg (Submodule.map (valMulRight I))
      (iSup_congr fun t => iSup_howeSPieceCorr b hG t.1 t.2.1 t.2.2)
  · obtain ⟨⟨a, c, r⟩, x⟩ := y
    have h0' := h0
    unfold howeSPieceSpinor at h0' ⊢
    rcases howeSPieceCorr_eq_bot_or (𝔊 := 𝔊) a c r x with h | h <;> rw [h] at h0' ⊢
    · exact absurd (Submodule.map_bot _) h0'
    · obtain ⟨-, -, -, hirr, hv⟩ := cell_map_type hG hH hI hI0 (howeVarOp_mul_mem x.2 _) _ _ _ h0'
      exact ⟨hirr, hv⟩

/-- **[BDeSELS18, Lemma 5], p. 14**, `p = q + 2`, given Howe's theorem as `HoweCellDuality`:
`H(ℝ^{4p}; 𝕊) ∩ I_λ = Θ_λ`, the sum of the shifted copies of the cells of type `λ` (by
`ospCellSpinor_eq_ospSpSpan`, `S̃_λ = S_λ`, so `Θ_λ = Θ̃_λ`). -/
theorem howeHarmSpinor_inf_ospIsotypic (μ : Fin (q + 2) → ℚ) :
    howeHarmSpinor 𝔊 I ⊓ ospIsotypic 𝔊 (spinorPoly I) μ =
      ⨆ (y) (_ : howeSPieceType q y = μ), howeSPieceSpinor 𝔊 I y := by
  obtain ⟨hsup, hle, hP⟩ := howeSPieceSpinor_props hG hH hI hI0
  have hiso : ∀ y, howeSPieceSpinor 𝔊 I y ≤ ospIsotypic 𝔊 (spinorPoly I) (howeSPieceType q y) :=
    fun y => by
      by_cases h0 : howeSPieceSpinor 𝔊 I y = ⊥
      · rw [h0]; exact bot_le
      obtain ⟨hirr, v, hv, hw⟩ := hP y h0
      exact le_iSup₂_of_le (howeSPieceSpinor 𝔊 I y) ⟨hle y, hirr, v, hv, hw⟩ le_rfl
  apply le_antisymm
  · rintro x ⟨hxH, hxI⟩
    have hsplit : howeHarmSpinor 𝔊 I ≤
        (⨆ (y) (_ : howeSPieceType q y = μ), howeSPieceSpinor 𝔊 I y) ⊔
        ⨆ (y) (_ : howeSPieceType q y ≠ μ), howeSPieceSpinor 𝔊 I y := by
      rw [← hsup]
      refine iSup_le fun y => ?_
      by_cases hy : howeSPieceType q y = μ
      · exact le_sup_of_le_left (le_iSup₂_of_le y hy le_rfl)
      · exact le_sup_of_le_right (le_iSup₂_of_le y hy le_rfl)
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 (hsplit hxH)
    have huI : u ∈ ospIsotypic 𝔊 (spinorPoly I) μ :=
      (iSup₂_le (fun y (hy : howeSPieceType q y = μ) => hy ▸ hiso y) :
        _ ≤ ospIsotypic 𝔊 (spinorPoly I) μ) hu
    have hwI : w ∈ ospIsotypic 𝔊 (spinorPoly I) μ := by
      have := sub_mem hxI huI; rwa [add_sub_cancel_left] at this
    have hwJ : w ∈ ⨆ (ν) (_ : ν ≠ μ), ospIsotypic 𝔊 (spinorPoly I) ν :=
      (iSup₂_le (fun y (hy : howeSPieceType q y ≠ μ) => le_iSup₂_of_le (f := fun ν (_ : ν ≠ μ) =>
        ospIsotypic 𝔊 (spinorPoly I) ν) _ hy (hiso y)) :
        _ ≤ ⨆ (ν) (_ : ν ≠ μ), ospIsotypic 𝔊 (spinorPoly I) ν) hw
    have hw0 : w = 0 := (Submodule.disjoint_def.1
      ((iSup_ospIsotypic_spinorPoly hG hH hI hI0).2.1 μ)) w hwI hwJ
    rw [hw0, add_zero]; exact hu
  · refine iSup₂_le fun y hy => le_inf ?_ (hy ▸ hiso y)
    exact hsup ▸ le_iSup (howeSPieceSpinor 𝔊 I) y

omit hG hH hI hI0 [FiniteDimensional ℂ A] in
private theorem ospSummandCorr_eq_bot_or (r a c : ℕ) (α : Fin 16) :
    ospSummandCorr 𝔊 r a c α = ⊥ ∨ 0 ≤ (r : ℤ) + (ospShift α).1 ∧ ospSummandCorr 𝔊 r a c α =
      (ospCellS 𝔊 ((r : ℤ) + (ospShift α).1).toNat ((a : ℤ) + (ospShift α).2.1)
        ((c : ℤ) + (ospShift α).2.2)).map (ospWordOp 𝔊 α a c r) := by
  unfold ospSummandCorr ospSummand
  split_ifs with h1 h2
  · exact Or.inl rfl
  · exact Or.inr ⟨h2, rfl⟩
  · exact Or.inl rfl

/-- **The Cartan product in `H^S_{a,b} ⊗ 𝕊^r_r`** ([BDeSELS18, §4, p. 12]), `p = q + 2`, given
Howe's theorem: with spinor values, the isotypic component of the type `λ` of the component
`S^{r,α₀}_{a,b}` (`α₀ ≠ 5, 6`, its source in `Λ`) is that component alone. -/
theorem ospIsotypic_ospHarmCell {r a c : ℕ} (hr : r ≤ q + 2) (hca : c ≤ a) (α₀ : Fin 16)
    (h56 : α₀ ≠ 5 ∧ α₀ ≠ 6) (hr₀ : 0 ≤ (r : ℤ) + (ospShift α₀).1)
    (ha₀ : 0 ≤ (a : ℤ) + (ospShift α₀).2.1) (hc₀ : 0 ≤ (c : ℤ) + (ospShift α₀).2.2)
    (hΛ₀ : IsLambdaIndex (q + 2) ((a : ℤ) + (ospShift α₀).2.1).toNat
      ((c : ℤ) + (ospShift α₀).2.2).toNat ((r : ℤ) + (ospShift α₀).1).toNat) :
    ospIsotypic 𝔊 ((ospHarmCell 𝔊 r a c).map (valMulRight I))
        (lambdaWeight (q + 2) ((a : ℤ) + (ospShift α₀).2.1).toNat
          ((c : ℤ) + (ospShift α₀).2.2).toNat ((r : ℤ) + (ospShift α₀).1).toNat) =
      (ospSummandCorr 𝔊 r a c α₀).map (valMulRight I) := by
  set τ : Fin 16 → Fin (q + 2) → ℚ := fun α => lambdaWeight (q + 2)
    ((a : ℤ) + (ospShift α).2.1).toNat ((c : ℤ) + (ospShift α).2.2).toNat
    ((r : ℤ) + (ospShift α).1).toNat
  set P := fun α => (ospSummandCorr 𝔊 r a c α).map (valMulRight I)
  have hP : ∀ α, P α ≠ ⊥ → 0 ≤ (r : ℤ) + (ospShift α).1 ∧ 0 ≤ (a : ℤ) + (ospShift α).2.1 ∧
      0 ≤ (c : ℤ) + (ospShift α).2.2 ∧ IsLambdaIndex (q + 2) ((a : ℤ) + (ospShift α).2.1).toNat
        ((c : ℤ) + (ospShift α).2.2).toNat ((r : ℤ) + (ospShift α).1).toNat ∧
      IsOspSpIrreducible 𝔊 (P α) ∧ ∃ v ∈ P α, IsOspSpHighestWeight 𝔊 v (τ α) := by
    intro α h0
    have h0' := h0
    simp only [P] at h0' ⊢
    rcases ospSummandCorr_eq_bot_or (𝔊 := 𝔊) r a c α with h | ⟨hr', h⟩ <;> rw [h] at h0' ⊢
    · exact absurd (Submodule.map_bot _) h0'
    · have hT : ospWordOp 𝔊 α a c r ∈ (hPolyDW 𝔊).ospRaisingAlg := by
        unfold ospWordOp; split_ifs
        · exact Subalgebra.one_mem _
        · exact (hPolyDW 𝔊).ospWordExpr_mem_ospRaisingAlg _ _ _ _
      obtain ⟨ha, hc, hΛ, hirr, hv⟩ := cell_map_type hG hH hI hI0 hT _ _ _ h0'
      exact ⟨hr', ha, hc, hΛ, hirr, hv⟩
  have ht : ∀ α, P α ≠ ⊥ → IsOspSpIrreducible 𝔊 (P α) ∧ ∃ v ∈ P α, IsOspSpHighestWeight 𝔊 v (τ α) :=
    fun α h => (hP α h).2.2.2.2
  obtain ⟨hinv, huniq⟩ := hyps_of_type ht
  have hind : iSupIndep P := by
    refine (iSupIndep_ospSummandCorr b hG (by omega) hr hca).mono fun α => ?_
    simp only [P]
    rcases ospSummandCorr_eq_bot_or (𝔊 := 𝔊) r a c α with h | ⟨-, h⟩ <;> rw [h]
    · rw [Submodule.map_bot]
    · have hT : ospWordOp 𝔊 α a c r ∈ (hPolyDW 𝔊).ospRaisingAlg := by
        unfold ospWordOp; split_ifs
        · exact Subalgebra.one_mem _
        · exact (hPolyDW 𝔊).ospWordExpr_mem_ospRaisingAlg _ _ _ _
      have hV := (commute_of_mem_ospRaisingAlg I hT).2
      rw [← Submodule.map_comp, show (valMulRight I).comp (ospWordOp 𝔊 α a c r) =
        (ospWordOp 𝔊 α a c r).comp (valMulRight I) from hV, Submodule.map_comp]
      exact Submodule.map_mono (ospCellS_map_valMulRight_le 𝔊 I _ _ _)
  have hsup : ⨆ α, P α = (ospHarmCell 𝔊 r a c).map (valMulRight I) := by
    simp only [P]; rw [← Submodule.map_iSup, iSup_ospSummandCorr_eq b hG (by omega) hr hca]
  change ospIsotypic 𝔊 _ (τ α₀) = P α₀
  rw [ospIsotypic_eq_iSup τ hind hsup hinv ht huniq]
  refine le_antisymm (iSup₂_le fun α hα => ?_) (le_iSup₂_of_le α₀ rfl le_rfl)
  by_cases h0 : P α = ⊥
  · rw [h0]; exact bot_le
  obtain ⟨hr', ha', hc', hΛ', -⟩ := hP α h0
  obtain ⟨e1, e2, e3⟩ := lambdaWeight_inj hΛ' hΛ₀ hα
  have hs : ospShift α = ospShift α₀ := by
    have e1' := congrArg (fun n : ℕ => (n : ℤ)) e1
    have e2' := congrArg (fun n : ℕ => (n : ℤ)) e2
    have e3' := congrArg (fun n : ℕ => (n : ℤ)) e3
    simp only [Int.toNat_of_nonneg, ha', hc', hr', ha₀, hc₀, hr₀] at e1' e2' e3'
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  by_cases hαα : α = α₀
  · rw [hαα]
  · rcases ospShift_eq_iff α α₀ hαα hs with ⟨-, h⟩ | ⟨-, h⟩
    · exact absurd h h56.2
    · exact absurd h h56.1

/-- **[BDeSELS18, Remark 7], p. 14, `b = 0`**, `p = q + 2`, given Howe's theorem: for `a > 0` the
Cartan product `S̃⁰_{a,0}` (the isotypic component of weight `(a, 0)` in `H^S_{a,0} ⊗ 𝕊⁰` with
spinor values) is `z S¹_{a−1,0}`. -/
theorem remark_7_zero {a : ℕ} (ha : 0 < a) :
    ospIsotypic 𝔊 ((ospHarmCell 𝔊 0 a 0).map (valMulRight I))
        (lambdaWeight (q + 2) (a - 1) 0 1) =
      ((ospCellS 𝔊 1 ((a : ℤ) - 1) 0).map (hPolyDW 𝔊).hz).map (valMulRight I) := by
  have h := ospIsotypic_ospHarmCell (I := I) hG hH hI hI0 (r := 0) (a := a) (c := 0) (by omega)
    (by omega) 1 (by decide) (by simp [ospShift]) (by simp [ospShift]; omega)
    (by simp [ospShift]) (by
      simp only [ospShift]
      refine ⟨by simp, by simp, Or.inr (Or.inl ⟨by simp, by simp⟩)⟩)
  have e1 : ((a : ℤ) + (ospShift 1).2.1).toNat = a - 1 := by
    simp only [ospShift]; simp; omega
  have e2 : (((0 : ℕ) : ℤ) + (ospShift 1).2.2).toNat = 0 := by simp [ospShift]
  have e3 : (((0 : ℕ) : ℤ) + (ospShift 1).1).toNat = 1 := by simp [ospShift]
  rw [e1, e2, e3] at h
  simp only [Nat.cast_zero] at h
  rw [h]
  simp [ospSummandCorr, ospSummand, ospShift, ospWordOp, DiracWeylSystem.ospWordExpr,
    sub_eq_add_neg]

/-- **[BDeSELS18, Remark 7], p. 14, `r = 0`, `b > 0`**, `p = q + 2`, given Howe's theorem: the
Cartan product `S̃⁰_{a,b}` (weight `(a, b)`) is `zz^{†J} S²_{a−1,b−1}`. -/
theorem remark_7_zero_pos {a c : ℕ} (hc : 0 < c) (hca : c ≤ a) :
    ospIsotypic 𝔊 ((ospHarmCell 𝔊 0 a c).map (valMulRight I))
        (lambdaWeight (q + 2) (a - 1) (c - 1) 2) =
      ((ospCellS 𝔊 2 ((a : ℤ) - 1) ((c : ℤ) - 1)).map
        ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).twistHzDagger (twistJ (q + 2)))).map (valMulRight I) := by
  have h := ospIsotypic_ospHarmCell (I := I) hG hH hI hI0 (r := 0) (a := a) (c := c) (by omega)
    hca 7 (by decide) (by simp [ospShift]) (by simp [ospShift]; omega)
    (by simp [ospShift]; omega) (by
      simp only [ospShift]
      refine ⟨by simp; omega, by simp, Or.inr (Or.inr (by simp))⟩)
  have e1 : ((a : ℤ) + (ospShift 7).2.1).toNat = a - 1 := by
    simp only [ospShift]; simp; omega
  have e2 : ((c : ℤ) + (ospShift 7).2.2).toNat = c - 1 := by
    simp only [ospShift]; simp; omega
  have e3 : (((0 : ℕ) : ℤ) + (ospShift 7).1).toNat = 2 := by simp [ospShift]
  rw [e1, e2, e3] at h
  rw [h]
  simp [ospSummandCorr, ospSummand, ospShift, ospWordOp, DiracWeylSystem.ospWordExpr,
    sub_eq_add_neg]

/-- **[BDeSELS18, Remark 7], p. 14, `r = 1`, `b > 0`**, `p = q + 2`, given Howe's theorem: the
Cartan product `S̃¹_{a,b}` (weight `(a + 1, b)`) is `(z^{†J} − (a − b + 2)⁻¹𝓔†z) S²_{a,b−1}`. -/
theorem remark_7_one {a c : ℕ} (hc : 0 < c) (hca : c ≤ a) :
    ospIsotypic 𝔊 ((ospHarmCell 𝔊 1 a c).map (valMulRight I))
        (lambdaWeight (q + 2) a (c - 1) 2) =
      ((ospCellS 𝔊 2 a ((c : ℤ) - 1)).map
        ((hPolyDW 𝔊).twistHzDagger (twistJ (q + 2)) -
          ((a : ℂ) - c + 2)⁻¹ • ((hPolyDW 𝔊).sympEDagger * (hPolyDW 𝔊).hz))).map
        (valMulRight I) := by
  have h := ospIsotypic_ospHarmCell (I := I) hG hH hI hI0 (r := 1) (a := a) (c := c) (by omega)
    hca 2 (by decide) (by simp [ospShift]) (by simp [ospShift])
    (by simp [ospShift]; omega) (by
      simp only [ospShift]
      refine ⟨by simp; omega, by simp, Or.inr (Or.inr (by simp))⟩)
  have e1 : ((a : ℤ) + (ospShift 2).2.1).toNat = a := by simp [ospShift]
  have e2 : ((c : ℤ) + (ospShift 2).2.2).toNat = c - 1 := by
    simp only [ospShift]; simp; omega
  have e3 : (((1 : ℕ) : ℤ) + (ospShift 2).1).toNat = 2 := by simp [ospShift]
  rw [e1, e2, e3] at h
  rw [h]
  simp [ospSummandCorr, ospSummand, ospShift, ospWordOp, DiracWeylSystem.ospWordExpr,
    sub_eq_add_neg]
  rw [← sub_eq_add_neg]

end SpinorTwo

end ClassicalAnalysis
