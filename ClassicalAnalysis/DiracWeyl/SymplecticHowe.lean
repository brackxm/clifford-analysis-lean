/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.SymplecticIrreducible

/-!
# The symplectic Fischer decomposition of `P(ℝ^{4p}; ℂ)` and the Howe dual pair

[BDeSELS14b, Corollaries 9–10, (19)–(21), §6, Theorem 3]: with `|z|² = hzNormSqOp`,
`Δ = hzLapOp` (`∑ ∂_{z̄ⱼ}∂_{zⱼ}`, a quarter of the Laplacian), `𝓔`, `𝓔†` and the symplectic
harmonics `H^S_{a,b}`, `H^{S†}_{a,b}` of `ClassicalAnalysis/DiracWeyl/SymplecticFischer.lean`.

* **Corollary 9** (`sympPoly_eq_iSup_sympHarm`, `sympPoly_eq_iSup_sympHarmS`,
  `sympPoly_eq_iSup_sympHarmSDagger`): `P_{a,b} = ⨁_j |z|^{2j} H_{a−j,b−j}` (the Hermitean
  `iSup_hPolyRadial` transported through `hzRid`), refined by Corollary 2 and Proposition 4 (indexed
  by `ℕ`: `iSup_sympHarmS_nat`, `iSup_sympHarmSDagger_nat`).
* **(19)–(21)** (`iSup_sympHoweMixPiece`, `iSup_sympHowePiece`, `iSup_sympHowePieceDagger`):
  `P(ℝ^{4p}; ℂ) = ⨁_{t, a ≥ b, s ≤ a−b} |z|^{2t} 𝓔†^s H^S_{a,b}` and its mirror, families over `ℕ⁴`
  whose members off the paper's range are `0` (`sympHowePiece_ne_bot`, since
  `𝓔†^{a−b+1} H^S_{a,b} = 0`, `sympEDagger_pow_eq_zero_of_mem_sympHarmS`); one argument
  (`howe_generic`) reindexes `⨁_{A,B} ⨁_{j,s}` through the bidegrees (`iSupIndep_sympPoly`).
* **Corollary 10** (`iSup_sympHowePiece_degree`): the degree-`k` part `P_k`
  (`homogeneousSubmodule`, `= ⨁_{a+b=k} P_{a,b}`, `iSup_sympPoly_eq_homogeneousSubmodule`) is the
  sum of the members with `2t + a + b = k`; the diagram for `P_2` (`homogeneousSubmodule_two_eq`).
* **Theorem 3**: `M_{a,b} = ⨁_{t, s ≤ a−b} |z|^{2t} 𝓔†^s H^S_{a,b}` (`sympHoweM`) gives
  `P = ⨁_{a ≥ b} M_{a,b}` (`iSup_sympHoweM`); `M_{a,b}` is invariant under `|z|²`, `Δ`, `E_z`,
  `E_{z̄}`, `𝓔`, `𝓔†`, `𝔰𝔭_{2p}(ℂ)` (`sympHoweM_invariant`); the tensor structure
  (`sympHoweM_tensor`, `sympHarmS_verma`: the Verma module of lowest weight `a + b + 2p`,
  `sympHarmS_string`: the string of highest weight `a − b`, irreducible by
  `IsSlTwoTriple.eq_lowestSpan_of_pow_eq_zero`); **irreducibility** for `p = q + 2` given the cited
  highest weight theory (`sympHoweM_irreducible`: the bidegree parts of a vector of an invariant
  subspace lie in it, `exists_finsupp_mem_inf_of_eigen`, and `Δ^t`, `𝓔^s` bring a part back to
  `H^S_{a,b}`, irreducible by Theorem 1); **multiplicity freeness** (`sympHoweM_hom_eq_zero`).
  The paper's highest weight `(a + b, 0, …, 0)` of `H^S_{a,b}` (Theorem 3 and p. 20) contradicts
  Theorem 1's `(a, b, 0, …, 0)`; the latter is used, the former refuted for `p = 2`, `a = b = 1`
  (`sympHarmS_highestWeight_printed`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Module

namespace ClassicalAnalysis

/-! ## Linear algebra -/

section LinAlg

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- A family with at most one nonzero member is independent. -/
private theorem iSupIndep_of_ne_bot_unique {ι : Type*} (F : ι → Submodule ℂ M)
    (h : ∀ i j, F i ≠ ⊥ → F j ≠ ⊥ → i = j) : iSupIndep F := by
  intro i
  by_cases hi : F i = ⊥
  · rw [hi]; exact disjoint_bot_left
  · have : (⨆ (j) (_ : j ≠ i), F j) = ⊥ :=
      iSup₂_eq_bot.2 fun j hj => by_contra fun hne => hj (h j i hne hi)
    rw [this]; exact disjoint_bot_right

/-- **Reindexing a decomposition**: if every `F i` lies in `G (f i)`, `f` is injective on the
nonzero `F i`, and every nonzero `G k` is some `F i` with `f i = k`, then `F` and `G` have the same
sum, and `F` is independent when `G` is. -/
private theorem iSup_eq_of_reindex {ι κ : Type*} (F : ι → Submodule ℂ M) (G : κ → Submodule ℂ M)
    (f : ι → κ) (hle : ∀ i, F i ≤ G (f i))
    (hinj : ∀ i i', F i ≠ ⊥ → F i' ≠ ⊥ → f i = f i' → i = i')
    (hsurj : ∀ k, G k ≠ ⊥ → ∃ i, f i = k ∧ G k ≤ F i) :
    (⨆ i, F i) = ⨆ k, G k ∧ (iSupIndep G → iSupIndep F) := by
  refine ⟨le_antisymm (iSup_le fun i => (hle i).trans (le_iSup G (f i))) (iSup_le fun k => ?_),
    fun hG => iSupIndep_of_fiber f hG hle fun k => ?_⟩
  · by_cases hk : G k = ⊥
    · rw [hk]; exact bot_le
    · obtain ⟨i, -, hi⟩ := hsurj k hk
      exact hi.trans (le_iSup F i)
  · exact iSupIndep_of_ne_bot_unique _ fun i j hi hj =>
      Subtype.ext (hinj i j hi hj (i.2.trans j.2.symm))

/-- **Grouping an independent family** along a map `g` keeps it independent. -/
private theorem iSupIndep_group {ι κ : Type*} {F : ι → Submodule ℂ M} (hF : iSupIndep F)
    (g : ι → κ) : iSupIndep fun k => ⨆ (i) (_ : g i = k), F i := by
  intro k
  have e : (⨆ (k') (_ : k' ≠ k), ⨆ (i) (_ : g i = k'), F i) = ⨆ i ∈ {i | g i ≠ k}, F i := by
    refine le_antisymm (iSup₂_le fun k' hk' => iSup₂_le fun i hi =>
      le_biSup F (show g i ≠ k from hi ▸ hk')) (iSup₂_le fun i hi => ?_)
    exact le_iSup₂_of_le (f := fun k' (_ : k' ≠ k) => ⨆ (i) (_ : g i = k'), F i) (g i) hi
      (le_iSup₂_of_le (f := fun j (_ : g j = g i) => F j) i rfl le_rfl)
  rw [e]
  exact hF.disjoint_biSup_biSup (s := {i | g i = k}) (Set.disjoint_left.2 fun i hi hi' => hi' hi)

/-- **The parts of a vector of `⨆ P i` in a `T`-stable subspace**, `P i` in the eigenspace of `T`
for `μ i`, `μ` injective: the vector is a finite sum of vectors of `P i ⊓ U`. -/
theorem exists_finsupp_mem_inf_of_eigen {ι : Type*} (T : Module.End ℂ M) (P : ι → Submodule ℂ M)
    (μ : ι → ℂ) (hμ : Function.Injective μ) (hP : ∀ i, P i ≤ T.eigenspace (μ i))
    {U : Submodule ℂ M} (hU : ∀ x ∈ U, T x ∈ U) {u : M} (hu : u ∈ ⨆ i, P i) (huU : u ∈ U) :
    ∃ f : ι →₀ M, (∀ i, f i ∈ P i ⊓ U) ∧ (f.sum fun _ x => x) = u := by
  classical
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp P u).1 hu
  refine ⟨f, fun i => ⟨hf i, ?_⟩, rfl⟩
  by_cases hi : i ∈ f.support
  · exact mem_of_sum_eigen U T hU f.support μ hμ.injOn f
      (fun i _ => Module.End.mem_eigenspace_iff.1 (hP i (hf i))) huU i hi
  · rw [Finsupp.notMem_support_iff.1 hi]; exact zero_mem _

/-- The `X`-orbit of a lowest weight vector `w` with `X^{N+1} w = 0` and `c + i ≠ 0` for `i < N`
(a **finite-dimensional string**): a nonzero subspace of `span{Xˡ w}` stable under `X` and `Y` is
all of it. -/
theorem IsSlTwoTriple.eq_lowestSpan_of_pow_eq_zero {H X Y : Module.End ℂ M} {w : M} {c : ℂ}
    (h : IsSlTwoTriple H X Y) (hw : H w = c • w) (hy : Y w = 0) (N : ℕ)
    (hN : (X ^ (N + 1)) w = 0) (hc : ∀ i < N, c + i ≠ 0) {U : Submodule ℂ M}
    (hU : U ≤ lowestSpan X w) (hX : ∀ u ∈ U, X u ∈ U) (hY : ∀ u ∈ U, Y u ∈ U) (hne : U ≠ ⊥) :
    U = lowestSpan X w := by
  classical
  have hzero : ∀ l, N < l → (X ^ l) w = 0 := fun l hl => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hl
    rw [show N + k + 1 = k + (N + 1) by omega, pow_add, mul_apply_eq_comp, hN, map_zero]
  have hlt : ∀ {j l : ℕ}, l < j → (Y ^ j) ((X ^ l) w) = 0 := fun {j l} hjl => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hjl
    have e := h.Y_pow_X_pow_add hw hy l 0
    rw [zero_add] at e
    rw [show l + k + 1 = (k + 1) + l by omega, pow_add, mul_apply_eq_comp, e, pow_zero,
      one_apply_eq_self, map_smul, pow_succ, mul_apply_eq_comp, hy, map_zero, smul_zero]
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (hU huU)
  set S := f.support.filter (· ≤ N)
  have hfS : u = ∑ l ∈ S, f l • (X ^ l) w := by
    rw [← hf, Finsupp.sum, Finset.sum_filter_of_ne]
    intro l _ hl
    by_contra hlN
    exact hl (by rw [hzero l (by omega), smul_zero])
  have hS : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    rw [he, Finset.sum_empty] at hfS
    exact hu0 hfS
  set L := S.max' hS
  have hLS := S.max'_mem hS
  have hLN : L ≤ N := (Finset.mem_filter.1 hLS).2
  have hYL : ∀ k : ℕ, ∀ v ∈ U, (Y ^ k) v ∈ U := fun k => by
    induction k with
    | zero => simp
    | succ k ih => intro v hv; rw [pow_succ', mul_apply_eq_comp]; exact hY _ (ih v hv)
  have hprod : ∏ i ∈ Finset.range L, -((((0 + i : ℕ) : ℂ) + 1) * (c + (0 + i : ℕ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i hi => by
      rw [zero_add]
      exact neg_ne_zero.2 (mul_ne_zero (Nat.cast_add_one_ne_zero i)
        (hc i (lt_of_lt_of_le (Finset.mem_range.1 hi) hLN)))
  have key : (Y ^ L) u =
      (f L * ∏ i ∈ Finset.range L, -((((0 + i : ℕ) : ℂ) + 1) * (c + (0 + i : ℕ)))) • w := by
    rw [hfS, map_sum, Finset.sum_eq_single L]
    · have e := h.Y_pow_X_pow_add hw hy L 0
      rw [zero_add] at e
      rw [map_smul, e, pow_zero, one_apply_eq_self, smul_smul]
    · intro l hl hlL
      rw [map_smul, hlt (lt_of_le_of_ne (S.le_max' l hl) hlL), smul_zero]
    · intro hL; exact absurd hLS hL
  have hwU : w ∈ U := by
    have hm := hYL L u huU
    rw [key] at hm
    exact (Submodule.smul_mem_iff U (mul_ne_zero (Finsupp.mem_support_iff.1
      (Finset.mem_filter.1 hLS).1) hprod)).1 hm
  exact le_antisymm hU (lowestSpan_le hwU hX)

end LinAlg

/-! ## The strings of `H_{a,b}` indexed by `ℕ` -/

namespace SlTwoAdjointString

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (S : SlTwoAdjointString M)

/-- `V a b = ∑_{t ∈ ℕ} X^t (V (a + t) (b − t) ∩ ker Y)`, the terms with `t > b` being `0`. -/
private theorem iSup_piece_nat (a b : ℤ) :
    ⨆ t : ℕ, (S.low (a + t) (b - t)).map (S.X ^ t) = S.V a b := by
  rcases lt_or_ge b 0 with hb | hb
  · rw [S.V_neg_right a b hb]
    refine iSup_eq_bot.2 fun t => ?_
    rw [S.low_eq_bot (by omega), Submodule.map_bot]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    rw [← S.iSup_piece n a]
    refine le_antisymm (iSup_le fun t => ?_) (iSup_le fun j => le_iSup_of_le (j : ℕ) le_rfl)
    rcases le_or_gt t n with ht | ht
    · exact le_iSup_of_le (⟨t, by omega⟩ : Fin (n + 1)) le_rfl
    · rw [S.low_eq_bot (by omega), Submodule.map_bot]; exact bot_le

/-- The pieces `X^t (V (a + t) (b − t) ∩ ker Y)`, `t ∈ ℕ`, are orthogonal, hence independent. -/
private theorem iSupIndep_piece_nat (a b : ℤ) :
    iSupIndep fun t : ℕ => (S.low (a + t) (b - t)).map (S.X ^ t) := by
  have key : ∀ i j : ℕ, i < j → ∀ u ∈ (S.low (a + i) (b - i)).map (S.X ^ i),
      ∀ w ∈ (S.low (a + j) (b - j)).map (S.X ^ j), S.B u w = 0 := by
    rintro i j hij _ ⟨h, hh, rfl⟩ _ ⟨h', -, rfl⟩
    rw [S.B_X_pow, S.Y_pow_X_pow_low_of_lt hh hij, map_zero, LinearMap.zero_apply]
  refine iSupIndep_of_orthogonal S.B (fun v hv => S.pos v hv) _ fun i j hij u hu w hw => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h u hu w hw
  · rw [← S.conj, key j i h w hw u hu, map_zero]

end SlTwoAdjointString

/-! ## Transport of the Hermitean Fischer decomposition -/

section Transport

variable {p : ℕ}

/-- `|z|²` is injective on `ℂ[z, z̄]` (`p ≥ 1`). -/
private theorem hzNormSqOp_injective (hp : 0 < p) : Function.Injective (hzNormSqOp (p + p)) := by
  rw [hzNormSqOp_eq_mulLeft]
  refine mul_right_injective₀ fun h => ?_
  have := congrArg (MvPolynomial.eval fun _ => (1 : ℂ)) h
  simp [hzNormSq] at this
  omega

/-- `|z|^{2t}` is injective on `ℂ[z, z̄]` (`p ≥ 1`). -/
private theorem hzNormSqOp_pow_injective (hp : 0 < p) (t : ℕ) :
    Function.Injective (hzNormSqOp (p + p) ^ t) := by
  rw [FunLike.coe_pow_eq_iterate]; exact (hzNormSqOp_injective hp).iterate t

private theorem hzRid_pow_hzPolyOp {n : ℕ} (T : Module.End ℂ (HZPoly n)) (t : ℕ) (x : HPoly ℂ n) :
    hzRid n ((hzPolyOp ℂ T ^ t) x) = (T ^ t) (hzRid n x) := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ', mul_apply_eq_comp, hzRid_hzPolyOp, ih, pow_succ', mul_apply_eq_comp]

private theorem map_hzRid_hPolyRadial (t : ℕ) (a b : ℤ) :
    (hPolyRadial ℂ (p + p) t a b).map (hzRid (p + p)).toLinearMap =
      (sympHarm p a b).map (hzNormSqOp (p + p) ^ t) := by
  rw [hPolyRadial, sympHarm, ← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact hzRid_pow_hzPolyOp _ t x

/-- **`P_{a,b} = ∑_j |z|^{2j} H_{a−j,b−j}`** ([BDeSELS14b, (16)]; transported from the Hermitean
`iSup_hPolyRadial`). -/
private theorem iSup_sympHarm_radial (a b : ℤ) :
    ⨆ j : ℕ, (sympHarm p (a - j) (b - j)).map (hzNormSqOp (p + p) ^ j) = sympPoly p a b := by
  have := congrArg (Submodule.map (hzRid (p + p)).toLinearMap)
    (iSup_hPolyRadial (Module.Basis.singleton Unit ℂ) (n := p + p) a b)
  simp only [Submodule.map_iSup, map_hzRid_hPolyRadial] at this
  exact this

/-- The pieces `|z|^{2j} H_{a−j,b−j}` of `P_{a,b}` are independent (`p ≥ 1`). -/
private theorem iSupIndep_sympHarm_radial (hp : 0 < p) (a b : ℤ) :
    iSupIndep fun j : ℕ => (sympHarm p (a - j) (b - j)).map (hzNormSqOp (p + p) ^ j) := by
  have := LinearMap.iSupIndep_map (hzRid (p + p)).toLinearMap (hzRid (p + p)).injective
    (iSupIndep_hPolyRadial (Module.Basis.singleton Unit ℂ) (n := p + p) (by omega) a b)
  simpa only [map_hzRid_hPolyRadial] using this

/-- `|z|^{2t} H_{α,β} ⊆ P_{α+t,β+t}`. -/
private theorem pow_hzNormSqOp_mem_sympPoly {α β : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p α β)
    (t : ℕ) : (hzNormSqOp (p + p) ^ t) f ∈ sympPoly p (α + t) (β + t) := by
  rw [← iSup_sympHarm_radial]
  exact Submodule.mem_iSup_of_mem t ⟨f, by simpa using hf, rfl⟩

/-- The bidegrees span: `⨆_{a,b} P_{a,b} = ℂ[z, z̄]`. -/
private theorem iSup_sympPoly : ⨆ x : ℕ × ℕ, sympPoly p x.1 x.2 = ⊤ := by
  have := congrArg (Submodule.map (hzRid (p + p)).toLinearMap) (iSup_hPolyHom ℂ (p + p))
  rw [Submodule.map_iSup, Submodule.map_top, LinearEquiv.range] at this
  exact this

/-- The bidegrees are independent: the `P_{a,b}`, `a, b ∈ ℤ`, are the joint eigenspaces of
`E_z`, `E_{z̄}`. -/
theorem iSupIndep_sympPoly : iSupIndep fun x : ℤ × ℤ => sympPoly p x.1 x.2 := by
  refine iSupIndep_of_fiber (fun x : ℤ × ℤ => ((x.1 : ℤ) : ℂ))
    (Module.End.eigenspaces_iSupIndep (hzEulerOp (p + p)))
    (fun x v hv => Module.End.mem_eigenspace_iff.2 (hzEulerOp_of_mem_sympPoly hv)) fun c => ?_
  refine ((Module.End.eigenspaces_iSupIndep (hzEulerDaggerOp (p + p))).comp
    (f := fun y : {x : ℤ × ℤ // ((x.1 : ℤ) : ℂ) = c} => ((y.1.2 : ℤ) : ℂ)) ?_).mono
      fun y v hv => Module.End.mem_eigenspace_iff.2 (hzEulerDaggerOp_of_mem_sympPoly hv)
  rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ e
  simp only [Int.cast_inj] at e
  have : a = a' := by simp only at h h'; exact_mod_cast h.trans h'.symm
  subst e this; rfl

/-- **[BDeSELS14b, Corollary 2]**, indexed by `t ∈ ℕ` (the terms `t > b` are `0`):
`H_{a,b} = ∑_t 𝓔†^t H^S_{a+t,b−t}`. -/
theorem iSup_sympHarmS_nat (a b : ℤ) :
    ⨆ t : ℕ, (sympHarmS p (a + t) (b - t)).map (sympEDagger p ^ t) = sympHarm p a b :=
  (sympString p).iSup_piece_nat a b

/-- **[BDeSELS14b, Corollary 2]**, indexed by `t ∈ ℕ`: the sum is direct. -/
private theorem iSupIndep_sympHarmS_nat (a b : ℤ) :
    iSupIndep fun t : ℕ => (sympHarmS p (a + t) (b - t)).map (sympEDagger p ^ t) :=
  (sympString p).iSupIndep_piece_nat a b

/-- **[BDeSELS14b, Proposition 4 (i)]**, indexed by `t ∈ ℕ` (the terms `t > a` are `0`):
`H_{a,b} = ∑_t 𝓔^t H^{S†}_{a−t,b+t}`. -/
theorem iSup_sympHarmSDagger_nat (a b : ℤ) :
    ⨆ t : ℕ, (sympHarmSDagger p (a - t) (b + t)).map (sympE p ^ t) = sympHarm p a b :=
  (sympString p).dual.iSup_piece_nat b a

/-- **[BDeSELS14b, Proposition 4 (i)]**, indexed by `t ∈ ℕ`: the sum is direct. -/
private theorem iSupIndep_sympHarmSDagger_nat (a b : ℤ) :
    iSupIndep fun t : ℕ => (sympHarmSDagger p (a - t) (b + t)).map (sympE p ^ t) :=
  (sympString p).dual.iSupIndep_piece_nat b a

end Transport

/-! ## Corollary 9 -/

section Cor9

variable {p : ℕ}

private theorem iSup_radial_string (W : ℤ → ℤ → ℕ → Submodule ℂ (HZPoly (p + p)))
    (hW : ∀ α β, ⨆ t, W α β t = sympHarm p α β) (a b : ℤ) :
    ⨆ x : ℕ × ℕ, (W (a - x.1) (b - x.1) x.2).map (hzNormSqOp (p + p) ^ x.1) = sympPoly p a b := by
  rw [iSup_prod, ← iSup_sympHarm_radial]
  refine iSup_congr fun j => ?_
  rw [← hW, Submodule.map_iSup]

private theorem iSupIndep_radial_string (hp : 0 < p) (W : ℤ → ℤ → ℕ → Submodule ℂ (HZPoly (p + p)))
    (hW : ∀ α β, ⨆ t, W α β t = sympHarm p α β) (hWi : ∀ α β, iSupIndep (W α β)) (a b : ℤ) :
    iSupIndep fun x : ℕ × ℕ => (W (a - x.1) (b - x.1) x.2).map (hzNormSqOp (p + p) ^ x.1) := by
  refine iSupIndep_of_fiber Prod.fst (iSupIndep_sympHarm_radial hp a b)
    (fun x => Submodule.map_mono (by rw [← hW]; exact le_iSup (W _ _) x.2)) fun j => ?_
  refine ((LinearMap.iSupIndep_map _ (hzNormSqOp_pow_injective hp j) (hWi (a - j) (b - j))).comp
    (f := fun x : {x : ℕ × ℕ // x.1 = j} => x.1.2) ?_).mono ?_
  · rintro ⟨⟨j1, t1⟩, h1⟩ ⟨⟨j2, t2⟩, h2⟩ e
    simp only at h1 h2 e
    subst h1 h2 e; rfl
  · rintro ⟨⟨j', t⟩, h⟩
    simp only at h
    subst h; exact le_rfl

/-- **[BDeSELS14b, Corollary 9, (16)–(17)], the first equalities**: for `p ≥ 1`,
`P_{a,b} = ⨁_j |z|^{2j} H_{a−j,b−j}` (the terms `j > min(a, b)` are `0`). -/
theorem sympPoly_eq_iSup_sympHarm (hp : 0 < p) (a b : ℤ) :
    ⨆ j : ℕ, (sympHarm p (a - j) (b - j)).map (hzNormSqOp (p + p) ^ j) = sympPoly p a b ∧
      iSupIndep fun j : ℕ => (sympHarm p (a - j) (b - j)).map (hzNormSqOp (p + p) ^ j) :=
  ⟨iSup_sympHarm_radial a b, iSupIndep_sympHarm_radial hp a b⟩

/-- **[BDeSELS14b, Corollary 9, (16)]**: for `p ≥ 1`,
`P_{a,b} = ⨁_{j ≤ b} ⨁_{t ≤ b−j} |z|^{2j} 𝓔†^t H^S_{a−j+t,b−j−t}`, indexed by `(j, t) ∈ ℕ × ℕ` (the
terms off `j ≤ b`, `t ≤ b − j` are `0`). The paper states it for `a ≥ b`; it holds for all `a`, `b`
(for `a < b` some of the summands are `0`). -/
theorem sympPoly_eq_iSup_sympHarmS (hp : 0 < p) (a b : ℤ) :
    ⨆ x : ℕ × ℕ, ((sympHarmS p (a - x.1 + x.2) (b - x.1 - x.2)).map (sympEDagger p ^ x.2)).map
        (hzNormSqOp (p + p) ^ x.1) = sympPoly p a b ∧
      iSupIndep fun x : ℕ × ℕ => ((sympHarmS p (a - x.1 + x.2) (b - x.1 - x.2)).map
        (sympEDagger p ^ x.2)).map (hzNormSqOp (p + p) ^ x.1) :=
  ⟨iSup_radial_string (fun α β t => (sympHarmS p (α + t) (β - t)).map (sympEDagger p ^ t))
      iSup_sympHarmS_nat a b,
    iSupIndep_radial_string hp (fun α β t => (sympHarmS p (α + t) (β - t)).map (sympEDagger p ^ t))
      iSup_sympHarmS_nat iSupIndep_sympHarmS_nat a b⟩

/-- **[BDeSELS14b, Corollary 9, (17)]**: for `p ≥ 1`,
`P_{a,b} = ⨁_{j ≤ a} ⨁_{t ≤ a−j} |z|^{2j} 𝓔^t H^{S†}_{a−j−t,b−j+t}`, indexed by
`(j, t) ∈ ℕ × ℕ` (the terms off `j ≤ a`, `t ≤ a − j` are `0`). The paper states it for `a ≤ b`; it
holds for all `a`, `b`. -/
theorem sympPoly_eq_iSup_sympHarmSDagger (hp : 0 < p) (a b : ℤ) :
    ⨆ x : ℕ × ℕ, ((sympHarmSDagger p (a - x.1 - x.2) (b - x.1 + x.2)).map (sympE p ^ x.2)).map
        (hzNormSqOp (p + p) ^ x.1) = sympPoly p a b ∧
      iSupIndep fun x : ℕ × ℕ => ((sympHarmSDagger p (a - x.1 - x.2) (b - x.1 + x.2)).map
        (sympE p ^ x.2)).map (hzNormSqOp (p + p) ^ x.1) :=
  ⟨iSup_radial_string (fun α β t => (sympHarmSDagger p (α - t) (β + t)).map (sympE p ^ t))
      iSup_sympHarmSDagger_nat a b,
    iSupIndep_radial_string hp (fun α β t => (sympHarmSDagger p (α - t) (β + t)).map (sympE p ^ t))
      iSup_sympHarmSDagger_nat iSupIndep_sympHarmSDagger_nat a b⟩

end Cor9

/-! ## The decompositions (19)–(21) of `P(ℝ^{4p}; ℂ)` -/

section Howe

variable {p : ℕ}

/-- **The general form of (19)–(21)**: given a splitting `H_{α,β} = ⨁_s W α β s` for every
`(α, β)`, a family `F i = |z|^{2t i} W (d i) (s i)` enumerating the nonzero `|z|^{2t} W α β s`
exactly once splits each `P_{A,B}`, hence `ℂ[z, z̄]`. -/
private theorem howe_generic (hp : 0 < p) (W : ℤ → ℤ → ℕ → Submodule ℂ (HZPoly (p + p)))
    (hW : ∀ α β, ⨆ t, W α β t = sympHarm p α β) (hWi : ∀ α β, iSupIndep (W α β)) {ι : Type*}
    (F : ι → Submodule ℂ (HZPoly (p + p))) (t : ι → ℕ) (d : ι → ℤ × ℤ) (s : ι → ℕ)
    (hF : ∀ i, F i = (W (d i).1 (d i).2 (s i)).map (hzNormSqOp (p + p) ^ t i))
    (hinj : ∀ i i', t i = t i' → d i = d i' → s i = s i' → i = i')
    (hsurj : ∀ (t₀ : ℕ) (α β : ℤ) (s₀ : ℕ), W α β s₀ ≠ ⊥ →
      ∃ i, t i = t₀ ∧ d i = (α, β) ∧ s i = s₀) :
    (∀ A B : ℤ, ⨆ (i) (_ : (d i).1 + t i = A ∧ (d i).2 + t i = B), F i = sympPoly p A B) ∧
      (⨆ i, F i) = ⊤ ∧ iSupIndep F := by
  set G : ℤ × ℤ × (ℕ × ℕ) → Submodule ℂ (HZPoly (p + p)) := fun k =>
    (W (k.1 - k.2.2.1) (k.2.1 - k.2.2.1) k.2.2.2).map (hzNormSqOp (p + p) ^ k.2.2.1) with hG
  have hGA : ∀ A B, ⨆ x : ℕ × ℕ, G (A, B, x) = sympPoly p A B := fun A B =>
    iSup_radial_string W hW A B
  have hGi : iSupIndep G := by
    refine iSupIndep_of_fiber (fun k => (k.1, k.2.1)) iSupIndep_sympPoly (fun k => ?_)
      fun ⟨c₁, c₂⟩ => ?_
    · show G k ≤ sympPoly p k.1 k.2.1
      rw [← hGA]; exact le_iSup (fun x => G (k.1, k.2.1, x)) k.2.2
    · refine ((iSupIndep_radial_string hp W hW hWi c₁ c₂).comp
        (f := fun k : {k : ℤ × ℤ × (ℕ × ℕ) // (k.1, k.2.1) = (c₁, c₂)} => k.1.2.2) ?_).mono ?_
      · rintro ⟨⟨A, B, x⟩, h⟩ ⟨⟨A', B', x'⟩, h'⟩ e
        simp only [Prod.mk.injEq] at h h'
        obtain ⟨rfl, rfl⟩ := h; obtain ⟨h1, h2⟩ := h'
        subst h1 h2; simp only at e; subst e; rfl
      · rintro ⟨⟨A, B, x⟩, h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; exact le_rfl
  set f : ι → ℤ × ℤ × (ℕ × ℕ) := fun i => ((d i).1 + t i, (d i).2 + t i, (t i, s i)) with hf
  have hFG : ∀ i, F i = G (f i) := fun i => by rw [hF]; simp only [G, f, add_sub_cancel_right]
  have hsurj' : ∀ k, G k ≠ ⊥ → ∃ i, f i = k ∧ G k ≤ F i := by
    rintro ⟨A, B, j, s₀⟩ hk
    have hW0 : W (A - j) (B - j) s₀ ≠ ⊥ := fun h => hk (by simp only [G, h, Submodule.map_bot])
    obtain ⟨i, hti, hdi, hsi⟩ := hsurj j _ _ s₀ hW0
    have hfi : f i = (A, B, j, s₀) := by simp [f, hti, hdi, hsi]
    exact ⟨i, hfi, by rw [hFG, hfi]⟩
  obtain ⟨hsup, hind⟩ := iSup_eq_of_reindex F G f (fun i => (hFG i).le)
    (fun i i' _ _ e => by
      simp only [f, Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      exact hinj i i' e3 (Prod.ext (by omega) (by omega)) e4) hsurj'
  refine ⟨fun A B => le_antisymm (iSup₂_le fun i hi => (hFG i).le.trans ?_) ?_, ?_, hind hGi⟩
  · rw [← hGA A B]
    have : f i = (A, B, t i, s i) := by simp [f, hi.1, hi.2]
    rw [this]; exact le_iSup (fun x => G (A, B, x)) (t i, s i)
  · rw [← hGA A B]
    refine iSup_le fun x => ?_
    by_cases h : G (A, B, x) = ⊥
    · rw [h]; exact bot_le
    · obtain ⟨i, hfi, hle⟩ := hsurj' _ h
      simp only [f, Prod.mk.injEq] at hfi
      exact hle.trans (le_iSup₂_of_le (f := fun i (_ : (d i).1 + t i = A ∧ (d i).2 + t i = B) =>
        F i) i ⟨hfi.1, hfi.2.1⟩ le_rfl)
  · rw [hsup, eq_top_iff, ← iSup_sympPoly]
    exact iSup_le fun x => by rw [← hGA]; exact iSup_le fun y => le_iSup G _

/-- A nonzero image of a subspace of `H_{α,β}` forces `α, β ≥ 0`. -/
private theorem nonneg_of_map_ne_bot {α β : ℤ} {U : Submodule ℂ (HZPoly (p + p))}
    (hU : U ≤ sympHarm p α β) {T : Module.End ℂ (HZPoly (p + p))} (h : U.map T ≠ ⊥) :
    0 ≤ α ∧ 0 ≤ β := by
  by_contra hc
  have he : sympHarm p α β = ⊥ := by
    rcases (show α < 0 ∨ β < 0 by omega) with h' | h'
    · exact sympHarm_eq_bot_of_neg_left h'
    · exact sympHarm_eq_bot_of_neg_right h'
  exact h (by rw [show U = ⊥ from eq_bot_iff.2 (he ▸ hU), Submodule.map_bot])

variable (p) in
/-- **The summand `|z|^{2t} 𝓔†^s H^S_{a,b}` of (20)**; it is `0` unless `b ≤ a` and `s ≤ a − b`
(`sympHowePiece_ne_bot`). -/
def sympHowePiece (t s a b : ℕ) : Submodule ℂ (HZPoly (p + p)) :=
  ((sympHarmS p a b).map (sympEDagger p ^ s)).map (hzNormSqOp (p + p) ^ t)

variable (p) in
/-- **The summand `|z|^{2t} 𝓔^s H^{S†}_{a,b}` of (21)**; it is `0` unless `a ≤ b` and `s ≤ b − a`
(`sympHowePieceDagger_ne_bot`). -/
def sympHowePieceDagger (t s a b : ℕ) : Submodule ℂ (HZPoly (p + p)) :=
  ((sympHarmSDagger p a b).map (sympE p ^ s)).map (hzNormSqOp (p + p) ^ t)

/-- **`𝓔†^{a−b+1} H^S_{a,b} = 0`**: `𝓔†^s` kills `H^S_{a,b}` for `s > a − b` (`b ≤ a`). -/
theorem sympEDagger_pow_eq_zero_of_mem_sympHarmS {a b : ℕ} (hab : b ≤ a) {h : HZPoly (p + p)}
    (hh : h ∈ sympHarmS p a b) {s : ℕ} (hs : a - b < s) : (sympEDagger p ^ s) h = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hh' : h ∈ (sympString p).low ((b : ℤ) + (c : ℕ)) b := by
    rw [sympString_low]; push_cast at hh ⊢; exact hh
  have h1 : sympEDagger p ((sympEDagger p ^ c) h) = 0 :=
    LinearMap.mem_ker.1 ((sympString p).mapsTo_X_pow_low b c hh').2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (show c < s by omega)
  rw [show c + k + 1 = k + 1 + c by omega, pow_add, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp,
    h1, map_zero]

/-- The symmetric statement: `𝓔^s` kills `H^{S†}_{a,b}` for `s > b − a` (`a ≤ b`). -/
theorem sympE_pow_eq_zero_of_mem_sympHarmSDagger {a b : ℕ} (hab : a ≤ b) {h : HZPoly (p + p)}
    (hh : h ∈ sympHarmSDagger p a b) {s : ℕ} (hs : b - a < s) : (sympE p ^ s) h = 0 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  have hh' : h ∈ (sympString p).dual.low ((a : ℤ) + (c : ℕ)) a := by
    rw [SlTwoAdjointString.dual_low, sympString_high]; push_cast at hh ⊢; exact hh
  have h1 : sympE p ((sympE p ^ c) h) = 0 :=
    LinearMap.mem_ker.1 ((sympString p).dual.mapsTo_X_pow_low a c hh').2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (show c < s by omega)
  rw [show c + k + 1 = k + 1 + c by omega, pow_add, mul_apply_eq_comp, pow_succ, mul_apply_eq_comp,
    h1, map_zero]

/-- The summand `|z|^{2t} 𝓔†^s H^S_{a,b}` is `0` unless `b ≤ a` and `s ≤ a − b`. -/
theorem sympHowePiece_ne_bot {t s a b : ℕ} (h : sympHowePiece p t s a b ≠ ⊥) :
    b ≤ a ∧ s ≤ a - b := by
  by_contra hc
  refine h (eq_bot_iff.2 ?_)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [Submodule.mem_bot]
  rcases lt_or_ge a b with hab | hab
  · have : x ∈ sympHarm p a b ⊓ LinearMap.ker (sympE p) := hx
    rw [sympHarm_inf_ker_sympE (by exact_mod_cast hab), Submodule.mem_bot] at this
    rw [this, map_zero, map_zero]
  · rw [sympEDagger_pow_eq_zero_of_mem_sympHarmS hab hx (by omega), map_zero]

/-- The summand `|z|^{2t} 𝓔^s H^{S†}_{a,b}` is `0` unless `a ≤ b` and `s ≤ b − a`. -/
private theorem sympHowePieceDagger_ne_bot {t s a b : ℕ} (h : sympHowePieceDagger p t s a b ≠ ⊥) :
    a ≤ b ∧ s ≤ b - a := by
  by_contra hc
  refine h (eq_bot_iff.2 ?_)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [Submodule.mem_bot]
  rcases lt_or_ge b a with hab | hab
  · have : x ∈ sympHarm p a b ⊓ LinearMap.ker (sympEDagger p) := hx
    rw [sympHarm_inf_ker_sympEDagger (by exact_mod_cast hab), Submodule.mem_bot] at this
    rw [this, map_zero, map_zero]
  · rw [sympE_pow_eq_zero_of_mem_sympHarmSDagger hab hx (by omega), map_zero]

private theorem howe20 (hp : 0 < p) :
    (∀ A B : ℤ, ⨆ (x : ℕ × ℕ × ℕ × ℕ) (_ : ((x.2.2.1 : ℤ) - x.2.1) + x.1 = A ∧
        ((x.2.2.2 : ℤ) + x.2.1) + x.1 = B), sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2 =
        sympPoly p A B) ∧
      (⨆ x : ℕ × ℕ × ℕ × ℕ, sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2) = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ × ℕ => sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  refine howe_generic hp (fun α β s => (sympHarmS p (α + s) (β - s)).map (sympEDagger p ^ s))
    iSup_sympHarmS_nat iSupIndep_sympHarmS_nat
    (fun x : ℕ × ℕ × ℕ × ℕ => sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2) (fun x => x.1)
    (fun x => ((x.2.2.1 : ℤ) - x.2.1, (x.2.2.2 : ℤ) + x.2.1)) (fun x => x.2.1) ?_ ?_ ?_
  · intro x
    simp only [sympHowePiece, sub_add_cancel, add_sub_cancel_right]
  · rintro ⟨t, s, a, b⟩ ⟨t', s', a', b'⟩ h1 h2 h3
    simp only [Prod.mk.injEq] at h1 h2 h3
    obtain ⟨e1, e2⟩ := h2
    subst h1 h3
    have : a = a' := by omega
    have : b = b' := by omega
    subst_vars; rfl
  · intro t₀ α β s₀ h
    have h' := nonneg_of_map_ne_bot (inf_le_left : sympHarmS p (α + s₀) (β - s₀) ≤ _) h
    refine ⟨(t₀, s₀, (α + s₀).toNat, (β - s₀).toNat), rfl, ?_, rfl⟩
    simp only [Prod.mk.injEq]; omega

private theorem howe21 (hp : 0 < p) :
    (∀ A B : ℤ, ⨆ (x : ℕ × ℕ × ℕ × ℕ) (_ : ((x.2.2.1 : ℤ) + x.2.1) + x.1 = A ∧
        ((x.2.2.2 : ℤ) - x.2.1) + x.1 = B), sympHowePieceDagger p x.1 x.2.1 x.2.2.1 x.2.2.2 =
        sympPoly p A B) ∧
      (⨆ x : ℕ × ℕ × ℕ × ℕ, sympHowePieceDagger p x.1 x.2.1 x.2.2.1 x.2.2.2) = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ × ℕ => sympHowePieceDagger p x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  refine howe_generic hp (fun α β s => (sympHarmSDagger p (α - s) (β + s)).map (sympE p ^ s))
    iSup_sympHarmSDagger_nat iSupIndep_sympHarmSDagger_nat
    (fun x : ℕ × ℕ × ℕ × ℕ => sympHowePieceDagger p x.1 x.2.1 x.2.2.1 x.2.2.2) (fun x => x.1)
    (fun x => ((x.2.2.1 : ℤ) + x.2.1, (x.2.2.2 : ℤ) - x.2.1)) (fun x => x.2.1) ?_ ?_ ?_
  · intro x
    simp only [sympHowePieceDagger, sub_add_cancel, add_sub_cancel_right]
  · rintro ⟨t, s, a, b⟩ ⟨t', s', a', b'⟩ h1 h2 h3
    simp only [Prod.mk.injEq] at h1 h2 h3
    obtain ⟨e1, e2⟩ := h2
    subst h1 h3
    have : a = a' := by omega
    have : b = b' := by omega
    subst_vars; rfl
  · intro t₀ α β s₀ h
    have h' := nonneg_of_map_ne_bot (inf_le_left : sympHarmSDagger p (α - s₀) (β + s₀) ≤ _) h
    refine ⟨(t₀, s₀, (α - s₀).toNat, (β + s₀).toNat), rfl, ?_, rfl⟩
    simp only [Prod.mk.injEq]; omega

/-- **[BDeSELS14b, (20)]**: for `p ≥ 1`,
`P(ℝ^{4p}; ℂ) = ⨁_{t} ⨁_{a ≥ b} ⨁_{s ≤ a−b} |z|^{2t} 𝓔†^s H^S_{a,b}`, the family indexed by
`(t, s, a, b) ∈ ℕ⁴`, its members off `b ≤ a`, `s ≤ a − b` being `0` (`sympHowePiece_ne_bot`). -/
theorem iSup_sympHowePiece (hp : 0 < p) :
    (⨆ x : ℕ × ℕ × ℕ × ℕ, sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2) = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ × ℕ => sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ⟨(howe20 hp).2.1, (howe20 hp).2.2⟩

/-- **[BDeSELS14b, (21)]**: for `p ≥ 1`,
`P(ℝ^{4p}; ℂ) = ⨁_{t} ⨁_{a ≤ b} ⨁_{s ≤ b−a} |z|^{2t} 𝓔^s H^{S†}_{a,b}`, the family indexed by
`(t, s, a, b) ∈ ℕ⁴`, its members off `a ≤ b`, `s ≤ b − a` being `0`
(`sympHowePieceDagger_ne_bot`). -/
theorem iSup_sympHowePieceDagger (hp : 0 < p) :
    (⨆ x : ℕ × ℕ × ℕ × ℕ, sympHowePieceDagger p x.1 x.2.1 x.2.2.1 x.2.2.2) = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ × ℕ => sympHowePieceDagger p x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ⟨(howe21 hp).2.1, (howe21 hp).2.2⟩

variable (p) in
/-- **The summand of (19)**: `|z|^{2t} 𝓔†^s H^S_{a+s,b−s}` for `a ≥ b` (Corollary 2) and
`|z|^{2t} 𝓔^s H^{S†}_{a−s,b+s}` for `a < b` (Proposition 4), the pieces of `|z|^{2t} H_{a,b}`. -/
def sympHoweMixPiece (t a b s : ℕ) : Submodule ℂ (HZPoly (p + p)) :=
  (if a < b then (sympHarmSDagger p ((a : ℤ) - s) ((b : ℤ) + s)).map (sympE p ^ s)
    else (sympHarmS p ((a : ℤ) + s) ((b : ℤ) - s)).map (sympEDagger p ^ s)).map
      (hzNormSqOp (p + p) ^ t)

/-- **[BDeSELS14b, (19)]**: for `p ≥ 1`, `P(ℝ^{4p}; ℂ) = ⨁_t [⨁_{a<b} |z|^{2t}(H^{S†}_{a,b} ⊕
𝓔H^{S†}_{a−1,b+1} ⊕ ⋯ ⊕ 𝓔^a H^{S†}_{0,b+a}) ⊕ ⨁_{a≥b} |z|^{2t}(H^S_{a,b} ⊕ 𝓔†H^S_{a+1,b−1} ⊕ ⋯ ⊕
𝓔†^b H^S_{a+b,0})]`, indexed by `(t, a, b, s) ∈ ℕ⁴` (the members with `s > min(a, b)` are `0`). -/
theorem iSup_sympHoweMixPiece (hp : 0 < p) :
    (⨆ x : ℕ × ℕ × ℕ × ℕ, sympHoweMixPiece p x.1 x.2.1 x.2.2.1 x.2.2.2) = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ × ℕ => sympHoweMixPiece p x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h := howe_generic hp (fun α β s => if α < β then
      (sympHarmSDagger p (α - s) (β + s)).map (sympE p ^ s)
    else (sympHarmS p (α + s) (β - s)).map (sympEDagger p ^ s))
    (fun α β => by
      split_ifs
      · exact iSup_sympHarmSDagger_nat α β
      · exact iSup_sympHarmS_nat α β)
    (fun α β => by
      split_ifs
      · exact iSupIndep_sympHarmSDagger_nat α β
      · exact iSupIndep_sympHarmS_nat α β)
    (fun x : ℕ × ℕ × ℕ × ℕ => sympHoweMixPiece p x.1 x.2.1 x.2.2.1 x.2.2.2) (fun x => x.1)
    (fun x => ((x.2.1 : ℤ), (x.2.2.1 : ℤ))) (fun x => x.2.2.2) ?_ ?_ ?_
  · exact ⟨h.2.1, h.2.2⟩
  · intro x
    simp only [sympHoweMixPiece, Nat.cast_lt]
  · rintro ⟨t, a, b, s⟩ ⟨t', a', b', s'⟩ h1 h2 h3
    simp only [Prod.mk.injEq, Nat.cast_inj] at h1 h2 h3
    obtain ⟨rfl, rfl⟩ := h2
    subst h1 h3; rfl
  · intro t₀ α β s₀ h
    have h' : 0 ≤ α ∧ 0 ≤ β := by
      split_ifs at h
      · have := nonneg_of_map_ne_bot (inf_le_left : sympHarmSDagger p (α - s₀) (β + s₀) ≤ _) h
        omega
      · have := nonneg_of_map_ne_bot (inf_le_left : sympHarmS p (α + s₀) (β - s₀) ≤ _) h
        omega
    exact ⟨(t₀, α.toNat, β.toNat, s₀), rfl, by simp only [Prod.mk.injEq]; omega, rfl⟩

end Howe

/-! ## Corollary 10 -/

section Cor10

variable {p : ℕ}

private theorem degZ_add_degZc {n : ℕ} (μ : Fin (n + n) →₀ ℕ) :
    degZ μ + degZc μ = Finsupp.weight 1 μ := by
  rw [degZ, degZc, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_add]
  simp

/-- **`P_k = ⨁_{a+b=k} P_{a,b}`**: the homogeneous polynomials of degree `k` are the sum of the
bihomogeneous ones of bidegree `(a, b)`, `a + b = k`. -/
theorem iSup_sympPoly_eq_homogeneousSubmodule (k : ℕ) :
    ⨆ (x : ℕ × ℕ) (_ : x.1 + x.2 = k), sympPoly p x.1 x.2 =
      MvPolynomial.homogeneousSubmodule (Fin (p + p + (p + p))) ℂ k := by
  refine le_antisymm (iSup₂_le fun x hx f hf => ?_) fun f hf => ?_
  · rw [sympPoly_natCast] at hf
    rw [MvPolynomial.mem_homogeneousSubmodule]
    intro μ hμ
    have := (mem_hzBihom_iff.1 hf) μ (MvPolynomial.mem_support_iff.2 hμ)
    rw [← degZ_add_degZc, this.1, this.2, hx]
  · rw [MvPolynomial.mem_homogeneousSubmodule] at hf
    rw [f.as_sum]
    refine Submodule.sum_mem _ fun μ hμ => Submodule.mem_iSup_of_mem (degZ μ, degZc μ)
      (Submodule.mem_iSup_of_mem ?_ ?_)
    · rw [degZ_add_degZc]; exact hf (MvPolynomial.mem_support_iff.1 hμ)
    · rw [sympPoly_natCast, mem_hzBihom_iff]
      intro ν hν
      rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hν)]
      exact ⟨rfl, rfl⟩

/-- **[BDeSELS14b, Corollary 10]**: for `p ≥ 1` the homogeneous polynomials of degree `k` split as
`P_k = ⨁_{2t + a + b = k} |z|^{2t} 𝓔†^s H^S_{a,b}` (`a ≥ b`, `s ≤ a − b`; the other members of the
family vanish): the restriction of (20) to the total degree `k`, the paper's diagrams for
`P_0, …, P_5` being the cases `k ≤ 5` (row `t`, column `s`). -/
theorem iSup_sympHowePiece_degree (hp : 0 < p) (k : ℕ) :
    ⨆ (x : ℕ × ℕ × ℕ × ℕ) (_ : 2 * x.1 + x.2.2.1 + x.2.2.2 = k),
        sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2 =
      MvPolynomial.homogeneousSubmodule (Fin (p + p + (p + p))) ℂ k ∧
    iSupIndep fun x : {x : ℕ × ℕ × ℕ × ℕ // 2 * x.1 + x.2.2.1 + x.2.2.2 = k} =>
      sympHowePiece p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 := by
  refine ⟨?_, (iSup_sympHowePiece hp).2.comp Subtype.val_injective⟩
  rw [← iSup_sympPoly_eq_homogeneousSubmodule]
  refine le_antisymm (iSup₂_le fun x hx => ?_) (iSup₂_le fun y hy => ?_)
  · obtain ⟨t, s, a, b⟩ := x
    by_cases h0 : sympHowePiece p t s a b = ⊥
    · rw [h0]; exact bot_le
    obtain ⟨hba, hs⟩ := sympHowePiece_ne_bot h0
    refine le_trans ?_ (le_iSup₂_of_le (f := fun (y : ℕ × ℕ) (_ : y.1 + y.2 = k) =>
      sympPoly p y.1 y.2) (a - s + t, b + s + t) (by simp only at hx ⊢; omega) le_rfl)
    rw [← (howe20 hp).1]
    exact le_iSup₂_of_le (f := fun (x : ℕ × ℕ × ℕ × ℕ) (_ : ((x.2.2.1 : ℤ) - x.2.1) + x.1 =
      ((a - s + t : ℕ) : ℤ) ∧ ((x.2.2.2 : ℤ) + x.2.1) + x.1 = ((b + s + t : ℕ) : ℤ)) =>
        sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2) (t, s, a, b) (by simp only; omega) le_rfl
  · rw [← (howe20 hp).1]
    refine iSup₂_le fun x hx => le_iSup₂_of_le (f := fun (x : ℕ × ℕ × ℕ × ℕ)
      (_ : 2 * x.1 + x.2.2.1 + x.2.2.2 = k) => sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2) x ?_
      le_rfl
    omega

/-- **[BDeSELS14b, Corollary 10], the diagram for `P_2`**: for `p ≥ 1`,
`P_2 = r²H^S_{0,0} ⊕ H^{S†}_{0,2} ⊕ 𝓔†H^S_{2,0} ⊕ H^S_{2,0} ⊕ H^S_{1,1}` (`r² = |z|²`; the paper's
`H^{S†}_{0,2}` is the member `𝓔†²H^S_{2,0}` of (20), Corollary 7). -/
theorem homogeneousSubmodule_two_eq (hp : 0 < p) :
    ⨆ i, ![(sympHarmS p 0 0).map (hzNormSqOp (p + p)), sympHarmSDagger p 0 2,
        (sympHarmS p 2 0).map (sympEDagger p), sympHarmS p 2 0, sympHarmS p 1 1] i =
      MvPolynomial.homogeneousSubmodule (Fin (p + p + (p + p))) ℂ 2 ∧
    iSupIndep ![(sympHarmS p 0 0).map (hzNormSqOp (p + p)), sympHarmSDagger p 0 2,
        (sympHarmS p 2 0).map (sympEDagger p), sympHarmS p 2 0, sympHarmS p 1 1] := by
  set F := ![(sympHarmS p 0 0).map (hzNormSqOp (p + p)), sympHarmSDagger p 0 2,
        (sympHarmS p 2 0).map (sympEDagger p), sympHarmS p 2 0, sympHarmS p 1 1] with hF
  set G := fun x : {x : ℕ × ℕ × ℕ × ℕ // 2 * x.1 + x.2.2.1 + x.2.2.2 = 2} =>
    sympHowePiece p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 with hG
  let f : Fin 5 → {x : ℕ × ℕ × ℕ × ℕ // 2 * x.1 + x.2.2.1 + x.2.2.2 = 2} :=
    ![⟨(1, 0, 0, 0), rfl⟩, ⟨(0, 2, 2, 0), rfl⟩, ⟨(0, 1, 2, 0), rfl⟩, ⟨(0, 0, 2, 0), rfl⟩,
      ⟨(0, 0, 1, 1), rfl⟩]
  have hb := (bijOn_sympEDagger_pow (p := p) (0 : ℤ) 2).1
  simp only [Nat.cast_ofNat, zero_add] at hb
  have hfinj : Function.Injective f := by decide
  have hle : ∀ i, F i ≤ G (f i) := fun i => by
    fin_cases i <;> simp [F, G, f, sympHowePiece, Module.End.one_eq_id, Submodule.map_id]
    exact fun y hy => let ⟨x, hx, e⟩ := hb.surjOn hy; ⟨x, hx, e⟩
  have hsurj : ∀ k, G k ≠ ⊥ → ∃ i, f i = k ∧ G k ≤ F i := by
    rintro ⟨⟨t, s, a, b⟩, hk⟩ h0
    obtain ⟨hba, hs⟩ := sympHowePiece_ne_bot h0
    simp only at hk hba hs
    rcases (show (t = 1 ∧ s = 0 ∧ a = 0 ∧ b = 0) ∨ (t = 0 ∧ s = 2 ∧ a = 2 ∧ b = 0) ∨
        (t = 0 ∧ s = 1 ∧ a = 2 ∧ b = 0) ∨ (t = 0 ∧ s = 0 ∧ a = 2 ∧ b = 0) ∨
        (t = 0 ∧ s = 0 ∧ a = 1 ∧ b = 1) by omega) with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨0, rfl, by simp [F, G, sympHowePiece, Module.End.one_eq_id, Submodule.map_id]⟩
    · refine ⟨1, rfl, ?_⟩
      simp only [F, G, sympHowePiece]
      simp only [pow_zero, Module.End.one_eq_id, Submodule.map_id]
      rintro _ ⟨x, hx, rfl⟩
      exact hb.mapsTo (by simpa using hx)
    · exact ⟨2, rfl, by simp [F, G, sympHowePiece, Module.End.one_eq_id, Submodule.map_id]⟩
    · exact ⟨3, rfl, by simp [F, G, sympHowePiece, Module.End.one_eq_id, Submodule.map_id]⟩
    · exact ⟨4, rfl, by simp [F, G, sympHowePiece, Module.End.one_eq_id, Submodule.map_id]⟩
  obtain ⟨hsup, hind⟩ := iSup_eq_of_reindex F G f hle (fun i i' _ _ e => hfinj e) hsurj
  refine ⟨?_, hind ((iSup_sympHowePiece_degree hp 2).2)⟩
  rw [hsup, ← (iSup_sympHowePiece_degree hp 2).1, iSup_subtype']

end Cor10

/-! ## Theorem 3 -/

section Thm3

variable {p : ℕ}

private theorem comm_pow_apply {A B : Module.End ℂ (HZPoly (p + p))} (h : A * B = B * A) (n : ℕ)
    (x : HZPoly (p + p)) : A ((B ^ n) x) = (B ^ n) (A x) := by
  rw [← mul_apply_eq_comp, (Commute.pow_right h n).eq, mul_apply_eq_comp]

private theorem pow_mem_of_stable {T : Module.End ℂ (HZPoly (p + p))}
    {U : Submodule ℂ (HZPoly (p + p))} (hU : ∀ x ∈ U, T x ∈ U) (n : ℕ) :
    ∀ x ∈ U, (T ^ n) x ∈ U := by
  induction n with
  | zero => simp
  | succ n ih => intro x hx; rw [pow_succ', mul_apply_eq_comp]; exact hU _ (ih x hx)

/-- `𝔰𝔭_{2p}(ℂ)` commutes with `|z|²`. -/
private theorem hzNormSqOp_commute_sympSpGens {g : Module.End ℂ (HZPoly (p + p))} (hg : g ∈ sympSpGens p) :
    g * hzNormSqOp (p + p) = hzNormSqOp (p + p) * g := by
  obtain ⟨D, hD, rfl⟩ := hg
  have := derivation_comm_mulLeft D (hzNormSq (p + p))
  rw [(sympSpGensDer_props hD).2.2.1, LinearMap.mulLeft_zero_eq_zero, sub_eq_zero] at this
  rw [hzNormSqOp_eq_mulLeft]
  exact this

/-- **`Δ|z|^{2(m+1)} f = (m + 1)(α + β + 2p + m)|z|^{2m} f`** for `f ∈ H_{α,β}`, `Δ` the operator
`hzLapOp = ∑ ∂_{z̄ⱼ}∂_{zⱼ}` (a quarter of the Laplacian). -/
private theorem hzLapOp_hzNormSqOp_pow_succ {α β : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p α β)
    (m : ℕ) : hzLapOp (p + p) ((hzNormSqOp (p + p) ^ (m + 1)) f) =
      (((m : ℂ) + 1) * ((α : ℂ) + β + ((p + p : ℕ) : ℂ) + m)) • (hzNormSqOp (p + p) ^ m) f := by
  have key : ∀ g, hzLapOp (p + p) (hzNormSqOp (p + p) g) =
      (hzEulerOp (p + p) g + hzEulerDaggerOp (p + p) g + ((p + p : ℕ) : ℂ) • g) +
        hzNormSqOp (p + p) (hzLapOp (p + p) g) := fun g => by
    have := LinearMap.congr_fun (hzLapOp_comm_hzNormSqOp (n := p + p)) g
    simp only [LinearMap.sub_apply, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at this
    rw [sub_eq_iff_eq_add] at this
    exact this
  induction m with
  | zero =>
    obtain ⟨hf1, hf2⟩ := mem_sympHarm.1 hf
    rw [zero_add, pow_one, key, hf2, map_zero, add_zero, hzEulerOp_of_mem_sympPoly hf1,
      hzEulerDaggerOp_of_mem_sympPoly hf1, pow_zero, one_apply_eq_self]
    push_cast
    module
  | succ m ih =>
    have hm := pow_hzNormSqOp_mem_sympPoly hf (m + 1)
    have e : hzNormSqOp (p + p) ((hzNormSqOp (p + p) ^ m) f) =
        (hzNormSqOp (p + p) ^ (m + 1)) f := by
      rw [pow_succ', mul_apply_eq_comp]
    rw [pow_succ' _ (m + 1), mul_apply_eq_comp, key, ih, map_smul, e,
      hzEulerOp_of_mem_sympPoly hm, hzEulerDaggerOp_of_mem_sympPoly hm]
    push_cast
    module

/-- `Δ^t |z|^{2t} f = ∏_{i<t} (i + 1)(α + β + 2p + i) f` for `f ∈ H_{α,β}`. -/
private theorem hzLapOp_pow_hzNormSqOp_pow {α β : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p α β)
    (t : ℕ) : (hzLapOp (p + p) ^ t) ((hzNormSqOp (p + p) ^ t) f) =
      (∏ i ∈ Finset.range t, (((i : ℂ) + 1) * ((α : ℂ) + β + ((p + p : ℕ) : ℂ) + i))) • f := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, mul_apply_eq_comp, hzLapOp_hzNormSqOp_pow_succ hf, map_smul, ih, smul_smul,
      Finset.prod_range_succ, mul_comm]

variable (p) in
/-- **The `(𝔰𝔩(2) ⊕ 𝔰𝔩(2)) × Sp(p)`-module `M_{a,b} = ⨁_{t, s ≤ a−b} |z|^{2t} 𝓔†^s H^S_{a,b}`** of
[BDeSELS14b, Theorem 3] (the summands with `s > a − b` are `0`, `sympHowePiece_ne_bot`), the
realization of `(I^∞_{a,b} ⊗ I_{a,b}) ⊗ H_{a,b}`, `H_{a,b}` realized by `H^S_{a,b}`, of highest
weight `(a, b, 0, …, 0)` (Theorem 1), not the printed `(a + b, 0, …, 0)`
(`sympHarmS_highestWeight_printed`). -/
def sympHoweM (a b : ℕ) : Submodule ℂ (HZPoly (p + p)) :=
  ⨆ x : ℕ × ℕ, sympHowePiece p x.1 x.2 a b

variable (p) in
/-- **The operators of [BDeSELS14b, Theorem 3]**: the Howe dual `𝔰𝔩(2) ⊕ 𝔰𝔩(2)`, generated by
`|z|²`, `Δ`, `E_z`, `E_{z̄}`, `𝓔`, `𝓔†`, and the basis of `𝔰𝔭_{2p}(ℂ)`. -/
def sympHoweOps : Set (Module.End ℂ (HZPoly (p + p))) :=
  {T | T = hzNormSqOp (p + p) ∨ T = hzLapOp (p + p) ∨ T = hzEulerOp (p + p) ∨
    T = hzEulerDaggerOp (p + p) ∨ T = sympE p ∨ T = sympEDagger p ∨ T ∈ sympSpGens p}

/-- `|z|^{2t} 𝓔†^s h ∈ M_{a,b}` for `h ∈ H^S_{a,b}`. -/
private theorem mem_sympHoweM {a b : ℕ} (t s : ℕ) {h : HZPoly (p + p)} (hh : h ∈ sympHarmS p a b) :
    (hzNormSqOp (p + p) ^ t) ((sympEDagger p ^ s) h) ∈ sympHoweM p a b :=
  Submodule.mem_iSup_of_mem (t, s) ⟨_, ⟨h, hh, rfl⟩, rfl⟩

/-- The summand `|z|^{2t} 𝓔†^s H^S_{a,b}` lies in `P_{a−s+t,b+s+t}`. -/
private theorem sympHowePiece_le_sympPoly (t s a b : ℕ) :
    sympHowePiece p t s a b ≤ sympPoly p ((a : ℤ) - s + t) ((b : ℤ) + s + t) := by
  rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  exact pow_hzNormSqOp_mem_sympPoly ((sympString p).X_pow_mem hh.1 s) t

/-- The operator `E_z + i E_{z̄}`, whose eigenvalue `A + iB` on `P_{A,B}` gives the bidegree. -/
private def bidegOp (p : ℕ) : Module.End ℂ (HZPoly (p + p)) :=
  hzEulerOp (p + p) + Complex.I • hzEulerDaggerOp (p + p)

private theorem bidegOp_of_mem {A B : ℤ} {v : HZPoly (p + p)} (hv : v ∈ sympPoly p A B) :
    bidegOp p v = ((A : ℂ) + Complex.I * B) • v := by
  rw [bidegOp, LinearMap.add_apply, LinearMap.smul_apply, hzEulerOp_of_mem_sympPoly hv,
    hzEulerDaggerOp_of_mem_sympPoly hv, smul_smul, add_smul]

private theorem bideg_inj {A B A' B' : ℤ}
    (e : (A : ℂ) + Complex.I * B = (A' : ℂ) + Complex.I * B') : A = A' ∧ B = B' := by
  have h1 := congrArg Complex.re e
  have h2 := congrArg Complex.im e
  simp at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem bidegOp_stable {U : Submodule ℂ (HZPoly (p + p))}
    (hU : ∀ T ∈ sympHoweOps p, ∀ x ∈ U, T x ∈ U) : ∀ x ∈ U, bidegOp p x ∈ U := fun x hx =>
  add_mem (hU _ (Or.inr (Or.inr (Or.inl rfl))) x hx)
    (U.smul_mem _ (hU _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) x hx))

private theorem sympHowePiece_le_eigen (a b : ℕ) (x : ℕ × ℕ) :
    sympHowePiece p x.1 x.2 a b ≤ (bidegOp p).eigenspace
      ((((a : ℤ) - x.2 + x.1 : ℤ) : ℂ) + Complex.I * (((b : ℤ) + x.2 + x.1 : ℤ) : ℂ)) :=
  fun _ hv => Module.End.mem_eigenspace_iff.2
    (bidegOp_of_mem (sympHowePiece_le_sympPoly _ _ _ _ hv))

private theorem sympHowe_eigen_inj (a b : ℕ) :
    Function.Injective fun x : ℕ × ℕ =>
      (((a : ℤ) - x.2 + x.1 : ℤ) : ℂ) + Complex.I * (((b : ℤ) + x.2 + x.1 : ℤ) : ℂ) := by
  rintro ⟨t, s⟩ ⟨t', s'⟩ e
  obtain ⟨h1, h2⟩ := bideg_inj e
  have : t = t' := by omega
  have : s = s' := by omega
  subst_vars; rfl

/-- **[BDeSELS14b, Theorem 3 (i)]**: for `p ≥ 1`, `P(ℝ^{4p}; ℂ) = ⨁_{a ≥ b} M_{a,b}`. -/
theorem iSup_sympHoweM (hp : 0 < p) :
    ⨆ (x : ℕ × ℕ) (_ : x.2 ≤ x.1), sympHoweM p x.1 x.2 = ⊤ ∧
      iSupIndep fun x : {x : ℕ × ℕ // x.2 ≤ x.1} => sympHoweM p x.1.1 x.1.2 := by
  have hM : ∀ k : ℕ × ℕ, (⨆ (i : ℕ × ℕ × ℕ × ℕ) (_ : (i.2.2.1, i.2.2.2) = k),
      sympHowePiece p i.1 i.2.1 i.2.2.1 i.2.2.2) = sympHoweM p k.1 k.2 := by
    rintro ⟨a, b⟩
    refine le_antisymm (iSup₂_le fun i hi => ?_) (iSup_le fun x => ?_)
    · obtain ⟨t, s, a', b'⟩ := i
      simp only [Prod.mk.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact le_iSup (fun x : ℕ × ℕ => sympHowePiece p x.1 x.2 a' b') (t, s)
    · exact le_iSup₂_of_le (f := fun (i : ℕ × ℕ × ℕ × ℕ) (_ : (i.2.2.1, i.2.2.2) = (a, b)) =>
        sympHowePiece p i.1 i.2.1 i.2.2.1 i.2.2.2) (x.1, x.2, a, b) rfl le_rfl
  refine ⟨eq_top_iff.2 ?_, ?_⟩
  · rw [← (iSup_sympHowePiece hp).1]
    refine iSup_le fun i => ?_
    by_cases h0 : sympHowePiece p i.1 i.2.1 i.2.2.1 i.2.2.2 = ⊥
    · rw [h0]; exact bot_le
    · exact le_iSup₂_of_le (f := fun (x : ℕ × ℕ) (_ : x.2 ≤ x.1) => sympHoweM p x.1 x.2)
        (i.2.2.1, i.2.2.2) (sympHowePiece_ne_bot h0).1
        (le_iSup (fun x : ℕ × ℕ => sympHowePiece p x.1 x.2 i.2.2.1 i.2.2.2) (i.1, i.2.1))
  · have := (iSupIndep_group (iSup_sympHowePiece hp).2
      (fun i : ℕ × ℕ × ℕ × ℕ => (i.2.2.1, i.2.2.2))).comp
      (Subtype.val_injective (p := fun x : ℕ × ℕ => x.2 ≤ x.1))
    simpa only [Function.comp_def, hM] using this

/-- **[BDeSELS14b, Theorem 3 (ii)]**: `M_{a,b}` is invariant under `|z|²`, `Δ`, `E_z`, `E_{z̄}`,
`𝓔`, `𝓔†` and `𝔰𝔭_{2p}(ℂ)`. -/
theorem sympHoweM_invariant {a b : ℕ} {T : Module.End ℂ (HZPoly (p + p))}
    (hT : T ∈ sympHoweOps p) {u : HZPoly (p + p)} (hu : u ∈ sympHoweM p a b) :
    T u ∈ sympHoweM p a b := by
  refine Submodule.iSup_induction _ (motive := fun u => T u ∈ sympHoweM p a b) hu ?_
    (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
  rintro ⟨t, s⟩ _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  have hX : (sympEDagger p ^ s) h ∈ sympHarm p ((a : ℤ) - s) ((b : ℤ) + s) :=
    (sympString p).X_pow_mem hh.1 s
  have hP := sympHowePiece_le_sympPoly (p := p) t s a b ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | hg
  · rw [← mul_apply_eq_comp, ← pow_succ']
    exact mem_sympHoweM (t + 1) s hh
  · rcases t with _ | m
    · rw [pow_zero, one_apply_eq_self, (mem_sympHarm.1 hX).2]; exact zero_mem _
    · rw [hzLapOp_hzNormSqOp_pow_succ hX]
      exact Submodule.smul_mem _ _ (mem_sympHoweM m s hh)
  · rw [hzEulerOp_of_mem_sympPoly hP]; exact Submodule.smul_mem _ _ (mem_sympHoweM t s hh)
  · rw [hzEulerDaggerOp_of_mem_sympPoly hP]; exact Submodule.smul_mem _ _ (mem_sympHoweM t s hh)
  · rw [comm_pow_apply sympE_comm_hzNormSqOp]
    rcases s with _ | m
    · rw [pow_zero, one_apply_eq_self, LinearMap.mem_ker.1 hh.2, map_zero]; exact zero_mem _
    · rw [sympE_sympEDagger_pow hh.1 m, LinearMap.mem_ker.1 hh.2, map_zero, add_zero, map_smul]
      exact Submodule.smul_mem _ _ (mem_sympHoweM t m hh)
  · rw [comm_pow_apply sympEDagger_comm_hzNormSqOp, show sympEDagger p ((sympEDagger p ^ s) h) =
      (sympEDagger p ^ (s + 1)) h by rw [pow_succ', mul_apply_eq_comp]]
    exact mem_sympHoweM t (s + 1) hh
  · rw [comm_pow_apply (hzNormSqOp_commute_sympSpGens hg),
      comm_pow_apply (sympEDagger_commute_sympSpGens hg).symm]
    exact mem_sympHoweM t s (sympHarmS_isPolySpInvariant a b _ hg h hh)

/-- **[BDeSELS14b, Theorem 3 (iii)], the tensor structure**: for `p ≥ 1`, `s ≤ a − b`,
`h ↦ |z|^{2t} 𝓔†^s h` is injective on `H^S_{a,b}`, and the summands `|z|^{2t} 𝓔†^s H^S_{a,b}` of
`M_{a,b}` are independent: `M_{a,b} ≅ ℂ[X] ⊗ span{𝓔†^s : s ≤ a − b} ⊗ H^S_{a,b}`. -/
theorem sympHoweM_tensor (hp : 0 < p) {a b : ℕ} :
    (∀ t s, s ≤ a - b → ∀ h ∈ sympHarmS p a b,
      (hzNormSqOp (p + p) ^ t) ((sympEDagger p ^ s) h) = 0 → h = 0) ∧
    iSupIndep fun x : ℕ × ℕ => sympHowePiece p x.1 x.2 a b := by
  refine ⟨fun t s hs h hh h0 => ?_, (iSup_sympHowePiece hp).2.comp
    (f := fun x : ℕ × ℕ => (x.1, x.2, a, b)) fun x y e => by simpa [Prod.ext_iff] using e⟩
  have h1 := hzNormSqOp_pow_injective hp t (h0.trans (map_zero _).symm)
  have h2 := sympE_pow_sympEDagger_pow (p := p) hh 0 s
  rw [zero_add, h1, map_zero, pow_zero, one_apply_eq_self] at h2
  refine (smul_eq_zero.1 h2.symm).resolve_left (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
  have hi := Finset.mem_range.1 hi
  refine mul_ne_zero (Nat.cast_add_one_ne_zero _) ?_
  have : ((a : ℤ) - b - ((0 + i : ℕ) : ℤ)) ≠ 0 := by omega
  exact_mod_cast this

/-- **[BDeSELS14b, Theorem 3 (iii)], the Verma module `I^∞_{a,b}`**: every `h ∈ H^S_{a,b}` is a
lowest weight vector of the harmonic triple `(E_z + E_{z̄} + 2p, ½|z|², −½Δ_{4p})`
(`isSlTwoTriple_harmonic`; `−½Δ_{4p} = −2 hzLapOp`) of lowest weight `a + b + 2p`, and for `h ≠ 0`
its orbit `span{|z|^{2t} h}` is irreducible. -/
theorem sympHarmS_verma (hp : 0 < p) {a b : ℕ} {h : HZPoly (p + p)} (hh : h ∈ sympHarmS p a b) :
    (hzEulerOp (p + p) + hzEulerDaggerOp (p + p) + ((p + p : ℕ) : ℂ) • 1) h =
        ((a + b + (p + p) : ℕ) : ℂ) • h ∧ ((-2 : ℂ) • hzLapOp (p + p)) h = 0 ∧
      ∀ U ≤ lowestSpan ((1 / 2 : ℂ) • hzNormSqOp (p + p)) h,
        (∀ u ∈ U, ((1 / 2 : ℂ) • hzNormSqOp (p + p)) u ∈ U) →
        (∀ u ∈ U, ((-2 : ℂ) • hzLapOp (p + p)) u ∈ U) → U ≠ ⊥ →
        U = lowestSpan ((1 / 2 : ℂ) • hzNormSqOp (p + p)) h := by
  obtain ⟨h1, h2⟩ := mem_sympHarm.1 hh.1
  have hH : (hzEulerOp (p + p) + hzEulerDaggerOp (p + p) + ((p + p : ℕ) : ℂ) • 1) h =
      ((a + b + (p + p) : ℕ) : ℂ) • h := by
    rw [LinearMap.add_apply, LinearMap.add_apply, hzEulerOp_of_mem_sympPoly h1,
      hzEulerDaggerOp_of_mem_sympPoly h1, LinearMap.smul_apply, one_apply_eq_self]
    push_cast; module
  have hY : ((-2 : ℂ) • hzLapOp (p + p)) h = 0 := by rw [LinearMap.smul_apply, h2, smul_zero]
  refine ⟨hH, hY, fun U hU hX hY' hne => isSlTwoTriple_harmonic.eq_lowestSpan hH hY
    (fun i => ?_) hU hX hY' hne⟩
  exact_mod_cast (by omega : a + b + (p + p) + i ≠ 0)

/-- **[BDeSELS14b, Theorem 3 (iii)], the module `I_{a,b}`**: for `b ≤ a`, every `h ∈ H^S_{a,b}` is a
lowest weight vector of weight `−(a − b)` of the triple `(E_{z̄} − E_z, 𝓔†, 𝓔)`
(`isSlTwoTriple_symp`), `𝓔†^{a−b+1} h = 0`, and for `h ≠ 0` its string
`span{𝓔†^s h : s ≤ a − b}`, of highest weight `a − b`, is irreducible. -/
theorem sympHarmS_string {a b : ℕ} (hab : b ≤ a) {h : HZPoly (p + p)}
    (hh : h ∈ sympHarmS p a b) :
    (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) h = (-((a - b : ℕ) : ℂ)) • h ∧ sympE p h = 0 ∧
      (sympEDagger p ^ (a - b + 1)) h = 0 ∧
      ∀ U ≤ lowestSpan (sympEDagger p) h, (∀ u ∈ U, sympEDagger p u ∈ U) →
        (∀ u ∈ U, sympE p u ∈ U) → U ≠ ⊥ → U = lowestSpan (sympEDagger p) h := by
  have hH : (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) h = (-((a - b : ℕ) : ℂ)) • h := by
    rw [hzEulerDiff_of_mem hh.1, Nat.cast_sub hab]; congr 1; push_cast; ring
  have hN := sympEDagger_pow_eq_zero_of_mem_sympHarmS hab hh (s := a - b + 1) (by omega)
  refine ⟨hH, LinearMap.mem_ker.1 hh.2, hN, fun U hU hX hY hne =>
    isSlTwoTriple_symp.eq_lowestSpan_of_pow_eq_zero hH (LinearMap.mem_ker.1 hh.2) (a - b) hN
      (fun i hi => ?_) hU hX hY hne⟩
  have : (-((a - b : ℕ) : ℤ) + (i : ℤ)) ≠ 0 := by omega
  exact_mod_cast this

/-- **[BDeSELS14b, Theorem 3 (iv)]**: for `p = q + 2`, `b ≤ a`, given the cited highest weight
theory, `M_{a,b}` is irreducible under `(𝔰𝔩(2) ⊕ 𝔰𝔩(2)) × 𝔰𝔭_{2p}(ℂ)`: a nonzero subspace of
`M_{a,b}` invariant under `|z|²`, `Δ`, `E_z`, `E_{z̄}`, `𝓔`, `𝓔†` and `𝔰𝔭_{2p}(ℂ)` is `M_{a,b}`. The
proof splits a vector into its bidegree parts, brings a nonzero part `|z|^{2t}𝓔†^s h` back to `h`
by `Δ^t` and `𝓔^s`, and uses Theorem 1 (`sympHarmS_isPolySpIrreducible`). -/
theorem sympHoweM_irreducible (q : ℕ) (hT : PolySpHighestWeightTheory (q + 2)) {a b : ℕ}
    (hab : b ≤ a) {U : Submodule ℂ (HZPoly (q + 2 + (q + 2)))} (hU : U ≤ sympHoweM (q + 2) a b)
    (hinv : ∀ T ∈ sympHoweOps (q + 2), ∀ x ∈ U, T x ∈ U) (hne : U ≠ ⊥) :
    U = sympHoweM (q + 2) a b := by
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨f, hf, hsum⟩ := exists_finsupp_mem_inf_of_eigen (bidegOp (q + 2))
    (fun x : ℕ × ℕ => sympHowePiece (q + 2) x.1 x.2 a b) _ (sympHowe_eigen_inj a b)
    (sympHowePiece_le_eigen a b) (bidegOp_stable hinv) (hU huU) huU
  obtain ⟨⟨t, s⟩, hi⟩ : ∃ i, f i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hu0 (by rw [← hsum, Finsupp.sum, Finset.sum_eq_zero fun i _ => hc i])
  obtain ⟨⟨_, ⟨h, hh, rfl⟩, he⟩, hfU⟩ := hf (t, s)
  have hstab : ∀ {T}, T ∈ sympHoweOps (q + 2) → ∀ n : ℕ, ∀ x ∈ U, (T ^ n) x ∈ U :=
    fun hT' n => pow_mem_of_stable (hinv _ hT') n
  have hX : (sympEDagger (q + 2) ^ s) h ∈ sympHarm (q + 2) ((a : ℤ) - s) ((b : ℤ) + s) :=
    (sympString (q + 2)).X_pow_mem hh.1 s
  have hs : s ≤ a - b := by
    by_contra hs
    rw [sympEDagger_pow_eq_zero_of_mem_sympHarmS hab hh (by omega), map_zero] at he
    exact hi he.symm
  -- `Δ^t` brings the part back to `𝓔†^s h`
  have h1 : (sympEDagger (q + 2) ^ s) h ∈ U := by
    have hL := hstab (Or.inr (Or.inl rfl)) t _ hfU
    rw [← he, hzLapOp_pow_hzNormSqOp_pow hX] at hL
    refine (U.smul_mem_iff (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero
      (Nat.cast_add_one_ne_zero _) ?_)).1 hL
    have : ((a : ℤ) - s + (b + s) + ((q + 2 + (q + 2) : ℕ) : ℤ) + i) ≠ 0 := by omega
    exact_mod_cast this
  -- `𝓔^s` brings it back to `h`
  have h2 : h ∈ U := by
    have hE := hstab (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) s _ h1
    have e := sympE_pow_sympEDagger_pow (p := q + 2) hh 0 s
    rw [zero_add, pow_zero, one_apply_eq_self] at e
    rw [e] at hE
    refine (U.smul_mem_iff (Finset.prod_ne_zero_iff.2 fun i hi => mul_ne_zero
      (Nat.cast_add_one_ne_zero _) ?_)).1 hE
    have hi := Finset.mem_range.1 hi
    have : ((a : ℤ) - b - ((0 + i : ℕ) : ℤ)) ≠ 0 := by omega
    exact_mod_cast this
  have hh0 : h ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at he; exact hi he.symm
  -- Theorem 1
  have hHS : sympHarmS (q + 2) a b ≤ U := by
    have hirr := (sympHarmS_isPolySpIrreducible q hT hab).1
    rcases hirr.2.2 (U ⊓ sympHarmS (q + 2) a b) inf_le_right (fun g hg x hx =>
      ⟨hinv g (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hg)))))) x hx.1,
        hirr.2.1 g hg x hx.2⟩) with h0 | h0
    · exact absurd ((Submodule.eq_bot_iff _).1 h0 h ⟨h2, hh⟩) hh0
    · exact h0 ▸ inf_le_left
  refine le_antisymm hU (iSup_le fun x => ?_)
  rintro _ ⟨_, ⟨h', hh', rfl⟩, rfl⟩
  exact hstab (Or.inl rfl) x.1 _ (hstab (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    x.2 _ (hHS hh'))

/-- **[BDeSELS14b, Theorem 3 (v)], multiplicity freeness**: for `p ≥ 1` and `(a, b) ≠ (a', b')`, a
linear map `M_{a,b} → M_{a',b'}` commuting with `|z|²`, `Δ`, `E_z`, `E_{z̄}`, `𝓔`, `𝓔†` is `0`: it
sends `H^S_{a,b}` into the vectors of `M_{a',b'}` of bidegree `(a, b)` killed by `Δ` and `𝓔`, and
these are `0`. -/
theorem sympHoweM_hom_eq_zero (hp : 0 < p) {a b a' b' : ℕ} (hne : (a, b) ≠ (a', b'))
    (φ : Module.End ℂ (HZPoly (p + p))) (hφ : ∀ x ∈ sympHoweM p a b, φ x ∈ sympHoweM p a' b')
    (hcomm : ∀ T ∈ sympHoweOps p, ∀ x ∈ sympHoweM p a b, φ (T x) = T (φ x)) :
    ∀ x ∈ sympHoweM p a b, φ x = 0 := by
  -- `φ` kills `H^S_{a,b}`
  have hS : ∀ h ∈ sympHarmS p a b, φ h = 0 := by
    intro h hh
    have hhM : h ∈ sympHoweM p a b := by simpa using mem_sympHoweM 0 0 hh
    have hP : h ∈ sympPoly p a b := (mem_sympHarm.1 hh.1).1
    set y := φ h with hy
    have hyB : bidegOp p y = ((a : ℂ) + Complex.I * b) • y := by
      rw [hy, bidegOp, LinearMap.add_apply, LinearMap.smul_apply,
        ← hcomm _ (Or.inr (Or.inr (Or.inl rfl))) h hhM,
        ← hcomm _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h hhM, hzEulerOp_of_mem_sympPoly hP,
        hzEulerDaggerOp_of_mem_sympPoly hP, map_smul, map_smul, smul_smul, add_smul]
      norm_cast
    have hyL : hzLapOp (p + p) y = 0 := by
      rw [hy, ← hcomm _ (Or.inr (Or.inl rfl)) h hhM, (mem_sympHarm.1 hh.1).2, map_zero]
    have hyE : sympE p y = 0 := by
      rw [hy, ← hcomm _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) h hhM,
        LinearMap.mem_ker.1 hh.2, map_zero]
    obtain ⟨f, hf, hsum⟩ := exists_finsupp_mem_inf_of_eigen (bidegOp p)
      (fun x : ℕ × ℕ => sympHowePiece p x.1 x.2 a' b') _ (sympHowe_eigen_inj a' b')
      (sympHowePiece_le_eigen a' b') (U := (bidegOp p).eigenspace ((a : ℂ) + Complex.I * b))
      (fun x hx => by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢; rw [hx, map_smul, hx])
      (hφ h hhM) (Module.End.mem_eigenspace_iff.2 hyB)
    -- a nonzero part has bidegree `(a, b)`
    have hpart : ∀ i, f i ≠ 0 → (((a' : ℤ) - i.2 + i.1 : ℤ) : ℂ) +
        Complex.I * (((b' : ℤ) + i.2 + i.1 : ℤ) : ℂ) = (a : ℂ) + Complex.I * b := by
      intro i hi
      have e1 := Module.End.mem_eigenspace_iff.1 (sympHowePiece_le_eigen a' b' i (hf i).1)
      have e2 := Module.End.mem_eigenspace_iff.1 (hf i).2
      rw [e1] at e2
      have := sub_eq_zero.2 e2
      rw [← sub_smul] at this
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hi)
    -- so `y` is one part
    by_cases hall : ∀ i, f i = 0
    · rw [hy, ← hsum, Finsupp.sum, Finset.sum_eq_zero fun i _ => hall i]
    push Not at hall
    obtain ⟨⟨t, s⟩, hi⟩ := hall
    have hyi : y = f (t, s) := by
      rw [hy, ← hsum, Finsupp.sum, Finset.sum_eq_single (t, s)]
      · intro j _ hj
        by_contra hj0
        exact hj (sympHowe_eigen_inj a' b' ((hpart j hj0).trans (hpart _ hi).symm))
      · intro hts; exact absurd (Finsupp.notMem_support_iff.1 hts) hi
    obtain ⟨hab, -⟩ := bideg_inj (hpart _ hi)
    obtain ⟨⟨_, ⟨h', hh', rfl⟩, he⟩, -⟩ := hf (t, s)
    have hb'a' : b' ≤ a' := by
      by_contra hc
      have := hh'
      rw [show sympHarmS p a' b' = ⊥ from
        sympHarm_inf_ker_sympE (by exact_mod_cast (show a' < b' by omega))] at this
      rw [(Submodule.mem_bot ℂ).1 this, map_zero, map_zero] at he; exact hi he.symm
    rw [← he] at hyi
    have hX : (sympEDagger p ^ s) h' ∈ sympHarm p ((a' : ℤ) - s) ((b' : ℤ) + s) :=
      (sympString p).X_pow_mem hh'.1 s
    rcases le_or_gt s (a' - b') with hs | hs
    swap
    · rw [hyi, sympEDagger_pow_eq_zero_of_mem_sympHarmS hb'a' hh' hs, map_zero]
    rcases t with _ | m
    · rw [pow_zero, one_apply_eq_self] at hyi
      rcases s with _ | m
      · simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, sub_zero, add_zero] at hyi hab
        have hb := (bideg_inj (hpart _ hi)).2
        simp only [Nat.cast_zero, add_zero] at hb
        exact absurd (Prod.ext (by omega) (by omega)) hne
      · rw [hyi, sympE_sympEDagger_pow hh'.1 m, LinearMap.mem_ker.1 hh'.2, map_zero,
          add_zero] at hyE
        have hc : ((m : ℂ) + 1) * ((a' : ℂ) - b' - m) ≠ 0 := by
          refine mul_ne_zero (Nat.cast_add_one_ne_zero _) ?_
          have : ((a' : ℤ) - b' - m) ≠ 0 := by omega
          exact_mod_cast this
        rw [hyi, pow_succ', mul_apply_eq_comp, (smul_eq_zero.1 hyE).resolve_left hc, map_zero]
    · rw [hyi, hzLapOp_hzNormSqOp_pow_succ hX] at hyL
      have hc : ((m : ℂ) + 1) * (((a' : ℤ) - s : ℤ) + ((b' : ℤ) + s : ℤ) +
          ((p + p : ℕ) : ℂ) + m) ≠ 0 := by
        refine mul_ne_zero (Nat.cast_add_one_ne_zero _) ?_
        have : (((a' : ℤ) - s) + ((b' : ℤ) + s) + ((p + p : ℕ) : ℤ) + m) ≠ 0 := by omega
        exact_mod_cast this
      rw [hyi, pow_succ', mul_apply_eq_comp, (smul_eq_zero.1 hyL).resolve_left hc, map_zero]
  -- hence `φ` kills `M_{a,b}`
  have hE : ∀ h ∈ sympHarmS p a b, ∀ s, φ ((sympEDagger p ^ s) h) = 0 := by
    intro h hh s
    induction s with
    | zero => simpa using hS h hh
    | succ s ih =>
      rw [pow_succ', mul_apply_eq_comp, hcomm _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl rfl)))))) _ (by simpa using mem_sympHoweM 0 s hh), ih, map_zero]
  intro x hx
  refine Submodule.iSup_induction _ (motive := fun x => φ x = 0) hx ?_ (map_zero φ)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  rintro ⟨t, s⟩ _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
  induction t with
  | zero => simpa using hE h hh s
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, hcomm _ (Or.inl rfl) _ (mem_sympHoweM t s hh), ih, map_zero]

/-! ### The highest weight in Theorem 3 -/

/-- **[BDeSELS14b, Theorem 3 and p. 20], the highest weight as printed, refuted**: the paper
gives `H^S_{a,b}` the highest weight `(a, b)_s = (a + b, 0, …, 0)_s`, against Theorem 1's
`(a, b, 0, …, 0)` (`sympHarmS_isPolySpIrreducible`). For `p = 2`, `a = b = 1`: `dim H^S_{1,1} = 5`
while Weyl's product at `(2, 0)` is `10`, so (given the cited highest weight theory) `H^S_{1,1}`
contains no highest weight vector of weight `(2, 0)`. -/
theorem sympHarmS_highestWeight_printed :
    finrank ℂ (sympHarmS 2 1 1) = 5 ∧ spWeylDim 2 (spTwoRowWeight 2 2 0) = 10 ∧
      (PolySpHighestWeightTheory 2 →
        ¬ ∃ v ∈ sympHarmS 2 1 1, IsPolySpHighestWeight 2 v (spTwoRowWeight 2 2 0)) := by
  have hd : (finrank ℂ (sympHarmS 2 1 1) : ℚ) = 5 := by
    have := finrank_sympHarmS_eq 0 1 1 le_rfl
    rw [spWeylDim_spTwoRowWeight] at this
    norm_num [Nat.factorial] at this
    exact this
  have hw : spWeylDim 2 (spTwoRowWeight 2 2 0) = 10 := by
    rw [spWeylDim_spTwoRowWeight 0 2 0]
    norm_num [Nat.factorial]
  have hd' : finrank ℂ (sympHarmS 2 1 1) = 5 := by exact_mod_cast hd
  refine ⟨hd', hw, fun hT ⟨v, hv, hhw⟩ => ?_⟩
  obtain ⟨-, hfin⟩ := hT v _ hhw
  have : FiniteDimensional ℂ (sympHarmS 2 1 1) := Submodule.finiteDimensional_of_le inf_le_left
  have hle := Submodule.finrank_mono (polySpSpan_le (sympHarmS_isPolySpInvariant 1 1) hv)
  rw [hd'] at hle
  have : (finrank ℂ (polySpSpan 2 v) : ℚ) ≤ 5 := by exact_mod_cast hle
  rw [hfin, hw] at this
  norm_num at this

end Thm3

end ClassicalAnalysis
