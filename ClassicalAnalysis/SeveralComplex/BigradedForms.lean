/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.SmoothFamilies

/-!
# `(p, q)`-forms on an open set of `ℂⁿ`: `∂`, `∂̄`, `∂*`, `∂̄*` and their Poincaré lemmata

The fourth step of the `∂̄`-problem. A complex differential form
`ω = ∑_{J, K} ω_{J,K} dz_J ∧ dz̄_K` on an open `U ⊆ ℂⁿ` with coefficients smooth on `U` is the
family `ω : Finset (Fin n) → Finset (Fin n) → smoothOn U` (`BiForm U`), the outer index `J` for
`dz`, the inner `K` for `dz̄`; its bidegree is `(#J, #K)` (`IsBideg`). With the Koszul operators
of `SmoothFamilies.lean` on one index (`dzⱼ ∧`, `dz̄ⱼ ∧` acting as `w_j ∧`, the contractions
`∂_{zⱼ}⌋`, `∂_{z̄ⱼ}⌋` as `w_j*⌋`):

* `biDel U` — `∂ = ∑ ∂_{zⱼ} dzⱼ ∧`, on the outer index;
* `biDbar U` — `∂̄ = ∑ ∂_{z̄ⱼ} dz̄ⱼ ∧`, on the inner index, with the sign `(−1)^{#J}` of moving
  `dz̄ⱼ` past `dz_J`;
* `biDelStar U` — `∂* = ∑ ∂_{z̄ⱼ}(−2∂_{zⱼ}⌋)`; `biDbarStar U` — `∂̄* = ∑ ∂_{zⱼ}(−2∂_{z̄ⱼ}⌋)`,
  the operators of [BDeSLS13, p. 10].

On a `U` where the `∂̄`-problem is solvable (`DbarSolvable`: open polydiscs and `ℂⁿ`) and `Δ` is
onto (`LapSurj`):

* `exists_biDbar_eq` — a `∂̄`-closed `(p, q + 1)`-form is `∂̄ψ`, `ψ` a `(p, q)`-form
  [BDeSLS13, Theorem 5, p. 10]; `exists_biDel_eq` — the same for `∂` [Theorem 4'];
* `exists_biDbar_eq_biDbarStar_eq_zero`, `exists_biDel_eq_biDelStar_eq_zero` — moreover
  `∂̄*ψ = 0`, resp. `∂*ψ = 0` [Theorems 5 (p. 11), 5'];
* `exists_biDbarStar_eq_biDbar_eq_zero`, `exists_biDelStar_eq_biDel_eq_zero` — a `∂̄*`-closed
  `(p, q)`-form, `q < n`, is `∂̄*ψ` with `∂̄ψ = 0`, `ψ` a `(p, q + 1)`-form, and the same for `∂*`
  [Theorems 6, 6'].

The coefficientwise reduction: `∂̄`, `∂̄*` act on each `J`-slice, `∂`, `∂*` on each `K`-slice,
where the theorems of `SmoothFamilies.lean` apply.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TopologicalSpace

namespace ClassicalAnalysis.SeveralComplex

variable {n : ℕ}

/-- **The `(p, q)`-forms on `U`**, all bidegrees: `ω J K` is the coefficient of `dz_J ∧ dz̄_K`. -/
abbrev BiForm (U : Opens (Fin n → ℂ)) := Finset (Fin n) → SmoothFam U

/-- `ω` has bidegree `(p, q)`. -/
def IsBideg {U : Opens (Fin n → ℂ)} (p q : ℕ) (ω : BiForm U) : Prop :=
  ∀ J K, (J.card ≠ p ∨ K.card ≠ q) → ω J K = 0

/-- An operator on the outer index `J`. -/
def outerL {U : Opens (Fin n → ℂ)} (T : Module.End ℂ (SmoothFam U)) : Module.End ℂ (BiForm U) where
  toFun ω J K := T (fun J' => ω J' K) J
  map_add' _ _ := funext fun J => funext fun K => by
    simp only [Pi.add_apply]; exact congrFun (map_add T _ _) J
  map_smul' _ _ := funext fun J => funext fun K => by
    simp only [Pi.smul_apply, RingHom.id_apply]; exact congrFun (map_smul T _ _) J

private theorem outerL_apply {U : Opens (Fin n → ℂ)} (T : Module.End ℂ (SmoothFam U)) (ω : BiForm U)
    (J K : Finset (Fin n)) : outerL T ω J K = T (fun J' => ω J' K) J := rfl

/-- The sign `(−1)^{#J}`. -/
def biPar (U : Opens (Fin n → ℂ)) : Module.End ℂ (BiForm U) where
  toFun ω J := ((-1 : ℂ) ^ J.card) • ω J
  map_add' _ _ := funext fun _ => smul_add _ _ _
  map_smul' c ω := funext fun J => by
    simp only [Pi.smul_apply, RingHom.id_apply]; exact smul_comm _ _ _

/-- **`∂ = ∑ ∂_{zⱼ} dzⱼ ∧`**. -/
def biDel (U : Opens (Fin n → ℂ)) : Module.End ℂ (BiForm U) := outerL (xDel U)

/-- **`∂̄ = ∑ ∂_{z̄ⱼ} dz̄ⱼ ∧`**. -/
def biDbar (U : Opens (Fin n → ℂ)) : Module.End ℂ (BiForm U) := biPar U * famL (xDbar U)

/-- **`∂* = ∑ ∂_{z̄ⱼ}(−2∂_{zⱼ}⌋)`**. -/
def biDelStar (U : Opens (Fin n → ℂ)) : Module.End ℂ (BiForm U) := outerL ((-2 : ℂ) • yDbar U)

/-- **`∂̄* = ∑ ∂_{zⱼ}(−2∂_{z̄ⱼ}⌋)`**. -/
def biDbarStar (U : Opens (Fin n → ℂ)) : Module.End ℂ (BiForm U) :=
  biPar U * famL ((-2 : ℂ) • yDel U)

private theorem neg_one_pow_mul_self (k : ℕ) : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]; norm_num

private theorem biPar_famL_apply {U : Opens (Fin n → ℂ)} (T : Module.End ℂ (SmoothFam U))
    (ω : BiForm U) (J : Finset (Fin n)) :
    (biPar U * famL T : Module.End ℂ (BiForm U)) ω J = ((-1 : ℂ) ^ J.card) • T (ω J) := rfl

private theorem eq_zero_of_biPar {U : Opens (Fin n → ℂ)} {T : Module.End ℂ (SmoothFam U)}
    {ω : BiForm U} (h : (biPar U * famL T : Module.End ℂ (BiForm U)) ω = 0) (J : Finset (Fin n)) :
    T (ω J) = 0 := by
  have := congrFun h J
  rw [biPar_famL_apply, Pi.zero_apply] at this
  exact (smul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))

private theorem isDeg_slice {U : Opens (Fin n → ℂ)} {p q : ℕ} {ω : BiForm U} (h : IsBideg p q ω)
    (J : Finset (Fin n)) : IsDeg q (ω J) := fun K hK => h J K (Or.inr hK)

private theorem isDeg_outer_slice {U : Opens (Fin n → ℂ)} {p q : ℕ} {ω : BiForm U}
    (h : IsBideg p q ω) (K : Finset (Fin n)) : IsDeg p (fun J => ω J K) := fun J hJ =>
  h J K (Or.inl hJ)

private theorem slice_eq_zero {U : Opens (Fin n → ℂ)} {p q : ℕ} {ω : BiForm U} (h : IsBideg p q ω)
    {J : Finset (Fin n)} (hJ : J.card ≠ p) : ω J = 0 := funext fun K => h J K (Or.inl hJ)

/-- The inner-index construction: from solutions on the `J`-slices with `#J = p`. -/
private theorem exists_inner {U : Opens (Fin n → ℂ)} {p q q' : ℕ} {φ : BiForm U}
    (hφ : IsBideg p q φ) (A B : Module.End ℂ (SmoothFam U)) (c : ℂ) (hc : c ≠ 0)
    (hslice : ∀ J, ∃ ψ, IsDeg q' ψ ∧ A ψ = c • φ J ∧ B ψ = 0) :
    ∃ ψ : BiForm U, IsBideg p q' ψ ∧ (biPar U * famL A : Module.End ℂ (BiForm U)) ψ = φ ∧
      (biPar U * famL B : Module.End ℂ (BiForm U)) ψ = 0 := by
  classical
  choose ψ₀ hψ₀ using hslice
  refine ⟨fun J => if J.card = p then (c⁻¹ * (-1 : ℂ) ^ p) • ψ₀ J else 0, ?_, ?_, ?_⟩
  · intro J K hJK
    dsimp only
    split_ifs with hJ
    · rw [Pi.smul_apply, (hψ₀ J).1 K (hJK.resolve_left (not_not.2 hJ)), smul_zero]
    · rfl
  · funext J
    rw [biPar_famL_apply]
    split_ifs with hJ
    · rw [map_smul, (hψ₀ J).2.1, smul_smul, smul_smul, hJ]
      have e := neg_one_pow_mul_self p
      rw [show (-1 : ℂ) ^ p * (c⁻¹ * (-1) ^ p) * c = 1 by
        field_simp; linear_combination e, one_smul]
    · rw [map_zero, smul_zero, slice_eq_zero hφ hJ]
  · funext J
    rw [biPar_famL_apply]
    split_ifs
    · rw [map_smul, (hψ₀ J).2.2, smul_zero, smul_zero]; rfl
    · rw [map_zero, smul_zero]; rfl

/-- The outer-index construction: from solutions on the `K`-slices with `#K = q`. -/
private theorem exists_outer {U : Opens (Fin n → ℂ)} {p q p' : ℕ} {φ : BiForm U}
    (hφ : IsBideg p q φ) (A B : Module.End ℂ (SmoothFam U)) (c : ℂ) (hc : c ≠ 0)
    (hslice : ∀ K, ∃ ψ, IsDeg p' ψ ∧ A ψ = c • (fun J => φ J K) ∧ B ψ = 0) :
    ∃ ψ : BiForm U, IsBideg p' q ψ ∧ outerL A ψ = φ ∧ outerL B ψ = 0 := by
  classical
  choose ψ₀ hψ₀ using hslice
  refine ⟨fun J K => if K.card = q then c⁻¹ • ψ₀ K J else 0, ?_, ?_, ?_⟩
  · intro J K hJK
    dsimp only
    split_ifs with hK
    · rw [(hψ₀ K).1 J (hJK.resolve_right (not_not.2 hK)), smul_zero]
    · rfl
  · funext J K
    rw [outerL_apply]
    by_cases hK : K.card = q
    · simp only [hK, ite_true]
      rw [show (fun J' => c⁻¹ • ψ₀ K J') = c⁻¹ • ψ₀ K from rfl, map_smul, (hψ₀ K).2.1, smul_smul,
        inv_mul_cancel₀ hc, one_smul]
    · simp only [hK, ite_false]
      rw [show (fun _ : Finset (Fin n) => (0 : SmoothOn U)) = 0 from rfl, map_zero]
      exact (hφ J K (Or.inr hK)).symm
  · funext J K
    rw [outerL_apply]
    by_cases hK : K.card = q
    · simp only [hK, ite_true]
      rw [show (fun J' => c⁻¹ • ψ₀ K J') = c⁻¹ • ψ₀ K from rfl, map_smul, (hψ₀ K).2.2, smul_zero]
      rfl
    · simp only [hK, ite_false]
      rw [show (fun _ : Finset (Fin n) => (0 : SmoothOn U)) = 0 from rfl, map_zero]
      rfl

private theorem outerL_eq_zero {U : Opens (Fin n → ℂ)} {T : Module.End ℂ (SmoothFam U)}
    {ω : BiForm U} (h : outerL T ω = 0) (K : Finset (Fin n)) : T (fun J => ω J K) = 0 :=
  funext fun J => congrFun (congrFun h J) K

/-- **[BDeSLS13, Theorem 5, p. 10]**: a `∂̄`-closed `(p, q + 1)`-form is `∂̄ψ`, `ψ` a
`(p, q)`-form. -/
theorem exists_biDbar_eq {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U) {p q : ℕ} {φ : BiForm U}
    (hφ : IsBideg p (q + 1) φ) (hcl : biDbar U φ = 0) :
    ∃ ψ, IsBideg p q ψ ∧ biDbar U ψ = φ := by
  obtain ⟨ψ, h1, h2, -⟩ := exists_inner hφ (xDbar U) 0 1 one_ne_zero fun J => by
    obtain ⟨α, hα, hα'⟩ := exists_xDbar_eq hU (isDeg_slice hφ J) (eq_zero_of_biPar hcl J)
    exact ⟨α, hα, by rw [hα', one_smul], LinearMap.zero_apply _⟩
  exact ⟨ψ, h1, h2⟩

/-- **[BDeSLS13, Theorem 5, p. 11]**: moreover `∂̄*ψ = 0`. -/
theorem exists_biDbar_eq_biDbarStar_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {p q : ℕ} {φ : BiForm U} (hφ : IsBideg p (q + 1) φ)
    (hcl : biDbar U φ = 0) : ∃ ψ, IsBideg p q ψ ∧ biDbar U ψ = φ ∧ biDbarStar U ψ = 0 :=
  exists_inner hφ (xDbar U) ((-2 : ℂ) • yDel U) 1 one_ne_zero fun J => by
    obtain ⟨α, hα, hα', hα''⟩ := exists_xDbar_eq_yDel_eq_zero hU hL (isDeg_slice hφ J)
      (eq_zero_of_biPar hcl J)
    exact ⟨α, hα, by rw [hα', one_smul], by rw [LinearMap.smul_apply, hα'', smul_zero]⟩

/-- **[BDeSLS13, Theorem 4']**: a `∂`-closed `(p + 1, q)`-form is `∂ψ`, `ψ` a `(p, q)`-form. -/
theorem exists_biDel_eq {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U) {p q : ℕ} {φ : BiForm U}
    (hφ : IsBideg (p + 1) q φ) (hcl : biDel U φ = 0) :
    ∃ ψ, IsBideg p q ψ ∧ biDel U ψ = φ := by
  obtain ⟨ψ, h1, h2, -⟩ := exists_outer hφ (xDel U) 0 1 one_ne_zero fun K => by
    obtain ⟨α, hα, hα'⟩ := exists_xDel_eq hU (isDeg_outer_slice hφ K) (outerL_eq_zero hcl K)
    exact ⟨α, hα, by rw [hα', one_smul], LinearMap.zero_apply _⟩
  exact ⟨ψ, h1, h2⟩

/-- **[BDeSLS13, Theorem 5']**: a `∂`-closed `(p + 1, q)`-form is `∂ψ` with `∂*ψ = 0`. -/
theorem exists_biDel_eq_biDelStar_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {p q : ℕ} {φ : BiForm U} (hφ : IsBideg (p + 1) q φ)
    (hcl : biDel U φ = 0) : ∃ ψ, IsBideg p q ψ ∧ biDel U ψ = φ ∧ biDelStar U ψ = 0 :=
  exists_outer hφ (xDel U) ((-2 : ℂ) • yDbar U) 1 one_ne_zero fun K => by
    obtain ⟨α, hα, hα', hα''⟩ := exists_xDel_eq_yDbar_eq_zero hU hL (isDeg_outer_slice hφ K)
      (outerL_eq_zero hcl K)
    exact ⟨α, hα, by rw [hα', one_smul], by rw [LinearMap.smul_apply, hα'', smul_zero]⟩

/-- **[BDeSLS13, Theorem 6]**, `q − 1` read as `q`: a `∂̄*`-closed `(p, q)`-form, `q < n`, is
`∂̄*ψ` with `∂̄ψ = 0`, `ψ` a `(p, q + 1)`-form. -/
theorem exists_biDbarStar_eq_biDbar_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {p q : ℕ} (hq : q + 1 ≤ n) {φ : BiForm U} (hφ : IsBideg p q φ)
    (hcl : biDbarStar U φ = 0) :
    ∃ ψ, IsBideg p (q + 1) ψ ∧ biDbarStar U ψ = φ ∧ biDbar U ψ = 0 :=
  exists_inner hφ ((-2 : ℂ) • yDel U) (xDbar U) (-2) (by norm_num) fun J => by
    have hJ : yDel U (φ J) = 0 := by
      have := eq_zero_of_biPar hcl J
      rw [LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    obtain ⟨α, hα, hα', hα''⟩ := exists_yDel_eq_xDbar_eq_zero hU hL hq (isDeg_slice hφ J) hJ
    exact ⟨α, hα, by rw [LinearMap.smul_apply, hα'], hα''⟩

/-- **[BDeSLS13, Theorem 6']**, `p − 1` read as `p`: a `∂*`-closed `(p, q)`-form, `p < n`, is
`∂*ψ` with `∂ψ = 0`, `ψ` a `(p + 1, q)`-form. -/
theorem exists_biDelStar_eq_biDel_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {p q : ℕ} (hp : p + 1 ≤ n) {φ : BiForm U} (hφ : IsBideg p q φ)
    (hcl : biDelStar U φ = 0) :
    ∃ ψ, IsBideg (p + 1) q ψ ∧ biDelStar U ψ = φ ∧ biDel U ψ = 0 :=
  exists_outer hφ ((-2 : ℂ) • yDbar U) (xDel U) (-2) (by norm_num) fun K => by
    have hK : yDbar U (fun J => φ J K) = 0 := by
      have := outerL_eq_zero hcl K
      rw [LinearMap.smul_apply] at this
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    obtain ⟨α, hα, hα', hα''⟩ := exists_yDbar_eq_xDel_eq_zero hU hL hp (isDeg_outer_slice hφ K) hK
    exact ⟨α, hα, by rw [LinearMap.smul_apply, hα'], hα''⟩

end ClassicalAnalysis.SeveralComplex
