/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.WittIdempotent

/-!
# The Lie algebras `ũ(n)` and `s̃u(n)` in the bivectors

For anticommuting square roots `Gₐ` of `−1` (`CliffordGens`, `m = n + n`) with the Witt basis
`𝔣ⱼ`, `𝔣ⱼ†` and the primitive idempotent `I` [BDeSS08b, §2.4]:

* the real bivectors are the real span of the `Gₐ ∧ G_b` (`realBivectors`); the Lie algebra of the
  group `Ũ(n) = {s ∈ Spin(2n) : sI = e^{−iθ} I}` is read as its tangent condition at `1`, the real
  bivectors `σ` with `σI ∈ iℝ I` (`unitaryLie`), and that of `SŨ(n)` as those with `σI = 0`
  (`specialUnitaryLie`);
* **[BDeSS08b, Lemma 6]**: when `I ≠ 0`, `ũ(n)` is the real span of `i𝔣ⱼ ∧ 𝔣ⱼ†`,
  `𝔣ⱼ𝔣ₖ† − 𝔣ₖ𝔣ⱼ†`, `i(𝔣ⱼ𝔣ₖ† + 𝔣ₖ𝔣ⱼ†)` (`j ≠ k`) (`unitaryLie_eq_span`);
* **[BDeSS08b, Corollary 1]**: `s̃u(n)` is the real span of `i𝔣ⱼ ∧ 𝔣ⱼ† − i𝔣ₗ ∧ 𝔣ₗ†` (`j ≠ l`, `l`
  fixed) and the same `𝔣ⱼ𝔣ₖ† − 𝔣ₖ𝔣ⱼ†`, `i(𝔣ⱼ𝔣ₖ† + 𝔣ₖ𝔣ⱼ†)` (`specialUnitaryLie_eq_span`).

The proof: every `Gₐ ∧ G_b` is a combination of the generators and of `𝔣ⱼ𝔣ₖ + 𝔣ⱼ†𝔣ₖ†`,
`i(𝔣ⱼ𝔣ₖ − 𝔣ⱼ†𝔣ₖ†)` (`wedgeProd_G_mem_sup`); the generators send `I` into `iℝ I`, and a real
combination `τ` of the latter with `τI ∈ ℂ I` vanishes, as `𝔣_b𝔣ₐ𝔣ⱼ†𝔣ₖ†I = (δₐⱼδ_bₖ − δₐₖδ_bⱼ)I`
(`eq_zero_of_mul_hermIdem`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace CliffordGens

variable {R : Type*} [Ring R] [Algebra ℂ R]

variable {n : ℕ} (S : CliffordGens R (n + n))

local notation "e" => S.G
local notation "c" j => Fin.castAdd n j
local notation "d" j => Fin.natAdd n j

/-! ## The generators -/

/-- The generator `i𝔣ⱼ ∧ 𝔣ⱼ†` of `ũ(n)`, (2.3). -/
def uGenDiag (j : Fin n) : R := Complex.I • wedgeProd (S.witt j) (S.wittDagger j)

/-- The generator `𝔣ⱼ𝔣ₖ† − 𝔣ₖ𝔣ⱼ†` of `ũ(n)`, (2.4). -/
def uGenSkew (j k : Fin n) : R := S.witt j * S.wittDagger k - S.witt k * S.wittDagger j

/-- The generator `i(𝔣ⱼ𝔣ₖ† + 𝔣ₖ𝔣ⱼ†)` of `ũ(n)`, (2.5). -/
def uGenSym (j k : Fin n) : R :=
  Complex.I • (S.witt j * S.wittDagger k + S.witt k * S.wittDagger j)

/-- The complement `𝔣ⱼ𝔣ₖ + 𝔣ⱼ†𝔣ₖ†` (`j ≠ k`) of `ũ(n)` in the bivectors. -/
private def uCoSum (j k : Fin n) : R := S.witt j * S.witt k + S.wittDagger j * S.wittDagger k

/-- The complement `i(𝔣ⱼ𝔣ₖ − 𝔣ⱼ†𝔣ₖ†)` (`j ≠ k`) of `ũ(n)` in the bivectors. -/
private def uCoDiff (j k : Fin n) : R :=
  Complex.I • (S.witt j * S.witt k - S.wittDagger j * S.wittDagger k)

/-- The two complements together. -/
private def uCo : (Fin n × Fin n) ⊕ (Fin n × Fin n) → R :=
  Sum.elim (fun p => S.uCoSum p.1 p.2) (fun p => S.uCoDiff p.1 p.2)

/-- The generators (2.3)–(2.5) of `ũ(n)`, as printed with `j ≠ k`. -/
def unitaryLieGens : Set R :=
  Set.range S.uGenDiag ∪ {x | ∃ j k, j ≠ k ∧ x = S.uGenSkew j k} ∪
    {x | ∃ j k, j ≠ k ∧ x = S.uGenSym j k}

/-- The generators of `s̃u(n)` of Corollary 1, the last index `n` of the paper being `l`. -/
def specialUnitaryLieGens (l : Fin n) : Set R :=
  {x | ∃ j, j ≠ l ∧ x = S.uGenDiag j - S.uGenDiag l} ∪ {x | ∃ j k, j ≠ k ∧ x = S.uGenSkew j k} ∪
    {x | ∃ j k, j ≠ k ∧ x = S.uGenSym j k}

/-! ## The bivectors and the Lie algebras -/

/-- The real bivectors: the real span of the `Gₐ ∧ G_b`. -/
def realBivectors : Submodule ℝ R :=
  Submodule.span ℝ (Set.range fun p : Fin (n + n) × Fin (n + n) => wedgeProd (e p.1) (e p.2))

/-- **`ũ(n)`**: the real bivectors `σ` with `σI ∈ iℝ I`, the tangent condition at `1` to
`Ũ(n) = {s : sI = e^{−iθ} I}`. -/
def unitaryLie : Submodule ℝ R where
  carrier := {σ | σ ∈ S.realBivectors ∧ ∃ t : ℝ, σ * S.hermIdem = ((t : ℂ) * Complex.I) • S.hermIdem}
  add_mem' := by
    rintro a b ⟨ha, s, hs⟩ ⟨hb, t, ht⟩
    refine ⟨add_mem ha hb, s + t, ?_⟩
    rw [add_mul, hs, ht, ← add_smul]
    push_cast
    ring_nf
  zero_mem' := ⟨zero_mem _, 0, by simp⟩
  smul_mem' := by
    rintro r a ⟨ha, s, hs⟩
    refine ⟨Submodule.smul_mem _ r ha, r * s, ?_⟩
    rw [smul_mul_assoc, hs, ← Complex.coe_smul, smul_smul]
    simp only [Complex.ofReal_mul]
    ring_nf

/-- **`s̃u(n)`**: the real bivectors `σ` with `σI = 0`. -/
def specialUnitaryLie : Submodule ℝ R where
  carrier := {σ | σ ∈ S.realBivectors ∧ σ * S.hermIdem = 0}
  add_mem' := by
    rintro a b ⟨ha, hs⟩ ⟨hb, ht⟩
    exact ⟨add_mem ha hb, by rw [add_mul, hs, ht, add_zero]⟩
  zero_mem' := ⟨zero_mem _, zero_mul _⟩
  smul_mem' := by
    rintro r a ⟨ha, hs⟩
    exact ⟨Submodule.smul_mem _ r ha, by rw [smul_mul_assoc, hs, smul_zero]⟩

/-! ## The bivectors in the Witt basis -/

private theorem wedge_expand (a b : R) : wedgeProd a b = (1 / 2 : ℂ) • (a * b - b * a) := rfl

private theorem wedgeProd_G_castAdd_castAdd (j k : Fin n) :
    wedgeProd (e (c j)) (e (c k)) = S.uCoSum j k - S.uGenSkew j k := by
  rw [wedge_expand, S.G_castAdd_eq, S.G_castAdd_eq, uCoSum, uGenSkew]
  simp only [mul_sub, sub_mul]
  rw [S.witt_mul_witt k j, S.wittDagger_mul_wittDagger k j, S.wittDagger_mul_witt k j,
    S.wittDagger_mul_witt j k]
  split_ifs with h₁ h₂ h₂ <;> first | module | (exfalso; simp_all)

private theorem wedgeProd_G_natAdd_natAdd (j k : Fin n) :
    wedgeProd (e (d j)) (e (d k)) = -S.uCoSum j k - S.uGenSkew j k := by
  rw [wedge_expand, S.G_natAdd_eq, S.G_natAdd_eq, uCoSum, uGenSkew]
  simp only [smul_mul_smul_comm, mul_add, add_mul, ← smul_sub, smul_smul]
  rw [S.witt_mul_witt k j, S.wittDagger_mul_wittDagger k j, S.wittDagger_mul_witt k j,
    S.wittDagger_mul_witt j k, Complex.I_mul_I]
  split_ifs with h₁ h₂ h₂ <;> first | module | (exfalso; simp_all)

private theorem wedgeProd_G_castAdd_natAdd (j k : Fin n) :
    wedgeProd (e (c j)) (e (d k)) =
      S.uCoDiff j k + S.uGenSym j k - (if j = k then Complex.I else 0) • (1 : R) := by
  rw [wedge_expand, S.G_castAdd_eq, S.G_natAdd_eq, uCoDiff, uGenSym]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul]
  rw [S.witt_mul_witt k j, S.wittDagger_mul_wittDagger k j, S.wittDagger_mul_witt k j,
    S.wittDagger_mul_witt j k]
  split_ifs with h₁ h₂ h₂ <;> first | module | (exfalso; simp_all)

private theorem uGenSym_self_sub (j : Fin n) :
    S.uGenSym j j - Complex.I • (1 : R) = (2 : ℂ) • S.uGenDiag j := by
  rw [uGenSym, uGenDiag, wedge_expand, S.wittDagger_mul_witt j j]
  simp only [ite_true]
  module

private theorem uCoSum_self (j : Fin n) : S.uCoSum j j = 0 := by
  rw [uCoSum, S.witt_mul_self, S.wittDagger_mul_self, add_zero]

private theorem uCoDiff_self (j : Fin n) : S.uCoDiff j j = 0 := by
  rw [uCoDiff, S.witt_mul_self, S.wittDagger_mul_self, sub_zero, smul_zero]

private theorem uGenSkew_self (j : Fin n) : S.uGenSkew j j = 0 := sub_self _

/-! ## The generators are real bivectors -/

private theorem wedge_mem (a b : Fin (n + n)) : wedgeProd (e a) (e b) ∈ S.realBivectors :=
  Submodule.subset_span ⟨(a, b), rfl⟩

private theorem complex_smul_mem {x : R} (t : ℝ) (hx : x ∈ S.realBivectors) :
    ((t : ℂ)) • x ∈ S.realBivectors := by
  rw [Complex.coe_smul]
  exact Submodule.smul_mem _ t hx

private theorem uGenDiag_mem_realBivectors (j : Fin n) : S.uGenDiag j ∈ S.realBivectors := by
  have h : S.uGenDiag j = ((1 / 2 : ℝ) : ℂ) • wedgeProd (e (c j)) (e (d j)) := by
    rw [S.wedgeProd_G_castAdd_natAdd, uCoDiff_self, zero_add, ite_eq_left rfl,
      S.uGenSym_self_sub]
    push_cast
    module
  rw [h]
  exact S.complex_smul_mem _ (S.wedge_mem _ _)

private theorem uGenSkew_mem_realBivectors (j k : Fin n) : S.uGenSkew j k ∈ S.realBivectors := by
  have h : S.uGenSkew j k =
      ((-1 / 2 : ℝ) : ℂ) • (wedgeProd (e (c j)) (e (c k)) + wedgeProd (e (d j)) (e (d k))) := by
    rw [S.wedgeProd_G_castAdd_castAdd, S.wedgeProd_G_natAdd_natAdd]
    push_cast
    module
  rw [h]
  exact S.complex_smul_mem _ (add_mem (S.wedge_mem _ _) (S.wedge_mem _ _))

private theorem uGenSym_mem_realBivectors {j k : Fin n} (hjk : j ≠ k) :
    S.uGenSym j k ∈ S.realBivectors := by
  have hsym : S.uGenSym k j = S.uGenSym j k := by rw [uGenSym, uGenSym, add_comm]
  have hco : S.uCoDiff k j = -S.uCoDiff j k := by
    rw [uCoDiff, uCoDiff, S.witt_mul_witt k j, S.wittDagger_mul_wittDagger k j]
    module
  have h : S.uGenSym j k =
      ((1 / 2 : ℝ) : ℂ) • (wedgeProd (e (c j)) (e (d k)) + wedgeProd (e (c k)) (e (d j))) := by
    rw [S.wedgeProd_G_castAdd_natAdd, S.wedgeProd_G_castAdd_natAdd, ite_eq_right hjk,
      ite_eq_right (Ne.symm hjk), hsym, hco]
    push_cast
    module
  rw [h]
  exact S.complex_smul_mem _ (add_mem (S.wedge_mem _ _) (S.wedge_mem _ _))

private theorem unitaryLieGens_subset_realBivectors : S.unitaryLieGens ⊆ S.realBivectors := by
  rintro x ((⟨j, rfl⟩ | ⟨j, k, -, rfl⟩) | ⟨j, k, hjk, rfl⟩)
  · exact S.uGenDiag_mem_realBivectors j
  · exact S.uGenSkew_mem_realBivectors j k
  · exact S.uGenSym_mem_realBivectors hjk

/-! ## The generators on `I` -/

private theorem uGenDiag_mul_hermIdem (j : Fin n) :
    S.uGenDiag j * S.hermIdem = (((1 / 2 : ℝ) : ℂ) * Complex.I) • S.hermIdem := by
  rw [uGenDiag, wedge_expand, S.wittDagger_mul_witt j j, ite_eq_left rfl]
  simp only [smul_mul_assoc, sub_mul, mul_assoc, one_mul,
    S.witt_mul_wittDagger_mul_hermIdem, ite_true, smul_smul]
  push_cast
  module

private theorem uGenSkew_mul_hermIdem (j k : Fin n) : S.uGenSkew j k * S.hermIdem = 0 := by
  rw [uGenSkew, sub_mul, mul_assoc, mul_assoc, S.witt_mul_wittDagger_mul_hermIdem,
    S.witt_mul_wittDagger_mul_hermIdem]
  by_cases h : j = k
  · subst h; simp
  · simp [h, Ne.symm h]

private theorem uGenSym_mul_hermIdem {j k : Fin n} (hjk : j ≠ k) : S.uGenSym j k * S.hermIdem = 0 := by
  rw [uGenSym, smul_mul_assoc, add_mul, mul_assoc, mul_assoc, S.witt_mul_wittDagger_mul_hermIdem,
    S.witt_mul_wittDagger_mul_hermIdem, ite_eq_right hjk, ite_eq_right (Ne.symm hjk), add_zero, smul_zero]

/-- The real span of the generators sends `I` into `iℝ I`. -/
private theorem exists_mul_hermIdem_of_mem_span {x : R} (hx : x ∈ Submodule.span ℝ S.unitaryLieGens) :
    ∃ t : ℝ, x * S.hermIdem = ((t : ℂ) * Complex.I) • S.hermIdem := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (⟨j, rfl⟩ | ⟨j, k, -, rfl⟩) | ⟨j, k, hjk, rfl⟩
    · exact ⟨1 / 2, S.uGenDiag_mul_hermIdem j⟩
    · exact ⟨0, by rw [S.uGenSkew_mul_hermIdem]; simp⟩
    · exact ⟨0, by rw [S.uGenSym_mul_hermIdem hjk]; simp⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, by rw [add_mul, hs, ht, ← add_smul]; push_cast; ring_nf⟩
  | smul r x _ hx =>
    obtain ⟨s, hs⟩ := hx
    refine ⟨r * s, ?_⟩
    rw [smul_mul_assoc, hs, ← Complex.coe_smul, smul_smul]
    simp only [Complex.ofReal_mul]
    ring_nf

/-! ## The complement meets `ℂ I` only in `0` -/

private theorem witt_mul_witt_mul_wittDagger_mul_wittDagger_mul_hermIdem (a b j k : Fin n) :
    S.witt b * (S.witt a * (S.wittDagger j * (S.wittDagger k * S.hermIdem))) =
      ((if a = j ∧ b = k then 1 else 0) - (if a = k ∧ b = j then 1 else 0) : ℂ) • S.hermIdem := by
  have h1 : S.witt a * (S.wittDagger j * (S.wittDagger k * S.hermIdem)) =
      (if a = j then S.wittDagger k * S.hermIdem else 0) -
        (if a = k then S.wittDagger j * S.hermIdem else 0) := by
    rw [← mul_assoc, show S.witt a * S.wittDagger j = (if a = j then 1 else 0) -
      S.wittDagger j * S.witt a by rw [← S.witt_mul_wittDagger_add a j]; abel, sub_mul,
      mul_assoc, S.witt_mul_wittDagger_mul_hermIdem]
    split_ifs <;> simp
  rw [h1, mul_sub]
  split_ifs <;> simp_all [S.witt_mul_wittDagger_mul_hermIdem]

private theorem witt_mul_witt_mul_witt_mul_witt_mul_hermIdem (a b j k : Fin n) :
    S.witt b * (S.witt a * (S.witt j * (S.witt k * S.hermIdem))) = 0 := by
  rw [S.witt_mul_hermIdem, mul_zero, mul_zero, mul_zero]

private theorem sum_sum_ite_and (f : Fin n → Fin n → ℂ) (a b : Fin n) :
    (∑ x, ∑ y, if a = x ∧ b = y then f x y else 0) = f a b := by
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single b (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

private theorem sum_sum_ite_and' (f : Fin n → Fin n → ℂ) (a b : Fin n) :
    (∑ x, ∑ y, if a = y ∧ b = x then f x y else 0) = f b a := by
  rw [Finset.sum_eq_single b (fun x _ hx => by simp [Ne.symm hx]) (by simp)]
  rw [Finset.sum_eq_single a (fun y _ hy => by simp [Ne.symm hy]) (by simp)]
  simp

private theorem sum_smul_antisymm_eq_zero (f : Fin n → Fin n → ℝ) (hf : ∀ a b, f a b = f b a)
    (x : Fin n → Fin n → R) (hx : ∀ a b, x a b = -x b a) :
    ∑ j, ∑ k, ((f j k : ℝ) : ℂ) • x j k = 0 := by
  set X := ∑ j, ∑ k, ((f j k : ℝ) : ℂ) • x j k
  have h : X = -X := by
    conv_rhs => rw [show X = ∑ j, ∑ k, ((f k j : ℝ) : ℂ) • x k j from Finset.sum_comm]
    simp only [← sum_neg_distrib, ← smul_neg]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [hf, hx]
  have h2 : (2 : ℂ) • X = 0 := by rw [two_smul]; nth_rw 1 [h]; exact neg_add_cancel X
  have := congrArg (fun y => (1 / 2 : ℂ) • y) h2
  simpa [smul_smul] using this

/-- **A real combination `τ` of `𝔣ⱼ𝔣ₖ + 𝔣ⱼ†𝔣ₖ†` and `i(𝔣ⱼ𝔣ₖ − 𝔣ⱼ†𝔣ₖ†)` with `τI ∈ ℂ I` is `0`**,
when `I ≠ 0`. -/
private theorem eq_zero_of_mul_hermIdem (hI : S.hermIdem ≠ 0)
    (r : (Fin n × Fin n) ⊕ (Fin n × Fin n) → ℝ) {w : ℂ}
    (h : (∑ p, r p • S.uCo p) * S.hermIdem = w • S.hermIdem) : ∑ p, r p • S.uCo p = 0 := by
  set α : Fin n → Fin n → ℝ := fun j k => r (Sum.inl (j, k))
  set β : Fin n → Fin n → ℝ := fun j k => r (Sum.inr (j, k))
  have hτ : ∑ p, r p • S.uCo p =
      ∑ j, ∑ k, ((α j k : ℝ) : ℂ) • S.uCoSum j k + ∑ j, ∑ k, ((β j k : ℝ) : ℂ) • S.uCoDiff j k := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [uCo, Sum.elim_inl, Sum.elim_inr, α, β, Complex.coe_smul]
  -- apply `𝔣_b 𝔣ₐ` to `τ I`
  have key : ∀ a b, ((α a b : ℂ) - Complex.I * β a b - (α b a - Complex.I * β b a)) • S.hermIdem
      = 0 := by
    intro a b
    have h' : S.witt b * (S.witt a * ((∑ p, r p • S.uCo p) * S.hermIdem)) = 0 := by
      rw [h, mul_smul_comm, S.witt_mul_hermIdem, smul_zero, mul_zero]
    rw [hτ] at h'
    rw [← h']
    simp only [add_mul, sum_mul, mul_add, mul_sum, smul_mul_assoc, mul_smul_comm, uCoSum, uCoDiff,
      sub_mul, mul_sub, mul_assoc, S.witt_mul_witt_mul_wittDagger_mul_wittDagger_mul_hermIdem,
      S.witt_mul_witt_mul_witt_mul_witt_mul_hermIdem, zero_add, zero_sub, smul_neg,
      smul_smul, ← sum_smul]
    simp only [← neg_smul, ← Finset.sum_smul, ← add_smul]
    congr 1
    simp only [mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_neg_distrib,
      sum_sum_ite_and, sum_sum_ite_and']
    ring
  have hsym : ∀ a b, α a b = α b a ∧ β a b = β b a := by
    intro a b
    have h0 := key a b
    rw [smul_eq_zero] at h0
    rcases h0 with h0 | h0
    · have hre := congrArg Complex.re h0
      have him := congrArg Complex.im h0
      simp at hre him
      constructor <;> linarith
    · exact absurd h0 hI
  rw [hτ, sum_smul_antisymm_eq_zero α (fun a b => (hsym a b).1) _ ?_,
    sum_smul_antisymm_eq_zero β (fun a b => (hsym a b).2) _ ?_, add_zero]
  · intro a b
    rw [uCoDiff, uCoDiff, S.witt_mul_witt a b, S.wittDagger_mul_wittDagger a b]
    module
  · intro a b
    rw [uCoSum, uCoSum, S.witt_mul_witt a b, S.wittDagger_mul_wittDagger a b]
    module

/-! ## Lemma 6 and Corollary 1 -/

private theorem uCo_mem (p : (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    S.uCo p ∈ Submodule.span ℝ (Set.range S.uCo) := Submodule.subset_span ⟨p, rfl⟩

private theorem neg_mem' {K : Submodule ℝ R} {x : R} (hx : x ∈ K) : -x ∈ K := K.neg_mem hx

/-- Every `Gₐ ∧ G_b` is a generator combination plus a complement. -/
private theorem wedgeProd_G_mem_sup (a b : Fin (n + n)) :
    wedgeProd (e a) (e b) ∈
      Submodule.span ℝ S.unitaryLieGens ⊔ Submodule.span ℝ (Set.range S.uCo) := by
  have hskew : ∀ j k, S.uGenSkew j k ∈ Submodule.span ℝ S.unitaryLieGens := by
    intro j k
    by_cases h : j = k
    · subst h; rw [uGenSkew_self]; exact zero_mem _
    · exact Submodule.subset_span (Or.inl (Or.inr ⟨j, k, h, rfl⟩))
  have hcd : ∀ j k, wedgeProd (e (c j)) (e (d k)) ∈
      Submodule.span ℝ S.unitaryLieGens ⊔ Submodule.span ℝ (Set.range S.uCo) := by
    intro j k
    rw [S.wedgeProd_G_castAdd_natAdd]
    by_cases h : j = k
    · subst h
      rw [ite_eq_left rfl, add_sub_assoc, S.uGenSym_self_sub, uCoDiff_self, zero_add,
        show (2 : ℂ) • S.uGenDiag j = ((2 : ℝ) : ℂ) • S.uGenDiag j by norm_num,
        Complex.coe_smul]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _
        (Submodule.subset_span (Or.inl (Or.inl ⟨j, rfl⟩))))
    · rw [ite_eq_right h, zero_smul, sub_zero, add_comm]
      exact Submodule.add_mem_sup (Submodule.subset_span (Or.inr ⟨j, k, h, rfl⟩))
        (S.uCo_mem (Sum.inr (j, k)))
  induction a using Fin.addCases with
  | left j =>
    induction b using Fin.addCases with
    | left k =>
      rw [S.wedgeProd_G_castAdd_castAdd, sub_eq_add_neg, add_comm]
      exact Submodule.add_mem_sup (neg_mem' (hskew j k)) (S.uCo_mem (Sum.inl (j, k)))
    | right k => exact hcd j k
  | right j =>
    induction b using Fin.addCases with
    | left k =>
      rw [wedgeProd_comm]
      exact neg_mem' (hcd k j)
    | right k =>
      rw [S.wedgeProd_G_natAdd_natAdd, sub_eq_add_neg, add_comm]
      exact Submodule.add_mem_sup (neg_mem' (hskew j k))
        (neg_mem' (S.uCo_mem (Sum.inl (j, k))))

private theorem realBivectors_le_sup :
    S.realBivectors ≤
      Submodule.span ℝ S.unitaryLieGens ⊔ Submodule.span ℝ (Set.range S.uCo) := by
  rw [realBivectors, Submodule.span_le]
  rintro _ ⟨⟨a, b⟩, rfl⟩
  exact S.wedgeProd_G_mem_sup a b

/-- A real bivector with `σI ∈ ℂ I` lies in the span of the generators (2.3)–(2.5). -/
private theorem mem_span_of_mul_hermIdem (hI : S.hermIdem ≠ 0) {σ : R} (hσ : σ ∈ S.realBivectors)
    {w : ℂ} (h : σ * S.hermIdem = w • S.hermIdem) : σ ∈ Submodule.span ℝ S.unitaryLieGens := by
  obtain ⟨g, hg, τ, hτ, rfl⟩ := Submodule.mem_sup.1 (S.realBivectors_le_sup hσ)
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hτ
  obtain ⟨t, ht⟩ := S.exists_mul_hermIdem_of_mem_span hg
  rw [S.eq_zero_of_mul_hermIdem hI r (w := w - (t : ℂ) * Complex.I), add_zero]
  · exact hg
  · rw [sub_smul, ← ht, ← h, add_mul, add_sub_cancel_left]

/-- **[BDeSS08b, Lemma 6]**: when `I ≠ 0`, `ũ(n)` is the real span of `i𝔣ⱼ ∧ 𝔣ⱼ†`,
`𝔣ⱼ𝔣ₖ† − 𝔣ₖ𝔣ⱼ†` and `i(𝔣ⱼ𝔣ₖ† + 𝔣ₖ𝔣ⱼ†)`, `j ≠ k`. -/
theorem unitaryLie_eq_span (hI : S.hermIdem ≠ 0) :
    S.unitaryLie = Submodule.span ℝ S.unitaryLieGens := by
  apply le_antisymm
  · rintro σ ⟨hσ, t, ht⟩
    exact S.mem_span_of_mul_hermIdem hI hσ ht
  · rw [Submodule.span_le]
    intro x hx
    exact ⟨S.unitaryLieGens_subset_realBivectors hx,
      S.exists_mul_hermIdem_of_mem_span (Submodule.subset_span hx)⟩

private theorem specialUnitaryLieGens_subset_span (l : Fin n) :
    S.specialUnitaryLieGens l ⊆ Submodule.span ℝ S.unitaryLieGens := by
  rintro x ((⟨j, -, rfl⟩ | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩)
  · exact sub_mem (Submodule.subset_span (Or.inl (Or.inl ⟨j, rfl⟩)))
      (Submodule.subset_span (Or.inl (Or.inl ⟨l, rfl⟩)))
  · exact Submodule.subset_span (Or.inl (Or.inr ⟨j, k, hjk, rfl⟩))
  · exact Submodule.subset_span (Or.inr ⟨j, k, hjk, rfl⟩)

/-- In the span of the generators of `ũ(n)`, the coefficient sum of the `i𝔣ⱼ ∧ 𝔣ⱼ†` is read off
`σI`: `σ = s (i𝔣ₗ ∧ 𝔣ₗ†) + (an element of the span of Corollary 1's generators)`,
`σI = (s/2) i I`. -/
private theorem exists_eq_smul_uGenDiag_add (l : Fin n) {σ : R}
    (hσ : σ ∈ Submodule.span ℝ S.unitaryLieGens) :
    ∃ s : ℝ, ∃ ρ ∈ Submodule.span ℝ (S.specialUnitaryLieGens l),
      σ = ((s : ℝ) : ℂ) • S.uGenDiag l + ρ := by
  induction hσ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩
    · by_cases h : j = l
      · subst h; exact ⟨1, 0, zero_mem _, by simp⟩
      · exact ⟨1, _, Submodule.subset_span (Or.inl (Or.inl ⟨j, h, rfl⟩)), by simp⟩
    · exact ⟨0, _, Submodule.subset_span (Or.inl (Or.inr ⟨j, k, hjk, rfl⟩)), by simp⟩
    · exact ⟨0, _, Submodule.subset_span (Or.inr ⟨j, k, hjk, rfl⟩), by simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, ρ, hρ, rfl⟩ := hx
    obtain ⟨t, ρ', hρ', rfl⟩ := hy
    exact ⟨s + t, ρ + ρ', add_mem hρ hρ', by push_cast; rw [add_smul]; abel⟩
  | smul r x _ hx =>
    obtain ⟨s, ρ, hρ, rfl⟩ := hx
    refine ⟨r * s, r • ρ, Submodule.smul_mem _ r hρ, ?_⟩
    rw [smul_add, ← Complex.coe_smul r (((s : ℝ) : ℂ) • _), smul_smul]
    simp

/-- Corollary 1's generators kill `I`. -/
private theorem mul_hermIdem_eq_zero_of_mem_span_special (l : Fin n) {x : R}
    (hx : x ∈ Submodule.span ℝ (S.specialUnitaryLieGens l)) : x * S.hermIdem = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (⟨j, -, rfl⟩ | ⟨j, k, -, rfl⟩) | ⟨j, k, hjk, rfl⟩
    · rw [sub_mul, S.uGenDiag_mul_hermIdem, S.uGenDiag_mul_hermIdem, sub_self]
    · exact S.uGenSkew_mul_hermIdem j k
    · exact S.uGenSym_mul_hermIdem hjk
  | zero => exact zero_mul _
  | add x y _ _ hx hy => rw [add_mul, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_mul_assoc, hx, smul_zero]

/-- **[BDeSS08b, Corollary 1]**: when `I ≠ 0`, `s̃u(n)` is the real span of
`i𝔣ⱼ ∧ 𝔣ⱼ† − i𝔣ₗ ∧ 𝔣ₗ†` (`j ≠ l`), `𝔣ⱼ𝔣ₖ† − 𝔣ₖ𝔣ⱼ†` and `i(𝔣ⱼ𝔣ₖ† + 𝔣ₖ𝔣ⱼ†)`, `j ≠ k`. -/
theorem specialUnitaryLie_eq_span (hI : S.hermIdem ≠ 0) (l : Fin n) :
    S.specialUnitaryLie = Submodule.span ℝ (S.specialUnitaryLieGens l) := by
  apply le_antisymm
  · rintro σ ⟨hσ, h0⟩
    have hσ' := S.mem_span_of_mul_hermIdem hI hσ (w := 0) (by rw [h0, zero_smul])
    obtain ⟨s, ρ, hρ, rfl⟩ := S.exists_eq_smul_uGenDiag_add l hσ'
    have hs : s = 0 := by
      rw [add_mul, S.mul_hermIdem_eq_zero_of_mem_span_special l hρ, add_zero, smul_mul_assoc,
        S.uGenDiag_mul_hermIdem, smul_smul, smul_eq_zero] at h0
      rcases h0 with h0 | h0
      · have := congrArg Complex.im h0
        simpa using this
      · exact absurd h0 hI
    subst hs
    simpa using hρ
  · rw [Submodule.span_le]
    intro x hx
    refine ⟨?_, S.mul_hermIdem_eq_zero_of_mem_span_special l (Submodule.subset_span hx)⟩
    have h := S.specialUnitaryLieGens_subset_span l hx
    rw [← S.unitaryLie_eq_span hI] at h
    exact h.1

/-! ## `ũ(n)` inside the complex span of the `𝔣ⱼ𝔣ₖ†` -/

/-- The complex span of the `𝔣ⱼ𝔣ₖ†` and `1`. -/
def wittBilinSpan : Submodule ℂ R :=
  Submodule.span ℂ (Set.range (fun p : Fin n × Fin n => S.witt p.1 * S.wittDagger p.2) ∪ {1})

private theorem wittBilin_mem (j k : Fin n) : S.witt j * S.wittDagger k ∈ S.wittBilinSpan :=
  Submodule.subset_span (Or.inl ⟨(j, k), rfl⟩)

private theorem span_unitaryLieGens_le {x : R} (hx : x ∈ Submodule.span ℝ S.unitaryLieGens) :
    x ∈ S.wittBilinSpan := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with (⟨j, rfl⟩ | ⟨j, k, -, rfl⟩) | ⟨j, k, -, rfl⟩
    · have h : S.uGenDiag j = Complex.I • (S.witt j * S.wittDagger j) - (Complex.I / 2) • (1 : R) := by
        rw [uGenDiag, wedge_expand, S.wittDagger_mul_witt j j, ite_eq_left rfl]
        module
      rw [h]
      exact sub_mem (Submodule.smul_mem _ _ (S.wittBilin_mem j j))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    · exact sub_mem (S.wittBilin_mem j k) (S.wittBilin_mem k j)
    · exact Submodule.smul_mem _ _ (add_mem (S.wittBilin_mem j k) (S.wittBilin_mem k j))
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul r x _ hx => rw [← Complex.coe_smul]; exact Submodule.smul_mem _ _ hx

/-- When `I ≠ 0`, `s̃u(n) ⊆ ũ(n)` lies in the complex span of the `𝔣ⱼ𝔣ₖ†` and `1`. -/
theorem mem_wittBilinSpan_of_mem_specialUnitaryLie (hI : S.hermIdem ≠ 0) {b : R}
    (hb : b ∈ S.specialUnitaryLie) : b ∈ S.wittBilinSpan := by
  have hu : b ∈ S.unitaryLie := ⟨hb.1, 0, by rw [hb.2]; simp⟩
  rw [S.unitaryLie_eq_span hI] at hu
  exact S.span_unitaryLieGens_le hu

end CliffordGens

end ClassicalAnalysis
