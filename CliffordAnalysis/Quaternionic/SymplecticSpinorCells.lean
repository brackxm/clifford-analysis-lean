/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.SymplecticWitt
public import ClassicalAnalysis.DiracWeyl.SymplecticCellProjections
public import ClassicalAnalysis.Algebra.SymplecticWeylDimension
public import CliffordAnalysis.Hermitian.SpinorDegreeDimension

/-!
# The symplectic cells of the spinor space of `ℂ_{4p}`

[BDeSELS14, §4]: the spinor space `S` of `ℂ_{4p}` realized as the Fock space `Λ ℂ^{2p}` =
`FockSpace (p + p)`, with `𝔣ₖ ↦ aₖ`, `𝔣ₖ† ↦ a†ₖ` (`fockWitt`) and the Fock product (`fockForm`), is
a graded `𝔰𝔩(2)`-module with a positive form (`symplecticSpinor`), so the abstract results of
`ClassicalAnalysis/DiracWeyl/SymplecticCells.lean` apply. Departure: the paper's `S = ℂ_{4p} I`;
`hermFockHom` maps it onto the Fock space with `𝔣 ↦ −a`, `𝔣† ↦ −a†`, signs that cancel in `P`, `Q`,
`β` and the bivectors of `𝔰𝔭_{2p}(ℂ)`.

* **(5)**: `Sʳ` is spanned by the `w_A`, `|A| = r`, and `dim Sʳ = C(2p, r)`; **Corollary 2** in the
  spinor space: `dim S^{s+2k}_s = C(2p, s) − C(2p, s − 2)` (`finrank_symplecticSpinor_cell`), with
  the examples `p = 1, 2` of pp. 22–23;
* the weights of `w_A` for the Cartan elements of `𝔰𝔭_{2p}(ℂ)`, `𝔰𝔩_p(ℂ)` and `𝔰𝔩_{2p}(ℂ)`;
* the frame: `𝔰𝔭_{2p}(ℂ)`-invariant subspaces, generated modules, irreducibility, highest weight
  vectors, and the cited facts of [17] (Fulton–Harris) as ONE explicit hypothesis
  `SpHighestWeightTheory p` (a highest weight vector generates an irreducible module of Weyl's
  dimension) — a departure: highest weight theory is not formalized here;
* the cells are invariant (Lemma 2); `v_s = f†₁f†₃ ⋯ f†_{2s−1} I ∈ S^s_s` and `Qᵏ v_s ∈ S^{s+2k}_s`
  are highest weight vectors of weight `(1ˢ)`; under the hypothesis every cell is irreducible
  (`cell_isSpIrreducible`): **Theorems 1 and 2**, (9), **Lemma 18**, **Remark 3** (the compact real
  form `𝔰𝔭(p)`: the basis is closed under the adjoint);
* **Lemmas 12–17** of the alternative proof (§4.6) as computations (the module identifications of
  Lemmas 12–15 are in `Quaternionic/SymplecticSpinorModules.lean`), with the corrected range of
  Lemma 14 (ii) (`lemma_14_ii_printed` refutes the printed `f†₁f†₃ ⋯ f†_{2(p−b)+1} I`);
* **Proposition 10**, **Proposition 11** with **Corollary 3** (on the cells of `Sʳ` and, mirrored, of
  `S^{2p−r}`) and **Lemmas 8–11** for the Witt vectors (`fockCreate_mem_cells`,
  `fockAnnihilate_mem_cells`, `fockCreate_component`, `fockCreate_component_swap`,
  `parts_anticomm`, `parts_sq`);
* **Lemma 7 (ii)** as printed fails for `p ≥ 2` (`lemma_7_ii_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Module Matrix ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The Witt pair, the adjoint and the form of the Fock space -/

/-- **The Witt pair of the Fock space** `Λ ℂⁿ`: `𝔣ₖ ↦ aₖ`, `𝔣ₖ† ↦ a†ₖ`. -/
def fockWitt (n : ℕ) : GrassmannDualPair (Module.End ℂ (FockSpace n)) n where
  f := fockAnnihilate
  fp := fockCreate
  f_anticomm := fockAnnihilate_anticomm
  fp_anticomm := fockCreate_anticomm
  duality := fockAnnihilate_create_add

@[simp] theorem fockWitt_f (n : ℕ) : (fockWitt n).f = fockAnnihilate := rfl
@[simp] theorem fockWitt_fp (n : ℕ) : (fockWitt n).fp = fockCreate := rfl

/-- `β` is the number operator. -/
theorem fockWitt_spinEuler (p : ℕ) : (fockWitt (p + p)).spinEuler = fockNumber (p + p) := rfl

variable {n : ℕ}

/-- **The adjoint** for the Fock product: the operator whose matrix in `(w_A)` is the conjugate
transpose. -/
def fockAdjoint (T : Module.End ℂ (FockSpace n)) : Module.End ℂ (FockSpace n) :=
  (fockMatrix n).symm (fockMatrix n T)ᴴ

@[simp] theorem fockMatrix_fockAdjoint (T : Module.End ℂ (FockSpace n)) :
    fockMatrix n (fockAdjoint T) = (fockMatrix n T)ᴴ := by
  simp [fockAdjoint]

/-- **`⟨Tξ, η⟩ = ⟨ξ, T†η⟩`**. -/
theorem fockInner_fockAdjoint (T : Module.End ℂ (FockSpace n)) (ξ η : FockSpace n) :
    fockInner (T ξ) η = fockInner ξ (fockAdjoint T η) :=
  fockInner_apply_left (fockMatrix_fockAdjoint T) ξ η

private theorem fockAdjoint_mul (S T : Module.End ℂ (FockSpace n)) :
    fockAdjoint (S * T) = fockAdjoint T * fockAdjoint S :=
  (fockMatrix n).injective (by simp [conjTranspose_mul])

private theorem fockAdjoint_add (S T : Module.End ℂ (FockSpace n)) :
    fockAdjoint (S + T) = fockAdjoint S + fockAdjoint T :=
  (fockMatrix n).injective (by simp)

private theorem fockAdjoint_sub (S T : Module.End ℂ (FockSpace n)) :
    fockAdjoint (S - T) = fockAdjoint S - fockAdjoint T :=
  (fockMatrix n).injective (by simp)

private theorem fockAdjoint_smul (c : ℂ) (T : Module.End ℂ (FockSpace n)) :
    fockAdjoint (c • T) = star c • fockAdjoint T :=
  (fockMatrix n).injective (by simp)

private theorem fockAdjoint_sum {ι : Type*} (s : Finset ι) (T : ι → Module.End ℂ (FockSpace n)) :
    fockAdjoint (∑ i ∈ s, T i) = ∑ i ∈ s, fockAdjoint (T i) :=
  (fockMatrix n).injective (by simp [conjTranspose_sum])

private theorem fockAdjoint_fockAdjoint (T : Module.End ℂ (FockSpace n)) :
    fockAdjoint (fockAdjoint T) = T :=
  (fockMatrix n).injective (by simp)

@[simp] theorem fockAdjoint_create (j : Fin n) : fockAdjoint (fockCreate j) = fockAnnihilate j :=
  (fockMatrix n).injective (by rw [fockMatrix_fockAdjoint, fockMatrix_annihilate])

@[simp] theorem fockAdjoint_annihilate (j : Fin n) :
    fockAdjoint (fockAnnihilate j) = fockCreate j :=
  (fockMatrix n).injective (by rw [fockMatrix_fockAdjoint, fockMatrix_create])

private theorem fockInner_self (ξ : FockSpace n) :
    fockInner ξ ξ = ((∑ A, Complex.normSq ((fockBasis n).repr ξ A) : ℝ) : ℂ) := by
  rw [fockInner, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Complex.normSq_eq_conj_mul_self]
  rfl

variable (n) in
/-- **The Fock product as a sesquilinear form** `⟨ξ, η⟩ = ∑_A \overline{ξ_A} η_A`. -/
def fockForm : FockSpace n →ₗ⋆[ℂ] FockSpace n →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) fockInner
    (fun x y z => by simp [fockInner, add_mul, Finset.sum_add_distrib])
    (fun c x z => by simp [fockInner, Finset.mul_sum, mul_assoc])
    (fun x y z => by simp [fockInner, mul_add, Finset.sum_add_distrib])
    (fun c x z => by simp [fockInner, Finset.mul_sum, mul_left_comm])

private theorem fockForm_apply (ξ η : FockSpace n) : fockForm n ξ η = fockInner ξ η := rfl

theorem fockForm_self_im (ξ : FockSpace n) : (fockForm n ξ ξ).im = 0 := by
  rw [fockForm_apply, fockInner_self, Complex.ofReal_im]

theorem fockForm_self_re (ξ : FockSpace n) : 0 ≤ (fockForm n ξ ξ).re := by
  rw [fockForm_apply, fockInner_self, Complex.ofReal_re]
  exact Finset.sum_nonneg fun A _ => Complex.normSq_nonneg _

theorem fockForm_self_eq_zero (ξ : FockSpace n) (h : fockForm n ξ ξ = 0) : ξ = 0 := by
  rw [fockForm_apply, fockInner_self, Complex.ofReal_eq_zero,
    Finset.sum_eq_zero_iff_of_nonneg fun A _ => Complex.normSq_nonneg _] at h
  refine (fockBasis n).repr.injective ?_
  ext A
  simpa using h A (Finset.mem_univ A)


/-! ## Operators diagonal in the basis `(w_A)` -/

/-- An operator diagonal in the basis `(w_A)`, `T w_A = μ_A w_A`, has the eigenspace for `z`
spanned by the `w_A` with `μ_A = z`. -/
theorem eigenspace_eq_span_of_fockBasis {T : Module.End ℂ (FockSpace n)}
    {μ : Finset (Fin n) → ℂ} (h : ∀ A, T (fockBasis n A) = μ A • fockBasis n A) (z : ℂ) :
    Module.End.eigenspace T z = Submodule.span ℂ (fockBasis n '' {A | μ A = z}) := by
  classical
  have hrepr : ∀ x A, (fockBasis n).repr (T x) A = μ A * (fockBasis n).repr x A := by
    intro x A
    have e : ((Finsupp.lapply A).comp (fockBasis n).repr.toLinearMap).comp T =
        μ A • (Finsupp.lapply A).comp (fockBasis n).repr.toLinearMap := by
      refine (fockBasis n).ext fun B => ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, h, map_smul,
        Module.Basis.repr_self, Finsupp.lapply_apply, LinearMap.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs with hBA
      · rw [hBA]
      · simp
    exact LinearMap.congr_fun e x
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
  · rw [Module.Basis.mem_span_image]
    intro A hA
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hA
    rw [Module.End.mem_eigenspace_iff] at hx
    have e := hrepr x A
    rw [hx, map_smul, Finsupp.smul_apply, smul_eq_mul] at e
    exact (mul_right_cancel₀ hA e).symm
  · rintro _ ⟨A, hA, rfl⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, h, show μ A = z from hA]

/-- `aⱼ a†ⱼ` past `aₓ`: products of two Witt vectors that kill `w_A`. -/
theorem create_mul_annihilate_eq_zero {x y : Fin n} {A : Finset (Fin n)}
    (h : y ∉ A ∨ (x ∈ A ∧ x ≠ y)) : (fockCreate x * fockAnnihilate y) (fockBasis n A) = 0 := by
  rw [mul_apply_eq_comp]
  by_cases hy : y ∈ A
  · obtain ⟨σ, hσ⟩ := fockAnnihilate_fockBasis_of_mem hy
    have hx : x ∈ A.erase y := by
      rcases h with h | h
      · exact absurd hy h
      · exact Finset.mem_erase.2 ⟨h.2, h.1⟩
    rw [hσ, map_zsmul_unit, fockCreate_fockBasis_of_mem hx, smul_zero]
  · rw [fockAnnihilate_fockBasis_of_not_mem hy, map_zero]

theorem annihilate_mul_create_eq_zero {x y : Fin n} {A : Finset (Fin n)}
    (h : y ∈ A ∨ (x ∉ A ∧ x ≠ y)) : (fockAnnihilate x * fockCreate y) (fockBasis n A) = 0 := by
  rw [mul_apply_eq_comp]
  by_cases hy : y ∈ A
  · rw [fockCreate_fockBasis_of_mem hy, map_zero]
  · obtain ⟨σ, hσ⟩ := fockCreate_fockBasis_of_not_mem hy
    have hx : x ∉ insert y A := by
      rcases h with h | h
      · exact absurd h hy
      · rw [Finset.mem_insert, not_or]; exact ⟨h.2, h.1⟩
    rw [hσ, map_zsmul_unit, fockAnnihilate_fockBasis_of_not_mem hx, smul_zero]

private theorem create_mul_create_eq_zero {x y : Fin n} {A : Finset (Fin n)}
    (h : x ∈ A ∨ y ∈ A) : (fockCreate x * fockCreate y) (fockBasis n A) = 0 := by
  rw [mul_apply_eq_comp]
  by_cases hy : y ∈ A
  · rw [fockCreate_fockBasis_of_mem hy, map_zero]
  · obtain ⟨σ, hσ⟩ := fockCreate_fockBasis_of_not_mem hy
    have hx : x ∈ insert y A := Finset.mem_insert_of_mem (h.resolve_right hy)
    rw [hσ, map_zsmul_unit, fockCreate_fockBasis_of_mem hx, smul_zero]

private theorem annihilate_mul_annihilate_eq_zero {x y : Fin n} {A : Finset (Fin n)}
    (h : x ∉ A ∨ y ∉ A) : (fockAnnihilate x * fockAnnihilate y) (fockBasis n A) = 0 := by
  rw [mul_apply_eq_comp]
  by_cases hy : y ∈ A
  · obtain ⟨σ, hσ⟩ := fockAnnihilate_fockBasis_of_mem hy
    have hx : x ∉ A.erase y := fun hx => (h.resolve_right (not_not.2 hy)) (Finset.mem_of_mem_erase hx)
    rw [hσ, map_zsmul_unit, fockAnnihilate_fockBasis_of_not_mem hx, smul_zero]
  · rw [fockAnnihilate_fockBasis_of_not_mem hy, map_zero]

/-! ## The spinor space `S ≅ Λ ℂ^{2p}` as a graded `𝔰𝔩(2)`-module -/

variable {p : ℕ}

local notation "𝔚" => fockWitt (p + p)
local notation "c" j:max => Fin.castAdd p j
local notation "d" j:max => Fin.natAdd p j

private theorem castAdd_ne_natAdd (j k : Fin p) : (c j) ≠ (d k) := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem fockAdjoint_sympP : fockAdjoint (𝔚).sympP = (𝔚).sympQ := by
  simp only [GrassmannDualPair.sympP, GrassmannDualPair.sympQ, fockAdjoint_sum, fockAdjoint_mul,
    fockWitt_f, fockWitt_fp, fockAdjoint_annihilate]

private theorem fockAdjoint_sympQ : fockAdjoint (𝔚).sympQ = (𝔚).sympP := by
  rw [← fockAdjoint_sympP, fockAdjoint_fockAdjoint]

private theorem fockAdjoint_spinEuler : fockAdjoint (𝔚).spinEuler = (𝔚).spinEuler := by
  simp only [GrassmannDualPair.spinEuler, fockAdjoint_sum, fockAdjoint_mul, fockWitt_f, fockWitt_fp,
    fockAdjoint_annihilate, fockAdjoint_create]

theorem spinEuler_fockBasis (A : Finset (Fin (p + p))) :
    (𝔚).spinEuler (fockBasis (p + p) A) = (A.card : ℂ) • fockBasis (p + p) A := by
  rw [fockWitt_spinEuler, fockNumber_fockBasis]

variable (p) in
/-- **The spinor space `S ≅ Λ ℂ^{2p}` with `P`, `Q`, `β`** [BDeSELS14, §§4.1, 4.3]: the Fock space
`Λ ℂ^{2p}` with `𝔣ₖ ↦ aₖ`, `𝔣ₖ† ↦ a†ₖ`, the Fock product and Lemmas 1 and 6. -/
def symplecticSpinor : GradedSlTwo (FockSpace (p + p)) where
  P := (𝔚).sympP
  Q := (𝔚).sympQ
  β := (𝔚).spinEuler
  p := p
  comm_PQ := (𝔚).sympP_comm_sympQ
  comm_Pβ := (𝔚).sympP_comm_spinEuler
  comm_Qβ := (𝔚).sympQ_comm_spinEuler
  form := fockForm (p + p)
  form_P x y := by rw [fockForm_apply, fockForm_apply, fockInner_fockAdjoint, fockAdjoint_sympP]
  form_Q x y := by rw [fockForm_apply, fockForm_apply, fockInner_fockAdjoint, fockAdjoint_sympQ]
  form_β x y := by
    rw [fockForm_apply, fockForm_apply, fockInner_fockAdjoint, fockAdjoint_spinEuler]
  form_self_im := fockForm_self_im
  form_self_re := fockForm_self_re
  form_self_eq_zero := fockForm_self_eq_zero
  iSup_eigenspace := by
    rw [eq_top_iff, ← (fockBasis (p + p)).span_eq, Submodule.span_le]
    rintro _ ⟨A, rfl⟩
    have hA : A.card < 2 * p + 1 := by
      have := Finset.card_le_univ A
      simp only [Fintype.card_fin] at this
      omega
    refine Submodule.mem_iSup_of_mem (⟨A.card, hA⟩ : Fin (2 * p + 1)) ?_
    rw [Module.End.mem_eigenspace_iff]
    exact spinEuler_fockBasis A

local notation "𝕊" => symplecticSpinor p

@[simp] theorem symplecticSpinor_P : (𝕊).P = (𝔚).sympP := rfl
@[simp] theorem symplecticSpinor_Q : (𝕊).Q = (𝔚).sympQ := rfl
@[simp] theorem symplecticSpinor_β : (𝕊).β = (𝔚).spinEuler := rfl
@[simp] theorem symplecticSpinor_p : (𝕊).p = p := rfl

/-- **[BDeSELS14, (5)]**: `Sʳ` is spanned by the `w_A = f†_{a₁} ⋯ f†_{a_r} I`, `|A| = r`. -/
theorem symplecticSpinor_S_eq_span (r : ℕ) :
    (𝕊).S r = Submodule.span ℂ (fockBasis (p + p) '' {A | A.card = r}) := by
  rw [GradedSlTwo.S, symplecticSpinor_β, eigenspace_eq_span_of_fockBasis spinEuler_fockBasis]
  simp only [Nat.cast_inj]

/-- **[BDeSELS14, (5)]**: `dim Sʳ = C(2p, r)`. -/
theorem finrank_symplecticSpinor_S (r : ℕ) : finrank ℂ ((𝕊).S r) = (2 * p).choose r := by
  rw [two_mul]
  exact finrank_eigenspace_fockNumber r

private theorem finrank_cell_add {s k : ℕ} (h : s + k ≤ p) :
    finrank ℂ ((𝕊).cell s k) + (if 2 ≤ s then (2 * p).choose (s - 2) else 0) =
      (2 * p).choose s := by
  have e := (𝕊).finrank_cell_eq (s := s) (k := k) h
  rw [finrank_symplecticSpinor_S] at e
  split_ifs with hs
  · rwa [show ((s : ℂ) - 2) = ((s - 2 : ℕ) : ℂ) by push_cast [Nat.cast_sub hs]; ring,
      finrank_symplecticSpinor_S] at e
  · have hbot : (𝕊).S ((s : ℂ) - 2) = ⊥ := (𝕊).S_eq_bot fun t ht => by
      have := congrArg Complex.re ht
      simp only [Complex.sub_re, Complex.natCast_re, Complex.re_ofNat] at this
      have h1 : (s : ℝ) < 2 := by exact_mod_cast (by omega : s < 2)
      have h2 : (0 : ℝ) ≤ ((t : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    rwa [hbot, finrank_bot, add_zero] at e

/-- **[BDeSELS14, Corollary 2 (i)]** in the spinor space: `dim S^{s+2k}_s = C(2p, s) − C(2p, s − 2)`
for `s + k ≤ p` (with `C(2p, s − 2) = 0` for `s < 2`). -/
theorem finrank_symplecticSpinor_cell {s k : ℕ} (h : s + k ≤ p) :
    finrank ℂ ((𝕊).cell s k) =
      (2 * p).choose s - (if 2 ≤ s then (2 * p).choose (s - 2) else 0) := by
  have := finrank_cell_add (p := p) h
  omega

private theorem finrank_symplecticSpinor_cell_rat {s k : ℕ} (h : s + k ≤ p) :
    (finrank ℂ ((𝕊).cell s k) : ℚ) =
      ((2 * p).choose s : ℚ) - (if 2 ≤ s then ((2 * p).choose (s - 2) : ℚ) else 0) := by
  have := congrArg (Nat.cast : ℕ → ℚ) (finrank_cell_add (p := p) h)
  push_cast [apply_ite (Nat.cast : ℕ → ℚ)] at this
  linarith


/-! ## The Cartan elements and their weights -/

/-- **[BDeSELS14, §4.2]**: `H_j^sympl w_A = ([2j − 1 ∈ A] − [2j ∈ A]) w_A`. -/
theorem spCartan_fockBasis (j : Fin p) (A : Finset (Fin (p + p))) :
    (𝔚).spCartan j (fockBasis (p + p) A) =
      ((if c j ∈ A then 1 else 0) - (if d j ∈ A then 1 else 0) : ℂ) • fockBasis (p + p) A := by
  simp only [GrassmannDualPair.spCartan, fockWitt_f, fockWitt_fp, LinearMap.sub_apply,
    fockAnnihilate_mul_create_fockBasis]
  split_ifs <;> simp

/-- **The Cartan elements `H_j^sl = H_j^sympl − H_p^sympl` of `𝔰𝔩_p(ℂ)`** [BDeSELS14, §4.2]
(`j = p` gives `0`). -/
def slPCartan (j : Fin p) : Module.End ℂ (FockSpace (p + p)) :=
  (𝔚).spCartan j - (𝔚).spCartan ⟨p - 1, by have := j.isLt; omega⟩

theorem slPCartan_fockBasis (j : Fin p) (A : Finset (Fin (p + p))) :
    slPCartan j (fockBasis (p + p) A) =
      (((if c j ∈ A then 1 else 0) - (if d j ∈ A then 1 else 0)) -
        ((if c ⟨p - 1, by have := j.isLt; omega⟩ ∈ A then 1 else 0) -
          (if d ⟨p - 1, by have := j.isLt; omega⟩ ∈ A then 1 else 0)) : ℂ) •
        fockBasis (p + p) A := by
  rw [slPCartan, LinearMap.sub_apply, spCartan_fockBasis, spCartan_fockBasis, ← sub_smul]

/-- **The Cartan elements `H_j = I_j − I_{2p}` of `𝔰𝔩_{2p}(ℂ)`** [BDeSELS14, §4.1], `I_j = 𝔣ⱼ𝔣ⱼ†`,
in the order of the Fock indices. -/
def fockSlCartan (j : Fin n) : Module.End ℂ (FockSpace n) :=
  fockAnnihilate j * fockCreate j -
    fockAnnihilate (⟨n - 1, by have := j.isLt; omega⟩ : Fin n) *
      fockCreate (⟨n - 1, by have := j.isLt; omega⟩ : Fin n)

private theorem fockSlCartan_fockBasis (j : Fin n) (A : Finset (Fin n)) :
    fockSlCartan j (fockBasis n A) =
      ((if j ∈ A then 0 else 1) -
        (if (⟨n - 1, by have := j.isLt; omega⟩ : Fin n) ∈ A then 0 else 1) : ℂ) •
        fockBasis n A := by
  simp only [fockSlCartan, LinearMap.sub_apply, fockAnnihilate_mul_create_fockBasis]
  split_ifs <;> simp

/-! ## The representation-theoretic frame -/

variable (p) in
/-- A subspace **invariant under `𝔰𝔭_{2p}(ℂ)`**: every basis element of §4.2 maps it into itself. -/
def IsSpInvariant (U : Submodule ℂ (FockSpace (p + p))) : Prop :=
  ∀ g ∈ (𝔚).spGens, ∀ x ∈ U, g x ∈ U

variable (p) in
/-- **The `𝔰𝔭_{2p}(ℂ)`-module generated by `v`**: the smallest invariant subspace containing it. -/
def spSpan (v : FockSpace (p + p)) : Submodule ℂ (FockSpace (p + p)) :=
  sInf {U | IsSpInvariant p U ∧ v ∈ U}

variable (p) in
/-- An **irreducible `𝔰𝔭_{2p}(ℂ)`-module** `U ⊆ S`. -/
def IsSpIrreducible (U : Submodule ℂ (FockSpace (p + p))) : Prop :=
  U ≠ ⊥ ∧ IsSpInvariant p U ∧ ∀ U' ≤ U, IsSpInvariant p U' → U' = ⊥ ∨ U' = U

variable (p) in
/-- A **highest weight vector of weight `μ`** for `𝔰𝔭_{2p}(ℂ)`: `v ≠ 0`, `H_j v = μ_j v`, and the
positive root vectors (`spRaising`) kill `v`. -/
def IsSpHighestWeight (v : FockSpace (p + p)) (μ : Fin p → ℚ) : Prop :=
  v ≠ 0 ∧ (∀ j, (𝔚).spCartan j v = ((μ j : ℚ) : ℂ) • v) ∧ ∀ g ∈ (𝔚).spRaising, g v = 0

/-- **The cited facts of highest weight theory** [BDeSELS14, [17] = Fulton–Harris], as one
hypothesis: a highest weight vector of weight `μ` in the finite-dimensional `𝔰𝔭_{2p}(ℂ)`-module
`S` generates an irreducible module, of dimension Weyl's product `spWeylDim p μ`. -/
def SpHighestWeightTheory (p : ℕ) : Prop :=
  ∀ (v : FockSpace (p + p)) (μ : Fin p → ℚ), IsSpHighestWeight p v μ →
    IsSpIrreducible p (spSpan p v) ∧ (finrank ℂ (spSpan p v) : ℚ) = spWeylDim p μ

private theorem mem_spSpan_self (v : FockSpace (p + p)) : v ∈ spSpan p v :=
  Submodule.mem_sInf.2 fun _ hU => hU.2

private theorem spSpan_isSpInvariant (v : FockSpace (p + p)) : IsSpInvariant p (spSpan p v) :=
  fun g hg x hx => Submodule.mem_sInf.2 fun U hU => hU.1 g hg x (Submodule.mem_sInf.1 hx U hU)

private theorem spSpan_le {v : FockSpace (p + p)} {U : Submodule ℂ (FockSpace (p + p))}
    (hU : IsSpInvariant p U) (hv : v ∈ U) : spSpan p v ≤ U :=
  sInf_le ⟨hU, hv⟩

private theorem comm_apply {g X : Module.End ℂ (FockSpace (p + p))} (h : X * g = g * X)
    (y : FockSpace (p + p)) : X (g y) = g (X y) := by
  rw [← mul_apply_eq_comp, h, mul_apply_eq_comp]

/-- An operator commuting with `𝔰𝔭_{2p}(ℂ)` maps an irreducible module onto an irreducible module or
to `0`. -/
theorem IsSpIrreducible.map {U : Submodule ℂ (FockSpace (p + p))} (hU : IsSpIrreducible p U)
    (L : Module.End ℂ (FockSpace (p + p))) (hL : ∀ g ∈ (𝔚).spGens, L * g = g * L)
    (hne : U.map L ≠ ⊥) : IsSpIrreducible p (U.map L) := by
  refine ⟨hne, ?_, fun U' hU' hinv => ?_⟩
  · rintro g hg _ ⟨y, hy, rfl⟩
    exact ⟨g y, hU.2.1 g hg y hy, comm_apply (hL g hg) y⟩
  · have hinv' : IsSpInvariant p (U'.comap L ⊓ U) := fun g hg x hx => by
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
      refine Submodule.mem_inf.2 ⟨?_, hU.2.1 g hg x h2⟩
      rw [Submodule.mem_comap, comm_apply (hL g hg)]
      exact hinv g hg _ h1
    rcases hU.2.2 _ inf_le_right hinv' with h | h
    · left
      rw [eq_bot_iff]
      intro u hu
      obtain ⟨y, hy, rfl⟩ := hU' hu
      have : y ∈ U'.comap L ⊓ U := Submodule.mem_inf.2 ⟨hu, hy⟩
      rw [h, Submodule.mem_bot] at this
      rw [this, map_zero]
      exact Submodule.zero_mem _
    · right
      refine le_antisymm hU' ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [← h] at hy
      exact (Submodule.mem_inf.1 hy).1

/-- An operator commuting with `𝔰𝔭_{2p}(ℂ)` maps a highest weight vector to a highest weight vector
of the same weight, or to `0`. -/
theorem IsSpHighestWeight.map {v : FockSpace (p + p)} {μ : Fin p → ℚ}
    (hv : IsSpHighestWeight p v μ) (L : Module.End ℂ (FockSpace (p + p)))
    (hL : ∀ g ∈ (𝔚).spGens, L * g = g * L) (hne : L v ≠ 0) : IsSpHighestWeight p (L v) μ := by
  refine ⟨hne, fun j => ?_, fun g hg => ?_⟩
  · rw [← comm_apply (hL _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩)))))), hv.2.1 j,
      map_smul]
  · rw [← comm_apply (hL _ ((𝔚).spRaising_subset_spGens hg)), hv.2.2 g hg, map_zero]

/-! ## The cells are `𝔰𝔭_{2p}(ℂ)`-invariant -/

/-- **[BDeSELS14, Lemma 2]**: the cells `S^{s+2k}_s` are `𝔰𝔭_{2p}(ℂ)`-invariant. -/
theorem cell_isSpInvariant (s k : ℕ) : IsSpInvariant p ((𝕊).cell s k) := by
  intro g hg x hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨hP, hS⟩ := Submodule.mem_inf.1 hy
  refine ⟨g y, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · rw [LinearMap.mem_ker] at hP ⊢
    change (𝔚).sympP (g y) = 0
    rw [comm_apply ((𝔚).sympP_commute_spGen hg)]
    change g ((𝕊).P y) = 0
    rw [hP, map_zero]
  · rw [GradedSlTwo.mem_S] at hS ⊢
    change (𝔚).spinEuler (g y) = _
    rw [comm_apply ((𝔚).spinEuler_commute_spGen hg)]
    change g ((𝕊).β y) = _
    rw [hS, map_smul]
  · exact comm_apply ((show Commute (𝔚).sympQ g from (𝔚).sympQ_commute_spGen hg).pow_left k).eq y

/-! ## The highest weight vectors `f†₁f†₃ ⋯ f†_{2s−1} I` -/

variable (p) in
/-- The Fock indices `k < s`; for `s ≤ p` these are the paper's odd indices `1, 3, …, 2s − 1`. -/
def oddSet (s : ℕ) : Finset (Fin (p + p)) := univ.filter fun k => k.val < s

variable (p) in
/-- The Fock indices `≥ p + a`: the paper's even indices `2a + 2, …, 2p`. -/
def evenSet (a : ℕ) : Finset (Fin (p + p)) := univ.filter fun k => p + a ≤ k.val

theorem castAdd_mem_oddSet (j : Fin p) (s : ℕ) : c j ∈ oddSet p s ↔ j.val < s := by
  simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd]

theorem natAdd_mem_oddSet (j : Fin p) (s : ℕ) : d j ∈ oddSet p s ↔ p + j.val < s := by
  simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd]

theorem castAdd_mem_evenSet (j : Fin p) (a : ℕ) : c j ∈ evenSet p a ↔ p + a ≤ j.val := by
  simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castAdd]

theorem natAdd_mem_evenSet (j : Fin p) (a : ℕ) : d j ∈ evenSet p a ↔ a ≤ j.val := by
  simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_natAdd]
  omega

theorem card_oddSet {s : ℕ} (hs : s ≤ p + p) : (oddSet p s).card = s := by
  rw [oddSet, Fin.card_filter_val_lt]
  omega

theorem card_evenSet {a : ℕ} (ha : a ≤ p) : (evenSet p a).card = p - a := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin (p + p))))
    (fun k => k.val < p + a)
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h
  have e : evenSet p a = univ.filter fun k : Fin (p + p) => ¬ k.val < p + a := by
    ext k; simp [evenSet]
  rw [e]
  omega

variable (p) in
/-- **The vector `v_s = f†₁f†₃ ⋯ f†_{2s−1} I`** (`w_A`, `A` the indices `c 0, …, c (s − 1)`). -/
def spinorVec (s : ℕ) : FockSpace (p + p) := fockBasis (p + p) (oddSet p s)

/-- A criterion for the positive root vectors to kill `w_A`. -/
private theorem spRaising_fockBasis_eq_zero {A : Finset (Fin (p + p))}
    (hL : ∀ j, d j ∉ A ∨ c j ∈ A)
    (hD : ∀ j k : Fin p, j < k → (d j ∉ A ∨ d k ∈ A) ∧ (c j ∈ A ∨ c k ∉ A))
    (hS : ∀ j k : Fin p, j < k → (c k ∈ A ∨ d j ∉ A) ∧ (d k ∉ A ∨ c j ∈ A))
    {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spRaising) :
    g (fockBasis (p + p) A) = 0 := by
  rcases hg with ((⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩)
  · simp only [GrassmannDualPair.spRootLong, fockWitt_f, fockWitt_fp]
    refine create_mul_annihilate_eq_zero ?_
    rcases hL j with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, castAdd_ne_natAdd j j⟩
  · have hne : j ≠ k := hjk.ne
    simp only [GrassmannDualPair.spRootDiff, fockWitt_f, fockWitt_fp, LinearMap.add_apply]
    obtain ⟨h1, h2⟩ := hD j k hjk
    rw [create_mul_annihilate_eq_zero, annihilate_mul_create_eq_zero, add_zero]
    · rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun e => hne (Fin.castAdd_injective _ _ e).symm⟩
    · rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun e => hne (Fin.natAdd_injective _ _ e).symm⟩
  · simp only [GrassmannDualPair.spRootSum, fockWitt_f, fockWitt_fp, LinearMap.sub_apply]
    obtain ⟨h1, h2⟩ := hS j k hjk
    rw [create_mul_annihilate_eq_zero, annihilate_mul_create_eq_zero, sub_zero]
    · rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, fun e => castAdd_ne_natAdd k j e.symm⟩
    · rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, castAdd_ne_natAdd j k⟩

private theorem sympP_fockBasis_eq_zero {A : Finset (Fin (p + p))} (h : ∀ j, d j ∉ A ∨ c j ∉ A) :
    (𝔚).sympP (fockBasis (p + p) A) = 0 := by
  simp only [GrassmannDualPair.sympP, fockWitt_f, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun j _ => annihilate_mul_annihilate_eq_zero (h j)

private theorem sympQ_fockBasis_eq_zero {A : Finset (Fin (p + p))} (h : ∀ j, c j ∈ A ∨ d j ∈ A) :
    (𝔚).sympQ (fockBasis (p + p) A) = 0 := by
  simp only [GrassmannDualPair.sympQ, fockWitt_fp, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun j _ => create_mul_create_eq_zero (h j)

private theorem fockBasis_mem_S {A : Finset (Fin (p + p))} {r : ℕ} (h : A.card = r) :
    fockBasis (p + p) A ∈ (𝕊).S r := by
  rw [GradedSlTwo.mem_S, symplecticSpinor_β, spinEuler_fockBasis, h]

private theorem spCartan_eq_of_weight {A : Finset (Fin (p + p))} {μ : Fin p → ℚ}
    (h : ∀ j, ((if c j ∈ A then 1 else 0) - (if d j ∈ A then 1 else 0) : ℂ) = ((μ j : ℚ) : ℂ))
    (j : Fin p) :
    (𝔚).spCartan j (fockBasis (p + p) A) = ((μ j : ℚ) : ℂ) • fockBasis (p + p) A := by
  rw [spCartan_fockBasis, h]

/-- **`v_s ∈ ker P ∩ Sˢ = S^s_s`** for `s ≤ p` [BDeSELS14, §4.3]. -/
theorem spinorVec_mem_cell {s : ℕ} (hs : s ≤ p) : spinorVec p s ∈ (𝕊).cell s 0 := by
  rw [GradedSlTwo.cell_zero]
  refine Submodule.mem_inf.2 ⟨?_, fockBasis_mem_S (card_oddSet (by omega))⟩
  rw [LinearMap.mem_ker, symplecticSpinor_P]
  exact sympP_fockBasis_eq_zero fun j => Or.inl (by rw [natAdd_mem_oddSet]; omega)

/-- **`v_s = f†₁f†₃ ⋯ f†_{2s−1} I` is a highest weight vector of weight `(1ˢ, 0^{p−s})`**
[BDeSELS14, §4.4]. -/
theorem spinorVec_isSpHighestWeight {s : ℕ} (hs : s ≤ p) :
    IsSpHighestWeight p (spinorVec p s) (spHighestWeight p s) := by
  refine ⟨(fockBasis (p + p)).ne_zero _, spCartan_eq_of_weight fun j => ?_, fun g hg => ?_⟩
  · simp only [castAdd_mem_oddSet, natAdd_mem_oddSet, spHighestWeight]
    split_ifs <;> first | omega | simp
  · refine spRaising_fockBasis_eq_zero (fun j => Or.inl ?_) (fun j k hjk => ⟨Or.inl ?_, ?_⟩)
      (fun j k hjk => ⟨Or.inr ?_, Or.inl ?_⟩) hg
    · rw [natAdd_mem_oddSet]; omega
    · rw [natAdd_mem_oddSet]; omega
    · simp only [castAdd_mem_oddSet]
      have : j.val < k.val := hjk
      omega
    · rw [natAdd_mem_oddSet]; omega
    · rw [natAdd_mem_oddSet]; omega


/-! ## Theorems 1 and 2 -/

private theorem sympQ_pow_commute {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spGens)
    (k : ℕ) : (𝔚).sympQ ^ k * g = g * (𝔚).sympQ ^ k :=
  ((show Commute (𝔚).sympQ g from (𝔚).sympQ_commute_spGen hg).pow_left k).eq

/-- `Qᵏ v_s ∈ S^{s+2k}_s`. -/
theorem pow_Q_spinorVec_mem_cell {s : ℕ} (hs : s ≤ p) (k : ℕ) :
    ((𝕊).Q ^ k) (spinorVec p s) ∈ (𝕊).cell s k :=
  ⟨spinorVec p s, (𝕊).cell_zero s ▸ spinorVec_mem_cell hs, rfl⟩

/-- `Qᵏ v_s ≠ 0` for `s + k ≤ p` (Lemma 5). -/
theorem pow_Q_spinorVec_ne_zero {s k : ℕ} (h : s + k ≤ p) : ((𝕊).Q ^ k) (spinorVec p s) ≠ 0 := by
  induction k with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact (fockBasis (p + p)).ne_zero _
  | succ k ih =>
    intro h0
    rw [pow_succ', mul_apply_eq_comp] at h0
    exact ih (by omega) ((𝕊).Q_injOn (by rw [symplecticSpinor_p]; omega)
      (pow_Q_spinorVec_mem_cell (by omega) k) h0)

/-- **`Qᵏ v_s` is a highest weight vector of weight `(1ˢ, 0^{p−s})`** in `S^{s+2k}_s`, for
`s + k ≤ p` [BDeSELS14, proof of Theorem 1]: `Q` commutes with `𝔰𝔭_{2p}(ℂ)` (Lemma 2). -/
theorem pow_Q_spinorVec_isSpHighestWeight {s k : ℕ} (h : s + k ≤ p) :
    IsSpHighestWeight p (((𝕊).Q ^ k) (spinorVec p s)) (spHighestWeight p s) :=
  (spinorVec_isSpHighestWeight (by omega)).map _ (fun _ hg => sympQ_pow_commute hg k)
    (pow_Q_spinorVec_ne_zero h)

/-- Under the hypothesis, `v_s` generates `S^s_s`: the generated module lies in `S^s_s` and has
the dimension `C(2p, s) − C(2p, s − 2)` of `S^s_s` (Weyl's product, Corollary 2). -/
theorem spSpan_spinorVec (H : SpHighestWeightTheory p) {s : ℕ} (hs : s ≤ p) :
    spSpan p (spinorVec p s) = (𝕊).cell s 0 := by
  refine Submodule.eq_of_le_of_finrank_eq
    (spSpan_le (cell_isSpInvariant s 0) (spinorVec_mem_cell hs)) ?_
  have h1 := (H _ _ (spinorVec_isSpHighestWeight hs)).2
  rw [spWeylDim_spHighestWeight_eq_choose_sub_choose hs,
    ← finrank_symplecticSpinor_cell_rat (k := 0) (by omega)] at h1
  exact_mod_cast h1

/-- **[BDeSELS14, Theorems 1 and 2, Lemma 18]**, under the hypothesis `SpHighestWeightTheory p`:
every cell `S^{s+2k}_s`, `s + k ≤ p`, is an irreducible `𝔰𝔭_{2p}(ℂ)`-module (`S^s_s` is generated
by `v_s`, and `Qᵏ` is an equivariant map onto `S^{s+2k}_s`). -/
theorem cell_isSpIrreducible (H : SpHighestWeightTheory p) {s k : ℕ} (h : s + k ≤ p) :
    IsSpIrreducible p ((𝕊).cell s k) := by
  have h0 : IsSpIrreducible p ((𝕊).cell s 0) := by
    rw [← spSpan_spinorVec H (by omega)]
    exact (H _ _ (spinorVec_isSpHighestWeight (by omega))).1
  have e : (𝕊).cell s k = ((𝕊).cell s 0).map ((𝔚).sympQ ^ k) := by
    rw [GradedSlTwo.cell_zero]; rfl
  rw [e]
  refine h0.map _ (fun _ hg => sympQ_pow_commute hg k) ?_
  rw [← e]
  intro hb
  have := pow_Q_spinorVec_mem_cell (p := p) (by omega : s ≤ p) k
  rw [hb, Submodule.mem_bot] at this
  exact pow_Q_spinorVec_ne_zero h this

/-- Under the hypothesis, `S^{s+2k}_s` is generated by its highest weight vector `Qᵏ v_s`. -/
theorem cell_eq_spSpan (H : SpHighestWeightTheory p) {s k : ℕ} (h : s + k ≤ p) :
    (𝕊).cell s k = spSpan p (((𝕊).Q ^ k) (spinorVec p s)) := by
  have hle := spSpan_le (cell_isSpInvariant s k) (pow_Q_spinorVec_mem_cell (p := p) (by omega) k)
  rcases (cell_isSpIrreducible H h).2.2 _ hle (spSpan_isSpInvariant _) with hb | he
  · exfalso
    have := mem_spSpan_self (p := p) (((𝕊).Q ^ k) (spinorVec p s))
    rw [hb, Submodule.mem_bot] at this
    exact pow_Q_spinorVec_ne_zero h this
  · exact he.symm

/-- The cells of degree `r` indexed by `j ≤ r / 2`: `⊕_{s+2k=r} S^r_s = ⊕_j S^r_{r−2j}`. -/
theorem _root_.ClassicalAnalysis.GradedSlTwo.degCells_eq_iSup {V : Type*} [AddCommGroup V]
    [Module ℂ V] (T : GradedSlTwo V) (r : ℕ) :
    T.degCells r = ⨆ j : Fin (r / 2 + 1), T.cell (r - 2 * j) j := by
  refine le_antisymm (iSup₂_le fun sk hsk => le_iSup_of_le ⟨sk.2, by omega⟩ (le_of_eq ?_))
    (iSup_le fun j => (T.cell_le_degCells _ _).trans (le_of_eq ?_))
  · show T.cell sk.1 sk.2 = T.cell (r - 2 * sk.2) sk.2
    congr 1
    omega
  · have := j.isLt
    congr 1
    omega

/-- **[BDeSELS14, Theorem 1]** (and (9)), under the hypothesis `SpHighestWeightTheory p`: for
`r ≤ p`, `Sʳ = Sʳ_r ⊕ Sʳ_{r−2} ⊕ ⋯ ⊕ Sʳ_{r−2⌊r/2⌋}` is an `𝔰𝔭_{2p}(ℂ)`-irreducible decomposition,
`Sʳ_{r−2j} ≅ (1^{r−2j})_s` with highest weight vector `Qʲ v_{r−2j}`; in particular `Sʳ_r ≅ (1ʳ)_s`. -/
theorem theorem_1 (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    (∀ j ≤ r / 2, IsSpIrreducible p ((𝕊).cell (r - 2 * j) j) ∧
      ((𝕊).Q ^ j) (spinorVec p (r - 2 * j)) ∈ (𝕊).cell (r - 2 * j) j ∧
      IsSpHighestWeight p (((𝕊).Q ^ j) (spinorVec p (r - 2 * j))) (spHighestWeight p (r - 2 * j))) ∧
    (𝕊).S r = ⨆ j : Fin (r / 2 + 1), (𝕊).cell (r - 2 * j) j ∧
    iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) j := by
  refine ⟨fun j hj => ⟨cell_isSpIrreducible H (by omega), pow_Q_spinorVec_mem_cell (by omega) j,
    pow_Q_spinorVec_isSpHighestWeight (by omega)⟩, ?_, ?_⟩
  · rw [GradedSlTwo.S_eq_degCells, GradedSlTwo.degCells_eq_iSup]
  · exact (𝕊).iSupIndep_cell.comp (f := fun j : Fin (r / 2 + 1) => (r - 2 * (j : ℕ), (j : ℕ)))
      fun a b h => Fin.ext (Prod.ext_iff.1 h).2

/-- **[BDeSELS14, Theorem 2]**, under the hypothesis `SpHighestWeightTheory p`: for `r ≤ p`,
`S^{2p−r} = S^{2p−r}_r ⊕ S^{2p−r}_{r−2} ⊕ ⋯` is an `𝔰𝔭_{2p}(ℂ)`-irreducible decomposition,
`S^{2p−r}_{r−2j} = Q^{p−r+j} S^{r−2j}_{r−2j} ≅ (1^{r−2j})_s`; with **Lemma 18** (the cells
`S^{2p−r}_{r−2j}` are irreducible). -/
theorem theorem_2 (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    (∀ j ≤ r / 2, IsSpIrreducible p ((𝕊).cell (r - 2 * j) (p - r + j)) ∧
      ((𝕊).Q ^ (p - r + j)) (spinorVec p (r - 2 * j)) ∈ (𝕊).cell (r - 2 * j) (p - r + j) ∧
      IsSpHighestWeight p (((𝕊).Q ^ (p - r + j)) (spinorVec p (r - 2 * j)))
        (spHighestWeight p (r - 2 * j))) ∧
    (𝕊).S ((2 * p - r : ℕ)) = ⨆ j : Fin (r / 2 + 1), (𝕊).cell (r - 2 * j) (p - r + j) ∧
    iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) (p - r + j) := by
  refine ⟨fun j hj => ⟨cell_isSpIrreducible H (by omega), pow_Q_spinorVec_mem_cell (by omega) _,
    pow_Q_spinorVec_isSpHighestWeight (by omega)⟩, ?_, ?_⟩
  · rw [GradedSlTwo.S_eq_degCells]
    refine le_antisymm (iSup₂_le fun sk hsk => ?_)
      (iSup_le fun j => ((𝕊).cell_le_degCells _ _).trans (le_of_eq ?_))
    · by_cases hk : p - r ≤ sk.2
      · refine le_iSup_of_le ⟨sk.2 - (p - r), by omega⟩ (le_of_eq ?_)
        show (𝕊).cell sk.1 sk.2 = (𝕊).cell (r - 2 * (sk.2 - (p - r))) (p - r + (sk.2 - (p - r)))
        congr 1 <;> omega
      · rw [(𝕊).cell_eq_bot (by rw [symplecticSpinor_p]; omega)]
        exact bot_le
    · have := j.isLt
      congr 1
      omega
  · exact (𝕊).iSupIndep_cell.comp
      (f := fun j : Fin (r / 2 + 1) => (r - 2 * (j : ℕ), p - r + (j : ℕ)))
      fun a b h => Fin.ext (by have := (Prod.ext_iff.1 h).2; simp only at this; omega)

/-! ## Remark 3: the compact real form -/

private theorem fockAdjoint_spCartan (j : Fin p) : fockAdjoint ((𝔚).spCartan j) = (𝔚).spCartan j := by
  simp only [GrassmannDualPair.spCartan, fockWitt_f, fockWitt_fp, fockAdjoint_sub, fockAdjoint_mul,
    fockAdjoint_create, fockAdjoint_annihilate]

private theorem fockAdjoint_spRootLong (j : Fin p) :
    fockAdjoint ((𝔚).spRootLong j) = (𝔚).spRootLongNeg j := by
  simp only [GrassmannDualPair.spRootLong, GrassmannDualPair.spRootLongNeg, fockWitt_f, fockWitt_fp,
    fockAdjoint_mul, fockAdjoint_create, fockAdjoint_annihilate]

private theorem fockAdjoint_spRootLongNeg (j : Fin p) :
    fockAdjoint ((𝔚).spRootLongNeg j) = (𝔚).spRootLong j := by
  rw [← fockAdjoint_spRootLong, fockAdjoint_fockAdjoint]

private theorem fockAdjoint_spRootDiff (j k : Fin p) :
    fockAdjoint ((𝔚).spRootDiff j k) = (𝔚).spRootDiff k j := by
  simp only [GrassmannDualPair.spRootDiff, fockWitt_f, fockWitt_fp, fockAdjoint_add,
    fockAdjoint_mul, fockAdjoint_create, fockAdjoint_annihilate]

private theorem fockAdjoint_spRootSum (j k : Fin p) :
    fockAdjoint ((𝔚).spRootSum j k) = (𝔚).spRootSumNeg j k := by
  simp only [GrassmannDualPair.spRootSum, GrassmannDualPair.spRootSumNeg, fockWitt_f, fockWitt_fp,
    fockAdjoint_sub, fockAdjoint_mul, fockAdjoint_create, fockAdjoint_annihilate]

private theorem fockAdjoint_spRootSumNeg (j k : Fin p) :
    fockAdjoint ((𝔚).spRootSumNeg j k) = (𝔚).spRootSum j k := by
  rw [← fockAdjoint_spRootSum, fockAdjoint_fockAdjoint]

/-- **The basis of `𝔰𝔭_{2p}(ℂ)` is closed under the adjoint** [BDeSELS14, Remark 3]:
`H_j† = H_j`, `(𝔣_{2j−1}†𝔣_{2j})† = 𝔣_{2j}†𝔣_{2j−1}`, the root vectors of `Lⱼ − Lₖ` and
`Lₖ − Lⱼ` and those of `±(Lⱼ + Lₖ)` are each other's adjoints. -/
theorem fockAdjoint_mem_spGens {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spGens) :
    fockAdjoint g ∈ (𝔚).spGens := by
  rcases hg with ((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩) |
    ⟨j, k, hjk, rfl⟩
  · rw [fockAdjoint_spCartan]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))))
  · rw [fockAdjoint_spRootLong]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
  · rw [fockAdjoint_spRootLongNeg]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))))
  · rw [fockAdjoint_spRootDiff]; exact Or.inl (Or.inl (Or.inr ⟨k, j, hjk.symm, rfl⟩))
  · rw [fockAdjoint_spRootSum]; exact Or.inr ⟨j, k, hjk, rfl⟩
  · rw [fockAdjoint_spRootSumNeg]; exact Or.inl (Or.inr ⟨j, k, hjk, rfl⟩)

variable (p) in
/-- **The compact real form `𝔰𝔭(p) ≅ 𝔰𝔭_{2p}(ℂ) ∩ 𝔲(2p)`**, spanned over `ℝ` by the skew-adjoint
`g − g†` and `i(g + g†)`, `g` in the basis of `𝔰𝔭_{2p}(ℂ)`. -/
def spCompactGens : Set (Module.End ℂ (FockSpace (p + p))) :=
  {X | ∃ g ∈ (𝔚).spGens, X = g - fockAdjoint g ∨ X = Complex.I • (g + fockAdjoint g)}

/-- The generators of the compact form are skew-adjoint. -/
theorem fockAdjoint_of_mem_spCompactGens {X : Module.End ℂ (FockSpace (p + p))}
    (hX : X ∈ spCompactGens p) : fockAdjoint X = -X := by
  obtain ⟨g, -, rfl | rfl⟩ := hX
  · rw [fockAdjoint_sub, fockAdjoint_fockAdjoint, neg_sub]
  · rw [fockAdjoint_smul, fockAdjoint_add, fockAdjoint_fockAdjoint, Complex.star_def,
      Complex.conj_I, add_comm (fockAdjoint g) g]
    exact neg_smul Complex.I (g + fockAdjoint g)

variable (p) in
/-- A subspace invariant under the compact real form `𝔰𝔭(p)`. -/
def IsSpCompactInvariant (U : Submodule ℂ (FockSpace (p + p))) : Prop :=
  ∀ X ∈ spCompactGens p, ∀ x ∈ U, X x ∈ U

/-- **[BDeSELS14, Remark 3]**: a subspace is `𝔰𝔭(p)`-invariant iff it is `𝔰𝔭_{2p}(ℂ)`-invariant. -/
theorem isSpInvariant_iff_compact (U : Submodule ℂ (FockSpace (p + p))) :
    IsSpInvariant p U ↔ IsSpCompactInvariant p U := by
  constructor
  · rintro h X ⟨g, hg, rfl | rfl⟩ x hx
    · exact U.sub_mem (h g hg x hx) (h _ (fockAdjoint_mem_spGens hg) x hx)
    · rw [LinearMap.smul_apply, LinearMap.add_apply]
      exact U.smul_mem _ (U.add_mem (h g hg x hx) (h _ (fockAdjoint_mem_spGens hg) x hx))
  · intro h g hg x hx
    have h1 := h _ ⟨g, hg, Or.inl rfl⟩ x hx
    have h2 := h _ ⟨g, hg, Or.inr rfl⟩ x hx
    have e : g x = (1 / 2 : ℂ) • (g - fockAdjoint g) x +
        (-Complex.I / 2) • (Complex.I • (g + fockAdjoint g)) x := by
      rw [LinearMap.smul_apply, smul_smul,
        show -Complex.I / 2 * Complex.I = (1 / 2 : ℂ) by
          rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I]; norm_num]
      simp only [LinearMap.sub_apply, LinearMap.add_apply]
      module
    rw [e]
    exact U.add_mem (U.smul_mem _ h1) (U.smul_mem _ h2)

/-- **[BDeSELS14, Remark 3]**: `𝔰𝔭_{2p}(ℂ)`-irreducibility is irreducibility under the compact real
form `𝔰𝔭(p)`. -/
theorem isSpIrreducible_iff_compact (U : Submodule ℂ (FockSpace (p + p))) :
    IsSpIrreducible p U ↔ U ≠ ⊥ ∧ IsSpCompactInvariant p U ∧
      ∀ U' ≤ U, IsSpCompactInvariant p U' → U' = ⊥ ∨ U' = U := by
  simp only [IsSpIrreducible, isSpInvariant_iff_compact]

/-- **[BDeSELS14, Remark 3]**, under the hypothesis: the cells `S^{s+2k}_s`, `s + k ≤ p`, are
irreducible `𝔰𝔭(p)`-modules. -/
theorem remark_3 (H : SpHighestWeightTheory p) {s k : ℕ} (h : s + k ≤ p) :
    (𝕊).cell s k ≠ ⊥ ∧ IsSpCompactInvariant p ((𝕊).cell s k) ∧
      ∀ U' ≤ (𝕊).cell s k, IsSpCompactInvariant p U' → U' = ⊥ ∨ U' = (𝕊).cell s k :=
  (isSpIrreducible_iff_compact _).1 (cell_isSpIrreducible H h)


/-! ## Lemmas 12–17: the alternative proof of Theorem 1 (§4.6) -/

variable (n) in
/-- The Fock indices `≥ r`. -/
def topSet (r : ℕ) : Finset (Fin n) := univ.filter fun k => r ≤ k.val

private theorem card_topSet {r : ℕ} (hr : r ≤ n) : (topSet n r).card = n - r := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun k => k.val < r)
  rw [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin] at h
  have e : topSet n r = univ.filter fun k : Fin n => ¬ k.val < r := by
    ext k; simp [topSet]
  rw [e]
  omega

/-- **[BDeSELS14, Lemma 12]**: for `r < 2p`, `dim S^{2p−r} = C(2p, r) = dim Λʳℂ^{2p}`, and the
vector `w_A`, `A` the Fock indices `≥ r` (the paper's `f†_{r+1} ⋯ f†_{2p} I`), lies in `S^{2p−r}`
with the `𝔰𝔩_{2p}(ℂ)`-weight `(1ʳ, 0^{2p−1−r})` for `H_j = I_j − I_{2p}`. Departure: the Witt
vectors are ordered as the Fock indices (`c 0, …, c (p − 1), d 0, …, d (p − 1)`), not as the
paper's `𝔣₁, 𝔣₂, …, 𝔣_{2p}`; any order gives a Cartan subalgebra of `𝔰𝔩_{2p}(ℂ)`. -/
theorem lemma_12 {r : ℕ} (hr : r < p + p) :
    finrank ℂ ((𝕊).S ((2 * p - r : ℕ))) = (2 * p).choose r ∧
      fockBasis (p + p) (topSet (p + p) r) ∈ (𝕊).S ((2 * p - r : ℕ)) ∧
      ∀ j : Fin (p + p), fockSlCartan j (fockBasis (p + p) (topSet (p + p) r)) =
        (if j.val < r then 1 else 0 : ℂ) • fockBasis (p + p) (topSet (p + p) r) := by
  refine ⟨by rw [finrank_symplecticSpinor_S, Nat.choose_symm (by omega)],
    fockBasis_mem_S (by rw [card_topSet (by omega)]; omega), fun j => ?_⟩
  rw [fockSlCartan_fockBasis]
  congr 1
  simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have := j.isLt
  split_ifs <;> first | omega | norm_num

variable (p) in
/-- **The space `V`** of [BDeSELS14, Lemma 13]: spanned by the `f†₁ ⋯ \widehat{f†_{2k}} ⋯ f†_{2p} I`. -/
def wittV : Submodule ℂ (FockSpace (p + p)) :=
  Submodule.span ℂ (fockBasis (p + p) '' Set.range fun k : Fin p => univ.erase (d k))

variable (p) in
/-- **The space `V̄`** of [BDeSELS14, Lemma 13]: spanned by the
`f†₁ ⋯ \widehat{f†_{2k−1}} ⋯ f†_{2p} I`. -/
def wittVbar : Submodule ℂ (FockSpace (p + p)) :=
  Submodule.span ℂ (fockBasis (p + p) '' Set.range fun k : Fin p => univ.erase (c k))

/-- **[BDeSELS14, Lemma 13]**: `ℂ^{2p} ≅ S^{2p−1} = V ⊕ V̄`. -/
theorem lemma_13 (hp : 0 < p) :
    (𝕊).S ((2 * p - 1 : ℕ)) = wittV p ⊔ wittVbar p ∧ Disjoint (wittV p) (wittVbar p) := by
  have hset : {A : Finset (Fin (p + p)) | A.card = 2 * p - 1} =
      (Set.range fun k : Fin p => univ.erase (d k)) ∪ Set.range fun k : Fin p => univ.erase (c k) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range]
    constructor
    · intro hA
      obtain ⟨x, hx⟩ : ∃ x, x ∉ A := by
        by_contra h
        rw [Finset.eq_univ_of_forall fun x => not_not.1 (not_exists.1 h x), Finset.card_univ, Fintype.card_fin] at hA
        omega
      have e : A = univ.erase x := Finset.eq_of_subset_of_card_le
        (fun y hy => Finset.mem_erase.2 ⟨fun h => hx (h ▸ hy), Finset.mem_univ _⟩)
        (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          hA]; omega)
      subst e
      induction x using Fin.addCases with
      | left i => exact Or.inr ⟨i, rfl⟩
      | right i => exact Or.inl ⟨i, rfl⟩
    · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩) <;>
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] <;>
        omega
  refine ⟨?_, ?_⟩
  · rw [symplecticSpinor_S_eq_span, hset, Set.image_union, Submodule.span_union]
    rfl
  · refine (fockBasis (p + p)).linearIndependent.disjoint_span_image ?_
    rw [Set.disjoint_left]
    rintro _ ⟨k, rfl⟩ ⟨k', hk'⟩
    have h : d k ∈ univ.erase (c k') :=
      Finset.mem_erase.2 ⟨fun h => castAdd_ne_natAdd k' k h.symm, Finset.mem_univ _⟩
    rw [show univ.erase (c k') = univ.erase (d k) from hk'] at h
    exact Finset.notMem_erase _ _ h

/-- **[BDeSELS14, Lemma 13]**: the highest weight vector `f†₁f†₃f†₄ ⋯ f†_{2p} I` of `V` (the
printed `f†₁f†₃ ⋯ f†_{2p} I`, read as omitting `f†₂`) has the `𝔰𝔩_p`-weight `(1, 0, …, 0)`. -/
theorem lemma_13_V (hp : 1 < p) (j : Fin p) :
    slPCartan j (fockBasis (p + p) (univ.erase (d ⟨0, by omega⟩))) =
      (if j.val = 0 then 1 else 0 : ℂ) • fockBasis (p + p) (univ.erase (d ⟨0, by omega⟩)) := by
  rw [slPCartan_fockBasis]
  congr 1
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_castAdd,
    Fin.val_natAdd]
  have := j.isLt
  split_ifs <;> first | omega | norm_num

/-- **[BDeSELS14, Lemma 13]**: the highest weight vector `f†₁f†₂ ⋯ f†_{2p−2}f†_{2p} I` of `V̄` has
the `𝔰𝔩_p`-weight `(1, …, 1)`. -/
theorem lemma_13_Vbar (hp : 0 < p) (j : Fin p) :
    slPCartan j (fockBasis (p + p) (univ.erase (c ⟨p - 1, by omega⟩))) =
      (if j.val < p - 1 then 1 else 0 : ℂ) •
        fockBasis (p + p) (univ.erase (c ⟨p - 1, by omega⟩)) := by
  rw [slPCartan_fockBasis]
  congr 1
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_castAdd,
    Fin.val_natAdd]
  have := j.isLt
  split_ifs <;> first | omega | simp_all

/-- **[BDeSELS14, Lemma 14 (i)]**: `f†_{2p}f†_{2p−2} ⋯ f†_{2a+2} I` (`w_A`, `A = evenSet p a`) has
the `𝔰𝔩_p`-weight `(1ᵃ, 0^{p−a−1})`, `a < p`. (The statement prints `f†_{2p}f†_{2p−1} ⋯`; the
proof uses the even indices.) -/
theorem lemma_14_i {a : ℕ} (ha : a < p) (j : Fin p) :
    slPCartan j (fockBasis (p + p) (evenSet p a)) =
      (if j.val < a then 1 else 0 : ℂ) • fockBasis (p + p) (evenSet p a) := by
  rw [slPCartan_fockBasis]
  congr 1
  simp only [castAdd_mem_evenSet, natAdd_mem_evenSet]
  have := j.isLt
  split_ifs <;> first | omega | norm_num

/-- **[BDeSELS14, Lemma 14 (ii)], corrected**: `f†₁f†₃ ⋯ f†_{2(p−b)−1} I` (`v_{p−b}`, `p − b`
factors) has the `𝔰𝔩_p`-weight `(1^{p−b}, 0^{b−1})`, `1 ≤ b ≤ p`. -/
theorem lemma_14_ii {b : ℕ} (hb : 1 ≤ b) (hbp : b ≤ p) (j : Fin p) :
    slPCartan j (spinorVec p (p - b)) = (if j.val < p - b then 1 else 0 : ℂ) • spinorVec p (p - b) := by
  rw [spinorVec, slPCartan_fockBasis]
  congr 1
  simp only [castAdd_mem_oddSet, natAdd_mem_oddSet]
  have := j.isLt
  split_ifs <;> first | omega | norm_num

/-- **[BDeSELS14, Lemma 14 (ii)] as printed fails**: the printed vector `f†₁f†₃ ⋯ f†_{2(p−b)+1} I`
(`v_{p−b+1}`, `p − b + 1` factors) does not have the weight `(1^{p−b}, 0^{b−1})`; e.g. for
`p = b = 2` it is `f†₁ I`, of weight `(1)`, not `(0)`. -/
theorem lemma_14_ii_printed :
    ¬ ∀ p b : ℕ, 1 ≤ b → b ≤ p → ∀ j : Fin p, slPCartan j (spinorVec p (p - b + 1)) =
      (if j.val < p - b then 1 else 0 : ℂ) • spinorVec p (p - b + 1) := by
  intro h
  have e := h 2 2 (by norm_num) le_rfl ⟨0, by norm_num⟩
  rw [spinorVec, slPCartan_fockBasis] at e
  simp only [castAdd_mem_oddSet, natAdd_mem_oddSet] at e
  norm_num at e
  exact (fockBasis _).ne_zero _ e

variable (p) in
/-- **The vector `α = f†_{2p}f†_{2p−2} ⋯ f†_{2a+2}f†₁f†₃ ⋯ f†_{2(p−b)−1} I`** of
[BDeSELS14, Lemmas 15–16] (with the corrected odd range of Lemma 14 (ii)). -/
def cartanVec (a b : ℕ) : FockSpace (p + p) := fockBasis (p + p) (evenSet p a ∪ oddSet p (p - b))

/-- **[BDeSELS14, Lemma 15]**: for `a < p`, `1 ≤ b ≤ p`, `α` has the `𝔰𝔩_p`-weight
`(1ᵃ, 0^{p−a−1}) + (1^{p−b}, 0^{b−1})` (the sum of the weights of Lemma 14; the three cases
`a + b <, =, > p` of the paper), and the positive root vectors of `𝔰𝔩_p(ℂ)` (the `Lⱼ − Lₖ`, `j < k`)
kill it. -/
theorem lemma_15 {a b : ℕ} (ha : a < p) (hb : 1 ≤ b) (hbp : b ≤ p) :
    (∀ j : Fin p, slPCartan j (cartanVec p a b) =
      ((if j.val < a then 1 else 0) + (if j.val < p - b then 1 else 0) : ℂ) • cartanVec p a b) ∧
    ∀ j k : Fin p, j < k → (𝔚).spRootDiff j k (cartanVec p a b) = 0 := by
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · rw [cartanVec, slPCartan_fockBasis]
    congr 1
    simp only [Finset.mem_union, castAdd_mem_evenSet, natAdd_mem_evenSet, castAdd_mem_oddSet,
      natAdd_mem_oddSet]
    have := j.isLt
    split_ifs <;> first | omega | norm_num
  · have hjk' : j.val < k.val := hjk
    simp only [cartanVec, GrassmannDualPair.spRootDiff, fockWitt_f, fockWitt_fp,
      LinearMap.add_apply]
    rw [create_mul_annihilate_eq_zero, annihilate_mul_create_eq_zero, add_zero]
    · by_cases h : j.val < p - b
      · exact Or.inl (by simp only [Finset.mem_union, castAdd_mem_oddSet]; exact Or.inr h)
      · refine Or.inr ⟨?_, fun e => hjk.ne (Fin.castAdd_injective _ _ e).symm⟩
        simp only [Finset.mem_union, castAdd_mem_evenSet, castAdd_mem_oddSet]
        omega
    · by_cases h : a ≤ j.val
      · refine Or.inr ⟨?_, fun e => hjk.ne (Fin.natAdd_injective _ _ e).symm⟩
        simp only [Finset.mem_union, natAdd_mem_evenSet]
        exact Or.inl (by omega)
      · left
        simp only [Finset.mem_union, natAdd_mem_evenSet, natAdd_mem_oddSet]
        omega

variable (p) in
/-- A subspace invariant under `𝔰𝔩_p(ℂ) ⊂ 𝔰𝔭_{2p}(ℂ)` (§4.2): under the `H_j^sl` and the root
vectors of the `Lⱼ − Lₖ`. -/
def IsSlInvariant (U : Submodule ℂ (FockSpace (p + p))) : Prop :=
  (∀ j, ∀ x ∈ U, slPCartan j x ∈ U) ∧ ∀ j k : Fin p, j ≠ k → ∀ x ∈ U, (𝔚).spRootDiff j k x ∈ U

variable (p) in
/-- **The `𝔰𝔩_p(ℂ)`-module generated by `v`**. -/
def slSpan (v : FockSpace (p + p)) : Submodule ℂ (FockSpace (p + p)) :=
  sInf {U | IsSlInvariant p U ∧ v ∈ U}

private theorem IsSpInvariant.isSlInvariant {U : Submodule ℂ (FockSpace (p + p))}
    (h : IsSpInvariant p U) : IsSlInvariant p U :=
  ⟨fun j x hx => U.sub_mem (h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))))) x hx)
      (h _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))))) x hx),
    fun j k hjk x hx => h _ (Or.inl (Or.inl (Or.inr ⟨j, k, hjk, rfl⟩))) x hx⟩

/-- **`S^{2p−r}_r = S^{2p−r} ∩ ker Q`** [BDeSELS14, Lemma 16], from the mirror description of the
cells (`swap_cell`). -/
theorem cell_eq_ker_Q_inf_S {r : ℕ} (hr : r ≤ p) :
    (𝕊).cell r (p - r) = LinearMap.ker (𝕊).Q ⊓ (𝕊).S ((2 * p - r : ℕ)) := by
  have e := (𝕊).swap_cell (s := r) (k := 0) hr (Nat.zero_le _)
  rw [symplecticSpinor_p, Nat.sub_zero] at e
  rw [← e, GradedSlTwo.cell_zero, GradedSlTwo.swap_P, GradedSlTwo.swap_S, symplecticSpinor_p,
    Nat.cast_sub (by omega : r ≤ 2 * p)]
  push_cast
  rfl

/-- **[BDeSELS14, Lemma 16]**: for `a + b = r ≤ p`, `α ∈ S^{2p−r} ∩ ker Q = S^{2p−r}_r`, and the
`𝔰𝔩_p(ℂ)`-module it generates (`Λᵃ V ⊠ Λᵇ V̄`) lies in `S^{2p−r}_r`. -/
theorem lemma_16 {a b : ℕ} (hab : a + b ≤ p) :
    cartanVec p a b ∈ (𝕊).S ((2 * p - (a + b) : ℕ)) ∧ (𝕊).Q (cartanVec p a b) = 0 ∧
      cartanVec p a b ∈ (𝕊).cell (a + b) (p - (a + b)) ∧
      slSpan p (cartanVec p a b) ≤ (𝕊).cell (a + b) (p - (a + b)) := by
  have hS : cartanVec p a b ∈ (𝕊).S ((2 * p - (a + b) : ℕ)) := by
    refine fockBasis_mem_S ?_
    rw [Finset.card_union_of_disjoint, card_evenSet (by omega), card_oddSet (by omega)]
    · omega
    · rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [evenSet, oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have hQ : (𝕊).Q (cartanVec p a b) = 0 := by
    refine sympQ_fockBasis_eq_zero fun j => ?_
    simp only [Finset.mem_union, castAdd_mem_evenSet, castAdd_mem_oddSet, natAdd_mem_evenSet,
      natAdd_mem_oddSet]
    omega
  have hcell : cartanVec p a b ∈ (𝕊).cell (a + b) (p - (a + b)) := by
    rw [cell_eq_ker_Q_inf_S hab]
    exact Submodule.mem_inf.2 ⟨hQ, hS⟩
  refine ⟨hS, hQ, hcell, sInf_le ⟨(cell_isSpInvariant _ _).isSlInvariant, hcell⟩⟩

/-- `α` for `b = 0`, `f†_{2p} ⋯ f†_{2r+2}f†₁f†₃ ⋯ f†_{2p−1} I`, is a highest weight vector of
`𝔰𝔭_{2p}(ℂ)` of weight `(1ʳ, 0^{p−r})` [BDeSELS14, after Lemma 16]. -/
theorem cartanVec_isSpHighestWeight (r : ℕ) :
    IsSpHighestWeight p (cartanVec p r 0) (spHighestWeight p r) := by
  have mc : ∀ j : Fin p, c j ∈ evenSet p r ∪ oddSet p (p - 0) := fun j => by
    simp only [Finset.mem_union, castAdd_mem_oddSet]
    exact Or.inr (by omega)
  have md : ∀ j : Fin p, d j ∈ evenSet p r ∪ oddSet p (p - 0) ↔ r ≤ j.val := fun j => by
    simp only [Finset.mem_union, natAdd_mem_evenSet, natAdd_mem_oddSet]
    omega
  refine ⟨(fockBasis (p + p)).ne_zero _, spCartan_eq_of_weight fun j => ?_, fun g hg => ?_⟩
  · simp only [mc, md, spHighestWeight, ↓reduceIte]
    split_ifs <;> first | omega | norm_num
  · refine spRaising_fockBasis_eq_zero (fun j => Or.inr (mc j))
      (fun j k hjk => ⟨?_, Or.inl (mc j)⟩) (fun j k hjk => ⟨Or.inl (mc k), Or.inr (mc j)⟩) hg
    have : j.val < k.val := hjk
    rw [md, md]
    omega

/-- **[BDeSELS14, Lemma 17]**, under the hypothesis: the `𝔰𝔭_{2p}(ℂ)`-module `M` generated by
`α = f†_{2p} ⋯ f†_{2r+2}f†₁f†₃ ⋯ f†_{2p−1} I` has `dim M = dim S^{2p−r}_r`, whence
`M = S^{2p−r}_r`. -/
theorem lemma_17 (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    finrank ℂ (spSpan p (cartanVec p r 0)) = finrank ℂ ((𝕊).cell r (p - r)) ∧
      spSpan p (cartanVec p r 0) = (𝕊).cell r (p - r) := by
  have hd : finrank ℂ (spSpan p (cartanVec p r 0)) = finrank ℂ ((𝕊).cell r (p - r)) := by
    have h1 := (H _ _ (cartanVec_isSpHighestWeight r)).2
    rw [spWeylDim_spHighestWeight_eq_choose_sub_choose hr,
      ← finrank_symplecticSpinor_cell_rat (k := p - r) (by omega)] at h1
    exact_mod_cast h1
  have hmem := (lemma_16 (a := r) (b := 0) (by omega)).2.2.1
  rw [add_zero] at hmem
  exact ⟨hd, Submodule.eq_of_le_of_finrank_eq (spSpan_le (cell_isSpInvariant _ _) hmem) hd⟩

/-! ## Lemma 7 (ii) as printed -/

private theorem create_fockBasis_eq {j : Fin n} {A : Finset (Fin n)} (hj : j ∉ A) :
    ∃ ε : ℂ, ε ≠ 0 ∧ fockCreate j (fockBasis n A) = ε • fockBasis n (insert j A) := by
  obtain ⟨σ, hσ⟩ := fockCreate_fockBasis_of_not_mem hj
  refine ⟨((σ : ℤ) : ℂ), ?_, ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num
  · rw [hσ, Units.smul_def, Int.cast_smul_eq_zsmul]

private theorem create_sympQ_vacuum_ne_zero (hp : 2 ≤ p) :
    fockCreate (d ⟨0, by omega⟩) ((𝔚).sympQ (fockBasis (p + p) ∅)) ≠ 0 := by
  set j0 : Fin p := ⟨0, by omega⟩
  set j1 : Fin p := ⟨1, by omega⟩
  have h01 : j0 ≠ j1 := fun h => by simp [j0, j1, Fin.ext_iff] at h
  set B : Finset (Fin (p + p)) := insert (d j0) (insert (c j1) (insert (d j1) ∅))
  have hT : ∀ j : Fin p, j ≠ j0 → ∃ ε : ℂ, ε ≠ 0 ∧
      fockCreate (d j0) ((fockCreate (c j) * fockCreate (d j)) (fockBasis (p + p) ∅)) =
        ε • fockBasis (p + p) (insert (d j0) (insert (c j) (insert (d j) ∅))) := by
    intro j hj
    obtain ⟨e1, h1, E1⟩ := create_fockBasis_eq (j := d j) (A := ∅) (Finset.notMem_empty _)
    obtain ⟨e2, h2, E2⟩ := create_fockBasis_eq (j := c j) (A := insert (d j) ∅) (by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
      exact castAdd_ne_natAdd j j)
    obtain ⟨e3, h3, E3⟩ := create_fockBasis_eq (j := d j0)
      (A := insert (c j) (insert (d j) ∅)) (by
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false, not_or]
        exact ⟨fun e => castAdd_ne_natAdd j j0 e.symm,
          fun e => hj (Fin.natAdd_injective _ _ e).symm⟩)
    refine ⟨e1 * e2 * e3, mul_ne_zero (mul_ne_zero h1 h2) h3, ?_⟩
    rw [mul_apply_eq_comp, E1, map_smul, E2, map_smul, map_smul, E3, smul_smul, smul_smul]
  have hT0 : fockCreate (d j0) ((fockCreate (c j0) * fockCreate (d j0)) (fockBasis (p + p) ∅)) =
      0 := by
    obtain ⟨e1, -, E1⟩ := create_fockBasis_eq (j := d j0) (A := ∅) (Finset.notMem_empty _)
    obtain ⟨e2, -, E2⟩ := create_fockBasis_eq (j := c j0) (A := insert (d j0) ∅) (by
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false]
      exact castAdd_ne_natAdd j0 j0)
    rw [mul_apply_eq_comp, E1, map_smul, E2, map_smul, map_smul,
      fockCreate_fockBasis_of_mem (by simp), smul_zero, smul_zero]
  intro h
  have e := congrArg (fun x => (fockBasis (p + p)).repr x B) h
  simp only [GrassmannDualPair.sympQ, fockWitt_fp, LinearMap.sum_apply, map_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at e
  rw [Finset.sum_eq_single j1] at e
  · obtain ⟨ε, hε, E⟩ := hT j1 h01.symm
    rw [E, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at e
    exact hε e
  · intro j _ hj
    by_cases hj0 : j = j0
    · rw [hj0, hT0, map_zero, Finsupp.zero_apply]
    · obtain ⟨ε, -, E⟩ := hT j hj0
      have hSB : insert (d j0) (insert (c j) (insert (d j) (∅ : Finset (Fin (p + p))))) ≠ B := by
        intro hB
        have : c j1 ∈ insert (d j0) (insert (c j) (insert (d j) (∅ : Finset (Fin (p + p))))) := by
          rw [hB]; simp [B]
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at this
        rcases this with h' | h' | h'
        · exact castAdd_ne_natAdd j1 j0 h'
        · exact hj (Fin.castAdd_injective _ _ h').symm
        · exact castAdd_ne_natAdd j1 j h'
      rw [E, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne hSB.symm,
        smul_zero]
  · intro h'; exact absurd (Finset.mem_univ j1) h'

/-- **[BDeSELS14, Lemma 7 (ii)] as printed fails** for `p ≥ 2`: `[Q², 𝔣₁] ≠ 0` in the spinor space;
indeed `[Q², 𝔣₁] I = 2[Q, 𝔣₁] Q I = −2 f†₂ Q I ≠ 0` (`sympQ_sq_comm_f`). -/
theorem lemma_7_ii_printed (hp : 2 ≤ p) :
    (𝔚).sympQ * (𝔚).sympQ * (𝔚).f (c ⟨0, by omega⟩) -
      (𝔚).f (c ⟨0, by omega⟩) * ((𝔚).sympQ * (𝔚).sympQ) ≠ 0 := by
  intro h
  rw [(𝔚).sympQ_sq_comm_f, GrassmannDualPair.sympQComm_castAdd] at h
  have h1 := LinearMap.congr_fun h (fockBasis (p + p) ∅)
  rw [LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.neg_apply, LinearMap.zero_apply,
    smul_eq_zero, neg_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact two_ne_zero h1
  · exact create_sympQ_vacuum_ne_zero hp h1

/-! ## Proposition 10 and Lemmas 8–11 in the spinor space -/

private theorem fockCreate_hyps (j : Fin (p + p)) :
    fockCreate j * (𝕊).Q = (𝕊).Q * fockCreate j ∧
      (𝕊).β * fockCreate j - fockCreate j * (𝕊).β = fockCreate j ∧
      ∀ y, (𝕊).P y = 0 → (𝕊).P ((𝕊).P (fockCreate j y)) = 0 := by
  refine ⟨((𝔚).sympQ_commute_fp j).symm, ?_, fun y hy => ?_⟩
  · change (𝔚).spinEuler * (𝔚).fp j - (𝔚).fp j * (𝔚).spinEuler = (𝔚).fp j
    rw [(𝔚).spinEuler_mul_fp]; abel
  · have := LinearMap.congr_fun ((𝔚).sympP_sq_comm_fp j) y
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp] at this
    change (𝔚).sympP y = 0 at hy
    simp only [hy, map_zero, smul_zero, sub_zero] at this
    exact this

private theorem fockAnnihilate_hyps (j : Fin (p + p)) :
    fockAnnihilate j * (𝕊).P = (𝕊).P * fockAnnihilate j ∧
      (𝕊).β * fockAnnihilate j - fockAnnihilate j * (𝕊).β = -fockAnnihilate j ∧
      ∀ y, (𝕊).Q y = 0 → (𝕊).Q ((𝕊).Q (fockAnnihilate j y)) = 0 := by
  refine ⟨((𝔚).sympP_commute_f j).symm, ?_, fun y hy => ?_⟩
  · change (𝔚).spinEuler * (𝔚).f j - (𝔚).f j * (𝔚).spinEuler = -(𝔚).f j
    rw [(𝔚).spinEuler_mul_f]; abel
  · have := LinearMap.congr_fun ((𝔚).sympQ_sq_comm_f j) y
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp] at this
    change (𝔚).sympQ y = 0 at hy
    simp only [hy, map_zero, smul_zero, sub_zero] at this
    exact this

/-- **[BDeSELS14, Proposition 10 (i)]** in the spinor space: `𝔣ⱼ† : S^{s+2k}_s →
S^{s+2k+1}_{s−1} ⊕ S^{s+2k+1}_{s+1}`, through `[Q, 𝔣ⱼ†] = 0` (Lemma 7 (i)), `[β, 𝔣ⱼ†] = 𝔣ⱼ†` and
`[P², 𝔣ⱼ†] = 2[P, 𝔣ⱼ†]P` (Lemma 7 (ii), corrected). -/
theorem fockCreate_mem_cells (j : Fin (p + p)) {s k : ℕ} {x : FockSpace (p + p)}
    (hx : x ∈ (𝕊).cell s k) :
    ∃ u v, u ∈ (𝕊).cell (s - 1) (k + 1) ∧ (s = 0 → u = 0) ∧ v ∈ (𝕊).cell (s + 1) k ∧
      fockCreate j x = u + v :=
  (𝕊).raising_decomp (fockCreate_hyps j).1 (fockCreate_hyps j).2.1 (fockCreate_hyps j).2.2 hx

/-- **[BDeSELS14, Proposition 10 (ii)]** in the spinor space: `𝔣ⱼ : S^{s+2k}_s →
S^{s+2k−1}_{s−1} ⊕ S^{s+2k−1}_{s+1}`. -/
theorem fockAnnihilate_mem_cells (j : Fin (p + p)) {s k : ℕ} {x : FockSpace (p + p)}
    (hx : x ∈ (𝕊).cell s k) :
    ∃ u v, u ∈ (𝕊).cell (s - 1) k ∧ (s = 0 → u = 0) ∧ v ∈ (𝕊).cell (s + 1) (k - 1) ∧
      (k = 0 → v = 0) ∧ fockAnnihilate j x = u + v :=
  (𝕊).lowering_decomp (fockAnnihilate_hyps j).1 (fockAnnihilate_hyps j).2.1
    (fockAnnihilate_hyps j).2.2 hx

/-- `𝔣ⱼ†` shifts the rows of the triangular scheme by one (Proposition 10). -/
theorem shiftsRows_fockCreate (j : Fin (p + p)) : (𝕊).ShiftsRows (fockCreate j) :=
  (𝕊).shiftsRows_of_raising (fockCreate_hyps j).1 (fockCreate_hyps j).2.1 (fockCreate_hyps j).2.2

/-- `𝔣ⱼ` shifts the rows of the triangular scheme by one (Proposition 10). -/
theorem shiftsRows_fockAnnihilate (j : Fin (p + p)) : (𝕊).ShiftsRows (fockAnnihilate j) :=
  (𝕊).shiftsRows_of_lowering (fockAnnihilate_hyps j).1 (fockAnnihilate_hyps j).2.1
    (fockAnnihilate_hyps j).2.2

/-- **[BDeSELS14, Proposition 11 and Corollary 3]** for `𝔣ⱼ†`, `s ≥ 1`, `s + k ≤ p`: the component
of `𝔣ⱼ† x ∈ S^{s+2k+1}_{s−1}` is `(1/γ) Q^{k+1}P^{k+1}𝔣ⱼ† x`, `γ = ∏_{i ≤ k} α_{s−1}^i`, the rest
lies in `S^{s+2k+1}_{s+1}`. -/
theorem fockCreate_component (j : Fin (p + p)) {s k : ℕ} (hs : 1 ≤ s) (hsk : s + k ≤ p)
    {x : FockSpace (p + p)} (hx : x ∈ (𝕊).cell s k) :
    (∏ i ∈ range (k + 1), (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).Q ^ (k + 1)) (((𝕊).P ^ (k + 1)) (fockCreate j x)) ∈ (𝕊).cell (s - 1) (k + 1) ∧
      fockCreate j x - (∏ i ∈ range (k + 1), (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).Q ^ (k + 1)) (((𝕊).P ^ (k + 1)) (fockCreate j x)) ∈ (𝕊).cell (s + 1) k :=
  (𝕊).raising_component (fockCreate_hyps j).1 (fockCreate_hyps j).2.1 (fockCreate_hyps j).2.2 hs
    hsk hx

/-- **[BDeSELS14, Proposition 11 and Corollary 3]** for `𝔣ⱼ`, `s ≥ 1`, `s + k ≤ p`: the component
of `𝔣ⱼ x ∈ S^{s+2k−1}_{s−1}` is `(1/γ) QᵏPᵏ𝔣ⱼ x`, `γ = ∏_{i<k} α_{s−1}^i`, the rest lies in
`S^{s+2k−1}_{s+1}`. -/
theorem fockAnnihilate_component (j : Fin (p + p)) {s k : ℕ} (hs : 1 ≤ s) (hsk : s + k ≤ p)
    {x : FockSpace (p + p)} (hx : x ∈ (𝕊).cell s k) :
    (∏ i ∈ range k, (𝕊).alpha (s - 1) i)⁻¹ • ((𝕊).Q ^ k) (((𝕊).P ^ k) (fockAnnihilate j x)) ∈
        (𝕊).cell (s - 1) k ∧
      fockAnnihilate j x - (∏ i ∈ range k, (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).Q ^ k) (((𝕊).P ^ k) (fockAnnihilate j x)) ∈ (𝕊).cell (s + 1) (k - 1) :=
  (𝕊).lowering_component (fockAnnihilate_hyps j).1 (fockAnnihilate_hyps j).2.1
    (fockAnnihilate_hyps j).2.2 hs hsk hx

/-- **[BDeSELS14, Proposition 11 and Corollary 3]** for `𝔣ⱼ†` on the cells of `S^{2p−r}`: on the
mirrored cell `P^k(ker Q ∩ S^{2p−s}) = S^{2p−s−2k}_s` (`GradedSlTwo.swap_cell`), `s ≥ 1`,
`s + k ≤ p`, the component of `𝔣ⱼ† x` in `S^{2p−s−2k+1}_{s−1}` is `(1/γ) PᵏQᵏ𝔣ⱼ† x`,
`γ = ∏_{i<k} α_{s−1}^i`, the rest lies in `S^{2p−s−2k+1}_{s+1}`. -/
theorem fockCreate_component_swap (j : Fin (p + p)) {s k : ℕ} (hs : 1 ≤ s) (hsk : s + k ≤ p)
    {x : FockSpace (p + p)} (hx : x ∈ (𝕊).swap.cell s k) :
    (∏ i ∈ range k, (𝕊).alpha (s - 1) i)⁻¹ • ((𝕊).P ^ k) (((𝕊).Q ^ k) (fockCreate j x)) ∈
        (𝕊).swap.cell (s - 1) k ∧
      fockCreate j x - (∏ i ∈ range k, (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).P ^ k) (((𝕊).Q ^ k) (fockCreate j x)) ∈ (𝕊).swap.cell (s + 1) (k - 1) := by
  refine (𝕊).swap.lowering_component (fockCreate_hyps j).1 ?_ (fockCreate_hyps j).2.2 hs hsk hx
  change (((2 * p : ℕ) : ℂ) • 1 - (𝕊).β) * fockCreate j - fockCreate j *
    (((2 * p : ℕ) : ℂ) • 1 - (𝕊).β) = -fockCreate j
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    show ∀ (a : ℂ) (B G : Module.End ℂ (FockSpace (p + p))), a • G - B * G - (a • G - G * B) =
      -(B * G - G * B) from fun _ _ _ => by abel, (fockCreate_hyps j).2.1]

/-- **[BDeSELS14, Proposition 11 and Corollary 3]** for `𝔣ⱼ` on the cells of `S^{2p−r}`: on the
mirrored cell `S^{2p−s−2k}_s`, `s ≥ 1`, `s + k ≤ p`, the component of `𝔣ⱼ x` in
`S^{2p−s−2k−1}_{s−1}` is `(1/γ) P^{k+1}Q^{k+1}𝔣ⱼ x`, `γ = ∏_{i ≤ k} α_{s−1}^i`, the rest lies in
`S^{2p−s−2k−1}_{s+1}`. -/
theorem fockAnnihilate_component_swap (j : Fin (p + p)) {s k : ℕ} (hs : 1 ≤ s) (hsk : s + k ≤ p)
    {x : FockSpace (p + p)} (hx : x ∈ (𝕊).swap.cell s k) :
    (∏ i ∈ range (k + 1), (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).P ^ (k + 1)) (((𝕊).Q ^ (k + 1)) (fockAnnihilate j x)) ∈ (𝕊).swap.cell (s - 1) (k + 1) ∧
      fockAnnihilate j x - (∏ i ∈ range (k + 1), (𝕊).alpha (s - 1) i)⁻¹ •
        ((𝕊).P ^ (k + 1)) (((𝕊).Q ^ (k + 1)) (fockAnnihilate j x)) ∈ (𝕊).swap.cell (s + 1) k := by
  refine (𝕊).swap.raising_component (fockAnnihilate_hyps j).1 ?_ (fockAnnihilate_hyps j).2.2 hs
    hsk hx
  change (((2 * p : ℕ) : ℂ) • 1 - (𝕊).β) * fockAnnihilate j - fockAnnihilate j *
    (((2 * p : ℕ) : ℂ) • 1 - (𝕊).β) = fockAnnihilate j
  rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    show ∀ (a : ℂ) (B G : Module.End ℂ (FockSpace (p + p))), a • G - B * G - (a • G - G * B) =
      -(B * G - G * B) from fun _ _ _ => by abel, (fockAnnihilate_hyps j).2.1, neg_neg]

/-- **[BDeSELS14, Lemmas 8–11 (i)–(iii)]** for two row-shifting operators of `S` (the Witt vectors,
`shiftsRows_fockCreate`, `shiftsRows_fockAnnihilate`) with `FG + GF = c`:
`F₋G₋ + G₋F₋ = 0`, `F₊G₊ + G₊F₊ = 0`, `F₋G₊ + F₊G₋ + G₋F₊ + G₊F₋ = c`. -/
theorem parts_anticomm {F G : Module.End ℂ (FockSpace (p + p))} (hF : (𝕊).ShiftsRows F)
    (hG : (𝕊).ShiftsRows G) {a : ℂ} (h : F * G + G * F = a • 1) :
    (𝕊).lowPart F * (𝕊).lowPart G + (𝕊).lowPart G * (𝕊).lowPart F = 0 ∧
      (𝕊).highPart F * (𝕊).highPart G + (𝕊).highPart G * (𝕊).highPart F = 0 ∧
      (𝕊).lowPart F * (𝕊).highPart G + (𝕊).highPart F * (𝕊).lowPart G +
        (𝕊).lowPart G * (𝕊).highPart F + (𝕊).highPart G * (𝕊).lowPart F = a • 1 :=
  ⟨(𝕊).lowPart_anticomm hF hG h, (𝕊).highPart_anticomm hF hG h,
    (𝕊).lowPart_highPart_anticomm hF hG h⟩

/-- **[BDeSELS14, Lemmas 8–9 (iv)–(vi)]**: for a row-shifting `F` with `F² = 0` (`𝔣ⱼ`, `𝔣ⱼ†`),
`F₋² = 0`, `F₊² = 0` and `F₊F₋ + F₋F₊ = 0`. -/
theorem parts_sq {F : Module.End ℂ (FockSpace (p + p))} (hF : (𝕊).ShiftsRows F) (h : F * F = 0) :
    (𝕊).lowPart F * (𝕊).lowPart F = 0 ∧ (𝕊).highPart F * (𝕊).highPart F = 0 ∧
      (𝕊).highPart F * (𝕊).lowPart F + (𝕊).lowPart F * (𝕊).highPart F = 0 := by
  have h' : F * F + F * F = (0 : ℂ) • 1 := by rw [h, add_zero, zero_smul]
  obtain ⟨h1, h2, h3⟩ := parts_anticomm hF hF h'
  have two : ∀ x : Module.End ℂ (FockSpace (p + p)), x + x = 0 → x = 0 := fun x hx => by
    rw [← two_smul ℂ x, smul_eq_zero] at hx; exact hx.resolve_left two_ne_zero
  refine ⟨two _ h1, two _ h2, two _ ?_⟩
  rw [zero_smul] at h3
  rw [← h3]; abel

/-! ## The triangular schemes for `p = 1, 2` (pp. 22–23) -/

/-- **[BDeSELS14, p. 22]**, `p = 1`: `dim S⁰₀ = 1`, `dim S¹₁ = 2`, `dim S²₀ = 1`. -/
theorem finrank_cell_p_one :
    finrank ℂ ((symplecticSpinor 1).cell 0 0) = 1 ∧ finrank ℂ ((symplecticSpinor 1).cell 1 0) = 2 ∧
      finrank ℂ ((symplecticSpinor 1).cell 0 1) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [finrank_symplecticSpinor_cell (by norm_num)] <;> decide

/-- **[BDeSELS14, p. 23]**, `p = 2`: `dim S⁰₀ = dim S²₀ = dim S⁴₀ = 1`, `dim S¹₁ = dim S³₁ = 4`,
`dim S²₂ = 5`. -/
theorem finrank_cell_p_two :
    finrank ℂ ((symplecticSpinor 2).cell 0 0) = 1 ∧ finrank ℂ ((symplecticSpinor 2).cell 0 1) = 1 ∧
      finrank ℂ ((symplecticSpinor 2).cell 0 2) = 1 ∧
      finrank ℂ ((symplecticSpinor 2).cell 1 0) = 4 ∧
      finrank ℂ ((symplecticSpinor 2).cell 1 1) = 4 ∧
      finrank ℂ ((symplecticSpinor 2).cell 2 0) = 5 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [finrank_symplecticSpinor_cell (by norm_num)] <;> decide

end CliffordAnalysis
