/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.SymplecticSpinorCells

/-!
# The vector representation `V_c = W ⊕ W†` of `𝔰𝔭_{2p}(ℂ)`

[BDeSELS17, Lemma 4]: `V_c = ℂ^{4p}` is, as a module of `SO_Q(V) ≅ Sp(p)`, two copies of the
defining representation `(1)_s`: `V_c = W ⊕ W†`, the eigenspaces of the complex structure, with
`W† ≅ S^1_1` and `W ≅ S^{2p−1}_1`. In the Fock model `S = Λ ℂ^{2p}` of
`Quaternionic/SymplecticSpinorCells.lean` (`𝔣ₖ ↦ aₖ`, `𝔣ₖ† ↦ a†ₖ`):

* `V_c` is realized as the complex vectors `fockVector v = ∑ vₚ γₚ`, `v ∈ ℂ^{2·2p}`, acting on
  the Fock space; `fockVector v = ∑ⱼ (v₀ⱼ + i v₁ⱼ) a†ⱼ + ∑ⱼ (i v₁ⱼ − v₀ⱼ) aⱼ`
  (`fockVector_eq_sum`). `W` and `W†` are the spans of the annihilations and of the creations
  (`fockAnnihilateSpan`, `fockCreateSpan`), the images of the eigenspaces of the standard complex
  structure `J₀` for `i` and `−i` (`image_fockVector_complexStructureSpace_I`,
  `image_fockVector_complexStructureSpace_neg_I`); they are independent
  (`disjoint_fockAnnihilateSpan_fockCreateSpan`), of dimension `2p` each, the `a†ₖ` and the `aₖ`
  being linearly independent (`linearIndependent_fockCreate`, `linearIndependent_fockAnnihilate`,
  `finrank_fockCreateSpan`, `finrank_fockAnnihilateSpan`), and together make up all vectors
  (`range_fockVector`).
* `𝔰𝔭_{2p}(ℂ)` acts on vectors by the commutator, and each basis bivector of §4.2 maps `W†` and `W`
  into themselves (`comm_mem_fockCreateSpan`, `comm_mem_fockAnnihilateSpan`).
* Every basis bivector kills the vacuum `1` and the top vector `Ω = w_{1 ⋯ 2p}`
  (`spGen_apply_one`, `spGen_apply_top`), so `X ↦ X 1` and `X ↦ X Ω` intertwine the commutator
  action with the action on spinors (`comm_apply_one`, `comm_apply_top`); they are injective on
  `W†`, resp. `W` (`eq_zero_of_apply_one`, `eq_zero_of_apply_top`) and map them onto the cells
  `S^1_1` and `S^{2p−1}_1` (`map_apply_one_fockCreateSpan`, `map_apply_top_fockAnnihilateSpan`):
  the linear isomorphisms `fockCreateSpanEquiv`, `fockAnnihilateSpanEquiv` (through
  `injective_applyₗ_domRestrict`), carrying the commutator to the action
  (`fockCreateSpanEquiv_comm`, `fockAnnihilateSpanEquiv_comm`).
* Both cells are the defining representation: under the hypothesis `SpHighestWeightTheory p`
  they are irreducible with highest weight `(1, 0, …, 0)` (`cell_one_zero_isDefining`,
  `cell_one_top_isDefining`); **Lemma 4** collects the statements (`complexVectors_eq_two_defining`).

Departures: the group `SO_Q(V) ≅ Sp(p)` is replaced by its complexified Lie algebra
`𝔰𝔭_{2p}(ℂ)` through the basis of [BDeSELS14, §4.2], acting on vectors by the commutator
(the derivative of the spin action `v ↦ s v s⁻¹`); the paper's `I` is read as the standard
complex structure `J₀` of `ℂ^{2·2p}`, whose `i`-eigenspace is the vacuum's annihilator, so that
`W` (eigenvalue `−i` in the paper, `+i` for `J₀`) is spanned by the `aⱼ`; "`≅ (1)_s`" is read as
irreducible with highest weight `(1, 0, …, 0)` under `SpHighestWeightTheory p`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Module ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## `W` and `W†` -/

variable (n) in
/-- **`W†`** [BDeSELS17, Lemma 4]: the span of the creation operators `a†ₖ`. -/
def fockCreateSpan : Submodule ℂ (Module.End ℂ (FockSpace n)) :=
  Submodule.span ℂ (Set.range fockCreate)

variable (n) in
/-- **`W`** [BDeSELS17, Lemma 4]: the span of the annihilation operators `aₖ`. -/
def fockAnnihilateSpan : Submodule ℂ (Module.End ℂ (FockSpace n)) :=
  Submodule.span ℂ (Set.range fockAnnihilate)

private theorem fockAnnihilate_one (j : Fin n) : fockAnnihilate j (1 : FockSpace n) = 0 := by
  simp [fockAnnihilate]

private theorem fockCreate_top (j : Fin n) : fockCreate j (fockBasis n univ) = 0 :=
  fockCreate_fockBasis_of_mem (Finset.mem_univ j)

private theorem fockCreate_one (j : Fin n) : fockCreate j (1 : FockSpace n) = fockBasis n {j} := by
  rw [fockBasis_singleton]
  simp [fockCreate]

/-- `aⱼ a†ₖ ξ = δⱼₖ ξ` on a vector killed by every annihilation. -/
private theorem annihilate_mul_create_of_vac {ξ : FockSpace n}
    (h : ∀ y, fockAnnihilate y ξ = 0) (y x : Fin n) :
    (fockAnnihilate y * fockCreate x) ξ = if y = x then ξ else 0 := by
  have e := LinearMap.congr_fun (fockAnnihilate_create_add y x) ξ
  rw [LinearMap.add_apply, mul_apply_eq_comp (fockCreate x), h, map_zero, add_zero] at e
  rw [e]
  split_ifs <;> simp

private theorem create_mul_annihilate_of_vac {ξ : FockSpace n}
    (h : ∀ y, fockAnnihilate y ξ = 0) (x y : Fin n) : (fockCreate x * fockAnnihilate y) ξ = 0 := by
  rw [mul_apply_eq_comp, h, map_zero]

/-- `a†ₓ a_y ξ = δ_{yx} ξ` on a vector killed by every creation. -/
private theorem create_mul_annihilate_of_top {ξ : FockSpace n}
    (h : ∀ x, fockCreate x ξ = 0) (x y : Fin n) :
    (fockCreate x * fockAnnihilate y) ξ = if y = x then ξ else 0 := by
  have e := LinearMap.congr_fun (fockAnnihilate_create_add y x) ξ
  rw [LinearMap.add_apply, mul_apply_eq_comp (fockAnnihilate y), h, map_zero, zero_add] at e
  rw [e]
  split_ifs <;> simp

private theorem annihilate_mul_create_of_top {ξ : FockSpace n}
    (h : ∀ x, fockCreate x ξ = 0) (y x : Fin n) : (fockAnnihilate y * fockCreate x) ξ = 0 := by
  rw [mul_apply_eq_comp, h, map_zero]

/-- `aⱼ (∑ₖ cₖ a†ₖ) 1 = cⱼ`. -/
private theorem annihilate_sum_create_one (c : Fin n → ℂ) (j : Fin n) :
    fockAnnihilate j ((∑ k, c k • fockCreate k) (1 : FockSpace n)) = c j • (1 : FockSpace n) := by
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp,
    annihilate_mul_create_of_vac fockAnnihilate_one, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- `a†ⱼ (∑ₖ cₖ aₖ) Ω = cⱼ Ω`. -/
private theorem create_sum_annihilate_top (c : Fin n → ℂ) (j : Fin n) :
    fockCreate j ((∑ k, c k • fockAnnihilate k) (fockBasis n univ)) = c j • fockBasis n univ := by
  rw [LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smul_apply, map_smul, ← mul_apply_eq_comp,
    create_mul_annihilate_of_top fockCreate_top, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- **`X ↦ X 1` is injective on `W†`**: `∑ₖ cₖ a†ₖ 1 = 0` forces every `cₖ = 0`. -/
theorem eq_zero_of_apply_one {X : Module.End ℂ (FockSpace n)} (hX : X ∈ fockCreateSpan n)
    (h0 : X 1 = 0) : X = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
  have hc : ∀ j, c j = 0 := fun j => by
    have e := annihilate_sum_create_one c j
    rw [h0, map_zero, eq_comm, smul_eq_zero] at e
    exact e.resolve_right one_ne_zero
  simp [hc]

/-- **`X ↦ X Ω` is injective on `W`**: `∑ₖ cₖ aₖ Ω = 0` forces every `cₖ = 0`. -/
theorem eq_zero_of_apply_top {X : Module.End ℂ (FockSpace n)} (hX : X ∈ fockAnnihilateSpan n)
    (h0 : X (fockBasis n univ) = 0) : X = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
  have hc : ∀ j, c j = 0 := fun j => by
    have e := create_sum_annihilate_top c j
    rw [h0, map_zero, eq_comm, smul_eq_zero] at e
    exact e.resolve_right ((fockBasis n).ne_zero _)
  simp [hc]

/-- The creation operators are linearly independent. -/
theorem linearIndependent_fockCreate : LinearIndependent ℂ (fockCreate : Fin n → _) := by
  refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
  have e := annihilate_sum_create_one c j
  rw [hc, LinearMap.zero_apply, map_zero, eq_comm, smul_eq_zero] at e
  exact e.resolve_right one_ne_zero

/-- The annihilation operators are linearly independent. -/
theorem linearIndependent_fockAnnihilate : LinearIndependent ℂ (fockAnnihilate : Fin n → _) := by
  refine Fintype.linearIndependent_iff.2 fun c hc j => ?_
  have e := create_sum_annihilate_top c j
  rw [hc, LinearMap.zero_apply, map_zero, eq_comm, smul_eq_zero] at e
  exact e.resolve_right ((fockBasis n).ne_zero _)

/-- `dim W† = n`. -/
theorem finrank_fockCreateSpan : finrank ℂ (fockCreateSpan n) = n := by
  rw [fockCreateSpan, finrank_span_eq_card linearIndependent_fockCreate, Fintype.card_fin]

/-- `dim W = n`. -/
theorem finrank_fockAnnihilateSpan : finrank ℂ (fockAnnihilateSpan n) = n := by
  rw [fockAnnihilateSpan, finrank_span_eq_card linearIndependent_fockAnnihilate, Fintype.card_fin]

/-- **`W ∩ W† = 0`**: an element of `W` kills the vacuum, and `X ↦ X 1` is injective on `W†`. -/
theorem disjoint_fockAnnihilateSpan_fockCreateSpan :
    Disjoint (fockAnnihilateSpan n) (fockCreateSpan n) := by
  rw [Submodule.disjoint_def]
  intro X hW hC
  refine eq_zero_of_apply_one hC ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hW
  simp [LinearMap.sum_apply, fockAnnihilate_one]

/-! ## `V_c = W ⊕ W†`: the vectors and the complex structure -/

/-- **The complex vector in the Witt basis**: `∑ₚ vₚ γₚ = ∑ⱼ (v₀ⱼ + i v₁ⱼ) a†ⱼ +
∑ⱼ (i v₁ⱼ − v₀ⱼ) aⱼ`. -/
theorem fockVector_eq_sum (v : Fin 2 × Fin n → ℂ) :
    fockVector v = ∑ j, (v (0, j) + Complex.I * v (1, j)) • fockCreate j +
      ∑ j, (Complex.I * v (1, j) - v (0, j)) • fockAnnihilate j := by
  rw [fockVector, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [fockPairGen, Fin.isValue, ↓reduceIte, one_ne_zero]
  module

private theorem fockVector_add (v w : Fin 2 × Fin n → ℂ) :
    fockVector (v + w) = fockVector v + fockVector w := by
  simp only [fockVector, Pi.add_apply, add_smul, Finset.sum_add_distrib]

private theorem mem_complexStructureSpace_I {v : Fin 2 × Fin n → ℂ} :
    v ∈ complexStructureSpace (standardComplexStructure n) Complex.I ↔
      ∀ j, v (0, j) + Complex.I * v (1, j) = 0 := by
  rw [complexStructureSpace_standard, LinearMap.mem_ker, funext_iff]
  rfl

private theorem mem_complexStructureSpace_neg_I {v : Fin 2 × Fin n → ℂ} :
    v ∈ complexStructureSpace (standardComplexStructure n) (-Complex.I) ↔
      ∀ j, Complex.I * v (1, j) - v (0, j) = 0 := by
  rw [mem_complexStructureSpace, funext_iff]
  constructor
  · intro h j
    have h1 := h (1, j)
    rw [(complexify_standardComplexStructure_mulVec v j).2, Pi.smul_apply, smul_eq_mul] at h1
    linear_combination h1
  · intro h p
    obtain ⟨a, j⟩ := p
    have hj := h j
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · rw [(complexify_standardComplexStructure_mulVec v j).1, Pi.smul_apply, smul_eq_mul]
      linear_combination (-Complex.I) * hj + v (1, j) * Complex.I_mul_I
    · rw [(complexify_standardComplexStructure_mulVec v j).2, Pi.smul_apply, smul_eq_mul]
      linear_combination hj

/-- **[BDeSELS17, Lemma 4]: `W` is an eigenspace of the complex structure**: the vectors of the
`i`-eigenspace of `J₀` (the vacuum's annihilator) are exactly the elements of the span of the
`aⱼ`. -/
theorem image_fockVector_complexStructureSpace_I :
    fockVector '' (complexStructureSpace (standardComplexStructure n) Complex.I : Set _) =
      (fockAnnihilateSpan n : Set (Module.End ℂ (FockSpace n))) := by
  ext X
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv := mem_complexStructureSpace_I.1 hv
    rw [fockVector_eq_sum]
    simp only [hv, zero_smul, Finset.sum_const_zero, zero_add, SetLike.mem_coe]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hX
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
    refine ⟨fun q => if q.1 = 0 then -(c q.2 / 2) else -(Complex.I * c q.2 / 2),
      mem_complexStructureSpace_I.2 fun j => ?_, ?_⟩
    · simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      linear_combination (-(c j / 2)) * Complex.I_mul_I
    · rw [fockVector_eq_sum]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      have h1 : ∀ j, -(c j / 2) + Complex.I * -(Complex.I * c j / 2) = 0 := fun j => by
        linear_combination (-(c j / 2)) * Complex.I_mul_I
      have h2 : ∀ j, Complex.I * -(Complex.I * c j / 2) - -(c j / 2) = c j := fun j => by
        linear_combination (-(c j / 2)) * Complex.I_mul_I
      simp only [h1, h2, zero_smul, Finset.sum_const_zero, zero_add]

/-- **[BDeSELS17, Lemma 4]: `W†` is an eigenspace of the complex structure**: the vectors of the
`−i`-eigenspace of `J₀` are exactly the elements of the span of the `a†ⱼ`. -/
theorem image_fockVector_complexStructureSpace_neg_I :
    fockVector '' (complexStructureSpace (standardComplexStructure n) (-Complex.I) : Set _) =
      (fockCreateSpan n : Set (Module.End ℂ (FockSpace n))) := by
  ext X
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv := mem_complexStructureSpace_neg_I.1 hv
    rw [fockVector_eq_sum]
    simp only [hv, zero_smul, Finset.sum_const_zero, add_zero, SetLike.mem_coe]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hX
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hX
    refine ⟨fun q => if q.1 = 0 then c q.2 / 2 else -(Complex.I * c q.2 / 2),
      mem_complexStructureSpace_neg_I.2 fun j => ?_, ?_⟩
    · simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      linear_combination (-(c j / 2)) * Complex.I_mul_I
    · rw [fockVector_eq_sum]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
      have h1 : ∀ j, c j / 2 + Complex.I * -(Complex.I * c j / 2) = c j := fun j => by
        linear_combination (-(c j / 2)) * Complex.I_mul_I
      have h2 : ∀ j, Complex.I * -(Complex.I * c j / 2) - c j / 2 = 0 := fun j => by
        linear_combination (-(c j / 2)) * Complex.I_mul_I
      simp only [h1, h2, zero_smul, Finset.sum_const_zero, add_zero]

/-- **[BDeSELS17, Lemma 4]: `V_c = W ⊕ W†`**: the complex vectors are exactly the sums of an
element of `W` and one of `W†` (with `W ∩ W† = 0`, `disjoint_fockAnnihilateSpan_fockCreateSpan`). -/
theorem range_fockVector :
    Set.range (fockVector (m := n)) =
      ((fockAnnihilateSpan n ⊔ fockCreateSpan n : Submodule ℂ _) : Set _) := by
  ext X
  constructor
  · rintro ⟨v, rfl⟩
    rw [fockVector_eq_sum, add_comm]
    exact Submodule.add_mem_sup
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  · intro hX
    obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.1 hX
    obtain ⟨v, -, hv⟩ := image_fockVector_complexStructureSpace_I.symm.subset (SetLike.mem_coe.2 hY)
    obtain ⟨w, -, hw⟩ :=
      image_fockVector_complexStructureSpace_neg_I.symm.subset (SetLike.mem_coe.2 hZ)
    exact ⟨v + w, by rw [fockVector_add, hv, hw]⟩

/-! ## The commutator action of `𝔰𝔭_{2p}(ℂ)` keeps `W` and `W†` -/

/-- An operator whose commutator maps creations into `W†` and annihilations into `W`. -/
private def KeepsVectors (g : Module.End ℂ (FockSpace n)) : Prop :=
  (∀ k, g * fockCreate k - fockCreate k * g ∈ fockCreateSpan n) ∧
    ∀ k, g * fockAnnihilate k - fockAnnihilate k * g ∈ fockAnnihilateSpan n

private theorem keepsVectors_add {g h : Module.End ℂ (FockSpace n)} (hg : KeepsVectors g)
    (hh : KeepsVectors h) : KeepsVectors (g + h) := by
  have e : ∀ X : Module.End ℂ (FockSpace n),
      (g + h) * X - X * (g + h) = (g * X - X * g) + (h * X - X * h) := fun X => by noncomm_ring
  exact ⟨fun k => e _ ▸ add_mem (hg.1 k) (hh.1 k), fun k => e _ ▸ add_mem (hg.2 k) (hh.2 k)⟩

private theorem keepsVectors_sub {g h : Module.End ℂ (FockSpace n)} (hg : KeepsVectors g)
    (hh : KeepsVectors h) : KeepsVectors (g - h) := by
  have e : ∀ X : Module.End ℂ (FockSpace n),
      (g - h) * X - X * (g - h) = (g * X - X * g) - (h * X - X * h) := fun X => by
    rw [sub_mul, mul_sub]
    abel
  exact ⟨fun k => e _ ▸ sub_mem (hg.1 k) (hh.1 k), fun k => e _ ▸ sub_mem (hg.2 k) (hh.2 k)⟩

private theorem anticomm_create_annihilate (a k : Fin n) :
    fockCreate a * fockAnnihilate k + fockAnnihilate k * fockCreate a =
      if k = a then 1 else 0 := by
  rw [add_comm, fockAnnihilate_create_add]

private theorem keepsVectors_create_mul_annihilate (a b : Fin n) :
    KeepsVectors (fockCreate a * fockAnnihilate b) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [mul_mul_sub_eq_anticomm, fockAnnihilate_create_add, fockCreate_anticomm, zero_mul, sub_zero]
    split_ifs
    · rw [mul_one]; exact Submodule.subset_span ⟨a, rfl⟩
    · rw [mul_zero]; exact Submodule.zero_mem _
  · rw [mul_mul_sub_eq_anticomm, fockAnnihilate_anticomm, mul_zero, anticomm_create_annihilate,
      zero_sub]
    split_ifs
    · rw [one_mul]; exact neg_mem (Submodule.subset_span ⟨b, rfl⟩)
    · rw [zero_mul, neg_zero]; exact Submodule.zero_mem _

private theorem keepsVectors_annihilate_mul_create (a b : Fin n) :
    KeepsVectors (fockAnnihilate b * fockCreate a) := by
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [mul_mul_sub_eq_anticomm, fockCreate_anticomm, mul_zero, fockAnnihilate_create_add, zero_sub]
    split_ifs
    · rw [one_mul]; exact neg_mem (Submodule.subset_span ⟨a, rfl⟩)
    · rw [zero_mul, neg_zero]; exact Submodule.zero_mem _
  · rw [mul_mul_sub_eq_anticomm, anticomm_create_annihilate, fockAnnihilate_anticomm, zero_mul,
      sub_zero]
    split_ifs
    · rw [mul_one]; exact Submodule.subset_span ⟨b, rfl⟩
    · rw [mul_zero]; exact Submodule.zero_mem _

variable {p : ℕ}

local notation "𝔚" => fockWitt (p + p)
local notation "𝕊" => symplecticSpinor p
local notation "c" j:max => Fin.castAdd p j
local notation "d" j:max => Fin.natAdd p j

private theorem keepsVectors_spGen {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spGens) :
    KeepsVectors g := by
  rcases hg with ((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, k, -, rfl⟩) | ⟨j, k, -, rfl⟩) |
    ⟨j, k, -, rfl⟩
  · exact keepsVectors_sub (keepsVectors_annihilate_mul_create _ _)
      (keepsVectors_annihilate_mul_create _ _)
  · exact keepsVectors_create_mul_annihilate _ _
  · exact keepsVectors_create_mul_annihilate _ _
  · exact keepsVectors_add (keepsVectors_create_mul_annihilate _ _)
      (keepsVectors_annihilate_mul_create _ _)
  · exact keepsVectors_sub (keepsVectors_annihilate_mul_create _ _)
      (keepsVectors_create_mul_annihilate _ _)
  · exact keepsVectors_sub (keepsVectors_annihilate_mul_create _ _)
      (keepsVectors_create_mul_annihilate _ _)

private theorem comm_mem_span {g : Module.End ℂ (FockSpace (p + p))}
    {s : Set (Module.End ℂ (FockSpace (p + p)))}
    (hs : ∀ x ∈ s, g * x - x * g ∈ Submodule.span ℂ s) {X : Module.End ℂ (FockSpace (p + p))}
    (hX : X ∈ Submodule.span ℂ s) : g * X - X * g ∈ Submodule.span ℂ s := by
  induction hX using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy =>
    have e : g * (x + y) - (x + y) * g = (g * x - x * g) + (g * y - y * g) := by noncomm_ring
    rw [e]
    exact add_mem hx hy
  | smul a x _ hx =>
    have e : g * (a • x) - (a • x) * g = a • (g * x - x * g) := by
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    rw [e]
    exact Submodule.smul_mem _ _ hx

/-- **[BDeSELS17, Lemma 4]: `W†` is an `𝔰𝔭_{2p}(ℂ)`-module**: the commutator with every basis
bivector of §4.2 maps `W†` into itself. -/
theorem comm_mem_fockCreateSpan {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spGens)
    {X : Module.End ℂ (FockSpace (p + p))} (hX : X ∈ fockCreateSpan (p + p)) :
    g * X - X * g ∈ fockCreateSpan (p + p) :=
  comm_mem_span (by rintro _ ⟨k, rfl⟩; exact (keepsVectors_spGen hg).1 k) hX

/-- **[BDeSELS17, Lemma 4]: `W` is an `𝔰𝔭_{2p}(ℂ)`-module**: the commutator with every basis
bivector of §4.2 maps `W` into itself. -/
theorem comm_mem_fockAnnihilateSpan {g : Module.End ℂ (FockSpace (p + p))}
    (hg : g ∈ (𝔚).spGens) {X : Module.End ℂ (FockSpace (p + p))}
    (hX : X ∈ fockAnnihilateSpan (p + p)) : g * X - X * g ∈ fockAnnihilateSpan (p + p) :=
  comm_mem_span (by rintro _ ⟨k, rfl⟩; exact (keepsVectors_spGen hg).2 k) hX

/-! ## The bivectors kill the vacuum and the top vector -/

/-- **The basis bivectors of `𝔰𝔭_{2p}(ℂ)` kill the vacuum** `1 = w_∅`: the `a†a` terms kill it,
and the `a a†` terms of each basis element cancel or have distinct labels. -/
theorem spGen_apply_one {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spGens) :
    g 1 = 0 := by
  have hac := annihilate_mul_create_of_vac (fockAnnihilate_one (n := p + p))
  have hca := create_mul_annihilate_of_vac (fockAnnihilate_one (n := p + p))
  rcases hg with ((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩) |
    ⟨j, k, hjk, rfl⟩
  · simp only [GrassmannDualPair.spCartan, fockWitt_f, fockWitt_fp, LinearMap.sub_apply, hac,
      ↓reduceIte, sub_self]
  · simp only [GrassmannDualPair.spRootLong, fockWitt_f, fockWitt_fp, hca]
  · simp only [GrassmannDualPair.spRootLongNeg, fockWitt_f, fockWitt_fp, hca]
  · have hne : (c k) ≠ (c j) := fun e => hjk (Fin.castAdd_injective _ _ e).symm
    simp only [GrassmannDualPair.spRootDiff, fockWitt_f, fockWitt_fp, LinearMap.add_apply, hca,
      hac, hne, ↓reduceIte, zero_add]
  · simp only [GrassmannDualPair.spRootSum, fockWitt_f, fockWitt_fp, LinearMap.sub_apply, hca,
      hac, (CliffordGens.castAdd_ne_natAdd k j).symm, ↓reduceIte, sub_zero]
  · simp only [GrassmannDualPair.spRootSumNeg, fockWitt_f, fockWitt_fp, LinearMap.sub_apply, hca,
      hac, (CliffordGens.castAdd_ne_natAdd k j), ↓reduceIte, sub_zero]

/-- **The basis bivectors of `𝔰𝔭_{2p}(ℂ)` kill the top vector** `Ω = w_{1 ⋯ 2p}`: the `a a†` terms
kill it, and the `a†a` terms of each basis element cancel or have distinct labels. -/
theorem spGen_apply_top {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spGens) :
    g (fockBasis (p + p) univ) = 0 := by
  have hac := annihilate_mul_create_of_top (fockCreate_top (n := p + p))
  have hca := create_mul_annihilate_of_top (fockCreate_top (n := p + p))
  rcases hg with ((((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩) |
    ⟨j, k, hjk, rfl⟩
  · simp only [GrassmannDualPair.spCartan, fockWitt_f, fockWitt_fp, LinearMap.sub_apply, hac,
      sub_self]
  · simp only [GrassmannDualPair.spRootLong, fockWitt_f, fockWitt_fp, hca,
      (CliffordGens.castAdd_ne_natAdd j j).symm, ↓reduceIte]
  · simp only [GrassmannDualPair.spRootLongNeg, fockWitt_f, fockWitt_fp, hca,
      (CliffordGens.castAdd_ne_natAdd j j), ↓reduceIte]
  · have hne : (d j) ≠ (d k) := fun e => hjk (Fin.natAdd_injective _ _ e)
    simp only [GrassmannDualPair.spRootDiff, fockWitt_f, fockWitt_fp, LinearMap.add_apply, hca,
      hac, hne, ↓reduceIte, add_zero]
  · simp only [GrassmannDualPair.spRootSum, fockWitt_f, fockWitt_fp, LinearMap.sub_apply, hca,
      hac, (CliffordGens.castAdd_ne_natAdd j k).symm, ↓reduceIte, sub_zero]
  · simp only [GrassmannDualPair.spRootSumNeg, fockWitt_f, fockWitt_fp, LinearMap.sub_apply, hca,
      hac, (CliffordGens.castAdd_ne_natAdd j k), ↓reduceIte, sub_zero]

/-- **`X ↦ X 1` intertwines the commutator action with the action on spinors**:
`(gX − Xg) 1 = g (X 1)` for every basis bivector `g`. -/
theorem comm_apply_one {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spGens)
    (X : Module.End ℂ (FockSpace (p + p))) : (g * X - X * g) 1 = g (X 1) := by
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, spGen_apply_one hg,
    map_zero, sub_zero]

/-- **`X ↦ X Ω` intertwines the commutator action with the action on spinors**:
`(gX − Xg) Ω = g (X Ω)` for every basis bivector `g`. -/
theorem comm_apply_top {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spGens)
    (X : Module.End ℂ (FockSpace (p + p))) :
    (g * X - X * g) (fockBasis (p + p) univ) = g (X (fockBasis (p + p) univ)) := by
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, spGen_apply_top hg,
    map_zero, sub_zero]

/-! ## `W† ≅ S^1_1` and `W ≅ S^{2p−1}_1` -/

/-- `S¹ ⊆ ker P`: `P` lowers the degree by `2`. -/
private theorem S_one_eq_cell : (𝕊).S ((1 : ℕ) : ℂ) = (𝕊).cell 1 0 := by
  rw [GradedSlTwo.cell_zero]
  refine le_antisymm (le_inf (fun x hx => ?_) le_rfl) inf_le_right
  have h := (𝕊).P_mem_S hx
  have hbot : (𝕊).S (((1 : ℕ) : ℂ) - 2) = ⊥ := (𝕊).S_eq_bot fun t ht => by
    have := congrArg Complex.re ht
    simp only [Complex.sub_re, Complex.natCast_re, Complex.re_ofNat, Nat.cast_one,
      Complex.one_re] at this
    have h2 : (0 : ℝ) ≤ ((t : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  rw [hbot, Submodule.mem_bot] at h
  exact h

/-- **[BDeSELS17, Lemma 4]: `W† ≅ S^1_1`**: `X ↦ X 1` maps `W†` onto the cell `S^1_1 = S¹`
(`a†ₖ 1 = wₖ`). -/
theorem map_apply_one_fockCreateSpan :
    (fockCreateSpan (p + p)).map (LinearMap.applyₗ (1 : FockSpace (p + p))) = (𝕊).cell 1 0 := by
  rw [← S_one_eq_cell, symplecticSpinor_S_eq_span, fockCreateSpan, Submodule.map_span,
    ← Set.range_comp]
  congr 1
  ext x
  simp only [Set.mem_range, Function.comp_apply, LinearMap.applyₗ_apply_apply, fockCreate_one,
    Set.mem_image, Set.mem_ofPred_eq, Finset.card_eq_one]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨{k}, ⟨k, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, rfl⟩

private theorem cast_two_mul_sub_one (hp : 1 ≤ p) :
    ((1 : ℕ) : ℂ) + 2 * ((p - 1 : ℕ) : ℂ) = ((2 * p - 1 : ℕ) : ℂ) := by
  rw [show 2 * p - 1 = 1 + 2 * (p - 1) by omega]
  push_cast
  ring

private theorem finrank_cell_one (k : ℕ) (hk : 1 + k ≤ p) : finrank ℂ ((𝕊).cell 1 k) = p + p := by
  rw [finrank_symplecticSpinor_cell hk]
  simp [two_mul]

/-- `S^{2p−1} = S^{2p−1}_1`. -/
private theorem S_top_eq_cell (hp : 1 ≤ p) : (𝕊).S ((2 * p - 1 : ℕ) : ℂ) = (𝕊).cell 1 (p - 1) := by
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · have := (𝕊).cell_le_S 1 (p - 1)
    rwa [cast_two_mul_sub_one hp] at this
  · rw [finrank_cell_one _ (by omega), finrank_symplecticSpinor_S,
      Nat.choose_symm (by omega : 1 ≤ 2 * p), Nat.choose_one_right, two_mul]

private theorem annihilate_top_mem_S (k : Fin (p + p)) :
    fockAnnihilate k (fockBasis (p + p) univ) ∈ (𝕊).S ((2 * p - 1 : ℕ) : ℂ) := by
  obtain ⟨σ, hσ⟩ := fockAnnihilate_fockBasis_of_mem (Finset.mem_univ k)
  rw [hσ]
  refine Submodule.smul_mem _ _ ?_
  rw [GradedSlTwo.mem_S, symplecticSpinor_β, spinEuler_fockBasis, Finset.card_erase_of_mem
    (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin, two_mul]

/-- Evaluation at `ξ` is injective on a subspace of operators none of whose nonzero elements
kills `ξ`. -/
theorem injective_applyₗ_domRestrict {ξ : FockSpace (p + p)}
    {U : Submodule ℂ (Module.End ℂ (FockSpace (p + p)))}
    (h : ∀ X ∈ U, X ξ = 0 → X = 0) :
    Function.Injective ((LinearMap.applyₗ ξ).domRestrict U) := by
  refine (injective_iff_map_eq_zero _).2 fun X hX => Subtype.ext (h X X.2 ?_)
  rwa [LinearMap.domRestrict_apply, LinearMap.applyₗ_apply_apply] at hX

/-- **[BDeSELS17, Lemma 4]: `W ≅ S^{2p−1}_1`**: for `1 ≤ p`, `X ↦ X Ω` maps `W` onto the cell
`S^{2p−1}_1 = S^{2p−1}` (`aₖ Ω = ±w_{∁{k}}`). -/
theorem map_apply_top_fockAnnihilateSpan (hp : 1 ≤ p) :
    (fockAnnihilateSpan (p + p)).map (LinearMap.applyₗ (fockBasis (p + p) univ)) =
      (𝕊).cell 1 (p - 1) := by
  have hle : (fockAnnihilateSpan (p + p)).map (LinearMap.applyₗ (fockBasis (p + p) univ)) ≤
      (𝕊).cell 1 (p - 1) := by
    rw [fockAnnihilateSpan, Submodule.map_span, Submodule.span_le, ← S_top_eq_cell hp]
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact annihilate_top_mem_S k
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_cell_one _ (by omega), ← LinearMap.range_domRestrict,
    ← (LinearEquiv.ofInjective _ (injective_applyₗ_domRestrict fun X hX h0 =>
      eq_zero_of_apply_top hX h0)).finrank_eq, finrank_fockAnnihilateSpan]

variable (p) in
/-- **[BDeSELS17, Lemma 4]: the linear isomorphism `W† ≅ S^1_1`**, `X ↦ X 1`. -/
def fockCreateSpanEquiv : fockCreateSpan (p + p) ≃ₗ[ℂ] (𝕊).cell 1 0 :=
  (LinearEquiv.ofInjective _ (injective_applyₗ_domRestrict fun X hX h0 =>
    eq_zero_of_apply_one hX h0)).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_domRestrict, map_apply_one_fockCreateSpan]))

/-- `W† ≅ S^1_1` is `X ↦ X 1`. -/
private theorem fockCreateSpanEquiv_apply (X : fockCreateSpan (p + p)) :
    (fockCreateSpanEquiv p X : FockSpace (p + p)) = (X : Module.End ℂ (FockSpace (p + p))) 1 :=
  rfl

/-- **[BDeSELS17, Lemma 4]: `W† ≅ S^1_1` as `𝔰𝔭_{2p}(ℂ)`-modules**: the isomorphism carries the
commutator with a basis bivector `g` to the action of `g`. -/
theorem fockCreateSpanEquiv_comm {g : Module.End ℂ (FockSpace (p + p))} (hg : g ∈ (𝔚).spGens)
    (X : fockCreateSpan (p + p)) :
    (fockCreateSpanEquiv p ⟨g * X - X * g, comm_mem_fockCreateSpan hg X.2⟩ : FockSpace (p + p)) =
      g (fockCreateSpanEquiv p X) := by
  rw [fockCreateSpanEquiv_apply, fockCreateSpanEquiv_apply]
  exact comm_apply_one hg _

/-- **[BDeSELS17, Lemma 4]: the linear isomorphism `W ≅ S^{2p−1}_1`**, `X ↦ X Ω`, for `1 ≤ p`. -/
def fockAnnihilateSpanEquiv (hp : 1 ≤ p) : fockAnnihilateSpan (p + p) ≃ₗ[ℂ] (𝕊).cell 1 (p - 1) :=
  (LinearEquiv.ofInjective _ (injective_applyₗ_domRestrict fun X hX h0 =>
    eq_zero_of_apply_top hX h0)).trans
    (LinearEquiv.ofEq _ _ (by rw [LinearMap.range_domRestrict,
      map_apply_top_fockAnnihilateSpan hp]))

/-- `W ≅ S^{2p−1}_1` is `X ↦ X Ω`. -/
private theorem fockAnnihilateSpanEquiv_apply (hp : 1 ≤ p) (X : fockAnnihilateSpan (p + p)) :
    (fockAnnihilateSpanEquiv hp X : FockSpace (p + p)) =
      (X : Module.End ℂ (FockSpace (p + p))) (fockBasis (p + p) univ) :=
  rfl

/-- **[BDeSELS17, Lemma 4]: `W ≅ S^{2p−1}_1` as `𝔰𝔭_{2p}(ℂ)`-modules**: the isomorphism carries
the commutator with a basis bivector `g` to the action of `g`. -/
theorem fockAnnihilateSpanEquiv_comm (hp : 1 ≤ p) {g : Module.End ℂ (FockSpace (p + p))}
    (hg : g ∈ (𝔚).spGens) (X : fockAnnihilateSpan (p + p)) :
    (fockAnnihilateSpanEquiv hp ⟨g * X - X * g, comm_mem_fockAnnihilateSpan hg X.2⟩ :
      FockSpace (p + p)) = g (fockAnnihilateSpanEquiv hp X) := by
  rw [fockAnnihilateSpanEquiv_apply, fockAnnihilateSpanEquiv_apply]
  exact comm_apply_top hg _

/-! ## Both cells are the defining representation `(1)_s` -/

/-- **[BDeSELS17, Lemma 4]: `S^1_1 ≅ (1)_s`**, under the hypothesis `SpHighestWeightTheory p`:
for `1 ≤ p` the cell `S^1_1` is an irreducible `𝔰𝔭_{2p}(ℂ)`-module of dimension `2p`, with the
highest weight vector `v₁ = f†₁ I` of weight `(1, 0, …, 0)`. -/
theorem cell_one_zero_isDefining (H : SpHighestWeightTheory p) (hp : 1 ≤ p) :
    IsSpIrreducible p ((𝕊).cell 1 0) ∧ spinorVec p 1 ∈ (𝕊).cell 1 0 ∧
      IsSpHighestWeight p (spinorVec p 1) (spHighestWeight p 1) ∧
      finrank ℂ ((𝕊).cell 1 0) = p + p :=
  ⟨cell_isSpIrreducible H (by omega), spinorVec_mem_cell hp, spinorVec_isSpHighestWeight hp,
    finrank_cell_one 0 (by omega)⟩

/-- **[BDeSELS17, Lemma 4]: `S^{2p−1}_1 ≅ (1)_s`**, under the hypothesis `SpHighestWeightTheory p`:
for `1 ≤ p` the cell `S^{2p−1}_1` is an irreducible `𝔰𝔭_{2p}(ℂ)`-module of dimension `2p`, with
the highest weight vector `Q^{p−1} v₁` of weight `(1, 0, …, 0)`. -/
theorem cell_one_top_isDefining (H : SpHighestWeightTheory p) (hp : 1 ≤ p) :
    IsSpIrreducible p ((𝕊).cell 1 (p - 1)) ∧
      ((𝕊).Q ^ (p - 1)) (spinorVec p 1) ∈ (𝕊).cell 1 (p - 1) ∧
      IsSpHighestWeight p (((𝕊).Q ^ (p - 1)) (spinorVec p 1)) (spHighestWeight p 1) ∧
      finrank ℂ ((𝕊).cell 1 (p - 1)) = p + p :=
  ⟨cell_isSpIrreducible H (by omega), pow_Q_spinorVec_mem_cell hp _,
    pow_Q_spinorVec_isSpHighestWeight (by omega), finrank_cell_one _ (by omega)⟩

/-- **[BDeSELS17, Lemma 4]**, under the hypothesis `SpHighestWeightTheory p`, for `1 ≤ p`:
`V_c = W ⊕ W†` (the complex vectors are the sums, `W ∩ W† = 0`), `W` and `W†` are
`𝔰𝔭_{2p}(ℂ)`-modules under the commutator, `X ↦ X Ω` and `X ↦ X 1` are injective on `W`, resp.
`W†` and map them onto `S^{2p−1}_1`, resp. `S^1_1` intertwining the actions (`comm_apply_top`,
`comm_apply_one`), and both cells are irreducible with highest weight `(1, 0, …, 0)`: the
defining representation `(1)_s`. -/
theorem complexVectors_eq_two_defining (H : SpHighestWeightTheory p) (hp : 1 ≤ p) :
    Set.range (fockVector (m := p + p)) =
        ((fockAnnihilateSpan (p + p) ⊔ fockCreateSpan (p + p) : Submodule ℂ _) : Set _) ∧
      Disjoint (fockAnnihilateSpan (p + p)) (fockCreateSpan (p + p)) ∧
      (∀ g ∈ (𝔚).spGens, ∀ X ∈ fockAnnihilateSpan (p + p),
        g * X - X * g ∈ fockAnnihilateSpan (p + p)) ∧
      (∀ g ∈ (𝔚).spGens, ∀ X ∈ fockCreateSpan (p + p), g * X - X * g ∈ fockCreateSpan (p + p)) ∧
      (∀ X ∈ fockAnnihilateSpan (p + p), X (fockBasis (p + p) univ) = 0 → X = 0) ∧
      (∀ X ∈ fockCreateSpan (p + p), X 1 = 0 → X = 0) ∧
      (fockAnnihilateSpan (p + p)).map (LinearMap.applyₗ (fockBasis (p + p) univ)) =
        (𝕊).cell 1 (p - 1) ∧
      (fockCreateSpan (p + p)).map (LinearMap.applyₗ (1 : FockSpace (p + p))) = (𝕊).cell 1 0 ∧
      IsSpIrreducible p ((𝕊).cell 1 (p - 1)) ∧ IsSpIrreducible p ((𝕊).cell 1 0) ∧
      IsSpHighestWeight p (((𝕊).Q ^ (p - 1)) (spinorVec p 1)) (spHighestWeight p 1) ∧
      IsSpHighestWeight p (spinorVec p 1) (spHighestWeight p 1) :=
  ⟨range_fockVector, disjoint_fockAnnihilateSpan_fockCreateSpan,
    fun _ hg _ hX => comm_mem_fockAnnihilateSpan hg hX,
    fun _ hg _ hX => comm_mem_fockCreateSpan hg hX,
    fun _ hX h0 => eq_zero_of_apply_top hX h0, fun _ hX h0 => eq_zero_of_apply_one hX h0,
    map_apply_top_fockAnnihilateSpan hp, map_apply_one_fockCreateSpan,
    (cell_one_top_isDefining H hp).1, (cell_one_zero_isDefining H hp).1,
    (cell_one_top_isDefining H hp).2.2.1, (cell_one_zero_isDefining H hp).2.2.1⟩

end CliffordAnalysis
