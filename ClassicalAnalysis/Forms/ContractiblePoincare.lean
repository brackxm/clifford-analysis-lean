/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.CoordinateSmooth
public import ClassicalAnalysis.Calculus.ParametricSmooth
public import ClassicalAnalysis.Calculus.TaylorRemainderSmooth
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
public import Mathlib.Analysis.Calculus.ContDiff.CPolynomial

/-!
# The Poincaré lemma on a smoothly contractible open set

A closed smooth `(s + 1)`-form on an open `Ω ⊆ ℝⁿ` that is **smoothly contractible**
(`IsSmoothlyContractible`: a map `H : ℝ × ℝⁿ → ℝⁿ`, `C^∞` on an open set containing
`[0, 1] × Ω`, with `H(t, Ω) ⊆ Ω` for `t ∈ [0, 1]`, `H(1, ·) = id` and `H(0, ·)` constant on `Ω`) is
exact (`exists_d_eq_of_d_eq_zero_of_isSmoothlyContractible`).  The primitive is the homotopy operator
`Kω(x) = ∫₀¹ ι_{∂_t}(H*ζ)(t, x) dt`.

The proof passes through mathlib's differential forms `ℝⁿ → ℝⁿ [⋀^Fin r]→L[ℝ] ℝ`, whose exterior
derivative commutes with pull-backs (`extDeriv_pullback`):

* `altCoeffWith u L A` — the coefficient `L(u_{a₁}, …, u_{aᵣ})` of an alternating map along vectors
  `uᵢ`, `A = {a₁ < ⋯ < aᵣ}`; `altCoeff` for the standard basis;
* `sum_neg_one_pow_orderEmbOfFin` — the sum `∑ⱼ (−1)ʲ G(b_j, B ∖ {b_j})` over the positions in
  `B = {b₀ < ⋯ < b_s}` is `∑_{i ∈ B} ε(i, B ∖ {i}) G(i, B ∖ {i})`, the sign of the coordinate forms;
* `altCoeffWith_extDeriv` — the coefficients of `extDeriv ζ` are those of `d` of the coefficients;
  `extDeriv_cons_apply` — the same with a first vector `w₀` in front;
* `dxAlt`, `formToAlt`, `altCoeff_formToAlt`, `eq_zero_of_altCoeff` — `dx^A` as the minor
  determinant, the form with given coefficients, and that a form is determined by them;
* `isSmoothlyContractible_of_starConvex` — a set star-shaped about `0` is smoothly contractible,
  by `H(t, x) = t x`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Set Filter Topology MeasureTheory
open scoped ContDiff unitInterval

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ### Positions in a finite set of indices -/

/-- Removing the `j`-th element of the increasing enumeration of `B` enumerates `B ∖ {b_j}`. -/
theorem orderEmbOfFin_succAbove {s : ℕ} (B : Finset (Fin n)) (h : B.card = s + 1) (j : Fin (s + 1))
    (h' : (B.erase (B.orderEmbOfFin h j)).card = s) :
    (fun k => B.orderEmbOfFin h (j.succAbove k)) = fun k =>
      (B.erase (B.orderEmbOfFin h j)).orderEmbOfFin h' k := by
  refine Finset.orderEmbOfFin_unique h' (fun k => ?_) ?_
  · refine Finset.mem_erase.2 ⟨fun hk => ?_, B.orderEmbOfFin_mem h _⟩
    exact Fin.succAbove_ne j k ((B.orderEmbOfFin h).injective hk)
  · exact (B.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove j)

/-- The position of `b_j` in `B` is `j`: `#{b ∈ B ∖ {b_j} : b < b_j} = j`. -/
theorem card_filter_lt_orderEmbOfFin {s : ℕ} (B : Finset (Fin n)) (h : B.card = s) (j : Fin s) :
    ((B.erase (B.orderEmbOfFin h j)).filter (· < B.orderEmbOfFin h j)).card = j := by
  have : (B.erase (B.orderEmbOfFin h j)).filter (· < B.orderEmbOfFin h j) =
      (Finset.univ.filter (· < j)).map (B.orderEmbOfFin h).toEmbedding := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨-, hb⟩, hlt⟩
      have hb' : b ∈ Set.range (B.orderEmbOfFin h) := by
        rw [Finset.range_orderEmbOfFin]; exact hb
      obtain ⟨k, rfl⟩ := hb'
      exact ⟨k, (B.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨⟨((B.orderEmbOfFin h).lt_iff_lt.2 hk).ne, B.orderEmbOfFin_mem h k⟩,
        (B.orderEmbOfFin h).lt_iff_lt.2 hk⟩
  rw [this, Finset.card_map, Finset.filter_gt_eq_Iio, Fin.card_Iio]

/-- **The signs of the positions**: `∑ⱼ (−1)ʲ G(b_j, B ∖ {b_j}) = ∑_{i ∈ B} ε(i, B ∖ {i}) G(i, B ∖ {i})`. -/
theorem sum_neg_one_pow_orderEmbOfFin {s : ℕ} (B : Finset (Fin n)) (h : B.card = s)
    (G : Fin n → Finset (Fin n) → ℝ) :
    ∑ j : Fin s, (-1 : ℝ) ^ (j : ℕ) * G (B.orderEmbOfFin h j) (B.erase (B.orderEmbOfFin h j)) =
      ∑ i ∈ B, wedgeSign i (B.erase i) * G i (B.erase i) := by
  rw [← congrArg (fun S => ∑ i ∈ S, wedgeSign i (B.erase i) * G i (B.erase i))
    (Finset.map_orderEmbOfFin_univ B h), Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [RelEmbedding.coe_toEmbedding, wedgeSign, card_filter_lt_orderEmbOfFin]

/-! ### Coefficients of alternating maps -/

/-- The coefficient `L(u_{a₁}, …, u_{a_s})` of an alternating map, `A = {a₁ < ⋯ < a_s}`, and `0`
unless `#A = s`. -/
def altCoeffWith {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℕ} (u : Fin n → F)
    (L : F [⋀^Fin s]→L[ℝ] ℝ) (A : Finset (Fin n)) : ℝ :=
  if h : A.card = s then L (fun k => u (A.orderEmbOfFin h k)) else 0

/-- The coefficient along a vector `w₀` and `u_{a₁}, …, u_{a_s}`. -/
def consCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℕ} (w₀ : F)
    (u : Fin n → F) (L : F [⋀^Fin (s + 1)]→L[ℝ] ℝ) (A : Finset (Fin n)) : ℝ :=
  if h : A.card = s then L (Fin.cons w₀ fun k => u (A.orderEmbOfFin h k)) else 0

theorem altCoeffWith_of_card {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℕ}
    (u : Fin n → F) (L : F [⋀^Fin s]→L[ℝ] ℝ) {A : Finset (Fin n)} (h : A.card = s) :
    altCoeffWith u L A = L (fun k => u (A.orderEmbOfFin h k)) := by
  simp [altCoeffWith, h]

theorem altCoeffWith_of_card_ne {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℕ}
    (u : Fin n → F) (L : F [⋀^Fin s]→L[ℝ] ℝ) {A : Finset (Fin n)} (h : A.card ≠ s) :
    altCoeffWith u L A = 0 := by
  simp [altCoeffWith, h]

theorem consCoeff_of_card {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℕ} (w₀ : F)
    (u : Fin n → F) (L : F [⋀^Fin (s + 1)]→L[ℝ] ℝ) {A : Finset (Fin n)} (h : A.card = s) :
    consCoeff w₀ u L A = L (Fin.cons w₀ fun k => u (A.orderEmbOfFin h k)) := by
  simp [consCoeff, h]

/-- The standard basis vector `eᵢ`. -/
abbrev stdBasis (i : Fin n) : Fin n → ℝ := Pi.single i 1

/-- The coefficients of an alternating map on `ℝⁿ`: `L(e_{a₁}, …, e_{a_s})`. -/
abbrev altCoeff {s : ℕ} (L : (Fin n → ℝ) [⋀^Fin s]→L[ℝ] ℝ) (A : Finset (Fin n)) : ℝ :=
  altCoeffWith stdBasis L A

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The coefficients of `extDeriv ζ`**: `(dζ)_B = ∑_{i ∈ B} ε(i, B ∖ {i}) ∂_{uᵢ}ζ_{B∖{i}}`. -/
theorem altCoeffWith_extDeriv {s : ℕ} (u : Fin n → F) {ζ : F → F [⋀^Fin s]→L[ℝ] ℝ} {p : F}
    (hζ : DifferentiableAt ℝ ζ p) (B : Finset (Fin n)) (hB : B.card = s + 1) :
    altCoeffWith u (extDeriv ζ p) B =
      ∑ i ∈ B, wedgeSign i (B.erase i) *
        fderiv ℝ (fun y => altCoeffWith u (ζ y) (B.erase i)) p (u i) := by
  rw [altCoeffWith_of_card u _ hB, extDeriv_apply hζ]
  rw [← sum_neg_one_pow_orderEmbOfFin B hB
    (fun i A => fderiv ℝ (fun y => altCoeffWith u (ζ y) A) p (u i))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h' : (B.erase (B.orderEmbOfFin hB j)).card = s := by
    rw [Finset.card_erase_of_mem (B.orderEmbOfFin_mem hB j), hB]; rfl
  have he : (fun y => ζ y (j.removeNth fun k => u (B.orderEmbOfFin hB k))) =
      fun y => altCoeffWith u (ζ y) (B.erase (B.orderEmbOfFin hB j)) := by
    funext y
    rw [altCoeffWith_of_card u _ h']
    congr 1
    funext k
    exact congrArg u (congrFun (orderEmbOfFin_succAbove B hB j h') k)
  rw [he, zsmul_eq_mul]
  push_cast
  rfl

/-- **`extDeriv ζ` along `w₀, u_{b₀}, …, u_{b_s}`**: the derivative along `w₀` of the coefficient at
`B`, minus `∑_{i ∈ B} ε(i, B ∖ {i})` times the derivative along `uᵢ` of the coefficient along `w₀`
at `B ∖ {i}`. -/
theorem extDeriv_cons_apply {s : ℕ} (w₀ : F) (u : Fin n → F) {ζ : F → F [⋀^Fin (s + 1)]→L[ℝ] ℝ}
    {p : F} (hζ : DifferentiableAt ℝ ζ p) (B : Finset (Fin n)) (hB : B.card = s + 1) :
    extDeriv ζ p ((Fin.cons w₀ fun k => u (B.orderEmbOfFin hB k) : Fin (s + 2) → F)) =
      fderiv ℝ (fun y => altCoeffWith u (ζ y) B) p w₀ -
        ∑ i ∈ B, wedgeSign i (B.erase i) *
          fderiv ℝ (fun y => consCoeff w₀ u (ζ y) (B.erase i)) p (u i) := by
  rw [extDeriv_apply hζ, Fin.sum_univ_succ]
  congr 1
  · have he : (fun y => ζ y ((0 : Fin (s + 2)).removeNth
        ((Fin.cons w₀ fun k => u (B.orderEmbOfFin hB k) : Fin (s + 2) → F)))) = fun y => altCoeffWith u (ζ y) B := by
      funext y
      rw [altCoeffWith_of_card u _ hB]
      rfl
    simp only [Fin.val_zero, pow_zero, one_smul, he, Fin.cons_zero]
  · rw [← sum_neg_one_pow_orderEmbOfFin B hB
      (fun i A => fderiv ℝ (fun y => consCoeff w₀ u (ζ y) A) p (u i)), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h' : (B.erase (B.orderEmbOfFin hB j)).card = s := by
      rw [Finset.card_erase_of_mem (B.orderEmbOfFin_mem hB j), hB]; rfl
    have he : (fun y => ζ y (j.succ.removeNth ((Fin.cons w₀ fun k => u (B.orderEmbOfFin hB k) : Fin (s + 2) → F)))) =
        fun y => consCoeff w₀ u (ζ y) (B.erase (B.orderEmbOfFin hB j)) := by
      funext y
      rw [consCoeff_of_card w₀ u _ h']
      congr 1
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · simp [Fin.removeNth]
      · simp only [Fin.removeNth, Fin.succ_succAbove_succ, Fin.cons_succ]
        exact congrArg u (congrFun (orderEmbOfFin_succAbove B hB j h') k)
    rw [he, Fin.cons_succ, zsmul_eq_mul, Fin.val_succ]
    push_cast
    ring

/-! ### `dx^A` and forms with given coefficients -/

/-- **`dx^{a₁} ∧ ⋯ ∧ dx^{a_s}`** as an alternating map: `(v₁, …, v_s) ↦ det [v_k(a_l)]`. -/
def dxAlt {s : ℕ} (a : Fin s → Fin n) : (Fin n → ℝ) [⋀^Fin s]→L[ℝ] ℝ :=
  { (Matrix.detRowAlternating.compLinearMap (LinearMap.funLeft ℝ ℝ a)) with
    cont := by
      change Continuous fun v : Fin s → Fin n → ℝ => Matrix.det (Matrix.of fun k l => v k (a l))
      fun_prop }

theorem dxAlt_apply {s : ℕ} (a : Fin s → Fin n) (v : Fin s → Fin n → ℝ) :
    dxAlt a v = Matrix.det (Matrix.of fun k l => v k (a l)) := rfl

/-- `dx^A(e_{b₁}, …, e_{b_s}) = δ_{AB}`. -/
theorem dxAlt_orderEmbOfFin {s : ℕ} {A B : Finset (Fin n)} (hA : A.card = s) (hB : B.card = s) :
    dxAlt (fun k => A.orderEmbOfFin hA k) (fun k => stdBasis (B.orderEmbOfFin hB k)) =
      if A = B then 1 else 0 := by
  rw [dxAlt_apply]
  split_ifs with h
  · subst h
    rw [show (Matrix.of fun k l => stdBasis (A.orderEmbOfFin hB k) (A.orderEmbOfFin hA l)) = 1 by
      ext k l
      simp only [Matrix.of_apply, stdBasis, Pi.single_apply, Matrix.one_apply,
        (A.orderEmbOfFin hA).injective.eq_iff, eq_comm]]
    exact Matrix.det_one
  · obtain ⟨k, hk⟩ : ∃ k, B.orderEmbOfFin hB k ∉ A := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      refine h (Finset.eq_of_subset_of_card_le (fun b hb => ?_) (by rw [hA, hB])).symm
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin B hB] at hb
      obtain ⟨k, rfl⟩ := hb
      exact hc k
    refine Matrix.det_eq_zero_of_row_eq_zero k fun l => ?_
    simp only [Matrix.of_apply, stdBasis]
    rw [Pi.single_apply, ite_eq_right_iff]
    intro hl
    exact absurd (hl ▸ A.orderEmbOfFin_mem hA l) hk

/-- **The `s`-form with coefficients `c`**: `∑_{#A = s} c_A dx^A`. -/
def formToAlt (s : ℕ) (c : Finset (Fin n) → ℝ) : (Fin n → ℝ) [⋀^Fin s]→L[ℝ] ℝ :=
  ∑ A : {A : Finset (Fin n) // A.card = s}, c A.1 • dxAlt fun k => A.1.orderEmbOfFin A.2 k

theorem altCoeff_formToAlt {s : ℕ} (c : Finset (Fin n) → ℝ) {B : Finset (Fin n)}
    (hB : B.card = s) : altCoeff (formToAlt s c) B = c B := by
  rw [altCoeff, altCoeffWith_of_card _ _ hB, formToAlt]
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    dxAlt_orderEmbOfFin _ hB, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single ⟨B, hB⟩ (fun A _ hA => by simp only [ite_eq_right_iff]; exact fun h => absurd (Subtype.ext h) hA) (by simp)]
  simp

/-- **A form is determined by its coefficients.** -/
theorem eq_zero_of_altCoeff {s : ℕ} {L : (Fin n → ℝ) [⋀^Fin s]→L[ℝ] ℝ}
    (h : ∀ B : Finset (Fin n), B.card = s → altCoeff L B = 0) : L = 0 := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine (Pi.basisFun ℝ (Fin n)).ext_alternating fun v hv => ?_
  set A : Finset (Fin n) := Finset.univ.image v
  have hA : A.card = s := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  have hmem : ∀ k, v k ∈ A := fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)
  let τ' : Fin s → Fin s := fun k => (A.orderIsoOfFin hA).symm ⟨v k, hmem k⟩
  have hτ' : Function.Injective τ' := fun k k' hkk => by
    have := congrArg Subtype.val ((A.orderIsoOfFin hA).symm.injective hkk)
    exact hv this
  let τ : Equiv.Perm (Fin s) := Equiv.ofBijective τ' (Finite.injective_iff_bijective.1 hτ')
  have hvτ : (fun i => Pi.basisFun ℝ (Fin n) (v i)) =
      (fun k => stdBasis (A.orderEmbOfFin hA k)) ∘ τ := by
    funext i
    simp only [Function.comp_apply, τ, Equiv.ofBijective_apply, τ', Pi.basisFun_apply, stdBasis]
    congr 1
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap]
  change L (fun i => Pi.basisFun ℝ (Fin n) (v i)) = 0
  rw [hvτ]
  have hp := L.toAlternatingMap.map_perm (fun k => stdBasis (A.orderEmbOfFin hA k)) τ
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at hp
  rw [hp, ← altCoeffWith_of_card _ _ hA]
  exact (congrArg _ (h A hA)).trans (smul_zero _)

/-! ### Smoothly contractible sets -/

/-- **A smooth contraction of `Ω` onto `x₀`**: `H` is `C^∞` on an open set containing `[0, 1] × Ω`,
maps `[0, 1] × Ω` into `Ω`, `H(1, ·) = id` and `H(0, ·) = x₀` on `Ω`. -/
def IsSmoothContraction (Ω : Set (Fin n → ℝ)) (H : ℝ × (Fin n → ℝ) → Fin n → ℝ)
    (x₀ : Fin n → ℝ) : Prop :=
  ∃ U : Set (ℝ × (Fin n → ℝ)), IsOpen U ∧ Icc (0 : ℝ) 1 ×ˢ Ω ⊆ U ∧ ContDiffOn ℝ ∞ H U ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω, H (t, x) ∈ Ω) ∧ (∀ x ∈ Ω, H (1, x) = x) ∧
    ∀ x ∈ Ω, H (0, x) = x₀

/-- **`Ω` is smoothly contractible** (to a point). -/
def IsSmoothlyContractible (Ω : Set (Fin n → ℝ)) : Prop :=
  ∃ H x₀, IsSmoothContraction Ω H x₀

/-- A set star-shaped about `0` is smoothly contractible: `H(t, x) = t x`. -/
theorem isSmoothlyContractible_of_starConvex {Ω : Set (Fin n → ℝ)} (hΩ : StarConvex ℝ 0 Ω) :
    IsSmoothlyContractible Ω :=
  ⟨fun p => p.1 • p.2, 0, Set.univ, isOpen_univ, Set.subset_univ _, by fun_prop,
    fun _ ht _ hx => hΩ.smul_mem hx ht.1 ht.2, fun _ _ => one_smul _ _, fun _ _ => zero_smul _ _⟩

/-! ### The homotopy operator -/

section Homotopy

variable {Ω : Set (Fin n → ℝ)}

/-- The coefficients of `d w` at a point of `Ω`. -/
theorem coe_d_apply (hΩ : IsOpen Ω) (w : Finset (Fin n) → smoothOnZero Ω) (B : Finset (Fin n))
    (x : Fin n → ℝ) :
    (((smoothFormCalculus hΩ).d w B : smoothOnZero Ω) : (Fin n → ℝ) → ℝ) x =
      ∑ i ∈ B, wedgeSign i (B.erase i) *
        ((smoothOnZeroPartial Ω hΩ i (w (B.erase i)) : smoothOnZero Ω) : (Fin n → ℝ) → ℝ) x := by
  rw [CoordinateWeyl.d_apply, Submodule.coe_sum, Finset.sum_apply,
    ← Finset.sum_subset (Finset.subset_univ B) (fun i _ hi => by simp [hi])]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [hi, smoothWeyl]

theorem contDiffOn_formToAlt {s : ℕ} {f : Finset (Fin n) → (Fin n → ℝ) → ℝ} {S : Set (Fin n → ℝ)}
    (hf : ∀ A, ContDiffOn ℝ ∞ (f A) S) :
    ContDiffOn ℝ ∞ (fun y => formToAlt s (fun A => f A y)) S := by
  unfold formToAlt
  exact ContDiffOn.sum fun A _ => (hf A.1).smul contDiffOn_const

theorem formToAlt_apply {s : ℕ} (c : Finset (Fin n) → ℝ) (v : Fin s → Fin n → ℝ) :
    formToAlt s c v = ∑ A : {A : Finset (Fin n) // A.card = s},
      c A.1 * dxAlt (fun k => A.1.orderEmbOfFin A.2 k) v := by
  simp [formToAlt, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply]

/-- The derivative of `H` along `(0, v)` at `(t, x)` when `H(t, ·)` agrees with `f` near `x`. -/
theorem fderiv_inr_of_eventuallyEq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : ℝ × (Fin n → ℝ) → G} {f : (Fin n → ℝ) → G} {t : ℝ} {x : Fin n → ℝ}
    (hH : DifferentiableAt ℝ H (t, x)) (hf : (fun y => H (t, y)) =ᶠ[𝓝 x] f) (v : Fin n → ℝ) :
    fderiv ℝ H (t, x) (0, v) = fderiv ℝ f x v := by
  have h := hH.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  rw [← hf.fderiv_eq, show (fun y => H (t, y)) = H ∘ Prod.mk t from rfl, h.fderiv]
  rfl

/-- The derivative of `H` along `(1, 0)` at `(t, x)` is the `t`-derivative. -/
theorem fderiv_inl_eq_deriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : ℝ × (Fin n → ℝ) → G} {t : ℝ} {x : Fin n → ℝ} (hH : DifferentiableAt ℝ H (t, x)) :
    fderiv ℝ H (t, x) (1, 0) = deriv (fun τ => H (τ, x)) t := by
  have h := (hH.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)).hasDerivAt
  rw [show (fun τ => H (τ, x)) = H ∘ fun τ => (τ, x) from rfl, h.deriv]
  rfl

/-- **The Poincaré lemma on a smoothly contractible open set**: a closed smooth `(s + 1)`-form on
`Ω` is `dv` for a smooth `s`-form `v`, the homotopy operator applied to it. -/
theorem exists_d_eq_of_d_eq_zero_of_isSmoothlyContractible (hΩ : IsOpen Ω) (hc : IsSmoothlyContractible Ω)
    {s : ℕ} {w : Finset (Fin n) → smoothOnZero Ω} (hw : IsFormDegree (s + 1) w)
    (hdw : (smoothFormCalculus hΩ).d w = 0) :
    ∃ v : Finset (Fin n) → smoothOnZero Ω, IsFormDegree s v ∧ (smoothFormCalculus hΩ).d v = w := by
  classical
  obtain ⟨H, x₀, U, hU, hIU, hH, hHΩ, hH1, hH0⟩ := hc
  -- the coefficients and the form `W`
  set wf : Finset (Fin n) → (Fin n → ℝ) → ℝ := fun A => ((w A : smoothOnZero Ω) : _ → ℝ)
  have hwf : ∀ A, ContDiffOn ℝ ∞ (wf A) Ω := fun A => (w A).2.1
  set W : (Fin n → ℝ) → (Fin n → ℝ) [⋀^Fin (s + 1)]→L[ℝ] ℝ := fun y => formToAlt (s + 1) (fun A => wf A y)
  have hWs : ContDiffOn ℝ ∞ W Ω := contDiffOn_formToAlt hwf
  have hWd : ∀ y ∈ Ω, DifferentiableAt ℝ W y := fun y hy =>
    (hWs.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have hcoef : ∀ y B, altCoeff (W y) B = wf B y := fun y B => by
    by_cases hB : B.card = s + 1
    · exact altCoeff_formToAlt _ hB
    · rw [altCoeff, altCoeffWith_of_card_ne _ _ hB]
      show 0 = ((w B : smoothOnZero Ω) : _ → ℝ) y
      rw [hw B hB]; rfl
  have hdW : ∀ y ∈ Ω, extDeriv W y = 0 := fun y hy => by
    refine eq_zero_of_altCoeff fun B hB => ?_
    rw [altCoeff, altCoeffWith_extDeriv _ (hWd y hy) B hB]
    have h := congrArg (fun f : smoothOnZero Ω => (f : (Fin n → ℝ) → ℝ) y) (congrFun hdw B)
    simp only [Pi.zero_apply, Submodule.coe_zero] at h
    rw [coe_d_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hcoef]
    rw [smoothOnZeroPartial_apply_of_mem hΩ _ _ hy]
  -- the pulled-back form on the cylinder
  set V : Set (ℝ × (Fin n → ℝ)) := U ∩ H ⁻¹' Ω
  have hV : IsOpen V := hH.continuousOn.isOpen_inter_preimage hU hΩ
  have hIV : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Ω, (t, x) ∈ V := fun t ht x hx =>
    ⟨hIU ⟨ht, hx⟩, hHΩ t ht x hx⟩
  have hHd : ∀ p ∈ V, ContDiffAt ℝ ∞ H p := fun p hp => hH.contDiffAt (hU.mem_nhds hp.1)
  set η : ℝ × (Fin n → ℝ) → (ℝ × (Fin n → ℝ)) [⋀^Fin (s + 1)]→L[ℝ] ℝ :=
    fun p => (W (H p)).compContinuousLinearMap (fderiv ℝ H p)
  have hηd : ∀ p ∈ V, DifferentiableAt ℝ η p := fun p hp =>
    DifferentiableAt.continuousAlternatingMapCompContinuousLinearMap
      (f := fun p => W (H p)) ((hWd _ hp.2).comp p ((hHd p hp).differentiableAt (by simp)))
      (((hHd p hp).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))
  have hdη : ∀ p ∈ V, extDeriv η p = 0 := fun p hp => by
    rw [extDeriv_pullback (hWd _ hp.2) (hHd p hp) (by simp), hdW _ hp.2]
    rfl
  -- the scalar evaluations are smooth
  have hηs : ∀ v : Fin (s + 1) → ℝ × (Fin n → ℝ), ContDiffOn ℝ ∞ (fun p => η p v) V := by
    intro v
    have hfd : ContDiffOn ℝ ∞ (fun p => fderiv ℝ H p) V :=
      (hH.fderiv_of_isOpen hU (m := ∞) (by simp)).mono Set.inter_subset_left
    have e : (fun p => η p v) = fun p => ∑ A : {A : Finset (Fin n) // A.card = s + 1},
        wf A.1 (H p) * dxAlt (fun k => A.1.orderEmbOfFin A.2 k) (fun k => fderiv ℝ H p (v k)) := by
      funext p
      simp only [η, ContinuousAlternatingMap.compContinuousLinearMap_apply, W, formToAlt_apply]
      rfl
    rw [e]
    refine ContDiffOn.sum fun A _ => ((hwf A.1).comp (hH.mono Set.inter_subset_left)
      fun p hp => hp.2).mul ?_
    exact (dxAlt _).toContinuousMultilinearMap.contDiff.comp_contDiffOn
      (contDiffOn_pi.2 fun k => hfd.clm_apply contDiffOn_const)
  -- the coefficients along `∂_t` and along `(0, eᵢ)`
  set u : Fin n → ℝ × (Fin n → ℝ) := fun i => (0, stdBasis i)
  set g : Finset (Fin n) → ℝ × (Fin n → ℝ) → ℝ := fun B p => altCoeffWith u (η p) B
  set kf : Finset (Fin n) → ℝ × (Fin n → ℝ) → ℝ := fun A p => consCoeff (1, 0) u (η p) A
  have hgs : ∀ B, ContDiffOn ℝ ∞ (g B) V := fun B => by
    by_cases hB : B.card = s + 1
    · simp only [g, altCoeffWith_of_card _ _ hB]; exact hηs _
    · simp only [g, altCoeffWith_of_card_ne _ _ hB]; exact contDiffOn_const
  have hks : ∀ A, ContDiffOn ℝ ∞ (kf A) V := fun A => by
    by_cases hA : A.card = s
    · simp only [kf, consCoeff_of_card _ _ _ hA]; exact hηs _
    · simp only [kf, consCoeff, hA, ↓reduceDIte]; exact contDiffOn_const
  have hkey : ∀ p ∈ V, ∀ B, B.card = s + 1 → fderiv ℝ (g B) p (1, 0) =
      ∑ i ∈ B, wedgeSign i (B.erase i) * fderiv ℝ (kf (B.erase i)) p (u i) := fun p hp B hB => by
    have h := extDeriv_cons_apply (1, 0) u (hηd p hp) B hB
    rw [hdη p hp] at h
    exact sub_eq_zero.1 h.symm
  -- the values at the ends
  have hg1 : ∀ x ∈ Ω, ∀ B, g B (1, x) = wf B x := fun x hx B => by
    by_cases hB : B.card = s + 1
    · have hd : DifferentiableAt ℝ H (1, x) :=
        (hHd _ (hIV 1 ⟨zero_le_one, le_rfl⟩ x hx)).differentiableAt (by simp)
      have he : (fun y => H (1, y)) =ᶠ[𝓝 x] id :=
        Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => hH1 y hy
      simp only [g, altCoeffWith_of_card _ _ hB, η, ContinuousAlternatingMap.compContinuousLinearMap_apply,
        hH1 x hx]
      rw [← hcoef x B, altCoeff, altCoeffWith_of_card _ _ hB]
      congr 1
      funext k
      simp only [Function.comp_apply, u]
      rw [fderiv_inr_of_eventuallyEq hd he]
      simp
    · simp only [g, altCoeffWith_of_card_ne _ _ hB]
      show (0 : ℝ) = ((w B : smoothOnZero Ω) : _ → ℝ) x
      rw [hw B hB]; rfl
  have hg0 : ∀ x ∈ Ω, ∀ B, g B (0, x) = 0 := fun x hx B => by
    by_cases hB : B.card = s + 1
    · have hd : DifferentiableAt ℝ H (0, x) :=
        (hHd _ (hIV 0 ⟨le_rfl, zero_le_one⟩ x hx)).differentiableAt (by simp)
      have he : (fun y => H (0, y)) =ᶠ[𝓝 x] fun _ => x₀ :=
        Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => hH0 y hy
      simp only [g, altCoeffWith_of_card _ _ hB, η, ContinuousAlternatingMap.compContinuousLinearMap_apply]
      refine (W (H (0, x))).map_coord_zero 0 ?_
      simp only [Function.comp_apply, u]
      rw [fderiv_inr_of_eventuallyEq hd he]
      simp
    · simp only [g, altCoeffWith_of_card_ne _ _ hB]
  -- the primitive
  set Wq : Set ((Fin n → ℝ) × ℝ) := {q | (q.2, q.1) ∈ V}
  have hWq : IsOpen Wq := hV.preimage (by fun_prop)
  set K : Finset (Fin n) → (Fin n → ℝ) × ℝ → ℝ := fun A q => kf A (q.2, q.1)
  have hKs : ∀ A, ContDiffOn ℝ ∞ (K A) Wq := fun A =>
    (hks A).comp (by fun_prop : ContDiff ℝ ∞ fun q : (Fin n → ℝ) × ℝ => (q.2, q.1)).contDiffOn
      fun q hq => hq
  have hUW : ∀ x ∈ Ω, ∀ a : I, (x, (a : ℝ)) ∈ Wq := fun x hx a => hIV a ⟨a.2.1, a.2.2⟩ x hx
  set c : Finset (Fin n) → (Fin n → ℝ) → ℝ := fun A x => ∫ a : I, (1 : ℝ) * K A (x, (a : ℝ))
  have hcs : ∀ A, ContDiffOn ℝ ∞ (c A) Ω := fun A =>
    contDiffOn_integral_of_contDiffOn hWq (hKs A) continuous_subtype_val continuous_const hΩ hUW
  have hcd : ∀ A, ∀ x ∈ Ω, ∀ i, fderiv ℝ (c A) x (stdBasis i) =
      ∫ a : I, fderiv ℝ (kf A) ((a : ℝ), x) (u i) := fun A x hx i => by
    rw [fderiv_integral_apply_of_contDiffOn hWq (hKs A) continuous_subtype_val continuous_const hΩ
      hUW hx]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    have hdk : DifferentiableAt ℝ (kf A) ((a : ℝ), x) :=
      ((hks A).contDiffAt (hV.mem_nhds (hIV a ⟨a.2.1, a.2.2⟩ x hx))).differentiableAt (by simp)
    have hsw : HasFDerivAt (fun q : (Fin n → ℝ) × ℝ => (q.2, q.1))
        ((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)) (x, (a : ℝ)) :=
      hasFDerivAt_snd.prodMk hasFDerivAt_fst
    have h := (hdk.hasFDerivAt.comp (x, (a : ℝ)) hsw).fderiv
    simp only [one_mul, K]
    rw [show (fun q : (Fin n → ℝ) × ℝ => kf A (q.2, q.1)) = kf A ∘ fun q => (q.2, q.1) from rfl, h]
    rfl
  -- `dc = w`
  have hdc : ∀ x ∈ Ω, ∀ B, B.card = s + 1 →
      ∑ i ∈ B, wedgeSign i (B.erase i) * fderiv ℝ (c (B.erase i)) x (stdBasis i) = wf B x := by
    intro x hx B hB
    have hint : ∀ A i, Integrable (fun a : I => fderiv ℝ (kf A) ((a : ℝ), x) (u i)) := fun A i =>
      (((hks A).continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const
        |>.comp_continuous (by fun_prop : Continuous fun a : I => ((a : ℝ), x))
          fun a : I => hIV a ⟨a.2.1, a.2.2⟩ x hx).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp only [hcd _ x hx]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun i _ => (hint _ i).const_mul _]
    rw [show (fun a : I => ∑ i ∈ B, wedgeSign i (B.erase i) * fderiv ℝ (kf (B.erase i)) ((a : ℝ), x) (u i))
        = fun a : I => fderiv ℝ (g B) ((a : ℝ), x) (1, 0) from
      funext fun a => (hkey _ (hIV a ⟨a.2.1, a.2.2⟩ x hx) B hB).symm]
    have hgd : ∀ τ ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (g B) (τ, x) := fun τ hτ =>
      ((hgs B).contDiffAt (hV.mem_nhds (hIV τ hτ x hx))).differentiableAt (by simp)
    rw [show (fun a : I => fderiv ℝ (g B) ((a : ℝ), x) (1, 0)) =
        fun a : I => deriv (fun τ => g B (τ, x)) a from
      funext fun a => fderiv_inl_eq_deriv (hgd a ⟨a.2.1, a.2.2⟩)]
    rw [integral_unitInterval_eq_intervalIntegral' (fun τ => deriv (fun τ => g B (τ, x)) τ)]
    have hφ : ContDiffOn ℝ ∞ (fun τ => g B (τ, x)) {τ | (τ, x) ∈ V} :=
      (hgs B).comp (by fun_prop : ContDiff ℝ ∞ fun τ : ℝ => (τ, x)).contDiffOn fun τ hτ => hτ
    have hVt : IsOpen {τ : ℝ | (τ, x) ∈ V} := hV.preimage (by fun_prop)
    have hsub : Set.uIcc (0 : ℝ) 1 ⊆ {τ | (τ, x) ∈ V} := by
      rw [Set.uIcc_of_le zero_le_one]; exact fun τ hτ => hIV τ hτ x hx
    rw [intervalIntegral.integral_deriv_eq_sub (fun τ hτ =>
        (hφ.contDiffAt (hVt.mem_nhds (hsub hτ))).differentiableAt (by simp))
      ((hφ.continuousOn_deriv_of_isOpen hVt (by simp)).mono hsub).intervalIntegrable,
      hg1 x hx, hg0 x hx, sub_zero]
  -- assemble
  refine ⟨fun A => if hA : A.card = s then ⟨Ω.indicator (c A), indicator_mem_smoothOnZero (hcs A)⟩
    else 0, fun A hA => by simp [hA], ?_⟩
  funext B
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ Ω
  · rw [coe_d_apply]
    by_cases hB : B.card = s + 1
    · show _ = wf B x
      rw [← hdc x hx B hB]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hc' : (B.erase i).card = s := by rw [Finset.card_erase_of_mem hi, hB]; rfl
      simp only [hc', ↓reduceDIte]
      rw [smoothOnZeroPartial_apply_of_mem hΩ _ _ hx]
      congr 1
      exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (stdBasis i))
        (fderiv_indicator_of_mem hΩ _ hx)
    · rw [show w B = 0 from hw B hB]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hc' : (B.erase i).card ≠ s := by
        rw [Finset.card_erase_of_mem hi]
        have := Finset.card_pos.2 ⟨i, hi⟩
        omega
      simp [hc']
  · rw [((smoothFormCalculus hΩ).d _ B).2.2 x hx, (w B).2.2 x hx]

end Homotopy

end ClassicalAnalysis
