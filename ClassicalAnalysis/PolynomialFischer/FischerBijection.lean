/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PolynomialFischer.IsobaricFischer

/-!
# Fischer's bijection (50)

[Fis18, §6 III, eq. (50), p. 42]: give the variables positive weights; for every real `f ≠ 0`,
isobaric or not, with `f_min` its component of least weight (`lowestComponent`), the map

`G′ ↦ f(∂)(f_min G′)`

is a bijection of `ℝ[x]` (`fischerBijectionMap_bijective`). In particular `f(∂)` is onto, the
statement Fischer sharpens (`fischerOperator_surjective`, `PolynomialFischer/FischerTheorem.lean`).

## The argument

* **Injective** (`fischerBijectionMap_injective`, any real weights): a monomial of `p(∂) h` is
  `β` with `β + α` a monomial of `h` for a monomial `α` of `p`. Split `f = f_min + (f − f_min)`
  and `G′ = G′_top + (G′ − G′_top)` at the top weight `s` of `G′`: then
  `f(∂)(f_min G′) = f_min(∂)(f_min G′_top) + R` with every monomial of `R` lighter than `s`, while
  `f_min(∂)(f_min G′_top)` is isobaric of weight `s` and nonzero, by the positivity of the Fischer
  form (`mul_eq_zero_of_fischerOperator_mul_eq_zero`).
* **Onto**: the map does not raise the weight (`fischerBijectionMap_mem_weightLeSubmodule`), so it
  maps each space of polynomials of weight at most `B`, finite-dimensional for positive weights
  (`finiteDimensional_weightLeSubmodule`), injectively into itself, hence onto it.

The source proves surjectivity by descending on the weight of the top component, solving
`G_top = f̄_min(∂)(f_min H)` with the isobaric theorem; the dimension argument replaces the descent.
The source's coefficients are complex with `f̄`; here they are real.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial

variable {n : ℕ} {w : Fin n → ℝ}

/-- The polynomials all of whose monomials have weight at most `B`. -/
def weightLeSubmodule (w : Fin n → ℝ) (B : ℝ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) where
  carrier := {P | ∀ d ∈ P.support, Finsupp.weight w d ≤ B}
  add_mem' {P Q} hP hQ d hd := by
    rcases Finset.mem_union.mp (support_add hd) with h | h
    · exact hP d h
    · exact hQ d h
  zero_mem' d hd := by simp at hd
  smul_mem' c P hP d hd := hP d (support_smul hd)

theorem finiteDimensional_weightLeSubmodule (hw : ∀ i, 0 < w i) (B : ℝ) :
    FiniteDimensional ℝ (weightLeSubmodule w B) := by
  have hfin := finite_setOf_weight_le hw B
  refine FiniteDimensional.of_injective (V₂ := hfin.toFinset → ℝ)
    { toFun := fun P d => (P : MvPolynomial (Fin n) ℝ).coeff d
      map_add' := fun P Q => by ext d; simp
      map_smul' := fun c P => by ext d; simp } ?_
  intro P Q h
  refine Subtype.ext (MvPolynomial.ext _ _ fun d => ?_)
  by_cases hd : Finsupp.weight w d ≤ B
  · exact congrFun h ⟨d, hfin.mem_toFinset.mpr hd⟩
  · rw [notMem_support_iff.mp fun h' => hd (P.2 d h'), notMem_support_iff.mp fun h' => hd (Q.2 d h')]

/-- A monomial of `p(∂) h` comes from one of `p` and one of `h`: `β + α ∈ supp h`, `α ∈ supp p`. -/
theorem exists_mem_support_of_mem_support_fischerOperator {p h : MvPolynomial (Fin n) ℝ}
    {β : Fin n →₀ ℕ} (hβ : β ∈ (fischerOperator n p h).support) :
    ∃ α ∈ p.support, β + α ∈ h.support := by
  obtain ⟨α, hα, hβα⟩ := exists_of_coeff_fischerOperator_ne_zero (mem_support_iff.mp hβ)
  exact ⟨α, mem_support_iff.mpr hα, mem_support_iff.mpr hβα⟩

/-- A monomial of `f g` has the weight of a monomial of `f` plus one of `g`. -/
theorem exists_weight_eq_of_mem_support_mul {f g : MvPolynomial (Fin n) ℝ} {d : Fin n →₀ ℕ}
    (hd : d ∈ (f * g).support) :
    ∃ γ ∈ f.support, ∃ δ ∈ g.support, Finsupp.weight w d = Finsupp.weight w γ + Finsupp.weight w δ := by
  classical
  obtain ⟨γ, hγ, δ, hδ, rfl⟩ := Finset.mem_add.mp (support_mul f g hd)
  exact ⟨γ, hγ, δ, hδ, map_add _ _ _⟩

variable (w) in
/-- The least weight of a monomial of `f ≠ 0`. -/
def minWeight (f : MvPolynomial (Fin n) ℝ) (hf : f ≠ 0) : ℝ :=
  (f.support.image (Finsupp.weight w)).min' ((Finset.image_nonempty).mpr (support_nonempty.mpr hf))

theorem minWeight_le {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) {α : Fin n →₀ ℕ} (hα : α ∈ f.support) :
    minWeight w f hf ≤ Finsupp.weight w α :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hα)

variable (w) in
/-- `f_min`, the component of `f` of least weight [Fis18, §6 III, p. 42]. -/
def lowestComponent (f : MvPolynomial (Fin n) ℝ) (hf : f ≠ 0) : MvPolynomial (Fin n) ℝ :=
  weightedHomogeneousComponent w (minWeight w f hf) f

theorem lowestComponent_isWeightedHomogeneous {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) :
    (lowestComponent w f hf).IsWeightedHomogeneous w (minWeight w f hf) :=
  weightedHomogeneousComponent_isWeightedHomogeneous _ _

theorem lowestComponent_ne_zero {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) :
    lowestComponent w f hf ≠ 0 := by
  classical
  obtain ⟨α, hα, hαw⟩ := Finset.mem_image.mp (Finset.min'_mem (f.support.image (Finsupp.weight w))
    ((Finset.image_nonempty).mpr (support_nonempty.mpr hf)))
  intro h0
  have := congrArg (fun p : MvPolynomial (Fin n) ℝ => p.coeff α) h0
  simp only [lowestComponent, coeff_weightedHomogeneousComponent, hαw, minWeight] at this
  simp only [ite_true] at this
  exact mem_support_iff.mp hα (by simpa using this)

/-- The other monomials of `f` are heavier. -/
theorem minWeight_lt_of_mem_support_sub {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0)
    {α : Fin n →₀ ℕ} (hα : α ∈ (f - lowestComponent w f hf).support) :
    minWeight w f hf < Finsupp.weight w α := by
  classical
  rw [mem_support_iff, show (f - lowestComponent w f hf).coeff α =
    f.coeff α - (lowestComponent w f hf).coeff α by simp, lowestComponent,
    coeff_weightedHomogeneousComponent] at hα
  by_cases he : Finsupp.weight w α = minWeight w f hf
  · rw [ite_eq_left he, sub_self] at hα; exact absurd rfl hα
  · rw [ite_eq_right he, sub_zero] at hα
    exact lt_of_le_of_ne (minWeight_le hf (mem_support_iff.mpr hα)) (Ne.symm he)

variable (w) in
/-- **Fischer's map (50)** [Fis18, §6 III, p. 42]: `G′ ↦ f(∂)(f_min G′)`. -/
def fischerBijectionMap (f : MvPolynomial (Fin n) ℝ) (hf : f ≠ 0) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  fischerOperator n f ∘ₗ LinearMap.mulLeft ℝ (lowestComponent w f hf)

theorem fischerBijectionMap_apply (f : MvPolynomial (Fin n) ℝ) (hf : f ≠ 0) (G : MvPolynomial (Fin n) ℝ) :
    fischerBijectionMap w f hf G = fischerOperator n f (lowestComponent w f hf * G) := rfl

/-- The weight of a monomial of `f_min G` is `m + ` a weight of `G`. -/
theorem weight_of_mem_support_lowestComponent_mul {f G : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0)
    {d : Fin n →₀ ℕ} (hd : d ∈ (lowestComponent w f hf * G).support) :
    ∃ δ ∈ G.support, Finsupp.weight w d = minWeight w f hf + Finsupp.weight w δ := by
  obtain ⟨γ, hγ, δ, hδ, he⟩ := exists_weight_eq_of_mem_support_mul (w := w) hd
  exact ⟨δ, hδ, by rw [he, lowestComponent_isWeightedHomogeneous hf (mem_support_iff.mp hγ)]⟩

/-- `f(∂)(f_min ·)` does not raise the weight. -/
theorem fischerBijectionMap_mem_weightLeSubmodule {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) {B : ℝ}
    {G : MvPolynomial (Fin n) ℝ} (hG : G ∈ weightLeSubmodule w B) :
    fischerBijectionMap w f hf G ∈ weightLeSubmodule w B := by
  intro β hβ
  obtain ⟨α, hα, hβα⟩ := exists_mem_support_of_mem_support_fischerOperator hβ
  obtain ⟨δ, hδ, he⟩ := weight_of_mem_support_lowestComponent_mul hf hβα
  have h1 := minWeight_le (w := w) hf hα
  have h2 := hG δ hδ
  rw [map_add] at he
  linarith

/-- **`f(∂)(f_min ·)` is injective**: the top-weight part of `f(∂)(f_min G)` is
`f_min(∂)(f_min G_top) ≠ 0`, every other contribution being lighter. -/
theorem fischerBijectionMap_injective {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) :
    Function.Injective (fischerBijectionMap w f hf) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun G hT => ?_
  by_contra hG
  set m := minWeight w f hf
  set fl := lowestComponent w f hf
  have hne : (G.support.image (Finsupp.weight w)).Nonempty :=
    (Finset.image_nonempty).mpr (support_nonempty.mpr hG)
  set s := (G.support.image (Finsupp.weight w)).max' hne
  have hle : ∀ δ ∈ G.support, Finsupp.weight w δ ≤ s := fun δ hδ =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hδ)
  set Gs := weightedHomogeneousComponent w s G
  have hGs : Gs ≠ 0 := by
    obtain ⟨δ, hδ, hδw⟩ := Finset.mem_image.mp (Finset.max'_mem _ hne)
    intro h0
    have hc : Gs.coeff δ = G.coeff δ := by
      simp only [Gs, coeff_weightedHomogeneousComponent]
      exact ite_eq_left (show Finsupp.weight w δ = s from hδw)
    rw [h0] at hc
    exact mem_support_iff.mp hδ (by simpa using hc.symm)
  have hGr : ∀ δ ∈ (G - Gs).support, Finsupp.weight w δ < s := fun δ hδ => by
    rw [mem_support_iff, show (G - Gs).coeff δ = G.coeff δ - Gs.coeff δ by simp,
      coeff_weightedHomogeneousComponent] at hδ
    by_cases he : Finsupp.weight w δ = s
    · rw [ite_eq_left he, sub_self] at hδ; exact absurd rfl hδ
    · rw [ite_eq_right he, sub_zero] at hδ
      exact lt_of_le_of_ne (hle δ (mem_support_iff.mpr hδ)) he
  -- the top part
  set K := fischerOperator n fl (fl * Gs)
  have hK0 : K ≠ 0 := fun h0 => hGs ((mul_eq_zero.mp
    (mul_eq_zero_of_fischerOperator_mul_eq_zero h0)).resolve_left (lowestComponent_ne_zero hf))
  have hKw : K.IsWeightedHomogeneous w s := by
    have h1 : K.IsWeightedHomogeneous w (m + s - m) :=
      MvPolynomial.IsWeightedHomogeneous.fischerOperator (lowestComponent_isWeightedHomogeneous hf)
        ((lowestComponent_isWeightedHomogeneous hf).mul
          (weightedHomogeneousComponent_isWeightedHomogeneous s G))
    rwa [add_sub_cancel_left] at h1
  -- the rest is lighter
  set R := fischerOperator n fl (fl * (G - Gs)) + fischerOperator n (f - fl) (fl * G)
  have hsplit : fischerBijectionMap w f hf G = K + R := by
    have hfsplit : fischerOperator n f = fischerOperator n fl + fischerOperator n (f - fl) := by
      rw [← fischerOperator_add, add_sub_cancel]
    rw [fischerBijectionMap_apply, hfsplit, LinearMap.add_apply]
    simp only [K, R, mul_sub, map_sub]
    abel
  have hR : ∀ β ∈ R.support, Finsupp.weight w β < s := by
    intro β hβ
    rcases Finset.mem_union.mp (support_add hβ) with h | h
    · obtain ⟨α, hα, hβα⟩ := exists_mem_support_of_mem_support_fischerOperator h
      obtain ⟨δ, hδ, he⟩ := weight_of_mem_support_lowestComponent_mul hf hβα
      have h1 := lowestComponent_isWeightedHomogeneous hf (mem_support_iff.mp hα)
      have h2 := hGr δ hδ
      rw [map_add] at he
      linarith
    · obtain ⟨α, hα, hβα⟩ := exists_mem_support_of_mem_support_fischerOperator h
      obtain ⟨δ, hδ, he⟩ := weight_of_mem_support_lowestComponent_mul hf hβα
      have h1 := minWeight_lt_of_mem_support_sub (w := w) hf hα
      have h2 := hle δ hδ
      rw [map_add] at he
      linarith
  obtain ⟨β, hβ⟩ := support_nonempty.mpr hK0
  have hβs : Finsupp.weight w β = s := hKw (mem_support_iff.mp hβ)
  have hRβ : R.coeff β = 0 := notMem_support_iff.mp fun h => absurd (hR β h) (by rw [hβs]; exact lt_irrefl s)
  have h1 : (K + R).coeff β = 0 := by rw [← hsplit, hT]; simp
  have h2 : (K + R).coeff β = K.coeff β + R.coeff β := by simp
  rw [h2, hRβ, add_zero] at h1
  exact mem_support_iff.mp hβ h1

/-- **Fischer's (50)** [Fis18, §6 III, p. 42]: for positive weights and every real `f ≠ 0`,
`G′ ↦ f(∂)(f_min G′)` is a bijection of `ℝ[x]`. It is injective, and it maps each finite-dimensional
space of polynomials of weight at most `B` into itself, hence onto it. -/
theorem fischerBijectionMap_bijective (hw : ∀ i, 0 < w i) {f : MvPolynomial (Fin n) ℝ} (hf : f ≠ 0) :
    Function.Bijective (fischerBijectionMap w f hf) := by
  classical
  refine ⟨fischerBijectionMap_injective hf, fun G => ?_⟩
  have hnn : ∀ d : Fin n →₀ ℕ, 0 ≤ Finsupp.weight w d := fun d => by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    exact Finset.sum_nonneg fun j _ => smul_nonneg (Nat.cast_nonneg _) (hw j).le
  set B : ℝ := ∑ d ∈ G.support, Finsupp.weight w d
  have hG : G ∈ weightLeSubmodule w B := fun d hd =>
    Finset.single_le_sum (f := fun d => Finsupp.weight w d) (fun d _ => hnn d) hd
  have := finiteDimensional_weightLeSubmodule hw B
  set T : weightLeSubmodule w B →ₗ[ℝ] weightLeSubmodule w B :=
    (fischerBijectionMap w f hf).restrict fun _ hP => fischerBijectionMap_mem_weightLeSubmodule hf hP
  have hTinj : Function.Injective T := fun P Q h =>
    Subtype.ext (fischerBijectionMap_injective hf (congrArg Subtype.val h))
  obtain ⟨P, hP⟩ := LinearMap.injective_iff_surjective.mp hTinj ⟨G, hG⟩
  exact ⟨P, congrArg Subtype.val hP⟩

end ClassicalAnalysis
