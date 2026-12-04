/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PolynomialFischer.FischerPolarUnique
public import ClassicalAnalysis.PolynomialFischer.IsobaricFischer
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Fischer's isobaric polar processes, functions of two rows, kernels

[Fis18, §8 I–II, pp. 49–51; §9, pp. 52–53; §11 I, pp. 61–62]. Give the variables weights
`h₁, …, hₙ`, so that `x^α` has weight `∑ hᵢ αᵢ` (mathlib's `Finsupp.weight`); a polynomial is
*isobaric* of weight `s` when all its monomials have weight `s` (`IsWeightedHomogeneous`, as in
`PolynomialFischer/IsobaricFischer.lean`). Polar processes `f(x; ∂)` are those of `PolynomialFischer/FischerPolar.lean`.

* §8 I, p. 49: a polar process is *isobaric* when it sends isobaric functions to isobaric
  functions. p. 50: `f(x; ∂)` is isobaric exactly when `f(y; z)` is isobaric for the weights
  `hᵢ` on `yᵢ` and `−hᵢ` on `zᵢ` (`polarWeights`), and then a function of weight `s` goes to one
  of weight `s + l`, `l` the weight of `f(y; z)`, which is the weight of the process
  (`MvPolynomial.IsWeightedHomogeneous.polarOperator`,
  `exists_isWeightedHomogeneous_iff_polarOperator`, `eq_of_isWeightedHomogeneous_polarOperator`).
  Fischer's proof of the converse is followed: split a non-isobaric `f(y; z)` into isobaric
  pieces of distinct weights and apply all of them to one power product chosen by Satz 22
  (`exists_monomial_forall_polarOperator_ne_zero`); the weight-`(s + c)` piece of
  `f(x; ∂) x^π` is `f_c(x; ∂) x^π` (`weightedHomogeneousComponent_polarOperator`).
* p. 50: of two transposed processes, if one is isobaric of weight `l`, the other is isobaric of
  weight `−l` (`IsWeightedHomogeneous.rename_sumComm`).
* §8 II, Satz 25, p. 51: an isobaric process of weight `l` and its transpose map the isobaric
  functions of weight `s` and `s + l` into each other and are adjoint for the Fischer form, the
  *Hauptfaltung* — a reciprocal pair in Fischer's sense (p. 49, after Satz 24)
  (`isobaric_reciprocal_pair`); for positive weights both pieces are finite-dimensional
  (`finiteDimensional_weightedHomogeneousSubmodule`).
* §9, pp. 52–53: for a polynomial `A(ξ; x)` in two rows of variables, the *`x`-Schar* is the span
  of the functions of `x` obtained by specializing `ξ`, the *`ξ`-Schar* the span of those
  obtained by specializing `x` (`twoRowXSchar`, `twoRowXiSchar`); they have the same rank
  (`finrank_twoRowXSchar_eq_finrank_twoRowXiSchar`). Fischer argues through shortest
  representations `A = Q₁(ξ) P₁(x) + ⋯ + Q_ρ(ξ) P_ρ(x)` (65); here the two spans are the row and
  the column space of the coefficient matrix (`twoRowXSchar_eq`, `twoRowXiSchar_eq`), the
  specializations reaching every row because distinct monomials are linearly independent
  functions (`span_range_eq_of_forall_eq_sum`), and row rank equals column rank.
* §11 I, (74)–(75), pp. 61–62: for given `f₁(x), …, f_ν(x)` and a finite set `S` of exponents
  `α ∈ ℕ^ν`, the kernel `A(ξ; x) = ∑_{α ∈ S} ξ^α f^α(x) / α!` gives the operations
  `A F = ∑_α [f^α(∂) F]₀ ξ^α / α!` and `B G = ∑_α [∂^α G]₀ f^α(x) / α!`
  (`fischerRelationA`, `fischerRelationB`). They form a reciprocal pair,
  `⟨A F, G⟩ = ⟨F, B G⟩` (`fischerInner_fischerRelationA`), `A F` is built from the `ξ^α`,
  `α ∈ S` (`support_fischerRelationA_subset`), and `B G = G*(f(x))`, `G*` the part of `G` made
  of the power products `ξ^α`, `α ∈ S` (`fischerRelationB_eq_aeval`).

Fischer's coefficients are complex, with `f̄` in place of `f` in one member of each pair; here
they are real. Fischer gives the variables weights `hᵢ > 0`; the statements of §8 I proved here
need no sign condition. The rank of `A(ξ; x)` as the least `ρ` in (65) and the two-row functions
over given Scharen (§9, pp. 53–54) are `PolynomialFischer/FischerTwoRowRank.lean`, and the remaining assertions
of §11 I (`A(F) = (N)`, `B(G) = (M)`, (77)–(79)) are `PolynomialFischer/FischerRelations.lean`; the kernels of linear operations (§10) are
`PolynomialFischer/FischerKernel.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial

variable {n : ℕ} {w : Fin n → ℝ}

/-! ### The weights of `f(y; z)` -/

/-- The weights of the letters of `f(y; z)` [Fis18, §8 I, p. 50]: `hᵢ` on `yᵢ` and `−hᵢ` on
`zᵢ`. -/
def polarWeights (w : Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim w fun i => -w i

/-- The weight of `y^α z^β` is `h(α) − h(β)`. -/
theorem weight_polarWeights (w : Fin n → ℝ) (d : Fin n ⊕ Fin n →₀ ℕ) :
    Finsupp.weight (polarWeights w) d =
      Finsupp.weight w (polarLeft d) - Finsupp.weight w (polarRight d) := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [polarWeights, polarLeft_apply, polarRight_apply, sub_eq_add_neg]

/-- `x^α ∂^β` raises the weight by `h(α) − h(β)`. -/
theorem isWeightedHomogeneous_polarMonomialOperator (d : Fin n ⊕ Fin n →₀ ℕ)
    {F : MvPolynomial (Fin n) ℝ} {s : ℝ} (hF : F.IsWeightedHomogeneous w s) :
    (polarMonomialOperator d F).IsWeightedHomogeneous w
      (s + Finsupp.weight (polarWeights w) d) := by
  rw [polarMonomialOperator, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    weight_polarWeights]
  have h1 : (monomial (polarLeft d) (1 : ℝ)).IsWeightedHomogeneous w
      (Finsupp.weight w (polarLeft d)) := isWeightedHomogeneous_monomial _ _ _ rfl
  have h2 : (monomial (polarRight d) (1 : ℝ)).IsWeightedHomogeneous w
      (Finsupp.weight w (polarRight d)) := isWeightedHomogeneous_monomial _ _ _ rfl
  convert h1.mul (h2.fischerOperator hF) using 1
  ring

/-- **An isobaric `f(y; z)` gives an isobaric process of the same weight**
[Fis18, §8 I, p. 50]: if `f(y; z)` is isobaric of weight `l` for the weights `hᵢ` on `yᵢ` and
`−hᵢ` on `zᵢ`, then `f(x; ∂)` sends every isobaric `F` of weight `s` to one of weight `s + l`. -/
theorem _root_.MvPolynomial.IsWeightedHomogeneous.polarOperator
    {f : MvPolynomial (Fin n ⊕ Fin n) ℝ} {l s : ℝ}
    (hf : f.IsWeightedHomogeneous (polarWeights w) l) {F : MvPolynomial (Fin n) ℝ}
    (hF : F.IsWeightedHomogeneous w s) :
    (ClassicalAnalysis.polarOperator f F).IsWeightedHomogeneous w (s + l) := by
  have hmem : ClassicalAnalysis.polarOperator f F ∈ weightedHomogeneousSubmodule ℝ w (s + l) := by
    rw [ClassicalAnalysis.polarOperator, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun d hd => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    rw [mem_weightedHomogeneousSubmodule, ← hf (mem_support_iff.mp hd)]
    exact isWeightedHomogeneous_polarMonomialOperator d hF
  exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp hmem

theorem polarOperator_zero : polarOperator (0 : MvPolynomial (Fin n ⊕ Fin n) ℝ) = 0 := by
  simp [polarOperator]

/-- The weight-`(s + c)` part of `f(x; ∂) F`, for `F` isobaric of weight `s`, is `f_c(x; ∂) F`,
with `f_c` the part of `f(y; z)` of weight `c`. -/
theorem weightedHomogeneousComponent_polarOperator (f : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    {F : MvPolynomial (Fin n) ℝ} {s : ℝ} (hF : F.IsWeightedHomogeneous w s) (c : ℝ) :
    weightedHomogeneousComponent w (s + c) (polarOperator f F) =
      polarOperator (weightedHomogeneousComponent (polarWeights w) c f) F := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial d a =>
    have hd : monomial d a ∈ weightedHomogeneousSubmodule ℝ (polarWeights w)
        (Finsupp.weight (polarWeights w) d) :=
      (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_monomial _ _ _ rfl)
    have hP : polarOperator (monomial d a) F ∈ weightedHomogeneousSubmodule ℝ w
        (s + Finsupp.weight (polarWeights w) d) := by
      rw [polarOperator_monomial, LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr
        (isWeightedHomogeneous_polarMonomialOperator d hF))
    rw [weightedHomogeneousComponent_of_mem hP, weightedHomogeneousComponent_of_mem hd]
    by_cases hc : c = Finsupp.weight (polarWeights w) d
    · rw [ite_eq_left (by rw [hc]), ite_eq_left hc]
    · rw [ite_eq_right (fun h => hc (add_left_cancel h)), ite_eq_right hc, polarOperator_zero,
        LinearMap.zero_apply]
  | add f g hf hg =>
    rw [polarOperator_add, LinearMap.add_apply, map_add, hf, hg, map_add, polarOperator_add,
      LinearMap.add_apply]

/-- **A polar process is isobaric only if `f(y; z)` is** [Fis18, §8 I, p. 50]: if `f(x; ∂)`
sends every power product `x^π` to an isobaric function, then `f(y; z)` is isobaric for the
weights `hᵢ` on `yᵢ` and `−hᵢ` on `zᵢ`. Fischer's proof: otherwise `f` has nonzero isobaric
pieces `f₁, f₂` of distinct weights `c₁ ≠ c₂`, Satz 22 gives one `x^π` with
`fᵢ(x; ∂) x^π ≠ 0`, and these are the parts of `f(x; ∂) x^π` of the distinct weights
`h(π) + cᵢ`. -/
theorem exists_isWeightedHomogeneous_of_polarOperator {f : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (h : ∀ π : Fin n →₀ ℕ, ∃ t, (polarOperator f (monomial π 1)).IsWeightedHomogeneous w t) :
    ∃ l, f.IsWeightedHomogeneous (polarWeights w) l := by
  classical
  by_contra hne
  push Not at hne
  set w' := polarWeights w
  have hf0 : f ≠ 0 := fun h0 => hne 0 (h0 ▸ isWeightedHomogeneous_zero ℝ w' 0)
  obtain ⟨d₁, hd₁⟩ := support_nonempty.mpr hf0
  obtain ⟨d₂, hd₂, hne₂⟩ : ∃ d₂ ∈ f.support, Finsupp.weight w' d₂ ≠ Finsupp.weight w' d₁ := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.weight w' d₁) fun {d} hd => hall d (mem_support_iff.mpr hd)
  have hcomp : ∀ d ∈ f.support, weightedHomogeneousComponent w' (Finsupp.weight w' d) f ≠ 0 := by
    intro d hd h0
    have := congrArg (fun p : MvPolynomial (Fin n ⊕ Fin n) ℝ => p.coeff d) h0
    exact mem_support_iff.mp hd (by simpa [coeff_weightedHomogeneousComponent] using this)
  set g₁ := weightedHomogeneousComponent w' (Finsupp.weight w' d₁) f
  set g₂ := weightedHomogeneousComponent w' (Finsupp.weight w' d₂) f
  obtain ⟨π, hπ⟩ := exists_monomial_forall_polarOperator_ne_zero {g₁, g₂} id (by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hcomp d₁ hd₁
    · rw [Finset.mem_singleton.mp hg]
      exact hcomp d₂ hd₂)
  obtain ⟨t, ht⟩ := h π
  have hπw : (monomial π (1 : ℝ)).IsWeightedHomogeneous w (Finsupp.weight w π) :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  have key : ∀ d : Fin n ⊕ Fin n →₀ ℕ,
      polarOperator (weightedHomogeneousComponent w' (Finsupp.weight w' d) f)
      (monomial π (1 : ℝ)) ≠ 0 → Finsupp.weight w π + Finsupp.weight w' d = t := by
    intro d hd
    by_contra hneq
    rw [← weightedHomogeneousComponent_polarOperator f hπw,
      weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr ht),
      ite_eq_right hneq] at hd
    exact hd rfl
  have e₁ := key d₁ (hπ g₁ (by simp))
  have e₂ := key d₂ (hπ g₂ (by simp))
  exact hne₂ (add_left_cancel (e₂.trans e₁.symm))

/-- **Isobaric polar processes** [Fis18, §8 I, pp. 49–50]: `f(x; ∂)` sends isobaric functions to
isobaric functions exactly when `f(y; z)` is isobaric for the weights `hᵢ` on `yᵢ` and `−hᵢ` on
`zᵢ`. -/
theorem exists_isWeightedHomogeneous_iff_polarOperator (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    (∃ l, f.IsWeightedHomogeneous (polarWeights w) l) ↔
      ∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
        ∃ t, (polarOperator f F).IsWeightedHomogeneous w t := by
  constructor
  · rintro ⟨l, hl⟩ F s hF
    exact ⟨s + l, hl.polarOperator hF⟩
  · intro h
    exact exists_isWeightedHomogeneous_of_polarOperator fun π =>
      h _ _ (isWeightedHomogeneous_monomial _ _ _ rfl)

/-- **The process and `f(y; z)` have the same weight** [Fis18, §8 I, p. 50]: if `f ≠ 0` is
isobaric of weight `l'` and `f(x; ∂)` raises the weight of every isobaric function by `l`, then
`l = l'`. -/
theorem eq_of_isWeightedHomogeneous_polarOperator {f : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hf0 : f ≠ 0) {l l' : ℝ} (hf : f.IsWeightedHomogeneous (polarWeights w) l')
    (hl : ∀ (F : MvPolynomial (Fin n) ℝ) (s : ℝ), F.IsWeightedHomogeneous w s →
      (polarOperator f F).IsWeightedHomogeneous w (s + l)) : l = l' := by
  obtain ⟨β, hβ⟩ := exists_polarOperator_monomial_ne_zero hf0
  have hβw : (monomial β (1 : ℝ)).IsWeightedHomogeneous w (Finsupp.weight w β) :=
    isWeightedHomogeneous_monomial _ _ _ rfl
  exact add_left_cancel ((hl _ _ hβw).inj_right hβ (hf.polarOperator hβw))

/-- **Transposed processes have opposite weights** [Fis18, §8 I, p. 50]: if `f(y; z)` is
isobaric of weight `l`, then its transpose `f(z; y)`, the letters exchanged, is isobaric of
weight `−l`. -/
theorem _root_.MvPolynomial.IsWeightedHomogeneous.rename_sumComm
    {f : MvPolynomial (Fin n ⊕ Fin n) ℝ} {l : ℝ}
    (hf : f.IsWeightedHomogeneous (polarWeights w) l) :
    (rename (Equiv.sumComm (Fin n) (Fin n)) f).IsWeightedHomogeneous (polarWeights w) (-l) := by
  intro d hd
  set e := Equiv.sumComm (Fin n) (Fin n)
  obtain ⟨d', rfl⟩ : ∃ d', Finsupp.equivMapDomain e d' = d :=
    ⟨Finsupp.equivMapDomain e d, by ext i; simp [e]⟩
  rw [Finsupp.equivMapDomain_eq_mapDomain, coeff_rename_mapDomain _ e.injective] at hd
  rw [← hf hd, weight_polarWeights, weight_polarWeights,
    polarLeft_swap, polarRight_swap]
  ring

/-- **Satz 25 of Fischer** [Fis18, §8 II, Satz 25, p. 51], with real coefficients: for
`f(y; z)` isobaric of weight `l`, the process `A = f(x; ∂)` maps the isobaric functions of weight
`s` into those of weight `s + l`, its transpose `B = f^T(x; ∂)` maps those of weight `s + l` into
those of weight `s`, and `⟨A F, G⟩ = ⟨F, B G⟩`: a reciprocal pair for the Fischer form. -/
theorem isobaric_reciprocal_pair {f : MvPolynomial (Fin n ⊕ Fin n) ℝ} {l s : ℝ}
    (hf : f.IsWeightedHomogeneous (polarWeights w) l) {F G : MvPolynomial (Fin n) ℝ}
    (hF : F.IsWeightedHomogeneous w s) (hG : G.IsWeightedHomogeneous w (s + l)) :
    (polarOperator f F).IsWeightedHomogeneous w (s + l) ∧
      (polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) f) G).IsWeightedHomogeneous w s ∧
      fischerInner (polarOperator f F) G =
        fischerInner F (polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) f) G) := by
  refine ⟨hf.polarOperator hF, ?_, fischerInner_polarOperator f F G⟩
  have := hf.rename_sumComm.polarOperator hG
  rwa [add_neg_cancel_right] at this

/-! ### §11: the operations from the kernel `∑ ξ^α f^α(x) / α!` -/

variable {ν : ℕ}

/-- **Fischer's operation `A`** (75) [Fis18, §11 I, (75), p. 62]: for given `f₁, …, f_ν` and a
finite set `S` of exponents, `A F = ∑_{α ∈ S} [f^α(∂) F]₀ ξ^α / α!`, with
`f^α = f₁^{α₁} ⋯ f_ν^{α_ν}`; the operation of the kernel `∑_α ξ^α f^α(x) / α!` (p. 61). -/
def fischerRelationA (S : Finset (Fin ν →₀ ℕ)) (f : Fin ν → MvPolynomial (Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin ν) ℝ :=
  ∑ α ∈ S, monomial α ((fischerOperator n (aeval f (monomial α (1 : ℝ))) F).coeff 0 /
    fischerWeight α)

/-- **Fischer's operation `B`** (75) [Fis18, §11 I, (75), p. 62]:
`B G = ∑_{α ∈ S} [∂^α G]₀ f^α(x) / α!`. -/
def fischerRelationB (S : Finset (Fin ν →₀ ℕ)) (f : Fin ν → MvPolynomial (Fin n) ℝ)
    (G : MvPolynomial (Fin ν) ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ S, ((fischerOperator ν (monomial α 1) G).coeff 0 / fischerWeight α) •
    aeval f (monomial α (1 : ℝ))

/-- `⟨ξ^α, G⟩ = α! · (coefficient of ξ^α in G)`. -/
theorem fischerInner_monomial_one (α : Fin ν →₀ ℕ) (G : MvPolynomial (Fin ν) ℝ) :
    fischerInner (monomial α 1) G = fischerWeight α * G.coeff α := by
  classical
  rw [fischerInner_eq_sum (s := {α}) support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, ite_eq_left rfl, mul_one]

/-- `A F` is made of the power products `ξ^α`, `α ∈ S`: it lies in Fischer's `(G*)`, (74),
[Fis18, §11 I, (74), p. 62]. -/
theorem support_fischerRelationA_subset (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ) :
    (fischerRelationA S f F).support ⊆ S := by
  classical
  intro β hβ
  by_contra hβS
  rw [mem_support_iff, fischerRelationA, coeff_sum, Finset.sum_eq_zero] at hβ
  · exact hβ rfl
  · intro α hα
    rw [coeff_monomial, ite_eq_right (by rintro rfl; exact hβS hα)]

/-- **`A` and `B` form a reciprocal pair** [Fis18, §11 I, p. 62]: `⟨A F, G⟩ = ⟨F, B G⟩` for the
Fischer forms in `ξ` and in `x`, both sides being `∑_α ⟨f^α, F⟩ ⟨ξ^α, G⟩ / α!`. -/
theorem fischerInner_fischerRelationA (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ)
    (G : MvPolynomial (Fin ν) ℝ) :
    fischerInner (fischerRelationA S f F) G = fischerInner F (fischerRelationB S f G) := by
  rw [fischerRelationA, fischerRelationB, fischerInner_sum_left, fischerInner_sum_right]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [fischerInner_smul_right, coeff_zero_fischerOperator, coeff_zero_fischerOperator,
    ← mul_one ((fischerInner (aeval f (monomial α 1)) F) / fischerWeight α), ← smul_eq_mul,
    ← smul_monomial, fischerInner_smul_left, fischerInner_comm _ F]
  ring

/-- **`B G = G*(f(x))`** [Fis18, §11 I, p. 62]: with `G*(ξ) = ∑_{α ∈ S} (coefficient of ξ^α in
G) ξ^α` the part of `G` made of the power products of `S`, `B G` is `G*` evaluated at
`ξ = f(x)`. -/
theorem fischerRelationB_eq_aeval (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) (G : MvPolynomial (Fin ν) ℝ) :
    fischerRelationB S f G = aeval f (∑ α ∈ S, monomial α (G.coeff α)) := by
  rw [fischerRelationB, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_zero_fischerOperator, fischerInner_monomial_one,
    mul_div_cancel_left₀ _ (fischerWeight_ne_zero α), ← mul_one (G.coeff α), ← smul_eq_mul,
    ← smul_monomial, map_smul, smul_eq_mul, mul_one]

/-! ### §9: functions of two rows of variables -/

/-- The specialization `A(p; x)` of a function `A(ξ; x)` of `ξ₁, …, ξ_ν; x₁, …, xₙ` at the
point `ξ = p` [Fis18, §9, p. 52]. -/
def twoRowSpecRight (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin ν → ℝ) :
    MvPolynomial (Fin n) ℝ :=
  aeval (Sum.elim (fun i => C (p i)) X) A

/-- The specialization `A(ξ; q)` at the point `x = q` [Fis18, §9, p. 53]. -/
def twoRowSpecLeft (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (q : Fin n → ℝ) :
    MvPolynomial (Fin ν) ℝ :=
  aeval (Sum.elim X fun j => C (q j)) A

/-- **The `x`-Schar** of `A(ξ; x)` [Fis18, §9, p. 52]: the span of the functions of `x` alone
obtained from `A` by specializing `ξ`. -/
def twoRowXSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  Submodule.span ℝ (Set.range (twoRowSpecRight A))

/-- **The `ξ`-Schar** of `A(ξ; x)` [Fis18, §9, p. 53], obtained by specializing `x`. -/
def twoRowXiSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    Submodule ℝ (MvPolynomial (Fin ν) ℝ) :=
  Submodule.span ℝ (Set.range (twoRowSpecLeft A))

/-- The `ξ`-exponents occurring in `A(ξ; x)`. -/
def twoRowLeftExps (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) : Finset (Fin ν →₀ ℕ) :=
  A.support.image fun d => (Finsupp.sumFinsuppEquivProdFinsupp d).1

/-- The `x`-exponents occurring in `A(ξ; x)`. -/
def twoRowRightExps (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) : Finset (Fin n →₀ ℕ) :=
  A.support.image fun d => (Finsupp.sumFinsuppEquivProdFinsupp d).2

/-- The coefficient matrix of `A(ξ; x) = ∑ c_{ab} ξ^a x^b`, rows `a`, columns `b`. -/
def twoRowMatrix (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    Matrix (twoRowLeftExps A) (twoRowRightExps A) ℝ :=
  Matrix.of fun a b => A.coeff (Finsupp.sumElim (a : Fin ν →₀ ℕ) (b : Fin n →₀ ℕ))

theorem twoRowMatrix_apply (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (a : twoRowLeftExps A)
    (b : twoRowRightExps A) :
    twoRowMatrix A a b = A.coeff (Finsupp.sumElim (a : Fin ν →₀ ℕ) (b : Fin n →₀ ℕ)) :=
  rfl

/-- `v ↦ ∑_{b ∈ S} v_b x^b`. -/
def finsetMonomialMap {m : ℕ} (S : Finset (Fin m →₀ ℕ)) : (S → ℝ) →ₗ[ℝ] MvPolynomial (Fin m) ℝ where
  toFun v := ∑ b : S, v b • monomial (b : Fin m →₀ ℕ) (1 : ℝ)
  map_add' v v' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem coeff_finsetMonomialMap {m : ℕ} (S : Finset (Fin m →₀ ℕ)) (v : S → ℝ) (b : S) :
    (finsetMonomialMap S v).coeff b = v b := by
  classical
  simp only [finsetMonomialMap, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_smul,
    coeff_monomial, smul_eq_mul]
  rw [Finset.sum_eq_single b (fun c _ hc => by rw [ite_eq_right (fun h => hc (Subtype.ext h)),
    mul_zero]) (by simp), ite_eq_left rfl, mul_one]

theorem finsetMonomialMap_injective {m : ℕ} (S : Finset (Fin m →₀ ℕ)) :
    Function.Injective (finsetMonomialMap S) := fun v v' h => funext fun b => by
  rw [← coeff_finsetMonomialMap S v b, h, coeff_finsetMonomialMap]

theorem aeval_monomial_sumElim {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (g : Fin ν ⊕ Fin n → R) (a : Fin ν →₀ ℕ) (b : Fin n →₀ ℕ) :
    aeval g (monomial (Finsupp.sumElim a b) (1 : ℝ)) =
      aeval (g ∘ Sum.inl) (monomial a (1 : ℝ)) * aeval (g ∘ Sum.inr) (monomial b (1 : ℝ)) := by
  simp only [aeval_monomial, map_one, one_mul]
  rw [Finsupp.prod_sumElim]
  rfl

/-- Expanding `A(ξ; x)` along its coefficient matrix, under any evaluation. -/
theorem aeval_eq_sum_twoRowMatrix {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (g : Fin ν ⊕ Fin n → R) :
    aeval g A = ∑ a : twoRowLeftExps A, ∑ b : twoRowRightExps A,
      A.coeff (Finsupp.sumElim (a : Fin ν →₀ ℕ) (b : Fin n →₀ ℕ)) • (aeval (g ∘ Sum.inl)
      (monomial (a : Fin ν →₀ ℕ) (1 : ℝ)) *
        aeval (g ∘ Sum.inr) (monomial (b : Fin n →₀ ℕ) (1 : ℝ))) := by
  classical
  set e := @Finsupp.sumFinsuppEquivProdFinsupp (Fin ν) (Fin n) ℕ _
  have hsub : A.support.image e ⊆ twoRowLeftExps A ×ˢ twoRowRightExps A := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hd, Finset.mem_image_of_mem _ hd⟩
  simp only [Finset.univ_eq_attach]
  rw [Finset.sum_attach (twoRowLeftExps A) (fun a => ∑ b ∈ (twoRowRightExps A).attach,
    A.coeff (Finsupp.sumElim a b) • (aeval (g ∘ Sum.inl) (monomial a (1 : ℝ)) *
      aeval (g ∘ Sum.inr) (monomial (b : Fin n →₀ ℕ) (1 : ℝ))))]
  conv_rhs =>
    enter [2, a]
    rw [Finset.sum_attach (twoRowRightExps A) (fun b =>
      A.coeff (Finsupp.sumElim a b) • (aeval (g ∘ Sum.inl) (monomial a (1 : ℝ)) *
        aeval (g ∘ Sum.inr) (monomial b (1 : ℝ))))]
  rw [← Finset.sum_product' (f := fun a b => A.coeff (Finsupp.sumElim a b) •
    (aeval (g ∘ Sum.inl) (monomial a (1 : ℝ)) * aeval (g ∘ Sum.inr) (monomial b (1 : ℝ)))),
    ← Finset.sum_subset hsub, Finset.sum_image (fun d _ d' _ h => e.injective h)]
  · conv_lhs => rw [A.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hd : Finsupp.sumElim (e d).1 (e d).2 = d := e.symm_apply_apply d
    rw [← aeval_monomial_sumElim, hd, ← map_smul, smul_monomial, smul_eq_mul, mul_one]
  · intro x _ hx
    have hx0 : A.coeff (Finsupp.sumElim x.1 x.2) = 0 := by
      by_contra hne
      exact hx (Finset.mem_image.mpr ⟨_, mem_support_iff.mpr hne, e.apply_symm_apply x⟩)
    rw [hx0, zero_smul]

theorem aeval_C_comp (p : Fin ν → ℝ) (q : MvPolynomial (Fin ν) ℝ) :
    aeval (fun i => (C (p i) : MvPolynomial (Fin n) ℝ)) q = C (eval p q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add q r hq hr => simp [hq, hr]
  | mul_X q i hq => simp [hq]

/-- The span of `∑_a p^a R_a` over all points `p` is the span of the `R_a`: the monomials `p^a`
are linearly independent functions of `p`. -/
theorem span_range_eq_of_forall_eq_sum {m k : ℕ} {S : Finset (Fin k →₀ ℕ)}
    (spec : (Fin k → ℝ) → MvPolynomial (Fin m) ℝ) (R : S → MvPolynomial (Fin m) ℝ)
    (h : ∀ p, spec p = ∑ a : S, eval p (monomial (a : Fin k →₀ ℕ) (1 : ℝ)) • R a) :
    Submodule.span ℝ (Set.range spec) = Submodule.span ℝ (Set.range R) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨p, rfl⟩
    rw [h]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rintro _ ⟨a, rfl⟩
    by_contra hnot
    obtain ⟨φ', hφa, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have h0 : ∀ p, φ' (spec p) = 0 := fun p => by
      have hm : φ' (spec p) ∈ (Submodule.span ℝ (Set.range spec)).map φ' :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨p, rfl⟩)
      rw [hφW] at hm
      exact (Submodule.mem_bot ℝ).mp hm
    have hQ : finsetMonomialMap S (fun a => φ' (R a)) = 0 := MvPolynomial.funext fun p => by
      have := h0 p
      rw [h, map_sum] at this
      simp only [map_smul, smul_eq_mul] at this
      simp only [finsetMonomialMap, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zero,
        smul_eval, ← this]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    have := coeff_finsetMonomialMap S (fun a => φ' (R a)) a
    rw [hQ] at this
    exact hφa (by simpa using this.symm)

/-- The span of the rows `∑_b M_{ab} x^b` has the dimension of the row rank of `M`. -/
theorem finrank_span_range_finsetMonomialMap {m : ℕ} {ι : Type*} [Fintype ι]
    (S : Finset (Fin m →₀ ℕ)) (M : Matrix ι S ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range fun i => finsetMonomialMap S (M i))) =
      M.rank := by
  rw [Matrix.rank_eq_finrank_span_row, Set.range_comp' (finsetMonomialMap S) M,
    ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective _ (finsetMonomialMap_injective S) _).finrank_eq.symm

/-- The rows of the coefficient matrix span the `x`-Schar. -/
theorem twoRowXSchar_eq (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    twoRowXSchar A = Submodule.span ℝ
      (Set.range fun a => finsetMonomialMap (twoRowRightExps A) (twoRowMatrix A a)) := by
  refine span_range_eq_of_forall_eq_sum _ _ fun p => ?_
  rw [twoRowSpecRight, aeval_eq_sum_twoRowMatrix]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [finsetMonomialMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum,
    twoRowMatrix_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_X_left_apply, aeval_C_comp]
  rw [← smul_eq_C_mul, smul_comm]

/-- The columns of the coefficient matrix span the `ξ`-Schar. -/
theorem twoRowXiSchar_eq (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    twoRowXiSchar A = Submodule.span ℝ
      (Set.range fun b => finsetMonomialMap (twoRowLeftExps A) ((twoRowMatrix A).transpose b)) := by
  refine span_range_eq_of_forall_eq_sum _ _ fun q => ?_
  rw [twoRowSpecLeft, aeval_eq_sum_twoRowMatrix, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [finsetMonomialMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum,
    Matrix.transpose_apply, twoRowMatrix_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_X_left_apply, aeval_C_comp]
  rw [mul_comm, ← smul_eq_C_mul, smul_comm]

/-- **The `x`-Schar and the `ξ`-Schar have the same rank** [Fis18, §9, p. 53]: for every
`A(ξ; x)`, both have the dimension of the rank of the coefficient matrix of `A`. Fischer argues
through shortest representations `A = ∑_{k ≤ ρ} Q_k(ξ) P_k(x)`, which are linearly independent on
both sides; here both spans are identified with the row and the column space of the coefficient
matrix, and row rank equals column rank. -/
theorem finrank_twoRowXSchar_eq_finrank_twoRowXiSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    Module.finrank ℝ (twoRowXSchar A) = Module.finrank ℝ (twoRowXiSchar A) := by
  rw [twoRowXSchar_eq, twoRowXiSchar_eq, finrank_span_range_finsetMonomialMap,
    finrank_span_range_finsetMonomialMap, Matrix.rank_transpose]

end ClassicalAnalysis
