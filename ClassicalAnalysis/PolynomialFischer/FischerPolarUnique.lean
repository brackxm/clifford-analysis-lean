/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PolynomialFischer.FischerPolar
public import Mathlib.Combinatorics.Nullstellensatz
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Fischer's polar processes: normal form, uniqueness, transposition, the unit kernel

[Fis18, §7 I, pp. 43–47]. A *polar process* is an operator derivable from `∂₁, …, ∂ₙ` and the
multiplications by `x₁, …, xₙ`; Fischer writes each one in the normal order (52), derivatives
first, as `f(x; ∂)` (`polarOperator`, `PolynomialFischer/FischerPolar.lean`).

* p. 43–44: every polar process has a normal form, because `∂ᵢ xᵢ − xᵢ ∂ᵢ = 1` and all other
  pairs commute. Here: compositions of normal forms are normal forms
  (`exists_polarOperator_eq_mul`), with the commutation relation `pderiv_X_mul_sub`.
* **Satz 21**, p. 44: if `f(y; z) ≠ 0` then `f(x; ∂) F ≠ 0` for some `F`; Fischer's `F` is the
  lexicographically lowest `z^β` occurring in `f`, here any `x^β` with `β` minimal for the
  componentwise order, which the lowest one is (`exists_polarOperator_monomial_ne_zero`).
  Hence the normal form is unique (`polarOperator_injective`).
* **Satz 22**, pp. 44–45: for finitely many nonzero `f₁, …, f_k` one power product `x^π` has
  `fᵢ(x; ∂) x^π ≠ 0` for every `i` (`exists_monomial_forall_polarOperator_ne_zero`). Fischer's
  proof: `f(x; ∂) x^π = x^{π−a} G(x; π)` for `π ≥ a`, with `G(y; z) ≠ 0` polynomial
  (`monomial_mul_polarOperator_monomial`, here as `x^a f(x; ∂) x^π = x^π G(x; π)` for every
  `π`, the falling factorials of `π` vanishing where `π ≱ a`), and `π` chosen with
  `G₁(x; π) ⋯ G_k(x; π) ≠ 0`. Here `G ≠ 0` is read off from Satz 21, and `π` comes from the
  combinatorial Nullstellensatz (`exists_eval_natCast_ne_zero`).
* p. 45, the footnote `**`, stated there without proof: by Satz 21 each polar process `Π`
  has a well-defined transpose `Π'` (exchange `x` and `∂`), and `(Π₂ Π₁)' = Π₁' Π₂'`
  (`polarOperator_transpose_mul`, `existsUnique_polarOperator_transpose_mul`). The proof here is
  Satz 23 (`fischerInner_polarOperator`) and the definiteness of the Fischer form; Fischer's
  footnote to Satz 23 (p. 47) goes the other way, deriving Satz 23 from this statement.
* (54)–(55), p. 46: for a finite set `S` of power products, `ω(ξ; x) = ∑_{α ∈ S} ξ^α x^α / α!`
  reproduces every `F` built from them, `F(ξ) = [ω(ξ; ∂) F(x)]_{x=0}`
  (`eval_eq_coeff_zero_fischerOperator_unitKernel`, `eval_eq_fischerInner_unitKernel`). Fischer
  calls `ω` the *Einheitskern* of that space [Fis18, §10 V, p. 61]; for all power products of
  degree `d` it is `⟨ξ, x⟩ᵈ / d!` (p. 47), the case `fischerInner_sum_smul_X_pow` of
  `CK/PlaneWave.lean`.

Fischer's coefficients are complex; here they are real, and `ξ` in (55) is a point of `ℝⁿ`
rather than a second set of letters. The footnote `*` on p. 45, that a product of
nonzero polar processes is nonzero, is `PolynomialFischer/FischerPolarProduct.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial
open scoped IsMulCommutative

variable {n : ℕ}

/-! ### Linearity of `f ↦ f(x; ∂)` -/

theorem polarOperator_smul (c : ℝ) (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    polarOperator (c • f) = c • polarOperator f := by
  rw [polarOperator_eq_sum (s := f.support) (support_smul), polarOperator, Finset.smul_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_smul, smul_eq_mul, mul_smul]

theorem polarOperator_sub (f g : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    polarOperator (f - g) = polarOperator f - polarOperator g :=
  eq_sub_of_add_eq (by rw [← polarOperator_add, sub_add_cancel])

/-! ### Exponents -/

theorem polarLeft_apply (d : Fin n ⊕ Fin n →₀ ℕ) (i : Fin n) : polarLeft d i = d (Sum.inl i) :=
  rfl

theorem polarRight_apply (d : Fin n ⊕ Fin n →₀ ℕ) (i : Fin n) :
    polarRight d i = d (Sum.inr i) :=
  rfl

/-- A monomial in `x, ξ` is determined by its two exponents. -/
theorem polar_ext {d e : Fin n ⊕ Fin n →₀ ℕ} (hl : polarLeft d = polarLeft e)
    (hr : polarRight d = polarRight e) : d = e := by
  ext (i | i)
  · exact DFunLike.congr_fun hl i
  · exact DFunLike.congr_fun hr i

/-! ### `∂^γ x^β` and `x^α ∂^γ x^β` -/

/-- `coeff μ (∂^γ F) = (∏ᵢ (μᵢ+γᵢ)!/μᵢ!) · coeff (μ+γ) F`. -/
theorem coeff_fischerOperator_monomial (γ μ : Fin n →₀ ℕ) (F : MvPolynomial (Fin n) ℝ) :
    (fischerOperator n (monomial γ 1) F).coeff μ = derivationWeight μ γ * F.coeff (μ + γ) := by
  rw [fischerOperator, aeval_monomial, map_one, one_mul, coeff_derivationPow]

/-- `∂^γ x^β = (β!/(β−γ)!) x^{β−γ}` for `γ ≤ β`, and `0` otherwise. -/
theorem fischerOperator_monomial_monomial (γ β : Fin n →₀ ℕ) :
    fischerOperator n (monomial γ 1) (monomial β 1) =
      if γ ≤ β then monomial (β - γ) (derivationWeight (β - γ) γ) else 0 := by
  classical
  by_cases hle : γ ≤ β
  · rw [ite_eq_left hle]
    ext μ
    rw [coeff_fischerOperator_monomial, coeff_monomial, coeff_monomial]
    by_cases hμ : β - γ = μ
    · subst hμ
      rw [ite_eq_left (tsub_add_cancel_of_le hle).symm, ite_eq_left rfl, mul_one]
    · rw [ite_eq_right, ite_eq_right hμ, mul_zero]
      intro h
      exact hμ (by rw [h, add_tsub_cancel_right])
  · rw [ite_eq_right hle]
    ext μ
    have hne : β ≠ μ + γ := fun h => hle (h ▸ le_add_self)
    simp [coeff_fischerOperator_monomial, coeff_monomial, hne]

/-- `x^α ∂^γ x^β = (β!/(β−γ)!) x^{α+β−γ}` for `γ ≤ β`, and `0` otherwise. -/
theorem polarMonomialOperator_monomial (d : Fin n ⊕ Fin n →₀ ℕ) (β : Fin n →₀ ℕ) :
    polarMonomialOperator d (monomial β 1) =
      if polarRight d ≤ β then
        monomial (polarLeft d + (β - polarRight d)) (derivationWeight (β - polarRight d)
          (polarRight d))
      else 0 := by
  rw [polarMonomialOperator, LinearMap.comp_apply, fischerOperator_monomial_monomial,
    LinearMap.mulLeft_apply]
  split_ifs
  · rw [monomial_mul_monomial, one_mul]
  · rw [mul_zero]

/-! ### Satz 21: the normal form is unique -/

/-- Among finitely many exponents there is one below which no other lies. -/
theorem exists_mem_forall_le_imp_eq (S : Finset (Fin n →₀ ℕ)) (hS : S.Nonempty) :
    ∃ β ∈ S, ∀ γ ∈ S, γ ≤ β → γ = β := by
  obtain ⟨β, hβ, hmin⟩ := S.exists_min_image (fun β => ∑ i, β i) hS
  refine ⟨β, hβ, fun γ hγ hle => ?_⟩
  have hsum : ∑ i, γ i = ∑ i, β i :=
    le_antisymm (Finset.sum_le_sum fun i _ => hle i) (hmin γ hγ)
  ext i
  exact (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum i (Finset.mem_univ i)

/-- **Satz 21 of Fischer** [Fis18, §7 I, Satz 21, p. 44]: if `f(y; z) ≠ 0`, then
`f(x; ∂) F ≠ 0` for some `F`, namely for the power product `F = x^β` with `β` a `z`-exponent of
`f` minimal for the componentwise order: then `f(x; ∂) x^β = β! ∑_α c_{αβ} x^α`. -/
theorem exists_polarOperator_monomial_ne_zero {f : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hf : f ≠ 0) : ∃ β : Fin n →₀ ℕ, polarOperator f (monomial β 1) ≠ 0 := by
  classical
  obtain ⟨β, hβS, hmin⟩ := exists_mem_forall_le_imp_eq (f.support.image polarRight)
    ((support_nonempty.mpr hf).image _)
  obtain ⟨d₀, hd₀, hRd₀⟩ := Finset.mem_image.mp hβS
  refine ⟨β, fun h0 => ?_⟩
  have hcoeff : (polarOperator f (monomial β 1)).coeff (polarLeft d₀) = 0 := by
    rw [h0]; simp
  rw [polarOperator, LinearMap.sum_apply,
    coeff_sum, Finset.sum_eq_single d₀] at hcoeff
  · rw [LinearMap.smul_apply, coeff_smul, polarMonomialOperator_monomial,
      ite_eq_left hRd₀.le, hRd₀, tsub_self, add_zero, coeff_monomial, ite_eq_left rfl,
      derivationWeight_zero_left, smul_eq_mul] at hcoeff
    exact mul_ne_zero (mem_support_iff.mp hd₀) (fischerWeight_ne_zero β) hcoeff
  · intro d hd hne
    rw [LinearMap.smul_apply, coeff_smul, polarMonomialOperator_monomial]
    split_ifs with hle
    · have hR : polarRight d = β := hmin _ (Finset.mem_image_of_mem _ hd) hle
      rw [hR, tsub_self, add_zero, coeff_monomial, ite_eq_right, smul_zero]
      exact fun hL => hne (polar_ext hL (hR.trans hRd₀.symm))
    · simp
  · exact fun h => absurd hd₀ h

/-- **Uniqueness of the normal form** [Fis18, §7 I, p. 44]: `f₁(x; ∂) = f₂(x; ∂)` forces
`f₁ = f₂`, by Satz 21 applied to `f₁ − f₂`. -/
theorem polarOperator_injective :
    Function.Injective (polarOperator : MvPolynomial (Fin n ⊕ Fin n) ℝ → _) := by
  intro f g hfg
  by_contra hne
  obtain ⟨β, hβ⟩ := exists_polarOperator_monomial_ne_zero (sub_ne_zero.mpr hne)
  rw [polarOperator_sub, hfg, sub_self, LinearMap.zero_apply] at hβ
  exact hβ rfl

/-! ### Satz 22: one power product for finitely many processes -/

/-- For `γ ≤ π` the weight of `∂^γ x^π` is the product of falling factorials `∏ⱼ πⱼ!/(πⱼ−γⱼ)!`. -/
theorem derivationWeight_tsub_eq_prod_descFactorial {γ π : Fin n →₀ ℕ} (hle : γ ≤ π) :
    derivationWeight (π - γ) γ = ∏ j, ((π j).descFactorial (γ j) : ℝ) := by
  rw [derivationWeight]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : γ j ≤ π j := hle j
  rw [Finsupp.tsub_apply, Nat.sub_add_cancel hj, ← Nat.factorial_mul_descFactorial hj]
  have h : (((π j - γ j).factorial : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- **Fischer's factorization** [Fis18, §7 I, p. 45]: with `a` above every `z`-exponent of `f`,
`x^a f(x; ∂) x^π = x^π G(x; π)`, where `G(y; z) = ∑ c_{αγ} (z)_γ y^{α+a−γ}` and `(z)_γ` is the
falling factorial; Fischer writes `f(x; ∂) x^π = x^{π−a} G(x; π)` for `π ≥ a`. -/
theorem monomial_mul_polarOperator_monomial {f : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    {a : Fin n →₀ ℕ} (ha : ∀ d ∈ f.support, polarRight d ≤ a) (π : Fin n →₀ ℕ) :
    monomial a 1 * polarOperator f (monomial π 1) =
      monomial π 1 * ∑ d ∈ f.support, monomial (polarLeft d + (a - polarRight d))
        (f.coeff d * ∏ j, ((π j).descFactorial (polarRight d j) : ℝ)) := by
  rw [polarOperator, LinearMap.sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [LinearMap.smul_apply, polarMonomialOperator_monomial]
  split_ifs with hle
  · have hexp : a + (polarLeft d + (π - polarRight d)) =
        π + (polarLeft d + (a - polarRight d)) := by
      ext j
      have h1 := hle j
      have h2 := ha d hd j
      simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    rw [smul_monomial, monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
      derivationWeight_tsub_eq_prod_descFactorial hle, smul_eq_mul, hexp]
  · have hz : ∏ j, ((π j).descFactorial (polarRight d j) : ℝ) = 0 := by
      obtain ⟨j, hj⟩ : ∃ j, π j < polarRight d j := by
        by_contra hne
        push Not at hne
        exact hle fun j => hne j
      exact Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr hj, Nat.cast_zero])
    rw [smul_zero, mul_zero, hz, mul_zero, monomial_zero, mul_zero]

/-- The coefficient of `y^μ` in Fischer's `G(y; z)`, a polynomial in `z`:
`∑_{α+a−γ = μ} c_{αγ} (z)_γ`. -/
def polarCoeffPoly (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) (a μ : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ f.support with polarLeft d + (a - polarRight d) = μ,
    C (f.coeff d) * ∏ j, Polynomial.aeval (X j) (descPochhammer ℝ (polarRight d j))

/-- At `z = π` the polynomial `polarCoeffPoly` is the coefficient of `y^μ` in `G(y; π)`. -/
theorem eval_polarCoeffPoly (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) (a μ π : Fin n →₀ ℕ) :
    eval (fun j => (π j : ℝ)) (polarCoeffPoly f a μ) =
      (∑ d ∈ f.support, monomial (polarLeft d + (a - polarRight d))
        (f.coeff d * ∏ j, ((π j).descFactorial (polarRight d j) : ℝ))).coeff μ := by
  classical
  rw [polarCoeffPoly, coeff_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_monomial]
  split_ifs
  · rw [map_mul, eval_C, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← aeval_eq_eval, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval,
      descPochhammer_eval_eq_descFactorial]
  · rfl

/-- Nonvanishing at a power product, read off from `G`. -/
theorem polarOperator_monomial_ne_zero_iff {f : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    {a : Fin n →₀ ℕ} (ha : ∀ d ∈ f.support, polarRight d ≤ a) (π : Fin n →₀ ℕ) :
    polarOperator f (monomial π 1) ≠ 0 ↔
      ∃ μ, eval (fun j => (π j : ℝ)) (polarCoeffPoly f a μ) ≠ 0 := by
  simp only [eval_polarCoeffPoly, ← ne_zero_iff]
  have hfac := monomial_mul_polarOperator_monomial ha π
  have ha0 : (monomial a (1 : ℝ) : MvPolynomial (Fin n) ℝ) ≠ 0 := by simp
  have hπ0 : (monomial π (1 : ℝ) : MvPolynomial (Fin n) ℝ) ≠ 0 := by simp
  constructor
  · intro h hG
    rw [hG, mul_zero] at hfac
    exact mul_ne_zero ha0 h hfac
  · intro hG h
    rw [h, mul_zero] at hfac
    exact mul_ne_zero hπ0 hG hfac.symm

/-- A nonzero real polynomial is nonzero at some point of `ℕⁿ`. -/
theorem exists_eval_natCast_ne_zero {Q : MvPolynomial (Fin n) ℝ} (hQ : Q ≠ 0) :
    ∃ π : Fin n →₀ ℕ, eval (fun j => (π j : ℝ)) Q ≠ 0 := by
  classical
  by_contra H
  push Not at H
  refine hQ (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
    (fun _ => (Finset.range (Q.totalDegree + 1)).image (Nat.cast : ℕ → ℝ)) (fun i => ?_)
    fun x hx => ?_)
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_of_le (degreeOf_le_totalDegree Q i)
  · choose m _ hm using fun i => Finset.mem_image.mp (hx i)
    have hx' : x = fun j => ((Finsupp.equivFunOnFinite.symm m) j : ℝ) := by
      ext j
      simp [hm j]
    rw [hx']
    exact H _

/-- **Satz 22 of Fischer** [Fis18, §7 I, Satz 22, pp. 44–45]: for finitely many nonzero
`f₁(y; z), …, f_k(y; z)` there is one power product `x^π` with `fᵢ(x; ∂) x^π ≠ 0` for every `i`.
As in the source, `fᵢ(x; ∂) x^π` is `x^{π−a}` times `Gᵢ(x; π)`, polynomial in `π`; a coefficient
of each `Gᵢ` is a nonzero polynomial in `z` (by Satz 21), and their product does not vanish at
some `π ∈ ℕⁿ`. -/
theorem exists_monomial_forall_polarOperator_ne_zero {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n ⊕ Fin n) ℝ) (hf : ∀ i ∈ s, f i ≠ 0) :
    ∃ π : Fin n →₀ ℕ, ∀ i ∈ s, polarOperator (f i) (monomial π 1) ≠ 0 := by
  classical
  have ha : ∀ i, ∀ d ∈ (f i).support, polarRight d ≤ (f i).support.sup polarRight :=
    fun i d hd => Finset.le_sup hd
  have hμ : ∀ i, ∃ μ, i ∈ s → polarCoeffPoly (f i) ((f i).support.sup polarRight) μ ≠ 0 := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨β, hβ⟩ := exists_polarOperator_monomial_ne_zero (hf i hi)
      obtain ⟨μ, hμ⟩ := (polarOperator_monomial_ne_zero_iff (ha i) β).mp hβ
      exact ⟨μ, fun _ h => hμ (by rw [h, map_zero])⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose μ hμ using hμ
  obtain ⟨π, hπ⟩ := exists_eval_natCast_ne_zero (Q := ∏ i ∈ s,
    polarCoeffPoly (f i) ((f i).support.sup polarRight) (μ i))
    (Finset.prod_ne_zero_iff.mpr fun i hi => hμ i hi)
  rw [map_prod, Finset.prod_ne_zero_iff] at hπ
  exact ⟨π, fun i hi => (polarOperator_monomial_ne_zero_iff (ha i) π).mpr ⟨μ i, hπ i hi⟩⟩

/-! ### Compositions of polar processes -/

/-- The commutation relation `∂ᵢ xᵢ − xᵢ ∂ᵢ = 1` [Fis18, §7 I, p. 43]. -/
theorem pderiv_X_mul_sub (i : Fin n) (F : MvPolynomial (Fin n) ℝ) :
    pderiv i (X i * F) - X i * pderiv i F = F := by
  rw [Derivation.leibniz, pderiv_X_self, smul_eq_mul, smul_eq_mul, mul_one]
  ring

/-- Multiplying a normal form on the left by `x^α` gives a normal form. -/
theorem exists_polarOperator_eq_mulLeft_mul (α : Fin n →₀ ℕ)
    (g : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    ∃ h, polarOperator h = LinearMap.mulLeft ℝ (monomial α (1 : ℝ)) * polarOperator g := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial d c =>
    refine ⟨monomial (d + Finsupp.mapDomain Sum.inl α) c, ?_⟩
    rw [polarOperator_monomial, polarOperator_monomial, mul_smul_comm]
    congr 1
    refine LinearMap.ext fun F => ?_
    have hl : polarLeft (d + Finsupp.mapDomain Sum.inl α) = α + polarLeft d := by
      ext i
      rw [polarLeft_apply, Finsupp.add_apply, Finsupp.add_apply,
        Finsupp.mapDomain_apply_of_injective Sum.inl_injective, polarLeft_apply, add_comm]
    have hr : polarRight (d + Finsupp.mapDomain Sum.inl α) = polarRight d := by
      ext i
      rw [polarRight_apply, Finsupp.add_apply, polarRight_apply,
        Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    rw [mul_apply_eq_comp, polarMonomialOperator, polarMonomialOperator, hl, hr,
      LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, ← mul_assoc, monomial_mul_monomial,
      one_mul]
  | add f g hf hg =>
    obtain ⟨h₁, h₁'⟩ := hf
    obtain ⟨h₂, h₂'⟩ := hg
    exact ⟨h₁ + h₂, by rw [polarOperator_add, polarOperator_add, h₁', h₂', mul_add]⟩

/-- Applying `∂ᵢ` after a normal form gives a normal form: `∂ᵢ x^α ∂^β = x^α ∂^{β+eᵢ} +
αᵢ x^{α−eᵢ} ∂^β`. -/
theorem exists_polarOperator_eq_pderivEnd_mul (i : Fin n) (g : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    ∃ h, polarOperator h = pderivEnd n i * polarOperator g := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial d c =>
    refine ⟨monomial (d + Finsupp.single (Sum.inr i) 1) c +
      monomial (d - Finsupp.single (Sum.inl i) 1) (c * d (Sum.inl i)), ?_⟩
    have hl₁ : polarLeft (d + Finsupp.single (Sum.inr i) 1) = polarLeft d := by
      ext j
      simp [polarLeft_apply]
    have hr₁ : polarRight (d + Finsupp.single (Sum.inr i) 1) =
        polarRight d + Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [polarRight_apply]
      · simp [polarRight_apply, Ne.symm hj]
    have hl₂ : polarLeft (d - Finsupp.single (Sum.inl i) 1) =
        polarLeft d - Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp [polarLeft_apply]
      · simp [polarLeft_apply, Ne.symm hj]
    have hr₂ : polarRight (d - Finsupp.single (Sum.inl i) 1) = polarRight d := by
      ext j
      simp [polarRight_apply]
    have hX : monomial (polarRight d + Finsupp.single i 1) (1 : ℝ) =
        X i * monomial (polarRight d) 1 := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    rw [polarOperator_add, polarOperator_monomial, polarOperator_monomial,
      polarOperator_monomial, mul_smul_comm]
    refine LinearMap.ext fun F => ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      polarMonomialOperator, hl₁, hr₁, hl₂, hr₂, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      pderivEnd_apply]
    rw [hX, fischerOperator_mul_apply, fischerOperator_X, Derivation.leibniz, pderiv_monomial,
      polarLeft_apply]
    rw [show monomial (polarLeft d - Finsupp.single i 1) (1 * ((d (Sum.inl i) : ℕ) : ℝ)) =
        C ((d (Sum.inl i) : ℕ) : ℝ) * monomial (polarLeft d - Finsupp.single i 1) 1 by
      rw [C_mul_monomial, mul_one, one_mul]]
    simp only [smul_eq_C_mul, map_mul]
    ring
  | add f g hf hg =>
    obtain ⟨h₁, h₁'⟩ := hf
    obtain ⟨h₂, h₂'⟩ := hg
    exact ⟨h₁ + h₂, by rw [polarOperator_add, polarOperator_add, h₁', h₂', mul_add]⟩

/-- Applying `p(∂)` after a normal form gives a normal form. -/
theorem exists_polarOperator_eq_fischerOperator_mul (p : MvPolynomial (Fin n) ℝ) :
    ∀ g : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      ∃ h, polarOperator h = fischerOperator n p * polarOperator g := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro g
    refine ⟨a • g, ?_⟩
    rw [polarOperator_smul]
    refine LinearMap.ext fun F => ?_
    rw [LinearMap.smul_apply, mul_apply_eq_comp, fischerOperator_C]
  | add p q hp hq =>
    intro g
    obtain ⟨h₁, h₁'⟩ := hp g
    obtain ⟨h₂, h₂'⟩ := hq g
    exact ⟨h₁ + h₂, by rw [polarOperator_add, h₁', h₂', fischerOperator_add, add_mul]⟩
  | mul_X p i hp =>
    intro g
    obtain ⟨g', hg'⟩ := exists_polarOperator_eq_pderivEnd_mul i g
    obtain ⟨h, hh⟩ := hp g'
    refine ⟨h, ?_⟩
    rw [hh, hg', fischerOperator_mul, mul_assoc]
    congr 2
    exact LinearMap.ext fun F => by rw [fischerOperator_X, pderivEnd_apply]

/-- **Polar processes compose** [Fis18, §7 I, pp. 43–44]: the composition of two normal forms
`f(x; ∂) g(x; ∂)` is again a normal form `h(x; ∂)`, which is unique by Satz 21
(`polarOperator_injective`). -/
theorem exists_polarOperator_eq_mul (f g : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    ∃ h, polarOperator h = polarOperator f * polarOperator g := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    obtain ⟨g', hg'⟩ := exists_polarOperator_eq_fischerOperator_mul (monomial (polarRight d) 1) g
    obtain ⟨h, hh⟩ := exists_polarOperator_eq_mulLeft_mul (polarLeft d) g'
    refine ⟨c • h, ?_⟩
    rw [polarOperator_smul, hh, hg', polarOperator_monomial, smul_mul_assoc,
      polarMonomialOperator, ← Module.End.mul_eq_comp, mul_assoc]
  | add f₁ f₂ hf₁ hf₂ =>
    obtain ⟨h₁, h₁'⟩ := hf₁
    obtain ⟨h₂, h₂'⟩ := hf₂
    exact ⟨h₁ + h₂, by rw [polarOperator_add, polarOperator_add, h₁', h₂', add_mul]⟩

/-! ### Transposition reverses products -/

/-- The Fischer form separates polynomials: `⟨F, A⟩ = ⟨F, B⟩` for all `F` forces `A = B`. -/
theorem eq_of_forall_fischerInner_eq {A B : MvPolynomial (Fin n) ℝ}
    (h : ∀ F, fischerInner F A = fischerInner F B) : A = B := by
  have hsub : fischerInner (A - B) (A - B) = 0 := by
    have := ((fischerInnerBilin n) (A - B)).map_sub A B
    simp only [fischerInnerBilin_apply] at this
    rw [this, h, sub_self]
  exact sub_eq_zero.mp ((fischerInner_self_eq_zero_iff _).mp hsub)

/-- **Transposition reverses products** [Fis18, §7 I, p. 45, footnote `**`, stated there
without proof]: if `h(x; ∂) = f(x; ∂) g(x; ∂)`, then for the transposed processes, the letters
`x` and `ξ` exchanged, `h'(x; ∂) = g'(x; ∂) f'(x; ∂)`; that is, `(Π₂ Π₁)' = Π₁' Π₂'`. The proof
is Satz 23 and the definiteness of the Fischer form. -/
theorem polarOperator_transpose_mul {f g h : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hh : polarOperator h = polarOperator f * polarOperator g) :
    polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) h) =
      polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) g) *
        polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) f) := by
  refine LinearMap.ext fun G => eq_of_forall_fischerInner_eq fun F => ?_
  rw [mul_apply_eq_comp, ← fischerInner_polarOperator, hh, mul_apply_eq_comp,
    fischerInner_polarOperator, fischerInner_polarOperator]

/-- With Satz 21: every product `f(x; ∂) g(x; ∂)` has exactly one normal form `h`, and the
transpose of the product is the product of the transposes in reverse order
[Fis18, §7 I, p. 45]. -/
theorem existsUnique_polarOperator_transpose_mul (f g : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    ∃! h, polarOperator h = polarOperator f * polarOperator g ∧
      polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) h) =
        polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) g) *
          polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) f) := by
  obtain ⟨h, hh⟩ := exists_polarOperator_eq_mul f g
  exact ⟨h, ⟨hh, polarOperator_transpose_mul hh⟩,
    fun h' hh' => polarOperator_injective (hh'.1.trans hh.symm)⟩

/-! ### The unit kernel (54)–(55) -/

/-- **Fischer's kernel** (54) [Fis18, §7 I, (54), p. 46] of a finite set `S` of power products,
at a point `ξ`: `ω(ξ; x) = ∑_{α ∈ S} ξ^α x^α / α!`. -/
def unitKernel (S : Finset (Fin n →₀ ℕ)) (ξ : Fin n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ α ∈ S, monomial α ((∏ i, ξ i ^ α i) / fischerWeight α)

theorem coeff_unitKernel {S : Finset (Fin n →₀ ℕ)} (ξ : Fin n → ℝ) {α : Fin n →₀ ℕ}
    (hα : α ∈ S) : (unitKernel S ξ).coeff α = (∏ i, ξ i ^ α i) / fischerWeight α := by
  classical
  rw [unitKernel, coeff_sum, Finset.sum_eq_single α (fun β _ hβ => by
    rw [coeff_monomial, ite_eq_right hβ]) (fun h => absurd hα h), coeff_monomial, ite_eq_left rfl]

/-- **The kernel reproduces** [Fis18, §7 I, (55), p. 46], in the Fischer form: for `F` built
from the power products of `S`, `⟨F, ω(ξ; ·)⟩ = F(ξ)`. -/
theorem eval_eq_fischerInner_unitKernel {S : Finset (Fin n →₀ ℕ)} {F : MvPolynomial (Fin n) ℝ}
    (hF : F.support ⊆ S) (ξ : Fin n → ℝ) : eval ξ F = fischerInner F (unitKernel S ξ) := by
  classical
  rw [fischerInner_eq_sum hF, eval_eq', Finset.sum_subset hF fun α _ hα => by
    rw [notMem_support_iff.mp hα, zero_mul]]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [coeff_unitKernel ξ hα]
  field_simp [fischerWeight_ne_zero α]

/-- **Fischer's (55)** [Fis18, §7 I, (55), p. 46]: `F(ξ) = [ω(ξ; ∂) F(x)]_{x=0}` for every `F`
in which no power products other than those of `S` occur. -/
theorem eval_eq_coeff_zero_fischerOperator_unitKernel {S : Finset (Fin n →₀ ℕ)}
    {F : MvPolynomial (Fin n) ℝ} (hF : F.support ⊆ S) (ξ : Fin n → ℝ) :
    eval ξ F = (fischerOperator n (unitKernel S ξ) F).coeff 0 := by
  rw [coeff_zero_fischerOperator, fischerInner_comm, eval_eq_fischerInner_unitKernel hF]

end ClassicalAnalysis
