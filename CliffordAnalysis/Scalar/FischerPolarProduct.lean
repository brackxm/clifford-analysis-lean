/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Scalar.FischerKernel

/-!
# Fischer's polar processes: (59)–(60) and products of nonzero processes

[Fis18, §7, pp. 45–48]. The polar processes `f(x; ∂) = ∑ c_{αβ} x^α ∂^β` (`polarOperator`,
`Scalar/FischerPolar.lean`), their normal form, Sätze 21–23 and (51)–(55) are in
`Scalar/FischerPolar.lean` and `Scalar/FischerPolarUnique.lean`. This module adds:

* (59), p. 48: in the variables `x₁, …, xₙ; ξ₁, …, ξ_ν`, for every `A(ξ; x)` and all `F(x)`,
  `G(ξ)`, `[G(∂_ξ) A(ξ; ∂_x) F(x)]₀ = [F(∂_x) A(∂_ξ; x) G(ξ)]₀`
  (`coeff_zero_fischerOperator_kernelOp`), with `[A(ξ; ∂_x) F(x)]_{x=0}` the operation
  `kernelOp` of `Scalar/FischerKernel.lean`; it is the identity (71) of §10 there.
* (56), p. 47, and (60), p. 48 (the two lines of (57) are its case `G = F`): for
  `ω(ξ; x) = ∑_{μ ∈ S} ξ^μ x^μ / μ!` (54) built on enough power products and
  `A(ξ; x) = ω(ξ; x) f(ξ; x)` (56), `f(ξ; ∂_ξ) F(ξ) = [A(ξ; ∂_x) F(x)]_{x=0}` and
  `f(∂_x; x) G(x) = [A(∂_ξ; x) G(ξ)]_{ξ=0}` (`polarOperator_eq_kernelOp`,
  `polarOperator_transpose_eq_kernelOp`). Fischer's ω uses the power products occurring in
  `f(ξ; ∂_x) F(x)` (p. 46); here `S` is any finite set containing every exponent below one of
  `F`, which contains them.
* p. 48, "Dadurch ist aber (58.) auf (59.) zurückgeführt": Satz 23 recovered from (59) and
  (60) (`fischerInner_polarOperator_of_kernelOp`), Fischer's own proof; the library's first
  proof, `fischerInner_polarOperator`, goes monomial by monomial.
* Footnote `*`, p. 45: the method of Satz 22 also shows that a product of several polar
  processes different from `{0}` is different from `{0}` (`polarOperator_mul_ne_zero`,
  `exists_polarOperator_eq_prod_ne_zero`, `list_prod_polarOperator_ne_zero`); with Satz 21,
  the normal form of such a product is nonzero (`ne_zero_of_polarOperator_eq_mul`). As in
  Satz 22, `x^π` is followed as a function of `π`: the terms `x^α ∂^β` with one shift
  `v = α − β ∈ ℤⁿ` send `x^π` to `P_v(π) x^{π+v}`, `P_v(z) = ∑ c_{αβ} (z)_β`
  (`polarShiftPoly`, `coeff_polarOperator_monomial`), and `P_v ≠ 0` for each shift occurring
  (Satz 21's argument, `polarShiftPoly_ne_zero`). For shifts `v₀` of `f` and `w₀` of `g` that
  form the only pair with sum `v₀ + w₀` (`UniqueSums` of `ℤⁿ`, standing in for Fischer's
  "highest term"), the coefficient of `x^{π+v₀+w₀}` in `f(x; ∂) g(x; ∂) x^π` is
  `P_{g,w₀}(π) P_{f,v₀}(π + w₀)`, a nonzero polynomial in `π`, which the combinatorial
  Nullstellensatz makes nonzero at some `π ∈ ℕⁿ`. Fischer gives only the remark; the
  details here are the library's.

Fischer's coefficients are complex, with `f̄` in Satz 24; here they are real. In (59) Fischer
sets all `n + ν` variables to `0` at once; here `x = 0` is taken inside, which gives the same
number since `G(∂_ξ)` does not involve `x`. (60) is stated for `ν = n`, as in the source.
Satz 24 (p. 48), with real coefficients Satz 23 read as a reciprocal pair for the
Hauptfaltung, and §7 III with (61)–(64), p. 49, which represents the operations `A`, `B` of
§3 IV–V defined by (26), (27), (41), are `Scalar/FischerPolarSystems.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n ν : ℕ}

/-! ### (59) -/

/-- **Fischer's (59)** [Fis18, §7 II, (59), p. 48]: in the variables `x₁, …, xₙ; ξ₁, …, ξ_ν`,
for every `A(ξ; x)` and all `F(x)`, `G(ξ)`,
`[G(∂_ξ) A(ξ; ∂_x) F(x)]₀ = [F(∂_x) A(∂_ξ; x) G(ξ)]₀`; here the inner bracket is first taken at
`x = 0`, resp. `ξ = 0`, which is `kernelOp A F = [A(ξ; ∂_x) F(x)]_{x=0}` and the kernel with
the rows exchanged. It is the Fischer-form identity (71) (`fischerInner_kernelOp`). -/
theorem coeff_zero_fischerOperator_kernelOp (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) (G : MvPolynomial (Fin ν) ℝ) :
    (fischerOperator ν G (kernelOp A F)).coeff 0 =
      (fischerOperator n F (kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G)).coeff 0 := by
  rw [coeff_zero_fischerOperator, coeff_zero_fischerOperator, fischerInner_comm,
    fischerInner_kernelOp, fischerInner_comm]

/-! ### (60): a polar process as the operation of a kernel -/

theorem twoRowLeft_eq_polarLeft (d : Fin n ⊕ Fin n →₀ ℕ) : twoRowLeft d = polarLeft d := by
  ext; simp [twoRowLeft, polarLeft]

theorem twoRowRight_eq_polarRight (d : Fin n ⊕ Fin n →₀ ℕ) : twoRowRight d = polarRight d := by
  ext; simp [twoRowRight, polarRight]

theorem sumElim_polarLeft_polarRight (d : Fin n ⊕ Fin n →₀ ℕ) :
    Finsupp.sumElim (polarLeft d) (polarRight d) = d := by
  rw [← twoRowLeft_eq_polarLeft, ← twoRowRight_eq_polarRight, sumElim_twoRowLeft_twoRowRight]

/-- `∂^β x^{μ+β} = ((μ + β)!/μ!) x^μ`: `derivationWeight μ β · μ! = (μ + β)!`. -/
theorem derivationWeight_mul_fischerWeight (μ β : Fin n →₀ ℕ) :
    derivationWeight μ β * fischerWeight μ = fischerWeight (μ + β) := by
  rw [fischerWeight_eq_prod (s := Finset.univ) (Finset.subset_univ _),
    fischerWeight_eq_prod (s := Finset.univ) (Finset.subset_univ _), derivationWeight,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply]
  field_simp

/-- If `S` contains every exponent below an exponent of `F`, then
`∂^β F = ∑_{μ ∈ S} ((μ + β)!/μ!) F_{μ+β} x^μ`. -/
theorem fischerOperator_monomial_eq_sum {S : Finset (Fin n →₀ ℕ)} {F : MvPolynomial (Fin n) ℝ}
    (hS : ∀ π ∈ F.support, ∀ μ ≤ π, μ ∈ S) (β : Fin n →₀ ℕ) :
    fischerOperator n (monomial β 1) F =
      ∑ μ ∈ S, monomial μ (derivationWeight μ β * F.coeff (μ + β)) := by
  classical
  ext ν
  rw [coeff_fischerOperator_monomial, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with hν
  · rfl
  · have : F.coeff (ν + β) = 0 := by
      by_contra h
      exact hν (hS _ (mem_support_iff.mpr h) ν le_self_add)
    rw [this, mul_zero]

/-- The unit kernel times `ξ^α x^β`, term by term. -/
theorem twoRowUnitKernel_mul_monomial (S : Finset (Fin n →₀ ℕ)) (d : Fin n ⊕ Fin n →₀ ℕ)
    (c : ℝ) : twoRowUnitKernel S * monomial d c = ∑ μ ∈ S,
      monomial (Finsupp.sumElim (μ + polarLeft d) (μ + polarRight d))
        (1 / fischerWeight μ * c) := by
  rw [twoRowUnitKernel, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [monomial_mul_monomial]
  congr 1
  conv_lhs => rw [← sumElim_polarLeft_polarRight d]
  ext i
  simp

theorem kernelOp_sum {ι : Type*} (s : Finset ι) (A : ι → MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    kernelOp (∑ i ∈ s, A i) = ∑ i ∈ s, kernelOp (A i) :=
  map_sum (kernelOpHom (n := n) (ν := ν)) A s

/-- **Fischer's (60), first line** [Fis18, §7 II, (60), p. 48; (56)–(57), p. 47]: for
`ω(ξ; x) = ∑_{μ ∈ S} ξ^μ x^μ / μ!` built on power products `S` containing every exponent below
an exponent of `F`, and `A(ξ; x) = ω(ξ; x) f(ξ; x)` (56), the polar process is the operation of
the kernel `A`: `f(ξ; ∂_ξ) F(ξ) = [A(ξ; ∂_x) F(x)]_{x=0}`. -/
theorem polarOperator_eq_kernelOp {S : Finset (Fin n →₀ ℕ)} {F : MvPolynomial (Fin n) ℝ}
    (hS : ∀ π ∈ F.support, ∀ μ ≤ π, μ ∈ S) (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    polarOperator f F = kernelOp (twoRowUnitKernel S * f) F := by
  induction f using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [twoRowUnitKernel_mul_monomial, kernelOp_sum, LinearMap.sum_apply,
      polarOperator_monomial, LinearMap.smul_apply, polarMonomialOperator, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, fischerOperator_monomial_eq_sum hS, Finset.mul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [kernelOp_monomial, monomial_mul_monomial, smul_monomial, smul_eq_mul,
      one_mul, add_comm (polarLeft d), ← derivationWeight_mul_fischerWeight]
    have h := fischerWeight_ne_zero μ
    congr 1
    field_simp
  | add f g hf hg =>
    rw [polarOperator_add, LinearMap.add_apply, hf, hg, mul_add, kernelOp_add,
      LinearMap.add_apply]

/-- The unit kernel is symmetric in its two rows. -/
theorem rename_sumComm_twoRowUnitKernel (S : Finset (Fin n →₀ ℕ)) :
    rename (Equiv.sumComm (Fin n) (Fin n)) (twoRowUnitKernel S) = twoRowUnitKernel S := by
  rw [twoRowUnitKernel, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have he : Finsupp.equivMapDomain (Equiv.sumComm (Fin n) (Fin n)) (Finsupp.sumElim μ μ) =
      Finsupp.sumElim μ μ := by
    ext i
    rcases i with i | i <;> simp [Finsupp.equivMapDomain_apply]
  rw [rename_monomial, ← Finsupp.equivMapDomain_eq_mapDomain, he]

/-- **Fischer's (60), second line** [Fis18, §7 II, (60), p. 48; (57), p. 47]: with `S`
containing every exponent below an exponent of `G` and `A = ω f` as in (56),
`f(∂_x; x) G(x) = [A(∂_ξ; x) G(ξ)]_{ξ=0}`; the transposed polar process is the operation of the
kernel with the rows exchanged. -/
theorem polarOperator_transpose_eq_kernelOp {S : Finset (Fin n →₀ ℕ)}
    {G : MvPolynomial (Fin n) ℝ} (hS : ∀ π ∈ G.support, ∀ μ ≤ π, μ ∈ S)
    (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) :
    polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) f) G =
      kernelOp (rename (Equiv.sumComm (Fin n) (Fin n)) (twoRowUnitKernel S * f)) G := by
  rw [map_mul, rename_sumComm_twoRowUnitKernel]
  exact polarOperator_eq_kernelOp hS _

/-- **Satz 23 from (59) and (60)** [Fis18, §7 II, pp. 47–48, "Dadurch ist aber (58.) auf (59.)
zurückgeführt"]: Fischer's proof of `⟨f(x; ∂) F, G⟩ = ⟨F, f(∂; x) G⟩`. The kernel `ω` is built
on all exponents below one of `F` or `G`, (60) turns both processes into operations of the
kernel `A = ω f` and of its transpose, and (59) exchanges them. Proved in
`Scalar/FischerPolar.lean` monomial by monomial as `fischerInner_polarOperator`. -/
theorem fischerInner_polarOperator_of_kernelOp (f : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (F G : MvPolynomial (Fin n) ℝ) :
    fischerInner (polarOperator f F) G =
      fischerInner F (polarOperator (rename (Equiv.sumComm (Fin n) (Fin n)) f) G) := by
  classical
  set S := (F.support ∪ G.support).biUnion Finset.Iic
  have hS : ∀ H : MvPolynomial (Fin n) ℝ, H.support ⊆ F.support ∪ G.support →
      ∀ π ∈ H.support, ∀ μ ≤ π, μ ∈ S := fun H hH π hπ μ hμ =>
    Finset.mem_biUnion.mpr ⟨π, hH hπ, Finset.mem_Iic.mpr hμ⟩
  rw [polarOperator_eq_kernelOp (hS F Finset.subset_union_left) f, fischerInner_kernelOp,
    ← polarOperator_transpose_eq_kernelOp (hS G Finset.subset_union_right)]

/-! ### Footnote `*` on p. 45: products of nonzero polar processes are nonzero -/

/-- The shift `α − β ∈ ℤⁿ` of the term `x^α ∂^β`: it sends `x^π` to a multiple of
`x^{π+α−β}`. -/
def polarShift (d : Fin n ⊕ Fin n →₀ ℕ) : Fin n → ℤ :=
  fun i => (d (Sum.inl i) : ℤ) - d (Sum.inr i)

/-- The part of Fischer's `G(y; z)` of one shift `v`, a polynomial in `z`:
`∑_{α−β = v} c_{αβ} (z)_β`, so that the `v`-part of `f(x; ∂)` sends `x^π` to this at `z = π`
times `x^{π+v}`. -/
def polarShiftPoly (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) (v : Fin n → ℤ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ d ∈ f.support with polarShift d = v,
    C (f.coeff d) * ∏ j, Polynomial.aeval (X j) (descPochhammer ℝ (polarRight d j))

theorem eval_polarShiftPoly (f : MvPolynomial (Fin n ⊕ Fin n) ℝ) (v : Fin n → ℤ)
    (π : Fin n →₀ ℕ) : eval (fun j => (π j : ℝ)) (polarShiftPoly f v) =
      ∑ d ∈ f.support with polarShift d = v,
        f.coeff d * ∏ j, ((π j).descFactorial (polarRight d j) : ℝ) := by
  rw [polarShiftPoly, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, eval_C, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← aeval_eq_eval, ← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.coe_aeval_eq_eval,
    descPochhammer_eval_eq_descFactorial]

theorem polarShiftPoly_eq_zero {f : MvPolynomial (Fin n ⊕ Fin n) ℝ} {v : Fin n → ℤ}
    (hv : v ∉ f.support.image polarShift) : polarShiftPoly f v = 0 :=
  Finset.sum_eq_zero fun d hd => (hv (Finset.mem_image.mpr ⟨d, Finset.mem_filter.mp hd⟩)).elim

/-- The falling factorials `∏ⱼ (πⱼ)_{βⱼ}` vanish unless `β ≤ π`. -/
theorem le_of_prod_descFactorial_ne_zero {π β : Fin n →₀ ℕ}
    (h : ∏ j, ((π j).descFactorial (β j) : ℝ) ≠ 0) : β ≤ π := by
  intro j
  by_contra hj
  exact h (Finset.prod_eq_zero (Finset.mem_univ j)
    (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hj), Nat.cast_zero]))

/-- Each shift occurring in `f` has a nonzero polynomial, by Fischer's argument for Satz 21:
evaluate at the componentwise-minimal `β` among the terms of that shift. -/
theorem polarShiftPoly_ne_zero {f : MvPolynomial (Fin n ⊕ Fin n) ℝ} {v : Fin n → ℤ}
    (hv : v ∈ f.support.image polarShift) : polarShiftPoly f v ≠ 0 := by
  classical
  set T := f.support.filter (fun d => polarShift d = v)
  have hT : T.Nonempty := by
    obtain ⟨d, hd, hdv⟩ := Finset.mem_image.mp hv
    exact ⟨d, Finset.mem_filter.mpr ⟨hd, hdv⟩⟩
  obtain ⟨β, hβT, hmin⟩ := exists_mem_forall_le_imp_eq (T.image polarRight) (hT.image _)
  obtain ⟨d₀, hd₀, hRd₀⟩ := Finset.mem_image.mp hβT
  intro h0
  have he := eval_polarShiftPoly f v β
  rw [h0, map_zero, Finset.sum_eq_single d₀] at he
  · have hprod : ∏ j, ((β j).descFactorial (polarRight d₀ j) : ℝ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by
        rw [hRd₀, Nat.descFactorial_self]
        exact_mod_cast Nat.factorial_ne_zero _
    exact mul_ne_zero (mem_support_iff.mp (Finset.mem_filter.mp hd₀).1) hprod he.symm
  · intro d hd hne
    by_cases hp : ∏ j, ((β j).descFactorial (polarRight d j) : ℝ) = 0
    · rw [hp, mul_zero]
    · exfalso
      have hle := le_of_prod_descFactorial_ne_zero hp
      have hR : polarRight d = β := hmin _ (Finset.mem_image_of_mem _ hd) hle
      refine hne (polar_ext ?_ (hR.trans hRd₀.symm))
      ext i
      have h1 := congr_fun (Finset.mem_filter.mp hd).2 i
      have h2 := congr_fun (Finset.mem_filter.mp hd₀).2 i
      have h3 := DFunLike.congr_fun (hR.trans hRd₀.symm) i
      simp only [polarShift, polarRight_apply] at h1 h2 h3
      rw [polarLeft_apply, polarLeft_apply]
      omega
  · exact fun h => absurd hd₀ h

/-- `x^α ∂^β x^π = (π)_β x^{π+α−β}`, coefficientwise. -/
theorem coeff_polarMonomialOperator_monomial (d : Fin n ⊕ Fin n →₀ ℕ) (π ν : Fin n →₀ ℕ) :
    (polarMonomialOperator d (monomial π 1)).coeff ν =
      if polarShift d = (fun j => (ν j : ℤ) - π j) then
        ∏ j, ((π j).descFactorial (polarRight d j) : ℝ) else 0 := by
  classical
  rw [polarMonomialOperator_monomial]
  by_cases hle : polarRight d ≤ π
  · simp only [hle, ↓reduceIte]
    rw [coeff_monomial]
    have hiff : polarLeft d + (π - polarRight d) = ν ↔
        polarShift d = (fun j => (ν j : ℤ) - π j) := by
      rw [Finsupp.ext_iff, funext_iff]
      refine forall_congr' fun j => ?_
      have := hle j
      simp only [polarShift, Finsupp.add_apply, Finsupp.tsub_apply, polarLeft_apply,
        polarRight_apply] at this ⊢
      omega
    by_cases hs : polarShift d = (fun j => (ν j : ℤ) - π j)
    · rw [ite_eq_left (hiff.mpr hs), ite_eq_left hs,
        derivationWeight_tsub_eq_prod_descFactorial hle]
    · rw [ite_eq_right fun h => hs (hiff.mp h), ite_eq_right hs]
  · simp only [hle, ↓reduceIte]
    rw [AddMonoidAlgebra.coeff_zero]
    split_ifs
    · obtain ⟨j, hj⟩ := not_forall.mp hle
      exact (Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_le.mp hj), Nat.cast_zero])).symm
    · rfl

/-- **Fischer's `f(x; ∂) x^π` by shifts** [Fis18, §7 I, p. 45]: the coefficient of `x^ν` is the
shift-`(ν − π)` polynomial at `z = π`. -/
theorem coeff_polarOperator_monomial (f : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (π ν : Fin n →₀ ℕ) : (polarOperator f (monomial π 1)).coeff ν =
      eval (fun j => (π j : ℝ)) (polarShiftPoly f (fun j => (ν j : ℤ) - π j)) := by
  classical
  rw [eval_polarShiftPoly, Finset.sum_filter, polarOperator, LinearMap.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [LinearMap.smul_apply, coeff_smul, coeff_polarMonomialOperator_monomial, smul_eq_mul]
  split_ifs <;> simp

theorem coeff_polarOperator_eq_sum (f : MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) (ν : Fin n →₀ ℕ) : (polarOperator f F).coeff ν =
      ∑ μ ∈ F.support, F.coeff μ * (polarOperator f (monomial μ 1)).coeff ν := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [show monomial μ (F.coeff μ) = F.coeff μ • monomial μ (1 : ℝ) by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul, coeff_smul, smul_eq_mul]

/-- `eval z (P(z + c)) = eval (z + c) P`. -/
theorem eval_aeval_X_add_C (P : MvPolynomial (Fin n) ℝ) (c z : Fin n → ℝ) :
    eval z (aeval (fun j => X j + C (c j)) P) = eval (fun j => z j + c j) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

/-- A nonzero polynomial stays nonzero under the shift `z ↦ z + c`. -/
theorem aeval_X_add_C_ne_zero {P : MvPolynomial (Fin n) ℝ} (hP : P ≠ 0) (c : Fin n → ℝ) :
    aeval (fun j => X j + C (c j)) P ≠ 0 := by
  obtain ⟨y, hy⟩ : ∃ y, eval y P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun y => by rw [h y, map_zero])
  intro h0
  have := eval_aeval_X_add_C P c (fun j => y j - c j)
  rw [h0, map_zero] at this
  exact hy (by simpa using this.symm)

/-- A nonzero value of a shift polynomial at `π` forces `π + v ≥ 0`. -/
theorem exists_natCast_eq_add_of_eval_ne_zero {f : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    {v : Fin n → ℤ} {π : Fin n →₀ ℕ}
    (h : eval (fun j => (π j : ℝ)) (polarShiftPoly f v) ≠ 0) :
    ∃ μ : Fin n →₀ ℕ, ∀ j, (μ j : ℤ) = π j + v j := by
  rw [eval_polarShiftPoly] at h
  obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hle := le_of_prod_descFactorial_ne_zero (right_ne_zero_of_mul hne)
  have hdv := (Finset.mem_filter.mp hd).2
  refine ⟨Finsupp.equivFunOnFinite.symm fun j => (π j + v j).toNat, fun j => ?_⟩
  have h1 := congr_fun hdv j
  have h2 := hle j
  simp only [polarShift, polarRight_apply] at h1 h2
  simp only [Finsupp.coe_equivFunOnFinite_symm]
  omega

/-- **Footnote `*` of Fischer** [Fis18, §7 I, p. 45, footnote `*`]: a product of two nonzero
polar processes is nonzero, `f(x; ∂) g(x; ∂) ≠ 0` for `f, g ≠ 0`. As Fischer indicates, by the
method of Satz 22: `x^π` is sent by the shift-`v` part of `f(x; ∂)` to a polynomial in `π` times
`x^{π+v}`; for shifts `v₀` of `f` and `w₀` of `g` forming the only pair with sum `v₀ + w₀`
(`UniqueSums` of `ℤⁿ`, in place of Fischer's highest terms), the coefficient of `x^{π+v₀+w₀}`
in `f(x; ∂) g(x; ∂) x^π` is `P_{g,w₀}(π) P_{f,v₀}(π + w₀)`, a nonzero polynomial in `π`,
nonzero at some `π ∈ ℕⁿ`. -/
theorem polarOperator_mul_ne_zero {f g : MvPolynomial (Fin n ⊕ Fin n) ℝ} (hf : f ≠ 0)
    (hg : g ≠ 0) : polarOperator f * polarOperator g ≠ 0 := by
  classical
  obtain ⟨v₀, hv₀, w₀, hw₀, huniq⟩ := UniqueSums.uniqueAdd_of_nonempty
    ((support_nonempty.mpr hf).image polarShift) ((support_nonempty.mpr hg).image polarShift)
  obtain ⟨π, hπ⟩ := exists_eval_natCast_ne_zero (mul_ne_zero (polarShiftPoly_ne_zero hw₀)
    (aeval_X_add_C_ne_zero (polarShiftPoly_ne_zero hv₀) fun j => (w₀ j : ℝ)))
  rw [map_mul, eval_aeval_X_add_C] at hπ
  have hg₀ := left_ne_zero_of_mul hπ
  obtain ⟨μ₀, hμ₀⟩ := exists_natCast_eq_add_of_eval_ne_zero hg₀
  have hμ₀' : (fun j => (π j : ℝ) + (w₀ j : ℝ)) = fun j => (μ₀ j : ℝ) :=
    funext fun j => by exact_mod_cast (hμ₀ j).symm
  have hf₀ := right_ne_zero_of_mul hπ
  rw [hμ₀'] at hf₀
  obtain ⟨ν₀, hν₀⟩ := exists_natCast_eq_add_of_eval_ne_zero hf₀
  have hw : (fun j => (μ₀ j : ℤ) - π j) = w₀ := funext fun j => by have := hμ₀ j; omega
  have hv : (fun j => (ν₀ j : ℤ) - μ₀ j) = v₀ := funext fun j => by have := hν₀ j; omega
  intro h
  have hc := congr_arg (fun F => F.coeff ν₀)
    (LinearMap.congr_fun h (monomial π (1 : ℝ)))
  simp only [Module.End.mul_apply, LinearMap.zero_apply, AddMonoidAlgebra.coeff_zero] at hc
  have hmem : μ₀ ∈ (polarOperator g (monomial π 1)).support := by
    rwa [mem_support_iff, coeff_polarOperator_monomial, hw]
  rw [coeff_polarOperator_eq_sum, Finset.sum_eq_single_of_mem μ₀ hmem] at hc
  · rw [coeff_polarOperator_monomial, coeff_polarOperator_monomial, hw, hv] at hc
    exact mul_ne_zero hg₀ hf₀ hc
  · intro μ _ hne
    rw [coeff_polarOperator_monomial, coeff_polarOperator_monomial]
    by_cases hgμ : (fun j => (μ j : ℤ) - π j) ∈ g.support.image polarShift
    · by_cases hfμ : (fun j => (ν₀ j : ℤ) - μ j) ∈ f.support.image polarShift
      · exfalso
        have hsum : (fun j => (ν₀ j : ℤ) - μ j) + (fun j => (μ j : ℤ) - π j) = v₀ + w₀ :=
          funext fun j => by simp only [Pi.add_apply]; have := hν₀ j; have := hμ₀ j; omega
        have hμw := (huniq hfμ hgμ hsum).2
        refine hne (Finsupp.ext fun j => ?_)
        have h1 := congr_fun hμw j
        have h2 := hμ₀ j
        omega
      · rw [polarShiftPoly_eq_zero hfμ, map_zero, mul_zero]
    · rw [polarShiftPoly_eq_zero hgμ, map_zero, zero_mul]

/-- With uniqueness of the normal form: if `h(x; ∂) = f(x; ∂) g(x; ∂)` with `f, g ≠ 0`, then
`h ≠ 0` [Fis18, §7 I, p. 45, footnote `*`]. -/
theorem ne_zero_of_polarOperator_eq_mul {f g h : MvPolynomial (Fin n ⊕ Fin n) ℝ} (hf : f ≠ 0)
    (hg : g ≠ 0) (hh : polarOperator h = polarOperator f * polarOperator g) : h ≠ 0 := by
  rintro rfl
  refine polarOperator_mul_ne_zero hf hg ?_
  rw [← hh, polarOperator, support_zero, Finset.sum_empty]

/-- The unit process: `1(x; ∂) = id`. -/
theorem polarOperator_one : polarOperator (1 : MvPolynomial (Fin n ⊕ Fin n) ℝ) = 1 := by
  refine LinearMap.ext fun F => ?_
  have hl : polarLeft (0 : Fin n ⊕ Fin n →₀ ℕ) = 0 := by ext i; simp [polarLeft]
  have hr : polarRight (0 : Fin n ⊕ Fin n →₀ ℕ) = 0 := by ext i; simp [polarRight]
  rw [show (1 : MvPolynomial (Fin n ⊕ Fin n) ℝ) = monomial 0 1 by rw [← C_apply, C_1],
    polarOperator_monomial, one_smul, polarMonomialOperator, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, hl, hr, ← C_apply, fischerOperator_C, C_1, one_smul, one_mul,
    Module.End.one_apply]

/-- **Footnote `*` of Fischer, for several factors** [Fis18, §7 I, p. 45, footnote `*`, "ein
Produkt mehrerer von {0} verschiedener Polarenprozesse"]: a product of nonzero polar processes
`f₁(x; ∂) ⋯ f_k(x; ∂)` is a polar process `h(x; ∂)` with `h ≠ 0`; in particular it is not the
process `{0}`. -/
theorem exists_polarOperator_eq_prod_ne_zero (l : List (MvPolynomial (Fin n ⊕ Fin n) ℝ))
    (hl : ∀ f ∈ l, f ≠ 0) :
    ∃ h, h ≠ 0 ∧ polarOperator h = (l.map polarOperator).prod := by
  induction l with
  | nil => exact ⟨1, one_ne_zero, by rw [polarOperator_one, List.map_nil, List.prod_nil]⟩
  | cons f l ih =>
    obtain ⟨h, hh0, hh⟩ := ih fun g hg => hl g (List.mem_cons_of_mem f hg)
    obtain ⟨k, hk⟩ := exists_polarOperator_eq_mul f h
    exact ⟨k, ne_zero_of_polarOperator_eq_mul (hl f List.mem_cons_self) hh0 hk,
      by rw [hk, hh, List.map_cons, List.prod_cons]⟩

theorem list_prod_polarOperator_ne_zero (l : List (MvPolynomial (Fin n ⊕ Fin n) ℝ))
    (hl : ∀ f ∈ l, f ≠ 0) : (l.map polarOperator).prod ≠ 0 := by
  obtain ⟨h, hh0, hh⟩ := exists_polarOperator_eq_prod_ne_zero l hl
  rw [← hh]
  intro h0
  refine hh0 (polarOperator_injective ?_)
  rw [h0, polarOperator, support_zero, Finset.sum_empty]

end CliffordAnalysis
