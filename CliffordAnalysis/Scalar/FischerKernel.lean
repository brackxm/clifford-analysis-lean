/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Scalar.FischerIsobaricPolar
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Fischer's kernels of linear operations

[Fis18, §10, pp. 54–61]. In the variables `x₁, …, xₙ; ξ₁, …, ξ_ν` a *Schar* `(F)` of functions
of `x` alone is a submodule of `ℝ[x]`, and a linear operation `A` for `(F)` with values among
the functions of `ξ` alone is *the case of separated variables* (66) (§10 I, p. 55). The
*Faltung* is here always the Fischer form `⟨F, G⟩ = [F(∂)G]₀`, Fischer's *Hauptfaltung*
(`fischerInner`). A polynomial `A(ξ; x)` in both rows is a *two-row function over `(F)`* when it
has a representation `∑ Qₖ(ξ) Pₖ(x)` with the `Pₖ` in `(F)` (§9, p. 54); Fischer shows this
equivalent to the `x`-Schar of `A` lying in `(F)`, and that is the condition used here
(`twoRowXSchar A ≤ S`).

* §10 II, (67), p. 55, and (72), p. 59: the operation *arising from the kernel* `A(ξ; x)` is
  `A F(ξ) = ⟨A(ξ; ·), F⟩ = [A(ξ; ∂) F(x)]_{x=0}` (`kernelOp`, `eval_kernelOp`,
  `eval_kernelOp_eq_coeff_zero_fischerOperator`); it is linear in `F` and in `A`, and
  `A F = 0` exactly when `F` is orthogonal to the `x`-Schar of `A` (`kernelOp_eq_zero_iff`).
* Satz 26, p. 55: an operation arises from at most one kernel which is a two-row function over
  `(F)` (`eq_of_kernelOp_eq`).
* Satz 28, p. 56, with its proof on pp. 56–57: if `A(ξ; x)` is the kernel of `A` for `(F)`,
  the `ξ`-Schar of `A(ξ; x)` is `A(F)` (`map_kernelOp_eq_twoRowXiSchar`), the rank of
  `A(ξ; x)` is the rank of `A` (`finrank_map_kernelOp`), the `x`-Schar is complementary in
  `(F)` to the null space `(F)_A` (`twoRowXSchar_inf_ker_kernelOp`,
  `twoRowXSchar_sup_inf_ker_kernelOp`), and it is the largest subschar of `(F)` orthogonal to
  `(F)_A` (`mem_twoRowXSchar_iff`).
* §10 V, p. 61: for a finite Schar `(F)` every linear operation of separated variables has a
  kernel, and by Satz 26 exactly one (`existsUnique_kernel`). In place of Fischer's (68)–(69)
  the kernel is built as `∑_a ξ^a Pₐ(x)`, with `Pₐ` the element of `(F)` representing the
  coefficient of `ξ^a` in `A F` for the definite Fischer form (`exists_fischerInner_eq`).
* Satz 27, pp. 55–56, with the proof on p. 57: `A` has a kernel exactly when `A` is finite and
  the largest subschar of `(F)` orthogonal to `(F)_A` (`fischerNullOrth`) has the rank of `A`
  (`exists_kernel_iff`; the necessity also as `kernelOp_finite_rank`).
* The *Einheitskern*, p. 61: for `ν = n` the kernel of `F(ξ) = A F(x)` is the unit kernel of
  `(F)`; for the Schar of the functions built from given power products `x^α`, `α ∈ S`, with
  the Hauptfaltung it is the function (54), `∑_{α ∈ S} ξ^α x^α / α!`
  (`twoRowUnitKernel`, `kernelOp_twoRowUnitKernel`, `eq_twoRowUnitKernel`), whose
  specialization at a point `ξ` is the kernel `unitKernel` of `Scalar/FischerPolarUnique.lean`
  (`twoRowSpecRight_twoRowUnitKernel`).
* Satz 29 and (70)–(71), p. 58: a two-row function over `(F)` and `(G)` gives a reciprocal
  pair: `A F = ⟨A(ξ; ·), F⟩` and `B G = ⟨A(·; x), G⟩` map `(F)` into `(G)` and `(G)` into
  `(F)`, `⟨A F, G⟩ = ⟨F, B G⟩` (71), `A(F)` is the `ξ`-Schar and `B(G)` the `x`-Schar
  (`kernelOp_reciprocal_pair`, `fischerInner_kernelOp`).
* Satz 30, p. 59, sufficiency: a finite `A` with `A(F)` in `(G)`, whose largest subschar of
  `(F)` orthogonal to `(F)_A` has the rank of `A`, is part of a reciprocal pair `A, B` for
  `(F)`, `(G)` (`exists_reciprocal_of_finrank`).
* Satz 31, p. 59, for finite Scharen: every reciprocal pair `A, B` for `(F)`, `(G)` arises in
  this way from exactly one two-row function over `(F)`, `(G)`
  (`existsUnique_kernel_reciprocal_pair`).

Fischer's coefficients are complex, with `Ā` in one member of each pair and the Faltung
`F̄(·) G(·)` conjugate in its first argument; here they are real, so the bars disappear. §10 II
allows any given Faltung of `(F)`; only the Hauptfaltung, the case of (72), is used here.
Sätze 29 and 31 take `A(ξ; x)` two-row over `(F)`, `(Ḡ)`; with real coefficients `(Ḡ) = (G)`.
Satz 31 is proved for finite Scharen, where Fischer needs only finite operations; of Satz 30
only the sufficiency is proved here. The necessity, the properties α, β, γ (pp. 58–59), the
footnote to Satz 29 on `R = BA`, `S = AB`, the isobaric form (73) and the determinant formula for
the unit kernel in the footnote on p. 61 are `Scalar/FischerKernelGram.lean`. Not formalized: the
reduction of §10 I to separated variables and the application of (73) to Satz 25 (pp. 60–61).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n ν : ℕ}

/-! ### The two halves of an exponent of `A(ξ; x)` -/

/-- The `ξ`-half `a` of an exponent `(a, b)` of `ξ^a x^b`. -/
def twoRowLeft (d : Fin ν ⊕ Fin n →₀ ℕ) : Fin ν →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp d).1

/-- The `x`-half `b` of an exponent `(a, b)` of `ξ^a x^b`. -/
def twoRowRight (d : Fin ν ⊕ Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  (Finsupp.sumFinsuppEquivProdFinsupp d).2

theorem sumElim_twoRowLeft_twoRowRight (d : Fin ν ⊕ Fin n →₀ ℕ) :
    Finsupp.sumElim (twoRowLeft d) (twoRowRight d) = d :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm_apply_apply d

/-! ### The operation arising from a kernel, (67) and (72) -/

/-- **The operation arising from the kernel `A(ξ; x)`** [Fis18, §10 II, (67), p. 55; (72),
p. 59], for the Hauptfaltung: `A F(ξ) = ⟨A(ξ; ·), F⟩ = ∑ c_{ab} b! F_b ξ^a` for
`A = ∑ c_{ab} ξ^a x^b`. -/
def kernelOp (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin ν) ℝ where
  toFun F := ∑ d ∈ A.support, monomial (twoRowLeft d)
    (A.coeff d * fischerWeight (twoRowRight d) * F.coeff (twoRowRight d))
  map_add' F G := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← map_add, ← mul_add]
    congr 2
  map_smul' c F := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [coeff_smul, smul_monomial, smul_eq_mul, smul_eq_mul]
    congr 1
    ring

theorem kernelOp_apply (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ) :
    kernelOp A F = ∑ d ∈ A.support, monomial (twoRowLeft d)
      (A.coeff d * fischerWeight (twoRowRight d) * F.coeff (twoRowRight d)) :=
  rfl

/-- The specialization of `ξ^a x^b` at `ξ = p` is `p^a x^b`. -/
theorem twoRowSpecRight_monomial (a : Fin ν →₀ ℕ) (b : Fin n →₀ ℕ) (c : ℝ) (p : Fin ν → ℝ) :
    twoRowSpecRight (monomial (Finsupp.sumElim a b) c) p =
      (c * eval p (monomial a (1 : ℝ))) • monomial b (1 : ℝ) := by
  rw [twoRowSpecRight, show monomial (Finsupp.sumElim a b) c =
    c • monomial (Finsupp.sumElim a b) (1 : ℝ) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, aeval_monomial_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, aeval_X_left_apply, aeval_C_comp]
  rw [← smul_eq_C_mul, smul_smul]

/-- `A(p; x) = ∑ c_{ab} p^a x^b`. -/
theorem twoRowSpecRight_eq_sum (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin ν → ℝ) :
    twoRowSpecRight A p = ∑ d ∈ A.support,
      (A.coeff d * eval p (monomial (twoRowLeft d) (1 : ℝ))) •
        monomial (twoRowRight d) (1 : ℝ) := by
  conv_lhs => rw [A.as_sum, twoRowSpecRight, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have := twoRowSpecRight_monomial (twoRowLeft d) (twoRowRight d) (A.coeff d) p
  rw [sumElim_twoRowLeft_twoRowRight] at this
  exact this

/-- **(67)** [Fis18, §10 II, (67), p. 55]: at every point `ξ = p`, `A F(p) = ⟨A(p; ·), F⟩`. -/
theorem eval_kernelOp (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ)
    (p : Fin ν → ℝ) : eval p (kernelOp A F) = fischerInner (twoRowSpecRight A p) F := by
  rw [twoRowSpecRight_eq_sum, fischerInner_sum_left, kernelOp_apply, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [fischerInner_smul_left, fischerInner_monomial_one, eval_monomial, eval_monomial]
  ring

/-- **(72)** [Fis18, §10 IV, (72), p. 59]: for the Hauptfaltung,
`A F(ξ) = [A(ξ; ∂) F(x)]_{x=0}`, at every point `ξ = p`. -/
theorem eval_kernelOp_eq_coeff_zero_fischerOperator (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) (p : Fin ν → ℝ) :
    eval p (kernelOp A F) = (fischerOperator n (twoRowSpecRight A p) F).coeff 0 := by
  rw [coeff_zero_fischerOperator, eval_kernelOp]

theorem twoRowSpecRight_add (A A' : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin ν → ℝ) :
    twoRowSpecRight (A + A') p = twoRowSpecRight A p + twoRowSpecRight A' p := by
  simp only [twoRowSpecRight, map_add]

theorem twoRowSpecRight_smul (c : ℝ) (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin ν → ℝ) :
    twoRowSpecRight (c • A) p = c • twoRowSpecRight A p := by
  simp only [twoRowSpecRight, map_smul]

theorem twoRowSpecRight_sub (A A' : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin ν → ℝ) :
    twoRowSpecRight (A - A') p = twoRowSpecRight A p - twoRowSpecRight A' p := by
  simp only [twoRowSpecRight, map_sub]

/-- The operation is additive in the kernel. -/
theorem kernelOp_add (A A' : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    kernelOp (A + A') = kernelOp A + kernelOp A' :=
  LinearMap.ext fun F => MvPolynomial.funext fun p => by
    rw [LinearMap.add_apply, map_add, eval_kernelOp, eval_kernelOp, eval_kernelOp,
      twoRowSpecRight_add, fischerInner_add_left]

/-- The operation is homogeneous in the kernel. -/
theorem kernelOp_smul (c : ℝ) (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    kernelOp (c • A) = c • kernelOp A :=
  LinearMap.ext fun F => MvPolynomial.funext fun p => by
    rw [LinearMap.smul_apply, smul_eval, eval_kernelOp, eval_kernelOp, twoRowSpecRight_smul,
      fischerInner_smul_left, mul_comm]

theorem kernelOp_sub (A A' : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    kernelOp (A - A') = kernelOp A - kernelOp A' :=
  LinearMap.ext fun F => MvPolynomial.funext fun p => by
    rw [LinearMap.sub_apply, map_sub, eval_kernelOp, eval_kernelOp, eval_kernelOp,
      twoRowSpecRight_sub, ← fischerInnerBilin_apply, map_sub]
    rfl

/-- `kernelOp` as a linear map in the kernel. -/
def kernelOpHom :
    MvPolynomial (Fin ν ⊕ Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin ν) ℝ where
  toFun := kernelOp
  map_add' := kernelOp_add
  map_smul' := kernelOp_smul

/-- The kernel `ξ^a x^b` gives `F ↦ b! F_b ξ^a`. -/
theorem kernelOp_monomial (a : Fin ν →₀ ℕ) (b : Fin n →₀ ℕ) (c : ℝ)
    (F : MvPolynomial (Fin n) ℝ) :
    kernelOp (monomial (Finsupp.sumElim a b) c) F =
      monomial a (c * fischerWeight b * F.coeff b) :=
  MvPolynomial.funext fun p => by
    rw [eval_kernelOp, twoRowSpecRight_monomial, fischerInner_smul_left,
      fischerInner_monomial_one, eval_monomial, eval_monomial]
    ring

/-! ### Specializations determine the kernel -/

/-- `A(p; x)` evaluated at `x = q` is `A(p; q)`. -/
theorem eval_twoRowSpecRight (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin ν → ℝ)
    (q : Fin n → ℝ) : eval q (twoRowSpecRight A p) = eval (Sum.elim p q) A := by
  induction A using MvPolynomial.induction_on with
  | C a => simp [twoRowSpecRight]
  | add A B hA hB => rw [twoRowSpecRight_add, map_add, hA, hB, map_add]
  | mul_X A i hA =>
    simp only [twoRowSpecRight, map_mul] at hA ⊢
    rw [hA]
    rcases i with i | i <;> simp

/-- A kernel all of whose specializations `A(p; x)` vanish is zero. -/
theorem eq_zero_of_forall_twoRowSpecRight {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ}
    (h : ∀ p, twoRowSpecRight A p = 0) : A = 0 :=
  MvPolynomial.funext fun x => by
    rw [map_zero, ← Sum.elim_comp_inl_inr x, ← eval_twoRowSpecRight, h, map_zero]

/-- `A(p; x)` lies in the `x`-Schar. -/
theorem twoRowSpecRight_mem_twoRowXSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin ν → ℝ) :
    twoRowSpecRight A p ∈ twoRowXSchar A :=
  Submodule.subset_span ⟨p, rfl⟩

/-- **The null space of `A`** [Fis18, §10 II, pp. 56–57]: `A F = 0` exactly when `F` is
orthogonal to the `x`-Schar of `A(ξ; x)`. -/
theorem kernelOp_eq_zero_iff (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ) :
    kernelOp A F = 0 ↔ ∀ P ∈ twoRowXSchar A, fischerInner P F = 0 := by
  constructor
  · intro h
    have hle : twoRowXSchar A ≤ LinearMap.ker ((fischerInnerBilin n).flip F) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, fischerInnerBilin_apply,
        ← eval_kernelOp, h, map_zero]
    intro P hP
    have := LinearMap.mem_ker.mp (hle hP)
    rwa [LinearMap.flip_apply, fischerInnerBilin_apply] at this
  · intro h
    exact MvPolynomial.funext fun p => by
      rw [eval_kernelOp, map_zero]
      exact h _ (twoRowSpecRight_mem_twoRowXSchar A p)

/-- `A` is injective on the `x`-Schar. -/
theorem eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ}
    {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ twoRowXSchar A) (h : kernelOp A P = 0) : P = 0 :=
  (fischerInner_self_eq_zero_iff P).mp ((kernelOp_eq_zero_iff A P).mp h P hP)

/-- The `x`-Schar is finite-dimensional. -/
instance finiteDimensional_twoRowXSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    FiniteDimensional ℝ (twoRowXSchar A) := by
  rw [twoRowXSchar_eq]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- The `ξ`-Schar is finite-dimensional. -/
instance finiteDimensional_twoRowXiSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    FiniteDimensional ℝ (twoRowXiSchar A) := by
  rw [twoRowXiSchar_eq]
  exact FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- `A F` lies in the `ξ`-Schar of `A(ξ; x)`: grouping by the `x`-exponents,
`A F = ∑_b b! F_b (∑_a c_{ab} ξ^a)`, a combination of the columns of the coefficient matrix. -/
theorem kernelOp_mem_twoRowXiSchar (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) : kernelOp A F ∈ twoRowXiSchar A := by
  have hA : A = ∑ a : twoRowLeftExps A, ∑ b : twoRowRightExps A,
      A.coeff (Finsupp.sumElim (a : Fin ν →₀ ℕ) (b : Fin n →₀ ℕ)) •
        monomial (Finsupp.sumElim (a : Fin ν →₀ ℕ) (b : Fin n →₀ ℕ)) (1 : ℝ) := by
    conv_lhs => rw [← aeval_X_left_apply A, aeval_eq_sum_twoRowMatrix]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← aeval_monomial_sumElim, aeval_X_left_apply]
  have hF : kernelOp A F = ∑ b : twoRowRightExps A,
      (fischerWeight (b : Fin n →₀ ℕ) * F.coeff b) •
        finsetMonomialMap (twoRowLeftExps A) ((twoRowMatrix A).transpose b) := by
    have hk : ∀ B : MvPolynomial (Fin ν ⊕ Fin n) ℝ, kernelOp B F = kernelOpHom B F := fun _ => rfl
    conv_lhs => rw [hA, hk]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [finsetMonomialMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.smul_sum,
      Matrix.transpose_apply, twoRowMatrix_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← hk, kernelOp_monomial]
    simp only [smul_monomial, smul_eq_mul]
    congr 1
    ring
  rw [hF, twoRowXiSchar_eq]
  exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-! ### Satz 26: at most one kernel -/

/-- **Satz 26 of Fischer** [Fis18, §10 II, Satz 26, p. 55]: a linear operation for `(F)` of
separated variables arises from at most one kernel `A(ξ; x)` which is a two-row function over
`(F)`. If two such kernels give the same operation on `(F)`, their difference `D` gives zero, so
`⟨D(p; ·), D(p; ·)⟩ = 0` for every `p`, and `D = 0`. -/
theorem eq_of_kernelOp_eq {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A A' : MvPolynomial (Fin ν ⊕ Fin n) ℝ} (hA : twoRowXSchar A ≤ S)
    (hA' : twoRowXSchar A' ≤ S) (h : ∀ F ∈ S, kernelOp A F = kernelOp A' F) : A = A' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_twoRowSpecRight fun p => ?_
  have hmem : twoRowSpecRight (A - A') p ∈ S := by
    rw [twoRowSpecRight_sub]
    exact S.sub_mem (hA (twoRowSpecRight_mem_twoRowXSchar A p))
      (hA' (twoRowSpecRight_mem_twoRowXSchar A' p))
  refine eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero
    (twoRowSpecRight_mem_twoRowXSchar _ p) ?_
  rw [kernelOp_sub, LinearMap.sub_apply, h _ hmem, sub_self]

/-! ### Satz 28: rank, `ξ`-Schar, `x`-Schar of the kernel -/

/-- The image of the `x`-Schar under `A` is the `ξ`-Schar [Fis18, §10 II, p. 56]: `A` is
injective on the `x`-Schar, which has the rank of the `ξ`-Schar (§9). -/
theorem map_twoRowXSchar_kernelOp (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    (twoRowXSchar A).map (kernelOp A) = twoRowXiSchar A := by
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.mpr fun F _ =>
    kernelOp_mem_twoRowXiSchar A F) ?_
  rw [← finrank_twoRowXSchar_eq_finrank_twoRowXiSchar, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj fun P Q hPQ => ?_
  have h := eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero
    ((twoRowXSchar A).sub_mem P.2 Q.2) (by
      rw [map_sub, sub_eq_zero]
      exact hPQ)
  exact Subtype.ext (sub_eq_zero.mp h)

/-- **Satz 28, the `ξ`-Schar** [Fis18, §10 II, Satz 28, p. 56]: if `A(ξ; x)` is a two-row
function over `(F)`, the `ξ`-Schar of `A(ξ; x)` is `A(F)`, the image of `(F)` under the operation
arising from it. -/
theorem map_kernelOp_eq_twoRowXiSchar {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ} (hA : twoRowXSchar A ≤ S) :
    S.map (kernelOp A) = twoRowXiSchar A :=
  le_antisymm (Submodule.map_le_iff_le_comap.mpr fun F _ => kernelOp_mem_twoRowXiSchar A F)
    ((map_twoRowXSchar_kernelOp A).symm.le.trans (Submodule.map_mono hA))

/-- **Satz 28, the rank** [Fis18, §10 II, Satz 28, p. 56]: the rank of `A(ξ; x)`, the common
dimension of its `x`-Schar and its `ξ`-Schar (§9), is the rank of `A`. -/
theorem finrank_map_kernelOp {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ} (hA : twoRowXSchar A ≤ S) :
    Module.finrank ℝ (S.map (kernelOp A)) = Module.finrank ℝ (twoRowXSchar A) := by
  rw [map_kernelOp_eq_twoRowXiSchar hA, finrank_twoRowXSchar_eq_finrank_twoRowXiSchar]

/-- For `P` in `(F)` there is `R` in the `x`-Schar with `A P = A R`. -/
theorem exists_mem_twoRowXSchar_kernelOp_eq {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ} (hA : twoRowXSchar A ≤ S)
    {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ S) :
    ∃ R ∈ twoRowXSchar A, kernelOp A R = kernelOp A P := by
  have hm : kernelOp A P ∈ (twoRowXSchar A).map (kernelOp A) := by
    rw [map_twoRowXSchar_kernelOp, ← map_kernelOp_eq_twoRowXiSchar hA]
    exact Submodule.mem_map_of_mem hP
  obtain ⟨R, hR, hRP⟩ := hm
  exact ⟨R, hR, hRP⟩

/-- **Satz 28, the `x`-Schar meets the null space trivially** [Fis18, §10 II, p. 57]. -/
theorem twoRowXSchar_inf_ker_kernelOp (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    twoRowXSchar A ⊓ LinearMap.ker (kernelOp A) = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun _ hP =>
    eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero hP.1 (LinearMap.mem_ker.mp hP.2)

/-- **Satz 28, the `x`-Schar is complementary to `(F)_A` in `(F)`** [Fis18, §10 II, Satz 28,
p. 56; p. 57]: with the null space `(F)_A = (F) ∩ ker A`, `(F)` is the sum of the `x`-Schar and
`(F)_A`, which meet in `0` (`twoRowXSchar_inf_ker_kernelOp`); so the `x`-Schar is a
*Grundbereich* for `A`. -/
theorem twoRowXSchar_sup_inf_ker_kernelOp {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ} (hA : twoRowXSchar A ≤ S) :
    twoRowXSchar A ⊔ (S ⊓ LinearMap.ker (kernelOp A)) = S := by
  refine le_antisymm (sup_le hA inf_le_left) fun P hP => ?_
  obtain ⟨R, hR, hRP⟩ := exists_mem_twoRowXSchar_kernelOp_eq hA hP
  refine Submodule.mem_sup.mpr ⟨R, hR, P - R, ⟨S.sub_mem hP (hA hR),
    LinearMap.mem_ker.mpr (by rw [map_sub, hRP, sub_self])⟩, by abel⟩

/-- **Satz 28, the `x`-Schar is the largest subschar of `(F)` orthogonal to `(F)_A`**
[Fis18, §10 II, Satz 28, p. 56; p. 57]: `P` lies in the `x`-Schar of `A(ξ; x)` exactly when
`P` lies in `(F)` and `⟨P, Φ⟩ = 0` for every `Φ` of `(F)` with `A Φ = 0`. -/
theorem mem_twoRowXSchar_iff {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ} (hA : twoRowXSchar A ≤ S)
    (P : MvPolynomial (Fin n) ℝ) :
    P ∈ twoRowXSchar A ↔ P ∈ S ∧ ∀ Φ ∈ S, kernelOp A Φ = 0 → fischerInner P Φ = 0 := by
  refine ⟨fun hP => ⟨hA hP, fun Φ _ hΦ => (kernelOp_eq_zero_iff A Φ).mp hΦ P hP⟩, ?_⟩
  rintro ⟨hP, horth⟩
  obtain ⟨R, hR, hRP⟩ := exists_mem_twoRowXSchar_kernelOp_eq hA hP
  have hker : kernelOp A (P - R) = 0 := by rw [map_sub, hRP, sub_self]
  have h1 := horth (P - R) (S.sub_mem hP (hA hR)) hker
  have h2 := (kernelOp_eq_zero_iff A (P - R)).mp hker R hR
  have h3 : fischerInner (P - R) (P - R) = 0 := by
    have : fischerInner (P - R) (P - R) = fischerInner P (P - R) - fischerInner R (P - R) := by
      simp only [← fischerInnerBilin_apply, map_sub, LinearMap.sub_apply]
      abel
    rw [this, h1, h2, sub_self]
  have := (fischerInner_self_eq_zero_iff (P - R)).mp h3
  rwa [sub_eq_zero.mp this]

/-- **Satz 27, necessity** [Fis18, §10 II, Satz 27, pp. 55–56]: if the operation arising from
a two-row function `A(ξ; x)` over `(F)` is the operation `A` for `(F)`, then `A` is finite, and
the largest subschar of `(F)` orthogonal to `(F)_A` (the `x`-Schar, `mem_twoRowXSchar_iff`) is
finite-dimensional of the same rank as `A`. -/
theorem kernelOp_finite_rank {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ} (hA : twoRowXSchar A ≤ S) :
    FiniteDimensional ℝ (S.map (kernelOp A)) ∧
      Module.finrank ℝ (twoRowXSchar A) = Module.finrank ℝ (S.map (kernelOp A)) := by
  rw [map_kernelOp_eq_twoRowXiSchar hA]
  exact ⟨inferInstance, finrank_twoRowXSchar_eq_finrank_twoRowXiSchar A⟩

/-! ### §10 V: every operation for a finite Schar has a kernel -/

/-- The Fischer form represents every linear functional on a finite-dimensional Schar: it is
definite, so `P ↦ ⟨P, ·⟩` is injective, hence onto the dual. -/
theorem exists_fischerInner_eq {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    [FiniteDimensional ℝ S] (ℓ : S →ₗ[ℝ] ℝ) : ∃ P ∈ S, ∀ F : S, ℓ F = fischerInner P F := by
  set B : S →ₗ[ℝ] Module.Dual ℝ S := (fischerInnerBilin n).compl₁₂ S.subtype S.subtype
  have hinj : Function.Injective B := by
    refine (injective_iff_map_eq_zero B).mpr fun P hP => ?_
    have h := LinearMap.congr_fun hP P
    simp only [B, LinearMap.compl₁₂_apply, Submodule.subtype_apply, fischerInnerBilin_apply,
      LinearMap.zero_apply] at h
    exact Subtype.ext ((fischerInner_self_eq_zero_iff _).mp h)
  obtain ⟨P, hP⟩ := ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hinj) ℓ
  refine ⟨P, P.2, fun F => ?_⟩
  rw [← hP]
  rfl

/-- The specialization of `ξ^a P(x)` at `ξ = p` is `p^a P`. -/
theorem twoRowSpecRight_rename_mul (a : Fin ν →₀ ℕ) (P : MvPolynomial (Fin n) ℝ)
    (p : Fin ν → ℝ) :
    twoRowSpecRight (rename Sum.inl (monomial a (1 : ℝ)) * rename Sum.inr P) p =
      eval p (monomial a (1 : ℝ)) • P := by
  rw [twoRowSpecRight, map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl,
    Sum.elim_comp_inr, aeval_C_comp, aeval_X_left_apply, smul_eq_C_mul]

/-- **Every linear operation for a finite Schar has exactly one kernel** [Fis18, §10 V, p. 61;
Satz 27, sufficiency; Satz 26]: for a finite-dimensional `(F)` and every linear `A` from `(F)`
to the functions of `ξ`, there is exactly one two-row function `A(ξ; x)` over `(F)` from which
`A` arises. In place of Fischer's (68)–(69), `A(ξ; x) = ∑_a ξ^a Pₐ(x)` with `Pₐ` in `(F)`
representing the coefficient of `ξ^a` in `A F` for the Fischer form. -/
theorem existsUnique_kernel {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    [FiniteDimensional ℝ S] (T : S →ₗ[ℝ] MvPolynomial (Fin ν) ℝ) :
    ∃! A : MvPolynomial (Fin ν ⊕ Fin n) ℝ,
      twoRowXSchar A ≤ S ∧ ∀ F : S, kernelOp A F = T F := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun A A' hA hA' =>
    eq_of_kernelOp_eq hA.1 hA'.1 fun F hF => (hA.2 ⟨F, hF⟩).trans (hA'.2 ⟨F, hF⟩).symm
  set b := Module.finBasis ℝ S
  set E : Finset (Fin ν →₀ ℕ) := Finset.univ.biUnion fun i => (T (b i)).support
  have hsupp : ∀ F : S, (T F).support ⊆ E := by
    intro F
    conv_lhs => rw [← b.sum_repr F, map_sum]
    refine MvPolynomial.support_sum.trans (Finset.biUnion_subset.mpr fun i _ => ?_)
    rw [map_smul]
    exact MvPolynomial.support_smul.trans (Finset.subset_biUnion_of_mem (fun i => (T (b i)).support)
      (Finset.mem_univ i))
  choose P hPS hP using fun a : Fin ν →₀ ℕ => exists_fischerInner_eq ((lcoeff ℝ a).comp T)
  have hspec : ∀ p, twoRowSpecRight
      (∑ a ∈ E, rename Sum.inl (monomial a (1 : ℝ)) * rename Sum.inr (P a)) p =
        ∑ a ∈ E, eval p (monomial a (1 : ℝ)) • P a := fun p => by
    rw [twoRowSpecRight, map_sum]
    exact Finset.sum_congr rfl fun a _ => twoRowSpecRight_rename_mul a (P a) p
  refine ⟨∑ a ∈ E, rename Sum.inl (monomial a (1 : ℝ)) * rename Sum.inr (P a), ?_, ?_⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    rw [SetLike.mem_coe, hspec]
    exact S.sum_mem fun a _ => S.smul_mem _ (hPS a)
  · intro F
    refine MvPolynomial.funext fun p => ?_
    rw [eval_kernelOp, hspec, fischerInner_sum_left]
    simp only [fischerInner_smul_left]
    rw [eval_eq p (T F), Finset.sum_subset (hsupp F) fun a _ ha => by
      rw [notMem_support_iff.mp ha, zero_mul]]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hP a F
    rw [LinearMap.comp_apply, lcoeff_apply] at this
    rw [← this, eval_monomial, one_mul, mul_comm, Finsupp.prod]

/-! ### Satz 27 -/

/-- **The largest subschar of `(F)` orthogonal to `(F)_A`** [Fis18, §10 II, Satz 27, p. 56]:
the `P` of `(F)` with `⟨P, Φ⟩ = 0` for every `Φ` of `(F)` with `A Φ = 0`. -/
def fischerNullOrth (S : Submodule ℝ (MvPolynomial (Fin n) ℝ))
    (T : S →ₗ[ℝ] MvPolynomial (Fin ν) ℝ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  S ⊓ ⨅ Φ : LinearMap.ker T, LinearMap.ker ((fischerInnerBilin n).flip ((Φ : S) : _))

theorem mem_fischerNullOrth {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {T : S →ₗ[ℝ] MvPolynomial (Fin ν) ℝ} {P : MvPolynomial (Fin n) ℝ} :
    P ∈ fischerNullOrth S T ↔
      P ∈ S ∧ ∀ Φ : S, T Φ = 0 → fischerInner P (Φ : MvPolynomial (Fin n) ℝ) = 0 := by
  simp only [fischerNullOrth, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.flip_apply, fischerInnerBilin_apply, Subtype.forall]

/-- **Satz 27 of Fischer** [Fis18, §10 II, Satz 27, pp. 55–56]: a linear operation `A` for
`(F)` of separated variables has a kernel exactly when `A` is finite and the largest subschar of
`(F)` orthogonal to `(F)_A` (`fischerNullOrth`) has the same rank as `A`. Sufficiency as on
p. 57: `A` is injective on that subschar `(M)`, so `A(M) = A(F)`, `(M)` and `(F)_A` are
complementary in `(F)`, and the kernel of `A` restricted to the finite `(M)` (§10 V) is the
kernel of `A`. -/
theorem exists_kernel_iff {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (T : S →ₗ[ℝ] MvPolynomial (Fin ν) ℝ) :
    (∃ A : MvPolynomial (Fin ν ⊕ Fin n) ℝ, twoRowXSchar A ≤ S ∧ ∀ F : S, kernelOp A F = T F) ↔
      FiniteDimensional ℝ (LinearMap.range T) ∧ FiniteDimensional ℝ (fischerNullOrth S T) ∧
        Module.finrank ℝ (fischerNullOrth S T) = Module.finrank ℝ (LinearMap.range T) := by
  constructor
  · rintro ⟨A, hA, hT⟩
    have hr : LinearMap.range T = S.map (kernelOp A) := by
      ext Q
      constructor
      · rintro ⟨F, rfl⟩
        exact ⟨F, F.2, hT F⟩
      · rintro ⟨F, hF, rfl⟩
        exact ⟨⟨F, hF⟩, (hT ⟨F, hF⟩).symm⟩
    have hM : fischerNullOrth S T = twoRowXSchar A := by
      ext P
      rw [mem_fischerNullOrth, mem_twoRowXSchar_iff hA]
      refine and_congr_right fun _ => ⟨fun h Φ hΦ hk => h ⟨Φ, hΦ⟩ (by rw [← hT]; exact hk),
        fun h Φ hk => h Φ Φ.2 (by rw [hT]; exact hk)⟩
    obtain ⟨hfin, hrk⟩ := kernelOp_finite_rank hA
    rw [hr, hM]
    exact ⟨hfin, inferInstance, hrk⟩
  · rintro ⟨hfinR, hfinM, hrk⟩
    set M := fischerNullOrth S T
    have hMS : M ≤ S := inf_le_left
    set ι : M →ₗ[ℝ] S := Submodule.inclusion hMS
    have hinj : Function.Injective (T ∘ₗ ι) := by
      refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
      have h := (mem_fischerNullOrth.mp P.2).2 (ι P) hP
      exact Subtype.ext ((fischerInner_self_eq_zero_iff _).mp h)
    have hrange : LinearMap.range (T ∘ₗ ι) = LinearMap.range T :=
      Submodule.eq_of_le_of_finrank_eq (LinearMap.range_comp_le_range ι T)
        ((LinearMap.finrank_range_of_inj hinj).trans hrk)
    obtain ⟨A, ⟨hAM, hAT⟩, -⟩ := existsUnique_kernel (T ∘ₗ ι)
    refine ⟨A, hAM.trans hMS, fun F => ?_⟩
    obtain ⟨m, hm⟩ : T F ∈ LinearMap.range (T ∘ₗ ι) := by
      rw [hrange]
      exact LinearMap.mem_range_self T F
    have hker : T (F - ι m) = 0 := by
      rw [map_sub, ← LinearMap.comp_apply, hm, sub_self]
    have hzero : kernelOp A ((F - ι m : S) : MvPolynomial (Fin n) ℝ) = 0 :=
      (kernelOp_eq_zero_iff A _).mpr fun P hP => (mem_fischerNullOrth.mp (hAM hP)).2 _ hker
    have h1 := hAT m
    rw [Submodule.coe_sub, map_sub, sub_eq_zero] at hzero
    rw [hzero, ← hm]
    exact h1

/-! ### The Einheitskern (54) -/

/-- **The unit kernel of the power products of `S`** [Fis18, §10 V, p. 61; §7 I, (54), p. 46]:
`∑_{α ∈ S} ξ^α x^α / α!`, a function of two rows `ξ₁, …, ξₙ; x₁, …, xₙ`. -/
def twoRowUnitKernel (S : Finset (Fin n →₀ ℕ)) : MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  ∑ α ∈ S, monomial (Finsupp.sumElim α α) (1 / fischerWeight α)

/-- Its specialization at a point `ξ` is the kernel `ω(ξ; x)` of `Scalar/FischerPolarUnique`. -/
theorem twoRowSpecRight_twoRowUnitKernel (S : Finset (Fin n →₀ ℕ)) (p : Fin n → ℝ) :
    twoRowSpecRight (twoRowUnitKernel S) p = unitKernel S p := by
  rw [twoRowUnitKernel, twoRowSpecRight, map_sum, unitKernel]
  refine Finset.sum_congr rfl fun α _ => ?_
  have := twoRowSpecRight_monomial α α (1 / fischerWeight α) p
  rw [twoRowSpecRight] at this
  rw [this, eval_monomial, one_mul, Finsupp.prod_pow, smul_monomial, smul_eq_mul, mul_one]
  congr 1
  ring

/-- The `x`-Schar of the unit kernel lies in the Schar of the functions built from the power
products of `S`. -/
theorem twoRowXSchar_twoRowUnitKernel_le (S : Finset (Fin n →₀ ℕ)) :
    twoRowXSchar (twoRowUnitKernel S) ≤ restrictSupport ℝ (S : Set (Fin n →₀ ℕ)) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  rw [SetLike.mem_coe, twoRowSpecRight_twoRowUnitKernel, unitKernel]
  exact Submodule.sum_mem _ fun α hα =>
    (monomial_mem_restrictSupport ℝ).mpr (Or.inl (Finset.mem_coe.mpr hα))

/-- **The unit kernel reproduces** [Fis18, §10 V, p. 61]: the operation arising from
`∑_{α ∈ S} ξ^α x^α / α!` is `F(x) ↦ F(ξ)` on the functions built from the power products of
`S`. -/
theorem kernelOp_twoRowUnitKernel {S : Finset (Fin n →₀ ℕ)} {F : MvPolynomial (Fin n) ℝ}
    (hF : F.support ⊆ S) : kernelOp (twoRowUnitKernel S) F = F :=
  MvPolynomial.funext fun p => by
    rw [eval_kernelOp, twoRowSpecRight_twoRowUnitKernel, fischerInner_comm,
      ← eval_eq_fischerInner_unitKernel hF]

/-- **The Einheitskern is (54)** [Fis18, §10 V, p. 61]: with the Hauptfaltung, the unit kernel
of the Schar of the functions built from the power products `x^α`, `α ∈ S` — the only two-row
function over it from which `F(x) ↦ F(ξ)` arises — is `∑_{α ∈ S} ξ^α x^α / α!`. -/
theorem eq_twoRowUnitKernel {S : Finset (Fin n →₀ ℕ)} {A : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hA : twoRowXSchar A ≤ restrictSupport ℝ (S : Set (Fin n →₀ ℕ)))
    (h : ∀ F ∈ restrictSupport ℝ (S : Set (Fin n →₀ ℕ)), kernelOp A F = F) :
    A = twoRowUnitKernel S :=
  eq_of_kernelOp_eq hA (twoRowXSchar_twoRowUnitKernel_le S) fun F hF => by
    rw [h F hF, kernelOp_twoRowUnitKernel ((mem_restrictSupport_iff ℝ).mp hF)]

/-! ### Satz 29, (70)–(71): reciprocal pairs from kernels -/

/-- `A(p; x)` for the kernel with the rows exchanged is `A(ξ; p)`. -/
theorem twoRowSpecRight_rename_sumComm (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (q : Fin n → ℝ) :
    twoRowSpecRight (rename (Equiv.sumComm (Fin ν) (Fin n)) A) q = twoRowSpecLeft A q := by
  have he : (Sum.elim (fun i => C (q i)) X ∘ ⇑(Equiv.sumComm (Fin ν) (Fin n)) :
      Fin ν ⊕ Fin n → MvPolynomial (Fin ν) ℝ) = Sum.elim X fun j => C (q j) := by
    funext i
    rcases i with i | i <;> rfl
  rw [twoRowSpecRight, aeval_rename, twoRowSpecLeft, he]

/-- `A(ξ; q)` for the kernel with the rows exchanged is `A(q; x)`. -/
theorem twoRowSpecLeft_rename_sumComm (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin ν → ℝ) :
    twoRowSpecLeft (rename (Equiv.sumComm (Fin ν) (Fin n)) A) p = twoRowSpecRight A p := by
  have he : ((Sum.elim X fun j => C (p j)) ∘ ⇑(Equiv.sumComm (Fin ν) (Fin n)) :
      Fin ν ⊕ Fin n → MvPolynomial (Fin n) ℝ) = Sum.elim (fun i => C (p i)) X := by
    funext i
    rcases i with i | i <;> rfl
  rw [twoRowSpecLeft, aeval_rename, twoRowSpecRight, he]

theorem twoRowXSchar_rename_sumComm (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    twoRowXSchar (rename (Equiv.sumComm (Fin ν) (Fin n)) A) = twoRowXiSchar A := by
  rw [twoRowXSchar, twoRowXiSchar, funext (twoRowSpecRight_rename_sumComm A)]

theorem twoRowXiSchar_rename_sumComm (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    twoRowXiSchar (rename (Equiv.sumComm (Fin ν) (Fin n)) A) = twoRowXSchar A := by
  rw [twoRowXSchar, twoRowXiSchar, funext (twoRowSpecLeft_rename_sumComm A)]

/-- **(71)** [Fis18, §10 III, (70)–(71), p. 58]: with `A F = ⟨A(ξ; ·), F⟩` and
`B G = ⟨A(·; x), G⟩` (the operation from the kernel with the rows exchanged),
`⟨A F, G⟩ = ⟨F, B G⟩` for all `F(x)`, `G(ξ)`; both sides are `⟨G(··) A(··; ·), F(·)⟩`. -/
theorem fischerInner_kernelOp (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) (G : MvPolynomial (Fin ν) ℝ) :
    fischerInner (kernelOp A F) G =
      fischerInner F (kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G) := by
  induction A using MvPolynomial.induction_on' with
  | monomial d c =>
    obtain ⟨a, b, rfl⟩ : ∃ a b, d = Finsupp.sumElim a b :=
      ⟨_, _, (sumElim_twoRowLeft_twoRowRight d).symm⟩
    have hr : rename (Equiv.sumComm (Fin ν) (Fin n)) (monomial (Finsupp.sumElim a b) c) =
        monomial (Finsupp.sumElim b a) c := by
      have he : Finsupp.mapDomain (Equiv.sumComm (Fin ν) (Fin n)) (Finsupp.sumElim a b) =
          Finsupp.sumElim b a := by
        rw [← Finsupp.equivMapDomain_eq_mapDomain]
        refine Finsupp.ext fun i => ?_
        rcases i with i | i <;> simp [Finsupp.equivMapDomain_apply]
      rw [rename_monomial, he]
    rw [hr, kernelOp_monomial, kernelOp_monomial, fischerInner_comm F,
      show monomial a (c * fischerWeight b * F.coeff b) =
        (c * fischerWeight b * F.coeff b) • monomial a (1 : ℝ) by
          rw [smul_monomial, smul_eq_mul, mul_one],
      show monomial b (c * fischerWeight a * G.coeff a) =
        (c * fischerWeight a * G.coeff a) • monomial b (1 : ℝ) by
          rw [smul_monomial, smul_eq_mul, mul_one],
      fischerInner_smul_left, fischerInner_smul_left, fischerInner_monomial_one,
      fischerInner_monomial_one]
    ring
  | add A A' hA hA' =>
    rw [kernelOp_add, LinearMap.add_apply, fischerInner_add_left, hA, hA', map_add,
      kernelOp_add, LinearMap.add_apply, fischerInner_add_right]

/-- **Satz 29 of Fischer** [Fis18, §10 III, Satz 29, p. 58], with real coefficients: if
`A(ξ; x)` is a two-row function over `(F)` and `(G)`, the operations `A F = ⟨A(ξ; ·), F⟩` for
`(F)` and `B G = ⟨A(·; x), G⟩` for `(G)` form a reciprocal pair: `A` maps `(F)` into `(G)`, `B`
maps `(G)` into `(F)`, and `⟨A F, G⟩ = ⟨F, B G⟩`. Moreover (p. 58, by Sätze 28 and 16)
`A(F)` is the `ξ`-Schar and `B(G)` the `x`-Schar of `A(ξ; x)`. -/
theorem kernelOp_reciprocal_pair {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {T : Submodule ℝ (MvPolynomial (Fin ν) ℝ)} {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ}
    (hS : twoRowXSchar A ≤ S) (hT : twoRowXiSchar A ≤ T) :
    (∀ F ∈ S, kernelOp A F ∈ T) ∧
      (∀ G ∈ T, kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G ∈ S) ∧
      (∀ F G, fischerInner (kernelOp A F) G =
        fischerInner F (kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G)) ∧
      S.map (kernelOp A) = twoRowXiSchar A ∧
      T.map (kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A)) = twoRowXSchar A := by
  have hS' : twoRowXSchar (rename (Equiv.sumComm (Fin ν) (Fin n)) A) ≤ T := by
    rwa [twoRowXSchar_rename_sumComm]
  have hmapT := map_kernelOp_eq_twoRowXiSchar hS'
  have hxi := twoRowXiSchar_rename_sumComm A
  rw [hxi] at hmapT
  refine ⟨fun F _ => hT (kernelOp_mem_twoRowXiSchar A F), fun G _ => ?_,
    fischerInner_kernelOp A, map_kernelOp_eq_twoRowXiSchar hS, hmapT⟩
  have := kernelOp_mem_twoRowXiSchar (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G
  rw [hxi] at this
  exact hS this

/-- **Satz 30 of Fischer, sufficiency** [Fis18, §10 III, Satz 30, p. 59], with real
coefficients: a finite linear operation `A` for `(F)` with `A(F)` in `(G)`, whose largest
subschar of `(F)` orthogonal to `(F)_A` has the rank of `A`, is part of a reciprocal pair
`A, B` for `(F)`, `(G)`: by Satz 27 it has a kernel, and Satz 29 applies. -/
theorem exists_reciprocal_of_finrank {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {T' : Submodule ℝ (MvPolynomial (Fin ν) ℝ)} (T : S →ₗ[ℝ] MvPolynomial (Fin ν) ℝ)
    (hT : ∀ F, T F ∈ T') [FiniteDimensional ℝ (LinearMap.range T)]
    [FiniteDimensional ℝ (fischerNullOrth S T)]
    (hrk : Module.finrank ℝ (fischerNullOrth S T) = Module.finrank ℝ (LinearMap.range T)) :
    ∃ B : MvPolynomial (Fin ν) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ, (∀ G ∈ T', B G ∈ S) ∧
      ∀ (F : S) (G : MvPolynomial (Fin ν) ℝ),
        fischerInner (T F) G = fischerInner (F : MvPolynomial (Fin n) ℝ) (B G) := by
  obtain ⟨A, hA, hAT⟩ := (exists_kernel_iff T).mpr ⟨inferInstance, inferInstance, hrk⟩
  have hAT' : twoRowXiSchar A ≤ T' := by
    rw [← map_kernelOp_eq_twoRowXiSchar hA]
    rintro _ ⟨F, hF, rfl⟩
    have := hT ⟨F, hF⟩
    rw [← hAT ⟨F, hF⟩] at this
    exact this
  obtain ⟨-, hB, hadj, -, -⟩ := kernelOp_reciprocal_pair hA hAT'
  exact ⟨kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A), hB, fun F G => by
    rw [← hAT F, hadj]⟩

/-- **Satz 31 of Fischer, for finite Scharen** [Fis18, §10 III, Satz 31, p. 59]: for
finite-dimensional `(F)`, `(G)` and a reciprocal pair `A, B` for `(F)`, `(G)` — linear, `A`
mapping `(F)` into `(G)`, `B` mapping `(G)` into `(F)`, `⟨A F, G⟩ = ⟨F, B G⟩` — there is exactly
one two-row function `A(ξ; x)` over `(F)`, `(G)` from which `A` arises; `B` then arises from the
kernel with the rows exchanged. -/
theorem existsUnique_kernel_reciprocal_pair {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {T : Submodule ℝ (MvPolynomial (Fin ν) ℝ)} [FiniteDimensional ℝ S]
    (L : S →ₗ[ℝ] MvPolynomial (Fin ν) ℝ) (M : T →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hL : ∀ F, L F ∈ T) (hM : ∀ G, M G ∈ S)
    (hLM : ∀ (F : S) (G : T),
      fischerInner (L F) (G : MvPolynomial (Fin ν) ℝ) =
        fischerInner (F : MvPolynomial (Fin n) ℝ) (M G)) :
    ∃! A : MvPolynomial (Fin ν ⊕ Fin n) ℝ,
      twoRowXSchar A ≤ S ∧ twoRowXiSchar A ≤ T ∧ (∀ F : S, kernelOp A F = L F) ∧
        ∀ G : T, kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G = M G := by
  obtain ⟨A, ⟨hAS, hAL⟩, hAu⟩ := existsUnique_kernel L
  have hAT : twoRowXiSchar A ≤ T := by
    rw [← map_kernelOp_eq_twoRowXiSchar hAS]
    rintro _ ⟨F, hF, rfl⟩
    have := hL ⟨F, hF⟩
    rw [← hAL ⟨F, hF⟩] at this
    exact this
  refine ⟨A, ⟨hAS, hAT, hAL, fun G => ?_⟩, fun A' hA' => hAu A' ⟨hA'.1, hA'.2.2.1⟩⟩
  have hBS := ((kernelOp_reciprocal_pair hAS hAT).2.1 G G.2)
  obtain ⟨D, hDdef⟩ : ∃ D, D = M G - kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G :=
    ⟨_, rfl⟩
  have hD : D ∈ S := hDdef ▸ S.sub_mem (hM G) hBS
  have e1 : fischerInner D D = fischerInner D (M G) -
      fischerInner D (kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G) := by
    nth_rewrite 2 [hDdef]
    rw [← fischerInnerBilin_apply, map_sub]
    rfl
  have e2 := hLM ⟨D, hD⟩ G
  have e3 := hAL ⟨D, hD⟩
  simp only at e2 e3
  have h0 : fischerInner D D = 0 := by
    rw [e1, ← e2, ← fischerInner_kernelOp, e3, sub_self]
  have h := (fischerInner_self_eq_zero_iff D).mp h0
  rw [hDdef, sub_eq_zero] at h
  exact h.symm

end CliffordAnalysis
