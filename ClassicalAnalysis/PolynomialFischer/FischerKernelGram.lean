/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PolynomialFischer.FischerKernel
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Fischer's kernels: the properties α–γ, products of kernels, (73) and the unit kernel

[Fis18, §10 III–V, pp. 58–61]. The setting is that of `PolynomialFischer/FischerKernel.lean`: Scharen are
submodules of `ℝ[x]`, the Faltung is the Fischer form `⟨F, G⟩ = [F(∂)G]₀` (the Hauptfaltung),
and `kernelOp A` is the operation `A F(ξ) = ⟨A(ξ; ·), F⟩` arising from the kernel `A(ξ; x)`.

* The properties α, β, γ, pp. 58–59: for a linear operation `A` for `(F)` and a Schar `(G)` of
  functions of `ξ`, the three properties
  α: `A` has a kernel which is a two-row function over `(G)`;
  β: `A(F) ≤ (G)`, `A` is finite and the largest subschar of `(F)` orthogonal to `(F)_A` has
  the rank of `A`;
  γ: `A` is finite and part of a reciprocal pair `A, B` for `(F)`, `(G)`
  are equivalent (`kernel_reciprocal_tfae`). The step γ ⇒ β is the necessity in Satz 30
  (`fischerNullOrth_finrank_of_reciprocal`), which `PolynomialFischer/FischerKernel.lean` lacks.
* The footnote to Satz 29, p. 58: the operations `R = BA` and `S = AB` have the kernels
  `R(x; y) = ⟨A(·; y), A(·; x)⟩` and `S(ξ; η) = ⟨A(η; ·), A(ξ; ·)⟩`. Here for any two kernels
  in a chain: the operation of `K(η; ξ)` after that of `A(ξ; x)` arises from the kernel
  `(K ∘ A)(η; x) = ⟨K(η; ·), A(·; x)⟩` (`kernelComp`, `eval_kernelComp`,
  `kernelOp_kernelComp`), and the two products of the footnote are its two instances
  (`kernelOp_kernelComp_swap_left`, `kernelOp_kernelComp_swap_right`).
* (73), p. 60: if, for weights `> 0`, the functions of `(F)` are isobaric of weight `s` and
  `A(ξ; x)` is isobaric of weight `s` in the `x` alone, then `A(ξ; ∂) F(x)` no longer depends
  on `x`, so `A F = A(ξ; ∂) F(x)` without setting `x = 0`; likewise for `B`
  (`fischerOperator_twoRowSpecRight_eq_C`, `fischerOperator_twoRowSpecLeft_eq_C`).
* The footnote to §10 V, p. 61: if `(F)` has rank `ρ`, `F₁, …, F_ρ` are linearly independent
  functions of `(F)`, `m_{αβ} = ⟨F_α, F_β⟩` and `Δ = |m_{αβ}|`, the unit kernel of `(F)` is
  the bordered determinant
  `A(ξ; x) = −(1/Δ) |m_{αβ}, F_α(ξ); F_β(x), 0|`
  (`det_fischerGram_ne_zero`, `twoRowXSchar_fischerDetKernel_le`, `kernelOp_fischerDetKernel`,
  `eq_fischerDetKernel`); it equals `∑_{α,β} (m⁻¹)_{βα} F_α(ξ) F_β(x)`
  (`fischerDetKernel_eq_sum`).

Fischer's coefficients are complex, with `Ā` in one member of each reciprocal pair and the
Faltung conjugate in its first argument; here they are real, so the bars disappear, and
`(Ḡ) = (G)`. Only the Hauptfaltung is used. In γ the operation `B` is a linear map defined on
`(G)` with values in `(F)`, and `⟨A F, G⟩ = ⟨F, B G⟩` for `F` in `(F)`, `G` in `(G)`; Fischer's
definition of a reciprocal pair (§3) is `PolynomialFischer/FischerPolarSystems.lean`. In (73) the isobaric hypothesis
on `A(ξ; x)` is put on its specializations `A(p; x)` at the points `ξ = p`, and the conclusion is
stated at every point.
The determinant has rows `m_{α1}, …, m_{αρ}, F_α(ξ)` and last row `F₁(x), …, F_ρ(x), 0`, as
printed. Not formalized: the reduction of §10 I to separated variables (here every operation
already takes its values in a separate polynomial ring `ℝ[ξ]`), and the application of (73) to
the isobaric reciprocal polar processes of Satz 25 (pp. 60–61).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open MvPolynomial

variable {μ ν n : ℕ}

/-! ### The properties α, β, γ -/

/-- **Satz 30 of Fischer, necessity** [Fis18, §10 III, Satz 30, p. 59; property γ ⇒ β,
pp. 58–59], with real coefficients: if the finite operation `A` for `(F)` is part of a
reciprocal pair `A, B` for `(F)`, `(G)`, the largest subschar of `(F)` orthogonal to `(F)_A` is
finite and has the rank of `A`. `A` is injective on that subschar, and `B` maps `A(F)`
injectively into it. -/
theorem fischerNullOrth_finrank_of_reciprocal {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {T : Submodule ℝ (MvPolynomial (Fin ν) ℝ)} (L : S →ₗ[ℝ] MvPolynomial (Fin ν) ℝ)
    [FiniteDimensional ℝ (LinearMap.range L)] (hL : ∀ F, L F ∈ T)
    (B : T →ₗ[ℝ] MvPolynomial (Fin n) ℝ) (hB : ∀ G, B G ∈ S)
    (hLB : ∀ (F : S) (G : T), fischerInner (L F) (G : MvPolynomial (Fin ν) ℝ) =
      fischerInner (F : MvPolynomial (Fin n) ℝ) (B G)) :
    FiniteDimensional ℝ (fischerNullOrth S L) ∧
      Module.finrank ℝ (fischerNullOrth S L) = Module.finrank ℝ (LinearMap.range L) := by
  have hMS : fischerNullOrth S L ≤ S := inf_le_left
  set f : fischerNullOrth S L →ₗ[ℝ] LinearMap.range L :=
    (L ∘ₗ Submodule.inclusion hMS).codRestrict (LinearMap.range L)
      fun P => LinearMap.mem_range_self L _
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun P hP => ?_
    have hP' : L (Submodule.inclusion hMS P) = 0 := congrArg Subtype.val hP
    have h := (mem_fischerNullOrth.mp P.2).2 (Submodule.inclusion hMS P) hP'
    exact Subtype.ext ((fischerInner_self_eq_zero_iff _).mp h)
  have : FiniteDimensional ℝ (fischerNullOrth S L) := Module.Finite.of_injective f hf
  have hRT : LinearMap.range L ≤ T := by
    rintro _ ⟨F, rfl⟩
    exact hL F
  have hg : ∀ G : LinearMap.range L, B (Submodule.inclusion hRT G) ∈ fischerNullOrth S L := by
    intro G
    refine mem_fischerNullOrth.mpr ⟨hB _, fun Φ hΦ => ?_⟩
    rw [fischerInner_comm, ← hLB, hΦ, fischerInner_zero_left]
  set g : LinearMap.range L →ₗ[ℝ] fischerNullOrth S L :=
    (B ∘ₗ Submodule.inclusion hRT).codRestrict (fischerNullOrth S L) hg
  have hginj : Function.Injective g := by
    refine (injective_iff_map_eq_zero g).mpr fun G hG => ?_
    have hG' : B (Submodule.inclusion hRT G) = 0 := congrArg Subtype.val hG
    obtain ⟨F₀, hF₀⟩ := G.2
    have h0 : fischerInner (G : MvPolynomial (Fin ν) ℝ) G = 0 := by
      have := hLB F₀ (Submodule.inclusion hRT G)
      rw [hG', fischerInner_zero_right] at this
      rw [← this, hF₀]
      rfl
    exact Subtype.ext ((fischerInner_self_eq_zero_iff _).mp h0)
  exact ⟨inferInstance, le_antisymm (LinearMap.finrank_le_finrank_of_injective hf)
    (LinearMap.finrank_le_finrank_of_injective hginj)⟩

/-- **The properties α, β, γ are equivalent** [Fis18, §10 III, pp. 58–59], with real
coefficients. For a linear operation `A` for `(F)` and a Schar `(G)` of functions of `ξ`:
α, `A` has a kernel which is a two-row function over `(G)`;
β, `A(F) ≤ (G)`, `A` is finite, and the largest subschar of `(F)` orthogonal to `(F)_A` is
finite of the rank of `A`;
γ, `A` is finite and part of a reciprocal pair `A, B` for `(F)`, `(G)`.
α ⇒ γ is Satz 29, γ ⇒ β the necessity in Satz 30, β ⇒ α Satz 27. -/
theorem kernel_reciprocal_tfae {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    {T : Submodule ℝ (MvPolynomial (Fin ν) ℝ)} (L : S →ₗ[ℝ] MvPolynomial (Fin ν) ℝ) :
    List.TFAE
      [∃ A : MvPolynomial (Fin ν ⊕ Fin n) ℝ, twoRowXSchar A ≤ S ∧ twoRowXiSchar A ≤ T ∧
          ∀ F : S, kernelOp A F = L F,
        (∀ F, L F ∈ T) ∧ FiniteDimensional ℝ (LinearMap.range L) ∧
          FiniteDimensional ℝ (fischerNullOrth S L) ∧
          Module.finrank ℝ (fischerNullOrth S L) = Module.finrank ℝ (LinearMap.range L),
        FiniteDimensional ℝ (LinearMap.range L) ∧ (∀ F, L F ∈ T) ∧
          ∃ B : T →ₗ[ℝ] MvPolynomial (Fin n) ℝ, (∀ G, B G ∈ S) ∧
            ∀ (F : S) (G : T), fischerInner (L F) (G : MvPolynomial (Fin ν) ℝ) =
              fischerInner (F : MvPolynomial (Fin n) ℝ) (B G)] := by
  tfae_have 1 → 3 := by
    rintro ⟨A, hAS, hAT, hAL⟩
    obtain ⟨hfin, -, -⟩ := (exists_kernel_iff L).mp ⟨A, hAS, hAL⟩
    obtain ⟨hA1, hA2, hadj, -, -⟩ := kernelOp_reciprocal_pair hAS hAT
    refine ⟨hfin, fun F => ?_, kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) ∘ₗ T.subtype,
      fun G => hA2 G G.2, fun F G => ?_⟩
    · rw [← hAL F]
      exact hA1 F F.2
    · rw [← hAL F, hadj]
      rfl
  tfae_have 3 → 2 := by
    rintro ⟨hfin, hL, B, hB, hLB⟩
    obtain ⟨hM, hrk⟩ := fischerNullOrth_finrank_of_reciprocal L hL B hB hLB
    exact ⟨hL, hfin, hM, hrk⟩
  tfae_have 2 → 1 := by
    rintro ⟨hL, hfin, hM, hrk⟩
    obtain ⟨A, hAS, hAL⟩ := (exists_kernel_iff L).mpr ⟨hfin, hM, hrk⟩
    refine ⟨A, hAS, ?_, hAL⟩
    rw [← map_kernelOp_eq_twoRowXiSchar hAS]
    rintro _ ⟨F, hF, rfl⟩
    have := hL ⟨F, hF⟩
    rw [← hAL ⟨F, hF⟩] at this
    exact this
  tfae_finish

/-! ### Products of kernels: the footnote to Satz 29 -/

/-- The specialization of `P(ξ) Q(x)` at `ξ = p` is `P(p) Q`. -/
theorem twoRowSpecRight_rename_mul_rename (P : MvPolynomial (Fin ν) ℝ)
    (Q : MvPolynomial (Fin n) ℝ) (p : Fin ν → ℝ) :
    twoRowSpecRight (rename Sum.inl P * rename Sum.inr Q) p = eval p P • Q := by
  rw [twoRowSpecRight, map_mul, aeval_rename, aeval_rename, Sum.elim_comp_inl,
    Sum.elim_comp_inr, aeval_C_comp, aeval_X_left_apply, smul_eq_C_mul]

/-- `A(ξ; q)` evaluated at `ξ = p` is `A(p; q)`. -/
theorem eval_twoRowSpecLeft (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (q : Fin n → ℝ)
    (p : Fin ν → ℝ) : eval p (twoRowSpecLeft A q) = eval (Sum.elim p q) A := by
  rw [← twoRowSpecRight_rename_sumComm, eval_twoRowSpecRight, eval_rename,
    show (Sum.elim q p ∘ ⇑(Equiv.sumComm (Fin ν) (Fin n))) = Sum.elim p q from
      funext fun i => by rcases i with i | i <;> rfl]

/-- `A(ξ; q) = ∑ c_{ab} q^b ξ^a` for `A = ∑ c_{ab} ξ^a x^b`. -/
theorem twoRowSpecLeft_eq_sum (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (q : Fin n → ℝ) :
    twoRowSpecLeft A q = ∑ e ∈ A.support,
      eval q (monomial (twoRowRight e) (1 : ℝ)) • monomial (twoRowLeft e) (A.coeff e) :=
  MvPolynomial.funext fun p => by
    rw [eval_twoRowSpecLeft, map_sum]
    conv_lhs => rw [A.as_sum, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h := eval_twoRowSpecRight (monomial (Finsupp.sumElim (twoRowLeft e) (twoRowRight e))
      (A.coeff e)) p q
    rw [twoRowSpecRight_monomial, sumElim_twoRowLeft_twoRowRight] at h
    rw [← h, smul_eval, smul_eval, eval_monomial, eval_monomial, eval_monomial]
    ring

/-- **The kernel of a product of operations** [Fis18, §10 III, footnote to Satz 29, p. 58]:
for kernels `K(η; ξ)` and `A(ξ; x)`, the kernel `(K ∘ A)(η; x) = ⟨K(η; ·), A(·; x)⟩`, written
as `∑ (K c_{ab} ξ^a)(η) x^b` for `A = ∑ c_{ab} ξ^a x^b`. -/
def kernelComp (K : MvPolynomial (Fin μ ⊕ Fin ν) ℝ) (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    MvPolynomial (Fin μ ⊕ Fin n) ℝ :=
  ∑ e ∈ A.support, rename Sum.inl (kernelOp K (monomial (twoRowLeft e) (A.coeff e))) *
    rename Sum.inr (monomial (twoRowRight e) (1 : ℝ))

theorem twoRowSpecRight_kernelComp (K : MvPolynomial (Fin μ ⊕ Fin ν) ℝ)
    (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin μ → ℝ) :
    twoRowSpecRight (kernelComp K A) p = ∑ e ∈ A.support,
      eval p (kernelOp K (monomial (twoRowLeft e) (A.coeff e))) •
        monomial (twoRowRight e) (1 : ℝ) := by
  rw [kernelComp, twoRowSpecRight, map_sum]
  exact Finset.sum_congr rfl fun e _ => twoRowSpecRight_rename_mul_rename _ _ p

/-- **The values of the product kernel** [Fis18, §10 III, footnote to Satz 29, p. 58]:
`(K ∘ A)(q; y) = ⟨K(q; ·), A(·; y)⟩`, the Faltung in the middle row. -/
theorem eval_kernelComp (K : MvPolynomial (Fin μ ⊕ Fin ν) ℝ)
    (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (q : Fin μ → ℝ) (y : Fin n → ℝ) :
    eval (Sum.elim q y) (kernelComp K A) =
      fischerInner (twoRowSpecRight K q) (twoRowSpecLeft A y) := by
  rw [← eval_twoRowSpecRight, twoRowSpecRight_kernelComp, ← eval_kernelOp,
    twoRowSpecLeft_eq_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [smul_eval, map_smul, smul_eval, mul_comm]

/-- **The operation of the product kernel is the product of the operations** [Fis18, §10 III,
footnote to Satz 29, p. 58]: `(K ∘ A) F = K (A F)`. -/
theorem kernelOp_kernelComp (K : MvPolynomial (Fin μ ⊕ Fin ν) ℝ)
    (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (F : MvPolynomial (Fin n) ℝ) :
    kernelOp (kernelComp K A) F = kernelOp K (kernelOp A F) :=
  MvPolynomial.funext fun p => by
    rw [eval_kernelOp, twoRowSpecRight_kernelComp, fischerInner_sum_left, kernelOp_apply A F,
      map_sum (kernelOp K), map_sum (eval p)]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [fischerInner_smul_left, fischerInner_monomial_one,
      show monomial (twoRowLeft e) (A.coeff e * fischerWeight (twoRowRight e) *
          F.coeff (twoRowRight e)) =
        (fischerWeight (twoRowRight e) * F.coeff (twoRowRight e)) •
          monomial (twoRowLeft e) (A.coeff e) by
        rw [smul_monomial, smul_eq_mul]
        ring_nf,
      map_smul, smul_eval]
    ring

/-- **`R = BA`** [Fis18, §10 III, footnote to Satz 29, p. 58]: for the reciprocal pair
`A F = ⟨A(ξ; ·), F⟩`, `B G = ⟨A(·; x), G⟩`, the operation `B A` arises from the kernel
`R(x; y) = ⟨A(·; x), A(·; y)⟩`. -/
theorem kernelOp_kernelComp_swap_left (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) :
    kernelOp (kernelComp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) A) F =
      kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) (kernelOp A F) :=
  kernelOp_kernelComp _ A F

/-- **`S = AB`** [Fis18, §10 III, footnote to Satz 29, p. 58]: the operation `A B` arises from
the kernel `S(ξ; η) = ⟨A(ξ; ·), A(η; ·)⟩`. -/
theorem kernelOp_kernelComp_swap_right (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ)
    (G : MvPolynomial (Fin ν) ℝ) :
    kernelOp (kernelComp A (rename (Equiv.sumComm (Fin ν) (Fin n)) A)) G =
      kernelOp A (kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G) :=
  kernelOp_kernelComp A _ G

/-! ### (73): isobaric kernels -/

/-- **(73), first line** [Fis18, §10 IV, (73), p. 60]: for weights `w > 0`, if every
specialization `A(p; x)` is isobaric of weight `s` and `F` is isobaric of weight `s`, then
`A(p; ∂) F(x)` is the constant `A F(p)`: the evaluation at `x = 0` in (72) is not needed. -/
theorem fischerOperator_twoRowSpecRight_eq_C {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) {s : ℝ}
    {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ}
    (hA : ∀ p, (twoRowSpecRight A p).IsWeightedHomogeneous w s)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) (p : Fin ν → ℝ) :
    fischerOperator n (twoRowSpecRight A p) F = C (eval p (kernelOp A F)) := by
  rw [fischerOperator_eq_C_of_weight_eq hw (hA p) hF, eval_kernelOp_eq_coeff_zero_fischerOperator]

/-- **(73), second line** [Fis18, §10 IV, (73), p. 60]: for weights `w' > 0` on the `ξ`, if
every specialization `A(ξ; q)` is isobaric of weight `t` and `G` is isobaric of weight `t`,
then `A(∂; q) G(ξ)` is the constant `B G(q)`, `B` arising from the kernel with the rows
exchanged. -/
theorem fischerOperator_twoRowSpecLeft_eq_C {w' : Fin ν → ℝ} (hw : ∀ i, 0 < w' i) {t : ℝ}
    {A : MvPolynomial (Fin ν ⊕ Fin n) ℝ}
    (hA : ∀ q, (twoRowSpecLeft A q).IsWeightedHomogeneous w' t)
    {G : MvPolynomial (Fin ν) ℝ} (hG : G.IsWeightedHomogeneous w' t) (q : Fin n → ℝ) :
    fischerOperator ν (twoRowSpecLeft A q) G =
      C (eval q (kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) A) G)) := by
  rw [← twoRowSpecRight_rename_sumComm]
  refine fischerOperator_twoRowSpecRight_eq_C hw (fun q' => ?_) hG q
  rw [twoRowSpecRight_rename_sumComm]
  exact hA q'

/-! ### The unit kernel as a bordered determinant -/

/-- **The Gram matrix** `m_{αβ} = ⟨F_α, F_β⟩` [Fis18, §10 V, footnote, p. 61]. -/
def fischerGram {ρ : ℕ} (F : Fin ρ → MvPolynomial (Fin n) ℝ) : Matrix (Fin ρ) (Fin ρ) ℝ :=
  Matrix.of fun α β => fischerInner (F α) (F β)

/-- **`Δ ≠ 0`** [Fis18, §10 V, footnote, p. 61; §3, Satz 12]: the Gram determinant of linearly
independent functions is nonzero, the Fischer form being definite. -/
theorem det_fischerGram_ne_zero {ρ : ℕ} {F : Fin ρ → MvPolynomial (Fin n) ℝ}
    (hF : LinearIndependent ℝ F) : (fischerGram F).det ≠ 0 := by
  intro h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hrow : ∀ α, fischerInner (F α) (∑ β, v β • F β) = 0 := fun α => by
    have := congrFun hv α
    simp only [Pi.zero_apply] at this
    rw [Matrix.mulVec, dotProduct] at this
    rw [fischerInner_sum_right, ← this]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [fischerInner_smul_right, fischerGram, Matrix.of_apply, mul_comm]
  have hG : ∑ β, v β • F β = 0 := by
    refine (fischerInner_self_eq_zero_iff _).mp ?_
    rw [fischerInner_sum_left]
    exact Finset.sum_eq_zero fun α _ => by rw [fischerInner_smul_left, hrow, mul_zero]
  exact hv0 (funext fun β => Fintype.linearIndependent_iff.mp hF v hG β)

/-- **The bordered Gram matrix** [Fis18, §10 V, footnote, p. 61]: rows `m_{α1}, …, m_{αρ},
F_α(ξ)` for `α = 1, …, ρ` and the last row `F₁(x), …, F_ρ(x), 0`, in the variables
`ξ₁, …, ξₙ; x₁, …, xₙ`. -/
def borderedFischerGram {ρ : ℕ} (F : Fin ρ → MvPolynomial (Fin n) ℝ) :
    Matrix (Fin ρ ⊕ Unit) (Fin ρ ⊕ Unit) (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
  Matrix.fromBlocks ((fischerGram F).map C) (Matrix.of fun α _ => rename Sum.inl (F α))
    (Matrix.of fun _ β => rename Sum.inr (F β)) 0

/-- **Fischer's determinant kernel** [Fis18, §10 V, footnote, p. 61]:
`A(ξ; x) = −(1/Δ) |m_{αβ}, F_α(ξ); F_β(x), 0|` with `Δ = |m_{αβ}|`. -/
def fischerDetKernel {ρ : ℕ} (F : Fin ρ → MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n ⊕ Fin n) ℝ :=
  -C (1 / (fischerGram F).det) * (borderedFischerGram F).det

/-- Expanding the bordered determinant along the Schur complement: the determinant kernel is
`∑_{α,β} (m⁻¹)_{βα} F_α(ξ) F_β(x)`. -/
theorem fischerDetKernel_eq_sum {ρ : ℕ} {F : Fin ρ → MvPolynomial (Fin n) ℝ}
    (hF : LinearIndependent ℝ F) :
    fischerDetKernel F = ∑ β, ∑ α,
      rename Sum.inl (C ((fischerGram F)⁻¹ β α) * F α) * rename Sum.inr (F β) := by
  have hΔ := det_fischerGram_ne_zero hF
  set m := fischerGram F
  let _ : Invertible m := m.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hΔ)
  set f : Matrix (Fin ρ) (Fin ρ) ℝ →+* Matrix (Fin ρ) (Fin ρ) (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
    (C : ℝ →+* MvPolynomial (Fin n ⊕ Fin n) ℝ).mapMatrix
  let _ : Invertible (f m) := Invertible.map f m
  have hfm : f m = m.map C := rfl
  have hinv : ⅟(f m) = m⁻¹.map C := by
    rw [← map_invOf, Matrix.invOf_eq_nonsing_inv]
    rfl
  rw [fischerDetKernel, borderedFischerGram, ← hfm, Matrix.det_fromBlocks₁₁,
    Matrix.det_unique (n := Unit), ← RingHom.map_det]
  simp only [hinv, Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_apply,
    Matrix.of_apply, Matrix.map_apply]
  have hc : C (1 / (fischerGram F).det) * C m.det = (1 : MvPolynomial (Fin n ⊕ Fin n) ℝ) := by
    rw [← map_mul, one_div, inv_mul_cancel₀ hΔ, map_one]
  have hX : ∑ α, (∑ β, rename Sum.inr (F β) * C (m⁻¹ β α)) * rename Sum.inl (F α) =
      ∑ β, ∑ α, rename Sum.inl (C (m⁻¹ β α) * F α) * rename Sum.inr (F β) := by
    simp only [Finset.sum_mul]
    refine Finset.sum_comm.trans
      (Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => ?_)
    rw [map_mul, rename_C]
    ring
  linear_combination (∑ α, (∑ β, rename Sum.inr (F β) * C (m⁻¹ β α)) *
    rename Sum.inl (F α)) * hc + hX

theorem twoRowSpecRight_fischerDetKernel {ρ : ℕ} {F : Fin ρ → MvPolynomial (Fin n) ℝ}
    (hF : LinearIndependent ℝ F) (p : Fin n → ℝ) :
    twoRowSpecRight (fischerDetKernel F) p =
      ∑ β, ∑ α, ((fischerGram F)⁻¹ β α * eval p (F α)) • F β := by
  rw [fischerDetKernel_eq_sum hF, twoRowSpecRight, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← twoRowSpecRight, twoRowSpecRight_rename_mul_rename, eval_mul, eval_C]

/-- The `x`-Schar of the determinant kernel lies in the span of `F₁, …, F_ρ`. -/
theorem twoRowXSchar_fischerDetKernel_le {ρ : ℕ} {F : Fin ρ → MvPolynomial (Fin n) ℝ}
    (hF : LinearIndependent ℝ F) :
    twoRowXSchar (fischerDetKernel F) ≤ Submodule.span ℝ (Set.range F) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨p, rfl⟩
  rw [SetLike.mem_coe, twoRowSpecRight_fischerDetKernel hF]
  exact Submodule.sum_mem _ fun β _ => Submodule.sum_mem _ fun α _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)

/-- **The determinant kernel reproduces** [Fis18, §10 V, footnote, p. 61]: the operation
arising from `−(1/Δ) |m_{αβ}, F_α(ξ); F_β(x), 0|` is `F(x) ↦ F(ξ)` on the span of
`F₁, …, F_ρ`. -/
theorem kernelOp_fischerDetKernel {ρ : ℕ} {F : Fin ρ → MvPolynomial (Fin n) ℝ}
    (hF : LinearIndependent ℝ F) {G : MvPolynomial (Fin n) ℝ}
    (hG : G ∈ Submodule.span ℝ (Set.range F)) : kernelOp (fischerDetKernel F) G = G := by
  have hΔ := det_fischerGram_ne_zero hF
  have hmN : fischerGram F * (fischerGram F)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hΔ)
  induction hG using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨γ, rfl⟩ := hG
    refine MvPolynomial.funext fun p => ?_
    rw [eval_kernelOp, twoRowSpecRight_fischerDetKernel hF, fischerInner_sum_left]
    simp only [fischerInner_sum_left, fischerInner_smul_left]
    rw [Finset.sum_comm]
    have key : ∀ α, ∑ β, (fischerGram F)⁻¹ β α * eval p (F α) * fischerInner (F β) (F γ) =
        eval p (F α) * (1 : Matrix (Fin ρ) (Fin ρ) ℝ) γ α := fun α => by
      rw [← hmN, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [fischerGram, Matrix.of_apply, fischerInner_comm]
      ring
    simp only [key, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  | zero => rw [map_zero]
  | add G G' _ _ hG hG' => rw [map_add, hG, hG']
  | smul c G _ hG => rw [map_smul, hG]

/-- **Fischer's determinant formula for the unit kernel** [Fis18, §10 V, footnote, p. 61],
with real coefficients: if `(F)` has rank `ρ`, `F₁, …, F_ρ` are `ρ` linearly independent
functions of `(F)`, `m_{αβ} = ⟨F_α, F_β⟩` and `Δ = |m_{αβ}|`, the unit kernel of `(F)` — the
two-row function `A(ξ; x)` over `(F)` from which `F(x) ↦ F(ξ)` arises — is
`A(ξ; x) = −(1/Δ) |m_{αβ}, F_α(ξ); F_β(x), 0|`. -/
theorem eq_fischerDetKernel {S : Submodule ℝ (MvPolynomial (Fin n) ℝ)} [FiniteDimensional ℝ S]
    {ρ : ℕ} {F : Fin ρ → MvPolynomial (Fin n) ℝ} (hF : LinearIndependent ℝ F)
    (hFS : ∀ α, F α ∈ S) (hρ : Module.finrank ℝ S = ρ) {A : MvPolynomial (Fin n ⊕ Fin n) ℝ}
    (hA : twoRowXSchar A ≤ S) (h : ∀ G ∈ S, kernelOp A G = G) :
    A = -C (1 / (fischerGram F).det) * (borderedFischerGram F).det := by
  show A = fischerDetKernel F
  have hspan : Submodule.span ℝ (Set.range F) = S := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨α, rfl⟩
      exact hFS α
    · rw [finrank_span_eq_card hF, Fintype.card_fin, hρ]
  have hD := twoRowXSchar_fischerDetKernel_le hF
  rw [hspan] at hD
  refine eq_of_kernelOp_eq hA hD fun G hG => ?_
  rw [h G hG, kernelOp_fischerDetKernel hF (hspan ▸ hG)]

end ClassicalAnalysis
