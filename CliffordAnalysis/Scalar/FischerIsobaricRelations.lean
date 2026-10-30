/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Scalar.FischerRelations
public import CliffordAnalysis.Scalar.FischerProjection

/-!
# Fischer's relations between given functions: the constants of `R = BA` and the isobaric case

[Fis18, §11 I, p. 65; §11 II, pp. 65–66]. For given `f₁(x), …, f_ν(x)` and a finite set `S` of
exponents `α ∈ ℕ^ν`, `Scalar/FischerRelations.lean` has the operations `A F = ∑_α [f^α(∂) F]₀ ξ^α /
α!` and `B G = ∑_α [∂^α G]₀ f^α(x) / α!` of (75), the Scharen `(M)`, `(N)` and the decompositions
`F = M + Φ` (78), `G = N + Ψ` (79).

* §11 I, p. 65: there are constants `a₁, …, a_r` with `M = (a₁ R + ⋯ + a_r Rʳ) F` and
  `N = (a₁ S + ⋯ + a_r Sʳ) G` in (78)–(79), `R = BA`, `S = AB`
  (`fischerRelationBA`, `fischerRelationAB`, `exists_polynomial_fischerRelation_decomposition`).
* §11 II, p. 65: give `ξ₁, …, ξ_ν` weights `l₁, …, l_ν`, and let `(Θ)` be the isobaric `Θ(ξ)` with
  `Θ(f(x)) = 0` (`isobaricRelations`). By Hilbert's basis theorem finitely many `Θ₁, …, Θ_k` of
  `(Θ)` generate it: an isobaric `Θ` lies in `(Θ)` exactly when `Θ ≡ 0 mod Θ₁, …, Θ_k`
  (`exists_finset_isobaricRelations`). So the Schar `(Ψ)` of the isobaric `Ψ` of weight `s` with
  `Ψ(f(x)) = 0` is the Schar `(Ψ')` of those `≡ 0 mod Θ₁, …, Θ_k`.
* pp. 65–66, (80)–(81): with `(G*)` the isobaric functions of weight `s`, that is `S` the
  exponents of weight `s`, `(N)` is the Schar of the functions (80)
  `N(ξ) = ∑_α [f^α(∂) F]₀ ξ^α / α!`, and by §6 II the orthogonal complement `(N')` of `(Ψ')` in
  `(G*)` is the Schar of the isobaric `N'` of weight `s` with `Θ̄ᵢ(∂) N' = 0` (81)
  (`forall_fischerInner_eq_zero_iff_fischerOperator`). Since `(Ψ) = (Ψ')`, `(N) = (N')`: the
  isobaric solutions of (81) of weight `s` are given by (80)
  (`mem_twoRowXiSchar_fischerRelationKernel_iff_isobaric`, `exists_fischerRelationA_eq_iff`; with
  the generators from Hilbert's theorem, `exists_finset_isobaricRelations_solutions`), and (79)
  reads `G = N' + Ψ'` (`existsUnique_isobaric_decomposition`).
* p. 66: if moreover each `fⱼ(x)` is isobaric of weight `lⱼ` for weights `h₁, …, hₙ` of the
  variables `x`, then `(M)` is isobaric of weight `s`
  (`isWeightedHomogeneous_of_mem_twoRowXSchar_fischerRelationKernel`), `(F)` may be taken to be the
  isobaric functions of `x` of weight `s` (`mem_twoRowXiSchar_iff_exists_isWeightedHomogeneous`),
  and the signs `[ ]₀` may be dropped, `f^α(∂) F` being a constant for `F` of weight `s`
  (`fischerOperator_aeval_monomial_eq_C`).

Fischer's coefficients are complex, with `f̄` and `Θ̄` in one member of each pair; here they are
real. Fischer takes `lⱼ > 0`; here positivity is assumed only where it is used: the set `S` of
exponents of weight `s` is a hypothesis `α ∈ S ↔ l(α) = s`, which positive weights make
satisfiable (`exists_finset_weight_eq`), and the constants `[f^α(∂) F]₀` need `hᵢ > 0`. The
generators `Θ₁, …, Θ_k` enter (80)–(81) only through their defining property, for any finite set
of isobaric functions with that property. Fischer's closing remark on the Clebsch–Gordan series
(p. 66) is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n ν : ℕ}

/-! ### §11 I: the constants `a₁, …, a_r` -/

section Constants

/-- If `A E = E' A`, then `A p(E) = p(E') A` for every polynomial `p`. -/
theorem apply_aeval_of_comm {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] (A : V →ₗ[ℝ] W) {E : Module.End ℝ V} {E' : Module.End ℝ W}
    (h : ∀ v, A (E v) = E' (A v)) (p : Polynomial ℝ) (v : V) :
    A (Polynomial.aeval E p v) = Polynomial.aeval E' p (A v) := by
  induction p using Polynomial.induction_on generalizing v with
  | C a => simp [Polynomial.aeval_C, Module.algebraMap_end_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k a ih =>
    rw [pow_succ, ← mul_assoc,
      map_mul (Polynomial.aeval E) (Polynomial.C a * Polynomial.X ^ k) Polynomial.X,
      map_mul (Polynomial.aeval E') (Polynomial.C a * Polynomial.X ^ k) Polynomial.X,
      Polynomial.aeval_X, Polynomial.aeval_X, Module.End.mul_apply, Module.End.mul_apply, ih, h]

/-- A polynomial without constant term in `E` kills the kernel of `E`. -/
theorem aeval_apply_eq_zero_of_apply_eq_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (E : Module.End ℝ V) {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0) {v : V} (hv : E v = 0) :
    Polynomial.aeval E p v = 0 := by
  have hp : p = p.divX * Polynomial.X := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add p]
    rw [hp0, map_zero, add_zero, mul_comm]
  rw [hp, map_mul, Polynomial.aeval_X, Module.End.mul_apply, hv, map_zero]

/-- **Fischer's `R = BA`** [Fis18, §11 I, p. 65], on the functions of `x`. -/
def fischerRelationBA (S : Finset (Fin ν →₀ ℕ)) (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) (fischerRelationKernel S f)) ∘ₗ
    kernelOp (fischerRelationKernel S f)

/-- **Fischer's `S = AB`** [Fis18, §11 I, p. 65], on the functions of `ξ`. -/
def fischerRelationAB (S : Finset (Fin ν →₀ ℕ)) (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    Module.End ℝ (MvPolynomial (Fin ν) ℝ) :=
  kernelOp (fischerRelationKernel S f) ∘ₗ
    kernelOp (rename (Equiv.sumComm (Fin ν) (Fin n)) (fischerRelationKernel S f))

theorem fischerRelationBA_apply (S : Finset (Fin ν →₀ ℕ)) (f : Fin ν → MvPolynomial (Fin n) ℝ)
    (F : MvPolynomial (Fin n) ℝ) :
    fischerRelationBA S f F = fischerRelationB S f (fischerRelationA S f F) := by
  rw [fischerRelationBA, LinearMap.comp_apply, kernelOp_fischerRelationKernel,
    kernelOp_rename_fischerRelationKernel]

theorem fischerRelationAB_apply (S : Finset (Fin ν →₀ ℕ)) (f : Fin ν → MvPolynomial (Fin n) ℝ)
    (G : MvPolynomial (Fin ν) ℝ) :
    fischerRelationAB S f G = fischerRelationA S f (fischerRelationB S f G) := by
  rw [fischerRelationAB, LinearMap.comp_apply, kernelOp_fischerRelationKernel,
    kernelOp_rename_fischerRelationKernel]

/-- **The constants `a₁, …, a_r`** [Fis18, §11 I, p. 65]: there is a polynomial `p` without
constant term, `p(t) = a₁ t + ⋯ + a_r tʳ`, such that the decompositions (78)–(79) are
`M = p(R) F` and `N = p(S) G`, `R = BA`, `S = AB`: whenever `F = M + Φ` with `M` in `(M)` and
`A Φ = 0`, and whenever `G = N + Ψ` with `N` in `(N)` and `B Ψ = 0`. As in §6 II (48), `p` comes
from the minimal polynomial of `R` on the finite-dimensional `(M)`, where `R` is injective
(`exists_polynomial_projection`); `A R = S A` carries it over to `S`. -/
theorem exists_polynomial_fischerRelation_decomposition (S : Finset (Fin ν →₀ ℕ))
    (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧
      (∀ F M : MvPolynomial (Fin n) ℝ, M ∈ twoRowXSchar (fischerRelationKernel S f) →
        fischerRelationA S f (F - M) = 0 → Polynomial.aeval (fischerRelationBA S f) p F = M) ∧
      (∀ G N : MvPolynomial (Fin ν) ℝ, N ∈ twoRowXiSchar (fischerRelationKernel S f) →
        fischerRelationB S f (G - N) = 0 → Polynomial.aeval (fischerRelationAB S f) p G = N) := by
  set K := fischerRelationKernel S f
  set R := fischerRelationBA S f
  have hmaps : ∀ F, R F ∈ twoRowXSchar K := fun F => by
    rw [fischerRelationBA_apply, ← SetLike.mem_coe, ← range_fischerRelationB]
    exact ⟨_, rfl⟩
  set T : Module.End ℝ (twoRowXSchar K) := R.restrict fun F _ => hmaps F
  have hT : ∀ v : twoRowXSchar K, ((T v : twoRowXSchar K) : MvPolynomial (Fin n) ℝ) = R v :=
    fun v => rfl
  have hinj : ∀ v : twoRowXSchar K, T v = 0 → v = 0 := by
    intro v hv
    have h0 : R v = 0 := by rw [← hT, hv, ZeroMemClass.coe_zero]
    have hA : fischerRelationA S f v = 0 := by
      rw [← fischerInner_self_eq_zero_iff, fischerInner_fischerRelationA,
        ← fischerRelationBA_apply, h0, fischerInner_zero_right]
    exact Subtype.ext (eq_zero_of_mem_twoRowXSchar_of_kernelOp_eq_zero v.2
      ((kernelOp_fischerRelationKernel S f v).trans hA))
  obtain ⟨p, hp0, hpR, -⟩ := exists_polynomial_projection T fun v hv => hinj _ hv
  have hsurj : Function.Surjective T :=
    LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero T).mpr hinj)
  have hres : ∀ v : twoRowXSchar K,
      Polynomial.aeval R p (v : MvPolynomial (Fin n) ℝ) = v := by
    intro v
    obtain ⟨u, rfl⟩ := hsurj v
    exact (apply_aeval_of_comm (twoRowXSchar K).subtype (E := T) (E' := R) (fun w => hT w) p
      (T u)).symm.trans (congrArg Subtype.val (hpR u))
  have hM : ∀ F M, M ∈ twoRowXSchar K → fischerRelationA S f (F - M) = 0 →
      Polynomial.aeval R p F = M := by
    intro F M hM hA
    have hRΦ : R (F - M) = 0 := by
      change kernelOp _ (kernelOp K (F - M)) = 0
      rw [kernelOp_fischerRelationKernel, hA, map_zero]
    have h := aeval_apply_eq_zero_of_apply_eq_zero R hp0 hRΦ
    rw [map_sub, sub_eq_zero] at h
    exact h.trans (hres ⟨M, hM⟩)
  refine ⟨p, hp0, hM, fun G N hN hB => ?_⟩
  have hcomm : ∀ F, kernelOp K (R F) = fischerRelationAB S f (kernelOp K F) := fun F => rfl
  rw [← map_twoRowXSchar_kernelOp] at hN
  obtain ⟨F, hF, rfl⟩ := hN
  have hSΨ : fischerRelationAB S f (G - kernelOp K F) = 0 := by
    rw [fischerRelationAB, LinearMap.comp_apply, kernelOp_rename_fischerRelationKernel, hB,
      map_zero]
  have h := aeval_apply_eq_zero_of_apply_eq_zero _ hp0 hSΨ
  rw [map_sub, sub_eq_zero] at h
  rw [h, ← apply_aeval_of_comm (kernelOp K) hcomm,
    hM F F hF (by rw [sub_self, ← kernelOp_fischerRelationKernel, map_zero])]

end Constants

/-! ### §11 II: the isobaric relations and Hilbert's basis theorem -/

section Isobaric

/-- **Fischer's `(Θ)`** [Fis18, §11 II, p. 65]: the isobaric functions `Θ(ξ)`, for the weights
`l₁, …, l_ν` of `ξ₁, …, ξ_ν`, with `Θ(f(x)) = 0`. -/
def isobaricRelations (l : Fin ν → ℝ) (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    Set (MvPolynomial (Fin ν) ℝ) :=
  {Θ | (∃ t, Θ.IsWeightedHomogeneous l t) ∧ aeval f Θ = 0}

/-- **Hilbert's basis theorem for `(Θ)`** [Fis18, §11 II, p. 65]: finitely many `Θ₁, …, Θ_k` of
`(Θ)` can be chosen so that every `Θ` of `(Θ)` satisfies `Θ ≡ 0 mod Θ₁, …, Θ_k`; then `(Θ)` is
the set of all isobaric functions satisfying this congruence. -/
theorem exists_finset_isobaricRelations (l : Fin ν → ℝ) (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    ∃ T : Finset (MvPolynomial (Fin ν) ℝ), (T : Set (MvPolynomial (Fin ν) ℝ)) ⊆
      isobaricRelations l f ∧ ∀ Θ : MvPolynomial (Fin ν) ℝ, (∃ t, Θ.IsWeightedHomogeneous l t) →
        (aeval f Θ = 0 ↔ Θ ∈ Ideal.span (T : Set (MvPolynomial (Fin ν) ℝ))) := by
  obtain ⟨T, hT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (isobaricRelations l f)).mp (IsNoetherian.noetherian (R := MvPolynomial (Fin ν) ℝ)
      (Submodule.span (MvPolynomial (Fin ν) ℝ) (isobaricRelations l f)))
  have hker : Ideal.span (isobaricRelations l f) ≤ RingHom.ker (aeval f).toRingHom :=
    Ideal.span_le.mpr fun Θ hΘ => (RingHom.mem_ker).mpr hΘ.2
  refine ⟨T, hT, fun Θ hΘ => ⟨fun h => ?_, fun h => ?_⟩⟩
  · change Θ ∈ Submodule.span _ _
    rw [← hspan]
    exact Ideal.subset_span ⟨hΘ, h⟩
  · exact (RingHom.mem_ker).mp (hker (by change Θ ∈ Submodule.span _ _; rwa [hspan]))

/-- For positive weights there is a finite set `S` of the exponents of weight `s`. -/
theorem exists_finset_weight_eq {l : Fin ν → ℝ} (hl : ∀ j, 0 < l j) (s : ℝ) :
    ∃ S : Finset (Fin ν →₀ ℕ), ∀ α, α ∈ S ↔ Finsupp.weight l α = s :=
  ⟨(finite_setOf_weight_eq hl s).toFinset, fun α => by simp⟩

/-- With `S` the exponents of weight `s`, the functions of `(G*)` are the isobaric functions of
weight `s`. -/
theorem support_subset_iff_isWeightedHomogeneous {l : Fin ν → ℝ} {s : ℝ}
    {S : Finset (Fin ν →₀ ℕ)} (hS : ∀ α, α ∈ S ↔ Finsupp.weight l α = s)
    (Ψ : MvPolynomial (Fin ν) ℝ) : Ψ.support ⊆ S ↔ Ψ.IsWeightedHomogeneous l s :=
  ⟨fun h d hd => (hS d).mp (h (mem_support_iff.mpr hd)),
    fun h d hd => (hS d).mpr (h (mem_support_iff.mp hd))⟩

/-- **The orthogonal complement of `(Ψ')` is `(N')`** [Fis18, §11 II, (81), p. 66, by §6 II]:
for `Θ₁, …, Θ_k` isobaric and `N` isobaric of weight `s`, `N` is orthogonal to every isobaric `Ψ`
of weight `s` with `Ψ ≡ 0 mod Θ₁, …, Θ_k` exactly when `Θᵢ(∂) N = 0` for every `i`. -/
theorem forall_fischerInner_eq_zero_iff_fischerOperator {l : Fin ν → ℝ} {s : ℝ}
    {T : Finset (MvPolynomial (Fin ν) ℝ)} (hT : ∀ Θ ∈ T, ∃ t, Θ.IsWeightedHomogeneous l t)
    {N : MvPolynomial (Fin ν) ℝ} (hN : N.IsWeightedHomogeneous l s) :
    (∀ Ψ : MvPolynomial (Fin ν) ℝ, Ψ.IsWeightedHomogeneous l s →
      Ψ ∈ Ideal.span (T : Set (MvPolynomial (Fin ν) ℝ)) → fischerInner N Ψ = 0) ↔
      ∀ Θ ∈ T, fischerOperator ν Θ N = 0 := by
  constructor
  · intro h Θ hΘ
    obtain ⟨t, ht⟩ := hT Θ hΘ
    have hQ := ht.fischerOperator hN
    have hΨ : (Θ * fischerOperator ν Θ N).IsWeightedHomogeneous l s := by
      simpa only [add_sub_cancel] using ht.mul hQ
    have h0 := h _ hΨ (Ideal.mul_mem_right _ _ (Ideal.subset_span hΘ))
    rw [fischerInner_comm, fischerInner_mul_left_eq_fischerOperator] at h0
    exact (fischerInner_self_eq_zero_iff _).mp h0
  · intro h Ψ _ hΨ
    have key : ∀ c, fischerInner (c * Ψ) N = 0 := by
      refine Submodule.span_induction (p := fun Ψ _ => ∀ c, fischerInner (c * Ψ) N = 0)
        ?_ ?_ ?_ ?_ hΨ
      · intro Θ hΘ c
        rw [mul_comm, fischerInner_mul_left_eq_fischerOperator, h Θ hΘ, fischerInner_zero_right]
      · intro c
        rw [mul_zero, fischerInner_zero_left]
      · intro x y _ _ hx hy c
        rw [mul_add, fischerInner_add_left, hx, hy, add_zero]
      · intro a x _ hx c
        rw [smul_eq_mul, ← mul_assoc]
        exact hx _
    rw [fischerInner_comm, ← one_mul Ψ]
    exact key 1

variable {l : Fin ν → ℝ} {s : ℝ} {S : Finset (Fin ν →₀ ℕ)}

/-- **`(N) = (N')`: the isobaric solutions of (81) are given by (80)** [Fis18, §11 II, (80)–(81),
pp. 65–66]: let `S` be the exponents of weight `s`, so that `(G*)` is the Schar of the isobaric
functions of weight `s`, and let `Θ₁, …, Θ_k` be isobaric with `Ψ(f(x)) = 0 ↔ Ψ ≡ 0 mod Θ₁, …,
Θ_k` for the isobaric `Ψ` of weight `s`. Then `N` lies in `(N)` exactly when `N` is isobaric of
weight `s` with `Θᵢ(∂) N = 0` for every `i`. -/
theorem mem_twoRowXiSchar_fischerRelationKernel_iff_isobaric
    (hS : ∀ α, α ∈ S ↔ Finsupp.weight l α = s) (f : Fin ν → MvPolynomial (Fin n) ℝ)
    {T : Finset (MvPolynomial (Fin ν) ℝ)} (hT : ∀ Θ ∈ T, ∃ t, Θ.IsWeightedHomogeneous l t)
    (hgen : ∀ Ψ : MvPolynomial (Fin ν) ℝ, Ψ.IsWeightedHomogeneous l s →
      (aeval f Ψ = 0 ↔ Ψ ∈ Ideal.span (T : Set (MvPolynomial (Fin ν) ℝ))))
    (N : MvPolynomial (Fin ν) ℝ) :
    N ∈ twoRowXiSchar (fischerRelationKernel S f) ↔
      N.IsWeightedHomogeneous l s ∧ ∀ Θ ∈ T, fischerOperator ν Θ N = 0 := by
  rw [mem_twoRowXiSchar_fischerRelationKernel_iff, support_subset_iff_isWeightedHomogeneous hS]
  constructor
  · rintro ⟨hN, h⟩
    exact ⟨hN, (forall_fischerInner_eq_zero_iff_fischerOperator hT hN).mp fun Ψ hΨ hspan =>
      h Ψ ((support_subset_iff_isWeightedHomogeneous hS Ψ).mpr hΨ) ((hgen Ψ hΨ).mpr hspan)⟩
  · rintro ⟨hN, h⟩
    refine ⟨hN, fun Ψ hΨ hf => ?_⟩
    have hΨ' := (support_subset_iff_isWeightedHomogeneous hS Ψ).mp hΨ
    exact (forall_fischerInner_eq_zero_iff_fischerOperator hT hN).mpr h Ψ hΨ'
      ((hgen Ψ hΨ').mp hf)

/-- **The isobaric solutions of (81) of weight `s` are given by (80)** [Fis18, §11 II,
(80)–(81), pp. 65–66]: under the hypotheses of
`mem_twoRowXiSchar_fischerRelationKernel_iff_isobaric`, an isobaric `N` of weight `s` with
`Θᵢ(∂) N = 0` for every `i` is exactly a function
`N(ξ) = ∑_{l(α) = s} [f^α(∂) F]₀ ξ^α / α!` for some `F(x)`. -/
theorem exists_fischerRelationA_eq_iff (hS : ∀ α, α ∈ S ↔ Finsupp.weight l α = s)
    (f : Fin ν → MvPolynomial (Fin n) ℝ)
    {T : Finset (MvPolynomial (Fin ν) ℝ)} (hT : ∀ Θ ∈ T, ∃ t, Θ.IsWeightedHomogeneous l t)
    (hgen : ∀ Ψ : MvPolynomial (Fin ν) ℝ, Ψ.IsWeightedHomogeneous l s →
      (aeval f Ψ = 0 ↔ Ψ ∈ Ideal.span (T : Set (MvPolynomial (Fin ν) ℝ))))
    (N : MvPolynomial (Fin ν) ℝ) :
    (∃ F, fischerRelationA S f F = N) ↔
      N.IsWeightedHomogeneous l s ∧ ∀ Θ ∈ T, fischerOperator ν Θ N = 0 := by
  rw [← mem_twoRowXiSchar_fischerRelationKernel_iff_isobaric hS f hT hgen, ← SetLike.mem_coe,
    ← range_fischerRelationA, Set.mem_range]

/-- **(79) in the form `G = N' + Ψ'`** [Fis18, §11 II, p. 66]: under the hypotheses of
`mem_twoRowXiSchar_fischerRelationKernel_iff_isobaric`, every isobaric `G(ξ)` of weight `s` is in
one and only one way `N' + Ψ'` with `N'` isobaric of weight `s`, `Θᵢ(∂) N' = 0` for every `i`,
and `Ψ' ≡ 0 mod Θ₁, …, Θ_k`. With `(N) = (N')` and `(Ψ) = (Ψ')` this is each of Fischer's four
forms `G = N + Ψ = N' + Ψ' = N' + Ψ = N + Ψ'`; the first is
`existsUnique_decomposition_fischerRelationB`. -/
theorem existsUnique_isobaric_decomposition (hS : ∀ α, α ∈ S ↔ Finsupp.weight l α = s)
    (f : Fin ν → MvPolynomial (Fin n) ℝ)
    {T : Finset (MvPolynomial (Fin ν) ℝ)} (hT : ∀ Θ ∈ T, ∃ t, Θ.IsWeightedHomogeneous l t)
    (hgen : ∀ Ψ : MvPolynomial (Fin ν) ℝ, Ψ.IsWeightedHomogeneous l s →
      (aeval f Ψ = 0 ↔ Ψ ∈ Ideal.span (T : Set (MvPolynomial (Fin ν) ℝ))))
    {G : MvPolynomial (Fin ν) ℝ} (hG : G.IsWeightedHomogeneous l s) :
    ∃! N : MvPolynomial (Fin ν) ℝ, (N.IsWeightedHomogeneous l s ∧
      ∀ Θ ∈ T, fischerOperator ν Θ N = 0) ∧
        G - N ∈ Ideal.span (T : Set (MvPolynomial (Fin ν) ℝ)) := by
  have hmem := mem_twoRowXiSchar_fischerRelationKernel_iff_isobaric hS f hT hgen
  have key : ∀ N, N ∈ twoRowXiSchar (fischerRelationKernel S f) →
      (fischerRelationB S f (G - N) = 0 ↔
        G - N ∈ Ideal.span (T : Set (MvPolynomial (Fin ν) ℝ))) := by
    intro N hN
    have hGN := hG.sub ((hmem N).mp hN).1
    rw [fischerRelationB_of_support_subset f
      ((support_subset_iff_isWeightedHomogeneous hS _).mpr hGN), hgen _ hGN]
  obtain ⟨N, ⟨hN, hB⟩, huniq⟩ := existsUnique_decomposition_fischerRelationB S f G
  exact ⟨N, ⟨(hmem N).mp hN, (key N hN).mp hB⟩, fun N' ⟨hN', hspan⟩ =>
    huniq N' ⟨(hmem N').mpr hN', (key N' ((hmem N').mpr hN')).mpr hspan⟩⟩

/-- **Fischer's theorem on the isobaric solutions of (81)** [Fis18, §11 II, pp. 65–66]: there are
finitely many `Θ₁, …, Θ_k` of `(Θ)` (Hilbert's basis theorem) such that, for every weight `s` and
`S` the exponents of weight `s`, the isobaric solutions `N` of weight `s` of
`Θ₁(∂) N = ⋯ = Θ_k(∂) N = 0` (81) are exactly the functions
`N(ξ) = ∑_{l(α) = s} [f^α(∂) F]₀ ξ^α / α!` (80). -/
theorem exists_finset_isobaricRelations_solutions (l : Fin ν → ℝ)
    (f : Fin ν → MvPolynomial (Fin n) ℝ) :
    ∃ T : Finset (MvPolynomial (Fin ν) ℝ), (T : Set (MvPolynomial (Fin ν) ℝ)) ⊆
      isobaricRelations l f ∧ ∀ (s : ℝ) (S : Finset (Fin ν →₀ ℕ)),
        (∀ α, α ∈ S ↔ Finsupp.weight l α = s) → ∀ N : MvPolynomial (Fin ν) ℝ,
          ((∃ F, fischerRelationA S f F = N) ↔
            N.IsWeightedHomogeneous l s ∧ ∀ Θ ∈ T, fischerOperator ν Θ N = 0) := by
  obtain ⟨T, hT, hgen⟩ := exists_finset_isobaricRelations l f
  exact ⟨T, hT, fun s S hS N => exists_fischerRelationA_eq_iff hS f (fun Θ hΘ => (hT hΘ).1)
    (fun Ψ hΨ => hgen Ψ ⟨s, hΨ⟩) N⟩

end Isobaric

/-! ### §11 II: isobaric given functions -/

section IsobaricGiven

variable {l : Fin ν → ℝ} {s : ℝ} {S : Finset (Fin ν →₀ ℕ)} {h : Fin n → ℝ}

/-- For `fⱼ` isobaric of weight `lⱼ`, `f^α` is isobaric of weight `l(α) = ∑ lⱼ αⱼ`. -/
theorem isWeightedHomogeneous_aeval_monomial {f : Fin ν → MvPolynomial (Fin n) ℝ}
    (hf : ∀ j, (f j).IsWeightedHomogeneous h (l j)) (α : Fin ν →₀ ℕ) :
    (aeval f (monomial α (1 : ℝ))).IsWeightedHomogeneous h (Finsupp.weight l α) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.weight_apply]
  exact IsWeightedHomogeneous.prod _ _ _ fun j _ => (hf j).pow (α j)

/-- The given power products `f^α`, `α ∈ S`, are isobaric of weight `s`. -/
theorem isWeightedHomogeneous_aeval_monomial_of_mem (hS : ∀ α, α ∈ S ↔ Finsupp.weight l α = s)
    {f : Fin ν → MvPolynomial (Fin n) ℝ} (hf : ∀ j, (f j).IsWeightedHomogeneous h (l j))
    {α : Fin ν →₀ ℕ} (hα : α ∈ S) :
    (aeval f (monomial α (1 : ℝ))).IsWeightedHomogeneous h s := by
  simpa only [(hS α).mp hα] using isWeightedHomogeneous_aeval_monomial hf α

/-- **`(M)` is isobaric** [Fis18, §11 II, p. 66]: if each `fⱼ(x)` is isobaric of weight `lⱼ` for
the weights `h₁, …, hₙ` of `x`, and `S` is the set of exponents of weight `s`, then every
function of `(M)` is isobaric of weight `s`. -/
theorem isWeightedHomogeneous_of_mem_twoRowXSchar_fischerRelationKernel
    (hS : ∀ α, α ∈ S ↔ Finsupp.weight l α = s) {f : Fin ν → MvPolynomial (Fin n) ℝ}
    (hf : ∀ j, (f j).IsWeightedHomogeneous h (l j)) {M : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ twoRowXSchar (fischerRelationKernel S f)) : M.IsWeightedHomogeneous h s := by
  obtain ⟨G, hG, rfl⟩ := (mem_twoRowXSchar_fischerRelationKernel_iff S f M).mp hM
  rw [← eq_sum_monomial_coeff_of_support_subset hG, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun α hα => ?_
  rw [show monomial α (G.coeff α) = C (G.coeff α) * monomial α (1 : ℝ) by
    rw [C_mul_monomial, mul_one], map_mul, aeval_C, algebraMap_eq]
  exact (isWeightedHomogeneous_aeval_monomial_of_mem hS hf hα).C_mul _

/-- For `P` isobaric of weight `s`, `⟨P, F⟩` sees only the part of `F` of weight `s`. -/
theorem fischerInner_weightedHomogeneousComponent {P : MvPolynomial (Fin n) ℝ}
    (hP : P.IsWeightedHomogeneous h s) (F : MvPolynomial (Fin n) ℝ) :
    fischerInner P (weightedHomogeneousComponent h s F) = fischerInner P F := by
  classical
  unfold fischerInner
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [coeff_weightedHomogeneousComponent, ite_eq_left (hP (mem_support_iff.mp hα))]

/-- For isobaric `fⱼ`, `A` sees only the part of `F` of weight `s`. -/
theorem fischerRelationA_weightedHomogeneousComponent
    (hS : ∀ α, α ∈ S ↔ Finsupp.weight l α = s) {f : Fin ν → MvPolynomial (Fin n) ℝ}
    (hf : ∀ j, (f j).IsWeightedHomogeneous h (l j)) (F : MvPolynomial (Fin n) ℝ) :
    fischerRelationA S f (weightedHomogeneousComponent h s F) = fischerRelationA S f F := by
  unfold fischerRelationA
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [coeff_zero_fischerOperator, coeff_zero_fischerOperator,
    fischerInner_weightedHomogeneousComponent
      (isWeightedHomogeneous_aeval_monomial_of_mem hS hf hα)]

/-- **`(F)` may be taken isobaric** [Fis18, §11 II, p. 66]: for `fⱼ` isobaric of weight `lⱼ` and
`S` the exponents of weight `s`, the functions of `(N)` are the `A F` with `F(x)` isobaric of
weight `s`. -/
theorem mem_twoRowXiSchar_iff_exists_isWeightedHomogeneous
    (hS : ∀ α, α ∈ S ↔ Finsupp.weight l α = s) {f : Fin ν → MvPolynomial (Fin n) ℝ}
    (hf : ∀ j, (f j).IsWeightedHomogeneous h (l j)) (N : MvPolynomial (Fin ν) ℝ) :
    N ∈ twoRowXiSchar (fischerRelationKernel S f) ↔
      ∃ F : MvPolynomial (Fin n) ℝ, F.IsWeightedHomogeneous h s ∧ fischerRelationA S f F = N := by
  rw [← SetLike.mem_coe, ← range_fischerRelationA]
  constructor
  · rintro ⟨F, rfl⟩
    exact ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ _,
      fischerRelationA_weightedHomogeneousComponent hS hf F⟩
  · exact fun ⟨F, _, hF⟩ => ⟨F, hF⟩

/-- **The signs `[ ]₀` may be dropped** [Fis18, §11 II, p. 66]: for positive weights `hᵢ`, `fⱼ`
isobaric of weight `lⱼ`, `α` of weight `s` and `F(x)` isobaric of weight `s`, `f^α(∂) F` is the
constant `[f^α(∂) F]₀`. -/
theorem fischerOperator_aeval_monomial_eq_C (hh : ∀ i, 0 < h i)
    (hS : ∀ α, α ∈ S ↔ Finsupp.weight l α = s) {f : Fin ν → MvPolynomial (Fin n) ℝ}
    (hf : ∀ j, (f j).IsWeightedHomogeneous h (l j)) {α : Fin ν →₀ ℕ} (hα : α ∈ S)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous h s) :
    fischerOperator n (aeval f (monomial α (1 : ℝ))) F =
      C ((fischerOperator n (aeval f (monomial α (1 : ℝ))) F).coeff 0) :=
  fischerOperator_eq_C_of_weight_eq hh (isWeightedHomogeneous_aeval_monomial_of_mem hS hf hα) hF

end IsobaricGiven

end CliffordAnalysis
