/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.CK.GeneratingFunction
public import CliffordAnalysis.CK.FueterRightBasis
public import CliffordAnalysis.Scalar.FischerInner
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Plane-wave spanning of the CK-monogenic polynomials

Sommen [Som88] decomposes monogenic functions in `ℝ^{m+1}` into *plane waves*, functions of
`⟨x⃗, t⃗⟩` and `x₀` alone.  The integer plane-wave powers are
`pᵏ(t⃗, x) = (⟨x⃗, t⃗⟩ - x₀ t⃗)ᵏ`, left and right monogenic [Som88, §1, p. 105], and
Proposition 4 [Som88, §2, p. 110] writes each axial monogenic of degree `l`, whose family
spans the inner spherical monogenics, as the superposition
`∫_{S^{m-1}} (⟨x⃗, t⃗⟩ - x₀ t⃗)^l P_k(t⃗) dS_t` (for `l = k + 2s`; with `t⃗ P_k(t⃗)` for
`l = k + 2s + 1`), the Clifford coefficient on the right of the plane wave.  The introduction
[Som88, p. 101] states the general principle — left monogenic functions decompose into plane-wave
monogenics — after Sommen's earlier paper.

The plane-wave power is this library's directional Fueter power: `ckDirectionalFueterVariable t`
is `z_t = ⟨t, x⟩ - x₀ e_t` with `e_t = ∑ tᵢ eᵢ`, and `z_tᵈ` is CK-monogenic and equals
`CK(⟨t,x⟩ᵈ)` (`ckDirac_ckDirectionalFueterVariable_pow`,
`ckDirectionalFueterVariable_pow_eq_ckExtension`).  This file proves the finite, algebraic form of
the decomposition: the `z_tᵈ` **span** the homogeneous CK-monogenic polynomials of degree `d`
over the Clifford numbers acting on the right.

## Main results

* `span_sum_smul_X_pow_eq_homogeneousSubmodule` — over `ℝ`, the homogeneous polynomials of degree
  `d` in `n` variables are the real span of the powers `⟨t,x⟩ᵈ`, `t ∈ ℝⁿ`;
  `exists_finset_span_sum_smul_X_pow_eq_homogeneousSubmodule` — finitely many `t` suffice.
* `fischerInner_sum_smul_X_pow` — `⟨p, ⟨t,x⟩ᵈ⟩ = d! p(t)` for the Fischer inner product and `p`
  homogeneous of degree `d`; `eq_zero_of_forall_fischerInner_sum_smul_X_pow_eq_zero` — Fischer
  duality: a `p` orthogonal to every `⟨t,x⟩ᵈ` is zero.
* `homogeneousCliffordRightSubmodule_eq_span_sum_smul_X_pow` — the Clifford-valued version on the
  boundary, over the right Clifford action.
* `homogeneousCKMonogenicRightSubmodule_eq_span_ckDirectionalFueterVariable_pow` — **plane-wave
  spanning** [Som88]: the degree-`d` CK-monogenic polynomials are exactly the right Clifford
  combinations `∑ z_tᵈ aₜ`; `exists_finset_homogeneousCKMonogenicRightSubmodule_eq_span` — finitely
  many directions suffice; `ckExtension_ofMvPolynomial_mem_span_ckDirectionalFueterVariable_pow`
  — the CK extension of real boundary data is a real combination.
* The `_of_le` forms take any set of directions whose scalar powers span.

## The argument

The spanning of homogeneous polynomials by powers of linear forms is not in the pinned mathlib.
It is proved by duality in the full polynomial space, without a Fischer orthogonal complement: a
linear functional `f` vanishing on every `⟨t,x⟩ᵈ` makes
`f(⟨t,x⟩ᵈ) = ∑_{|k|=d} (d!/k!) f(xᵏ) tᵏ` a polynomial in `t` vanishing on `ℝⁿ`, hence zero
(`MvPolynomial.funext`), so `f(xᵏ) = 0` for every monomial of degree `d`
(`dual_monomial_eq_zero_of_forall_sum_smul_X_pow`); a vector outside a subspace is separated from
it by such an `f` (`Submodule.exists_dual_map_eq_bot_of_notMem`).  The Fischer identity is the
same computation paired with the Fischer weight `k!`, since `k! · d!/k! = d!`.  On the CK side the
Fueter monomials `CK(xᵅ)` are a right basis (`homogeneousCKMonogenicRightBasis`), and each is the
CK extension of a real combination of `⟨t,x⟩ᵈ`, hence a real combination of the `z_tᵈ`; a real
scalar acts as right multiplication by a real Clifford number
(`ck_real_smul_eq_op_algebraMap_smul`), so real spans lie in right Clifford spans.

## Scope

The source's decompositions are integrals over `S^{m-1}` of plane waves of every complex degree,
with explicit Funk–Hecke constants, and extend to the Cauchy-type integrals, the fundamental
solution and hyperfunction boundary values; none of that is formalized.  Here the superposition is
a finite sum and the degree is a natural number.  [Som88] works with complex `C_m`; the library's
coefficients are the real `Cl_{0,n}`, with the same `eⱼ² = -1` and operator `∂₀ + D`.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

/-! ### Powers of linear forms span the homogeneous polynomials -/

/-- Evaluating the monomial `x^k` of an exponent function `k` at `t` gives `t^k`. -/
theorem eval_monomial_equivFunOnFinite {n : ℕ} (t : Fin n → ℝ) (k : Fin n → ℕ) (c : ℝ) :
    eval t (monomial (Finsupp.equivFunOnFinite.symm k) c) = c * ∏ i, t i ^ k i := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp

/-- The coefficient of `x^k` in `⟨t,x⟩^d` is the multinomial coefficient times `t^k`. -/
theorem coeff_sum_smul_X_pow {n : ℕ} (t : Fin n → ℝ) (d : ℕ) {k : Fin n → ℕ}
    (hk : k ∈ Finset.piAntidiag Finset.univ d) :
    ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d).coeff (Finsupp.equivFunOnFinite.symm k) =
      (Nat.multinomial Finset.univ k : ℝ) * ∏ i, t i ^ k i := by
  classical
  rw [sum_smul_X_pow_eq_sum_monomial, coeff_sum]
  simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
    (Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).symm.injective.eq_iff]
  simp only [Finset.sum_ite_eq', hk, ↓reduceIte]

/-- A linear functional vanishing on every `⟨t,x⟩^d` vanishes on every monomial of degree `d`:
`f(⟨t,x⟩^d) = ∑_{|k|=d} (d!/k!) f(x^k) t^k` is a polynomial in `t` vanishing on `ℝⁿ`, hence zero,
and its coefficients are the `f(x^k)` up to nonzero multinomial factors. -/
theorem dual_monomial_eq_zero_of_forall_sum_smul_X_pow {n d : ℕ}
    (f : Module.Dual ℝ (MvPolynomial (Fin n) ℝ))
    (hf : ∀ t : Fin n → ℝ, f ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) = 0)
    {k : Fin n → ℕ} (hk : k ∈ Finset.piAntidiag Finset.univ d) :
    f (monomial (Finsupp.equivFunOnFinite.symm k) 1) = 0 := by
  classical
  set P : MvPolynomial (Fin n) ℝ := ∑ j ∈ Finset.piAntidiag Finset.univ d,
      monomial (Finsupp.equivFunOnFinite.symm j)
        ((Nat.multinomial Finset.univ j : ℝ) * f (monomial (Finsupp.equivFunOnFinite.symm j) 1))
    with hP
  have hzero : P = 0 := by
    refine MvPolynomial.funext fun t => ?_
    rw [map_zero, ← hf t, sum_smul_X_pow_eq_sum_monomial, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval_monomial_equivFunOnFinite, map_smul, smul_eq_mul]
    ring
  have hcoeff :=
    congrArg (fun q : MvPolynomial (Fin n) ℝ => q.coeff (Finsupp.equivFunOnFinite.symm k)) hzero
  have hzero0 : (0 : MvPolynomial (Fin n) ℝ).coeff (Finsupp.equivFunOnFinite.symm k) = 0 := by
    simp
  simp only [hP, coeff_sum, coeff_monomial, hzero0,
    (Finsupp.equivFunOnFinite (α := Fin n) (M := ℕ)).symm.injective.eq_iff,
    Finset.sum_ite_eq', hk, ↓reduceIte] at hcoeff
  have hmult : (Nat.multinomial Finset.univ k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.multinomial_pos Finset.univ k).ne'
  exact (mul_eq_zero.mp hcoeff).resolve_left hmult

/-- **Every monomial of degree `d` is a real combination of `d`-th powers of linear forms.** -/
theorem monomial_mem_span_sum_smul_X_pow {n d : ℕ} {α : Fin n →₀ ℕ} (hα : α.degree = d) :
    monomial α (1 : ℝ) ∈ Submodule.span ℝ
      (Set.range fun t : Fin n → ℝ => (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) := by
  classical
  by_contra hmem
  obtain ⟨f, hfx, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
  have hf : ∀ t : Fin n → ℝ, f ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) = 0 := by
    intro t
    have h : f ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) ∈
        (Submodule.span ℝ (Set.range fun t : Fin n → ℝ =>
          (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d)).map f :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨t, rfl⟩)
    rwa [hW, Submodule.mem_bot] at h
  have hk : (⇑α : Fin n → ℕ) ∈ Finset.piAntidiag Finset.univ d := by
    rw [Finset.mem_piAntidiag, ← Finsupp.degree_eq_sum, hα]
    exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
  apply hfx
  have h := dual_monomial_eq_zero_of_forall_sum_smul_X_pow f hf hk
  rwa [Finsupp.equivFunOnFinite_symm_coe] at h

/-- `⟨t,x⟩^d` is homogeneous of degree `d`. -/
theorem isHomogeneous_sum_smul_X_pow {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d).IsHomogeneous d := by
  have h1 : (∑ i, t i • X i : MvPolynomial (Fin n) ℝ).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ => by
      rw [smul_eq_C_mul]
      exact isHomogeneous_C_mul_X (t i) i
  simpa using h1.pow d

/-- A homogeneous polynomial of degree `d` lies in any real span containing the monomials of
degree `d`: it is the sum of its terms. -/
theorem mem_span_of_isHomogeneous_of_monomial_mem {n d : ℕ}
    {W : Submodule ℝ (MvPolynomial (Fin n) ℝ)}
    (hW : ∀ α : Fin n →₀ ℕ, α.degree = d → monomial α (1 : ℝ) ∈ W)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) : p ∈ W := by
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  have hdeg : α.degree = d := by
    rw [Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hα).symm
  rw [show monomial α (p.coeff α) = p.coeff α • monomial α (1 : ℝ) by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  exact W.smul_mem _ (hW α hdeg)

/-- **Powers of linear forms span the homogeneous polynomials**: over `ℝ`, the real homogeneous
polynomials of degree `d` in `n` variables are exactly the real linear combinations of the
`⟨t,x⟩^d`, `t ∈ ℝⁿ`. -/
theorem span_sum_smul_X_pow_eq_homogeneousSubmodule (n d : ℕ) :
    Submodule.span ℝ
        (Set.range fun t : Fin n → ℝ => (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) =
      homogeneousSubmodule (Fin n) ℝ d := by
  refine le_antisymm (Submodule.span_le.mpr ?_) fun p hp =>
    mem_span_of_isHomogeneous_of_monomial_mem (fun α hα => monomial_mem_span_sum_smul_X_pow hα) hp
  rintro _ ⟨t, rfl⟩
  exact isHomogeneous_sum_smul_X_pow t d

/-- **Finitely many directions suffice**: a finite set `T ⊆ ℝⁿ` whose powers `⟨t,x⟩^d`,
`t ∈ T`, already span the homogeneous polynomials of degree `d`.  Each of the finitely many
monomials of degree `d` is a finite combination. -/
theorem exists_finset_span_sum_smul_X_pow_eq_homogeneousSubmodule (n d : ℕ) :
    ∃ T : Finset (Fin n → ℝ),
      Submodule.span ℝ
          ((fun t : Fin n → ℝ => (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) '' ↑T) =
        homogeneousSubmodule (Fin n) ℝ d := by
  classical
  have hc : ∀ α : Fin n →₀ ℕ, ∃ c : (Fin n → ℝ) →₀ ℝ, α.degree = d →
      (c.sum fun t a => a • (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) =
        monomial α 1 := by
    intro α
    by_cases hα : α.degree = d
    · obtain ⟨c, hc⟩ :=
        Finsupp.mem_span_range_iff_exists_finsupp.mp (monomial_mem_span_sum_smul_X_pow hα)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose c hc using hc
  refine ⟨(Finset.piAntidiag Finset.univ d).biUnion
    fun k => (c (Finsupp.equivFunOnFinite.symm k)).support, le_antisymm
      (Submodule.span_le.mpr ?_) fun p hp => mem_span_of_isHomogeneous_of_monomial_mem ?_ hp⟩
  · rintro _ ⟨t, -, rfl⟩
    exact isHomogeneous_sum_smul_X_pow t d
  · intro α hα
    have hk : (⇑α : Fin n → ℕ) ∈ Finset.piAntidiag Finset.univ d := by
      rw [Finset.mem_piAntidiag, ← Finsupp.degree_eq_sum, hα]
      exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
    rw [← hc α hα, Finsupp.sum]
    refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨t, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨⇑α, hk, ?_⟩), rfl⟩
    rwa [Finsupp.equivFunOnFinite_symm_coe]

/-! ### The Fischer form reproduces point evaluation -/

/-- **`⟨t,x⟩^d` reproduces evaluation at `t`** for the Fischer inner product:
`⟨p, ⟨t,x⟩^d⟩ = d! p(t)` for `p` homogeneous of degree `d`, because the Fischer weight `k!` and
the multinomial coefficient `d!/k!` of `⟨t,x⟩^d` multiply to `d!`. -/
theorem fischerInner_sum_smul_X_pow {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (t : Fin n → ℝ) :
    fischerInner p ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) =
      (Nat.factorial d : ℝ) * eval t p := by
  classical
  rw [fischerInner, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hsum : ∑ i, α i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hp.degree_eq_sum_deg_support hα).symm
  have hk : (⇑α : Fin n → ℕ) ∈ Finset.piAntidiag Finset.univ d := by
    rw [Finset.mem_piAntidiag, hsum]
    exact ⟨rfl, fun i _ => Finset.mem_univ i⟩
  have hcoeff := coeff_sum_smul_X_pow t d hk
  rw [Finsupp.equivFunOnFinite_symm_coe] at hcoeff
  have hspec := Nat.multinomial_spec Finset.univ (⇑α : Fin n → ℕ)
  rw [hsum] at hspec
  have hprod : ∏ i ∈ α.support, t i ^ α i = ∏ i, t i ^ α i :=
    Finset.prod_subset (Finset.subset_univ _) fun i _ hi => by
      rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
  rw [hcoeff, fischerWeight_eq_prod (s := Finset.univ) (Finset.subset_univ _), hprod,
    ← hspec]
  push_cast
  ring

/-- **Fischer duality**: a homogeneous polynomial of degree `d` Fischer-orthogonal to every
`⟨t,x⟩^d` is zero, since it vanishes at every `t`. -/
theorem eq_zero_of_forall_fischerInner_sum_smul_X_pow_eq_zero {n d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (h : ∀ t : Fin n → ℝ, fischerInner p ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) = 0) :
    p = 0 := by
  refine MvPolynomial.funext fun t => ?_
  have ht := h t
  rw [fischerInner_sum_smul_X_pow hp t] at ht
  rw [map_zero]
  exact (mul_eq_zero.mp ht).resolve_left (by positivity)

/-! ### Real scalars act through the right Clifford action -/

/-- A real scalar acts on Clifford polynomials as right multiplication by the real Clifford
number it defines. -/
theorem real_smul_eq_op_algebraMap_smul {n : ℕ} (r : ℝ) (f : CliffordPolynomial n) :
    r • f = MulOpposite.op (algebraMap ℝ (EuclideanCliffordAlgebra n) r) • f := by
  show r • f = polynomialRightMul (algebraMap ℝ (EuclideanCliffordAlgebra n) r) f
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      show r • CliffordPolynomial.tmul b p =
        CliffordPolynomial.tmul (b * algebraMap ℝ (EuclideanCliffordAlgebra n) r) p
      rw [← Algebra.commutes, ← Algebra.smul_def, CliffordPolynomial.tmul,
        CliffordPolynomial.tmul, TensorProduct.smul_tmul']
  | add f g hf hg => rw [smul_add, hf, hg, map_add]

/-- A real scalar acts on CK polynomials as right multiplication by the real Clifford number it
defines. -/
theorem ck_real_smul_eq_op_algebraMap_smul {n : ℕ} (r : ℝ) (f : CKPolynomial n) :
    r • f = MulOpposite.op (algebraMap ℝ (EuclideanCliffordAlgebra n) r) • f := by
  show r • f = ckRightMul (algebraMap ℝ (EuclideanCliffordAlgebra n) r) f
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      show r • CKPolynomial.tmul b p =
        CKPolynomial.tmul (b * algebraMap ℝ (EuclideanCliffordAlgebra n) r) p
      rw [← Algebra.commutes, ← Algebra.smul_def, CKPolynomial.tmul, CKPolynomial.tmul,
        TensorProduct.smul_tmul']
  | add f g hf hg => rw [smul_add, hf, hg, map_add]

/-! ### Plane-wave spanning on the boundary and of the CK-monogenics -/

/-- The image of a real span under a real-linear map lies in the right Clifford span of the
image, when real scalars act through the right Clifford action. -/
private theorem map_mem_span_op {n : ℕ} {M : Type*} [AddCommMonoid M] [Module ℝ M]
    [Module (EuclideanCliffordAlgebra n)ᵐᵒᵖ M]
    (hsmul : ∀ (r : ℝ) (x : M),
      r • x = MulOpposite.op (algebraMap ℝ (EuclideanCliffordAlgebra n) r) • x)
    (L : MvPolynomial (Fin n) ℝ →ₗ[ℝ] M) {s : Set (MvPolynomial (Fin n) ℝ)}
    {p : MvPolynomial (Fin n) ℝ} (hp : p ∈ Submodule.span ℝ s) :
    L p ∈ Submodule.span (EuclideanCliffordAlgebra n)ᵐᵒᵖ (L '' s) := by
  have hL : L p ∈ Submodule.span ℝ (L '' s) := by
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem hp
  have key : ∀ y ∈ Submodule.span ℝ (L '' s),
      y ∈ Submodule.span (EuclideanCliffordAlgebra n)ᵐᵒᵖ (L '' s) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [hsmul]; exact Submodule.smul_mem _ _ hy
  exact key _ hL

/-- **Boundary plane waves span the Clifford-valued homogeneous polynomials over the right
Clifford action**, for any set `S` of directions whose scalar powers `⟨t,x⟩^d` span the real
homogeneous polynomials of degree `d`. -/
theorem homogeneousCliffordRightSubmodule_eq_span_of_le {n d : ℕ} {S : Set (Fin n → ℝ)}
    (hS : homogeneousSubmodule (Fin n) ℝ d ≤ Submodule.span ℝ
      ((fun t : Fin n → ℝ => (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) '' S)) :
    homogeneousCliffordRightSubmodule n d =
      Submodule.span (EuclideanCliffordAlgebra n)ᵐᵒᵖ
        ((fun t : Fin n → ℝ =>
          CliffordPolynomial.ofMvPolynomial ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d)) ''
            S) := by
  refine le_antisymm (fun f hf => ?_) (Submodule.span_le.mpr ?_)
  · have hval := congrArg Subtype.val ((homogeneousCliffordRightBasis n d).sum_repr ⟨f, hf⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    simp only [Submodule.coe_smul, homogeneousCliffordRightBasis_apply] at hval
    rw [← hval]
    refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
    have hmem := map_mem_span_op real_smul_eq_op_algebraMap_smul (ofMvPolynomialLinearMap n)
      (hS (isHomogeneous_monomial (1 : ℝ) α.2))
    rw [Set.image_image] at hmem
    exact hmem
  · rintro _ ⟨t, -, rfl⟩
    exact CliffordPolynomial.tmul_mem_homogeneous 1 (isHomogeneous_sum_smul_X_pow t d)

/-- **Powers of linear forms span the Clifford-valued homogeneous polynomials**: the degree-`d`
Clifford-valued polynomials are the combinations `∑ ⟨t,x⟩^d aₜ` with Clifford coefficients on
the right. -/
theorem homogeneousCliffordRightSubmodule_eq_span_sum_smul_X_pow (n d : ℕ) :
    homogeneousCliffordRightSubmodule n d =
      Submodule.span (EuclideanCliffordAlgebra n)ᵐᵒᵖ
        (Set.range fun t : Fin n → ℝ =>
          CliffordPolynomial.ofMvPolynomial ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d)) := by
  rw [← Set.image_univ]
  refine homogeneousCliffordRightSubmodule_eq_span_of_le ?_
  rw [Set.image_univ, span_sum_smul_X_pow_eq_homogeneousSubmodule]

/-- The CK extension of the scalar embedding carries `⟨t,x⟩^d` to the directional Fueter power
`z_tᵈ`. -/
theorem ckExtension_ofMvPolynomial_sum_smul_X_pow {n : ℕ} (t : Fin n → ℝ) (d : ℕ) :
    ckExtension (CliffordPolynomial.ofMvPolynomial
        ((∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d)) =
      ckDirectionalFueterVariable t ^ d := by
  rw [← sum_smul_coordinate_pow_eq_ofMvPolynomial, ckDirectionalFueterVariable_pow_eq_ckExtension]

/-- The CK extension of scalar boundary data, as a real-linear map. -/
private def ckScalarExtension (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] CKPolynomial n :=
  ckExtensionRealLinearMap.comp (ofMvPolynomialLinearMap n)

private theorem ckScalarExtension_image {n d : ℕ} (S : Set (Fin n → ℝ)) :
    ckScalarExtension n ''
        ((fun t : Fin n → ℝ => (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) '' S) =
      (fun t : Fin n → ℝ => ckDirectionalFueterVariable t ^ d) '' S := by
  rw [Set.image_image]
  refine Set.image_congr fun t _ => ?_
  rw [ckScalarExtension, LinearMap.comp_apply, ofMvPolynomialLinearMap_apply,
    ckExtensionRealLinearMap_apply, ckExtension_ofMvPolynomial_sum_smul_X_pow]

/-- **Scalar boundary data**: the CK extension of a real homogeneous polynomial of degree `d` is
a *real* combination of the directional Fueter powers `z_tᵈ = CK(⟨t,x⟩^d)`. -/
theorem ckExtension_ofMvPolynomial_mem_span_ckDirectionalFueterVariable_pow {n d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    ckExtension (CliffordPolynomial.ofMvPolynomial p) ∈
      Submodule.span ℝ (Set.range fun t : Fin n → ℝ => ckDirectionalFueterVariable t ^ d) := by
  have hmem : p ∈ Submodule.span ℝ ((fun t : Fin n → ℝ =>
      (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) '' Set.univ) := by
    rw [Set.image_univ, span_sum_smul_X_pow_eq_homogeneousSubmodule]
    exact hp
  have h := Submodule.mem_map_of_mem (f := ckScalarExtension n) hmem
  rw [← Submodule.span_image, ckScalarExtension_image, Set.image_univ, ckScalarExtension,
    LinearMap.comp_apply, ofMvPolynomialLinearMap_apply, ckExtensionRealLinearMap_apply] at h
  exact h

/-- **Plane-wave spanning of the CK-monogenics, for any spanning set of directions**: if the
powers `⟨t,x⟩^d`, `t ∈ S`, span the real homogeneous polynomials of degree `d`, the directional
Fueter powers `z_tᵈ`, `t ∈ S`, span the homogeneous CK-monogenic polynomials of degree `d` over
the right Clifford action. -/
theorem homogeneousCKMonogenicRightSubmodule_eq_span_of_le {n d : ℕ} {S : Set (Fin n → ℝ)}
    (hS : homogeneousSubmodule (Fin n) ℝ d ≤ Submodule.span ℝ
      ((fun t : Fin n → ℝ => (∑ i, t i • X i : MvPolynomial (Fin n) ℝ) ^ d) '' S)) :
    homogeneousCKMonogenicRightSubmodule n d =
      Submodule.span (EuclideanCliffordAlgebra n)ᵐᵒᵖ
        ((fun t : Fin n → ℝ => ckDirectionalFueterVariable t ^ d) '' S) := by
  refine le_antisymm (fun f hf => ?_) (Submodule.span_le.mpr ?_)
  · have hval := congrArg Subtype.val ((homogeneousCKMonogenicRightBasis n d).sum_repr ⟨f, hf⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at hval
    simp only [Submodule.coe_smul, homogeneousCKMonogenicRightBasis_apply] at hval
    rw [← hval]
    refine Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ _ ?_
    have hmem := map_mem_span_op ck_real_smul_eq_op_algebraMap_smul (ckScalarExtension n)
      (hS (isHomogeneous_monomial (1 : ℝ) α.2))
    rw [ckScalarExtension_image] at hmem
    have heq : ckFueterMonomial 1 α.1 = ckScalarExtension n (monomial α.1 1) := by
      rw [ckScalarExtension, LinearMap.comp_apply, ofMvPolynomialLinearMap_apply,
        ckExtensionRealLinearMap_apply]
      rfl
    rw [heq]
    exact hmem
  · rintro _ ⟨t, -, rfl⟩
    refine (mem_homogeneousCKMonogenicSubmodule _).mpr
      ⟨?_, ckDirac_ckDirectionalFueterVariable_pow t d⟩
    show ckDirectionalFueterVariable t ^ d ∈ _
    rw [← ckExtension_ofMvPolynomial_sum_smul_X_pow]
    exact ckExtension_mem_homogeneous
      (CliffordPolynomial.tmul_mem_homogeneous 1 (isHomogeneous_sum_smul_X_pow t d))

/-- **Plane-wave spanning of the CK-monogenics** [Som88]: every homogeneous CK-monogenic
polynomial of degree `d` is a finite combination `∑ z_tᵈ aₜ`, with Clifford coefficients on the
right, of the directional Fueter powers `z_tᵈ = (⟨t,x⟩ - x₀ e_t)ᵈ = CK(⟨t,x⟩ᵈ)`, `t ∈ ℝⁿ`; and
conversely every such combination is homogeneous CK-monogenic of degree `d`. -/
theorem homogeneousCKMonogenicRightSubmodule_eq_span_ckDirectionalFueterVariable_pow
    (n d : ℕ) :
    homogeneousCKMonogenicRightSubmodule n d =
      Submodule.span (EuclideanCliffordAlgebra n)ᵐᵒᵖ
        (Set.range fun t : Fin n → ℝ => ckDirectionalFueterVariable t ^ d) := by
  rw [← Set.image_univ]
  refine homogeneousCKMonogenicRightSubmodule_eq_span_of_le ?_
  rw [Set.image_univ, span_sum_smul_X_pow_eq_homogeneousSubmodule]

/-- **Finitely many plane waves suffice**: a finite set `T` of directions whose directional
Fueter powers `z_tᵈ`, `t ∈ T`, span the homogeneous CK-monogenic polynomials of degree `d` over
the right Clifford action. -/
theorem exists_finset_homogeneousCKMonogenicRightSubmodule_eq_span (n d : ℕ) :
    ∃ T : Finset (Fin n → ℝ),
      homogeneousCKMonogenicRightSubmodule n d =
        Submodule.span (EuclideanCliffordAlgebra n)ᵐᵒᵖ
          ((fun t : Fin n → ℝ => ckDirectionalFueterVariable t ^ d) '' ↑T) := by
  obtain ⟨T, hT⟩ := exists_finset_span_sum_smul_X_pow_eq_homogeneousSubmodule n d
  exact ⟨T, homogeneousCKMonogenicRightSubmodule_eq_span_of_le hT.ge⟩

end CliffordAnalysis
