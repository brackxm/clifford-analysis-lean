/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Scalar.FischerTheorem
public import CliffordAnalysis.Scalar.IsobaricFischer
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.IntegralClosure.Algebra.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Fischer's (48)–(49): the splitting is a polynomial in `R`

[Fis18, §6 II, eq. (48), p. 40]: for forms `f₁, …, f_k` and a degree `d`, with `R = ∑ᵢ fᵢ fᵢ(∂)`
(`fischerNormalOperator`), there are constants `a₁, …, a_r` such that the component in the ideal of
every `F = M + Φ`, `M ∈ (f₁, …, f_k)`, `fᵢ(∂) Φ = 0`, is `M = (a₁ R + ⋯ + a_r Rʳ) F`
(`exists_polynomial_fischerNormalOperator_eq`).

The linear algebra is general (`exists_polynomial_projection`): an endomorphism `T` of a
finite-dimensional space with `ker T² = ker T` has its projection onto the range along the kernel
as `p(T)`, `p(0) = 0`; with minimal polynomial `Xᵉ q`, `q(0) ≠ 0`, one has `T q(T) = 0` and
`p = 1 − q/q(0)`. For `R` on the degree-`d` polynomials, `ker R² = ker R` because the ideal meets
`⋂ ker fᵢ(∂)` only in `0`, the range is the ideal part (`existsUnique_fischerNormalOperator_eq_of_isHomogeneous`)
and the kernel the `Φ`.

The analogous (49) for systems follows: with `p = X q`, every system `Nᵢ = fᵢ(∂) F` satisfies
`Nᵢ = fᵢ(∂) q(R) (∑ⱼ fⱼ Nⱼ)` (`exists_polynomial_fischerOperator_eq`).

On all polynomials, the same argument on any `R`-invariant finite-dimensional space gives
`M = p(R) M` for `M` there in the ideal (`exists_polynomial_fischerNormalOperator_eq_self_of_mem`):
the Einleitung's (1) in each degree [Fis18, (1.), p. 3]
(`exists_polynomial_fischerNormalOperator_eq_self`) and Fischer's (48) as he states it, for
isobaric forms in each weight, real coefficients for his complex ones
(`exists_polynomial_fischerNormalOperator_eq_self_of_isWeightedHomogeneous`); any `p` with
`p(0) = 0` satisfying (1) gives `p(R)(M + Φ) = M`, since `R Φ = 0` [Fis18, pp. 4–5]
(`aeval_fischerNormalOperator_add_eq`).  With such `p` in a weight, `R (p/X)(R) = p(R)`
(`aeval_divX_apply_eq`) gives (49) for isobaric forms, the functions of (46) and (47), the criterion
`M ≡ 0 ⇔ M = p(R) M` and the splitting of systems by formulas [Fis18, §6 II, pp. 40–41]
(`fischerOperator_eq_sum_aeval_divX`, `eq_sum_fischerOperator_aeval_divX`,
`aeval_divX_sum_fischerOperator`, `mem_span_iff_aeval_fischerNormalOperator_eq`,
`eq_sum_fischerOperator_aeval_divX_of_system`); for one isobaric `f ≠ 0`, the bijection
`S = f(∂) f` of each weight gives one `p` for `S` and for `R = f f(∂)`, and `(p/X)(S)` solves (45)
[Fis18, §6 I, p. 37] (`exists_polynomial_isobaricFischerGram_eq`,
`isobaricFischerGram_aeval_divX`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open Polynomial

section Generic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `T² v = 0 ⇒ T v = 0` propagates to `Tᵏ v = 0 ⇒ T v = 0`, `k ≥ 1`. -/
theorem apply_eq_zero_of_pow_apply_eq_zero {T : Module.End K V} (h : ∀ v, T (T v) = 0 → T v = 0)
    {k : ℕ} (hk : 1 ≤ k) {v : V} (hv : (T ^ k) v = 0) : T v = 0 := by
  induction k generalizing v with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · simpa using hv
    · rw [pow_succ, Module.End.mul_apply] at hv
      exact h v (ih hk' hv)

/-- **The projection onto the range along the kernel is a polynomial without constant term**:
for `T` on a finite-dimensional space with `ker T² = ker T`, there is `p` with `p(0) = 0`, `p(T) = 1`
on the range of `T` and `p(T) = 0` on its kernel. With `μ = Xᵉ q`, `q(0) ≠ 0`, the minimal
polynomial, `T q(T) = 0` and `p = 1 − q/q(0)`. -/
theorem exists_polynomial_projection [FiniteDimensional K V] (T : Module.End K V)
    (h : ∀ v, T (T v) = 0 → T v = 0) :
    ∃ p : K[X], p.coeff 0 = 0 ∧ (∀ v, aeval T p (T v) = T v) ∧ (∀ v, T v = 0 → aeval T p v = 0) := by
  obtain ⟨q, hμ, hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (minpoly K T)
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral T)) 0
  rw [map_zero, sub_zero] at hμ hq
  have hq0 : q.coeff 0 ≠ 0 := fun h0 => hq (X_dvd_iff.mpr h0)
  have hTq : ∀ v, T (aeval T q v) = 0 := by
    intro v
    have h0 : aeval T (minpoly K T) = 0 := minpoly.aeval K T
    rw [hμ, map_mul, map_pow, aeval_X] at h0
    have hv := congrArg (fun S : Module.End K V => S v) h0
    simp only [Module.End.mul_apply, LinearMap.zero_apply] at hv
    rcases Nat.eq_zero_or_pos ((minpoly K T).rootMultiplicity 0) with he | he
    · rw [he, pow_zero, Module.End.one_apply] at hv
      rw [hv, map_zero]
    · exact apply_eq_zero_of_pow_apply_eq_zero h he hv
  have hcomm : T * aeval T q = aeval T q * T := by
    have := congrArg (aeval T) (mul_comm X q)
    rwa [map_mul, map_mul, aeval_X] at this
  have hcomm' : T * aeval T q.divX = aeval T q.divX * T := by
    have := congrArg (aeval T) (mul_comm X q.divX)
    rwa [map_mul, map_mul, aeval_X] at this
  refine ⟨1 - C (q.coeff 0)⁻¹ * q, by simp [hq0], fun v => ?_, fun v hv => ?_⟩
  · have hc : aeval T q (T v) = T (aeval T q v) := by
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, hcomm]
    rw [map_sub, map_one, map_mul, aeval_C, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.mul_apply, hc, hTq, map_zero, sub_zero]
  · have hqv : aeval T q v = q.coeff 0 • v := by
      conv_lhs => rw [← X_mul_divX_add q]
      rw [map_add, map_mul, aeval_X, aeval_C, LinearMap.add_apply, Module.End.mul_apply,
        Module.algebraMap_end_apply, ← Module.End.mul_apply, hcomm', Module.End.mul_apply, hv,
        map_zero, zero_add]
    rw [map_sub, map_one, map_mul, aeval_C, LinearMap.sub_apply, Module.End.one_apply,
      Module.End.mul_apply, hqv, Module.algebraMap_end_apply, smul_smul, inv_mul_cancel₀ hq0,
      one_smul, sub_self]

/-- **Polynomials in intertwined endomorphisms are intertwined**: if `A C = C B`, then
`p(A) C = C p(B)`. -/
theorem aeval_apply_of_comp_eq {W : Type*} [AddCommGroup W] [Module K W] {A : Module.End K V}
    {B : Module.End K W} {C : W →ₗ[K] V} (h : ∀ w, A (C w) = C (B w)) (p : K[X]) (w : W) :
    aeval A p (C w) = C (aeval B p w) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul]
    congr 1
    induction k generalizing w with
    | zero => rfl
    | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, h, ih]

/-- `p(T′)` is `p(T)` on a submodule where `T′` is `T`. -/
theorem coe_aeval_of_coe_apply {U : Submodule K V} {T : Module.End K V} {T' : Module.End K U}
    (h : ∀ v, (T' v : V) = T v) (p : K[X]) (v : U) : (aeval T' p v : V) = aeval T p v :=
  (aeval_apply_of_comp_eq (C := U.subtype) (fun v => (h v).symm) p v).symm

/-- A polynomial in `T` maps a `T`-invariant submodule into itself. -/
theorem aeval_mem_of_mapsTo {U : Submodule K V} {T : Module.End K V} (hT : ∀ v ∈ U, T v ∈ U)
    (p : K[X]) {v : V} (hv : v ∈ U) : aeval T p v ∈ U := by
  convert (aeval (T.restrict hT) p ⟨v, hv⟩).2 using 1
  exact (coe_aeval_of_coe_apply (fun _ => rfl) p ⟨v, hv⟩).symm

/-- A polynomial in `T` commutes with `T`. -/
theorem aeval_apply_comm (T : Module.End K V) (q : K[X]) (v : V) :
    aeval T q (T v) = T (aeval T q v) := by
  have h := congrArg (aeval T) (mul_comm X q)
  rw [map_mul, map_mul, aeval_X] at h
  rw [← Module.End.mul_apply, ← h, Module.End.mul_apply]

/-- For `p(0) = 0`, `T (p/X)(T) = p(T)`: Fischer's `R(a₁R⁰ + ⋯ + a_r R^{r−1}) = a₁R + ⋯ + a_r Rʳ`. -/
theorem aeval_divX_apply_eq {T : Module.End K V} {p : K[X]} (hp0 : p.coeff 0 = 0) (v : V) :
    T (aeval T p.divX v) = aeval T p v := by
  conv_rhs => rw [← X_mul_divX_add p, hp0, map_zero, add_zero]
  rw [map_mul, aeval_X, Module.End.mul_apply]

end Generic

section Fischer

open MvPolynomial

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- `R = ∑ᵢ fᵢ fᵢ(∂)` on the polynomials of degree `d`, for forms `fᵢ`. -/
def fischerNormalOperatorOn {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) (d : ℕ) :
    Module.End ℝ (homogeneousSubmodule (Fin n) ℝ d) :=
  (fischerNormalOperator f).restrict fun _ hh => (mem_homogeneousSubmodule _ _).mpr
    (isHomogeneous_fischerNormalOperator hf ((mem_homogeneousSubmodule _ _).mp hh))

/-- `R` on the degree-`d` polynomials has `ker R² = ker R`. -/
theorem fischerNormalOperatorOn_apply_eq_zero {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) (d : ℕ) (v : homogeneousSubmodule (Fin n) ℝ d)
    (hv : fischerNormalOperatorOn hf d (fischerNormalOperatorOn hf d v) = 0) :
    fischerNormalOperatorOn hf d v = 0 := by
  apply Subtype.ext
  rw [ZeroMemClass.coe_zero]
  exact eq_zero_of_mem_span_of_fischerNormalOperator_eq_zero (fischerNormalOperator_mem_span f v)
    (congrArg Subtype.val hv)

/-- **Fischer's (48)** [Fis18, §6 II, eq. (48), p. 40]: for forms `f₁, …, f_k` and each degree `d`
there are constants `a₁, …, a_r` such that the component in the ideal of every `F = M + Φ` of
degree `d`, `M ∈ (f₁, …, f_k)`, `fᵢ(∂) Φ = 0`, is `M = (a₁ R + ⋯ + a_r Rʳ) F`.  The paper states it
for isobaric forms, as `exists_polynomial_fischerNormalOperator_eq_self_of_isWeightedHomogeneous`
does; here the forms are homogeneous (all weights `1`). -/
theorem exists_polynomial_fischerNormalOperator_eq {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) (d : ℕ) :
    ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧
      ∀ M Φ : homogeneousSubmodule (Fin n) ℝ d, (M : MvPolynomial (Fin n) ℝ) ∈ Ideal.span (Set.range f) →
        (∀ i, fischerOperator n (f i) Φ = 0) →
        Polynomial.aeval (fischerNormalOperatorOn hf d) p (M + Φ) = M := by
  set T := fischerNormalOperatorOn hf d
  have hT : ∀ v : homogeneousSubmodule (Fin n) ℝ d, (T v : MvPolynomial (Fin n) ℝ) =
      fischerNormalOperator f v := fun v => rfl
  obtain ⟨p, hp0, hpR, hpK⟩ := exists_polynomial_projection T
    (fischerNormalOperatorOn_apply_eq_zero hf d)
  refine ⟨p, hp0, fun M Φ hM hΦ => ?_⟩
  obtain ⟨F, ⟨-, hFd, hF⟩, -⟩ := existsUnique_fischerNormalOperator_eq_of_isHomogeneous hf hM
    ((mem_homogeneousSubmodule _ _).mp M.2)
  have hMF : M = T ⟨F, (mem_homogeneousSubmodule _ _).mpr hFd⟩ := Subtype.ext (by rw [hT]; exact hF.symm)
  have hΦ0 : T Φ = 0 := Subtype.ext (by
    rw [hT, fischerNormalOperator_apply, ZeroMemClass.coe_zero]
    exact Finset.sum_eq_zero fun i _ => by rw [hΦ i, mul_zero])
  rw [map_add, hpK Φ hΦ0, add_zero, hMF, hpR]

/-- **Fischer's (49)** [Fis18, §6 II, eq. (49), p. 40]: for each degree `d` there is `q` such that
every system `Nᵢ = fᵢ(∂) F`, `F` of degree `d`, satisfies `Nᵢ = fᵢ(∂) q(R) (∑ⱼ fⱼ Nⱼ)`, that is
`Nᵢ = ∑ⱼ Πᵢⱼ Nⱼ` with `Πᵢⱼ = fᵢ(∂) q(R) fⱼ`; here `∑ⱼ fⱼ Nⱼ = R F`.  The paper states it for isobaric
forms, as `fischerOperator_eq_sum_aeval_divX` does; here the forms are homogeneous (all weights
`1`). -/
theorem exists_polynomial_fischerOperator_eq {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) (d : ℕ) :
    ∃ q : Polynomial ℝ, ∀ (F : homogeneousSubmodule (Fin n) ℝ d) (i : ι),
      fischerOperator n (f i) F = fischerOperator n (f i)
        (Polynomial.aeval (fischerNormalOperatorOn hf d) q (fischerNormalOperatorOn hf d F) :
          MvPolynomial (Fin n) ℝ) := by
  set T := fischerNormalOperatorOn hf d
  obtain ⟨p, hp0, hpR, -⟩ := exists_polynomial_projection T
    (fischerNormalOperatorOn_apply_eq_zero hf d)
  refine ⟨p.divX, fun F i => ?_⟩
  have hpX : p = Polynomial.X * p.divX := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add p]
    rw [hp0, map_zero, add_zero]
  have hcomm : T * Polynomial.aeval T p.divX = Polynomial.aeval T p.divX * T := by
    have := congrArg (Polynomial.aeval T) (mul_comm Polynomial.X p.divX)
    rwa [map_mul, map_mul, Polynomial.aeval_X] at this
  have hq : Polynomial.aeval T p.divX (T F) = Polynomial.aeval T p F := by
    conv_rhs => rw [hpX]
    rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply, ← Module.End.mul_apply, ← hcomm,
      Module.End.mul_apply]
  -- `F − p(R) F` lies in the kernel of `R`
  have hker : T (F - Polynomial.aeval T p F) = 0 := by
    have hc : T (Polynomial.aeval T p F) = Polynomial.aeval T p (T F) := by
      have := congrArg (Polynomial.aeval T) (mul_comm Polynomial.X p)
      rw [map_mul, map_mul, Polynomial.aeval_X] at this
      rw [← Module.End.mul_apply, this, Module.End.mul_apply]
    rw [map_sub, hc, hpR, sub_self]
  have hΦ : fischerOperator n (f i) (F - Polynomial.aeval T p F : homogeneousSubmodule (Fin n) ℝ d) =
      0 := by
    have h0 : fischerNormalOperator f (F - Polynomial.aeval T p F : homogeneousSubmodule (Fin n) ℝ d) =
        fischerNormalOperator f 0 := by
      rw [map_zero]; exact congrArg Subtype.val hker
    simpa using fischerOperator_eq_of_fischerNormalOperator_eq h0 i
  rw [hq]
  rw [Submodule.coe_sub, map_sub, sub_eq_zero] at hΦ
  exact hΦ

/-- `p(R)` on the polynomials of degree `d` is `p(R)` on all polynomials. -/
theorem coe_aeval_fischerNormalOperatorOn {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) (d : ℕ) (p : Polynomial ℝ)
    (v : homogeneousSubmodule (Fin n) ℝ d) :
    (Polynomial.aeval (fischerNormalOperatorOn hf d) p v : MvPolynomial (Fin n) ℝ) =
      Polynomial.aeval (fischerNormalOperator f) p (v : MvPolynomial (Fin n) ℝ) :=
  coe_aeval_of_coe_apply (fun _ => rfl) p v

/-- **Fischer's constants on an invariant finite-dimensional space** [Fis18, (1.), p. 3; §6 II,
(48), p. 40]: for a finite-dimensional `P` with `R P ⊆ P`, there is `p` with `p(0) = 0` and
`M = p(R) M` for every `M ∈ P` in the ideal `(f₁, …, f_k)`; the projection of
`exists_polynomial_projection` for `R` on `P`, where `ker R² = ker R`, and every such `M` is `R F`,
`F ∈ P` (`existsUnique_fischerNormalOperator_eq_of_mem`). -/
theorem exists_polynomial_fischerNormalOperator_eq_self_of_mem {f : ι → MvPolynomial (Fin n) ℝ}
    (P : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [FiniteDimensional ℝ P]
    (hP : ∀ x ∈ P, fischerNormalOperator f x ∈ P) :
    ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧ ∀ M ∈ P, M ∈ Ideal.span (Set.range f) →
      Polynomial.aeval (fischerNormalOperator f) p M = M := by
  set T := (fischerNormalOperator f).restrict hP
  have hT : ∀ v, (T v : MvPolynomial (Fin n) ℝ) = fischerNormalOperator f v := fun _ => rfl
  obtain ⟨p, hp0, hpR, -⟩ := exists_polynomial_projection T fun v hv => Subtype.ext
    (eq_zero_of_mem_span_of_fischerNormalOperator_eq_zero (fischerNormalOperator_mem_span f v)
      (congrArg Subtype.val hv))
  refine ⟨p, hp0, fun M hMP hMI => ?_⟩
  obtain ⟨F, ⟨-, hFP, hF⟩, -⟩ := existsUnique_fischerNormalOperator_eq_of_mem P hP hMI hMP
  have hTF : ((T ⟨F, hFP⟩ : P) : MvPolynomial (Fin n) ℝ) = M := hF
  have h := congrArg Subtype.val (hpR ⟨F, hFP⟩)
  rw [coe_aeval_of_coe_apply hT, hTF] at h
  exact h

/-- **Fischer's (1)** [Fis18, Einleitung I, (1.), p. 3; p. 4]: for forms `f₁, …, f_k` and each
degree `d` there are constants `a₁, …, a_r`, depending only on the `fᵢ` and `d`, with
`M = (a₁ R + ⋯ + a_r Rʳ) M` for every `M ≡ 0 mod f₁, …, f_k` of degree `d`, `R = ∑ᵢ fᵢ fᵢ(∂)`. -/
theorem exists_polynomial_fischerNormalOperator_eq_self {f : ι → MvPolynomial (Fin n) ℝ}
    {deg : ι → ℕ} (hf : ∀ i, (f i).IsHomogeneous (deg i)) (d : ℕ) :
    ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧ ∀ M : MvPolynomial (Fin n) ℝ, M.IsHomogeneous d →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M := by
  obtain ⟨p, hp0, hp⟩ := exists_polynomial_fischerNormalOperator_eq_self_of_mem
    (homogeneousSubmodule (Fin n) ℝ d) fun _ hx => (mem_homogeneousSubmodule _ _).mpr
      (isHomogeneous_fischerNormalOperator hf ((mem_homogeneousSubmodule _ _).mp hx))
  exact ⟨p, hp0, fun M hM => hp M ((mem_homogeneousSubmodule _ _).mpr hM)⟩

/-- **Fischer's explicit splitting** [Fis18, Einleitung II, pp. 4–5]: if `p(0) = 0` and
`p(R) M = M`, as in (1), then `p(R)(M + Φ) = M` for every `Φ` with `fᵢ(∂) Φ = 0` for all `i`, since
`R Φ = 0`. -/
theorem aeval_fischerNormalOperator_add_eq {f : ι → MvPolynomial (Fin n) ℝ} {p : Polynomial ℝ}
    (hp0 : p.coeff 0 = 0) {M Φ : MvPolynomial (Fin n) ℝ}
    (hM : Polynomial.aeval (fischerNormalOperator f) p M = M)
    (hΦ : ∀ i, fischerOperator n (f i) Φ = 0) :
    Polynomial.aeval (fischerNormalOperator f) p (M + Φ) = M := by
  have hRΦ : fischerNormalOperator f Φ = 0 := by
    rw [fischerNormalOperator_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [hΦ i, mul_zero]
  have hpΦ : Polynomial.aeval (fischerNormalOperator f) p Φ = 0 := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add p, hp0, map_zero, add_zero, mul_comm]
    rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply, hRΦ, map_zero]
  rw [map_add, hpΦ, hM, add_zero]

end Fischer

section Isobaric

/-! ### Isobaric forms [Fis18, §6 I–II, pp. 37–41] -/

open MvPolynomial

variable {n : ℕ} {w : Fin n → ℝ}

/-- **Fischer's constants for one isobaric function** [Fis18, §6 I, p. 37]: for positive weights
and `f ≠ 0` isobaric of weight `l`, with `R = f f(∂)` and `S = f(∂) f`, there is `p` with
`p(0) = 0`, `p(S) G = G` for every `G` of weight `s − l` and `p(R) M = M` for every `M` of
weight `s` with `M ≡ 0 mod f`; the projection of `exists_polynomial_projection` for the bijection
`S` of the piece of weight `s − l` (`isobaricFischerGram_bijective`), and `R f = f S`. -/
theorem exists_polynomial_isobaricFischerGram_eq (hw : ∀ i, 0 < w i) {l : ℝ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsWeightedHomogeneous w l) (hf0 : f ≠ 0) (s : ℝ) :
    ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧
      (∀ G : MvPolynomial (Fin n) ℝ, G.IsWeightedHomogeneous w (s - l) →
        Polynomial.aeval (fischerOperator n f * LinearMap.mulLeft ℝ f) p G = G) ∧
      ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s → M ∈ Ideal.span {f} →
        Polynomial.aeval (LinearMap.mulLeft ℝ f * fischerOperator n f) p M = M := by
  have := finiteDimensional_weightedHomogeneousSubmodule hw (s - l)
  set T := isobaricFischerGram hf (s - l)
  have hT : ∀ v, (T v : MvPolynomial (Fin n) ℝ) =
      (fischerOperator n f * LinearMap.mulLeft ℝ f) v := fun _ => rfl
  have hbij := isobaricFischerGram_bijective hw hf hf0 (s - l)
  obtain ⟨p, hp0, hpR, -⟩ := exists_polynomial_projection T fun v hv =>
    hbij.1 (hv.trans (map_zero T).symm)
  have hS : ∀ G : MvPolynomial (Fin n) ℝ, G.IsWeightedHomogeneous w (s - l) →
      Polynomial.aeval (fischerOperator n f * LinearMap.mulLeft ℝ f) p G = G := by
    intro G hG
    obtain ⟨v, hv⟩ := hbij.2 ⟨G, hG⟩
    have h := congrArg Subtype.val (hpR v)
    rw [coe_aeval_of_coe_apply hT, hv] at h
    exact h
  refine ⟨p, hp0, hS, fun M hM hMI => ?_⟩
  have hG := hf.fischerOperator hM
  obtain ⟨q, hq, hfq⟩ := exists_fischerOperator_eq_of_isWeightedHomogeneous hw hf hf0 hG
  obtain ⟨M₀, -, huniq⟩ :=
    existsUnique_isWeightedHomogeneous_mem_span_fischerOperator_eq hw hf hf0 hG
  have hMq : M = f * q := (huniq M ⟨hM, hMI, rfl⟩).trans (huniq (f * q)
    ⟨by simpa using hf.mul hq, Ideal.mem_span_singleton.mpr ⟨q, rfl⟩, hfq⟩).symm
  rw [hMq]
  exact (aeval_apply_of_comp_eq (A := LinearMap.mulLeft ℝ f * fischerOperator n f)
    (B := fischerOperator n f * LinearMap.mulLeft ℝ f) (C := LinearMap.mulLeft ℝ f)
    (fun _ => rfl) p q).trans (by rw [hS q hq, LinearMap.mulLeft_apply])

/-- **The solution of (45)** [Fis18, §6 I, p. 37]: if `p(0) = 0` and `p(S) G = G`, `S = f(∂) f`,
for `G` of weight `s − l`, then `G′ = (p/X)(S) G = (a₁ S⁰ + ⋯ + a_r S^{r−1}) G` has weight `s − l`
and `G = f(∂)(f G′)`. -/
theorem isobaricFischerGram_aeval_divX {l s : ℝ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsWeightedHomogeneous w l) {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0)
    {G : MvPolynomial (Fin n) ℝ} (hG : G.IsWeightedHomogeneous w (s - l))
    (hpG : Polynomial.aeval (fischerOperator n f * LinearMap.mulLeft ℝ f) p G = G) :
    (Polynomial.aeval (fischerOperator n f * LinearMap.mulLeft ℝ f) p.divX G).IsWeightedHomogeneous
        w (s - l) ∧
      fischerOperator n f
          (f * Polynomial.aeval (fischerOperator n f * LinearMap.mulLeft ℝ f) p.divX G) = G :=
  ⟨aeval_mem_of_mapsTo (U := weightedHomogeneousSubmodule ℝ w (s - l))
    (fun _ hx => by simpa using hf.fischerOperator (hf.mul hx)) _ hG,
    (aeval_divX_apply_eq hp0 G).trans hpG⟩

variable {ι : Type*} [Fintype ι]

/-- For isobaric `fᵢ`, every polynomial in `R` preserves each weight. -/
theorem isWeightedHomogeneous_aeval_fischerNormalOperator {f : ι → MvPolynomial (Fin n) ℝ}
    {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} (p : Polynomial ℝ)
    {M : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s) :
    (Polynomial.aeval (fischerNormalOperator f) p M).IsWeightedHomogeneous w s :=
  aeval_mem_of_mapsTo (U := weightedHomogeneousSubmodule ℝ w s)
    (fun _ hx => isWeightedHomogeneous_fischerNormalOperator hf hx) p hM

/-- **Fischer's (48)** [Fis18, §6 II, (48), p. 40]: for positive weights, isobaric forms
`f₁, …, f_k` and each weight `s` there are constants `a₁, …, a_r` with
`M = (a₁ R + ⋯ + a_r Rʳ) M` for every `M` of weight `s` with `M ≡ 0 mod f₁, …, f_k`. -/
theorem exists_polynomial_fischerNormalOperator_eq_self_of_isWeightedHomogeneous
    (hw : ∀ i, 0 < w i) {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) (s : ℝ) :
    ∃ p : Polynomial ℝ, p.coeff 0 = 0 ∧ ∀ M : MvPolynomial (Fin n) ℝ,
      M.IsWeightedHomogeneous w s → M ∈ Ideal.span (Set.range f) →
        Polynomial.aeval (fischerNormalOperator f) p M = M := by
  have := finiteDimensional_weightedHomogeneousSubmodule hw s
  exact exists_polynomial_fischerNormalOperator_eq_self_of_mem
    (weightedHomogeneousSubmodule ℝ w s) fun _ hx =>
      isWeightedHomogeneous_fischerNormalOperator hf hx

/-- With constants as in (48), `fⱼ(∂) p(R) F = fⱼ(∂) F` for every `F` of weight `s`: in
`F = M + Φ`, `p(R) F = M` and `fⱼ(∂) Φ = 0` [Fis18, §6 II, p. 40]. -/
theorem fischerOperator_aeval_fischerNormalOperator_eq (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) (j : ι) :
    fischerOperator n (f j) (Polynomial.aeval (fischerNormalOperator f) p F) =
      fischerOperator n (f j) F := by
  obtain ⟨x, ⟨hMs, hMI, -, hΦ, hFx⟩, -⟩ :=
    existsUnique_isobaric_fischer_decomposition_forms hw hf hF
  rw [hFx, aeval_fischerNormalOperator_add_eq hp0 (hp _ hMs hMI) hΦ, map_add, hΦ j, add_zero]

/-- **Fischer's (49)** [Fis18, §6 II, (49), p. 40]: for positive weights and constants as in (48),
with `Π_{jβ} = fⱼ(∂)(a₁ R⁰ + ⋯ + a_r R^{r−1}) f_β`, every system `Nᵢ = fᵢ(∂) F`, `F` of weight
`s`, satisfies `Nⱼ = ∑_β Π_{jβ} N_β`. -/
theorem fischerOperator_eq_sum_aeval_divX (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) (j : ι) :
    fischerOperator n (f j) F = ∑ β, fischerOperator n (f j)
      (Polynomial.aeval (fischerNormalOperator f) p.divX (f β * fischerOperator n (f β) F)) := by
  rw [← map_sum, ← map_sum, ← fischerNormalOperator_apply, aeval_apply_comm,
    aeval_divX_apply_eq hp0, fischerOperator_aeval_fischerNormalOperator_eq hw hf hp0 hp hF]

/-- **The functions of (46) by a formula** [Fis18, §6 II, p. 40]: with constants as in (48), every
`M` of weight `s` with `M ≡ 0 mod f₁, …, f_k` is `∑ⱼ fⱼ Nⱼ` with
`Nⱼ = fⱼ(∂)(a₁ R⁰ + ⋯ + a_r R^{r−1}) M`, the argument of weight `s`. -/
theorem eq_sum_fischerOperator_aeval_divX {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ}
    (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {p : Polynomial ℝ}
    (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {M : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s)
    (hMI : M ∈ Ideal.span (Set.range f)) :
    (Polynomial.aeval (fischerNormalOperator f) p.divX M).IsWeightedHomogeneous w s ∧
      M = ∑ j, f j * fischerOperator n (f j)
        (Polynomial.aeval (fischerNormalOperator f) p.divX M) :=
  ⟨isWeightedHomogeneous_aeval_fischerNormalOperator hf _ hM, by
    rw [← fischerNormalOperator_apply, aeval_divX_apply_eq hp0, hp M hM hMI]⟩

/-- **The function of (47) by a formula** [Fis18, §6 II, p. 40]: for positive weights and constants
as in (48), for `F` of weight `s` the function `M = (a₁ R⁰ + ⋯ + a_r R^{r−1})(∑ᵢ fᵢ fᵢ(∂) F)` has
weight `s`, lies in the ideal and has `fⱼ(∂) M = fⱼ(∂) F` for every `j`. -/
theorem aeval_divX_sum_fischerOperator (hw : ∀ i, 0 < w i) {f : ι → MvPolynomial (Fin n) ℝ}
    {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i)) {s : ℝ} {p : Polynomial ℝ}
    (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {F : MvPolynomial (Fin n) ℝ} (hF : F.IsWeightedHomogeneous w s) :
    (Polynomial.aeval (fischerNormalOperator f) p.divX
        (∑ i, f i * fischerOperator n (f i) F)).IsWeightedHomogeneous w s ∧
      Polynomial.aeval (fischerNormalOperator f) p.divX (∑ i, f i * fischerOperator n (f i) F) ∈
        Ideal.span (Set.range f) ∧
      ∀ j, fischerOperator n (f j) (Polynomial.aeval (fischerNormalOperator f) p.divX
        (∑ i, f i * fischerOperator n (f i) F)) = fischerOperator n (f j) F := by
  rw [← fischerNormalOperator_apply, aeval_apply_comm, aeval_divX_apply_eq hp0]
  refine ⟨isWeightedHomogeneous_aeval_fischerNormalOperator hf _ hF, ?_,
    fischerOperator_aeval_fischerNormalOperator_eq hw hf hp0 hp hF⟩
  rw [← aeval_divX_apply_eq hp0]
  exact fischerNormalOperator_mem_span f _

/-- **Fischer's criterion** [Fis18, §6 II, p. 41]: with constants as in (48), a function `M` of
weight `s` satisfies `M ≡ 0 mod f₁, …, f_k` if and only if `M = p(R) M`, since
`p(R) M = R (p/X)(R) M`. -/
theorem mem_span_iff_aeval_fischerNormalOperator_eq {f : ι → MvPolynomial (Fin n) ℝ} {s : ℝ}
    {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {M : MvPolynomial (Fin n) ℝ} (hM : M.IsWeightedHomogeneous w s) :
    M ∈ Ideal.span (Set.range f) ↔ Polynomial.aeval (fischerNormalOperator f) p M = M :=
  ⟨hp M hM, fun h => by
    rw [← h, ← aeval_divX_apply_eq hp0]
    exact fischerNormalOperator_mem_span f _⟩

/-- **The splitting of systems by a formula** [Fis18, §6 II, p. 41]: for positive weights and
constants as in (48), if `Gᵢ = Nᵢ + Ψᵢ` with `Nᵢ = fᵢ(∂) F`, `F` of weight `s`, and
`∑ᵢ fᵢ Ψᵢ = 0`, then `Nⱼ = ∑_β Π_{jβ} G_β`, `Π_{jβ} = fⱼ(∂)(a₁ R⁰ + ⋯ + a_r R^{r−1}) f_β`. -/
theorem eq_sum_fischerOperator_aeval_divX_of_system (hw : ∀ i, 0 < w i)
    {f : ι → MvPolynomial (Fin n) ℝ} {l : ι → ℝ} (hf : ∀ i, (f i).IsWeightedHomogeneous w (l i))
    {s : ℝ} {p : Polynomial ℝ} (hp0 : p.coeff 0 = 0)
    (hp : ∀ M : MvPolynomial (Fin n) ℝ, M.IsWeightedHomogeneous w s →
      M ∈ Ideal.span (Set.range f) → Polynomial.aeval (fischerNormalOperator f) p M = M)
    {G N Ψ : ι → MvPolynomial (Fin n) ℝ}
    (hN : ∃ F : MvPolynomial (Fin n) ℝ, F.IsWeightedHomogeneous w s ∧
      ∀ i, N i = fischerOperator n (f i) F)
    (hΨ : ∑ i, f i * Ψ i = 0) (hGNΨ : ∀ i, G i = N i + Ψ i) (j : ι) :
    N j = ∑ β, fischerOperator n (f j)
      (Polynomial.aeval (fischerNormalOperator f) p.divX (f β * G β)) := by
  obtain ⟨F, hF, hNF⟩ := hN
  have hsum : ∑ β, f β * G β = fischerNormalOperator f F := by
    rw [fischerNormalOperator_apply]
    simp only [hGNΨ, mul_add, Finset.sum_add_distrib, hΨ, add_zero, hNF]
  rw [← map_sum, ← map_sum, hsum, aeval_apply_comm, aeval_divX_apply_eq hp0,
    fischerOperator_aeval_fischerNormalOperator_eq hw hf hp0 hp hF, hNF]

end Isobaric

end CliffordAnalysis
