/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Scalar.FischerTheorem
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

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

Fischer states (48) for isobaric forms with complex coefficients; here forms (unit weights) with
real coefficients. The analogous (49) for systems follows: with `p = X q`, every system
`Nᵢ = fᵢ(∂) F` satisfies `Nᵢ = fᵢ(∂) q(R) (∑ⱼ fⱼ Nⱼ)` (`exists_polynomial_fischerOperator_eq`).

See the reference key in `references.md`.
-/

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
degree `d`, `M ∈ (f₁, …, f_k)`, `fᵢ(∂) Φ = 0`, is `M = (a₁ R + ⋯ + a_r Rʳ) F`. -/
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
`Nᵢ = ∑ⱼ Πᵢⱼ Nⱼ` with `Πᵢⱼ = fᵢ(∂) q(R) fⱼ`; here `∑ⱼ fⱼ Nⱼ = R F`. -/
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

end Fischer

end CliffordAnalysis
