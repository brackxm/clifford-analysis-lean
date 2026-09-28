/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Scalar.FischerOperator
import CliffordAnalysis.Scalar.HarmonicDimension
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Fischer's theorem for an arbitrary homogeneous polynomial

Fischer's *Spaltungssatz* [Fis18, Einleitung II, p. 4], for a single form: if `p ≠ 0` is a real
homogeneous polynomial, every real polynomial splits uniquely as

`f = p q + h`,   `p(∂) h = 0`,

that is, `ℝ[x] = p · ℝ[x] ⊕ ker p(∂)` (`isCompl_range_mulLeft_ker_fischerOperator`), and degree by
degree `P_{j+k} = p · P_j ⊕ (ker p(∂) ∩ P_{j+k})` for `k = deg p`
(`fischerMultiplePiece_sup_fischerKernelPiece`, `fischerMultiplePiece_disjoint`).  The two
summands are orthogonal for the Fischer inner product
(`fischerInner_mul_eq_zero_of_fischerOperator_eq_zero`).

The source states the theorem for finitely many forms `f₁, …, f_k`, and so does the last section:
`ℝ[x] = (f₁, …, f_k) ⊕ ⋂ᵢ ker fᵢ(∂)` (`isCompl_span_iInf_ker_fischerOperator`,
`exists_fischer_decomposition_forms`, `fischer_decomposition_forms_unique`).  There the one-form
argument fails, since `q ↦ Σ fᵢ(∂)(fⱼ qⱼ)` has a kernel, so existence is the Fischer-orthogonal
complement of the degree-`d` part of the ideal in the finite-dimensional `P_d`
(`LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate`), which adjointness identifies
with `⋂ᵢ ker fᵢ(∂) ∩ P_d`.  The source's complex coefficients and `f̄ᵢ(∂)` lie outside the
library's real coefficient model.

The scalar Fischer splitting `P_{j+2} = |x|² P_j ⊕ H_{j+2}` is the case `p = |x|²`, since
`|x|²(∂) = Δ` (`fischerOperator_scalarRadiusSquared`, `scalarRadiusSquared_fischer_splitting`).
The existing proof of the scalar decomposition in `Scalar/Fischer.lean` is left independent.

## The argument

`p ↦ p(∂)` is an algebra map (`fischerOperator_mul`, `fischerOperator_add`, `fischerOperator_X`),
so induction on `p` from `Xᵢ ⊣ ∂ᵢ` makes multiplication by `p` adjoint to `p(∂)`:
`⟨p r, h⟩ = ⟨r, p(∂) h⟩` (`fischerInner_mul_left_eq_fischerOperator`).  Hence `p(∂)(p q) = 0`
forces `⟨pq, pq⟩ = 0`, so `pq = 0`, so `q = 0`.  For `p` homogeneous of degree `k`, `p(∂)` maps
`P_{j+k}` to `P_j` (`MvPolynomial.IsHomogeneous.fischerOperator`, from the coefficient formula
`coeff_fischerOperator`), so `q ↦ p(∂)(p q)` is an injective endomorphism of the
finite-dimensional `P_j`, hence surjective: given `f`, solve `p(∂)(p q) = p(∂) f` and put
`h = f − p q`.  No orthogonal complement and no `InnerProductSpace` instance is used.
-/

open scoped BigOperators IsMulCommutative

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

/-! ### `p ↦ p(∂)` is an algebra map -/

/-- `(p + q)(∂) = p(∂) + q(∂)`. -/
theorem fischerOperator_add {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (p + q) = fischerOperator n p + fischerOperator n q := by
  simp [fischerOperator, map_add]

/-- `(pq)(∂) = p(∂) ∘ q(∂)`. -/
theorem fischerOperator_mul {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (p * q) = fischerOperator n p * fischerOperator n q := by
  simp [fischerOperator, map_mul]

/-- `(c p)(∂) = c · p(∂)`. -/
theorem fischerOperator_smul {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (c • p) = c • fischerOperator n p := by
  simp [fischerOperator, map_smul]

/-- A constant acts by scalar multiplication. -/
theorem fischerOperator_C {n : ℕ} (a : ℝ) (h : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (C a) h = a • h := by
  simp [fischerOperator, Algebra.algebraMap_eq_smul_one]

/-- `Xᵢ(∂) = ∂ᵢ`. -/
theorem fischerOperator_X {n : ℕ} (i : Fin n) (h : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (X i) h = pderiv i h := by
  simp [fischerOperator, aeval_X, derivationGenerator]

/-- `(pq)(∂) h = p(∂) (q(∂) h)`. -/
theorem fischerOperator_mul_apply {n : ℕ} (p q h : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (p * q) h = fischerOperator n p (fischerOperator n q h) := by
  rw [fischerOperator_mul, Module.End.mul_apply]

/-- `(∑ fᵢ)(∂) h = ∑ fᵢ(∂) h`. -/
theorem fischerOperator_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (h : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (∑ i ∈ s, f i) h = ∑ i ∈ s, fischerOperator n (f i) h := by
  simp [fischerOperator, map_sum, LinearMap.sum_apply]

/-- **`|x|²(∂) = Δ`.** -/
theorem fischerOperator_scalarRadiusSquared {n : ℕ} (h : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (scalarRadiusSquared n) h = scalarLaplacian h := by
  rw [scalarRadiusSquared, scalarLaplacian_apply, fischerOperator_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_two, fischerOperator_mul_apply, fischerOperator_X, fischerOperator_X]

/-! ### Adjointness and degree -/

/-- **Multiplication by `p` is adjoint to `p(∂)`** for the Fischer inner product:
`⟨p r, h⟩ = ⟨r, p(∂) h⟩`.  Induction on `p` from `Xᵢ ⊣ ∂ᵢ` (`fischerInner_mul_X`). -/
theorem fischerInner_mul_left_eq_fischerOperator {n : ℕ} (p r h : MvPolynomial (Fin n) ℝ) :
    fischerInner (p * r) h = fischerInner r (fischerOperator n p h) := by
  induction p using MvPolynomial.induction_on generalizing h with
  | C a =>
      rw [C_mul', fischerInner_smul_left, fischerOperator_C, fischerInner_smul_right]
  | add p q hp hq =>
      rw [add_mul, fischerInner_add_left, hp, hq, fischerOperator_add, LinearMap.add_apply,
        fischerInner_add_right]
  | mul_X p i ih =>
      rw [show p * X i * r = p * r * X i by ring, fischerInner_mul_X, ih,
        fischerOperator_mul_apply, fischerOperator_X]

/-- Coefficients of `p(∂) h`: `coeff β (p(∂)h) = ∑_α coeff α p · w(β, α) · coeff (β+α) h`. -/
theorem coeff_fischerOperator {n : ℕ} (p h : MvPolynomial (Fin n) ℝ) (β : Fin n →₀ ℕ) :
    (fischerOperator n p h).coeff β =
      ∑ α ∈ p.support, p.coeff α * (derivationWeight β α * h.coeff (β + α)) := by
  rw [fischerOperator]
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Subalgebra.coe_mul,
    Subalgebra.coe_smul, Subalgebra.coe_one, Module.End.mul_apply, LinearMap.smul_apply,
    Module.End.one_apply, MvPolynomial.coeff_smul, coeff_derivationPow, smul_eq_mul]

/-- A nonzero coefficient of `p(∂) h` comes from a monomial of `p` and a monomial of `h`. -/
private theorem exists_of_coeff_fischerOperator_ne_zero {n : ℕ} {p h : MvPolynomial (Fin n) ℝ}
    {β : Fin n →₀ ℕ} (hβ : (fischerOperator n p h).coeff β ≠ 0) :
    ∃ α, p.coeff α ≠ 0 ∧ h.coeff (β + α) ≠ 0 := by
  rw [coeff_fischerOperator] at hβ
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  exact ⟨α, left_ne_zero_of_mul hα, right_ne_zero_of_mul (right_ne_zero_of_mul hα)⟩

/-- **`p(∂)` lowers degree by `deg p`**: for `p` homogeneous of degree `k` and `h` homogeneous of
degree `d`, `p(∂) h` is homogeneous of degree `d − k`. -/
theorem _root_.MvPolynomial.IsHomogeneous.fischerOperator {n k d : ℕ}
    {p h : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous k) (hh : h.IsHomogeneous d) :
    (CliffordAnalysis.fischerOperator n p h).IsHomogeneous (d - k) := by
  intro β hβ
  obtain ⟨α, hα, hβα⟩ := exists_of_coeff_fischerOperator_ne_zero hβ
  have h1 := hp hα
  have h2 := hh hβα
  rw [map_add] at h2
  omega

/-- `p(∂)` kills every polynomial of degree below `deg p`. -/
theorem fischerOperator_eq_zero_of_lt {n k d : ℕ}
    {p h : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous k) (hh : h.IsHomogeneous d)
    (hdk : d < k) : fischerOperator n p h = 0 := by
  ext β
  by_contra hβ
  obtain ⟨α, hα, hβα⟩ := exists_of_coeff_fischerOperator_ne_zero hβ
  have h1 := hp hα
  have h2 := hh hβα
  rw [map_add] at h2
  omega

/-! ### Fischer's theorem on homogeneous polynomials -/

/-- The `p`-multiples of degree `j + k`: `p · P_j`. -/
def fischerMultiplePiece (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (j : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  (homogeneousSubmodule (Fin n) ℝ j).map (LinearMap.mulLeft ℝ p)

/-- The `p(∂)`-harmonic polynomials of degree `d`: `ker p(∂) ∩ P_d`. -/
def fischerKernelPiece (n : ℕ) (p : MvPolynomial (Fin n) ℝ) (d : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  homogeneousSubmodule (Fin n) ℝ d ⊓ LinearMap.ker (fischerOperator n p)

/-- Membership in `p · P_j`. -/
theorem mem_fischerMultiplePiece {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {j : ℕ}
    {f : MvPolynomial (Fin n) ℝ} :
    f ∈ fischerMultiplePiece n p j ↔ ∃ q, q.IsHomogeneous j ∧ p * q = f := by
  simp [fischerMultiplePiece, Submodule.mem_map, mem_homogeneousSubmodule]

/-- Membership in `ker p(∂) ∩ P_d`. -/
theorem mem_fischerKernelPiece {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {d : ℕ}
    {f : MvPolynomial (Fin n) ℝ} :
    f ∈ fischerKernelPiece n p d ↔ f.IsHomogeneous d ∧ fischerOperator n p f = 0 := by
  simp [fischerKernelPiece, mem_homogeneousSubmodule]

/-- **Orthogonality**: a `p`-multiple is Fischer-orthogonal to every `h` with `p(∂) h = 0`. -/
theorem fischerInner_mul_eq_zero_of_fischerOperator_eq_zero {n : ℕ}
    {p h : MvPolynomial (Fin n) ℝ} (hh : fischerOperator n p h = 0) (q : MvPolynomial (Fin n) ℝ) :
    fischerInner (p * q) h = 0 := by
  rw [mul_comm, ← fischerInner_comm h, fischerInner_comm, mul_comm,
    fischerInner_mul_left_eq_fischerOperator, hh, fischerInner_zero_right]

/-- A `p`-multiple killed by `p(∂)` is zero. -/
theorem mul_eq_zero_of_fischerOperator_mul_eq_zero {n : ℕ}
    {p q : MvPolynomial (Fin n) ℝ} (h : fischerOperator n p (p * q) = 0) : p * q = 0 := by
  have hself : fischerInner (p * q) (p * q) = 0 := by
    rw [fischerInner_mul_left_eq_fischerOperator, h, fischerInner_zero_right]
  exact (fischerInner_self_eq_zero_iff _).mp hself

/-- The pieces meet only in zero. -/
theorem fischerMultiplePiece_disjoint {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (j d : ℕ) :
    Disjoint (fischerMultiplePiece n p j) (fischerKernelPiece n p d) := by
  rw [Submodule.disjoint_def]
  intro f hf hk
  obtain ⟨q, -, rfl⟩ := mem_fischerMultiplePiece.mp hf
  exact mul_eq_zero_of_fischerOperator_mul_eq_zero (mem_fischerKernelPiece.mp hk).2

/-- The endomorphism `q ↦ p(∂)(p q)` of `P_j`, for `p` homogeneous of degree `k`. -/
private def fischerGram {n k : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous k) (j : ℕ) :
    homogeneousSubmodule (Fin n) ℝ j →ₗ[ℝ] homogeneousSubmodule (Fin n) ℝ j where
  toFun q := ⟨fischerOperator n p (p * q), by
    have h := hp.fischerOperator (hp.mul ((mem_homogeneousSubmodule _ _).mp q.2))
    rw [mem_homogeneousSubmodule]
    simpa [add_comm k j] using h⟩
  map_add' q q' := by ext1; simp [mul_add, map_add]
  map_smul' c q := by ext1; simp [map_smul]

/-- `q ↦ p(∂)(p q)` is injective for `p ≠ 0`, hence surjective. -/
private theorem fischerGram_surjective {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (hp0 : p ≠ 0) (j : ℕ) :
    Function.Surjective (fischerGram hp j) := by
  refine LinearMap.injective_iff_surjective.mp ((injective_iff_map_eq_zero _).mpr fun q hq => ?_)
  have h : fischerOperator n p (p * q) = 0 := congrArg Subtype.val hq
  exact Subtype.ext ((mul_eq_zero.mp (mul_eq_zero_of_fischerOperator_mul_eq_zero h)).resolve_left
    hp0)

/-- **Fischer's theorem, existence**: for `p ≠ 0` homogeneous of degree `k`, every `f` of degree
`j + k` is `p q + h` with `q` of degree `j` and `p(∂) h = 0`. -/
theorem exists_fischer_decomposition {n k j : ℕ} {p f : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (hp0 : p ≠ 0) (hf : f.IsHomogeneous (j + k)) :
    ∃ q h, q.IsHomogeneous j ∧ h.IsHomogeneous (j + k) ∧ fischerOperator n p h = 0 ∧
      f = p * q + h := by
  have hpf : fischerOperator n p f ∈ homogeneousSubmodule (Fin n) ℝ j := by
    rw [mem_homogeneousSubmodule]
    simpa using hp.fischerOperator hf
  obtain ⟨q, hq⟩ := fischerGram_surjective hp hp0 j ⟨_, hpf⟩
  have hq' : fischerOperator n p (p * q) = fischerOperator n p f := congrArg Subtype.val hq
  have hqj : (q : MvPolynomial (Fin n) ℝ).IsHomogeneous j := (mem_homogeneousSubmodule _ _).mp q.2
  refine ⟨q, f - p * q, hqj, ?_, ?_, by ring⟩
  · exact hf.sub (by simpa [add_comm k j] using hp.mul hqj)
  · rw [map_sub, hq', sub_self]

/-- **Fischer's theorem, uniqueness.** -/
theorem fischer_decomposition_unique {n : ℕ} {p q q' h h' : MvPolynomial (Fin n) ℝ}
    (hp0 : p ≠ 0) (hh : fischerOperator n p h = 0) (hh' : fischerOperator n p h' = 0)
    (heq : p * q + h = p * q' + h') : q = q' ∧ h = h' := by
  have hdiff : p * (q - q') = h' - h := by
    rw [mul_sub, sub_eq_sub_iff_add_eq_add, heq, add_comm]
  have hk : fischerOperator n p (p * (q - q')) = 0 := by rw [hdiff, map_sub, hh, hh', sub_self]
  have hz := mul_eq_zero_of_fischerOperator_mul_eq_zero hk
  have hqq : q = q' := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hp0)
  refine ⟨hqq, ?_⟩
  subst hqq
  exact add_left_cancel heq

/-- **Fischer's theorem as a direct sum**: for `p ≠ 0` homogeneous of degree `k`,
`P_{j+k} = p · P_j ⊕ (ker p(∂) ∩ P_{j+k})`. -/
theorem fischerMultiplePiece_sup_fischerKernelPiece {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (hp0 : p ≠ 0) (j : ℕ) :
    fischerMultiplePiece n p j ⊔ fischerKernelPiece n p (j + k) =
      homogeneousSubmodule (Fin n) ℝ (j + k) := by
  apply le_antisymm
  · refine sup_le ?_ inf_le_left
    intro f hf
    obtain ⟨q, hq, rfl⟩ := mem_fischerMultiplePiece.mp hf
    rw [mem_homogeneousSubmodule]
    simpa [add_comm k j] using hp.mul hq
  · intro f hf
    obtain ⟨q, h, hq, hh, hker, rfl⟩ :=
      exists_fischer_decomposition hp hp0 ((mem_homogeneousSubmodule _ _).mp hf)
    exact Submodule.add_mem_sup (mem_fischerMultiplePiece.mpr ⟨q, hq, rfl⟩)
      (mem_fischerKernelPiece.mpr ⟨hh, hker⟩)

/-- For `d < deg p`, every polynomial of degree `d` is `p(∂)`-harmonic. -/
theorem fischerKernelPiece_eq_homogeneous_of_lt {n k d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (hdk : d < k) :
    fischerKernelPiece n p d = homogeneousSubmodule (Fin n) ℝ d :=
  inf_eq_left.mpr fun _ hf =>
    fischerOperator_eq_zero_of_lt hp ((mem_homogeneousSubmodule _ _).mp hf) hdk

/-- **The scalar Fischer splitting is the case `p = |x|²`**: `ker |x|²(∂) = ker Δ`, so
`P_{j+2} = |x|² P_j ⊕ H_{j+2}`. -/
theorem fischerKernelPiece_scalarRadiusSquared (n d : ℕ) :
    fischerKernelPiece n (scalarRadiusSquared n) d = scalarHarmonicSubmodule n d := by
  ext f
  rw [mem_fischerKernelPiece, fischerOperator_scalarRadiusSquared, mem_scalarHarmonicSubmodule]
  rfl

/-- `|x|² ≠ 0` for `0 < n`: it takes the value `n` at `(1, …, 1)`. -/
theorem scalarRadiusSquared_ne_zero {n : ℕ} (hn : 0 < n) : scalarRadiusSquared n ≠ 0 := by
  intro h
  have he := congrArg (eval fun _ : Fin n => (1 : ℝ)) h
  simp [scalarRadiusSquared] at he
  omega

/-- **The one-step scalar Fischer splitting, recovered**: `P_{j+2} = |x|² P_j ⊕ H_{j+2}`, as the
case `p = |x|²` of Fischer's theorem. -/
theorem scalarRadiusSquared_fischer_splitting {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Disjoint (fischerMultiplePiece n (scalarRadiusSquared n) j) (scalarHarmonicSubmodule n (j + 2)) ∧
      fischerMultiplePiece n (scalarRadiusSquared n) j ⊔ scalarHarmonicSubmodule n (j + 2) =
        homogeneousSubmodule (Fin n) ℝ (j + 2) := by
  rw [← fischerKernelPiece_scalarRadiusSquared]
  exact ⟨fischerMultiplePiece_disjoint _ j (j + 2),
    fischerMultiplePiece_sup_fischerKernelPiece (scalarRadiusSquared_isHomogeneous n)
      (scalarRadiusSquared_ne_zero hn) j⟩

/-! ### Fischer's theorem on all polynomials -/

/-- **Fischer's theorem** [Fis18]: for `p ≠ 0` homogeneous, every real polynomial is
`f = p q + h` with `p(∂) h = 0`.  Degree by degree from `exists_fischer_decomposition`; below
`deg p` the whole component is `p(∂)`-harmonic. -/
theorem exists_fischer_decomposition_all {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (hp0 : p ≠ 0) (f : MvPolynomial (Fin n) ℝ) :
    ∃ q h, fischerOperator n p h = 0 ∧ f = p * q + h := by
  have hcomp : ∀ d, ∃ q h, fischerOperator n p h = 0 ∧
      homogeneousComponent d f = p * q + h := by
    intro d
    have hd := homogeneousComponent_isHomogeneous d f
    by_cases hdk : d < k
    · exact ⟨0, _, fischerOperator_eq_zero_of_lt hp hd hdk, by ring⟩
    · obtain ⟨q, h, -, -, hker, heq⟩ :=
        exists_fischer_decomposition (j := d - k) hp hp0 (by rwa [Nat.sub_add_cancel (not_lt.mp hdk)])
      exact ⟨q, h, hker, heq⟩
  choose q h hker heq using hcomp
  refine ⟨∑ d ∈ Finset.range (f.totalDegree + 1), q d,
    ∑ d ∈ Finset.range (f.totalDegree + 1), h d, ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun d _ => hker d
  · conv_lhs => rw [← sum_homogeneousComponent f]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => heq d

/-- **Fischer's theorem as a complement**: for `p ≠ 0` homogeneous,
`ℝ[x] = p · ℝ[x] ⊕ ker p(∂)`, and the two summands are Fischer-orthogonal
(`fischerInner_mul_eq_zero_of_fischerOperator_eq_zero`). -/
theorem isCompl_range_mulLeft_ker_fischerOperator {n k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (hp0 : p ≠ 0) :
    IsCompl (LinearMap.range (LinearMap.mulLeft ℝ p)) (LinearMap.ker (fischerOperator n p)) := by
  constructor
  · rw [Submodule.disjoint_def]
    rintro f ⟨q, rfl⟩ hk
    exact mul_eq_zero_of_fischerOperator_mul_eq_zero (LinearMap.mem_ker.mp hk)
  · rw [codisjoint_iff, eq_top_iff]
    intro f _
    obtain ⟨q, h, hker, rfl⟩ := exists_fischer_decomposition_all hp hp0 f
    exact Submodule.add_mem_sup ⟨q, rfl⟩ (LinearMap.mem_ker.mpr hker)

/-! ### Several forms -/

section Forms

variable {n : ℕ} {ι : Type*}

/-- An element of the ideal `(f₁, …, f_k)` is Fischer-orthogonal to every `Φ` with `fᵢ(∂)Φ = 0`
for all `i`. -/
theorem fischerInner_eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero [Fintype ι]
    {f : ι → MvPolynomial (Fin n) ℝ} {x Φ : MvPolynomial (Fin n) ℝ}
    (hx : x ∈ Ideal.span (Set.range f)) (hΦ : ∀ i, fischerOperator n (f i) Φ = 0) :
    fischerInner x Φ = 0 := by
  classical
  obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hx
  rw [fischerInner_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_comm, fischerInner_mul_left_eq_fischerOperator, hΦ i, fischerInner_zero_right]

/-- **Uniqueness for several forms**: the ideal `(f₁, …, f_k)` meets `⋂ᵢ ker fᵢ(∂)` only in `0`. -/
theorem eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero [Fintype ι]
    {f : ι → MvPolynomial (Fin n) ℝ} {x : MvPolynomial (Fin n) ℝ}
    (hx : x ∈ Ideal.span (Set.range f)) (hΦ : ∀ i, fischerOperator n (f i) x = 0) : x = 0 :=
  (fischerInner_self_eq_zero_iff x).mp
    (fischerInner_eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero hx hΦ)

/-- The Fischer form on the degree-`d` homogeneous polynomials. -/
private def fischerFormOn (n d : ℕ) :
    LinearMap.BilinForm ℝ (homogeneousSubmodule (Fin n) ℝ d) :=
  (fischerInnerBilin n).compl₁₂ (homogeneousSubmodule (Fin n) ℝ d).subtype
    (homogeneousSubmodule (Fin n) ℝ d).subtype

/-- The degree-`d` part of the ideal, inside `P_d`. -/
private def idealPartOn (f : ι → MvPolynomial (Fin n) ℝ) (d : ℕ) :
    Submodule ℝ (homogeneousSubmodule (Fin n) ℝ d) :=
  ((Ideal.span (Set.range f)).restrictScalars ℝ).comap
    (homogeneousSubmodule (Fin n) ℝ d).subtype

/-- **Existence for several forms, degree by degree**: for forms `fᵢ` of degrees `dᵢ`, every
`F ∈ P_d` is `M + Φ` with `M` in the ideal `(f₁, …, f_k)` and `fᵢ(∂)Φ = 0` for all `i`.  `P_d` is
the direct sum of the degree-`d` part of the ideal and its Fischer-orthogonal complement, and
adjointness identifies that complement with `⋂ᵢ ker fᵢ(∂) ∩ P_d`. -/
theorem exists_fischer_decomposition_forms_of_isHomogeneous
    {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ} (hf : ∀ i, (f i).IsHomogeneous (deg i))
    {d : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F.IsHomogeneous d) :
    ∃ M Φ, M ∈ Ideal.span (Set.range f) ∧ (∀ i, fischerOperator n (f i) Φ = 0) ∧ F = M + Φ := by
  set V := homogeneousSubmodule (Fin n) ℝ d
  set B := fischerFormOn n d
  set W := idealPartOn f d
  have hB : ∀ x y : V, B x y = fischerInner (x : MvPolynomial (Fin n) ℝ) y := fun _ _ => rfl
  have hrefl : B.IsRefl := fun x y h => by rw [hB] at h ⊢; rwa [fischerInner_comm]
  have hdisj : Disjoint W (LinearMap.BilinForm.orthogonal B W) := by
    rw [Submodule.disjoint_def]
    intro x hx hxo
    have h0 : B x x = 0 := hxo x hx
    rw [hB, fischerInner_self_eq_zero_iff] at h0
    exact Subtype.ext h0
  have hcompl := LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hrefl
    (LinearMap.BilinForm.nondegenerate_restrict_of_disjoint_orthogonal B hrefl hdisj)
  have htop : (⟨F, (mem_homogeneousSubmodule _ _).mpr hF⟩ : V) ∈ W ⊔ LinearMap.BilinForm.orthogonal B W := by
    rw [hcompl.sup_eq_top]; trivial
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp htop
  refine ⟨y, z, hy, fun i => ?_, (congrArg Subtype.val hyz).symm⟩
  have hz' : (z : MvPolynomial (Fin n) ℝ).IsHomogeneous d := (mem_homogeneousSubmodule _ _).mp z.2
  by_cases hdi : d < deg i
  · exact fischerOperator_eq_zero_of_lt (hf i) hz' hdi
  · set g := fischerOperator n (f i) z
    have hg : g.IsHomogeneous (d - deg i) := (hf i).fischerOperator hz'
    have hfg : (f i * g).IsHomogeneous d := by
      simpa [Nat.add_sub_cancel' (not_lt.mp hdi)] using (hf i).mul hg
    have hmem : (⟨f i * g, (mem_homogeneousSubmodule _ _).mpr hfg⟩ : V) ∈ W :=
      Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self i))
    have h0 : B (⟨f i * g, (mem_homogeneousSubmodule _ _).mpr hfg⟩ : V) z = 0 := hz _ hmem
    rw [hB, fischerInner_mul_left_eq_fischerOperator] at h0
    exact (fischerInner_self_eq_zero_iff g).mp h0

/-- **Fischer's theorem for several forms** [Fis18, Einleitung II, p. 4], real coefficients: for
homogeneous `f₁, …, f_k`, every real polynomial is uniquely `M + Φ` with `M` in the ideal
`(f₁, …, f_k)` and `fᵢ(∂)Φ = 0` for all `i`. -/
theorem exists_fischer_decomposition_forms
    {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ} (hf : ∀ i, (f i).IsHomogeneous (deg i))
    (F : MvPolynomial (Fin n) ℝ) :
    ∃ M Φ, M ∈ Ideal.span (Set.range f) ∧ (∀ i, fischerOperator n (f i) Φ = 0) ∧ F = M + Φ := by
  choose M Φ hM hΦ heq using fun d =>
    exists_fischer_decomposition_forms_of_isHomogeneous hf (homogeneousComponent_isHomogeneous d F)
  refine ⟨∑ d ∈ Finset.range (F.totalDegree + 1), M d, ∑ d ∈ Finset.range (F.totalDegree + 1), Φ d,
    Ideal.sum_mem _ fun d _ => hM d, fun i => ?_, ?_⟩
  · rw [map_sum]
    exact Finset.sum_eq_zero fun d _ => hΦ d i
  · conv_lhs => rw [← sum_homogeneousComponent F]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun d _ => heq d

/-- **Uniqueness in Fischer's theorem for several forms.** -/
theorem fischer_decomposition_forms_unique [Fintype ι]
    {f : ι → MvPolynomial (Fin n) ℝ} {M M' Φ Φ' : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ Ideal.span (Set.range f)) (hM' : M' ∈ Ideal.span (Set.range f))
    (hΦ : ∀ i, fischerOperator n (f i) Φ = 0) (hΦ' : ∀ i, fischerOperator n (f i) Φ' = 0)
    (heq : M + Φ = M' + Φ') : M = M' ∧ Φ = Φ' := by
  have hx : M - M' = Φ' - Φ := by
    rw [sub_eq_sub_iff_add_eq_add, heq, add_comm]
  have h0 := eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero (Ideal.sub_mem _ hM hM')
    (fun i => by rw [hx, map_sub, hΦ i, hΦ' i, sub_self])
  refine ⟨sub_eq_zero.mp h0, ?_⟩
  rw [h0] at hx
  exact (sub_eq_zero.mp hx.symm).symm

/-- **Fischer's theorem for several forms as a complement**:
`ℝ[x] = (f₁, …, f_k) ⊕ ⋂ᵢ ker fᵢ(∂)`. -/
theorem isCompl_span_iInf_ker_fischerOperator [Fintype ι]
    {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ} (hf : ∀ i, (f i).IsHomogeneous (deg i)) :
    IsCompl ((Ideal.span (Set.range f)).restrictScalars ℝ)
      (⨅ i, LinearMap.ker (fischerOperator n (f i))) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hk
    exact eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero hx
      fun i => LinearMap.mem_ker.mp (Submodule.mem_iInf _ |>.mp hk i)
  · rw [codisjoint_iff, eq_top_iff]
    intro F _
    obtain ⟨M, Φ, hM, hΦ, rfl⟩ := exists_fischer_decomposition_forms hf F
    exact Submodule.add_mem_sup hM (Submodule.mem_iInf _ |>.mpr fun i => LinearMap.mem_ker.mpr (hΦ i))

end Forms

end CliffordAnalysis
