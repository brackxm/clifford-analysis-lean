/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Scalar.FischerOperator
public import ClassicalAnalysis.PotentialTheory.HermitianFischer
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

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
with `⋂ᵢ ker fᵢ(∂) ∩ P_d`.  The source's complex coefficients and `f̄ᵢ(∂)` are treated for one
form only: over `ℝ` the operator is the field-generic `ClassicalAnalysis.polyDiffOperator`
(`fischerOperator_eq_polyDiffOperator`), with which `ClassicalAnalysis/PotentialTheory/
HermitianFischer.lean` proves the one-form theorem over `ℂ` in Fischer's form `f̄(∂) h = 0`.

The scalar Fischer splitting `P_{j+2} = |x|² P_j ⊕ H_{j+2}` is the case `p = |x|²`, since
`|x|²(∂) = Δ` (`fischerOperator_scalarRadiusSq`, `scalarRadiusSq_fischer_splitting`).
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

Since `fischerOperator n p` is the ring-generic `ClassicalAnalysis.polyDiffOperator p` over `ℝ`
(`fischerOperator_eq_polyDiffOperator`), `fischerOperator_scalarRadiusSq`, the degree statements
`MvPolynomial.IsHomogeneous.fischerOperator`, `fischerOperator_eq_zero_of_lt` and Fischer's
theorem `exists_fischer_decomposition`, `fischer_decomposition_unique` are read off the versions
over `ℝ` or `ℂ` in `ClassicalAnalysis/PotentialTheory/HermitianFischer.lean` (`q* = q` over `ℝ`,
`map_starRingEnd_real`).

## Fischer's normalized representation

For forms `f₁, …, f_k`, `R = ∑ᵢ fᵢ fᵢ(∂)` [Fis18, (42), p. 32] (`fischerNormalOperator`) has
`⟨R F, F⟩ = ∑ᵢ ⟨fᵢ(∂) F, fᵢ(∂) F⟩` [Fis18, (25)] (`fischerInner_fischerNormalOperator_self`), so the
coefficients `fᵢ(∂) F` of `R F` are determined by `R F`
(`fischerOperator_eq_of_fischerNormalOperator_eq`) and `R` is injective on the ideal. Preserving each
degree, `R` is a bijection of each finite-dimensional degree of the ideal onto itself [Fis18, p. 40]
(`existsUnique_fischerNormalOperator_eq_of_isHomogeneous`; for any `R`-invariant finite-dimensional
space, `existsUnique_fischerNormalOperator_eq_of_mem`), and every `M` in the ideal is
`∑ᵢ fᵢ fᵢ(∂) F` [Fis18, Einleitung I, Satz, p. 3; (46)] (`exists_fischerNormalOperator_eq`). The Euler operator is
self-adjoint and the angular operators `xᵢ ∂ⱼ − xⱼ ∂ᵢ` skew-adjoint for the Fischer form, cases of
[Fis18, Satz 23, (58), p. 47] (`fischerInner_euler_left`, `fischerInner_angular_left`).
-/

@[expose] public section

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
  rw [fischerOperator_mul, mul_apply_eq_comp]

/-- `(∑ fᵢ)(∂) h = ∑ fᵢ(∂) h`. -/
theorem fischerOperator_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) ℝ) (h : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (∑ i ∈ s, f i) h = ∑ i ∈ s, fischerOperator n (f i) h := by
  simp [fischerOperator, map_sum, LinearMap.sum_apply]

/-- `fischerOperator` is the field-generic `ClassicalAnalysis.polyDiffOperator` over `ℝ`. -/
theorem fischerOperator_eq_polyDiffOperator {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    fischerOperator n p = ClassicalAnalysis.polyDiffOperator p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine LinearMap.ext fun h => ?_
    rw [fischerOperator_C, ClassicalAnalysis.polyDiffOperator_C]
  | add p q hp hq => rw [fischerOperator_add, ClassicalAnalysis.polyDiffOperator_add, hp, hq]
  | mul_X p i ih =>
    rw [fischerOperator_mul, ClassicalAnalysis.polyDiffOperator_mul, ih]
    congr 1

/-- A real polynomial is its own conjugate. -/
theorem map_starRingEnd_real {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.map (starRingEnd ℝ) p = p := by
  ext; simp [MvPolynomial.coeff_map]

/-- **`|x|²(∂) = Δ`.** -/
theorem fischerOperator_scalarRadiusSq {n : ℕ} (h : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (scalarRadiusSq n) h = scalarLaplacian h := by
  rw [fischerOperator_eq_polyDiffOperator]
  exact ClassicalAnalysis.polyDiffOperator_polyRadiusSq h

@[deprecated (since := "2026-11-18")]
alias fischerOperator_scalarRadiusSquared := fischerOperator_scalarRadiusSq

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
    Subalgebra.coe_smul, Subalgebra.coe_one, mul_apply_eq_comp, LinearMap.smul_apply,
    one_apply_eq_self, MvPolynomial.coeff_smul, coeff_derivationPow, smul_eq_mul]

/-- A nonzero coefficient of `p(∂) h` comes from a monomial of `p` and a monomial of `h`. -/
theorem exists_of_coeff_fischerOperator_ne_zero {n : ℕ} {p h : MvPolynomial (Fin n) ℝ}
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
  rw [CliffordAnalysis.fischerOperator_eq_polyDiffOperator]
  rcases le_or_gt k d with hkd | hdk
  · exact hp.polyDiffOperator (by rwa [Nat.sub_add_cancel hkd])
  · rw [ClassicalAnalysis.polyDiffOperator_eq_zero_of_lt hp hh hdk]
    exact isHomogeneous_zero _ _ _

/-- `p(∂)` kills every polynomial of degree below `deg p`. -/
theorem fischerOperator_eq_zero_of_lt {n k d : ℕ}
    {p h : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous k) (hh : h.IsHomogeneous d)
    (hdk : d < k) : fischerOperator n p h = 0 := by
  rw [fischerOperator_eq_polyDiffOperator]
  exact ClassicalAnalysis.polyDiffOperator_eq_zero_of_lt hp hh hdk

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
  have _ := hp0 -- not needed: the existence holds for `p = 0` too
  obtain ⟨Q, R, hQ, hR, hQ0, rfl⟩ :=
    ClassicalAnalysis.exists_hermitian_fischer_decomposition (𝕜 := ℝ) hp hf
  refine ⟨R, Q, hR, hQ, ?_, add_comm _ _⟩
  rw [fischerOperator_eq_polyDiffOperator]
  simpa [map_starRingEnd_real] using hQ0

/-- **Fischer's theorem, uniqueness.** -/
theorem fischer_decomposition_unique {n : ℕ} {p q q' h h' : MvPolynomial (Fin n) ℝ}
    (hp0 : p ≠ 0) (hh : fischerOperator n p h = 0) (hh' : fischerOperator n p h' = 0)
    (heq : p * q + h = p * q' + h') : q = q' ∧ h = h' := by
  rw [fischerOperator_eq_polyDiffOperator, ← map_starRingEnd_real p] at hh hh'
  exact (ClassicalAnalysis.hermitian_fischer_decomposition_unique hp0 hh hh'
    (by rw [add_comm, heq, add_comm])).symm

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

/-- **The scalar Fischer splitting is the case `p = |x|²`**: `ker |x|²(∂) = ker Δ`, so
`P_{j+2} = |x|² P_j ⊕ H_{j+2}`. -/
theorem fischerKernelPiece_scalarRadiusSq (n d : ℕ) :
    fischerKernelPiece n (scalarRadiusSq n) d = scalarHarmonicSubmodule n d := by
  ext f
  rw [mem_fischerKernelPiece, fischerOperator_scalarRadiusSq, mem_scalarHarmonicSubmodule]
  rfl

@[deprecated (since := "2026-11-18")]
alias fischerKernelPiece_scalarRadiusSquared := fischerKernelPiece_scalarRadiusSq

@[deprecated (since := "2026-11-18")] alias scalarRadiusSquared_ne_zero :=
  ClassicalAnalysis.polyRadiusSq_ne_zero

/-- **The one-step scalar Fischer splitting, recovered**: `P_{j+2} = |x|² P_j ⊕ H_{j+2}`, as the
case `p = |x|²` of Fischer's theorem. -/
theorem scalarRadiusSq_fischer_splitting {n : ℕ} (hn : 0 < n) (j : ℕ) :
    Disjoint (fischerMultiplePiece n (scalarRadiusSq n) j) (scalarHarmonicSubmodule n (j + 2)) ∧
      fischerMultiplePiece n (scalarRadiusSq n) j ⊔ scalarHarmonicSubmodule n (j + 2) =
        homogeneousSubmodule (Fin n) ℝ (j + 2) := by
  rw [← fischerKernelPiece_scalarRadiusSq]
  exact ⟨fischerMultiplePiece_disjoint _ j (j + 2),
    fischerMultiplePiece_sup_fischerKernelPiece
      (ClassicalAnalysis.isHomogeneous_polyRadiusSq (𝕜 := ℝ) (n := n))
      (ClassicalAnalysis.polyRadiusSq_ne_zero (𝕜 := ℝ) hn) j⟩

@[deprecated (since := "2026-11-18")]
alias scalarRadiusSquared_fischer_splitting := scalarRadiusSq_fischer_splitting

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

/-! ### `p(∂)` is onto [Fis18, §6 III, eq. (50), p. 42] -/

section Surjective

variable {n : ℕ}

/-- For `p ≠ 0` homogeneous of degree `k`, `p(∂)` maps `P_{j+k}` onto `P_j`: every `g` of degree `j`
is `p(∂)(p q)` (`fischerGram_surjective`). -/
theorem exists_fischerOperator_eq_of_isHomogeneous {k j : ℕ} {p g : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous k) (hp0 : p ≠ 0) (hg : g.IsHomogeneous j) :
    ∃ h, h.IsHomogeneous (j + k) ∧ fischerOperator n p h = g := by
  obtain ⟨q, hq⟩ := fischerGram_surjective hp hp0 j ⟨g, (mem_homogeneousSubmodule _ _).mpr hg⟩
  have hqj : (q : MvPolynomial (Fin n) ℝ).IsHomogeneous j := (mem_homogeneousSubmodule _ _).mp q.2
  exact ⟨p * q, by simpa [add_comm k j] using hp.mul hqj, congrArg Subtype.val hq⟩

/-- **`p(∂)` is onto `ℝ[x]` for every real polynomial `p ≠ 0`** [Fis18, §6 III, eq. (50), p. 42].
With `p_m` the lowest nonzero homogeneous component of `p`, `p_m(∂)` reaches the top component `g_D` of
`g` from degree `D + m` (`exists_fischerOperator_eq_of_isHomogeneous`), while the higher components
of `p` land in degrees below `D`; induction on the degree. -/
theorem fischerOperator_surjective {p : MvPolynomial (Fin n) ℝ} (hp0 : p ≠ 0) :
    Function.Surjective (fischerOperator n p) := by
  classical
  have hex : ∃ m, homogeneousComponent m p ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hp0 (by rw [← sum_homogeneousComponent p]; simp [h])
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.find hex := ⟨_, rfl⟩
  have hm0 : homogeneousComponent m p ≠ 0 := hm ▸ Nat.find_spec hex
  have hlow : ∀ i < m, homogeneousComponent i p = 0 := fun i hi => by
    have := Nat.find_min hex (hm ▸ hi)
    simpa using this
  have hmdeg : m ≤ p.totalDegree := by
    by_contra h
    exact hm0 (homogeneousComponent_eq_zero _ _ (by omega))
  -- the component of degree `j` of `p(∂) h₁`, for `h₁` homogeneous of degree `D + m`
  have hcomp : ∀ (D : ℕ) (h₁ : MvPolynomial (Fin n) ℝ), h₁.IsHomogeneous (D + m) → ∀ j, D ≤ j →
      homogeneousComponent j (fischerOperator n p h₁) =
        if j = D then fischerOperator n (homogeneousComponent m p) h₁ else 0 := by
    intro D h₁ hh j hj
    conv_lhs => rw [← sum_homogeneousComponent p, fischerOperator_sum_apply, map_sum]
    rw [Finset.sum_eq_single m]
    · have hhom := (homogeneousComponent_isHomogeneous m p).fischerOperator hh
      rw [Nat.add_sub_cancel] at hhom
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hhom)]
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hi | hi
      · rw [hlow i hi]
        simp [fischerOperator]
      · by_cases hiD : D + m < i
        · rw [fischerOperator_eq_zero_of_lt (homogeneousComponent_isHomogeneous i p) hh hiD,
            map_zero]
        · have hhom := (homogeneousComponent_isHomogeneous i p).fischerOperator hh
          rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hhom)]
          split_ifs with h
          · omega
          · rfl
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have key : ∀ D (g : MvPolynomial (Fin n) ℝ), (∀ j, D ≤ j → homogeneousComponent j g = 0) →
      ∃ h, fischerOperator n p h = g := by
    intro D
    induction D with
    | zero =>
        intro g hg
        refine ⟨0, ?_⟩
        rw [map_zero, ← sum_homogeneousComponent g]
        exact (Finset.sum_eq_zero fun j _ => hg j (Nat.zero_le j)).symm
    | succ D ih =>
        intro g hg
        obtain ⟨h₁, hh₁, he⟩ := exists_fischerOperator_eq_of_isHomogeneous
          (homogeneousComponent_isHomogeneous m p) hm0 (homogeneousComponent_isHomogeneous D g)
        obtain ⟨h', hh'⟩ := ih (g - fischerOperator n p h₁) fun j hj => by
          rw [map_sub, hcomp D h₁ hh₁ j hj, he]
          split_ifs with hjD
          · rw [hjD, sub_self]
          · rw [hg j (by omega), sub_zero]
        exact ⟨h₁ + h', by rw [map_add, hh', add_sub_cancel]⟩
  intro g
  exact key (g.totalDegree + 1) g fun j hj => homogeneousComponent_eq_zero _ _ (by omega)

end Surjective

/-! ### Fischer's normalized representation [Fis18, Einleitung I, Satz, p. 3; (42), p. 32; (46)–(49), pp. 39–41] -/

section Normalized

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- **Fischer's operator** `R = ∑ᵢ fᵢ fᵢ(∂)` [Fis18, eq. (42), p. 32]. -/
def fischerNormalOperator (f : ι → MvPolynomial (Fin n) ℝ) :
    Module.End ℝ (MvPolynomial (Fin n) ℝ) :=
  ∑ i, LinearMap.mulLeft ℝ (f i) ∘ₗ fischerOperator n (f i)

theorem fischerNormalOperator_apply (f : ι → MvPolynomial (Fin n) ℝ) (h : MvPolynomial (Fin n) ℝ) :
    fischerNormalOperator f h = ∑ i, f i * fischerOperator n (f i) h := by
  simp [fischerNormalOperator]

/-- **`⟨R F, F⟩ = ∑ᵢ ⟨fᵢ(∂) F, fᵢ(∂) F⟩`** [Fis18, eq. (25), in the footnote to p. 32]. -/
theorem fischerInner_fischerNormalOperator_self (f : ι → MvPolynomial (Fin n) ℝ)
    (h : MvPolynomial (Fin n) ℝ) :
    fischerInner (fischerNormalOperator f h) h =
      ∑ i, fischerInner (fischerOperator n (f i) h) (fischerOperator n (f i) h) := by
  rw [fischerNormalOperator_apply, fischerInner_sum_left]
  exact Finset.sum_congr rfl fun i _ => fischerInner_mul_left_eq_fischerOperator _ _ _

/-- **The normalized coefficients are unique** [Fis18, (46), p. 39]: `∑ᵢ fᵢ fᵢ(∂) F = ∑ᵢ fᵢ fᵢ(∂) G`
forces `fᵢ(∂) F = fᵢ(∂) G` for every `i`. -/
theorem fischerOperator_eq_of_fischerNormalOperator_eq {f : ι → MvPolynomial (Fin n) ℝ}
    {F G : MvPolynomial (Fin n) ℝ} (h : fischerNormalOperator f F = fischerNormalOperator f G)
    (i : ι) : fischerOperator n (f i) F = fischerOperator n (f i) G := by
  have h0 : fischerNormalOperator f (F - G) = 0 := by rw [map_sub, h, sub_self]
  have hsum := fischerInner_fischerNormalOperator_self f (F - G)
  rw [h0, fischerInner_zero_left] at hsum
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => fischerInner_self_nonneg _).mp
    hsum.symm i (Finset.mem_univ i)
  rw [fischerInner_self_eq_zero_iff, map_sub, sub_eq_zero] at hi
  exact hi

/-- `R` maps into the ideal `(f₁, …, f_k)`. -/
theorem fischerNormalOperator_mem_span (f : ι → MvPolynomial (Fin n) ℝ)
    (h : MvPolynomial (Fin n) ℝ) : fischerNormalOperator f h ∈ Ideal.span (Set.range f) := by
  rw [fischerNormalOperator_apply]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- **`R` is injective on the ideal** [Fis18, p. 33]: `R M = 0` for `M ≡ 0 mod f₁, …, f_k` gives
`fᵢ(∂) M = 0` for all `i`, and so `M = 0`. -/
theorem eq_zero_of_mem_span_of_fischerNormalOperator_eq_zero {f : ι → MvPolynomial (Fin n) ℝ}
    {M : MvPolynomial (Fin n) ℝ} (hM : M ∈ Ideal.span (Set.range f))
    (h : fischerNormalOperator f M = 0) : M = 0 :=
  eq_zero_of_mem_span_of_forall_fischerOperator_eq_zero hM fun i => by
    simpa using fischerOperator_eq_of_fischerNormalOperator_eq (G := 0) (by rw [h, map_zero]) i

/-- For homogeneous forms, `R` preserves degree. -/
theorem isHomogeneous_fischerNormalOperator {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) {d : ℕ} {h : MvPolynomial (Fin n) ℝ}
    (hh : h.IsHomogeneous d) : (fischerNormalOperator f h).IsHomogeneous d := by
  rw [fischerNormalOperator_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  by_cases hd : d < deg i
  · rw [fischerOperator_eq_zero_of_lt (hf i) hh hd, mul_zero]
    exact isHomogeneous_zero _ _ _
  · simpa [Nat.add_sub_cancel' (not_lt.mp hd)] using (hf i).mul ((hf i).fischerOperator hh)

/-- **`R` is a bijection of the ideal's part in an invariant finite-dimensional space onto
itself** [Fis18, p. 40, after (47)]: for a finite-dimensional `P` with `R P ⊆ P` and `M` in the ideal
and in `P`, there is exactly one `F` in the ideal and in `P` with `R F = M`, since `R` is injective
on the ideal (`eq_zero_of_mem_span_of_fischerNormalOperator_eq_zero`). -/
theorem existsUnique_fischerNormalOperator_eq_of_mem {f : ι → MvPolynomial (Fin n) ℝ}
    (P : Submodule ℝ (MvPolynomial (Fin n) ℝ)) [FiniteDimensional ℝ P]
    (hP : ∀ x ∈ P, fischerNormalOperator f x ∈ P) {M : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ Ideal.span (Set.range f)) (hMP : M ∈ P) :
    ∃! F, F ∈ Ideal.span (Set.range f) ∧ F ∈ P ∧ fischerNormalOperator f F = M := by
  obtain ⟨S, hS⟩ : ∃ S : Submodule ℝ (MvPolynomial (Fin n) ℝ),
      S = (Ideal.span (Set.range f)).restrictScalars ℝ ⊓ P := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ S ↔ x ∈ Ideal.span (Set.range f) ∧ x ∈ P := fun x => by
    rw [hS, Submodule.mem_inf, Submodule.restrictScalars_mem]
  have : FiniteDimensional ℝ S := Submodule.finiteDimensional_of_le (S₂ := P) (hS ▸ inf_le_right)
  have hmaps : ∀ x ∈ S, fischerNormalOperator f x ∈ S := fun x hx =>
    (hmem _).mpr ⟨fischerNormalOperator_mem_span f x, hP x ((hmem x).mp hx).2⟩
  obtain ⟨T, hT⟩ : ∃ T : S →ₗ[ℝ] S, T = (fischerNormalOperator f).restrict hmaps := ⟨_, rfl⟩
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    have h := congrArg Subtype.val hx
    rw [hT, LinearMap.coe_restrict_apply] at h
    exact eq_zero_of_mem_span_of_fischerNormalOperator_eq_zero ((hmem x).mp x.2).1 h
  obtain ⟨F, hF⟩ := LinearMap.injective_iff_surjective.mp hTinj ⟨M, (hmem M).mpr ⟨hM, hMP⟩⟩
  have hFv : fischerNormalOperator f F = M := by
    have h := congrArg Subtype.val hF
    rwa [hT, LinearMap.coe_restrict_apply] at h
  refine ⟨F, ⟨((hmem F).mp F.2).1, ((hmem F).mp F.2).2, hFv⟩, fun G ⟨hG, hGP, hGv⟩ => ?_⟩
  have h := hTinj (a₁ := ⟨G, (hmem G).mpr ⟨hG, hGP⟩⟩) (a₂ := F) (by
    apply Subtype.ext
    rw [hT, LinearMap.coe_restrict_apply, LinearMap.coe_restrict_apply, hGv, hFv])
  exact congrArg Subtype.val h

/-- **`R` is a bijection of each degree of the ideal onto itself** [Fis18, p. 40, after (47)]:
for `M ∈ (f₁, …, f_k)` homogeneous of degree `d` there is exactly one `F` in the ideal, homogeneous
of degree `d`, with `R F = M`; `existsUnique_fischerNormalOperator_eq_of_mem` on `P_d`. -/
theorem existsUnique_fischerNormalOperator_eq_of_isHomogeneous {f : ι → MvPolynomial (Fin n) ℝ}
    {deg : ι → ℕ} (hf : ∀ i, (f i).IsHomogeneous (deg i)) {d : ℕ} {M : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ Ideal.span (Set.range f)) (hMd : M.IsHomogeneous d) :
    ∃! F, F ∈ Ideal.span (Set.range f) ∧ F.IsHomogeneous d ∧ fischerNormalOperator f F = M := by
  simpa only [mem_homogeneousSubmodule] using existsUnique_fischerNormalOperator_eq_of_mem
    (homogeneousSubmodule (Fin n) ℝ d) (fun x hx => (mem_homogeneousSubmodule _ _).mpr
      (isHomogeneous_fischerNormalOperator hf ((mem_homogeneousSubmodule _ _).mp hx))) hM
    ((mem_homogeneousSubmodule _ _).mpr hMd)

/-- **Fischer's normalized representation** [Fis18, Einleitung I, Satz, p. 3; (46), p. 39]: for forms
`f₁, …, f_k`, every `M` in the ideal `(f₁, …, f_k)` is `∑ᵢ fᵢ Nᵢ` with `Nᵢ = fᵢ(∂) F` for one and the
same `F`, and the `Nᵢ` are unique (`fischerOperator_eq_of_fischerNormalOperator_eq`). -/
theorem exists_fischerNormalOperator_eq {f : ι → MvPolynomial (Fin n) ℝ} {deg : ι → ℕ}
    (hf : ∀ i, (f i).IsHomogeneous (deg i)) {M : MvPolynomial (Fin n) ℝ}
    (hM : M ∈ Ideal.span (Set.range f)) : ∃ F, fischerNormalOperator f F = M := by
  classical
  obtain ⟨c, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).mp hM
  suffices h : ∀ i (e : ℕ), homogeneousComponent e (c i) * f i ∈
      LinearMap.range (fischerNormalOperator f) by
    have hsum : ∑ i, c i * f i =
        ∑ i, ∑ e ∈ Finset.range ((c i).totalDegree + 1), homogeneousComponent e (c i) * f i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul, sum_homogeneousComponent]
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun e _ => h i e
  intro i e
  obtain ⟨F, ⟨-, -, hF⟩, -⟩ := existsUnique_fischerNormalOperator_eq_of_isHomogeneous hf
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    ((homogeneousComponent_isHomogeneous e (c i)).mul (hf i))
  exact ⟨F, hF⟩

/-! ### The special cases of [Fis18, Satz 23, eq. (58), p. 47] -/

/-- **The Euler operator `E = ∑ᵢ xᵢ ∂ᵢ` is self-adjoint** for the Fischer form, a case of
[Fis18, Satz 23, eq. (58), p. 47]. -/
theorem fischerInner_euler_left (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner (∑ i, X i * pderiv i p) q = fischerInner p (∑ i, X i * pderiv i q) := by
  rw [fischerInner_sum_left, fischerInner_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fischerInner_X_mul, fischerInner_comm p, fischerInner_X_mul, fischerInner_comm]

/-- **The angular operators `Lᵢⱼ = xᵢ ∂ⱼ − xⱼ ∂ᵢ` are skew-adjoint** for the Fischer form, a case of
[Fis18, Satz 23, eq. (58), p. 47]. -/
theorem fischerInner_angular_left (i j : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner (X i * pderiv j p - X j * pderiv i p) q =
      -fischerInner p (X i * pderiv j q - X j * pderiv i q) := by
  have hsubl : ∀ a b c : MvPolynomial (Fin n) ℝ,
      fischerInner (a - b) c = fischerInner a c - fischerInner b c := fun a b c => by
    rw [sub_eq_add_neg, fischerInner_add_left, ← neg_one_smul ℝ b, fischerInner_smul_left]
    ring
  have hsubr : ∀ a b c : MvPolynomial (Fin n) ℝ,
      fischerInner a (b - c) = fischerInner a b - fischerInner a c := fun a b c => by
    rw [fischerInner_comm, hsubl, fischerInner_comm b, fischerInner_comm c]
  rw [hsubl, hsubr, fischerInner_X_mul, fischerInner_X_mul, fischerInner_comm p,
    fischerInner_comm p, fischerInner_X_mul, fischerInner_X_mul, fischerInner_comm (pderiv j q),
    fischerInner_comm (pderiv i q)]
  ring

end Normalized

end CliffordAnalysis
