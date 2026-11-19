/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerHarmonicUnique
public import Mathlib.LinearAlgebra.Complex.Module
public import ClassicalAnalysis.PotentialTheory.HarmonicPolynomial

/-!
# The scalar harmonic Fischer decomposition

For `0 < n`, every homogeneous real polynomial of degree `d` in `n` variables
splits as

`P = ∑_{j ≤ d/2} |x|^(2j) H_{d - 2j}`,

with each `H_{d-2j}` harmonic and homogeneous of degree `d - 2j`, and the
components are unique.

The hypothesis `0 < n` is necessary for uniqueness, not decoration: at `n = 0`
the squared radius and the Laplacian are both the empty sum, so every
polynomial is harmonic and `|x|^(2j)` vanishes for `j ≥ 1`, leaving the
components above degree `0` completely undetermined.  Existence survives at
`n = 0`; uniqueness does not.  This is the classical (scalar-valued) Fischer
decomposition; the statements here are phrased entirely in terms of
`MvPolynomial (Fin n) ℝ`, `MvPolynomial.homogeneousSubmodule` and the formal
Laplacian `scalarLaplacian = ∑ i, (pderiv i)²`, with the squared radius
represented by the scalar polynomial `∑ i, X i ^ 2`.  These are, by definition, the real case of
the field-generic layer of `ClassicalAnalysis/PotentialTheory/HarmonicPolynomial.lean`
(`scalarLaplacian_eq_polyLaplacian`, `scalarRadiusSq_eq_polyRadiusSq`,
`scalarHarmonicSubmodule_eq_harmonicSubmodule`).

Existence and uniqueness of the expansion (`exists_scalarHarmonicFischer_decomposition`,
`scalarHarmonicFischer_expansion_unique`) are the real case of the generic
`ClassicalAnalysis.exists_harmonic_expansion` and `ClassicalAnalysis.harmonic_expansion_unique`.
The canonical components `scalarHarmonicFischerComponent`, with their reconstruction identity valid
for every polynomial, specialize the Clifford-valued development of
`CliffordAnalysis.Polynomial.FischerHarmonicUnique` along the embedding
`p ↦ 1 ⊗ p`.  That transfer is driven by a *retraction*

`polynomialScalarPart : CliffordPolynomial n →ₗ[ℝ] MvPolynomial (Fin n) ℝ`

obtained by taking the `∅`-coordinate in the canonical Clifford basis of
`CliffordAnalysis.Euclidean.Basis`.  That retraction intertwines every operator
used by the Fischer machinery — the Laplacian, multiplication by `|x|²`, and the
homogeneous gradings — so the Clifford statements convert into scalar ones
without recomputing the Fischer components of `1 ⊗ p`.

The final section shows that the harmonic submodules appearing in the
decomposition are not the zero module: `scalarHarmonicSubmodule n k ≠ ⊥` for
`k ≤ n` (with the explicit witness `scalarSquarefreeMonomial`) and, without any
bound on `k`, whenever `1 < n`.  Both are non-vanishing statements; the dimension formula
for `H_k` is `finrank_scalarHarmonic_closedForm_of_two_le` in `Scalar/HarmonicDimension.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### The scalar Laplacian -/

/-- The formal Laplacian `∑ i, ∂²/∂xᵢ²` on real multivariate polynomials:
`ClassicalAnalysis.polyLaplacian` over `ℝ`, reducibly, so its lemmas apply. -/
abbrev scalarLaplacian {n : ℕ} :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ClassicalAnalysis.polyLaplacian ℝ n

/-- Applying the formal Laplacian is summing the second partial derivatives.

Not a result: `scalarLaplacian` is *defined* as `∑ i, pderiv i ∘ pderiv i`, and the proof
only pushes the application through the finite sum of linear maps
(`LinearMap.sum_apply`).  What licenses calling this operator the Laplacian of the
Clifford theory is the pair `polynomialLaplacian_ofMvPolynomial` and
`polynomialScalarPart_polynomialLaplacian`, not this lemma. -/
theorem scalarLaplacian_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian p =
      ∑ i : Fin n, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) :=
  ClassicalAnalysis.polyLaplacian_apply p

open MvPolynomial in
/-- The Laplacian of `xᵢ P`: `Δ(xᵢ P) = 2 ∂ᵢ P + xᵢ Δ P`. -/
theorem scalarLaplacian_X_mul (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (X i * P) = 2 * pderiv i P + X i * scalarLaplacian P := by
  classical
  simp only [scalarLaplacian_apply, Derivation.leibniz, smul_eq_mul, map_add, pderiv_X,
    Pi.single_apply]
  simp only [Finset.mul_sum]
  rw [show 2 * pderiv i P = ∑ j : Fin n, if i = j then 2 * pderiv i P else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

/-- A real multivariate polynomial annihilated by the formal Laplacian. -/
def ScalarHarmonic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  scalarLaplacian p = 0

/-- The squared Euclidean radius `|x|² = ∑ᵢ xᵢ²` as a real polynomial:
`ClassicalAnalysis.polyRadiusSq` over `ℝ`, reducibly. -/
abbrev scalarRadiusSq (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ClassicalAnalysis.polyRadiusSq ℝ n

@[deprecated (since := "2026-11-18")] alias scalarRadiusSquared := scalarRadiusSq

/-- The real submodule of homogeneous harmonic scalar polynomials of degree `k`:
`ClassicalAnalysis.harmonicSubmodule` over `ℝ`, reducibly. -/
abbrev scalarHarmonicSubmodule (n k : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  ClassicalAnalysis.harmonicSubmodule ℝ n k

/-- Membership unfolding: `scalarHarmonicSubmodule n k` is `harmonicSubmodule ℝ n k`, the
intersection of the degree-`k` homogeneous submodule with `ker Δ`, and `ScalarHarmonic p` is
*defined* as `scalarLaplacian p = 0`, so the proof is `mem_harmonicSubmodule`. -/
@[simp]
theorem mem_scalarHarmonicSubmodule
    {n k : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p ∈ scalarHarmonicSubmodule n k ↔
      p.IsHomogeneous k ∧ ScalarHarmonic p :=
  ClassicalAnalysis.mem_harmonicSubmodule

/-! ### The field-generic layer at `𝕜 = ℝ` -/

/-- The scalar Laplacian is `ClassicalAnalysis.polyLaplacian` over `ℝ`. -/
theorem scalarLaplacian_eq_polyLaplacian {n : ℕ} :
    (scalarLaplacian : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) =
      ClassicalAnalysis.polyLaplacian ℝ n :=
  rfl

/-- `|x|²` is `ClassicalAnalysis.polyRadiusSq` over `ℝ`. -/
theorem scalarRadiusSq_eq_polyRadiusSq (n : ℕ) :
    scalarRadiusSq n = ClassicalAnalysis.polyRadiusSq ℝ n :=
  rfl

@[deprecated (since := "2026-11-18")]
alias scalarRadiusSquared_eq_polyRadiusSq := scalarRadiusSq_eq_polyRadiusSq

/-- The harmonic pieces are `ClassicalAnalysis.harmonicSubmodule` over `ℝ`. -/
theorem scalarHarmonicSubmodule_eq_harmonicSubmodule (n k : ℕ) :
    scalarHarmonicSubmodule n k = ClassicalAnalysis.harmonicSubmodule ℝ n k :=
  rfl

/-! ### The scalar retraction of the Clifford tensor model -/

/-- The scalar (grade-zero) coordinate of a Clifford number in the canonical
Clifford basis.  That basis is the Clifford-monomial basis, so this is the classical scalar
part `⟨·⟩₀`: see `cliffordScalarCoord_euclideanCliffordMonomial`. -/
def cliffordScalarCoord (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] ℝ :=
  (euclideanCliffordBasis n).coord ∅

/-- **`cliffordScalarCoord` is the classical scalar part `⟨·⟩₀`.**  It is `1` on `e_∅ = 1`
and `0` on every other Clifford monomial `e_S`, which is the classical definition of the scalar
part; since the monomials form a basis (`euclideanCliffordBasis_eq_monomial`), these values
determine the functional, so it is not one arbitrary unital functional among many. -/
theorem cliffordScalarCoord_euclideanCliffordMonomial (n : ℕ) (s : Finset (Fin n)) :
    cliffordScalarCoord n (euclideanCliffordMonomial n s) = if s = ∅ then 1 else 0 := by
  classical
  rw [← euclideanCliffordBasis_eq_monomial, cliffordScalarCoord, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

@[simp]
theorem cliffordScalarCoord_one (n : ℕ) :
    cliffordScalarCoord n 1 = 1 := by
  classical
  have h : (1 : EuclideanCliffordAlgebra n) = euclideanCliffordBasis n ∅ :=
    (euclideanCliffordBasis_empty n).symm
  rw [cliffordScalarCoord, h, Module.Basis.coord_apply,
    Module.Basis.repr_self]
  simp

/-- Extract the scalar part of a Clifford-valued polynomial: apply the
grade-zero Clifford coordinate to the coefficient tensor factor. -/
def polynomialScalarPart (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  TensorProduct.lift
    ((cliffordScalarCoord n).smulRight
      (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ))

/-- Value of the scalar retraction on a pure tensor.  True by `rfl`:
`polynomialScalarPart` is *defined* as the `TensorProduct.lift` of exactly this
assignment.  The earned statement about the retraction is
`polynomialScalarPart_ofMvPolynomial`, which consumes `cliffordScalarCoord_one`. -/
@[simp]
theorem polynomialScalarPart_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialScalarPart n (CliffordPolynomial.tmul a p) =
      cliffordScalarCoord n a • p :=
  rfl

@[simp]
theorem polynomialScalarPart_ofMvPolynomial
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    polynomialScalarPart n (CliffordPolynomial.ofMvPolynomial p) = p := by
  rw [CliffordPolynomial.ofMvPolynomial, polynomialScalarPart_tmul,
    cliffordScalarCoord_one, one_smul]

/-- The scalar embedding `p ↦ 1 ⊗ p` as an `ℝ`-linear map. -/
def ofMvPolynomialLinearMap (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n :=
  TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ) 1

/-- The bundled and unbundled scalar embeddings agree, by `rfl`: both are `p ↦ 1 ⊗ p`.
A coercion lemma. -/
@[simp]
theorem ofMvPolynomialLinearMap_apply
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ofMvPolynomialLinearMap n p = CliffordPolynomial.ofMvPolynomial p :=
  rfl

theorem ofMvPolynomial_sum
    {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin n) ℝ) :
    CliffordPolynomial.ofMvPolynomial (∑ i ∈ s, g i) =
      ∑ i ∈ s, CliffordPolynomial.ofMvPolynomial (g i) :=
  map_sum (ofMvPolynomialLinearMap n) g s

/-- The scalar embedding `p ↦ 1 ⊗ p` is injective: `polynomialScalarPart` is a
left inverse. -/
theorem ofMvPolynomial_injective (n : ℕ) :
    Function.Injective
      (CliffordPolynomial.ofMvPolynomial (n := n)) := by
  intro p q hpq
  have h := congrArg (polynomialScalarPart n) hpq
  simpa using h

/-! ### The retraction intertwines the Fischer operators -/

/-- Taking scalar parts turns the polynomial Laplacian into the scalar
Laplacian. -/
theorem polynomialScalarPart_polynomialLaplacian
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialScalarPart n (polynomialLaplacian f) =
      scalarLaplacian (polynomialScalarPart n f) := by
  classical
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polynomialLaplacian_eq_sum]
      have hterm : ∀ i : Fin n,
          polynomialPartialDerivative i
              (polynomialPartialDerivative i (CliffordPolynomial.tmul a p)) =
            CliffordPolynomial.tmul a
              (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
        intro i
        rw [polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), map_sum]
      simp_rw [polynomialScalarPart_tmul]
      rw [map_smul, scalarLaplacian_apply, Finset.smul_sum]
  | add x y hx hy =>
      rw [polynomialLaplacian_add, map_add, map_add, hx, hy]
      exact (map_add _ _ _).symm

/-- Taking scalar parts turns multiplication by `-X²` into multiplication by the
scalar polynomial `∑ i, xᵢ²`. -/
theorem polynomialScalarPart_polynomialRadiusSq
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialScalarPart n (polynomialRadiusSq f) =
      scalarRadiusSq n * polynomialScalarPart n f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polynomialRadiusSq_tmul, polynomialScalarPart_tmul,
        polynomialScalarPart_tmul]
      exact (mul_smul_comm _ _ _).symm
  | add x y hx hy =>
      have hmap : polynomialRadiusSq (x + y) =
          polynomialRadiusSq x + polynomialRadiusSq y := by
        change polynomialRadiusSqLinearMap (x + y) =
          polynomialRadiusSqLinearMap x + polynomialRadiusSqLinearMap y
        rw [map_add]
      rw [hmap, map_add, map_add, hx, hy, mul_add]

@[deprecated (since := "2026-11-18")]
alias polynomialScalarPart_polynomialRadiusSquared := polynomialScalarPart_polynomialRadiusSq

theorem polynomialScalarPart_polynomialRadiusPower
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialScalarPart n (polynomialRadiusPower j f) =
      scalarRadiusSq n ^ j * polynomialScalarPart n f := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [polynomialRadiusPower_succ,
        polynomialScalarPart_polynomialRadiusSq, ih, pow_succ,
        mul_comm (scalarRadiusSq n ^ j) (scalarRadiusSq n),
        mul_assoc]

/-- The scalar part of a homogeneous Clifford polynomial is homogeneous of the
same degree. -/
theorem polynomialScalarPart_mem_homogeneousSubmodule
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialScalarPart n f ∈
      MvPolynomial.homogeneousSubmodule (Fin n) ℝ k := by
  rcases hf with ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, polynomialScalarPart_tmul]
      exact (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k).smul_mem _ p.2
  | add x y hx hy =>
      rw [map_add, map_add]
      exact (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k).add_mem hx hy

/-! ### The embedding intertwines the Fischer operators -/

theorem polynomialLaplacian_ofMvPolynomial
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarLaplacian p) := by
  classical
  rw [polynomialLaplacian_eq_sum, scalarLaplacian_apply]
  have hterm : ∀ i : Fin n,
      polynomialPartialDerivative i
          (polynomialPartialDerivative i
            (CliffordPolynomial.ofMvPolynomial p)) =
        CliffordPolynomial.ofMvPolynomial
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
    intro i
    rw [polynomialPartialDerivative_ofMvPolynomial,
      polynomialPartialDerivative_ofMvPolynomial]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  exact (ofMvPolynomial_sum _ _).symm

/-- `1 ⊗ p` is harmonic exactly when `p` is. -/
theorem polynomialHarmonic_ofMvPolynomial_iff
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    PolynomialHarmonic (CliffordPolynomial.ofMvPolynomial p) ↔
      ScalarHarmonic p := by
  constructor
  · intro h
    have h' : CliffordPolynomial.ofMvPolynomial (scalarLaplacian p) =
        CliffordPolynomial.ofMvPolynomial (0 : MvPolynomial (Fin n) ℝ) := by
      rw [← polynomialLaplacian_ofMvPolynomial, h,
        CliffordPolynomial.ofMvPolynomial_zero]
    exact ofMvPolynomial_injective n h'
  · intro h
    unfold PolynomialHarmonic
    rw [polynomialLaplacian_ofMvPolynomial, h,
      CliffordPolynomial.ofMvPolynomial_zero]

theorem polynomialRadiusSq_ofMvPolynomial
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    polynomialRadiusSq (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarRadiusSq n * p) :=
  polynomialRadiusSq_tmul 1 p

@[deprecated (since := "2026-11-18")]
alias polynomialRadiusSquared_ofMvPolynomial := polynomialRadiusSq_ofMvPolynomial

theorem polynomialRadiusPower_ofMvPolynomial
    {n : ℕ} (j : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    polynomialRadiusPower j (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarRadiusSq n ^ j * p) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [polynomialRadiusPower_succ, ih, polynomialRadiusSq_ofMvPolynomial,
        pow_succ, mul_comm (scalarRadiusSq n ^ j) (scalarRadiusSq n),
        mul_assoc]

/-! ### The scalar harmonic Fischer components -/

/-- The `j`th harmonic Fischer component of a degree-`d` scalar polynomial. -/
def scalarHarmonicFischerComponent
    (n d j : ℕ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  polynomialScalarPart n
    (homogeneousHarmonicFischerComponent n d j
      (CliffordPolynomial.ofMvPolynomial p))

/-- The finite reconstruction identity
`p = ∑_{j ≤ d/2} (∑ i, xᵢ²)^j * Hⱼ p`.

Like its Clifford-valued counterpart this is a purely formal telescoping
identity: it holds for every `p` and every `d`.  The analytic content — that for
homogeneous `p` of degree `d` the component `Hⱼ p` is harmonic and homogeneous of
degree `d - 2j` — is
`scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule`. -/
theorem scalarHarmonicFischer_reconstruction
    {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p =
      ∑ j ∈ Finset.range (d / 2 + 1),
        scalarRadiusSq n ^ j * scalarHarmonicFischerComponent n d j p := by
  have hCliff :=
    homogeneousHarmonicFischer_reconstruction (n := n) (d := d)
      (CliffordPolynomial.ofMvPolynomial p)
  calc
    p = polynomialScalarPart n (CliffordPolynomial.ofMvPolynomial p) :=
        (polynomialScalarPart_ofMvPolynomial p).symm
    _ = polynomialScalarPart n
          (∑ j ∈ Finset.range (d / 2 + 1),
            polynomialRadiusPower j
              (homogeneousHarmonicFischerComponent n d j
                (CliffordPolynomial.ofMvPolynomial p))) :=
        congrArg (polynomialScalarPart n) hCliff
    _ = ∑ j ∈ Finset.range (d / 2 + 1),
          polynomialScalarPart n
            (polynomialRadiusPower j
              (homogeneousHarmonicFischerComponent n d j
                (CliffordPolynomial.ofMvPolynomial p))) :=
        map_sum _ _ _
    _ = ∑ j ∈ Finset.range (d / 2 + 1),
          scalarRadiusSq n ^ j *
            scalarHarmonicFischerComponent n d j p := by
        refine Finset.sum_congr rfl ?_
        intro j _
        exact polynomialScalarPart_polynomialRadiusPower j _

/-- For a degree-`d` homogeneous input, the `j`th scalar Fischer component is
homogeneous of degree `d - 2j` and harmonic. -/
theorem scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      scalarHarmonicFischerComponent n d j p ∈
        scalarHarmonicSubmodule n (d - 2 * j) := by
  intro j hj
  have hf : CliffordPolynomial.ofMvPolynomial p ∈
      homogeneousCliffordSubmodule n d :=
    CliffordPolynomial.ofMvPolynomial_mem_homogeneous hp
  have hcomp :=
    homogeneousHarmonicFischer_reconstruction_components hn hf j hj
  obtain ⟨hhom, hharm⟩ := (mem_homogeneousHarmonicSubmodule _).mp hcomp
  refine (mem_scalarHarmonicSubmodule _).mpr ⟨?_, ?_⟩
  · exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp
      (polynomialScalarPart_mem_homogeneousSubmodule hhom)
  · show scalarLaplacian
      (polynomialScalarPart n
        (homogeneousHarmonicFischerComponent n d j
          (CliffordPolynomial.ofMvPolynomial p))) = 0
    rw [← polynomialScalarPart_polynomialLaplacian, hharm, map_zero]

/-- **Scalar harmonic Fischer decomposition, existence.**  Every homogeneous real
polynomial of degree `d` in `n > 0` variables is a finite sum
`∑_{j ≤ d/2} |x|^(2j) Hⱼ` with each `Hⱼ` homogeneous of degree `d - 2j` and
harmonic.  The real case of `ClassicalAnalysis.exists_harmonic_expansion`, which needs no
`0 < n`; the hypothesis is kept in the statement. -/
theorem exists_scalarHarmonicFischer_decomposition
    {n d : ℕ} (_hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) :
    ∃ H : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ j ∈ Finset.range (d / 2 + 1),
          (H j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H j)) ∧
        p = ∑ j ∈ Finset.range (d / 2 + 1),
          scalarRadiusSq n ^ j * H j := by
  obtain ⟨H, hH, hsum⟩ := ClassicalAnalysis.exists_harmonic_expansion (𝕜 := ℝ)
    ((MvPolynomial.mem_homogeneousSubmodule d p).mpr hp)
  exact ⟨H, fun j hj => (mem_scalarHarmonicSubmodule _).mp (hH j hj), hsum⟩

/-- **Scalar harmonic Fischer decomposition, uniqueness.**  Two harmonic
expansions of the same degree agree term by term: the real case of
`ClassicalAnalysis.harmonic_expansion_unique`. -/
theorem scalarHarmonicFischer_expansion_unique
    {n d : ℕ} (hn : 0 < n) {H H' : ℕ → MvPolynomial (Fin n) ℝ}
    (hH : ∀ j ∈ Finset.range (d / 2 + 1),
      (H j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H j))
    (hH' : ∀ j ∈ Finset.range (d / 2 + 1),
      (H' j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H' j))
    (heq :
      (∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * H j) =
        ∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * H' j) :
    ∀ j ∈ Finset.range (d / 2 + 1), H j = H' j :=
  ClassicalAnalysis.harmonic_expansion_unique (𝕜 := ℝ) hn
    (fun j hj => (mem_scalarHarmonicSubmodule _).mpr (hH j hj))
    (fun j hj => (mem_scalarHarmonicSubmodule _).mpr (hH' j hj)) heq

/-- The canonical components are the unique harmonic Fischer coefficients. -/
theorem scalarHarmonicFischer_components_unique
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d)
    {H : ℕ → MvPolynomial (Fin n) ℝ}
    (hH : ∀ j ∈ Finset.range (d / 2 + 1),
      (H j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H j))
    (hexp : p = ∑ j ∈ Finset.range (d / 2 + 1),
      scalarRadiusSq n ^ j * H j) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      H j = scalarHarmonicFischerComponent n d j p := by
  refine scalarHarmonicFischer_expansion_unique hn hH
    (fun j hj => (mem_scalarHarmonicSubmodule _).mp
      (scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule hn hp j hj)) ?_
  exact hexp.symm.trans (scalarHarmonicFischer_reconstruction p)

/-- **The Clifford Fischer components of a scalar input are scalar**: for homogeneous `p` of
degree `d` and `0 < n`, the `j`th harmonic Fischer component of `1 ⊗ p` is `1 ⊗ Hⱼ p`.  So
`scalarHarmonicFischerComponent`, defined as the scalar part of the Clifford component, loses
nothing: the other Clifford coordinates of that component are zero.  Proved by Clifford-valued
uniqueness (`homogeneousHarmonicFischer_expansion_unique`), with the lifted scalar expansion as
the second candidate. -/
theorem homogeneousHarmonicFischerComponent_ofMvPolynomial
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      homogeneousHarmonicFischerComponent n d j (CliffordPolynomial.ofMvPolynomial p) =
        CliffordPolynomial.ofMvPolynomial (scalarHarmonicFischerComponent n d j p) := by
  have hf : CliffordPolynomial.ofMvPolynomial p ∈ homogeneousCliffordSubmodule n d :=
    CliffordPolynomial.ofMvPolynomial_mem_homogeneous hp
  refine homogeneousHarmonicFischer_expansion_unique hn
    (homogeneousHarmonicFischer_reconstruction_components hn hf)
    (fun j hj => ?_) ?_
  · obtain ⟨hhom, hharm⟩ := (mem_scalarHarmonicSubmodule _).mp
      (scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule hn hp j hj)
    exact (mem_homogeneousHarmonicSubmodule _).mpr
      ⟨CliffordPolynomial.ofMvPolynomial_mem_homogeneous hhom,
        (polynomialHarmonic_ofMvPolynomial_iff _).mpr hharm⟩
  · rw [← homogeneousHarmonicFischer_reconstruction]
    conv_lhs => rw [scalarHarmonicFischer_reconstruction (d := d) p]
    rw [ofMvPolynomial_sum]
    exact Finset.sum_congr rfl fun j _ => (polynomialRadiusPower_ofMvPolynomial j _).symm

/-! ### The decomposition is trivial on harmonic input

The operator is a projection onto the harmonic part, so it must act as the
identity on something already harmonic.  Nothing above says so: every statement
in this section is satisfied by the assignment `H₀ = p`, `Hⱼ = 0` whenever `p`
is harmonic, which is precisely why that assignment needs to be pinned to the
canonical components rather than merely shown to be *a* solution. -/

/-- **The Fischer decomposition of a harmonic polynomial is trivial**: the
leading component is the polynomial itself and every lower component vanishes.

This is the normalization property of `scalarHarmonicFischerComponent` — it acts
as the identity on `ScalarHarmonic` polynomials.  It follows from uniqueness
applied to the assignment `H j = if j = 0 then p else 0`, which satisfies the
degree and harmonicity hypotheses trivially and reconstructs `p` because the
radius factor appears to the power `0`. -/
theorem scalarHarmonicFischerComponent_of_harmonic
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hharm : ScalarHarmonic p) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      scalarHarmonicFischerComponent n d j p = if j = 0 then p else 0 := by
  have hcomp :
      ∀ j ∈ Finset.range (d / 2 + 1),
        (fun k => if k = 0 then p else 0) j =
          scalarHarmonicFischerComponent n d j p := by
    refine scalarHarmonicFischer_components_unique hn hp ?_ ?_
    · intro j _
      rcases j with _ | j
      · simpa using ⟨hp, hharm⟩
      · refine ⟨?_, ?_⟩
        · simpa using MvPolynomial.isHomogeneous_zero _ _ _
        · show scalarLaplacian _ = 0
          simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  exact fun j hj => (hcomp j hj).symm

/-! ### The harmonic submodules are non-trivial

Everything above is consistent with `scalarHarmonicSubmodule n k = ⊥` for every
`k`, which would make the decomposition a statement about the zero module.  This
section rules that out, by two independent arguments.

The first is constructive and covers `k ≤ n`: the squarefree monomial
`x₀x₁⋯x_{k-1}` is harmonic, because a second derivative in any one variable kills
a monomial in which that variable occurs at most once.

The second covers **every** degree `k`, at the cost of needing `1 < n` and of
being non-constructive: it takes the degree-`k` Fischer component of `x₀^k` and
shows it cannot vanish, by evaluating along a complex null direction
`(1, i, 0, …, 0)` on which `∑ᵢ xᵢ²` vanishes but `x₀^k` does not.  This is the
usual reason `(x₀ + i x₁)^k` is harmonic, used here only to certify
non-vanishing.

**Which degrees are covered.**  Together the two results give
`scalarHarmonicSubmodule n k ≠ ⊥` whenever `k ≤ n` or `1 < n`.  The uncovered
cases are therefore `n = 1` with `k ≥ 2`, and `n = 0` with `k ≥ 1`.  Nothing is
missing in either: for `n = 1` the Laplacian is `d²/dx²`, so a homogeneous
harmonic polynomial of degree `k ≥ 2` in one variable really is `0`; and for
`n = 0` the only polynomials are the constants, so the homogeneous submodule of
any degree `k ≥ 1` is already `⊥` before harmonicity is imposed.  So `1 < n` in
`scalarHarmonicSubmodule_ne_bot` is necessary rather than decorative.
(The sharpness claim is formalized in `Scalar/HarmonicDimension.lean`, where the
dimension formula makes it a count: `scalarHarmonicSubmodule_one_eq_bot`,
`scalarHarmonicSubmodule_zero_eq_bot`.)

Note that this is still a *non-vanishing* statement, not a dimension theorem.
The dimension theorem `dim H_k = C(n+k−1, k) − C(n+k−3, k−2)` is
`finrank_scalarHarmonic_closedForm_of_two_le` in `Scalar/HarmonicDimension.lean`,
and the spherical harmonics it counts are in `Spherical/Harmonics.lean`; both
are downstream of this file. -/

/-- The exponent vector of the squarefree monomial `x₀x₁⋯x_{k-1}`: the indicator
of the first `k` coordinates. -/
def scalarSquarefreeExponent (n k : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if (i : ℕ) < k then 1 else 0

/-- Value of the squarefree exponent vector at a coordinate; true by `rfl`, since
`Finsupp.equivFunOnFinite.symm` only repackages the function. -/
private theorem scalarSquarefreeExponent_apply (n k : ℕ) (i : Fin n) :
    scalarSquarefreeExponent n k i = if (i : ℕ) < k then 1 else 0 :=
  rfl

private theorem scalarSquarefreeExponent_le_one (n k : ℕ) (i : Fin n) :
    scalarSquarefreeExponent n k i ≤ 1 := by
  rw [scalarSquarefreeExponent_apply]
  split <;> simp

private theorem scalarSquarefreeExponent_degree {n k : ℕ} (hk : k ≤ n) :
    (scalarSquarefreeExponent n k).degree = k := by
  rw [Finsupp.degree_eq_sum]
  simp only [scalarSquarefreeExponent_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0) n]
  have hfilter : {x ∈ Finset.range n | x < k} = Finset.range k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hfilter]

/-- The squarefree monomial `x₀x₁⋯x_{k-1}` in `n` variables.  For `k ≤ n` this is
a nonzero harmonic polynomial, homogeneous of degree `k`. -/
def scalarSquarefreeMonomial (n k : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.monomial (scalarSquarefreeExponent n k) 1

theorem scalarSquarefreeMonomial_ne_zero (n k : ℕ) :
    scalarSquarefreeMonomial n k ≠ 0 := by
  rw [scalarSquarefreeMonomial, Ne, MvPolynomial.monomial_eq_zero]
  exact one_ne_zero

/-- A monomial in which every variable occurs at most once is harmonic: the
second derivative in `xᵢ` either differentiates a variable that is absent, or
differentiates it twice. -/
theorem scalarHarmonic_scalarSquarefreeMonomial (n k : ℕ) :
    ScalarHarmonic (scalarSquarefreeMonomial n k) := by
  rw [ScalarHarmonic, scalarSquarefreeMonomial, scalarLaplacian_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
    MvPolynomial.monomial_eq_zero]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (scalarSquarefreeExponent_le_one n k i) with h0 | h1
  · simp [h0]
  · simp [Finsupp.tsub_apply, h1]

theorem scalarSquarefreeMonomial_mem_scalarHarmonicSubmodule {n k : ℕ} (hk : k ≤ n) :
    scalarSquarefreeMonomial n k ∈ scalarHarmonicSubmodule n k :=
  (mem_scalarHarmonicSubmodule _).mpr
    ⟨MvPolynomial.isHomogeneous_monomial _ (scalarSquarefreeExponent_degree hk),
      scalarHarmonic_scalarSquarefreeMonomial n k⟩

/-- **The harmonic submodule is non-trivial in every degree at most `n`**, with an
explicit witness: the squarefree monomial `x₀x₁⋯x_{k-1}`.

This is the constructive half of the non-triviality statement; for `1 < n` the
restriction `k ≤ n` is removed by `scalarHarmonicSubmodule_ne_bot`. -/
theorem scalarHarmonicSubmodule_ne_bot_of_le {n k : ℕ} (hk : k ≤ n) :
    scalarHarmonicSubmodule n k ≠ ⊥ := fun hbot =>
  scalarSquarefreeMonomial_ne_zero n k
    (Submodule.mem_bot ℝ |>.mp
      (hbot ▸ scalarSquarefreeMonomial_mem_scalarHarmonicSubmodule hk))

/-- **The harmonic submodule is non-trivial in every degree, for `1 < n`.**  Hence
the scalar Fischer decomposition is not a statement about zero modules: each
summand `|x|^{2j} H_{d-2j}` has a nonzero space of harmonic coefficients
available to it.

The witness is the degree-`k` Fischer component of `x₀^k`.  If it vanished, then
`x₀^k` would be divisible by `∑ᵢ xᵢ²` in `MvPolynomial (Fin n) ℝ`; evaluating
both sides at the complex point `(1, i, 0, …, 0)`, where `∑ᵢ xᵢ²` vanishes and
`x₀^k` takes the value `1`, gives `1 = 0`.  Two variables are needed for such a
null direction to exist, which is exactly the hypothesis `1 < n`, and that
hypothesis cannot be dropped: see the section introduction. -/
theorem scalarHarmonicSubmodule_ne_bot {n k : ℕ} (hn : 1 < n) :
    scalarHarmonicSubmodule n k ≠ ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- A complex null direction for the quadratic form `∑ᵢ xᵢ²`.
  set v : Fin (m + 2) → ℂ := Fin.cons 1 (Fin.cons Complex.I fun _ => 0) with hv
  have hR : MvPolynomial.aeval v (scalarRadiusSq (m + 2)) = 0 := by
    simp only [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, map_sum, map_pow, MvPolynomial.aeval_X]
    simp [hv, Fin.sum_univ_succ, Complex.I_sq]
  set p : MvPolynomial (Fin (m + 2)) ℝ := MvPolynomial.X 0 ^ k with hp
  have hphom : p.IsHomogeneous k := MvPolynomial.isHomogeneous_X_pow _ _
  have hpval : MvPolynomial.aeval v p = 1 := by simp [hp, hv]
  set H := scalarHarmonicFischerComponent (m + 2) k 0 p with hH
  have hHmem : H ∈ scalarHarmonicSubmodule (m + 2) k := by
    have := scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule
      (n := m + 2) (d := k) (by omega) hphom 0 (by simp)
    simpa using this
  intro hbot
  have hHzero : H = 0 := by
    rw [hbot, Submodule.mem_bot] at hHmem
    exact hHmem
  -- The reconstruction of `p`, with the vanishing `j = 0` term peeled off.
  have hrec := scalarHarmonicFischer_reconstruction (n := m + 2) (d := k) p
  rw [Finset.sum_range_succ'] at hrec
  rw [pow_zero, one_mul, ← hH, hHzero, add_zero] at hrec
  -- Every surviving term carries a positive power of the null form.
  have hcontra : (1 : ℂ) = 0 :=
    calc (1 : ℂ) = MvPolynomial.aeval v p := hpval.symm
      _ = MvPolynomial.aeval v
            (∑ j ∈ Finset.range (k / 2), scalarRadiusSq (m + 2) ^ (j + 1) *
              scalarHarmonicFischerComponent (m + 2) k (j + 1) p) := by rw [← hrec]
      _ = 0 := by
            rw [map_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [map_mul, map_pow, hR, zero_pow (Nat.succ_ne_zero j), zero_mul]
  exact one_ne_zero hcontra

end CliffordAnalysis
