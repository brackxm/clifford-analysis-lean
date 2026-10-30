/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockFueterTwoBlockIdentification
public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterPolynomialIdentification
public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicProducts
public import CliffordAnalysis.Spherical.Polyaxial.SeparatelyMonogenicDimension

/-!
# `N` blocks: the separately monogenic Clifford polynomials `M⁺_{(k)}`

[DSS92, II.2.2, p. 232; II.3.3, Theorem 3.3.1, p. 245]: for `ℝ^m = ℝ^{m₀} × ⋯ × ℝ^{m_{N−1}}`,
`M⁺_{(k)}` is the space of polynomials monogenic in each block `x_j` and homogeneous of degree
`k_j` in it. `Polyaxial/Block/BlockFueterMultisetBasis.lean` gives the function form
`polySepHomogeneousMonogenic` with the basis `V_{(α)} e_A`, and
`Polynomial/SeparatelyMonogenic.lean` the Clifford-polynomial form for two blocks. This file
defines the Clifford-polynomial form for `N` blocks and compares the two through realization.

* `polyFlattenEquiv_comp_polyIndex`, `polyFlattenEquiv_update_of_notMem`,
  `update_polyFlattenEquiv` — coordinate lines through a flattened point.
* `polyMultihomogeneousSubmodule m k` — `E_{x_j} P = k_j P` for all `j`;
  `polySepMonogenicSubmodule m k` — moreover `∂_{x_j} P = 0` for all `j`, the space `M⁺_{(k)}`;
  `polyMultihomogeneousSubmodule_eq_span` — spanned by the `e_S x^u` of block degrees `(k)`, the
  `N`-block form of `bihomogeneousSubmodule_eq_span`.
* `isDiagPoly_realize_polyFlatten` — slices of a multihomogeneous `P♯` are homogeneous;
  `realize_blockDirac_polyBlock`, `coord_realize_blockEuler_polyBlock` — `(∂_{x_j} P)♯` and
  `(E_{x_j} P)♯` through the partial derivatives of the slices.
* `isSepDiagPoly_polyRealize`, `mem_polySepMonogenicSubmodule_of_isSepDiagPoly`,
  `mem_polySepMonogenicSubmodule_iff_isSepDiagPoly` — `P ∈ M⁺_{(k)}` iff its realization is an
  inner separately spherical monogenic of degree `(k)`;
  `polySepMonogenicRealize`, `polySepMonogenicRealize_injective` — realization as an injective
  linear map.
* `polyFueterSymPolynomial k q` — the Clifford polynomial `∏ⱼ ι_j(V_{α_j}) e_A`, the blocks'
  Fueter polynomials (`blockFueterSymPolynomial`, from
  `Harmonic/Polyaxial/BlockFueterPolynomialIdentification.lean`) embedded along their coordinates
  (`polyEmbed`); `polyRealize_polyFueterSymPolynomial` — it realizes to `V_{(α)}(x) e_A`;
  `polyFueterSymPolynomial_mem` — it lies in `M⁺_{(k)}`.
* `polySepMonogenicRealize_surjective`, `polySepMonogenicRealizeEquiv` — **the identification**:
  realization is a linear isomorphism of `M⁺_{(k)}` onto the inner separately spherical monogenic
  functions of degree `(k)`, onto because every such function is a combination of the
  `V_{(α)} e_A`.
* `polySepMonogenicFueterSymBasis` — **the basis `V_{(α)} e_A` of `M⁺_{(k)}`**;
  `polySepMonogenicFueterSymBasis_apply` — its vectors are the `polyFueterSymPolynomial k q`.
* `finrank_polySepMonogenicSubmodule` — **Lemma 4.1 for `N` blocks**:
  `dim M⁺_{(k)} = ∏ⱼ dim M⁺(a_j + 1; k_j)` [DSS92, II.4, Lemma 4.1, p. 254].
* `polyBlock_two_zero`, `polyBlock_two_one`, `polySepMonogenicSubmodule_two` — for two blocks,
  `polySepMonogenicSubmodule` is `separatelyMonogenicSubmodule` of `Polynomial/`.

## Deviations from the source

The blocks are `ℝ^{a_j+1}`. Values are in `Cl_{0,m}`, in coordinates for the function form.
The source states Lemma 4.1 for two blocks and proves it through the bihomogeneous Fischer
decomposition; here the `N`-block count comes from the basis `V_{(α)} e_A` of Theorem 3.3.1.
For `N = 2` the coordinates of `polyDim ![a + 1, b + 1]` and `(a + 1) + (b + 1)` agree
definitionally, and `polySepMonogenicSubmodule_two` states the equality of the two spaces.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

section Flatten

variable {N : ℕ} {m : Fin N → ℕ}

/-- `x_j` is the block `j` of the flattened point: `(flatten x) ∘ ι_j = x_j`. -/
theorem polyFlattenEquiv_comp_polyIndex (x : ∀ j, EuclideanPoint (m j)) (j : Fin N) :
    (fun r => polyFlattenEquiv m x (polyIndex m j r)) = x j :=
  funext fun r => polyFlattenEquiv_polyIndex m x j r

/-- Off the block `j`, the flattened point does not depend on `x_j`. -/
theorem polyFlattenEquiv_update_of_notMem (x : ∀ j, EuclideanPoint (m j)) (j : Fin N)
    (y : EuclideanPoint (m j)) {i : Fin (polyDim m)} (hi : i ∉ polyBlock m j) :
    polyFlattenEquiv m (Function.update x j y) i = polyFlattenEquiv m x i := by
  obtain ⟨j', r, rfl⟩ := exists_polyIndex_eq m i
  have hj : j' ≠ j := fun h => hi (mem_polyBlock.2 (by subst h; exact ⟨r, rfl⟩))
  rw [polyFlattenEquiv_polyIndex, polyFlattenEquiv_polyIndex, Function.update_of_ne hj]

/-- **Coordinate lines through a flattened point**:
`update (flatten x) (ι_j r) t = flatten (x with x_j := update x_j r t)`. -/
theorem update_polyFlattenEquiv (x : ∀ j, EuclideanPoint (m j)) (j : Fin N) (r : Fin (m j))
    (t : ℝ) :
    Function.update (polyFlattenEquiv m x) (polyIndex m j r) t =
      polyFlattenEquiv m (Function.update x j (Function.update (x j) r t)) := by
  funext i
  obtain ⟨j', r', rfl⟩ := exists_polyIndex_eq m i
  rw [polyFlattenEquiv_polyIndex]
  by_cases hj : j' = j
  · subst hj
    rw [Function.update_self]
    by_cases hr : r' = r
    · subst hr; simp
    · rw [Function.update_of_ne (fun h => hr (polyIndex_injective m j' h)),
        polyFlattenEquiv_polyIndex, Function.update_of_ne hr]
  · rw [Function.update_of_ne (fun h => hj (polyIndex_block_eq m h)),
      polyFlattenEquiv_polyIndex, Function.update_of_ne hj]

end Flatten

section Space

variable {N : ℕ} (m : Fin N → ℕ) (k : Fin N → ℕ)

/-- **The multihomogeneous Clifford polynomials of degree `(k)`** on `ℝ^m = ∏ⱼ ℝ^{m_j}`:
`E_{x_j} P = k_j P` for every block `j`, `E_{x_j}` the Euler operator of the block. -/
def polyMultihomogeneousSubmodule : Submodule ℝ (CliffordPolynomial (polyDim m)) :=
  ⨅ j, LinearMap.ker (blockEuler (polyBlock m j) - (k j : ℝ) • LinearMap.id)

/-- **The space `M⁺_{(k)}` of separately monogenic Clifford polynomials of degree `(k)`**
[DSS92, II.2.2, p. 232; II.3.3, p. 245]: `∂_{x_j} P = 0` and `E_{x_j} P = k_j P` for every
block `j`; for two blocks, `separatelyMonogenicSubmodule`. -/
def polySepMonogenicSubmodule : Submodule ℝ (CliffordPolynomial (polyDim m)) :=
  ⨅ j, (LinearMap.ker (blockDirac (polyBlock m j)) ⊓
    LinearMap.ker (blockEuler (polyBlock m j) - (k j : ℝ) • LinearMap.id))

variable {m k}

theorem mem_polyMultihomogeneousSubmodule {P : CliffordPolynomial (polyDim m)} :
    P ∈ polyMultihomogeneousSubmodule m k ↔
      ∀ j, blockEuler (polyBlock m j) P = (k j : ℝ) • P := by
  simp [polyMultihomogeneousSubmodule, sub_eq_zero]

theorem mem_polySepMonogenicSubmodule {P : CliffordPolynomial (polyDim m)} :
    P ∈ polySepMonogenicSubmodule m k ↔
      ∀ j, blockDirac (polyBlock m j) P = 0 ∧ blockEuler (polyBlock m j) P = (k j : ℝ) • P := by
  simp [polySepMonogenicSubmodule, sub_eq_zero]

theorem polySepMonogenicSubmodule_le :
    polySepMonogenicSubmodule m k ≤ polyMultihomogeneousSubmodule m k := fun _ hP =>
  mem_polyMultihomogeneousSubmodule.2 fun j => (mem_polySepMonogenicSubmodule.1 hP j).2

/-- The exponents of block degrees `(k)`. -/
def polyMultidegreeSet (m k : Fin N → ℕ) :
    Set (Finset (Fin (polyDim m)) × (Fin (polyDim m) →₀ ℕ)) :=
  {i | ∀ j, blockDegree (polyBlock m j) i.2 = k j}

/-- **The multihomogeneous polynomials are spanned by the monomials `e_S x^u` of block degrees
`(k)`**, the `N`-block form of `bihomogeneousSubmodule_eq_span`. -/
theorem polyMultihomogeneousSubmodule_eq_span :
    polyMultihomogeneousSubmodule m k =
      Submodule.span ℝ (cliffordMonomialBasis (polyDim m) '' polyMultidegreeSet m k) := by
  ext f
  rw [mem_polyMultihomogeneousSubmodule, Module.Basis.mem_span_image]
  constructor
  · intro h i hi j
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hi
    have e := congrArg (fun g => (cliffordMonomialBasis (polyDim m)).repr g i) (h j)
    simp only [repr_blockEuler, map_smul, Finsupp.smul_apply, smul_eq_mul] at e
    exact_mod_cast mul_right_cancel₀ hi e
  · intro h j
    refine (cliffordMonomialBasis (polyDim m)).ext_elem fun i => ?_
    simp only [repr_blockEuler, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hi : (cliffordMonomialBasis (polyDim m)).repr f i = 0
    · simp [hi]
    · have := h (Finsupp.mem_support_iff.2 hi) j
      simp [this]

end Space


section Realize

variable {N : ℕ} {m : Fin N → ℕ}

/-- The realization of `e_S x^u` at a flattened point, split off the block `j`:
`y^{u_j} · (the other blocks' factor) · e_S` with `y = x_j`. -/
theorem coord_realize_monomial_polyFlatten (S : Finset (Fin (polyDim m)))
    (u : Fin (polyDim m) →₀ ℕ) (x : ∀ j, EuclideanPoint (m j)) (j : Fin N)
    (y : EuclideanPoint (m j)) :
    euclideanCliffordCoordinateEquiv (polyDim m) (cliffordPolynomialRealize (polyDim m)
      (cliffordMonomialBasis (polyDim m) (S, u)) (polyFlattenEquiv m (Function.update x j y))) =
      (∏ r, y r ^ u (polyIndex m j r)) •
        ((∏ i ∈ (polyBlock m j)ᶜ, polyFlattenEquiv m x i ^ u i) •
          euclideanCliffordCoordinateEquiv (polyDim m) (euclideanCliffordBasis (polyDim m) S)) := by
  rw [cliffordMonomialBasis_apply, show euclideanCliffordBasis (polyDim m) S ⊗ₜ[ℝ]
      (MvPolynomial.monomial u 1 : MvPolynomial (Fin (polyDim m)) ℝ) =
      CliffordPolynomial.tmul (euclideanCliffordBasis (polyDim m) S) (MvPolynomial.monomial u 1)
      from rfl, cliffordPolynomialRealize_tmul, map_smul, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), smul_smul,
    ← Finset.prod_mul_prod_compl (polyBlock m j)]
  congr 2
  · rw [polyBlock, Finset.prod_map]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp [polyFlattenEquiv_polyIndex]
  · exact Finset.prod_congr rfl fun i hi =>
      by rw [polyFlattenEquiv_update_of_notMem x j y (Finset.mem_compl.1 hi)]

/-- **Slices of a multihomogeneous polynomial**: for `P` of block degrees `(k)`,
`y ↦ P♯(x with x_j := y)` is homogeneous of degree `k_j`. -/
theorem isDiagPoly_realize_polyFlatten {k : Fin N → ℕ} {P : CliffordPolynomial (polyDim m)}
    (hP : P ∈ polyMultihomogeneousSubmodule m k) (x : ∀ j, EuclideanPoint (m j)) (j : Fin N) :
    IsDiagPoly (k j) fun y => euclideanCliffordCoordinateEquiv (polyDim m)
      (cliffordPolynomialRealize (polyDim m) P (polyFlattenEquiv m (Function.update x j y))) := by
  rw [polyMultihomogeneousSubmodule_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨⟨S, u⟩, hu, rfl⟩ := hP
    simp only [coord_realize_monomial_polyFlatten]
    refine isDiagPoly_prod_pow_smul _ ?_ _
    rw [← hu j, blockDegree, polyBlock, Finset.sum_map]
    rfl
  | zero =>
    simp only [map_zero, Pi.zero_apply]
    exact IsDiagPoly.zero
  | add P Q _ _ hP hQ =>
    simp only [map_add, Pi.add_apply]
    exact hP.add hQ
  | smul c P _ hP =>
    simp only [map_smul, Pi.smul_apply]
    exact hP.smul c

/-- The slice of `P♯` through `x` in the block `j`. -/
abbrev polyRealizeSlice (P : CliffordPolynomial (polyDim m)) (x : ∀ j, EuclideanPoint (m j))
    (j : Fin N) (y : EuclideanPoint (m j)) : EuclideanCliffordCoordinates (polyDim m) :=
  euclideanCliffordCoordinateEquiv (polyDim m)
    (cliffordPolynomialRealize (polyDim m) P (polyFlattenEquiv m (Function.update x j y)))

/-- `∂_{(x_j)_r}` of the slice is `(∂_{ι_j r} P)♯`. -/
theorem coordPartial_polyRealizeSlice (P : CliffordPolynomial (polyDim m))
    (x : ∀ j, EuclideanPoint (m j)) (j : Fin N) (r : Fin (m j)) :
    coordPartial r (polyRealizeSlice P x j) (x j) =
      euclideanCliffordCoordinateEquiv (polyDim m) (cliffordPolynomialRealize (polyDim m)
        (polynomialPartialDerivative (polyIndex m j r) P) (polyFlattenEquiv m x)) := by
  refine (hasDerivAt_pi.2 fun s => ?_).deriv
  have h := cliffordPolynomialRealize_hasDerivAt_coordinate P (polyIndex m j r)
    (polyFlattenEquiv m x) s
  simp only [update_polyFlattenEquiv, polyFlattenEquiv_polyIndex] at h
  exact h

/-- The block Dirac operator, realized: `(∂_{x_j} P)♯(x) = ∑_r e_{ι_j r} ∂_{(x_j)_r} P♯`. -/
theorem realize_blockDirac_polyBlock (P : CliffordPolynomial (polyDim m))
    (x : ∀ j, EuclideanPoint (m j)) (j : Fin N) :
    cliffordPolynomialRealize (polyDim m) (blockDirac (polyBlock m j) P) (polyFlattenEquiv m x) =
      ∑ r, euclideanCliffordGenerator (polyIndex m j r) *
        (euclideanCliffordCoordinateEquiv (polyDim m)).symm
          (coordPartial r (polyRealizeSlice P x j) (x j)) := by
  rw [blockDirac_apply, map_sum, Finset.sum_apply, polyBlock, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coordPartial_polyRealizeSlice, LinearEquiv.symm_apply_apply,
    cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The block Euler operator, realized: `(E_{x_j} P)♯(x) = ∑_r (x_j)_r ∂_{(x_j)_r} P♯`. -/
theorem coord_realize_blockEuler_polyBlock (P : CliffordPolynomial (polyDim m))
    (x : ∀ j, EuclideanPoint (m j)) (j : Fin N) :
    euclideanCliffordCoordinateEquiv (polyDim m) (cliffordPolynomialRealize (polyDim m)
      (blockEuler (polyBlock m j) P) (polyFlattenEquiv m x)) =
      ∑ r, x j r • coordPartial r (polyRealizeSlice P x j) (x j) := by
  rw [blockEuler_apply, map_sum, Finset.sum_apply, map_sum, polyBlock, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coordPartial_polyRealizeSlice]
  simp only [Function.Embedding.coeFn_mk,
    cliffordPolynomialRealize_polynomialCoordinateMultiplication, map_smul,
    polyFlattenEquiv_polyIndex]

end Realize


section Identification

variable {N : ℕ} {a k : Fin N → ℕ}

/-- The realized polynomial on `ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}`: `x ↦ P♯(flatten x)`, in
coordinates of `Cl_{0,m}`. -/
def polyRealize (P : CliffordPolynomial (polyDim fun j => a j + 1))
    (x : ∀ j, EuclideanPoint (a j + 1)) : EuclideanCliffordCoordinates (polyDim fun j => a j + 1) :=
  euclideanCliffordCoordinateEquiv _
    (cliffordPolynomialRealize _ P (polyFlattenEquiv (fun j => a j + 1) x))

/-- The slices of `polyRealize P` are the `polyRealizeSlice`. -/
theorem polyRealize_update (P : CliffordPolynomial (polyDim fun j => a j + 1))
    (x : ∀ j, EuclideanPoint (a j + 1)) (j : Fin N) :
    (fun y => polyRealize P (Function.update x j y)) = polyRealizeSlice P x j :=
  rfl

/-- The block Dirac operator of a slice of `P♯` at `x_j` is `(∂_{x_j} P)♯(x)`. -/
theorem actDirac_polyRealizeSlice (P : CliffordPolynomial (polyDim fun j => a j + 1))
    (x : ∀ j, EuclideanPoint (a j + 1)) (j : Fin N) :
    actDirac (sourceBlockAction a j) (polyRealizeSlice P x j) (x j) =
      polyRealize (blockDirac (polyBlock (fun j => a j + 1) j) P) x := by
  rw [actDirac_polyBlockLeftAction, polyRealize, realize_blockDirac_polyBlock]

/-- **Realization maps `M⁺_{(k)}` into the inner separately spherical monogenics**: for `P` in
`polySepMonogenicSubmodule`, `x ↦ P♯(flatten x)` is, in each block `j`, homogeneous of degree
`k_j` and monogenic for the source's block action. -/
theorem isSepDiagPoly_polyRealize {P : CliffordPolynomial (polyDim fun j => a j + 1)}
    (hP : P ∈ polySepMonogenicSubmodule (fun j => a j + 1) k) :
    IsSepDiagPoly (sourceBlockAction a) k (polyRealize P) := by
  intro j x
  refine ⟨isDiagPoly_realize_polyFlatten (polySepMonogenicSubmodule_le hP) x j, fun y => ?_⟩
  have hx : (fun y' => polyRealize P (Function.update x j y')) =
      polyRealizeSlice P (Function.update x j y) j := by
    funext y'
    simp only [polyRealizeSlice, polyRealize, Function.update_idem]
  have hD := actDirac_polyRealizeSlice P (Function.update x j y) j
  rw [Function.update_self] at hD
  rw [hx, hD, ((mem_polySepMonogenicSubmodule.1 hP) j).1, polyRealize,
    map_zero, Pi.zero_apply, map_zero]

/-- A polynomial whose realization vanishes on all flattened points is zero. -/
theorem eq_zero_of_polyRealize_eq_zero {P : CliffordPolynomial (polyDim fun j => a j + 1)}
    (h : ∀ x, polyRealize P x = 0) : P = 0 := by
  refine cliffordPolynomialRealize_injective _ (funext fun w => ?_)
  obtain ⟨x, rfl⟩ := (polyFlattenEquiv (fun j => a j + 1)).surjective w
  have := h x
  rw [polyRealize, LinearEquiv.map_eq_zero_iff] at this
  rw [this, map_zero, Pi.zero_apply]

/-- **The converse**: if `x ↦ P♯(flatten x)` is an inner separately spherical monogenic of degree
`(k)`, then `P ∈ M⁺_{(k)}`. The block Dirac and Euler operators are read off the slices; Euler's
identity `D g(y) y = k g(y)` for the homogeneous slices gives `E_{x_j} P = k_j P`. -/
theorem mem_polySepMonogenicSubmodule_of_isSepDiagPoly
    {P : CliffordPolynomial (polyDim fun j => a j + 1)}
    (h : IsSepDiagPoly (sourceBlockAction a) k (polyRealize P)) :
    P ∈ polySepMonogenicSubmodule (fun j => a j + 1) k := by
  refine mem_polySepMonogenicSubmodule.2 fun j => ⟨?_, ?_⟩
  · refine eq_zero_of_polyRealize_eq_zero fun x => ?_
    rw [← actDirac_polyRealizeSlice, ← polyRealize_update]
    exact (h j x).2 (x j)
  · rw [← sub_eq_zero]
    refine eq_zero_of_polyRealize_eq_zero fun x => ?_
    have hd := (h j x).1
    rw [polyRealize_update] at hd
    have hdiff : DifferentiableAt ℝ (polyRealizeSlice P x j) (x j) :=
      (hd.contDiff (n := 1)).differentiable_one _
    rw [polyRealize, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, map_sub, map_smul,
      coord_realize_blockEuler_polyBlock]
    simp only [coordPartial_eq_fderiv hdiff, ← map_smul, ← map_sum]
    have hxj : (∑ r, x j r • standardBasisVector r) = x j := funext fun i => by
      simp [standardBasisVector, Pi.single_apply]
    rw [hxj, hd.fderiv_self, polyRealizeSlice, Function.update_eq_self, map_smul, sub_self]

/-- **Membership in `M⁺_{(k)}` is read off the realization.** -/
theorem mem_polySepMonogenicSubmodule_iff_isSepDiagPoly
    {P : CliffordPolynomial (polyDim fun j => a j + 1)} :
    P ∈ polySepMonogenicSubmodule (fun j => a j + 1) k ↔
      IsSepDiagPoly (sourceBlockAction a) k (polyRealize P) :=
  ⟨isSepDiagPoly_polyRealize, mem_polySepMonogenicSubmodule_of_isSepDiagPoly⟩

variable (a k) in
/-- Realization `P ↦ (x ↦ P♯(flatten x))` as a linear map from `M⁺_{(k)}` into the inner
separately spherical monogenic functions of degree `(k)`. -/
def polySepMonogenicRealize :
    polySepMonogenicSubmodule (fun j => a j + 1) k →ₗ[ℝ]
      polySepHomogeneousMonogenic (sourceBlockAction a) k where
  toFun P := ⟨polyRealize P.1, isSepDiagPoly_polyRealize P.2⟩
  map_add' _ _ := Subtype.ext (funext fun x => by
    simp only [polyRealize, Submodule.coe_add, map_add, Pi.add_apply])
  map_smul' _ _ := Subtype.ext (funext fun x => by
    simp only [polyRealize, Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply])

/-- The value of `polySepMonogenicRealize`. -/
theorem polySepMonogenicRealize_apply (P : polySepMonogenicSubmodule (fun j => a j + 1) k)
    (x : ∀ j, EuclideanPoint (a j + 1)) :
    (polySepMonogenicRealize a k P : (∀ j, EuclideanPoint (a j + 1)) → _) x =
      polyRealize P.1 x :=
  rfl

variable (a k) in
/-- **Realization is injective on `M⁺_{(k)}`**. -/
theorem polySepMonogenicRealize_injective :
    Function.Injective (polySepMonogenicRealize a k) := by
  intro P Q h
  refine Subtype.ext (sub_eq_zero.1 (eq_zero_of_polyRealize_eq_zero fun x => ?_))
  have := congrFun (congrArg Subtype.val h) x
  simp only [polySepMonogenicRealize_apply] at this
  rw [polyRealize, map_sub, Pi.sub_apply, map_sub]
  exact sub_eq_zero.2 this

end Identification


section Basis

variable {N : ℕ} {a k : Fin N → ℕ}

/-- Realization of a product of a list of Clifford polynomials. -/
theorem cliffordPolynomialRealize_list_prod {n : ℕ} (L : List (CliffordPolynomial n))
    (w : EuclideanPoint n) :
    cliffordPolynomialRealize n L.prod w =
      (L.map fun F => cliffordPolynomialRealize n F w).prod := by
  induction L with
  | nil =>
    rw [List.prod_nil, List.map_nil, List.prod_nil, Algebra.TensorProduct.one_def]
    change cliffordPolynomialRealize n (CliffordPolynomial.tmul 1 1) w = 1
    rw [cliffordPolynomialRealize_tmul, map_one, one_smul]
  | cons F L ih =>
    rw [List.prod_cons, cliffordPolynomialRealize_mul, ih, List.map_cons, List.prod_cons]

/-- The Clifford polynomial of one block realizing its Fueter polynomial `V_α`. -/
def blockFueterSymPolynomial (a k : ℕ) (α : Sym (Fin a) k) : CliffordPolynomial (a + 1) :=
  (homogeneousMonogenicFueterSymBasis a k (α, ∅)).1

/-- `blockFueterSymPolynomial a k α` realizes to `V_α`. -/
theorem cliffordPolynomialRealize_blockFueterSymPolynomial {a k : ℕ} (α : Sym (Fin a) k)
    (y : EuclideanPoint (a + 1)) :
    cliffordPolynomialRealize (a + 1) (blockFueterSymPolynomial a k α) y = blockFueterSym α y := by
  rw [blockFueterSymPolynomial, cliffordPolynomialRealize_homogeneousMonogenicFueterSymBasis,
    ← euclideanCliffordBasis_eq_monomial, euclideanCliffordBasis_empty, mul_one]

variable (k) in
/-- **The Clifford polynomial `V_{(α)} e_A`** of `N` blocks:
`∏ⱼ ι_j(V_{α_j}) · e_A`, the blocks' polynomials embedded along their coordinates. -/
def polyFueterSymPolynomial (q : (∀ j, Sym (Fin (a j)) (k j)) ×
    Finset (Fin (polyDim fun j => a j + 1))) : CliffordPolynomial (polyDim fun j => a j + 1) :=
  (List.ofFn fun j => polyEmbed (polyIndexEmb (fun j => a j + 1) j)
    (blockFueterSymPolynomial (a j) (k j) (q.1 j))).prod *
    CliffordPolynomial.tmul (euclideanCliffordMonomial _ q.2) 1

/-- `polyFueterSymPolynomial` realizes to `V_{(α)}(x) e_A`. -/
theorem polyRealize_polyFueterSymPolynomial (q : (∀ j, Sym (Fin (a j)) (k j)) ×
    Finset (Fin (polyDim fun j => a j + 1))) (x : ∀ j, EuclideanPoint (a j + 1)) :
    polyRealize (polyFueterSymPolynomial k q) x = euclideanCliffordCoordinateEquiv _
      (polyFueterMonomial (fun j => symWord (q.1 j)) x * euclideanCliffordMonomial _ q.2) := by
  rw [polyRealize, polyFueterSymPolynomial, cliffordPolynomialRealize_mul,
    cliffordPolynomialRealize_list_prod, cliffordPolynomialRealize_tmul, map_one, one_smul,
    List.map_ofFn]
  congr 2
  refine congrArg List.prod (List.ofFn_inj.2 (funext fun j => ?_))
  simp only [Function.comp_apply, cliffordPolynomialRealize_polyEmbed]
  rw [show (polyFlattenEquiv (fun j => a j + 1) x ∘ polyIndexEmb (fun j => a j + 1) j) = x j from
    polyFlattenEquiv_comp_polyIndex x j, cliffordPolynomialRealize_blockFueterSymPolynomial]
  rfl

/-- `polyFueterSymPolynomial k q` realizes to the basis vector `q` of
`polyCliffordFueterSymBasis`. -/
theorem polyRealize_polyFueterSymPolynomial_eq_basis (q : (∀ j, Sym (Fin (a j)) (k j)) ×
    Finset (Fin (polyDim fun j => a j + 1))) :
    polyRealize (polyFueterSymPolynomial k q) =
      (polyCliffordFueterSymBasis a k q : (∀ j, EuclideanPoint (a j + 1)) → _) := by
  rw [polyCliffordFueterSymBasis_apply]
  exact funext (polyRealize_polyFueterSymPolynomial q)

/-- `polyFueterSymPolynomial k q` lies in `M⁺_{(k)}`. -/
theorem polyFueterSymPolynomial_mem (q : (∀ j, Sym (Fin (a j)) (k j)) ×
    Finset (Fin (polyDim fun j => a j + 1))) :
    polyFueterSymPolynomial k q ∈ polySepMonogenicSubmodule (fun j => a j + 1) k := by
  rw [mem_polySepMonogenicSubmodule_iff_isSepDiagPoly,
    polyRealize_polyFueterSymPolynomial_eq_basis]
  exact (polyCliffordFueterSymBasis a k q).2

variable (a k) in
/-- **Realization is onto**: every inner separately spherical monogenic of degree `(k)` is the
realization of a polynomial in `M⁺_{(k)}`, a combination of the `polyFueterSymPolynomial`. -/
theorem polySepMonogenicRealize_surjective :
    Function.Surjective (polySepMonogenicRealize a k) := by
  intro F
  obtain ⟨P, hP⟩ : ∃ P : CliffordPolynomial (polyDim fun j => a j + 1),
      polyRealize P = (F : (∀ j, EuclideanPoint (a j + 1)) → _) := by
    refine ⟨∑ q, (polyCliffordFueterSymBasis a k).repr F q • polyFueterSymPolynomial k q, ?_⟩
    conv_rhs => rw [← (polyCliffordFueterSymBasis a k).sum_repr F]
    funext x
    simp only [polyRealize, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      Submodule.coe_sum, Submodule.coe_smul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← polyRealize_polyFueterSymPolynomial_eq_basis]
    rfl
  refine ⟨⟨P, mem_polySepMonogenicSubmodule_iff_isSepDiagPoly.2 (hP ▸ F.2)⟩, ?_⟩
  exact Subtype.ext hP

variable (a k) in
/-- **The identification for `N` blocks** [DSS92, II.3.3, Theorem 3.3.1, p. 245]: realization
is a linear isomorphism from the separately monogenic Clifford polynomials `M⁺_{(k)}` onto the
inner separately spherical monogenic functions of degree `(k)` with values in `Cl_{0,m}`. -/
def polySepMonogenicRealizeEquiv :
    polySepMonogenicSubmodule (fun j => a j + 1) k ≃ₗ[ℝ]
      polySepHomogeneousMonogenic (sourceBlockAction a) k :=
  LinearEquiv.ofBijective (polySepMonogenicRealize a k)
    ⟨polySepMonogenicRealize_injective a k, polySepMonogenicRealize_surjective a k⟩

/-- The identification is realization. -/
@[simp]
theorem polySepMonogenicRealizeEquiv_apply (P : polySepMonogenicSubmodule (fun j => a j + 1) k) :
    polySepMonogenicRealizeEquiv a k P = polySepMonogenicRealize a k P :=
  rfl

variable (a k) in
/-- **The basis `V_{(α)} e_A` of `M⁺_{(k)}`** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245, and
the remark after it, p. 246]: the `polyFueterSymPolynomial k q`. -/
def polySepMonogenicFueterSymBasis :
    Module.Basis ((∀ j, Sym (Fin (a j)) (k j)) × Finset (Fin (polyDim fun j => a j + 1))) ℝ
      (polySepMonogenicSubmodule (fun j => a j + 1) k) :=
  (polyCliffordFueterSymBasis a k).map (polySepMonogenicRealizeEquiv a k).symm

/-- The basis vector `((α), A)` of `polySepMonogenicFueterSymBasis` is the polynomial
`∏ⱼ ι_j(V_{α_j}) e_A`. -/
theorem polySepMonogenicFueterSymBasis_apply (q : (∀ j, Sym (Fin (a j)) (k j)) ×
    Finset (Fin (polyDim fun j => a j + 1))) :
    (polySepMonogenicFueterSymBasis a k q : CliffordPolynomial (polyDim fun j => a j + 1)) =
      polyFueterSymPolynomial k q := by
  have h : polySepMonogenicRealizeEquiv a k ⟨_, polyFueterSymPolynomial_mem q⟩ =
      polyCliffordFueterSymBasis a k q :=
    Subtype.ext (polyRealize_polyFueterSymPolynomial_eq_basis q)
  rw [polySepMonogenicFueterSymBasis, Module.Basis.map_apply, ← h, LinearEquiv.symm_apply_apply]

/-- **Lemma 4.1 for `N` blocks** [DSS92, II.4, Lemma 4.1, p. 254, for `N` blocks]:
`dim M⁺_{(k)} = ∏ⱼ dim M⁺(a_j + 1; k_j)`, the dimensions of the homogeneous monogenic Clifford
polynomials of the blocks. -/
theorem finrank_polySepMonogenicSubmodule (a k : Fin N → ℕ) :
    Module.finrank ℝ (polySepMonogenicSubmodule (fun j => a j + 1) k) =
      ∏ j, Module.finrank ℝ (HomogeneousMonogenicPolynomial (a j + 1) (k j)) := by
  rw [(polySepMonogenicRealizeEquiv a k).finrank_eq,
    finrank_polySepHomogeneousMonogenic_eq_prod]

end Basis


section TwoBlocks

/-- The first block of `![a + 1, b + 1]` is `firstBlock`. -/
theorem polyBlock_two_zero (a b : ℕ) :
    polyBlock (fun j => ![a, b] j + 1) 0 = firstBlock (a + 1) (b + 1) := by
  rfl

/-- The second block of `![a + 1, b + 1]` is `secondBlock`. -/
theorem polyBlock_two_one (a b : ℕ) :
    polyBlock (fun j => ![a, b] j + 1) 1 = secondBlock (a + 1) (b + 1) := by
  rfl

/-- **For two blocks `M⁺_{(k)}` is the library's `M⁺_{(k,l)}`**: `polySepMonogenicSubmodule`
for the blocks `ℝ^{a+1}`, `ℝ^{b+1}` is `separatelyMonogenicSubmodule` of
`Polynomial/SeparatelyMonogenic.lean`. -/
theorem polySepMonogenicSubmodule_two (a b k l : ℕ) :
    polySepMonogenicSubmodule (fun j => ![a, b] j + 1) ![k, l] =
      separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1))
        k l := by
  ext P
  have e := @mem_separatelyMonogenicSubmodule ((a + 1) + (b + 1)) (firstBlock (a + 1) (b + 1))
    (secondBlock (a + 1) (b + 1)) k l P
  have e' := @mem_polySepMonogenicSubmodule 2 (fun j => ![a, b] j + 1) ![k, l] P
  rw [Fin.forall_fin_two, polyBlock_two_zero, polyBlock_two_one] at e'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e'
  exact e'.trans (Iff.trans ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h3, h2, h4⟩,
    fun ⟨h1, h3, h2, h4⟩ => ⟨⟨h1, h2⟩, h3, h4⟩⟩ e.symm)

end TwoBlocks

end CliffordAnalysis
