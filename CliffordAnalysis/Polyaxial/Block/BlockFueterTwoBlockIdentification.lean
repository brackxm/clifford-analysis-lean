/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockFueterTwoBlocks
public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterPolynomialIdentification

/-!
# Two blocks: `M⁺_{(k,l)}` identified with the span of the `V_{(α)} e_A`

[DSS92, II.3.3, Theorem 3.3.1, p. 245, and II.4, pp. 254, 256]: for `ℝ^m = ℝ^{m₁} × ℝ^{m₂}`, the
space `M⁺_{(k,l)}` of polynomials monogenic and homogeneous of degree `k` in `x₁` and `l` in
`x₂` is the space of inner separately spherical monogenics of degree `(k, l)`, with the basis
`V_{(α)} e_A`. The library has two versions: Clifford polynomials on `ℝ^{(a+1)+(b+1)}`
(`separatelyMonogenicSubmodule`, `Polynomial/SeparatelyMonogenic.lean`, through block Euler and
Dirac operators) and functions on `ℝ^{a+1} × ℝ^{b+1}` with values in the coordinates of `Cl_{0,m}`
(`polySepHomogeneousMonogenic`, `Polyaxial/Block/NBlockFueterMultisetBasis.lean`). This file identifies
them: realization `P ↦ ((x₀, x₁) ↦ P♯(x₀, x₁))` is a linear isomorphism.

* `update_append_castAdd`, `update_append_natAdd` — coordinate lines through `(y, z)`.
* `isDiagPoly_prod_pow_smul`, `coord_realize_monomial_append` — `e_S x^u` at `(y, z)` is
  `y^{u₁} z^{u₂} e_S`; `isDiagPoly_realize_append_left`, `isDiagPoly_realize_append_right` — for
  `P` of block degrees `(k, l)` (`bihomogeneousSubmodule`, spanned by such monomials), the slices
  `y ↦ P♯(y, z)` and `z ↦ P♯(y, z)` are homogeneous of degrees `k` and `l`.
* `coordPartial_realize_append_left`, `coordPartial_realize_append_right`,
  `realize_blockDirac_firstBlock`, `realize_blockDirac_secondBlock` — `(∂_{x_j} P)♯` is the block
  Dirac operator of the slice.
* `isSepDiagPoly_twoBlockRealize` — `P ∈ M⁺_{(k,l)}` realizes to an inner separately spherical
  monogenic of degree `(k, l)` for the source's block actions.
* `separatelyMonogenicRealize`, `separatelyMonogenicRealize_injective`,
  `separatelyMonogenicRealizeEquiv` — **the identification**, a linear isomorphism (onto by
  `finrank_polySepHomogeneousMonogenic_two`).
* `separatelyMonogenicFueterSymBasis` — the basis `V_{(α)} e_A` transported to `M⁺_{(k,l)}`;
  `realize_separatelyMonogenicFueterSymBasis` — its vector `((α), A)` realizes to
  `V_{(α)}(x₀, x₁) e_A`.

## Deviations from the source

The blocks are `ℝ^{a+1}` and `ℝ^{b+1}`, with blocks indexed by `![a, b]` and degrees `![k, l]`.
Surjectivity is not proved directly but by the equality of dimensions, Lemma 4.1 on the
polynomial side and the basis `V_{(α)} e_A` on the function side. `N ≥ 3` blocks are not
identified: the library's polynomial spaces are stated for two blocks.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

section Slices

variable {p q : ℕ}

/-- `update (y, z) (castAdd r) t = (update y r t, z)`. -/
theorem update_append_castAdd (y : EuclideanPoint p) (z : EuclideanPoint q) (r : Fin p) (t : ℝ) :
    Function.update (Fin.append y z : EuclideanPoint (p + q)) (Fin.castAdd q r) t =
      Fin.append (Function.update y r t) z := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · by_cases h : i = r
    · subst h; simp
    · rw [Function.update_of_ne (fun h' => h (Fin.castAdd_injective _ _ h')), Fin.append_left,
        Fin.append_left, Function.update_of_ne h]
  · have hne : Fin.natAdd p i ≠ Fin.castAdd q r := fun h' => by
      have := congrArg Fin.val h'
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [Function.update_of_ne hne, Fin.append_right, Fin.append_right]

/-- `update (y, z) (natAdd p r) t = (y, update z r t)`. -/
theorem update_append_natAdd (y : EuclideanPoint p) (z : EuclideanPoint q) (r : Fin q) (t : ℝ) :
    Function.update (Fin.append y z : EuclideanPoint (p + q)) (Fin.natAdd p r) t =
      Fin.append y (Function.update z r t) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · have hne : Fin.castAdd q i ≠ Fin.natAdd p r := fun h' => by
      have := congrArg Fin.val h'
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    rw [Function.update_of_ne hne, Fin.append_left, Fin.append_left]
  · by_cases h : i = r
    · subst h; simp
    · rw [Function.update_of_ne (fun h' => h (Fin.natAdd_injective _ _ h')), Fin.append_right,
        Fin.append_right, Function.update_of_ne h]

/-- `∏ᵢ yᵢ^{vᵢ} w` with `∑ᵢ vᵢ = k` is a homogeneous polynomial of degree `k`. -/
theorem isDiagPoly_prod_pow_smul {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {k : ℕ}
    (v : Fin p → ℕ) (hv : ∑ i, v i = k) (w : W) :
    IsDiagPoly k fun y : EuclideanPoint p => (∏ i, y i ^ v i) • w := by
  have hd : (Finsupp.equivFunOnFinite.symm v).degree = k := by
    simp [Finsupp.degree_eq_sum, hv]
  have h := isDiagPoly_eval_monomial_smul (Finsupp.equivFunOnFinite.symm v) hd w
  have hfun : (fun y : EuclideanPoint p => (∏ i, y i ^ v i) • w) = fun y =>
      MvPolynomial.eval y (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm v) 1) • w :=
    funext fun y => by
      rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
      simp
  rw [hfun]
  exact h

/-- The realization of `e_S x^u` at `(y, z)`, in coordinates. -/
theorem coord_realize_monomial_append (S : Finset (Fin (p + q))) (u : Fin (p + q) →₀ ℕ)
    (y : EuclideanPoint p) (z : EuclideanPoint q) :
    euclideanCliffordCoordinateEquiv (p + q) (cliffordPolynomialRealize (p + q)
      (cliffordMonomialBasis (p + q) (S, u)) (Fin.append y z)) =
      ((∏ i, y i ^ u (Fin.castAdd q i)) * ∏ i, z i ^ u (Fin.natAdd p i)) •
        euclideanCliffordCoordinateEquiv (p + q) (euclideanCliffordBasis (p + q) S) := by
  rw [cliffordMonomialBasis_apply, show euclideanCliffordBasis (p + q) S ⊗ₜ[ℝ]
      (MvPolynomial.monomial u 1 : MvPolynomial (Fin (p + q)) ℝ) =
      CliffordPolynomial.tmul (euclideanCliffordBasis (p + q) S) (MvPolynomial.monomial u 1)
      from rfl, cliffordPolynomialRealize_tmul, map_smul, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- **Slices of a bihomogeneous polynomial in the first block**: for `P` of block degrees
`(k, l)`, `y ↦ P♯(y, z)` is homogeneous of degree `k`. -/
theorem isDiagPoly_realize_append_left {k l : ℕ} {P : CliffordPolynomial (p + q)}
    (hP : P ∈ bihomogeneousSubmodule p q k l) (z : EuclideanPoint q) :
    IsDiagPoly k fun y => euclideanCliffordCoordinateEquiv (p + q)
      (cliffordPolynomialRealize (p + q) P (Fin.append y z)) := by
  rw [bihomogeneousSubmodule_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨⟨S, u⟩, hu, rfl⟩ := hP
    have hfun : (fun y => euclideanCliffordCoordinateEquiv (p + q) (cliffordPolynomialRealize
        (p + q) (cliffordMonomialBasis (p + q) (S, u)) (Fin.append y z))) = fun y =>
        (∏ i, y i ^ u (Fin.castAdd q i)) • ((∏ i, z i ^ u (Fin.natAdd p i)) •
          euclideanCliffordCoordinateEquiv (p + q) (euclideanCliffordBasis (p + q) S)) :=
      funext fun y => by rw [coord_realize_monomial_append, smul_smul]
    rw [hfun]
    refine isDiagPoly_prod_pow_smul _ ?_ _
    rw [← blockDegree_firstBlock]
    exact hu.1
  | zero =>
    simp only [map_zero, Pi.zero_apply]
    exact IsDiagPoly.zero
  | add P Q _ _ hP hQ =>
    simp only [map_add, Pi.add_apply]
    exact hP.add hQ
  | smul c P _ hP =>
    simp only [map_smul, Pi.smul_apply]
    exact hP.smul c

/-- **Slices of a bihomogeneous polynomial in the second block**: for `P` of block degrees
`(k, l)`, `z ↦ P♯(y, z)` is homogeneous of degree `l`. -/
theorem isDiagPoly_realize_append_right {k l : ℕ} {P : CliffordPolynomial (p + q)}
    (hP : P ∈ bihomogeneousSubmodule p q k l) (y : EuclideanPoint p) :
    IsDiagPoly l fun z => euclideanCliffordCoordinateEquiv (p + q)
      (cliffordPolynomialRealize (p + q) P (Fin.append y z)) := by
  rw [bihomogeneousSubmodule_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨⟨S, u⟩, hu, rfl⟩ := hP
    have hfun : (fun z => euclideanCliffordCoordinateEquiv (p + q) (cliffordPolynomialRealize
        (p + q) (cliffordMonomialBasis (p + q) (S, u)) (Fin.append y z))) = fun z =>
        (∏ i, z i ^ u (Fin.natAdd p i)) • ((∏ i, y i ^ u (Fin.castAdd q i)) •
          euclideanCliffordCoordinateEquiv (p + q) (euclideanCliffordBasis (p + q) S)) :=
      funext fun z => by rw [coord_realize_monomial_append, smul_smul, mul_comm]
    rw [hfun]
    refine isDiagPoly_prod_pow_smul _ ?_ _
    rw [← blockDegree_secondBlock]
    exact hu.2
  | zero =>
    simp only [map_zero, Pi.zero_apply]
    exact IsDiagPoly.zero
  | add P Q _ _ hP hQ =>
    simp only [map_add, Pi.add_apply]
    exact hP.add hQ
  | smul c P _ hP =>
    simp only [map_smul, Pi.smul_apply]
    exact hP.smul c

/-- `∂_{y_r} P♯(y, z) = (∂_{castAdd r} P)♯(y, z)`. -/
theorem coordPartial_realize_append_left (P : CliffordPolynomial (p + q)) (z : EuclideanPoint q)
    (r : Fin p) (y : EuclideanPoint p) :
    coordPartial r (fun y => euclideanCliffordCoordinateEquiv (p + q)
      (cliffordPolynomialRealize (p + q) P (Fin.append y z))) y =
      euclideanCliffordCoordinateEquiv (p + q) (cliffordPolynomialRealize (p + q)
        (polynomialPartialDerivative (Fin.castAdd q r) P) (Fin.append y z)) := by
  refine (hasDerivAt_pi.2 fun s => ?_).deriv
  have h := cliffordPolynomialRealize_hasDerivAt_coordinate P (Fin.castAdd q r) (Fin.append y z) s
  simp only [update_append_castAdd, Fin.append_left] at h
  exact h

/-- `∂_{z_r} P♯(y, z) = (∂_{natAdd r} P)♯(y, z)`. -/
theorem coordPartial_realize_append_right (P : CliffordPolynomial (p + q)) (y : EuclideanPoint p)
    (r : Fin q) (z : EuclideanPoint q) :
    coordPartial r (fun z => euclideanCliffordCoordinateEquiv (p + q)
      (cliffordPolynomialRealize (p + q) P (Fin.append y z))) z =
      euclideanCliffordCoordinateEquiv (p + q) (cliffordPolynomialRealize (p + q)
        (polynomialPartialDerivative (Fin.natAdd p r) P) (Fin.append y z)) := by
  refine (hasDerivAt_pi.2 fun s => ?_).deriv
  have h := cliffordPolynomialRealize_hasDerivAt_coordinate P (Fin.natAdd p r) (Fin.append y z) s
  simp only [update_append_natAdd, Fin.append_right] at h
  exact h

/-- The block Dirac operator of the first block, realized: `(∂_{x₁} P)♯(y, z) =
∑_r e_{castAdd r} ∂_{y_r} P♯(y, z)`. -/
theorem realize_blockDirac_firstBlock (P : CliffordPolynomial (p + q)) (y : EuclideanPoint p)
    (z : EuclideanPoint q) :
    cliffordPolynomialRealize (p + q) (blockDirac (firstBlock p q) P) (Fin.append y z) =
      ∑ r : Fin p, euclideanCliffordGenerator (Fin.castAdd q r) *
        (euclideanCliffordCoordinateEquiv (p + q)).symm (coordPartial r (fun y =>
          euclideanCliffordCoordinateEquiv (p + q)
            (cliffordPolynomialRealize (p + q) P (Fin.append y z))) y) := by
  rw [blockDirac_apply, map_sum, Finset.sum_apply, firstBlock, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coordPartial_realize_append_left, LinearEquiv.symm_apply_apply,
    cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul]
  rfl

/-- The block Dirac operator of the second block, realized. -/
theorem realize_blockDirac_secondBlock (P : CliffordPolynomial (p + q)) (y : EuclideanPoint p)
    (z : EuclideanPoint q) :
    cliffordPolynomialRealize (p + q) (blockDirac (secondBlock p q) P) (Fin.append y z) =
      ∑ r : Fin q, euclideanCliffordGenerator (Fin.natAdd p r) *
        (euclideanCliffordCoordinateEquiv (p + q)).symm (coordPartial r (fun z =>
          euclideanCliffordCoordinateEquiv (p + q)
            (cliffordPolynomialRealize (p + q) P (Fin.append y z))) z) := by
  rw [blockDirac_apply, map_sum, Finset.sum_apply, secondBlock, Finset.sum_map]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coordPartial_realize_append_right, LinearEquiv.symm_apply_apply,
    cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul]
  rfl

end Slices


section TwoBlocks

variable {a b k l : ℕ}

/-- The point `(x₀, x₁) ∈ ℝ^{(a+1)+(b+1)}` of a pair of block points. -/
abbrev twoBlockJoin (x : ∀ j, EuclideanPoint (![a, b] j + 1)) :
    EuclideanPoint ((a + 1) + (b + 1)) :=
  Fin.append (x 0) (x 1)

/-- The realized polynomial `x ↦ P♯(x₀, x₁)` on the pair of blocks, in coordinates of
`Cl_{0,m}`. -/
def twoBlockRealize (P : CliffordPolynomial ((a + 1) + (b + 1)))
    (x : ∀ j, EuclideanPoint (![a, b] j + 1)) :
    EuclideanCliffordCoordinates (polyDim fun j => ![a, b] j + 1) :=
  euclideanCliffordCoordinateEquiv ((a + 1) + (b + 1))
    (cliffordPolynomialRealize ((a + 1) + (b + 1)) P (twoBlockJoin x))

/-- The realization of a separately monogenic polynomial of degree `(k, l)` is an inner
separately spherical monogenic of degree `(k, l)` for the source's block actions. -/
theorem isSepDiagPoly_twoBlockRealize {P : CliffordPolynomial ((a + 1) + (b + 1))}
    (hP : P ∈ separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
      (secondBlock (a + 1) (b + 1)) k l) :
    IsSepDiagPoly (sourceBlockAction ![a, b]) ![k, l] (twoBlockRealize P) := by
  rw [mem_separatelyMonogenicSubmodule] at hP
  obtain ⟨hD₁, hD₂, hE₁, hE₂⟩ := hP
  have hB : P ∈ bihomogeneousSubmodule (a + 1) (b + 1) k l :=
    mem_bihomogeneousSubmodule.2 ⟨hE₁, hE₂⟩
  intro j x
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · have hfun : (fun y => twoBlockRealize P (Function.update x 0 y)) = fun y =>
        euclideanCliffordCoordinateEquiv ((a + 1) + (b + 1))
          (cliffordPolynomialRealize ((a + 1) + (b + 1)) P (Fin.append y (x 1))) := by
      funext y
      simp [twoBlockRealize, twoBlockJoin]
      rfl
    refine ⟨?_, fun y => ?_⟩
    · rw [hfun]
      exact isDiagPoly_realize_append_left hB (x 1)
    · rw [hfun]
      refine (actDirac_polyBlockLeftAction (fun j => ![a, b] j + 1) 0 _ y).trans ?_
      have h := realize_blockDirac_firstBlock P y (x 1)
      rw [hD₁, map_zero, Pi.zero_apply] at h
      exact (congrArg (euclideanCliffordCoordinateEquiv ((a + 1) + (b + 1))) h.symm).trans
        (map_zero _)
  · have hfun : (fun z => twoBlockRealize P (Function.update x 1 z)) = fun z =>
        euclideanCliffordCoordinateEquiv ((a + 1) + (b + 1))
          (cliffordPolynomialRealize ((a + 1) + (b + 1)) P (Fin.append (x 0) z)) := by
      funext z
      simp [twoBlockRealize, twoBlockJoin]
      rfl
    refine ⟨?_, fun z => ?_⟩
    · rw [hfun]
      exact isDiagPoly_realize_append_right hB (x 0)
    · rw [hfun]
      refine (actDirac_polyBlockLeftAction (fun j => ![a, b] j + 1) 1 _ z).trans ?_
      have h := realize_blockDirac_secondBlock P (x 0) z
      rw [hD₂, map_zero, Pi.zero_apply] at h
      exact (congrArg (euclideanCliffordCoordinateEquiv ((a + 1) + (b + 1))) h.symm).trans
        (map_zero _)

/-- Realization `P ↦ P♯(x₀, x₁)` as a linear map from the separately monogenic Clifford
polynomials `M⁺_{(k,l)}` on `ℝ^{(a+1)+(b+1)}` into the inner separately spherical monogenic
functions of degree `(k, l)` on `ℝ^{a+1} × ℝ^{b+1}`, in coordinates of `Cl_{0,m}`. -/
def separatelyMonogenicRealize (a b k l : ℕ) :
    separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) k l
      →ₗ[ℝ] polySepHomogeneousMonogenic (sourceBlockAction ![a, b]) ![k, l] where
  toFun P := ⟨twoBlockRealize P.1, isSepDiagPoly_twoBlockRealize P.2⟩
  map_add' _ _ := Subtype.ext (funext fun x => by
    simp only [twoBlockRealize, Submodule.coe_add, map_add, Pi.add_apply]; rfl)
  map_smul' _ _ := Subtype.ext (funext fun x => by
    simp only [twoBlockRealize, Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply]
    rfl)

/-- The value of `separatelyMonogenicRealize`. -/
theorem separatelyMonogenicRealize_apply
    (P : separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
      (secondBlock (a + 1) (b + 1)) k l) (x : ∀ j, EuclideanPoint (![a, b] j + 1)) :
    (separatelyMonogenicRealize a b k l P : (∀ j, EuclideanPoint (![a, b] j + 1)) →
      EuclideanCliffordCoordinates (polyDim fun j => ![a, b] j + 1)) x =
      euclideanCliffordCoordinateEquiv ((a + 1) + (b + 1))
        (cliffordPolynomialRealize ((a + 1) + (b + 1)) P.1 (Fin.append (x 0) (x 1))) :=
  rfl

/-- Realization is injective on `M⁺_{(k,l)}`: every point of `ℝ^{(a+1)+(b+1)}` is a pair. -/
theorem separatelyMonogenicRealize_injective (a b k l : ℕ) :
    Function.Injective (separatelyMonogenicRealize a b k l) := by
  intro P Q h
  refine Subtype.ext (cliffordPolynomialRealize_injective _ (funext fun w => ?_))
  have hx := congrFun (congrArg Subtype.val h)
    (Fin.cons (α := fun j => EuclideanPoint (![a, b] j + 1))
      (fun i => w (Fin.castAdd (b + 1) i))
      (Fin.cons (fun i => w (Fin.natAdd (a + 1) i)) finZeroElim))
  have hw : (Fin.append (fun i => w (Fin.castAdd (b + 1) i))
      (fun i => w (Fin.natAdd (a + 1) i)) : EuclideanPoint ((a + 1) + (b + 1))) = w :=
    Fin.append_castAdd_natAdd
  exact (euclideanCliffordCoordinateEquiv _).injective (hw ▸ hx)

/-- **The identification for two blocks** [DSS92, II.3.3, Theorem 3.3.1, p. 245, and II.4,
pp. 254, 256]: realization is a linear isomorphism from the separately monogenic Clifford
polynomials `M⁺_{(k,l)}` of `Polynomial/` onto the inner separately spherical monogenic
functions of degree `(k, l)` on `ℝ^{a+1} × ℝ^{b+1}` with values in `Cl_{0,m}`, the space with
the basis `V_{(α)} e_A`. Injective by `separatelyMonogenicRealize_injective`, onto by the
equality of dimensions (`finrank_polySepHomogeneousMonogenic_two`). -/
def separatelyMonogenicRealizeEquiv (a b k l : ℕ) :
    separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1)) (secondBlock (a + 1) (b + 1)) k l
      ≃ₗ[ℝ] polySepHomogeneousMonogenic (sourceBlockAction ![a, b]) ![k, l] :=
  haveI : FiniteDimensional ℝ (polySepHomogeneousMonogenic (sourceBlockAction ![a, b]) ![k, l]) :=
    (polyCliffordFueterSymBasis ![a, b] ![k, l]).finiteDimensional_of_finite
  haveI : FiniteDimensional ℝ (separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
      (secondBlock (a + 1) (b + 1)) k l) :=
    FiniteDimensional.of_injective _ (separatelyMonogenicRealize_injective a b k l)
  LinearEquiv.ofBijective (separatelyMonogenicRealize a b k l)
    ⟨separatelyMonogenicRealize_injective a b k l, by
      have := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
        (V := separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
          (secondBlock (a + 1) (b + 1)) k l)
        (V₂ := polySepHomogeneousMonogenic (sourceBlockAction ![a, b]) ![k, l])
        (f := separatelyMonogenicRealize a b k l)
        (finrank_polySepHomogeneousMonogenic_two a b k l).symm
      exact this.1 (separatelyMonogenicRealize_injective a b k l)⟩

/-- The identification is realization. -/
@[simp]
theorem separatelyMonogenicRealizeEquiv_apply
    (P : separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
      (secondBlock (a + 1) (b + 1)) k l) :
    separatelyMonogenicRealizeEquiv a b k l P = separatelyMonogenicRealize a b k l P :=
  rfl

/-- **The basis `V_{(α)} e_A` of `M⁺_{(k,l)}`** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245, and
the remark after it, p. 246]: the basis of `polyCliffordFueterSymBasis` transported to the
separately monogenic Clifford polynomials; its vector `((α), A)` realizes to
`(x₀, x₁) ↦ V_{(α)}(x₀, x₁) e_A`. -/
def separatelyMonogenicFueterSymBasis (a b k l : ℕ) :
    Module.Basis ((∀ j, Sym (Fin (![a, b] j)) (![k, l] j)) ×
        Finset (Fin (polyDim fun j => ![a, b] j + 1))) ℝ
      (separatelyMonogenicSubmodule (firstBlock (a + 1) (b + 1))
        (secondBlock (a + 1) (b + 1)) k l) :=
  (polyCliffordFueterSymBasis ![a, b] ![k, l]).map (separatelyMonogenicRealizeEquiv a b k l).symm

/-- The basis vector `((α), A)` of `separatelyMonogenicFueterSymBasis` realizes to
`V_{(α)}(x₀, x₁) e_A`. -/
theorem realize_separatelyMonogenicFueterSymBasis
    (q : (∀ j, Sym (Fin (![a, b] j)) (![k, l] j)) ×
      Finset (Fin (polyDim fun j => ![a, b] j + 1)))
    (x : ∀ j, EuclideanPoint (![a, b] j + 1)) :
    euclideanCliffordCoordinateEquiv ((a + 1) + (b + 1)) (cliffordPolynomialRealize
        ((a + 1) + (b + 1)) (separatelyMonogenicFueterSymBasis a b k l q).1
          (Fin.append (x 0) (x 1))) =
      euclideanCliffordCoordinateEquiv _
        (polyFueterMonomial (fun j => symWord (q.1 j)) x * euclideanCliffordMonomial _ q.2) := by
  rw [← separatelyMonogenicRealize_apply, ← separatelyMonogenicRealizeEquiv_apply,
    separatelyMonogenicFueterSymBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    polyCliffordFueterSymBasis_apply]

end TwoBlocks

end CliffordAnalysis
