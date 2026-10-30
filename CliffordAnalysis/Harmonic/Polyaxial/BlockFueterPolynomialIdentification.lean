/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.BlockFueterMultisetBasis
public import CliffordAnalysis.Smooth.Dirac

/-!
# The homogeneous monogenic Clifford polynomials are the span of the `V_α e_A`

[DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245, and the remark after it, p. 246]: the Fueter
polynomials `V_α e_A` form a basis of the inner spherical monogenics of degree `k`. In
`Harmonic/Polyaxial/BlockFueterMultisetBasis.lean` this is a basis of a space of functions,
`blockHomogeneousMonogenic (blockLeftRegularAction a) k`, whose dimension was only compared with
that of the Clifford polynomials `HomogeneousMonogenicPolynomial (a + 1) k` of `Polynomial/`. This
file identifies the two spaces: realization `P ↦ P♯` (`Smooth/PolynomialRealization.lean`) is a
linear isomorphism between them, and the basis `V_α e_A` is transported to the polynomials.

* `isDiagPoly_eval_monomial_smul`, `isDiagPoly_eval_smul` — a homogeneous scalar polynomial of
  degree `k` times a vector is an `IsDiagPoly k`: `x^d = x_{l₁} ⋯ x_{l_k}` for a word `l` with
  multiset `d`, the diagonal of `(v¹, …, vᵏ) ↦ v¹_{l₁} ⋯ vᵏ_{l_k} w`.
* `isDiagPoly_cliffordPolynomialRealize` — `P♯` is homogeneous of degree `k` for `P` homogeneous
  of degree `k`; `coordPartial_cliffordPolynomialRealize`, `actDirac_cliffordPolynomialRealize` —
  `∂ᵢ P♯ = (∂ᵢ P)♯` and `∂_x P♯ = (∂_x P)♯` for the left-regular action.
* `homogeneousMonogenicRealize a k` — realization as a linear map from
  `HomogeneousMonogenicPolynomial (a + 1) k` to
  `blockHomogeneousMonogenic (blockLeftRegularAction a) k`;
  `homogeneousMonogenicRealize_injective`.
* `homogeneousMonogenicRealizeEquiv a k` — **the identification**, a linear isomorphism (injective,
  and onto by `finrank_blockHomogeneousMonogenic_eq_homogeneousMonogenicPolynomial`);
  `existsUnique_homogeneousMonogenicPolynomial` — every left monogenic homogeneous polynomial
  function of degree `k` is `P♯` for a unique `P`.
* `homogeneousMonogenicFueterSymBasis a k` — the basis `V_α e_A` of
  `HomogeneousMonogenicPolynomial (a + 1) k`;
  `cliffordPolynomialRealize_homogeneousMonogenicFueterSymBasis` — its vector `(α, A)` realizes to
  `x ↦ V_α(x) e_A`.

## Deviations from the source

The block is `ℝ^{a+1}` and values are in `Cl_{0,a+1}` with the left-regular action, in
coordinates. Surjectivity of realization is not proved directly (by exhibiting `V_α e_A` as a
Clifford polynomial) but by counting dimensions: the Fischer count on the polynomial side, the
basis `V_α e_A` on the function side.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

section Diag

variable {n k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A monomial `x^d` of degree `k`, times a vector `w`, is a homogeneous polynomial of degree `k`:
`x^d = x_{l₁} ⋯ x_{l_k}` for a word `l` with multiset `d`. -/
theorem isDiagPoly_eval_monomial_smul (d : Fin n →₀ ℕ) (hd : d.degree = k) (w : W) :
    IsDiagPoly k fun x => MvPolynomial.eval x (MvPolynomial.monomial d 1) • w := by
  classical
  have hcard : Multiset.card (Finsupp.toMultiset d) = k := by
    rw [Finsupp.card_toMultiset, ← hd, Finsupp.degree_apply]; rfl
  obtain ⟨l, hl⟩ := symOfWord_surjective (⟨Finsupp.toMultiset d, hcard⟩ : Sym (Fin n) k)
  have hl' : ((List.ofFn l : List (Fin n)) : Multiset (Fin n)) = Finsupp.toMultiset d :=
    congrArg Subtype.val hl
  refine ⟨MultilinearMap.toContinuousEuclidean
    ((MultilinearMap.mkPiRing ℝ (Fin k) w).compLinearMap fun j => LinearMap.proj (l j)),
    fun x => ?_⟩
  show MvPolynomial.eval x (MvPolynomial.monomial d 1) • w = _
  rw [MultilinearMap.toContinuousEuclidean_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply]
  congr 1
  rw [MvPolynomial.eval_monomial, one_mul]
  have h1 : (∏ j, (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (l j)) x) =
      (Multiset.map x (Finsupp.toMultiset d)).prod := by
    rw [← hl', Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [h1, Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
  simp only [Finsupp.count_toMultiset]
  rfl

/-- A homogeneous scalar polynomial `q` of degree `k`, times `w`, is a homogeneous polynomial
function of degree `k`. -/
theorem isDiagPoly_eval_smul {q : MvPolynomial (Fin n) ℝ} (hq : q.IsHomogeneous k) (w : W) :
    IsDiagPoly k fun x => MvPolynomial.eval x q • w := by
  have h : (fun x => MvPolynomial.eval x q • w) = fun x => ∑ d ∈ q.support,
      q.coeff d • (MvPolynomial.eval x (MvPolynomial.monomial d 1) • w) :=
    funext fun x => by
      conv_lhs => rw [q.as_sum]
      rw [map_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [MvPolynomial.eval_monomial, smul_smul, one_mul]
  rw [h]
  refine IsDiagPoly.sum _ fun d hd => (isDiagPoly_eval_monomial_smul d ?_ w).smul _
  have := hq (MvPolynomial.mem_support_iff.1 hd)
  rw [Finsupp.degree_eq_weight_one]
  exact this

end Diag


section Realize

variable {n k : ℕ}

/-- The realization of a homogeneous Clifford polynomial of degree `k`, in coordinates, is a
homogeneous polynomial function of degree `k`. -/
theorem isDiagPoly_cliffordPolynomialRealize {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) :
    IsDiagPoly k fun x => euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x) := by
  obtain ⟨T, rfl⟩ := hP
  induction T using TensorProduct.inductionOn with
  | tmul A q =>
    rw [homogeneousCliffordInclusion_tmul]
    simp only [cliffordPolynomialRealize_tmul, map_smul]
    exact isDiagPoly_eval_smul ((MvPolynomial.mem_homogeneousSubmodule k q.1).1 q.2) _
  | add T U hT hU =>
    simp only [map_add, Pi.add_apply]
    exact hT.add hU

/-- The partial derivatives of a realized polynomial, in coordinates: `∂ᵢ P♯ = (∂ᵢ P)♯`. -/
theorem coordPartial_cliffordPolynomialRealize (P : CliffordPolynomial n) (i : Fin n)
    (y : EuclideanPoint n) :
    coordPartial i (fun x => euclideanCliffordCoordinateEquiv n (cliffordPolynomialRealize n P x))
      y = euclideanCliffordCoordinateEquiv n
        (cliffordPolynomialRealize n (polynomialPartialDerivative i P) y) :=
  (hasDerivAt_pi.2 fun s => cliffordPolynomialRealize_hasDerivAt_coordinate P i y s).deriv

/-- The block Dirac operator of the left-regular action on a realized polynomial is the
realization of its polynomial Dirac derivative: `∂_x P♯ = (∂_x P)♯`. -/
theorem actDirac_cliffordPolynomialRealize {a : ℕ} (P : CliffordPolynomial (a + 1))
    (y : EuclideanPoint (a + 1)) :
    actDirac (blockLeftRegularAction a)
        (fun x => euclideanCliffordCoordinateEquiv (a + 1) (cliffordPolynomialRealize (a + 1) P x))
        y =
      euclideanCliffordCoordinateEquiv (a + 1)
        (cliffordPolynomialRealize (a + 1) (polynomialDirac P) y) := by
  rw [← smoothDirac_cliffordPolynomialRealize, smoothDirac, map_sum, actDirac]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordPartial_cliffordPolynomialRealize, blockLeftRegularAction_apply, smul_eq_mul,
    smoothPartial_cliffordPolynomialRealize]

end Realize


section Identification

variable {a k : ℕ}

/-- **Realization** `P ↦ P♯` as a linear map from the homogeneous monogenic Clifford polynomials
of degree `k` on `ℝ^{a+1}` into the left monogenic homogeneous polynomial functions of degree `k`,
in coordinates. -/
def homogeneousMonogenicRealize (a k : ℕ) :
    HomogeneousMonogenicPolynomial (a + 1) k →ₗ[ℝ]
      blockHomogeneousMonogenic (blockLeftRegularAction a) k where
  toFun P := ⟨fun x => euclideanCliffordCoordinateEquiv (a + 1)
      (cliffordPolynomialRealize (a + 1) P.1 x),
    isDiagPoly_cliffordPolynomialRealize ((mem_homogeneousMonogenicSubmodule P.1).1 P.2).1,
    fun y => by
      rw [actDirac_cliffordPolynomialRealize,
        show polynomialDirac P.1 = 0 from ((mem_homogeneousMonogenicSubmodule P.1).1 P.2).2,
        map_zero, Pi.zero_apply, map_zero]⟩
  map_add' _ _ := Subtype.ext (funext fun x => by
    simp only [Submodule.coe_add, map_add, Pi.add_apply])
  map_smul' _ _ := Subtype.ext (funext fun x => by
    simp only [Submodule.coe_smul, map_smul, Pi.smul_apply, RingHom.id_apply])

/-- The value of `homogeneousMonogenicRealize`: the realized polynomial, in coordinates. -/
@[simp]
theorem homogeneousMonogenicRealize_apply (P : HomogeneousMonogenicPolynomial (a + 1) k)
    (x : EuclideanPoint (a + 1)) :
    (homogeneousMonogenicRealize a k P : EuclideanPoint (a + 1) → _) x =
      euclideanCliffordCoordinateEquiv (a + 1) (cliffordPolynomialRealize (a + 1) P.1 x) :=
  rfl

/-- Realization is injective on the homogeneous monogenics. -/
theorem homogeneousMonogenicRealize_injective (a k : ℕ) :
    Function.Injective (homogeneousMonogenicRealize a k) := fun _ _ h =>
  Subtype.ext (cliffordPolynomialRealize_injective (a + 1) (funext fun x =>
    (euclideanCliffordCoordinateEquiv (a + 1)).injective
      (congrFun (congrArg Subtype.val h) x)))

/-- **The identification** [DSS92, II.3.3, Theorem 3.3.1, p. 245, read against the Fischer
decomposition]: realization is a linear isomorphism from the homogeneous monogenic Clifford
polynomials of degree `k` on `ℝ^{a+1}` (`HomogeneousMonogenicPolynomial`, `Polynomial/`) onto the
left monogenic homogeneous polynomial functions of degree `k` (`blockHomogeneousMonogenic`), the
space with the basis `V_α e_A`. Injective by the injectivity of realization, onto by the equality
of dimensions (`finrank_blockHomogeneousMonogenic_eq_homogeneousMonogenicPolynomial`). -/
def homogeneousMonogenicRealizeEquiv (a k : ℕ) :
    HomogeneousMonogenicPolynomial (a + 1) k ≃ₗ[ℝ]
      blockHomogeneousMonogenic (blockLeftRegularAction a) k :=
  haveI : FiniteDimensional ℝ (blockHomogeneousMonogenic (blockLeftRegularAction a) k) :=
    (blockCliffordFueterSymBasis a k).finiteDimensional_of_finite
  haveI : FiniteDimensional ℝ (HomogeneousMonogenicPolynomial (a + 1) k) :=
    FiniteDimensional.of_injective _ (homogeneousMonogenicRealize_injective a k)
  LinearEquiv.ofBijective (homogeneousMonogenicRealize a k)
    ⟨homogeneousMonogenicRealize_injective a k, by
      have := LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
        (V := HomogeneousMonogenicPolynomial (a + 1) k)
        (V₂ := blockHomogeneousMonogenic (blockLeftRegularAction a) k)
        (f := homogeneousMonogenicRealize a k)
        (finrank_blockHomogeneousMonogenic_eq_homogeneousMonogenicPolynomial a k).symm
      exact this.1 (homogeneousMonogenicRealize_injective a k)⟩

/-- The identification is realization. -/
@[simp]
theorem homogeneousMonogenicRealizeEquiv_apply (P : HomogeneousMonogenicPolynomial (a + 1) k) :
    homogeneousMonogenicRealizeEquiv a k P = homogeneousMonogenicRealize a k P :=
  rfl

/-- **Every left monogenic homogeneous polynomial function is a realized Clifford polynomial**:
for `F` in `blockHomogeneousMonogenic (blockLeftRegularAction a) k`, there is a unique
homogeneous monogenic Clifford polynomial `P` of degree `k` with `F = P♯` in coordinates. -/
theorem existsUnique_homogeneousMonogenicPolynomial
    (F : blockHomogeneousMonogenic (blockLeftRegularAction a) k) :
    ∃! P : HomogeneousMonogenicPolynomial (a + 1) k, ∀ x,
      (F : EuclideanPoint (a + 1) → _) x =
        euclideanCliffordCoordinateEquiv (a + 1) (cliffordPolynomialRealize (a + 1) P.1 x) := by
  refine ⟨(homogeneousMonogenicRealizeEquiv a k).symm F, fun x => ?_, fun P hP => ?_⟩
  · rw [← homogeneousMonogenicRealize_apply, ← homogeneousMonogenicRealizeEquiv_apply,
      LinearEquiv.apply_symm_apply]
  · apply (homogeneousMonogenicRealizeEquiv a k).injective
    rw [LinearEquiv.apply_symm_apply, homogeneousMonogenicRealizeEquiv_apply]
    exact Subtype.ext (funext fun x => (hP x).symm)

/-- **The Fueter basis of the Clifford polynomials** [DSS92, II.3.3, Theorem 3.3.1 (ii), p. 245,
and the remark after it, p. 246]: the basis `V_α e_A` transported to
`HomogeneousMonogenicPolynomial (a + 1) k`; its vector `(α, A)` realizes to `x ↦ V_α(x) e_A`. -/
def homogeneousMonogenicFueterSymBasis (a k : ℕ) :
    Module.Basis (Sym (Fin a) k × Finset (Fin (a + 1))) ℝ
      (HomogeneousMonogenicPolynomial (a + 1) k) :=
  (blockCliffordFueterSymBasis a k).map (homogeneousMonogenicRealizeEquiv a k).symm

/-- The basis vector `(α, A)` of `homogeneousMonogenicFueterSymBasis` realizes to
`x ↦ V_α(x) e_A`. -/
theorem cliffordPolynomialRealize_homogeneousMonogenicFueterSymBasis
    (q : Sym (Fin a) k × Finset (Fin (a + 1))) (x : EuclideanPoint (a + 1)) :
    cliffordPolynomialRealize (a + 1) (homogeneousMonogenicFueterSymBasis a k q).1 x =
      blockFueterSym q.1 x * euclideanCliffordMonomial (a + 1) q.2 := by
  apply (euclideanCliffordCoordinateEquiv (a + 1)).injective
  rw [← homogeneousMonogenicRealize_apply, ← homogeneousMonogenicRealizeEquiv_apply,
    homogeneousMonogenicFueterSymBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    blockCliffordFueterSymBasis_apply]

end Identification

end CliffordAnalysis
