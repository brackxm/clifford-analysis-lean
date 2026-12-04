/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentOrder
public import CliffordAnalysis.GeneralizedTaylor.LaurentOrderPolynomial
public import CliffordAnalysis.GeneralizedTaylor.SphereDegreeSpace
public import CliffordAnalysis.GeneralizedTaylor.LaurentSeriesCKSphere

/-!
# The terms of the generalized Laurent series are of order `k` in the `(x₀, x)` model

[DSS92, II.5.3.2, Definition 5.3.3 and Theorem 5.3.4, p. 273; II.0.1.2, (0.10), p. 135; II,
Theorem 1.3.1, p. 161]. With the axis last, the terms `f_k` of the generalized Laurent series are
of order `k` on the spheres about the axis: on `S^{n−1}` they are `P(ω) + ω Q(ω)`, `P`, `Q`
monogenic of degree `k` in the `x`-block (`IsXSphereOrder.mem_xSpherePairSpace`). Read in the
`(x₀, x)` model of the source, through the components `(b, c)` of `α⁻¹ V = ψ(b) + ψ(c) e₀`
(`ckAxisLastComponents`), this is the source's order `k` (`IsGeneralizedLaurentOrder`,
`M⁺(n, k) ⊕ ξ M⁺(n, k)` with `Cl_{0,n}` values):

* `cliffordPolynomialRealize_involuteCoeff`, `polynomialEuler_involuteCoeff`,
  `involuteCoeff_mem_homogeneousMonogenicSubmodule` — the grade involution on the coefficients
  realizes to the grade involution of the values, commutes with the Euler operator and keeps
  `M⁺(n, k)`.
* `realize_blockPosition_firstBlock_snoc` — `(x G)(x, 0) = (x, 0) G(x, 0)` for the `x`-block
  vector variable with the axis last.
* `ckAxisLastComponents_realize_blockPosition_snoc` — **the components of `x G` on `x₀ = 0`**:
  `(x Ĉ, −x B̂)` for `G` with component polynomials `(B, C)`.
* `exists_generalizedLaurentOrder_of_mem_xSpherePairSpace` — **step B3**: on `S^{n−1}` the
  components of `P(ω) + ω Q(ω)` are `(B_P + ω Ĉ_Q, C_P − ω B̂_Q)`, both in `M⁺(n, k) ⊕ ω M⁺(n, k)`.
* `isGeneralizedLaurentOrder_ckGeneralizedLaurentTerm` — **both components `F¹_k`, `F²_k` of the
  `k`-th term of the generalized Laurent series of `F` (`ckGeneralizedLaurentTerm`) are of order
  `k`** in the source's sense, so on every sphere they lie in `M(k)` of the monogenic Hilbert sum of
  `L²(S^{n−1}; Cl_{0,n})` (`sphereRestrictL2_mem_sphericalMonogenicPairL2`).
* `ckGeneralizedLaurentSeries_exists` — **the existence half of Theorem 5.3.4 with "of order `k`"**:
  the terms `F¹_k` are CK-monogenic off `L × {0}`, of order `k`, and sum to `F` on the axis
  region; the `F²_k` likewise, summing to `0` (both vanish at infinity when `L` is compact and
  `F → 0` there, `tendsto_ckGeneralizedLaurentTerm_cocompact`).

## Deviations from the source

The source's model is the `(x₀, x)` one throughout; the series is constructed with the axis last
and carried back, so the term of order `k` is a pair `(F¹_k, F²_k)`, the second summing to `0`
(its termwise vanishing, by orthogonality on the spheres, is `ckGeneralizedLaurentTerm_snd_eq_zero`
of `GeneralizedTaylor/LaurentOrderUnique.lean`). Order `k` is the sphere-wise property
`IsGeneralizedLaurentOrder` of `GeneralizedTaylor/LaurentOrder.lean`, not the source's duality
definition of `L_{l,k}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## The grade involution on the coefficients -/

/-- The involution on the coefficients realizes to the involution of the values. -/
theorem cliffordPolynomialRealize_involuteCoeff (P : CliffordPolynomial n)
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (involuteCoeff n P) x =
      CliffordAlgebra.involute (cliffordPolynomialRealize n P x) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    change cliffordPolynomialRealize n (involuteCoeff n (CliffordPolynomial.tmul a p)) x =
      CliffordAlgebra.involute (cliffordPolynomialRealize n (CliffordPolynomial.tmul a p) x)
    simp only [involuteCoeff, CliffordPolynomial.tmul, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, LinearMap.id_apply]
    rw [← CliffordPolynomial.tmul, ← CliffordPolynomial.tmul, cliffordPolynomialRealize_tmul,
      cliffordPolynomialRealize_tmul, map_smul]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ]

/-- The involution on the coefficients commutes with the Euler operator. -/
theorem polynomialEuler_involuteCoeff (P : CliffordPolynomial n) :
    polynomialEuler (involuteCoeff n P) = involuteCoeff n (polynomialEuler P) := by
  rw [polynomialEuler_eq_sum, polynomialEuler_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    change polynomialCoordinateMultiplication i (polynomialPartialDerivative i
        (involuteCoeff n (CliffordPolynomial.tmul a p))) =
      involuteCoeff n (polynomialCoordinateMultiplication i
        (polynomialPartialDerivative i (CliffordPolynomial.tmul a p)))
    rw [polynomialPartialDerivative_tmul, polynomialCoordinateMultiplication_tmul]
    simp only [involuteCoeff, CliffordPolynomial.tmul, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, LinearMap.id_apply]
    rw [← CliffordPolynomial.tmul, polynomialPartialDerivative_tmul,
      polynomialCoordinateMultiplication_tmul]
  | add P Q hP hQ => simp only [map_add, hP, hQ]

/-- **The grade involution keeps `M⁺(n, k)`**. -/
theorem involuteCoeff_mem_homogeneousMonogenicSubmodule {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) :
    involuteCoeff n P ∈ homogeneousMonogenicSubmodule n k := by
  obtain ⟨hh, hm⟩ := (mem_homogeneousMonogenicSubmodule P).1 hP
  refine (mem_homogeneousMonogenicSubmodule _).2 ⟨mem_homogeneous_of_polynomialEuler_eq ?_, ?_⟩
  · rw [polynomialEuler_involuteCoeff, polynomialEuler_eq_nsmul_of_mem_homogeneous hh]
    rw [Nat.cast_smul_eq_nsmul, map_nsmul]
  · change polynomialDirac _ = 0
    rw [polynomialDirac_involuteCoeff, show polynomialDirac P = 0 from hm, map_zero, neg_zero]

/-! ## The `x`-block vector variable with the axis last -/

/-- `(x G)(x, 0) = (x, 0) G(x, 0)` for the `x`-block vector variable, axis last. -/
theorem realize_blockPosition_firstBlock_snoc (G : CliffordPolynomial (n + 1))
    (x : EuclideanPoint n) :
    cliffordPolynomialRealize (n + 1) (blockPosition (firstBlock n 1) G) (Fin.snoc x 0) =
      ι₁ (Fin.snoc x 0) * cliffordPolynomialRealize (n + 1) G (Fin.snoc x 0) := by
  rw [blockPosition_apply, firstBlock, Finset.sum_map, ι_eq_sum_smul_generator,
    Fin.sum_univ_castSucc, Fin.snoc_last, zero_smul, add_zero, Finset.sum_mul]
  simp only [map_sum, Finset.sum_apply, cliffordPolynomialRealize_clifford_smul, Pi.smul_apply,
    smul_eq_mul, cliffordPolynomialRealize_polynomialCoordinateMultiplication,
    Fin.castAddEmb_apply, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun l _ => ?_
  rfl

/-- **The components of `x G` on `x₀ = 0`**: `(x Ĉ, −x B̂)`, `(B, C)` the component polynomials
of `G`. -/
theorem ckAxisLastComponents_realize_blockPosition_snoc (G : CliffordPolynomial (n + 1))
    (x : EuclideanPoint n) :
    ckAxisLastComponents n
        (cliffordPolynomialRealize (n + 1) (blockPosition (firstBlock n 1) G) (Fin.snoc x 0)) =
      (cliffordPolynomialRealize n (polynomialPosition (involuteCoeff n (axisLastSndPoly n G))) x,
        -cliffordPolynomialRealize n
          (polynomialPosition (involuteCoeff n (axisLastFstPoly n G))) x) := by
  rw [realize_blockPosition_firstBlock_snoc, ckAxisLastComponents_ι_snoc_mul,
    ckAxisLastComponents_realize_snoc, cliffordPolynomialRealize_polynomialPosition,
    cliffordPolynomialRealize_polynomialPosition]
  simp only [smoothPosition, cliffordPolynomialRealize_involuteCoeff]

/-! ## Step B3: `M⁺(n, k) ⊕ ω M⁺(n, k)` in components -/

theorem xSpherePoint_one_zero (ω : unitSphere n) :
    xSpherePoint (b := 1) 1 0 ω = Fin.snoc (euclideanSpaceEquiv n ω) 0 := by
  rw [xSpherePoint, one_smul, Fin.append_right_eq_snoc]
  rfl

/-- **Step B3** [DSS92, II.5.3.2, Definition 5.3.3, p. 273; II, Theorem 1.3.1, p. 161]: for
`h = P(ω) + ω Q(ω)` on `S^{n−1}`, `P`, `Q` monogenic of degree `k` in the `x`-block (axis last),
the `(x₀, x)` components of the values are `(B_P + ω Ĉ_Q, C_P − ω B̂_Q)`, restrictions of
elements of `M⁺(n, k) ⊕ ω M⁺(n, k)`. -/
theorem exists_generalizedLaurentOrder_of_mem_xSpherePairSpace {k : ℕ}
    {h : C(unitSphere n, EuclideanCliffordCoordinates (n + 1))}
    (hh : h ∈ xSpherePairSpace n 1 k) :
    ∃ R₁ ∈ generalizedLaurentOrderSubmodule n k, ∃ R₂ ∈ generalizedLaurentOrderSubmodule n k,
      ∀ ω : unitSphere n,
        ckAxisLastComponents n ((euclideanCliffordCoordinateEquiv (n + 1)).symm (h ω)) =
          (cliffordPolynomialRealize n R₁ (euclideanSpaceEquiv n ω),
            cliffordPolynomialRealize n R₂ (euclideanSpaceEquiv n ω)) := by
  obtain ⟨P, hP, rfl⟩ := hh
  obtain ⟨G₀, hG₀, G', ⟨G₁, hG₁, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hP
  obtain ⟨b₀, c₀⟩ := axisLastCompPoly_mem_homogeneousMonogenicSubmodule hG₀
  obtain ⟨b₁, c₁⟩ := axisLastCompPoly_mem_homogeneousMonogenicSubmodule hG₁
  have pos : ∀ {Q : CliffordPolynomial n}, Q ∈ homogeneousMonogenicSubmodule n k →
      polynomialPosition (involuteCoeff n Q) ∈ generalizedLaurentOrderSubmodule n k := fun hQ =>
    Submodule.mem_sup_right (Submodule.mem_map_of_mem
      (involuteCoeff_mem_homogeneousMonogenicSubmodule hQ))
  refine ⟨axisLastFstPoly n G₀ + polynomialPosition (involuteCoeff n (axisLastSndPoly n G₁)),
    add_mem (Submodule.mem_sup_left b₀) (pos c₁),
    axisLastSndPoly n G₀ - polynomialPosition (involuteCoeff n (axisLastFstPoly n G₁)),
    sub_mem (Submodule.mem_sup_left c₀) (pos b₁), fun ω => ?_⟩
  change ckAxisLastComponents n ((euclideanCliffordCoordinateEquiv (n + 1)).symm
    (euclideanCliffordCoordinateEquiv (n + 1) (cliffordPolynomialRealize (n + 1)
      (G₀ + blockPosition (firstBlock n 1) G₁) (xSpherePoint 1 0 ω)))) = _
  rw [LinearEquiv.symm_apply_apply, xSpherePoint_one_zero, map_add, Pi.add_apply, map_add,
    ckAxisLastComponents_realize_snoc, ckAxisLastComponents_realize_blockPosition_snoc]
  simp only [map_add, map_neg, Pi.add_apply, Pi.neg_apply, Prod.mk_add_mk, sub_eq_add_neg]

/-! ## The terms `F¹_k`, `F²_k` are of order `k` -/

section Terms

variable (hn : 0 < n) {L : Set ℝ} (hL : IsClosed L)
  {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
  (hF : SmoothCKMonogenicOnNhd F (ckAxisComplement n L))
include hL hF

/-- The term with the axis last is of order `k` on the spheres about the axis. -/
theorem isXSphereOrder_ckAxisLast_generalizedLaurentTerm (k : ℕ) :
    IsXSphereOrder k (generalizedTaylorFunctionDomain (a := n) (b := 1) hn one_pos
      (axisComplement n (axisLastSet L)) (ckAxisLast F) k) := by
  have hL' := isClosed_axisLastSet hL
  have hΩ := isOpen_axisComplement (a := n) hL'
  have hH : SmoothMonogenicOnNhd (ckAxisLast F) (axisComplement n (axisLastSet L)) := by
    rw [← preimage_ckAxisComplement]
    exact hF.ckAxisLast
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hH
  exact isXSphereOrder_generalizedLaurentTerm hn one_pos hL' (hs.of_le (by simp)) hD k

/-- **The terms of the generalized Laurent series are of order `k`** [DSS92, II.5.3.2,
Definition 5.3.3 and Theorem 5.3.4, p. 273]: both components `F¹_k`, `F²_k` of the `k`-th term
are, on every sphere `{t} × S_ρ`, restrictions of elements of `M⁺(n, k) ⊕ ξ M⁺(n, k)`. -/
theorem isGeneralizedLaurentOrder_ckGeneralizedLaurentTerm (k : ℕ) :
    IsGeneralizedLaurentOrder k (fun p => (ckGeneralizedLaurentTerm hn L F k p).1) ∧
      IsGeneralizedLaurentOrder k (fun p => (ckGeneralizedLaurentTerm hn L F k p).2) := by
  have hord := isXSphereOrder_ckAxisLast_generalizedLaurentTerm hn hL hF k
  have key : ∀ t ρ : ℝ, 0 < ρ → ∃ R₁ ∈ generalizedLaurentOrderSubmodule n k,
      ∃ R₂ ∈ generalizedLaurentOrderSubmodule n k, ∀ ξ : EuclideanPoint n, euclideanNormSq ξ = 1 →
        ckGeneralizedLaurentTerm hn L F k (t, ρ • ξ) =
          (cliffordPolynomialRealize n R₁ ξ, cliffordPolynomialRealize n R₂ ξ) := by
    intro t ρ hρ
    obtain ⟨h, hh, he⟩ := hord.mem_xSpherePairSpace hn one_pos hρ (fun _ => t)
    obtain ⟨R₁, hR₁, R₂, hR₂, hR⟩ := exists_generalizedLaurentOrder_of_mem_xSpherePairSpace hh
    refine ⟨R₁, hR₁, R₂, hR₂, fun ξ hξ => ?_⟩
    obtain ⟨ω, rfl⟩ := exists_unitSphere_eq hξ
    rw [ckGeneralizedLaurentTerm, ckAxisLastInv_xSphere, ← hR ω, ← he ω,
      LinearEquiv.symm_apply_apply]
  constructor
  · intro t ρ hρ
    obtain ⟨R₁, hR₁, _, _, hR⟩ := key t ρ hρ
    exact ⟨R₁, hR₁, fun ξ hξ => by simp only [hR ξ hξ]⟩
  · intro t ρ hρ
    obtain ⟨_, _, R₂, hR₂, hR⟩ := key t ρ hρ
    exact ⟨R₂, hR₂, fun ξ hξ => by simp only [hR ξ hξ]⟩

/-- **The existence half of Theorem 5.3.4 with "of order `k`"** [DSS92, II.5.3.2,
Theorem 5.3.4, p. 273]: the components `F¹_k`, `F²_k` of the terms of the generalized Laurent
series of `F` are CK-monogenic off `L × {0}` and of order `k`, and `F = ∑_k F¹_k`,
`0 = ∑_k F²_k` pointwise on the axis region, in coordinates. -/
theorem ckGeneralizedLaurentSeries_exists :
    (∀ k, SmoothCKMonogenicOnNhd (fun p => (ckGeneralizedLaurentTerm hn L F k p).1)
        (ckAxisComplement n L) ∧
      SmoothCKMonogenicOnNhd (fun p => (ckGeneralizedLaurentTerm hn L F k p).2)
        (ckAxisComplement n L)) ∧
    (∀ k, IsGeneralizedLaurentOrder k (fun p => (ckGeneralizedLaurentTerm hn L F k p).1) ∧
      IsGeneralizedLaurentOrder k (fun p => (ckGeneralizedLaurentTerm hn L F k p).2)) ∧
    ∀ p : ℝ × EuclideanPoint n, (euclideanSpaceEquiv (n + 1)).symm (ckAxisLastInv n p) ∈
        axisBallRegion (a := n) (b := 1) (axisComplement n (axisLastSet L)) →
      HasSum (fun k => euclideanCliffordCoordinateEquiv n (ckGeneralizedLaurentTerm hn L F k p).1)
          (euclideanCliffordCoordinateEquiv n (F p)) ∧
        HasSum (fun k => euclideanCliffordCoordinateEquiv n
            (ckGeneralizedLaurentTerm hn L F k p).2) 0 :=
  ⟨smoothCKMonogenicOnNhd_ckGeneralizedLaurentTerm hn hL hF,
    isGeneralizedLaurentOrder_ckGeneralizedLaurentTerm hn hL hF,
    fun _ hp => hasSum_ckGeneralizedLaurentTerm hn hL hF hp⟩

end Terms

end CliffordAnalysis
