/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.DiagonalOperator
public import CliffordAnalysis.Smooth.GaussianDensity
public import CliffordAnalysis.Spherical.HilbertSum
public import CliffordAnalysis.Spherical.SphericalDirac

/-!
# Completeness of the Clifford–Hermite polynomials

[DSS92, III.1.2.3, Theorem 5, p. 306]: the Clifford–Hermite polynomials `H_s(M)`, `M` running
through the spherical monogenics `M_k`, are complete in `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`. With
their orthogonality (`Smooth/HermiteOrthogonality.lean`) this is the Hilbert sum
`L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n}) = ⨁̂_{s,k} H_s(M_k)`.

## Main results

* `span_cliffordHermiteSet` — **the `H_s(M)` span the Clifford polynomials**, `n ≥ 1`: from the
  closed form, `H_s(M) = xˢ M + ∑_{j<s} cⱼ xʲ M`, so each `xˢ M` is a combination of `H_t(M)`,
  `t ≤ s`, and the `xˢ M` span (the monogenic Fischer decomposition).
* `CliffordGaussianL2`, `cliffordGaussianL2Realize`, `inner_cliffordGaussianL2Realize` — the
  Clifford-valued `L²` space in the Euclidean coordinates of `Cl_{0,n}`, whose inner product on
  realized polynomials is the scalar part `[⟨P, Q⟩]₀` of the Gaussian inner product.
* `orthogonal_range_cliffordGaussianL2Realize`, `topologicalClosure_range_cliffordGaussianL2Realize`
  — the Clifford polynomials are dense, coordinatewise from `Smooth/GaussianDensity.lean`.
* `cliffordHermiteL2_orthogonalFamily`, `cliffordHermiteL2_isHilbertSum` — **the Hilbert sum
  `⨁̂_{s,k} H_s(M_k)`**, `n ≥ 1`.
* `hermiteOperatorL2`, `isSelfAdjoint_hermiteOperatorL2`, `inner_hermiteOperatorL2_self_nonneg`,
  `cliffordGaussianL2Realize_mem_graph_hermiteOperatorL2` — **`D₊ D` is a nonnegative self-adjoint
  operator with pure point spectrum `{C(s)}`**, the diagonal operator on `⨁̂ H_s(M_k)`, extending
  `D₊ D` on polynomials [DSS92, III.1.2.3, Remark to Theorem 6].

## What is not here

`D` itself as a closable operator on `L²` with adjoint extending `D₊`, from which the source obtains
`D₊ D`, is `Ball/CliffordHermiteOperator.lean`.

The normalized `H_s(M_k^{(i)})` as an explicit orthonormal basis (the norms are in
`Spherical/HermiteNorm.lean`); the source's right Hilbert `Cl_{0,n}`-module structure — here the
real Hilbert space of the scalar part.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The Clifford–Hermite polynomials span the Clifford polynomials -/

/-- The Clifford–Hermite polynomials `H_s(M)`, `M ∈ M_k`, over all `s` and `k`. -/
def cliffordHermiteSet (n : ℕ) : Set (CliffordPolynomial n) :=
  {P | ∃ s k M, M ∈ homogeneousMonogenicSubmodule n k ∧ P = cliffordHermite s M}

/-- `xˢ M` is a combination of `H_t(M)`, `t ≤ s`: `H_s(M) = xˢ M + ∑_{j<s} cⱼ xʲ M`. -/
theorem polynomialPositionPower_mem_span_cliffordHermiteSet {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousMonogenicSubmodule n k) (s : ℕ) :
    polynomialPositionPower s M ∈ Submodule.span ℝ (cliffordHermiteSet n) := by
  have hMs := (mem_homogeneousMonogenicSubmodule _).mp hM
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' s
    · have h := (cliffordHermite_eq_hermiteSum hMs.1 hMs.2 p).1
      rw [hermiteEvenSum, Finset.sum_range_succ, hermiteCoeff_self, one_smul] at h
      rw [eq_sub_of_add_eq' h.symm]
      refine sub_mem (Submodule.subset_span ⟨2 * p, k, M, hM, rfl⟩)
        (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (ih _ ?_))
      have := Finset.mem_range.1 hi
      omega
    · have h := (cliffordHermite_eq_hermiteSum hMs.1 hMs.2 p).2
      rw [hermiteOddSum, Finset.sum_range_succ, hermiteCoeff_self, one_smul] at h
      rw [eq_sub_of_add_eq' h.symm]
      refine sub_mem (Submodule.subset_span ⟨2 * p + 1, k, M, hM, rfl⟩)
        (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (ih _ ?_))
      have := Finset.mem_range.1 hi
      omega

/-- **The Clifford–Hermite polynomials span the Clifford polynomials**, `n ≥ 1`. -/
theorem span_cliffordHermiteSet (hn : 0 < n) : Submodule.span ℝ (cliffordHermiteSet n) = ⊤ := by
  rw [eq_top_iff, ← span_polynomialPositionPower_homogeneousMonogenic hn, Submodule.span_le]
  rintro _ ⟨k, s, M, hM, rfl⟩
  exact polynomialPositionPower_mem_span_cliffordHermiteSet hM s

/-! ## The Clifford-valued `L²(ℝⁿ; e^{−|x|²/2} dx)` -/

/-- **`L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`**, in the Euclidean coordinates of `Cl_{0,n}`, whose inner
product is `∫ [f̄ g]₀ e^{−|x|²/2} dx`. -/
abbrev CliffordGaussianL2 (n : ℕ) :=
  Lp (EuclideanSpace ℝ (Finset (Fin n))) 2 (gaussianMeasure n)

/-- The Euclidean coordinates of an element of `Cl_{0,n}`. -/
def cliffordEuclideanCoords (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  (cliffordCoordinatesEuclideanEquiv n).toLinearEquiv.toLinearMap ∘ₗ
    (euclideanCliffordCoordinateEquiv n).toLinearMap

/-- A realized Clifford polynomial, in Euclidean coordinates. -/
theorem cliffordEuclideanCoords_realize_eq_sum (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordEuclideanCoords n (cliffordPolynomialRealize n P x) =
      ∑ s, MvPolynomial.eval x (cliffordPolynomialCoordinate n P s) •
        cliffordEuclideanCoords n (euclideanCliffordBasis n s) := by
  rw [cliffordPolynomialRealize_eq_sum, map_sum]
  simp only [map_smul]

/-- Realized Clifford polynomials are square integrable for the Gaussian measure. -/
theorem memLp_cliffordEuclideanCoords_realize (P : CliffordPolynomial n) :
    MemLp (fun x => cliffordEuclideanCoords n (cliffordPolynomialRealize n P x)) 2
      (gaussianMeasure n) := by
  simp_rw [cliffordEuclideanCoords_realize_eq_sum]
  exact memLp_finsetSum _ fun s _ =>
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (cliffordEuclideanCoords n (euclideanCliffordBasis n s))).comp_memLp'
      (memLp_eval_gaussianMeasure _)

/-- Clifford polynomials as classes in `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`. -/
def cliffordGaussianL2Realize (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordGaussianL2 n where
  toFun P := (memLp_cliffordEuclideanCoords_realize P).toLp
    (fun x => cliffordEuclideanCoords n (cliffordPolynomialRealize n P x))
  map_add' P Q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp)
  map_smul' c P := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by simp)

theorem cliffordGaussianL2Realize_ae_eq (P : CliffordPolynomial n) :
    cliffordGaussianL2Realize n P =ᵐ[gaussianMeasure n]
      fun x => cliffordEuclideanCoords n (cliffordPolynomialRealize n P x) :=
  MemLp.coeFn_toLp (memLp_cliffordEuclideanCoords_realize P)

/-- **The `L²` inner product of realized polynomials is the scalar part of the Gaussian inner
product** `⟨P, Q⟩ = ∫ P̄ Q e^{−|x|²/2}`. -/
theorem inner_cliffordGaussianL2Realize (P Q : CliffordPolynomial n) :
    inner ℝ (cliffordGaussianL2Realize n P) (cliffordGaussianL2Realize n Q) =
      cliffordScalarCoord n (hermiteInner P Q) := by
  have hsc : ∀ a, cliffordScalarCoord n a = euclideanCliffordCoordinateEquiv n a ∅ := fun _ => rfl
  rw [MeasureTheory.L2.inner_def, hermiteInner_eq, hsc, LinearEquiv.apply_symm_apply]
  rw [show (∫ x, gaussianTerm 1 P 1 Q x) ∅ = ∫ x, gaussianTerm 1 P 1 Q x ∅ from
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) ∅).integral_comp_comm
      (integrable_gaussianTerm 1 P 1 Q)).symm]
  rw [show (∫ x, gaussianTerm 1 P 1 Q x ∅) = ∫ x, gaussian x •
      cliffordScalarCoord n (cliffordConj (cliffordPolynomialRealize n P x) *
        cliffordPolynomialRealize n Q x) from
    integral_congr_ae (Eventually.of_forall fun x => by simp [gaussianTerm, hsc]),
    ← integral_gaussianMeasure]
  refine integral_congr_ae ?_
  filter_upwards [cliffordGaussianL2Realize_ae_eq P, cliffordGaussianL2Realize_ae_eq Q] with x hP hQ
  rw [hP, hQ, cliffordEuclideanCoords, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv]

/-- The Euclidean coordinates of the basis element `e_S` are the unit vector at `S`. -/
theorem cliffordEuclideanCoords_basis (S : Finset (Fin n)) :
    cliffordEuclideanCoords n (euclideanCliffordBasis n S) = EuclideanSpace.single S 1 := by
  ext T
  simp [cliffordEuclideanCoords, cliffordCoordinatesEuclideanEquiv, euclideanCliffordCoordinateEquiv,
    eq_comm]

/-- **The Clifford polynomials are orthogonal to nothing in `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`**:
coordinatewise, from the real density (`ae_eq_zero_of_integral_eval_mul_eq_zero`). -/
theorem orthogonal_range_cliffordGaussianL2Realize :
    (LinearMap.range (cliffordGaussianL2Realize n))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro G hG
  have hcoord : ∀ S : Finset (Fin n), ∀ᵐ x ∂gaussianMeasure n, (G x) S = 0 := by
    intro S
    have hm : StronglyMeasurable fun x => (G x) S :=
      (EuclideanSpace.proj (𝕜 := ℝ) S).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable G)
    have hL : MemLp (fun x => (G x) S) 2 (gaussianMeasure n) :=
      (EuclideanSpace.proj (𝕜 := ℝ) S).comp_memLp' (Lp.memLp G)
    refine ae_eq_zero_of_integral_eval_mul_eq_zero hm hL fun p => ?_
    have h := (Submodule.mem_orthogonal _ _).1 hG _
      ⟨CliffordPolynomial.tmul (euclideanCliffordBasis n S) p, rfl⟩
    rw [MeasureTheory.L2.inner_def] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [cliffordGaussianL2Realize_ae_eq
      (CliffordPolynomial.tmul (euclideanCliffordBasis n S) p)] with x hx
    rw [hx, cliffordPolynomialRealize_tmul, map_smul, cliffordEuclideanCoords_basis, inner_smul_left,
      EuclideanSpace.inner_single_left]
    simp
  have hall : ∀ᵐ x ∂gaussianMeasure n, ∀ S, (G x) S = 0 := ae_all_iff.2 hcoord
  refine Lp.ext ?_
  filter_upwards [hall, Lp.coeFn_zero (EuclideanSpace ℝ (Finset (Fin n))) 2 (gaussianMeasure n)]
    with x hx h0
  rw [h0]
  ext S
  simpa using hx S

/-- **The Clifford polynomials are dense in `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`.** -/
theorem topologicalClosure_range_cliffordGaussianL2Realize :
    (LinearMap.range (cliffordGaussianL2Realize n)).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_range_cliffordGaussianL2Realize,
    Submodule.bot_orthogonal_eq_top]

/-! ## The Hilbert sum -/

/-- The Clifford–Hermite polynomials `H_s(M_k)` of order `s` over the spherical monogenics of degree
`k`, in `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`. -/
def cliffordHermiteL2 (n : ℕ) (i : ℕ × ℕ) : Submodule ℝ (CliffordGaussianL2 n) :=
  (homogeneousMonogenicSubmodule n i.2).map (cliffordGaussianL2Realize n ∘ₗ cliffordHermiteStep n ^ i.1)

instance cliffordHermiteL2.instFiniteDimensional (i : ℕ × ℕ) :
    FiniteDimensional ℝ (cliffordHermiteL2 n i) :=
  Module.Finite.map _ _

/-- The pieces `H_s(M_k)` are pairwise orthogonal ([DSS92, III.1.2.3, Theorem 3, p. 305]). -/
theorem cliffordHermiteL2_orthogonalFamily :
    OrthogonalFamily ℝ (fun i => cliffordHermiteL2 n i) fun i => (cliffordHermiteL2 n i).subtypeₗᵢ :=
  orthogonalFamily_iff_pairwise.2 fun i j hij => Submodule.isOrtho_iff_inner_eq.2 <| by
    rintro _ ⟨M, hM, rfl⟩ _ ⟨N, hN, rfl⟩
    have hM' := (mem_homogeneousMonogenicSubmodule _).mp hM
    have hN' := (mem_homogeneousMonogenicSubmodule _).mp hN
    have hne : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := by
      by_contra h
      push Not at h
      exact hij (Prod.ext h.1 h.2)
    change inner ℝ (cliffordGaussianL2Realize n (cliffordHermite i.1 M))
      (cliffordGaussianL2Realize n (cliffordHermite j.1 N)) = 0
    rw [inner_cliffordGaussianL2Realize,
      hermiteInner_cliffordHermite_eq_zero hM'.1 hM'.2 hN'.1 hN'.2 hne, map_zero]

/-- **Completeness of the Clifford–Hermite polynomials** [DSS92, III.1.2.3, Theorem 5, p. 306],
`n ≥ 1`: `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n}) = ⨁̂_{s,k} H_s(M_k)`. -/
theorem cliffordHermiteL2_isHilbertSum (hn : 0 < n) :
    IsHilbertSum ℝ (fun i => cliffordHermiteL2 n i) fun i => (cliffordHermiteL2 n i).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _ cliffordHermiteL2_orthogonalFamily ?_
  rw [← topologicalClosure_range_cliffordGaussianL2Realize]
  refine Submodule.topologicalClosure_mono ?_
  rintro _ ⟨P, rfl⟩
  have hspan : Submodule.span ℝ (cliffordHermiteSet n) ≤
      (⨆ i, cliffordHermiteL2 n i).comap (cliffordGaussianL2Realize n) :=
    Submodule.span_le.2 (by
      rintro _ ⟨s, k, M, hM, rfl⟩
      exact Submodule.mem_iSup_of_mem (s, k) ⟨M, hM, rfl⟩)
  exact hspan (by rw [span_cliffordHermiteSet hn]; trivial)

/-! ## The Hermite operator `D₊ D` on `L²` -/

/-- `C(s) ≥ 0`. -/
theorem positionPowerDiracConstant_nonneg (n k s : ℕ) : 0 ≤ positionPowerDiracConstant n k s := by
  unfold positionPowerDiracConstant
  split_ifs with h
  · positivity
  · have : 1 ≤ s := by rcases Nat.not_even_iff_odd.1 h with ⟨j, rfl⟩; omega
    have : (1 : ℝ) ≤ s := by exact_mod_cast this
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- **The operator `D₊ D` on `L²(ℝⁿ; e^{−|x|²/2} dx; Cl_{0,n})`**, `D₊ = D − x`: the diagonal operator
with eigenvalue `C(s)` on `H_s(M_k)` [DSS92, III.1.2.3, Remark to Theorem 6, p. 307]. -/
def hermiteOperatorL2 (n : ℕ) : CliffordGaussianL2 n →ₗ.[ℝ] CliffordGaussianL2 n :=
  diagonalOperator (cliffordHermiteL2_orthogonalFamily (n := n))
    fun i => positionPowerDiracConstant n i.2 i.1

/-- `D₊ D (H_s M) = C(s) H_s M` in `L²`. -/
theorem hermiteOperatorL2_of_mem {s k : ℕ} {f : CliffordGaussianL2 n}
    (hf : f ∈ cliffordHermiteL2 n (s, k)) :
    hermiteOperatorL2 n ⟨f, mem_diagonalDomain_of_mem cliffordHermiteL2_orthogonalFamily _
      (j := (s, k)) hf⟩ = positionPowerDiracConstant n k s • f :=
  diagonalOperator_of_mem _ _ (j := (s, k)) hf

/-- **`D₊ D` is self-adjoint**, `n ≥ 1`, with pure point spectrum `{C(s)}` on the pieces
`H_s(M_k)` ([DSS92, III.1.2.3, Remark to Theorem 6]). -/
theorem isSelfAdjoint_hermiteOperatorL2 (hn : 0 < n) : IsSelfAdjoint (hermiteOperatorL2 n) :=
  isSelfAdjoint_diagonalOperator _ (cliffordHermiteL2_isHilbertSum hn)

/-- **`D₊ D` is nonnegative**, `n ≥ 1`. -/
theorem inner_hermiteOperatorL2_self_nonneg (hn : 0 < n) (f : (hermiteOperatorL2 n).domain) :
    0 ≤ inner ℝ (hermiteOperatorL2 n f) (f : CliffordGaussianL2 n) := by
  have hH := cliffordHermiteL2_isHilbertSum (n := n) hn
  have h := hasSum_inner_starProjection_of_isHilbertSum hH (hermiteOperatorL2 n f) f
  have h2 : ∀ i, (cliffordHermiteL2 n i).starProjection (hermiteOperatorL2 n f) =
      positionPowerDiracConstant n i.2 i.1 •
        (cliffordHermiteL2 n i).starProjection (f : CliffordGaussianL2 n) := fun i =>
    starProjection_diagonalOperator _ _ f i
  simp_rw [h2, real_inner_smul_left] at h
  exact h.nonneg fun i => mul_nonneg (positionPowerDiracConstant_nonneg _ _ _)
    real_inner_self_nonneg

/-- `D₊ D = D² − x D` on polynomials, as a linear map. -/
def hermitePolynomialOperator (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  polynomialDiracLinearMap ∘ₗ polynomialDiracLinearMap -
    polynomialPositionLinearMap ∘ₗ polynomialDiracLinearMap

theorem hermitePolynomialOperator_apply (P : CliffordPolynomial n) :
    hermitePolynomialOperator n P =
      polynomialDirac (polynomialDirac P) - polynomialPosition (polynomialDirac P) := by
  simp [hermitePolynomialOperator, polynomialDiracLinearMap_apply, polynomialPosition]

/-- **`D₊ D` on `L²` extends `D₊ D` on polynomials**, `n ≥ 1`: `((P), (D₊ D P))` lies in the graph,
the `H_s(M)` spanning the polynomials and satisfying `D₊ D H_s(M) = C(s) H_s(M)`
([DSS92, III.1.2.3, Theorem 4, p. 305]). -/
theorem cliffordGaussianL2Realize_mem_graph_hermiteOperatorL2 (hn : 0 < n) (P : CliffordPolynomial n) :
    (cliffordGaussianL2Realize n P, cliffordGaussianL2Realize n (hermitePolynomialOperator n P)) ∈
      (hermiteOperatorL2 n).graph := by
  set L : CliffordPolynomial n →ₗ[ℝ] CliffordGaussianL2 n × CliffordGaussianL2 n :=
    (cliffordGaussianL2Realize n).prod (cliffordGaussianL2Realize n ∘ₗ hermitePolynomialOperator n)
  have hspan : Submodule.span ℝ (cliffordHermiteSet n) ≤ (hermiteOperatorL2 n).graph.comap L := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, k, M, hM, rfl⟩
    have hM' := (mem_homogeneousMonogenicSubmodule _).mp hM
    have hv : cliffordGaussianL2Realize n (cliffordHermite s M) ∈ cliffordHermiteL2 n (s, k) :=
      ⟨M, hM, rfl⟩
    change (cliffordGaussianL2Realize n (cliffordHermite s M),
      cliffordGaussianL2Realize n (hermitePolynomialOperator n (cliffordHermite s M))) ∈
        (hermiteOperatorL2 n).graph
    rw [hermitePolynomialOperator_apply,
      polynomialDirac_sub_polynomialPosition_cliffordHermite hM'.1 hM'.2 s, map_smul,
      LinearPMap.mem_graph_iff]
    exact ⟨⟨_, mem_diagonalDomain_of_mem cliffordHermiteL2_orthogonalFamily _ (j := (s, k)) hv⟩,
      rfl, hermiteOperatorL2_of_mem hv⟩
  exact hspan (by rw [span_cliffordHermiteSet hn]; trivial)

end CliffordAnalysis
