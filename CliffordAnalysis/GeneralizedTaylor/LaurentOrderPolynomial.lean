/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentOrderComponents

/-!
# The `(x₀, x)` components of a polynomial with the axis last

[DSS92, II.0.1.2, (0.10), p. 135; II.5.2, Definition 5.2.1, p. 269], the polynomial side of
reading the order `k` in the `(x₀, x)` model. The order-`k` functions with the axis last are, on
`S^{n−1} × {0}`, restrictions of `G₀ + x G₁` with `G₀`, `G₁` polynomials of `ℝ^{n+1}`
(`GeneralizedTaylor/SphereDegreeSpace.lean`); their `(x₀, x)` components
(`ckAxisLastComponents`) on `x₀ = 0` are again polynomials, of `ℝⁿ` with `Cl_{0,n}` coefficients:

* `axisLastVarMap`, `eval_axisLastVarMap` — **freezing the axis variable**: `X_{castSucc j} ↦ X_j`,
  `X_n ↦ 0`, so `eval x (axisLastVarMap p) = eval (x, 0) p`.
* `axisLastCompPoly`, `axisLastFstPoly`, `axisLastSndPoly` — **the component polynomials**:
  coefficients through `π ∘ ckAxisLastComponents`, the axis variable frozen.
* `cliffordPolynomialRealize_axisLastCompPoly`, `ckAxisLastComponents_realize_snoc` — **their
  realizations are the components of the values at `(x, 0)`**.
* `pderiv_axisLastVarMap`, `snoc_standardBasisVector`, `ckAxisLastComponents_generator_mul` —
  freezing commutes with `∂_x`; `e_{castSucc j}` sends components `(b, c)` to `(eⱼ ĉ, −eⱼ b̂)`.
* `involuteCoeff`, `involuteCoeff_involuteCoeff`, `polynomialDirac_involuteCoeff` — the grade
  involution on coefficients, an involution with `D(P̂) = −(D P)ˆ`.
* `axisLastCompPoly_blockDirac` — **the `x`-block Dirac operator in components**:
  `(D_x G)₁ = D (G₂)ˆ`, `(D_x G)₂ = −D (G₁)ˆ`.
* `polynomialMonogenic_axisLastCompPoly` — **monogenic in the `x`-block (axis last) gives
  monogenic components in `ℝⁿ`**.
* `axisLastCompPoly_blockEuler` — freezing turns the `x`-block Euler operator into the Euler
  operator of `ℝⁿ`.
* `axisLastCompPoly_mem_homogeneousMonogenicSubmodule` — **`M⁺(a, k)` of the `x`-block
  (`blockMonogenicSubmodule`, axis last) goes to `M⁺(n, k) × M⁺(n, k)` in components**.

## Deviations from the source

The source identifies the models implicitly; here through the axis-last relabelling `α`, the
`e₀` identification `ψ` and the freezing of the axis variable.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Freezing the axis variable**: `X_{castSucc j} ↦ X_j`, `X_n ↦ 0`. -/
def axisLastVarMap (n : ℕ) : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  aeval (Fin.lastCases (0 : MvPolynomial (Fin n) ℝ) fun j => X j)

theorem eval_axisLastVarMap (x : EuclideanPoint n) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    eval x (axisLastVarMap n p) = eval (Fin.snoc x 0 : EuclideanPoint (n + 1)) p := by
  have h : (eval x).comp (axisLastVarMap n).toRingHom =
      eval (Fin.snoc x 0 : EuclideanPoint (n + 1)) := by
    refine ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [axisLastVarMap]
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [axisLastVarMap]
      · simp [axisLastVarMap]
  exact congrArg (fun φ : MvPolynomial (Fin (n + 1)) ℝ →+* ℝ => φ p) h

/-- **A component of a polynomial with the axis last, in the `(x₀, x)` model**: the coefficients
through `π ∘ ckAxisLastComponents`, the axis variable frozen at `0`. -/
def axisLastCompPoly (n : ℕ)
    (π : EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    CliffordPolynomial (n + 1) →ₗ[ℝ] CliffordPolynomial n :=
  TensorProduct.map (π ∘ₗ ckAxisLastComponents n) (axisLastVarMap n).toLinearMap

/-- **Realization**: the component polynomial realizes the component of the values on `x₀ = 0`. -/
theorem cliffordPolynomialRealize_axisLastCompPoly
    (π : EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (G : CliffordPolynomial (n + 1)) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (axisLastCompPoly n π G) x =
      π (ckAxisLastComponents n
        (cliffordPolynomialRealize (n + 1) G (Fin.snoc x 0 : EuclideanPoint (n + 1)))) := by
  induction G using TensorProduct.inductionOn with
  | tmul a p =>
    rw [axisLastCompPoly, TensorProduct.map_tmul]
    change cliffordPolynomialRealize n (CliffordPolynomial.tmul _ _) x =
      π (ckAxisLastComponents n (cliffordPolynomialRealize (n + 1)
        (CliffordPolynomial.tmul a p) _))
    rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, map_smul, map_smul,
      AlgHom.toLinearMap_apply, eval_axisLastVarMap]
    rfl
  | add G H hG hH => simp only [map_add, Pi.add_apply, hG, hH]

/-- The first component polynomial. -/
abbrev axisLastFstPoly (n : ℕ) : CliffordPolynomial (n + 1) →ₗ[ℝ] CliffordPolynomial n :=
  axisLastCompPoly n (LinearMap.fst ℝ _ _)

/-- The second component polynomial. -/
abbrev axisLastSndPoly (n : ℕ) : CliffordPolynomial (n + 1) →ₗ[ℝ] CliffordPolynomial n :=
  axisLastCompPoly n (LinearMap.snd ℝ _ _)

/-- **The components on `x₀ = 0`, as polynomials**: for `G` with the axis last, the values of
`G` at `(x, 0)` have `(x₀, x)` components realized by `axisLastFstPoly G`, `axisLastSndPoly G`. -/
theorem ckAxisLastComponents_realize_snoc (G : CliffordPolynomial (n + 1))
    (x : EuclideanPoint n) :
    ckAxisLastComponents n (cliffordPolynomialRealize (n + 1) G (Fin.snoc x 0)) =
      (cliffordPolynomialRealize n (axisLastFstPoly n G) x,
        cliffordPolynomialRealize n (axisLastSndPoly n G) x) := by
  rw [cliffordPolynomialRealize_axisLastCompPoly, cliffordPolynomialRealize_axisLastCompPoly]
  rfl

/-! ## Towards the Dirac operator of the `x`-block -/

/-- **Freezing commutes with `∂_x`**: `∂_j (freeze p) = freeze (∂_{castSucc j} p)`. -/
theorem pderiv_axisLastVarMap (j : Fin n) (p : MvPolynomial (Fin (n + 1)) ℝ) :
    pderiv j (axisLastVarMap n p) = axisLastVarMap n (pderiv (Fin.castSucc j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [axisLastVarMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : pderiv j (axisLastVarMap n (X i)) =
        axisLastVarMap n (pderiv (Fin.castSucc j) (X i)) := by
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp [axisLastVarMap, pderiv_X, (Fin.castSucc_lt_last j).ne]
      · simp [axisLastVarMap, pderiv_X, Pi.single_apply, Fin.castSucc_inj]
    rw [map_mul, Derivation.leibniz, Derivation.leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hp, hX]

/-- The generator `e_{castSucc j}` of the `x`-block with the axis last is `(eⱼ, 0)`. -/
theorem snoc_standardBasisVector (j : Fin n) :
    (Fin.snoc (standardBasisVector j) 0 : Fin (n + 1) → ℝ) =
      standardBasisVector (Fin.castSucc j) := by
  funext i
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · simp [standardBasisVector, (Fin.castSucc_lt_last j).ne']
  · simp [standardBasisVector, Pi.single_apply, Fin.castSucc_inj]

/-- **The components of `e_{castSucc j} V`**: `(eⱼ ĉ, −eⱼ b̂)` for `V` with components `(b, c)`. -/
theorem ckAxisLastComponents_generator_mul (j : Fin n) (V : EuclideanCliffordAlgebra (n + 1)) :
    ckAxisLastComponents n (euclideanCliffordGenerator (Fin.castSucc j) * V) =
      (euclideanCliffordGenerator j * CliffordAlgebra.involute (ckAxisLastComponents n V).2,
        -(euclideanCliffordGenerator j *
          CliffordAlgebra.involute (ckAxisLastComponents n V).1)) := by
  rw [euclideanCliffordGenerator, ← snoc_standardBasisVector, ckAxisLastComponents_ι_snoc_mul]
  rfl

/-- The grade involution on the coefficients of a Clifford polynomial. -/
def involuteCoeff (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  TensorProduct.map (CliffordAlgebra.involute (Q := euclideanQuadraticForm n)).toLinearMap
    LinearMap.id

theorem involuteCoeff_involuteCoeff (P : CliffordPolynomial n) :
    involuteCoeff n (involuteCoeff n P) = P := by
  induction P using TensorProduct.inductionOn with
  | tmul a p => simp [involuteCoeff]
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]

/-- **The Dirac operator and the involution on coefficients**: `D(P̂) = −(D P)ˆ`. -/
theorem polynomialDirac_involuteCoeff (P : CliffordPolynomial n) :
    polynomialDirac (involuteCoeff n P) = -involuteCoeff n (polynomialDirac P) := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
    simp only [polynomialDirac_eq_sum_generator, map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change euclideanCliffordGenerator i • polynomialPartialDerivative i
        (CliffordPolynomial.tmul _ _) = -involuteCoeff n (euclideanCliffordGenerator i •
          polynomialPartialDerivative i (CliffordPolynomial.tmul a p))
    rw [polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul]
    simp only [CliffordPolynomial.tmul, TensorProduct.smul_tmul', smul_eq_mul, involuteCoeff,
      TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply, map_mul,
      euclideanCliffordGenerator, CliffordAlgebra.involute_ι, neg_mul, TensorProduct.neg_tmul,
      neg_neg]
  | add P Q hP hQ =>
    rw [map_add, polynomialDirac_add, hP, hQ, polynomialDirac_add, map_add, neg_add]

/-- **The `x`-block Dirac operator in components**: with the axis last,
`(D_x G)₁ = D (G₂)ˆ` and `(D_x G)₂ = −D (G₁)ˆ` on `x₀ = 0`, as polynomials of `ℝⁿ`. -/
theorem axisLastCompPoly_blockDirac (G : CliffordPolynomial (n + 1)) :
    axisLastFstPoly n (blockDirac (firstBlock n 1) G) =
        polynomialDirac (involuteCoeff n (axisLastSndPoly n G)) ∧
      axisLastSndPoly n (blockDirac (firstBlock n 1) G) =
        -polynomialDirac (involuteCoeff n (axisLastFstPoly n G)) := by
  induction G using TensorProduct.inductionOn with
  | tmul a p =>
    rw [blockDirac_apply, firstBlock, Finset.sum_map]
    simp only [map_sum, polynomialDirac_eq_sum_generator, ← Finset.sum_neg_distrib]
    constructor
    · refine Finset.sum_congr rfl fun j _ => ?_
      change axisLastFstPoly n (euclideanCliffordGenerator (Fin.castSucc j) •
          polynomialPartialDerivative (Fin.castSucc j) (CliffordPolynomial.tmul a p)) =
        euclideanCliffordGenerator j • polynomialPartialDerivative j
          (involuteCoeff n (axisLastSndPoly n (CliffordPolynomial.tmul a p)))
      simp only [polynomialPartialDerivative_tmul, CliffordPolynomial.tmul,
        TensorProduct.smul_tmul', smul_eq_mul, axisLastCompPoly, involuteCoeff,
        TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.id_apply, ckAxisLastComponents_generator_mul,
        LinearMap.fst_apply, LinearMap.snd_apply, pderiv_axisLastVarMap]
    · refine Finset.sum_congr rfl fun j _ => ?_
      change axisLastSndPoly n (euclideanCliffordGenerator (Fin.castSucc j) •
          polynomialPartialDerivative (Fin.castSucc j) (CliffordPolynomial.tmul a p)) =
        -(euclideanCliffordGenerator j • polynomialPartialDerivative j
          (involuteCoeff n (axisLastFstPoly n (CliffordPolynomial.tmul a p))))
      simp only [polynomialPartialDerivative_tmul, CliffordPolynomial.tmul,
        TensorProduct.smul_tmul', smul_eq_mul, axisLastCompPoly, involuteCoeff,
        TensorProduct.map_tmul, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.id_apply, ckAxisLastComponents_generator_mul,
        LinearMap.fst_apply, LinearMap.snd_apply, pderiv_axisLastVarMap, TensorProduct.neg_tmul]
  | add G H hG hH =>
    simp only [map_add, hG.1, hG.2, hH.1, hH.2, polynomialDirac_add, neg_add, and_self]

/-- **Monogenic in the `x`-block gives monogenic components**: if `D_x G = 0` with the axis last,
both component polynomials on `x₀ = 0` are monogenic in `ℝⁿ`. -/
theorem polynomialMonogenic_axisLastCompPoly {G : CliffordPolynomial (n + 1)}
    (hG : blockDirac (firstBlock n 1) G = 0) :
    PolynomialMonogenic (axisLastFstPoly n G) ∧ PolynomialMonogenic (axisLastSndPoly n G) := by
  obtain ⟨h1, h2⟩ := axisLastCompPoly_blockDirac G
  rw [hG, map_zero] at h1 h2
  have h2' : polynomialDirac (involuteCoeff n (axisLastFstPoly n G)) = 0 := by
    rw [← neg_eq_zero, ← h2]
  have key : ∀ P : CliffordPolynomial n, polynomialDirac (involuteCoeff n P) = 0 →
      PolynomialMonogenic P := fun P hP => by
    rw [polynomialDirac_involuteCoeff, neg_eq_zero] at hP
    have := congrArg (involuteCoeff n) hP
    rwa [involuteCoeff_involuteCoeff, map_zero] at this
  exact ⟨key _ h2', key _ h1.symm⟩

/-- **The `x`-block Euler operator in components**: freezing the axis variable turns
`E_x = ∑_{j} x_{castSucc j} ∂_{castSucc j}` into the Euler operator of `ℝⁿ`. -/
theorem axisLastCompPoly_blockEuler
    (π : EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (G : CliffordPolynomial (n + 1)) :
    axisLastCompPoly n π (blockEuler (firstBlock n 1) G) =
      polynomialEuler (axisLastCompPoly n π G) := by
  induction G using TensorProduct.inductionOn with
  | tmul a p =>
    rw [blockEuler_apply, firstBlock, Finset.sum_map, polynomialEuler_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change axisLastCompPoly n π (polynomialCoordinateMultiplication (Fin.castSucc j)
        (polynomialPartialDerivative (Fin.castSucc j) (CliffordPolynomial.tmul a p))) =
      polynomialCoordinateMultiplication j (polynomialPartialDerivative j
        (axisLastCompPoly n π (CliffordPolynomial.tmul a p)))
    simp only [polynomialPartialDerivative_tmul, polynomialCoordinateMultiplication_tmul,
      CliffordPolynomial.tmul, axisLastCompPoly, TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply, map_mul, pderiv_axisLastVarMap]
    congr 2
    simp [axisLastVarMap]
  | add G H hG hH =>
    rw [map_add, map_add, hG, hH, map_add]
    simp only [polynomialEuler, map_add]

/-- **`M⁺` of the `x`-block in components**: for `G` monogenic and homogeneous of degree `k` in
the `x`-block (axis last), both component polynomials on `x₀ = 0` lie in `M⁺(n, k)`. -/
theorem axisLastCompPoly_mem_homogeneousMonogenicSubmodule {k : ℕ} {G : CliffordPolynomial (n + 1)}
    (hG : G ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks n 1 0) fun _ => k) :
    axisLastFstPoly n G ∈ homogeneousMonogenicSubmodule n k ∧
      axisLastSndPoly n G ∈ homogeneousMonogenicSubmodule n k := by
  obtain ⟨hD, hE⟩ := hG 0
  have hD' : blockDirac (firstBlock n 1) G = 0 := hD
  have hE' : blockEuler (firstBlock n 1) G = (k : ℝ) • G := hE
  obtain ⟨m1, m2⟩ := polynomialMonogenic_axisLastCompPoly hD'
  have hom : ∀ π : EuclideanCliffordAlgebra n × EuclideanCliffordAlgebra n →ₗ[ℝ]
      EuclideanCliffordAlgebra n, axisLastCompPoly n π G ∈ homogeneousCliffordSubmodule n k :=
    fun π => mem_homogeneous_of_polynomialEuler_eq (by
      rw [← axisLastCompPoly_blockEuler, hE', map_smul])
  exact ⟨(mem_homogeneousMonogenicSubmodule _).2 ⟨hom _, m1⟩,
    (mem_homogeneousMonogenicSubmodule _).2 ⟨hom _, m2⟩⟩

end CliffordAnalysis
