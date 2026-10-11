/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

import CliffordAnalysis.Spherical.HilbertSum
import CliffordAnalysis.Spherical.PolyaxialLaurentConverse
import CliffordAnalysis.Polynomial.MonogenicDimension
import CliffordAnalysis.Polynomial.SeparatelyMonogenic

/-!
# `L₂(S^{a−1} × S^{b−1}; Cl_{0,a+b})` is the Hilbert sum of the `M_{(k)}`

[DSS92, II.2.2, Theorem 2.2.1, printed "Theorem 1.2.1", pp. 232–234] states that every
`f ∈ L₂(S; V)` on the product of spheres `S = S^{m₁−1} × ⋯ × S^{m_n−1}` admits the orthogonal
decomposition `f = ∑_{(k)} Π_{(k)} f`, where `Π_{(k)} = ∑_σ P^σ_{(k)}` ((2.3), p. 232) and, by
Remarks 2.2.2 (1)–(2) (printed "Remarks 1.2.2", pp. 234–235), the `P^σ_{(k)}` are the orthogonal
projections onto the mutually orthogonal spaces `M^σ_{(k)} = {ω^σ P(ω) : P ∈ M⁰_{(k)}}` and
`Π_{(k)}` the orthogonal projection onto `M_{(k)} = ∑_σ ⊕ M^σ_{(k)}` (p. 231). This file proves
that statement for two blocks, `ℝ^{a+b} = ℝ^a × ℝ^b` and `S = S^{a−1} × S^{b−1}` (the case
`n = 2` that the source's proof writes out, p. 233), with `V = Cl_{0,a+b}`: the `M^σ_{(k)}`,
`σ ∈ {0, 1}²`, `(k) ∈ ℕ²`, form a Hilbert sum of `L₂(S; V)`, and so do the `M_{(k)}`.

## Main results

* `denseRange_biSphereRestrictAlgHom`, `denseRange_biSphereRestrictCoord` —
  **Stone–Weierstrass on `S`**: restrictions of real (Clifford) polynomials on `ℝ^{a+b}` are
  uniformly dense in `C(S, ℝ)` (`C(S, Cl_{0,a+b})`, coordinatewise); the coordinate functions
  separate the points of `S`.
* `BiSphereL2`, `denseRange_biSphereContinuousL2`, `denseRange_biSphereRestrictL2` —
  `L₂(S; Cl_{0,a+b})` as `Lp` with values in the Euclidean coordinates, for the product
  `biSphereMeasure` of the surface measures; continuous functions are dense (the measure is
  finite on a compact metric space), hence so are restrictions of polynomials.
* `inner_biSphereRestrictL2` — the inner product of restricted polynomials is the scalar part
  of the Clifford-valued pairing `biSphereInner` of `Spherical/PolyaxialOrthogonality.lean`.
* `biSphereRestrict_polyaxialFischerPiece` — on `S`, where `r₁ = r₂ = 1`, the piece
  `r^{2i} x^σ P` of the block Fischer decomposition restricts to `ω^σ P(ω)`; hence the
  restriction of every polynomial lies in `∑_{σ,(k)} M^σ_{(k)}`
  (`range_biSphereRestrictL2_le_iSup_biSpherePieceL2`, from `polyaxialFischer_isInternal`).
* `biSpherePieceL2_isHilbertSum` — **`L₂(S; V) = ⨁̂_{σ,(k)} M^σ_{(k)}`**, the spaces
  `M^σ_{(k)}` (`biSpherePieceL2`) finite-dimensional and mutually orthogonal
  (`biSpherePieceL2_isOrtho`, from `biSphereInner_blockPositionMonomial_eq_zero`), their sum
  dense (`iSup_biSpherePieceL2_topologicalClosure`).
* `separatelySphericalMonogenicL2_isHilbertSum` — **`L₂(S; V) = ⨁̂_{(k)} M_{(k)}`**
  ([DSS92, II.2.2, Theorem 2.2.1]); with `Π_{(k)}` the orthogonal projection onto `M_{(k)}`,
  `f = ∑_{(k)} Π_{(k)} f` in `L₂(S; V)` (`hasSum_separatelySphericalMonogenicProjection`), the
  expansion is unique (`separatelySphericalMonogenicProjection_eq_of_hasSum`), Parseval holds
  (`hasSum_norm_sq_separatelySphericalMonogenicProjection`), and `f = ∑_{σ,(k)} P^σ_{(k)} f`
  (`hasSum_biSpherePieceProjection`).

## Conventions and deviations

`V` is `Cl_{0,a+b}` itself, real, as in `Spherical/PolyaxialOrthogonality.lean`; `L₂(S; V)` is
the real Hilbert space of the pairing `∫_S [f̄ g]₀ dΣ`, modelled, as `CliffordSphereL2` in
`Spherical/HilbertSum.lean`, on the Euclidean coordinates of `Cl_{0,a+b}`. `M^σ_{(k)}` is the
space of restrictions `ω^σ P(ω)` of the polynomials `x^σ P`, `P ∈ M⁺_{(k)}`
(`blockMonogenicSubmodule`), which is the source's `{ω^σ P(ω) : P ∈ M⁰_{(k)}}`. The proof is
not the source's: there, the one-sphere decomposition [DSS92, II.1.3, Theorem 1.3.4, p. 165] is
applied in `ω₁` for a.e. fixed `ω₂` and then in `ω₂`, with the projections written through the
kernels `C⁺_{m_j,k_j}` (pp. 233–234); here density comes from Stone–Weierstrass on `S` and the
algebraic block Fischer decomposition `polyaxialFischer_isInternal`, and orthogonality from
`Spherical/PolyaxialOrthogonality.lean`. Only two blocks, `a, b ≥ 1`; any number of blocks is
`Spherical/PolyaxialHilbertSum.lean`.

## What is not here

The integral representation of the projections `P^σ_{(k)}` through the kernels `C⁺_{m_j,k_j}`
((2.2), p. 232) and `Π_{(k)} = Π(k₂) Π(k₁)` (Remarks 2.2.2 (2), p. 235); more than two blocks;
the Lemma of 2.3.1 (`L₂(Ω; V)` on a `Spin(m₁) × ⋯ × Spin(m_n)`-invariant domain, p. 235), of which
the polynomial form and the fixed-radius link are `Spherical/PolyaxialProjection.lean`.

See the reference key in `references.md`.
-/

noncomputable section

open scoped BigOperators
open MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

/-! ## Stone–Weierstrass on `S = S^{a−1} × S^{b−1}` -/

/-- The point `ω = (ω₁, ω₂)` determines `(ω₁, ω₂)`. -/
theorem biSpherePoint_injective : Function.Injective (biSpherePoint (a := a) (b := b)) := by
  intro p q h
  have h₁ : euclideanSpaceEquiv a p.1 = euclideanSpaceEquiv a q.1 := by
    funext i
    simpa [biSpherePoint] using congrFun h (Fin.castAdd b i)
  have h₂ : euclideanSpaceEquiv b p.2 = euclideanSpaceEquiv b q.2 := by
    funext j
    simpa [biSpherePoint] using congrFun h (Fin.natAdd a j)
  exact Prod.ext (Subtype.ext ((euclideanSpaceEquiv a).injective h₁))
    (Subtype.ext ((euclideanSpaceEquiv b).injective h₂))

/-- The `i`-th coordinate function `ω ↦ ωᵢ` on `S ⊂ ℝ^{a+b}`, as a continuous map. -/
def biSphereCoordinate (i : Fin (a + b)) : C(unitSphere a × unitSphere b, ℝ) :=
  ⟨fun p => biSpherePoint p i, (continuous_apply i).comp continuous_biSpherePoint⟩

/-- Restriction of real polynomials on `ℝ^{a+b}` to `S`, as an algebra homomorphism into
`C(S, ℝ)`: the evaluation of polynomials at the coordinate functions. -/
def biSphereRestrictAlgHom (a b : ℕ) :
    MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] C(unitSphere a × unitSphere b, ℝ) :=
  MvPolynomial.aeval biSphereCoordinate

/-- The continuous restriction is evaluation at the point `ω` of `S`. -/
@[simp]
theorem biSphereRestrictAlgHom_apply (p : MvPolynomial (Fin (a + b)) ℝ)
    (q : unitSphere a × unitSphere b) :
    biSphereRestrictAlgHom a b p q = MvPolynomial.eval (biSpherePoint q) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [biSphereRestrictAlgHom]
  | add p r hp hr => simp only [map_add, ContinuousMap.add_apply, hp, hr]
  | mul_X p i hp =>
      simp only [biSphereRestrictAlgHom] at hp ⊢
      rw [map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X, MvPolynomial.eval_mul,
        MvPolynomial.eval_X]
      rfl

/-- **Stone–Weierstrass on `S`**: restrictions of real polynomials on `ℝ^{a+b}` are dense in
`C(S^{a−1} × S^{b−1}, ℝ)`; the coordinate functions separate points. -/
theorem denseRange_biSphereRestrictAlgHom : DenseRange (biSphereRestrictAlgHom a b) :=
  denseRange_aeval_of_injective _ fun _ _ h =>
    biSpherePoint_injective (funext fun i => congrFun h i)

/-- Restriction of Clifford polynomials to `S`, as continuous coordinate functions. -/
def biSphereRestrictCoord (a b : ℕ) :
    CliffordPolynomial (a + b) →ₗ[ℝ]
      C(unitSphere a × unitSphere b, EuclideanCliffordCoordinates (a + b)) where
  toFun P := ⟨fun q => euclideanCliffordCoordinateEquiv (a + b) (biSphereRestrict P q),
    (cliffordPolynomialRealize_smooth P).continuous.comp continuous_biSpherePoint⟩
  map_add' P Q := ContinuousMap.ext fun q => by simp [biSphereRestrict]
  map_smul' c P := ContinuousMap.ext fun q => by simp [biSphereRestrict]

/-- Value of the continuous restriction; true by `rfl`. -/
@[simp]
theorem biSphereRestrictCoord_apply (P : CliffordPolynomial (a + b))
    (q : unitSphere a × unitSphere b) :
    biSphereRestrictCoord a b P q =
      euclideanCliffordCoordinateEquiv (a + b) (biSphereRestrict P q) :=
  rfl

/-- The Clifford polynomial `∑_S e_S p_S` has coordinate functions `p_S` on `S`. -/
theorem biSphereRestrictCoord_sum_tmul (p : Finset (Fin (a + b)) → MvPolynomial (Fin (a + b)) ℝ)
    (q : unitSphere a × unitSphere b) (T : Finset (Fin (a + b))) :
    biSphereRestrictCoord a b
        (∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis (a + b) S) (p S)) q T =
      biSphereRestrictAlgHom a b (p T) q := by
  classical
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [biSphereRestrictCoord_apply, biSphereRestrict,
    euclideanCliffordCoordinateEquiv_realize_tmul,
    euclideanCliffordCoordinateEquiv_euclideanCliffordBasis, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    biSphereRestrictAlgHom_apply]

/-- **Stone–Weierstrass for Clifford-valued functions on `S`**: restrictions of Clifford
polynomials are dense in `C(S, Cl_{0,a+b})`, coordinatewise. -/
theorem denseRange_biSphereRestrictCoord : DenseRange (biSphereRestrictCoord a b) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hcoord : ∀ S : Finset (Fin (a + b)), ∃ p : MvPolynomial (Fin (a + b)) ℝ,
      dist (⟨fun q => f q S, (continuous_apply S).comp f.continuous⟩ :
        C(unitSphere a × unitSphere b, ℝ)) (biSphereRestrictAlgHom a b p) < ε / 2 := fun S =>
    Metric.denseRange_iff.mp denseRange_biSphereRestrictAlgHom _ _ (half_pos hε)
  choose p hp using hcoord
  refine ⟨∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis (a + b) S) (p S), ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (ContinuousMap.dist_le (half_pos hε).le).2 fun q =>
    (dist_pi_le_iff (half_pos hε).le).2 fun T => ?_
  have h := (ContinuousMap.dist_apply_le_dist q).trans (hp T).le
  rwa [biSphereRestrictCoord_sum_tmul]

/-! ## The Hilbert space `L₂(S; Cl_{0,a+b})` -/

/-- **`L₂(S^{a−1} × S^{b−1}; Cl_{0,a+b})`** ([DSS92, II.2.1, p. 230]), the Hilbert space of the
real pairing `∫_S [f̄ g]₀ dΣ`: square-integrable functions on `S`, for `dΣ(ω) = dΣ(ω₁) dΣ(ω₂)`,
with values in the monomial coordinates of `Cl_{0,a+b}`, taken with the Euclidean norm. -/
abbrev BiSphereL2 (a b : ℕ) :=
  Lp (EuclideanSpace ℝ (Finset (Fin (a + b)))) 2 (biSphereMeasure a b)

/-- Continuous coordinate functions on `S`, as classes in `BiSphereL2 a b`. -/
def biSphereContinuousL2 (a b : ℕ) :
    C(unitSphere a × unitSphere b, EuclideanCliffordCoordinates (a + b)) →L[ℝ] BiSphereL2 a b :=
  ((cliffordCoordinatesEuclideanEquiv (a + b)).toContinuousLinearMap.compLpL 2
      (biSphereMeasure a b)).comp
    (ContinuousMap.toLp (E := EuclideanCliffordCoordinates (a + b)) 2 (biSphereMeasure a b) ℝ)

/-- The class of `biSphereContinuousL2 F` is represented by `F`, in Euclidean coordinates. -/
theorem biSphereContinuousL2_ae_eq
    (F : C(unitSphere a × unitSphere b, EuclideanCliffordCoordinates (a + b))) :
    biSphereContinuousL2 a b F =ᵐ[biSphereMeasure a b]
      fun q => cliffordCoordinatesEuclideanEquiv (a + b) (F q) := by
  set L := (cliffordCoordinatesEuclideanEquiv (a + b)).toContinuousLinearMap
  filter_upwards [L.coeFn_compLpL (μ := biSphereMeasure a b) (p := 2)
      (ContinuousMap.toLp (E := EuclideanCliffordCoordinates (a + b)) 2
        (biSphereMeasure a b) ℝ F),
    ContinuousMap.coeFn_toLp (E := EuclideanCliffordCoordinates (a + b)) (𝕜 := ℝ) (p := 2)
      (biSphereMeasure a b) F] with q h₁ h₂
  exact h₁.trans (by rw [h₂]; rfl)

/-- The change of coordinates `Lp (EuclideanCliffordCoordinates) → BiSphereL2` is onto. -/
theorem compLpL_cliffordCoordinatesEuclideanEquiv_surjective :
    Function.Surjective ((cliffordCoordinatesEuclideanEquiv (a + b)).toContinuousLinearMap.compLpL
      2 (biSphereMeasure a b)) := by
  intro g
  set L := (cliffordCoordinatesEuclideanEquiv (a + b)).toContinuousLinearMap
  set L' := (cliffordCoordinatesEuclideanEquiv (a + b)).symm.toContinuousLinearMap
  refine ⟨L'.compLpL 2 (biSphereMeasure a b) g, Lp.ext ?_⟩
  filter_upwards
    [L.coeFn_compLpL (μ := biSphereMeasure a b) (p := 2) (L'.compLpL 2 (biSphereMeasure a b) g),
    L'.coeFn_compLpL (μ := biSphereMeasure a b) (p := 2) g] with q h₁ h₂
  rw [h₁, h₂]
  simp [L, L']

/-- **Continuous functions are dense in `L₂(S; V)`**: the product of the surface measures is
finite on the compact metric space `S`, hence weakly regular. -/
theorem denseRange_biSphereContinuousL2 : DenseRange (biSphereContinuousL2 a b) :=
  compLpL_cliffordCoordinatesEuclideanEquiv_surjective.denseRange.comp
    (ContinuousMap.toLp_denseRange (EuclideanCliffordCoordinates (a + b)) (biSphereMeasure a b) ℝ
      ENNReal.ofNat_ne_top)
    (ContinuousLinearMap.continuous _)

/-- Restriction of Clifford polynomials to `S`, as classes in `L₂(S; V)`. -/
def biSphereRestrictL2 (a b : ℕ) : CliffordPolynomial (a + b) →ₗ[ℝ] BiSphereL2 a b :=
  (biSphereContinuousL2 a b).toLinearMap ∘ₗ biSphereRestrictCoord a b

/-- **Restrictions of polynomials are dense in `L₂(S; V)`.** -/
theorem denseRange_biSphereRestrictL2 : DenseRange (biSphereRestrictL2 a b) :=
  denseRange_biSphereContinuousL2.comp denseRange_biSphereRestrictCoord
    (biSphereContinuousL2 a b).continuous

/-- Polynomials with the same restriction to `S` have the same class in `L₂(S; V)`. -/
theorem biSphereRestrictL2_congr {P Q : CliffordPolynomial (a + b)}
    (h : biSphereRestrict P = biSphereRestrict Q) :
    biSphereRestrictL2 a b P = biSphereRestrictL2 a b Q := by
  have hc : biSphereRestrictCoord a b P = biSphereRestrictCoord a b Q :=
    ContinuousMap.ext fun q => by rw [biSphereRestrictCoord_apply, biSphereRestrictCoord_apply, h]
  simp only [biSphereRestrictL2, LinearMap.comp_apply, hc]

/-- The coordinates of `ω ↦ P̄(ω) Q(ω)` on `S` are continuous. -/
theorem continuous_biSphere_conjMul (P Q : CliffordPolynomial (a + b)) :
    Continuous fun q : unitSphere a × unitSphere b => euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (biSphereRestrict P q) * biSphereRestrict Q q) := by
  have hmul : Continuous (cliffordCoordinateMul (n := a + b)) :=
    LinearMap.continuous_of_finiteDimensional _
  have hP := (biSphereRestrictCoord a b P).continuous
  have hQ := (biSphereRestrictCoord a b Q).continuous
  have hconj : Continuous fun q => euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (biSphereRestrict P q)) := by
    refine ((cliffordConjCoordinates (a + b)).continuous.comp hP).congr fun q => ?_
    simp [cliffordConjCoordinates_apply]
  refine ((hmul.comp hconj).clm_apply hQ).congr fun q => ?_
  simp

/-- **The inner product of `L₂(S; V)` on restricted polynomials is the scalar part of the
Clifford-valued pairing**: `⟪P|_S, Q|_S⟫ = [(P|_S, Q|_S)]₀ = ∫_S [P̄(ω) Q(ω)]₀ dΣ(ω)`. -/
theorem inner_biSphereRestrictL2 (P Q : CliffordPolynomial (a + b)) :
    inner ℝ (biSphereRestrictL2 a b P) (biSphereRestrictL2 a b Q) =
      cliffordScalarCoord (a + b) (biSphereInner (biSphereRestrict P) (biSphereRestrict Q)) := by
  set L : EuclideanCliffordCoordinates (a + b) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (cliffordScalarCoord (a + b) ∘ₗ (euclideanCliffordCoordinateEquiv (a + b)).symm.toLinearMap)
    with hLdef
  have hL : ∀ c, L (euclideanCliffordCoordinateEquiv (a + b) c) = cliffordScalarCoord (a + b) c :=
    fun c => by simp [L]
  have hint : Integrable (fun q => euclideanCliffordCoordinateEquiv (a + b)
      (cliffordConj (biSphereRestrict P q) * biSphereRestrict Q q)) (biSphereMeasure a b) :=
    (continuous_biSphere_conjMul P Q).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [L2.inner_def]
  calc ∫ q, inner ℝ (biSphereRestrictL2 a b P q) (biSphereRestrictL2 a b Q q)
          ∂biSphereMeasure a b
      = ∫ q, L (euclideanCliffordCoordinateEquiv (a + b)
          (cliffordConj (biSphereRestrict P q) * biSphereRestrict Q q)) ∂biSphereMeasure a b := by
        refine integral_congr_ae ?_
        filter_upwards [biSphereContinuousL2_ae_eq (biSphereRestrictCoord a b P),
          biSphereContinuousL2_ae_eq (biSphereRestrictCoord a b Q)] with q h₁ h₂
        change inner ℝ (biSphereContinuousL2 a b (biSphereRestrictCoord a b P) q)
          (biSphereContinuousL2 a b (biSphereRestrictCoord a b Q) q) = _
        rw [h₁, h₂, hL, biSphereRestrictCoord_apply, biSphereRestrictCoord_apply]
        exact inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv _ _
    _ = L (∫ q, euclideanCliffordCoordinateEquiv (a + b)
          (cliffordConj (biSphereRestrict P q) * biSphereRestrict Q q) ∂biSphereMeasure a b) :=
        L.integral_comp_comm hint
    _ = _ := by simp [L, biSphereInner]

/-! ## On `S` the radial factors are `1` -/

/-- **`r_j² = 1` on `S`**: `|ω₁|² = |ω₂|² = 1`. -/
theorem eval_biSpherePoint_blockRadiusSq (q : unitSphere a × unitSphere b) (j : Fin 2) :
    MvPolynomial.eval (biSpherePoint q) (blockRadiusSq (twoBlocks a b j)) = 1 := by
  fin_cases j
  · simp only [twoBlocks, firstBlock, blockRadiusSq]
    simpa [biSpherePoint, euclideanSpaceEquiv] using sum_sq_of_mem_unitSphere q.1.2
  · simp only [twoBlocks, secondBlock, blockRadiusSq]
    simpa [biSpherePoint, euclideanSpaceEquiv] using sum_sq_of_mem_unitSphere q.2.2

/-- **On `S` the piece `r^{2i} x^σ P` of the block Fischer decomposition is `ω^σ P(ω)`**: the
radial factor `r₁^{2i₁} r₂^{2i₂}` is `1` there. -/
theorem biSphereRestrict_polyaxialFischerPiece (i : Fin 2 →₀ ℕ) (s : Fin 2 → Bool)
    (P : CliffordPolynomial (a + b)) :
    biSphereRestrict (polyaxialFischerPiece (twoBlocks a b) i s P) =
      biSphereRestrict (blockPositionMonomial (twoBlocks a b) s P) := by
  funext q
  simp only [biSphereRestrict, polyaxialFischerPiece_apply,
    cliffordPolynomialRealize_polynomialScalarMul, blockRadial_monomial, map_prod, map_pow,
    eval_biSpherePoint_blockRadiusSq, one_pow, Finset.prod_const_one, one_smul]

/-- The class in `L₂(S; V)` of the piece `r^{2i} x^σ P` is that of `x^σ P`. -/
theorem biSphereRestrictL2_polyaxialFischerPiece (i : Fin 2 →₀ ℕ) (s : Fin 2 → Bool)
    (P : CliffordPolynomial (a + b)) :
    biSphereRestrictL2 a b (polyaxialFischerPiece (twoBlocks a b) i s P) =
      biSphereRestrictL2 a b (blockPositionMonomial (twoBlocks a b) s P) :=
  biSphereRestrictL2_congr (biSphereRestrict_polyaxialFischerPiece i s P)

/-! ## The spaces `M^σ_{(k)}` and `M_{(k)}` -/

/-- **`M^σ_{(k)} = {ω^σ P(ω) : P ∈ M⁰_{(k)}}`** ([DSS92, II.2.2, p. 231]) for `S = S^{a−1} ×
S^{b−1}`, as a subspace of `L₂(S; V)`: the restrictions of `x^σ P = x₁^{σ₁} x₂^{σ₂} P` for `P`
inner separately spherical monogenic of degree `(k)` (`blockMonogenicSubmodule`), written as the
pieces `r^0 x^σ P` of the block Fischer decomposition. -/
def biSpherePieceL2 (a b : ℕ) (s : Fin 2 → Bool) (k : Fin 2 → ℕ) :
    Submodule ℝ (BiSphereL2 a b) :=
  (blockMonogenicSubmodule (twoBlocks a b) k).map
    (biSphereRestrictL2 a b ∘ₗ polyaxialFischerPiece (twoBlocks a b) 0 s)

/-- Membership in `M^σ_{(k)}`: the class of some `x^σ P`, `P ∈ M⁺_{(k)}`. -/
theorem mem_biSpherePieceL2 {s : Fin 2 → Bool} {k : Fin 2 → ℕ} {f : BiSphereL2 a b} :
    f ∈ biSpherePieceL2 a b s k ↔ ∃ P ∈ blockMonogenicSubmodule (twoBlocks a b) k,
      biSphereRestrictL2 a b (blockPositionMonomial (twoBlocks a b) s P) = f := by
  simp only [biSpherePieceL2, Submodule.mem_map, LinearMap.comp_apply,
    biSphereRestrictL2_polyaxialFischerPiece]

/-- **`M_{(k)} = ∑_σ ⊕ M^σ_{(k)}`**, the separately spherical monogenics of degree `(k)` on
`S = S^{a−1} × S^{b−1}` ([DSS92, II.2.2, p. 231]), as a subspace of `L₂(S; V)`. -/
def separatelySphericalMonogenicL2 (a b : ℕ) (k : Fin 2 → ℕ) : Submodule ℝ (BiSphereL2 a b) :=
  ⨆ s, biSpherePieceL2 a b s k

/-- The two blocks cover the coordinates of `ℝ^{a+b}`. -/
theorem firstBlock_union_secondBlock : firstBlock a b ∪ secondBlock a b = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  refine Fin.addCases (fun i => Or.inl (castAdd_mem_firstBlock i))
    (fun j => Or.inr (natAdd_mem_secondBlock j)) i

/-- `M⁺_{(k)}` for two covering blocks consists of homogeneous polynomials of degree
`k₁ + k₂`: `E = E₁ + E₂`. -/
theorem blockMonogenicSubmodule_twoBlocks_le (k : Fin 2 → ℕ) :
    blockMonogenicSubmodule (twoBlocks a b) k ≤
      (homogeneousCliffordSubmodule (a + b) (k 0 + k 1)).restrictScalars ℝ := by
  intro P hP
  have hd : Disjoint (firstBlock a b) (secondBlock a b) := twoBlocks_disjoint a b 0 1 (by decide)
  have hE : polynomialEuler P = ((k 0 + k 1 : ℕ) : ℝ) • P := by
    rw [polynomialEuler_eq_blockEuler_add hd firstBlock_union_secondBlock]
    have h0 := (hP 0).2
    have h1 := (hP 1).2
    simp only [twoBlocks, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    rw [h0, h1, Nat.cast_add, add_smul]
  exact mem_homogeneous_of_polynomialEuler_eq hE

instance blockMonogenicSubmodule_twoBlocks.instFiniteDimensional (k : Fin 2 → ℕ) :
    FiniteDimensional ℝ (blockMonogenicSubmodule (twoBlocks a b) k) :=
  Submodule.finiteDimensional_of_le (blockMonogenicSubmodule_twoBlocks_le k)

instance biSpherePieceL2.instFiniteDimensional (s : Fin 2 → Bool) (k : Fin 2 → ℕ) :
    FiniteDimensional ℝ (biSpherePieceL2 a b s k) :=
  Module.Finite.map _ _

instance separatelySphericalMonogenicL2.instFiniteDimensional (k : Fin 2 → ℕ) :
    FiniteDimensional ℝ (separatelySphericalMonogenicL2 a b k) := by
  unfold separatelySphericalMonogenicL2
  infer_instance

/-! ## Orthogonality -/

/-- **The spaces `M^σ_{(k)}` are mutually orthogonal in `L₂(S; V)`** ([DSS92, II.2.2,
Remarks 2.2.2 (1), p. 234], printed "Remarks 1.2.2"), `0 < a`, `0 < b`: `M^σ_{(k)} ⊥ M^τ_{(l)}`
unless `σ = τ` and `(k) = (l)`. -/
theorem biSpherePieceL2_isOrtho (ha : 0 < a) (hb : 0 < b) {s t : Fin 2 → Bool}
    {k l : Fin 2 → ℕ} (h : s ≠ t ∨ k ≠ l) :
    biSpherePieceL2 a b s k ⟂ biSpherePieceL2 a b t l := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro f hf g hg
  obtain ⟨P, hP, rfl⟩ := mem_biSpherePieceL2.1 hf
  obtain ⟨Q, hQ, rfl⟩ := mem_biSpherePieceL2.1 hg
  rw [inner_biSphereRestrictL2, biSphereInner_blockPositionMonomial_eq_zero ha hb
    (fun j => (hP j).1) (fun j => (hP j).2) (fun j => (hQ j).1) (fun j => (hQ j).2) h, map_zero]

/-- **`M_{(k)} ⊥ M_{(l)}` in `L₂(S; V)` for `(k) ≠ (l)`** ([DSS92, II.2.2, Remarks 2.2.2 (2),
p. 235], printed "Remarks 1.2.2"), `0 < a`, `0 < b`. -/
theorem separatelySphericalMonogenicL2_isOrtho (ha : 0 < a) (hb : 0 < b) {k l : Fin 2 → ℕ}
    (hkl : k ≠ l) :
    separatelySphericalMonogenicL2 a b k ⟂ separatelySphericalMonogenicL2 a b l := by
  simp only [separatelySphericalMonogenicL2, Submodule.isOrtho_iSup_left,
    Submodule.isOrtho_iSup_right]
  exact fun s t => biSpherePieceL2_isOrtho ha hb (Or.inr hkl)

/-! ## Density -/

/-- The two blocks are nonempty when `0 < a`, `0 < b`. -/
theorem twoBlocks_nonempty (ha : 0 < a) (hb : 0 < b) (j : Fin 2) : (twoBlocks a b j).Nonempty := by
  fin_cases j
  · exact ⟨_, castAdd_mem_firstBlock (b := b) ⟨0, ha⟩⟩
  · exact ⟨_, natAdd_mem_secondBlock (a := a) ⟨0, hb⟩⟩

/-- **Every polynomial restricts into `∑_{σ,(k)} M^σ_{(k)}`**: by the block Fischer
decomposition, a polynomial is a finite sum of pieces `r^{2i} x^σ P`, `P ∈ M⁺_{(k)}`, and on `S`
each piece is `ω^σ P(ω)`. -/
theorem range_biSphereRestrictL2_le_iSup_biSpherePieceL2 (ha : 0 < a) (hb : 0 < b) :
    LinearMap.range (biSphereRestrictL2 a b) ≤
      ⨆ t : (Fin 2 → Bool) × (Fin 2 → ℕ), biSpherePieceL2 a b t.1 t.2 := by
  rw [LinearMap.range_eq_map, ← (polyaxialFischer_isInternal (twoBlocks a b)
    (twoBlocks_disjoint a b) (twoBlocks_nonempty ha hb)).submodule_iSup_eq_top,
    Submodule.map_iSup]
  refine iSup_le fun t => ?_
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine Submodule.mem_iSup_of_mem (t.2.1, t.2.2) (mem_biSpherePieceL2.2 ⟨P, hP, ?_⟩)
  exact (biSphereRestrictL2_polyaxialFischerPiece t.1 t.2.1 P).symm

/-- **The `M^σ_{(k)}` span a dense subspace of `L₂(S; V)`**, `0 < a`, `0 < b`. -/
theorem iSup_biSpherePieceL2_topologicalClosure (ha : 0 < a) (hb : 0 < b) :
    (⨆ t : (Fin 2 → Bool) × (Fin 2 → ℕ), biSpherePieceL2 a b t.1 t.2).topologicalClosure =
      ⊤ := by
  have h : (LinearMap.range (biSphereRestrictL2 a b)).topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range]
    exact denseRange_biSphereRestrictL2
  exact eq_top_iff.2 (h.ge.trans (Submodule.topologicalClosure_mono
    (range_biSphereRestrictL2_le_iSup_biSpherePieceL2 ha hb)))

/-- **The `M_{(k)}` span a dense subspace of `L₂(S; V)`**, `0 < a`, `0 < b`. -/
theorem iSup_separatelySphericalMonogenicL2_topologicalClosure (ha : 0 < a) (hb : 0 < b) :
    (⨆ k, separatelySphericalMonogenicL2 a b k).topologicalClosure = ⊤ := by
  refine eq_top_iff.2 ((iSup_biSpherePieceL2_topologicalClosure ha hb).ge.trans
    (Submodule.topologicalClosure_mono (iSup_le fun t => ?_)))
  exact le_iSup_of_le t.2 (le_iSup_of_le t.1 le_rfl)

/-! ## The Hilbert sums -/

/-- **`L₂(S; V) = ⨁̂_{σ,(k)} M^σ_{(k)}`** ([DSS92, II.2.2, Theorem 2.2.1 and Remarks 2.2.2 (1),
pp. 232–235], printed "Theorem 1.2.1", "Remarks 1.2.2"), for `S = S^{a−1} × S^{b−1}`, `0 < a`,
`0 < b`: the spaces `M^σ_{(k)}`, `σ ∈ {0, 1}²`, `(k) ∈ ℕ²`, form a Hilbert sum of `L₂(S; V)`. -/
theorem biSpherePieceL2_isHilbertSum (ha : 0 < a) (hb : 0 < b) :
    IsHilbertSum ℝ (fun t : (Fin 2 → Bool) × (Fin 2 → ℕ) => biSpherePieceL2 a b t.1 t.2)
      fun t => (biSpherePieceL2 a b t.1 t.2).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _
    (orthogonalFamily_iff_pairwise.2 fun t t' htt => biSpherePieceL2_isOrtho ha hb (by
      by_contra! h
      exact htt (Prod.ext h.1 h.2)))
    (iSup_biSpherePieceL2_topologicalClosure ha hb).ge

/-- **`L₂(S; V) = ⨁̂_{(k)} M_{(k)}`** ([DSS92, II.2.2, Theorem 2.2.1, printed "Theorem 1.2.1",
pp. 232–234]), for `S = S^{a−1} × S^{b−1}`, `0 < a`, `0 < b`: the spaces of separately
spherical monogenics `M_{(k)}`, `(k) ∈ ℕ²`, form a Hilbert sum of `L₂(S; V)`. -/
theorem separatelySphericalMonogenicL2_isHilbertSum (ha : 0 < a) (hb : 0 < b) :
    IsHilbertSum ℝ (fun k => separatelySphericalMonogenicL2 a b k)
      fun k => (separatelySphericalMonogenicL2 a b k).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _
    (orthogonalFamily_iff_pairwise.2 fun _ _ hkl =>
      separatelySphericalMonogenicL2_isOrtho ha hb hkl)
    (iSup_separatelySphericalMonogenicL2_topologicalClosure ha hb).ge

/-- **`f = ∑_{(k)} Π_{(k)} f`** ([DSS92, II.2.2, Theorem 2.2.1, printed "Theorem 1.2.1",
pp. 232–233]), for `S = S^{a−1} × S^{b−1}`, `0 < a`, `0 < b`: with `Π_{(k)}` the orthogonal
projection of `L₂(S; V)` onto `M_{(k)}` (Remarks 2.2.2 (1), p. 234), every `f ∈ L₂(S; V)` is the
`L₂`-convergent sum of its components. -/
theorem hasSum_separatelySphericalMonogenicProjection (ha : 0 < a) (hb : 0 < b)
    (f : BiSphereL2 a b) :
    HasSum (fun k => (separatelySphericalMonogenicL2 a b k).starProjection f) f :=
  hasSum_starProjection_of_isHilbertSum (separatelySphericalMonogenicL2_isHilbertSum ha hb) f

/-- **The expansion is unique**: if `f = ∑_{(k)} f_{(k)}` with `f_{(k)} ∈ M_{(k)}`, then
`f_{(k)} = Π_{(k)} f`. -/
theorem separatelySphericalMonogenicProjection_eq_of_hasSum (ha : 0 < a) (hb : 0 < b)
    {g : (Fin 2 → ℕ) → BiSphereL2 a b} (hg : ∀ k, g k ∈ separatelySphericalMonogenicL2 a b k)
    {f : BiSphereL2 a b} (hf : HasSum g f) (k : Fin 2 → ℕ) :
    (separatelySphericalMonogenicL2 a b k).starProjection f = g k :=
  starProjection_eq_of_hasSum (separatelySphericalMonogenicL2_isHilbertSum ha hb).OrthogonalFamily
    hg hf k

/-- **Parseval on `S`**: `‖f‖² = ∑_{(k)} ‖Π_{(k)} f‖²`. -/
theorem hasSum_norm_sq_separatelySphericalMonogenicProjection (ha : 0 < a) (hb : 0 < b)
    (f : BiSphereL2 a b) :
    HasSum (fun k => ‖(separatelySphericalMonogenicL2 a b k).starProjection f‖ ^ 2) (‖f‖ ^ 2) :=
  hasSum_norm_sq_starProjection_of_isHilbertSum (separatelySphericalMonogenicL2_isHilbertSum ha hb)
    f

/-- **`f = ∑_{σ,(k)} P^σ_{(k)} f`** ([DSS92, II.2.2, Theorem 2.2.1 and Remarks 2.2.2 (1),
pp. 232–234]), with `P^σ_{(k)}` the orthogonal projection of `L₂(S; V)` onto `M^σ_{(k)}`,
`0 < a`, `0 < b`. -/
theorem hasSum_biSpherePieceProjection (ha : 0 < a) (hb : 0 < b) (f : BiSphereL2 a b) :
    HasSum (fun t : (Fin 2 → Bool) × (Fin 2 → ℕ) => (biSpherePieceL2 a b t.1 t.2).starProjection f)
      f :=
  hasSum_starProjection_of_isHilbertSum (biSpherePieceL2_isHilbertSum ha hb) f

end CliffordAnalysis
