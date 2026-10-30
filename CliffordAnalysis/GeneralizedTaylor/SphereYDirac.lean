/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereDerivative

/-!
# `D(k)` commutes with the `y`-vectors, and `∂_y f_k = (∂_y f)_k`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`: left multiplication by a `y`-vector `e_{a+j}`
anticommutes with `x` and with `∂_x`, so it keeps the polynomials of `T_k`, and on
`L₂(S^{a−1}; Cl_{0,a+b})` it is skew and keeps the space of degree `k`; hence it commutes with
`D(k)` ([DSS92, II.5.2, Definition 5.2.1, p. 269]). With `∂_{y_j} f_k = (∂_{y_j} f)_k`
(`GeneralizedTaylor/SphereDerivative.lean`), this gives the Clifford form
`D_y f_k = (D_y f)_k` off the axis, `D_y = ∑_j e_{a+j} ∂_{y_j}`: the half `∂_y` of the commutation
of `D(k)` with `∂_x + ∂_y` that the source refers to II.1.12.2, Corollary 2.

* `blockDirac_generator_smul`, `blockPosition_generator_smul`, `blockEuler_clifford_smul`,
  `polynomialScalarMul_clifford_smul` — a generator outside the block anticommutes with `∂_x` and
  `x`, and commutes with `E_x` and scalar multiplication.
* `blockProjection_generator_smul` — **`Π(k)(e_{a+j} P) = e_{a+j} Π(k) P`**.
* `coordMulLeft`, `euclideanMulLeft`, `xSphereMulLeft`, `xSphereMulLeft_xSphereContinuousL2` — left
  multiplication on coordinates and on `L₂(S^{a−1}; Cl_{0,a+b})`.
* `inner_xSphereMulLeft_generator` — a generator is skew: `⟪e u, w⟫ = −⟪u, e w⟫`.
* `xSphereRestrictCoord_clifford_smul`, `xSphereMulLeft_mem_xSphereDegreeL2` — `e_{a+j}` keeps the
  space of degree `k`.
* `xSphereDegreeProjection_xSphereMulLeft` — **`D(k)(e_{a+j} u) = e_{a+j} D(k) u`**.
* `offAxisGeneralizedTaylorFunction_generator_mul`, `offAxisGeneralizedTaylorFunction_sum` —
  `(e_{a+j} f)_k = e_{a+j} f_k` and additivity off the axis.
* `yDirac`, `yDirac_offAxisGeneralizedTaylorFunction` — **`D_y f_k = (D_y f)_k`** off the axis.

## Deviations from the source

Derivatives through the coordinates; only the `y` half of the commutation with the Dirac operator.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-! ## On polynomials -/

/-- A generator outside the block `S` anticommutes with `∂_{x_S}`. -/
theorem blockDirac_generator_smul {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    (P : CliffordPolynomial n) :
    blockDirac S (euclideanCliffordGenerator j • P) =
      -(euclideanCliffordGenerator j • blockDirac S P) := by
  rw [blockDirac_apply, blockDirac_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  rw [map_smul, smul_smul, smul_smul, ← neg_smul]
  congr 1
  have h := euclideanCliffordGenerator_anticommute hij
  rw [eq_neg_iff_add_eq_zero]
  exact h

/-- A generator outside the block `S` anticommutes with `x_S`. -/
theorem blockPosition_generator_smul {n : ℕ} {S : Finset (Fin n)} {j : Fin n} (hj : j ∉ S)
    (P : CliffordPolynomial n) :
    blockPosition S (euclideanCliffordGenerator j • P) =
      -(euclideanCliffordGenerator j • blockPosition S P) := by
  rw [blockPosition_apply, blockPosition_apply, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  rw [map_smul, smul_smul, smul_smul, ← neg_smul]
  congr 1
  have h := euclideanCliffordGenerator_anticommute hij
  rw [eq_neg_iff_add_eq_zero]
  exact h

theorem blockEuler_clifford_smul {n : ℕ} (S : Finset (Fin n)) (c : EuclideanCliffordAlgebra n)
    (P : CliffordPolynomial n) : blockEuler S (c • P) = c • blockEuler S P := by
  rw [blockEuler_apply, blockEuler_apply, Finset.smul_sum]
  simp only [map_smul]

theorem polynomialScalarMul_clifford_smul {n : ℕ} (g : MvPolynomial (Fin n) ℝ)
    (c : EuclideanCliffordAlgebra n) (P : CliffordPolynomial n) :
    polynomialScalarMul g (c • P) = c • polynomialScalarMul g P :=
  map_smul _ _ _

/-- **`Π(k)` commutes with left multiplication by a `y`-vector** `e_{a+j}`: it anticommutes with
`x` and with `∂_x`, so it carries the pieces `r_x^{2i} x^σ P`, `P ∈ M⁺(k)`, to `± r_x^{2i} x^σ e P`,
`e P ∈ M⁺(k)`. -/
theorem blockProjection_generator_smul (ha : 0 < a) (hb : 0 < b) (k : ℕ) (j : Fin b)
    (P : CliffordPolynomial (a + b)) :
    blockProjection (twoBlocks a b) 0 k (euclideanCliffordGenerator (Fin.natAdd a j) • P) =
      euclideanCliffordGenerator (Fin.natAdd a j) • blockProjection (twoBlocks a b) 0 k P := by
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hne : ∀ _ : Fin 1, (twoBlocks a b 0).Nonempty := fun _ => twoBlocks_nonempty ha hb 0
  have hj : Fin.natAdd a j ∉ twoBlocks a b 0 := natAdd_not_mem_firstBlock j
  set e := euclideanCliffordGenerator (n := a + b) (Fin.natAdd a j) with he
  refine polyaxialFischer_induction hdisj hne (motive := fun P =>
    blockProjection (twoBlocks a b) 0 k (e • P) = e • blockProjection (twoBlocks a b) 0 k P)
    (fun i s l F hF => ?_) (by simp) (fun P Q hP hQ => by
      rw [smul_add, map_add, hP, hQ, map_add, smul_add]) P
  have hi : i = Finsupp.single 0 (i 0) := by
    refine Finsupp.ext fun j => ?_
    rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  have hs : s = fun _ => s 0 := funext fun j => by rw [Subsingleton.elim j 0]
  -- `e • F ∈ M⁺(l)`
  have hF' : e • F ∈ blockMonogenicSubmodule (fun _ : Fin 1 => twoBlocks a b 0) l := fun t => by
    obtain ⟨hD, hE⟩ := hF t
    refine ⟨?_, ?_⟩
    · rw [blockDirac_generator_smul hj, hD, smul_zero, neg_zero]
    · rw [blockEuler_clifford_smul, hE, smul_comm]
  -- `e • (r^{2i} x^σ F) = ± r^{2i} x^σ (e • F)`
  have hiter : ∀ m : ℕ, e • (blockPosition (twoBlocks a b 0))^[m] F =
      ((-1 : ℝ) ^ m) • (blockPosition (twoBlocks a b 0))^[m] (e • F) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h := blockPosition_generator_smul hj ((blockPosition (twoBlocks a b 0))^[m] F)
      rw [ih, LinearMap.map_smul_of_tower] at h
      have h2 : e • blockPosition (twoBlocks a b 0) ((blockPosition (twoBlocks a b 0))^[m] F) =
          -(((-1 : ℝ) ^ m) • blockPosition (twoBlocks a b 0)
            ((blockPosition (twoBlocks a b 0))^[m] (e • F))) := by
        rw [h, neg_neg]
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h2, pow_succ]
      module
  have hpiece : ∀ G, polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s G =
      polynomialScalarMul (blockRadiusSq (twoBlocks a b 0) ^ i 0)
        ((blockPosition (twoBlocks a b 0))^[(s 0).toNat] G) := fun G => by
    rw [hi, hs, polyaxialFischerPiece_singleBlock, Finsupp.single_eq_same]
  have hepiece : e • polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s F =
      ((-1 : ℝ) ^ (s 0).toNat) •
        polyaxialFischerPiece (fun _ : Fin 1 => twoBlocks a b 0) i s (e • F) := by
    rw [hpiece, hpiece, ← polynomialScalarMul_clifford_smul, hiter, LinearMap.map_smul_of_tower]
  rw [hepiece, LinearMap.map_smul_of_tower]
  simp only [blockProjection]
  rw [polyaxialProjection_piece hdisj hne _ l i s hF',
    polyaxialProjection_piece hdisj hne _ l i s hF]
  split_ifs
  · exact hepiece.symm
  · simp

/-! ## On `L₂(S^{a−1}; Cl_{0,a+b})` -/

/-- Left multiplication by `c`, on coordinates. -/
def coordMulLeft (c : EuclideanCliffordAlgebra (a + b)) :
    EuclideanCliffordCoordinates (a + b) →L[ℝ] EuclideanCliffordCoordinates (a + b) :=
  LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv (a + b)).toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ c ∘ₗ (euclideanCliffordCoordinateEquiv (a + b)).symm.toLinearMap)

theorem coordMulLeft_apply (c p : EuclideanCliffordAlgebra (a + b)) :
    coordMulLeft c (𝔈 p) = 𝔈 (c * p) := by
  simp [coordMulLeft]

/-- Left multiplication by `c`, on Euclidean coordinates. -/
def euclideanMulLeft (c : EuclideanCliffordAlgebra (a + b)) :
    EuclideanSpace ℝ (Finset (Fin (a + b))) →L[ℝ] EuclideanSpace ℝ (Finset (Fin (a + b))) :=
  (cliffordCoordinatesEuclideanEquiv (a + b)).toContinuousLinearMap ∘L coordMulLeft c ∘L
    (cliffordCoordinatesEuclideanEquiv (a + b)).symm.toContinuousLinearMap

/-- Left multiplication by `c`, on `L₂(S^{a−1}; Cl_{0,a+b})`. -/
def xSphereMulLeft (c : EuclideanCliffordAlgebra (a + b)) : XSphereL2 a b →L[ℝ] XSphereL2 a b :=
  (euclideanMulLeft c).compLpL 2 (sphereMeasure a)

theorem xSphereMulLeft_xSphereContinuousL2 (c : EuclideanCliffordAlgebra (a + b))
    (F : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) :
    xSphereMulLeft c (xSphereContinuousL2 a b F) =
      xSphereContinuousL2 a b ⟨fun ω => coordMulLeft c (F ω),
        (coordMulLeft c).continuous.comp F.continuous⟩ := by
  refine Lp.ext ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (μ := sphereMeasure a) (p := 2)
      (euclideanMulLeft c) (xSphereContinuousL2 a b F), xSphereContinuousL2_ae_eq F,
    xSphereContinuousL2_ae_eq ⟨fun ω => coordMulLeft c (F ω),
      (coordMulLeft c).continuous.comp F.continuous⟩] with ω h₁ h₂ h₃
  change (euclideanMulLeft c).compLpL 2 (sphereMeasure a) _ ω = _
  rw [h₁, h₃, h₂]
  simp [euclideanMulLeft]

/-- **A `y`-vector is skew**: `⟪e u, w⟫ = −⟪u, e w⟫` on `L₂(S^{a−1}; Cl_{0,a+b})`, as `ē = −e`. -/
theorem inner_xSphereMulLeft_generator (j : Fin (a + b)) (u w : XSphereL2 a b) :
    inner ℝ (xSphereMulLeft (euclideanCliffordGenerator j) u) w =
      -inner ℝ u (xSphereMulLeft (euclideanCliffordGenerator j) w) := by
  set e := euclideanCliffordGenerator (n := a + b) j
  set T := euclideanMulLeft (a := a) (b := b) e with hT
  have hpt : ∀ v w : EuclideanSpace ℝ (Finset (Fin (a + b))),
      inner ℝ (T v) w = -inner ℝ v (T w) := by
    intro v w
    obtain ⟨p, rfl⟩ : ∃ p, cliffordCoordinatesEuclideanEquiv (a + b) (𝔈 p) = v :=
      ⟨(euclideanCliffordCoordinateEquiv (a + b)).symm
        ((cliffordCoordinatesEuclideanEquiv (a + b)).symm v), by simp⟩
    obtain ⟨q, rfl⟩ : ∃ q, cliffordCoordinatesEuclideanEquiv (a + b) (𝔈 q) = w :=
      ⟨(euclideanCliffordCoordinateEquiv (a + b)).symm
        ((cliffordCoordinatesEuclideanEquiv (a + b)).symm w), by simp⟩
    have hTp : ∀ r, T (cliffordCoordinatesEuclideanEquiv (a + b) (𝔈 r)) =
        cliffordCoordinatesEuclideanEquiv (a + b) (𝔈 (e * r)) := fun r => by
      simp [hT, euclideanMulLeft, coordMulLeft_apply]
    rw [hTp, hTp, inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv,
      inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv, cliffordConj_mul,
      cliffordConj_generator, ← map_neg]
    congr 1
    noncomm_ring
  rw [L2.inner_def, L2.inner_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (μ := sphereMeasure a) (p := 2) T u,
    ContinuousLinearMap.coeFn_compLpL (μ := sphereMeasure a) (p := 2) T w] with ω h₁ h₂
  change inner ℝ ((T.compLpL 2 (sphereMeasure a) u) ω) (w ω) =
    -inner ℝ (u ω) ((T.compLpL 2 (sphereMeasure a) w) ω)
  rw [h₁, h₂]
  exact hpt _ _

theorem xSphereRestrictCoord_clifford_smul (ρ : ℝ) (y : EuclideanPoint b)
    (c : EuclideanCliffordAlgebra (a + b)) (P : CliffordPolynomial (a + b)) :
    xSphereRestrictCoord (a := a) ρ y (c • P) =
      ⟨fun ω => coordMulLeft c (xSphereRestrictCoord ρ y P ω),
        (coordMulLeft c).continuous.comp (xSphereRestrictCoord ρ y P).continuous⟩ := by
  ext ω t
  simp only [xSphereRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    cliffordPolynomialRealize_clifford_smul, Pi.smul_apply, smul_eq_mul, coordMulLeft_apply]

/-- **A `y`-vector keeps the space of degree `k`.** -/
theorem xSphereMulLeft_mem_xSphereDegreeL2 (ha : 0 < a) (hb : 0 < b) (k : ℕ) (j : Fin b)
    {u : XSphereL2 a b} (hu : u ∈ xSphereDegreeL2 a b k) :
    xSphereMulLeft (euclideanCliffordGenerator (Fin.natAdd a j)) u ∈ xSphereDegreeL2 a b k := by
  rw [xSphereDegreeL2_eq ha hb] at hu ⊢
  obtain ⟨P, rfl⟩ := hu
  refine ⟨euclideanCliffordGenerator (Fin.natAdd a j) • P, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
  rw [blockProjection_generator_smul ha hb, xSphereRestrictCoord_clifford_smul,
    xSphereMulLeft_xSphereContinuousL2]

/-- **`D(k)` commutes with left multiplication by a `y`-vector** `e_{a+j}`: it is skew and keeps
the space of degree `k`, hence its orthogonal complement. -/
theorem xSphereDegreeProjection_xSphereMulLeft (ha : 0 < a) (hb : 0 < b) (k : ℕ) (j : Fin b)
    (u : XSphereL2 a b) :
    xSphereDegreeProjection k (xSphereMulLeft (euclideanCliffordGenerator (Fin.natAdd a j)) u) =
      xSphereMulLeft (euclideanCliffordGenerator (Fin.natAdd a j))
        (xSphereDegreeProjection k u) := by
  have hmem : ∀ v ∈ xSphereDegreeL2 a b k,
      xSphereMulLeft (euclideanCliffordGenerator (Fin.natAdd a j)) v ∈ xSphereDegreeL2 a b k :=
    fun v hv => xSphereMulLeft_mem_xSphereDegreeL2 ha hb k j hv
  have hP : ∀ v, xSphereDegreeProjection (a := a) (b := b) k v =
      (xSphereDegreeL2 a b k).starProjection v := fun v => rfl
  rw [hP, hP]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hmem _ (Submodule.starProjection_apply_mem _ u)) fun w hw => ?_
  have hsub := (xSphereMulLeft (a := a) (b := b)
    (euclideanCliffordGenerator (Fin.natAdd a j))).map_sub u
      ((xSphereDegreeL2 a b k).starProjection u)
  rw [← hsub, inner_xSphereMulLeft_generator (a := a) (b := b) (Fin.natAdd a j), neg_eq_zero]
  have horth := Submodule.sub_starProjection_mem_orthogonal (K := xSphereDegreeL2 a b k) u
  exact (Submodule.mem_orthogonal' _ _).1 horth _ (hmem w hw)

/-! ## On the functions: `D_y f_k = (D_y f)_k` -/

/-- **`(e_{a+j} f)_k = e_{a+j} f_k` off the axis.** -/
theorem offAxisGeneralizedTaylorFunction_generator_mul (ha : 0 < a) (hb : 0 < b)
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ) (j : Fin b)
    {z : EuclideanPoint (a + b)} (hx : ‖axialXPart z‖ ≠ 0)
    (hc : Continuous fun ω : unitSphere a =>
      𝔈 (f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω))) :
    offAxisGeneralizedTaylorFunction ha hb
        (fun w => euclideanCliffordGenerator (Fin.natAdd a j) * f w) k z =
      euclideanCliffordGenerator (Fin.natAdd a j) *
        offAxisGeneralizedTaylorFunction ha hb f k z := by
  obtain ⟨e, he⟩ : ∃ e, e = euclideanCliffordGenerator (n := a + b) (Fin.natAdd a j) := ⟨_, rfl⟩
  rw [← he]
  have hc' : Continuous fun ω : unitSphere a =>
      𝔈 (e * f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) :=
    ((coordMulLeft e).continuous.comp hc).congr fun ω => coordMulLeft_apply _ _
  have hL : xSphereFunctionL2 (fun w => e * f w) ‖axialXPart z‖ (axialYPart z) =
      xSphereMulLeft e (xSphereFunctionL2 f ‖axialXPart z‖ (axialYPart z)) := by
    rw [xSphereFunctionL2_of_continuous (f := fun w => e * f w) hc',
      xSphereFunctionL2_of_continuous hc, xSphereMulLeft_xSphereContinuousL2]
    congr 1
    ext ω t
    simp [coordMulLeft_apply]
  have hrep : xSphereDegreeRep ha hb k
      (xSphereMulLeft e (xSphereFunctionL2 f ‖axialXPart z‖ (axialYPart z))) =
      ⟨fun ω => coordMulLeft e (xSphereDegreeRep ha hb k
        (xSphereFunctionL2 f ‖axialXPart z‖ (axialYPart z)) ω),
        (coordMulLeft e).continuous.comp (ContinuousMap.continuous _)⟩ := by
    refine xSphereDegreeRep_eq ha hb k ?_
    rw [← xSphereMulLeft_xSphereContinuousL2, xSphereContinuousL2_xSphereDegreeRep, he,
      xSphereDegreeProjection_xSphereMulLeft ha hb k j]
  simp only [offAxisGeneralizedTaylorFunction, ne_eq, hx, not_false_eq_true, ↓reduceDIte]
  rw [hL, hrep]
  simp only [ContinuousMap.coe_mk]
  apply (euclideanCliffordCoordinateEquiv (a + b)).injective
  rw [LinearEquiv.apply_symm_apply, ← coordMulLeft_apply, LinearEquiv.apply_symm_apply]

/-- **`f ↦ f_k` is additive off the axis** on functions continuous on the sphere. -/
theorem offAxisGeneralizedTaylorFunction_sum (ha : 0 < a) (hb : 0 < b) {ι : Type*}
    (t : Finset ι) (g : ι → EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ)
    {z : EuclideanPoint (a + b)} (hx : ‖axialXPart z‖ ≠ 0)
    (hc : ∀ i, Continuous fun ω : unitSphere a =>
      𝔈 (g i (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω))) :
    offAxisGeneralizedTaylorFunction ha hb (fun w => ∑ i ∈ t, g i w) k z =
      ∑ i ∈ t, offAxisGeneralizedTaylorFunction ha hb (g i) k z := by
  have hcs : Continuous fun ω : unitSphere a =>
      𝔈 (∑ i ∈ t, g i (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) :=
    (continuous_finsetSum _ fun i _ => hc i).congr fun ω => (map_sum _ _ _).symm
  have hL : xSphereFunctionL2 (fun w => ∑ i ∈ t, g i w) ‖axialXPart z‖ (axialYPart z) =
      ∑ i ∈ t, xSphereFunctionL2 (g i) ‖axialXPart z‖ (axialYPart z) := by
    rw [xSphereFunctionL2_of_continuous (f := fun w => ∑ i ∈ t, g i w) hcs]
    simp only [xSphereFunctionL2_of_continuous (hc _), ← map_sum]
    congr 1
    ext ω s
    simp [map_sum, Finset.sum_apply]
  simp only [offAxisGeneralizedTaylorFunction, ne_eq, hx, not_false_eq_true, ↓reduceDIte, hL,
    map_sum, ContinuousMap.coe_sum, Finset.sum_apply]

/-- `D_y f = ∑_j e_{a+j} ∂_{y_j} f`, through the coordinates. -/
def yDirac (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) :
    EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b) :=
  fun w => ∑ j : Fin b, euclideanCliffordGenerator (Fin.natAdd a j) * yDerivative f j w

/-- **`D_y f_k = (D_y f)_k` off the axis** ([DSS92, II.5.2, p. 269], the half `∂_y` of the
commutation of `D(k)` with `∂_x + ∂_y`): for `f` with `C^∞` coordinates on an open `Ω` whose
spheres `{(|x|ω, y)}` stay in it, `∑_j e_{a+j} ∂_{y_j} f_k = (∑_j e_{a+j} ∂_{y_j} f)_k` at every
point of `Ω` off the axis. -/
theorem yDirac_offAxisGeneralizedTaylorFunction (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (cliffordCoordinates f) Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω)
    (k : ℕ) {z : EuclideanPoint (a + b)} (hz : z ∈ Ω) (hx : ‖axialXPart z‖ ≠ 0) :
    ∑ j : Fin b, euclideanCliffordGenerator (Fin.natAdd a j) *
        (euclideanCliffordCoordinateEquiv (a + b)).symm (deriv (fun t : ℝ =>
          cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k)
            (z + t • axisYDir a j)) 0) =
      offAxisGeneralizedTaylorFunction ha hb (yDirac f) k z := by
  have hcj : ∀ j, Continuous fun ω : unitSphere a =>
      𝔈 (yDerivative f j (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) := fun j =>
    continuous_yDerivative_xSpherePoint hΩ hf j (hsym z hz)
  have hcm : ∀ j : Fin b, Continuous fun ω : unitSphere a =>
      𝔈 (euclideanCliffordGenerator (Fin.natAdd a j) *
        yDerivative f j (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) := fun j =>
    ((coordMulLeft (euclideanCliffordGenerator (Fin.natAdd a j))).continuous.comp
      (hcj j)).congr fun ω => coordMulLeft_apply _ _
  unfold yDirac
  rw [offAxisGeneralizedTaylorFunction_sum ha hb Finset.univ
    (fun j w => euclideanCliffordGenerator (Fin.natAdd a j) * yDerivative f j w) k hx hcm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(hasDerivAt_offAxisGeneralizedTaylorFunction_axisYDir ha hb hΩ hf hsym k j hz hx).deriv,
    offAxisGeneralizedTaylorFunction_generator_mul ha hb _ k j hx (hcj j)]
  simp [cliffordCoordinates_apply]

end CliffordAnalysis
