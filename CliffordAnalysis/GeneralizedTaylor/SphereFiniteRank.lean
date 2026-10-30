/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereL2
public import CliffordAnalysis.GeneralizedTaylor.AxialDomain
public import CliffordAnalysis.Analysis.ParametricSmooth

/-!
# `D(k)` has finite rank, and `f_k` as a function off the axis

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`: the space of degree `k` on `S^{a−1}`
(`GeneralizedTaylor/SphereL2.lean`) is finite-dimensional, so the projection `D(k)` of
[DSS92, II.5.2, Definition 5.2.1, p. 269] has finite rank and a continuous representative, and
`f_k(x, y) = (D(k) f(|x| ·, y))(x/|x|)` is a function off the axis `{x = 0}`. It is the glued
generalized Taylor function on the axis region, continuous where `f` is, and `C^∞` where `f` is —
in particular for `f` monogenic — on a domain whose spheres `{(|x|ω, y)}` stay in it.

* `xSphereDegreeSpace_le_map`, `finiteDimensional_xSphereDegreeSpace` — **finite dimension**: on
  `S^{a−1}` a piece `r_x^{2i} x^σ P`, `P ∈ M⁺(k)`, is `x^σ σ₀P`, `σ₀` freezing `y = 0`, a polynomial
  homogeneous of degree `k` or `k + 1` (`mem_homogeneous_blockPosition_iterate`,
  `eval_xSpherePoint_blockRadiusSq`).
* `xSphereDegreeL2_eq`, `finiteDimensional_range_xSphereDegreeProjection` — the space of degree `k`
  is closed, and **`D(k)` has finite rank**.
* `xSphereContinuousL2_injective`, `xSphereDegreeC`, `xSphereDegreeEquiv`, `xSphereDegreeRep`,
  `xSphereContinuousL2_xSphereDegreeRep`, `xSphereDegreeRep_mem`, `xSphereDegreeRep_eq` — **the
  continuous representative of `D(k) u`**, a continuous linear map into `C(S^{a−1})`, valued in the
  restrictions of polynomials of `T_k`, and the only continuous representative.
* `axialXPart`, `axialYPart`, `xSpherePoint_axialXPart`, `firstBlockNormSq_xSpherePoint`,
  `xSpherePoint_mem_ball`
  — `z = (|x| · x/|x|, y)`; a ball centred on the axis contains the sphere of each of its points.
* `offAxisGeneralizedTaylorFunction` — **`f_k` off the axis**, from `D(k)`.
* `offAxisGeneralizedTaylorFunction_eq` — **agreement** with the glued `f_k` on the axis region.
* `continuousOn_offAxisGeneralizedTaylorFunction` — `f_k` is continuous off the axis where `f` is.
* `xSphereDegreeBasis`, `xSphereDegreeBasisRep`, `xSphereDegreeRep_eq_sum`,
  `inner_xSphereDegreeBasis_xSphereFunctionL2` — **the finite-rank formula**
  `f_k(ρω, y) = ∑ᵢ cᵢ(ρ, y) φᵢ(ω)`, `cᵢ(ρ, y) = ∫ ⟪φᵢ(η), f(ρη, y)⟫ dσ(η)`.
* `xSphereParams`, `isOpen_xSphereParams`, `contDiff_appendSmul`, `contDiffOn_xSphereCoefficient`
  — the `cᵢ` are `C^∞` in `(ρ, y)` (`contDiffOn_integral_of_contDiffOn`).
* `contDiffOn_offAxisGeneralizedTaylorFunction`,
  `contDiffOn_offAxisGeneralizedTaylorFunction_of_monogenic`,
  `contDiffOn_cliffordCoordinates_of_monogenic` — **`f_k` is `C^∞` off the axis**.

## Deviations from the source

The source's domain is `SO(p)`-invariant; here the invariance used is that the spheres
`{(|x|ω, y)}` of the points of `Ω` lie in `Ω` (`hsym`). On the axis `f_k` is set to `0`; the glued
`f_k` covers the axis points of the axis region. The monogenicity of `f_k` on all of `Ω` — the
commutation of `D(k)` with `∂_x + ∂_y` ([DSS92, II.5.2, p. 269], referring to II.1.12.2,
Corollary 2) — is not proved.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-! ## The space of degree `k` on `S^{a−1}` is finite-dimensional -/

/-- `x P` has degree one more than `P` in `x` and the same in `y`. -/
theorem mem_homogeneous_blockPosition_iterate {P : CliffordPolynomial (a + b)} {k : ℕ}
    (hx : blockEuler (firstBlock a b) P = (k : ℝ) • P) (hy : blockEuler (secondBlock a b) P = 0)
    (e : ℕ) :
    (blockPosition (firstBlock a b))^[e] P ∈ homogeneousCliffordSubmodule (a + b) (k + e) := by
  have key : ∀ e, blockEuler (firstBlock a b) ((blockPosition (firstBlock a b))^[e] P) =
      ((k + e : ℕ) : ℝ) • (blockPosition (firstBlock a b))^[e] P ∧
      blockEuler (secondBlock a b) ((blockPosition (firstBlock a b))^[e] P) = 0 := by
    intro e
    induction e with
    | zero => simpa using ⟨hx, hy⟩
    | succ e ih =>
      rw [Function.iterate_succ_apply', blockEuler_blockPosition_self, ih.1,
        blockEuler_blockPosition_comm firstBlock_disjoint_secondBlock.symm, ih.2, map_zero,
        LinearMap.map_smul_of_tower]
      refine ⟨?_, rfl⟩
      push_cast
      module
  refine mem_homogeneous_of_polynomialEuler_eq ?_
  rw [polynomialEuler_eq_blockEuler_add firstBlock_disjoint_secondBlock
    firstBlock_union_secondBlock, (key e).1, (key e).2, add_zero]

/-- The polynomials of degree `k` or `k + 1`, a finite-dimensional real space. -/
abbrev degreeKSpace (a b k : ℕ) : Submodule ℝ (CliffordPolynomial (a + b)) :=
  (homogeneousCliffordSubmodule (a + b) k).restrictScalars ℝ ⊔
    (homogeneousCliffordSubmodule (a + b) (k + 1)).restrictScalars ℝ

/-- `r_x² = 1` on `{(ω, 0)}`. -/
theorem eval_xSpherePoint_blockRadiusSq (ω : unitSphere a) :
    MvPolynomial.eval (xSpherePoint 1 (0 : EuclideanPoint b) ω)
      (blockRadiusSq (firstBlock a b)) = 1 := by
  have h := ω.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at h
  have h2 : ∑ i, ‖(ω : EuclideanSpace ℝ (Fin a)) i‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) h
    simp only [one_pow] at this
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  simp only [blockRadiusSq, firstBlock, Finset.sum_map, Fin.castAddEmb_apply, map_sum, map_pow,
    MvPolynomial.eval_X, xSpherePoint, Fin.append_left, one_smul]
  rw [← h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  rfl

/-- **On `S^{a−1}`, every polynomial of `T_k` is a polynomial of degree `k` or `k + 1`**: a piece
`r_x^{2i} x^σ P`, `P ∈ M⁺(k)`, restricts to `x^σ σ₀P`, `σ₀` freezing `y = 0`. -/
theorem xSphereDegreeSpace_le_map (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    xSphereDegreeSpace (a := a) (b := b) k 1 0 ≤ (degreeKSpace a b k).map
      ((xSphereContinuousL2 a b).toLinearMap ∘ₗ xSphereRestrictCoord (a := a) 1 0) := by
  have hdisj := singleBlock_disjoint (twoBlocks a b 0)
  have hne : ∀ _ : Fin 1, (twoBlocks a b 0).Nonempty := fun _ => twoBlocks_nonempty ha hb 0
  rintro _ ⟨P, rfl⟩
  simp only [LinearMap.coe_comp, Function.comp_apply]
  refine polyaxialFischer_induction hdisj hne (motive := fun P =>
    (xSphereContinuousL2 a b) (xSphereRestrictCoord 1 0 (blockProjection (twoBlocks a b) 0 k P)) ∈
      (degreeKSpace a b k).map
        ((xSphereContinuousL2 a b).toLinearMap ∘ₗ xSphereRestrictCoord (a := a) 1 0))
    (fun i s l F hF => ?_) (by simp) (fun P Q hP hQ => by
      simpa only [map_add] using Submodule.add_mem _ hP hQ) P
  simp only [blockProjection]
  rw [polyaxialProjection_piece hdisj hne _ l i s hF]
  split_ifs with hl
  swap
  · simp
  subst hl
  have hi : i = Finsupp.single 0 (i 0) := by
    refine Finsupp.ext fun j => ?_
    rw [Subsingleton.elim j 0, Finsupp.single_eq_same]
  have hs : s = fun _ => s 0 := funext fun j => by rw [Subsingleton.elim j 0]
  have h20 : twoBlocks a b 0 = firstBlock a b := rfl
  rw [hi, hs, polyaxialFischerPiece_singleBlock, h20]
  -- the piece restricts like `x^σ σ₀ F`
  set G := (blockPosition (firstBlock a b))^[(s 0).toNat] (freezeSecondPoly 0 F) with hG
  have hF0 := freezeSecondPoly_mem (0 : EuclideanPoint b) (k := k) hF
  have hGmem : G ∈ degreeKSpace a b k := by
    have hm := mem_homogeneous_blockPosition_iterate (P := freezeSecondPoly 0 F) (k := k)
      (hF0 0).2 (blockEuler_secondBlock_freezeSecondPoly 0 F) (s 0).toNat
    rw [hG]
    rcases Bool.eq_false_or_eq_true (s 0) with h | h <;> rw [h] at hm ⊢
    · exact Submodule.mem_sup_right (by simpa using hm)
    · exact Submodule.mem_sup_left (by simpa using hm)
  refine ⟨G, hGmem, ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe]
  congr 1
  ext ω t
  simp only [xSphereRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
  rw [cliffordPolynomialRealize_polynomialScalarMul, map_pow, eval_xSpherePoint_blockRadiusSq,
    one_pow, one_smul]
  have hfr : ∀ e, (blockPosition (firstBlock a b))^[e] (freezeSecondPoly 0 F) =
      freezeSecondPoly 0 ((blockPosition (firstBlock a b))^[e] F) := by
    intro e
    induction e with
    | zero => rfl
    | succ e ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        freezeSecondPoly_blockPosition_firstBlock]
  have hsl := congrFun (blockSlice_freezeSecondPoly (0 : EuclideanPoint b) 0
    ((blockPosition (firstBlock a b))^[(s 0).toNat] F)) (euclideanSpaceEquiv a ω)
  rw [blockSlice_apply, blockSlice_apply, cliffordCoordinates_apply,
    cliffordCoordinates_apply] at hsl
  rw [hG, hfr]
  simp only [xSpherePoint, one_smul]
  rw [hsl]

/-- **The space of degree `k` on `S^{a−1}` is finite-dimensional.** -/
theorem finiteDimensional_xSphereDegreeSpace (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    FiniteDimensional ℝ (xSphereDegreeSpace (a := a) (b := b) k 1 0) := by
  have : FiniteDimensional ℝ (degreeKSpace a b k) := by
    unfold degreeKSpace; infer_instance
  exact Submodule.finiteDimensional_of_le (xSphereDegreeSpace_le_map ha hb k)

/-- The space of degree `k` is closed, so it is the range of `D(k)`. -/
theorem xSphereDegreeL2_eq (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    xSphereDegreeL2 a b k = xSphereDegreeSpace k 1 0 := by
  have := finiteDimensional_xSphereDegreeSpace (a := a) (b := b) ha hb k
  exact (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq

/-- **`D(k)` has finite rank.** -/
theorem finiteDimensional_range_xSphereDegreeProjection (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    FiniteDimensional ℝ
      (LinearMap.range (xSphereDegreeProjection (a := a) (b := b) k).toLinearMap) := by
  have := finiteDimensional_xSphereDegreeSpace (a := a) (b := b) ha hb k
  refine Submodule.finiteDimensional_of_le (S₂ := xSphereDegreeSpace k 1 0) ?_
  rintro _ ⟨u, rfl⟩
  rw [← xSphereDegreeL2_eq ha hb k]
  exact Submodule.starProjection_apply_mem _ u

/-! ## Continuous representatives -/

/-- Continuous functions with the same class in `L₂` coincide: the surface measure charges every
open set. -/
theorem xSphereContinuousL2_injective :
    Function.Injective (xSphereContinuousL2 a b) := by
  intro F G h
  have h1 := xSphereContinuousL2_ae_eq F
  have h2 := xSphereContinuousL2_ae_eq G
  rw [h] at h1
  have hae : (fun ω => cliffordCoordinatesEuclideanEquiv (a + b) (F ω)) =ᵐ[sphereMeasure a]
      fun ω => cliffordCoordinatesEuclideanEquiv (a + b) (G ω) := h1.symm.trans h2
  have hcF : Continuous fun ω => cliffordCoordinatesEuclideanEquiv (a + b) (F ω) :=
    (cliffordCoordinatesEuclideanEquiv (a + b)).continuous.comp F.continuous
  have hcG : Continuous fun ω => cliffordCoordinatesEuclideanEquiv (a + b) (G ω) :=
    (cliffordCoordinatesEuclideanEquiv (a + b)).continuous.comp G.continuous
  have heq := (hcF.ae_eq_iff_eq (sphereMeasure a) hcG).1 hae
  ext ω t
  have := congrFun heq ω
  rw [(cliffordCoordinatesEuclideanEquiv (a + b)).injective this]

/-- The restrictions to `S^{a−1}` of the polynomials of `T_k`, as continuous functions. -/
def xSphereDegreeC (a b k : ℕ) :
    Submodule ℝ C(unitSphere a, EuclideanCliffordCoordinates (a + b)) :=
  LinearMap.range
    (xSphereRestrictCoord (a := a) (b := b) 1 0 ∘ₗ blockProjection (twoBlocks a b) 0 k)

theorem map_xSphereDegreeC (k : ℕ) :
    (xSphereDegreeC a b k).map (xSphereContinuousL2 a b).toLinearMap =
      xSphereDegreeSpace (a := a) (b := b) k 1 0 := by
  rw [xSphereDegreeC, ← LinearMap.range_comp, xSphereDegreeSpace]

/-- The class map, from the continuous restrictions of `T_k` onto the closed space of degree `k`,
a linear equivalence. -/
def xSphereDegreeEquiv (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    xSphereDegreeC a b k ≃ₗ[ℝ] xSphereDegreeL2 a b k :=
  (LinearEquiv.ofInjective ((xSphereContinuousL2 a b).toLinearMap.domRestrict
    (xSphereDegreeC a b k)) (fun F G h => Subtype.ext (xSphereContinuousL2_injective h))).trans
    (LinearEquiv.ofEq _ _ (by
      rw [LinearMap.range_domRestrict, map_xSphereDegreeC, xSphereDegreeL2_eq ha hb k]))

theorem xSphereContinuousL2_xSphereDegreeEquiv_symm (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (v : xSphereDegreeL2 a b k) :
    xSphereContinuousL2 a b ((xSphereDegreeEquiv ha hb k).symm v) = v := by
  have h := congrArg Subtype.val ((xSphereDegreeEquiv ha hb k).apply_symm_apply v)
  rw [← h]
  rfl

/-- **The continuous representative of `D(k) u`**, a continuous linear map from
`L₂(S^{a−1}; Cl_{0,a+b})` to `C(S^{a−1}, Cl_{0,a+b})`, valued in the restrictions of `T_k`. -/
def xSphereDegreeRep (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    XSphereL2 a b →L[ℝ] C(unitSphere a, EuclideanCliffordCoordinates (a + b)) :=
  have : FiniteDimensional ℝ (xSphereDegreeL2 a b k) := by
    rw [xSphereDegreeL2_eq ha hb k]; exact finiteDimensional_xSphereDegreeSpace ha hb k
  (LinearMap.toContinuousLinearMap ((xSphereDegreeC a b k).subtype ∘ₗ
    (xSphereDegreeEquiv ha hb k).symm.toLinearMap)).comp
    (xSphereDegreeL2 a b k).orthogonalProjectionOnto

/-- `D(k) u` is the class of its representative. -/
theorem xSphereContinuousL2_xSphereDegreeRep (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (u : XSphereL2 a b) :
    xSphereContinuousL2 a b (xSphereDegreeRep ha hb k u) = xSphereDegreeProjection k u := by
  simp only [xSphereDegreeRep, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Submodule.coe_subtype,
    LinearEquiv.coe_coe]
  rw [xSphereContinuousL2_xSphereDegreeEquiv_symm]
  rfl

/-- The representative is the restriction of a polynomial of `T_k`. -/
theorem xSphereDegreeRep_mem (ha : 0 < a) (hb : 0 < b) (k : ℕ) (u : XSphereL2 a b) :
    xSphereDegreeRep ha hb k u ∈ xSphereDegreeC a b k := by
  simp only [xSphereDegreeRep, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, Submodule.coe_subtype,
    LinearEquiv.coe_coe]
  exact Subtype.property _

/-- Any continuous representative of `D(k) u` is the representative. -/
theorem xSphereDegreeRep_eq (ha : 0 < a) (hb : 0 < b) (k : ℕ) {u : XSphereL2 a b}
    {F : C(unitSphere a, EuclideanCliffordCoordinates (a + b))}
    (hF : xSphereContinuousL2 a b F = xSphereDegreeProjection k u) :
    xSphereDegreeRep ha hb k u = F :=
  xSphereContinuousL2_injective ((xSphereContinuousL2_xSphereDegreeRep ha hb k u).trans hF.symm)

/-! ## `f_k` as a function off the axis -/

/-- The block `x` of `z = (x, y)`, in `EuclideanSpace`. -/
def axialXPart (z : EuclideanPoint (a + b)) : EuclideanSpace ℝ (Fin a) :=
  (euclideanSpaceEquiv a).symm fun i => z (Fin.castAdd b i)

/-- The block `y` of `z = (x, y)`. -/
def axialYPart (z : EuclideanPoint (a + b)) : EuclideanPoint b := fun j => z (Fin.natAdd a j)

theorem continuous_axialXPart : Continuous (axialXPart (a := a) (b := b)) :=
  (euclideanSpaceEquiv a).symm.continuous.comp (continuous_pi fun _ => continuous_apply _)

theorem continuous_axialYPart : Continuous (axialYPart (a := a) (b := b)) :=
  continuous_pi fun _ => continuous_apply _

theorem norm_inv_smul_axialXPart {z : EuclideanPoint (a + b)} (h : ‖axialXPart z‖ ≠ 0) :
    ‖‖axialXPart z‖⁻¹ • axialXPart z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]

/-- `z = (ρω, y)` with `ρ = |x|`, `ω = x/|x|`. -/
theorem xSpherePoint_axialXPart {z : EuclideanPoint (a + b)} (h : ‖axialXPart z‖ ≠ 0) :
    xSpherePoint ‖axialXPart z‖ (axialYPart z)
      ⟨‖axialXPart z‖⁻¹ • axialXPart z,
        mem_sphere_zero_iff_norm.2 (norm_inv_smul_axialXPart h)⟩ = z := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [xSpherePoint, Fin.append_left, Pi.smul_apply, smul_eq_mul]
    change ‖axialXPart z‖ * (‖axialXPart z‖⁻¹ * z (Fin.castAdd b i)) = _
    rw [← mul_assoc, mul_inv_cancel₀ h, one_mul]
  · simp [xSpherePoint, axialYPart]

/-- `|x|² = ρ²` on `{(ρω, y)}`. -/
theorem firstBlockNormSq_xSpherePoint (ρ : ℝ) (y : EuclideanPoint b) (ω : unitSphere a) :
    firstBlockNormSq (xSpherePoint ρ y ω) = ρ ^ 2 := by
  have h := ω.2
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq] at h
  have h2 : ∑ i, ‖(ω : EuclideanSpace ℝ (Fin a)) i‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) h
    simp only [one_pow] at this
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at this
  have h3 : ∑ i : Fin a, (euclideanSpaceEquiv a ω i) ^ 2 = 1 := by
    rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  simp only [firstBlockNormSq, xSpherePoint, Fin.append_left, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum, h3, mul_one]

/-- The spheres `{(ρω, y)}` lie in every ball centred on the axis that contains one of their
points. -/
theorem xSpherePoint_mem_ball {c : EuclideanPoint (a + b)} (hc : ∀ i ∈ firstBlock a b, c i = 0)
    {R ρ : ℝ} {y : EuclideanPoint b} {ω₀ : unitSphere a}
    (h₀ : (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω₀) ∈
      ball ((euclideanSpaceEquiv (a + b)).symm c) R) (ω : unitSphere a) :
    (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) ∈
      ball ((euclideanSpaceEquiv (a + b)).symm c) R := by
  rw [mem_ball, dist_eq_norm] at h₀ ⊢
  have hR : 0 ≤ R := (norm_nonneg _).trans h₀.le
  have e₀ := norm_sub_axis_sq hc ((euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω₀))
  have e₁ := norm_sub_axis_sq hc ((euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω))
  simp only [ContinuousLinearEquiv.apply_symm_apply, firstBlockNormSq_xSpherePoint] at e₀ e₁
  have hy : ∀ j : Fin b, (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) (Fin.natAdd a j) =
      (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω₀) (Fin.natAdd a j) := fun j => by
    simp [xSpherePoint]
  simp only [hy] at e₁
  have hsq : ‖(euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) -
      (euclideanSpaceEquiv (a + b)).symm c‖ ^ 2 < R ^ 2 := by
    rw [e₁, ← e₀]
    exact pow_lt_pow_left₀ h₀ (norm_nonneg _) two_ne_zero
  exact (abs_lt_of_sq_lt_sq' hsq hR).2

open Classical in
/-- **The generalized Taylor function of order `k` off the axis** ([DSS92, II.5.2, Definition 5.2.1,
p. 269]): `f_k(x, y) = (D(k) f(ρ ·, y))(x/ρ)`, `ρ = |x| ≠ 0`, read on the continuous
representative of `D(k) f(ρ ·, y)`; `0` on the axis. -/
def offAxisGeneralizedTaylorFunction (ha : 0 < a) (hb : 0 < b)
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ)
    (z : EuclideanPoint (a + b)) : EuclideanCliffordAlgebra (a + b) :=
  if h : ‖axialXPart z‖ ≠ 0 then
    (euclideanCliffordCoordinateEquiv (a + b)).symm
      (xSphereDegreeRep ha hb k (xSphereFunctionL2 f ‖axialXPart z‖ (axialYPart z))
        ⟨‖axialXPart z‖⁻¹ • axialXPart z, mem_sphere_zero_iff_norm.2 (norm_inv_smul_axialXPart h)⟩)
  else 0

/-- **Agreement off the axis**: at every point `(x, y)`, `x ≠ 0`, of an axis ball of `Ω`, the
function `f_k` built from `D(k)` is the glued generalized Taylor function. -/
theorem offAxisGeneralizedTaylorFunction_eq (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {c : EuclideanPoint (a + b)} {R : ℝ}
    (hcR : IsAxisBallIn Ω c R) (k : ℕ) {z : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm z ∈ ball ((euclideanSpaceEquiv (a + b)).symm c) R)
    (hx : ‖axialXPart z‖ ≠ 0) :
    offAxisGeneralizedTaylorFunction ha hb f k z = generalizedTaylorFunctionOn Ω f k z := by
  set ω₀ : unitSphere a := ⟨‖axialXPart z‖⁻¹ • axialXPart z, mem_sphere_zero_iff_norm.2
    (norm_inv_smul_axialXPart hx)⟩ with hω₀
  have hz' := xSpherePoint_axialXPart hx
  rw [← hω₀] at hz'
  have hS : ∀ ω : unitSphere a, (euclideanSpaceEquiv (a + b)).symm
      (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω) ∈
        ball ((euclideanSpaceEquiv (a + b)).symm c) R :=
    xSpherePoint_mem_ball hcR.1 (ω₀ := ω₀) (by rwa [hz'])
  obtain ⟨hk, heq⟩ := sphereGeneralizedTaylorFunction_eq ha hb hΩ hf hD hcR hS k
  rw [sphereGeneralizedTaylorFunction_eq_xSphereDegreeProjection ha hb f k hx] at heq
  have hrep := xSphereDegreeRep_eq ha hb k heq.symm
  rw [offAxisGeneralizedTaylorFunction]
  simp only [ne_eq, hx, not_false_eq_true, ↓reduceDIte]
  rw [← hω₀, hrep]
  change (euclideanCliffordCoordinateEquiv (a + b)).symm
    (𝔈 (generalizedTaylorFunctionOn Ω f k (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω₀))) = _
  rw [LinearEquiv.symm_apply_apply, hz']

/-- **`f_k` is continuous off the axis** on a domain whose spheres `{(|x|ω, y)}` stay in it (the
source's `SO(a)`-invariance), where `f` is continuous: `D(k) f(ρ ·, y)` depends continuously on
`(ρ, y)` in `L₂`, and the representative map is continuous into `C(S^{a−1})`. -/
theorem continuousOn_offAxisGeneralizedTaylorFunction (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hf : ContinuousOn (cliffordCoordinates f) Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω) (k : ℕ) :
    ContinuousOn (cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k))
      {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} := by
  obtain ⟨S, hSdef⟩ : ∃ S : Set (EuclideanPoint (a + b)), S = {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} :=
    ⟨_, rfl⟩
  rw [← hSdef]
  have hρy : Continuous fun z : EuclideanPoint (a + b) => (‖axialXPart z‖, axialYPart z) :=
    continuous_axialXPart.norm.prodMk continuous_axialYPart
  have hU : ContinuousOn ((fun p : ℝ × EuclideanPoint b => xSphereFunctionL2 (a := a) f p.1 p.2) ∘
      fun z : EuclideanPoint (a + b) => (‖axialXPart z‖, axialYPart z)) S := by
    have h := continuousOn_xSphereFunctionL2 (a := a) hf
      (W := (fun z : EuclideanPoint (a + b) => (‖axialXPart z‖, axialYPart z)) '' S) (by
        rintro p ⟨z, hz, rfl⟩ ω
        rw [hSdef] at hz
        exact hsym z hz.1 ω)
    exact h.comp hρy.continuousOn (Set.mapsTo_image _ _)
  have hG := (xSphereDegreeRep ha hb k).continuous.comp_continuousOn hU
  rw [continuousOn_iff_continuous_domRestrict] at hG ⊢
  have hS2 : ∀ z : S, ‖axialXPart z.1‖ ≠ 0 := fun z => by
    have h : (z : EuclideanPoint (a + b)) ∈ {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} := hSdef ▸ z.2
    exact h.2
  have hω : Continuous fun z : S => (⟨‖axialXPart z.1‖⁻¹ • axialXPart z.1,
      mem_sphere_zero_iff_norm.2 (norm_inv_smul_axialXPart (hS2 z))⟩ : unitSphere a) :=
    Continuous.subtype_mk (((continuous_axialXPart.norm.comp continuous_subtype_val).inv₀
      hS2).smul (continuous_axialXPart.comp continuous_subtype_val)) _
  refine (continuous_eval.comp (hG.prodMk hω)).congr fun z => ?_
  simp only [Set.domRestrict_apply, Function.comp_apply, cliffordCoordinates_apply,
    offAxisGeneralizedTaylorFunction, ne_eq, hS2 z, not_false_eq_true, ↓reduceDIte,
    LinearEquiv.apply_symm_apply]

/-! ## The finite-rank formula and smoothness -/

theorem finiteDimensional_xSphereDegreeL2 (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    FiniteDimensional ℝ (xSphereDegreeL2 a b k) := by
  rw [xSphereDegreeL2_eq ha hb k]; exact finiteDimensional_xSphereDegreeSpace ha hb k

/-- An orthonormal basis `(bᵢ)` of the space of degree `k`. -/
def xSphereDegreeBasis (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    OrthonormalBasis (Fin (Module.finrank ℝ (xSphereDegreeL2 a b k))) ℝ (xSphereDegreeL2 a b k) :=
  have := finiteDimensional_xSphereDegreeL2 ha hb k
  stdOrthonormalBasis ℝ (xSphereDegreeL2 a b k)

/-- The continuous representatives `φᵢ` of the basis vectors. -/
def xSphereDegreeBasisRep (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (i : Fin (Module.finrank ℝ (xSphereDegreeL2 a b k))) :
    C(unitSphere a, EuclideanCliffordCoordinates (a + b)) :=
  xSphereDegreeRep ha hb k (xSphereDegreeBasis ha hb k i)

/-- **`D(k)` in the basis**: `rep (D(k) u) = ∑ᵢ ⟪bᵢ, u⟫ φᵢ`. -/
theorem xSphereDegreeRep_eq_sum (ha : 0 < a) (hb : 0 < b) (k : ℕ) (u : XSphereL2 a b) :
    xSphereDegreeRep ha hb k u = ∑ i, inner ℝ (xSphereDegreeBasis ha hb k i : XSphereL2 a b) u •
      xSphereDegreeBasisRep ha hb k i := by
  have hrep : ∀ v : XSphereL2 a b, xSphereDegreeRep ha hb k v =
      ((xSphereDegreeC a b k).subtype ∘ₗ (xSphereDegreeEquiv ha hb k).symm.toLinearMap)
        ((xSphereDegreeL2 a b k).orthogonalProjectionOnto v) := fun v => rfl
  rw [hrep, (xSphereDegreeBasis ha hb k).orthogonalProjectionOnto_apply_eq_sum, map_sum]
  simp only [map_smul, xSphereDegreeBasisRep, hrep,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- The parameters `(ρ, y)` whose spheres `{(ρω, y)}` lie in `Ω`. -/
def xSphereParams (a : ℕ) (Ω : Set (EuclideanPoint (a + b))) : Set (ℝ × EuclideanPoint b) :=
  {p | ∀ ω : unitSphere a, xSpherePoint p.1 p.2 ω ∈ Ω}

theorem isOpen_xSphereParams {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) :
    IsOpen (xSphereParams a Ω) := by
  have hV : IsOpen {q : (ℝ × EuclideanPoint b) × unitSphere a | xSpherePoint q.1.1 q.1.2 q.2 ∈ Ω} :=
    hΩ.preimage continuous_xSpherePoint_uncurry
  have hC := isClosedMap_fst_of_compactSpace (X := ℝ × EuclideanPoint b) (Y := unitSphere a) _
    hV.isClosed_compl
  convert hC.isOpen_compl using 1
  ext p
  constructor
  · rintro h ⟨q, hq, rfl⟩
    exact hq (h q.2)
  · intro h ω
    by_contra hω
    exact h ⟨(p, ω), hω, rfl⟩

/-- `⟪bᵢ, f(ρ ·, y)⟫ = ∫ ⟪φᵢ(η), f(ρη, y)⟫ dσ(η)`. -/
theorem inner_xSphereDegreeBasis_xSphereFunctionL2 (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (i : Fin (Module.finrank ℝ (xSphereDegreeL2 a b k)))
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {ρ : ℝ} {y : EuclideanPoint b}
    (hc : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ρ y ω))) :
    inner ℝ (xSphereDegreeBasis ha hb k i : XSphereL2 a b) (xSphereFunctionL2 f ρ y) =
      ∑ s, ∫ ω, xSphereDegreeBasisRep ha hb k i ω s * 𝔈 (f (xSpherePoint ρ y ω)) s
        ∂sphereMeasure a := by
  have hb' : (xSphereDegreeBasis ha hb k i : XSphereL2 a b) =
      xSphereContinuousL2 a b (xSphereDegreeBasisRep ha hb k i) := by
    rw [xSphereDegreeBasisRep, xSphereContinuousL2_xSphereDegreeRep, xSphereDegreeProjection,
      sphereDegreeProjection]
    exact (Submodule.starProjection_eq_self_iff.2 (Submodule.coe_mem _)).symm
  rw [hb', xSphereFunctionL2_of_continuous hc, L2.inner_def]
  have hint : ∀ s, Integrable (fun ω : unitSphere a =>
      xSphereDegreeBasisRep ha hb k i ω s * 𝔈 (f (xSpherePoint ρ y ω)) s) (sphereMeasure a) :=
    fun s => (((continuous_apply s).comp (xSphereDegreeBasisRep ha hb k i).continuous).mul
      ((continuous_apply s).comp hc)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [← integral_finsetSum _ fun s _ => hint s]
  refine integral_congr_ae ?_
  filter_upwards [xSphereContinuousL2_ae_eq (xSphereDegreeBasisRep ha hb k i),
    xSphereContinuousL2_ae_eq ⟨_, hc⟩] with ω h₁ h₂
  rw [h₁, h₂, inner_cliffordCoordinatesEuclideanEquiv]
  rfl

/-- `C^∞`, the order `∞` of `ContDiff` (its scoped notation would make `ω` a keyword). -/
local notation "∞'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

/-- The map `((ρ, y), w) ↦ (ρw, y)`. -/
theorem contDiff_appendSmul :
    ContDiff ℝ ∞' fun q : (ℝ × EuclideanPoint b) × EuclideanPoint a =>
      (Fin.append (q.1.1 • q.2) q.1.2 : EuclideanPoint (a + b)) := by
  refine contDiff_pi.2 fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Pi.smul_apply, smul_eq_mul]
    exact (contDiff_fst.comp contDiff_fst).mul ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd)
  · simp only [Fin.append_right]
    exact (contDiff_apply ℝ (fun _ => ℝ) j).comp (contDiff_snd.comp contDiff_fst)

/-- **The coefficients are smooth in `(ρ, y)`**: `(ρ, y) ↦ ∫ φᵢ(η)ₛ f(ρη, y)ₛ dσ(η)` is `C^∞` on the
parameters whose spheres lie in `Ω`, for `f` with `C^∞` coordinates on `Ω` — the derivatives pass
under the integral over the compact sphere (`contDiffOn_integral_of_contDiffOn`). -/
theorem contDiffOn_xSphereCoefficient {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hf : ContDiffOn ℝ ∞' (cliffordCoordinates f) Ω)
    (φ : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) (s : Finset (Fin (a + b))) :
    ContDiffOn ℝ ∞' (fun p : ℝ × EuclideanPoint b =>
      ∫ ω, φ ω s * 𝔈 (f (xSpherePoint p.1 p.2 ω)) s ∂sphereMeasure a) (xSphereParams a Ω) := by
  have hW : IsOpen {q : (ℝ × EuclideanPoint b) × EuclideanPoint a |
      (Fin.append (q.1.1 • q.2) q.1.2 : EuclideanPoint (a + b)) ∈ Ω} :=
    hΩ.preimage contDiff_appendSmul.continuous
  have hK : ContDiffOn ℝ ∞' (fun q : (ℝ × EuclideanPoint b) × EuclideanPoint a =>
      cliffordCoordinates f (Fin.append (q.1.1 • q.2) q.1.2) s)
      {q : (ℝ × EuclideanPoint b) × EuclideanPoint a |
        (Fin.append (q.1.1 • q.2) q.1.2 : EuclideanPoint (a + b)) ∈ Ω} :=
    contDiffOn_pi.1 (hf.comp contDiff_appendSmul.contDiffOn fun q hq => hq) s
  exact contDiffOn_integral_of_contDiffOn hW hK
    ((euclideanSpaceEquiv a).continuous.comp continuous_subtype_val)
    ((continuous_apply s).comp φ.continuous) (isOpen_xSphereParams hΩ) fun p hp ω => hp ω

/-- **`f_k` is `C^∞` off the axis** ([DSS92, II.5.2, Definition 5.2.1, p. 269]) on a domain whose
spheres `{(|x|ω, y)}` stay in it, for `f` with `C^∞` coordinates: `f_k(ρω, y) = ∑ᵢ cᵢ(ρ, y) φᵢ(ω)`,
the `cᵢ` smooth by differentiation under the integral and the `φᵢ` restrictions of polynomials. -/
theorem contDiffOn_offAxisGeneralizedTaylorFunction (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ ∞' (cliffordCoordinates f) Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω) (k : ℕ) :
    ContDiffOn ℝ ∞' (cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k))
      {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} := by
  -- the representatives of the basis vectors are restrictions of polynomials
  have hG : ∀ i, ∃ G : CliffordPolynomial (a + b), xSphereDegreeBasisRep ha hb k i =
      xSphereRestrictCoord 1 0 (blockProjection (twoBlocks a b) 0 k G) := fun i => by
    obtain ⟨G, hG⟩ := xSphereDegreeRep_mem ha hb k (xSphereDegreeBasis ha hb k i : XSphereL2 a b)
    exact ⟨G, hG.symm⟩
  choose G hG using hG
  -- the direction `x/|x|`, smooth off the axis
  set dir : EuclideanPoint (a + b) → EuclideanPoint (a + b) := fun z =>
    Fin.append (euclideanSpaceEquiv a (‖axialXPart z‖⁻¹ • axialXPart z)) 0 with hdir
  have haxialXPart : ContDiff ℝ ∞' (axialXPart (a := a) (b := b)) :=
    (euclideanSpaceEquiv a).symm.contDiff.comp (contDiff_pi.2 fun _ => contDiff_apply ℝ (fun _ => ℝ) _)
  have haxialYPart : ContDiff ℝ ∞' (axialYPart (a := a) (b := b)) :=
    contDiff_pi.2 fun _ => contDiff_apply ℝ (fun _ => ℝ) _
  have hnorm : ∀ z, ‖axialXPart z‖ ≠ 0 →
      ContDiffAt ℝ ∞' (fun z : EuclideanPoint (a + b) => ‖axialXPart z‖) z := fun z hz =>
    (contDiffAt_norm ℝ (norm_ne_zero_iff.1 hz)).comp z haxialXPart.contDiffAt
  have hdirC : ∀ z, ‖axialXPart z‖ ≠ 0 → ContDiffAt ℝ ∞' dir z := fun z hz => by
    have h1 : ContDiffAt ℝ ∞'
        (fun z => euclideanSpaceEquiv a (‖axialXPart z‖⁻¹ • axialXPart z)) z :=
      (euclideanSpaceEquiv a).contDiff.contDiffAt.comp z
        (((hnorm z hz).inv hz).smul haxialXPart.contDiffAt)
    refine contDiffAt_pi.2 fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [hdir, Fin.append_left]
      exact contDiffAt_pi.1 h1 i
    · simp only [hdir, Fin.append_right]
      exact contDiffAt_const
  -- the formula
  set F : EuclideanPoint (a + b) → EuclideanCliffordCoordinates (a + b) := fun z =>
    ∑ i, (∑ s, ∫ ω, xSphereDegreeBasisRep ha hb k i ω s *
        𝔈 (f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) s ∂sphereMeasure a) •
      cliffordCoordinates (cliffordPolynomialRealize (a + b)
        (blockProjection (twoBlocks a b) 0 k (G i))) (dir z) with hF
  have hS : IsOpen {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} :=
    hΩ.inter (isOpen_ne_fun (continuous_norm.comp continuous_axialXPart) continuous_const)
  have hFc : ContDiffOn ℝ ∞' F {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.sum fun i _ => ?_
    refine ContDiffAt.smul (𝕜' := ℝ) ?_ ?_
    · refine ContDiffAt.sum fun s _ => ?_
      have hc := contDiffOn_xSphereCoefficient hΩ hf (xSphereDegreeBasisRep ha hb k i) s
      have hp : (‖axialXPart z‖, axialYPart z) ∈ xSphereParams a Ω := fun ω => hsym z hz.1 ω
      have h1 := (hc.contDiffAt ((isOpen_xSphereParams hΩ).mem_nhds hp)).comp z
        ((hnorm z hz.2).prodMk haxialYPart.contDiffAt)
      exact h1
    · exact (cliffordPolynomialRealize_smooth _).contDiffAt.comp z (hdirC z hz.2)
  refine hFc.congr fun z hz => ?_
  have hc : Continuous fun ω : unitSphere a =>
      𝔈 (f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) :=
    hf.continuousOn.comp_continuous (continuous_xSpherePoint _ _) fun ω => hsym z hz.1 ω
  simp only [cliffordCoordinates_apply, offAxisGeneralizedTaylorFunction, ne_eq, hz.2,
    not_false_eq_true, ↓reduceDIte, LinearEquiv.apply_symm_apply, hF, xSphereDegreeRep_eq_sum,
    ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    inner_xSphereDegreeBasis_xSphereFunctionL2 ha hb k _ hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hG i]
  simp only [xSphereRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    xSpherePoint, one_smul, hdir]

/-- A monogenic function has `C^∞` coordinates. -/
theorem contDiffOn_cliffordCoordinates_of_monogenic {n : ℕ} (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) :
    ContDiffOn ℝ ∞' (cliffordCoordinates f) Ω := by
  intro x hx
  have hh := hf.harmonicOnNhd hΩ hD ((euclideanSpaceEquiv n).symm x) (by simpa using hx)
  have h := (contDiffAt_of_harmonicAt_pi hn hh).comp x
    (euclideanSpaceEquiv n).symm.contDiff.contDiffAt
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).contDiffWithinAt
  simp [cliffordCoordinatesL2]

/-- **For `f` monogenic, `f_k` is `C^∞` off the axis** on a domain whose spheres `{(|x|ω, y)}` stay
in it, and is the glued `f_k` on the axis region. -/
theorem contDiffOn_offAxisGeneralizedTaylorFunction_of_monogenic (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω)
    (hsym : ∀ z ∈ Ω, ∀ ω : unitSphere a, xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ Ω) (k : ℕ) :
    ContDiffOn ℝ ∞' (cliffordCoordinates (offAxisGeneralizedTaylorFunction ha hb f k))
      {z | z ∈ Ω ∧ ‖axialXPart z‖ ≠ 0} :=
  contDiffOn_offAxisGeneralizedTaylorFunction ha hb hΩ
    (contDiffOn_cliffordCoordinates_of_monogenic (by omega) hΩ hf hD) hsym k

end CliffordAnalysis
