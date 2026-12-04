/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.InvariantDomain

/-!
# The generalized Laurent series off a closed piece of the axis

[DSS92, II.5.3.2, Definition 5.3.3 and Theorem 5.3.4, pp. 272–273; II.5.2, Definition 5.2.1 and
Theorem 5.2.2 (i), p. 269], the existence half of the generalized Laurent series, read without
topologies. For `ℝ^{a+b} = ℝ^a × ℝ^b`, `x ∈ ℝ^a` the rotated block and `y ∈ ℝ^b` the axis (the roles
of `Hardy/GeneralizedTaylor*.lean`; the source's `ℝ^p × ℝ^q`, and the `(x₀, x)` model of
`GeneralizedTaylor/CauchyTransform.lean` is `a = n`, `b = 1` with the blocks swapped), `K = {0} × L`
with `L ⊂ ℝ^b` closed, and `f` monogenic on `ℝ^{a+b} ∖ K` (Dirac operator of `ℝ^{a+b}`, values in
`Cl_{0,a+b}`): the source writes `f ∈ M_{l,0}(ℝ^m ∖ K)` as `∑_k f_k` with `f_k ∈ L_{l,k}`. The
domain is invariant under the rotations of `x`, so the generalized Taylor functions `f_k = D(k) f`
of `GeneralizedTaylor/InvariantDomain.lean` are defined on all of it:

* `axisComplement`, `isOpen_axisComplement`, `xSpherePoint_mem_axisComplement` — the domain
  `ℝ^{a+b} ∖ ({0} × L)`, open, with every sphere `{(|x| ω, y)}` of its points.
* `generalizedLaurentTerm_monogenic` — **`f_k` is monogenic on `ℝ^{a+b} ∖ K`**.
* `IsXSphereOrder`, `isXSphereOrder_generalizedLaurentTerm` — **`f_k` is of order `k`**: on every
  sphere `{(ρω, y)}`, `ρ > 0`, `f_k(ρ ·, y)` is the restriction of a polynomial of `T_k`
  (`xSphereDegreeC`), the sphere-wise reading of `L_{l,k}` (Definition 5.3.3).
* `hasSum_xSphereFunctionL2_generalizedLaurentTerm` — **`f = ∑_k f_k` on every sphere** `{(ρω, y)}`,
  `ρ > 0`, in `L₂(S^{a−1}; Cl_{0,a+b})`.
* `tendsto_generalizedLaurentTerm_cocompact` — **`f_k` vanishes at infinity when `f` does**, `L`
  compact: off the axis `|f_k(ρω, y)| ≤ ‖D(k)‖ sup_η |f(ρη, y)|` through the continuous
  representative of `D(k)` (`xSphereDegreeRep`), the sphere `{(ρη, y)}` lying outside any compact
  set once `(ρω, y)` is outside its orbit under the rotations; on the axis by continuity of `f_k`
  (`continuous_xSpherePoint_orbit`, `continuous_xSpherePoint_radius`, `continuous_append_zero`,
  `xSpherePoint_zero_of_norm_axialXPart_eq_zero`, `eq_append_zero_of_norm_axialXPart_eq_zero`).
  So `f_k ∈ M_{l,0}(ℝ^{a+b} ∖ K)`.

## Deviations from the source

The source's `L_{l,k}` is defined by duality (Theorem 5.3.2); here order `k` is the property of
the restrictions to the spheres about the axis. The series converges in `L₂` on every sphere
`{(ρω, y)}`, `ρ > 0`, and pointwise and uniformly on compact subsets of the axis region
(`tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionDomain`); the source's locally uniform
convergence on all of `ℝ^m ∖ K` is not proved (it needs the decay of `D(k) f(ρ ·, y)` in `k`).
The statements are in the Dirac model of `ℝ^{a+b}` with `Cl_{0,a+b}` values, the `x`-block first;
their transfer to the `(x₀, x)` model of `GeneralizedTaylor/CauchyTransform.lean` (through
`ckIdentification` and the permutation putting `x₀` last) and the identification of `T_k` on the
spheres with `M⁺(n, k) ⊕ ξ M⁺(n, k)` of `GeneralizedTaylor/LaurentOrder.lean` are not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- **The complement of a piece of the axis**: `ℝ^{a+b} ∖ ({0} × L)`, the points `(x, y)` with
`x ≠ 0` or `y ∉ L`. -/
def axisComplement (a : ℕ) {b : ℕ} (L : Set (EuclideanPoint b)) : Set (EuclideanPoint (a + b)) :=
  {z | ‖axialXPart z‖ ≠ 0 ∨ axialYPart z ∉ L}

theorem isOpen_axisComplement {L : Set (EuclideanPoint b)} (hL : IsClosed L) :
    IsOpen (axisComplement a L) :=
  (isOpen_ne_fun continuous_axialXPart.norm continuous_const).union
    (hL.isOpen_compl.preimage continuous_axialYPart)

/-- **`ℝ^{a+b} ∖ ({0} × L)` is invariant under the rotations of `x`**: with `(x, y)` it contains
the sphere `{(|x| ω, y)}`. -/
theorem xSpherePoint_mem_axisComplement {L : Set (EuclideanPoint b)}
    {z : EuclideanPoint (a + b)} (hz : z ∈ axisComplement a L) (ω : unitSphere a) :
    xSpherePoint ‖axialXPart z‖ (axialYPart z) ω ∈ axisComplement a L := by
  rcases hz with h | h
  · left
    rw [norm_axialXPart_xSpherePoint (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
    exact h
  · right
    rwa [axialYPart_xSpherePoint]

/-- **`g` is of order `k` on the spheres about the axis**: on every sphere `{(ρω, y)}`, `ρ > 0`,
`ω ↦ g(ρω, y)` is the restriction of a polynomial of `T_k` (the space `xSphereDegreeC` of
`D(k)`), in coordinates. -/
def IsXSphereOrder (k : ℕ) (g : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) :
    Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ y : EuclideanPoint b, ∃ h ∈ xSphereDegreeC a b k,
    ∀ ω : unitSphere a, 𝔈 (g (xSpherePoint ρ y ω)) = h ω

section Series

variable (ha : 0 < a) (hb : 0 < b) {L : Set (EuclideanPoint b)} (hL : IsClosed L)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  (hf : CliffordContDiffOn 2 f (axisComplement a L))
  (hD : Set.EqOn (smoothDirac f) 0 (axisComplement a L))
include ha hb hL hf hD

/-- **The terms of the generalized Laurent series are monogenic off `{0} × L`**
[DSS92, II.5.3.2, Theorem 5.3.4, p. 273; II.5.2, Definition 5.2.1, p. 269]: for `f` monogenic
on `ℝ^{a+b} ∖ ({0} × L)`, `L` closed, `f_k = D(k) f` is monogenic there. -/
theorem generalizedLaurentTerm_monogenic (k : ℕ) :
    CliffordContDiffOn 2 (generalizedTaylorFunctionDomain ha hb (axisComplement a L) f k)
        (axisComplement a L) ∧
      Set.EqOn (smoothDirac (generalizedTaylorFunctionDomain ha hb (axisComplement a L) f k)) 0
        (axisComplement a L) :=
  generalizedTaylorFunctionDomain_monogenic ha hb (isOpen_axisComplement hL) hf hD
    (fun _ hz ω => xSpherePoint_mem_axisComplement hz ω) k

/-- **The terms are of order `k`** [DSS92, II.5.3.2, Definition 5.3.3, p. 273, read on the
spheres]: on every sphere `{(ρω, y)}`, `f_k(ρ ·, y)` is the restriction of a polynomial of
`T_k`. -/
theorem isXSphereOrder_generalizedLaurentTerm (k : ℕ) :
    IsXSphereOrder k (generalizedTaylorFunctionDomain ha hb (axisComplement a L) f k) := by
  intro ρ hρ y
  refine ⟨xSphereDegreeRep ha hb k (xSphereFunctionL2 f ρ y),
    xSphereDegreeRep_mem ha hb k _, fun ω => ?_⟩
  have hx : ‖axialXPart (xSpherePoint ρ y ω)‖ ≠ 0 := by
    rw [norm_axialXPart_xSpherePoint hρ]; exact hρ.ne'
  rw [generalizedTaylorFunctionDomain_eq_offAxis ha hb (isOpen_axisComplement hL) hf hD k hx,
    offAxisGeneralizedTaylorFunction_xSpherePoint ha hb f k hρ]

/-- **`f = ∑_k f_k` on every sphere** [DSS92, II.5.3.2, Theorem 5.3.4, p. 273]: for every
`ρ > 0` and `y`, `f(ρ ·, y) = ∑_k f_k(ρ ·, y)` in `L₂(S^{a−1}; Cl_{0,a+b})`. -/
theorem hasSum_xSphereFunctionL2_generalizedLaurentTerm {ρ : ℝ} (hρ : 0 < ρ)
    (y : EuclideanPoint b) :
    HasSum (fun k => xSphereFunctionL2
        (generalizedTaylorFunctionDomain ha hb (axisComplement a L) f k) ρ y)
      (xSphereFunctionL2 f ρ y) :=
  hasSum_xSphereFunctionL2_generalizedTaylorFunctionDomain ha hb (isOpen_axisComplement hL) hf hD
    hρ y

end Series

/-! ## Vanishing at infinity -/

/-- `(z, ω) ↦ (|x| ω, y)` for `z = (x, y)` is continuous. -/
theorem continuous_xSpherePoint_orbit :
    Continuous fun q : EuclideanPoint (a + b) × unitSphere a =>
      xSpherePoint ‖axialXPart q.1‖ (axialYPart q.1) q.2 := by
  refine continuous_pi fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [xSpherePoint, Fin.append_left, Pi.smul_apply, smul_eq_mul]
    exact (continuous_axialXPart.norm.comp continuous_fst).mul ((continuous_apply i).comp
      ((euclideanSpaceEquiv a).continuous.comp (continuous_subtype_val.comp continuous_snd)))
  · simp only [xSpherePoint, Fin.append_right]
    exact (continuous_apply j).comp (continuous_axialYPart.comp continuous_fst)

/-- `ρ ↦ (ρ ω, y)` is continuous. -/
theorem continuous_xSpherePoint_radius (y : EuclideanPoint b) (ω : unitSphere a) :
    Continuous fun ρ : ℝ => xSpherePoint ρ y ω := by
  refine continuous_pi fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [xSpherePoint, Fin.append_left, Pi.smul_apply, smul_eq_mul]
    exact continuous_id.mul continuous_const
  · simp only [xSpherePoint, Fin.append_right]
    exact continuous_const

/-- `y ↦ (0, y)` is continuous. -/
theorem continuous_append_zero :
    Continuous fun y : EuclideanPoint b =>
      (Fin.append (0 : EuclideanPoint a) y : EuclideanPoint (a + b)) := by
  refine continuous_pi fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left]
    exact continuous_const
  · simp only [Fin.append_right]
    exact continuous_apply j

/-- A point of the axis is `(0 ω, y)`. -/
theorem xSpherePoint_zero_of_norm_axialXPart_eq_zero {z : EuclideanPoint (a + b)}
    (hz : ‖axialXPart z‖ = 0) (ω : unitSphere a) : xSpherePoint 0 (axialYPart z) ω = z := by
  have hx : axialXPart z = 0 := norm_eq_zero.1 hz
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [xSpherePoint, Fin.append_left, zero_smul, Pi.zero_apply]
    have := congrArg (fun v => euclideanSpaceEquiv a v i) hx
    simp only [axialXPart, ContinuousLinearEquiv.apply_symm_apply, map_zero,
      Pi.zero_apply] at this
    exact this.symm
  · simp [xSpherePoint, axialYPart]

/-- A point of the axis is `(0, y)`. -/
theorem eq_append_zero_of_norm_axialXPart_eq_zero {z : EuclideanPoint (a + b)}
    (hz : ‖axialXPart z‖ = 0) :
    (Fin.append (0 : EuclideanPoint a) (axialYPart z) : EuclideanPoint (a + b)) = z := by
  have hx : axialXPart z = 0 := norm_eq_zero.1 hz
  funext i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [Fin.append_left, Pi.zero_apply]
    have := congrArg (fun v => euclideanSpaceEquiv a v i) hx
    simp only [axialXPart, ContinuousLinearEquiv.apply_symm_apply, map_zero,
      Pi.zero_apply] at this
    exact this.symm
  · simp [axialYPart]

/-- **The terms of the generalized Laurent series vanish at infinity**
[DSS92, II.5.3.2, Theorem 5.3.4, p. 273, `L_{l,k} ⊂ M_{l,0}`]: for `L` compact and `f` monogenic
on `ℝ^{a+b} ∖ ({0} × L)` with `f → 0` at infinity, every `f_k → 0` at infinity. Off the axis
`|f_k(ρω, y)| ≤ ‖D(k)‖ sup_η |f(ρη, y)|`, the sphere `{(ρη, y)}` going to infinity with `(ρω, y)`;
on the axis by continuity. -/
theorem tendsto_generalizedLaurentTerm_cocompact (ha : 0 < a) (hb : 0 < b)
    {L : Set (EuclideanPoint b)}
    (hLc : IsCompact L) {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    (hf : CliffordContDiffOn 2 f (axisComplement a L))
    (hD : Set.EqOn (smoothDirac f) 0 (axisComplement a L))
    (hfi : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) (k : ℕ) :
    Tendsto (cliffordCoordinates (generalizedTaylorFunctionDomain ha hb (axisComplement a L) f k))
      (cocompact _) (𝓝 0) := by
  have hL := hLc.isClosed
  have hΩ := isOpen_axisComplement (a := a) hL
  set G := generalizedTaylorFunctionDomain ha hb (axisComplement a L) f k with hGdef
  set M : ℝ := ‖xSphereDegreeRep ha hb k‖ * ‖xSphereContinuousL2 a b‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  -- the bound off the axis
  have hoff : ∀ z : EuclideanPoint (a + b), ‖axialXPart z‖ ≠ 0 → ∀ ε' : ℝ, 0 ≤ ε' →
      (∀ ω : unitSphere a, ‖𝔈 (f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω))‖ ≤ ε') →
      ‖𝔈 (G z)‖ ≤ M * ε' := by
    intro z hz ε' hε' hbd
    have hρ : 0 < ‖axialXPart z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
    set ω₀ : unitSphere a := ⟨‖axialXPart z‖⁻¹ • axialXPart z,
      mem_sphere_zero_iff_norm.2 (norm_inv_smul_axialXPart hz)⟩
    have hz' := xSpherePoint_axialXPart hz
    have hc : Continuous fun ω : unitSphere a =>
        𝔈 (f (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω)) :=
      (hf.continuousOn : ContinuousOn (cliffordCoordinates f) _).comp_continuous
        (continuous_xSpherePoint _ _) fun ω => xSpherePoint_mem_axisComplement (Or.inl hz) ω
    have hx : ‖axialXPart (xSpherePoint ‖axialXPart z‖ (axialYPart z) ω₀)‖ ≠ 0 := by
      rw [norm_axialXPart_xSpherePoint hρ]; exact hz
    have he : 𝔈 (G z) = xSphereDegreeRep ha hb k
        (xSphereFunctionL2 f ‖axialXPart z‖ (axialYPart z)) ω₀ := by
      conv_lhs => rw [← hz']
      rw [hGdef, generalizedTaylorFunctionDomain_eq_offAxis ha hb hΩ hf hD k hx,
        offAxisGeneralizedTaylorFunction_xSpherePoint ha hb f k hρ]
    rw [he, xSphereFunctionL2_of_continuous hc]
    have hg : ‖(⟨_, hc⟩ : C(unitSphere a, EuclideanCliffordCoordinates (a + b)))‖ ≤ ε' :=
      (ContinuousMap.norm_le _ hε').2 hbd
    calc _ ≤ ‖xSphereDegreeRep ha hb k (xSphereContinuousL2 a b ⟨_, hc⟩)‖ :=
          ContinuousMap.norm_coe_le_norm _ _
      _ ≤ ‖xSphereDegreeRep ha hb k‖ * ‖xSphereContinuousL2 a b ⟨_, hc⟩‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖xSphereDegreeRep ha hb k‖ * (‖xSphereContinuousL2 a b‖ * ε') :=
          mul_le_mul_of_nonneg_left (((xSphereContinuousL2 a b).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hg (ContinuousLinearMap.opNorm_nonneg _)))
            (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ M * ε' := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) hε'
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / (2 * M) := by positivity
  obtain ⟨B, hBc, hB⟩ := mem_cocompact.1 (Metric.tendsto_nhds.1 hfi _ hε2)
  set B' : Set (EuclideanPoint (a + b)) := (fun q : EuclideanPoint (a + b) × unitSphere a =>
    xSpherePoint ‖axialXPart q.1‖ (axialYPart q.1) q.2) '' (B ×ˢ Set.univ) with hB'
  have hB'c : IsCompact B' := (hBc.prod isCompact_univ).image continuous_xSpherePoint_orbit
  set K' : Set (EuclideanPoint (a + b)) :=
    (fun y : EuclideanPoint b => (Fin.append (0 : EuclideanPoint a) y : EuclideanPoint (a + b)))
      '' L with hK'
  have hK'c : IsCompact K' := hLc.image continuous_append_zero
  -- far from `B'`, the bound holds off the axis
  have hfar : ∀ w : EuclideanPoint (a + b), ‖axialXPart w‖ ≠ 0 → w ∉ B' →
      ‖𝔈 (G w)‖ ≤ M * (ε / (2 * M)) := by
    intro w hw hwB
    refine hoff w hw _ hε2.le fun ω => ?_
    have hs : xSpherePoint ‖axialXPart w‖ (axialYPart w) ω ∉ B := by
      intro hsB
      apply hwB
      have hρ : 0 < ‖axialXPart w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw)
      refine ⟨(xSpherePoint ‖axialXPart w‖ (axialYPart w) ω,
        ⟨‖axialXPart w‖⁻¹ • axialXPart w, mem_sphere_zero_iff_norm.2
          (norm_inv_smul_axialXPart hw)⟩), ⟨hsB, Set.mem_univ _⟩, ?_⟩
      simp only [norm_axialXPart_xSpherePoint hρ, axialYPart_xSpherePoint]
      exact xSpherePoint_axialXPart hw
    have := hB hs
    simp only [Set.mem_ofPred_eq, dist_zero_right, cliffordCoordinates_apply] at this
    exact this.le
  have hlt : M * (ε / (2 * M)) < ε := by
    rw [mul_div_assoc', mul_comm 2 M, ← div_div, mul_div_cancel_left₀ _ hM0.ne']
    linarith
  refine mem_cocompact.2 ⟨B' ∪ K', hB'c.union hK'c, fun z hz => ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hz
  simp only [Set.mem_ofPred_eq, dist_zero_right, cliffordCoordinates_apply]
  by_cases hx : ‖axialXPart z‖ = 0
  · -- on the axis: by continuity from the points `(ρ ω, y)`, `ρ → 0`
    have hzΩ : z ∈ axisComplement a L :=
      Or.inr fun hy => hz.2 ⟨axialYPart z, hy, eq_append_zero_of_norm_axialXPart_eq_zero hx⟩
    have hG := (generalizedLaurentTerm_monogenic ha hb hL hf hD k).1
    have hcz : ContinuousAt (cliffordCoordinates G) z :=
      (hG.continuousOn).continuousAt (hΩ.mem_nhds hzΩ)
    obtain ⟨ω, hω⟩ : (unitSphere a).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, ha⟩ 1, by simp⟩
    set zm : ℕ → EuclideanPoint (a + b) := fun m =>
      xSpherePoint (1 / ((m : ℝ) + 1)) (axialYPart z) ⟨ω, hω⟩ with hzm
    have hzlim : Tendsto zm atTop (𝓝 z) := by
      have h0 := (continuous_xSpherePoint_radius (axialYPart z) ⟨ω, hω⟩).tendsto 0
      rw [xSpherePoint_zero_of_norm_axialXPart_eq_zero hx] at h0
      exact h0.comp tendsto_one_div_add_atTop_nhds_zero_nat
    have hlimG := (hcz.tendsto.comp hzlim).norm
    have hev : ∀ᶠ m in atTop, ‖cliffordCoordinates G (zm m)‖ ≤ M * (ε / (2 * M)) := by
      filter_upwards [hzlim.eventually (hB'c.isClosed.isOpen_compl.mem_nhds hz.1)] with m hm
      have hρm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hxm : ‖axialXPart (zm m)‖ ≠ 0 := by
        rw [hzm, norm_axialXPart_xSpherePoint hρm]; exact hρm.ne'
      exact hfar _ hxm hm
    exact lt_of_le_of_lt (le_of_tendsto hlimG hev) hlt
  · exact lt_of_le_of_lt (hfar z hx hz.1) hlt

end CliffordAnalysis
