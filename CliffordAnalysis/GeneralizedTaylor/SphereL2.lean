/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.SphereProjection
public import CliffordAnalysis.Spherical.HilbertSum

/-!
# The projection `D(k)` on the spheres `{(ρω, y)}`

For `ℝ^{a+b} = ℝ^a × ℝ^b`, `0 < a`, `0 < b`: [DSS92, II.5.2, Definition 5.2.1, p. 269] defines
`f_k = D(k) f` on `Ω` by projecting, for `(ρ, y)` fixed, the function `ω ↦ f(ρω, y)` on `S^{a−1}`
onto spherical degree `k`. Here `D(k)` is the orthogonal projection of
`L₂(S^{a−1}; Cl_{0,a+b})` onto the closure of the restrictions of `T_k` to the sphere
`{(ρω, y)}`; that space does not depend on `(ρ, y)`, `ρ ≠ 0`, so `D(k)` is one projection, the
spaces of different `k` form a Hilbert sum, and `f = ∑_k f_k` on every sphere of `Ω` in `L₂`. On the
spheres inside an axis ball, `f_k` is the glued generalized Taylor function
(`GeneralizedTaylor/AxisGlue.lean`).

* `XSphereL2`, `xSphereContinuousL2`, `inner_xSphereContinuousL2` — `L₂(S^{a−1}; Cl_{0,a+b})` in
  Euclidean coordinates; its inner product is `[∫ ū v dσ]₀`.
* `xSphereRestrictCoord`, `xSphereDegreeSpace`, `sphereDegreeProjection` — the restrictions of
  `T_k` to `{(ρω, y)}` and **`D(k)` at `(ρ, y)`**.
* `xSphereFunctionL2`, `sphereGeneralizedTaylorFunction` — the class of `ω ↦ f(ρω, y)` and
  **`f_k(ρ ·, y) = D(k) f(ρ ·, y)`**, for every `(ρ, y)`.
* `sphereGeneralizedTaylorFunction_eq` — **agreement**: on every sphere inside an axis ball of `Ω`,
  `D(k) f(ρ ·, y)` is the class of the glued `f_k(ρ ·, y)`.
* `xSphereDegreeSpace_eq`, `xSphereDegreeProjection`, `sphereDegreeProjection_eq`,
  `sphereGeneralizedTaylorFunction_eq_xSphereDegreeProjection` — **one projection `D(k)`**: the
  restrictions of `T_k` to `{(ρω, y)}`, `ρ ≠ 0`, are those to `S^{a−1} × {0}` (freezing `y` and
  scaling `x`).
* `continuousOn_xSphereFunctionL2`, `continuousOn_sphereGeneralizedTaylorFunction` — **`f_k(ρ ·, y)`
  is continuous in `(ρ, y)`**, `ρ ≠ 0`, in `L₂`, where `f` is continuous.
* `denseRange_xSphereRestrictCoord`, `denseRange_xSphereRestrictL2` — Stone–Weierstrass on
  `S^{a−1}`.
* `xSphereDegreeL2_isOrtho`, `iSup_xSphereDegreeL2_topologicalClosure`,
  `xSphereDegreeL2_isHilbertSum`, `hasSum_xSphereDegreeProjection` — **`L₂(S^{a−1}; Cl_{0,a+b})`
  is the Hilbert sum of the spaces of degree `k`**, `u = ∑_k D(k) u`.
* `hasSum_sphereGeneralizedTaylorFunction`, `sphereGeneralizedTaylorFunction_eq_of_hasSum` —
  **`f(ρ ·, y) = ∑_k f_k(ρ ·, y)` on every sphere**, `ρ ≠ 0`, in `L₂`, uniquely.

## Deviations from the source

`f_k(ρ ·, y)` is an `L₂` class on each sphere, not a function on `Ω`; the source's statement that
`f_k` is monogenic on `Ω` is proved only on the axis region (`GeneralizedTaylor/AxisGlue.lean`,
where the classes have the glued `f_k` as continuous representative). Off the axis region three
steps are missing: a continuous representative of `D(k) u` (the restrictions of `T_k` to
`S^{a−1}` are finite-dimensional, `ω^σ P(ω)` with `P ∈ M⁺(a, k)` free of `y`, but this is not
proved), differentiation of `D(k) f(ρ ·, y)` in `(ρ, y)` under the projection, and the
commutation of `D(k)` with `∂_x + ∂_y`, which the source refers to II.1.12.2, Corollary 2, through
the polar form of `∂_x` and the commutation of `D(k)` with `ω`, `∂_ρ` and `Γ_ω`. The `ρ = 0`
spheres (points of the axis) are excluded from the statements that use
the single projection.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

namespace CliffordAnalysis

variable {a b : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (a + b)

/-- `L₂(S^{a−1}; Cl_{0,a+b})`, in Euclidean coordinates: the functions on a sphere `{(ρω, y)}`. -/
abbrev XSphereL2 (a b : ℕ) :=
  Lp (EuclideanSpace ℝ (Finset (Fin (a + b)))) 2 (sphereMeasure a)

/-- Continuous coordinate functions on `S^{a−1}`, as classes in `XSphereL2 a b`. -/
def xSphereContinuousL2 (a b : ℕ) :
    C(unitSphere a, EuclideanCliffordCoordinates (a + b)) →L[ℝ] XSphereL2 a b :=
  ((cliffordCoordinatesEuclideanEquiv (a + b)).toContinuousLinearMap.compLpL 2
      (sphereMeasure a)).comp
    (ContinuousMap.toLp (E := EuclideanCliffordCoordinates (a + b)) 2 (sphereMeasure a) ℝ)

theorem xSphereContinuousL2_ae_eq (F : C(unitSphere a, EuclideanCliffordCoordinates (a + b))) :
    xSphereContinuousL2 a b F =ᵐ[sphereMeasure a]
      fun ω => cliffordCoordinatesEuclideanEquiv (a + b) (F ω) := by
  set L := (cliffordCoordinatesEuclideanEquiv (a + b)).toContinuousLinearMap
  filter_upwards [L.coeFn_compLpL (μ := sphereMeasure a) (p := 2)
      (ContinuousMap.toLp (E := EuclideanCliffordCoordinates (a + b)) 2 (sphereMeasure a) ℝ F),
    ContinuousMap.coeFn_toLp (E := EuclideanCliffordCoordinates (a + b)) (𝕜 := ℝ) (p := 2)
      (sphereMeasure a) F] with q h₁ h₂
  exact h₁.trans (by rw [h₂]; rfl)

/-- **The inner product of `XSphereL2` is the scalar part of the Clifford-valued pairing**:
`⟪u, v⟫ = [∫ ū v dσ]₀`. -/
theorem inner_xSphereContinuousL2 {u v : unitSphere a → EuclideanCliffordAlgebra (a + b)}
    (hu : Continuous fun ω => 𝔈 (u ω)) (hv : Continuous fun ω => 𝔈 (v ω)) :
    inner ℝ (xSphereContinuousL2 a b ⟨_, hu⟩) (xSphereContinuousL2 a b ⟨_, hv⟩) =
      scalarCoordL (a + b) (∫ ω, 𝔈 (cliffordConj (u ω) * v ω) ∂sphereMeasure a) := by
  have hint : Integrable (fun ω => 𝔈 (cliffordConj (u ω) * v ω)) (sphereMeasure a) := by
    have hmul : Continuous (cliffordCoordinateMul (n := a + b)) :=
      LinearMap.continuous_of_finiteDimensional _
    have hc : Continuous fun ω => 𝔈 (cliffordConj (u ω) * v ω) := by
      refine ((hmul.comp ((cliffordConjCoordinates (a + b)).continuous.comp hu)).clm_apply
        hv).congr fun ω => ?_
      simp [cliffordConjCoordinates_apply]
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [L2.inner_def, ← (scalarCoordL (a + b)).integral_comp_comm hint]
  refine integral_congr_ae ?_
  filter_upwards [xSphereContinuousL2_ae_eq ⟨_, hu⟩, xSphereContinuousL2_ae_eq ⟨_, hv⟩]
    with ω h₁ h₂
  rw [h₁, h₂]
  change inner ℝ (cliffordCoordinatesEuclideanEquiv (a + b) (𝔈 (u ω)))
    (cliffordCoordinatesEuclideanEquiv (a + b) (𝔈 (v ω))) = _
  rw [inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv]
  simp [scalarCoordL]

/-- The restriction of a polynomial to the sphere `{(ρω, y)}`, in coordinates. -/
def xSphereRestrictCoord (ρ : ℝ) (y : EuclideanPoint b) :
    CliffordPolynomial (a + b) →ₗ[ℝ] C(unitSphere a, EuclideanCliffordCoordinates (a + b)) where
  toFun P := ⟨fun ω => 𝔈 (cliffordPolynomialRealize (a + b) P (xSpherePoint ρ y ω)),
    (cliffordPolynomialRealize_smooth P).continuous.comp (continuous_xSpherePoint ρ y)⟩
  map_add' P Q := by ext ω s; simp
  map_smul' r P := by ext ω s; simp

/-- **The space of degree `k` on the sphere `{(ρω, y)}`**: the classes of the restrictions of the
polynomials `Π(k) Q` of `T_k`. -/
def xSphereDegreeSpace (k : ℕ) (ρ : ℝ) (y : EuclideanPoint b) : Submodule ℝ (XSphereL2 a b) :=
  LinearMap.range ((xSphereContinuousL2 a b).toLinearMap ∘ₗ xSphereRestrictCoord ρ y ∘ₗ
    blockProjection (twoBlocks a b) 0 k)

instance (k : ℕ) (ρ : ℝ) (y : EuclideanPoint b) :
    (xSphereDegreeSpace (a := a) k ρ y).topologicalClosure.HasOrthogonalProjection := by
  have : CompleteSpace (xSphereDegreeSpace (a := a) k ρ y).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- **`D(k)` at `(ρ, y)`** ([DSS92, II.5.2, Definition 5.2.1, p. 269]): the orthogonal projection of
`L₂(S^{a−1}; Cl_{0,a+b})` onto the closure of the restrictions of `T_k` to `{(ρω, y)}`. -/
def sphereDegreeProjection (k : ℕ) (ρ : ℝ) (y : EuclideanPoint b) :
    XSphereL2 a b →L[ℝ] XSphereL2 a b :=
  (xSphereDegreeSpace (a := a) k ρ y).topologicalClosure.starProjection

open Classical in
/-- The class of `ω ↦ f(ρω, y)`, `0` when it is not continuous. -/
def xSphereFunctionL2 (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (ρ : ℝ)
    (y : EuclideanPoint b) : XSphereL2 a b :=
  if h : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ρ y ω)) then
    xSphereContinuousL2 a b ⟨_, h⟩ else 0

/-- **The generalized Taylor function of order `k` on the sphere `{(ρω, y)}`**
([DSS92, II.5.2, Definition 5.2.1, p. 269]): `f_k(ρ ·, y) = D(k) f(ρ ·, y)`, an element of
`L₂(S^{a−1}; Cl_{0,a+b})`, defined for every `(ρ, y)`. -/
def sphereGeneralizedTaylorFunction
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ) (ρ : ℝ)
    (y : EuclideanPoint b) : XSphereL2 a b :=
  sphereDegreeProjection k ρ y (xSphereFunctionL2 f ρ y)

theorem xSphereFunctionL2_of_continuous
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)} {ρ : ℝ} {y : EuclideanPoint b}
    (h : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ρ y ω))) :
    xSphereFunctionL2 f ρ y = xSphereContinuousL2 a b ⟨_, h⟩ := by
  simp only [xSphereFunctionL2, h, ↓reduceDIte]

/-- **`D(k) f(ρ ·, y)` is the glued `f_k` on every sphere `{(ρω, y)}` inside an axis ball of `Ω`**
([DSS92, II.5.2, Definition 5.2.1, p. 269]): the class of `ω ↦ f_k(ρω, y)` lies in the closure of
the restrictions of `T_k`, and `f − f_k` is orthogonal to them
(`generalizedTaylorFunctionOn_isSphereProjection`), so it is the orthogonal projection. -/
theorem sphereGeneralizedTaylorFunction_eq (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) {c : EuclideanPoint (a + b)} {R : ℝ}
    (hcR : IsAxisBallIn Ω c R) {ρ : ℝ} {y : EuclideanPoint b}
    (hS : ∀ ω : unitSphere a, (euclideanSpaceEquiv (a + b)).symm (xSpherePoint ρ y ω) ∈
      ball ((euclideanSpaceEquiv (a + b)).symm c) R) (k : ℕ) :
    ∃ hk : Continuous fun ω : unitSphere a =>
        𝔈 (generalizedTaylorFunctionOn Ω f k (xSpherePoint ρ y ω)),
      sphereGeneralizedTaylorFunction f k ρ y = xSphereContinuousL2 a b ⟨_, hk⟩ := by
  obtain ⟨h1, h2⟩ := generalizedTaylorFunctionOn_isSphereProjection ha hb hΩ hf hD hcR hS k
  have hP : ∀ N, Continuous fun ω : unitSphere a => 𝔈 (cliffordPolynomialRealize (a + b)
      (blockProjection (twoBlocks a b) 0 k (axisTaylorPartialSum f c N)) (xSpherePoint ρ y ω)) :=
    fun N => (cliffordPolynomialRealize_smooth _).continuous.comp (continuous_xSpherePoint ρ y)
  have hk := h1.continuous (Eventually.of_forall hP).frequently
  have hfc : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ρ y ω)) :=
    hf.continuousOn.comp_continuous (continuous_xSpherePoint ρ y) fun ω => by
      simpa using hcR.2 (hS ω)
  refine ⟨hk, ?_⟩
  rw [sphereGeneralizedTaylorFunction, xSphereFunctionL2_of_continuous hfc, sphereDegreeProjection]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
  · -- the limit of the restrictions of `Π(k) P_N`
    have hT : Tendsto (fun N => xSphereContinuousL2 a b (xSphereRestrictCoord ρ y
        (blockProjection (twoBlocks a b) 0 k (axisTaylorPartialSum f c N)))) atTop
        (𝓝 (xSphereContinuousL2 a b ⟨_, hk⟩)) := by
      refine ((xSphereContinuousL2 a b).continuous.tendsto _).comp ?_
      rw [ContinuousMap.tendsto_iff_tendstoUniformly]
      exact h1
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto hT (Eventually.of_forall fun N => ⟨_, rfl⟩)
  · -- `f − f_k ⊥ T_k`
    have hdiff : Continuous fun ω : unitSphere a =>
        𝔈 (f (xSpherePoint ρ y ω) - generalizedTaylorFunctionOn Ω f k (xSpherePoint ρ y ω)) :=
      (hfc.sub hk).congr fun ω => by simp only [map_sub, Pi.sub_apply]
    have hsub : xSphereContinuousL2 a b ⟨_, hfc⟩ - xSphereContinuousL2 a b ⟨_, hk⟩ =
        xSphereContinuousL2 a b ⟨_, hdiff⟩ := by
      rw [← map_sub]
      congr 1
      ext ω s
      simp
    rw [hsub]
    have hperp : xSphereContinuousL2 a b ⟨_, hdiff⟩ ∈
        (xSphereDegreeSpace (a := a) k ρ y)ᗮ := by
      rw [Submodule.mem_orthogonal]
      rintro _ ⟨Q, rfl⟩
      have hG : Continuous fun ω : unitSphere a => 𝔈 (cliffordPolynomialRealize (a + b)
          (blockProjection (twoBlocks a b) 0 k Q) (xSpherePoint ρ y ω)) :=
        (xSphereRestrictCoord (a := a) ρ y (blockProjection (twoBlocks a b) 0 k Q)).2
      have h := inner_xSphereContinuousL2 hG hdiff
      rw [h2 Q, map_zero] at h
      exact h
    rw [← Submodule.orthogonal_closure] at hperp
    exact (Submodule.mem_orthogonal' _ _).1 hperp w hw

/-! ## `D(k)` does not depend on the sphere -/

/-- The restriction to `{(ρω, y)}` of a polynomial of `T_k` is the restriction to `{(ω, 0)}` of
another one. -/
theorem exists_xSphereRestrictCoord_eq_one_zero (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (P : CliffordPolynomial (a + b)) (ρ : ℝ) (y : EuclideanPoint b) :
    ∃ G : CliffordPolynomial (a + b),
      xSphereRestrictCoord ρ y (blockProjection (twoBlocks a b) 0 k P) =
        xSphereRestrictCoord 1 0 (blockProjection (twoBlocks a b) 0 k G) := by
  obtain ⟨D, H, -, hHj, hHx, hHy, hHs⟩ := exists_sum_blockProjection_slice ha hb k P y
  refine ⟨∑ m ∈ Finset.range (D + 1), ρ ^ m • H m, ?_⟩
  have hG : blockProjection (twoBlocks a b) 0 k (∑ m ∈ Finset.range (D + 1), ρ ^ m • H m) =
      ∑ m ∈ Finset.range (D + 1), ρ ^ m • H m := by
    simp only [map_sum, map_smul, hHj]
  rw [hG]
  ext ω s
  simp only [xSphereRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    xSpherePoint, hHs _ 0, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, one_smul,
    cliffordPolynomialRealize_append_smul (hHx _) (hHy _)]
  simp [Finset.sum_apply]

/-- Conversely, for `ρ ≠ 0`, the restriction to `{(ω, 0)}` of a polynomial of `T_k` is the
restriction to `{(ρω, y)}` of another one. -/
theorem exists_xSphereRestrictCoord_one_zero_eq (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (P : CliffordPolynomial (a + b)) {ρ : ℝ} (hρ : ρ ≠ 0) (y : EuclideanPoint b) :
    ∃ G : CliffordPolynomial (a + b),
      xSphereRestrictCoord 1 0 (blockProjection (twoBlocks a b) 0 k P) =
        xSphereRestrictCoord ρ y (blockProjection (twoBlocks a b) 0 k G) := by
  obtain ⟨D, H, -, hHj, hHx, hHy, hHs⟩ := exists_sum_blockProjection_slice ha hb k P 0
  refine ⟨∑ m ∈ Finset.range (D + 1), (ρ ^ m)⁻¹ • H m, ?_⟩
  have hG : blockProjection (twoBlocks a b) 0 k
      (∑ m ∈ Finset.range (D + 1), (ρ ^ m)⁻¹ • H m) =
        ∑ m ∈ Finset.range (D + 1), (ρ ^ m)⁻¹ • H m := by
    simp only [map_sum, map_smul, hHj]
  rw [hG]
  ext ω s
  have hρm : ∀ m : ℕ, (ρ ^ m)⁻¹ * ρ ^ m = 1 := fun m => inv_mul_cancel₀ (pow_ne_zero m hρ)
  simp only [xSphereRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
    xSpherePoint, hHs _ 0, map_sum, map_smul, Finset.sum_apply, one_smul,
    cliffordPolynomialRealize_append_smul (hHx _) (hHy _)]
  simp [Finset.sum_apply, smul_smul, hρm]

/-- **The space of degree `k` is the same on every sphere `{(ρω, y)}`, `ρ ≠ 0`**: the
restrictions of `T_k` to `{(ρω, y)}` and to `S^{a−1} × {0}` coincide. -/
theorem xSphereDegreeSpace_eq (ha : 0 < a) (hb : 0 < b) (k : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (y : EuclideanPoint b) :
    xSphereDegreeSpace (a := a) k ρ y = xSphereDegreeSpace k 1 0 := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨P, rfl⟩
    obtain ⟨G, hG⟩ := exists_xSphereRestrictCoord_eq_one_zero ha hb k P ρ y
    exact ⟨G, by simp only [LinearMap.coe_comp, Function.comp_apply, hG]⟩
  · rintro _ ⟨P, rfl⟩
    obtain ⟨G, hG⟩ := exists_xSphereRestrictCoord_one_zero_eq ha hb k P hρ y
    exact ⟨G, by simp only [LinearMap.coe_comp, Function.comp_apply, hG]⟩

/-- **`D(k)`**, the projection onto spherical degree `k` of `L₂(S^{a−1}; Cl_{0,a+b})`. -/
def xSphereDegreeProjection (k : ℕ) : XSphereL2 a b →L[ℝ] XSphereL2 a b :=
  sphereDegreeProjection k 1 0

theorem sphereDegreeProjection_eq (ha : 0 < a) (hb : 0 < b) (k : ℕ) {ρ : ℝ} (hρ : ρ ≠ 0)
    (y : EuclideanPoint b) :
    sphereDegreeProjection (a := a) k ρ y = xSphereDegreeProjection k := by
  have h := xSphereDegreeSpace_eq ha hb k hρ y
  unfold xSphereDegreeProjection sphereDegreeProjection
  congr 2

/-- **`f_k(ρ ·, y) = D(k) f(ρ ·, y)` with one projection `D(k)` for all `(ρ, y)`, `ρ ≠ 0`.** -/
theorem sphereGeneralizedTaylorFunction_eq_xSphereDegreeProjection (ha : 0 < a) (hb : 0 < b)
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (k : ℕ) {ρ : ℝ}
    (hρ : ρ ≠ 0) (y : EuclideanPoint b) :
    sphereGeneralizedTaylorFunction f k ρ y = xSphereDegreeProjection k (xSphereFunctionL2 f ρ y) :=
  by rw [sphereGeneralizedTaylorFunction, sphereDegreeProjection_eq ha hb k hρ y]

/-! ## Continuity in `(ρ, y)` -/

open Classical in
/-- `ω ↦ f(ρω, y)` as a continuous map, `0` when it is not continuous. -/
def xSphereFunctionC (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (ρ : ℝ)
    (y : EuclideanPoint b) : C(unitSphere a, EuclideanCliffordCoordinates (a + b)) :=
  if h : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint ρ y ω)) then ⟨_, h⟩ else 0

theorem xSphereFunctionL2_eq_xSphereContinuousL2
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) (ρ : ℝ)
    (y : EuclideanPoint b) :
    xSphereFunctionL2 f ρ y = xSphereContinuousL2 a b (xSphereFunctionC f ρ y) := by
  unfold xSphereFunctionL2 xSphereFunctionC
  split_ifs <;> simp

theorem continuous_xSpherePoint_uncurry :
    Continuous fun q : (ℝ × EuclideanPoint b) × unitSphere a => xSpherePoint q.1.1 q.1.2 q.2 := by
  refine continuous_pi fun i => Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [xSpherePoint, Fin.append_left]
    exact continuous_fst.fst.mul ((continuous_apply i).comp ((euclideanSpaceEquiv a).continuous.comp
      (continuous_subtype_val.comp continuous_snd)))
  · simp only [xSpherePoint, Fin.append_right]
    exact (continuous_apply j).comp continuous_fst.snd

/-- The class of `ω ↦ f(ρω, y)` depends continuously on `(ρ, y)` while the spheres stay in a set
where `f` is continuous. -/
theorem continuousOn_xSphereFunctionL2
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hf : ContinuousOn (cliffordCoordinates f) Ω)
    {W : Set (ℝ × EuclideanPoint b)}
    (hW : ∀ p ∈ W, ∀ ω : unitSphere a, xSpherePoint p.1 p.2 ω ∈ Ω) :
    ContinuousOn (fun p => xSphereFunctionL2 (a := a) f p.1 p.2) W := by
  simp_rw [xSphereFunctionL2_eq_xSphereContinuousL2]
  refine (xSphereContinuousL2 a b).continuous.comp_continuousOn ?_
  refine ContinuousMap.continuousOn_of_continuousOn_uncurry _ ?_
  have hc : ContinuousOn (fun q : (ℝ × EuclideanPoint b) × unitSphere a =>
      𝔈 (f (xSpherePoint q.1.1 q.1.2 q.2))) (W ×ˢ Set.univ) :=
    hf.comp continuous_xSpherePoint_uncurry.continuousOn fun q hq => hW q.1 hq.1 q.2
  refine hc.congr fun q hq => ?_
  have hp : Continuous fun ω : unitSphere a => 𝔈 (f (xSpherePoint q.1.1 q.1.2 ω)) :=
    hf.comp_continuous (continuous_xSpherePoint _ _) (hW q.1 hq.1)
  simp [Function.uncurry, xSphereFunctionC, hp]

/-- **`f_k(ρ ·, y)` depends continuously on `(ρ, y)`** in `L₂(S^{a−1}; Cl_{0,a+b})`, over any set
of `(ρ, y)`, `ρ ≠ 0`, whose spheres lie where `f` is continuous. -/
theorem continuousOn_sphereGeneralizedTaylorFunction (ha : 0 < a) (hb : 0 < b)
    {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
    {Ω : Set (EuclideanPoint (a + b))} (hf : ContinuousOn (cliffordCoordinates f) Ω) (k : ℕ)
    {W : Set (ℝ × EuclideanPoint b)} (hW : ∀ p ∈ W, ∀ ω : unitSphere a, xSpherePoint p.1 p.2 ω ∈ Ω)
    (hW0 : ∀ p ∈ W, p.1 ≠ 0) :
    ContinuousOn (fun p => sphereGeneralizedTaylorFunction (a := a) f k p.1 p.2) W :=
  ((xSphereDegreeProjection k).continuous.comp_continuousOn
    (continuousOn_xSphereFunctionL2 hf hW)).congr fun p hp =>
      sphereGeneralizedTaylorFunction_eq_xSphereDegreeProjection ha hb f k (hW0 p hp) p.2

/-! ## `L₂(S^{a−1}; Cl_{0,a+b})` is the Hilbert sum of the spaces of degree `k` -/

/-- The `i`-th coordinate of `(ω, 0)` on `S^{a−1}`. -/
def xSphereCoordinate (i : Fin (a + b)) : C(unitSphere a, ℝ) :=
  ⟨fun ω => xSpherePoint 1 0 ω i, (continuous_apply i).comp (continuous_xSpherePoint 1 0)⟩

theorem xSpherePoint_one_zero_injective :
    Function.Injective (xSpherePoint (a := a) (b := b) 1 0) := fun ω ω' h => by
  apply Subtype.ext
  have h' : euclideanSpaceEquiv a ω = euclideanSpaceEquiv a ω' := funext fun i => by
    have := congrFun h (Fin.castAdd b i)
    simpa [xSpherePoint] using this
  exact (euclideanSpaceEquiv a).injective h'

/-- Restriction of real polynomials on `ℝ^{a+b}` to `{(ω, 0)}`. -/
def xSphereRestrictAlgHom (a b : ℕ) : MvPolynomial (Fin (a + b)) ℝ →ₐ[ℝ] C(unitSphere a, ℝ) :=
  MvPolynomial.aeval (xSphereCoordinate (a := a) (b := b))

/-- **Stone–Weierstrass on `S^{a−1}`**: restrictions to `{(ω, 0)}` of real polynomials on
`ℝ^{a+b}` are dense in `C(S^{a−1}, ℝ)`. -/
theorem denseRange_xSphereRestrictAlgHom : DenseRange (xSphereRestrictAlgHom a b) :=
  denseRange_aeval_of_injective _ fun _ _ h =>
    xSpherePoint_one_zero_injective (funext fun i => congrFun h i)

theorem xSphereRestrictAlgHom_apply (p : MvPolynomial (Fin (a + b)) ℝ) (ω : unitSphere a) :
    xSphereRestrictAlgHom a b p ω = MvPolynomial.eval (xSpherePoint 1 0 ω) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [xSphereRestrictAlgHom]
  | add p r hp hr => simp only [map_add, ContinuousMap.add_apply, hp, hr]
  | mul_X p i hp =>
      simp only [xSphereRestrictAlgHom] at hp ⊢
      rw [map_mul, ContinuousMap.mul_apply, hp, MvPolynomial.aeval_X, MvPolynomial.eval_mul,
        MvPolynomial.eval_X]
      rfl

/-- **Restrictions of Clifford polynomials to `{(ω, 0)}` are dense in `C(S^{a−1}, Cl_{0,a+b})`.** -/
theorem denseRange_xSphereRestrictCoord :
    DenseRange (xSphereRestrictCoord (a := a) (b := b) 1 0) := by
  classical
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hd := Metric.denseRange_iff.mp (denseRange_xSphereRestrictAlgHom (a := a) (b := b))
  have hcoord : ∀ S : Finset (Fin (a + b)), ∃ p : MvPolynomial (Fin (a + b)) ℝ,
      dist ((ContinuousMap.eval S).comp f) (xSphereRestrictAlgHom a b p) < ε / 2 :=
    fun S => hd _ _ (half_pos hε)
  choose p hp using hcoord
  refine ⟨∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis (a + b) S) (p S), ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine (ContinuousMap.dist_le (half_pos hε).le).2 fun q =>
    (dist_pi_le_iff (half_pos hε).le).2 fun T => ?_
  have h := (ContinuousMap.dist_apply_le_dist q).trans (hp T).le
  have he : xSphereRestrictCoord 1 0
      (∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis (a + b) S) (p S)) q T =
      xSphereRestrictAlgHom a b (p T) q := by
    rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_apply,
      xSphereRestrictAlgHom_apply]
    simp only [xSphereRestrictCoord, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk,
      euclideanCliffordCoordinateEquiv_realize_tmul,
      euclideanCliffordCoordinateEquiv_euclideanCliffordBasis, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rwa [he]

theorem compLpL_cliffordCoordinatesEuclideanEquiv_xSphere_surjective :
    Function.Surjective
      ((cliffordCoordinatesEuclideanEquiv (a + b)).toContinuousLinearMap.compLpL
        2 (sphereMeasure a)) := by
  intro g
  set L := (cliffordCoordinatesEuclideanEquiv (a + b)).toContinuousLinearMap
  set L' := (cliffordCoordinatesEuclideanEquiv (a + b)).symm.toContinuousLinearMap
  refine ⟨L'.compLpL 2 (sphereMeasure a) g, Lp.ext ?_⟩
  filter_upwards
    [L.coeFn_compLpL (μ := sphereMeasure a) (p := 2) (L'.compLpL 2 (sphereMeasure a) g),
    L'.coeFn_compLpL (μ := sphereMeasure a) (p := 2) g] with q h₁ h₂
  rw [h₁, h₂]
  simp [L, L']

/-- **Restrictions of polynomials are dense in `L₂(S^{a−1}; Cl_{0,a+b})`.** -/
theorem denseRange_xSphereRestrictL2 :
    DenseRange ((xSphereContinuousL2 a b).toLinearMap ∘ₗ xSphereRestrictCoord (a := a) 1 0) :=
  (compLpL_cliffordCoordinatesEuclideanEquiv_xSphere_surjective.denseRange.comp
    (ContinuousMap.toLp_denseRange (EuclideanCliffordCoordinates (a + b)) (sphereMeasure a) ℝ
      ENNReal.ofNat_ne_top) (ContinuousLinearMap.continuous _)).comp
    denseRange_xSphereRestrictCoord (xSphereContinuousL2 a b).continuous

/-- The closed space of degree `k` in `L₂(S^{a−1}; Cl_{0,a+b})`, the range of `D(k)`. -/
abbrev xSphereDegreeL2 (a b k : ℕ) : Submodule ℝ (XSphereL2 a b) :=
  (xSphereDegreeSpace (a := a) (b := b) k 1 0).topologicalClosure

/-- **The spaces of different degree are orthogonal** on `S^{a−1}`
(`integral_conj_mul_blockProjection_eq_zero`). -/
theorem xSphereDegreeL2_isOrtho (ha : 0 < a) (hb : 0 < b) {j k : ℕ} (hjk : j ≠ k) :
    xSphereDegreeL2 a b j ⟂ xSphereDegreeL2 a b k := by
  have h : xSphereDegreeSpace (a := a) (b := b) j 1 0 ≤ (xSphereDegreeSpace k 1 0)ᗮ := by
    rintro _ ⟨P, rfl⟩
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨Q, rfl⟩
    have hP := (xSphereRestrictCoord (a := a) (b := b) 1 0
      (blockProjection (twoBlocks a b) 0 j P)).2
    have hQ := (xSphereRestrictCoord (a := a) (b := b) 1 0
      (blockProjection (twoBlocks a b) 0 k Q)).2
    have hi := inner_xSphereContinuousL2 hQ hP
    simp only [xSpherePoint] at hi
    rw [integral_conj_mul_blockProjection_eq_zero ha hb (Ne.symm hjk) Q P 1 0, map_zero] at hi
    exact hi
  rw [Submodule.isOrtho_iff_le]
  refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
  rw [Submodule.orthogonal_closure]
  exact h

/-- **The spaces of degree `k` span a dense subspace**: every polynomial is the finite sum of its
`Π(k)`. -/
theorem iSup_xSphereDegreeL2_topologicalClosure (ha : 0 < a) (hb : 0 < b) :
    (⨆ k, xSphereDegreeL2 a b k).topologicalClosure = ⊤ := by
  have hrange : LinearMap.range ((xSphereContinuousL2 a b).toLinearMap ∘ₗ
      xSphereRestrictCoord (a := a) (b := b) 1 0) ≤ ⨆ k, xSphereDegreeL2 a b k := by
    rintro _ ⟨P, rfl⟩
    obtain ⟨hfin, hsum⟩ := finsum_blockProjection (j := 0) (twoBlocks_nonempty ha hb 0) P
    rw [finsum_eq_sum _ hfin] at hsum
    rw [← hsum, map_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem k ?_
    exact Submodule.le_topologicalClosure _ ⟨P, rfl⟩
  have h : (LinearMap.range ((xSphereContinuousL2 a b).toLinearMap ∘ₗ
      xSphereRestrictCoord (a := a) (b := b) 1 0)).topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top, LinearMap.coe_range]
    exact denseRange_xSphereRestrictL2
  exact eq_top_iff.2 (h.ge.trans (Submodule.topologicalClosure_mono hrange))

/-- **`L₂(S^{a−1}; Cl_{0,a+b}) = ⨁̂_k` (closure of the restrictions of `T_k`)** ([DSS92, II.5.2,
p. 269, with II.1.3.4]). -/
theorem xSphereDegreeL2_isHilbertSum (ha : 0 < a) (hb : 0 < b) :
    IsHilbertSum ℝ (fun k => xSphereDegreeL2 a b k) fun k => (xSphereDegreeL2 a b k).subtypeₗᵢ :=
  IsHilbertSum.mkInternal _
    (orthogonalFamily_iff_pairwise.2 fun _ _ hjk => xSphereDegreeL2_isOrtho ha hb hjk)
    (iSup_xSphereDegreeL2_topologicalClosure ha hb).ge

/-- **`u = ∑_k D(k) u`** in `L₂(S^{a−1}; Cl_{0,a+b})`. -/
theorem hasSum_xSphereDegreeProjection (ha : 0 < a) (hb : 0 < b) (u : XSphereL2 a b) :
    HasSum (fun k => xSphereDegreeProjection k u) u :=
  hasSum_starProjection_of_isHilbertSum (xSphereDegreeL2_isHilbertSum ha hb) u

/-- **The generalized Taylor series on every sphere of `Ω`** ([DSS92, II.5.2, Definition 5.2.1 and
Theorem 5.2.2 (i), p. 269, in `L₂` on each sphere]): for `ρ ≠ 0`,
`f(ρ ·, y) = ∑_k f_k(ρ ·, y)` in `L₂(S^{a−1}; Cl_{0,a+b})`, `f_k = D(k) f`, and the expansion is
unique among expansions with terms of degree `k`. -/
theorem hasSum_sphereGeneralizedTaylorFunction (ha : 0 < a) (hb : 0 < b)
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (y : EuclideanPoint b) :
    HasSum (fun k => sphereGeneralizedTaylorFunction f k ρ y) (xSphereFunctionL2 f ρ y) := by
  simp only [sphereGeneralizedTaylorFunction_eq_xSphereDegreeProjection ha hb f _ hρ y]
  exact hasSum_xSphereDegreeProjection ha hb _

theorem sphereGeneralizedTaylorFunction_eq_of_hasSum (ha : 0 < a) (hb : 0 < b)
    (f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (y : EuclideanPoint b) {g : ℕ → XSphereL2 a b} (hg : ∀ k, g k ∈ xSphereDegreeL2 a b k)
    (hsum : HasSum g (xSphereFunctionL2 f ρ y)) (k : ℕ) :
    sphereGeneralizedTaylorFunction f k ρ y = g k := by
  rw [sphereGeneralizedTaylorFunction_eq_xSphereDegreeProjection ha hb f k hρ y]
  exact starProjection_eq_of_hasSum (xSphereDegreeL2_isHilbertSum ha hb).OrthogonalFamily hg
    hsum k

end CliffordAnalysis
