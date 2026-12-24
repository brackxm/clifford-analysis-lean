/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.LipschitzDomain
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The boundary measure of a Lipschitz domain

Plan item 7, stage 2: the surface
measure `σ` of a `LipschitzDomain`, its independence of the charts, the outward unit normal `ν`, and
the boundary flux as `∫_{∂Ω} ⟨V, ν⟩ dσ`.

* `volume_image_eq_zero_of_lipschitzWith` — a Lipschitz map of `ℝⁿ` maps null sets to null sets
  (`μH[n] = volume`);
* `LipschitzChart.graphMap c x' = A(x', φ(x'))`, `LipschitzChart.chartDrop` — the chart coordinates;
  `graphMap_chartDrop` — **a boundary point in `Z` is a graph point**, `∂Ω ∩ Z = A(graph φ) ∩ Z`;
* `LipschitzChart.transition c c'` — the transition map of two charts of the same domain on their
  overlap, Lipschitz, inverse to the other transition;
* `LipschitzChart.lintegral_graphMap_eq`, `integral_graphMap_eq` — **the change of variables between
  two charts**, `∫ G(γ(x')) √(1 + |∇φ|²) dx' = ∫ G(γ'(y')) √(1 + |∇φ'|²) dy'` for `G` vanishing off
  `Z ∩ Z'`: off a null set (Rademacher for `φ`, and the Lipschitz image under the inverse transition
  of the non-differentiability set of `φ'`) the transition is differentiable, mathlib's change of
  variables `lintegral_image_eq_lintegral_abs_det_fderiv_mul` applies, and the Gram determinants give
  `√(1 + |∇φ|²) = |det DT| √(1 + |∇φ'|²) ∘ T` (`Dγ = Dγ' ∘ DT`, `det(DγᵀDγ) = 1 + |∇φ|²` by the
  matrix determinant lemma);
* `LipschitzChart.normal`, `LipschitzChart.ae_normal_eq` — **the outward unit normals of two charts
  agree almost everywhere on the overlap**: `Q'(∇φ', −1)` is orthogonal to the tangent vectors of
  the first chart, hence a multiple `λ Q(∇φ, −1)`, and `λ > 0` since `Q e_k` points into `Ω`;
* `LipschitzDomain.boundaryMeasure` — **the boundary measure `σ`**, the sum over the charts of the
  images of `1_{Bᵢ} √(1 + |∇φᵢ|²) dx'` under the graph maps, `Bᵢ = Zᵢ \ ⋃_{j<i} Zⱼ`; finite,
  carried by `∂Ω`; `lintegral_boundaryMeasure_chart` — in any chart of `Ω`, `σ` is the image of
  `√(1 + |∇φ|²) dx'`; `boundaryMeasure_eq` — **`σ` does not depend on the charts**;
* `LipschitzDomain.normal` — the outward unit normal on `∂Ω`; `integral_normal_boundaryMeasure` —
  **the boundary flux is `∫_{∂Ω} ⟨V, ν⟩ dσ`** for continuous `V`.

The area formula for Lipschitz maps in general (`σ = μH[n]` on `∂Ω`) is not needed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## Lipschitz images of null sets -/

/-- **A Lipschitz map of `ℝⁿ` maps null sets to null sets**: `μH[n] = volume` and
`μH[n](f '' s) ≤ Kⁿ μH[n](s)`. -/
theorem volume_image_eq_zero_of_lipschitzWith {f : (Fin n → ℝ) → (Fin n → ℝ)} {K : NNReal}
    (hf : LipschitzWith K f) {s : Set (Fin n → ℝ)} (hs : volume s = 0) : volume (f '' s) = 0 := by
  have h := hf.hausdorffMeasure_image_le (d := (Fintype.card (Fin n) : ℝ)) (Nat.cast_nonneg _) s
  rw [hausdorffMeasure_pi_real, hs, mul_zero] at h
  exact nonpos_iff_eq_zero.1 h

/-! ## The derivative of the graph map -/

/-- The linear embedding `x' ↦ (x', 0)`, `0` in the slot `k`. -/
def insertZeroCLM (k : Fin (n + 1)) : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.insertNth k 0 v
      map_add' := fun v w => by
        funext i
        refine Fin.succAboveCases k ?_ (fun l => ?_) i <;> simp
      map_smul' := fun c v => by
        funext i
        refine Fin.succAboveCases k ?_ (fun l => ?_) i <;> simp }

theorem insertZeroCLM_apply (k : Fin (n + 1)) (v : Fin n → ℝ) :
    insertZeroCLM k v = Fin.insertNth k 0 v := rfl

/-- The derivative of the graph point `x' ↦ (x', φ(x'))` for `Dφ = ℓ`:
`v ↦ (v, ℓ v)`, `ℓ v` in the slot `k`. -/
def graphDeriv (k : Fin (n + 1)) (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  ℓ.smulRight (Pi.single k 1) + insertZeroCLM k

theorem graphDeriv_apply (k : Fin (n + 1)) (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) (v : Fin n → ℝ) :
    graphDeriv k ℓ v = Fin.insertNth k (ℓ v) v := by
  funext i
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · simp [graphDeriv, insertZeroCLM_apply]
  · simp [graphDeriv, insertZeroCLM_apply, Fin.succAbove_ne]

private theorem graphPoint_eq (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) :
    graphPoint k φ = fun x' => φ x' • (Pi.single k 1 : Fin (n + 1) → ℝ) + insertZeroCLM k x' := by
  funext x' i
  refine Fin.succAboveCases k ?_ (fun l => ?_) i
  · simp [graphPoint, insertZeroCLM_apply]
  · simp [graphPoint, insertZeroCLM_apply, Fin.succAbove_ne]

/-- The graph point is differentiable where `φ` is, with derivative `graphDeriv k (Dφ)`. -/
theorem hasFDerivAt_graphPoint (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} {x' : Fin n → ℝ}
    (hφ : DifferentiableAt ℝ φ x') :
    HasFDerivAt (graphPoint k φ) (graphDeriv k (fderiv ℝ φ x')) x' := by
  rw [graphPoint_eq]
  exact (hφ.hasFDerivAt.smul_const _).add (insertZeroCLM k).hasFDerivAt

/-- The graph point is Lipschitz for a Lipschitz `φ`. -/
theorem lipschitzWith_graphPoint (k : Fin (n + 1)) {φ : (Fin n → ℝ) → ℝ} {L : NNReal}
    (hφ : LipschitzWith L φ) : LipschitzWith (L + 1) (graphPoint k φ) := by
  refine LipschitzWith.of_dist_le_mul fun x' y' => ?_
  have hd : 0 ≤ dist x' y' := dist_nonneg
  refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
  refine Fin.succAboveCases k ?_ (fun m => ?_) i
  · simp only [graphPoint, Fin.insertNth_apply_same, NNReal.coe_add, NNReal.coe_one]
    nlinarith [hφ.dist_le_mul x' y']
  · simp only [graphPoint, Fin.insertNth_apply_succAbove, NNReal.coe_add, NNReal.coe_one]
    nlinarith [dist_le_pi_dist x' y' m, L.coe_nonneg]

theorem measurable_graphArea (φ : (Fin n → ℝ) → ℝ) : Measurable (graphArea φ) :=
  (measurable_const.add (Finset.measurable_sum _ fun l _ =>
    (measurable_graphPartial φ l).pow_const 2)).sqrt

/-! ## Gram determinants -/

/-- The Gram matrix `MᵀM` of a linear map `ℝⁿ → ℝ^{n+1}`. -/
private def gram (M : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  (LinearMap.toMatrix' (M : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)))ᵀ *
    LinearMap.toMatrix' (M : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ))

private theorem det_gram_comp (M : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))
    (P : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :
    (gram (M.comp P)).det = P.det ^ 2 * (gram M).det := by
  have h : gram (M.comp P) = (LinearMap.toMatrix' (P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))ᵀ * gram M *
      LinearMap.toMatrix' (P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := by
    have hc : ((M.comp P : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :
        (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
        (M : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)).comp (P : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) := rfl
    rw [gram, gram, hc, LinearMap.toMatrix'_comp, transpose_mul]
    simp only [Matrix.mul_assoc]
  rw [h, det_mul, det_mul, det_transpose, ContinuousLinearMap.det, ← LinearMap.det_toMatrix']
  ring

private theorem gram_orthogonal_comp (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (M : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :
    gram (((Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).comp M) = gram M := by
  have hQ : LinearMap.toMatrix' (((Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      Q.1 := LinearMap.toMatrix'_toLin' _
  have hc : ((((Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).comp M : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) :
      (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) =
      ((((Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv :
      (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))) : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)).comp
        (M : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)) := rfl
  rw [gram, gram, hc, LinearMap.toMatrix'_comp, hQ, transpose_mul]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q.1ᵀ, (Matrix.mem_orthogonalGroup_iff' _ _).1 Q.2,
    Matrix.one_mul]

private theorem det_gram_graphDeriv (k : Fin (n + 1)) (ℓ : (Fin n → ℝ) →L[ℝ] ℝ) :
    (gram (graphDeriv k ℓ)).det = 1 + ∑ l, ℓ (Pi.single l 1) ^ 2 := by
  set p : Fin n → ℝ := fun l => ℓ (Pi.single l 1)
  have h : gram (graphDeriv k ℓ) = 1 + vecMulVec p p := by
    ext l m
    simp only [gram, Matrix.mul_apply, transpose_apply, LinearMap.toMatrix'_apply,
      ContinuousLinearMap.coe_coe, graphDeriv_apply, Fin.sum_univ_succAbove _ k,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Matrix.add_apply, vecMulVec_apply,
      Matrix.one_apply, p]
    by_cases hlm : l = m
    · subst hlm; simp [Pi.single_apply]; ring
    · simp [Pi.single_apply, hlm, Ne.symm hlm]
  rw [h, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, p, sq]


/-! ## Chart coordinates and the graph map -/

/-- The rotation of a rigid motion as a continuous linear map. -/
abbrev rotCLM (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
  (Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv

theorem rotCLM_apply (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (z : Fin (n + 1) → ℝ) :
    rotCLM Q z = Q.1 *ᵥ z := rfl

namespace LipschitzChart

variable (c : LipschitzChart n)

/-- **The graph map** `x' ↦ A(x', φ(x'))` of a chart. -/
def graphMap (x' : Fin n → ℝ) : Fin (n + 1) → ℝ := rigidMotion c.Q c.x₀ (graphPoint c.k c.φ x')

/-- **The chart coordinates** of `y` off the slot `k`: those of `A⁻¹ y = Qᵀ(y − x₀)`. -/
def chartDrop (y : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun l => (c.Q.1ᵀ *ᵥ (y - c.x₀)) (c.k.succAbove l)

theorem rigidMotion_transpose (y : Fin (n + 1) → ℝ) :
    rigidMotion c.Q c.x₀ (c.Q.1ᵀ *ᵥ (y - c.x₀)) = y := by
  rw [rigidMotion_apply, mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).1 c.Q.2, one_mulVec,
    sub_add_cancel]

private theorem transpose_rigidMotion (z : Fin (n + 1) → ℝ) :
    c.Q.1ᵀ *ᵥ (rigidMotion c.Q c.x₀ z - c.x₀) = z := by
  rw [rigidMotion_apply, add_sub_cancel_right, mulVec_mulVec,
    (Matrix.mem_orthogonalGroup_iff' _ _).1 c.Q.2, one_mulVec]

theorem chartDrop_graphMap (x' : Fin n → ℝ) : c.chartDrop (c.graphMap x') = x' := by
  funext l
  simp [chartDrop, graphMap, transpose_rigidMotion, graphPoint]

private theorem continuous_graphMap : Continuous c.graphMap :=
  (rigidMotion c.Q c.x₀).continuous.comp (continuous_graphPoint c.k c.lipschitz.continuous)

/-- The chart projection as a continuous linear map. -/
private def dropCLM : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  (ContinuousLinearMap.pi fun l => ContinuousLinearMap.proj (c.k.succAbove l)).comp
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin c.Q.1ᵀ))

private theorem chartDrop_eq : c.chartDrop = fun y => c.dropCLM (y - c.x₀) := rfl

private theorem differentiable_chartDrop : Differentiable ℝ c.chartDrop := by
  rw [chartDrop_eq]
  exact c.dropCLM.differentiable.comp (differentiable_id.sub_const _)

private theorem continuous_chartDrop : Continuous c.chartDrop := c.differentiable_chartDrop.continuous

private theorem exists_lipschitzWith_chartDrop : ∃ K, LipschitzWith K c.chartDrop :=
  ⟨‖c.dropCLM‖₊, LipschitzWith.of_dist_le_mul fun y z => by
    rw [chartDrop_eq, dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right]
    exact c.dropCLM.le_opNorm _⟩

theorem exists_lipschitzWith_graphMap : ∃ K, LipschitzWith K c.graphMap := by
  refine ⟨‖rotCLM c.Q‖₊ * (c.L + 1), ?_⟩
  have h1 : LipschitzWith ‖rotCLM c.Q‖₊ (rigidMotion c.Q c.x₀) :=
    LipschitzWith.of_dist_le_mul fun y z => by
      rw [dist_eq_norm, dist_eq_norm]
      have h : rigidMotion c.Q c.x₀ y - rigidMotion c.Q c.x₀ z = rotCLM c.Q (y - z) := by
        rw [map_sub, rotCLM_apply, rotCLM_apply, rigidMotion_apply, rigidMotion_apply,
          add_sub_add_right_eq_sub]
      rw [h]
      exact (rotCLM c.Q).le_opNorm _
  exact h1.comp (lipschitzWith_graphPoint c.k c.lipschitz)

/-- The graph map is differentiable where `φ` is, with derivative `Q ∘ graphDeriv k (Dφ)`. -/
theorem hasFDerivAt_graphMap {x' : Fin n → ℝ} (hφ : DifferentiableAt ℝ c.φ x') :
    HasFDerivAt c.graphMap ((rotCLM c.Q).comp (graphDeriv c.k (fderiv ℝ c.φ x'))) x' := by
  have hA : HasFDerivAt (rigidMotion c.Q c.x₀) (rotCLM c.Q) (graphPoint c.k c.φ x') :=
    (rotCLM c.Q).hasFDerivAt.add_const c.x₀
  exact hA.comp x' (hasFDerivAt_graphPoint c.k hφ)

private theorem det_gram_graphMap (x' : Fin n → ℝ) :
    (gram ((rotCLM c.Q).comp (graphDeriv c.k (fderiv ℝ c.φ x')))).det = graphArea c.φ x' ^ 2 := by
  rw [gram_orthogonal_comp, det_gram_graphDeriv, graphArea,
    Real.sq_sqrt (by positivity)]
  rfl

variable {Ω : Set (Fin (n + 1) → ℝ)}

/-- A graph point in `Z` lies in `Ω̄`. -/
theorem graphMap_mem_closure (hc : Ω ∩ c.Z = c.region ∩ c.Z) {x' : Fin n → ℝ}
    (hx : c.graphMap x' ∈ c.Z) : c.graphMap x' ∈ closure Ω := by
  set γ : ℝ → Fin (n + 1) → ℝ := fun s =>
    rigidMotion c.Q c.x₀ (Fin.insertNth c.k (c.φ x' + s) x')
  have hγ : Continuous γ := (rigidMotion c.Q c.x₀).continuous.comp
    (Continuous.finInsertNth (A := fun _ => ℝ) c.k (continuous_const.add continuous_id)
      continuous_const)
  have hγ0 : γ 0 = c.graphMap x' := by simp [γ, graphMap, graphPoint]
  have ht : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) :=
    hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [← hγ0]
  refine mem_closure_of_tendsto ht ?_
  have hZ : ∀ᶠ s in 𝓝[>] (0 : ℝ), γ s ∈ c.Z :=
    nhdsWithin_le_nhds (hγ.continuousAt.preimage_mem_nhds
      (c.isOpen_Z.mem_nhds (by rw [hγ0]; exact hx)))
  filter_upwards [hZ, self_mem_nhdsWithin] with s hsZ hs
  have hreg : γ s ∈ c.region := ⟨Fin.insertNth c.k (c.φ x' + s) x', by
    simpa [epigraphSet] using hs, rfl⟩
  have h2 : γ s ∈ Ω ∩ c.Z := by rw [hc]; exact ⟨hreg, hsZ⟩
  exact h2.1

/-- A graph point in `Z` is not in `Ω`. -/
private theorem graphMap_notMem (hc : Ω ∩ c.Z = c.region ∩ c.Z) {x' : Fin n → ℝ}
    (hx : c.graphMap x' ∈ c.Z) : c.graphMap x' ∉ Ω := fun hΩ => by
  have h : c.graphMap x' ∈ c.region ∩ c.Z := by rw [← hc]; exact ⟨hΩ, hx⟩
  obtain ⟨z, hz, hzx⟩ := h.1
  rw [(rigidMotion _ _).injective hzx] at hz
  simp [epigraphSet, graphPoint] at hz

/-- A graph point in `Z` lies in `∂Ω`. -/
theorem graphMap_mem_frontier (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z) {x' : Fin n → ℝ}
    (hx : c.graphMap x' ∈ c.Z) : c.graphMap x' ∈ frontier Ω := by
  rw [frontier, hΩ.interior_eq]
  exact ⟨c.graphMap_mem_closure hc hx, c.graphMap_notMem hc hx⟩

/-- **A boundary point in `Z` is a graph point**: `∂Ω ∩ Z = A(graph φ) ∩ Z`. -/
theorem graphMap_chartDrop (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    {y : Fin (n + 1) → ℝ} (hyZ : y ∈ c.Z) (hy : y ∈ frontier Ω) :
    c.graphMap (c.chartDrop y) = y := by
  set z := c.Q.1ᵀ *ᵥ (y - c.x₀)
  have hyz : rigidMotion c.Q c.x₀ z = y := c.rigidMotion_transpose y
  rw [frontier, hΩ.interior_eq] at hy
  have hle : z c.k ≤ c.φ (c.chartDrop y) := by
    by_contra h
    push Not at h
    have h1 : y ∈ c.region ∩ c.Z := ⟨⟨z, h, hyz⟩, hyZ⟩
    rw [← hc] at h1
    exact hy.2 h1.1
  have hge : c.φ (c.chartDrop y) ≤ z c.k := by
    set C : Set (Fin (n + 1) → ℝ) :=
      {y | c.φ (c.chartDrop y) ≤ (c.Q.1ᵀ *ᵥ (y - c.x₀)) c.k}
    have hC : IsClosed C := isClosed_le (c.lipschitz.continuous.comp c.continuous_chartDrop)
      ((continuous_apply c.k).comp (Continuous.matrix_mulVec continuous_const
        (continuous_id.sub continuous_const)))
    have hregC : c.region ⊆ C := by
      rintro _ ⟨w, hw, rfl⟩
      have hd : c.chartDrop (rigidMotion c.Q c.x₀ w) = fun l => w (c.k.succAbove l) := by
        funext l; simp [chartDrop, transpose_rigidMotion]
      show c.φ (c.chartDrop (rigidMotion c.Q c.x₀ w)) ≤
        (c.Q.1ᵀ *ᵥ (rigidMotion c.Q c.x₀ w - c.x₀)) c.k
      rw [hd, transpose_rigidMotion]
      exact le_of_lt hw
    have hycl : y ∈ closure c.region := by
      have h1 := c.isOpen_Z.inter_closure ⟨hyZ, hy.1⟩
      rw [inter_comm, hc] at h1
      exact closure_mono inter_subset_left h1
    exact hC.closure_subset_iff.2 hregC hycl
  have hzk : c.φ (c.chartDrop y) = z c.k := le_antisymm hge hle
  have hdz : c.chartDrop y = c.k.removeNth z := by
    funext l; simp [chartDrop, z, Fin.removeNth]
  rw [graphMap, graphPoint, hzk, hdz, Fin.insertNth_self_removeNth, hyz]

/-! ## The transition between two charts -/

variable (c' : LipschitzChart n)

/-- **The transition map** of two charts, `x' ↦ y'` with `A'(y', φ'(y')) = A(x', φ(x'))` on the
overlap. -/
def transition (x' : Fin n → ℝ) : Fin n → ℝ := c'.chartDrop (c.graphMap x')

/-- The overlap `{x' | A(x', φ(x')) ∈ Z ∩ Z'}`, open. -/
def overlap : Set (Fin n → ℝ) := c.graphMap ⁻¹' (c.Z ∩ c'.Z)

private theorem isOpen_overlap : IsOpen (c.overlap c') :=
  (c.isOpen_Z.inter c'.isOpen_Z).preimage c.continuous_graphMap

private theorem continuous_transition : Continuous (c.transition c') :=
  c'.continuous_chartDrop.comp c.continuous_graphMap

theorem exists_lipschitzWith_transition : ∃ K, LipschitzWith K (c.transition c') := by
  obtain ⟨K₁, h₁⟩ := c'.exists_lipschitzWith_chartDrop
  obtain ⟨K₂, h₂⟩ := c.exists_lipschitzWith_graphMap
  exact ⟨K₁ * K₂, h₁.comp h₂⟩

variable {c c'}

theorem graphMap_transition (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) {x' : Fin n → ℝ} (hx : x' ∈ c.overlap c') :
    c'.graphMap (c.transition c' x') = c.graphMap x' :=
  c'.graphMap_chartDrop hΩ hc' hx.2 (c.graphMap_mem_frontier hΩ hc hx.1)

private theorem transition_mem_overlap (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) {x' : Fin n → ℝ} (hx : x' ∈ c.overlap c') :
    c.transition c' x' ∈ c'.overlap c := by
  show c'.graphMap (c.transition c' x') ∈ c'.Z ∩ c.Z
  rw [graphMap_transition hΩ hc hc' hx]
  exact ⟨hx.2, hx.1⟩

theorem transition_transition (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) {x' : Fin n → ℝ} (hx : x' ∈ c.overlap c') :
    c'.transition c (c.transition c' x') = x' := by
  rw [transition, graphMap_transition hΩ hc hc' hx, chartDrop_graphMap]

end LipschitzChart


namespace LipschitzChart

variable {c c' : LipschitzChart n} {Ω : Set (Fin (n + 1) → ℝ)}

/-- The points of non-differentiability of a Lipschitz function form a null set (Rademacher). -/
private theorem volume_not_differentiableAt (c : LipschitzChart n) :
    volume {x' | ¬ DifferentiableAt ℝ c.φ x'} = 0 := by
  have h := c.lipschitz.ae_differentiableAt (μ := (volume : Measure (Fin n → ℝ)))
  rwa [ae_iff] at h

private theorem differentiableAt_transition (c c' : LipschitzChart n) {x : Fin n → ℝ}
    (hx : DifferentiableAt ℝ c.φ x) : DifferentiableAt ℝ (c.transition c') x :=
  (c'.differentiable_chartDrop _).comp x (c.hasFDerivAt_graphMap hx).differentiableAt

/-- The chain rule on the overlap: `Dγ = Dγ'(T x) ∘ DT` where both graph functions are
differentiable. -/
private theorem fderiv_graphMap_eq (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) {x : Fin n → ℝ} (hx : x ∈ c.overlap c')
    (h1 : DifferentiableAt ℝ c.φ x) (h2 : DifferentiableAt ℝ c'.φ (c.transition c' x)) :
    (rotCLM c.Q).comp (graphDeriv c.k (fderiv ℝ c.φ x)) =
      ((rotCLM c'.Q).comp (graphDeriv c'.k (fderiv ℝ c'.φ (c.transition c' x)))).comp
        (fderiv ℝ (c.transition c') x) := by
  have hcomp := (c'.hasFDerivAt_graphMap h2).comp x
    (differentiableAt_transition c c' h1).hasFDerivAt
  have hev : (c'.graphMap ∘ c.transition c') =ᶠ[𝓝 x] c.graphMap := by
    filter_upwards [(c.isOpen_overlap c').mem_nhds hx] with y hy
    exact graphMap_transition hΩ hc hc' hy
  exact (c.hasFDerivAt_graphMap h1).unique (hcomp.congr_of_eventuallyEq hev.symm)

/-- **The change of variables between two charts**, the data: off a null set `S \ s` of the
overlap `S`, the transition `T` is differentiable and injective, `T(s)` is a.e. the overlap seen
from the other chart, and the area elements are related by
`√(1 + |∇φ|²) = |det DT| √(1 + |∇φ'| ∘ T|²)`. -/
private theorem transition_data (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) :
    ∃ s : Set (Fin n → ℝ), MeasurableSet s ∧ s ⊆ c.overlap c' ∧
      volume (c.overlap c' \ s) = 0 ∧
      (∀ x ∈ s, HasFDerivAt (c.transition c') (fderiv ℝ (c.transition c') x) x) ∧
      InjOn (c.transition c') s ∧
      c.transition c' '' s =ᵐ[volume] c'.overlap c ∧
      (∀ x ∈ s, DifferentiableAt ℝ c.φ x ∧ DifferentiableAt ℝ c'.φ (c.transition c' x)) ∧
      ∀ x ∈ s, graphArea c.φ x =
        |(fderiv ℝ (c.transition c') x).det| * graphArea c'.φ (c.transition c' x) := by
  set T := c.transition c'
  set S := c.overlap c'
  have hTd : ∀ x, DifferentiableAt ℝ c.φ x → DifferentiableAt ℝ T x := fun x hx =>
    differentiableAt_transition c c' hx
  set s : Set (Fin n → ℝ) :=
    {x | x ∈ S ∧ DifferentiableAt ℝ c.φ x ∧ DifferentiableAt ℝ c'.φ (T x)}
  have hsS : s ⊆ S := fun x hx => hx.1
  have hs : MeasurableSet s :=
    (c.isOpen_overlap c').measurableSet.inter ((measurableSet_of_differentiableAt ℝ c.φ).inter
      ((measurableSet_of_differentiableAt ℝ c'.φ).preimage (c.continuous_transition c').measurable))
  obtain ⟨K, hK⟩ := c.exists_lipschitzWith_transition c'
  obtain ⟨K', hK'⟩ := c'.exists_lipschitzWith_transition c
  have hnull : volume (S \ s) = 0 := by
    have hsub : S \ s ⊆ {x | ¬ DifferentiableAt ℝ c.φ x} ∪
        c'.transition c '' {y | ¬ DifferentiableAt ℝ c'.φ y} := by
      intro x hx
      by_cases h1 : DifferentiableAt ℝ c.φ x
      · refine Or.inr ⟨T x, fun h2 => hx.2 ⟨hx.1, h1, h2⟩, ?_⟩
        exact transition_transition hΩ hc hc' hx.1
      · exact Or.inl h1
    refine measure_mono_null hsub (measure_union_null c.volume_not_differentiableAt ?_)
    exact volume_image_eq_zero_of_lipschitzWith hK' c'.volume_not_differentiableAt
  have hinj : InjOn T s := fun x hx y hy hxy => by
    rw [← transition_transition hΩ hc hc' hx.1, ← transition_transition hΩ hc hc' hy.1]
    exact congrArg _ hxy
  refine ⟨s, hs, hsS, hnull, fun x hx => (hTd x hx.2.1).hasFDerivAt, hinj, ?_,
    fun x hx => hx.2, ?_⟩
  · refine ae_eq_set.2 ⟨?_, ?_⟩
    · rw [sdiff_eq_empty.2 ?_, measure_empty]
      rintro _ ⟨x, hx, rfl⟩
      exact transition_mem_overlap hΩ hc hc' hx.1
    · refine measure_mono_null ?_ (volume_image_eq_zero_of_lipschitzWith hK hnull)
      rintro y ⟨hy, hyn⟩
      have hx := transition_mem_overlap hΩ hc' hc hy
      have hTy : T (c'.transition c y) = y := transition_transition hΩ hc' hc hy
      refine ⟨c'.transition c y, ⟨hx, fun hs' => hyn ⟨_, hs', hTy⟩⟩, hTy⟩
  · intro x hx
    have heq := fderiv_graphMap_eq hΩ hc hc' hx.1 hx.2.1 hx.2.2
    have hdet := det_gram_graphMap c x
    rw [heq, det_gram_comp, det_gram_graphMap] at hdet
    have hA := (lt_of_lt_of_le one_pos (one_le_graphArea c.φ x)).le
    have hA' := (lt_of_lt_of_le one_pos (one_le_graphArea c'.φ (T x))).le
    rw [← Real.sqrt_sq hA, ← hdet, ← sq_abs, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (abs_nonneg _) hA')]

/-- **The change of variables between two charts**: for `G ≥ 0` vanishing off `Z ∩ Z'`,
`∫ G(A(x', φ(x'))) √(1 + |∇φ|²) dx' = ∫ G(A'(y', φ'(y'))) √(1 + |∇φ'|²) dy'`, both charts
describing the same open `Ω`. -/
theorem lintegral_graphMap_eq (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) (G : (Fin (n + 1) → ℝ) → ENNReal)
    (hG : ∀ y, y ∉ c.Z ∩ c'.Z → G y = 0) :
    ∫⁻ x, G (c.graphMap x) * ENNReal.ofReal (graphArea c.φ x) =
      ∫⁻ y, G (c'.graphMap y) * ENNReal.ofReal (graphArea c'.φ y) := by
  obtain ⟨s, hs, hsS, hnull, hT, hinj, himg, -, harea⟩ := transition_data hΩ hc hc'
  have hG' : ∀ y, y ∉ c'.Z ∩ c.Z → G y = 0 := fun y hy => hG y fun h => hy ⟨h.2, h.1⟩
  have h1 : (Function.support fun x => G (c.graphMap x) * ENNReal.ofReal (graphArea c.φ x)) ⊆
      c.overlap c' := fun x hx => by
    by_contra hxS
    exact hx (by simp only [hG _ hxS, zero_mul])
  have h2 : (Function.support fun y => G (c'.graphMap y) * ENNReal.ofReal (graphArea c'.φ y)) ⊆
      c'.overlap c := fun y hy => by
    by_contra hyS
    exact hy (by simp only [hG' _ hyS, zero_mul])
  have hsS' : s =ᵐ[volume] c.overlap c' :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsS, measure_empty], hnull⟩
  rw [← setLIntegral_eq_of_support_subset h1, ← setLIntegral_eq_of_support_subset h2,
    ← setLIntegral_congr hsS', ← setLIntegral_congr himg,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs (fun x hx => (hT x hx).hasFDerivWithinAt)
      hinj]
  refine setLIntegral_congr_fun hs fun x hx => ?_
  rw [graphMap_transition hΩ hc hc' (hsS hx), harea x hx,
    ENNReal.ofReal_mul (abs_nonneg _)]
  ring

/-- **The change of variables between two charts**, for integrals: for `G` vanishing off `Z ∩ Z'`,
`∫ √(1 + |∇φ|²) G(A(x', φ(x'))) dx' = ∫ √(1 + |∇φ'|²) G(A'(y', φ'(y'))) dy'`. -/
theorem integral_graphMap_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) (G : (Fin (n + 1) → ℝ) → E)
    (hG : ∀ y, y ∉ c.Z ∩ c'.Z → G y = 0) :
    ∫ x, graphArea c.φ x • G (c.graphMap x) = ∫ y, graphArea c'.φ y • G (c'.graphMap y) := by
  obtain ⟨s, hs, hsS, hnull, hT, hinj, himg, -, harea⟩ := transition_data hΩ hc hc'
  have hsS' : s =ᵐ[volume] c.overlap c' :=
    ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 hsS, measure_empty], hnull⟩
  have e1 : ∫ x in c.overlap c', graphArea c.φ x • G (c.graphMap x) =
      ∫ x, graphArea c.φ x • G (c.graphMap x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp only [hG _ hx, smul_zero]
  have e2 : ∫ y in c'.overlap c, graphArea c'.φ y • G (c'.graphMap y) =
      ∫ y, graphArea c'.φ y • G (c'.graphMap y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
      simp only [hG _ fun h => hy ⟨h.2, h.1⟩, smul_zero]
  rw [← e1, ← e2, ← setIntegral_congr_set hsS', ← setIntegral_congr_set himg,
    integral_image_eq_integral_abs_det_fderiv_smul volume hs
      (fun x hx => (hT x hx).hasFDerivWithinAt) hinj]
  refine setIntegral_congr_fun hs fun x hx => ?_
  rw [graphMap_transition hΩ hc hc' (hsS hx), harea x hx, smul_smul]

end LipschitzChart

/-! ## The outward normal -/

private theorem dotProduct_mulVec_orthogonal (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (a b : Fin (n + 1) → ℝ) : (Q.1 *ᵥ a) ⬝ᵥ (Q.1 *ᵥ b) = a ⬝ᵥ b := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul,
    (Matrix.mem_orthogonalGroup_iff' _ _).1 Q.2, vecMul_one]

private theorem transpose_mulVec_dotProduct (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (a b : Fin (n + 1) → ℝ) : (Q.1ᵀ *ᵥ a) ⬝ᵥ b = a ⬝ᵥ (Q.1 *ᵥ b) := by
  rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- The unnormalized normal `(∇φ, −1)`, `−1` in the slot `k`. -/
private def normalVec (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) :
    Fin (n + 1) → ℝ :=
  Fin.insertNth k (-1) fun l => graphPartial φ x' l

private theorem graphNormal_eq (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ) (x' : Fin n → ℝ) :
    graphNormal k φ x' = (graphArea φ x')⁻¹ • normalVec k φ x' := rfl

private theorem normalVec_dotProduct_self (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ)
    (x' : Fin n → ℝ) : normalVec k φ x' ⬝ᵥ normalVec k φ x' = graphArea φ x' ^ 2 := by
  rw [graphArea, Real.sq_sqrt (by positivity)]
  simp [normalVec, dotProduct, Fin.sum_univ_succAbove _ k, sq]

/-- `(∇φ, −1)` is orthogonal to the tangent vectors `(v, Dφ v)`. -/
private theorem normalVec_dotProduct_graphDeriv (k : Fin (n + 1)) (φ : (Fin n → ℝ) → ℝ)
    (x' v : Fin n → ℝ) : normalVec k φ x' ⬝ᵥ graphDeriv k (fderiv ℝ φ x') v = 0 := by
  have hv : fderiv ℝ φ x' v = ∑ l, v l * graphPartial φ x' l := by
    have hv' : v = ∑ l, v l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
      funext j; simp [Pi.single_apply]
    conv_lhs => rw [hv']
    simp only [map_sum, map_smul, smul_eq_mul, graphPartial]
  rw [graphDeriv_apply, dotProduct, Fin.sum_univ_succAbove _ k]
  simp only [normalVec, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, hv]
  rw [neg_one_mul, neg_add_eq_zero]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

namespace LipschitzChart

variable {c c' : LipschitzChart n} {Ω : Set (Fin (n + 1) → ℝ)}

/-- **The outward unit normal of a chart** at `y`: `Q ν(x')`, `x'` the chart coordinates of `y`,
`ν = (∇φ, −1)/√(1 + |∇φ|²)`. -/
def normal (c : LipschitzChart n) (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  c.Q.1 *ᵥ graphNormal c.k c.φ (c.chartDrop y)

theorem normal_graphMap (c : LipschitzChart n) (x' : Fin n → ℝ) :
    c.normal (c.graphMap x') = c.Q.1 *ᵥ graphNormal c.k c.φ x' := by
  rw [normal, chartDrop_graphMap]

theorem measurable_normal (c : LipschitzChart n) : Measurable c.normal := by
  have hν : Measurable (graphNormal c.k c.φ) := by
    refine measurable_pi_iff.2 fun j => ?_
    simp only [graphNormal, Pi.smul_apply, smul_eq_mul]
    refine (measurable_graphArea _).inv.mul ?_
    refine Fin.succAboveCases c.k ?_ (fun l => ?_) j
    · simp only [Fin.insertNth_apply_same]; exact measurable_const
    · simp only [Fin.insertNth_apply_succAbove]; exact measurable_graphPartial _ l
  exact (Continuous.matrix_mulVec continuous_const continuous_id).measurable.comp
    (hν.comp c.continuous_chartDrop.measurable)

/-- The vertical direction `Q e_k` points into the region above the graph of `c`, so its pairing
with the outward normal of any other chart `c'` at a common boundary point is `≤ 0`. -/
private theorem normalVec_dotProduct_vertical_nonpos (hΩ : IsOpen Ω)
    (hc : Ω ∩ c.Z = c.region ∩ c.Z) (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) {x : Fin n → ℝ}
    (hx : x ∈ c.overlap c') (h2 : DifferentiableAt ℝ c'.φ (c.transition c' x)) :
    normalVec c'.k c'.φ (c.transition c' x) ⬝ᵥ (c'.Q.1ᵀ *ᵥ (c.Q.1 *ᵥ Pi.single c.k 1)) ≤ 0 := by
  set T := c.transition c'
  set d : Fin (n + 1) → ℝ := c.Q.1 *ᵥ Pi.single c.k 1
  set w₀ := c'.Q.1ᵀ *ᵥ d
  set y := c.graphMap x
  set e : Fin n → ℝ := fun l => w₀ (c'.k.succAbove l)
  have hy' : c'.graphMap (T x) = y := graphMap_transition hΩ hc hc' hx
  -- the points `y + t d`, `t > 0` small, lie in `Ω ∩ Z'`
  have hcurve : ∀ t : ℝ, y + t • d = rigidMotion c.Q c.x₀ (Fin.insertNth c.k (c.φ x + t) x) := by
    intro t
    have h : Fin.insertNth c.k (c.φ x + t) x = graphPoint c.k c.φ x + t • Pi.single c.k 1 := by
      funext i
      refine Fin.succAboveCases c.k ?_ (fun l => ?_) i
      · simp [graphPoint]
      · simp [graphPoint, Fin.succAbove_ne]
    rw [h, rigidMotion_apply, mulVec_add, mulVec_smul]
    simp only [y, graphMap, rigidMotion_apply, d]
    abel
  have hcont : Continuous fun t : ℝ => y + t • d := continuous_const.add
    (continuous_id.smul continuous_const)
  have hZZ : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • d ∈ c.Z ∩ c'.Z := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact (c.isOpen_Z.inter c'.isOpen_Z).mem_nhds hx
  have hpt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c'.φ (T x + t • e) - c'.φ (T x) - t * w₀ c'.k < 0 := by
    filter_upwards [nhdsWithin_le_nhds hZZ, self_mem_nhdsWithin] with t ht htpos
    have hreg : y + t • d ∈ c.region := by
      rw [hcurve t]
      exact ⟨_, by simpa [epigraphSet] using htpos, rfl⟩
    have hΩt : y + t • d ∈ Ω := by
      have : y + t • d ∈ c.region ∩ c.Z := ⟨hreg, ht.1⟩
      rw [← hc] at this
      exact this.1
    have hreg' : y + t • d ∈ c'.region := by
      have : y + t • d ∈ Ω ∩ c'.Z := ⟨hΩt, ht.2⟩
      rw [hc'] at this
      exact this.1
    obtain ⟨z, hz, hzy⟩ := hreg'
    have hz' : z = graphPoint c'.k c'.φ (T x) + t • w₀ := by
      have := congrArg (fun u => c'.Q.1ᵀ *ᵥ (u - c'.x₀)) hzy
      simp only [transpose_rigidMotion] at this
      rw [this, ← hy', graphMap, add_sub_right_comm, mulVec_add, transpose_rigidMotion,
        mulVec_smul]
    have hzk : z c'.k = c'.φ (T x) + t * w₀ c'.k := by
      rw [hz']; simp [graphPoint]
    have hzd : (fun l => z (c'.k.succAbove l)) = T x + t • e := by
      funext l; rw [hz']; simp [graphPoint, e]
    have := hz
    simp only [epigraphSet, mem_ofPred_eq, hzd, hzk] at this
    linarith
  -- the slope at `0`
  have hline : HasDerivAt (fun t : ℝ => T x + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add (T x)
  have hg : HasDerivAt (fun t : ℝ => c'.φ (T x + t • e) - c'.φ (T x) - t * w₀ c'.k)
      (fderiv ℝ c'.φ (T x) e - w₀ c'.k) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => c'.φ (T x + t • e)) (fderiv ℝ c'.φ (T x) e) 0 :=
      h2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    have h3 := (h1.sub_const (c'.φ (T x))).sub ((hasDerivAt_id' (0 : ℝ)).mul_const (w₀ c'.k))
    rw [one_mul] at h3
    exact h3
  have hle : fderiv ℝ c'.φ (T x) e - w₀ c'.k ≤ 0 := by
    refine le_of_tendsto hg.tendsto_slope_zero_right ?_
    filter_upwards [hpt, self_mem_nhdsWithin] with t ht htpos
    simp only [zero_add, smul_eq_mul, zero_smul, add_zero, sub_self, zero_mul, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (le_of_lt htpos)) ht.le
  have hv : fderiv ℝ c'.φ (T x) e = ∑ l, e l * graphPartial c'.φ (T x) l := by
    have he' : e = ∑ l, e l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
      funext j; simp [Pi.single_apply]
    conv_lhs => rw [he']
    simp only [map_sum, map_smul, smul_eq_mul, graphPartial]
  rw [dotProduct, Fin.sum_univ_succAbove _ c'.k]
  simp only [normalVec, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [hv] at hle
  have hsum : ∑ l, graphPartial c'.φ (T x) l * w₀ (c'.k.succAbove l) =
      ∑ l, e l * graphPartial c'.φ (T x) l :=
    Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [hsum]
  linarith

/-- **The normals of two charts agree** at the common boundary points where both graph functions
are differentiable. -/
private theorem normal_eq_of_differentiableAt (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) {x : Fin n → ℝ} (hx : x ∈ c.overlap c')
    (h1 : DifferentiableAt ℝ c.φ x) (h2 : DifferentiableAt ℝ c'.φ (c.transition c' x)) :
    c.normal (c.graphMap x) = c'.normal (c.graphMap x) := by
  set T := c.transition c'
  set N := normalVec c.k c.φ x
  set N' := normalVec c'.k c'.φ (T x)
  set A := graphArea c.φ x
  set A' := graphArea c'.φ (T x)
  have hA : 0 < A := lt_of_lt_of_le one_pos (one_le_graphArea _ _)
  have hA' : 0 < A' := lt_of_lt_of_le one_pos (one_le_graphArea _ _)
  have heq := fderiv_graphMap_eq hΩ hc hc' hx h1 h2
  -- `Q' N'` is orthogonal to the tangent vectors of `c`
  have hperp : ∀ v, (c'.Q.1 *ᵥ N') ⬝ᵥ (c.Q.1 *ᵥ graphDeriv c.k (fderiv ℝ c.φ x) v) = 0 := by
    intro v
    have h := congrArg (fun M : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) => M v) heq
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, rotCLM_apply] at h
    rw [h, dotProduct_mulVec_orthogonal]
    exact normalVec_dotProduct_graphDeriv _ _ _ _
  set w := c.Q.1ᵀ *ᵥ (c'.Q.1 *ᵥ N')
  have hw : ∀ v, w ⬝ᵥ graphDeriv c.k (fderiv ℝ c.φ x) v = 0 := fun v => by
    rw [transpose_mulVec_dotProduct]; exact hperp v
  have hwN : w = (-w c.k) • N := by
    funext i
    refine Fin.succAboveCases c.k ?_ (fun l => ?_) i
    · simp [N, normalVec]
    · have h := hw (Pi.single l 1)
      rw [graphDeriv_apply, dotProduct, Fin.sum_univ_succAbove _ c.k] at h
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
      rw [Finset.sum_eq_single l (fun m _ hm => by simp [hm]) (by simp)] at h
      simp only [Pi.single_eq_same, mul_one] at h
      simp only [Pi.smul_apply, smul_eq_mul, N, normalVec, Fin.insertNth_apply_succAbove]
      change w c.k * graphPartial c.φ x l + w (c.k.succAbove l) = 0 at h
      linarith
  have hQw : c.Q.1 *ᵥ w = c'.Q.1 *ᵥ N' := by
    simp only [w]
    rw [mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff _ _).1 c.Q.2, one_mulVec]
  have hu : c'.Q.1 *ᵥ N' = (-w c.k) • (c.Q.1 *ᵥ N) := by
    calc c'.Q.1 *ᵥ N' = c.Q.1 *ᵥ w := hQw.symm
      _ = c.Q.1 *ᵥ ((-w c.k) • N) := congrArg _ hwN
      _ = _ := mulVec_smul _ _ _
  -- the sign
  have hsign : 0 ≤ -w c.k := by
    have h := normalVec_dotProduct_vertical_nonpos hΩ hc hc' hx h2
    have hwk : w c.k = N' ⬝ᵥ (c'.Q.1ᵀ *ᵥ (c.Q.1 *ᵥ Pi.single c.k 1)) := by
      rw [dotProduct_comm, transpose_mulVec_dotProduct c'.Q, dotProduct_comm,
        ← transpose_mulVec_dotProduct c.Q, dotProduct_single, mul_one]
    linarith
  -- the lengths
  have hlen : (-w c.k) * A = A' := by
    have h := congrArg (fun u => u ⬝ᵥ u) hu
    simp only [dotProduct_mulVec_orthogonal, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      normalVec_dotProduct_self, N, N'] at h
    have h' : A' ^ 2 = ((-w c.k) * A) ^ 2 := by rw [h]; ring
    exact ((sq_eq_sq₀ (mul_nonneg hsign hA.le) hA'.le).1 h'.symm)
  rw [normal_graphMap, ← graphMap_transition hΩ hc hc' hx, normal_graphMap, graphNormal_eq,
    graphNormal_eq, mulVec_smul, mulVec_smul]
  change A⁻¹ • (c.Q.1 *ᵥ N) = A'⁻¹ • (c'.Q.1 *ᵥ N')
  rw [hu, smul_smul, ← hlen]
  have hl : -w c.k ≠ 0 := fun h0 => by rw [h0, zero_mul] at hlen; exact hA'.ne' hlen.symm
  congr 1
  field_simp
  exact (div_self fun h => hl (by rw [h, neg_zero])).symm

/-- **The normals of two charts agree almost everywhere on the overlap.** -/
theorem ae_normal_eq (hΩ : IsOpen Ω) (hc : Ω ∩ c.Z = c.region ∩ c.Z)
    (hc' : Ω ∩ c'.Z = c'.region ∩ c'.Z) :
    ∀ᵐ x, x ∈ c.overlap c' → c.normal (c.graphMap x) = c'.normal (c.graphMap x) := by
  obtain ⟨s, -, hsS, hnull, -, -, -, hd, -⟩ := transition_data hΩ hc hc'
  have h : ∀ᵐ x, x ∉ c.overlap c' \ s := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [h] with x hx hxS
  have hxs : x ∈ s := by by_contra h'; exact hx ⟨hxS, h'⟩
  exact normal_eq_of_differentiableAt hΩ hc hc' hxS (hd x hxs).1 (hd x hxs).2

end LipschitzChart

/-! ## The boundary measure -/

namespace LipschitzDomain

variable (D : LipschitzDomain n)

/-- `∂Ω` is covered by the sets `Zᵢ` of the charts. -/
private theorem frontier_subset_iUnion_Z : frontier D.Ω ⊆ ⋃ i, (D.chart i).Z := by
  intro x hx
  rw [frontier, D.isOpen_Ω.interior_eq] at hx
  have h1 := D.sum_ψ x hx.1
  rw [Fintype.sum_option, image_eq_zero_of_notMem_tsupport fun h => hx.2 (D.tsupport_ψ_none h),
    zero_add] at h1
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1.trans_ne one_ne_zero)
  exact mem_iUnion.2 ⟨i, D.tsupport_ψ_some i (subset_tsupport _ hi)⟩

/-- The Borel piece `Bᵢ = Zᵢ \ ⋃_{j < i} Zⱼ` of the boundary charts. -/
def piece (i : Fin D.N) : Set (Fin (n + 1) → ℝ) := (D.chart i).Z \ ⋃ j < i, (D.chart j).Z

theorem measurableSet_piece (i : Fin D.N) : MeasurableSet (D.piece i) :=
  (D.chart i).isOpen_Z.measurableSet.diff
    (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => (D.chart j).isOpen_Z.measurableSet)

theorem piece_subset_Z (i : Fin D.N) : D.piece i ⊆ (D.chart i).Z := sdiff_subset

/-- On `∂Ω` the indicators of the pieces sum to `1`. -/
theorem sum_indicator_piece {y : Fin (n + 1) → ℝ} (hy : y ∈ frontier D.Ω) {M : Type*}
    [AddCommMonoid M] (g : (Fin (n + 1) → ℝ) → M) : ∑ i, (D.piece i).indicator g y = g y := by
  classical
  have hex : ∃ i, y ∈ (D.chart i).Z := mem_iUnion.1 (D.frontier_subset_iUnion_Z hy)
  have hne : (Finset.univ.filter fun i => y ∈ (D.chart i).Z).Nonempty := by
    obtain ⟨i, hi⟩ := hex; exact ⟨i, by simp [hi]⟩
  set i₀ := (Finset.univ.filter fun i => y ∈ (D.chart i).Z).min' hne
  have hi₀ : y ∈ (D.chart i₀).Z := by
    have := Finset.min'_mem _ hne
    simpa using this
  have hmin : ∀ j, y ∈ (D.chart j).Z → i₀ ≤ j := fun j hj =>
    Finset.min'_le _ _ (by simpa using hj)
  have hpiece : ∀ j, y ∈ D.piece j ↔ j = i₀ := by
    intro j
    constructor
    · rintro ⟨hj, hj'⟩
      refine le_antisymm ?_ (hmin j hj)
      by_contra hlt
      push Not at hlt
      exact hj' (mem_iUnion₂.2 ⟨i₀, hlt, hi₀⟩)
    · rintro rfl
      refine ⟨hi₀, fun h => ?_⟩
      obtain ⟨j, hj, hjy⟩ := mem_iUnion₂.1 h
      exact absurd (hmin j hjy) (not_le.2 hj)
  rw [Finset.sum_eq_single i₀ (fun j _ hj => indicator_of_notMem (fun h => hj ((hpiece j).1 h)) _)
    (by simp), indicator_of_mem ((hpiece i₀).2 rfl)]

/-- The pieces are disjoint. -/
private theorem indicator_piece_eq {i j : Fin D.N} {y : Fin (n + 1) → ℝ} (hi : y ∈ D.piece i)
    (hj : y ∈ D.piece j) : i = j := by
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj.2 (mem_iUnion₂.2 ⟨i, h, hi.1⟩)
  · exact hi.2 (mem_iUnion₂.2 ⟨j, h, hj.1⟩)

/-- The density `1_{Bᵢ}(A(x', φ(x'))) √(1 + |∇φ|²)` of the boundary measure in the chart `i`. -/
def pieceDensity (i : Fin D.N) (x' : Fin n → ℝ) : ℝ :=
  (D.piece i).indicator (fun _ => (1 : ℝ)) ((D.chart i).graphMap x') * graphArea (D.chart i).φ x'

private theorem measurable_pieceDensity (i : Fin D.N) : Measurable (D.pieceDensity i) :=
  ((measurable_const.indicator (D.measurableSet_piece i)).comp
    (D.chart i).continuous_graphMap.measurable).mul (measurable_graphArea _)

/-- **The boundary measure `σ` of a Lipschitz domain**: the sum over the charts of the images of
`1_{Bᵢ} √(1 + |∇φᵢ|²) dx'` under the graph maps, `Bᵢ = Zᵢ \ ⋃_{j < i} Zⱼ`. -/
def boundaryMeasure : Measure (Fin (n + 1) → ℝ) :=
  ∑ i, (volume.withDensity fun x' => ENNReal.ofReal (D.pieceDensity i x')).map
    (D.chart i).graphMap

/-- **`∫⁻ g dσ` chart by chart.** -/
theorem lintegral_boundaryMeasure {g : (Fin (n + 1) → ℝ) → ENNReal} (hg : Measurable g) :
    ∫⁻ y, g y ∂D.boundaryMeasure = ∑ i, ∫⁻ x', (D.piece i).indicator g ((D.chart i).graphMap x') *
      ENNReal.ofReal (graphArea (D.chart i).φ x') := by
  rw [boundaryMeasure, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_map hg (D.chart i).continuous_graphMap.measurable,
    show (fun a => g ((D.chart i).graphMap a)) = g ∘ (D.chart i).graphMap from rfl,
    lintegral_withDensity_eq_lintegral_mul _
      (D.measurable_pieceDensity i).ennreal_ofReal (hg.comp (D.chart i).continuous_graphMap.measurable)]
  refine lintegral_congr fun x' => ?_
  simp only [Pi.mul_apply, Function.comp_apply, pieceDensity]
  by_cases h : (D.chart i).graphMap x' ∈ D.piece i
  · simp [indicator_of_mem h, mul_comm]
  · simp [indicator_of_notMem h]

/-- `σ` sees `g` only on `∂Ω`. -/
private theorem lintegral_boundaryMeasure_congr {g g' : (Fin (n + 1) → ℝ) → ENNReal} (hg : Measurable g)
    (hg' : Measurable g') (h : ∀ y ∈ frontier D.Ω, g y = g' y) :
    ∫⁻ y, g y ∂D.boundaryMeasure = ∫⁻ y, g' y ∂D.boundaryMeasure := by
  rw [D.lintegral_boundaryMeasure hg, D.lintegral_boundaryMeasure hg']
  refine Finset.sum_congr rfl fun i _ => lintegral_congr fun x' => ?_
  by_cases hx : (D.chart i).graphMap x' ∈ D.piece i
  · rw [indicator_of_mem hx, indicator_of_mem hx, h _ ((D.chart i).graphMap_mem_frontier D.isOpen_Ω
      (D.inter_eq i) (D.piece_subset_Z i hx))]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- **`σ` in one chart**: for any chart `c` of `Ω` and `g ≥ 0` vanishing off `Z`,
`∫⁻ g dσ = ∫⁻ g(A(x', φ(x'))) √(1 + |∇φ|²) dx'`. -/
theorem lintegral_boundaryMeasure_chart (c : LipschitzChart n)
    (hc : D.Ω ∩ c.Z = c.region ∩ c.Z) {g : (Fin (n + 1) → ℝ) → ENNReal} (hg : Measurable g)
    (hg0 : ∀ y, y ∉ c.Z → g y = 0) :
    ∫⁻ y, g y ∂D.boundaryMeasure =
      ∫⁻ x', g (c.graphMap x') * ENNReal.ofReal (graphArea c.φ x') := by
  rw [D.lintegral_boundaryMeasure hg]
  have hch : ∀ i, ∫⁻ x', (D.piece i).indicator g ((D.chart i).graphMap x') *
      ENNReal.ofReal (graphArea (D.chart i).φ x') =
      ∫⁻ x', (D.piece i).indicator g (c.graphMap x') * ENNReal.ofReal (graphArea c.φ x') := by
    intro i
    refine LipschitzChart.lintegral_graphMap_eq D.isOpen_Ω (D.inter_eq i) hc _ fun y hy => ?_
    by_cases hyp : y ∈ D.piece i
    · rw [indicator_of_mem hyp]
      exact hg0 y fun h => hy ⟨D.piece_subset_Z i hyp, h⟩
    · exact indicator_of_notMem hyp _
  simp_rw [hch]
  rw [← lintegral_finsetSum (f := fun i x' => (D.piece i).indicator g (c.graphMap x') *
    ENNReal.ofReal (graphArea c.φ x')) _ fun i _ => ((hg.indicator (D.measurableSet_piece i)).comp
    c.continuous_graphMap.measurable).mul (measurable_graphArea _).ennreal_ofReal]
  refine lintegral_congr fun x' => ?_
  rw [← Finset.sum_mul]
  by_cases hx : c.graphMap x' ∈ c.Z
  · rw [D.sum_indicator_piece (c.graphMap_mem_frontier D.isOpen_Ω hc hx) g]
  · rw [hg0 _ hx, zero_mul, Finset.sum_eq_zero fun i _ => by
      by_cases hi : c.graphMap x' ∈ D.piece i <;> simp [hi, hg0 _ hx], zero_mul]

/-- **The boundary measure does not depend on the charts**: two Lipschitz structures on the same
open set have the same boundary measure. -/
theorem boundaryMeasure_eq (D' : LipschitzDomain n) (hΩ : D.Ω = D'.Ω) :
    D.boundaryMeasure = D'.boundaryMeasure := by
  ext E hE
  rw [← lintegral_indicator_one hE, ← lintegral_indicator_one hE]
  have hm : Measurable (E.indicator (1 : (Fin (n + 1) → ℝ) → ENNReal)) :=
    measurable_one.indicator hE
  have hpm : ∀ j, Measurable ((D'.piece j).indicator (E.indicator 1 :
      (Fin (n + 1) → ℝ) → ENNReal)) := fun j => hm.indicator (D'.measurableSet_piece j)
  rw [D.lintegral_boundaryMeasure_congr hm (Finset.measurable_sum _ fun j _ => hpm j)
    (g' := fun y => ∑ j, (D'.piece j).indicator (E.indicator 1) y) fun y hy => ?_]
  · rw [lintegral_finsetSum _ fun j _ => hpm j, D'.lintegral_boundaryMeasure hm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [D.lintegral_boundaryMeasure_chart (D'.chart j) (hΩ ▸ D'.inter_eq j) (hpm j)
      fun y hy => indicator_of_notMem (fun h => hy (D'.piece_subset_Z j h)) _]
  · rw [hΩ] at hy
    exact (D'.sum_indicator_piece hy _).symm

/-- `σ` is carried by `∂Ω`. -/
theorem boundaryMeasure_compl_frontier : D.boundaryMeasure (frontier D.Ω)ᶜ = 0 := by
  have hm : MeasurableSet (frontier D.Ω)ᶜ := isClosed_frontier.measurableSet.compl
  rw [← lintegral_indicator_one hm, D.lintegral_boundaryMeasure_congr
    (measurable_one.indicator hm) measurable_zero (g' := 0) fun y hy => by
      simp [indicator_of_notMem (show y ∉ (frontier D.Ω)ᶜ from fun h => h hy)]]
  simp

/-- The graph points of the chart `i` lying in `Zᵢ` form a compact set of parameters. -/
theorem isCompact_graphMap_preimage_closure (i : Fin D.N) :
    IsCompact {x' | (D.chart i).graphMap x' ∈ closure D.Ω} := by
  set c := D.chart i
  refine ((D.isCompact_closure.image c.continuous_chartDrop)).of_isClosed_subset
    (isClosed_closure.preimage c.continuous_graphMap) fun x' hx' => ⟨_, hx', c.chartDrop_graphMap x'⟩

instance (D : LipschitzDomain n) : IsFiniteMeasure D.boundaryMeasure := by
  refine ⟨?_⟩
  rw [← setLIntegral_one, setLIntegral_univ, D.lintegral_boundaryMeasure measurable_const]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  set K := {x' | (D.chart i).graphMap x' ∈ closure D.Ω}
  have hK := D.isCompact_graphMap_preimage_closure i
  calc ∫⁻ x', (D.piece i).indicator (fun _ => (1 : ENNReal)) ((D.chart i).graphMap x') *
        ENNReal.ofReal (graphArea (D.chart i).φ x')
      ≤ ∫⁻ x', K.indicator (fun _ => ENNReal.ofReal √(1 + n * (D.chart i).L ^ 2)) x' := by
        refine lintegral_mono fun x' => ?_
        by_cases hx : (D.chart i).graphMap x' ∈ D.piece i
        · have hxK : x' ∈ K := (D.chart i).graphMap_mem_closure (D.inter_eq i)
            (D.piece_subset_Z i hx)
          rw [indicator_of_mem hx, indicator_of_mem hxK, one_mul]
          exact ENNReal.ofReal_le_ofReal (graphArea_le (D.chart i).lipschitz x')
        · rw [indicator_of_notMem hx, zero_mul]
          exact zero_le
    _ < ⊤ := by
        rw [lintegral_indicator (hK.isClosed.measurableSet), setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

end LipschitzDomain


/-! ## The flux as the integral of `⟨V, ν⟩` against `σ` -/

namespace LipschitzChart

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The parameters of the graph points lying in a compact set form a compact set. -/
private theorem isCompact_graphMap_preimage (c : LipschitzChart n) {K : Set (Fin (n + 1) → ℝ)}
    (hK : IsCompact K) : IsCompact {x' | c.graphMap x' ∈ K} :=
  (hK.image c.continuous_chartDrop).of_isClosed_subset
    (hK.isClosed.preimage c.continuous_graphMap) fun x' hx' => ⟨_, hx', c.chartDrop_graphMap x'⟩

/-- The components of the normal of a chart are at most `1` in absolute value. -/
theorem abs_normal_le (c : LipschitzChart n) (y : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    |c.normal y m| ≤ 1 := by
  have h : ∑ j, c.normal y j ^ 2 = 1 := by
    have h1 := dotProduct_mulVec_orthogonal c.Q (graphNormal c.k c.φ (c.chartDrop y))
      (graphNormal c.k c.φ (c.chartDrop y))
    rw [← sum_graphNormal_sq c.k c.φ (c.chartDrop y)]
    simpa [normal, dotProduct, sq] using h1
  have hle : c.normal y m ^ 2 ≤ 1 :=
    h ▸ Finset.single_le_sum (f := fun j => c.normal y j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ m)
  exact (sq_le_one_iff_abs_le_one _).1 hle

/-- **The chart flux as an integral of `⟨W, ν⟩`**:
`flux W = ∫ √(1 + |∇φ|²) ⟨W, ν⟩(A(x', φ(x'))) dx'`, `ν` the outward unit normal of the chart. -/
theorem flux_eq_integral_normal (c : LipschitzChart n) (W : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) :
    c.flux W = ∫ x', graphArea c.φ x' • ∑ m, c.normal (c.graphMap x') m • W m (c.graphMap x') := by
  refine integral_congr_ae (ae_of_all _ fun x' => ?_)
  simp only [graphFlux_eq_graphArea_smul, motionField, normal_graphMap]
  congr 1
  simp only [Finset.smul_sum, smul_smul, mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  rfl

/-- Integrability of `√(1 + |∇φ|²) G(A(x', φ(x')))` for a bounded measurable `G` vanishing off a
compact set. -/
private theorem integrable_graphArea_smul (c : LipschitzChart n) {K : Set (Fin (n + 1) → ℝ)}
    (hK : IsCompact K) {G : (Fin (n + 1) → ℝ) → F} (hG : StronglyMeasurable G) {C : ℝ}
    (hb : ∀ x', c.graphMap x' ∈ K → ‖G (c.graphMap x')‖ ≤ C)
    (h0 : ∀ x', c.graphMap x' ∉ K → G (c.graphMap x') = 0) :
    Integrable fun x' => graphArea c.φ x' • G (c.graphMap x') := by
  set S := {x' | c.graphMap x' ∈ K}
  have hS := c.isCompact_graphMap_preimage hK
  refine Integrable.mono' ((integrableOn_const (C := √(1 + n * c.L ^ 2) * C)
    hS.measure_lt_top.ne eNorm_ne_top).integrable_indicator hS.isClosed.measurableSet)
    ((measurable_graphArea _).aestronglyMeasurable.smul
      (hG.comp_measurable c.continuous_graphMap.measurable).aestronglyMeasurable)
    (ae_of_all _ fun x' => ?_)
  by_cases hx : x' ∈ S
  · rw [indicator_of_mem hx, norm_smul, Real.norm_of_nonneg (by
      linarith [one_le_graphArea c.φ x'])]
    exact mul_le_mul (graphArea_le c.lipschitz x') (hb _ hx) (norm_nonneg _) (Real.sqrt_nonneg _)
  · rw [indicator_of_notMem hx, h0 _ hx, smul_zero, norm_zero]

end LipschitzChart

namespace LipschitzDomain

variable (D : LipschitzDomain n) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The outward unit normal of a Lipschitz domain**, chart by chart on the pieces `Bᵢ`. -/
def normal (y : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  ∑ i, (D.piece i).indicator (D.chart i).normal y

private theorem normal_of_mem_piece {i : Fin D.N} {y : Fin (n + 1) → ℝ} (hy : y ∈ D.piece i) :
    D.normal y = (D.chart i).normal y := by
  rw [normal, Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem
    (fun h => hj (D.indicator_piece_eq h hy)) _) (by simp), indicator_of_mem hy]

theorem measurable_normal : Measurable D.normal :=
  Finset.measurable_sum _ fun i _ => (D.chart i).measurable_normal.indicator (D.measurableSet_piece i)

/-- **The normal is a unit vector** `σ`-almost everywhere: on `∂Ω`, its components are at most `1`
and it is the unit normal of a chart. -/
theorem abs_normal_le {y : Fin (n + 1) → ℝ} (hy : y ∈ frontier D.Ω) (m : Fin (n + 1)) :
    |D.normal y m| ≤ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, y ∈ D.piece i := by
    by_contra h
    push Not at h
    have := D.sum_indicator_piece hy (fun _ => (1 : ℝ))
    simp [indicator_of_notMem (h _)] at this
  rw [D.normal_of_mem_piece hi]
  exact (D.chart i).abs_normal_le y m

private theorem pieceDensity_nonneg (i : Fin D.N) (x' : Fin n → ℝ) : 0 ≤ D.pieceDensity i x' :=
  mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (le_trans zero_le_one (one_le_graphArea _ _))

/-- **`∫ f dσ` chart by chart**, for `f` integrable. -/
theorem integral_boundaryMeasure {f : (Fin (n + 1) → ℝ) → F}
    (hf : Integrable f D.boundaryMeasure) :
    ∫ y, f y ∂D.boundaryMeasure =
      ∑ i, ∫ x', D.pieceDensity i x' • f ((D.chart i).graphMap x') := by
  have hle : ∀ i, (volume.withDensity fun x' => ENNReal.ofReal (D.pieceDensity i x')).map
      (D.chart i).graphMap ≤ D.boundaryMeasure := fun i =>
    Finset.single_le_sum (f := fun i => (volume.withDensity fun x' =>
      ENNReal.ofReal (D.pieceDensity i x')).map (D.chart i).graphMap)
      (fun j _ => Measure.zero_le _) (Finset.mem_univ i)
  rw [boundaryMeasure, integral_finsetSum_measure fun i _ => hf.mono_measure (hle i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_map (D.chart i).continuous_graphMap.aemeasurable
      (hf.mono_measure (hle i)).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (D.measurable_pieceDensity i).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (D.pieceDensity_nonneg i _)]

/-- **The flux is the integral of `⟨V, ν⟩` against the boundary measure**:
`flux V = ∫_{∂Ω} ⟨V, ν⟩ dσ` for continuous `V`. -/
theorem integral_normal_boundaryMeasure {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    (hV : ∀ j, Continuous (V j)) :
    ∫ y, ∑ j, D.normal y j • V j y ∂D.boundaryMeasure = D.flux V := by
  set h : LipschitzChart n → (Fin (n + 1) → ℝ) → F := fun c y => ∑ m, c.normal y m • V m y
  have hK := D.isCompact_closure
  obtain ⟨CV, hCV⟩ := hK.exists_bound_of_continuousOn
    (f := fun y => ∑ m, ‖V m y‖) (continuous_finsetSum _ fun m _ => (hV m).norm).continuousOn
  have hCV0 : ∀ y ∈ closure D.Ω, ∑ m, ‖V m y‖ ≤ CV := fun y hy =>
    (le_abs_self _).trans (by simpa using hCV y hy)
  have hhb : ∀ c : LipschitzChart n, ∀ y ∈ closure D.Ω, ‖h c y‖ ≤ CV := fun c y hy =>
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (c.abs_normal_le y m)).trans (hCV0 y hy))
  have hVm : ∀ m, StronglyMeasurable (V m) := fun m => (hV m).stronglyMeasurable
  have hhm : ∀ c : LipschitzChart n, StronglyMeasurable (h c) := fun c =>
    Finset.stronglyMeasurable_fun_sum _ fun m _ =>
      ((measurable_pi_apply m).comp c.measurable_normal).stronglyMeasurable.smul (hVm m)
  obtain ⟨Cψ, hCψ⟩ : ∃ C, ∀ a y, ‖D.ψ a y‖ ≤ C := by
    choose C hC using fun a => (D.hasCompactSupport_ψ a).exists_bound_of_continuous
      (D.contDiff_ψ a).continuous
    exact ⟨∑ a, |C a|, fun a y => (hC a y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun a => |C a|) (fun _ _ => abs_nonneg _) (Finset.mem_univ a)))⟩
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ none 0)
  set C' := max CV 0
  have hhb' : ∀ c : LipschitzChart n, ∀ y ∈ closure D.Ω, ‖h c y‖ ≤ C' := fun c y hy =>
    (hhb c y hy).trans (le_max_left _ _)
  have hψ1 : ∀ y ∈ frontier D.Ω, ∑ i, D.ψ (some i) y = 1 := fun y hy => by
    have h1 := D.sum_ψ y (frontier_subset_closure hy)
    rw [frontier, D.isOpen_Ω.interior_eq] at hy
    rwa [Fintype.sum_option, image_eq_zero_of_notMem_tsupport fun h' =>
      hy.2 (D.tsupport_ψ_none h'), zero_add] at h1
  -- integrability of the chart integrands
  have hint : ∀ (c : LipschitzChart n), D.Ω ∩ c.Z = c.region ∩ c.Z →
      ∀ G : (Fin (n + 1) → ℝ) → F, StronglyMeasurable G → (∀ y, y ∉ c.Z → G y = 0) →
      (∀ y ∈ closure D.Ω, ‖G y‖ ≤ Cψ * C') →
      Integrable fun x' => graphArea c.φ x' • G (c.graphMap x') :=
    fun c hc G hG hZ hb => c.integrable_graphArea_smul hK hG
      (fun x' hx => hb _ hx) fun x' hx =>
        hZ _ fun hz => hx (c.graphMap_mem_closure hc hz)
  set G : Fin D.N → LipschitzChart n → Fin D.N → (Fin (n + 1) → ℝ) → F :=
    fun i c j y => D.ψ (some i) y • (D.piece j).indicator (h c) y
  have hGm : ∀ i c j, StronglyMeasurable (G i c j) := fun i c j =>
    (D.contDiff_ψ _).continuous.stronglyMeasurable.smul
      ((hhm c).indicator (D.measurableSet_piece j))
  have hGb : ∀ i c j, ∀ y ∈ closure D.Ω, ‖G i c j y‖ ≤ Cψ * C' := fun i c j y hy => by
    rw [norm_smul]
    refine mul_le_mul (hCψ _ y) ?_ (norm_nonneg _) hCψ0
    by_cases hyp : y ∈ D.piece j
    · rw [indicator_of_mem hyp]; exact hhb' c y hy
    · rw [indicator_of_notMem hyp, norm_zero]; exact le_max_right _ _
  have hGZi : ∀ i c j y, y ∉ (D.chart i).Z → G i c j y = 0 := fun i c j y hy => by
    simp only [G]
    rw [image_eq_zero_of_notMem_tsupport fun h' => hy (D.tsupport_ψ_some i h'), zero_smul]
  have hGZj : ∀ i c j y, y ∉ (D.chart j).Z → G i c j y = 0 := fun i c j y hy => by
    simp only [G]
    rw [indicator_of_notMem fun h' => hy (D.piece_subset_Z j h'), smul_zero]
  -- the left side, chart by chart
  have hintσ : Integrable (fun y => ∑ j, D.normal y j • V j y) D.boundaryMeasure := by
    refine Integrable.of_bound (Finset.stronglyMeasurable_fun_sum _ fun m _ =>
      ((measurable_pi_apply m).comp D.measurable_normal).stronglyMeasurable.smul
        (hVm m)).aestronglyMeasurable C' ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 D.boundaryMeasure_compl_frontier] with y hy
    have hy' : y ∈ frontier D.Ω := not_not.1 hy
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans
      ((hCV0 y (frontier_subset_closure hy')).trans (le_max_left _ _)))
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (D.abs_normal_le hy' m)
  rw [D.integral_boundaryMeasure hintσ]
  have hL : ∀ j, ∫ x', D.pieceDensity j x' • ∑ m, D.normal ((D.chart j).graphMap x') m •
      V m ((D.chart j).graphMap x') = ∫ x', graphArea (D.chart j).φ x' •
        (D.piece j).indicator (h (D.chart j)) ((D.chart j).graphMap x') := fun j =>
    integral_congr_ae (ae_of_all _ fun x' => by
      by_cases hx : (D.chart j).graphMap x' ∈ D.piece j
      · simp only [pieceDensity, indicator_of_mem hx, one_mul, D.normal_of_mem_piece hx, h]
      · simp [pieceDensity, indicator_of_notMem hx])
  have hR : D.flux V = ∑ i, ∫ x', graphArea (D.chart i).φ x' •
      (D.ψ (some i) ((D.chart i).graphMap x') • h (D.chart i) ((D.chart i).graphMap x')) := by
    simp only [flux, LipschitzChart.flux_eq_integral_normal]
    refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun x' => ?_)
    simp only [h, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    ring
  simp_rw [hL]
  rw [hR]
  -- the partition of unity in the chart `j`
  have s1 : ∀ j, ∫ x', graphArea (D.chart j).φ x' •
      (D.piece j).indicator (h (D.chart j)) ((D.chart j).graphMap x') =
      ∑ i, ∫ x', graphArea (D.chart j).φ x' • G i (D.chart j) j ((D.chart j).graphMap x') := by
    intro j
    rw [← integral_finsetSum _ fun i _ => hint (D.chart j) (D.inter_eq j) _ (hGm i _ j)
      (hGZj i _ j) (hGb i _ j)]
    refine integral_congr_ae (ae_of_all _ fun x' => ?_)
    simp only [G, ← Finset.smul_sum, ← Finset.sum_smul]
    by_cases hx : (D.chart j).graphMap x' ∈ D.piece j
    · rw [hψ1 _ ((D.chart j).graphMap_mem_frontier D.isOpen_Ω (D.inter_eq j)
        (D.piece_subset_Z j hx)), one_smul]
    · simp [indicator_of_notMem hx]
  -- the change of charts
  have s2 : ∀ i j, ∫ x', graphArea (D.chart j).φ x' • G i (D.chart j) j ((D.chart j).graphMap x') =
      ∫ x', graphArea (D.chart i).φ x' • G i (D.chart j) j ((D.chart i).graphMap x') :=
    fun i j => LipschitzChart.integral_graphMap_eq D.isOpen_Ω (D.inter_eq j) (D.inter_eq i) _
      fun y hy => by
        by_cases hj : y ∈ (D.chart j).Z
        · exact hGZi i _ j y fun hi => hy ⟨hj, hi⟩
        · exact hGZj i _ j y hj
  -- the normals agree
  have s3 : ∀ i j, ∫ x', graphArea (D.chart i).φ x' • G i (D.chart j) j ((D.chart i).graphMap x') =
      ∫ x', graphArea (D.chart i).φ x' • G i (D.chart i) j ((D.chart i).graphMap x') := by
    intro i j
    refine integral_congr_ae ?_
    filter_upwards [LipschitzChart.ae_normal_eq D.isOpen_Ω (D.inter_eq i) (D.inter_eq j)]
      with x' hx'
    by_cases ho : x' ∈ (D.chart i).overlap (D.chart j)
    · by_cases hp : (D.chart i).graphMap x' ∈ D.piece j
      · simp only [G, indicator_of_mem hp, h, hx' ho]
      · simp only [G, indicator_of_notMem hp]
    · have hnot : (D.chart i).graphMap x' ∉ (D.chart i).Z ∩ (D.chart j).Z := ho
      by_cases hi : (D.chart i).graphMap x' ∈ (D.chart i).Z
      · rw [hGZj i _ j _ fun hj => hnot ⟨hi, hj⟩, hGZj i _ j _ fun hj => hnot ⟨hi, hj⟩]
      · rw [hGZi i _ j _ hi, hGZi i _ j _ hi]
  -- the pieces sum to the whole boundary in the chart `i`
  have s5 : ∀ i, ∑ j, ∫ x', graphArea (D.chart i).φ x' • G i (D.chart i) j ((D.chart i).graphMap x') =
      ∫ x', graphArea (D.chart i).φ x' •
        (D.ψ (some i) ((D.chart i).graphMap x') • h (D.chart i) ((D.chart i).graphMap x')) := by
    intro i
    rw [← integral_finsetSum _ fun j _ => hint (D.chart i) (D.inter_eq i) _ (hGm i _ j)
      (hGZi i _ j) (hGb i _ j)]
    refine integral_congr_ae (ae_of_all _ fun x' => ?_)
    simp only [G, ← Finset.smul_sum]
    by_cases h0 : D.ψ (some i) ((D.chart i).graphMap x') = 0
    · simp [h0]
    · rw [D.sum_indicator_piece (y := (D.chart i).graphMap x')
        (D.mem_frontier_of_ψ_ne_zero i x' h0).2]
  calc ∑ j, ∫ x', graphArea (D.chart j).φ x' •
        (D.piece j).indicator (h (D.chart j)) ((D.chart j).graphMap x')
      = ∑ j, ∑ i, ∫ x', graphArea (D.chart i).φ x' •
          G i (D.chart i) j ((D.chart i).graphMap x') :=
        Finset.sum_congr rfl fun j _ => by
          rw [s1 j]; exact Finset.sum_congr rfl fun i _ => by rw [s2, s3]
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => s5 i

end LipschitzDomain

end ClassicalAnalysis
