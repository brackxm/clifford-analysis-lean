/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.LipschitzGraph
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import ClassicalAnalysis.PotentialTheory.ScaleInvariantHarmonic

/-!
# Lipschitz domains and the divergence theorem

Plan item 7, stage 2: the class of Lipschitz domains of
`ℝ^{n+1}`, their boundary flux chart by chart, and the divergence theorem on them.

* `rigidMotion Q x₀ z = Q z + x₀`, `Q` orthogonal: measure-preserving
  (`measurePreserving_rigidMotion`), a homeomorphism; `motionField Q x₀ W` — the field `W` read in
  the moved coordinates, `Qᵀ W(Q z + x₀)`, and `familyDiv_motionField` — **the divergence is
  invariant**, `div(Qᵀ W ∘ A) = (div W) ∘ A`;
* `LipschitzChart n` — a rigid motion `A`, a slot `k`, a Lipschitz `φ : ℝⁿ → ℝ` and an open set
  `Z`; `LipschitzDomain n` — **a Lipschitz domain**: an open `Ω` and finitely many charts with
  `Ω ∩ Z = A{x_k > φ(x')} ∩ Z`, and a `C¹` partition of unity `ψ` on `Ω̄`, `ψ none` with compact
  support in `Ω`, `ψ (some i)` with compact support in `Zᵢ`;
* `LipschitzDomain.flux D V` — **the boundary flux** `∑ᵢ ∫_{ℝⁿ} ⟨Ṽᵢ, (∇φᵢ, −1)⟩(x', φᵢ(x')) dx'`,
  `Ṽᵢ = Qᵢᵀ (ψᵢ V) ∘ Aᵢ` (`graphFlux`), the gradient of `φᵢ` existing almost everywhere by
  Rademacher's theorem;
* `LipschitzDomain.setIntegral_familyDiv` — **the divergence theorem on a Lipschitz domain**,
  `∫_Ω div V = flux V` for `V` of class `C¹` on an open set containing `Ω̄`: the field is cut off to
  a global one, split by the partition of unity, the interior piece has divergence integral `0`, and
  each chart piece is the divergence theorem above a Lipschitz graph
  (`setIntegral_epigraphSet_familyDiv`) after the rigid motion;
* `LipschitzChart.setIntegral_familyDiv` — the divergence theorem for a field with compact support
  in one chart;
* `LipschitzDomain.flux_eq_flux` — **the flux does not depend on the charts or on the partition of
  unity**, for fields of class `C¹` near `Ω̄`.
* `LipschitzDomain.ofCharts` — **the Lipschitz domain of given charts** covering `∂Ω`, `Ω` bounded,
  with mathlib's smooth partition of unity;
* `LipschitzChart.continuous_flux` — the chart flux of a family of fields continuous in a parameter on
  a compact set carrying the graph points is continuous (dominated convergence); graph points in `Zᵢ`
  lie in `∂Ω` (`LipschitzDomain.mem_frontier_of_ψ_ne_zero`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Matrix

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Rigid motions -/

/-- The rigid motion `z ↦ Q z + x₀`, `Q` orthogonal, as a homeomorphism. -/
def rigidMotion (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (x₀ : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) ≃ₜ (Fin (n + 1) → ℝ) :=
  (Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv.toHomeomorph.trans
    (Homeomorph.addRight x₀)

theorem rigidMotion_apply (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (x₀ z : Fin (n + 1) → ℝ) :
    rigidMotion Q x₀ z = Q.1 *ᵥ z + x₀ := rfl

/-- The rows of an orthogonal matrix are orthonormal: `∑ⱼ Q_{ij} Q_{mj} = δ_{im}`. -/
theorem sum_mul_orthogonal (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (i m : Fin (n + 1)) :
    ∑ j, Q.1 i j * Q.1 m j =
      if i = m then 1 else 0 := by
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff _ _).1 Q.2) i) m
  simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem abs_det_orthogonal (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) :
    |Q.1.det| = 1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' _ _).1 Q.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have h2 : |Q.1.det| ^ 2 = 1 := by rw [sq_abs, sq, h]
  nlinarith [abs_nonneg Q.1.det]

/-- **A rigid motion preserves the volume.** -/
theorem measurePreserving_rigidMotion (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x₀ : Fin (n + 1) → ℝ) : MeasurePreserving (rigidMotion Q x₀) volume volume := by
  have hlin : MeasurePreserving (Matrix.toLin' Q.1)
      volume volume := by
    refine ⟨(Matrix.toLin' Q.1).continuous_of_finiteDimensional.measurable, ?_⟩
    have hdet : LinearMap.det (Matrix.toLin' Q.1) ≠ 0 := by
      rw [LinearMap.det_toLin']
      intro h0
      have := abs_det_orthogonal Q
      rw [h0, abs_zero] at this
      exact zero_ne_one this
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet, LinearMap.det_toLin', abs_inv,
      abs_det_orthogonal, inv_one, ENNReal.ofReal_one, one_smul]
  exact (measurePreserving_add_right volume x₀).comp hlin

/-- The field `W` read in the coordinates moved by `A = rigidMotion Q x₀`: `Qᵀ W(A z)`. -/
def motionField (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (x₀ : Fin (n + 1) → ℝ)
    (W : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) (j : Fin (n + 1)) (z : Fin (n + 1) → ℝ) : F :=
  ∑ m, Q.1 m j • W m (rigidMotion Q x₀ z)

private theorem hasFDerivAt_rigidMotion (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x₀ z : Fin (n + 1) → ℝ) :
    HasFDerivAt (rigidMotion Q x₀)
      ((Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv :
        (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) z :=
  ((Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv.hasFDerivAt).add_const x₀

/-- **The divergence is invariant under rigid motions**: `div(Qᵀ W ∘ A) = (div W) ∘ A`. -/
theorem familyDiv_motionField (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ)
    (x₀ : Fin (n + 1) → ℝ) {W : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    (hW : ∀ m, Differentiable ℝ (W m)) (z : Fin (n + 1) → ℝ) :
    familyDiv (motionField Q x₀ W) z = familyDiv W (rigidMotion Q x₀ z) := by
  set M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Q.1
  have hcomp : ∀ m, HasFDerivAt (fun z => W m (rigidMotion Q x₀ z))
      ((fderiv ℝ (W m) (rigidMotion Q x₀ z)).comp
        ((Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv :
          (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))) z := fun m =>
    ((hW m) _).hasFDerivAt.comp z (hasFDerivAt_rigidMotion Q x₀ z)
  have hj : ∀ j, fderiv ℝ (motionField Q x₀ W j) z (Pi.single j 1) =
      ∑ m, M m j • fderiv ℝ (W m) (rigidMotion Q x₀ z) (fun i => M i j) := by
    intro j
    have h : HasFDerivAt (motionField Q x₀ W j)
        (∑ m, M m j • (fderiv ℝ (W m) (rigidMotion Q x₀ z)).comp
          ((Matrix.UnitaryGroup.toLinearEquiv Q).toContinuousLinearEquiv :
            (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ))) z :=
      HasFDerivAt.fun_sum fun m _ => (hcomp m).const_smul _
    rw [h.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 2
    change Matrix.toLin' M (Pi.single j 1) = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
    rfl
  have hrow : ∀ m, ∑ j, M m j • (fun i => M i j) = (Pi.single m 1 : Fin (n + 1) → ℝ) := by
    intro m
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_mul_orthogonal Q m i]
    by_cases hmi : i = m
    · subst hmi; simp
    · simp [hmi, Ne.symm hmi]
  simp only [familyDiv, hj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← hrow m, map_sum]
  simp only [map_smul]

/-! ## Divergence integrals -/

/-- The divergence vanishes off the supports of the components. -/
private theorem familyDiv_eq_zero_of_notMem {W : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    {x : Fin (n + 1) → ℝ} (hx : ∀ j, x ∉ tsupport (W j)) : familyDiv W x = 0 :=
  Finset.sum_eq_zero fun j _ => by
    have h' : x ∉ tsupport (fderiv ℝ (W j)) := fun h => hx j (tsupport_fderiv_subset ℝ h)
    rw [image_eq_zero_of_notMem_tsupport h']
    rfl

variable [CompleteSpace F]

/-- **The divergence of a field of class `C¹` with compact support integrates to `0`**: the
divergence theorem above a constant graph lying below the support. -/
theorem integral_familyDiv_eq_zero {W : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    (hW : ∀ j, ContDiff ℝ 1 (W j)) (hc : ∀ j, HasCompactSupport (W j)) :
    ∫ x, familyDiv W x = 0 := by
  have hK : IsCompact (⋃ j, tsupport (W j)) := isCompact_iUnion fun j => hc j
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hsub : ⋃ j, tsupport (W j) ⊆ epigraphSet 0 (fun _ => -R - 1) := fun x hx => by
    have h1 := hR hx
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have h2 : |x 0| ≤ ‖x‖ := norm_le_pi_norm x 0
    show -R - 1 < x 0
    linarith [neg_abs_le (x 0)]
  have h := setIntegral_epigraphSet_familyDiv (k := 0) (LipschitzWith.const (-R - 1)) hW hc
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    familyDiv_eq_zero_of_notMem fun j h' => hx (hsub (mem_iUnion.2 ⟨j, h'⟩))] at h
  rw [h]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x' => ?_)
  have hgp : ∀ j, W j (graphPoint 0 (fun _ => -R - 1) x') = 0 := fun j => by
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have := hsub (mem_iUnion.2 ⟨j, hmem⟩)
    simp [epigraphSet, graphPoint] at this
  simp [graphFlux, hgp]

/-! ## Lipschitz charts and domains -/

/-- **A Lipschitz chart** of `ℝ^{n+1}`: a rigid motion `A = rigidMotion Q x₀`, a slot `k`, a
Lipschitz function `φ : ℝⁿ → ℝ`, and an open set `Z`, where a domain is to look like
`A {x_k > φ(x')}`. -/
structure LipschitzChart (n : ℕ) where
  /-- The rotation of the chart. -/
  Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ
  /-- The translation of the chart. -/
  x₀ : Fin (n + 1) → ℝ
  /-- The slot of the graph coordinate. -/
  k : Fin (n + 1)
  /-- The graph function. -/
  φ : (Fin n → ℝ) → ℝ
  /-- A Lipschitz constant of `φ`. -/
  L : NNReal
  lipschitz : LipschitzWith L φ
  /-- The open set on which the chart describes the domain. -/
  Z : Set (Fin (n + 1) → ℝ)
  isOpen_Z : IsOpen Z

namespace LipschitzChart

variable (c : LipschitzChart n)

/-- The region of the chart, `A {x_k > φ(x')}`. -/
def region : Set (Fin (n + 1) → ℝ) := rigidMotion c.Q c.x₀ '' epigraphSet c.k c.φ

theorem measurableSet_region : MeasurableSet c.region :=
  (rigidMotion c.Q c.x₀).measurableEmbedding.measurableSet_image.2
    (measurableSet_epigraphSet c.k c.lipschitz.continuous)

/-- **The flux of a field through the graph of a chart**,
`∫_{ℝⁿ} ⟨Qᵀ W(A(x', φ(x'))), (∇φ, −1)⟩ dx'`. -/
def flux (W : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) : F :=
  ∫ x', graphFlux c.k c.φ (motionField c.Q c.x₀ W) x'

omit [CompleteSpace F] in
/-- The chart flux sees `W` only on the graph. -/
theorem flux_congr {W W' : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    (h : ∀ x' j, W j (rigidMotion c.Q c.x₀ (graphPoint c.k c.φ x')) =
      W' j (rigidMotion c.Q c.x₀ (graphPoint c.k c.φ x'))) : c.flux W = c.flux W' := by
  unfold flux graphFlux motionField
  simp only [h]

/-- **The divergence theorem in one chart**: for `W` of class `C¹` with compact support in `Z`,
and an open `Ω` with `Ω ∩ Z = A{x_k > φ(x')} ∩ Z`, `∫_Ω div W = flux W`. -/
theorem setIntegral_familyDiv {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    (hΩZ : Ω ∩ c.Z = c.region ∩ c.Z) {W : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    (hW : ∀ j, ContDiff ℝ 1 (W j)) (hc : ∀ j, HasCompactSupport (W j))
    (hWZ : ∀ j, tsupport (W j) ⊆ c.Z) :
    ∫ x in Ω, familyDiv W x = c.flux W := by
  have hdiv0 : ∀ x, x ∉ c.Z → familyDiv W x = 0 := fun x hx =>
    familyDiv_eq_zero_of_notMem fun j h => hx (hWZ j h)
  have h1 : ∫ x in Ω, familyDiv W x = ∫ x in Ω ∩ c.Z, familyDiv W x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet inter_subset_left
      fun x hx => hdiv0 x fun h => hx.2 ⟨hx.1, h⟩
  have h2 : ∫ x in c.region, familyDiv W x = ∫ x in c.region ∩ c.Z, familyDiv W x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero c.measurableSet_region inter_subset_left
      fun x hx => hdiv0 x fun h => hx.2 ⟨hx.1, h⟩
  have hWd : ∀ m, Differentiable ℝ (W m) := fun m => (hW m).differentiable one_ne_zero
  have hAc : ContDiff ℝ 1 (rigidMotion c.Q c.x₀) :=
    ((Matrix.UnitaryGroup.toLinearEquiv c.Q).toContinuousLinearEquiv.contDiff).add contDiff_const
  have hMW : ∀ j, ContDiff ℝ 1 (motionField c.Q c.x₀ W j) := fun j =>
    ContDiff.sum fun m _ => contDiff_const.smul ((hW m).comp hAc)
  have hMc : ∀ j, HasCompactSupport (motionField c.Q c.x₀ W j) := fun j => by
    refine HasCompactSupport.intro ((isCompact_iUnion fun m => hc m).image
      (rigidMotion c.Q c.x₀).symm.continuous) fun z hz => Finset.sum_eq_zero fun m _ => ?_
    have hm : rigidMotion c.Q c.x₀ z ∉ tsupport (W m) := fun h =>
      hz ⟨_, mem_iUnion.2 ⟨m, h⟩, (rigidMotion c.Q c.x₀).symm_apply_apply z⟩
    rw [image_eq_zero_of_notMem_tsupport hm, smul_zero]
  rw [h1, hΩZ, ← h2, region, (measurePreserving_rigidMotion c.Q c.x₀).setIntegral_image_emb
    (rigidMotion c.Q c.x₀).measurableEmbedding]
  simp_rw [← familyDiv_motionField c.Q c.x₀ hWd]
  exact setIntegral_epigraphSet_familyDiv c.k c.lipschitz hMW hMc

end LipschitzChart

/-- **A Lipschitz domain** of `ℝ^{n+1}`: an open set `Ω`, finitely many Lipschitz charts with
`Ω ∩ Zᵢ = Aᵢ{x_{kᵢ} > φᵢ(x')} ∩ Zᵢ`, and a partition of unity of class `C¹` on `Ω̄`: `ψ none`
with compact support in `Ω`, `ψ (some i)` with compact support in `Zᵢ`. -/
structure LipschitzDomain (n : ℕ) where
  /-- The domain. -/
  Ω : Set (Fin (n + 1) → ℝ)
  isOpen_Ω : IsOpen Ω
  /-- The number of boundary charts. -/
  N : ℕ
  /-- The boundary charts. -/
  chart : Fin N → LipschitzChart n
  inter_eq : ∀ i, Ω ∩ (chart i).Z = (chart i).region ∩ (chart i).Z
  /-- The partition of unity: `none` for the interior, `some i` for the chart `i`. -/
  ψ : Option (Fin N) → (Fin (n + 1) → ℝ) → ℝ
  contDiff_ψ : ∀ a, ContDiff ℝ 1 (ψ a)
  hasCompactSupport_ψ : ∀ a, HasCompactSupport (ψ a)
  tsupport_ψ_none : tsupport (ψ none) ⊆ Ω
  tsupport_ψ_some : ∀ i, tsupport (ψ (some i)) ⊆ (chart i).Z
  sum_ψ : ∀ x ∈ closure Ω, ∑ a, ψ a x = 1

namespace LipschitzDomain

variable (D : LipschitzDomain n)

/-- **The boundary flux** of a field `V`:
`∑ᵢ ∫_{ℝⁿ} ⟨Qᵢᵀ (ψᵢ V)(Aᵢ(x', φᵢ(x'))), (∇φᵢ, −1)⟩ dx'`. -/
def flux (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F) : F :=
  ∑ i, (D.chart i).flux fun j y => D.ψ (some i) y • V j y

/-- The closure of a Lipschitz domain is compact, covered by the supports of the partition. -/
theorem isCompact_closure : IsCompact (closure D.Ω) := by
  refine (isCompact_iUnion fun a => D.hasCompactSupport_ψ a).of_isClosed_subset isClosed_closure
    fun x hx => ?_
  by_contra h
  simp only [mem_iUnion, not_exists] at h
  have h1 := D.sum_ψ x hx
  rw [Finset.sum_eq_zero fun a _ => image_eq_zero_of_notMem_tsupport (h a)] at h1
  exact zero_ne_one h1

/-- A point of the graph of a chart lying in `Zᵢ` lies in `Ω̄`. -/
theorem mem_closure_of_mem_Z (i : Fin D.N) (x' : Fin n → ℝ)
    (hx : rigidMotion (D.chart i).Q (D.chart i).x₀ (graphPoint (D.chart i).k (D.chart i).φ x') ∈
      (D.chart i).Z) :
    rigidMotion (D.chart i).Q (D.chart i).x₀ (graphPoint (D.chart i).k (D.chart i).φ x') ∈
      closure D.Ω := by
  set c := D.chart i
  set γ : ℝ → Fin (n + 1) → ℝ := fun s =>
    rigidMotion c.Q c.x₀ (Fin.insertNth c.k (c.φ x' + s) x')
  have hγ : Continuous γ := (rigidMotion c.Q c.x₀).continuous.comp
    (Continuous.finInsertNth (A := fun _ => ℝ) c.k (continuous_const.add continuous_id)
      continuous_const)
  have hγ0 : γ 0 = rigidMotion c.Q c.x₀ (graphPoint c.k c.φ x') := by
    simp [γ, graphPoint]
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
  have h2 : γ s ∈ D.Ω ∩ c.Z := by rw [D.inter_eq i]; exact ⟨hreg, hsZ⟩
  exact h2.1

/-- **The divergence theorem on a Lipschitz domain**: `∫_Ω div V = flux V` for `V` of class `C¹`
on an open set containing `Ω̄`. -/
theorem setIntegral_familyDiv {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U) (hΩU : closure D.Ω ⊆ U)
    (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) : ∫ x in D.Ω, familyDiv V x = D.flux V := by
  obtain ⟨U', hU'o, hΩU', hU'U, -⟩ :=
    exists_open_between_and_isCompact_closure D.isCompact_closure hU hΩU
  obtain ⟨χ, hχ, -, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) hU'o
    isClosed_closure hΩU'
  have hχU : tsupport χ ⊆ U := by rw [tsupport, hχs]; exact hU'U
  set W : Fin (n + 1) → (Fin (n + 1) → ℝ) → F := fun j y => χ y • V j y
  have hW : ∀ j, ContDiff ℝ 1 (W j) := fun j =>
    contDiff_smul_of_tsupport_subset hU hχ hχU (hV j)
  set Wa : Option (Fin D.N) → Fin (n + 1) → (Fin (n + 1) → ℝ) → F :=
    fun a j y => D.ψ a y • W j y
  have hWa : ∀ a j, ContDiff ℝ 1 (Wa a j) := fun a j => (D.contDiff_ψ a).smul (hW j)
  have hWac : ∀ a j, HasCompactSupport (Wa a j) := fun a j =>
    (D.hasCompactSupport_ψ a).smul_right
  have hWaZ : ∀ a j, tsupport (Wa a j) ⊆ tsupport (D.ψ a) := fun a j =>
    tsupport_smul_subset_left _ _
  -- the divergence splits along the partition of unity
  have hsplit : ∀ x ∈ D.Ω, familyDiv V x = ∑ a, familyDiv (Wa a) x := by
    intro x hx
    have hev : ∀ j, V j =ᶠ[𝓝 x] fun y => ∑ a, Wa a j y := fun j => by
      filter_upwards [D.isOpen_Ω.mem_nhds hx] with y hy
      have hy' := subset_closure hy
      simp only [Wa, W, ← Finset.sum_smul, D.sum_ψ y hy', (hχ1 y).1 hy', one_smul]
    simp only [familyDiv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hev j).fderiv_eq, fderiv_fun_sum fun a _ =>
      ((hWa a j).differentiable one_ne_zero).differentiableAt]
    simp
  have hdivc : ∀ a, Continuous (familyDiv (Wa a)) := fun a =>
    continuous_finsetSum _ fun j _ =>
      ((hWa a j).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdivs : ∀ a, HasCompactSupport (familyDiv (Wa a)) := fun a =>
    HasCompactSupport.intro (D.hasCompactSupport_ψ a) fun x hx =>
      familyDiv_eq_zero_of_notMem fun j h => hx (hWaZ a j h)
  rw [setIntegral_congr_fun D.isOpen_Ω.measurableSet hsplit, integral_finsetSum _ fun a _ =>
    ((hdivc a).integrable_of_hasCompactSupport (hdivs a)).integrableOn, Fintype.sum_option]
  have hnone : ∫ x in D.Ω, familyDiv (Wa none) x = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      familyDiv_eq_zero_of_notMem fun j h => hx (D.tsupport_ψ_none (hWaZ none j h))]
    exact integral_familyDiv_eq_zero (hWa none) (hWac none)
  rw [hnone, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(D.chart i).setIntegral_familyDiv D.isOpen_Ω (D.inter_eq i) (hWa (some i)) (hWac (some i))
    fun j => (hWaZ _ j).trans (D.tsupport_ψ_some i)]
  refine (D.chart i).flux_congr fun x' j => ?_
  set y := rigidMotion (D.chart i).Q (D.chart i).x₀ (graphPoint (D.chart i).k (D.chart i).φ x')
  show D.ψ (some i) y • (χ y • V j y) = D.ψ (some i) y • V j y
  by_cases h0 : D.ψ (some i) y = 0
  · simp [h0]
  · have hy : y ∈ (D.chart i).Z := D.tsupport_ψ_some i (subset_tsupport _ h0)
    rw [(hχ1 _).1 (D.mem_closure_of_mem_Z i x' hy), one_smul]

/-- **The boundary flux does not depend on the charts or the partition of unity**: two Lipschitz
structures on the same open set give the same flux for fields of class `C¹` near `Ω̄`, both being
`∫_Ω div V`. -/
theorem flux_eq_flux (D' : LipschitzDomain n) (hΩ : D.Ω = D'.Ω)
    {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F} {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U)
    (hΩU : closure D.Ω ⊆ U) (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) : D.flux V = D'.flux V := by
  rw [← D.setIntegral_familyDiv hU hΩU hV, ← D'.setIntegral_familyDiv hU (hΩ ▸ hΩU) hV, hΩ]

open scoped Manifold in

/-- A `C¹` partition of unity on `Ω̄` subordinate to `Ω` and the sets `Zᵢ` of charts covering `∂Ω`,
with compact supports, for a bounded open `Ω`: mathlib's smooth partition of unity subordinate to
`Ω` and the `Zᵢ` cut down to a ball. -/
theorem exists_partition_lipschitz {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {N : ℕ} (Z : Fin N → Set (Fin (n + 1) → ℝ))
    (hZ : ∀ i, IsOpen (Z i)) (hcover : frontier Ω ⊆ ⋃ i, Z i) :
    ∃ ψ : Option (Fin N) → (Fin (n + 1) → ℝ) → ℝ, (∀ a, ContDiff ℝ 1 (ψ a)) ∧
      (∀ a, HasCompactSupport (ψ a)) ∧ tsupport (ψ none) ⊆ Ω ∧
      (∀ i, tsupport (ψ (some i)) ⊆ Z i) ∧ ∀ x ∈ closure Ω, ∑ a, ψ a x = 1 := by
  obtain ⟨R, hR⟩ := hb.closure.subset_ball 0
  set U : Option (Fin N) → Set (Fin (n + 1) → ℝ) := fun a =>
    Option.elim a Ω fun i => Z i ∩ Metric.ball 0 R
  have hUo : ∀ a, IsOpen (U a) := fun a => by
    cases a with
    | none => exact hΩ
    | some i => exact (hZ i).inter Metric.isOpen_ball
  have hcov : closure Ω ⊆ ⋃ a, U a := fun x hx => by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.2 ⟨none, hxΩ⟩
    · have hfr : x ∈ frontier Ω := by
        rw [frontier, hΩ.interior_eq]; exact ⟨hx, hxΩ⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover hfr)
      exact mem_iUnion.2 ⟨some i, hi, hR hx⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Fin (n + 1) → ℝ)
    isClosed_closure U hUo hcov
  have hbU : ∀ a, Bornology.IsBounded (U a) := fun a => by
    cases a with
    | none => exact hb
    | some i => exact Metric.isBounded_ball.subset inter_subset_right
  refine ⟨fun a => f a, fun a => ?_, fun a => ?_, hf none, fun i => (hf (some i)).trans
    inter_subset_left, fun x hx => ?_⟩
  · exact (contMDiff_iff_contDiff.1 (f a).contMDiff).of_le (by simp)
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hbU a).subset (hf a))
  · rw [← finsum_eq_sum_of_fintype]
    exact f.sum_eq_one hx

open scoped Manifold in
/-- **The Lipschitz domain of given charts**: a bounded open `Ω` and finitely many Lipschitz charts
with `Ω ∩ Zᵢ = Aᵢ{x_{kᵢ} > φᵢ(x')} ∩ Zᵢ` covering `∂Ω`, with the partition of unity of
`exists_partition_lipschitz`. -/
def ofCharts {Ω : Set (Fin (n + 1) → ℝ)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {N : ℕ}
    (chart : Fin N → LipschitzChart n)
    (hinter : ∀ i, Ω ∩ (chart i).Z = (chart i).region ∩ (chart i).Z)
    (hcover : frontier Ω ⊆ ⋃ i, (chart i).Z) : LipschitzDomain n :=
  let h := exists_partition_lipschitz hΩ hb (fun i => (chart i).Z) (fun i => (chart i).isOpen_Z)
    hcover
  { Ω := Ω
    isOpen_Ω := hΩ
    N := N
    chart := chart
    inter_eq := hinter
    ψ := h.choose
    contDiff_ψ := h.choose_spec.1
    hasCompactSupport_ψ := h.choose_spec.2.1
    tsupport_ψ_none := h.choose_spec.2.2.1
    tsupport_ψ_some := h.choose_spec.2.2.2.1
    sum_ψ := h.choose_spec.2.2.2.2 }

end LipschitzDomain

/-! ## Continuity of the flux in a parameter -/

/-- The entries of an orthogonal matrix are at most `1` in absolute value. -/
theorem abs_orthogonal_le_one (Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ) (i j : Fin (n + 1)) :
    |Q.1 i j| ≤ 1 := by
  have h : ∑ j', Q.1 i j' * Q.1 i j' = 1 := by simpa using sum_mul_orthogonal Q i i
  have hle : Q.1 i j * Q.1 i j ≤ ∑ j', Q.1 i j' * Q.1 i j' :=
    Finset.single_le_sum (f := fun j' => Q.1 i j' * Q.1 i j') (fun j' _ => mul_self_nonneg _)
      (Finset.mem_univ j)
  rw [h] at hle
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (Q.1 i j - 1), sq_nonneg (Q.1 i j + 1)]

namespace LipschitzChart

variable (c : LipschitzChart n)

/-- The set of `x'` whose graph point lies in `K` is bounded for compact `K`. -/
private theorem isCompact_graph_preimage {K : Set (Fin (n + 1) → ℝ)} (hK : IsCompact K) :
    IsCompact {x' | rigidMotion c.Q c.x₀ (graphPoint c.k c.φ x') ∈ K} := by
  have hc : Continuous fun x' => rigidMotion c.Q c.x₀ (graphPoint c.k c.φ x') :=
    (rigidMotion c.Q c.x₀).continuous.comp (continuous_graphPoint c.k c.lipschitz.continuous)
  refine ((hK.image (rigidMotion c.Q c.x₀).symm.continuous).image
    (continuous_pi fun l => continuous_apply (c.k.succAbove l))).of_isClosed_subset
    (hK.isClosed.preimage hc) fun x' hx' => ?_
  refine ⟨graphPoint c.k c.φ x', ⟨_, hx', (rigidMotion c.Q c.x₀).symm_apply_apply _⟩, ?_⟩
  funext l
  simp [graphPoint]

omit [CompleteSpace F] in
/-- **The chart flux is continuous in a parameter** when the fields are jointly continuous on
`ℝ × K`, `K` compact, and vanish at the graph points off `K`. -/
theorem continuous_flux {W : ℝ → Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    {K : Set (Fin (n + 1) → ℝ)} (hK : IsCompact K)
    (hW0 : ∀ ε j x', rigidMotion c.Q c.x₀ (graphPoint c.k c.φ x') ∉ K →
      W ε j (rigidMotion c.Q c.x₀ (graphPoint c.k c.φ x')) = 0)
    (hWc : ∀ j, ContinuousOn (fun p : ℝ × (Fin (n + 1) → ℝ) => W p.1 j p.2) (univ ×ˢ K)) :
    Continuous fun ε => c.flux (W ε) := by
  set γ : (Fin n → ℝ) → Fin (n + 1) → ℝ := fun x' => rigidMotion c.Q c.x₀ (graphPoint c.k c.φ x')
  have hγ : Continuous γ :=
    (rigidMotion c.Q c.x₀).continuous.comp (continuous_graphPoint c.k c.lipschitz.continuous)
  set S : Set (Fin n → ℝ) := {x' | γ x' ∈ K}
  have hSc : IsCompact S := c.isCompact_graph_preimage hK
  have hSm : MeasurableSet S := (hK.isClosed.preimage hγ).measurableSet
  -- the values at graph points
  have hval : ∀ ε j, (fun x' => W ε j (γ x')) = S.indicator fun x' => W ε j (γ x') := by
    intro ε j
    funext x'
    by_cases hx : x' ∈ S
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, hW0 ε j x' hx]
  have hvalc : ∀ ε j, ContinuousOn (fun x' => W ε j (γ x')) S := fun ε j =>
    (hWc j).comp (Continuous.prodMk continuous_const hγ).continuousOn fun x' hx => ⟨trivial, hx⟩
  have hmeas : ∀ ε j, AEStronglyMeasurable (fun x' => W ε j (γ x')) := fun ε j => by
    rw [hval ε j]
    exact (aestronglyMeasurable_indicator_iff hSm).2 ((hvalc ε j).aestronglyMeasurable hSm)
  have hmf : ∀ ε j, AEStronglyMeasurable (fun x' => motionField c.Q c.x₀ (W ε) j
      (graphPoint c.k c.φ x')) := fun ε j =>
    Finset.aestronglyMeasurable_fun_sum _ fun m _ => (hmeas ε m).const_smul _
  refine continuous_iff_continuousAt.2 fun ε₀ => ?_
  -- a bound on `[ε₀ − 1, ε₀ + 1] × K`
  have hbd : ∀ j, ∃ C, ∀ p ∈ Icc (ε₀ - 1) (ε₀ + 1) ×ˢ K, ‖W p.1 j p.2‖ ≤ C := fun j =>
    (isCompact_Icc.prod hK).exists_bound_of_continuousOn
      ((hWc j).mono fun p hp => ⟨trivial, hp.2⟩)
  choose C hC using hbd
  set B : ℝ := ∑ j, |C j|
  have hWB : ∀ ε ∈ Icc (ε₀ - 1) (ε₀ + 1), ∀ j x', ‖W ε j (γ x')‖ ≤ S.indicator (fun _ => B) x' := by
    intro ε hε j x'
    by_cases hx : x' ∈ S
    · rw [indicator_of_mem hx]
      exact (hC j (ε, γ x') ⟨hε, hx⟩).trans ((le_abs_self _).trans
        (Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)))
    · rw [indicator_of_notMem hx, hW0 ε j x' hx, norm_zero]
  have hMB : ∀ ε ∈ Icc (ε₀ - 1) (ε₀ + 1), ∀ j x',
      ‖motionField c.Q c.x₀ (W ε) j (graphPoint c.k c.φ x')‖ ≤
        (n + 1 : ℝ) * S.indicator (fun _ => B) x' := by
    intro ε hε j x'
    calc ‖motionField c.Q c.x₀ (W ε) j (graphPoint c.k c.φ x')‖
        ≤ ∑ m : Fin (n + 1), ‖c.Q.1 m j • W ε m (γ x')‖ := norm_sum_le _ _
      _ ≤ ∑ _m : Fin (n + 1), S.indicator (fun _ => B) x' := Finset.sum_le_sum fun m _ => by
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_of_le_one_left (norm_nonneg _) (abs_orthogonal_le_one c.Q m j)).trans
            (hWB ε hε m x')
      _ = (n + 1 : ℝ) * S.indicator (fun _ => B) x' := by simp
  refine continuousAt_of_dominated (bound := fun x' =>
      ((n : ℝ) * c.L + 1) * ((n + 1 : ℝ) * S.indicator (fun _ => B) x')) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun ε => ?_
    refine (Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
      ((measurable_graphPartial c.φ l).aestronglyMeasurable.smul (hmf ε _))).sub (hmf ε _)
  · filter_upwards [Icc_mem_nhds (by linarith : ε₀ - 1 < ε₀) (by linarith : ε₀ < ε₀ + 1)]
      with ε hε
    refine Eventually.of_forall fun x' => ?_
    have hI : 0 ≤ (n + 1 : ℝ) * S.indicator (fun _ => B) x' :=
      (norm_nonneg _).trans (hMB ε hε 0 x')
    calc ‖graphFlux c.k c.φ (motionField c.Q c.x₀ (W ε)) x'‖
        ≤ ∑ l, ‖graphPartial c.φ x' l • motionField c.Q c.x₀ (W ε) (c.k.succAbove l)
            (graphPoint c.k c.φ x')‖ + ‖motionField c.Q c.x₀ (W ε) c.k (graphPoint c.k c.φ x')‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_sum_le _ _)
      _ ≤ ∑ _l : Fin n, c.L * ((n + 1 : ℝ) * S.indicator (fun _ => B) x') +
            (n + 1 : ℝ) * S.indicator (fun _ => B) x' := by
          refine add_le_add (Finset.sum_le_sum fun l _ => ?_) (hMB ε hε _ x')
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_graphPartial_le c.lipschitz x' l) (hMB ε hε _ x') (norm_nonneg _)
            c.L.coe_nonneg
      _ = ((n : ℝ) * c.L + 1) * ((n + 1 : ℝ) * S.indicator (fun _ => B) x') := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  · refine Integrable.const_mul (Integrable.const_mul ?_ _) _
    exact (integrableOn_const (hSc.measure_lt_top.ne)).integrable_indicator hSm
  · refine Eventually.of_forall fun x' => ?_
    have hcont : ∀ j, ContinuousAt (fun ε => motionField c.Q c.x₀ (W ε) j
        (graphPoint c.k c.φ x')) ε₀ := fun j => by
      refine (continuous_finsetSum _ fun m _ => ?_).continuousAt
      refine Continuous.const_smul ?_ _
      by_cases hx : x' ∈ S
      · exact (hWc m).comp_continuous (Continuous.prodMk_left (γ x')) fun ε => ⟨trivial, hx⟩
      · simp only [hW0 _ m x' hx]
        exact continuous_const
    exact (tendsto_finsetSum _ fun l _ => (hcont _).const_smul _).sub (hcont _)

end LipschitzChart

namespace LipschitzDomain

variable (D : LipschitzDomain n)

/-- A graph point of a chart lying in `Zᵢ` is not in `Ω`. -/
theorem notMem_of_mem_Z (i : Fin D.N) (x' : Fin n → ℝ)
    (hx : rigidMotion (D.chart i).Q (D.chart i).x₀ (graphPoint (D.chart i).k (D.chart i).φ x') ∈
      (D.chart i).Z) :
    rigidMotion (D.chart i).Q (D.chart i).x₀ (graphPoint (D.chart i).k (D.chart i).φ x') ∉
      D.Ω := fun hΩ => by
  have h : rigidMotion (D.chart i).Q (D.chart i).x₀ (graphPoint (D.chart i).k (D.chart i).φ x') ∈
      (D.chart i).region ∩ (D.chart i).Z := by rw [← D.inter_eq i]; exact ⟨hΩ, hx⟩
  obtain ⟨z, hz, hzx⟩ := h.1
  rw [(rigidMotion _ _).injective hzx] at hz
  simp [epigraphSet, graphPoint] at hz

/-- A graph point of a chart in the support of its partition function lies in `∂Ω`. -/
theorem mem_frontier_of_ψ_ne_zero (i : Fin D.N) (x' : Fin n → ℝ)
    (h0 : D.ψ (some i)
      (rigidMotion (D.chart i).Q (D.chart i).x₀ (graphPoint (D.chart i).k (D.chart i).φ x')) ≠ 0) :
    rigidMotion (D.chart i).Q (D.chart i).x₀ (graphPoint (D.chart i).k (D.chart i).φ x') ∈
      tsupport (D.ψ (some i)) ∩ frontier D.Ω := by
  have hs := subset_tsupport _ h0
  have hZ := D.tsupport_ψ_some i hs
  refine ⟨hs, ?_⟩
  rw [frontier, D.isOpen_Ω.interior_eq]
  exact ⟨D.mem_closure_of_mem_Z i x' hZ, D.notMem_of_mem_Z i x' hZ⟩

end LipschitzDomain

end ClassicalAnalysis
