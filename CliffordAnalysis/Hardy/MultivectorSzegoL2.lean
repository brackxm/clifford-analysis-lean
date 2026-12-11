/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorHardyHalfSpace

/-!
# The Hilbert transform is self-adjoint; the Szegő projections of `H²(ℝᵐ)`

On `L² = L²(ℝᵐ; ℂ_{m+1})` (`Hardy/MultivectorHilbertL2.lean`, `Hardy/MultivectorHardyL2.lean`), the
properties of the Hilbert transform and the Szegő projections listed in [BDeSS09b, §2.5, p. 21]:

* `inner_hilbertL2`, `isSelfAdjoint_hilbertL2` — **`⟨H f, g⟩ = ⟨f, H g⟩`**: the symbol `iη` of `H`
  is pointwise self-adjoint; `adjoint_hilbertL2_mul` — **`H*H = HH* = I`**, `m ≥ 1`;
* `inner_conjGenZeroL2_hilbertL2` — `ē₀H` is self-adjoint too (`ē₀* = −ē₀`, `Hē₀ = −ē₀H`);
* `isClosed_euclideanHardyL2` — **`H²(ℝᵐ)` is closed**; `closure_boundaryValues_eq_euclideanHardyL2` —
  **`H²(ℝᵐ)` is the closure of the non-tangential boundary values of `H²(ℝ₊^{m+1})`**; `isCompl_euclideanHardyL2` —
  **`L² = H²(ℝᵐ) ⊕ H²(ℝᵐ)^⊥`**;
* `starProjection_euclideanHardyL2`, `starProjection_orthogonal_euclideanHardyL2` — **the Szegő
  projections are the Hardy projections**: the orthogonal projection onto `H²(ℝᵐ)` is
  `C⁺ = ½(1 + ē₀H)`, the one onto `H²(ℝᵐ)^⊥` is `½(1 − ē₀H)`, `m ≥ 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter Topology
open scoped ComplexInnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

local notation "L2" => Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

/-- **The symbol `(i/|ξ|) ξ̲` of `H` is self-adjoint.** -/
theorem adjoint_hilbertSymbol (ξ : EuclideanSpace ℝ (Fin m)) :
    ContinuousLinearMap.adjoint (hilbertSymbol m ξ) = hilbertSymbol m ξ := by
  rw [hilbertSymbol, LinearIsometryEquiv.map_smulₛₗ, ← ContinuousLinearMap.star_eq_adjoint]
  change (starRingEnd ℂ) (hilbertScalar ξ) •
      star (cliffordLift m (LinearMap.mulLeft ℝ (CliffordAlgebra.ι _ (spatialVec ξ)))) = _
  have h : LinearMap.mulLeft ℝ (-CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (spatialVec ξ)) =
      -lmulι m (spatialVec ξ) := LinearMap.ext fun a => neg_mul _ _
  rw [star_cliffordLift_mulLeft, cliffordConj_ι, h, map_neg, smul_neg, ← neg_smul]
  congr 1
  simp [hilbertScalar, Complex.conj_ofReal]

/-- **`⟨H f, g⟩ = ⟨f, H g⟩`**. -/
theorem inner_hilbertL2 (f g : L2) : ⟪hilbertL2 m f, g⟫ = ⟪f, hilbertL2 m g⟫ := by
  rw [hilbertL2_eq, hilbertL2_eq, inner_opFourierMultiplierL2 isL2Symbol_hilbertSymbol]
  simp_rw [adjoint_hilbertSymbol]

/-- **The Hilbert transform is self-adjoint**, `H* = H`. -/
theorem isSelfAdjoint_hilbertL2 : IsSelfAdjoint (hilbertL2 m) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g => inner_hilbertL2 f g

/-- **The Hilbert transform is unitary**: `H*H = HH* = I`, `m ≥ 1`. -/
theorem adjoint_hilbertL2_mul (hm : 0 < m) :
    ContinuousLinearMap.adjoint (hilbertL2 m) * hilbertL2 m = 1 ∧
      hilbertL2 m * ContinuousLinearMap.adjoint (hilbertL2 m) = 1 := by
  rw [← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_hilbertL2.star_eq]
  exact ⟨ContinuousLinearMap.ext fun g => hilbertL2_hilbertL2 hm g,
    ContinuousLinearMap.ext fun g => hilbertL2_hilbertL2 hm g⟩

/-- `⟨ē₀ f, g⟩ = −⟨f, ē₀ g⟩`. -/
theorem inner_conjGenZeroL2 (f g : L2) :
    ⟪cliffordL2 m (conjGenZeroOp m) f, g⟫ = -⟪f, cliffordL2 m (conjGenZeroOp m) g⟫ := by
  have hadj : ContinuousLinearMap.adjoint (cliffordLift m (conjGenZeroOp m)) =
      cliffordLift m (-conjGenZeroOp m) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, conjGenZeroOp_eq_mulLeft, star_cliffordLift_mulLeft]
    exact congrArg _ (LinearMap.ext fun a => by simp [conjGenZero, cliffordConj_ι])
  rw [cliffordL2_eq, cliffordL2_eq, inner_opFourierMultiplierL2 (IsL2Symbol.const _)]
  simp_rw [hadj]
  rw [← cliffordL2_eq, ← cliffordL2_eq, map_neg, neg_apply, inner_neg_right]

/-- **`ē₀H` is self-adjoint**: `⟨ē₀H f, g⟩ = ⟨f, ē₀H g⟩`. -/
theorem inner_conjGenZeroL2_hilbertL2 (f g : L2) :
    ⟪cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f), g⟫ =
      ⟪f, cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g)⟫ := by
  rw [inner_conjGenZeroL2, inner_hilbertL2, hilbertL2_conjGenZeroL2, inner_neg_right, neg_neg]

/-- **`H²(ℝᵐ)` is closed** in `L²`. -/
theorem isClosed_euclideanHardyL2 : IsClosed (euclideanHardyL2 m : Set L2) :=
  ContinuousLinearMap.isClosed_ker _

instance : CompleteSpace (euclideanHardyL2 m) := isClosed_euclideanHardyL2.completeSpace_coe

/-- **`L² = H²(ℝᵐ) ⊕ H²(ℝᵐ)^⊥`**. -/
theorem isCompl_euclideanHardyL2 : IsCompl (euclideanHardyL2 m) (euclideanHardyL2 m)ᗮ :=
  Submodule.isCompl_orthogonal _

/-- `f − C⁺[f] = ½(f − ē₀H f)`. -/
theorem sub_cauchyPlusL2 (f : L2) :
    f - cauchyPlusL2 m f = (2⁻¹ : ℂ) • (f - cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) := by
  rw [cauchyPlusL2_apply]
  module

/-- `½(f − ē₀H f) ⊥ H²(ℝᵐ)`. -/
theorem half_sub_mem_orthogonal_euclideanHardyL2 (f : L2) :
    (2⁻¹ : ℂ) • (f - cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) ∈ (euclideanHardyL2 m)ᗮ := by
  intro g hg
  rw [inner_smul_right, inner_sub_right, ← inner_conjGenZeroL2_hilbertL2, mem_euclideanHardyL2.1 hg,
    sub_self, mul_zero]

/-- **The Szegő projection onto `H²(ℝᵐ)` is `C⁺ = ½(1 + ē₀H)`**, `m ≥ 1`. -/
theorem starProjection_euclideanHardyL2 (hm : 0 < m) (f : L2) :
    (euclideanHardyL2 m).starProjection f = cauchyPlusL2 m f :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (cauchyPlusL2_mem_euclideanHardyL2 hm f)
    fun g hg => by
      rw [sub_cauchyPlusL2]; exact inner_eq_zero_symm.1 (half_sub_mem_orthogonal_euclideanHardyL2 f g hg)

/-- **The Szegő projection onto `H²(ℝᵐ)^⊥` is `½(1 − ē₀H)`**, `m ≥ 1`. -/
theorem starProjection_orthogonal_euclideanHardyL2 (hm : 0 < m) (f : L2) :
    (euclideanHardyL2 m)ᗮ.starProjection f =
      (2⁻¹ : ℂ) • (f - cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) := by
  rw [Submodule.starProjection_orthogonal_val, starProjection_euclideanHardyL2 hm, sub_cauchyPlusL2]

/-- The cone filters are proper: `(y̲, t) → (y̲, 0)` from inside the cone as `t → 0+`. -/
theorem coneHS_neBot (y : EuclideanSpace ℝ (Fin m)) {α : ℝ} (hα : 0 < α) : (coneHS y α).NeBot := by
  rw [coneHS, ← mem_closure_iff_nhdsWithin_neBot]
  have h : Tendsto (fun t : ℝ => (y, t)) (𝓝[>] 0) (𝓝 (y, 0)) :=
    (continuous_const.prodMk continuous_id).continuousWithinAt.tendsto
  refine mem_closure_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact ⟨ht, by simpa using mul_pos hα ht⟩

/-- **The non-tangential boundary values of `H²(ℝ₊^{m+1})` are `H²(ℝᵐ)`**, `m ≥ 1`. -/
theorem setOf_boundaryValues_eq_euclideanHardyL2 (hm : 0 < m) :
    {g : L2 | ∃ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F ∧
      ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α) (𝓝 ((g : EuclideanSpace ℝ (Fin m) → CliffordC m) y))} =
      (euclideanHardyL2 m : Set L2) := by
  ext g
  refine ⟨fun ⟨F, hF, hlim⟩ => ?_, fun hg => ⟨_, isHardyUpperHS_cauchyTransformL2 hm g, ?_⟩⟩
  · obtain ⟨g', hg', -, -, hlim'⟩ := hF.exists_boundary hm
    have : g = g' := Lp.ext (by
      filter_upwards [hlim, hlim'] with y h1 h2
      have := coneHS_neBot y one_pos
      exact tendsto_nhds_unique (h1 1 one_pos) (h2 1 one_pos))
    exact this ▸ hg'
  · filter_upwards [ae_tendsto_cauchyTransformL2 g] with y hy α hα
    simpa only [mem_euclideanHardyL2_iff_cauchyPlusL2.1 hg] using hy α hα

/-- **`H²(ℝᵐ)` is the closure of the non-tangential boundary values of `H²(ℝ₊^{m+1})`** (and the
set of these boundary values is already closed), `m ≥ 1`. -/
theorem closure_boundaryValues_eq_euclideanHardyL2 (hm : 0 < m) :
    closure {g : L2 | ∃ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F ∧
      ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α) (𝓝 ((g : EuclideanSpace ℝ (Fin m) → CliffordC m) y))} =
      (euclideanHardyL2 m : Set L2) := by
  rw [setOf_boundaryValues_eq_euclideanHardyL2 hm, isClosed_euclideanHardyL2.closure_eq]

/-! ## The lower half space: `𝒞⁻ = −½ + ½ē₀H` -/

/-- The cone `{(x̲, x₀) | x₀ < 0, |x̲ − y̲| < α|x₀|}` with vertex `(y̲, 0)`, as a filter. -/
def coneLowerHS (y : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    Filter (EuclideanSpace ℝ (Fin m) × ℝ) :=
  𝓝[{p | p.2 < 0 ∧ ‖p.1 - y‖ < α * -p.2}] (y, 0)

/-- The reflection `x₀ ↦ −x₀` maps the lower cones to the upper ones. -/
private theorem tendsto_reflect_coneLowerHS (y : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin m) × ℝ => (p.1, -p.2)) (coneLowerHS y α)
      (coneHS y α) := by
  rw [coneLowerHS, coneHS]
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hc : Continuous fun p : EuclideanSpace ℝ (Fin m) × ℝ => (p.1, -p.2) := by fun_prop
    simpa using (hc.tendsto (y, 0)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with p hp
    exact ⟨by linarith [hp.1], hp.2⟩

private theorem ι_mul_ι_anticomm_of_orthogonal {u v : Fin (m + 1) → ℝ} (h : ∑ i, u i * v i = 0) :
    CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) u *
        CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) v =
      -(CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) v *
        CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) u) := by
  set ι := CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
  have e : ι u * ι v + ι v * ι u = ι (u + v) * ι (u + v) - ι u * ι u - ι v * ι v := by
    rw [map_add]; noncomm_ring
  have hs : (-∑ i, (u + v) i ^ 2) - (-∑ i, u i ^ 2) - (-∑ i, v i ^ 2) = 0 := by
    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib]
    rw [show ∑ i, 2 * u i * v i = 2 * ∑ i, u i * v i by rw [Finset.mul_sum]; simp [mul_assoc], h]
    ring
  rw [CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar, CliffordAlgebra.ι_sq_scalar,
    euclideanQuadraticForm_eq_neg_sum, euclideanQuadraticForm_eq_neg_sum,
    euclideanQuadraticForm_eq_neg_sum, ← map_sub, ← map_sub, hs, map_zero] at e
  exact eq_neg_of_add_eq_zero_left e

/-- `C(−x₀, x̲) = ē₀ C(x₀, x̲) ē₀`. -/
private theorem cauchyKernelHS_neg_time (t : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    cauchyKernelHS m (-t) u =
      cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0)) *
        cauchyKernelHS m t u *
      cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0)) := by
  have hX := ι_mul_ι_anticomm_of_orthogonal (m := m) (u := spatialVec u)
    (v := standardBasisVector 0) (by simp [standardBasisVector, Pi.single_apply, spatialVec_zero])
  have he : CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0) *
      CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0) = -1 :=
    euclideanCliffordGenerator_sq (n := m + 1) 0
  simp only [cauchyKernelHS, neg_sq, cliffordConj_ι, smul_mul_assoc, mul_smul_comm]
  congr 1
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
  generalize CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (standardBasisVector 0) = e at he hX ⊢
  generalize CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (spatialVec u) = X at hX ⊢
  have h : -e * (t • (1 : EuclideanCliffordAlgebra (m + 1)) - -e * X) * -e =
      t • (e * e) + e * (e * (X * e)) := by
    simp only [neg_mul, mul_neg, mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc,
      sub_neg_eq_add, add_mul, mul_add]
    rw [smul_neg]
    abel
  have h2 : e * (e * -(e * X)) = e * X := by
    rw [mul_neg, mul_neg, ← mul_assoc, he, neg_one_mul, neg_neg]
  rw [h, he, hX, h2, neg_mul, sub_neg_eq_add]
  module

/-- **The lower half space**: `𝒞[f](x̲, −x₀) = ē₀ 𝒞[ē₀f](x̲, x₀)`. -/
theorem cauchyTransformL2_neg_time (f : L2) (q : EuclideanSpace ℝ (Fin m) × ℝ) :
    cauchyTransformL2 m f (q.1, -q.2) = cliffordLift m (conjGenZeroOp m)
      (cauchyTransformL2 m (cliffordL2 m (conjGenZeroOp m) f) q) := by
  set L := cliffordLift m (conjGenZeroOp m)
  have hLL : ∀ w, L (L w) = -w := fun w => by
    rw [cliffordLift_cliffordLift, show conjGenZeroOp m * conjGenZeroOp m = -1 from
      LinearMap.ext fun a => conjGenZeroOp_conjGenZeroOp a, map_neg, map_one]
    rfl
  set E0 : CliffordC m ≃L[ℂ] CliffordC m := ContinuousLinearEquiv.equivOfInverse L (-L)
    (fun w => by change -(L (L w)) = w; rw [hLL, neg_neg])
    (fun w => by change L (-(L w)) = w; rw [map_neg, hLL, neg_neg])
  rw [cauchyTransformL2, cauchyTransformL2]
  symm
  change E0 _ = _
  rw [← E0.integral_comp_comm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ptwL2 L f] with y hy
  rw [cliffordL2_apply, hy, cauchyKernelHS_neg_time]
  change L (cliffordLift m (Algebra.lmul ℝ _ (cauchyKernelHS m q.2 (q.1 - y))) (L (f y))) = _
  rw [map_mul, map_mul, map_mul, map_mul]
  rfl

/-- `ē₀C⁺[ē₀f] = C⁺[f] − f`. -/
private theorem conjGenZeroL2_cauchyPlusL2 (f : L2) :
    cliffordL2 m (conjGenZeroOp m) (cauchyPlusL2 m (cliffordL2 m (conjGenZeroOp m) f)) =
      cauchyPlusL2 m f - f := by
  rw [cauchyPlusL2_apply, cauchyPlusL2_apply]
  simp only [map_smul, map_add, map_neg, conjGenZeroL2_conjGenZeroL2, hilbertL2_conjGenZeroL2,
    neg_neg]
  module

/-- **The lower non-tangential limit** [BDKDeSDeSS07, §7]: `𝒞[f] → 𝒞⁻[f] = C⁺[f] − f
= −½f + ½ē₀H[f]` almost everywhere, inside every lower cone. -/
theorem ae_tendsto_cauchyTransformL2_lower (f : L2) :
    ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 m f) (coneLowerHS y α)
      (𝓝 (((cauchyPlusL2 m f - f : L2) : EuclideanSpace ℝ (Fin m) → CliffordC m) y)) := by
  rw [← conjGenZeroL2_cauchyPlusL2]
  filter_upwards [ae_tendsto_cauchyTransformL2 (cliffordL2 m (conjGenZeroOp m) f),
    coeFn_ptwL2 (cliffordLift m (conjGenZeroOp m))
      (cauchyPlusL2 m (cliffordL2 m (conjGenZeroOp m) f))] with y hy hc α hα
  rw [cliffordL2_apply, hc]
  refine (((cliffordLift m (conjGenZeroOp m)).continuous.tendsto _).comp
    ((hy α hα).comp (tendsto_reflect_coneLowerHS y α))).congr fun q => ?_
  have := cauchyTransformL2_neg_time f (q.1, -q.2)
  simp only [neg_neg] at this
  exact this.symm

end CliffordAnalysis
