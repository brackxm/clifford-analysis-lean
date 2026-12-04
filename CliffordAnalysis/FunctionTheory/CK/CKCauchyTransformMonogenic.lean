/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicRegularExtension
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicWeakRegularity
public import ClassicalAnalysis.DistributionTheory.MeasureConvolution

/-!
# The Cauchy transforms of a measure are `L¹_loc` functions, `(k)`-monogenic off its support

[DB79, §4, p. 28]: for an `A`-valued measure `μ = ∑_B μ_B e_B` with compact support,
`μ_B = μ_B⁺ − μ_B⁻` differences of finite measures carried by a compact set `K`, the left and right
Cauchy transforms
`E_k ∗ μ(x) = ∫ E_k(x − t) dμ(t) = ∑_B ∫ g_{k+1}(x − t) e_B dμ_B(t)` (`ckCauchyTransformCoords`)
and `μ ∗ E_k(x) = ∫ dμ(t) E_k(x − t) = ∑_B e_B ∫ g_{k+1}(x − t) dμ_B(t)`
(`ckCauchyTransformRightCoords`), read in coordinates:

* are locally integrable, and are the convolutions `E_k ∗ μ⁽ˡ⁾` and `μ⁽ʳ⁾ ∗ E_k` of Definition 2.2
  (`ckConvLeft_ckFundDist_ckOfMeasures`, `ckConvRight_ckOfMeasures_ckFundDist`): the coordinates
  `∑_{B,C} (g_B ∗ μ_C) e_B e_C`, each `g_B ∗ μ_C` the function `x ↦ ∫ g_B(x − t) dμ_C(t)`
  (`ClassicalAnalysis.distConv_ofFun_measure`), recombined for almost every `x`, where
  `t ↦ g_{k+1}(x − t)` is integrable for every `μ_C^±`;
* are left (right) `(k)`-monogenic in `∁[μ]`: they agree almost everywhere there with a `C^∞`
  function `v` with `D^{k+1}v = 0` (`vD^{k+1} = 0`) (`exists_ae_eq_ckCauchyTransform`,
  `exists_ae_eq_ckCauchyTransformRight`), for `n ≥ 1`; and off any compact set `K` carrying the
  `μ_B^±` they are themselves `C^∞` and `(k)`-monogenic (`ckCauchyTransform_monogenic_compl`,
  `ckCauchyTransformRight_monogenic_compl`).

## The argument

* `E_k ∗ μ` is a weak solution of `D^{k+1}u = 0` in an open `U` on which the `μ_B⁺` and `μ_B⁻`
  agree on smooth test functions: `∫ (ψD^{k+1}) (E_k ∗ μ) = (−1)^{k+1} ∫ ψ dμ` by Fubini
  (`integral_ckPointRightDirac_iterate_mul_ckCauchyTransform`), and `∫ ψ dμ_B⁺ = ∫ ψ dμ_B⁻` for `ψ`
  of class `C^{k+1}` with support in `U`
  (`ClassicalAnalysis.integral_eq_of_forall_contDiff_tsupport_subset`); `U = ∁[μ]` qualifies, by
  the localization of the support, and so does `∁K`.
* Weyl's lemma for `D^{k+1}` (`exists_contDiffOn_ae_eq_of_isCKWeakSolution_of_contDiffOn_infty`)
  gives a `C^∞` representative `v`, a weak and hence a strong solution
  (`eqOn_ckPointDirac_iterate_of_isCKWeakSolution`).
* Off `K` the transform is continuous (dominated convergence,
  `ClassicalAnalysis.continuousOn_integral_comp_sub_compl`), so it equals `v` there.
* The reversion carries `μ ∗ E_k` to the left transform of the measures `μ_B` with the signs of
  `ē_B = ±e_B`, and left `(k)`-monogenic functions to right ones.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanCliffordBasis
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

/-- **The left Cauchy transform** `E_k ∗ μ(x) = ∑_B ∫ g_{k+1}(x − t) e_B dμ_B(t)` of
`μ = ∑_B (μ_B⁺ − μ_B⁻) e_B` [DB79, §4, p. 28], in coordinates. -/
def ckCauchyTransformCoords (k : ℕ) (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
    (x : EuclideanPoint (n + 1)) : EuclideanCliffordCoordinates n :=
  ∑ s, ((∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n s) ∂μp s) -
    ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n s) ∂μm s)

/-- **The right Cauchy transform** `μ ∗ E_k(x) = ∑_B e_B ∫ g_{k+1}(x − t) dμ_B(t)` [DB79, §4, p. 28],
in coordinates. -/
def ckCauchyTransformRightCoords (k : ℕ)
    (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1))) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordCoordinates n :=
  ∑ s, ((∫ t, 𝔈 n (euclideanCliffordMonomial n s * ckPolyFundamentalSolution n k (x - t)) ∂μp s) -
    ∫ t, 𝔈 n (euclideanCliffordMonomial n s * ckPolyFundamentalSolution n k (x - t)) ∂μm s)

/-- A coordinate vector in the basis `𝔈(e_C)`. -/
theorem coords_eq_sum_basis (a : EuclideanCliffordCoordinates n) :
    a = ∑ C, a C • 𝔈 n (𝔢 n C) := by
  ext D
  simp [Finset.sum_apply, euclideanCliffordCoordinateEquiv_basis_apply]

/-- `∫ v(t) c = ∑_B (∫ v_B) e_B c` for `v` integrable. -/
theorem integral_coords_mul_right_eq_sum {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {v : X → EuclideanCliffordAlgebra n} (hv : Integrable (fun t => 𝔈 n (v t)) ρ)
    (c : EuclideanCliffordAlgebra n) :
    ∫ t, 𝔈 n (v t * c) ∂ρ = ∑ B, (∫ t, 𝔈 n (v t) B ∂ρ) • 𝔈 n (𝔢 n B * c) := by
  have h : (fun t => 𝔈 n (v t * c)) = fun t => cliffordCoordMulRight c (𝔈 n (v t)) :=
    funext fun t => (cliffordCoordMulRight_apply c _).symm
  rw [h, ContinuousLinearMap.integral_comp_comm _ hv]
  conv_lhs => rw [coords_eq_sum_basis (∫ t, 𝔈 n (v t) ∂ρ)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_smul, cliffordCoordMulRight_apply, eval_integral (Integrable.eval hv)]

/-- `∫ c v(t) = ∑_B (∫ v_B) c e_B` for `v` integrable. -/
theorem integral_coords_mul_left_eq_sum {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {v : X → EuclideanCliffordAlgebra n} (hv : Integrable (fun t => 𝔈 n (v t)) ρ)
    (c : EuclideanCliffordAlgebra n) :
    ∫ t, 𝔈 n (c * v t) ∂ρ = ∑ B, (∫ t, 𝔈 n (v t) B ∂ρ) • 𝔈 n (c * 𝔢 n B) := by
  have h : (fun t => 𝔈 n (c * v t)) = fun t => cliffordCoordMulLeft c (𝔈 n (v t)) :=
    funext fun t => (cliffordCoordMulLeft_apply c _).symm
  rw [h, ContinuousLinearMap.integral_comp_comm _ hv]
  conv_lhs => rw [coords_eq_sum_basis (∫ t, 𝔈 n (v t) ∂ρ)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [map_smul, cliffordCoordMulLeft_apply, eval_integral (Integrable.eval hv)]

section Measures

variable (μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)))
  [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]
  {K : Set (EuclideanPoint (n + 1))}

/-- **`f ∗ μ` as distributions**, `f` real and locally integrable:
`x ↦ ∑_C (∫ f(x − t) dμ_C(t)) e_C`. -/
theorem distConv_ofFun_ckOfMeasures {f : EuclideanPoint (n + 1) → ℝ} (hf : LocallyIntegrable f)
    (hfm : StronglyMeasurable f) (hK : IsCompact K) (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    distConv (Distribution.ofFun (euclideanOpens (n + 1)) f volume ⊤)
        (ckOfMeasures (euclideanOpens (n + 1)) μp μm) =
      Distribution.ofFun (euclideanOpens (n + 1)) (fun x => ∑ C,
        (∫ t, f (x - t) ∂μp C - ∫ t, f (x - t) ∂μm C) • 𝔈 n (𝔢 n C)) volume ⊤ := by
  have hcp := fun C => isCompact_dsupport_ofFun_measure (ρ := μp C) hK (hKs C).1
  have hcm := fun C => isCompact_dsupport_ofFun_measure (ρ := μm C) hK (hKs C).2
  have hlp := fun C => locallyIntegrable_integral_comp_sub volume hf hfm hK (hKs C).1
  have hlm := fun C => locallyIntegrable_integral_comp_sub volume hf hfm hK (hKs C).2
  have hl : ∀ C, LocallyIntegrable (fun x =>
      (∫ t, f (x - t) ∂μp C - ∫ t, f (x - t) ∂μm C) • 𝔈 n (𝔢 n C)) := fun C => by
    simpa using locallyIntegrable_clm_comp (ContinuousLinearMap.toSpanSingleton ℝ (𝔈 n (𝔢 n C)))
      ((hlp C).sub (hlm C))
  rw [ckOfMeasures, distConv_finsetSum_right' _ _ (Or.inr fun C => isCompact_dsupport_of_subset
      (isCompact_dsupport_sub (hcp C) (hcm C)) (dsupport_mapCLM_subset _ _)),
    ofFun_finsetSum _ _ hl]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [distConv_mapCLM _ _ (isCompact_dsupport_sub (hcp C) (hcm C)),
    distConv_sub_right _ (hcp C) (hcm C), distConv_ofFun_measure volume hf hfm hK (hKs C).1,
    distConv_ofFun_measure volume hf hfm hK (hKs C).2, sub_eq_add_neg,
    ← Distribution.ofFun_neg, ← Distribution.ofFun_add ((hlp C).locallyIntegrableOn _)
      ((hlm C).neg.locallyIntegrableOn _),
    mapCLM_ofFun_euclidean _ ((hlp C).add (hlm C).neg)]
  congr 1

/-- The coordinates of `g_{k+1}` and their translates. -/
theorem ae_integrable_coords_ckPolyFundamentalSolution (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ∀ᵐ x, ∀ s, Integrable (fun t => 𝔈 n (ckPolyFundamentalSolution n k (x - t))) (μp s) ∧
      Integrable (fun t => 𝔈 n (ckPolyFundamentalSolution n k (x - t))) (μm s) := by
  have hgm := (measurable_ckPolyFundamentalSolution (n := n) k).stronglyMeasurable
  refine ae_all_iff.2 fun s => ?_
  filter_upwards [ae_integrable_comp_sub volume (locallyIntegrable_ckPolyFundamentalSolution k) hgm
      hK (hKs s).1,
    ae_integrable_comp_sub volume (locallyIntegrable_ckPolyFundamentalSolution k) hgm
      hK (hKs s).2] with x h1 h2
  exact ⟨h1, h2⟩

theorem locallyIntegrable_integral_coords_ckPolyFundamentalSolution (k : ℕ)
    {ρ : Measure (EuclideanPoint (n + 1))} [IsFiniteMeasure ρ] (hK : IsCompact K) (hρ : ρ Kᶜ = 0)
    (L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) :
    LocallyIntegrable fun x => ∫ t, L (𝔈 n (ckPolyFundamentalSolution n k (x - t))) ∂ρ :=
  locallyIntegrable_integral_comp_sub volume
    (locallyIntegrable_clm_comp L (locallyIntegrable_ckPolyFundamentalSolution k))
    (L.continuous.measurable.comp (measurable_ckPolyFundamentalSolution k)).stronglyMeasurable
    hK hρ

/-- **[DB79, §4, p. 28]**: the left Cauchy transform `E_k ∗ μ` is locally integrable, and it is the
convolution `E_k ∗ μ⁽ˡ⁾` of Definition 2.2. -/
theorem ckConvLeft_ckFundDist_ckOfMeasures (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    LocallyIntegrable (ckCauchyTransformCoords k μp μm) ∧
      ckConvLeft (ckFundDist n k) (ckOfMeasures (euclideanOpens (n + 1)) μp μm) =
        ckOfFun (fun x => (𝔈 n).symm (ckCauchyTransformCoords k μp μm x)) := by
  simp only [ckFundDist]
  set g := ckPolyFundamentalSolution n k
  have hgl : LocallyIntegrable (fun x => 𝔈 n (g x)) := locallyIntegrable_ckPolyFundamentalSolution k
  have hgm : Measurable (fun x => 𝔈 n (g x)) := measurable_ckPolyFundamentalSolution k
  have hgB : ∀ B, LocallyIntegrable (fun x => 𝔈 n (g x) B) := fun B =>
    locallyIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Finset (Fin n) => ℝ) B) hgl
  have hgBm : ∀ B, StronglyMeasurable (fun x => 𝔈 n (g x) B) := fun B =>
    ((measurable_pi_apply B).comp hgm).stronglyMeasurable
  have hT := isCompact_dsupport_ckOfMeasures μp μm hK hKs
  -- local integrability
  have hR : ∀ (s : Finset (Fin n)) (z : EuclideanPoint (n + 1)),
      𝔈 n (g z * euclideanCliffordMonomial n s) =
        cliffordCoordMulRight (euclideanCliffordMonomial n s) (𝔈 n (g z)) :=
    fun s z => (cliffordCoordMulRight_apply _ _).symm
  have hloc : LocallyIntegrable (ckCauchyTransformCoords k μp μm) := by
    have h := locallyIntegrable_finsetSum (μ := volume) Finset.univ fun s _ =>
      (locallyIntegrable_integral_coords_ckPolyFundamentalSolution k (ρ := μp s) hK (hKs s).1
        (cliffordCoordMulRight (euclideanCliffordMonomial n s))).sub
      (locallyIntegrable_integral_coords_ckPolyFundamentalSolution k (ρ := μm s) hK (hKs s).2
        (cliffordCoordMulRight (euclideanCliffordMonomial n s)))
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [ckCauchyTransformCoords, Pi.sub_apply, hR, g]
  refine ⟨hloc, ?_⟩
  -- the terms `e_B (g_B ∗ μ)`
  have hlB : ∀ B, LocallyIntegrable (fun x => ∑ C,
      (∫ t, 𝔈 n (g (x - t)) B ∂μp C - ∫ t, 𝔈 n (g (x - t)) B ∂μm C) • 𝔈 n (𝔢 n C)) := fun B =>
    locallyIntegrable_finsetSum _ fun C _ => by
      simpa using locallyIntegrable_clm_comp
        (ContinuousLinearMap.toSpanSingleton ℝ (𝔈 n (𝔢 n C)))
        ((locallyIntegrable_integral_comp_sub volume (hgB B) (hgBm B) hK (hKs C).1).sub
          (locallyIntegrable_integral_comp_sub volume (hgB B) (hgBm B) hK (hKs C).2))
  rw [ckConvLeft_eq_sum_mapCLM' (Or.inr hT)]
  simp_rw [ckDistCoord_ckOfFun hgl, distConv_ofFun_ckOfMeasures μp μm (hgB _) (hgBm _) hK hKs]
  simp_rw [mapCLM_ofFun_euclidean _ (hlB _)]
  rw [← ofFun_finsetSum _ _ fun B => locallyIntegrable_clm_comp _ (hlB B), ckOfFun]
  refine Distribution.ofFun_congr_ae ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_integrable_coords_ckPolyFundamentalSolution μp μm k hK hKs] with x hx
  simp only [LinearEquiv.apply_symm_apply, ckCauchyTransformCoords]
  simp_rw [integral_coords_mul_right_eq_sum (hx _).1, integral_coords_mul_right_eq_sum (hx _).2,
    ← euclideanCliffordBasis_eq_monomial, map_sum, map_smul, cliffordCoordMulLeft_apply,
    ← Finset.sum_sub_distrib, ← sub_smul]
  exact Finset.sum_comm

/-- **[DB79, §4, p. 28]**: the right Cauchy transform `μ ∗ E_k` is locally integrable, and it is
the convolution `μ⁽ʳ⁾ ∗ E_k` of Definition 2.2. -/
theorem ckConvRight_ckOfMeasures_ckFundDist (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    LocallyIntegrable (ckCauchyTransformRightCoords k μp μm) ∧
      ckConvRight (ckOfMeasures (euclideanOpens (n + 1)) μp μm) (ckFundDist n k) =
        ckOfFun (fun x => (𝔈 n).symm (ckCauchyTransformRightCoords k μp μm x)) := by
  simp only [ckFundDist]
  set g := ckPolyFundamentalSolution n k
  have hgl : LocallyIntegrable (fun x => 𝔈 n (g x)) := locallyIntegrable_ckPolyFundamentalSolution k
  have hgm : Measurable (fun x => 𝔈 n (g x)) := measurable_ckPolyFundamentalSolution k
  have hgB : ∀ B, LocallyIntegrable (fun x => 𝔈 n (g x) B) := fun B =>
    locallyIntegrable_clm_comp (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Finset (Fin n) => ℝ) B) hgl
  have hgBm : ∀ B, StronglyMeasurable (fun x => 𝔈 n (g x) B) := fun B =>
    ((measurable_pi_apply B).comp hgm).stronglyMeasurable
  have hT := isCompact_dsupport_ckOfMeasures μp μm hK hKs
  have hL : ∀ (s : Finset (Fin n)) (z : EuclideanPoint (n + 1)),
      𝔈 n (euclideanCliffordMonomial n s * g z) =
        cliffordCoordMulLeft (euclideanCliffordMonomial n s) (𝔈 n (g z)) :=
    fun s z => (cliffordCoordMulLeft_apply _ _).symm
  have hloc : LocallyIntegrable (ckCauchyTransformRightCoords k μp μm) := by
    have h := locallyIntegrable_finsetSum (μ := volume) Finset.univ fun s _ =>
      (locallyIntegrable_integral_coords_ckPolyFundamentalSolution k (ρ := μp s) hK (hKs s).1
        (cliffordCoordMulLeft (euclideanCliffordMonomial n s))).sub
      (locallyIntegrable_integral_coords_ckPolyFundamentalSolution k (ρ := μm s) hK (hKs s).2
        (cliffordCoordMulLeft (euclideanCliffordMonomial n s)))
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [ckCauchyTransformRightCoords, Pi.sub_apply, hL, g]
  refine ⟨hloc, ?_⟩
  have hlC : ∀ C, LocallyIntegrable (fun x => ∑ B,
      (∫ t, 𝔈 n (g (x - t)) C ∂μp B - ∫ t, 𝔈 n (g (x - t)) C ∂μm B) • 𝔈 n (𝔢 n B)) := fun C =>
    locallyIntegrable_finsetSum _ fun B _ => by
      simpa using locallyIntegrable_clm_comp
        (ContinuousLinearMap.toSpanSingleton ℝ (𝔈 n (𝔢 n B)))
        ((locallyIntegrable_integral_comp_sub volume (hgB C) (hgBm C) hK (hKs B).1).sub
          (locallyIntegrable_integral_comp_sub volume (hgB C) (hgBm C) hK (hKs B).2))
  simp only [ckConvRight]
  simp_rw [distConv_mapCLM _ _ hT, ckDistCoord_ckOfFun hgl,
    distConv_ofFun_ckOfMeasures μp μm (hgB _) (hgBm _) hK hKs]
  simp_rw [mapCLM_ofFun_euclidean _ (hlC _)]
  rw [← ofFun_finsetSum _ _ fun C => locallyIntegrable_clm_comp _ (hlC C), ckOfFun]
  refine Distribution.ofFun_congr_ae ?_
  refine ae_restrict_of_ae ?_
  filter_upwards [ae_integrable_coords_ckPolyFundamentalSolution μp μm k hK hKs] with x hx
  simp only [LinearEquiv.apply_symm_apply, ckCauchyTransformRightCoords]
  simp_rw [integral_coords_mul_left_eq_sum (hx _).1, integral_coords_mul_left_eq_sum (hx _).2,
    ← euclideanCliffordBasis_eq_monomial, map_sum, map_smul, cliffordCoordMulRight_apply,
    ← Finset.sum_sub_distrib, ← sub_smul]
  exact Finset.sum_comm

/-- `E_k ∗ μ` is a weak solution of `D^{k+1}u = 0` in an open `U` on which the parts `μ_B⁺`,
`μ_B⁻` agree on the smooth test functions. -/
theorem isCKWeakSolution_ckCauchyTransform (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hvan : ∀ s, ∀ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x, φ x ∂μp s = ∫ x, φ x ∂μm s) :
    IsCKWeakSolution k U (fun x => (𝔈 n).symm (ckCauchyTransformCoords k μp μm x)) 0 := by
  intro ψ hψ hψc hψU
  set e := euclideanCliffordMonomial n
  have hp := fun s => integral_ckPointRightDirac_iterate_mul_ckCauchyTransform k (ρ := μp s) hK
    (hKs s).1 hψ hψc (e s)
  have hm := fun s => integral_ckPointRightDirac_iterate_mul_ckCauchyTransform k (ρ := μm s) hK
    (hKs s).2 hψ hψc (e s)
  simp only [Pi.zero_apply, mul_zero, map_zero, integral_zero, smul_zero]
  have hlin : ∀ x, 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
      (𝔈 n).symm (ckCauchyTransformCoords k μp μm x)) =
      ∑ s, (𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
        (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * e s) ∂μp s)) -
      𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
        (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * e s) ∂μm s))) := by
    intro x
    simp only [ckCauchyTransformCoords, map_sum, map_sub, Finset.mul_sum, mul_sub, e]
  simp_rw [hlin]
  rw [integral_finsetSum (f := fun s x => 𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
        (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * e s) ∂μp s)) -
      𝔈 n ((ckPointRightDirac^[k + 1] ψ) x *
        (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * e s) ∂μm s)))
    Finset.univ fun s _ => (hp s).1.sub (hm s).1]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [integral_sub (hp s).1 (hm s).1, (hp s).2, (hm s).2, ← smul_sub]
  have hc : HasCompactSupport (fun t => 𝔈 n (ψ t * e s)) :=
    hψc.comp_left (g := fun a => 𝔈 n (a * e s)) (by simp)
  have hsub : tsupport (fun t => 𝔈 n (ψ t * e s)) ⊆ U :=
    (tsupport_comp_subset (g := fun a => 𝔈 n (a * e s)) (by simp) ψ).trans hψU
  rw [integral_eq_of_forall_contDiff_tsupport_subset hU (hvan s) hc hsub, sub_self, smul_zero]

/-- **`E_k ∗ μ` is `(k)`-monogenic in `U`**, for `n ≥ 1` and `U` open with `μ_B⁺ = μ_B⁻` on the smooth
test functions in `U`: it agrees a.e. in `U` with a `C^∞` function `v` with `D^{k+1}v = 0`. -/
theorem exists_ae_eq_ckCauchyTransform_of_vanishing (hn : 1 ≤ n) (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hvan : ∀ s, ∀ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x, φ x ∂μp s = ∫ x, φ x ∂μm s) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (v x)) U ∧ EqOn (ckPointDirac^[k + 1] v) 0 U ∧
      ckCauchyTransformCoords k μp μm =ᵐ[volume.restrict U] fun x => 𝔈 n (v x) := by
  set u := fun x => (𝔈 n).symm (ckCauchyTransformCoords k μp μm x)
  have hloc : LocallyIntegrableOn (fun x => 𝔈 n (u x)) U := by
    simpa [u] using (ckConvLeft_ckFundDist_ckOfMeasures μp μm k hK hKs).1.locallyIntegrableOn U
  have hw := isCKWeakSolution_ckCauchyTransform μp μm k hK hKs hU hvan
  obtain ⟨v, hv, hae⟩ := exists_contDiffOn_ae_eq_of_isCKWeakSolution_of_contDiffOn_infty hn k hU
    hloc (by simp only [Pi.zero_apply, map_zero]; exact contDiffOn_const) hw
  have hwv : IsCKWeakSolution k U v 0 := by
    intro ψ hψ hψc hψU
    rw [← hw ψ hψ hψc hψU]
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 hae] with x hx
    by_cases hxU : x ∈ U
    · rw [← hx hxU]
    · have h0 : (ckPointRightDirac^[k + 1] ψ) x = 0 :=
        ckPointRightDirac_iterate_eq_zero_of_notMem_tsupport (k + 1) fun h => hxU (hψU h)
      simp [h0]
  have hD := eqOn_ckPointDirac_iterate_of_isCKWeakSolution k hU
    (hv.of_le (by exact_mod_cast le_top))
    (by simp only [Pi.zero_apply, map_zero]; exact continuousOn_const) hwv
  refine ⟨v, hv, hD, ?_⟩
  filter_upwards [hae] with x hx
  rw [← hx]
  simp [u]

/-- The parts `μ_B⁺`, `μ_B⁻` agree on the smooth functions with compact support in `∁[μ]`. -/
theorem integral_eq_of_tsupport_subset_compl_dsupport_ckOfMeasures (s : Finset (Fin n))
    (φ : EuclideanPoint (n + 1) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ) :
    ∫ x, φ x ∂μp s = ∫ x, φ x ∂μm s := by
  have h := isVanishingOn_compl_dsupport_ck (ckOfMeasures (euclideanOpens (n + 1)) μp μm)
    (⟨φ, hφ, hφc, by simp⟩ : 𝓓(euclideanOpens (n + 1), ℝ)) hφU
  have hs := congrFun h s
  rw [ckOfMeasures_apply_coord] at hs
  exact sub_eq_zero.1 hs

omit [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] in
/-- The parts `μ_B^±` agree, as `0`, on the functions with support off a set `K` carrying them. -/
theorem integral_eq_of_tsupport_subset_compl (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0)
    (s : Finset (Fin n)) (φ : EuclideanPoint (n + 1) → ℝ) (hφU : tsupport φ ⊆ Kᶜ) :
    ∫ x, φ x ∂μp s = ∫ x, φ x ∂μm s := by
  have hz : ∀ ρ : Measure (EuclideanPoint (n + 1)), ρ Kᶜ = 0 → ∫ x, φ x ∂ρ = 0 := by
    intro ρ hρ
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(measure_eq_zero_iff_ae_notMem.1 hρ)] with x hx
    have hxK : x ∈ K := by simpa using hx
    exact image_eq_zero_of_notMem_tsupport fun h => hφU h hxK
  rw [hz _ (hKs s).1, hz _ (hKs s).2]

/-- **[DB79, §4, p. 28]**: `E_k ∗ μ` is left `(k)`-monogenic in `∁[μ]`, for `n ≥ 1`: it agrees a.e.
in `∁[μ]` with a `C^∞` function `v` with `D^{k+1}v = 0` there. -/
theorem exists_ae_eq_ckCauchyTransform (hn : 1 ≤ n) (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (v x))
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ ∧
      EqOn (ckPointDirac^[k + 1] v) 0
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ ∧
      ckCauchyTransformCoords k μp μm =ᵐ[volume.restrict
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ]
        fun x => 𝔈 n (v x) :=
  exists_ae_eq_ckCauchyTransform_of_vanishing μp μm hn k hK hKs
    Distribution.isClosed_dsupport.isOpen_compl
    (integral_eq_of_tsupport_subset_compl_dsupport_ckOfMeasures μp μm)

/-- The Cauchy transform is continuous off a compact set carrying the measures. -/
theorem continuousOn_integral_coords_ckPolyFundamentalSolution (k : ℕ)
    {ρ : Measure (EuclideanPoint (n + 1))} [IsFiniteMeasure ρ] (hK : IsCompact K) (hρ : ρ Kᶜ = 0)
    (L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n) :
    ContinuousOn (fun x => ∫ t, L (𝔈 n (ckPolyFundamentalSolution n k (x - t))) ∂ρ) Kᶜ :=
  continuousOn_integral_comp_sub_compl (f := fun z => L (𝔈 n (ckPolyFundamentalSolution n k z)))
    (L.continuous.comp_continuousOn
      ((contDiffOn_ckPolyFundamentalSolution k).continuousOn.mono fun _ hz => hz)) hK hρ

theorem continuousOn_ckCauchyTransformCoords (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ContinuousOn (ckCauchyTransformCoords k μp μm) Kᶜ := by
  have h := continuousOn_finsetSum (Finset.univ : Finset (Finset (Fin n))) fun s _ =>
    (continuousOn_integral_coords_ckPolyFundamentalSolution k (ρ := μp s) hK (hKs s).1
      (cliffordCoordMulRight (euclideanCliffordMonomial n s))).sub
    (continuousOn_integral_coords_ckPolyFundamentalSolution k (ρ := μm s) hK (hKs s).2
      (cliffordCoordMulRight (euclideanCliffordMonomial n s)))
  refine h.congr fun x _ => ?_
  simp only [ckCauchyTransformCoords, Pi.sub_apply, cliffordCoordMulRight_apply]

theorem continuousOn_ckCauchyTransformRightCoords (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ContinuousOn (ckCauchyTransformRightCoords k μp μm) Kᶜ := by
  have h := continuousOn_finsetSum (Finset.univ : Finset (Finset (Fin n))) fun s _ =>
    (continuousOn_integral_coords_ckPolyFundamentalSolution k (ρ := μp s) hK (hKs s).1
      (cliffordCoordMulLeft (euclideanCliffordMonomial n s))).sub
    (continuousOn_integral_coords_ckPolyFundamentalSolution k (ρ := μm s) hK (hKs s).2
      (cliffordCoordMulLeft (euclideanCliffordMonomial n s)))
  refine h.congr fun x _ => ?_
  simp only [ckCauchyTransformRightCoords, Pi.sub_apply, cliffordCoordMulLeft_apply]

/-- **[DB79, §4, p. 28]**: off a compact set `K` carrying the measures, `E_k ∗ μ` is itself `C^∞`
and left `(k)`-monogenic, for `n ≥ 1`. -/
theorem ckCauchyTransform_monogenic_compl (hn : 1 ≤ n) (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ContDiffOn ℝ ∞ (ckCauchyTransformCoords k μp μm) Kᶜ ∧
      EqOn (ckPointDirac^[k + 1] fun x => (𝔈 n).symm (ckCauchyTransformCoords k μp μm x)) 0 Kᶜ := by
  have hU : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨v, hv, hD, hae⟩ := exists_ae_eq_ckCauchyTransform_of_vanishing μp μm hn k hK hKs hU
    fun s φ _ _ hφU => integral_eq_of_tsupport_subset_compl μp μm hKs s φ hφU
  have heq : EqOn (ckCauchyTransformCoords k μp μm) (fun x => 𝔈 n (v x)) Kᶜ :=
    Measure.eqOn_open_of_ae_eq hae hU (continuousOn_ckCauchyTransformCoords μp μm k hK hKs)
      hv.continuousOn
  refine ⟨hv.congr heq, fun x hx => ?_⟩
  have hev : (fun x => (𝔈 n).symm (ckCauchyTransformCoords k μp μm x)) =ᶠ[𝓝 x] v := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [heq hy]
    simp
  rw [(ckPointDirac_iterate_eventuallyEq (k + 1) hev).eq_of_nhds]
  exact hD hx

omit [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)] in
/-- The reversion of the right Cauchy transform is the left Cauchy transform of the measures
`σ_B μ_B`, `σ_B = ±1` the sign of `ē_B = σ_B e_B`. -/
theorem reverseCoordEquiv_ckCauchyTransformRightCoords (k : ℕ) (x : EuclideanPoint (n + 1)) :
    reverseCoordEquiv n (ckCauchyTransformRightCoords k μp μm x) =
      ckCauchyTransformCoords k
        (fun s => if (-1 : ℝ) ^ (s.card * (s.card - 1) / 2) = 1 then μp s else μm s)
        (fun s => if (-1 : ℝ) ^ (s.card * (s.card - 1) / 2) = 1 then μm s else μp s) x := by
  set σ : Finset (Fin n) → ℝ := fun s => (-1 : ℝ) ^ (s.card * (s.card - 1) / 2)
  have hσ : ∀ s, σ s = 1 ∨ σ s = -1 := fun s => neg_one_pow_eq_or ℝ _
  have hone : ∀ (ρ : Measure (EuclideanPoint (n + 1))) (s : Finset (Fin n)),
      reverseCoordEquiv n (∫ t, 𝔈 n (euclideanCliffordMonomial n s *
        ckPolyFundamentalSolution n k (x - t)) ∂ρ) =
      σ s • ∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * euclideanCliffordMonomial n s) ∂ρ :=
    fun ρ s => by
      rw [← (reverseCoordEquiv n).integral_comp_comm, ← integral_smul]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [← coords_reverse, CliffordAlgebra.reverse.map_mul,
        reverse_ckPolyFundamentalSolution, reverse_euclideanCliffordMonomial, mul_smul_comm,
        map_smul, σ]
  simp only [ckCauchyTransformRightCoords, ckCauchyTransformCoords, map_sum, map_sub, hone]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ¬(-1 : ℝ) = 1 := by norm_num
  rcases hσ s with h | h <;> simp only [σ] at h ⊢
  · simp only [h, ↓reduceIte, one_smul]
  · simp only [h, h1, ↓reduceIte, neg_smul, one_smul]
    abel

/-- **`μ ∗ E_k` is right `(k)`-monogenic in `U`**, for `n ≥ 1` and `U` open with `μ_B⁺ = μ_B⁻` on the
smooth test functions in `U`, by reversion. -/
theorem exists_ae_eq_ckCauchyTransformRight_of_vanishing (hn : 1 ≤ n) (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hvan : ∀ s, ∀ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x, φ x ∂μp s = ∫ x, φ x ∂μm s) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (v x)) U ∧ EqOn (ckPointRightDirac^[k + 1] v) 0 U ∧
      ckCauchyTransformRightCoords k μp μm =ᵐ[volume.restrict U] fun x => 𝔈 n (v x) := by
  set σ : Finset (Fin n) → ℝ := fun s => (-1 : ℝ) ^ (s.card * (s.card - 1) / 2) with hσdef
  set νp : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) :=
    fun s => if σ s = 1 then μp s else μm s
  set νm : Finset (Fin n) → Measure (EuclideanPoint (n + 1)) :=
    fun s => if σ s = 1 then μm s else μp s
  have : ∀ s, IsFiniteMeasure (νp s) := fun s => by
    simp only [νp]; split_ifs <;> infer_instance
  have : ∀ s, IsFiniteMeasure (νm s) := fun s => by
    simp only [νm]; split_ifs <;> infer_instance
  have hKν : ∀ s, νp s Kᶜ = 0 ∧ νm s Kᶜ = 0 := fun s => by
    simp only [νp, νm]
    split_ifs
    · exact hKs s
    · exact ⟨(hKs s).2, (hKs s).1⟩
  have hvanν : ∀ s, ∀ φ : EuclideanPoint (n + 1) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ U → ∫ x, φ x ∂νp s = ∫ x, φ x ∂νm s := fun s φ h1 h2 h3 => by
    simp only [νp, νm]
    split_ifs
    · exact hvan s φ h1 h2 h3
    · exact (hvan s φ h1 h2 h3).symm
  obtain ⟨v, hv, hD, hae⟩ :=
    exists_ae_eq_ckCauchyTransform_of_vanishing νp νm hn k hK hKν hU hvanν
  refine ⟨fun x => rev (v x), ?_, fun x hx => ?_, ?_⟩
  · simp only [coords_reverse]
    exact (reverseCoordEquiv n).contDiff.comp_contDiffOn hv
  · rw [ckPointRightDirac_iterate_eq_reverse]
    simp only [CliffordAlgebra.reverse_reverse]
    rw [show (fun z => v z) = v from rfl, hD hx]
    simp
  · filter_upwards [hae] with x hx
    have h := reverseCoordEquiv_ckCauchyTransformRightCoords μp μm k x
    change _ = ckCauchyTransformCoords k νp νm x at h
    rw [hx] at h
    rw [coords_reverse, ← h, reverseCoordEquiv_reverseCoordEquiv]

/-- **[DB79, §4, p. 28]**: `μ ∗ E_k` is right `(k)`-monogenic in `∁[μ]`, for `n ≥ 1`: it agrees a.e.
in `∁[μ]` with a `C^∞` function `v` with `vD^{k+1} = 0` there. -/
theorem exists_ae_eq_ckCauchyTransformRight (hn : 1 ≤ n) (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (v x))
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ ∧
      EqOn (ckPointRightDirac^[k + 1] v) 0
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ ∧
      ckCauchyTransformRightCoords k μp μm =ᵐ[volume.restrict
        (Distribution.dsupport (ckOfMeasures (euclideanOpens (n + 1)) μp μm))ᶜ]
        fun x => 𝔈 n (v x) :=
  exists_ae_eq_ckCauchyTransformRight_of_vanishing μp μm hn k hK hKs
    Distribution.isClosed_dsupport.isOpen_compl
    (integral_eq_of_tsupport_subset_compl_dsupport_ckOfMeasures μp μm)

/-- **[DB79, §4, p. 28]**: off a compact set `K` carrying the measures, `μ ∗ E_k` is itself `C^∞`
and right `(k)`-monogenic, for `n ≥ 1`. -/
theorem ckCauchyTransformRight_monogenic_compl (hn : 1 ≤ n) (k : ℕ) (hK : IsCompact K)
    (hKs : ∀ s, μp s Kᶜ = 0 ∧ μm s Kᶜ = 0) :
    ContDiffOn ℝ ∞ (ckCauchyTransformRightCoords k μp μm) Kᶜ ∧
      EqOn (ckPointRightDirac^[k + 1] fun x => (𝔈 n).symm (ckCauchyTransformRightCoords k μp μm x))
        0 Kᶜ := by
  have hU : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  obtain ⟨v, hv, hD, hae⟩ := exists_ae_eq_ckCauchyTransformRight_of_vanishing μp μm hn k hK hKs hU
    fun s φ _ _ hφU => integral_eq_of_tsupport_subset_compl μp μm hKs s φ hφU
  have heq : EqOn (ckCauchyTransformRightCoords k μp μm) (fun x => 𝔈 n (v x)) Kᶜ :=
    Measure.eqOn_open_of_ae_eq hae hU (continuousOn_ckCauchyTransformRightCoords μp μm k hK hKs)
      hv.continuousOn
  refine ⟨hv.congr heq, fun x hx => ?_⟩
  have hev : (fun z => rev ((𝔈 n).symm (ckCauchyTransformRightCoords k μp μm z))) =ᶠ[𝓝 x]
      fun z => rev (v z) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [heq hy]
    simp
  rw [ckPointRightDirac_iterate_eq_reverse,
    (ckPointDirac_iterate_eventuallyEq (k + 1) hev).eq_of_nhds, ← ckPointRightDirac_iterate_eq_reverse]
  exact hD hx

end Measures

end CliffordAnalysis
