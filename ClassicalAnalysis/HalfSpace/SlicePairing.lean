/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.Plancherel
public import ClassicalAnalysis.Calculus.OrthogonalSeries
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Pairing the slices of a solution of a first-order system on the upper half space

For a function `u : ℝⁿ × ℝ → F` on the upper half space `{(x, z) | 0 < z}` with values in a
complex inner product space, solving `∂_z u = ∑ⱼ Aⱼ ∂ⱼ u` with square-integrable slices `u(·, z)`
of bounded norm, the pairings `t ↦ ∫ ⟪g, u(·, t)⟫` against Schwartz functions `g` are
differentiable, with derivative the pairing against `−∑ⱼ Aⱼ* ∂ⱼ g`:

* `norm_integral_inner_le` — with `integrable_inner_of_memLp`
  (`ClassicalAnalysis/Calculus/OrthogonalSeries.lean`, the pointwise inner product of two square-integrable
  functions is integrable), **Cauchy–Schwarz**
  `|∫ ⟪h, w⟫| ≤ (∫ |h|²)^{1/2} (∫ |w|²)^{1/2}`;
* `tendstoUniformlyOn_integral_inner` — dominated pointwise convergence `h_k → h₀` makes the
  pairings `∫ ⟪h_k, w_t⟫` converge uniformly over every family `w_t` of bounded `L²` norm;
* `hasDerivAt_integral_inner_slice_of_hasCompactSupport` — the derivative for compactly supported
  `C¹` test functions, by differentiation under the integral and integration by parts;
* `hasDerivAt_integral_inner_slice` — **the derivative of the slice pairing** for Schwartz test
  functions, through the cut-offs `χ(x/k) g(x)` and uniform convergence of the derivatives.

Clifford-free.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology SchwartzMap
open scoped InnerProductSpace ContDiff LineDeriv

namespace ClassicalAnalysis

section L2

variable {α F : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

/-- **Cauchy–Schwarz for the `L²` pairing**: `|∫ ⟪h, w⟫| ≤ (∫ |h|²)^{1/2} (∫ |w|²)^{1/2}` for
square-integrable `h` and `w`. -/
theorem norm_integral_inner_le {h w : α → F} (hh : MemLp h 2 μ) (hw : MemLp w 2 μ) :
    ‖∫ x, ⟪h x, w x⟫_ℂ ∂μ‖ ≤
      Real.sqrt (∫ x, ‖h x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖w x‖ ^ 2 ∂μ) := by
  have hnorm : ∀ {f : α → F} (hf : MemLp f 2 μ),
      ‖hf.toLp f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    intro f hf
    rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), L2_norm_sq_eq_integral (𝕜 := ℂ)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  have hint : ∫ x, ⟪h x, w x⟫_ℂ ∂μ = ⟪hh.toLp h, hw.toLp w⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hh.coeFn_toLp, hw.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]
  rw [hint, ← hnorm hh, ← hnorm hw]
  exact norm_inner_le_norm _ _

/-- **Uniform convergence of `L²` pairings**: if `h_k → h₀` pointwise with `|h_k − h₀| ≤ B`,
`B` and `h₀` square-integrable, then `∫ ⟪h_k, w_t⟫ → ∫ ⟪h₀, w_t⟫` uniformly over `t ∈ s`, for
square-integrable `w_t` with `∫ |w_t|² ≤ M`. -/
theorem tendstoUniformlyOn_integral_inner {ι : Type*} {s : Set ι} {h : ℕ → α → F}
    {h₀ : α → F} {B : α → ℝ} {w : ι → α → F} {M : ℝ}
    (hh : ∀ k, AEStronglyMeasurable (h k) μ) (hh₀ : MemLp h₀ 2 μ) (hB : MemLp B 2 μ)
    (hle : ∀ k x, ‖h k x - h₀ x‖ ≤ B x)
    (hlim : ∀ x, Tendsto (fun k => h k x) atTop (𝓝 (h₀ x)))
    (hw : ∀ t ∈ s, MemLp (w t) 2 μ) (hM : ∀ t ∈ s, ∫ x, ‖w t x‖ ^ 2 ∂μ ≤ M) :
    TendstoUniformlyOn (fun k t => ∫ x, ⟪h k x, w t x⟫_ℂ ∂μ)
      (fun t => ∫ x, ⟪h₀ x, w t x⟫_ℂ ∂μ) atTop s := by
  have hd : ∀ k, MemLp (fun x => h k x - h₀ x) 2 μ := fun k =>
    hB.of_le ((hh k).sub hh₀.aestronglyMeasurable)
      (ae_of_all _ fun x => (hle k x).trans (Real.le_norm_self _))
  have hD : Tendsto (fun k => ∫ x, ‖h k x - h₀ x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun x => B x ^ 2)
      (F := fun k x => ‖h k x - h₀ x‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun k => ((hh k).sub hh₀.aestronglyMeasurable).norm.pow 2) hB.integrable_sq
      (fun k => ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hle k x) 2)
      (ae_of_all _ fun x => by
        simpa using ((hlim x).sub_const (h₀ x)).norm.pow 2)
    simpa using this
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hT : Tendsto (fun k => Real.sqrt (∫ x, ‖h k x - h₀ x‖ ^ 2 ∂μ) * Real.sqrt M) atTop
      (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hD).mul_const (Real.sqrt M)
  filter_upwards [hT.eventually (gt_mem_nhds hε)] with k hk t ht
  have hk' : MemLp (h k) 2 μ := by
    convert (hd k).add hh₀ using 1
    funext x
    simp
  rw [dist_comm, dist_eq_norm, ← integral_sub (integrable_inner_of_memLp hk' (hw t ht))
    (integrable_inner_of_memLp hh₀ (hw t ht))]
  simp_rw [← inner_sub_left]
  refine lt_of_le_of_lt ((norm_integral_inner_le (hd k) (hw t ht)).trans ?_) hk
  gcongr
  exact hM t ht

end L2

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The derivative of the slice pairing against a compactly supported test function**: for `u`
of class `C¹` on the upper half space solving `∂_z u = ∑ⱼ Aⱼ ∂ⱼ u` and `ψ` of class `C¹` with
compact support, `d/dt ∫ ⟪ψ, u(·, t)⟫ = −∫ ⟪∑ⱼ Aⱼ* ∂ⱼ ψ, u(·, t)⟫` at every `t > 0`. -/
theorem hasDerivAt_integral_inner_slice_of_hasCompactSupport
    {u : EuclideanSpace ℝ (Fin n) × ℝ → F} {A : Fin n → F →L[ℂ] F}
    (hu : ContDiffOn ℝ 1 u {q | 0 < q.2})
    (hsys : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, 0 < q.2 →
      fderiv ℝ u q (0, 1) = ∑ j, A j (fderiv ℝ u q (EuclideanSpace.single j 1, 0)))
    {ψ : EuclideanSpace ℝ (Fin n) → F} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => ∫ x, ⟪ψ x, u (x, t)⟫_ℂ)
      (-∫ x, ⟪∑ j, ContinuousLinearMap.adjoint (A j)
          (fderiv ℝ ψ x (EuclideanSpace.single j 1)), u (x, z)⟫_ℂ) z := by
  have hUo : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have hdiff : ∀ q : 𝔼 × ℝ, 0 < q.2 → HasFDerivAt u (fderiv ℝ u q) q := fun q hq =>
    ((hu.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hq)).hasFDerivAt
  have hcontD : ContinuousOn (fderiv ℝ u) {q : 𝔼 × ℝ | 0 < q.2} :=
    hu.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hslice : ∀ t : ℝ, 0 < t → Continuous fun x : 𝔼 => u (x, t) := fun t ht =>
    hu.continuousOn.comp_continuous (continuous_id.prodMk continuous_const) fun _ => ht
  have hsliceD : ∀ t : ℝ, 0 < t → ∀ v, Continuous fun x : 𝔼 => fderiv ℝ u (x, t) v :=
    fun t ht v => (hcontD.comp_continuous (continuous_id.prodMk continuous_const)
      fun _ => ht).clm_apply continuous_const
  have hK : IsCompact (tsupport ψ) := hψc
  have hint : ∀ φ w : 𝔼 → F, Continuous φ → (∀ x ∉ tsupport ψ, φ x = 0) → Continuous w →
      Integrable (fun x => ⟪φ x, w x⟫_ℂ) := by
    intro φ w hφ hφK hw
    refine (hφ.inner hw).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => ?_)
    simp [hφK x hx]
  have hψ0 : ∀ x ∉ tsupport ψ, ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hψ' : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hψd : Differentiable ℝ ψ := hψ.differentiable one_ne_zero
  have hψ'0 : ∀ x ∉ tsupport ψ, fderiv ℝ ψ x = 0 := fun x hx => fderiv_of_notMem_tsupport ℝ hx
  -- differentiation under the integral
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_Icc (a := z / 2) (b := 2 * z))).exists_bound_of_continuousOn
    ((hcontD.clm_apply (continuousOn_const (c := ((0 : 𝔼), (1 : ℝ))))).mono fun q hq => by
      have := hq.2.1
      simp only [Set.mem_ofPred_eq]
      linarith)
  obtain ⟨-, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun t x => ⟪ψ x, u (x, t)⟫_ℂ) (F' := fun t x => ⟪ψ x, fderiv ℝ u (x, t) (0, 1)⟫_ℂ)
    (x₀ := z) (bound := fun x => ‖ψ x‖ * C) (s := Set.Ioo (z / 2) (2 * z))
    (Ioo_mem_nhds (by linarith) (by linarith))
    (Filter.Eventually.mono (Ioi_mem_nhds hz) fun t ht =>
      (hψ.continuous.inner (hslice t ht)).aestronglyMeasurable)
    (hint _ _ hψ.continuous hψ0 (hslice z hz))
    (hψ.continuous.inner (hsliceD z hz _)).aestronglyMeasurable
    (ae_of_all _ fun x t ht => by
      by_cases hx : x ∈ tsupport ψ
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (hC _ (Set.mk_mem_prod hx ⟨ht.1.le, ht.2.le⟩)) (norm_nonneg _))
      · simp [hψ0 x hx])
    ((hψ.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK fun x hx => by simp [hψ0 x hx]))
    (ae_of_all _ fun x t ht => by
      have ht0 : 0 < t := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ => (x, s)) ((0 : 𝔼), (1 : ℝ)) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      have h2 := (hdiff (x, t) ht0).comp_hasDerivAt t h1
      simpa using (hasDerivAt_const t (ψ x)).inner ℂ h2)
  convert hderiv using 1
  -- the system and integration by parts in `x`
  have key : ∀ j, ∫ x, ⟪ContinuousLinearMap.adjoint (A j) (ψ x),
      fderiv ℝ u (x, z) (EuclideanSpace.single j 1, 0)⟫_ℂ =
      -∫ x, ⟪ContinuousLinearMap.adjoint (A j) (fderiv ℝ ψ x (EuclideanSpace.single j 1)),
        u (x, z)⟫_ℂ := by
    intro j
    set Aj := ContinuousLinearMap.adjoint (A j)
    have hf : ∀ x, HasFDerivAt (fun y => Aj (ψ y)) ((Aj.restrictScalars ℝ).comp (fderiv ℝ ψ x))
        x := fun x => (Aj.restrictScalars ℝ).hasFDerivAt.comp x (hψd x).hasFDerivAt
    have hg : ∀ x, HasFDerivAt (fun y : 𝔼 => u (y, z))
        ((fderiv ℝ u (x, z)).comp (ContinuousLinearMap.inl ℝ 𝔼 ℝ)) x := fun x =>
      (hdiff (x, z) hz).comp x (hasFDerivAt_prodMk_left x z)
    exact integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
      (B := (isBoundedBilinearMap_inner (𝕜 := ℂ) (E := F)).toContinuousLinearMap)
      (v := EuclideanSpace.single j 1)
      (hint _ _ (Aj.continuous.comp (hψ'.clm_apply continuous_const))
        (fun x hx => by simp [hψ'0 x hx]) (hslice z hz))
      (hint _ _ (Aj.continuous.comp hψ.continuous) (fun x hx => by simp [hψ0 x hx])
        (hsliceD z hz _))
      (hint _ _ (Aj.continuous.comp hψ.continuous) (fun x hx => by simp [hψ0 x hx])
        (hslice z hz))
      (fun x _ => hf x) (fun x _ => hg x)
  have hsum : ∀ x, ⟪ψ x, fderiv ℝ u (x, z) (0, 1)⟫_ℂ = ∑ j, ⟪ContinuousLinearMap.adjoint (A j)
      (ψ x), fderiv ℝ u (x, z) (EuclideanSpace.single j 1, 0)⟫_ℂ := by
    intro x
    rw [hsys (x, z) hz, inner_sum]
    simp [ContinuousLinearMap.adjoint_inner_left]
  simp_rw [hsum, sum_inner]
  rw [integral_finsetSum _ fun j _ => hint (fun x => ContinuousLinearMap.adjoint (A j) (ψ x)) _
      ((ContinuousLinearMap.adjoint (A j)).continuous.comp hψ.continuous)
      (fun x hx => by simp [hψ0 x hx]) (hsliceD z hz _),
    integral_finsetSum _ fun j _ => hint
      (fun x => ContinuousLinearMap.adjoint (A j) (fderiv ℝ ψ x (EuclideanSpace.single j 1))) _
      ((ContinuousLinearMap.adjoint (A j)).continuous.comp (hψ'.clm_apply continuous_const))
      (fun x hx => by simp [hψ'0 x hx]) (hslice z hz),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => (key j).symm

/-- **The derivative of the slice pairing**: for `u` of class `C¹` on the upper half space solving
`∂_z u = ∑ⱼ Aⱼ ∂ⱼ u`, with square-integrable slices `u(·, z)` of `∫ |u(·, z)|² ≤ M`, and every
Schwartz function `g`, `d/dt ∫ ⟪g, u(·, t)⟫ = −∫ ⟪∑ⱼ Aⱼ* ∂ⱼ g, u(·, t)⟫` at every `t > 0`. The
cut-offs `ψ_k = χ(x/(k + 1)) g` reduce it to `hasDerivAt_integral_inner_slice_of_hasCompactSupport`:
`ψ_k → g` and `∂ⱼ ψ_k → ∂ⱼ g` in `L²`, so by `norm_integral_inner_le` the pairings and their
derivatives converge uniformly in `t`. -/
theorem hasDerivAt_integral_inner_slice {u : EuclideanSpace ℝ (Fin n) × ℝ → F}
    {A : Fin n → F →L[ℂ] F}
    (hu : ContDiffOn ℝ 1 u {q | 0 < q.2})
    (hsys : ∀ q : EuclideanSpace ℝ (Fin n) × ℝ, 0 < q.2 →
      fderiv ℝ u q (0, 1) = ∑ j, A j (fderiv ℝ u q (EuclideanSpace.single j 1, 0)))
    (hL2 : ∀ z, 0 < z → MemLp (fun x => u (x, z)) 2)
    {M : ℝ} (hM : ∀ z, 0 < z → ∫ x, ‖u (x, z)‖ ^ 2 ≤ M)
    (g : 𝓢(EuclideanSpace ℝ (Fin n), F)) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t => ∫ x, ⟪g x, u (x, t)⟫_ℂ)
      (-∫ x, ⟪∑ j, ContinuousLinearMap.adjoint (A j)
          (fderiv ℝ (g : EuclideanSpace ℝ (Fin n) → F) x (EuclideanSpace.single j 1)),
        u (x, z)⟫_ℂ) z := by
  let L : (𝔼 → F) → 𝔼 → F := fun φ x =>
    ∑ j, ContinuousLinearMap.adjoint (A j) (fderiv ℝ φ x (EuclideanSpace.single j 1))
  let b : ContDiffBump (0 : 𝔼) := ⟨1, 2, one_pos, one_lt_two⟩
  let c : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let χ : ℕ → 𝔼 → ℝ := fun k x => b (c k • x)
  let ψ : ℕ → 𝔼 → F := fun k x => χ k x • g x
  have hc0 : ∀ k, 0 < c k := fun k => by positivity
  have hc1 : ∀ k, c k ≤ 1 := fun k => by
    show 1 / ((k : ℝ) + 1) ≤ 1
    rw [div_le_one (by positivity)]
    linarith [k.cast_nonneg (α := ℝ)]
  have hcl : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbc : ContDiff ℝ 1 b := b.contDiff
  have hbd : Differentiable ℝ b := hbc.differentiable one_ne_zero
  obtain ⟨Mb, hMb⟩ := (hbc.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv (𝕜 := ℝ))
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  have hχ : ∀ k x, HasFDerivAt (χ k)
      ((fderiv ℝ b (c k • x)).comp (c k • ContinuousLinearMap.id ℝ 𝔼)) x := fun k x =>
    (hbd _).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul (c k))
  have hχ01 : ∀ k x, |χ k x - 1| ≤ 1 := fun k x =>
    abs_le.2 ⟨by linarith [b.nonneg' (c k • x)], by linarith [b.le_one (x := c k • x)]⟩
  have hχl : ∀ x, Tendsto (fun k => χ k x) atTop (𝓝 1) := fun x => by
    have := (hbc.continuous.tendsto _).comp (hcl.smul_const x)
    rwa [zero_smul, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)] at this
  have hψs : ∀ k, ContDiff ℝ 1 (ψ k) := fun k =>
    (hbc.comp (contDiff_const_smul (c k))).smul (g.smooth 1)
  have hψc : ∀ k, HasCompactSupport (ψ k) := fun k =>
    (b.hasCompactSupport.comp_smul (hc0 k).ne').smul_right
  have hψd : ∀ k x v, fderiv ℝ (ψ k) x v =
      χ k x • fderiv ℝ g x v + fderiv ℝ b (c k • x) (c k • v) • g x := by
    intro k x v
    have h : HasFDerivAt (ψ k) _ x := (hχ k x).smul (g.hasFDerivAt x)
    rw [h.fderiv]
    simp
  have hgj : ∀ j, MemLp (fun x => fderiv ℝ g x (EuclideanSpace.single j 1)) 2 :=
    fun j => by
      convert (∂_{EuclideanSpace.single j (1 : ℝ)} g).memLp 2 using 1
      funext x
      exact (lineDerivOp_apply_eq_fderiv _ _ _).symm
  have hLg : MemLp (L g) 2 :=
    memLp_finsetSum (f := fun j x => ContinuousLinearMap.adjoint (A j)
      (fderiv ℝ g x (EuclideanSpace.single j 1))) _
      fun j _ => (ContinuousLinearMap.adjoint (A j)).comp_memLp' (hgj j)
  have hB : MemLp (fun x => ∑ j, ‖ContinuousLinearMap.adjoint (A j)‖ *
      (‖fderiv ℝ g x (EuclideanSpace.single j 1)‖ + Mb * ‖g x‖)) 2 :=
    memLp_finsetSum (f := fun j x => ‖ContinuousLinearMap.adjoint (A j)‖ *
      (‖fderiv ℝ g x (EuclideanSpace.single j 1)‖ + Mb * ‖g x‖)) _
      fun j _ => ((hgj j).norm.add ((g.memLp 2).norm.const_mul Mb)).const_mul _
  have hR : ∀ k x, ‖L (ψ k) x - L g x‖ ≤ ∑ j, ‖ContinuousLinearMap.adjoint (A j)‖ *
      (|χ k x - 1| * ‖fderiv ℝ g x (EuclideanSpace.single j 1)‖ + c k * Mb * ‖g x‖) := by
    intro k x
    simp only [L, ← Finset.sum_sub_distrib, ← map_sub]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    refine ((ContinuousLinearMap.adjoint (A j)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    calc ‖fderiv ℝ (ψ k) x (EuclideanSpace.single j 1) -
          fderiv ℝ g x (EuclideanSpace.single j 1)‖
        = ‖(χ k x - 1) • fderiv ℝ g x (EuclideanSpace.single j 1) +
            fderiv ℝ b (c k • x) (c k • EuclideanSpace.single j 1) • g x‖ := by
          rw [hψd, sub_smul, one_smul]
          congr 1
          abel
      _ ≤ |χ k x - 1| * ‖fderiv ℝ g x (EuclideanSpace.single j 1)‖ + c k * Mb * ‖g x‖ := by
          refine (norm_add_le _ _).trans (add_le_add (le_of_eq (by rw [norm_smul,
            Real.norm_eq_abs])) ?_)
          rw [norm_smul]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc ‖fderiv ℝ b (c k • x) (c k • EuclideanSpace.single j 1)‖
              ≤ ‖fderiv ℝ b (c k • x)‖ * ‖c k • EuclideanSpace.single j (1 : ℝ)‖ :=
                (fderiv ℝ b (c k • x)).le_opNorm _
            _ ≤ Mb * c k := by
                rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
                  Real.norm_of_nonneg (hc0 k).le]
                exact mul_le_mul_of_nonneg_right (hMb _) (hc0 k).le
            _ = c k * Mb := mul_comm _ _
  have hU1 := tendstoUniformlyOn_integral_inner (μ := volume) (s := Set.Ioi (0 : ℝ))
    (h := ψ) (h₀ := g) (B := fun x => ‖g x‖) (w := fun t x => u (x, t))
    (fun k => (hψs k).continuous.aestronglyMeasurable) (g.memLp 2) (g.memLp 2).norm
    (fun k x => by
      show ‖χ k x • g x - g x‖ ≤ ‖g x‖
      rw [show χ k x • g x - g x = (χ k x - 1) • g x by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 k x))
    (fun x => by simpa using (hχl x).smul_const (g x))
    (fun t ht => hL2 t ht) (fun t ht => hM t ht)
  have hU2 := tendstoUniformlyOn_integral_inner (μ := volume) (s := Set.Ioi (0 : ℝ))
    (h := fun k => L (ψ k)) (h₀ := L g) (w := fun t x => u (x, t))
    (fun k => (continuous_finsetSum _ fun j _ =>
      (ContinuousLinearMap.adjoint (A j)).continuous.comp
        (((hψs k).continuous_fderiv one_ne_zero).clm_apply continuous_const)).aestronglyMeasurable)
    hLg hB
    (fun k x => (hR k x).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hχ01 k x))
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hMb0 (hc1 k)) (norm_nonneg _)))
      (norm_nonneg _)))
    (fun x => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => hR k x) ?_
      have : Tendsto (fun k => ∑ j, ‖ContinuousLinearMap.adjoint (A j)‖ *
          (|χ k x - 1| * ‖fderiv ℝ g x (EuclideanSpace.single j 1)‖ + c k * Mb * ‖g x‖)) atTop
          (𝓝 (∑ j, ‖ContinuousLinearMap.adjoint (A j)‖ *
            (|1 - 1| * ‖fderiv ℝ g x (EuclideanSpace.single j 1)‖ + 0 * Mb * ‖g x‖))) :=
        tendsto_finsetSum _ fun j _ => ((((hχl x).sub_const 1).abs.mul_const _).add
          ((hcl.mul_const Mb).mul_const _)).const_mul _
      simpa using this)
    (fun t ht => hL2 t ht) (fun t ht => hM t ht)
  exact hasDerivAt_of_tendstoUniformlyOn (l := atTop) isOpen_Ioi
    (f := fun k t => ∫ x, ⟪ψ k x, u (x, t)⟫_ℂ) (f' := fun k t => -∫ x, ⟪L (ψ k) x, u (x, t)⟫_ℂ)
    (g' := fun t => -∫ x, ⟪L g x, u (x, t)⟫_ℂ)
    (uniformContinuous_neg.comp_tendstoUniformlyOn hU2)
    (Eventually.of_forall fun k t ht =>
      hasDerivAt_integral_inner_slice_of_hasCompactSupport hu hsys (hψs k) (hψc k) ht)
    (fun t ht => hU1.tendsto_at ht) hz

end ClassicalAnalysis
