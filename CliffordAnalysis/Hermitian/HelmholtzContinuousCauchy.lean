/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallHelmholtzCalculus
public import ClassicalAnalysis.SmoothDomain.ParallelLimit

/-!
# The Cauchy formula of [ABBDeSS12b] for null solutions continuous up to the boundary

[ABBDeSS12b, Proposition 2] for the outgoing kernel `𝓔_K` of `Hermitian/HelmholtzOutgoingPompeiu.lean`,
`k ≠ 0`, on a smooth domain `Γ⁺` of `ℝ^{2n}` (the paper's `n` written `n + 1`), for a null solution
`G₁₂` of `𝒟^𝒦` of class `C¹` in `Γ⁺` that extends continuously to `closure Γ⁺`: `C^K_Γ` of its
boundary value is `cG₁₂` in `Γ⁺` and `0` in `Γ⁻` (`helmMatrixCauchyOut_eq_of_continuous`).

The proof is Cauchy's formula on the parallel domains `Γ_t = Φ_t(Γ⁺)`, `Φ_t = id − tN`, whose
closures lie in `Γ⁺` for small `t > 0`, where `G₁₂` is `C¹` (Proposition 2 for `C¹` data,
`helmMatrixCauchyOut_eq_of_isHelmholtzHMonogenicAt`), and `t → 0+`: the integrals over `∂Γ_t` are
transported to `∂Γ` and converge by dominated convergence
(`ClassicalAnalysis.SmoothDomain.tendsto_integral_parallelDomain`), the integrand being continuous
in the point (up to `∂Γ`, through the continuous extension) and the normal, and bounded on a compact
set away from `Y`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis Metric
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1))

variable {k : ℝ}

variable (n) in
/-- The surface element `dΣ` of [BDKDeS08] at a unit normal `v`. -/
def hermSurfaceAt (v : 𝔼₂) : 𝔸 :=
  (-(1 / 4 : ℂ) * hermConst n) •
    ((1 : ℂ) ⊗ₜ ι (𝔢 v) - Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (ι (𝔢 v))))

variable (n) in
/-- `−dΣ†` at a unit normal `v`. -/
def hermSurfaceDaggerAt (v : 𝔼₂) : 𝔸 :=
  -((-(1 / 4 : ℂ) * hermConst n) •
    ((1 : ℂ) ⊗ₜ ι (𝔢 v) + Complex.I • ((1 : ℂ) ⊗ₜ spinAd (sJSpin n) (ι (𝔢 v)))))

theorem hermSurface_eq (D : SmoothDomain (n + 1 + n + 1)) (ζ : 𝔼₂) :
    hermSurface D ζ = hermSurfaceAt n (D.normal ζ) := rfl

theorem neg_hermSurfaceDagger_eq (D : SmoothDomain (n + 1 + n + 1)) (ζ : 𝔼₂) :
    -hermSurfaceDagger D ζ = hermSurfaceDaggerAt n (D.normal ζ) := rfl

private theorem cCont_hermSurfaceAt :
    CCont univ (hermSurfaceAt n) ∧ CCont univ (hermSurfaceDaggerAt n) := by
  have hν : ContinuousOn (fun v : 𝔼₂ => 𝔈 (ι (𝔢 v))) univ :=
    (normalCoordMap (n + 1 + n + 1)).continuous.continuousOn
  have hνJ := continuousOn_coord_spinAd (sJSpin n) hν
  exact ⟨((CCont.real hν).sub ((CCont.real hνJ).smul _)).smul _,
    (((CCont.real hν).add ((CCont.real hνJ).smul _)).smul _).neg⟩

variable (n k) in
/-- The integrand of `C^K_Γ` at the point `y` with normal `v`, for the evaluation point `Y` and the
data `ū₁`, `ū₂`. -/
def helmCauchyIntegrandAt (Y : 𝔼) (ū₁ ū₂ : 𝔼 → 𝔸) (y v : 𝔼₂) : 𝔸 × 𝔸 :=
  circMul (circMul (-helmKernelOut n k (Y - 𝔢 y), -helmKernelStarOut n k (Y - 𝔢 y))
    (hermSurfaceAt n v, hermSurfaceDaggerAt n v)) (ū₁ (𝔢 y), ū₂ (𝔢 y))

theorem helmMatrixCauchyOut_eq_integrandAt (D : SmoothDomain (n + 1 + n + 1)) (Y : 𝔼)
    (ū₁ ū₂ : 𝔼 → 𝔸) :
    helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y =
      (cInt D.surfaceMeasure fun ζ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ (D.normal ζ)).1,
        cInt D.surfaceMeasure fun ζ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ ζ (D.normal ζ)).2) :=
  rfl

/-- The integrand is continuous in the point and the normal, away from `Y` and where the data are. -/
theorem cCont_helmCauchyIntegrandAt (hk : k ≠ 0) {Y : 𝔼} {S : Set 𝔼} {ū₁ ū₂ : 𝔼 → 𝔸}
    (h₁ : CCont S ū₁) (h₂ : CCont S ū₂) :
    CCont ({y : 𝔼₂ | 𝔢 y ∈ S ∧ 𝔢 y ≠ Y} ×ˢ univ)
        (fun p : 𝔼₂ × 𝔼₂ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ p.1 p.2).1) ∧
      CCont ({y : 𝔼₂ | 𝔢 y ∈ S ∧ 𝔢 y ≠ Y} ×ˢ univ)
        (fun p : 𝔼₂ × 𝔼₂ => (helmCauchyIntegrandAt n k Y ū₁ ū₂ p.1 p.2).2) := by
  obtain ⟨K₁, K₂⟩ := cCont_neg_helmKernelOut (n := n) hk
  obtain ⟨H₁, H₂⟩ := cCont_hermSurfaceAt (n := n)
  set T := {y : 𝔼₂ | 𝔢 y ∈ S ∧ 𝔢 y ≠ Y} ×ˢ (univ : Set 𝔼₂)
  have hY : ContinuousOn (fun p : 𝔼₂ × 𝔼₂ => Y - 𝔢 p.1) T := by fun_prop
  have hY' : MapsTo (fun p : 𝔼₂ × 𝔼₂ => Y - 𝔢 p.1) T {x : 𝔼 | x ≠ 0} := fun p hp h =>
    hp.1.2 (sub_eq_zero.1 h).symm
  have a₁ := K₁.comp' hY hY'
  have a₂ := K₂.comp' hY hY'
  have b₁ := H₁.comp' (continuous_snd.continuousOn (s := T)) (mapsTo_univ _ _)
  have b₂ := H₂.comp' (continuous_snd.continuousOn (s := T)) (mapsTo_univ _ _)
  have hu : ContinuousOn (fun p : 𝔼₂ × 𝔼₂ => 𝔢 p.1) T := by fun_prop
  have hu' : MapsTo (fun p : 𝔼₂ × 𝔼₂ => 𝔢 p.1) T S := fun p hp => hp.1.1
  have c₁ := h₁.comp' hu hu'
  have c₂ := h₂.comp' hu hu'
  simp only [helmCauchyIntegrandAt, circMul]
  exact ⟨((a₁.mul b₁).add (a₂.mul b₂)).mul c₁ |>.add (((a₁.mul b₂).add (a₂.mul b₁)).mul c₂),
    ((a₁.mul b₁).add (a₂.mul b₂)).mul c₂ |>.add (((a₁.mul b₂).add (a₂.mul b₁)).mul c₁)⟩

/-- **The passage to the limit**: if the Cauchy integrals of the data over the parallel surfaces
`∂Γ_t` are eventually `V₀` at `Y ∉ ∂Γ`, the Cauchy integral over `∂Γ` is `V₀`. -/
private theorem helmMatrixCauchyOut_eq_of_parallel (hk : k ≠ 0) (D : SmoothDomain (n + 1 + n + 1))
    {ū₁ ū₂ : 𝔼 → 𝔸} (hc₁ : CCont (closure (domainInner D)) ū₁)
    (hc₂ : CCont (closure (domainInner D)) ū₂) {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (hYt : ∀ᶠ t in 𝓝[>] (0 : ℝ), Y ∉ domainBoundary (D.parallelDomain t)) {V₀ : 𝔸 × 𝔸}
    (hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), helmMatrixCauchyOut n (D.parallelDomain t) k
      (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y = V₀) :
    helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y = V₀ := by
  set Φ := helmCauchyIntegrandAt n k Y ū₁ ū₂
  set Y' : 𝔼₂ := (𝔢).symm Y
  have hY' : Y' ∉ D.boundary := hY
  have hd : 0 < infDist Y' D.boundary :=
    (D.isClosed_boundary.notMem_iff_infDist_pos (D.boundary_nonempty (by omega))).1 hY'
  set d := infDist Y' D.boundary
  set A' : Set 𝔼₂ := {y | 𝔢 y ∈ closure (domainInner D) ∧ 𝔢 y ≠ Y}
  set A : Set 𝔼₂ := {y | 𝔢 y ∈ closure (domainInner D) ∧ d / 2 ≤ dist y Y'}
  have hAA : A ⊆ A' := fun y hy => ⟨hy.1, fun h => by
    have : y = Y' := by simp only [Y', ← h, ContinuousLinearEquiv.symm_apply_apply]
    have h2 := hy.2
    rw [this, dist_self] at h2; linarith⟩
  have hAc : IsCompact A := by
    have h1 : IsCompact ((𝔢) ⁻¹' closure (domainInner D)) :=
      (𝔢).toHomeomorph.isCompact_preimage.2 (isCompact_closure_domainInner D)
    exact h1.inter_right (isClosed_le continuous_const (continuous_id.dist continuous_const))
  obtain ⟨C₁, C₂⟩ := cCont_helmCauchyIntegrandAt (n := n) hk (Y := Y) hc₁ hc₂
  obtain ⟨t₀, ht₀, hoff⟩ := exists_offset_mem_domain (D := D)
  obtain ⟨s₁, hs₁, -, -, hsub⟩ := D.exists_parallelDomain_subset
  have hbA : D.boundary ⊆ A := fun ζ hζ => by
    refine ⟨?_, ?_⟩
    · rw [closure_domainInner_eq_union]
      exact Or.inr ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)
    · have := infDist_le_dist_of_mem (x := Y') hζ
      rw [dist_comm] at this; linarith
  have hlim : ∀ π : 𝔸 × 𝔸 → EuclideanCliffordCoordinates (n + 1 + n + 1),
      ContinuousOn (fun p : 𝔼₂ × 𝔼₂ => π (Φ p.1 p.2)) (A' ×ˢ univ) →
      Tendsto (fun t => ∫ y, π (Φ y ((D.parallelDomain t).normal y))
        ∂(D.parallelDomain t).surfaceMeasure) (𝓝[>] 0)
        (𝓝 (∫ ζ, π (Φ ζ (D.normal ζ)) ∂D.surfaceMeasure)) := fun π hπ => by
    obtain ⟨C, hC⟩ := (hAc.prod (isCompact_closedBall (0 : 𝔼₂) 1)).exists_bound_of_continuousOn
      (hπ.mono (prod_mono hAA (subset_univ _)))
    refine D.tendsto_integral_parallelDomain (G := fun y v => π (Φ y v))
      (hπ.mono (prod_mono hAA le_rfl)) (C := C)
      (fun y hy v hv => hC (y, v) ⟨hy, by simpa using hv⟩)
      hbA (tendsto_id.mono_left nhdsWithin_le_nhds) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (lt_min ht₀ (half_pos hd))] with t ht ζ hζ
      rw [D.parallelMap_of_mem_boundary hζ]
      refine ⟨subset_closure (hoff ζ hζ t ht.1 (ht.2.le.trans (min_le_left _ _))).1, ?_⟩
      have h1 := infDist_le_dist_of_mem (x := Y') hζ
      have h2 : dist ζ (ζ - t • D.normal ζ) ≤ t := by
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_of_le_one_right ht.1.le (D.norm_normal_le ζ)
      have h3 := dist_triangle ζ (ζ - t • D.normal ζ) Y'
      have h4 : t ≤ d / 2 := ht.2.le.trans (min_le_right _ _)
      rw [dist_comm Y'] at h1
      linarith
    · filter_upwards [Ioc_mem_nhdsGT hs₁, hYt] with t ht hYt'
      set U : Set 𝔼₂ := (𝔢) ⁻¹' domainInner D ∩ {y | 𝔢 y ≠ Y} ∩
        {y | gradient (D.parallelDomain t).ρ y ≠ 0} with hUdef
      have hUo : IsOpen U := (((isOpen_domainInner D).preimage (𝔢).continuous).inter
        (isOpen_ne_fun (𝔢).continuous continuous_const)).inter
        (D.parallelDomain t).isOpen_gradient_ne_zero
      have hbU : (D.parallelDomain t).boundary ⊆ U := by
        intro y hy
        refine ⟨⟨?_, fun h => hYt' ?_⟩, (D.parallelDomain t).gradient_ne_zero y hy⟩
        · show (𝔢).symm (𝔢 y) ∈ D.inner
          rw [ContinuousLinearEquiv.symm_apply_apply]
          exact (hsub t ht.1 ht.2).1 (le_of_eq hy)
        · rw [← h]; exact (mem_domainBoundary_euclideanSpaceEquiv _).2 hy
      have hg : ContinuousOn (fun y : 𝔼₂ => (y, (D.parallelDomain t).normal y)) U :=
        continuousOn_id.prodMk ((D.parallelDomain t).continuousOn_normal.mono fun y hy => hy.2)
      have hm : MapsTo (fun y : 𝔼₂ => (y, (D.parallelDomain t).normal y)) U (A' ×ˢ univ) :=
        fun y hy => ⟨⟨subset_closure hy.1.1, hy.1.2⟩, mem_univ _⟩
      refine ⟨U, hUo, hbU, ?_⟩
      have hcomp := hπ.comp hg hm
      exact hcomp
  have l₁ := hlim (fun q => 𝔈 (complexifyRe q.1)) C₁.1
  have l₂ := hlim (fun q => 𝔈 (complexifyIm q.1)) C₁.2
  have l₃ := hlim (fun q => 𝔈 (complexifyRe q.2)) C₂.1
  have l₄ := hlim (fun q => 𝔈 (complexifyIm q.2)) C₂.2
  have e : ∀ π : 𝔸 × 𝔸 → EuclideanCliffordCoordinates (n + 1 + n + 1),
      (∀ t, π (helmMatrixCauchyOut n (D.parallelDomain t) k (fun ζ => ū₁ (𝔢 ζ))
        (fun ζ => ū₂ (𝔢 ζ)) Y) = ∫ y, π (Φ y ((D.parallelDomain t).normal y))
          ∂(D.parallelDomain t).surfaceMeasure) →
      Tendsto (fun t => ∫ y, π (Φ y ((D.parallelDomain t).normal y))
        ∂(D.parallelDomain t).surfaceMeasure) (𝓝[>] 0)
        (𝓝 (∫ ζ, π (Φ ζ (D.normal ζ)) ∂D.surfaceMeasure)) →
      ∫ ζ, π (Φ ζ (D.normal ζ)) ∂D.surfaceMeasure = π V₀ := fun π hπ hl =>
    tendsto_nhds_unique hl (tendsto_const_nhds.congr' (hev.mono fun t ht => by
      beta_reduce; rw [← hπ t, ht]))
  have r₁ := e (fun q => 𝔈 (complexifyRe q.1)) (fun t => by simp [helmMatrixCauchyOut_eq_integrandAt, cInt, reF, Φ]) l₁
  have r₂ := e (fun q => 𝔈 (complexifyIm q.1)) (fun t => by simp [helmMatrixCauchyOut_eq_integrandAt, cInt, imF, Φ]) l₂
  have r₃ := e (fun q => 𝔈 (complexifyRe q.2)) (fun t => by simp [helmMatrixCauchyOut_eq_integrandAt, cInt, reF, Φ]) l₃
  have r₄ := e (fun q => 𝔈 (complexifyIm q.2)) (fun t => by simp [helmMatrixCauchyOut_eq_integrandAt, cInt, imF, Φ]) l₄
  rw [helmMatrixCauchyOut_eq_integrandAt]
  refine Prod.ext ?_ ?_
  · simp only [cInt, reF, imF] at r₁ r₂ ⊢
    rw [r₁, r₂, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, cplx_re_im]
  · simp only [cInt, reF, imF] at r₃ r₄ ⊢
    rw [r₃, r₄, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, cplx_re_im]

private theorem subset_closure_domainBoundary (D : SmoothDomain (n + 1 + n + 1)) {y : 𝔼}
    (hy : y ∈ domainBoundary D) : y ∈ closure (domainInner D) := by
  rw [closure_domainInner_eq_union]; exact Or.inr hy

private theorem closure_parallel_subset (D : SmoothDomain (n + 1 + n + 1)) {s₁ t : ℝ}
    (hsub : ∀ s, 0 < s → s ≤ s₁ → {y | (D.parallelDomain s).ρ y ≤ 0} ⊆ D.inner ∧
      {y | 0 ≤ (D.parallelDomain (-s)).ρ y} ⊆ D.outer) (ht : 0 < t) (hts : t ≤ s₁) :
    closure (domainInner (D.parallelDomain t)) ⊆ domainInner D := by
  rw [closure_domainInner]
  exact fun y hy => (hsub t ht hts).1 hy

/-- **[ABBDeSS12b, Proposition 2] for null solutions continuous up to `∂Γ`**: for `G₁₂` of class `C¹`
and Helmholtz H-monogenic in `Γ⁺`, with a continuous extension `Ḡ₁₂` to `closure Γ⁺`,
`C^K_Γ[Ḡ₁₂] = cG₁₂` in `Γ⁺` and `0` in `Γ⁻`, `k ≠ 0`. -/
theorem helmMatrixCauchyOut_eq_of_continuous (hk : k ≠ 0) (D : SmoothDomain (n + 1 + n + 1))
    {u₁ u₂ ū₁ ū₂ : 𝔼 → 𝔸} (hs₁ : PartsContDiffOn u₁ (domainInner D))
    (hs₂ : PartsContDiffOn u₂ (domainInner D))
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k u₁ u₂ x)
    (hc₁ : CCont (closure (domainInner D)) ū₁) (hc₂ : CCont (closure (domainInner D)) ū₂)
    (he₁ : ∀ x ∈ domainInner D, ū₁ x = u₁ x) (he₂ : ∀ x ∈ domainInner D, ū₂ x = u₂ x) :
    (∀ Y ∈ domainInner D, helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y =
      (hermConst n • u₁ Y, hermConst n • u₂ Y)) ∧
    ∀ Y ∈ domainOuter D,
      helmMatrixCauchyOut n D k (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y = 0 := by
  obtain ⟨s₁, hs₁0, -, -, hsub⟩ := D.exists_parallelDomain_subset
  have hcl := fun {t : ℝ} (ht : 0 < t) (hts : t ≤ s₁) => closure_parallel_subset D hsub ht hts
  have hcongr : ∀ t, 0 < t → t ≤ s₁ → ∀ Y, helmMatrixCauchyOut n (D.parallelDomain t) k
      (fun ζ => ū₁ (𝔢 ζ)) (fun ζ => ū₂ (𝔢 ζ)) Y = helmMatrixCauchyOut n (D.parallelDomain t) k
        (fun ζ => u₁ (𝔢 ζ)) (fun ζ => u₂ (𝔢 ζ)) Y := fun t ht hts Y => by
    have hb : ∀ ζ ∈ (D.parallelDomain t).boundary, 𝔢 ζ ∈ domainInner D := fun ζ hζ =>
      hcl ht hts (subset_closure_domainBoundary _ ((mem_domainBoundary_euclideanSpaceEquiv _).2 hζ))
    exact helmMatrixCauchyOut_congr _ (fun ζ hζ => he₁ _ (hb ζ hζ)) (fun ζ hζ => he₂ _ (hb ζ hζ)) Y
  have hmon' : ∀ t, 0 < t → t ≤ s₁ → ∀ x ∈ domainInner (D.parallelDomain t),
      IsHelmholtzHMonogenicAt k u₁ u₂ x := fun t ht hts x hx =>
    hmon x (hcl ht hts (subset_closure hx))
  refine ⟨fun Y hY => ?_, fun Y hY => ?_⟩
  · have hin : ∀ᶠ t in 𝓝[>] (0 : ℝ), Y ∈ domainInner (D.parallelDomain t) :=
      ((D.tendsto_parallelDomain_ρ _).mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hY)
    refine helmMatrixCauchyOut_eq_of_parallel hk D hc₁ hc₂
      (notMem_domainBoundary_of_mem_domainInner D hY)
      (hin.mono fun t ht => notMem_domainBoundary_of_mem_domainInner _ ht) ?_
    filter_upwards [hin, Ioc_mem_nhdsGT hs₁0] with t ht hts
    rw [hcongr t hts.1 hts.2]
    exact helmMatrixCauchyOut_eq_of_isHelmholtzHMonogenicAt _ hk ht (isOpen_domainInner D)
      (hcl hts.1 hts.2) hs₁ hs₂ (hmon' t hts.1 hts.2)
  · have hout : ∀ t, 0 < t → t ≤ s₁ → Y ∈ domainOuter (D.parallelDomain t) := fun t ht hts => by
      show 0 < (D.parallelDomain t).ρ ((𝔢).symm Y)
      by_contra h
      have h1 : (𝔢).symm Y ∈ D.inner := (hsub t ht hts).1 (not_lt.1 h)
      have h2 : 0 < D.ρ ((𝔢).symm Y) := hY
      exact absurd h1 (not_lt.2 h2.le)
    refine helmMatrixCauchyOut_eq_of_parallel hk D hc₁ hc₂
      (notMem_domainBoundary_of_mem_domainOuter D hY) ?_ ?_
    · filter_upwards [Ioc_mem_nhdsGT hs₁0] with t hts
      exact notMem_domainBoundary_of_mem_domainOuter _ (hout t hts.1 hts.2)
    · filter_upwards [Ioc_mem_nhdsGT hs₁0] with t hts
      rw [hcongr t hts.1 hts.2]
      exact helmMatrixCauchyOut_eq_zero_of_isHelmholtzHMonogenicAt _ hk (hout t hts.1 hts.2)
        (isOpen_domainInner D) (hcl hts.1 hts.2) hs₁ hs₂ (hmon' t hts.1 hts.2)

end CliffordAnalysis
