/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicRunge

/-!
# Runge's theorem for solutions of `Dᵏ` regular at infinity

[DB80b, §4], in the CK model, the paper's `k` written `k + 1`: `M̃_k(∁K; A)` is
`ckRegularAtInfinitySet k Kᶜ` [DB79], the left `(k)`-monogenic functions off the compact `K`
regular at infinity with respect to `E_k`.

## Main results

* `ckMeasureIntegralRightCoords_eq_zero_of_eqOn_nhds` — the direction "if" of
  **[DB80b, Lemma 4.1]**: a measure carried off an open `U ⊇ K` with `μ ∗ E_k = 0` in `U`
  annihilates `M̃_k(∁K; A)`.
* `exists_norm_sub_lt_ckRungePoleSpan` — **[DB80b, Theorem 4.1]**: for `α ⊆ K` with a point in each
  component of `K`, `𝓡*(α)` is dense in `M̃_k(∁K; A)` for uniform compact convergence.

## The argument

For `f ∈ M̃_k(∁K; A)` and a cutoff `ψ`, `0` near `K` and `1` off a compact `K₁ ⊆ U`, the
representation outside a compact set [DB79, Theorem 4.2] gives `f(x) = ∫ E_k(x − t) g(t) dt`,
`g = Dᵏ(ψ f)` supported in `K₁`, for `x` off `K₁`; Fubini's theorem turns `∫ dμ f` into
`∫ t_μ(t) g(t) dt`, and `t_μ = ±μ ∗ E_k = 0` on `U`. This replaces the paper's Cauchy formula on
`∂K_η` [DB79, Corollary to Theorem 4.2]. In Theorem 4.1 the neighbourhood `U` is a thickening of
`K`, each of whose components meets `K`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

section Lemma41

variable {μp μm : Finset (Fin n) → Measure (EuclideanPoint (n + 1))}
  [∀ s, IsFiniteMeasure (μp s)] [∀ s, IsFiniteMeasure (μm s)]

/-- **Fubini on the left**: for `ν` finite carried by the compact `Q` and `g` continuous with compact
support off `Q`, `∫ dν(x) c ∫ E_k(x − t) g(t) dt = ∫ (∫ dν(x) c E_k(x − t) g(t)) dt`. -/
private theorem integral_integral_swap_kernel (k : ℕ) {Q : Set (EuclideanPoint (n + 1))}
    (hQ : IsCompact Q) {ν : Measure (EuclideanPoint (n + 1))} [IsFiniteMeasure ν] (hν : ν Qᶜ = 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hg : Continuous fun t => 𝔈 n (g t))
    (hgc : HasCompactSupport g) (hQg : Disjoint Q (tsupport g)) (c : EuclideanCliffordAlgebra n) :
    Integrable (fun t => ∫ x, 𝔈 n (c * (ckPolyFundamentalSolution n k (x - t) * g t)) ∂ν) ∧
    ∫ x, 𝔈 n (c * (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * g t))) ∂ν =
      ∫ t, ∫ x, 𝔈 n (c * (ckPolyFundamentalSolution n k (x - t) * g t)) ∂ν := by
  set M := cliffordMulCoord n
  set Ψ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates n :=
    fun p => 𝔈 n (ckPolyFundamentalSolution n k (p.1 - p.2) * g p.2)
  set S := tsupport g
  have hS : IsCompact S := hgc
  have hD : IsCompact ((fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => p.1 - p.2) ''
      (Q ×ˢ S)) := (hQ.prod hS).image continuous_sub
  have hD0 : ∀ x ∈ Q, ∀ t ∈ S, x - t ≠ 0 := fun x hx t ht h =>
    hQg.ne_of_mem hx ht (sub_eq_zero.1 h)
  obtain ⟨BE, hBE⟩ := hD.exists_bound_of_continuousOn
    (((contDiffOn_ckPolyFundamentalSolution (n := n) k).continuousOn).mono
      (by rintro _ ⟨p, hp, rfl⟩; exact hD0 p.1 hp.1 p.2 hp.2))
  obtain ⟨Bg, hBg⟩ := hS.exists_bound_of_continuousOn hg.continuousOn
  have hΨm : AEStronglyMeasurable Ψ (ν.prod volume) := by
    have : Ψ = fun p => M (𝔈 n (ckPolyFundamentalSolution n k (p.1 - p.2))) (𝔈 n (g p.2)) :=
      funext fun p => by simp only [Ψ, M, cliffordMulCoord_apply]
    rw [this]
    exact M.continuous₂.comp_aestronglyMeasurable₂
      ((measurable_ckPolyFundamentalSolution k).comp measurable_sub).aestronglyMeasurable
      (hg.comp continuous_snd).aestronglyMeasurable
  have hQae : ∀ᵐ p ∂(ν.prod (volume : Measure (EuclideanPoint (n + 1)))), p.1 ∈ Q := by
    have hnull : (ν.prod (volume : Measure (EuclideanPoint (n + 1)))) (Qᶜ ×ˢ univ) = 0 := by
      rw [Measure.prod_prod, hν, zero_mul]
    exact (measure_eq_zero_iff_ae_notMem.1 hnull).mono fun p hp => by simpa using hp
  have hΨi : Integrable Ψ (ν.prod volume) := by
    have hI : Integrable ((univ ×ˢ S).indicator fun _ => ‖M‖ * |BE| * |Bg|)
        (ν.prod (volume : Measure (EuclideanPoint (n + 1)))) := by
      refine (integrableOn_const ?_).integrable_indicator (MeasurableSet.univ.prod hS.measurableSet)
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) hS.measure_lt_top.ne
    refine hI.mono' hΨm ?_
    filter_upwards [hQae] with p hp
    by_cases hpS : p.2 ∈ S
    · rw [indicator_of_mem (show p ∈ univ ×ˢ S from ⟨mem_univ _, hpS⟩)]
      have h1 := hBE (p.1 - p.2) ⟨p, ⟨hp, hpS⟩, rfl⟩
      have h2 := hBg p.2 hpS
      calc ‖Ψ p‖ = ‖M (𝔈 n (ckPolyFundamentalSolution n k (p.1 - p.2))) (𝔈 n (g p.2))‖ := by
            simp only [Ψ, M, cliffordMulCoord_apply]
        _ ≤ ‖M‖ * ‖𝔈 n (ckPolyFundamentalSolution n k (p.1 - p.2))‖ * ‖𝔈 n (g p.2)‖ :=
            M.le_opNorm₂ _ _
        _ ≤ ‖M‖ * |BE| * |Bg| := by
            gcongr
            · exact h1.trans (le_abs_self _)
            · exact h2.trans (le_abs_self _)
    · have : g p.2 = 0 := image_eq_zero_of_notMem_tsupport hpS
      rw [show Ψ p = 0 by simp [Ψ, this], norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  set L := cliffordCoordMulLeft c
  have hΦ : ∀ p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1),
      𝔈 n (c * (ckPolyFundamentalSolution n k (p.1 - p.2) * g p.2)) = L (Ψ p) := fun p => by
    simp only [Ψ, L, cliffordCoordMulLeft_apply]
  have hΦi : Integrable (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      𝔈 n (c * (ckPolyFundamentalSolution n k (p.1 - p.2) * g p.2))) (ν.prod volume) :=
    (L.integrable_comp hΨi).congr (.of_forall fun p => (hΦ p).symm)
  refine ⟨hΦi.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hΦi]
  refine integral_congr_ae ?_
  filter_upwards [hΨi.prod_right_ae] with x hx
  rw [← cliffordCoordMulLeft_apply, LinearEquiv.apply_symm_apply,
    ← L.integral_comp_comm hx]
  exact integral_congr_ae (.of_forall fun t => (hΦ (x, t)).symm)

/-- **The direction "if" of [DB80b, Lemma 4.1], p. 208**: let `K` be compact, `U ⊇ K` open, and
`μ` an `A`-valued measure carried by a compact `Q` off `U`; if `μ ∗ E_k = 0` in `U`, then
`∫ dμ(x) f(x) = 0` for all `f ∈ M̃_k(∁K; A)`. -/
theorem ckMeasureIntegralRightCoords_eq_zero_of_eqOn_nhds (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hKU : K ⊆ U) {Q : Set (EuclideanPoint (n + 1))} (hQ : IsCompact Q)
    (hQs : ∀ s, μp s Qᶜ = 0 ∧ μm s Qᶜ = 0) (hQU : Disjoint Q U)
    (h0 : EqOn (ckCauchyTransformRightCoords k μp μm) 0 U)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRegularAtInfinitySet k Kᶜ) :
    ckMeasureIntegralRightCoords μp μm f = 0 := by
  obtain ⟨ψ, hψ, hψK, hψc, hψU⟩ := exists_ckCutoff hK hU hKU
  set K₁ := tsupport fun y => 1 - ψ y
  have hψW : EqOn ψ 0 (tsupport ψ)ᶜ := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hψK₁ : EqOn ψ 1 K₁ᶜ := fun y hy => by
    have := image_eq_zero_of_notMem_tsupport (f := fun y => 1 - ψ y) hy
    change 1 - ψ y = 0 at this
    show ψ y = 1
    linarith
  have hKW : K ⊆ (tsupport ψ)ᶜ := fun x hx hxs => hψK hxs hx
  have hKK₁ : K ⊆ K₁ := fun x hx => subset_tsupport _ (by
    simp [hψW (hKW hx)])
  obtain ⟨hgs, hgc⟩ := contDiff_smul_and_hasCompactSupport hK.isClosed.isOpen_compl hf.1 hf.2.1 hψ
    hψK hψc
  set g := ckPointDirac^[k + 1] fun y => ψ y • f y
  have hgcont : Continuous fun t => 𝔈 n (g t) :=
    continuousOn_univ.1 (contDiffOn_ckPointDirac_iterate (m := 0) (k + 1) isOpen_univ
      (by simpa using hgs.contDiffOn)).continuousOn
  have hgK₁ : tsupport g ⊆ K₁ := by
    refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
    by_contra hyK
    refine hy ?_
    have hyK' : y ∉ K := fun h => hyK (hKK₁ h)
    show (ckPointDirac^[k + 1] fun y => ψ y • f y) y = 0
    rw [ckPointDirac_iterate_smul_eq_of_eqOn_one (isClosed_tsupport _).isOpen_compl
      (fun z hz => hψK₁ hz) hyK]
    exact hf.2.1 hyK'
  have hQg : Disjoint Q (tsupport g) :=
    hQU.mono_right (hgK₁.trans hψU)
  -- the representation outside `K₁`
  have hrep : EqOn f (fun x => (𝔈 n).symm (∫ t, 𝔈 n (ckPolyFundamentalSolution n k (x - t) * g t)))
      Q := fun x hx => by
    apply (𝔈 n).injective
    rw [LinearEquiv.apply_symm_apply]
    exact ckCoords_eq_integral_of_mem_ckRegularAtInfinitySet_compl hK hf hψ
      (isClosed_tsupport ψ).isOpen_compl hKW hψW (HasCompactSupport.isCompact hψc) hψK₁
      (fun h => hQU.ne_of_mem hx (hψU h) rfl)
  rw [ckMeasureIntegralRightCoords_congr μp μm hQs hrep, ckMeasureIntegralRightCoords]
  have hsw := fun s => integral_integral_swap_kernel k hQ (hQs s).1 hgcont hgc hQg
    (euclideanCliffordMonomial n s)
  have hsw' := fun s => integral_integral_swap_kernel k hQ (hQs s).2 hgcont hgc hQg
    (euclideanCliffordMonomial n s)
  simp only [(hsw _).2, (hsw' _).2]
  have hint : ∀ s, Integrable (fun t =>
      (∫ x, 𝔈 n (euclideanCliffordMonomial n s * (ckPolyFundamentalSolution n k (x - t) * g t))
        ∂μp s) - ∫ x, 𝔈 n (euclideanCliffordMonomial n s *
          (ckPolyFundamentalSolution n k (x - t) * g t)) ∂μm s) := fun s => (hsw s).1.sub (hsw' s).1
  rw [Finset.sum_congr rfl fun s _ => (integral_sub (hsw s).1 (hsw' s).1).symm,
    ← integral_finsetSum _ fun s _ => hint s]
  refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
  by_cases ht : t ∈ tsupport g
  · have htU : t ∈ U := hψU (hgK₁ ht)
    set R := cliffordCoordMulRight (g t)
    have hpull : ∀ (ν : Measure (EuclideanPoint (n + 1))) [IsFiniteMeasure ν], ν Qᶜ = 0 → ∀ s,
        ∫ x, 𝔈 n (euclideanCliffordMonomial n s * (ckPolyFundamentalSolution n k (x - t) * g t))
          ∂ν = R (∫ x, 𝔈 n (euclideanCliffordMonomial n s * ckPolyFundamentalSolution n k (x - t))
            ∂ν) := by
      intro ν _ hν s
      have hcont : ContinuousOn (fun x => 𝔈 n (ckPolyFundamentalSolution n k (x - t))) Q :=
        ((contDiffOn_ckPolyFundamentalSolution (n := n) k).continuousOn).comp
          (continuous_id.sub continuous_const).continuousOn fun x hx h =>
            hQg.ne_of_mem hx ht (sub_eq_zero.1 h)
      rw [← R.integral_comp_comm (integrable_monomial_mul_of_continuousOn hQ hν hcont s)]
      simp only [R, cliffordCoordMulRight_apply, mul_assoc]
    simp only [hpull _ (hQs _).1, hpull _ (hQs _).2, ← map_sub, ← map_sum]
    have := h0 htU
    simp only [Pi.zero_apply] at this
    rw [show (∑ s, ((∫ x, 𝔈 n (euclideanCliffordMonomial n s *
        ckPolyFundamentalSolution n k (x - t)) ∂μp s) - ∫ x, 𝔈 n (euclideanCliffordMonomial n s *
        ckPolyFundamentalSolution n k (x - t)) ∂μm s)) =
        ckMeasureIntegralRightCoords μp μm fun x => ckPolyFundamentalSolution n k (x - t) from rfl]
    rw [← (𝔈 n).apply_symm_apply (ckMeasureIntegralRightCoords μp μm _),
      ← ckMeasureIndicatrix, ckMeasureIndicatrix_eq, this, map_zero, smul_zero, map_zero, map_zero]
    rfl
  · have : g t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp [this]

end Lemma41

/-! ## [DB80b, Theorem 4.1] -/

/-- **[DB80b, Theorem 4.1], p. 209**: let `K ⊆ ℝ^{m+1}` be compact and `α ⊆ K` have a point in each
component of `K`. Then `𝓡*(α)` is dense in `M̃_k(∁K; A)` for the topology of uniform compact
convergence: on each compact `L ⊆ ∁K`, `f ∈ M̃_k(∁K; A)` is within `ε` of an element of `𝓡*(α)`. -/
theorem exists_norm_sub_lt_ckRungePoleSpan (hn : 1 ≤ n) (k : ℕ) {K : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) {α : Set (EuclideanPoint (n + 1))} (hαK : α ⊆ K)
    (hα : ∀ κ ∈ K, ∃ a ∈ α, a ∈ connectedComponentIn K κ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckRegularAtInfinitySet k Kᶜ)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLK : Disjoint L K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g ∈ ckRungePoleSpan k α, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := by
  -- a thickening `U` of `K` off `L`, each component of which meets `K`
  obtain ⟨δ, hδ, hδL⟩ := hK.exists_cthickening_subset_open hL.isClosed.isOpen_compl
    (fun x hx hxL => hLK.ne_of_mem hxL hx rfl)
  set U := thickening δ K
  have hUL : Disjoint L U := disjoint_left.2 fun x hxL hxU =>
    hδL (thickening_subset_cthickening δ K hxU) hxL
  have hαL : α ⊆ Lᶜ := fun a ha haL => hLK.ne_of_mem haL (hαK ha) rfl
  refine exists_norm_sub_lt_of_forall_ckMeasure hL (zero_mem_ckRungePoleSpan k α)
    (fun _ h₁ _ h₂ => add_mem_ckRungePoleSpan h₁ h₂) (fun _ h c => mul_const_mem_ckRungePoleSpan h c)
    (fun g hg => continuousOn_of_mem_ckRungeApproximants hn hαL
      ⟨0, zero_mem_ckPolymonogenicSet k univ, g, hg, by simp⟩)
    (hf.1.continuousOn.mono fun x hx hxK => hLK.ne_of_mem hx hxK rfl)
    (fun μp μm hp hm hLs hann => ?_) hε
  refine ckMeasureIntegralRightCoords_eq_zero_of_eqOn_nhds k hK isOpen_thickening
    (self_subset_thickening hδ K) hL hLs hUL (fun x hx => ?_) hf
  -- `μ ∗ E_k = 0` on the component of `U` through `x`, which contains a point of `α`
  obtain ⟨κ, hκK, hxκ⟩ := mem_thickening_iff.1 hx
  have hball : ball κ δ ⊆ connectedComponentIn U κ :=
    (isPreconnected_ball).subset_connectedComponentIn (mem_ball_self hδ)
      (ball_subset_thickening hκK δ)
  have hxC : x ∈ connectedComponentIn U κ := hball (mem_ball.2 hxκ)
  obtain ⟨a, haα, haκ⟩ := hα κ hκK
  have haC : a ∈ connectedComponentIn U κ :=
    connectedComponentIn_mono _ (fun y hy => self_subset_thickening hδ K hy) haκ
  exact eqOn_zero_of_forall_ckRungePoles hn k hL hLs isPreconnected_connectedComponentIn
    (fun y hy hyL => hUL.ne_of_mem hyL (connectedComponentIn_subset _ _ hy) rfl) haC
    (fun h hh => hann h (mem_ckRungePoleSpan_of_mem haα hh)) hxC

end CliffordAnalysis
