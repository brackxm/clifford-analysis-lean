/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.BoundaryValuePrimitives
public import ClassicalAnalysis.Calculus.PrimitiveGrowth

/-!
# Iterated primitives of monogenic functions of slow growth at `x₀ = 0`

[BDS82, 26.2, proof of (iii) ⇒ (i), pp. 204–205]: if `f` is monogenic in `]0, ε[ × K̊` and
`x₀ᵏ |f(x₀, x)|` is bounded there, then, for some `l₀`, the iterated `x₀`-primitive `f_{l₀}`
(`∂₀^{l₀} f_{l₀} = f`, monogenic) is continuous on `[0, ε[ × K̊`, so that
`f = ∂₀^{l₀} f_{l₀}` has a distributional boundary value.

* `hasDerivAt_ckCoordinates_smoothCKTimeDerivative` — at a point where `F` is smooth, `∂₀ F` is the
  derivative of `x₀ ↦ F(x₀, x)`, in coordinates;
* `exists_continuousOn_iterate_smoothCKTimeDerivative_eqOn` — **the continuity step of 26.2
  (iii) ⇒ (i)**: for `m + 1 ≥ 2`, `U ⊆ ℝ^{m+1}` open and `f` monogenic on `]0, ε[ × U` with
  `x₀ᵏ |f(x₀, x)| ≤ C`, there is `F` monogenic on `]0, ε[ × U` with `∂₀^{2k+1} F = f` whose
  coordinates extend continuously to `[0, ε[ × U`.

The primitive is `exists_smoothCKMonogenicOnNhd_eqOn_iterate` (the source's `f_l`, based at
`x₀ = c`). On `]0, c] × K`, `K ⊆ U` compact, `c ≤ 1`, each integration lowers the exponent of the
bound by `1/2` (`norm_le_add_rpow_of_hasDerivAt`), so after `2k` integrations the primitive of
order `2k` is bounded, and the next one is `G(c, x) − ∫_t^c g(s, x) ds` with `g` bounded, continuous
up to `t = 0` (`continuousOn_sub_intervalIntegral`).

## Deviations from the source

The source bounds `x₀ᵏ |f|` on `]0, ε_K] × K` for each compact interval `K` and concludes for each;
here the bound is assumed on `]0, ε[ × U`, `U` open, and the conclusion is the continuous extension
to `[0, ε[ × U`. The order `2k + 1` of the primitive is explicit (the source's `l₀` is not), and
the model is the library's CK model `ℝ × ℝ^{m+1}`, `m + 1 ≥ 2`. The distributional boundary value
itself (`∂⁺f = ∂₀^{l₀} f_{l₀}(0, ·)` in `𝒟*_{(l)}`) is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-- At a point where the coordinates of `F` are differentiable, `∂₀ F` is, in coordinates, the
derivative of `x₀ ↦ F(x₀, x)`. -/
theorem hasDerivAt_ckCoordinates_smoothCKTimeDerivative
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {t : ℝ} {x : EuclideanPoint n}
    (hF : DifferentiableAt ℝ (ckCoordinates F) (t, x)) :
    HasDerivAt (fun s => ckCoordinates F (s, x)) (ckCoordinates (smoothCKTimeDerivative F) (t, x))
      t := by
  have hd : DifferentiableAt ℝ (fun s => ckCoordinates F (s, x)) t :=
    DifferentiableAt.comp (g := ckCoordinates F) (f := fun s : ℝ => (s, x)) t hF
      (differentiableAt_id.prodMk (differentiableAt_const x))
  convert hd.hasDerivAt using 1
  have hi : ∀ i, DifferentiableAt ℝ (fun s => ckCoordinates F (s, x) i) t :=
    differentiableAt_pi.1 hd
  rw [deriv_pi hi]
  simp [ckCoordinates, smoothCKTimeDerivative]

/-- **The continuity step of [BDS82, 26.2, (iii) ⇒ (i), pp. 204–205]**: for `n + 1 ≥ 2`,
`U ⊆ ℝ^{n+1}` open, `ε > 0` and `f` monogenic on `]0, ε[ × U` with `x₀ᵏ |f(x₀, x)| ≤ C`, there is
`F` monogenic on `]0, ε[ × U` with `∂₀^{2k+1} F = f` whose coordinates extend continuously to
`[0, ε[ × U`. -/
theorem exists_continuousOn_iterate_smoothCKTimeDerivative_eqOn (hn : 2 ≤ n + 1)
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) {ε : ℝ} (hε : 0 < ε)
    {f : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothCKMonogenicOnNhd f (Ioo 0 ε ×ˢ U)) {C : ℝ} {k : ℕ}
    (hC : ∀ p ∈ Ioo 0 ε ×ˢ U, p.1 ^ k * ‖ckCoordinates f p‖ ≤ C) :
    ∃ F : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothCKMonogenicOnNhd F (Ioo 0 ε ×ˢ U) ∧
      EqOn (smoothCKTimeDerivative^[2 * k + 1] F) f (Ioo 0 ε ×ˢ U) ∧
      ∃ G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1),
        ContinuousOn G (Ico 0 ε ×ˢ U) ∧ EqOn G (ckCoordinates F) (Ioo 0 ε ×ˢ U) := by
  set Ω := Ioo 0 ε ×ˢ U with hΩdef
  have hΩ : IsOpen Ω := isOpen_Ioo.prod hU
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min (ε / 2) 1 := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact lt_min (by positivity) one_pos
  have hcε : c < ε := by rw [hcdef]; exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc1 : c ≤ 1 := by rw [hcdef]; exact min_le_right _ _
  have hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc c p.1, (s, p.2) ∈ Ω := by
    intro p hp s hs
    refine ⟨?_, hp.2⟩
    rcases mem_uIcc.1 hs with h | h
    · exact ⟨lt_of_lt_of_le hc0 h.1, lt_of_le_of_lt h.2 hp.1.2⟩
    · exact ⟨lt_of_lt_of_le hp.1.1 h.1, lt_of_le_of_lt h.2 hcε⟩
  obtain ⟨F, hFm, hFf, -⟩ := exists_smoothCKMonogenicOnNhd_eqOn_iterate hn hΩ c hseg hf (2 * k + 1)
  refine ⟨F, hFm, hFf, ?_⟩
  set L := 2 * k + 1 with hL
  set H : ℕ → ℝ × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) :=
    fun i => ckCoordinates (smoothCKTimeDerivative^[i] F) with hHdef
  have hm : ∀ i, SmoothCKMonogenicOnNhd (smoothCKTimeDerivative^[i] F) Ω :=
    hFm.iterate_smoothCKTimeDerivative (by omega) hΩ
  have hcont : ∀ i, ContinuousOn (H i) Ω := fun i p hp =>
    ((hm i p hp).1.continuousAt).continuousWithinAt
  have hder : ∀ i, ∀ p ∈ Ω, HasDerivAt (fun s => H i (s, p.2)) (H (i + 1) p) p.1 := by
    intro i p hp
    have h := hasDerivAt_ckCoordinates_smoothCKTimeDerivative
      ((hm i p hp).1.differentiableAt (by simp))
    simp only [hHdef, Function.iterate_succ_apply']
    exact h
  have hHL : ∀ p ∈ Ω, H L p = ckCoordinates f p := fun p hp => by
    simp only [hHdef]; unfold ckCoordinates; rw [hFf hp]
  -- the bounds on `]0, c] × K`
  have hbounds : ∀ K ⊆ U, IsCompact K → ∀ j, j ≤ 2 * k → ∃ B, 0 ≤ B ∧
      ∀ t ∈ Ioc 0 c, ∀ x ∈ K, ‖H (L - j) (t, x)‖ ≤ B * t ^ (-((k : ℝ) - j / 2)) := by
    intro K hKU hK j
    induction j with
    | zero =>
      intro _
      refine ⟨max C 0, le_max_right _ _, fun t ht x hx => ?_⟩
      have hp : (t, x) ∈ Ω := ⟨⟨ht.1, lt_of_le_of_lt ht.2 hcε⟩, hKU hx⟩
      have htk : 0 < t ^ k := pow_pos ht.1 k
      rw [Nat.sub_zero, hHL _ hp, Nat.cast_zero, zero_div, sub_zero, Real.rpow_neg ht.1.le,
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ htk]
      linarith [hC _ hp, le_max_left C 0, mul_le_mul_of_nonneg_left (le_max_left C 0) htk.le]
    | succ j ih =>
      intro hj
      obtain ⟨B, hB0, hB⟩ := ih (by omega)
      have hsub : ({c} ×ˢ K : Set (ℝ × EuclideanPoint (n + 1))) ⊆ Ω := fun p hp => by
        rw [mem_prod, mem_singleton_iff] at hp
        exact ⟨by rw [hp.1]; exact ⟨hc0, hcε⟩, hKU hp.2⟩
      obtain ⟨B', hB'⟩ := ((isCompact_singleton.prod hK).exists_bound_of_continuousOn
        ((hcont (L - (j + 1))).mono hsub))
      refine ⟨max B' 0 + 2 * B, by positivity, fun t ht x hx => ?_⟩
      have ht0 : 0 < t := ht.1
      have hLj : L - j = (L - (j + 1)) + 1 := by omega
      have hstep := norm_le_add_rpow_of_hasDerivAt (G := fun s => H (L - (j + 1)) (s, x))
        (g := fun s => H (L - j) (s, x)) (a := (k : ℝ) - j / 2) hc1
        (by have : (j : ℝ) + 1 ≤ 2 * k := by exact_mod_cast hj
            linarith) hB0
        (fun s hs => by
          rw [hLj]
          exact hder _ (s, x) ⟨⟨hs.1, lt_trans hs.2 hcε⟩, hKU hx⟩)
        ((hcont _).comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨⟨hs.1, lt_of_le_of_lt hs.2 hcε⟩, hKU hx⟩)
        ((hcont _).comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs => ⟨⟨hs.1, lt_of_le_of_lt hs.2 hcε⟩, hKU hx⟩)
        (fun s hs => hB s hs x hx) ht
      have hexp : -((k : ℝ) - j / 2 - 1 / 2) = -((k : ℝ) - ((j + 1 : ℕ) : ℝ) / 2) := by
        push_cast; ring
      rw [hexp] at hstep
      have hone : 1 ≤ t ^ (-((k : ℝ) - ((j + 1 : ℕ) : ℝ) / 2)) := by
        refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 (ht.2.trans hc1) ?_
        have : ((j + 1 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast hj
        linarith
      have hc' : ‖H (L - (j + 1)) (c, x)‖ ≤ max B' 0 * t ^ (-((k : ℝ) - ((j + 1 : ℕ) : ℝ) / 2)) :=
        ((hB' (c, x) ⟨rfl, hx⟩).trans (le_max_left _ _)).trans
          (le_mul_of_one_le_right (le_max_right _ _) hone)
      linarith
  -- the extension
  set g := H 1 with hgdef
  set G : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun p =>
    if 0 < p.1 then H 0 p else H 0 (c, p.2) - ∫ s in (0 : ℝ)..c, g (s, p.2) with hGdef
  have hH0 : H 0 = ckCoordinates F := rfl
  refine ⟨G, fun p hp => ?_, fun p hp => by simp only [hGdef, hp.1.1, ↓reduceIte, hH0]⟩
  rcases eq_or_lt_of_le hp.1.1 with hp0 | hp0
  · -- at the boundary: compare with the integral formula on `[0, c] × B̄(x, r)`
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU p.2 hp.2
    set V := Metric.closedBall p.2 (r / 2) with hVdef
    have hVU : V ⊆ U := (Metric.closedBall_subset_ball (by linarith)).trans hrU
    have hVc : IsCompact V := isCompact_closedBall _ _
    obtain ⟨B, -, hB⟩ := hbounds V hVU hVc (2 * k) le_rfl
    have hL1 : L - 2 * k = 1 := by omega
    have hgM : ∀ q ∈ Ioc 0 c ×ˢ V, ‖g q‖ ≤ B := fun q hq => by
      have he : -((k : ℝ) - ((2 * k : ℕ) : ℝ) / 2) = 0 := by push_cast; ring
      simpa [hL1, he] using hB q.1 hq.1 q.2 hq.2
    have hsubΩ : Ioc 0 c ×ˢ V ⊆ Ω := fun q hq =>
      ⟨⟨hq.1.1, lt_of_le_of_lt hq.1.2 hcε⟩, hVU hq.2⟩
    have hGc : ContinuousOn (fun x => H 0 (c, x)) V :=
      (hcont 0).comp (continuous_const.prodMk continuous_id).continuousOn
        fun x hx => ⟨⟨hc0, hcε⟩, hVU hx⟩
    have hcontG := continuousOn_sub_intervalIntegral hc0.le ((hcont 1).mono hsubΩ) hgM hGc
    have hpS : p ∈ Icc 0 c ×ˢ V := ⟨⟨hp.1.1, by rw [← hp0]; exact hc0.le⟩,
      Metric.mem_closedBall_self (by linarith)⟩
    have hGeq : EqOn G (fun q => H 0 (c, q.2) - ∫ s in q.1..c, g (s, q.2)) (Icc 0 c ×ˢ V) := by
      intro q hq
      rcases eq_or_lt_of_le hq.1.1 with hq0 | hq0
      · simp only [hGdef, ← hq0, lt_irrefl, ↓reduceIte]
      · simp only [hGdef, hq0, ↓reduceIte]
        refine (sub_intervalIntegral_eq (G := H 0) (g := g) (V := V) ?_ ?_ ((hcont 1).mono hsubΩ)
          ⟨⟨hq0, hq.1.2⟩, hq.2⟩).symm
        · intro x hx t ht
          exact hder 0 (t, x) ⟨⟨ht.1, lt_trans ht.2 hcε⟩, hVU hx⟩
        · intro x hx
          exact (hcont 0).comp (continuous_id.prodMk continuous_const).continuousOn
            fun s hs => ⟨⟨hs.1, lt_of_le_of_lt hs.2 hcε⟩, hVU hx⟩
    have hW : Icc 0 c ×ˢ V ∈ 𝓝[Ico 0 ε ×ˢ U] p := by
      have hopen : IsOpen (Iio c ×ˢ Metric.ball p.2 (r / 2)) := isOpen_Iio.prod Metric.isOpen_ball
      have hmem : p ∈ Iio c ×ˢ Metric.ball p.2 (r / 2) :=
        ⟨by rw [mem_Iio, ← hp0]; exact hc0, Metric.mem_ball_self (by linarith)⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds hmem)] with q hq1 hq2
      exact ⟨⟨hq1.1.1, le_of_lt hq2.1⟩, Metric.ball_subset_closedBall hq2.2⟩
    exact ((hcontG p hpS).congr hGeq (hGeq hpS)).mono_of_mem_nhdsWithin hW
  · -- inside: `G = H 0` near `p`
    have hpΩ : p ∈ Ω := ⟨⟨hp0, hp.1.2⟩, hp.2⟩
    have hev : G =ᶠ[𝓝 p] H 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hp0] with q hq
      simp only [hGdef, hq, ↓reduceIte]
    exact ((hcont 0 p hpΩ).continuousAt (hΩ.mem_nhds hpΩ)).congr hev.symm |>.continuousWithinAt

end CliffordAnalysis
