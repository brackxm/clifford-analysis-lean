/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Primitives of functions growing like a negative power at an endpoint

The analytic step of [BDS82, 26.2, proof of (iii) ⇒ (i), pp. 204–205]: integrating in `x₀` a
function bounded by `C x₀^{−k}` near `x₀ = 0` lowers the exponent, and after enough integrations
the primitive extends continuously to `x₀ = 0`.

* `sub_eq_intervalIntegral_of_hasDerivAt` — the fundamental theorem of calculus on
  `[t, c] ⊆ ]0, c]`;
* `norm_le_add_rpow_of_hasDerivAt` — for `G' = g` on `]0, c[`, `c ≤ 1`, `G`, `g` continuous on
  `]0, c]` and `|g(s)| ≤ C s^{−a}`, `a ≥ 1/2`: `|G(t)| ≤ |G(c)| + 2 C t^{−(a − 1/2)}` on `]0, c]`,
  from `s^{−a} ≤ t^{−(a − 1/2)} s^{−1/2}` for `s ≥ t` and `∫_t^c s^{−1/2} ds ≤ 2`;
* `continuousOn_sub_intervalIntegral` — with a parameter `x ∈ V`: if `g` is continuous on
  `]0, c] × V` and bounded there, `(t, x) ↦ G(c, x) − ∫_t^c g(s, x) ds` is continuous on
  `[0, c] × V` (dominated convergence), and it is `G` on `]0, c] × V`
  (`sub_intervalIntegral_eq`).

## Deviations from the source

The source states the conclusion for the iterated primitives of a monogenic function and does not
estimate the exponents; here the estimates are for arbitrary Banach-valued functions, and the
exponent drops by `1/2` per integration, so that `2k + 1` integrations suffice for the bound
`C x₀^{−k}` (the source's `l₀` is not specified).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set intervalIntegral
open scoped Interval

namespace CliffordAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The fundamental theorem of calculus on `[t, c] ⊆ ]0, c]`. -/
theorem sub_eq_intervalIntegral_of_hasDerivAt {G g : ℝ → E} {c : ℝ}
    (hG : ∀ t ∈ Ioo 0 c, HasDerivAt G (g t) t) (hGc : ContinuousOn G (Ioc 0 c))
    (hgc : ContinuousOn g (Ioc 0 c)) {t : ℝ} (ht : t ∈ Ioc 0 c) :
    G c - G t = ∫ s in t..c, g s := by
  have hsub : Icc t c ⊆ Ioc 0 c := fun s hs => ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2 (hGc.mono hsub)
    (fun s hs => hG s ⟨lt_trans ht.1 hs.1, hs.2⟩) ((hgc.mono hsub).intervalIntegrable_of_Icc ht.2)]

/-- **Integration lowers the exponent by `1/2`**: for `G' = g` on `]0, c[`, `0 < c ≤ 1`, `G`, `g`
continuous on `]0, c]`, `|g(s)| ≤ C s^{−a}` there, `a ≥ 1/2`, `C ≥ 0`:
`|G(t)| ≤ |G(c)| + 2 C t^{−(a − 1/2)}` on `]0, c]`. -/
theorem norm_le_add_rpow_of_hasDerivAt {G g : ℝ → E} {c a C : ℝ} (hc1 : c ≤ 1)
    (ha : 1 / 2 ≤ a) (hC : 0 ≤ C)
    (hG : ∀ t ∈ Ioo 0 c, HasDerivAt G (g t) t) (hGc : ContinuousOn G (Ioc 0 c))
    (hgc : ContinuousOn g (Ioc 0 c)) (hg : ∀ s ∈ Ioc 0 c, ‖g s‖ ≤ C * s ^ (-a))
    {t : ℝ} (ht : t ∈ Ioc 0 c) :
    ‖G t‖ ≤ ‖G c‖ + 2 * C * t ^ (-(a - 1 / 2)) := by
  have ht0 : 0 < t := ht.1
  have hFTC := sub_eq_intervalIntegral_of_hasDerivAt hG hGc hgc ht
  have hbound : ‖∫ s in t..c, g s‖ ≤ ∫ s in t..c, C * t ^ (-(a - 1 / 2)) * s ^ (-(1 / 2 : ℝ)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le ht.2 (Eventually.of_forall fun s hs => ?_)
      ?_
    · have hs0 : 0 < s := lt_trans ht0 hs.1
      refine (hg s ⟨hs0, hs.2⟩).trans ?_
      have h1 : s ^ (-a) = s ^ (-(a - 1 / 2)) * s ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hs0]; congr 1; ring
      have h2 : s ^ (-(a - 1 / 2)) ≤ t ^ (-(a - 1 / 2)) :=
        Real.rpow_le_rpow_of_nonpos ht0 hs.1.le (by linarith)
      rw [h1, ← mul_assoc]
      gcongr
    · exact ContinuousOn.intervalIntegrable_of_Icc ht.2 (continuousOn_const.mul
        (continuousOn_id.rpow_const fun s hs => Or.inl (ne_of_gt (lt_of_lt_of_le ht0 hs.1))))
  have hint : ∫ s in t..c, s ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    rw [integral_rpow (Or.inl (by norm_num)), show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num,
      div_le_iff₀ (by norm_num)]
    have h1 : c ^ (1 / 2 : ℝ) ≤ 1 :=
      Real.rpow_le_one (lt_of_lt_of_le ht0 ht.2).le hc1 (by norm_num)
    have h2 : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht0.le _
    linarith
  have hnn : 0 ≤ C * t ^ (-(a - 1 / 2)) := mul_nonneg hC (Real.rpow_nonneg ht0.le _)
  calc ‖G t‖ = ‖G c - (G c - G t)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖G c‖ + ‖G c - G t‖ := norm_sub_le _ _
    _ ≤ ‖G c‖ + 2 * C * t ^ (-(a - 1 / 2)) := by
        gcongr
        rw [hFTC]
        refine hbound.trans ?_
        rw [intervalIntegral.integral_const_mul]
        linarith [mul_le_mul_of_nonneg_left hint hnn]

variable {X : Type*} [TopologicalSpace X]

/-- On `]0, c] × V`, a function with `∂ₜG = g` is `G(c, x) − ∫_t^c g(s, x) ds`. -/
theorem sub_intervalIntegral_eq {G g : ℝ × X → E} {c : ℝ} {V : Set X}
    (hG : ∀ x ∈ V, ∀ t ∈ Ioo 0 c, HasDerivAt (fun s => G (s, x)) (g (t, x)) t)
    (hGc : ∀ x ∈ V, ContinuousOn (fun s => G (s, x)) (Ioc 0 c))
    (hgc : ContinuousOn g (Ioc 0 c ×ˢ V)) {p : ℝ × X} (hp : p ∈ Ioc 0 c ×ˢ V) :
    G (c, p.2) - ∫ s in p.1..c, g (s, p.2) = G p := by
  have hgx : ContinuousOn (fun s => g (s, p.2)) (Ioc 0 c) :=
    hgc.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hp.2⟩
  rw [← sub_eq_intervalIntegral_of_hasDerivAt (hG p.2 hp.2) (hGc p.2 hp.2) hgx hp.1, sub_sub_cancel]

omit [CompleteSpace E] in
/-- **The primitive extends continuously to the endpoint**: for `g` continuous on `]0, c] × V`
and bounded there, and `x ↦ G(c, x)` continuous on `V`,
`(t, x) ↦ G(c, x) − ∫_t^c g(s, x) ds` is continuous on `[0, c] × V`. -/
theorem continuousOn_sub_intervalIntegral [FirstCountableTopology X] {G g : ℝ × X → E}
    {c M : ℝ} {V : Set X} (hc : 0 ≤ c)
    (hgc : ContinuousOn g (Ioc 0 c ×ˢ V)) (hgM : ∀ p ∈ Ioc 0 c ×ˢ V, ‖g p‖ ≤ M)
    (hGc : ContinuousOn (fun x => G (c, x)) V) :
    ContinuousOn (fun p : ℝ × X => G (c, p.2) - ∫ s in p.1..c, g (s, p.2)) (Icc 0 c ×ˢ V) := by
  intro p₀ hp₀
  refine ContinuousWithinAt.sub ((hGc.comp continuous_snd.continuousOn fun p hp => hp.2) p₀ hp₀)
    ?_
  set S := Icc 0 c ×ˢ V
  set F : ℝ × X → ℝ → E := fun p s => (Ioi p.1).indicator (fun s => g (s, p.2)) s with hFdef
  have hrew : ∀ p ∈ S, ∫ s in p.1..c, g (s, p.2) = ∫ s in (0 : ℝ)..c, F p s := by
    intro p hp
    rw [intervalIntegral.integral_of_le hp.1.2, intervalIntegral.integral_of_le hc, hFdef,
      setIntegral_indicator measurableSet_Ioi]
    have hset : Ioc 0 c ∩ Ioi p.1 = Ioc p.1 c := by
      ext s
      simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lt_of_le_of_lt hp.1.1 h.1, h.2⟩, h.1⟩⟩
    rw [hset]
  have hgx : ∀ x ∈ V, ContinuousOn (fun s => g (s, x)) (Ioc 0 c) := fun x hx =>
    hgc.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hx⟩
  have hI : Ι (0 : ℝ) c = Ioc 0 c := uIoc_of_le hc
  have hcont : ContinuousWithinAt (fun p => ∫ s in (0 : ℝ)..c, F p s) S p₀ := by
    refine intervalIntegral.continuousWithinAt_of_dominated_interval (bound := fun _ => max M 0)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [self_mem_nhdsWithin] with p hp
      rw [hI]
      exact ((hgx p.2 hp.2).aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Ioi
    · filter_upwards [self_mem_nhdsWithin] with p hp
      refine Eventually.of_forall fun s hs => ?_
      rw [hI] at hs
      simp only [hFdef, indicator_apply]
      split_ifs
      · exact (hgM (s, p.2) ⟨hs, hp.2⟩).trans (le_max_left _ _)
      · simp
    · filter_upwards [Measure.ae_ne volume p₀.1] with s hs hsI
      rw [hI] at hsI
      rcases lt_or_gt_of_ne hs with hlt | hgt
      · -- `s < t₀`: eventually `F p s = 0`
        have hev : (fun p : ℝ × X => F p s) =ᶠ[𝓝[S] p₀] fun _ => 0 := by
          filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_fst).mem_nhds
            hlt)] with p hp
          simp only [hFdef, indicator_apply, mem_Ioi, not_lt.2 (le_of_lt hp), ↓reduceIte]
        exact (continuousWithinAt_const.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀))
      · -- `s > t₀`: eventually `F p s = g (s, p.2)`
        have hev : (fun p : ℝ × X => F p s) =ᶠ[𝓝[S] p₀] fun p => g (s, p.2) := by
          filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_fst continuous_const).mem_nhds
            hgt)] with p hp
          simp only [hFdef, indicator_apply, mem_Ioi, hp, ↓reduceIte]
        have hg' : ContinuousWithinAt (fun p : ℝ × X => g (s, p.2)) S p₀ :=
          (hgc.comp (continuous_const.prodMk continuous_snd).continuousOn
            fun p hp => ⟨hsI, hp.2⟩) p₀ hp₀
        exact hg'.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hp₀)
  exact hcont.congr hrew (hrew p₀ hp₀)

end CliffordAnalysis
