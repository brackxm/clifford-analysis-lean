/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.RemovableSingularity
public import CliffordAnalysis.Harmonic.HarmonicConvergence
public import CliffordAnalysis.Harmonic.HarmonicRegularity
public import CliffordAnalysis.Harmonic.Liouville

/-!
# Removable singularities of monogenic functions

For `n ≥ 2`, a `C²` function with `D f = 0` on `Ω ∖ {0}`, `Ω` an open set containing `0`, and
bounded near `0`, becomes `C²` with `D f = 0` on `Ω` once its value at `0` is corrected
(`exists_update_smoothDirac_eqOn_zero_of_bounded`) — the removable singularity theorem
[BDS82, 12.3.9, p. 98] — and so at any point, `D` commuting with translations
(`smoothDirac_comp_add`, `exists_update_smoothDirac_eqOn_zero_of_bounded_at`).

Its coordinates are harmonic on the punctured ball and bounded, so `|x|^{n−2} u(x) → 0` for `n ≥ 3`
and `u(x)/log|x| → 0` for `n = 2`: the singularity is removable for each coordinate
(`exists_harmonicOnNhd_update_of_punctured_pi`, `exists_harmonicOnNhd_update_of_punctured_two_pi`);
so a bounded singularity of a harmonic function is removable, at any point
(`exists_harmonicOnNhd_update_of_bounded`, `exists_harmonicOnNhd_update_of_bounded_at`).
The corrected function has harmonic, hence smooth, coordinates; `D` of it vanishes off `0` and is
continuous at `0`, so it vanishes there too.  With Liouville's theorem, a bounded harmonic or
monogenic function on `ℝⁿ ∖ {0}` is constant (`eq_of_harmonicOnNhd_compl_zero_of_bounded`,
`eq_const_of_smoothDirac_eq_zero_of_bounded_compl`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric InnerProductSpace
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- A function harmonic on a punctured ball and bounded there extends harmonically across the
centre, coordinatewise, `n ≥ 2`. -/
theorem exists_harmonicOnNhd_update_of_bounded (hn : 2 ≤ n) {ι : Type*} [Fintype ι]
    {u : 𝔼 → ι → ℝ} {R M : ℝ} (hu : HarmonicOnNhd u (ball 0 R \ {0}))
    (hM : ∀ x ∈ ball (0 : 𝔼) R \ {0}, ‖u x‖ ≤ M) :
    ∃ c, HarmonicOnNhd (Function.update u 0 c) (ball 0 R) := by
  rcases le_or_gt R 0 with hR | hR
  · exact ⟨0, fun x hx => absurd (mem_ball_zero_iff.1 hx) (not_lt.2 (hR.trans (norm_nonneg x)))⟩
  have hev : ∀ᶠ x in 𝓝[≠] (0 : 𝔼), ‖u x‖ ≤ M := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : 𝔼) hR), self_mem_nhdsWithin]
      with x hx hx0
    exact hM x ⟨hx, hx0⟩
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · refine exists_harmonicOnNhd_update_of_punctured_two_pi hu ?_
    have hlog : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) => (Real.log ‖x‖)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp
        (Real.tendsto_log_nhdsGT_zero.comp (tendsto_norm_nhdsNE_zero (E := EuclideanSpace ℝ (Fin 2))))
    refine squeeze_zero_norm' ?_ (by simpa using hlog.abs.mul_const M)
    filter_upwards [hev] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    exact mul_le_mul_of_nonneg_left hx (inv_nonneg.2 (abs_nonneg _))
  · refine exists_harmonicOnNhd_update_of_punctured_pi h3 hu ?_
    have hpow : Tendsto (fun x : 𝔼 => ‖x‖ ^ (n - 2)) (𝓝[≠] 0) (𝓝 0) := by
      have h : Tendsto (fun x : 𝔼 => ‖x‖ ^ (n - 2)) (𝓝 0) (𝓝 (‖(0 : 𝔼)‖ ^ (n - 2))) :=
        ((continuous_norm.pow (n - 2)).tendsto (0 : 𝔼))
      rw [norm_zero, zero_pow (by omega : n - 2 ≠ 0)] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ (by simpa using hpow.mul_const M)
    filter_upwards [hev] with x hx
    rw [norm_smul, norm_pow, norm_norm]
    exact mul_le_mul_of_nonneg_left hx (by positivity)

/-- A function harmonic on a punctured ball about any point `a` and bounded there extends
harmonically across `a`, coordinatewise, `n ≥ 2`: the previous theorem for `u(a + ·)`. -/
theorem exists_harmonicOnNhd_update_of_bounded_at (hn : 2 ≤ n) {ι : Type*} [Fintype ι]
    {u : 𝔼 → ι → ℝ} {a : 𝔼} {R M : ℝ} (hu : HarmonicOnNhd u (ball a R \ {a}))
    (hM : ∀ x ∈ ball a R \ {a}, ‖u x‖ ≤ M) :
    ∃ c, HarmonicOnNhd (Function.update u a c) (ball a R) := by
  set u' : 𝔼 → ι → ℝ := fun z => u (a + z)
  have hmem : ∀ y ∈ ball (0 : 𝔼) R \ {0}, a + y ∈ ball a R \ {a} := fun y hy =>
    ⟨by simpa [mem_ball, dist_eq_norm] using hy.1, fun h => hy.2 (by simpa using h)⟩
  have hu' : HarmonicOnNhd u' (ball 0 R \ {0}) := fun y hy => by
    simpa [u'] using harmonicAt_comp_add_smul (c := a) (r := 1) (by simpa using hu _ (hmem y hy))
  obtain ⟨c, hc⟩ := exists_harmonicOnNhd_update_of_bounded hn hu' (M := M)
    fun y hy => hM _ (hmem y hy)
  refine ⟨c, fun x hx => ?_⟩
  have hx' : -a + (1 : ℝ) • x ∈ ball (0 : 𝔼) R := by
    simpa [mem_ball, dist_eq_norm, neg_add_eq_sub] using hx
  have h := harmonicAt_comp_add_smul (c := -a) (r := 1) (hc _ hx')
  have heq : (fun z => Function.update u' 0 c (-a + (1 : ℝ) • z)) = Function.update u a c := by
    funext z
    by_cases hz : z = a
    · subst hz; simp
    · have hz' : -a + z ≠ 0 := by
        rw [neg_add_eq_sub]; exact sub_ne_zero.2 hz
      simp [u', Function.update_of_ne hz, Function.update_of_ne hz']
  rwa [heq] at h

/-- **The removable singularity theorem for monogenic functions** [BDS82, 12.3.9, p. 98], `n ≥ 2`:
a `C²` function with `D f = 0` on `Ω ∖ {0}`, `Ω` open and containing `0`, with coordinates bounded on
a punctured neighbourhood of `0`, becomes `C²` with `D f = 0` on `Ω` once its value at `0` is
corrected. -/
theorem exists_update_smoothDirac_eqOn_zero_of_bounded (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanPoint n) ∈ Ω) (hf : CliffordContDiffOn 2 f (Ω \ {0}))
    (hD : Set.EqOn (smoothDirac f) 0 (Ω \ {0})) {R M : ℝ} (hR : 0 < R)
    (hbd : ∀ x, x ≠ 0 → euclideanNorm x < R → ‖cliffordCoordinates f x‖ ≤ M) :
    ∃ a, CliffordContDiffOn 2 (Function.update f 0 a) Ω ∧
      Set.EqOn (smoothDirac (Function.update f 0 a)) 0 Ω := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set e := euclideanSpaceEquiv n
  have hΩ0 : IsOpen (Ω \ {0}) := hΩ.sdiff isClosed_singleton
  have hH : HarmonicOnNhd (cliffordCoordinatesL2 f) (e ⁻¹' (Ω \ {0})) := hf.harmonicOnNhd hΩ0 hD
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 (hΩ.preimage e.continuous) 0 (by simpa using h0)
  set r := min ρ R
  have hr : 0 < r := lt_min hρ hR
  have hrΩ : ball (0 : 𝔼) r ⊆ e ⁻¹' Ω := (ball_subset_ball (min_le_left _ _)).trans hρΩ
  have hne : ∀ y : 𝔼, y ≠ 0 → e y ≠ 0 := fun y hy => by simpa using hy
  have hHr : HarmonicOnNhd (cliffordCoordinatesL2 f) (ball 0 r \ {0}) := fun y hy =>
    hH y ⟨hrΩ hy.1, hne y hy.2⟩
  have hMr : ∀ y ∈ ball (0 : 𝔼) r \ {0}, ‖cliffordCoordinatesL2 f y‖ ≤ M := fun y hy =>
    hbd (e y) (hne y hy.2) (by
      rw [euclideanNorm_euclideanSpaceEquiv]
      exact (mem_ball_zero_iff.1 hy.1).trans_le (min_le_right _ _))
  obtain ⟨a, ha⟩ := exists_update_cliffordCoordinatesL2
    (exists_harmonicOnNhd_update_of_bounded hn hHr hMr)
  set g := Function.update f 0 a
  have hgf : Set.EqOn g f (Ω \ {0}) := fun x hx => Function.update_of_ne hx.2 _ _
  -- the coordinates of `g` are harmonic on `e⁻¹ Ω`
  have hHg : HarmonicOnNhd (cliffordCoordinatesL2 g) (e ⁻¹' Ω) := by
    intro y hy
    by_cases hy0 : y = 0
    · exact ha y (by rw [hy0]; exact mem_ball_self hr)
    · refine (harmonicAt_congr_nhds ?_).1 (hH y ⟨hy, hne y hy0⟩)
      filter_upwards [isOpen_ne.mem_nhds hy0] with z hz
      have hz' : euclideanSpaceEquiv n z ≠ 0 := hne z hz
      simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, g, Function.update_of_ne hz']
  have hsm : ContDiffOn ℝ ∞ (cliffordCoordinates g) Ω := by
    have hcoord : cliffordCoordinates g = cliffordCoordinatesL2 g ∘ e.symm := by
      funext x; simp [cliffordCoordinatesL2, e]
    rw [hcoord]
    have hL2 : ContDiffOn ℝ ∞ (cliffordCoordinatesL2 g) (e ⁻¹' Ω) := fun y hy =>
      (contDiffAt_of_harmonicAt_pi hn (hHg y hy)).contDiffWithinAt
    exact hL2.comp e.symm.contDiff.contDiffOn fun x hx => by simpa using hx
  refine ⟨a, hsm.of_le (by norm_cast), fun x hx => ?_⟩
  by_cases hx0 : x ≠ 0
  · rw [smoothDirac_eqOn_of_eqOn hΩ0 hgf ⟨hx, hx0⟩]
    exact hD ⟨hx, hx0⟩
  push Not at hx0
  subst hx0
  -- at `0`: `D g` is continuous there and vanishes nearby
  set Ψ : EuclideanPoint n → EuclideanCliffordCoordinates n := fun x =>
    ∑ i, cliffordCoordinateMulι i (fderiv ℝ (cliffordCoordinatesL2 g) (e.symm x)
      (e.symm (standardBasisVector i)))
  have hdiff : ∀ x ∈ Ω, DifferentiableAt ℝ (cliffordCoordinates g) x := fun x hx =>
    ((hsm.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
  have hΨ : ∀ x ∈ Ω, euclideanCliffordCoordinateEquiv n (smoothDirac g x) = Ψ x := fun x hx =>
    euclideanCliffordCoordinateEquiv_smoothDirac (hdiff x hx)
  have hcont : ContinuousAt Ψ 0 := by
    have hG : ContDiffAt ℝ ∞ (cliffordCoordinatesL2 g) (e.symm 0) :=
      contDiffAt_of_harmonicAt_pi hn (hHg _ (by simpa using h0))
    have hfd : ContinuousAt (fderiv ℝ (cliffordCoordinatesL2 g)) (e.symm 0) :=
      (hG.fderiv_right (m := 1) (by norm_cast)).continuousAt
    have hfd' : ContinuousAt (fun x => fderiv ℝ (cliffordCoordinatesL2 g) (e.symm x)) 0 :=
      hfd.comp e.symm.continuous.continuousAt
    exact tendsto_finsetSum _ fun i _ =>
      (cliffordCoordinateMulι i).continuous.continuousAt.comp
        (hfd'.clm_apply continuousAt_const)
  have hzero : ∀ᶠ x in 𝓝[≠] (0 : EuclideanPoint n), Ψ x = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds h0), self_mem_nhdsWithin] with x hx hx0
    rw [← hΨ x hx, smoothDirac_eqOn_of_eqOn hΩ0 hgf ⟨hx, hx0⟩, hD ⟨hx, hx0⟩]
    simp
  have hlim : Tendsto Ψ (𝓝[≠] 0) (𝓝 0) := tendsto_const_nhds.congr' (hzero.mono fun _ h => h.symm)
  have hΨ0 : Ψ 0 = 0 := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [hΨ 0 h0, hΨ0]
  simp

/-- **The removable singularity theorem for monogenic functions at any point** [BDS82, 12.3.9],
`n ≥ 2`: the theorem at `0` for `f(· + a)`. -/
theorem exists_update_smoothDirac_eqOn_zero_of_bounded_at (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) {a : EuclideanPoint n} (ha : a ∈ Ω) (hf : CliffordContDiffOn 2 f (Ω \ {a}))
    (hD : Set.EqOn (smoothDirac f) 0 (Ω \ {a})) {R M : ℝ} (hR : 0 < R)
    (hbd : ∀ x, x ≠ a → euclideanNorm (x - a) < R → ‖cliffordCoordinates f x‖ ≤ M) :
    ∃ b, CliffordContDiffOn 2 (Function.update f a b) Ω ∧
      Set.EqOn (smoothDirac (Function.update f a b)) 0 Ω := by
  set f' : EuclideanPoint n → EuclideanCliffordAlgebra n := fun x => f (x + a)
  set Ω' : Set (EuclideanPoint n) := (fun x => x + a) ⁻¹' Ω
  have hcont : Continuous fun x : EuclideanPoint n => x + a := continuous_id.add continuous_const
  have hΩ' : IsOpen Ω' := hΩ.preimage hcont
  have h0 : (0 : EuclideanPoint n) ∈ Ω' := by simpa [Ω'] using ha
  have hmaps : Set.MapsTo (fun x => x + a) (Ω' \ {0}) (Ω \ {a}) := fun x hx =>
    ⟨hx.1, fun h => hx.2 (by simpa using h)⟩
  have hf' : CliffordContDiffOn 2 f' (Ω' \ {0}) := by
    unfold CliffordContDiffOn at hf ⊢
    exact hf.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  have hD' : Set.EqOn (smoothDirac f') 0 (Ω' \ {0}) := fun x hx => by
    rw [smoothDirac_comp_add]; exact hD (hmaps hx)
  obtain ⟨b, hb1, hb2⟩ := exists_update_smoothDirac_eqOn_zero_of_bounded hn hΩ' h0 hf' hD' hR
    (M := M) fun x hx hxR => hbd (x + a) (by simpa using hx) (by simpa using hxR)
  set g' := Function.update f' 0 b
  have hg : Function.update f a b = fun y => g' (y + -a) := by
    funext y
    by_cases hy : y = a
    · subst hy; simp [g']
    · have hy' : y + -a ≠ 0 := fun h => hy (by rw [← sub_eq_add_neg, sub_eq_zero] at h; exact h)
      simp [g', f', Function.update_of_ne hy, Function.update_of_ne hy']
  have hmaps' : Set.MapsTo (fun y => y + -a) Ω Ω' := fun y hy => by simpa [Ω'] using hy
  refine ⟨b, ?_, fun x hx => ?_⟩
  · rw [hg]
    unfold CliffordContDiffOn at hb1 ⊢
    exact hb1.comp (contDiff_id.add contDiff_const).contDiffOn hmaps'
  · rw [hg, smoothDirac_comp_add]
    exact hb2 (hmaps' hx)

/-- **A bounded harmonic function on `ℝⁿ ∖ {0}` is constant**, `n ≥ 2`: the singularity at `0` is
removable, and the bounded extension is constant by Liouville's theorem. -/
theorem eq_of_harmonicOnNhd_compl_zero_of_bounded (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : HarmonicOnNhd u {0}ᶜ) {M : ℝ} (hM : ∀ x, x ≠ 0 → |u x| ≤ M) {x y : 𝔼} (hx : x ≠ 0)
    (hy : y ≠ 0) : u x = u y := by
  set u' : 𝔼 → Unit → ℝ := fun z _ => u z
  have hu' : HarmonicOnNhd u' (ball 0 1 \ {0}) := fun z hz =>
    harmonicAt_pi fun _ => hu z hz.2
  obtain ⟨c, hc⟩ := exists_harmonicOnNhd_update_of_bounded hn hu' (M := M) fun z hz => by
    simpa [u', pi_norm_const] using hM z hz.2
  set v : 𝔼 → ℝ := Function.update u 0 (c ())
  have hv : HarmonicOnNhd v Set.univ := by
    intro z _
    by_cases hz : z = 0
    · have h := (hc z (by rw [hz]; exact mem_ball_self one_pos)).comp_CLM
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Unit => ℝ) ())
      refine (harmonicAt_congr_nhds (Filter.Eventually.of_forall fun w => ?_)).1 h
      by_cases hw : w = 0
      · simp [v, u', hw]
      · simp [v, u', Function.update_of_ne hw]
    · refine (harmonicAt_congr_nhds ?_).1 (hu z hz)
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp [v, Function.update_of_ne hw]
  have hvM : ∀ z, |v z| ≤ max M |c ()| := fun z => by
    by_cases hz : z = 0
    · simp [v, hz]
    · simp only [v, Function.update_of_ne hz]
      exact (hM z hz).trans (le_max_left _ _)
  have h := eq_const_of_harmonicOnNhd_univ hn hv hvM x y
  simpa [v, Function.update_of_ne hx, Function.update_of_ne hy] using h

/-- **A bounded monogenic function on `ℝⁿ ∖ {0}` is constant**, `n ≥ 2`: the singularity at `0` is
removable [BDS82, 12.3.9], and the extension is a bounded entire monogenic function, constant by
Liouville's theorem [BDS82, 12.3.11]. -/
theorem eq_const_of_smoothDirac_eq_zero_of_bounded_compl (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 2 f {0}ᶜ)
    (hD : Set.EqOn (smoothDirac f) 0 {0}ᶜ) {M : ℝ}
    (hM : ∀ x, x ≠ 0 → ‖cliffordCoordinates f x‖ ≤ M) {x y : EuclideanPoint n} (hx : x ≠ 0)
    (hy : y ≠ 0) : f x = f y := by
  obtain ⟨a, hga, hgD⟩ := exists_update_smoothDirac_eqOn_zero_of_bounded hn isOpen_univ
    (Set.mem_univ 0) (by rwa [← Set.compl_eq_univ_sdiff]) (by rwa [← Set.compl_eq_univ_sdiff])
    one_pos (fun z hz _ => hM z hz)
  set g := Function.update f 0 a
  have hg : CliffordContDiff 2 g := by simpa using hga
  have hgD' : smoothDirac g = 0 := funext fun z => hgD (Set.mem_univ z)
  have hgM : ∀ z, ‖cliffordCoordinates g z‖ ≤ max M ‖cliffordCoordinates g 0‖ := fun z => by
    by_cases hz : z = 0
    · rw [hz]; exact le_max_right _ _
    · have : cliffordCoordinates g z = cliffordCoordinates f z := by
        simp [g, cliffordCoordinates_apply, Function.update_of_ne hz]
      rw [this]
      exact (hM z hz).trans (le_max_left _ _)
  have h := eq_const_of_smoothDirac_eq_zero hn hg hgD' hgM x y
  simpa [g, Function.update_of_ne hx, Function.update_of_ne hy] using h

end CliffordAnalysis
