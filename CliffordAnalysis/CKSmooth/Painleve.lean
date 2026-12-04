/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Painleve
public import CliffordAnalysis.CKSmooth.Identification
public import CliffordAnalysis.CKSmooth.ComplexPlane

/-!
# Painlevé's theorem in the `(x₀, x)` model

[DSS92, II.0.2.3, Theorem 2, p. 150] states Painlevé's theorem for `(∂₀ + D) F = 0` across the hyperplane `x₀ = 0`
through the one-sided limits `lim_{x₀ → 0±} F(x₀, x)`: if they exist, agree and give a continuous function, `F` is
monogenic. With the limits taken within the domain the theorem holds; with the vertical limits as printed it fails.

* `smoothCKMonogenicOnNhd_of_continuousOn_diff_hyperplane` — `F` continuous on an open `O` and monogenic on
  `O ∖ {x₀ = 0}` is monogenic on `O`, `n ≥ 1`: [BDS82, 10.6] carried through the `e₀` identification
  (`smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification`).
* `smoothCKMonogenicOnNhd_of_tendsto_diff_hyperplane` — the source's theorem with the limits `F(q) → F(p)` for `q → p`
  off the hyperplane: they make `F` continuous (`continuousOn_extendFrom`).
* `exists_tendsto_vertical_not_smoothCKMonogenic` — the vertical limits do not suffice, `n = 1`: `F` read in `ℂ` as
  `w ↦ e^{−1/w⁴}`, `0` at `0`, is monogenic off `0`, its vertical limits on `x₀ = 0` exist, agree with its values
  there and are continuous, but it is unbounded along `x₀ = x₁` and so not the restriction of a function monogenic on
  `ℝ²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Complex

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Painlevé's theorem across `x₀ = 0` in the `(x₀, x)` model**, `n ≥ 1`: `F` with coordinates continuous on an open
`O` and solving `(∂₀ + D) F = 0` on `O ∖ {x₀ = 0}` solves it on `O` — [BDS82, 10.6]
(`smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane`) for `ψ ∘ F ∘ split`. -/
theorem smoothCKMonogenicOnNhd_of_continuousOn_diff_hyperplane (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {O : Set (ℝ × EuclideanPoint n)} (hO : IsOpen O)
    (hF : ContinuousOn (ckCoordinates F) O) (hm : SmoothCKMonogenicOnNhd F (O \ {p | p.1 = 0})) :
    SmoothCKMonogenicOnNhd F O := by
  rw [smoothCKMonogenicOnNhd_iff_smoothMonogenicOnNhd_ckIdentification] at hm ⊢
  have hc : cliffordCoordinates (fun z => ckIdentification n (F (ckPointEquiv n z))) =
      ckIdentificationCoordinates n ∘ ckCoordinates F ∘ ckPointEquiv n := by
    funext z
    simp [ckIdentificationCoordinates, cliffordCoordinates, ckCoordinates]
  refine smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane (by omega)
    (hO.preimage (ckPointEquiv n).continuous) 0 0 ?_ ?_
  · rw [hc]
    exact (ckIdentificationCoordinates n).continuous.comp_continuousOn
      (hF.comp (ckPointEquiv n).continuous.continuousOn fun z hz => hz)
  · convert hm using 1
    ext y
    simp [ckPointEquiv_apply]

/-- **Painlevé's theorem with boundary limits** [DSS92, II.0.2.3, Theorem 2, p. 150], `n ≥ 1`: `F` solving
`(∂₀ + D) F = 0` on `O ∖ {x₀ = 0}`, `O` open, with `F(q) → F(p)` as `q → p` within `O ∖ {x₀ = 0}` at each `p ∈ O` on
the hyperplane, solves it on `O`. The limits make `F` continuous on `O`, `O ∖ {x₀ = 0}` being dense in `O`
(`continuousOn_extendFrom`), and then `smoothCKMonogenicOnNhd_of_continuousOn_diff_hyperplane`. -/
theorem smoothCKMonogenicOnNhd_of_tendsto_diff_hyperplane (hn : 1 ≤ n)
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} {O : Set (ℝ × EuclideanPoint n)} (hO : IsOpen O)
    (hm : SmoothCKMonogenicOnNhd F (O \ {p | p.1 = 0}))
    (hlim : ∀ p ∈ O, p.1 = 0 →
      Tendsto (ckCoordinates F) (𝓝[O \ {p | p.1 = 0}] p) (𝓝 (ckCoordinates F p))) :
    SmoothCKMonogenicOnNhd F O := by
  have hcl : O ⊆ closure (O \ {p : ℝ × EuclideanPoint n | p.1 = 0}) := by
    intro p hp
    by_cases hp0 : p.1 = 0
    · rw [mem_closure_iff_nhds]
      intro V hV
      have ht : Tendsto (fun t : ℝ => p + (t, (0 : EuclideanPoint n))) (𝓝[≠] 0) (𝓝 p) := by
        have : Tendsto (fun t : ℝ => p + (t, (0 : EuclideanPoint n))) (𝓝 0) (𝓝 (p + (0, 0))) :=
          (continuous_const.add (continuous_id.prodMk continuous_const)).tendsto 0
        have h2 := this.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
        rwa [show p + ((0 : ℝ), (0 : EuclideanPoint n)) = p by simp] at h2
      obtain ⟨t, ⟨htV, htO⟩, ht0⟩ :=
        ((ht.eventually (inter_mem hV (hO.mem_nhds hp))).and self_mem_nhdsWithin).exists
      exact ⟨_, htV, htO, by simpa [hp0] using ht0⟩
    · exact subset_closure ⟨hp, hp0⟩
  have hext : ∀ p ∈ O, Tendsto (ckCoordinates F) (𝓝[O \ {p | p.1 = 0}] p) (𝓝 (ckCoordinates F p)) := by
    intro p hp
    by_cases hp0 : p.1 = 0
    · exact hlim p hp hp0
    · exact (hm p ⟨hp, hp0⟩).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hcont : ContinuousOn (ckCoordinates F) O :=
    (continuousOn_extendFrom hcl fun p hp => ⟨_, hext p hp⟩).congr fun p hp =>
      (extendFrom_eq (hcl hp) (hext p hp)).symm
  exact smoothCKMonogenicOnNhd_of_continuousOn_diff_hyperplane hn hO hcont hm

/-- `e^{−1/r⁴} → 0` as `r → 0`, `r ≠ 0`. -/
theorem tendsto_exp_neg_inv_pow_four :
    Tendsto (fun r : ℝ => Real.exp (-(r ^ 4)⁻¹)) (𝓝[≠] 0) (𝓝 0) := by
  have h4 : Tendsto (fun r : ℝ => r ^ 4) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using ((continuous_pow 4).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Even.pow_pos (by decide) hr
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp h4))

/-- **The vertical limits do not suffice** [DSS92, II.0.2.3, Theorem 2, p. 150], `n = 1`: `F`, read in `ℂ` as
`w ↦ e^{−1/w⁴}` and `0` at `0`, solves `(∂₀ + e₁ ∂₁) F = 0` off `x₀ = 0` (indeed off `0`); for every `x` the limit of
`F(t, x)` as `t → 0`, `t ≠ 0`, is `F(0, x)`, and `x ↦ F(0, x)` is continuous; yet no `G` solving the equation on all of
`ℝ²` agrees with `F` off `x₀ = 0`, since `F(r, r) = e^{1/(4r⁴)}` is unbounded as `r → 0`. -/
theorem exists_tendsto_vertical_not_smoothCKMonogenic :
    ∃ F : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1,
      SmoothCKMonogenicOnNhd F {p | p.1 ≠ 0} ∧
      (∀ x, Tendsto (fun t => ckCoordinates F (t, x)) (𝓝[≠] 0) (𝓝 (ckCoordinates F (0, x)))) ∧
      Continuous (fun x => ckCoordinates F (0, x)) ∧
      ¬ ∃ G : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1,
        SmoothCKMonogenicOnNhd G univ ∧ ∀ p : ℝ × EuclideanPoint 1, p.1 ≠ 0 → G p = F p := by
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => if w = 0 then 0 else cexp (-(w ^ 4)⁻¹) := ⟨_, rfl⟩
  set L : ℂ →L[ℝ] EuclideanCliffordCoordinates 1 := LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv 1).toLinearMap ∘ₗ cliffordComplexEquiv.symm.toLinearEquiv.toLinearMap)
  set F : ℝ × EuclideanPoint 1 → EuclideanCliffordAlgebra 1 :=
    fun p => cliffordComplexEquiv.symm (g (ckToComplex p))
  have hFL : ∀ p, ckCoordinates F p = L (g (ckToComplex p)) := fun p => rfl
  have hhom : ∀ p, cliffordComplexCoord (ckCoordinates F p) = g (ckToComplex p) := fun p => by
    simp only [ckCoordinates, cliffordComplexCoord_apply, F]
    exact cliffordComplexEquiv.apply_symm_apply _
  have hCK : ∀ p : ℝ × EuclideanPoint 1, complexToCK (ckToComplex p) = p := fun p => by
    refine Prod.ext (by simp [ckToComplex]) (funext fun i => ?_)
    fin_cases i
    simp [ckToComplex]
  have hz : ∀ p : ℝ × EuclideanPoint 1, ckToComplex p = 0 ↔ p = 0 := fun p =>
    ⟨fun h => by rw [← hCK p, h, map_zero], fun h => by rw [h, map_zero]⟩
  -- `g` off `0`
  have hgc : ∀ w : ℂ, w ≠ 0 → ContDiffAt ℂ (⊤ : ℕ∞) (fun w : ℂ => cexp (-(w ^ 4)⁻¹)) w := fun w hw =>
    Complex.contDiff_exp.contDiffAt.comp w ((contDiffAt_id.pow 4).inv (pow_ne_zero 4 hw)).neg
  have hgev : ∀ w : ℂ, w ≠ 0 → g =ᶠ[𝓝 w] fun w : ℂ => cexp (-(w ^ 4)⁻¹) := fun w hw => by
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv
    simp [hg, hv]
  have hcoord : ∀ p : ℝ × EuclideanPoint 1, p ≠ 0 → ContDiffAt ℝ (⊤ : ℕ∞) (ckCoordinates F) p := fun p hp => by
    have hw : ckToComplex p ≠ 0 := fun h => hp ((hz p).1 h)
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) g (ckToComplex p) :=
      ((hgc _ hw).restrict_scalars ℝ).congr_of_eventuallyEq (hgev _ hw)
    exact (L.contDiff.contDiffAt.comp p (h1.comp p ckToComplex.contDiff.contDiffAt)).congr_of_eventuallyEq
      (Eventually.of_forall hFL)
  have hmono : ∀ p : ℝ × EuclideanPoint 1, p ≠ 0 → SmoothCKMonogenicAt F p := fun p hp => by
    have hw : ckToComplex p ≠ 0 := fun h => hp ((hz p).1 h)
    refine ⟨hcoord p hp, ?_⟩
    have h := smoothCKDirac_eq_zero_of_differentiableAt (g := g)
      (((hgc _ hw).differentiableAt (by simp)).congr_of_eventuallyEq (hgev _ hw))
    rwa [hCK] at h
  -- the size of `g` on the real and imaginary axes
  have hgreal : ∀ q : ℂ, ∀ r : ℝ, r ≠ 0 → q ^ 4 = ((r ^ 4 : ℝ) : ℂ) → ‖g q‖ = Real.exp (-(r ^ 4)⁻¹) := by
    intro q r hr hq
    have hq0 : q ≠ 0 := fun h => by
      rw [h, zero_pow (by norm_num)] at hq
      have : (r ^ 4 : ℝ) = 0 := by exact_mod_cast hq.symm
      exact hr (pow_eq_zero_iff (by norm_num) |>.1 this)
    rw [hg]
    simp only [hq0, ↓reduceIte, hq]
    rw [show -((((r ^ 4 : ℝ)) : ℂ))⁻¹ = ((-(r ^ 4)⁻¹ : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hbound : ∀ q : ℂ, ‖L (g q)‖ ≤ ‖L‖ * ‖g q‖ := fun q => L.le_opNorm _
  have hx0 : ∀ x : EuclideanPoint 1, x = 0 ↔ x 0 = 0 := fun x =>
    ⟨fun h => by simp [h], fun h => funext fun i => by fin_cases i; simpa using h⟩
  have hF0 : ckCoordinates F 0 = 0 := by rw [hFL, map_zero, hg]; simp
  refine ⟨F, fun p hp => hmono p fun h => hp (by simp [h]), fun x => ?_, ?_, ?_⟩
  · -- the vertical limits
    by_cases hx : x = 0
    · subst hx
      have h0 : (0, (0 : EuclideanPoint 1)) = (0 : ℝ × EuclideanPoint 1) := rfl
      rw [h0, hF0]
      refine squeeze_zero_norm' ?_ (by simpa using tendsto_exp_neg_inv_pow_four.const_mul ‖L‖)
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hFL]
      refine (hbound _).trans (le_of_eq ?_)
      rw [hgreal _ t ht (by simp [ckToComplex])]
    · have hp : ((0 : ℝ), x) ≠ 0 := fun h => hx (congrArg Prod.snd h)
      exact ((hcoord _ hp).continuousAt.tendsto.comp
        ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) ((0 : ℝ), x) rfl)).mono_left
        nhdsWithin_le_nhds
  · -- the boundary values are continuous
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x = 0
    · subst hx
      rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
      have h0 : ((0 : ℝ), (0 : EuclideanPoint 1)) = (0 : ℝ × EuclideanPoint 1) := rfl
      rw [h0, hF0]
      have hcomp : Tendsto (fun y : EuclideanPoint 1 => y 0) (𝓝[≠] 0) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact ((continuous_apply 0).tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact fun h => hy ((hx0 y).2 h)
      refine squeeze_zero_norm' ?_
        (by simpa using (tendsto_exp_neg_inv_pow_four.comp hcomp).const_mul ‖L‖)
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : y 0 ≠ 0 := fun h => hy ((hx0 y).2 h)
      rw [hFL]
      refine (hbound _).trans (le_of_eq ?_)
      rw [hgreal _ (y 0) hy0 (by simp [ckToComplex, mul_pow, I_pow_four])]
    · have hp : ((0 : ℝ), x) ≠ 0 := fun h => hx (congrArg Prod.snd h)
      exact (hcoord _ hp).continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  · -- no monogenic extension
    rintro ⟨G, hG, hGF⟩
    have hGc : ContinuousAt (ckCoordinates G) 0 := (hG 0 (mem_univ _)).1.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hGc 1 one_pos
    set C := ‖ckCoordinates G 0‖ + 1
    set K := ‖cliffordComplexCoord‖ * C + 1
    have hK : 0 < K := by positivity
    set r := min (δ / 2) (min (1 / 2) (1 / (4 * (K + 1))))
    have hr : 0 < r := by positivity
    have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hr1 : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hrK : r ≤ 1 / (4 * (K + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    set p : ℝ × EuclideanPoint 1 := (r, fun _ => r)
    have hpd : dist p 0 < δ := by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · show dist r 0 < δ
        rw [Real.dist_eq, sub_zero, abs_of_pos hr]; exact hrδ
      · show dist (fun _ : Fin 1 => r) 0 < δ
        rw [dist_zero_right]
        exact lt_of_le_of_lt (pi_norm_le_iff_of_nonneg hr.le |>.2 fun _ => by simp [abs_of_pos hr]) hrδ
    have hGp : ‖ckCoordinates G p‖ < C := by
      have h := hball hpd
      rw [dist_eq_norm] at h
      have := norm_le_norm_add_norm_sub' (ckCoordinates G p) (ckCoordinates G 0)
      simp only [C]
      linarith [norm_sub_rev (ckCoordinates G p) (ckCoordinates G 0)]
    have hGFp : ckCoordinates G p = ckCoordinates F p := by
      simp only [ckCoordinates]; rw [hGF p hr.ne']
    -- `g` at `r (1 + i)`
    have hw : ckToComplex p = r * (1 + I) := by simp [ckToComplex, p]; ring
    have hw4 : (r * (1 + I)) ^ 4 = ((-(4 * r ^ 4) : ℝ) : ℂ) := by
      push_cast
      have : (1 + I) ^ 4 = -4 := by
        have h2 : (1 + I) ^ 2 = 2 * I := by ring_nf; rw [I_sq]; ring
        rw [show (1 + I) ^ 4 = ((1 + I) ^ 2) ^ 2 by ring, h2]; ring_nf; rw [I_sq]; ring
      rw [mul_pow, this]; ring
    have hgp : ‖g (ckToComplex p)‖ = Real.exp ((4 * r ^ 4)⁻¹) := by
      have hne : r * (1 + I) ≠ 0 := mul_ne_zero (by exact_mod_cast hr.ne') (by
        intro h; have := congrArg Complex.re h; simp at this)
      rw [hw, hg]
      simp only [hne, ↓reduceIte, hw4]
      rw [show -((((-(4 * r ^ 4)) : ℝ)) : ℂ)⁻¹ = (((4 * r ^ 4)⁻¹ : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
        norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hle : ‖g (ckToComplex p)‖ ≤ ‖cliffordComplexCoord‖ * ‖ckCoordinates G p‖ := by
      rw [hGFp, ← hhom]; exact cliffordComplexCoord.le_opNorm _
    have hlt : Real.exp ((4 * r ^ 4)⁻¹) < K := by
      rw [← hgp]
      calc ‖g (ckToComplex p)‖ ≤ ‖cliffordComplexCoord‖ * ‖ckCoordinates G p‖ := hle
        _ ≤ ‖cliffordComplexCoord‖ * C := mul_le_mul_of_nonneg_left hGp.le (norm_nonneg _)
        _ < K := by simp only [K]; linarith
    have hr4 : 4 * r ^ 4 ≤ 1 / (K + 1) := by
      have h1 : r ^ 4 ≤ r := by
        calc r ^ 4 ≤ r ^ 1 := pow_le_pow_of_le_one hr.le (by linarith) (by norm_num)
          _ = r := pow_one r
      have h2 : 4 * r ≤ 1 / (K + 1) := by
        rw [le_div_iff₀ (by positivity)] at hrK ⊢
        nlinarith
      linarith
    have hinv : K + 1 ≤ (4 * r ^ 4)⁻¹ := by
      rw [le_inv_comm₀ (by positivity) (by positivity), ← one_div]; exact hr4
    linarith [Real.add_one_le_exp ((4 * r ^ 4)⁻¹)]

end CliffordAnalysis
