/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.LaplaceConverse
public import CliffordAnalysis.Transform.FourierSchwartzContinuity

/-!
# The converse of the Laplace estimates: the jump is rapidly decreasing

[BDS82, 31.5, pp. 255–256; 5.1, p. 32]. Let `f` be left monogenic in `ℝ^{n+1} ∖ {x₀ = 0}` and
`R > 0` such that for every `0 < ε < R` and all multi-indices `β ∈ ℕⁿ`, `α ∈ ℕ^{n+1}`

`|x^β ∂^α f(x)| ≤ C e^{(ε − R)|x₀|}`.

Then the `u` of `Transform/LaplaceConverse.lean`, vanishing in `B̄(0, R)` with
`f = L₊u` on `x₀ > 0` and `f = L₋u` on `x₀ < 0`, lies in `S_(r)(ℝⁿ; A)` (`IsRapidlyDecreasing`),
and so do `P₊u` and `P₋u` (`exists_isRapidlyDecreasing_eq_cliffordLaplace_of_monogenic`): the
lemma as stated in the source. Moreover the boundary values `f(x⃗ ± 0) = lim_{x₀ → 0±} f(x₀, x⃗)`
exist pointwise, are rapidly decreasing, and `u = F⁻¹[f(· + 0) − f(· − 0)]`
(`exists_boundaryValues_eq_cliffordLaplace_of_monogenic`), the source's
`φ = [f(x⃗ + 0) − f(x⃗ − 0)]F` in the library's normalization of the left transform, with
`f(· + 0) = F(P₊u)` and `f(· − 0) = −F(P₋u)`.

## The argument

On `x₀ > 0`, `F⁻¹(f(x₀, ·)) = e^{−|t| x₀} P₊u`. The slices `f(x₀, ·)` have every seminorm
`sup |x^β ∂^α f(x₀, x)|` bounded uniformly in `x₀ > 0` by the hypothesis, so by the continuity of
`F⁻¹` on `S_(r)(ℝⁿ; A)` for the seminorms of 5.2 (`isSeminormBounded_boundaryFourierInv`,
`Transform/FourierSchwartzContinuity.lean`) every `|t^β ∂^α (e^{−|t| x₀} P₊u)(t)|` is bounded
uniformly in `x₀ > 0` (`exists_prod_abs_mul_norm_coordPartialWord_boundaryFourierInv_le`). As
`P₊u` vanishes near the origin, `(x₀, t) ↦ e^{−|t| x₀} P₊u(t)` is smooth on all of `ℝ × ℝⁿ`
(`contDiff_exp_neg_euclideanNorm_mul_smul`), so its `t`-derivatives are continuous in `x₀` up to
`x₀ = 0`, and the bounds pass to `P₊u` (`isRapidlyDecreasing_of_damped`,
`isRapidlyDecreasing_of_boundaryFourierInv_slice`). Likewise `−P₋u` on `x₀ < 0` by the reflection
`x₀ ↦ −x₀`, and `u = P₊u + P₋u`. The boundary values: `f(x₀, ·) = F(e^{−|t| x₀} P₊u)` on
`x₀ > 0`, which tends to `F(P₊u)` by dominated convergence (`tendsto_boundaryFourier_damped`);
`F(P₊u) + F(P₋u) = Fu` and `F⁻¹F = id` on `S_(r)(ℝⁿ; A)` give the jump.

Not the source's proof, which first takes the boundary values `f(x⃗ ± 0)` in `S_(r)` and defines
`φ` by them: here `u` comes first (from the equations in `x₀` on the Fourier side) and the
boundary values are identified afterwards, only as pointwise limits (not as limits in the
seminorms of `S_(r)`). The source states the lemma for right monogenic `f` and `φL⁻¹`; here the
left monogenic counterpart, with `u` on the right.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n

/-! ## From the damped functions to the boundary datum -/

/-- `(x₀, t) ↦ e^{−|t| x₀} w(t)` is smooth on `ℝ × ℝⁿ` for `w` smooth and vanishing near the
origin. -/
theorem contDiff_exp_neg_euclideanNorm_mul_smul
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : ContDiff ℝ ∞ w)
    (h0 : (0 : EuclideanPoint n) ∉ tsupport w) :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanPoint n =>
      Real.exp (-(euclideanNorm p.2 * p.1)) • w p.2 := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.2 = 0
  · refine (contDiffAt_const (c := (0 : EuclideanCliffordCoordinates n))).congr_of_eventuallyEq ?_
    have hU : (tsupport w)ᶜ ∈ 𝓝 p.2 := (isClosed_tsupport w).isOpen_compl.mem_nhds (hp ▸ h0)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds hU] with q hq
    rw [image_eq_zero_of_notMem_tsupport hq, smul_zero]
  · have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanPoint n => euclideanNorm q.2) p :=
      (contDiffAt_euclideanNorm hp).comp p contDiffAt_snd
    exact ((h1.mul contDiffAt_fst).neg.exp).smul ((hw.comp contDiff_snd).contDiffAt)

@[deprecated (since := "2026-11-18")] alias contDiff_exp_neg_euclideanAbs_mul_smul :=
  contDiff_exp_neg_euclideanNorm_mul_smul

/-- **From the damped functions to the boundary datum**: let `w` vanish in `B̄(0, R)`, `R > 0`,
with `e^{−|t| x₀} w` rapidly decreasing for every `x₀ > 0` and the bounds
`|t^β ∂^α (e^{−|t| x₀} w)(t)| ≤ K` uniform in `x₀ > 0`. Then `w` is rapidly decreasing, letting
`x₀ → 0+`: `(x₀, t) ↦ e^{−|t| x₀} w(t)` is smooth on `ℝ × ℝⁿ`, so its derivatives in `t` are
continuous in `x₀` up to `x₀ = 0`. -/
theorem isRapidlyDecreasing_of_damped {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    {R : ℝ} (hR0 : 0 < R) (hw0 : ∀ t, euclideanNorm t ≤ R → w t = 0)
    (hrd : ∀ y, 0 < y → IsRapidlyDecreasing fun t => Real.exp (-(euclideanNorm t * y)) • w t)
    (hK : ∀ A L : List (Fin n), ∃ K, ∀ y, 0 < y → ∀ t, (L.map fun j => |t j|).prod *
      ‖coordPartialWord A (fun t => Real.exp (-(euclideanNorm t * y)) • w t) t‖ ≤ K) :
    IsRapidlyDecreasing w := by
  have hws : ContDiff ℝ ∞ w := by
    have h := contDiff_exp_euclideanNorm_smul (hrd 1 one_pos).1 hR0 fun t ht => by
      simp [hw0 t ht]
    convert h using 1
    funext t
    rw [smul_smul, ← Real.exp_add, mul_one, add_neg_cancel, Real.exp_zero, one_smul]
  have hΦ := contDiff_exp_neg_euclideanNorm_mul_smul hws (zero_notMem_tsupport_of_le hR0 hw0)
  set Φ := fun p : ℝ × EuclideanPoint n => Real.exp (-(euclideanNorm p.2 * p.1)) • w p.2
  have h0 : (fun t => Φ (0, t)) = w := by funext t; simp [Φ]
  refine ⟨hws, fun A L => ?_⟩
  obtain ⟨K, hK⟩ := hK A L
  refine ⟨K, fun t => ?_⟩
  have hc : Continuous fun y : ℝ =>
      (L.map fun j => |t j|).prod * ‖ckCoordPartialWord (A.map some) Φ (y, t)‖ :=
    continuous_const.mul ((contDiff_ckCoordPartialWord hΦ _).continuous.comp
      (continuous_id.prodMk continuous_const)).norm
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hl : (L.map fun j => |t j|).prod * ‖ckCoordPartialWord (A.map some) Φ (0, t)‖ =
      (L.map fun j => |t j|).prod * ‖coordPartialWord A w t‖ := by
    rw [← h0, coordPartialWord_slice hΦ 0 A]
  rw [← hl]
  refine le_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy => ?_)
  have h := hK y hy t
  rwa [show (fun t => Real.exp (-(euclideanNorm t * y)) • w t) = fun t => Φ (y, t) from rfl,
    coordPartialWord_slice hΦ y A] at h

/-- **Uniform bounds pass through `F⁻¹`**: for a family `v_y`, `y > 0`, of rapidly decreasing
functions with every `|x^β ∂^α v_y(x)|` bounded uniformly in `y`, every `|t^β ∂^α F⁻¹v_y(t)|` is
bounded uniformly in `y`; by the continuity of `F⁻¹` for the seminorms of [BDS82, 5.2, p. 32]
(`isSeminormBounded_boundaryFourierInv`). -/
theorem exists_prod_abs_mul_norm_coordPartialWord_boundaryFourierInv_le
    {v : ℝ → EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hv : ∀ y, 0 < y → IsRapidlyDecreasing (v y))
    (hK : ∀ A L : List (Fin n), ∃ K, ∀ y, 0 < y → ∀ x,
      (L.map fun j => |x j|).prod * ‖coordPartialWord A (v y) x‖ ≤ K)
    (A L : List (Fin n)) : ∃ K, ∀ y, 0 < y → ∀ t,
      (L.map fun j => |t j|).prod * ‖coordPartialWord A (boundaryFourierInv (v y)) t‖ ≤ K := by
  obtain ⟨P, C, hC, h⟩ := (isSeminormBounded_boundaryFourierInv (n := n)).2 A L
  choose K hK using fun q : List (Fin n) × List (Fin n) => hK q.1 q.2
  refine ⟨C * (P.map fun q => |K q|).sum, fun y hy t => ?_⟩
  have hs : monomialSeminormSum P (v y) ≤ (P.map fun q => |K q|).sum :=
    List.sum_le_sum fun q _ => monomialSeminorm_le (abs_nonneg _) fun x =>
      (hK q y hy x).trans (le_abs_self _)
  calc (L.map fun j => |t j|).prod * ‖coordPartialWord A (boundaryFourierInv (v y)) t‖
      ≤ monomialSeminorm A L (boundaryFourierInv (v y)) :=
        (hv y hy).boundaryFourierInv.le_monomialSeminorm A L t
    _ ≤ C * monomialSeminormSum P (v y) := h _ (hv y hy)
    _ ≤ _ := mul_le_mul_of_nonneg_left hs hC

@[deprecated (since := "2026-11-18")]
alias exists_prod_abs_mul_norm_iterLineDeriv_boundaryFourierInv_le :=
  exists_prod_abs_mul_norm_coordPartialWord_boundaryFourierInv_le

/-- **The boundary datum is rapidly decreasing**: let `G` be smooth on `x₀ > 0` with every
`|x^β ∂^α G(x)|` bounded there, and `F⁻¹(G(x₀, ·))(t) = e^{−|t| x₀} w(t)` for every `x₀ > 0`, `w`
vanishing in `B̄(0, R)`, `R > 0`. Then `w ∈ S_(r)(ℝⁿ; A)` [BDS82, 5.1, p. 32]. -/
theorem isRapidlyDecreasing_of_boundaryFourierInv_slice
    {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1})
    (hb : ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C, ∀ p : ℝ × EuclideanPoint n,
      0 < p.1 → (L.map fun j => |p.2 j|).prod * ‖ckCoordPartialWord A G p‖ ≤ C)
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} {R : ℝ} (hR0 : 0 < R)
    (hw0 : ∀ t, euclideanNorm t ≤ R → w t = 0)
    (hslice : ∀ y, 0 < y → boundaryFourierInv (fun x => G (y, x)) =
      fun t => Real.exp (-(euclideanNorm t * y)) • w t) :
    IsRapidlyDecreasing w := by
  have hK : ∀ A L : List (Fin n), ∃ K, ∀ y, 0 < y → ∀ x,
      (L.map fun j => |x j|).prod * ‖coordPartialWord A (fun x => G (y, x)) x‖ ≤ K :=
    fun A L => (hb (A.map some) L).imp fun C hC y hy x => by
      rw [coordPartialWord_slice_of_pos hG hy A]
      exact hC (y, x) hy
  have hv : ∀ y, 0 < y → IsRapidlyDecreasing fun x => G (y, x) := fun y hy =>
    ⟨contDiff_slice_of_pos hG hy, fun A L => (hK A L).imp fun K hK x => hK y hy x⟩
  refine isRapidlyDecreasing_of_damped hR0 hw0 (fun y hy => ?_) fun A L => ?_
  · rw [← hslice y hy]
    exact (hv y hy).boundaryFourierInv
  · obtain ⟨K, hK'⟩ := exists_prod_abs_mul_norm_coordPartialWord_boundaryFourierInv_le
      (v := fun y x => G (y, x)) hv hK A L
    refine ⟨K, fun y hy t => ?_⟩
    have h := hK' y hy t
    rwa [hslice y hy] at h

/-! ## Lemma 31.5 with `u ∈ S_(r)(ℝⁿ; A)` -/

/-- **Lemma [BDS82, 31.5, pp. 255–256]**, with `u ∈ S_(r)(ℝⁿ; A)`: let `f` be left monogenic in
`ℝ^{n+1} ∖ {x₀ = 0}` with, for some `R > 0`, every `0 < ε < R` and all multi-indices `β ∈ ℕⁿ`,
`α ∈ ℕ^{n+1}`, `|x^β ∂^α f(x)| ≤ C e^{(ε − R)|x₀|}`. Then there is a rapidly decreasing `u`
[BDS82, 5.1, p. 32] vanishing in `B̄(0, R)` such that

`f = L₊u` on `x₀ > 0` and `f = L₋u` on `x₀ < 0`,

the left monogenic counterparts of the source's `f = φL⁻¹`, with
`F⁻¹(f(x₀, ·)) = e^{−|t| x₀} P₊u` on `x₀ > 0` and `F⁻¹(f(x₀, ·)) = −e^{|t| x₀} P₋u` on `x₀ < 0`;
`P₊u` and `P₋u` are rapidly decreasing as well. -/
theorem exists_isRapidlyDecreasing_eq_cliffordLaplace_of_monogenic
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f {p | p.1 ≠ 0}) {R : ℝ} (hR0 : 0 < R)
    (hgrowth : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → (L.map fun j => |p.2 j|).prod *
        ‖ckCoordPartialWord A (ckCoordinates f) p‖ ≤ C * Real.exp ((ε - R) * |p.1|)) :
    ∃ u : EuclideanPoint n → EuclideanCliffordCoordinates n, IsRapidlyDecreasing u ∧
      IsRapidlyDecreasing (orientationUpper u) ∧ IsRapidlyDecreasing (orientationLower u) ∧
      (∀ t, euclideanNorm t ≤ R → u t = 0) ∧
      (∀ x₀ : ℝ, 0 < x₀ → boundaryFourierInv (fun x => 𝔈 (f (x₀, x))) =
        fun t => Real.exp (-(euclideanNorm t * x₀)) • orientationUpper u t) ∧
      (∀ x₀ : ℝ, x₀ < 0 → boundaryFourierInv (fun x => 𝔈 (f (x₀, x))) =
        fun t => -(Real.exp (euclideanNorm t * x₀) • orientationLower u t)) ∧
      (∀ p : ℝ × EuclideanPoint n, 0 < p.1 → f p = cliffordLaplaceUpper u p) ∧
      (∀ p : ℝ × EuclideanPoint n, p.1 < 0 → f p = cliffordLaplaceLower u p) := by
  obtain ⟨u, -, hu0, -, -, hpos, hneg, hLu, hLl⟩ :=
    exists_eq_cliffordLaplace_of_monogenic hf hR0 hgrowth
  have hR2 : R / 2 - R ≤ 0 := by linarith
  -- `x₀ > 0`
  have hGp : ContDiffOn ℝ ∞ (ckCoordinates f) {p | 0 < p.1} :=
    ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_upperHalf).1
      fun p hp => hf p (show p.1 ≠ 0 from ne_of_gt hp)).1
  have hbp : ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C, ∀ p : ℝ × EuclideanPoint n,
      0 < p.1 → (L.map fun j => |p.2 j|).prod * ‖ckCoordPartialWord A (ckCoordinates f) p‖ ≤ C :=
    fun A L => exists_le_of_le_exp
      (E := fun p => (L.map fun j => |p.2 j|).prod * ‖ckCoordPartialWord A (ckCoordinates f) p‖) hR2
      ((hgrowth (R / 2) (by linarith) (by linarith) A L).imp fun C hC p hp => by
        simpa [abs_of_pos hp] using hC p (ne_of_gt hp))
  have hup : IsRapidlyDecreasing (orientationUpper u) :=
    isRapidlyDecreasing_of_boundaryFourierInv_slice hGp hbp hR0
      (fun t ht => by simp [orientationUpper, hu0 t ht, orientationOp_eq_zero_of_le hu0 ht])
      hpos
  -- `x₀ < 0`, by the reflection `x₀ ↦ −x₀`
  have hU : IsOpen {p : ℝ × EuclideanPoint n | p.1 < 0} := isOpen_lt continuous_fst
    continuous_const
  have hGn : ContDiffOn ℝ ∞ (ckCoordinates f) {p | p.1 < 0} :=
    ((smoothCKMonogenicOnNhd_iff_of_isOpen hU).1
      fun p hp => hf p (show p.1 ≠ 0 from ne_of_lt hp)).1
  have hneg' : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → reflectFst n p ∈ {p | p.1 < 0} :=
    fun p hp => by
      show (reflectFst n p).1 < 0
      simp only [reflectFst_apply]; linarith
  have hGr : ContDiffOn ℝ ∞ (ckCoordinates f ∘ reflectFst n) {p | 0 < p.1} :=
    hGn.comp (reflectFst n).contDiff.contDiffOn fun p hp => hneg' p hp
  have hbn : ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C, ∀ p : ℝ × EuclideanPoint n,
      0 < p.1 → (L.map fun j => |p.2 j|).prod *
        ‖ckCoordPartialWord A (ckCoordinates f ∘ reflectFst n) p‖ ≤ C := fun A L => by
    obtain ⟨C, hC⟩ := exists_le_of_le_exp
      (E := fun p => (L.map fun j => |p.2 j|).prod *
        ‖ckCoordPartialWord A (ckCoordinates f) (reflectFst n p)‖) hR2
      ((hgrowth (R / 2) (by linarith) (by linarith) A L).imp fun C hC p hp => by
        have h := hC (reflectFst n p) (ne_of_lt (hneg' p hp))
        simpa only [reflectFst_apply, abs_neg, abs_of_pos hp] using h)
    refine ⟨C, fun p hp => ?_⟩
    rw [ckCoordPartialWord_comp_reflectFst hGn A p hp, norm_smul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul]
    exact hC p hp
  have hlo' : IsRapidlyDecreasing fun t => -orientationLower u t := by
    refine isRapidlyDecreasing_of_boundaryFourierInv_slice hGr hbn hR0
      (fun t ht => by simp [orientationLower, hu0 t ht, orientationOp_eq_zero_of_le hu0 ht])
      fun y hy => ?_
    have hsl : (fun x => (ckCoordinates f ∘ reflectFst n) (y, x)) = fun x => 𝔈 (f (-y, x)) := by
      funext x; simp [ckCoordinates]
    rw [hsl, hneg (-y) (by linarith)]
    funext t
    rw [smul_neg, mul_neg]
  have hlo : IsRapidlyDecreasing (orientationLower u) := by
    have h := hlo'.neg
    simpa only [neg_neg] using h
  have hu : IsRapidlyDecreasing u := by
    have h := hup.add hlo
    rwa [orientationUpper_add_orientationLower] at h
  exact ⟨u, hu, hup, hlo, hu0, hpos, hneg, hLu, hLl⟩

/-! ## The boundary values and the jump -/

/-- `F(e^{−|t| x₀} w) → Fw` pointwise as `x₀ → 0+`, for `w` continuous and integrable; by
dominated convergence. -/
theorem tendsto_boundaryFourier_damped {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : Continuous w) (hwi : Integrable w) (x : EuclideanPoint n) :
    Tendsto (fun y : ℝ => boundaryFourier (fun t => Real.exp (-(euclideanNorm t * y)) • w t) x)
      (𝓝[>] 0) (𝓝 (boundaryFourier w x)) := by
  set M := ‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖𝕄‖ * M * ‖w t‖)
    (Eventually.of_forall fun y => ?_) ?_ (hwi.norm.const_mul _) (Eventually.of_forall fun t => ?_)
  · exact (((𝕄).continuous.comp (continuous_cliffordExpBoundary_left x)).clm_apply
      ((by fun_prop : Continuous fun t : EuclideanPoint n =>
        Real.exp (-(euclideanNorm t * y))).smul hw)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    refine Eventually.of_forall fun t => ?_
    have he : ‖Real.exp (-(euclideanNorm t * y)) • w t‖ ≤ ‖w t‖ := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
      have := mul_nonneg (Real.sqrt_nonneg (∑ i, t i ^ 2)) hy.le
      simp only [euclideanNorm, euclideanNormSq] at this ⊢
      linarith
    calc ‖𝕄 (𝔈 (cliffordExpBoundary t x)) (Real.exp (-(euclideanNorm t * y)) • w t)‖
        ≤ ‖𝕄‖ * ‖𝔈 (cliffordExpBoundary t x)‖ * ‖Real.exp (-(euclideanNorm t * y)) • w t‖ :=
          (𝕄).le_opNorm₂ _ _
      _ ≤ ‖𝕄‖ * M * ‖w t‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_cliffordExpBoundary_le t x)
            (ContinuousLinearMap.opNorm_nonneg _))
            he (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg _)
              ((norm_nonneg _).trans (norm_cliffordExpBoundary_le t x)))
  · have hc : Continuous fun y : ℝ =>
        𝕄 (𝔈 (cliffordExpBoundary t x)) (Real.exp (-(euclideanNorm t * y)) • w t) :=
      (𝕄 _).continuous.comp ((by fun_prop : Continuous fun y : ℝ =>
        Real.exp (-(euclideanNorm t * y))).smul continuous_const)
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [mul_zero, neg_zero, Real.exp_zero, one_smul] using h

theorem integrable_damped_of_isRapidlyDecreasing
    {w : EuclideanPoint n → EuclideanCliffordCoordinates n} (hw : IsRapidlyDecreasing w)
    {y : ℝ} (hy : 0 ≤ y) : Integrable fun t => Real.exp (-(euclideanNorm t * y)) • w t := by
  refine hw.integrable.norm.mono' ((by fun_prop : Continuous fun t : EuclideanPoint n =>
    Real.exp (-(euclideanNorm t * y))).smul hw.1.continuous).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have := mul_nonneg (Real.sqrt_nonneg (∑ i, t i ^ 2)) hy
  simp only [euclideanNorm, euclideanNormSq] at this ⊢
  linarith

/-- **Lemma [BDS82, 31.5, pp. 255–256] with the boundary values**: under the hypotheses of
`exists_isRapidlyDecreasing_eq_cliffordLaplace_of_monogenic`, the boundary values
`f(x⃗ + 0) = lim_{x₀ → 0+} f(x₀, x⃗)` and `f(x⃗ − 0) = lim_{x₀ → 0−} f(x₀, x⃗)` exist, are rapidly
decreasing, and the rapidly decreasing `u` vanishing in `B̄(0, R)` with `f = L₊u` on `x₀ > 0`
and `f = L₋u` on `x₀ < 0` is

`u = F⁻¹[f(· + 0) − f(· − 0)]`,

the source's `φ = [f(x⃗ + 0) − f(x⃗ − 0)]F` in the library's normalization of the left transform
(`f(· + 0) = F(P₊u)`, `f(· − 0) = −F(P₋u)`). -/
theorem exists_boundaryValues_eq_cliffordLaplace_of_monogenic
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f {p | p.1 ≠ 0}) {R : ℝ} (hR0 : 0 < R)
    (hgrowth : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → (L.map fun j => |p.2 j|).prod *
        ‖ckCoordPartialWord A (ckCoordinates f) p‖ ≤ C * Real.exp ((ε - R) * |p.1|)) :
    ∃ fp fm u : EuclideanPoint n → EuclideanCliffordCoordinates n,
      IsRapidlyDecreasing fp ∧ IsRapidlyDecreasing fm ∧
      (∀ x, Tendsto (fun x₀ => 𝔈 (f (x₀, x))) (𝓝[>] 0) (𝓝 (fp x))) ∧
      (∀ x, Tendsto (fun x₀ => 𝔈 (f (x₀, x))) (𝓝[<] 0) (𝓝 (fm x))) ∧
      u = boundaryFourierInv (fp - fm) ∧ IsRapidlyDecreasing u ∧
      (∀ t, euclideanNorm t ≤ R → u t = 0) ∧
      (∀ p : ℝ × EuclideanPoint n, 0 < p.1 → f p = cliffordLaplaceUpper u p) ∧
      (∀ p : ℝ × EuclideanPoint n, p.1 < 0 → f p = cliffordLaplaceLower u p) := by
  obtain ⟨u, hu, hup, hlo, hu0, -, -, hLu, hLl⟩ :=
    exists_isRapidlyDecreasing_eq_cliffordLaplace_of_monogenic hf hR0 hgrowth
  have h0 : (0 : EuclideanPoint n) ∉ tsupport u := zero_notMem_tsupport_of_le hR0 hu0
  refine ⟨boundaryFourier (orientationUpper u), -boundaryFourier (orientationLower u), u,
    hup.boundaryFourier, hlo.boundaryFourier.neg, fun x => ?_, fun x => ?_, ?_, hu, hu0, hLu,
    hLl⟩
  · refine (tendsto_boundaryFourier_damped hup.1.continuous hup.integrable x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [hLu (y, x) hy, cliffordLaplaceUpper_eq_boundaryFourier_of_integrable hu.1.continuous h0
      (y, x) (integrable_damped_of_isRapidlyDecreasing hu hy.le)]
  · have hn : Tendsto (fun y : ℝ => -y) (𝓝[<] 0) (𝓝[>] 0) := by
      simpa only [neg_zero] using tendsto_neg_nhdsLT (a := (0 : ℝ))
    have h := (tendsto_boundaryFourier_damped hlo.1.continuous hlo.integrable x).comp hn
    refine h.neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < 0)
    have hi : Integrable fun t => Real.exp (euclideanNorm t * y) • u t := by
      have h := integrable_damped_of_isRapidlyDecreasing hu (y := -y) (by linarith)
      simpa only [mul_neg, neg_neg] using h
    rw [hLl (y, x) hy, cliffordLaplaceLower_eq_neg_boundaryFourier_of_integrable hu.1.continuous
      h0 (y, x) hi]
    simp only [Function.comp, mul_neg, neg_neg]
  · have hF : boundaryFourier (orientationUpper u) - -boundaryFourier (orientationLower u) =
        boundaryFourier u := by
      funext x
      simp only [Pi.sub_apply, Pi.neg_apply, sub_neg_eq_add, boundaryFourier]
      rw [← integral_add (integrable_boundaryFourier_integrand hup.integrable x)
        (integrable_boundaryFourier_integrand hlo.integrable x)]
      simp only [← map_add, ← Pi.add_apply (orientationUpper u),
        orientationUpper_add_orientationLower]
    rw [hF, hu.boundaryFourierInv_boundaryFourier]

end CliffordAnalysis
