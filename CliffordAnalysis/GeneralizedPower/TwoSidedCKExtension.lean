/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.NormalNeighbourhood
public import CliffordAnalysis.CKSmooth.Morera
public import CliffordAnalysis.CKSmooth.Classical
public import CliffordAnalysis.GeneralizedPower.FueterSceQianHolomorphic

/-!
# Two-sided monogenic CK extensions

[PSS17b, Remark 2, p. 8]: **an analytic function `g` on an open `Ω ⊆ ℝᵐ` has a two-sided monogenic
extension if and only if `∂ₓg = g∂ₓ`** (`exists_twoSided_extension_iff`); more precisely a left
monogenic `F` on an `x₀`-normal neighbourhood `U` of `Ω` with `F(0, x) = g(x)` is right monogenic on
`U` exactly when `∂ₓg = g∂ₓ` on `Ω` (`IsX0NormalNhd.smoothCKRightDirac_eq_zero_iff`).

## The argument

For `F` left monogenic, `F(∂ₓ₀ + ∂ₓ) = ∂ₓ₀F + ∑ⱼ (∂ⱼF) eⱼ` (`smoothCKRightDirac_eq_ckDirDeriv`) is a
sum of directional derivatives of `F` multiplied on the right by constants, hence left monogenic
(`SmoothCKMonogenicOnNhd.ckDirDeriv`), and on `x₀ = 0` it is `−∂ₓg + g∂ₓ`. If this vanishes, the
uniqueness of the CK extension on an `x₀`-normal neighbourhood
(`IsX0NormalNhd.eqOn_of_smoothCKMonogenicOnNhd`) makes `F(∂ₓ₀ + ∂ₓ)` zero. Conversely, if `F` is
two-sided monogenic, `∂ₓ₀F = −∂ₓF = −F∂ₓ`, and on `x₀ = 0` this reads `∂ₓg = g∂ₓ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-- `F(∂ₓ₀ + ∂ₓ) = ∂ₓ₀F + ∑ⱼ (∂ⱼF) eⱼ` through the directional derivatives of `F`. -/
theorem smoothCKRightDirac_eq_ckDirDeriv {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {p : ℝ × EuclideanPoint m} (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    smoothCKRightDirac F p = ckDirDeriv F ((1 : ℝ), (0 : EuclideanPoint m)) p +
      ∑ j, ckDirDeriv F ((0 : ℝ), standardBasisVector j) p * ιₘ (standardBasisVector j) := by
  apply (𝔈).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKRightDirac hF, map_add, map_sum]
  congr 1
  · simp [ckDirDeriv]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.flip_apply, ← cliffordMulCoord_apply]
    simp [ckDirDeriv]

/-- `(∂ₓ₀ + ∂ₓ)F = ∂ₓ₀F + ∑ⱼ eⱼ ∂ⱼF` through the directional derivatives of `F`. -/
private theorem smoothCKDirac_eq_ckDirDeriv' {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {p : ℝ × EuclideanPoint m} (hF : DifferentiableAt ℝ (ckCoordinates F) p) :
    smoothCKDirac F p = ckDirDeriv F ((1 : ℝ), (0 : EuclideanPoint m)) p +
      ∑ j, ιₘ (standardBasisVector j) * ckDirDeriv F ((0 : ℝ), standardBasisVector j) p := by
  apply (𝔈).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hF, map_add, map_sum]
  congr 1
  simp [ckDirDeriv]

/-- `∂ᵥ(F c) = (∂ᵥF) c` for a constant `c`. -/
private theorem ckDirDeriv_mul_const {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {p : ℝ × EuclideanPoint m} (hF : DifferentiableAt ℝ (ckCoordinates F) p)
    (c : EuclideanCliffordAlgebra m) (v : ℝ × EuclideanPoint m) :
    ckDirDeriv (fun q => F q * c) v p = ckDirDeriv F v p * c := by
  have hc : ckCoordinates (fun p => F p * c) =
      fun q => (cliffordMulCoord m).flip (𝔈 c) (ckCoordinates F q) := by
    funext q
    rw [ContinuousLinearMap.flip_apply, ckCoordinates, ckCoordinates, cliffordMulCoord_apply]
  have hfd : fderiv ℝ (ckCoordinates fun p => F p * c) p =
      ((cliffordMulCoord m).flip (𝔈 c)).comp (fderiv ℝ (ckCoordinates F) p) := by
    rw [hc]; exact (((cliffordMulCoord m).flip (𝔈 c)).hasFDerivAt.comp p hF.hasFDerivAt).fderiv
  apply (𝔈).injective
  rw [ckDirDeriv, LinearEquiv.apply_symm_apply, hfd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ckDirDeriv, ← LinearEquiv.apply_symm_apply 𝔈
      (fderiv ℝ (ckCoordinates F) p v), cliffordMulCoord_apply, LinearEquiv.apply_symm_apply]

/-- Right multiplication by a constant preserves left monogenicity. -/
theorem SmoothCKMonogenicOnNhd.mul_const {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (ℝ × EuclideanPoint m)} (hF : SmoothCKMonogenicOnNhd F U) (c : EuclideanCliffordAlgebra m) :
    SmoothCKMonogenicOnNhd (fun p => F p * c) U := fun p hp => by
  have hc : ckCoordinates (fun p => F p * c) =
      fun q => (cliffordMulCoord m).flip (𝔈 c) (ckCoordinates F q) := by
    funext q
    rw [ContinuousLinearMap.flip_apply, ckCoordinates, ckCoordinates, cliffordMulCoord_apply]
  have hs : ContDiffAt ℝ ∞ (ckCoordinates fun p => F p * c) p := by
    rw [hc]; exact ((cliffordMulCoord m).flip (𝔈 c)).contDiff.contDiffAt.comp p (hF p hp).1
  refine ⟨hs, ?_⟩
  have hd := (hF p hp).1.differentiableAt (by simp)
  rw [smoothCKDirac_eq_ckDirDeriv' (hs.differentiableAt (by simp)), ckDirDeriv_mul_const hd]
  simp only [ckDirDeriv_mul_const hd, ← mul_assoc, ← Finset.sum_mul, ← add_mul,
    ← smoothCKDirac_eq_ckDirDeriv' hd, (hF p hp).2, zero_mul]

/-- **`F(∂ₓ₀ + ∂ₓ)` is left monogenic when `F` is**, on an open set. -/
theorem SmoothCKMonogenicOnNhd.smoothCKRightDirac {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U) (hF : SmoothCKMonogenicOnNhd F U) :
    SmoothCKMonogenicOnNhd (CliffordAnalysis.smoothCKRightDirac F) U := by
  have hK : SmoothCKMonogenicOnNhd (fun p => CliffordAnalysis.ckDirDeriv F ((1 : ℝ), (0 : EuclideanPoint m)) p +
      ∑ j, CliffordAnalysis.ckDirDeriv F ((0 : ℝ), standardBasisVector j) p *
        ιₘ (standardBasisVector j)) U := by
    refine (hF.ckDirDeriv hU _).add hU ?_
    have hsum : (fun p => ∑ j, CliffordAnalysis.ckDirDeriv F ((0 : ℝ), standardBasisVector j) p *
        ιₘ (standardBasisVector j)) =
        ∑ j, fun p => CliffordAnalysis.ckDirDeriv F ((0 : ℝ), standardBasisVector j) p *
          ιₘ (standardBasisVector j) := by
      funext p; simp [Finset.sum_apply]
    rw [hsum]
    exact Finset.sum_induction _ (fun G => SmoothCKMonogenicOnNhd G U)
      (fun a b ha hb => by simpa only [Pi.add_def] using ha.add hU hb)
      (by simpa only [Pi.zero_def] using smoothCKMonogenicOnNhd_zero (Ω := U))
      fun j _ => (hF.ckDirDeriv hU ((0 : ℝ), standardBasisVector j)).mul_const _
  exact hK.congr_of_eqOn hU fun p hp =>
    (smoothCKRightDirac_eq_ckDirDeriv ((hF p hp).1.differentiableAt (by simp))).symm

private theorem smoothRightDirac_congr_of_eventuallyEq' {g h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hgh : g =ᶠ[𝓝 x] h) : smoothRightDirac g x = smoothRightDirac h x :=
  Finset.sum_congr rfl fun i _ => by rw [smoothPartial_congr_of_eventuallyEq i hgh]

/-- On `x₀ = 0`, `F(∂ₓ₀ + ∂ₓ) = −∂ₓg + g∂ₓ` for a left monogenic `F` with `F(0, ·) = g` near `x`. -/
private theorem smoothCKRightDirac_zero_fst {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hF : SmoothCKMonogenicAt F (0, x)) (hg : ∀ᶠ y in 𝓝 x, F (0, y) = g y) :
    CliffordAnalysis.smoothCKRightDirac F (0, x) = -smoothDirac g x + smoothRightDirac g x := by
  have hslice : (fun y => F (0, y)) =ᶠ[𝓝 x] g := hg
  have ht : smoothCKTimeDerivative F (0, x) = -smoothCKSpatialDirac F (0, x) :=
    eq_neg_of_add_eq_zero_left hF.2
  rw [CliffordAnalysis.smoothCKRightDirac, ht]
  simp only [smoothCKSpatialDirac]
  rw [smoothDirac_congr_of_eventuallyEq hslice, smoothRightDirac_congr_of_eventuallyEq' hslice]

/-- **[PSS17b, Remark 2], p. 8**: a left monogenic `F` on an `x₀`-normal neighbourhood `U` of
`Ω` with `F(0, x) = g(x)` on `Ω` is right monogenic on `U` if and only if `∂ₓg = g∂ₓ` on `Ω`. -/
theorem IsX0NormalNhd.smoothCKRightDirac_eq_zero_iff (hm : 1 ≤ m) {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) {U : Set (ℝ × EuclideanPoint m)} (hU : IsX0NormalNhd Ω U)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hFg : ∀ x ∈ Ω, F (0, x) = g x) :
    (∀ p ∈ U, CliffordAnalysis.smoothCKRightDirac F p = 0) ↔
      ∀ x ∈ Ω, smoothDirac g x = smoothRightDirac g x := by
  have hev : ∀ x ∈ Ω, ∀ᶠ y in 𝓝 x, F (0, y) = g y := fun x hx =>
    Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => hFg y hy
  constructor
  · intro h x hx
    have := h _ (hU.2.1 x hx)
    rw [smoothCKRightDirac_zero_fst (hF _ (hU.2.1 x hx)) (hev x hx)] at this
    exact (neg_add_eq_zero.1 this)
  · intro h p hp
    have hH := hF.smoothCKRightDirac hU.1
    have := hU.eqOn_of_smoothCKMonogenicOnNhd hm hH (smoothCKMonogenicOnNhd_zero (Ω := U))
      (fun x hx => by
        rw [smoothCKRightDirac_zero_fst (hF _ (hU.2.1 x hx)) (hev x hx), h x hx, neg_add_cancel])
      hp
    exact this

/-- **[PSS17b, Remark 2], p. 8**: an analytic `g` on an open `Ω ⊆ ℝᵐ` has a two-sided monogenic
extension — left and right monogenic on an open neighbourhood of `{0} × Ω`, equal to `g` on
`x₀ = 0` — if and only if `∂ₓg = g∂ₓ` on `Ω`. -/
theorem exists_twoSided_extension_iff (hm : 1 ≤ m) {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : ∀ y ∈ Ω, HasMultiPowerSeriesAt g y) :
    (∃ U : Set (ℝ × EuclideanPoint m), IsOpen U ∧ (∀ x ∈ Ω, ((0 : ℝ), x) ∈ U) ∧
      ∃ F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m, SmoothCKMonogenicOnNhd F U ∧
        (∀ p ∈ U, CliffordAnalysis.smoothCKRightDirac F p = 0) ∧ ∀ x ∈ Ω, F (0, x) = g x) ↔
      ∀ x ∈ Ω, smoothDirac g x = smoothRightDirac g x := by
  constructor
  · rintro ⟨U, -, hU0, F, hF, hR, hFg⟩ x hx
    have h := hR _ (hU0 x hx)
    rw [smoothCKRightDirac_zero_fst (hF _ (hU0 x hx))
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => hFg y hy)] at h
    exact neg_add_eq_zero.1 h
  · intro h
    obtain ⟨U, hU, F, hF, hFg⟩ := exists_isX0NormalNhd_smoothCKMonogenicOnNhd_eq (by omega) hΩ hg
    exact ⟨U, hU.1, hU.2.1, F, hF, (hU.smoothCKRightDirac_eq_zero_iff hm hΩ hF hFg).2 h, hFg⟩

/-! ## The CK series -/

/-- `∂ₓ₀F` is the directional derivative along `(1, 0)`. -/
private theorem smoothCKTimeDerivative_eq_ckDirDeriv {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {p : ℝ × EuclideanPoint m} (hG : DifferentiableAt ℝ (ckCoordinates F) p) :
    smoothCKTimeDerivative F p = ckDirDeriv F ((1 : ℝ), (0 : EuclideanPoint m)) p := by
  have hG' : HasFDerivAt (ckCoordinates F) (fderiv ℝ (ckCoordinates F) p) (p.1, p.2) :=
    hG.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (t, p.2)) ((1 : ℝ), (0 : EuclideanPoint m)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hc := hG'.comp_hasDerivAt p.1 hl
  apply (𝔈).injective
  rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply, ckDirDeriv, LinearEquiv.apply_symm_apply]
  funext s
  exact (hasDerivAt_pi.1 hc s).deriv

/-- `∂ⱼ(c f) = c ∂ⱼf`, without differentiability (`deriv` of `c` times a function). -/
private theorem smoothPartial_const_smul' (j : Fin m) (c : ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    smoothPartial j (fun y => c • f y) x = c • smoothPartial j f x := by
  apply (𝔈).injective
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, map_smul]
  funext s
  simp only [Pi.smul_apply, smul_eq_mul, deriv_const_mul_field']

/-- The iterated `x₀`-derivatives of a monogenic `F` with `F(0, ·) = g` on `Ω`: monogenic, and on
`x₀ = 0` equal to `(−1)ⁿ ∂ₓⁿ g`. -/
private theorem smoothCKTimeDerivative_iterate {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hΩU : ∀ x ∈ Ω, ((0 : ℝ), x) ∈ U)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hFg : ∀ x ∈ Ω, F (0, x) = g x) (n : ℕ) :
    SmoothCKMonogenicOnNhd (smoothCKTimeDerivative^[n] F) U ∧
      ∀ x ∈ Ω, (smoothCKTimeDerivative^[n] F) (0, x) = ((-1 : ℝ) ^ n) • smoothDirac^[n] g x := by
  induction n with
  | zero => exact ⟨hF, fun x hx => by simp [hFg x hx]⟩
  | succ n ih =>
    obtain ⟨hG, hG0⟩ := ih
    set G := smoothCKTimeDerivative^[n] F
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨(hG.ckDirDeriv hU _).congr_of_eqOn hU fun p hp =>
      (smoothCKTimeDerivative_eq_ckDirDeriv ((hG p hp).1.differentiableAt (by simp))).symm,
      fun x hx => ?_⟩
    have hev : (fun y => G (0, y)) =ᶠ[𝓝 x] fun y => ((-1 : ℝ) ^ n) • smoothDirac^[n] g y :=
      Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy => hG0 y hy
    have ht : smoothCKTimeDerivative G (0, x) = -smoothCKSpatialDirac G (0, x) :=
      eq_neg_of_add_eq_zero_left (hG _ (hΩU x hx)).2
    rw [ht, smoothCKSpatialDirac]
    simp only
    rw [smoothDirac_congr_of_eventuallyEq hev, smoothDirac, smoothDirac]
    simp only [smul_eq_mul, ← Finset.sum_neg_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsm : smoothPartial j (fun y => ((-1 : ℝ) ^ n) • smoothDirac^[n] g y) x =
        ((-1 : ℝ) ^ n) • smoothPartial j (smoothDirac^[n] g) x := by
      exact smoothPartial_const_smul' _ _ _ _
    rw [hsm, mul_smul_comm, pow_succ]
    module

/-- **[PSS17b, Theorem 1], p. 3, the series** (its reference [14]): a monogenic `F` on an open
`U ⊇ {0} × Ω`
with `F(0, x) = g(x)` on `Ω` is, near each `(0, x)`, `x ∈ Ω`, the sum
`CK[g](x₀, x) = ∑ₙ ((−x₀)ⁿ/n!) ∂ₓⁿ g(x)`, in coordinates. -/
theorem eventually_hasSum_ckSeries (hm : 1 ≤ m) {U : Set (ℝ × EuclideanPoint m)} (hU : IsOpen U)
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : SmoothCKMonogenicOnNhd F U)
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hΩU : ∀ x ∈ Ω, ((0 : ℝ), x) ∈ U)
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hFg : ∀ x ∈ Ω, F (0, x) = g x)
    {x : EuclideanPoint m} (hx : x ∈ Ω) :
    ∀ᶠ x₀ in 𝓝 (0 : ℝ), HasSum (fun n => 𝔈 (((-x₀) ^ n / (n.factorial : ℝ)) • smoothDirac^[n] g x))
      (𝔈 (F (x₀, x))) := by
  set φ : ℝ → EuclideanCliffordCoordinates m := fun t => ckCoordinates F (t, x) with hφ
  have hA : AnalyticAt ℝ φ 0 := by
    have h1 : AnalyticAt ℝ (fun t : ℝ => (t, x)) 0 := analyticAt_id.prod analyticAt_const
    exact AnalyticAt.comp (g := ckCoordinates F) (f := fun t : ℝ => (t, x)) (x := 0)
      (analyticOnNhd_ckCoordinates hm hU hF _ (hΩU x hx)) h1
  obtain ⟨p, r, hp⟩ := hA
  have hS : IsOpen {t : ℝ | (t, x) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
  have hT := smoothCKTimeDerivative_iterate hU hF hΩ hΩU hFg
  -- the iterated derivatives of `φ`
  have hiter : ∀ n, ∀ t ∈ {t : ℝ | (t, x) ∈ U},
      iteratedDeriv n φ t = 𝔈 ((smoothCKTimeDerivative^[n] F) (t, x)) := by
    intro n
    induction n with
    | zero => intro t _; simp [hφ, ckCoordinates]
    | succ n ih =>
      intro t ht
      have hev : iteratedDeriv n φ =ᶠ[𝓝 t] fun t' => 𝔈 ((smoothCKTimeDerivative^[n] F) (t', x)) :=
        Filter.eventually_of_mem (hS.mem_nhds ht) ih
      rw [iteratedDeriv_succ, hev.deriv_eq, Function.iterate_succ_apply']
      set G := smoothCKTimeDerivative^[n] F
      have hGd : DifferentiableAt ℝ (ckCoordinates G) (t, x) :=
        ((hT n).1 _ ht).1.differentiableAt (by simp)
      have hl : HasDerivAt (fun t' : ℝ => (t', x)) ((1 : ℝ), (0 : EuclideanPoint m)) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
      have hc := hGd.hasFDerivAt.comp_hasDerivAt t hl
      rw [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
      exact hc.deriv.trans (funext fun s => ((hasDerivAt_pi.1 hc s).deriv).symm)
  filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hp.r_pos] with x₀ hx₀
  have hsum := hp.hasSum_iteratedFDeriv hx₀
  rw [zero_add] at hsum
  change HasSum _ (φ x₀)
  convert hsum using 1
  funext n
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hiter n 0 (hΩU x hx), (hT n).2 x hx,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_smul, map_smul, smul_smul, smul_smul,
    neg_pow, div_eq_inv_mul]
  congr 1
  ring

end CliffordAnalysis
