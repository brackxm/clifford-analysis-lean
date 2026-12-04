/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.CKOrderEntire

/-!
# The generalized CK extension of order `k` of an analytic function

[DSS92, II.5.1, Theorem 5.1.3 (ii), p. 268; II.5.4, proof of Theorem 5.4.2, p. 276], `q = 1`, in the
`(x₀, x)` model. For `φ(x₀) = ∑ₘ aₘ (x₀ − t₀)ᵐ` with radius of convergence `≥ r`
(`∑ₘ |aₘ| sᵐ < ∞` for `0 ≤ s < r`) and `Pₖ ∈ M⁺(n, k)`, the generalized CK extension of order `k`
of `φ Pₖ` is the series of the extensions of the monomials `(x₀ − t₀)ᵐ`, about the centre `t₀`:

* `generalizedCKOrderPoly_comp_sub` — `GCK_k[φ(· − t₀) Pₖ](x₀, x) = GCK_k[φ Pₖ](x₀ − t₀, x)`.
* `smoothCKMonogenicOnNhd_generalizedCKOrderPoly_pow_sub` — each `GCK_k[(x₀ − t₀)ᵐ Pₖ]` is
  monogenic.
* `generalizedCKRegion`, `continuous_generalizedCKRegion_fun`, `isOpen_generalizedCKRegion` — the
  region `|x₀ − t₀| + ‖𝕄‖ |x| < r`, an axially symmetric neighbourhood of the interval
  `(t₀ − r, t₀ + r)` of the axis.
* `generalizedCKOrderAnalytic` — `∑ₘ aₘ GCK_k[(x₀ − t₀)ᵐ Pₖ]`, in coordinates.
* `tendstoLocallyUniformlyOn_generalizedCKOrderAnalytic` — the series converges locally uniformly on
  the region (the bound `|GCK_k[(x₀ − t₀)ᵐ Pₖ]| ≤ |Pₖ(x)| (|x₀ − t₀| + ‖𝕄‖ |x|)ᵐ`,
  `norm_generalizedCKOrderPoly_pow_sub_le`, and the maximum of `|x₀ − t₀| + ‖𝕄‖ |x|` on a compact
  subset).
* `smoothCKMonogenicOnNhd_generalizedCKOrderAnalytic` — **`GCK_k[φ Pₖ]` is monogenic on the
  region**, `n ≥ 1`.
* `generalizedCKOrderAnalyticRight`, `smoothCKRightDirac_generalizedCKOrderAnalyticRight` — **its
  reverse is right monogenic there**: `ψ = T_k⁻¹(φ)` exists near `(t₀ − r, t₀ + r) × {0}` for `φ`
  analytic on that interval with its power series at `t₀`.

## Deviations from the source

The source's `φ` is analytic on a neighbourhood of `K`, `M_r^+(p, k; C)`-valued; here `φ` is real,
given by one power series about `t₀`, times one `Pₖ`, and the extension lives on the region
`|x₀ − t₀| + ‖𝕄‖ |x| < r` (`‖𝕄‖` the norm of the product in coordinates). An analytic `φ` whose
power series at one centre does not reach all of `K` needs several centres and their agreement
on overlaps, which is `GeneralizedTaylor/CKOrderSeries.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

variable {k : ℕ} {P : CliffordPolynomial n}

/-- `GCK_k[φ(· − t₀) Pₖ](x₀, x) = GCK_k[φ Pₖ](x₀ − t₀, x)`. -/
theorem generalizedCKOrderPoly_comp_sub (N : ℕ) (φ : ℝ → ℝ) (t₀ : ℝ) (p : ℝ × EuclideanPoint n) :
    generalizedCKOrderPoly n k N P (fun t => φ (t - t₀)) p =
        generalizedCKOrderPoly n k N P φ (p.1 - t₀, p.2) := by
  simp only [generalizedCKOrderPoly, iteratedDeriv_comp_sub_const]

/-- The region `|x₀ − t₀| + ‖𝕄‖ |x| < r`. -/
def generalizedCKRegion (n : ℕ) (t₀ r : ℝ) : Set (ℝ × EuclideanPoint n) :=
  {p | |p.1 - t₀| + ‖cliffordMulCoord n‖ * ‖euclideanCliffordCoordinateEquiv n
    (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2)‖ < r}

theorem continuous_generalizedCKRegion_fun (t₀ : ℝ) :
    Continuous fun p : ℝ × EuclideanPoint n => |p.1 - t₀| + ‖𝕄‖ * ‖𝔈 (ιₙ p.2)‖ :=
  (continuous_fst.sub continuous_const).abs.add (continuous_const.mul
    (((cliffordVectorCoord n).continuous.comp continuous_snd).norm))

theorem isOpen_generalizedCKRegion (t₀ r : ℝ) : IsOpen (generalizedCKRegion n t₀ r) :=
  isOpen_lt (continuous_generalizedCKRegion_fun t₀) continuous_const

theorem norm_generalizedCKOrderPoly_pow_sub_le (hn : 0 < n) (m : ℕ) (t₀ : ℝ)
    (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (generalizedCKOrderPoly n k m P (fun t => (t - t₀) ^ m) p)‖ ≤
      ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ * (|p.1 - t₀| + ‖𝕄‖ * ‖𝔈 (ιₙ p.2)‖) ^ m := by
  rw [generalizedCKOrderPoly_comp_sub (φ := fun t => t ^ m)]
  exact norm_generalizedCKOrderPoly_pow_le hn m (p.1 - t₀, p.2)

/-- Each `GCK_k[(x₀ − t₀)ᵐ Pₖ]` is monogenic on `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_generalizedCKOrderPoly_pow_sub (hn : 0 < n)
    (hP : P ∈ homogeneousMonogenicSubmodule n k) (m : ℕ) (t₀ : ℝ) :
    SmoothCKMonogenicOnNhd (generalizedCKOrderPoly n k m P (fun t => (t - t₀) ^ m)) univ := by
  have he : ckCoordinates (generalizedCKOrderPoly n k m P (fun t => (t - t₀) ^ m)) =
      ckCoordinates (generalizedCKOrderPoly n k m P (fun t => t ^ m)) ∘ fun p =>
          (p.1 - t₀, p.2) := by
    funext p
    simp only [ckCoordinates, Function.comp_apply]
    rw [generalizedCKOrderPoly_comp_sub (φ := fun t => t ^ m)]
  have hs : ContDiff ℝ ∞ (ckCoordinates (generalizedCKOrderPoly n k m P
      (fun t => (t - t₀) ^ m))) := by
    rw [he]
    exact (contDiff_ckCoordinates_generalizedCKOrderPoly_pow m).comp
      ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  refine (smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_univ).2 ⟨hs.contDiffOn, fun p _ => ?_⟩
  refine smoothCKDirac_generalizedCKOrderPoly hn hP
    (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (t - t₀) ^ m) (fun t => ?_) p
  rw [iteratedDeriv_comp_sub_const (f := fun t : ℝ => t ^ m)]
  simp only [iteratedDeriv_pow, Nat.descFactorial_of_lt (Nat.lt_succ_self m), Nat.cast_zero,
    zero_mul]

/-- **The generalized CK extension of order `k` of `φ Pₖ`**, `φ = ∑ₘ aₘ (x₀ − t₀)ᵐ`:
`∑ₘ aₘ GCK_k[(x₀ − t₀)ᵐ Pₖ]`, summed in coordinates. -/
def generalizedCKOrderAnalytic (n k : ℕ) (P : CliffordPolynomial n) (t₀ : ℝ) (a : ℕ → ℝ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (∑' m, a m • euclideanCliffordCoordinateEquiv n
      (generalizedCKOrderPoly n k m P (fun t => (t - t₀) ^ m) p))

/-- **The series converges locally uniformly on the region** `|x₀ − t₀| + ‖𝕄‖ |x| < r`, for
`∑ₘ |aₘ| sᵐ < ∞` whenever `0 ≤ s < r`. -/
theorem tendstoLocallyUniformlyOn_generalizedCKOrderAnalytic (hn : 0 < n) {t₀ r : ℝ} {a : ℕ → ℝ}
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m) :
    TendstoLocallyUniformlyOn
      (fun N => ckCoordinates (fun p => ∑ m ∈ Finset.range N,
        a m • generalizedCKOrderPoly n k m P (fun t => (t - t₀) ^ m) p))
      (ckCoordinates (generalizedCKOrderAnalytic n k P t₀ a)) atTop
          (generalizedCKRegion n t₀ r) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_generalizedCKRegion t₀ r)]
  intro Q hQr hQ
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · exact tendstoUniformlyOn_empty
  have hc1 : Continuous fun p : ℝ × EuclideanPoint n => ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ :=
    ((cliffordPolynomialRealize_smooth P).continuous.comp continuous_snd).norm
  obtain ⟨K, hK⟩ := hQ.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨q₀, hq₀, hmax⟩ := hQ.exists_isMaxOn hne (continuous_generalizedCKRegion_fun
      t₀).continuousOn
  set s := |q₀.1 - t₀| + ‖𝕄‖ * ‖𝔈 (ιₙ q₀.2)‖
  have hs0 : 0 ≤ s := by positivity
  have hsr : s < r := hQr hq₀
  have hbound : ∀ m p, p ∈ Q →
      ‖a m • 𝔈 (generalizedCKOrderPoly n k m P (fun t => (t - t₀) ^ m) p)‖ ≤ K *
          (|a m| * s ^ m) := by
    intro m p hp
    rw [norm_smul, Real.norm_eq_abs]
    have h1 := norm_generalizedCKOrderPoly_pow_sub_le (k := k) (P := P) hn m t₀ p
    have hK' : ‖𝔈 (cliffordPolynomialRealize n P p.2)‖ ≤ K := by simpa using hK p hp
    have hpow : (|p.1 - t₀| + ‖𝕄‖ * ‖𝔈 (ιₙ p.2)‖) ^ m ≤ s ^ m :=
      pow_le_pow_left₀ (by positivity) (hmax hp) m
    calc |a m| * ‖𝔈 (generalizedCKOrderPoly n k m P (fun t => (t - t₀) ^ m) p)‖
        ≤ |a m| * (K * s ^ m) := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul hK' hpow (by positivity) ((norm_nonneg _).trans hK')))
          (abs_nonneg _)
      _ = K * (|a m| * s ^ m) := by ring
  have hT := tendstoUniformlyOn_tsum_nat ((ha s hs0 hsr).mul_left K) hbound
  refine hT.congr (Eventually.of_forall fun N p _ => ?_) |>.congr_right fun p _ => ?_
  · simp [ckCoordinates, map_sum]
  · simp [ckCoordinates, generalizedCKOrderAnalytic]

/-- **`GCK_k[φ Pₖ]` is monogenic on the region** `|x₀ − t₀| + ‖𝕄‖ |x| < r`, `n ≥ 1`. -/
theorem smoothCKMonogenicOnNhd_generalizedCKOrderAnalytic (hn : 1 ≤ n)
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {t₀ r : ℝ} {a : ℕ → ℝ}
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m) :
    SmoothCKMonogenicOnNhd (generalizedCKOrderAnalytic n k P t₀ a) (generalizedCKRegion n t₀ r) :=
  (smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn_sum hn (isOpen_generalizedCKRegion t₀ r)
    (fun m => ((smoothCKMonogenicOnNhd_generalizedCKOrderPoly_pow_sub hn hP m t₀).mono
      (subset_univ _)).const_smul (isOpen_generalizedCKRegion t₀ r) (a m))
    (tendstoLocallyUniformlyOn_generalizedCKOrderAnalytic hn ha)).1

/-- The right version, the reverse of `GCK_k[φ Pₖ]`: the source's `ψ = T_k⁻¹(φ)`. -/
def generalizedCKOrderAnalyticRight (n k : ℕ) (P : CliffordPolynomial n) (t₀ : ℝ) (a : ℕ → ℝ)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  CliffordAlgebra.reverse (generalizedCKOrderAnalytic n k P t₀ a p)

/-- **`ψ = T_k⁻¹(φ)` is right monogenic on the region** `|x₀ − t₀| + ‖𝕄‖ |x| < r`, `n ≥ 1`. -/
theorem smoothCKRightDirac_generalizedCKOrderAnalyticRight (hn : 1 ≤ n)
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {t₀ r : ℝ} {a : ℕ → ℝ}
    (ha : ∀ s : ℝ, 0 ≤ s → s < r → Summable fun m => |a m| * s ^ m)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ generalizedCKRegion n t₀ r) :
    smoothCKRightDirac (generalizedCKOrderAnalyticRight n k P t₀ a) p = 0 := by
  have hmon := smoothCKMonogenicOnNhd_generalizedCKOrderAnalytic (t₀ := t₀) hn hP ha
  obtain ⟨t, x⟩ := p
  have hs : ContDiffAt ℝ ∞ (ckCoordinates (generalizedCKOrderAnalytic n k P t₀ a)) (t, x) :=
    (hmon (t, x) hp).1
  have hd0 : DifferentiableAt ℝ
      (cliffordCoordinates fun y => generalizedCKOrderAnalytic n k P t₀ a (t, y)) x :=
    (hs.differentiableAt (by simp)).comp x
      ((differentiableAt_const _).prodMk differentiableAt_id)
  have hd : DifferentiableAt ℝ
      (cliffordCoordinates fun y => generalizedCKOrderAnalyticRight n k P t₀ a ((t, x).1, y))
          (t, x).2 := by
    have hc : (cliffordCoordinates fun y => generalizedCKOrderAnalyticRight n k P t₀ a
        ((t, x).1, y)) =
        cliffordCoordinates (smoothReverse fun y =>
            generalizedCKOrderAnalytic n k P t₀ a (t, y)) := rfl
    rw [hc, cliffordCoordinates_smoothReverse]
    exact (reverseCoordEquiv n).differentiableAt.comp _ hd0
  rw [smoothCKRightDirac_eq_reverse_smoothCKDirac hd]
  have hrev : (fun q => CliffordAlgebra.reverse (generalizedCKOrderAnalyticRight n k P t₀ a q)) =
      generalizedCKOrderAnalytic n k P t₀ a := by
    funext q; simp [generalizedCKOrderAnalyticRight]
  rw [hrev, (hmon (t, x) hp).2, map_zero]

end CliffordAnalysis
