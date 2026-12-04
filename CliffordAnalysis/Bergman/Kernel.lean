/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.TraceBound
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# The Bergman reproducing formula of the unit ball

[BDS82, 29.7.3, p. 234]: a function `g` monogenic on a neighbourhood of the closed unit ball is
reproduced by integration over the ball against the Bergman kernel. On a homogeneous monogenic
function of degree `k` the operator `m + 1 − 2Γ` of the source is `2k + n` (here `n = m + 1`), so the
kernel at `t = sω₀` is `∑ₖ (2k + n) sᵏ |x|ᵏ K_k(ω₀, x/|x|)`, `K_k` the monogenic kernel of
`Spherical/MonogenicKernel.lean`. This file proves the formula with the series integrated termwise,

`g(sω₀) = ∑ₖ (2k + n) sᵏ ∫_{B(0,1)} Mₖ(x)‾ g(x) dx`,

where `Mₖ ∈ M_k` restricts on the sphere to `K_k(·, ω₀)`, so that `Mₖ(x)‾ = |x|ᵏ K_k(ω₀, x/|x|)`
(`cliffordConj_sphericalMonogenicKernel`); then, the series converging uniformly on the closed ball,
with the kernel `𝔅(x) = ∑ₖ (2k + n) sᵏ Mₖ(x)‾` under one integral: `g(sω₀) = ∫_{B(0,1)} 𝔅(x) g(x) dx`;
and in closed form, `𝔅 = (n + 2E) S` with `S(x) = (1 + s ω₀ x)/(σ |s x − ω₀|ⁿ)` the conjugate Cauchy
kernel and `E` the Euler operator, which is the source's `m + 1 − 2Γ` on these terms; inverting
`n + 2E` along rays, `S(x) = ½ ∫₀¹ τ^{n/2 − 1} 𝔅(τx) dτ` [BDS82, 29.7.4].

## The argument

On the sphere of radius `ρ < 1`, `∫ K_k(ω₀, η) g(ρη) dσ(η)` is the value at `ω₀` of `P(k)` of the
trace (`sphericalMonogenicProjection_sphereContinuousL2`), which is `ρᵏ (Qₖ/k!)(ω₀)`, `Qₖ` the
Taylor terms of `g` at `0`. In polar coordinates the `k`-th term then integrates to
`∫₀¹ ρ^{n−1} ρ^{2k} dρ · (Qₖ/k!)(ω₀) = (Qₖ/k!)(ω₀) / (2k + n)`, and the Taylor series of `g` at `sω₀`
is `∑ₖ sᵏ (Qₖ/k!)(ω₀)`.

## Main results

* `sphereIntegral_sphericalMonogenicKernel_mul_trace` — `∫ K_k(ω, η) g(ρη) dσ(η) = ρᵏ (Qₖ/k!)(ω)`.
* `setIntegral_euclideanBall_cliffordConj_mul` — `∫_{B(0,r)} Mₖ(x)‾ g(x) dx = r^{2k+n}/(2k + n) · (Qₖ/k!)(ω₀)`.
* `hasSum_bergman_euclideanBall` — the Bergman reproducing formula, termwise, `n ≥ 3`.
* `bergmanKernel`, `cliffordCoordinatesL2_eq_setIntegral_bergmanKernel` — **the Bergman kernel
  reproduces** `g`, `n ≥ 3`.
* `conjCauchyKernelBall`, `hasSum_pow_smul_cliffordConj_realize` — `∑ₖ sᵏ Mₖ(x)‾ = S(x)`.
* `bergmanKernel_eq_conjCauchyKernelBall` — **the closed form** `𝔅(x) = n S(x) + 2 (d/dt) S(tx)|_{t=1}`.
* `conjCauchyKernelBall_eq_integral_bergmanKernel` — **the Szegő kernel from the Bergman kernel**,
  `S(x) = ½ ∫₀¹ τ^{n/2 − 1} 𝔅(τx) dτ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **The monogenic kernel against a trace**, `n ≥ 3`: for `g` `C²` and monogenic on an open
`Ω ⊇ B(0, R)`, `Qₖ ∈ M_k` realizing its Taylor terms at `0`, and `0 ≤ ρ < R`,
`∫ K_k(ω, η) g(ρη) dσ(η) = ρᵏ (Qₖ/k!)(ω)` at every `ω`: the integral is the continuous
representative of `P(k)` of the trace, whose components are `ρᵏ (Qₖ/k!)|_S`. -/
theorem sphereIntegral_sphericalMonogenicKernel_mul_trace (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ}
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < R)
    (hc : Continuous (sphereCoordinates fun η : unitSphere n => g (euclideanSpaceEquiv n (ρ • (η : 𝔼)))))
    (k : ℕ) (ω : unitSphere n) :
    sphereIntegral (fun η => sphericalMonogenicKernel n k ω η *
        g (euclideanSpaceEquiv n (ρ • (η : 𝔼)))) =
      ρ ^ k • sphereRestrict n (((k.factorial : ℝ))⁻¹ • Q k) ω := by
  have hc2 : (2 * k + n - 2 : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith
  set G : C(unitSphere n, EuclideanCliffordCoordinates n) := ⟨_, hc⟩
  have hG : ∀ η : unitSphere n, G η = cliffordCoordinatesL2 g (ρ • (η : 𝔼)) := fun η => by
    simp [G, cliffordCoordinatesL2, sphereCoordinates_apply]
  have hGs : ∀ η : unitSphere n, (euclideanCliffordCoordinateEquiv n).symm (G η) =
      g (euclideanSpaceEquiv n (ρ • (η : 𝔼))) := fun η => by
    simp [G, sphereCoordinates_apply]
  -- the component of the trace in `M_k`
  have hcomp := starProjection_sphericalDiracPiece_of_tendsto
    (b := fun j => ρ ^ j • sphereRestrictL2 n (((j.factorial : ℝ))⁻¹ • Q j))
    (fun j => Submodule.smul_mem _ _
      (show sphereRestrictL2 n (((j.factorial : ℝ))⁻¹ • Q j) ∈ sphericalDiracPiece n (.inl j) from
        ⟨_, Submodule.smul_mem _ _ (hQ j), rfl⟩))
    ((tendsto_sphereRestrictL2_sum_cliffordTaylorTerm (by omega) hΩ hg hD hB hρ0 hρ G hG hQ
      hQT).congr fun N => by simp only [map_sum, map_smul, smul_smul, mul_comm]) (.inl k)
  have hP := sphericalMonogenicProjection_sphereContinuousL2 (by omega) hc2 G
  have hL2 : sphereRestrictL2 n (sphericalMonogenicKernelPoly n k G) =
      sphereRestrictL2 n (ρ ^ k • ((k.factorial : ℝ))⁻¹ • Q k) := by
    rw [← hP, map_smul]
    exact hcomp
  have h := congrFun (sphereRestrict_eq_of_sphereRestrictL2_eq hL2) ω
  rw [sphereRestrict_sphericalMonogenicKernelPoly] at h
  simp only [hGs] at h
  rw [h, map_smul, Pi.smul_apply]

/-- **The `k`-th Bergman term on a ball**, `n ≥ 3`: for `g` as in
`sphereIntegral_sphericalMonogenicKernel_mul_trace`, `Mₖ ∈ M_k` restricting to `K_k(·, ω₀)` and
`0 < r < R`, `∫_{B(0,r)} Mₖ(x)‾ g(x) dx = r^{2k+n}/(2k + n) · (Qₖ/k!)(ω₀)`, in coordinates. On the
sphere of radius `ρ`, `Mₖ(ρη)‾ = ρᵏ K_k(ω₀, η)` (`cliffordConj_sphericalMonogenicKernel`), so it
contributes `ρ^{n−1} ρᵏ ρᵏ (Qₖ/k!)(ω₀)`. -/
theorem setIntegral_euclideanBall_cliffordConj_mul (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ}
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {Q : ℕ → CliffordPolynomial n} (hQ : ∀ k, Q k ∈ homogeneousMonogenicSubmodule n k)
    (hQT : ∀ k, cliffordPolynomialRealize n (Q k) = cliffordTaylorTerm g 0 k) {k : ℕ}
    {M : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k) (ω₀ : unitSphere n)
    (hMK : ∀ ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n M ω) {r : ℝ} (hr0 : 0 < r)
    (hr : r < R) :
    ∫ x in euclideanBall 0 r, euclideanCliffordCoordinateEquiv n
        (cliffordConj (cliffordPolynomialRealize n M x) * g x) =
      (r ^ (2 * k + n) / (2 * k + n)) • euclideanCliffordCoordinateEquiv n
        (sphereRestrict n (((k.factorial : ℝ))⁻¹ • Q k) ω₀) := by
  have hn0 : 0 < n := by omega
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  obtain ⟨F, hFdef⟩ : ∃ F : EuclideanPoint n → EuclideanCliffordCoordinates n,
      F = fun x => E (cliffordConj (cliffordPolynomialRealize n M x) * g x) := ⟨_, rfl⟩
  rw [← hFdef]
  -- continuity and integrability
  have hMc : Continuous (cliffordCoordinates (cliffordPolynomialRealize n M)) :=
    (cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth M)).continuous
  have hFc : ContinuousOn F Ω := by
    have h := (((cliffordMulCoord n).continuous.comp
      ((cliffordConjCoord n).continuous.comp hMc)).continuousOn (s := Ω)).clm_apply hg.continuousOn
    refine h.congr fun x _ => ?_
    simp only [hFdef, Function.comp_apply, cliffordCoordinates_apply, cliffordConjCoord_apply,
      cliffordMulCoord_apply, E]
  have hK : e '' closedBall (0 : 𝔼) r ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact hB (closedBall_subset_ball hr hy)
  have hint : IntegrableOn F (euclideanBall 0 r) := by
    refine ((hFc.mono hK).integrableOn_compact ((isCompact_closedBall (0 : 𝔼) r).image
      e.continuous)).mono_set fun x hx => ?_
    refine ⟨e.symm x, ?_, by simp⟩
    rw [mem_closedBall, dist_zero_right, ← euclideanNorm_euclideanSpaceEquiv]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
    exact le_of_lt (by simpa [euclideanBall] using hx)
  -- the spheres
  set v := E (sphereRestrict n (((k.factorial : ℝ))⁻¹ • Q k) ω₀)
  have hsphere : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      ρ ^ (n - 1) • ∫ ω, F (0 + ρ • e ω) ∂sphereMeasure n = ρ ^ (2 * k + (n - 1)) • v :=
    fun ρ hρ => by
      have hc : Continuous (sphereCoordinates fun η : unitSphere n => g (e (ρ • (η : 𝔼)))) :=
        hg.continuousOn.comp_continuous (e.continuous.comp (continuous_subtype_val.const_smul ρ))
          fun ω => hB (by
            rw [mem_ball_zero_iff, norm_smul, mem_unitSphere_iff.1 ω.2, mul_one, Real.norm_eq_abs,
              abs_of_pos hρ.1]
            exact hρ.2.trans hr)
      have h1 := sphereIntegral_sphericalMonogenicKernel_mul_trace hn hΩ hg hD hB hQ hQT hρ.1.le
        (hρ.2.trans hr) hc k ω₀
      have hpt : ∀ ω : unitSphere n, F (0 + ρ • e ω) =
          sphereCoordinates (fun η : unitSphere n => ρ ^ k • (sphericalMonogenicKernel n k ω₀ η *
            g (e (ρ • (η : 𝔼))))) ω := fun ω => by
        have hR : cliffordPolynomialRealize n M (e (ρ • (ω : 𝔼))) =
            ρ ^ k • sphereRestrict n M ω := by
          rw [map_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous
            ((mem_homogeneousMonogenicSubmodule _).1 hM).1, sphereRestrict_apply]
        rw [sphereCoordinates_apply, hFdef, zero_add, ← map_smul]
        beta_reduce
        rw [hR, map_smul, ← hMK ω, cliffordConj_sphericalMonogenicKernel hn, smul_mul_assoc]
      simp only [hpt]
      rw [← euclideanCliffordCoordinateEquiv_sphereIntegral, sphereIntegral_smul, h1, smul_smul,
        map_smul, smul_smul, ← pow_add, ← pow_add]
      congr 2
      omega
  rw [setIntegral_euclideanBall_of_integrableOn hn0 hint, setIntegral_congr_fun measurableSet_Ioo
    hsphere, integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr0.le, integral_pow,
    show 2 * k + (n - 1) + 1 = 2 * k + n by omega]
  have hc : ((2 * k + (n - 1) : ℕ) : ℝ) + 1 = 2 * k + n := by
    rw [show 2 * k + (n - 1) = 2 * k + n - 1 by omega, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hc, zero_pow (by omega), sub_zero]

/-- **The Bergman reproducing formula of the unit ball** [BDS82, 29.7.3, p. 234], `n ≥ 3`, with the
kernel series integrated termwise: for `g` `C²` and monogenic on an open `Ω ⊇ B(0, R)`, `R > 1`,
`ω₀ ∈ S^{n−1}`, `Mₖ ∈ M_k` restricting on the sphere to `K_k(·, ω₀)` and `0 ≤ s < 1`,
`g(sω₀) = ∑ₖ (2k + n) sᵏ ∫_{B(0,1)} Mₖ(x)‾ g(x) dx`, in coordinates. Here
`Mₖ(x)‾ = |x|ᵏ K_k(ω₀, x/|x|)`, and `(2k + n)` is the source's `m + 1 − 2Γ` on the `k`-th term. -/
theorem hasSum_bergman_euclideanBall (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ} (hR : 1 < R)
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) :
    HasSum (fun k : ℕ => ((2 * k + n : ℝ) * s ^ k) • ∫ x in euclideanBall 0 1,
        euclideanCliffordCoordinateEquiv n (cliffordConj (cliffordPolynomialRealize n (M k) x) * g x))
      (cliffordCoordinatesL2 g (s • (ω₀ : 𝔼))) := by
  have h0 : euclideanSpaceEquiv n (0 : 𝔼) ∈ Ω := hB (mem_ball_self (zero_lt_one.trans hR))
  choose Q hQ hQT using fun k =>
    exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm (by omega) hΩ hg hD h0 k
  have hx : s • (ω₀ : 𝔼) ∈ ball (0 : 𝔼) R := by
    rw [mem_ball_zero_iff, norm_smul, mem_unitSphere_iff.1 ω₀.2, mul_one, Real.norm_eq_abs,
      abs_of_nonneg hs0]
    exact hs.trans hR
  have hT := hasSum_cliffordTaylorTerm_of_ball_subset (by omega) hΩ hg hD hB hx
  refine hT.congr_fun fun k => ?_
  have hpos : (0 : ℝ) < 2 * k + n := by positivity
  rw [setIntegral_euclideanBall_cliffordConj_mul hn hΩ hg hD hB hQ hQT (hM k) ω₀ (hMK k) one_pos hR,
    one_pow, smul_smul, show (2 * k + n : ℝ) * s ^ k * (1 / (2 * k + n)) = s ^ k by field_simp,
    sub_zero, sphereRestrict_apply, map_smul, Pi.smul_apply, map_smul, smul_comm]
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, ← hQT k, map_smul,
    cliffordPolynomialRealize_smul_of_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).1]

/-- **The Bergman terms are bounded on the closed ball by the kernel**: if `|K_k(ω₀, ·)| ≤ Bₖ` on the
sphere and `Mₖ ∈ M_k` restricts to `K_k(·, ω₀)`, then `|Mₖ(x)| ≤ Bₖ` for `|x| ≤ 1`, `n ≥ 3`: with
`x = |x| η`, `Mₖ(x)‾ = |x|ᵏ K_k(ω₀, η)` (`cliffordConj_sphericalMonogenicKernel`). -/
theorem norm_cliffordConj_realize_le (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {B : ℕ → ℝ}
    (hB : ∀ k η, ‖euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω₀ η)‖ ≤ B k)
    (k : ℕ) (y : 𝔼) (hy : ‖y‖ ≤ 1) :
    ‖euclideanCliffordCoordinateEquiv n
      (cliffordConj (cliffordPolynomialRealize n (M k) (euclideanSpaceEquiv n y)))‖ ≤ B k := by
  obtain ⟨η, hη⟩ := exists_eq_norm_smul_unitSphere (by omega) y
  rw [hη, map_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous
    ((mem_homogeneousMonogenicSubmodule _).1 (hM k)).1, ← sphereRestrict_apply, ← hMK k η,
    map_smul, cliffordConj_sphericalMonogenicKernel hn, map_smul, norm_smul, norm_pow, norm_norm]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)).trans (hB k η)

/-- **A bound for the Bergman terms, summable against the weights**, `n ≥ 3`, `0 ≤ s < 1`: some
`Bₖ ≥ 0` bounds `K_k(ω₀, ·)` on the sphere with `∑ₖ (2k + n) sᵏ Bₖ < ∞`; the bound of
`exists_norm_sphericalMonogenicKernel_le` at the radius `(1 + s)/2`, since `(2k + n) (2s/(1 + s))ᵏ` is
summable. -/
theorem exists_bergmanKernel_bound (hn : 3 ≤ n) (ω₀ : unitSphere n) {s : ℝ} (hs0 : 0 ≤ s)
    (hs : s < 1) : ∃ B : ℕ → ℝ, (∀ k, 0 ≤ B k) ∧
      Summable (fun k : ℕ => (2 * k + n : ℝ) * s ^ k * B k) ∧
      ∀ k η, ‖euclideanCliffordCoordinateEquiv n (sphericalMonogenicKernel n k ω₀ η)‖ ≤ B k := by
  set r' : ℝ := (1 + s) / 2 with hr'def
  have hr'0 : 0 < r' := by positivity
  have hr' : |r'| < 1 := by rw [abs_of_nonneg hr'0.le, hr'def]; linarith
  obtain ⟨Bk, hBs, hBk⟩ := exists_norm_sphericalMonogenicKernel_le hn ω₀ hr'
  have hB0 : ∀ k, 0 ≤ Bk k := fun k => (norm_nonneg _).trans (hBk k ω₀)
  refine ⟨Bk, hB0, ?_, hBk⟩
  set q : ℝ := s / r'
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hr'0).2 (by rw [hr'def]; linarith)
  have ha : Summable fun k : ℕ => (2 * k + n : ℝ) * q ^ k := by
    have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 (r := q)
      (by rwa [Real.norm_of_nonneg hq0])).mul_left 2
    have h2 := (summable_geometric_of_lt_one hq0 hq1).mul_left (n : ℝ)
    refine (h1.add h2).congr fun k => ?_
    simp only [pow_one]
    ring
  have hb : Summable fun k => r' ^ k * Bk k := by
    simpa [abs_of_nonneg hr'0.le] using hBs
  refine (hb.mul_left (∑' k : ℕ, (2 * k + n : ℝ) * q ^ k)).of_nonneg_of_le
    (fun k => mul_nonneg (by positivity) (hB0 k)) fun k => ?_
  have hle : (2 * k + n : ℝ) * q ^ k ≤ ∑' k : ℕ, (2 * k + n : ℝ) * q ^ k :=
    ha.le_tsum k fun j _ => by positivity
  have hcq : (2 * k + n : ℝ) * s ^ k = (2 * k + n : ℝ) * q ^ k * r' ^ k := by
    simp only [q, div_pow]
    field_simp
  rw [hcq, mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (mul_nonneg (by positivity) (hB0 k))

/-- The Bergman kernel of the unit ball at `sω₀`, as the series
`x ↦ ∑ₖ (2k + n) sᵏ Mₖ(x)‾`, `Mₖ ∈ M_k` restricting to `K_k(·, ω₀)`: `Mₖ(x)‾ = |x|ᵏ K_k(ω₀, x/|x|)`. -/
def bergmanKernel (n : ℕ) (M : ℕ → CliffordPolynomial n) (s : ℝ) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm (∑' k : ℕ, ((2 * k + n : ℝ) * s ^ k) •
    euclideanCliffordCoordinateEquiv n (cliffordConj (cliffordPolynomialRealize n (M k) x)))

/-- **The Bergman kernel reproduces monogenic functions** [BDS82, 29.7.3, p. 234], `n ≥ 3`: for `g`
`C²` and monogenic on an open `Ω ⊇ B(0, R)`, `R > 1`, `ω₀ ∈ S^{n−1}`, `Mₖ ∈ M_k` restricting to
`K_k(·, ω₀)` and `0 ≤ s < 1`, `g(sω₀) = ∫_{B(0,1)} 𝔅(x) g(x) dx` with `𝔅 = bergmanKernel n M s`, in
coordinates. The series of `hasSum_bergman_euclideanBall` is integrated under the integral: on the
closed ball `|Mₖ(x)| ≤ sup |K_k(ω₀, ·)|`, summable against `(2k + n) sᵏ`
(`exists_norm_sphericalMonogenicKernel_le` at a radius between `s` and `1`). -/
theorem cliffordCoordinatesL2_eq_setIntegral_bergmanKernel (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    (hg : CliffordContDiffOn 2 g Ω) (hD : Set.EqOn (smoothDirac g) 0 Ω) {R : ℝ} (hR : 1 < R)
    (hB : ball (0 : 𝔼) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) :
    cliffordCoordinatesL2 g (s • (ω₀ : 𝔼)) = ∫ x in euclideanBall 0 1,
      euclideanCliffordCoordinateEquiv n (bergmanKernel n M s x * g x) := by
  have hn0 : 0 < n := by omega
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  set c : ℕ → ℝ := fun k => (2 * k + n : ℝ) * s ^ k
  have hc0 : ∀ k, 0 ≤ c k := fun k => by positivity
  -- the kernel bound
  obtain ⟨Bk, hB0, hcB, hBk⟩ := exists_bergmanKernel_bound hn ω₀ hs0 hs
  have hBall : ∀ y : 𝔼, ‖y‖ ≤ 1 → e y ∈ Ω := fun y hy => hB (mem_ball_zero_iff.2 (hy.trans_lt hR))
  have hMb : ∀ k (y : 𝔼), ‖y‖ ≤ 1 →
      ‖E (cliffordConj (cliffordPolynomialRealize n (M k) (e y)))‖ ≤ Bk k :=
    norm_cliffordConj_realize_le hn ω₀ hM hMK hBk
  -- a bound for `g` on the closed ball
  have hK : e '' closedBall (0 : 𝔼) 1 ⊆ Ω := by
    rintro _ ⟨y, hy, rfl⟩
    exact hBall y (mem_closedBall_zero_iff.1 hy)
  have hKc : IsCompact (e '' closedBall (0 : 𝔼) 1) := (isCompact_closedBall _ _).image e.continuous
  obtain ⟨G, hG⟩ := hKc.exists_bound_of_continuousOn (hg.continuousOn.mono hK)
  have hsub : euclideanBall (0 : EuclideanPoint n) 1 ⊆ e '' closedBall (0 : 𝔼) 1 := fun x hx => by
    refine ⟨e.symm x, ?_, by simp [e]⟩
    rw [mem_closedBall, dist_zero_right, ← euclideanNorm_euclideanSpaceEquiv]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
    exact le_of_lt (by simpa [euclideanBall] using hx)
  have hnorm : ∀ x ∈ euclideanBall (0 : EuclideanPoint n) 1, ‖e.symm x‖ ≤ 1 := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hsub hx
    simpa using mem_closedBall_zero_iff.1 hy
  -- the terms
  set F : ℕ → EuclideanPoint n → EuclideanCliffordCoordinates n := fun k x =>
    c k • E (cliffordConj (cliffordPolynomialRealize n (M k) x) * g x)
  have hFc : ∀ k, ContinuousOn (F k) Ω := fun k => by
    have hMc : Continuous (cliffordCoordinates (cliffordPolynomialRealize n (M k))) :=
      (cliffordSmooth_iff.1 (cliffordPolynomialRealize_smooth (M k))).continuous
    have h := ((((cliffordMulCoord n).continuous.comp ((cliffordConjCoord n).continuous.comp
      hMc)).continuousOn (s := Ω)).clm_apply hg.continuousOn).const_smul (c k)
    refine h.congr fun x _ => ?_
    simp only [F, Function.comp_apply, cliffordCoordinates_apply, cliffordConjCoord_apply,
      cliffordMulCoord_apply, E, Pi.smul_apply]
  have hFi : ∀ k, IntegrableOn (F k) (euclideanBall 0 1) := fun k =>
    ((hFc k).mono hK).integrableOn_compact hKc |>.mono_set hsub
  have hbound : ∀ k, ∀ x ∈ euclideanBall (0 : EuclideanPoint n) 1,
      ‖F k x‖ ≤ c k * Bk k * (‖cliffordMulCoord n‖ * G) := fun k x hx => by
    have hx' := hnorm x hx
    have hgx : ‖cliffordCoordinates g x‖ ≤ G := hG x (hsub hx)
    have hMx := hMb k (e.symm x) hx'
    simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hMx
    change ‖c k • E (cliffordConj (cliffordPolynomialRealize n (M k) x) * g x)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hc0 k), ← cliffordMulCoord_apply]
    refine (mul_le_mul_of_nonneg_left ?_ (hc0 k)).trans_eq (mul_assoc _ _ _).symm
    refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
    rw [← cliffordCoordinates_apply]
    calc ‖cliffordMulCoord n‖ * ‖E (cliffordConj (cliffordPolynomialRealize n (M k) x))‖ *
          ‖cliffordCoordinates g x‖ ≤ ‖cliffordMulCoord n‖ * Bk k * G :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMx (cliffordMulCoord n).opNorm_nonneg) hgx
            (norm_nonneg _) (mul_nonneg (cliffordMulCoord n).opNorm_nonneg (hB0 k))
      _ = Bk k * (‖cliffordMulCoord n‖ * G) := by ring
  -- the kernel converges on the ball
  have hsumx : ∀ x ∈ euclideanBall (0 : EuclideanPoint n) 1, HasSum (fun k => F k x)
      (E (bergmanKernel n M s x * g x)) := fun x hx => by
    have hx' := hnorm x hx
    have hS : Summable fun k : ℕ => c k • E (cliffordConj (cliffordPolynomialRealize n (M k) x)) := by
      refine Summable.of_norm_bounded hcB fun k => ?_
      rw [norm_smul, Real.norm_of_nonneg (hc0 k)]
      have hMx := hMb k (e.symm x) hx'
      simp only [e, ContinuousLinearEquiv.apply_symm_apply] at hMx
      exact mul_le_mul_of_nonneg_left hMx (hc0 k)
    have h := hS.hasSum.mapL ((cliffordMulCoord n).flip (E (g x)))
    rw [bergmanKernel, ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply]
    refine h.congr_fun fun k => ?_
    simp only [F, ContinuousLinearMap.flip_apply, map_smul,
      cliffordMulCoord_apply, E]
  -- dominated convergence
  have hvol : volume (euclideanBall (0 : EuclideanPoint n) 1) < ⊤ :=
    (measure_mono hsub).trans_lt hKc.measure_lt_top
  have : IsFiniteMeasure (volume.restrict (euclideanBall (0 : EuclideanPoint n) 1)) :=
    isFiniteMeasure_restrict.2 hvol.ne
  have hms := measurableSet_euclideanBall (0 : EuclideanPoint n) 1
  have hDCT := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (euclideanBall (0 : EuclideanPoint n) 1)) (F := F)
    (f := fun x => E (bergmanKernel n M s x * g x))
    (fun k _ => c k * Bk k * (‖cliffordMulCoord n‖ * G)) (fun k => (hFi k).aestronglyMeasurable)
    (fun k => (ae_restrict_iff' hms).2 (Eventually.of_forall (hbound k)))
    (Eventually.of_forall fun _ => hcB.mul_right _) (integrable_const _)
    ((ae_restrict_iff' hms).2 (Eventually.of_forall hsumx))
  have hterm := hasSum_bergman_euclideanBall hn hΩ hg hD hR hB ω₀ hM hMK hs0 hs
  refine hterm.unique (hDCT.congr_fun fun k => ?_)
  simp only [F, integral_smul, c]
  rfl

/-! ## The closed form -/

/-- `|aω − η| = |aη − ω|` for unit vectors `ω`, `η`: both squares are `a² − 2a⟨ω, η⟩ + 1`. -/
theorem norm_smul_sub_comm_of_mem_unitSphere (ω η : unitSphere n) (a : ℝ) :
    ‖a • (ω : 𝔼) - η‖ = ‖a • (η : 𝔼) - ω‖ := by
  have hω := mem_unitSphere_iff.1 ω.2
  have hη := mem_unitSphere_iff.1 η.2
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, hω, hη, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm]

/-- The conjugate Cauchy kernel of the unit ball at `sω₀`, as a function of `x`:
`(1 + s ω₀ x) / (σ(S^{n−1}) |s x − ω₀|ⁿ)`. -/
def conjCauchyKernelBall (n : ℕ) (ω₀ : unitSphere n) (s : ℝ) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  ((sphereMeasure n).real Set.univ *
      ‖s • (euclideanSpaceEquiv n).symm x - (ω₀ : EuclideanSpace ℝ (Fin n))‖ ^ n)⁻¹ •
    (1 + s • (CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n ω₀) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) x))

/-- **The conjugate Cauchy kernel as the series of the Bergman terms without their weights**,
`n ≥ 3`: for `Mₖ ∈ M_k` restricting to `K_k(·, ω₀)` and `s |x| < 1`,
`∑ₖ sᵏ Mₖ(x)‾ = (1 + s ω₀ x) / (σ |s x − ω₀|ⁿ)`: with `x = |x| η`, `Mₖ(x)‾ = |x|ᵏ K_k(ω₀, η)`, and
the series is that of the Cauchy kernel at `r = s|x|` (`hasSum_pow_smul_sphericalMonogenicKernel`). -/
theorem hasSum_pow_smul_cliffordConj_realize (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (x : EuclideanPoint n) (hx : |s| * ‖(euclideanSpaceEquiv n).symm x‖ < 1) :
    HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (s ^ k • cliffordConj (cliffordPolynomialRealize n (M k) x)))
      (euclideanCliffordCoordinateEquiv n (conjCauchyKernelBall n ω₀ s x)) := by
  set e := euclideanSpaceEquiv n
  set y := e.symm x
  obtain ⟨η, hη⟩ := exists_eq_norm_smul_unitSphere (by omega) y
  have hxy : x = e (‖y‖ • (η : 𝔼)) := by rw [← hη]; simp [y]
  have ha : |s * ‖y‖| < 1 := by rwa [abs_mul, abs_norm]
  have h := hasSum_pow_smul_sphericalMonogenicKernel hn ω₀ η ha
  convert h using 2 with k
  · rw [hxy, e.map_smul, cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 (hM k)).1, ← sphereRestrict_apply, ← hMK k η]
    simp only [map_smul, cliffordConj_sphericalMonogenicKernel hn, smul_smul, mul_pow]
  · have h1 : s • e.symm x = (s * ‖y‖) • (η : 𝔼) := by
      change s • y = _
      conv_lhs => rw [hη]
      rw [smul_smul]
    have h2 : CliffordAlgebra.ι (euclideanQuadraticForm n) x =
        ‖y‖ • CliffordAlgebra.ι (euclideanQuadraticForm n) (e η) := by
      rw [hxy, e.map_smul, map_smul]
    rw [conjCauchyKernelBall, norm_smul_sub_comm_of_mem_unitSphere, h1, h2, mul_smul_comm, smul_smul]

/-- **The Bergman kernel in closed form** [BDS82, 29.7.3, p. 234], `n ≥ 3`: on the closed unit ball,
`𝔅(x) = n S(x) + 2 (d/dt) S(tx)|_{t=1}`, `S(x) = (1 + s ω₀ x)/(σ |s x − ω₀|ⁿ)` the conjugate Cauchy
kernel (`conjCauchyKernelBall`): `(n + 2E) S`, `E` the Euler operator, which on the `k`-th term
`sᵏ Mₖ(x)‾`, homogeneous of degree `k`, is `2k + n` — the source's `m + 1 − 2Γ` applied to its Cauchy
kernel. The series `∑ₖ tᵏ sᵏ Mₖ(x)‾ = S(tx)` is differentiated termwise in `t` near `1`. -/
theorem bergmanKernel_eq_conjCauchyKernelBall (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) (x : EuclideanPoint n) (hx : ‖(euclideanSpaceEquiv n).symm x‖ ≤ 1) :
    euclideanCliffordCoordinateEquiv n (bergmanKernel n M s x) =
      (n : ℝ) • euclideanCliffordCoordinateEquiv n (conjCauchyKernelBall n ω₀ s x) +
        (2 : ℝ) • deriv (fun t : ℝ =>
          euclideanCliffordCoordinateEquiv n (conjCauchyKernelBall n ω₀ s (t • x))) 1 := by
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  set a : ℕ → EuclideanCliffordCoordinates n := fun k =>
    E (s ^ k • cliffordConj (cliffordPolynomialRealize n (M k) x))
  -- the kernel bound
  set r' : ℝ := (1 + s) / 2 with hr'def
  have hr'0 : 0 < r' := by positivity
  have hr' : |r'| < 1 := by rw [abs_of_nonneg hr'0.le, hr'def]; linarith
  obtain ⟨Bk, hBs, hBk⟩ := exists_norm_sphericalMonogenicKernel_le hn ω₀ hr'
  have hB0 : ∀ k, 0 ≤ Bk k := fun k => (norm_nonneg _).trans (hBk k ω₀)
  have hb : Summable fun k => r' ^ k * Bk k := by simpa [abs_of_nonneg hr'0.le] using hBs
  have ha : ∀ k, ‖a k‖ ≤ s ^ k * Bk k := fun k => by
    have h := norm_cliffordConj_realize_le hn ω₀ hM hMK hBk k (e.symm x) hx
    simp only [e, ContinuousLinearEquiv.apply_symm_apply] at h
    simp only [a, E, map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hs0 k)]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hs0 k)
  -- the series in `t`
  have hterm : ∀ (t : ℝ) (k : ℕ), E (s ^ k • cliffordConj (cliffordPolynomialRealize n (M k) (t • x))) =
      t ^ k • a k := fun t k => by
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 (hM k)).1]
    simp only [a, map_smul]
    rw [smul_comm]
  set ρ₁ : ℝ := (s + r') / 2 with hρ₁def
  have hρ₁ : s < ρ₁ ∧ ρ₁ < r' := by constructor <;> rw [hρ₁def] <;> rw [hr'def] <;> linarith
  have hρ₁0 : 0 < ρ₁ := hs0.trans_lt hρ₁.1
  set U : Set ℝ := {t | 0 < t ∧ t * s < ρ₁}
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_id).inter (isOpen_lt (continuous_id.mul continuous_const)
      continuous_const)
  have hUc : Convex ℝ U := by
    rw [show U = Set.Ioi 0 ∩ {t | t * s < ρ₁} by ext; simp [U]]
    refine (convex_Ioi (0 : ℝ)).inter ?_
    exact (convex_halfSpace_lt (f := fun t : ℝ => t * s) ⟨fun _ _ => add_mul _ _ _,
      fun c t => by simp [smul_eq_mul, mul_assoc]⟩ ρ₁)
  have h1U : (1 : ℝ) ∈ U := ⟨one_pos, by rw [one_mul]; exact hρ₁.1⟩
  have hSum : ∀ t ∈ U, HasSum (fun k => t ^ k • a k)
      (E (conjCauchyKernelBall n ω₀ s (t • x))) := fun t ht => by
    have hxt : |s| * ‖e.symm (t • x)‖ < 1 := by
      rw [map_smul, norm_smul, Real.norm_of_nonneg ht.1.le, abs_of_nonneg hs0]
      calc s * (t * ‖e.symm x‖) ≤ s * t := by
            exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht.1.le hx) hs0
        _ = t * s := mul_comm _ _
        _ < 1 := ht.2.trans (hρ₁.2.trans (by rw [hr'def]; linarith))
    have h := hasSum_pow_smul_cliffordConj_realize hn ω₀ hM hMK (t • x) hxt
    convert h using 1
    funext k
    exact (hterm t k).symm
  -- the derivatives
  set q : ℝ := ρ₁ / r'
  have hq0 : 0 < q := div_pos hρ₁0 hr'0
  have hq1 : q < 1 := (div_lt_one hr'0).2 hρ₁.2
  have hkq : Summable fun k : ℕ => (k : ℝ) * q ^ k :=
    by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := q) (by
      rwa [Real.norm_of_nonneg hq0.le])
  set u : ℕ → ℝ := fun k => (k : ℝ) * ρ₁ ^ (k - 1) * Bk k
  have hu : Summable u := by
    refine ((hb.mul_left ((∑' k : ℕ, (k : ℝ) * q ^ k) / ρ₁))).of_nonneg_of_le
      (fun k => mul_nonneg (mul_nonneg k.cast_nonneg (pow_nonneg hρ₁0.le _)) (hB0 k)) fun k => ?_
    have hle : (k : ℝ) * q ^ k ≤ ∑' k : ℕ, (k : ℝ) * q ^ k :=
      hkq.le_tsum k fun j _ => by positivity
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [u, Nat.cast_zero, zero_mul]
      exact mul_nonneg (div_nonneg (tsum_nonneg fun j => by positivity) hρ₁0.le)
        (mul_nonneg (pow_nonneg hr'0.le _) (hB0 _))
    have hpow : ρ₁ ^ (k - 1) = q ^ k * r' ^ k / ρ₁ := by
      rw [show q ^ k * r' ^ k = ρ₁ ^ k by rw [div_pow]; field_simp,
        show k = k - 1 + 1 from (Nat.sub_add_cancel hk).symm, pow_succ]
      field_simp
      rw [Nat.sub_add_cancel hk]
    calc u k = ((k : ℝ) * q ^ k) / ρ₁ * (r' ^ k * Bk k) := by
          simp only [u, hpow]; ring
      _ ≤ (∑' k : ℕ, (k : ℝ) * q ^ k) / ρ₁ * (r' ^ k * Bk k) := by
          gcongr
          exact mul_nonneg (pow_nonneg hr'0.le _) (hB0 k)
  have hderiv : ∀ k (t : ℝ), HasDerivAt (fun t : ℝ => t ^ k • a k)
      (((k : ℝ) * t ^ (k - 1)) • a k) t := fun k t => by
    simpa using (hasDerivAt_pow k t).smul_const (a k)
  have hbound : ∀ k : ℕ, ∀ t ∈ U, ‖((k : ℝ) * t ^ (k - 1)) • a k‖ ≤ u k := fun k t ht => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [u]
    rw [norm_smul, Real.norm_of_nonneg (by have := ht.1.le; positivity)]
    have hts : t ^ (k - 1) * s ^ k ≤ ρ₁ ^ (k - 1) := by
      calc t ^ (k - 1) * s ^ k = (t * s) ^ (k - 1) * s := by
            rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk]
        _ ≤ ρ₁ ^ (k - 1) * 1 := by
            gcongr
            · exact mul_nonneg ht.1.le hs0
            · exact ht.2.le
        _ = ρ₁ ^ (k - 1) := mul_one _
    calc (k : ℝ) * t ^ (k - 1) * ‖a k‖ ≤ (k : ℝ) * t ^ (k - 1) * (s ^ k * Bk k) := by
          gcongr
          · have := ht.1.le; positivity
          · exact ha k
      _ = (k : ℝ) * (t ^ (k - 1) * s ^ k) * Bk k := by ring
      _ ≤ (k : ℝ) * ρ₁ ^ (k - 1) * Bk k := by
          gcongr
          exact hB0 k
  have hD := hasDerivAt_tsum_of_isPreconnected hu hUo hUc.isPreconnected
    (fun k t _ => hderiv k t) hbound h1U (hSum 1 h1U).summable h1U
  have hEq : (fun t : ℝ => E (conjCauchyKernelBall n ω₀ s (t • x))) =ᶠ[𝓝 1]
      fun t => ∑' k, t ^ k • a k :=
    Filter.eventually_of_mem (hUo.mem_nhds h1U) fun t ht => (hSum t ht).tsum_eq.symm
  rw [(hD.congr_of_eventuallyEq hEq).deriv]
  -- the kernel
  have hS1 := hSum 1 h1U
  simp only [one_pow, one_smul, one_smul] at hS1
  have hkS : Summable fun k : ℕ => (k : ℝ) • a k := by
    refine Summable.of_norm_bounded hu fun k => ?_
    simpa using hbound k 1 h1U
  rw [bergmanKernel, LinearEquiv.apply_symm_apply, ← hS1.tsum_eq]
  simp only [one_pow, mul_one]
  rw [← tsum_const_smul'', ← tsum_const_smul'',
    ← (hS1.summable.const_smul _).tsum_add (hkS.const_smul _)]
  refine tsum_congr fun k => ?_
  simp only [map_smul, smul_smul, a, E]
  rw [← add_smul]
  congr 1
  ring

/-- **The Szegő kernel from the Bergman kernel** [BDS82, 29.7.4, p. 237], `n ≥ 3`: on the closed unit
ball, `S(x) = ½ ∫₀¹ τ^{n/2 − 1} 𝔅(τx) dτ`, the inverse of `𝔅 = (n + 2E) S` along rays
(`bergmanKernel_eq_conjCauchyKernelBall`); on the `k`-th term, `∫₀¹ τ^{n/2 − 1 + k} (2k + n) dτ = 2`. The
source writes it as `S(u, t) = |u|^{−(m+1)/2}/2 ∫₀^{|u|} r^{(m+1)/2 − 1} B(r u/|u|, t) dr`. -/
theorem conjCauchyKernelBall_eq_integral_bergmanKernel (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) (x : EuclideanPoint n) (hx : ‖(euclideanSpaceEquiv n).symm x‖ ≤ 1) :
    euclideanCliffordCoordinateEquiv n (conjCauchyKernelBall n ω₀ s x) =
      (1 / 2 : ℝ) • ∫ τ in Set.Ioo (0 : ℝ) 1,
        τ ^ ((n : ℝ) / 2 - 1) • euclideanCliffordCoordinateEquiv n (bergmanKernel n M s (τ • x)) := by
  set e := euclideanSpaceEquiv n
  set E := euclideanCliffordCoordinateEquiv n
  set a : ℕ → EuclideanCliffordCoordinates n := fun k =>
    E (s ^ k • cliffordConj (cliffordPolynomialRealize n (M k) x))
  set r : ℝ := (n : ℝ) / 2 - 1 with hrdef
  have hr0 : 0 ≤ r := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hrdef]; linarith
  obtain ⟨Bk, hB0, hcB, hBk⟩ := exists_bergmanKernel_bound hn ω₀ hs0 hs
  have ha : ∀ k, ‖a k‖ ≤ s ^ k * Bk k := fun k => by
    have h := norm_cliffordConj_realize_le hn ω₀ hM hMK hBk k (e.symm x) hx
    simp only [e, ContinuousLinearEquiv.apply_symm_apply] at h
    simp only [a, E, map_smul, norm_smul, Real.norm_of_nonneg (pow_nonneg hs0 k)]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hs0 k)
  -- the kernel along the ray
  have hray : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, HasSum (fun k : ℕ => ((2 * k + n : ℝ) * τ ^ k) • a k)
      (E (bergmanKernel n M s (τ • x))) := fun τ hτ => by
    have hterm : ∀ k : ℕ, ((2 * k + n : ℝ) * s ^ k) •
        E (cliffordConj (cliffordPolynomialRealize n (M k) (τ • x))) =
        ((2 * k + n : ℝ) * τ ^ k) • a k := fun k => by
      rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
        ((mem_homogeneousMonogenicSubmodule _).1 (hM k)).1]
      simp only [a, map_smul, smul_smul]
      congr 1
      ring
    have hS : Summable fun k : ℕ => ((2 * k + n : ℝ) * τ ^ k) • a k := by
      refine Summable.of_norm_bounded hcB fun k => ?_
      have hk : (0 : ℝ) ≤ 2 * k + n := by positivity
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hk (pow_nonneg hτ.1.le k))]
      calc (2 * k + n : ℝ) * τ ^ k * ‖a k‖ ≤ (2 * k + n : ℝ) * 1 * (s ^ k * Bk k) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_one₀ hτ.1.le hτ.2.le) hk) (ha k)
              (norm_nonneg _) (by rw [mul_one]; exact hk)
        _ = (2 * k + n : ℝ) * s ^ k * Bk k := by ring
    rw [bergmanKernel, LinearEquiv.apply_symm_apply]
    convert hS.hasSum using 1
    exact tsum_congr fun k => hterm k
  -- dominated convergence on `(0, 1)`
  set F : ℕ → ℝ → EuclideanCliffordCoordinates n := fun k τ =>
    (τ ^ r * ((2 * k + n : ℝ) * τ ^ k)) • a k
  have hFc : ∀ k, Continuous (F k) := fun k =>
    ((Real.continuous_rpow_const hr0).mul (continuous_const.mul (continuous_pow k))).smul
      continuous_const
  have hbound : ∀ k, ∀ τ ∈ Set.Ioo (0 : ℝ) 1, ‖F k τ‖ ≤ (2 * k + n : ℝ) * s ^ k * Bk k :=
    fun k τ hτ => by
      have h1 : τ ^ r ≤ 1 := Real.rpow_le_one hτ.1.le hτ.2.le hr0
      have h2 : τ ^ k ≤ 1 := pow_le_one₀ hτ.1.le hτ.2.le
      have h0 : 0 ≤ τ ^ r := Real.rpow_nonneg hτ.1.le r
      rw [norm_smul, Real.norm_of_nonneg (by have := hτ.1.le; positivity)]
      calc τ ^ r * ((2 * k + n : ℝ) * τ ^ k) * ‖a k‖ ≤ 1 * ((2 * k + n : ℝ) * 1) * (s ^ k * Bk k) := by
            gcongr
            · have := hτ.1.le; positivity
            · exact ha k
        _ = (2 * k + n : ℝ) * s ^ k * Bk k := by ring
  have hms : MeasurableSet (Set.Ioo (0 : ℝ) 1) := measurableSet_Ioo
  have hDCT := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (F := F) (f := fun τ => τ ^ r • E (bergmanKernel n M s (τ • x)))
    (fun k _ => (2 * k + n : ℝ) * s ^ k * Bk k) (fun k => (hFc k).aestronglyMeasurable)
    (fun k => (ae_restrict_iff' hms).2 (Eventually.of_forall (hbound k)))
    (Eventually.of_forall fun _ => hcB) (integrable_const _)
    ((ae_restrict_iff' hms).2 (Eventually.of_forall fun τ hτ => by
      have h := (hray τ hτ).const_smul (τ ^ r)
      simpa only [F, smul_smul] using h))
  -- the terms
  have hint : ∀ k : ℕ, ∫ τ in Set.Ioo (0 : ℝ) 1, F k τ = (2 : ℝ) • a k := fun k => by
    have hpos : (0 : ℝ) < k + n / 2 := by positivity
    have hpt : ∀ τ ∈ Set.Ioo (0 : ℝ) 1, F k τ = ((2 * k + n : ℝ) * τ ^ (r + k)) • a k :=
      fun τ hτ => by
        simp only [F]
        rw [Real.rpow_add hτ.1, Real.rpow_natCast]
        congr 1
        ring
    rw [setIntegral_congr_fun hms hpt, integral_smul_const, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by linarith), sub_zero]
    congr 1
    have hne : (2 * k + n : ℝ) ≠ 0 := by positivity
    rw [hrdef, show (n : ℝ) / 2 - 1 + k + 1 = (2 * k + n) / 2 by ring, one_div_div,
      mul_div_cancel₀ _ hne]
  have hS1 : HasSum a (E (conjCauchyKernelBall n ω₀ s x)) := by
    have hxs : |s| * ‖e.symm x‖ < 1 := by
      rw [abs_of_nonneg hs0]
      calc s * ‖e.symm x‖ ≤ s * 1 := mul_le_mul_of_nonneg_left hx hs0
        _ < 1 := by rw [mul_one]; exact hs
    exact hasSum_pow_smul_cliffordConj_realize hn ω₀ hM hMK x hxs
  have h2 := (hDCT.congr_fun fun k => (hint k).symm).const_smul (1 / 2 : ℝ)
  simp only [smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul] at h2
  rw [one_div]
  exact hS1.unique h2

end CliffordAnalysis
