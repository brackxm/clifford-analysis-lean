/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HelmholtzBessel

/-!
# The Hilbert module `h²_λ(B_m(1))` and the limit `λ → 0` of `P_{λ²}`

[BDSVA, §5 (ii), pp. 9–10], for real `λ ≠ 0` (written `μ`) and `m = n + 1 ≥ 2`: the space
`h²_λ(B_m(1))` of `C²` solutions of `Δ g + λ² g = 0` in the unit ball with `L²` boundary
behaviour (`IsHelmholtzHardy`, `Hardy/HelmholtzBessel.lean`), with the sphere pairing
`(f, g) = lim_{r→1} ∫ \overline{f(rω)} g(rω) dσ(ω)`, which the paper calls "clearly a Hilbert
module" [BDSVA, p. 9]; and the limit `λ → 0` of its kernel `P_{λ²}` [BDSVA, p. 10].

## Main results

* `IsHelmholtzHardy.add_smul`, `IsHelmholtzHardy.mul_const` — **`h²_λ` is a right
  `ℝ_m`-module**: real linear combinations and right Clifford multiples stay in `h²_λ`, through
  `isHelmholtzHardy_of_eventually_le` (traces bounded as `r → 1⁻` suffice).
* `IsHelmholtzHardy.tendsto_ballSphereInner` — **the pairing exists** and is the Clifford-valued
  pairing `cliffordSphereInnerL2 F G` of the boundary values.
* `exists_norm_le_of_isHelmholtzHardy` — **point evaluation is bounded**, under `α_k(1) ≠ 0` for
  all `k` (`J_{ν_k}(λ) ≠ 0` for `λ > 0`): `|g(rω)| ≤ C_r ‖F‖`, `F` the boundary value.
* `IsHelmholtzHardy.eqOn_zero_of_tendsto_zero`, `IsHelmholtzHardy.eqOn_zero_of_norm_eq_zero` —
  **definiteness**: the boundary value, equivalently the norm `lim_{r→1} ‖g_r‖`
  (`diracEigenHardyNorm`, the same formula as for `H²_λ`), determines `g`; without the hypothesis
  this fails (`exists_isHelmholtzHardy_tendsto_zero`).
* `exists_isHelmholtzHardy_tendsto_hardySlice` — **every `F ∈ L²(S^{m−1})` is a boundary value**,
  under the hypothesis: `g = ∑_k α_k(|x|²) S_k(x)`, `S_k|_S = α_k(1)⁻¹ H(k) F`.  So the boundary
  value is a bijection of `h²_λ` onto `L²(S^{m−1}; ℝ_m)`, isometric up to the factor
  `2^{(n+1)/2}` (`IsHelmholtzHardy.sub_norm_eq`).
* `exists_tendsto_helmholtzHardyNorm` — **completeness**: a Cauchy sequence of `h²_λ` converges
  in `h²_λ`.
* `tendsto_helmholtzPoissonKernel_zero` — **`λ → 0`**: `P_{λ²}(rω′, η)` tends to the Poisson
  kernel `(1 − r²)/(σ |rω′ − η|^m)`, by dominated convergence of the series in `λ`:
  `|u_k(r)/u_k(1)| ≤ 3 r^k` for `|λ| ≤ 1` and every `k` (`abs_modeRadialU_div_le_of_abs_le_one`).

## Readings

The Hilbert module structure is given by its ingredients — module operations, the pairing,
definiteness, bounded evaluation and completeness — rather than by a type with a Riesz
representation; the reproducing kernel itself is the explicit `P_{λ²}`
(`IsHelmholtzHardy.eq_sphereIntegral_helmholtzPoissonKernel`).  As for `H²_λ`, `λ` is real; the
paper's `λ ∈ ℂ₀` with `ℝ_m`-valued functions only makes sense for real `λ`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The limit `λ → 0` of `P_{λ²}` -/

/-- `Γ(ν_k + 1) α_k(s) ∈ [1/2, 3/2]` for `|λ| ≤ 1`, `0 ≤ s ≤ 1` and every `k`, `m ≥ 2`. -/
theorem gamma_mul_eigenRadialA_mem_of_abs_le_one (hn : 1 ≤ n) {μ : ℝ} (hμ : |μ| ≤ 1) (k : ℕ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    1 / 2 ≤ Real.Gamma (besselOrder n k + 1) * eigenRadialA n μ k s ∧
      Real.Gamma (besselOrder n k + 1) * eigenRadialA n μ k s ≤ 3 / 2 := by
  have hν : 0 ≤ besselOrder n k := by
    unfold besselOrder
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hμ2 : μ ^ 2 ≤ 1 := by nlinarith [abs_nonneg μ, sq_abs μ]
  have ht : |μ ^ 2 * s| ≤ besselOrder n k + 1 := by
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg μ) hs.1)]
    nlinarith [hs.1, hs.2, sq_nonneg μ]
  have h := abs_gamma_mul_normalizedBessel_sub_one_le_half (neg_one_lt_besselOrder n k) ht
  rw [abs_le] at h
  exact ⟨by simp only [eigenRadialA]; linarith, by simp only [eigenRadialA]; linarith⟩

/-- `|u_k(r)/u_k(1)| ≤ 3 r^k` for `|λ| ≤ 1`, `0 ≤ r ≤ 1`, every `k`. -/
theorem abs_modeRadialU_div_le_of_abs_le_one (hn : 1 ≤ n) {μ : ℝ} (hμ : |μ| ≤ 1) (k : ℕ)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    |modeRadialU n μ k r / modeRadialU n μ k 1| ≤ 3 * r ^ k := by
  obtain ⟨h1, -⟩ := gamma_mul_eigenRadialA_mem_of_abs_le_one hn hμ k (s := 1)
    ⟨zero_le_one, le_rfl⟩
  obtain ⟨h2, h3⟩ := gamma_mul_eigenRadialA_mem_of_abs_le_one hn hμ k (s := r ^ 2)
    ⟨by positivity, by nlinarith⟩
  have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by
    linarith [neg_one_lt_besselOrder n k])
  have ha1 : 0 < eigenRadialA n μ k 1 := by
    by_contra h; push Not at h; nlinarith
  have har : 0 < eigenRadialA n μ k (r ^ 2) := by
    by_contra h; push Not at h; nlinarith
  rw [modeRadialU_one, modeRadialU, abs_div, abs_of_pos ha1, abs_mul, abs_pow, abs_of_nonneg hr0,
    abs_of_pos har, div_le_iff₀ ha1]
  have hrk := pow_nonneg hr0 k
  have : eigenRadialA n μ k (r ^ 2) ≤ 3 * eigenRadialA n μ k 1 := by nlinarith
  nlinarith

/-- `∑_k 3 r^k dim H_k/σ < ∞` for `0 ≤ r < 1`. -/
theorem summable_three_mul_pow_mul_supConst_sq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k => 3 * r ^ k * sphericalHarmonicSupConst (n + 1) k ^ 2 := by
  have h := summable_succ_pow_mul_pow (n + 1) hr0 hr1
  refine ((h.mul_left ((sphereMeasure (n + 1)).real Set.univ)⁻¹).mul_left 3).of_nonneg_of_le
    (fun k => by positivity) fun k => ?_
  have hd : (Module.finrank ℝ (sphericalHarmonicLp (n + 1) k) : ℝ) ≤
      ((k : ℝ) + 1) ^ (n + 1) := by
    exact_mod_cast finrank_sphericalHarmonicLp_le (by omega) k
  have hσ : 0 ≤ (sphereMeasure (n + 1)).real Set.univ := ENNReal.toReal_nonneg
  rw [sphericalHarmonicSupConst, Real.sq_sqrt (by positivity), div_eq_inv_mul]
  have hrk := pow_nonneg hr0 k
  calc 3 * r ^ k * (((sphereMeasure (n + 1)).real univ)⁻¹ *
        (Module.finrank ℝ (sphericalHarmonicLp (n + 1) k) : ℝ))
      ≤ 3 * r ^ k * (((sphereMeasure (n + 1)).real univ)⁻¹ * ((k : ℝ) + 1) ^ (n + 1)) := by
        gcongr
    _ = _ := by ring

/-- `λ ↦ u_k(r)/u_k(1)` is continuous at `λ = 0`. -/
theorem tendsto_modeRadialU_div (k : ℕ) (r : ℝ) :
    Tendsto (fun μ : ℝ => modeRadialU n μ k r / modeRadialU n μ k 1) (𝓝 0)
      (𝓝 (modeRadialU n 0 k r / modeRadialU n 0 k 1)) := by
  have hc : ∀ s : ℝ, Continuous fun μ : ℝ => modeRadialU n μ k s := fun s =>
    continuous_const.mul ((contDiff_normalizedBessel (neg_one_lt_besselOrder n k)).continuous.comp
      ((continuous_pow 2).mul continuous_const))
  have h0 : modeRadialU n 0 k 1 ≠ 0 := by
    have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n k + 1 by
      linarith [neg_one_lt_besselOrder n k])
    simp [modeRadialU, eigenRadialA, normalizedBessel_zero (neg_one_lt_besselOrder n k), hG.ne']
  exact ((hc r).tendsto 0).div ((hc 1).tendsto 0) h0

/-- **The limit `λ → 0` of `P_{λ²}`** [BDSVA, §5 (ii), p. 10]: for `m ≥ 2`, `0 ≤ r < 1` and
`ω′, η ∈ S^{m−1}`, `P_{λ²}(rω′, η) → (1 − r²)/(σ |rω′ − η|^m)`, the Poisson kernel, as `λ → 0`:
`|u_k(r)/u_k(1)| ≤ 3 r^k` uniformly for `|λ| ≤ 1` and `|Z_k| ≤ dim H_k/σ`, so the series
converges uniformly near `λ = 0` (Tannery), and its value at `0` is
`helmholtzPoissonKernel_zero`. -/
theorem tendsto_helmholtzPoissonKernel_zero (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w η : unitSphere (n + 1)) :
    Tendsto (fun μ => helmholtzPoissonKernel μ r w η) (𝓝 0)
      (𝓝 (poissonKernel (n + 1) r w η)) := by
  rw [← helmholtzPoissonKernel_zero hn hr0 hr1 w η]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k => 3 * r ^ k * sphericalHarmonicSupConst (n + 1) k ^ 2)
    (summable_three_mul_pow_mul_supConst_sq hr0 hr1)
    (fun k => (tendsto_modeRadialU_div k r).mul_const _) ?_
  have hev : ∀ᶠ μ in 𝓝 (0 : ℝ), |μ| ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with μ hμ
    simpa [Real.dist_eq] using hμ
  filter_upwards [hev] with μ hμ k
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_modeRadialU_div_le_of_abs_le_one hn hμ k hr0 hr1.le)
    (abs_zonalKernel_le_supConst k w η) (abs_nonneg _) (by positivity)

/-! ## `h²_λ` is a right `ℝ_m`-module -/

/-- **Bounded traces near the boundary suffice** (`n ≥ 1`, `λ ≠ 0`): a `C²` solution of
`Δ g + λ² g = 0` in the ball whose traces are bounded in `L²(S^n)` as `r → 1⁻` lies in `h²_λ`,
and its traces converge: its Helmholtz expansion has bounded energy
(`exists_tendsto_hardySlice_helmholtzModeSum`). -/
theorem isHelmholtzHardy_of_eventually_le (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg2 : CliffordContDiffOn 2 g {x | euclideanNormSq x < 1})
    (hΔ : EqOn (fun x => smoothLaplacian g x + μ ^ 2 • g x) 0 {x | euclideanNormSq x < 1})
    {C : ℝ} (hC : ∀ᶠ R in 𝓝[<] (1 : ℝ), ‖hardySlice g R‖ ≤ C) :
    IsHelmholtzHardy μ g ∧ ∃ F, Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F) := by
  obtain ⟨S, hS, hN, hsum⟩ := exists_helmholtzMode_expansion hn hμ hg2 hΔ
  have hslice : ∀ R ∈ Ioo (0 : ℝ) 1, hardySlice g R = hardySlice (helmholtzModeSum μ S) R :=
    fun R hR => hardySlice_congr fun u => eq_helmholtzModeSum (hsum _ (by
      rw [euclideanNormSq_smul_euclideanSpaceEquiv]; nlinarith [hR.1, hR.2]))
  have hIoo : ∀ᶠ R in 𝓝[<] (1 : ℝ), R ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hC' : ∀ᶠ R in 𝓝[<] (1 : ℝ), ‖hardySlice (helmholtzModeSum μ S) R‖ ^ 2 ≤ C ^ 2 := by
    filter_upwards [hIoo, hC] with R hR hCR
    rw [← hslice R hR]
    exact pow_le_pow_left₀ (norm_nonneg _) hCR 2
  obtain ⟨F, -, hT, -⟩ := exists_tendsto_hardySlice_helmholtzModeSum hS hN hC'
  have hT' : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F) :=
    hT.congr' (by filter_upwards [hIoo] with R hR using (hslice R hR).symm)
  refine ⟨⟨hg2, hΔ, 2 ^ (n + 1) * ‖F‖ ^ 2, ((hT'.norm.pow 2).const_mul _).congr' ?_⟩, F, hT'⟩
  filter_upwards [hIoo] with R hR
  exact (ballSphereNormSq_eq (continuous_trace_of_continuousOn hg2.continuousOn hR.1.le
    hR.2)).symm

/-- A convergent family is eventually bounded. -/
theorem eventually_norm_le_of_tendsto {F : CliffordSphereL2 (n + 1)}
    {h : ℝ → CliffordSphereL2 (n + 1)} (hh : Tendsto h (𝓝[<] 1) (𝓝 F)) :
    ∀ᶠ R in 𝓝[<] (1 : ℝ), ‖h R‖ ≤ ‖F‖ + 1 :=
  (hh.norm.eventually (gt_mem_nhds (lt_add_one ‖F‖))).mono fun _ h => h.le

/-- **`h²_λ` is closed under real linear combinations** (`n ≥ 1`, `λ ≠ 0`), and the boundary
values combine linearly. -/
theorem IsHelmholtzHardy.add_smul (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsHelmholtzHardy μ f) (hg : IsHelmholtzHardy μ g) (a b : ℝ)
    {F G : CliffordSphereL2 (n + 1)} (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F))
    (hG : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 G)) :
    IsHelmholtzHardy μ (fun x => a • f x + b • g x) ∧
      Tendsto (hardySlice fun x => a • f x + b • g x) (𝓝[<] 1) (𝓝 (a • F + b • G)) := by
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1}
  have hB : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have h2 : CliffordContDiffOn 2 (fun x => a • f x + b • g x) B := by
    have : cliffordCoordinates (fun x => a • f x + b • g x) =
        fun x => a • cliffordCoordinates f x + b • cliffordCoordinates g x := by
      funext x; simp [cliffordCoordinates_apply, map_add, map_smul]
    show ContDiffOn ℝ 2 _ B
    rw [this]
    exact (hf.1.const_smul a).add (hg.1.const_smul b)
  have hΔ : EqOn (fun x => smoothLaplacian (fun y => a • f y + b • g y) x +
      μ ^ 2 • (a • f x + b • g x)) 0 B := fun x hx => by
    have h1 := hf.2.1 hx
    have h2 := hg.2.1 hx
    simp only [Pi.zero_apply] at h1 h2 ⊢
    rw [smoothLaplacian_add_smul_apply_of_contDiffOn hB hf.1 hg.1 a b hx]
    calc a • smoothLaplacian f x + b • smoothLaplacian g x + μ ^ 2 • (a • f x + b • g x)
        = a • (smoothLaplacian f x + μ ^ 2 • f x) + b • (smoothLaplacian g x + μ ^ 2 • g x) := by
          module
      _ = 0 := by rw [h1, h2, smul_zero, smul_zero, add_zero]
  have hT : Tendsto (hardySlice fun x => a • f x + b • g x) (𝓝[<] 1) (𝓝 (a • F + b • G)) := by
    refine ((hF.const_smul a).add (hG.const_smul b)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with R hR
    have hcf := continuous_trace_of_continuousOn hf.1.continuousOn hR.1.le hR.2
    have hcg := continuous_trace_of_continuousOn hg.1.continuousOn hR.1.le hR.2
    have hcaf : Continuous fun u : unitSphere (n + 1) =>
        cliffordCoordinates (fun x => a • f x) (R • 𝔢 u) :=
      (hcf.const_smul a).congr fun u => by simp [map_smul]
    have hcbg : Continuous fun u : unitSphere (n + 1) =>
        cliffordCoordinates (fun x => b • g x) (R • 𝔢 u) :=
      (hcg.const_smul b).congr fun u => by simp [map_smul]
    rw [hardySlice_add hcaf hcbg, hardySlice_smul hcf, hardySlice_smul hcg]
  exact ⟨(isHelmholtzHardy_of_eventually_le hn hμ h2 hΔ (eventually_norm_le_of_tendsto hT)).1, hT⟩

/-- **`h²_λ` is closed under right multiplication by `ℝ_m`** (`n ≥ 1`, `λ ≠ 0`). -/
theorem IsHelmholtzHardy.mul_const (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsHelmholtzHardy μ f)
    (a : EuclideanCliffordAlgebra (n + 1)) : IsHelmholtzHardy μ (fun x => f x * a) := by
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1}
  have hB : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have hcoord : cliffordCoordinates (fun y => f y * a) =
      fun y => cliffordCoordMulRight a (cliffordCoordinates f y) :=
    funext fun y => (cliffordCoordMulRight_apply a (f y)).symm
  have h2 : CliffordContDiffOn 2 (fun y => f y * a) B := by
    show ContDiffOn ℝ 2 _ B
    rw [hcoord]
    exact (cliffordCoordMulRight a).contDiff.comp_contDiffOn hf.1
  have hΔ : EqOn (fun x => smoothLaplacian (fun y => f y * a) x + μ ^ 2 • (f x * a)) 0 B :=
    fun x hx => by
      have h1 := hf.2.1 hx
      simp only [Pi.zero_apply] at h1 ⊢
      have hL := smoothLaplacian_comp_linearMap_apply (LinearMap.mulRight ℝ a) (F := f)
        (hf.1.contDiffAt (hB.mem_nhds hx))
      simp only [LinearMap.mulRight_apply] at hL
      rw [hL, ← smul_mul_assoc, ← add_mul, h1, zero_mul]
  obtain ⟨L₀, hL₀⟩ := hf.2.2
  obtain ⟨L, hL⟩ := exists_norm_ofCl_mul_le a
  refine (isHelmholtzHardy_of_eventually_le hn hμ h2 hΔ (C := |L| * √(L₀ + 1))
    ?_).1
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos),
    hL₀.eventually (gt_mem_nhds (lt_add_one L₀))] with r hr hLr
  have hc := continuous_trace_of_continuousOn hf.1.continuousOn hr.1.le hr.2
  have hca := continuous_trace_of_continuousOn h2.continuousOn hr.1.le hr.2
  have hle : ballSphereNormSq (fun x => f x * a) r ≤ L ^ 2 * ballSphereNormSq f r := by
    rw [ballSphereNormSq, ballSphereNormSq, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun u => by positivity)
      ((integrable_sq_norm_ofCl_trace hc).const_mul _) (.of_forall fun u => ?_)
    have h := hL (f (r • 𝔢 u))
    have h0 := norm_nonneg (CliffordSelf.ofCl (f (r • 𝔢 u) * a))
    calc ‖CliffordSelf.ofCl (f (r • 𝔢 u) * a)‖ ^ 2
        ≤ (|L| * ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖) ^ 2 :=
          pow_le_pow_left₀ h0 (h.trans (mul_le_mul_of_nonneg_right (le_abs_self L)
            (norm_nonneg _))) 2
      _ = L ^ 2 * ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖ ^ 2 := by rw [mul_pow, sq_abs]
  have hb := ballSphereNormSq_eq hca
  have hbf := ballSphereNormSq_eq hc
  have hpos : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  have hf0 : 0 ≤ ballSphereNormSq f r := by rw [hbf]; positivity
  have hsq : ‖hardySlice (fun x => f x * a) r‖ ^ 2 ≤ (|L| * √(L₀ + 1)) ^ 2 := by
    rw [mul_pow, sq_abs, Real.sq_sqrt (by linarith)]
    have h1 : 2 ^ (n + 1) * ‖hardySlice (fun x => f x * a) r‖ ^ 2 ≤ L ^ 2 * (L₀ + 1) := by
      rw [← hb]; exact hle.trans (mul_le_mul_of_nonneg_left hLr.le (sq_nonneg L))
    have h2' : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg L, norm_nonneg (hardySlice (fun x => f x * a) r)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

/-! ## Bounded point evaluation and injectivity of the boundary value -/

/-- The degree-`k` part of the boundary value `F = ∑_k α_k(1) S_k|_S` is `α_k(1) S_k|_S`. -/
theorem harmonicProjection_of_hasSum {μ : ℝ} {S : ℕ → CliffordPolynomial (n + 1)}
    (hS : ∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k) {F : CliffordSphereL2 (n + 1)}
    (hF : HasSum (fun k => modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (S k)) F) (k : ℕ) :
    harmonicProjection n k F = modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (S k) := by
  have h := (harmonicProjection n k).hasSum hF
  have h2 : HasSum (fun j => harmonicProjection n k
      (modeRadialU n μ j 1 • sphereRestrictL2 (n + 1) (S j)))
      (modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (S k)) := by
    convert hasSum_single (f := fun j => harmonicProjection n k
      (modeRadialU n μ j 1 • sphereRestrictL2 (n + 1) (S j))) k (fun j hj => by
        rw [map_smul, harmonicProjection_sphereRestrictL2 (hS j)]; simp [hj]) using 1
    rw [map_smul, harmonicProjection_sphereRestrictL2 (hS k)]
    simp
  exact h.unique h2

/-- `∑_k |u_k(r)/u_k(1)| (dim H_k/σ)^{1/2} < ∞` for `0 ≤ r < 1`. -/
theorem summable_abs_modeRadialU_div_mul_supConst (μ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k => |modeRadialU n μ k r / modeRadialU n μ k 1| *
      sphericalHarmonicSupConst (n + 1) k := by
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  rw [← summable_nat_add_iff k₀]
  have hsum := ((summable_pow_mul_sphericalHarmonicSupConst (n := n + 1) (by omega) hr0
    hr1).mul_left 3).comp_injective (add_left_injective k₀)
  refine hsum.of_nonneg_of_le (fun k => by
    have := Real.sqrt_nonneg ((Module.finrank ℝ (sphericalHarmonicLp (n + 1) (k + k₀)) : ℝ) /
      (sphereMeasure (n + 1)).real Set.univ)
    simp only [sphericalHarmonicSupConst]; positivity) fun k => ?_
  simp only [Function.comp_apply]
  have hk : k + k₀ ≥ k₀ := by omega
  obtain ⟨-, hr2, -⟩ := hk₀ _ hk (r ^ 2) ⟨by positivity, by nlinarith⟩
  obtain ⟨h1, -, -⟩ := hk₀ _ hk 1 ⟨zero_le_one, le_rfl⟩
  have hG := Real.Gamma_pos_of_pos (show 0 < besselOrder n (k + k₀) + 1 by
    linarith [neg_one_lt_besselOrder n (k + k₀)])
  have ha1 : 0 < eigenRadialA n μ (k + k₀) 1 := by
    by_contra h; push Not at h; nlinarith
  have hSc : 0 ≤ sphericalHarmonicSupConst (n + 1) (k + k₀) := Real.sqrt_nonneg _
  rw [modeRadialU_one, abs_div, abs_of_pos ha1, modeRadialU, abs_mul, abs_pow, abs_of_nonneg hr0]
  have hq : |eigenRadialA n μ (k + k₀) (r ^ 2)| / eigenRadialA n μ (k + k₀) 1 ≤ 3 := by
    rw [div_le_iff₀ ha1, ← mul_le_mul_iff_of_pos_left hG]; nlinarith
  calc r ^ (k + k₀) * |eigenRadialA n μ (k + k₀) (r ^ 2)| / eigenRadialA n μ (k + k₀) 1 *
        sphericalHarmonicSupConst (n + 1) (k + k₀)
      = r ^ (k + k₀) * (|eigenRadialA n μ (k + k₀) (r ^ 2)| / eigenRadialA n μ (k + k₀) 1) *
        sphericalHarmonicSupConst (n + 1) (k + k₀) := by ring
    _ ≤ r ^ (k + k₀) * 3 * sphericalHarmonicSupConst (n + 1) (k + k₀) := by gcongr
    _ = 3 * (r ^ (k + k₀) * sphericalHarmonicSupConst (n + 1) (k + k₀)) := by ring

/-- **Point evaluation is bounded on `h²_λ`** [BDSVA, §5 (ii), p. 9], `n ≥ 1`, `λ ≠ 0`,
`α_k(1) ≠ 0` for all `k`: on the sphere `|x| = r < 1`, `|g(x)| ≤ C_r ‖F‖` for `g ∈ h²_λ` with
boundary value `F`, `C_r = ∑_k |u_k(r)/u_k(1)| (dim H_k/σ)^{1/2}`: the `k`-th term of the expansion
is `u_k(r) S_k(ω)`, `|S_k(ω)| ≤ (dim H_k/σ)^{1/2} ‖S_k‖`, and `|α_k(1)| ‖S_k‖ ≤ ‖F‖`. -/
theorem exists_norm_le_of_isHelmholtzHardy (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      IsHelmholtzHardy μ g → ∀ F, Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F) →
        ∀ w : unitSphere (n + 1), ‖𝔈 (g (r • 𝔢 w))‖ ≤ C * ‖F‖ := by
  have hsm := summable_abs_modeRadialU_div_mul_supConst (n := n) μ hr0 hr1
  refine ⟨∑' k, |modeRadialU n μ k r / modeRadialU n μ k 1| *
      sphericalHarmonicSupConst (n + 1) k,
    tsum_nonneg fun k => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _), fun g hg F hF w => ?_⟩
  obtain ⟨S, hS, -, hsum, F', hF', hT⟩ := hg.exists_expansion hn hμ
  have hFF : F' = F := tendsto_nhds_unique hT hF
  subst hFF
  have hx : euclideanNormSq (r • 𝔢 w) < 1 := by
    rw [euclideanNormSq_smul_euclideanSpaceEquiv]; nlinarith
  have h1 := hsum _ hx
  rw [← tsum_mul_right]
  refine h1.norm_le_of_bounded (hsm.mul_right ‖F'‖).hasSum fun k => ?_
  have hSh := ((mem_homogeneousHarmonicSubmodule _).1 (hS k)).1
  have hu1 : modeRadialU n μ k 1 ≠ 0 := by rw [modeRadialU_one]; exact hJ k
  have hPk : |modeRadialU n μ k 1| * ‖sphereRestrictL2 (n + 1) (S k)‖ ≤ ‖F'‖ := by
    rw [← Real.norm_eq_abs, ← norm_smul, ← harmonicProjection_of_hasSum hS hF' k]
    exact Submodule.norm_starProjection_apply_le _ _
  have hSw : ‖𝔈 (sphereRestrict (n + 1) (S k) w)‖ ≤
      sphericalHarmonicSupConst (n + 1) k * ‖sphereRestrictL2 (n + 1) (S k)‖ :=
    (pi_norm_le_iff_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2 fun T =>
      abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le (hS k) w T
  rw [helmholtzMode_smul_apply μ hSh, map_smul, norm_smul, Real.norm_eq_abs, abs_div]
  have hpos : 0 < |modeRadialU n μ k 1| := abs_pos.2 hu1
  have hSn : ‖sphereRestrictL2 (n + 1) (S k)‖ ≤ ‖F'‖ / |modeRadialU n μ k 1| := by
    rw [le_div_iff₀ hpos]; linarith
  calc |modeRadialU n μ k r| * ‖𝔈 (sphereRestrict (n + 1) (S k) w)‖
      ≤ |modeRadialU n μ k r| * (sphericalHarmonicSupConst (n + 1) k *
          (‖F'‖ / |modeRadialU n μ k 1|)) := by
        gcongr
        exact hSw.trans (mul_le_mul_of_nonneg_left hSn (Real.sqrt_nonneg _))
    _ = |modeRadialU n μ k r| / |modeRadialU n μ k 1| * sphericalHarmonicSupConst (n + 1) k *
          ‖F'‖ := by ring

/-- **The boundary value determines the function** (`n ≥ 1`, `λ ≠ 0`, `α_k(1) ≠ 0` for all `k`):
`g ∈ h²_λ` with boundary value `0` vanishes in the ball.  Without the hypothesis this fails
(`exists_isHelmholtzHardy_tendsto_zero`). -/
theorem IsHelmholtzHardy.eqOn_zero_of_tendsto_zero (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : IsHelmholtzHardy μ g)
    (h0 : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 0)) :
    EqOn g 0 {x | euclideanNormSq x < 1} := by
  intro x hx
  obtain ⟨u, hu⟩ := exists_polar_unitSphere x
  have hr1 : euclideanNorm x < 1 := by
    rw [euclideanNorm, Real.sqrt_lt' one_pos]; simpa using hx
  obtain ⟨C, -, hC⟩ := exists_norm_le_of_isHelmholtzHardy hn hμ hJ (euclideanNorm_nonneg x) hr1
  have h := hC g hg 0 h0 u
  rw [norm_zero, mul_zero, ← hu] at h
  exact (𝔈).injective (by rw [Pi.zero_apply, map_zero]; exact norm_le_zero_iff.1 h)

/-- **Definiteness of the norm** `‖g‖ = lim_{r→1} ‖g_r‖_{L²}` on `h²_λ` (`diracEigenHardyNorm`,
the same formula), under the hypothesis: `‖g‖ = 0` forces `g = 0` in the ball. -/
theorem IsHelmholtzHardy.eqOn_zero_of_norm_eq_zero (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : IsHelmholtzHardy μ g)
    (h0 : diracEigenHardyNorm g = 0) : EqOn g 0 {x | euclideanNormSq x < 1} := by
  obtain ⟨F, hF⟩ := hg.exists_tendsto_hardySlice hn hμ
  rw [diracEigenHardyNorm_eq_of_tendsto hg.1.continuousOn hF] at h0
  have hF0 : F = 0 := by
    have h2 : 0 < √(2 ^ (n + 1) : ℝ) := Real.sqrt_pos.2 (by positivity)
    exact norm_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left h2.ne')
  exact hg.eqOn_zero_of_tendsto_zero hn hμ hJ (hF0 ▸ hF)

/-! ## Every `L²` function is a boundary value -/

/-- **Every `F ∈ L²(S^n)` is the boundary value of an element of `h²_λ`** (`n ≥ 1`, `λ ≠ 0`,
`α_k(1) ≠ 0` for all `k`): `g = ∑_k α_k(|x|²) S_k(x)` with `S_k|_S = α_k(1)⁻¹ H(k) F`, `H(k)` the
projection onto the Clifford-valued spherical harmonics of degree `k`.  The coefficients grow at
most like `Γ(ν_k + 1)` (`exists_eigenRadial_bound`), so the series is a smooth solution
(`helmholtz_helmholtzModeSum`); its energy `∑_k u_k(R)² ‖S_k‖²` is at most
`∑_k K_k ‖S_k‖²` with `K_k = 9 α_k(1)²` for `k` large (`exists_modeRadialU_sq_le`), and its traces
converge to `∑_k α_k(1) S_k|_S = ∑_k H(k) F = F`. -/
theorem exists_isHelmholtzHardy_tendsto_hardySlice (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0) (F : CliffordSphereL2 (n + 1)) :
    ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsHelmholtzHardy μ g ∧
      Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F) := by
  have hmem : ∀ k, ∃ S' ∈ homogeneousHarmonicSubmodule (n + 1) k,
      sphereRestrictL2 (n + 1) S' = harmonicProjection n k F := fun k =>
    Submodule.mem_map.1 (Submodule.coe_mem
      (Submodule.orthogonalProjectionOnto (cliffordSphericalHarmonicL2 (n + 1) k) F))
  choose S' hS' hS'F using hmem
  have hu1 : ∀ k, modeRadialU n μ k 1 ≠ 0 := fun k => by rw [modeRadialU_one]; exact hJ k
  set S : ℕ → CliffordPolynomial (n + 1) := fun k => (modeRadialU n μ k 1)⁻¹ • S' k
  have hS : ∀ k, S k ∈ homogeneousHarmonicSubmodule (n + 1) k := fun k =>
    Submodule.smul_mem _ _ (hS' k)
  have hSF : ∀ k, modeRadialU n μ k 1 • sphereRestrictL2 (n + 1) (S k) =
      harmonicProjection n k F := fun k => by
    rw [map_smul, smul_smul, mul_inv_cancel₀ (hu1 k), one_smul, hS'F]
  have hSn : ∀ k, |modeRadialU n μ k 1| * ‖sphereRestrictL2 (n + 1) (S k)‖ ≤ ‖F‖ := fun k => by
    rw [← Real.norm_eq_abs, ← norm_smul, hSF]
    exact Submodule.norm_starProjection_apply_le _ _
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  set G : ℕ → ℝ := fun k => Real.Gamma (besselOrder n k + 1)
  have hG : ∀ k, 0 < G k := fun k =>
    Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  -- the growth of the coefficients
  have hb : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ C, ∀ k, ‖sphereRestrictL2 (n + 1) (S k)‖ ≤
      C * Real.Gamma (besselOrder n k + 1) / ρ ^ k := by
    intro ρ hρ
    have hρk : ∀ k, 0 < ρ ^ k := fun k => pow_pos hρ.1 k
    set C := 2 * ‖F‖ + ∑ j ∈ Finset.range k₀, ‖sphereRestrictL2 (n + 1) (S j)‖ * ρ ^ j / G j
    refine ⟨C, fun k => ?_⟩
    have key : ‖sphereRestrictL2 (n + 1) (S k)‖ * ρ ^ k / G k ≤ C := by
      have hsum0 : 0 ≤ ∑ j ∈ Finset.range k₀, ‖sphereRestrictL2 (n + 1) (S j)‖ * ρ ^ j / G j :=
        Finset.sum_nonneg fun j _ => div_nonneg (mul_nonneg (norm_nonneg _) (hρk j).le)
          (hG j).le
      by_cases hk : k < k₀
      · have h1 := Finset.single_le_sum
          (f := fun j => ‖sphereRestrictL2 (n + 1) (S j)‖ * ρ ^ j / G j)
          (fun j _ => div_nonneg (mul_nonneg (norm_nonneg _) (hρk j).le) (hG j).le)
          (Finset.mem_range.2 hk)
        have : 0 ≤ 2 * ‖F‖ := by positivity
        linarith
      · push Not at hk
        obtain ⟨h1, -, -⟩ := hk₀ k hk 1 ⟨zero_le_one, le_rfl⟩
        have hGu : 1 / 2 ≤ G k * |modeRadialU n μ k 1| := by
          rw [modeRadialU_one]
          exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (hG k).le)
        have hρ1 : ρ ^ k ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
        have h2 : ‖sphereRestrictL2 (n + 1) (S k)‖ ≤ 2 * G k * ‖F‖ := by
          have := hSn k
          have hn0 := norm_nonneg (sphereRestrictL2 (n + 1) (S k))
          nlinarith [hG k]
        rw [div_le_iff₀ (hG k)]
        have hF0 := norm_nonneg F
        calc ‖sphereRestrictL2 (n + 1) (S k)‖ * ρ ^ k ≤ 2 * G k * ‖F‖ * 1 :=
              mul_le_mul h2 hρ1 (hρk k).le (by have := hG k; positivity)
          _ ≤ C * G k := by
              have := hG k
              nlinarith
    have hGk := hG k
    have hρ0 := hρk k
    calc ‖sphereRestrictL2 (n + 1) (S k)‖
        = ‖sphereRestrictL2 (n + 1) (S k)‖ * ρ ^ k / G k * (G k / ρ ^ k) := by field_simp
      _ ≤ C * (G k / ρ ^ k) := mul_le_mul_of_nonneg_right key (by positivity)
      _ = C * Real.Gamma (besselOrder n k + 1) / ρ ^ k := by ring
  obtain ⟨hN, hsm, hΔ⟩ := helmholtz_helmholtzModeSum hμ hS hb
  -- the energy
  obtain ⟨k₁, K, hK, hK9⟩ := exists_modeRadialU_sq_le (n := n) μ
  have hPF := hasSum_norm_sq_starProjection_of_isHilbertSum
    cliffordSphericalHarmonicL2_isHilbertSum F
  have hEs : Summable fun k => K k * ‖sphereRestrictL2 (n + 1) (S k)‖ ^ 2 := by
    rw [← summable_nat_add_iff k₁]
    refine ((hPF.summable.comp_injective (add_left_injective k₁)).mul_left 9).congr fun k => ?_
    simp only [Function.comp_apply]
    rw [hK9 _ (by omega), ← hSF, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hC : ∀ᶠ R in 𝓝[<] (1 : ℝ), ‖hardySlice (helmholtzModeSum μ S) R‖ ^ 2 ≤
      ∑' k, K k * ‖sphereRestrictL2 (n + 1) (S k)‖ ^ 2 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with R hR
    exact hasSum_le (fun k => mul_le_mul_of_nonneg_right (hK k R ⟨hR.1.le, hR.2.le⟩)
      (sq_nonneg _)) (hasSum_norm_sq_hardySlice_helmholtzModeSum hS hN hR.1.le hR.2) hEs.hasSum
  obtain ⟨F', hF', hT, -⟩ := exists_tendsto_hardySlice_helmholtzModeSum hS hN hC
  have hFF : F' = F := by
    refine hF'.unique ?_
    simp only [hSF]
    exact hasSum_starProjection_of_isHilbertSum cliffordSphericalHarmonicL2_isHilbertSum F
  subst hFF
  have h2 : CliffordContDiffOn 2 (helmholtzModeSum μ S) {x | euclideanNormSq x < 1} :=
    hsm.of_le (by norm_cast)
  exact ⟨helmholtzModeSum μ S, (isHelmholtzHardy_of_eventually_le hn hμ h2 hΔ
    (eventually_norm_le_of_tendsto hT)).1, hT⟩

/-! ## The pairing and completeness -/

/-- **The sphere pairing of `h²_λ`** [BDSVA, §5 (ii), p. 9] (`n ≥ 1`, `λ ≠ 0`):
`(f, g) = lim_{r→1} ∫ \overline{f(rω)} g(rω) dσ(ω)` exists and is the Clifford-valued pairing of
`L²(S^n)` of the boundary values. -/
theorem IsHelmholtzHardy.tendsto_ballSphereInner {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsHelmholtzHardy μ f) (hg : IsHelmholtzHardy μ g) {F G : CliffordSphereL2 (n + 1)}
    (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F)) (hG : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 G)) :
    Tendsto (fun r => 𝔈 (ballSphereInner f g r)) (𝓝[<] 1)
      (𝓝 (𝔈 (cliffordSphereInnerL2 F G))) := by
  have h := (continuous_cliffordSphereInnerL2.tendsto (F, G)).comp (hF.prodMk_nhds hG)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
  simp only [Function.comp_apply]
  rw [ballSphereInner_eq (continuous_trace_of_continuousOn hf.1.continuousOn hr.1.le hr.2)
    (continuous_trace_of_continuousOn hg.1.continuousOn hr.1.le hr.2)]

/-- Differences in `h²_λ` and their norm: `‖f − g‖ = 2^{(n+1)/2} ‖F − G‖`. -/
theorem IsHelmholtzHardy.sub_norm_eq (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsHelmholtzHardy μ f) (hg : IsHelmholtzHardy μ g) {F G : CliffordSphereL2 (n + 1)}
    (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F)) (hG : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 G)) :
    IsHelmholtzHardy μ (fun x => f x - g x) ∧
      diracEigenHardyNorm (fun x => f x - g x) = √(2 ^ (n + 1)) * ‖F - G‖ := by
  obtain ⟨h1, h2⟩ := hf.add_smul hn hμ hg 1 (-1) hF hG
  have e : (fun x => (1 : ℝ) • f x + (-1 : ℝ) • g x) = fun x => f x - g x :=
    funext fun x => by rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
  have e2 : (1 : ℝ) • F + (-1 : ℝ) • G = F - G := by rw [one_smul, neg_one_smul, ← sub_eq_add_neg]
  rw [e2] at h2
  have h1' : IsHelmholtzHardy μ (fun x => f x - g x) := e ▸ h1
  have h2' : Tendsto (hardySlice fun x => f x - g x) (𝓝[<] 1) (𝓝 (F - G)) := e ▸ h2
  exact ⟨h1', diracEigenHardyNorm_eq_of_tendsto h1'.1.continuousOn h2'⟩

/-- **`h²_λ` is complete** [BDSVA, §5 (ii), p. 9] (`n ≥ 1`, `λ ≠ 0`, `α_k(1) ≠ 0` for all `k`):
a Cauchy sequence for `‖g‖ = lim_{r→1} ‖g_r‖_{L²}` (`diracEigenHardyNorm`) converges to an
element of `h²_λ`.  The boundary values form a Cauchy sequence of `L²(S^n)`
(`IsHelmholtzHardy.sub_norm_eq`), whose limit is a boundary value
(`exists_isHelmholtzHardy_tendsto_hardySlice`). -/
theorem exists_tendsto_helmholtzHardyNorm (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0)
    {G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : ∀ i, IsHelmholtzHardy μ (G i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, diracEigenHardyNorm (fun x => G r x - G s x) < ε) :
    ∃ g, IsHelmholtzHardy μ g ∧
      Tendsto (fun i => diracEigenHardyNorm (fun x => g x - G i x)) atTop (𝓝 0) := by
  choose F hF using fun i => (hG i).exists_tendsto_hardySlice hn hμ
  have hc : 0 < √(2 ^ (n + 1) : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hcau : CauchySeq F := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hC (√(2 ^ (n + 1)) * ε) (by positivity)
    refine ⟨N, fun r hr s hs => ?_⟩
    have h := hN r hr s hs
    rw [((hG r).sub_norm_eq hn hμ (hG s) (hF r) (hF s)).2, mul_lt_mul_iff_right₀ hc] at h
    rwa [dist_eq_norm]
  obtain ⟨Finf, hFinf⟩ := cauchySeq_tendsto_of_complete hcau
  obtain ⟨g, hg, hgF⟩ := exists_isHelmholtzHardy_tendsto_hardySlice hn hμ hJ Finf
  refine ⟨g, hg, ?_⟩
  have e : ∀ i, diracEigenHardyNorm (fun x => g x - G i x) = √(2 ^ (n + 1)) * ‖Finf - F i‖ :=
    fun i => (hg.sub_norm_eq hn hμ (hG i) hgF (hF i)).2
  simp only [e]
  have h := (tendsto_iff_norm_sub_tendsto_zero.1 hFinf)
  have h2 : Tendsto (fun i => ‖Finf - F i‖) atTop (𝓝 0) := by
    refine h.congr fun i => ?_
    rw [norm_sub_rev]
  simpa using h2.const_mul (√(2 ^ (n + 1) : ℝ))

end CliffordAnalysis
