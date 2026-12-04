/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenSobolevHardy

/-!
# The reproducing kernel of `W_p^λ(B_m(1))`

[BVAbv, Theorem 3.1 and the Remark after it, pp. 7–8], for real `λ` (written `μ`), `m = n + 1 ≥ 2`
and the Sobolev order `p` (the paper's `n`): the kernel of the Sobolev–Hardy module
(`Hardy/DiracEigenSobolevHardy.lean`) is that of `H²_λ` (`Hardy/DiracEigenSzego.lean`) with its
`k`-th term divided by `c_k^{2p}`, `c_k = k + (m − 1)/2`.

## Main results

* `diracEigenSobolevKernel` — `K_p^λ(rω′, η) = ∑_k c_k^{−2p} \overline{T_k}`, `T_k` the terms of
  `K_λ` (`diracEigenSzegoTerm`); `hasSum_diracEigenSobolevKernel`.
* `isDiracEigenSobolevHardy_diracEigenSobolevKernelFun` — **`K_p^λ(x, ·) ∈ W_p^λ`**, in the
  second variable: `η ↦ K_p^λ(x, η)` is the boundary value of `∑_k c_k^{−2p} [α_k − y β_k] Q_k`,
  an element of `W_p^λ` since `c_k^{2p} (c_k^{−2p})² D_k ‖Q_k‖² = c_k^{−2p} D_k ‖Q_k‖²` is
  summable.
* `tendsto_inner_diracEigenSobolevKernelFun` — **the reproducing property**
  `f(rω′) = (K_p^λ(rω′, ·), f)_{W_p}`: by the Clifford-valued Parseval identity the `W_p` pairing
  is `∑_k (c_k^p c_k^{−2p} c_k^p) (P(k) K, P(k) F) + ((−c_k)^p c_k^{−2p} (−c_k)^p) (Q(k) K, Q(k) F)`,
  the `L²` pairing of the `H²_λ` kernel with `F`, which is `f(rω′)` by [BVAbv, Theorem 2.3 (ii)]
  (`IsDiracEigenHardy.eq_sphereIntegral_diracEigenSzegoKernel`).
* `exists_diracEigenSobolevKernel` — [BVAbv, Theorem 3.1 (i)]: a reproducing kernel at every point
  of the ball.
* `hasSum_diracEigenSobolevBesselTerm` — [BVAbv, Theorem 3.1 (ii)], `λ > 0`, `m ≥ 3`: the paper's
  Bessel–Gegenbauer series.
* `tendsto_diracEigenSobolevKernel_series` — the Remark: as `λ → 0`,
  `K_p^λ(rω′, η) → (1/A_{m−1}) ∑_k r^k (C_k^{m/2}(t) + η ω′ C_{k−1}^{m/2}(t))/c_k^{2p}`, which is
  `K_p^0`, the reproducing kernel of `W_p^0`.

The paper's own statements: `Literature/BrackxVanAcker1993BoundaryValues.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-! ## The kernel -/

/-- The weight `c_k^{−2p}` of the `k`-th term. -/
def sobolevHardyKernelWeight (n p k : ℕ) : ℝ := (sobolevHardyWeight n k ^ (2 * p))⁻¹

theorem abs_sobolevHardyKernelWeight_le (hn : 1 ≤ n) (p k : ℕ) :
    |sobolevHardyKernelWeight n p k| ≤ (((n : ℝ) / 2) ^ (2 * p))⁻¹ := by
  have h0 : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hw := sobolevHardyWeight_pos hn k
  rw [sobolevHardyKernelWeight, abs_of_pos (inv_pos.2 (pow_pos hw _))]
  exact inv_anti₀ (pow_pos h0 _) (pow_le_pow_left₀ h0.le (half_le_sobolevHardyWeight k) _)

theorem sobolevHardyKernelWeight_mul (hn : 1 ≤ n) (p k : ℕ) :
    sobolevHardyWeight n k ^ p * (sobolevHardyKernelWeight n p k * sobolevHardyWeight n k ^ p) =
      1 := by
  have hw := (pow_pos (sobolevHardyWeight_pos hn k) p).ne'
  rw [sobolevHardyKernelWeight, pow_mul', sq]
  field_simp

theorem sobolevHardyKernelWeight_mul_neg (hn : 1 ≤ n) (p k : ℕ) :
    (-sobolevHardyWeight n k) ^ p *
      (sobolevHardyKernelWeight n p k * (-sobolevHardyWeight n k) ^ p) = 1 := by
  have h := sobolevHardyKernelWeight_mul hn p k
  calc (-sobolevHardyWeight n k) ^ p *
        (sobolevHardyKernelWeight n p k * (-sobolevHardyWeight n k) ^ p)
      = sobolevHardyKernelWeight n p k * ((-sobolevHardyWeight n k) ^ p) ^ 2 := by ring
    _ = sobolevHardyKernelWeight n p k * (sobolevHardyWeight n k ^ p) ^ 2 := by
        rw [← pow_mul, Even.neg_pow ⟨p, by ring⟩, pow_mul]
    _ = 1 := by rw [← h]; ring

/-- **The reproducing kernel of `W_p^λ`** [BVAbv, Theorem 3.1]:
`K_p^λ(rω′, η) = ∑_k c_k^{−2p} \overline{T_k(η)}`, `T_k = diracEigenSzegoTerm`, the kernel
`diracEigenSzegoKernel` of `H²_λ` with its `k`-th term divided by `c_k^{2p}`. -/
def diracEigenSobolevKernel (p : ℕ) (μ r : ℝ) (w η : unitSphere (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  (𝔈).symm (∑' k, 𝔈 (sobolevHardyKernelWeight n p k • cliffordConj (diracEigenSzegoTerm μ k r w η)))

/-- The element `∑_k c_k^{−2p} [α_k − y β_k] Q_k(y)` of `W_p^λ` whose boundary value is
`η ↦ K_p^λ(rω′, η)`. -/
def diracEigenSobolevKernelFun (p : ℕ) (μ r : ℝ) (w : unitSphere (n + 1)) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  diracEigenModeSum μ fun k => sobolevHardyKernelWeight n p k • diracEigenSzegoPoly μ k r w

/-- The series of `K_p^λ` converges for `0 ≤ r < 1`. -/
theorem hasSum_diracEigenSobolevKernel (hn : 1 ≤ n) (p : ℕ) (μ : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (w η : unitSphere (n + 1)) :
    HasSum (fun k => 𝔈 (sobolevHardyKernelWeight n p k • cliffordConj (diracEigenSzegoTerm μ k r w η)))
      (𝔈 (diracEigenSobolevKernel p μ r w η)) := by
  obtain ⟨-, -, T, hT, -⟩ := exists_isDiracEigenHardy_tendsto_weighted hn μ hr0 hr1 w
    (abs_sobolevHardyKernelWeight_le hn p)
  rw [diracEigenSobolevKernel, LinearEquiv.apply_symm_apply]
  exact (hT η).summable.hasSum

/-- The `L²` class of a continuous function is represented by it. -/
theorem sphereL2Clifford_sphereContinuousL2_ae_eq
    (T : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1))) :
    sphereL2Clifford (sphereContinuousL2 (n + 1) T) =ᵐ[sphereMeasure (n + 1)]
      fun u => (𝔈).symm (T u) := by
  filter_upwards [sphereContinuousL2_ae_eq T] with u hu
  have h := congrFun (sphereCoordinates_sphereL2Clifford (sphereContinuousL2 (n + 1) T)) u
  rw [hu] at h
  simp only [ContinuousLinearEquiv.symm_apply_apply, sphereCoordinates_apply] at h
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, ← h]

/-- The Clifford-valued pairing is real bilinear. -/
theorem cliffordSphereInnerL2_smul_smul {N : ℕ} (a b : ℝ) (x y : CliffordSphereL2 N) :
    cliffordSphereInnerL2 (a • x) (b • y) = (a * b) • cliffordSphereInnerL2 x y := by
  apply (euclideanCliffordCoordinateEquiv N).injective
  funext T
  simp only [euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2, map_smul, Pi.smul_apply,
    inner_smul_left, inner_smul_right, smul_eq_mul, RCLike.conj_to_real]
  ring

/-- **The kernel element and its boundary values**, `m ≥ 2`, `0 ≤ r < 1`: the boundary value `G`
of `diracEigenSobolevKernelFun` is `η ↦ K_p^λ(rω′, η)`, its pieces are `c_k^{−2p}` times those of
the boundary value `G₀` of the `H²_λ` kernel, and `G₀` reproduces `H²_λ`. -/
theorem exists_diracEigenSobolevKernelFun_boundary (hn : 1 ≤ n) (p : ℕ) (μ : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) :
    IsDiracEigenHardy μ (diracEigenSobolevKernelFun p μ r w) ∧
      ∃ T G₀ : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
        (∀ η, T η = 𝔈 (diracEigenSobolevKernel p μ r w η)) ∧
        (∀ η, G₀ η = 𝔈 (diracEigenSzegoKernel μ r w η)) ∧
        Tendsto (hardySlice (diracEigenSobolevKernelFun p μ r w)) (𝓝[<] 1)
          (𝓝 (sphereContinuousL2 (n + 1) T)) ∧
        ∀ k, sphericalMonogenicProjection (n + 1) k (sphereContinuousL2 (n + 1) T) =
            sobolevHardyKernelWeight n p k •
              sphericalMonogenicProjection (n + 1) k (sphereContinuousL2 (n + 1) G₀) ∧
          sphericalMonogenicPositionProjection (n + 1) k (sphereContinuousL2 (n + 1) T) =
            sobolevHardyKernelWeight n p k •
              sphericalMonogenicPositionProjection (n + 1) k (sphereContinuousL2 (n + 1) G₀) := by
  set a := sobolevHardyKernelWeight n p
  obtain ⟨hN, hg, T, hT, hlim⟩ := exists_isDiracEigenHardy_tendsto_weighted hn μ hr0 hr1 w
    (abs_sobolevHardyKernelWeight_le hn p)
  obtain ⟨hN₀, hg₀, G₀, hG₀, hlim₀⟩ := exists_isDiracEigenHardy_tendsto_weighted hn μ hr0 hr1 w
    (a := fun _ => 1) (B := 1) fun _ => by simp
  refine ⟨hg, T, G₀, fun η => ((hasSum_diracEigenSobolevKernel hn p μ hr0 hr1 w η).unique (hT η)).symm,
    fun η => (hG₀ η).unique (by simpa using hasSum_diracEigenSzegoKernel hn μ hr0 hr1 w η),
    hlim, fun k => ?_⟩
  have hP : ∀ k, a k • diracEigenSzegoPoly μ k r w ∈ homogeneousMonogenicSubmodule (n + 1) k :=
    fun k => Submodule.smul_mem _ _ (diracEigenSzegoPoly_mem μ k r w)
  have hP₀ : ∀ k, (fun _ => (1 : ℝ)) k • diracEigenSzegoPoly μ k r w ∈
      homogeneousMonogenicSubmodule (n + 1) k :=
    fun k => Submodule.smul_mem _ _ (diracEigenSzegoPoly_mem μ k r w)
  have hb := projection_boundary_of_expansion hlim fun k R hR =>
    projection_hardySlice_diracEigenModeSum hP hN hR.1.le hR.2 k
  have hb₀ := projection_boundary_of_expansion hlim₀ fun k R hR =>
    projection_hardySlice_diracEigenModeSum hP₀ hN₀ hR.1.le hR.2 k
  obtain ⟨h1, h2⟩ := hb k
  obtain ⟨h1₀, h2₀⟩ := hb₀ k
  simp only [one_smul] at h1₀ h2₀
  constructor
  · rw [h1, h1₀, map_smul, smul_comm]
  · rw [h2, h2₀, polynomialPosition, map_smul, map_smul, ← polynomialPosition, smul_comm]

/-- **`K_p^λ(x, ·)` belongs to `W_p^λ`** [BVAbv, Theorem 3.1], in its second variable, `m ≥ 2`,
`x = rω′`: the energies of the pieces of its boundary value are `c_k^{−4p}` times those of `G₀`,
so `∑_k c_k^{2p} · c_k^{−4p} (‖P(k) G₀‖² + ‖Q(k) G₀‖²) ≤ ((m − 1)/2)^{−2p} ‖G₀‖²`. -/
theorem isDiracEigenSobolevHardy_diracEigenSobolevKernelFun (hn : 1 ≤ n) (p : ℕ) (μ : ℝ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) :
    IsDiracEigenSobolevHardy p μ (diracEigenSobolevKernelFun p μ r w) := by
  obtain ⟨hg, T, G₀, -, -, hlim, hproj⟩ :=
    exists_diracEigenSobolevKernelFun_boundary hn p μ hr0 hr1 w
  refine (isDiracEigenSobolevHardy_iff hn p μ _).2 ⟨hg, _, hlim, ?_⟩
  rw [mem_sobolevHardyDomain_iff]
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
    ((hasSum_norm_sq_sphericalMonogenicProjection_add (sphereContinuousL2 (n + 1) G₀)).summable.mul_left
      (((n : ℝ) / 2) ^ (2 * p))⁻¹)
  · have : 0 ≤ sobolevHardyWeight n k ^ (2 * p) := by rw [pow_mul]; positivity
    positivity
  · rw [(hproj k).1, (hproj k).2, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      sq_abs, ← mul_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hw := pow_pos (sobolevHardyWeight_pos hn k) (2 * p)
    have e : sobolevHardyWeight n k ^ (2 * p) * sobolevHardyKernelWeight n p k ^ 2 =
        sobolevHardyKernelWeight n p k := by
      rw [sobolevHardyKernelWeight]; field_simp
    rw [e]
    exact (le_abs_self _).trans (abs_sobolevHardyKernelWeight_le hn p k)

/-- **The reproducing property of `K_p^λ`** [BVAbv, Theorem 3.1], `m ≥ 2`, `0 ≤ r < 1`: for
`f ∈ W_p^λ`, `(K_p^λ(rω′, ·), f)_{W_p} = lim_s ∫ \overline{A K_s} A f_s dS = f(rω′)`. -/
theorem tendsto_inner_diracEigenSobolevKernelFun (hn : 1 ≤ n) (p : ℕ) {μ : ℝ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) :
    Tendsto (fun s => 𝔈 (cliffordSphereInnerL2
      (diracEigenSobolevSlice p (diracEigenSobolevKernelFun p μ r w) s)
      (diracEigenSobolevSlice p f s))) (𝓝[<] 1) (𝓝 (𝔈 (f (r • 𝔢 w)))) := by
  obtain ⟨-, T, G₀, -, hG₀, hlim, hproj⟩ :=
    exists_diracEigenSobolevKernelFun_boundary hn p μ hr0 hr1 w
  have hK := isDiracEigenSobolevHardy_diracEigenSobolevKernelFun hn p μ hr0 hr1 w
  have hfH := hf.isDiracEigenHardy hn
  obtain ⟨F, hF⟩ := hfH.exists_tendsto_hardySlice
  have h := hK.tendsto_inner hn hf hlim hF
  convert h using 2
  set G := sphereContinuousL2 (n + 1) T
  set K₀ := sphereContinuousL2 (n + 1) G₀
  obtain ⟨-, hGd, -⟩ := hK.tendsto hn hlim
  obtain ⟨-, hFd, -⟩ := hf.tendsto hn hF
  -- the `L²` pairing with the `H²_λ` kernel
  have h₀ : f (r • 𝔢 w) = cliffordSphereInnerL2 K₀ F := by
    rw [hfH.eq_sphereIntegral_diracEigenSzegoKernel hn hF hr0 hr1 w,
      cliffordSphereInnerL2_eq_sphereInner, sphereInner]
    refine sphereIntegral_congr_ae ?_
    filter_upwards [sphereL2Clifford_sphereContinuousL2_ae_eq G₀] with η hη
    rw [hη, hG₀, LinearEquiv.symm_apply_apply]
  -- Parseval, piece by piece
  have hP1 := hasSum_cliffordSphereInnerL2_sphericalMonogenicProjection K₀ F
  have hP2 := hasSum_cliffordSphereInnerL2_sphericalMonogenicProjection
    (sobolevHardyApply n p G) (sobolevHardyApply n p F)
  rw [h₀]
  refine hP1.unique (hP2.congr_fun fun k => ?_)
  obtain ⟨hAG1, hAG2⟩ := projection_sobolevHardyApply hGd k
  obtain ⟨hAF1, hAF2⟩ := projection_sobolevHardyApply hFd k
  rw [hAG1, hAG2, hAF1, hAF2, (hproj k).1, (hproj k).2, smul_smul, smul_smul,
    cliffordSphereInnerL2_smul_smul, cliffordSphereInnerL2_smul_smul, mul_assoc, mul_assoc,
    sobolevHardyKernelWeight_mul hn, sobolevHardyKernelWeight_mul_neg hn, one_smul, one_smul]

/-- **[BVAbv, Theorem 3.1 (i)]**, `m ≥ 2`: a reproducing kernel of `W_p^λ` at every point `t` of
the ball, `K(·, t) ∈ W_p^λ` with `(K(·, t), f)_{W_p} = f(t)`; with
`exists_tendsto_diracEigenSobolevNorm` (completeness) and `IsDiracEigenSobolevHardy.tendsto_inner`
this makes `W_p^λ` a Hilbert module with reproducing kernel. -/
theorem exists_diracEigenSobolevKernel (hn : 1 ≤ n) (p : ℕ) (μ : ℝ) :
    ∃ K : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ t, euclideanNormSq t < 1 → IsDiracEigenSobolevHardy p μ (fun x => K x t)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        IsDiracEigenSobolevHardy p μ f → ∀ t, euclideanNormSq t < 1 →
          Tendsto (fun s => 𝔈 (cliffordSphereInnerL2
            (diracEigenSobolevSlice p (fun x => K x t) s) (diracEigenSobolevSlice p f s)))
            (𝓝[<] 1) (𝓝 (𝔈 (f t))) := by
  choose u hu using fun t : EuclideanPoint (n + 1) => exists_polar_unitSphere t
  have hlt : ∀ t : EuclideanPoint (n + 1), euclideanNormSq t < 1 → euclideanNorm t < 1 :=
    fun t ht => euclideanNorm_lt_one_of_normSq ht
  refine ⟨fun x t => diracEigenSobolevKernelFun p μ (euclideanNorm t) (u t) x,
    fun t ht => isDiracEigenSobolevHardy_diracEigenSobolevKernelFun hn p μ
      (euclideanNorm_nonneg t) (hlt t ht) (u t), fun f hf t ht => ?_⟩
  have h := tendsto_inner_diracEigenSobolevKernelFun hn p (euclideanNorm_nonneg t) (hlt t ht)
    (u t) hf
  rwa [← hu t] at h

/-! ## The paper's form of the kernel -/

/-- **The paper's term** [BVAbv, Theorem 3.1 (ii)]:
`r^{1−m/2} [J_ν(λ) − η J_{ν+1}(λ)] (C_k^{m/2}(t) + η ω′ C_{k−1}^{m/2}(t)) [J_ν(λr) + ω′ J_{ν+1}(λr)]
/ (A_{m−1} (k + (m − 1)/2)^{2p} (J_ν(λ)² + J_{ν+1}(λ)²))`, `ν = ν_k`. -/
def diracEigenSobolevBesselTerm (p : ℕ) (μ r : ℝ) (k : ℕ) (w η : unitSphere (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  (r ^ ((1 - (n : ℝ)) / 2) / ((sphereMeasure (n + 1)).real univ *
      ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p) *
      (besselJ (besselOrder n k) μ ^ 2 + besselJ (besselOrder n k + 1) μ ^ 2))) •
    ((besselJ (besselOrder n k) μ • (1 : EuclideanCliffordAlgebra (n + 1)) -
        besselJ (besselOrder n k + 1) μ • ι₁ (𝔢 η)) * gegenbauerHalfFactor n k η w *
      (besselJ (besselOrder n k) (μ * r) • (1 : EuclideanCliffordAlgebra (n + 1)) +
        besselJ (besselOrder n k + 1) (μ * r) • ι₁ (𝔢 w)))

theorem diracEigenSobolevBesselTerm_eq (p : ℕ) (μ r : ℝ) (k : ℕ) (w η : unitSphere (n + 1)) :
    diracEigenSobolevBesselTerm p μ r k w η =
      sobolevHardyKernelWeight n p k • diracEigenSzegoBesselTerm μ r k w η := by
  rw [diracEigenSobolevBesselTerm, diracEigenSzegoBesselTerm, smul_smul, natCast_add_half_eq_sobolevHardyWeight,
    sobolevHardyKernelWeight]
  congr 1
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **The kernel in the paper's form** [BVAbv, Theorem 3.1 (ii)], `λ > 0`, `0 < r < 1`, `m ≥ 3`. -/
theorem hasSum_diracEigenSobolevBesselTerm (hn : 2 ≤ n) (p : ℕ) {μ r : ℝ} (hμ : 0 < μ)
    (hr0 : 0 < r) (hr1 : r < 1) (w η : unitSphere (n + 1)) :
    HasSum (fun k => 𝔈 (diracEigenSobolevBesselTerm p μ r k w η))
      (𝔈 (diracEigenSobolevKernel p μ r w η)) :=
  (hasSum_diracEigenSobolevKernel (by omega) p μ hr0.le hr1 w η).congr_fun fun k => by
    rw [diracEigenSobolevBesselTerm_eq, diracEigenSzegoBesselTerm_eq hn hμ hr0]

/-- **The reproducing kernel of `W_p^λ` in the paper's form** [BVAbv, Theorem 3.1 (ii)], `λ > 0`,
`m ≥ 3`: a kernel `K` whose values for `0 < r < 1` are the sums of the paper's series, with, for
each `rω′`, an element of `W_p^λ` whose boundary value is `K(rω′, ·)` and which reproduces
`W_p^λ` at `rω′`. -/
theorem exists_diracEigenSobolevKernel_besselJ (hn : 2 ≤ n) (p : ℕ) {μ : ℝ} (hμ : 0 < μ) :
    ∃ K : ℝ → unitSphere (n + 1) → unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ r ∈ Ioo (0 : ℝ) 1, ∀ w η : unitSphere (n + 1),
        HasSum (fun k => 𝔈 (diracEigenSobolevBesselTerm p μ r k w η)) (𝔈 (K r w η))) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ w : unitSphere (n + 1),
        ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          IsDiracEigenSobolevHardy p μ g ∧
          (∃ T : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
            (∀ η, T η = 𝔈 (K r w η)) ∧
            Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 (sphereContinuousL2 (n + 1) T))) ∧
          ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
            IsDiracEigenSobolevHardy p μ f →
              Tendsto (fun s => 𝔈 (cliffordSphereInnerL2 (diracEigenSobolevSlice p g s)
                (diracEigenSobolevSlice p f s))) (𝓝[<] 1) (𝓝 (𝔈 (f (r • 𝔢 w)))) := by
  refine ⟨diracEigenSobolevKernel p μ, fun r hr w η =>
    hasSum_diracEigenSobolevBesselTerm hn p hμ hr.1 hr.2 w η, fun r hr w => ?_⟩
  obtain ⟨-, T, -, hT, -, hlim, -⟩ :=
    exists_diracEigenSobolevKernelFun_boundary (by omega) p μ hr.1.le hr.2 w
  exact ⟨_, isDiracEigenSobolevHardy_diracEigenSobolevKernelFun (by omega) p μ hr.1.le hr.2 w,
    ⟨T, hT, hlim⟩, fun f hf => tendsto_inner_diracEigenSobolevKernelFun (by omega) p hr.1.le hr.2 w hf⟩

/-! ## The limit `λ → 0` -/

/-- **The limit `λ → 0` of `K_p^λ`** [BVAbv, Remark after Theorem 3.1], `m ≥ 3`, `0 ≤ r < 1`:
`K_p^λ(rω′, η) → (1/A_{m−1}) ∑_k r^k (C_k^{m/2}(t) + η ω′ C_{k−1}^{m/2}(t))/(k + (m − 1)/2)^{2p}`,
dominated convergence as for `tendsto_diracEigenSzegoKernel_zero`; the limit is `K_p^0`, the
reproducing kernel of `W_p^0` (`tendsto_inner_diracEigenSobolevKernelFun` at `λ = 0`). -/
theorem tendsto_diracEigenSobolevKernel_series (hn : 2 ≤ n) (p : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (w η : unitSphere (n + 1)) :
    Tendsto (fun μ => 𝔈 (diracEigenSobolevKernel p μ r w η)) (𝓝 0)
      (𝓝 (∑' k : ℕ, 𝔈 ((r ^ k * ((sphereMeasure (n + 1)).real univ)⁻¹ /
        ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p)) • gegenbauerHalfFactor n k η w))) ∧
      ∑' k : ℕ, 𝔈 ((r ^ k * ((sphereMeasure (n + 1)).real univ)⁻¹ /
        ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p)) • gegenbauerHalfFactor n k η w) =
        𝔈 (diracEigenSobolevKernel p 0 r w η) := by
  obtain ⟨c, hc0, hc⟩ := exists_bound_diracEigenSzegoTerm_of_abs_le_one (n := n) (by omega)
  set B := (((n : ℝ) / 2) ^ (2 * p))⁻¹
  have hB := abs_sobolevHardyKernelWeight_le (n := n) (by omega) p
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hterm0 : ∀ k, 𝔈 (sobolevHardyKernelWeight n p k • cliffordConj (diracEigenSzegoTerm 0 k r w η)) =
      𝔈 ((r ^ k * ((sphereMeasure (n + 1)).real univ)⁻¹ /
        ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p)) • gegenbauerHalfFactor n k η w) := by
    intro k
    rw [diracEigenSzegoTerm_zero, LinearMap.map_smul, cliffordConj_monogenicBasisKernel,
      monogenicBasisKernel_eq_gegenbauerHalfFactor hn, smul_smul, smul_smul, natCast_add_half_eq_sobolevHardyWeight,
      sobolevHardyKernelWeight]
    congr 2
    ring
  have hval : ∑' k : ℕ, 𝔈 ((r ^ k * ((sphereMeasure (n + 1)).real univ)⁻¹ /
      ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p)) • gegenbauerHalfFactor n k η w) =
      𝔈 (diracEigenSobolevKernel p 0 r w η) := by
    simp_rw [← hterm0]
    exact (hasSum_diracEigenSobolevKernel (by omega) p 0 hr0 hr1 w η).tsum_eq
  refine ⟨?_, hval⟩
  rw [hval]
  simp only [diracEigenSobolevKernel, LinearEquiv.apply_symm_apply]
  refine tendsto_tsum_of_dominated_convergence (bound := fun k => B * (‖cliffordConjCoord (n + 1)‖ *
    (c * (((k : ℝ) + 1) ^ (2 * n + 2) * r ^ k))))
    ((((summable_succ_pow_mul_pow (2 * n + 2) hr0 hr1).mul_left c).mul_left _).mul_left B)
    (fun k => ?_) ?_
  · simp only [map_smul]
    exact ((continuous_diracEigenSzegoTerm_param k r w η).tendsto 0).const_smul _
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with μ hμ k
    have hμ' : |μ| ≤ 1 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hμ
    rw [map_smul, norm_smul, Real.norm_eq_abs, ← cliffordConjCoord_apply]
    exact mul_le_mul (hB k) (((cliffordConjCoord (n + 1)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hc μ hμ' r ⟨hr0, hr1.le⟩ k w η) (norm_nonneg _)))
      (norm_nonneg _) hB0

/-- **`K_p^0` is the reproducing kernel of `W_p^0`** [BVAbv, Remark after Theorem 3.1], `m ≥ 3`,
`0 ≤ r < 1`: the limit of `K_p^λ` as `λ → 0` is
`(1/A_{m−1}) ∑_k r^k (C_k^{m/2}(t) + η ω′ C_{k−1}^{m/2}(t))/(k + (m − 1)/2)^{2p}`, the boundary
value of an element of `W_p^0` which reproduces `W_p^0` at `rω′`. -/
theorem tendsto_diracEigenSobolevKernel_zero_reproducing (hn : 2 ≤ n) (p : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) :
    (∀ η, Tendsto (fun μ => 𝔈 (diracEigenSobolevKernel p μ r w η)) (𝓝 0)
      (𝓝 (∑' k : ℕ, 𝔈 ((r ^ k * ((sphereMeasure (n + 1)).real univ)⁻¹ /
        ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p)) • gegenbauerHalfFactor n k η w)))) ∧
      ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        IsDiracEigenSobolevHardy p 0 g ∧
        (∃ T : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
          (∀ η, T η = ∑' k : ℕ, 𝔈 ((r ^ k * ((sphereMeasure (n + 1)).real univ)⁻¹ /
            ((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p)) • gegenbauerHalfFactor n k η w)) ∧
          Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 (sphereContinuousL2 (n + 1) T))) ∧
        ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          IsDiracEigenSobolevHardy p 0 f →
            Tendsto (fun s => 𝔈 (cliffordSphereInnerL2 (diracEigenSobolevSlice p g s)
              (diracEigenSobolevSlice p f s))) (𝓝[<] 1) (𝓝 (𝔈 (f (r • 𝔢 w)))) := by
  obtain ⟨-, T, -, hT, -, hlim, -⟩ :=
    exists_diracEigenSobolevKernelFun_boundary (by omega) p 0 hr0 hr1 w
  refine ⟨fun η => (tendsto_diracEigenSobolevKernel_series hn p hr0 hr1 w η).1,
    _, isDiracEigenSobolevHardy_diracEigenSobolevKernelFun (by omega) p 0 hr0 hr1 w,
    ⟨T, fun η => by rw [hT, (tendsto_diracEigenSobolevKernel_series hn p hr0 hr1 w η).2], hlim⟩,
    fun f hf => tendsto_inner_diracEigenSobolevKernelFun (by omega) p hr0 hr1 w hf⟩

end CliffordAnalysis
