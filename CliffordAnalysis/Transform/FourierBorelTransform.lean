/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.LaurentAnnulus

/-!
# The generalized Fourier–Borel transform through `H(u, y)`

[BDS82, 32.13–32.15, pp. 275–278], `n + 1 ≥ 3`, at the level of functions. The kernel `H(u, y) = ∑ₖ
qₖ(u, y)/k!` of [BDS82, 15.8.3, p. 134], the analogue of `e^{u/z}/z`, is left and right monogenic in
`u ∈ ℝ^{n+1}` and in `y ∈ ℝ^{n+1} ∖ {0}` separately, with `H(u, y) → 0` as `y → ∞`
(`FunctionTheory/LaurentKernelEstimate.lean`, `Harmonic/LaurentKernel.lean`). For a left monogenic
`T` the source pairs `T` with `H` through spheres about the origin; we write

`σ₊(T)(y) = ∫_{|u|=ρ} H(u, y) dσ_u T(u)`   (`fourierBorelPlus`),
`σ₋(T)(y) = ∫_{|u|=ρ} H(y, u) dσ_u T(u)`   (`fourierBorelMinus`),

the single sphere integrals to which the source reduces `⟨T_u, H(u, y)⟩` and `⟨T_u, H(y, u)⟩`
in 32.14 (`T ∈ M_(r)(R₁, R₂)`) and in 32.15 (`T ∈ M̄_(r)(R₁, R₂)`, germs on a larger set), each
in the cases `R₁ ≤ R₂` (`T` monogenic in `|u| < R₁` and in `|u| > R₂`, vanishing at infinity,
[BDS82, 32.3, p. 266]) and `R₁ > R₂` (`T` monogenic in the annulus `R₂ < |u| < R₁`), up to the
signs the source records there. We prove:

* **`σ₊(T)` is left monogenic in `ℝ^{n+1} ∖ {0}`** (`smoothMonogenicOnNhd_fourierBorelPlus`) **and
  tends to `0` at infinity** (`tendsto_fourierBorelPlus_cocompact`), **`σ₋(T)` is left entire**
  (`smoothMonogenic_fourierBorelMinus`), for every `T` continuous on the sphere: the source's
  "clearly σ₊(T) is left monogenic in `ℝ₀^{m+1}` and `lim σ₊(T)(y) = 0`", "which is a left entire
  function";
* **the integrals do not depend on the sphere** for `T` left monogenic near the closed annulus
  between two spheres (`fourierBorelPlus_eq_of_annulus`, `fourierBorelMinus_eq_of_annulus`), by
  Cauchy's theorem, `H(·, y)` being right entire and `H(y, ·)` right monogenic off the origin; this
  is the source's freedom in the choice of `η` and of the radius `(R₁ + R₂)/2`;
* **the inner sphere of 32.14 drops out** of `σ₊`: `∫_{|u|=r} H(u, y) dσ_u T(u) = 0` for `T` left
  monogenic near the closed ball `|u| ≤ r` (`fourierBorelPlus_eq_zero_of_ball`), the source's
  `∫_{∂[B(R₂+η)∖B(R₁−η)]} = ∫_{∂B(R₂+η)}`; and **the outer sphere drops out** of `σ₋`:
  `∫_{|u|=r} H(y, u) dσ_u T(u) = 0` for `T` left monogenic in `|u| > R`, `r > R`, with `T → 0` at
  infinity (`fourierBorelMinus_eq_zero_of_exterior`), the source's
  `∫_{∂[B(R₂+η)∖B(R₁−η)]} = −∫_{∂B(R₁−η)}`.

## The argument

Monogenicity is Morera's theorem (`smoothMonogenicOnNhd_of_ballFluxMul_eq_zero`) for a parametric
sphere integral (`smoothMonogenicOnNhd_ballFluxMul_param`): the kernel is jointly continuous, so the
integral is continuous by dominated convergence, and the flux of the integral through a sphere is,
by Fubini on the product of the two spheres, the integral of the fluxes of the kernel, which vanish
by Cauchy's theorem. The joint continuity of `(u, y) ↦ H(u, y)` on `ℝ^{n+1} × (ℝ^{n+1} ∖ {0})`
(`continuousOn_laurentExpKernel`) is that of the terms `qₖ(u, y) = D^k E(y)(−u, …, −u)/k!`
(`continuousOn_laurentKernel`) and the uniform bound
`|qₖ(u, y)|/k! ≤ C δ^{1−n} (2|u|/δ)ᵏ/k!` for `|y| ≥ δ` of [BDS82, 15.8.1, p. 133]
(`exists_norm_laurentKernel_le_of_le_norm`), which also gives `|H(u, y)| ≤ C e^{2|u|} |y|^{−n}` for
`|y| ≥ 1`, hence the decay of `σ₊(T)` and the vanishing of `∫_{|u|=r} H(y, u) dσ_u T(u)`, constant
in `r` and `o(1)` as `r → ∞`.

## Deviations

The source's `T` ranges over the modules `M_(r)(R₁, R₂)`, `M̄_(r)(R₁, R₂)` and its transform
`σ = σ₊ + σ₋` (32.16) over their inductive limits; here `T` is a function and each part is a
single sphere integral, with the sign of the source's case left to the reader (32.14:
`σ₊ = ∫_{∂B(R₂+η)}`, `σ₋ = −∫_{∂B(R₁−η)}`; 32.14, `R₁ > R₂`, and 32.15, `R₁ ≥ R₂`:
`σ₊ = −∫_{∂B((R₁+R₂)/2)}`, `σ₋ = ∫_{∂B((R₁+R₂)/2)}`; 32.15, `R₁ < R₂`: `σ₊ = ∫_{∂B(R₂−η)}`,
`σ₋ = −∫_{∂B(R₁+η)}`). The truncated kernels `H₊`, `H₋` of 32.14, which only serve to place
`H` in the dual module, are not needed. The growth of `σ(T)` (Theorem 32.17) is
`Transform/FourierBorelGrowth.lean`.
Values are in coordinates, as for `ballFluxMul`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Joint continuity of `H(u, y)` -/

section Kernel

variable {N : ℕ}

/-- **`(u, y) ↦ qₖ(u, y)` is continuous on `ℝᴺ × (ℝᴺ ∖ {0})`**: `qₖ(u, y) = D^k E(y)(−u, …, −u)/k!`
with `D^k E` continuous off the origin. -/
theorem continuousOn_laurentKernel (k : ℕ) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      laurentKernel N k p.1 p.2) (univ ×ˢ {y | y ≠ 0}) := by
  intro p hp
  have hy : p.2 ≠ 0 := hp.2
  refine ContinuousAt.continuousWithinAt ?_
  have hF := contDiffAt_cliffordCoordinatesL2_cauchyKernel (n := N) hy
  have hM : ContinuousAt
      (fun y => iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel N)) y) p.2 :=
    hF.continuousAt_iteratedFDeriv (by exact_mod_cast le_top)
  have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      (iteratedFDeriv ℝ k (cliffordCoordinatesL2 (cauchyKernel N)) q.2,
        fun _ : Fin k => -q.1)) p :=
    (hM.comp continuous_snd.continuousAt).prodMk
      (continuous_pi fun _ => continuous_fst.neg).continuousAt
  have h3 := continuous_eval.continuousAt.comp h2
  simp only [laurentKernel, cliffordCoordinatesL2_cliffordTaylorTerm]
  exact h3.const_smul ((k.factorial : ℝ))⁻¹

/-- **`(u, y) ↦ H(u, y)` is continuous on `ℝᴺ × (ℝᴺ ∖ {0})`**, `N ≥ 3`: the series converges
uniformly on `|u| < A`, `|y| > δ` by the bound of [BDS82, 15.8.1, p. 133]. -/
theorem continuousOn_laurentExpKernel (hN : 3 ≤ N) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      laurentExpKernel N p.1 p.2) (univ ×ˢ {y | y ≠ 0}) := by
  unfold laurentExpKernel
  obtain ⟨C, hC, hb⟩ := exists_norm_laurentKernel_le_of_le_norm hN
  intro p hp
  have hy : 0 < ‖p.2‖ := norm_pos_iff.2 hp.2
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = ‖p.2‖ / 2 := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A, A = ‖p.1‖ + 1 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; positivity
  set s : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
    {q | ‖q.1‖ < A ∧ δ < ‖q.2‖}
  have hs : IsOpen s := (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
    (isOpen_lt continuous_const (continuous_norm.comp continuous_snd))
  have hps : p ∈ s := ⟨by rw [hAdef]; linarith, by rw [hδdef]; linarith⟩
  have hcont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) =>
      ∑' k, ((k.factorial : ℝ))⁻¹ • laurentKernel N k q.1 q.2) s := by
    refine continuousOn_tsum
      (u := fun k => C * δ ^ (1 - (N : ℝ)) * ((2 * A / δ) ^ k / k.factorial))
      (fun k => ?_) ((Real.summable_pow_div_factorial (2 * A / δ)).mul_left
        (C * δ ^ (1 - (N : ℝ)))) (fun k q hq => ?_)
    · exact ((continuousOn_laurentKernel (N := N) k).mono
        fun q (hq : q ∈ s) => ⟨mem_univ _, norm_pos_iff.1 (hδ.trans hq.2)⟩).const_smul
          ((k.factorial : ℝ))⁻¹
    · refine (hb k q.1 q.2 hδ hq.2.le).trans ?_
      have h1 : 2 * ‖q.1‖ / δ ≤ 2 * A / δ := by gcongr; exact hq.1.le
      have h0 : 0 ≤ 2 * ‖q.1‖ / δ := by positivity
      have hk : (2 * ‖q.1‖ / δ) ^ k ≤ (2 * A / δ) ^ k := pow_le_pow_left₀ h0 h1 k
      have hc : 0 ≤ C * δ ^ (1 - (N : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hδ.le _)
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk (by positivity)) hc
  exact (hcont.continuousAt (hs.mem_nhds hps)).continuousWithinAt

/-- `|H(u, y)| ≤ C e^{2|u|} |y|^{1−N}` for `|y| ≥ 1`, `N ≥ 3`. -/
theorem exists_norm_laurentExpKernel_le_of_one_le (hN : 3 ≤ N) :
    ∃ C, 0 ≤ C ∧ ∀ u y : EuclideanSpace ℝ (Fin N), 1 ≤ ‖y‖ →
      ‖laurentExpKernel N u y‖ ≤ C * Real.exp (2 * ‖u‖) * ‖y‖ ^ (1 - (N : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := exists_norm_laurentKernel_le_of_le_norm hN
  refine ⟨C, hC, fun u y hy => ?_⟩
  have hy0 : 0 < ‖y‖ := one_pos.trans_le hy
  have hterm : ∀ k : ℕ, ‖((k.factorial : ℝ))⁻¹ • laurentKernel N k u y‖ ≤
      C * ‖y‖ ^ (1 - (N : ℝ)) * ((2 * ‖u‖) ^ k / k.factorial) := fun k => by
    refine (hb k u y hy0 le_rfl).trans ?_
    have h1 : 2 * ‖u‖ / ‖y‖ ≤ 2 * ‖u‖ := div_le_self (by positivity) hy
    have hc : 0 ≤ C * ‖y‖ ^ (1 - (N : ℝ)) := mul_nonneg hC (Real.rpow_nonneg hy0.le _)
    have hk : (2 * ‖u‖ / ‖y‖) ^ k ≤ (2 * ‖u‖) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hk (by positivity)) hc
  have hsum : HasSum (fun k : ℕ => C * ‖y‖ ^ (1 - (N : ℝ)) * ((2 * ‖u‖) ^ k / k.factorial))
      (C * ‖y‖ ^ (1 - (N : ℝ)) * Real.exp (2 * ‖u‖)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (2 * ‖u‖)
    rw [← Real.exp_eq_exp_ℝ] at h
    exact h.mul_left _
  calc ‖laurentExpKernel N u y‖
      ≤ C * ‖y‖ ^ (1 - (N : ℝ)) * Real.exp (2 * ‖u‖) := tsum_of_norm_bounded hsum hterm
    _ = C * Real.exp (2 * ‖u‖) * ‖y‖ ^ (1 - (N : ℝ)) := by ring

/-- `u ↦ H(u, y)` as a Clifford-valued function is the series `∑ qₖ(·, y)/k!`, `y ≠ 0`. -/
theorem laurentExpKernelFun_symm_eq_laurentSeries {y : EuclideanPoint N} (hy : y ≠ 0) :
    (fun u => laurentExpKernelFun N ((euclideanSpaceEquiv N).symm u) y) =
      laurentSeries N (fun k => ((k.factorial : ℝ))⁻¹) ((euclideanSpaceEquiv N).symm y) := by
  funext u
  simp [laurentExpKernelFun, laurentSeries, laurentExpKernel, hy]

/-- **`u ↦ H(u, y)` is right monogenic on `ℝᴺ`** [BDS82, 15.8.3, p. 134], `N ≥ 2`, `y ≠ 0`. -/
theorem smoothRightDirac_laurentSeries_inv_factorial (hN : 2 ≤ N) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ≠ 0) :
    EqOn (smoothRightDirac (laurentSeries N (fun k => ((k.factorial : ℝ))⁻¹) y)) 0 univ := by
  intro x _
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hc : ∀ R : ℝ, ∀ r, 0 ≤ r → r < R →
      Summable fun k => |((k.factorial : ℝ))⁻¹| * r ^ k := fun R r _ _ => by
    simpa [abs_inv, div_eq_inv_mul] using Real.summable_pow_div_factorial r
  refine laurentSeries_smoothRightDirac hN (hc ((‖(euclideanSpaceEquiv N).symm x‖ + 1) / ‖y‖))
    hy ?_
  simp [div_mul_cancel₀ _ hy0.ne']

end Kernel

/-! ## Morera's theorem for parametric sphere integrals -/

variable {n : ℕ}

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- Reassociating the double sphere integrand. -/
theorem smul_mulCoord_smul_mulCoord (s t : ℝ) (a b c d e : EuclideanCliffordAlgebra (n + 1)) :
    s • 𝕄 (𝕄 (𝔈 a) (𝔈 b)) (t • 𝕄 (𝕄 (𝔈 c) (𝔈 d)) (𝔈 e)) =
      t • 𝕄 (𝕄 (s • 𝕄 (𝕄 (𝔈 a) (𝔈 b)) (𝔈 c)) (𝔈 d)) (𝔈 e) := by
  simp only [map_smul, smul_apply, cliffordMulCoord_apply, smul_smul,
    mul_comm s t, mul_assoc]

/-- **Parametric sphere integrals of monogenic kernels are monogenic**: for `K(u, ·)` left
monogenic on an open `V` for every `u` on the sphere `|u − c| = ρ`, `(u, y) ↦ K(u, y)` continuous
there, and `T` continuous on the sphere, `y ↦ ∫_{|u−c|=ρ} K(u, y) dσ_u T(u)` is left monogenic on
`V`: continuous by dominated convergence, with vanishing fluxes by Fubini and Cauchy's theorem
for `K(u, ·)`, so Morera's theorem applies. -/
theorem smoothMonogenicOnNhd_ballFluxMul_param (hn : 2 ≤ n + 1) {c : EuclideanPoint (n + 1)}
    {ρ : ℝ} {K : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V)
    (hK : ContinuousOn (fun q : unitSphere (n + 1) × EuclideanPoint (n + 1) =>
      cliffordCoordinates (K (c + ρ • 𝔢 q.1)) q.2) (univ ×ˢ V))
    (hT : Continuous fun w : unitSphere (n + 1) => cliffordCoordinates T (c + ρ • 𝔢 w))
    (hmono : ∀ w : unitSphere (n + 1), SmoothMonogenicOnNhd (K (c + ρ • 𝔢 w)) V) :
    SmoothMonogenicOnNhd (fun y => (𝔈).symm (ballFluxMul c ρ (fun u => K u y) T)) V := by
  have hv : Continuous fun w : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 w) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  obtain ⟨G, hGdef⟩ : ∃ G : unitSphere (n + 1) × EuclideanPoint (n + 1) →
      EuclideanCliffordCoordinates (n + 1), G = fun q => ρ ^ n • 𝕄 (𝕄
        (cliffordCoordinates (K (c + ρ • 𝔢 q.1)) q.2) (cliffordVectorCoord (n + 1) (𝔢 q.1)))
          (cliffordCoordinates T (c + ρ • 𝔢 q.1)) := ⟨_, rfl⟩
  have hΦ : ∀ y, ballFluxMul c ρ (fun u => K u y) T = ∫ w, G (w, y) ∂sphereMeasure (n + 1) :=
    fun y => by
      unfold ballFluxMul
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      rw [ballFluxMul_integrand_eq, hGdef]
      simp only [cliffordCoordinates_apply]
  have hGc : ContinuousOn G (univ ×ˢ V) := by
    rw [hGdef]
    refine (continuousOn_const (c := (ρ ^ n : ℝ))).smul ?_
    refine ContinuousOn.clm_apply ?_ (hT.comp continuous_fst).continuousOn
    exact ((𝕄).continuous.comp_continuousOn
      ((𝕄).continuous.comp_continuousOn hK |>.clm_apply (hv.comp continuous_fst).continuousOn))
  set F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun y => (𝔈).symm (ballFluxMul c ρ (fun u => K u y) T) with hFdef
  have hFc : ∀ y, cliffordCoordinates F y = ∫ w, G (w, y) ∂sphereMeasure (n + 1) := fun y => by
    rw [cliffordCoordinates_apply, hFdef]
    simp only [LinearEquiv.apply_symm_apply]
    exact hΦ y
  -- continuity on `V`
  have hcont : ContinuousOn (cliffordCoordinates F) V := by
    refine continuousOn_of_forall_continuousAt fun y₀ hy₀ => ?_
    obtain ⟨B, hBn, hBV, hBc⟩ := local_compact_nhds (hV.mem_nhds hy₀)
    obtain ⟨M, hM⟩ := (isCompact_univ.prod hBc).exists_bound_of_continuousOn
      (hGc.mono (prod_mono subset_rfl hBV))
    rw [show cliffordCoordinates F = fun y => ∫ w, G (w, y) ∂sphereMeasure (n + 1) from
      funext hFc]
    refine continuousAt_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
    · filter_upwards [hBn] with y hy
      exact (hGc.comp_continuous (continuous_id.prodMk continuous_const) fun w =>
        ⟨mem_univ _, hBV hy⟩).aestronglyMeasurable
    · filter_upwards [hBn] with y hy
      exact Eventually.of_forall fun w => hM (w, y) ⟨mem_univ _, hy⟩
    · refine Eventually.of_forall fun w => ?_
      have h := hGc.continuousAt (x := (w, y₀)) (prod_mem_nhds univ_mem (hV.mem_nhds hy₀))
      exact h.comp (continuousAt_const.prodMk continuousAt_id)
  refine smoothMonogenicOnNhd_of_ballFluxMul_eq_zero hn hV hcont fun c' r hr hsub => ?_
  have hp : Continuous fun v : unitSphere (n + 1) => c' + r • 𝔢 v := by fun_prop
  have hpV : ∀ v : unitSphere (n + 1), c' + r • 𝔢 v ∈ V := fun v =>
    hsub (show euclideanNorm _ ≤ r by rw [euclideanNorm_sphere_point hr.le v])
  obtain ⟨J, hJdef⟩ : ∃ J : unitSphere (n + 1) → unitSphere (n + 1) →
      EuclideanCliffordCoordinates (n + 1), J = fun (v w : unitSphere (n + 1)) => r ^ n • 𝕄 (𝕄
        (cliffordCoordinates (fun _ => (1 : EuclideanCliffordAlgebra (n + 1))) (c' + r • 𝔢 v))
          (cliffordVectorCoord (n + 1) (𝔢 v))) (G (w, c' + r • 𝔢 v)) := ⟨_, rfl⟩
  have hJc : Continuous (Function.uncurry J) := by
    show Continuous fun q : unitSphere (n + 1) × unitSphere (n + 1) => J q.1 q.2
    rw [hJdef]
    refine (continuous_const (y := (r ^ n : ℝ))).smul ?_
    refine Continuous.clm_apply ?_ ?_
    · exact (𝕄).continuous.comp (((𝕄).continuous.comp (continuous_const (y :=
        cliffordCoordinates (fun _ => (1 : EuclideanCliffordAlgebra (n + 1))) c'))).clm_apply
          (hv.comp continuous_fst))
    · exact hGc.comp_continuous (continuous_snd.prodMk (hp.comp continuous_fst)) fun q =>
        ⟨mem_univ _, hpV q.1⟩
  have hJi : Integrable (Function.uncurry J)
      ((sphereMeasure (n + 1)).prod (sphereMeasure (n + 1))) :=
    hJc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hflux1 : ballFluxMul c' r (fun _ => 1) F =
      ∫ v, ∫ w, J v w ∂sphereMeasure (n + 1) ∂sphereMeasure (n + 1) := by
    unfold ballFluxMul
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    have hint : Integrable (fun w => G (w, c' + r • 𝔢 v)) (sphereMeasure (n + 1)) :=
      (hGc.comp_continuous (continuous_id.prodMk continuous_const) fun w =>
        ⟨mem_univ _, hpV v⟩).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    simp only [hJdef]
    rw [integral_smul, ContinuousLinearMap.integral_comp_comm _ hint, ← hFc,
      ballFluxMul_integrand_eq]
  rw [hflux1, integral_integral_swap hJi]
  refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
  -- for fixed `w`, the inner integral is a flux of `K(c + ρ w, ·)`, zero by Cauchy's theorem
  obtain ⟨L, hLdef⟩ : ∃ L : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates (n + 1), L = ρ ^ n • ((𝕄).flip
        (cliffordCoordinates T (c + ρ • 𝔢 w))).comp
          ((𝕄).flip (cliffordVectorCoord (n + 1) (𝔢 w))) :=
    ⟨_, rfl⟩
  have hJL : ∀ v, J v w = L (r ^ n • cliffordCoordinates
      (fun y => (1 : EuclideanCliffordAlgebra (n + 1)) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 v) * K (c + ρ • 𝔢 w) y)
          (c' + r • 𝔢 v)) := fun v => by
    rw [ballFluxMul_integrand_eq, hJdef, hLdef, hGdef]
    simp only [cliffordCoordinates_apply, cliffordVectorCoord_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply]
    exact smul_mulCoord_smul_mulCoord _ _ _ _ _ _ _
  have hKw := (smoothMonogenicOnNhd_iff_of_isOpen hV).1 (hmono w)
  have hzero := ballFluxMul_eq_zero hr hV hsub (g := fun _ => 1) (f := K (c + ρ • 𝔢 w))
    (by unfold CliffordContDiffOn; exact contDiffOn_const) (hKw.1.cliffordContDiffOn 1)
    (fun _ _ => by simp [smoothRightDirac, smoothPartial_const]) hKw.2
  have hint2 : Integrable (fun v : unitSphere (n + 1) => r ^ n • cliffordCoordinates
      (fun y => (1 : EuclideanCliffordAlgebra (n + 1)) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 v) * K (c + ρ • 𝔢 w) y)
          (c' + r • 𝔢 v)) (sphereMeasure (n + 1)) :=
    integrable_sphereMeasure_of_continuous (continuous_ballFluxMul_integrand hr.le
      (continuousOn_const) (((hKw.1.cliffordContDiffOn 0).continuousOn).mono fun x hx =>
        hsub (le_of_eq hx)))
  show ∫ v, J v w ∂sphereMeasure (n + 1) = 0
  simp_rw [hJL]
  rw [ContinuousLinearMap.integral_comp_comm _ hint2]
  unfold ballFluxMul at hzero
  rw [hzero, map_zero]

/-! ## The transforms -/

/-- **`σ₊(T)(y) = ∫_{|u|=ρ} H(u, y) dσ_u T(u)`** [BDS82, 32.14–32.15, pp. 275–277], in
coordinates, the source's `⟨T_u, H(u, y)⟩` up to its sign. -/
def fourierBorelPlus (ρ : ℝ) (T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (y : EuclideanPoint (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  ballFluxMul 0 ρ (fun u => laurentExpKernelFun (n + 1) ((𝔢).symm u) y) T

/-- **`σ₋(T)(y) = ∫_{|u|=ρ} H(y, u) dσ_u T(u)`** [BDS82, 32.14–32.15, pp. 275–278], in
coordinates, the source's `⟨T_u, H(y, u)⟩` up to its sign. -/
def fourierBorelMinus (ρ : ℝ) (T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (y : EuclideanPoint (n + 1)) : EuclideanCliffordCoordinates (n + 1) :=
  ballFluxMul 0 ρ (laurentExpKernelFun (n + 1) ((𝔢).symm y)) T

theorem smul_euclideanSpaceEquiv_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (w : unitSphere (n + 1)) :
    ρ • 𝔢 w ≠ 0 := by
  intro h
  have := euclideanNorm_sphere_point (c := (0 : EuclideanPoint (n + 1))) hρ.le w
  rw [zero_add, sub_zero, h,
    show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by simp [euclideanNorm, euclideanNormSq]]
    at this
  exact hρ.ne this

theorem euclideanSpaceEquiv_symm_smul_ne_zero {ρ : ℝ} (hρ : 0 < ρ) (w : unitSphere (n + 1)) :
    (𝔢).symm (ρ • 𝔢 w) ≠ 0 := fun h =>
  smul_euclideanSpaceEquiv_ne_zero hρ w ((𝔢).symm.map_eq_zero_iff.1 h)

theorem continuous_sphere_comp {ρ : ℝ} (hρ : 0 ≤ ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ}) :
    Continuous fun w : unitSphere (n + 1) =>
      cliffordCoordinates T ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) :=
  hT.comp_continuous (by fun_prop) fun w => by
    have := euclideanNorm_sphere_point (c := (0 : EuclideanPoint (n + 1))) hρ w
    rw [sub_zero] at this
    exact this

theorem ne_zero_of_mem_euclideanClosedAnnulus {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ euclideanClosedAnnulus 0 ρ₁ ρ₂) : x ≠ 0 := by
  intro h0
  have := hx.1
  rw [h0, sub_zero, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
    simp [euclideanNorm, euclideanNormSq]] at this
  linarith

/-- **`σ₊(T)` is left monogenic in `ℝ^{n+1} ∖ {0}`** [BDS82, 32.14, p. 275; 32.15, p. 277],
`n + 1 ≥ 3`, for `T` continuous on the sphere `|u| = ρ`. -/
theorem smoothMonogenicOnNhd_fourierBorelPlus (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ}) :
    SmoothMonogenicOnNhd (fun y => (𝔈).symm (fourierBorelPlus ρ T y)) {0}ᶜ := by
  refine smoothMonogenicOnNhd_ballFluxMul_param (by omega) isOpen_compl_singleton
    (K := fun u y => laurentExpKernelFun (n + 1) ((𝔢).symm u) y) ?_
    (continuous_sphere_comp hρ.le hT) fun w => (laurentExpKernelFun_smoothMonogenic (by omega) _).1
  have h := continuousOn_laurentExpKernel (N := n + 1) (by omega)
  refine (h.comp (Continuous.continuousOn (by fun_prop :
      Continuous fun q : unitSphere (n + 1) × EuclideanPoint (n + 1) =>
        ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 q.1), (𝔢).symm q.2)))
    fun q (hq : q ∈ univ ×ˢ {y | y ≠ 0}) => ⟨mem_univ _,
      fun h0 => hq.2 ((𝔢).symm.map_eq_zero_iff.1 h0)⟩).congr
      fun q hq => ?_
  have hq2 : q.2 ≠ 0 := hq.2
  simp [cliffordCoordinates_apply, laurentExpKernelFun, hq2]

/-- **`σ₋(T)` is a left entire function** [BDS82, 32.14, pp. 275–276; 32.15, pp. 277–278],
`n + 1 ≥ 3`, for `T` continuous on the sphere `|u| = ρ`, `ρ > 0`. -/
theorem smoothMonogenic_fourierBorelMinus (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ}) :
    SmoothMonogenic (fun y => (𝔈).symm (fourierBorelMinus ρ T y)) := by
  rw [← smoothMonogenicOnNhd_univ]
  refine smoothMonogenicOnNhd_ballFluxMul_param (by omega) isOpen_univ
    (K := fun u y => laurentExpKernelFun (n + 1) ((𝔢).symm y) u) ?_
    (continuous_sphere_comp hρ.le hT) fun w => ?_
  · have h := continuousOn_laurentExpKernel (N := n + 1) (by omega)
    refine (h.comp (Continuous.continuousOn (by fun_prop :
        Continuous fun q : unitSphere (n + 1) × EuclideanPoint (n + 1) =>
          ((𝔢).symm q.2, (𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 q.1))))
      fun q _ => ⟨mem_univ _, by
        rw [zero_add]; exact euclideanSpaceEquiv_symm_smul_ne_zero hρ q.1⟩).congr
        fun q _ => ?_
    simp [cliffordCoordinates_apply, laurentExpKernelFun, smul_euclideanSpaceEquiv_ne_zero hρ q.1]
  · have hne : (0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w ≠ 0 := by
      rw [zero_add]; exact smul_euclideanSpaceEquiv_ne_zero hρ w
    have hne' : (𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) ≠ 0 := fun h0 =>
      hne ((𝔢).symm.map_eq_zero_iff.1 h0)
    show SmoothMonogenicOnNhd
      (fun y => laurentExpKernelFun (n + 1) ((𝔢).symm y) ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
        univ
    rw [laurentExpKernelFun_symm_eq_laurentSeries hne]
    have m := laurentSeries_inv_factorial_monogenic (by omega) hne'
    exact smoothMonogenicOnNhd_of_cliffordContDiffOn (by omega) isOpen_univ m.1 m.2

/-- **`σ₊(T)` does not depend on the sphere** [BDS82, 32.14–32.15, pp. 275–277], `n + 1 ≥ 3`:
`∫_{|u|=ρ₂} H(u, y) dσ_u T(u) = ∫_{|u|=ρ₁} H(u, y) dσ_u T(u)` for `T` left monogenic of class `C¹`
near the closed annulus `ρ₁ ≤ |u| ≤ ρ₂`, `y ≠ 0`, `H(·, y)` being right entire. -/
theorem fourierBorelPlus_eq_of_annulus (hn : 2 ≤ n) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : euclideanClosedAnnulus 0 ρ₁ ρ₂ ⊆ U) (hT : CliffordContDiffOn 1 T U)
    (hDT : EqOn (smoothDirac T) 0 U) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    fourierBorelPlus ρ₂ T y = fourierBorelPlus ρ₁ T y := by
  unfold fourierBorelPlus
  rw [laurentExpKernelFun_symm_eq_laurentSeries hy]
  have hy' : (𝔢).symm y ≠ 0 := fun h0 => hy ((𝔢).symm.map_eq_zero_iff.1 h0)
  have m := laurentSeries_inv_factorial_monogenic (by omega) hy'
  exact ballFluxMul_eq_ballFluxMul_of_annulus h1 h12 hU hsub
    ((ContDiffOn.of_le m.1 (by norm_num)).mono (subset_univ _)) hT
    (fun x _ => smoothRightDirac_laurentSeries_inv_factorial (by omega) hy' (mem_univ x)) hDT

/-- **`σ₋(T)` does not depend on the sphere** [BDS82, 32.14–32.15, pp. 275–278], `n + 1 ≥ 3`:
`∫_{|u|=ρ₂} H(y, u) dσ_u T(u) = ∫_{|u|=ρ₁} H(y, u) dσ_u T(u)` for `T` left monogenic of class `C¹`
near the closed annulus `0 < ρ₁ ≤ |u| ≤ ρ₂`, `H(y, ·)` being right monogenic off the origin. -/
theorem fourierBorelMinus_eq_of_annulus (hn : 2 ≤ n) {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : euclideanClosedAnnulus 0 ρ₁ ρ₂ ⊆ U) (hT : CliffordContDiffOn 1 T U)
    (hDT : EqOn (smoothDirac T) 0 U) (y : EuclideanPoint (n + 1)) :
    fourierBorelMinus ρ₂ T y = fourierBorelMinus ρ₁ T y := by
  unfold fourierBorelMinus
  have hR := (laurentExpKernelFun_smoothMonogenic (n := n + 1) (by omega) ((𝔢).symm y)).2
  have hs : CliffordSmoothOn (laurentExpKernelFun (n + 1) ((𝔢).symm y)) {0}ᶜ :=
    (cliffordSmoothOn_iff_forall_cliffordSmoothAt isOpen_compl_singleton).2 fun x hx =>
      (hR x hx).1
  exact ballFluxMul_eq_ballFluxMul_of_annulus h1 h12 (hU.inter isOpen_compl_singleton)
    (fun x hx => ⟨hsub hx, ne_zero_of_mem_euclideanClosedAnnulus h1 hx⟩)
    ((hs.cliffordContDiffOn 1).mono inter_subset_right) (hT.mono inter_subset_left)
    (fun x hx => (hR x hx.2).2) (fun x hx => hDT hx.1)

/-- **The inner sphere drops out of `σ₊`** [BDS82, 32.14, p. 275], `n + 1 ≥ 3`:
`∫_{|u|=r} H(u, y) dσ_u T(u) = 0` for `T` left monogenic of class `C¹` near the closed ball
`|u| ≤ r`, `y ≠ 0`, by Cauchy's theorem. -/
theorem fourierBorelPlus_eq_zero_of_ball (hn : 2 ≤ n) {r : ℝ} (hr : 0 < r)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : euclideanClosedBall 0 r ⊆ U) (hT : CliffordContDiffOn 1 T U)
    (hDT : EqOn (smoothDirac T) 0 U) {y : EuclideanPoint (n + 1)} (hy : y ≠ 0) :
    fourierBorelPlus r T y = 0 := by
  unfold fourierBorelPlus
  rw [laurentExpKernelFun_symm_eq_laurentSeries hy]
  have hy' : (𝔢).symm y ≠ 0 := fun h0 => hy ((𝔢).symm.map_eq_zero_iff.1 h0)
  have m := laurentSeries_inv_factorial_monogenic (by omega) hy'
  exact ballFluxMul_eq_zero hr hU hsub ((ContDiffOn.of_le m.1 (by norm_num)).mono (subset_univ _))
    hT (fun x _ => smoothRightDirac_laurentSeries_inv_factorial (by omega) hy' (mem_univ x)) hDT

/-! ## Decay and the outer sphere -/

theorem norm_euclideanSpaceEquiv_symm_sphere_point {ρ : ℝ} (hρ : 0 ≤ ρ) (w : unitSphere (n + 1)) :
    ‖(𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ = ρ := by
  rw [norm_euclideanSpaceEquiv_symm]
  have := euclideanNorm_sphere_point (c := (0 : EuclideanPoint (n + 1))) hρ w
  rwa [sub_zero] at this

/-- `‖∫_{|u|=ρ} g dσ f‖ ≤ ρⁿ B M_g M_f` for bounds `M_g`, `M_f` of `g`, `f` on the sphere. -/
theorem exists_norm_ballFluxMul_zero_le :
    ∃ B, 0 ≤ B ∧ ∀ {ρ : ℝ}, 0 ≤ ρ →
      ∀ {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {Mg Mf : ℝ},
        0 ≤ Mg → 0 ≤ Mf →
        (∀ w : unitSphere (n + 1),
          ‖cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ ≤ Mg) →
        (∀ w : unitSphere (n + 1),
          ‖cliffordCoordinates f ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ ≤ Mf) →
        ‖ballFluxMul 0 ρ g f‖ ≤ ρ ^ n * B * Mg * Mf := by
  have hv : Continuous fun w : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 w) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  obtain ⟨BV, hBV⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  refine ⟨‖𝕄‖ * ‖𝕄‖ * max BV 0 * (sphereMeasure (n + 1)).real univ, by positivity,
    fun {ρ} hρ {g f Mg Mf} hMg hMf hg hf => ?_⟩
  have hb : ∀ a b, ‖𝕄 a b‖ ≤ ‖𝕄‖ * ‖a‖ * ‖b‖ := fun a b => (𝕄).le_opNorm₂ a b
  refine (norm_ballFluxMul_le (M := ‖𝕄‖ * (‖𝕄‖ * Mg * max BV 0) * Mf) fun w => ?_).trans
    (le_of_eq ?_)
  · have h1 := hg w
    have h3 := hf w
    have h2 : ‖cliffordVectorCoord (n + 1) (𝔢 w)‖ ≤ max BV 0 :=
      (hBV w (mem_univ _)).trans (le_max_left _ _)
    calc ‖𝕄 (𝕄 (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
          (cliffordVectorCoord (n + 1) (𝔢 w)))
            (cliffordCoordinates f ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))‖
        ≤ ‖𝕄‖ * ‖𝕄 (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
          (cliffordVectorCoord (n + 1) (𝔢 w))‖ *
            ‖cliffordCoordinates f ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ := hb _ _
      _ ≤ ‖𝕄‖ * (‖𝕄‖ * Mg * max BV 0) * Mf := by
          have h4 := hb (cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
            (cliffordVectorCoord (n + 1) (𝔢 w))
          have h5 : ‖𝕄‖ * ‖cliffordCoordinates g ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)‖ *
              ‖cliffordVectorCoord (n + 1) (𝔢 w)‖ ≤ ‖𝕄‖ * Mg * max BV 0 := by gcongr
          gcongr
          exact h4.trans h5
  · rw [norm_pow, Real.norm_of_nonneg hρ]
    ring

/-- **`σ₊(T)(y) → 0` as `y → ∞`** [BDS82, 32.14, p. 275; 32.15, p. 277], `n + 1 ≥ 3`, for `T`
continuous on the sphere `|u| = ρ`: `|σ₊(T)(y)| = O(|y|^{−n})`, from
`|H(u, y)| ≤ C e^{2|u|} |y|^{−n}` for `|y| ≥ 1`. -/
theorem tendsto_fourierBorelPlus_cocompact (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : ContinuousOn (cliffordCoordinates T) {u | euclideanNorm u = ρ}) :
    Tendsto (fourierBorelPlus ρ T) (cocompact _) (𝓝 0) := by
  obtain ⟨B, hB0, hB⟩ := exists_norm_ballFluxMul_zero_le (n := n)
  obtain ⟨C, hC, hH⟩ := exists_norm_laurentExpKernel_le_of_one_le (N := n + 1) (by omega)
  obtain ⟨MT, hMT⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_sphere_comp hρ.le hT).continuousOn
  have hc : Tendsto (fun y : EuclideanPoint (n + 1) => ‖(𝔢).symm y‖) (cocompact _) atTop :=
    tendsto_norm_cocompact_atTop.comp (𝔢).symm.toHomeomorph.map_cocompact.le
  have hbound : ∀ y : EuclideanPoint (n + 1), 1 ≤ ‖(𝔢).symm y‖ → ‖fourierBorelPlus ρ T y‖ ≤
      ρ ^ n * B * (C * Real.exp (2 * ρ) * ‖(𝔢).symm y‖ ^ (1 - ((n + 1 : ℕ) : ℝ))) *
        max MT 0 := by
    intro y hy
    have hy0 : y ≠ 0 := by rintro rfl; simp at hy; linarith
    have hy1 : 0 < ‖(𝔢).symm y‖ := one_pos.trans_le hy
    refine hB hρ.le (by positivity) (le_max_right _ _) (fun w => ?_)
      (fun w => (hMT w (mem_univ _)).trans (le_max_left _ _))
    have h := hH ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w)) ((𝔢).symm y) hy
    rw [norm_euclideanSpaceEquiv_symm_sphere_point hρ.le] at h
    have he : cliffordCoordinates (fun u => laurentExpKernelFun (n + 1) ((𝔢).symm u) y)
        ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w) =
          laurentExpKernel (n + 1) ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + ρ • 𝔢 w))
            ((𝔢).symm y) := by
      simp only [cliffordCoordinates_apply, laurentExpKernelFun, hy0, ite_false,
        LinearEquiv.apply_symm_apply]
    rw [he]
    exact h
  have he : (1 - ((n + 1 : ℕ) : ℝ)) = -(n : ℝ) := by push_cast; ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1 := (tendsto_rpow_neg_atTop hn0).comp hc
  have hlim := ((h1.const_mul (C * Real.exp (2 * ρ))).const_mul (ρ ^ n * B)).mul_const (max MT 0)
  simp only [mul_zero, zero_mul] at hlim
  refine squeeze_zero_norm' ((hc.eventually_ge_atTop 1).mono fun y hy => ?_) hlim
  rw [← he]
  exact hbound y hy

/-- **The outer sphere drops out of `σ₋`** [BDS82, 32.14, pp. 275–276], `n + 1 ≥ 3`:
`∫_{|u|=r} H(y, u) dσ_u T(u) = 0` for `T` left monogenic of class `C¹` in `|u| > R`, `r > R ≥ 0`,
with `T → 0` at infinity: the integral does not depend on `r > R`
(`fourierBorelMinus_eq_of_annulus`), and it is `O(sup_{|u|=r} |T|)` as `r → ∞`, since
`|H(y, u)| ≤ C e^{2|y|} |u|^{−n}` on spheres of area `O(rⁿ)`. -/
theorem fourierBorelMinus_eq_zero_of_exterior (hn : 2 ≤ n) {R r : ℝ} (hR : 0 ≤ R) (hr : R < r)
    {T : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hT : CliffordContDiffOn 1 T {u | R < euclideanNorm u})
    (hDT : EqOn (smoothDirac T) 0 {u | R < euclideanNorm u})
    (hlim : Tendsto (cliffordCoordinates T) (cocompact _) (𝓝 0)) (y : EuclideanPoint (n + 1)) :
    fourierBorelMinus r T y = 0 := by
  have hr0 : 0 < r := hR.trans_lt hr
  have hU : IsOpen {u : EuclideanPoint (n + 1) | R < euclideanNorm u} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hconst : ∀ s, r < s → fourierBorelMinus s T y = fourierBorelMinus r T y := fun s hs =>
    fourierBorelMinus_eq_of_annulus hn hr0 hs hU (fun x hx => by
      show R < euclideanNorm x
      have := hx.1
      rw [sub_zero] at this
      linarith) hT hDT y
  obtain ⟨B, hB0, hB⟩ := exists_norm_ballFluxMul_zero_le (n := n)
  obtain ⟨C, hC, hH⟩ := exists_norm_laurentExpKernel_le_of_one_le (N := n + 1) (by omega)
  obtain ⟨K0, hK0def⟩ : ∃ K0, K0 = B * (C * Real.exp (2 * ‖(𝔢).symm y‖)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K0 := by rw [hK0def]; positivity
  have he : (1 - ((n + 1 : ℕ) : ℝ)) = -(n : ℝ) := by push_cast; ring
  have htend : Tendsto (fun s => fourierBorelMinus s T y) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨ε', hε'def⟩ : ∃ ε', ε' = ε / (K0 + 1) := ⟨_, rfl⟩
    have hε' : 0 < ε' := by rw [hε'def]; positivity
    obtain ⟨Kc, hKc, hKcsub⟩ := mem_cocompact.1 (hlim (ball_mem_nhds 0 hε'))
    obtain ⟨Rk, hRk⟩ := ((hKc.image (𝔢).symm.continuous).isBounded).subset_closedBall 0
    refine ⟨max (max r 1) (Rk + 1), fun s hs => ?_⟩
    have hs1 : 1 ≤ s := (le_max_right _ _).trans ((le_max_left _ _).trans hs)
    have hsR : Rk + 1 ≤ s := (le_max_right _ _).trans hs
    have hs0 : 0 < s := one_pos.trans_le hs1
    have hTb : ∀ w : unitSphere (n + 1),
        ‖cliffordCoordinates T ((0 : EuclideanPoint (n + 1)) + s • 𝔢 w)‖ ≤ ε' := fun w => by
      have hnot : (0 : EuclideanPoint (n + 1)) + s • 𝔢 w ∉ Kc := fun hmem => by
        have h1 := hRk ⟨_, hmem, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right,
          norm_euclideanSpaceEquiv_symm_sphere_point hs0.le] at h1
        linarith
      have h2 := hKcsub hnot
      rw [mem_preimage, Metric.mem_ball, dist_zero_right] at h2
      exact h2.le
    have hHb : ∀ w : unitSphere (n + 1),
        ‖cliffordCoordinates (laurentExpKernelFun (n + 1) ((𝔢).symm y))
          ((0 : EuclideanPoint (n + 1)) + s • 𝔢 w)‖ ≤
            C * Real.exp (2 * ‖(𝔢).symm y‖) * s ^ (1 - ((n + 1 : ℕ) : ℝ)) := fun w => by
      have hne : (0 : EuclideanPoint (n + 1)) + s • 𝔢 w ≠ 0 := by
        rw [zero_add]; exact smul_euclideanSpaceEquiv_ne_zero hs0 w
      have h := hH ((𝔢).symm y) ((𝔢).symm ((0 : EuclideanPoint (n + 1)) + s • 𝔢 w))
        (by rw [norm_euclideanSpaceEquiv_symm_sphere_point hs0.le]; exact hs1)
      rw [norm_euclideanSpaceEquiv_symm_sphere_point hs0.le] at h
      simp only [cliffordCoordinates_apply, laurentExpKernelFun, hne, ite_false,
        LinearEquiv.apply_symm_apply]
      exact h
    have hpow : s ^ n * s ^ (1 - ((n + 1 : ℕ) : ℝ)) = 1 := by
      rw [he, Real.rpow_neg hs0.le, Real.rpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hs0.ne')]
    have hb := hB hs0.le (by positivity) hε'.le hHb hTb
    rw [dist_zero_right]
    unfold fourierBorelMinus
    calc ‖ballFluxMul 0 s (laurentExpKernelFun (n + 1) ((𝔢).symm y)) T‖
        ≤ s ^ n * B * (C * Real.exp (2 * ‖(𝔢).symm y‖) * s ^ (1 - ((n + 1 : ℕ) : ℝ))) * ε' := hb
      _ = K0 * ε' * (s ^ n * s ^ (1 - ((n + 1 : ℕ) : ℝ))) := by rw [hK0def]; ring
      _ = K0 * ε' := by rw [hpow, mul_one]
      _ < ε := by
          rw [hε'def, mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith
  have hc : Tendsto (fun s => fourierBorelMinus s T y) atTop (𝓝 (fourierBorelMinus r T y)) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop r).mono fun s hs => (hconst s hs).symm)
  exact tendsto_nhds_unique hc htend

end CliffordAnalysis
