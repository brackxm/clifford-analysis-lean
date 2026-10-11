/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.CliffordLaplace

/-!
# The Cauchy transform of a density on `x₀ = 0`

[BDS82, 27.6–27.7, pp. 211–212]. For `φ` continuous with compact support on `ℝⁿ` the Cauchy
transform

`T̂(x) = ∫_{ℝⁿ} E(x − u) φ(u) du`,   `E(x) = x̄/|x|^{n+1}`   (`cliffordCauchyTransform`),

is monogenic on `ℝ^{n+1} ∖ supp φ` (`smoothCKMonogenicOnNhd_cliffordCauchyTransform`), tends to
`0` at infinity for `n ≥ 1` (`tendsto_cliffordCauchyTransform_cocompact`), and its jump across
`x₀ = 0` recovers `φ`:

`T̂(x₀, x) − T̂(−x₀, x) → c_n φ(x)`   as `x₀ → 0+`   (`tendsto_cliffordCauchyTransform_sub_neg`),

`c_n = ∫ 2 (1 + |z|²)^{−(n+1)/2} dz`, the source's `ω_{n+1}` (`Hardy/CauchyTransformJump.lean`),
since
`E(x₀, y) − E(−x₀, y) = 2 x₀ (x₀² + |y|²)^{−(n+1)/2}` (`ckCauchyKernel_sub_neg`) is the Poisson
kernel of the half space: after `u = x − x₀ z` the jump is
`∫ 2 (1 + |z|²)^{−(n+1)/2} φ(x − x₀ z) dz` (`cliffordCauchyTransform_sub_neg`), and dominated
convergence applies; weakly, `∫ ψ(x)(T̂(x₀, x) − T̂(−x₀, x)) dx → c_n ∫ ψ φ` for `ψ` integrable
(`tendsto_integral_mul_cliffordCauchyTransform_sub_neg`), the source's form of the jump. The
monogenicity is `smoothCKMonogenicOnNhd_integral_kernel_of_mem`: integrals of a kernel smooth and
monogenic on an open set containing `U × supp φ`.
Near the support, `‖T̂(x)‖ ≤ C d(x)^{−n}`, `d(x)` the distance to `{0} × supp φ`
(`exists_norm_cliffordCauchyTransform_le_infDist`), from `‖E(q)‖ ≤ C' ‖q‖^{−n}`; so the source's
estimate holds with `k = n`, off every set containing the support, with one constant
(`exists_infDist_rpow_mul_norm_cliffordCauchyTransform_le`).

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **Integrals of a monogenic kernel against a density are monogenic**, on an open `U` such that
`(x, t)` lies, for `x ∈ U` and `t` in the support, in an open `W` on which the kernel `G(t, x)` is
smooth in `(x, t)` and monogenic in `x`. -/
theorem smoothCKMonogenicOnNhd_integral_kernel_of_mem
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {G : EuclideanPoint n → ℝ × EuclideanPoint n →
      EuclideanCliffordAlgebra n} {W : Set ((ℝ × EuclideanPoint n) × EuclideanPoint n)}
    (hW : IsOpen W) {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U)
    (hUW : ∀ p ∈ U, ∀ t ∈ tsupport u, (p, t) ∈ W)
    (hG : ContDiffOn ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (G q.2 q.1)) W)
    (hmono : ∀ q ∈ W, SmoothCKMonogenicAt (G q.2) q.1) :
    SmoothCKMonogenicOnNhd
      (fun p => (𝔈).symm (∫ t, cliffordCoordMulCLM n (𝔈 (G t p)) (u t))) U := by
  set s : Set (EuclideanPoint n) := tsupport u
  have hs : MeasurableSet s := (isClosed_tsupport u).measurableSet
  have : CompactSpace s := isCompact_iff_compactSpace.1 huc.isCompact
  set μ : Measure s := Measure.comap ((↑) : s → EuclideanPoint n) volume
  have : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [(MeasurableEmbedding.subtype_coe hs).comap_apply, Set.image_univ, Subtype.range_coe]
    exact huc.isCompact.measure_lt_top
  have h0 : ∀ t ∉ s, u t = 0 := fun t ht => image_eq_zero_of_notMem_tsupport ht
  set K : (ℝ × EuclideanPoint n) × (EuclideanPoint n × EuclideanCliffordCoordinates n) →
      EuclideanCliffordCoordinates n :=
    fun q => cliffordCoordMulCLM n (𝔈 (G q.2.1 q.1)) q.2.2 with hKdef
  have hp : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) ×
      (EuclideanPoint n × EuclideanCliffordCoordinates n) => (q.1, q.2.1) := by fun_prop
  set W' : Set ((ℝ × EuclideanPoint n) × (EuclideanPoint n × EuclideanCliffordCoordinates n)) :=
    (fun q => (q.1, q.2.1)) ⁻¹' W
  have hW' : IsOpen W' := hW.preimage hp.continuous
  have hK : ContDiffOn ℝ ∞ K W' := by
    have h1 : ContDiffOn ℝ ∞ (fun q : (ℝ × EuclideanPoint n) ×
        (EuclideanPoint n × EuclideanCliffordCoordinates n) => 𝔈 (G q.2.1 q.1)) W' := by
      have h := hG.comp hp.contDiffOn (fun q hq => hq)
      exact h
    exact ((cliffordCoordMulCLM n).contDiff.comp_contDiffOn h1).clm_apply
      contDiff_snd.snd.contDiffOn
  have hj : Continuous fun a : s => ((a : EuclideanPoint n), u a) :=
    continuous_subtype_val.prodMk (hu.comp continuous_subtype_val)
  have hmain := smoothCKMonogenicOnNhd_integral_param (μ := μ) hW' hK hj
    (c := fun _ => (1 : ℝ)) continuous_const hU (fun p hp a => hUW p hp a a.2)
    (fun a p hp => by
      have hm := (hmono (p, a) (hUW p hp a a.2)).mul_const ((𝔈).symm (u a))
      have hfun : (fun q => (𝔈).symm (K (q, (a : EuclideanPoint n), u a))) =
          fun q => G (a : EuclideanPoint n) q * (𝔈).symm (u a) := by
        funext q
        rw [hKdef]
        simp only [cliffordCoordMulCLM_apply, LinearEquiv.symm_apply_apply]
      rw [hfun]
      exact hm.2)
  have hfeq : (fun p => (𝔈).symm (∫ t, cliffordCoordMulCLM n (𝔈 (G t p)) (u t))) =
      fun p => (𝔈).symm (∫ a : s, (1 : ℝ) • K (p, (a : EuclideanPoint n), u a) ∂μ) := by
    funext p
    simp only [one_smul, hKdef]
    congr 1
    rw [integral_subtype_comap hs (f := fun t => cliffordCoordMulCLM n (𝔈 (G t p)) (u t)),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [h0 t ht, map_zero]]
  rw [hfeq]
  exact hmain

/-- **The Cauchy transform** `T̂(x) = ∫_{ℝⁿ} E(x − u) φ(u) du` of a density on `x₀ = 0`
[BDS82, 27.6, p. 211], `E(x) = x̄/|x|^{n+1}` without the factor `1/ω_{n+1}`. -/
def cliffordCauchyTransform (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∫ t, cliffordCoordMulCLM n (𝔈 (ckCauchyKernel n (p - (0, t)))) (u t))

/-- **The Cauchy transform is monogenic off the support** [BDS82, 27.7, p. 212]: for `φ` continuous
with compact support, `T̂` is monogenic on `ℝ^{n+1} ∖ supp φ`. -/
theorem smoothCKMonogenicOnNhd_cliffordCauchyTransform
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) :
    SmoothCKMonogenicOnNhd (cliffordCauchyTransform u)
      ((fun t => ((0 : ℝ), t)) '' tsupport u)ᶜ := by
  have hE : SmoothCKMonogenicOnNhd (ckCauchyKernel n) {p | p ≠ 0} :=
    smoothCKMonogenicOnNhd_ckCauchyKernel.mono fun p hp => mem_ckKernelDomain hp
  have hd : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      q.1 - ((0 : ℝ), q.2) := by
    fun_prop
  set W : Set ((ℝ × EuclideanPoint n) × EuclideanPoint n) := {q | q.1 - ((0 : ℝ), q.2) ≠ 0}
  have hW : IsOpen W := isOpen_ne_fun hd.continuous continuous_const
  refine smoothCKMonogenicOnNhd_integral_kernel_of_mem hu huc
    (G := fun t p => ckCauchyKernel n (p - (0, t)))
    hW (huc.isCompact.image (by fun_prop)).isClosed.isOpen_compl ?_ ?_ ?_
  · intro p hp t ht h0
    exact hp ⟨t, ht, (sub_eq_zero.1 h0).symm⟩
  · intro q hq
    apply ContDiffAt.contDiffWithinAt
    have h := (hE _ hq).1.comp q hd.contDiffAt
    exact h
  · intro q hq
    exact (hE _ hq).comp_sub

/-- `E(x₀, y) − E(−x₀, y) = 2 x₀ (x₀² + |y|²)^{−(n+1)/2}`. -/
theorem ckCauchyKernel_sub_neg (x₀ : ℝ) (y : EuclideanPoint n) :
    ckCauchyKernel n (x₀, y) - ckCauchyKernel n (-x₀, y) =
      (2 * x₀ * (x₀ ^ 2 + euclideanSqNorm y) ^ (-((n : ℝ) + 1) / 2)) •
        (1 : EuclideanCliffordAlgebra n) := by
  rw [ckCauchyKernel_eq_smul_conj, ckCauchyKernel_eq_smul_conj]
  simp only [ckSqNorm, ckParavectorConj, neg_sq, Algebra.algebraMap_eq_smul_one]
  rw [← smul_sub]
  rw [show (x₀ • (1 : EuclideanCliffordAlgebra n) -
      CliffordAlgebra.ι (euclideanQuadraticForm n) y) -
      ((-x₀) • (1 : EuclideanCliffordAlgebra n) - CliffordAlgebra.ι (euclideanQuadraticForm n) y) =
      (2 * x₀) • (1 : EuclideanCliffordAlgebra n) by module, smul_smul]
  ring_nf

/-- `(1 + |z|²)^{−(n+1)/2}` is integrable on `ℝⁿ`. -/
theorem integrable_one_add_euclideanSqNorm_rpow :
    Integrable fun z : EuclideanPoint n => (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2) := by
  set a : ℝ := ((n : ℝ) + 1) / 2
  have ha : 0 ≤ a := by positivity
  have hint : Integrable fun z : EuclideanPoint n => (2 : ℝ) ^ a * (1 + ‖z‖) ^ (-((n : ℝ) + 1)) :=
    (integrable_one_add_norm (by simp)).const_mul _
  refine hint.mono' (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall fun z => ?_)
  · have hc : Continuous fun z : EuclideanPoint n => 1 + euclideanSqNorm z := by
      unfold euclideanSqNorm euclideanNormSq; fun_prop
    exact hc.rpow_const fun z => Or.inl (by linarith [euclideanSqNorm_nonneg z])
  · have hs := sq_norm_le_euclideanNormSq z
    have h1 : 0 < 1 + euclideanSqNorm z := by
      have := euclideanSqNorm_nonneg z
      linarith
    have h2 : (1 + ‖z‖) ^ 2 / 2 ≤ 1 + euclideanSqNorm z := by
      have := sq_nonneg (‖z‖ - 1)
      show (1 + ‖z‖) ^ 2 / 2 ≤ 1 + euclideanNormSq z
      nlinarith
    have h3 : 0 < (1 + ‖z‖) ^ 2 / 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h1.le _),
      show -((n : ℝ) + 1) / 2 = -a by ring]
    calc (1 + euclideanSqNorm z) ^ (-a) ≤ ((1 + ‖z‖) ^ 2 / 2) ^ (-a) :=
          Real.rpow_le_rpow_of_nonpos h3 h2 (by linarith)
      _ = (2 : ℝ) ^ a * (1 + ‖z‖) ^ (-((n : ℝ) + 1)) := by
          rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
            ← Real.rpow_mul (by positivity), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            div_inv_eq_mul, mul_comm]
          congr 2
          simp only [a]
          push_cast
          ring

/-- The kernel's values are continuous off the origin. -/
theorem continuousOn_ckCauchyKernel :
    ContinuousOn (fun p : ℝ × EuclideanPoint n => 𝔈 (ckCauchyKernel n p)) {p | p ≠ 0} := by
  have hE : SmoothCKMonogenicOnNhd (ckCauchyKernel n) {p | p ≠ 0} :=
    smoothCKMonogenicOnNhd_ckCauchyKernel.mono fun p hp => mem_ckKernelDomain hp
  exact fun p hp => (hE p hp).1.continuousAt.continuousWithinAt

/-- `x₀ⁿ · 2 x₀ (x₀² + x₀² w)^{−(n+1)/2} = 2 (1 + w)^{−(n+1)/2}` for `x₀ > 0`, `w ≥ 0`. -/
theorem pow_mul_scaled_poisson {x₀ : ℝ} (hx₀ : 0 < x₀) {w : ℝ} (hw : 0 ≤ w) :
    x₀ ^ n * (2 * x₀ * (x₀ ^ 2 + x₀ ^ 2 * w) ^ (-((n : ℝ) + 1) / 2)) =
      2 * (1 + w) ^ (-((n : ℝ) + 1) / 2) := by
  rw [show x₀ ^ 2 + x₀ ^ 2 * w = x₀ ^ 2 * (1 + w) by ring,
    Real.mul_rpow (by positivity) (by linarith), ← Real.rpow_natCast x₀ 2,
    ← Real.rpow_mul hx₀.le]
  have h : x₀ ^ n * x₀ * x₀ ^ ((2 : ℕ) * (-((n : ℝ) + 1) / 2)) = 1 := by
    rw [← Real.rpow_natCast x₀ n, ← Real.rpow_add_one hx₀.ne', ← Real.rpow_add hx₀]
    rw [show (n : ℝ) + 1 + (2 : ℕ) * (-((n : ℝ) + 1) / 2) = 0 by push_cast; ring, Real.rpow_zero]
  calc x₀ ^ n * (2 * x₀ * (x₀ ^ ((2 : ℕ) * (-((n : ℝ) + 1) / 2)) *
        (1 + w) ^ (-((n : ℝ) + 1) / 2)))
      = 2 * (x₀ ^ n * x₀ * x₀ ^ ((2 : ℕ) * (-((n : ℝ) + 1) / 2))) *
          (1 + w) ^ (-((n : ℝ) + 1) / 2) := by ring
    _ = _ := by rw [h, mul_one]

/-- **The jump of the Cauchy transform as a scaled integral**: for `x₀ > 0`,
`T̂(x₀, x) − T̂(−x₀, x) = ∫ 2 (1 + |z|²)^{−(n+1)/2} φ(x − x₀ z) dz`. -/
theorem cliffordCauchyTransform_sub_neg {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huc : HasCompactSupport u) {x₀ : ℝ} (hx₀ : 0 < x₀)
    (x : EuclideanPoint n) :
    𝔈 (cliffordCauchyTransform u (x₀, x)) - 𝔈 (cliffordCauchyTransform u (-x₀, x)) =
      ∫ z, (2 * (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2)) • u (x - x₀ • z) := by
  have hint : ∀ c : ℝ, c ≠ 0 → Integrable fun t =>
      cliffordCoordMulCLM n (𝔈 (ckCauchyKernel n ((c, x) - (0, t)))) (u t) := fun c hc => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have hk : Continuous fun t : EuclideanPoint n => 𝔈 (ckCauchyKernel n ((c, x) - (0, t))) := by
        refine continuousOn_ckCauchyKernel.comp_continuous (by fun_prop) fun t h => hc ?_
        have := congrArg Prod.fst h
        simpa using this
      exact ((cliffordCoordMulCLM n).continuous.comp hk).clm_apply hu
    · exact huc.mono fun t ht h => ht (by simp only [h, map_zero])
  simp only [cliffordCauchyTransform, LinearEquiv.apply_symm_apply]
  rw [← integral_sub (hint x₀ hx₀.ne') (hint (-x₀) (by linarith))]
  have hpt : ∀ t, cliffordCoordMulCLM n (𝔈 (ckCauchyKernel n ((x₀, x) - (0, t)))) (u t) -
      cliffordCoordMulCLM n (𝔈 (ckCauchyKernel n ((-x₀, x) - (0, t)))) (u t) =
      (2 * x₀ * (x₀ ^ 2 + euclideanSqNorm (x - t)) ^ (-((n : ℝ) + 1) / 2)) • u t := fun t => by
    rw [← sub_apply, ← map_sub, ← map_sub, Prod.mk_sub_mk, Prod.mk_sub_mk, sub_zero, sub_zero,
      ckCauchyKernel_sub_neg, map_smul, map_smul, smul_apply, cliffordCoordMulCLM_apply,
      LinearEquiv.symm_apply_apply, one_mul, LinearEquiv.apply_symm_apply]
  simp only [hpt]
  rw [← integral_sub_left_eq_self _ volume x]
  simp only [sub_sub_cancel]
  have hsc := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanPoint n)))
    (fun s => (2 * x₀ * (x₀ ^ 2 + euclideanSqNorm s) ^ (-((n : ℝ) + 1) / 2)) • u (x - s)) x₀
  rw [Module.finrank_fin_fun] at hsc
  rw [abs_inv, abs_of_pos (pow_pos hx₀ n)] at hsc
  have key : ∫ s, (2 * x₀ * (x₀ ^ 2 + euclideanSqNorm s) ^ (-((n : ℝ) + 1) / 2)) • u (x - s) =
      x₀ ^ n • ∫ z, (2 * x₀ * (x₀ ^ 2 + euclideanSqNorm (x₀ • z)) ^ (-((n : ℝ) + 1) / 2)) •
        u (x - x₀ • z) := by
    rw [hsc, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hx₀.ne'), one_smul]
  rw [key, ← integral_smul]
  congr 1
  funext z
  rw [smul_smul]
  congr 1
  have hsq : euclideanSqNorm (x₀ • z) = x₀ ^ 2 * euclideanSqNorm z := by
    simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsq]
  exact pow_mul_scaled_poisson hx₀ (euclideanSqNorm_nonneg z)

/-- **The Plemelj–Sokhotski jump of the Cauchy transform** [BDS82, 27.7, p. 212]: for `φ` continuous
with compact support, `T̂(x₀, x) − T̂(−x₀, x) → c_n φ(x)` as `x₀ → 0+`,
`c_n = ∫_{ℝⁿ} 2 (1 + |z|²)^{−(n+1)/2} dz` (`= ω_{n+1}`, `Hardy/CauchyTransformJump.lean`). -/
theorem tendsto_cliffordCauchyTransform_sub_neg
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) (x : EuclideanPoint n) :
    Tendsto (fun x₀ : ℝ => 𝔈 (cliffordCauchyTransform u (x₀, x)) -
        𝔈 (cliffordCauchyTransform u (-x₀, x))) (𝓝[>] 0)
      (𝓝 ((∫ z : EuclideanPoint n, 2 * (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2)) • u x)) := by
  obtain ⟨C, hC⟩ := hu.norm.bddAbove_range_of_hasCompactSupport huc.norm
  have hC' : ∀ y, ‖u y‖ ≤ C := fun y => hC ⟨y, rfl⟩
  set w : EuclideanPoint n → ℝ := fun z => 2 * (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2)
  have hw0 : ∀ z, 0 ≤ w z := fun z => by
    have := euclideanSqNorm_nonneg z
    positivity
  have hwi : Integrable w := integrable_one_add_euclideanSqNorm_rpow.const_mul 2
  have hwc : Continuous w := by
    have hc : Continuous fun z : EuclideanPoint n => 1 + euclideanSqNorm z := by
      unfold euclideanSqNorm euclideanNormSq; fun_prop
    exact continuous_const.mul
      (hc.rpow_const fun z => Or.inl (by linarith [euclideanSqNorm_nonneg z]))
  have hlim : Tendsto (fun x₀ : ℝ => ∫ z, w z • u (x - x₀ • z)) (𝓝[>] 0)
      (𝓝 (∫ z, w z • u x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => w z * C) ?_ ?_
      (hwi.mul_const C) ?_
    · exact Eventually.of_forall fun x₀ =>
        (hwc.smul (hu.comp (by fun_prop))).aestronglyMeasurable
    · exact Eventually.of_forall fun x₀ => Eventually.of_forall fun z => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 z)]
        exact mul_le_mul_of_nonneg_left (hC' _) (hw0 z)
    · refine Eventually.of_forall fun z => ?_
      have h : Tendsto (fun x₀ : ℝ => x - x₀ • z) (𝓝[>] 0) (𝓝 x) := by
        have hc : Continuous fun x₀ : ℝ => x - x₀ • z := by fun_prop
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rwa [zero_smul, sub_zero] at this
      exact (hu.tendsto x |>.comp h).const_smul (w z)
  rw [integral_smul_const] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x₀ hx₀
  exact (cliffordCauchyTransform_sub_neg hu huc hx₀ x).symm

/-- The sup norm on `ℝ × ℝⁿ` is at most the Euclidean one. -/
theorem norm_sq_le_ckSqNorm (q : ℝ × EuclideanPoint n) : ‖q‖ ^ 2 ≤ ckSqNorm q := by
  have h1 : |q.1| ^ 2 = q.1 ^ 2 := sq_abs _
  have h2 := sq_norm_le_euclideanNormSq q.2
  have h3 := euclideanSqNorm_nonneg q.2
  rw [Prod.norm_def, Real.norm_eq_abs, ckSqNorm]
  rcases le_total |q.1| ‖q.2‖ with h | h
  · rw [max_eq_right h]; show ‖q.2‖ ^ 2 ≤ q.1 ^ 2 + euclideanNormSq q.2; nlinarith [sq_nonneg q.1]
  · rw [max_eq_left h]; nlinarith

/-- `‖E(q)‖ ≤ C ‖q‖^{−n}` off the origin. -/
theorem exists_norm_ckCauchyKernel_le :
    ∃ C, 0 ≤ C ∧ ∀ q : ℝ × EuclideanPoint n, q ≠ 0 →
      ‖𝔈 (ckCauchyKernel n q)‖ ≤ C * ‖q‖ ^ (-(n : ℝ)) := by
  set L : (ℝ × EuclideanPoint n) →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap
      ((𝔈).toLinearMap ∘ₗ (((Algebra.linearMap ℝ (EuclideanCliffordAlgebra n)).comp
        (LinearMap.fst ℝ ℝ (EuclideanPoint n))) -
        ((CliffordAlgebra.ι (euclideanQuadraticForm n)).comp
          (LinearMap.snd ℝ ℝ (EuclideanPoint n)))))
  refine ⟨‖L‖, norm_nonneg _, fun q hq => ?_⟩
  have hL : 𝔈 (ckParavectorConj q) = L q := by
    simp [L, ckParavectorConj]
  have hpos : 0 < ckSqNorm q := ckSqNorm_pos hq
  have hqpos : 0 < ‖q‖ := norm_pos_iff.2 hq
  rw [ckCauchyKernel_eq_smul_conj, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hpos _), hL]
  have h1 : ‖L q‖ ≤ ‖L‖ * ‖q‖ := L.le_opNorm q
  have h2 : ckSqNorm q ^ (-((n : ℝ) + 1) / 2) ≤ (‖q‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (norm_sq_le_ckSqNorm q) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have h3 : (‖q‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) * ‖q‖ = ‖q‖ ^ (-(n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le, ← Real.rpow_add_one hqpos.ne']
    congr 1
    push_cast
    ring
  calc ckSqNorm q ^ (-((n : ℝ) + 1) / 2) * ‖L q‖
      ≤ (‖q‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) * (‖L‖ * ‖q‖) :=
        mul_le_mul h2 h1 (norm_nonneg _) (by positivity)
    _ = ‖L‖ * ((‖q‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) * ‖q‖) := by ring
    _ = ‖L‖ * ‖q‖ ^ (-(n : ℝ)) := by rw [h3]

/-- **The Cauchy transform vanishes at infinity** [BDS82, 27.7, p. 212], `n ≥ 1`: `T̂(x) → 0` as
`x → ∞`. -/
theorem tendsto_cliffordCauchyTransform_cocompact (hn : 1 ≤ n)
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) :
    Tendsto (fun p => 𝔈 (cliffordCauchyTransform u p)) (cocompact (ℝ × EuclideanPoint n))
      (𝓝 0) := by
  obtain ⟨R₀, hR₀⟩ := huc.isCompact.isBounded.subset_closedBall (0 : EuclideanPoint n)
  set R := max R₀ 0
  have hR : tsupport u ⊆ Metric.closedBall 0 R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  obtain ⟨C, hC0, hC⟩ := exists_norm_ckCauchyKernel_le (n := n)
  set M := ‖cliffordCoordMulCLM n‖
  set I := ∫ t, ‖u t‖
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbound : ∀ p : ℝ × EuclideanPoint n, R < ‖p‖ →
      ‖𝔈 (cliffordCauchyTransform u p)‖ ≤ M * C * (‖p‖ - R) ^ (-(n : ℝ)) * I := fun p hp => by
    rw [cliffordCauchyTransform, LinearEquiv.apply_symm_apply]
    have hint : Integrable fun t => ‖u t‖ := hu.norm.integrable_of_hasCompactSupport huc.norm
    refine (norm_integral_le_of_norm_le (hint.const_mul (M * C * (‖p‖ - R) ^ (-(n : ℝ))))
      (Eventually.of_forall fun t => ?_)).trans (by rw [integral_const_mul])
    by_cases h0 : u t = 0
    · rw [h0, map_zero, norm_zero]; positivity
    have ht : t ∈ tsupport u := subset_tsupport u h0
    have htR : ‖t‖ ≤ R := by simpa using hR ht
    have hd : ‖p‖ - R ≤ ‖p - (0, t)‖ := by
      have h1 := norm_sub_norm_le p ((0 : ℝ), t)
      have h2 : ‖((0 : ℝ), t)‖ = ‖t‖ := by simp [Prod.norm_def]
      linarith
    have hpos : 0 < ‖p‖ - R := by linarith
    have hne : p - (0, t) ≠ 0 := fun h => by
      rw [h, norm_zero] at hd; linarith
    have hk := hC _ hne
    have hk' : ‖p - (0, t)‖ ^ (-(n : ℝ)) ≤ (‖p‖ - R) ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hpos hd (by linarith)
    calc ‖cliffordCoordMulCLM n (𝔈 (ckCauchyKernel n (p - (0, t)))) (u t)‖
        ≤ M * ‖𝔈 (ckCauchyKernel n (p - (0, t)))‖ * ‖u t‖ :=
          ((cliffordCoordMulCLM n) _).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right ((cliffordCoordMulCLM n).le_opNorm _) (norm_nonneg _))
      _ ≤ M * (C * (‖p‖ - R) ^ (-(n : ℝ))) * ‖u t‖ := by
          gcongr
          exact hk.trans (mul_le_mul_of_nonneg_left hk' hC0)
      _ = M * C * (‖p‖ - R) ^ (-(n : ℝ)) * ‖u t‖ := by ring
  have hlim : Tendsto (fun p : ℝ × EuclideanPoint n => M * C * (‖p‖ - R) ^ (-(n : ℝ)) * I)
      (cocompact (ℝ × EuclideanPoint n)) (𝓝 0) := by
    have h1 : Tendsto (fun p : ℝ × EuclideanPoint n => ‖p‖ - R)
        (cocompact (ℝ × EuclideanPoint n)) atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop
    have h2 := (tendsto_rpow_neg_atTop hn').comp h1
    have h3 := (h2.const_mul (M * C)).mul_const I
    simpa using h3
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop R] with p hp
  exact hbound p hp

/-- **The jump of the Cauchy transform, weakly** [BDS82, 27.7, p. 212]: for `φ` continuous with
compact support and `ψ` integrable, `∫ ψ(x) (T̂(x₀, x) − T̂(−x₀, x)) dx → c_n ∫ ψ φ` as `x₀ → 0+`,
the source's `⟨T, ψ⟩ = lim ∫ ψ(x)(T̂(x + x₀) − T̂(x − x₀)) dx` for `T = φ`. -/
theorem tendsto_integral_mul_cliffordCauchyTransform_sub_neg
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {ψ : EuclideanPoint n → ℝ} (hψ : Integrable ψ) :
    Tendsto (fun x₀ : ℝ => ∫ x, ψ x • (𝔈 (cliffordCauchyTransform u (x₀, x)) -
        𝔈 (cliffordCauchyTransform u (-x₀, x)))) (𝓝[>] 0)
      (𝓝 ((∫ z : EuclideanPoint n, 2 * (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2)) •
        ∫ x, ψ x • u x)) := by
  obtain ⟨C, hC⟩ := hu.norm.bddAbove_range_of_hasCompactSupport huc.norm
  have hC' : ∀ y, ‖u y‖ ≤ C := fun y => hC ⟨y, rfl⟩
  set w : EuclideanPoint n → ℝ := fun z => 2 * (1 + euclideanSqNorm z) ^ (-((n : ℝ) + 1) / 2)
  have hw0 : ∀ z, 0 ≤ w z := fun z => by
    have := euclideanSqNorm_nonneg z
    positivity
  have hwi : Integrable w := integrable_one_add_euclideanSqNorm_rpow.const_mul 2
  set c := ∫ z, w z
  have hbound : ∀ x₀ : ℝ, 0 < x₀ → ∀ x, ‖𝔈 (cliffordCauchyTransform u (x₀, x)) -
      𝔈 (cliffordCauchyTransform u (-x₀, x))‖ ≤ c * C := fun x₀ hx₀ x => by
    rw [cliffordCauchyTransform_sub_neg hu huc hx₀ x]
    refine (norm_integral_le_of_norm_le (hwi.mul_const C) (Eventually.of_forall fun z => ?_)).trans
      (by rw [integral_mul_const])
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw0 z)]
    exact mul_le_mul_of_nonneg_left (hC' _) (hw0 z)
  have hmeas : ∀ x₀ : ℝ, 0 < x₀ → AEStronglyMeasurable (fun x => ψ x •
      (𝔈 (cliffordCauchyTransform u (x₀, x)) - 𝔈 (cliffordCauchyTransform u (-x₀, x)))) := by
    intro x₀ hx₀
    refine hψ.aestronglyMeasurable.smul ?_
    have hU : ∀ s : ℝ, s ≠ 0 → Continuous fun x => 𝔈 (cliffordCauchyTransform u (s, x)) :=
      fun s hs => by
        have hm := smoothCKMonogenicOnNhd_cliffordCauchyTransform hu huc
        refine continuous_iff_continuousAt.2 fun x => ?_
        have hx : (s, x) ∈ ((fun t => ((0 : ℝ), t)) '' tsupport u)ᶜ := by
          rintro ⟨t, -, h⟩
          exact hs (congrArg Prod.fst h).symm
        have hsx : Continuous fun x : EuclideanPoint n => (s, x) := by fun_prop
        exact (hm _ hx).1.continuousAt.comp hsx.continuousAt
    exact ((hU x₀ hx₀.ne').sub (hU (-x₀) (by linarith))).aestronglyMeasurable
  have hlim := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (fun x => ‖ψ x‖ * (c * C))
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun x₀ hx₀ => hmeas x₀ hx₀)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun x₀ hx₀ => Eventually.of_forall fun x => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hbound x₀ hx₀ x) (norm_nonneg _))
    (hψ.norm.mul_const _)
    (Eventually.of_forall fun x => (tendsto_cliffordCauchyTransform_sub_neg hu huc x).const_smul
      (ψ x))
  convert hlim using 2
  rw [← integral_smul]
  congr 1
  funext x
  rw [smul_comm]

/-- **The growth of the Cauchy transform near the support** [BDS82, 27.7, p. 212]: for `φ`
continuous with compact support there is `C` with `‖T̂(x)‖ ≤ C d(x)^{−n}` off `supp φ`, `d(x)` the
distance from `x` to `{0} × supp φ`. -/
theorem exists_norm_cliffordCauchyTransform_le_infDist
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) :
    ∃ C, 0 ≤ C ∧ ∀ p : ℝ × EuclideanPoint n, p ∉ (fun t => ((0 : ℝ), t)) '' tsupport u →
      ‖𝔈 (cliffordCauchyTransform u p)‖ ≤
        C * Metric.infDist p ((fun t => ((0 : ℝ), t)) '' tsupport u) ^ (-(n : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_ckCauchyKernel_le (n := n)
  set M := ‖cliffordCoordMulCLM n‖
  set I := ∫ t, ‖u t‖
  set S := (fun t => ((0 : ℝ), t)) '' tsupport u
  have hSc : IsClosed S := (huc.isCompact.image (by fun_prop)).isClosed
  refine ⟨M * C * I, by positivity, fun p hp => ?_⟩
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hu0 : u = 0 := funext fun t => by
      by_contra h
      have : ((0 : ℝ), t) ∈ S := ⟨t, subset_tsupport u h, rfl⟩
      rw [hS] at this; exact this
    rw [cliffordCauchyTransform, LinearEquiv.apply_symm_apply, hu0]
    simp only [Pi.zero_apply, map_zero, integral_zero, norm_zero]
    have := Metric.infDist_nonneg (x := p) (s := S)
    positivity
  have hdpos : 0 < Metric.infDist p S := (hSc.notMem_iff_infDist_pos hS).1 hp
  rw [cliffordCauchyTransform, LinearEquiv.apply_symm_apply]
  have hint : Integrable fun t => ‖u t‖ := hu.norm.integrable_of_hasCompactSupport huc.norm
  refine (norm_integral_le_of_norm_le (hint.const_mul (M * C * Metric.infDist p S ^ (-(n : ℝ))))
    (Eventually.of_forall fun t => ?_)).trans (le_of_eq (by rw [integral_const_mul]; ring))
  by_cases h0 : u t = 0
  · rw [h0, map_zero, norm_zero]; positivity
  have hd : Metric.infDist p S ≤ ‖p - (0, t)‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem ⟨t, subset_tsupport u h0, rfl⟩
  have hne : p - (0, t) ≠ 0 := fun h => by
    rw [h, norm_zero] at hd; linarith
  have hk' : ‖p - (0, t)‖ ^ (-(n : ℝ)) ≤ Metric.infDist p S ^ (-(n : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hdpos hd (by simp)
  calc ‖cliffordCoordMulCLM n (𝔈 (ckCauchyKernel n (p - (0, t)))) (u t)‖
      ≤ M * ‖𝔈 (ckCauchyKernel n (p - (0, t)))‖ * ‖u t‖ :=
        ((cliffordCoordMulCLM n) _).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right ((cliffordCoordMulCLM n).le_opNorm _) (norm_nonneg _))
    _ ≤ M * (C * Metric.infDist p S ^ (-(n : ℝ))) * ‖u t‖ := by
        gcongr
        exact (hC _ hne).trans (mul_le_mul_of_nonneg_left hk' hC0)
    _ = M * C * Metric.infDist p S ^ (-(n : ℝ)) * ‖u t‖ := by ring

/-- **The growth of the Cauchy transform, in the source's form** [BDS82, 27.7, p. 212]: with
`k = n`, `d(x, S′)^k ‖T̂(x)‖ ≤ C` off every `S′ ⊇ {0} × supp φ`, such as the source's
`supp T + B̄_m(ε)`, with one `C` for all of them. -/
theorem exists_infDist_rpow_mul_norm_cliffordCauchyTransform_le
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) :
    ∃ C, 0 ≤ C ∧ ∀ S' : Set (ℝ × EuclideanPoint n),
      (fun t => ((0 : ℝ), t)) '' tsupport u ⊆ S' → ∀ p ∉ S',
        Metric.infDist p S' ^ (n : ℝ) * ‖𝔈 (cliffordCauchyTransform u p)‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_cliffordCauchyTransform_le_infDist hu huc
  set S := (fun t => ((0 : ℝ), t)) '' tsupport u
  have hSc : IsClosed S := (huc.isCompact.image (by fun_prop)).isClosed
  refine ⟨C, hC0, fun S' hSS' p hp => ?_⟩
  have hpS : p ∉ S := fun h => hp (hSS' h)
  have hb := hC p hpS
  have hd' := Metric.infDist_nonneg (x := p) (s := S')
  rcases S.eq_empty_or_nonempty with hS | hS
  · have hu0 : u = 0 := funext fun t => by
      by_contra h
      have : ((0 : ℝ), t) ∈ S := ⟨t, subset_tsupport u h, rfl⟩
      rw [hS] at this; exact this
    rw [cliffordCauchyTransform, LinearEquiv.apply_symm_apply, hu0]
    simpa using hC0
  have hdpos : 0 < Metric.infDist p S := (hSc.notMem_iff_infDist_pos hS).1 hpS
  have hle : Metric.infDist p S' ≤ Metric.infDist p S := Metric.infDist_le_infDist_of_subset hSS' hS
  calc Metric.infDist p S' ^ (n : ℝ) * ‖𝔈 (cliffordCauchyTransform u p)‖
      ≤ Metric.infDist p S ^ (n : ℝ) * (C * Metric.infDist p S ^ (-(n : ℝ))) :=
        mul_le_mul (Real.rpow_le_rpow hd' hle (Nat.cast_nonneg n)) hb (norm_nonneg _)
          (by positivity)
    _ = C := by
        rw [Real.rpow_neg hdpos.le, mul_left_comm, mul_inv_cancel₀ (by positivity), mul_one]

end CliffordAnalysis
