/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.GenCauchyKernel
import CliffordAnalysis.Hardy.CKPrimitive

/-!
# Cauchy type integrals along the axis

[DSS92, III.3.1, p. 333]. Integrating the generalized Cauchy kernel `Eₖ` of
`Hardy/GenCauchyKernel.lean` along the half line against a density `f` gives the Cauchy type
integrals

`A_k^± f(x) Pₖ = ±(1/A_{n+1}) ∫₀^∞ (x ± t)‾ Pₖ(x)/|x ± t|^{n+1+2k} f(t) dt`,

monogenic off the half line. Here `f` is continuous on `[0, R]`, the source's "suitable class" of
densities on `[0, ∞[`, and the integral

`∫₀ᴿ f(t) Eₖ(x₀ ± t, x) dt`

is monogenic off the segment `{(∓t, 0) : 0 ≤ t ≤ R}` (`smoothCKMonogenicOnNhd_cauchyTypeIntegral`).
The proof is a general one: an integral over a compact parameter space of shifts `G(p + j(a))` of a
monogenic `G`, against a continuous weight, is monogenic (`smoothCKMonogenicOnNhd_integral_shift`),
by smoothness and differentiation under the integral (`contDiffOn_integral_of_contDiffOn`,
`hasFDerivAt_integral_shift`).

For `f` with a continuous derivative, differentiating under the integral and integrating by parts,

`±∂₀ ∫₀ᴿ f(t) Eₖ(x₀ ± t, x) dt = f(R) Eₖ(x₀ ± R, x) − f(0) Eₖ(x) − ∫₀ᴿ f'(t) Eₖ(x₀ ± t, x) dt`

(`smul_smoothCKTimeDerivative_cauchyTypeIntegral`), and since the integral is monogenic, `D = −∂₀`
on it (`smul_smoothCKSpatialDirac_cauchyTypeIntegral`): the source's (3.2),
`D(Λₖ^± f Pₖ) = ±Λₖ^± f' Pₖ`, with the boundary terms that its half line and "suitable class"
leave implicit. For `f = 1`, `±∂₀ ∫₀ᴿ Eₖ(x₀ ± t, x) dt = Eₖ(x₀ ± R, x) − Eₖ(x)`
(`smul_smoothCKTimeDerivative_cauchyTypeIntegral_one`), the source's generalized logarithm
`∂₀ Λ₀^± Y = ±E` before `R → ∞`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff unitInterval

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-- **Differentiating integrals of shifts**: over a compact parameter space `α` with a finite
measure, for `g` smooth on an open `Ω`, `j` and `c` continuous and `U` open with `p + j(a) ∈ Ω` for
`p ∈ U`, `p ↦ ∫ c(a) g(p + j(a)) dμ(a)` has derivative `∫ c(a) Dg(p + j(a)) dμ(a)` on `U`. -/
theorem hasFDerivAt_integral_shift {α V : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup V] [NormedSpace ℝ V] {g : ℝ × EuclideanPoint n → V}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ ∞ g Ω)
    {j : α → ℝ × EuclideanPoint n} (hj : Continuous j) {c : α → ℝ} (hc : Continuous c)
    {U : Set (ℝ × EuclideanPoint n)} (hUΩ : ∀ p ∈ U, ∀ a, p + j a ∈ Ω) (hU : IsOpen U)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ U) :
    HasFDerivAt (fun p => ∫ a, c a • g (p + j a) ∂μ) (∫ a, c a • fderiv ℝ g (p + j a) ∂μ) p := by
  have hdg : ContinuousOn (fderiv ℝ g) Ω := hg.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hF'c : ContinuousOn
      (fun q : (ℝ × EuclideanPoint n) × α => c q.2 • fderiv ℝ g (q.1 + j q.2)) (U ×ˢ univ) :=
    (hc.comp continuous_snd).continuousOn.smul
      (hdg.comp (Continuous.continuousOn (by fun_prop)) fun q hq => hUΩ _ hq.1 _)
  have hd : ∀ x ∈ U, ∀ a, HasFDerivAt (fun y => c a • g (y + j a))
      (c a • fderiv ℝ g (x + j a)) x := fun x hx a => by
    have hq := hUΩ x hx a
    have h := ((hg.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    exact ((hasFDerivAt_comp_add_right (j a)).2 h).const_smul (c a)
  exact hasFDerivAt_integral_of_continuousOn hU
    (fun x hx => hc.smul (hg.continuousOn.comp_continuous (by fun_prop) (hUΩ x hx))) hF'c hd hp

/-- **Integrals of shifts of a monogenic function are monogenic**: over a compact parameter
space `α` with a finite measure, for `G` monogenic on an open `Ω`, `j` and `c` continuous and
`U` open with `p + j(a) ∈ Ω` for `p ∈ U`, `p ↦ ∫ c(a) G(p + j(a)) dμ(a)` is monogenic on `U`. -/
theorem smoothCKMonogenicOnNhd_integral_shift {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α}
    [IsFiniteMeasure μ] {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (ℝ × EuclideanPoint n)} (hΩ : IsOpen Ω) (hG : SmoothCKMonogenicOnNhd G Ω)
    {j : α → ℝ × EuclideanPoint n} (hj : Continuous j) {c : α → ℝ} (hc : Continuous c)
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) (hUΩ : ∀ p ∈ U, ∀ a, p + j a ∈ Ω) :
    SmoothCKMonogenicOnNhd
      (fun p => (𝔈).symm (∫ a, c a • ckCoordinates G (p + j a) ∂μ)) U := by
  obtain ⟨hGs, hGD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hΩ).1 hG
  obtain ⟨Gc, hGcdef⟩ : ∃ Gc : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n,
      Gc = ckCoordinates G := ⟨_, rfl⟩
  rw [← hGcdef] at hGs ⊢
  have hGcont : ContinuousOn Gc Ω := hGs.continuousOn
  have hdGc : ContinuousOn (fderiv ℝ Gc) Ω := hGs.continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hdiffG : ∀ q ∈ Ω, HasFDerivAt Gc (fderiv ℝ Gc q) q := fun q hq =>
    ((hGs.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n,
      Φ = fun p => ∫ a, c a • Gc (p + j a) ∂μ := ⟨_, rfl⟩
  have hck : ckCoordinates (fun p => (𝔈).symm (Φ p)) = Φ := by
    funext p; simp [ckCoordinates]
  have hcont : ∀ p ∈ U, Continuous fun a => c a • Gc (p + j a) := fun p hp =>
    hc.smul (hGcont.comp_continuous (by fun_prop) (hUΩ p hp))
  have hint : ∀ p ∈ U, Integrable (fun a => c a • Gc (p + j a)) μ := fun p hp =>
    (hcont p hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- `Φ` is smooth on `U`
  have hΦs : ContDiffOn ℝ ∞ Φ U := by
    rw [contDiffOn_pi]
    intro s
    have hm : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × (ℝ × EuclideanPoint n) =>
        q.1 + q.2 := by fun_prop
    have hW : IsOpen {q : (ℝ × EuclideanPoint n) × (ℝ × EuclideanPoint n) | q.1 + q.2 ∈ Ω} :=
      hΩ.preimage hm.continuous
    have hK : ContDiffOn ℝ ∞
        (fun q : (ℝ × EuclideanPoint n) × (ℝ × EuclideanPoint n) => Gc (q.1 + q.2) s)
        {q : (ℝ × EuclideanPoint n) × (ℝ × EuclideanPoint n) | q.1 + q.2 ∈ Ω} :=
      (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hGs.comp hm.contDiffOn fun q hq => hq)
    have h := contDiffOn_integral_of_contDiffOn (μ := μ) hW hK hj hc hU
      (fun p hp a => hUΩ p hp a)
    refine h.congr fun p hp => ?_
    have := (ContinuousLinearMap.proj s : EuclideanCliffordCoordinates n →L[ℝ] ℝ).integral_comp_comm
      (hint p hp)
    simp only [ContinuousLinearMap.proj_apply] at this
    rw [hΦdef]
    simp only
    rw [← this]
    simp
  -- the derivative of `Φ`, under the integral
  have hΦd : ∀ p ∈ U, HasFDerivAt Φ (∫ a, c a • fderiv ℝ Gc (p + j a) ∂μ) p := fun p hp => by
    rw [hΦdef]
    exact hasFDerivAt_integral_shift hΩ hGs hj hc hUΩ hU hp
  rw [show (fun p => (𝔈).symm (∫ a, c a • Gc (p + j a) ∂μ)) = fun p => (𝔈).symm (Φ p) by
    rw [hΦdef]]
  rw [smoothCKMonogenicOnNhd_iff_of_isOpen hU, hck]
  refine ⟨hΦs, fun p hp => ?_⟩
  apply (𝔈).injective
  have hL : Continuous fun a => c a • fderiv ℝ Gc (p + j a) :=
    hc.smul (hdGc.comp_continuous (by fun_prop) (hUΩ p hp))
  have hLi : Integrable (fun a => c a • fderiv ℝ Gc (p + j a)) μ :=
    hL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac
      (by rw [hck]; exact (hΦd p hp).differentiableAt),
    hck, (hΦd p hp).fderiv, Pi.zero_apply, map_zero, ContinuousLinearMap.integral_apply hLi]
  have hint' : ∀ v : ℝ × EuclideanPoint n,
      Integrable (fun a => c a • fderiv ℝ Gc (p + j a) v) μ := fun v =>
    (hL.clm_apply (continuous_const (y := v))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp only [ContinuousLinearMap.integral_apply hLi]
  simp only [smul_apply]
  simp only [← fun i => (cliffordCoordinateMulι i).integral_comp_comm (hint' ((0 : ℝ),
    standardBasisVector i))]
  rw [← integral_finsetSum _ fun i _ => ((cliffordCoordinateMulι i).integrable_comp
    (hint' ((0 : ℝ), standardBasisVector i))), ← integral_add (hint' _)
    (integrable_finsetSum _ fun i _ => ((cliffordCoordinateMulι i).integrable_comp
      (hint' ((0 : ℝ), standardBasisVector i))))]
  refine (integral_congr_ae (Eventually.of_forall fun a => ?_)).trans (integral_zero _ _)
  have hq := hUΩ p hp a
  have hCK := euclideanCliffordCoordinateEquiv_smoothCKDirac (n := n) (F := G)
    (hGcdef ▸ (hdiffG _ hq).differentiableAt)
  rw [hGD hq, Pi.zero_apply, map_zero, ← hGcdef] at hCK
  simp only [map_smul, ← Finset.smul_sum, ← smul_add]
  rw [← hCK, smul_zero]

/-- The segment `{(−ε t, 0) : 0 ≤ t ≤ R}` of the axis. -/
def axisSegment (n : ℕ) (ε R : ℝ) : Set (ℝ × EuclideanPoint n) :=
  (fun t => (-(ε * t), (0 : EuclideanPoint n))) '' Icc 0 R

theorem isOpen_axisSegment_compl (ε R : ℝ) : IsOpen (axisSegment n ε R)ᶜ :=
  (isCompact_Icc.image (by fun_prop)).isClosed.isOpen_compl

/-- Off the segment, `(x₀ + ε t, x) ≠ 0` for `0 ≤ t ≤ R`. -/
theorem shift_ne_zero_of_notMem_axisSegment {ε R : ℝ} {p : ℝ × EuclideanPoint n}
    (hp : p ∈ (axisSegment n ε R)ᶜ) {t : ℝ} (ht : t ∈ Icc 0 R) : (p.1 + ε * t, p.2) ≠ 0 := by
  intro h0
  refine hp ⟨t, ht, ?_⟩
  have h1 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  refine Prod.ext ?_ h2.symm
  simp only
  linarith

/-- `∫₀ᴿ f(t) g(x₀ + ε t, x) dt` over the unit interval. -/
theorem intervalIntegral_shift_eq_integral_unitInterval {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (g : ℝ × EuclideanPoint n → V) (f : ℝ → ℝ) (R ε : ℝ)
    (p : ℝ × EuclideanPoint n) :
    ∫ t in (0 : ℝ)..R, f t • g (p.1 + ε * t, p.2) =
      ∫ u : I, (R * f (R * u)) • g (p + (ε * (R * u), (0 : EuclideanPoint n))) := by
  rw [← integral_unitInterval_smul_comp_mul (fun t => f t • g (p.1 + ε * t, p.2)) R]
  congr 1
  funext u
  rw [smul_smul, Prod.add_def, add_zero]

/-- **The Cauchy type integral** [DSS92, III.3.1, p. 333]: for `Pₖ` homogeneous monogenic of degree
`k`, `f` continuous on `[0, R]` and `ε = ±1` (any real `ε`), `∫₀ᴿ f(t) Eₖ(x₀ + ε t, x) dt` is
monogenic off the segment `{(−ε t, 0) : 0 ≤ t ≤ R}`. -/
theorem smoothCKMonogenicOnNhd_cauchyTypeIntegral {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {R : ℝ} (hR : 0 ≤ R) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 R)) (ε : ℝ) :
    SmoothCKMonogenicOnNhd (fun p => (𝔈).symm (∫ t in (0 : ℝ)..R,
        f t • ckCoordinates (genCauchyKernel k P) (p.1 + ε * t, p.2))) (axisSegment n ε R)ᶜ := by
  have hRu : ∀ u : I, R * (u : ℝ) ∈ Icc 0 R := fun u =>
    ⟨mul_nonneg hR u.2.1, mul_le_of_le_one_right hR u.2.2⟩
  have hc : Continuous fun u : I => R * f (R * u) :=
    continuous_const.mul (hf.comp_continuous (by fun_prop) hRu)
  have hUΩ : ∀ p ∈ (axisSegment n ε R)ᶜ, ∀ u : I,
      p + (ε * (R * u), (0 : EuclideanPoint n)) ∈ {q : ℝ × EuclideanPoint n | q ≠ 0} :=
    fun p hp u => by
      rw [Prod.add_def, add_zero]
      exact shift_ne_zero_of_notMem_axisSegment hp (hRu u)
  have h := smoothCKMonogenicOnNhd_integral_shift (μ := (volume : Measure I)) isOpen_ne
    (smoothCKMonogenicOnNhd_genCauchyKernel hP)
    (j := fun u : I => (ε * (R * u), (0 : EuclideanPoint n))) (by fun_prop) hc
    (isOpen_axisSegment_compl ε R) hUΩ
  convert h using 2 with p
  rw [intervalIntegral_shift_eq_integral_unitInterval]

/-- **The time derivative of the Cauchy type integral** [DSS92, III.3.1, (3.2), p. 333]: for `f`
with a continuous derivative `f'` on `[0, R]`, off the segment `{(−ε t, 0) : 0 ≤ t ≤ R}`,
`ε ∂₀ ∫₀ᴿ f(t) Eₖ(x₀ + ε t, x) dt = f(R) Eₖ(x₀ + ε R, x) − f(0) Eₖ(x)
− ∫₀ᴿ f'(t) Eₖ(x₀ + ε t, x) dt`. -/
theorem smul_smoothCKTimeDerivative_cauchyTypeIntegral {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {R : ℝ} (hR : 0 ≤ R) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 R, HasDerivWithinAt f (f' t) (Icc 0 R) t) (hf' : ContinuousOn f' (Icc 0 R))
    (ε : ℝ) {p : ℝ × EuclideanPoint n} (hp : p ∈ (axisSegment n ε R)ᶜ) :
    ε • smoothCKTimeDerivative (fun p => (𝔈).symm (∫ t in (0 : ℝ)..R,
        f t • ckCoordinates (genCauchyKernel k P) (p.1 + ε * t, p.2))) p =
      f R • genCauchyKernel k P (p.1 + ε * R, p.2) - f 0 • genCauchyKernel k P p -
        (𝔈).symm (∫ t in (0 : ℝ)..R,
          f' t • ckCoordinates (genCauchyKernel k P) (p.1 + ε * t, p.2)) := by
  obtain ⟨hGs, -⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_ne).1
    (smoothCKMonogenicOnNhd_genCauchyKernel hP)
  obtain ⟨Gc, hGcdef⟩ : ∃ Gc : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n,
      Gc = ckCoordinates (genCauchyKernel k P) := ⟨_, rfl⟩
  rw [← hGcdef] at hGs ⊢
  have hEG : ∀ q, 𝔈 (genCauchyKernel k P q) = Gc q := fun q => by rw [hGcdef]; rfl
  have hRu : ∀ u : I, R * (u : ℝ) ∈ Icc 0 R := fun u =>
    ⟨mul_nonneg hR u.2.1, mul_le_of_le_one_right hR u.2.2⟩
  have hfc : ContinuousOn f (Icc 0 R) := fun t ht => (hf t ht).continuousWithinAt
  have hc : Continuous fun u : I => R * f (R * u) :=
    continuous_const.mul (hfc.comp_continuous (by fun_prop) hRu)
  have hUΩ : ∀ p ∈ (axisSegment n ε R)ᶜ, ∀ u : I,
      p + (ε * (R * u), (0 : EuclideanPoint n)) ∈ {q : ℝ × EuclideanPoint n | q ≠ 0} :=
    fun p hp u => by
      rw [Prod.add_def, add_zero]
      exact shift_ne_zero_of_notMem_axisSegment hp (hRu u)
  have hΦd := hasFDerivAt_integral_shift (μ := (volume : Measure I)) isOpen_ne hGs
    (j := fun u : I => (ε * (R * u), (0 : EuclideanPoint n))) (by fun_prop) hc hUΩ
    (isOpen_axisSegment_compl ε R) hp
  have hck : ckCoordinates (fun p => (𝔈).symm (∫ t in (0 : ℝ)..R, f t • Gc (p.1 + ε * t, p.2))) =
      fun p => ∫ u : I, (R * f (R * u)) • Gc (p + (ε * (R * u), (0 : EuclideanPoint n))) := by
    funext q
    simp only [ckCoordinates, LinearEquiv.apply_symm_apply]
    exact intervalIntegral_shift_eq_integral_unitInterval Gc f R ε q
  -- the derivative of `Gc` along the time direction
  have hdG : ∀ t ∈ Icc 0 R, HasDerivAt (fun t => Gc (p.1 + ε * t, p.2))
      (ε • fderiv ℝ Gc (p.1 + ε * t, p.2) ((1 : ℝ), (0 : EuclideanPoint n))) t := fun t ht => by
    have hq := shift_ne_zero_of_notMem_axisSegment hp ht
    have hG := ((hGs.contDiffAt (isOpen_ne.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have hl : HasDerivAt (fun t : ℝ => (p.1 + ε * t, p.2)) (ε, (0 : EuclideanPoint n)) t := by
      simpa using ((hasDerivAt_id t).const_mul ε).const_add p.1 |>.prodMk (hasDerivAt_const t p.2)
    have h := hG.comp_hasDerivAt t hl
    rwa [show ((ε, (0 : EuclideanPoint n)) : ℝ × EuclideanPoint n) =
      ε • ((1 : ℝ), (0 : EuclideanPoint n)) by simp, map_smul] at h
  have hdGc : ContinuousOn
      (fun t => fderiv ℝ Gc (p.1 + ε * t, p.2) ((1 : ℝ), (0 : EuclideanPoint n))) (Icc 0 R) :=
    ((hGs.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).comp
      (Continuous.continuousOn (by fun_prop)) fun t ht =>
        shift_ne_zero_of_notMem_axisSegment hp ht).clm_apply continuousOn_const
  apply (𝔈).injective
  rw [map_smul, euclideanCliffordCoordinateEquiv_smoothCKTimeDerivative
      (by rw [hck]; exact hΦd.differentiableAt), hck, hΦd.fderiv]
  have hLi : Integrable (fun u : I =>
      (R * f (R * u)) • fderiv ℝ Gc (p + (ε * (R * u), (0 : EuclideanPoint n)))) :=
    (hc.smul ((hGs.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).comp_continuous
      (by fun_prop) (hUΩ p hp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [ContinuousLinearMap.integral_apply hLi]
  simp only [smul_apply]
  rw [← intervalIntegral_shift_eq_integral_unitInterval
    (fun q => fderiv ℝ Gc q ((1 : ℝ), (0 : EuclideanPoint n))) f R ε p,
    ← intervalIntegral.integral_smul]
  simp only [smul_comm ε]
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul_of_hasDerivWithinAt
    (u := f) (v := fun t => Gc (p.1 + ε * t, p.2)) (by rwa [uIcc_of_le hR])
    (fun t ht => (hdG t (by rwa [uIcc_of_le hR] at ht)).hasDerivWithinAt)
    ((hf'.mono (by rw [uIcc_of_le hR])).intervalIntegrable)
    ((ContinuousOn.const_smul hdGc ε).mono (by rw [uIcc_of_le hR])).intervalIntegrable]
  simp only [map_sub, map_smul, LinearEquiv.apply_symm_apply, hEG, mul_zero, add_zero]

/-- **The Dirac operator on the Cauchy type integral** [DSS92, III.3.1, (3.2), p. 333]: off the
segment, `ε D ∫₀ᴿ f(t) Eₖ(x₀ + ε t, x) dt = ∫₀ᴿ f'(t) Eₖ(x₀ + ε t, x) dt + f(0) Eₖ(x) −
f(R) Eₖ(x₀ + ε R, x)`; for `f(0) = f(R) = 0` and `ε = ±1` the source's
`D(Λₖ^± f Pₖ) = ±Λₖ^± f' Pₖ`. -/
theorem smul_smoothCKSpatialDirac_cauchyTypeIntegral {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {R : ℝ} (hR : 0 ≤ R) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc 0 R, HasDerivWithinAt f (f' t) (Icc 0 R) t) (hf' : ContinuousOn f' (Icc 0 R))
    (ε : ℝ) {p : ℝ × EuclideanPoint n} (hp : p ∈ (axisSegment n ε R)ᶜ) :
    ε • smoothCKSpatialDirac (fun p => (𝔈).symm (∫ t in (0 : ℝ)..R,
        f t • ckCoordinates (genCauchyKernel k P) (p.1 + ε * t, p.2))) p =
      (𝔈).symm (∫ t in (0 : ℝ)..R,
          f' t • ckCoordinates (genCauchyKernel k P) (p.1 + ε * t, p.2)) +
        f 0 • genCauchyKernel k P p - f R • genCauchyKernel k P (p.1 + ε * R, p.2) := by
  have hfc : ContinuousOn f (Icc 0 R) := fun t ht => (hf t ht).continuousWithinAt
  have hD := (smoothCKMonogenicOnNhd_cauchyTypeIntegral hP hR hfc ε p hp).2
  rw [smoothCKDirac] at hD
  rw [eq_neg_of_add_eq_zero_right hD, smul_neg,
    smul_smoothCKTimeDerivative_cauchyTypeIntegral hP hR hf hf' ε hp]
  abel

/-- **The logarithm** [DSS92, III.3.1, p. 334]: off the segment,
`ε ∂₀ ∫₀ᴿ Eₖ(x₀ + ε t, x) dt = Eₖ(x₀ + ε R, x) − Eₖ(x)`; for `k = 0`, `P = 1` and `R → ∞` the
source's `∂₀ Λ₀^± Y = ±E`, the generalization of the logarithm. -/
theorem smul_smoothCKTimeDerivative_cauchyTypeIntegral_one {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {R : ℝ} (hR : 0 ≤ R) (ε : ℝ)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ (axisSegment n ε R)ᶜ) :
    ε • smoothCKTimeDerivative (fun p => (𝔈).symm (∫ t in (0 : ℝ)..R,
        ckCoordinates (genCauchyKernel k P) (p.1 + ε * t, p.2))) p =
      genCauchyKernel k P (p.1 + ε * R, p.2) - genCauchyKernel k P p := by
  have h := smul_smoothCKTimeDerivative_cauchyTypeIntegral hP hR (f := fun _ => 1)
    (f' := fun _ => 0)
    (fun t _ => hasDerivWithinAt_const t _ 1) continuousOn_const ε hp
  simpa using h

end CliffordAnalysis
