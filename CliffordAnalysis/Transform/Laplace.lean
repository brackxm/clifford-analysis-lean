/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.Fourier

/-!
# The generalized Laplace transform

[BDS82, 31.1–31.4, pp. 253–254]. For `φ` continuous with compact support away from `t = 0`, the
upper and lower parts `E₂ = B e^{−|t| x₀}`, `E₁ = A e^{|t| x₀}` of the exponential function
(`E = E₂ − E₁`, `CKSmooth/Exponential.lean`) give the generalized Laplace transform

`L₊φ(x) = ∫ E₂(t, x) φ(t) dt`,   `L₋φ(x) = ∫ E₁(t, x) φ(t) dt`
(`cliffordLaplaceUpper`, `cliffordLaplaceLower`),

both entire (`smoothCKMonogenicOnNhd_cliffordLaplaceUpper`,
`smoothCKMonogenicOnNhd_cliffordLaplaceLower`), whose jump across `x₀ = 0` is the Fourier transform:
`Fφ = L₊φ − L₋φ` (`cliffordFourier_eq_sub`), the source's `BV φL⁻¹ = φF⁻¹`. For `φ` supported
in `|t| ≥ R`, `‖L₊φ(x)‖ ≤ C e^{−R x₀}` for `x₀ ≥ 0` and `‖L₋φ(x)‖ ≤ C e^{R x₀}` for `x₀ ≤ 0`
(`exists_norm_cliffordLaplaceUpper_le`,
`exists_norm_cliffordLaplaceLower_le`), the case `α = β = 0` of the source's Lemma 31.3, from
`‖E₂(t, x)‖ ≤ C e^{−|t| x₀}` and `‖E₁(t, x)‖ ≤ C e^{|t| x₀}`
(`norm_integral_cliffordMulCoord_le`).

The source states it for right monogenic functions, `φ L⁻¹ = ∫ φ(t) B̊(t, x) e^{−|t| x₀} dt` with
the conjugate exponential; here the left monogenic counterpart, `φ` on the right. The general step
is `smoothCKMonogenicOnNhd_integral_kernel_of_mem`: an integral of a kernel smooth in `(x, t)` and
monogenic in `x` on an open set containing `U × supp φ` is monogenic on `U`
(`smoothCKMonogenicOnNhd_integral_kernel` for `U = ℝ^{n+1}`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff

open ClassicalAnalysis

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
      (fun p => (𝔈).symm (∫ t, cliffordMulCoord n (𝔈 (G t p)) (u t))) U := by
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
    fun q => cliffordMulCoord n (𝔈 (G q.2.1 q.1)) q.2.2 with hKdef
  have hp : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) ×
      (EuclideanPoint n × EuclideanCliffordCoordinates n) => (q.1, q.2.1) := by fun_prop
  set W' : Set ((ℝ × EuclideanPoint n) × (EuclideanPoint n × EuclideanCliffordCoordinates n)) :=
    (fun q => (q.1, q.2.1)) ⁻¹' W
  have hW' : IsOpen W' := hW.preimage hp.continuous
  have hK : ContDiffOn ℝ ∞ K W' := by
    have h1 : ContDiffOn ℝ ∞ (fun q : (ℝ × EuclideanPoint n) ×
        (EuclideanPoint n × EuclideanCliffordCoordinates n) => 𝔈 (G q.2.1 q.1)) W' := by
      have h := hG.comp hp.contDiffOn (fun q (hq : q ∈ W') => hq)
      exact h
    exact ((cliffordMulCoord n).contDiff.comp_contDiffOn h1).clm_apply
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
        simp only [cliffordMulCoord_apply_coords, LinearEquiv.symm_apply_apply]
      rw [hfun]
      exact hm.2)
  have hfeq : (fun p => (𝔈).symm (∫ t, cliffordMulCoord n (𝔈 (G t p)) (u t))) =
      fun p => (𝔈).symm (∫ a : s, (1 : ℝ) • K (p, (a : EuclideanPoint n), u a) ∂μ) := by
    funext p
    simp only [one_smul, hKdef]
    congr 1
    rw [integral_subtype_comap hs (f := fun t => cliffordMulCoord n (𝔈 (G t p)) (u t)),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by rw [h0 t ht, map_zero]]
  rw [hfeq]
  exact hmain

/-- **Integrals of a monogenic kernel against a density are monogenic**: for `φ` continuous with
compact support inside an open `T` and a kernel `G(t, x)` smooth in `(x, t)` on `ℝ^{n+1} × T` and
monogenic in `x` for `t ∈ T`, `x ↦ ∫ G(t, x) φ(t) dt` is monogenic on `ℝ^{n+1}`. -/
theorem smoothCKMonogenicOnNhd_integral_kernel
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) {G : EuclideanPoint n → ℝ × EuclideanPoint n →
      EuclideanCliffordAlgebra n} {T : Set (EuclideanPoint n)} (hT : IsOpen T)
    (hsupp : tsupport u ⊆ T)
    (hG : ContDiffOn ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (G q.2 q.1))
      (univ ×ˢ T))
    (hmono : ∀ t ∈ T, ∀ p, SmoothCKMonogenicAt (G t) p) :
    SmoothCKMonogenicOnNhd
      (fun p => (𝔈).symm (∫ t, cliffordMulCoord n (𝔈 (G t p)) (u t))) univ :=
  smoothCKMonogenicOnNhd_integral_kernel_of_mem hu huc (isOpen_univ.prod hT) isOpen_univ
    (fun _ _ _ ht => ⟨mem_univ _, hsupp ht⟩) hG fun q hq => hmono q.2 hq.2 q.1

/-- `K(t, x)` and `D K(t, x)` along `(x, t)`. -/
theorem contDiff_cliffordExpBoundary_swap :
    ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      𝔈 (cliffordExpBoundary q.2 q.1.2) := by
  have hsw : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => (q.2, q.1.2) :=
    contDiff_snd.prodMk contDiff_fst.snd
  have h1 := (contDiff_cliffordExpBoundary (n := n)).comp hsw
  exact h1

theorem contDiff_smoothDirac_cliffordExpBoundary_swap :
    ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      𝔈 (smoothDirac (cliffordExpBoundary q.2) q.1.2) := by
  have hsw : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => (q.2, q.1.2) :=
    contDiff_snd.prodMk contDiff_fst.snd
  have h1 := (contDiff_smoothDirac_cliffordExpBoundary (n := n)).comp hsw
  exact h1

/-- `|t|` and `|t|⁻¹` are smooth off `t = 0`. -/
theorem contDiffAt_sqrt_sum_sq {q : (ℝ × EuclideanPoint n) × EuclideanPoint n} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => √(∑ i, q.2 i ^ 2)) q ∧
      ContDiffAt ℝ ∞
        (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => (√(∑ i, q.2 i ^ 2))⁻¹) q := by
  have hs : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => ∑ i, q.2 i ^ 2 :=
    ContDiff.sum fun i _ => by fun_prop
  have hpos := sum_sq_pos_of_ne_zero hq
  have ha := hs.contDiffAt.sqrt hpos.ne'
  exact ⟨ha, ha.inv (Real.sqrt_pos.2 hpos).ne'⟩

/-- **The upper part `E₂(t, x)` is smooth in `(x, t)` off `t = 0`.** -/
theorem contDiffOn_cliffordExpUpper :
    ContDiffOn ℝ ∞
      (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (cliffordExpUpper q.2 q.1))
      (univ ×ˢ {t | t ≠ 0}) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨ha, hai⟩ := contDiffAt_sqrt_sum_sq (n := n) hq.2
  have hfun : (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (cliffordExpUpper q.2 q.1)) =
      fun q => Real.exp (-(√(∑ i, q.2 i ^ 2) * q.1.1)) • ((1 / 2 : ℝ) •
        (𝔈 (cliffordExpBoundary q.2 q.1.2) +
          (√(∑ i, q.2 i ^ 2))⁻¹ • 𝔈 (smoothDirac (cliffordExpBoundary q.2) q.1.2))) := by
    funext q
    simp only [cliffordExpUpper, map_smul, map_add]
  rw [hfun]
  have hD : ContDiffAt ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      (√(∑ i, q.2 i ^ 2))⁻¹ • 𝔈 (smoothDirac (cliffordExpBoundary q.2) q.1.2)) q :=
    hai.smul contDiff_smoothDirac_cliffordExpBoundary_swap.contDiffAt
  have hB : ContDiffAt ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => (1 / 2 : ℝ) •
      (𝔈 (cliffordExpBoundary q.2 q.1.2) +
        (√(∑ i, q.2 i ^ 2))⁻¹ • 𝔈 (smoothDirac (cliffordExpBoundary q.2) q.1.2))) q :=
    (contDiff_cliffordExpBoundary_swap.contDiffAt.add hD).const_smul _
  have hE : ContDiffAt ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      Real.exp (-(√(∑ i, q.2 i ^ 2) * q.1.1))) q :=
    Real.contDiff_exp.contDiffAt.comp q (ha.mul contDiff_fst.fst.contDiffAt).neg
  exact hE.smul hB

/-- **The lower part `E₁(t, x)` is smooth in `(x, t)` off `t = 0`.** -/
theorem contDiffOn_cliffordExpLower :
    ContDiffOn ℝ ∞
      (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (cliffordExpLower q.2 q.1))
      (univ ×ˢ {t | t ≠ 0}) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨ha, hai⟩ := contDiffAt_sqrt_sum_sq (n := n) hq.2
  have hfun : (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (cliffordExpLower q.2 q.1)) =
      fun q => Real.exp (√(∑ i, q.2 i ^ 2) * q.1.1) • ((-(1 / 2) : ℝ) •
        (𝔈 (cliffordExpBoundary q.2 q.1.2) -
          (√(∑ i, q.2 i ^ 2))⁻¹ • 𝔈 (smoothDirac (cliffordExpBoundary q.2) q.1.2))) := by
    funext q
    simp only [cliffordExpLower, map_smul, map_sub]
  rw [hfun]
  have hD : ContDiffAt ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      (√(∑ i, q.2 i ^ 2))⁻¹ • 𝔈 (smoothDirac (cliffordExpBoundary q.2) q.1.2)) q :=
    hai.smul contDiff_smoothDirac_cliffordExpBoundary_swap.contDiffAt
  have hB : ContDiffAt ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => (-(1 / 2) : ℝ) •
      (𝔈 (cliffordExpBoundary q.2 q.1.2) -
        (√(∑ i, q.2 i ^ 2))⁻¹ • 𝔈 (smoothDirac (cliffordExpBoundary q.2) q.1.2))) q :=
    (contDiff_cliffordExpBoundary_swap.contDiffAt.sub hD).const_smul _
  have hE : ContDiffAt ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n =>
      Real.exp (√(∑ i, q.2 i ^ 2) * q.1.1)) q :=
    Real.contDiff_exp.contDiffAt.comp q (ha.mul contDiff_fst.fst.contDiffAt)
  exact hE.smul hB

theorem isOpen_univ_prod_ne_zero :
    IsOpen (univ ×ˢ {t : EuclideanPoint n | t ≠ 0} :
      Set ((ℝ × EuclideanPoint n) × EuclideanPoint n)) :=
  isOpen_univ.prod isOpen_ne

theorem smoothCKMonogenicAt_cliffordExpUpper {t : EuclideanPoint n} (ht : t ≠ 0)
    (p : ℝ × EuclideanPoint n) : SmoothCKMonogenicAt (cliffordExpUpper t) p := by
  refine ⟨?_, smoothCKDirac_cliffordExpUpper ht p⟩
  have h := (contDiffOn_cliffordExpUpper (n := n)).contDiffAt
    (isOpen_univ_prod_ne_zero.mem_nhds (show (p, t) ∈ _ from ⟨mem_univ _, ht⟩))
  have h2 := h.comp p ((contDiff_id.prodMk (contDiff_const (c := t))).contDiffAt)
  exact h2

theorem smoothCKMonogenicAt_cliffordExpLower {t : EuclideanPoint n} (ht : t ≠ 0)
    (p : ℝ × EuclideanPoint n) : SmoothCKMonogenicAt (cliffordExpLower t) p := by
  refine ⟨?_, smoothCKDirac_cliffordExpLower ht p⟩
  have h := (contDiffOn_cliffordExpLower (n := n)).contDiffAt
    (isOpen_univ_prod_ne_zero.mem_nhds (show (p, t) ∈ _ from ⟨mem_univ _, ht⟩))
  have h2 := h.comp p ((contDiff_id.prodMk (contDiff_const (c := t))).contDiffAt)
  exact h2

/-- **The generalized Laplace transform, upper part** [BDS82, 31.2, p. 254]:
`L₊φ(x) = ∫ B(t, x) e^{−|t| x₀} φ(t) dt = ∫ E₂(t, x) φ(t) dt`. -/
def cliffordLaplaceUpper (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∫ t, cliffordMulCoord n (𝔈 (cliffordExpUpper t p)) (u t))

/-- **The generalized Laplace transform, lower part** [BDS82, 31.2, p. 254]:
`L₋φ(x) = ∫ A(t, x) e^{|t| x₀} φ(t) dt = ∫ E₁(t, x) φ(t) dt`. -/
def cliffordLaplaceLower (u : EuclideanPoint n → EuclideanCliffordCoordinates n)
    (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∫ t, cliffordMulCoord n (𝔈 (cliffordExpLower t p)) (u t))

/-- **`L₊φ` is entire** [BDS82, 31.2, p. 254], `φ` continuous with compact support away from `0`. -/
theorem smoothCKMonogenicOnNhd_cliffordLaplaceUpper
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u) :
    SmoothCKMonogenicOnNhd (cliffordLaplaceUpper u) univ :=
  smoothCKMonogenicOnNhd_integral_kernel hu huc isOpen_ne
    (fun t ht h => h0 (by rw [← h]; exact ht)) contDiffOn_cliffordExpUpper
    (fun _ ht p => smoothCKMonogenicAt_cliffordExpUpper ht p)

/-- **`L₋φ` is entire** [BDS82, 31.2, p. 254], `φ` continuous with compact support away from `0`. -/
theorem smoothCKMonogenicOnNhd_cliffordLaplaceLower
    {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
    (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u) :
    SmoothCKMonogenicOnNhd (cliffordLaplaceLower u) univ :=
  smoothCKMonogenicOnNhd_integral_kernel hu huc isOpen_ne
    (fun t ht h => h0 (by rw [← h]; exact ht)) contDiffOn_cliffordExpLower
    (fun _ ht p => smoothCKMonogenicAt_cliffordExpLower ht p)

/-- **`Fφ = L₊φ − L₋φ`** [BDS82, 31.4, p. 254]: the jump of the Laplace transform across `x₀ = 0`
is the Fourier transform; here, both parts being entire, on all of `ℝ^{n+1}`. -/
theorem cliffordFourier_eq_sub {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u)
    (p : ℝ × EuclideanPoint n) :
    cliffordFourier u p = cliffordLaplaceUpper u p - cliffordLaplaceLower u p := by
  have hc : ∀ G : EuclideanPoint n → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun q : (ℝ × EuclideanPoint n) × EuclideanPoint n => 𝔈 (G q.2 q.1))
        (univ ×ˢ {t | t ≠ 0}) →
      Integrable fun t => cliffordMulCoord n (𝔈 (G t p)) (u t) := fun G hG => by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · refine continuous_iff_continuousAt.2 fun t => ?_
      by_cases ht : t ∈ tsupport u
      · have htne : t ≠ 0 := fun h => h0 (by rw [← h]; exact ht)
        have hpt : Continuous fun t : EuclideanPoint n => (p, t) := by fun_prop
        have hGo : ContinuousOn (fun t => 𝔈 (G t p)) {t | t ≠ 0} := by
          have h := hG.continuousOn.comp hpt.continuousOn (fun t ht => ⟨mem_univ _, ht⟩)
          exact h
        have hGc := hGo.continuousAt (isOpen_ne.mem_nhds htne)
        exact ((cliffordMulCoord n).continuous.continuousAt.comp hGc).clm_apply
          hu.continuousAt
      · have hz : ∀ᶠ s in 𝓝 t, u s = 0 := by
          have := (isClosed_tsupport u).isOpen_compl.mem_nhds ht
          filter_upwards [this] with s hs
          exact image_eq_zero_of_notMem_tsupport hs
        refine (continuousAt_const (y := (0 : EuclideanCliffordCoordinates n))).congr ?_
        filter_upwards [hz] with s hs
        rw [hs, map_zero]
    · exact huc.mono fun t ht h => ht (by simp only [h, map_zero])
  have h2 := hc _ contDiffOn_cliffordExpUpper
  have h1 := hc _ contDiffOn_cliffordExpLower
  rw [cliffordFourier, cliffordLaplaceUpper, cliffordLaplaceLower, ← map_sub, ← integral_sub h2 h1]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [cliffordExp_eq_sub, map_sub, map_sub, sub_apply]

/-- `‖½ (K ± |t|⁻¹ D K)‖ ≤ ½ (B_K + B_D)`, uniformly in `t` and `x`. -/
theorem norm_half_cliffordExpBoundary_add_le (t x : EuclideanPoint n) (c : ℝ) (hc : |c| ≤ 1) :
    ‖𝔈 ((1 / 2 : ℝ) • (cliffordExpBoundary t x + (c * (√(∑ i, t i ^ 2))⁻¹) •
      smoothDirac (cliffordExpBoundary t) x))‖ ≤
      (1 / 2) * (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n +
        n * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) * (n *
          (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n))) := by
  have hM := norm_nonneg (cliffordMulCoord n)
  have hcB := cliffordExpFactorBound_nonneg (n := n)
  set a := √(∑ i, t i ^ 2)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  set BD := (n : ℝ) * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) *
    (n * (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n))
  have hBD : 0 ≤ BD := by positivity
  have hK : ‖𝔈 (cliffordExpBoundary t x)‖ ≤
      ‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n := by
    have := norm_cliffordExpProduct_le t (List.finRange n) x
    rwa [List.length_finRange] at this
  have hD := norm_smoothDirac_cliffordExpBoundary_le t x
  have haa : a⁻¹ * a ≤ 1 := by
    rcases ha.lt_or_eq with hpos | hzero
    · rw [inv_mul_cancel₀ hpos.ne']
    · rw [← hzero]; simp
  have h2 : ‖(c * a⁻¹) • 𝔈 (smoothDirac (cliffordExpBoundary t) x)‖ ≤ BD := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg ha]
    calc |c| * a⁻¹ * ‖𝔈 (smoothDirac (cliffordExpBoundary t) x)‖ ≤ 1 * a⁻¹ * (a * BD) := by
          gcongr
      _ = (a⁻¹ * a) * BD := by ring
      _ ≤ 1 * BD := by gcongr
      _ = BD := one_mul _
  rw [map_smul, map_add, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  gcongr
  exact (norm_add_le _ _).trans (add_le_add hK h2)

/-- **`‖E₂(t, x)‖ ≤ C e^{−|t| x₀}`.** -/
theorem norm_cliffordExpUpper_le (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (cliffordExpUpper t p)‖ ≤
      (1 / 2) * (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n +
        n * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) * (n *
          (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n))) *
      Real.exp (-(√(∑ i, t i ^ 2) * p.1)) := by
  have h := norm_half_cliffordExpBoundary_add_le t p.2 1 (by norm_num)
  rw [one_mul] at h
  rw [cliffordExpUpper, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- **`‖E₁(t, x)‖ ≤ C e^{|t| x₀}`.** -/
theorem norm_cliffordExpLower_le (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    ‖𝔈 (cliffordExpLower t p)‖ ≤
      (1 / 2) * (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n +
        n * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) * (n *
          (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n))) *
      Real.exp (√(∑ i, t i ^ 2) * p.1) := by
  have h := norm_half_cliffordExpBoundary_add_le t p.2 (-1) (by norm_num)
  have he : (-(1 / 2) : ℝ) • (cliffordExpBoundary t p.2 -
      (√(∑ i, t i ^ 2))⁻¹ • smoothDirac (cliffordExpBoundary t) p.2) =
      -((1 / 2 : ℝ) • (cliffordExpBoundary t p.2 + (-1 * (√(∑ i, t i ^ 2))⁻¹) •
        smoothDirac (cliffordExpBoundary t) p.2)) := by
    simp only [neg_one_mul, neg_smul, smul_add, smul_sub, smul_neg]
    abel
  rw [cliffordExpLower, he, map_smul, map_neg, norm_smul, norm_neg, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le

/-- A kernel bounded by `B e^b` on the support of `φ` gives `‖∫ K(t) φ(t) dt‖ ≤ ‖·‖ B ‖φ‖₁ e^b`. -/
theorem norm_integral_cliffordMulCoord_le {K u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huc : HasCompactSupport u) {B b : ℝ}
    (hK : ∀ t, u t ≠ 0 → ‖K t‖ ≤ B * Real.exp b) :
    ‖∫ t, cliffordMulCoord n (K t) (u t)‖ ≤
      ‖cliffordMulCoord n‖ * B * (∫ t, ‖u t‖) * Real.exp b := by
  have hint : Integrable (fun t => ‖u t‖) := hu.norm.integrable_of_hasCompactSupport huc.norm
  have hpt : ∀ t, ‖cliffordMulCoord n (K t) (u t)‖ ≤
      ‖cliffordMulCoord n‖ * B * Real.exp b * ‖u t‖ := fun t => by
    by_cases h0 : u t = 0
    · rw [h0, map_zero, norm_zero, mul_zero]
    calc ‖cliffordMulCoord n (K t) (u t)‖ ≤ ‖cliffordMulCoord n‖ * ‖K t‖ * ‖u t‖ :=
          ((cliffordMulCoord n) (K t)).le_opNorm _ |>.trans
            (mul_le_mul_of_nonneg_right ((cliffordMulCoord n).le_opNorm _) (norm_nonneg _))
      _ ≤ ‖cliffordMulCoord n‖ * (B * Real.exp b) * ‖u t‖ := by
          gcongr
          exact hK t h0
      _ = _ := by ring
  refine (norm_integral_le_of_norm_le (hint.const_mul _) (Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul]
  apply le_of_eq
  ring

/-- **The decay of `L₊φ`** [BDS82, 31.3, p. 254, the case `α = β = 0`]: for `φ` continuous with
support in `|t| ≥ R`, `‖L₊φ(x)‖ ≤ C e^{−R |x₀|}` for `x₀ ≥ 0`. -/
theorem exists_norm_cliffordLaplaceUpper_le {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huc : HasCompactSupport u) {R : ℝ}
    (hR : ∀ t, u t ≠ 0 → R ≤ √(∑ i, t i ^ 2)) :
    ∃ C, ∀ p : ℝ × EuclideanPoint n, 0 ≤ p.1 →
      ‖𝔈 (cliffordLaplaceUpper u p)‖ ≤ C * Real.exp (-(R * p.1)) := by
  set BE := (1 / 2) * (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n +
    n * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) * (n *
      (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n)))
  have hM := norm_nonneg (cliffordMulCoord n)
  have hc := cliffordExpFactorBound_nonneg (n := n)
  refine ⟨‖cliffordMulCoord n‖ * BE * ∫ t, ‖u t‖, fun p hp => ?_⟩
  rw [cliffordLaplaceUpper, LinearEquiv.apply_symm_apply]
  exact norm_integral_cliffordMulCoord_le hu huc fun t h0 =>
    (norm_cliffordExpUpper_le t p).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [hR t h0])) (by positivity))

/-- **The decay of `L₋φ`** [BDS82, 31.3, p. 254, the case `α = β = 0`]: for `φ` continuous with
support in `|t| ≥ R`, `‖L₋φ(x)‖ ≤ C e^{−R |x₀|}` for `x₀ ≤ 0`. -/
theorem exists_norm_cliffordLaplaceLower_le {u : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hu : Continuous u) (huc : HasCompactSupport u) {R : ℝ}
    (hR : ∀ t, u t ≠ 0 → R ≤ √(∑ i, t i ^ 2)) :
    ∃ C, ∀ p : ℝ × EuclideanPoint n, p.1 ≤ 0 →
      ‖𝔈 (cliffordLaplaceLower u p)‖ ≤ C * Real.exp (R * p.1) := by
  set BE := (1 / 2) * (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n +
    n * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) * (n *
      (‖𝔈 1‖ * (‖cliffordMulCoord n‖ * cliffordExpFactorBound n) ^ n)))
  have hM := norm_nonneg (cliffordMulCoord n)
  have hc := cliffordExpFactorBound_nonneg (n := n)
  refine ⟨‖cliffordMulCoord n‖ * BE * ∫ t, ‖u t‖, fun p hp => ?_⟩
  rw [cliffordLaplaceLower, LinearEquiv.apply_symm_apply]
  exact norm_integral_cliffordMulCoord_le hu huc fun t h0 =>
    (norm_cliffordExpLower_le t p).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (by nlinarith [hR t h0])) (by positivity))

end CliffordAnalysis
