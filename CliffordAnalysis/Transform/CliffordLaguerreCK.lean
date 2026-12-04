/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordLaguerreWavelet
public import CliffordAnalysis.CKSmooth.NormalNeighbourhood
public import CliffordAnalysis.AnalyticFunctional.SphereAnalyticRestriction

/-!
# The CK extensions of the Clifford–Laguerre seeds, and the `Spin(m)`-covariance of the CWT

[BDeSS04, §3]: `F(x) = e^{−|x|}|x|^α P⁺` and `G(x) = e^{−|x|}|x|^α P⁻` are real-analytic on `ℝᵐ ∖ {0}`,
so they have CK extensions on an `x₀`-normal neighbourhood of `ℝᵐ ∖ {0}`, given near `x₀ = 0` by

`F*(x₀, x) = ∑ₖ x₀ᵏ/k! (−∂)ᵏ F(x) = e^{−|x|} ∑ₖ x₀ᵏ/k! |x|^{α−2k} (L^{+,+}_{k,m,α}(x) P⁺ + L^{+,−}_{k,m,α}(x) P⁻)`

and the same for `G*`.  The library's CK extension is for `ℝ_{0,m}`-valued functions, so it is taken
of the real and imaginary parts `F₁ = ½ e^{−r} r^α` and `F₂ = ½ e^{−r} r^{α−1} x` of `F = F₁ + iF₂`
(`laguerreSeedRe`, `laguerreSeedIm`; `G = F₁ − iF₂`), and `F* = F₁* + iF₂*`, `G* = F₁* − iF₂*` in `ℂ_m`.

[BDeSS04, §5]: with `L(s′)F(a, b, s) = s′ F(a, s̄′bs′, s̄′s)` on transforms and `L(s′)f(x) = s′ f(s̄′xs′)` on
signals, `L(s′) T f = T(L(s′) f)` for the transform `T` of any mother wavelet (correct as printed).

## Main results

* `analyticAt_euclideanNorm_rpow` — `|x|^β` is real-analytic off the origin, through `exp(β/2 · log |x|²)`;
* `exists_laguerre_ckExtension` — the CK extensions `F₁*`, `F₂*` on an `x₀`-normal neighbourhood;
* `hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd` — a CK extension is
  `∑ₖ x₀ᵏ/k! (−∂)ᵏ f` near `x₀ = 0` ([BDeSS04, §2, p. 5]), from the analyticity in `x₀` and
  `∂₀ᵏ = (−D)ᵏ` on monogenic functions;
* `iterate_neg_smoothDirac_laguerreSeed_pos`, `…_neg` — `(−∂)ᵏ F₁ ± i (−∂)ᵏ F₂ = e^{−r} r^{α−2k} L_k`, through
  `diracC_cliffordC_comp`, the Dirac operator of `ℂ_m` on `ℝ_{0,m}`-valued functions;
* `exists_laguerre_ckExtension_series` — the paper's series of `F*` and `G*`;
* `spinTransformRep_cliffordSpinWaveletTransform`, `spinTransformRep_laguerre` — the commutation relation.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "Spin" => spinGroup (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Real analyticity off the origin -/

/-- `|x|^β` is real-analytic off the origin. -/
theorem analyticAt_euclideanNorm_rpow {n : ℕ} (β : ℝ) {y : EuclideanPoint n} (hy : y ≠ 0) :
    AnalyticAt ℝ (fun x : EuclideanPoint n => euclideanNorm x ^ β) y := by
  have hpos : 0 < euclideanNormSq y :=
    (euclideanNormSq_nonneg y).lt_of_ne (euclideanNormSq_ne_zero hy).symm
  have h1 : AnalyticAt ℝ (fun x : EuclideanPoint n => Real.log (euclideanNormSq x)) y := by
    have := (analyticAt_log hpos).comp (analyticAt_euclideanNormSq y)
    exact this
  have hA : AnalyticAt ℝ (fun x : EuclideanPoint n => Real.exp (Real.log (euclideanNormSq x) * (β / 2))) y := by
    have := (h1.mul (analyticAt_const (v := β / 2))).rexp
    exact this
  refine hA.congr ?_
  filter_upwards [(analyticAt_euclideanNormSq y).continuousAt.eventually (lt_mem_nhds hpos)] with x hx
  rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_mul hx.le, Real.rpow_def_of_pos hx]
  ring_nf

/-- `|x|` is real-analytic off the origin. -/
theorem analyticAt_euclideanNorm {n : ℕ} {y : EuclideanPoint n} (hy : y ≠ 0) :
    AnalyticAt ℝ (fun x : EuclideanPoint n => euclideanNorm x) y := by
  simpa using analyticAt_euclideanNorm_rpow 1 hy

/-- `e^{−|x|} |x|^β` is real-analytic off the origin. -/
theorem analyticAt_exp_neg_euclideanNorm_mul_rpow {n : ℕ} (β : ℝ) {y : EuclideanPoint n} (hy : y ≠ 0) :
    AnalyticAt ℝ (fun x : EuclideanPoint n => Real.exp (-euclideanNorm x) * euclideanNorm x ^ β) y :=
  (analyticAt_euclideanNorm hy).neg.rexp.mul (analyticAt_euclideanNorm_rpow β hy)

/-! ## The real and imaginary parts of `F` and `G` -/

variable (m) in
/-- **The real part** `F₁(x) = ½ e^{−|x|} |x|^α` of `F = e^{−|x|}|x|^α P⁺` and of `G = e^{−|x|}|x|^α P⁻`
[BDeSS04, §3, p. 6]. -/
def laguerreSeedRe (α : ℝ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (Real.exp (-euclideanNorm x) * euclideanNorm x ^ α / 2) • 1

variable (m) in
/-- **The imaginary part** `F₂(x) = ½ e^{−|x|} |x|^{α−1} x` of `F = e^{−|x|}|x|^α P⁺`; `G` has `−F₂`
[BDeSS04, §3, p. 6]. -/
def laguerreSeedIm (α : ℝ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (Real.exp (-euclideanNorm x) * euclideanNorm x ^ (α - 1) / 2) • ιₘ x

/-- `F₁` is real-analytic off the origin, in coordinates. -/
theorem analyticAt_laguerreSeedRe (α : ℝ) {y : EuclideanPoint m} (hy : y ≠ 0) :
    AnalyticAt ℝ (fun x => 𝔈 (laguerreSeedRe m α x)) y := by
  simp only [laguerreSeedRe, map_smul]
  exact ((analyticAt_exp_neg_euclideanNorm_mul_rpow α hy).div_const).smul analyticAt_const

/-- `F₂` is real-analytic off the origin, in coordinates. -/
theorem analyticAt_laguerreSeedIm (α : ℝ) {y : EuclideanPoint m} (hy : y ≠ 0) :
    AnalyticAt ℝ (fun x => 𝔈 (laguerreSeedIm m α x)) y := by
  simp only [laguerreSeedIm, map_smul]
  have hι : AnalyticAt ℝ (fun x : EuclideanPoint m => 𝔈 (ιₘ x)) y := by
    have := (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ιₘ)).analyticAt y
    exact this
  exact ((analyticAt_exp_neg_euclideanNorm_mul_rpow (α - 1) hy).div_const).smul hι

/-- `F₁` is smooth off the origin. -/
theorem cliffordSmoothOn_laguerreSeedRe (α : ℝ) :
    CliffordSmoothOn (laguerreSeedRe m α) {x | x ≠ 0} :=
  fun _ hy => (analyticAt_laguerreSeedRe α hy).contDiffAt.contDiffWithinAt

/-- `F₂` is smooth off the origin. -/
theorem cliffordSmoothOn_laguerreSeedIm (α : ℝ) :
    CliffordSmoothOn (laguerreSeedIm m α) {x | x ≠ 0} :=
  fun _ hy => (analyticAt_laguerreSeedIm α hy).contDiffAt.contDiffWithinAt

/-! ## The CK extensions -/

/-- **The CK extensions of `F` and `G`** [BDeSS04, §3, pp. 6–7], `m ≥ 1`: on an `x₀`-normal
neighbourhood `U` of `ℝᵐ ∖ {0}` there are monogenic `F₁*`, `F₂*` extending the real and imaginary parts
`F₁ = ½ e^{−r} r^α` and `F₂ = ½ e^{−r} r^{α−1} x` of `F = e^{−|x|}|x|^α P⁺`; then `F* = F₁* + i F₂*` and
`G* = F₁* − i F₂*`. -/
theorem exists_laguerre_ckExtension (hm : m ≠ 0) (α : ℝ) :
    ∃ U, IsX0NormalNhd {x : EuclideanPoint m | x ≠ 0} U ∧
      ∃ F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
        SmoothCKMonogenicOnNhd F₁ U ∧ SmoothCKMonogenicOnNhd F₂ U ∧
        ∀ x : EuclideanPoint m, x ≠ 0 →
          F₁ (0, x) = (Real.exp (-euclideanNorm x) * euclideanNorm x ^ α / 2) • 1 ∧
          F₂ (0, x) = (Real.exp (-euclideanNorm x) * euclideanNorm x ^ (α - 1) / 2) • ιₘ x := by
  have hΩ : IsOpen {x : EuclideanPoint m | x ≠ 0} := isOpen_ne
  obtain ⟨U₁, hU₁, h₁, F₁, hF₁, hF₁f⟩ := exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hm
    (f := laguerreSeedRe m α) (Ω := {x | x ≠ 0}) fun y hy => hasMultiPowerSeriesAt_of_analyticAt (analyticAt_laguerreSeedRe α hy)
  obtain ⟨U₂, hU₂, h₂, F₂, hF₂, hF₂f⟩ := exists_smoothCKMonogenicOnNhd_eq_of_hasMultiPowerSeriesAt hm
    (f := laguerreSeedIm m α) (Ω := {x | x ≠ 0}) fun y hy => hasMultiPowerSeriesAt_of_analyticAt (analyticAt_laguerreSeedIm α hy)
  obtain ⟨U, hUU, hU⟩ := exists_isX0NormalNhd_subset hΩ (hU₁.inter hU₂) fun x hx => ⟨h₁ x hx, h₂ x hx⟩
  exact ⟨U, hU, F₁, F₂, fun p hp => hF₁ p (hUU hp).1, fun p hp => hF₂ p (hUU hp).2,
    fun x hx => ⟨hF₁f x hx, hF₂f x hx⟩⟩

/-! ## The CK extension as a series in `x₀` -/

section Series

variable {n : ℕ}

/-- The spatial Dirac operator on a slice: `((−D)ʲ F)(t, ·) = (−∂)ʲ (F(t, ·))`. -/
theorem iterate_neg_smoothCKSpatialDirac_apply (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    (j : ℕ) (t : ℝ) (y : EuclideanPoint n) :
    ((fun G q => -smoothCKSpatialDirac G q)^[j] F) (t, y) =
      ((fun g => -smoothDirac g)^[j] (fun z => F (t, z))) y := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    show -smoothDirac (fun z => ((fun G q => -smoothCKSpatialDirac G q)^[j] F) (t, z)) y = _
    rw [show (fun z => ((fun G q => -smoothCKSpatialDirac G q)^[j] F) (t, z)) =
      (fun g => -smoothDirac g)^[j] (fun z => F (t, z)) from funext ih]
    rfl

/-- `(−∂)ʲ` is local on open sets. -/
theorem eqOn_iterate_neg_smoothDirac {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (h : EqOn f g Ω) (j : ℕ) :
    EqOn ((fun g => -smoothDirac g)^[j] f) ((fun g => -smoothDirac g)^[j] g) Ω := by
  induction j with
  | zero => exact h
  | succ j ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg Neg.neg (smoothDirac_eqOn_of_eqOn hΩ ih hy)

/-- **A CK extension is the series `∑ₖ x₀ᵏ/k! (−∂)ᵏ f`** near `x₀ = 0` [BDeSS04, §2, p. 5], `n ≥ 1`: for `F`
monogenic on an open `U`, equal to `f` on `{0} × Ω`, `Ω` open, and `x ∈ Ω`, for small `|t|`
`F(t, x) = ∑ₖ tᵏ/k! (−∂)ᵏ f(x)`, in coordinates. -/
theorem hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd (hn : n ≠ 0)
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : SmoothCKMonogenicOnNhd F U) {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : ∀ y ∈ Ω, F (0, y) = f y)
    {x : EuclideanPoint n} (hx : x ∈ Ω) (hxU : ((0 : ℝ), x) ∈ U) :
    ∃ r > 0, ∀ t : ℝ, |t| < r →
      HasSum (fun k => (t ^ k / k.factorial) •
          euclideanCliffordCoordinateEquiv n ((fun g => -smoothDirac g)^[k] f x))
        (euclideanCliffordCoordinateEquiv n (F (t, x))) := by
  set g : ℝ → EuclideanCliffordCoordinates n := fun t => ckCoordinates F (t, x)
  have hg : AnalyticAt ℝ g 0 := by
    have h1 : AnalyticAt ℝ (fun t : ℝ => (t, x)) 0 := analyticAt_id.prod analyticAt_const
    have h2 : AnalyticAt ℝ (ckCoordinates F) ((fun t : ℝ => (t, x)) 0) :=
      analyticOnNhd_ckCoordinates (by omega) hU hF ((0 : ℝ), x) hxU
    exact h2.comp_of_eq h1 rfl
  obtain ⟨p, R, hp⟩ := hg
  obtain ⟨r, hr0, hrR⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < R := by
    obtain ⟨r, -, hr0, hrR⟩ := ENNReal.lt_iff_exists_real_btwn.1 hp.r_pos
    exact ⟨r, ENNReal.ofReal_pos.1 hr0, hrR⟩
  -- the iterated derivatives of `g` are the coordinates of `∂₀ʲ F`
  have hS : IsOpen {t : ℝ | (t, x) ∈ U} := hU.preimage (continuous_id.prodMk continuous_const)
  have hderiv : ∀ j, ∀ t ∈ {t : ℝ | (t, x) ∈ U},
      iteratedDeriv j g t = ckCoordinates (smoothCKTimeDerivative^[j] F) (t, x) := by
    intro j
    induction j with
    | zero => intro t _; rfl
    | succ j ih =>
      intro t ht
      have hev : iteratedDeriv j g =ᶠ[𝓝 t] fun t => ckCoordinates (smoothCKTimeDerivative^[j] F) (t, x) :=
        eventuallyEq_of_mem (hS.mem_nhds ht) ih
      have hsm := ((hF.iterate_smoothCKTimeDerivative hn hU j) (t, x) ht).1
      have hd : DifferentiableAt ℝ (fun t => ckCoordinates (smoothCKTimeDerivative^[j] F) (t, x)) t :=
        DifferentiableAt.comp (f := fun t : ℝ => (t, x)) t (hsm.differentiableAt (by simp))
          ((differentiableAt_id).prodMk (differentiableAt_const x))
      rw [iteratedDeriv_succ, hev.deriv_eq, Function.iterate_succ_apply', deriv_pi
        fun s => (differentiableAt_pi.1 hd) s]
      simp only [ckCoordinates, smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  refine ⟨r, hr0, fun t ht => ?_⟩
  have hmem : t ∈ Metric.eball (0 : ℝ) R := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).2 ht |>.trans hrR
  have hs := hp.hasSum_iteratedFDeriv hmem
  rw [zero_add] at hs
  convert hs using 1
  · funext k
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hderiv k 0 hxU, smul_smul]
    simp only [ckCoordinates]
    rw [eqOn_iterate_smoothCKTimeDerivative hn hU hF k hxU, iterate_neg_smoothCKSpatialDirac_apply,
      eqOn_iterate_neg_smoothDirac hΩ (fun y hy => hf y hy) k hx, div_eq_inv_mul]
  · rfl

end Series

/-- **The CK extensions of `F` and `G` as series** [BDeSS04, §3, pp. 6–7], `m ≥ 1`: on an `x₀`-normal
neighbourhood of `ℝᵐ ∖ {0}`, `F₁*` and `F₂*` are near each `(0, x)` the series `∑ₖ x₀ᵏ/k! (−∂)ᵏ F_i(x)`,
in coordinates. -/
theorem exists_laguerre_ckExtension_hasSum (hm : m ≠ 0) (α : ℝ) :
    ∃ U, IsX0NormalNhd {x : EuclideanPoint m | x ≠ 0} U ∧
      ∃ F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
        SmoothCKMonogenicOnNhd F₁ U ∧ SmoothCKMonogenicOnNhd F₂ U ∧
        (∀ x : EuclideanPoint m, x ≠ 0 → F₁ (0, x) = laguerreSeedRe m α x ∧ F₂ (0, x) = laguerreSeedIm m α x) ∧
        ∀ x : EuclideanPoint m, x ≠ 0 → ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun k => (t ^ k / k.factorial) • 𝔈 ((fun g => -smoothDirac g)^[k] (laguerreSeedRe m α) x))
              (𝔈 (F₁ (t, x))) ∧
            HasSum (fun k => (t ^ k / k.factorial) • 𝔈 ((fun g => -smoothDirac g)^[k] (laguerreSeedIm m α) x))
              (𝔈 (F₂ (t, x))) := by
  obtain ⟨U, hU, F₁, F₂, hF₁, hF₂, h0⟩ := exists_laguerre_ckExtension hm α
  refine ⟨U, hU, F₁, F₂, hF₁, hF₂, h0, fun x hx => ?_⟩
  obtain ⟨r₁, hr₁, h₁⟩ := hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU.1 hF₁ isOpen_ne
    (fun y hy => (h0 y hy).1) hx (hU.2.1 x hx)
  obtain ⟨r₂, hr₂, h₂⟩ := hasSum_iterate_neg_smoothDirac_of_smoothCKMonogenicOnNhd hm hU.1 hF₂ isOpen_ne
    (fun y hy => (h0 y hy).2) hx (hU.2.1 x hx)
  exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun t ht =>
    ⟨h₁ t (ht.trans_le (min_le_left _ _)), h₂ t (ht.trans_le (min_le_right _ _))⟩⟩

/-! ## From `ℝ_{0,m}` to `ℂ_m` -/

/-- `y ↦ f(y)` in `ℂ_m` is differentiable where the coordinates of `f` are. -/
theorem differentiableAt_cliffordC_comp {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : E}
    (hf : DifferentiableAt ℝ (fun z => 𝔈 (f z)) (WithLp.ofLp x)) :
    DifferentiableAt ℝ (fun y : E => cliffordC m (f (WithLp.ofLp y))) x := by
  have := (cliffordCoordsC m).differentiableAt.comp x (hf.comp x (euclideanSpaceEquiv m).differentiableAt)
  exact this

/-- **The Dirac operator of `ℂ_m`-valued functions extends that of `ℝ_{0,m}`-valued ones**:
`∂(f ∘ ofLp) = (∂f) ∘ ofLp` in `ℂ_m`. -/
theorem diracC_cliffordC_comp {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : E}
    (hf : DifferentiableAt ℝ (fun z => 𝔈 (f z)) (WithLp.ofLp x)) :
    diracC m (fun y : E => cliffordC m (f (WithLp.ofLp y))) x = cliffordC m (smoothDirac f (WithLp.ofLp x)) := by
  have hF : HasFDerivAt (fun y : E => cliffordC m (f (WithLp.ofLp y)))
      ((cliffordCoordsC m).comp ((fderiv ℝ (fun z => 𝔈 (f z)) (WithLp.ofLp x)).comp
        (euclideanSpaceEquiv m : E →L[ℝ] EuclideanPoint m))) x :=
    (cliffordCoordsC m).hasFDerivAt.comp x (hf.hasFDerivAt.comp x (euclideanSpaceEquiv m).hasFDerivAt)
  rw [diracC, hF.fderiv, smoothDirac, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smoothPartial_eq_fderiv j hf, smul_eq_mul, ← cliffordMulC_cliffordC, ← cliffordCoordsC_coords,
    LinearEquiv.apply_symm_apply]
  rfl

/-- `∂(g₁ + c g₂) = ∂g₁ + c ∂g₂` for `g₁`, `g₂` differentiable at `x`, `c ∈ ℂ`. -/
theorem diracC_add_smul {g₁ g₂ : E → V} {x : E} (h₁ : DifferentiableAt ℝ g₁ x) (h₂ : DifferentiableAt ℝ g₂ x)
    (c : ℂ) : diracC m (fun y => g₁ y + c • g₂ y) x = diracC m g₁ x + c • diracC m g₂ x := by
  have hD : HasFDerivAt (fun y => g₁ y + c • g₂ y) (fderiv ℝ g₁ x + c • fderiv ℝ g₂ x) x :=
    h₁.hasFDerivAt.add (h₂.hasFDerivAt.const_smul c)
  simp only [diracC]
  rw [hD.fderiv]
  simp only [add_apply, smul_apply, map_add, map_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

/-- `(−∂)ᵏ` preserves smoothness on an open set. -/
theorem CliffordSmoothOn.iterate_neg_smoothDirac {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) (k : ℕ) :
    CliffordSmoothOn ((fun g => -CliffordAnalysis.smoothDirac g)^[k] f) Ω := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := ih.smoothDirac hΩ
    have e : cliffordCoordinates (-CliffordAnalysis.smoothDirac ((fun g => -CliffordAnalysis.smoothDirac g)^[k] f)) =
        -cliffordCoordinates (CliffordAnalysis.smoothDirac ((fun g => -CliffordAnalysis.smoothDirac g)^[k] f)) :=
      funext fun y => by simp [cliffordCoordinates_apply]
    unfold CliffordSmoothOn
    rw [e]
    exact ContDiffOn.neg h

/-- **`(−∂)ᵏ` in `ℂ_m` and in `ℝ_{0,m}`**: for `f₁`, `f₂` smooth on an open `Ω` and `c ∈ ℂ`,
`(−∂)ᵏ(f₁ + c f₂) = (−∂)ᵏ f₁ + c (−∂)ᵏ f₂` on `Ω`, the left side in `ℂ_m`. -/
theorem eqOn_iterate_neg_diracC_cliffordC {f₁ f₂ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (h₁ : CliffordSmoothOn f₁ Ω) (h₂ : CliffordSmoothOn f₂ Ω)
    (c : ℂ) (k : ℕ) :
    EqOn ((fun g => -diracC m g)^[k] (fun y : E => cliffordC m (f₁ (WithLp.ofLp y)) + c • cliffordC m (f₂ (WithLp.ofLp y))))
      (fun y => cliffordC m ((fun g => -smoothDirac g)^[k] f₁ (WithLp.ofLp y)) +
        c • cliffordC m ((fun g => -smoothDirac g)^[k] f₂ (WithLp.ofLp y)))
      (WithLp.ofLp ⁻¹' Ω) := by
  have hΩ' : IsOpen (WithLp.ofLp ⁻¹' Ω : Set E) := hΩ.preimage (euclideanSpaceEquiv m).continuous
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hd : ∀ {g : EuclideanPoint m → EuclideanCliffordAlgebra m}, CliffordSmoothOn g Ω →
        DifferentiableAt ℝ (fun z => 𝔈 (g z)) (WithLp.ofLp y) := fun hg =>
      (hg.cliffordContDiffOn 1).differentiableAt hΩ hy
    have hs₁ := h₁.iterate_neg_smoothDirac hΩ k
    have hs₂ := h₂.iterate_neg_smoothDirac hΩ k
    show -diracC m _ y = _
    rw [diracC_congr (eventuallyEq_of_mem (hΩ'.mem_nhds hy) ih),
      diracC_add_smul (differentiableAt_cliffordC_comp (hd hs₁)) (differentiableAt_cliffordC_comp (hd hs₂)),
      diracC_cliffordC_comp (hd hs₁), diracC_cliffordC_comp (hd hs₂)]
    simp only [Pi.neg_apply, map_neg, smul_neg, neg_add]

/-- `F = F₁ + i F₂`: `e^{−|x|}|x|^α P⁺ = ½ e^{−r} r^α + i (½ e^{−r} r^{α−1} x)`. -/
theorem laguerreSeedC_pos_eq (α : ℝ) (y : E) :
    laguerreSeedC m α (1, 0) y =
      cliffordC m (laguerreSeedRe m α (WithLp.ofLp y)) + Complex.I • cliffordC m (laguerreSeedIm m α (WithLp.ofLp y)) := by
  have hn : euclideanNorm (WithLp.ofLp y) = ‖y‖ := euclideanNorm_euclideanSpaceEquiv y
  have hv : euclideanVec (‖y‖⁻¹ • y) = ‖y‖⁻¹ • ιₘ (WithLp.ofLp y) := by
    rw [euclideanVec, WithLp.ofLp_smul, map_smul]
  rw [laguerreSeedC_pos, heavisidePos, heavisideC, hv, laguerreSeedRe, laguerreSeedIm, hn, map_smul, map_smul,
    map_smul]
  simp only [← Complex.coe_smul, smul_smul, smul_add]
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [WithLp.ofLp_zero, map_zero, smul_zero, add_zero]
    congr 1
    push_cast
    ring
  · rw [Real.rpow_sub_one (norm_ne_zero_iff.2 hy)]
    congr 1 <;> congr 1 <;> push_cast <;> ring

/-- `G = F₁ − i F₂`: `e^{−|x|}|x|^α P⁻ = ½ e^{−r} r^α − i (½ e^{−r} r^{α−1} x)`. -/
theorem laguerreSeedC_neg_eq (α : ℝ) (y : E) :
    laguerreSeedC m α (0, 1) y =
      cliffordC m (laguerreSeedRe m α (WithLp.ofLp y)) + (-Complex.I) • cliffordC m (laguerreSeedIm m α (WithLp.ofLp y)) := by
  have hn : euclideanNorm (WithLp.ofLp y) = ‖y‖ := euclideanNorm_euclideanSpaceEquiv y
  have hv : euclideanVec (‖y‖⁻¹ • y) = ‖y‖⁻¹ • ιₘ (WithLp.ofLp y) := by
    rw [euclideanVec, WithLp.ofLp_smul, map_smul]
  rw [laguerreSeedC_neg, heavisideNeg, heavisideC, hv, laguerreSeedRe, laguerreSeedIm, hn, map_smul, map_smul,
    map_smul]
  simp only [← Complex.coe_smul, smul_smul, smul_add]
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [WithLp.ofLp_zero, map_zero, smul_zero, add_zero]
    congr 1
    push_cast
    ring
  · rw [Real.rpow_sub_one (norm_ne_zero_iff.2 hy)]
    congr 1 <;> congr 1 <;> push_cast <;> ring

/-- **The coefficients of `F*`** [BDeSS04, §3, p. 6]: for `x ≠ 0`,
`(−∂)ᵏ F₁(x) + i (−∂)ᵏ F₂(x) = e^{−r} r^{α−2k} (L^{+,+}_{k,m,α}(x) P⁺ + L^{+,−}_{k,m,α}(x) P⁻)`. -/
theorem iterate_neg_smoothDirac_laguerreSeed_pos (α : ℝ) (k : ℕ) {x : E} (hx : x ≠ 0) :
    cliffordC m ((fun g => -smoothDirac g)^[k] (laguerreSeedRe m α) (WithLp.ofLp x)) +
        Complex.I • cliffordC m ((fun g => -smoothDirac g)^[k] (laguerreSeedIm m α) (WithLp.ofLp x)) =
      ((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) • laguerreCombC m α k x := by
  have hx' : x ∈ (WithLp.ofLp ⁻¹' {z : EuclideanPoint m | z ≠ 0} : Set E) := by
    simpa using hx
  have h := eqOn_iterate_neg_diracC_cliffordC isOpen_ne (cliffordSmoothOn_laguerreSeedRe α)
    (cliffordSmoothOn_laguerreSeedIm α) Complex.I k hx'
  simp only at h
  rw [← h, show (fun y : E => cliffordC m (laguerreSeedRe m α (WithLp.ofLp y)) +
      Complex.I • cliffordC m (laguerreSeedIm m α (WithLp.ofLp y))) = laguerreSeedC m α (1, 0) from
      funext fun y => (laguerreSeedC_pos_eq α y).symm,
    iterate_neg_diracC_laguerreSeedC α _ k hx, axialFunC, laguerreCombC_eq_axialC α k hx, axialC_smul]
  rfl

/-- **The coefficients of `G*`** [BDeSS04, §3, p. 6]: for `x ≠ 0`,
`(−∂)ᵏ F₁(x) − i (−∂)ᵏ F₂(x) = e^{−r} r^{α−2k} (L^{−,+}_{k,m,α}(x) P⁺ + L^{−,−}_{k,m,α}(x) P⁻)`. -/
theorem iterate_neg_smoothDirac_laguerreSeed_neg (α : ℝ) (k : ℕ) {x : E} (hx : x ≠ 0) :
    cliffordC m ((fun g => -smoothDirac g)^[k] (laguerreSeedRe m α) (WithLp.ofLp x)) -
        Complex.I • cliffordC m ((fun g => -smoothDirac g)^[k] (laguerreSeedIm m α) (WithLp.ofLp x)) =
      ((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) • laguerreCombNegC m α k x := by
  have hx' : x ∈ (WithLp.ofLp ⁻¹' {z : EuclideanPoint m | z ≠ 0} : Set E) := by
    simpa using hx
  have h := eqOn_iterate_neg_diracC_cliffordC isOpen_ne (cliffordSmoothOn_laguerreSeedRe α)
    (cliffordSmoothOn_laguerreSeedIm α) (-Complex.I) k hx'
  simp only at h
  rw [sub_eq_add_neg, ← neg_smul, ← h, show (fun y : E => cliffordC m (laguerreSeedRe m α (WithLp.ofLp y)) +
      (-Complex.I) • cliffordC m (laguerreSeedIm m α (WithLp.ofLp y))) = laguerreSeedC m α (0, 1) from
      funext fun y => (laguerreSeedC_neg_eq α y).symm,
    iterate_neg_diracC_laguerreSeedC α _ k hx, axialFunC, laguerreCombNegC_eq_axialC α k hx, axialC_smul]
  rfl

/-! ## The series of `F*` and `G*` -/

/-- **The CK extensions `F*` and `G*` and their series** [BDeSS04, §3, pp. 6–7], `m ≥ 1`: on an
`x₀`-normal neighbourhood of `ℝᵐ ∖ {0}` there are monogenic `F₁*`, `F₂*` extending `F₁ = ½ e^{−r} r^α` and
`F₂ = ½ e^{−r} r^{α−1} x`, and near each `(0, x)`, `x ≠ 0`, `F* = F₁* + i F₂*` and `G* = F₁* − i F₂*` are

`F*(x₀, x) = e^{−|x|} ∑ₖ x₀ᵏ/k! |x|^{α−2k} (L^{+,+}_{k,m,α}(x) P⁺ + L^{+,−}_{k,m,α}(x) P⁻)`,
`G*(x₀, x) = e^{−|x|} ∑ₖ x₀ᵏ/k! |x|^{α−2k} (L^{−,+}_{k,m,α}(x) P⁺ + L^{−,−}_{k,m,α}(x) P⁻)`,

the paper's displays, in `ℂ_m`. -/
theorem exists_laguerre_ckExtension_series (hm : m ≠ 0) (α : ℝ) :
    ∃ U, IsX0NormalNhd {x : EuclideanPoint m | x ≠ 0} U ∧
      ∃ F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m,
        SmoothCKMonogenicOnNhd F₁ U ∧ SmoothCKMonogenicOnNhd F₂ U ∧
        (∀ x : EuclideanPoint m, x ≠ 0 → F₁ (0, x) = laguerreSeedRe m α x ∧ F₂ (0, x) = laguerreSeedIm m α x) ∧
        ∀ x : E, x ≠ 0 → ∃ r > 0, ∀ t : ℝ, |t| < r →
          HasSum (fun k : ℕ => (t ^ k / k.factorial) •
              (((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) • laguerreCombC m α k x))
            (cliffordC m (F₁ (t, WithLp.ofLp x)) + Complex.I • cliffordC m (F₂ (t, WithLp.ofLp x))) ∧
          HasSum (fun k : ℕ => (t ^ k / k.factorial) •
              (((Real.exp (-‖x‖) * ‖x‖ ^ (α - 2 * k) : ℝ) : ℂ) • laguerreCombNegC m α k x))
            (cliffordC m (F₁ (t, WithLp.ofLp x)) - Complex.I • cliffordC m (F₂ (t, WithLp.ofLp x))) := by
  obtain ⟨U, hU, F₁, F₂, hF₁, hF₂, h0, hS⟩ := exists_laguerre_ckExtension_hasSum hm α
  refine ⟨U, hU, F₁, F₂, hF₁, hF₂, h0, fun x hx => ?_⟩
  have hx' : WithLp.ofLp x ≠ 0 := by simpa using hx
  obtain ⟨r, hr, h⟩ := hS (WithLp.ofLp x) hx'
  refine ⟨r, hr, fun t ht => ?_⟩
  obtain ⟨h₁, h₂⟩ := h t ht
  have h₁' := h₁.mapL (cliffordCoordsC m)
  have h₂' := (h₂.mapL (cliffordCoordsC m)).const_smul Complex.I
  simp only [map_smul, cliffordCoordsC_coords] at h₁' h₂'
  refine ⟨?_, ?_⟩
  · convert h₁'.add h₂' using 1
    funext k
    rw [← iterate_neg_smoothDirac_laguerreSeed_pos α k hx, smul_add, smul_comm Complex.I]
  · convert h₁'.sub h₂' using 1
    funext k
    rw [← iterate_neg_smoothDirac_laguerreSeed_neg α k hx, smul_sub, smul_comm Complex.I]

/-! ## The representation of `Spin(m)` and the commutation relation -/

variable (m) in
/-- **The representation `L(s′)` on signals** of [BDeSS04, §5, p. 12]: `L(s′)f(x) = s′ f(s̄′ x s′)`. -/
def spinSignalRep (s' : Spin) (f : E → V) (x : E) : V :=
  cliffordMulC (s' : EuclideanCliffordAlgebra m) (f ((spinSandwich s').symm x))

variable (m) in
/-- **The representation `L(s′)` on transforms** of [BDeSS04, §5, p. 12]:
`L(s′)F(a, b, s) = s′ F(a, s̄′ b s′, s̄′ s)`. -/
def spinTransformRep (s' : Spin) (F : ℝ → E → Spin → V) (a : ℝ) (b : E) (s : Spin) : V :=
  cliffordMulC (s' : EuclideanCliffordAlgebra m) (F a ((spinSandwich s').symm b) (star s' * s))

/-- The pointwise identity behind the commutation relation:
`s′ (ψ^{a, s̄′bs′, s̄′s}(x))† w = (ψ^{a,b,s}(s′xs̄′))† (s′ w)`. -/
theorem cliffordMulC_cliffordPairingC_cliffordSpinWaveletFamily (ψ : E → V) (a : ℝ) (b : E) (s s' : Spin)
    (x : E) (w : V) :
    cliffordMulC (s' : EuclideanCliffordAlgebra m)
        (cliffordPairingC m (cliffordSpinWaveletFamily ψ a ((spinSandwich s').symm b) (star s' * s) x) w) =
      cliffordPairingC m (cliffordSpinWaveletFamily ψ a b s (spinSandwich s' x))
        (cliffordMulC (s' : EuclideanCliffordAlgebra m) w) := by
  have h1 := spinGroup.mul_star_self_of_mem s'.2
  have harg : (spinSandwich (star s' * s)).symm (x - (spinSandwich s').symm b) =
      (spinSandwich s).symm (spinSandwich s' x - b) := by
    rw [← spinSandwich_star_apply, ← spinSandwich_star_apply, ← spinSandwich_star_apply, star_mul, star_star,
      spinSandwich_mul, map_sub, map_sub, ← spinSandwich_mul s' (star s'), spinGroup.mul_star_self, spinSandwich_one]
    exact (map_sub _ _ _).symm
  rw [cliffordSpinWaveletFamily_apply, cliffordSpinWaveletFamily_apply, harg]
  set v := ψ (a⁻¹ • (spinSandwich s).symm (spinSandwich s' x - b))
  rw [← Complex.coe_smul, ← Complex.coe_smul, cliffordPairingC_smul_left, cliffordPairingC_smul_left, map_smul]
  congr 1
  rw [cliffordPairingC_apply, cliffordPairingC_apply, cliffordSpinConj_mul, cliffordDagger_cliffordSpinConj,
    cliffordDagger_cliffordSpinConj, cliffordSpinConj_eq_cliffordCoordMul (star s'),
    ← cliffordCoordMul_cliffordC_left, ← cliffordCoordMul_cliffordC_left, spinGroup.coe_star, star_star]
  simp only [cliffordCoordMul_assoc]
  rw [← cliffordCoordMul_assoc (cliffordC m _) (cliffordC m _), cliffordCoordMul_cliffordC, h1,
    cliffordCoordMul_cliffordC_one_left]

/-- **The commutation relation** of [BDeSS04, §5, p. 12], for any mother wavelet `ψ` and any signal `f`:
`L(s′) T f = T(L(s′) f)`, with `L(s′)F(a, b, s) = s′ F(a, s̄′ b s′, s̄′ s)` and `L(s′)f(x) = s′ f(s̄′ x s′)`. -/
theorem spinTransformRep_cliffordSpinWaveletTransform (ψ f : E → V) (s' : Spin) (a : ℝ) (b : E) (s : Spin) :
    spinTransformRep m s' (cliffordSpinWaveletTransform ψ f) a b s =
      cliffordSpinWaveletTransform ψ (spinSignalRep m s' f) a b s := by
  have h1 := spinGroup.mul_star_self_of_mem s'.2
  have h2 := spinGroup.star_mul_self_of_mem s'.2
  have hmp := (spinSandwich s').measurePreserving
  have h := MeasurePreserving.integral_comp' (f := (spinSandwich s').toHomeomorph.toMeasurableEquiv) hmp
    (fun y => cliffordPairingC m (cliffordSpinWaveletFamily ψ a b s y) (spinSignalRep m s' f y))
  simp only [Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph] at h
  rw [spinTransformRep, cliffordSpinWaveletTransform_eq, cliffordSpinWaveletTransform_eq, ← h,
    show cliffordMulC (s' : EuclideanCliffordAlgebra m) = (cliffordMulCEquiv h1 h2 : V →L[ℂ] V) from rfl,
    ContinuousLinearEquiv.coe_coe, ← ContinuousLinearEquiv.integral_comp_comm]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [spinSignalRep, LinearIsometryEquiv.symm_apply_apply]
  exact cliffordMulC_cliffordPairingC_cliffordSpinWaveletFamily ψ a b s s' x (f x)

/-- **The commutation relation for the Clifford–Laguerre CWT** [BDeSS04, §5, p. 12]:
`L(s′) T_{l,m,α} f = T_{l,m,α}(L(s′) f)`. -/
theorem spinTransformRep_laguerre (l : ℕ) (α : ℝ) (f : E → V) (s' : Spin) (a : ℝ) (b : E) (s : Spin) :
    spinTransformRep m s' (cliffordSpinWaveletTransform (laguerreWaveletC m l α) f) a b s =
      cliffordSpinWaveletTransform (laguerreWaveletC m l α) (spinSignalRep m s' f) a b s :=
  spinTransformRep_cliffordSpinWaveletTransform _ f s' a b s

end CliffordAnalysis
