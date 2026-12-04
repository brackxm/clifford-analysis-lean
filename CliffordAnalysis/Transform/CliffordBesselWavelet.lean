/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordBesselFourier

/-!
# The basic Clifford–Bessel wavelets

[BS02, §§5, 7]: with the primitive wavelet `φ` of `Transform/CliffordBesselPrimitive.lean`, for
`α > 1` the **basic Clifford–Bessel wavelet** is `ψ_α(x) = ∫₁^α φ(λx) dλ` (`besselWavelet`), and
`Ψ_α = ½(ψ̄_α + ψ_α) = ∫₁^α A(λr) dλ`, `Ψ̃_α = ½(ψ̄_α − ψ_α) = ω ∫₁^α A′(λr) dλ`
(`besselWaveletScalar`, `besselWaveletVector`); Clifford-valued interval integrals are taken
coordinatewise (`cliffordIntervalIntegral`).

## Main results

* `smoothDirac_cliffordIntervalIntegral`, `smoothCKTimeDerivative_cliffordIntervalIntegral`,
  `smoothCKMonogenic_cliffordIntervalIntegral` — the Dirac operator, the `x₀`-derivative and CK
  monogenicity under the integral sign, for jointly smooth integrands.
* `besselWavelet_eq_besselJ`, `besselWavelet_eq_besselJ_subst` — the Bessel forms of
  `ψ_α`; `not_forall_besselWavelet_eq_printed` — the printed exponent `t^{−m/2−1}` fails.
* `smoothCKMonogenic_besselWaveletCK` — **the CK extension** `∫₁^α e^{λx₀} φ(λx) dλ` of `ψ_α`, and of
  `ψ̄_α`, `Ψ_α`, `Ψ̃_α`; `smoothCKDirac_exp_smul_besselWavelet_ne_zero` — `e^{x₀}ψ_α(x)` is not
  monogenic for `α ≠ 1`.
* `besselWaveletScalar_eq`, `besselWaveletVector_eq` — `Ψ_α` is real and `Ψ̃_α` vector valued.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory SchwartzMap FourierTransform
open scoped RealInnerProductSpace ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## Clifford-valued interval integrals -/

variable (m) in
/-- `∫_a^b F(λ) dλ` of a Clifford-valued function, taken coordinatewise. -/
def cliffordIntervalIntegral (a b : ℝ) (F : ℝ → EuclideanCliffordAlgebra m) : EuclideanCliffordAlgebra m :=
  (𝔈).symm (∫ t in a..b, 𝔈 (F t))

theorem coords_cliffordIntervalIntegral (a b : ℝ) (F : ℝ → EuclideanCliffordAlgebra m) :
    𝔈 (cliffordIntervalIntegral m a b F) = ∫ t in a..b, 𝔈 (F t) := by
  rw [cliffordIntervalIntegral, LinearEquiv.apply_symm_apply]

/-- A real-linear map of `ℝ_{0,m}` commutes with the integral. -/
theorem linearMap_cliffordIntervalIntegral (L : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    {a b : ℝ} {F : ℝ → EuclideanCliffordAlgebra m} (hF : IntervalIntegrable (fun t => 𝔈 (F t)) volume a b) :
    L (cliffordIntervalIntegral m a b F) = cliffordIntervalIntegral m a b fun t => L (F t) := by
  set L' : EuclideanCliffordCoordinates m →L[ℝ] EuclideanCliffordCoordinates m :=
    LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ L ∘ₗ (𝔈).symm.toLinearMap)
  have h := L'.intervalIntegral_comp_comm hF
  apply (𝔈).injective
  rw [coords_cliffordIntervalIntegral]
  have e : ∀ v, L' v = 𝔈 (L ((𝔈).symm v)) := fun v => rfl
  simp only [e, LinearEquiv.symm_apply_apply] at h
  rw [h, ← coords_cliffordIntervalIntegral, LinearEquiv.symm_apply_apply]

/-- The partial derivative of a jointly `C¹` function along the first factor. -/
theorem hasFDerivAt_partial_fst {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Φ : X × Y → Z}
    (hΦ : ContDiff ℝ 1 Φ) (x : X) (y : Y) :
    HasFDerivAt (fun x' => Φ (x', y)) ((fderiv ℝ Φ (x, y)).comp (ContinuousLinearMap.inl ℝ X Y)) x :=
  ((hΦ.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)

/-- **Differentiation under the integral sign**, coordinatewise: for `Φ(x, t)` jointly `C¹`,
`D_x ∫_a^b Φ(x, t) dt = ∫_a^b D_xΦ(x, t) dt`. -/
theorem hasFDerivAt_intervalIntegral_of_contDiff {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Φ : X × ℝ → Z} (hΦ : ContDiff ℝ 1 Φ)
    (a b : ℝ) (x : X) :
    HasFDerivAt (fun x' => ∫ t in a..b, Φ (x', t))
      (∫ t in a..b, (fderiv ℝ Φ (x, t)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x := by
  have hc : ContDiffOn ℝ 1 (Function.uncurry fun (x' : X) (t : ℝ) => Φ (x', t)) (univ ×ˢ uIcc a b) :=
    hΦ.contDiffOn
  have h := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) (Filter.univ_mem (f := nhds x)) hc
  refine h.congr_fderiv (intervalIntegral.integral_congr fun t _ => ?_)
  exact (hasFDerivAt_partial_fst hΦ x t).fderiv

theorem continuous_partialFDeriv {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {Φ : X × ℝ → Z} (hΦ : ContDiff ℝ 1 Φ) (x : X) :
    Continuous fun t : ℝ => (fderiv ℝ Φ (x, t)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
  ((hΦ.continuous_fderiv one_ne_zero).comp (continuous_const.prodMk continuous_id)).clm_comp continuous_const

/-- **The Dirac operator under the integral sign**: for `F(λ, x)` with jointly `C¹` coordinates,
`∂ ∫_a^b F(λ, x) dλ = ∫_a^b ∂F(λ, x) dλ`. -/
theorem smoothDirac_cliffordIntervalIntegral {F : ℝ → EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : ContDiff ℝ 1 fun q : EuclideanPoint m × ℝ => 𝔈 (F q.2 q.1)) (a b : ℝ) (x : EuclideanPoint m) :
    smoothDirac (fun y => cliffordIntervalIntegral m a b fun t => F t y) x =
      cliffordIntervalIntegral m a b fun t => smoothDirac (F t) x := by
  have hH : HasFDerivAt (fun x' => ∫ t in a..b, 𝔈 (F t x')) _ x :=
    hasFDerivAt_intervalIntegral_of_contDiff hF a b x
  have hp : ∀ t, HasFDerivAt (fun y => 𝔈 (F t y)) _ x := fun t => hasFDerivAt_partial_fst hF x t
  have hpe : ∀ (i : Fin m) (t : ℝ), 𝔈 (smoothPartial i (F t) x) =
      ((fderiv ℝ (fun q : EuclideanPoint m × ℝ => 𝔈 (F q.2 q.1)) (x, t)).comp
        (ContinuousLinearMap.inl ℝ _ ℝ)) (Pi.single i 1) := fun i t => by
    rw [smoothPartial_eq_fderiv i (hp t).differentiableAt, LinearEquiv.apply_symm_apply, (hp t).fderiv]
  have hcont : ∀ i : Fin m, Continuous fun t => 𝔈 (smoothPartial i (F t) x) := fun i => by
    simp_rw [hpe i]
    exact (continuous_partialFDeriv hF x).clm_apply continuous_const
  have hpart : ∀ i : Fin m, smoothPartial i (fun y => cliffordIntervalIntegral m a b fun t => F t y) x =
      cliffordIntervalIntegral m a b fun t => smoothPartial i (F t) x := fun i => by
    have hd : DifferentiableAt ℝ (fun y => 𝔈 (cliffordIntervalIntegral m a b fun t => F t y)) x := by
      simp_rw [coords_cliffordIntervalIntegral]; exact hH.differentiableAt
    rw [smoothPartial_eq_fderiv i hd]
    simp_rw [coords_cliffordIntervalIntegral]
    rw [hH.fderiv, ContinuousLinearMap.intervalIntegral_apply
      ((continuous_partialFDeriv hF x).intervalIntegrable a b)]
    congr 1
    exact intervalIntegral.integral_congr fun t _ => (hpe i t).symm
  simp only [smoothDirac, hpart]
  apply (𝔈).injective
  rw [map_sum, coords_cliffordIntervalIntegral]
  simp_rw [map_sum]
  have hL : ∀ i : Fin m, Continuous fun t => 𝔈 (ιₘ (standardBasisVector i) • smoothPartial i (F t) x) :=
    fun i => by
      have e : (fun t => 𝔈 (ιₘ (standardBasisVector i) • smoothPartial i (F t) x)) = fun t =>
          (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ
            LinearMap.mulLeft ℝ (ιₘ (standardBasisVector i)) ∘ₗ (𝔈).symm.toLinearMap))
            (𝔈 (smoothPartial i (F t) x)) := funext fun t => by
        simp [smul_eq_mul]
      rw [e]
      exact (ContinuousLinearMap.continuous _).comp (hcont i)
  rw [intervalIntegral.integral_finsetSum fun i _ => (hL i).intervalIntegrable a b]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := linearMap_cliffordIntervalIntegral (LinearMap.mulLeft ℝ (ιₘ (standardBasisVector i)))
    ((hcont i).intervalIntegrable a b)
  simp only [LinearMap.mulLeft_apply] at h
  rw [smul_eq_mul, h, coords_cliffordIntervalIntegral]
  simp only [smul_eq_mul]

/-- **`∂₀` under the integral sign**, for `F(λ, (x₀, x))` with jointly `C¹` coordinates. -/
theorem smoothCKTimeDerivative_cliffordIntervalIntegral {F : ℝ → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : ContDiff ℝ 1 fun q : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (F q.2 q.1)) (a b : ℝ) (p : ℝ × EuclideanPoint m) :
    smoothCKTimeDerivative (fun q => cliffordIntervalIntegral m a b fun t => F t q) p =
      cliffordIntervalIntegral m a b fun t => smoothCKTimeDerivative (F t) p := by
  obtain ⟨t₀, x⟩ := p
  have hH : HasFDerivAt (fun p' => ∫ t in a..b, 𝔈 (F t p')) _ (t₀, x) :=
    hasFDerivAt_intervalIntegral_of_contDiff hF a b (t₀, x)
  have hline : HasDerivAt (fun τ : ℝ => ((τ, x) : ℝ × EuclideanPoint m)) ((1 : ℝ), (0 : EuclideanPoint m)) t₀ :=
    (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x)
  have hK := hH.comp_hasDerivAt t₀ hline
  have hp0 : ∀ t, HasFDerivAt (fun p' => 𝔈 (F t p'))
      ((fderiv ℝ (fun q : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (F q.2 q.1)) ((t₀, x), t)).comp
        (ContinuousLinearMap.inl ℝ _ ℝ)) (t₀, x) := fun t => hasFDerivAt_partial_fst hF (t₀, x) t
  have hp : ∀ t, HasDerivAt (fun τ : ℝ => 𝔈 (F t (τ, x)))
      (((fderiv ℝ (fun q : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (F q.2 q.1)) ((t₀, x), t)).comp
        (ContinuousLinearMap.inl ℝ _ ℝ)) ((1 : ℝ), (0 : EuclideanPoint m))) t₀ := fun t =>
    ((hp0 t).comp_hasDerivAt t₀ hline :)
  have hint := (continuous_partialFDeriv hF (t₀, x)).intervalIntegrable (μ := volume) a b
  apply (𝔈).injective
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply, coords_cliffordIntervalIntegral]
  funext s
  have hKs := hasDerivAt_pi.1 hK s
  simp only [Function.comp_def] at hKs
  rw [hKs.deriv, ContinuousLinearMap.intervalIntegral_apply hint]
  have hrhs : (fun t => (fun s => deriv (fun τ : ℝ => 𝔈 (F t (τ, x)) s) t₀)) = fun t =>
      ((fderiv ℝ (fun q : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (F q.2 q.1)) ((t₀, x), t)).comp
        (ContinuousLinearMap.inl ℝ _ ℝ)) ((1 : ℝ), (0 : EuclideanPoint m)) :=
    funext fun t => funext fun s => (hasDerivAt_pi.1 (hp t) s).deriv
  rw [hrhs]

/-- **A superposition of monogenic functions is monogenic**: for `F(λ, ·)` monogenic with jointly
smooth coordinates, `∫_a^b F(λ, ·) dλ` is smooth with `(∂₀ + D) ∫ F = 0`. -/
theorem smoothCKMonogenic_cliffordIntervalIntegral {F : ℝ → ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hF : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (F q.2 q.1))
    (h0 : ∀ t, smoothCKDirac (F t) = 0) (a b : ℝ) :
    CKSmooth (fun q => cliffordIntervalIntegral m a b fun t => F t q) ∧
      smoothCKDirac (fun q => cliffordIntervalIntegral m a b fun t => F t q) = 0 := by
  have hF1 : ContDiff ℝ 1 fun q : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (F q.2 q.1) := hF.of_le (by simp)
  refine ⟨?_, funext fun p => ?_⟩
  · unfold CKSmooth ckCoordinates
    simp_rw [coords_cliffordIntervalIntegral]
    exact ContDiff.parametric_intervalIntegral (μ := volume)
      (f := fun z : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (F z.2 z.1)) hF
  · obtain ⟨t₀, x⟩ := p
    have hS : smoothCKSpatialDirac (fun q => cliffordIntervalIntegral m a b fun t => F t q) (t₀, x) =
        cliffordIntervalIntegral m a b fun t => smoothCKSpatialDirac (F t) (t₀, x) := by
      have hc0 : ContDiff ℝ 1 fun q : EuclideanPoint m × ℝ => (((t₀, q.1), q.2) : (ℝ × EuclideanPoint m) × ℝ) :=
        (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
      have hc := hF1.comp hc0
      simp only [Function.comp_def] at hc
      simp only [smoothCKSpatialDirac]
      exact smoothDirac_cliffordIntervalIntegral (F := fun t y => F t (t₀, y)) hc a b x
    rw [smoothCKDirac, smoothCKTimeDerivative_cliffordIntervalIntegral hF1, hS, Pi.zero_apply]
    have ht : ∀ t, smoothCKTimeDerivative (F t) (t₀, x) = -smoothCKSpatialDirac (F t) (t₀, x) := fun t => by
      have := congrFun (h0 t) (t₀, x)
      rw [smoothCKDirac, Pi.zero_apply] at this
      exact eq_neg_of_add_eq_zero_left this
    simp_rw [ht]
    apply (𝔈).injective
    simp only [map_add, coords_cliffordIntervalIntegral, map_neg, intervalIntegral.integral_neg, map_zero,
      neg_add_cancel]

/-! ## The basic Clifford–Bessel wavelet -/

theorem contDiff_coords_besselPrimitive_smul (hm : 1 ≤ m) :
    ContDiff ℝ ∞ fun q : EuclideanPoint m × ℝ => 𝔈 (besselPrimitive m (q.2 • q.1)) := by
  have h1 : ContDiff ℝ ∞ fun q : EuclideanPoint m × ℝ => q.2 • q.1 := contDiff_snd.smul contDiff_fst
  exact ContDiff.comp (g := fun x => 𝔈 (besselPrimitive m x)) (cliffordSmooth_besselPrimitive hm) h1

theorem continuous_coords_besselPrimitive_smul (hm : 1 ≤ m) (x : EuclideanPoint m) :
    Continuous fun t : ℝ => 𝔈 (besselPrimitive m (t • x)) :=
  (cliffordSmooth_besselPrimitive hm).continuous.comp (continuous_id.smul continuous_const)

variable (m) in
/-- **The basic Clifford–Bessel wavelet** `ψ_α(x) = ∫₁^α φ(λx) dλ` [BS02, §5]. -/
def besselWavelet (α : ℝ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cliffordIntervalIntegral m 1 α fun t => besselPrimitive m (t • x)

variable (m) in
/-- **The real-valued wavelet** `Ψ_α(x) = ∫₁^α A(λr) dλ` [BS02, §7]. -/
def besselWaveletScalar (α : ℝ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cliffordIntervalIntegral m 1 α fun t => besselPrimitiveScalar m (t • x)

variable (m) in
/-- **The vector-valued wavelet** `Ψ̃_α(x) = ω ∫₁^α A′(λr) dλ` [BS02, §7]. -/
def besselWaveletVector (α : ℝ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cliffordIntervalIntegral m 1 α fun t => besselPrimitiveVector m (t • x)

theorem cliffordIntervalIntegral_const (a b : ℝ) (c : EuclideanCliffordAlgebra m) :
    cliffordIntervalIntegral m a b (fun _ => c) = (b - a) • c := by
  apply (𝔈).injective
  rw [coords_cliffordIntervalIntegral, intervalIntegral.integral_const, map_smul]

/-- `ψ_α(0) = (α − 1) c_m⁻¹`. -/
theorem besselWavelet_zero (α : ℝ) :
    besselWavelet m α 0 = ((α - 1) * (besselWaveletConst m)⁻¹) • (1 : EuclideanCliffordAlgebra m) := by
  show cliffordIntervalIntegral m 1 α (fun t => besselPrimitive m (t • 0)) = _
  simp_rw [smul_zero, besselPrimitive_zero]
  rw [cliffordIntervalIntegral_const, smul_smul]

/-- **`∂ψ_α(x) = −∫₁^α λ φ(λx) dλ`**. -/
theorem smoothDirac_besselWavelet (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    smoothDirac (besselWavelet m α) x = -cliffordIntervalIntegral m 1 α fun t => t • besselPrimitive m (t • x) := by
  have h := smoothDirac_cliffordIntervalIntegral (F := fun t y => besselPrimitive m (t • y))
    ((contDiff_coords_besselPrimitive_smul hm).of_le (by simp)) 1 α x
  have he : besselWavelet m α = fun y => cliffordIntervalIntegral m 1 α fun t => besselPrimitive m (t • y) := rfl
  rw [he, h]
  apply (𝔈).injective
  simp only [coords_cliffordIntervalIntegral, map_neg]
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [smoothDirac_comp_smul, smoothDirac_besselPrimitive hm, Pi.neg_apply, smul_neg, map_neg]

/-- `∂ψ_α(0) = −((α² − 1)/2) c_m⁻¹`. -/
theorem smoothDirac_besselWavelet_zero (hm : 1 ≤ m) (α : ℝ) :
    smoothDirac (besselWavelet m α) 0 =
      -(((α ^ 2 - 1) / 2 * (besselWaveletConst m)⁻¹) • (1 : EuclideanCliffordAlgebra m)) := by
  rw [smoothDirac_besselWavelet hm]
  congr 1
  apply (𝔈).injective
  simp only [coords_cliffordIntervalIntegral, smul_zero, besselPrimitive_zero, smul_smul, map_smul]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_mul_const, integral_id]
  congr 1
  ring

/-- `(∂₀ + D)(e^{x₀}h)` for a single separated term. -/
theorem smoothCKDirac_single {g g' : ℝ → ℝ} {h : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hg : ∀ t, HasDerivAt g (g' t) t) (hh : CliffordSmooth h) (p : ℝ × EuclideanPoint m) :
    smoothCKDirac (fun q => g q.1 • h q.2) p = g' p.1 • h p.2 + g p.1 • smoothDirac h p.2 := by
  have e : (fun q : ℝ × EuclideanPoint m => g q.1 • h q.2) =
      fun q => g q.1 • h q.2 + (fun _ : ℝ => (0 : ℝ)) q.1 • h q.2 := by
    funext q; simp
  rw [e, smoothCKDirac_separated hg (fun t => hasDerivAt_const t (0 : ℝ)) hh hh p]
  simp

theorem cliffordSmooth_comp_smul {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmooth h) (c : ℝ) :
    CliffordSmooth fun y => h (c • y) := by
  unfold CliffordSmooth at *
  exact hh.comp (contDiff_id.const_smul c)

/-- **The CK extension of `ψ_α`** [BS02, §7], corrected: `∫₁^α e^{λx₀} φ(λx) dλ`. -/
def besselWaveletCK (α : ℝ) (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cliffordIntervalIntegral m 1 α fun t => exp (t * p.1) • besselPrimitive m (t • p.2)

theorem besselWaveletCK_zero (α : ℝ) (x : EuclideanPoint m) : besselWaveletCK α (0, x) = besselWavelet m α x := by
  simp [besselWaveletCK, besselWavelet]

/-- **`ψ_α` has a CK extension** [BS02, §7]: `∫₁^α e^{λx₀} φ(λx) dλ` is monogenic on `ℝ^{m+1}`. -/
theorem smoothCKMonogenic_besselWaveletCK (hm : 1 ≤ m) (α : ℝ) :
    CKSmooth (besselWaveletCK (m := m) α) ∧ smoothCKDirac (besselWaveletCK (m := m) α) = 0 := by
  refine smoothCKMonogenic_cliffordIntervalIntegral
    (F := fun t q => exp (t * q.1) • besselPrimitive m (t • q.2)) ?_ (fun t => funext fun p => ?_) 1 α
  · simp only [map_smul]
    exact (contDiff_exp.comp (contDiff_snd.mul (contDiff_fst.comp contDiff_fst))).smul
      ((cliffordSmooth_besselPrimitive hm).comp (contDiff_snd.smul (contDiff_snd.comp contDiff_fst)))
  · rw [Pi.zero_apply, smoothCKDirac_single (g := fun s => exp (t * s)) (g' := fun s => t * exp (t * s))
      (fun s => by simpa [mul_comm] using ((hasDerivAt_id s).const_mul t).exp)
      (cliffordSmooth_comp_smul (cliffordSmooth_besselPrimitive hm) t), smoothDirac_comp_smul,
      smoothDirac_besselPrimitive hm, Pi.neg_apply]
    simp only [smul_neg, smul_smul]
    rw [mul_comm, add_neg_cancel]

/-- **The printed CK extension of `ψ_α` fails** [BS02, §7, p. 14]: `e^{x₀} ψ_α(x)` is not
monogenic, `α ≠ 1`: at the origin `(∂₀ + D)(e^{x₀}ψ_α) = ψ_α(0) + ∂ψ_α(0) = −((α − 1)²/2) c_m⁻¹`. -/
theorem smoothCKDirac_exp_smul_besselWavelet_ne_zero (hm : 1 ≤ m) {α : ℝ} (hα : α ≠ 1) :
    smoothCKDirac (fun q : ℝ × EuclideanPoint m => exp q.1 • besselWavelet m α q.2) (0, 0) ≠ 0 := by
  rw [smoothCKDirac_exp_smul_apply, exp_zero, one_smul, besselWavelet_zero, smoothDirac_besselWavelet_zero hm]
  intro h
  have h1 := congrArg (cliffordScalarCoord m) h
  simp only [map_add, map_neg, map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one, map_zero] at h1
  have hc := (inv_pos.2 (besselWaveletConst_pos (m := m) (by omega))).ne'
  have h2 : (α - 1) ^ 2 * (besselWaveletConst m)⁻¹ = 0 := by linear_combination (-2) * h1
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact hα (by nlinarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.1 h3])
  · exact hc h3

/-! ## `ψ̄_α`, `Ψ_α` and `Ψ̃_α` -/

theorem continuous_coords_comp_smul {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmooth h)
    (x : EuclideanPoint m) : Continuous fun t : ℝ => 𝔈 (h (t • x)) :=
  hh.continuous.comp (continuous_id.smul continuous_const)

/-- `ψ̄_α(x) = ∫₁^α φ̄(λx) dλ`. -/
theorem cliffordConj_besselWavelet (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    cliffordConj (besselWavelet m α x) = cliffordIntervalIntegral m 1 α fun t => cliffordConj (besselPrimitive m (t • x)) :=
  linearMap_cliffordIntervalIntegral cliffordConj
    ((continuous_coords_comp_smul (cliffordSmooth_besselPrimitive hm) x).intervalIntegrable 1 α)

/-- `ψ̄_α(x) = ψ_α(−x)`. -/
theorem cliffordConj_besselWavelet_eq_neg (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    cliffordConj (besselWavelet m α x) = besselWavelet m α (-x) := by
  rw [cliffordConj_besselWavelet hm, besselWavelet]
  simp_rw [besselPrimitive_conj, smul_neg]

theorem cliffordIntervalIntegral_add {a b : ℝ} {F G : ℝ → EuclideanCliffordAlgebra m}
    (hF : Continuous fun t => 𝔈 (F t)) (hG : Continuous fun t => 𝔈 (G t)) :
    cliffordIntervalIntegral m a b (fun t => F t + G t) = cliffordIntervalIntegral m a b F + cliffordIntervalIntegral m a b G := by
  apply (𝔈).injective
  simp only [coords_cliffordIntervalIntegral, map_add]
  exact intervalIntegral.integral_add (hF.intervalIntegrable a b) (hG.intervalIntegrable a b)

theorem cliffordIntervalIntegral_sub {a b : ℝ} {F G : ℝ → EuclideanCliffordAlgebra m}
    (hF : Continuous fun t => 𝔈 (F t)) (hG : Continuous fun t => 𝔈 (G t)) :
    cliffordIntervalIntegral m a b (fun t => F t - G t) = cliffordIntervalIntegral m a b F - cliffordIntervalIntegral m a b G := by
  apply (𝔈).injective
  simp only [coords_cliffordIntervalIntegral, map_sub]
  exact intervalIntegral.integral_sub (hF.intervalIntegrable a b) (hG.intervalIntegrable a b)

theorem cliffordIntervalIntegral_smul {a b : ℝ} (c : ℝ) (F : ℝ → EuclideanCliffordAlgebra m) :
    cliffordIntervalIntegral m a b (fun t => c • F t) = c • cliffordIntervalIntegral m a b F := by
  apply (𝔈).injective
  simp only [coords_cliffordIntervalIntegral, map_smul]
  exact intervalIntegral.integral_smul c _

/-- **`Ψ_α = ½(ψ̄_α + ψ_α)`** [BS02, §7]. -/
theorem besselWaveletScalar_eq_half (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletScalar m α x = (1 / 2 : ℝ) • (cliffordConj (besselWavelet m α x) + besselWavelet m α x) := by
  have hφ := continuous_coords_comp_smul (cliffordSmooth_besselPrimitive hm) x
  have hφ' := continuous_coords_comp_smul (cliffordSmooth_besselPrimitiveConj hm) x
  rw [cliffordConj_besselWavelet hm, besselWavelet, ← cliffordIntervalIntegral_add hφ' hφ,
    ← cliffordIntervalIntegral_smul, besselWaveletScalar]
  congr 1
  funext t
  rw [besselPrimitiveScalar_eq_half, add_comm]

/-- **`Ψ̃_α = ½(ψ̄_α − ψ_α)`** [BS02, §7]. -/
theorem besselWaveletVector_eq_half (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletVector m α x = (1 / 2 : ℝ) • (cliffordConj (besselWavelet m α x) - besselWavelet m α x) := by
  have hφ := continuous_coords_comp_smul (cliffordSmooth_besselPrimitive hm) x
  have hφ' := continuous_coords_comp_smul (cliffordSmooth_besselPrimitiveConj hm) x
  rw [cliffordConj_besselWavelet hm, besselWavelet, ← cliffordIntervalIntegral_sub hφ' hφ,
    ← cliffordIntervalIntegral_smul, besselWaveletVector]
  congr 1
  funext t
  rw [besselPrimitiveVector_eq_half]

/-- **`Ψ_α` is real valued** [BS02, §7]: `Ψ_α(x) = (∫₁^α A(λ²|x|²) dλ) · 1`. -/
theorem besselWaveletScalar_eq (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletScalar m α x =
      (∫ t in (1 : ℝ)..α, besselProfileA m (euclideanNormSq (t • x))) • (1 : EuclideanCliffordAlgebra m) := by
  apply (𝔈).injective
  simp only [besselWaveletScalar, coords_cliffordIntervalIntegral, besselPrimitiveScalar, map_smul]
  exact intervalIntegral.integral_smul_const _ _

/-- **`Ψ̃_α` is vector valued** [BS02, §7]: `Ψ̃_α(x) = −(∫₁^α λ B(λ²|x|²) dλ) x`. -/
theorem besselWaveletVector_eq (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletVector m α x =
      (-∫ t in (1 : ℝ)..α, t * besselProfileB m (euclideanNormSq (t • x))) • ιₘ x := by
  apply (𝔈).injective
  simp only [besselWaveletVector, coords_cliffordIntervalIntegral, besselPrimitiveVector, map_neg, map_smul,
    smul_smul]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul_const, neg_smul]
  congr 3
  funext t
  ring

/-! ## The other CK extensions -/

/-- **The CK extension of `ψ̄_α`** [BS02, §7], corrected: `∫₁^α e^{−λx₀} φ̄(λx) dλ`. -/
def besselWaveletConjCK (α : ℝ) (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cliffordIntervalIntegral m 1 α fun t => exp (-(t * p.1)) • cliffordConj (besselPrimitive m (t • p.2))

theorem besselWaveletConjCK_zero (hm : 1 ≤ m) (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletConjCK α (0, x) = cliffordConj (besselWavelet m α x) := by
  simp [besselWaveletConjCK, cliffordConj_besselWavelet hm]

theorem smoothCKMonogenic_besselWaveletConjCK (hm : 1 ≤ m) (α : ℝ) :
    CKSmooth (besselWaveletConjCK (m := m) α) ∧ smoothCKDirac (besselWaveletConjCK (m := m) α) = 0 := by
  refine smoothCKMonogenic_cliffordIntervalIntegral
    (F := fun t q => exp (-(t * q.1)) • cliffordConj (besselPrimitive m (t • q.2))) ?_
    (fun t => funext fun p => ?_) 1 α
  · simp only [map_smul]
    have h1 : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint m) × ℝ => q.2 • q.1.2 :=
      contDiff_snd.smul (contDiff_snd.comp contDiff_fst)
    exact (contDiff_exp.comp (contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).neg).smul
      (ContDiff.comp (g := fun x => 𝔈 (cliffordConj (besselPrimitive m x))) (cliffordSmooth_besselPrimitiveConj hm) h1)
  · rw [Pi.zero_apply, smoothCKDirac_single (g := fun s => exp (-(t * s))) (g' := fun s => -(t * exp (-(t * s))))
      (fun s => by simpa [mul_comm] using ((hasDerivAt_id s).const_mul t).neg.exp)
      (cliffordSmooth_comp_smul (cliffordSmooth_besselPrimitiveConj hm) t),
      smoothDirac_comp_smul (fun z => cliffordConj (besselPrimitive m z)) t p.2,
      smoothDirac_besselPrimitiveConj hm]
    simp only [neg_smul, smul_smul]
    rw [mul_comm, neg_add_cancel]

/-- The integrand `cosh(λx₀) A(λr) − sinh(λx₀) ωA′(λr)`. -/
def besselScalarCKIntegrand (t : ℝ) (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cosh (t * p.1) • besselPrimitiveScalar m (t • p.2) + (-sinh (t * p.1)) • besselPrimitiveVector m (t • p.2)

/-- The integrand `−sinh(λx₀) A(λr) + cosh(λx₀) ωA′(λr)`. -/
def besselVectorCKIntegrand (t : ℝ) (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (-sinh (t * p.1)) • besselPrimitiveScalar m (t • p.2) + cosh (t * p.1) • besselPrimitiveVector m (t • p.2)

/-- **The CK extension of `Ψ_α`** [BS02, §7], corrected:
`∫₁^α (cosh(λx₀) A(λr) − sinh(λx₀) ωA′(λr)) dλ`. -/
def besselWaveletScalarCK (α : ℝ) (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cliffordIntervalIntegral m 1 α fun t => besselScalarCKIntegrand t p

/-- **The CK extension of `Ψ̃_α`** [BS02, §7], corrected:
`∫₁^α (−sinh(λx₀) A(λr) + cosh(λx₀) ωA′(λr)) dλ`. -/
def besselWaveletVectorCK (α : ℝ) (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cliffordIntervalIntegral m 1 α fun t => besselVectorCKIntegrand t p

theorem besselWaveletScalarCK_zero (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletScalarCK α (0, x) = besselWaveletScalar m α x := by
  simp [besselWaveletScalarCK, besselScalarCKIntegrand, besselWaveletScalar]

theorem besselWaveletVectorCK_zero (α : ℝ) (x : EuclideanPoint m) :
    besselWaveletVectorCK α (0, x) = besselWaveletVector m α x := by
  simp [besselWaveletVectorCK, besselVectorCKIntegrand, besselWaveletVector]

theorem contDiff_coords_scalar_vector_CK (hm : 1 ≤ m) {g₁ g₂ : ℝ → ℝ} (hg₁ : ContDiff ℝ ∞ g₁)
    (hg₂ : ContDiff ℝ ∞ g₂) :
    ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (g₁ (q.2 * q.1.1) • besselPrimitiveScalar m (q.2 • q.1.2) +
      g₂ (q.2 * q.1.1) • besselPrimitiveVector m (q.2 • q.1.2)) := by
  simp only [map_add, map_smul]
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint m) × ℝ => q.2 • q.1.2 :=
    contDiff_snd.smul (contDiff_snd.comp contDiff_fst)
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint m) × ℝ => q.2 * q.1.1 :=
    contDiff_snd.mul (contDiff_fst.comp contDiff_fst)
  exact ((hg₁.comp h2).smul (ContDiff.comp (g := fun x => 𝔈 (besselPrimitiveScalar m x))
      (cliffordSmooth_besselPrimitiveScalar hm) h1)).add
    ((hg₂.comp h2).smul (ContDiff.comp (g := fun x => 𝔈 (besselPrimitiveVector m x))
      (cliffordSmooth_besselPrimitiveVector hm) h1))

theorem hasDerivAt_cosh_mul (t s : ℝ) : HasDerivAt (fun s => cosh (t * s)) (t * sinh (t * s)) s := by
  simpa [mul_comm] using ((hasDerivAt_id s).const_mul t).cosh

theorem hasDerivAt_neg_sinh_mul (t s : ℝ) : HasDerivAt (fun s => -sinh (t * s)) (-(t * cosh (t * s))) s := by
  have h : HasDerivAt (fun s => sinh (t * s)) (t * cosh (t * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul t).sinh
  exact h.neg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => rfl)

theorem smoothCKMonogenic_besselWaveletScalarCK (hm : 1 ≤ m) (α : ℝ) :
    CKSmooth (besselWaveletScalarCK (m := m) α) ∧ smoothCKDirac (besselWaveletScalarCK (m := m) α) = 0 := by
  have hc : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (besselScalarCKIntegrand q.2 q.1) := by
    unfold besselScalarCKIntegrand
    exact contDiff_coords_scalar_vector_CK (g₁ := cosh) (g₂ := fun x => -sinh x) hm contDiff_cosh contDiff_sinh.neg
  refine smoothCKMonogenic_cliffordIntervalIntegral (F := besselScalarCKIntegrand (m := m)) hc
    (fun t => funext fun p => ?_) 1 α
  unfold besselScalarCKIntegrand
  rw [Pi.zero_apply, smoothCKDirac_separated (g₁ := fun s => cosh (t * s)) (g₂ := fun s => -sinh (t * s))
    (g₁' := fun s => t * sinh (t * s)) (g₂' := fun s => -(t * cosh (t * s)))
    (fun s => hasDerivAt_cosh_mul t s)
    (fun s => hasDerivAt_neg_sinh_mul t s)
    (cliffordSmooth_comp_smul (cliffordSmooth_besselPrimitiveScalar hm) t)
    (cliffordSmooth_comp_smul (cliffordSmooth_besselPrimitiveVector hm) t), smoothDirac_comp_smul,
    smoothDirac_comp_smul, smoothDirac_besselPrimitiveScalar hm, smoothDirac_besselPrimitiveVector hm]
  simp only [neg_smul, smul_smul]
  rw [mul_comm (cosh _) t, mul_comm (-sinh _) t]
  simp only [mul_neg, neg_smul]
  abel

theorem smoothCKMonogenic_besselWaveletVectorCK (hm : 1 ≤ m) (α : ℝ) :
    CKSmooth (besselWaveletVectorCK (m := m) α) ∧ smoothCKDirac (besselWaveletVectorCK (m := m) α) = 0 := by
  have hc : ContDiff ℝ ∞ fun q : (ℝ × EuclideanPoint m) × ℝ => 𝔈 (besselVectorCKIntegrand q.2 q.1) := by
    unfold besselVectorCKIntegrand
    exact contDiff_coords_scalar_vector_CK (g₁ := fun x => -sinh x) (g₂ := cosh) hm contDiff_sinh.neg contDiff_cosh
  refine smoothCKMonogenic_cliffordIntervalIntegral (F := besselVectorCKIntegrand (m := m)) hc
    (fun t => funext fun p => ?_) 1 α
  unfold besselVectorCKIntegrand
  rw [Pi.zero_apply, smoothCKDirac_separated (g₁ := fun s => -sinh (t * s)) (g₂ := fun s => cosh (t * s))
    (g₁' := fun s => -(t * cosh (t * s))) (g₂' := fun s => t * sinh (t * s))
    (fun s => hasDerivAt_neg_sinh_mul t s)
    (fun s => hasDerivAt_cosh_mul t s)
    (cliffordSmooth_comp_smul (cliffordSmooth_besselPrimitiveScalar hm) t)
    (cliffordSmooth_comp_smul (cliffordSmooth_besselPrimitiveVector hm) t), smoothDirac_comp_smul,
    smoothDirac_comp_smul, smoothDirac_besselPrimitiveScalar hm, smoothDirac_besselPrimitiveVector hm]
  simp only [neg_smul, smul_smul]
  rw [mul_comm (cosh _) t, mul_comm (-sinh _) t]
  simp only [mul_neg, neg_smul]
  abel

/-! ## The Bessel forms of `ψ_α` -/

theorem cliffordIntervalIntegral_congr {a b : ℝ} {F G : ℝ → EuclideanCliffordAlgebra m}
    (h : ∀ t ∈ uIcc a b, F t = G t) : cliffordIntervalIntegral m a b F = cliffordIntervalIntegral m a b G := by
  rw [cliffordIntervalIntegral, cliffordIntervalIntegral,
    intervalIntegral.integral_congr fun t ht => congrArg (𝔈) (h t ht)]

theorem euclideanNorm_smul_of_nonneg {t : ℝ} (ht : 0 ≤ t) (x : EuclideanPoint m) :
    euclideanNorm (t • x) = t * euclideanNorm x := by
  rw [euclideanNorm, euclideanNorm, euclideanNormSq, euclideanNormSq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- **`ψ_α(x) = ∫₁^α r^{1−m/2}(J_{m/2−1}(λr) + ωJ_{m/2}(λr)) λ^{1−m/2} dλ`** [BS02, §5],
`r = |x| > 0`, `α ≥ 1`. -/
theorem besselWavelet_eq_besselJ (hm : 0 < m) {α : ℝ} (hα : 1 ≤ α) {x : EuclideanPoint m}
    (hx : 0 < euclideanNorm x) :
    besselWavelet m α x = cliffordIntervalIntegral m 1 α fun t =>
      (euclideanNorm x ^ (1 - (m : ℝ) / 2) * t ^ (1 - (m : ℝ) / 2)) •
        (besselJ ((m : ℝ) / 2 - 1) (t * euclideanNorm x) • (1 : EuclideanCliffordAlgebra m) +
          besselJ ((m : ℝ) / 2) (t * euclideanNorm x) • ((euclideanNorm x)⁻¹ • ιₘ x)) := by
  refine cliffordIntervalIntegral_congr fun t ht => ?_
  rw [uIcc_of_le hα] at ht
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
  have hn : euclideanNorm (t • x) = t * euclideanNorm x := euclideanNorm_smul_of_nonneg ht0.le x
  rw [besselPrimitive_eq_besselJ hm (by rw [hn]; positivity), hn, map_smul, mul_rpow ht0.le hx.le, mul_comm (t ^ _)]
  congr 2
  simp only [smul_smul]
  congr 1
  field_simp

/-- **`ψ_α(x) = (1/r) ∫_r^{αr} (J_{m/2−1}(t) + ωJ_{m/2}(t)) t^{1−m/2} dt`** [BS02, §5], corrected
(`t^{1−m/2}` for the printed `t^{−m/2−1}`), `r = |x| > 0`, `α ≥ 1`. -/
theorem besselWavelet_eq_besselJ_subst (hm : 0 < m) {α : ℝ} (hα : 1 ≤ α) {x : EuclideanPoint m}
    (hx : 0 < euclideanNorm x) :
    besselWavelet m α x = (euclideanNorm x)⁻¹ • cliffordIntervalIntegral m (euclideanNorm x) (α * euclideanNorm x)
      fun u => u ^ (1 - (m : ℝ) / 2) •
        (besselJ ((m : ℝ) / 2 - 1) u • (1 : EuclideanCliffordAlgebra m) +
          besselJ ((m : ℝ) / 2) u • ((euclideanNorm x)⁻¹ • ιₘ x)) := by
  rw [besselWavelet_eq_besselJ hm hα hx]
  set r := euclideanNorm x
  set g : ℝ → EuclideanCliffordCoordinates m := fun u => 𝔈 (u ^ (1 - (m : ℝ) / 2) •
    (besselJ ((m : ℝ) / 2 - 1) u • (1 : EuclideanCliffordAlgebra m) + besselJ ((m : ℝ) / 2) u • (r⁻¹ • ιₘ x)))
  have hcongr : cliffordIntervalIntegral m 1 α (fun t => (r ^ (1 - (m : ℝ) / 2) * t ^ (1 - (m : ℝ) / 2)) •
      (besselJ ((m : ℝ) / 2 - 1) (t * r) • (1 : EuclideanCliffordAlgebra m) +
        besselJ ((m : ℝ) / 2) (t * r) • (r⁻¹ • ιₘ x))) =
      (𝔈).symm (∫ t in (1 : ℝ)..α, g (r * t)) := by
    rw [cliffordIntervalIntegral]
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hα] at ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    simp only [g]
    rw [mul_rpow hx.le ht0.le, mul_comm t r]
  rw [hcongr, intervalIntegral.integral_comp_mul_left _ hx.ne', mul_one, mul_comm r α, map_smul]
  rfl

/-- `J_ν > 0` on a right neighbourhood of `0`, `ν > −1`. -/
theorem exists_besselJ_pos {ν : ℝ} (hν : -1 < ν) : ∃ δ : ℝ, 0 < δ ∧ ∀ u : ℝ, 0 < u → u < δ → 0 < besselJ ν u := by
  have hc : ContinuousAt (normalizedBessel ν) 0 := (contDiff_normalizedBessel hν).continuous.continuousAt
  have h0 : 0 < normalizedBessel ν 0 := by
    rw [normalizedBessel_zero hν]; exact inv_pos.2 (Gamma_pos_of_pos (by linarith))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 (hc.eventually (lt_mem_nhds h0))
  refine ⟨min 1 δ, lt_min one_pos hδ, fun u hu huδ => ?_⟩
  rw [besselJ_eq_rpow_mul_normalizedBessel ν hu]
  refine mul_pos (rpow_pos_of_pos (div_pos hu two_pos) _) (hδ' ?_)
  have h1 : u < 1 := lt_of_lt_of_le huδ (min_le_left _ _)
  have h2 : u < δ := lt_of_lt_of_le huδ (min_le_right _ _)
  rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hu 2)]
  nlinarith

theorem continuousOn_besselJ {ν : ℝ} (hν : -1 < ν) {a b : ℝ} (ha : 0 < a) : ContinuousOn (besselJ ν) (Icc a b) := by
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le ha hu.1
  have he : besselJ ν =ᶠ[nhds u] fun z => (z / 2) ^ ν * normalizedBessel ν (z ^ 2) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hu0) fun z hz => besselJ_eq_rpow_mul_normalizedBessel ν hz
  refine (ContinuousAt.congr ?_ he.symm).continuousWithinAt
  exact ((continuousAt_id.div_const 2).rpow_const (Or.inl (div_pos hu0 two_pos).ne')).mul
    ((contDiff_normalizedBessel hν).continuous.continuousAt.comp (continuousAt_id.pow 2))

/-- **The printed form of `ψ_α` fails** [BS02, §5, p. 9]: `ψ_α(x) = (1/r) ∫_r^{αr} (J_{m/2−1}(t) +
ωJ_{m/2}(t)) t^{−m/2−1} dt` is false for every `α > 1`; the exponent is `1 − m/2`. -/
theorem not_forall_besselWavelet_eq_printed (hm : 0 < m) {α : ℝ} (hα : 1 < α) :
    ¬ ∀ x : EuclideanPoint m, 0 < euclideanNorm x → besselWavelet m α x =
      (euclideanNorm x)⁻¹ • cliffordIntervalIntegral m (euclideanNorm x) (α * euclideanNorm x) fun u =>
        u ^ (-((m : ℝ) / 2) - 1) • (besselJ ((m : ℝ) / 2 - 1) u • (1 : EuclideanCliffordAlgebra m) +
          besselJ ((m : ℝ) / 2) u • ((euclideanNorm x)⁻¹ • ιₘ x)) := by
  intro h
  have : NeZero m := ⟨by omega⟩
  have hm2 : (0 : ℝ) < m / 2 := by positivity
  have hν : -1 < (m : ℝ) / 2 - 1 := by linarith
  obtain ⟨δ, hδ, hJ⟩ := exists_besselJ_pos hν
  set ρ := min 1 δ / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := by have := min_le_left 1 δ; linarith
  have hρδ : ρ < δ := by have := min_le_right 1 δ; linarith
  have hα0 : 0 < α := by linarith
  set r := ρ / α with hrdef
  have hr : 0 < r := by positivity
  have har : α * r = ρ := by rw [hrdef]; field_simp
  have hrar : r < α * r := by nlinarith
  set x : EuclideanPoint m := Pi.single 0 r
  have hxr : euclideanNorm x = r := by
    rw [euclideanNorm, euclideanNormSq]
    simp only [x, Pi.single_apply]
    rw [Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
    simp [Real.sqrt_sq hr.le]
  have h1 := h x (hxr ▸ hr)
  rw [besselWavelet_eq_besselJ_subst hm hα.le (hxr ▸ hr), hxr] at h1
  -- the scalar coordinates of the two integrands
  have hcont : ∀ p : ℝ, ContinuousOn (fun u : ℝ => 𝔈 (u ^ p • (besselJ ((m : ℝ) / 2 - 1) u • (1 : EuclideanCliffordAlgebra m) +
      besselJ ((m : ℝ) / 2) u • (r⁻¹ • ιₘ x)))) (uIcc r (α * r)) := fun p => by
    rw [uIcc_of_le hrar.le]
    simp only [map_smul, map_add]
    have hrp : ContinuousOn (fun u : ℝ => u ^ p) (Icc r (α * r)) :=
      ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Icc r (α * r)) => Or.inl (lt_of_lt_of_le hr hu.1).ne'
    exact hrp.smul (((continuousOn_besselJ hν hr).smul continuousOn_const).add
      ((continuousOn_besselJ (by linarith) hr).smul continuousOn_const))
  have hsc : ∀ p : ℝ, 𝔈 (cliffordIntervalIntegral m r (α * r) fun u => u ^ p •
      (besselJ ((m : ℝ) / 2 - 1) u • (1 : EuclideanCliffordAlgebra m) + besselJ ((m : ℝ) / 2) u • (r⁻¹ • ιₘ x))) ∅ =
        ∫ u in r..α * r, u ^ p * besselJ ((m : ℝ) / 2 - 1) u := fun p => by
    rw [coords_cliffordIntervalIntegral]
    have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin m) => ℝ)
      (∅ : Finset (Fin m))).intervalIntegral_comp_comm ((hcont p).intervalIntegrable (μ := volume))
    simp only [ContinuousLinearMap.proj_apply] at hp
    rw [← hp]
    refine intervalIntegral.integral_congr fun u _ => ?_
    change cliffordScalarCoord m _ = _
    simp [cliffordScalarCoord_one, cliffordScalarCoord_ι]
  have h2 := congrArg (fun a => 𝔈 a ∅) h1
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at h2
  rw [hsc, hsc] at h2
  have h3 : ∫ u in r..α * r, (u ^ (1 - (m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) u -
      u ^ (-((m : ℝ) / 2) - 1) * besselJ ((m : ℝ) / 2 - 1) u) = 0 := by
    have hi : ∀ p : ℝ, IntervalIntegrable (fun u => u ^ p * besselJ ((m : ℝ) / 2 - 1) u) volume r (α * r) := fun p => by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hrar.le]
      exact (ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Icc r (α * r)) =>
        Or.inl (lt_of_lt_of_le hr hu.1).ne').mul (continuousOn_besselJ hν hr)
    rw [intervalIntegral.integral_sub (hi _) (hi _)]
    have := mul_left_cancel₀ (inv_ne_zero hr.ne') h2
    rw [this, sub_self]
  have h4 : 0 < ∫ u in r..α * r, -(u ^ (1 - (m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) u -
      u ^ (-((m : ℝ) / 2) - 1) * besselJ ((m : ℝ) / 2 - 1) u) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun u hu => ?_) hrar
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hrar.le]
      refine ContinuousOn.neg (ContinuousOn.sub ?_ ?_) <;>
        exact (ContinuousOn.rpow_const continuousOn_id fun u (hu : u ∈ Icc r (α * r)) =>
          Or.inl (lt_of_lt_of_le hr hu.1).ne').mul (continuousOn_besselJ hν hr)
    · have hu0 : 0 < u := lt_trans hr hu.1
      have hu1 : u < 1 := lt_trans hu.2 (har ▸ hρ1)
      have hJu : 0 < besselJ ((m : ℝ) / 2 - 1) u := hJ u hu0 (lt_trans hu.2 (har ▸ hρδ))
      have hpow : u ^ (1 - (m : ℝ) / 2) = u ^ (-((m : ℝ) / 2) - 1) * u ^ (2 : ℝ) := by
        rw [← rpow_add hu0]; ring_nf
      have hq : 0 < u ^ (-((m : ℝ) / 2) - 1) := rpow_pos_of_pos hu0 _
      have hu2 : u ^ (2 : ℝ) < 1 := by
        rw [rpow_two]; nlinarith
      rw [hpow]
      nlinarith [mul_pos hq hJu]
  rw [intervalIntegral.integral_neg, h3, neg_zero] at h4
  exact lt_irrefl 0 h4

end CliffordAnalysis
