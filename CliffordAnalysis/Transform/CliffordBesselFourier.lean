/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordBesselPrimitive
public import CliffordAnalysis.Transform.CliffordHermitePhaseCWT

/-!
# The Fourier transform of the primitive Clifford–Bessel wavelet

[BS02, §4]: the primitive wavelet `φ` of `Transform/CliffordBesselPrimitive.lean` is bounded but not
integrable; its Fourier transform `f̂(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` (`cliffordHat`) is the
distribution supported on the unit sphere

`⟨φ̂(λ·), f⟩ = ∫ φ(λx) f̂(x) dx = (2π)^{m/2} ∫_{S^{m−1}} (1 − iξ) f(λξ) dσ(ξ)`,  `λ > 0`,

for `ℂ_m`-valued Schwartz `f` (`integral_besselPrimitiveC_mul_cliffordHat`).  The route is the
`ℂ_m`-valued plane-wave integral

`∫_{S^{m−1}} e^{i⟨x, ξ⟩}(1 − iξ) dσ(ξ) = (2π)^{m/2} φ(x)` (`integral_sphere_cexp_smul_one_sub`),

the real form of `Transform/CliffordBesselPrimitive.lean` plus its odd part, which vanishes;
Fubini over `ℝᵐ × S^{m−1}` and Fourier inversion `∫ e^{i⟨x, y⟩} f̂(x) dx = (2π)ᵐ f(y)`
(`integral_cexp_smul_cliffordHat`).  Its scalar part is
`∫_{S^{m−1}} e^{i⟨x, ξ⟩} dσ(ξ) = (2π)^{m/2} A(|x|)` (`integral_sphere_cexp`), with `A` the profile
`r^{1−m/2} J_{m/2−1}(r)`, and gives `⟨Â(λ·), f⟩ = (2π)^{m/2} ∫_{S^{m−1}} f(λη) dσ(η)`.

The same identity at `λ = 1` shows **`φ ∉ L²(ℝᵐ)`** (`not_memLp_besselPrimitiveC`, [BS02, §3, p. 6]):
for the bumps `f_r = η((|x|² − 1)/r)`, `‖f̂_r‖₂ = (2π)^{m/2}‖f_r‖₂ → 0` as `r → 0`
(`integral_norm_sq_cliffordHat`), while `∫ φ f̂_r` keeps the scalar part `(2π)^{m/2} σ(S^{m−1})`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory SchwartzMap FourierTransform
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## The coordinates of `ℂ_m` -/

variable (m) in
/-- The real coordinates of `ℝ_{0,m}` into `ℂ_m`, continuous and real-linear. -/
def cliffordCoordsC : EuclideanCliffordCoordinates m →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => WithLp.toLp 2 fun A => ((c A : ℝ) : ℂ)
      map_add' := fun c d => by ext A; simp
      map_smul' := fun r c => by ext A; simp [Complex.real_smul] }

theorem cliffordCoordsC_coords (a : EuclideanCliffordAlgebra m) : cliffordCoordsC m (𝔈 a) = cliffordC m a := rfl

/-- `∫_{S^{m−1}} F` taken in `ℂ_m`. -/
theorem integral_cliffordC_sphere {F : unitSphere m → EuclideanCliffordAlgebra m}
    (hF : Continuous (sphereCoordinates F)) :
    ∫ u, cliffordC m (F u) ∂sphereMeasure m = cliffordC m (sphereIntegral F) := by
  rw [← cliffordCoordsC_coords, sphereIntegral, LinearEquiv.apply_symm_apply]
  exact (cliffordCoordsC m).integral_comp_comm (integrable_sphereMeasure_of_continuous hF)

/-! ## The `ℂ_m`-valued plane-wave integral -/

variable (m) in
/-- The primitive wavelet as a `ℂ_m`-valued function on `ℝᵐ = EuclideanSpace ℝ (Fin m)`. -/
def besselPrimitiveC (x : E) : V := cliffordC m (besselPrimitive m (WithLp.ofLp x))

/-- `1 − iξ ∈ ℂ_m`. -/
abbrev oneSubIVec (u : E) : V := cliffordC m 1 - Complex.I • cliffordC m (euclideanVec u)

/-- `1 + iξ ∈ ℂ_m`. -/
abbrev oneAddIVec (u : E) : V := cliffordC m 1 + Complex.I • cliffordC m (euclideanVec u)

theorem inner_eq_sum_mul (x u : E) : ⟪x, u⟫ = ∑ j, WithLp.ofLp x j * euclideanSpaceEquiv m u j := by
  simp [PiLp.inner_apply, mul_comm]

theorem continuous_sphereCoordinates_cos_add_sin (x : EuclideanPoint m) :
    Continuous (sphereCoordinates fun u : unitSphere m =>
      cos (∑ j, x j * euclideanSpaceEquiv m u j) • (1 : EuclideanCliffordAlgebra m) +
        sin (∑ j, x j * euclideanSpaceEquiv m u j) • ιₘ (euclideanSpaceEquiv m u)) := by
  have hι : Continuous fun u : unitSphere m => 𝔈 (ιₘ (euclideanSpaceEquiv m u)) :=
    (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ CliffordAlgebra.ι (euclideanQuadraticForm m))).continuous.comp
      ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val)
  have ht : Continuous fun u : unitSphere m => ∑ j, x j * euclideanSpaceEquiv m u j :=
    continuous_finsetSum _ fun j _ => continuous_const.mul
      ((continuous_apply j).comp ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val))
  show Continuous fun u : unitSphere m => 𝔈 (cos (∑ j, x j * euclideanSpaceEquiv m u j) • (1 : EuclideanCliffordAlgebra m) +
        sin (∑ j, x j * euclideanSpaceEquiv m u j) • ιₘ (euclideanSpaceEquiv m u))
  simp only [map_add, map_smul]
  exact ((continuous_cos.comp ht).smul continuous_const).add ((continuous_sin.comp ht).smul hι)

theorem continuous_sphereCoordinates_sin_sub_cos (x : EuclideanPoint m) :
    Continuous (sphereCoordinates fun u : unitSphere m =>
      sin (∑ j, x j * euclideanSpaceEquiv m u j) • (1 : EuclideanCliffordAlgebra m) -
        cos (∑ j, x j * euclideanSpaceEquiv m u j) • ιₘ (euclideanSpaceEquiv m u)) := by
  have hι : Continuous fun u : unitSphere m => 𝔈 (ιₘ (euclideanSpaceEquiv m u)) :=
    (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ CliffordAlgebra.ι (euclideanQuadraticForm m))).continuous.comp
      ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val)
  have ht : Continuous fun u : unitSphere m => ∑ j, x j * euclideanSpaceEquiv m u j :=
    continuous_finsetSum _ fun j _ => continuous_const.mul
      ((continuous_apply j).comp ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val))
  show Continuous fun u : unitSphere m => 𝔈 (sin (∑ j, x j * euclideanSpaceEquiv m u j) • (1 : EuclideanCliffordAlgebra m) -
        cos (∑ j, x j * euclideanSpaceEquiv m u j) • ιₘ (euclideanSpaceEquiv m u))
  simp only [map_sub, map_smul]
  exact ((continuous_sin.comp ht).smul continuous_const).sub ((continuous_cos.comp ht).smul hι)

/-- `e^{it}(1 − iξ) = (cos t + ξ sin t) + i(sin t − ξ cos t)` in `ℂ_m`. -/
theorem cexp_smul_oneSubIVec (t : ℝ) (u : E) :
    Complex.exp (Complex.I * t) • oneSubIVec u =
      cliffordC m (cos t • (1 : EuclideanCliffordAlgebra m) + sin t • ιₘ (euclideanSpaceEquiv m u)) +
        Complex.I • cliffordC m (sin t • (1 : EuclideanCliffordAlgebra m) - cos t • ιₘ (euclideanSpaceEquiv m u)) := by
  have he : Complex.exp (Complex.I * t) = (cos t : ℂ) + (sin t : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [he, map_add, map_sub, map_smul, map_smul, map_smul, map_smul, ← Complex.coe_smul, ← Complex.coe_smul,
    ← Complex.coe_smul, ← Complex.coe_smul]
  change _ • (cliffordC m 1 - Complex.I • cliffordC m (ιₘ (euclideanSpaceEquiv m u))) = _
  match_scalars <;> simp [Complex.ext_iff]

/-- **The plane-wave integral in `ℂ_m`** [BS02, §§4–5]:
`∫_{S^{m−1}} e^{i⟨x, ξ⟩}(1 − iξ) dσ(ξ) = (2π)^{m/2} φ(x)`. -/
theorem integral_sphere_cexp_smul_one_sub (hm : 0 < m) (x : E) :
    ∫ u : unitSphere m, Complex.exp (Complex.I * ⟪x, (u : E)⟫) • oneSubIVec (u : E) ∂sphereMeasure m =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • besselPrimitiveC m x := by
  simp_rw [cexp_smul_oneSubIVec, inner_eq_sum_mul]
  have h1 := integral_cliffordC_sphere (continuous_sphereCoordinates_cos_add_sin (WithLp.ofLp x))
  have h2 := integral_cliffordC_sphere (continuous_sphereCoordinates_sin_sub_cos (WithLp.ofLp x))
  rw [integral_add, integral_smul]
  · rw [h1, h2, sphereIntegral_cos_add_sin hm, sphereIntegral_sin_sub_cos, map_zero, smul_zero, add_zero,
      map_smul]
    rfl
  · exact integrable_sphereMeasure_of_continuous ((cliffordCoordsC m).continuous.comp
      (continuous_sphereCoordinates_cos_add_sin (WithLp.ofLp x)))
  · exact (integrable_sphereMeasure_of_continuous ((cliffordCoordsC m).continuous.comp
      (continuous_sphereCoordinates_sin_sub_cos (WithLp.ofLp x)))).smul Complex.I

/-- `φ(x) = (2π)^{−m/2} ∫_{S^{m−1}} e^{i⟨x, ξ⟩}(1 − iξ) dσ(ξ)`. -/
theorem besselPrimitiveC_eq_integral (hm : 0 < m) (x : E) :
    besselPrimitiveC m x = ((2 * π) ^ (-((m : ℝ) / 2)) : ℝ) •
      ∫ u : unitSphere m, Complex.exp (Complex.I * ⟪x, (u : E)⟫) • oneSubIVec (u : E) ∂sphereMeasure m := by
  rw [integral_sphere_cexp_smul_one_sub hm, smul_smul, ← rpow_add (by positivity), neg_add_cancel, rpow_zero,
    one_smul]

/-! ## Fourier inversion and Fubini -/

/-- **Fourier inversion** in the paper's convention: `∫ e^{i⟨x, y⟩} f̂(x) dx = (2π)ᵐ f(y)`. -/
theorem integral_cexp_smul_cliffordHat (f : 𝓢(E, V)) (y : E) :
    ∫ x, Complex.exp (Complex.I * ⟪x, y⟫) • cliffordHat f x = ((2 * π) ^ m : ℝ) • f y := by
  have h0 : 𝓕⁻ (𝓕 f) = f := FourierTransform.fourierInv_fourier_eq f
  have h := congrArg (fun χ : 𝓢(E, V) => χ y) h0
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at h
  have hc := Measure.integral_comp_smul (volume : Measure E)
    (fun x => Complex.exp (Complex.I * ⟪x, y⟫) • cliffordHat f x) (2 * π)
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at hc
  have hpt : ∀ v : E, Complex.exp (Complex.I * ⟪(2 * π) • v, y⟫) • cliffordHat f ((2 * π) • v) =
      Complex.exp (((2 * π * ⟪v, y⟫ : ℝ) : ℂ) * Complex.I) • 𝓕 f v := fun v => by
    rw [fourier_eq_cliffordHat, real_inner_smul_left]
    congr 2
    push_cast; ring
  simp_rw [hpt] at hc
  rw [h] at hc
  rw [hc, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

theorem integrable_cexp_smul_cliffordHat (f : 𝓢(E, V)) (y : E) :
    Integrable fun x => Complex.exp (Complex.I * ⟪x, y⟫) • cliffordHat f x :=
  Integrable.mono' (integrable_cliffordHat f).norm
    (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)))).smul (continuous_cliffordHat f)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul])

/-- **Fubini over `ℝᵐ × S^{m−1}`**: for a continuous `w` on the sphere and a continuous bilinear `L`,
`∫ L(∫ e^{i⟨x, cξ⟩} w(ξ) dσ(ξ), f̂(x)) dx = (2π)ᵐ ∫ L(w(ξ), f(cξ)) dσ(ξ)`. -/
theorem integral_bilin_sphere_cexp (L : V →L[ℂ] V →L[ℂ] V) {w : unitSphere m → V} (hw : Continuous w)
    (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, L (∫ u, Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • w u ∂sphereMeasure m) (cliffordHat f x) =
      ((2 * π) ^ m : ℝ) • ∫ u, L (w u) (f (c • (u : E))) ∂sphereMeasure m := by
  have : CompactSpace (unitSphere m) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hf := integrable_cliffordHat f
  have he : ∀ x : E, Continuous fun u : unitSphere m => Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) :=
    fun x => Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.inner (continuous_subtype_val.const_smul c))))
  have hcont : Continuous fun p : E × unitSphere m =>
      Complex.exp (Complex.I * ⟪p.1, c • (p.2 : E)⟫) • L (w p.2) (cliffordHat f p.1) := by
    refine (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.inner ((continuous_subtype_val.comp continuous_snd).const_smul c))))).smul ?_
    exact L.continuous₂.comp ((hw.comp continuous_snd).prodMk ((continuous_cliffordHat f).comp continuous_fst))
  obtain ⟨C, hC⟩ := (isCompact_univ.image hw).isBounded.exists_norm_le
  have hint : Integrable (fun p : E × unitSphere m =>
      Complex.exp (Complex.I * ⟪p.1, c • (p.2 : E)⟫) • L (w p.2) (cliffordHat f p.1))
      ((volume : Measure E).prod (sphereMeasure m)) := by
    refine Integrable.mono' ((hf.norm.const_mul (‖L‖ * C)).mul_prod (integrable_const (1 : ℝ)))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_smul, Complex.norm_exp_I_mul_ofReal, one_mul, mul_one]
    calc ‖L (w p.2) (cliffordHat f p.1)‖ ≤ ‖L‖ * ‖w p.2‖ * ‖cliffordHat f p.1‖ := L.le_opNorm₂ _ _
      _ ≤ ‖L‖ * C * ‖cliffordHat f p.1‖ := by
        gcongr; exact hC _ ⟨p.2, mem_univ _, rfl⟩
  have h1 : ∀ x : E, L (∫ u, Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • w u ∂sphereMeasure m) (cliffordHat f x) =
      ∫ u, Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • L (w u) (cliffordHat f x) ∂sphereMeasure m := fun x => by
    have hi : Integrable (fun u : unitSphere m => Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • w u)
        (sphereMeasure m) :=
      integrable_sphereMeasure_of_continuous ((he x).smul hw)
    rw [← ContinuousLinearMap.flip_apply, ← (L.flip (cliffordHat f x)).integral_comp_comm hi]
    simp [map_smul]
  simp_rw [h1]
  rw [integral_integral_swap hint]
  have h2 : ∀ u : unitSphere m, ∫ x, Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • L (w u) (cliffordHat f x) =
      ((2 * π) ^ m : ℝ) • L (w u) (f (c • (u : E))) := fun u => by
    have : ∫ x, Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • L (w u) (cliffordHat f x) =
        L (w u) (∫ x, Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • cliffordHat f x) := by
      rw [← (L (w u)).integral_comp_comm (integrable_cexp_smul_cliffordHat f _)]
      simp [map_smul]
    rw [this, integral_cexp_smul_cliffordHat, ContinuousLinearMap.map_smul_of_tower]
  simp_rw [h2]
  rw [integral_smul]

/-! ## The Fourier transform of `φ` -/

/-- **`⟨φ̂(λ·), f⟩ = (2π)^{m/2} ∫_{S^{m−1}} (1 − iξ) f(λξ) dσ(ξ)`** [BS02, §4]:
`∫ φ(λx) f̂(x) dx`, for `ℂ_m`-valued Schwartz `f`. -/
theorem integral_besselPrimitiveC_mul_cliffordHat (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, cliffordCoordMul (besselPrimitiveC m (c • x)) (cliffordHat f x) =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, cliffordCoordMul (oneSubIVec (u : E))
        (f (c • (u : E))) ∂sphereMeasure m := by
  have hw : Continuous fun u : unitSphere m => oneSubIVec (u : E) := by
    have : Continuous fun u : E => cliffordC m (euclideanVec u) :=
      (LinearMap.toContinuousLinearMap ((cliffordC m) ∘ₗ ((CliffordAlgebra.ι (euclideanQuadraticForm m)) ∘ₗ
        (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap))).continuous
    exact continuous_const.sub ((this.comp continuous_subtype_val).const_smul Complex.I)
  have hpt : ∀ x : E, cliffordCoordMul (besselPrimitiveC m (c • x)) (cliffordHat f x) =
      ((2 * π) ^ (-((m : ℝ) / 2)) : ℝ) • cliffordCoordMulL m (∫ u : unitSphere m,
        Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • oneSubIVec (u : E) ∂sphereMeasure m) (cliffordHat f x) := by
    intro x
    rw [besselPrimitiveC_eq_integral hm]
    simp_rw [real_inner_smul_left, real_inner_smul_right]
    rw [cliffordCoordMul_real_smul_left]
    rfl
  simp_rw [hpt]
  rw [integral_smul, integral_bilin_sphere_cexp _ hw, smul_smul, ← rpow_natCast,
    ← rpow_add (by positivity)]
  congr 2
  ring

theorem continuous_oneSubIVec : Continuous fun u : unitSphere m => oneSubIVec (u : E) := by
  have : Continuous fun u : E => cliffordC m (euclideanVec u) :=
    (LinearMap.toContinuousLinearMap ((cliffordC m) ∘ₗ ((CliffordAlgebra.ι (euclideanQuadraticForm m)) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap))).continuous
  exact continuous_const.sub ((this.comp continuous_subtype_val).const_smul Complex.I)

/-- `σ` is invariant under `ξ ↦ −ξ`, for `ℂ_m`-valued integrands. -/
theorem integral_sphere_comp_neg (F : E → V) :
    ∫ u : unitSphere m, F (-(u : E)) ∂sphereMeasure m = ∫ u : unitSphere m, F (u : E) ∂sphereMeasure m :=
  integral_comp_linearIsometrySphereHomeomorph (n := m) (LinearIsometryEquiv.neg ℝ)
    (fun u : unitSphere m => F (u : E))

/-- `∫_{S^{m−1}} ξ dσ(ξ) = 0`. -/
theorem integral_sphere_cliffordC_euclideanVec :
    ∫ u : unitSphere m, cliffordC m (euclideanVec (u : E)) ∂sphereMeasure m = 0 := by
  have h := integral_sphere_comp_neg (m := m) fun u => cliffordC m (euclideanVec u)
  simp only [euclideanVec, WithLp.ofLp_neg, map_neg, integral_neg] at h
  simp only [euclideanVec]
  have h2 : (2 : ℝ) • ∫ u : unitSphere m, cliffordC m (ιₘ (WithLp.ofLp (u : E))) ∂sphereMeasure m = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **`⟨φ̂(λ·), f⟩` with `f` on the left**: `∫ f̂(x) φ(λx) dx = (2π)^{m/2} ∫ f(λξ)(1 − iξ) dσ(ξ)`. -/
theorem integral_cliffordHat_mul_besselPrimitiveC (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, cliffordCoordMul (cliffordHat f x) (besselPrimitiveC m (c • x)) =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, cliffordCoordMul (f (c • (u : E)))
        (oneSubIVec (u : E)) ∂sphereMeasure m := by
  have hpt : ∀ x : E, cliffordCoordMul (cliffordHat f x) (besselPrimitiveC m (c • x)) =
      ((2 * π) ^ (-((m : ℝ) / 2)) : ℝ) • (cliffordCoordMulL m).flip (∫ u : unitSphere m,
        Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • oneSubIVec (u : E) ∂sphereMeasure m) (cliffordHat f x) := by
    intro x
    rw [besselPrimitiveC_eq_integral hm]
    simp_rw [real_inner_smul_left, real_inner_smul_right]
    rw [cliffordCoordMul_real_smul_right]
    rfl
  simp_rw [hpt]
  rw [integral_smul, integral_bilin_sphere_cexp _ continuous_oneSubIVec, smul_smul, ← rpow_natCast,
    ← rpow_add (by positivity)]
  congr 2
  ring

variable (m) in
/-- The conjugate `φ̄` as a `ℂ_m`-valued function on `ℝᵐ`. -/
def besselPrimitiveConjC (x : E) : V := cliffordC m (cliffordConj (besselPrimitive m (WithLp.ofLp x)))

theorem besselPrimitiveConjC_eq (x : E) : besselPrimitiveConjC m x = besselPrimitiveC m (-x) := by
  rw [besselPrimitiveConjC, besselPrimitive_conj, besselPrimitiveC, WithLp.ofLp_neg]

theorem oneSubIVec_neg (u : E) : oneSubIVec (-u) = oneAddIVec u := by
  simp [euclideanVec, WithLp.ofLp_neg, map_neg, sub_eq_add_neg]

theorem oneAddIVec_neg (u : E) : oneAddIVec (-u) = oneSubIVec u := by
  simp [euclideanVec, WithLp.ofLp_neg, map_neg, sub_eq_add_neg]

/-- **`⟨φ̄̂(λ·), f⟩ = (2π)^{m/2} ∫_{S^{m−1}} (1 + iξ) f(λξ) dσ(ξ)`** [BS02, §4]. -/
theorem integral_besselPrimitiveConjC_mul_cliffordHat (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, cliffordCoordMul (besselPrimitiveConjC m (c • x)) (cliffordHat f x) =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, cliffordCoordMul (oneAddIVec (u : E))
        (f (c • (u : E))) ∂sphereMeasure m := by
  simp_rw [besselPrimitiveConjC_eq, ← neg_smul]
  rw [integral_besselPrimitiveC_mul_cliffordHat hm]
  congr 1
  rw [← integral_sphere_comp_neg (fun u => cliffordCoordMul (oneAddIVec u) (f (c • u)))]
  simp_rw [oneAddIVec_neg, smul_neg, neg_smul]

/-- `∫ f̂(x) φ̄(λx) dx = (2π)^{m/2} ∫ f(λξ)(1 + iξ) dσ(ξ)`. -/
theorem integral_cliffordHat_mul_besselPrimitiveConjC (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, cliffordCoordMul (cliffordHat f x) (besselPrimitiveConjC m (c • x)) =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, cliffordCoordMul (f (c • (u : E)))
        (oneAddIVec (u : E)) ∂sphereMeasure m := by
  simp_rw [besselPrimitiveConjC_eq, ← neg_smul]
  rw [integral_cliffordHat_mul_besselPrimitiveC hm]
  congr 1
  rw [← integral_sphere_comp_neg (fun u => cliffordCoordMul (f (c • u)) (oneAddIVec u))]
  simp_rw [oneAddIVec_neg, smul_neg, neg_smul]

/-! ## The Fourier transform of `A(r)` -/

theorem cliffordC_euclideanVec_empty (u : E) : cliffordC m (euclideanVec u) ∅ = 0 := by
  rw [cliffordC_apply]
  change ((cliffordScalarCoord m (ιₘ (WithLp.ofLp u)) : ℝ) : ℂ) = 0
  simp [cliffordScalarCoord_ι]

theorem besselPrimitiveC_empty (x : E) :
    besselPrimitiveC m x ∅ = (besselProfileA m (euclideanNormSq (WithLp.ofLp x)) : ℂ) := by
  rw [besselPrimitiveC, cliffordC_apply, besselPrimitive_apply]
  change ((cliffordScalarCoord m _ : ℝ) : ℂ) = _
  simp [cliffordScalarCoord_one, cliffordScalarCoord_ι]

/-- **The scalar plane-wave integral** [BS02, §4]:
`∫_{S^{m−1}} e^{i⟨x, η⟩} dσ(η) = (2π)^{m/2} A(|x|)`, `A(r) = r^{1−m/2} J_{m/2−1}(r)`. -/
theorem integral_sphere_cexp (hm : 0 < m) (x : E) :
    ∫ u : unitSphere m, Complex.exp (Complex.I * ⟪x, (u : E)⟫) ∂sphereMeasure m =
      (((2 * π) ^ ((m : ℝ) / 2) * besselProfileA m (‖x‖ ^ 2) : ℝ) : ℂ) := by
  have h := congrArg (fun v : V => v ∅) (integral_sphere_cexp_smul_one_sub hm x)
  simp only at h
  have hint : Integrable (fun u : unitSphere m => Complex.exp (Complex.I * ⟪x, (u : E)⟫) • oneSubIVec (u : E))
      (sphereMeasure m) := integrable_sphereMeasure_of_continuous (by
    have : Continuous fun u : unitSphere m => Complex.exp (Complex.I * ⟪x, (u : E)⟫) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_subtype_val)))
    exact this.smul continuous_oneSubIVec)
  have h3 : ∫ u : unitSphere m, (Complex.exp (Complex.I * ⟪x, (u : E)⟫) • oneSubIVec (u : E)) ∅ ∂sphereMeasure m =
      (∫ u : unitSphere m, Complex.exp (Complex.I * ⟪x, (u : E)⟫) • oneSubIVec (u : E) ∂sphereMeasure m) ∅ :=
    (EuclideanSpace.proj (𝕜 := ℂ) (∅ : Finset (Fin m))).integral_comp_comm hint
  rw [← h3] at h
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, cliffordC_one_empty,
    cliffordC_euclideanVec_empty, mul_zero, sub_zero, mul_one, besselPrimitiveC_empty] at h
  rw [h, norm_sq_eq_euclideanNormSq_ofLp, Complex.real_smul]
  push_cast
  ring

/-- **The Bessel integral** [BS02, §4, p. 7]: for `λ, r > 0` and `ω ∈ S^{m−1}`,
`∫_{S^{m−1}} exp(−irλ⟨ω, η⟩) dη = (2π)^{m/2} J_{m/2−1}(λr)/(λ^{m/2−1} r^{m/2−1})`. -/
theorem integral_sphere_cexp_neg_besselJ (hm : 0 < m) (ω : unitSphere m) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    ∫ u : unitSphere m, Complex.exp (-(Complex.I * (r * c * ⟪(ω : E), (u : E)⟫))) ∂sphereMeasure m =
      (((2 * π) ^ ((m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) (c * r) /
        (c ^ ((m : ℝ) / 2 - 1) * r ^ ((m : ℝ) / 2 - 1)) : ℝ) : ℂ) := by
  have hω : ‖(ω : E)‖ = 1 := by simp
  have h := integral_sphere_cexp hm (-(r * c) • (ω : E))
  simp only [real_inner_smul_left, norm_smul, norm_neg, Real.norm_eq_abs, hω, mul_one] at h
  rw [abs_of_pos (by positivity)] at h
  have he : ∀ u : unitSphere m, Complex.exp (-(Complex.I * (r * c * ⟪(ω : E), (u : E)⟫))) =
      Complex.exp (Complex.I * ((-(r * c) * ⟪(ω : E), (u : E)⟫ : ℝ) : ℂ)) := fun u => by
    congr 1; push_cast; ring
  simp_rw [he, h, besselProfileA_sq hm (by positivity : 0 < r * c)]
  congr 1
  rw [mul_comm r c, mul_rpow hc.le hr.le, show 1 - (m : ℝ) / 2 = -((m : ℝ) / 2 - 1) by ring,
    rpow_neg hc.le, rpow_neg hr.le]
  field_simp

/-- `λ^{1−m/2} r^{1−m/2} J_{m/2−1}(λr) = A(λr)`, `λ, r > 0`. -/
theorem rpow_mul_rpow_mul_besselJ (hm : 0 < m) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    c ^ (1 - (m : ℝ) / 2) * (r ^ (1 - (m : ℝ) / 2) * besselJ ((m : ℝ) / 2 - 1) (c * r)) =
      besselProfileA m ((c * r) ^ 2) := by
  rw [besselProfileA_sq hm (mul_pos hc hr), mul_rpow hc.le hr.le]
  ring

/-- **`⟨Â(λ·), f⟩ = (2π)^{m/2} ∫_{S^{m−1}} f(λη) dσ(η)`** [BS02, §4, p. 8]. -/
theorem integral_besselProfileA_smul_cliffordHat (hm : 0 < m) (f : 𝓢(E, V)) (c : ℝ) :
    ∫ x, (besselProfileA m ((c * ‖x‖) ^ 2) : ℂ) • cliffordHat f x =
      ((2 * π) ^ ((m : ℝ) / 2) : ℝ) • ∫ u : unitSphere m, f (c • (u : E)) ∂sphereMeasure m := by
  have hw : Continuous fun _ : unitSphere m => cliffordC m 1 := continuous_const
  have hpt : ∀ x : E, (besselProfileA m ((c * ‖x‖) ^ 2) : ℂ) • cliffordHat f x =
      ((2 * π) ^ (-((m : ℝ) / 2)) : ℝ) • cliffordCoordMulL m (∫ u : unitSphere m,
        Complex.exp (Complex.I * ⟪x, c • (u : E)⟫) • cliffordC m 1 ∂sphereMeasure m) (cliffordHat f x) := by
    intro x
    have hi : ∀ u : unitSphere m, ⟪x, c • (u : E)⟫ = ⟪c • x, (u : E)⟫ := fun u => by
      rw [real_inner_smul_left, real_inner_smul_right]
    simp_rw [hi]
    have hcx : (|c| * ‖x‖) ^ 2 = (c * ‖x‖) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
    rw [integral_smul_const, integral_sphere_cexp hm, norm_smul, Real.norm_eq_abs, hcx,
      map_smul, smul_apply]
    change _ = _ • (_ • cliffordCoordMul (cliffordC m 1) (cliffordHat f x))
    rw [cliffordCoordMul_cliffordC_one_left, ← Complex.coe_smul, smul_smul]
    congr 1
    push_cast
    rw [← mul_assoc, ← Complex.ofReal_mul, ← rpow_add (by positivity), neg_add_cancel, rpow_zero]
    simp
  simp_rw [hpt]
  rw [integral_smul, integral_bilin_sphere_cexp _ hw]
  change _ • ((2 * π) ^ m • ∫ u : unitSphere m, cliffordCoordMul (cliffordC m 1) (f (c • (u : E))) ∂sphereMeasure m) = _
  simp_rw [cliffordCoordMul_cliffordC_one_left]
  rw [smul_smul, ← rpow_natCast, ← rpow_add (by positivity)]
  congr 2
  ring

theorem cliffordC_euclideanVec_mul_self (u : E) :
    cliffordCoordMul (cliffordC m (euclideanVec u)) (cliffordC m (euclideanVec u)) = -(‖u‖ ^ 2 : ℝ) • cliffordC m 1 := by
  rw [cliffordCoordMul_cliffordC, euclideanVec, ι_mul_ι_self, map_smul, norm_sq_eq_euclideanNormSq_ofLp, neg_smul]

/-- `(1 − iξ)(1 + iξ) = 0` for `|ξ| = 1`. -/
theorem oneSubIVec_mul_oneAddIVec {u : E} (hu : ‖u‖ = 1) : cliffordCoordMul (oneSubIVec u) (oneAddIVec u) = 0 := by
  have e1 : cliffordCoordMulL m (cliffordC m 1) (cliffordC m 1) = cliffordC m 1 :=
    cliffordCoordMul_cliffordC_one_left _
  have e2 : cliffordCoordMulL m (cliffordC m (euclideanVec u)) (cliffordC m 1) = cliffordC m (euclideanVec u) := by
    change cliffordCoordMul _ _ = _
    rw [cliffordCoordMul_cliffordC, mul_one]
  have e3 : cliffordCoordMulL m (cliffordC m 1) (cliffordC m (euclideanVec u)) = cliffordC m (euclideanVec u) :=
    cliffordCoordMul_cliffordC_one_left _
  have e4 : cliffordCoordMulL m (cliffordC m (euclideanVec u)) (cliffordC m (euclideanVec u)) =
      -(‖u‖ ^ 2 : ℝ) • cliffordC m 1 := cliffordC_euclideanVec_mul_self u
  simp only [oneSubIVec, oneAddIVec, cliffordCoordMul, map_sub, map_add, map_smul, sub_apply,
    FunLike.coe_smul, Pi.smul_apply, e1, e2, e3, e4, hu]
  rw [← Complex.coe_smul]
  match_scalars <;> simp

/-- `(1 + iξ)(1 − iξ) = 0` for `|ξ| = 1`. -/
theorem oneAddIVec_mul_oneSubIVec {u : E} (hu : ‖u‖ = 1) : cliffordCoordMul (oneAddIVec u) (oneSubIVec u) = 0 := by
  have h := oneSubIVec_mul_oneAddIVec (u := -u) (by rwa [norm_neg])
  rwa [oneSubIVec_neg, oneAddIVec_neg] at h

/-- **`φ̂(y)(1 + iy) = 0`** [BS02, §4]: `⟨φ̂, (1 + iy) f⟩ = 0` for Schwartz `f`, `g = (1 + iy) f`. -/
theorem integral_besselPrimitiveC_mul_cliffordHat_oneAddIVec (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (oneAddIVec y) (f y)) :
    ∫ x, cliffordCoordMul (besselPrimitiveC m x) (cliffordHat g x) = 0 := by
  have h := integral_besselPrimitiveC_mul_cliffordHat hm g 1
  simp only [one_smul] at h
  rw [h]
  simp_rw [hg, ← cliffordCoordMul_assoc, oneSubIVec_mul_oneAddIVec (norm_coe_unitSphere _)]
  simp [cliffordCoordMul]

/-- **`(1 + iy)φ̂(y) = 0`** [BS02, §4]: `⟨f(1 + iy), φ̂⟩ = 0`, with `f` on the left. -/
theorem integral_cliffordHat_oneAddIVec_mul_besselPrimitiveC (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (f y) (oneAddIVec y)) :
    ∫ x, cliffordCoordMul (cliffordHat g x) (besselPrimitiveC m x) = 0 := by
  have h := integral_cliffordHat_mul_besselPrimitiveC hm g 1
  simp only [one_smul] at h
  rw [h]
  simp_rw [hg, cliffordCoordMul_assoc, oneAddIVec_mul_oneSubIVec (norm_coe_unitSphere _)]
  simp [cliffordCoordMul]

/-- **`φ̄̂(y)(1 − iy) = 0`** [BS02, §4]. -/
theorem integral_besselPrimitiveConjC_mul_cliffordHat_oneSubIVec (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (oneSubIVec y) (f y)) :
    ∫ x, cliffordCoordMul (besselPrimitiveConjC m x) (cliffordHat g x) = 0 := by
  have h := integral_besselPrimitiveConjC_mul_cliffordHat hm g 1
  simp only [one_smul] at h
  rw [h]
  simp_rw [hg, ← cliffordCoordMul_assoc, oneAddIVec_mul_oneSubIVec (norm_coe_unitSphere _)]
  simp [cliffordCoordMul]

/-- **`(1 − iy)φ̄̂(y) = 0`** [BS02, §4]. -/
theorem integral_cliffordHat_oneSubIVec_mul_besselPrimitiveConjC (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (f y) (oneSubIVec y)) :
    ∫ x, cliffordCoordMul (cliffordHat g x) (besselPrimitiveConjC m x) = 0 := by
  have h := integral_cliffordHat_mul_besselPrimitiveConjC hm g 1
  simp only [one_smul] at h
  rw [h]
  simp_rw [hg, cliffordCoordMul_assoc, oneSubIVec_mul_oneAddIVec (norm_coe_unitSphere _)]
  simp [cliffordCoordMul]

/-- **`φ̂(λ·) = (1 − (1/λ) iu) Â(λ·)`** [BS02, §4]: `⟨φ̂(λ·), f⟩ = ⟨Â(λ·), (1 − (1/λ) iu) f⟩`, `λ ≠ 0`. -/
theorem integral_besselPrimitiveC_eq_besselProfileA (hm : 0 < m) {c : ℝ} (hc : c ≠ 0) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (cliffordC m 1 - (Complex.I / c) • cliffordC m (euclideanVec y)) (f y)) :
    ∫ x, cliffordCoordMul (besselPrimitiveC m (c • x)) (cliffordHat f x) =
      ∫ x, (besselProfileA m ((c * ‖x‖) ^ 2) : ℂ) • cliffordHat g x := by
  rw [integral_besselPrimitiveC_mul_cliffordHat hm, integral_besselProfileA_smul_cliffordHat hm]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [hg]
  congr 1
  simp only [euclideanVec, WithLp.ofLp_smul, map_smul]
  rw [← Complex.coe_smul, smul_smul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hc)]
  rfl

/-- **`φ̄̂(λ·) = (1 + (1/λ) iu) Â(λ·)`** [BS02, §4], `λ ≠ 0`. -/
theorem integral_besselPrimitiveConjC_eq_besselProfileA (hm : 0 < m) {c : ℝ} (hc : c ≠ 0) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = cliffordCoordMul (cliffordC m 1 + (Complex.I / c) • cliffordC m (euclideanVec y)) (f y)) :
    ∫ x, cliffordCoordMul (besselPrimitiveConjC m (c • x)) (cliffordHat f x) =
      ∫ x, (besselProfileA m ((c * ‖x‖) ^ 2) : ℂ) • cliffordHat g x := by
  rw [integral_besselPrimitiveConjC_mul_cliffordHat hm, integral_besselProfileA_smul_cliffordHat hm]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [hg]
  congr 1
  simp only [euclideanVec, WithLp.ofLp_smul, map_smul]
  rw [← Complex.coe_smul, smul_smul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.2 hc)]
  rfl

/-- **`(1 − ρ²) Â = 0`** [BS02, §4]: `⟨Â, (1 − |y|²) f⟩ = 0`. -/
theorem integral_besselProfileA_smul_cliffordHat_one_sub (hm : 0 < m) {f g : 𝓢(E, V)}
    (hg : ∀ y, g y = ((1 - ‖y‖ ^ 2 : ℝ) : ℂ) • f y) :
    ∫ x, (besselProfileA m ((1 * ‖x‖) ^ 2) : ℂ) • cliffordHat g x = 0 := by
  rw [integral_besselProfileA_smul_cliffordHat hm]
  simp [hg]

/-- **The Fourier transform of the Fourier kernel** [BS02, §4]: `(e^{−i⟨·, u⟩})^ = (2π)ᵐ δ(y + u)`,
i.e. `∫ e^{−i⟨x, u⟩} f̂(x) dx = (2π)ᵐ f(−u)`. -/
theorem integral_cexp_neg_smul_cliffordHat (f : 𝓢(E, V)) (u : E) :
    ∫ x, Complex.exp (-(Complex.I * ⟪x, u⟫)) • cliffordHat f x = ((2 * π) ^ m : ℝ) • f (-u) := by
  rw [← integral_cexp_smul_cliffordHat]
  simp [inner_neg_right]

variable (m) in
/-- **The spherical mean** `f̃(λ) = (1/a_m) ∫_{S^{m−1}} f(λη) dσ(η)` [BS02, §4]. -/
def sphericalMeanC (f : E → V) (c : ℝ) : V :=
  ((sphereMeasure m).real univ)⁻¹ • ∫ u : unitSphere m, f (c • (u : E)) ∂sphereMeasure m

/-- **`⟨Â, f⟩ = (2π)^{m/2} a_m f̃(1)`** [BS02, §4]. -/
theorem integral_besselProfileA_smul_cliffordHat_eq_sphericalMean (hm : 0 < m) (f : 𝓢(E, V)) :
    ∫ x, (besselProfileA m ((1 * ‖x‖) ^ 2) : ℂ) • cliffordHat f x =
      ((2 * π) ^ ((m : ℝ) / 2) * (sphereMeasure m).real univ : ℝ) • sphericalMeanC m f 1 := by
  rw [integral_besselProfileA_smul_cliffordHat hm, sphericalMeanC, smul_smul, mul_assoc,
    mul_inv_cancel₀ (sphereMeasure_real_univ_pos hm).ne', mul_one]

/-! ## Erratum -/

theorem cliffordHermiteWaveletC_zero_apply (x : E) :
    cliffordHermiteWaveletC m 0 x = (Real.exp (-(‖x‖ ^ 2) / 2) : ℂ) • cliffordC m 1 := by
  rw [cliffordHermiteWaveletC_apply, cliffordHermiteWavelet, (cliffordHermiteRadial_le_four _).1, map_smul,
    norm_sq_eq_euclideanNormSq_ofLp, Complex.coe_smul]

/-- **The printed `⟨φ̂(λ·), f⟩` fails** [BS02, §4, p. 8]: the display
`φ̂(λx)(u) = (1 − (1/λ) iu) ∫_{S^{m−1}} δ(λη + u) dη`, i.e.
`⟨φ̂(λ·), f⟩ = ∫_{S^{m−1}} (1 − iξ) f(λξ) dσ(ξ)`, lacks the factor `(2π)^{m/2}`; refuted by the
Gaussian at `λ = 1`. -/
theorem not_forall_integral_besselPrimitiveC_printed (hm : 0 < m) :
    ¬ ∀ (f : 𝓢(E, V)) (c : ℝ), ∫ x, cliffordCoordMul (besselPrimitiveC m (c • x)) (cliffordHat f x) =
      ∫ u : unitSphere m, cliffordCoordMul (oneSubIVec (u : E)) (f (c • (u : E))) ∂sphereMeasure m := by
  intro h
  have h1 := h (cliffordHermiteWaveletC m 0) 1
  rw [integral_besselPrimitiveC_mul_cliffordHat hm] at h1
  set X := ∫ u : unitSphere m, cliffordCoordMul (oneSubIVec (u : E)) (cliffordHermiteWaveletC m 0 ((1 : ℝ) • (u : E)))
    ∂sphereMeasure m
  have hpt : ∀ u : unitSphere m, cliffordCoordMul (oneSubIVec (u : E))
      (cliffordHermiteWaveletC m 0 ((1 : ℝ) • (u : E))) = (Real.exp (-1 / 2) : ℂ) • oneSubIVec (u : E) := fun u => by
    rw [one_smul, cliffordHermiteWaveletC_zero_apply, norm_coe_unitSphere, one_pow]
    have e : cliffordCoordMulL m (oneSubIVec (u : E)) (cliffordC m 1) = oneSubIVec (u : E) :=
      cliffordCoordMul_cliffordC_one_right _
    change cliffordCoordMulL m _ (_ • _) = _
    rw [map_smul, e]
  have hcv : Continuous fun u : E => cliffordC m (euclideanVec u) :=
    (LinearMap.toContinuousLinearMap ((cliffordC m) ∘ₗ ((CliffordAlgebra.ι (euclideanQuadraticForm m)) ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap))).continuous
  have hX : X = (Real.exp (-1 / 2) : ℂ) • (((sphereMeasure m).real univ : ℝ) • cliffordC m 1) := by
    have hi2 : Integrable (fun u : unitSphere m => Complex.I • cliffordC m (euclideanVec (u : E)))
        (sphereMeasure m) :=
      integrable_sphereMeasure_of_continuous ((hcv.comp continuous_subtype_val).const_smul Complex.I)
    simp only [X, hpt, oneSubIVec]
    rw [integral_smul, integral_sub (integrable_const _) hi2, integral_const, integral_smul,
      integral_sphere_cliffordC_euclideanVec, smul_zero, sub_zero]
  rw [hX] at h1
  have h2 := congrArg (fun v : V => v ∅) h1
  simp only [PiLp.smul_apply, cliffordC_one_empty, smul_eq_mul, Complex.real_smul, mul_one] at h2
  have hne : (Real.exp (-1 / 2) : ℂ) * (((sphereMeasure m).real univ : ℝ) : ℂ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (by exact_mod_cast (sphereMeasure_real_univ_pos hm).ne')
  have h3 : (((2 * π) ^ ((m : ℝ) / 2) : ℝ) : ℂ) = 1 :=
    mul_right_cancel₀ hne (by rw [one_mul]; exact h2)
  have h4 : (2 * π) ^ ((m : ℝ) / 2) = 1 := by exact_mod_cast h3
  have h5 : 1 < (2 * π) ^ ((m : ℝ) / 2) :=
    Real.one_lt_rpow (by linarith [Real.pi_gt_three]) (by positivity)
  linarith

/-! ## `φ ∉ L²` -/

section NotL2

open Filter Topology
open scoped ContDiff

/-- The bump `η` on the line: `1` on `[−1/2, 1/2]`, supported in `]−1, 1[`. -/
def besselShellProfile : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

variable (m) in
/-- The scalar bump `η((|x|² − 1)/r)` concentrated near the unit sphere. -/
def besselShellBump (r : ℝ) (x : E) : V := besselShellProfile ((‖x‖ ^ 2 - 1) / r) • cliffordC m 1

theorem contDiff_besselShellBump (r : ℝ) : ContDiff ℝ ∞ (besselShellBump m r) := by
  unfold besselShellBump
  have h : ContDiff ℝ ∞ fun x : E => (‖x‖ ^ 2 - 1) / r :=
    ((contDiff_norm_sq ℝ).sub contDiff_const).div_const r
  exact (besselShellProfile.contDiff.comp h).smul contDiff_const

theorem besselShellBump_eq_zero {r : ℝ} (hr : 0 < r) {x : E} (hx : r ≤ |‖x‖ ^ 2 - 1|) :
    besselShellBump m r x = 0 := by
  rw [besselShellBump, besselShellProfile.zero_of_le_dist, zero_smul]
  change 1 ≤ dist ((‖x‖ ^ 2 - 1) / r) 0
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hr, le_div_iff₀ hr, one_mul]
  exact hx

theorem hasCompactSupport_besselShellBump {r : ℝ} (hr : 0 < r) : HasCompactSupport (besselShellBump m r) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (1 + r)) fun x hx => ?_
  apply besselShellBump_eq_zero hr
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
  have h1 : (1 + r) ^ 2 < ‖x‖ ^ 2 := by
    exact pow_lt_pow_left₀ hx (by positivity) two_ne_zero
  rw [abs_of_nonneg (by nlinarith)]
  nlinarith

theorem besselShellBump_of_norm_eq_one (r : ℝ) {x : E} (hx : ‖x‖ = 1) : besselShellBump m r x = cliffordC m 1 := by
  rw [besselShellBump, hx, one_pow, sub_self, zero_div,
    besselShellProfile.one_of_mem_closedBall (by simp [besselShellProfile]), one_smul]

theorem norm_besselShellBump_le (r : ℝ) (x : E) :
    ‖besselShellBump m r x‖ ≤ ‖cliffordC m 1‖ := by
  rw [besselShellBump, norm_smul, Real.norm_eq_abs, abs_of_nonneg besselShellProfile.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) besselShellProfile.le_one

theorem measurableSet_besselShellSet (r : ℝ) : MeasurableSet {x : E | |‖x‖ ^ 2 - 1| < r} :=
  measurableSet_lt (by fun_prop) measurable_const

/-- The shells `{||x|² − 1| < r}` shrink to the unit sphere, of measure zero. -/
theorem tendsto_volume_besselShellSet (hm : 1 ≤ m) :
    Tendsto (fun r : ℝ => (volume : Measure E) {x : E | |‖x‖ ^ 2 - 1| < r}) (𝓝[>] 0) (𝓝 0) := by
  have : NeZero m := ⟨by omega⟩
  have h := tendsto_measure_biInter_gt (μ := (volume : Measure E)) (s := fun r : ℝ => {x : E | |‖x‖ ^ 2 - 1| < r})
    (a := 0) (fun r _ => (measurableSet_besselShellSet r).nullMeasurableSet)
    (fun i j _ hij x hx => lt_of_lt_of_le hx hij)
    ⟨1, one_pos, (measure_mono (s := {x : E | |‖x‖ ^ 2 - 1| < 1}) (t := Metric.closedBall (0 : E) 2)
      (fun x hx => by
        simp only [mem_ofPred_eq, abs_lt] at hx
        simp only [Metric.mem_closedBall, dist_zero_right]
        nlinarith [norm_nonneg x])).trans_lt measure_closedBall_lt_top |>.ne⟩
  have hI : (⋂ r > (0 : ℝ), {x : E | |‖x‖ ^ 2 - 1| < r}) ⊆ Metric.sphere (0 : E) 1 := by
    intro x hx
    simp only [mem_iInter, mem_ofPred_eq] at hx
    have h0 : |‖x‖ ^ 2 - 1| = 0 := le_antisymm (le_of_forall_pos_lt_add fun ε hε => by simpa using hx ε hε)
      (abs_nonneg _)
    have h1 : ‖x‖ ^ 2 = 1 := by linarith [abs_eq_zero.1 h0]
    simp only [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg x]
  rw [measure_mono_null hI (Measure.addHaar_sphere _ _ _)] at h
  exact h

theorem integral_norm_sq_besselShellBump_le {r : ℝ} (hr : 0 < r) :
    ∫ x, ‖besselShellBump m r x‖ ^ 2 ≤
      ‖cliffordC m 1‖ ^ 2 * ((volume : Measure E) {x : E | |‖x‖ ^ 2 - 1| < r}).toReal := by
  have hS := measurableSet_besselShellSet (m := m) r
  have hfin : (volume : Measure E) {x : E | |‖x‖ ^ 2 - 1| < r} < ⊤ := by
    refine (measure_mono (t := Metric.closedBall (0 : E) (1 + r)) fun x hx => ?_).trans_lt measure_closedBall_lt_top
    simp only [mem_ofPred_eq, abs_lt] at hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x]
  have hb : ∀ x : E, ‖besselShellBump m r x‖ ^ 2 ≤
      indicator {x : E | |‖x‖ ^ 2 - 1| < r} (fun _ => ‖cliffordC m 1‖ ^ 2) x := by
    intro x
    by_cases hx : x ∈ {x : E | |‖x‖ ^ 2 - 1| < r}
    · rw [indicator_of_mem hx]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_besselShellBump_le r x) 2
    · rw [indicator_of_notMem hx, besselShellBump_eq_zero hr (not_lt.1 hx), norm_zero]
      norm_num
  calc ∫ x, ‖besselShellBump m r x‖ ^ 2 ≤ ∫ x, indicator {x : E | |‖x‖ ^ 2 - 1| < r} (fun _ => ‖cliffordC m 1‖ ^ 2) x :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          ((integrableOn_const hfin.ne).integrable_indicator hS) (Eventually.of_forall hb)
    _ = _ := by rw [integral_indicator_const _ hS, smul_eq_mul, measureReal_def, mul_comm]

theorem cliffordHat_eq_fourier_smul (f : 𝓢(E, V)) : cliffordHat f = fun u => 𝓕 f ((2 * π)⁻¹ • u) :=
  funext fun u => by rw [fourier_eq_cliffordHat, smul_inv_smul₀ (by positivity : (2 * π : ℝ) ≠ 0)]

theorem memLp_two_cliffordHat (f : 𝓢(E, V)) : MemLp (cliffordHat f) 2 := by
  have hm : AEStronglyMeasurable (cliffordHat f) volume := (continuous_cliffordHat f).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  rw [cliffordHat_eq_fourier_smul]
  have h := (memLp_two_iff_integrable_sq_norm (𝓕 f).continuous.aestronglyMeasurable).1 ((𝓕 f).memLp 2 volume)
  exact h.comp_smul (inv_ne_zero (by positivity))

/-- **Plancherel with the source's Fourier transform**: `∫ |f̂|² = (2π)ᵐ ∫ |f|²`. -/
theorem integral_norm_sq_cliffordHat (f : 𝓢(E, V)) :
    ∫ u, ‖cliffordHat f u‖ ^ 2 = (2 * π) ^ m * ∫ x, ‖f x‖ ^ 2 := by
  have h := Measure.integral_comp_smul (volume : Measure E) (fun u => ‖cliffordHat f u‖ ^ 2) (2 * π)
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at h
  simp_rw [← fourier_eq_cliffordHat, integral_norm_sq_fourier] at h
  rw [h, smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

/-- **`φ ∉ L²(ℝᵐ)`** [BS02, §3]: were `φ` square integrable, `|∫ φ f̂| ≤ ‖φ‖₂ ‖f̂‖₂` would vanish along
bumps `f` concentrating on the unit sphere, while `∫ φ f̂ = (2π)^{m/2} ∫_{S^{m−1}} (1 − iξ) f(ξ) dσ(ξ)`
keeps the scalar part `(2π)^{m/2} σ(S^{m−1})`. -/
theorem not_memLp_besselPrimitiveC (hm : 1 ≤ m) : ¬ MemLp (besselPrimitiveC m) 2 := by
  intro hφ
  have hm0 : 0 < m := by omega
  set L := cliffordCoordMulL m
  set P := ∫ x, ‖besselPrimitiveC m x‖ ^ 2
  set K := (2 * π) ^ ((m : ℝ) / 2) * (sphereMeasure m).real univ
  have hK : 0 < K := mul_pos (by positivity) (sphereMeasure_real_univ_pos hm0)
  have hP : 0 ≤ P := integral_nonneg fun _ => by positivity
  have key : ∀ r : ℝ, 0 < r → K ^ 2 ≤ (‖L‖ ^ 2 * P * ((2 * π) ^ m * ‖cliffordC m 1‖ ^ 2)) *
      ((volume : Measure E) {x : E | |‖x‖ ^ 2 - 1| < r}).toReal := by
    intro r hr
    set f : 𝓢(E, V) := (hasCompactSupport_besselShellBump hr).toSchwartzMap (contDiff_besselShellBump r)
    have hfx : ∀ x, f x = besselShellBump m r x := fun x => rfl
    have hid := integral_besselPrimitiveC_mul_cliffordHat hm0 f 1
    simp only [one_smul] at hid
    have hS : ∀ u : unitSphere m, cliffordCoordMul (oneSubIVec (u : E)) (f (u : E)) = oneSubIVec (u : E) := by
      intro u
      rw [hfx, besselShellBump_of_norm_eq_one r (by simp), cliffordCoordMul_cliffordC_one_right]
    simp_rw [hS] at hid
    -- the scalar part of the sphere side
    have hint : Integrable (fun u : unitSphere m => oneSubIVec (u : E)) (sphereMeasure m) :=
      integrable_sphereMeasure_of_continuous continuous_oneSubIVec
    have hR : (∫ u : unitSphere m, oneSubIVec (u : E) ∂sphereMeasure m) ∅ = (sphereMeasure m).real univ := by
      have h3 : ∫ u : unitSphere m, (oneSubIVec (u : E)) ∅ ∂sphereMeasure m =
          (∫ u : unitSphere m, oneSubIVec (u : E) ∂sphereMeasure m) ∅ :=
        (EuclideanSpace.proj (𝕜 := ℂ) (∅ : Finset (Fin m))).integral_comp_comm hint
      rw [← h3]
      simp [oneSubIVec, cliffordC_one_empty, cliffordC_euclideanVec_empty]
    have hlow : K ≤ ‖∫ x, cliffordCoordMul (besselPrimitiveC m x) (cliffordHat f x)‖ := by
      rw [hid]
      refine le_trans (le_of_eq ?_) (PiLp.norm_apply_le _ (∅ : Finset (Fin m)))
      rw [PiLp.smul_apply, hR, Complex.real_smul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg measureReal_nonneg]
    have hF := memLp_two_cliffordHat f
    have hup : ‖∫ x, cliffordCoordMul (besselPrimitiveC m x) (cliffordHat f x)‖ ≤
        ‖L‖ * (P ^ (1 / (2 : ℝ)) * (∫ x, ‖cliffordHat f x‖ ^ 2) ^ (1 / (2 : ℝ))) := by
      have hH := integral_mul_norm_le_Lp_mul_Lq (μ := volume) Real.HolderConjugate.two_two
        (f := besselPrimitiveC m) (g := cliffordHat f) (by simpa using hφ) (by simpa using hF)
      simp only [Real.rpow_two] at hH
      have hi : Integrable fun x => ‖besselPrimitiveC m x‖ * ‖cliffordHat f x‖ :=
        hφ.norm.integrable_mul hF.norm
      calc _ ≤ ∫ x, ‖cliffordCoordMul (besselPrimitiveC m x) (cliffordHat f x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, ‖L‖ * (‖besselPrimitiveC m x‖ * ‖cliffordHat f x‖) :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hi.const_mul _)
              (Eventually.of_forall fun x => by
                dsimp only; rw [← mul_assoc]; exact L.le_opNorm₂ (besselPrimitiveC m x) (cliffordHat f x))
        _ = ‖L‖ * ∫ x, ‖besselPrimitiveC m x‖ * ‖cliffordHat f x‖ := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hH (norm_nonneg L)
    have hQ : ∫ x, ‖cliffordHat f x‖ ^ 2 ≤ (2 * π) ^ m * ‖cliffordC m 1‖ ^ 2 *
        ((volume : Measure E) {x : E | |‖x‖ ^ 2 - 1| < r}).toReal := by
      rw [integral_norm_sq_cliffordHat, mul_assoc]
      exact mul_le_mul_of_nonneg_left (integral_norm_sq_besselShellBump_le hr) (by positivity)
    have hQ0 : 0 ≤ ∫ x, ‖cliffordHat f x‖ ^ 2 := integral_nonneg fun _ => by positivity
    have h2 : K ^ 2 ≤ ‖L‖ ^ 2 * P * ∫ x, ‖cliffordHat f x‖ ^ 2 := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hup
      calc K ^ 2 ≤ (‖L‖ * (√P * √(∫ x, ‖cliffordHat f x‖ ^ 2))) ^ 2 :=
            pow_le_pow_left₀ hK.le (hlow.trans hup) 2
        _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hP, Real.sq_sqrt hQ0]; ring
    calc K ^ 2 ≤ ‖L‖ ^ 2 * P * ∫ x, ‖cliffordHat f x‖ ^ 2 := h2
      _ ≤ _ := by
        rw [mul_assoc (‖L‖ ^ 2 * P)]
        exact mul_le_mul_of_nonneg_left hQ (by positivity)
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_volume_besselShellSet (m := m) hm)
  have ht' := ht.const_mul (‖L‖ ^ 2 * P * ((2 * π) ^ m * ‖cliffordC m 1‖ ^ 2))
  simp only [ENNReal.toReal_zero, mul_zero] at ht'
  obtain ⟨r, hr0, hr⟩ := ((ht'.eventually (gt_mem_nhds (pow_pos hK 2))).and self_mem_nhdsWithin).exists
  exact absurd (key r hr) (not_le.2 hr0)

end NotL2

end CliffordAnalysis
