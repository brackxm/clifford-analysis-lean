/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedAxialBasic
public import ClassicalAnalysis.Calculus.ParametricSmoothPi
public import CliffordAnalysis.CKSmooth.ExponentialPlaneWave

/-!
# Two-sided monogenic plane waves

[PSS17b, §3, pp. 10–11]. For `h = u + iv` holomorphic and a unit vector `t`, with
`θ = ⟨x, t⟩`, the paper computes in `ℂ ⊗ ℝ_{0,m}` (a central `i`)

`(∂ₓ₀ + ∂ₓ) h(x₀, θ) = (1 + it) ∂ₓ₀h(x₀, θ)`, so `(1 − it) h(x₀, θ)` is a monogenic plane wave,

and integrates the two-sided monogenic functions `h(x₀, ⟨x, t⟩)(1 − it) Pₖ,ₗ(t)(1 − it)` over the
sphere (Theorem 5). Here `ℂ ⊗ ℝ_{0,m}` is modelled by pairs of real Clifford-valued functions:

* `planeWaveVariable t` — `z = x₀ + i⟨x, t⟩`, so `h(x₀, θ) = h(z)`;
* `smoothCKDirac_holPlaneWaveKernel`, `smoothCKRightDirac_holPlaneWaveKernel` — **the derivative of a
  plane-wave kernel**: for constants `α`, `β` and `h` differentiable at `z`, with `h'(z) = a + ib`,
  `(∂ₓ₀ + ∂ₓ)(u α + v β) = a α + b β + t(a β − b α)` and the same with `t` on the right;
* `smoothCKDirac_re_planeWave`, `smoothCKDirac_im_planeWave` — **[PSS17b, p. 10, first display]**,
  its real and imaginary parts: `(∂ₓ₀ + ∂ₓ) u = a − t b` and `(∂ₓ₀ + ∂ₓ) v = b + t a`, the parts of
  `(1 + it)(a + ib)`;
* `smoothCKDirac_planeWave_add`, `smoothCKDirac_planeWave_sub` — **[PSS17b, p. 10, second display]**:
  `(1 − it) h = (u + t v) + i (v − t u)`, and both parts are left monogenic;
  `planeWaveHom_conj_eq` identifies `u + t v` with the library's monogenic plane wave
  `ψ_t(f(⟨x, t⟩ + i x₀))`, `f(w) = conj(h(i conj w))` (`CKSmooth/PlaneWave.lean`);
* `twoSidedPlaneWaveKernel`, `twoSidedPlaneWaveRe`, `twoSidedPlaneWaveIm` — the real and imaginary
  parts of the integrand and of `I_h = σ_{m−1}⁻¹ ∫_{S^{m−1}} h(x₀, ⟨x, t⟩)(1 − it)P(t)(1 − it) dS(t)`:
  `(1 − it) P (1 − it) = (P − tPt) − i(tP + Pt)`, so the real part of the integrand is
  `u (P − tPt) + v (tP + Pt)`, and the imaginary part is the real part for `−ih`;
* `smoothCKMonogenicOnNhd_twoSidedPlaneWaveRe`, `smoothCKRightDirac_twoSidedPlaneWaveRe` (and the
  `Im` forms) — **[PSS17b, Theorem 5, two-sidedness]**: for `h` holomorphic on an open `Ξ ⊆ ℂ`
  with `x₀ + isy ∈ Ξ` whenever `x₀ + iy ∈ Ξ` and `s ∈ [−1, 1]`, and any smooth `P`, both parts are
  left and right monogenic on `Ω = {(x₀, x) : x₀ + i|x| ∈ Ξ}`.

## The argument

With `α = P(t) − tP(t)t` and `β = tP(t) + P(t)t`, `t² = −1` gives `tβ = −α`, `tα = β`, `βt = −α`,
`αt = β`, so the kernel derivative formulas vanish: each integrand is two-sided monogenic (the
paper's "it is clear"). The operators pass under the integral over the compact sphere
(`contDiffOn_integral_pi_of_contDiffOn`, `fderiv_integral_pi_apply_of_contDiffOn`): in coordinates
`(∂ₓ₀ + ∂ₓ) F = Λ(DF)` for a fixed linear `Λ` (`euclideanCliffordCoordinateEquiv_smoothCKDirac`,
and `euclideanCliffordCoordinateEquiv_smoothCKRightDirac` for the right operator).

## Departures from the source

* The paper's `ℂ ⊗ ℝ_{0,m}`-valued functions are stated through their real and imaginary parts,
  each an `ℝ_{0,m}`-valued function.
* The paper says only "h holomorphic"; the domain `Ξ` and its invariance under `y ↦ sy`,
  `s ∈ [−1, 1]`, are what the integral needs (`x₀ + i⟨x, t⟩ ∈ Ξ` for all `t ∈ S^{m−1}`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## The plane-wave variable -/

/-- `x ↦ ⟨x, t⟩ = ∑ⱼ xⱼ tⱼ` as a continuous linear form. -/
def dotProductCLM (t : EuclideanPoint m) : EuclideanPoint m →L[ℝ] ℝ :=
  ∑ j, t j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j

private theorem dotProductCLM_apply (t x : EuclideanPoint m) : dotProductCLM t x = x ⬝ᵥ t := by
  simp [dotProductCLM, dotProduct, mul_comm]

/-- **The plane-wave variable** `z = x₀ + i⟨x, t⟩` [PSS17b, p. 10]: `h(x₀, ⟨x, t⟩) = h(z)`. -/
def planeWaveVariable (t : EuclideanPoint m) : ℝ × EuclideanPoint m →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanPoint m)) +
    (Complex.ofRealCLM.smulRight I).comp
      ((dotProductCLM t).comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanPoint m)))

theorem planeWaveVariable_apply (t : EuclideanPoint m) (p : ℝ × EuclideanPoint m) :
    planeWaveVariable t p = (p.1 : ℂ) + ((p.2 ⬝ᵥ t : ℝ) : ℂ) * I := by
  simp [planeWaveVariable, dotProductCLM_apply]

private theorem planeWaveVariable_one_zero (t : EuclideanPoint m) :
    planeWaveVariable t ((1 : ℝ), (0 : EuclideanPoint m)) = 1 := by
  simp [planeWaveVariable_apply]

private theorem planeWaveVariable_zero_basis (t : EuclideanPoint m) (j : Fin m) :
    planeWaveVariable t ((0 : ℝ), standardBasisVector j) = (t j : ℂ) * I := by
  rw [planeWaveVariable_apply]
  simp [standardBasisVector, dotProduct, Pi.single_apply]

/-! ## The CK operators in coordinates -/

private theorem cliffordCoordinateMulι_apply_coord (j : Fin m) (a : EuclideanCliffordAlgebra m) :
    cliffordCoordinateMulι j (𝔈 m a) = 𝔈 m (ιₘ (standardBasisVector j) * a) := by
  simp [cliffordCoordinateMulι]

private theorem cliffordMulCoord_flip_apply_coord (b a : EuclideanCliffordAlgebra m) :
    (cliffordMulCoord m).flip (𝔈 m b) (𝔈 m a) = 𝔈 m (a * b) := by
  rw [ContinuousLinearMap.flip_apply, cliffordMulCoord_apply]

/-- The linear map `D ↦ D(1, 0) + ∑ⱼ eⱼ D(0, eⱼ)` behind `∂ₓ₀ + ∂ₓ`. -/
def ckDiracCoordinateMap (m : ℕ) :
    ((ℝ × EuclideanPoint m) →L[ℝ] EuclideanCliffordCoordinates m) →L[ℝ]
      EuclideanCliffordCoordinates m :=
  ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m) ((1 : ℝ), (0 : EuclideanPoint m)) +
    ∑ j, (cliffordCoordinateMulι j).comp
      (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m)
        ((0 : ℝ), standardBasisVector j))

/-- The linear map `D ↦ D(1, 0) + ∑ⱼ D(0, eⱼ) eⱼ` behind the right operator. -/
def ckRightDiracCoordinateMap (m : ℕ) :
    ((ℝ × EuclideanPoint m) →L[ℝ] EuclideanCliffordCoordinates m) →L[ℝ]
      EuclideanCliffordCoordinates m :=
  ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m) ((1 : ℝ), (0 : EuclideanPoint m)) +
    ∑ j, ((cliffordMulCoord m).flip
        (𝔈 m (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector j)))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates m)
        ((0 : ℝ), standardBasisVector j))

private theorem euclideanCliffordCoordinateEquiv_smoothCKDirac_eq_map
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {p : ℝ × EuclideanPoint m}
    (hG : DifferentiableAt ℝ (ckCoordinates F) p) :
    𝔈 m (smoothCKDirac F p) = ckDiracCoordinateMap m (fderiv ℝ (ckCoordinates F) p) := by
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hG]
  simp [ckDiracCoordinateMap]

private theorem euclideanCliffordCoordinateEquiv_smoothCKRightDirac_eq_map
    {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} {p : ℝ × EuclideanPoint m}
    (hG : DifferentiableAt ℝ (ckCoordinates F) p) :
    𝔈 m (smoothCKRightDirac F p) =
      ckRightDiracCoordinateMap m (fderiv ℝ (ckCoordinates F) p) := by
  rw [euclideanCliffordCoordinateEquiv_smoothCKRightDirac hG]
  simp [ckRightDiracCoordinateMap]

/-! ## The derivative of a plane-wave kernel -/

section Kernel

variable {h : ℂ → ℂ} {t : EuclideanPoint m} {p : ℝ × EuclideanPoint m} {h' : ℂ}

/-- The derivative `v ↦ h'(z) z(v)` of `q ↦ h(z(q))`. -/
private theorem hasFDerivAt_comp_planeWaveVariable (hh : HasDerivAt h h' (planeWaveVariable t p)) :
    HasFDerivAt (fun q => h (planeWaveVariable t q))
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) h').restrictScalars ℝ).comp
        (planeWaveVariable t)) p :=
  (hh.hasFDerivAt.restrictScalars ℝ).comp p (planeWaveVariable t).hasFDerivAt

/-- The coordinates of `u α + v β`, `u + iv = h(z)`, have the derivative
`v ↦ Re(z(v) h'(z)) α + Im(z(v) h'(z)) β`. -/
private theorem hasFDerivAt_planeWaveKernel (hh : HasDerivAt h h' (planeWaveVariable t p))
    (α β : EuclideanCliffordAlgebra m) :
    HasFDerivAt (ckCoordinates fun q =>
        (h (planeWaveVariable t q)).re • α + (h (planeWaveVariable t q)).im • β)
      ((reCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) h').restrictScalars ℝ).comp
            (planeWaveVariable t))).smulRight (𝔈 m α) +
        (imCLM.comp (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) h').restrictScalars ℝ).comp
            (planeWaveVariable t))).smulRight (𝔈 m β)) p := by
  have hd := hasFDerivAt_comp_planeWaveVariable hh
  have e : (ckCoordinates fun q =>
      (h (planeWaveVariable t q)).re • α + (h (planeWaveVariable t q)).im • β) =
      fun q => (h (planeWaveVariable t q)).re • 𝔈 m α + (h (planeWaveVariable t q)).im • 𝔈 m β := by
    funext q
    simp [ckCoordinates]
  rw [e]
  exact ((reCLM.hasFDerivAt.comp p hd).smul_const (𝔈 m α)).add
    ((imCLM.hasFDerivAt.comp p hd).smul_const (𝔈 m β))

/-- The derivative of the kernel in a direction `v`, as a Clifford number. -/
private theorem fderiv_planeWaveKernel_apply (hh : HasDerivAt h h' (planeWaveVariable t p))
    (α β : EuclideanCliffordAlgebra m) (v : ℝ × EuclideanPoint m) :
    fderiv ℝ (ckCoordinates fun q =>
        (h (planeWaveVariable t q)).re • α + (h (planeWaveVariable t q)).im • β) p v =
      𝔈 m ((planeWaveVariable t v * h').re • α + (planeWaveVariable t v * h').im • β) := by
  rw [(hasFDerivAt_planeWaveKernel hh α β).fderiv]
  simp [smul_eq_mul, mul_comm]

/-- `∑ⱼ eⱼ (cⱼ X) = t X` and `∑ⱼ (cⱼ X) eⱼ = X t` with `cⱼ = tⱼ`. -/
private theorem sum_gen_smul_mul (t : EuclideanPoint m) (X : EuclideanCliffordAlgebra m) :
    ∑ j, ιₘ (standardBasisVector j) * (t j • X) = ιₘ t * X := by
  rw [ι_eq_sum_smul_generator t, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm, smul_mul_assoc]

private theorem sum_smul_mul_gen (t : EuclideanPoint m) (X : EuclideanCliffordAlgebra m) :
    ∑ j, (t j • X) * ιₘ (standardBasisVector j) = X * ιₘ t := by
  rw [ι_eq_sum_smul_generator t, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, mul_smul_comm]

/-- `Re(tⱼ i h') = −tⱼ Im h'`, `Im(tⱼ i h') = tⱼ Re h'`. -/
private theorem kernel_basis_term (c : ℝ) (α β : EuclideanCliffordAlgebra m) :
    ((c : ℂ) * I * h').re • α + ((c : ℂ) * I * h').im • β = c • (h'.re • β - h'.im • α) := by
  simp only [mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  module

/-- **The derivative of a plane-wave kernel, left** [PSS17b, p. 10]: for `h` differentiable at
`z = x₀ + i⟨x, t⟩` with `h'(z) = a + ib` and constants `α`, `β`,
`(∂ₓ₀ + ∂ₓ)(u α + v β) = a α + b β + t (a β − b α)`, `u + iv = h(z)`. -/
theorem smoothCKDirac_holPlaneWaveKernel (hh : HasDerivAt h h' (planeWaveVariable t p))
    (α β : EuclideanCliffordAlgebra m) :
    smoothCKDirac (fun q =>
        (h (planeWaveVariable t q)).re • α + (h (planeWaveVariable t q)).im • β) p =
      h'.re • α + h'.im • β + ιₘ t * (h'.re • β - h'.im • α) := by
  apply (𝔈 m).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac (hasFDerivAt_planeWaveKernel hh α β).differentiableAt]
  simp only [fderiv_planeWaveKernel_apply hh, planeWaveVariable_one_zero,
    planeWaveVariable_zero_basis, cliffordCoordinateMulι_apply_coord, one_mul, kernel_basis_term]
  rw [← map_sum, ← map_add, sum_gen_smul_mul]

/-- **The derivative of a plane-wave kernel, right**: `(u α + v β)(∂ₓ₀ + ∂ₓ) = a α + b β +
(a β − b α) t`. -/
theorem smoothCKRightDirac_holPlaneWaveKernel (hh : HasDerivAt h h' (planeWaveVariable t p))
    (α β : EuclideanCliffordAlgebra m) :
    smoothCKRightDirac (fun q =>
        (h (planeWaveVariable t q)).re • α + (h (planeWaveVariable t q)).im • β) p =
      h'.re • α + h'.im • β + (h'.re • β - h'.im • α) * ιₘ t := by
  apply (𝔈 m).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKRightDirac
    (hasFDerivAt_planeWaveKernel hh α β).differentiableAt]
  simp only [fderiv_planeWaveKernel_apply hh, planeWaveVariable_one_zero,
    planeWaveVariable_zero_basis, cliffordMulCoord_flip_apply_coord, one_mul, kernel_basis_term]
  rw [← map_sum, ← map_add, sum_smul_mul_gen]

/-- **[PSS17b, p. 10, first display], real part**: `(∂ₓ₀ + ∂ₓ) u(x₀, ⟨x, t⟩) = a − t b`,
`h'(z) = a + ib`: the real part of `(1 + it) ∂ₓ₀h(x₀, θ)`, `∂ₓ₀h = h'`. -/
theorem smoothCKDirac_re_planeWave (hh : HasDerivAt h h' (planeWaveVariable t p)) :
    smoothCKDirac (fun q => (h (planeWaveVariable t q)).re • (1 : EuclideanCliffordAlgebra m)) p =
      h'.re • 1 - h'.im • ιₘ t := by
  have e := smoothCKDirac_holPlaneWaveKernel hh 1 0
  simp only [smul_zero, add_zero, zero_sub, mul_neg, mul_smul_comm, mul_one] at e
  rw [e, sub_eq_add_neg]

/-- **[PSS17b, p. 10, first display], imaginary part**: `(∂ₓ₀ + ∂ₓ) v(x₀, ⟨x, t⟩) = b + t a`, the
imaginary part of `(1 + it)(a + ib)`. -/
theorem smoothCKDirac_im_planeWave (hh : HasDerivAt h h' (planeWaveVariable t p)) :
    smoothCKDirac (fun q => (h (planeWaveVariable t q)).im • (1 : EuclideanCliffordAlgebra m)) p =
      h'.im • 1 + h'.re • ιₘ t := by
  have e := smoothCKDirac_holPlaneWaveKernel hh 0 1
  simp only [smul_zero, zero_add, sub_zero, mul_smul_comm, mul_one] at e
  exact e

/-- **[PSS17b, p. 10, second display], real part**: for a unit vector `t`, the real part
`u + t v` of `(1 − it) h(x₀, θ)` is left monogenic. -/
theorem smoothCKDirac_planeWave_add (ht : ∑ j, t j ^ 2 = 1)
    (hh : HasDerivAt h h' (planeWaveVariable t p)) :
    smoothCKDirac (fun q => (h (planeWaveVariable t q)).re • (1 : EuclideanCliffordAlgebra m) +
      (h (planeWaveVariable t q)).im • ιₘ t) p = 0 := by
  rw [smoothCKDirac_holPlaneWaveKernel hh, mul_sub, mul_smul_comm, mul_smul_comm,
    ι_mul_ι_self_of_unit ht, mul_one]
  module

/-- **[PSS17b, p. 10, second display], imaginary part**: the imaginary part `v − t u` of
`(1 − it) h(x₀, θ)` is left monogenic. -/
theorem smoothCKDirac_planeWave_sub (ht : ∑ j, t j ^ 2 = 1)
    (hh : HasDerivAt h h' (planeWaveVariable t p)) :
    smoothCKDirac (fun q => (h (planeWaveVariable t q)).im • (1 : EuclideanCliffordAlgebra m) -
      (h (planeWaveVariable t q)).re • ιₘ t) p = 0 := by
  have e : (fun q => (h (planeWaveVariable t q)).im • (1 : EuclideanCliffordAlgebra m) -
      (h (planeWaveVariable t q)).re • ιₘ t) = fun q =>
        (h (planeWaveVariable t q)).re • (-ιₘ t) + (h (planeWaveVariable t q)).im • 1 := by
    funext q; module
  rw [e, smoothCKDirac_holPlaneWaveKernel hh, mul_sub, mul_smul_comm, mul_smul_comm, mul_neg,
    ι_mul_ι_self_of_unit ht, mul_one]
  module

end Kernel

/-- **The real part of `(1 − it)h` is the library's monogenic plane wave**: with
`f(w) = conj(h(i conj w))`, `ψ_t(f(⟨x, t⟩ + i x₀)) = u + t v`, `u + iv = h(x₀ + i⟨x, t⟩)`
(`CKSmooth/PlaneWave.lean`, `smoothCKDirac_monogenicPlaneWave`). -/
theorem planeWaveHom_conj_eq (w : unitSphere m) (h : ℂ → ℂ) (q : ℝ × EuclideanPoint m) :
    planeWaveHom w (starRingEnd ℂ (h (I * starRingEnd ℂ (planeWaveCoord w q)))) =
      (h (planeWaveVariable (spherePoint w) q)).re • (1 : EuclideanCliffordAlgebra m) +
        (h (planeWaveVariable (spherePoint w) q)).im • ιₘ (spherePoint w) := by
  have e : I * starRingEnd ℂ (planeWaveCoord w q) = planeWaveVariable (spherePoint w) q := by
    rw [planeWaveCoord_apply, planeWaveVariable_apply]
    apply Complex.ext <;> simp [dotProduct, spherePoint]
  rw [e, planeWaveHom_apply, Complex.conj_re, Complex.conj_im, Algebra.algebraMap_eq_smul_one,
    neg_smul, sub_neg_eq_add]
  rfl

/-! ## The integrand of Theorem 5 -/

/-- **The real part of the integrand of [PSS17b, Theorem 5]**:
`u (P(t) − tP(t)t) + v (tP(t) + P(t)t)`, `u + iv = h(x₀ + i⟨x, t⟩)`, the real part of
`h(x₀, ⟨x, t⟩)(1 − it)P(t)(1 − it)`, since `(1 − it)P(1 − it) = (P − tPt) − i(tP + Pt)`. -/
def twoSidedPlaneWaveKernel (h : ℂ → ℂ) (P : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (q : ℝ × EuclideanPoint m) (t : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (h (planeWaveVariable t q)).re • (P t - ιₘ t * P t * ιₘ t) +
    (h (planeWaveVariable t q)).im • (ιₘ t * P t + P t * ιₘ t)

/-- **The real part of `I_h`** [PSS17b, Theorem 5]:
`σ_{m−1}⁻¹ ∫_{S^{m−1}} [u (P − tPt) + v (tP + Pt)] dS(t)`, `σ_{m−1} = |S^{m−2}|`. -/
def twoSidedPlaneWaveRe (m : ℕ) (h : ℂ → ℂ) (P : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  ((sphereMeasure (m - 1)).real univ)⁻¹ •
    sphereIntegral fun w => twoSidedPlaneWaveKernel h P p (spherePoint w)

/-- **The imaginary part of `I_h`** [PSS17b, Theorem 5]: the real part for `−ih`,
`σ_{m−1}⁻¹ ∫_{S^{m−1}} [v (P − tPt) − u (tP + Pt)] dS(t)`. -/
def twoSidedPlaneWaveIm (m : ℕ) (h : ℂ → ℂ) (P : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
  twoSidedPlaneWaveRe m (fun z => -I * h z) P

theorem twoSidedPlaneWaveKernel_neg_I_mul (h : ℂ → ℂ)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) (q : ℝ × EuclideanPoint m)
    (t : EuclideanPoint m) :
    twoSidedPlaneWaveKernel (fun z => -I * h z) P q t =
      (h (planeWaveVariable t q)).im • (P t - ιₘ t * P t * ιₘ t) -
        (h (planeWaveVariable t q)).re • (ιₘ t * P t + P t * ιₘ t) := by
  simp only [twoSidedPlaneWaveKernel, neg_mul, neg_re, neg_im, mul_re, mul_im, I_re, I_im]
  module

/-- `α = a − tat`, `β = ta + at` with `t² = −1`: `cα + dβ + t(cβ − dα) = 0`. -/
private theorem kernel_left_eq_zero {T : EuclideanCliffordAlgebra m} (hT : T * T = -1)
    (a : EuclideanCliffordAlgebra m) (c d : ℝ) :
    c • (a - T * a * T) + d • (T * a + a * T) +
      T * (c • (T * a + a * T) - d • (a - T * a * T)) = 0 := by
  have h1 : T * (T * a + a * T) = -(a - T * a * T) := by
    rw [mul_add, ← mul_assoc, hT, neg_one_mul, ← mul_assoc]; abel
  have h2 : T * (a - T * a * T) = T * a + a * T := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hT, neg_one_mul, neg_mul, sub_neg_eq_add]
  rw [mul_sub, mul_smul_comm, mul_smul_comm, h1, h2]
  module

/-- `α = a − tat`, `β = ta + at` with `t² = −1`: `cα + dβ + (cβ − dα)t = 0`. -/
private theorem kernel_right_eq_zero {T : EuclideanCliffordAlgebra m} (hT : T * T = -1)
    (a : EuclideanCliffordAlgebra m) (c d : ℝ) :
    c • (a - T * a * T) + d • (T * a + a * T) +
      (c • (T * a + a * T) - d • (a - T * a * T)) * T = 0 := by
  have h1 : (T * a + a * T) * T = -(a - T * a * T) := by
    rw [add_mul, mul_assoc a, hT, mul_neg_one]; abel
  have h2 : (a - T * a * T) * T = T * a + a * T := by
    rw [sub_mul, mul_assoc (T * a), hT, mul_neg_one, sub_neg_eq_add, add_comm]
  rw [sub_mul, smul_mul_assoc, smul_mul_assoc, h1, h2]
  module

/-- The integrand, scaled by `c`, in the form `u α + v β` with `α = a − tat`, `β = ta + at`,
`a = c P(t)`. -/
private theorem smul_twoSidedPlaneWaveKernel (c : ℝ) (h : ℂ → ℂ)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) (t : EuclideanPoint m) :
    (fun q => c • twoSidedPlaneWaveKernel h P q t) = fun q =>
      (h (planeWaveVariable t q)).re • (c • P t - ιₘ t * (c • P t) * ιₘ t) +
        (h (planeWaveVariable t q)).im • (ιₘ t * (c • P t) + (c • P t) * ιₘ t) := by
  funext q
  simp only [twoSidedPlaneWaveKernel, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub,
    smul_comm c]

/-- **Each integrand is left monogenic** [PSS17b, proof of Theorem 5]: for a unit vector `t`. -/
theorem smoothCKDirac_twoSidedPlaneWaveKernel {h : ℂ → ℂ} {t : EuclideanPoint m}
    (ht : ∑ j, t j ^ 2 = 1) {p : ℝ × EuclideanPoint m}
    (hh : DifferentiableAt ℂ h (planeWaveVariable t p))
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) (c : ℝ) :
    smoothCKDirac (fun q => c • twoSidedPlaneWaveKernel h P q t) p = 0 := by
  rw [smul_twoSidedPlaneWaveKernel, smoothCKDirac_holPlaneWaveKernel hh.hasDerivAt]
  exact kernel_left_eq_zero (ι_mul_ι_self_of_unit ht) _ _ _

/-- **Each integrand is right monogenic** [PSS17b, proof of Theorem 5]: for a unit vector `t`;
`(WP)(∂ₓ₀ + ∂ₓ) = W′P + tW′Pt` and `(tWPt)(∂ₓ₀ + ∂ₓ) = tW′Pt + W′P`, `W = u + tv`. -/
theorem smoothCKRightDirac_twoSidedPlaneWaveKernel {h : ℂ → ℂ} {t : EuclideanPoint m}
    (ht : ∑ j, t j ^ 2 = 1) {p : ℝ × EuclideanPoint m}
    (hh : DifferentiableAt ℂ h (planeWaveVariable t p))
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) (c : ℝ) :
    smoothCKRightDirac (fun q => c • twoSidedPlaneWaveKernel h P q t) p = 0 := by
  rw [smul_twoSidedPlaneWaveKernel, smoothCKRightDirac_holPlaneWaveKernel hh.hasDerivAt]
  exact kernel_right_eq_zero (ι_mul_ι_self_of_unit ht) _ _ _

/-! ## Operators under the sphere integral -/

section KernelIntegral

variable {Φ : (ℝ × EuclideanPoint m) × EuclideanPoint m → EuclideanCliffordCoordinates m}
  {W : Set ((ℝ × EuclideanPoint m) × EuclideanPoint m)} {U : Set (ℝ × EuclideanPoint m)}

private theorem compactSpace_unitSphere : CompactSpace (unitSphere m) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)

/-- The `(x₀, x)`-derivative of `Φ(·, s)` is `DΦ(p, s) ∘ inl`. -/
private theorem hasFDerivAt_slice (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W)
    {p : ℝ × EuclideanPoint m} {s : EuclideanPoint m} (hps : (p, s) ∈ W) :
    HasFDerivAt (fun q => Φ (q, s))
      ((fderiv ℝ Φ (p, s)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × EuclideanPoint m) (EuclideanPoint m))) p :=
  ((hΦ.contDiffAt (hW.mem_nhds hps)).differentiableAt (by simp)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_left p s)

variable (hW : IsOpen W) (hΦ : ContDiffOn ℝ ∞ Φ W) (hU : IsOpen U)
  (hUW : ∀ p ∈ U, ∀ w : unitSphere m, (p, spherePoint w) ∈ W)
include hW hΦ hU hUW

/-- **The parametric sphere integral is smooth.** -/
theorem contDiffOn_sphereKernelIntegral :
    ContDiffOn ℝ ∞ (fun q => ∫ w, Φ (q, spherePoint w) ∂sphereMeasure m) U := by
  have := compactSpace_unitSphere (m := m)
  exact contDiffOn_integral_pi_of_contDiffOn hW hΦ continuous_spherePoint hU hUW

/-- **Differentiation under the sphere integral**, followed by a continuous linear map `Λ`. -/
theorem map_fderiv_sphereKernelIntegral
    (Λ : ((ℝ × EuclideanPoint m) →L[ℝ] EuclideanCliffordCoordinates m) →L[ℝ]
      EuclideanCliffordCoordinates m) {p : ℝ × EuclideanPoint m} (hp : p ∈ U) :
    Λ (fderiv ℝ (fun q => ∫ w, Φ (q, spherePoint w) ∂sphereMeasure m) p) =
      ∫ w, Λ (fderiv ℝ (fun q => Φ (q, spherePoint w)) p) ∂sphereMeasure m := by
  have := compactSpace_unitSphere (m := m)
  have hc : Continuous fun w : unitSphere m => (fderiv ℝ Φ (p, spherePoint w)).comp
      (ContinuousLinearMap.inl ℝ (ℝ × EuclideanPoint m) (EuclideanPoint m)) :=
    ((hΦ.continuousOn_fderiv_of_isOpen hW (by simp)).comp_continuous
      (continuous_const.prodMk continuous_spherePoint) fun w => hUW p hp w).clm_comp
        continuous_const
  have hi := hc.integrable_of_hasCompactSupport (μ := sphereMeasure m)
    (HasCompactSupport.of_compactSpace _)
  have hD : fderiv ℝ (fun q => ∫ w, Φ (q, spherePoint w) ∂sphereMeasure m) p =
      ∫ w, (fderiv ℝ Φ (p, spherePoint w)).comp
        (ContinuousLinearMap.inl ℝ (ℝ × EuclideanPoint m) (EuclideanPoint m)) ∂sphereMeasure m := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.integral_apply hi,
      fderiv_integral_pi_apply_of_contDiffOn hW hΦ continuous_spherePoint hU hUW hp v]
    rfl
  rw [hD, ← Λ.integral_comp_comm hi]
  congr 1
  funext w
  rw [(hasFDerivAt_slice hW hΦ (hUW p hp w)).fderiv]

omit hW hΦ hU hUW in
private theorem ckCoordinates_symm (G : ℝ × EuclideanPoint m → EuclideanCliffordCoordinates m) :
    ckCoordinates (fun q => (𝔈 m).symm (G q)) = G := by
  funext q; simp [ckCoordinates]

private theorem differentiableAt_sphereKernelIntegral {p : ℝ × EuclideanPoint m} (hp : p ∈ U) :
    DifferentiableAt ℝ (ckCoordinates fun q =>
      (𝔈 m).symm (∫ w, Φ (q, spherePoint w) ∂sphereMeasure m)) p := by
  rw [ckCoordinates_symm]
  exact ((contDiffOn_sphereKernelIntegral hW hΦ hU hUW).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)

omit hU in
private theorem differentiableAt_kernel {p : ℝ × EuclideanPoint m} (hp : p ∈ U)
    (w : unitSphere m) :
    DifferentiableAt ℝ (ckCoordinates fun q => (𝔈 m).symm (Φ (q, spherePoint w))) p := by
  rw [ckCoordinates_symm]
  exact (hasFDerivAt_slice hW hΦ (hUW p hp w)).differentiableAt

/-- **`∂ₓ₀ + ∂ₓ` passes under the sphere integral.** -/
theorem smoothCKDirac_sphereKernelIntegral {p : ℝ × EuclideanPoint m} (hp : p ∈ U) :
    𝔈 m (smoothCKDirac (fun q => (𝔈 m).symm (∫ w, Φ (q, spherePoint w) ∂sphereMeasure m)) p) =
      ∫ w, 𝔈 m (smoothCKDirac (fun q => (𝔈 m).symm (Φ (q, spherePoint w))) p)
        ∂sphereMeasure m := by
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac_eq_map
    (differentiableAt_sphereKernelIntegral hW hΦ hU hUW hp), ckCoordinates_symm,
    map_fderiv_sphereKernelIntegral hW hΦ hU hUW _ hp]
  congr 1
  funext w
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac_eq_map
    (differentiableAt_kernel hW hΦ hUW hp w), ckCoordinates_symm]

/-- **The right operator passes under the sphere integral.** -/
theorem smoothCKRightDirac_sphereKernelIntegral {p : ℝ × EuclideanPoint m} (hp : p ∈ U) :
    𝔈 m (smoothCKRightDirac
        (fun q => (𝔈 m).symm (∫ w, Φ (q, spherePoint w) ∂sphereMeasure m)) p) =
      ∫ w, 𝔈 m (smoothCKRightDirac (fun q => (𝔈 m).symm (Φ (q, spherePoint w))) p)
        ∂sphereMeasure m := by
  rw [euclideanCliffordCoordinateEquiv_smoothCKRightDirac_eq_map
    (differentiableAt_sphereKernelIntegral hW hΦ hU hUW hp), ckCoordinates_symm,
    map_fderiv_sphereKernelIntegral hW hΦ hU hUW _ hp]
  congr 1
  funext w
  rw [euclideanCliffordCoordinateEquiv_smoothCKRightDirac_eq_map
    (differentiableAt_kernel hW hΦ hUW hp w), ckCoordinates_symm]

end KernelIntegral

/-! ## [PSS17b, Theorem 5]: two-sidedness -/

/-- Every `x ∈ ℝᵐ`, `m > 0`, is `|x| η` with `η ∈ S^{m−1}`. -/
theorem exists_eq_sqrt_normSq_smul_spherePoint (hm : 0 < m) (x : EuclideanPoint m) :
    ∃ η : unitSphere m, x = Real.sqrt (euclideanNormSq x) • spherePoint η := by
  obtain ⟨r, η, hx⟩ := exists_eq_smul_spherePoint hm x
  have hn : euclideanNormSq x = r ^ 2 := by
    rw [hx, spherePoint, euclideanNormSq_smul_euclideanSpaceEquiv]
  rcases le_or_gt 0 r with hr | hr
  · exact ⟨η, by rw [hn, Real.sqrt_sq hr, hx]⟩
  · refine ⟨⟨-η.1, by simp⟩, ?_⟩
    rw [hn, Real.sqrt_sq_eq_abs, abs_of_neg hr, hx]
    ext i
    simp [spherePoint]

/-- `⟨x, w⟩ = |x| ⟨w, η⟩` for `x = |x| η`. -/
theorem dotProduct_spherePoint_eq {x : EuclideanPoint m} {η : unitSphere m}
    (hη : x = Real.sqrt (euclideanNormSq x) • spherePoint η) (w : unitSphere m) :
    x ⬝ᵥ spherePoint w =
      Real.sqrt (euclideanNormSq x) * inner ℝ (w : EuclideanSpace ℝ (Fin m)) η := by
  rw [← spherePoint_dotProduct_spherePoint η w]
  conv_lhs => rw [hη]
  rw [smul_dotProduct, smul_eq_mul]

/-- `planeToC (x₀, y) = x₀ + iy`. -/
theorem planeToC_radialPlanePoint (a b : ℝ) : planeToC (radialPlanePoint a b) = a + b * I := by
  simp [planeToC, radialPlanePoint]

/-- `Ω = {(x₀, x) : x₀ + i|x| ∈ Ξ}` is open. -/
theorem isOpen_radialAxialDomain_of_isOpen {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) :
    IsOpen (radialAxialDomain m Ξ) := by
  refine hΞ.preimage (continuous_pi fun i => ?_)
  fin_cases i
  · simp only [radialPlanePoint, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    exact continuous_fst
  · simp only [radialPlanePoint, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact Real.continuous_sqrt.comp
      ((contDiff_euclideanNormSq (k := 0)).continuous.comp continuous_snd)

section Theorem5

variable {Ξc : Set ℂ} (hΞ : IsOpen Ξc)
  (hinv : ∀ z ∈ Ξc, ∀ a ∈ Icc (-1 : ℝ) 1, (z.re : ℂ) + ((a * z.im : ℝ) : ℂ) * I ∈ Ξc)
  {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) {P : EuclideanPoint m → EuclideanCliffordAlgebra m}

include hinv in
/-- `x₀ + i⟨x, t⟩ ∈ Ξ` for `(x₀, x) ∈ Ω` and `t ∈ S^{m−1}`. -/
theorem planeWaveVariable_mem {p : ℝ × EuclideanPoint m}
    (hp : p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc)) (w : unitSphere m) :
    planeWaveVariable (spherePoint w) p ∈ Ξc := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd w.2 (by simp [Subsingleton.elim w.1 0])
    · exact hm
  obtain ⟨η, hη⟩ := exists_eq_sqrt_normSq_smul_spherePoint hm p.2
  have hp' : (p.1 : ℂ) + (Real.sqrt (euclideanNormSq p.2) : ℂ) * I ∈ Ξc := by
    have : planeToC (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) ∈ Ξc := hp
    rwa [planeToC_radialPlanePoint] at this
  have := hinv _ hp' _ (inner_unitSphere_mem_Icc w η)
  rw [planeWaveVariable_apply, dotProduct_spherePoint_eq hη w]
  simpa [mul_comm] using this

/-- The kernel of `I_h` in coordinates, with the constant `σ_{m−1}⁻¹`. -/
private def theorem5Kernel (m : ℕ) (h : ℂ → ℂ) (P : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (z : (ℝ × EuclideanPoint m) × EuclideanPoint m) : EuclideanCliffordCoordinates m :=
  𝔈 m (((sphereMeasure (m - 1)).real univ)⁻¹ • twoSidedPlaneWaveKernel h P z.1 z.2)

private theorem contDiff_planeWaveVariable :
    ContDiff ℝ ∞ (fun z : (ℝ × EuclideanPoint m) × EuclideanPoint m =>
      planeWaveVariable z.2 z.1) := by
  have hdot : ContDiff ℝ ∞ (fun z : (ℝ × EuclideanPoint m) × EuclideanPoint m => z.1.2 ⬝ᵥ z.2) := by
    simp only [dotProduct]
    exact ContDiff.sum fun j _ => by fun_prop
  have e : (fun z : (ℝ × EuclideanPoint m) × EuclideanPoint m => planeWaveVariable z.2 z.1) =
      fun z => (Complex.ofRealCLM z.1.1 : ℂ) + Complex.ofRealCLM (z.1.2 ⬝ᵥ z.2) * I := by
    funext z; rw [planeWaveVariable_apply]; rfl
  rw [e]
  exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).add
    ((Complex.ofRealCLM.contDiff.comp hdot).mul contDiff_const)

include hΞ in
private theorem isOpen_theorem5Domain :
    IsOpen {z : (ℝ × EuclideanPoint m) × EuclideanPoint m | planeWaveVariable z.2 z.1 ∈ Ξc} :=
  hΞ.preimage contDiff_planeWaveVariable.continuous

private theorem contDiff_coord_ι :
    ContDiff ℝ ∞ (fun t : EuclideanPoint m => 𝔈 m (ιₘ t)) :=
  (LinearMap.toContinuousLinearMap ((𝔈 m).toLinearMap ∘ₗ ιₘ)).contDiff

include hΞ hh in
private theorem contDiffOn_theorem5Kernel (hP : CliffordSmooth P) :
    ContDiffOn ℝ ∞ (theorem5Kernel m h P)
      {z : (ℝ × EuclideanPoint m) × EuclideanPoint m | planeWaveVariable z.2 z.1 ∈ Ξc} := by
  set S := {z : (ℝ × EuclideanPoint m) × EuclideanPoint m | planeWaveVariable z.2 z.1 ∈ Ξc}
  have hH : ContDiffOn ℝ ∞ (fun z : (ℝ × EuclideanPoint m) × EuclideanPoint m =>
      h (planeWaveVariable z.2 z.1)) S :=
    ((hh.contDiffOn hΞ).restrict_scalars ℝ).comp contDiff_planeWaveVariable.contDiffOn
      fun z hz => hz
  have hPs : ContDiffOn ℝ ∞ (fun z : (ℝ × EuclideanPoint m) × EuclideanPoint m => 𝔈 m (P z.2)) S :=
    (hP.comp contDiff_snd).contDiffOn
  have hT : ContDiffOn ℝ ∞ (fun z : (ℝ × EuclideanPoint m) × EuclideanPoint m => 𝔈 m (ιₘ z.2)) S :=
    (contDiff_coord_ι.comp contDiff_snd).contDiffOn
  have hα : ContDiffOn ℝ ∞ (fun z : (ℝ × EuclideanPoint m) × EuclideanPoint m =>
      𝔈 m (P z.2 - ιₘ z.2 * P z.2 * ιₘ z.2)) S := by
    simp only [map_sub]
    exact hPs.sub (contDiffOn_euclideanCliffordCoordinateEquiv_mul
      (contDiffOn_euclideanCliffordCoordinateEquiv_mul hT hPs) hT)
  have hβ : ContDiffOn ℝ ∞ (fun z : (ℝ × EuclideanPoint m) × EuclideanPoint m =>
      𝔈 m (ιₘ z.2 * P z.2 + P z.2 * ιₘ z.2)) S := by
    simp only [map_add]
    exact (contDiffOn_euclideanCliffordCoordinateEquiv_mul hT hPs).add
      (contDiffOn_euclideanCliffordCoordinateEquiv_mul hPs hT)
  have e : theorem5Kernel m h P = fun z => ((sphereMeasure (m - 1)).real univ)⁻¹ •
      ((h (planeWaveVariable z.2 z.1)).re • 𝔈 m (P z.2 - ιₘ z.2 * P z.2 * ιₘ z.2) +
        (h (planeWaveVariable z.2 z.1)).im • 𝔈 m (ιₘ z.2 * P z.2 + P z.2 * ιₘ z.2)) := by
    funext z
    simp only [theorem5Kernel, twoSidedPlaneWaveKernel, map_smul, map_add]
  rw [e]
  exact (contDiffOn_const (c := ((sphereMeasure (m - 1)).real univ)⁻¹)).smul
    (((reCLM.contDiff.comp_contDiffOn hH).smul hα).add
    ((imCLM.contDiff.comp_contDiffOn hH).smul hβ))

private theorem twoSidedPlaneWaveRe_eq_kernelIntegral (h : ℂ → ℂ)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    twoSidedPlaneWaveRe m h P = fun q =>
      (𝔈 m).symm (∫ w, theorem5Kernel m h P (q, spherePoint w) ∂sphereMeasure m) := by
  funext q
  apply (𝔈 m).injective
  rw [LinearEquiv.apply_symm_apply, twoSidedPlaneWaveRe, map_smul,
    euclideanCliffordCoordinateEquiv_sphereIntegral, ← integral_smul]
  simp only [theorem5Kernel, map_smul, sphereCoordinates_apply]

include hΞ hinv hh in
/-- **[PSS17b, Theorem 5], left monogenicity of the real part**: for `h` holomorphic on an open
`Ξ ⊆ ℂ` invariant under `x₀ + iy ↦ x₀ + isy`, `s ∈ [−1, 1]`, and `P` smooth, the real part of
`I_h` is (smooth and) left monogenic on `Ω = {(x₀, x) : x₀ + i|x| ∈ Ξ}`. -/
theorem smoothCKMonogenicOnNhd_twoSidedPlaneWaveRe (hP : CliffordSmooth P) :
    SmoothCKMonogenicOnNhd (twoSidedPlaneWaveRe m h P) (radialAxialDomain m (planeToC ⁻¹' Ξc)) := by
  have hU := isOpen_radialAxialDomain_of_isOpen (m := m) (isOpen_preimage_planeToC hΞ)
  have hUW : ∀ p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc), ∀ w : unitSphere m,
      (p, spherePoint w) ∈ {z : (ℝ × EuclideanPoint m) × EuclideanPoint m |
        planeWaveVariable z.2 z.1 ∈ Ξc} := fun p hp w => planeWaveVariable_mem hinv hp w
  have hK := contDiffOn_theorem5Kernel hΞ hh hP
  have hW := isOpen_theorem5Domain (m := m) hΞ
  intro p hp
  rw [twoSidedPlaneWaveRe_eq_kernelIntegral]
  refine ⟨?_, ?_⟩
  · rw [ckCoordinates_symm]
    exact (contDiffOn_sphereKernelIntegral hW hK hU hUW).contDiffAt (hU.mem_nhds hp)
  · apply (𝔈 m).injective
    rw [smoothCKDirac_sphereKernelIntegral hW hK hU hUW hp, map_zero]
    refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
    have e : (fun q => (𝔈 m).symm (theorem5Kernel m h P (q, spherePoint w))) =
        fun q => ((sphereMeasure (m - 1)).real univ)⁻¹ •
          twoSidedPlaneWaveKernel h P q (spherePoint w) := by
      funext q; simp [theorem5Kernel]
    simp only [e]
    rw [smoothCKDirac_twoSidedPlaneWaveKernel (t := spherePoint w) (sum_sq_euclideanSpaceEquiv w)
      (hh.differentiableAt (hΞ.mem_nhds (planeWaveVariable_mem hinv hp w))), map_zero]

include hΞ hinv hh in
/-- **[PSS17b, Theorem 5], right monogenicity of the real part.** -/
theorem smoothCKRightDirac_twoSidedPlaneWaveRe (hP : CliffordSmooth P) :
    ∀ p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc),
      smoothCKRightDirac (twoSidedPlaneWaveRe m h P) p = 0 := by
  have hU := isOpen_radialAxialDomain_of_isOpen (m := m) (isOpen_preimage_planeToC hΞ)
  have hUW : ∀ p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc), ∀ w : unitSphere m,
      (p, spherePoint w) ∈ {z : (ℝ × EuclideanPoint m) × EuclideanPoint m |
        planeWaveVariable z.2 z.1 ∈ Ξc} := fun p hp w => planeWaveVariable_mem hinv hp w
  have hK := contDiffOn_theorem5Kernel hΞ hh hP
  have hW := isOpen_theorem5Domain (m := m) hΞ
  intro p hp
  rw [twoSidedPlaneWaveRe_eq_kernelIntegral]
  apply (𝔈 m).injective
  rw [smoothCKRightDirac_sphereKernelIntegral hW hK hU hUW hp, map_zero]
  refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
  have e : (fun q => (𝔈 m).symm (theorem5Kernel m h P (q, spherePoint w))) =
      fun q => ((sphereMeasure (m - 1)).real univ)⁻¹ •
        twoSidedPlaneWaveKernel h P q (spherePoint w) := by
    funext q; simp [theorem5Kernel]
  simp only [e]
  rw [smoothCKRightDirac_twoSidedPlaneWaveKernel (t := spherePoint w) (sum_sq_euclideanSpaceEquiv w)
    (hh.differentiableAt (hΞ.mem_nhds (planeWaveVariable_mem hinv hp w))), map_zero]

include hΞ hinv hh in
/-- **[PSS17b, Theorem 5], left monogenicity of the imaginary part.** -/
theorem smoothCKMonogenicOnNhd_twoSidedPlaneWaveIm (hP : CliffordSmooth P) :
    SmoothCKMonogenicOnNhd (twoSidedPlaneWaveIm m h P) (radialAxialDomain m (planeToC ⁻¹' Ξc)) :=
  smoothCKMonogenicOnNhd_twoSidedPlaneWaveRe hΞ hinv
    ((differentiableOn_const _).mul hh) hP

include hΞ hinv hh in
/-- **[PSS17b, Theorem 5], right monogenicity of the imaginary part.** -/
theorem smoothCKRightDirac_twoSidedPlaneWaveIm (hP : CliffordSmooth P) :
    ∀ p ∈ radialAxialDomain m (planeToC ⁻¹' Ξc),
      smoothCKRightDirac (twoSidedPlaneWaveIm m h P) p = 0 :=
  smoothCKRightDirac_twoSidedPlaneWaveRe hΞ hinv ((differentiableOn_const _).mul hh) hP

end Theorem5


end CliffordAnalysis
