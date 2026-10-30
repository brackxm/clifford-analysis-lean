/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Position

/-!
# Smooth axial functions and the Dirac operator on them

The analytic Fueter–Sce theorem [DDG23, Theorems 3.2–3.3, pp. 8–9] is about *axial* functions
`A(x₀, r) + ω B(x₀, r)` on `ℝ^{n+1}`, with `r = |x|` and `ω = x/r`.  The one delicate point is
the axis `r = 0`, where `ω` is undefined.  This file sidesteps it by writing the same functions
as

`F(x₀, x) = a(x₀, |x|²) + x · b(x₀, |x|²)`   (`smoothAxial`)

for coefficient functions `a, b : ℝ × ℝ → ℝ` of `(x₀, s)`, `s = |x|²`.  Since `|x|²` is a
polynomial and `x` is linear, `F` is as smooth as `a` and `b` on the whole of `ℝ^{n+1}`, the axis
included (`contDiff_ckCoordinates_smoothAxial`, `CKSmooth.smoothAxial`).  Off the axis it is the
source's form with `A(x₀, r) = a(x₀, r²)`, even in `r`, and `B(x₀, r) = r b(x₀, r²)`, odd in `r`
(`smoothAxial_apply_eq_omega`).  The polynomial axial monomials `x₀ᵃ xᵇ` of `CK/FueterSce.lean`
are of this form, since `x² = −|x|²` (`ι_mul_ι_self`).

## The smooth `(n+1)`-variable model

A point of `ℝ^{n+1}` is a pair `(x₀, x) : ℝ × EuclideanPoint n`, and functions stay valued in the
spatial algebra `Cl_{0,n}`, as in the polynomial CK layer (`CK/Polynomial.lean`).  Smoothness is
smoothness of the coordinate representation in the canonical basis (`CKSmooth`), as in
`Smooth/Basic.lean`.  The operators are those of the CK layer:

* `smoothCKTimeDerivative` is `∂₀`, taken along the `x₀`-line in coordinates, as `smoothPartial`
  is along a spatial coordinate line;
* `smoothCKSpatialDirac` is the spatial Dirac operator `D = ∑ᵢ eᵢ ∂ᵢ` of each slice `x₀ = const`;
* `smoothCKDirac = ∂₀ + D`, `smoothCKConjugateDirac = ∂₀ − D`, and
  `smoothCKLaplacian = ∂₀² + Δ`, the Laplacian `Δ_{n+1}`.

They are total, as `smoothDirac` is, and the caveat of its docstring applies.

## The Vekua-type formulas

With `∂₀` and `∂_s` the partial derivatives of the coefficients (`axialTimeDeriv`,
`axialRadialDeriv`), for `C¹` coefficients

* `∂₀ F = ∂₀a + x ∂₀b`  (`smoothCKTimeDerivative_smoothAxial`),
* `D F = (−n b − 2 s ∂_s b) + x · 2 ∂_s a`  (`smoothCKSpatialDirac_smoothAxial`),

hence `(∂₀ ± D) F` is axial again (`smoothCKDirac_smoothAxial`,
`smoothCKConjugateDirac_smoothAxial`), and for `C²` coefficients

`Δ_{n+1} F = (∂₀²a + 2n ∂_s a + 4s ∂_s²a) + x (∂₀²b + (2n + 4) ∂_s b + 4s ∂_s²b)`

(`smoothCKLaplacian_smoothAxial`).  These are the formulas Sce's recursion runs on;
`CK/FueterSce.lean` runs it on coefficient arrays, and `Axial/Realization.lean` checks that the
two agree on the axial monomials, for `∂₀ + D` and for `Δ_{n+1}`.

## Holomorphic coefficients

If `∂₀a = b + 2s ∂_s b` and `∂₀b = −2 ∂_s a`, then `α(x₀, r) = a(x₀, r²)` and
`β(x₀, r) = r b(x₀, r²)` satisfy the Cauchy–Riemann equations (`axial_cauchyRiemann`): `α + iβ` is
an intrinsic holomorphic function of `x₀ + ir`.  For such coefficients
`(∂₀ + D) F = −(n − 1) b` (`smoothCKDirac_smoothAxial_of_cauchyRiemann`), the first step of Sce's
argument and the analytic form of `axialDirac_paravectorCoeff`.

## Scope

The coefficients are real-valued.  The converse description of the axial functions — that a
smooth `A` even in `r` is `a(x₀, r²)` with `a` smooth (Whitney) — is not formalized, and nothing
here needs it: the axial functions are *defined* through `a` and `b`.  Nor is the converse of
`axial_cauchyRiemann`, that every intrinsic holomorphic `α + iβ` arises so.  The analytic
Fueter–Sce theorem itself — `Δ_{n+1}^{(n−1)/2} F` monogenic — is not formalized here.
-/

@[expose] public section

open scoped BigOperators ContDiff

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### The squared norm `|x|²` and the square of a vector -/

/-- The squared Euclidean norm `|x|² = ∑ᵢ xᵢ²`: a reducible alias of `euclideanNormSq`
(`Smooth/Basic.lean`), kept so the axial calculus reads as before. -/
abbrev euclideanSqNorm (x : EuclideanPoint n) : ℝ :=
  euclideanNormSq x

theorem euclideanSqNorm_nonneg (x : EuclideanPoint n) : 0 ≤ euclideanSqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

theorem euclideanSqNorm_eq_zero_iff {x : EuclideanPoint n} : euclideanSqNorm x = 0 ↔ x = 0 := by
  rw [euclideanSqNorm, euclideanNormSq, Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)]
  constructor
  · intro h
    funext i
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (h i (Finset.mem_univ i))
  · rintro rfl i _
    simp

theorem contDiff_euclideanSqNorm {k : WithTop ℕ∞} :
    ContDiff ℝ k (euclideanSqNorm : EuclideanPoint n → ℝ) := by
  unfold euclideanSqNorm
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).pow 2

/-- `|x|²` along the `i`th coordinate line has derivative `2 xᵢ`. -/
theorem hasDerivAt_euclideanSqNorm_update (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => euclideanSqNorm (Function.update x i t)) (2 * x i) (x i) := by
  classical
  have hfun : (fun t : ℝ => euclideanSqNorm (Function.update x i t)) =
      fun t => t ^ 2 + ∑ j ∈ Finset.univ \ {i}, x j ^ 2 := by
    funext t
    rw [euclideanSqNorm, euclideanNormSq]
    have hupd : (fun j => Function.update x i t j ^ 2) =
        Function.update (fun j => x j ^ 2) i (t ^ 2) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [show (∑ j, Function.update x i t j ^ 2) = ∑ j, Function.update (fun j => x j ^ 2) i
      (t ^ 2) j from congrArg (fun g => ∑ j, g j) hupd,
      Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [hfun]
  convert (hasDerivAt_pow 2 (x i)).add_const (∑ j ∈ Finset.univ \ {i}, x j ^ 2) using 1
  push_cast
  ring

/-- The Euclidean quadratic form of `Cl_{0,n}` is `−|x|²`. -/
theorem euclideanQuadraticForm_apply (x : EuclideanPoint n) :
    euclideanQuadraticForm n x = -euclideanSqNorm x := by
  rw [euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply, euclideanSqNorm,
    euclideanNormSq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul]
  ring

/-- **`x² = −|x|²`** in `Cl_{0,n}`. -/
theorem ι_mul_ι_self (x : EuclideanPoint n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x * CliffordAlgebra.ι (euclideanQuadraticForm n) x =
      (-euclideanSqNorm x) • (1 : EuclideanCliffordAlgebra n) := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply, Algebra.algebraMap_eq_smul_one]

/-! ### Partial derivatives of the coefficients -/

/-- The partial derivative `∂₀ g` of a coefficient `g(x₀, s)` in its first variable. -/
def axialTimeDeriv (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => fderiv ℝ g q ((1 : ℝ), (0 : ℝ))

/-- The partial derivative `∂_s g` of a coefficient `g(x₀, s)` in its second variable, the
variable `s = |x|²`. -/
def axialRadialDeriv (g : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun q => fderiv ℝ g q ((0 : ℝ), (1 : ℝ))

theorem contDiff_axialTimeDeriv {m k : WithTop ℕ∞} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ k g)
    (hmk : m + 1 ≤ k) : ContDiff ℝ m (axialTimeDeriv g) :=
  (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp (hg.fderiv_right hmk)

theorem contDiff_axialRadialDeriv {m k : WithTop ℕ∞} {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ k g)
    (hmk : m + 1 ≤ k) : ContDiff ℝ m (axialRadialDeriv g) :=
  (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp (hg.fderiv_right hmk)

/-- `∂₀ g` is the derivative along the `x₀`-line. -/
theorem hasDerivAt_axialTimeDeriv {g : ℝ × ℝ → ℝ} {t s : ℝ} (hg : DifferentiableAt ℝ g (t, s)) :
    HasDerivAt (fun t' => g (t', s)) (axialTimeDeriv g (t, s)) t := by
  have hl : HasDerivAt (fun t' : ℝ => (t', s)) ((1 : ℝ), (0 : ℝ)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t s)
  exact hg.hasFDerivAt.comp_hasDerivAt t hl

/-- `∂_s g` is the derivative along the `s`-line. -/
theorem hasDerivAt_axialRadialDeriv {g : ℝ × ℝ → ℝ} {t s : ℝ} (hg : DifferentiableAt ℝ g (t, s)) :
    HasDerivAt (fun s' => g (t, s')) (axialRadialDeriv g (t, s)) s := by
  have hl : HasDerivAt (fun s' : ℝ => (t, s')) ((0 : ℝ), (1 : ℝ)) s :=
    (hasDerivAt_const s t).prodMk (hasDerivAt_id s)
  exact hg.hasFDerivAt.comp_hasDerivAt s hl

/-- `∂₀ g` is computed by any derivative along the `x₀`-line. -/
theorem axialTimeDeriv_eq_of_hasDerivAt {g : ℝ × ℝ → ℝ} {t s v : ℝ}
    (hg : DifferentiableAt ℝ g (t, s)) (h : HasDerivAt (fun t' => g (t', s)) v t) :
    axialTimeDeriv g (t, s) = v :=
  (hasDerivAt_axialTimeDeriv hg).unique h

/-- `∂_s g` is computed by any derivative along the `s`-line. -/
theorem axialRadialDeriv_eq_of_hasDerivAt {g : ℝ × ℝ → ℝ} {t s v : ℝ}
    (hg : DifferentiableAt ℝ g (t, s)) (h : HasDerivAt (fun s' => g (t, s')) v s) :
    axialRadialDeriv g (t, s) = v :=
  (hasDerivAt_axialRadialDeriv hg).unique h

theorem axialTimeDeriv_zero : axialTimeDeriv (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext q
  simp [axialTimeDeriv]

theorem axialRadialDeriv_zero : axialRadialDeriv (fun _ : ℝ × ℝ => (0 : ℝ)) = fun _ => 0 := by
  funext q
  simp [axialRadialDeriv]

/-! ### The smooth `(n+1)`-variable model -/

/-- The coordinate representation of a Clifford-valued function of `(x₀, x)`. -/
def ckCoordinates (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun p => euclideanCliffordCoordinateEquiv n (F p)

/-- A Clifford-valued function of `(x₀, x) ∈ ℝ^{n+1}` is smooth when its canonical coordinate
representation is `C^∞` — `CliffordSmooth` with the extra variable `x₀`. -/
def CKSmooth (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ ∞ (ckCoordinates F)

/-- The derivative `∂₀` in the distinguished variable, taken coordinatewise along the `x₀`-line
exactly as `smoothPartial` is along a spatial coordinate line.  Total, like `smoothPartial`. -/
def smoothCKTimeDerivative (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p =>
    (euclideanCliffordCoordinateEquiv n).symm
      (fun s => deriv (fun t : ℝ => euclideanCliffordCoordinateEquiv n (F (t, p.2)) s) p.1)

/-- The spatial Dirac operator `D = ∑ᵢ eᵢ ∂ᵢ`, applied to each slice `x₀ = const`. -/
def smoothCKSpatialDirac (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => smoothDirac (fun x => F (p.1, x)) p.2

/-- The smooth CK operator `∂₀ + D`, the analytic counterpart of `ckDirac`.  Total, like
`smoothDirac`: `smoothCKDirac F = 0` is monogenicity only together with smoothness. -/
def smoothCKDirac (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => smoothCKTimeDerivative F p + smoothCKSpatialDirac F p

/-- The conjugate operator `∂₀ − D`, the analytic counterpart of `ckConjugateDirac`. -/
def smoothCKConjugateDirac (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => smoothCKTimeDerivative F p - smoothCKSpatialDirac F p

/-- The Laplacian `Δ_{n+1} = ∂₀² + Δ` of `ℝ^{n+1}`, the analytic counterpart of `ckLaplacian`;
the spatial part is `smoothLaplacian` of each slice. -/
def smoothCKLaplacian (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => smoothCKTimeDerivative (smoothCKTimeDerivative F) p +
    smoothLaplacian (fun x => F (p.1, x)) p.2

/-! ### Axial functions -/

/-- **The axial function** `F(x₀, x) = a(x₀, |x|²) + x · b(x₀, |x|²)` with real coefficients
`a, b` of `(x₀, s)`. -/
def smoothAxial (n : ℕ) (a b : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  a (p.1, euclideanSqNorm p.2) • (1 : EuclideanCliffordAlgebra n) +
    b (p.1, euclideanSqNorm p.2) • CliffordAlgebra.ι (euclideanQuadraticForm n) p.2

/-- The coordinate map of the vector part, `x ↦ [x]`, as a continuous linear map. -/
private def vectorCoordinates (n : ℕ) :
    EuclideanPoint n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap.comp
      (CliffordAlgebra.ι (euclideanQuadraticForm n)))

private theorem vectorCoordinates_apply (x : EuclideanPoint n) :
    vectorCoordinates n x =
      euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) x) :=
  rfl

theorem ckCoordinates_smoothAxial (a b : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    ckCoordinates (smoothAxial n a b) p =
      a (p.1, euclideanSqNorm p.2) • euclideanCliffordCoordinateEquiv n 1 +
        b (p.1, euclideanSqNorm p.2) •
          euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) := by
  simp only [ckCoordinates, smoothAxial, map_add, map_smul]

/-- **Axial functions are as smooth as their coefficients, on all of `ℝ^{n+1}`**, the axis
`x = 0` included. -/
theorem contDiff_ckCoordinates_smoothAxial {k : WithTop ℕ∞} {a b : ℝ × ℝ → ℝ}
    (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) :
    ContDiff ℝ k (ckCoordinates (smoothAxial n a b)) := by
  have hq : ContDiff ℝ k (fun p : ℝ × EuclideanPoint n => (p.1, euclideanSqNorm p.2)) :=
    contDiff_fst.prodMk (contDiff_euclideanSqNorm.comp contDiff_snd)
  have hfun : ckCoordinates (smoothAxial n a b) = fun p =>
      a (p.1, euclideanSqNorm p.2) • euclideanCliffordCoordinateEquiv n 1 +
        b (p.1, euclideanSqNorm p.2) • vectorCoordinates n p.2 := by
    funext p
    exact ckCoordinates_smoothAxial a b p
  rw [hfun]
  exact ((ha.comp hq).smul contDiff_const).add
    ((hb.comp hq).smul ((vectorCoordinates n).contDiff.comp contDiff_snd))

/-- The `C^∞` case of `contDiff_ckCoordinates_smoothAxial`. -/
theorem CKSmooth.smoothAxial {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    CKSmooth (smoothAxial n a b) :=
  contDiff_ckCoordinates_smoothAxial ha hb

/-- Each slice `x₀ = t` of an axial function is as smooth as the coefficients. -/
theorem cliffordContDiff_smoothAxial_slice {k : ℕ} {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ k a)
    (hb : ContDiff ℝ k b) (t : ℝ) :
    CliffordContDiff k (fun x => smoothAxial n a b (t, x)) :=
  (contDiff_ckCoordinates_smoothAxial ha hb).comp (contDiff_const.prodMk contDiff_id)

/-- **Off the axis, the source's form.**  For `x ≠ 0`, with `r = |x|` and `ω = x/r`,
`F(x₀, x) = A(x₀, r) + ω B(x₀, r)` for `A(x₀, r) = a(x₀, r²)`, even in `r`, and
`B(x₀, r) = r b(x₀, r²)`, odd in `r`. -/
theorem smoothAxial_apply_eq_omega (a b : ℝ × ℝ → ℝ) (t : ℝ) {x : EuclideanPoint n}
    (hx : x ≠ 0) :
    smoothAxial n a b (t, x) =
      a (t, Real.sqrt (euclideanSqNorm x) ^ 2) • (1 : EuclideanCliffordAlgebra n) +
        (Real.sqrt (euclideanSqNorm x) * b (t, Real.sqrt (euclideanSqNorm x) ^ 2)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) ((Real.sqrt (euclideanSqNorm x))⁻¹ • x) := by
  have hr : Real.sqrt (euclideanSqNorm x) ≠ 0 := by
    rw [Real.sqrt_ne_zero (euclideanSqNorm_nonneg x)]
    exact fun h => hx (euclideanSqNorm_eq_zero_iff.mp h)
  rw [Real.sq_sqrt (euclideanSqNorm_nonneg x), map_smul, smul_smul, mul_comm _ (_ : ℝ)⁻¹, ← mul_assoc,
    inv_mul_cancel₀ hr, one_mul]
  rfl

/-- The sum of two axial functions is axial. -/
theorem smoothAxial_add_apply (a b a' b' : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    smoothAxial n a b p + smoothAxial n a' b' p =
      smoothAxial n (fun q => a q + a' q) (fun q => b q + b' q) p := by
  simp only [smoothAxial]
  module

/-- The difference of two axial functions is axial. -/
theorem smoothAxial_sub_apply (a b a' b' : ℝ × ℝ → ℝ) (p : ℝ × EuclideanPoint n) :
    smoothAxial n a b p - smoothAxial n a' b' p =
      smoothAxial n (fun q => a q - a' q) (fun q => b q - b' q) p := by
  simp only [smoothAxial]
  module

/-! ### Derivatives of axial functions -/

/-- **`∂₀ F = ∂₀a + x ∂₀b`.** -/
theorem smoothCKTimeDerivative_smoothAxial {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) :
    smoothCKTimeDerivative (smoothAxial n a b) =
      smoothAxial n (axialTimeDeriv a) (axialTimeDeriv b) := by
  funext p
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
  funext s
  have hfun : (fun t : ℝ => euclideanCliffordCoordinateEquiv n (smoothAxial n a b (t, p.2)) s) =
      fun t => a (t, euclideanSqNorm p.2) * euclideanCliffordCoordinateEquiv n 1 s +
        b (t, euclideanSqNorm p.2) *
          euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) s := by
    funext t
    simp [smoothAxial, map_add, map_smul, smul_eq_mul]
  have hd : HasDerivAt (fun t : ℝ => a (t, euclideanSqNorm p.2) * euclideanCliffordCoordinateEquiv n 1 s +
        b (t, euclideanSqNorm p.2) *
          euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) s)
      (axialTimeDeriv a (p.1, euclideanSqNorm p.2) * euclideanCliffordCoordinateEquiv n 1 s +
        axialTimeDeriv b (p.1, euclideanSqNorm p.2) *
          euclideanCliffordCoordinateEquiv n (CliffordAlgebra.ι (euclideanQuadraticForm n) p.2) s)
      p.1 :=
    ((hasDerivAt_axialTimeDeriv (ha _)).mul_const _).add
      ((hasDerivAt_axialTimeDeriv (hb _)).mul_const _)
  rw [hfun, hd.deriv]
  simp [smoothAxial, map_add, map_smul, smul_eq_mul]

/-- The spatial coordinate derivative of a slice of an axial function:
`∂ᵢ F = 2xᵢ ∂_s a + x · 2xᵢ ∂_s b + eᵢ b`. -/
theorem smoothPartial_smoothAxial_slice {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (t : ℝ) (x : EuclideanPoint n) (i : Fin n) :
    smoothPartial i (fun y => smoothAxial n a b (t, y)) x =
      (2 * x i * axialRadialDeriv a (t, euclideanSqNorm x)) • (1 : EuclideanCliffordAlgebra n) +
        (2 * x i * axialRadialDeriv b (t, euclideanSqNorm x)) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) x +
        b (t, euclideanSqNorm x) •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [smoothPartial, LinearEquiv.apply_symm_apply]
  funext s
  set N := fun u : ℝ => euclideanSqNorm (Function.update x i u) with hN
  have hNd : HasDerivAt N (2 * x i) (x i) := hasDerivAt_euclideanSqNorm_update x i
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hNx : N (x i) = euclideanSqNorm x := by simp only [hN, hx]
  have hA : HasDerivAt (fun u => a (t, N u)) (axialRadialDeriv a (t, euclideanSqNorm x) * (2 * x i))
      (x i) := by
    have h := (hasDerivAt_axialRadialDeriv (g := a) (t := t) (s := N (x i)) (ha _)).comp (x i) hNd
    rw [hNx] at h
    exact h
  have hB : HasDerivAt (fun u => b (t, N u)) (axialRadialDeriv b (t, euclideanSqNorm x) * (2 * x i))
      (x i) := by
    have h := (hasDerivAt_axialRadialDeriv (g := b) (t := t) (s := N (x i)) (hb _)).comp (x i) hNd
    rw [hNx] at h
    exact h
  have hL : HasDerivAt (fun u => vectorCoordinates n (Function.update x i u) s)
      (vectorCoordinates n (standardBasisVector i) s) (x i) := by
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).comp
      (vectorCoordinates n)).hasFDerivAt.comp_hasDerivAt (x i) (hasDerivAt_update x i (x i))
    exact h
  have hfun : (fun u : ℝ => euclideanCliffordCoordinateEquiv n
      (smoothAxial n a b (t, Function.update x i u)) s) =
      fun u => a (t, N u) * euclideanCliffordCoordinateEquiv n 1 s +
        b (t, N u) * vectorCoordinates n (Function.update x i u) s := by
    funext u
    simp [smoothAxial, map_add, map_smul, smul_eq_mul, hN, vectorCoordinates_apply]
  have hd : HasDerivAt (fun u => a (t, N u) * euclideanCliffordCoordinateEquiv n 1 s +
        b (t, N u) * vectorCoordinates n (Function.update x i u) s)
      (axialRadialDeriv a (t, euclideanSqNorm x) * (2 * x i) * euclideanCliffordCoordinateEquiv n 1 s +
        (axialRadialDeriv b (t, euclideanSqNorm x) * (2 * x i) *
            vectorCoordinates n (Function.update x i (x i)) s +
          b (t, N (x i)) * vectorCoordinates n (standardBasisVector i) s)) (x i) :=
    (hA.mul_const _).add (hB.mul hL)
  rw [hfun, hd.deriv]
  have hNx' : b (t, N (x i)) = b (t, euclideanSqNorm x) := by rw [hNx]
  rw [hNx', hx]
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vectorCoordinates_apply]
  ring

/-- **`D F = (−n b − 2s ∂_s b) + x · 2 ∂_s a`**: the spatial Dirac operator maps axial functions
to axial functions. -/
theorem smoothCKSpatialDirac_smoothAxial {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) :
    smoothCKSpatialDirac (smoothAxial n a b) =
      smoothAxial n (fun q => -((n : ℝ) * b q) - 2 * q.2 * axialRadialDeriv b q)
        (fun q => 2 * axialRadialDeriv a q) := by
  funext p
  obtain ⟨t, x⟩ := p
  simp only [smoothCKSpatialDirac, smoothDirac, smoothPartial_smoothAxial_slice ha hb]
  set e := fun i : Fin n => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)
    with he
  set X := CliffordAlgebra.ι (euclideanQuadraticForm n) x
  set Ra := axialRadialDeriv a (t, euclideanSqNorm x)
  set Rb := axialRadialDeriv b (t, euclideanSqNorm x)
  set B := b (t, euclideanSqNorm x)
  have hX : X = ∑ i, x i • e i := ι_eq_sum_smul_generator x
  have h1 : ∑ i, e i • ((2 * x i * Ra) • (1 : EuclideanCliffordAlgebra n)) = (2 * Ra) • X := by
    rw [hX, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_smul_comm, mul_one, smul_smul, mul_comm (2 : ℝ), mul_assoc, mul_comm (x i)]
  have h2 : ∑ i, e i • ((2 * x i * Rb) • X) = (2 * Rb * -euclideanSqNorm x) • 1 := by
    have : ∑ i, e i • ((2 * x i * Rb) • X) = (2 * Rb) • (X * X) := by
      calc ∑ i, e i • ((2 * x i * Rb) • X) = ∑ i, (2 * Rb) • ((x i • e i) * X) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_eq_mul, mul_smul_comm, smul_mul_assoc, smul_smul]
            congr 1
            ring
        _ = (2 * Rb) • (X * X) := by
            rw [← Finset.smul_sum, ← Finset.sum_mul, ← hX]
    rw [this, ι_mul_ι_self, smul_smul]
  have h3 : ∑ i, e i • (B • e i) = (-((n : ℝ) * B)) • (1 : EuclideanCliffordAlgebra n) := by
    have he : ∀ i, e i • (B • e i) = (-B) • (1 : EuclideanCliffordAlgebra n) := by
      intro i
      rw [smul_eq_mul, mul_smul_comm, show e i * e i = -1 by
        rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector, map_neg, map_one],
        smul_neg, ← neg_smul]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    ring_nf
  simp only [he] at h1 h2 h3
  simp only [smul_add, Finset.sum_add_distrib]
  rw [h1, h2, h3, smoothAxial]
  module

/-- **`(∂₀ + D) F = (∂₀a − n b − 2s ∂_s b) + x (∂₀b + 2 ∂_s a)`.** -/
theorem smoothCKDirac_smoothAxial {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) :
    smoothCKDirac (smoothAxial n a b) =
      smoothAxial n
        (fun q => axialTimeDeriv a q - (n : ℝ) * b q - 2 * q.2 * axialRadialDeriv b q)
        (fun q => axialTimeDeriv b q + 2 * axialRadialDeriv a q) := by
  funext p
  rw [smoothCKDirac, smoothCKTimeDerivative_smoothAxial ha hb,
    smoothCKSpatialDirac_smoothAxial ha hb, smoothAxial_add_apply]
  simp only [smoothAxial]
  congr 2
  ring

/-- **`(∂₀ − D) F = (∂₀a + n b + 2s ∂_s b) + x (∂₀b − 2 ∂_s a)`.** -/
theorem smoothCKConjugateDirac_smoothAxial {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) :
    smoothCKConjugateDirac (smoothAxial n a b) =
      smoothAxial n
        (fun q => axialTimeDeriv a q + (n : ℝ) * b q + 2 * q.2 * axialRadialDeriv b q)
        (fun q => axialTimeDeriv b q - 2 * axialRadialDeriv a q) := by
  funext p
  rw [smoothCKConjugateDirac, smoothCKTimeDerivative_smoothAxial ha hb,
    smoothCKSpatialDirac_smoothAxial ha hb, smoothAxial_sub_apply]
  simp only [smoothAxial]
  congr 2
  ring

/-- **`Δ_{n+1} F = (∂₀²a + 2n ∂_s a + 4s ∂_s²a) + x (∂₀²b + (2n + 4) ∂_s b + 4s ∂_s²b)`**, for
`C²` coefficients: the Laplacian of `ℝ^{n+1}` on axial functions. -/
theorem smoothCKLaplacian_smoothAxial {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ 2 a)
    (hb : ContDiff ℝ 2 b) :
    smoothCKLaplacian (smoothAxial n a b) =
      smoothAxial n
        (fun q => axialTimeDeriv (axialTimeDeriv a) q + 2 * (n : ℝ) * axialRadialDeriv a q +
          4 * q.2 * axialRadialDeriv (axialRadialDeriv a) q)
        (fun q => axialTimeDeriv (axialTimeDeriv b) q + (2 * (n : ℝ) + 4) * axialRadialDeriv b q +
          4 * q.2 * axialRadialDeriv (axialRadialDeriv b) q) := by
  have ha1 : Differentiable ℝ a := ha.differentiable (by norm_num)
  have hb1 : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hTa : Differentiable ℝ (axialTimeDeriv a) :=
    (contDiff_axialTimeDeriv (m := 1) ha (by norm_num)).differentiable (by norm_num)
  have hTb : Differentiable ℝ (axialTimeDeriv b) :=
    (contDiff_axialTimeDeriv (m := 1) hb (by norm_num)).differentiable (by norm_num)
  have hRa : Differentiable ℝ (axialRadialDeriv a) :=
    (contDiff_axialRadialDeriv (m := 1) ha (by norm_num)).differentiable (by norm_num)
  have hRb : Differentiable ℝ (axialRadialDeriv b) :=
    (contDiff_axialRadialDeriv (m := 1) hb (by norm_num)).differentiable (by norm_num)
  -- the coefficients of `D F`
  set a' : ℝ × ℝ → ℝ := fun q => -((n : ℝ) * b q) - 2 * q.2 * axialRadialDeriv b q with ha'
  set b' : ℝ × ℝ → ℝ := fun q => 2 * axialRadialDeriv a q with hb'
  have ha'd : Differentiable ℝ a' :=
    ((differentiable_const _).mul hb1).neg.sub
      (((differentiable_const _).mul differentiable_snd).mul hRb)
  have hb'd : Differentiable ℝ b' := (differentiable_const _).mul hRa
  have hRa' : ∀ q : ℝ × ℝ, axialRadialDeriv a' q =
      -((n : ℝ) * axialRadialDeriv b q) - 2 * axialRadialDeriv b q -
        2 * q.2 * axialRadialDeriv (axialRadialDeriv b) q := by
    rintro ⟨t, s⟩
    refine axialRadialDeriv_eq_of_hasDerivAt (ha'd _) ?_
    have h := (((hasDerivAt_axialRadialDeriv (hb1 (t, s))).const_mul (n : ℝ)).neg).sub
      (((hasDerivAt_id s).const_mul (2 : ℝ)).mul (hasDerivAt_axialRadialDeriv (hRb (t, s))))
    convert h using 1
    · funext y
      simp only [ha', Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, id]
    · simp only [id]
      ring
  have hRb' : ∀ q : ℝ × ℝ, axialRadialDeriv b' q = 2 * axialRadialDeriv (axialRadialDeriv a) q := by
    rintro ⟨t, s⟩
    exact axialRadialDeriv_eq_of_hasDerivAt (hb'd _)
      ((hasDerivAt_axialRadialDeriv (hRa (t, s))).const_mul (2 : ℝ))
  funext p
  obtain ⟨t, x⟩ := p
  have hslice := cliffordContDiff_smoothAxial_slice (n := n) ha hb t
  have hDD : smoothLaplacian (fun y => smoothAxial n a b (t, y)) x =
      -smoothDirac (smoothDirac fun y => smoothAxial n a b (t, y)) x := by
    rw [smoothDirac_sq_of_cliffordContDiff hslice, Pi.neg_apply, neg_neg]
  have hD1 : smoothDirac (fun y => smoothAxial n a b (t, y)) =
      fun y => smoothAxial n a' b' (t, y) := by
    funext y
    exact congrFun (smoothCKSpatialDirac_smoothAxial (n := n) ha1 hb1) (t, y)
  have hD2 : smoothDirac (fun y => smoothAxial n a' b' (t, y)) x =
      smoothAxial n (fun q => -((n : ℝ) * b' q) - 2 * q.2 * axialRadialDeriv b' q)
        (fun q => 2 * axialRadialDeriv a' q) (t, x) :=
    congrFun (smoothCKSpatialDirac_smoothAxial (n := n) ha'd hb'd) (t, x)
  rw [smoothCKLaplacian, smoothCKTimeDerivative_smoothAxial ha1 hb1,
    smoothCKTimeDerivative_smoothAxial hTa hTb, hDD, hD1, hD2]
  simp only [smoothAxial]
  rw [hRa', hRb']
  simp only [hb']
  module

/-! ### Intrinsic holomorphic coefficients -/

/-- **The axial Cauchy–Riemann equations.**  If `∂₀a = b + 2s ∂_s b` and `∂₀b = −2 ∂_s a`, then
`α(x₀, r) = a(x₀, r²)` and `β(x₀, r) = r b(x₀, r²)` satisfy the Cauchy–Riemann equations
`∂₀α = ∂_r β`, `∂_r α = −∂₀β` at every point, the axis `r = 0` included: `α + iβ` is holomorphic
in `x₀ + ir`, and intrinsic, since `α` is even and `β` odd in `r`. -/
theorem axial_cauchyRiemann {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) (t r : ℝ) :
    HasDerivAt (fun t' => a (t', r ^ 2)) (axialTimeDeriv a (t, r ^ 2)) t ∧
      HasDerivAt (fun r' => r' * b (t, r' ^ 2)) (axialTimeDeriv a (t, r ^ 2)) r ∧
      HasDerivAt (fun r' => a (t, r' ^ 2)) (-(r * axialTimeDeriv b (t, r ^ 2))) r ∧
      HasDerivAt (fun t' => r * b (t', r ^ 2)) (r * axialTimeDeriv b (t, r ^ 2)) t := by
  have hsq : HasDerivAt (fun r' : ℝ => r' ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  refine ⟨hasDerivAt_axialTimeDeriv (ha _), ?_, ?_, (hasDerivAt_axialTimeDeriv (hb _)).const_mul r⟩
  · have h := (hasDerivAt_id r).mul ((hasDerivAt_axialRadialDeriv (hb (t, r ^ 2))).comp r hsq)
    refine h.congr_deriv ?_
    rw [h₀]
    simp only [id, Function.comp_apply]
    ring
  · have h := (hasDerivAt_axialRadialDeriv (ha (t, r ^ 2))).comp r hsq
    refine h.congr_deriv ?_
    rw [h₁]
    ring

/-- **`(∂₀ + D) F = −(n − 1) b`** when the coefficients satisfy the axial Cauchy–Riemann equations
of `axial_cauchyRiemann`: the first step of Sce's argument, the analytic form of
`axialDirac_paravectorCoeff`. -/
theorem smoothCKDirac_smoothAxial_of_cauchyRiemann {a b : ℝ × ℝ → ℝ} (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b)
    (h₀ : ∀ q, axialTimeDeriv a q = b q + 2 * q.2 * axialRadialDeriv b q)
    (h₁ : ∀ q, axialTimeDeriv b q = -(2 * axialRadialDeriv a q)) :
    smoothCKDirac (smoothAxial n a b) =
      smoothAxial n (fun q => -(((n : ℝ) - 1) * b q)) (fun _ => 0) := by
  rw [smoothCKDirac_smoothAxial ha hb]
  funext p
  simp only [smoothAxial, h₀, h₁]
  congr 2 <;> ring

/-- `x²ᵏ = (−|x|²)ᵏ`. -/
theorem ι_pow_even (x : EuclideanPoint n) (k : ℕ) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) x ^ (2 * k) =
      (-euclideanSqNorm x) ^ k • (1 : EuclideanCliffordAlgebra n) := by
  rw [pow_mul, sq, ι_mul_ι_self, smul_pow, one_pow]

end CliffordAnalysis
