/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CKSmooth.PlaneWave
import CliffordAnalysis.Harmonic.MonogenicSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.TaylorSeries
import CliffordAnalysis.Spherical.SphericalTransform

/-!
# The Clifford exponential function and series in `p(x, t)`

[BDS82, 15.4, pp. 119–123]: for `t ∈ ℝⁿ ∖ {0}` the exponential function `E(t, x)` is the monogenic
function on `ℝ^{n+1}` whose restriction to `x₀ = 0` is the ordered product `∏ⱼ exp(tⱼ xⱼ eⱼ)`,
`exp(tⱼ xⱼ eⱼ) = cos(tⱼ xⱼ) + sin(tⱼ xⱼ) eⱼ`, and
`E(t, x) = K(t, x) cosh(|t| x₀) + L(t, x) sinh(|t| x₀)/|t|` with `K` that product.

## The argument

Each factor depends on one coordinate, and `∂ⱼ² exp(tⱼ xⱼ eⱼ) = −tⱼ² exp(tⱼ xⱼ eⱼ)`, so the product
`K` has `Δ K = −|t|² K` and `D² K = |t|² K` (`smoothDirac_sq`). For any `f` with `D² f = a² f`,
`cosh(a x₀) f − sinh(a x₀)/a D f` is annihilated by `∂₀ + D` (`smoothCKDirac_cosh_sub_sinh`); so
`L = −D K`, which the source expands through derivatives of `cos(t₁x₁)⋯cos(tₙxₙ)`. Splitting
`cosh` and `sinh` into exponentials gives the lower and upper parts, `B = ½ (K + D K/|t|)` and
`A = −½ (K − D K/|t|)` with `D B = |t| B`, `D A = −|t| A`.

## Main results

* `smoothCKDirac_cosh_sub_sinh` — **the CK extension of an eigenfunction of `D²`**.
* `cliffordExpBoundary`, `smoothDirac_smoothDirac_cliffordExpBoundary` — `∏ⱼ exp(tⱼ xⱼ eⱼ)` and
  `D² K = |t|² K`.
* `cliffordExp`, `smoothCKDirac_cliffordExp`, `cliffordExp_zero_fst` — **the exponential function**,
  monogenic, restricting to the product.
* `cliffordExpLower`, `cliffordExpUpper`, `cliffordExp_eq_sub`, `smoothCKDirac_cliffordExpLower`,
  `smoothCKDirac_cliffordExpUpper` — **the lower and upper parts** `E₁ = A e^{|t| x₀}`,
  `E₂ = B e^{−|t| x₀}`, entire, with `E = E₂ − E₁`, through `e^{−a x₀} g` monogenic for `D g = a g`
  (`smoothCKDirac_exp_smul`).
* `smoothCKRightDirac_cosh_add_sinh`, `cliffordExpConj`, `smoothCKRightDirac_cliffordExpConj`,
  `cliffordExpConj_eq_cliffordConj_cliffordExp`, `cliffordExpConj_zero_fst` — **the conjugate
  exponential function** [BDS82, 15.5]: right monogenic, `(E(t, (−x₀, x)))‾`, restricting to
  `∏_{j=n}^{1} exp(−tⱼ xⱼ eⱼ)`.
* `planeWavePoly`, `smoothCKDirac_planeWavePoly_pow`, `hasSum_planeWavePoly_pow`,
  `smoothCKDirac_planeWavePowerSeries` — **series in powers of `p(x, t) = ⟨x, t⟩ − x₀ t`**
  [BDS82, 15.7]: `p(x, t)ᵏ` is monogenic, and for `f = ∑ cₖ ζᵏ` holomorphic in `|ζ| < ρ` the series
  `∑ cₖ p(x, t)ᵏ` converges to a monogenic function in `⟨x, t⟩² + x₀² |t|² < ρ²`: `p(x, t)` is the
  plane wave `ψ_{t/|t|}(⟨x, t⟩ + i x₀ |t|)`.
* `CliffordSmooth.mul`, `CliffordSmooth.real_smul` — smoothness of products and real multiples.

See the reference key in `references.md`.
-/

noncomputable section

open Complex
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **Smoothness is preserved by products**: the multiplication of `Cl_{0,n}` is bilinear on
coordinates (`cliffordMulCoord`). -/
theorem CliffordSmooth.mul {u f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : CliffordSmooth u) (hf : CliffordSmooth f) : CliffordSmooth (fun x => u x * f x) := by
  have hu' : ContDiff ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv n (u x)) := hu
  have hf' : ContDiff ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv n (f x)) := hf
  have hc : ContDiff ℝ ∞ (fun x => cliffordMulCoord n (euclideanCliffordCoordinateEquiv n (u x))
      (euclideanCliffordCoordinateEquiv n (f x))) :=
    ((cliffordMulCoord n).contDiff.comp hu').clm_apply hf'
  have he : (fun x => cliffordMulCoord n (euclideanCliffordCoordinateEquiv n (u x))
      (euclideanCliffordCoordinateEquiv n (f x))) =
      fun x => euclideanCliffordCoordinateEquiv n (u x * f x) :=
    funext fun x => cliffordMulCoord_apply (u x) (f x)
  show ContDiff ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv n (u x * f x))
  rw [← he]
  exact hc

/-- Smoothness is preserved by real scalars. -/
theorem CliffordSmooth.real_smul {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (r : ℝ) : CliffordSmooth (fun x => r • f x) := by
  have he : cliffordCoordinates (fun x => r • f x) = r • cliffordCoordinates f := by
    funext x; simp [cliffordCoordinates]
  rw [cliffordSmooth_iff, he]
  exact ContDiff.const_smul r hf

/-- `∂ᵢ (g(xⱼ) v)` is `g'(xⱼ) v` for `i = j` and `0` otherwise. -/
theorem smoothPartial_comp_apply_smul (i j : Fin n) {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (v : EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    smoothPartial i (fun y => g (y j) • v) x = if i = j then deriv g (x j) • v else 0 := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, map_smul]
  funext s
  split_ifs with hij
  · subst hij
    simp only [Function.update_self, Pi.smul_apply, smul_eq_mul, map_smul]
    exact ((hg (x i)).hasDerivAt.mul_const _).deriv
  · simp [Function.update_of_ne (Ne.symm hij)]

/-- `x ↦ g(xⱼ) v` is smooth for `g` smooth. -/
theorem cliffordSmooth_comp_apply_smul (j : Fin n) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : EuclideanCliffordAlgebra n) : CliffordSmooth (fun y => g (y j) • v) := by
  have h : ContDiff ℝ ∞ (fun y : EuclideanPoint n => g (y j) • euclideanCliffordCoordinateEquiv n v) :=
    (hg.comp (contDiff_apply ℝ ℝ j)).smul contDiff_const
  have he : cliffordCoordinates (fun y : EuclideanPoint n => g (y j) • v) =
      fun y => g (y j) • euclideanCliffordCoordinateEquiv n v :=
    funext fun y => by rw [cliffordCoordinates_apply, map_smul]
  rw [cliffordSmooth_iff, he]
  exact h

/-- The `j`-th factor `exp(tⱼ xⱼ eⱼ) = cos(tⱼ xⱼ) + sin(tⱼ xⱼ) eⱼ`. -/
def cliffordExpFactor (t : EuclideanPoint n) (j : Fin n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  Real.cos (t j * x j) • (1 : EuclideanCliffordAlgebra n) +
    Real.sin (t j * x j) • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)

/-- **The Taylor series of `exp(xⱼ eⱼ)`** [BDS82, 15.3, p. 118]: `cos s + sin s eⱼ = ∑ₖ sᵏ eⱼᵏ/k!`,
`s = tⱼ xⱼ`, in coordinates, `eⱼ² = −1` splitting the series into the cosine and sine series. -/
theorem hasSum_cliffordExpFactor (t : EuclideanPoint n) (j : Fin n) (x : EuclideanPoint n) :
    HasSum (fun k : ℕ => euclideanCliffordCoordinateEquiv n
      (((t j * x j) ^ k / k.factorial : ℝ) •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) ^ k))
      (euclideanCliffordCoordinateEquiv n (cliffordExpFactor t j x)) := by
  set r := t j * x j
  set e := CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)
  have he2 : e * e = -1 := by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector, map_neg, map_one]
  have hpe : ∀ m : ℕ, e ^ (2 * m) = ((-1 : ℝ) ^ m) • (1 : EuclideanCliffordAlgebra n) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, ih, pow_two, he2, smul_mul_assoc, one_mul,
        smul_neg, pow_succ, mul_neg_one, neg_smul]
  have hpo : ∀ m : ℕ, e ^ (2 * m + 1) = ((-1 : ℝ) ^ m) • e := fun m => by
    rw [pow_succ, hpe, smul_mul_assoc, one_mul]
  have hc := ((Real.hasSum_cos r).smul_const (euclideanCliffordCoordinateEquiv n 1))
  have hs := ((Real.hasSum_sin r).smul_const (euclideanCliffordCoordinateEquiv n e))
  have h := HasSum.even_add_odd (f := fun k : ℕ => euclideanCliffordCoordinateEquiv n
      (((r) ^ k / k.factorial : ℝ) • e ^ k)) (hc.congr_fun fun m => by
        simp only [hpe, smul_smul, map_smul]; congr 1; ring)
    (hs.congr_fun fun m => by
        simp only [hpo, smul_smul, map_smul]; congr 1; ring)
  simpa [cliffordExpFactor, map_add, map_smul] using h

/-- Its derivative in `xⱼ`, `tⱼ (−sin(tⱼ xⱼ) + cos(tⱼ xⱼ) eⱼ)`. -/
def cliffordExpFactorDeriv (t : EuclideanPoint n) (j : Fin n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (-(t j) * Real.sin (t j * x j)) • (1 : EuclideanCliffordAlgebra n) +
    (t j * Real.cos (t j * x j)) • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j)

theorem cliffordSmooth_cliffordExpFactor (t : EuclideanPoint n) (j : Fin n) :
    CliffordSmooth (cliffordExpFactor t j) :=
  (cliffordSmooth_comp_apply_smul j (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) _).add
    (cliffordSmooth_comp_apply_smul j (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)) _)

theorem cliffordSmooth_cliffordExpFactorDeriv (t : EuclideanPoint n) (j : Fin n) :
    CliffordSmooth (cliffordExpFactorDeriv t j) :=
  (cliffordSmooth_comp_apply_smul j
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))) _).add
    (cliffordSmooth_comp_apply_smul j
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))) _)

/-- `∂ᵢ exp(tⱼ xⱼ eⱼ)` is `tⱼ (−sin + cos eⱼ)` for `i = j`, and `0` otherwise. -/
theorem smoothPartial_cliffordExpFactor (t : EuclideanPoint n) (i j : Fin n) (x : EuclideanPoint n) :
    smoothPartial i (cliffordExpFactor t j) x =
      if i = j then cliffordExpFactorDeriv t j x else 0 := by
  have hc : Differentiable ℝ fun s : ℝ => Real.cos (t j * s) :=
    Real.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id)
  have hs : Differentiable ℝ fun s : ℝ => Real.sin (t j * s) :=
    Real.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)
  have h := smoothPartial_add_apply (x := x) (i := i)
    (u := fun y => Real.cos (t j * y j) • (1 : EuclideanCliffordAlgebra n))
    (f := fun y => Real.sin (t j * y j) •
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))
    ((cliffordSmooth_comp_apply_smul j (g := fun s => Real.cos (t j * s))
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)) _).differentiable_cliffordCoordinates x)
    ((cliffordSmooth_comp_apply_smul j (g := fun s => Real.sin (t j * s))
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)) _).differentiable_cliffordCoordinates x)
  unfold cliffordExpFactor
  rw [h, smoothPartial_comp_apply_smul i j hc, smoothPartial_comp_apply_smul i j hs]
  split_ifs with hij
  · have dc : deriv (fun s : ℝ => Real.cos (t j * s)) (x j) = -(t j) * Real.sin (t j * x j) := by
      have := ((hasDerivAt_id (x j)).const_mul (t j)).cos
      simp only [id, mul_one] at this
      rw [this.deriv]; ring
    have ds : deriv (fun s : ℝ => Real.sin (t j * s)) (x j) = t j * Real.cos (t j * x j) := by
      have := ((hasDerivAt_id (x j)).const_mul (t j)).sin
      simp only [id, mul_one] at this
      rw [this.deriv]; ring
    rw [dc, ds, cliffordExpFactorDeriv]
  · simp

/-- and differentiating once more gives `−tⱼ² exp(tⱼ xⱼ eⱼ)`. -/
theorem smoothPartial_cliffordExpFactorDeriv (t : EuclideanPoint n) (i j : Fin n)
    (x : EuclideanPoint n) :
    smoothPartial i (cliffordExpFactorDeriv t j) x =
      if i = j then (-(t j) ^ 2) • cliffordExpFactor t j x else 0 := by
  have hc : Differentiable ℝ fun s : ℝ => t j * Real.cos (t j * s) :=
    (differentiable_const _).mul (Real.differentiable_cos.comp (differentiable_const _ |>.mul differentiable_id))
  have hs : Differentiable ℝ fun s : ℝ => -(t j) * Real.sin (t j * s) :=
    (differentiable_const _).mul (Real.differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id))
  have h := smoothPartial_add_apply (x := x) (i := i)
    (u := fun y => (-(t j) * Real.sin (t j * y j)) • (1 : EuclideanCliffordAlgebra n))
    (f := fun y => (t j * Real.cos (t j * y j)) •
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j))
    ((cliffordSmooth_comp_apply_smul j (g := fun s => -(t j) * Real.sin (t j * s))
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))) _).differentiable_cliffordCoordinates x)
    ((cliffordSmooth_comp_apply_smul j (g := fun s => t j * Real.cos (t j * s))
      (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))) _).differentiable_cliffordCoordinates x)
  unfold cliffordExpFactorDeriv
  rw [h, smoothPartial_comp_apply_smul i j hs, smoothPartial_comp_apply_smul i j hc]
  split_ifs with hij
  · have ds : deriv (fun s : ℝ => -(t j) * Real.sin (t j * s)) (x j) =
        -(t j) ^ 2 * Real.cos (t j * x j) := by
      have := (((hasDerivAt_id (x j)).const_mul (t j)).sin).const_mul (-(t j))
      simp only [id, mul_one] at this
      rw [this.deriv]; ring
    have dc : deriv (fun s : ℝ => t j * Real.cos (t j * s)) (x j) =
        -(t j) ^ 2 * Real.sin (t j * x j) := by
      have := (((hasDerivAt_id (x j)).const_mul (t j)).cos).const_mul (t j)
      simp only [id, mul_one] at this
      rw [this.deriv]; ring
    rw [ds, dc, cliffordExpFactor, smul_add, smul_smul, smul_smul]
  · simp

/-- The ordered product `∏_{j ∈ L} exp(tⱼ xⱼ eⱼ)`. -/
def cliffordExpProduct (t : EuclideanPoint n) (L : List (Fin n)) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  (L.map fun j => cliffordExpFactor t j x).prod

theorem cliffordExpProduct_cons (t : EuclideanPoint n) (j : Fin n) (L : List (Fin n)) :
    cliffordExpProduct t (j :: L) = fun x => cliffordExpFactor t j x * cliffordExpProduct t L x := by
  funext x; simp [cliffordExpProduct]

theorem cliffordSmooth_cliffordExpProduct (t : EuclideanPoint n) (L : List (Fin n)) :
    CliffordSmooth (cliffordExpProduct t L) := by
  induction L with
  | nil =>
      have h : cliffordExpProduct t [] = fun _ => 1 := by funext x; simp [cliffordExpProduct]
      rw [h]
      exact cliffordSmooth_const 1
  | cons j L ih =>
      rw [cliffordExpProduct_cons]
      exact (cliffordSmooth_cliffordExpFactor t j).mul ih

/-- `∂ᵢ` annihilates a product without the factor `i`. -/
theorem smoothPartial_cliffordExpProduct_of_not_mem (t : EuclideanPoint n) {i : Fin n}
    {L : List (Fin n)} (hi : i ∉ L) : smoothPartial i (cliffordExpProduct t L) = fun _ => 0 := by
  induction L with
  | nil =>
      have h : cliffordExpProduct t [] = fun _ => 1 := by funext x; simp [cliffordExpProduct]
      rw [h]
      exact smoothPartial_const i 1
  | cons j L ih =>
      rw [List.mem_cons, not_or] at hi
      funext x
      rw [cliffordExpProduct_cons, smoothPartial_mul_apply i
        ((cliffordSmooth_cliffordExpFactor t j).differentiable_cliffordCoordinates x)
        ((cliffordSmooth_cliffordExpProduct t L).differentiable_cliffordCoordinates x),
        smoothPartial_cliffordExpFactor, ite_eq_right hi.1, ih hi.2]
      simp

/-- `∂ᵢ² P = −tᵢ² P` for a product `P` over a list without repetitions containing `i`: only the
`i`-th factor depends on `xᵢ`. -/
theorem smoothPartial_smoothPartial_cliffordExpProduct (t : EuclideanPoint n) {i : Fin n}
    {L : List (Fin n)} (hL : L.Nodup) (hi : i ∈ L) :
    smoothPartial i (smoothPartial i (cliffordExpProduct t L)) =
      fun x => (-(t i) ^ 2) • cliffordExpProduct t L x := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
      rw [List.nodup_cons] at hL
      have hdP := fun x => (cliffordSmooth_cliffordExpProduct t L).differentiable_cliffordCoordinates x
      have hdφ := fun x => (cliffordSmooth_cliffordExpFactor t j).differentiable_cliffordCoordinates x
      have h1 : smoothPartial i (cliffordExpProduct t (j :: L)) = fun x =>
          smoothPartial i (cliffordExpFactor t j) x * cliffordExpProduct t L x +
            cliffordExpFactor t j x * smoothPartial i (cliffordExpProduct t L) x := by
        funext x
        rw [cliffordExpProduct_cons, smoothPartial_mul_apply i (hdφ x) (hdP x)]
      by_cases hij : i = j
      · subst hij
        have h2 : smoothPartial i (cliffordExpProduct t (i :: L)) = fun x =>
            cliffordExpFactorDeriv t i x * cliffordExpProduct t L x := by
          rw [h1, smoothPartial_cliffordExpProduct_of_not_mem t hL.1]
          funext x
          rw [smoothPartial_cliffordExpFactor, ite_eq_left rfl, mul_zero, add_zero]
        rw [h2]
        funext x
        rw [smoothPartial_mul_apply i
          ((cliffordSmooth_cliffordExpFactorDeriv t i).differentiable_cliffordCoordinates x) (hdP x),
          smoothPartial_cliffordExpFactorDeriv, ite_eq_left rfl, smoothPartial_cliffordExpProduct_of_not_mem t hL.1,
          mul_zero, add_zero, cliffordExpProduct_cons, smul_mul_assoc]
      · have hiL : i ∈ L := (List.mem_cons.1 hi).resolve_left hij
        have h2 : smoothPartial i (cliffordExpProduct t (j :: L)) = fun x =>
            cliffordExpFactor t j x * smoothPartial i (cliffordExpProduct t L) x := by
          rw [h1]
          funext x
          rw [smoothPartial_cliffordExpFactor, ite_eq_right hij, zero_mul, zero_add]
        rw [h2]
        funext x
        rw [smoothPartial_mul_apply i (hdφ x)
          (((cliffordSmooth_cliffordExpProduct t L).smoothPartial i).differentiable_cliffordCoordinates x),
          smoothPartial_cliffordExpFactor, ite_eq_right hij, zero_mul, zero_add, ih hL.2 hiL,
          cliffordExpProduct_cons, mul_smul_comm]

/-- **The CK extension of an eigenfunction of `D²`** [BDS82, 15.4, p. 121]: if `D² f = a² f`, `a ≠ 0`,
then `F(x₀, x) = cosh(a x₀) f(x) − sinh(a x₀)/a D f(x)` satisfies `(∂₀ + D) F = 0`:
`∂₀ F = a sinh(a x₀) f − cosh(a x₀) D f` and `D F = cosh(a x₀) D f − a sinh(a x₀) f`. -/
theorem smoothCKDirac_cosh_sub_sinh {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {a : ℝ}
    (ha : a ≠ 0) (hf : Differentiable ℝ (cliffordCoordinates f))
    (hDf : Differentiable ℝ (cliffordCoordinates (smoothDirac f)))
    (hD2 : ∀ x, smoothDirac (smoothDirac f) x = a ^ 2 • f x) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (fun q : ℝ × EuclideanPoint n =>
      Real.cosh (a * q.1) • f q.2 - (Real.sinh (a * q.1) / a) • smoothDirac f q.2) p = 0 := by
  -- the time derivative
  have ht : smoothCKTimeDerivative (fun q : ℝ × EuclideanPoint n =>
      Real.cosh (a * q.1) • f q.2 - (Real.sinh (a * q.1) / a) • smoothDirac f q.2) p =
      (a * Real.sinh (a * p.1)) • f p.2 - Real.cosh (a * p.1) • smoothDirac f p.2 := by
    apply (euclideanCliffordCoordinateEquiv n).injective
    simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
    funext s
    have hc : HasDerivAt (fun t : ℝ => Real.cosh (a * t)) (Real.sinh (a * p.1) * a) p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul a).cosh
    have hs : HasDerivAt (fun t : ℝ => Real.sinh (a * t) / a) (Real.cosh (a * p.1) * a / a) p.1 := by
      simpa using (((hasDerivAt_id p.1).const_mul a).sinh).div_const a
    have h : HasDerivAt (fun t => Real.cosh (a * t) * euclideanCliffordCoordinateEquiv n (f p.2) s -
        Real.sinh (a * t) / a * euclideanCliffordCoordinateEquiv n (smoothDirac f p.2) s)
        (Real.sinh (a * p.1) * a * euclideanCliffordCoordinateEquiv n (f p.2) s -
          Real.cosh (a * p.1) * a / a * euclideanCliffordCoordinateEquiv n (smoothDirac f p.2) s) p.1 :=
      (hc.mul_const _).sub (hs.mul_const _)
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [h.deriv]
    field_simp
  -- the spatial Dirac operator
  have hx : smoothCKSpatialDirac (fun q : ℝ × EuclideanPoint n =>
      Real.cosh (a * q.1) • f q.2 - (Real.sinh (a * q.1) / a) • smoothDirac f q.2) p =
      Real.cosh (a * p.1) • smoothDirac f p.2 - (a * Real.sinh (a * p.1)) • f p.2 := by
    simp only [smoothCKSpatialDirac]
    have h1 : DifferentiableAt ℝ (cliffordCoordinates fun y => Real.cosh (a * p.1) • f y) p.2 := by
      have : cliffordCoordinates (fun y => Real.cosh (a * p.1) • f y) =
          Real.cosh (a * p.1) • cliffordCoordinates f := by
        funext y; simp [cliffordCoordinates]
      rw [this]; exact (hf p.2).const_smul _
    have h2 : DifferentiableAt ℝ (cliffordCoordinates fun y =>
        (-(Real.sinh (a * p.1) / a)) • smoothDirac f y) p.2 := by
      have : cliffordCoordinates (fun y => (-(Real.sinh (a * p.1) / a)) • smoothDirac f y) =
          (-(Real.sinh (a * p.1) / a)) • cliffordCoordinates (smoothDirac f) := by
        funext y; simp [cliffordCoordinates]
      rw [this]; exact (hDf p.2).const_smul _
    have heq : (fun x => Real.cosh (a * p.1) • f x - (Real.sinh (a * p.1) / a) • smoothDirac f x) =
        fun y => Real.cosh (a * p.1) • f y + (-(Real.sinh (a * p.1) / a)) • smoothDirac f y := by
      funext y; rw [neg_smul, sub_eq_add_neg]
    rw [heq, smoothDirac_add_apply h1 h2, smoothDirac_const_smul_apply (hf p.2),
      smoothDirac_const_smul_apply (hDf p.2), hD2, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  simp only [smoothCKDirac]
  rw [ht, hx]
  abel

/-- **`e^{−a x₀} g` is monogenic when `D g = a g`**: `∂₀` gives `−a`, `D` gives `a`. -/
theorem smoothCKDirac_exp_smul {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {a : ℝ}
    (hg : Differentiable ℝ (cliffordCoordinates g)) (hD : ∀ x, smoothDirac g x = a • g x)
    (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (fun q : ℝ × EuclideanPoint n => Real.exp (-(a * q.1)) • g q.2) p = 0 := by
  have ht : smoothCKTimeDerivative (fun q : ℝ × EuclideanPoint n =>
      Real.exp (-(a * q.1)) • g q.2) p = (-(a * Real.exp (-(a * p.1)))) • g p.2 := by
    apply (euclideanCliffordCoordinateEquiv n).injective
    simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
    funext s
    have he : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (Real.exp (-(a * p.1)) * -a) p.1 := by
      simpa using (((hasDerivAt_id p.1).const_mul a).neg).exp
    have h : HasDerivAt (fun t => Real.exp (-(a * t)) * euclideanCliffordCoordinateEquiv n (g p.2) s)
        (Real.exp (-(a * p.1)) * -a * euclideanCliffordCoordinateEquiv n (g p.2) s) p.1 :=
      he.mul_const _
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [h.deriv]
    ring
  have hx : smoothCKSpatialDirac (fun q : ℝ × EuclideanPoint n =>
      Real.exp (-(a * q.1)) • g q.2) p = (a * Real.exp (-(a * p.1))) • g p.2 := by
    simp only [smoothCKSpatialDirac]
    rw [smoothDirac_const_smul_apply (hg p.2), hD, smul_smul, mul_comm]
  simp only [smoothCKDirac]
  rw [ht, hx, neg_smul, neg_add_cancel]

/-- `x ↦ ∏ⱼ exp(tⱼ xⱼ eⱼ)`, the product ordered by `j`. -/
def cliffordExpBoundary (t : EuclideanPoint n) : EuclideanPoint n → EuclideanCliffordAlgebra n :=
  cliffordExpProduct t (List.finRange n)

theorem cliffordSmooth_cliffordExpBoundary (t : EuclideanPoint n) :
    CliffordSmooth (cliffordExpBoundary t) :=
  cliffordSmooth_cliffordExpProduct t _

/-- `D K` is smooth. -/
theorem cliffordSmooth_smoothDirac_cliffordExpBoundary (t : EuclideanPoint n) :
    CliffordSmooth (smoothDirac (cliffordExpBoundary t)) := by
  have h := CliffordSmooth.sum Finset.univ
    (g := fun i x => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
      smoothPartial i (cliffordExpBoundary t) x)
    (fun i _ => ((cliffordSmooth_cliffordExpBoundary t).smoothPartial i).clifford_smul _)
  unfold smoothDirac
  exact h

/-- `Δ ∏ⱼ exp(tⱼ xⱼ eⱼ) = −|t|² ∏ⱼ exp(tⱼ xⱼ eⱼ)`. -/
theorem smoothLaplacian_cliffordExpBoundary (t : EuclideanPoint n) :
    smoothLaplacian (cliffordExpBoundary t) =
      fun x => (-∑ i, t i ^ 2) • cliffordExpBoundary t x := by
  rw [smoothLaplacian_eq_sum (cliffordSmooth_cliffordExpBoundary t)]
  funext x
  simp only [cliffordExpBoundary, smoothPartial_smoothPartial_cliffordExpProduct t
    (List.nodup_finRange n) (List.mem_finRange _), ← Finset.sum_smul, Finset.sum_neg_distrib]

/-- so `D² K = |t|² K`, `D² = −Δ`. -/
theorem smoothDirac_smoothDirac_cliffordExpBoundary (t : EuclideanPoint n) (x : EuclideanPoint n) :
    smoothDirac (smoothDirac (cliffordExpBoundary t)) x =
      (∑ i, t i ^ 2) • cliffordExpBoundary t x := by
  rw [smoothDirac_sq (cliffordSmooth_cliffordExpBoundary t), smoothLaplacian_cliffordExpBoundary]
  simp

/-- **The exponential function** `E(t, x) = cosh(|t| x₀) K(t, x) + sinh(|t| x₀)/|t| L(t, x)`, with
`K = ∏ⱼ exp(tⱼ xⱼ eⱼ)` and `L = −D K`. -/
def cliffordExp (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  Real.cosh (√(∑ i, t i ^ 2) * p.1) • cliffordExpBoundary t p.2 -
    (Real.sinh (√(∑ i, t i ^ 2) * p.1) / √(∑ i, t i ^ 2)) • smoothDirac (cliffordExpBoundary t) p.2

/-- **The exponential function is monogenic** [BDS82, 15.4, p. 121], `t ≠ 0`. -/
theorem smoothCKDirac_cliffordExp {t : EuclideanPoint n} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (cliffordExp t) p = 0 := by
  have hpos : 0 < ∑ i, t i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩
  have hf := cliffordSmooth_cliffordExpBoundary t
  refine smoothCKDirac_cosh_sub_sinh (Real.sqrt_pos.2 hpos).ne' hf.differentiable_cliffordCoordinates
    ?_ (fun x => ?_) p
  · exact (cliffordSmooth_smoothDirac_cliffordExpBoundary t).differentiable_cliffordCoordinates
  · rw [smoothDirac_smoothDirac_cliffordExpBoundary, Real.sq_sqrt hpos.le]

/-- **Its restriction to `x₀ = 0` is `∏ⱼ exp(tⱼ xⱼ eⱼ)`** [BDS82, 15.4, p. 123]: `E` is the CK
extension of the ordered product. -/
theorem cliffordExp_zero_fst (t : EuclideanPoint n) (x : EuclideanPoint n) :
    cliffordExp t (0, x) = cliffordExpBoundary t x := by
  simp [cliffordExp]

/-- **The upper part** `E₂(t, x) = B(t, x) e^{−|t| x₀}`, `B = ½ (K + D K/|t|)` [BDS82, 15.4, p. 123]. -/
def cliffordExpUpper (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  Real.exp (-(√(∑ i, t i ^ 2) * p.1)) • ((1 / 2 : ℝ) • (cliffordExpBoundary t p.2 +
    (√(∑ i, t i ^ 2))⁻¹ • smoothDirac (cliffordExpBoundary t) p.2))

/-- **The lower part** `E₁(t, x) = A(t, x) e^{|t| x₀}`, `A = −½ (K − D K/|t|)` [BDS82, 15.4, p. 123]. -/
def cliffordExpLower (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  Real.exp (√(∑ i, t i ^ 2) * p.1) • ((-(1 / 2) : ℝ) • (cliffordExpBoundary t p.2 -
    (√(∑ i, t i ^ 2))⁻¹ • smoothDirac (cliffordExpBoundary t) p.2))

/-- **`E = E₂ − E₁`** [BDS82, 15.4, p. 123]. -/
theorem cliffordExp_eq_sub (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExp t p = cliffordExpUpper t p - cliffordExpLower t p := by
  set a := √(∑ i, t i ^ 2)
  set K := cliffordExpBoundary t p.2
  set L := smoothDirac (cliffordExpBoundary t) p.2
  have hc : Real.cosh (a * p.1) = (Real.exp (a * p.1) + Real.exp (-(a * p.1))) / 2 := Real.cosh_eq _
  have hs : Real.sinh (a * p.1) = (Real.exp (a * p.1) - Real.exp (-(a * p.1))) / 2 := Real.sinh_eq _
  simp only [cliffordExp, cliffordExpUpper, cliffordExpLower]
  change Real.cosh (a * p.1) • K - (Real.sinh (a * p.1) / a) • L =
    Real.exp (-(a * p.1)) • ((1 / 2 : ℝ) • (K + a⁻¹ • L)) -
      Real.exp (a * p.1) • ((-(1 / 2) : ℝ) • (K - a⁻¹ • L))
  rw [hc, hs]
  simp only [smul_add, smul_sub, smul_smul, div_eq_mul_inv]
  module

/-- `D (½ (K + c D K)) = ½ (D K + c |t|² K)`. -/
theorem smoothDirac_half_add_smul_smoothDirac (t : EuclideanPoint n) (c : ℝ) (x : EuclideanPoint n) :
    smoothDirac (fun y => (1 / 2 : ℝ) • (cliffordExpBoundary t y +
      c • smoothDirac (cliffordExpBoundary t) y)) x =
      (1 / 2 : ℝ) • (smoothDirac (cliffordExpBoundary t) x +
        (c * ∑ i, t i ^ 2) • cliffordExpBoundary t x) := by
  have hK := cliffordSmooth_cliffordExpBoundary t
  have hL := cliffordSmooth_smoothDirac_cliffordExpBoundary t
  have hcL : CliffordSmooth (fun y => c • smoothDirac (cliffordExpBoundary t) y) := hL.real_smul c
  have hsum : CliffordSmooth (fun y => cliffordExpBoundary t y +
      c • smoothDirac (cliffordExpBoundary t) y) := hK.add hcL
  rw [smoothDirac_const_smul_apply (hsum.differentiable_cliffordCoordinates x),
    smoothDirac_add_apply (hK.differentiable_cliffordCoordinates x)
      (hcL.differentiable_cliffordCoordinates x),
    smoothDirac_const_smul_apply (hL.differentiable_cliffordCoordinates x),
    smoothDirac_smoothDirac_cliffordExpBoundary, smul_smul]

theorem sum_sq_pos_of_ne_zero {t : EuclideanPoint n} (ht : t ≠ 0) : 0 < ∑ i, t i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
  exact Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))⟩

/-- **The upper part is monogenic** [BDS82, 15.4, p. 123], `t ≠ 0`: `D B = |t| B`. -/
theorem smoothCKDirac_cliffordExpUpper {t : EuclideanPoint n} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (cliffordExpUpper t) p = 0 := by
  have hpos := sum_sq_pos_of_ne_zero ht
  set a := √(∑ i, t i ^ 2) with ha
  have ha0 : a ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have ha2 : a ^ 2 = ∑ i, t i ^ 2 := Real.sq_sqrt hpos.le
  have hK := cliffordSmooth_cliffordExpBoundary t
  have hL := cliffordSmooth_smoothDirac_cliffordExpBoundary t
  have hg : CliffordSmooth (fun y => (1 / 2 : ℝ) • (cliffordExpBoundary t y +
      a⁻¹ • smoothDirac (cliffordExpBoundary t) y)) := (hK.add (hL.real_smul a⁻¹)).real_smul _
  refine smoothCKDirac_exp_smul (a := a) hg.differentiable_cliffordCoordinates (fun x => ?_) p
  rw [smoothDirac_half_add_smul_smoothDirac, ← ha2]
  have key : ∀ u v : EuclideanCliffordAlgebra n,
      (1 / 2 : ℝ) • (v + (a⁻¹ * a ^ 2) • u) = a • ((1 / 2 : ℝ) • (u + a⁻¹ • v)) := fun u v => by
    rw [show a⁻¹ * a ^ 2 = a by field_simp, smul_add, smul_add, smul_add, smul_smul, smul_smul,
      smul_smul, smul_smul, show a * (1 / 2) * a⁻¹ = 1 / 2 by field_simp,
      show 1 / 2 * a = a * (1 / 2) by ring, add_comm]
  exact key _ _

/-- **The lower part is monogenic** [BDS82, 15.4, p. 123], `t ≠ 0`: `D A = −|t| A`. -/
theorem smoothCKDirac_cliffordExpLower {t : EuclideanPoint n} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (cliffordExpLower t) p = 0 := by
  have hpos := sum_sq_pos_of_ne_zero ht
  set a := √(∑ i, t i ^ 2) with ha
  have ha0 : a ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have ha2 : a ^ 2 = ∑ i, t i ^ 2 := Real.sq_sqrt hpos.le
  have hK := cliffordSmooth_cliffordExpBoundary t
  have hL := cliffordSmooth_smoothDirac_cliffordExpBoundary t
  -- `A = −½ (K − a⁻¹ D K) = ½ (K + (−a⁻¹) D K)` up to the sign, written as `(−1) • (½ (K + c D K))`
  have hA : cliffordExpLower t = fun q => Real.exp (-((-a) * q.1)) • ((-1 : ℝ) • ((1 / 2 : ℝ) •
      (cliffordExpBoundary t q.2 + (-a⁻¹) • smoothDirac (cliffordExpBoundary t) q.2))) := by
    funext q
    simp only [cliffordExpLower, ← ha, neg_mul, neg_neg]
    congr 1
    module
  have hg : CliffordSmooth (fun y => (1 / 2 : ℝ) • (cliffordExpBoundary t y +
      (-a⁻¹) • smoothDirac (cliffordExpBoundary t) y)) := (hK.add (hL.real_smul _)).real_smul _
  have hg' : CliffordSmooth (fun y => (-1 : ℝ) • ((1 / 2 : ℝ) • (cliffordExpBoundary t y +
      (-a⁻¹) • smoothDirac (cliffordExpBoundary t) y))) := hg.real_smul _
  rw [hA]
  refine smoothCKDirac_exp_smul (a := -a) hg'.differentiable_cliffordCoordinates (fun x => ?_) p
  rw [smoothDirac_const_smul_apply (hg.differentiable_cliffordCoordinates x),
    smoothDirac_half_add_smul_smoothDirac, ← ha2]
  have key : ∀ u v : EuclideanCliffordAlgebra n,
      (-1 : ℝ) • ((1 / 2 : ℝ) • (v + (-a⁻¹ * a ^ 2) • u)) =
        (-a) • ((-1 : ℝ) • ((1 / 2 : ℝ) • (u + (-a⁻¹) • v))) := fun u v => by
    rw [show -a⁻¹ * a ^ 2 = -a by field_simp]
    have h2 : (-a) • ((-1 : ℝ) • ((1 / 2 : ℝ) • (u + (-a⁻¹) • v))) =
        (a * (1 / 2)) • u + (-(1 / 2 : ℝ)) • v := by
      rw [smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
        show -a * -1 * (1 / 2) * -a⁻¹ = -(1 / 2) by field_simp,
        show -a * -1 * (1 / 2) = a * (1 / 2) by ring]
    rw [h2]
    module
  exact key _ _

/-! ## The conjugate exponential function -/

/-- The smooth right CK operator `∂₀ + D_r`, `D_r` acting on each slice `x₀ = const`. -/
def smoothCKRightDirac (F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :
    ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun p => smoothCKTimeDerivative F p + smoothRightDirac (fun x => F (p.1, x)) p.2

/-- **The right CK extension of the conjugate of an eigenfunction of `D²`** [BDS82, 15.5, p. 124]: if
`D² f = a² f`, `a ≠ 0`, then `cosh(a x₀) f̄ + sinh(a x₀)/a (D f)‾` satisfies `(∂₀ + D_r) F = 0`, through
`D_r h̄ = −(D h)‾`. -/
theorem smoothCKRightDirac_cosh_add_sinh {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {a : ℝ}
    (ha : a ≠ 0) (hf : Differentiable ℝ (cliffordCoordinates f))
    (hDf : Differentiable ℝ (cliffordCoordinates (smoothDirac f)))
    (hD2 : ∀ x, smoothDirac (smoothDirac f) x = a ^ 2 • f x) (p : ℝ × EuclideanPoint n) :
    smoothCKRightDirac (fun q : ℝ × EuclideanPoint n =>
      Real.cosh (a * q.1) • cliffordConj (f q.2) +
        (Real.sinh (a * q.1) / a) • cliffordConj (smoothDirac f q.2)) p = 0 := by
  -- the time derivative
  have ht : smoothCKTimeDerivative (fun q : ℝ × EuclideanPoint n =>
      Real.cosh (a * q.1) • cliffordConj (f q.2) +
        (Real.sinh (a * q.1) / a) • cliffordConj (smoothDirac f q.2)) p =
      (a * Real.sinh (a * p.1)) • cliffordConj (f p.2) +
        Real.cosh (a * p.1) • cliffordConj (smoothDirac f p.2) := by
    apply (euclideanCliffordCoordinateEquiv n).injective
    simp only [smoothCKTimeDerivative, LinearEquiv.apply_symm_apply]
    funext s
    have hc : HasDerivAt (fun t : ℝ => Real.cosh (a * t)) (Real.sinh (a * p.1) * a) p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul a).cosh
    have hs : HasDerivAt (fun t : ℝ => Real.sinh (a * t) / a) (Real.cosh (a * p.1) * a / a) p.1 := by
      simpa using (((hasDerivAt_id p.1).const_mul a).sinh).div_const a
    have h : HasDerivAt (fun t => Real.cosh (a * t) *
        euclideanCliffordCoordinateEquiv n (cliffordConj (f p.2)) s +
        Real.sinh (a * t) / a * euclideanCliffordCoordinateEquiv n (cliffordConj (smoothDirac f p.2)) s)
        (Real.sinh (a * p.1) * a * euclideanCliffordCoordinateEquiv n (cliffordConj (f p.2)) s +
          Real.cosh (a * p.1) * a / a *
            euclideanCliffordCoordinateEquiv n (cliffordConj (smoothDirac f p.2)) s) p.1 :=
      (hc.mul_const _).add (hs.mul_const _)
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h.deriv]
    field_simp
  -- the right Dirac operator, through `D_r h̄ = −(D h)‾`
  have hx : smoothRightDirac (fun x => Real.cosh (a * p.1) • cliffordConj (f x) +
        (Real.sinh (a * p.1) / a) • cliffordConj (smoothDirac f x)) p.2 =
      -(Real.cosh (a * p.1) • cliffordConj (smoothDirac f p.2) +
        (a * Real.sinh (a * p.1)) • cliffordConj (f p.2)) := by
    set h : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y =>
      Real.cosh (a * p.1) • f y + (Real.sinh (a * p.1) / a) • smoothDirac f y
    have hconj : (fun x => Real.cosh (a * p.1) • cliffordConj (f x) +
        (Real.sinh (a * p.1) / a) • cliffordConj (smoothDirac f x)) = smoothConj h := by
      funext y; simp [smoothConj, h, map_add, map_smul]
    have h1 : DifferentiableAt ℝ (cliffordCoordinates fun y => Real.cosh (a * p.1) • f y) p.2 := by
      have : cliffordCoordinates (fun y => Real.cosh (a * p.1) • f y) =
          Real.cosh (a * p.1) • cliffordCoordinates f := by
        funext y; simp [cliffordCoordinates]
      rw [this]; exact (hf p.2).const_smul _
    have h2 : DifferentiableAt ℝ (cliffordCoordinates fun y =>
        (Real.sinh (a * p.1) / a) • smoothDirac f y) p.2 := by
      have : cliffordCoordinates (fun y => (Real.sinh (a * p.1) / a) • smoothDirac f y) =
          (Real.sinh (a * p.1) / a) • cliffordCoordinates (smoothDirac f) := by
        funext y; simp [cliffordCoordinates]
      rw [this]; exact (hDf p.2).const_smul _
    have hh : DifferentiableAt ℝ (cliffordCoordinates h) p.2 := by
      have : cliffordCoordinates h = cliffordCoordinates (fun y => Real.cosh (a * p.1) • f y) +
          cliffordCoordinates (fun y => (Real.sinh (a * p.1) / a) • smoothDirac f y) := by
        funext y; simp [cliffordCoordinates, h]
      rw [this]; exact h1.add h2
    rw [hconj, smoothRightDirac_smoothConj_apply hh, smoothDirac_add_apply h1 h2,
      smoothDirac_const_smul_apply (hf p.2), smoothDirac_const_smul_apply (hDf p.2), hD2, smul_smul,
      map_add, map_smul, map_smul]
    congr 2
    field_simp
  simp only [smoothCKRightDirac]
  rw [ht, hx]
  abel

/-- `(exp(tⱼ xⱼ eⱼ))‾ = exp(−tⱼ xⱼ eⱼ)`. -/
theorem cliffordConj_cliffordExpFactor (t : EuclideanPoint n) (j : Fin n) (x : EuclideanPoint n) :
    cliffordConj (cliffordExpFactor t j x) = cliffordExpFactor (-t) j x := by
  simp only [cliffordExpFactor, map_add, map_smul, cliffordConj_apply, map_one, CliffordAlgebra.reverse.map_one,
    CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.reverse_ι, Pi.neg_apply, neg_mul,
    Real.cos_neg, Real.sin_neg, neg_smul, smul_neg]

/-- Conjugation reverses the ordered product and the sign of `t`. -/
theorem cliffordConj_cliffordExpProduct (t : EuclideanPoint n) (L : List (Fin n))
    (x : EuclideanPoint n) :
    cliffordConj (cliffordExpProduct t L x) = cliffordExpProduct (-t) L.reverse x := by
  induction L with
  | nil => simp [cliffordExpProduct, cliffordConj_one]
  | cons j L ih =>
      rw [cliffordExpProduct_cons, cliffordConj_mul, ih, cliffordConj_cliffordExpFactor]
      simp [cliffordExpProduct, List.prod_append]

/-- **The conjugate exponential function** `E̊(t, x) = K̊ cosh(|t| x₀) + L̊ sinh(|t| x₀)/|t|`, `K̊ = K̄`,
`L̊ = (D K)‾` [BDS82, 15.5, p. 124], without the source's factor `(2π)^{−n}`. -/
def cliffordExpConj (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  Real.cosh (√(∑ i, t i ^ 2) * p.1) • cliffordConj (cliffordExpBoundary t p.2) +
    (Real.sinh (√(∑ i, t i ^ 2) * p.1) / √(∑ i, t i ^ 2)) •
      cliffordConj (smoothDirac (cliffordExpBoundary t) p.2)

/-- **The conjugate exponential function is right monogenic** [BDS82, 15.5, p. 124], `t ≠ 0`. -/
theorem smoothCKRightDirac_cliffordExpConj {t : EuclideanPoint n} (ht : t ≠ 0)
    (p : ℝ × EuclideanPoint n) : smoothCKRightDirac (cliffordExpConj t) p = 0 := by
  have hpos := sum_sq_pos_of_ne_zero ht
  have hf := cliffordSmooth_cliffordExpBoundary t
  refine smoothCKRightDirac_cosh_add_sinh (Real.sqrt_pos.2 hpos).ne'
    hf.differentiable_cliffordCoordinates
    (cliffordSmooth_smoothDirac_cliffordExpBoundary t).differentiable_cliffordCoordinates
    (fun x => ?_) p
  rw [smoothDirac_smoothDirac_cliffordExpBoundary, Real.sq_sqrt hpos.le]

/-- **`E̊(t, x) = (E(t, x̃))‾`**, `x̃ = (−x₀, x)` [BDS82, 15.5, p. 125]. -/
theorem cliffordExpConj_eq_cliffordConj_cliffordExp (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExpConj t p = cliffordConj (cliffordExp t (-p.1, p.2)) := by
  simp only [cliffordExpConj, cliffordExp, mul_neg, Real.cosh_neg, Real.sinh_neg, neg_div, neg_smul,
    sub_neg_eq_add, map_add, map_smul]

/-- **Its restriction to `x₀ = 0` is `∏_{j=n}^{1} exp(−tⱼ xⱼ eⱼ)`** [BDS82, 15.5, p. 124], the product in
reverse order. -/
theorem cliffordExpConj_zero_fst (t : EuclideanPoint n) (x : EuclideanPoint n) :
    cliffordExpConj t (0, x) = cliffordExpProduct (-t) (List.finRange n).reverse x := by
  simp [cliffordExpConj, cliffordExpBoundary, cliffordConj_cliffordExpProduct]

/-! ## Series in powers of `p(x, t)` -/

/-- **`p(x, t) = ⟨x, t⟩ − x₀ t`** [BDS82, 15.7.1–15.7.2, pp. 126–127], `∑ⱼ zⱼ tⱼ` with
`zⱼ = xⱼ − x₀ eⱼ`. -/
def planeWavePoly (t : 𝔼) (p : ℝ × EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  (∑ j, p.2 j * euclideanSpaceEquiv n t j) • (1 : EuclideanCliffordAlgebra n) -
    p.1 • CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n t)

/-- `p(x, t) = ψ_u(ζ)`, `u = t/|t|`, `ζ = ⟨x, t⟩ + i x₀ |t|`. -/
theorem planeWaveHom_norm_mul_planeWaveCoord {t : 𝔼} (ht : t ≠ 0) (p : ℝ × EuclideanPoint n) :
    planeWaveHom (unitSphereNormalize ht)
      (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p) = planeWavePoly t p := by
  rw [norm_mul_planeWaveCoord_unitSphereNormalize, planeWaveHom_apply]
  have h0 : (‖t‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 ht
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, planeWavePoly, Algebra.algebraMap_eq_smul_one]
  congr 1
  simp only [unitSphereNormalize, map_smul, smul_smul]
  congr 1
  field_simp

/-- The region (A) of [BDS82, 15.7.4, p. 129], `⟨x, t⟩² + x₀² |t|² < ρ²`, is `|ζ| < ρ`. -/
theorem norm_norm_mul_planeWaveCoord_lt {t : 𝔼} (ht : t ≠ 0) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {p : ℝ × EuclideanPoint n}
    (hp : (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2 < ρ ^ 2) :
    ‖((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p‖ < ρ := by
  rw [norm_mul_planeWaveCoord_unitSphereNormalize]
  refine lt_of_pow_lt_pow_left₀ 2 hρ ?_
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]
  linarith [show (p.1 * ‖t‖) ^ 2 = p.1 ^ 2 * ‖t‖ ^ 2 by ring]

/-- **Series in powers of `p(x, t)`** [BDS82, 15.7.4, pp. 128–130]: for `f = ∑ cₖ ζᵏ` holomorphic in
`|ζ| < ρ`, `∑ ψ_u(cₖ) p(x, t)ᵏ` converges to `ψ_u(f(ζ))` in the region (A),
`⟨x, t⟩² + x₀² |t|² < ρ²`, in coordinates; for real `cₖ`, `ψ_u(cₖ) = cₖ`. The Taylor series
(`Complex.hasSum_taylorSeries_on_ball`) mapped by the algebra homomorphism `ψ_u`. -/
theorem hasSum_planeWavePoly_pow {t : 𝔼} (ht : t ≠ 0) {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) {p : ℝ × EuclideanPoint n}
    (hp : (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2 < ρ ^ 2) :
    HasSum (fun k : ℕ => euclideanCliffordCoordinateEquiv n
        (planeWaveHom (unitSphereNormalize ht) ((k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0) *
          planeWavePoly t p ^ k))
      (euclideanCliffordCoordinateEquiv n (planeWaveHom (unitSphereNormalize ht)
        (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p)))) := by
  set ψ := planeWaveHom (unitSphereNormalize ht)
  set ζ := ((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) p
  have hz : ζ ∈ Metric.ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (norm_norm_mul_planeWaveCoord_lt ht hρ hp)
  have h := Complex.hasSum_taylorSeries_on_ball hf hz
  set L : ℂ →L[ℝ] EuclideanCliffordCoordinates n := LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv n).toLinearMap ∘ₗ ψ.toLinearMap)
  have hL := L.hasSum h
  convert hL using 1
  swap
  · rfl
  funext k
  change _ = euclideanCliffordCoordinateEquiv n (ψ _)
  congr 1
  rw [sub_zero, smul_eq_mul, smul_eq_mul, ← planeWaveHom_norm_mul_planeWaveCoord ht p, ← map_pow,
    ← map_mul]
  congr 1
  ring

/-- **and the sum is monogenic in the region (A)** [BDS82, 15.7.4, p. 129]: a monogenic plane
wave (`smoothCKDirac_monogenicPlaneWave_of_ne_zero`). -/
theorem smoothCKDirac_planeWavePowerSeries {t : 𝔼} (ht : t ≠ 0) {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 ρ)) {p : ℝ × EuclideanPoint n}
    (hp : (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2 < ρ ^ 2) :
    smoothCKDirac (fun q => planeWaveHom (unitSphereNormalize ht)
      (f (((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q))) p = 0 :=
  smoothCKDirac_monogenicPlaneWave_of_ne_zero ht (hf.differentiableAt (Metric.isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 (norm_norm_mul_planeWaveCoord_lt ht hρ hp))))

/-- **`p(x, t)ᵏ` is monogenic** [BDS82, 15.7.3, p. 128]: `ψ_u(ζᵏ)`. -/
theorem smoothCKDirac_planeWavePoly_pow {t : 𝔼} (ht : t ≠ 0) (k : ℕ) (p : ℝ × EuclideanPoint n) :
    smoothCKDirac (fun q => planeWavePoly t q ^ k) p = 0 := by
  have h := smoothCKDirac_monogenicPlaneWave_of_ne_zero ht (f := fun w => w ^ k) (p := p)
    (differentiableAt_pow k)
  have he : (fun q => planeWaveHom (unitSphereNormalize ht)
      ((((‖t‖ : ℝ) : ℂ) * planeWaveCoord (unitSphereNormalize ht) q) ^ k)) =
      fun q => planeWavePoly t q ^ k := by
    funext q
    rw [map_pow, planeWaveHom_norm_mul_planeWaveCoord]
  rwa [he] at h

end CliffordAnalysis
